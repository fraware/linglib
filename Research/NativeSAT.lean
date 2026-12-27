import Research.NativeXIII
import Research.Miss
import Research.Coding

open DynamicSemantics BilateralUpdate
namespace Elliott2023.Reach.NativeSAT
open Joint BoxTests NativeXIII Miss Fixed Fixed.Row Coding
noncomputable section

abbrev Raw := BilateralUpdate Unit Bool Nat
abbrev TeamN := Set Point

/-- Two readings of the same expression. -/
structure Pair where
  old : Raw
  new : M

def both (a b : Pair) : Pair := ⟨a.old ⊙ b.old,thenDo a.new b.new⟩
def inv (a : Pair) : Pair := ⟨~a.old,deny a.new⟩
def either (a b : Pair) : Pair := inv (both (inv a) (inv b))
def modal (a : Pair) : Pair := ⟨possible a.old,might a.new⟩
def bind (x : Bool) (a : Pair) : Pair := ⟨exists_ x a.old,introduce x a.new⟩
def leaf (a : Raw) : Pair := ⟨a,prune a⟩
def missing (r : Nat → Nat → Prop) : Pair :=
  inv (bind true (both (leaf (pred2 (fun x z _ => x = z) false true))
    (bind false (leaf (pred2 (fun z x _ => r z x) true false)))))

def stateTest (a : Pair) := BoxTests.test a.old ∧ BoxTests.test a.new.run

theorem flip {a : Pair} (h : stateTest a) : stateTest (inv a) :=
  ⟨fun s => ⟨(h.1 s).2,(h.1 s).1⟩,fun s => ⟨(h.2 s).2,(h.2 s).1⟩⟩

theorem seq {a b : Pair} (h : stateTest a) (k : stateTest b) : stateTest (both a b) :=
  ⟨seqTest h.1 k.1,pruneTest (seqTest h.2 k.2)⟩

theorem altTest {a b : Pair} (h : stateTest a) (k : stateTest b) : stateTest (either a b) :=
  flip (seq (flip h) (flip k))

theorem mt (a : Pair) : stateTest (modal a) :=
  ⟨fun s => ⟨(rawTest (~a.old) s).2,(rawTest (~a.old) s).1⟩,modalTest _⟩

theorem unionNew {a b : Pair} (h : stateTest a) (k : stateTest b) (t : TeamN) :
    (either a b).new.run.positive t = a.new.run.positive t ∪ b.new.run.positive t :=
  seqNegative (m := (inv a).new) (n := (inv b).new) (flip h).2 (flip k).2 t

theorem unionOld {a b : Pair} (h : stateTest a) (k : stateTest b) (t : TeamN) :
    (either a b).old.positive t = a.old.positive t ∪ b.old.positive t :=
  BoxTests.negative (flip h).1 (flip k).1 t

theorem runMiss (r : Nat → Nat → Prop) (s : Nat → Prop) :
    (missing r).new.run.positive (enc s) = enc (miss r s) := Miss.filter r s

theorem compose (a b : Pair) (s : TeamN) :
    (both a b).new.run.positive s = b.new.run.positive (a.new.run.positive s) :=
  positive_conj

theorem liftModal (a : Pair) (t : TeamN) (p : Point) :
    p ∈ (modal a).new.run.positive t ↔ p ∈ t ∧ (a.new.run.positive t).Nonempty := Iff.rfl

theorem existsEnc (s : Nat → Prop) : (enc s).Nonempty ↔ ∃ i, s i := by
  constructor
  · rintro ⟨_,i,h,_⟩; exact ⟨i,h⟩
  · rintro ⟨i,h⟩; exact ⟨_,i,h,rfl⟩

variable {m : Nat} (D : Input (Fin m))
def ab (m : Nat) := padNat (fun i : Token m => ∃ k, i = a k)
  (fun j i => ∃ k, i = a k ∧ j = b k)
def ba := padNat (fun i : Token m => ∃ k, i = b k)
  (fun j i => ∃ k, i = b k ∧ j = a (nxt D k))
def plus := padNat (fun i : Token m => ∃ k, i = a k ∧ D.sign k = true)
  (fun j i => ∃ k v, i = a k ∧ j = Row.pos v ∧ D.occurs k v ∧ D.sign k = true)
def minus := padNat (fun i : Token m => ∃ k, i = a k ∧ D.sign k = false)
  (fun j i => ∃ k v, i = a k ∧ j = Row.neg v ∧ D.occurs k v ∧ D.sign k = false)

def badTest := either (modal (missing (ab m))) (either (modal (missing (ba D)))
  (either (modal (missing (plus D)))
    (modal (both (missing (liftRel (conflict (m := m)))) (missing (minus D))))))

theorem bt : stateTest (badTest D) :=
  altTest (mt _) (altTest (mt _) (altTest (mt _) (mt _)))

theorem flags_native (s : Nat → Prop) (p : Point) :
    p ∈ (badTest D).new.run.positive (enc s) ↔ p ∈ enc s ∧ flags D s := by
  rw [badTest,unionNew (mt _) (altTest (mt _) (altTest (mt _) (mt _))),
    unionNew (mt _) (altTest (mt _) (mt _)),unionNew (mt _) (mt _)]
  simp only [Set.mem_union,liftModal,compose,runMiss,existsEnc,flags,Coding.test,ab,ba,plus,minus]
  tauto

def first := leaf (pred1 (fun i _ => i = 1) false)
def reset := bind false (leaf (atom (fun _ => True)))
def q := both first reset
def witness := modal (inv q)
def gate := both (inv witness) witness
def sentence := both (modal first) (either gate (badTest D))

theorem gt : stateTest gate := seq (flip (mt _)) (mt _)

theorem shut (t : TeamN) : gate.new.run.positive t = ∅ := by
  rw [gate,compose]
  change witness.new.run.positive (witness.new.run.negative t) = ∅
  have hw : stateTest witness := mt _
  rcases (hw.2 t).2 with e|e
  · rw [e]
    exact Set.eq_empty_of_forall_notMem fun p a =>
      witness.new.disjoint t p a (e.symm ▸ (liftModal (inv q) t p |>.mp a).1 : p ∈ witness.new.run.negative t)
  · rw [e]
    exact ((mt (inv q)).2 ∅).1.elim id id

theorem reset_hit (t : TeamN) (p : Point) (h : p ∈ t) (i : Nat) :
    p.update false (.some i) ∈ reset.old.positive t := by
  change _ ∈ (atom (fun _ : Unit => True)).positive (State.randomAssign t false)
  exact mem_positive_atom.mpr ⟨⟨p,h,i,rfl⟩,trivial⟩

theorem first_yes (s : Nat → Prop) (h : s 1) : base 1 ∈ first.old.positive (enc s) := by
  simp only [first,leaf,mem_positive_pred1]
  exact ⟨⟨1,h,rfl⟩,1,by simp [base],rfl⟩

theorem selectFirst (s : Nat → Prop) : (first.old.positive (enc s)).Nonempty ↔ s 1 := by
  constructor
  · rintro ⟨p,h⟩
    simp only [first,leaf,mem_positive_pred1] at h
    obtain ⟨⟨i,u,rfl⟩,j,k,e1⟩ := h
    have e : j = i := by simpa [base] using k
    exact (e.symm.trans e1) ▸ u
  · intro h
    exact ⟨_,first_yes s h⟩

theorem start (s : Nat → Prop) (h : s 1) : (modal first).old.positive (enc s) = enc s := by
  ext p
  exact and_iff_left ((selectFirst s).mpr h)

theorem cover (s : Nat → Prop) (h : s 1) :
    ∀ p ∈ enc s, p ∈ lowerClosure (q.old.positive (enc s)) := by
  rintro _ ⟨i,_,rfl⟩
  apply mem_lowerClosure.mpr
  refine ⟨(base 1).update false (.some i),?_,?_⟩
  · change _ ∈ (first.old ⊙ reset.old).positive _
    rw [positive_conj]
    exact reset_hit _ _ (first_yes s h) i
  · refine Possibility.le_def.mpr ⟨rfl,?_⟩
    intro x
    cases x <;> simp [base]

theorem fire (s : Nat → Prop) (h : s 1) (k : ∃ i, s (4*i+2)) :
    gate.old.positive (enc s) = enc s := by
  obtain ⟨i,v⟩ := k
  have yes : witness.old.positive (enc s) = enc s := by
    have hit : (q.old.negative (enc s)).Nonempty := by
      change ((first.old ⊙ reset.old).negative _).Nonempty
      rw [cells]
      refine ⟨(base (4*i+2)).update false (.some 0),.inl (.inl (.inl (.inl ?_)))⟩
      apply reset_hit
      simp only [first,leaf,mem_negative_pred1]
      exact ⟨⟨_,v,rfl⟩,4*i+2,by simp [base],by omega⟩
    ext p
    exact and_iff_left hit
  have no : witness.old.negative (enc s) = enc s := by
    ext p
    exact and_iff_left (cover s h)
  change ((~witness.old) ⊙ witness.old).positive _ = _
  rw [positive_conj,positive_neg,no,yes]

theorem reduction_native :
    (∃ p, sat D p) ↔ ∃ s : Nat → Prop, (∀ x, s x → image (allowed D) x) ∧
      ((sentence D).old.positive (enc s)).Nonempty ∧
      (sentence D).new.run.positive (enc s) = ∅ := by
  have orig (s : Nat → Prop) : (sentence D).old.positive (enc s) =
      gate.old.positive ((modal first).old.positive (enc s)) ∪
      (badTest D).old.positive ((modal first).old.positive (enc s)) := by
    change ((modal first).old ⊙ (either gate (badTest D)).old).positive _ = _
    rw [positive_conj,unionOld gt (bt D)]
  have rev (s : Nat → Prop) (h : s 1) : (sentence D).new.run.positive (enc s) =
      (badTest D).new.run.positive (enc s) := by
    have e : (modal first).new.run.positive (enc s) = enc s := start s h
    rw [sentence,compose,e,unionNew gt (bt D),shut,Set.empty_union]
  constructor
  · intro satD
    obtain ⟨s,u,⟨h,k⟩,a⟩ := (encoded_sat D (fun _ => False)).mp satD
    refine ⟨s,u,?_,?_⟩
    · rw [orig,start s h,fire s h (k.resolve_right id)]
      exact ⟨_,.inl ⟨1,h,rfl⟩⟩
    · rw [rev s h]
      exact Set.eq_empty_of_forall_notMem fun p t => a ⟨h,((flags_native D s p).mp t).2⟩
  · rintro ⟨s,u,⟨p,t⟩,z⟩
    have h : s 1 := by
      by_contra v
      have e : (modal first).old.positive (enc s) = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ a => v ((selectFirst s).mp a.2)
      rw [orig,e,((gt.1 ∅).1.elim id id),(((bt D).1 ∅).1.elim id id)] at t
      simp at t
    rw [rev s h] at z
    apply (encoded_sat D (fun _ => True)).mpr
    exact ⟨s,u,⟨h,.inr trivial⟩,fun a => Set.notMem_empty _
      (z.subset ((flags_native D s (base 1)).mpr ⟨⟨1,h,rfl⟩,a.2⟩))⟩

def inputs := enc (image (allowed D))

theorem finite_inputs : (inputs D).Finite := by
  let k := 4*(D.last+1+m)
  have f := (Set.finite_range (fun i : Fin (k+1) => base i.val))
  apply f.subset
  rintro p ⟨_,⟨j,u,rfl⟩,rfl⟩
  exact ⟨⟨code j,Nat.lt_succ_of_le (bound D j u).2⟩,rfl⟩

/-- Selection ranges over every subset of an actual finite native team. -/
theorem subteam :
    (∃ p, sat D p) ↔ ∃ t ⊆ inputs D, ((sentence D).old.positive t).Nonempty ∧
      (sentence D).new.run.positive t = ∅ := by
  rw [reduction_native D]
  constructor
  · rintro ⟨s,u,h⟩
    exact ⟨enc s,fun _ ⟨i,k,e⟩ => ⟨i,u i k,e⟩,h⟩
  · rintro ⟨t,u,h⟩
    let s := fun i => base i ∈ t
    have e : enc s = t := by
      ext p
      constructor
      · rintro ⟨i,k,rfl⟩
        exact k
      · intro k
        obtain ⟨i,_,rfl⟩ := u k
        exact ⟨i,k,rfl⟩
    refine ⟨s,?_,by rw [e]; exact h⟩
    intro i k
    obtain ⟨j,b,r⟩ := u k
    have z := Miss.index i j (le_of_eq r)
    exact z.symm ▸ b

end
end Elliott2023.Reach.NativeSAT
