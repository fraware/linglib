import Research.NativeSAT
import Research.FiniteFilter

/- Finite-carrier version of NativeSAT. Each outgoing edge, including
an edge outside the chosen interval, also contributes a dummy edge. -/
open DynamicSemantics BilateralUpdate
namespace Elliott2023.Reach.FiniteSAT
open Joint BoxTests NativeXIII FiniteFilter Fixed Coding
open NativeSAT (ab ba plus minus)
noncomputable section

structure Pair (B : Nat) where
  old : BilateralUpdate Unit Bool (Fin (B+1))
  new : Model Unit Bool (Fin (B+1))

section
variable {B : Nat}
local notation "Point" => Pt Unit Bool (Fin (B+1))
local notation "TeamN" => Set Point
local notation "Raw" => BilateralUpdate Unit Bool (Fin (B+1))
def both (a b : (Pair B)) : (Pair B) := ⟨a.old ⊙ b.old,thenDo a.new b.new⟩
def inv (a : (Pair B)) : (Pair B) := ⟨~a.old,deny a.new⟩
def either (a b : (Pair B)) : (Pair B) := inv (both (inv a) (inv b))
def modal (a : (Pair B)) : (Pair B) := ⟨possible a.old,might a.new⟩
def bind (x : Bool) (a : (Pair B)) : (Pair B) := ⟨exists_ x a.old,introduce x a.new⟩
def leaf (a : Raw) : (Pair B) := ⟨a,prune a⟩
def missing (r : Fin (B+1) → Fin (B+1) → Prop) : (Pair B) :=
  inv (bind true (both (leaf (pred2 (fun x z _ => x = z) false true))
    (bind false (leaf (pred2 (fun z x _ => r z x) true false)))))

def stateTest (a : (Pair B)) := BoxTests.test a.old ∧ BoxTests.test a.new.run

theorem flip {a : (Pair B)} (h : stateTest a) : stateTest (inv a) :=
  ⟨fun s => ⟨(h.1 s).2,(h.1 s).1⟩,fun s => ⟨(h.2 s).2,(h.2 s).1⟩⟩

theorem seq {a b : (Pair B)} (h : stateTest a) (k : stateTest b) : stateTest (both a b) :=
  ⟨seqTest h.1 k.1,pruneTest (seqTest h.2 k.2)⟩

theorem altTest {a b : (Pair B)} (h : stateTest a) (k : stateTest b) : stateTest (either a b) :=
  flip (seq (flip h) (flip k))

theorem mt (a : (Pair B)) : stateTest (modal a) :=
  ⟨fun s => ⟨(rawTest (~a.old) s).2,(rawTest (~a.old) s).1⟩,modalTest _⟩

theorem unionNew {a b : (Pair B)} (h : stateTest a) (k : stateTest b) (t : TeamN) :
    (either a b).new.run.positive t = a.new.run.positive t ∪ b.new.run.positive t :=
  seqNegative (m := (inv a).new) (n := (inv b).new) (flip h).2 (flip k).2 t

theorem unionOld {a b : (Pair B)} (h : stateTest a) (k : stateTest b) (t : TeamN) :
    (either a b).old.positive t = a.old.positive t ∪ b.old.positive t :=
  BoxTests.negative (flip h).1 (flip k).1 t

theorem compose (a b : (Pair B)) (s : TeamN) :
    (both a b).new.run.positive s = b.new.run.positive (a.new.run.positive s) :=
  positive_conj

theorem liftModal (a : (Pair B)) (t : TeamN) (p : Point) :
    p ∈ (modal a).new.run.positive t ↔ p ∈ t ∧ (a.new.run.positive t).Nonempty := Iff.rfl


end

variable {m : Nat} (D : Input (Fin m))
def cap := 4*(D.last+1+m)
abbrev E := Fin (cap D+1)
local notation "Point" => Pt Unit Bool (E D)
local notation "TeamN" => Set Point

def good (s : Nat → Prop) := ∀ i, s i → 0 < i ∧ i ≤ cap D
def cut (s : Nat → Prop) (i : E D) := s i.val
def team (s : Nat → Prop) := enc (cut D s)
def clip (r : Nat → Nat → Prop) (i j : E D) :=
  r i.val j.val ∨ (j.val = 0 ∧ ∃ k, r i.val k)

theorem support (s : Nat → Prop) (u : ∀ i, s i → image (allowed D) i) : good D s := by
  intro i h
  obtain ⟨j,t,rfl⟩ := u i h
  exact bound D j t

theorem closed {s : Nat → Prop} (h : good D s) (r) : good D (miss r s) :=
  fun i u => h i u.1

theorem runMiss (r : Nat → Nat → Prop) (s : Nat → Prop) (h : good D s) :
    (missing (clip D r)).new.run.positive (team D s) = team D (miss r s) := by
  unfold team
  change (deny (query (clip D r))).run.positive _ = _
  rw [FiniteFilter.filter]
  apply congrArg enc
  funext i
  apply propext
  constructor
  · rintro ⟨u,v,w⟩
    refine ⟨u,fun k t => v 0 (.inr ⟨rfl,k,t⟩),?_⟩
    exact fun j p t => w ⟨j,Nat.lt_succ_of_le (h j p).2⟩ p (.inl t)
  · rintro ⟨u,v,w⟩
    refine ⟨u,?_,?_⟩
    · rintro j (t|⟨_,k,t⟩)
      exacts [v j.val t,v k t]
    · rintro j p (t|⟨e,_⟩)
      · exact w j.val p t
      · exact (Nat.ne_of_gt (h _ u).1) e

theorem existsEnc (s : Nat → Prop) (h : good D s) : (team D s).Nonempty ↔ ∃ i, s i := by
  constructor
  · rintro ⟨_,i,t,_⟩; exact ⟨i.val,t⟩
  · rintro ⟨i,t⟩; exact ⟨_,⟨i,Nat.lt_succ_of_le (h _ t).2⟩,t,rfl⟩

def badTest := either (modal (missing (clip D (ab m)))) (either (modal (missing (clip D (ba D))))
  (either (modal (missing (clip D (plus D))))
    (modal (both (missing (clip D (liftRel (conflict (m := m))))) (missing (clip D (minus D)))))))

theorem bt : stateTest (badTest D) :=
  altTest (mt _) (altTest (mt _) (altTest (mt _) (mt _)))

theorem flags_native (s : Nat → Prop) (h : good D s) (p : Point) :
    p ∈ (badTest D).new.run.positive (team D s) ↔ p ∈ team D s ∧ flags D s := by
  rw [badTest,unionNew (mt _) (altTest (mt _) (altTest (mt _) (mt _))),
    unionNew (mt _) (altTest (mt _) (mt _)),unionNew (mt _) (mt _)]
  simp only [Set.mem_union,liftModal,compose,runMiss D _ s h,
    runMiss D _ _ (closed D h _),existsEnc D _ (closed D h _),
    existsEnc D _ (closed D (closed D h _) _),flags,Coding.test,ab,ba,plus,minus]
  tauto

def one : E D := ⟨1,by unfold cap; omega⟩
def first : Pair (cap D) := leaf (pred1 (fun i _ => i = one D) false)
def reset : Pair (cap D) := bind false (leaf (atom (fun _ => True)))
def q := both (first D) (reset D)
def witness := modal (inv (q D))
def gate := both (inv (witness D)) (witness D)
def sentence := both (modal (first D)) (either (gate D) (badTest D))
theorem gt : stateTest (gate D) := seq (flip (mt _)) (mt _)

theorem shut (t : TeamN) : (gate D).new.run.positive t = ∅ := by
  rw [gate,compose]
  change (witness D).new.run.positive ((witness D).new.run.negative t) = ∅
  have hw : stateTest (witness D) := mt _
  rcases (hw.2 t).2 with e|e
  · rw [e]
    exact Set.eq_empty_of_forall_notMem fun p a =>
      (witness D).new.disjoint t p a (e.symm ▸ (liftModal (inv (q D)) t p |>.mp a).1 : p ∈ (witness D).new.run.negative t)
  · rw [e]
    exact ((mt (inv (q D))).2 ∅).1.elim id id

theorem reset_hit (t : TeamN) (p : Point) (h : p ∈ t) (i : E D) :
    p.update false (.some i) ∈ (reset D).old.positive t := by
  change _ ∈ (atom (fun _ : Unit => True)).positive (State.randomAssign t false)
  exact mem_positive_atom.mpr ⟨⟨p,h,i,rfl⟩,trivial⟩

theorem first_yes (s : Nat → Prop) (h : s 1) : base (one D) ∈ (first D).old.positive (team D s) := by
  simp only [first,leaf,mem_positive_pred1]
  exact ⟨⟨one D,h,rfl⟩,one D,by simp [base],rfl⟩

theorem selectFirst (s : Nat → Prop) : ((first D).old.positive (team D s)).Nonempty ↔ s 1 := by
  constructor
  · rintro ⟨p,h⟩
    simp only [first,leaf,mem_positive_pred1] at h
    obtain ⟨⟨i,u,rfl⟩,j,k,e1⟩ := h
    have e : j = i := by simpa [base] using k
    have z := e.symm.trans e1
    subst i; subst j; exact u
  · intro h
    exact ⟨_,first_yes D s h⟩

theorem start (s : Nat → Prop) (h : s 1) : (modal (first D)).old.positive (team D s) = team D s := by
  ext p
  exact and_iff_left ((selectFirst D s).mpr h)

theorem cover (s : Nat → Prop) (h : s 1) :
    ∀ p ∈ team D s, p ∈ lowerClosure ((q D).old.positive (team D s)) := by
  rintro _ ⟨i,_,rfl⟩
  apply mem_lowerClosure.mpr
  refine ⟨(base (one D)).update false (.some i),?_,?_⟩
  · change _ ∈ ((first D).old ⊙ (reset D).old).positive _
    rw [positive_conj]
    exact reset_hit D _ _ (first_yes D s h) i
  · refine Possibility.le_def.mpr ⟨rfl,?_⟩
    intro x
    cases x <;> simp [base]

theorem fire (s : Nat → Prop) (u : good D s) (h : s 1) (k : ∃ i, s (4*i+2)) :
    (gate D).old.positive (team D s) = team D s := by
  obtain ⟨i,v⟩ := k
  let j : E D := ⟨4*i+2, Nat.lt_succ_of_le (u _ v).2⟩
  have yes : (witness D).old.positive (team D s) = team D s := by
    have hit : ((q D).old.negative (team D s)).Nonempty := by
      change (((first D).old ⊙ (reset D).old).negative _).Nonempty
      rw [cells]
      refine ⟨(base j).update false (.some 0),.inl (.inl (.inl (.inl ?_)))⟩
      apply reset_hit D
      simp only [first,leaf,mem_negative_pred1]
      refine ⟨⟨j,v,rfl⟩,j,by simp [base],?_⟩
      intro e
      have f : 4*i+2 = 1 := congrArg Fin.val e
      omega
    ext p
    exact and_iff_left hit
  have no : (witness D).old.negative (team D s) = team D s := by
    ext p
    exact and_iff_left (cover D s h)
  change ((~(witness D).old) ⊙ (witness D).old).positive _ = _
  rw [positive_conj,positive_neg,no,yes]

theorem reduction :
    (∃ p, sat D p) ↔ ∃ s : Nat → Prop, (∀ x, s x → image (allowed D) x) ∧
      ((sentence D).old.positive (team D s)).Nonempty ∧
      (sentence D).new.run.positive (team D s) = ∅ := by
  have orig (s : Nat → Prop) : (sentence D).old.positive (team D s) =
      (gate D).old.positive ((modal (first D)).old.positive (team D s)) ∪
      (badTest D).old.positive ((modal (first D)).old.positive (team D s)) := by
    change ((modal (first D)).old ⊙ (either (gate D) (badTest D)).old).positive _ = _
    rw [positive_conj,unionOld (gt D) (bt D)]
  have rev (s : Nat → Prop) (h : s 1) : (sentence D).new.run.positive (team D s) =
      (badTest D).new.run.positive (team D s) := by
    have e : (modal (first D)).new.run.positive (team D s) = team D s := start D s h
    rw [sentence,compose,e,unionNew (gt D) (bt D),shut,Set.empty_union]
  constructor
  · intro satD
    obtain ⟨s,u,⟨h,k⟩,a⟩ := (encoded_sat D (fun _ => False)).mp satD
    refine ⟨s,u,?_,?_⟩
    · rw [orig,start D s h,fire D s (support D s u) h (k.resolve_right id)]
      exact ⟨_,.inl ⟨one D,h,rfl⟩⟩
    · rw [rev s h]
      exact Set.eq_empty_of_forall_notMem fun p t =>
        a ⟨h,((flags_native D s (support D s u) p).mp t).2⟩
  · rintro ⟨s,u,⟨p,t⟩,z⟩
    have h : s 1 := by
      by_contra v
      have e : (modal (first D)).old.positive (team D s) = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ a => v ((selectFirst D s).mp a.2)
      rw [orig,e,(((gt D).1 ∅).1.elim id id),(((bt D).1 ∅).1.elim id id)] at t
      simp at t
    rw [rev s h] at z
    apply (encoded_sat D (fun _ => True)).mpr
    exact ⟨s,u,⟨h,.inr trivial⟩,fun a => Set.notMem_empty _
      (z.subset ((flags_native D s (support D s u) (base (one D))).mpr ⟨⟨one D,h,rfl⟩,a.2⟩))⟩

def inputs := team D (image (allowed D))

theorem subteam :
    (∃ p, sat D p) ↔ ∃ t ⊆ inputs D, ((sentence D).old.positive t).Nonempty ∧
      (sentence D).new.run.positive t = ∅ := by
  rw [reduction D]
  constructor
  · rintro ⟨s,u,h⟩
    exact ⟨team D s,fun _ ⟨i,k,e⟩ => ⟨i,u _ k,e⟩,h⟩
  · rintro ⟨t,u,h⟩
    let s := fun i : Nat => ∃ j : E D, j.val = i ∧ base j ∈ t
    have e : team D s = t := by
      ext p
      constructor
      · rintro ⟨i,⟨j,a,k⟩,rfl⟩
        cases Fin.ext a
        exact k
      · intro k
        obtain ⟨i,_,rfl⟩ := u k
        exact ⟨i,⟨i,rfl,k⟩,rfl⟩
    refine ⟨s,?_,by rw [e]; exact h⟩
    rintro _ ⟨i,rfl,k⟩
    obtain ⟨j,b,r⟩ := u k
    cases FiniteFilter.index i j (le_of_eq r)
    exact b

end
end Elliott2023.Reach.FiniteSAT
