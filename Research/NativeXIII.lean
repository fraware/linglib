import Research.BoxTests

open DynamicSemantics BilateralUpdate
namespace Elliott2023.Reach.NativeXIII
open Joint BoxTests
noncomputable section
variable {W V E : Type}
abbrev U := BilateralUpdate
abbrev Team (W V E : Type) := Set (Pt W V E)

def possible (f : U W V E) := ~(raw (~f))
def oldScope (f : U W V E) (P : W → Prop) :=
  possible f ⊙ (possible (atom P) ⊙ possible (atom (fun w => ¬ P w)))
def mix (P : W → Prop) : Model W V E :=
  thenDo (might (fact P)) (might (fact (fun w => ¬ P w)))
def newScope (g : Model W V E) (P : W → Prop) :=
  thenDo (might g) (mix P)

def splitWorld (P : W → Prop) (s : Team W V E) :=
  (∃ i ∈ s, P i.world) ∧ ∃ j ∈ s, ¬ P j.world

variable (f : U W V E) (g : Model W V E) (P : W → Prop) (s : Team W V E)

theorem pos (p : Pt W V E) :
    p ∈ (possible f).positive s ↔ p ∈ s ∧ (f.positive s).Nonempty := Iff.rfl

theorem pooled (p : Pt W V E) :
    p ∈ (oldScope f P).positive s ↔ p ∈ s ∧ (f.positive s).Nonempty ∧ splitWorld P s := by
  simp only [oldScope,positive_conj,pos,Set.nonempty_def,mem_positive_atom,splitWorld]
  grind

theorem joint (p : Pt W V E) :
    p ∈ (newScope g P).run.positive s ↔ p ∈ s ∧ (g.run.positive s).Nonempty ∧ splitWorld P s := by
  simp only [newScope,mix,thenDo,prune,positive_conj,possibility,fact,Set.mem_ofPred_eq,
    Set.nonempty_def,mem_positive_atom,splitWorld]
  grind

theorem modalTest : test (might g).run := by
  intro t
  constructor
  · rw [possibility]
    by_cases h : (g.run.positive t).Nonempty <;> simp [h]
  · exact (boxTest (deny g) t).1

theorem mixTest : test (mix (V := V) (E := E) P).run :=
  pruneTest (seqTest (modalTest _) (modalTest _))

theorem absent (h : ∀ i ∈ s, ¬ P i.world) :
    (might (fact P)).run.negative s = s := by
  rw [denial]
  have z : (fact P).run.positive s = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro i a
    exact h i (mem_positive_atom.mp a).1 (mem_positive_atom.mp a).2
  ext i
  constructor
  · exact fun a => a.1.1
  intro u
  refine ⟨⟨u,fun j v => ⟨j,?_,le_rfl⟩⟩,z⟩
  exact ⟨mem_negative_atom.mpr ⟨v,h j v⟩,fun a => h j v (mem_positive_atom.mp a).2,
    fun _ _ _ _ a _ => h _ (mem_positive_atom.mp a).1 (mem_positive_atom.mp a).2⟩

theorem single (h : ¬ splitWorld P s) :
    (newScope g P).run.positive s = ∅ ∧ (newScope g P).run.negative s = s := by
  constructor
  · exact Set.eq_empty_of_forall_notMem fun p t => h ((joint g P s p).mp t).2.2
  rw [newScope,seqNegative (modalTest g) (mixTest P),mix,
      seqNegative (modalTest _) (modalTest _)]
  have sub (a : Model W V E) : (might a).run.negative s ⊆ s :=
    fun _ t => t.1.1
  apply Set.Subset.antisymm (Set.union_subset (sub _) (Set.union_subset (sub _) (sub _)))
  intro i u
  right
  by_cases t : ∃ j ∈ s, P j.world
  · right
    rw [absent _ _ (fun j v a => h ⟨t,j,v,a⟩)]
    exact u
  · left
    rw [absent _ _ (fun j v a => t ⟨j,v,a⟩)]
    exact u

variable [DecidableEq V] [Nonempty E] (x : V)
theorem fibre (p : Pt W V E) :
    let t := State.randomAssign ({p} : Team W V E) x
    (newScope g P).run.positive t = ∅ ∧ ((newScope g P).run.negative t).Nonempty := by
  intro t
  have h : ¬ splitWorld P t := by
    rintro ⟨⟨_,⟨q,hq,_,rfl⟩,a⟩,_,⟨r,hr,_,rfl⟩,b⟩
    change q = p at hq
    change r = p at hr
    subst q r
    exact b a
  obtain ⟨e⟩ := ‹Nonempty E›
  rw [(single g P t h).2]
  exact ⟨(single g P t h).1,_,p,rfl,e,rfl⟩

def reversal (a b : U W V E) (t : Team W V E) (x : V) :=
  a.positive t = State.randomAssign t x ∧ a.negative t = ∅ ∧
  b.positive t = ∅ ∧ b.negative t = t

theorem root (ne : s.Nonempty) (fresh : ∀ p ∈ s, x ∉ p.domain) :
    let t := State.randomAssign s x
    reversal (exists_ x (oldScope f P)) (introduce x (newScope g P)).run s x ↔
      splitWorld P t ∧ (f.positive t).Nonempty ∧ ¬ (g.run.positive t).Nonempty := by
  intro t
  obtain ⟨e⟩ := ‹Nonempty E›
  obtain ⟨i,u⟩ := ne
  have k : i.update x (.some e) ∈ t := ⟨i,u,e,rfl⟩
  constructor
  · rintro ⟨a,_,b,_⟩
    change (oldScope f P).positive t = t at a
    change (newScope g P).run.positive t = ∅ at b
    obtain ⟨_,hit,m⟩ := (pooled f P t _).mp (a.symm ▸ k : i.update x (.some e) ∈ (oldScope f P).positive t)
    exact ⟨m,hit,fun r => Set.notMem_empty _ (b.subset ((joint g P t _).mpr ⟨k,r,m⟩))⟩
  · rintro ⟨m,a,b⟩
    have old : (oldScope f P).positive t = t := by ext; simp [pooled,a,m]
    have new : (newScope g P).run.positive t = ∅ :=
      Set.eq_empty_of_forall_notMem fun p h => b ((joint g P t p).mp h).2.1
    refine ⟨old,?_,new,?_⟩
    · apply Set.eq_empty_of_forall_notMem
      intro p h
      apply h.2.1
      apply mem_lowerClosure.mpr
      refine ⟨p.update x (.some e),?_,Possibility.le_update_of_notMem (fresh p h.1) _⟩
      change _ ∈ (oldScope f P).positive t
      rw [old]
      exact ⟨p,h.1,e,rfl⟩
    · ext p
      constructor
      · exact fun h => h.1.1
      intro h
      exact ⟨⟨h,fibre g P x p⟩,fun z => Set.notMem_empty _ (new.subset z),
        fun _ _ _ _ z _ => Set.notMem_empty _ (new.subset z)⟩
end
end Elliott2023.Reach.NativeXIII
