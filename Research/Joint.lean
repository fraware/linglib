module

public import Research.Repair

/-! A compositional alternative. Every constructor preserves separation
of positive and negative descendants of each input. Conflicting negative
outputs are discarded. Negation acts directly on the certified carrier. -/

@[expose] public section
open DynamicSemantics BilateralUpdate
namespace Elliott2023.Reach.Joint

variable {W V E : Type*}
abbrev Pt (W V E : Type*) := Possibility W V (Part E)

structure Model (W V E : Type*) where
  run : BilateralUpdate W V E
  separate : ∀ s p, p ∈ s → ∀ a ∈ run.positive s, p ≤ a →
      ∀ b ∈ run.negative s, p ≤ b → False
  disjoint : ∀ s p, p ∈ run.positive s → p ∉ run.negative s

noncomputable section

def prune (f : BilateralUpdate W V E) : Model W V E where
  run := { positive := f.positive
           negative := fun s => {b ∈ f.negative s | b ∉ f.positive s ∧
             ∀ p ∈ s, p ≤ b → ∀ a ∈ f.positive s, ¬ p ≤ a} }
  separate := fun _ p t a x y _ b z => b.2.2 p t z a x y
  disjoint := fun _ _ h n => n.2.1 h

def deny (f : Model W V E) : Model W V E where
  run := ~f.run
  separate := fun s p t a x y b z k => f.separate s p t b z k a x y
  disjoint := fun s p h n => f.disjoint s p n h

def thenDo (f g : Model W V E) := prune (f.run ⊙ g.run)
def alt (f g : Model W V E) := prune (Repair.modal f.run g.run)
def introduce [DecidableEq V] (x : V) (f : Model W V E) := prune (Repair.someAt x f.run)

def might (f : Model W V E) : Model W V E :=
  prune ⟨ fun s => {p ∈ s | (f.run.positive s).Nonempty},
        fun s => {p ∈ s | f.run.positive s = ∅ ∧
          ∀ q ∈ s, ∃ a ∈ f.run.negative s, q ≤ a}⟩

theorem involution (f : Model W V E) : deny (deny f) = f := rfl

theorem maximal (f : BilateralUpdate W V E) (g : Model W V E)
    (pos : g.run.positive = f.positive)
    (sub : ∀ s, g.run.negative s ⊆ f.negative s) (s) :
    g.run.negative s ⊆ (prune f).run.negative s := by
  intro b h
  refine ⟨sub s h,?_,?_⟩
  · exact fun a => g.disjoint s b (by rw [pos]; exact a) h
  · intro p t z a x y
    exact g.separate s p t a (by rw [pos]; exact x) y b h z

theorem egli [DecidableEq V] (f g : Model W V E) (x : V) (s) :
    (thenDo (introduce x f) g).run.positive s = (introduce x (thenDo f g)).run.positive s :=
  by simp only [thenDo, introduce, prune, positive_conj, Repair.someAt, exists_]

theorem possibility (f : Model W V E) (s) :
    (might f).run.positive s = {p ∈ s | (f.run.positive s).Nonempty} := rfl

theorem denial (f : Model W V E) (s) :
    (might f).run.negative s = {p ∈ s | ∀ q ∈ s, ∃ a ∈ f.run.negative s, q ≤ a} ∩
      {_q : Pt W V E | f.run.positive s = ∅} := by
  ext p
  constructor
  · exact fun h => ⟨⟨h.1.1,h.1.2.2⟩,h.1.2.1⟩
  · rintro ⟨⟨h,n⟩,e⟩
    have z : ¬ (f.run.positive s).Nonempty := fun a => a.ne_empty e
    exact ⟨⟨h,e,n⟩,fun a => z a.2,fun _ _ _ _ a => (z a.2).elim⟩

theorem choice (f g : Model W V E) (s) (p : Pt W V E) :
    p ∈ (might (alt f g)).run.positive s ↔ p ∈ s ∧
      (Repair.armL f.run g.run s).Nonempty ∧ (Repair.armR f.run g.run s).Nonempty := by
  constructor
  · rintro ⟨h,_,a,b,_⟩
    exact ⟨h,a,b⟩
  · rintro ⟨h,⟨q,a⟩,b⟩
    exact ⟨h,q,⟨q,a⟩,b,.inl a⟩

def fact (A : W → Prop) : Model W V E := prune (atom A)

theorem ordinary (A B : W → Prop) (s : Set (Pt W V E)) (p : Pt W V E) :
    p ∈ (might (alt (fact A) (fact B))).run.positive s ↔
      p ∈ s ∧ (∃ i ∈ s, A i.world) ∧ (∃ j ∈ s, B j.world) := by
  classical
  have neg (C : W → Prop) (t : Set (Pt W V E)) (q) :
      q ∈ (fact C).run.negative t ↔ q ∈ t ∧ ¬ C q.world := by
    constructor
    · exact fun h => mem_negative_atom.mp h.1
    · rintro ⟨h,n⟩
      refine ⟨mem_negative_atom.mpr ⟨h,n⟩,fun a => n (mem_positive_atom.mp a).2,?_⟩
      intro i _ z a b k
      have e := (Possibility.le_def.mp z).1.symm.trans (Possibility.le_def.mp k).1
      exact n (e.symm ▸ (mem_positive_atom.mp b).2)
  rw [choice]
  constructor
  · rintro ⟨t,⟨i,hi⟩,j,hj⟩
    refine ⟨t,⟨i,?_⟩,j,?_⟩
    · apply mem_positive_atom.mp
      rcases hi with (h|h)|h
      · exact (mem_positive_atom.mp h).1
      · exact (neg B _ _).mp h |>.1
      · exact h.1
    · rcases hj with (h|h)|h
      · obtain ⟨q,b⟩ := mem_positive_atom.mp h
        exact ⟨(mem_positive_atom.mp q).1,b⟩
      · obtain ⟨q,b⟩ := mem_positive_atom.mp h
        exact ⟨((neg A _ _).mp q).1,b⟩
      · obtain ⟨q,b⟩ := mem_positive_atom.mp h
        exact ⟨q.1,b⟩
  · rintro ⟨t,⟨i,u,a⟩,j,v,b⟩
    refine ⟨t,⟨i,?_⟩,j,?_⟩
    · have h : i ∈ (fact A).run.positive s := mem_positive_atom.mpr ⟨u,a⟩
      by_cases k : B i.world
      · exact .inl (.inl (mem_positive_atom.mpr ⟨h,k⟩))
      · exact .inl (.inr ((neg B _ _).mpr ⟨h,k⟩))
    · by_cases k : A j.world
      · exact .inl (.inl (mem_positive_atom.mpr ⟨mem_positive_atom.mpr ⟨v,k⟩,b⟩))
      · exact .inl (.inr (mem_positive_atom.mpr ⟨(neg A _ _).mpr ⟨v,k⟩,b⟩))

end
end Elliott2023.Reach.Joint
