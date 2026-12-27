import Research.Abstract

open DynamicSemantics BilateralUpdate
namespace Elliott2023.Reach.Policies
open Joint Abstract
variable {W V E : Type}
abbrev S (W V E : Type) := Set (Pt W V E)

/-- Simultaneous specifications on the two signs of any update.
D is the class of contexts under test. -/
def matchesBoth (D P N : S W V E → Prop) (f : BilateralUpdate W V E) :=
  (∃ m : Model W V E, m.run = f) ∧ ∀ s, D s → s.Nonempty →
    ((f.positive s).Nonempty ↔ P s) ∧ ((f.negative s).Nonempty ↔ N s)

theorem all_signs (D P N : S W V E → Prop) (f : BilateralUpdate W V E) :
    matchesBoth D P N f ↔
      (∀ e, pos f e → ¬ neg f e) ∧
      ∀ s, D s → s.Nonempty →
        (P s → (f.positive s).Nonempty) ∧ (N s → (f.negative s).Nonempty) ∧
        (¬ P s → f.positive s = ∅) ∧ (¬ N s → f.negative s = ∅) := by
  unfold matchesBoth
  rw [certified]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro s
  apply forall_congr'
  intro _
  apply forall_congr'
  intro _
  rw [← Set.not_nonempty_iff_eq_empty,← Set.not_nonempty_iff_eq_empty]
  tauto

/-- All negative deletions preserving a given positive kernel.
No assumptions on whether raw assignments have parents. -/
theorem envelope (r : BilateralUpdate W V E) (n : S W V E → S W V E) :
    ((∃ m : Model W V E, m.run = ⟨r.positive,n⟩) ∧ (∀ s, n s ⊆ r.negative s)) ↔
      ∀ s, n s ⊆ (prune r).run.negative s := by
  constructor
  · rintro ⟨⟨m,h⟩,k⟩ s
    have t := maximal r m (by rw [h]) (by rw [h]; exact k) s
    rw [h] at t
    exact t
  · intro h
    exact ⟨⟨⟨⟨r.positive,n⟩,fun s p t i a u j b v =>
      (prune r).separate s p t i a u j (h s b) v,
      fun s p a b => (prune r).disjoint s p a (h s b)⟩,rfl⟩,
      fun s _ b => (h s b).1⟩

theorem modal_iff (m n : Model W V E) (s : S W V E) :
    (might m).run.positive s = (might n).run.positive s ↔
      (s.Nonempty → ((m.run.positive s).Nonempty ↔ (n.run.positive s).Nonempty)) := by
  constructor
  · rintro h ⟨p,hp⟩
    constructor
    · intro a
      have t : p ∈ (might n).run.positive s := h ▸ (show p ∈ (might m).run.positive s from ⟨hp,a⟩)
      exact t.2
    · intro a
      have t : p ∈ (might m).run.positive s := h.symm ▸ (show p ∈ (might n).run.positive s from ⟨hp,a⟩)
      exact t.2
  · intro h
    ext p
    exact ⟨fun t => ⟨t.1,(h ⟨p,t.1⟩).mp t.2⟩,fun t => ⟨t.1,(h ⟨p,t.1⟩).mpr t.2⟩⟩

/-- Arbitrary certified replacements d (disjunction), c (conjunction).
Only their outer occurrences vary. -/
theorem both_fc [DecidableEq V] [Nonempty E] (x : V) (R B : E → W → Prop)
    (d c : Model W V E) (s : S W V E) (fresh : State.Novel s x) :
    let a := someR x R
    let b := testAt x B
    let target := (thenDo (might (deny a)) (might (thenDo a b))).run.positive s
    ((might d).run.positive s = target ∧ (might (deny c)).run.positive s = target) ↔
      (s.Nonempty → ((d.run.positive s).Nonempty ↔
        ((alt (deny a) b).run.positive s).Nonempty) ∧
        ((c.run.negative s).Nonempty ↔ ((gated a (deny b)).run.negative s).Nonempty)) := by
  intro a b target
  have t : (might (alt (deny a) b)).run.positive s = target := free_choice x R B s fresh
  have u : (might (deny (gated a (deny b)))).run.positive s = target :=
    (dual_anaphora x R B s fresh).trans t
  rw [← t, modal_iff, modal_iff]
  have v := (modal_iff _ _ _).mp (u.trans t.symm)
  exact ⟨fun h z => ⟨h.1 z,(h.2 z).trans (v z).symm⟩,
    fun h => ⟨fun z => (h z).1,fun z => ((h z).2).trans (v z)⟩⟩

end Elliott2023.Reach.Policies
