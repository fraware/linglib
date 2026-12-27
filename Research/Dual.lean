module

public import Research.Anaphora

/-! A conjunction with the (132) gate, taking the two contributions
by sign duality, followed by the same separation rule as before. -/
@[expose] public section
open DynamicSemantics BilateralUpdate
namespace Elliott2023.Reach.Joint

variable {W V E : Type*}

noncomputable def gated (f g : Model W V E) : Model W V E :=
  prune (~(Repair.modal (~f.run) (~g.run)))

theorem gated_positive (f g : Model W V E) (s) :
    (gated f g).run.positive s = (thenDo f g).run.positive s :=
  (positive_conj (φ := f.run) (ψ := g.run) (s := s)).symm

theorem gated_egli [DecidableEq V] (f g : Model W V E) (x : V) (s) :
    (gated (introduce x f) g).run.positive s = (introduce x (gated f g)).run.positive s := rfl

theorem dual_forward (f g : Model W V E) (s) :
    (might (deny (gated f g))).run.positive s ⊆
      (might (alt (deny f) (deny g))).run.positive s := by
  rintro p ⟨h,a,t⟩
  exact ⟨h,a,t.1⟩

variable [DecidableEq V] [Nonempty E] (x : V) (R B : E → W → Prop)
  (s : Set (Pt W V E))

/-- The nonreader contribution is never deleted by positive priority:
the raw positive conjunct needs an R witness in the same world. -/
theorem dual_anaphora (fresh : State.Novel s x) :
    (might (deny (gated (someR x R) (deny (testAt x B))))).run.positive s =
      (might (alt (deny (someR x R)) (testAt x B))).run.positive s := by
  refine Set.Subset.antisymm (dual_forward _ _ _) ?_
  intro p h
  obtain ⟨t,⟨i,u,n⟩,_⟩ := (anaphoric x R B s fresh p).mp h
  obtain ⟨_,l,r⟩ := (choice _ _ s p).mp h
  let f := (deny (someR x R)).run
  let g := (testAt x B).run
  have hi : i ∈ f.positive s := (absent x R s i).mpr ⟨u,n⟩
  have left : i ∈ Repair.armL f g s := by
    refine .inr ⟨hi,?_,?_⟩
    · rintro ⟨q,a,_⟩
      obtain ⟨k,_,d,_⟩ := mem_positive_pred1.mp a
      exact fresh q k.1.1 d.fst
    · rintro ⟨q,a,_⟩
      obtain ⟨k,_,d,_⟩ := mem_negative_pred1.mp a.1
      exact fresh q k.1.1 d.fst
  have dis (b : Pt W V E) (m : b ∈ g.negative (f.negative s)) : b.world ≠ i.world := by
    obtain ⟨k,_⟩ := mem_negative_pred1.mp m.1
    obtain ⟨_,d,_,a⟩ := mem_positive_pred1.mp k
    exact fun e => n d (e ▸ a)
  refine ⟨t,i,⟨l,r,.inl left⟩,fun a => dis _ a rfl,?_⟩
  intro j _ k b m z
  exact dis b m ((Possibility.le_def.mp z).1.symm.trans (Possibility.le_def.mp k).1)

theorem negative_free_choice (fresh : State.Novel s x) :
    (might (deny (gated (someR x R) (deny (testAt x B))))).run.positive s =
      (gated (might (deny (someR x R)))
        (might (gated (someR x R) (testAt x B)))).run.positive s := by
  rw [dual_anaphora x R B s fresh,free_choice x R B s fresh,gated_positive]
  simp only [thenDo,prune,positive_conj,possibility,gated,Repair.modal,positive_neg,negative_neg]

end Elliott2023.Reach.Joint

namespace Elliott2023.Reach.Joint
variable {W V E : Type*}

/-- Any alternative conjunction keeping positive sequencing must
sacrifice the full assignment-level dual on a shared-parent conflict.
This restriction is independent of the chosen pruning algorithm. -/
theorem dual_limit (f g c : Model W V E) (s : Set (Pt W V E))
    (seqEq : c.run.positive s = g.run.positive (f.run.positive s))
    {i a b : Pt W V E} (h : i ∈ s)
    (pos : a ∈ g.run.positive (f.run.positive s)) (pa : i ≤ a)
    (neg : b ∈ (alt (deny f) (deny g)).run.positive s) (pb : i ≤ b) :
    (deny c).run.positive s ≠ (alt (deny f) (deny g)).run.positive s := by
  intro eq
  exact c.separate s i h a (seqEq.symm ▸ pos) pa b (show b ∈ (deny c).run.positive s by rw [eq]; exact neg) pb

end Elliott2023.Reach.Joint
