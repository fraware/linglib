import Research.Gaps

open DynamicSemantics BilateralUpdate
namespace Elliott2023.Reach.StrictXIV
open Gaps Joint

variable {W V E K : Type} (s : Set (Pt W V E)) (slot : K → V) (P : K → E → W → Prop)

def signs : Signs (↥s) K where
  yes i k := ∃ e ∈ i.val.assignment (slot k), P k e i.val.world
  no i k := ∃ e ∈ i.val.assignment (slot k), ¬ P k e i.val.world
  disjoint := by
    rintro i k ⟨e,u,f⟩ ⟨d,v,g⟩
    cases Part.mem_unique u v
    exact f g
  up := by
    rintro i j k t ⟨e,u,f⟩
    change i.val ≤ j.val at t
    exact ⟨e,t.2 _ e u,by rw [← t.1]; exact f⟩
  down := by
    rintro i j k t ⟨e,u,f⟩
    change i.val ≤ j.val at t
    exact ⟨e,t.2 _ e u,by rw [← t.1]; exact f⟩

theorem positive (i : ↥s) (k) :
    (signs s slot P).yes i k ↔ i.val ∈ (pred1 (P k) (slot k)).positive s := by
  rw [mem_positive_pred1]
  exact (and_iff_right i.property).symm

theorem negative (i : ↥s) (k) :
    (signs s slot P).no i k ↔ i.val ∈ (pred1 (P k) (slot k)).negative s := by
  rw [mem_negative_pred1]
  exact (and_iff_right i.property).symm

theorem undefined (i : ↥s) (k) :
    (¬ (signs s slot P).yes i k ∧ ¬ (signs s slot P).no i k) ↔
      slot k ∉ i.val.domain := by
  rw [Possibility.mem_domain,← Part.eq_none_iff',Part.eq_none_iff]
  constructor
  · intro h e u
    by_cases b : P k e i.val.world
    · exact h.1 ⟨e,u,b⟩
    · exact h.2 ⟨e,u,b⟩
  · exact fun h => ⟨fun ⟨e,u,_⟩ => h e u,fun ⟨e,u,_⟩ => h e u⟩

theorem strictFive (wf : WellFounded ((· < ·) : ↥s → ↥s → Prop))
    (limit : ∀ i : ↥s, floorRow i → ∀ k, slot k ∉ i.val.domain →
      ∀ j, slot j ∉ i.val.domain → j ≠ k →
        ∀ l, slot l ∉ i.val.domain → l = k ∨ l = j)
    (w : win (signs s slot P) Set.univ) : small (signs s slot P) := by
  apply five wf _ w
  exact fun i h k a b j c d e l f g =>
    limit i h k ((undefined s slot P i k).mp ⟨a,b⟩)
      j ((undefined s slot P i j).mp ⟨c,d⟩) e l ((undefined s slot P i l).mp ⟨f,g⟩)

end Elliott2023.Reach.StrictXIV
