module

public import Research.Boundary

/-!
# An existential with a negated existential in its scope

Start at a single empty assignment. Both variables are bound once. We compare
nonemptiness of the positive output for a fixed logical form, changing only
the denial clause for the inner existential.
-/

@[expose] public section

open DynamicSemantics BilateralUpdate
namespace Elliott2023.Reach.Scope

variable {W V E : Type*} [DecidableEq V] {x y : V} (w : W) (A : E → W → Prop) (R : E → E → W → Prop)

/-- The input to the inner existential in ∃y (A(y) ∧ ¬∃x R(x,y)). -/
noncomputable def candidates (y : V) :=
  (exists_ y (pred1 A y)).positive {(Possibility.bot w : Possibility W V (Part E))}

private theorem mem {p : Possibility W V (Part E)} :
    p ∈ candidates w A y ↔ ∃ a, A a w ∧ p = (Possibility.bot w).update y (.some a) := by
  constructor
  · intro hp
    obtain ⟨⟨q, rfl, b, rfl⟩, a, ha, hA⟩ := mem_positive_pred1.mp hp
    obtain rfl : a = b := by simpa using ha
    exact ⟨_, hA, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact mem_positive_pred1.mpr ⟨⟨_, rfl, a, rfl⟩, a, by simp, ha⟩

private theorem uniform : State.UniformAt {y} (candidates w A y) := by
  intro p hp
  obtain ⟨_, _, rfl⟩ := (mem w A).mp hp
  simp [Possibility.domain_update_some]

/-- With value preservation a single A with no related individual suffices. -/
theorem local_iff [Nonempty E] (hy : y ≠ x) :
    ((exists_ y (pred1 A y ⊙ ~(exists_ x (pred2 R x y)))).positive
      {Possibility.bot w}).Nonempty ↔ ∃ a, A a w ∧ ∀ d, ¬ R d a w := by
  simp only [exists_, positive_conj, positive_neg]
  change ((exists_ x (pred2 R x y)).negative (candidates w A y)).Nonempty ↔ _
  rw [negative_exists_pred2 R (uniform w A) (Ne.symm hy) hy]
  constructor
  · rintro ⟨p, hp, a, ha, h⟩
    obtain ⟨b, hb, rfl⟩ := (mem w A).mp hp
    obtain rfl : a = b := by simpa using ha
    exact ⟨_, hb, h⟩
  · rintro ⟨a, ha, h⟩
    exact ⟨_, (mem w A).mpr ⟨a, ha, rfl⟩, a, by simp, h⟩

/-- Domain-only descent and projection to worlds agree here because each candidate
has the same domain and each atomic outcome extends a candidate's domain. -/
theorem domains_eq_worlds (x y : V) :
    Domains.denial (candidates w A y) x y R = Worlds.denial (candidates w A y) x y R := by
  ext p
  have aux (hp : p ∈ candidates w A y) (t : Set (Possibility W V (Part E)))
      (ht : t ⊆ State.randomAssign (candidates w A y) x) :
      Domains.subsists p t ↔ p.world ∈ Possibility.world '' t := by
    constructor
    · rintro ⟨q, hq, hw, -⟩
      exact ⟨q, hq, hw.symm⟩
    · rintro ⟨q, hq, hw⟩
      refine ⟨q, hq, hw.symm, ?_⟩
      obtain ⟨r, hr, d, rfl⟩ := ht hq
      rw [Possibility.domain_update_some, uniform w A p hp, uniform w A r hr]
      exact Set.subset_insert _ _
  apply and_congr_right
  intro hp
  exact and_congr (not_congr (aux hp _ fun _ h ↦ (mem_positive_pred2.mp h).1))
    (aux hp _ fun _ h ↦ (mem_negative_pred2.mp h).1)

/-- The world filter demands at least one A and rules out any related A. -/
theorem global_iff [Nonempty E] (hy : y ≠ x) :
    (Worlds.denial (candidates w A y) x y R).Nonempty ↔
      (∃ a, A a w) ∧ ∀ a, A a w → ∀ d, ¬ R d a w := by
  constructor
  · rintro ⟨p, hp, hpos, -⟩
    obtain ⟨a, ha, rfl⟩ := (mem w A).mp hp
    refine ⟨⟨a, ha⟩, fun b hb d hd ↦ hpos ?_⟩
    exact ⟨_, mem_positive_pred2.mpr ⟨⟨_, (mem w A).mpr ⟨b, hb, rfl⟩, d, rfl⟩,
      d, by simp, b, by simp [Possibility.update, Function.update_of_ne hy], hd⟩, rfl⟩
  · rintro ⟨⟨a, ha⟩, h⟩
    obtain ⟨d⟩ := ‹Nonempty E›
    have hp := (mem (y := y) w A).mpr ⟨a, ha, rfl⟩
    refine ⟨_, hp, ?_, _, mem_negative_pred2.mpr ⟨⟨_, hp, d, rfl⟩, d, by simp, a,
      by simp [Possibility.update, Function.update_of_ne hy], h a ha d⟩, rfl⟩
    rintro ⟨r, hr, -⟩
    obtain ⟨⟨q, hq, e, rfl⟩, i, -, b, hb, hR⟩ := mem_positive_pred2.mp hr
    obtain ⟨c, hc, rfl⟩ := (mem w A).mp hq
    obtain rfl : b = c := by simpa [Possibility.update, Function.update_of_ne hy] using hb
    exact h _ hc i hR

/-- Exact separation on this closed reading. Two witnesses are essential, one
with a related object and another with none. -/
theorem mixed_iff [Nonempty E] (hy : y ≠ x) :
    (((exists_ y (pred1 A y ⊙ ~(exists_ x (pred2 R x y)))).positive
      {Possibility.bot w}).Nonempty ∧ ¬ (Worlds.denial (candidates w A y) x y R).Nonempty) ↔
      (∃ a, A a w ∧ ∀ d, ¬ R d a w) ∧ (∃ b, A b w ∧ ∃ d, R d b w) := by
  rw [local_iff w A R hy, global_iff w A R hy]
  constructor
  · rintro ⟨⟨a, ha, hn⟩, h⟩
    refine ⟨⟨a, ha, hn⟩, by_contra fun hnone ↦ h ⟨⟨a, ha⟩, ?_⟩⟩
    exact fun b hb d hd ↦ hnone ⟨b, hb, d, hd⟩
  · rintro ⟨h, b, hb, d, hd⟩
    exact ⟨h, fun hg ↦ hg.2 b hb d hd⟩

end Elliott2023.Reach.Scope
