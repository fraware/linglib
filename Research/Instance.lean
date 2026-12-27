module

public import Research.Modal

/-!
# An assignment-level instance of (117) with the scope in (120)

This calculation starts before the reduction to worlds in Research.Modal.
Both student and novel variables range over Bool. In world false nobody
reads. In world true everyone reads every novel and reports on each.
-/

@[expose] public section

open DynamicSemantics BilateralUpdate
namespace Elliott2023.Reach.Instance

abbrev Point := Possibility Bool ℕ (Part Bool)
abbrev StateSet := Set Point
abbrev Update := BilateralUpdate Bool ℕ Bool

def start : StateSet := {Possibility.bot false, Possibility.bot true}
def read (_ _ w : Bool) : Prop := w = true
def students := State.randomAssign start 0
noncomputable def report : Update := pred2 read 1 0

/-- (44), (45), (49). The first disjunct is ¬∃x R(y,x). -/
noncomputable def left : Update where
  positive t := Worlds.denial t 1 0 read
  negative := (exists_ 1 (pred2 read 1 0)).positive

/-- Compare either reading of descendence. -/
def failure (D : Point → Point → Prop) (φ : Update) (t : StateSet) : StateSet :=
  {p ∈ t | (¬ ∃ q ∈ φ.positive t, D p q) ∧ (¬ ∃ q ∈ φ.negative t, D p q)}

variable (D : Point → Point → Prop)

/-- The contributions of (92a,b) before any projections. -/
noncomputable def part₁ :=
  report.positive (left.positive students) ∪ report.negative (left.positive students) ∪
    failure D report (left.positive students)

noncomputable def part₂ :=
  report.positive (left.positive students) ∪ report.positive (left.negative students) ∪
    report.positive (failure D left students)

/-- (96a), (91b) and (119a). -/
noncomputable def pos : StateSet :=
  {p | (part₁ D).Nonempty ∧ (part₂ D).Nonempty ∧ p ∈ part₁ D ∪ part₂ D}

noncomputable def neg := report.negative (left.negative students)

noncomputable def premise : StateSet :=
  {p ∈ start | p.world ∉ Possibility.world '' neg ∧ p.world ∈ Possibility.world '' pos D}

private def student (w : Bool) : Point := (Possibility.bot w).update 0 (.some false)

private theorem introduced (w : Bool) : student w ∈ students := by
  refine ⟨Possibility.bot w, ?_, false, rfl⟩
  cases w
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ rfl

private theorem absent (p : Point) (hp : p ∈ left.positive students) (d : Bool)
    (hd : d ∈ p.assignment 1) : False := by
  obtain ⟨q, hq, i, rfl⟩ := hp.1
  rcases hq with rfl | rfl <;>
    simp [Possibility.update, Possibility.bot, Part.bot_eq_none, Part.notMem_none] at hd

private theorem zero : student false ∈ part₁ D := by
  have hn : student false ∈ left.positive students := by
    refine ⟨introduced _, ?_, _, mem_negative_pred2.mpr ⟨⟨_, introduced false, false, rfl⟩,
      false, by simp, false, by simp [Possibility.update, student], Bool.false_ne_true⟩, rfl⟩
    rintro ⟨q, hq, hw⟩
    obtain ⟨_, _, _, _, _, h⟩ := mem_positive_pred2.mp hq
    exact Bool.false_ne_true (hw.symm.trans h)
  refine .inr ⟨hn, ?_, ?_⟩
  · rintro ⟨q, hq, -⟩
    obtain ⟨h, d, hd, -⟩ := mem_positive_pred2.mp hq
    exact absent q h d hd
  · rintro ⟨q, hq, -⟩
    obtain ⟨h, d, hd, -⟩ := mem_negative_pred2.mp hq
    exact absent q h d hd

private theorem one : (student true).update 1 (.some false) ∈ part₂ D := by
  have h : (student true).update 1 (.some false) ∈ left.negative students :=
    mem_positive_pred2.mpr ⟨⟨_, introduced true, false, rfl⟩, false, by simp, false,
      by simp [Possibility.update, student], rfl⟩
  exact .inl (.inr (mem_positive_pred2.mpr ⟨h, false, by simp, false,
    by simp [Possibility.update, student], rfl⟩))

/-- The premise preserves the full nonempty input for any choice of descent. -/
theorem premise_eq : premise D = start := by
  refine Set.Subset.antisymm (fun _ hp ↦ hp.1) ?_
  intro p hp
  refine ⟨hp, ?_, ?_⟩
  · rintro ⟨r, hr, -⟩
    obtain ⟨hn, _, _, _, _, h⟩ := mem_negative_pred2.mp hr
    obtain ⟨_, _, _, _, _, h'⟩ := mem_positive_pred2.mp hn
    exact h h'
  · have h₁ : (part₁ D).Nonempty := ⟨_, zero D⟩
    have h₂ : (part₂ D).Nonempty := ⟨_, one D⟩
    rcases hp with rfl | rfl
    · exact ⟨_, ⟨h₁, h₂, .inl (zero D)⟩, rfl⟩
    · exact ⟨_, ⟨h₁, h₂, .inr (one D)⟩, rfl⟩

/-- (58) for the conclusion of (117). Choose z = 0 for reuse or z = 2 for
a fresh second student index. Negation twice restores the positive update. -/
noncomputable def conclusion (z : ℕ) (t : StateSet) :=
  ((exists_ 0 left ⊙ exists_ z (exists_ 1 (pred2 read 1 z) ⊙ pred2 read 1 z))).positive t

theorem contrast (z : ℕ) :
    (premise D).Nonempty ∧ conclusion z start = ∅ ∧ conclusion z (premise D) = ∅ := by
  rw [premise_eq]
  have h : conclusion z start = ∅ := by
    unfold conclusion
    rw [positive_conj]
    exact Modal.sequential_empty start read read (x := 1) (y := 0) (z := z) (by decide)
  exact ⟨⟨_, Set.mem_insert _ _⟩, h, h⟩

end Elliott2023.Reach.Instance
