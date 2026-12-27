module

public import Linglib.Semantics.Dynamic.Plural

/-!
# The level at which a witness is collected

In one world, fix the full matrix of students and the books they
read. Preserve a row with an undefined book for each nonreader.
-/

@[expose] public section
open DynamicSemantics Plural RegisterStructure
namespace Elliott2023.Reach.Cells

variable {R S E : Type*} [RegisterStructure R S (Part E)]
    (u v : R) (I : Set S) (B : E → E → Prop)

/-- The report test on the cells. Dummy book values carry no obligation. -/
def reports : Set (Set S) :=
  {J | ∀ a d, (a, d) ∈ dep u v J → B d a}

/-- Distribute only the reporting test, collecting the two roles on the
whole matrix. The same row carries a reader and its book. -/
theorem report_cells :
    (∀ a ∈ value u I, cell u (.some a) I ∈ reports u v B) ↔
      I ∈ reports u v B := by
  constructor
  · intro h a d hd
    obtain ⟨i, hi, hu, hv⟩ := hd
    exact h a ⟨_, hi, hu⟩ a d ⟨i, ⟨hi, hu⟩, hu, hv⟩
  · intro h a _ b d hd
    obtain ⟨i, hi, hu, hv⟩ := hd
    exact h b d ⟨i, hi.1, hu, hv⟩

/-- Agreement under explicit completeness hypotheses. The values of u
exhaust the population and the dependency records exactly the read pairs. -/
theorem complete (A : Set E) (P : E → E → Prop)
    (hu : value u I = A) (hd : ∀ a d, (a, d) ∈ dep u v I ↔ P d a) :
    ((∃ a ∈ value u I, ∀ d, (a,d) ∉ dep u v I) ∧
      (∃ b d, (b,d) ∈ dep u v I ∧ B d b) ∧
      (∀ a ∈ value u I, cell u (.some a) I ∈ reports u v B)) ↔
    ((∃ a ∈ A, ∀ d, ¬ P d a) ∧ (∃ b d, P d b ∧ B d b) ∧
      ∀ a d, P d a → B d a) := by
  rw [report_cells, hu]
  simp only [reports, Set.mem_ofPred_eq, hd]

end Elliott2023.Reach.Cells
