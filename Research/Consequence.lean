module

public import Research.Instance
public import Linglib.Semantics.Dynamic.Update.Consequence

/-!
# Consequence for the world projection of (120)

One empty assignment per world. After the universal no new register remains.
On that domain, acceptance by exact equality and by world equality coincide.
-/

@[expose] public section

open DynamicSemantics
namespace Elliott2023.Reach.PhaseV
open Modal

abbrev Test (W : Type*) := Set W → Set W

variable {W : Type*}

def possible (P Q : Test W) := ∀ s, (P s).Nonempty → (Q s).Nonempty
def includes (P Q : Test W) := ∀ s, P s ⊆ Q s
def survives (P Q : Test W) := ∀ s, (P s).Nonempty → (Q (P s)).Nonempty

/-- A nonempty fixed point erased by the conclusion refutes six tests. -/
theorem obstruction (P Q : Test W) (s : Set W) (ne : s.Nonempty)
    (hp : P s = s) (hq : Q s = ∅) :
    ¬ EntailsFrom s [P] Q ∧ ¬ Entails [P] Q ∧ ¬ PreservesAcceptance [P] Q ∧
    ¬ possible P Q ∧ ¬ includes P Q ∧ ¬ survives P Q := by
  have bad : ¬ Function.IsFixedPt Q s :=
    fun h ↦ ne.ne_empty (h.symm.trans hq)
  have no : ¬ EntailsFrom s [P] Q := by
    change ¬ Function.IsFixedPt Q (P s)
    rwa [hp]
  have np : ¬ possible P Q := by
    intro h
    exact (h s (hp.symm ▸ ne)).ne_empty hq
  refine ⟨no, fun h ↦ no (h s), ?_, np, ?_, ?_⟩
  · intro h
    apply bad
    exact h s (by simpa [Function.IsFixedPt] using hp)
  · exact fun h ↦ np fun t n ↦ n.mono (h t)
  · intro h
    exact (h s (hp.symm ▸ ne)).ne_empty ((congrArg Q hp).trans hq)

def read (w _ : Bool) (_ : Unit) := w = true
def P : Test Bool := fun s ↦ retained s read read
def Q : Test Bool := fun s ↦ second (first s read) read read

/-- (45) applied to (117) removes every world needed by its second conjunct. -/
theorem incompatible {Y X : Type*} (s : Set W) (R B : W → Y → X → Prop) :
    second (first s R) R B = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro w ⟨⟨⟨hs, -⟩, hn⟩, y, x, hr, -⟩
  exact hn ⟨hs, y, x, hr⟩

/-- All three Veltman tests and three weaker diagnostics fail at the same model. -/
theorem failures :
    ¬ EntailsFrom ⊤ [P] Q ∧ ¬ Entails [P] Q ∧ ¬ PreservesAcceptance [P] Q ∧
    ¬ possible P Q ∧ ¬ includes P Q ∧ ¬ survives P Q :=
  obstruction P Q ⊤ Set.univ_nonempty two_worlds.1 (incompatible _ read read)

/-- Separate pre-update possibility of the two conjuncts does follow. -/
theorem separate {Y X : Type*} (s : Set W) (R B : W → Y → X → Prop)
    (h : (retained s R B).Nonempty) :
    (first s R).Nonempty ∧ (second s R B).Nonempty := by
  obtain ⟨_, _, _, a, b, -⟩ := h
  exact ⟨a, b⟩

end Elliott2023.Reach.PhaseV
