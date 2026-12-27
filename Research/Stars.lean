import Research.Joint

open DynamicSemantics
namespace Elliott2023.Reach.Stars
open Joint

variable {W V E : Type} [DecidableEq V] (x : V)
variable {s : Set (Pt W V E)}

def separated (s : Set (Pt W V E)) :=
  ∀ p ∈ s, ∀ q ∈ s, ∀ r, p ≤ r → q ≤ r → p = q

def erase (p : Pt W V E) := p.update x (.none : Part E)

/-- Reinstating a common seed in a common upper bound. -/
theorem restore {p r : Pt W V E} (h : erase x p ≤ erase x r) :
    p ≤ r.update x (p.assignment x) := by
  refine Possibility.le_def.mpr ⟨(Possibility.le_def.mp h).1,?_⟩
  intro y
  by_cases e : y = x
  · subst y; simp
  · simpa [erase,e] using (Possibility.le_def.mp h).2 y

theorem same (sep : separated s) {p q r : Pt W V E} (a : p ∈ s) (b : q ∈ s)
    (u : erase x p ≤ erase x r) (v : erase x q ≤ erase x r)
    (e : p.assignment x = q.assignment x) : p = q := by
  apply sep p a q b _ (restore x u)
  rw [e]
  exact restore x v

/-- Two possible old seed values force at most one strict ancestor. -/
theorem star (sep : separated s) (lo hi : Part E)
    (two : ∀ p ∈ s, p.assignment x = lo ∨ p.assignment x = hi)
    {p q r : Pt W V E} (a : p ∈ s) (b : q ∈ s) (c : r ∈ s)
    (u : erase x p < erase x r) (v : erase x q < erase x r) : p = q := by
  have i : p.assignment x ≠ r.assignment x :=
    fun e => u.ne (congrArg (erase x) (same x sep a c u.le le_rfl e))
  have j : q.assignment x ≠ r.assignment x :=
    fun e => v.ne (congrArg (erase x) (same x sep b c v.le le_rfl e))
  apply same x sep a b u.le v.le
  rcases two p a with h|h <;> rcases two q b with k|k <;>
    rcases two r c with l|l <;> grind

theorem reset_order (p q : Pt W V E) (e : Part E) :
    p.update x e ≤ q.update x e ↔ erase x p ≤ erase x q := by
  rw [Possibility.le_def, Possibility.le_def]
  constructor <;> intro h <;> refine ⟨h.1,?_⟩ <;> intro y <;> by_cases k : y = x
  all_goals first | subst y; simp [erase] | simpa [erase,k] using h.2 y

end Elliott2023.Reach.Stars
