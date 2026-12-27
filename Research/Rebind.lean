import Research.Cycle

namespace Elliott2023.Reach.Rebind
open Cycle

/-- Two total registers. Descent is equality on these assignments. -/
structure Sign where
  yes : Team → Team
  no : Team → Team

def flip (f : Sign) : Sign := ⟨f.no,f.yes⟩
def test (s : Team) (b : Prop) : Team := fun x y => s x y ∧ b
def eq : Sign := ⟨diagonal,off⟩
def random (r : Team → Team) : Sign := ⟨r,fun _ _ _ => False⟩
def fail (f : Sign) (s : Team) : Team := fun x y => s x y ∧ ¬ f.yes s x y ∧ ¬ f.no s x y

/-- Negative cells of strong Kleene conjunction, including the
false-undefined and undefined-false paths. -/
def seq (f g : Sign) : Sign where
  yes s := g.yes (f.yes s)
  no s x y := g.yes (f.no s) x y ∨ g.no (f.no s) x y ∨ fail g (f.no s) x y ∨
    g.no (f.yes s) x y ∨ g.no (fail f s) x y

def diamond (f : Sign) : Sign :=
  ⟨fun s => test s (live (f.yes s)), fun s => test s (covers s (f.no s))⟩
def must (f : Sign) := flip (diamond (flip f))
def q := seq eq (random resetY)
def u := seq (flip eq) (random resetX)
def formula := seq (seq (must q) (must u)) (diamond (flip q))

theorem negative (s : Team) : q.no s = resetY (off s) := by
  funext x y
  apply propext
  change (_ ∨ False ∨ (_ ∧ ¬ resetY (off s) x y ∧ ¬ False) ∨ False ∨ False) ↔ _
  constructor
  · rintro (t|t|⟨a,b,_⟩|t|t)
    · exact t
    · contradiction
    · exact (b ⟨y,a⟩).elim
    · contradiction
    · contradiction
  · exact Or.inl

theorem reduction (s : Team) (x y : Nat) :
    formula.yes s x y ↔ s x y ∧ passes s := by
  let a := covers s (q.yes s)
  let b := covers s (u.yes s)
  change ((s x y ∧ a) ∧ covers (test s a) (u.yes (test s a))) ∧
    live (q.no (test (test s a) (covers (test s a) (u.yes (test s a))))) ↔
    s x y ∧ a ∧ b ∧ live (resetY (off s))
  have keep (c : Prop) (h : c) : test s c = s := by
    funext i j
    simp [test,h]
  by_cases ha : a
  · rw [keep a ha]
    change ((s x y ∧ a) ∧ b) ∧ live (q.no (test s b)) ↔ _
    by_cases hb : b
    · rw [keep b hb,negative]
      tauto
    · tauto
  · tauto

theorem exact_size (n : Nat) (hn : 2 ≤ n) (s : Team) (sub : covers s (ring n)) :
    live (formula.yes s) ↔ s = ring n := by
  constructor
  · rintro ⟨x,y,h⟩
    exact (minimal n hn s sub).mp ((reduction s x y).mp h).2
  · intro h
    exact ⟨0,0,(reduction s 0 0).mpr ⟨by rw [h]; exact ⟨by omega,.inl rfl⟩,
      (minimal n hn s sub).mpr h⟩⟩

end Elliott2023.Reach.Rebind
