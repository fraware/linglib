import Mathlib.SetTheory.Cardinal.NatCard

/-! A finite action separating every walk of length n with distinct
consecutive edge colours. Each coordinate is a possible set of swaps.
For a given walk choose the swaps along a path with the same colours. -/
namespace Elliott2023.Reach.FiniteWalk
noncomputable section
open Classical
variable {C : Type} {n : Nat}
abbrev Index (n : Nat) := Fin (n+1)
abbrev Table (C : Type) (n : Nat) :=
  {f : C → Index n → Index n // ∀ c, Function.Involutive (f c)}
abbrev Sheet (C : Type) (n : Nat) :=
  Table C n → {f : Index n → Index n // Function.Surjective f}

def start (C : Type) (n : Nat) : Sheet C n := fun _ => ⟨id,fun i => ⟨i,rfl⟩⟩
def flip (c : C) (s : Sheet C n) : Sheet C n :=
  fun t => ⟨t.val c ∘ (s t).val,(t.property c).surjective.comp (s t).property⟩

theorem undo (c : C) : Function.Involutive (flip (n := n) c) := by
  intro s
  funext t
  apply Subtype.ext
  funext i
  exact t.property c _

def adjacent (u : Nat → C) (c : C) (x y : Index n) :=
  ∃ i < n, u i = c ∧ ((x.val = i ∧ y.val = i+1) ∨ (y.val = i ∧ x.val = i+1))

theorem unique {u : Nat → C} (h : ∀ i, u i ≠ u (i+1)) {c} {x y z : Index n}
    (a : adjacent u c x y) (b : adjacent u c x z) : y = z := by
  obtain ⟨i,_,e,p⟩ := a
  obtain ⟨j,_,f,q⟩ := b
  have ne : i+1 ≠ j := by rintro rfl; exact h i (e.trans f.symm)
  have nf : j+1 ≠ i := by rintro rfl; exact h j (f.trans e.symm)
  apply Fin.ext; rcases p with ⟨_,_⟩|⟨_,_⟩ <;> rcases q with ⟨_,_⟩|⟨_,_⟩ <;> omega

def move (u : Nat → C) (c : C) (x : Index n) :=
  if h : ∃ y, adjacent u c x y then choose h else x

theorem advance {u : Nat → C} (h : ∀ i, u i ≠ u (i+1)) {c} {x y : Index n}
    (a : adjacent u c x y) : move u c x = y := by
  have b := (show ∃ z, adjacent u c x z from ⟨y,a⟩)
  rw [move,dite_eq_left b]
  exact unique h (choose_spec b) a

def pathTable (u : Nat → C) (h : ∀ i, u i ≠ u (i+1)) : Table C n := by
  refine ⟨move u,?_⟩
  intro c x
  by_cases b : ∃ y, adjacent u c x y
  · obtain ⟨y,a⟩ := b
    rw [advance h a]
    apply advance h
    obtain ⟨i,r,e,p⟩ := a
    exact ⟨i,r,e,p.symm⟩
  · simp [move,b]

/-- Every walk has a coordinate that records the time of each visit. -/
theorem clock (u : Nat → C) (s : Nat → Sheet C n)
    (h : ∀ i, u i ≠ u (i+1)) (step : ∀ i, s (i+1) = flip (u i) (s i)) :
    ∃ read : Sheet C n → Nat, ∀ i ≤ n, read (s i) = i := by
  let t : Table C n := pathTable u h
  obtain ⟨z,hz⟩ := (s 0 t).property ⟨0,by omega⟩
  refine ⟨fun a => ((a t).val z).val,?_⟩
  intro i
  induction i with
  | zero => intro _; exact congrArg Fin.val hz
  | succ i ih =>
    intro b
    rw [step]
    exact congrArg Fin.val (advance h (c := u i) (x := (s i t).val z)
      (y := ⟨i+1,by omega⟩) ⟨i,by omega,rfl,.inl ⟨ih (by omega),rfl⟩⟩)

end
end Elliott2023.Reach.FiniteWalk
