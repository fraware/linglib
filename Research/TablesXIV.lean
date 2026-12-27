import Research.FiniteSAT

namespace Elliott2023.Reach.TablesXIV
open Coding Fixed Fixed.Row FiniteSAT NativeSAT

variable {m : Nat} (D : Input (Fin m))

def localRows (r : Nat → Nat → Prop) :=
  ∀ i : E D, (∃ j, r i.val j) → ∃ j : E D, r i.val j.val

theorem padded (T : Token m → Prop) (r : Rel (Token m))
    (sink : ∀ i, T i → ∀ j, ¬ r i j) :
    localRows D (padNat T r) := by
  rintro i ⟨j,⟨_,u⟩|⟨a,b,t,h,_⟩⟩
  · exact ⟨0,.inl ⟨rfl,u⟩⟩
  · exact ⟨0,.inl ⟨rfl,a,fun v => sink a v b t,h⟩⟩

theorem clockLeft : localRows D (ab m) := by
  apply padded
  rintro _ ⟨_,rfl⟩ _ ⟨_,_,e⟩; contradiction
theorem clockRight : localRows D (ba D) := by
  apply padded
  rintro _ ⟨_,rfl⟩ _ ⟨_,_,e⟩; contradiction
theorem positive : localRows D (plus D) := by
  apply padded
  rintro _ ⟨_,rfl,_⟩ _ ⟨_,_,_,e,_⟩; contradiction
theorem negative : localRows D (minus D) := by
  apply padded
  rintro _ ⟨_,rfl,_⟩ _ ⟨_,_,_,e,_⟩; contradiction
theorem clean : localRows D (liftRel (conflict (m := m))) := by
  rintro i ⟨_,a,b,⟨v,rfl,rfl⟩,e,rfl⟩
  exact ⟨⟨_,Nat.lt_succ_of_le (bound D (neg v) trivial).2⟩,_,_,⟨v,rfl,rfl⟩,e,rfl⟩

/-- All dummy flags are row ORs over the finite square. -/
theorem finiteRow {r : Nat → Nat → Prop} (h : localRows D r) (i j : E D) :
    clip D r i j ↔ r i.val j.val ∨ (j.val = 0 ∧ ∃ k : E D, r i.val k.val) := by
  exact or_congr_right (and_congr_right (fun _ =>
    ⟨h i,fun ⟨k,t⟩ => ⟨k.val,t⟩⟩))

/-- The window includes unused clause codes. Every decoded row occurring
inside the window has index at most last + m, regardless of its tag. -/
theorem window (i : Token m) (t : Coding.code i ≤ cap D) :
    (match i with | a k | b k => k | pos v | neg v => v.val) ≤ D.last + m := by
  unfold cap at t
  cases i <;> simp only [Coding.code] at t <;> simp only <;> omega

/-- Five input matrices, five clipped matrices, and one selection vector.
This is a storage bound for that representation, not a time bound. -/
theorem cells : 10*(cap D+1)^2 + (cap D+1) ≤ 255*(D.last+1+m)^2 := by
  have t : cap D + 1 ≤ 5 * (D.last+1+m) := by unfold cap; omega
  have a := Nat.mul_le_mul t t
  have b := Nat.mul_le_mul_left (D.last+1+m) (show 1 ≤ D.last+1+m by omega)
  simp only [← Nat.pow_two] at a
  rw [Nat.mul_pow] at a
  rw [Nat.mul_one,← Nat.pow_two] at b
  omega

end Elliott2023.Reach.TablesXIV
