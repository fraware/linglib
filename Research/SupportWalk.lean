import Research.FiniteWalk

namespace Elliott2023.Reach.SupportWalk
open FiniteWalk
variable {K : Type} {n : Nat}
abbrev Copy (K : Type) (n : Nat) := Sheet (Set K × K) n

/-- State at a resolved record with one outstanding denial. -/
structure Need (K : Type) (n : Nat) where
  p : Set K
  s : Copy K n
  k : K
  missing : k ∉ p

def step (x y : Need K n) :=
  x.k ∈ y.p ∧ y.k ∉ x.p ∧
  y.s = flip (y.p,y.k) (flip (x.p,y.k) x.s)

/-- A support step crosses a shared tag. The new record affirms the old
demand and must still deny the tag's test. This prevents backtracking. -/
theorem long (x : Nat → Need K n) (h : ∀ i, step (x i) (x (i+1))) :
    ∃ read : Copy K n → Nat, ∀ i, 2*i ≤ n → read (x i).s = 2*i := by
  let u (a : Nat) := if a%2 = 0 then ((x (a/2)).p,(x (a/2+1)).k)
    else ((x (a/2+1)).p,(x (a/2+1)).k)
  let s (a : Nat) := if a%2 = 0 then (x (a/2)).s else
    flip ((x (a/2)).p,(x (a/2+1)).k) (x (a/2)).s
  have reduced (a) : u a ≠ u (a+1) := by
    by_cases b : a%2 = 0
    · simp only [u,ite_eq_left b,ite_eq_right (show (a+1)%2 ≠ 0 by omega),
        show (a+1)/2 = a/2 by omega]
      intro e
      have t := congrArg Prod.fst e
      dsimp only at t
      exact (x (a/2)).missing (t.symm ▸ (h (a/2)).1)
    · simp only [u,ite_eq_right b,ite_eq_left (show (a+1)%2 = 0 by omega),
        show (a+1)/2 = a/2+1 by omega]
      intro e
      have t := congrArg Prod.snd e
      dsimp only at t
      exact (x (a/2+1+1)).missing (t ▸ (h (a/2+1)).1)
  have link (a) : s (a+1) = flip (u a) (s a) := by
    by_cases b : a%2 = 0
    · simp only [s,u,ite_eq_left b,ite_eq_right (show (a+1)%2 ≠ 0 by omega),
        show (a+1)/2 = a/2 by omega]
    · simp only [s,u,ite_eq_right b,ite_eq_left (show (a+1)%2 = 0 by omega),
        show (a+1)/2 = a/2+1 by omega]
      exact (h (a/2)).2.2
  obtain ⟨read,r⟩ := clock u s reduced link
  refine ⟨read,?_⟩
  intro i b
  simpa only [s,ite_eq_left (show 2*i%2 = 0 by omega),show 2*i/2 = i by omega] using r (2*i) b

end Elliott2023.Reach.SupportWalk
