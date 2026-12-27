import Research.Cycle

namespace Elliott2023.Reach.Threshold
open Cycle

/-- An eligible source either advances one step on the cycle
or sends 0 to the distinguished terminal row n. -/
def source (n j i : Nat) := j < n ∧ (i = nextRow n j ∨ (j = 0 ∧ i = n))
def single (n : Nat) (v : Nat → Prop) :=
  v n ∧ ∀ i, v i → ∃ j, v j ∧ source n j i

theorem one (n : Nat) (hn : 2 ≤ n) (v : Nat → Prop) (sub : ∀ i, v i → i ≤ n) :
    single n v ↔ ∀ i ≤ n, v i
    := by
  constructor
  · rintro ⟨a,b⟩
    obtain ⟨j,t,k,e⟩ := b n a
    have zero : v 0 := by
      rcases e with e|⟨rfl,_⟩
      · have := (step n j hn k).1
        omega
      · exact t
    have down (d) (hd : d < n) : v (n-1-d) := by
      induction d with
      | zero =>
        obtain ⟨l,h,u,z⟩ := b 0 zero
        unfold nextRow at z
        have : n - 1 - 0 = l := by split at z <;> omega
        exact this.symm ▸ h
      | succ d ih =>
        obtain ⟨l,h,u,z⟩ := b _ (ih (by omega))
        unfold nextRow at z
        have : n - 1 - (d+1) = l := by split at z <;> omega
        exact this.symm ▸ h
    intro i hi
    by_cases w : i = n
    · exact w.symm ▸ a
    · have h := down (n-1-i) (by omega)
      rwa [show n-1-(n-1-i) = i by omega] at h
  · intro h
    refine ⟨h n le_rfl,?_⟩
    intro i t
    have hi := sub i t
    by_cases e : i = n
    · exact ⟨0,h _ (by omega),by omega,.inr ⟨rfl,e⟩⟩
    by_cases z : i = 0
    · exact ⟨n-1,h _ (by omega),by omega,.inl (by unfold nextRow; split <;> omega)⟩
    · exact ⟨i-1,h _ (by omega),by omega,.inl (by unfold nextRow; split <;> omega)⟩

/-- A defect is an unblocked negative row. Each block needs both
the corresponding link and the following positive row. -/
def defect (n : Nat) (v e : Nat → Prop) :=
  ∃ i < n, v i ∧ ¬ (e i ∧ v (nextRow n i))

theorem zero (n : Nat) (hn : 2 ≤ n) (v e : Nat → Prop) :
    ((∃ i < n, v i) ∧ ¬ defect n v e) ↔ ∀ i < n, v i ∧ e i := by
  constructor
  · rintro ⟨⟨i,k,t⟩,h⟩
    have move (j) (l : j < n) (u : v j) : e j ∧ v (nextRow n j) :=
      Classical.byContradiction fun z => h ⟨j,l,u,z⟩
    have climb (j d) (u : v j) (l : j+d < n) : v (j+d) := by
      induction d with
      | zero => exact u
      | succ d ih =>
        have a := (move (j+d) (by omega) (ih (by omega))).2
        rw [nextRow,ite_eq_left (by omega)] at a
        exact a
    have a := climb i (n-1-i) t (by omega)
    rw [show i+(n-1-i) = n-1 by omega] at a
    have b := (move (n-1) (by omega) a).2
    rw [nextRow,ite_eq_right (by omega)] at b
    intro j l
    have c : v j := by simpa using climb 0 j b (by omega)
    exact ⟨c,(move j l c).1⟩
  · intro h
    refine ⟨⟨0,by omega,(h 0 (by omega)).1⟩,?_⟩
    rintro ⟨i,k,_,z⟩
    exact z ⟨(h i k).2,(h _ (step n i hn k).1).1⟩

end Elliott2023.Reach.Threshold
