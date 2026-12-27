import Research.Girth

namespace Elliott2023.Reach.Dependencies

variable {I O K J : Type}
variable (D : I → O → Prop) (R : K → I → O → Prop) (A : J → I → Prop)

/-- Each scope is additive on the inputs. The first index denotes
the box, the second the row producing an output. -/
def output (k : K) (s : I → Prop) (o : O) := ∃ j, s j ∧ R k j o
def edge (k : K) (i j : I) := ∃ o, D i o ∧ R k j o
def supported (s : I → Prop) := ∀ i, s i → ∀ k, ∃ j, s j ∧ edge D R k i j
def demands (s : I → Prop) := ∀ a, ∃ i, s i ∧ A a i

theorem translate (s : I → Prop) :
    (∀ k i, s i → ∃ o, output R k s o ∧ D i o) ↔ supported D R s := by
  constructor
  · intro h i t k
    obtain ⟨o,⟨j,u,v⟩,w⟩ := h k i t
    exact ⟨j,u,o,w,v⟩
  · intro h k i t
    obtain ⟨j,u,o,w,v⟩ := h i t k
    exact ⟨o,⟨j,u,v⟩,w⟩

/- On an explicit finite instance, discard unsupported rows. -/
noncomputable section
open Classical

def reduce (s : Finset I) := s.filter (fun i => ∀ k, ∃ j ∈ s, edge D R k i j)
def iterate : Nat → Finset I → Finset I
  | 0,s => s
  | n+1,s => iterate n (reduce D R s)

theorem greatest (s : Finset I) (n : Nat) (budget : s.card ≤ n) :
    let t := iterate D R n s
    t ⊆ s ∧ supported D R (· ∈ t) ∧
      ∀ u : Finset I, u ⊆ s → supported D R (· ∈ u) → u ⊆ t := by
  induction n generalizing s with
  | zero =>
    have e : s = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [e,iterate,supported]
  | succ n ih =>
    have sub : reduce D R s ⊆ s := Finset.filter_subset _ _
    have incl (u : Finset I) (a : u ⊆ s) (b : supported D R (· ∈ u)) :
        u ⊆ reduce D R s := by
      intro i t
      refine Finset.mem_filter.mpr ⟨a t,fun k => ?_⟩
      obtain ⟨j,l,h⟩ := b i t k
      exact ⟨j,a l,h⟩
    by_cases e : reduce D R s = s
    · have eq (m : Nat) : iterate D R m s = s := by
        induction m with
        | zero => rfl
        | succ m hm => rw [iterate,e,hm]
      simp only [eq]
      exact ⟨Finset.Subset.refl _,fun i t => (Finset.mem_filter.mp (show i ∈ reduce D R s
        by rw [e]; exact t)).2,fun _ a _ => a⟩
    · have l : (reduce D R s).card < s.card :=
        Nat.lt_of_not_ge (fun h => e (Finset.eq_of_subset_of_card_le sub h))
      obtain ⟨x,y,z⟩ := ih (reduce D R s) (by omega)
      exact ⟨x.trans sub,y,fun u a b => z u (incl u a b) b⟩

theorem decision (s : Finset I) :
    (∃ u : Finset I, u ⊆ s ∧ u.Nonempty ∧ supported D R (· ∈ u) ∧ demands A (· ∈ u)) ↔
      let t := iterate D R s.card s
      t.Nonempty ∧ demands A (· ∈ t) := by
  obtain ⟨a,b,c⟩ := greatest D R s s.card le_rfl
  constructor
  · rintro ⟨u,h,⟨i,t⟩,v,w⟩
    refine ⟨⟨i,c u h v t⟩,fun j => ?_⟩
    obtain ⟨l,x,y⟩ := w j
    exact ⟨l,c u h v x,y⟩
  · exact fun h => ⟨_,a,h.1,b,h.2⟩

end
end Elliott2023.Reach.Dependencies
