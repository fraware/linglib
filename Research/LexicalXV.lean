import Research.StrictXIV

open DynamicSemantics BilateralUpdate
namespace Elliott2023.Reach.LexicalXV
open Gaps Joint StrictXIV

variable {I K : Type} [PartialOrder I] {f : Signs I K}
def triple (g : Signs I K) := ∃ x a y, win g {x,a,y}

/-- Cover all denials at the three rows by the same ancestor. -/
theorem pair {x a y : I} (l : a ≤ x) (r : a ≤ y) {k} (d : f.no x k)
    (u : ∀ j, f.yes x j ∨ f.yes y j) : triple f := by
  refine ⟨x,a,y,⟨x,by simp,k,d⟩,?_⟩
  intro i hi j _
  have b : a ≤ i := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hi
    rcases hi with rfl|rfl|rfl <;> first | assumption | exact le_rfl
  refine ⟨a,by simp,b,?_⟩
  exact (u j).elim (fun h => ⟨x,by simp,l,h⟩) (fun h => ⟨y,by simp,r,h⟩)

theorem second (h : covered f Set.univ) (nt : ¬ triple f)
    {x k} (d : f.no x k) : ∃ j, j ≠ k ∧ ¬ f.yes x j := by
  obtain ⟨a,_,l,y,_,r,t⟩ := h x trivial k d
  by_contra e
  apply nt
  apply pair l r d
  intro j
  by_cases z : j = k
  · exact .inr (z.symm ▸ t)
  exact .inl (Classical.byContradiction fun b => e ⟨j,z,b⟩)

/-- Strict shared reference synchronizes resolution of all tests. -/
def sync (g : Signs I K) :=
  ∀ x k, g.yes x k ∨ g.no x k → ∀ j, g.yes x j ∨ g.no x j

variable {g : Signs I (Fin 3)}

theorem exclusive (h : covered g Set.univ) (nt : ¬ triple g) (s : sync g)
    {x k} (d : g.no x k) :
    ∃ a y, a ≤ x ∧ a ≤ y ∧ g.yes y k ∧ ∀ j, j ≠ k → g.no y j := by
  obtain ⟨a,_,l,y,_,r,t⟩ := h x trivial k d
  have neg : ∃ j, g.no y j := by
    by_contra e
    exact nt (pair l r d (fun j => .inr ((s y k (.inl t) j).resolve_right
      (fun p => e ⟨j,p⟩))))
  obtain ⟨j,b⟩ := neg
  obtain ⟨i,u,v⟩ := second h nt b
  have jk : j ≠ k := fun e => g.disjoint y j b (e.symm ▸ t)
  have ik : i ≠ k := fun e => v (e.symm ▸ t)
  refine ⟨a,y,l,r,t,?_⟩
  intro z ne
  have cases : z = j ∨ z = i := by omega
  rcases cases with rfl|rfl
  · exact b
  · exact (s y k (.inl t) _).resolve_left v

variable {W V E : Type} (T : Set (Pt W V E)) (v : V) (P : Fin 3 → E → W → Prop)
abbrev tests := signs T (fun _ => v) P

theorem strictSync : sync (tests T v P) := by
  intro x k h j
  by_contra b
  have m := (undefined T (fun _ => v) P x j).mp (not_or.mp b)
  exact not_or.mpr ((undefined T (fun _ => v) P x k).mpr m) h

/-- All three exclusive profiles must occur in the same world, even
when witnesses in different worlds are available in the input. -/
theorem profiles (w : win (tests T v P) Set.univ) (nt : ¬ triple (tests T v P)) :
    ∃ world, ∀ k, ∃ e, P k e world ∧ ∀ j, j ≠ k → ¬ P j e world := by
  obtain ⟨⟨x,_,k,d⟩,h⟩ := w
  have step := @exclusive _ _ (tests T v P) h nt (strictSync T v P)
  obtain ⟨_,y,_,_,t,b⟩ := step d
  refine ⟨y.val.world,?_⟩
  intro i
  have hit : ∃ z : ↥T, z.val.world = y.val.world ∧ (tests T v P).yes z i ∧
      ∀ j, j ≠ i → (tests T v P).no z j := by
    by_cases q : i = k
    · subst i
      exact ⟨y,rfl,t,b⟩
    obtain ⟨a,z,l,r,u,c⟩ := step (b i q)
    change a.val ≤ y.val at l
    change a.val ≤ z.val at r
    exact ⟨z,r.1.symm.trans l.1,u,c⟩
  obtain ⟨z,eq,⟨e,m,p⟩,c⟩ := hit
  rw [← eq]
  refine ⟨e,p,?_⟩
  intro j q
  obtain ⟨e',m',u⟩ := c j q
  cases Part.mem_unique m m'
  exact u

end Elliott2023.Reach.LexicalXV
