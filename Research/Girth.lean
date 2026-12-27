import Research.Rebind
import Mathlib.Data.Finset.Card

namespace Elliott2023.Reach.Girth
open Cycle Rebind

abbrev Rows := Finset (Nat × Nat)
def rel (s : Rows) : Team := fun x y => (x,y) ∈ s
def wins (s : Rows) := live (formula.yes (rel s))

theorem criterion (s : Rows) : wins s ↔ passes (rel s) := by
  constructor
  · rintro ⟨x,y,h⟩
    exact ((reduction _ x y).mp h).2
  · intro h
    obtain ⟨x,y,t,_⟩ := ((closure _).mp h).2.2
    exact ⟨x,y,(reduction _ x y).mpr ⟨t,h⟩⟩

/-- A finite nonempty successor system with one orbit. -/
def closed (v : Finset Nat) (f : Nat → Nat) := ∀ i ∈ v, f i ∈ v
def orbit (v : Finset Nat) (f : Nat → Nat) :=
  v.Nonempty ∧ closed v f ∧ ∀ w ⊆ v, w.Nonempty → closed w f → v ⊆ w

theorem extract (v : Finset Nat) (f : Nat → Nat) (h : v.Nonempty) (c : closed v f) :
    ∃ w ⊆ v, orbit w f := by
  classical
  let p := fun n => ∃ w ⊆ v, w.Nonempty ∧ closed w f ∧ w.card = n
  have ex : ∃ n, p n := ⟨_,v,Finset.Subset.refl _,h,c,rfl⟩
  obtain ⟨w,sub,ne,k,e⟩ := Nat.find_spec ex
  refine ⟨w,sub,ne,k,fun u t a b => ?_⟩
  have l : w.card ≤ u.card := e ▸ Nat.find_min' ex ⟨u,t.trans sub,a,b,rfl⟩
  exact (Finset.eq_of_subset_of_card_le t l).symm.subset

/-- Every vertex reaches every other by iterating the chosen edges. -/
theorem connected (v : Finset Nat) (f : Nat → Nat) (h : orbit v f)
    (i j : Nat) (a : i ∈ v) (b : j ∈ v) : ∃ n : Nat, f^[n] i = j := by
  classical
  let w := v.filter (fun k => ∃ n : Nat, f^[n] i = k)
  have c : closed w f := by
    intro k t
    obtain ⟨u,n,rfl⟩ := Finset.mem_filter.mp t
    exact Finset.mem_filter.mpr ⟨h.2.1 _ u,n+1,Function.iterate_succ_apply' _ _ _⟩
  have n : w.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨a,0,rfl⟩⟩
  exact (Finset.mem_filter.mp (h.2.2 w (Finset.filter_subset _ _) n c b)).2

def circuit (s : Rows) (v : Finset Nat) (f : Nat → Nat) :=
  orbit v f ∧ ∀ i ∈ v, (i,i) ∈ s ∧ (f i,i) ∈ s ∧ f i ≠ i

def pack (v : Finset Nat) (f : Nat → Nat) : Rows :=
  v.image (fun i => (i,i)) ∪ v.image (fun i => (f i,i))

theorem size (s : Rows) (v : Finset Nat) (f : Nat → Nat) (h : circuit s v f) :
    pack v f ⊆ s ∧ (pack v f).card = 2 * v.card ∧ wins (pack v f) := by
  have d (i) (t : i ∈ v) : (i,i) ∈ pack v f :=
    Finset.mem_union.mpr (.inl (Finset.mem_image.mpr ⟨i,t,rfl⟩))
  have e (i) (t : i ∈ v) : (f i,i) ∈ pack v f :=
    Finset.mem_union.mpr (.inr (Finset.mem_image.mpr ⟨i,t,rfl⟩))
  have split (x y) (t : (x,y) ∈ pack v f) : y ∈ v ∧ (x = y ∨ x = f y) := by
    simp [pack] at t
    grind
  refine ⟨?_,?_,?_⟩
  · rintro ⟨x,y⟩ t
    obtain ⟨a,rfl|rfl⟩ := split x y t
    · exact (h.2 _ a).1
    · exact (h.2 _ a).2.1
  · unfold pack
    rw [Finset.card_union_of_disjoint,Finset.card_image_of_injective,
      Finset.card_image_of_injective,Nat.two_mul]
    · exact fun _ _ eq => congrArg Prod.snd eq
    · exact fun _ _ eq => congrArg Prod.snd eq
    · apply Finset.disjoint_left.mpr
      intro p a b
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp a
      obtain ⟨j,t,k⟩ := Finset.mem_image.mp b
      exact (h.2 j t).2.2 ((congrArg Prod.fst k).trans (congrArg Prod.snd k).symm)
  · obtain ⟨i,t⟩ := h.1.1
    apply (criterion _).mpr
    apply (closure _).mpr
    refine ⟨?_,?_,f i,i,e i t,(h.2 i t).2.2⟩
    · intro x y a
      obtain ⟨k,rfl|rfl⟩ := split x y a
      · exact d _ k
      · exact d _ (h.1.2.1 _ k)
    · intro x y a
      have k := (split x y a).1
      exact ⟨f y,e y k,(h.2 y k).2.2⟩

theorem lower (s t : Rows) (sub : t ⊆ s) (h : wins t) :
    ∃ v f, circuit s v f ∧ 2 * v.card ≤ t.card := by
  classical
  obtain ⟨a,b,x,y,k,_⟩ := (closure _).mp ((criterion t).mp h)
  let v := t.image Prod.fst
  have d (i) (u : i ∈ v) : (i,i) ∈ t := by
    obtain ⟨⟨j,l⟩,r,rfl⟩ := Finset.mem_image.mp u
    exact a j l r
  have z : ∀ i, ∃ j, i ∈ v → (j,i) ∈ t ∧ j ≠ i := by
    intro i
    by_cases u : i ∈ v
    · obtain ⟨j,l⟩ := b i i (d i u)
      exact ⟨j,fun _ => l⟩
    · exact ⟨i,fun r => (u r).elim⟩
  choose f hf using z
  obtain ⟨w,u,g⟩ := extract v f ⟨x,Finset.mem_image.mpr ⟨(x,y),k,rfl⟩⟩
    (fun i l => Finset.mem_image.mpr ⟨(f i,i),(hf i l).1,rfl⟩)
  have m : circuit t w f := ⟨g,fun i l => ⟨d i (u l),hf i (u l)⟩⟩
  obtain ⟨p,q,_⟩ := size t w f m
  exact ⟨w,f,⟨g,fun i l => ⟨sub (d i (u l)),sub (hf i (u l)).1,(hf i (u l)).2⟩⟩,
    q ▸ Finset.card_le_card p⟩

/-- All budgets, including zero and acyclic inputs. -/
theorem exact_budget (s : Rows) (b : Nat) :
    (∃ t ⊆ s, wins t ∧ t.card ≤ b) ↔ ∃ v f, circuit s v f ∧ 2 * v.card ≤ b := by
  constructor
  · rintro ⟨t,a,h,k⟩
    obtain ⟨v,f,c,z⟩ := lower s t a h
    exact ⟨v,f,c,z.trans k⟩
  · rintro ⟨v,f,c,z⟩
    obtain ⟨a,k,h⟩ := size s v f c
    exact ⟨_,a,h,k.symm ▸ z⟩

end Elliott2023.Reach.Girth
