import Research.Incidence

open DynamicSemantics BilateralUpdate
namespace Elliott2023.Reach.Stock
open Joint Incidence Blocks

theorem size (n : Nat) (hn : 3 ≤ n) :
    ∃ f : Fin n × Bool → Point, Function.Injective f ∧
      ∀ p, p ∈ team n ↔ ∃ z, f z = p := by
  refine ⟨fun z => if z.2 then vertex n z.1.val else link z.1.val,?_,?_⟩
  · rintro ⟨i,u⟩ ⟨j,v⟩ e
    cases u <;> cases v <;> simp only [Bool.false_eq_true,ite_false,ite_true] at e
    · have h : i.val = j.val := (tagLink j i).mp (e ▸ (tagLink i i).mpr rfl)
      rw [Fin.ext h]
    · exact (notBelow n j i (by rw [e])).elim
    · exact (notBelow n i j (by rw [e])).elim
    · have h := domains n i j hn i.isLt j.isLt (by rw [e])
      rw [Fin.ext h]
  · intro p
    constructor
    · rintro (⟨i,h,rfl⟩|⟨i,h,rfl⟩)
      · exact ⟨(⟨i,h⟩,true),rfl⟩
      · exact ⟨(⟨i,h⟩,false),rfl⟩
    · rintro ⟨⟨i,b⟩,rfl⟩
      cases b
      · exact .inr ⟨i,i.isLt,rfl⟩
      · exact .inl ⟨i,i.isLt,rfl⟩

theorem comparable (n : Nat) (hn : 3 ≤ n) :
    ∃ p ∈ team n, ∃ q ∈ team n, p ≤ q ∧ p ≠ q := by
  have t : 0 < n := by omega
  exact ⟨link 0,.inr ⟨0,t,rfl⟩,vertex n 0,.inl ⟨0,t,rfl⟩,
    (below _ _ _).mpr ⟨t,.inl rfl⟩,
    fun e => notBelow n 0 0 (by rw [e])⟩

def domainStep (p q : Point) := p.world = q.world ∧ p.domain ⊆ q.domain

theorem transport (n : Nat) (hn : 3 ≤ n) (p q : Point)
    (a : p ∈ team n) (b : q ∈ team n) :
    domainStep p q ↔ p ≤ q := by
  exact ⟨fun h => (sameOrder n hn p q a b).mp h.2,
    fun h => ⟨rfl,(sameOrder n hn p q a b).mpr h⟩⟩

theorem domainBlock (n : Nat) (hn : 3 ≤ n) (s : Set Point) (sub : s ⊆ team n)
    (p : Point) (h : p ∈ s) (k : Nat) :
    (∃ q ∈ s, domainStep q p ∧ ∃ t ∈ (atomAt k).positive s, domainStep q t) ↔
      blocked (atomAt k) s p := by
  constructor
  · rintro ⟨q,a,b,t,c,d⟩
    exact ⟨q,a,(transport n hn q p (sub a) (sub h)).mp b,t,c,
      (transport n hn q t (sub a) (sub (mem_positive_pred1.mp c).1)).mp d⟩
  · rintro ⟨q,a,b,t,c,d⟩
    exact ⟨q,a,(transport n hn q p (sub a) (sub h)).mpr b,t,c,
      (transport n hn q t (sub a) (sub (mem_positive_pred1.mp c).1)).mpr d⟩

end Elliott2023.Reach.Stock
