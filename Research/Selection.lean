import Research.Threshold
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range

namespace Elliott2023.Reach.Selection
open Threshold Cycle

/- p and n indicate selected positive and negative tokens.
A negative token survives exactly in the absence of its positive mate. -/
variable {V : Type} (pol : Nat → Bool) (lit : Nat → V → Prop)
def sat (m : Nat) (val : V → Prop) :=
  ∀ i < m, ∃ v, lit i v ∧ (if pol i then val v else ¬ val v)

def good (m : Nat) (a b : Nat → Prop) (p n : V → Prop) :=
  a 0 ∧ (∀ i < m, a i → b i) ∧ (∀ i < m, b i → a (nextRow m i)) ∧
  ∀ i < m, a i → ∃ v, lit i v ∧ (if pol i then p v else n v ∧ ¬ p v)

theorem clock (m : Nat) (hm : 2 ≤ m) (a b : Nat → Prop)
    (start : a 0) (ab : ∀ i < m, a i → b i) (ba : ∀ i < m, b i → a (nextRow m i)) :
    ∀ i < m, a i ∧ b i := by
  apply (Threshold.zero m hm a b).mp
  refine ⟨⟨0,by omega,start⟩,?_⟩
  rintro ⟨i,u,t,z⟩
  exact z ⟨ab i u t,ba i u (ab i u t)⟩

theorem reduction (m : Nat) (hm : 2 ≤ m) :
    (∃ val, sat pol lit m val) ↔ ∃ a b p n, good pol lit m a b p n := by
  constructor
  · rintro ⟨v,h⟩
    refine ⟨fun _ => True,fun _ => True,v,fun x => ¬ v x,trivial,
      fun _ _ _ => trivial,fun _ _ _ => trivial,?_⟩
    intro i u _
    obtain ⟨x,l,z⟩ := h i u
    refine ⟨x,l,?_⟩
    cases e : pol i <;> simp [e] at z ⊢ <;> exact z
  · rintro ⟨a,b,p,n,t,x,y,z⟩
    refine ⟨p,?_⟩
    intro i u
    obtain ⟨v,l,k⟩ := z i u (clock m hm a b t x y i u).1
    refine ⟨v,l,?_⟩
    cases e : pol i <;> simp [e] at k ⊢
    · exact k.2
    · exact k

/-- Vertex cover on m indexed edges. The first sort contains
edge rows, the second contains chosen endpoint rows. -/
def cover (m : Nat) (left right : Nat → V) (t : Finset V) :=
  ∀ i < m, left i ∈ t ∨ right i ∈ t

theorem budget (m k : Nat) (hm : 2 ≤ m) (left right : Nat → V) :
    (∃ t, cover m left right t ∧ t.card ≤ k) ↔
      ∃ (a : Finset Nat) (t : Finset V), 0 ∈ a ∧
        (∀ i < m, i ∈ a → nextRow m i ∈ a ∧ (left i ∈ t ∨ right i ∈ t)) ∧
        a.card + t.card ≤ m+k := by
  constructor
  · rintro ⟨t,h,z⟩
    refine ⟨Finset.range m,t,Finset.mem_range.mpr (by omega),?_,by simpa using z⟩
    exact fun i u _ => ⟨Finset.mem_range.mpr (step m i hm u).1,h i u⟩
  · rintro ⟨a,t,h,z,q⟩
    have d := clock m hm (· ∈ a) (· ∈ a) h (fun _ _ u => u) (fun i l u => (z i l u).1)
    have sub : Finset.range m ⊆ a := fun i r => (d i (Finset.mem_range.mp r)).1
    have v := Finset.card_le_card sub
    rw [Finset.card_range] at v
    exact ⟨t,fun i l => (z i l (d i l).1).2,by omega⟩

end Elliott2023.Reach.Selection
