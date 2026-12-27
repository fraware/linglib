import Research.Girth

namespace Elliott2023.Reach.Witness
open Girth

/- Each selected vertex needs a selected successor and a selected
neutral link licensing that step. Links may be reused. -/
variable (E : Nat → Nat → Nat → Prop)
def valid (v d : Finset Nat) :=
  v.Nonempty ∧ ∀ i ∈ v, ∃ j ∈ v, ∃ k ∈ d, E i j k

def tour (a b v : Finset Nat) (f k : Nat → Nat) :=
  v ⊆ a ∧ orbit v f ∧ ∀ i ∈ v, k i ∈ b ∧ E i (f i) (k i)

theorem reduce (a b v d : Finset Nat) (sub : v ⊆ a) (links : d ⊆ b) (h : valid E v d) :
    ∃ w f k, tour E a b w f k ∧ w ⊆ v ∧ w.image k ⊆ d := by
  classical
  have t (i : Nat) : ∃ p : Nat × Nat, i ∈ v → p.1 ∈ v ∧ p.2 ∈ d ∧ E i p.1 p.2 := by
    by_cases c : i ∈ v
    · obtain ⟨j,u,k,l,e⟩ := h.2 i c
      exact ⟨(j,k),fun _ => ⟨u,l,e⟩⟩
    · exact ⟨(0,0),fun z => (c z).elim⟩
  choose p hp using t
  obtain ⟨w,u,g⟩ := extract v (fun i => (p i).1) h.1 (fun i r => (hp i r).1)
  refine ⟨w,_,fun i => (p i).2,⟨u.trans sub,g,?_⟩,u,?_⟩
  · exact fun i r => ⟨links (hp i (u r)).2.1,(hp i (u r)).2.2⟩
  · intro j l
    obtain ⟨i,r,rfl⟩ := Finset.mem_image.mp l
    exact (hp i (u r)).2.1

theorem pack (a b v : Finset Nat) (f k : Nat → Nat) (h : tour E a b v f k) :
    v.image k ⊆ b ∧ valid E v (v.image k) := by
  constructor
  · intro j l
    obtain ⟨i,r,rfl⟩ := Finset.mem_image.mp l
    exact (h.2.2 i r).1
  · exact ⟨h.2.1.1,fun i r => ⟨f i,h.2.1.2.1 i r,k i,
      Finset.mem_image.mpr ⟨i,r,rfl⟩,(h.2.2 i r).2⟩⟩

theorem optimum (a b : Finset Nat) (m : Nat) :
    (∃ v ⊆ a, ∃ d ⊆ b, valid E v d ∧ v.card + d.card ≤ m) ↔
      ∃ v f k, tour E a b v f k ∧ v.card + (v.image k).card ≤ m := by
  constructor
  · rintro ⟨v,u,d,l,h,t⟩
    obtain ⟨w,f,k,g,x,y⟩ := reduce E a b v d u l h
    exact ⟨w,f,k,g,(Nat.add_le_add (Finset.card_le_card x) (Finset.card_le_card y)).trans t⟩
  · rintro ⟨v,f,k,g,t⟩
    obtain ⟨x,y⟩ := pack E a b v f k g
    exact ⟨v,g.1,_,x,y,t⟩

theorem factor_two (a b v : Finset Nat) (f k : Nat → Nat) (h : tour E a b v f k) :
    ∃ d ⊆ b, valid E v d ∧ v.card + d.card ≤ 2 * v.card := by
  obtain ⟨x,y⟩ := pack E a b v f k h
  exact ⟨_,x,y,by have z : (v.image k).card ≤ v.card := Finset.card_image_le; omega⟩

end Elliott2023.Reach.Witness
