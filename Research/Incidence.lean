import Research.Blocks

open DynamicSemantics BilateralUpdate
namespace Elliott2023.Reach.Incidence
open Joint Blocks Cycle

abbrev Reg := Sum Nat Nat
abbrev Point := Pt Unit Reg Nat
def incident (n k i : Nat) := k < n ∧ (i = k ∨ i = nextRow n k)
open Classical
noncomputable section

def vertex (n i : Nat) : Point :=
  ⟨(), fun v => match v with
    | .inl k => if k = i % 3 then .some 0 else
        if k = (i+2) % 3 ∨ k = 3 then .some 1 else .none
    | .inr k => if incident n k i then .some 1 else .none⟩

def link (i : Nat) : Point :=
  ⟨(), fun v => if v = .inr i ∨ v = .inl 3 then .some 1 else .none⟩

def team (n : Nat) : Set Point :=
  {p | (∃ i < n, p = vertex n i) ∨ ∃ i < n, p = link i}

def atomAt (k : Nat) : BilateralUpdate Unit Reg Nat := pred1 (fun e _ => e = 1) (.inl k)

theorem shift (n i : Nat) (m : n % 3 = 0) (t : i < n) :
    nextRow n i % 3 = (i+1) % 3 := by
  unfold nextRow
  split <;> omega

theorem tag (n i k : Nat) :
    Sum.inr k ∈ (vertex n i).domain ↔ incident n k i := by
  by_cases h : incident n k i <;> simp [Possibility.domain,vertex,h]

theorem tagLink (i k : Nat) : Sum.inr k ∈ (link i).domain ↔ k = i := by
  by_cases h : k = i <;> simp [Possibility.domain,link,h]

theorem below (n k i : Nat) : link k ≤ vertex n i ↔ incident n k i := by
  constructor
  · intro h
    have e := (Possibility.le_def.mp h).2 (.inr k) 1 (by simp [link])
    by_contra z
    simp [vertex,z] at e
  · intro h
    refine Possibility.le_def.mpr ⟨rfl,?_⟩
    intro v d t
    by_cases b : v = .inr k ∨ v = .inl 3
    · simp [link,b] at t
      rcases b with rfl|rfl
      · simp [vertex,h,t]
      · simp [vertex,t,show 3 ≠ i % 3 by omega]
    · simp [link,b] at t

theorem domains (n i j : Nat) (hn : 3 ≤ n) (hi : i < n) (hj : j < n)
    (h : (vertex n i).domain ⊆ (vertex n j).domain) : i = j := by
  have a := (tag n j i).mp (h ((tag n i i).mpr ⟨hi,.inl rfl⟩))
  let p := if i = 0 then n-1 else i-1
  have b : incident n p i := by
    unfold incident nextRow p
    split_ifs <;> omega
  have c := (tag n j p).mp (h ((tag n i p).mpr b))
  unfold incident nextRow at a c
  unfold p at c
  split_ifs at a c <;> omega

theorem notBelow (n i k : Nat) :
    ¬ (vertex n i).domain ⊆ (link k).domain := by
  intro h
  have t := h (show Sum.inl (i%3) ∈ (vertex n i).domain by simp [Possibility.domain,vertex])
  simp [Possibility.domain,link,show i % 3 ≠ 3 by omega] at t

theorem sameOrder (n : Nat) (hn : 3 ≤ n) (p q : Point) (a : p ∈ team n) (b : q ∈ team n) :
    (p.domain ⊆ q.domain) ↔ p ≤ q := by
  constructor
  · intro h
    rcases a with ⟨i,u,rfl⟩|⟨i,u,rfl⟩ <;> rcases b with ⟨j,v,rfl⟩|⟨j,v,rfl⟩
    · rw [domains _ _ _ hn u v h]
    · exact (notBelow _ _ _ h).elim
    · exact (below _ _ _).mpr ((tag _ _ _).mp (h ((tagLink i i).mpr rfl)))
    · rw [(tagLink j i).mp (h ((tagLink i i).mpr rfl))]
  · intro h x t
    obtain ⟨e,k⟩ := Part.dom_iff_mem.mp t
    exact ((Possibility.le_def.mp h).2 x e k).fst

theorem positive (n k : Nat) (hk : k < 3) (s : Set Point) (sub : s ⊆ team n) (p : Point) :
    p ∈ (atomAt k).positive s ↔ ∃ j < n, k = (j+2)%3 ∧ p ∈ s ∧ p = vertex n j := by
  rw [atomAt,mem_positive_pred1]
  constructor
  · rintro ⟨t,d,u,rfl⟩
    rcases sub t with ⟨j,v,rfl⟩|⟨j,v,rfl⟩
    · refine ⟨j,v,?_,t,rfl⟩
      by_contra z
      simp [vertex,z,show k ≠ 3 by omega] at u
      split at u <;> simp_all
    · simp [link,show k ≠ 3 by omega] at u
  · rintro ⟨j,v,rfl,t,rfl⟩
    exact ⟨t,1,by simp [vertex,show (j+2)%3 ≠ j%3 by omega],rfl⟩

theorem layout (n : Nat) (hn : 3 ≤ n) (m : n % 3 = 0)
    (s : Set Point) (sub : s ⊆ team n) : Layout n s atomAt (vertex n) link where
  neg := by
    intro k hk p
    rw [atomAt,mem_negative_pred1]
    constructor
    · rintro ⟨t,d,u,z⟩
      rcases sub t with ⟨i,v,rfl⟩|⟨i,v,rfl⟩
      · refine ⟨i,v,?_,t,rfl⟩
        by_contra w
        simp [vertex,Ne.symm w] at u
        split at u <;> simp_all
      · simp [link,show k ≠ 3 by omega] at u
    · rintro ⟨i,_,rfl,t,rfl⟩
      exact ⟨t,0,by simp [vertex],by decide⟩
  link := by
    intro i hi _
    have hk : i%3 < 3 := by omega
    constructor
    · rintro ⟨p,t,a,q,b,c⟩
      obtain ⟨j,hj,e,u,rfl⟩ := (positive n _ hk s sub q).mp b
      rcases sub t with ⟨k,v,rfl⟩|⟨k,v,rfl⟩
      · have x := domains n k i hn v hi ((sameOrder n hn _ _ (sub t) (.inl ⟨i,hi,rfl⟩)).mpr a)
        have y := domains n k j hn v hj ((sameOrder n hn _ _ (sub t) (sub u)).mpr c)
        omega
      · have x := (below _ _ _).mp a
        have y := (below _ _ _).mp c
        have z := shift n k m v
        have g : k = i ∧ j = nextRow n i := by
          unfold incident at x y
          rcases x.2 with rfl|rfl <;> rcases y.2 with rfl|rfl <;> constructor <;> omega
        rw [← g.1]
        exact ⟨t,by rw [g.1,← g.2]; exact u⟩
    · rintro ⟨t,u⟩
      refine ⟨_,t,(below _ _ _).mpr ⟨hi,.inl rfl⟩,_,?_,(below _ _ _).mpr ⟨hi,.inr rfl⟩⟩
      apply (positive n _ hk s sub _).mpr
      exact ⟨_,(step n i (by omega) hi).1,by have := shift n i m hi; omega,u,rfl⟩

theorem exact (n : Nat) (hn : 3 ≤ n) (m : n % 3 = 0) (s : Set Point) (sub : s ⊆ team n) :
    (((old atomAt).positive s).Nonempty ∧ ¬ ((revised atomAt).run.positive s).Nonempty) ↔
      s = team n := by
  rw [separation (by omega) (layout n hn m s sub)]
  constructor
  · intro h
    refine Set.Subset.antisymm sub ?_
    rintro _ (⟨i,u,rfl⟩|⟨i,u,rfl⟩)
    · exact (h i u).1
    · exact (h i u).2
  · rintro rfl i u
    exact ⟨.inl ⟨i,u,rfl⟩,.inr ⟨i,u,rfl⟩⟩

end
end Elliott2023.Reach.Incidence
