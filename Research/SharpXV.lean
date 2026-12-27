import Research.ReferenceXV

open DynamicSemantics BilateralUpdate
namespace Elliott2023.Reach.SharpXV
open Joint ReferenceXV
noncomputable section
variable {K : Type} [DecidableEq K]
abbrev Record (K : Type) := Pt Unit (Sum K K) Bool

def root (K : Type) : Record K := ⟨(),fun _ => .some false⟩
def base (k : K) : Record K := ⟨(),fun
  | .inl i => if k = i then .some false else .none
  | .inr _ => .none⟩
def leaf (k : K) : Record K := ⟨(),fun
  | .inl i => if k = i then .some false else .none
  | .inr i => if k = i then .some true else .none⟩
def team (K : Type) [DecidableEq K] : Set (Record K) :=
  {p | p = root K ∨ (∃ i, p = base i) ∨ ∃ i, p = leaf i}
def test (_ : K) (b : Bool) (_ : Unit) := b = true

theorem lower (k : K) : base k ≤ root K ∧ base k ≤ leaf k := by
  constructor <;> refine Possibility.le_def.mpr ⟨rfl,?_⟩ <;>
    rintro (i|i) b h <;> by_cases q : k = i <;> simp_all [base,root,leaf]

variable {S : Set (Record K)}
theorem forced (sub : S ⊆ team K) {p : Record K} (u : p ∈ S) {k : K}
    (m : p ∈ (pred1 (test k) (.inr k)).negative S) : p = root K := by
  rcases sub u with h|⟨j,rfl⟩|⟨j,rfl⟩
  · exact h
  · simp [mem_negative_pred1,base] at m
  · by_cases q : j = k <;> simp [mem_negative_pred1,leaf,q,test] at m

theorem sole (sub : S ⊆ team K) {p : Record K} (u : p ∈ S) {k : K}
    (m : p ∈ (pred1 (test k) (.inr k)).positive S) : p = leaf k := by
  rcases sub u with rfl|⟨j,rfl⟩|⟨j,rfl⟩
  · simp [mem_positive_pred1,root,test] at m
  · simp [mem_positive_pred1,base] at m
  · by_cases q : j = k
    · rw [q]
    · simp [mem_positive_pred1,leaf,q] at m

theorem onlyBase (sub : S ⊆ team K) {p : Record K} (u : p ∈ S) {k : K}
    (l : p ≤ root K) (r : p ≤ leaf k) : p = base k := by
  rcases sub u with rfl|⟨j,rfl⟩|⟨j,rfl⟩
  · have t := r.2 (.inr k) false (by simp [root])
    simp [leaf] at t
  · have t := r.2 (.inl j) false (by simp [base])
    by_cases q : k = j
    · rw [q]
    · simp [leaf,q] at t
  · have t := l.2 (.inr j) true (by simp [leaf])
    simp [root] at t

/-- With one and two indices these are the sharp three- and five-row inputs. -/
theorem exact [Nonempty K] (sub : S ⊆ team K) :
    contrast S Sum.inr test ↔ S = team K := by
  constructor
  · rintro ⟨⟨k,p,m⟩,h⟩
    have u := (mem_negative_pred1.mp m).1
    have eq := forced sub u m
    subst p
    have both : ∀ i : K, base i ∈ S ∧ leaf i ∈ S := by
      intro i
      by_contra e
      apply h i (root K)
      refine ⟨mem_negative_pred1.mpr ⟨u,false,by simp [root],by simp [test]⟩,
        by simp [mem_positive_pred1,root,test],?_⟩
      intro a ha l y t r
      have hy := (mem_positive_pred1.mp t).1
      have ey := sole sub hy t
      subst y
      have ea := onlyBase sub ha l r
      subst a
      exact e ⟨ha,hy⟩
    apply Set.Subset.antisymm sub
    rintro _ (rfl|⟨j,rfl⟩|⟨j,rfl⟩)
    · exact u
    · exact (both j).1
    · exact (both j).2
  · intro eq
    subst S
    obtain ⟨k⟩ := ‹Nonempty K›
    constructor
    · exact ⟨k,root K,mem_negative_pred1.mpr ⟨.inl rfl,false,by simp [root],by simp [test]⟩⟩
    · rintro i p ⟨m,_,b⟩
      have eq := forced sub (mem_negative_pred1.mp m).1 m
      subst p
      exact b (base i) (.inr (.inl ⟨i,rfl⟩)) (lower i).1 (leaf i)
        (mem_positive_pred1.mpr ⟨.inr (.inr ⟨i,rfl⟩),true,by simp [leaf],rfl⟩) (lower i).2


/-- A denial, one supporting ancestor per test and one positive per test. -/
def encode : Option (Sum K K) → Record K
  | none => root K
  | some (.inl k) => base k
  | some (.inr k) => leaf k

theorem distinct : Function.Injective (encode (K := K)) := by
  rintro (_|(_|_)) (_|(_|_)) eq
  · rfl
  · rename_i j
    have t := congrArg (fun p => p.assignment (.inr j)) eq
    simp [encode,root,base] at t
  · rename_i j
    have t := congrArg (fun p => p.assignment (.inr j)) eq
    simp [encode,root,leaf] at t
  · rename_i i
    have t := congrArg (fun p => p.assignment (.inr i)) eq
    simp [encode,root,base] at t
  · rename_i i j
    by_cases q : i = j
    · rw [q]
    have t := congrArg (fun p => p.assignment (.inl j)) eq
    simp [encode,base,q] at t
  · rename_i i j
    have t := congrArg (fun p => p.assignment (.inr j)) eq
    simp [encode,base,leaf] at t
  · rename_i i
    have t := congrArg (fun p => p.assignment (.inr i)) eq
    simp [encode,root,leaf] at t
  · rename_i i j
    have t := congrArg (fun p => p.assignment (.inr i)) eq
    simp [encode,leaf,base] at t
  · rename_i i j
    by_cases q : i = j
    · rw [q]
    have t := congrArg (fun p => p.assignment (.inr j)) eq
    simp [encode,leaf,q] at t

theorem image : Set.range (encode (K := K)) = team K := by
  ext p
  constructor
  · rintro ⟨(_|(i|i)),rfl⟩
    · exact .inl rfl
    · exact .inr (.inl ⟨i,rfl⟩)
    · exact .inr (.inr ⟨i,rfl⟩)
  · rintro (rfl|⟨j,rfl⟩|⟨j,rfl⟩)
    · exact ⟨none,rfl⟩
    · exact ⟨some (.inl j),rfl⟩
    · exact ⟨some (.inr j),rfl⟩

end
end Elliott2023.Reach.SharpXV
