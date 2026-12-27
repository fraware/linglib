module

public import Mathlib.Data.Set.Basic

/-!
# Limits of pointwise reconstruction
-/

@[expose] public section
namespace Elliott2023.Reach.Limits

variable {α : Type*}

def Pointwise (D : Set α → Set α) :=
  ∀ s a, a ∈ D s ↔ a ∈ s ∧ a ∈ D {a}

def localize (D : Set α → Set α) (s : Set α) := {a ∈ s | a ∈ D {a}}

/-- If an eliminative decision is made separately on every input point and
agrees with D at singletons, its value on larger states is forced. -/
theorem unique (D F : Set α → Set α) (h : Pointwise F)
    (same : ∀ a, F {a} = D {a}) : F = localize D := by
  funext s
  ext a
  rw [h, same]
  rfl

theorem pointwise (D : Set α → Set α) : Pointwise (localize D) := by
  intro s a
  exact ⟨fun h ↦ ⟨h.1, rfl, h.2⟩, fun h ↦ ⟨h.1, h.2.2⟩⟩

/-- Boolean one-world specialization of (92), (96), (119). All students
are covered and each disjunct contributes, possibly on the same row. -/
def both (A B : α → Prop) :=
  (∀ a, A a ∨ B a) ∧ (∃ a, A a) ∧ (∃ a, B a)

def sequential (A B : α → Prop) :=
  (∃ a, A a) ∧ (∃ b, ¬ A b ∧ B b)

/-- Subject to coverage and both contributions, an exclusive witness on
the right exists iff some student fails the first predicate. -/
theorem exclusive_iff (A B : α → Prop) (h : both A B) :
    sequential A B ↔ ∃ b, ¬ A b := by
  constructor
  · rintro ⟨_, b, hn, -⟩
    exact ⟨b, hn⟩
  · rintro ⟨b, hn⟩
    exact ⟨h.2.1, b, hn, (h.1 b).resolve_left hn⟩

/-- Distinct predicates, one proper subset of the other. The ordinary
inference to two existentials succeeds. The asymmetric extension fails. -/
theorem overlap :
    let A : Bool → Prop := fun _ ↦ True
    let B : Bool → Prop := fun b ↦ b = true
    both A B ∧ ¬ sequential A B := by
  intro A B
  exact ⟨⟨fun _ ↦ .inl trivial, ⟨false, trivial⟩, true, rfl⟩,
    fun ⟨_, _, h, _⟩ ↦ h trivial⟩

end Elliott2023.Reach.Limits

namespace Elliott2023.Reach.Limits
variable {α : Type*}

/-- Remove every proposed denial that also has positive support.
In the application R relates each input to its value-preserving descendants. -/
def veto (R : α → α → Prop) (P N : Set α) :=
  {p ∈ N | ∀ q ∈ P, ¬ R p q}

/-- This is the largest subset of the proposed denials avoiding conflict. -/
theorem greatest (R : α → α → Prop) (P N M : Set α) :
    M ⊆ veto R P N ↔ M ⊆ N ∧ ∀ p ∈ M, ∀ q ∈ P, ¬ R p q :=
  ⟨fun h ↦ ⟨fun _ hp ↦ (h hp).1, fun _ hp ↦ (h hp).2⟩,
   fun h _ hp ↦ ⟨h.1 hp, h.2 _ hp⟩⟩

open scoped Classical
/-- Abstract a two-world might scope under a nonempty existential.
Pooled might supports every input, singleton denial retains the false world. -/
theorem conflict (s A : Set α) (hit : (s ∩ A).Nonempty) (miss : (s \ A).Nonempty) :
    let P := if (s ∩ A).Nonempty then s else ∅
    let N := s \ A
    (P ∩ N).Nonempty ∧ veto Eq P N = ∅ := by
  classical
  intro P N
  have he : P = s := by simp [P, hit]
  rw [he]
  obtain ⟨p,h⟩ := miss
  exact ⟨⟨p, h.1, h⟩, Set.eq_empty_of_forall_notMem fun q hq ↦ hq.2 q hq.1.1 rfl⟩

end Elliott2023.Reach.Limits
