import Std

namespace Elliott2023.Reach.Quotient

/-- Modal queries on a row graph. The three existential directions
express subsistence, ancestry and global existence. -/
inductive Query where
  | atom (k : Nat)
  | neg (a : Query)
  | both (a b : Query)
  | up (a : Query)
  | down (a : Query)
  | anywhere (a : Query)

structure Frame (I : Type) where
  rel : I → I → Prop
  color : Nat → I → Prop

variable {I J : Type} (A : Frame I) (B : Frame J) (f : I → J)
def eval : Query → I → Prop
  | .atom k,i => A.color k i
  | .neg a,i => ¬ eval a i
  | .both a b,i => eval a i ∧ eval b i
  | .up a,i => ∃ j, A.rel i j ∧ eval a j
  | .down a,i => ∃ j, A.rel j i ∧ eval a j
  | .anywhere a,_ => ∃ j, eval a j

structure MapOK : Prop where
  onto : ∀ j, ∃ i, f i = j
  labels : ∀ i k, A.color k i ↔ B.color k (f i)
  forth : ∀ i j, A.rel i j → B.rel (f i) (f j)
  up : ∀ i y, B.rel (f i) y → ∃ j, A.rel i j ∧ f j = y
  down : ∀ i y, B.rel y (f i) → ∃ j, A.rel j i ∧ f j = y

theorem invariant (h : MapOK A B f) (q : Query) (i : I) :
    eval A q i ↔ eval B q (f i) := by
  induction q generalizing i with
  | atom k => exact h.labels i k
  | neg a ih => exact not_congr (ih i)
  | both a b u v => exact and_congr (u i) (v i)
  | up a ih =>
    constructor
    · rintro ⟨j,r,t⟩
      exact ⟨f j,h.forth i j r,(ih j).mp t⟩
    · rintro ⟨y,r,t⟩
      obtain ⟨j,k,rfl⟩ := h.up i y r
      exact ⟨j,k,(ih j).mpr t⟩
  | down a ih =>
    constructor
    · rintro ⟨j,r,t⟩
      exact ⟨f j,h.forth j i r,(ih j).mp t⟩
    · rintro ⟨y,r,t⟩
      obtain ⟨j,k,rfl⟩ := h.down i y r
      exact ⟨j,k,(ih j).mpr t⟩
  | anywhere a ih =>
    constructor
    · rintro ⟨j,t⟩
      exact ⟨f j,(ih j).mp t⟩
    · rintro ⟨y,t⟩
      obtain ⟨j,rfl⟩ := h.onto y
      exact ⟨j,(ih j).mpr t⟩

open Query

def guard (input pos negs : Query) :=
  both negs (both (neg pos) (neg (down (both input (up pos)))))

theorem guard_spec (input pos negs : Query) (i : I) :
    eval A (guard input pos negs) i ↔ eval A negs i ∧ ¬ eval A pos i ∧
      ¬ ∃ j, A.rel j i ∧ eval A input j ∧ ∃ k, A.rel j k ∧ eval A pos k := by
  rfl

end Elliott2023.Reach.Quotient
