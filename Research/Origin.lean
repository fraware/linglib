import Research.Assertable

namespace Elliott2023.Reach.Origin
open Assertable

/-- An incoming link supplies value 1 for its own colour. -/
def yes (n k j : Nat) := ∃ r < n, next n r = j ∧ r % 3 = k

/-- The extension relation from a selected link to an endpoint. -/
def incident (n r i : Nat) := r = i ∨ next n r = i

/-- Common ancestors of two selected vertices after the reset.
The diagonal is the vertex itself. Off diagonal only selected links
are possible. Before reset distinct seed values exclude all links. -/
def common (n : Nat) (L : Nat → Prop) (i j : Nat) :=
  i = j ∨ ∃ r < n, L r ∧ incident n r i ∧ incident n r j

def blocked (n : Nat) (V L : Nat → Prop) (i : Nat) :=
  ∃ j < n, V j ∧ yes n (i % 3) j ∧ common n L i j

def observed (n : Nat) (V L : Nat → Prop) :=
  ∃ i < n, V i ∧ ¬ blocked n V L i

variable {n : Nat} {V L : Nat → Prop}

theorem colour (h : n % 3 = 0) {i : Nat} (hi : i < n) :
    next n i % 3 = (i+1) % 3 := by
  unfold next
  split <;> omega

theorem collision (h : n % 3 = 0) {i : Nat} (hi : i < n) :
    blocked n V L i ↔ L i ∧ V (next n i) := by
  constructor
  · rintro ⟨j,hj,v,⟨a,ha,e,c⟩,s⟩
    have d := colour h ha
    rw [e] at d
    rcases s with rfl | ⟨r,hr,l,x,y⟩
    · omega
    have f := colour h hr
    rcases x with x|x <;> rcases y with y|y
    · omega
    · subst r
      exact ⟨l,y.symm ▸ v⟩
    · omega
    · omega
  · rintro ⟨l,v⟩
    exact ⟨_,by unfold next; split <;> omega,v,⟨i,hi,rfl,rfl⟩,
      .inr ⟨i,hi,l,.inl rfl,.inr rfl⟩⟩

theorem exposure (h : n % 3 = 0) :
    observed n V L ↔ defect n V L := by
  unfold observed defect
  exact exists_congr fun _ => and_congr_right fun hi =>
    and_congr_right fun _ => not_congr (collision h hi)

theorem intact (h : n % 3 = 0) :
    observed n V (fun _ => False) ↔ ∃ i < n, V i := by
  rw [exposure h]
  simp [defect]

/-- At the positive output of the possibility test, copying into
nonempty date fibres and then resetting the seed preserves witnesses. -/
def copied (D : Type) (n : Nat) (V L : Nat → Prop) :=
  ∃ d : D, ∃ i < n, V i ∧ ¬ ∃ e : D, ∃ j < n,
    V j ∧ yes n (i % 3) j ∧ d = e ∧ common n L i j

theorem copies (D : Type) [Nonempty D] :
    copied D n V L ↔ observed n V L := by
  constructor
  · rintro ⟨d,i,k,v,z⟩
    exact ⟨i,k,v,fun ⟨j,t,w,p,a⟩ => z ⟨d,j,t,w,p,rfl,a⟩⟩
  · rintro ⟨i,k,v,z⟩
    obtain ⟨d⟩ := ‹Nonempty D›
    exact ⟨d,i,k,v,fun ⟨_,j,t,w,p,_,a⟩ => z ⟨j,t,w,p,a⟩⟩

theorem reversal (D : Type) [Nonempty D] (hn : 0 < n) (h : n % 3 = 0)
    (anchor a b : Prop) (single : Test) (u v : Prop) (one : ¬ (u ∧ v)) :
    let main := ∃ i < n, V i ∨ L i
    strict (raw (seq ⟨∃ i < n, V i,a⟩ (mix main anchor)))
      (repaired (seq ⟨copied D n V L,b⟩ (mix main anchor)) (seq single (mix u v))) ↔
      anchor ∧ ∀ i < n, V i ∧ L i := by
  simp only [copies, exposure h]
  exact both n hn V L anchor a b single u v one

end Elliott2023.Reach.Origin
