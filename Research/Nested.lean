import Research.Fibers

/-! A context is partitioned by a static binary decision tree. A leaf
uses the anaphoric gate. At an internal node both child tests must pass.
Rows in distinct leaves have distinct path tags. Lists present sets of
rows by membership. Repeated entries only increase the stated budget. -/
namespace Elliott2023.Reach.Nested
open Fibers
variable {I W X : Type}

inductive Tree (I : Type) where
  | leaf (rows : List I)
  | fork (left right : Tree I)

open Tree

def cost : Tree I → Nat
  | leaf s => s.length
  | fork a b => cost a + cost b

def leaves : Tree I → Nat
  | leaf _ => 1
  | fork a b => leaves a + leaves b

def passes (F : (I → Prop) → Prop) : Tree I → Prop
  | leaf s => F (fun i => i ∈ s)
  | fork a b => passes F a ∧ passes F b

inductive Within : Tree I → Tree I → Prop where
  | leaf {s t : List I} (h : ∀ i, i ∈ s → i ∈ t) : Within (.leaf s) (.leaf t)
  | fork {a b c d} : Within a c → Within b d → Within (.fork a b) (.fork c d)

variable (w : I → W) (R B : I → X → Prop)

theorem thin (t : Tree I) (h : passes (repaired R B) t) :
    ∃ u, Within u t ∧ passes (repaired R B) u ∧ cost u ≤ 2 * leaves t := by
  induction t with
  | leaf s =>
    obtain ⟨⟨i,hi,n⟩,k,x,hk,r,b⟩ := h
    refine ⟨leaf [i,k],.leaf ?_,⟨⟨i,by simp,n⟩,k,x,by simp,r,b⟩,by simp [cost, leaves]⟩
    simpa using And.intro hi hk
  | fork l r a b =>
    obtain ⟨u,i,p,c⟩ := a h.1
    obtain ⟨v,j,q,d⟩ := b h.2
    exact ⟨fork u v,.fork i j,⟨p,q⟩,by simp only [cost, leaves]; omega⟩

def gap (t : Tree I) := passes (repaired R B) t ∧ ¬ passes (printed w R B) t

/-- Only one failing leaf needs an extra reader to block the old gate. -/
theorem compress (t : Tree I) (h : gap w R B t) :
    ∃ u, Within u t ∧ gap w R B u ∧ cost u ≤ 2 * leaves t + 1 := by
  classical
  induction t with
  | leaf s =>
    obtain ⟨⟨⟨i,hi,n⟩,hit0⟩,no⟩ := h
    have e : ∃ j ∈ s, w j = w i ∧ reader R j := by
      apply Classical.byContradiction
      intro f
      exact no ⟨⟨i,hi,fun j t a r => f ⟨j,t,a,r⟩⟩,hit0⟩
    obtain ⟨j,hj,e,r⟩ := e
    obtain ⟨k,x,hk,p,b⟩ := hit0
    have z := small w R B i j k x e n r p b
    refine ⟨leaf [i,j,k],.leaf ?_,?_,by simp [cost, leaves]⟩
    · simpa using And.intro hi (And.intro hj hk)
    · simpa [gap,passes] using z
  | fork l r a b =>
    by_cases v : passes (printed w R B) l
    · obtain ⟨u,i,p,c⟩ := thin R B l h.1.1
      obtain ⟨z,j,q,d⟩ := b ⟨h.1.2,fun m => h.2 ⟨v,m⟩⟩
      exact ⟨fork u z,.fork i j,⟨⟨p,q.1⟩,fun m => q.2 m.2⟩,
        by simp only [cost,leaves]; omega⟩
    · obtain ⟨u,i,p,c⟩ := a ⟨h.1.1,v⟩
      obtain ⟨z,j,q,d⟩ := thin R B r h.1.2
      exact ⟨fork u z,.fork i j,⟨⟨p.1,q⟩,fun m => p.2 m.1⟩,
        by simp only [cost,leaves]; omega⟩

abbrev Row := Option Bool
def world : Row → Bool := Option.isSome
def reads (i : Row) (_ : Unit) := i ≠ some false
def writes (i : Row) (_ : Unit) := i = none

theorem lower (t : Tree Row) (h : passes (repaired reads writes) t) :
    2 * leaves t ≤ cost t ∧
      (¬ passes (printed world reads writes) t → 2 * leaves t + 1 ≤ cost t) := by
  induction t with
  | leaf s =>
    have a : some false ∈ s ∧ none ∈ s := by
      obtain ⟨⟨i,f,n⟩,j,_,g,_,e⟩ := h
      have u : i = some false := Classical.byContradiction fun d => n ⟨(),d⟩
      exact ⟨u ▸ f,(show j = none from e) ▸ g⟩
    simp only [leaves,cost]
    constructor
    · match s with
      | [] => simp at a
      | [_] => simp at a; grind
      | _::_::_ => simp
    · intro no
      have b : some true ∈ s := Fibers.tight.2 (fun i => i ∈ s) h no (some true)
      match s with
      | [] => simp at b
      | [_] => simp at a; grind
      | [_,_] => simp at a b; grind
      | _::_::_::_ => simp
  | fork l r a b =>
    obtain ⟨p,q⟩ := a h.1
    obtain ⟨x,y⟩ := b h.2
    simp only [leaves,cost,passes]
    constructor
    · omega
    · intro no
      by_cases f : passes (printed world reads writes) l
      · have := y (fun g => no ⟨f,g⟩)
        omega
      · have := q f
        omega

def balanced : Nat → Tree Row
  | 0 => leaf [some false, some true, none]
  | n+1 => fork (balanced n) (balanced n)

theorem depth (n : Nat) :
    leaves (balanced n) = 2^n ∧ gap world reads writes (balanced n) := by
  induction n with
  | zero =>
    refine ⟨rfl,?_⟩
    have e : (fun i : Row => i ∈ [some false,some true,none]) = (fun _ => True) := by
      funext i
      cases i with
      | none => simp
      | some v => cases v <;> simp
    simp only [gap,balanced,passes,e]
    exact Fibers.tight.1
  | succ n ih =>
    refine ⟨by simp only [balanced,leaves,ih.1,Nat.pow_succ]; omega,?_⟩
    exact ⟨⟨ih.2.1,ih.2.1⟩,fun m => ih.2.2 m.1⟩

theorem sharp_bound (n : Nat) :
    (∃ t, Within t (balanced n) ∧ gap world reads writes t ∧ cost t ≤ 2 * 2^n + 1) ∧
    ∀ t, Within t (balanced n) → gap world reads writes t → 2 * 2^n + 1 ≤ cost t := by
  have d := depth n
  rw [← d.1]
  refine ⟨compress world reads writes _ d.2,?_⟩
  intro t h g
  have same {u v : Tree Row} (f : Within u v) : leaves u = leaves v := by
    induction f with
    | leaf => rfl
    | fork _ _ a b => simp only [leaves,a,b]
  rw [← same h]
  exact (lower t g.1).2 g.2

end Elliott2023.Reach.Nested
