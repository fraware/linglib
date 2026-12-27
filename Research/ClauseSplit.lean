import Research.TablesXIV

/-! A mixed clause is split into two monotone clauses with one private
selector. The proof composes directly with the native finite reduction. -/
namespace Elliott2023.Reach.ClauseSplit
open Fixed FiniteSAT
variable {m c : Nat}

structure CNF (m c : Nat) where
  pos : Fin (c+1) → Fin m → Bool
  neg : Fin (c+1) → Fin m → Bool

variable (F : CNF m c)

def positive (p : Fin m → Prop) (i : Fin (c+1)) := ∃ v, F.pos i v = true ∧ p v
def negative (p : Fin m → Prop) (i : Fin (c+1)) := ∃ v, F.neg i v = true ∧ ¬ p v
def sat := ∃ p, ∀ i, positive F p i ∨ negative F p i

def old (v : Fin m) : Fin (m+c+1) := ⟨v.val,by omega⟩
def aux (i : Fin (c+1)) : Fin (m+c+1) := ⟨m+i.val,by omega⟩

def splitInput : Input (Fin (m+c+1)) where
  last := 2*c+1
  sign i := decide (i ≤ c)
  occurs i v :=
    if h : i ≤ c then
      v = aux ⟨i,by omega⟩ ∨ ∃ u, v = old u ∧ F.pos ⟨i,by omega⟩ u = true
    else if t : i ≤ 2*c+1 then
      v = aux ⟨i-(c+1),by omega⟩ ∨ ∃ u, v = old u ∧ F.neg ⟨i-(c+1),by omega⟩ u = true
    else False

theorem clauses (p : Fin (m+c+1) → Prop) :
    Fixed.sat (splitInput F) p ↔ ∀ i : Fin (c+1),
      (p (aux i) ∨ positive F (p ∘ old) i) ∧ (¬ p (aux i) ∨ negative F (p ∘ old) i) := by
  constructor
  · intro h i
    have a := h i.val (by change _ ≤ 2*c+1; omega)
    have b := h (i.val+(c+1)) (by change _ ≤ 2*c+1; omega)
    simp [splitInput,show i.val ≤ c by omega] at a
    simp [splitInput,show ¬ i.val+(c+1) ≤ c by omega,show i.val+(c+1) ≤ 2*c+1 by omega] at b
    exact ⟨a,b⟩
  · intro h j hj
    change j ≤ 2*c+1 at hj
    by_cases q : j ≤ c
    · simp [splitInput,q]
      exact (h ⟨j,by omega⟩).1
    · simp [splitInput,q,hj]
      exact (h ⟨j-(c+1),by omega⟩).2

theorem monotone : sat F ↔ ∃ p, Fixed.sat (splitInput F) p := by
  constructor
  · rintro ⟨p,h⟩
    let q (j : Fin (m+c+1)) : Prop :=
      if b : j.val < m then p ⟨j.val,b⟩ else ¬ positive F p ⟨j.val-m,by omega⟩
    refine ⟨q,(clauses F q).mpr ?_⟩
    intro i
    have eq : q ∘ old = p := by funext u; simp [q,old]
    have sel : q (aux i) ↔ ¬ positive F p i := by simp [q,aux]
    rw [eq,sel]
    by_cases b : positive F p i
    · exact ⟨.inr b,.inl (fun u => u b)⟩
    · exact ⟨.inl b,.inr ((h i).resolve_left b)⟩
  · rintro ⟨q,h⟩
    refine ⟨q ∘ old,?_⟩
    intro i
    obtain ⟨a,b⟩ := (clauses F q).mp h i
    by_cases t : q (aux i)
    · exact .inr (b.resolve_left (fun u => u t))
    · exact .inl (a.resolve_left t)

theorem native :
    sat F ↔ ∃ t ⊆ inputs (splitInput F), ((sentence (splitInput F)).old.positive t).Nonempty ∧
      (sentence (splitInput F)).new.run.positive t = ∅ :=
  (monotone F).trans (subteam (splitInput F))

theorem entries : 10*(cap (splitInput F)+1)^2 + (cap (splitInput F)+1) ≤
    255*(m+3*(c+1))^2 := by
  have t := TablesXIV.cells (splitInput F)
  rw [show (splitInput F).last + 1 + (m+c+1) = m+3*(c+1) by unfold splitInput; dsimp; omega] at t
  exact t

end Elliott2023.Reach.ClauseSplit
