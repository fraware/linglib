import Std

namespace Elliott2023.Reach.Profile
variable {I K : Type}

/-- An induced subteam is presented by a sublist of the original
duplicate-free row list. Codes are recomputed after each deletion. -/
def core (code : List I → K) (s : List I) :=
  ∀ t : List I, t.Sublist s → code t = code s → s.length ≤ t.length

theorem shrink (code : List I → K) (s : List I) :
    ∃ t : List I, t.Sublist s ∧ code t = code s ∧ core code t := by
  by_cases h : core code s
  · exact ⟨s,List.Sublist.refl _,rfl,h⟩
  · have e : ∃ t : List I, t.Sublist s ∧ code t = code s ∧ t.length < s.length := by
      apply Classical.byContradiction
      intro z
      exact h (fun t a b => Nat.le_of_not_gt (fun k => z ⟨t,a,b,k⟩))
    obtain ⟨t,a,b,k⟩ := e
    obtain ⟨u,c,d,r⟩ := shrink code t
    exact ⟨u,c.trans a,d.trans b,r⟩
termination_by s.length

def uniform (C : List I → Prop) (code : List I → K) :=
  ∀ P : K → Prop, ∃ n : Nat, ∀ s, C s → P (code s) →
    ∃ t : List I, t.Sublist s ∧ P (code t) ∧ t.length ≤ n

theorem boundary (C : List I → Prop)
    (hered : ∀ s, C s → ∀ t : List I, t.Sublist s → C t)
    (code : List I → K) (keys : List K) (all : ∀ s, C s → code s ∈ keys) :
    uniform C code ↔ ∃ n, ∀ s, C s → core code s → s.length ≤ n := by
  constructor
  · intro h
    have aux (l : List K) : ∃ n, ∀ s, C s → core code s → code s ∈ l → s.length ≤ n := by
      induction l with
      | nil => exact ⟨0,fun _ _ _ a => (List.not_mem_nil a).elim⟩
      | cons k l ih =>
        obtain ⟨m,u⟩ := ih
        obtain ⟨n,v⟩ := h (fun a => a = k)
        refine ⟨m+n,?_⟩
        intro s a b c
        rcases List.mem_cons.mp c with r|r
        · obtain ⟨t,p,q,w⟩ := v s a r
          exact Nat.le_trans (b t p (q.trans r.symm)) (by omega)
        · exact Nat.le_trans (u s a b r) (by omega)
    obtain ⟨n,u⟩ := aux keys
    exact ⟨n,fun s a b => u s a b (all s a)⟩
  · rintro ⟨n,u⟩ P
    refine ⟨n,?_⟩
    intro s a b
    obtain ⟨t,c,d,e⟩ := shrink code s
    exact ⟨t,c,d.symm ▸ b,u t (hered s a t c) e⟩

/-- A profile for a restricted family of tests contains both the
current code and every code attained by a strict deletion. -/
def minimal (code : List I → K) (P : K → Prop) (s : List I) :=
  P (code s) ∧ ∀ t : List I, t.Sublist s → t.length < s.length → ¬ P (code t)

theorem obstruction (C : List I → Prop)
    (hered : ∀ s, C s → ∀ t : List I, t.Sublist s → C t)
    (code : List I → K) (P : K → Prop) (n : Nat) :
    (∀ s, C s → P (code s) → ∃ t : List I, t.Sublist s ∧ P (code t) ∧ t.length ≤ n) ↔
    (∀ s, C s → minimal code P s → s.length ≤ n) := by
  constructor
  · intro h s a b
    obtain ⟨t,c,d,e⟩ := h s a b.1
    exact Nat.le_of_not_gt fun k => b.2 t c (by omega) d
  · intro h s a b
    obtain ⟨t,c,d,e⟩ := shrink (fun l => P (code l)) s
    have v : P (code t) := Eq.mpr d b
    exact ⟨t,c,v,h t (hered s a t c) ⟨v,fun r l m z =>
      Nat.not_le_of_lt m (e r l (propext (iff_of_true z v)))⟩⟩

end Elliott2023.Reach.Profile
