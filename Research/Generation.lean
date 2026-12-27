import Std

namespace Elliott2023.Reach.Generation
variable {V E : Type}
abbrev Row (V E : Type) := V → Option E

/-- A seed indexes a target. A column instruction either skips or
writes the unique table value. Unmentioned coordinates stay undefined. -/
def run (table : E → Row V E) (i : E) [DecidableEq V] :
    List V → Row V E
  | [] => fun _ => none
  | x :: xs => fun y => if y = x then table i x else run table i xs y

variable [DecidableEq V]

theorem column (table : E → Row V E) (i : E) (xs : List V) (x : V) :
    run table i xs x = if x ∈ xs then table i x else none := by
  induction xs with
  | nil => simp [run]
  | cons y ys ih =>
    by_cases h : x = y
    · simp [run,h]
    · simp [run,h,ih]

theorem fresh (table : E → Row V E) (i : E) (xs : List V) (x : V)
    (h : x ∉ xs) : run table i xs x = none := by simp [column,h]

/-- Disjunction with truth collects reset outputs and retains
uncovered inputs. A final total seed test discards the residuals. -/
def le (p q : E × Row V E) :=
  p.1 = q.1 ∧ ∀ x e, p.2 x = some e → q.2 x = some e

def reset (c : E) (s : E × Row V E → Prop) (q : E × Row V E) :=
  ∃ p, s p ∧ q = (c,p.2)

def alt (c : E) (s : E × Row V E → Prop) (q : E × Row V E) :=
  reset c s q ∨ (s q ∧ ¬ ∃ p, reset c s p ∧ le q p)

omit [DecidableEq V] in
theorem covered (c : E) (s : E × Row V E → Prop) (p) (t : s p) :
    ∃ q, alt c s q ∧ le p q := by
  by_cases h : ∃ q, reset c s q ∧ le p q
  · obtain ⟨q,a,b⟩ := h
    exact ⟨q,.inl a,b⟩
  · exact ⟨p,.inr ⟨t,h⟩,rfl,fun _ _ z => z⟩

omit [DecidableEq V] in
theorem filtered (c : E) (s : E × Row V E → Prop) (q) :
    (alt c s q ∧ q.1 = c) ↔ reset c s q := by
  constructor
  · rintro ⟨a|⟨t,_⟩,b⟩
    · exact a
    · exact ⟨q,t,by rw [← b]⟩
  · rintro ⟨p,t,rfl⟩
    exact ⟨.inl ⟨p,t,rfl⟩,rfl⟩

theorem generate (target : Row V E → Prop) (table : E → Row V E)
    (seeds : E → Prop) (xs : List V) (c : E)
    (listed : ∀ q, target q ↔ ∃ i, seeds i ∧ table i = q)
    (support : ∀ i, seeds i → ∀ x, x ∉ xs → table i x = none) (q : E × Row V E) :
    (alt c (fun p => seeds p.1 ∧ p.2 = run table p.1 xs) q ∧ q.1 = c) ↔
    q.1 = c ∧ target q.2 := by
  rw [filtered]
  have r (i) (t : seeds i) : run table i xs = table i := by
    funext x
    rw [column]
    split
    · rfl
    · exact (support i t x (by assumption)).symm
  constructor
  · rintro ⟨⟨i,p⟩,⟨t,e⟩,rfl⟩
    exact ⟨rfl,(listed p).mpr ⟨i,t,(r i t).symm.trans e.symm⟩⟩
  · rintro ⟨e,h⟩
    obtain ⟨i,t,u⟩ := (listed _).mp h
    exact ⟨(i,q.2),⟨t,u.symm.trans (r i t).symm⟩,by rw [← e]⟩

/-- Each fresh branching split records mutually incompatible values.
A history using no destructive writes is a tree of such splits. -/
inductive Builds (V E : Type) : (Row V E → Prop) → Prop where
  | leaf (s : Row V E → Prop) (one : ∀ p, s p → ∀ q, s q → p = q) : Builds V E s
  | split (s : Row V E → Prop) (x : V) (defined : ∀ p, s p → ∃ e, p x = some e)
      (branch : ∀ e, Builds V E (fun p => s p ∧ p x = some e))
      (apart : ∃ p q, s p ∧ s q ∧ p x ≠ q x) : Builds V E s

omit [DecidableEq V] in
theorem incompatible (s : Row V E → Prop) (h : Builds V E s) :
    ∀ p, s p → ∀ q, s q → (∀ x e, p x = some e → q x = some e) → p = q := by
  induction h with
  | leaf _ one => exact fun p t q u _ => one p t q u
  | split _ x defn _ _ ih =>
    intro p t q u l
    obtain ⟨e,z⟩ := defn p t
    exact ih e p ⟨t,z⟩ q ⟨u,l x e z⟩ l

end Elliott2023.Reach.Generation
