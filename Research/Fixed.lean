import Std

/-! Relational normal form for the fixed positive/negative comparison.
The four binary tests use Miss.filter after eliminating dummy outputs. -/
namespace Elliott2023.Reach.Fixed
variable {V : Type}
inductive Row (V : Type) where
  | a (i : Nat)
  | b (i : Nat)
  | pos (v : V)
  | neg (v : V)
open Row

structure Input (V : Type) where
  last : Nat
  sign : Nat → Bool
  occurs : Nat → V → Prop

variable (D : Input V)
def allowed : Row V → Prop
  | a i | b i => i ≤ D.last
  | _ => True

def nxt (i : Nat) := if i < D.last then i+1 else 0
def sat (p : V → Prop) := ∀ i ≤ D.last, ∃ v, D.occurs i v ∧
  (if D.sign i then p v else ¬ p v)

def hits (s : Row V → Prop) (target : Row V → Prop) (r : Row V → Row V → Prop) :=
  ∃ i, s i ∧ target i ∧ ¬ ∃ j, s j ∧ r j i

def left (s : Row V → Prop) := hits s (fun i => ∃ k, i = a k)
  (fun j i => ∃ k, i = a k ∧ j = b k)
def right (s : Row V → Prop) := hits s (fun i => ∃ k, i = b k)
  (fun j i => ∃ k, i = b k ∧ j = a (nxt D k))
def positive (s : Row V → Prop) := hits s (fun i => ∃ k, i = a k ∧ D.sign k = true)
  (fun j i => ∃ k v, i = a k ∧ j = pos v ∧ D.occurs k v ∧ D.sign k = true)
def clean (s : Row V → Prop) (i : Row V) :=
  s i ∧ (¬ ∃ v, i = pos v) ∧ ¬ ∃ j, s j ∧ ∃ v, j = pos v ∧ i = neg v
def negative (s : Row V → Prop) := hits (clean s) (fun i => ∃ k, i = a k ∧ D.sign k = false)
  (fun j i => ∃ k v, i = a k ∧ j = neg v ∧ D.occurs k v ∧ D.sign k = false)

def bad (s : Row V → Prop) := left s ∨ right D s ∨ positive D s ∨ negative D s
def accepted (s : Row V → Prop) :=
  (∀ i, s i → allowed D i) ∧ s (a 0) ∧ ¬ bad D s

theorem clean_a (s : Row V → Prop) (i) : clean s (a i) ↔ s (a i) := by simp [clean]
theorem clean_n (s : Row V → Prop) (v) : clean s (neg v) ↔ s (neg v) ∧ ¬ s (pos v) := by
  simp [clean]

theorem clock (s : Row V → Prop) (h : accepted D s) :
    ∀ i ≤ D.last, s (a i) ∧ s (b i) := by
  classical
  have ab (i) (t : s (a i)) : s (b i) := by
    apply Classical.byContradiction
    intro v
    apply h.2.2
    refine .inl ⟨_,t,⟨i,rfl⟩,?_⟩
    rintro ⟨_,j,k,e,r⟩
    cases e
    exact v (r ▸ j)
  intro i
  induction i with
  | zero => exact fun _ => ⟨h.2.1,ab 0 h.2.1⟩
  | succ i ih =>
    intro u
    have t : s (a (i+1)) := by
      apply Classical.byContradiction
      intro v
      apply h.2.2
      refine .inr (.inl ⟨_,(ih (by omega)).2,⟨i,rfl⟩,?_⟩)
      rintro ⟨_,j,k,e,r⟩
      cases e
      rw [nxt,ite_eq_left (by omega)] at r
      exact v (r ▸ j)
    exact ⟨t,ab _ t⟩

theorem sound (s : Row V → Prop) (h : accepted D s) : sat D (fun v => s (pos v)) := by
  classical
  intro i u
  have t := (clock D s h i u).1
  apply Classical.byContradiction
  intro z
  apply h.2.2
  right
  right
  cases e : D.sign i with
  | true =>
    refine .inl ⟨_,t,⟨i,rfl,e⟩,?_⟩
    rintro ⟨_,j,k,v,r,l,c,_⟩
    cases r
    exact z ⟨v,c,by rw [ite_eq_left e]; rw [l] at j; exact j⟩
  | false =>
    refine .inr ⟨_,(clean_a _ _).mpr t,⟨i,rfl,e⟩,?_⟩
    rintro ⟨_,j,k,v,r,l,c,_⟩
    cases r
    subst_vars
    exact z ⟨v,c,by simp [e,(clean_n _ _).mp j]⟩

def select (p : V → Prop) : Row V → Prop
  | a i | b i => i ≤ D.last
  | pos v => p v
  | neg v => ¬ p v

theorem complete (p : V → Prop) (h : sat D p) : accepted D (select D p) := by
  refine ⟨?_,Nat.zero_le _,?_⟩
  · intro j
    cases j <;> simp [allowed,select]
  · rintro (⟨_,t,⟨i,rfl⟩,z⟩|⟨_,t,⟨i,rfl⟩,z⟩|⟨_,t,⟨i,rfl,e⟩,z⟩|⟨_,t,⟨i,rfl,e⟩,z⟩)
    · exact z ⟨b i,t,i,rfl,rfl⟩
    · exact z ⟨a (nxt D i),by simp only [select,nxt]; split <;> omega,i,rfl,rfl⟩
    · obtain ⟨v,c,l⟩ := h i t
      exact z ⟨pos v,by simpa [select,e] using l,i,v,rfl,rfl,c,e⟩
    · obtain ⟨v,c,l⟩ := h i t.1
      have u : ¬ p v := by simpa [e] using l
      exact z ⟨neg v,(clean_n _ _).mpr ⟨u,u⟩,i,v,rfl,rfl,c,e⟩

theorem reduction : (∃ p, sat D p) ↔ ∃ s, accepted D s :=
  ⟨fun ⟨p,h⟩ => ⟨_,complete D p h⟩,fun ⟨s,h⟩ => ⟨_,sound D s h⟩⟩

/-- For any producer table, dummy edges to an unselectable value
eliminate the non-targets. Here None denotes that value. -/
def pad (T : Row V → Prop) (R : Row V → Row V → Prop)
    (j : Row V) (x : Option (Row V)) :=
  (x = none ∧ ¬ T j) ∨ ∃ i, x = some i ∧ R j i

theorem padded (T s : Row V → Prop) (R : Row V → Row V → Prop)
    (sink : ∀ i, T i → ∀ j, ¬ R i j) :
    (∃ i, s i ∧ (∀ x, ¬ pad T R i x) ∧ ∀ j, s j → ¬ pad T R j (some i)) ↔
      hits s T R := by
  constructor
  · rintro ⟨i,u,v,w⟩
    refine ⟨i,u,Classical.byContradiction (fun z => v none (.inl ⟨rfl,z⟩)),?_⟩
    rintro ⟨j,t,r⟩
    exact w j t (.inr ⟨i,rfl,r⟩)
  · rintro ⟨i,u,v,w⟩
    refine ⟨i,u,?_,?_⟩
    · rintro _ (⟨_,z⟩|⟨j,_,r⟩)
      · exact z v
      · exact sink i v j r
    · rintro j t (⟨e,_⟩|⟨k,e,r⟩)
      · contradiction
      · cases e
        exact w ⟨j,t,r⟩

/-- State-test normal form. No assumption about the old value of
Bad is necessary, since a complete clock triggers the original gate. -/
def separates (oldBad : (Row V → Prop) → Prop) (s : Row V → Prop) :=
  (∀ i, s i → allowed D i) ∧ (s (a 0) ∧ ((∃ i, s (b i)) ∨ oldBad s)) ∧
    ¬ (s (a 0) ∧ bad D s)

theorem fixed_formula (oldBad : (Row V → Prop) → Prop) :
    (∃ p, sat D p) ↔ ∃ s, separates D oldBad s := by
  rw [reduction]
  constructor
  · rintro ⟨s,h⟩
    exact ⟨s,h.1,⟨h.2.1,.inl ⟨0,(clock D s h 0 (Nat.zero_le _)).2⟩⟩,
      fun z => h.2.2 z.2⟩
  · rintro ⟨s,u,⟨v,_⟩,w⟩
    exact ⟨s,u,v,fun z => w ⟨v,z⟩⟩

end Elliott2023.Reach.Fixed
