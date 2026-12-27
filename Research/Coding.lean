import Research.Fixed

namespace Elliott2023.Reach.Coding
open Fixed Fixed.Row
variable {m : Nat}
abbrev Token (m : Nat) := Row (Fin m)
abbrev Rel (α : Type) := α → α → Prop

/-- Zero is reserved for the unselectable dummy endpoint. -/
def code : Token m → Nat
  | a i => 4*i+1
  | b i => 4*i+2
  | pos v => 4*v.val+3
  | neg v => 4*v.val+4

theorem inj {i j : Token m} (h : code i = code j) : i = j := by
  cases i <;> cases j <;> simp [code] at * <;> try omega
  all_goals exact Fin.ext (by omega)

theorem bound (D : Input (Fin m)) (i : Token m) (h : allowed D i) :
    0 < code i ∧ code i ≤ 4*(D.last+1+m) := by
  cases i <;> simp [allowed,code] at * <;> omega

def image (s : Token m → Prop) (x : Nat) := ∃ i, s i ∧ code i = x
def liftRel (r : Rel (Token m)) (x y : Nat) :=
  ∃ i j, r i j ∧ code i = x ∧ code j = y

/-- This predicate is the right hand side of Miss.filter before enc. -/
def miss {α : Type} (r : Rel α) (s : α → Prop) (i : α) :=
  s i ∧ (∀ k, ¬ r i k) ∧ ∀ j, s j → ¬ r j i

theorem commute (r : Rel (Token m)) (s : Token m → Prop) :
    miss (liftRel r) (image s) = image (miss r s) := by
  funext x
  apply propext
  constructor
  · rintro ⟨⟨i,u,rfl⟩,v,w⟩
    exact ⟨i,⟨u,fun j e => v _ ⟨i,j,e,rfl,rfl⟩,
      fun j t e => w _ ⟨j,t,rfl⟩ ⟨j,i,e,rfl,rfl⟩⟩,rfl⟩
  · rintro ⟨i,⟨u,v,w⟩,rfl⟩
    refine ⟨⟨i,u,rfl⟩,?_,?_⟩
    · rintro _ ⟨j,k,e,f,rfl⟩
      cases inj f
      exact v k e
    · rintro _ ⟨j,t,rfl⟩ ⟨l,k,e,f,g⟩
      cases inj f
      cases inj g
      exact w _ t e

def padNat (T : Token m → Prop) (r : Rel (Token m)) (x y : Nat) :=
  (y = 0 ∧ image (fun i => ¬ T i) x) ∨ liftRel r x y

theorem transfer (T s : Token m → Prop) (r : Rel (Token m))
    (sink : ∀ i, T i → ∀ j, ¬ r i j) :
    (∃ x, miss (padNat T r) (image s) x) ↔ hits s T r := by
  constructor
  · rintro ⟨_,⟨i,u,rfl⟩,v,w⟩
    refine ⟨i,u,Classical.byContradiction (fun z => v 0 (.inl ⟨rfl,i,z,rfl⟩)),?_⟩
    rintro ⟨j,t,e⟩
    exact w _ ⟨j,t,rfl⟩ (.inr ⟨j,i,e,rfl,rfl⟩)
  · rintro ⟨i,u,v,w⟩
    refine ⟨_,⟨i,u,rfl⟩,?_,?_⟩
    · rintro _ (⟨_,j,t,e⟩|⟨j,k,t,e,_⟩)
      · exact t (inj e ▸ v)
      · cases inj e
        exact sink _ v k t
    · rintro _ ⟨j,t,rfl⟩ (⟨e,_⟩|⟨l,k,d,f,g⟩)
      · cases i <;> simp [code] at e <;> omega
      · cases inj f
        cases inj g
        exact w ⟨_,t,d⟩

def conflict (i j : Token m) := ∃ v, i = pos v ∧ j = neg v

theorem clean_image (s : Token m → Prop) :
    miss (liftRel (conflict (m := m))) (image s) = image (clean s) := by
  rw [commute]
  suffices miss conflict s = clean s by rw [this]
  funext i
  apply propext
  constructor
  · rintro ⟨t,h,g⟩
    exact ⟨t,fun ⟨v,e⟩ => h _ ⟨v,e,rfl⟩,fun ⟨j,u,e⟩ => g j u e⟩
  · rintro ⟨t,h,g⟩
    exact ⟨t,fun _ ⟨v,e,_⟩ => h ⟨v,e⟩,fun j u e => g ⟨j,u,e⟩⟩

def test (s : Nat → Prop) (T : Token m → Prop) (r : Rel (Token m)) :=
  ∃ x, miss (padNat T r) s x

variable (D : Input (Fin m))
def flags (s : Nat → Prop) :=
  test s (fun i : Token m => ∃ k, i = a k)
    (fun j i => ∃ k, i = a k ∧ j = b k) ∨
  test s (fun i : Token m => ∃ k, i = b k)
    (fun j i => ∃ k, i = b k ∧ j = a (nxt D k)) ∨
  test s (fun i : Token m => ∃ k, i = a k ∧ D.sign k = true)
    (fun j i => ∃ k v, i = a k ∧ j = pos v ∧ D.occurs k v ∧ D.sign k = true) ∨
  test (miss (liftRel (conflict (m := m))) s)
    (fun i : Token m => ∃ k, i = a k ∧ D.sign k = false)
    (fun j i => ∃ k v, i = a k ∧ j = neg v ∧ D.occurs k v ∧ D.sign k = false)

theorem flags_correct (s : Token m → Prop) : flags D (image s) ↔ bad D s := by
  unfold flags test bad left right positive negative
  rw [clean_image]
  refine or_congr (transfer _ _ _ ?_) (or_congr (transfer _ _ _ ?_)
    (or_congr (transfer _ _ _ ?_) (transfer _ _ _ ?_)))
  · rintro _ ⟨_,rfl⟩ _ ⟨_,_,e⟩; contradiction
  · rintro _ ⟨_,rfl⟩ _ ⟨_,_,e⟩; contradiction
  · rintro _ ⟨_,rfl,_⟩ _ ⟨_,_,_,e,_⟩; contradiction
  · rintro _ ⟨_,rfl,_⟩ _ ⟨_,_,_,e,_⟩; contradiction

theorem membership (s : Token m → Prop) (i : Token m) :
    image s (code i) ↔ s i := by
  exact ⟨fun ⟨_,h,e⟩ => inj e ▸ h,fun h => ⟨_,h,rfl⟩⟩

theorem encoded_sat (old : (Nat → Prop) → Prop) :
    (∃ p, sat D p) ↔ ∃ s : Nat → Prop, (∀ x, s x → image (allowed D) x) ∧
      (s 1 ∧ ((∃ i, s (4*i+2)) ∨ old s)) ∧ ¬ (s 1 ∧ flags D s) := by
  rw [fixed_formula D (fun t => old (image t))]
  have eq (s : Token m → Prop) :
      separates D (fun t => old (image t)) s ↔
      (∀ i, s i → allowed D i) ∧ (image s 1 ∧ ((∃ i, image s (4*i+2)) ∨ old (image s))) ∧
        ¬ (image s 1 ∧ flags D (image s)) := by
    have e : image s 1 ↔ s (a 0) := membership s (a 0)
    have f : (∃ i, image s (4*i+2)) ↔ ∃ i, s (b i) := exists_congr fun i => membership s (b i)
    rw [e,f,flags_correct]
    rfl
  constructor
  · rintro ⟨s,h⟩
    obtain ⟨a1,a2⟩ := (eq s).mp h
    exact ⟨image s,fun _ ⟨i,u,e⟩ => ⟨i,a1 i u,e⟩,a2⟩
  · rintro ⟨s,h,k⟩
    let t := fun i : Token m => s (code i)
    have e : image t = s := by
      funext x
      apply propext
      constructor
      · exact fun ⟨_,u,f⟩ => f ▸ u
      · intro u
        obtain ⟨i,_,f⟩ := h x u
        exact ⟨i,show s (code i) from f.symm ▸ u,f⟩
    refine ⟨t,(eq t).mpr ⟨fun i u => (membership _ i).mp (h _ u),?_⟩⟩
    rw [e]
    exact k

end Elliott2023.Reach.Coding
