import Research.Joint

open DynamicSemantics BilateralUpdate
namespace Elliott2023.Reach.Cycle
open Joint

/- One world and two total registers. Descending to another total row
is equality. The domain for random reassignment here is Nat. -/
abbrev Team := Nat → Nat → Prop
def nextRow (n i : Nat) := if i+1 < n then i+1 else 0
def ring (n : Nat) : Team := fun x y => y < n ∧ (x = y ∨ x = nextRow n y)
def diagonal (s : Team) : Team := fun x y => s x y ∧ x = y
def off (s : Team) : Team := fun x y => s x y ∧ x ≠ y
def resetY (s : Team) : Team := fun x _ => ∃ j, s x j
def resetX (s : Team) : Team := fun _ y => ∃ i, s i y
def covers (s t : Team) := ∀ x y, s x y → t x y
def live (s : Team) := ∃ x y, s x y

/-- Positive tests for the two boxes and the final diamond. In the
last conjunct the false left cell is followed by random reassignment. -/
def passes (s : Team) :=
  covers s (resetY (diagonal s)) ∧ covers s (resetX (off s)) ∧ live (resetY (off s))

theorem closure (s : Team) : passes s ↔
    (∀ x y, s x y → s x x) ∧ (∀ x y, s x y → ∃ z, s z y ∧ z ≠ y) ∧ live (off s) := by
  constructor
  · rintro ⟨a,b,x,y,j,h⟩
    refine ⟨fun i k t => ?_,b,x,j,h⟩
    obtain ⟨l,u,rfl⟩ := a i k t
    exact u
  · rintro ⟨a,b,x,y,h⟩
    exact ⟨fun i k t => ⟨i,a i k t,rfl⟩,b,x,y,y,h⟩

theorem step (n i : Nat) (hn : 2 ≤ n) (hi : i < n) :
    nextRow n i < n ∧ nextRow n i ≠ i := by
  unfold nextRow
  split <;> omega

theorem minimal (n : Nat) (hn : 2 ≤ n) (s : Team) (sub : covers s (ring n)) :
    passes s ↔ s = ring n := by
  rw [closure]
  constructor
  · rintro ⟨a,b,x,y,t,_⟩
    have move (i : Nat) (u : s i i) : s (nextRow n i) i := by
      obtain ⟨z,h,k⟩ := b i i u
      rw [← (sub z i h).2.resolve_left k]
      exact h
    have climb (i d : Nat) (u : s i i) (h : i+d < n) : s (i+d) (i+d) := by
      induction d with
      | zero => exact u
      | succ d ih =>
        have v := move _ (ih (by omega))
        rw [nextRow,ite_eq_left (by omega)] at v
        exact a _ _ v
    have hx := (sub x x (a x y t)).1
    have last := climb x (n-1-x) (a x y t) (by omega)
    rw [show x+(n-1-x) = n-1 by omega] at last
    have w := move _ last
    rw [nextRow,ite_eq_right (by omega)] at w
    have allD (i) (h : i < n) : s i i := by
      simpa using climb 0 i (a _ _ w) (by omega)
    funext i j
    apply propext
    refine ⟨sub i j,?_⟩
    rintro ⟨h,rfl|rfl⟩
    · exact allD _ h
    · exact move _ (allD _ h)
  · rintro rfl
    refine ⟨?_,fun _ j t => ⟨nextRow n j,⟨t.1,.inr rfl⟩,(step n j hn t.1).2⟩,
      nextRow n 0,0,⟨by omega,.inr rfl⟩,(step n 0 hn (by omega)).2⟩
    rintro i j ⟨h,rfl|rfl⟩
    · exact ⟨h,.inl rfl⟩
    · exact ⟨(step n j hn h).1,.inl rfl⟩

/-- Two distinct rows per second coordinate, exhausted by the definition of ring. -/
theorem count (n : Nat) (hn : 2 ≤ n) :
    ∃ e : Fin n × Bool → Nat × Nat, Function.Injective e ∧
      ∀ p, ring n p.1 p.2 ↔ ∃ z, e z = p := by
  refine ⟨fun z => (if z.2 then nextRow n z.1.val else z.1.val,z.1.val),?_,?_⟩
  · rintro ⟨i,b⟩ ⟨j,c⟩ h
    have eq : i = j := Fin.ext (congrArg Prod.snd h)
    subst j
    have t := (step n i hn i.isLt).2
    cases b <;> cases c <;> simp_all [Ne.symm t]
  · rintro ⟨x,y⟩
    constructor
    · change ring n x y → _
      rintro ⟨h,rfl|rfl⟩
      · exact ⟨(⟨_,h⟩,false),rfl⟩
      · exact ⟨(⟨_,h⟩,true),rfl⟩
    · rintro ⟨⟨i,b⟩,h⟩
      cases b <;> simp at h <;> obtain ⟨rfl,rfl⟩ := h
      · exact ⟨i.isLt,.inl rfl⟩
      · exact ⟨i.isLt,.inr rfl⟩

noncomputable def box {W V E : Type} (q : Model W V E) := deny (might (deny q))

theorem impossible {W V E : Type} (q u : Model W V E) (s) :
    (thenDo (thenDo (box q) (box u)) (might (deny q))).run.positive s = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro p h
  simp only [thenDo,prune,positive_conj] at h
  rw [possibility] at h
  have identityBox (m : Model W V E) (v) (t : p ∈ (box m).run.positive v) :
      p ∈ v ∧ (box m).run.positive v = v ∧ (deny m).run.positive v = ∅ := by
    change p ∈ (might (deny m)).run.negative v at t
    rw [denial] at t
    refine ⟨t.1.1,?_,t.2⟩
    change (might (deny m)).run.negative v = v
    rw [denial]
    exact Set.ext fun i => ⟨fun a => a.1.1,fun a => ⟨⟨a,t.1.2⟩,t.2⟩⟩
  obtain ⟨v,e,_⟩ := identityBox u _ h.1
  obtain ⟨_,d,k⟩ := identityBox q _ v
  have z := h.2
  rw [e,d,k] at z
  exact z.ne_empty rfl

end Elliott2023.Reach.Cycle
