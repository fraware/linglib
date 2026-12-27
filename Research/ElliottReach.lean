module

public import Studies.Elliott2023

/-!
# Projection after a sequence of bilateral updates

Fork research supplement. All updates below use the operators of the study.
Freshness is a hypothesis on a quantifier at its actual input, not a claim about (18).
-/

@[expose] public section

open DynamicSemantics BilateralUpdate
namespace Elliott2023.Reach

variable {W V E : Type*}
variable {s : Set (Possibility W V (Part E))} {p q : Possibility W V (Part E)}
  {φ ψ : BilateralUpdate W V E} {a b : Trivalent}

/-- Distinct possibilities cannot have a common extension. -/
def Separated (s : Set (Possibility W V (Part E))) : Prop :=
  ∀ ⦃p⦄, p ∈ s → ∀ ⦃q⦄, q ∈ s → Compat p q → p = q

theorem Separated.antichain (h : Separated s) : IsAntichain (· ≤ ·) s :=
  fun _ hp _ hq hne hpq ↦ hne (h hp hq (.of_le hpq le_rfl))

theorem separated_uniform {X : Set V} (h : State.UniformAt X s) : Separated s := by
  intro p hp q hq hc
  obtain ⟨hw, hv⟩ := Possibility.compat_iff.mp hc
  have he := (h p hp).trans (h q hq).symm
  refine Possibility.eq_of_le_of_domain_eq (Possibility.le_def.mpr ⟨hw, ?_⟩) he
  intro v e ha
  have hd : v ∈ q.domain := he.subset ha.fst
  obtain ⟨d, hd⟩ := Part.dom_iff_mem.mp (Possibility.mem_domain.mp hd)
  exact (hv v e ha d hd).symm ▸ hd

private theorem back {r t : Possibility W V (Part E)} (hp : r ≤ p) (hq : t ≤ q) (hc : Compat p q) :
    Compat r t := by
  obtain ⟨u, hu⟩ := hc
  obtain ⟨h, k⟩ := mem_upperBounds_pair.mp hu
  exact .of_le (hp.trans h) (hq.trans k)

/-- Each output extends an input. Compatible outputs must coincide, including their labels. -/
structure Safe (s : Set (Possibility W V (Part E))) (φ : BilateralUpdate W V E) : Prop where
  origin : ∀ {a p}, p ∈ φ.update a s → ∃ r ∈ s, r ≤ p
  unique : ∀ {a b p q}, p ∈ φ.update a s → q ∈ φ.update b s → Compat p q → p = q ∧ a = b

theorem Safe.row (h : Safe s φ) (a : Trivalent) : Separated (φ.update a s) :=
  fun _ hp _ hq hc ↦ (h.unique hp hq hc).1

private theorem ancestor (hs : Separated s) (hp : p ∈ s)
    (hq : ∃ r ∈ s, r ≤ q) (hc : Compat p q) : p ≤ q := by
  obtain ⟨r, hr, hrq⟩ := hq
  exact (hs hp hr (back le_rfl hrq hc)) ▸ hrq

private theorem safe_of_two (hs : Separated s)
    (pos : ∀ {p}, p ∈ φ.positive s → ∃ r ∈ s, r ≤ p)
    (neg : ∀ {p}, p ∈ φ.negative s → ∃ r ∈ s, r ≤ p)
    (sp : Separated (φ.positive s)) (sn : Separated (φ.negative s))
    (cross : ∀ {p q}, p ∈ φ.positive s → q ∈ φ.negative s → ¬ Compat p q) :
    Safe s φ := by
  constructor
  · intro a p hp
    cases a
    · exact neg hp
    · exact ⟨p, hp.1, le_rfl⟩
    · exact pos hp
  · intro a b p q hp hq hc
    cases a <;> cases b <;> simp only [update_false, update_true, update_undefined] at hp hq
    · exact ⟨sn hp hq hc, rfl⟩
    · exact (hq.2.2 ⟨p, hp, ancestor hs hq.1 (neg hp) hc.symm⟩).elim
    · exact (cross hq hp hc.symm).elim
    · exact (hp.2.2 ⟨q, hq, ancestor hs hp.1 (neg hq) hc⟩).elim
    · exact ⟨hs hp.1 hq.1 hc, rfl⟩
    · exact (hp.2.1 ⟨q, hq, ancestor hs hp.1 (pos hq) hc⟩).elim
    · exact (cross hp hq hc).elim
    · exact (hq.2.1 ⟨p, hp, ancestor hs hq.1 (pos hp) hc.symm⟩).elim
    · exact ⟨sp hp hq hc, rfl⟩

theorem safe_atom (hs : Separated s) (v : Possibility W V (Part E) → Trivalent) : Safe s (ofTrivalent v) := by
  apply safe_of_two (φ := ofTrivalent v) hs (fun {p} h ↦ ⟨p, h.1, le_rfl⟩) (fun {p} h ↦ ⟨p, h.1, le_rfl⟩)
    (fun _ hp _ hq hc ↦ hs hp.1 hq.1 hc) (fun _ hp _ hq hc ↦ hs hp.1 hq.1 hc)
  intro p q hp hq hc
  obtain rfl := hs hp.1 hq.1 hc
  exact Trivalent.noConfusion (hp.2.symm.trans hq.2)

theorem Safe.negate (h : Safe s φ) : Safe s (~φ) := by
  constructor
  · intro a p hp
    rw [update_neg] at hp
    exact h.origin hp
  · intro a b p q hp hq hc
    rw [update_neg] at hp hq
    obtain ⟨he, ha⟩ := h.unique hp hq hc
    exact ⟨he, InvolutiveCompl.compl_inj_iff.mp ha⟩

/-- In a lifted truth table, compatible descendants must come from the same row and column. -/
theorem Safe.binary (h : Safe s φ) (k : ∀ a, Safe (φ.update a s) ψ)
    (hs : Separated s) (f : Trivalent → Trivalent → Trivalent) : Safe s (lift f φ ψ) := by
  have orig {p : Possibility W V (Part E)} {a b : Trivalent}
      (hp : p ∈ ψ.update b (φ.update a s)) : ∃ r ∈ s, r ≤ p := by
    obtain ⟨r, hr, hrp⟩ := (k a).origin hp
    obtain ⟨t, ht, htr⟩ := h.origin hr
    exact ⟨t, ht, htr.trans hrp⟩
  have uniq {a b c d : Trivalent} {p q : Possibility W V (Part E)}
      (hp : p ∈ ψ.update b (φ.update a s)) (hq : q ∈ ψ.update d (φ.update c s))
      (hc : Compat p q) : p = q ∧ f a b = f c d := by
    obtain ⟨r, hr, hrp⟩ := (k a).origin hp
    obtain ⟨t, ht, htq⟩ := (k c).origin hq
    obtain ⟨-, rfl⟩ := h.unique hr ht (back hrp htq hc)
    obtain ⟨he, rfl⟩ := (k a).unique hp hq hc
    exact ⟨he, rfl⟩
  apply safe_of_two (φ := lift f φ ψ) hs
  · intro p hp
    obtain ⟨_, _, -, h'⟩ := mem_positive_lift.mp hp
    exact orig h'
  · intro p hp
    obtain ⟨_, _, -, h'⟩ := mem_negative_lift.mp hp
    exact orig h'
  · intro p hp q hq hc
    obtain ⟨_, _, -, u⟩ := mem_positive_lift.mp hp
    obtain ⟨_, _, -, v⟩ := mem_positive_lift.mp hq
    exact (uniq u v hc).1
  · intro p hp q hq hc
    obtain ⟨_, _, -, u⟩ := mem_negative_lift.mp hp
    obtain ⟨_, _, -, v⟩ := mem_negative_lift.mp hq
    exact (uniq u v hc).1
  · intro p q hp hq hc
    obtain ⟨_, _, ha, u⟩ := mem_positive_lift.mp hp
    obtain ⟨_, _, hb, v⟩ := mem_negative_lift.mp hq
    exact Trivalent.noConfusion (ha.symm.trans ((uniq u v hc).2.trans hb))

variable [DecidableEq V] {x : V}

theorem Separated.assign (hs : Separated s) (hx : State.Novel s x) :
    Separated (State.randomAssign s x) := by
  rintro _ ⟨p, hp, a, rfl⟩ _ ⟨q, hq, b, rfl⟩ hc
  obtain rfl := hs hp hq (back (Possibility.le_update_of_notMem (hx p hp) _)
    (Possibility.le_update_of_notMem (hx q hq) _) hc)
  have he := (Possibility.compat_iff.mp hc).2 x a (by simp) b (by simp)
  rw [he]

theorem Safe.quantify (hs : Separated s) (hx : State.Novel s x)
    (h : Safe (State.randomAssign s x) φ) : Safe s (exists_ x φ) := by
  have pos {p : Possibility W V (Part E)} (hp : p ∈ (exists_ x φ).positive s) :
      ∃ r ∈ s, r ≤ p := by
    obtain ⟨_, ⟨r, hr, e, rfl⟩, hle⟩ := h.origin (a := .true) hp
    exact ⟨r, hr, (Possibility.le_update_of_notMem (hx r hr) _).trans hle⟩
  apply safe_of_two (φ := exists_ x φ) hs pos (fun {p} hp ↦ ⟨p, hp.1, le_rfl⟩)
    (h.row .true) (fun _ hp _ hq hc ↦ hs hp.1 hq.1 hc)
  intro p q hp hq hc
  exact hq.2.1 ⟨p, hp, ancestor hs hq.1 (pos hp) hc.symm⟩

/-- Freshness is tested on each row actually passed to an operand. All binary truth tables
are allowed. This includes both Kleene connectives and the dual definition of forall. -/
inductive Fresh : Set (Possibility W V (Part E)) → BilateralUpdate W V E → Prop
  | test (s : _) (v : _) : Fresh s (ofTrivalent v)
  | neg {s : _} {φ : _} : Fresh s φ → Fresh s (~φ)
  | binary {s : _} {φ ψ : _} (f : _) : Fresh s φ → (∀ a, Fresh (φ.update a s) ψ) → Fresh s (lift f φ ψ)
  | ex {s : _} {x : V} {φ : _} : State.Novel s x → Fresh (State.randomAssign s x) φ →
      Fresh s (exists_ x φ)

theorem Fresh.safe (h : Fresh s φ) (hs : Separated s) : Safe s φ := by
  induction h with
  | test _ v => exact safe_atom hs v
  | neg _ ih => exact (ih hs).negate
  | binary f _ _ ih jh => exact (ih hs).binary (fun a ↦ jh a ((ih hs).row a)) hs f
  | ex hx _ ih => exact Safe.quantify hs hx (ih (hs.assign hx))

/-- Any finite succession of assertions, denials or unknown updates from a uniform state. -/
inductive Reached : Set (Possibility W V (Part E)) → Prop
  | start {s : _} {X : Set V} : State.UniformAt X s → Reached s
  | step {s : _} {φ : _} (a : Trivalent) : Reached s → Fresh s φ → Reached (φ.update a s)

theorem Reached.separated (h : Reached s) : Separated s := by
  induction h with
  | start hs => exact separated_uniform hs
  | step a _ hf ih => exact (hf.safe ih).row a

theorem Reached.projection [Nonempty E] (h : Reached s) (hx : State.Novel s x)
    {y : V} (hne : y ≠ x) (R : E → E → W → Prop) :
    (exists_ x (pred2 R x y)).negative s =
      {p ∈ s | ∃ a ∈ p.assignment y, ∀ e, ¬ R e a p.world} :=
  (forall_negative_exists_pred2_iff hx hne).2
    (forall_gap_eq_empty_iff.2 h.separated.antichain y) R

namespace Rebinding

abbrev Point := Possibility Unit ℕ (Part Bool)
abbrev Formula := BilateralUpdate Unit ℕ Bool

def root : Point := Possibility.bot ()
def base (i : Bool) := root.update 0 (.some i)
def input : Set Point := {base false, base true}

noncomputable def reset : Formula := exists_ 0 (pred1 (fun _ _ ↦ True) 0)
noncomputable def test : Formula := pred1 (fun i _ ↦ i = false) 0
noncomputable def branch : Formula :=
  exists_ 1 (pred2 (fun j i _ ↦ i = true ∧ j = i) 1 0)
noncomputable def splitState : Set Point := (test ⊕ branch).positive input
noncomputable def output : Set Point := reset.positive splitState

theorem input_uniform : State.UniformAt {0} input := by
  rintro p (rfl | rfl) <;> simp [base, root, Possibility.domain_update_some]

theorem reset_eq (t : Set Point) : reset.positive t = State.randomAssign t 0 := by
  change (pred1 (fun _ _ ↦ True) 0).positive (State.randomAssign t 0) = _
  ext p
  constructor
  · intro h
    exact (mem_positive_pred1.mp h).1
  · rintro ⟨q, hq, i, rfl⟩
    exact mem_positive_pred1.mpr ⟨⟨q, hq, i, rfl⟩, i, by simp, trivial⟩

theorem from_empty : reset.positive {root} = input := by
  rw [reset_eq]
  ext p
  constructor
  · rintro ⟨q, rfl, i, rfl⟩
    cases i <;> simp [input, base]
  · rintro (rfl | rfl)
    · exact ⟨root, rfl, false, rfl⟩
    · exact ⟨root, rfl, true, rfl⟩

private theorem left : base false ∈ splitState := by
  apply mem_positive_lift.mpr
  refine ⟨.true, .false, rfl, ?_⟩
  have hs : State.UniformAt {0} (test.positive input) :=
    fun p hp ↦ input_uniform p (mem_positive_pred1.mp hp).1
  change base false ∈ branch.negative (test.positive input)
  unfold branch
  rw [negative_exists_pred2 _ hs (by decide) (by decide)]
  exact ⟨mem_positive_pred1.mpr ⟨Set.mem_insert _ _, false, by simp [base], rfl⟩,
    false, by simp [base], fun _ h ↦ Bool.false_ne_true h.1⟩

private theorem right : (base true).update 1 (.some true) ∈ splitState := by
  apply mem_positive_lift.mpr
  refine ⟨.false, .true, rfl, ?_⟩
  have ht : base true ∈ test.negative input :=
    mem_negative_pred1.mpr ⟨Set.mem_insert_of_mem _ rfl, true, by simp [base], by decide⟩
  change _ ∈ (pred2 (fun j i _ ↦ i = true ∧ j = i) 1 0).positive
    (State.randomAssign (test.negative input) 1)
  exact mem_positive_pred2.mpr ⟨⟨_, ht, true, rfl⟩, true, by simp, true,
    by simp [base, Possibility.update], rfl, rfl⟩

/-- Each step of the witness meets the study's assertion requirement. -/
theorem reset_assertable (t : Set Point) : reset.Assertable t := by
  refine Set.eq_empty_of_forall_notMem fun p ⟨hp, hn, _⟩ ↦ hn ?_
  rw [reset_eq]
  by_cases h : 0 ∈ p.domain
  · obtain ⟨a, ha⟩ := Part.dom_iff_mem.mp (Possibility.mem_domain.mp h)
    refine ⟨_, ⟨p, hp, a, rfl⟩, Possibility.le_update_iff.mpr ?_⟩
    exact (Part.eq_some_iff.mpr ha).le
  · exact ⟨_, ⟨p, hp, false, rfl⟩, Possibility.le_update_of_notMem h _⟩

theorem split_assertable : (test ⊕ branch).Assertable input := by
  refine Set.eq_empty_of_forall_notMem fun p ⟨hp, hn, _⟩ ↦ hn ?_
  rcases hp with rfl | rfl
  · exact subset_lowerClosure left
  · exact ⟨_, right, Possibility.le_update_of_notMem
      (by simp [base, root, Possibility.domain_update_some]) _⟩

theorem split_reached : Reached splitState := by
  have hf : Fresh input test := Fresh.test _ _
  have hb (a) : Fresh (test.update a input) branch := by
    refine Fresh.ex ?_ (Fresh.test _ _)
    intro p hp
    have hm : p ∈ input := by
      cases a
      · exact (mem_negative_pred1.mp hp).1
      · exact hp.1
      · exact (mem_positive_pred1.mp hp).1
    rw [input_uniform p hm]
    decide
  exact Reached.step .true (.start input_uniform) (.binary (· ⊔ ·) hf hb)

/-- Rebinding 0 erases the only disagreement separating the two branches. -/
theorem reachable_gap : base false ∈ gap output 1 := by
  unfold output
  rw [reset_eq]
  let q := ((base true).update 1 (.some true)).update 0 (.some false)
  have he : q = (base false).update 1 (.some true) := by
    refine Possibility.ext rfl ?_
    funext v
    by_cases h : v = 0
    · simp [q, base, Possibility.update, h]
    · by_cases hv : v = 1
      · simp [q, base, Possibility.update, hv]
      · simp [q, base, Possibility.update, Function.update_of_ne h, Function.update_of_ne hv]
  refine ⟨⟨_, left, false, ?_⟩, ?_, q, ⟨_, right, false, rfl⟩, ?_, ?_⟩
  · simp [base, Possibility.update]
  · simp [base, root, Possibility.domain_update_some]
  · rw [he]
    exact Possibility.le_update_of_notMem (by simp [base, root, Possibility.domain_update_some]) _
  · rw [he, Possibility.domain_update_some]
    exact Set.mem_insert _ _

theorem novel : State.Novel output 2 := by
  unfold output
  rw [reset_eq]
  apply State.Novel.randomAssign _ (by decide)
  intro p hp
  obtain ⟨a, b, -, h⟩ := mem_positive_lift.mp hp
  have hn : State.Novel (test.update a input) 2 := by
    intro q hq
    have hm : q ∈ input := by
      cases a
      · exact (mem_negative_pred1.mp hq).1
      · exact hq.1
      · exact (mem_positive_pred1.mp hq).1
    rw [input_uniform q hm]
    decide
  cases b
  · exact hn p h.1
  · exact hn p h.1
  · change p ∈ (pred2 (fun j i _ ↦ i = true ∧ j = i) 1 0).positive
      (State.randomAssign (test.update a input) 1) at h
    exact (hn.randomAssign (x := 1) (by decide)) p (mem_positive_pred2.mp h).1

/-- A fresh probe following the two positive updates fails (23) at a specific point. -/
theorem projection_fails :
    base false ∈ (exists_ 2 (pred2 (fun _ _ _ ↦ False) 2 1)).negative output ∧
    1 ∉ (base false).domain := by
  have h := reachable_gap
  rw [← diff_negative_exists_pred2_false novel (by decide : (1 : ℕ) ≠ 2)] at h
  exact ⟨h.1, reachable_gap.2.1⟩

theorem not_reached_fresh : ¬ Reached output := by
  intro h
  have hg := reachable_gap
  rw [forall_gap_eq_empty_iff.2 h.separated.antichain 1] at hg
  exact hg

end Rebinding

/-- Count quantifier occurrences in a derivation. A static test can inspect an arbitrary
point but cannot change it. Binary composition includes sequential positive conjunction. -/
inductive Cost : BilateralUpdate W V E → ℕ → Prop
  | test (v : _) : Cost (ofTrivalent v) 0
  | neg {φ : _} {n : ℕ} : Cost φ n → Cost (~φ) n
  | binary {φ ψ : _} {n m : ℕ} (f : _) : Cost φ n → Cost ψ m → Cost (lift f φ ψ) (n + m)
  | ex {φ : _} {n : ℕ} (x : V) : Cost φ n → Cost (exists_ x φ) (n + 1)

private def Keeps (X : Set V) (φ : BilateralUpdate W V E) : Prop :=
  ∀ (s : Set (Possibility W V (Part E))), State.UniformAt X s →
    ∀ a, State.UniformAt X (φ.update a s)

private def NewOn (X : Set V) (φ : BilateralUpdate W V E) : Prop :=
  ∀ (s : Set (Possibility W V (Part E))), State.UniformAt X s → Fresh s φ

variable {X : Set V}

omit [DecidableEq V] in
private theorem Keeps.binary (h : Keeps X φ) (k : Keeps X ψ) (f : Trivalent → Trivalent → Trivalent) :
    Keeps X (lift f φ ψ) := by
  intro t ht a p hp
  cases a
  · obtain ⟨i, j, -, hm⟩ := mem_negative_lift.mp hp
    exact k _ (h t ht i) j p hm
  · exact ht p hp.1
  · obtain ⟨i, j, -, hm⟩ := mem_positive_lift.mp hp
    exact k _ (h t ht i) j p hm

private theorem Cost.zero {n : ℕ} (h : Cost φ n) (hn : n = 0) :
    Keeps X φ ∧ ∀ t, Fresh t φ := by
  induction h with
  | test v =>
    refine ⟨?_, fun _ ↦ .test _ _⟩
    intro t ht a p hp
    cases a <;> exact ht p hp.1
  | neg _ ih =>
    obtain ⟨k, l⟩ := ih hn
    refine ⟨?_, fun _ ↦ .neg (l _)⟩
    intro t ht a
    rw [update_neg]
    exact k t ht _
  | binary f _ _ ih jh =>
    obtain ⟨k, l⟩ := ih (by omega)
    obtain ⟨m, o⟩ := jh (by omega)
    exact ⟨k.binary m f, fun _ ↦ .binary f (l _) (fun _ ↦ o _)⟩
  | ex => omega

private theorem Cost.one {n : ℕ} (h : Cost φ n) (hn : n ≤ 1) :
    Keeps X φ ∨ NewOn X φ := by
  induction h with
  | test v => exact .inr fun _ _ ↦ .test _ _
  | neg _ ih =>
    rcases ih hn with k | k
    · left
      intro t ht a
      rw [update_neg]
      exact k t ht _
    · exact .inr fun t ht ↦ .neg (k t ht)
  | @binary u v n m f hu hv ih jh =>
    by_cases hm : m = 0
    · obtain ⟨k, l⟩ := hv.zero (X := X) hm
      rcases ih (by omega) with a | a
      · exact .inl (a.binary k f)
      · exact .inr fun t ht ↦ .binary f (a t ht) (fun _ ↦ l _)
    · obtain ⟨k, l⟩ := hu.zero (X := X) (by omega)
      rcases jh (by omega) with a | a
      · exact .inl (k.binary a f)
      · exact .inr fun t ht ↦ .binary f (l t) (fun i ↦ a _ (k t ht i))
  | ex z h _ =>
    obtain ⟨k, l⟩ := h.zero (X := X) (by omega)
    by_cases hz : z ∈ X
    · left
      intro t ht a p hp
      cases a
      · exact ht p hp.1
      · exact ht p hp.1
      · have hu : State.UniformAt X (State.randomAssign t z) := by
          rintro _ ⟨q, hq, _, rfl⟩
          rw [Possibility.domain_update_some, ht q hq, Set.insert_eq_of_mem hz]
        exact k _ hu .true p hp
    · exact .inr fun t ht ↦ .ex (fun p hp hd ↦ hz ((ht p hp).subset hd)) (l _)

/-- From uniform input, a gap requires at least two binders, even allowing rebinding. -/
theorem Cost.lower {n : ℕ} (h : Cost φ n) (hs : State.UniformAt X s)
    (hg : (gap (φ.update a s) x).Nonempty) : 2 ≤ n := by
  by_contra hn
  have sep : Separated (φ.update a s) := by
    rcases h.one (X := X) (by omega) with k | k
    · exact separated_uniform (k s hs a)
    · exact ((k s hs).safe (separated_uniform hs)).row a
  rw [forall_gap_eq_empty_iff.2 sep.antichain x] at hg
  exact Set.not_nonempty_empty hg

namespace Rebinding

theorem sharp : ∃ φ : Formula, Cost φ 2 ∧ (gap (φ.positive input) 1).Nonempty := by
  refine ⟨(test ⊕ branch) ⊙ reset, ?_, ?_⟩
  · exact Cost.binary (· ⊓ ·)
      (Cost.binary (· ⊔ ·) (.test _) (.ex 1 (.test _))) (.ex 0 (.test _))
  · rw [positive_conj]
    exact ⟨_, reachable_gap⟩

end Rebinding

namespace Domains

/-- Literal domain inclusion in (21), allowing a change of value at an old variable. -/
def Below (p q : Possibility W V (Part E)) : Prop :=
  p.world = q.world ∧ p.domain ⊆ q.domain

/-- Change only the two subsistence tests in (23a), keeping the same atomic updates. -/
def subsists (p : Possibility W V (Part E)) (t : Set (Possibility W V (Part E))) : Prop :=
  ∃ q ∈ t, Below p q

noncomputable def denial (s : Set (Possibility W V (Part E))) (x y : V)
    (R : E → E → W → Prop) : Set (Possibility W V (Part E)) :=
  {p ∈ s | ¬ subsists p ((pred2 R x y).positive (State.randomAssign s x)) ∧
    subsists p ((pred2 R x y).negative (State.randomAssign s x))}

variable {y : V}

private theorem witness (hx : State.Novel s x) (hy : y ≠ x) (hp : p ∈ s)
    (R : E → E → W → Prop) :
    subsists p ((pred2 R x y).positive (State.randomAssign s x)) ↔
      ∃ q ∈ s, Below p q ∧ ∃ a ∈ q.assignment y, ∃ d, R d a p.world := by
  constructor
  · rintro ⟨r, hr, hw, hd⟩
    obtain ⟨⟨q, hq, i, rfl⟩, d, -, a, ha, hR⟩ := mem_positive_pred2.mp hr
    rw [Possibility.domain_update_some] at hd
    refine ⟨q, hq, ⟨hw, ?_⟩, a, ?_, d, hw ▸ hR⟩
    · intro v hv
      exact (hd hv).resolve_left (fun h ↦ hx p hp (h ▸ hv))
    · simpa [Possibility.update, Function.update_of_ne hy] using ha
  · rintro ⟨q, hq, ⟨hw, hd⟩, a, ha, d, hR⟩
    refine ⟨q.update x (.some d), mem_positive_pred2.mpr ⟨⟨_, hq, d, rfl⟩, d, by simp,
      a, ?_, hw ▸ hR⟩, hw, ?_⟩
    · simpa [Possibility.update, Function.update_of_ne hy] using ha
    · rw [Possibility.domain_update_some]
      exact hd.trans (Set.subset_insert _ _)

/-- The domain-only reading demands agreement even for assignments with equal domains. -/
theorem projection_iff [Nonempty E] (hx : State.Novel s x) (hy : y ≠ x) :
    (∀ R : E → E → W → Prop, denial s x y R =
      {p ∈ s | ∃ a ∈ p.assignment y, ∀ e, ¬ R e a p.world}) ↔
    ∀ p ∈ s, ∀ q ∈ s, Below p q → p.assignment y = q.assignment y := by
  obtain ⟨e⟩ := ‹Nonempty E›
  constructor
  · intro H p hp q hq h
    have incl : ∀ a ∈ q.assignment y, a ∈ p.assignment y := by
      intro a ha
      have hm : p ∈ denial s x y (fun _ _ _ ↦ False) := by
        refine ⟨hp, fun hpos ↦ ?_, ?_⟩
        · obtain ⟨_, _, _, _, _, _, hf⟩ := (witness hx hy hp _).1 hpos
          exact hf
        · rw [negative_pred2]
          exact (witness hx hy hp _).2 ⟨q, hq, h, a, ha, e, id⟩
      rw [H] at hm
      obtain ⟨-, b, hb, -⟩ := hm
      have ht : p ∈ denial s x y (fun _ c _ ↦ c ≠ b) := by
        rw [H]
        exact ⟨hp, b, hb, fun _ ↦ not_not.mpr rfl⟩
      by_cases he : a = b
      · exact he ▸ hb
      · exact (ht.2.1 ((witness hx hy hp _).2 ⟨q, hq, h, a, ha, e, he⟩)).elim
    exact (Part.eq_of_le (show q.assignment y ≤ p.assignment y from incl)
      (fun hd ↦ h.2 (show y ∈ p.domain from hd))).symm
  · intro H R
    ext p
    have self : Below p p := ⟨rfl, Set.Subset.rfl⟩
    constructor
    · rintro ⟨hp, hpos, hneg⟩
      rw [negative_pred2] at hneg
      obtain ⟨q, hq, h, a, ha, -⟩ := (witness hx hy hp _).1 hneg
      have hb : a ∈ p.assignment y := (H p hp q hq h) ▸ ha
      exact ⟨hp, a, hb, fun d hd ↦ hpos ((witness hx hy hp _).2 ⟨p, hp, self, a, hb, d, hd⟩)⟩
    · rintro ⟨hp, a, ha, ht⟩
      refine ⟨hp, fun hpos ↦ ?_, ?_⟩
      · obtain ⟨q, hq, h, b, hb, d, hd⟩ := (witness hx hy hp _).1 hpos
        rw [← H p hp q hq h] at hb
        obtain rfl := Part.mem_unique ha hb
        exact ht d hd
      · rw [negative_pred2]
        exact (witness hx hy hp _).2 ⟨p, hp, self, a, ha, e, ht e⟩

/-- The state after just one fresh existential already separates the readings. -/
theorem fails_on_uniform :
    ¬ ∀ R : Bool → Bool → Unit → Prop, denial Rebinding.input 1 0 R =
      {p ∈ Rebinding.input | ∃ a ∈ p.assignment 0, ∀ e, ¬ R e a p.world} := by
  have hn : State.Novel Rebinding.input 1 := by
    intro p hp
    rw [Rebinding.input_uniform p hp]
    decide
  intro H
  have h := (projection_iff hn (by decide : (0 : ℕ) ≠ 1)).1 H
    (Rebinding.base false) (Set.mem_insert _ _) (Rebinding.base true)
    (Set.mem_insert_of_mem _ rfl)
    ⟨rfl, by simp [Rebinding.base, Possibility.domain_update_some]⟩
  simp [Rebinding.base] at h

end Domains

/-! ## Exact local tests beyond the fresh fragment -/

/-- Order after forgetting the value at the binder. -/
def Away (x : V) (p q : Possibility W V (Part E)) : Prop :=
  p.world = q.world ∧ ∀ v, v ≠ x → p.assignment v ≤ q.assignment v

/-- Reassigning x creates a gap at y exactly when ignoring x exposes an extension
that supplies a missing y. This also applies when x was already defined. -/
theorem gap_assign_iff [Nonempty E] {y : V} (hne : y ≠ x) :
    (gap (State.randomAssign s x) y).Nonempty ↔
      ∃ p ∈ s, y ∉ p.domain ∧ ∃ q ∈ s, Away x p q ∧ y ∈ q.domain := by
  have dom (r : Possibility W V (Part E)) (i : E) :
      y ∈ (r.update x (.some i)).domain ↔ y ∈ r.domain := by
    rw [Possibility.domain_update_some, Set.mem_insert_iff, or_iff_right hne]
  constructor
  · rintro ⟨_, ⟨p, hp, i, rfl⟩, hy, _, ⟨q, hq, j, rfl⟩, h, hd⟩
    obtain ⟨hw, hv⟩ := Possibility.le_def.mp h
    refine ⟨p, hp, mt (dom p i).mpr hy, q, hq, ⟨hw, ?_⟩, (dom q j).mp hd⟩
    intro v hne'
    simpa [Possibility.update, Function.update_of_ne hne'] using hv v
  · rintro ⟨p, hp, hy, q, hq, ⟨hw, hv⟩, hd⟩
    obtain ⟨i⟩ := ‹Nonempty E›
    refine ⟨_, ⟨p, hp, i, rfl⟩, mt (dom p i).mp hy, _, ⟨q, hq, i, rfl⟩,
      Possibility.le_def.mpr ⟨hw, ?_⟩, (dom q i).mpr hd⟩
    intro v
    by_cases h : v = x
    · simp [Possibility.update, h]
    · simpa [Possibility.update, Function.update_of_ne h] using hv v h

omit [DecidableEq V] in
/-- An exact criterion for merging cells of a binary lift at either bivalent label.
Undefined is computed separately as a subset of the input. -/
theorem gap_lift_iff {y : V} (f : Trivalent → Trivalent → Trivalent) (ha : a ≠ .undefined) :
    (gap ((lift f φ ψ).update a s) y).Nonempty ↔
      ∃ i j k l, f i j = a ∧ f k l = a ∧
        ∃ p ∈ ψ.update j (φ.update i s), y ∉ p.domain ∧
          ∃ q ∈ ψ.update l (φ.update k s), p ≤ q ∧ y ∈ q.domain := by
  have cell (r : Possibility W V (Part E)) : r ∈ (lift f φ ψ).update a s ↔
      ∃ i j, f i j = a ∧ r ∈ ψ.update j (φ.update i s) := by
    cases a
    · exact mem_negative_lift
    · exact (ha rfl).elim
    · exact mem_positive_lift
  constructor
  · rintro ⟨p, hp, hd, q, hq, h, hy⟩
    obtain ⟨i, j, hij, hp⟩ := (cell p).mp hp
    obtain ⟨k, l, hkl, hq⟩ := (cell q).mp hq
    exact ⟨i, j, k, l, hij, hkl, p, hp, hd, q, hq, h, hy⟩
  · rintro ⟨i, j, k, l, hij, hkl, p, hp, hd, q, hq, h, hy⟩
    exact ⟨p, (cell p).mpr ⟨i, j, hij, hp⟩, hd, q, (cell q).mpr ⟨k, l, hkl, hq⟩, h, hy⟩

omit [DecidableEq V] in
/-- The largest class of operand pairs safe under *every* binary truth table at an
antichain input has a one-table test. The constant true table merges every cell.
Its unknown output, like every unknown output, is a subset of the input. -/
theorem all_lifts_iff (hs : IsAntichain (· ≤ ·) s) :
    (∀ (f : Trivalent → Trivalent → Trivalent) (v : Trivalent),
      IsAntichain (· ≤ ·) ((lift f φ ψ).update v s)) ↔
    IsAntichain (· ≤ ·) ((lift (fun _ _ ↦ .true) φ ψ).positive s) := by
  constructor
  · exact fun h ↦ h (fun _ _ ↦ .true) .true
  · intro h f v
    cases v
    · apply h.subset
      intro r hr
      obtain ⟨i, j, -, hm⟩ := mem_negative_lift.mp hr
      exact mem_positive_lift.mpr ⟨i, j, rfl, hm⟩
    · exact hs.subset fun _ hr ↦ hr.1
    · apply h.subset
      intro r hr
      obtain ⟨i, j, -, hm⟩ := mem_positive_lift.mp hr
      exact mem_positive_lift.mpr ⟨i, j, rfl, hm⟩

end Elliott2023.Reach
