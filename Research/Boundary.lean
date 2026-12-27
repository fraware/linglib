module

public import Research.ElliottReach

/-!
# Projection from empty assignments

The list of existential binders counts occurrences in a derivation. It need not
coincide with the free variables of a representation of the same operator.
-/

@[expose] public section

open DynamicSemantics BilateralUpdate
namespace Elliott2023.Reach

variable {W V E : Type*} {s : Set (Possibility W V (Part E))}
  {p q : Possibility W V (Part E)} {φ ψ : BilateralUpdate W V E}
  {a b : Trivalent} {xs ys : List V} {n : ℕ} {x : V}

/-- No world represented by the empty assignment also has a different assignment. -/
def Isolated (s : Set (Possibility W V (Part E))) : Prop :=
  ∀ ⦃p⦄, p ∈ s → p.domain = ∅ → ∀ ⦃q⦄, q ∈ s → p.world = q.world → p = q

/-- Tracking domains permits destructive replacement of values. -/
structure Trace (xs : List V) (p q : Possibility W V (Part E)) : Prop where
  world : p.world = q.world
  lower : p.domain ⊆ q.domain
  upper : ∀ v ∈ q.domain, v ∈ p.domain ∨ v ∈ xs

private theorem ident (xs : List V) (p : Possibility W V (Part E)) : Trace xs p p :=
  ⟨rfl, Set.Subset.rfl, fun _ h ↦ .inl h⟩

private theorem Trace.trans {r : Possibility W V (Part E)} (h : Trace xs p q)
    (k : Trace ys q r) : Trace (xs ++ ys) p r := by
  refine ⟨h.world.trans k.world, h.lower.trans k.lower, fun v hv ↦ ?_⟩
  rcases k.upper v hv with hm | hm
  · exact (h.upper v hm).imp_right (fun h ↦ List.mem_append.mpr (.inl h))
  · exact .inr (List.mem_append.mpr (.inr hm))

private theorem empty_le (h : p.domain = ∅) (hw : p.world = q.world) : p ≤ q := by
  refine Possibility.le_def.mpr ⟨hw, fun v e he ↦ ?_⟩
  exact (Set.notMem_empty v (h.subset he.fst)).elim

/-- Every output has a source. An empty output determines a unique response at its world
on isolated inputs, even when some inner binders overwrite earlier values. -/
structure Effect (xs : List V) (φ : BilateralUpdate W V E) : Prop where
  origin : ∀ {s a p}, p ∈ φ.update a s → ∃ q ∈ s, Trace xs q p
  single : ∀ {s}, Isolated s → ∀ {a p}, p ∈ φ.update a s → p.domain = ∅ →
    ∀ {b q}, q ∈ φ.update b s → p.world = q.world → p = q ∧ a = b

theorem Effect.row (h : Effect xs φ) (hs : Isolated s) (a : Trivalent) :
    Isolated (φ.update a s) := fun _ hp hd _ hq hw ↦ (h.single hs hp hd hq hw).1

private theorem finishEffect
    (ho : ∀ {s a p}, p ∈ φ.update a s → ∃ q ∈ s, Trace xs q p)
    (h : ∀ {s}, Isolated s → ∀ {a p}, a ≠ Trivalent.undefined → p ∈ φ.update a s →
      p.domain = ∅ → ∀ {b q}, b ≠ Trivalent.undefined → q ∈ φ.update b s →
        p.world = q.world → p = q ∧ a = b) : Effect xs φ := by
  refine ⟨ho, ?_⟩
  intro t ht i r hr hd j u hu hw
  by_cases hi : i = .undefined
  · subst i
    cases j
    · exact (hr.2.2 ⟨u, hu, empty_le hd hw⟩).elim
    · exact ⟨ht hr.1 hd hu.1 hw, rfl⟩
    · exact (hr.2.1 ⟨u, hu, empty_le hd hw⟩).elim
  by_cases hj : j = .undefined
  · subst j
    obtain ⟨v, hv, tr⟩ := ho hr
    have hd' : v.domain = ∅ := Set.eq_empty_of_subset_empty (tr.lower.trans hd.subset)
    obtain rfl := ht hv hd' hu.1 (tr.world.trans hw)
    have hvr := empty_le hd' tr.world
    cases i
    · exact (hu.2.2 ⟨r, hr, hvr⟩).elim
    · exact (hi rfl).elim
    · exact (hu.2.1 ⟨r, hr, hvr⟩).elim
  exact h ht hi hr hd hj hu hw

private theorem Effect.test (v : Possibility W V (Part E) → Trivalent) :
    Effect [] (ofTrivalent v) := by
  apply finishEffect
  · intro t i p hp
    cases i <;> exact ⟨p, hp.1, ident _ _⟩
  · intro t ht i p hi hp hd j q hj hq hw
    have aux {a : Trivalent} {r : Possibility W V (Part E)} (ha : a ≠ .undefined)
        (hr : r ∈ (ofTrivalent v).update a t) : r ∈ t ∧ v r = a := by
      cases a
      · exact hr
      · exact (ha rfl).elim
      · exact hr
    obtain ⟨hp', he⟩ := aux hi hp
    obtain ⟨hq', hf⟩ := aux hj hq
    obtain rfl := ht hp' hd hq' hw
    exact ⟨rfl, he.symm.trans hf⟩

private theorem Effect.neg (h : Effect xs φ) : Effect xs (~φ) := by
  constructor
  · intro t i p hp
    rw [update_neg] at hp
    exact h.origin hp
  · intro t ht i p hp hd j q hq hw
    rw [update_neg] at hp hq
    obtain ⟨he, ha⟩ := h.single ht hp hd hq hw
    exact ⟨he, InvolutiveCompl.compl_inj_iff.mp ha⟩

private theorem Effect.binary (h : Effect xs φ) (k : Effect ys ψ)
    (f : Trivalent → Trivalent → Trivalent) : Effect (xs ++ ys) (lift f φ ψ) := by
  have cell {t : Set (Possibility W V (Part E))} {r : Possibility W V (Part E)}
      {v : Trivalent} (hv : v ≠ .undefined) (hr : r ∈ (lift f φ ψ).update v t) :
      ∃ i j, f i j = v ∧ r ∈ ψ.update j (φ.update i t) := by
    cases v
    · exact mem_negative_lift.mp hr
    · exact (hv rfl).elim
    · exact mem_positive_lift.mp hr
  apply finishEffect
  · intro t i p hp
    by_cases hi : i = .undefined
    · subst i
      exact ⟨p, hp.1, ident _ _⟩
    obtain ⟨_, _, -, hu⟩ := cell hi hp
    obtain ⟨_, hr, tr⟩ := k.origin hu
    obtain ⟨_, hv, tv⟩ := h.origin hr
    exact ⟨_, hv, tv.trans tr⟩
  · intro t ht a p ha hp hd b q hb hq hw
    obtain ⟨i, j, rfl, u⟩ := cell ha hp
    obtain ⟨l, m, rfl, v⟩ := cell hb hq
    obtain ⟨r, hr, tr⟩ := k.origin u
    obtain ⟨d, hv, tv⟩ := k.origin v
    have he : r.domain = ∅ := Set.eq_empty_of_subset_empty (tr.lower.trans hd.subset)
    obtain ⟨-, rfl⟩ := h.single ht hr he hv (tr.world.trans (hw.trans tv.world.symm))
    obtain ⟨e, rfl⟩ := k.single (h.row ht i) u hd v hw
    exact ⟨e, rfl⟩

variable [DecidableEq V]

private theorem Effect.ex (h : Effect xs φ) (x : V) : Effect (x :: xs) (exists_ x φ) := by
  have pos {t : Set (Possibility W V (Part E))} {r : Possibility W V (Part E)}
      (hr : r ∈ (exists_ x φ).positive t) :
      x ∈ r.domain ∧ ∃ q ∈ t, Trace (x :: xs) q r := by
    obtain ⟨_, ⟨q, hq, i, rfl⟩, tr⟩ := h.origin (a := .true) hr
    have low := tr.lower
    rw [Possibility.domain_update_some] at low
    refine ⟨low (Set.mem_insert _ _), q, hq, tr.world,
      (Set.subset_insert _ _).trans low, fun v hv ↦ ?_⟩
    rcases tr.upper v hv with hu | hu
    · rw [Possibility.domain_update_some] at hu
      exact hu.elim (fun e ↦ .inr (List.mem_cons.mpr (.inl e))) Or.inl
    · exact .inr (List.mem_cons.mpr (.inr hu))
  apply finishEffect
  · intro t i p hp
    cases i
    · exact ⟨p, hp.1, ident _ _⟩
    · exact ⟨p, hp.1, ident _ _⟩
    · exact (pos hp).2
  · intro t ht a p ha hp hd b q hb hq hw
    cases a
    · cases b
      · exact ⟨ht hp.1 hd hq.1 hw, rfl⟩
      · exact (hb rfl).elim
      · exact (hp.2.1 ⟨q, hq, empty_le hd hw⟩).elim
    · exact (ha rfl).elim
    · exact (Set.notMem_empty x (hd.subset (pos hp).1)).elim

/-- The binder list in evaluation order, before accounting for branching. -/
inductive Writes : BilateralUpdate W V E → List V → Prop
  | test (v : _) : Writes (ofTrivalent v) []
  | neg {φ : _} {l : List V} : Writes φ l → Writes (~φ) l
  | binary {φ ψ : _} {l r : List V} (g : _) :
      Writes φ l → Writes ψ r → Writes (lift g φ ψ) (l ++ r)
  | ex {φ : _} {l : List V} (z : V) : Writes φ l → Writes (exists_ z φ) (z :: l)

theorem Cost.track (h : Cost φ n) : ∃ l : List V, l.length = n ∧ Writes φ l := by
  induction h with
  | test v => exact ⟨[], rfl, .test v⟩
  | neg _ ih =>
    obtain ⟨l, hl, w⟩ := ih
    exact ⟨l, hl, .neg w⟩
  | binary g _ _ ih jh =>
    obtain ⟨l, hl, w⟩ := ih
    obtain ⟨r, hr, u⟩ := jh
    exact ⟨l ++ r, by rw [List.length_append, hl, hr], .binary g w u⟩
  | ex z _ ih =>
    obtain ⟨l, hl, w⟩ := ih
    exact ⟨z :: l, by rw [List.length_cons, hl], .ex z w⟩

/-- Distinct initially unused names suffice for freshness. -/
theorem Writes.effect (h : Writes φ xs) :
    Effect xs φ ∧ (xs.Nodup → ∀ t, (∀ v ∈ xs, State.Novel t v) → Fresh t φ) := by
  induction h with
  | test v => exact ⟨Effect.test v, fun _ _ _ ↦ .test _ _⟩
  | neg _ ih => exact ⟨ih.1.neg, fun d t h ↦ .neg (ih.2 d t h)⟩
  | binary g _ _ ih jh =>
    obtain ⟨e, f⟩ := ih
    obtain ⟨u, v⟩ := jh
    refine ⟨e.binary u g, ?_⟩
    intro d t hn
    obtain ⟨dl, dr, dj⟩ := List.nodup_append'.mp d
    refine .binary g (f dl t (fun z hz ↦ hn z (List.mem_append.mpr (.inl hz)))) ?_
    intro i
    apply v dr
    intro z hz p hp hd
    obtain ⟨q, hq, tr⟩ := e.origin hp
    rcases tr.upper z hd with hm | hm
    · exact hn z (List.mem_append.mpr (.inr hz)) q hq hm
    · exact dj hm hz
  | ex z _ ih =>
    obtain ⟨e, f⟩ := ih
    refine ⟨e.ex z, ?_⟩
    intro d t hn
    obtain ⟨hnot, dl⟩ := List.nodup_cons.mp d
    refine .ex (hn z (by simp)) (f dl _ ?_)
    intro y hy
    exact (hn y (List.mem_cons.mpr (.inr hy))).randomAssign
      (fun he ↦ hnot (he ▸ hy))

omit [DecidableEq V] in
private theorem isolated_empty (hs : State.UniformAt ∅ s) : Isolated s := by
  intro p hp hd q hq hw
  exact Possibility.eq_of_le_of_domain_eq (empty_le hd hw) (hd.trans (hs q hq).symm)

/-- In particular, the canonical empty/nonempty comparable pair is unreachable from
empty assignments, even with arbitrary rebinding. -/
theorem Cost.isolated (h : Cost φ n) (hs : Isolated s) : Isolated (φ.update a s) := by
  obtain ⟨_, _, w⟩ := h.track
  exact w.effect.1.row hs a

/-- A gap from empty assignments needs two distinct written coordinates, with
at least one of the written names repeated. -/
theorem Writes.two_names {l : List V} (h : Writes φ l) (hs : State.UniformAt ∅ s)
    (hg : (gap (φ.update a s) x).Nonempty) :
    ¬ l.Nodup ∧ x ∈ l ∧ ∃ v ∈ l, v ≠ x := by
  obtain ⟨e, f⟩ := h.effect
  have dup : ¬ l.Nodup := by
    intro d
    have hf := f d s (fun v _ p hp hd ↦ Set.notMem_empty v ((hs p hp).subset hd))
    have ha := ((hf.safe (separated_uniform hs)).row a).antichain
    rw [forall_gap_eq_empty_iff.2 ha x] at hg
    exact Set.not_nonempty_empty hg
  have bound {p : Possibility W V (Part E)} (hp : p ∈ φ.update a s)
      {v : V} (hv : v ∈ p.domain) : v ∈ l := by
    obtain ⟨r, hr, tr⟩ := e.origin hp
    exact (tr.upper v hv).resolve_left (fun hm ↦ Set.notMem_empty v ((hs r hr).subset hm))
  obtain ⟨p, hp, hx, q, hq, hpq, hy⟩ := hg
  have ne : p.domain ≠ ∅ := by
    intro hd
    have he := e.row (isolated_empty hs) a hp hd hq (Possibility.le_def.mp hpq).1
    exact hx (he ▸ hy)
  obtain ⟨v, hv⟩ := Set.ne_empty_iff_nonempty.mp ne
  exact ⟨dup, bound hq hy, v, bound hp hv, fun he ↦ hx (he ▸ hv)⟩

/-- Two occurrences from empty domains are either fresh, or write a single coordinate.
In the latter case a strict extension would have to start at an empty assignment. -/
theorem Cost.empty_lower (h : Cost φ n) (hs : State.UniformAt ∅ s)
    (hg : (gap (φ.update a s) x).Nonempty) : 3 ≤ n := by
  obtain ⟨l, hl, w⟩ := h.track
  obtain ⟨dup, hx', v, hv', hvx⟩ := w.two_names hs hg
  rw [← hl]
  match l with
  | [] => simp at dup
  | [_] => simp at dup
  | [i,j] =>
    simp at dup
    subst j
    simp at hv' hx'
    exact (hvx (hv'.trans hx'.symm)).elim
  | _ :: _ :: _ :: _ => simp

namespace Rebinding

theorem sharp_empty :
    ∃ φ : Formula, Cost φ 3 ∧ State.UniformAt ∅ ({root} : Set Point) ∧
      (gap (φ.positive {root}) 1).Nonempty := by
  obtain ⟨φ, cost, hg⟩ := sharp
  refine ⟨reset ⊙ φ, Cost.binary (· ⊓ ·) (.ex 0 (.test _)) cost, ?_, ?_⟩
  · rintro p rfl
    exact Possibility.domain_bot
  · rwa [positive_conj, from_empty]

end Rebinding

namespace Worlds

variable {y : V}

/-- Elliott and Sudo (2025), equation (45), for the same binary atomic scope.
Both signs are projected to worlds before the difference is taken. -/
noncomputable def denial (s : Set (Possibility W V (Part E))) (x y : V)
    (R : E → E → W → Prop) : Set (Possibility W V (Part E)) :=
  {p ∈ s | p.world ∉ Possibility.world '' ((pred2 R x y).positive (State.randomAssign s x)) ∧
    p.world ∈ Possibility.world '' ((pred2 R x y).negative (State.randomAssign s x))}

/-- A world-level filter reproduces (23b) for every interpretation exactly when
the free variable has a single partial value per world. No novelty is needed here. -/
theorem projection_iff [Nonempty E] (hy : y ≠ x) :
    (∀ R : E → E → W → Prop, denial s x y R =
      {p ∈ s | ∃ a ∈ p.assignment y, ∀ e, ¬ R e a p.world}) ↔
    ∀ p ∈ s, ∀ q ∈ s, p.world = q.world → p.assignment y = q.assignment y := by
  obtain ⟨i⟩ := ‹Nonempty E›
  constructor
  · intro h
    have incl {p q : Possibility W V (Part E)} (hp : p ∈ s) (hq : q ∈ s)
        (hw : p.world = q.world) : p.assignment y ≤ q.assignment y := by
      intro a ha
      have hm : p ∈ denial s x y (fun _ b _ ↦ b ≠ a) := by
        rw [h]
        exact ⟨hp, a, ha, fun _ ↦ not_not.mpr rfl⟩
      have hn : q ∈ denial s x y (fun _ b _ ↦ b ≠ a) :=
        ⟨hq, hw ▸ hm.2.1, hw ▸ hm.2.2⟩
      rw [h] at hn
      obtain ⟨-, b, hb, ht⟩ := hn
      exact (not_not.mp (ht i)) ▸ hb
    exact fun _ hp _ hq hw ↦ (incl hp hq hw).antisymm (incl hq hp hw.symm)
  · intro h R
    ext p
    have val (q : Possibility W V (Part E)) (d : E) :
        (q.update x (.some d)).assignment y = q.assignment y := by
      simp [Possibility.update, Function.update_of_ne hy]
    constructor
    · rintro ⟨hp, hn, r, hr, hw⟩
      obtain ⟨⟨q, hq, d, rfl⟩, _, _, a, ha, -⟩ := mem_negative_pred2.mp hr
      rw [val, h q hq p hp hw] at ha
      exact ⟨hp, a, ha, fun j hj ↦ hn ⟨p.update x (.some j), mem_positive_pred2.mpr
        ⟨⟨_, hp, j, rfl⟩, j, by simp, a, (val p j).symm ▸ ha, hj⟩, rfl⟩⟩
    · rintro ⟨hp, a, ha, ht⟩
      refine ⟨hp, ?_, p.update x (.some i), mem_negative_pred2.mpr
        ⟨⟨_, hp, i, rfl⟩, i, by simp, a, (val p i).symm ▸ ha, ht i⟩, rfl⟩
      rintro ⟨r, hr, hw⟩
      obtain ⟨⟨q, hq, d, rfl⟩, j, _, b, hb, hR⟩ := mem_positive_pred2.mp hr
      rw [val, h q hq p hp hw] at hb
      obtain rfl := Part.mem_unique ha hb
      exact ht j (hw ▸ hR)

/-- Agreement between the two denial operators on a freshly reached state. -/
theorem agree_iff [Nonempty E] (hr : Reached s) (hx : State.Novel s x) (hy : y ≠ x) :
    (∀ R : E → E → W → Prop, denial s x y R = (exists_ x (pred2 R x y)).negative s) ↔
    ∀ p ∈ s, ∀ q ∈ s, p.world = q.world → p.assignment y = q.assignment y := by
  simp only [hr.projection hx hy]
  exact projection_iff hy

open Rebinding

/-- A fresh probe that separates even the projected sets of worlds. There is one world
and two values for the same discourse referent. -/
theorem distinguish :
    let R : Bool → Bool → Unit → Prop := fun d a _ ↦ d = a ∧ a = true
    () ∈ Possibility.world '' ((exists_ 1 (pred2 R 1 0)).negative input) ∧
    () ∉ Possibility.world '' denial input 1 0 R := by
  intro R
  constructor
  · rw [negative_exists_pred2 R input_uniform (by decide) (by decide)]
    exact ⟨base false, ⟨Set.mem_insert _ _, false, by simp [base],
      fun _ h ↦ Bool.false_ne_true h.2⟩, rfl⟩
  · rintro ⟨p, hp, hw⟩
    apply hp.2.1
    refine ⟨(base true).update 1 (.some true), mem_positive_pred2.mpr
      ⟨⟨base true, Set.mem_insert_of_mem _ rfl, true, rfl⟩, true, by simp, true,
        by simp [base, Possibility.update], rfl, rfl⟩, hw.symm⟩

end Worlds

omit [DecidableEq V] in
/-- Heim's file condition excludes the second introduction of an established card. -/
theorem blocks_reset {F : File W V E} (hx : x ∈ F.dom) (body : FileChange W V E) :
    ¬ (FileChange.indefinite x body).Admits F :=
  fun h ↦ (FileChange.admits_indefinite.mp h).1 hx


section Kleene
omit [DecidableEq V]

/-- Every sign of this update has an antichain output at this input. -/
def Clean (s : Set (Possibility W V (Part E))) (φ : BilateralUpdate W V E) : Prop :=
  ∀ i, IsAntichain (· ≤ ·) (φ.update i s)

/-- Check only distinct cells that the specified table actually merges at label a.
Equal output points in different cells cause no problem. -/
def Consistent (s : Set (Possibility W V (Part E))) (φ ψ : BilateralUpdate W V E)
    (f : Trivalent → Trivalent → Trivalent) (a : Trivalent) : Prop :=
  ∀ i j k l, f i j = a → f k l = a → (i,j) ≠ (k,l) →
    ∀ p ∈ ψ.update j (φ.update i s), ∀ q ∈ ψ.update l (φ.update k s), p ≤ q → p = q

theorem merge_iff (h : ∀ i, Clean (φ.update i s) ψ)
    (f : Trivalent → Trivalent → Trivalent) (ha : a ≠ .undefined) :
    IsAntichain (· ≤ ·) ((lift f φ ψ).update a s) ↔ Consistent s φ ψ f a := by
  have cell (r : Possibility W V (Part E)) : r ∈ (lift f φ ψ).update a s ↔
      ∃ i j, f i j = a ∧ r ∈ ψ.update j (φ.update i s) := by
    cases a
    · exact mem_negative_lift
    · exact (ha rfl).elim
    · exact mem_positive_lift
  constructor
  · intro hm i j k l hij hkl _ p hp q hq hpq
    exact Classical.byContradiction fun ne ↦ hm ((cell p).2 ⟨i,j,hij,hp⟩)
      ((cell q).2 ⟨k,l,hkl,hq⟩) ne hpq
  · intro hc p hp q hq ne hpq
    obtain ⟨i,j,hij,hp⟩ := (cell p).1 hp
    obtain ⟨k,l,hkl,hq⟩ := (cell q).1 hq
    by_cases he : (i,j) = (k,l)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact h i j hp hq ne hpq
    · exact ne (hc i j k l hij hkl he p hp q hq hpq)

/-- The only additional check for a conjunction is on the cells returning false. -/
theorem conj_iff (hs : IsAntichain (· ≤ ·) s) (h : ∀ i, Clean (φ.update i s) ψ) :
    Clean s (φ ⊙ ψ) ↔ Consistent s φ ψ (· ⊓ ·) .false := by
  have hf := merge_iff h (· ⊓ ·) (by decide : Trivalent.false ≠ .undefined)
  refine ⟨fun hc ↦ hf.mp (hc .false), fun hc i ↦ ?_⟩
  cases i
  · exact hf.mpr hc
  · exact hs.subset fun _ hp ↦ hp.1
  · rw [update_true, positive_conj]
    exact h .true .true

/-- The only additional check for a disjunction is on the cells returning true. -/
theorem disj_iff (hs : IsAntichain (· ≤ ·) s) (h : ∀ i, Clean (φ.update i s) ψ) :
    Clean s (φ ⊕ ψ) ↔ Consistent s φ ψ (· ⊔ ·) .true := by
  have ht := merge_iff h (· ⊔ ·) (by decide : Trivalent.true ≠ .undefined)
  refine ⟨fun hc ↦ ht.mp (hc .true), fun hc i ↦ ?_⟩
  cases i
  · rw [update_false, negative_disj]
    exact h .false .false
  · exact hs.subset fun _ hp ↦ hp.1
  · exact ht.mpr hc

end Kleene

/-- A syntax for the strong Kleene fragment. Universal quantification expands by duality. -/
inductive Form (W V E : Type*) where
  | atom (v : Possibility W V (Part E) → Trivalent)
  | neg (u : Form W V E)
  | ex (x : V) (u : Form W V E)
  | pair (isOr : Bool) (u v : Form W V E)

namespace Form

def run : Form W V E → BilateralUpdate W V E
  | .atom v => ofTrivalent v
  | .neg u => ~(run u)
  | .ex z u => exists_ z (run u)
  | .pair true u v => run u ⊕ run v
  | .pair false u v => run u ⊙ run v

/-- Specification. Require antichains at all inputs and outputs, including internal
random assignments, all truth values and each right operand's actual row input. -/
def Everywhere (u : Form W V E) (t : Set (Possibility W V (Part E))) : Prop :=
  IsAntichain (· ≤ ·) t ∧ Clean t u.run ∧
  match u with
  | .atom _ => True
  | .neg v => Everywhere v t
  | .ex z v => Everywhere v (State.randomAssign t z)
  | .pair _ v w => Everywhere v t ∧ ∀ i, Everywhere w (v.run.update i t)

/-- Local test. A binder checks assignment only. A binary node tests just the cells
with a common absorbing result. The test is semantic and assumes no finiteness. -/
def Pass : Form W V E → Set (Possibility W V (Part E)) → Prop
  | .atom _, _ => True
  | .neg u, t => Pass u t
  | .ex z u, t => IsAntichain (· ≤ ·) (State.randomAssign t z :
      Set (Possibility W V (Part E))) ∧ Pass u (State.randomAssign t z)
  | .pair isOr u v, t => Pass u t ∧ (∀ i, Pass v (u.run.update i t)) ∧
      (if isOr then Consistent t u.run v.run (· ⊔ ·) .true
       else Consistent t u.run v.run (· ⊓ ·) .false)

private theorem Everywhere.result {u : Form W V E} (h : u.Everywhere s) : Clean s u.run := by
  rw [Everywhere.eq_def] at h
  exact h.2.1

/-- Exactness for the hereditary requirement, which is stronger than safety of
only the final output. -/
theorem pass_iff (u : Form W V E) (hs : IsAntichain (· ≤ ·) s) :
    u.Pass s ↔ u.Everywhere s := by
  induction u generalizing s with
  | atom v =>
    rw [Pass, Everywhere]
    refine ⟨fun _ ↦ ⟨hs, ?_, trivial⟩, fun _ ↦ trivial⟩
    intro i
    cases i <;> exact hs.subset fun _ hp ↦ hp.1
  | neg u ih =>
    rw [Pass, Everywhere]
    refine ⟨fun h ↦ ⟨hs, ?_, (ih hs).mp h⟩, fun h ↦ (ih hs).mpr h.2.2⟩
    intro i
    rw [run, update_neg]
    exact ((ih hs).mp h).result _
  | ex z u ih =>
    rw [Pass, Everywhere]
    constructor
    · rintro ⟨ha, hp⟩
      have hu := (ih ha).mp hp
      refine ⟨hs, ?_, hu⟩
      intro i
      cases i
      · exact hs.subset fun _ h ↦ h.1
      · exact hs.subset fun _ h ↦ h.1
      · exact hu.result .true
    · rintro ⟨-, -, hu⟩
      rw [Everywhere.eq_def] at hu
      exact ⟨hu.1, (ih hu.1).mpr (by rwa [Everywhere.eq_def])⟩
  | pair isOr u v ih jh =>
    have pair (hc : ∀ i, Clean (u.run.update i s) v.run) :
        Clean s (run (.pair isOr u v)) ↔
          (if isOr then Consistent s u.run v.run (· ⊔ ·) .true
           else Consistent s u.run v.run (· ⊓ ·) .false) := by
      cases isOr
      · exact conj_iff hs hc
      · exact disj_iff hs hc
    rw [Pass, Everywhere]
    constructor
    · rintro ⟨hu, hv, hc⟩
      have lu := (ih hs).mp hu
      have ru := fun i ↦ (jh (lu.result i)).mp (hv i)
      exact ⟨hs, (pair (fun i ↦ (ru i).result)).mpr hc, lu, ru⟩
    · rintro ⟨-, hc, lu, ru⟩
      exact ⟨(ih hs).mpr lu, fun i ↦ (jh (lu.result i)).mpr (ru i),
        (pair (fun i ↦ (ru i).result)).mp hc⟩

end Form

namespace Rebinding

private theorem support (r : Point) (hr : r ∈ splitState) (v : ℕ)
    (hv : v ∈ r.domain) (h : v ≠ 1) : v = 0 := by
  obtain ⟨i, j, -, hm⟩ := mem_positive_lift.mp hr
  have sub : test.update i input ⊆ input := by
    intro p hp
    cases i
    · exact (mem_negative_pred1.mp hp).1
    · exact hp.1
    · exact (mem_positive_pred1.mp hp).1
  have key (p : Point) (hp : p ∈ test.update i input) (hd : v ∈ p.domain) : v = 0 :=
    (input_uniform p (sub hp)).subset hd
  cases j
  · exact key r hm.1 hv
  · exact key r hm.1 hv
  · change r ∈ (pred2 (fun j i _ ↦ i = true ∧ j = i) 1 0).positive
      (State.randomAssign (test.update i input) 1) at hm
    obtain ⟨p, hp, d, rfl⟩ := (mem_positive_pred2.mp hm).1
    rw [Possibility.domain_update_some] at hv
    exact key p hp (hv.resolve_left h)

/-- After the overwrite, every unary test of 1 is assertable despite unfamiliarity. -/
theorem after_reset (P : Bool → Unit → Prop) :
    (pred1 P 1).Assertable output ∧ ¬ State.Familiar output 1 := by
  refine ⟨(assertable_pred1_iff P).mpr ?_, fun h ↦ reachable_gap.2.1 (h _ reachable_gap.1)⟩
  intro p hp
  by_cases hd : 1 ∈ p.domain
  · exact ⟨_, hp, le_rfl, hd⟩
  obtain ⟨q, hq, -, hy⟩ := reachable_gap.2.2
  unfold output at hp hq ⊢
  rw [reset_eq] at hp hq ⊢
  obtain ⟨r, hr, i, rfl⟩ := hp
  obtain ⟨t, ht, j, rfl⟩ := hq
  refine ⟨_, ⟨t, ht, i, rfl⟩, Possibility.le_def.mpr ⟨Subsingleton.elim _ _, ?_⟩, ?_⟩
  · intro v
    by_cases hz : v = 0
    · simp [Possibility.update, hz]
    intro e he
    have hm : v ∈ (r.update 0 (.some i)).domain := he.fst
    have hv : v ≠ 1 := fun h ↦ hd (h ▸ hm)
    rw [Possibility.domain_update_some] at hm
    exact (hz (support r hr v (hm.resolve_left hz) hv)).elim
  · rw [Possibility.domain_update_some] at hy ⊢
    exact hy

/-- Renaming just the final binder to 2 leaves the same test unassertable. -/
theorem fresh_control (P : Bool → Unit → Prop) :
    ¬ (pred1 P 1).Assertable ((exists_ 2 (pred1 (fun _ _ ↦ True) 2)).positive splitState) := by
  let op : Formula := exists_ 2 (pred1 (fun _ _ ↦ True) 2)
  have hn : State.Novel splitState 2 :=
    fun r hr hd ↦ Nat.noConfusion (support r hr 2 hd (by decide))
  have hsep : Separated (op.positive splitState) :=
    ((Fresh.ex hn (Fresh.test _ _ ) : Fresh splitState op).safe split_reached.separated).row .true
  have hp := reachable_gap.1
  rw [show output = State.randomAssign splitState 0 from reset_eq _] at hp
  obtain ⟨r, hr, i, he⟩ := hp
  have hd : 1 ∉ r.domain := by
    intro h
    apply reachable_gap.2.1
    rw [he, Possibility.domain_update_some]
    exact Set.mem_insert_of_mem _ h
  have hm : r.update 2 (.some i) ∈ op.positive splitState := by
    change _ ∈ (pred1 (fun _ _ ↦ True) 2).positive (State.randomAssign splitState 2)
    exact mem_positive_pred1.mpr ⟨⟨_, hr, i, rfl⟩, i, by simp, trivial⟩
  intro ha
  obtain ⟨q, hq, hle, hy⟩ := (assertable_pred1_iff P).mp ha _ hm
  have eq := hsep hm hq (.of_le hle le_rfl)
  rw [← eq, Possibility.domain_update_some] at hy
  exact hd (hy.resolve_left (by decide))

end Rebinding
end Elliott2023.Reach
