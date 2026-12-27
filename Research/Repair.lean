module

public import Linglib.Semantics.Dynamic.Bilateral

/-!
# Evaluate existential denial on each input point

A candidate modification of (45). Keep positive introduction and (96).
The universal is still the dual. No changes to the library operators.
-/

@[expose] public section
open DynamicSemantics BilateralUpdate
namespace Elliott2023.Reach.Repair

variable {W V E : Type*} [DecidableEq V]
abbrev Pt (W V E : Type*) := Possibility W V (Part E)

noncomputable def someAt (i : V) (f : BilateralUpdate W V E) : BilateralUpdate W V E where
  positive := (exists_ i f).positive
  negative s := {p ∈ s | (f.positive (State.randomAssign ({p} : Set (Pt W V E)) i)) = ∅ ∧
    (f.negative (State.randomAssign ({p} : Set (Pt W V E)) i)).Nonempty}

theorem egli_pos (i : V) (f g : BilateralUpdate W V E) (s) :
    (someAt i f ⊙ g).positive s = (someAt i (f ⊙ g)).positive s := by
  rw [positive_conj]
  exact ((positive_conj (φ := f) (ψ := g) (s := State.randomAssign s i))).symm

variable (f g : BilateralUpdate W V E) (s : Set (Pt W V E))

noncomputable def armL :=
  g.positive (f.positive s) ∪ g.negative (f.positive s) ∪ g.unknownUpdate (f.positive s)
noncomputable def armR :=
  g.positive (f.positive s) ∪ g.positive (f.negative s) ∪ g.positive (f.unknownUpdate s)

noncomputable def modal : BilateralUpdate W V E where
  positive t := {p | (armL f g t).Nonempty ∧ (armR f g t).Nonempty ∧
    p ∈ armL f g t ∪ armR f g t}
  negative t := g.negative (f.negative t)

/- The existential projection here uses a fresh x. At the second atom
only the left disjunct's negative output supplies x. -/
variable {s} {x y z : V} (R B : E → E → W → Prop)

noncomputable def clause (x y : V) : BilateralUpdate W V E :=
  ~(someAt x (pred2 R x y))

noncomputable def allStudents (x y : V) : BilateralUpdate W V E :=
  ~(someAt y (~(modal (clause R x y) (pred2 B x y))))

noncomputable def joint (x y z : V) : BilateralUpdate W V E :=
  someAt y (clause R x y) ⊙ someAt z (~(clause R x z) ⊙ pred2 B x z)

omit [DecidableEq V] in
private theorem missing (hx : State.Novel s x) :
    (pred2 B x y).positive s = ∅ ∧ (pred2 B x y).negative s = ∅ := by
  constructor
  · apply Set.eq_empty_of_forall_notMem
    intro p hp
    obtain ⟨h, _, hd, -⟩ := mem_positive_pred2.mp hp
    exact hx p h hd.fst
  · apply Set.eq_empty_of_forall_notMem
    intro p hp
    obtain ⟨h, _, hd, -⟩ := mem_negative_pred2.mp hp
    exact hx p h hd.fst

private theorem arms (hx : State.Novel s x) :
    armL (clause R x y) (pred2 B x y) s = (clause R x y).positive s ∧
    armR (clause R x y) (pred2 B x y) s =
      (pred2 B x y).positive ((clause R x y).negative s) := by
  have ha : State.Novel ((clause R x y).positive s) x := fun p hp ↦ hx p hp.1
  have hb : State.Novel ((clause R x y).unknownUpdate s) x := fun p hp ↦ hx p hp.1
  obtain ⟨h, k⟩ := missing (y := y) B ha
  have l := (missing (y := y) B hb).1
  constructor
  · unfold armL unknownUpdate
    rw [h, k]
    ext p
    simp
  · unfold armR
    rw [h, l, Set.empty_union, Set.union_empty]

/-- At each input point the two witnesses must be available together.
No unreported reading pair is allowed by the universal. -/
theorem characterize [Nonempty E] (hy : y ≠ x) (hx : State.Novel s x)
    {p : Pt W V E} (hp : p ∈ s) :
    p ∈ (allStudents R B x y).positive s ↔
      (∃ a, ∀ d, ¬ R d a p.world) ∧ (∃ b d, R d b p.world ∧ B d b p.world) ∧
      ∀ b d, R d b p.world → B d b p.world := by
  let t : Set (Pt W V E) := State.randomAssign ({p} : Set (Pt W V E)) y
  let l := clause R x y
  let g := pred2 B x y
  have hn : State.Novel t x := by
    rintro q ⟨u, rfl, a, rfl⟩ h
    rw [Possibility.domain_update_some] at h
    exact h.elim (Ne.symm hy) (hx _ hp)
  have parts := arms (y := y) R B hn
  have hL : (l.positive t).Nonempty ↔ ∃ a, ∀ d, ¬ R d a p.world := by
    constructor
    · rintro ⟨q, ⟨u, rfl, a, rfl⟩, h, -⟩
      refine ⟨a, fun d r ↦ ?_⟩
      have m : ((pred2 R x y).positive
          (State.randomAssign ({u.update y (.some a)} : Set (Pt W V E)) x)).Nonempty :=
        ⟨_, mem_positive_pred2.mpr ⟨⟨_, rfl, d, rfl⟩, d, by simp, a,
          by simp [Possibility.update, Function.update_of_ne hy], r⟩⟩
      exact m.ne_empty h
    · rintro ⟨a, h⟩
      obtain ⟨i⟩ := ‹Nonempty E›
      refine ⟨_, ⟨p, rfl, a, rfl⟩, ?_, _, mem_negative_pred2.mpr
        ⟨⟨_, rfl, i, rfl⟩, i, by simp, a, by simp [Possibility.update, Function.update_of_ne hy], h i⟩⟩
      apply Set.eq_empty_of_forall_notMem
      intro q hq
      obtain ⟨⟨u, rfl, d, rfl⟩, e, -, b, hb, r⟩ := mem_positive_pred2.mp hq
      obtain rfl : b = a := by simpa [Possibility.update, Function.update_of_ne hy] using hb
      exact h e r
  have pair (C : E → E → W → Prop) :
      ((pred2 C x y).positive (l.negative t)).Nonempty ↔
        ∃ b d, R d b p.world ∧ C d b p.world := by
    constructor
    · rintro ⟨q, hq⟩
      obtain ⟨hr, d, hd, b, hb, hc⟩ := mem_positive_pred2.mp hq
      obtain ⟨⟨u, ⟨v, rfl, a, rfl⟩, i, rfl⟩, e, he, c, hcv, r⟩ := mem_positive_pred2.mp hr
      have h₁ := Part.mem_unique hd he
      have h₂ := Part.mem_unique hb hcv
      subst e c
      exact ⟨_, _, r, hc⟩
    · rintro ⟨b, d, r, c⟩
      have h : ((p.update y (.some b)).update x (.some d)) ∈ l.negative t :=
        mem_positive_pred2.mpr ⟨⟨_, ⟨_, rfl, b, rfl⟩, d, rfl⟩, d, by simp, b,
          by simp [Possibility.update, Function.update_of_ne hy], r⟩
      exact ⟨_, mem_positive_pred2.mpr ⟨h, d, by simp, b,
        by simp [Possibility.update, Function.update_of_ne hy], c⟩⟩
  have ok : g.negative (l.negative t) = ∅ ↔ ∀ b d, R d b p.world → B d b p.world := by
    rw [← Set.not_nonempty_iff_eq_empty]
    unfold g
    rw [negative_pred2, pair]
    simp
  change p ∈ s ∧ g.negative (l.negative t) = ∅ ∧ ((modal l g).positive t).Nonempty ↔ _
  rw [ok]
  have gate : ((modal l g).positive t).Nonempty ↔
      (l.positive t).Nonempty ∧ (g.positive (l.negative t)).Nonempty := by
    change {q | (armL l g t).Nonempty ∧ (armR l g t).Nonempty ∧
      q ∈ armL l g t ∪ armR l g t}.Nonempty ↔ _
    rw [parts.1, parts.2]
    exact ⟨fun ⟨_, a, b, _⟩ ↦ ⟨a, b⟩, fun ⟨⟨q, a⟩, b⟩ ↦ ⟨q, ⟨q, a⟩, b, .inl a⟩⟩
  rw [gate, hL, pair B]
  exact ⟨fun ⟨_, c, a, b⟩ ↦ ⟨a, b, c⟩, fun ⟨a,b,c⟩ ↦ ⟨hp,c,a,b⟩⟩

/-- For the right side we only need the two witnesses, not universal reporting.
z may equal y, or introduce a fresh student index. -/
theorem witness [Nonempty E] (hy : y ≠ x) (hz : z ≠ x)
    {p : Pt W V E} (hp : p ∈ s)
    (a : ∃ a, ∀ d, ¬ R d a p.world) (b : ∃ b d, R d b p.world ∧ B d b p.world) :
    p.world ∈ Possibility.world '' (joint R B x y z).positive s := by
  obtain ⟨i⟩ := ‹Nonempty E›
  obtain ⟨a, ha⟩ := a
  obtain ⟨b, d, hr, hb⟩ := b
  have hl : p.update y (.some a) ∈ (someAt y (clause R x y)).positive s := by
    refine ⟨⟨p, hp, a, rfl⟩, ?_, _, mem_negative_pred2.mpr
      ⟨⟨_, rfl, i, rfl⟩, i, by simp, a, by simp [Possibility.update, Function.update_of_ne hy], ha i⟩⟩
    apply Set.eq_empty_of_forall_notMem
    intro q hq
    obtain ⟨⟨u, rfl, j, rfl⟩, e, -, c, hc, h⟩ := mem_positive_pred2.mp hq
    obtain rfl : c = a := by simpa [Possibility.update, Function.update_of_ne hy] using hc
    exact ha e h
  unfold joint
  rw [positive_conj]
  let t := (someAt y (clause R x y)).positive s
  change _ ∈ Possibility.world '' ((~(clause R x z) ⊙ pred2 B x z).positive
    (State.randomAssign t z))
  rw [positive_conj]
  have h : (((p.update y (.some a)).update z (.some b)).update x (.some d)) ∈
      (clause R x z).negative (State.randomAssign t z) :=
    mem_positive_pred2.mpr ⟨⟨_, ⟨_, hl, b, rfl⟩, d, rfl⟩, d, by simp, b,
      by simp [Possibility.update, Function.update_of_ne hz], hr⟩
  exact ⟨_, mem_positive_pred2.mpr ⟨h, d, by simp, b,
    by simp [Possibility.update, Function.update_of_ne hz], hb⟩, rfl⟩

theorem inclusion [Nonempty E] (hy : y ≠ x) (hz : z ≠ x) (hx : State.Novel s x) :
    Possibility.world '' (allStudents R B x y).positive s ⊆
      Possibility.world '' (joint R B x y z).positive s := by
  rintro _ ⟨p, h, rfl⟩
  have hp : p ∈ s := h.1
  obtain ⟨a,b,-⟩ := (characterize R B hy hx hp).1 h
  exact witness R B hy hz hp a b

/-- A positive instance with all indices fresh and two distinct roles.
The actual states differ because the conclusion introduces referents. -/
theorem mixed :
    let r : Bool → Bool → Unit → Prop := fun d a _ ↦ d = true ∧ a = true
    let s : Set (Pt Unit ℕ Bool) := {Possibility.bot ()}
    (allStudents r r 0 1).positive s = s ∧
    (joint r r 0 1 2).positive s ≠ s := by
  intro r s
  have hx : State.Novel s 0 := by
    rintro p rfl
    simp
  constructor
  · refine Set.Subset.antisymm ?_ ?_
    · exact fun _ hp ↦ hp.1
    intro p hp
    exact (characterize r r (by decide : 1 ≠ (0 : ℕ)) hx hp).2
      ⟨⟨false, fun _ h ↦ Bool.false_ne_true h.2⟩,
       ⟨true, true, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩, fun _ _ h ↦ h⟩
  · intro he
    have h : Possibility.bot () ∈ (joint r r 0 1 2).positive s := by
      rw [he]
      exact (show
        (Possibility.bot () : Pt Unit ℕ Bool) ∈ s from rfl)
    unfold joint at h
    rw [positive_conj] at h
    simp only [someAt, exists_] at h
    rw [positive_conj] at h
    obtain ⟨_, d, hd, -⟩ := mem_positive_pred2.mp h
    exact hx _ (show (Possibility.bot () : Pt Unit ℕ Bool) ∈ s from rfl) hd.fst

end Elliott2023.Reach.Repair
