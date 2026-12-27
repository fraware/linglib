module

public import Research.Scope

/-!
# Elliott and Sudo (2025), (120)–(121), on contexts with empty assignments

This is a fixed-formula calculation. After random assignment of y all pairs
(w,y) are present. After random assignment of x all triples (w,y,x) are
present. Project to worlds only where the clauses do. Both sorts are inhabited.
-/

@[expose] public section

open DynamicSemantics BilateralUpdate
namespace Elliott2023.Reach.Modal

variable {W Y X : Type*} (s : Set W) (R B : W → Y → X → Prop)

/-- The worlds with an outcome of the requested sign for an atomic scope. -/
def support (s : Set W) (P : W → Y → X → Prop) : Set W :=
  {w ∈ s | ∃ y x, P w y x}

/-- First contribution in (92a). By (45) and (49), x remains undefined on
this branch. The report atom is undefined there, preserving the branch. -/
def first : Set W := support s (fun w y x ↦ ¬ R w y x) \ support s R

/-- Second contribution in (92b). The report atom needs x. Only the
negative row of ¬∃x R(y,x) supplies x, by (44) and (49). -/
def second : Set W := support s (fun w y x ↦ R w y x ∧ B w y x)

/-- (96a) tests both contributions for nonemptiness over the whole context. -/
def positive : Set W :=
  {w | (first s R).Nonempty ∧ (second s R B).Nonempty ∧
    w ∈ first s R ∪ second s R B}

/-- Negative disjunction in (91b), kept by (96b). -/
def negative : Set W := support s (fun w y x ↦ R w y x ∧ ¬ B w y x)

/-- Positive universal in (119a), instantiated as in (121). -/
def retained : Set W := {w ∈ s | w ∉ negative s R B ∧ w ∈ positive s R B}

variable [Nonempty Y] [Nonempty X]

theorem first_iff {w : W} : w ∈ first s R ↔ w ∈ s ∧ ∀ y x, ¬ R w y x := by
  constructor
  · rintro ⟨⟨hw, -⟩, h⟩
    exact ⟨hw, fun y x hr ↦ h ⟨hw, y, x, hr⟩⟩
  · rintro ⟨hw, h⟩
    obtain ⟨y⟩ := ‹Nonempty Y›
    obtain ⟨x⟩ := ‹Nonempty X›
    exact ⟨⟨hw, y, x, h y x⟩, fun ⟨_, a, b, hr⟩ ↦ h a b hr⟩

/-- The two supporting worlds are context-level witnesses. Every read pair
at the world being retained must meet the report condition. -/
theorem retained_iff {w : W} : w ∈ retained s R B ↔
    w ∈ s ∧ (∃ u ∈ s, ∀ y x, ¬ R u y x) ∧
    (∃ v ∈ s, ∃ y x, R v y x ∧ B v y x) ∧ ∀ y x, R w y x → B w y x := by
  constructor
  · rintro ⟨hw, hn, ⟨u, hu⟩, hv, -⟩
    exact ⟨hw, ⟨u, (first_iff s R).1 hu⟩, hv,
      fun y x hr ↦ by_contra fun h ↦ hn ⟨hw, y, x, hr, h⟩⟩
  · rintro ⟨hw, ⟨u, hu⟩, hv, h⟩
    refine ⟨hw, fun ⟨_, y, x, hr, hb⟩ ↦ hb (h y x hr),
      ⟨u, (first_iff s R).2 hu⟩, hv, ?_⟩
    by_cases hr : ∃ y x, R w y x
    · obtain ⟨y, x, hr⟩ := hr
      exact .inr ⟨hw, y, x, hr, h y x hr⟩
    exact .inl ((first_iff s R).2 ⟨hw, fun y x r ↦ hr ⟨y, x, r⟩⟩)

theorem singleton (w : W) : retained {w} R B = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro u hu
  obtain ⟨_, ⟨v, hv, h⟩, ⟨z, hz, y, x, hr, -⟩, -⟩ := (retained_iff _ R B).mp hu
  obtain rfl : v = w := hv
  obtain rfl : z = v := hz
  exact h y x hr

/-- At one world nobody reads. At the other everybody reads and reports.
Both worlds survive. Neither world contains both kinds of student. -/
theorem two_worlds :
    let read : Bool → Bool → Unit → Prop := fun w _ _ ↦ w = true
    let report := read
    retained Set.univ read report = Set.univ ∧
      ¬ ∃ w, (∃ y, ∀ x, ¬ read w y x) ∧ (∃ y x, read w y x ∧ report w y x) := by
  intro read report
  constructor
  · apply Set.eq_univ_of_forall
    intro w
    exact (retained_iff _ _ _).2 ⟨trivial, ⟨false, trivial, fun _ _ ↦ Bool.false_ne_true⟩,
      ⟨true, trivial, true, (), rfl, rfl⟩, fun _ _ h ↦ h⟩
  · rintro ⟨w, ⟨a, h⟩, _, x, hr, -⟩
    exact h x hr

/-- The first conjunct of the proposed conclusion in (117) removes every
world with a reading pair. The second conjunct needs such a pair. This
argument operates on sets of world–assignment pairs, before projection.
Only the denial of the inner existential uses (45). -/
theorem sequential_empty {W V E : Type*} [DecidableEq V]
    (t : Set (Possibility W V (Part E)))
    (P Q : E → E → W → Prop) {x y z : V} (hy : y ≠ x) :
    let left := Worlds.denial (State.randomAssign t y) x y P
    ((exists_ z
      (exists_ x
        (pred2 P x z) ⊙
        pred2 Q x z)).positive left) = ∅ := by
  intro left
  apply Set.eq_empty_of_forall_notMem
  intro p hp
  change p ∈ (exists_ x (pred2 P x z) ⊙ pred2 Q x z).positive (State.randomAssign left z) at hp
  rw [positive_conj] at hp
  obtain ⟨hread, -⟩ := mem_positive_pred2.mp hp
  obtain ⟨⟨q, ⟨r, hr, i, rfl⟩, j, rfl⟩, d, -, a, -, hP⟩ := mem_positive_pred2.mp hread
  obtain ⟨⟨u, hu, b, rfl⟩, hpos, -⟩ := hr
  apply hpos
  exact ⟨_, mem_positive_pred2.mpr ⟨⟨_, ⟨_, hu, a, rfl⟩, d, rfl⟩, d, by simp,
    a, by simp [Possibility.update, Function.update_of_ne hy], hP⟩, rfl⟩

end Elliott2023.Reach.Modal
