import Std

/-!
Semantic reductions for Elliott & Sudo (2025). A parent is an input
world-assignment pair. Children of a fresh binder are indexed by values.
We reason about the truth conditions on these fibers, not a syntax tree.
-/
namespace Elliott2023.Reach.Fibers

variable {I X W : Type}

section Modal

/-- A predicate of input rows, read as the support of a sign by descent. -/
def clash (S P N : I → Prop) : Prop :=
  ∃ i, S i ∧ (∃ j, S j ∧ P j) ∧ (∀ j, S j → N j)

/-- Exact criterion for disjoint signs of epistemic might (73) on every
subcontext when the two support predicates are fixed under restriction. -/
theorem hereditary (P N : I → Prop) :
    (∀ S, ¬ clash S P N) ↔ ∀ i, P i → ¬ N i := by
  constructor
  · intro h i p n
    exact h (fun j => j = i) ⟨i, rfl, ⟨i, rfl, p⟩, by rintro j rfl; exact n⟩
  · rintro h _ ⟨_, _, ⟨j, hj, p⟩, n⟩
    exact h j p (n j hj)

/-- The positive-positive cell of (58) and positive-negative cell of (61)
alone suffice. No condition on the rule for existential denial is needed. -/
theorem forced (R B : X → Prop) (P N : X → Prop)
    (yes : ∀ x, R x → B x → P x) (no : ∀ x, R x → ¬ B x → N x)
    (hit : ∃ x, R x ∧ B x) (miss : ∃ x, R x ∧ ¬ B x) :
    clash (fun _ : Unit => True) (fun _ => ∃ x, P x) (fun _ => ∃ x, N x) := by
  obtain ⟨x, r, b⟩ := hit
  obtain ⟨y, t, c⟩ := miss
  exact ⟨(), trivial, ⟨(), trivial, x, yes x r b⟩, fun _ _ => ⟨y, no y t c⟩⟩

/-- For a bivalent test after a total introduction, a mixed pair of
different values is necessary and sufficient on a singleton input. -/
theorem sharp (B : X → Prop) :
    clash (fun _ : Unit => True) (fun _ => ∃ x, B x) (fun _ => ∃ x, ¬ B x) ↔
      ∃ x y, x ≠ y ∧ B x ∧ ¬ B y := by
  constructor
  · rintro ⟨_, _, ⟨_, _, x, b⟩, n⟩
    obtain ⟨y, c⟩ := n () trivial
    exact ⟨x,y,fun h => c (h ▸ b),b,c⟩
  · rintro ⟨x,y,_,b,c⟩
    exact ⟨(),trivial,⟨(),trivial,x,b⟩,fun _ _ => ⟨y,c⟩⟩

theorem two :
    clash (fun _ : Unit => True) (fun _ => ∃ x : Bool, x = true)
      (fun _ => ∃ x : Bool, ¬ x = true) :=
  (sharp (fun x : Bool => x = true)).mpr ⟨true,false,by decide,rfl,by decide⟩

/-- Positive priority at the modal node. This characterizes the only
decision retaining all originally unopposed denials on a nonempty state. -/
theorem modal_guard (hit covers n : Prop) (sub : n → covers)
    (keep : covers → ¬ hit → n) (consistent : hit → ¬ n) :
    n ↔ covers ∧ ¬ hit :=
  ⟨fun h => ⟨sub h, fun p => consistent p h⟩, fun h => keep h.1 h.2⟩

end Modal

section Plural

/-- Each source has at least one successor, every successor has a source,
and every defined value passes the restrictor. None is a dummy. -/
def admissible (S : I → Prop) (R : I → X → Prop) (J : I → Option X → Prop) :=
  (∀ i, S i → ∃ d, J i d) ∧ (∀ i d, J i d → S i) ∧
  ∀ i x, J i (some x) → R i x

def leDefined (J K : I → Option X → Prop) :=
  ∀ i x, J i (some x) → K i (some x)

/-- Cumulative fresh introduction, a row test, and maximization with
respect to inclusion on non-dummy rows, specialized to a product state. -/
def fill (S : I → Prop) (R : I → X → Prop) (J : I → Option X → Prop) :=
  admissible S R J ∧ ∀ K, admissible S R K → leDefined J K → leDefined K J

def full (S : I → Prop) (R : I → X → Prop) (i : I) (d : Option X) : Prop :=
  S i ∧ ∀ x, d = some x → R i x

theorem realizes (S : I → Prop) (R : I → X → Prop) : fill S R (full S R) := by
  refine ⟨⟨fun i h => ⟨none,h,by simp⟩, fun _ _ h => h.1, fun _ _ h => h.2 _ rfl⟩, ?_⟩
  intro K a _ i x k
  refine ⟨a.2.1 _ _ k, ?_⟩
  rintro y h
  cases h
  exact a.2.2 i x k

theorem defined {S : I → Prop} {R : I → X → Prop} {J : I → Option X → Prop}
    (h : fill S R J) (i : I) (x : X) : J i (some x) ↔ S i ∧ R i x := by
  have a := (realizes S R).1
  have u : leDefined J (full S R) := by
    intro k z t
    refine ⟨h.1.2.1 k _ t, ?_⟩
    rintro b e
    cases e
    exact h.1.2.2 _ _ t
  constructor
  · intro t
    exact ⟨h.1.2.1 i _ t,h.1.2.2 i x t⟩
  · rintro ⟨s,r⟩
    apply h.2 _ a u
    refine ⟨s, ?_⟩
    rintro y e
    cases e
    exact r

variable {Y : Type} (A : Y → Prop) (R : Y → X → Prop)

/-- Project defined students after the first introduction, then expand
the book column. Dummy student rows do not enter the second restrictor. -/
def run (J : Y → Option X → Prop) :=
  ∃ T : Unit → Option Y → Prop, fill (fun _ => True) (fun _ => A) T ∧
    fill (fun y => T () (some y)) R J

theorem total : ∃ J, run A R J :=
  ⟨_,_,realizes (fun _ : Unit => True) (fun _ => A),realizes _ R⟩

theorem complete {J : Y → Option X → Prop} (h : run A R J) (y : Y) :
    ((∃ d, J y d) ↔ A y) ∧ (∀ x, J y (some x) ↔ A y ∧ R y x) := by
  obtain ⟨T, t, j⟩ := h
  have e : T () (some y) ↔ A y := by simpa using defined t () y
  exact ⟨⟨fun ⟨d,k⟩ => e.mp (j.1.2.1 _ d k),fun a => j.1.1 y (e.mpr a)⟩,
    fun x => (defined j y x).trans (and_congr_left' e)⟩

/-- The nonreader test is emptiness of a defined dependency cell.
A reader might also occur in a dummy row. -/
theorem observation {J : Y → Option X → Prop} (h : run A R J) (B : Y → X → Prop) :
    ((∃ y, (∃ d, J y d) ∧ ¬ ∃ x, J y (some x)) ∧
      (∃ y x, J y (some x) ∧ B y x) ∧ ∀ y x, J y (some x) → B y x) ↔
    ((∃ y, A y ∧ ¬ ∃ x, R y x) ∧
      (∃ y x, (A y ∧ R y x) ∧ B y x) ∧ ∀ y x, A y ∧ R y x → B y x) := by
  have rows := fun y => (complete A R h y).1
  have pairs := fun y => (complete A R h y).2
  simp only [rows, pairs]
  refine and_congr ?_ Iff.rfl
  constructor
  · rintro ⟨y,a,n⟩
    exact ⟨y,a,fun ⟨x,r⟩ => n ⟨x,a,r⟩⟩
  · rintro ⟨y,a,n⟩
    exact ⟨y,a,fun ⟨x,_,r⟩ => n ⟨x,r⟩⟩

end Plural

section Choice
/- A row has world w i and a fresh x. R and B are bivalent row-local
tests after binding. For value-preserving descent take incomparable inputs.
The left arm tests absence, the right arm tests a reported pair. -/
variable (w : I → W) (R B : I → X → Prop)

def reader (i : I) := ∃ x, R i x
def hit (S : I → Prop) := ∃ i x, S i ∧ R i x ∧ B i x
def emptyWorld (S : I → Prop) :=
  ∃ i, S i ∧ ∀ j, S j → w j = w i → ¬ reader R j
def emptyRow (S : I → Prop) := ∃ i, S i ∧ ¬ reader R i
def printed (S : I → Prop) := emptyWorld w R S ∧ hit R B S
def repaired (S : I → Prop) := emptyRow R S ∧ hit R B S
def mixed := ∃ i j, w j = w i ∧ ¬ reader R i ∧ reader R j

theorem inclusion (S : I → Prop) : printed w R B S → repaired R B S := by
  rintro ⟨⟨i,s,n⟩,h⟩
  exact ⟨⟨i,s,n i s rfl⟩,h⟩

/-- Under value-preserving descent on incomparable parents, every
negative pair must originate in the row it supports. Thus epistemic
negative coverage conflicts with neither positive gate. -/
theorem safe (S : I → Prop) (h : repaired R B S)
    (covers : ∀ i, S i → ∃ x, R i x ∧ ¬ B i x) : False := by
  obtain ⟨⟨i,s,n⟩,_⟩ := h
  obtain ⟨x,r,_⟩ := covers i s
  exact n ⟨x,r⟩

/-- Any failure has a subcontext witness of at most three rows. -/
theorem small (i j k : I) (x : X) (same : w j = w i)
    (n : ¬ reader R i) (r : reader R j) (t : R k x) (b : B k x) :
    let S := fun p => p = i ∨ p = j ∨ p = k
    repaired R B S ∧ ¬ printed w R B S := by
  intro S
  refine ⟨⟨⟨i,.inl rfl,n⟩, k,x,.inr (.inr rfl),t,b⟩, ?_⟩
  rintro ⟨⟨p,h,f⟩,_⟩
  rcases h with e|e|e
  · subst p
    exact f j (.inr (.inl rfl)) same r
  · subst p
    exact f j (.inr (.inl rfl)) rfl r
  · subst p
    exact f k (.inr (.inr rfl)) rfl ⟨x,t⟩

/-- Exact largest semantic class for this template and all subcontexts.
No finiteness assumption. The vacuous alternative is explicit. -/
theorem maximal :
    (∀ S, printed w R B S ↔ repaired R B S) ↔
      (¬ mixed w R ∨ ¬ hit R B (fun _ => True)) := by
  classical
  constructor
  · intro h
    apply Classical.or_iff_not_imp_left.mpr
    intro m t
    obtain ⟨i,j,e,n,r⟩ := Classical.byContradiction m
    obtain ⟨k,x,_,a,b⟩ := t
    have d := small w R B i j k x e n r a b
    exact d.2 ((h _).mpr d.1)
  · intro h S
    refine ⟨inclusion w R B S, ?_⟩
    rintro ⟨⟨i,s,n⟩, t⟩
    refine ⟨⟨i,s,?_⟩,t⟩
    intro j u e r
    rcases h with m|m
    · exact m ⟨i,j,e,n,r⟩
    · obtain ⟨k,x,_,a,b⟩ := t
      exact m ⟨k,x,trivial,a,b⟩

theorem uniform :
    (∀ C : I → X → Prop, ∀ S, printed w R C S ↔ repaired R C S) ↔
      ¬ mixed w R := by
  constructor
  · intro h m
    obtain ⟨i,j,_,_,x,r⟩ := id m
    exact ((maximal w R (fun _ _ => True)).mp (h _)).elim
      (fun a => a m) (fun b => b ⟨j,x,trivial,r,trivial⟩)
  · exact fun h C => (maximal w R C).mpr (.inl h)

/-- For (132) with a total restrictor test and strict continuation,
the negative arms arise from nonreaders and from bad reading pairs.
Take one original assignment per world. -/
def bad (i : I) := ∃ x, R i x ∧ ¬ B i x
def gated (S : I → Prop) (i : I) :=
  emptyRow R S ∧ (∃ j, S j ∧ bad R B j) ∧ (¬ reader R i ∨ bad R B i)

/-- A positive reading pair, a nonreader and local negative coverage
are necessary and sufficient for conflict. The hit forces the second
negative arm at its own row. -/
theorem gate_iff (S : I → Prop) :
    clash S (fun i => ∃ x, R i x ∧ B i x) (gated R B S) ↔
      hit R B S ∧ emptyRow R S ∧ ∀ i, S i → ¬ reader R i ∨ bad R B i := by
  constructor
  · rintro ⟨i,s,⟨j,t,x,r,b⟩,n⟩
    exact ⟨⟨j,x,t,r,b⟩,(n i s).1,fun k u => (n k u).2.2⟩
  · rintro ⟨⟨j,x,t,r,b⟩,a,c⟩
    have d := (c j t).resolve_left (fun f => f ⟨x,r⟩)
    exact ⟨j,t,⟨j,t,x,r,b⟩,fun i s => ⟨a,⟨j,t,d⟩,c i s⟩⟩

theorem gate_lower (S : I → Prop)
    (h : clash S (fun i => ∃ x, R i x ∧ B i x) (gated R B S)) :
    ∃ i j x y, S i ∧ S j ∧ i ≠ j ∧ x ≠ y ∧ R i x ∧ B i x ∧ R i y ∧ ¬ B i y := by
  obtain ⟨⟨i,x,t,r,b⟩,⟨j,u,n⟩,c⟩ := (gate_iff R B S).mp h
  obtain ⟨y,d,e⟩ := (c i t).resolve_left (fun f => f ⟨x,r⟩)
  exact ⟨i,j,x,y,t,u,fun h => n ⟨x,h ▸ r⟩,fun h => e (h ▸ b),r,b,d,e⟩

theorem gate_two :
    let r : Bool → Bool → Prop := fun i _ => i = true
    let b : Bool → Bool → Prop := fun _ x => x = true
    clash (fun _ => True) (fun i => ∃ x, r i x ∧ b i x) (gated r b (fun _ => True)) := by
  intro r b
  apply (gate_iff r b _).mpr
  refine ⟨⟨true,true,trivial,rfl,rfl⟩,⟨false,trivial,?_⟩,?_⟩
  · rintro ⟨_,h⟩
    exact Bool.false_ne_true h
  · intro i _
    cases i
    · exact .inl (fun ⟨_,h⟩ => Bool.false_ne_true h)
    · exact .inr ⟨false,rfl,Bool.false_ne_true⟩

/-- If descent forgets old values on a uniform domain, any bad reading
pair at the same world is a negative descendant. -/
def domainCovers (S : I → Prop) :=
  ∀ i, S i → ∃ j, S j ∧ w j = w i ∧ bad R B j

theorem printed_safe (S : I → Prop) (h : printed w R B S)
    (n : domainCovers w R B S) : False := by
  obtain ⟨⟨i,s,e⟩,_⟩ := h
  obtain ⟨j,t,d,x,r,_⟩ := n i s
  exact e j t d ⟨x,r⟩

/-- Under domain-only subsistence, local denial at the existential
still uses the value-preserving guard. A single mixed world suffices. -/
theorem domain_example :
    let r : Bool → Bool → Prop := fun i _ => i = true
    let b : Bool → Bool → Prop := fun _ x => x = true
    let s := fun _ : Bool => True
    repaired r b s ∧ domainCovers (fun _ => ()) r b s := by
  intro r b s
  exact ⟨⟨⟨false,trivial,fun ⟨_,h⟩ => Bool.false_ne_true h⟩,true,true,trivial,rfl,rfl⟩,
    fun _ _ => ⟨true,trivial,rfl,false,rfl,Bool.false_ne_true⟩⟩

/-- The three-row bound is tight. Two inputs share one world, but
only the third has a successful report. -/
theorem tight :
    let w : Option Bool → Bool := Option.isSome
    let r : Option Bool → Unit → Prop := fun i _ => i ≠ some false
    let b : Option Bool → Unit → Prop := fun i _ => i = none
    (repaired r b (fun _ => True) ∧ ¬ printed w r b (fun _ => True)) ∧
    ∀ S, repaired r b S → ¬ printed w r b S → ∀ i, S i := by
  intro w r b
  constructor
  · have h := small w r b (some false) (some true) none () rfl
      (fun ⟨_,f⟩ => f rfl) ⟨(),by decide⟩ (by decide) rfl
    have e : (fun p : Option Bool => p = some false ∨ p = some true ∨ p = none) =
        (fun _ => True) := by
      funext p
      cases p with
      | none => simp
      | some v => cases v <;> simp
    rw [e] at h
    exact h
  · rintro S ⟨⟨i,s,n⟩,h⟩ no
    have f : i = some false := Classical.byContradiction fun d => n ⟨(),d⟩
    subst i
    have z : S none := by
      obtain ⟨j,_,t,_,e⟩ := h
      exact (show j = none from e) ▸ t
    have t : S (some true) := by
      apply Classical.byContradiction
      intro a
      refine no ⟨⟨some false,s,?_⟩,h⟩
      intro j u g
      cases j with
      | none => cases g
      | some v =>
        cases v
        · exact n
        · exact False.elim (a u)
    intro j
    cases j with
    | none => exact z
    | some v => cases v <;> assumption

end Choice
end Elliott2023.Reach.Fibers
