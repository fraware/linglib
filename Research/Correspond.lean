import Research.Girth

open DynamicSemantics BilateralUpdate
namespace Elliott2023.Reach.Correspond
open Cycle Rebind
abbrev Point := Joint.Pt Unit Bool Nat
abbrev Op := BilateralUpdate Unit Bool Nat

noncomputable section

def row (x y : Nat) : Point := ⟨(), fun b => .some (if b then y else x)⟩
def enc (s : Team) : Set Point := {p | ∃ x y, s x y ∧ p = row x y}

theorem order (x y i j : Nat) : row x y ≤ row i j ↔ x = i ∧ y = j := by
  constructor
  · intro h
    have a := (Possibility.le_def.mp h).2 false x (by simp [row])
    have b := (Possibility.le_def.mp h).2 true y (by simp [row])
    simpa [row] using And.intro a b
  · rintro ⟨rfl,rfl⟩
    exact le_rfl

theorem member (s : Team) (x y) : row x y ∈ enc s ↔ s x y := by
  constructor
  · rintro ⟨i,j,h,e⟩
    obtain ⟨rfl,rfl⟩ := (order _ _ _ _).mp e.le
    exact h
  · exact fun h => ⟨x,y,h,rfl⟩

theorem subsists (s : Team) (x y) : row x y ∈ lowerClosure (enc s) ↔ s x y := by
  simp only [mem_lowerClosure,enc,Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_,⟨i,j,t,rfl⟩,h⟩
    obtain ⟨rfl,rfl⟩ := (order _ _ _ _).mp h
    exact t
  · exact fun h => ⟨_,⟨x,y,h,rfl⟩,le_rfl⟩

theorem restrictEq (s t : Team) (P : Point → Prop)
    (h : ∀ x y, (s x y ∧ P (row x y)) ↔ t x y) :
    {p ∈ enc s | P p} = enc t := by
  ext p
  constructor
  · rintro ⟨⟨x,y,k,rfl⟩,a⟩
    exact (member _ _ _).mpr ((h x y).mp ⟨k,a⟩)
  · rintro ⟨x,y,k,rfl⟩
    obtain ⟨a,b⟩ := (h x y).mpr k
    exact ⟨(member _ _ _).mpr a,b⟩

structure Sim (a : Sign) (f : Op) : Prop where
  pos : ∀ s, f.positive (enc s) = enc (a.yes s)
  neg : ∀ s, f.negative (enc s) = enc (a.no s)

variable {a b : Sign} {f g : Op}

theorem unknown (h : Sim a f) (s) : f.unknownUpdate (enc s) = enc (fail a s) := by
  unfold unknownUpdate
  rw [h.pos,h.neg]
  apply restrictEq
  intro x y
  simp only [subsists,fail]

theorem swap (h : Sim a f) : Sim (flip a) (~f) := ⟨h.neg,h.pos⟩

def same : Op := pred2 (fun x y _ => x = y) false true

theorem equality : Sim Rebind.eq same := by
  constructor
  · intro s
    ext p
    rw [same,mem_positive_pred2]
    constructor
    · rintro ⟨⟨x,y,t,rfl⟩,k⟩
      exact (member _ _ _).mpr ⟨t,by simpa [row] using k⟩
    · rintro ⟨x,y,⟨t,k⟩,rfl⟩
      exact ⟨(member _ _ _).mpr t,by simpa [row] using k⟩
  · intro s
    ext p
    rw [same,mem_negative_pred2]
    constructor
    · rintro ⟨⟨x,y,t,rfl⟩,k⟩
      exact (member _ _ _).mpr ⟨t,by simpa [row] using k⟩
    · rintro ⟨x,y,⟨t,k⟩,rfl⟩
      exact ⟨(member _ _ _).mpr t,by simpa [row] using k⟩

def reset (i : Bool) : Op := exists_ i (atom (fun _ => True))

theorem assign (i : Bool) : Sim (random (if i then resetY else resetX)) (reset i) := by
  have x (u v d) : (row u v).update false (.some d) = row d v := by
    refine Possibility.ext ?_ ?_
    · rfl
    funext j
    cases j <;> simp [row]
  have y (u v d) : (row u v).update true (.some d) = row u d := by
    refine Possibility.ext ?_ ?_
    · rfl
    funext j
    cases j <;> simp [row]
  constructor
  · intro s
    ext p
    simp only [reset,exists_,mem_positive_atom,and_true,random]
    constructor
    · rintro ⟨_,⟨u,v,t,rfl⟩,d,rfl⟩
      cases i
      · rw [x]; exact (member _ _ _).mpr ⟨u,t⟩
      · rw [y]; exact (member _ _ _).mpr ⟨v,t⟩
    · cases i
      · rintro ⟨u,v,⟨j,t⟩,rfl⟩
        exact ⟨_,⟨j,v,t,rfl⟩,u,(x j v u).symm⟩
      · rintro ⟨u,v,⟨j,t⟩,rfl⟩
        exact ⟨_,⟨u,j,t,rfl⟩,v,(y u j v).symm⟩
  · intro s
    ext p
    simp [reset,exists_,mem_lowerClosure,random,enc]

theorem cells (f g : Op) (s) (p) :
    p ∈ (f ⊙ g).negative s ↔
      p ∈ g.positive (f.negative s) ∨ p ∈ g.negative (f.negative s) ∨
      p ∈ g.unknownUpdate (f.negative s) ∨ p ∈ g.negative (f.positive s) ∨
      p ∈ g.negative (f.unknownUpdate s) := by
  rw [conj,mem_negative_lift]
  constructor
  · rintro ⟨i,j,t,k⟩
    cases i <;> cases j <;> first | contradiction | simp only [update] at k; tauto
  · rintro (t|t|t|t|t)
    exacts [⟨.false,.true,rfl,t⟩,⟨.false,.false,rfl,t⟩,⟨.false,.undefined,rfl,t⟩,
      ⟨.true,.false,rfl,t⟩,⟨.undefined,.false,rfl,t⟩]

theorem compose (h : Sim a f) (k : Sim b g) : Sim (seq a b) (f ⊙ g) := by
  constructor
  · intro s
    rw [positive_conj,h.pos,k.pos]
    rfl
  · intro s
    ext p
    rw [cells,h.neg,h.pos,unknown h,k.pos,k.neg,k.neg,k.neg,unknown k]
    simp only [enc,seq,Set.mem_ofPred_eq,or_and_right,exists_or]

/-- Unguarded possibility on the native carrier. -/
def modal (f : Op) : Op :=
  ⟨fun s => {p ∈ s | (f.positive s).Nonempty},
   fun s => {p ∈ s | ∀ q ∈ s, q ∈ lowerClosure (f.negative s)}⟩

theorem possibility (h : Sim a f) : Sim (diamond a) (modal f) := by
  constructor
  · intro s
    simp only [modal,h.pos]
    apply restrictEq
    intro x y
    apply and_congr_right
    intro _
    exact ⟨fun ⟨_,i,j,t,_⟩ => ⟨i,j,t⟩,fun ⟨i,j,t⟩ => ⟨_,i,j,t,rfl⟩⟩
  · intro s
    simp only [modal,h.neg]
    apply restrictEq
    intro x y
    apply and_congr_right
    intro _
    constructor
    · exact fun k i j t => (subsists _ _ _).mp (k _ ((member _ _ _).mpr t))
    · rintro k _ ⟨i,j,t,rfl⟩
      exact (subsists _ _ _).mpr (k i j t)

def box (f : Op) := ~(modal (~f))
def Q := same ⊙ reset true
def U := (~same) ⊙ reset false
def H := (box Q ⊙ box U) ⊙ modal (~Q)

theorem native : Sim formula H := by
  have l : Sim q Q := compose equality (assign true)
  have r : Sim u U := compose (swap equality) (assign false)
  exact compose (compose (swap (possibility (swap l))) (swap (possibility (swap r))))
    (possibility (swap l))

open Girth

theorem native_wins (s : Rows) : (H.positive (enc (rel s))).Nonempty ↔ wins s := by
  rw [native.pos]
  exact ⟨fun ⟨_,i,j,t,_⟩ => ⟨i,j,t⟩,fun ⟨i,j,t⟩ => ⟨_,i,j,t,rfl⟩⟩

theorem all_subsets (s : Rows) (u : Set Point) (h : u ⊆ enc (rel s)) :
    ∃ t ⊆ s, u = enc (rel t) := by
  classical
  refine ⟨s.filter (fun z => row z.1 z.2 ∈ u),Finset.filter_subset _ _,?_⟩
  ext p
  constructor
  · intro a
    obtain ⟨x,y,t,rfl⟩ := h a
    exact ⟨x,y,Finset.mem_filter.mpr ⟨t,a⟩,rfl⟩
  · rintro ⟨x,y,t,rfl⟩
    exact (Finset.mem_filter.mp t).2

theorem native_budget (s : Rows) (b : Nat) :
    (∃ t ⊆ s, (H.positive (enc (rel t))).Nonempty ∧ t.card ≤ b) ↔
      ∃ v f, circuit s v f ∧ 2 * v.card ≤ b := by
  simp only [native_wins,exact_budget]
end
end Elliott2023.Reach.Correspond
