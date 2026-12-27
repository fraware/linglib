import Research.Joint

open DynamicSemantics BilateralUpdate
namespace Elliott2023.Reach.Prefix
open Joint

variable {W V : Type} [DecidableEq V]
abbrev Point (W V : Type) := Pt W V Bool

def unique (s : Set (Point W V)) :=
  ∀ p ∈ s, ∀ q ∈ s, ∀ r : Point W V, p ≤ r → q ≤ r → p = q

def realizes (s : Set (Point W V)) (a : Set (Point W V)) (P : Point W V → Prop) :=
  (∀ q ∈ a, ∃ p ∈ s, p ≤ q) ∧ (∀ p ∈ s, (∃ q ∈ a, p ≤ q) ↔ P p)

def correct (s : Set (Point W V)) (m : Model W V Bool) (P : Point W V → Prop) :=
  ∀ t ⊆ s, realizes t (m.run.positive t) P ∧ realizes t (m.run.negative t) (fun p => ¬ P p)

variable {s : Set (Point W V)} {m : Model W V Bool} {P : Point W V → Prop}

omit [DecidableEq V] in
theorem swap (h : correct s m P) : correct s (deny m) (fun p => ¬ P p) := by
  intro t u
  exact ⟨(h t u).2,(h t u).1.1,fun p a => ((h t u).1.2 p a).trans not_not.symm⟩

theorem extend (x : V) (hs : unique s) (fresh : State.Novel s x) :
    unique (State.randomAssign s x) := by
  rintro _ ⟨p,h,a,rfl⟩ _ ⟨q,k,b,rfl⟩ r u v
  have e := hs p h q k r ((Possibility.le_update_of_notMem (fresh p h) _).trans u)
    ((Possibility.le_update_of_notMem (fresh q k) _).trans v)
  have z := Part.mem_unique ((Possibility.le_def.mp u).2 x a (by simp))
    ((Possibility.le_def.mp v).2 x b (by simp))
  rw [e,z]

theorem quantify (x : V) (hs : unique s) (fresh : State.Novel s x)
    (h : correct (State.randomAssign s x) m P) :
    correct s (introduce x m) (fun p => ∃ a : Bool, P (p.update x (.some a))) := by
  let A := fun p : Point W V => ∃ a : Bool, P (p.update x (.some a))
  have lift (t : Set (Point W V)) (u : t ⊆ s) :
      State.randomAssign t x ⊆ State.randomAssign s x := by
    rintro _ ⟨p,a,b,rfl⟩
    exact ⟨p,u a,b,rfl⟩
  have pos (t : Set (Point W V)) (u : t ⊆ s) :
      realizes t (m.run.positive (State.randomAssign t x)) A := by
    have y := (h _ (lift t u)).1
    constructor
    · intro q b
      obtain ⟨_,⟨p,a,d,rfl⟩,k⟩ := y.1 q b
      exact ⟨p,a,(Possibility.le_update_of_notMem (fresh p (u a)) _).trans k⟩
    · intro p a
      constructor
      · rintro ⟨q,b,k⟩
        obtain ⟨_,⟨i,c,d,rfl⟩,l⟩ := y.1 q b
        have e := hs p (u a) i (u c) q k
          ((Possibility.le_update_of_notMem (fresh i (u c)) _).trans l)
        subst i
        exact ⟨d,(y.2 _ ⟨p,c,d,rfl⟩).mp ⟨q,b,l⟩⟩
      · rintro ⟨d,z⟩
        obtain ⟨q,b,k⟩ := (y.2 _ ⟨p,a,d,rfl⟩).mpr z
        exact ⟨q,b,(Possibility.le_update_of_notMem (fresh p (u a)) _).trans k⟩
  intro t u
  have no (p : Point W V) (a : p ∈ t) :
      p ∈ (introduce x m).run.negative t ↔ ¬ A p := by
    have j : ({p} : Set (Point W V)) ⊆ s := Set.singleton_subset_iff.mpr (u a)
    have b := pos {p} j
    constructor
    · intro r z
      obtain ⟨q,v,_⟩ := (b.2 p rfl).mpr z
      exact (Set.Nonempty.ne_empty ⟨q,v⟩) r.1.2.1
    · intro z
      have empty : m.run.positive (State.randomAssign ({p} : Set (Point W V)) x) = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        intro q v
        obtain ⟨i,rfl,l⟩ := b.1 q v
        exact z ((b.2 _ rfl).mp ⟨q,v,l⟩)
      obtain ⟨q,v,_⟩ := ((h _ (lift {p} j)).2.2 _ ⟨p,rfl,false,rfl⟩).mpr
        (fun w => z ⟨false,w⟩)
      refine ⟨⟨a,empty,q,v⟩,fun l => z (((pos t u).2 p a).mp ⟨p,l,le_rfl⟩),?_⟩
      intro i c k r e l
      have eq := hs i (u c) p (u a) p k le_rfl
      subst i
      exact z (((pos t u).2 p a).mp ⟨r,e,l⟩)
  refine ⟨pos t u,fun p b => ⟨p,b.1.1,le_rfl⟩,?_⟩
  intro p a
  constructor
  · rintro ⟨q,b,k⟩
    have eq := hs p (u a) q (u b.1.1) q k le_rfl
    subst q
    exact (no p a).mp b
  · exact fun z => ⟨p,(no p a).mpr z,le_rfl⟩

inductive Game (V : Type) where
  | matrix
  | neg (g : Game V)
  | bind (x : V) (g : Game V)

def eval (P : Point W V → Prop) : Game V → Point W V → Prop
  | .matrix,p => P p
  | .neg g,p => ¬ eval P g p
  | .bind x g,p => ∃ a : Bool, eval P g (p.update x (.some a))

noncomputable def compile (m : Model W V Bool) : Game V → Model W V Bool
  | .matrix => m
  | .neg g => deny (compile m g)
  | .bind x g => introduce x (compile m g)

def ready (m : Model W V Bool) (P : Point W V → Prop) :
    Game V → Set (Point W V) → Prop
  | .matrix,t => correct t m P
  | .neg g,t => ready m P g t
  | .bind x g,t => State.Novel t x ∧ ready m P g (State.randomAssign t x)

theorem sound (g : Game V) (hs : unique s) (ok : ready m P g s) :
    correct s (compile m g) (eval P g) := by
  induction g generalizing s with
  | matrix => exact ok
  | neg g ih => exact swap (ih hs ok)
  | bind x g ih => exact quantify x hs ok.1 (ih (extend x hs ok.1) ok.2)

end Elliott2023.Reach.Prefix
