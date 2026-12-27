import Research.Quotient

namespace Elliott2023.Reach.Fold
open Classical
noncomputable section

def Sig (L : Nat) : Nat → Type
  | 0 => Unit
  | n+1 => Fin L × (Sig L n → Prop)

structure Forest (I : Type) (h L : Nat) where
  d : I → Nat
  par : I → I
  lab : I → Fin L
  bound : ∀ i, d i < h
  root : ∀ i, d i = 0 → par i = i
  step : ∀ i, d i ≠ 0 → d (par i) + 1 = d i

variable {I : Type} {h L : Nat} (T : Forest I h L)

def sig : (n : Nat) → I → Sig L n
  | 0,_ => ()
  | n+1,i => (T.lab i,fun a => ∃ j, T.d j ≠ 0 ∧ T.par j = i ∧ sig n j = a)

abbrev Key (h L : Nat) := (k : Fin h) × Sig L (h-k.val)

def key (i : I) : Key h L := ⟨⟨T.d i,T.bound i⟩,sig T (h-T.d i) i⟩

theorem depth {i j : I} (e : key T i = key T j) : T.d i = T.d j :=
  congrArg (fun z : Key h L => z.1.val) e

theorem unpack {i j : I} (e : key T i = key T j) (n) (hn : h-T.d i = n) :
    sig T n i = sig T n j := by
  have a := depth T e
  unfold key at e
  obtain ⟨_,u⟩ := Sigma.mk.inj e
  change HEq (sig T (h-T.d i) i) (sig T (h-T.d j) j) at u
  rw [← a,hn] at u
  exact eq_of_heq u

theorem labels {i j : I} (e : key T i = key T j) : T.lab i = T.lab j := by
  have := T.bound i
  have t := unpack T e (h-T.d i-1+1) (by omega)
  simp only [sig] at t
  exact congrArg Prod.fst t

theorem child {i j x : I} (e : key T i = key T j) (t : T.d x ≠ 0) (p : T.par x = i) :
    ∃ y, T.par y = j ∧ key T y = key T x := by
  have a := T.step x t
  rw [p] at a
  have b := depth T e
  have z := T.bound x
  have u := unpack T e (h-T.d x+1) (by omega)
  simp only [sig] at u
  have v := congrFun (congrArg Prod.snd u) (sig T (h-T.d x) x)
  obtain ⟨y,c,r,k⟩ := (Eq.mp v ⟨x,t,p,rfl⟩)
  have f := T.step y c
  rw [r] at f
  have w : T.d y = T.d x := by omega
  refine ⟨y,r,?_⟩
  apply Sigma.ext
  · exact Fin.ext w
  · change HEq (sig T (h-T.d y) y) (sig T (h-T.d x) x)
    rw [w,k]

def constraint (p : Option I) (a : Key h L) (j : I) :=
  key T j = a ∧ ∀ i, p = some i → T.par j = i

def choose [Nonempty I] (p : Option I) (a : Key h L) : I :=
  if e : ∃ j, constraint T p a j then Classical.choose e else Classical.choice ‹Nonempty I›

variable [Nonempty I]
def rep (i : I) : I :=
  if _t : T.d i = 0 then choose T none (key T i)
  else choose T (some (rep (T.par i))) (key T i)
termination_by T.d i
decreasing_by have := T.step i _t; omega

theorem spec (i : I) : key T (rep T i) = key T i ∧ T.par (rep T i) = rep T (T.par i) := by
  have ok (p a) (e : ∃ j, constraint T p a j) : constraint T p a (choose T p a) := by
    unfold choose
    rw [dite_eq_left e]
    exact Classical.choose_spec e
  by_cases t : T.d i = 0
  · have u : key T (rep T i) = key T i := by
      rw [rep,dite_eq_left t]
      exact (ok _ _ ⟨i,rfl,by simp⟩).1
    exact ⟨u,by rw [T.root i t,T.root _ ((depth T u).trans t)]⟩
  · obtain ⟨y,p,k⟩ := child T (spec (T.par i)).1.symm t rfl
    have u := ok (some (rep T (T.par i))) (key T i) ⟨y,k,by simpa using p⟩
    rw [rep,dite_eq_right t]
    exact ⟨u.1,u.2 _ rfl⟩
termination_by T.d i
decreasing_by have := T.step i t; omega

def anc (p : I → I) : Nat → I → I
  | 0,i => i
  | n+1,i => p (anc p n i)

theorem commute (i : I) (n : Nat) : rep T (anc T.par n i) = anc T.par n (rep T i) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [anc,anc,← (spec T _).2,ih]

theorem liftPath (i x : I) (n : Nat) (e : anc T.par n (rep T x) = rep T i) :
    ∃ y, anc T.par n y = i ∧ rep T y = rep T x := by
  induction n generalizing x with
  | zero => exact ⟨i,rfl,e.symm⟩
  | succ n ih =>
    have step (z : I) : anc T.par (n+1) z = anc T.par n (T.par z) := by
      clear e ih
      induction n with
      | zero => rfl
      | succ m a => exact congrArg T.par a
    rw [step,(spec T x).2] at e
    obtain ⟨z,b,c⟩ := ih _ e
    by_cases t : T.d x = 0
    · rw [T.root _ t] at c
      have d := depth T (((spec T z).1.symm.trans (congrArg (key T) c)).trans (spec T x).1)
      exact ⟨z,by rw [step,T.root z (d.trans t),b],c⟩
    · have a := ((spec T (T.par x)).1.symm.trans (congrArg (key T) c.symm)).trans (spec T z).1
      obtain ⟨y,p,k⟩ := child T a t rfl
      refine ⟨y,by rw [step,p,b],?_⟩
      have r : T.d y ≠ 0 := (depth T k).symm ▸ t
      conv => lhs; rw [rep]
      conv => rhs; rw [rep]
      rw [dite_eq_right r,dite_eq_right t,p,c,k]

open Elliott2023.Reach.Quotient

/-- Edges point from descendant to ancestor. The opposite direction
is available via the down modality. -/
def edge (E : Fin L → Nat → Prop) (i j : I) :=
  ∃ n, j = anc T.par n i ∧ E (T.lab i) n

def frame (C : Nat → Fin L → Prop) (E : Fin L → Nat → Prop) : Frame I :=
  ⟨edge T E,fun k i => C k (T.lab i)⟩

abbrev Kept := {i : I // ∃ j, rep T j = i}
def proj (i : I) : Kept T := ⟨rep T i,i,rfl⟩
def small (C : Nat → Fin L → Prop) (E : Fin L → Nat → Prop) : Frame (Kept T) :=
  ⟨fun i j => edge T E i.val j.val,fun k i => C k (T.lab i.val)⟩

theorem morphism (C : Nat → Fin L → Prop) (E : Fin L → Nat → Prop) :
    MapOK (frame T C E) (small T C E) (proj T) := by
  constructor
  · rintro ⟨_,i,rfl⟩
    exact ⟨i,rfl⟩
  · intro i k
    change C k (T.lab i) ↔ C k (T.lab (rep T i))
    rw [labels T (spec T i).1]
  · rintro i _ ⟨n,rfl,z⟩
    exact ⟨n,commute T i n,by change E (T.lab (rep T i)) n; rw [labels T (spec T i).1]; exact z⟩
  · rintro i y ⟨n,a,z⟩
    refine ⟨anc T.par n i,⟨n,rfl,?_⟩,Subtype.ext ((commute T i n).trans a.symm)⟩
    change E (T.lab (rep T i)) n at z
    rwa [labels T (spec T i).1] at z
  · rintro i ⟨_,x,rfl⟩ ⟨n,a,z⟩
    obtain ⟨y,e,b⟩ := liftPath T i x n a.symm
    refine ⟨y,⟨n,e.symm,?_⟩,Subtype.ext b⟩
    change E (T.lab (rep T x)) n at z
    rwa [← b,labels T (spec T y).1] at z

theorem compress (C : Nat → Fin L → Prop) (E : Fin L → Nat → Prop) (q : Query) (i : I) :
    eval (frame T C E) q i ↔ eval (small T C E) q (proj T i) :=
  invariant _ _ _ (morphism T C E) q i

def path : Nat → I → List (Key h L)
  | 0,_ => []
  | n+1,i => key T i :: path n (T.par i)

theorem pathBound (n : Nat) (i j : I) (b : T.d i < n)
    (e : path T n i = path T n j) : rep T i = rep T j := by
  induction n generalizing i j with
  | zero => omega
  | succ n ih =>
    simp only [path,List.cons.injEq] at e
    have d := depth T e.1
    conv => lhs; rw [rep]
    conv => rhs; rw [rep]
    by_cases t : T.d i = 0
    · rw [dite_eq_left t,dite_eq_left (d.symm.trans t),e.1]
    · have r := T.step i t
      rw [dite_eq_right t,dite_eq_right (by omega),ih _ _ (by omega) e.2,e.1]

theorem injection : ∃ f : Kept T → List (Key h L),
    (∀ i, (f i).length = h) ∧ ∀ i j, f i = f j → i = j := by
  let src := fun i : Kept T => Classical.choose i.property
  have eq (i : Kept T) : rep T (src i) = i.val := Classical.choose_spec i.property
  refine ⟨fun i => path T h (src i),?_,?_⟩
  · have size (n) (x : I) : (path T n x).length = n := by
      induction n generalizing x with
      | zero => rfl
      | succ _ ih => simp [path,ih]
    exact fun i => size h (src i)
  · intro i j e
    exact Subtype.ext ((eq i).symm.trans ((pathBound T h _ _ (T.bound _) e).trans (eq j)))

def oriented {X : Type} (A B : Frame X) : Frame X :=
  ⟨fun i j => A.rel i j ∨ B.rel j i,A.color⟩

theorem general (C : Nat → Fin L → Prop) (E D : Fin L → Nat → Prop)
    (q : Query) (i : I) :
    eval (oriented (frame T C E) (frame T C D)) q i ↔
    eval (oriented (small T C E) (small T C D)) q (proj T i) := by
  have a := morphism T C E
  have b := morphism T C D
  apply invariant _ _ (proj T)
  refine ⟨a.onto,a.labels,?_,?_,?_⟩
  · intro j k
    exact Or.imp (a.forth j k) (b.forth k j)
  · rintro j k (u|u)
    · obtain ⟨x,v,w⟩ := a.up j k u
      exact ⟨x,.inl v,w⟩
    · obtain ⟨x,v,w⟩ := b.down j k u
      exact ⟨x,.inr v,w⟩
  · rintro j k (u|u)
    · obtain ⟨x,v,w⟩ := a.down j k u
      exact ⟨x,.inl v,w⟩
    · obtain ⟨x,v,w⟩ := b.up j k u
      exact ⟨x,.inr v,w⟩

end
end Elliott2023.Reach.Fold
