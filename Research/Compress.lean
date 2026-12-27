import Research.Stars
import Research.Quotient
namespace Elliott2023.Reach.Compress
open Classical Elliott2023.Reach.Quotient
noncomputable section

variable {I L : Type} [PartialOrder I]

def star (I : Type) [PartialOrder I] := ∀ a b c : I, a < c → b < c → a = b

theorem binary {W V E : Type} [DecidableEq V] (x : V)
    (s : Set (Joint.Pt W V E)) (sep : Stars.separated s) (lo hi e : Part E)
    (two : ∀ p ∈ s, p.assignment x = lo ∨ p.assignment x = hi) :
    star ↥((fun p => p.update x e) '' s) := by
  rintro ⟨_,p,u,rfl⟩ ⟨_,q,v,rfl⟩ ⟨_,r,w,rfl⟩ a b
  have move (y z : Joint.Pt W V E) (t : y.update x e < z.update x e) :
      Stars.erase x y < Stars.erase x z := by
    rw [lt_iff_le_not_ge,← Stars.reset_order x y z e,← Stars.reset_order x z y e]
    exact lt_iff_le_not_ge.mp t
  exact Subtype.ext (congrArg (fun y : Joint.Pt W V E => y.update x e)
    (Stars.star x sep lo hi two u v w (move p r a) (move q r b)))

def root (i : I) := if h : ∃ j, j < i then choose h else i

theorem below (i : I) : root i ≤ i := by
  unfold root; split
  · exact (choose_spec ‹∃ j, j < i›).le
  · exact le_rfl

variable (h : star I)
include h
theorem unique {i j : I} (e : i < j) : root j = i := by
  have t : ∃ a, a < j := ⟨i,e⟩
  rw [root,dite_eq_left t]
  exact h _ _ _ (choose_spec t) e

theorem low {i j : I} (e : i < j) : root i = i := by
  by_contra v
  have t := lt_of_le_of_ne (below i) v
  exact v (h _ _ _ (t.trans e) e)

theorem fixed (i : I) : root (root i) = root i := by
  rcases (below i).eq_or_lt with e|e
  · rw [e]; exact e
  · exact low h e

variable (lab : I → L)
omit h in
def children (a : I) : Set L := {l | ∃ b, a < b ∧ lab b = l}
omit h in
def shape (a : I) := (lab a,if ∃ b, a < b ∧ lab b ≠ lab a then children lab a else ∅)
omit h in
def mark (i : I) :=
  if root i = i ∨ (shape lab (root i)).2 = ∅ then none else some (lab i)
omit h in
def code (i : I) := (shape lab (root i), mark lab i)

omit h in
theorem blank (i : I) (m : mark lab i = none) : lab i = lab (root i) := by
  by_contra v
  have t := lt_of_le_of_ne (below i) (fun e => v (congrArg lab e.symm))
  have a : ∃ b, root i < b ∧ lab b ≠ lab (root i) := ⟨i,t,v⟩
  have b : children lab (root i) ≠ ∅ := Set.ne_empty_iff_nonempty.mpr ⟨_,i,t,rfl⟩
  simp [mark,t.ne,shape,a,b] at m

omit h in
theorem leaf {i : I} {l : L} (m : mark lab i = some l) :
    root i < i ∧ lab i = l ∧ l ∈ (shape lab (root i)).2 := by
  unfold mark at m
  split at m
  · contradiction
  rename_i a
  obtain ⟨e,z⟩ := not_or.mp a
  cases m
  have t := lt_of_le_of_ne (below i) e
  refine ⟨t,rfl,?_⟩
  unfold shape at z ⊢
  split
  · exact ⟨_,t,rfl⟩
  · simp_all

theorem realize {i : I} {l : L} (t : l ∈ (shape lab (root i)).2) :
    ∃ j, root j = root i ∧ mark lab j = some l := by
  have b : (shape lab (root i)).2 ≠ ∅ := Set.ne_empty_iff_nonempty.mpr ⟨l,t⟩
  unfold shape at t
  split at t
  · obtain ⟨j,e,rfl⟩ := t
    exact ⟨j,unique h e,by simp [mark,unique h e,e.ne,b]⟩
  · contradiction

/- Select one source root per realized shape. -/
omit h in
def pick (i : I) := choose (show ∃ r, root r = r ∧ shape lab r = shape lab (root i)
  from ⟨root i,fixed h i,rfl⟩)

theorem chosen (i : I) :
    root (pick h lab i) = pick h lab i ∧ shape lab (pick h lab i) = shape lab (root i) :=
  choose_spec (show ∃ r, root r = r ∧ shape lab r = shape lab (root i) from ⟨root i,fixed h i,rfl⟩)

theorem samePick {i j : I} (a : shape lab (root i) = shape lab (root j)) :
    pick h lab i = pick h lab j := by
  unfold pick
  congr 1
  funext r
  rw [a]

theorem existsRep (i : I) :
    ∃ j, root j = pick h lab i ∧ mark lab j = mark lab i := by
  cases m : mark lab i with
  | none => exact ⟨_,(chosen h lab i).1,by simp [mark,(chosen h lab i).1]⟩
  | some l =>
    have t : l ∈ (shape lab (root (pick h lab i))).2 := by
      rw [(chosen h lab i).1,(chosen h lab i).2]
      exact (leaf lab m).2.2
    simpa only [(chosen h lab i).1] using realize h lab t

def rep (i : I) := choose (existsRep h lab i)
theorem specs (i : I) : root (rep h lab i) = pick h lab i ∧
    mark lab (rep h lab i) = mark lab i := choose_spec (existsRep h lab i)

theorem same {i j : I} (e : code lab i = code lab j) : rep h lab i = rep h lab j := by
  obtain ⟨u,v⟩ := Prod.mk.inj e
  unfold rep
  congr 1
  funext r
  rw [samePick h lab u,v]

theorem kept (i : I) : code lab (rep h lab i) = code lab i := by
  simp only [code,(specs h lab i).1,(specs h lab i).2,(chosen h lab i).2]

theorem label (i : I) : lab (rep h lab i) = lab i := by
  have a := (specs h lab i).2
  cases m : mark lab i with
  | none =>
    rw [blank lab _ (a.trans m),blank lab _ m]
    exact congrArg Prod.fst (Prod.mk.inj (kept h lab i)).1
  | some l => exact (leaf lab (a.trans m)).2.1.trans (leaf lab m).2.1.symm


theorem rootCode (i : I) : code lab (root i) = (shape lab (root i),none) := by
  simp [code,mark,fixed h i]

theorem move {i j : I} (a : i ≤ j) : rep h lab i ≤ rep h lab j := by
  rcases a.eq_or_lt with rfl|e
  · exact le_rfl
  have b := unique h e
  have z : shape lab (root i) = shape lab (root j) := by rw [low h e,b]
  by_cases t : (shape lab (root i)).2 = ∅
  · apply le_of_eq
    apply same h lab
    have w : (shape lab (root j)).2 = ∅ := z ▸ t
    simp [code,mark,← z,t]
  have q : root (rep h lab i) = rep h lab i := by
    have m := (specs h lab i).2
    have p : (shape lab (root (rep h lab i))).2 ≠ ∅ := by
      rw [(specs h lab i).1,(chosen h lab i).2]; exact t
    simp [mark,low h e,p] at m
    exact m
  rw [← q,(specs h lab i).1,samePick h lab z,← (specs h lab j).1]
  exact below _

theorem edges {i j : I} (e : rep h lab i < rep h lab j) :
    shape lab (root i) = shape lab (root j) ∧ mark lab i = none ∧ mark lab j ≠ none := by
  have a : code lab i = (shape lab (root j),none) := by
    rw [← kept h lab i,← unique h e,rootCode h lab,(specs h lab j).1,(chosen h lab j).2]
  obtain ⟨u,v⟩ := Prod.mk.inj a
  exact ⟨u,v,fun w => e.ne (same h lab (by simp [code,u,v,w]))⟩

theorem liftUp {i j : I} (a : rep h lab i ≤ rep h lab j) :
    ∃ k, i ≤ k ∧ rep h lab k = rep h lab j := by
  rcases a.eq_or_lt with e|e
  · exact ⟨i,le_rfl,e⟩
  obtain ⟨u,v,w⟩ := edges h lab e
  obtain ⟨l,m⟩ := Option.ne_none_iff_exists'.mp w
  have t := (leaf lab m).2.2
  rw [← u] at t
  obtain ⟨k,b,c⟩ := realize h lab t
  have f : root i = i := by
    have ne := Set.ne_empty_iff_nonempty.mpr (show (shape lab (root i)).2.Nonempty from ⟨l,t⟩)
    simp [mark,ne] at v
    exact v
  exact ⟨k,by rw [← f,← b]; exact below _,same h lab (by simp only [code,b,u,c,m])⟩

theorem liftDown {i j : I} (a : rep h lab j ≤ rep h lab i) :
    ∃ k, k ≤ i ∧ rep h lab k = rep h lab j := by
  rcases a.eq_or_lt with e|e
  · exact ⟨i,le_rfl,e.symm⟩
  obtain ⟨u,v,_⟩ := edges h lab e
  exact ⟨root i,below i,same h lab (by rw [rootCode h lab]; exact Prod.ext u.symm v.symm)⟩

def shrink (i : I) : Set.range (rep h lab) := ⟨_,i,rfl⟩

theorem modal (C : Nat → L → Prop) (q : Query) (i : I) :
    eval (⟨(· ≤ ·),fun k j => C k (lab j)⟩ : Frame I) q i ↔
    eval (⟨(· ≤ ·),fun k j => C k (lab j.val)⟩ : Frame ↥(Set.range (rep h lab))) q
      (shrink h lab i) := by
  apply invariant _ _ (shrink h lab) _ q i
  constructor
  · rintro ⟨_,j,rfl⟩; exact ⟨j,rfl⟩
  · intro j k
    change C k (lab j) ↔ C k (lab (rep h lab j))
    rw [label h lab j]
  · exact fun _ _ e => move h lab e
  · rintro j ⟨_,k,rfl⟩ e
    obtain ⟨r,u,v⟩ := liftUp h lab (i := j) (j := k) e
    exact ⟨r,u,Subtype.ext v⟩
  · rintro j ⟨_,k,rfl⟩ e
    obtain ⟨r,u,v⟩ := liftDown h lab (i := j) (j := k) e
    exact ⟨r,u,Subtype.ext v⟩

theorem inject : Function.Injective (fun i : Set.range (rep h lab) => code lab i.val) := by
  rintro ⟨_,i,rfl⟩ ⟨_,j,rfl⟩ e
  change code lab (rep h lab i) = code lab (rep h lab j) at e
  rw [kept h lab,kept h lab] at e
  exact Subtype.ext (same h lab e)

end
end Elliott2023.Reach.Compress
