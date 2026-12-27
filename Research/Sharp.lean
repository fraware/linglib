import Research.CountXIV

namespace Elliott2023.Reach.Sharp
open Classical CountXIV Elliott2023.Reach.Quotient
noncomputable section

variable {L : Type}

theorem listSub {xs ys : List L} (a : ys ∈ subs xs) : ys.Sublist xs := by
  induction xs generalizing ys with
  | nil => simp [subs] at a; subst ys; exact List.Sublist.refl _
  | cons x xs ih =>
    rw [subs,List.mem_append,List.mem_map] at a
    rcases a with t|⟨zs,t,rfl⟩
    · exact (ih t).cons _
    · exact (ih t).cons_cons _

theorem distinct {xs : List L} (a : xs.Nodup) :
    (subs xs).Pairwise (fun i j => labels i ≠ labels j) := by
  induction xs with
  | nil => simp [subs]
  | cons x xs ih =>
    obtain ⟨z,t⟩ := List.nodup_cons.mp a
    rw [subs,List.pairwise_append,List.pairwise_map]
    refine ⟨ih t,?_,?_⟩
    · rw [List.pairwise_iff_get]
      intro i j e p
      apply List.pairwise_iff_get.mp (ih t) i j e
      ext l
      have u := (listSub (List.get_mem (subs xs) i)).subset
      have v := (listSub (List.get_mem (subs xs) j)).subset
      have q := Set.ext_iff.mp p l
      simp only [labels,Set.mem_ofPred_eq,List.mem_cons] at q ⊢
      grind
    · intro i u j v p
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp v
      exact z ((listSub u).subset (show x ∈ labels i by rw [p]; exact List.mem_cons_self))

theorem info {r : L} {xs : List L} {i : Key L} (h : i ∈ part r xs) :
    i.1 = (r,labels xs) ∧ ∀ l, i.2 = some l → l ∈ labels xs := by
  rw [part,List.mem_cons,List.mem_map] at h
  rcases h with rfl|⟨l,t,rfl⟩
  · exact ⟨rfl,by simp⟩
  · exact ⟨rfl,by simpa [labels] using t⟩

theorem rawNodup (r : L) {xs : List L} (a : xs.Nodup) : (raw r xs).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro l t
    apply List.nodup_cons.mpr
    exact ⟨by simp, ((listSub t).nodup a).map (by intro i j; simp)⟩
  · apply (distinct a).imp
    intro i j e
    apply List.disjoint_left.mpr
    intro p u v
    exact e (Prod.mk.inj ((info u).1.symm.trans (info v).1)).2

theorem outInfo {r : L} {xs : List L} {i : Key L} (a : xs.Nodup) (h : i ∈ out r xs) :
    i.1.1 = r ∧ i.1.2 ≠ {r} ∧ ∀ l, i.2 = some l → l ∈ i.1.2 := by
  have t := List.mem_of_mem_erase h
  obtain ⟨ys,_,m⟩ := List.mem_flatMap.mp (List.mem_of_mem_erase t)
  obtain ⟨e,b⟩ := info m
  refine ⟨congrArg Prod.fst e,?_,by rw [e]; exact b⟩
  intro u
  have p : i.1 = (r,{r}) := Prod.ext (by rw [e]) u
  cases v : i.2 with
  | none =>
    have w : i = ((r,{r}),none) := Prod.ext p v
    exact (rawNodup r a).not_mem_erase (w ▸ t)
  | some l =>
    have z := b l v
    have d : l = r := by
      change l ∈ ({r} : Set L)
      rw [← u,e]; exact z
    subst l
    have w : i = ((r,{r}),some r) := Prod.ext p v
    exact ((rawNodup r a).erase _).not_mem_erase (w ▸ h)

theorem enumeration {xs : List L} (a : xs.Nodup) :
    (xs.flatMap (fun r => out r xs)).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun r _ => ((rawNodup r a).erase _).erase _,?_⟩
  apply List.Pairwise.imp _ a
  intro i j e
  apply List.disjoint_left.mpr
  intro p t u
  exact e ((outInfo a t).1.symm.trans (outInfo a u).1)

def valid (i : Key L) :=
  i.1.2 ≠ {i.1.1} ∧ ∀ l, i.2 = some l → l ∈ i.1.2
abbrev Node (L : Type) := {i : Key L // valid i}

theorem count (n : Nat) : ∃ f : Fin (K n) → Node (Fin n), Function.Injective f := by
  let xs := List.finRange n
  let ys := xs.flatMap (fun r => out r xs)
  have size : ys.length = K n := by simpa [ys,xs] using length xs List.mem_finRange
  have ok (i : Fin ys.length) : valid (ys.get i) := by
    obtain ⟨r,_,t⟩ := List.mem_flatMap.mp (List.get_mem ys i)
    obtain ⟨e,h,m⟩ := outInfo (List.nodup_finRange n) t
    exact ⟨by rw [e]; exact h,m⟩
  rw [← size]
  refine ⟨fun i => ⟨_,ok i⟩,?_⟩
  intro i j t
  exact (enumeration (List.nodup_finRange n)).get_inj_iff.mp (congrArg Subtype.val t)


variable {n : Nat}
abbrev N (n : Nat) := Node (Fin n)
def colour (p : N n) := p.val.2.getD p.val.1.1
def edge (p q : N n) := p.val.1 = q.val.1 ∧ (p.val.2 = none ∨ p = q)
def frame (n : Nat) : Frame (N n) := ⟨edge,fun k p => (colour p).val = k⟩
def parent (p : N n) : N n := ⟨(p.val.1,none),p.property.1,by simp⟩
def kid (p : N n) (l : Fin n) (h : l ∈ p.val.1.2) : N n :=
  ⟨(p.val.1,some l),p.property.1,by simpa using h⟩

def top (l : Fin n) : Query := .both (.atom l.val) (.up (.neg (.atom l.val)))
def see (r l : Fin n) : Query :=
  .down (.both (top r) (.up (.both (.atom l.val) (.neg (top l)))))

theorem rich (p : N n) (m : p.val.1.2.Nonempty) :
    ∃ j ∈ p.val.1.2, j ≠ p.val.1.1 := by
  by_contra e
  obtain ⟨j,t⟩ := m
  have a : ∀ i ∈ p.val.1.2, i = p.val.1.1 :=
    fun i u => Classical.byContradiction fun v => e ⟨i,u,v⟩
  apply p.property.1
  ext i
  exact ⟨a i,fun u => by rw [show i = j from (show i = p.val.1.1 from u).trans (a j t).symm]; exact t⟩

theorem top_iff (p : N n) (l : Fin n) :
    eval (frame n) (top l) p ↔ p.val.2 = none ∧ p.val.1.1 = l ∧ p.val.1.2.Nonempty := by
  change ((colour p).val = l.val ∧ ∃ q, edge p q ∧ (colour q).val ≠ l.val) ↔ _
  constructor
  · rintro ⟨c,q,⟨a,b⟩,d⟩
    have m := b.resolve_right (fun z => d (z ▸ c))
    have r : p.val.1.1 = l := by simpa [colour,m] using (Fin.ext c : colour p = l)
    refine ⟨m,r,?_⟩
    cases u : q.val.2 with
    | none => exact (d (by simp [colour,u,← a,r])).elim
    | some j => rw [a]; exact ⟨j,q.property.2 j u⟩
  · rintro ⟨m,r,h⟩
    obtain ⟨j,t,u⟩ := rich p h
    exact ⟨by simp [colour,m,r],kid p j t,⟨rfl,.inl m⟩,
      fun z => u ((show j = l from Fin.ext z).trans r.symm)⟩

theorem see_iff (p : N n) (r l : Fin n) :
    eval (frame n) (see r l) p ↔ p.val.1.1 = r ∧ l ∈ p.val.1.2 := by
  change (∃ q, edge q p ∧ eval (frame n) (top r) q ∧ ∃ j,
    edge q j ∧ (colour j).val = l.val ∧ ¬ eval (frame n) (top l) j) ↔ _
  simp only [top_iff]
  constructor
  · rintro ⟨q,⟨a,_⟩,⟨_,b,d⟩,j,⟨e,_⟩,c,u⟩
    rw [← a]
    refine ⟨b,?_⟩
    rw [e]
    cases m : j.val.2 with
    | none =>
      exact (u ⟨m,by simpa [colour,m] using (Fin.ext c : colour j = l),e ▸ d⟩).elim
    | some k =>
      have t : k = l := by simpa [colour,m] using (Fin.ext c : colour j = l)
      exact j.property.2 l (t ▸ m)
  · rintro ⟨a,b⟩
    exact ⟨parent p,⟨rfl,.inl rfl⟩,⟨rfl,a,l,b⟩,kid p l b,⟨rfl,.inl rfl⟩,rfl,
      fun t => by have z : some l = none := t.1; contradiction⟩

theorem distinguish (p q : N n)
    (e : ∀ t, eval (frame n) t p ↔ eval (frame n) t q) : p = q := by
  have c : colour p = colour q := Fin.ext ((e (.atom (colour q).val)).mpr rfl)
  have f (r l : Fin n) := e (see r l)
  simp only [see_iff] at f
  have d : p.val.1.2 = q.val.1.2 := by
    ext l
    exact ⟨fun h => ((f _ l).mp ⟨rfl,h⟩).2,fun h => ((f _ l).mpr ⟨rfl,h⟩).2⟩
  apply Subtype.ext
  by_cases a : p.val.1.2.Nonempty
  · obtain ⟨l,u⟩ := a
    have b := ((f _ l).mp ⟨rfl,u⟩).1
    have m := e (top p.val.1.1)
    rw [top_iff,top_iff,b,← d] at m
    refine Prod.ext (Prod.ext b.symm d) ?_
    cases g : p.val.2 <;> cases j : q.val.2 <;> simp_all [colour]
    all_goals exact m ⟨l,u⟩
  · have z (x : N n) (h : ¬ x.val.1.2.Nonempty) : x.val.2 = none := by
      cases g : x.val.2 with
      | none => rfl
      | some l => exact (h ⟨l,x.property.2 l g⟩).elim
    have u := z p a
    have v := z q (d ▸ a)
    simp [colour,u,v] at c
    exact Prod.ext (Prod.ext c d) (u.trans v.symm)


theorem unique_predecessor {x y z : N n} (a : edge x z) (b : edge y z)
    (u : x ≠ z) (v : y ≠ z) : x = y := by
  exact Subtype.ext (Prod.ext (a.1.trans b.1.symm)
    ((a.2.resolve_right u).trans (b.2.resolve_right v).symm))

theorem sharp {J : Type} (F : Frame J)
    (save : ∀ i : N n, ∃ j, ∀ q, eval (frame n) q i ↔ eval F q j) :
    ∃ g : Fin (K n) → J, Function.Injective g := by
  obtain ⟨f,h⟩ := count n
  let g := fun i => choose (save (f i))
  refine ⟨g,?_⟩
  intro i j e
  apply h
  apply distinguish
  intro q
  exact (choose_spec (save (f i)) q).trans
    ((show eval F q (g i) ↔ eval F q (g j) by rw [e]).trans
      (choose_spec (save (f j)) q).symm)

end
end Elliott2023.Reach.Sharp
