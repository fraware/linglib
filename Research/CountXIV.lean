import Research.Compress

namespace Elliott2023.Reach.CountXIV
open Classical Compress
noncomputable section
variable {L : Type}

def subs : List L → List (List L)
  | [] => [[]]
  | x :: xs => subs xs ++ (subs xs).map (x :: ·)

def labels (xs : List L) : Set L := {l | l ∈ xs}

theorem cover (xs : List L) (s : Set L) (h : ∀ l ∈ s, l ∈ xs) :
    ∃ ys ∈ subs xs, labels ys = s := by
  induction xs generalizing s with
  | nil =>
    refine ⟨[],by simp [subs],?_⟩
    ext x; simp [labels]; exact fun a => by simpa using h x a
  | cons x xs ih =>
    by_cases u : x ∈ s
    · obtain ⟨ys,m,e⟩ := ih (s \ {x}) (by
        intro j t; exact (List.mem_cons.mp (h j t.1)).resolve_left t.2)
      refine ⟨x :: ys,List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,m,rfl⟩)),?_⟩
      ext l
      change l ∈ x :: ys ↔ l ∈ s
      rw [List.mem_cons]
      change l = x ∨ l ∈ labels ys ↔ _
      rw [e]
      simp only [Set.mem_sdiff,Set.mem_singleton_iff]
      grind
    · obtain ⟨ys,m,e⟩ := ih s (by
        intro j t; exact (List.mem_cons.mp (h j t)).resolve_left (fun f => u (f ▸ t)))
      exact ⟨ys,List.mem_append.mpr (.inl m),e⟩

abbrev Key (L : Type) := (L × Set L) × Option L
def part (r : L) (xs : List L) : List (Key L) :=
  ((r,labels xs),none) :: xs.map (fun x => ((r,labels xs),some x))
def raw (r : L) (xs : List L) := (subs xs).flatMap (part r)
def out (r : L) (xs : List L) :=
  ((raw r xs).erase ((r,{r}),none)).erase ((r,{r}),some r)

theorem raw_cover (r : L) (xs : List L) (s : Set L) (b : Option L)
    (a : ∀ l ∈ s, l ∈ xs) (h : ∀ l, b = some l → l ∈ s) :
    ((r,s),b) ∈ raw r xs := by
  obtain ⟨ys,m,e⟩ := cover xs s a
  apply List.mem_flatMap.mpr
  refine ⟨ys,m,?_⟩
  subst s
  cases b with
  | none => exact List.mem_cons_self
  | some l => exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨l,h l rfl,rfl⟩))

theorem total (xs : List L) :
    (subs xs).length = 2^xs.length ∧
    2 * ((subs xs).map List.length).sum = xs.length * 2^xs.length := by
  induction xs with
  | nil => simp [subs]
  | cons x xs ih =>
    have step (ys : List (List L)) :
        (ys.map (fun z => z.length + 1)).sum = (ys.map List.length).sum + ys.length := by
      induction ys <;> simp_all; omega
    simp only [subs,List.length_append,List.length_map,List.length_cons,List.map_append,
      List.sum_append,List.map_map,Function.comp_def,step,ih.1,pow_succ]
    constructor
    · omega
    · rw [Nat.add_mul,Nat.one_mul,← Nat.mul_assoc]
      omega

theorem size (xs : List L) (r : L) (a : r ∈ xs) :
    (out r xs).length = 2^xs.length + xs.length * 2^(xs.length-1) - 2 := by
  have b : ((r,{r}),none) ∈ raw r xs :=
    raw_cover r xs {r} none (by simpa) (by simp)
  have c : ((r,{r}),some r) ∈ (raw r xs).erase ((r,{r}),none) := by
    rw [List.mem_erase_of_ne (by simp)]
    exact raw_cover r xs {r} (some r) (by simpa) (by simp)
  have d (ys : List (List L)) :
      (ys.flatMap (part r)).length = ys.length + (ys.map List.length).sum := by
    induction ys with
    | nil => simp
    | cons y ys ih => simp only [List.flatMap_cons,List.length_append,ih,
        List.map_cons,List.sum_cons,part,List.length_cons,List.length_map] at *; omega
  rw [out,List.length_erase_of_mem c,List.length_erase_of_mem b,raw,d,(total xs).1]
  have z := (total xs).2
  have g : xs.length ≠ 0 := by intro e; simp [List.length_eq_zero_iff.mp e] at a
  have q : 2^xs.length = 2^(xs.length-1)*2 := by
    conv => lhs; rw [show xs.length = xs.length-1+1 by omega,pow_succ]
  rw [q,← Nat.mul_assoc] at z
  omega

variable {I : Type} [PartialOrder I]
theorem available (lab : I → L) (xs : List L) (a : ∀ l, l ∈ xs) (i : I) :
    code lab i ∈ xs.flatMap (fun r => out r xs) := by
  let r := lab (root i)
  let s := (shape lab (root i)).2
  have ne : s ≠ {r} := by
    unfold s shape
    split
    · rename_i h
      obtain ⟨j,e,b⟩ := h
      intro u
      have t : lab j ∈ children lab (root i) := ⟨j,e,rfl⟩
      change children lab (root i) = {r} at u
      rw [u] at t
      exact b t
    · simp
  refine List.mem_flatMap.mpr ⟨r,a r,?_⟩
  change ((r,s),mark lab i) ∈ out r xs
  rw [out,List.mem_erase_of_ne (by simp [ne]),List.mem_erase_of_ne (by simp [ne])]
  exact raw_cover _ _ _ _ (fun j _ => a j) (fun _ m => (leaf lab m).2.2)

def K (n : Nat) := n * (2^n + n*2^(n-1) - 2)

theorem length (xs : List L) (a : ∀ l, l ∈ xs) :
    (xs.flatMap (fun r => out r xs)).length = K xs.length := by
  have d (ys : List L) : (ys.flatMap (fun r => out r xs)).length =
      ys.length * (2^xs.length + xs.length * 2^(xs.length-1) - 2) := by
    induction ys with
    | nil => simp
    | cons y ys ih => rw [List.flatMap_cons,List.length_append,size xs y (a y),ih,
        List.length_cons,Nat.succ_mul,Nat.add_comm]
  exact d xs

theorem bound (h : star I) {n : Nat} (lab : I → Fin n) :
    ∃ f : Set.range (rep h lab) → Fin (K n), Function.Injective f := by
  let xs := List.finRange n
  let ys := xs.flatMap (fun r => out r xs)
  have d : ys.length = K n := by simpa [xs,ys] using length xs List.mem_finRange
  rw [← d]
  have avail (i : I) : ys.idxOf (code lab i) < ys.length :=
    List.idxOf_lt_length_iff.mpr (available lab xs List.mem_finRange i)
  refine ⟨fun i => ⟨_,avail i.val⟩,?_⟩
  intro i j e
  apply inject h lab
  exact (List.idxOf_get (avail i.val)).symm.trans
    ((congrArg ys.get e).trans (List.idxOf_get (avail j.val)))

end
end Elliott2023.Reach.CountXIV
