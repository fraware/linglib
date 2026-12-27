import Research.ProfileTeam

namespace Elliott2023.Reach.ProfileDichotomy
open ReferenceXV ProfileCore ProfileTeam SupportWalk FiniteWalk
open Classical
variable {K E W : Type} {P : K → E → W → Prop} {n : Nat}

theorem identify (d : Data P n) {x y : Need K n} (u : x.p ∈ d.D) (v : y.p ∈ d.D)
    (eq : record d x.p x.s = record d y.p y.s) : x.s = y.s := by
  have a : d.pick x.p = d.pick y.p := by
    have m := congrArg (fun r => r.assignment none) eq
    simpa [record] using m
  have b : x.p = y.p := by
    ext k
    rw [← d.spec x.p u k,a,d.spec y.p v k]
  have h := (link d (p := x.p) (s := x.s) (j := x.k)).mpr
    (show x.k ∉ x.p ∧ flip (x.p,x.k) x.s = _ from ⟨x.missing,rfl⟩)
  rw [eq,← b] at h
  exact (undo (x.p,x.k)).injective ((link d).mp h).2

theorem many (d : Data P (2*n)) {S} (sub : S ⊆ team d)
    (h : contrast S (fun _ => none) P) : n < S.ncard ∨ ¬ S.Finite := by
  by_cases fin : S.Finite
  · left
    let _ : Finite (↥S) := fin
    let A := {x : Need K (2*n) // active d S x}
    have seed : Nonempty A := by
      obtain ⟨⟨⟨a,u⟩,_,k,b,m,f⟩,_⟩ := (full S _ P).mpr h
      obtain ⟨p,v,s,rfl,rfl⟩ := readAt d (sub u) m
      exact ⟨⟨⟨p,s,k,fun z => f ((d.spec p v k).mpr z)⟩,v,u⟩⟩
    have next (x : A) : ∃ y : A, step x.val y.val := by
      obtain ⟨y,v,t⟩ := follow d sub h x.val x.property
      exact ⟨⟨y,v⟩,t⟩
    let path : Nat → A := Nat.rec (motive := fun _ => A) (choice seed)
      (fun _ x => choose (next x))
    obtain ⟨read,r⟩ := long (fun i => (path i).val) (fun i => choose_spec (next (path i)))
    let f : Fin (n+1) → ↥S := fun i =>
      ⟨_,(path i.val).property.2⟩
    have inj : Function.Injective f := by
      intro i j e
      have z := identify d (x := (path i.val).val) (y := (path j.val).val)
        (path i.val).property.1 (path j.val).property.1 (congrArg Subtype.val e)
      have a := r i.val (by omega)
      have b := r j.val (by omega)
      rw [z,b] at a
      omega
    apply Nat.succ_le_iff.mp
    simpa only [Nat.card_fin,Nat.card_coe_set_eq] using Nat.card_le_card_of_injective f inj
  exact .inr fin

def unbounded (Q : K → E → W → Prop) :=
  ∀ m : Nat, ∃ T : Set (Row K E W), T.Finite ∧ contrast T (fun _ => none) Q ∧
    ∀ S ⊆ T, contrast S (fun _ => none) Q → m < S.ncard

/-- Fixed predicates and worlds. One shared argument and one metadata
register per predicate. Only the finite teams vary with the bound. -/
theorem classification [Finite K] [Infinite E] : unbounded P ↔ obstruction P := by
  constructor
  · intro h
    by_contra b
    obtain ⟨T,_,c,l⟩ := h 3
    obtain ⟨x,hx,a,ha,y,hy,t⟩ := bounded T none P b c
    have z := l {x,a,y} (by rintro _ (rfl|rfl|rfl) <;> assumption) t
    have u := Set.ncard_insert_le x {a,y}
    have v := Set.ncard_insert_le a {y}
    rw [Set.ncard_singleton] at v
    omega
  · rintro ⟨w,D,live,core⟩ m
    obtain ⟨r,⟨e⟩⟩ := Finite.exists_equiv_fin (Copy K (2*m))
    let pick (p : Set K) := if hp : p ∈ D then choose (core p hp).1 else Infinite.natEmbedding E 0
    have spec (p) (hp : p ∈ D) (k) : P k (pick p) w ↔ k ∈ p := by
      have eq := choose_spec (core p hp).1
      rw [show pick p = _ from (by simp only [pick,dite_eq_left hp] :
        pick p = choose (core p hp).1)]
      exact (Set.ext_iff.mp eq k).symm
    let d : Data P (2*m) := ⟨w,D,live,core,pick,spec,
      fun s => Infinite.natEmbedding E (e s).val,
      fun _ _ z => e.injective (Fin.ext ((Infinite.natEmbedding E).injective z))⟩
    exact ⟨team d,finite d,success d,fun _ sub t =>
      (many d sub t).resolve_right (fun b => b ((finite d).subset sub))⟩

end Elliott2023.Reach.ProfileDichotomy
