import Std

namespace Elliott2023.Reach.Support

variable {I W : Type}
def hit (s P : I → Prop) := ∃ i, s i ∧ P i

/-- One representative per successful query and an arbitrary input
representative for an unsuccessful query. -/
theorem representatives (s : I → Prop) (h : ∃ i, s i) (Q : Nat → I → Prop) :
    ∃ f : Nat → I, ∀ k, s (f k) ∧ (hit s (Q k) → Q k (f k)) := by
  classical
  have t (k) : ∃ i, s i ∧ (hit s (Q k) → Q k i) := by
    by_cases b : hit s (Q k)
    · obtain ⟨i,u,v⟩ := b
      exact ⟨i,u,fun _ => v⟩
    · obtain ⟨i,u⟩ := h
      exact ⟨i,u,fun v => (b v).elim⟩
  exact ⟨fun k => Classical.choose (t k),fun k => Classical.choose_spec (t k)⟩

def same (w : I → W) (s t : I → Prop) (g l : Nat) (G L : Nat → I → Prop) :=
  (∀ i, t i → s i) ∧
  (∀ k < g, hit s (G k) ↔ hit t (G k)) ∧
  ∀ i, t i → ∀ k < l,
    hit s (fun j => w j = w i ∧ L k j) ↔ hit t (fun j => w j = w i ∧ L k j)

/-- Images need at most g(l+1) distinct rows. Global success itself
is a query. The nonempty case needs at least one global slot. -/
theorem compress (w : I → W) (s : I → Prop) (h : ∃ i, s i)
    (g l : Nat) (G L : Nat → I → Prop) :
    ∃ f : Fin g × Fin (l+1) → I, same w s (fun i => ∃ a, f a = i) g l G L := by
  classical
  obtain ⟨a,u⟩ := representatives s h G
  have ex (k) := representatives (fun i => s i ∧ w i = w (a k))
    ⟨a k,(u k).1,rfl⟩ L
  let b := fun k => Classical.choose (ex k)
  have v (k j) := Classical.choose_spec (ex k) j
  let f := fun z : Fin g × Fin (l+1) =>
    if z.2.val = l then a z.1.val else b z.1.val z.2.val
  have sub (i) (t : ∃ z, f z = i) : s i := by
    obtain ⟨z,rfl⟩ := t
    unfold f
    split
    · exact (u _).1
    · exact (v _ _).1.1
  refine ⟨f,sub,?_,?_⟩
  · intro k hk
    constructor
    · intro t
      exact ⟨a k,⟨(⟨k,hk⟩,⟨l,by omega⟩),by simp [f]⟩,(u _).2 t⟩
    · rintro ⟨i,t,r⟩
      exact ⟨i,sub i t,r⟩
  · rintro _ ⟨z,rfl⟩ j hj
    have e : w (f z) = w (a z.1.val) := by
      unfold f
      split
      · rfl
      · exact (v _ _).1.2
    constructor
    · rintro ⟨i,t,r,k⟩
      exact ⟨b z.1.val j,⟨(z.1,⟨j,by omega⟩),by simp [f,show j ≠ l by omega]⟩,
        (v _ _).1.2.trans e.symm,(v _ _).2 ⟨i,⟨t,r.trans e⟩,k⟩⟩
    · rintro ⟨i,t,r,k⟩
      exact ⟨i,sub i t,r,k⟩

/-- Each slot is required for this family of independent queries. -/
theorem tight (g l : Nat) (t : Fin g × Fin (l+1) → Prop)
    (h : same Prod.fst (fun _ => True) t g l
      (fun k i => i.1.val = k ∧ i.2.val = l) (fun j i => i.2.val = j)) :
    ∀ z, t z := by
  rintro ⟨i,j⟩
  obtain ⟨⟨p,q⟩,a,b,c⟩ := (h.2.1 i.val i.isLt).mp
    ⟨(i,⟨l,by omega⟩),trivial,rfl,rfl⟩
  have e : p = i := Fin.ext b
  subst p
  change q.val = l at c
  by_cases d : j.val = l
  · have eq : q = j := Fin.ext (c.trans d.symm)
    exact eq ▸ a
  · obtain ⟨⟨x,y⟩,m,n,r⟩ := (h.2.2 (i,q) a j.val (by omega)).mp
      ⟨(i,j),trivial,rfl,rfl⟩
    have k : y = j := Fin.ext r
    change x = i at n
    subst x
    subst y
    exact m

def localBits (w : I → W) (s : I → Prop) (l : Nat) (L : Nat → I → Prop) (i : I) :=
  fun k : Fin l => hit s (fun j => w j = w i ∧ L k.val j)

def report (w : I → W) (s : I → Prop) (g l : Nat) (L : Nat → I → Prop)
    (Q : Nat → I → (Fin l → Prop) → Prop) :=
  fun k : Fin g => hit s (fun i => Q k.val i (localBits w s l L i))

/-- Each global test may inspect a row and all local answers in
its world. Any final Boolean combination is preserved by equality. -/
theorem twoLevel (w : I → W) (s : I → Prop) (h : ∃ i, s i)
    (g l : Nat) (L : Nat → I → Prop) (Q : Nat → I → (Fin l → Prop) → Prop) :
    ∃ f : Fin g × Fin (l+1) → I, (∀ a, s (f a)) ∧
      report w s g l L Q = report w (fun i => ∃ a, f a = i) g l L Q := by
  obtain ⟨f,u,a,b⟩ := compress w s h g l (fun k i => Q k i (localBits w s l L i)) L
  let t := fun i => ∃ z, f z = i
  have e (i) (v : t i) : localBits w s l L i = localBits w t l L i :=
    funext fun k => propext (b i v k.val k.isLt)
  refine ⟨f,fun z => u _ ⟨z,rfl⟩,?_⟩
  funext k
  apply propext
  apply (a k.val k.isLt).trans
  constructor
  · rintro ⟨i,v,d⟩
    exact ⟨i,v,Eq.mp (congrArg (Q k.val i) (e i v)) d⟩
  · rintro ⟨i,v,d⟩
    exact ⟨i,v,Eq.mpr (congrArg (Q k.val i) (e i v)) d⟩

end Elliott2023.Reach.Support
