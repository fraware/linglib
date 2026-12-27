import Research.ReferenceXV
import Research.SingleXIV

open DynamicSemantics BilateralUpdate
namespace Elliott2023.Reach.CycleXV
open Joint ReferenceXV Origin Assertable
noncomputable section
variable {E W : Type} (w : W) (e : Fin 3 → E) (P : Fin 3 → E → W → Prop)
abbrev Row (W E : Type) := Pt W (Option (Bool × Nat)) E
def col (i : Nat) : Fin 3 := ⟨i%3,by omega⟩
def vertex (n i : Nat) : Row W E := ⟨w,fun
  | none => .some (e (col i))
  | some (true,j) => if i = j then .some (e 0) else .none
  | some (false,r) => if r = i ∨ next n r = i then .some (e 0) else .none⟩
def edge (r : Nat) : Row W E := ⟨w,fun
  | some (false,j) => if r = j then .some (e 0) else .none
  | _ => .none⟩
def cycle (n : Nat) : Set (Row W E) := {p |
  (∃ i < n, p = vertex w e n i) ∨ ∃ r < n, p = edge w e r}

variable {n i j r : Nat} {S : Set (Row W E)}
theorem unique (h : vertex w e n i ≤ vertex w e n j) : i = j := by
  have t := h.2 (some (true,i)) (e 0) (by simp [vertex])
  by_contra b
  simp [vertex,Ne.symm b] at t

theorem link : edge w e r ≤ vertex w e n i ↔ incident n r i := by
  constructor
  · intro l
    have t := l.2 (some (false,r)) (e 0) (by simp [edge])
    by_contra b
    unfold incident at b
    simp [vertex,b] at t
  · intro h
    refine Possibility.le_def.mpr ⟨rfl,?_⟩
    rintro (_|⟨(_|_),j⟩) a m
    · simp [edge] at m
    · by_cases z : r = j
      · subst j
        unfold incident at h
        simpa [vertex,h] using (show a = e 0 by simpa [edge] using m)
      · simp [edge,z] at m
    · simp [edge] at m

theorem witness (sub : S ⊆ cycle w e n) (vi : vertex w e n i ∈ S) :
    (∃ a ∈ S, a ≤ vertex w e n i ∧ a ≤ vertex w e n j) ↔
      common n (fun r => edge w e r ∈ S) i j := by
  constructor
  · rintro ⟨a,u,l,b⟩
    rcases sub u with ⟨s,_,rfl⟩|⟨s,t,rfl⟩
    · exact .inl ((unique w e l).symm.trans (unique w e b))
    · exact .inr ⟨s,t,u,(link w e).mp l,(link w e).mp b⟩
  · rintro (rfl|⟨s,_,t,l,b⟩)
    · exact ⟨_,vi,le_rfl,le_rfl⟩
    · exact ⟨_,t,(link w e).mpr l,(link w e).mpr b⟩

theorem readAt (sub : S ⊆ cycle w e n) {p : Row W E} (u : p ∈ S)
    {a} (m : a ∈ p.assignment none) : ∃ i < n, p = vertex w e n i ∧ a = e (col i) := by
  rcases sub u with ⟨i,t,rfl⟩|⟨r,_,rfl⟩
  · exact ⟨i,t,rfl,by simpa [vertex] using m⟩
  · simp [edge] at m

/-- All restrictions are reinterpreted with native pred1 and Joint.prune. -/
theorem minimal (lex : ∀ i j, P j (e i) w ↔ i = j)
    (hn : 0 < n) (div : n%3 = 0) (sub : S ⊆ cycle w e n) :
    contrast S (fun _ => none) P ↔ S = cycle w e n := by
  rw [← full]
  constructor
  · rintro ⟨⟨x,_,k,a,m,d⟩,h⟩
    obtain ⟨i,t,b,_⟩ := readAt w e sub x.property m
    have all := (SingleXIV.exact (V := fun i => vertex w e n i ∈ S)
      (L := fun r => edge w e r ∈ S) div hn).mp
    have c : SingleXIV.closed n (fun i => vertex w e n i ∈ S) (fun r => edge w e r ∈ S) := by
      intro l tl u j tj ne
      let z : ↥S := ⟨vertex w e n l,u⟩
      have neg : ¬ P ⟨j,tj⟩ (e (col l)) w := fun p => ne (congrArg Fin.val ((lex _ _).mp p))
      obtain ⟨p,_,f,y,_,g,v,mv,q⟩ := h z trivial ⟨j,tj⟩ ⟨_,by simp [z,vertex],neg⟩
      obtain ⟨s,ts,eq,rfl⟩ := readAt w e sub y.property mv
      rw [eq] at q
      change p.val ≤ y.val at g
      rw [eq] at g
      exact ⟨s,ts,by simpa only [eq] using y.property,congrArg Fin.val ((lex _ _).mp q),
        (witness w e sub u).mp ⟨_,p.property,f,g⟩⟩
    have keep := all ⟨⟨i,t,by simpa only [b] using x.property⟩,c⟩
    apply Set.Subset.antisymm sub
    rintro _ (⟨j,u,rfl⟩|⟨j,u,rfl⟩)
    · exact (keep j u).1
    · exact (keep j u).2
  · intro eq
    subst S
    have v (j) (t : j < n) : vertex w e n j ∈ cycle w e n := .inl ⟨j,t,rfl⟩
    have cl := SingleXIV.reverse (V := fun _ => True) (L := fun _ => True) div
      (fun _ _ => ⟨trivial,trivial⟩)
    constructor
    · refine ⟨⟨_,v 0 hn⟩,trivial,1,e (col 0),by simp [vertex],?_⟩
      exact fun q => (show col 0 ≠ 1 by decide) ((lex _ _).mp q)
    · rintro ⟨x,hx⟩ _ k ⟨a,m,d⟩
      obtain ⟨l,tl,rfl,rfl⟩ := readAt w e sub hx m
      have ne : l%3 ≠ k.val := fun eq => d ((lex _ _).mpr (Fin.ext eq))
      obtain ⟨j,tj,_,b,c⟩ := cl l tl trivial k.val k.isLt ne
      have cm : common n (fun r => edge w e r ∈ cycle w e n) l j := by
        rcases c with z|⟨r,t,_,p,q⟩
        · exact .inl z
        · exact .inr ⟨r,t,.inr ⟨r,t,rfl⟩,p,q⟩
      obtain ⟨p,u,f,g⟩ := (witness w e sub hx).mpr cm
      exact ⟨⟨p,u⟩,trivial,f,⟨_,v j tj⟩,trivial,g,e (col j),by simp [vertex],
        (lex _ _).mpr (Fin.ext b)⟩


/-- A successful restriction has at least n distinct resolved rows. -/
theorem large (lex : ∀ i j, P j (e i) w ↔ i = j)
    (hn : 0 < n) (div : n%3 = 0) (sub : S ⊆ cycle w e n)
    (h : contrast S (fun _ => none) P) : ∃ f : Fin n → ↥S, Function.Injective f := by
  have eq := (minimal w e P lex hn div sub).mp h
  subst S
  refine ⟨fun i => ⟨vertex w e n i.val,.inl ⟨i.val,i.isLt,rfl⟩⟩,?_⟩
  intro i j t
  exact Fin.ext (unique w e (le_of_eq (congrArg Subtype.val t)))

end
end Elliott2023.Reach.CycleXV
