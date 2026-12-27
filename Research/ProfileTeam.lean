import Research.ProfileCore
import Research.SupportWalk

open DynamicSemantics
namespace Elliott2023.Reach.ProfileTeam
open Joint ReferenceXV ProfileCore StrictXIV FiniteWalk SupportWalk
noncomputable section
open Classical

variable {K E W : Type} {n : Nat}
abbrev Row (K E W : Type) := Pt W (Option K) E

structure Data (P : K → E → W → Prop) (n : Nat) where
  w : W
  D : Set (Set K)
  live : D.Nonempty
  core : viable (realized P w) D
  pick : Set K → E
  spec : ∀ p ∈ D, ∀ k, P k (pick p) w ↔ k ∈ p
  code : Copy K n → E
  inj : Function.Injective code

variable {P : K → E → W → Prop} (d : Data P n)

def record (p : Set K) (s : Copy K n) : Row K E W := ⟨d.w,fun
  | none => .some (d.pick p)
  | some j => if j ∈ p then .none else .some (d.code (flip (p,j) s))⟩

def tag (j : K) (t : Copy K n) : Row K E W := ⟨d.w,fun
  | none => .none
  | some i => if i = j then .some (d.code t) else .none⟩

def team : Set (Row K E W) := {a |
  (∃ p ∈ d.D, ∃ s, a = record d p s) ∨ ∃ j t, a = tag d j t}

theorem finite [Finite K] : (team d).Finite := by
  apply Set.Finite.subset ((Set.finite_range (fun x : Set K × Copy K n =>
    record d x.1 x.2)).union (Set.finite_range (fun x : K × Copy K n => tag d x.1 x.2)))
  rintro a (⟨p,_,s,rfl⟩|⟨j,t,rfl⟩)
  · exact .inl ⟨(p,s),rfl⟩
  · exact .inr ⟨(j,t),rfl⟩

theorem link {p : Set K} {s t : Copy K n} {j : K} :
    tag d j t ≤ record d p s ↔ j ∉ p ∧ t = flip (p,j) s := by
  constructor
  · intro l
    have m := l.2 (some j) (d.code t) (by simp [tag])
    by_cases h : j ∈ p
    · simp [record,h] at m
    exact ⟨h,d.inj (by simpa [record,h] using m)⟩
  · rintro ⟨h,rfl⟩
    refine Possibility.le_def.mpr ⟨rfl,?_⟩
    rintro (_|i) b m
    · simp [tag] at m
    by_cases z : i = j
    · subst i
      simpa [record,h] using (show b = _ from (by simpa [tag] using m : b = d.code (flip (p,j) s)))
    · simp [tag,z] at m

theorem readAt {a : Row K E W} (u : a ∈ team d) {b} (m : b ∈ a.assignment none) :
    ∃ p ∈ d.D, ∃ s, a = record d p s ∧ b = d.pick p := by
  rcases u with ⟨p,h,s,rfl⟩|⟨i,t,rfl⟩
  · exact ⟨p,h,s,rfl,by simpa [record] using m⟩
  · simp [tag] at m

theorem success : contrast (team d) (fun _ => none) P := by
  rw [← full]
  obtain ⟨p,h⟩ := d.live
  obtain ⟨k,b⟩ := (d.core p h).2.1
  constructor
  · refine ⟨⟨_,.inl ⟨p,h,start _ _,rfl⟩⟩,trivial,k,d.pick p,by simp [record],?_⟩
    exact fun r => b ((d.spec p h k).mp r)
  · rintro ⟨a,u⟩ _ i ⟨x,m,f⟩
    obtain ⟨r,v,s,rfl,rfl⟩ := readAt d u m
    obtain ⟨q,g,c,j,l,t⟩ := (d.core r v).2.2 i (fun z => f ((d.spec r v i).mpr z))
    let z := flip (r,j) s
    let y := flip (q,j) z
    exact ⟨⟨_,.inr ⟨j,z,rfl⟩⟩,trivial,(link d).mpr ⟨l,rfl⟩,
      ⟨_,.inl ⟨q,g,y,rfl⟩⟩,trivial,(link d).mpr ⟨t,(undo (q,j) z).symm⟩,
      d.pick q,by simp [record],(d.spec q g i).mpr c⟩

def active (S : Set (Row K E W)) (x : Need K n) :=
  x.p ∈ d.D ∧ record d x.p x.s ∈ S

variable {S : Set (Row K E W)}

theorem follow (sub : S ⊆ team d) (h : contrast S (fun _ => none) P)
    (x : Need K n) (u : active d S x) :
    ∃ y, active d S y ∧ step x y := by
  have c := ((full S _ P).mpr h).2
  obtain ⟨⟨a,ha⟩,_,l,⟨y,hy⟩,_,r,b,m,t⟩ :=
    c ⟨_,u.2⟩ trivial x.k ⟨d.pick x.p,by simp [record],
      fun z => x.missing ((d.spec x.p u.1 x.k).mp z)⟩
  obtain ⟨q,v,s,rfl,rfl⟩ := readAt d (sub hy) m
  have pos := (d.spec q v x.k).mp t
  change a ≤ record d x.p x.s at l
  change a ≤ record d q s at r
  rcases sub ha with ⟨p,_,z,rfl⟩|⟨j,z,rfl⟩
  · have f : d.pick p = d.pick x.p := by
      simpa [record] using l.2 none (d.pick p) (by simp [record])
    have g : d.pick p = d.pick q := by
      simpa [record] using r.2 none (d.pick p) (by simp [record])
    apply False.elim
    apply x.missing
    apply (d.spec x.p u.1 x.k).mp
    rw [← f,g]
    exact (d.spec q v x.k).mpr pos
  · obtain ⟨e,rfl⟩ := (link d).mp l
    obtain ⟨f,g⟩ := (link d).mp r
    refine ⟨⟨q,s,j,f⟩,⟨v,hy⟩,pos,e,?_⟩
    change s = flip (q,j) (flip (x.p,j) x.s)
    rw [g,undo (q,j) s]

end
end Elliott2023.Reach.ProfileTeam
