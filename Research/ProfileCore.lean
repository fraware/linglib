import Research.ReferenceXV

open DynamicSemantics
namespace Elliott2023.Reach.ProfileCore
open Joint Gaps StrictXIV LexicalXV ReferenceXV

variable {K E W V : Type}

/-- Profiles in a single world. Every missing positive must be available
from another surviving profile with a shared negative. -/
def viable (A : Set K → Prop) (D : Set (Set K)) :=
  ∀ p ∈ D, A p ∧ (∃ k, k ∉ p) ∧
    ∀ k, k ∉ p → ∃ q ∈ D, k ∈ q ∧ ∃ j, j ∉ p ∧ j ∉ q

def realized (P : K → E → W → Prop) (w : W) (p : Set K) :=
  ∃ e, p = {k | P k e w}

def obstruction (P : K → E → W → Prop) :=
  ∃ w D, Set.Nonempty D ∧ viable (realized P w) D

theorem extract (T : Set (Pt W V E)) (v : V) (P : K → E → W → Prop)
    (h : win (signs T (fun _ => v) P) Set.univ)
    (nt : ¬ triple (signs T (fun _ => v) P)) : obstruction P := by
  let f := signs T (fun _ => v) P
  let profile (x : ↥T) := {k | f.yes x k}
  obtain ⟨⟨x,_,k,d⟩,c⟩ := h
  let D := {p | ∃ a : ↥T, a.val.world = x.val.world ∧ (∃ j, f.no a j) ∧ p = profile a}
  refine ⟨x.val.world,D,⟨profile x,x,rfl,⟨k,d⟩,rfl⟩,?_⟩
  rintro _ ⟨a,w,⟨j,e,m,n⟩,rfl⟩
  have eq : ∀ i, i ∈ profile a ↔ P i e a.val.world := by
    intro i
    constructor
    · rintro ⟨b,t,u⟩
      cases Part.mem_unique m t
      exact u
    · exact fun u => ⟨e,m,u⟩
  refine ⟨⟨e,?_⟩,⟨j,fun t => n ((eq j).mp t)⟩,?_⟩
  · rw [← w]
    exact Set.ext eq
  intro i b
  have neg : f.no a i := ⟨e,m,fun t => b ((eq i).mpr t)⟩
  obtain ⟨p,_,l,y,_,r,t⟩ := c a trivial i neg
  have miss : ∃ z, z ∉ profile a ∧ z ∉ profile y := by
    by_contra absent
    apply nt
    apply pair l r neg
    intro z
    by_cases q : z ∈ profile a
    · exact .inl q
    · exact .inr (Classical.byContradiction fun u => absent ⟨z,q,u⟩)
  obtain ⟨z,na,ny⟩ := miss
  have noY : f.no y z := by
    obtain ⟨b',m',_⟩ := t
    exact ⟨b',m',fun u => ny ⟨b',m',u⟩⟩
  change p.val ≤ a.val at l
  change p.val ≤ y.val at r
  exact ⟨profile y,⟨y,r.1.symm.trans (l.1.trans w),⟨z,noY⟩,rfl⟩,t,z,na,ny⟩

theorem bounded (T : Set (Pt W V E)) (v : V) (P : K → E → W → Prop)
    (b : ¬ obstruction P) (h : contrast T (fun _ => v) P) :
    ∃ x ∈ T, ∃ a ∈ T, ∃ y ∈ T, contrast {x,a,y} (fun _ => v) P := by
  have t : triple (signs T (fun _ => v) P) :=
    Classical.byContradiction fun nt => b (extract T v P ((full T _ P).mpr h) nt)
  obtain ⟨x,a,y,u⟩ := t
  refine ⟨x,x.property,a,a.property,y,y.property,?_⟩
  simpa only [Set.image_insert_eq,Set.image_singleton] using
    (restrict T (fun _ => v) P {x,a,y}).mp u

/-- Deletion certificates rule out every nonempty viable set. -/
theorem eliminate {A : Set K → Prop} (level : Set K → Nat)
    (cert : ∀ p, A p → (∃ k, k ∉ p) → ∃ k, k ∉ p ∧
      ∀ q, A q → k ∈ q → (∃ j, j ∉ p ∧ j ∉ q) → level q < level p)
    {D} (h : viable A D) : ¬ Set.Nonempty D := by
  rintro ⟨p,hp⟩
  obtain ⟨n,⟨a,t,rfl⟩,m⟩ := Nat.lt_wfRel.wf.has_min (level '' D) ⟨_,p,hp,rfl⟩
  obtain ⟨u,v,s⟩ := h a t
  obtain ⟨k,b,c⟩ := cert a u v
  obtain ⟨q,f,j,g⟩ := s k b
  exact m _ ⟨q,f,rfl⟩ (c q (h q f).1 j g)

end Elliott2023.Reach.ProfileCore
