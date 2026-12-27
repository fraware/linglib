import Research.LexicalXV

open DynamicSemantics BilateralUpdate
namespace Elliott2023.Reach.ReferenceXV
open Gaps Joint StrictXIV LexicalXV
variable {W V E K : Type} (T : Set (Pt W V E)) (slot : K → V) (P : K → E → W → Prop)

/-- Re-evaluate the atomic updates on the selected input. -/
def contrast (S : Set (Pt W V E)) (v : K → V) (Q : K → E → W → Prop) :=
  (∃ k, ∃ p, p ∈ (pred1 (Q k) (v k)).negative S) ∧
  ∀ k p, p ∉ (prune (pred1 (Q k) (v k))).run.negative S

theorem restrict (s : Set (↥T)) :
    win (signs T slot P) s ↔ contrast (Subtype.val '' s) slot P := by
  constructor
  · rintro ⟨⟨x,hx,k,d⟩,c⟩
    refine ⟨⟨k,x.val,mem_negative_pred1.mpr ⟨⟨x,hx,rfl⟩,d⟩⟩,?_⟩
    rintro j p ⟨b,_,u⟩
    obtain ⟨⟨i,hi,rfl⟩,n⟩ := mem_negative_pred1.mp b
    obtain ⟨a,ha,l,y,hy,r,t⟩ := c i hi j n
    exact u _ ⟨a,ha,rfl⟩ l _ (mem_positive_pred1.mpr ⟨⟨y,hy,rfl⟩,t⟩) r
  · rintro ⟨⟨k,p,b⟩,h⟩
    obtain ⟨⟨x,hx,rfl⟩,d⟩ := mem_negative_pred1.mp b
    refine ⟨⟨x,hx,k,d⟩,?_⟩
    intro i hi j n
    by_contra e
    apply h j i.val
    refine ⟨mem_negative_pred1.mpr ⟨⟨i,hi,rfl⟩,n⟩,
      fun t => (signs T slot P).disjoint i j n (mem_positive_pred1.mp t).2,?_⟩
    rintro _ ⟨a,ha,rfl⟩ l y t r
    obtain ⟨⟨z,hz,rfl⟩,q⟩ := mem_positive_pred1.mp t
    exact e ⟨a,ha,l,z,hz,r,q⟩

theorem full : win (signs T slot P) Set.univ ↔ contrast T slot P := by
  rw [restrict]
  have eq : Subtype.val '' (Set.univ : Set (↥T)) = T := by
    ext x
    exact ⟨fun ⟨y,_,e⟩ => e ▸ y.property,fun h => ⟨⟨x,h⟩,trivial,rfl⟩⟩
  rw [eq]

/-- Every denial needs a genuinely unresolved predecessor for that test. -/
theorem gap {I : Type} [PartialOrder I] {f : Signs I K}
    (w : win f Set.univ) :
    ∃ a k, ¬ f.yes a k ∧ ¬ f.no a k := by
  obtain ⟨⟨x,_,k,d⟩,c⟩ := w
  obtain ⟨a,_,l,y,_,r,t⟩ := c x trivial k d
  exact ⟨a,k,fun p => f.disjoint x k d (f.up l p),fun p => f.disjoint y k (f.down r p) t⟩

/-- Under one possible gap the supporting ancestor resolves all other tests. -/
theorem one {I : Type} [PartialOrder I] {f : Signs I K}
    (wf : WellFounded ((· < ·) : I → I → Prop))
    (lim : ∀ a, floorRow a → ∀ k, ¬ f.yes a k → ¬ f.no a k →
      ∀ j, j ≠ k → f.yes a j ∨ f.no a j)
    (w : win f Set.univ) : triple f := by
  obtain ⟨⟨x,_,k,d⟩,c⟩ := w
  obtain ⟨a,y,m,l,r,t⟩ := block wf c d
  apply pair l r d
  intro j
  by_cases z : j = k
  · exact .inr (z.symm ▸ t)
  exact .inl (f.up l ((lim a m k (fun p => f.disjoint x k d (f.up l p))
    (base c m k) j z).resolve_right (base c m j)))


/-- Lexical obstruction stated entirely in terms of native reevaluation. -/
theorem collapse (v : V) (Q : Fin 3 → E → W → Prop)
    (missing : ¬ ∃ world, ∀ k, ∃ e, Q k e world ∧ ∀ j, j ≠ k → ¬ Q j e world)
    (h : contrast T (fun _ => v) Q) :
    ∃ x ∈ T, ∃ a ∈ T, ∃ y ∈ T, contrast {x,a,y} (fun _ => v) Q := by
  have t : triple (tests T v Q) := Classical.byContradiction fun nt =>
    missing (profiles T v Q ((full T _ Q).mpr h) nt)
  obtain ⟨x,a,y,u⟩ := t
  refine ⟨x,x.property,a,a.property,y,y.property,?_⟩
  simpa only [Set.image_insert_eq,Set.image_singleton] using
    (restrict T (fun _ => v) Q {x,a,y}).mp u

end Elliott2023.Reach.ReferenceXV
