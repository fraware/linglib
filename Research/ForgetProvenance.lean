import Research.ProfileDichotomy

open DynamicSemantics
namespace Elliott2023.Reach.ForgetProvenance
open Joint ReferenceXV StrictXIV
variable {W E V K : Type} (T : Set (Pt W V E)) (v : V) (P : K → E → W → Prop)

def project (p : Pt W V E) : Pt W Unit E := ⟨p.world,fun _ => p.assignment v⟩

/-- On erasing all fields except the argument, some success remains
on at most two rows plus one positive witness per test. -/
theorem compress [Finite K] (h : contrast T (fun _ => v) P) :
    ∃ S ⊆ project v '' T, S.Finite ∧ S.ncard ≤ Nat.card K + 2 ∧
      contrast S (fun _ => ()) P := by
  obtain ⟨⟨x,_,k,d⟩,c⟩ := (full T _ P).mpr h
  obtain ⟨a,_,l,y,_,r,t⟩ := c x trivial k d
  change a.val ≤ x.val at l
  change a.val ≤ y.val at r
  have blank (e) (m : e ∈ a.val.assignment v) : False := by
    obtain ⟨b,hb,u⟩ := d
    obtain ⟨z,hz,g⟩ := t
    cases Part.mem_unique (l.2 v e m) hb
    cases Part.mem_unique (r.2 v e m) hz
    rw [← r.1,l.1] at g
    exact u g
  have low (p : ↥T) (w : p.val.world = x.val.world) :
      project v a.val ≤ project v p.val :=
    Possibility.le_def.mpr ⟨l.1.trans w.symm,fun _ e m => (blank e m).elim⟩
  have all (j) : ∃ z : ↥T, project v a.val ≤ project v z.val ∧
      (signs T (fun _ => v) P).yes z j := by
    obtain ⟨e,m,_⟩ := d
    by_cases q : P j e x.val.world
    · exact ⟨x,low x rfl,e,m,q⟩
    obtain ⟨p,_,b,z,_,g,f⟩ := c x trivial j ⟨e,m,q⟩
    change p.val ≤ x.val at b
    change p.val ≤ z.val at g
    exact ⟨z,low z (g.1.symm.trans b.1),f⟩
  obtain ⟨z,b⟩ := Classical.axiomOfChoice all
  let f (i : K) := project v (z i).val
  let S := insert (project v a.val) (insert (project v x.val) (Set.range f))
  refine ⟨S,?_,((Set.finite_range f).insert _).insert _,?_,?_⟩
  · rintro _ (rfl|rfl|⟨j,rfl⟩)
    · exact ⟨_,a.property,rfl⟩
    · exact ⟨_,x.property,rfl⟩
    · exact ⟨_,(z j).property,rfl⟩
  · have u := Set.ncard_insert_le (project v a.val) (insert (project v x.val) (Set.range f))
    have w := Set.ncard_insert_le (project v x.val) (Set.range f)
    have g := Nat.card_le_card_of_surjective (Set.rangeFactorization f) Set.rangeFactorization_surjective
    rw [Nat.card_coe_set_eq] at g
    unfold S
    omega
  · rw [← full]
    have ha : project v a.val ∈ S := .inl rfl
    have hx : project v x.val ∈ S := .inr (.inl rfl)
    refine ⟨⟨⟨_,hx⟩,trivial,k,d⟩,?_⟩
    rintro ⟨p,hp⟩ _ j _
    have hz : f j ∈ S := .inr (.inr ⟨j,rfl⟩)
    refine ⟨⟨_,ha⟩,trivial,?_,⟨_,hz⟩,trivial,(b j).1,(b j).2⟩
    change project v a.val ≤ p
    rcases hp with rfl|rfl|⟨i,rfl⟩
    · exact le_rfl
    · exact low x rfl
    · exact (b i).1

end Elliott2023.Reach.ForgetProvenance
