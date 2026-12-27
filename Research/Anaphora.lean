module

public import Research.Joint

/-! Binding and the positive free-choice inference for a strict pronoun. -/
@[expose] public section
open DynamicSemantics BilateralUpdate
namespace Elliott2023.Reach.Joint

variable {W V E : Type*} [DecidableEq V] (x : V)
    (R B : E → W → Prop) (s : Set (Pt W V E))

noncomputable def testAt : Model W V E := prune (pred1 R x)
noncomputable def someR : Model W V E := introduce x (testAt x R)

theorem binding (q : Pt W V E) :
    q ∈ (thenDo (someR x R) (testAt x B)).run.positive s ↔
      ∃ p ∈ s, ∃ d, q = p.update x (.some d) ∧ R d p.world ∧ B d p.world := by
  simp only [thenDo,someR,introduce,testAt,prune,positive_conj,Repair.someAt,exists_]
  constructor
  · intro h
    obtain ⟨m,d,k,b⟩ := mem_positive_pred1.mp h
    obtain ⟨⟨p,t,a,rfl⟩,e,l,r⟩ := mem_positive_pred1.mp m
    obtain rfl : e = a := by simpa using l
    obtain rfl : d = e := by simpa using k
    exact ⟨p,t,d,rfl,r,b⟩
  · rintro ⟨p,t,d,rfl,r,b⟩
    exact mem_positive_pred1.mpr ⟨mem_positive_pred1.mpr
      ⟨⟨p,t,d,rfl⟩,d,by simp,r⟩,d,by simp,b⟩

theorem absent [Nonempty E] (p : Pt W V E) :
    p ∈ (someR x R).run.negative s ↔ p ∈ s ∧ ∀ d, ¬ R d p.world := by
  constructor
  · intro h
    refine ⟨h.1.1,fun d r => ?_⟩
    have e : ((pred1 R x).positive (State.randomAssign ({p} : Set (Pt W V E)) x)).Nonempty :=
      ⟨_,mem_positive_pred1.mpr ⟨⟨p,rfl,d,rfl⟩,d,by simp,r⟩⟩
    exact e.ne_empty h.1.2.1
  · rintro ⟨t,n⟩
    let T := State.randomAssign ({p} : Set (Pt W V E)) x
    have z : (pred1 R x).positive T = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro q h
      obtain ⟨⟨i,rfl,_,rfl⟩,d,_,r⟩ := mem_positive_pred1.mp h
      exact n d r
    obtain ⟨d⟩ := ‹Nonempty E›
    have no (a : Pt W V E) (h : a ∈ (pred1 R x).positive (State.randomAssign s x)) :
        a.world ≠ p.world := by
      obtain ⟨_,e,_,r⟩ := mem_positive_pred1.mp h
      intro k
      exact n e (k ▸ r)
    refine ⟨⟨t,z,p.update x (.some d),mem_negative_pred1.mpr
      ⟨⟨p,rfl,d,rfl⟩,d,by simp,n d⟩,?_,?_⟩,fun h => no p h rfl,?_⟩
    · change _ ∉ (pred1 R x).positive T
      simp [z]
    · intro _ _ _ a h
      exact False.elim (Set.eq_empty_iff_forall_notMem.mp z a h)
    · intro i _ k a h l
      exact no a h ((Possibility.le_def.mp l).1.symm.trans (Possibility.le_def.mp k).1)

theorem anaphoric [Nonempty E] (fresh : State.Novel s x) (q : Pt W V E) :
    q ∈ (might (alt (deny (someR x R)) (testAt x B))).run.positive s ↔
      q ∈ s ∧ (∃ i ∈ s, ∀ d, ¬ R d i.world) ∧ (∃ j ∈ s, ∃ d, R d j.world ∧ B d j.world) := by
  rw [choice]
  let f := (deny (someR x R)).run
  let g := (testAt x B).run
  have missing {T : Set (Pt W V E)} (h : T ⊆ s) : g.positive T = ∅ ∧ g.negative T = ∅ := by
    constructor
    · apply Set.eq_empty_of_forall_notMem
      intro p t
      obtain ⟨m,_,d,_⟩ := mem_positive_pred1.mp t
      exact fresh p (h m) d.fst
    · apply Set.eq_empty_of_forall_notMem
      intro p t
      obtain ⟨m,_,d,_⟩ := mem_negative_pred1.mp t.1
      exact fresh p (h m) d.fst
  obtain ⟨l,r⟩ := missing (T := f.positive s) (fun _ h => h.1.1)
  have u := (missing (T := f.unknownUpdate s) (fun _ h => h.1)).1
  have left : Repair.armL f g s = f.positive s := by
    unfold Repair.armL unknownUpdate
    rw [l,r]
    ext p
    simp
  have right : Repair.armR f g s = (thenDo (someR x R) (testAt x B)).run.positive s := by
    unfold Repair.armR
    rw [l,u,Set.empty_union,Set.union_empty]
    exact (positive_conj (φ := (someR x R).run) (ψ := g) (s := s)).symm
  rw [left,right]
  change q ∈ s ∧ ((someR x R).run.negative s).Nonempty ∧ _ ↔ _
  constructor
  · rintro ⟨t,⟨i,m⟩,j,h⟩
    obtain ⟨p,a,d,_,b⟩ := (binding x R B s j).mp h
    exact ⟨t,⟨i,(absent x R s i).mp m⟩,p,a,d,b⟩
  · rintro ⟨t,⟨i,m⟩,p,a,d,b⟩
    exact ⟨t,⟨i,(absent x R s i).mpr m⟩,_,(binding x R B s _).mpr ⟨p,a,d,rfl,b⟩⟩

end Elliott2023.Reach.Joint

namespace Elliott2023.Reach.Joint
variable {W V E : Type*}

/-- The two branches are evaluated on complementary static restrictions.
Both might operators return their full input on success. -/
noncomputable def splitTest (A : W → Prop) (f g : Model W V E) :=
  thenDo (might (thenDo (fact A) f)) (might (thenDo (fact (fun w => ¬ A w)) g))

theorem split_iff (A : W → Prop) (f g : Model W V E) (s : Set (Pt W V E)) (q) :
    q ∈ (splitTest A f g).run.positive s ↔ q ∈ s ∧
      (f.run.positive {p ∈ s | A p.world}).Nonempty ∧
      (g.run.positive {p ∈ s | ¬ A p.world}).Nonempty := by
  let l := thenDo (fact A) f
  let r := thenDo (fact (fun w => ¬ A w)) g
  have eq (C : W → Prop) (m : Model W V E) :
      (thenDo (fact C) m).run.positive s = m.run.positive {p ∈ s | C p.world} := by
    change ((fact C).run ⊙ m.run).positive s = _
    rw [positive_conj]
    congr 1
    ext p
    exact mem_positive_atom
  change q ∈ ((might l).run ⊙ (might r).run).positive s ↔ _
  rw [positive_conj,possibility]
  have same (h : (l.run.positive s).Nonempty) : (might l).run.positive s = s := by
    ext p
    exact ⟨fun a => a.1,fun t => ⟨t,h⟩⟩
  rw [← eq A f,← eq (fun w => ¬ A w) g]
  constructor
  · rintro ⟨⟨t,h⟩,k⟩
    rw [same h] at k
    exact ⟨t,h,k⟩
  · rintro ⟨t,h,k⟩
    exact ⟨⟨t,h⟩,by rwa [same h]⟩

end Elliott2023.Reach.Joint

namespace Elliott2023.Reach.Joint
variable {W V E : Type*} [DecidableEq V] [Nonempty E]

/-- At the level of positive updates, the anaphoric free-choice test
equals the actual sequential conjunction of the two possibility claims.
The second claim introduces its own referent for the pronoun. -/
theorem free_choice (x : V) (R B : E → W → Prop) (s : Set (Pt W V E))
    (fresh : State.Novel s x) :
    (might (alt (deny (someR x R)) (testAt x B))).run.positive s =
    (thenDo (might (deny (someR x R)))
      (might (thenDo (someR x R) (testAt x B)))).run.positive s := by
  let f := deny (someR x R)
  let g := thenDo (someR x R) (testAt x B)
  have left : (f.run.positive s).Nonempty ↔ ∃ i ∈ s, ∀ d, ¬ R d i.world :=
    ⟨fun ⟨i,m⟩ => ⟨i,(absent x R s i).mp m⟩,fun ⟨i,m⟩ => ⟨i,(absent x R s i).mpr m⟩⟩
  have right : (g.run.positive s).Nonempty ↔ ∃ j ∈ s, ∃ d, R d j.world ∧ B d j.world := by
    constructor
    · rintro ⟨q,h⟩
      obtain ⟨i,t,d,_,b⟩ := (binding x R B s q).mp h
      exact ⟨i,t,d,b⟩
    · rintro ⟨i,t,d,b⟩
      exact ⟨_,(binding x R B s _).mpr ⟨i,t,d,rfl,b⟩⟩
  have same (h : (f.run.positive s).Nonempty) : (might f).run.positive s = s := by
    ext p
    exact ⟨fun a => a.1,fun t => ⟨t,h⟩⟩
  ext q
  rw [anaphoric x R B s fresh,← left,← right]
  change _ ↔ q ∈ ((might f).run ⊙ (might g).run).positive s
  rw [positive_conj,possibility]
  constructor
  · rintro ⟨t,h,k⟩
    exact ⟨⟨t,h⟩,by rwa [same h]⟩
  · rintro ⟨⟨t,h⟩,k⟩
    rw [same h] at k
    exact ⟨t,h,k⟩

end Elliott2023.Reach.Joint
