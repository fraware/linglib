import Research.BoxTests

/- Finite-carrier specialization of Research.Miss. The finite domain includes zero. -/

open DynamicSemantics BilateralUpdate
namespace Elliott2023.Reach.FiniteFilter
open Joint

variable {bound : Nat}
local notation "Ent" => Fin (bound+1)
local notation "Point" => Pt Unit Bool Ent
local notation "M" => Model Unit Bool Ent
noncomputable section

def base (i : Ent) : Point := ⟨(), fun b => if b then .none else .some i⟩
def enc (s : Ent → Prop) : Set Point := {p | ∃ i, s i ∧ p = base i}
def same : M := prune (pred2 (fun x z _ => x = z) false true)
variable (R : Fin (bound+1) → Fin (bound+1) → Prop)
def rel : M := prune (pred2 (fun z x _ => R z x) true false)
def inner := introduce false (rel R)
def body := thenDo same (inner R)
def query := introduce true (body R)

theorem index (i j : Ent) : base i ≤ base j → i = j := by
  intro t
  have v := (Possibility.le_def.mp t).2 false i (by simp [base])
  simpa [base] using v

theorem ancestor (i j k : Ent) :
    base i ≤ ((base j).update true (.some j)).update false (.some k) ↔ i = k := by
  constructor
  · intro h
    have t := (Possibility.le_def.mp h).2 false i (by simp [base])
    simpa using t
  · rintro rfl
    refine Possibility.le_def.mpr ⟨rfl,?_⟩
    intro b d t
    cases b <;> simp [base] at t ⊢
    exact t

theorem outputs (s : Set Point) (p : Point) :
    p ∈ (query R).run.positive s ↔
      ∃ q ∈ s, ∃ j k, j ∈ q.assignment false ∧ R j k ∧
        p = (q.update true (.some j)).update false (.some k) := by
  change p ∈ (((same (bound := bound)).run ⊙ (inner R).run).positive (State.randomAssign s true)) ↔ _
  rw [positive_conj]
  change p ∈ (pred2 (fun z x _ => R z x) true false).positive
    (State.randomAssign ((pred2 (fun x z _ => x = z) false true).positive
      (State.randomAssign s true)) false) ↔ _
  rw [mem_positive_pred2]
  constructor
  · rintro ⟨⟨q,h,k,rfl⟩,u⟩
    obtain ⟨⟨i,t,j,rfl⟩,v⟩ := mem_positive_pred2.mp h
    simp at u v
    exact ⟨i,t,j,k,v,u,rfl⟩
  · rintro ⟨q,t,j,k,v,u,rfl⟩
    exact ⟨⟨_,mem_positive_pred2.mpr ⟨⟨q,t,j,rfl⟩,by simp [v]⟩,k,rfl⟩,by simp [u]⟩

set_option maxHeartbeats 800000 in
theorem localDenial (i : Ent) (h : ∀ k, ¬ R i k) :
    ((body R).run.negative (State.randomAssign ({base i} : Set Point) true)).Nonempty := by
  let s := State.randomAssign ({base i} : Set Point) true
  let p := (base i).update true (.some i)
  have no : ((same (bound := bound)).run ⊙ (inner R).run).positive s = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro q t
    obtain ⟨_,rfl,j,k,v,u,_⟩ := (outputs R {base i} q).mp t
    have e : j = i := by simpa [base] using v
    exact h k (e ▸ u)
  have a : p ∈ (same (bound := bound)).run.positive s := by
    change p ∈ (pred2 (fun x z : Ent => fun _ : Unit => x = z) false true).positive s
    rw [mem_positive_pred2]
    exact ⟨⟨base i,rfl,i,rfl⟩,i,by simp [p,base],i,by simp [p],rfl⟩
  have empty (t : Set Point) (sub : ∀ q ∈ t, i ∈ q.assignment true) :
      (rel R).run.positive (State.randomAssign t false) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro q b
    change q ∈ (pred2 (fun z x => fun _ : Unit => R z x) true false).positive (State.randomAssign t false) at b
    obtain ⟨⟨r,c,d,rfl⟩,j,v,k,_,u⟩ := mem_positive_pred2.mp b
    have e := Part.mem_unique v (show i ∈ (r.update false (.some d)).assignment true by
      simpa using sub r c)
    exact h k (e ▸ u)
  have single := empty {p} (by rintro _ rfl; simp [p])
  have all := empty ((same (bound := bound)).run.positive s) (by
    intro q t
    change q ∈ (pred2 (fun x z : Ent => fun _ : Unit => x = z) false true).positive s at t
    obtain ⟨⟨_,rfl,d,rfl⟩,j,v,k,u,rfl⟩ := mem_positive_pred2.mp t
    simp [base] at v u ⊢
    exact v.symm.trans u)
  have miss : ((rel R).run.negative (State.randomAssign ({p} : Set Point) false)).Nonempty := by
    refine ⟨p.update false (.some 0),mem_negative_pred2.mpr
      ⟨⟨p,rfl,0,rfl⟩,i,by simp [p],0,by simp,h 0⟩,?_,?_⟩
    · exact fun h0 => Set.notMem_empty _ (single.subset h0)
    · intro _ _ _ _ z
      exact (Set.notMem_empty _ (single.subset z)).elim
  have d : p ∈ (inner R).run.negative ((same (bound := bound)).run.positive s) := by
    refine ⟨⟨a,single,miss⟩,?_,?_⟩
    · exact fun h0 => Set.notMem_empty _ (all.subset h0)
    · intro _ _ _ _ z
      exact (Set.notMem_empty _ (all.subset z)).elim
  refine ⟨p,?_,?_,?_⟩
  · rw [BoxTests.cells]
    exact .inl (.inr d)
  · exact fun h0 => Set.notMem_empty _ (no.subset h0)
  · intro _ _ _ _ z
    exact (Set.notMem_empty _ (no.subset z)).elim

theorem filter (s : Ent → Prop) :
    (deny (query R)).run.positive (enc s) =
      enc (fun i => s i ∧ (∀ k, ¬ R i k) ∧ ∀ j, s j → ¬ R j i) := by
  ext p
  constructor
  · rintro ⟨⟨⟨i,t,rfl⟩,e,_⟩,_,b⟩
    refine ⟨i,⟨t,?_,?_⟩,rfl⟩
    · intro k u
      exact Set.notMem_empty _ (e.subset ((outputs R {base i} _).mpr
        ⟨base i,rfl,i,k,by simp [base],u,rfl⟩))
    · intro j v u
      exact b (base i) ⟨i,t,rfl⟩ le_rfl _ ((outputs R (enc s) _).mpr
        ⟨base j,⟨j,v,rfl⟩,j,i,by simp [base],u,rfl⟩) ((ancestor _ _ _).mpr rfl)
  · rintro ⟨i,⟨t,h,b⟩,rfl⟩
    have no (q) (a : q ∈ (query R).run.positive (enc s)) (k : base i ≤ q) : False := by
      obtain ⟨_,⟨j,v,rfl⟩,l,d,c,u,rfl⟩ := (outputs R _ _).mp a
      have e : l = j := by simpa [base] using c
      subst l
      exact b j v (((ancestor _ _ _).mp k).symm ▸ u)
    refine ⟨⟨⟨i,t,rfl⟩,?_,localDenial R i h⟩,fun a => no _ a le_rfl,?_⟩
    · apply Set.eq_empty_of_forall_notMem
      intro q a
      obtain ⟨_,rfl,j,k,c,u,_⟩ := (outputs R {base i} q).mp a
      exact h k ((show j = i by simpa [base] using c) ▸ u)
    · rintro _ ⟨j,_,rfl⟩ k q a z
      obtain rfl := index j i k
      exact no q a z

end
end Elliott2023.Reach.FiniteFilter

