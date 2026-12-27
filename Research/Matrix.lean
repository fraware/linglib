import Research.Prefix
import Research.BoxTests
import Research.Anaphora

open DynamicSemantics BilateralUpdate
namespace Elliott2023.Reach.Matrix
open Joint Prefix
variable {W V : Type} {s : Set (Point W V)} {m n : Model W V Bool}
    {P Q : Point W V → Prop}

def flat (s : Set (Point W V)) (m : Model W V Bool) (P : Point W V → Prop) :=
  ∀ t ⊆ s, m.run.positive t = {p ∈ t | P p} ∧ m.run.negative t = {p ∈ t | ¬ P p}

theorem certify (u : unique s) (h : flat s m P) : correct s m P := by
  intro t a
  have r (F : Point W V → Prop) : realizes t {p ∈ t | F p} F := by
    refine ⟨fun p b => ⟨p,b.1,le_rfl⟩,?_⟩
    intro p b
    constructor
    · rintro ⟨q,⟨c,d⟩,k⟩
      exact (u p (a b) q (a c) q k le_rfl).symm ▸ d
    · exact fun d => ⟨p,⟨b,d⟩,le_rfl⟩
  rw [(h t a).1,(h t a).2]
  exact ⟨r _,r _⟩

theorem priority (f : BilateralUpdate W V Bool) (u : unique s) (t : Set (Point W V))
    (a : t ⊆ s) (x : f.positive t = {p ∈ t | P p})
    (y : f.negative t = {p ∈ t | ¬ P p}) :
    (prune f).run.negative t = {p ∈ t | ¬ P p} := by
  ext p
  simp only [prune,x,y,Set.mem_ofPred_eq]
  constructor
  · exact fun h => h.1
  · rintro ⟨c,d⟩
    refine ⟨⟨c,d⟩,fun h => d h.2,?_⟩
    rintro i r l j ⟨v,w⟩ k
    have e := u i (a r) p (a c) p l le_rfl
    have z := u i (a r) j (a v) j k le_rfl
    exact d (e ▸ (z.symm ▸ w : P i))

theorem literal (x : V) (u : unique s) (d : ∀ i ∈ s, ∃ b, b ∈ i.assignment x) :
    flat s (testAt x (fun b _ => b = true)) (fun p => true ∈ p.assignment x) := by
  intro t a
  let f : BilateralUpdate W V Bool := pred1 (fun b _ => b = true) x
  have one : f.positive t = {p ∈ t | true ∈ p.assignment x} := by ext; simp [f]
  have two : f.negative t = {p ∈ t | ¬ true ∈ p.assignment x} := by
    ext p
    unfold f
    rw [mem_negative_pred1]
    constructor
    · rintro ⟨r,b,k,v⟩
      exact ⟨r,fun z => v (Part.mem_unique k z)⟩
    · rintro ⟨r,v⟩
      obtain ⟨b,e⟩ := d p (a r)
      exact ⟨r,b,e,fun h => v (h ▸ e)⟩
  exact ⟨one,priority f u t a one two⟩

theorem flip (h : flat s m P) : flat s (deny m) (fun p => ¬ P p) := by
  intro t a
  exact ⟨(h t a).2,by simpa only [deny,negative_neg,not_not] using (h t a).1⟩

theorem total (h : flat s m P) (t) (a : t ⊆ s) : m.run.unknownUpdate t = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro p b
  by_cases z : P p
  · exact b.2.1 (mem_lowerClosure.mpr ⟨p,by rw [(h t a).1]; exact ⟨b.1,z⟩,le_rfl⟩)
  · exact b.2.2 (mem_lowerClosure.mpr ⟨p,by rw [(h t a).2]; exact ⟨b.1,z⟩,le_rfl⟩)

theorem both (u : unique s) (h : flat s m P) (k : flat s n Q) :
    flat s (thenDo m n) (fun p => P p ∧ Q p) := by
  intro t a
  have l : m.run.positive t ⊆ s := by rw [(h t a).1]; exact fun _ v => a v.1
  have r : m.run.negative t ⊆ s := by rw [(h t a).2]; exact fun _ v => a v.1
  have x : (m.run ⊙ n.run).positive t = {p ∈ t | P p ∧ Q p} := by
    rw [positive_conj,(k _ l).1,(h t a).1]
    ext
    simp [and_assoc]
  have y : (m.run ⊙ n.run).negative t = {p ∈ t | ¬ (P p ∧ Q p)} := by
    rw [BoxTests.cells,total h t a,total k _ r,(k _ r).1,(k _ r).2,(k _ l).2,
      (k ∅ (Set.empty_subset _)).2,(h t a).1,(h t a).2]
    ext p
    simp only [Set.mem_union,Set.mem_ofPred_eq,Set.notMem_empty]
    tauto
  exact ⟨x,priority _ u _ a x y⟩

/-- Original reading at the full gate witness. -/
theorem original (gate body : BilateralUpdate W V Bool) (h : gate.positive s = s)
    (a : s.Nonempty) : ((~((~gate) ⊙ body)).positive s).Nonempty := by
  rw [positive_neg,BoxTests.cells,negative_neg,h]
  obtain ⟨p,t⟩ := a
  by_cases x : (body.positive s).Nonempty
  · obtain ⟨q,v⟩ := x
    exact ⟨q,.inl (.inl (.inl (.inl v)))⟩
  by_cases y : (body.negative s).Nonempty
  · obtain ⟨q,v⟩ := y
    exact ⟨q,.inl (.inl (.inl (.inr v)))⟩
  refine ⟨p,.inl (.inl (.inr ⟨t,?_,?_⟩))⟩
  · rintro ⟨q,v,_⟩
    exact x ⟨q,v⟩
  · rintro ⟨q,v,_⟩
    exact y ⟨q,v⟩

/-- A closed game on a nonempty subteam of a gate with no certified
positive output. A successful revised output means the game is false. -/
theorem finalGate (gate : Model W V Bool) (a : s.Nonempty)
    (h : gate.run.positive s = ∅) (b : gate.run.negative s = s ∨ gate.run.negative s = ∅)
    (c : correct s m P) (T : Prop) (closed : ∀ i ∈ s, P i ↔ T) :
    ((deny (thenDo (deny gate) m)).run.positive s).Nonempty ↔ ¬ T := by
  have none (t) (d : t ⊆ s) (z : T) : m.run.negative t = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro q v
    obtain ⟨i,u,l⟩ := (c t d).2.1 q v
    exact ((c t d).2.2 i u).mp ⟨q,v,l⟩ ((closed i (d u)).mpr z)
  have ep : m.run.positive ∅ = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro q v
    obtain ⟨i,u,_⟩ := (c ∅ (Set.empty_subset _)).1.1 q v
    exact u
  have en : m.run.negative ∅ = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro q v
    obtain ⟨i,u,_⟩ := (c ∅ (Set.empty_subset _)).2.1 q v
    exact u
  have eu : m.run.unknownUpdate ∅ = ∅ := by simp [unknownUpdate]
  have k : ((~gate.run) ⊙ m.run).negative s = m.run.negative s := by
    rw [BoxTests.cells,negative_neg,positive_neg,h,ep,en,eu,unknownUpdate_neg]
    rcases b with e|e
    · have l : gate.run.unknownUpdate s = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        intro i v
        exact v.2.2 (mem_lowerClosure.mpr ⟨i,e.symm ▸ v.1,le_rfl⟩)
      simp [l,e,en]
    · have l : gate.run.unknownUpdate s = s := by simp [unknownUpdate,e,h]
      simp [l,e,en]
  constructor
  · rintro ⟨q,v⟩ z
    have r : q ∈ ((~gate.run) ⊙ m.run).negative s := v.1
    rw [k,none s Set.Subset.rfl z] at r
    exact r
  · intro z
    obtain ⟨i,t⟩ := a
    obtain ⟨q,v,_⟩ := ((c s Set.Subset.rfl).2.2 i t).mpr (fun e => z ((closed i t).mp e))
    have no : ((~gate.run) ⊙ m.run).positive s = ∅ := by
      rw [positive_conj,positive_neg]
      rcases b with e|e
      · rw [e]
        apply Set.eq_empty_of_forall_notMem
        intro r w
        obtain ⟨j,u,l⟩ := (c s Set.Subset.rfl).1.1 r w
        exact z ((closed j u).mp (((c s Set.Subset.rfl).1.2 j u).mp ⟨r,w,l⟩))
      · rw [e,ep]
    exact ⟨q,k.symm ▸ v,fun w => Set.notMem_empty _ (no.subset w),
      fun _ _ _ _ w => (Set.notMem_empty _ (no.subset w)).elim⟩

end Elliott2023.Reach.Matrix
