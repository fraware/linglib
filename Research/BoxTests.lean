import Research.Joint

open DynamicSemantics BilateralUpdate
namespace Elliott2023.Reach.BoxTests
open Joint

variable {W V E : Type}
abbrev St (W V E : Type) := Set (Pt W V E)

def test (f : BilateralUpdate W V E) :=
  ∀ s, (f.positive s = s ∨ f.positive s = ∅) ∧ (f.negative s = s ∨ f.negative s = ∅)

variable {f g : BilateralUpdate W V E}

theorem cells (f g : BilateralUpdate W V E) (s) :
    (f ⊙ g).negative s =
      g.positive (f.negative s) ∪ g.negative (f.negative s) ∪
      g.unknownUpdate (f.negative s) ∪ g.negative (f.positive s) ∪
      g.negative (f.unknownUpdate s) := by
  ext p
  simp only [conj,mem_negative_lift,Set.mem_union]
  constructor
  · rintro ⟨i,j,t,k⟩
    cases i <;> cases j <;> first | contradiction | simp only [update] at k; tauto
  · rintro ((((t|t)|t)|t)|t)
    exacts [⟨.false,.true,rfl,t⟩,⟨.false,.false,rfl,t⟩,⟨.false,.undefined,rfl,t⟩,
      ⟨.true,.false,rfl,t⟩,⟨.undefined,.false,rfl,t⟩]

theorem cases3 (h : test f) (s) :
    f.positive s ∪ f.negative s ∪ f.unknownUpdate s = s ∧
      (f.unknownUpdate s = s ∨ f.unknownUpdate s = ∅) := by
  unfold unknownUpdate
  rcases h s with ⟨a|a,b|b⟩ <;> simp [a,b] <;> exact .inr (fun i t => ⟨i,t,le_rfl⟩)

theorem negative (h : test f) (k : test g) (s) :
    (f ⊙ g).negative s = f.negative s ∪ g.negative s := by
  rw [cells,(cases3 k _).1]
  have sub (t) : g.negative t ⊆ t := by
    rcases (k t).2 with e|e <;> simp [e]
  have e : g.negative ∅ = ∅ := Set.eq_empty_of_subset_empty (sub _)
  have m := (cases3 h s).1
  rcases h s with ⟨a|a,b|b⟩ <;> rcases (cases3 h s).2 with c|c <;>
    simp only [a,b,c,Set.union_self,Set.union_empty,Set.empty_union,e,
      Set.union_eq_self_of_subset_right (sub s)] at m ⊢
  rw [← m,e]

theorem seqTest (h : test f) (k : test g) : test (f ⊙ g) := by
  intro s
  rw [positive_conj,negative h k]
  constructor
  · rcases (h s).1 with a|a
    · rw [a]; exact (k s).1
    · rw [a]; exact .inr ((k ∅).1.elim id id)
  · rcases (h s).2 with a|a <;> rcases (k s).2 with b|b <;> simp [a,b]

theorem pruneTest (h : test f) : test (prune f).run := by
  intro s
  refine ⟨(h s).1,?_⟩
  rcases (h s).2 with a|a
  · rcases (h s).1 with b|b
    · right
      exact Set.eq_empty_of_forall_notMem fun p t => t.2.1 (b.symm ▸ (a ▸ t.1 : p ∈ s))
    · left
      simp [prune,a,b]
  · right
    simp [prune,a]

variable {m n : Model W V E}

theorem seqNegative (h : test m.run) (k : test n.run) (s) :
    (thenDo m n).run.negative s = m.run.negative s ∪ n.run.negative s := by
  have e : (m.run ⊙ n.run).negative s = _ := negative h k s
  by_cases z : (m.run.positive s).Nonempty ∧ (n.run.positive s).Nonempty
  · have no (u : Model W V E) (t : test u.run) (a : (u.run.positive s).Nonempty) :
        u.run.negative s = ∅ := by
      have l := (t s).1.resolve_right a.ne_empty
      apply Set.eq_empty_of_forall_notMem
      intro p b
      rcases (t s).2 with r|r
      · exact u.disjoint s p (l.symm ▸ (r ▸ b : p ∈ s)) b
      · exact Set.notMem_empty p (r ▸ b)
    rw [no m h z.1,no n k z.2] at e ⊢
    simp [thenDo,prune,e]
  · have p : (m.run ⊙ n.run).positive s = ∅ := by
      rw [positive_conj]
      rcases (h s).1 with l|l
      · rw [l]
        apply Set.eq_empty_of_forall_notMem
        intro i t
        have u : i ∈ s := by
          rcases (k s).1 with r|r
          · exact r ▸ t
          · exact (Set.notMem_empty i (r ▸ t)).elim
        exact z ⟨⟨i,l.symm ▸ u⟩,i,t⟩
      · rw [l]; exact (k ∅).1.elim id id
    simp only [thenDo,prune,p,e]
    simp
    rfl

noncomputable section

def raw (f : BilateralUpdate W V E) : BilateralUpdate W V E :=
  ⟨fun s => {p ∈ s | ∀ q ∈ s, q ∈ lowerClosure (f.positive s)},
   fun s => {p ∈ s | (f.negative s).Nonempty}⟩

def box (m : Model W V E) := deny (might (deny m))

theorem rawTest (f : BilateralUpdate W V E) : test (raw f) := by
  intro s
  constructor
  · by_cases a : ∀ q ∈ s, q ∈ lowerClosure (f.positive s) <;> simp only [raw,a] <;> simp
    exact .inl (fun _ _ q t => mem_lowerClosure.mp (a q t))
  · by_cases a : (f.negative s).Nonempty <;> simp [raw,a]

theorem boxTest (m : Model W V E) : test (box m).run := by
  intro s
  constructor
  · change (might (deny m)).run.negative s = _ ∨ (might (deny m)).run.negative s = _
    rw [denial]
    by_cases a : ∀ q ∈ s, ∃ i ∈ (deny m).run.negative s, q ≤ i <;>
      by_cases b : (deny m).run.positive s = ∅ <;> simp only [a,b] <;> simp
    exact .inl (fun _ _ => a)
  · change (might (deny m)).run.positive s = _ ∨ (might (deny m)).run.positive s = _
    rw [possibility]
    by_cases a : ((deny m).run.positive s).Nonempty <;> simp [a]

theorem rawThree (a b c : BilateralUpdate W V E) (s) (p : Pt W V E) :
    p ∈ (~((raw a ⊙ raw b) ⊙ raw c)).positive s ↔ p ∈ s ∧
    ((a.negative s).Nonempty ∨ (b.negative s).Nonempty ∨ (c.negative s).Nonempty) := by
  rw [positive_neg,negative (seqTest (rawTest a) (rawTest b)) (rawTest c),
    negative (rawTest a) (rawTest b)]
  simp only [raw,Set.mem_union,Set.mem_ofPred_eq]
  tauto

theorem certifiedThree (a b c : Model W V E) (s) (p : Pt W V E) :
    p ∈ (deny (thenDo (thenDo (box a) (box b)) (box c))).run.positive s ↔
      p ∈ s ∧ ((a.run.negative s).Nonempty ∨ (b.run.negative s).Nonempty ∨
      (c.run.negative s).Nonempty) := by
  change p ∈ (thenDo (thenDo (box a) (box b)) (box c)).run.negative s ↔ _
  have t : test (thenDo (box a) (box b)).run :=
    pruneTest (seqTest (boxTest a) (boxTest b))
  rw [seqNegative t (boxTest c),seqNegative (boxTest a) (boxTest b)]
  simp only [box,deny,negative_neg,possibility,positive_neg,Set.mem_union,Set.mem_ofPred_eq]
  tauto

end
end Elliott2023.Reach.BoxTests
