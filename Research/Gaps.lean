import Research.Stars

namespace Elliott2023.Reach.Gaps

variable {I K : Type} [PartialOrder I]

/-- Truth and falsity persist under assignment extension. Only minimal
rows must have at most two undefined tests. -/
structure Signs (I K : Type) [PartialOrder I] where
  yes : I → K → Prop
  no : I → K → Prop
  disjoint : ∀ i k, no i k → ¬ yes i k
  up : ∀ {i j k}, i ≤ j → yes i k → yes j k
  down : ∀ {i j k}, i ≤ j → no i k → no j k

variable (f : Signs I K)

def floorRow (i : I) := ∀ j, j ≤ i → j = i
def two := ∀ i, floorRow i → ∀ k, ¬ f.yes i k → ¬ f.no i k →
  ∀ j, ¬ f.yes i j → ¬ f.no i j → j ≠ k →
    ∀ l, ¬ f.yes i l → ¬ f.no i l → l = k ∨ l = j

def covered (s : Set I) :=
  ∀ i ∈ s, ∀ k, f.no i k → ∃ p ∈ s, p ≤ i ∧ ∃ q ∈ s, p ≤ q ∧ f.yes q k

def win (s : Set I) := (∃ i ∈ s, ∃ k, f.no i k) ∧ covered f s
def small := ∃ x a y b z : I, win f {x,a,y,b,z}

variable {f}
theorem base (h : covered f Set.univ) {a : I} (m : floorRow a) (k) : ¬ f.no a k := by
  intro u
  obtain ⟨p,_,l,y,_,r,t⟩ := h a trivial k u
  rw [m p l] at r
  exact f.disjoint y k (f.down r u) t

theorem block (wf : WellFounded ((· < ·) : I → I → Prop))
    (h : covered f Set.univ) {x k} (u : f.no x k) :
    ∃ a y, floorRow a ∧ a ≤ x ∧ a ≤ y ∧ f.yes y k := by
  obtain ⟨p,_,l,y,_,r,t⟩ := h x trivial k u
  obtain ⟨a,v,b⟩ := wf.has_min {z | z ≤ p} ⟨p,le_rfl⟩
  change a ≤ p at v
  exact ⟨a,y,fun j e => Classical.byContradiction (fun z => b j (e.trans v) (lt_of_le_of_ne e z)),
    v.trans l,v.trans r,t⟩

theorem single (wf : WellFounded ((· < ·) : I → I → Prop))
    (h : covered f Set.univ) {x k} (u : f.no x k)
    (all : ∀ j, j ≠ k → f.yes x j) : small f := by
  obtain ⟨a,y,m,l,r,t⟩ := block wf h u
  refine ⟨x,a,y,a,y,⟨x,by simp,k,u⟩,?_⟩
  intro i e j v
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at e
  have p : a ≤ i := by rcases e with rfl|rfl|rfl|rfl|rfl <;> first | assumption | exact le_rfl
  by_cases z : j = k
  · exact ⟨a,by simp,p,y,by simp,r,z.symm ▸ t⟩
  · exact ⟨a,by simp,p,x,by simp,l,all j z⟩

theorem step (wf : WellFounded ((· < ·) : I → I → Prop)) (gap : two f)
    (h : covered f Set.univ) (ns : ¬ small f) {x k} (u : f.no x k) :
    ∃ a y, floorRow a ∧ a ≤ x ∧ a ≤ y ∧ f.yes y k ∧ ∀ j, ¬ f.no y j := by
  obtain ⟨a,y,m,l,r,t⟩ := block wf h u
  refine ⟨a,y,m,l,r,t,?_⟩
  intro j v
  apply ns
  apply single wf h v
  intro b g
  by_cases z : b = k
  · exact z.symm ▸ t
  by_contra e
  have w := gap a m k (fun p => f.disjoint _ _ u (f.up l p)) (base h m _)
    j (fun p => f.disjoint _ _ v (f.up r p)) (base h m _)
    (fun p => f.disjoint _ _ v (p.symm ▸ t))
    b (fun p => e (f.up r p)) (base h m _)
  exact w.elim z g

/-- At most five rows witness a nonempty raw hit with every denial pruned. -/
theorem five (wf : WellFounded ((· < ·) : I → I → Prop))
    (gap : two f) (w : win f Set.univ) : small f := by
  obtain ⟨⟨x,_,k,u⟩,h⟩ := w
  by_contra ns
  obtain ⟨a,y,m,l,r,t,v⟩ := step wf gap h ns u
  have extra : ∃ j, j ≠ k ∧ f.no x j := by
    by_contra e
    apply ns
    refine ⟨x,a,y,a,y,⟨x,by simp,k,u⟩,?_⟩
    intro i p j q
    have d : i = x ∨ i = a ∨ i = y := by simpa [or_assoc] using p
    rcases d with rfl|rfl|rfl
    · have eq : j = k := Classical.byContradiction fun z => e ⟨j,z,q⟩
      exact ⟨a,by simp,l,y,by simp,r,eq.symm ▸ t⟩
    · exact (base h m j q).elim
    · exact (v j q).elim
  obtain ⟨j,b,o⟩ := extra
  obtain ⟨c,z,n,d,g,p,q⟩ := step wf gap h ns o
  apply ns
  refine ⟨x,a,y,c,z,⟨x,by simp,k,u⟩,?_⟩
  intro i e f' t'
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at e
  rcases e with rfl|rfl|rfl|rfl|rfl
  · have cases := gap a m k (fun e => f.disjoint _ _ u (f.up l e)) (base h m _)
      j (fun e => f.disjoint _ _ o (f.up l e)) (base h m _) b
      f' (fun e => f.disjoint _ _ t' (f.up l e)) (base h m _)
    rcases cases with rfl|rfl
    · exact ⟨a,by simp,l,y,by simp,r,t⟩
    · exact ⟨c,by simp,d,z,by simp,g,p⟩
  · exact (base h m _ t').elim
  · exact (v _ t').elim
  · exact (base h n _ t').elim
  · exact (q _ t').elim

end Elliott2023.Reach.Gaps
