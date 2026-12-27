import Research.ReferenceXV

namespace Elliott2023.Reach.PoliciesXV
open Gaps
variable {I : Type} [PartialOrder I]


/-- Hold positive readings fixed. Recompute denial on the selected input. -/
def wins (Y : I → Fin 3 → Prop) (N : Set I → I → Fin 3 → Prop) (S : Set I) :=
  (∃ x ∈ S, ∃ k, N S x k) ∧
  ∀ x ∈ S, ∀ k, N S x k → ∃ a ∈ S, a ≤ x ∧ ∃ y ∈ S, a ≤ y ∧ Y y k

def absent (Y : I → Fin 3 → Prop) (_ : Set I) (x : I) (k : Fin 3) := ¬ Y x k
def unsupported (Y : I → Fin 3 → Prop) (S : Set I) (x : I) (k : Fin 3) :=
  ¬ ∃ y ∈ S, x ≤ y ∧ Y y k

variable {Y : I → Fin 3 → Prop} {N : Set I → I → Fin 3 → Prop}

/-- At a minimal predecessor a denial could only be covered from that
predecessor. Both policies thus force all three positive extensions. -/
theorem hub (wf : WellFounded ((· < ·) : I → I → Prop))
    (rule : ∀ a k, unsupported Y Set.univ a k → N Set.univ a k)
    (w : wins Y N Set.univ) {x : I} :
    ∃ a, a ≤ x ∧ ∀ k, ∃ y, a ≤ y ∧ Y y k := by
  obtain ⟨a,u,m⟩ := wf.has_min {z | z ≤ x} ⟨x,le_rfl⟩
  change a ≤ x at u
  refine ⟨a,u,?_⟩
  intro k
  by_contra e
  have n := rule a k (fun ⟨y,_,l,t⟩ => e ⟨y,l,t⟩)
  obtain ⟨p,_,l,y,_,r,t⟩ := w.2 a trivial k n
  have eq : p = a := Classical.byContradiction fun z => m p (l.trans u) (lt_of_le_of_ne l z)
  subst p
  exact e ⟨y,r,t⟩

theorem coverAll {S : Set I} {a : I} (u : a ∈ S) (l : ∀ x ∈ S, a ≤ x)
    (t : ∀ k, ∃ y ∈ S, a ≤ y ∧ Y y k)
    (d : ∃ x ∈ S, ∃ k, N S x k) : wins Y N S :=
  ⟨d,fun x h k _ => ⟨a,u,l x h,t k⟩⟩

theorem four (wf : WellFounded ((· < ·) : I → I → Prop))
    (up : ∀ {i j k}, i ≤ j → Y i k → Y j k)
    (w : wins Y (absent Y) Set.univ) :
    ∃ a b c d, wins Y (absent Y) {a,b,c,d} := by
  obtain ⟨x,_,k,n⟩ := w.1
  obtain ⟨a,l,h⟩ := hub wf (fun p j t q => t ⟨p,trivial,le_rfl,q⟩) w (x := x)
  obtain ⟨b,r,u⟩ := h 0
  obtain ⟨c,s,v⟩ := h 1
  obtain ⟨d,t,z⟩ := h 2
  refine ⟨a,b,c,d,coverAll (a := a) (by simp) ?_ ?_ ⟨a,by simp,k,fun p => n (up l p)⟩⟩
  · intro i hi
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hi
    rcases hi with rfl|rfl|rfl|rfl <;> first | assumption | exact le_rfl
  · intro j
    have q : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases q with rfl|rfl|rfl
    · exact ⟨b,by simp,r,u⟩
    · exact ⟨c,by simp,s,v⟩
    · exact ⟨d,by simp,t,z⟩


/-- Local lack of support is recomputed after deletion. If the four
chosen rows have no denial, follow positive extensions to one row
affirming everything and reinsert the original denial. -/
theorem fourLocal (wf : WellFounded ((· < ·) : I → I → Prop))
    (up : ∀ {i j k}, i ≤ j → Y i k → Y j k)
    (w : wins Y (unsupported Y) Set.univ) :
    ∃ a b c d, wins Y (unsupported Y) {a,b,c,d} := by
  obtain ⟨x,_,k,n⟩ := w.1
  obtain ⟨a,l,h⟩ := hub wf (fun _ _ t => t) w (x := x)
  obtain ⟨b,r,u⟩ := h 0
  obtain ⟨c,s,v⟩ := h 1
  obtain ⟨d,t,z⟩ := h 2
  let S : Set I := {a,b,c,d}
  have low : ∀ i ∈ S, a ≤ i := by
    intro i hi
    simp only [S,Set.mem_insert_iff,Set.mem_singleton_iff] at hi
    rcases hi with rfl|rfl|rfl|rfl <;> first | assumption | exact le_rfl
  by_cases q : ∃ i ∈ S, ∃ j, unsupported Y S i j
  · refine ⟨a,b,c,d,coverAll (by simp) low ?_ q⟩
    intro j
    have e : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases e with rfl|rfl|rfl
    · exact ⟨b,by simp,r,u⟩
    · exact ⟨c,by simp,s,v⟩
    · exact ⟨d,by simp,t,z⟩
  have step : ∀ i ∈ S, ∀ j, ∃ y ∈ S, i ≤ y ∧ Y y j :=
    fun i m j => Classical.byContradiction fun e => q ⟨i,m,j,e⟩
  obtain ⟨p,hp,f,g⟩ := step b (by simp [S]) 1
  obtain ⟨y,hy,o,m⟩ := step p hp 2
  have ay := low y hy
  refine ⟨a,x,y,y,coverAll (a := a) (by simp) ?_ ?_
    ⟨x,by simp,k,fun ⟨i,_,e,j⟩ => n ⟨i,trivial,e,j⟩⟩⟩
  · intro i hi
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hi
    rcases hi with rfl|rfl|rfl|rfl <;> first | assumption | exact le_rfl
  · intro j
    refine ⟨y,by simp,ay,?_⟩
    have e : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases e with rfl|rfl|rfl
    · exact up (f.trans o) u
    · exact up o g
    · exact m

end Elliott2023.Reach.PoliciesXV

namespace Elliott2023.Reach.PoliciesXV

/-- Full-domain unanimity at a missing argument agrees with a strict
gap for each predicate that varies at this world. -/
theorem mixed {E : Type} (P : Fin 3 → E → Prop) (e : Fin 3 → E)
    (lex : ∀ i j, P j (e i) ↔ i = j) (k : Fin 3) :
    (¬ ∀ a, P k a) ∧ (¬ ∀ a, ¬ P k a) := by
  constructor
  · intro h
    have a := (lex 0 k).mp (h _)
    have b := (lex 1 k).mp (h _)
    exact (show (0 : Fin 3) ≠ 1 by decide) (a.trans b.symm)
  · exact fun h => h _ ((lex k k).mpr rfl)

end Elliott2023.Reach.PoliciesXV
