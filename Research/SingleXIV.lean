import Research.Concrete

namespace Elliott2023.Reach.SingleXIV
open Origin Assertable Concrete

/-- All three tests use the same individual. The three resolved
profiles are positive at one index each, negative at the other two. -/
def closed (n : Nat) (V L : Nat → Prop) :=
  ∀ i < n, V i → ∀ k < 3, i%3 ≠ k →
    ∃ j < n, V j ∧ j%3 = k ∧ common n L i j

variable {n : Nat} {V L : Nat → Prop}

theorem forward (d : n%3 = 0) (h : closed n V L) :
    ¬ defect n V L := by
  rintro ⟨i,t,u,z⟩
  apply z
  apply (collision d t).mp
  have g : next n i < n := by unfold next; split <;> omega
  have c := colour d t
  obtain ⟨j,b,v,e,m⟩ := h i t u (next n i%3) (by omega) (by omega)
  have f : prev n j < n := by unfold prev; split <;> omega
  have w := (back f b).mpr rfl
  have a := colour d f
  rw [w] at a
  exact ⟨j,b,v,⟨_,f,w,by omega⟩,m⟩

theorem reverse (d : n%3 = 0) (h : ∀ i < n, V i ∧ L i) : closed n V L := by
  intro i t _ k hk ne
  have g : next n i < n := by unfold next; split <;> omega
  have f : prev n i < n := by unfold prev; split <;> omega
  have w := (back f t).mpr rfl
  have a := colour d f
  rw [w] at a
  have c := colour d t
  by_cases z : k = next n i%3
  · exact ⟨_,g,(h _ g).1,z.symm,.inr ⟨_,t,(h _ t).2,.inl rfl,.inr rfl⟩⟩
  · exact ⟨_,f,(h _ f).1,by omega,.inr ⟨_,f,(h _ f).2,.inr w,.inl rfl⟩⟩

theorem exact (d : n%3 = 0) (hn : 0 < n) :
    ((∃ i < n, V i) ∧ closed n V L) ↔ ∀ i < n, V i ∧ L i :=
  ⟨fun h => (ring n hn V L).mp ⟨h.1,forward d h.2⟩,
    fun h => ⟨⟨0,hn,(h 0 hn).1⟩,reverse d h⟩⟩

end Elliott2023.Reach.SingleXIV
