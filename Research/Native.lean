module

public import Research.Cells

/-! Maximal introductions on native Linglib registers. Row tests permit
empty extensions of the restrictor, unlike the existential import of atom. -/
@[expose] public section
open DynamicSemantics Plural Update SetRel RegisterStructure

namespace Elliott2023.Reach.Native

variable {R S E : Type*} [RegisterStructure R S (Part E)]
    {u v : R} {I J K : Set S}

def select (u : R) (C : S → Prop) : Update (Set S) :=
  Plural.max u (test {T | ∀ i ∈ T, C i})

def allRows (I : Set S) (u : R) (C : S → Prop) : Set S :=
  {j | (∃ i ∈ I, ∃ d, j = extend i u d) ∧ C j}

theorem feasible (I : Set S) (u : R) (C : S → Prop)
    (dummy : ∀ i, C (extend i u ⊥)) :
    I ~[select u C] allRows I u C := by
  apply mem_max_of_forall_subset
  · apply mem_comp_test.mpr
    refine ⟨⟨?_,?_⟩,fun _ h => h.2⟩
    · exact fun i h => ⟨_,⟨⟨i,h,⊥,rfl⟩,dummy i⟩,⊥,rfl⟩
    · rintro _ ⟨⟨i,h,d,rfl⟩,_⟩
      exact ⟨i,h,d,rfl⟩
  · intro T t j hj
    obtain ⟨a,b⟩ := mem_comp_test.mp t
    obtain ⟨i,h,d,e⟩ := a.2 hj.1
    exact ⟨⟨⟨i,h,d,e⟩,b _ hj.1⟩,hj.2⟩

theorem extend_mem {C : S → Prop} (d : ∀ i, C (extend i u ⊥))
    (h : I ~[select u C] J) {i : S} (hi : i ∈ I) {a : E}
    (c : C (extend i u (.some a))) : extend i u (.some a) ∈ J := by
  have t := (mem_max.mp (feasible I u C d)).prop
  have closed : SupClosed ({T | ∀ j ∈ T, C j} : Set (Set S)) := by
    intro A f B g j hj
    exact hj.elim (f j) (g j)
  exact (nonDummy_subset_of_mem_max closed h t
    ⟨⟨⟨i,hi,_,rfl⟩,c⟩,by simp [val_extend_self]⟩).1

def subject (u : R) (A : Set E) (i : S) :=
  ∀ a, val u i = .some a → a ∈ A

def object (u v : R) (P : E → E → Prop) (i : S) :=
  ∀ a x, val u i = .some a → val v i = .some x → P x a

theorem students {A : Set E} (s : I.Nonempty) (h : I ~[select u (subject u A)] J) :
    value u J = A := by
  ext a
  constructor
  · rintro ⟨i,f,g⟩
    exact (mem_comp_test.mp (mem_max.mp h).prop).2 i f a g
  · intro ha
    obtain ⟨i,hi⟩ := s
    refine ⟨_,extend_mem (a := a) ?_ h hi ?_,val_extend_self ..⟩
    · simp [subject,val_extend_self]
    · simpa [subject,val_extend_self] using ha

theorem dependencies {P : E → E → Prop} (ne : u ≠ v)
    (h : J ~[select v (object u v P)] K) (a x : E) :
    (a,x) ∈ dep u v K ↔ a ∈ value u J ∧ P x a := by
  obtain ⟨step,ok⟩ := mem_comp_test.mp (mem_max.mp h).prop
  constructor
  · rintro ⟨i,f,g,k⟩
    exact ⟨(value_intro_of_ne ne step) ▸ (show a ∈ value u K from ⟨i,f,g⟩),ok i f a x g k⟩
  · rintro ⟨⟨j,f,g⟩,p⟩
    refine ⟨_,extend_mem (a := x) ?_ h f ?_,(val_extend_of_ne _ _ _ _ ne).trans g,
      val_extend_self ..⟩
    · simp [object,val_extend_self]
    · simpa [object,val_extend_of_ne _ _ _ _ ne,g,val_extend_self] using p

def matrix (u v : R) (A : Set E) (P : E → E → Prop) : Update (Set S) :=
  select u (subject u A) ○ select v (object u v P)

theorem exists_matrix (I : Set S) (u v : R) (A : Set E) (P : E → E → Prop) :
    ∃ K, I ~[matrix u v A P] K :=
  ⟨_,_,feasible I u (subject u A) (by simp [subject,val_extend_self]),
    feasible _ v (object u v P) (by simp [object,val_extend_self])⟩

theorem exact_matrix {A : Set E} {P : E → E → Prop}
    (s : I.Nonempty) (ne : u ≠ v) (h : I ~[matrix u v A P] K) :
    value u K = A ∧ ∀ a x, (a,x) ∈ dep u v K ↔ a ∈ A ∧ P x a := by
  obtain ⟨J,g,f⟩ := h
  have e := students s g
  exact ⟨(value_intro_of_ne ne (mem_comp_test.mp (mem_max.mp f).prop).1).trans e,
    fun a x => by rw [dependencies ne f, e]⟩

theorem observation {A : Set E} {P : E → E → Prop}
    (s : I.Nonempty) (ne : u ≠ v) (h : I ~[matrix u v A P] K) (B : E → E → Prop) :
    ((∃ a ∈ value u K, ∀ d, (a,d) ∉ dep u v K) ∧
     (∃ b d, (b,d) ∈ dep u v K ∧ B d b) ∧
     (∀ a ∈ value u K, cell u (.some a) K ∈ Cells.reports u v B)) ↔
    ((∃ a ∈ A, ∀ d, ¬ (a ∈ A ∧ P d a)) ∧ (∃ b d, (b ∈ A ∧ P d b) ∧ B d b) ∧
      ∀ a d, a ∈ A ∧ P d a → B d a) :=
  Cells.complete u v K B A (fun d a => a ∈ A ∧ P d a)
    (exact_matrix s ne h).1 (exact_matrix s ne h).2


/-- The nonemptiness component of a native atom persists under
enlargement of the relevant non-dummy rows. -/
theorem restrict_max {C : Condition (Set S)} {D : S → Prop}
    (weaken : ∀ T ∈ C, ∀ i ∈ T, D i)
    (restore : ∀ T ∈ C, ∀ U, nonDummy u T ⊆ nonDummy u U → (∀ i ∈ U, D i) → U ∈ C)
    (h : I ~[Plural.max u (test C)] J) : I ~[select u D] J := by
  obtain ⟨step,c⟩ := mem_comp_test.mp (mem_max.mp h).prop
  refine mem_max.mpr ⟨mem_comp_test.mpr ⟨step,weaken J c⟩,?_⟩
  intro T f g
  obtain ⟨a,b⟩ := mem_comp_test.mp f
  exact (mem_max.mp h).le_of_le (mem_comp_test.mpr ⟨a,restore J c T g b⟩) g

def loaded (u v : R) (A : Set E) (P : E → E → Prop) : Update (Set S) :=
  Plural.max u (test (atom (fun f : Fin 1 → E => f 0 ∈ A) ![u])) ○
  Plural.max v (test (atom (fun f : Fin 2 → E => P (f 1) (f 0)) ![u,v]))

theorem forget_import {A : Set E} {P : E → E → Prop}
    (h : I ~[loaded u v A P] K) : I ~[matrix u v A P] K := by
  obtain ⟨T,g,k⟩ := h
  refine ⟨T,restrict_max ?_ ?_ g,restrict_max ?_ ?_ k⟩
  · intro U f i t a e
    exact (mem_atom_vec1.mp f).2 a ⟨i,t,e⟩
  · intro U f V d r
    obtain ⟨a,i,t,e⟩ := (mem_atom_vec1.mp f).1
    have m : i ∈ V := (d ⟨t,by simp [e]⟩).1
    refine mem_atom_vec1.mpr ⟨⟨a,i,m,e⟩,?_⟩
    rintro x ⟨j,l,n⟩
    exact r j l x n
  · intro U f i t a x e b
    exact (mem_atom_vec2.mp f).2 (a,x) ⟨i,t,e,b⟩
  · intro U f V d r
    obtain ⟨⟨a,x⟩,i,t,e,b⟩ := (mem_atom_vec2.mp f).1
    have m : i ∈ V := (d ⟨t,by simp [b]⟩).1
    refine mem_atom_vec2.mpr ⟨⟨(a,x),i,m,e,b⟩,?_⟩
    rintro ⟨y,z⟩ ⟨j,l,n,o⟩
    exact r j l y z n o

end Elliott2023.Reach.Native

namespace Elliott2023.Reach.Native
variable {R S E : Type*} [RegisterStructure R S (Part E)] {u v : R} {I K : Set S}

/-- Equivalence, including both existence conditions of the actual atoms. -/
theorem loaded_iff {A : Set E} {P : E → E → Prop} (s : I.Nonempty) (ne : u ≠ v) :
    I ~[loaded u v A P] K ↔ I ~[matrix u v A P] K ∧ ∃ a ∈ A, ∃ d, P d a := by
  constructor
  · intro h
    have m := forget_import h
    refine ⟨m,?_⟩
    obtain ⟨J,_,k⟩ := h
    obtain ⟨⟨a,d⟩,p⟩ := (mem_atom_vec2.mp (mem_comp_test.mp (mem_max.mp k).prop).2).1
    have z := ((exact_matrix s ne m).2 a d).mp p
    exact ⟨a,z.1,d,z.2⟩
  · rintro ⟨m,a,t,d,r⟩
    have p := ((exact_matrix s ne m).2 a d).mpr ⟨t,r⟩
    obtain ⟨J,g,h⟩ := m
    have e := students s g
    obtain ⟨i,c⟩ := mem_comp_test.mp (mem_max.mp g).prop
    obtain ⟨j,b⟩ := mem_comp_test.mp (mem_max.mp h).prop
    refine ⟨J,mem_max.mpr ⟨mem_comp_test.mpr ⟨i,mem_atom_vec1.mpr ⟨?_,?_⟩⟩,?_⟩,
      mem_max.mpr ⟨mem_comp_test.mpr ⟨j,mem_atom_vec2.mpr ⟨⟨(a,d),p⟩,?_⟩⟩,?_⟩⟩
    · exact ⟨a,by rwa [e]⟩
    · rintro x ⟨q,f,k⟩
      exact c q f x k
    · intro T z l
      obtain ⟨z,f⟩ := mem_comp_test.mp z
      apply (mem_max.mp g).le_of_le _ l
      exact mem_comp_test.mpr ⟨z,fun q k x y => (mem_atom_vec1.mp f).2 x ⟨q,k,y⟩⟩
    · rintro ⟨x,y⟩ ⟨q,f,z,l⟩
      exact b q f x y z l
    · intro T z l
      obtain ⟨z,f⟩ := mem_comp_test.mp z
      apply (mem_max.mp h).le_of_le _ l
      exact mem_comp_test.mpr ⟨z,fun q k x y n o => (mem_atom_vec2.mp f).2 (x,y) ⟨q,k,n,o⟩⟩

end Elliott2023.Reach.Native
