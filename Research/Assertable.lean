import Std

namespace Elliott2023.Reach.Assertable

/-- Abstract state tests have a positive and a negative switch.
Tests operate on a nonempty state. -/
structure Test where
  pos : Prop
  neg : Prop

def seq (x y : Test) : Test := ⟨x.pos ∧ y.pos,x.neg ∨ y.neg⟩
def mix (main anchor : Prop) : Test := ⟨main ∧ anchor,¬ main ∨ ¬ anchor⟩
def raw (pooled : Test) : Test := ⟨pooled.pos, pooled.neg ∧ ¬ pooled.pos⟩
def repaired (pooled single : Test) : Test :=
  ⟨pooled.pos,single.neg ∧ ¬ single.pos ∧ ¬ pooled.pos⟩
def strict (x y : Test) := x.pos ∧ ¬ x.neg ∧ ¬ y.pos ∧ y.neg

theorem wrap (old new localTest : Test) (main anchor u v : Prop) (one : ¬ (u ∧ v)) :
    strict (raw (seq old (mix main anchor)))
      (repaired (seq new (mix main anchor)) (seq localTest (mix u v))) ↔
      main ∧ anchor ∧ old.pos ∧ ¬ new.pos := by
  constructor
  · rintro ⟨⟨a,b,c⟩,_,d,_⟩
    exact ⟨b,c,a,fun e => d ⟨e,b,c⟩⟩
  · rintro ⟨a,b,c,d⟩
    have z : ¬ u ∨ ¬ v := by
      by_cases h : u
      · exact .inr (fun t => one ⟨h,t⟩)
      · exact .inl h
    exact ⟨⟨c,a,b⟩,fun e => e.2 ⟨c,a,b⟩,fun t => d t.1,
      .inr z,fun t => one t.2,fun t => d t.1⟩

/-- The selected vertices must carry their own link and force the next vertex. -/
def next (n i : Nat) := if i+1 < n then i+1 else 0
def defect (n : Nat) (V L : Nat → Prop) :=
  ∃ i < n, V i ∧ ¬ (L i ∧ V (next n i))

theorem ring (n : Nat) (hn : 0 < n) (V L : Nat → Prop) :
    ((∃ i < n, V i) ∧ ¬ defect n V L) ↔ ∀ i < n, V i ∧ L i := by
  constructor
  · rintro ⟨⟨i,k,t⟩,h⟩
    have move (j) (l : j < n) (u : V j) : L j ∧ V (next n j) :=
      Classical.byContradiction fun z => h ⟨j,l,u,z⟩
    have climb (j d) (u : V j) (l : j+d < n) : V (j+d) := by
      induction d with
      | zero => exact u
      | succ d ih =>
        have a := (move (j+d) (by omega) (ih (by omega))).2
        rw [next,ite_eq_left (by omega)] at a
        exact a
    have a := climb i (n-1-i) t (by omega)
    rw [show i+(n-1-i) = n-1 by omega] at a
    have b := (move (n-1) (by omega) a).2
    rw [next,ite_eq_right (by omega)] at b
    intro j l
    have c : V j := by simpa using climb 0 j b (by omega)
    exact ⟨c,(move j l c).1⟩
  · intro h
    refine ⟨⟨0,hn,(h 0 hn).1⟩,?_⟩
    rintro ⟨i,k,_,z⟩
    exact z ⟨(h i k).2,(h _ (by unfold next; split <;> omega)).1⟩

theorem both (n : Nat) (hn : 0 < n) (V L : Nat → Prop)
    (anchor a b : Prop) (localTest : Test) (u v : Prop) (one : ¬ (u ∧ v)) :
    let main := ∃ i < n, V i ∨ L i
    strict (raw (seq ⟨∃ i < n, V i,a⟩ (mix main anchor)))
      (repaired (seq ⟨defect n V L,b⟩ (mix main anchor)) (seq localTest (mix u v))) ↔
      anchor ∧ ∀ i < n, V i ∧ L i := by
  intro main
  rw [wrap _ _ _ _ _ _ _ one,← ring n hn V L]
  constructor
  · exact fun t => t.2
  · rintro ⟨t,⟨i,k,r⟩,z⟩
    exact ⟨⟨i,k,.inl r⟩,t,⟨i,k,r⟩,z⟩

end Elliott2023.Reach.Assertable
