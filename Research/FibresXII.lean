import Research.Origin

namespace Elliott2023.Reach.FibresXII
open Origin Assertable

/- All input origins and dates are already restricted to the chosen team
and domain. The scope is a state test on its pooled extension. -/
variable {I W D : Type}

structure Scope (I D : Type) where
  pool : I → D → Test
  single : I → D → Test

def worldNo (w : I → W) (f : Scope I D) (i : I) :=
  (∃ j d, w j = w i ∧ (f.pool j d).neg) ∧
  ¬ ∃ j d, w j = w i ∧ (f.pool j d).pos

/-- With a fresh binder a parent is never literally a bound output.
The cone guard uses the full parent-to-child comparison. -/
def localNo (le : I → I → D → Prop) (f : Scope I D) (i : I) :=
  (∃ d, (f.single i d).neg) ∧ (¬ ∃ d, (f.single i d).pos) ∧
    ¬ ∃ j d, le i j d ∧ (f.pool j d).pos

def opposite (w : I → W) (le : I → I → D → Prop) (f g : Scope I D) :=
  (∀ i, ∃ d, (f.pool i d).pos) ∧ (∀ i, ¬ worldNo w f i) ∧
  (∀ i d, ¬ (g.pool i d).pos) ∧ (∀ i, localNo le g i)

theorem signs [Nonempty I] [Nonempty D] (w : I → W) (le : I → I → D → Prop)
    (f g : Scope I D) (A B : Prop) (a : ∀ i d, (f.pool i d).pos ↔ A)
    (b : ∀ i d, (g.pool i d).pos ↔ B)
    (miss : ∀ i d, (g.single i d).neg ∧ ¬ (g.single i d).pos) :
    opposite w le f g ↔ A ∧ ¬ B := by
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨d⟩ := ‹Nonempty D›
  constructor
  · intro h
    obtain ⟨e,t⟩ := h.1 i
    exact ⟨(a i e).mp t,fun r => h.2.2.1 i d ((b i d).mpr r)⟩
  · rintro ⟨p,q⟩
    refine ⟨fun j => ⟨d,(a j d).mpr p⟩,
      fun j z => z.2 ⟨j,d,rfl,(a j d).mpr p⟩,
      fun j e z => q ((b j e).mp z),fun j => ⟨⟨d,(miss j d).1⟩,?_,?_⟩⟩
    · rintro ⟨e,t⟩
      exact (miss j e).2 t
    · rintro ⟨k,e,_,t⟩
      exact q ((b k e).mp t)

theorem minimum [Nonempty I] [Nonempty D] (w : I → W) (le : I → I → D → Prop)
    (f g : Scope I D) (n : Nat) (hn : 0 < n) (h : n % 3 = 0)
    (V L : Nat → Prop) (anchor : Prop)
    (a : ∀ i d, (f.pool i d).pos ↔ anchor ∧ ∃ j < n, V j)
    (b : ∀ i d, (g.pool i d).pos ↔ anchor ∧ copied D n V L)
    (miss : ∀ i d, (g.single i d).neg ∧ ¬ (g.single i d).pos) :
    opposite w le f g ↔ anchor ∧ ∀ j < n, V j ∧ L j := by
  rw [signs w le f g _ _ a b miss, copies, exposure h, ← ring n hn V L]
  constructor
  · exact fun ⟨⟨u,v⟩,t⟩ => ⟨u,v,fun r => t ⟨u,r⟩⟩
  · exact fun ⟨u,v,t⟩ => ⟨⟨u,v⟩,fun r => t r.2⟩

end Elliott2023.Reach.FibresXII
