import Research.Dual
import Research.Polarity

open DynamicSemantics BilateralUpdate
namespace Elliott2023.Reach.Abstract
open Joint Polarity
variable {W V E A B : Type}

/-- Diagonal queries include even outputs with no input ancestor. -/
structure Edge (W V E : Type) where
  s : Set (Pt W V E)
  i : Pt W V E
  j : Pt W V E
  conflict : i = j ∨ ∃ p ∈ s, p ≤ i ∧ p ≤ j

variable (f : BilateralUpdate W V E)
def pos (e : Edge W V E) := e.i ∈ f.positive e.s
def neg (e : Edge W V E) := e.j ∈ f.negative e.s

theorem certified :
    (∃ m : Model W V E, m.run = f) ↔ ∀ e, pos f e → ¬ neg f e := by
  constructor
  · rintro ⟨m,rfl⟩ ⟨s,i,j,h⟩ a b
    rcases h with rfl | ⟨p,t,u,v⟩
    · exact m.disjoint s i a b
    · exact m.separate s p t i a u j b v
  · intro h
    exact ⟨⟨f,fun s p t i a u j b v => h ⟨s,i,j,.inr ⟨p,t,u,v⟩⟩ a b,
      fun s i => h ⟨s,i,i,.inl rfl⟩⟩,rfl⟩

variable (L : A → A → Prop) (M : B → B → Prop)
  (a : Set (Pt W V E) → Pt W V E → A) (b : Set (Pt W V E) → Pt W V E → B)

def left (e : Edge W V E) := a e.s e.i
def right (e : Edge W V E) := b e.s e.j

theorem abstraction (rl : ∀ x, L x x) (rm : ∀ y, M y y)
    (tl : ∀ x y z, L x y → L y z → L x z)
    (tm : ∀ x y z, M x y → M y z → M x z) :
    (Upper (fun i j => L (left a i) (left a j)) (pos f) ∧
     Upper (fun i j => M (right b i) (right b j)) (neg f) ∧
     ∃ m : Model W V E, m.run = f) ↔
    ∃ F G, Upper L F ∧ Upper M G ∧
      (∀ s i, i ∈ f.positive s ↔ F (a s i)) ∧
      (∀ s j, j ∈ f.negative s ↔ G (b s j)) ∧
      ∀ y, G y → polar M (realized (left a) (right b)) F y := by
  rw [certified, factor L M (left a) (right b) rl rm tl tm]
  constructor
  · rintro ⟨F,G,u,v,h,k,c⟩
    exact ⟨F,G,u,v,fun s i => h ⟨s,i,i,.inl rfl⟩,fun s j => k ⟨s,j,j,.inl rfl⟩,c⟩
  · rintro ⟨F,G,u,v,h,k,c⟩
    exact ⟨F,G,u,v,fun e => h e.s e.i,fun e => k e.s e.j,c⟩

noncomputable def probe (p : Pt W V E) : Model W V E :=
  prune ⟨fun s => {q ∈ s | q = p}, fun _ => ∅⟩

def observes (m : Model W V E) (s : Set (Pt W V E)) (p : Pt W V E) :=
  ((thenDo m (probe p)).run.positive s).Nonempty

theorem detects (m : Model W V E) (s p) : observes m s p ↔ p ∈ m.run.positive s := by
  simp [observes,thenDo,prune,probe,positive_conj,Set.Nonempty]

theorem distinguish (m n : Model W V E) :
    m.run = n.run ↔ (∀ s p, observes m s p ↔ observes n s p) ∧
      (∀ s p, observes (deny m) s p ↔ observes (deny n) s p) := by
  simp only [detects,deny,positive_neg]
  constructor
  · intro h
    rw [h]
    simp
  · rintro ⟨h,k⟩
    have x : m.run.positive = n.run.positive := funext fun s => Set.ext (h s)
    have y : m.run.negative = n.run.negative := funext fun s => Set.ext (k s)
    cases m with
    | mk r =>
      cases n with
      | mk t => cases r; cases t; congr

end Elliott2023.Reach.Abstract
