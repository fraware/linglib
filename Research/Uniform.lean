import Research.Policies

/-! Classify policies shared across any number of test instances.
Use disjoint tags for different constructors, or identify observations
to force uniform decisions. Ranges include only live modal inputs. -/
namespace Elliott2023.Reach.Uniform
open Polarity
variable {A B I J : Type} (L : A → A → Prop) (M : B → B → Prop)
  (K : A → B → Prop) (P : A → Prop)
  (pool : I → A → Prop) (goal : I → Prop)

def hit := ∀ i, (∃ x, pool i x ∧ P x) ↔ goal i

/-- An observation is safe if all its extensions are permitted and
none occurs in a test that is supposed to fail. -/
def safe (allow : A → Prop) (x : A) :=
  ∀ y, L x y → allow y ∧ ∀ i, pool i y → goal i

theorem classify (r : ∀ x, L x x) (u : Upper L P) (allow : A → Prop) :
    ((∀ x, P x → allow x) ∧ hit P pool goal) ↔
    (∀ x, P x → safe L pool goal allow x) ∧
      ∀ i, goal i → ∃ x, pool i x ∧ P x := by
  constructor
  · rintro ⟨a,h⟩
    exact ⟨fun x p y l => ⟨a _ (u x y l p),fun i t => (h i).mp ⟨y,t,u x y l p⟩⟩,
      fun i => (h i).mpr⟩
  · rintro ⟨a,h⟩
    exact ⟨fun x p => (a x p x (r x)).1,fun i =>
      ⟨fun ⟨x,t,p⟩ => (a x p x (r x)).2 i t,h i⟩⟩

/-- Fix positive decisions. Negative feasibility is determined by one
explicit candidate, including on infinite observation spaces. -/
theorem feasible (r : ∀ x, M x x) (t : ∀ x y z, M x y → M y z → M x z)
    (raw : B → Prop) (tests : J → B → Prop) (target : J → Prop) :
    let G := safe M tests target (fun y => raw y ∧ polar M K P y)
    (∃ F, Upper M F ∧ Coherent K P F ∧ (∀ y, F y → raw y) ∧ hit F tests target) ↔
      ∀ j, target j → ∃ y, tests j y ∧ G y := by
  intro G
  constructor
  · rintro ⟨F,u,c,a,h⟩ j g
    obtain ⟨y,b,q⟩ := (h j).mpr g
    exact ⟨y,b,fun z m => ⟨⟨a z (u y z m q),
      (representation M K P F r u).mp c z (u y z m q)⟩,
      fun i k => (h i).mp ⟨z,k,u y z m q⟩⟩⟩
  · intro h
    have u : Upper M G := fun _ _ e b z m => b z (t _ _ _ e m)
    have a := (classify M G tests target r u raw).mpr
      ⟨fun y q z m => ⟨(q z m).1.1,(q z m).2⟩,h⟩
    exact ⟨G,u,(representation M K P G r u).mpr (fun y q => (q y (r y)).1.2),a⟩

end Elliott2023.Reach.Uniform
