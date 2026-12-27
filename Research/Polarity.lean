import Std

/-! Rowwise representation. A and B are the observations accessible to the
positive and negative decisions. A legal pair comes from one live test point.
The orders express increases in evidence. -/
namespace Elliott2023.Reach.Polarity
variable {A B : Type} (L : A → A → Prop) (M : B → B → Prop)
  (K : A → B → Prop) (P : A → Prop) (N : B → Prop)

def Upper {T : Type} (r : T → T → Prop) (f : T → Prop) :=
  ∀ a b, r a b → f a → f b

def Coherent := ∀ a b, K a b → P a → ¬ N b

/-- At b, no extension of b is realized jointly with a positive hit. -/
def polar (b : B) := ∀ a d, P a → M b d → ¬ K a d

theorem upper (tr : ∀ a b c, M a b → M b c → M a c) :
    Upper M (polar M K P) :=
  fun _ _ h n x d p t => n x d p (tr _ _ _ h t)

theorem representation (refl : ∀ b, M b b) (u : Upper M N) :
    Coherent K P N ↔ ∀ b, N b → polar M K P b := by
  constructor
  · exact fun h b n a d p m k => h a d k p (u _ _ m n)
  · exact fun h a b k p n => h b n a b p (refl b) k

/-- The guarded upper envelope is the greatest coherent extension
respecting a fixed upper raw denial permission. -/
theorem greatest (refl : ∀ b, M b b) (tr : ∀ a b c, M a b → M b c → M a c)
    (u : Upper M N) :
    let G := fun b => N b ∧ polar M K P b
    Upper M G ∧ Coherent K P G ∧
      ∀ F, Upper M F → Coherent K P F → (∀ b, F b → N b) → ∀ b, F b → G b := by
  intro G
  have v : Upper M G := fun a b m g => ⟨u a b m g.1, upper M K P tr a b m g.2⟩
  exact ⟨v,(representation M K P G refl v).mpr fun _ h => h.2,
    fun F f h t b e => ⟨t b e,(representation M K P F refl f).mp h b e⟩⟩

/-- Maximal coherent pairs, allowing simultaneous enlargement of both signs. -/
def MaxPair :=
  Upper L P ∧ Upper M N ∧ Coherent K P N ∧
    ∀ F G, Upper L F → Upper M G → Coherent K F G →
      (∀ a, P a → F a) → (∀ b, N b → G b) →
      (∀ a, F a → P a) ∧ (∀ b, G b → N b)

theorem maximal (rl : ∀ a, L a a) (rm : ∀ b, M b b)
    (tl : ∀ a b c, L a b → L b c → L a c)
    (tm : ∀ a b c, M a b → M b c → M a c) :
    MaxPair L M K P N ↔
      (∀ a, P a ↔ polar L (fun b a => K a b) N a) ∧
      (∀ b, N b ↔ polar M K P b) := by
  let D := fun b a => K a b
  constructor
  · rintro ⟨p,n,c,h⟩
    have d : Coherent D N P := fun b a k y x => c a b k x y
    have i := (representation L D N P rl p).mp d
    have j := (representation M K P N rm n).mp c
    have x : Coherent K (polar L D N) N := fun a b k v y => v b a y (rl a) k
    have y : Coherent K P (polar M K P) := fun a b k v z => z a b v (rm b) k
    exact ⟨fun a => ⟨i a,(h _ _ (upper L D N tl) n x i (fun _ z => z)).1 a⟩,
      fun b => ⟨j b,(h _ _ p (upper M K P tm) y (fun _ z => z) j).2 b⟩⟩
  · rintro ⟨i,j⟩
    refine ⟨fun a b l p => (i b).mpr (upper L D N tl a b l ((i a).mp p)),
      fun a b m n => (j b).mpr (upper M K P tm a b m ((j a).mp n)),
      fun a b k p n => (j b).mp n a b p (rm b) k, ?_⟩
    intro F G f g h s t
    exact ⟨fun a x => (i a).mpr fun b d n l k => h d b k (f a d l x) (t b n),
      fun b y => (j b).mpr fun a d p m k => h a d k (s a p) (g b d m y)⟩

/-- If every pair of observations is attainable, independent sign decisions
cannot both fire, even at different inputs. -/
theorem independent (full : ∀ a b, K a b) (h : Coherent K P N) (p : ∃ a, P a) :
    ∀ b, ¬ N b := by
  obtain ⟨a,t⟩ := p
  exact fun b => h a b (full a b) t

variable {Z : Type} (a : Z → A) (b : Z → B)

def realized (x : A) (y : B) := ∃ z, a z = x ∧ b z = y

/-- Z indexes live queries (scope, state and input point). A positive
or negative decision on Z factors through its own observation preorder
exactly when it respects every comparison visible through that observation.
The lift here uses the least upward extensions of the observed decisions. -/
theorem factor (rl : ∀ x, L x x) (rm : ∀ y, M y y)
    (tl : ∀ x y z, L x y → L y z → L x z)
    (tm : ∀ x y z, M x y → M y z → M x z) (p n : Z → Prop) :
    (Upper (fun i j => L (a i) (a j)) p ∧ Upper (fun i j => M (b i) (b j)) n ∧
      ∀ i, p i → ¬ n i) ↔
    ∃ F G, Upper L F ∧ Upper M G ∧ (∀ i, p i ↔ F (a i)) ∧ (∀ i, n i ↔ G (b i)) ∧
      ∀ y, G y → polar M (realized a b) F y := by
  constructor
  · rintro ⟨u,v,c⟩
    let F := fun x => ∃ i, p i ∧ L (a i) x
    let G := fun y => ∃ i, n i ∧ M (b i) y
    have f : Upper L F := by
      rintro x y k ⟨i,h,l⟩
      exact ⟨i,h,tl _ _ _ l k⟩
    have g : Upper M G := by
      rintro x y k ⟨i,h,l⟩
      exact ⟨i,h,tm _ _ _ l k⟩
    have s (i) : p i ↔ F (a i) :=
      ⟨fun h => ⟨i,h,rl _⟩,fun ⟨j,h,l⟩ => u j i l h⟩
    have t (i) : n i ↔ G (b i) :=
      ⟨fun h => ⟨i,h,rm _⟩,fun ⟨j,h,l⟩ => v j i l h⟩
    refine ⟨F,G,f,g,s,t,(representation M _ F G rm g).mp ?_⟩
    rintro _ _ ⟨i,rfl,rfl⟩ h k
    exact c i ((s i).mpr h) ((t i).mpr k)
  · rintro ⟨F,G,f,g,s,t,h⟩
    exact ⟨fun i j k l => (s j).mpr (f _ _ k ((s i).mp l)),
      fun i j k l => (t j).mpr (g _ _ k ((t i).mp l)),
      fun i x y => h _ ((t i).mp y) _ _ ((s i).mp x) (rm _) ⟨i,rfl,rfl⟩⟩

end Elliott2023.Reach.Polarity
