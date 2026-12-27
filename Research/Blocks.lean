import Research.BoxTests
import Research.Threshold

open DynamicSemantics BilateralUpdate
namespace Elliott2023.Reach.Blocks
open Joint Threshold Cycle

variable {W V E : Type}

def blocked (a : BilateralUpdate W V E) (s : Set (Pt W V E)) (p : Pt W V E) :=
  ∃ q ∈ s, q ≤ p ∧ ∃ t ∈ a.positive s, q ≤ t

theorem retained (a : BilateralUpdate W V E) (s) (p)
    (h : p ∈ a.negative s → p ∈ s) :
    p ∈ (prune a).run.negative s ↔ p ∈ a.negative s ∧ ¬ blocked a s p := by
  constructor
  · rintro ⟨t,_,k⟩
    exact ⟨t,fun ⟨q,u,v,r,b,c⟩ => k q u v r b c⟩
  · rintro ⟨t,k⟩
    exact ⟨t,fun b => k ⟨p,h t,le_rfl,p,b,le_rfl⟩,
      fun q u v r b c => k ⟨q,u,v,r,b,c⟩⟩

/-- Abstract the two facts that need checking on a concrete incidence
encoding. Index the three strict predicates by residues modulo three. -/
structure Layout (n : Nat) (s : Set (Pt W V E)) (a : Nat → BilateralUpdate W V E)
    (r l : Nat → Pt W V E) : Prop where
  neg : ∀ k, k < 3 → ∀ p, p ∈ (a k).negative s ↔
    ∃ i < n, i % 3 = k ∧ r i ∈ s ∧ p = r i
  link : ∀ i < n, r i ∈ s → (blocked (a (i % 3)) s (r i) ↔
    l i ∈ s ∧ r (nextRow n i) ∈ s)

variable {n : Nat} {s : Set (Pt W V E)} {a : Nat → BilateralUpdate W V E}
    {r l : Nat → Pt W V E}

theorem three (P : Nat → Prop) : (P 0 ∨ P 1 ∨ P 2) ↔ ∃ k < 3, P k := by
  constructor
  · rintro (t|t|t)
    exacts [⟨0,by decide,t⟩,⟨1,by decide,t⟩,⟨2,by decide,t⟩]
  · rintro ⟨k,h,t⟩
    have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases this with rfl|rfl|rfl <;> tauto

theorem raw_hit (h : Layout n s a r l) :
    (∃ k < 3, ((a k).negative s).Nonempty) ↔ ∃ i < n, r i ∈ s := by
  constructor
  · rintro ⟨k,b,p,t⟩
    obtain ⟨i,u,_,w,_⟩ := (h.neg k b p).mp t
    exact ⟨i,u,w⟩
  · rintro ⟨i,u,w⟩
    have m : i % 3 < 3 := by omega
    exact ⟨_,m,_,(h.neg _ m _).mpr ⟨i,u,rfl,w,rfl⟩⟩

theorem defect_hit (h : Layout n s a r l) :
    (∃ k < 3, ((prune (a k)).run.negative s).Nonempty) ↔
      defect n (fun i => r i ∈ s) (fun i => l i ∈ s) := by
  have sub (k) (b : k < 3) (p) (t : p ∈ (a k).negative s) : p ∈ s := by
    obtain ⟨i,_,_,w,rfl⟩ := (h.neg k b p).mp t
    exact w
  constructor
  · rintro ⟨k,b,p,t⟩
    obtain ⟨u,v⟩ := (retained _ _ _ (sub k b p)).mp t
    obtain ⟨i,g,rfl,w,rfl⟩ := (h.neg k b p).mp u
    exact ⟨i,g,w,fun z => v ((h.link i g w).mpr z)⟩
  · rintro ⟨i,g,w,z⟩
    have m : i % 3 < 3 := by omega
    exact ⟨_,m,r i,(retained _ _ _ (sub _ m _)).mpr
      ⟨(h.neg _ m _).mpr ⟨i,g,rfl,w,rfl⟩,fun v => z ((h.link i g w).mp v)⟩⟩

noncomputable section
open BoxTests

def old (a : Nat → BilateralUpdate W V E) :=
  ~((raw (a 0) ⊙ raw (a 1)) ⊙ raw (a 2))
def revised (a : Nat → BilateralUpdate W V E) :=
  deny (thenDo (thenDo (BoxTests.box (prune (a 0))) (BoxTests.box (prune (a 1))))
    (BoxTests.box (prune (a 2))))

theorem separation (hn : 2 ≤ n) (h : Layout n s a r l) :
    (((old a).positive s).Nonempty ∧ ¬ ((revised a).run.positive s).Nonempty) ↔
      ∀ i < n, r i ∈ s ∧ l i ∈ s := by
  have x (p) : p ∈ (old a).positive s ↔ p ∈ s ∧ ∃ i < n, r i ∈ s := by
    rw [old,rawThree,← raw_hit h,← three (fun k => ((a k).negative s).Nonempty)]
  have y (p) : p ∈ (revised a).run.positive s ↔ p ∈ s ∧
      defect n (fun i => r i ∈ s) (fun i => l i ∈ s) := by
    rw [revised,certifiedThree,← defect_hit h,
      ← three (fun k => ((prune (a k)).run.negative s).Nonempty)]
  rw [← Threshold.zero n hn (fun i => r i ∈ s) (fun i => l i ∈ s)]
  constructor
  · rintro ⟨⟨p,t⟩,k⟩
    obtain ⟨u,v⟩ := (x p).mp t
    exact ⟨v,fun z => k ⟨p,(y p).mpr ⟨u,z⟩⟩⟩
  · rintro ⟨⟨i,u,v⟩,z⟩
    exact ⟨⟨r i,(x _).mpr ⟨v,i,u,v⟩⟩,fun ⟨p,t⟩ => z ((y p).mp t).2⟩

end
end Elliott2023.Reach.Blocks
