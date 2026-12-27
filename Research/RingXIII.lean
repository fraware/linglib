import Research.NativeXIII
import Research.Origin

open DynamicSemantics BilateralUpdate
namespace Elliott2023.Reach.RingXIII
open Joint NativeXIII BoxTests Origin Assertable
noncomputable section

variable {W V E : Type}
variable (a : Nat → BilateralUpdate W V E)

def oldB := ~((raw (a 0) ⊙ raw (a 1)) ⊙ raw (a 2))
def newB := deny (thenDo (thenDo (box (prune (a 0))) (box (prune (a 1)))) (box (prune (a 2))))

/-- Data required of the concrete rows *after* resetting. A negative
role is indexed by a station and a date. The last field describes
only shared ancestors, before computing any modal or quantified test. -/
structure Layout (n : Nat) (s : Team W V E) (v l : Nat → Prop)
    (row : Nat → E → Pt W V E) : Prop where
  neg : ∀ k, k < 3 → ∀ p, p ∈ (a k).negative s ↔
    ∃ i < n, v i ∧ i % 3 = k ∧ ∃ d, p = row i d
  inside : ∀ k, k < 3 → (a k).negative s ⊆ s
  link : ∀ i < n, v i → ∀ d,
    (∃ p ∈ s, p ≤ row i d ∧ ∃ q ∈ (a (i % 3)).positive s, p ≤ q) ↔
    ∃ e : E, ∃ j < n, v j ∧ yes n (i % 3) j ∧ d = e ∧ common n l i j

variable {a} {n : Nat} {s : Team W V E} {v l : Nat → Prop} {row : Nat → E → Pt W V E}

theorem three (P : Nat → Prop) : (P 0 ∨ P 1 ∨ P 2) ↔ ∃ k < 3, P k := by
  constructor
  · rintro (t|t|t)
    exacts [⟨0,by decide,t⟩,⟨1,by decide,t⟩,⟨2,by decide,t⟩]
  · rintro ⟨k,h,t⟩
    have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases this with rfl|rfl|rfl <;> tauto

theorem rawHit [Nonempty E] (h : Layout a n s v l row) :
    ((oldB a).positive s).Nonempty ↔ ∃ i < n, v i := by
  have b (p) : p ∈ (oldB a).positive s ↔ p ∈ s ∧ ∃ k < 3, ((a k).negative s).Nonempty := by
    rw [oldB,rawThree,three (fun k => ((a k).negative s).Nonempty)]
  constructor
  · rintro ⟨p,t⟩
    obtain ⟨_,k,q,u,z⟩ := (b p).mp t
    obtain ⟨i,x,y,_⟩ := (h.neg k q u).mp z
    exact ⟨i,x,y⟩
  · rintro ⟨i,x,y⟩
    obtain ⟨d⟩ := ‹Nonempty E›
    have k : i % 3 < 3 := by omega
    have z := (h.neg _ k (row i d)).mpr ⟨i,x,y,rfl,d,rfl⟩
    exact ⟨_,(b _).mpr ⟨h.inside _ k z,_,k,_,z⟩⟩

theorem jointHit (h : Layout a n s v l row) :
    ((newB a).run.positive s).Nonempty ↔ copied E n v l := by
  have b (p) : p ∈ (newB a).run.positive s ↔
      p ∈ s ∧ ∃ k < 3, ((prune (a k)).run.negative s).Nonempty := by
    rw [newB,certifiedThree,three (fun k => ((prune (a k)).run.negative s).Nonempty)]
  constructor
  · rintro ⟨p,t⟩
    obtain ⟨_,k,q,u,z⟩ := (b p).mp t
    obtain ⟨i,x,y,rfl,d,rfl⟩ := (h.neg k q u).mp z.1
    refine ⟨d,i,x,y,fun r => ?_⟩
    obtain ⟨j,hj,e,w,hw,c⟩ := (h.link i x y d).mpr r
    exact z.2.2 _ hj e _ hw c
  · rintro ⟨d,i,x,y,z⟩
    have k : i % 3 < 3 := by omega
    have t := (h.neg _ k (row i d)).mpr ⟨i,x,y,rfl,d,rfl⟩
    have u := h.inside _ k t
    refine ⟨_,(b _).mpr ⟨u,_,k,row i d,t,?_,?_⟩⟩
    · exact fun r => z ((h.link i x y d).mp ⟨_,u,le_rfl,_,r,le_rfl⟩)
    · exact fun _ j c _ w e => z ((h.link i x y d).mp ⟨_,j,c,_,w,e⟩)

theorem minimum [DecidableEq V] [Nonempty E] (x : V) (P : W → Prop) (r : BilateralUpdate W V E)
    (ne : s.Nonempty) (fresh : ∀ p ∈ s, x ∉ p.domain)
    (hn : 0 < n) (div : n % 3 = 0)
    (h : Layout a n (r.positive (State.randomAssign s x)) v l row) :
    reversal (exists_ x (oldScope (r ⊙ oldB a) P))
      (introduce x (newScope (thenDo (prune r) (newB a)) P)).run s x ↔
      splitWorld P (State.randomAssign s x) ∧ ∀ i < n, v i ∧ l i := by
  refine (root (r ⊙ oldB a) (thenDo (prune r) (newB a)) P s x ne fresh).trans ?_
  have e : (thenDo (prune r) (newB a)).run.positive (State.randomAssign s x) =
      (newB a).run.positive (r.positive (State.randomAssign s x)) := positive_conj
  simp only [positive_conj,e,rawHit h,jointHit h,copies,exposure div,ring n hn]

end
end Elliott2023.Reach.RingXIII
