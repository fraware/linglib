import Research.Concrete

open DynamicSemantics BilateralUpdate
namespace Elliott2023.Reach.History
open Concrete Slot NativeXIII Classical
noncomputable section

def idx : Slot → Nat
  | seed => 0
  | tag k => if k < 2 then k+1 else 6
  | role k => if k < 3 then k+3 else 6
  | date => 6

def slot (k : Nat) := if k = 0 then seed else if k < 3 then tag (k-1) else role (k-3)
def cut (k : Nat) (p : Point) : Point :=
  ⟨p.world,fun x => if idx x < k then p.assignment x else .none⟩
def stage (n k : Nat) := cut k '' input n
def test (s : S) : U Bool Slot Nat := ofTrivalent fun p => Trivalent.ofProp (p ∈ s)
def cmd (n k : Nat) := test (stage n (k+1)) ⊕ exists_ (slot k) (test (stage n (k+1)))
def run (n : Nat) : Nat → S
  | 0 => {p | ∀ x, p.assignment x = .none}
  | k+1 => (cmd n k).positive (run n k)

variable {n k : Nat} {p q : Point}

theorem index (hk : k < 6) (x : Slot) : idx x = k ↔ x = slot k := by
  cases x <;> simp only [slot,idx] <;> split_ifs <;> simp <;> omega

theorem advance (hk : k < 6) (p : Point) :
    cut (k+1) p = (cut k p).update (slot k) (p.assignment (slot k)) := by
  refine Possibility.ext rfl ?_
  funext x
  by_cases e : x = slot k
  · subst x; simp [cut,(index hk _).mpr rfl]
  · have t := mt (index hk x).mp e
    simp [cut,e,show (idx x < k+1) = (idx x < k) by simp; omega]

theorem fresh (hk : k < 6) (u : p ∈ stage n k) : slot k ∉ p.domain := by
  obtain ⟨p,_,rfl⟩ := u
  simp [cut,(index hk _).mpr rfl]

theorem sameStatus (h : n%6 = 0) (hk : k < 6)
    (u : p ∈ input n) (v : q ∈ input n) (e : cut k p = cut k q) :
    p.assignment (slot k) = .none ↔ q.assignment (slot k) = .none := by
  have w : p.world = q.world := by exact (congrArg Possibility.world e : (cut k p).world = (cut k q).world)
  by_cases z : k = 0
  · subst k
    rcases u with rfl|⟨_,_,rfl⟩|⟨_,_,rfl⟩ <;>
      rcases v with rfl|⟨_,_,rfl⟩|⟨_,_,rfl⟩ <;> simp [anchor,station,segment,slot]
  have b : p.assignment seed = q.assignment seed := by
    simpa [cut,idx,show 0 < k by omega] using congrArg (fun t => t.assignment seed) e
  rcases u with rfl|⟨i,hi,rfl⟩|⟨i,hi,rfl⟩ <;>
    rcases v with rfl|⟨j,hj,rfl⟩|⟨j,hj,rfl⟩
  · rfl
  · contradiction
  · contradiction
  · contradiction
  · by_cases r : k < 3
    · have a := (parity h hi).1
      have c := (parity h hj).1
      simp only [slot,ite_eq_right z,ite_eq_left r,station]
      split_ifs <;> simp <;> omega
    · have ij := tag_unique h hi hj (by
        intro l a t
        have small : l < 2 := by
          simp only [station] at t
          split_ifs at t <;> first | omega | simp at t
        have m := congrArg (fun y => y.assignment (tag l)) e
        simp [cut,idx,small,show l+1 < k by omega] at m
        rw [← m]
        exact t)
      subst i; rfl
  · simp [station,segment] at b; omega
  · contradiction
  · simp [station,segment] at b
  · simp [segment] at b
    unfold slot; split_ifs <;> simp [segment,b]

theorem stable (h : n%6 = 0) (hk : k < 6) (t : p ∈ stage n k)
    (v : p ∈ stage n (k+1)) (a : Nat) :
    p.update (slot k) (.some a) ∉ stage n (k+1) := by
  obtain ⟨q,u,e⟩ := v
  rintro ⟨r,w,b⟩
  have forget (y : Point) : cut k (cut (k+1) y) = cut k y := by
    refine Possibility.ext rfl ?_
    funext x
    simp only [cut]; split_ifs <;> first | rfl | omega
  have erase (y : Point) : cut k (y.update (slot k) (.some a)) = cut k y := by
    refine Possibility.ext rfl ?_
    funext x
    by_cases c : x = slot k
    · subst x; simp [cut,(index hk _).mpr rfl]
    · simp [cut,c]
  have m : cut k q = cut k r := by rw [← forget q,← forget r,e,b,erase]
  have d := Part.eq_none_iff'.mpr (fresh hk t)
  have f := congrArg (fun y => y.assignment (slot k)) e
  have g := congrArg (fun y => y.assignment (slot k)) b
  simp [cut,(index hk _).mpr rfl,d] at f g
  have := (sameStatus h hk u w m).mp f
  simp [g] at this

theorem use (s t : S) (p : Point) : p ∈ (test t).positive s ↔ p ∈ s ∧ p ∈ t := by simp [test]

theorem step (h : n%6 = 0) (hk : k < 6) :
    (cmd n k).positive (stage n k) = stage n (k+1) := by
  let T := stage n (k+1)
  let F := test T
  let G := exists_ (slot k) F
  have child (s : S) (p : Point) : p ∈ G.positive s ↔
      p ∈ State.randomAssign s (slot k) ∧ p ∈ T := use _ _ _
  have skip (p : Point) : p ∈ F.positive (stage n k) ↔ p ∈ stage n k ∧ p ∈ T := use _ _ _
  change (F ⊕ G).positive _ = T
  rw [positive_disj_eq_union]
  ext p
  simp only [Set.mem_union,mem_firstPart,mem_secondPart]
  constructor
  · rintro (⟨b,t⟩|⟨b,t⟩)
    · cases b
      all_goals first | exact ((skip p).mp t.1).2 | exact ((child _ _).mp t).2
    · exact ((child _ _).mp t).2
  · rintro ⟨q,u,rfl⟩
    have old : cut k q ∈ stage n k := ⟨_,u,rfl⟩
    have next : cut (k+1) q ∈ T := ⟨_,u,rfl⟩
    rcases Part.eq_none_or_eq_some (q.assignment (slot k)) with e|⟨a,e⟩
    · have z : cut (k+1) q = cut k q := by
        rw [advance hk,e]
        refine Possibility.ext rfl ?_
        funext x
        by_cases f : x = slot k
        · subst x; simp [cut,(index hk _).mpr rfl]
        · simp [f]
      rw [z] at next ⊢
      have b := (skip _).mpr ⟨old,next⟩
      have empty : G.positive (F.positive (stage n k)) = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        intro p t
        obtain ⟨⟨r,v,a,rfl⟩,m⟩ := (child _ _).mp t
        exact stable h hk ((skip _).mp v).1 ((skip _).mp v).2 a m
      left
      by_cases d : cut k q ∈ G.negative (F.positive (stage n k))
      · exact ⟨.false,d⟩
      · refine ⟨.undefined,b,?_,?_⟩
        · simp [empty]
        · by_contra fail
          obtain ⟨y,hy,r⟩ := mem_lowerClosure.mp fail
          exact d ⟨b,by change _ ∉ lowerClosure (G.positive _); simp [empty],
            mem_lowerClosure.mpr (by obtain ⟨z,t,a⟩ := mem_lowerClosure.mp hy.2.2
                                     exact ⟨z,t,r.trans a⟩)⟩
    · right
      by_cases b : cut k q ∈ T
      · exact (stable h hk old b a (by rw [advance hk,e] at next; exact next)).elim
      refine ⟨.false,(child _ _).mpr ⟨⟨cut k q,?_,a,by rw [advance hk,e]⟩,next⟩⟩
      change _ ∈ (test T).negative _
      simp [test,old,b]


theorem stages (h : n%6 = 0) (hn : 0 < n) (hk : k ≤ 6) : run n k = stage n k := by
  induction k with
  | zero =>
    ext p
    constructor
    · intro u
      change ∀ x, p.assignment x = .none at u
      have z (q : Point) (e : q.world = p.world) : cut 0 q = p := by
        refine Possibility.ext e ?_
        funext x
        simp [cut,u]
      cases e : p.world
      · exact ⟨station n 0,.inr (.inl ⟨0,hn,rfl⟩),z _ e.symm⟩
      · exact ⟨anchor,.inl rfl,z _ e.symm⟩
    · rintro ⟨q,_,rfl⟩ x
      simp [cut]
  | succ k ih => rw [run,ih (by omega),step h (by omega)]

theorem full (h : n%6 = 0) (hn : 0 < n) : run n 6 = input n := by
  rw [stages h hn le_rfl]
  have z (p : Point) (t : p ∈ input n) : cut 6 p = p := by
    refine Possibility.ext rfl ?_
    funext x
    rcases t with rfl|⟨i,hi,rfl⟩|⟨i,hi,rfl⟩ <;> cases x <;>
      simp [cut,idx,anchor,station,segment] <;> grind
  ext p
  constructor
  · rintro ⟨q,t,rfl⟩
    rw [z q t]; exact t
  · exact fun t => ⟨p,t,z p t⟩

theorem reached (h : n%6 = 0) (hn : 0 < n) (s : S) (ne : s.Nonempty)
    (sub : s ⊆ run n 6) : opposite s ↔ s = run n 6 := by
  rw [full h hn] at sub ⊢
  exact exact_team h hn sub ne

end
end Elliott2023.Reach.History
