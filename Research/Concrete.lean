import Research.RingXIII
import Research.Stars

open DynamicSemantics BilateralUpdate
namespace Elliott2023.Reach.Concrete
open Joint NativeXIII RingXIII Origin Assertable
noncomputable section

inductive Slot where
  | seed | date | tag (k : Nat) | role (k : Nat)
  deriving DecidableEq
open Slot
abbrev Point := Pt Bool Slot Nat
abbrev S := Set Point

def prev (n i : Nat) := if i = 0 then n-1 else i-1

def station (n i : Nat) : Point := ⟨false,fun
  | seed => .some 0
  | date => .none
  | tag k => if k = i%2 then .some i else if k = prev n i%2 then .some (prev n i) else .none
  | role k => if k = i%3 then .some 0 else if k = prev n i%3 then .some 1 else .none⟩

def segment (i : Nat) : Point := ⟨false,fun
  | seed => .some (1+i%2)
  | tag k => if k = i%2 then .some i else .none
  | _ => .none⟩

def anchor : Point := ⟨true,fun x => if x = seed then .some 0 else .none⟩
def input (n : Nat) : S := {p | p = anchor ∨
    (∃ i < n, p = station n i) ∨ ∃ i < n, p = segment i}

def finish (p : Point) (d : Nat) := (p.update date (.some d)).update seed (.some 0)
def reset : U Bool Slot Nat := exists_ seed (pred1 (fun e _ => e = 0) seed)
def A (k : Nat) : U Bool Slot Nat := pred1 (fun e _ => e = 1) (role k)
def post (s : S) := reset.positive (State.randomAssign s date)
def row (n i : Nat) := finish (station n i)

variable {n i j r d e : Nat} {s : S}

theorem generate (p : Point) : p ∈ post s ↔ ∃ q ∈ s, ∃ t, p = finish q t := by
  simp only [post,reset,exists_,mem_positive_pred1,State.randomAssign,Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨_,⟨q,u,t,rfl⟩,b,rfl⟩,_,h,rfl⟩
    have z : 0 = b := by simpa using h
    subst b
    exact ⟨q,u,t,rfl⟩
  · rintro ⟨q,u,t,rfl⟩
    exact ⟨⟨_,⟨q,u,t,rfl⟩,0,rfl⟩,0,by simp [finish],rfl⟩

theorem parity (h : n % 6 = 0) (hi : i < n) :
    i % 2 ≠ prev n i % 2 ∧ i % 3 ≠ prev n i % 3 := by
  unfold prev
  split <;> omega

theorem back (hr : r < n) (hi : i < n) : next n r = i ↔ r = prev n i := by
  unfold next prev
  split <;> split <;> omega

theorem tag_read (h : n % 6 = 0) (hi : i < n) (hr : r < n) :
    r ∈ (station n i).assignment (tag (r%2)) ↔ incident n r i := by
  have z := (parity h hi).1
  simp only [station,incident,back hr hi]
  split_ifs <;> simp <;> omega

theorem tag_unique (h : n % 6 = 0) (hi : i < n) (hj : j < n)
    (t : ∀ k v, v ∈ (station n i).assignment (tag k) →
      v ∈ (station n j).assignment (tag k)) : i = j := by
  have hp : prev n i < n := by unfold prev; split <;> omega
  have a := (tag_read h hj hi).mp (t _ _ ((tag_read h hi hi).mpr (.inl rfl)))
  have b := (tag_read h hj hp).mp (t _ _ ((tag_read h hi hp).mpr (.inr ((back hp hi).mpr rfl))))
  simp only [incident,back hi hj,back hp hj] at a b
  unfold prev at a b
  split at a <;> split at b <;> omega

theorem linked (h : n % 6 = 0) (hi : i < n) (hr : r < n) :
    finish (segment r) e ≤ row n i d ↔ e = d ∧ incident n r i := by
  constructor
  · intro t
    have a := t.2 date e (by simp [finish])
    have b := t.2 (tag (r%2)) r (by simp [finish,segment])
    exact ⟨by simpa [row,finish] using a,(tag_read h hi hr).mp (by simpa [row,finish] using b)⟩
  · rintro ⟨rfl,u⟩
    refine Possibility.le_def.mpr ⟨rfl,?_⟩
    intro x v t
    cases x with
    | tag k =>
      by_cases z : k = r%2
      · subst k
        have w : v = r := by simpa [finish,segment] using t
        subst v
        simpa [row,finish] using (tag_read h hi hr).mpr u
      · simp [finish,segment,z] at t
    | seed => simpa [finish,row] using t
    | date => simpa [finish,row] using t
    | role k => simp [finish,segment] at t

theorem equal (h : n % 6 = 0) (hi : i < n) (hj : j < n) (t : row n i e ≤ row n j d) :
    e = d ∧ i = j := by
  exact ⟨by simpa [row,finish] using t.2 date e (by simp [row,finish]),
    tag_unique h hi hj (fun k v a => by
      simpa [row,finish] using t.2 (tag k) v (by simpa [row,finish] using a))⟩

theorem negRow (k : Nat) :
    row n i d ∈ (A k).negative (post s) ↔ row n i d ∈ post s ∧ i%3 = k := by
  simp only [A,mem_negative_pred1,row,finish,Possibility.update_assignment,
    Function.update_of_ne (show role k ≠ seed by intro e; contradiction),
    Function.update_of_ne (show role k ≠ date by intro e; contradiction),station]
  split_ifs <;> simp <;> omega

theorem posRow (h : n%6 = 0) (hi : i < n) (k : Nat) :
    row n i d ∈ (A k).positive (post s) ↔ row n i d ∈ post s ∧ yes n k i := by
  have y : yes n k i ↔ prev n i%3 = k := by
    constructor
    · rintro ⟨r,hr,u,a⟩
      exact (back hr hi).mp u ▸ a
    · intro a
      have t : prev n i < n := by unfold prev; split <;> omega
      exact ⟨_,t,(back t hi).mpr rfl,a⟩
  have z := (parity h hi).2
  rw [y]
  simp only [A,mem_positive_pred1,row,finish,Possibility.update_assignment,
    Function.update_of_ne (show role k ≠ seed by intro e; contradiction),
    Function.update_of_ne (show role k ≠ date by intro e; contradiction),station]
  split_ifs <;> simp <;> omega

theorem stationOnly (sub : s ⊆ input n) (p : Point) (k : Nat)
    (t : p ∈ post s) (b : ∃ v, v ∈ p.assignment (role k)) :
    ∃ i < n, station n i ∈ s ∧ ∃ d, p = row n i d := by
  obtain ⟨q,u,d,rfl⟩ := (generate _).mp t
  rcases sub u with rfl | ⟨i,hi,rfl⟩ | ⟨i,_,rfl⟩
  · simp [finish,anchor] at b
  · exact ⟨i,hi,u,d,rfl⟩
  · simp [finish,segment] at b

theorem ancestor (h : n%6 = 0) (sub : s ⊆ input n) (hi : i < n)
    (hj : j < n) (vi : station n i ∈ s) :
    (∃ p ∈ post s, p ≤ row n i d ∧ p ≤ row n j e) ↔
      d = e ∧ common n (fun r => segment r ∈ s) i j := by
  constructor
  · rintro ⟨p,t,a,b⟩
    obtain ⟨q,u,f,rfl⟩ := (generate _).mp t
    rcases sub u with rfl | ⟨r,hr,rfl⟩ | ⟨r,hr,rfl⟩
    · have z : true = false := a.1
      contradiction
    · obtain ⟨rfl,rfl⟩ := equal h hr hi a
      obtain ⟨rfl,rfl⟩ := equal h hr hj b
      exact ⟨rfl,.inl rfl⟩
    · obtain ⟨rfl,x⟩ := (linked h hi hr).mp a
      obtain ⟨rfl,y⟩ := (linked h hj hr).mp b
      exact ⟨rfl,.inr ⟨r,hr,u,x,y⟩⟩
  · rintro ⟨rfl,rfl|⟨r,hr,u,x,y⟩⟩
    · exact ⟨_,(generate _).mpr ⟨_,vi,d,rfl⟩,le_rfl,le_rfl⟩
    · exact ⟨_,(generate _).mpr ⟨_,u,d,rfl⟩,(linked h hi hr).mpr ⟨rfl,x⟩,
        (linked h hj hr).mpr ⟨rfl,y⟩⟩

theorem layout (h : n%6 = 0) (sub : s ⊆ input n) :
    Layout A n (post s) (fun i => station n i ∈ s) (fun i => segment i ∈ s) (row n) := by
  constructor
  · intro k _ p
    constructor
    · intro t
      obtain ⟨u,v,b,_⟩ := mem_negative_pred1.mp t
      obtain ⟨i,hi,z,d,rfl⟩ := stationOnly sub p k u ⟨v,b⟩
      exact ⟨i,hi,z,((negRow k).mp t).2,d,rfl⟩
    · rintro ⟨i,_,z,rfl,d,rfl⟩
      exact (negRow _).mpr ⟨(generate _).mpr ⟨_,z,d,rfl⟩,rfl⟩
  · exact fun _ _ _ a => (mem_negative_pred1.mp a).1
  · intro i hi vi d
    constructor
    · rintro ⟨p,t,a,q,b,c⟩
      obtain ⟨u,v,w,_⟩ := mem_positive_pred1.mp b
      obtain ⟨j,hj,z,e,rfl⟩ := stationOnly sub q (i%3) u ⟨v,w⟩
      exact ⟨e,j,hj,z,((posRow h hj _).mp b).2,(ancestor h sub hi hj vi).mp ⟨p,t,a,c⟩⟩
    · rintro ⟨e,j,hj,z,y,m⟩
      obtain ⟨p,t,a,c⟩ := (ancestor h sub hi hj vi (d := d) (e := e)).mpr m
      exact ⟨p,t,a,_,(posRow h hj _).mpr ⟨(generate _).mpr ⟨_,z,e,rfl⟩,y⟩,c⟩

def opposite (s : S) :=
  reversal (exists_ date (oldScope (reset ⊙ oldB A) (fun w => w = true)))
    (introduce date (newScope (thenDo (prune reset) (newB A)) (fun w => w = true))).run s date

theorem exact_team (h : n%6 = 0) (hn : 0 < n) (sub : s ⊆ input n) (ne : s.Nonempty) :
    opposite s ↔ s = input n := by
  have fresh : ∀ p ∈ s, date ∉ p.domain := by
    intro p t
    rcases sub t with rfl | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ <;> simp [anchor,station,segment]
  refine (RingXIII.minimum date (fun w => w = true) reset ne fresh hn (by omega)
    (layout h sub)).trans ?_
  constructor
  · rintro ⟨⟨⟨_,⟨q,u,_,rfl⟩,w⟩,_⟩,allRows⟩
    have a : anchor ∈ s := by
      rcases sub u with rfl | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩
      · exact u
      all_goals contradiction
    apply Set.Subset.antisymm sub
    rintro _ (rfl | ⟨j,b,rfl⟩ | ⟨j,b,rfl⟩)
    exacts [a,(allRows j b).1,(allRows j b).2]
  · rintro rfl
    refine ⟨⟨⟨_,⟨anchor,.inl rfl,0,rfl⟩,rfl⟩,
      ⟨_,⟨station n 0,.inr (.inl ⟨0,hn,rfl⟩),0,rfl⟩,by intro e; contradiction⟩⟩,?_⟩
    exact fun j b => ⟨.inr (.inl ⟨j,b,rfl⟩),.inr (.inr ⟨j,b,rfl⟩)⟩

theorem agree {p q t : Point} (u : p ≤ t) (v : q ≤ t) (x : Slot) (a b : Nat)
    (l : a ∈ p.assignment x) (m : b ∈ q.assignment x) : a = b :=
  Part.mem_unique (u.2 x a l) (v.2 x b m)

theorem separate (h : n%6 = 0) : Stars.separated (input n) := by
  intro p hp q hq t u v
  have w := u.1.trans v.1.symm
  rcases hp with rfl|⟨i,hi,rfl⟩|⟨i,hi,rfl⟩ <;>
    rcases hq with rfl|⟨j,hj,rfl⟩|⟨j,hj,rfl⟩
  · rfl
  · contradiction
  · contradiction
  · contradiction
  · apply congrArg (station n)
    apply tag_unique h hi hj
    intro k b a
    have z : ∃ c, c ∈ (station n j).assignment (tag k) := by
      simp only [station] at a ⊢
      have f := (parity h hj).1
      split_ifs at a ⊢ <;> simp_all <;> omega
    obtain ⟨c,m⟩ := z
    exact (agree u v _ _ _ a m).symm ▸ m
  · have := agree u v seed 0 (1+j%2) (by simp [station]) (by simp [segment])
    omega
  · contradiction
  · have := agree u v seed (1+i%2) 0 (by simp [segment]) (by simp [station])
    omega
  · have z := agree u v seed (1+i%2) (1+j%2) (by simp [segment]) (by simp [segment])
    have e : i%2 = j%2 := by omega
    exact congrArg segment (agree u v (tag (i%2)) i j (by simp [segment]) (by simp [segment,e]))


def enumerate (n i : Nat) := if i < n then station n i else if i < 2*n then segment (i-n) else anchor

theorem enumeration (n : Nat) :
    Set.range (fun i : Fin (2*n+1) => enumerate n i) = input n := by
  ext p
  constructor
  · rintro ⟨i,rfl⟩
    simp only [enumerate]
    split_ifs
    · exact .inr (.inl ⟨_,by omega,rfl⟩)
    · exact .inr (.inr ⟨_,by omega,rfl⟩)
    · exact .inl rfl
  · rintro (rfl|⟨i,t,rfl⟩|⟨i,t,rfl⟩)
    · exact ⟨⟨2*n,by omega⟩,by simp [enumerate,show ¬ 2*n < n by omega]⟩
    · exact ⟨⟨i,by omega⟩,by simp [enumerate,t]⟩
    · exact ⟨⟨i+n,by omega⟩,by simp [enumerate,show i+n < 2*n by omega]⟩

theorem injection (h : n%6 = 0) :
    Function.Injective (fun i : Fin (2*n+1) => enumerate n i) := by
  intro i j e
  apply Fin.ext
  simp only [enumerate] at e
  split_ifs at e
  · exact tag_unique h (by omega) (by omega) (by rw [e]; exact fun _ _ t => t)
  · have z := congrArg (fun p : Point => p.assignment seed) e
    simp [station,segment] at z
    omega
  · have q := congrArg Possibility.world e; simp [station,anchor] at q
  · have z := congrArg (fun p : Point => p.assignment seed) e
    simp [station,segment] at z
  · have z := congrArg (fun p : Point => p.assignment seed) e
    simp [segment] at z
    have a := congrArg (fun p : Point => p.assignment (tag ((i.val-n)%2))) e
    simp [segment,z] at a
    omega
  · have q := congrArg Possibility.world e; simp [segment,anchor] at q
  · have q := congrArg Possibility.world e; simp [station,anchor] at q
  · have q := congrArg Possibility.world e; simp [segment,anchor] at q
  · omega

end
end Elliott2023.Reach.Concrete
