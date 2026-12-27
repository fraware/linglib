import Research.Dual
import Research.Nested

open DynamicSemantics
namespace Elliott2023.Reach.Compile
open Joint Nested Fibers
variable {W V E X : Type}


inductive Form (W : Type) where
  | gate
  | split (A : W → Prop) (l r : Form W)

noncomputable section
open Classical

def denote (q : Model W V E) : Form W → Model W V E
  | .gate => q
  | .split A l r => splitTest A (denote q l) (denote q r)

def cut (A : W → Prop) (s : List (Pt W V E)) :=
  s.filter (fun p => decide (A p.world))

def tree : Form W → List (Pt W V E) → Tree (Pt W V E)
  | .gate,s => .leaf s
  | .split A l r,s => .fork (tree l (cut A s)) (tree r (cut (fun w => ¬ A w) s))

def rows (s : List (Pt W V E)) := {i | i ∈ s}

theorem restrictRows (A : W → Prop) (s : List (Pt W V E)) :
    rows (cut A s) = {p ∈ rows s | A p.world} := by
  ext i
  simp [rows,cut]

theorem translate (q : Model W V E) (F : (Pt W V E → Prop) → Prop)
    (empty : ¬ F (fun _ => False))
    (spec : ∀ s, (q.run.positive (rows s)).Nonempty ↔ F (fun i => i ∈ s))
    (f : Form W) (s : List (Pt W V E)) :
    ((denote q f).run.positive (rows s)).Nonempty ↔ passes F (tree f s) := by
  induction f generalizing s with
  | gate => exact spec s
  | split A l r ih jh =>
    simp only [tree,passes,← ih,← jh,restrictRows,denote]
    constructor
    · rintro ⟨p,h⟩
      exact ((split_iff _ _ _ _ _).mp h).2
    · rintro ⟨⟨p,h⟩,⟨t,k⟩⟩
      by_cases e : (rows s).Nonempty
      · obtain ⟨i,u⟩ := e
        exact ⟨i,(split_iff _ _ _ _ _).mpr ⟨u,⟨p,h⟩,⟨t,k⟩⟩⟩
      · have z : rows s = ∅ := Set.not_nonempty_iff_eq_empty.mp e
        have no : ¬ (q.run.positive (rows [])).Nonempty := by
          rw [spec]
          simpa using empty
        have dead (g : Form W) : ¬ ((denote q g).run.positive ∅).Nonempty := by
          cases g with
          | gate => simpa [rows,denote] using no
          | split C a b =>
            rintro ⟨i,t⟩
            exact ((split_iff _ _ _ _ _).mp t).1
        simp [z] at h
        exact (dead l ⟨p,h⟩).elim

def flatten {I : Type} : Tree I → List I
  | .leaf s => s
  | .fork a b => flatten a ++ flatten b

theorem recover (f : Form W) (s : List (Pt W V E)) (u)
    (h : Within u (tree f s)) :
    (∀ p ∈ flatten u, p ∈ s) ∧ tree f (flatten u) = u ∧ (flatten u).length = cost u := by
  induction f generalizing s u with
  | gate => cases h with | leaf t => exact ⟨t,rfl,rfl⟩
  | split A l r ih jh =>
    cases h with
    | @fork a b _ _ ha hb =>
      obtain ⟨x,y,z⟩ := ih _ _ ha
      obtain ⟨i,j,k⟩ := jh _ _ hb
      simp only [cut,List.mem_filter,decide_eq_true_eq] at x i
      refine ⟨?_,?_,by simp [flatten,cost,z,k]⟩
      · intro p t
        rcases List.mem_append.mp t with t|t
        · exact (x p t).1
        · exact (i p t).1
      · have app (C : W → Prop) (v w : List (Pt W V E))
            (hv : ∀ p ∈ v, C p.world) (hw : ∀ p ∈ w, ¬ C p.world) :
            cut C v = v ∧ cut C w = [] := by
          simp [cut,List.filter_eq_self,List.filter_eq_nil_iff]
          exact ⟨hv,hw⟩
        obtain ⟨e,g⟩ := app A (flatten a) (flatten b) (fun p t => (x p t).2) (fun p t => (i p t).2)
        obtain ⟨m,n⟩ := app (fun w => ¬ A w) (flatten b) (flatten a)
          (fun p t => (i p t).2) (fun p t => not_not.mpr (x p t).2)
        unfold cut at e g m n
        simp only [flatten,tree,cut,List.filter_append,e,g,m,n,List.append_nil,List.nil_append,y,j]

def test (F : (Pt W V E → Prop) → Prop) : Model W V E :=
  prune ⟨fun s => {p ∈ s | F (fun i => i ∈ s)},fun _ => ∅⟩

theorem gateSpec (F : (Pt W V E → Prop) → Prop) (h : ¬ F (fun _ => False))
    (s : List (Pt W V E)) :
    ((test F).run.positive (rows s)).Nonempty ↔ F (fun i => i ∈ s) := by
  constructor
  · exact fun t => t.choose_spec.2
  · intro t
    cases s with
    | nil => simp at t; exact (h t).elim
    | cons a l => exact ⟨a,by simp [rows],t⟩

def success (F : (Pt W V E → Prop) → Prop) (f : Form W) (s : List (Pt W V E)) :=
  ((denote (test F) f).run.positive (rows s)).Nonempty

theorem small (R B : Pt W V E → X → Prop) (f : Form W) (s : List (Pt W V E))
    (yes : success (repaired R B) f s)
    (no : ¬ success (printed (fun p => p.world) R B) f s) :
    ∃ t, (∀ p ∈ t, p ∈ s) ∧ success (repaired R B) f t ∧
      ¬ success (printed (fun p => p.world) R B) f t ∧
      t.length ≤ 2 * leaves (tree f s) + 1 := by
  have a : ¬ repaired R B (fun _ => False) := by simp [repaired,hit]
  have b : ¬ printed (fun p => p.world) R B (fun _ => False) := by simp [printed,hit]
  have x := translate _ _ a (gateSpec _ a) f
  have y := translate _ _ b (gateSpec _ b) f
  obtain ⟨u,h,⟨j,k⟩,z⟩ := compress (fun p => p.world) R B (tree f s)
    ⟨(x s).mp yes,fun t => no ((y s).mpr t)⟩
  obtain ⟨sub,eq,len⟩ := recover f s u h
  exact ⟨flatten u,sub,(x _).mpr (by rw [eq]; exact j),
    fun t => k (eq ▸ (y _).mp t),len.symm ▸ z⟩
end
end Elliott2023.Reach.Compile
