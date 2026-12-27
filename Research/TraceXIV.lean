import Research.Compress

namespace Elliott2023.Reach.TraceXIV
open Compress

variable {I O T B : Type} [PartialOrder O]

/-- At most two distinct pre-reset tuples map to a common retained code. -/
def binaryFibres (f : T → B) :=
  ∀ a b c, f a = f c → f b = f c → a = b ∨ a = c ∨ b = c

theorem threshold (out : I → O) (old : I → T) (keep : T → B)
    (small : binaryFibres keep)
    (pres : ∀ i j, out i ≤ out j → keep (old i) = keep (old j))
    (restore : ∀ i j k, out i ≤ out k → out j ≤ out k → old i = old j → i = j) :
    star ↥(Set.range out) := by
  rintro ⟨_,i,rfl⟩ ⟨_,j,rfl⟩ ⟨_,k,rfl⟩ a b
  change out i < out k at a
  change out j < out k at b
  rcases small _ _ _ (pres i k a.le) (pres j k b.le) with e|e|e
  · exact Subtype.ext (congrArg out (restore i j k a.le b.le e))
  · exact (a.ne (congrArg out (restore i k k a.le le_rfl e))).elim
  · exact (b.ne (congrArg out (restore j k k b.le le_rfl e))).elim

open DynamicSemantics Joint

variable {W V E : Type}

/-- Retaining an arbitrary fixed subset of registers and replacing
the rest with fixed partial values. -/
def overwrite (lost : V → Prop) [DecidablePred lost] (c : V → Part E)
    (p : Pt W V E) : Pt W V E :=
  ⟨p.world,fun x => if lost x then c x else p.assignment x⟩

theorem tuple (lost : V → Prop) [DecidablePred lost] (c : V → Part E)
    (s : Set (Pt W V E)) (sep : Stars.separated s)
    (old : ↥s → T) (keep : T → B)
    (small : binaryFibres keep)
    (names : ∀ p q : ↥s, old p = old q →
      ∀ x, lost x → p.val.assignment x = q.val.assignment x)
    (pres : ∀ p q : ↥s, overwrite lost c p.val ≤ overwrite lost c q.val →
      keep (old p) = keep (old q)) :
    star ↥(Set.range (fun p : ↥s => overwrite lost c p.val)) := by
  refine threshold _ old keep small pres ?_
  intro i j k a b e
  let r : Pt W V E := ⟨k.val.world,fun x =>
    if lost x then i.val.assignment x else k.val.assignment x⟩
  apply Subtype.ext
  apply sep _ i.property _ j.property r
  · refine Possibility.le_def.mpr ⟨a.1,?_⟩
    intro x
    by_cases h : lost x
    · simp [r,h]
    · simpa [overwrite,r,h] using a.2 x
  · refine Possibility.le_def.mpr ⟨b.1,?_⟩
    intro x
    by_cases h : lost x
    · simp [r,h,names i j e x h]
    · simpa [overwrite,r,h] using b.2 x

end Elliott2023.Reach.TraceXIV
