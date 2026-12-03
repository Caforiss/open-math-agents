import Mathlib

/-!
Lemma 3 of the note: absorption with an almost-disjoint piece (the piece may touch `A` on a null set, as
happens with closed intervals), and the lemmas restricted to a class `U` of admissible sets.
-/

open MeasureTheory

namespace OMA.E373657d

/-- Exact absorption when `D` meets `A` only in a null set. All uses of truthfulness are at
admissible sets (`A`, `A ∪ D`, `B` in `U`). -/
theorem absorption_eq_ae {U : Set (Set ℝ)} {f : Set ℝ → Set ℝ → Set ℝ}
    (hd : ∀ A B X, A ∈ U → B ∈ U → X ∈ U → volume (f X B ∩ A) ≤ volume (f A B ∩ A))
    {A B D : Set ℝ} (hA : A ∈ U) (hB : B ∈ U) (hAD : A ∪ D ∈ U)
    (hmD : MeasurableSet D) (hnull : volume (A ∩ D) = 0) (hsub : D ⊆ f A B) :
    volume (f (A ∪ D) B ∩ (A ∪ D)) = volume (f A B ∩ A) + volume D := by
  apply le_antisymm
  · calc volume (f (A ∪ D) B ∩ (A ∪ D))
        = volume ((f (A ∪ D) B ∩ A) ∪ (f (A ∪ D) B ∩ D)) := by
          rw [Set.inter_union_distrib_left]
      _ ≤ volume (f (A ∪ D) B ∩ A) + volume (f (A ∪ D) B ∩ D) := measure_union_le _ _
      _ ≤ volume (f A B ∩ A) + volume D :=
          add_le_add (hd A B (A ∪ D) hA hB hAD) (measure_mono Set.inter_subset_right)
  · have h1 : f A B ∩ (A ∪ D) = (f A B ∩ A) ∪ D := by
      rw [Set.inter_union_distrib_left, Set.inter_eq_right.mpr hsub]
    have h2 : AEDisjoint volume (f A B ∩ A) D := by
      refine measure_mono_null ?_ hnull
      intro x hx
      exact ⟨hx.1.2, hx.2⟩
    have h3 := hd (A ∪ D) B A hAD hB hA
    rw [h1, measure_union₀ hmD.nullMeasurableSet h2] at h3
    exact h3

/-- Universal capacity, with truthfulness and symmetry only assumed on admissible sets. -/
theorem universal_capacity_on {U : Set (Set ℝ)} {f : Set ℝ → Set ℝ → Set ℝ}
    (hsymm : ∀ A B, A ∈ U → B ∈ U → f A B = f B A)
    (hd : ∀ A B X, A ∈ U → B ∈ U → X ∈ U → volume (f X B ∩ A) ≤ volume (f A B ∩ A))
    {A B X : Set ℝ} (hA : A ∈ U) (hB : B ∈ U) (hX : X ∈ U) :
    volume (f A B ∩ X) ≤ volume (f X X ∩ X) := by
  calc volume (f A B ∩ X) ≤ volume (f X B ∩ X) := hd X B A hX hB hA
    _ = volume (f B X ∩ X) := by rw [hsymm X B hX hB]
    _ ≤ volume (f X X ∩ X) := hd X X B hX hX hB

end OMA.E373657d
