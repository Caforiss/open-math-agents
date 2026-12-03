import Mathlib

/-!
General lemmas of the note "Two remarks on truthful cake sharing without blocking"
(Lemma 3, exact absorption, and Lemma 4, universal capacity). Notation:
(a) `f A B = f B A`; (d) `volume (f X B ∩ A) ≤ volume (f A B ∩ A)`.
-/

open MeasureTheory

namespace OMA.E373657b

/-- Universal capacity. Under (a) and (d), the part of ANY outcome `f A B` lying in `X` is at most
what `X` obtains against itself. Hence `s X := volume (f X X ∩ X)` bounds every outcome on `X`. -/
theorem universal_capacity {f : Set ℝ → Set ℝ → Set ℝ}
    (hsymm : ∀ A B, f A B = f B A)
    (hd : ∀ A B X, volume (f X B ∩ A) ≤ volume (f A B ∩ A)) (A B X : Set ℝ) :
    volume (f A B ∩ X) ≤ volume (f X X ∩ X) := by
  calc volume (f A B ∩ X) ≤ volume (f X B ∩ X) := hd X B A
    _ = volume (f B X ∩ X) := by rw [hsymm X B]
    _ ≤ volume (f X X ∩ X) := hd X X B

/-- Facing oneself is best: `X`'s utility against any `B` is at most its utility against `X`. -/
theorem self_is_best {f : Set ℝ → Set ℝ → Set ℝ}
    (hsymm : ∀ A B, f A B = f B A)
    (hd : ∀ A B X, volume (f X B ∩ A) ≤ volume (f A B ∩ A)) (B X : Set ℝ) :
    volume (f X B ∩ X) ≤ volume (f X X ∩ X) :=
  universal_capacity hsymm hd X B X

/-- Absorption is exact. If `D` is disjoint from `A` and lies inside the outcome `f A B`, then the
agent with true set `A ∪ D` obtains exactly what `A` obtains, plus all of `D`. -/
theorem absorption_eq {f : Set ℝ → Set ℝ → Set ℝ}
    (hd : ∀ A B X, volume (f X B ∩ A) ≤ volume (f A B ∩ A))
    {A B D : Set ℝ} (hmD : MeasurableSet D) (hdisj : Disjoint A D) (hsub : D ⊆ f A B) :
    volume (f (A ∪ D) B ∩ (A ∪ D)) = volume (f A B ∩ A) + volume D := by
  apply le_antisymm
  · calc volume (f (A ∪ D) B ∩ (A ∪ D))
        = volume ((f (A ∪ D) B ∩ A) ∪ (f (A ∪ D) B ∩ D)) := by
          rw [Set.inter_union_distrib_left]
      _ ≤ volume (f (A ∪ D) B ∩ A) + volume (f (A ∪ D) B ∩ D) := measure_union_le _ _
      _ ≤ volume (f A B ∩ A) + volume D :=
          add_le_add (hd A B (A ∪ D)) (measure_mono Set.inter_subset_right)
  · have h1 : f A B ∩ (A ∪ D) = (f A B ∩ A) ∪ D := by
      rw [Set.inter_union_distrib_left, Set.inter_eq_right.mpr hsub]
    have h2 : Disjoint (f A B ∩ A) D := hdisj.mono_left Set.inter_subset_right
    have h3 := hd (A ∪ D) B A
    rw [h1, measure_union h2 hmD] at h3
    exact h3

/-- After absorbing `D`, the new outcome still gives the old set `A` exactly its old utility and
contains `D` up to a null set (stated as: `D` minus the new outcome is null), provided the old
utility is finite. -/
theorem absorption_keeps {f : Set ℝ → Set ℝ → Set ℝ}
    (hd : ∀ A B X, volume (f X B ∩ A) ≤ volume (f A B ∩ A))
    {A B D : Set ℝ} (hmD : MeasurableSet D) (hmf : MeasurableSet (f (A ∪ D) B))
    (hdisj : Disjoint A D) (hsub : D ⊆ f A B)
    (hfin : volume (f A B ∩ A) ≠ ⊤) (hDfin : volume D ≠ ⊤) :
    volume (D \ f (A ∪ D) B) = 0 := by
  have heq := absorption_eq hd hmD hdisj hsub
  have hsplit : volume (f (A ∪ D) B ∩ (A ∪ D)) ≤
      volume (f (A ∪ D) B ∩ A) + volume (f (A ∪ D) B ∩ D) := by
    rw [Set.inter_union_distrib_left]; exact measure_union_le _ _
  have hA : volume (f (A ∪ D) B ∩ A) ≤ volume (f A B ∩ A) := hd A B (A ∪ D)
  -- so volume (f (A ∪ D) B ∩ D) ≥ volume D
  have hDge : volume D ≤ volume (f (A ∪ D) B ∩ D) := by
    have : volume (f A B ∩ A) + volume D ≤ volume (f A B ∩ A) + volume (f (A ∪ D) B ∩ D) := by
      calc volume (f A B ∩ A) + volume D = volume (f (A ∪ D) B ∩ (A ∪ D)) := heq.symm
        _ ≤ volume (f (A ∪ D) B ∩ A) + volume (f (A ∪ D) B ∩ D) := hsplit
        _ ≤ volume (f A B ∩ A) + volume (f (A ∪ D) B ∩ D) := add_le_add hA le_rfl
    exact (ENNReal.add_le_add_iff_left hfin).mp this
  have h3 : volume (D ∩ f (A ∪ D) B) + volume (D \ f (A ∪ D) B) = volume D :=
    measure_inter_add_sdiff D hmf
  have h4 : volume (D ∩ f (A ∪ D) B) ≠ ⊤ :=
    ne_top_of_le_ne_top hDfin (measure_mono Set.inter_subset_left)
  by_contra hne
  have : volume (D ∩ f (A ∪ D) B) < volume (D ∩ f (A ∪ D) B) + volume (D \ f (A ∪ D) B) :=
    ENNReal.lt_add_right h4 hne
  rw [h3, Set.inter_comm] at this
  exact absurd hDge (not_le.mpr this)

end OMA.E373657b
