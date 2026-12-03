import Mathlib

/-!
Abstract cores of Theorems 1 and 2 of the note "Two remarks on truthful cake sharing
without blocking".
The set-theoretic lemmas are taken as hypotheses on the utility functions; what is checked here
is the induction logic.
-/

namespace OMA.E373657c

/-- Core of Theorem 1: exact absorption for both agents plus a uniform lower bound on disjoint
profiles contradicts the budget. States are `(p, q, c)` = (private of 1, private of 2, common). -/
theorem thm1_core (Φ₁ Φ₂ : ℝ → ℝ → ℝ → ℝ) (α L θ : ℝ) (hθ : 0 < θ)
    (hroom : 2 * L + α = 1) (hα : 0 ≤ α)
    (habs1 : ∀ p q c h, L ≤ p → L ≤ q → 0 ≤ c → p + q + c ≤ 1 → 0 ≤ h → h ≤ q - L →
      h ≤ Φ₂ p q c - c → Φ₁ p (q - h) (c + h) = Φ₁ p q c + h)
    (habs2 : ∀ p q c h, L ≤ p → L ≤ q → 0 ≤ c → p + q + c ≤ 1 → 0 ≤ h → h ≤ p - L →
      h ≤ Φ₁ p q c - c → Φ₂ (p - h) q (c + h) = Φ₂ p q c + h)
    (hbase1 : ∀ p q, L ≤ p → L ≤ q → p + q ≤ 1 → θ ≤ Φ₁ p q 0)
    (hbase2 : ∀ p q, L ≤ p → L ≤ q → p + q ≤ 1 → θ ≤ Φ₂ p q 0)
    (hbudget : ∀ p q c, L ≤ p → L ≤ q → 0 ≤ c → p + q + c ≤ 1 → Φ₁ p q c ≤ α) : False := by
  have key : ∀ n : ℕ, ∀ p q c : ℝ, L ≤ p → L ≤ q → 0 ≤ c → c ≤ n * θ → p + q + c ≤ 1 →
      c + θ ≤ Φ₁ p q c ∧ c + θ ≤ Φ₂ p q c := by
    intro n
    induction n with
    | zero =>
      intro p q c hp hq hc hcn hsum
      have hc0 : c = 0 := by
        have : c ≤ 0 := by simpa using hcn
        linarith
      subst hc0
      refine ⟨?_, ?_⟩
      · have := hbase1 p q hp hq (by linarith); linarith
      · have := hbase2 p q hp hq (by linarith); linarith
    | succ n ih =>
      intro p q c hp hq hc hcn hsum
      have hcn' : c ≤ (n : ℝ) * θ + θ := by
        have : ((n + 1 : ℕ) : ℝ) * θ = (n : ℝ) * θ + θ := by push_cast; ring
        linarith
      set h := min c θ with hh
      have hh0 : 0 ≤ h := le_min hc hθ.le
      have hhc : h ≤ c := min_le_left _ _
      have hhθ : h ≤ θ := min_le_right _ _
      have hrem : c - h ≤ (n : ℝ) * θ := by
        rcases le_total c θ with hle | hle
        · have : h = c := min_eq_left hle
          have hn : 0 ≤ (n : ℝ) * θ := mul_nonneg (Nat.cast_nonneg n) hθ.le
          linarith
        · have : h = θ := min_eq_right hle
          linarith
      constructor
      · -- agent 1 absorbs h from z = (p, q + h, c - h)
        have hz := ih p (q + h) (c - h) hp (by linarith) (by linarith) hrem (by linarith)
        have h2 : h ≤ Φ₂ p (q + h) (c - h) - (c - h) := by linarith [hz.2]
        have := habs1 p (q + h) (c - h) h hp (by linarith) (by linarith) (by linarith) hh0
          (by linarith) h2
        have e1 : q + h - h = q := by ring
        have e2 : c - h + h = c := by ring
        rw [e1, e2] at this
        linarith [hz.1]
      · have hz := ih (p + h) q (c - h) (by linarith) hq (by linarith) hrem (by linarith)
        have h1 : h ≤ Φ₁ (p + h) q (c - h) - (c - h) := by linarith [hz.1]
        have := habs2 (p + h) q (c - h) h (by linarith) hq (by linarith) (by linarith) hh0
          (by linarith) h1
        have e1 : p + h - h = p := by ring
        have e2 : c - h + h = c := by ring
        rw [e1, e2] at this
        linarith [hz.2]
  -- the state (L, L, α)
  obtain ⟨n, hn⟩ := exists_nat_ge (α / θ)
  have hαn : α ≤ n * θ := by
    have := (div_le_iff₀ hθ).mp hn
    linarith
  have h1 := (key n L L α le_rfl le_rfl hα hαn (by linarith)).1
  have h2 := hbudget L L α le_rfl le_rfl hα (by linarith)
  linarith

/-- Core of Theorem 2, Steps 4–5: an allowance function that is constant on `[c, c + e c]`
and starts positive stays equal to its initial value up to `m`. -/
theorem thm2_core (e : ℝ → ℝ) (m θ : ℝ) (hθ : 0 < θ) (hm : 0 ≤ m) (h0 : e 0 = θ)
    (hstep : ∀ c h, 0 ≤ c → c < m → 0 ≤ h → h ≤ e c → c + h ≤ m → e (c + h) = e c) :
    e m = θ := by
  have key : ∀ n : ℕ, ∀ c : ℝ, 0 ≤ c → c ≤ n * θ → c ≤ m → e c = θ := by
    intro n
    induction n with
    | zero =>
      intro c hc hcn _
      have : c = 0 := by
        have : c ≤ 0 := by simpa using hcn
        linarith
      rw [this, h0]
    | succ n ih =>
      intro c hc hcn hcm
      have hcn' : c ≤ (n : ℝ) * θ + θ := by
        have : ((n + 1 : ℕ) : ℝ) * θ = (n : ℝ) * θ + θ := by push_cast; ring
        linarith
      set h := min c θ with hh
      have hh0 : 0 ≤ h := le_min hc hθ.le
      have hhc : h ≤ c := min_le_left _ _
      have hhθ : h ≤ θ := min_le_right _ _
      have hrem : c - h ≤ (n : ℝ) * θ := by
        rcases le_total c θ with hle | hle
        · have : h = c := min_eq_left hle
          have hn : 0 ≤ (n : ℝ) * θ := mul_nonneg (Nat.cast_nonneg n) hθ.le
          linarith
        · have : h = θ := min_eq_right hle
          linarith
      have hprev := ih (c - h) (by linarith) hrem (by linarith)
      rcases eq_or_lt_of_le hh0 with hz | hpos
      · -- h = 0 means c = 0
        have hc0 : c = 0 := by
          rcases le_total c θ with hle | hle
          · have : h = c := min_eq_left hle
            linarith
          · have : h = θ := min_eq_right hle
            linarith
        rw [hc0, h0]
      · have hlt : c - h < m := by linarith
        have := hstep (c - h) h (by linarith) hlt hh0 (by rw [hprev]; exact hhθ) (by linarith)
        have e2 : c - h + h = c := by ring
        rw [e2] at this
        rw [this, hprev]
  obtain ⟨n, hn⟩ := exists_nat_ge (m / θ)
  have hmn : m ≤ n * θ := by
    have := (div_le_iff₀ hθ).mp hn
    linarith
  exact key n m hm hmn le_rfl

end OMA.E373657c
