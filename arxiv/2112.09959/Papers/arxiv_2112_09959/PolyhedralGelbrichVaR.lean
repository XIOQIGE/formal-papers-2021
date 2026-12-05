module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viet Anh Nguyen, Soroosh Shafiee, Damir
   Filipović, Daniel Kuhn, "Mean-Covariance Robust Risk Measurement", arXiv:2112.09959 (v1),
   https://arxiv.org/abs/2112.09959. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_09959.WorstCaseProbability

import PaperLib.Optimization.Conic.SymmFrobenius
import PaperLib.Optimization.IntegerProgramming.Basic

/-!
# Polyhedral Gelbrich VaR and CVaR (Theorems 7 and 8)

Formalization of Section 5.1 (`sect:polyhedralVaR`, Theorems 7 and 8, `arxiv.tex:773–810,
1779–1843`) of Nguyen, Shafiee, Filipović, and Kuhn, *"Mean-Covariance Robust Risk Measurement"*
(`arXiv:2112.09959v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `polyhedralLoss`: piecewise linear concave loss `ℓ(ξ) = -wᵀ max(A ξ + a, B ξ + b)`.
- `polyhedralGelbrichVaR_eq_sInf_sdp`: **Theorem 7 (`theorem:poly-var`, repaired with
  `∀ j, 0 ≤ w j` and `0 < ρ`)**.
- `polyhedralGelbrichCVaR_eq_gelbrichVaR`: **Theorem 8 (`theorem:poly-cvar`, repaired)**.

## Source correspondence

- `sect:polyhedralVaR` (`arxiv.tex:778`): `polyhedralLoss`.
- `theorem:poly-var` (`arxiv.tex:784–800, 1779–1831`): `polyhedralGelbrichVaR_eq_sInf_sdp`.
- `theorem:poly-cvar` (`arxiv.tex:805–810, 1834–1843`): `polyhedralGelbrichCVaR_eq_gelbrichVaR`.

## Formalization Notes

- **Theorems 7 and 8 (`theorem:poly-var`, `theorem:poly-cvar`, `arxiv.tex:784–810`)**: the paper
  states `w ∈ ℝ^k` without `w ≥ 0` (`∀ j, 0 ≤ w j`, required for feasibility of `0 ≤ ζ ≤ w` in
  Theorem 7 and for `sup CVaR = sup VaR` in Theorem 8) and omits `0 < ρ`. Moreover, the proof
  (`arxiv.tex:1805, 1810, 1819`) prints a stray `+ w` in `v` whereas the theorem statement
  (`arxiv.tex:794`) gives the correct expression without `+ w`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Set Filter
open scoped BigOperators ENNReal InnerProductSpace MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2112_09959

section PolyhedralVaRAndCVaR

/-- Polyhedral portfolio loss function `ℓ(ξ) = -wᵀ max(A ξ + a, B ξ + b)`
(`sect:polyhedralVaR`, `arxiv.tex:778`). -/
@[expose] def polyhedralLoss {k n : ℕ} (A B : Matrix (Fin k) (Fin n) ℝ)
    (a b w : Fin k → ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -∑ j : Fin k, w j * max ((A *ᵥ ξ.ofLp) j + a j) ((B *ᵥ ξ.ofLp) j + b j)

/-- Definitional expansion of `polyhedralLoss`. -/
lemma polyhedralLoss_def {k n : ℕ} (A B : Matrix (Fin k) (Fin n) ℝ) (a b w : Fin k → ℝ) :
    polyhedralLoss A B a b w =
      fun ξ ↦ -∑ j : Fin k, w j * max ((A *ᵥ ξ.ofLp) j + a j) ((B *ᵥ ξ.ofLp) j + b j) :=
  rfl

/-- Pointwise evaluation of `polyhedralLoss`. -/
@[simp, grind =]
lemma polyhedralLoss_apply {k n : ℕ} (A B : Matrix (Fin k) (Fin n) ℝ)
    (a b w : Fin k → ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    polyhedralLoss A B a b w ξ =
      -∑ j : Fin k, w j * max ((A *ᵥ ξ.ofLp) j + a j) ((B *ᵥ ξ.ofLp) j + b j) :=
  rfl

private def polyVaRSDP {k n : ℕ} (ρ β : ℝ) (μHat : EuclideanSpace ℝ (Fin n))
    (SHat : Matrix (Fin n) (Fin n) ℝ) (A B : Matrix (Fin k) (Fin n) ℝ)
    (a b w : Fin k → ℝ) : Set ℝ :=
  {τ : ℝ | ∃ (v₀ y₀ γ η z : ℝ) (v y : EuclideanSpace ℝ (Fin n))
    (Y Z : Matrix (Fin n) (Fin n) ℝ) (ζ : Fin k → ℝ),
    0 ≤ γ ∧ 0 ≤ η ∧ 0 ≤ z ∧ (∀ j, 0 ≤ ζ j ∧ ζ j ≤ w j) ∧
      Y.PosSemidef ∧ Z.PosSemidef ∧
      y₀ + γ * (ρ ^ 2 - ‖μHat‖ ^ 2 - SHat.trace) + z + Z.trace ≤ η * β ∧
      v.ofLp = (1 / 2 : ℝ) • ((A - B)ᵀ *ᵥ ζ + Bᵀ *ᵥ w) ∧
      v₀ = τ + dotProduct (a - b) ζ + dotProduct b w ∧
      (Matrix.fromBlocks (γ • 1 - Y) (γ • CFC.sqrt SHat) (γ • CFC.sqrt SHat) Z).PosSemidef ∧
      (Matrix.homogQuadMatrix (γ • 1 - Y) (fun i ↦ (γ • μHat + y) i) z).PosSemidef ∧
      (Matrix.homogQuadMatrix Y y.ofLp y₀).PosSemidef ∧
      (Matrix.homogQuadMatrix Y (y + v).ofLp (y₀ + v₀ - η)).PosSemidef}

private lemma continuous_polyhedralLoss {k n : ℕ} (A B : Matrix (Fin k) (Fin n) ℝ)
    (a b w : Fin k → ℝ) : Continuous (polyhedralLoss A B a b w) := by
  simp only [polyhedralLoss_def, Matrix.mulVec, dotProduct]; fun_prop

private lemma exists_abs_polyhedralLoss_le {k n : ℕ} (A B : Matrix (Fin k) (Fin n) ℝ)
    (a b w : Fin k → ℝ) :
    ∃ C₁ C₂ : ℝ, ∀ ξ, |polyhedralLoss A B a b w ξ| ≤ C₁ + C₂ * ‖ξ‖ ^ 2 := by
  let L : Fin k → ℝ := fun j ↦ (∑ i : Fin n, |A j i|) + ∑ i : Fin n, |B j i|
  let c : Fin k → ℝ := fun j ↦ |a j| + |b j|
  refine ⟨∑ j, |w j| * (L j + c j), ∑ j, |w j| * L j, fun ξ ↦ ?_⟩
  have hnorm : ‖ξ‖ ≤ 1 + ‖ξ‖ ^ 2 := by nlinarith [sq_nonneg (‖ξ‖ - 1)]
  have hmv (M : Matrix (Fin k) (Fin n) ℝ) (j : Fin k) :
      |(M *ᵥ ξ.ofLp) j| ≤ (∑ i, |M j i|) * ‖ξ‖ := by
    rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun i _ ↦ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le ξ i) (abs_nonneg _)
  rw [polyhedralLoss_apply, abs_neg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j, |w j * max ((A *ᵥ ξ.ofLp) j + a j) ((B *ᵥ ξ.ofLp) j + b j)|
      ≤ ∑ j, |w j| * (L j * (1 + ‖ξ‖ ^ 2) + c j) := Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have hA := (abs_add_le ((A *ᵥ ξ.ofLp) j) (a j)).trans (add_le_add_left (hmv A j) _)
        have hB := (abs_add_le ((B *ᵥ ξ.ofLp) j) (b j)).trans (add_le_add_left (hmv B j) _)
        have hmax : |max ((A *ᵥ ξ.ofLp) j + a j) ((B *ᵥ ξ.ofLp) j + b j)| ≤
            |(A *ᵥ ξ.ofLp) j + a j| + |(B *ᵥ ξ.ofLp) j + b j| := by
          rcases le_total ((A *ᵥ ξ.ofLp) j + a j) ((B *ᵥ ξ.ofLp) j + b j) with h | h
          · rw [max_eq_right h]; linarith [abs_nonneg ((A *ᵥ ξ.ofLp) j + a j)]
          · rw [max_eq_left h]; linarith [abs_nonneg ((B *ᵥ ξ.ofLp) j + b j)]
        have hL : 0 ≤ L j := by positivity
        nlinarith [hmax.trans (add_le_add hA hB), mul_le_mul_of_nonneg_left hnorm hL]
    _ = (∑ j, |w j| * (L j + c j)) + (∑ j, |w j| * L j) * ‖ξ‖ ^ 2 := by
        simp only [← Finset.sum_add_distrib, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma polyhedral_cvar_uniform_upper {k n : ℕ} {ρ β : ℝ} (hρ : 0 < ρ)
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (μHat : EuclideanSpace ℝ (Fin n))
    {SHat : Matrix (Fin n) (Fin n) ℝ} (hSHat : SHat.PosSemidef)
    (A B : Matrix (Fin k) (Fin n) ℝ) (a b w : Fin k → ℝ) :
    (∀ Q ∈ M2 n, Integrable (polyhedralLoss A B a b w) Q) ∧
      ∃ M₀ : ℝ, ∀ Q ∈ gelbrichAmbiguitySet (M2 n) ρ μHat SHat,
        rvValueAtRisk Q (1 - β) (polyhedralLoss A B a b w) ≤
          rvExpectedShortfall Q (1 - β) (polyhedralLoss A B a b w) ∧
        rvExpectedShortfall Q (1 - β) (polyhedralLoss A B a b w) ≤ M₀ := by
  let ℓ := polyhedralLoss A B a b w
  have hℓ_meas : Measurable ℓ := (continuous_polyhedralLoss A B a b w).measurable
  obtain ⟨C₁, C₂, hbd⟩ := exists_abs_polyhedralLoss_le A B a b w
  have hInt : ∀ Q ∈ M2 n, Integrable ℓ Q := fun Q hQ ↦ integrable_of_abs_le_quad hQ hℓ_meas hbd
  have hmax_bd : ∀ ξ, |max (ℓ ξ) 0| ≤ C₁ + C₂ * ‖ξ‖ ^ 2 := fun ξ ↦
    (abs_le.mpr ⟨by linarith [abs_nonneg (ℓ ξ), le_max_right (ℓ ξ) 0],
      max_le (le_abs_self (ℓ ξ)) (abs_nonneg (ℓ ξ))⟩).trans (hbd ξ)
  have hy_mem : (C₁, (0 : EuclideanSpace ℝ (Fin n)), C₂ • (1 : Matrix (Fin n) (Fin n) ℝ)) ∈
      ellUpperDualSet (fun ξ ↦ max (ℓ ξ) 0) := by
    refine ⟨Matrix.isSymm_one.smul C₂, fun ξ ↦ ?_⟩
    have hsmul : (C₂ • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin ξ = C₂ • ξ := by ext i; simp
    rw [hsmul, inner_zero_left, inner_smul_right, real_inner_self_eq_norm_sq, mul_zero, add_zero]
    exact (le_abs_self _).trans (hmax_bd ξ)
  obtain ⟨val, hval_mem, _⟩ :=
    dual_from_supportFunV hρ μHat hSHat C₁ 0 (C₂ • (1 : Matrix (Fin n) (Fin n) ℝ)) hy_mem
      (C₁ + supportFunV ρ μHat SHat 0 (C₂ • (1 : Matrix (Fin n) (Fin n) ℝ)) + 1)
      (by simp only [smul_zero]; linarith)
  obtain ⟨γ, z, y₀, y, Y, Z, hγ, _, _, hy_m, hblkZ, hblkz, rfl⟩ := mem_expDualSet_iff.mp hval_mem
  refine ⟨hInt, β⁻¹ * (y₀ + γ * (ρ ^ 2 - ‖μHat‖ ^ 2 - SHat.trace) + z + Z.trace), fun Q hQ ↦ ?_⟩
  have _ := hQ.1.1
  have : IsProbabilityMeasure (Q.map ℓ) :=
    (Measure.isProbabilityMeasure_map_iff hℓ_meas.aemeasurable).mpr inferInstance
  have hint_id : Integrable id (Q.map ℓ) :=
    (integrable_map_measure aestronglyMeasurable_id hℓ_meas.aemeasurable).mpr (hInt Q hQ.1)
  have h1β : (1 - β) ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hβ.2, sub_lt_self 1 hβ.1⟩
  rw [rvValueAtRisk_apply, rvExpectedShortfall_apply]
  refine ⟨valueAtRisk_le_expectedShortfall hint_id h1β, ?_⟩
  have hru := expectedShortfall_le_rockafellarUryasevObj hint_id h1β 0
  rw [rockafellarUryasevObj_apply, sub_sub_cancel, zero_add,
    integral_map hℓ_meas.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))] at hru
  simp_rw [sub_zero] at hru
  have hint_max : Integrable (fun ξ ↦ max (ℓ ξ) 0) Q :=
    integrable_of_abs_le_quad hQ.1 (hℓ_meas.max measurable_const) hmax_bd
  have hmax_le := weak_duality_expectation hρ.le μHat hSHat hQ hint_max hγ hy_m hblkZ hblkz
  exact hru.trans (mul_le_mul_of_nonneg_left hmax_le (inv_nonneg.mpr hβ.1.le))

private lemma poly_scale_zero {k : ℕ} {w α βv : Fin k → ℝ} {σ : ℝ}
    (hα : ∀ j, 0 ≤ α j) (hβ : ∀ j, 0 ≤ βv j) (hσw : ∀ j, α j + βv j = σ * w j) (hσ : σ = 0) :
    α = 0 ∧ βv = 0 :=
  ⟨funext fun j ↦ by
    have h := hσw j; rw [hσ, zero_mul] at h; change α j = 0; linarith [hα j, hβ j],
   funext fun j ↦ by
    have h := hσw j; rw [hσ, zero_mul] at h; change βv j = 0; linarith [hα j, hβ j]⟩

private lemma poly_farkas_scale {k n : ℕ} (A B : Matrix (Fin k) (Fin n) ℝ)
    (a b w : Fin k → ℝ) (τ σ : ℝ) (hσ : 0 < σ) (α βv : Fin k → ℝ)
    (hα : ∀ j, 0 ≤ α j) (hβ : ∀ j, 0 ≤ βv j) (hσw : ∀ j, α j + βv j = σ * w j) :
    let ζ := σ⁻¹ • α
    (∀ j, 0 ≤ ζ j ∧ ζ j ≤ w j) ∧
      σ • ((A - B)ᵀ *ᵥ ζ + Bᵀ *ᵥ w) = Aᵀ *ᵥ α + Bᵀ *ᵥ βv ∧
      σ * (τ + (a - b) ⬝ᵥ ζ + b ⬝ᵥ w) = α ⬝ᵥ a + βv ⬝ᵥ b + σ * τ := by
  intro ζ
  refine ⟨fun j ↦ ⟨mul_nonneg (inv_nonneg.mpr hσ.le) (hα j), ?_⟩, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left (show α j ≤ σ * w j by linarith [hβ j, hσw j])
      (inv_nonneg.mpr hσ.le)
    simpa [ζ, smul_eq_mul, inv_mul_cancel_left₀ hσ.ne'] using this
  · ext i
    simp only [ζ, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Matrix.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 := hσw j; have hne := hσ.ne'
    calc σ * ((A j i - B j i) * (σ⁻¹ * α j) + B j i * w j)
        = (A j i - B j i) * ((σ * σ⁻¹) * α j) + B j i * (σ * w j) := by ring
      _ = (A j i - B j i) * α j + B j i * (α j + βv j) := by rw [mul_inv_cancel₀ hne, one_mul, h1]
      _ = A j i * α j + B j i * βv j := by ring
  · simp only [ζ, dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]
    rw [add_assoc, ← Finset.sum_add_distrib]
    have hsum : ∑ j : Fin k, (σ * ((a j - b j) * (σ⁻¹ * α j)) + σ * (b j * w j)) =
        ∑ j : Fin k, (α j * a j + βv j * b j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h1 := hσw j; have hne := hσ.ne'
      calc σ * ((a j - b j) * (σ⁻¹ * α j)) + σ * (b j * w j)
          = (a j - b j) * ((σ * σ⁻¹) * α j) + b j * (σ * w j) := by ring
        _ = (a j - b j) * α j + b j * (α j + βv j) := by rw [mul_inv_cancel₀ hne, one_mul, h1]
        _ = α j * a j + βv j * b j := by ring
    have hsum' : ∑ j : Fin k, (σ * ((a j - b j) * (σ⁻¹ * α j)) + σ * (b j * w j)) =
        ∑ j : Fin k, α j * a j + ∑ j : Fin k, βv j * b j := by
      rw [hsum, Finset.sum_add_distrib]
    linarith

private lemma polyhedral_quad_duality {k n : ℕ} (A B : Matrix (Fin k) (Fin n) ℝ)
    (a b w : Fin k → ℝ) (hw : ∀ j, 0 ≤ w j)
    {τ y₀ : ℝ} {y : EuclideanSpace ℝ (Fin n)} {Y : Matrix (Fin n) (Fin n) ℝ}
    (hquad_psd : (Matrix.homogQuadMatrix Y y.ofLp y₀).PosSemidef)
    (hXi : ∀ ξ : EuclideanSpace ℝ (Fin n),
      τ ≤ polyhedralLoss A B a b w ξ → 1 ≤ y₀ + 2 * ⟪y, ξ⟫ + ⟪ξ, Y.toEuclideanLin ξ⟫) :
    ∃ (η : ℝ) (ζ : Fin k → ℝ), 0 ≤ η ∧ (∀ j, 0 ≤ ζ j ∧ ζ j ≤ w j) ∧
      let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 ((1 / 2 : ℝ) • ((A - B)ᵀ *ᵥ ζ + Bᵀ *ᵥ w))
      let v₀ : ℝ := τ + dotProduct (a - b) ζ + dotProduct b w
      (Matrix.homogQuadMatrix Y (y + η • v).ofLp (y₀ + η * v₀ - 1)).PosSemidef := by
  let C : Matrix (Fin k ⊕ Fin k ⊕ Unit) (Fin n ⊕ Fin k) ℝ := Matrix.of fun r c ↦ match r, c with
    | Sum.inl j, Sum.inl i => A j i
    | Sum.inl j, Sum.inr j' => if j' = j then -1 else 0
    | Sum.inr (Sum.inl j), Sum.inl i => B j i
    | Sum.inr (Sum.inl j), Sum.inr j' => if j' = j then -1 else 0
    | Sum.inr (Sum.inr ()), Sum.inl _ => 0
    | Sum.inr (Sum.inr ()), Sum.inr j' => w j'
  let d : Fin k ⊕ Fin k ⊕ Unit → ℝ := Sum.elim (-a) (Sum.elim (-b) (fun _ ↦ -τ))
  have hCx (ξ : Fin n → ℝ) (θ : Fin k → ℝ) :
      (∀ j, (C *ᵥ (ξ ⊕ᵥ θ)) (Sum.inl j) = (A *ᵥ ξ) j - θ j) ∧
      (∀ j, (C *ᵥ (ξ ⊕ᵥ θ)) (Sum.inr (Sum.inl j)) = (B *ᵥ ξ) j - θ j) ∧
      (C *ᵥ (ξ ⊕ᵥ θ)) (Sum.inr (Sum.inr ())) = w ⬝ᵥ θ := ⟨
    fun j ↦ by simp [C, Matrix.mulVec, dotProduct, ite_mul, Finset.sum_ite_eq', sub_eq_add_neg],
    fun j ↦ by simp [C, Matrix.mulVec, dotProduct, ite_mul, Finset.sum_ite_eq', sub_eq_add_neg],
    by simp [C, Matrix.mulVec, dotProduct]⟩
  have hCTu (u : Fin k ⊕ Fin k ⊕ Unit → ℝ) :
      (∀ i, (Cᵀ *ᵥ u) (Sum.inl i) =
        (Aᵀ *ᵥ (fun j ↦ u (Sum.inl j)) + Bᵀ *ᵥ (fun j ↦ u (Sum.inr (Sum.inl j)))) i) ∧
      (∀ j, (Cᵀ *ᵥ u) (Sum.inr j) =
        -(u (Sum.inl j)) - u (Sum.inr (Sum.inl j)) + u (Sum.inr (Sum.inr ())) * w j) ∧
      u ⬝ᵥ d = -((fun j ↦ u (Sum.inl j)) ⬝ᵥ a + (fun j ↦ u (Sum.inr (Sum.inl j))) ⬝ᵥ b +
        u (Sum.inr (Sum.inr ())) * τ) := by
    refine ⟨fun i ↦ ?_, fun j ↦ ?_, ?_⟩
    · simp only [C, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
        Matrix.of_apply, zero_mul, Finset.sum_const_zero, add_zero, Pi.add_apply]
    · simp only [C, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
        Fintype.sum_unique, Matrix.of_apply, ite_mul, neg_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; ring
    · simp only [d, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, Sum.elim_inl,
        Sum.elim_inr, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]; ring
  have hP_imp : ∀ x : Fin n ⊕ Fin k → ℝ,
      C *ᵥ x ≤ d → τ ≤ polyhedralLoss A B a b w (WithLp.toLp 2 (x ∘ Sum.inl)) := by
    intro x hx
    rw [show x = (x ∘ Sum.inl) ⊕ᵥ (x ∘ Sum.inr) from by ext (i | j) <;> rfl] at hx
    obtain ⟨hA_le, hB_le, hw_le⟩ := hCx (x ∘ Sum.inl) (x ∘ Sum.inr)
    have hsum : ∑ j : Fin k, w j * max ((A *ᵥ (x ∘ Sum.inl)) j + a j)
        ((B *ᵥ (x ∘ Sum.inl)) j + b j) ≤ -τ :=
      (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (max_le
        (by linarith [hx (Sum.inl j), hA_le j, show d (Sum.inl j) = -a j from rfl])
        (by linarith [hx (Sum.inr (Sum.inl j)), hB_le j,
          show d (Sum.inr (Sum.inl j)) = -b j from rfl])) (hw j)).trans
        (hw_le ▸ hx (Sum.inr (Sum.inr ())))
    rw [polyhedralLoss_apply]; linarith
  by_cases hP_ne : ∃ x : Fin n ⊕ Fin k → ℝ, C *ᵥ x ≤ d
  · have hY_psd : Y.PosSemidef := homogQuad_fst_posSemidef hquad_psd
    set L : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt Y
    have hL_t : Lᵀ = L := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Y)).isHermitian.eq
    have hLL : L * L = Y := CFC.sqrt_mul_sqrt_self Y hY_psd.nonneg
    let P : Set (Fin n ⊕ Fin k → ℝ) := {x | C *ᵥ x ≤ d}
    have hP_conv : Convex ℝ P := fun x₁ hx₁ x₂ hx₂ s t hs ht hst r ↦ by
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h1 := hx₁ r; have h2 := hx₂ r; rw [← one_mul (d r), ← hst]; nlinarith
    let φ : (Fin n ⊕ Fin k → ℝ) →ₗ[ℝ] (Fin n → ℝ) × ℝ :=
      { toFun := fun x ↦ (L *ᵥ (x ∘ Sum.inl), 2 * (y.ofLp ⬝ᵥ (x ∘ Sum.inl)))
        map_add' := fun x₁ x₂ ↦ Prod.ext (Matrix.mulVec_add L _ _) (by
          change 2 * (y.ofLp ⬝ᵥ (x₁ ∘ Sum.inl + x₂ ∘ Sum.inl)) = _
          rw [dotProduct_add, mul_add]; rfl)
        map_smul' := fun r x ↦ Prod.ext (Matrix.mulVec_smul L r _) (by
          change 2 * (y.ofLp ⬝ᵥ (r • (x ∘ Sum.inl))) = r * (2 * (y.ofLp ⬝ᵥ (x ∘ Sum.inl)))
          rw [dotProduct_smul, smul_eq_mul]; ring) }
    let U : Set ((Fin n → ℝ) × ℝ) := {q | q.1 ⬝ᵥ q.1 + q.2 + y₀ - 1 < 0}
    have hU_open : IsOpen U := isOpen_lt (by simp only [dotProduct]; fun_prop) continuous_const
    have hU_conv : Convex ℝ U := fun q₁ hq₁ q₂ hq₂ s t hs ht hst ↦ by
      change q₁.1 ⬝ᵥ q₁.1 + q₁.2 + y₀ - 1 < 0 at hq₁
      change q₂.1 ⬝ᵥ q₂.1 + q₂.2 + y₀ - 1 < 0 at hq₂
      obtain rfl : t = 1 - s := by linarith
      have hcomb : s * (q₁.1 ⬝ᵥ q₁.1 + q₁.2 + y₀ - 1) +
          (1 - s) * (q₂.1 ⬝ᵥ q₂.1 + q₂.2 + y₀ - 1) < 0 := by
        rcases hs.eq_or_lt with rfl | _
        · simpa using hq₂
        · nlinarith
      have hdiff : 0 ≤ (q₁.1 - q₂.1) ⬝ᵥ (q₁.1 - q₂.1) := by
        simpa only [star_trivial] using dotProduct_self_star_nonneg (q₁.1 - q₂.1)
      simp only [dotProduct_sub, sub_dotProduct, dotProduct_comm q₂.1 q₁.1] at hdiff
      change (s • q₁.1 + (1 - s) • q₂.1) ⬝ᵥ (s • q₁.1 + (1 - s) • q₂.1) +
        (s * q₁.2 + (1 - s) * q₂.2) + y₀ - 1 < 0
      simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
        dotProduct_comm q₂.1 q₁.1]
      nlinarith [mul_nonneg (mul_nonneg hs ht) hdiff]
    have hdisj : Disjoint U (φ '' P) := by
      rw [Set.disjoint_left]; rintro _ hqU ⟨x, hxP, rfl⟩
      let ξ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (x ∘ Sum.inl)
      have h1 := hXi ξ (hP_imp x hxP)
      have hYY : ⟪ξ, Y.toEuclideanLin ξ⟫ = (L *ᵥ ξ.ofLp) ⬝ᵥ (L *ᵥ ξ.ofLp) := by
        rw [show ⟪ξ, Y.toEuclideanLin ξ⟫ = ξ.ofLp ⬝ᵥ (Y *ᵥ ξ.ofLp) by
          simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
            dotProduct]
          exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]
        rw [← hLL, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          hL_t, dotProduct_comm]
      have h2y : 2 * ⟪y, ξ⟫ = 2 * (y.ofLp ⬝ᵥ (x ∘ Sum.inl)) := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
        exact congrArg (2 * ·) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
      change (L *ᵥ (x ∘ Sum.inl)) ⬝ᵥ (L *ᵥ (x ∘ Sum.inl)) +
        2 * (y.ofLp ⬝ᵥ (x ∘ Sum.inl)) + y₀ - 1 < 0 at hqU
      linarith
    obtain ⟨f, u, hfU, hfK⟩ := geometric_hahn_banach_open hU_conv hU_open (hP_conv.linear_image φ)
      hdisj
    let p : Fin n → ℝ := fun i ↦ f (Pi.single i 1, 0)
    let c : ℝ := f (0, 1)
    have hf_eq : ∀ q : (Fin n → ℝ) × ℝ, f q = p ⬝ᵥ q.1 + c * q.2 := fun ⟨z, r⟩ ↦ by
      have hdec : (z, r) = (∑ i : Fin n, z i • (Pi.single i 1, (0 : ℝ))) + r • (0, (1 : ℝ)) := by
        refine Prod.ext ?_ ?_
        · ext i
          rw [Prod.fst_add, Prod.fst_sum]
          have h0 : (r • ((0 : Fin n → ℝ), (1 : ℝ))).1 = 0 := smul_zero r
          rw [Pi.add_apply, h0, Pi.zero_apply, add_zero, Finset.sum_apply]
          simp [Pi.single_apply]
        · rw [Prod.snd_add, Prod.snd_sum]
          have h0 : ∑ i : Fin n, (z i • (Pi.single i (1 : ℝ), (0 : ℝ))).2 = 0 :=
            Finset.sum_eq_zero fun i _ ↦ by
              rw [Prod.smul_snd]; exact smul_zero (z i)
          rw [h0, zero_add]; exact (mul_one r).symm
      conv_lhs => rw [hdec]
      rw [map_add, map_sum]; simp_rw [map_smul, smul_eq_mul]; simp only [p, c, dotProduct]
      exact (congrArg (· + r * f (0, 1)) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)).trans
        (by ring)
    have hc_pos : 0 < c := by
      by_contra! hc_le
      rcases hc_le.lt_or_eq with hc_neg | hc_zero
      · let t : ℝ := max 0 ((u + c * y₀ + 1) / (-c))
        have hlt := hfU (0, -y₀ - t) (by
          change (0 : Fin n → ℝ) ⬝ᵥ 0 + (-y₀ - t) + y₀ - 1 < 0
          simp only [zero_dotProduct]; linarith [show 0 ≤ t from le_max_left _ _])
        have hlt' : c * (-y₀ - t) < u := by simpa [hf_eq] using hlt
        have hle : u + c * y₀ + 1 ≤ t * (-c) :=
          (div_le_iff₀ (neg_pos.mpr hc_neg)).mp (le_max_right 0 ((u + c * y₀ + 1) / (-c)))
        linarith
      · by_cases hp0 : p = 0
        · obtain ⟨x₀, hx₀⟩ := hP_ne
          have h1 := hfU (0, -y₀) (by change (0 : Fin n → ℝ) ⬝ᵥ 0 + (-y₀) + y₀ - 1 < 0; simp)
          have h2 := hfK (φ x₀) ⟨x₀, hx₀, rfl⟩
          rw [hf_eq, hp0, hc_zero] at h1 h2; simp at h1 h2; linarith
        · have hpp_nn : 0 ≤ p ⬝ᵥ p := by simpa using dotProduct_self_star_nonneg p
          have hpp : 0 < p ⬝ᵥ p := hpp_nn.lt_of_ne' fun heq0 ↦ hp0 (funext fun i ↦
            sq_eq_zero_iff.mp <| (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (p j)).mp
              (by simpa [dotProduct, sq] using heq0) i (Finset.mem_univ i))
          let z : Fin n → ℝ := ((|u| + 1) / (p ⬝ᵥ p)) • p
          have hlt := hfU (z, -(z ⬝ᵥ z) - y₀) (by
            change z ⬝ᵥ z + (-(z ⬝ᵥ z) - y₀) + y₀ - 1 < 0; linarith)
          rw [hf_eq, hc_zero, zero_mul, add_zero, dotProduct_smul, smul_eq_mul,
            div_mul_cancel₀ _ hpp.ne'] at hlt
          linarith [le_abs_self u]
    let p' : Fin n → ℝ := c⁻¹ • p
    let u' : ℝ := c⁻¹ * u
    have hquad_p' : ∀ z : Fin n → ℝ, 0 ≤ z ⬝ᵥ z - p' ⬝ᵥ z + (y₀ - 1 + u') := fun z ↦ by
      by_contra! hlt
      let δ : ℝ := -(z ⬝ᵥ z - p' ⬝ᵥ z + (y₀ - 1 + u')) / 2
      have h1 := mul_lt_mul_of_pos_left (hfU (z, -(z ⬝ᵥ z) - y₀ + 1 - δ) (by
        change z ⬝ᵥ z + (-(z ⬝ᵥ z) - y₀ + 1 - δ) + y₀ - 1 < 0; dsimp only [δ]; linarith))
        (inv_pos.mpr hc_pos)
      rw [hf_eq] at h1
      have h1' : p' ⬝ᵥ z + (-(z ⬝ᵥ z) - y₀ + 1 - δ) < u' := by
        simpa only [p', u', smul_dotProduct, smul_eq_mul, mul_add, ← mul_assoc,
          inv_mul_cancel₀ hc_pos.ne', one_mul] using h1
      dsimp only [δ] at h1'; linarith
    have hfarkas_hyp : ∀ x : Fin n ⊕ Fin k → ℝ, C *ᵥ x ≤ d →
        ((-(L *ᵥ p' + (2 : ℝ) • y.ofLp)) ⊕ᵥ (0 : Fin k → ℝ)) ⬝ᵥ x ≤ -u' := fun x hx ↦ by
      have h1 := mul_le_mul_of_nonneg_left (hfK (φ x) ⟨x, hx, rfl⟩) (inv_pos.mpr hc_pos).le
      rw [hf_eq] at h1
      have h2 : u' ≤ p' ⬝ᵥ (L *ᵥ (x ∘ Sum.inl)) + 2 * (y.ofLp ⬝ᵥ (x ∘ Sum.inl)) := by
        simpa only [φ, LinearMap.coe_mk, AddHom.coe_mk, p', u', smul_dotProduct, smul_eq_mul,
          mul_add, ← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul] using h1
      have hpL : p' ⬝ᵥ (L *ᵥ (x ∘ Sum.inl)) = (L *ᵥ p') ⬝ᵥ (x ∘ Sum.inl) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hL_t]
      have hx_eq : x = (x ∘ Sum.inl) ⊕ᵥ (x ∘ Sum.inr) := by ext (i | j) <;> rfl
      have hsum : ((-(L *ᵥ p' + (2 : ℝ) • y.ofLp)) ⊕ᵥ (0 : Fin k → ℝ)) ⬝ᵥ x =
          -((L *ᵥ p') ⬝ᵥ (x ∘ Sum.inl)) - 2 * (y.ofLp ⬝ᵥ (x ∘ Sum.inl)) := by
        conv_lhs => rw [hx_eq]
        simp only [sumElim_dotProduct_sumElim, zero_dotProduct, add_zero, neg_add, add_dotProduct,
          neg_dotProduct, smul_dotProduct, smul_eq_mul]; ring
      rw [hsum, ← hpL]; linarith
    obtain ⟨uf, huf_nn, huf_eq, huf_le⟩ :=
      (Matrix.farkas_affine hP_ne ((-(L *ᵥ p' + (2 : ℝ) • y.ofLp)) ⊕ᵥ (0 : Fin k → ℝ)) (-u')).mp
        hfarkas_hyp
    let α : Fin k → ℝ := fun j ↦ uf (Sum.inl j)
    let βv : Fin k → ℝ := fun j ↦ uf (Sum.inr (Sum.inl j))
    let σ : ℝ := uf (Sum.inr (Sum.inr ()))
    have hα_nn : ∀ j, 0 ≤ α j := fun j ↦ huf_nn (Sum.inl j)
    have hβ_nn : ∀ j, 0 ≤ βv j := fun j ↦ huf_nn (Sum.inr (Sum.inl j))
    have hAB : Aᵀ *ᵥ α + Bᵀ *ᵥ βv = -(L *ᵥ p' + (2 : ℝ) • y.ofLp) := by
      ext i; exact ((hCTu uf).1 i).symm.trans (congrFun huf_eq (Sum.inl i))
    have hσw : ∀ j, α j + βv j = σ * w j := fun j ↦ by
      have hj := ((hCTu uf).2.1 j).symm.trans (congrFun huf_eq (Sum.inr j))
      change -(α j) - βv j + σ * w j = 0 at hj; linarith
    have hu' : u' ≤ α ⬝ᵥ a + βv ⬝ᵥ b + σ * τ := by
      have hd := (hCTu uf).2.2
      change uf ⬝ᵥ d = -(α ⬝ᵥ a + βv ⬝ᵥ b + σ * τ) at hd; linarith
    have hcert : ∃ (η : ℝ) (ζ : Fin k → ℝ), 0 ≤ η ∧ (∀ j, 0 ≤ ζ j ∧ ζ j ≤ w j) ∧
        (2 : ℝ) • (y.ofLp + η • ((1 / 2 : ℝ) • ((A - B)ᵀ *ᵥ ζ + Bᵀ *ᵥ w))) = -(L *ᵥ p') ∧
        u' ≤ η * (τ + dotProduct (a - b) ζ + dotProduct b w) := by
      rcases (huf_nn (Sum.inr (Sum.inr ()))).eq_or_lt with hσ0 | hσ_pos
      · obtain ⟨hα0, hβ0⟩ := poly_scale_zero hα_nn hβ_nn hσw hσ0.symm
        have hσ_eq : σ = 0 := hσ0.symm
        rw [hα0, hβ0, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero] at hAB
        rw [hα0, hβ0, zero_dotProduct, zero_dotProduct, hσ_eq, zero_mul, add_zero, add_zero] at hu'
        refine ⟨0, 0, le_rfl, fun j ↦ ⟨le_rfl, hw j⟩, ?_, by simpa using hu'⟩
        rw [zero_smul, add_zero]
        have hAB0 := neg_eq_zero.mp hAB.symm; ext i; have hi := congrFun hAB0 i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply, Pi.zero_apply] at hi ⊢
        linarith
      · obtain ⟨hζ, hvec, hval⟩ := poly_farkas_scale A B a b w τ σ hσ_pos α βv hα_nn hβ_nn hσw
        refine ⟨σ, σ⁻¹ • α, hσ_pos.le, hζ, ?_, by linarith⟩
        rw [smul_add, smul_comm σ (1 / 2 : ℝ), hvec, hAB]
        ext i; simp [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    obtain ⟨η, ζ, hη, hζ, hy_eq, hu_eq⟩ := hcert
    refine ⟨η, ζ, hη, hζ, homogQuadMatrix_posSemidef_iff.mpr
      ⟨Matrix.isHermitian_iff_isSymm.mp hY_psd.isHermitian, fun ξ ↦ ?_⟩⟩
    have hquad_z := hquad_p' (L *ᵥ ξ.ofLp)
    have hzz : (L *ᵥ ξ.ofLp) ⬝ᵥ (L *ᵥ ξ.ofLp) = ⟪ξ, Y.toEuclideanLin ξ⟫ := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hL_t,
        Matrix.mulVec_mulVec, hLL]
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
        dotProduct]
    have hpz : -(p' ⬝ᵥ (L *ᵥ ξ.ofLp)) =
        2 * ⟪y + η • WithLp.toLp 2 ((1 / 2 : ℝ) • ((A - B)ᵀ *ᵥ ζ + Bᵀ *ᵥ w)), ξ⟫ := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hL_t, ← neg_dotProduct, ← hy_eq]
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, Finset.mul_sum,
        PiLp.add_apply, PiLp.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hzz] at hquad_z; linarith
  · rw [Matrix.exists_mulVec_le_iff_not_exists_dual, not_not] at hP_ne
    obtain ⟨uf, huf_nn, huf_zero, huf_lt⟩ := hP_ne
    let α : Fin k → ℝ := fun j ↦ uf (Sum.inl j)
    let βv : Fin k → ℝ := fun j ↦ uf (Sum.inr (Sum.inl j))
    let σ : ℝ := uf (Sum.inr (Sum.inr ()))
    have hα_nn : ∀ j, 0 ≤ α j := fun j ↦ huf_nn (Sum.inl j)
    have hβ_nn : ∀ j, 0 ≤ βv j := fun j ↦ huf_nn (Sum.inr (Sum.inl j))
    have hAB : Aᵀ *ᵥ α + Bᵀ *ᵥ βv = 0 := by
      ext i; exact ((hCTu uf).1 i).symm.trans (congrFun huf_zero (Sum.inl i))
    have hσw : ∀ j, α j + βv j = σ * w j := fun j ↦ by
      have hj := ((hCTu uf).2.1 j).symm.trans (congrFun huf_zero (Sum.inr j))
      change -(α j) - βv j + σ * w j = 0 at hj; linarith
    have hpos : 0 < α ⬝ᵥ a + βv ⬝ᵥ b + σ * τ := by
      have hd := (hCTu uf).2.2
      change uf ⬝ᵥ d = -(α ⬝ᵥ a + βv ⬝ᵥ b + σ * τ) at hd; linarith
    have hσ_pos : 0 < σ := (huf_nn (Sum.inr (Sum.inr ()))).lt_of_ne' fun hσ0 ↦ by
      obtain ⟨hα0, hβ0⟩ := poly_scale_zero hα_nn hβ_nn hσw hσ0
      have hσ_eq : σ = 0 := hσ0
      rw [hα0, hβ0, hσ_eq, zero_dotProduct, zero_dotProduct, zero_mul] at hpos; linarith
    obtain ⟨hζ, hvec, hval⟩ := poly_farkas_scale A B a b w τ σ hσ_pos α βv hα_nn hβ_nn hσw
    have hv_zero : (A - B)ᵀ *ᵥ (σ⁻¹ • α) + Bᵀ *ᵥ w = 0 :=
      (smul_eq_zero.mp (hvec.trans hAB)).resolve_left hσ_pos.ne'
    have hv₀_pos : 0 < τ + (a - b) ⬝ᵥ (σ⁻¹ • α) + b ⬝ᵥ w :=
      (mul_pos_iff_of_pos_left hσ_pos).mp (hval.symm ▸ hpos)
    refine ⟨(τ + dotProduct (a - b) (σ⁻¹ • α) + dotProduct b w)⁻¹, σ⁻¹ • α,
      inv_nonneg.mpr hv₀_pos.le, hζ, ?_⟩
    dsimp only
    rw [show (WithLp.toLp 2 ((1 / 2 : ℝ) • ((A - B)ᵀ *ᵥ (σ⁻¹ • α) + Bᵀ *ᵥ w)) :
        EuclideanSpace ℝ (Fin n)) = 0 by rw [hv_zero, smul_zero]; rfl,
      smul_zero, add_zero, inv_mul_cancel₀ hv₀_pos.ne', add_sub_cancel_right]
    exact hquad_psd

private lemma polySDP_le_cvar {k n : ℕ} {ρ β : ℝ} (hρ : 0 ≤ ρ)
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (μHat : EuclideanSpace ℝ (Fin n))
    {SHat : Matrix (Fin n) (Fin n) ℝ} (hSHat : SHat.PosSemidef)
    (A B : Matrix (Fin k) (Fin n) ℝ) (a b w : Fin k → ℝ)
    {τ : ℝ} (hτ : τ ∈ polyVaRSDP ρ β μHat SHat A B a b w) :
    ∀ Q ∈ gelbrichAmbiguitySet (M2 n) ρ μHat SHat,
      rvExpectedShortfall Q (1 - β) (polyhedralLoss A B a b w) ≤ τ := by
  obtain ⟨v₀, y₀, γ, η, z, v, y, Y, Z, ζ, hγ, _, _, hζ, hY, _, hobj, hv, hv₀, hblkZ, hblkz,
    hblkY, hblkYv⟩ := hτ
  let ℓ := polyhedralLoss A B a b w
  have hℓ_meas : Measurable ℓ := (continuous_polyhedralLoss A B a b w).measurable
  obtain ⟨C₁, C₂, hbd⟩ := exists_abs_polyhedralLoss_le A B a b w
  have h1 := (homogQuadMatrix_posSemidef_iff.mp hblkY).2
  have h2 := (homogQuadMatrix_posSemidef_iff.mp hblkYv).2
  have hv_bound (ξ : EuclideanSpace ℝ (Fin n)) : v₀ + 2 * ⟪v, ξ⟫ ≤ τ - ℓ ξ := by
    have h2v : 2 * ⟪v, ξ⟫ = ((A - B)ᵀ *ᵥ ζ + Bᵀ *ᵥ w) ⬝ᵥ ξ.ofLp := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, hv, Pi.smul_apply,
        smul_eq_mul, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have htr (M : Matrix (Fin k) (Fin n) ℝ) (u : Fin k → ℝ) :
        (Mᵀ *ᵥ u) ⬝ᵥ ξ.ofLp = u ⬝ᵥ (M *ᵥ ξ.ofLp) := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.transpose_transpose, dotProduct_comm]
    rw [h2v, add_dotProduct, htr, htr, hv₀]; dsimp only [ℓ]; rw [polyhedralLoss_apply]
    simp only [sub_neg_eq_add, dotProduct, Matrix.sub_mulVec, Pi.sub_apply]
    have hsum : ∑ j : Fin k, ((a j - b j) * ζ j) + ∑ j : Fin k, (b j * w j) +
        (∑ j : Fin k, (ζ j * ((A *ᵥ ξ.ofLp) j - (B *ᵥ ξ.ofLp) j)) +
          ∑ j : Fin k, (w j * (B *ᵥ ξ.ofLp) j)) =
        ∑ j : Fin k, (ζ j * ((A *ᵥ ξ.ofLp) j + a j) + (w j - ζ j) * ((B *ᵥ ξ.ofLp) j + b j)) := by
      simp only [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hle : ∑ j : Fin k, (ζ j * ((A *ᵥ ξ.ofLp) j + a j) +
        (w j - ζ j) * ((B *ᵥ ξ.ofLp) j + b j)) ≤
        ∑ j : Fin k, w j * max ((A *ᵥ ξ.ofLp) j + a j) ((B *ᵥ ξ.ofLp) j + b j) :=
      Finset.sum_le_sum fun j _ ↦ by
        have hA := mul_le_mul_of_nonneg_left
          (le_max_left ((A *ᵥ ξ.ofLp) j + a j) ((B *ᵥ ξ.ofLp) j + b j)) (hζ j).1
        have hB := mul_le_mul_of_nonneg_left
          (le_max_right ((A *ᵥ ξ.ofLp) j + a j) ((B *ᵥ ξ.ofLp) j + b j)) (sub_nonneg.mpr (hζ j).2)
        linarith
    linarith
  have hy_dual : (y₀, y, Y) ∈ ellUpperDualSet (fun ξ ↦ max (ℓ ξ - (τ - η)) 0) := by
    refine ⟨Matrix.isHermitian_iff_isSymm.mp hY.isHermitian, fun ξ ↦ max_le ?_ (h1 ξ)⟩
    have h2ξ := h2 ξ; rw [inner_add_left] at h2ξ; linarith [hv_bound ξ]
  intro Q hQ
  have _ := hQ.1.1
  have : IsProbabilityMeasure (Q.map ℓ) :=
    (Measure.isProbabilityMeasure_map_iff hℓ_meas.aemeasurable).mpr inferInstance
  have hIntQ : Integrable ℓ Q := integrable_of_abs_le_quad hQ.1 hℓ_meas hbd
  have hint_id : Integrable id (Q.map ℓ) :=
    (integrable_map_measure aestronglyMeasurable_id hℓ_meas.aemeasurable).mpr hIntQ
  have h1β : (1 - β) ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hβ.2, sub_lt_self 1 hβ.1⟩
  have hru := expectedShortfall_le_rockafellarUryasevObj hint_id h1β (τ - η)
  rw [← rvExpectedShortfall_apply, rockafellarUryasevObj_apply, sub_sub_cancel,
    integral_map hℓ_meas.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))] at hru
  have hint_ex : Integrable (fun ξ ↦ max (ℓ ξ - (τ - η)) 0) Q :=
    integrable_of_abs_le_quad hQ.1 ((hℓ_meas.sub_const _).max measurable_const)
      (A := C₁ + |τ - η|) (B := C₂) fun ξ ↦ by
      have h0 : |max (ℓ ξ - (τ - η)) 0| ≤ |ℓ ξ - (τ - η)| :=
        abs_le.mpr ⟨by linarith [abs_nonneg (ℓ ξ - (τ - η)), le_max_right (ℓ ξ - (τ - η)) 0],
          max_le (le_abs_self _) (abs_nonneg _)⟩
      have htri := abs_add_le (ℓ ξ) (-(τ - η))
      rw [← sub_eq_add_neg, abs_neg] at htri
      linarith [hbd ξ]
  have hexp := (weak_duality_expectation hρ μHat hSHat hQ hint_ex hγ hy_dual hblkZ hblkz).trans hobj
  have hmul := mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr hβ.1.le)
  rw [mul_comm η β, inv_mul_cancel_left₀ hβ.1.ne'] at hmul
  linarith

private lemma polyTge_subset_polySDP {k n : ℕ} {ρ β : ℝ} (hρ : 0 < ρ)
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (μHat : EuclideanSpace ℝ (Fin n))
    {SHat : Matrix (Fin n) (Fin n) ℝ} (hSHat : SHat.PosSemidef)
    (A B : Matrix (Fin k) (Fin n) ℝ) (a b w : Fin k → ℝ) (hw : ∀ j, 0 ≤ w j)
    {τ : ℝ} (hτ : ∀ Q ∈ gelbrichAmbiguitySet (M2 n) ρ μHat SHat,
      Q.real {ξ | τ ≤ polyhedralLoss A B a b w ξ} ≤ β) :
    τ ∈ polyVaRSDP ρ β μHat SHat A B a b w := by
  let G := gelbrichAmbiguitySet (M2 n) ρ μHat SHat
  let Xi : Set (EuclideanSpace ℝ (Fin n)) := {ξ | τ ≤ polyhedralLoss A B a b w ξ}
  have hG_ne : G.Nonempty := ⟨multivariateGaussian μHat SHat, gelbrich_mem_gaussian hρ.le _ hSHat⟩
  have hXi_meas : MeasurableSet Xi :=
    (isClosed_Ici.preimage (continuous_polyhedralLoss A B a b w)).measurableSet
  have hsup : sSup ((fun Q ↦ Q.real Xi) '' G) ≤ β :=
    csSup_le (hG_ne.image _) (by rintro _ ⟨Q, hQ, rfl⟩; exact hτ Q hQ)
  obtain ⟨val, hval_mem, hobj⟩ :=
    dualProb_attained_le_beta hρ hβ μHat hSHat hXi_meas hsup
  obtain ⟨γ, z, y₀, y, Y, Z, hγ, hz, hZ, hblkZ, hblkz, hblkY, hXi_ineq, rfl⟩ :=
    mem_probDualSet_iff.mp hval_mem
  have hY : Y.PosSemidef := homogQuad_fst_posSemidef hblkY
  obtain ⟨η, ζ, hη, hζ, hblkYv⟩ := polyhedral_quad_duality A B a b w hw hblkY hXi_ineq
  have hη_pos : 0 < η := hη.lt_of_ne' fun hη0 ↦ by
    dsimp only at hblkYv
    have hblkY0 : (Matrix.homogQuadMatrix Y y.ofLp (y₀ - 1)).PosSemidef := by
      convert hblkYv using 1
      ext (i | ⟨⟩) (j | ⟨⟩) <;>
        simp [Matrix.homogQuadMatrix_inl_inl, Matrix.homogQuadMatrix_inl_inr,
          Matrix.homogQuadMatrix_inr_inl, Matrix.homogQuadMatrix_inr_inr, hη0]
    have hyμ := (homogQuadMatrix_posSemidef_iff.mp hblkY0).2 μHat
    have hlmi := gelbrich_dual_lmi_bound ρ μHat μHat hSHat hSHat hblkZ hblkz
    rw [gelbrichDistSq_self_eq_zero μHat hSHat, sub_zero] at hlmi
    have hYS := Matrix.PosSemidef.trace_mul_nonneg hY hSHat
    nlinarith [mul_nonneg hγ (sq_nonneg ρ), hβ.2]
  have hη_inv : 0 ≤ η⁻¹ := inv_nonneg.mpr hη_pos.le
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 ((1 / 2 : ℝ) • ((A - B)ᵀ *ᵥ ζ + Bᵀ *ᵥ w))
  let v₀ : ℝ := τ + dotProduct (a - b) ζ + dotProduct b w
  refine ⟨v₀, η⁻¹ * y₀, η⁻¹ * γ, η⁻¹, η⁻¹ * z, v, η⁻¹ • y, η⁻¹ • Y, η⁻¹ • Z, ζ,
    mul_nonneg hη_inv hγ, hη_inv, mul_nonneg hη_inv hz, hζ, hY.smul hη_inv, hZ.smul hη_inv,
    ?_, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · have htr : (η⁻¹ • Z).trace = η⁻¹ * Z.trace := by simp [Matrix.trace_smul]
    rw [htr]; nlinarith [mul_le_mul_of_nonneg_left hobj hη_inv]
  · convert hblkZ.smul hη_inv using 1
    ext (i | i) (j | j) <;> simp [smul_eq_mul, mul_sub] <;> ring
  · convert hblkz.smul hη_inv using 1
    rw [← Matrix.homogQuadMatrix_smul]; congr 1
    · ext i j; simp; ring
    · ext i; simp [PiLp.add_apply, PiLp.smul_apply]; ring
  · convert hblkY.smul hη_inv using 1
    rw [← Matrix.homogQuadMatrix_smul]; rfl
  · convert hblkYv.smul hη_inv using 1
    rw [← Matrix.homogQuadMatrix_smul]; congr 1
    · ext i; simp [PiLp.add_apply, PiLp.smul_apply, v, mul_add, ← mul_assoc,
        inv_mul_cancel₀ hη_pos.ne']
    · field_simp [hη_pos.ne']; ring

private lemma polyTge_nonempty {k n : ℕ} {ρ β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (μHat : EuclideanSpace ℝ (Fin n)) (SHat : Matrix (Fin n) (Fin n) ℝ)
    (A B : Matrix (Fin k) (Fin n) ℝ) (a b w : Fin k → ℝ) {M₀ : ℝ}
    (hM₀ : ∀ Q ∈ gelbrichAmbiguitySet (M2 n) ρ μHat SHat,
      rvValueAtRisk Q (1 - β) (polyhedralLoss A B a b w) ≤ M₀) :
    (M₀ + 1) ∈ {τ : ℝ | ∀ Q ∈ gelbrichAmbiguitySet (M2 n) ρ μHat SHat,
      Q.real {ξ | τ ≤ polyhedralLoss A B a b w ξ} ≤ β} := fun Q hQ ↦ by
  let ℓ := polyhedralLoss A B a b w
  have hℓ_meas : Measurable ℓ := (continuous_polyhedralLoss A B a b w).measurable
  have _ := hQ.1.1
  exact (measureReal_mono (show {ξ | M₀ + 1 ≤ ℓ ξ} ⊆ {ξ | M₀ < ℓ ξ} from
    fun ξ (h : M₀ + 1 ≤ ℓ ξ) ↦ by dsimp at h ⊢; linarith)).trans
      ((var_le_iff_real_gt hβ hQ.1 hℓ_meas M₀).mp (hM₀ Q hQ))

/-- **Theorem 7 (`theorem:poly-var`, repaired) — Polyhedral Gelbrich VaR**:
for `ℓ(ξ) = -wᵀ max(A ξ + a, B ξ + b)` with `w ≥ 0`, `β ∈ (0, 1)`, `0 < ρ`, and `SHat ∈ S_+^n`,
`sup_{Q ∈ G_ρ(μHat, SHat)} Q-VaR_β(ℓ(ξ))` equals the tractable semidefinite program in
`arxiv.tex:791–797`. -/
theorem polyhedralGelbrichVaR_eq_sInf_sdp {k n : ℕ} {ρ β : ℝ} (hρ : 0 < ρ)
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (μHat : EuclideanSpace ℝ (Fin n))
    {SHat : Matrix (Fin n) (Fin n) ℝ} (hSHat : SHat.PosSemidef)
    (A B : Matrix (Fin k) (Fin n) ℝ) (a b w : Fin k → ℝ) (hw : ∀ j, 0 ≤ w j) :
    sSup ((fun Q ↦ rvValueAtRisk Q (1 - β) (polyhedralLoss A B a b w)) ''
        gelbrichAmbiguitySet (M2 n) ρ μHat SHat) =
      sInf {τ : ℝ | ∃ (v₀ y₀ γ η z : ℝ) (v y : EuclideanSpace ℝ (Fin n))
        (Y Z : Matrix (Fin n) (Fin n) ℝ) (ζ : Fin k → ℝ),
        0 ≤ γ ∧ 0 ≤ η ∧ 0 ≤ z ∧ (∀ j, 0 ≤ ζ j ∧ ζ j ≤ w j) ∧
          Y.PosSemidef ∧ Z.PosSemidef ∧
          y₀ + γ * (ρ ^ 2 - ‖μHat‖ ^ 2 - SHat.trace) + z + Z.trace ≤ η * β ∧
          v.ofLp = (1 / 2 : ℝ) • ((A - B)ᵀ *ᵥ ζ + Bᵀ *ᵥ w) ∧
          v₀ = τ + dotProduct (a - b) ζ + dotProduct b w ∧
          (Matrix.fromBlocks (γ • 1 - Y) (γ • CFC.sqrt SHat)
            (γ • CFC.sqrt SHat) Z).PosSemidef ∧
          (Matrix.homogQuadMatrix (γ • 1 - Y) (fun i ↦ (γ • μHat + y) i) z).PosSemidef ∧
          (Matrix.homogQuadMatrix Y y.ofLp y₀).PosSemidef ∧
          (Matrix.homogQuadMatrix Y (y + v).ofLp (y₀ + v₀ - η)).PosSemidef} := by
  change sSup ((fun Q ↦ rvValueAtRisk Q (1 - β) (polyhedralLoss A B a b w)) ''
      gelbrichAmbiguitySet (M2 n) ρ μHat SHat) =
    sInf (polyVaRSDP ρ β μHat SHat A B a b w)
  let G := gelbrichAmbiguitySet (M2 n) ρ μHat SHat
  let ℓ := polyhedralLoss A B a b w
  have hℓ_meas : Measurable ℓ := (continuous_polyhedralLoss A B a b w).measurable
  obtain ⟨_, M₀, hM₀⟩ := polyhedral_cvar_uniform_upper hρ hβ μHat hSHat A B a b w
  have hG_ne : G.Nonempty := ⟨multivariateGaussian μHat SHat, gelbrich_mem_gaussian hρ.le _ hSHat⟩
  have hTge_eq := gelbrichVaR_eq_sInf_Tge hρ hβ μHat hSHat hℓ_meas
    (fun Q hQ ↦ (hM₀ Q hQ).1.trans (hM₀ Q hQ).2)
  let Tge : Set ℝ := {τ | ∀ Q ∈ G, Q.real {ξ | τ ≤ ℓ ξ} ≤ β}
  let SDP := polyVaRSDP ρ β μHat SHat A B a b w
  have hTge_sub : Tge ⊆ SDP := fun τ hτ ↦
    polyTge_subset_polySDP hρ hβ μHat hSHat A B a b w hw hτ
  have hSDP_bdd : BddBelow SDP := ⟨rvValueAtRisk hG_ne.some (1 - β) ℓ, fun _ hτ ↦
    (hM₀ _ hG_ne.some_mem).1.trans
      (polySDP_le_cvar hρ.le hβ μHat hSHat A B a b w hτ _ hG_ne.some_mem)⟩
  have hTge_ne : Tge.Nonempty := ⟨M₀ + 1, polyTge_nonempty hβ μHat SHat A B a b w
    (fun Q hQ ↦ (hM₀ Q hQ).1.trans (hM₀ Q hQ).2)⟩
  refine le_antisymm (le_csInf (hTge_ne.mono hTge_sub) fun τ hτ ↦ csSup_le (hG_ne.image _) ?_)
    (hTge_eq ▸ csInf_le_csInf hSDP_bdd hTge_ne hTge_sub)
  rintro _ ⟨Q, hQ, rfl⟩
  exact (hM₀ Q hQ).1.trans (polySDP_le_cvar hρ.le hβ μHat hSHat A B a b w hτ Q hQ)

/-- **Theorem 8 (`theorem:poly-cvar`, repaired with `w ≥ 0`, `0 < ρ`) — Polyhedral Gelbrich CVaR**:
under the assumptions of Theorem 7, the worst-case CVaR and worst-case VaR of the polyhedral loss
`ℓ(ξ) = -wᵀ max(A ξ + a, B ξ + b)` over `G_ρ(μHat, SHat)` coincide (`arxiv.tex:805–810`). -/
theorem polyhedralGelbrichCVaR_eq_gelbrichVaR {k n : ℕ} {ρ β : ℝ} (hρ : 0 < ρ)
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (μHat : EuclideanSpace ℝ (Fin n))
    {SHat : Matrix (Fin n) (Fin n) ℝ} (hSHat : SHat.PosSemidef)
    (A B : Matrix (Fin k) (Fin n) ℝ) (a b w : Fin k → ℝ) (hw : ∀ j, 0 ≤ w j) :
    sSup ((fun Q ↦ rvExpectedShortfall Q (1 - β) (polyhedralLoss A B a b w)) ''
        gelbrichAmbiguitySet (M2 n) ρ μHat SHat) =
      sSup ((fun Q ↦ rvValueAtRisk Q (1 - β) (polyhedralLoss A B a b w)) ''
        gelbrichAmbiguitySet (M2 n) ρ μHat SHat) := by
  let G := gelbrichAmbiguitySet (M2 n) ρ μHat SHat
  let ℓ := polyhedralLoss A B a b w
  obtain ⟨_, M₀, hM₀⟩ := polyhedral_cvar_uniform_upper hρ hβ μHat hSHat A B a b w
  have hG_ne : G.Nonempty := ⟨multivariateGaussian μHat SHat, gelbrich_mem_gaussian hρ.le _ hSHat⟩
  have hvar_le_cvar :
      sSup ((fun Q ↦ rvValueAtRisk Q (1 - β) ℓ) '' G) ≤
        sSup ((fun Q ↦ rvExpectedShortfall Q (1 - β) ℓ) '' G) :=
    csSup_le (hG_ne.image _) (by
      rintro _ ⟨Q, hQ, rfl⟩
      exact (hM₀ Q hQ).1.trans (le_csSup ⟨M₀, by rintro _ ⟨Q', hQ', rfl⟩; exact (hM₀ Q' hQ').2⟩
        ⟨Q, hQ, rfl⟩))
  refine le_antisymm ?_ hvar_le_cvar
  rw [polyhedralGelbrichVaR_eq_sInf_sdp hρ hβ μHat hSHat A B a b w hw]
  change sSup ((fun Q ↦ rvExpectedShortfall Q (1 - β) ℓ) '' G) ≤
    sInf (polyVaRSDP ρ β μHat SHat A B a b w)
  refine le_csInf ⟨M₀ + 1, polyTge_subset_polySDP hρ hβ μHat hSHat A B a b w hw
    (polyTge_nonempty hβ μHat SHat A B a b w (fun Q hQ ↦ (hM₀ Q hQ).1.trans (hM₀ Q hQ).2))⟩ ?_
  intro τ hτ
  exact csSup_le (hG_ne.image _) (by
    rintro _ ⟨Q, hQ, rfl⟩
    exact polySDP_le_cvar hρ.le hβ μHat hSHat A B a b w hτ Q hQ)

end PolyhedralVaRAndCVaR

end Papers.arxiv_2112_09959

end
