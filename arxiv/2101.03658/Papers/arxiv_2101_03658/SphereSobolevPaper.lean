module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanting Lu, Heping Wang, "Approximation and
   quadrature by weighted least squares polynomials on the sphere", arXiv:2101.03658,
   https://arxiv.org/abs/2101.03658. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MvPolynomial.SphereSobolev
public import Papers.arxiv_2101_03658.SphericalPoly

import Mathlib.Analysis.PSeries

/-!
# Spherical Sobolev Spaces `H^σ(𝕊^d)`, Continuous Embedding, and Dyadic Decomposition

Formalizes the Sobolev-space definitions and properties from Subsection 2.1 (`main.tex:556-586`)
and the dyadic Littlewood-Paley decomposition from Section 3 (`main.tex:866-875`) of
Wanting Lu and Heping Wang, arXiv:2101.03658:

* Spectral Sobolev regularity `HasSobolev d σ f`, Sobolev inner product `sobolevInner`, and
  Sobolev norm `sobolevNorm` with weight `(1 + ℓ(ℓ + d - 1))^σ`, plus equivalence with
  `MvPolynomial.HasSphereSobolev` and Hilbert-space completeness of `sobolevSubmodule d σ`.
* Best `L²` polynomial approximation estimate (2.1): `‖f - S_n f‖₂ ≤ n^{-σ} ‖f‖_{H^σ}`.
* Continuous embedding `sobolevToCont : H^σ(𝕊^d) → C(𝕊^d)` for `σ > d/2` and reproducing kernel
  `sobolevRKHSKernel d σ`.
* Dyadic decomposition `dyadicPieceCont d n f k` (`A_0 f = S_n f`, `A_k f = S_{2^k n} f -
  S_{2^{k-1} n} f`), uniform convergence of `∑ A_k f` on `𝕊^d`, and bound (3.2).

## Main declarations

* `Papers.arxiv_2101_03658.sobolevWeight`, `Papers.arxiv_2101_03658.HasSobolev`
* `Papers.arxiv_2101_03658.sobolevNormSq`, `Papers.arxiv_2101_03658.sobolevNorm`,
  `Papers.arxiv_2101_03658.sobolevInner`, `Papers.arxiv_2101_03658.sobolevSubmodule`
* `Papers.arxiv_2101_03658.hasSobolev_iff_hasSphereSobolev`,
  `Papers.arxiv_2101_03658.exists_limit_sobolevNorm_tendsto_zero`
* `Papers.arxiv_2101_03658.norm_sub_sphereProjLp_le_sobolevNorm`
* `Papers.arxiv_2101_03658.sobolevToCont`, `Papers.arxiv_2101_03658.sobolevRKHSKernel`,
  `Papers.arxiv_2101_03658.sobolevInner_sobolevRKHSKernelCont`
* `Papers.arxiv_2101_03658.dyadicPieceCont`,
  `Papers.arxiv_2101_03658.norm_toLp_dyadicPieceCont_le`,
  `Papers.arxiv_2101_03658.hasSum_dyadicPieceCont_sub`
-/

public section

noncomputable section

namespace Papers.arxiv_2101_03658

open MeasureTheory MvPolynomial Set
open scoped ENNReal Nat RealInnerProductSpace Topology

/-! ### 1. Sobolev weights, predicates, norms, and equivalence with `SphereSobolev` -/

/-- Laplace-Beltrami spectral weight `(1 + ℓ(ℓ + d - 1)) ^ σ` from Subsection 2.1. -/
def sobolevWeight (d : ℕ) (σ : ℝ) (ℓ : ℕ) : ℝ :=
  (1 + (ℓ : ℝ) * ((ℓ : ℝ) + (d : ℝ) - 1)) ^ σ

theorem sobolevWeight_def (d : ℕ) (σ : ℝ) (ℓ : ℕ) :
    sobolevWeight d σ ℓ = (1 + (ℓ : ℝ) * ((ℓ : ℝ) + (d : ℝ) - 1)) ^ σ := (rfl)

theorem sobolevWeight_base_pos {d : ℕ} (hd : 1 ≤ d) (ℓ : ℕ) :
    0 < 1 + (ℓ : ℝ) * ((ℓ : ℝ) + (d : ℝ) - 1) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hℓ : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
  nlinarith

theorem sobolevWeight_pos {d : ℕ} (hd : 1 ≤ d) (σ : ℝ) (ℓ : ℕ) :
    0 < sobolevWeight d σ ℓ :=
  Real.rpow_pos_of_pos (sobolevWeight_base_pos hd ℓ) σ

theorem sobolevWeight_nonneg {d : ℕ} (hd : 1 ≤ d) (σ : ℝ) (ℓ : ℕ) :
    0 ≤ sobolevWeight d σ ℓ :=
  (sobolevWeight_pos hd σ ℓ).le

@[simp]
theorem sobolevWeight_zero (d : ℕ) (σ : ℝ) : sobolevWeight d σ 0 = 1 := by
  simp [sobolevWeight_def]

theorem sobolevWeight_base_bounds {d : ℕ} (hd : 1 ≤ d) (ℓ : ℕ) :
    (1 / 2 : ℝ) * ((ℓ : ℝ) + 1) ^ 2 ≤ 1 + (ℓ : ℝ) * ((ℓ : ℝ) + (d : ℝ) - 1) ∧
      1 + (ℓ : ℝ) * ((ℓ : ℝ) + (d : ℝ) - 1) ≤ (d : ℝ) * ((ℓ : ℝ) + 1) ^ 2 := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hℓ : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
  constructor
  · have hsq : ((ℓ : ℝ) - 1) ^ 2 ≥ 0 := sq_nonneg _
    nlinarith [mul_nonneg hℓ (sub_nonneg.mpr hd1)]
  · nlinarith [sq_nonneg (ℓ : ℝ)]

theorem sobolevWeight_ge_one {d : ℕ} (hd : 1 ≤ d) {σ : ℝ} (hσ : 0 ≤ σ) (ℓ : ℕ) :
    1 ≤ sobolevWeight d σ ℓ := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hℓ : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
  have hbase : 1 ≤ 1 + (ℓ : ℝ) * ((ℓ : ℝ) + (d : ℝ) - 1) := by nlinarith
  exact Real.one_le_rpow hbase hσ

theorem sobolevWeight_bounds {d : ℕ} (hd : 1 ≤ d) {σ : ℝ} (hσ : 0 ≤ σ) (ℓ : ℕ) :
    (1 / 2 : ℝ) ^ σ * ((ℓ : ℝ) + 1) ^ (2 * σ) ≤ sobolevWeight d σ ℓ ∧
      sobolevWeight d σ ℓ ≤ (d : ℝ) ^ σ * ((ℓ : ℝ) + 1) ^ (2 * σ) := by
  obtain ⟨hlo, hhi⟩ := sobolevWeight_base_bounds hd ℓ
  have hd0 : (0 : ℝ) < d := by positivity
  have hℓ1 : (0 : ℝ) < (ℓ : ℝ) + 1 := by positivity
  have hpow2 : (((ℓ : ℝ) + 1) ^ 2) ^ σ = ((ℓ : ℝ) + 1) ^ (2 * σ) := by
    rw [← Real.rpow_natCast ((ℓ : ℝ) + 1) 2, ← Real.rpow_mul hℓ1.le]; ring_nf
  constructor
  · calc (1 / 2 : ℝ) ^ σ * ((ℓ : ℝ) + 1) ^ (2 * σ)
        = ((1 / 2 : ℝ) * ((ℓ : ℝ) + 1) ^ 2) ^ σ := by
          rw [← hpow2, ← Real.mul_rpow (by positivity) (sq_nonneg _)]
      _ ≤ sobolevWeight d σ ℓ := Real.rpow_le_rpow (by positivity) hlo hσ
  · calc sobolevWeight d σ ℓ
        ≤ ((d : ℝ) * ((ℓ : ℝ) + 1) ^ 2) ^ σ :=
          Real.rpow_le_rpow (sobolevWeight_base_pos hd ℓ).le hhi hσ
      _ = (d : ℝ) ^ σ * ((ℓ : ℝ) + 1) ^ (2 * σ) := by
          rw [Real.mul_rpow hd0.le (sq_nonneg _), hpow2]

/-- Membership predicate `f ∈ H^σ(𝕊^d)` from Subsection 2.1 (`main.tex:565-569`). -/
def HasSobolev (d : ℕ) (σ : ℝ) (f : Lp ℝ 2 (sphereMeasure d)) : Prop :=
  Summable fun ℓ : ℕ ↦
    sobolevWeight d σ ℓ * ‖MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ f‖ ^ 2

theorem hasSobolev_def (d : ℕ) (σ : ℝ) (f : Lp ℝ 2 (sphereMeasure d)) :
    HasSobolev d σ f ↔
      Summable fun ℓ : ℕ ↦
        sobolevWeight d σ ℓ * ‖MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ f‖ ^ 2 := Iff.rfl

@[simp]
theorem hasSobolev_iff (d : ℕ) (σ : ℝ) (f : Lp ℝ 2 (sphereMeasure d)) :
    HasSobolev d σ f ↔
      Summable fun ℓ : ℕ ↦
        sobolevWeight d σ ℓ * ‖MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ f‖ ^ 2 := Iff.rfl

/-- Squared Sobolev norm `‖f‖_{H^σ}^2`. -/
def sobolevNormSq (d : ℕ) (σ : ℝ) (f : Lp ℝ 2 (sphereMeasure d)) : ℝ :=
  ∑' ℓ : ℕ, sobolevWeight d σ ℓ * ‖MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ f‖ ^ 2

theorem sobolevNormSq_def (d : ℕ) (σ : ℝ) (f : Lp ℝ 2 (sphereMeasure d)) :
    sobolevNormSq d σ f =
      ∑' ℓ : ℕ, sobolevWeight d σ ℓ * ‖MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ f‖ ^ 2 :=
  (rfl)

/-- Sobolev norm `‖f‖_{H^σ} = (∑_{ℓ=0}^∞ (1 + ℓ(ℓ + d - 1))^σ ‖P_ℓ f‖₂²)^{1/2}`. -/
def sobolevNorm (d : ℕ) (σ : ℝ) (f : Lp ℝ 2 (sphereMeasure d)) : ℝ :=
  Real.sqrt (sobolevNormSq d σ f)

theorem sobolevNorm_def (d : ℕ) (σ : ℝ) (f : Lp ℝ 2 (sphereMeasure d)) :
    sobolevNorm d σ f = Real.sqrt (sobolevNormSq d σ f) := (rfl)

/-- Sobolev inner product `⟨f, g⟩_{H^σ}` from Subsection 2.1 (`main.tex:570-573`). -/
def sobolevInner (d : ℕ) (σ : ℝ) (f g : Lp ℝ 2 (sphereMeasure d)) : ℝ :=
  ∑' ℓ : ℕ, sobolevWeight d σ ℓ *
    ⟪MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ f,
      MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ g⟫

theorem sobolevInner_def (d : ℕ) (σ : ℝ) (f g : Lp ℝ 2 (sphereMeasure d)) :
    sobolevInner d σ f g =
      ∑' ℓ : ℕ, sobolevWeight d σ ℓ *
        ⟪MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ f,
          MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ g⟫ := (rfl)

theorem sobolevInner_self_eq_sobolevNormSq (d : ℕ) (σ : ℝ)
    (f : Lp ℝ 2 (sphereMeasure d)) : sobolevInner d σ f f = sobolevNormSq d σ f := by
  simp only [sobolevInner_def, sobolevNormSq_def, real_inner_self_eq_norm_sq]

theorem sobolevNormSq_nonneg {d : ℕ} (hd : 1 ≤ d) (σ : ℝ) (f : Lp ℝ 2 (sphereMeasure d)) :
    0 ≤ sobolevNormSq d σ f :=
  tsum_nonneg fun ℓ ↦ mul_nonneg (sobolevWeight_nonneg hd σ ℓ) (sq_nonneg _)

theorem sobolevNorm_nonneg (d : ℕ) (σ : ℝ) (f : Lp ℝ 2 (sphereMeasure d)) :
    0 ≤ sobolevNorm d σ f :=
  Real.sqrt_nonneg _

theorem norm_sq_le_sobolevNormSq {d : ℕ} (hd : 1 ≤ d) {σ : ℝ} (hσ : 0 ≤ σ)
    {f : Lp ℝ 2 (sphereMeasure d)} (hf : HasSobolev d σ f) :
    ‖f‖ ^ 2 ≤ sobolevNormSq d σ f := by
  rw [← MvPolynomial.tsum_norm_sq_sphereHarmonicProj f, sobolevNormSq_def]
  refine (MvPolynomial.summable_norm_sq_sphereHarmonicProj f).tsum_le_tsum (fun ℓ ↦ ?_) hf
  exact le_mul_of_one_le_left (sq_nonneg _) (sobolevWeight_ge_one hd hσ ℓ)

theorem norm_le_sobolevNorm {d : ℕ} (hd : 1 ≤ d) {σ : ℝ} (hσ : 0 ≤ σ)
    {f : Lp ℝ 2 (sphereMeasure d)} (hf : HasSobolev d σ f) :
    ‖f‖ ≤ sobolevNorm d σ f :=
  Real.le_sqrt_of_sq_le (norm_sq_le_sobolevNormSq hd hσ hf)

/-- Fourier-basis norm identity matching `main.tex:568-569` for any ONB `b ℓ` of `ℋ_ℓ^d`. -/
theorem sobolevNormSq_eq_tsum_sum_onb (d : ℕ) (σ : ℝ)
    (b : ∀ ℓ : ℕ, OrthonormalBasis (Fin (Module.finrank ℝ
      (MvPolynomial.sphericalHarmonicLpSubmodule (Fin (d + 1)) ℓ))) ℝ
      (MvPolynomial.sphericalHarmonicLpSubmodule (Fin (d + 1)) ℓ))
    (f : Lp ℝ 2 (sphereMeasure d)) :
    sobolevNormSq d σ f =
      ∑' ℓ : ℕ, sobolevWeight d σ ℓ *
        ∑ k, ⟪f, (b ℓ k : Lp ℝ 2 (sphereMeasure d))⟫ ^ 2 := by
  rw [sobolevNormSq_def]
  refine tsum_congr fun ℓ ↦ ?_
  congr 1
  let Psub : MvPolynomial.sphericalHarmonicLpSubmodule (Fin (d + 1)) ℓ :=
    ⟨MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ f,
      MvPolynomial.sphereHarmonicProj_apply_mem ℓ f⟩
  have hnorm : ‖MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ f‖ ^ 2 = ‖Psub‖ ^ 2 := by
    rw [← Submodule.norm_coe Psub]
  rw [hnorm, ← (b ℓ).sum_sq_norm_inner_right Psub]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, Submodule.coe_inner]
  conv_lhs => rw [real_inner_comm]
  have h1 : ⟪(Psub : Lp ℝ 2 (TauCeti.Probability.uniformSphereMeasure
        (EuclideanSpace ℝ (Fin (d + 1))))), ↑((b ℓ) k)⟫ =
      ⟪f, MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ ↑((b ℓ) k)⟫ :=
    MvPolynomial.inner_sphereHarmonicProj_left ℓ f ↑((b ℓ) k)
  have h2 : MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ ↑((b ℓ) k) = ↑((b ℓ) k) :=
    MvPolynomial.sphereHarmonicProj_of_mem (b ℓ k).2
  rw [h1, h2]

theorem hasSobolev_iff_hasSphereSobolev {d : ℕ} (hd : 1 ≤ d) {σ : ℝ} (hσ : 0 ≤ σ)
    (f : Lp ℝ 2 (sphereMeasure d)) :
    HasSobolev d σ f ↔ MvPolynomial.HasSphereSobolev (Fin (d + 1)) σ f := by
  rw [hasSobolev_iff, MvPolynomial.hasSphereSobolev_iff_add_one]
  have h1 : ∀ ℓ : ℕ, sobolevWeight d σ ℓ *
      ‖MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ f‖ ^ 2 ≤
      (d : ℝ) ^ σ * 2 ^ (2 * σ) *
        (((ℓ : ℝ) ^ (2 * σ) + 1) *
          ‖MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ f‖ ^ 2) := fun ℓ ↦ by
    have hhi := (sobolevWeight_bounds hd hσ ℓ).2
    have hℓ1 : ((ℓ : ℝ) + 1) ^ (2 * σ) ≤ 2 ^ (2 * σ) * ((ℓ : ℝ) ^ (2 * σ) + 1) := by
      have hmax : (ℓ : ℝ) + 1 ≤ 2 * max (ℓ : ℝ) 1 := by
        linarith [le_max_left (ℓ : ℝ) 1, le_max_right (ℓ : ℝ) 1]
      have hpow : ((ℓ : ℝ) + 1) ^ (2 * σ) ≤ (2 * max (ℓ : ℝ) 1) ^ (2 * σ) :=
        Real.rpow_le_rpow (by positivity) hmax (by linarith)
      rw [Real.mul_rpow (by positivity) (by positivity)] at hpow
      refine hpow.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rcases le_total (ℓ : ℝ) 1 with hℓ | hℓ
      · rw [max_eq_right hℓ, Real.one_rpow]
        linarith [Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) ℓ) (2 * σ)]
      · rw [max_eq_left hℓ]; linarith
    have hmul : sobolevWeight d σ ℓ ≤ (d : ℝ) ^ σ * 2 ^ (2 * σ) * ((ℓ : ℝ) ^ (2 * σ) + 1) :=
      hhi.trans (by
        have := mul_le_mul_of_nonneg_left hℓ1 (Real.rpow_nonneg (Nat.cast_nonneg d) σ)
        linarith)
    calc sobolevWeight d σ ℓ * ‖MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ f‖ ^ 2
        ≤ ((d : ℝ) ^ σ * 2 ^ (2 * σ) * ((ℓ : ℝ) ^ (2 * σ) + 1)) *
            ‖MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ f‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hmul (sq_nonneg _)
      _ = _ := by ring
  have h2 : ∀ ℓ : ℕ, ((ℓ : ℝ) ^ (2 * σ) + 1) *
      ‖MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ f‖ ^ 2 ≤
      (2 ^ σ + 1) *
        (sobolevWeight d σ ℓ * ‖MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ f‖ ^ 2) :=
    fun ℓ ↦ by
    have hlo := (sobolevWeight_bounds hd hσ ℓ).1
    have hℓ2 : (ℓ : ℝ) ^ (2 * σ) ≤ 2 ^ σ * sobolevWeight d σ ℓ := by
      have hle : (ℓ : ℝ) ^ (2 * σ) ≤ ((ℓ : ℝ) + 1) ^ (2 * σ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg ℓ) (by linarith) (by linarith)
      have hmul : 2 ^ σ * ((1 / 2 : ℝ) ^ σ * ((ℓ : ℝ) + 1) ^ (2 * σ)) =
          ((ℓ : ℝ) + 1) ^ (2 * σ) := by
        rw [← mul_assoc, ← Real.mul_rpow (by positivity) (by positivity)]
        norm_num
      linarith [mul_le_mul_of_nonneg_left hlo (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) σ)]
    have hge1 : (1 : ℝ) ≤ sobolevWeight d σ ℓ := sobolevWeight_ge_one hd hσ ℓ
    calc ((ℓ : ℝ) ^ (2 * σ) + 1) * ‖MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ f‖ ^ 2
        ≤ (2 ^ σ * sobolevWeight d σ ℓ + sobolevWeight d σ ℓ) *
            ‖MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ f‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      _ = (2 ^ σ + 1) *
            (sobolevWeight d σ ℓ * ‖MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ f‖ ^ 2) := by
          ring
  constructor
  · intro hf
    exact Summable.of_nonneg_of_le (fun ℓ ↦ mul_nonneg (by positivity) (sq_nonneg _)) h2
      (hf.mul_left _)
  · intro hf
    exact Summable.of_nonneg_of_le (fun ℓ ↦ mul_nonneg (sobolevWeight_nonneg hd σ ℓ) (sq_nonneg _))
      h1 (hf.mul_left _)

theorem HasSobolev.zero (d : ℕ) (σ : ℝ) : HasSobolev d σ (0 : Lp ℝ 2 (sphereMeasure d)) := by
  simp [hasSobolev_iff]

theorem HasSobolev.add {d : ℕ} (hd : 1 ≤ d) {σ : ℝ} {f g : Lp ℝ 2 (sphereMeasure d)}
    (hf : HasSobolev d σ f) (hg : HasSobolev d σ g) : HasSobolev d σ (f + g) := by
  refine Summable.of_nonneg_of_le (fun ℓ ↦ mul_nonneg (sobolevWeight_nonneg hd σ ℓ) (sq_nonneg _))
    (fun ℓ ↦ ?_) ((hf.mul_left 2).add (hg.mul_left 2))
  have h1 : ‖MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ (f + g)‖ ≤
      ‖MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ f‖ +
        ‖MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ g‖ := by
    rw [map_add]; exact norm_add_le _ _
  have h2 : ‖MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ (f + g)‖ ^ 2 ≤
      2 * ‖MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ f‖ ^ 2 +
        2 * ‖MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ g‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
      (by nlinarith [sq_nonneg (‖MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ f‖ -
        ‖MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ g‖)])
  calc sobolevWeight d σ ℓ * ‖MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ (f + g)‖ ^ 2
      ≤ sobolevWeight d σ ℓ * (2 * ‖MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ f‖ ^ 2 +
          2 * ‖MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ g‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (sobolevWeight_nonneg hd σ ℓ)
    _ = 2 * (sobolevWeight d σ ℓ * ‖MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ f‖ ^ 2) +
          2 * (sobolevWeight d σ ℓ * ‖MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ g‖ ^ 2) := by
        ring

theorem HasSobolev.smul {d : ℕ} {σ : ℝ} (c : ℝ) {f : Lp ℝ 2 (sphereMeasure d)}
    (hf : HasSobolev d σ f) : HasSobolev d σ (c • f) := by
  refine (hf.mul_left (c ^ 2)).congr fun ℓ ↦ ?_
  rw [map_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring

theorem HasSobolev.neg {d : ℕ} {σ : ℝ} {f : Lp ℝ 2 (sphereMeasure d)}
    (hf : HasSobolev d σ f) : HasSobolev d σ (-f) := by
  simpa [hasSobolev_iff, map_neg, norm_neg] using hf

theorem HasSobolev.sub {d : ℕ} (hd : 1 ≤ d) {σ : ℝ} {f g : Lp ℝ 2 (sphereMeasure d)}
    (hf : HasSobolev d σ f) (hg : HasSobolev d σ g) : HasSobolev d σ (f - g) :=
  sub_eq_add_neg f g ▸ hf.add hd hg.neg

/-- Subspace `H^σ(𝕊^d) ⊆ L²(𝕊^d)` for `d ≥ 1`. -/
def sobolevSubmodule {d : ℕ} (hd : 1 ≤ d) (σ : ℝ) :
    Submodule ℝ (Lp ℝ 2 (sphereMeasure d)) where
  carrier := {f | HasSobolev d σ f}
  zero_mem' := HasSobolev.zero d σ
  add_mem' := HasSobolev.add hd
  smul_mem' c _ hf := hf.smul c

@[simp]
theorem mem_sobolevSubmodule_iff {d : ℕ} (hd : 1 ≤ d) {σ : ℝ}
    {f : Lp ℝ 2 (sphereMeasure d)} : f ∈ sobolevSubmodule hd σ ↔ HasSobolev d σ f := Iff.rfl

theorem hasSobolev_of_mem_poly {d : ℕ} (_hd : 1 ≤ d) (σ : ℝ) {n : ℕ} {p : C(Sphere d, ℝ)}
    (hp : p ∈ spherePolySubmodule d n) :
    HasSobolev d σ (ContinuousMap.toLp 2 (sphereMeasure d) ℝ p) := by
  rw [hasSobolev_iff]
  refine summable_of_ne_finset_zero (s := Finset.range (n + 1)) fun ℓ hℓ ↦ ?_
  have hgt : n < ℓ := by rw [Finset.mem_range, not_lt] at hℓ; omega
  have hmem : ContinuousMap.toLp 2 (sphereMeasure d) ℝ p ∈ spherePolyLpSubmodule d n := by
    rw [spherePolyLpSubmodule_eq_map]; exact Submodule.mem_map_of_mem hp
  have hzero : MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ
      (ContinuousMap.toLp 2 (sphereMeasure d) ℝ p) = 0 := by
    let W : Submodule ℝ (Lp ℝ 2 (sphereMeasure d)) :=
      { carrier := {u | MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ u = 0}
        zero_mem' := by simp
        add_mem' := fun {u v} hu hv ↦ by
          change MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ (u + v) = 0
          rw [map_add, hu, hv, add_zero]
        smul_mem' := fun c {u} hu ↦ by
          change MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ (c • u) = 0
          rw [map_smul, hu, smul_zero] }
    have hle : spherePolyLpSubmodule d n ≤ W := by
      rw [spherePolyLpSubmodule_def]
      refine iSup₂_le fun m hm u hu ↦ ?_
      exact MvPolynomial.sphereHarmonicProj_of_mem_of_ne (by omega) hu
    exact hle hmem
  rw [hzero, norm_zero, sq, mul_zero, mul_zero]

/-! ### 2. Inner-product, triangle inequality, and Hilbert completeness of `H^σ(𝕊^d)` -/

theorem summable_sobolevInner {d : ℕ} (hd : 1 ≤ d) {σ : ℝ} {f g : Lp ℝ 2 (sphereMeasure d)}
    (hf : HasSobolev d σ f) (hg : HasSobolev d σ g) :
    Summable fun ℓ : ℕ ↦ sobolevWeight d σ ℓ *
      ⟪MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ f,
        MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ g⟫ := by
  refine Summable.of_norm_bounded ((hf.mul_left (1 / 2)).add (hg.mul_left (1 / 2))) fun ℓ ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sobolevWeight_nonneg hd σ ℓ)]
  have hcs := abs_real_inner_le_norm
    (MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ f)
    (MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ g)
  have hsq : ‖MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ f‖ *
      ‖MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ g‖ ≤
      (1 / 2 : ℝ) * ‖MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ f‖ ^ 2 +
        (1 / 2 : ℝ) * ‖MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ g‖ ^ 2 := by
    nlinarith [sq_nonneg (‖MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ f‖ -
      ‖MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ g‖)]
  calc sobolevWeight d σ ℓ *
        |⟪MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ f,
          MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ g⟫|
      ≤ sobolevWeight d σ ℓ *
          ((1 / 2 : ℝ) * ‖MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ f‖ ^ 2 +
            (1 / 2 : ℝ) * ‖MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ g‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hcs.trans hsq) (sobolevWeight_nonneg hd σ ℓ)
    _ = _ := by ring

theorem sobolevInner_comm (d : ℕ) (σ : ℝ) (f g : Lp ℝ 2 (sphereMeasure d)) :
    sobolevInner d σ f g = sobolevInner d σ g f := by
  simp only [sobolevInner_def]
  exact tsum_congr fun ℓ ↦ by rw [real_inner_comm]

theorem sobolevInner_add_left {d : ℕ} (hd : 1 ≤ d) {σ : ℝ}
    {f₁ f₂ g : Lp ℝ 2 (sphereMeasure d)} (hf₁ : HasSobolev d σ f₁)
    (hf₂ : HasSobolev d σ f₂) (hg : HasSobolev d σ g) :
    sobolevInner d σ (f₁ + f₂) g = sobolevInner d σ f₁ g + sobolevInner d σ f₂ g := by
  simp only [sobolevInner_def]
  have hsum : (fun ℓ : ℕ ↦ sobolevWeight d σ ℓ *
      ⟪MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ (f₁ + f₂),
        MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ g⟫) =
      fun ℓ : ℕ ↦ sobolevWeight d σ ℓ *
        ⟪MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ f₁,
          MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ g⟫ +
        sobolevWeight d σ ℓ *
        ⟪MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ f₂,
          MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ g⟫ := by
    funext ℓ; rw [map_add, inner_add_left, mul_add]
  rw [hsum]
  exact Summable.tsum_add (summable_sobolevInner hd hf₁ hg) (summable_sobolevInner hd hf₂ hg)

theorem sobolevInner_smul_left (d : ℕ) (σ c : ℝ) (f g : Lp ℝ 2 (sphereMeasure d)) :
    sobolevInner d σ (c • f) g = c * sobolevInner d σ f g := by
  simp only [sobolevInner_def]
  have hsum : (fun ℓ : ℕ ↦ sobolevWeight d σ ℓ *
      ⟪MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ (c • f),
        MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ g⟫) =
      fun ℓ : ℕ ↦ c * (sobolevWeight d σ ℓ *
        ⟪MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ f,
          MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ g⟫) := by
    funext ℓ; rw [map_smul, inner_smul_left, starRingEnd_apply, star_trivial]; ring
  rw [hsum, tsum_mul_left]

theorem sobolevNorm_smul (d : ℕ) (σ c : ℝ) (f : Lp ℝ 2 (sphereMeasure d)) :
    sobolevNorm d σ (c • f) = |c| * sobolevNorm d σ f := by
  rw [sobolevNorm_def, sobolevNormSq_def]
  have hterm : (fun ℓ : ℕ ↦ sobolevWeight d σ ℓ *
      ‖MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ (c • f)‖ ^ 2) =
      fun ℓ : ℕ ↦ c ^ 2 * (sobolevWeight d σ ℓ *
        ‖MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ f‖ ^ 2) := by
    funext ℓ; rw [map_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  rw [hterm, tsum_mul_left, ← sobolevNormSq_def, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq_eq_abs, ← sobolevNorm_def]

theorem sobolevNorm_add_le {d : ℕ} (hd : 1 ≤ d) {σ : ℝ} {f g : Lp ℝ 2 (sphereMeasure d)}
    (hf : HasSobolev d σ f) (hg : HasSobolev d σ g) :
    sobolevNorm d σ (f + g) ≤ sobolevNorm d σ f + sobolevNorm d σ g := by
  let w (ℓ : ℕ) := sobolevWeight d σ ℓ
  let a (ℓ : ℕ) := Real.sqrt (w ℓ) * ‖MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ f‖
  let b (ℓ : ℕ) := Real.sqrt (w ℓ) * ‖MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ g‖
  have hw_nn (ℓ : ℕ) : 0 ≤ w ℓ := sobolevWeight_nonneg hd σ ℓ
  have hrange (N : ℕ) :
      ∑ ℓ ∈ Finset.range N, w ℓ * ‖MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ (f + g)‖ ^ 2 ≤
        (sobolevNorm d σ f + sobolevNorm d σ g) ^ 2 := by
    have hpt (ℓ : ℕ) : w ℓ * ‖MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ (f + g)‖ ^ 2 ≤
        (a ℓ + b ℓ) ^ 2 := by
      rw [← Real.sq_sqrt (hw_nn ℓ), ← mul_pow]
      refine pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) ?_ 2
      rw [map_add, ← mul_add]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.sqrt_nonneg _)
    have ha_le : ∑ ℓ ∈ Finset.range N, a ℓ ^ 2 ≤ sobolevNorm d σ f ^ 2 := by
      rw [sobolevNorm_def, Real.sq_sqrt (sobolevNormSq_nonneg hd σ f)]
      have ha_sq (ℓ : ℕ) :
          a ℓ ^ 2 = w ℓ * ‖MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ f‖ ^ 2 := by
        dsimp [a]; rw [mul_pow, Real.sq_sqrt (hw_nn ℓ)]
      simp_rw [ha_sq]
      exact hf.sum_le_tsum (Finset.range N) fun ℓ _ ↦ mul_nonneg (hw_nn ℓ) (sq_nonneg _)
    have hb_le : ∑ ℓ ∈ Finset.range N, b ℓ ^ 2 ≤ sobolevNorm d σ g ^ 2 := by
      rw [sobolevNorm_def, Real.sq_sqrt (sobolevNormSq_nonneg hd σ g)]
      have hb_sq (ℓ : ℕ) :
          b ℓ ^ 2 = w ℓ * ‖MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ g‖ ^ 2 := by
        dsimp [b]; rw [mul_pow, Real.sq_sqrt (hw_nn ℓ)]
      simp_rw [hb_sq]
      exact hg.sum_le_tsum (Finset.range N) fun ℓ _ ↦ mul_nonneg (hw_nn ℓ) (sq_nonneg _)
    have hcs : ∑ ℓ ∈ Finset.range N, a ℓ * b ℓ ≤ sobolevNorm d σ f * sobolevNorm d σ g := by
      have hprod : (∑ ℓ ∈ Finset.range N, a ℓ * b ℓ) ^ 2 ≤
          (sobolevNorm d σ f * sobolevNorm d σ g) ^ 2 := by
        rw [mul_pow]
        exact (Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N) a b).trans
          (mul_le_mul ha_le hb_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            (sq_nonneg (sobolevNorm d σ f)))
      exact (Real.le_sqrt_of_sq_le hprod).trans_eq
        (Real.sqrt_sq (mul_nonneg (sobolevNorm_nonneg d σ f) (sobolevNorm_nonneg d σ g)))
    calc ∑ ℓ ∈ Finset.range N, w ℓ * ‖MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ (f + g)‖ ^ 2
        ≤ ∑ ℓ ∈ Finset.range N, (a ℓ + b ℓ) ^ 2 := Finset.sum_le_sum fun ℓ _ ↦ hpt ℓ
      _ = ∑ ℓ ∈ Finset.range N, a ℓ ^ 2 + 2 * ∑ ℓ ∈ Finset.range N, a ℓ * b ℓ +
            ∑ ℓ ∈ Finset.range N, b ℓ ^ 2 := by
          simp_rw [add_sq, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ (sobolevNorm d σ f + sobolevNorm d σ g) ^ 2 := by linarith
  have htsum := Real.tsum_le_of_sum_range_le
    (fun ℓ ↦ mul_nonneg (hw_nn ℓ) (sq_nonneg _)) hrange
  rw [sobolevNorm_def]
  exact Real.sqrt_le_iff.mpr
    ⟨add_nonneg (sobolevNorm_nonneg d σ f) (sobolevNorm_nonneg d σ g), htsum⟩

theorem abs_sobolevInner_le {d : ℕ} (hd : 1 ≤ d) {σ : ℝ} {f g : Lp ℝ 2 (sphereMeasure d)}
    (hf : HasSobolev d σ f) (hg : HasSobolev d σ g) :
    |sobolevInner d σ f g| ≤ sobolevNorm d σ f * sobolevNorm d σ g := by
  have hq (t : ℝ) :
      0 ≤ t ^ 2 * sobolevNormSq d σ f + 2 * t * sobolevInner d σ f g + sobolevNormSq d σ g := by
    have hnonneg := sobolevNormSq_nonneg hd σ (t • f + g)
    have hsq : sobolevNormSq d σ (t • f + g) =
        t ^ 2 * sobolevNormSq d σ f + 2 * t * sobolevInner d σ f g + sobolevNormSq d σ g := by
      rw [← sobolevInner_self_eq_sobolevNormSq,
        sobolevInner_add_left hd (hf.smul t) hg ((hf.smul t).add hd hg),
        sobolevInner_comm d σ (t • f) (t • f + g),
        sobolevInner_add_left hd (hf.smul t) hg (hf.smul t),
        sobolevInner_comm d σ g (t • f + g),
        sobolevInner_add_left hd (hf.smul t) hg hg,
        sobolevInner_smul_left, sobolevInner_comm d σ f (t • f), sobolevInner_smul_left,
        sobolevInner_comm d σ g (t • f), sobolevInner_smul_left,
        sobolevInner_self_eq_sobolevNormSq, sobolevInner_self_eq_sobolevNormSq]
      ring
    linarith
  have hmul : (sobolevInner d σ f g) ^ 2 ≤ sobolevNormSq d σ f * sobolevNormSq d σ g := by
    by_cases hf0 : sobolevNormSq d σ f = 0
    · by_contra hgt
      have hne : sobolevInner d σ f g ≠ 0 := by
        intro h0; rw [h0, sq, mul_zero, hf0, zero_mul] at hgt; exact hgt le_rfl
      have ht := hq (-(sobolevNormSq d σ g + 1) / (2 * sobolevInner d σ f g))
      rw [hf0, mul_zero, zero_add] at ht
      have hval : 2 * (-(sobolevNormSq d σ g + 1) / (2 * sobolevInner d σ f g)) *
          sobolevInner d σ f g = -(sobolevNormSq d σ g + 1) := by
        field_simp [hne]
      linarith
    · have hfpos : 0 < sobolevNormSq d σ f :=
        lt_of_le_of_ne (sobolevNormSq_nonneg hd σ f) (Ne.symm hf0)
      have ht := hq (-sobolevInner d σ f g / sobolevNormSq d σ f)
      have hmul_pos := mul_le_mul_of_nonneg_left ht hfpos.le
      have halg : sobolevNormSq d σ f *
          ((-sobolevInner d σ f g / sobolevNormSq d σ f) ^ 2 * sobolevNormSq d σ f +
            2 * (-sobolevInner d σ f g / sobolevNormSq d σ f) * sobolevInner d σ f g +
            sobolevNormSq d σ g) =
          sobolevNormSq d σ f * sobolevNormSq d σ g - (sobolevInner d σ f g) ^ 2 := by
        field_simp [hf0]; ring
      linarith
  have hsq : |sobolevInner d σ f g| ^ 2 ≤ (sobolevNorm d σ f * sobolevNorm d σ g) ^ 2 := by
    rw [sq_abs, mul_pow, sobolevNorm_def, sobolevNorm_def,
      Real.sq_sqrt (sobolevNormSq_nonneg hd σ f), Real.sq_sqrt (sobolevNormSq_nonneg hd σ g)]
    exact hmul
  exact (sq_le_sq₀ (abs_nonneg _)
    (mul_nonneg (sobolevNorm_nonneg d σ f) (sobolevNorm_nonneg d σ g))).mp hsq

theorem sobolevNorm_eq_zero_iff {d : ℕ} (hd : 1 ≤ d) {σ : ℝ} (hσ : 0 ≤ σ)
    {f : Lp ℝ 2 (sphereMeasure d)} (hf : HasSobolev d σ f) :
    sobolevNorm d σ f = 0 ↔ f = 0 := by
  refine ⟨fun h ↦ norm_eq_zero.mp (le_antisymm (h ▸ norm_le_sobolevNorm hd hσ hf)
    (norm_nonneg f)), fun h ↦ ?_⟩
  subst h; simp [sobolevNorm_def, sobolevNormSq_def]

/-- Hilbert-space completeness of `H^σ(𝕊^d)` (`main.tex:570`): every `sobolevNorm`-Cauchy
sequence in `H^σ(𝕊^d)` converges in `sobolevNorm` to a limit in `H^σ(𝕊^d)`. -/
theorem exists_limit_sobolevNorm_tendsto_zero {d : ℕ} (hd : 1 ≤ d) {σ : ℝ} (hσ : 0 ≤ σ)
    (u : ℕ → Lp ℝ 2 (sphereMeasure d)) (hu : ∀ k, HasSobolev d σ (u k))
    (hcauchy : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ k ≥ N, sobolevNorm d σ (u m - u k) < ε) :
    ∃ f : Lp ℝ 2 (sphereMeasure d), HasSobolev d σ f ∧
      Filter.Tendsto (fun k ↦ sobolevNorm d σ (u k - f)) Filter.atTop (𝓝 0) := by
  have hL2_cauchy : CauchySeq u := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := hcauchy ε hε
    refine ⟨N, fun m hm k hk ↦ ?_⟩
    rw [dist_eq_norm]
    exact (norm_le_sobolevNorm hd hσ ((hu m).sub hd (hu k))).trans_lt (hN m hm k hk)
  obtain ⟨f, hf_tend⟩ := cauchySeq_tendsto_of_complete hL2_cauchy
  have htail_bound : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N,
      (∀ K : ℕ, ∑ ℓ ∈ Finset.range K, sobolevWeight d σ ℓ *
        ‖MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ (u m - f)‖ ^ 2 ≤ ε ^ 2) := by
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy ε hε
    refine ⟨N, fun m hm K ↦ ?_⟩
    let S : ℕ → ℝ := fun k ↦ ∑ ℓ ∈ Finset.range K, sobolevWeight d σ ℓ *
      ‖MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ (u m - u k)‖ ^ 2
    have hS_tend : ∀ K₀ : ℕ, Filter.Tendsto
        (fun k ↦ ∑ ℓ ∈ Finset.range K₀, sobolevWeight d σ ℓ *
          ‖MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ (u m - u k)‖ ^ 2) Filter.atTop
        (𝓝 (∑ ℓ ∈ Finset.range K₀, sobolevWeight d σ ℓ *
          ‖MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ (u m - f)‖ ^ 2)) := by
      have hterm (ℓ : ℕ) : Filter.Tendsto (fun k ↦ sobolevWeight d σ ℓ *
          ‖MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ (u m - u k)‖ ^ 2) Filter.atTop
          (𝓝 (sobolevWeight d σ ℓ *
            ‖MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ (u m - f)‖ ^ 2)) := by
        refine Filter.Tendsto.const_mul _ ?_
        have hsub : Filter.Tendsto (fun k ↦ u m - u k) Filter.atTop (𝓝 (u m - f)) :=
          tendsto_const_nhds.sub hf_tend
        exact (((MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ).continuous.tendsto _).comp
          hsub).norm.pow 2
      intro K₀
      induction K₀ with
      | zero => simp
      | succ K₀ ih =>
        simp_rw [Finset.sum_range_succ]
        exact ih.add (hterm K₀)
    have hS_le : ∀ k ≥ N, S k ≤ ε ^ 2 := fun k hk ↦ by
      have hsumm := (hu m).sub hd (hu k)
      have htsum : S k ≤ sobolevNormSq d σ (u m - u k) :=
        hsumm.sum_le_tsum (Finset.range K) fun ℓ _ ↦
          mul_nonneg (sobolevWeight_nonneg hd σ ℓ) (sq_nonneg _)
      have hsq : sobolevNormSq d σ (u m - u k) < ε ^ 2 := by
        have hlt := hN m hm k hk
        rw [sobolevNorm_def] at hlt
        exact (Real.sqrt_lt' hε).mp hlt
      exact htsum.trans hsq.le
    exact le_of_tendsto (hS_tend K) (Filter.eventually_atTop.mpr ⟨N, hS_le⟩)
  obtain ⟨N₀, hN₀⟩ := htail_bound 1 one_pos
  have hdiff_sob : HasSobolev d σ (u N₀ - f) :=
    summable_of_sum_range_le (fun ℓ ↦ mul_nonneg (sobolevWeight_nonneg hd σ ℓ) (sq_nonneg _))
      (hN₀ N₀ le_rfl)
  have hf_sob : HasSobolev d σ f := by
    simpa [sub_sub_cancel] using (hu N₀).sub hd hdiff_sob
  refine ⟨f, hf_sob, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := htail_bound (ε / 2) (half_pos hε)
  refine ⟨N, fun m hm ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sobolevNorm_nonneg d σ _), sobolevNorm_def]
  have htsum : sobolevNormSq d σ (u m - f) ≤ (ε / 2) ^ 2 :=
    Real.tsum_le_of_sum_range_le
      (fun ℓ ↦ mul_nonneg (sobolevWeight_nonneg hd σ ℓ) (sq_nonneg _)) (hN m hm)
  exact (Real.sqrt_le_sqrt htsum).trans_lt <| by
    rw [Real.sqrt_sq (half_pos hε).le]; linarith

/-! ### 3. Equation (2.1): Best `L²` polynomial approximation error in `H^σ(𝕊^d)` -/

/-- Equation (2.1): for `d ≥ 1`, `σ ≥ 0`, `f ∈ H^σ(𝕊^d)`, and `n ≥ 1`,
`‖f - S_n f‖₂ ≤ n^{-σ} * ‖f‖_{H^σ}`. -/
theorem norm_sub_sphereProjLp_le_sobolevNorm {d : ℕ} (hd : 1 ≤ d) {σ : ℝ} (hσ : 0 ≤ σ)
    {f : Lp ℝ 2 (sphereMeasure d)} (hf : HasSobolev d σ f) {n : ℕ} (hn : 1 ≤ n) :
    ‖f - sphereProjLp d n f‖ ≤ (n : ℝ) ^ (-σ) * sobolevNorm d σ f := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have htail_sum : Summable fun k : ℕ ↦ sobolevWeight d σ (n + 1 + k) *
      ‖MvPolynomial.sphereHarmonicProj (Fin (d + 1)) (n + 1 + k) f‖ ^ 2 := by
    simpa [Nat.add_comm] using (summable_nat_add_iff (n + 1)).mpr hf
  have hpt (k : ℕ) : (n : ℝ) ^ (2 * σ) *
      ‖MvPolynomial.sphereHarmonicProj (Fin (d + 1)) (n + 1 + k) f‖ ^ 2 ≤
      sobolevWeight d σ (n + 1 + k) *
        ‖MvPolynomial.sphereHarmonicProj (Fin (d + 1)) (n + 1 + k) f‖ ^ 2 := by
    have hm1 : (n : ℝ) ^ 2 ≤ 1 + ((n + 1 + k : ℕ) : ℝ) * (((n + 1 + k : ℕ) : ℝ) + (d : ℝ) - 1) := by
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
      have hkm : (n : ℝ) ≤ ((n + 1 + k : ℕ) : ℝ) := by push_cast; linarith
      have h0 : (0 : ℝ) ≤ ((n + 1 + k : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hwt : (n : ℝ) ^ (2 * σ) ≤ sobolevWeight d σ (n + 1 + k) := by
      calc (n : ℝ) ^ (2 * σ)
          = ((n : ℝ) ^ 2) ^ σ := by
            rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_mul hn_pos.le]; ring_nf
        _ ≤ sobolevWeight d σ (n + 1 + k) := Real.rpow_le_rpow (sq_nonneg _) hm1 hσ
    exact mul_le_mul_of_nonneg_right hwt (sq_nonneg _)
  have htsum_tail : ∑' k : ℕ, sobolevWeight d σ (n + 1 + k) *
      ‖MvPolynomial.sphereHarmonicProj (Fin (d + 1)) (n + 1 + k) f‖ ^ 2 ≤ sobolevNormSq d σ f := by
    have hsplit := hf.sum_add_tsum_nat_add (n + 1)
    have hnn : 0 ≤ ∑ m ∈ Finset.range (n + 1), sobolevWeight d σ m *
        ‖MvPolynomial.sphereHarmonicProj (Fin (d + 1)) m f‖ ^ 2 :=
      Finset.sum_nonneg fun m _ ↦ mul_nonneg (sobolevWeight_nonneg hd σ m) (sq_nonneg _)
    have hcomm : ∑' k : ℕ, sobolevWeight d σ (n + 1 + k) *
          ‖MvPolynomial.sphereHarmonicProj (Fin (d + 1)) (n + 1 + k) f‖ ^ 2 =
        ∑' k : ℕ, sobolevWeight d σ (k + (n + 1)) *
          ‖MvPolynomial.sphereHarmonicProj (Fin (d + 1)) (k + (n + 1)) f‖ ^ 2 :=
      tsum_congr fun k ↦ by simp [Nat.add_comm]
    rw [hcomm, sobolevNormSq_def]; linarith
  have hmul_sq : (n : ℝ) ^ (2 * σ) * ‖f - sphereProjLp d n f‖ ^ 2 ≤ sobolevNormSq d σ f := by
    rw [sphereProjLp_def]
    calc (n : ℝ) ^ (2 * σ) * ‖f - MvPolynomial.spherePolyProj (Fin (d + 1)) n f‖ ^ 2
        = (n : ℝ) ^ (2 * σ) *
            ∑' k : ℕ, ‖MvPolynomial.sphereHarmonicProj (Fin (d + 1)) (n + 1 + k) f‖ ^ 2 := by
          rw [MvPolynomial.norm_sub_spherePolyProj_sq_eq_tsum n f]
      _ = ∑' k : ℕ, (n : ℝ) ^ (2 * σ) *
            ‖MvPolynomial.sphereHarmonicProj (Fin (d + 1)) (n + 1 + k) f‖ ^ 2 :=
          tsum_mul_left.symm
      _ ≤ ∑' k : ℕ, sobolevWeight d σ (n + 1 + k) *
            ‖MvPolynomial.sphereHarmonicProj (Fin (d + 1)) (n + 1 + k) f‖ ^ 2 :=
          ((MvPolynomial.hasSum_norm_sq_sub_spherePolyProj n f).summable.mul_left _).tsum_le_tsum
            hpt htail_sum
      _ ≤ sobolevNormSq d σ f := htsum_tail
  have hpow_pos : 0 < (n : ℝ) ^ (2 * σ) := Real.rpow_pos_of_pos hn_pos _
  have hinv_sq : ((n : ℝ) ^ (-σ)) ^ 2 = ((n : ℝ) ^ (2 * σ))⁻¹ := by
    rw [sq, ← Real.rpow_add hn_pos, show -σ + -σ = -(2 * σ) by ring, Real.rpow_neg hn_pos.le]
  have hsq_le : ‖f - sphereProjLp d n f‖ ^ 2 ≤ ((n : ℝ) ^ (-σ) * sobolevNorm d σ f) ^ 2 := by
    rw [mul_pow, hinv_sq, sobolevNorm_def, Real.sq_sqrt (sobolevNormSq_nonneg hd σ f)]
    calc ‖f - sphereProjLp d n f‖ ^ 2
        = ((n : ℝ) ^ (2 * σ))⁻¹ * ((n : ℝ) ^ (2 * σ) * ‖f - sphereProjLp d n f‖ ^ 2) := by
          field_simp [hpow_pos.ne']
      _ ≤ ((n : ℝ) ^ (2 * σ))⁻¹ * sobolevNormSq d σ f :=
          mul_le_mul_of_nonneg_left hmul_sq (inv_nonneg.mpr hpow_pos.le)
  exact (Real.le_sqrt_of_sq_le hsq_le).trans_eq
    (Real.sqrt_sq (mul_nonneg (Real.rpow_nonneg hn_pos.le _) (sobolevNorm_nonneg d σ f)))

/-! ### 4. Continuous embedding `H^σ(𝕊^d) ↪ C(𝕊^d)` and RKHS kernel (`σ > d/2`) -/

private lemma finrank_harmonic_le_pow {d : ℕ} (hd : 2 ≤ d) (ℓ : ℕ) :
    (Module.finrank ℝ (MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) ℓ) : ℝ) ≤
      ((d : ℝ) + 1) ^ d * ((ℓ : ℝ) + 1) ^ (d - 1) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hchoose_le : ∀ a b : ℕ, a.choose b ≤ a ^ b := fun a b ↦ by
    have hdesc := Nat.descFactorial_eq_factorial_mul_choose a b
    have hfac : 1 ≤ b ! := Nat.factorial_pos b
    calc a.choose b ≤ a.choose b * b ! := Nat.le_mul_of_pos_right _ hfac
      _ = b ! * a.choose b := Nat.mul_comm _ _
      _ = a.descFactorial b := hdesc.symm
      _ ≤ a ^ b := Nat.descFactorial_le_pow a b
  rcases ℓ with _ | ℓ
  · rw [finrank_harmonic_eq_choose hd 0]
    simp only [↓reduceIte, Nat.cast_zero, zero_add, one_pow, mul_one]
    exact one_le_pow₀ (by linarith)
  · rw [finrank_harmonic_eq_choose hd (ℓ + 1)]
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have hsymm : (ℓ + 1 + d - 2).choose (ℓ + 1) = (ℓ + d - 1).choose (d - 2) := by
      rw [show ℓ + 1 + d - 2 = ℓ + d - 1 by omega, ← Nat.choose_symm (by omega),
        show ℓ + d - 1 - (ℓ + 1) = d - 2 by omega]
    have hchR : ((ℓ + 1 + d - 2).choose (ℓ + 1) : ℝ) ≤
        ((d : ℝ) + 1) ^ (d - 2) * (((ℓ + 1 : ℕ) : ℝ) + 1) ^ (d - 2) := by
      rw [hsymm, ← mul_pow]
      have hnat : (ℓ + d - 1).choose (d - 2) ≤ ((d + 1) * ((ℓ + 1) + 1)) ^ (d - 2) := by
        refine (hchoose_le _ _).trans (Nat.pow_le_pow_left ?_ _)
        have hsub : ℓ + d - 1 ≤ ℓ + d := Nat.sub_le _ 1
        nlinarith
      exact_mod_cast hnat
    have hlin : (2 * ((ℓ + 1 : ℕ) : ℝ) + (d : ℝ) - 1) / ((d : ℝ) - 1) ≤
        ((d : ℝ) + 1) * (((ℓ + 1 : ℕ) : ℝ) + 1) := by
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < (d : ℝ) - 1)]
      have hℓ0 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
      have h1 : 2 * ((ℓ + 1 : ℕ) : ℝ) + (d : ℝ) - 1 ≤
          ((d : ℝ) + 1) * (((ℓ + 1 : ℕ) : ℝ) + 1) := by
        push_cast; nlinarith
      have h2 : 1 ≤ (d : ℝ) - 1 := by linarith
      exact h1.trans (le_mul_of_one_le_right (by positivity) h2)
    calc (2 * ((ℓ + 1 : ℕ) : ℝ) + (d : ℝ) - 1) *
          ((ℓ + 1 + d - 2).choose (ℓ + 1) : ℝ) / ((d : ℝ) - 1)
        = (2 * ((ℓ + 1 : ℕ) : ℝ) + (d : ℝ) - 1) / ((d : ℝ) - 1) *
            ((ℓ + 1 + d - 2).choose (ℓ + 1) : ℝ) := by ring
      _ ≤ (((d : ℝ) + 1) * (((ℓ + 1 : ℕ) : ℝ) + 1)) *
            (((d : ℝ) + 1) ^ (d - 2) * (((ℓ + 1 : ℕ) : ℝ) + 1) ^ (d - 2)) :=
          mul_le_mul hlin hchR (Nat.cast_nonneg _) (by positivity)
      _ = ((d : ℝ) + 1) ^ (d - 1) * (((ℓ + 1 : ℕ) : ℝ) + 1) ^ (d - 1) := by
          have hpow1 : ((d : ℝ) + 1) * ((d : ℝ) + 1) ^ (d - 2) = ((d : ℝ) + 1) ^ (d - 1) := by
            rw [← pow_succ', show d - 2 + 1 = d - 1 by omega]
          have hpow2 : (((ℓ + 1 : ℕ) : ℝ) + 1) * (((ℓ + 1 : ℕ) : ℝ) + 1) ^ (d - 2) =
              (((ℓ + 1 : ℕ) : ℝ) + 1) ^ (d - 1) := by
            rw [← pow_succ', show d - 2 + 1 = d - 1 by omega]
          calc (((d : ℝ) + 1) * (((ℓ + 1 : ℕ) : ℝ) + 1)) *
                (((d : ℝ) + 1) ^ (d - 2) * (((ℓ + 1 : ℕ) : ℝ) + 1) ^ (d - 2))
              = (((d : ℝ) + 1) * ((d : ℝ) + 1) ^ (d - 2)) *
                  ((((ℓ + 1 : ℕ) : ℝ) + 1) * (((ℓ + 1 : ℕ) : ℝ) + 1) ^ (d - 2)) := by ring
            _ = ((d : ℝ) + 1) ^ (d - 1) * (((ℓ + 1 : ℕ) : ℝ) + 1) ^ (d - 1) := by
                  rw [hpow1, hpow2]
      _ ≤ ((d : ℝ) + 1) ^ d * (((ℓ + 1 : ℕ) : ℝ) + 1) ^ (d - 1) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact pow_le_pow_right₀ (by linarith) (by omega : d - 1 ≤ d)

theorem summable_finrank_harmonic_mul_inv_sobolevWeight {d : ℕ} (hd : 2 ≤ d)
    {σ : ℝ} (hσ : (d : ℝ) / 2 < σ) :
    Summable fun ℓ : ℕ ↦
      (Module.finrank ℝ (MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) ℓ) : ℝ) /
        sobolevWeight d σ ℓ := by
  have hd1 : 1 ≤ d := by omega
  have hσ0 : 0 ≤ σ := by linarith [(show (0 : ℝ) ≤ d from Nat.cast_nonneg d)]
  let C : ℝ := ((d : ℝ) + 1) ^ d * 2 ^ σ
  have hp_gt : 1 < 2 * σ + 1 - (d : ℝ) := by linarith
  have hbase : Summable fun ℓ : ℕ ↦ C * ((((ℓ + 1 : ℕ) : ℝ) ^ (2 * σ + 1 - (d : ℝ)))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr hp_gt).comp_injective Nat.succ_injective |>.mul_left C
  refine Summable.of_nonneg_of_le (fun ℓ ↦ div_nonneg (Nat.cast_nonneg _)
    (sobolevWeight_nonneg hd1 σ ℓ)) (fun ℓ ↦ ?_) hbase
  have hwt := (sobolevWeight_bounds hd1 hσ0 ℓ).1
  have hdim := finrank_harmonic_le_pow hd ℓ
  have hℓ1 : (0 : ℝ) < (ℓ : ℝ) + 1 := by positivity
  have hlo : 0 < (1 / 2 : ℝ) ^ σ * ((ℓ : ℝ) + 1) ^ (2 * σ) := by positivity
  rw [div_le_iff₀ (sobolevWeight_pos hd1 σ ℓ)]
  calc (Module.finrank ℝ (MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) ℓ) : ℝ)
      ≤ ((d : ℝ) + 1) ^ d * ((ℓ : ℝ) + 1) ^ (d - 1) := hdim
    _ = C * (((ℓ + 1 : ℕ) : ℝ) ^ (2 * σ + 1 - (d : ℝ)))⁻¹ *
          ((1 / 2 : ℝ) ^ σ * ((ℓ : ℝ) + 1) ^ (2 * σ)) := by
        dsimp only [C]
        have h2 : 2 ^ σ * (1 / 2 : ℝ) ^ σ = 1 := by
          rw [← Real.mul_rpow (by positivity) (by positivity)]; norm_num
        have hpow : (((ℓ : ℝ) + 1) ^ (2 * σ + 1 - (d : ℝ)))⁻¹ * ((ℓ : ℝ) + 1) ^ (2 * σ) =
            ((ℓ : ℝ) + 1) ^ (d - 1) := by
          rw [← Real.rpow_neg hℓ1.le, ← Real.rpow_add hℓ1,
            show -(2 * σ + 1 - (d : ℝ)) + 2 * σ = ((d - 1 : ℕ) : ℝ) by
              rw [Nat.cast_sub hd1]; push_cast; ring, Real.rpow_natCast]
        push_cast
        calc ((d : ℝ) + 1) ^ d * ((ℓ : ℝ) + 1) ^ (d - 1)
            = ((d : ℝ) + 1) ^ d * 1 * ((ℓ : ℝ) + 1) ^ (d - 1) := by ring
          _ = ((d : ℝ) + 1) ^ d * (2 ^ σ * (1 / 2 : ℝ) ^ σ) *
                ((((ℓ : ℝ) + 1) ^ (2 * σ + 1 - (d : ℝ)))⁻¹ * ((ℓ : ℝ) + 1) ^ (2 * σ)) := by
              rw [h2, hpow]
          _ = _ := by ring
    _ ≤ C * ((((ℓ + 1 : ℕ) : ℝ) ^ (2 * σ + 1 - (d : ℝ)))⁻¹) * sobolevWeight d σ ℓ :=
        mul_le_mul_of_nonneg_left hwt (by positivity)

/-- Continuous representative of the degree-`ℓ` harmonic projection `P_ℓ f`. -/
def sphereHarmonicProjCont (d ℓ : ℕ) (f : Lp ℝ 2 (sphereMeasure d)) : C(Sphere d, ℝ) :=
  ((MvPolynomial.sphericalHarmonicEquivLp ℓ).symm
    ⟨MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ f,
      MvPolynomial.sphereHarmonicProj_apply_mem ℓ f⟩ : C(Sphere d, ℝ))

theorem sphereHarmonicProjCont_def (d ℓ : ℕ) (f : Lp ℝ 2 (sphereMeasure d)) :
    sphereHarmonicProjCont d ℓ f =
      ((MvPolynomial.sphericalHarmonicEquivLp ℓ).symm
        ⟨MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ f,
          MvPolynomial.sphereHarmonicProj_apply_mem ℓ f⟩ : C(Sphere d, ℝ)) := (rfl)

theorem sphereHarmonicProjCont_mem (d ℓ : ℕ) (f : Lp ℝ 2 (sphereMeasure d)) :
    sphereHarmonicProjCont d ℓ f ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) ℓ :=
  ((MvPolynomial.sphericalHarmonicEquivLp ℓ).symm
    ⟨MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ f,
      MvPolynomial.sphereHarmonicProj_apply_mem ℓ f⟩).2

@[simp]
theorem toLp_sphereHarmonicProjCont (d ℓ : ℕ) (f : Lp ℝ 2 (sphereMeasure d)) :
    ContinuousMap.toLp 2 (sphereMeasure d) ℝ (sphereHarmonicProjCont d ℓ f) =
      MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ f := by
  let Y := (MvPolynomial.sphericalHarmonicEquivLp ℓ).symm
    ⟨MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ f,
      MvPolynomial.sphereHarmonicProj_apply_mem ℓ f⟩
  change ContinuousMap.toLp 2 (sphereMeasure d) ℝ (Y : C(Sphere d, ℝ)) = _
  rw [← MvPolynomial.coe_sphericalHarmonicEquivLp_apply, LinearEquiv.apply_symm_apply]

theorem sphereHarmonicProjCont_add (d ℓ : ℕ) (f g : Lp ℝ 2 (sphereMeasure d)) :
    sphereHarmonicProjCont d ℓ (f + g) =
      sphereHarmonicProjCont d ℓ f + sphereHarmonicProjCont d ℓ g := by
  apply ContinuousMap.toLp_injective (p := 2) (𝕜 := ℝ) (sphereMeasure d)
  simp [map_add]

theorem sphereHarmonicProjCont_smul (d ℓ : ℕ) (c : ℝ) (f : Lp ℝ 2 (sphereMeasure d)) :
    sphereHarmonicProjCont d ℓ (c • f) = c • sphereHarmonicProjCont d ℓ f := by
  apply ContinuousMap.toLp_injective (p := 2) (𝕜 := ℝ) (sphereMeasure d)
  simp [map_smul]

theorem norm_sphereHarmonicProjCont_le (d ℓ : ℕ) (f : Lp ℝ 2 (sphereMeasure d)) :
    ‖sphereHarmonicProjCont d ℓ f‖ ≤
      Real.sqrt (Module.finrank ℝ (MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) ℓ)) *
        ‖MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ f‖ := by
  have h := MvPolynomial.norm_le_sqrt_finrank_mul_norm_toLp ℓ
    ⟨sphereHarmonicProjCont d ℓ f, sphereHarmonicProjCont_mem d ℓ f⟩
  simpa [MvPolynomial.finrank_sphericalHarmonicSubmodule, toLp_sphereHarmonicProjCont] using h

/-- Embedding constant `‖f‖_∞ ≤ sobolevEmbeddingConst d σ * ‖f‖_{H^σ}` for `σ > d/2`. -/
def sobolevEmbeddingConst (d : ℕ) (σ : ℝ) : ℝ :=
  Real.sqrt (∑' ℓ : ℕ,
    (Module.finrank ℝ (MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) ℓ) : ℝ) /
      sobolevWeight d σ ℓ)

theorem sobolevEmbeddingConst_pos {d : ℕ} (hd : 2 ≤ d) {σ : ℝ} (hσ : (d : ℝ) / 2 < σ) :
    0 < sobolevEmbeddingConst d σ := by
  have hsumm := summable_finrank_harmonic_mul_inv_sobolevWeight hd hσ
  have h0 : (0 : ℝ) <
      (Module.finrank ℝ (MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) 0) : ℝ) /
        sobolevWeight d σ 0 := by
    rw [sobolevWeight_zero, div_one, MvPolynomial.finrank_sphericalHarmonicSubmodule,
      MvPolynomial.finrank_harmonicSubmodule_of_le_one (by omega), Nat.multichoose_zero_right]
    norm_num
  have hpos : 0 < ∑' ℓ : ℕ,
      (Module.finrank ℝ (MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) ℓ) : ℝ) /
        sobolevWeight d σ ℓ :=
    lt_of_lt_of_le h0 (hsumm.le_tsum 0 fun ℓ _ ↦
      div_nonneg (Nat.cast_nonneg _) (sobolevWeight_nonneg (by omega) σ ℓ))
  exact Real.sqrt_pos.mpr hpos

theorem summable_norm_sphereHarmonicProjCont {d : ℕ} (hd : 2 ≤ d) {σ : ℝ}
    (hσ : (d : ℝ) / 2 < σ) {f : Lp ℝ 2 (sphereMeasure d)} (hf : HasSobolev d σ f) :
    Summable (fun ℓ : ℕ ↦ ‖sphereHarmonicProjCont d ℓ f‖) ∧
      ∑' ℓ : ℕ, ‖sphereHarmonicProjCont d ℓ f‖ ≤ sobolevEmbeddingConst d σ * sobolevNorm d σ f := by
  have hd1 : 1 ≤ d := by omega
  let a (ℓ : ℕ) := Real.sqrt
    ((Module.finrank ℝ (MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) ℓ) : ℝ) /
      sobolevWeight d σ ℓ)
  let b (ℓ : ℕ) := Real.sqrt (sobolevWeight d σ ℓ *
    ‖MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ f‖ ^ 2)
  have ha_sq (ℓ : ℕ) : a ℓ ^ 2 =
      (Module.finrank ℝ (MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) ℓ) : ℝ) /
        sobolevWeight d σ ℓ :=
    Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) (sobolevWeight_nonneg hd1 σ ℓ))
  have hb_sq (ℓ : ℕ) : b ℓ ^ 2 =
      sobolevWeight d σ ℓ * ‖MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ f‖ ^ 2 :=
    Real.sq_sqrt (mul_nonneg (sobolevWeight_nonneg hd1 σ ℓ) (sq_nonneg _))
  have hnorm_le (ℓ : ℕ) : ‖sphereHarmonicProjCont d ℓ f‖ ≤ a ℓ * b ℓ := by
    refine (norm_sphereHarmonicProjCont_le d ℓ f).trans_eq ?_
    have hwt := sobolevWeight_pos hd1 σ ℓ
    dsimp only [a, b]
    rw [Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_mul hwt.le,
      Real.sqrt_sq (norm_nonneg _)]
    field_simp [(Real.sqrt_pos.mpr hwt).ne']
  have hab_le (ℓ : ℕ) : a ℓ * b ℓ ≤ (1 / 2 : ℝ) * a ℓ ^ 2 + (1 / 2 : ℝ) * b ℓ ^ 2 := by
    nlinarith [sq_nonneg (a ℓ - b ℓ)]
  have ha_sum := summable_finrank_harmonic_mul_inv_sobolevWeight hd hσ
  have hmaj : Summable fun ℓ : ℕ ↦ (1 / 2 : ℝ) * a ℓ ^ 2 + (1 / 2 : ℝ) * b ℓ ^ 2 := by
    simp_rw [ha_sq, hb_sq]
    exact (ha_sum.mul_left _).add (hf.mul_left _)
  have hab_sum : Summable fun ℓ : ℕ ↦ a ℓ * b ℓ :=
    Summable.of_nonneg_of_le (fun ℓ ↦ mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      hab_le hmaj
  have hsum : Summable fun ℓ : ℕ ↦ ‖sphereHarmonicProjCont d ℓ f‖ :=
    Summable.of_nonneg_of_le (fun ℓ ↦ norm_nonneg _) hnorm_le hab_sum
  have hN (N : ℕ) : ∑ ℓ ∈ Finset.range N, ‖sphereHarmonicProjCont d ℓ f‖ ≤
      sobolevEmbeddingConst d σ * sobolevNorm d σ f := by
    have hcs : (∑ ℓ ∈ Finset.range N, a ℓ * b ℓ) ^ 2 ≤
        (∑ ℓ ∈ Finset.range N, a ℓ ^ 2) * ∑ ℓ ∈ Finset.range N, b ℓ ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N) a b
    have hA : ∑ ℓ ∈ Finset.range N, a ℓ ^ 2 ≤ sobolevEmbeddingConst d σ ^ 2 := by
      rw [sobolevEmbeddingConst, Real.sq_sqrt (tsum_nonneg fun ℓ ↦
        div_nonneg (Nat.cast_nonneg _) (sobolevWeight_nonneg hd1 σ ℓ))]
      simp_rw [ha_sq]
      exact ha_sum.sum_le_tsum (Finset.range N) fun ℓ _ ↦
        div_nonneg (Nat.cast_nonneg _) (sobolevWeight_nonneg hd1 σ ℓ)
    have hB : ∑ ℓ ∈ Finset.range N, b ℓ ^ 2 ≤ sobolevNorm d σ f ^ 2 := by
      rw [sobolevNorm_def, Real.sq_sqrt (sobolevNormSq_nonneg hd1 σ f)]
      simp_rw [hb_sq]
      exact hf.sum_le_tsum (Finset.range N) fun ℓ _ ↦
        mul_nonneg (sobolevWeight_nonneg hd1 σ ℓ) (sq_nonneg _)
    have hsq : (∑ ℓ ∈ Finset.range N, a ℓ * b ℓ) ^ 2 ≤
        (sobolevEmbeddingConst d σ * sobolevNorm d σ f) ^ 2 := by
      rw [mul_pow]
      exact hcs.trans (mul_le_mul hA hB (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (sq_nonneg _))
    refine (Finset.sum_le_sum fun ℓ _ ↦ hnorm_le ℓ).trans ?_
    exact (Real.le_sqrt_of_sq_le hsq).trans_eq
      (Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (sobolevNorm_nonneg d σ f)))
  exact ⟨hsum, Real.tsum_le_of_sum_range_le (fun ℓ ↦ norm_nonneg _) hN⟩

/-- Canonical continuous representative of `f ∈ H^σ(𝕊^d)` (`σ > d/2`) by uniform summation of
its spherical harmonic series (`main.tex:581-583`). -/
def sobolevToCont (d : ℕ) (_σ : ℝ) (f : Lp ℝ 2 (sphereMeasure d)) : C(Sphere d, ℝ) :=
  ∑' ℓ : ℕ, sphereHarmonicProjCont d ℓ f

theorem sobolevToCont_def (d : ℕ) (σ : ℝ) (f : Lp ℝ 2 (sphereMeasure d)) :
    sobolevToCont d σ f = ∑' ℓ : ℕ, sphereHarmonicProjCont d ℓ f := (rfl)

theorem hasSum_sobolevToCont {d : ℕ} (hd : 2 ≤ d) {σ : ℝ} (hσ : (d : ℝ) / 2 < σ)
    {f : Lp ℝ 2 (sphereMeasure d)} (hf : HasSobolev d σ f) :
    HasSum (fun ℓ : ℕ ↦ sphereHarmonicProjCont d ℓ f) (sobolevToCont d σ f) :=
  ((summable_norm_sphereHarmonicProjCont hd hσ hf).1.of_norm).hasSum

theorem norm_sobolevToCont_le {d : ℕ} (hd : 2 ≤ d) {σ : ℝ} (hσ : (d : ℝ) / 2 < σ)
    {f : Lp ℝ 2 (sphereMeasure d)} (hf : HasSobolev d σ f) :
    ‖sobolevToCont d σ f‖ ≤ sobolevEmbeddingConst d σ * sobolevNorm d σ f := by
  obtain ⟨hsum, hbd⟩ := summable_norm_sphereHarmonicProjCont hd hσ hf
  exact (norm_tsum_le_tsum_norm hsum).trans hbd

theorem toLp_sobolevToCont_eq {d : ℕ} (hd : 2 ≤ d) {σ : ℝ} (hσ : (d : ℝ) / 2 < σ)
    {f : Lp ℝ 2 (sphereMeasure d)} (hf : HasSobolev d σ f) :
    ContinuousMap.toLp 2 (sphereMeasure d) ℝ (sobolevToCont d σ f) = f := by
  have hhas : HasSum (fun ℓ : ℕ ↦ ContinuousMap.toLp 2 (sphereMeasure d) ℝ
      (sphereHarmonicProjCont d ℓ f))
      (ContinuousMap.toLp 2 (sphereMeasure d) ℝ (sobolevToCont d σ f)) :=
    (hasSum_sobolevToCont hd hσ hf).map (ContinuousMap.toLp 2 (sphereMeasure d) ℝ)
      (ContinuousMap.toLp 2 (sphereMeasure d) ℝ).continuous
  simp_rw [toLp_sphereHarmonicProjCont] at hhas
  exact hhas.unique (MvPolynomial.hasSum_sphereHarmonicProj f)

theorem sobolevToCont_of_mem_poly {d n : ℕ} (hd : 2 ≤ d) {σ : ℝ} (hσ : (d : ℝ) / 2 < σ)
    {p : C(Sphere d, ℝ)} (hp : p ∈ spherePolySubmodule d n) :
    sobolevToCont d σ (ContinuousMap.toLp 2 (sphereMeasure d) ℝ p) = p :=
  ContinuousMap.toLp_injective (p := 2) (𝕜 := ℝ) (sphereMeasure d)
    (toLp_sobolevToCont_eq hd hσ (hasSobolev_of_mem_poly (by omega) σ hp))

theorem sobolevToCont_zero (d : ℕ) (σ : ℝ) : sobolevToCont d σ 0 = 0 := by
  have h : ∀ ℓ : ℕ, sphereHarmonicProjCont d ℓ (0 : Lp ℝ 2 (sphereMeasure d)) = 0 := fun ℓ ↦ by
    apply ContinuousMap.toLp_injective (p := 2) (𝕜 := ℝ) (sphereMeasure d)
    simp
  simp_rw [sobolevToCont_def, h, tsum_zero]

theorem sobolevToCont_add {d : ℕ} (hd : 2 ≤ d) {σ : ℝ} (hσ : (d : ℝ) / 2 < σ)
    {f g : Lp ℝ 2 (sphereMeasure d)} (hf : HasSobolev d σ f) (hg : HasSobolev d σ g) :
    sobolevToCont d σ (f + g) = sobolevToCont d σ f + sobolevToCont d σ g := by
  apply ContinuousMap.toLp_injective (p := 2) (𝕜 := ℝ) (sphereMeasure d)
  rw [map_add, toLp_sobolevToCont_eq hd hσ (hf.add (by omega) hg),
    toLp_sobolevToCont_eq hd hσ hf, toLp_sobolevToCont_eq hd hσ hg]

theorem sobolevToCont_smul {d : ℕ} (hd : 2 ≤ d) {σ : ℝ} (hσ : (d : ℝ) / 2 < σ)
    (c : ℝ) {f : Lp ℝ 2 (sphereMeasure d)} (hf : HasSobolev d σ f) :
    sobolevToCont d σ (c • f) = c • sobolevToCont d σ f := by
  apply ContinuousMap.toLp_injective (p := 2) (𝕜 := ℝ) (sphereMeasure d)
  rw [map_smul, toLp_sobolevToCont_eq hd hσ (hf.smul c), toLp_sobolevToCont_eq hd hσ hf]

/-- Reproducing kernel `K_σ(x, y)` of `H^σ(𝕊^d)` for `σ > d/2` (`main.tex:583-585`). -/
def sobolevRKHSKernel (d : ℕ) (σ : ℝ) (x y : Sphere d) : ℝ :=
  ∑' ℓ : ℕ, (sobolevWeight d σ ℓ)⁻¹ * (MvPolynomial.zonalHarmonic ℓ x : C(Sphere d, ℝ)) y

theorem sobolevRKHSKernel_def (d : ℕ) (σ : ℝ) (x y : Sphere d) :
    sobolevRKHSKernel d σ x y =
      ∑' ℓ : ℕ, (sobolevWeight d σ ℓ)⁻¹ *
        (MvPolynomial.zonalHarmonic ℓ x : C(Sphere d, ℝ)) y := (rfl)

theorem sobolevRKHSKernel_symm (d : ℕ) (σ : ℝ) (x y : Sphere d) :
    sobolevRKHSKernel d σ x y = sobolevRKHSKernel d σ y x := by
  simp only [sobolevRKHSKernel_def]
  exact tsum_congr fun ℓ ↦ by rw [MvPolynomial.zonalHarmonic_symm ℓ x y]

/-- Continuous section `K_σ(x, ·) : C(𝕊^d, ℝ)` for fixed `x : Sphere d`. -/
def sobolevRKHSKernelCont (d : ℕ) (σ : ℝ) (x : Sphere d) : C(Sphere d, ℝ) :=
  ∑' ℓ : ℕ, (sobolevWeight d σ ℓ)⁻¹ • (MvPolynomial.zonalHarmonic ℓ x : C(Sphere d, ℝ))

theorem summable_sobolevRKHSKernelCont {d : ℕ} (hd : 2 ≤ d) {σ : ℝ}
    (hσ : (d : ℝ) / 2 < σ) (x : Sphere d) :
    Summable fun ℓ : ℕ ↦
      ‖(sobolevWeight d σ ℓ)⁻¹ • (MvPolynomial.zonalHarmonic ℓ x : C(Sphere d, ℝ))‖ := by
  refine Summable.of_nonneg_of_le (fun ℓ ↦ norm_nonneg _) (fun ℓ ↦ ?_)
    (summable_finrank_harmonic_mul_inv_sobolevWeight hd hσ)
  rw [norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (sobolevWeight_nonneg (by omega) σ ℓ))]
  have hnorm : ‖(MvPolynomial.zonalHarmonic ℓ x : C(Sphere d, ℝ))‖ ≤
      (Module.finrank ℝ (MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) ℓ) : ℝ) := by
    refine (ContinuousMap.norm_le _ (Nat.cast_nonneg _)).mpr fun y ↦ ?_
    rw [Real.norm_eq_abs, MvPolynomial.finrank_sphericalHarmonicSubmodule]
    exact MvPolynomial.abs_zonalHarmonic_apply_le ℓ x y
  calc (sobolevWeight d σ ℓ)⁻¹ * ‖(MvPolynomial.zonalHarmonic ℓ x : C(Sphere d, ℝ))‖
      ≤ (sobolevWeight d σ ℓ)⁻¹ *
          (Module.finrank ℝ (MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) ℓ) : ℝ) :=
        mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr (sobolevWeight_nonneg (by omega) σ ℓ))
    _ = (Module.finrank ℝ (MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) ℓ) : ℝ) /
          sobolevWeight d σ ℓ := by ring

theorem sobolevRKHSKernelCont_apply {d : ℕ} (hd : 2 ≤ d) {σ : ℝ} (hσ : (d : ℝ) / 2 < σ)
    (x y : Sphere d) :
    sobolevRKHSKernelCont d σ x y = sobolevRKHSKernel d σ x y := by
  have hhas : HasSum
      (fun ℓ : ℕ ↦ (sobolevWeight d σ ℓ)⁻¹ • (MvPolynomial.zonalHarmonic ℓ x : C(Sphere d, ℝ)))
      (sobolevRKHSKernelCont d σ x) :=
    ((summable_sobolevRKHSKernelCont hd hσ x).of_norm).hasSum
  have hev := hhas.map (ContinuousMap.evalCLM ℝ y) (ContinuousMap.evalCLM ℝ y).continuous
  exact hev.tsum_eq.symm

theorem sphereHarmonicProj_sobolevRKHSKernelCont {d : ℕ} (hd : 2 ≤ d) {σ : ℝ}
    (hσ : (d : ℝ) / 2 < σ) (x : Sphere d) (ℓ : ℕ) :
    MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ
        (ContinuousMap.toLp 2 (sphereMeasure d) ℝ (sobolevRKHSKernelCont d σ x)) =
      (sobolevWeight d σ ℓ)⁻¹ • ContinuousMap.toLp 2 (sphereMeasure d) ℝ
        (MvPolynomial.zonalHarmonic ℓ x : C(Sphere d, ℝ)) := by
  have hhas : HasSum (fun m : ℕ ↦ (sobolevWeight d σ m)⁻¹ •
      ContinuousMap.toLp 2 (sphereMeasure d) ℝ
        (MvPolynomial.zonalHarmonic m x : C(Sphere d, ℝ)))
      (ContinuousMap.toLp 2 (sphereMeasure d) ℝ (sobolevRKHSKernelCont d σ x)) := by
    have h := ((summable_sobolevRKHSKernelCont hd hσ x).of_norm).hasSum.map
      (ContinuousMap.toLp 2 (sphereMeasure d) ℝ)
      (ContinuousMap.toLp 2 (sphereMeasure d) ℝ).continuous
    exact h.congr_fun fun m ↦ by rw [Function.comp_apply, map_smul]
  have hproj : HasSum (fun m : ℕ ↦ MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ
      ((sobolevWeight d σ m)⁻¹ • ContinuousMap.toLp 2 (sphereMeasure d) ℝ
        (MvPolynomial.zonalHarmonic m x : C(Sphere d, ℝ))))
      (MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ
        (ContinuousMap.toLp 2 (sphereMeasure d) ℝ (sobolevRKHSKernelCont d σ x))) :=
    hhas.map (MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ)
      (MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ).continuous
  have hterm (m : ℕ) : MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ
      ((sobolevWeight d σ m)⁻¹ • ContinuousMap.toLp 2 (sphereMeasure d) ℝ
        (MvPolynomial.zonalHarmonic m x : C(Sphere d, ℝ))) =
      if m = ℓ then (sobolevWeight d σ ℓ)⁻¹ • ContinuousMap.toLp 2 (sphereMeasure d) ℝ
        (MvPolynomial.zonalHarmonic ℓ x : C(Sphere d, ℝ)) else 0 := by
    rw [map_smul]
    have hm_mem : ContinuousMap.toLp 2 (sphereMeasure d) ℝ
        (MvPolynomial.zonalHarmonic m x : C(Sphere d, ℝ)) ∈
        MvPolynomial.sphericalHarmonicLpSubmodule (Fin (d + 1)) m :=
      MvPolynomial.mem_sphericalHarmonicLpSubmodule_iff.mpr ⟨MvPolynomial.zonalHarmonic m x,
        (MvPolynomial.zonalHarmonic m x).2, rfl⟩
    split_ifs with hml
    · subst hml; rw [MvPolynomial.sphereHarmonicProj_of_mem hm_mem]
    · rw [MvPolynomial.sphereHarmonicProj_of_mem_of_ne (Ne.symm hml) hm_mem, smul_zero]
  have hhas' := hproj.congr_fun fun m ↦ (hterm m).symm
  exact hhas'.unique (hasSum_ite_eq ℓ _)

theorem hasSobolev_sobolevRKHSKernelCont {d : ℕ} (hd : 2 ≤ d) {σ : ℝ} (hσ : (d : ℝ) / 2 < σ)
    (x : Sphere d) :
    HasSobolev d σ (ContinuousMap.toLp 2 (sphereMeasure d) ℝ (sobolevRKHSKernelCont d σ x)) := by
  rw [hasSobolev_iff]
  refine (summable_finrank_harmonic_mul_inv_sobolevWeight hd hσ).congr fun ℓ ↦ ?_
  rw [sphereHarmonicProj_sobolevRKHSKernelCont hd hσ x ℓ, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (sobolevWeight_nonneg (by omega) σ ℓ)),
    MvPolynomial.norm_toLp_zonalHarmonic, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg _), MvPolynomial.finrank_sphericalHarmonicSubmodule]
  have hwt : sobolevWeight d σ ℓ ≠ 0 := (sobolevWeight_pos (by omega) σ ℓ).ne'
  field_simp [hwt]

theorem sobolevInner_sobolevRKHSKernelCont {d : ℕ} (hd : 2 ≤ d) {σ : ℝ} (hσ : (d : ℝ) / 2 < σ)
    {f : Lp ℝ 2 (sphereMeasure d)} (hf : HasSobolev d σ f) (x : Sphere d) :
    sobolevInner d σ f (ContinuousMap.toLp 2 (sphereMeasure d) ℝ (sobolevRKHSKernelCont d σ x)) =
      sobolevToCont d σ f x := by
  have heval : sobolevToCont d σ f x = ∑' ℓ : ℕ, sphereHarmonicProjCont d ℓ f x := by
    simpa [ContinuousMap.evalCLM_apply] using
      ((hasSum_sobolevToCont hd hσ hf).map (ContinuousMap.evalCLM ℝ x)
        (ContinuousMap.evalCLM ℝ x).continuous).tsum_eq.symm
  rw [sobolevInner_def, heval]
  refine tsum_congr fun ℓ ↦ ?_
  rw [sphereHarmonicProj_sobolevRKHSKernelCont hd hσ x ℓ, inner_smul_right,
    MvPolynomial.inner_sphereHarmonicProj_left,
    MvPolynomial.sphereHarmonicProj_of_mem (MvPolynomial.mem_sphericalHarmonicLpSubmodule_iff.mpr
      ⟨_, (MvPolynomial.zonalHarmonic ℓ x).2, rfl⟩)]
  have hwt : sobolevWeight d σ ℓ ≠ 0 := (sobolevWeight_pos (by omega) σ ℓ).ne'
  have hin : ⟪f, ContinuousMap.toLp 2 (sphereMeasure d) ℝ
      (MvPolynomial.zonalHarmonic ℓ x : C(Sphere d, ℝ))⟫ = sphereHarmonicProjCont d ℓ f x := by
    have hin2 : ⟪MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ f,
        ContinuousMap.toLp 2 (sphereMeasure d) ℝ
          (MvPolynomial.zonalHarmonic ℓ x : C(Sphere d, ℝ))⟫ =
        ⟪f, ContinuousMap.toLp 2 (sphereMeasure d) ℝ
          (MvPolynomial.zonalHarmonic ℓ x : C(Sphere d, ℝ))⟫ := by
      rw [MvPolynomial.inner_sphereHarmonicProj_left,
        MvPolynomial.sphereHarmonicProj_of_mem <|
          MvPolynomial.mem_sphericalHarmonicLpSubmodule_iff.mpr
            ⟨_, (MvPolynomial.zonalHarmonic ℓ x).2, rfl⟩]
    rw [← hin2, ← toLp_sphereHarmonicProjCont d ℓ f, real_inner_comm]
    exact MvPolynomial.inner_toLp_zonalHarmonic ℓ x
      ⟨sphereHarmonicProjCont d ℓ f, sphereHarmonicProjCont_mem d ℓ f⟩
  have hin' : ⟪f, ContinuousMap.toLp 2
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ
      (MvPolynomial.zonalHarmonic ℓ x : C(Sphere d, ℝ))⟫ = sphereHarmonicProjCont d ℓ f x := hin
  rw [hin', ← mul_assoc, mul_inv_cancel₀ hwt, one_mul]

/-! ### 5. Dyadic decomposition `A_k f` (`main.tex:866-875`) and bound (3.2) -/

/-- Dyadic harmonic slice `A_k f` (`A_0 f = S_n f`, `A_k f = S_{2^k n} f - S_{2^{k-1} n} f`). -/
def dyadicPieceCont (d n : ℕ) (f : Lp ℝ 2 (sphereMeasure d)) (k : ℕ) : C(Sphere d, ℝ) :=
  if k = 0 then ∑ ℓ ∈ Finset.range (n + 1), sphereHarmonicProjCont d ℓ f
  else ∑ ℓ ∈ Finset.Ioc (2 ^ (k - 1) * n) (2 ^ k * n), sphereHarmonicProjCont d ℓ f

theorem dyadicPieceCont_zero (d n : ℕ) (f : Lp ℝ 2 (sphereMeasure d)) :
    dyadicPieceCont d n f 0 = ∑ ℓ ∈ Finset.range (n + 1), sphereHarmonicProjCont d ℓ f := by
  simp [dyadicPieceCont]

theorem dyadicPieceCont_succ (d n : ℕ) (f : Lp ℝ 2 (sphereMeasure d)) (k : ℕ) :
    dyadicPieceCont d n f (k + 1) =
      ∑ ℓ ∈ Finset.Ioc (2 ^ k * n) (2 ^ (k + 1) * n), sphereHarmonicProjCont d ℓ f := by
  simp [dyadicPieceCont]

theorem dyadicPieceCont_mem (d n : ℕ) (f : Lp ℝ 2 (sphereMeasure d)) (k : ℕ) :
    dyadicPieceCont d n f k ∈ spherePolySubmodule d (2 ^ k * n) := by
  rcases k with _ | k
  · rw [dyadicPieceCont_zero, pow_zero, one_mul]
    refine Submodule.sum_mem _ fun ℓ hℓ ↦ ?_
    exact mem_spherePolySubmodule_of_mem_harmonic (Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ))
      (sphereHarmonicProjCont_mem d ℓ f)
  · rw [dyadicPieceCont_succ]
    refine Submodule.sum_mem _ fun ℓ hℓ ↦ ?_
    exact mem_spherePolySubmodule_of_mem_harmonic (Finset.mem_Ioc.mp hℓ).2
      (sphereHarmonicProjCont_mem d ℓ f)

theorem toLp_dyadicPieceCont_zero (d n : ℕ) (f : Lp ℝ 2 (sphereMeasure d)) :
    ContinuousMap.toLp 2 (sphereMeasure d) ℝ (dyadicPieceCont d n f 0) = sphereProjLp d n f := by
  rw [dyadicPieceCont_zero, map_sum, sphereProjLp_def, MvPolynomial.spherePolyProj_apply]
  refine Finset.sum_congr rfl fun ℓ _ ↦ toLp_sphereHarmonicProjCont d ℓ f

theorem toLp_dyadicPieceCont_succ (d n : ℕ) (f : Lp ℝ 2 (sphereMeasure d)) (k : ℕ) :
    ContinuousMap.toLp 2 (sphereMeasure d) ℝ (dyadicPieceCont d n f (k + 1)) =
      sphereProjLp d (2 ^ (k + 1) * n) f - sphereProjLp d (2 ^ k * n) f := by
  rw [dyadicPieceCont_succ, map_sum]
  simp_rw [toLp_sphereHarmonicProjCont, sphereProjLp_def, MvPolynomial.spherePolyProj_apply]
  have hsub : 2 ^ k * n + 1 ≤ 2 ^ (k + 1) * n + 1 := by
    have hpow : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  have hsplit := Finset.sum_range_add_sum_Ico
    (fun ℓ ↦ MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ f) hsub
  have hIco : Finset.Ico (2 ^ k * n + 1) (2 ^ (k + 1) * n + 1) =
      Finset.Ioc (2 ^ k * n) (2 ^ (k + 1) * n) := by
    ext ℓ; simp only [Finset.mem_Ico, Finset.mem_Ioc]; omega
  rw [← hIco]
  exact eq_sub_of_add_eq' hsplit

theorem dyadicPieceCont_zero_eq_sphereProjContOfIntegrable (d n : ℕ)
    (f : Lp ℝ 2 (sphereMeasure d)) :
    dyadicPieceCont d n f 0 =
      ((sphereProjContOfIntegrable d n ((Lp.memLp f).integrable one_le_two) :
        spherePolySubmodule d n) : C(Sphere d, ℝ)) := by
  apply ContinuousMap.toLp_injective (p := 2) (𝕜 := ℝ) (sphereMeasure d)
  rw [toLp_dyadicPieceCont_zero, toLp_sphereProjContOfIntegrable_eq_sphereProjLp]

/-- Equation (3.2) (`main.tex:871-872`): `‖A_k f‖₂ ≤ (2 + 2^σ) * 2^{-kσ} n^{-σ} ‖f‖_{H^σ}`. -/
theorem norm_toLp_dyadicPieceCont_le {d : ℕ} (hd : 1 ≤ d) {σ : ℝ} (hσ : 0 ≤ σ)
    {f : Lp ℝ 2 (sphereMeasure d)} (hf : HasSobolev d σ f) {n : ℕ} (hn : 1 ≤ n)
    {k : ℕ} (hk : 1 ≤ k) :
    ‖ContinuousMap.toLp 2 (sphereMeasure d) ℝ (dyadicPieceCont d n f k)‖ ≤
      (1 + (2 : ℝ) ^ σ) * ((2 : ℝ) ^ k) ^ (-σ) * (n : ℝ) ^ (-σ) * sobolevNorm d σ f := by
  rcases k with _ | k'
  · omega
  rw [toLp_dyadicPieceCont_succ]
  have hsplit : sphereProjLp d (2 ^ (k' + 1) * n) f - sphereProjLp d (2 ^ k' * n) f =
      (f - sphereProjLp d (2 ^ k' * n) f) - (f - sphereProjLp d (2 ^ (k' + 1) * n) f) := by
    abel
  rw [hsplit]
  have hn1 : 1 ≤ 2 ^ k' * n := Nat.mul_pos (Nat.two_pow_pos k') hn
  have hn2 : 1 ≤ 2 ^ (k' + 1) * n := Nat.mul_pos (Nat.two_pow_pos (k' + 1)) hn
  have hb1 := norm_sub_sphereProjLp_le_sobolevNorm hd hσ hf hn1
  have hb2 := norm_sub_sphereProjLp_le_sobolevNorm hd hσ hf hn2
  have htri : ‖(f - sphereProjLp d (2 ^ k' * n) f) -
      (f - sphereProjLp d (2 ^ (k' + 1) * n) f)‖ ≤
      ‖f - sphereProjLp d (2 ^ k' * n) f‖ + ‖f - sphereProjLp d (2 ^ (k' + 1) * n) f‖ :=
    norm_sub_le _ _
  have hr1 : ((2 ^ k' * n : ℕ) : ℝ) ^ (-σ) =
      (2 : ℝ) ^ σ * (((2 : ℝ) ^ (k' + 1)) ^ (-σ) * (n : ℝ) ^ (-σ)) := by
    push_cast
    have h2 : (0 : ℝ) < (2 : ℝ) ^ k' := by positivity
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    rw [Real.mul_rpow h2.le hn_pos.le, pow_succ,
      Real.mul_rpow (by positivity) (by norm_num : (0 : ℝ) ≤ 2)]
    have hcancel : (2 : ℝ) ^ σ * (2 : ℝ) ^ (-σ) = 1 := by
      rw [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero]
    linear_combination (((2 : ℝ) ^ k') ^ (-σ) * (n : ℝ) ^ (-σ)) * hcancel.symm
  have hr2 : ((2 ^ (k' + 1) * n : ℕ) : ℝ) ^ (-σ) =
      ((2 : ℝ) ^ (k' + 1)) ^ (-σ) * (n : ℝ) ^ (-σ) := by
    push_cast
    exact Real.mul_rpow (by positivity) (Nat.cast_nonneg n)
  rw [hr1] at hb1
  rw [hr2] at hb2
  calc ‖(f - sphereProjLp d (2 ^ k' * n) f) - (f - sphereProjLp d (2 ^ (k' + 1) * n) f)‖
      ≤ ‖f - sphereProjLp d (2 ^ k' * n) f‖ +
          ‖f - sphereProjLp d (2 ^ (k' + 1) * n) f‖ := htri
    _ ≤ (2 : ℝ) ^ σ * (((2 : ℝ) ^ (k' + 1)) ^ (-σ) * (n : ℝ) ^ (-σ)) * sobolevNorm d σ f +
          ((2 : ℝ) ^ (k' + 1)) ^ (-σ) * (n : ℝ) ^ (-σ) * sobolevNorm d σ f := add_le_add hb1 hb2
    _ = (1 + (2 : ℝ) ^ σ) * ((2 : ℝ) ^ (k' + 1)) ^ (-σ) * (n : ℝ) ^ (-σ) *
          sobolevNorm d σ f := by ring

/-- Uniform convergence of the dyadic residual series `∑_{k=1}^∞ A_k f = f - S_n f` in
`C(𝕊^d, ℝ)` (`main.tex:873-875`). -/
theorem hasSum_dyadicPieceCont_sub {d : ℕ} (hd : 2 ≤ d) {σ : ℝ} (hσ : (d : ℝ) / 2 < σ)
    {f : Lp ℝ 2 (sphereMeasure d)} (hf : HasSobolev d σ f) {n : ℕ} (hn : 1 ≤ n) :
    HasSum (fun k : ℕ ↦ dyadicPieceCont d n f (k + 1))
      (sobolevToCont d σ f - dyadicPieceCont d n f 0) := by
  have hnorm_sum := (summable_norm_sphereHarmonicProjCont hd hσ hf).1
  have hpiece_summ : Summable (fun k : ℕ ↦ dyadicPieceCont d n f (k + 1)) := by
    let g (k : ℕ) := ∑ ℓ ∈ Finset.Ioc (2 ^ k * n) (2 ^ (k + 1) * n),
      ‖sphereHarmonicProjCont d ℓ f‖
    have hg_part : ∀ K : ℕ, ∑ k ∈ Finset.range K, g k ≤
        ∑' ℓ : ℕ, ‖sphereHarmonicProjCont d ℓ f‖ := fun K ↦ by
      have hdisj : (Finset.range K : Set ℕ).PairwiseDisjoint
          fun k ↦ Finset.Ioc (2 ^ k * n) (2 ^ (k + 1) * n) := by
        intro j _ k _ hjk
        exact Finset.disjoint_left.mpr fun ℓ hℓj hℓk ↦ by
          have hj := Finset.mem_Ioc.mp hℓj
          have hk := Finset.mem_Ioc.mp hℓk
          rcases lt_or_gt_of_ne hjk with h | h
          · have hpow : 2 ^ (j + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) h
            have : 2 ^ (j + 1) * n ≤ 2 ^ k * n := Nat.mul_le_mul_right n hpow
            omega
          · have hpow : 2 ^ (k + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) h
            have : 2 ^ (k + 1) * n ≤ 2 ^ j * n := Nat.mul_le_mul_right n hpow
            omega
      rw [← Finset.sum_biUnion hdisj]
      exact hnorm_sum.sum_le_tsum _ fun ℓ _ ↦ norm_nonneg _
    have hg_summ : Summable g :=
      summable_of_sum_range_le (fun k ↦ Finset.sum_nonneg fun ℓ _ ↦ norm_nonneg _) hg_part
    refine Summable.of_norm_bounded hg_summ fun k ↦ ?_
    rw [dyadicPieceCont_succ]
    exact norm_sum_le _ _
  have hpart (K : ℕ) : ∑ k ∈ Finset.range K, dyadicPieceCont d n f (k + 1) =
      (∑ ℓ ∈ Finset.range (2 ^ K * n + 1), sphereHarmonicProjCont d ℓ f) -
        dyadicPieceCont d n f 0 := by
    induction K with
    | zero => simp [dyadicPieceCont_zero]
    | succ K ih =>
      rw [Finset.sum_range_succ, ih, dyadicPieceCont_succ]
      have hsub : 2 ^ K * n + 1 ≤ 2 ^ (K + 1) * n + 1 := by
        have hpow : 2 ^ K ≤ 2 ^ (K + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        nlinarith
      have hsplit := Finset.sum_range_add_sum_Ico (fun ℓ ↦ sphereHarmonicProjCont d ℓ f) hsub
      have hIco : Finset.Ico (2 ^ K * n + 1) (2 ^ (K + 1) * n + 1) =
          Finset.Ioc (2 ^ K * n) (2 ^ (K + 1) * n) := by
        ext ℓ; simp only [Finset.mem_Ico, Finset.mem_Ioc]; omega
      rw [hIco] at hsplit
      rw [← hsplit]
      abel
  have htend_full : Filter.Tendsto
      (fun K : ℕ ↦ ∑ ℓ ∈ Finset.range (2 ^ K * n + 1), sphereHarmonicProjCont d ℓ f)
      Filter.atTop (𝓝 (sobolevToCont d σ f)) := by
    have hidx : Filter.Tendsto (fun K : ℕ ↦ 2 ^ K * n + 1) Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop_atTop.mpr fun B ↦ ⟨B, fun K hK ↦ ?_⟩
      have hK_le : K ≤ 2 ^ K := K.lt_two_pow_self.le
      nlinarith
    exact (hasSum_sobolevToCont hd hσ hf).tendsto_sum_nat.comp hidx
  have htend_part : Filter.Tendsto
      (fun K : ℕ ↦ ∑ k ∈ Finset.range K, dyadicPieceCont d n f (k + 1))
      Filter.atTop (𝓝 (sobolevToCont d σ f - dyadicPieceCont d n f 0)) := by
    simp_rw [hpart]
    exact htend_full.sub tendsto_const_nhds
  have heq : ∑' k : ℕ, dyadicPieceCont d n f (k + 1) =
      sobolevToCont d σ f - dyadicPieceCont d n f 0 :=
    tendsto_nhds_unique hpiece_summ.hasSum.tendsto_sum_nat htend_part
  exact heq ▸ hpiece_summ.hasSum

end Papers.arxiv_2101_03658
