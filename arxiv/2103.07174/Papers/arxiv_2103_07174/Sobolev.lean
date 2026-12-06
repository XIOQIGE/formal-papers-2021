module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Penghui Zhang, Zhiqing Han, "Normalized
   ground states for Kirchhoff equations in R3 with a critical nonlinearity", arXiv:2103.07174,
   https://arxiv.org/abs/2103.07174, DOI: https://doi.org/10.1063/5.0067520. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CalculusOfVariations.SymmetricCriticality
public import PaperLib.Analysis.SemilinearEllipticSplitting.Defs.Symmetry
public import PaperLib.Analysis.Sobolev.RadialCompactness
public import PaperLib.Analysis.Sobolev.SharpEuclidean.Inequality
public import PaperLib.Analysis.Sobolev.SharpStability.TalentiD1p0
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import TauCeti.Analysis.Sobolev.W1p.SobolevEmbedding
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Canonical Sobolev Carriers, Best Constants, Instantons, and GNS Inequality

Canonical Hilbert Sobolev carriers on $\mathbb{R}^3$, continuous embeddings
$H^1(\mathbb{R}^3) \hookrightarrow D^{1,2}(\mathbb{R}^3) \hookrightarrow L^6(\mathbb{R}^3)$,
the Sobolev best constant $S$, the Talenti instanton $U_\varepsilon$, and the
Gagliardo–Nirenberg–Sobolev inequality (`\ref{GNS}`).

## Main declarations

* `R3`, `H1R3`, `D12R3`, `ProductH`,
  `radialSubmodule`: canonical Sobolev and Hilbert product carriers.
* `l2NormSq`, `gradNormSq`, `lpIntegral`: $L^2$, gradient $L^2$,
  and $L^p$ functionals on $H^1(\mathbb{R}^3)$.
* `d12OfH1R3`, `value6OfH1R3`: continuous embeddings
  $H^1(\mathbb{R}^3) \to D^{1,2}(\mathbb{R}^3) \hookrightarrow L^6(\mathbb{R}^3)$.
* `sobolevBestConstS`, `sobolevBestConstS_eq_sInf`,
  `sobolevBestConstS_eq_sharpSobolevConst`, `sobolev_h1_integral_ineq`:
  Sobolev best constant $S$ (`\ref{S}`) and Sobolev inequalities.
* `talentiInstanton`, `talentiInstanton_formula`,
  `talentiInstanton_one_l6_integral`, `talentiInstanton_one_grad_integral`:
  Talenti instanton $U_\varepsilon$ (`\ref{instanton}`) and unit-scale integral normalizations.
* `betaP`, `gnsBestConst`, `gns_inequality`,
  `gnsBestConst_pos`, `gns_inequality_sq`: 3D GNS inequality (`\ref{GNS}`).

## Source correspondence

Corresponds to `main.tex`:
* `\label{S}` (`sobolevBestConstS`, `sobolevBestConstS_eq_sInf`)
* `\label{instanton}` (`talentiInstanton`, `talentiInstanton_formula`)
* `\label{GNS}` (`betaP`, `gnsBestConst`, `gns_inequality`)

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_07174

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

local instance instFactOneLeSix : Fact ((1 : ℝ≥0∞) ≤ 6) := ⟨by norm_num⟩
local instance instFactOneLeOfRealTwo : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal 2) := ⟨by norm_num⟩
local instance instFactOneLeOfRealSix :
    Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (TauCeti.sobolevConjugate 3 2)) :=
  ⟨TauCeti.one_le_ofReal_sobolevConjugate one_lt_two (by norm_num)⟩

/-! ### Canonical carriers and Sobolev bridges -/

section Carriers

/-- Ambient Euclidean space $\mathbb{R}^3$. -/
abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Whole-space Sobolev space $H = H^1(\mathbb{R}^3) = W_0^{1,2}(\mathbb{R}^3)$. -/
abbrev H1R3 : Type := TauCeti.W1p0 (volume : Measure R3) (⊤ : Opens R3) 2

/-- Homogeneous Sobolev space $D^{1,2}(\mathbb{R}^3) = D_0^{1,2}(\mathbb{R}^3)$. -/
abbrev D12R3 : Type := TauCeti.D1p0 (volume : Measure R3) (⊤ : Opens R3) 2

/-- Hilbert product space $\mathbb{H} = H^1(\mathbb{R}^3) \times \mathbb{R}$. -/
abbrev ProductH : Type := WithLp 2 (H1R3 × ℝ)

private lemma ae_top_iff {P : R3 → Prop} :
    (∀ᵐ x ∂((volume : Measure R3).restrict ((⊤ : Opens R3) : Set R3)), P x) ↔
      ∀ᵐ x ∂(volume : Measure R3), P x := by
  simp only [Opens.coe_top, Measure.restrict_univ]

private lemma ae_eq_top_iff {F : Type*} {f g : R3 → F} :
    (f =ᵐ[(volume : Measure R3).restrict ((⊤ : Opens R3) : Set R3)] g) ↔ (f =ᵐ[volume] g) :=
  ae_top_iff

/-- Whole-space $W^{1,2}(\mathbb{R}^3)$ coincides with $H_0^1(\mathbb{R}^3)$ via linear
isometric equivalence. -/
def h1R3EquivW1p :
    H1R3 ≃ₗᵢ[ℝ] TauCeti.W1p (volume : Measure R3) (⊤ : Opens R3) 2 where
  toFun u := u.1
  invFun u := ⟨u, TauCeti.W1p.mem_w1p0Submodule_top ENNReal.ofNat_ne_top u⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

@[grind =]
theorem h1R3EquivW1p_apply (u : H1R3) :
    h1R3EquivW1p u = u.1 := by rfl

@[grind =]
theorem h1R3EquivW1p_symm_coe
    (u : TauCeti.W1p (volume : Measure R3) (⊤ : Opens R3) 2) :
    (h1R3EquivW1p.symm u : H1R3).1 = u := by rfl

/-- Squared $L^2(\mathbb{R}^3)$ norm $\|u\|_2^2$ for $u \in H^1(\mathbb{R}^3)$. -/
def l2NormSq (u : H1R3) : ℝ :=
  ‖TauCeti.W1p.value u.1‖ ^ 2

theorem l2NormSq_def (u : H1R3) :
    l2NormSq u = ‖TauCeti.W1p.value u.1‖ ^ 2 := by rfl

/-- Squared gradient $L^2(\mathbb{R}^3)$ norm $\|\nabla u\|_2^2$ for $u \in H^1(\mathbb{R}^3)$. -/
def gradNormSq (u : H1R3) : ℝ :=
  ‖TauCeti.W1p.gradient u.1‖ ^ 2

theorem gradNormSq_def (u : H1R3) :
    gradNormSq u = ‖TauCeti.W1p.gradient u.1‖ ^ 2 := by rfl

/-- Integrated $L^p(\mathbb{R}^3)$ power $\int_{\mathbb{R}^3} |u(x)|^p \, dx$. -/
def lpIntegral (p : ℝ) (u : H1R3) : ℝ :=
  ∫ x : R3, |TauCeti.W1p.value u.1 x| ^ p

theorem lpIntegral_def (p : ℝ) (u : H1R3) :
    lpIntegral p u = ∫ x : R3, |TauCeti.W1p.value u.1 x| ^ p := by rfl

private lemma continuous_value_norm : Continuous (fun u : H1R3 ↦ ‖TauCeti.W1p.value u.1‖) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun u v ↦ ?_).continuous
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
  calc |‖TauCeti.W1p.value u.1‖ - ‖TauCeti.W1p.value v.1‖|
      ≤ ‖TauCeti.W1p.value u.1 - TauCeti.W1p.value v.1‖ := abs_norm_sub_norm_le _ _
    _ = ‖TauCeti.W1p.value (u - v).1‖ := by rw [Submodule.coe_sub, TauCeti.W1p.value_sub]
    _ ≤ ‖(u - v).1‖ := TauCeti.W1p.norm_value_le (u - v).1
    _ = ‖u - v‖ := rfl

private lemma continuous_gradient_norm :
    Continuous (fun u : H1R3 ↦ ‖TauCeti.W1p.gradient u.1‖) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun u v ↦ ?_).continuous
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
  calc |‖TauCeti.W1p.gradient u.1‖ - ‖TauCeti.W1p.gradient v.1‖|
      ≤ ‖TauCeti.W1p.gradient u.1 - TauCeti.W1p.gradient v.1‖ := abs_norm_sub_norm_le _ _
    _ = ‖TauCeti.W1p.gradient (u - v).1‖ := by
        rw [← TauCeti.W1p.gradientL_apply u.1, ← TauCeti.W1p.gradientL_apply v.1, ← map_sub,
          Submodule.coe_sub, TauCeti.W1p.gradientL_apply]
    _ ≤ ‖(u - v).1‖ := TauCeti.W1p.norm_gradient_le (u - v).1
    _ = ‖u - v‖ := rfl

theorem continuous_l2NormSq : Continuous l2NormSq := by
  have heq : l2NormSq = fun u ↦ ‖TauCeti.W1p.value u.1‖ ^ 2 := funext l2NormSq_def
  rw [heq]
  exact continuous_value_norm.pow 2

theorem continuous_gradNormSq : Continuous gradNormSq := by
  have heq : gradNormSq = fun u ↦ ‖TauCeti.W1p.gradient u.1‖ ^ 2 := funext gradNormSq_def
  rw [heq]
  exact continuous_gradient_norm.pow 2

theorem continuous_inner_value (u : H1R3) :
    Continuous (fun w : H1R3 ↦ ⟪TauCeti.W1p.value u.1, TauCeti.W1p.value w.1⟫_ℝ) := by
  refine (LipschitzWith.of_dist_le_mul (K := ‖TauCeti.W1p.value u.1‖.toNNReal)
    fun w₁ w₂ ↦ ?_).continuous
  rw [Real.dist_eq, dist_eq_norm, ← inner_sub_right, ← TauCeti.W1p.value_sub,
    ← Submodule.coe_sub]
  calc |⟪TauCeti.W1p.value u.1, TauCeti.W1p.value (w₁ - w₂).1⟫_ℝ|
      ≤ ‖TauCeti.W1p.value u.1‖ * ‖TauCeti.W1p.value (w₁ - w₂).1‖ :=
        abs_real_inner_le_norm _ _
    _ ≤ ‖TauCeti.W1p.value u.1‖ * ‖w₁ - w₂‖ :=
        mul_le_mul_of_nonneg_left (TauCeti.W1p.norm_value_le (w₁ - w₂).1) (norm_nonneg _)
    _ ≤ ↑‖TauCeti.W1p.value u.1‖.toNNReal * ‖w₁ - w₂‖ :=
        mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (norm_nonneg _)

theorem continuous_inner_gradient (u : H1R3) :
    Continuous (fun w : H1R3 ↦ ⟪TauCeti.W1p.gradient u.1, TauCeti.W1p.gradient w.1⟫_ℝ) := by
  refine (LipschitzWith.of_dist_le_mul (K := ‖TauCeti.W1p.gradient u.1‖.toNNReal)
    fun w₁ w₂ ↦ ?_).continuous
  rw [Real.dist_eq, dist_eq_norm, ← inner_sub_right, ← TauCeti.W1p.gradientL_apply w₁.1,
    ← TauCeti.W1p.gradientL_apply w₂.1, ← map_sub, TauCeti.W1p.gradientL_apply, ← Submodule.coe_sub]
  calc |⟪TauCeti.W1p.gradient u.1, TauCeti.W1p.gradient (w₁ - w₂).1⟫_ℝ|
      ≤ ‖TauCeti.W1p.gradient u.1‖ * ‖TauCeti.W1p.gradient (w₁ - w₂).1‖ :=
        abs_real_inner_le_norm _ _
    _ ≤ ‖TauCeti.W1p.gradient u.1‖ * ‖w₁ - w₂‖ :=
        mul_le_mul_of_nonneg_left (TauCeti.W1p.norm_gradient_le (w₁ - w₂).1) (norm_nonneg _)
    _ ≤ ↑‖TauCeti.W1p.gradient u.1‖.toNNReal * ‖w₁ - w₂‖ :=
        mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (norm_nonneg _)

@[simp, grind =]
theorem l2NormSq_zero : l2NormSq 0 = 0 := by
  simp [l2NormSq_def]

@[simp, grind =]
theorem gradNormSq_zero : gradNormSq 0 = 0 := by
  simp [gradNormSq_def]

@[simp, grind =]
theorem lpIntegral_zero {p : ℝ} (hp : 0 < p) : lpIntegral p 0 = 0 := by
  rw [lpIntegral_def, Submodule.coe_zero, TauCeti.W1p.value_zero]
  have hae : (fun x : R3 ↦
      |(0 : Lp ℝ 2 ((volume : Measure R3).restrict ((⊤ : Opens R3) : Set R3))) x| ^ p) =ᵐ[volume]
      0 := by
    have hz := ae_eq_top_iff.mp (Lp.coeFn_zero ℝ 2
      ((volume : Measure R3).restrict ((⊤ : Opens R3) : Set R3)))
    exact hz.mono fun x hx ↦ by simp [Real.zero_rpow hp.ne']
  rw [integral_congr_ae hae]
  simp

@[simp, grind =]
theorem l2NormSq_neg (u : H1R3) : l2NormSq (-u) = l2NormSq u := by
  rw [l2NormSq_def, l2NormSq_def, Submodule.coe_neg, TauCeti.W1p.value_neg, norm_neg]

@[simp, grind =]
theorem gradNormSq_neg (u : H1R3) : gradNormSq (-u) = gradNormSq u := by
  rw [gradNormSq_def, gradNormSq_def, Submodule.coe_neg, ← TauCeti.W1p.gradientL_apply,
    map_neg, TauCeti.W1p.gradientL_apply, norm_neg]

@[simp, grind =]
theorem lpIntegral_neg (p : ℝ) (u : H1R3) : lpIntegral p (-u) = lpIntegral p u := by
  rw [lpIntegral_def, lpIntegral_def, Submodule.coe_neg, TauCeti.W1p.value_neg]
  refine integral_congr_ae ?_
  have hneg := ae_eq_top_iff.mp (Lp.coeFn_neg (TauCeti.W1p.value u.1))
  exact hneg.mono fun x hx ↦ by dsimp only; rw [hx, Pi.neg_apply, abs_neg]

theorem l2NormSq_nonneg (u : H1R3) : 0 ≤ l2NormSq u := sq_nonneg _

theorem gradNormSq_nonneg (u : H1R3) : 0 ≤ gradNormSq u := sq_nonneg _

theorem lpIntegral_nonneg (p : ℝ) (u : H1R3) : 0 ≤ lpIntegral p u :=
  integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _

theorem norm_sq_eq_l2NormSq_add_gradNormSq (u : H1R3) :
    ‖u‖ ^ 2 = l2NormSq u + gradNormSq u := by
  rw [l2NormSq_def, gradNormSq_def]
  exact TauCeti.W1p0.norm_sq_eq u

theorem l2NormSq_smul (c : ℝ) (u : H1R3) : l2NormSq (c • u) = c ^ 2 * l2NormSq u := by
  rw [l2NormSq_def, l2NormSq_def, Submodule.coe_smul, TauCeti.W1p.value_smul, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]

theorem gradNormSq_smul (c : ℝ) (u : H1R3) : gradNormSq (c • u) = c ^ 2 * gradNormSq u := by
  rw [gradNormSq_def, gradNormSq_def, Submodule.coe_smul, TauCeti.W1p.gradient_smul, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]

theorem lpIntegral_smul {p : ℝ} (c : ℝ) (u : H1R3) :
    lpIntegral p (c • u) = |c| ^ p * lpIntegral p u := by
  rw [lpIntegral_def, lpIntegral_def, Submodule.coe_smul, TauCeti.W1p.value_smul,
    ← integral_const_mul]
  refine integral_congr_ae ?_
  have hsm := ae_eq_top_iff.mp (Lp.coeFn_smul c (TauCeti.W1p.value u.1))
  exact hsm.mono fun x hx ↦ by
    dsimp only
    rw [hx, Pi.smul_apply, smul_eq_mul, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]

theorem l2NormSq_eq_integral (u : H1R3) :
    l2NormSq u = ∫ x : R3, (TauCeti.W1p.value u.1 x) ^ 2 := by
  rw [l2NormSq_def, ← Lp.integral_norm_sq_eq_norm_sq]
  simp only [Opens.coe_top, setIntegral_univ, Real.norm_eq_abs, sq_abs]

theorem l2NormSq_eq_lpIntegral_two (u : H1R3) : l2NormSq u = lpIntegral 2 u := by
  rw [l2NormSq_eq_integral, lpIntegral_def]
  simp [sq_abs]

theorem gradNormSq_eq_integral (u : H1R3) :
    gradNormSq u = ∫ x : R3, ‖TauCeti.W1p.gradient u.1 x‖ ^ 2 := by
  rw [gradNormSq_def, ← Lp.integral_norm_sq_eq_norm_sq]
  simp only [Opens.coe_top, setIntegral_univ]

/-- Whole-space $L^p(\mathbb{R}^3)$ membership of $u \in H^1(\mathbb{R}^3)$ for $2 \le p \le 6$. -/
theorem memLp_value_of_two_le_six {p : ℝ} (hp2 : 2 ≤ p) (hp6 : p ≤ 6) (u : H1R3) :
    MemLp (TauCeti.W1p.value u.1 : R3 → ℝ) (ENNReal.ofReal p) volume :=
  TauCeti.memLp_value_of_two_le_le_six hp2 hp6 u.1

/-- Whole-space integrability of $|u|^p$ for $u \in H^1(\mathbb{R}^3)$ and $2 \le p \le 6$. -/
theorem integrable_abs_rpow_of_two_le_six {p : ℝ} (hp2 : 2 ≤ p) (hp6 : p ≤ 6) (u : H1R3) :
    Integrable (fun x : R3 ↦ |TauCeti.W1p.value u.1 x| ^ p) volume := by
  have hp0 : 0 < p := by linarith
  have hm := memLp_value_of_two_le_six hp2 hp6 u
  have hi := hm.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
  simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp0.le] using hi

/-- Integrability of $|u|^{p-2} u \varphi$ on $\mathbb{R}^3$ for $u, \varphi \in H^1(\mathbb{R}^3)$
and $2 \le p \le 6$. -/
theorem integrable_rpow_mul_value {p : ℝ} (hp2 : 2 ≤ p) (hp6 : p ≤ 6) (u phi : H1R3) :
    Integrable (fun x : R3 ↦
      |TauCeti.W1p.value u.1 x| ^ (p - 2) * TauCeti.W1p.value u.1 x *
        TauCeti.W1p.value phi.1 x) volume := by
  let uf : R3 → ℝ := TauCeti.W1p.value u.1
  let pf : R3 → ℝ := TauCeti.W1p.value phi.1
  have hu_mem := memLp_value_of_two_le_six hp2 hp6 u
  have hp_mem := memLp_value_of_two_le_six hp2 hp6 phi
  have hmeas : AEStronglyMeasurable (fun x : R3 ↦ |uf x| ^ (p - 2) * uf x * pf x) volume :=
    ((hu_mem.aestronglyMeasurable.norm.aemeasurable.pow_const (p - 2)).aestronglyMeasurable.mul
      hu_mem.aestronglyMeasurable).mul hp_mem.aestronglyMeasurable
  have hint_u := integrable_abs_rpow_of_two_le_six hp2 hp6 u
  have hint_p := integrable_abs_rpow_of_two_le_six hp2 hp6 phi
  have hsum : Integrable (fun x : R3 ↦ |uf x| ^ p + |pf x| ^ p) volume := hint_u.add hint_p
  refine hsum.mono' hmeas (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  have hp0 : 0 < p := by linarith
  have hp1 : 0 ≤ p - 1 := by linarith
  have hupow : |uf x| ^ (p - 2) * |uf x| = |uf x| ^ (p - 1) := by
    rcases eq_or_lt_of_le (abs_nonneg (uf x)) with h0 | hpos
    · rw [← h0]; by_cases h2 : p = 2
      · subst h2; norm_num
      · simp [Real.zero_rpow (sub_ne_zero.mpr h2), Real.zero_rpow (by linarith : p - 1 ≠ 0)]
    · conv_rhs => rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add hpos, Real.rpow_one]
  rw [hupow]
  have hmax : |uf x| ^ (p - 1) * |pf x| ≤ max (|uf x|) (|pf x|) ^ p := by
    have hm_nn : 0 ≤ max |uf x| |pf x| := le_max_of_le_left (abs_nonneg _)
    have h1 : |uf x| ^ (p - 1) ≤ max |uf x| |pf x| ^ (p - 1) :=
      Real.rpow_le_rpow (abs_nonneg _) (le_max_left _ _) hp1
    have h2 : |pf x| ≤ max |uf x| |pf x| := le_max_right _ _
    calc |uf x| ^ (p - 1) * |pf x|
        ≤ max |uf x| |pf x| ^ (p - 1) * max |uf x| |pf x| :=
          mul_le_mul h1 h2 (abs_nonneg _) (Real.rpow_nonneg hm_nn _)
      _ = max |uf x| |pf x| ^ p := by
          rcases eq_or_lt_of_le hm_nn with h0 | hpos
          · rw [← h0, Real.zero_rpow hp0.ne', mul_zero]
          · conv_rhs => rw [show p = (p - 1) + 1 by ring, Real.rpow_add hpos, Real.rpow_one]
  refine hmax.trans ?_
  rcases le_total |uf x| |pf x| with h | h
  · rw [max_eq_right h]; exact le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) _)
  · rw [max_eq_left h]; exact le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _)

/-- Integrability of $u^5 \varphi$ on $\mathbb{R}^3$ for $u, \varphi \in H^1(\mathbb{R}^3)$. -/
theorem integrable_pow_five_mul_value (u phi : H1R3) :
    Integrable (fun x : R3 ↦ (TauCeti.W1p.value u.1 x) ^ 5 * TauCeti.W1p.value phi.1 x)
      volume := by
  have h := integrable_rpow_mul_value (p := 6) (by norm_num) le_rfl u phi
  refine h.congr (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have hpow : |TauCeti.W1p.value u.1 x| ^ ((6 : ℝ) - 2) * TauCeti.W1p.value u.1 x =
      (TauCeti.W1p.value u.1 x) ^ 5 := by
    rw [show (6 : ℝ) - 2 = (4 : ℕ) by norm_num, Real.rpow_natCast, show (4 : ℕ) = 2 * 2 by rfl,
      pow_mul, sq_abs]
    ring
  rw [hpow]

/-- Closed radial Sobolev subspace $H_r^1(\mathbb{R}^3) \subset H^1(\mathbb{R}^3)$. -/
def radialSubmodule : ClosedSubmodule ℝ H1R3 where
  carrier := {u : H1R3 | TauCeti.IsRadialW1p u.1}
  add_mem' {_ _} hu hv := hu.add hv
  zero_mem' := TauCeti.isRadialW1p_zero
  smul_mem' c {_} hu := hu.smul c
  isClosed' := TauCeti.isClosed_setOf_isRadialW1p.preimage continuous_subtype_val

theorem radialSubmodule_def :
    (radialSubmodule : Set H1R3) = {u : H1R3 | TauCeti.IsRadialW1p u.1} := by rfl

@[simp, grind =]
theorem mem_radialSubmodule_iff {u : H1R3} :
    u ∈ radialSubmodule ↔ TauCeti.IsRadialW1p u.1 := by exact Iff.rfl

instance : CompleteSpace radialSubmodule :=
  radialSubmodule.isClosed.completeSpace_coe

/-- Linear isometric identification of `radialSubmodule` with `TauCeti.w1pRadialSubspace R3`. -/
def radialSubmoduleEquivW1pRadial : radialSubmodule ≃ₗᵢ[ℝ] TauCeti.w1pRadialSubspace R3 where
  toFun u := ⟨u.1.1, by
    rw [TauCeti.mem_w1pRadialSubspace_iff_value_ae]
    exact fun Q ↦ ((TauCeti.isRadialW1p_iff_value_ae u.1.1).mp u.2 Q).symm⟩
  invFun u := ⟨h1R3EquivW1p.symm u.1, by
    rw [mem_radialSubmodule_iff, TauCeti.isRadialW1p_iff_value_ae]
    exact fun Q ↦ ((TauCeti.mem_w1pRadialSubspace_iff_value_ae.mp u.2) Q).symm⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

/-- Every gradient of $u \in H^1(\mathbb{R}^3)$ belongs to $D^{1,2}(\mathbb{R}^3)$. -/
theorem gradient_mem_d1p0Submodule (u : H1R3) :
    TauCeti.W1p.gradient u.1 ∈ TauCeti.d1p0Submodule (volume : Measure R3) (⊤ : Opens R3) 2 := by
  let s : Set (TauCeti.W1p (volume : Measure R3) (⊤ : Opens R3) 2) :=
    TauCeti.W1p.gradientL ⁻¹'
      (TauCeti.d1p0Submodule (volume : Measure R3) (⊤ : Opens R3) 2 : Set _)
  have hs : IsClosed s :=
    (TauCeti.d1p0Submodule (volume : Measure R3) (⊤ : Opens R3) 2).isClosed.preimage
      TauCeti.W1p.gradientL.continuous
  have hmem : ∀ phi : 𝓓((⊤ : Opens R3), ℝ),
      TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 phi ∈ s := fun phi ↦ by
    change TauCeti.W1p.gradientL (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 phi) ∈
      TauCeti.d1p0Submodule volume ⊤ 2
    rw [TauCeti.W1p.gradientL_apply, TauCeti.W1p.gradient_ofTestFunctionₗ,
      ← TauCeti.D1p0.coe_ofTestFunctionₗ (mu := volume) (Omega := (⊤ : Opens R3)) (p := 2)]
    exact (TauCeti.D1p0.ofTestFunctionₗ volume ⊤ 2 phi).2
  have hu := TauCeti.w1p0Submodule_subset_of_isClosed hs hmem u.2
  simpa only [s, mem_preimage, SetLike.mem_coe, TauCeti.W1p.gradientL_apply] using hu

/-- Continuous linear embedding $H^1(\mathbb{R}^3) \to D^{1,2}(\mathbb{R}^3)$
recording $\nabla u$. -/
def d12OfH1R3 : H1R3 →L[ℝ] D12R3 :=
  TauCeti.W1p0.gradientL.codRestrict (TauCeti.d1p0Submodule volume ⊤ 2).toSubmodule
    fun u ↦ by rw [TauCeti.W1p0.gradientL_apply]; exact gradient_mem_d1p0Submodule u

@[simp, grind =]
theorem coe_d12OfH1R3 (u : H1R3) :
    (d12OfH1R3 u : Lp R3 2 ((volume : Measure R3).restrict ((⊤ : Opens R3) : Set R3))) =
      TauCeti.W1p.gradient u.1 := by
  change TauCeti.W1p0.gradientL u = _
  rw [TauCeti.W1p0.gradientL_apply]

theorem norm_d12OfH1R3 (u : H1R3) :
    ‖d12OfH1R3 u‖ = ‖TauCeti.W1p.gradient u.1‖ := by
  rw [← Submodule.norm_coe, coe_d12OfH1R3]

theorem norm_sq_d12OfH1R3 (u : H1R3) : ‖d12OfH1R3 u‖ ^ 2 = gradNormSq u := by
  rw [norm_d12OfH1R3, gradNormSq_def]

/-- Sobolev conjugate exponent identity `(6 : ℝ≥0∞)⁻¹ + (finrank ℝ R3)⁻¹ = (2 : ℝ≥0∞)⁻¹`. -/
theorem hexp32 :
    (6 : ℝ≥0∞)⁻¹ + (Module.finrank ℝ R3 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
  have h := TauCeti.sobolevConjugate_inv_add_finrank_inv_of_pos (n := 3) (p := 2) zero_lt_two
    (by norm_num)
  have hs6 : TauCeti.sobolevConjugate 3 2 = 6 := by norm_num [TauCeti.sobolevConjugate_def]
  have h6 : ENNReal.ofReal (TauCeti.sobolevConjugate 3 2) = 6 := by rw [hs6]; norm_num
  have h2 : ENNReal.ofReal 2 = 2 := by norm_num
  rwa [h6, h2] at h

/-- Continuous Sobolev embedding $H^1(\mathbb{R}^3) \hookrightarrow L^6(\mathbb{R}^3)$. -/
def value6OfH1R3 :
    H1R3 →L[ℝ] Lp ℝ 6 ((volume : Measure R3).restrict ((⊤ : Opens R3) : Set R3)) :=
  (TauCeti.D1p0.sobolevEmbeddingL hexp32).comp d12OfH1R3

theorem value6OfH1R3_def :
    value6OfH1R3 = (TauCeti.D1p0.sobolevEmbeddingL hexp32).comp d12OfH1R3 := by rfl

private lemma value6OfH1R3_ofTestFunction_ae (phi : 𝓓((⊤ : Opens R3), ℝ)) :
    (value6OfH1R3 ⟨TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 phi,
        TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule phi⟩ : R3 → ℝ) =ᵐ[volume]
      TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 phi) := by
  have hd : d12OfH1R3 ⟨TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 phi,
      TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule phi⟩ =
      TauCeti.D1p0.ofTestFunctionₗ volume ⊤ 2 phi := by
    ext1
    rw [coe_d12OfH1R3, TauCeti.W1p.gradient_ofTestFunctionₗ,
      TauCeti.D1p0.coe_ofTestFunctionₗ]
  have hL₁ : value6OfH1R3 ⟨TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 phi,
      TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule phi⟩ =
      TauCeti.testFunctionLp 6 phi := by
    rw [value6OfH1R3_def, ContinuousLinearMap.comp_apply, hd]
    exact TauCeti.D1p0.sobolevEmbeddingL_ofTestFunctionₗ (by norm_num) hexp32 phi
  rw [hL₁, TauCeti.W1p.value_ofTestFunctionₗ]
  have h6 := ae_eq_top_iff.mp (TauCeti.testFunctionLp_apply_ae (mu := volume)
    (Omega := (⊤ : Opens R3)) 6 phi)
  have h2 := ae_eq_top_iff.mp (TauCeti.testFunctionLp_apply_ae (mu := volume)
    (Omega := (⊤ : Opens R3)) 2 phi)
  exact h6.trans h2.symm

theorem value6OfH1R3_ae_eq (u : H1R3) :
    (value6OfH1R3 u : R3 → ℝ) =ᵐ[volume] TauCeti.W1p.value u.1 := by
  obtain ⟨seq, hseq⟩ := mem_closure_iff_seq_limit.mp (by
    rw [← TauCeti.coe_w1p0Submodule (mu := volume) (Omega := (⊤ : Opens R3)) (p := 2)]
    exact u.2)
  choose phi hphi_eq using hseq.1
  let u_seq : ℕ → H1R3 := fun k ↦
    ⟨TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 (phi k),
      TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule (phi k)⟩
  have hseq_norm : Tendsto (fun k ↦ ‖seq k - u.1‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hseq.2
  have hlim6 : Tendsto (fun k ↦ value6OfH1R3 (u_seq k)) atTop (𝓝 (value6OfH1R3 u)) := by
    have hlim_u : Tendsto u_seq atTop (𝓝 u) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine hseq_norm.congr fun k ↦ ?_
      have hcoe : (u_seq k : TauCeti.W1p (volume : Measure R3) (⊤ : Opens R3) 2) = seq k :=
        hphi_eq k
      change ‖seq k - u.1‖ = ‖(u_seq k - u : H1R3).1‖
      rw [Submodule.coe_sub, hcoe]
    exact (value6OfH1R3.continuous.tendsto u).comp hlim_u
  have hlim2 : Tendsto (fun k ↦ TauCeti.W1p.value (seq k)) atTop
      (𝓝 (TauCeti.W1p.value u.1)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hle : ∀ k, ‖TauCeti.W1p.value (seq k) - TauCeti.W1p.value u.1‖ ≤ ‖seq k - u.1‖ :=
      fun k ↦ by
        rw [← TauCeti.W1p.value_sub]
        exact TauCeti.W1p.norm_value_le (seq k - u.1)
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hle hseq_norm
  obtain ⟨ψ₁, hψ₁_mono, hψ₁⟩ := (tendstoInMeasure_of_tendsto_Lp hlim6).exists_seq_tendsto_ae
  have hlim2' : Tendsto (fun k ↦ TauCeti.W1p.value (seq (ψ₁ k))) atTop
      (𝓝 (TauCeti.W1p.value u.1)) := hlim2.comp hψ₁_mono.tendsto_atTop
  obtain ⟨ψ₂, hψ₂_mono, hψ₂⟩ := (tendstoInMeasure_of_tendsto_Lp hlim2').exists_seq_tendsto_ae
  have hjoint : ∀ᵐ x ∂volume, ∀ k,
      (value6OfH1R3 (u_seq k) : R3 → ℝ) x = TauCeti.W1p.value (seq k) x := by
    rw [ae_all_iff]
    intro k
    filter_upwards [value6OfH1R3_ofTestFunction_ae (phi k)] with x hx
    change (value6OfH1R3 (u_seq k) : R3 → ℝ) x =
      TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 (phi k)) x at hx
    rw [hx, hphi_eq k]
  filter_upwards [ae_top_iff.mp hψ₁, ae_top_iff.mp hψ₂, hjoint] with x hx1 hx2 hxk
  have hx1' := hx1.comp hψ₂_mono.tendsto_atTop
  have hx1_eq : (fun k ↦ (value6OfH1R3 (u_seq (ψ₁ (ψ₂ k)))) x) =ᶠ[atTop]
      fun k ↦ TauCeti.W1p.value (seq (ψ₁ (ψ₂ k))) x :=
    Eventually.of_forall fun k ↦ hxk (ψ₁ (ψ₂ k))
  exact tendsto_nhds_unique (hx1'.congr' hx1_eq) hx2

theorem norm_value6OfH1R3_rpow_six (u : H1R3) :
    ‖value6OfH1R3 u‖ ^ (6 : ℝ) = lpIntegral 6 u := by
  have h := Lp.integral_norm_rpow_eq_norm_rpow (by norm_num : (6 : ℝ≥0∞) ≠ 0)
    (by norm_num : (6 : ℝ≥0∞) ≠ ⊤) (value6OfH1R3 u)
  simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Opens.coe_top, setIntegral_univ] at h
  rw [← h, lpIntegral_def]
  exact integral_congr_ae ((value6OfH1R3_ae_eq u).mono fun x hx ↦ by simp [hx])

end Carriers

/-! ### Sobolev best constant, Talenti instanton, and GNS inequality -/

section SobolevInstantonGNS

private def d12Cast {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : (2 : ℝ≥0∞) = q) :
    D12R3 ≃ₗᵢ[ℝ] TauCeti.D1p0 (volume : Measure R3) (⊤ : Opens R3) q := by
  subst hq
  exact LinearIsometryEquiv.refl ℝ D12R3

private lemma d12_sobolev_cast_norm (u : D12R3) :
    ‖TauCeti.D1p0.sobolevEmbeddingL hexp32 u‖ =
      ‖TauCeti.D1p0.sobolevEmbeddingL
        (TauCeti.inv_sobolevConjugate_add_inv_finrank 3 one_lt_two (by norm_num))
        (d12Cast (by norm_num : (2 : ℝ≥0∞) = ENNReal.ofReal 2) u)‖ := by
  have h6eq : (6 : ℝ≥0∞) = ENNReal.ofReal (TauCeti.sobolevConjugate 3 2) := by
    rw [show TauCeti.sobolevConjugate 3 2 = 6 by norm_num [TauCeti.sobolevConjugate_def]]
    norm_num
  have h2eq : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  have hgen : ∀ {p₂ p₆ : ℝ≥0∞} [Fact (1 ≤ p₂)] [Fact (1 ≤ p₆)]
      (hp2 : (2 : ℝ≥0∞) = p₂) (hp6 : (6 : ℝ≥0∞) = p₆)
      (h_exp : p₆⁻¹ + (Module.finrank ℝ R3 : ℝ≥0∞)⁻¹ = p₂⁻¹) (v : D12R3),
      ‖TauCeti.D1p0.sobolevEmbeddingL hexp32 v‖ =
        ‖TauCeti.D1p0.sobolevEmbeddingL h_exp (d12Cast hp2 v)‖ := by
    intro p₂ p₆ _ _ hp2 hp6 h_exp v
    subst hp2; subst hp6
    rfl
  exact hgen h2eq h6eq _ u

/-- Rayleigh quotient $\|\nabla u\|_2^2 / \|u\|_6^2$ on $D^{1,2}(\mathbb{R}^3)$. -/
def sobolevQuotient (u : D12R3) : ℝ :=
  ‖u‖ ^ 2 / ‖TauCeti.D1p0.sobolevEmbeddingL hexp32 u‖ ^ 2

theorem sobolevQuotient_def (u : D12R3) :
    sobolevQuotient u = ‖u‖ ^ 2 / ‖TauCeti.D1p0.sobolevEmbeddingL hexp32 u‖ ^ 2 := by rfl

/-- Best constant $S = \inf_{u \in D^{1,2}(\mathbb{R}^3) \setminus \{0\}}
\frac{\|\nabla u\|_2^2}{\|u\|_6^2}$ of the Sobolev embedding
$D^{1,2}(\mathbb{R}^3) \hookrightarrow L^6(\mathbb{R}^3)$. -/
def sobolevBestConstS : ℝ :=
  sInf (sobolevQuotient '' {u : D12R3 | u ≠ 0})

theorem sobolevBestConstS_eq_sInf :
    sobolevBestConstS = sInf (sobolevQuotient '' {u : D12R3 | u ≠ 0}) := by rfl

private lemma sharp_sobolev_d12_norm (u : D12R3) :
    ‖TauCeti.D1p0.sobolevEmbeddingL hexp32 u‖ ≤ TauCeti.sharpSobolevConst 3 2 * ‖u‖ := by
  rw [d12_sobolev_cast_norm u]
  have h := TauCeti.sharp_sobolev_d1p0 (n := 3) (p := 2) one_lt_two (by norm_num)
    (d12Cast (by norm_num : (2 : ℝ≥0∞) = ENNReal.ofReal 2) u)
  rwa [(d12Cast (by norm_num : (2 : ℝ≥0∞) = ENNReal.ofReal 2)).norm_map] at h

private lemma talentiProfileD12_ne_zero :
    ((d12Cast (by norm_num : (2 : ℝ≥0∞) = ENNReal.ofReal 2)).symm
      (TauCeti.talentiProfileD1p0 3 2) : D12R3) ≠ 0 := by
  intro h0
  have hn : ‖(TauCeti.talentiProfileD1p0 3 2 :
      TauCeti.D1p0 (volume : Measure R3) (⊤ : Opens R3) (ENNReal.ofReal 2))‖ =
      (TauCeti.sharpSobolevConst 3 2)⁻¹ :=
    TauCeti.norm_talentiProfileD1p0 (n := 3) (p := 2) one_lt_two (by norm_num)
  have hS : 0 < TauCeti.sharpSobolevConst 3 2 :=
    TauCeti.sharpSobolevConst_pos (n := 3) (p := 2) one_lt_two (by norm_num)
  have h0' : (TauCeti.talentiProfileD1p0 3 2 :
      TauCeti.D1p0 (volume : Measure R3) (⊤ : Opens R3) (ENNReal.ofReal 2)) = 0 :=
    (d12Cast (by norm_num : (2 : ℝ≥0∞) = ENNReal.ofReal 2)).symm.injective
      (by simpa only [map_zero] using h0)
  rw [h0', norm_zero] at hn
  exact (inv_pos.mpr hS).ne' hn.symm

private lemma norm_sobolevEmbeddingL_talentiProfileD12 :
    ‖TauCeti.D1p0.sobolevEmbeddingL hexp32
      ((d12Cast (by norm_num : (2 : ℝ≥0∞) = ENNReal.ofReal 2)).symm
        (TauCeti.talentiProfileD1p0 3 2))‖ = 1 := by
  rw [d12_sobolev_cast_norm, LinearIsometryEquiv.apply_symm_apply]
  have hs6 : TauCeti.sobolevConjugate 3 2 = 6 := by norm_num [TauCeti.sobolevConjugate_def]
  have hae := TauCeti.sobolevEmbeddingL_talentiProfileD1p0_ae (n := 3) (p := 2)
    one_lt_two (by norm_num)
  let emb := TauCeti.D1p0.sobolevEmbeddingL
    (mu := (volume : Measure R3)) (Omega := (⊤ : Opens R3))
    (TauCeti.inv_sobolevConjugate_add_inv_finrank 3 one_lt_two (by norm_num))
    (TauCeti.talentiProfileD1p0 3 2)
  have hint := TauCeti.Lp.integral_abs_rpow_sobolevConjugate_eq_norm_rpow (n := 3) (p := 2)
    one_lt_two (by norm_num) emb
  have hprof := TauCeti.integral_talentiProfile_rpow_sobolevConjugate (n := 3) (p := 2)
    one_lt_two (by norm_num)
  have hcongr : ∫ y : R3, |(emb : R3 → ℝ) y| ^ TauCeti.sobolevConjugate 3 2 =
      ∫ y : R3, TauCeti.talentiProfile 2 y ^ TauCeti.sobolevConjugate 3 2 := by
    refine integral_congr_ae (hae.mono fun y hy ↦ ?_)
    dsimp only [emb] at hy ⊢
    rw [hy, abs_of_nonneg (TauCeti.talentiProfile_nonneg one_lt_two (by norm_num) y)]
  have hrpow : ‖emb‖ ^ (6 : ℝ) = 1 := by
    rw [← hs6, ← hint, hcongr, hprof]
  have hnn : 0 ≤ ‖emb‖ := norm_nonneg _
  rw [← Real.one_rpow (6 : ℝ)] at hrpow
  exact (Real.rpow_left_inj hnn zero_le_one (by norm_num)).mp hrpow

/-- Exact identification $S = S_{3,2}^{-2}$ with `TauCeti.sharpSobolevConst 3 2`. -/
theorem sobolevBestConstS_eq_sharpSobolevConst :
    sobolevBestConstS = (TauCeti.sharpSobolevConst 3 2) ^ (-2 : ℝ) := by
  have hS_pos : 0 < TauCeti.sharpSobolevConst 3 2 :=
    TauCeti.sharpSobolevConst_pos (n := 3) (p := 2) one_lt_two (by norm_num)
  have hexp_eq : (TauCeti.sharpSobolevConst 3 2) ^ (-2 : ℝ) =
      (TauCeti.sharpSobolevConst 3 2)⁻¹ ^ 2 := by
    rw [Real.rpow_neg hS_pos.le, Real.rpow_two, inv_pow]
  rw [sobolevBestConstS_eq_sInf, hexp_eq]
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨(0 : ℝ), fun y hy ↦ by
        rcases hy with ⟨u, _, rfl⟩
        rw [sobolevQuotient_def]
        exact div_nonneg (sq_nonneg _) (sq_nonneg _)⟩ ?_
    refine ⟨_, talentiProfileD12_ne_zero, ?_⟩
    rw [sobolevQuotient_def, norm_sobolevEmbeddingL_talentiProfileD12, one_pow, div_one,
      (d12Cast (by norm_num : (2 : ℝ≥0∞) = ENNReal.ofReal 2)).symm.norm_map,
      TauCeti.norm_talentiProfileD1p0 (n := 3) (p := 2) one_lt_two (by norm_num)]
  · refine le_csInf ⟨sobolevQuotient _, ⟨_, talentiProfileD12_ne_zero, rfl⟩⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    rw [sobolevQuotient_def]
    have hinj : TauCeti.D1p0.sobolevEmbeddingL hexp32 u ≠ 0 := by
      intro h0
      exact hu ((TauCeti.D1p0.sobolevEmbeddingL_injective (by norm_num) hexp32)
        (by rwa [map_zero]))
    have h6_pos : 0 < ‖TauCeti.D1p0.sobolevEmbeddingL hexp32 u‖ := norm_pos_iff.mpr hinj
    rw [le_div_iff₀ (sq_pos_of_pos h6_pos)]
    have hbd := sharp_sobolev_d12_norm u
    have hmul : (TauCeti.sharpSobolevConst 3 2)⁻¹ * ‖TauCeti.D1p0.sobolevEmbeddingL hexp32 u‖ ≤
        ‖u‖ := by
      rw [inv_mul_le_iff₀ hS_pos]
      exact hbd
    have hsq := pow_le_pow_left₀ (by positivity) hmul 2
    simpa only [mul_pow] using hsq

theorem sobolevBestConstS_pos : 0 < sobolevBestConstS := by
  rw [sobolevBestConstS_eq_sharpSobolevConst]
  exact Real.rpow_pos_of_pos
    (TauCeti.sharpSobolevConst_pos (n := 3) (p := 2) one_lt_two (by norm_num)) _

/-- Sobolev inequality on $D^{1,2}(\mathbb{R}^3)$: $S \|u\|_6^2 \le \|\nabla u\|_2^2$. -/
theorem sobolev_d12_ineq (u : D12R3) :
    sobolevBestConstS * ‖TauCeti.D1p0.sobolevEmbeddingL hexp32 u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  rw [sobolevBestConstS_eq_sharpSobolevConst]
  have hS_pos : 0 < TauCeti.sharpSobolevConst 3 2 :=
    TauCeti.sharpSobolevConst_pos (n := 3) (p := 2) one_lt_two (by norm_num)
  have h1 : (TauCeti.sharpSobolevConst 3 2)⁻¹ * ‖TauCeti.D1p0.sobolevEmbeddingL hexp32 u‖ ≤
      ‖u‖ := by
    rw [inv_mul_le_iff₀ hS_pos]
    exact sharp_sobolev_d12_norm u
  have hsq := pow_le_pow_left₀ (by positivity) h1 2
  rw [mul_pow, inv_pow, ← Real.rpow_two, ← Real.rpow_neg hS_pos.le] at hsq
  exact hsq

/-- Sobolev inequality on $H^1(\mathbb{R}^3)$: $S \|u\|_6^2 \le \|\nabla u\|_2^2$. -/
theorem sobolev_h1_ineq (u : H1R3) :
    sobolevBestConstS * ‖value6OfH1R3 u‖ ^ 2 ≤ gradNormSq u := by
  rw [value6OfH1R3_def, ContinuousLinearMap.comp_apply, ← norm_sq_d12OfH1R3 u]
  exact sobolev_d12_ineq (d12OfH1R3 u)

/-- Integral form of the Sobolev inequality on $H^1(\mathbb{R}^3)$:
$S \left(\int_{\mathbb{R}^3} |u|^6\right)^{1/3} \le \|\nabla u\|_2^2$. -/
theorem sobolev_h1_integral_ineq (u : H1R3) :
    sobolevBestConstS * (lpIntegral 6 u) ^ (1 / 3 : ℝ) ≤ gradNormSq u := by
  have h := sobolev_h1_ineq u
  have hr : ‖value6OfH1R3 u‖ ^ 2 = (lpIntegral 6 u) ^ (1 / 3 : ℝ) := by
    rw [← norm_value6OfH1R3_rpow_six u, ← Real.rpow_mul (norm_nonneg _),
      ← Real.rpow_natCast ‖value6OfH1R3 u‖ 2]
    congr 1; norm_num
  rwa [hr] at h

/-- Canonical positive normalization constant $C$ in the Talenti instanton $U_\varepsilon$. -/
def talentiInstantonConst : ℝ := TauCeti.talentiNormConst 3 2

theorem talentiInstantonConst_def :
    talentiInstantonConst = TauCeti.talentiNormConst 3 2 := by rfl

theorem talentiInstantonConst_pos : 0 < talentiInstantonConst :=
  TauCeti.talentiNormConst_pos (n := 3) (p := 2) one_lt_two (by norm_num)

/-- The Talenti instanton
$U_\varepsilon(x) = \frac{C \varepsilon^{1/2}}{(\varepsilon^2 + |x|^2)^{1/2}}$ on $\mathbb{R}^3$. -/
def talentiInstanton (eps : ℝ) (x : R3) : ℝ :=
  TauCeti.talentiBubble 2 1 eps 0 x

theorem talentiInstanton_def (eps : ℝ) (x : R3) :
    talentiInstanton eps x = TauCeti.talentiBubble 2 1 eps 0 x := by rfl

theorem talentiInstanton_formula {eps : ℝ} (heps : 0 < eps) (x : R3) :
    talentiInstanton eps x = talentiInstantonConst * √eps / √(eps ^ 2 + ‖x‖ ^ 2) := by
  rw [talentiInstanton_def, TauCeti.talentiBubble_def, TauCeti.talentiProfile_def,
    TauCeti.talentiRaw_def, talentiInstantonConst_def]
  simp only [one_mul, sub_zero, Nat.cast_ofNat]
  have h1 : eps ^ (-((3 : ℝ) - 2) / 2) = (√eps)⁻¹ := by
    rw [show -((3 : ℝ) - 2) / 2 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg heps.le,
      ← Real.sqrt_eq_rpow]
  have h2 : (1 + ‖eps⁻¹ • x‖ ^ ((2 : ℝ) / (2 - 1))) ^ (-((3 : ℝ) - 2) / 2) =
      (√(1 + (‖x‖ / eps) ^ 2))⁻¹ := by
    rw [show (2 : ℝ) / (2 - 1) = (2 : ℝ) by norm_num,
      show -((3 : ℝ) - 2) / 2 = -(1 / 2 : ℝ) by norm_num,
      Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr heps), Real.rpow_two, inv_mul_eq_div]
  have hsq : √(1 + (‖x‖ / eps) ^ 2) = √(eps ^ 2 + ‖x‖ ^ 2) / eps := by
    rw [← Real.sqrt_sq heps.le, ← Real.sqrt_div (by positivity), Real.sqrt_sq heps.le]
    congr 1
    field_simp [heps.ne']
  rw [h1, h2, hsq, inv_div]
  calc (√eps)⁻¹ * (TauCeti.talentiNormConst 3 2 * (eps / √(eps ^ 2 + ‖x‖ ^ 2)))
      = TauCeti.talentiNormConst 3 2 * ((√eps)⁻¹ * eps) / √(eps ^ 2 + ‖x‖ ^ 2) := by ring
    _ = TauCeti.talentiNormConst 3 2 * √eps / √(eps ^ 2 + ‖x‖ ^ 2) := by
      have hmul : (√eps)⁻¹ * eps = √eps := by
        calc (√eps)⁻¹ * eps = (√eps)⁻¹ * (√eps * √eps) := by rw [Real.mul_self_sqrt heps.le]
          _ = √eps := by
            rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr heps).ne', one_mul]
      rw [hmul]

theorem talentiInstanton_pos {eps : ℝ} (heps : 0 < eps) (x : R3) :
    0 < talentiInstanton eps x := by
  rw [talentiInstanton_formula heps]
  exact div_pos (mul_pos talentiInstantonConst_pos (Real.sqrt_pos.mpr heps))
    (Real.sqrt_pos.mpr (by positivity))

theorem talentiInstanton_one_eq_talentiProfile (x : R3) :
    talentiInstanton 1 x = TauCeti.talentiProfile 2 x := by
  rw [talentiInstanton_def, TauCeti.talentiBubble_def]
  simp

theorem talentiInstanton_radial (eps : ℝ) (Q : R3 ≃ₗᵢ[ℝ] R3) (x : R3) :
    talentiInstanton eps (Q x) = talentiInstanton eps x := by
  rw [talentiInstanton_def, talentiInstanton_def, TauCeti.talentiBubble_def,
    TauCeti.talentiBubble_def, TauCeti.talentiProfile_def, TauCeti.talentiProfile_def,
    TauCeti.talentiRaw_def, TauCeti.talentiRaw_def]
  simp only [one_mul, sub_zero, norm_smul, Q.norm_map]

theorem talentiInstanton_one_l6_integral :
    ∫ x : R3, |talentiInstanton 1 x| ^ (6 : ℝ) = 1 := by
  have h1 : (fun x : R3 ↦ |talentiInstanton 1 x| ^ (6 : ℝ)) =
      fun x ↦ TauCeti.talentiProfile 2 x ^ TauCeti.sobolevConjugate 3 2 := funext fun x ↦ by
    rw [talentiInstanton_one_eq_talentiProfile,
      abs_of_nonneg (TauCeti.talentiProfile_nonneg one_lt_two (by norm_num) x),
      show TauCeti.sobolevConjugate 3 2 = 6 by norm_num [TauCeti.sobolevConjugate_def]]
  rw [h1]
  exact TauCeti.integral_talentiProfile_rpow_sobolevConjugate (n := 3) (p := 2)
    one_lt_two (by norm_num)

theorem talentiInstanton_one_grad_integral :
    ∫ x : R3, ‖fderiv ℝ (talentiInstanton 1) x‖ ^ (2 : ℝ) = sobolevBestConstS := by
  have hfn : talentiInstanton 1 = TauCeti.talentiProfile 2 :=
    funext talentiInstanton_one_eq_talentiProfile
  rw [hfn, TauCeti.integral_norm_fderiv_talentiProfile_rpow (n := 3) (p := 2)
    one_lt_two (by norm_num), sobolevBestConstS_eq_sharpSobolevConst]

/-- Exponent $\beta_p = \frac{3(p - 2)}{2p}$ in the 3D Gagliardo–Nirenberg–Sobolev inequality. -/
def betaP (p : ℝ) : ℝ := 3 * (p - 2) / (2 * p)

theorem betaP_def (p : ℝ) : betaP p = 3 * (p - 2) / (2 * p) := by rfl

theorem betaP_pos {p : ℝ} (hp : 2 < p) : 0 < betaP p := by
  rw [betaP_def]; positivity

theorem betaP_lt_one {p : ℝ} (hp0 : 0 < p) (hp6 : p < 6) : betaP p < 1 := by
  rw [betaP_def, div_lt_one (by positivity)]; linarith

theorem p_mul_betaP_ge_four {p : ℝ} (hp14 : 14 / 3 ≤ p) : 4 ≤ p * betaP p := by
  rw [betaP_def]
  have hp0 : 0 < p := by linarith
  have heq : p * (3 * (p - 2) / (2 * p)) = 3 * (p - 2) / 2 := by field_simp [hp0.ne']
  rw [heq]; linarith

theorem p_mul_betaP_gt_two {p : ℝ} (hp14 : 14 / 3 ≤ p) : 2 < p * betaP p := by
  linarith [p_mul_betaP_ge_four hp14]

private lemma abs_rpow_split {p : ℝ} (hp2 : 2 < p) (hp6 : p < 6) (y : ℝ) :
    |y| ^ p = |y| ^ ((6 - p) / 2) * |y| ^ (3 * (p - 2) / 2) := by
  have hp0 : 0 < p := by linarith
  rcases eq_or_lt_of_le (abs_nonneg y) with h0 | hpos
  · rw [← h0, Real.zero_rpow hp0.ne', Real.zero_rpow (by linarith), zero_mul]
  · rw [← Real.rpow_add hpos]; congr 1; ring

private lemma rpow_q1_eq_two {p y : ℝ} (hy : 0 ≤ y) (hp6 : p < 6) :
    (y ^ ((6 - p) / 2)) ^ (4 / (6 - p)) = y ^ (2 : ℝ) := by
  rw [← Real.rpow_mul hy]
  congr 1; have : 6 - p ≠ 0 := by linarith
  field_simp [this]; ring

private lemma rpow_q2_eq_six {p y : ℝ} (hy : 0 ≤ y) (hp2 : 2 < p) :
    (y ^ (3 * (p - 2) / 2)) ^ (4 / (p - 2)) = y ^ (6 : ℝ) := by
  rw [← Real.rpow_mul hy]
  congr 1; have : p - 2 ≠ 0 := by linarith
  field_simp [this]; ring

private lemma pow_two_rpow_eq {a b : ℝ} (ha : 0 ≤ a) :
    (a ^ (2 : ℕ)) ^ b = a ^ (2 * b) := by
  rw [← Real.rpow_natCast a 2, ← Real.rpow_mul ha]; norm_num

private lemma gns_explicit_bound_six (u : H1R3) :
    lpIntegral 6 u ≤
      sobolevBestConstS ^ (-(betaP 6 * 6 / 2)) *
        ‖TauCeti.W1p.value u.1‖ ^ ((1 - betaP 6) * 6) *
        ‖TauCeti.W1p.gradient u.1‖ ^ (betaP 6 * 6) := by
  have hb6 : betaP 6 = 1 := by norm_num [betaP_def]
  rw [hb6, sub_self, zero_mul, Real.rpow_zero, mul_one, one_mul]
  have hS_pos : 0 < sobolevBestConstS := sobolevBestConstS_pos
  have hsob := sobolev_h1_integral_ineq u
  rw [gradNormSq_def] at hsob
  have hpow := Real.rpow_le_rpow
    (mul_nonneg hS_pos.le (Real.rpow_nonneg (lpIntegral_nonneg 6 u) _)) hsob
    (by norm_num : (0 : ℝ) ≤ 3)
  have hpow6 : (‖TauCeti.W1p.gradient u.1‖ ^ 2) ^ (3 : ℝ) =
      ‖TauCeti.W1p.gradient u.1‖ ^ (6 : ℝ) := by
    rw [← Real.rpow_natCast ‖TauCeti.W1p.gradient u.1‖ 2,
      ← Real.rpow_mul (norm_nonneg (TauCeti.W1p.gradient u.1))]
    norm_num
  rw [Real.mul_rpow hS_pos.le (Real.rpow_nonneg (lpIntegral_nonneg 6 u) _),
    ← Real.rpow_mul (lpIntegral_nonneg 6 u), show (1 / 3 : ℝ) * 3 = 1 by norm_num,
    Real.rpow_one, hpow6] at hpow
  have hdiv := div_le_div_of_nonneg_right hpow (Real.rpow_pos_of_pos hS_pos 3).le
  rw [mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hS_pos 3).ne', div_eq_inv_mul,
    ← Real.rpow_neg hS_pos.le] at hdiv
  exact hdiv.trans_eq
    (congrArg₂ (· * ·) (congrArg _ (by norm_num)) (congrArg _ (by norm_num)))

private lemma gns_sobolev_rpow_bound {p : ℝ} (hp2 : 2 < p) (u : H1R3) :
    (lpIntegral 6 u) ^ ((p - 2) / 4) ≤
      sobolevBestConstS ^ (-(betaP p * p / 2)) *
        ‖TauCeti.W1p.gradient u.1‖ ^ (betaP p * p) := by
  have hp0 : 0 < p := by linarith
  have hb_eq : betaP p * p = 3 * (p - 2) / 2 := by
    rw [betaP_def]; field_simp [hp0.ne']
  have hS_pos : 0 < sobolevBestConstS := sobolevBestConstS_pos
  have hsob := sobolev_h1_integral_ineq u
  rw [gradNormSq_def] at hsob
  have hdiv : (lpIntegral 6 u) ^ (1 / 3 : ℝ) ≤
      sobolevBestConstS⁻¹ * ‖TauCeti.W1p.gradient u.1‖ ^ 2 := by
    rw [← div_eq_inv_mul, le_div_iff₀' hS_pos]
    exact hsob
  have hexp_pos : 0 ≤ (3 * (p - 2) / 4) := by linarith
  have hr := Real.rpow_le_rpow (Real.rpow_nonneg (lpIntegral_nonneg 6 u) _) hdiv hexp_pos
  rw [← Real.rpow_mul (lpIntegral_nonneg 6 u),
    Real.mul_rpow (inv_nonneg.mpr hS_pos.le) (sq_nonneg _),
    Real.inv_rpow hS_pos.le, ← Real.rpow_neg hS_pos.le,
    pow_two_rpow_eq (norm_nonneg (TauCeti.W1p.gradient u.1))] at hr
  have hc1 : (1 / 3 : ℝ) * (3 * (p - 2) / 4) = (p - 2) / 4 := by ring
  have hc2 : -(3 * (p - 2) / 4) = -(betaP p * p / 2) := by rw [hb_eq]; ring
  have hc3 : (2 : ℝ) * (3 * (p - 2) / 4) = betaP p * p := by rw [hb_eq]; ring
  rwa [hc1, hc2, hc3] at hr

private lemma gns_memLp_q1 {p : ℝ} (hp6 : p < 6) (u : H1R3) :
    MemLp (fun x : R3 ↦ |TauCeti.W1p.value u.1 x| ^ ((6 - p) / 2))
      (ENNReal.ofReal (4 / (6 - p))) volume := by
  let q₁ : ℝ := 4 / (6 - p)
  have hm : AEStronglyMeasurable
      (fun x : R3 ↦ |TauCeti.W1p.value u.1 x| ^ ((6 - p) / 2)) volume :=
    (((memLp_value_of_two_le_six le_rfl (by norm_num) u).aestronglyMeasurable.norm
      ).aemeasurable.pow_const _).aestronglyMeasurable
  have hq₁_pos : 0 < q₁ := div_pos (by norm_num) (by linarith)
  rw [← integrable_norm_rpow_iff hm (ENNReal.ofReal_pos.mpr hq₁_pos).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hq₁_pos.le]
  refine (integrable_abs_rpow_of_two_le_six le_rfl (by norm_num) u).congr
    (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), rpow_q1_eq_two (abs_nonneg _) hp6]

private lemma gns_memLp_q2 {p : ℝ} (hp2 : 2 < p) (u : H1R3) :
    MemLp (fun x : R3 ↦ |TauCeti.W1p.value u.1 x| ^ (3 * (p - 2) / 2))
      (ENNReal.ofReal (4 / (p - 2))) volume := by
  let q₂ : ℝ := 4 / (p - 2)
  have hm : AEStronglyMeasurable
      (fun x : R3 ↦ |TauCeti.W1p.value u.1 x| ^ (3 * (p - 2) / 2)) volume :=
    (((memLp_value_of_two_le_six le_rfl (by norm_num) u).aestronglyMeasurable.norm
      ).aemeasurable.pow_const _).aestronglyMeasurable
  have hq₂_pos : 0 < q₂ := div_pos (by norm_num) (by linarith)
  rw [← integrable_norm_rpow_iff hm (ENNReal.ofReal_pos.mpr hq₂_pos).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hq₂_pos.le]
  refine (integrable_abs_rpow_of_two_le_six (by norm_num) le_rfl u).congr
    (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), rpow_q2_eq_six (abs_nonneg _) hp2]

private lemma gns_explicit_bound_interior {p : ℝ} (hp2 : 2 < p) (hp6 : p < 6) (u : H1R3) :
    lpIntegral p u ≤
      sobolevBestConstS ^ (-(betaP p * p / 2)) *
        ‖TauCeti.W1p.value u.1‖ ^ ((1 - betaP p) * p) *
        ‖TauCeti.W1p.gradient u.1‖ ^ (betaP p * p) := by
  have hp0 : 0 < p := by linarith
  let uf : R3 → ℝ := TauCeti.W1p.value u.1
  let q₁ : ℝ := 4 / (6 - p)
  let q₂ : ℝ := 4 / (p - 2)
  have hq₁_gt1 : 1 < q₁ := by dsimp [q₁]; rw [one_lt_div (by linarith)]; linarith
  have hconj : q₁.HolderConjugate q₂ := by
    rw [Real.holderConjugate_iff]
    refine ⟨hq₁_gt1, ?_⟩
    dsimp [q₁, q₂]; field_simp; ring
  have ha_eq : (1 - betaP p) * p = (6 - p) / 2 := by
    rw [betaP_def]; field_simp [hp0.ne']; ring
  have hhold := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hconj
    (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    (gns_memLp_q1 hp6 u) (gns_memLp_q2 hp2 u)
  have hprod_ae : (fun x : R3 ↦ |TauCeti.W1p.value u.1 x| ^ p) =ᵐ[volume]
      fun x : R3 ↦ |uf x| ^ ((6 - p) / 2) * |uf x| ^ (3 * (p - 2) / 2) :=
    Eventually.of_forall fun x ↦ abs_rpow_split hp2 hp6 (TauCeti.W1p.value u.1 x)
  have hI2 : (∫ x : R3, (|uf x| ^ ((6 - p) / 2)) ^ q₁) ^ (1 / q₁) =
      ‖TauCeti.W1p.value u.1‖ ^ ((6 - p) / 2) := by
    have hpow : (fun x : R3 ↦ (|uf x| ^ ((6 - p) / 2)) ^ q₁) =ᵐ[volume]
        fun x : R3 ↦ |uf x| ^ (2 : ℝ) :=
      Eventually.of_forall fun x ↦ rpow_q1_eq_two (abs_nonneg _) hp6
    have h2_eq : ∫ x : R3, |uf x| ^ (2 : ℝ) = ‖TauCeti.W1p.value u.1‖ ^ 2 := by
      rw [← l2NormSq_def, l2NormSq_eq_lpIntegral_two, lpIntegral_def]
    have h_int_eq : ∫ x : R3, (|uf x| ^ ((6 - p) / 2)) ^ q₁ = ‖TauCeti.W1p.value u.1‖ ^ 2 :=
      (integral_congr_ae hpow).trans h2_eq
    calc (∫ x : R3, (|uf x| ^ ((6 - p) / 2)) ^ q₁) ^ (1 / q₁)
        = (‖TauCeti.W1p.value u.1‖ ^ (2 : ℕ)) ^ (1 / q₁) := congrArg (· ^ (1 / q₁)) h_int_eq
      _ = ‖TauCeti.W1p.value u.1‖ ^ (2 * (1 / q₁)) :=
          pow_two_rpow_eq (norm_nonneg (TauCeti.W1p.value u.1))
      _ = ‖TauCeti.W1p.value u.1‖ ^ ((6 - p) / 2) := by
          congr 1; dsimp [q₁]; field_simp; norm_num
  have hI6 : (∫ x : R3, (|uf x| ^ (3 * (p - 2) / 2)) ^ q₂) ^ (1 / q₂) =
      (lpIntegral 6 u) ^ ((p - 2) / 4) := by
    have hpow : (fun x : R3 ↦ (|uf x| ^ (3 * (p - 2) / 2)) ^ q₂) =ᵐ[volume]
        fun x : R3 ↦ |uf x| ^ (6 : ℝ) :=
      Eventually.of_forall fun x ↦ rpow_q2_eq_six (abs_nonneg _) hp2
    have h_int_eq : ∫ x : R3, (|uf x| ^ (3 * (p - 2) / 2)) ^ q₂ = lpIntegral 6 u :=
      (integral_congr_ae hpow).trans (lpIntegral_def 6 u).symm
    calc (∫ x : R3, (|uf x| ^ (3 * (p - 2) / 2)) ^ q₂) ^ (1 / q₂)
        = (lpIntegral 6 u) ^ (1 / q₂) := congrArg (· ^ (1 / q₂)) h_int_eq
      _ = (lpIntegral 6 u) ^ ((p - 2) / 4) := by
          congr 1; dsimp [q₂]; rw [one_div_div]
  calc lpIntegral p u = ∫ x : R3, |TauCeti.W1p.value u.1 x| ^ p := lpIntegral_def p u
    _ = ∫ x : R3, |uf x| ^ ((6 - p) / 2) * |uf x| ^ (3 * (p - 2) / 2) :=
        integral_congr_ae hprod_ae
    _ ≤ (∫ x : R3, (|uf x| ^ ((6 - p) / 2)) ^ q₁) ^ (1 / q₁) *
          (∫ x : R3, (|uf x| ^ (3 * (p - 2) / 2)) ^ q₂) ^ (1 / q₂) := hhold
    _ = ‖TauCeti.W1p.value u.1‖ ^ ((1 - betaP p) * p) * (lpIntegral 6 u) ^ ((p - 2) / 4) := by
        rw [hI2, hI6, ha_eq]
    _ ≤ ‖TauCeti.W1p.value u.1‖ ^ ((1 - betaP p) * p) *
          (sobolevBestConstS ^ (-(betaP p * p / 2)) *
            ‖TauCeti.W1p.gradient u.1‖ ^ (betaP p * p)) :=
        mul_le_mul_of_nonneg_left (gns_sobolev_rpow_bound hp2 u)
          (Real.rpow_nonneg (norm_nonneg (TauCeti.W1p.value u.1)) _)
    _ = _ := by ring

private lemma gns_explicit_bound {p : ℝ} (hp2 : 2 ≤ p) (hp6 : p ≤ 6) (u : H1R3) :
    lpIntegral p u ≤
      sobolevBestConstS ^ (-(betaP p * p / 2)) *
        ‖TauCeti.W1p.value u.1‖ ^ ((1 - betaP p) * p) *
        ‖TauCeti.W1p.gradient u.1‖ ^ (betaP p * p) := by
  rcases eq_or_lt_of_le hp2 with rfl | hp2_lt
  · have hb2 : betaP 2 = 0 := by simp [betaP_def]
    rw [hb2, zero_mul, show -(0 / 2 : ℝ) = 0 by norm_num, Real.rpow_zero, one_mul, sub_zero,
      one_mul, Real.rpow_zero, mul_one, Real.rpow_two, ← l2NormSq_def, ← l2NormSq_eq_lpIntegral_two]
  rcases eq_or_lt_of_le hp6 with rfl | hp6_lt
  · exact gns_explicit_bound_six u
  · exact gns_explicit_bound_interior hp2_lt hp6_lt u

/-- Best constant $C_p$ in the 3D Gagliardo–Nirenberg–Sobolev inequality (`\ref{GNS}`). -/
def gnsBestConst (p : ℝ) : ℝ :=
  sInf {C : ℝ | 0 ≤ C ∧ ∀ u : H1R3,
    lpIntegral p u ≤ C *
      ‖TauCeti.W1p.value u.1‖ ^ ((1 - betaP p) * p) *
      ‖TauCeti.W1p.gradient u.1‖ ^ (betaP p * p)}

theorem gnsBestConst_def (p : ℝ) :
    gnsBestConst p = sInf {C : ℝ | 0 ≤ C ∧ ∀ u : H1R3,
      lpIntegral p u ≤ C *
        ‖TauCeti.W1p.value u.1‖ ^ ((1 - betaP p) * p) *
        ‖TauCeti.W1p.gradient u.1‖ ^ (betaP p * p)} := by rfl

/-- Gagliardo–Nirenberg–Sobolev inequality (`\ref{GNS}`):
$\|u\|_p^p \le C_p \|u\|_2^{(1-\beta_p)p} \|\nabla u\|_2^{\beta_p p}$ for all
$u \in H^1(\mathbb{R}^3)$ and $2 \le p \le 6$. -/
theorem gns_inequality {p : ℝ} (hp2 : 2 ≤ p) (hp6 : p ≤ 6) (u : H1R3) :
    lpIntegral p u ≤ gnsBestConst p *
      ‖TauCeti.W1p.value u.1‖ ^ ((1 - betaP p) * p) *
      ‖TauCeti.W1p.gradient u.1‖ ^ (betaP p * p) := by
  let S_set : Set ℝ := {C : ℝ | 0 ≤ C ∧ ∀ v : H1R3,
    lpIntegral p v ≤ C *
      ‖TauCeti.W1p.value v.1‖ ^ ((1 - betaP p) * p) *
      ‖TauCeti.W1p.gradient v.1‖ ^ (betaP p * p)}
  have hne : S_set.Nonempty :=
    ⟨sobolevBestConstS ^ (-(betaP p * p / 2)),
      Real.rpow_nonneg sobolevBestConstS_pos.le _, gns_explicit_bound hp2 hp6⟩
  rw [gnsBestConst_def]
  change lpIntegral p u ≤ sInf S_set *
    ‖TauCeti.W1p.value u.1‖ ^ ((1 - betaP p) * p) *
    ‖TauCeti.W1p.gradient u.1‖ ^ (betaP p * p)
  let fac : ℝ := ‖TauCeti.W1p.value u.1‖ ^ ((1 - betaP p) * p) *
    ‖TauCeti.W1p.gradient u.1‖ ^ (betaP p * p)
  have hfac_nn : 0 ≤ fac := by positivity
  by_contra hlt
  push Not at hlt
  have hlt' : sInf S_set * fac < lpIntegral p u := by
    dsimp only [fac]; linarith
  have hfac_pos : 0 < fac := by
    rcases eq_or_lt_of_le hfac_nn with h0 | hpos
    · have hzero := hne.some_mem.2 u
      have hzero' : lpIntegral p u ≤ hne.some * fac := by
        dsimp only [fac]; linarith
      have hinf_nn : 0 ≤ sInf S_set := le_csInf hne fun _ hC ↦ hC.1
      rw [← h0, mul_zero] at hzero' hlt'
      linarith
    · exact hpos
  have hlt_div : sInf S_set < lpIntegral p u / fac := by
    rw [lt_div_iff₀ hfac_pos]; exact hlt'
  obtain ⟨C, hC_mem, hC_lt⟩ := exists_lt_of_csInf_lt hne hlt_div
  have hC_ge := hC_mem.2 u
  have hC_ge' : lpIntegral p u ≤ C * fac := by
    dsimp only [fac]; linarith
  rw [lt_div_iff₀ hfac_pos] at hC_lt
  linarith

theorem gnsBestConst_pos {p : ℝ} (hp2 : 2 ≤ p) (hp6 : p ≤ 6) : 0 < gnsBestConst p := by
  have hp0 : 0 < p := by linarith
  obtain ⟨u, hu⟩ := TauCeti.W1p0.exists_value_ne_zero (mu := volume) (Omega := (⊤ : Opens R3))
    (p := 2) ⟨0, trivial⟩
  have hval_pos : 0 < ‖TauCeti.W1p.value u.1‖ := norm_pos_iff.mpr hu
  have hgrad_pos : 0 < ‖TauCeti.W1p.gradient u.1‖ := by
    by_contra hle
    push Not at hle
    have hg0 : ‖TauCeti.W1p.gradient u.1‖ = 0 := le_antisymm hle (norm_nonneg _)
    have hd0 : d12OfH1R3 u = 0 := by
      rw [← norm_eq_zero, norm_d12OfH1R3, hg0]
    have hv6_0 : value6OfH1R3 u = 0 := by
      rw [value6OfH1R3_def, ContinuousLinearMap.comp_apply, hd0, map_zero]
    have hae0 : (TauCeti.W1p.value u.1 : R3 → ℝ) =ᵐ[volume] 0 :=
      (value6OfH1R3_ae_eq u).symm.trans (by
        rw [hv6_0]
        exact ae_eq_top_iff.mp (Lp.coeFn_zero ℝ 6 _))
    have hu0 : TauCeti.W1p.value u.1 = 0 :=
      Lp.ext (ae_eq_top_iff.mpr (hae0.trans (ae_eq_top_iff.mp (Lp.coeFn_zero _ _ _)).symm))
    exact hu hu0
  have hint_pos : 0 < lpIntegral p u := by
    by_contra hle
    push Not at hle
    have h0 : lpIntegral p u = 0 := le_antisymm hle (lpIntegral_nonneg p u)
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
      (integrable_abs_rpow_of_two_le_six hp2 hp6 u)).mp h0
    have hval0 : TauCeti.W1p.value u.1 = 0 := by
      apply Lp.ext
      apply ae_eq_top_iff.mpr
      filter_upwards [hae0, ae_eq_top_iff.mp (Lp.coeFn_zero ℝ 2
        ((volume : Measure R3).restrict ((⊤ : Opens R3) : Set R3)))] with x hx hz
      rw [hz, Pi.zero_apply]
      by_contra hne
      exact (Real.rpow_pos_of_pos (abs_pos.mpr hne) p).ne' hx
    exact hu hval0
  have hfac_pos : 0 < ‖TauCeti.W1p.value u.1‖ ^ ((1 - betaP p) * p) *
      ‖TauCeti.W1p.gradient u.1‖ ^ (betaP p * p) :=
    mul_pos (Real.rpow_pos_of_pos hval_pos _) (Real.rpow_pos_of_pos hgrad_pos _)
  have hg := gns_inequality hp2 hp6 u
  by_contra hle
  push Not at hle
  have hgnn : gnsBestConst p = 0 := le_antisymm hle (by
    rw [gnsBestConst_def]
    exact le_csInf
      ⟨sobolevBestConstS ^ (-(betaP p * p / 2)),
        Real.rpow_nonneg sobolevBestConstS_pos.le _, gns_explicit_bound hp2 hp6⟩
      fun _ hC ↦ hC.1)
  rw [hgnn, zero_mul, zero_mul] at hg
  linarith

theorem gns_inequality_sq {p : ℝ} (hp2 : 2 ≤ p) (hp6 : p ≤ 6) (u : H1R3) :
    lpIntegral p u ≤ gnsBestConst p *
      l2NormSq u ^ ((1 - betaP p) * p / 2) * gradNormSq u ^ (betaP p * p / 2) := by
  have h := gns_inequality hp2 hp6 u
  have h1 : ‖TauCeti.W1p.value u.1‖ ^ ((1 - betaP p) * p) =
      l2NormSq u ^ ((1 - betaP p) * p / 2) := by
    rw [l2NormSq_def, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]
    congr 1; ring
  have h2 : ‖TauCeti.W1p.gradient u.1‖ ^ (betaP p * p) =
      gradNormSq u ^ (betaP p * p / 2) := by
    rw [gradNormSq_def, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]
    congr 1; ring
  rwa [← h1, ← h2]

end SobolevInstantonGNS

end Papers.arxiv_2103_07174
