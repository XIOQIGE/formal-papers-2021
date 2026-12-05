module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John T. Griesmer, "Bohr Neighborhoods in
   Generalized Difference Sets", arXiv:2108.01302, https://arxiv.org/abs/2108.01302, DOI:
   https://doi.org/10.37236/10622. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Papers.arxiv_2108_01302.BohrNeighborhood
public import Papers.arxiv_2108_01302.FolnerDensity

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Pi
import Papers.arxiv_2108_01302.GroupRotation

/-!
# Real-Valued Rotation Integral Averages and Haar Multilinear Convolutions

Formalization of real-valued finite-product Følner integral convergence along compact abelian
group rotations and Haar multilinear convolutions (uniform almost periodicity and positivity at
`0`) for John T. Griesmer, *Bohr neighborhoods in generalized difference sets*
(`BohrNhoodsGeneralDiffs.tex`, lines 148, 155–163, 229, 465–470).

## Main declarations

* **Real-valued rotation integral averages**:
  `tendsto_folnerAverage_integral_finProd_groupRotation`,
  `tendsto_folnerAverage_integral_prod_groupRotation`,
  `tendsto_folnerAverage_integral_prod_groupRotation_swap`.
* **Haar multilinear convolutions**:
  `haarMultilinearConv`, `haarMultilinearConv_def`,
  `haarMultilinearConv_nonneg`, `haarMultilinearConv_le_one`,
  `haarMultilinearConv_zero`, `haarMultilinearConv_succ`,
  `isUniformlyAlmostPeriodic_haarMultilinearConv`,
  `haarMultilinearConv_zero_pos`.

## Source correspondence

In `BohrNhoodsGeneralDiffs.tex`:

* `\label{eqn:KroneckerBirkhoff}` (lines 465–470):
  `tendsto_folnerAverage_integral_finProd_groupRotation`,
  `tendsto_folnerAverage_integral_prod_groupRotation`,
  `tendsto_folnerAverage_integral_prod_groupRotation_swap`.
* Proof of `\label{thm:GeneralBogoliouboff}` and `\label{lem:Reduction}` (lines 148, 155–163, 229):
  `haarMultilinearConv`, `haarMultilinearConv_def`,
  `haarMultilinearConv_nonneg`, `haarMultilinearConv_le_one`,
  `haarMultilinearConv_zero`, `haarMultilinearConv_succ`,
  `isUniformlyAlmostPeriodic_haarMultilinearConv`,
  `haarMultilinearConv_zero_pos`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set Topology
open scoped BigOperators ENNReal Pointwise symmDiff

namespace Papers.arxiv_2108_01302

/-! ### 1. Real-Valued Finite-Product Rotation Integral Averages -/

section RealIntegralAverages

variable {G K : Type*} [AddCommGroup G] [AddCommGroup K] [TopologicalSpace K]
  [IsTopologicalAddGroup K] [MeasurableSpace K] [BorelSpace K]

private lemma integral_finProd_sub_trig_bound [CompactSpace K]
    (m : Measure K) [m.IsAddHaarMeasure] [IsProbabilityMeasure m]
    {d : ℕ} {f p : Fin d → K → ℂ} (hf_meas : ∀ i, Measurable (f i))
    (hp_cont : ∀ i, Continuous (p i)) {M : ℝ} (hM : 0 ≤ M)
    (hf_bd : ∀ i k, ‖f i k‖ ≤ M) (hp_bd : ∀ i k, ‖p i k‖ ≤ M) (u : Fin d → K) :
    ‖(∫ k : K, (∏ i : Fin d, f i (k + u i)) ∂m) -
      (∫ k : K, (∏ i : Fin d, p i (k + u i)) ∂m)‖ ≤
      M ^ (d - 1) * ∑ i : Fin d, ∫ k : K, ‖f i k - p i k‖ ∂m := by
  have hf_int : Integrable (fun k : K ↦ ∏ i : Fin d, f i (k + u i)) m := by
    have hmeas : Measurable (fun k : K ↦ ∏ i : Fin d, f i (k + u i)) :=
      Finset.measurable_prod Finset.univ fun i _ ↦
        (hf_meas i).comp (continuous_id.add continuous_const).measurable
    refine Integrable.of_bound hmeas.aestronglyMeasurable (M ^ d) (Eventually.of_forall fun k ↦ ?_)
    rw [norm_prod]
    calc ∏ i : Fin d, ‖f i (k + u i)‖ ≤ ∏ _i : Fin d, M := by
          gcongr with i
          exact hf_bd i (k + u i)
      _ = M ^ d := by simp
  have hp_int : Integrable (fun k : K ↦ ∏ i : Fin d, p i (k + u i)) m :=
    (continuous_finsetProd Finset.univ fun i _ ↦
      (hp_cont i).comp (continuous_id.add continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hterm_int : ∀ i : Fin d, Integrable (fun k : K ↦ ‖f i (k + u i) - p i (k + u i)‖) m := by
    intro i
    have hmeas : Measurable (fun k : K ↦ ‖f i (k + u i) - p i (k + u i)‖) :=
      (((hf_meas i).comp (continuous_id.add continuous_const).measurable).sub
        ((hp_cont i).measurable.comp (continuous_id.add continuous_const).measurable)).norm
    refine Integrable.of_bound hmeas.aestronglyMeasurable (2 * M) (Eventually.of_forall fun k ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact (norm_sub_le _ _).trans (by linarith [hf_bd i (k + u i), hp_bd i (k + u i)])
  rw [← integral_sub hf_int hp_int]
  calc ‖∫ k : K, ((∏ i : Fin d, f i (k + u i)) - (∏ i : Fin d, p i (k + u i))) ∂m‖
      ≤ ∫ k : K, ‖(∏ i : Fin d, f i (k + u i)) - (∏ i : Fin d, p i (k + u i))‖ ∂m :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ k : K, M ^ (d - 1) * ∑ i : Fin d, ‖f i (k + u i) - p i (k + u i)‖ ∂m :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          ((integrable_finsetSum Finset.univ fun i _ ↦ hterm_int i).const_mul _)
          (Eventually.of_forall fun k ↦
            norm_fin_prod_sub_prod_le hM (fun i ↦ hf_bd i _) (fun i ↦ hp_bd i _))
    _ = M ^ (d - 1) * ∑ i : Fin d, ∫ k : K, ‖f i (k + u i) - p i (k + u i)‖ ∂m := by
        rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hterm_int i]
    _ = M ^ (d - 1) * ∑ i : Fin d, ∫ k : K, ‖f i k - p i k‖ ∂m := by
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hcomm : (fun k : K ↦ ‖f i (k + u i) - p i (k + u i)‖) =
            fun k : K ↦ ‖f i (u i + k) - p i (u i + k)‖ := by
          ext k; rw [add_comm]
        rw [hcomm]
        exact integral_add_left_eq_self (fun k : K ↦ ‖f i k - p i k‖) (u i)

private lemma exists_trigPoly_approx_finProd [CompactSpace K] [T2Space K]
    (m : Measure K) [m.IsAddHaarMeasure] [IsProbabilityMeasure m]
    {d : ℕ} {f : Fin d → K → ℂ} (hf_meas : ∀ i, Measurable (f i))
    {M : ℝ} (_hM : 0 ≤ M) (hf_bd : ∀ i k, ‖f i k‖ ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : Fin d → ℕ) (a : ∀ i, Fin (N i) → ℂ)
      (χ : ∀ i, Fin (N i) → (Multiplicative K →ₜ* Circle)),
      ∀ u : Fin d → K,
        ‖(∫ k : K, (∏ i : Fin d, f i (k + u i)) ∂m) -
          (∫ k : K, (∏ i : Fin d,
            ∑ j : Fin (N i), a i j * (χ i j (Multiplicative.ofAdd (k + u i)) : ℂ)) ∂m)‖ < ε := by
  let M₀ : ℝ := max 1 M
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let M' : ℝ := 2 * M₀ + 1
  have hM'_pos : 0 < M' := by linarith
  have hC_pos : 0 < (d : ℝ) * M' ^ (d - 1) + 1 := by positivity
  let δ : ℝ := ε / (2 * ((d : ℝ) * M' ^ (d - 1) + 1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hf_top : ∀ i : Fin d, MemLp (f i) ⊤ m := fun i ↦
    memLp_top_of_bound (hf_meas i).aestronglyMeasurable M (Eventually.of_forall (hf_bd i))
  have hfM₀ : ∀ i : Fin d, ∀ᵐ k ∂m, ‖f i k‖ ≤ M₀ := fun i ↦
    Eventually.of_forall fun k ↦ (hf_bd i k).trans (le_max_right _ _)
  obtain ⟨N, a, χ, hp_cont, hpM', -, -, hL1_le⟩ :=
    exists_trigPoly_approx_finFamily m hf_top hM₀_pos hfM₀ hδ
  let p : Fin d → K → ℂ := fun i k ↦ ∑ j : Fin (N i), a i j * (χ i j (Multiplicative.ofAdd k) : ℂ)
  have hfM' : ∀ i k, ‖f i k‖ ≤ M' := fun i k ↦
    (hf_bd i k).trans (by have := le_max_right (1 : ℝ) M; dsimp only [M']; linarith)
  refine ⟨N, a, χ, fun u ↦ ?_⟩
  have hbd := integral_finProd_sub_trig_bound m hf_meas hp_cont hM'_pos.le hfM' hpM' u
  have hsum_le : ∑ i : Fin d, ∫ k : K, ‖f i k - p i k‖ ∂m ≤ (d : ℝ) * (2 * δ) := by
    calc ∑ i : Fin d, ∫ k : K, ‖f i k - p i k‖ ∂m
        ≤ ∑ _i : Fin d, (2 * δ) := Finset.sum_le_sum fun i _ ↦ hL1_le i
      _ = (d : ℝ) * (2 * δ) := by simp
  have hlt : M' ^ (d - 1) * ((d : ℝ) * (2 * δ)) < ε := by
    have h1 : M' ^ (d - 1) * ((d : ℝ) * (2 * δ)) = 2 * ((d : ℝ) * M' ^ (d - 1)) * δ := by ring
    rw [h1]
    have h2 : (d : ℝ) * M' ^ (d - 1) < (d : ℝ) * M' ^ (d - 1) + 1 := lt_add_one _
    calc 2 * ((d : ℝ) * M' ^ (d - 1)) * δ
        < 2 * ((d : ℝ) * M' ^ (d - 1) + 1) * δ := by nlinarith
      _ = ε := by dsimp only [δ]; field_simp [hC_pos.ne']
  exact hbd.trans_lt ((mul_le_mul_of_nonneg_left hsum_le (pow_nonneg hM'_pos.le _)).trans_lt hlt)

omit [IsTopologicalAddGroup K] in
private lemma integral_trigPoly_finProd_expand [CompactSpace K]
    (m : Measure K) [m.IsAddHaarMeasure]
    {d : ℕ} (N : Fin d → ℕ) (a : ∀ i, Fin (N i) → ℂ)
    (χ : ∀ i, Fin (N i) → (Multiplicative K →ₜ* Circle)) (u : Fin d → K) :
    ∫ k : K, (∏ i : Fin d,
        ∑ j : Fin (N i), a i j * (χ i j (Multiplicative.ofAdd (k + u i)) : ℂ)) ∂m =
      ∑ σ : (∀ i : Fin d, Fin (N i)),
        (∏ i : Fin d, a i (σ i)) *
          (∫ k : K, ((∏ i : Fin d, χ i (σ i)) (Multiplicative.ofAdd k) : ℂ) ∂m) *
          ∏ i : Fin d, (χ i (σ i) (Multiplicative.ofAdd (u i)) : ℂ) := by
  have hfun : ∀ k : K,
      (∏ i : Fin d, ∑ j : Fin (N i), a i j * (χ i j (Multiplicative.ofAdd (k + u i)) : ℂ)) =
      ∑ σ : (∀ i : Fin d, Fin (N i)),
        (∏ i : Fin d, a i (σ i)) * (∏ i : Fin d, (χ i (σ i) (Multiplicative.ofAdd (u i)) : ℂ)) *
          ((∏ i : Fin d, χ i (σ i)) (Multiplicative.ofAdd k) : ℂ) := by
    intro k
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have h1 : ∀ i : Fin d,
        a i (σ i) * (χ i (σ i) (Multiplicative.ofAdd (k + u i)) : ℂ) =
        a i (σ i) * (χ i (σ i) (Multiplicative.ofAdd (u i)) : ℂ) *
          (χ i (σ i) (Multiplicative.ofAdd k) : ℂ) := fun i ↦ by
      rw [ofAdd_add, map_mul, Circle.coe_mul]; ring
    simp_rw [h1, Finset.prod_mul_distrib]
    congr 1
    rw [coe_finset_prod_char]
  simp_rw [hfun]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [integral_const_mul]; ring
  · intro σ _
    exact (continuous_const.mul (continuous_subtype_val.comp
      ((map_continuous (∏ i : Fin d, χ i (σ i))).comp
        continuous_ofAdd))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma continuous_integral_finProd_comp_add [CompactSpace K] [T2Space K]
    {X : Type*} [TopologicalSpace X]
    (m : Measure K) [m.IsAddHaarMeasure] [IsProbabilityMeasure m]
    {d : ℕ} (sh : Fin d → X → K) (hsh : ∀ i, Continuous (sh i))
    {f : Fin d → K → ℂ} (hf_meas : ∀ i, Measurable (f i))
    {M : ℝ} (hM : 0 ≤ M) (hf_bd : ∀ i k, ‖f i k‖ ≤ M) :
    Continuous (fun x : X ↦ ∫ k : K, (∏ i : Fin d, f i (k + sh i x)) ∂m) := by
  refine continuous_iff_continuousAt.mpr fun x₀ ↦ ?_
  rw [ContinuousAt, Metric.nhds_basis_ball.tendsto_right_iff]
  intro ε hε
  obtain ⟨N, a, χ, happrox⟩ := exists_trigPoly_approx_finProd m hf_meas hM hf_bd
    (by positivity : 0 < ε / 3)
  let Φp : X → ℂ := fun x ↦ ∫ k : K, (∏ i : Fin d,
    ∑ j : Fin (N i), a i j * (χ i j (Multiplicative.ofAdd (k + sh i x)) : ℂ)) ∂m
  have hΦp_cont : Continuous Φp := by
    have hEq : Φp = fun x : X ↦
        ∑ σ : (∀ i : Fin d, Fin (N i)),
          (∏ i : Fin d, a i (σ i)) *
            (∫ k : K, ((∏ i : Fin d, χ i (σ i)) (Multiplicative.ofAdd k) : ℂ) ∂m) *
            ∏ i : Fin d, (χ i (σ i) (Multiplicative.ofAdd (sh i x)) : ℂ) := by
      ext x
      exact integral_trigPoly_finProd_expand m N a χ (fun i ↦ sh i x)
    rw [hEq]
    exact continuous_finsetSum Finset.univ fun σ _ ↦
      continuous_const.mul (continuous_finsetProd Finset.univ fun i _ ↦
        continuous_subtype_val.comp ((map_continuous (χ i (σ i))).comp
          (continuous_ofAdd.comp (hsh i))))
  have hev := Metric.nhds_basis_ball.tendsto_right_iff.mp
    (hΦp_cont.continuousAt (x := x₀)) (ε / 3) (by positivity)
  filter_upwards [hev] with x hx
  simp only [Metric.mem_ball, dist_eq_norm] at hx ⊢
  let Φf : X → ℂ := fun y ↦ ∫ k : K, (∏ i : Fin d, f i (k + sh i y)) ∂m
  have h1 : ‖Φf x - Φp x‖ < ε / 3 := happrox (fun i ↦ sh i x)
  have h2 : ‖Φp x₀ - Φf x₀‖ < ε / 3 := by
    rw [norm_sub_rev]; exact happrox (fun i ↦ sh i x₀)
  have hsplit : Φf x - Φf x₀ = (Φf x - Φp x) + (Φp x - Φp x₀) + (Φp x₀ - Φf x₀) := by ring
  rw [hsplit]
  calc ‖(Φf x - Φp x) + (Φp x - Φp x₀) + (Φp x₀ - Φf x₀)‖
      ≤ ‖(Φf x - Φp x) + (Φp x - Φp x₀)‖ + ‖Φp x₀ - Φf x₀‖ := norm_add_le _ _
    _ ≤ ‖Φf x - Φp x‖ + ‖Φp x - Φp x₀‖ + ‖Φp x₀ - Φf x₀‖ := by
        linarith [norm_add_le (Φf x - Φp x) (Φp x - Φp x₀)]
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-- **Real-valued finite-product Følner integral convergence**: for bounded measurable functions
`f : Fin d → K → ℝ`, base shifts `x : Fin d → K`, integer weights `c : Fin d → ℤ`, dense-image
`ρ : G →+ K`, and a Følner sequence `F`, the Følner averages of
`∫ k, ∏ i, f i (k + x i + c i • ρ g) ∂m` converge to `∫ s, ∫ k, ∏ i, f i (k + x i + c i • s) ∂m ∂m`.
-/
theorem tendsto_folnerAverage_integral_finProd_groupRotation [CompactSpace K] [T2Space K]
    (m : Measure K) [m.IsAddHaarMeasure] [IsProbabilityMeasure m]
    {ρ : G →+ K} (hρ : DenseRange ρ) {F : ℕ → Finset G} (hF : IsFolnerSeq F)
    {d : ℕ} (x : Fin d → K) (c : Fin d → ℤ)
    {f : Fin d → K → ℝ} (hf_meas : ∀ i, Measurable (f i))
    {M : ℝ} (hM : 0 ≤ M) (hf_bd : ∀ i k, |f i k| ≤ M) :
    Tendsto
      (fun n ↦ (((F n).card : ℝ)⁻¹) *
        ∑ g ∈ F n, ∫ k : K, (∏ i : Fin d, f i (k + x i + c i • ρ g)) ∂m)
      atTop
      (𝓝 (∫ s : K, ∫ k : K, (∏ i : Fin d, f i (k + x i + c i • s)) ∂m ∂m)) := by
  let fc : Fin d → K → ℂ := fun i k ↦ (f i k : ℂ)
  let sh : Fin d → K → K := fun i s ↦ x i + c i • s
  have hsh_cont : ∀ i : Fin d, Continuous (sh i) := fun i ↦
    continuous_const.add (continuous_zsmul (c i))
  have hfc_meas : ∀ i : Fin d, Measurable (fc i) := fun i ↦
    Complex.continuous_ofReal.measurable.comp (hf_meas i)
  have hfc_bd : ∀ i k, ‖fc i k‖ ≤ M := fun i k ↦ by
    simpa [fc, Complex.norm_real] using hf_bd i k
  let φ : C(K, ℂ) :=
    ⟨fun s ↦ ∫ k : K, (∏ i : Fin d, fc i (k + sh i s)) ∂m,
      continuous_integral_finProd_comp_add m sh hsh_cont hfc_meas hM hfc_bd⟩
  have hφ_eq : ∀ s : K, φ s = ((∫ k : K, (∏ i : Fin d, f i (k + x i + c i • s)) ∂m : ℝ) : ℂ) := by
    intro s
    change ∫ k : K, (∏ i : Fin d, (f i (k + (x i + c i • s)) : ℂ)) ∂m = _
    have hprod : (fun k : K ↦ ∏ i : Fin d, (f i (k + (x i + c i • s)) : ℂ)) =
        fun k : K ↦ ((∏ i : Fin d, f i (k + x i + c i • s) : ℝ) : ℂ) := by
      ext k
      rw [Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun i _ ↦ by rw [add_assoc]
    rw [hprod]
    exact integral_ofReal
  have hlim := (Complex.continuous_re.tendsto _).comp
    (tendsto_folnerAverage_continuous_groupRotation m hρ hF φ)
  have hre_lhs : (fun n ↦ ((((F n).card : ℂ)⁻¹) * ∑ g ∈ F n, φ (ρ g)).re) =
      fun n ↦ (((F n).card : ℝ)⁻¹) *
        ∑ g ∈ F n, ∫ k : K, (∏ i : Fin d, f i (k + x i + c i • ρ g)) ∂m := by
    ext n
    simp_rw [hφ_eq]
    rw [← Complex.ofReal_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have hre_rhs : (∫ s : K, φ s ∂m).re =
      ∫ s : K, ∫ k : K, (∏ i : Fin d, f i (k + x i + c i • s)) ∂m ∂m := by
    simp_rw [hφ_eq]
    have h : ∫ s : K, ((∫ k : K, (∏ i : Fin d, f i (k + x i + c i • s)) ∂m : ℝ) : ℂ) ∂m =
        ((∫ s : K, ∫ k : K, (∏ i : Fin d, f i (k + x i + c i • s)) ∂m ∂m : ℝ) : ℂ) :=
      integral_ofReal
    rw [h, Complex.ofReal_re]
  simpa only [Function.comp_def, hre_lhs, hre_rhs] using hlim

/-- **Three-factor real-valued Følner integral convergence** (`∫ s, ∫ k` order): given bounded
measurable `w u v : K → ℝ`, integer weights `a b : ℤ`, base shift `x₀ : K`, dense-image
`ρ : G →+ K`, and a Følner sequence `F`, the Følner averages of
`∫ k, w k * u (k + x₀ + a • ρ g) * v (k + b • ρ g) ∂m` converge to
`∫ s, ∫ k, w k * u (k + x₀ + a • s) * v (k + b • s) ∂m ∂m`. -/
theorem tendsto_folnerAverage_integral_prod_groupRotation [CompactSpace K] [T2Space K]
    (m : Measure K) [m.IsAddHaarMeasure] [IsProbabilityMeasure m]
    {ρ : G →+ K} (hρ : DenseRange ρ) {F : ℕ → Finset G} (hF : IsFolnerSeq F)
    {w u v : K → ℝ} (hw : Measurable w) (hu : Measurable u) (hv : Measurable v)
    {M : ℝ} (hM : 0 ≤ M) (hwM : ∀ k, |w k| ≤ M) (huM : ∀ k, |u k| ≤ M) (hvM : ∀ k, |v k| ≤ M)
    (a b : ℤ) (x₀ : K) :
    Tendsto
      (fun n ↦ (((F n).card : ℝ)⁻¹) *
        ∑ g ∈ F n, ∫ k : K, w k * u (k + x₀ + a • ρ g) * v (k + b • ρ g) ∂m)
      atTop
      (𝓝 (∫ s : K, ∫ k : K, w k * u (k + x₀ + a • s) * v (k + b • s) ∂m ∂m)) := by
  let x : Fin 3 → K := ![0, x₀, 0]
  let c : Fin 3 → ℤ := ![0, a, b]
  let f : Fin 3 → K → ℝ := ![w, u, v]
  have hf_meas : ∀ i : Fin 3, Measurable (f i) :=
    Fin.cases hw (Fin.cases hu (Fin.cases hv fun i ↦ Fin.elim0 i))
  have hf_bd : ∀ (i : Fin 3) (k : K), |f i k| ≤ M := fun i k ↦
    match i with
    | ⟨0, _⟩ => hwM k
    | ⟨1, _⟩ => huM k
    | ⟨2, _⟩ => hvM k
  have hprod_eq : ∀ (s k : K),
      (∏ i : Fin 3, f i (k + x i + c i • s)) = w k * u (k + x₀ + a • s) * v (k + b • s) := by
    intro s k
    rw [Fin.prod_univ_three]
    simp [f, x, c]
  have hlim := tendsto_folnerAverage_integral_finProd_groupRotation m hρ hF x c hf_meas hM hf_bd
  simpa only [hprod_eq] using hlim

/-- **Three-factor real-valued Følner integral convergence** (`∫ k, ∫ s` Fubini-swapped order under
`[MeasurableAdd₂ K]`): the Følner averages of
`∫ k, w k * u (k + x₀ + a • ρ g) * v (k + b • ρ g) ∂m` converge to
`∫ k, ∫ s, w k * u (k + x₀ + a • s) * v (k + b • s) ∂m ∂m`. -/
theorem tendsto_folnerAverage_integral_prod_groupRotation_swap [CompactSpace K] [T2Space K]
    [MeasurableAdd₂ K]
    (m : Measure K) [m.IsAddHaarMeasure] [IsProbabilityMeasure m]
    {ρ : G →+ K} (hρ : DenseRange ρ) {F : ℕ → Finset G} (hF : IsFolnerSeq F)
    {w u v : K → ℝ} (hw : Measurable w) (hu : Measurable u) (hv : Measurable v)
    {M : ℝ} (hM : 0 ≤ M) (hwM : ∀ k, |w k| ≤ M) (huM : ∀ k, |u k| ≤ M) (hvM : ∀ k, |v k| ≤ M)
    (a b : ℤ) (x₀ : K) :
    Tendsto
      (fun n ↦ (((F n).card : ℝ)⁻¹) *
        ∑ g ∈ F n, ∫ k : K, w k * u (k + x₀ + a • ρ g) * v (k + b • ρ g) ∂m)
      atTop
      (𝓝 (∫ k : K, ∫ s : K, w k * u (k + x₀ + a • s) * v (k + b • s) ∂m ∂m)) := by
  have hlim := tendsto_folnerAverage_integral_prod_groupRotation m hρ hF hw hu hv hM
    hwM huM hvM a b x₀
  have hint : Integrable
      (fun p : K × K ↦ w p.1 * u (p.1 + x₀ + a • p.2) * v (p.1 + b • p.2)) (m.prod m) := by
    have hmeas : Measurable
        (fun p : K × K ↦ w p.1 * u (p.1 + x₀ + a • p.2) * v (p.1 + b • p.2)) :=
      ((hw.comp measurable_fst).mul
        (hu.comp ((measurable_fst.add measurable_const).add
          ((continuous_zsmul a).measurable.comp measurable_snd)))).mul
        (hv.comp (measurable_fst.add ((continuous_zsmul b).measurable.comp measurable_snd)))
    refine Integrable.of_bound hmeas.aestronglyMeasurable (M ^ 3) (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs]
    calc |w p.1 * u (p.1 + x₀ + a • p.2) * v (p.1 + b • p.2)|
        = |w p.1| * (|u (p.1 + x₀ + a • p.2)| * |v (p.1 + b • p.2)|) := by
            rw [abs_mul, abs_mul, mul_assoc]
      _ ≤ M * (M * M) :=
          mul_le_mul (hwM _) (mul_le_mul (huM _) (hvM _) (abs_nonneg _) hM)
            (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hM
      _ = M ^ 3 := by ring
  have hint_swap :
      Integrable (Function.uncurry fun s k ↦ w k * u (k + x₀ + a • s) * v (k + b • s))
        (m.prod m) := hint.swap
  rwa [integral_integral_swap hint_swap] at hlim

end RealIntegralAverages

/-! ### 2. Haar Multilinear Convolutions: Almost Periodicity and Positivity at Zero -/

section HaarMultilinearConvolution

/-- The Haar multilinear convolution $\varphi(t)$ along a homomorphism $\rho : G \to K$, weights
$c : \mathrm{Fin}(d + 1) \to \mathbb{Z}$, and functions
$f : \mathrm{Fin}(d + 1) \to K \to \mathbb{R}$, defined by
$$\varphi(t) = \int_{K^d} \int_K f_d\bigl(k + \rho(t) - \sum_{i < d} c_i s_i\bigr)
  \prod_{i < d} f_i(k + c_d s_i)\,dm(k)\,dm^{\otimes d}(s).$$ -/
def haarMultilinearConv {G K : Type*} [AddCommGroup G] [AddCommGroup K]
    [MeasurableSpace K] (m : Measure K) (ρ : G →+ K) {d : ℕ} (c : Fin (d + 1) → ℤ)
    (f : Fin (d + 1) → K → ℝ) (t : G) : ℝ :=
  ∫ s : Fin d → K, ∫ k : K,
    f (Fin.last d) (k + ρ t - ∑ i : Fin d, c i.castSucc • s i) *
      ∏ i : Fin d, f i.castSucc (k + c (Fin.last d) • s i) ∂m ∂(Measure.pi fun _ : Fin d ↦ m)

/-- Unfolding identity for `haarMultilinearConv`. -/
theorem haarMultilinearConv_def {G K : Type*} [AddCommGroup G] [AddCommGroup K]
    [MeasurableSpace K] (m : Measure K) (ρ : G →+ K) {d : ℕ} (c : Fin (d + 1) → ℤ)
    (f : Fin (d + 1) → K → ℝ) (t : G) :
    haarMultilinearConv m ρ c f t =
      ∫ s : Fin d → K, ∫ k : K,
        f (Fin.last d) (k + ρ t - ∑ i : Fin d, c i.castSucc • s i) *
          ∏ i : Fin d, f i.castSucc (k + c (Fin.last d) • s i) ∂m
        ∂(Measure.pi fun _ : Fin d ↦ m) := by rfl

/-- When all factors `f i` are nonnegative, `haarMultilinearConv m ρ c f t` is nonnegative. -/
theorem haarMultilinearConv_nonneg {G K : Type*} [AddCommGroup G] [AddCommGroup K]
    [MeasurableSpace K] (m : Measure K) (ρ : G →+ K) {d : ℕ} (c : Fin (d + 1) → ℤ)
    {f : Fin (d + 1) → K → ℝ} (hf : ∀ i k, 0 ≤ f i k) (t : G) :
    0 ≤ haarMultilinearConv m ρ c f t := by
  rw [haarMultilinearConv_def]
  exact integral_nonneg fun _ ↦ integral_nonneg fun _ ↦
    mul_nonneg (hf _ _) (Finset.prod_nonneg fun _ _ ↦ hf _ _)

/-- When `m` is a probability measure and each `f i` takes values in `[0, 1]`,
`haarMultilinearConv m ρ c f t ≤ 1`. -/
theorem haarMultilinearConv_le_one {G K : Type*} [AddCommGroup G] [AddCommGroup K]
    [MeasurableSpace K] (m : Measure K) [IsProbabilityMeasure m]
    (ρ : G →+ K) {d : ℕ} (c : Fin (d + 1) → ℤ)
    {f : Fin (d + 1) → K → ℝ}
    (hf_mem : ∀ i k, f i k ∈ Set.Icc 0 1) (t : G) :
    haarMultilinearConv m ρ c f t ≤ 1 := by
  rw [haarMultilinearConv_def]
  have hinner : ∀ s : Fin d → K,
      (∫ k : K, f (Fin.last d) (k + ρ t - ∑ i : Fin d, c i.castSucc • s i) *
        ∏ i : Fin d, f i.castSucc (k + c (Fin.last d) • s i) ∂m) ≤ 1 := by
    intro s
    calc (∫ k : K, f (Fin.last d) (k + ρ t - ∑ i : Fin d, c i.castSucc • s i) *
            ∏ i : Fin d, f i.castSucc (k + c (Fin.last d) • s i) ∂m)
        ≤ ∫ _k : K, (1 : ℝ) ∂m := by
          refine integral_mono_of_nonneg
            (Eventually.of_forall fun k ↦
              mul_nonneg (hf_mem _ _).1 (Finset.prod_nonneg fun i _ ↦ (hf_mem _ _).1))
            (integrable_const _) (Eventually.of_forall fun k ↦ ?_)
          dsimp only
          calc f (Fin.last d) (k + ρ t - ∑ i : Fin d, c i.castSucc • s i) *
                  ∏ i : Fin d, f i.castSucc (k + c (Fin.last d) • s i)
              ≤ 1 * ∏ _i : Fin d, (1 : ℝ) := by
                gcongr with i
                · exact Finset.prod_nonneg fun i _ ↦ (hf_mem _ _).1
                · exact (hf_mem _ _).2
                · exact fun i _ ↦ (hf_mem i.castSucc _).1
                · exact (hf_mem i.castSucc _).2
            _ = 1 := by simp
      _ = 1 := by simp
  calc ∫ s : Fin d → K, ∫ k : K,
          f (Fin.last d) (k + ρ t - ∑ i : Fin d, c i.castSucc • s i) *
            ∏ i : Fin d, f i.castSucc (k + c (Fin.last d) • s i) ∂m
          ∂(Measure.pi fun _ : Fin d ↦ m)
      ≤ ∫ _s : Fin d → K, (1 : ℝ) ∂(Measure.pi fun _ : Fin d ↦ m) :=
        integral_mono_of_nonneg
          (Eventually.of_forall fun s ↦ integral_nonneg fun k ↦
            mul_nonneg (hf_mem _ _).1 (Finset.prod_nonneg fun i _ ↦ (hf_mem _ _).1))
          (integrable_const _) (Eventually.of_forall hinner)
    _ = 1 := by simp

/-- For `d = 0`, `haarMultilinearConv` reduces to the single-variable Haar integral
`∫ k, f 0 (k + ρ t) ∂m`. -/
theorem haarMultilinearConv_zero {G K : Type*} [AddCommGroup G] [AddCommGroup K]
    [MeasurableSpace K] (m : Measure K) [IsProbabilityMeasure m]
    (ρ : G →+ K) (c : Fin 1 → ℤ) (f : Fin 1 → K → ℝ) (t : G) :
    haarMultilinearConv m ρ c f t = ∫ k : K, f 0 (k + ρ t) ∂m := by
  rw [haarMultilinearConv_def, integral_unique]
  simp

/-- Peeling off the last coordinate `y : K` of `s : Fin (d + 1) → K` in `haarMultilinearConv`
via Fubini's theorem on `Measure.pi`. -/
theorem haarMultilinearConv_succ {G K : Type*} [AddCommGroup G] [AddCommGroup K]
    [TopologicalSpace K] [IsTopologicalAddGroup K] [MeasurableSpace K] [BorelSpace K]
    [MeasurableAdd₂ K]
    (m : Measure K) [IsProbabilityMeasure m]
    (ρ : G →+ K) {d : ℕ} (c : Fin (d + 2) → ℤ)
    {f : Fin (d + 2) → K → ℝ} (hf_meas : ∀ i, Measurable (f i))
    {M : ℝ} (hM : 0 ≤ M) (hf_bd : ∀ i k, |f i k| ≤ M) (t : G) :
    haarMultilinearConv m ρ c f t =
      ∫ y : K, ∫ s : Fin d → K, ∫ k : K,
        f (Fin.last (d + 1))
          (k + ρ t - (∑ i : Fin d, c i.castSucc.castSucc • s i) - c (Fin.last d).castSucc • y) *
        (∏ i : Fin d, f i.castSucc.castSucc (k + c (Fin.last (d + 1)) • s i)) *
        f (Fin.last d).castSucc (k + c (Fin.last (d + 1)) • y)
        ∂m ∂(Measure.pi fun _ : Fin d ↦ m) ∂m := by
  let μd : Measure (Fin d → K) := Measure.pi fun _ : Fin d ↦ m
  let Φ : (Fin (d + 1) → K) → ℝ := fun s ↦ ∫ k : K,
    f (Fin.last (d + 1)) (k + ρ t - ∑ i : Fin (d + 1), c i.castSucc • s i) *
      ∏ i : Fin (d + 1), f i.castSucc (k + c (Fin.last (d + 1)) • s i) ∂m
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ K) (Fin.last d)
  have hmp : MeasurePreserving e.symm (m.prod μd) (Measure.pi fun _ : Fin (d + 1) ↦ m) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ m) (Fin.last d)).symm
  have hint : Integrable (fun p : K × (Fin d → K) ↦ Φ (e.symm p)) (m.prod μd) := by
    have hjoint_meas : Measurable
        (fun q : (K × (Fin d → K)) × K ↦
          f (Fin.last (d + 1)) (q.2 + ρ t - ∑ i : Fin (d + 1), c i.castSucc • e.symm q.1 i) *
            ∏ i : Fin (d + 1), f i.castSucc (q.2 + c (Fin.last (d + 1)) • e.symm q.1 i)) := by
      have hlast : Measurable (fun q : (K × (Fin d → K)) × K ↦
          q.2 + ρ t - ∑ i : Fin (d + 1), c i.castSucc • e.symm q.1 i) :=
        (measurable_snd.add measurable_const).sub
          (Finset.measurable_sum Finset.univ fun i _ ↦
            (continuous_zsmul (c i.castSucc)).measurable.comp
              ((measurable_pi_apply i).comp (e.symm.measurable.comp measurable_fst)))
      have hprod : Measurable (fun q : (K × (Fin d → K)) × K ↦
          ∏ i : Fin (d + 1), f i.castSucc (q.2 + c (Fin.last (d + 1)) • e.symm q.1 i)) :=
        Finset.measurable_prod Finset.univ fun i _ ↦
          (hf_meas i.castSucc).comp (measurable_snd.add
            ((continuous_zsmul (c (Fin.last (d + 1)))).measurable.comp
              ((measurable_pi_apply i).comp (e.symm.measurable.comp measurable_fst))))
      exact ((hf_meas (Fin.last (d + 1))).comp hlast).mul hprod
    have hphi_asm : AEStronglyMeasurable (fun p : K × (Fin d → K) ↦ Φ (e.symm p)) (m.prod μd) := by
      simpa only [Φ] using
        (hjoint_meas.stronglyMeasurable.integral_prod_right' (ν := m)).aestronglyMeasurable
    refine Integrable.of_bound hphi_asm (M ^ (d + 2)) (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs]
    calc |Φ (e.symm p)| ≤ ∫ k : K,
            |f (Fin.last (d + 1)) (k + ρ t - ∑ i : Fin (d + 1), c i.castSucc • e.symm p i) *
              ∏ i : Fin (d + 1), f i.castSucc (k + c (Fin.last (d + 1)) • e.symm p i)| ∂m :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _k : K, M ^ (d + 2) ∂m := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
            (integrable_const _) (Eventually.of_forall fun k ↦ ?_)
          dsimp only
          rw [abs_mul, Finset.abs_prod]
          calc |f (Fin.last (d + 1)) (k + ρ t - ∑ i : Fin (d + 1), c i.castSucc • e.symm p i)| *
                  ∏ i : Fin (d + 1), |f i.castSucc (k + c (Fin.last (d + 1)) • e.symm p i)|
              ≤ M * ∏ _i : Fin (d + 1), M := by
                gcongr with i
                · exact hf_bd _ _
                · exact hf_bd i.castSucc _
            _ = M ^ (d + 2) := by simp [pow_succ']
      _ = M ^ (d + 2) := by simp
  rw [haarMultilinearConv_def, ← hmp.integral_comp' Φ, integral_prod _ hint]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
  dsimp only [Φ, Function.comp_def]
  refine integral_congr_ae (Eventually.of_forall fun k ↦ ?_)
  dsimp only
  have hsnoc : e.symm (y, s) = Fin.snoc s y := by
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
  rw [hsnoc, Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  rw [sub_add_eq_sub_sub, mul_assoc]

/-- **Uniform almost periodicity of Haar multilinear convolutions**: for a second-countable compact
Hausdorff abelian group `K` with Haar probability measure `m`, `ρ : G →+ K`, weights
`c : Fin (d + 1) → ℤ`, and measurable `f : Fin (d + 1) → K → [0, 1]`, the map
`t ↦ haarMultilinearConv m ρ c f t` is uniformly almost periodic on discrete `G`. -/
theorem isUniformlyAlmostPeriodic_haarMultilinearConv
    {G K : Type*} [AddCommGroup G] [TopologicalSpace G] [DiscreteTopology G]
    [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
    [CompactSpace K] [T2Space K] [SecondCountableTopology K]
    [MeasurableSpace K] [BorelSpace K]
    (m : Measure K) [m.IsAddHaarMeasure] [IsProbabilityMeasure m]
    (ρ : G →+ K) {d : ℕ} (c : Fin (d + 1) → ℤ)
    {f : Fin (d + 1) → K → ℝ} (hf_meas : ∀ i, Measurable (f i))
    (hf_mem : ∀ i k, f i k ∈ Set.Icc 0 1) :
    IsUniformlyAlmostPeriodic (fun t : G ↦ (haarMultilinearConv m ρ c f t : ℂ)) := by
  intro ε hε
  let fc : Fin (d + 1) → K → ℂ := fun i k ↦ (f i k : ℂ)
  have hfc_meas : ∀ i : Fin (d + 1), Measurable (fc i) := fun i ↦
    Complex.continuous_ofReal.measurable.comp (hf_meas i)
  have hfc_bd : ∀ (i : Fin (d + 1)) (k : K), ‖fc i k‖ ≤ 1 := fun i k ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hf_mem i k).1]
    exact (hf_mem i k).2
  obtain ⟨N, a, χ, happrox⟩ := exists_trigPoly_approx_finProd m hfc_meas zero_le_one hfc_bd hε
  let idxType := ∀ i : Fin (d + 1), Fin (N i)
  let μd : Measure (Fin d → K) := Measure.pi fun _ : Fin d ↦ m
  let α : idxType → ℂ := fun σ ↦
    (∏ i : Fin (d + 1), a i (σ i)) *
      (∫ k : K, ((∏ i : Fin (d + 1), χ i (σ i)) (Multiplicative.ofAdd k) : ℂ) ∂m) *
      ∫ s : Fin d → K,
        ((∏ j : Fin d, (χ j.castSucc (σ j.castSucc)
          (Multiplicative.ofAdd (c (Fin.last d) • s j)) : ℂ)) *
        (χ (Fin.last d) (σ (Fin.last d))
          (Multiplicative.ofAdd (- ∑ j : Fin d, c j.castSucc • s j)) : ℂ)) ∂μd
  let ψ : idxType → (Multiplicative G →ₜ* Circle) := fun σ ↦
    (χ (Fin.last d) (σ (Fin.last d))).comp
      { toFun := fun x ↦ Multiplicative.ofAdd (ρ (Multiplicative.toAdd x))
        map_one' := by simp
        map_mul' := fun x y ↦ by
          change Multiplicative.ofAdd (ρ (Multiplicative.toAdd x + Multiplicative.toAdd y)) = _
          rw [map_add, ofAdd_add]
        continuous_toFun := continuous_of_discreteTopology }
  let eIdx : idxType ≃ Fin (Fintype.card idxType) := Fintype.equivFin idxType
  let p : G → ℂ := fun t ↦ ∑ mIdx : Fin (Fintype.card idxType),
    α (eIdx.symm mIdx) * (ψ (eIdx.symm mIdx) (Multiplicative.ofAdd t) : ℂ)
  refine ⟨p, isTrigPolynomial_iff_exists_sum.mpr ⟨_, _, _, rfl⟩, fun t ↦ ?_⟩
  have hp_eq : p t = ∑ σ : idxType, α σ * (ψ σ (Multiplicative.ofAdd t) : ℂ) := by
    dsimp only [p]
    rw [← eIdx.sum_comp]
    refine Finset.sum_congr rfl fun σ _ ↦ by simp only [Equiv.symm_apply_apply]
  let u : (Fin d → K) → G → Fin (d + 1) → K := fun s t ↦
    Fin.snoc (fun j : Fin d ↦ c (Fin.last d) • s j) (ρ t - ∑ j : Fin d, c j.castSucc • s j)
  have hinner_eq : ∀ s : Fin d → K,
      ((∫ k : K, f (Fin.last d) (k + ρ t - ∑ j : Fin d, c j.castSucc • s j) *
          ∏ j : Fin d, f j.castSucc (k + c (Fin.last d) • s j) ∂m : ℝ) : ℂ) =
        ∫ k : K, (∏ i : Fin (d + 1), fc i (k + u s t i)) ∂m := by
    intro s
    have hfun : (fun k : K ↦ ((f (Fin.last d) (k + ρ t - ∑ j : Fin d, c j.castSucc • s j) *
          ∏ j : Fin d, f j.castSucc (k + c (Fin.last d) • s j) : ℝ) : ℂ)) =
        fun k : K ↦ ∏ i : Fin (d + 1), fc i (k + u s t i) := by
      ext k
      rw [Fin.prod_univ_castSucc, Complex.ofReal_mul, Complex.ofReal_prod]
      simp only [u, fc, Fin.snoc_castSucc, Fin.snoc_last, add_sub_assoc]
      ring
    have hofR : ∫ k : K, ((f (Fin.last d) (k + ρ t - ∑ j : Fin d, c j.castSucc • s j) *
          ∏ j : Fin d, f j.castSucc (k + c (Fin.last d) • s j) : ℝ) : ℂ) ∂m =
        ((∫ k : K, f (Fin.last d) (k + ρ t - ∑ j : Fin d, c j.castSucc • s j) *
          ∏ j : Fin d, f j.castSucc (k + c (Fin.last d) • s j) ∂m : ℝ) : ℂ) :=
      integral_ofReal
    rw [← hofR, hfun]
  have hconv_eq : (haarMultilinearConv m ρ c f t : ℂ) =
      ∫ s : Fin d → K, ∫ k : K, (∏ i : Fin (d + 1), fc i (k + u s t i)) ∂m ∂μd := by
    simp_rw [haarMultilinearConv_def, ← hinner_eq]
    exact integral_ofReal.symm
  have htrig_int : p t = ∫ s : Fin d → K, ∫ k : K,
      (∏ i : Fin (d + 1), ∑ j : Fin (N i),
        a i j * (χ i j (Multiplicative.ofAdd (k + u s t i)) : ℂ)) ∂m ∂μd := by
    simp_rw [integral_trigPoly_finProd_expand m N a χ (u _ t)]
    have hmeas_term : ∀ σ : idxType, Integrable (fun s : Fin d → K ↦
        (∏ j : Fin d, (χ j.castSucc (σ j.castSucc)
          (Multiplicative.ofAdd (c (Fin.last d) • s j)) : ℂ)) *
        (χ (Fin.last d) (σ (Fin.last d))
          (Multiplicative.ofAdd (- ∑ j : Fin d, c j.castSucc • s j)) : ℂ)) μd := by
      intro σ
      have hcont : Continuous (fun s : Fin d → K ↦
          (∏ j : Fin d, (χ j.castSucc (σ j.castSucc)
            (Multiplicative.ofAdd (c (Fin.last d) • s j)) : ℂ)) *
          (χ (Fin.last d) (σ (Fin.last d))
            (Multiplicative.ofAdd (- ∑ j : Fin d, c j.castSucc • s j)) : ℂ)) :=
        (continuous_finsetProd Finset.univ fun j _ ↦
          continuous_subtype_val.comp ((map_continuous (χ j.castSucc (σ j.castSucc))).comp
            (continuous_ofAdd.comp
              ((continuous_zsmul (c (Fin.last d))).comp (continuous_apply j))))).mul
          (continuous_subtype_val.comp ((map_continuous (χ (Fin.last d) (σ (Fin.last d)))).comp
            (continuous_ofAdd.comp (continuous_finsetSum Finset.univ fun j _ ↦
              (continuous_zsmul (c j.castSucc)).comp (continuous_apply j)).neg)))
      exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hsplit_prod : ∀ (σ : idxType) (s : Fin d → K),
        (∏ i : Fin (d + 1), a i (σ i)) *
          (∫ k : K, ((∏ i : Fin (d + 1), χ i (σ i)) (Multiplicative.ofAdd k) : ℂ) ∂m) *
          (∏ i : Fin (d + 1), (χ i (σ i) (Multiplicative.ofAdd (u s t i)) : ℂ)) =
        ((∏ i : Fin (d + 1), a i (σ i)) *
          (∫ k : K, ((∏ i : Fin (d + 1), χ i (σ i)) (Multiplicative.ofAdd k) : ℂ) ∂m) *
          (ψ σ (Multiplicative.ofAdd t) : ℂ)) *
          ((∏ j : Fin d, (χ j.castSucc (σ j.castSucc)
            (Multiplicative.ofAdd (c (Fin.last d) • s j)) : ℂ)) *
          (χ (Fin.last d) (σ (Fin.last d))
            (Multiplicative.ofAdd (- ∑ j : Fin d, c j.castSucc • s j)) : ℂ)) := by
      intro σ s
      have hprod_χ :
          (∏ i : Fin (d + 1), (χ i (σ i) (Multiplicative.ofAdd (u s t i)) : ℂ)) =
            (∏ j : Fin d, (χ j.castSucc (σ j.castSucc)
              (Multiplicative.ofAdd (c (Fin.last d) • s j)) : ℂ)) *
            ((χ (Fin.last d) (σ (Fin.last d)) (Multiplicative.ofAdd (ρ t)) : ℂ) *
              (χ (Fin.last d) (σ (Fin.last d))
                (Multiplicative.ofAdd (- ∑ j : Fin d, c j.castSucc • s j)) : ℂ)) := by
        rw [Fin.prod_univ_castSucc]
        simp only [u, Fin.snoc_castSucc, Fin.snoc_last, sub_eq_add_neg, ofAdd_add, map_mul,
          Circle.coe_mul]
      rw [hprod_χ]
      change ((∏ i : Fin (d + 1), a i (σ i)) *
          ∫ k : K, ((∏ i : Fin (d + 1), χ i (σ i)) (Multiplicative.ofAdd k) : ℂ) ∂m) * _ =
        ((∏ i : Fin (d + 1), a i (σ i)) *
          (∫ k : K, ((∏ i : Fin (d + 1), χ i (σ i)) (Multiplicative.ofAdd k) : ℂ) ∂m) *
          (χ (Fin.last d) (σ (Fin.last d)) (Multiplicative.ofAdd (ρ t)) : ℂ)) * _
      ring
    simp_rw [hsplit_prod]
    rw [integral_finsetSum Finset.univ fun σ _ ↦ (hmeas_term σ).const_mul _, hp_eq]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [integral_const_mul]
    dsimp only [α]
    ring
  change ‖(haarMultilinearConv m ρ c f t : ℂ) - p t‖ < ε
  rw [hconv_eq, htrig_int]
  have h1_cont : Continuous (fun s : Fin d → K ↦
      ∫ k : K, (∏ i : Fin (d + 1), fc i (k + u s t i)) ∂m) := by
    refine continuous_integral_finProd_comp_add m (fun i s ↦ u s t i) ?_ hfc_meas zero_le_one hfc_bd
    intro i
    refine Fin.lastCases ?_ ?_ i
    · simp only [u, Fin.snoc_last]
      exact continuous_const.sub (continuous_finsetSum Finset.univ fun j _ ↦
        (continuous_zsmul (c j.castSucc)).comp (continuous_apply j))
    · intro j
      simp only [u, Fin.snoc_castSucc]
      exact (continuous_zsmul (c (Fin.last d))).comp (continuous_apply j)
  have h2_cont : Continuous (fun s : Fin d → K ↦ ∫ k : K,
      (∏ i : Fin (d + 1), ∑ j : Fin (N i),
        a i j * (χ i j (Multiplicative.ofAdd (k + u s t i)) : ℂ)) ∂m) := by
    let pC : Fin (d + 1) → K → ℂ := fun i k ↦
      ∑ j : Fin (N i), a i j * (χ i j (Multiplicative.ofAdd k) : ℂ)
    have hpC_cont : ∀ i, Continuous (pC i) := fun i ↦
      continuous_finsetSum Finset.univ fun j _ ↦ continuous_const.mul
        (continuous_subtype_val.comp ((map_continuous (χ i j)).comp continuous_ofAdd))
    let M₂' : ℝ := ∑ i : Fin (d + 1), ∑ j : Fin (N i), ‖a i j‖
    have hM₂'_nn : 0 ≤ M₂' :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hpC_bd : ∀ i k, ‖pC i k‖ ≤ M₂' := fun i k ↦ by
      have h1 : ‖pC i k‖ ≤ ∑ j : Fin (N i), ‖a i j‖ := by
        calc ‖∑ j : Fin (N i), a i j * (χ i j (Multiplicative.ofAdd k) : ℂ)‖
            ≤ ∑ j : Fin (N i), ‖a i j * (χ i j (Multiplicative.ofAdd k) : ℂ)‖ := norm_sum_le _ _
          _ = ∑ j : Fin (N i), ‖a i j‖ := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [norm_mul, Circle.norm_coe, mul_one]
      exact h1.trans (Finset.single_le_sum
        (f := fun idx : Fin (d + 1) ↦ ∑ j : Fin (N idx), ‖a idx j‖)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i))
    refine continuous_integral_finProd_comp_add m (fun i s ↦ u s t i) ?_
      (fun i ↦ (hpC_cont i).measurable) hM₂'_nn hpC_bd
    intro i
    refine Fin.lastCases ?_ ?_ i
    · simp only [u, Fin.snoc_last]
      exact continuous_const.sub (continuous_finsetSum Finset.univ fun j _ ↦
        (continuous_zsmul (c j.castSucc)).comp (continuous_apply j))
    · intro j
      simp only [u, Fin.snoc_castSucc]
      exact (continuous_zsmul (c (Fin.last d))).comp (continuous_apply j)
  have h1_int : Integrable
      (fun s : Fin d → K ↦ ∫ k : K, (∏ i : Fin (d + 1), fc i (k + u s t i)) ∂m) μd :=
    h1_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h2_int : Integrable (fun s : Fin d → K ↦ ∫ k : K,
      (∏ i : Fin (d + 1), ∑ j : Fin (N i),
        a i j * (χ i j (Multiplicative.ofAdd (k + u s t i)) : ℂ)) ∂m) μd :=
    h2_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨s₀, -, hs₀⟩ := (isCompact_univ (X := Fin d → K)).exists_isMaxOn
    (Set.univ_nonempty (α := Fin d → K)) (h1_cont.sub h2_cont).norm.continuousOn
  rw [← integral_sub h1_int h2_int]
  calc ‖∫ s : Fin d → K, ((∫ k : K, (∏ i : Fin (d + 1), fc i (k + u s t i)) ∂m) -
          (∫ k : K, (∏ i : Fin (d + 1), ∑ j : Fin (N i),
            a i j * (χ i j (Multiplicative.ofAdd (k + u s t i)) : ℂ)) ∂m)) ∂μd‖
      ≤ ∫ s : Fin d → K, ‖(∫ k : K, (∏ i : Fin (d + 1), fc i (k + u s t i)) ∂m) -
          (∫ k : K, (∏ i : Fin (d + 1), ∑ j : Fin (N i),
            a i j * (χ i j (Multiplicative.ofAdd (k + u s t i)) : ℂ)) ∂m)‖ ∂μd :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _s : Fin d → K,
          ‖(∫ k : K, (∏ i : Fin (d + 1), fc i (k + u s₀ t i)) ∂m) -
            (∫ k : K, (∏ i : Fin (d + 1), ∑ j : Fin (N i),
              a i j * (χ i j (Multiplicative.ofAdd (k + u s₀ t i)) : ℂ)) ∂m)‖ ∂μd :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (integrable_const _) (Eventually.of_forall fun s ↦ hs₀ (Set.mem_univ s))
    _ = ‖(∫ k : K, (∏ i : Fin (d + 1), fc i (k + u s₀ t i)) ∂m) -
          (∫ k : K, (∏ i : Fin (d + 1), ∑ j : Fin (N i),
            a i j * (χ i j (Multiplicative.ofAdd (k + u s₀ t i)) : ℂ)) ∂m)‖ := by simp
    _ < ε := happrox (u s₀ t)

/-- **Strict positivity of Haar multilinear convolutions at `0`**: for a second-countable compact
Hausdorff abelian group `K` with Haar probability measure `m`, weights `c : Fin (d + 1) → ℤ`, and
measurable `f₀ : K → [0, 1]` with `0 < ∫ k, f₀ k ∂m`, the symmetric Haar multilinear convolution
satisfies `0 < haarMultilinearConv m ρ c (fun _ ↦ f₀) 0`. -/
theorem haarMultilinearConv_zero_pos
    {G K : Type*} [AddCommGroup G] [AddCommGroup K] [TopologicalSpace K]
    [IsTopologicalAddGroup K] [CompactSpace K] [T2Space K] [SecondCountableTopology K]
    [MeasurableSpace K] [BorelSpace K]
    (m : Measure K) [m.IsAddHaarMeasure] [IsProbabilityMeasure m]
    (ρ : G →+ K) {d : ℕ} (c : Fin (d + 1) → ℤ)
    {f₀ : K → ℝ} (hf_meas : Measurable f₀)
    (hf_mem : ∀ k, f₀ k ∈ Set.Icc 0 1) (hf_pos : 0 < ∫ k : K, f₀ k ∂m) :
    0 < haarMultilinearConv m ρ c (fun _ ↦ f₀) 0 := by
  let μd : Measure (Fin d → K) := Measure.pi fun _ : Fin d ↦ m
  let ψ : (Fin d → K) → ℝ := fun s ↦ ∫ k : K,
    f₀ (k + ρ 0 - ∑ i : Fin d, c i.castSucc • s i) *
      ∏ i : Fin d, f₀ (k + c (Fin.last d) • s i) ∂m
  have hψ_nn : ∀ s : Fin d → K, 0 ≤ ψ s := fun s ↦
    integral_nonneg fun k ↦
      mul_nonneg (hf_mem _).1 (Finset.prod_nonneg fun i _ ↦ (hf_mem _).1)
  have hψ_cont : Continuous ψ := by
    let fc : Fin (d + 1) → K → ℂ := fun _ k ↦ (f₀ k : ℂ)
    let sh : Fin (d + 1) → (Fin d → K) → K :=
      Fin.snoc (fun i s ↦ c (Fin.last d) • s i) (fun s ↦ ρ 0 - ∑ i : Fin d, c i.castSucc • s i)
    have hsh_cont : ∀ i : Fin (d + 1), Continuous (sh i) := by
      intro i
      refine Fin.lastCases ?_ ?_ i
      · simp only [sh, Fin.snoc_last]
        exact continuous_const.sub (continuous_finsetSum Finset.univ fun j _ ↦
          (continuous_zsmul (c j.castSucc)).comp (continuous_apply j))
      · intro j
        simp only [sh, Fin.snoc_castSucc]
        exact (continuous_zsmul (c (Fin.last d))).comp (continuous_apply j)
    have hfc_meas : ∀ i : Fin (d + 1), Measurable (fc i) := fun _ ↦
      Complex.continuous_ofReal.measurable.comp hf_meas
    have hfc_bd : ∀ (i : Fin (d + 1)) (k : K), ‖fc i k‖ ≤ 1 := fun _ k ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hf_mem k).1]
      exact (hf_mem k).2
    have hC := continuous_integral_finProd_comp_add m sh hsh_cont hfc_meas zero_le_one hfc_bd
    have hEq : ψ = fun s : Fin d → K ↦
        (∫ k : K, (∏ i : Fin (d + 1), fc i (k + sh i s)) ∂m).re := by
      ext s
      have hfun : (fun k : K ↦ ∏ i : Fin (d + 1), fc i (k + sh i s)) =
          fun k : K ↦ ((f₀ (k + ρ 0 - ∑ i : Fin d, c i.castSucc • s i) *
            ∏ i : Fin d, f₀ (k + c (Fin.last d) • s i) : ℝ) : ℂ) := by
        ext k
        rw [Fin.prod_univ_castSucc, Complex.ofReal_mul, Complex.ofReal_prod]
        simp only [fc, sh, Fin.snoc_castSucc, Fin.snoc_last, add_sub_assoc]
        ring
      simp_rw [hfun]
      have h : ∫ k : K, ((f₀ (k + ρ 0 - ∑ i : Fin d, c i.castSucc • s i) *
            ∏ i : Fin d, f₀ (k + c (Fin.last d) • s i) : ℝ) : ℂ) ∂m =
          ((∫ k : K, f₀ (k + ρ 0 - ∑ i : Fin d, c i.castSucc • s i) *
            ∏ i : Fin d, f₀ (k + c (Fin.last d) • s i) ∂m : ℝ) : ℂ) :=
        integral_ofReal
      rw [h, Complex.ofReal_re]
    rw [hEq]
    exact Complex.continuous_re.comp hC
  have hψ0_pos : 0 < ψ 0 := by
    have hψ0_eq : ψ 0 = ∫ k : K, (f₀ k) ^ (d + 1) ∂m := by
      dsimp only [ψ]
      refine integral_congr_ae (Eventually.of_forall fun k ↦ ?_)
      simp [pow_succ']
    rw [hψ0_eq]
    set α : ℝ := ∫ k : K, f₀ k ∂m
    have hα : 0 < α := hf_pos
    let E : Set K := {k : K | α / 2 ≤ f₀ k}
    have hE_meas : MeasurableSet E := measurableSet_le measurable_const hf_meas
    have hint_f₀ : Integrable f₀ m :=
      Integrable.of_bound hf_meas.aestronglyMeasurable 1 (Eventually.of_forall fun k ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hf_mem k).1]; exact (hf_mem k).2)
    have hsplit : α = (∫ k in E, f₀ k ∂m) + ∫ k in Eᶜ, f₀ k ∂m :=
      (integral_add_compl hE_meas hint_f₀).symm
    have hE_le : ∫ k in E, f₀ k ∂m ≤ m.real E := by
      have h := setIntegral_mono_on hint_f₀.integrableOn
        (integrableOn_const (C := 1) (hs := measure_ne_top m E)) hE_meas (fun k _ ↦ (hf_mem k).2)
      simpa [Measure.real] using h
    have hEc_le : ∫ k in Eᶜ, f₀ k ∂m ≤ α / 2 := by
      have h1 : ∫ k in Eᶜ, f₀ k ∂m ≤ (α / 2) * m.real Eᶜ := by
        have h := setIntegral_mono_on hint_f₀.integrableOn
          (integrableOn_const (C := α / 2) (hs := measure_ne_top m Eᶜ)) hE_meas.compl
          (fun k hk ↦ by
            simp only [E, mem_compl_iff, mem_ofPred_eq, not_le] at hk; exact hk.le)
        simpa [Measure.real, mul_comm] using h
      have h2 : m.real Eᶜ ≤ 1 := by
        rw [Measure.real]
        exact (ENNReal.toReal_mono (measure_ne_top m _) (measure_mono (Set.subset_univ _))).trans
          (by simp)
      nlinarith
    have hmE_pos : 0 < m.real E := by linarith
    have hint_pow : Integrable (fun k : K ↦ (f₀ k) ^ (d + 1)) m :=
      Integrable.of_bound (hf_meas.pow_const (d + 1)).aestronglyMeasurable 1
        (Eventually.of_forall fun k ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hf_mem k).1 _)]
          exact pow_le_one₀ (hf_mem k).1 (hf_mem k).2)
    have hsplit_pow : ∫ k : K, (f₀ k) ^ (d + 1) ∂m =
        (∫ k in E, (f₀ k) ^ (d + 1) ∂m) + ∫ k in Eᶜ, (f₀ k) ^ (d + 1) ∂m :=
      (integral_add_compl hE_meas hint_pow).symm
    have hEc_nn : 0 ≤ ∫ k in Eᶜ, (f₀ k) ^ (d + 1) ∂m :=
      setIntegral_nonneg hE_meas.compl fun k _ ↦ pow_nonneg (hf_mem k).1 _
    have hE_ge : (α / 2) ^ (d + 1) * m.real E ≤ ∫ k in E, (f₀ k) ^ (d + 1) ∂m := by
      have h := setIntegral_mono_on (integrableOn_const (C := (α / 2) ^ (d + 1))
        (hs := measure_ne_top m E))
        hint_pow.integrableOn hE_meas (fun k hk ↦ pow_le_pow_left₀ (by positivity) hk (d + 1))
      simpa [Measure.real, mul_comm] using h
    have hpow_pos : 0 < (α / 2) ^ (d + 1) * m.real E := mul_pos (by positivity) hmE_pos
    linarith
  let U : Set (Fin d → K) := {s | ψ 0 / 2 < ψ s}
  have hU_open : IsOpen U := isOpen_lt continuous_const hψ_cont
  have h0U : (0 : Fin d → K) ∈ U := half_lt_self hψ0_pos
  have hμU : 0 < μd U := hU_open.measure_pos μd ⟨0, h0U⟩
  have hμU_real : 0 < μd.real U := ENNReal.toReal_pos hμU.ne' (measure_ne_top μd U)
  have hint_ψ : Integrable ψ μd :=
    hψ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsplit_ψ : haarMultilinearConv m ρ c (fun _ ↦ f₀) 0 =
      (∫ s in U, ψ s ∂μd) + ∫ s in Uᶜ, ψ s ∂μd := by
    rw [haarMultilinearConv_def]
    exact (integral_add_compl hU_open.measurableSet hint_ψ).symm
  have hUc_nn : 0 ≤ ∫ s in Uᶜ, ψ s ∂μd :=
    setIntegral_nonneg hU_open.measurableSet.compl fun s _ ↦ hψ_nn s
  have hU_ge : (ψ 0 / 2) * μd.real U ≤ ∫ s in U, ψ s ∂μd := by
    have h := setIntegral_mono_on (integrableOn_const (C := ψ 0 / 2) (hs := measure_ne_top μd U))
      hint_ψ.integrableOn hU_open.measurableSet (fun s hs ↦ hs.le)
    simpa [Measure.real, mul_comm] using h
  have hpos : 0 < (ψ 0 / 2) * μd.real U := mul_pos (half_pos hψ0_pos) hμU_real
  linarith

end HaarMultilinearConvolution

end Papers.arxiv_2108_01302

end
