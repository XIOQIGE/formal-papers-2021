module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. R. Formica, E. Ostrovsky, L. Sirota,
   "Non-asymptotic tails estimations for sums of random vectors having moderate decreasing
   tails", arXiv:2110.03429, https://arxiv.org/abs/2110.03429. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2110_03429.ChainingModulus
public import Papers.arxiv_2110_03429.OneDimMomentsAndTails
public import PaperLib.Probability.EmpiricalProcess.DudleyContinuity

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Topology.UniformSpace.UniformEmbedding

/-!
# Uniform $G\psi_\gamma$ Bounds and Dyadic Chaining for Random Fields

This module formalizes Section 3 (Theorem 3.1) of M. R. Formica, E. Ostrovsky, and L. Sirota,
*Non-asymptotic tails estimations for sums of random vectors having moderate decreasing tails*
(`arXiv:2110.03429`), proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2110.03429».rosenthalFieldConst`: universal Rosenthal scaling constant
  $C_8(\beta)$ for $G\psi_\gamma$ seminorms of normalized partial sums.
- `Papers.«arxiv-2110.03429».normedSum_grandLebesgueIntervalENorm_le`,
  `Papers.«arxiv-2110.03429».exists_uniform_gls_bound_of_hasMDT`,
  `Papers.«arxiv-2110.03429».normedSum_field_gls_le`,
  `Papers.«arxiv-2110.03429».normedSum_field_diff_gls_le`: uniform $G\psi_\gamma$ bounds
  (`\eqref{boundedness psi norm}`, `\eqref{Gpsi estimation param}`,
  `\eqref{Gpsi difference estimation}`).
- `Papers.«arxiv-2110.03429».theorem_chaining_modification`: dyadic backward-chaining
  continuous modification and uniform $L^p$ supremum bound under `repairedEntropyIntegral`.
- `Papers.«arxiv-2110.03429».theorem_3_1_repaired`,
  `Papers.«arxiv-2110.03429».theorem_3_1_repaired_of_le`: repaired Theorem 3.1 for all
  $\gamma > -1$.
- `Papers.«arxiv-2110.03429».repairedEntropyIntegral_lt_top_of_metricEntropyExpIntegral_lt_top`,
  `Papers.«arxiv-2110.03429».theorem_3_1_verbatim`,
  `Papers.«arxiv-2110.03429».theorem_3_1_verbatim_of_le`: verbatim Theorem 3.1 for $\gamma > 0$.

## Source correspondence

- `main.tex` (`arXiv:2110.03429`): Section 3
  (`\eqref{Uniform MDT}`–`\eqref{Gpsi difference estimation}` and Theorem 3.1).
-/

public section

namespace Papers.arxiv_2110_03429

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators

section SharedHelpers

private lemma ofReal_integral_abs_rpow_eq_eLpNorm_rpow {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ξ : Ω → ℝ} (hξ : AEMeasurable ξ μ) {p : ℝ}
    (hp : 0 < p) (hmem : MemLp ξ (ENNReal.ofReal p) μ) :
    ENNReal.ofReal (∫ ω, |ξ ω| ^ p ∂μ) = (eLpNorm ξ (ENNReal.ofReal p) μ) ^ p := by
  have hint_p : Integrable (fun ω ↦ |ξ ω| ^ p) μ := by
    have h1 := (hmem.norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top).integrable
      le_rfl
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp.le] using h1
  rw [ofReal_integral_eq_lintegral_ofReal hint_p (Eventually.of_forall fun _ ↦ by positivity),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
      ENNReal.ofReal_ne_top hξ.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
  refine lintegral_congr fun ω ↦ ?_
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]

end SharedHelpers

section UniformGLSBounds

/-- Universal Rosenthal constant $C_8(\beta)$ controlling the $G\psi$ norm of normalized partial
sums of i.i.d. centered real random variables on $[2, \beta)$. -/
@[expose] noncomputable def rosenthalFieldConst (β : ℝ) : ℝ :=
  max 1 (rosenthalExplicitConst * (β / (Real.exp 1 * Real.log 2)))

lemma rosenthalFieldConst_def (β : ℝ) :
    rosenthalFieldConst β =
      max 1 (rosenthalExplicitConst * (β / (Real.exp 1 * Real.log 2))) := rfl

theorem one_le_rosenthalFieldConst (β : ℝ) : 1 ≤ rosenthalFieldConst β := le_max_left _ _

theorem rosenthalFieldConst_pos (β : ℝ) : 0 < rosenthalFieldConst β :=
  zero_lt_one.trans_le (one_le_rosenthalFieldConst β)

/-- Universal Rosenthal inequality for Grand Lebesgue Space seminorms on $[2, \beta)$: for i.i.d.
weakly centered random variables $(X_i)$,
$\|S_n\|_{G\psi(\beta)} \le C_8(\beta) \|X_0\|_{G\psi(\beta)}$ for all $n \ge 1$. -/
theorem normedSum_grandLebesgueIntervalENorm_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hX_indep : iIndepFun X μ) (hX_id : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hX_cent : IsWeaklyCentered μ (X 0)) {β : ℝ} (hβ : 2 < β) {ψ : ℝ → ℝ}
    (hψ_pos : ∀ p ∈ Set.Ico (2 : ℝ) β, 0 < ψ p) {n : ℕ} (hn : 1 ≤ n) :
    grandLebesgueIntervalENorm (β : EReal) ψ (normedSum X n) μ ≤
      ENNReal.ofReal (rosenthalFieldConst β) *
        grandLebesgueIntervalENorm (β : EReal) ψ (X 0) μ := by
  by_cases htop : grandLebesgueIntervalENorm (β : EReal) ψ (X 0) μ = ⊤
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (rosenthalFieldConst_pos β)).ne']
    exact le_top
  rw [grandLebesgueIntervalENorm_le_iff fun p hp hpb ↦
    hψ_pos p ⟨hp, EReal.coe_lt_coe_iff.mp hpb⟩]
  intro p hp hpb
  have hpβ : p < β := EReal.coe_lt_coe_iff.mp hpb
  have hp_pos : 0 < p := by linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set M_p : ℝ≥0∞ := eLpNorm (X 0) (ENNReal.ofReal p) μ
  have hMp_lt_top : M_p < ⊤ := by
    have hle := eLpNorm_le_mul_grandLebesgueIntervalENorm
      (X := X 0) (μ := μ) hp hpb (hψ_pos p ⟨hp, hpβ⟩)
    exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr htop))
  have hmem0_p : MemLp (X 0) (ENNReal.ofReal p) μ := hMp_lt_top
  have hmem0_2 : MemLp (X 0) 2 μ := by
    have hle2 := eLpNorm_le_mul_grandLebesgueIntervalENorm (X := X 0) (μ := μ) (p := 2) le_rfl
      (EReal.coe_lt_coe_iff.mpr hβ) (hψ_pos 2 ⟨le_rfl, hβ⟩)
    rw [show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num] at hle2
    exact hle2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr htop))
  have hmean : ∀ i, ∫ ω, X i ω ∂μ = 0 := fun i ↦
    (hX_id i).integral_eq.trans ((isWeaklyCentered_real_iff μ (X 0)).mp hX_cent).2
  have hsum_eq : ∀ q : ℝ, 0 < q →
      (∑ _ ∈ Finset.range n, M_p ^ q) ^ (1 / q) = ENNReal.ofReal ((n : ℝ) ^ (1 / q)) * M_p := by
    intro q hq
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ← ENNReal.ofReal_rpow_of_nonneg hn_pos.le (by positivity),
      ← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one]
  have hL2_le : eLpNorm (fun ω ↦ ∑ i ∈ Finset.range n, X i ω) 2 μ ≤
      ENNReal.ofReal ((n : ℝ) ^ (1 / 2 : ℝ)) * M_p := by
    rw [hX_indep.eLpNorm_sum_two_eq (fun i _ ↦ hmean i)
        (fun i _ ↦ (hX_id i).memLp_iff.mpr hmem0_2),
      ← hsum_eq (2 : ℝ) zero_lt_two]
    gcongr with i _
    rw [(hX_id i).eLpNorm_eq 2, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hp)
  have hLp_le : (∑ i ∈ Finset.range n, (eLpNorm (X i) (ENNReal.ofReal p) μ) ^ p) ^ (1 / p) ≤
      ENNReal.ofReal ((n : ℝ) ^ (1 / 2 : ℝ)) * M_p := by
    calc (∑ i ∈ Finset.range n, (eLpNorm (X i) (ENNReal.ofReal p) μ) ^ p) ^ (1 / p)
        = (∑ _ ∈ Finset.range n, M_p ^ p) ^ (1 / p) := by
          congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [(hX_id i).eLpNorm_eq]
      _ = ENNReal.ofReal ((n : ℝ) ^ (1 / p)) * M_p := hsum_eq p hp_pos
      _ ≤ ENNReal.ofReal ((n : ℝ) ^ (1 / 2 : ℝ)) * M_p :=
          mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
            (Real.rpow_le_rpow_of_exponent_le hn_ge1 (one_div_le_one_div_of_le zero_lt_two hp)))
            bot_le
  have hros := eLpNorm_sum_le_explicit_rosenthal (s := Finset.range n) hp hX_indep
    (fun i _ ↦ hmean i) (fun i _ ↦ (hX_id i).memLp_iff.mpr hmem0_p)
  have hros_scale : rosenthalExplicitConst * rosenthalOrderScale p ≤ rosenthalFieldConst β := by
    rw [rosenthalFieldConst_def]
    refine (mul_le_mul_of_nonneg_left ?_ rosenthalExplicitConst_pos.le).trans (le_max_right _ _)
    rw [rosenthalOrderScale_def]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    exact div_le_div₀ (by linarith) hpβ.le (by positivity)
      (mul_le_mul_of_nonneg_left (Real.log_le_log zero_lt_two hp) (Real.exp_pos 1).le)
  have hsn_le : eLpNorm (normedSum X n) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (rosenthalFieldConst β) * M_p := by
    have hsn_eq : normedSum X n =
        (n : ℝ) ^ (-(1 / 2 : ℝ)) • fun ω ↦ ∑ i ∈ Finset.range n, X i ω :=
      funext fun _ ↦ normedSum_apply _ _ _
    have hn_cancel :
        ENNReal.ofReal ((n : ℝ) ^ (-(1 / 2 : ℝ))) * ENNReal.ofReal ((n : ℝ) ^ (1 / 2 : ℝ)) = 1 := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hn_pos.le _), ← Real.rpow_add hn_pos,
        neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one]
    rw [hsn_eq, eLpNorm_const_smul, Real.eNorm_eq_ofReal (Real.rpow_nonneg hn_pos.le _)]
    calc ENNReal.ofReal ((n : ℝ) ^ (-(1 / 2 : ℝ))) *
          eLpNorm (fun ω ↦ ∑ i ∈ Finset.range n, X i ω) (ENNReal.ofReal p) μ
        ≤ ENNReal.ofReal ((n : ℝ) ^ (-(1 / 2 : ℝ))) *
            (ENNReal.ofReal (rosenthalExplicitConst * rosenthalOrderScale p) *
              (ENNReal.ofReal ((n : ℝ) ^ (1 / 2 : ℝ)) * M_p)) := by
          gcongr; exact hros.trans (mul_le_mul_of_nonneg_left (max_le hL2_le hLp_le) bot_le)
      _ = ENNReal.ofReal (rosenthalExplicitConst * rosenthalOrderScale p) *
            ((ENNReal.ofReal ((n : ℝ) ^ (-(1 / 2 : ℝ))) *
              ENNReal.ofReal ((n : ℝ) ^ (1 / 2 : ℝ))) * M_p) := by ring
      _ = ENNReal.ofReal (rosenthalExplicitConst * rosenthalOrderScale p) * M_p := by
          rw [hn_cancel, one_mul]
      _ ≤ ENNReal.ofReal (rosenthalFieldConst β) * M_p :=
          mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hros_scale) bot_le
  have hMp_bd : M_p ≤ ENNReal.ofReal (ψ p) * grandLebesgueIntervalENorm (β : EReal) ψ (X 0) μ :=
    eLpNorm_le_mul_grandLebesgueIntervalENorm hp hpb (hψ_pos p ⟨hp, hpβ⟩)
  calc eLpNorm (normedSum X n) (ENNReal.ofReal p) μ
      ≤ ENNReal.ofReal (rosenthalFieldConst β) * M_p := hsn_le
    _ ≤ ENNReal.ofReal (rosenthalFieldConst β) *
          (ENNReal.ofReal (ψ p) * grandLebesgueIntervalENorm (β : EReal) ψ (X 0) μ) :=
        mul_le_mul_of_nonneg_left hMp_bd bot_le
    _ = ENNReal.ofReal (ψ p) * (ENNReal.ofReal (rosenthalFieldConst β) *
          grandLebesgueIntervalENorm (β : EReal) ψ (X 0) μ) := by ring

/-- Equation `\eqref{boundedness psi norm}`: a uniform $\mathrm{MDT}(\beta, \gamma, V)$ random
field with $\gamma > -1$ has uniformly bounded $G\psi_\gamma(\beta)$ seminorm. -/
theorem exists_uniform_gls_bound_of_hasMDT {Z Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {η : Z → Ω → ℝ}
    (hη : ∀ z, AEMeasurable (η z) μ) {β γ : ℝ} (hγ : -1 < γ) {V : ℝ → ℝ}
    (hmdt : ∀ z, HasMDT μ (η z) β γ V) :
    ∃ C₅ > 0,
      (∀ z : Z, grandLebesgueIntervalENorm (β : EReal) (naturalGenFun β γ V) (η z) μ ≤
        ENNReal.ofReal C₅) ∧
      (∀ z₁ z₂ : Z, naturalPseudoDist μ η β γ V z₁ z₂ ≤ 2 * C₅) ∧
      (∀ z : Z, ∀ p ∈ Set.Ico (2 : ℝ) β,
        eLpNorm (η z) (ENNReal.ofReal p) μ ≤
          ENNReal.ofReal (C₅ * naturalGenFun β γ V p)) := by
  by_cases hZ : Nonempty Z
  · obtain ⟨z₀⟩ := hZ
    have hmdt₀ := hmdt z₀
    obtain ⟨C, hC_pos, hC⟩ := uniform_eLpNorm_rpow_le_mul_thetaProfile_of_gt_neg_one hη hγ hmdt
    set C₅ : ℝ := (max 1 C) ^ (1 / 2 : ℝ)
    have hC₅_pos : 0 < C₅ := Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) _
    have hLp_bd : ∀ z : Z, ∀ p ∈ Set.Ico (2 : ℝ) β,
        eLpNorm (η z) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (C₅ * naturalGenFun β γ V p) := by
      intro z p hp
      have hp_pos : 0 < p := by linarith [hp.1]
      have hθ_pos : 0 < thetaProfile β γ V p :=
        thetaProfile_pos_of_gt_neg_one hγ (fun _ hy ↦ hmdt₀.pos hy) hp.2
      have hrpow := ENNReal.rpow_le_rpow (hC z p hp).2.1 (by positivity : 0 ≤ 1 / p)
      rw [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one,
        ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hC_pos.le hθ_pos.le) (by positivity),
        Real.mul_rpow hC_pos.le hθ_pos.le, ← naturalGenFun_def] at hrpow
      have hC_p : C ^ (1 / p) ≤ C₅ :=
        (Real.rpow_le_rpow hC_pos.le (le_max_right 1 C) (by positivity)).trans
          (Real.rpow_le_rpow_of_exponent_le (le_max_left 1 C)
            (one_div_le_one_div_of_le zero_lt_two hp.1))
      exact hrpow.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC_p
        (naturalGenFun_pos_of_gt_neg_one hγ (fun _ hy ↦ hmdt₀.pos hy) hp.2).le))
    have hgls_bd : ∀ z : Z, grandLebesgueIntervalENorm (β : EReal) (naturalGenFun β γ V)
        (η z) μ ≤ ENNReal.ofReal C₅ := by
      intro z
      rw [grandLebesgueIntervalENorm_le_iff fun p _ hpb ↦
        naturalGenFun_pos_of_gt_neg_one hγ (fun _ hy ↦ hmdt₀.pos hy) (EReal.coe_lt_coe_iff.mp hpb)]
      intro p hp hpb
      have hpβ : p < β := EReal.coe_lt_coe_iff.mp hpb
      rw [← ENNReal.ofReal_mul (naturalGenFun_pos_of_gt_neg_one hγ
        (fun _ hy ↦ hmdt₀.pos hy) hpβ).le, mul_comm _ C₅]
      exact hLp_bd z p ⟨hp, hpβ⟩
    refine ⟨C₅, hC₅_pos, hgls_bd, fun z₁ z₂ ↦ ?_, hLp_bd⟩
    rw [naturalPseudoDist_def]
    have hsub : (fun ω ↦ η z₁ ω - η z₂ ω) = (fun ω ↦ η z₁ ω + (-η z₂) ω) :=
      funext fun ω ↦ sub_eq_add_neg _ _
    have h_enn : grandLebesgueIntervalENorm (β : EReal) (naturalGenFun β γ V)
        (fun ω ↦ η z₁ ω - η z₂ ω) μ ≤ ENNReal.ofReal (2 * C₅) := by
      rw [hsub]
      refine (grandLebesgueIntervalENorm_add_le (β : EReal) (naturalGenFun β γ V)
        (η z₁) (-η z₂) μ).trans ?_
      rw [grandLebesgueIntervalENorm_neg]
      exact (add_le_add (hgls_bd z₁) (hgls_bd z₂)).trans_eq
        (by rw [← ENNReal.ofReal_add hC₅_pos.le hC₅_pos.le, two_mul])
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h_enn).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  · exact ⟨1, zero_lt_one, fun z ↦ (hZ ⟨z⟩).elim, fun z₁ ↦ (hZ ⟨z₁⟩).elim,
      fun z ↦ (hZ ⟨z⟩).elim⟩

/-- Equation `\eqref{Gpsi estimation param}`: uniform $G\psi_\gamma(\beta)$ bound on normalized
partial sums $Y_n(z)$ across $n \ge 1$ and $z \in Z$. -/
theorem normedSum_field_gls_le {Z Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {η : Z → Ω → ℝ} {η_seq : ℕ → Z → Ω → ℝ}
    (h_indep : iIndepFun (fun i ω z ↦ η_seq i z ω) μ)
    (h_ident : ∀ i, IdentDistrib (fun ω z ↦ η_seq i z ω) (fun ω z ↦ η z ω) μ μ)
    {β γ C₅ : ℝ} (hβ : 2 < β) (hγ : -1 < γ) {V : ℝ → ℝ} (hV_pos : ∀ y > 0, 0 < V y)
    (h_cent : ∀ z, IsWeaklyCentered μ (η z))
    (h_gls : ∀ z, grandLebesgueIntervalENorm (β : EReal) (naturalGenFun β γ V) (η z) μ ≤
      ENNReal.ofReal C₅)
    {n : ℕ} (hn : 1 ≤ n) (z : Z) :
    grandLebesgueIntervalENorm (β : EReal) (naturalGenFun β γ V)
        (fun ω ↦ normedSum (fun i ω ↦ η_seq i z ω) n ω) μ ≤
      ENNReal.ofReal (rosenthalFieldConst β * C₅) := by
  have hproj_id : ∀ i, IdentDistrib (fun ω ↦ η_seq i z ω) (η z) μ μ :=
    fun i ↦ (h_ident i).comp (measurable_pi_apply z)
  have hX_id : ∀ i, IdentDistrib (fun ω ↦ η_seq i z ω) (fun ω ↦ η_seq 0 z ω) μ μ :=
    fun i ↦ (hproj_id i).trans (hproj_id 0).symm
  have hX_indep : iIndepFun (fun i ω ↦ η_seq i z ω) μ :=
    h_indep.comp (fun _ f ↦ f z) (fun _ ↦ measurable_pi_apply z)
  have hX_cent : IsWeaklyCentered μ (fun ω ↦ η_seq 0 z ω) := by
    rw [isWeaklyCentered_real_iff]
    have h0 := (isWeaklyCentered_real_iff μ (η z)).mp (h_cent z)
    exact ⟨(hproj_id 0).integrable_iff.mpr h0.1, (hproj_id 0).integral_eq.trans h0.2⟩
  have h0 := normedSum_grandLebesgueIntervalENorm_le hX_indep hX_id hX_cent hβ
    (fun p hp ↦ naturalGenFun_pos_of_gt_neg_one hγ hV_pos hp.2) hn
  rw [grandLebesgueIntervalENorm_congr_identDistrib (hproj_id 0)] at h0
  calc grandLebesgueIntervalENorm (β : EReal) (naturalGenFun β γ V)
        (fun ω ↦ normedSum (fun i ω ↦ η_seq i z ω) n ω) μ
      ≤ ENNReal.ofReal (rosenthalFieldConst β) *
          grandLebesgueIntervalENorm (β : EReal) (naturalGenFun β γ V) (η z) μ := h0
    _ ≤ ENNReal.ofReal (rosenthalFieldConst β) * ENNReal.ofReal C₅ :=
        mul_le_mul_of_nonneg_left (h_gls z) bot_le
    _ = ENNReal.ofReal (rosenthalFieldConst β * C₅) :=
        (ENNReal.ofReal_mul (rosenthalFieldConst_pos β).le).symm

/-- Equation `\eqref{Gpsi difference estimation}`: uniform $G\psi_\gamma(\beta)$ Lipschitz bound
for increments $Y_n(z_1) - Y_n(z_2)$ with respect to the natural pseudo-metric $\rho(z_1, z_2)$. -/
theorem normedSum_field_diff_gls_le {Z Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {η : Z → Ω → ℝ} {η_seq : ℕ → Z → Ω → ℝ}
    (h_indep : iIndepFun (fun i ω z ↦ η_seq i z ω) μ)
    (h_ident : ∀ i, IdentDistrib (fun ω z ↦ η_seq i z ω) (fun ω z ↦ η z ω) μ μ)
    {β γ C₅ : ℝ} (hβ : 2 < β) (hγ : -1 < γ) {V : ℝ → ℝ} (hV_pos : ∀ y > 0, 0 < V y)
    (h_cent : ∀ z, IsWeaklyCentered μ (η z))
    (h_gls : ∀ z, grandLebesgueIntervalENorm (β : EReal) (naturalGenFun β γ V) (η z) μ ≤
      ENNReal.ofReal C₅)
    {n : ℕ} (hn : 1 ≤ n) (z₁ z₂ : Z) :
    grandLebesgueIntervalENorm (β : EReal) (naturalGenFun β γ V)
        (fun ω ↦ normedSum (fun i ω ↦ η_seq i z₁ ω) n ω -
          normedSum (fun i ω ↦ η_seq i z₂ ω) n ω) μ ≤
      ENNReal.ofReal (rosenthalFieldConst β * naturalPseudoDist μ η β γ V z₁ z₂) := by
  have hproj_meas : Measurable (fun f : Z → ℝ ↦ f z₁ - f z₂) :=
    (measurable_pi_apply z₁).sub (measurable_pi_apply z₂)
  have hproj_id : ∀ i, IdentDistrib (fun ω ↦ η_seq i z₁ ω - η_seq i z₂ ω)
      (fun ω ↦ η z₁ ω - η z₂ ω) μ μ := fun i ↦ (h_ident i).comp hproj_meas
  have hX_id : ∀ i, IdentDistrib (fun ω ↦ η_seq i z₁ ω - η_seq i z₂ ω)
      (fun ω ↦ η_seq 0 z₁ ω - η_seq 0 z₂ ω) μ μ := fun i ↦ (hproj_id i).trans (hproj_id 0).symm
  have hX_indep : iIndepFun (fun i ω ↦ η_seq i z₁ ω - η_seq i z₂ ω) μ :=
    h_indep.comp (fun _ f ↦ f z₁ - f z₂) (fun _ ↦ hproj_meas)
  have hdiff_cent : IsWeaklyCentered μ (fun ω ↦ η z₁ ω - η z₂ ω) := by
    rw [isWeaklyCentered_real_iff]
    have h1 := (isWeaklyCentered_real_iff μ (η z₁)).mp (h_cent z₁)
    have h2 := (isWeaklyCentered_real_iff μ (η z₂)).mp (h_cent z₂)
    exact ⟨h1.1.sub h2.1, by rw [integral_sub h1.1 h2.1, h1.2, h2.2, sub_zero]⟩
  have hX_cent : IsWeaklyCentered μ (fun ω ↦ η_seq 0 z₁ ω - η_seq 0 z₂ ω) := by
    rw [isWeaklyCentered_real_iff]
    have h0 := (isWeaklyCentered_real_iff μ (fun ω ↦ η z₁ ω - η z₂ ω)).mp hdiff_cent
    exact ⟨(hproj_id 0).integrable_iff.mpr h0.1, (hproj_id 0).integral_eq.trans h0.2⟩
  have hlin : (fun ω ↦ normedSum (fun i ω ↦ η_seq i z₁ ω) n ω -
        normedSum (fun i ω ↦ η_seq i z₂ ω) n ω) =
      normedSum (fun i ω ↦ η_seq i z₁ ω - η_seq i z₂ ω) n := by
    ext ω
    simp only [normedSum_apply, smul_eq_mul, Finset.sum_sub_distrib, mul_sub]
  rw [hlin]
  have h0 := normedSum_grandLebesgueIntervalENorm_le hX_indep hX_id hX_cent hβ
    (fun p hp ↦ naturalGenFun_pos_of_gt_neg_one hγ hV_pos hp.2) hn
  rw [grandLebesgueIntervalENorm_congr_identDistrib (hproj_id 0)] at h0
  have hfin : grandLebesgueIntervalENorm (β : EReal) (naturalGenFun β γ V)
      (fun ω ↦ η z₁ ω - η z₂ ω) μ ≠ ⊤ := by
    have hsub : (fun ω ↦ η z₁ ω - η z₂ ω) = (fun ω ↦ η z₁ ω + (-η z₂) ω) :=
      funext fun ω ↦ sub_eq_add_neg _ _
    have hlt : grandLebesgueIntervalENorm (β : EReal) (naturalGenFun β γ V)
        (fun ω ↦ η z₁ ω - η z₂ ω) μ < ⊤ := by
      rw [hsub]
      refine (grandLebesgueIntervalENorm_add_le (β : EReal) (naturalGenFun β γ V)
        (η z₁) (-η z₂) μ).trans_lt ?_
      rw [grandLebesgueIntervalENorm_neg]
      exact ENNReal.add_lt_top.mpr
        ⟨(h_gls z₁).trans_lt ENNReal.ofReal_lt_top, (h_gls z₂).trans_lt ENNReal.ofReal_lt_top⟩
    exact hlt.ne
  rw [← ENNReal.ofReal_toReal hfin, ← naturalPseudoDist_def,
    ← ENNReal.ofReal_mul (rosenthalFieldConst_pos β).le] at h0
  exact h0

end UniformGLSBounds

section Chaining

private lemma ciSup_eq_ciSup_dense {Z : Type*} [TopologicalSpace Z] {f : Z → ℝ}
    (hf_cont : Continuous f) {D : Set Z} (hD_dense : Dense D) [Nonempty Z]
    (hbdd : BddAbove (Set.range f)) :
    (⨆ z : Z, f z) = ⨆ y : D, f y.1 := by
  have hD_ne : Nonempty D := let ⟨z₀⟩ := ‹Nonempty Z›
    let ⟨y, _, hyD⟩ := hD_dense.inter_open_nonempty Set.univ isOpen_univ ⟨z₀, Set.mem_univ z₀⟩
    ⟨⟨y, hyD⟩⟩
  have hbddD : BddAbove (Set.range fun y : D ↦ f y.1) :=
    let ⟨M, hM⟩ := hbdd; ⟨M, fun _ ⟨y, hy⟩ ↦ hy ▸ hM ⟨y.1, rfl⟩⟩
  refine le_antisymm (ciSup_le fun z ↦ isClosed_Iic.closure_subset_iff.mpr
    (by rintro _ ⟨y, hy, rfl⟩; exact le_ciSup hbddD ⟨y, hy⟩)
    (hf_cont.continuousOn.image_closure (Set.mem_image_of_mem f (hD_dense z))))
    (ciSup_le fun y ↦ le_ciSup hbdd y.1)

private lemma measurable_ciSup_of_countable_dense {Z Ω : Type*} [TopologicalSpace Z]
    [MeasurableSpace Ω] [Nonempty Z] {D : Set Z} (hD_count : D.Countable)
    (hD_dense : Dense D) {g : Z → Ω → ℝ} (hg_meas : ∀ z, Measurable (g z))
    (hg_nn : ∀ z ω, 0 ≤ g z ω) (hg_cont : ∀ ω, Continuous (fun z ↦ g z ω))
    (hg_bdd : ∀ ω, BddAbove (Set.range fun z ↦ g z ω)) :
    Measurable (fun ω ↦ ⨆ z : Z, g z ω) := by
  have hD_ne : Nonempty D := let ⟨z₀⟩ := ‹Nonempty Z›
    let ⟨y, _, hyD⟩ := hD_dense.inter_open_nonempty Set.univ isOpen_univ ⟨z₀, Set.mem_univ z₀⟩
    ⟨⟨y, hyD⟩⟩
  have : Countable D := hD_count.to_subtype
  have heq : (fun ω ↦ ⨆ z : Z, g z ω) = fun ω ↦ (⨆ y : D, ENNReal.ofReal (g y.1 ω)).toReal := by
    funext ω; rw [ciSup_eq_ciSup_dense (hg_cont ω) hD_dense (hg_bdd ω)]
    obtain ⟨M, hM⟩ := hg_bdd ω
    have hbddD : BddAbove (Set.range fun y : D ↦ g y.1 ω) :=
      ⟨M, fun _ ⟨y, hy⟩ ↦ hy ▸ hM ⟨y.1, rfl⟩⟩
    have htop : (⨆ y : D, ENNReal.ofReal (g y.1 ω)) ≠ ⊤ :=
      ((iSup_le fun y : D ↦ ENNReal.ofReal_le_ofReal (hM ⟨y.1, rfl⟩)).trans_lt
        ENNReal.ofReal_lt_top).ne
    have hnn : 0 ≤ ⨆ y : D, g y.1 ω :=
      let ⟨y₀⟩ := hD_ne; (hg_nn y₀.1 ω).trans (le_ciSup hbddD y₀)
    have hofReal : ENNReal.ofReal (⨆ y : D, g y.1 ω) = ⨆ y : D, ENNReal.ofReal (g y.1 ω) :=
      le_antisymm ((ENNReal.ofReal_le_iff_le_toReal htop).mpr <| ciSup_le fun y : D ↦
        (ENNReal.ofReal_le_iff_le_toReal htop).mp (le_iSup (fun y ↦ ENNReal.ofReal (g y.1 ω)) y))
        (iSup_le fun y : D ↦ ENNReal.ofReal_le_ofReal (le_ciSup hbddD y))
    rw [← hofReal, ENNReal.toReal_ofReal hnn]
  rw [heq]
  exact (Measurable.iSup fun y : D ↦ ENNReal.measurable_ofReal.comp (hg_meas y.1)).ennreal_toReal

/-- Dyadic backward-chaining continuous modification theorem for random fields with
$G\psi_\gamma(\beta)$ increments ($\gamma > -1$) under `repairedEntropyIntegral < ⊤`. -/
theorem theorem_chaining_modification.{u, v} {β γ : ℝ} (hβ : 2 < β) (hγ : -1 < γ)
    {V : ℝ → ℝ} (hV_sv : Asymptotics.IsSlowlyVarying V)
    (hV_cont : ContinuousOn V (Set.Ioi 0)) (hV_pos : ∀ y > 0, 0 < V y) :
    ∃ C_ch > 0,
      ∀ {Z : Type u} [PseudoMetricSpace Z] {Ω : Type v} [MeasurableSpace Ω]
        {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Z → Ω → ℝ},
        (∀ z, Measurable (X z)) →
        ∀ {R₀ M₀ L_X : ℝ}, 0 < R₀ → 0 ≤ M₀ → 0 ≤ L_X →
        (∀ z,
          grandLebesgueIntervalENorm (β : EReal) (naturalGenFun β γ V) (X z) μ ≤
            ENNReal.ofReal M₀) →
        (∀ z₁ z₂,
          grandLebesgueIntervalENorm (β : EReal) (naturalGenFun β γ V)
            (fun ω ↦ X z₁ ω - X z₂ ω) μ ≤
            ENNReal.ofReal (L_X * dist z₁ z₂)) →
        repairedEntropyIntegral (Set.univ : Set Z) R₀ β γ < ⊤ →
        TotallyBounded (Set.univ : Set Z) ∧
        ∃ Y : Z → Ω → ℝ,
          (∀ z, Y z =ᵐ[μ] X z) ∧
          (∀ ω, UniformContinuous (fun z ↦ Y z ω)) ∧
          (∀ z, Measurable (Y z)) ∧
          (∀ ω, BddAbove (Set.range fun z ↦ |Y z ω|)) ∧
          Measurable (fun ω ↦ ⨆ z, |Y z ω|) ∧
          ∀ p ∈ Set.Ico (2 : ℝ) β,
            eLpNorm (fun ω ↦ ⨆ z, |Y z ω|) (ENNReal.ofReal p) μ ≤
              ENNReal.ofReal (C_ch * ((M₀ / R₀ + L_X) *
                (repairedEntropyIntegral (Set.univ : Set Z) R₀ β γ).toReal) *
                naturalGenFun β γ V p) := by
  let K_ψ : ℝ := naturalGenFunTiltConst β γ V
  have hK_pos : 0 < K_ψ := naturalGenFunTiltConst_pos β γ V
  refine ⟨8 * K_ψ + 1, by positivity,
    fun {Z} _ {Ω} _ {μ} _ {X} hX_meas {R₀ M₀ L_X} hR₀ hM₀ hL_X hX_gls hX_lip hE ↦ ?_⟩
  by_cases hZ : Nonempty Z
  · classical
    have : Nonempty Z := hZ
    have htb : TotallyBounded (Set.univ : Set Z) :=
      totallyBounded_of_repairedEntropyIntegral_lt_top hR₀ hβ hγ hE
    let r : ℕ → ℝ := fun k ↦ R₀ * (2 : ℝ)⁻¹ ^ (k + 1)
    let N : ℕ → ℕ := fun k ↦ (Metric.coveringNumber (Real.toNNReal (r k)) (Set.univ : Set Z)).toNat
    let f : ℕ → ℝ := fun k ↦
      r k * (N (k + 1) : ℝ) ^ (1 / β) * (1 + Real.log (N (k + 1) : ℝ)) ^ ((γ + 2) / β)
    have hcov_lt : ∀ k, Metric.coveringNumber (Real.toNNReal (r k)) (Set.univ : Set Z) < ⊤ :=
      fun k ↦ coveringNumber_lt_top_of_repairedEntropyIntegral_lt_top hR₀ hβ hγ hE _
        (Real.toNNReal_pos.mpr (by dsimp [r]; positivity))
    choose T hT_ne _ hT_card hT_cov using fun k ↦
      exists_finset_isCover_of_coveringNumber_lt_top (Set.univ_nonempty (α := Z)) (hcov_lt k)
    have hπ_ex : ∀ k z, ∃ x ∈ T k, dist z x ≤ r k := fun k z ↦ by
      obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.mp (hT_cov k (Set.mem_univ z))
      have h1 := Metric.mem_closedBall.mp hzx
      rw [Real.coe_toNNReal _ (by dsimp [r]; positivity)] at h1
      exact ⟨x, hx, h1⟩
    choose π hπ_mem hπ_dist using hπ_ex
    let D : Set Z := ⋃ k : ℕ, (T k : Set Z)
    have hD_count : D.Countable := Set.countable_iUnion fun k ↦ (T k).countable_toSet
    have htend_r : Tendsto r atTop (𝓝 0) := tendsto_dyadic_radius R₀
    have hD_dense : Dense D := by
      rw [Metric.dense_iff]; intro z ε hε
      obtain ⟨k, hk⟩ := (htend_r.eventually (Iio_mem_nhds hε)).exists
      exact ⟨π k z, Metric.mem_ball.mpr (by rw [dist_comm]; exact (hπ_dist k z).trans_lt hk),
        Set.mem_iUnion.mpr ⟨k, Finset.mem_coe.mpr (hπ_mem k z)⟩⟩
    let F : ℕ → Finset Z := fun m ↦ (Finset.range (m + 1)).biUnion T
    have hF_ne : ∀ m, (F m).Nonempty := fun m ↦
      let ⟨x, hx⟩ := hT_ne 0
      ⟨x, Finset.mem_biUnion.mpr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ m), hx⟩⟩
    have hF_mono : Monotone F := fun m₁ m₂ hm x hx ↦ by
      obtain ⟨k, hk, hxk⟩ := Finset.mem_biUnion.mp hx
      exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr (lt_of_lt_of_le
        (Finset.mem_range.mp hk) (Nat.succ_le_succ hm)), hxk⟩
    have hD_sub_F : ∀ d ∈ D, ∃ m, d ∈ F m := fun d hd ↦ by
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hd
      exact ⟨k, Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k), hk⟩⟩
    have hF_sub_D : ∀ m, (F m : Set Z) ⊆ D := fun m d hd ↦ by
      obtain ⟨k, _, hdk⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hd)
      exact Set.mem_iUnion.mpr ⟨k, Finset.mem_coe.mpr hdk⟩
    obtain ⟨_, _, hf_sum, _⟩ := dyadic_repairedEntropy_summable hR₀ hβ hγ hE
    have hψ2_pos : 0 < naturalGenFun β γ V 2 := naturalGenFun_pos_of_gt_neg_one hγ hV_pos hβ
    have htend_tail : Tendsto (fun m₀ : ℕ ↦ 4 * (L_X * (2 : ℝ)⁻¹ ^ (m₀ + 1) +
        2 * K_ψ * L_X * ∑' j, f (m₀ + j)) * naturalGenFun β γ V 2) atTop (𝓝 0) := by
      have ht1 : Tendsto (fun m₀ : ℕ ↦ (2 : ℝ)⁻¹ ^ (m₀ + 1)) atTop (𝓝 0) := by
        simpa [pow_succ] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
          (by norm_num : (2 : ℝ)⁻¹ < 1)).mul_const 2⁻¹
      have ht2 : Tendsto (fun m₀ : ℕ ↦ ∑' j, f (m₀ + j)) atTop (𝓝 0) := by
        have heq : ∀ m₀ : ℕ, ∑' j, f (m₀ + j) = (∑' j, f j) - ∑ j ∈ Finset.range m₀, f j :=
          fun m₀ ↦ by
            have h : ∑ i ∈ Finset.range m₀, f i + ∑' j, f (j + m₀) = ∑' i, f i :=
              hf_sum.sum_add_tsum_nat_add m₀
            rw [show (fun j ↦ f (j + m₀)) = fun j ↦ f (m₀ + j) from
              funext fun j ↦ by rw [add_comm]] at h
            linarith
        simp_rw [heq]
        exact sub_self (∑' j, f j) ▸ tendsto_const_nhds.sub hf_sum.tendsto_sum_tsum_nat
      simpa using ((ht1.const_mul L_X).add (ht2.const_mul (2 * K_ψ * L_X)) |>.const_mul 4
        |>.mul_const (naturalGenFun β γ V 2))
    have hm₀_ex : ∀ k : ℕ, ∃ m₀ : ℕ, 4 * (L_X * (2 : ℝ)⁻¹ ^ (m₀ + 1) +
        2 * K_ψ * L_X * ∑' j, f (m₀ + j)) * naturalGenFun β γ V 2 ≤ (2 : ℝ)⁻¹ ^ (2 * k + 1) :=
      fun k ↦ (htend_tail.eventually (Iio_mem_nhds (by positivity :
        (0 : ℝ) < (2 : ℝ)⁻¹ ^ (2 * k + 1)))).exists.imp fun _ h ↦ h.le
    choose m₀ hm₀_le using hm₀_ex
    let A_mod : ℕ → ℝ := fun k ↦ 2 * K_ψ * L_X * ((N (m₀ k) : ℝ) ^ 2) ^ (1 / β) *
      (1 + Real.log ((N (m₀ k) : ℝ) ^ 2)) ^ ((γ + 2) / β) * naturalGenFun β γ V 2
    let δ : ℕ → ℝ := fun k ↦ (2 : ℝ)⁻¹ ^ (2 * k + 1) / (A_mod k + 1)
    have hδ_pos : ∀ k, 0 < δ k := fun k ↦ by
      have hN_pos : 1 ≤ N (m₀ k) := by
        dsimp only [N]; rw [← hT_card (m₀ k)]; exact (hT_ne (m₀ k)).card_pos
      have h1 : (1 : ℝ) ≤ (N (m₀ k) : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hN_pos)
      have hA_nn : 0 ≤ A_mod k := by
        dsimp only [A_mod]
        exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity))
          (Real.rpow_nonneg (by linarith [Real.log_nonneg h1]) _)) hψ2_pos.le
      exact div_pos (by positivity) (by linarith)
    let P_mk : ℕ → ℕ → Finset (Z × Z) := fun k m ↦
      (F m ×ˢ F m).filter (fun zw ↦ dist zw.1 zw.2 ≤ δ k)
    have hP_ne : ∀ k m, (P_mk k m).Nonempty := fun k m ↦
      let ⟨z₀, hz₀⟩ := hF_ne m
      ⟨(z₀, z₀), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hz₀, hz₀⟩,
        by rw [dist_self]; exact (hδ_pos k).le⟩⟩
    let W_mk : ℕ → ℕ → Ω → ℝ≥0∞ := fun k m ω ↦
      ENNReal.ofReal ((P_mk k m).sup' (hP_ne k m) fun zw ↦ |X zw.1 ω - X zw.2 ω|)
    let W_k : ℕ → Ω → ℝ≥0∞ := fun k ω ↦ ⨆ m, W_mk k m ω
    have hW_mk_meas : ∀ k m, Measurable (W_mk k m) := fun k m ↦
      ENNReal.measurable_ofReal.comp
        (measurable_finset_sup'_abs (hP_ne k m) fun zw _ ↦ (hX_meas zw.1).sub (hX_meas zw.2))
    have hW_mk_mono : ∀ k, Monotone (W_mk k) := fun k m₁ m₂ hm ω ↦ by
      refine ENNReal.ofReal_le_ofReal (Finset.sup'_le (hP_ne k m₁) _ fun zw hzw ↦ ?_)
      have hzw₂ : zw ∈ P_mk k m₂ := by
        have h1 := Finset.mem_filter.mp hzw
        have h2 := Finset.mem_product.mp h1.1
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hF_mono hm h2.1, hF_mono hm h2.2⟩, h1.2⟩
      exact Finset.le_sup' (fun q : Z × Z ↦ |X q.1 ω - X q.2 ω|) hzw₂
    have hW_k_meas : ∀ k, Measurable (W_k k) := fun k ↦ Measurable.iSup (hW_mk_meas k)
    have hW_k_L2 : ∀ k, (∫⁻ ω, (W_k k ω) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (2 * k)) := fun k ↦ by
      refine eLpNorm_iSup_monotone_le (hW_mk_meas k) (hW_mk_mono k) zero_lt_two fun m ↦ ?_
      have hbd := finset_closePairs_eLpNorm_two_le hX_meas hβ hγ hV_sv hV_cont hV_pos hR₀ hL_X
        hX_lip hE hT_ne hT_card hπ_mem hπ_dist (hF_ne m) (m₀ k) (hδ_pos k)
      dsimp only at hbd
      have hsup_eq : eLpNorm (f := fun ω ↦ (P_mk k m).sup' (hP_ne k m)
          fun zw ↦ |X zw.1 ω - X zw.2 ω|) (ENNReal.ofReal 2) μ =
          (∫⁻ ω, (W_mk k m ω) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (f := fun ω ↦ (P_mk k m).sup' (hP_ne k m)
            fun zw ↦ |X zw.1 ω - X zw.2 ω|) (by positivity) ENNReal.ofReal_ne_top
            (measurable_finset_sup'_abs (hP_ne k m)
              fun zw _ ↦ (hX_meas zw.1).sub (hX_meas zw.2)).aestronglyMeasurable,
          ENNReal.toReal_ofReal zero_le_two]
        congr 1; refine lintegral_congr fun ω ↦ ?_
        have hnn : 0 ≤ (P_mk k m).sup' (hP_ne k m) fun zw ↦ |X zw.1 ω - X zw.2 ω| :=
          let ⟨zw₀, hzw₀⟩ := hP_ne k m
          (abs_nonneg _).trans (Finset.le_sup' (fun zw ↦ |X zw.1 ω - X zw.2 ω|) hzw₀)
        rw [Real.eNorm_eq_ofReal hnn]
      rw [← hsup_eq]
      refine hbd.trans (ENNReal.ofReal_le_ofReal ?_)
      have hN_pos : 1 ≤ N (m₀ k) := by
        dsimp only [N]; rw [← hT_card (m₀ k)]; exact (hT_ne (m₀ k)).card_pos
      have h1 : (1 : ℝ) ≤ (N (m₀ k) : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hN_pos)
      have hA_nn : 0 ≤ A_mod k := by
        dsimp only [A_mod]
        exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity))
          (Real.rpow_nonneg (by linarith [Real.log_nonneg h1]) _)) hψ2_pos.le
      have hmid_le : 2 * K_ψ * (L_X * δ k) * ((N (m₀ k) : ℝ) ^ 2) ^ (1 / β) *
          (1 + Real.log ((N (m₀ k) : ℝ) ^ 2)) ^ ((γ + 2) / β) * naturalGenFun β γ V 2 ≤
          (2 : ℝ)⁻¹ ^ (2 * k + 1) := by
        calc _ = A_mod k * δ k := by dsimp only [A_mod, K_ψ]; ring
          _ = (A_mod k / (A_mod k + 1)) * (2 : ℝ)⁻¹ ^ (2 * k + 1) := by dsimp only [δ]; ring
          _ ≤ 1 * (2 : ℝ)⁻¹ ^ (2 * k + 1) :=
              mul_le_mul_of_nonneg_right ((div_le_one (by linarith)).mpr (by linarith))
                (by positivity)
          _ = (2 : ℝ)⁻¹ ^ (2 * k + 1) := one_mul _
      have hhead_le := hm₀_le k
      dsimp only [K_ψ, f, N, r] at hhead_le hmid_le
      have hpow_sum : (2 : ℝ)⁻¹ ^ (2 * k + 1) + (2 : ℝ)⁻¹ ^ (2 * k + 1) = (2 : ℝ)⁻¹ ^ (2 * k) := by
        rw [pow_succ]; ring
      linarith [hhead_le, hmid_le, hpow_sum]
    let E_mod : ℕ → Set Ω := fun k ↦ {ω | ENNReal.ofReal ((2 : ℝ)⁻¹ ^ k) ≤ W_k k ω}
    have hE_mod_meas : ∀ k, MeasurableSet (E_mod k) := fun k ↦
      (hW_k_meas k) measurableSet_Ici
    have hE_mod_sum : ∑' k : ℕ, μ (E_mod k) ≠ ⊤ := by
      have hterm : ∀ k : ℕ, μ (E_mod k) ≤ ENNReal.ofReal ((4 : ℝ)⁻¹ ^ k) := fun k ↦ by
        have hsub : E_mod k ⊆
            {ω | ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (2 * k)) ≤ (W_k k ω) ^ (2 : ℝ)} := fun ω hω ↦ by
          have h1 := ENNReal.rpow_le_rpow hω zero_le_two
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) zero_le_two,
            show ((2 : ℝ)⁻¹ ^ k) ^ (2 : ℝ) = (2 : ℝ)⁻¹ ^ (2 * k) by
              rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
                ← pow_mul, mul_comm k 2]] at h1
          exact h1
        have hmkv := mul_meas_ge_le_lintegral (μ := μ) ((hW_k_meas k).pow_const (2 : ℝ))
          (ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (2 * k)))
        have hlint : ∫⁻ ω, (W_k k ω) ^ (2 : ℝ) ∂μ ≤
            ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (2 * k)) ^ (2 : ℝ) := by
          have h1 := ENNReal.rpow_le_rpow (hW_k_L2 k) zero_le_two
          rwa [← ENNReal.rpow_mul, one_div_mul_cancel two_ne_zero, ENNReal.rpow_one] at h1
        have hmul : ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (2 * k)) * μ (E_mod k) ≤
            ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (2 * k)) * ENNReal.ofReal ((4 : ℝ)⁻¹ ^ k) := by
          refine ((mul_le_mul_of_nonneg_left (measure_mono hsub) bot_le).trans hmkv).trans ?_
          refine hlint.trans_eq ?_
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) zero_le_two,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
          congr 1; rw [pow_mul]; norm_num
        have hpos_ne0 : ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (2 * k)) ≠ 0 :=
          (ENNReal.ofReal_pos.mpr (by positivity)).ne'
        exact (ENNReal.mul_le_mul_iff_right hpos_ne0 ENNReal.ofReal_ne_top).mp hmul
      have hgeom : Summable (fun k : ℕ ↦ (4 : ℝ)⁻¹ ^ k) :=
        summable_geometric_of_lt_one (by positivity) (by norm_num)
      have hne : ∑' k : ℕ, ENNReal.ofReal ((4 : ℝ)⁻¹ ^ k) ≠ ⊤ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hgeom]
        exact ENNReal.ofReal_ne_top
      exact ((tsum_le_tsum hterm).trans_lt hne.lt_top).ne
    let Ω₁ : Set Ω := ⋃ K : ℕ, ⋂ k ≥ K, (E_mod k)ᶜ
    have hΩ₁_meas : MeasurableSet Ω₁ := MeasurableSet.iUnion fun K ↦
      MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦ (hE_mod_meas k).compl
    have hΩ₁_ae : ∀ᵐ ω ∂μ, ω ∈ Ω₁ := by
      rw [ae_iff]
      refine measure_mono_null (fun ω hω ↦ Filter.mem_limsup_iff_frequently_mem.mpr
        (Filter.frequently_atTop.mpr fun K ↦ by
          by_contra hnot; push Not at hnot
          exact hω (Set.mem_iUnion.mpr ⟨K, Set.mem_iInter₂.mpr hnot⟩)))
        (MeasureTheory.measure_limsup_atTop_eq_zero hE_mod_sum)
    have huc_D : ∀ ω ∈ Ω₁, UniformContinuous (fun d : D ↦ X d.1 ω) := fun ω hω ↦ by
      obtain ⟨K, hK⟩ := Set.mem_iUnion.mp hω
      rw [Metric.uniformContinuous_iff]; intro ε hε
      obtain ⟨k, hkK, hk_eps⟩ : ∃ k ≥ K, (2 : ℝ)⁻¹ ^ k < ε := by
        obtain ⟨k₁, hk₁⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2 : ℝ)⁻¹ < 1)
        exact ⟨max K k₁, le_max_left _ _,
          (pow_le_pow_of_le_one (by positivity) (by norm_num) (le_max_right K k₁)).trans_lt hk₁⟩
      refine ⟨δ k, hδ_pos k, fun d₁ d₂ hd ↦ ?_⟩
      obtain ⟨m₁, hm₁⟩ := hD_sub_F d₁.1 d₁.2
      obtain ⟨m₂, hm₂⟩ := hD_sub_F d₂.1 d₂.2
      set m : ℕ := max m₁ m₂
      have hmem : (d₁.1, d₂.1) ∈ P_mk k m := Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hF_mono (le_max_left _ _) hm₁, hF_mono (le_max_right _ _) hm₂⟩,
          hd.le⟩
      have hW_lt : W_k k ω < ENNReal.ofReal ((2 : ℝ)⁻¹ ^ k) :=
        lt_of_not_ge (Set.mem_iInter₂.mp hK k hkK)
      have hle_W : ENNReal.ofReal |X d₁.1 ω - X d₂.1 ω| ≤ W_k k ω :=
        (ENNReal.ofReal_le_ofReal (Finset.le_sup' (fun zw : Z × Z ↦ |X zw.1 ω - X zw.2 ω|)
          hmem)).trans (le_iSup (fun n ↦ W_mk k n ω) m)
      rw [Real.dist_eq]
      exact ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp (hle_W.trans_lt hW_lt)).trans hk_eps
    let Y : Z → Ω → ℝ := fun z ω ↦ if ω ∈ Ω₁ then hD_dense.extend (fun d : D ↦ X d.1 ω) z else 0
    have hY_uc : ∀ ω, UniformContinuous (fun z ↦ Y z ω) := fun ω ↦ by
      by_cases hω : ω ∈ Ω₁
      · simpa only [Y, ite_eq_left_iff.mpr fun h ↦ (h hω).elim] using
          hD_dense.uniformContinuous_extend (huc_D ω hω)
      · simpa only [Y, ite_eq_right_iff.mpr fun h ↦ (hω h).elim] using uniformContinuous_const
    have hY_eq_D : ∀ ω ∈ Ω₁, ∀ d : D, Y d.1 ω = X d.1 ω := fun ω hω d ↦ by
      dsimp only [Y]; rw [ite_eq_left_iff.mpr fun h ↦ (h hω).elim]
      exact hD_dense.extend_eq (huc_D ω hω).continuous d
    have hY_meas : ∀ z, Measurable (Y z) := fun z ↦ by
      refine measurable_of_tendsto_metrizable (f := fun k ω ↦ Ω₁.indicator (X (π k z)) ω)
        (fun k ↦ (hX_meas (π k z)).indicator hΩ₁_meas) (tendsto_pi_nhds.mpr fun ω ↦ ?_)
      by_cases hω : ω ∈ Ω₁
      · have hπ_tend : Tendsto (fun k ↦ π k z) atTop (𝓝 z) := by
          rw [Metric.tendsto_atTop]; intro ε hε
          obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp htend_r) ε hε
          refine ⟨K, fun k hk ↦ ?_⟩
          have hrk := hK k hk
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (by dsimp [r]; positivity)] at hrk
          rw [dist_comm]; exact (hπ_dist k z).trans_lt hrk
        have hY_tend := ((hY_uc ω).continuous.tendsto z).comp hπ_tend
        refine hY_tend.congr fun k ↦ ?_
        have hD_k : π k z ∈ D := Set.mem_iUnion.mpr ⟨k, Finset.mem_coe.mpr (hπ_mem k z)⟩
        rw [Set.indicator_of_mem hω]
        dsimp only [Function.comp_def]
        exact hY_eq_D ω hω ⟨π k z, hD_k⟩
      · simp [Y, hω]
    have hY_mod : ∀ z, Y z =ᵐ[μ] X z := fun z ↦ by
      let B : ℕ → Set Ω := fun k ↦ {ω | (2 / 3 : ℝ) ^ k ≤ |X z ω - X (π k z) ω|}
      have hB_sum : ∑' k : ℕ, μ (B k) ≠ ⊤ := by
        have hterm : ∀ k : ℕ, μ (B k) ≤
            ENNReal.ofReal ((L_X * (R₀ / 2) * naturalGenFun β γ V 2) ^ 2 * (9 / 16 : ℝ) ^ k) :=
          fun k ↦ by
            have hp2_ne0 : ENNReal.ofReal 2 ≠ 0 := (ENNReal.ofReal_pos.mpr zero_lt_two).ne'
            have hmkv := mul_meas_ge_le_pow_eLpNorm' (μ := μ) hp2_ne0 ENNReal.ofReal_ne_top
              (f := fun ω ↦ X z ω - X (π k z) ω) (ENNReal.ofReal ((2 / 3 : ℝ) ^ k))
            rw [ENNReal.toReal_ofReal zero_le_two] at hmkv
            have hset : B k = {ω | ENNReal.ofReal ((2 / 3 : ℝ) ^ k) ≤
                ‖X z ω - X (π k z) ω‖ₑ} := by
              ext ω; simp only [B, Set.mem_ofPred_eq, Real.eNorm_eq_ofReal_abs]
              exact (ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)).symm
            have hLp_le : eLpNorm (fun ω ↦ X z ω - X (π k z) ω) (ENNReal.ofReal 2) μ ≤
                ENNReal.ofReal (L_X * r k * naturalGenFun β γ V 2) := by
              have h1 := eLpNorm_le_mul_grandLebesgueIntervalENorm
                (X := fun ω ↦ X z ω - X (π k z) ω) (μ := μ) le_rfl
                (EReal.coe_lt_coe_iff.mpr hβ) hψ2_pos
              refine h1.trans ((mul_le_mul_of_nonneg_left ((hX_lip z (π k z)).trans
                (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hπ_dist k z) hL_X)))
                bot_le).trans_eq ?_)
              rw [← ENNReal.ofReal_mul hψ2_pos.le]; congr 1; ring
            have hpow : (eLpNorm (fun ω ↦ X z ω - X (π k z) ω) (ENNReal.ofReal 2) μ) ^ (2 : ℝ) ≤
                ENNReal.ofReal (((2 / 3 : ℝ) ^ k) ^ 2) *
                  ENNReal.ofReal ((L_X * (R₀ / 2) * naturalGenFun β γ V 2) ^ 2 *
                    (9 / 16 : ℝ) ^ k) := by
              refine (ENNReal.rpow_le_rpow hLp_le zero_le_two).trans_eq ?_
              rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (mul_nonneg hL_X
                  (by dsimp [r]; positivity)) hψ2_pos.le) zero_le_two,
                ← ENNReal.ofReal_mul (by positivity)]
              congr 1; rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
              dsimp only [r]
              have hbase : ((2 : ℝ)⁻¹ ^ 2) ^ k = (9 / 16 : ℝ) ^ k * ((2 / 3 : ℝ) ^ 2) ^ k := by
                rw [← mul_pow]; congr 1; norm_num
              calc (L_X * (R₀ * (2 : ℝ)⁻¹ ^ (k + 1)) * naturalGenFun β γ V 2) ^ 2
                  = (L_X * (R₀ / 2) * naturalGenFun β γ V 2) ^ 2 * ((2 : ℝ)⁻¹ ^ k) ^ 2 := by
                    rw [pow_succ]; ring
                _ = (L_X * (R₀ / 2) * naturalGenFun β γ V 2) ^ 2 * ((2 : ℝ)⁻¹ ^ 2) ^ k := by
                    rw [← pow_mul, mul_comm k 2, pow_mul]
                _ = ((2 / 3 : ℝ) ^ k) ^ 2 *
                      ((L_X * (R₀ / 2) * naturalGenFun β γ V 2) ^ 2 * (9 / 16 : ℝ) ^ k) := by
                    rw [hbase, ← pow_mul, mul_comm 2 k, pow_mul]; ring
            rw [← hset, ENNReal.ofReal_rpow_of_nonneg (by positivity) zero_le_two,
              show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hmkv
            exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (by positivity)).ne'
              ENNReal.ofReal_ne_top).mp (hmkv.trans hpow)
        have hgeom : Summable (fun k : ℕ ↦
            (L_X * (R₀ / 2) * naturalGenFun β γ V 2) ^ 2 * (9 / 16 : ℝ) ^ k) :=
          (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _
        have hne : ∑' k : ℕ, ENNReal.ofReal ((L_X * (R₀ / 2) * naturalGenFun β γ V 2) ^ 2 *
            (9 / 16 : ℝ) ^ k) ≠ ⊤ := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hgeom]
          exact ENNReal.ofReal_ne_top
        exact ((tsum_le_tsum hterm).trans_lt hne.lt_top).ne
      have hX_tend : ∀ᵐ ω ∂μ, Tendsto (fun k ↦ X (π k z) ω) atTop (𝓝 (X z ω)) := by
        have hbc : ∀ᵐ ω ∂μ, ∀ᶠ k in atTop, ω ∉ B k := by
          rw [ae_iff]
          exact measure_mono_null (fun ω hω ↦ Filter.mem_limsup_iff_frequently_mem.mpr
            ((Filter.not_eventually.mp hω).mono fun _ h ↦ not_not.mp h))
            (MeasureTheory.measure_limsup_atTop_eq_zero hB_sum)
        filter_upwards [hbc] with ω hω
        rw [Metric.tendsto_atTop]; intro ε hε
        have hlim : Tendsto (fun k : ℕ ↦ (2 / 3 : ℝ) ^ k) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
        obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hω
        obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hlim) ε hε
        refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
        have hlt2 := hN₂ k (le_of_max_le_right hk)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt2
        rw [Real.dist_eq, abs_sub_comm]
        exact (not_le.mp (hN₁ k (le_of_max_le_left hk))).trans hlt2
      filter_upwards [hΩ₁_ae, hX_tend] with ω hω htX
      have htY : Tendsto (fun k ↦ X (π k z) ω) atTop (𝓝 (Y z ω)) := by
        have hπ_tend : Tendsto (fun k ↦ π k z) atTop (𝓝 z) := by
          rw [Metric.tendsto_atTop]; intro ε hε
          obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp htend_r) ε hε
          refine ⟨K, fun k hk ↦ ?_⟩
          have hrk := hK k hk
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (by dsimp [r]; positivity)] at hrk
          rw [dist_comm]; exact (hπ_dist k z).trans_lt hrk
        exact (((hY_uc ω).continuous.tendsto z).comp hπ_tend).congr fun k ↦ by
          dsimp only [Function.comp_def]
          exact hY_eq_D ω hω ⟨π k z, Set.mem_iUnion.mpr ⟨k, Finset.mem_coe.mpr (hπ_mem k z)⟩⟩
      exact tendsto_nhds_unique htY htX
    have hY_bdd : ∀ ω, BddAbove (Set.range fun z ↦ |Y z ω|) := fun ω ↦ by
      have hY_abs_uc : UniformContinuous (fun z ↦ |Y z ω|) := by
        rw [Metric.uniformContinuous_iff]; intro ε hε
        obtain ⟨δ', hδ', huc⟩ := Metric.uniformContinuous_iff.mp (hY_uc ω) ε hε
        exact ⟨δ', hδ', fun {a b} hab ↦ by
          rw [Real.dist_eq]
          exact (abs_abs_sub_abs_le (Y a ω) (Y b ω)).trans_lt
            (by simpa [Real.dist_eq] using huc hab)⟩
      simpa only [Set.image_univ] using (htb.image hY_abs_uc).isBounded.bddAbove
    have hsup_meas : Measurable (fun ω ↦ ⨆ z, |Y z ω|) :=
      measurable_ciSup_of_countable_dense hD_count hD_dense (fun z ↦ (hY_meas z).norm)
        (fun _ _ ↦ abs_nonneg _) (fun ω ↦ (hY_uc ω).continuous.abs) hY_bdd
    have hsup_Lp : ∀ p ∈ Set.Ico (2 : ℝ) β,
        eLpNorm (fun ω ↦ ⨆ z, |Y z ω|) (ENNReal.ofReal p) μ ≤
          ENNReal.ofReal ((8 * K_ψ + 1) *
            ((M₀ / R₀ + L_X) * (repairedEntropyIntegral (Set.univ : Set Z) R₀ β γ).toReal) *
            naturalGenFun β γ V p) := fun p hp ↦ by
      have hp_pos : 0 < p := by linarith [hp.1]
      let g : ℕ → Ω → ℝ≥0∞ := fun m ω ↦ ENNReal.ofReal ((F m).sup' (hF_ne m) fun z ↦ |X z ω|)
      have hg_meas : ∀ m, Measurable (g m) := fun m ↦
        ENNReal.measurable_ofReal.comp (measurable_finset_sup'_abs (hF_ne m) fun z _ ↦ hX_meas z)
      have hg_mono : Monotone g := fun m₁ m₂ hm ω ↦
        ENNReal.ofReal_le_ofReal (Finset.sup'_le (hF_ne m₁) _ fun z hz ↦
          Finset.le_sup' (fun x ↦ |X x ω|) (hF_mono hm hz))
      have hae_eq : (fun ω ↦ ‖⨆ z, |Y z ω|‖ₑ) =ᵐ[μ] fun ω ↦ ⨆ m, g m ω := by
        filter_upwards [hΩ₁_ae] with ω hω
        have hsup_nn : 0 ≤ ⨆ z, |Y z ω| :=
          let ⟨z₀⟩ := hZ; (abs_nonneg _).trans (le_ciSup (hY_bdd ω) z₀)
        rw [Real.eNorm_eq_ofReal hsup_nn,
          ciSup_eq_ciSup_dense (hY_uc ω).continuous.abs hD_dense (hY_bdd ω)]
        have hY_eq_X : (fun d : D ↦ |Y d.1 ω|) = fun d : D ↦ |X d.1 ω| :=
          funext fun d ↦ congrArg abs (hY_eq_D ω hω d)
        rw [hY_eq_X]
        obtain ⟨M_bd, hM_bd⟩ := hY_bdd ω
        have hbddD : BddAbove (Set.range fun d : D ↦ |X d.1 ω|) :=
          ⟨M_bd, by rintro _ ⟨d, rfl⟩; dsimp only; rw [← hY_eq_D ω hω d]; exact hM_bd ⟨d.1, rfl⟩⟩
        have htop : (⨆ m, g m ω) ≠ ⊤ := by
          refine ((iSup_le fun m ↦ ?_).trans_lt (ENNReal.ofReal_lt_top (r := M_bd))).ne
          refine ENNReal.ofReal_le_ofReal (Finset.sup'_le (hF_ne m) _ fun z hz ↦ ?_)
          rw [← hY_eq_D ω hω ⟨z, hF_sub_D m (Finset.mem_coe.mpr hz)⟩]; exact hM_bd ⟨z, rfl⟩
        have hle1 : ⨆ d : D, |X d.1 ω| ≤ (⨆ m, g m ω).toReal := by
          have : Nonempty D := let ⟨z₀⟩ := hZ
            let ⟨y, _, hyD⟩ :=
              hD_dense.inter_open_nonempty Set.univ isOpen_univ ⟨z₀, Set.mem_univ z₀⟩
            ⟨⟨y, hyD⟩⟩
          refine ciSup_le fun d ↦ ?_
          obtain ⟨m, hm⟩ := hD_sub_F d.1 d.2
          exact (ENNReal.ofReal_le_iff_le_toReal htop).mp
            ((ENNReal.ofReal_le_ofReal (Finset.le_sup' (fun z ↦ |X z ω|) hm)).trans
              (le_iSup (fun n ↦ g n ω) m))
        refine le_antisymm ?_ (iSup_le fun m ↦ ENNReal.ofReal_le_ofReal (Finset.sup'_le (hF_ne m) _
          fun z hz ↦ le_ciSup hbddD ⟨z, hF_sub_D m (Finset.mem_coe.mpr hz)⟩))
        exact (ENNReal.ofReal_le_iff_le_toReal htop).mpr hle1
      have hsup_eq : eLpNorm (f := fun ω ↦ ⨆ z, |Y z ω|) (ENNReal.ofReal p) μ =
          (∫⁻ ω, (⨆ m, g m ω) ^ p ∂μ) ^ (1 / p) := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (f := fun ω ↦ ⨆ z, |Y z ω|)
            (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top
            hsup_meas.aestronglyMeasurable,
          ENNReal.toReal_ofReal hp_pos.le]
        congr 1; exact lintegral_congr_ae (hae_eq.mono fun ω hω ↦ by dsimp only at hω ⊢; rw [hω])
      rw [hsup_eq]
      refine eLpNorm_iSup_monotone_le hg_meas hg_mono hp_pos fun m ↦ ?_
      have hFm := finset_sup'_eLpNorm_le_of_chaining hX_meas hβ hγ hV_sv hV_cont hV_pos hR₀ hM₀
        hL_X hX_gls hX_lip hE hT_ne hT_card hπ_mem hπ_dist (hF_ne m) hp.1 hp.2
      have hFm_eq : eLpNorm (f := fun ω ↦ (F m).sup' (hF_ne m) fun z ↦ |X z ω|)
          (ENNReal.ofReal p) μ = (∫⁻ ω, (g m ω) ^ p ∂μ) ^ (1 / p) := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal
            (f := fun ω ↦ (F m).sup' (hF_ne m) fun z ↦ |X z ω|)
            (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top
            (measurable_finset_sup'_abs (hF_ne m) fun z _ ↦ hX_meas z).aestronglyMeasurable,
          ENNReal.toReal_ofReal hp_pos.le]
        congr 1; refine lintegral_congr fun ω ↦ ?_
        have hnn : 0 ≤ (F m).sup' (hF_ne m) fun z ↦ |X z ω| :=
          let ⟨z₀, hz₀⟩ := hF_ne m
          (abs_nonneg _).trans (Finset.le_sup' (fun z ↦ |X z ω|) hz₀)
        rw [Real.eNorm_eq_ofReal hnn]
      rw [← hFm_eq]; exact hFm
    exact ⟨htb, Y, hY_mod, hY_uc, hY_meas, hY_bdd, hsup_meas, hsup_Lp⟩
  · have htb : TotallyBounded (Set.univ : Set Z) := by
      rw [Set.univ_eq_empty_iff.mpr (not_nonempty_iff.mp hZ)]; exact totallyBounded_empty
    have : IsEmpty Z := not_nonempty_iff.mp hZ
    have hsup0 : (fun _ : Ω ↦ ⨆ z : Z, |(0 : ℝ)|) = 0 :=
      funext fun _ ↦ Real.iSup_of_isEmpty _
    refine ⟨htb, fun _ _ ↦ 0, fun z ↦ (hZ ⟨z⟩).elim, fun _ ↦ uniformContinuous_const,
      fun _ ↦ measurable_const, fun _ ↦ ⟨0, fun _ ⟨z, _⟩ ↦ (hZ ⟨z⟩).elim⟩,
      by rw [hsup0]; exact measurable_const, fun p _ ↦ by simp⟩

end Chaining

section Theorem3_1

private lemma exists_sv_const_mul {V : ℝ → ℝ} (hV_sv : Asymptotics.IsSlowlyVarying V)
    (hV_cont : ContinuousOn V (Set.Ioi 0)) (hV_pos : ∀ y > 0, 0 < V y) {c : ℝ} (hc : 0 < c) :
    ∃ C_V > 0, ∀ s ≥ 1, V (c * s) ≤ C_V * V s := by
  obtain ⟨T, hT_pos, _, hpotter⟩ := exists_potter_bound_Ioi hV_sv hV_cont zero_lt_one
  set S₀ : ℝ := max 1 (max T (T / c))
  have hS₀_one : 1 ≤ S₀ := le_max_left _ _
  have hS₀_T : T ≤ S₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hS₀_Tc : T / c ≤ S₀ := (le_max_right _ _).trans (le_max_right _ _)
  have hV_Icc1 : ContinuousOn V (Set.Icc 1 S₀) :=
    hV_cont.mono fun _ hy ↦ zero_lt_one.trans_le hy.1
  have hV_Icc2 : ContinuousOn V (Set.Icc c (c * S₀)) :=
    hV_cont.mono fun _ hy ↦ hc.trans_le hy.1
  obtain ⟨y_min, hy_min_mem, hy_min_le⟩ :=
    isCompact_Icc.exists_isMinOn ⟨1, Set.left_mem_Icc.mpr hS₀_one⟩ hV_Icc1
  obtain ⟨y_max, hy_max_mem, hy_max_ge⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨c, Set.left_mem_Icc.mpr (le_mul_of_one_le_right hc.le hS₀_one)⟩
      hV_Icc2
  set v_min : ℝ := V y_min
  set w_max : ℝ := V y_max
  have hv_min_pos : 0 < v_min := hV_pos y_min (zero_lt_one.trans_le hy_min_mem.1)
  have hw_max_pos : 0 < w_max := hV_pos y_max (hc.trans_le hy_max_mem.1)
  set C_pot : ℝ := 2 * max c c⁻¹
  set C_V : ℝ := max C_pot (w_max / v_min)
  have hC_pot_pos : 0 < C_pot := by positivity
  refine ⟨C_V, hC_pot_pos.trans_le (le_max_left _ _), fun s hs1 ↦ ?_⟩
  have hs_pos : 0 < s := zero_lt_one.trans_le hs1
  have hVs_pos : 0 < V s := hV_pos s hs_pos
  by_cases hs_S₀ : S₀ ≤ s
  · have hs_T : T ≤ s := hS₀_T.trans hs_S₀
    have hcs_T : T ≤ c * s := (div_le_iff₀' hc).mp (hS₀_Tc.trans hs_S₀)
    have hpot := hpotter s hs_T (c * s) hcs_T
    rw [mul_div_cancel_right₀ c hs_pos.ne', Real.rpow_one, Real.rpow_neg_one,
      div_le_iff₀ hVs_pos] at hpot
    exact hpot.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hVs_pos.le)
  · push Not at hs_S₀
    have hmin_s : v_min ≤ V s := hy_min_le ⟨hs1, hs_S₀.le⟩
    have hmax_cs : V (c * s) ≤ w_max :=
      hy_max_ge ⟨le_mul_of_one_le_right hc.le hs1, mul_le_mul_of_nonneg_left hs_S₀.le hc.le⟩
    calc V (c * s) ≤ w_max := hmax_cs
      _ = (w_max / v_min) * v_min := (div_mul_cancel₀ w_max hv_min_pos.ne').symm
      _ ≤ C_V * V s := mul_le_mul (le_max_right _ _) hmin_s hv_min_pos.le
          (hC_pot_pos.trans_le (le_max_left _ _)).le

private lemma sup_tailProb_of_uniform_gls {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : ℕ → Ω → ℝ} {β γ C_sup : ℝ} (hβ : 2 < β) (hγ : -1 < γ)
    (hC_sup : 0 < C_sup) {V : ℝ → ℝ} (hV_sv : Asymptotics.IsSlowlyVarying V)
    (hV_cont : ContinuousOn V (Set.Ioi 0)) (hV_pos : ∀ y > 0, 0 < V y)
    (hS_Lp : ∀ n ≥ 1, ∀ p ∈ Set.Ico (2 : ℝ) β,
      eLpNorm (S n) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (C_sup * naturalGenFun β γ V p)) :
    ∃ C₆ > 0, ∀ u ≥ Real.exp 1,
      (⨆ (n : ℕ) (_ : 1 ≤ n), μ.real {ω | u < S n ω}) ≤
        C₆ * u ^ (-β) * (Real.log u) ^ (γ + 1) * V (Real.log u) := by
  have hbp_pos : 0 < β - 2 := sub_pos.mpr hβ
  obtain ⟨C_V, hC_V_pos, hV_mul⟩ :=
    exists_sv_const_mul hV_sv hV_cont hV_pos (one_div_pos.mpr hbp_pos)
  set M_sup : ℝ := max 1 C_sup
  have hM_ge1 : 1 ≤ M_sup := le_max_left _ _
  set C₆ : ℝ := M_sup ^ β * Real.exp (β - 2) * (β - 2) ^ (-(γ + 1)) * C_V
  have hC₆_pos : 0 < C₆ := by positivity
  refine ⟨C₆, hC₆_pos, fun u hu ↦ ?_⟩
  have hu_pos : 0 < u := (Real.exp_pos 1).trans_le hu
  set s : ℝ := Real.log u
  have hs_ge1 : 1 ≤ s := by simpa [s, Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hu
  have hs_pos : 0 < s := zero_lt_one.trans_le hs_ge1
  have hVs_pos : 0 < V s := hV_pos s hs_pos
  have hrhs_nn : 0 ≤ C₆ * u ^ (-β) * s ^ (γ + 1) * V s := by positivity
  set p : ℝ := β - (β - 2) / s
  have hp_ge2 : 2 ≤ p := by
    have hdiv_le : (β - 2) / s ≤ β - 2 := div_le_self hbp_pos.le hs_ge1
    dsimp only [p]; linarith
  have hp_ltβ : p < β := sub_lt_self _ (div_pos hbp_pos hs_pos)
  have hp_pos : 0 < p := by linarith
  have hbp_eq : β - p = (β - 2) / s := by dsimp only [p]; ring
  have hu_neg_p : u ^ (-p) = u ^ (-β) * Real.exp (β - 2) := by
    have hlog_ne : Real.log u ≠ 0 := hs_pos.ne'
    rw [Real.rpow_def_of_pos hu_pos, Real.rpow_def_of_pos hu_pos, ← Real.exp_add]
    congr 1; dsimp only [p, s]; field_simp [hlog_ne]; ring
  have hθ_le : thetaProfile β γ V p ≤ (β - 2) ^ (-(γ + 1)) * s ^ (γ + 1) * (C_V * V s) := by
    rw [thetaProfile_of_gt_neg_one hγ, hbp_eq, show -γ - 1 = -(γ + 1) by ring,
      Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div,
      Real.div_rpow hs_pos.le hbp_pos.le, div_eq_mul_inv,
      ← Real.rpow_neg hbp_pos.le, mul_comm (s ^ (γ + 1))]
    rw [one_div_div, div_eq_inv_mul, ← one_div]
    exact mul_le_mul_of_nonneg_left (hV_mul s hs_ge1) (by positivity)
  have hM_rpow_le : C_sup ^ p ≤ M_sup ^ β :=
    (Real.rpow_le_rpow hC_sup.le (le_max_right 1 C_sup) hp_pos.le).trans
      (Real.rpow_le_rpow_of_exponent_le hM_ge1 hp_ltβ.le)
  have hbound : ∀ n ≥ 1, μ.real {ω | u < S n ω} ≤ C₆ * u ^ (-β) * s ^ (γ + 1) * V s :=
    fun n hn ↦ by
      have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
      have hmkv := mul_meas_ge_le_pow_eLpNorm' μ hp_ne0 ENNReal.ofReal_ne_top
        (f := S n) (ENNReal.ofReal u)
      rw [ENNReal.toReal_ofReal hp_pos.le] at hmkv
      have hsub : {ω | u < S n ω} ⊆ {ω | ENNReal.ofReal u ≤ ‖S n ω‖ₑ} := fun ω hω ↦ by
        simp only [Set.mem_ofPred_eq] at hω ⊢
        rw [Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (hω.le.trans (le_abs_self _))
      have hLp_pow : (eLpNorm (S n) (ENNReal.ofReal p) μ) ^ p ≤
          ENNReal.ofReal (M_sup ^ β * thetaProfile β γ V p) := by
        have hψ_nn : 0 ≤ naturalGenFun β γ V p :=
          (naturalGenFun_pos_of_gt_neg_one hγ hV_pos hp_ltβ).le
        have h1 := ENNReal.rpow_le_rpow (hS_Lp n hn p ⟨hp_ge2, hp_ltβ⟩) hp_pos.le
        rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hC_sup.le hψ_nn) hp_pos.le,
          Real.mul_rpow hC_sup.le hψ_nn,
          naturalGenFun_rpow_self_of_gt_neg_one hγ hV_pos hp_pos hp_ltβ] at h1
        exact h1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hM_rpow_le
          (thetaProfile_pos_of_gt_neg_one hγ hV_pos hp_ltβ).le))
      have hu_pow_eq : (ENNReal.ofReal u) ^ p = ENNReal.ofReal (u ^ p) :=
        ENNReal.ofReal_rpow_of_nonneg hu_pos.le hp_pos.le
      have hprod_le : ENNReal.ofReal (u ^ p) * μ {ω | u < S n ω} ≤
          ENNReal.ofReal (M_sup ^ β * thetaProfile β γ V p) := by
        calc ENNReal.ofReal (u ^ p) * μ {ω | u < S n ω}
            = (ENNReal.ofReal u) ^ p * μ {ω | u < S n ω} := by rw [hu_pow_eq]
          _ ≤ (ENNReal.ofReal u) ^ p * μ {ω | ENNReal.ofReal u ≤ ‖S n ω‖ₑ} :=
              mul_le_mul_of_nonneg_left (measure_mono hsub) bot_le
          _ ≤ eLpNorm (S n) (ENNReal.ofReal p) μ ^ p := hmkv
          _ ≤ ENNReal.ofReal (M_sup ^ β * thetaProfile β γ V p) := hLp_pow
      have hcancel : ENNReal.ofReal (u ^ (-p)) * ENNReal.ofReal (u ^ p) = 1 := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hu_pos.le _), ← Real.rpow_add hu_pos,
          neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one]
      have hmeas_le : μ {ω | u < S n ω} ≤
          ENNReal.ofReal (C₆ * u ^ (-β) * s ^ (γ + 1) * V s) := by
        calc μ {ω | u < S n ω}
            = ENNReal.ofReal (u ^ (-p)) * (ENNReal.ofReal (u ^ p) * μ {ω | u < S n ω}) := by
              rw [← mul_assoc, hcancel, one_mul]
          _ ≤ ENNReal.ofReal (u ^ (-p)) * ENNReal.ofReal (M_sup ^ β * thetaProfile β γ V p) :=
              mul_le_mul_of_nonneg_left hprod_le bot_le
          _ = ENNReal.ofReal (u ^ (-p) * (M_sup ^ β * thetaProfile β γ V p)) :=
              (ENNReal.ofReal_mul (Real.rpow_nonneg hu_pos.le _)).symm
          _ ≤ ENNReal.ofReal (C₆ * u ^ (-β) * s ^ (γ + 1) * V s) := by
              refine ENNReal.ofReal_le_ofReal ?_; rw [hu_neg_p]
              calc (u ^ (-β) * Real.exp (β - 2)) * (M_sup ^ β * thetaProfile β γ V p)
                  ≤ (u ^ (-β) * Real.exp (β - 2)) *
                      (M_sup ^ β * ((β - 2) ^ (-(γ + 1)) * s ^ (γ + 1) * (C_V * V s))) := by
                    gcongr
                _ = C₆ * u ^ (-β) * s ^ (γ + 1) * V s := by dsimp only [C₆]; ring
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_le).trans_eq
        (ENNReal.toReal_ofReal hrhs_nn)
  exact Real.iSup_le (fun n ↦ Real.iSup_le (fun hn ↦ hbound n hn) hrhs_nn) hrhs_nn

/-- For $\gamma > 0$ and $\beta > 2$, convergence of the paper's power entropic integral
`metricEntropyExpIntegral S C₅ ((γ + 1) / β) < ⊤` implies convergence of
`repairedEntropyIntegral`. -/
theorem repairedEntropyIntegral_lt_top_of_metricEntropyExpIntegral_lt_top
    {Z : Type*} [PseudoMetricSpace Z] {S : Set Z} {C₅ β γ : ℝ} (hβ : 2 < β) (hγ : 0 < γ)
    (hE : metricEntropyExpIntegral S C₅ ((γ + 1) / β) < ⊤) :
    repairedEntropyIntegral S C₅ β γ < ⊤ := by
  set α : ℝ := γ / (γ + 2)
  have hα_pos : 0 < α := div_pos hγ (by linarith)
  set q : ℝ := (γ + 2) / β
  have hq_pos : 0 < q := div_pos (by linarith) (by linarith)
  have hexp_eq : 1 / β + α * q = (γ + 1) / β := by
    dsimp only [α, q]; field_simp [show γ + 2 ≠ 0 by linarith, show β ≠ 0 by linarith]; ring
  set K : ℝ := (1 + 1 / α) ^ q
  have hK_nn : 0 ≤ K := Real.rpow_nonneg (by positivity) _
  have hpt : ∀ ε ∈ Set.Ioc 0 C₅,
      (Metric.coveringNumber (Real.toNNReal ε) S : ℝ≥0∞) ^ (1 / β) *
        (1 + ENNReal.ofReal (Real.log ((Metric.coveringNumber (Real.toNNReal ε) S).toNat : ℝ))) ^
          ((γ + 2) / β) ≤
        ENNReal.ofReal K * (Metric.coveringNumber (Real.toNNReal ε) S : ℝ≥0∞) ^ ((γ + 1) / β) := by
    intro ε _
    cases hc : Metric.coveringNumber (Real.toNNReal ε) S with
    | top =>
      have htop_pow : (⊤ : ℝ≥0∞) ^ ((γ + 1) / β) = ⊤ :=
        ENNReal.top_rpow_of_pos (div_pos (by linarith) (by linarith))
      have hK_pos : ENNReal.ofReal K ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by positivity) _)).ne'
      rw [ENat.toENNReal_top, htop_pow, ENNReal.mul_top hK_pos]; exact le_top
    | coe n =>
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [Nat.cast_zero, ENat.toENNReal_zero,
          ENNReal.zero_rpow_of_pos (by positivity : (0 : ℝ) < 1 / β),
          ENNReal.zero_rpow_of_pos (div_pos (by linarith) (by linarith)), zero_mul, mul_zero]
      · have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
        have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn_ge1
        have hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) ^ α / α :=
          Real.log_le_rpow_div (Nat.cast_nonneg n) hα_pos
        have h1_le : (1 : ℝ) ≤ (n : ℝ) ^ α := Real.one_le_rpow hn_ge1 hα_pos.le
        have hsum_le : 1 + Real.log (n : ℝ) ≤ (1 + 1 / α) * (n : ℝ) ^ α := by
          calc 1 + Real.log (n : ℝ)
              ≤ (n : ℝ) ^ α + (n : ℝ) ^ α / α := add_le_add h1_le hlog_le
            _ = (1 + 1 / α) * (n : ℝ) ^ α := by ring
        have hpow_le : (1 + Real.log (n : ℝ)) ^ q ≤ K * (n : ℝ) ^ (α * q) := by
          calc (1 + Real.log (n : ℝ)) ^ q
              ≤ ((1 + 1 / α) * (n : ℝ) ^ α) ^ q :=
                Real.rpow_le_rpow (by linarith) hsum_le hq_pos.le
            _ = K * ((n : ℝ) ^ α) ^ q := Real.mul_rpow (by positivity) (by positivity)
            _ = K * (n : ℝ) ^ (α * q) := by rw [← Real.rpow_mul (Nat.cast_nonneg n)]
        have hmul_le : (n : ℝ) ^ (1 / β) * (1 + Real.log (n : ℝ)) ^ q ≤
            K * (n : ℝ) ^ ((γ + 1) / β) := by
          calc (n : ℝ) ^ (1 / β) * (1 + Real.log (n : ℝ)) ^ q
              ≤ (n : ℝ) ^ (1 / β) * (K * (n : ℝ) ^ (α * q)) :=
                mul_le_mul_of_nonneg_left hpow_le (Real.rpow_nonneg (Nat.cast_nonneg n) _)
            _ = K * ((n : ℝ) ^ (1 / β) * (n : ℝ) ^ (α * q)) := by ring
            _ = K * (n : ℝ) ^ ((γ + 1) / β) := by
                rw [← Real.rpow_add (Nat.cast_pos.mpr hn), hexp_eq]
        rw [ENat.toNat_natCast, ENat.toENNReal_coe]
        change (n : ℝ≥0∞) ^ (1 / β) * (1 + ENNReal.ofReal (Real.log (n : ℝ))) ^ q ≤
          ENNReal.ofReal K * (n : ℝ≥0∞) ^ ((γ + 1) / β)
        rw [← ENNReal.ofReal_natCast n, ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg n)
            (by positivity),
          ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hlog_nn,
          ENNReal.ofReal_rpow_of_nonneg (by linarith) hq_pos.le,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg n) _),
          ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg n) (by positivity),
          ← ENNReal.ofReal_mul hK_nn]
        exact ENNReal.ofReal_le_ofReal hmul_le
  rw [repairedEntropyIntegral_def]
  calc ∫⁻ ε in Set.Ioc 0 C₅,
        (Metric.coveringNumber (Real.toNNReal ε) S : ℝ≥0∞) ^ (1 / β) *
          (1 + ENNReal.ofReal (Real.log ((Metric.coveringNumber (Real.toNNReal ε) S).toNat : ℝ))) ^
            ((γ + 2) / β)
      ≤ ∫⁻ ε in Set.Ioc 0 C₅,
          ENNReal.ofReal K * (Metric.coveringNumber (Real.toNNReal ε) S : ℝ≥0∞) ^ ((γ + 1) / β) :=
        setLIntegral_mono' measurableSet_Ioc hpt
    _ = ENNReal.ofReal K * metricEntropyExpIntegral S C₅ ((γ + 1) / β) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, metricEntropyExpIntegral_def]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hE

/-- Repaired Theorem 3.1 (when `naturalPseudoDist ≤ dist` and `0 < C₅`) valid for all $\gamma > -1$
under `repairedEntropyIntegral < ⊤`. -/
theorem theorem_3_1_repaired_of_le {Z Ω : Type*} [PseudoMetricSpace Z] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {η : Z → Ω → ℝ} {η_seq : ℕ → Z → Ω → ℝ}
    {β γ C₅ : ℝ} (hβ : 2 < β) (hγ : -1 < γ) (hC₅ : 0 < C₅)
    {V : ℝ → ℝ} (hV_sv : Asymptotics.IsSlowlyVarying V)
    (hV_cont : ContinuousOn V (Set.Ioi 0)) (hV_pos : ∀ y > 0, 0 < V y)
    (hη_meas : ∀ z, Measurable (η z))
    (hη_seq_meas : ∀ i z, Measurable (η_seq i z))
    (hη_sep : ProbabilityTheory.IsSeparableProcess η μ)
    (hη_seq_sep : ∀ i, ProbabilityTheory.IsSeparableProcess (η_seq i) μ)
    (h_indep : iIndepFun (fun i ω z ↦ η_seq i z ω) μ)
    (h_ident : ∀ i, IdentDistrib (fun ω z ↦ η_seq i z ω) (fun ω z ↦ η z ω) μ μ)
    (h_cent : ∀ z, IsWeaklyCentered μ (η z))
    (h_gls : ∀ z, grandLebesgueIntervalENorm (β : EReal) (naturalGenFun β γ V) (η z) μ ≤
      ENNReal.ofReal C₅)
    (hdist : ∀ z₁ z₂ : Z, naturalPseudoDist μ η β γ V z₁ z₂ ≤ dist z₁ z₂)
    (h_ent : repairedEntropyIntegral (Set.univ : Set Z) C₅ β γ < ⊤) :
    TotallyBounded (Set.univ : Set Z) ∧
    (∀ᵐ ω ∂μ, Continuous (fun z ↦ η z ω)) ∧
    (∀ n ≥ 1, ∀ᵐ ω ∂μ, Continuous (fun z ↦ normedSum (fun i ω ↦ η_seq i z ω) n ω)) ∧
    (∃ C₇ > 0, ∀ n ≥ 1, ∀ p ∈ Set.Ico (2 : ℝ) β,
      (∀ᵐ ω ∂μ, BddAbove (Set.range fun z : Z ↦ |normedSum (fun i ω ↦ η_seq i z ω) n ω|)) ∧
      ∫ ω, (⨆ z : Z, |normedSum (fun i ω ↦ η_seq i z ω) n ω|) ^ p ∂μ ≤
        C₇ * thetaProfile β γ V p ∧
      MemLp (fun ω ↦ ⨆ z : Z, |normedSum (fun i ω ↦ η_seq i z ω) n ω|) (ENNReal.ofReal p) μ) ∧
    (∃ C₆ > 0, ∀ u ≥ Real.exp 1,
      (⨆ (n : ℕ) (_ : 1 ≤ n),
        μ.real {ω | u < ⨆ z : Z, |normedSum (fun i ω ↦ η_seq i z ω) n ω|}) ≤
        C₆ * u ^ (-β) * (Real.log u) ^ (γ + 1) * V (Real.log u)) := by
  obtain ⟨C_ch, hC_ch_pos, hch⟩ := theorem_chaining_modification hβ hγ hV_sv hV_cont hV_pos
  have hη_lip : ∀ z₁ z₂ : Z,
      grandLebesgueIntervalENorm (β : EReal) (naturalGenFun β γ V)
        (fun ω ↦ η z₁ ω - η z₂ ω) μ ≤ ENNReal.ofReal (1 * dist z₁ z₂) := by
    intro z₁ z₂
    have hfin : grandLebesgueIntervalENorm (β : EReal) (naturalGenFun β γ V)
        (fun ω ↦ η z₁ ω - η z₂ ω) μ ≠ ⊤ := by
      have hsub : (fun ω ↦ η z₁ ω - η z₂ ω) = (fun ω ↦ η z₁ ω + (-η z₂) ω) :=
        funext fun ω ↦ sub_eq_add_neg _ _
      have hlt : grandLebesgueIntervalENorm (β : EReal) (naturalGenFun β γ V)
          (fun ω ↦ η z₁ ω - η z₂ ω) μ < ⊤ := by
        rw [hsub]
        refine (grandLebesgueIntervalENorm_add_le (β : EReal) (naturalGenFun β γ V)
          (η z₁) (-η z₂) μ).trans_lt ?_
        rw [grandLebesgueIntervalENorm_neg]
        exact ENNReal.add_lt_top.mpr
          ⟨(h_gls z₁).trans_lt ENNReal.ofReal_lt_top, (h_gls z₂).trans_lt ENNReal.ofReal_lt_top⟩
      exact hlt.ne
    rw [← ENNReal.ofReal_toReal hfin, ← naturalPseudoDist_def, one_mul]
    exact ENNReal.ofReal_le_ofReal (hdist z₁ z₂)
  obtain ⟨htb, Y_η, hYη_mod, hYη_uc, _, _, _, _⟩ :=
    hch hη_meas hC₅ hC₅.le zero_le_one h_gls hη_lip h_ent
  have hη_cont : ∀ᵐ ω ∂μ, Continuous (fun z ↦ η z ω) :=
    hη_sep.ae_continuous_of_ae_eq_continuous (fun z ↦ (hYη_mod z).symm)
      (ae_of_all _ fun ω ↦ (hYη_uc ω).continuous)
  have hseq_cont_ex : ∀ i : ℕ, ∃ Y_i : Z → Ω → ℝ,
      (∀ ω, UniformContinuous (fun z ↦ Y_i z ω)) ∧ (∀ᵐ ω ∂μ, ∀ z : Z, η_seq i z ω = Y_i z ω) := by
    intro i
    have hgls_i : ∀ z : Z, grandLebesgueIntervalENorm (β : EReal) (naturalGenFun β γ V)
        (η_seq i z) μ ≤ ENNReal.ofReal C₅ := fun z ↦ by
      have heq := grandLebesgueIntervalENorm_congr_identDistrib
        (b := (β : EReal)) (ψ := naturalGenFun β γ V) ((h_ident i).comp (measurable_pi_apply z))
      change grandLebesgueIntervalENorm (β : EReal) (naturalGenFun β γ V) (η_seq i z) μ =
        grandLebesgueIntervalENorm (β : EReal) (naturalGenFun β γ V) (η z) μ at heq
      exact heq.trans_le (h_gls z)
    have hlip_i : ∀ z₁ z₂ : Z, grandLebesgueIntervalENorm (β : EReal) (naturalGenFun β γ V)
        (fun ω ↦ η_seq i z₁ ω - η_seq i z₂ ω) μ ≤ ENNReal.ofReal (1 * dist z₁ z₂) := by
      intro z₁ z₂
      have hid := (h_ident i).comp ((measurable_pi_apply z₁).sub (measurable_pi_apply z₂))
      have heq := grandLebesgueIntervalENorm_congr_identDistrib
        (b := (β : EReal)) (ψ := naturalGenFun β γ V) hid
      change grandLebesgueIntervalENorm (β : EReal) (naturalGenFun β γ V)
          (fun ω ↦ η_seq i z₁ ω - η_seq i z₂ ω) μ =
        grandLebesgueIntervalENorm (β : EReal) (naturalGenFun β γ V)
          (fun ω ↦ η z₁ ω - η z₂ ω) μ at heq
      exact heq.trans_le (hη_lip z₁ z₂)
    obtain ⟨_, Y_i, hYi_mod, hYi_uc, _, _, _, _⟩ :=
      hch (hη_seq_meas i) hC₅ hC₅.le zero_le_one hgls_i hlip_i h_ent
    exact ⟨Y_i, hYi_uc, (hη_seq_sep i).ae_eq_forall_of_ae_eq_continuous
      (fun z ↦ (hYi_mod z).symm) (ae_of_all _ fun ω ↦ (hYi_uc ω).continuous)⟩
  choose Y_seq hYseq_uc hYseq_eq using hseq_cont_ex
  have hseq_ae : ∀ᵐ ω ∂μ, ∀ i z, η_seq i z ω = Y_seq i z ω := ae_all_iff.mpr hYseq_eq
  have hYn_cont : ∀ n : ℕ, ∀ᵐ ω ∂μ,
      Continuous (fun z ↦ normedSum (fun i ω ↦ η_seq i z ω) n ω) := fun n ↦ by
    filter_upwards [hseq_ae] with ω hω
    have heq : (fun z ↦ normedSum (fun i ω ↦ η_seq i z ω) n ω) =
        fun z ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ i ∈ Finset.range n, Y_seq i z ω := by
      ext z; simp only [normedSum_apply]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ hω i z
    rw [heq]
    exact continuous_const.mul (continuous_finsetSum _ fun i _ ↦ (hYseq_uc i ω).continuous)
  obtain ⟨D, hD_count, hD_sub⟩ := htb.isSeparable
  have hD_dense : Dense D := dense_iff_closure_eq.mpr (Set.univ_subset_iff.mp hD_sub)
  set C₈ : ℝ := rosenthalFieldConst β
  have hC₈_pos : 0 < C₈ := rosenthalFieldConst_pos β
  set I : ℝ := (repairedEntropyIntegral (Set.univ : Set Z) C₅ β γ).toReal
  set C_sup : ℝ := max 1 (C_ch * (2 * C₈ * I))
  have hC_sup_ge1 : 1 ≤ C_sup := le_max_left _ _
  have hC_sup_pos : 0 < C_sup := zero_lt_one.trans_le hC_sup_ge1
  set C₇ : ℝ := C_sup ^ β
  have hC₇_pos : 0 < C₇ := Real.rpow_pos_of_pos hC_sup_pos β
  let S : ℕ → Ω → ℝ := fun n ω ↦ ⨆ z : Z, |normedSum (fun i ω ↦ η_seq i z ω) n ω|
  have hS_step : ∀ n ≥ 1, ∃ W_n : Z → Ω → ℝ,
      (∀ᵐ ω ∂μ, ∀ z : Z, normedSum (fun i ω ↦ η_seq i z ω) n ω = W_n z ω) ∧
      (∀ ω, BddAbove (Set.range fun z ↦ |W_n z ω|)) ∧
      Measurable (fun ω ↦ ⨆ z, |W_n z ω|) ∧
      ∀ p ∈ Set.Ico (2 : ℝ) β,
        eLpNorm (fun ω ↦ ⨆ z, |W_n z ω|) (ENNReal.ofReal p) μ ≤
          ENNReal.ofReal (C_sup * naturalGenFun β γ V p) := by
    intro n hn
    let X_n : Z → Ω → ℝ := fun z ω ↦ normedSum (fun i ω ↦ η_seq i z ω) n ω
    have hXn_meas : ∀ z, Measurable (X_n z) := fun z ↦ by
      have heq : X_n z = ((n : ℝ) ^ (-(1 / 2 : ℝ))) •
          (fun ω ↦ ∑ i ∈ Finset.range n, η_seq i z ω) :=
        funext fun _ ↦ normedSum_apply _ _ _
      rw [heq]
      exact (Finset.measurable_sum _ fun i _ ↦ hη_seq_meas i z).const_smul _
    have hXn_gls : ∀ z, grandLebesgueIntervalENorm (β : EReal) (naturalGenFun β γ V)
        (X_n z) μ ≤ ENNReal.ofReal (C₈ * C₅) :=
      fun z ↦ normedSum_field_gls_le h_indep h_ident hβ hγ hV_pos h_cent h_gls hn z
    have hXn_lip : ∀ z₁ z₂, grandLebesgueIntervalENorm (β : EReal) (naturalGenFun β γ V)
        (fun ω ↦ X_n z₁ ω - X_n z₂ ω) μ ≤ ENNReal.ofReal (C₈ * dist z₁ z₂) := fun z₁ z₂ ↦
      (normedSum_field_diff_gls_le h_indep h_ident hβ hγ hV_pos h_cent h_gls hn z₁ z₂).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hdist z₁ z₂) hC₈_pos.le))
    obtain ⟨_, W_n, hWn_mod, hWn_uc, _, hWn_bdd, hWn_sup_meas, hWn_sup_Lp⟩ :=
      hch hXn_meas hC₅ (mul_nonneg hC₈_pos.le hC₅.le) hC₈_pos.le hXn_gls hXn_lip h_ent
    have hae_D : ∀ᵐ ω ∂μ, ∀ d ∈ D, X_n d ω = W_n d ω :=
      (ae_ball_iff hD_count).mpr fun d _ ↦ (hWn_mod d).symm
    have hXW_ae : ∀ᵐ ω ∂μ, ∀ z : Z, X_n z ω = W_n z ω := by
      filter_upwards [hYn_cont n, hae_D] with ω hcont hEq
      exact congrFun (Continuous.ext_on hD_dense hcont (hWn_uc ω).continuous hEq)
    refine ⟨W_n, hXW_ae, hWn_bdd, hWn_sup_meas, fun p hp ↦ ?_⟩
    refine (hWn_sup_Lp p hp).trans (ENNReal.ofReal_le_ofReal ?_)
    have hcoef : C_ch * ((C₈ * C₅ / C₅ + C₈) * I) ≤ C_sup := by
      rw [mul_div_cancel_right₀ C₈ hC₅.ne', show C₈ + C₈ = 2 * C₈ by ring]
      exact le_max_right _ _
    exact mul_le_mul_of_nonneg_right hcoef
      (naturalGenFun_pos_of_gt_neg_one hγ hV_pos hp.2).le
  have hS_bounds : ∀ n ≥ 1, ∀ p ∈ Set.Ico (2 : ℝ) β,
      (∀ᵐ ω ∂μ, BddAbove (Set.range fun z : Z ↦ |normedSum (fun i ω ↦ η_seq i z ω) n ω|)) ∧
      eLpNorm (S n) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (C_sup * naturalGenFun β γ V p) ∧
      ∫ ω, (S n ω) ^ p ∂μ ≤ C₇ * thetaProfile β γ V p ∧
      MemLp (S n) (ENNReal.ofReal p) μ := by
    intro n hn p hp
    obtain ⟨W_n, hXW_ae, hWn_bdd, hWn_sup_meas, hWn_sup_Lp⟩ := hS_step n hn
    have hbdd_ae : ∀ᵐ ω ∂μ, BddAbove (Set.range fun z : Z ↦
        |normedSum (fun i ω ↦ η_seq i z ω) n ω|) := by
      filter_upwards [hXW_ae] with ω hω
      simpa only [funext fun z ↦ congrArg abs (hω z)] using hWn_bdd ω
    have hsup_ae : S n =ᵐ[μ] fun ω ↦ ⨆ z, |W_n z ω| := by
      filter_upwards [hXW_ae] with ω hω
      dsimp only [S]; congr 1; exact funext fun z ↦ congrArg abs (hω z)
    have hSn_Lp : eLpNorm (S n) (ENNReal.ofReal p) μ ≤
        ENNReal.ofReal (C_sup * naturalGenFun β γ V p) := by
      rw [eLpNorm_congr_ae hsup_ae]; exact hWn_sup_Lp p hp
    have hW_memLp : MemLp (fun ω ↦ ⨆ z, |W_n z ω|) (ENNReal.ofReal p) μ :=
      (hWn_sup_Lp p hp).trans_lt ENNReal.ofReal_lt_top
    have hSn_memLp : MemLp (S n) (ENNReal.ofReal p) μ := hW_memLp.ae_eq hsup_ae.symm
    have hp_pos : 0 < p := by linarith [hp.1]
    have hint_eq : ∫ ω, (S n ω) ^ p ∂μ = ∫ ω, |(⨆ z, |W_n z ω|)| ^ p ∂μ := by
      refine integral_congr_ae (hsup_ae.mono fun ω hω ↦ ?_)
      dsimp only at hω ⊢; rw [hω, abs_of_nonneg (Real.iSup_nonneg fun _ ↦ abs_nonneg _)]
    have hpow_le : ENNReal.ofReal (∫ ω, (S n ω) ^ p ∂μ) ≤
        ENNReal.ofReal (C₇ * thetaProfile β γ V p) := by
      rw [hint_eq, ofReal_integral_abs_rpow_eq_eLpNorm_rpow hWn_sup_meas.aemeasurable
        hp_pos hW_memLp]
      have hψ_nn : 0 ≤ naturalGenFun β γ V p :=
        (naturalGenFun_pos_of_gt_neg_one hγ hV_pos hp.2).le
      have h1 := ENNReal.rpow_le_rpow (hWn_sup_Lp p hp) hp_pos.le
      rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hC_sup_pos.le hψ_nn) hp_pos.le,
        Real.mul_rpow hC_sup_pos.le hψ_nn,
        naturalGenFun_rpow_self_of_gt_neg_one hγ hV_pos hp_pos hp.2] at h1
      refine h1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_
        (thetaProfile_pos_of_gt_neg_one hγ hV_pos hp.2).le))
      exact Real.rpow_le_rpow_of_exponent_le hC_sup_ge1 hp.2.le
    have hint_le : ∫ ω, (S n ω) ^ p ∂μ ≤ C₇ * thetaProfile β γ V p :=
      (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC₇_pos.le
        (thetaProfile_pos_of_gt_neg_one hγ hV_pos hp.2).le)).mp hpow_le
    exact ⟨hbdd_ae, hSn_Lp, hint_le, hSn_memLp⟩
  obtain ⟨C₆, hC₆_pos, htail⟩ := sup_tailProb_of_uniform_gls hβ hγ hC_sup_pos hV_sv hV_cont hV_pos
    (fun n hn p hp ↦ (hS_bounds n hn p hp).2.1)
  exact ⟨htb, hη_cont, fun n hn ↦ hYn_cont n, ⟨C₇, hC₇_pos, fun n hn p hp ↦
    ⟨(hS_bounds n hn p hp).1, (hS_bounds n hn p hp).2.2.1, (hS_bounds n hn p hp).2.2.2⟩⟩,
    C₆, hC₆_pos, htail⟩

/-- Repaired Theorem 3.1 on the natural pseudo-metric space $(Z, \rho)$ (`0 ≤ C₅`) valid for all
$\gamma > -1$ under `repairedEntropyIntegral < ⊤`. -/
theorem theorem_3_1_repaired {Z Ω : Type*} [PseudoMetricSpace Z] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {η : Z → Ω → ℝ} {η_seq : ℕ → Z → Ω → ℝ}
    {β γ C₅ : ℝ} (hβ : 2 < β) (hγ : -1 < γ) (hC₅ : 0 ≤ C₅)
    {V : ℝ → ℝ} (hV_sv : Asymptotics.IsSlowlyVarying V)
    (hV_cont : ContinuousOn V (Set.Ioi 0)) (hV_pos : ∀ y > 0, 0 < V y)
    (hη_meas : ∀ z, Measurable (η z))
    (hη_seq_meas : ∀ i z, Measurable (η_seq i z))
    (hη_sep : ProbabilityTheory.IsSeparableProcess η μ)
    (hη_seq_sep : ∀ i, ProbabilityTheory.IsSeparableProcess (η_seq i) μ)
    (h_indep : iIndepFun (fun i ω z ↦ η_seq i z ω) μ)
    (h_ident : ∀ i, IdentDistrib (fun ω z ↦ η_seq i z ω) (fun ω z ↦ η z ω) μ μ)
    (h_cent : ∀ z, IsWeaklyCentered μ (η z))
    (h_gls : ∀ z, grandLebesgueIntervalENorm (β : EReal) (naturalGenFun β γ V) (η z) μ ≤
      ENNReal.ofReal C₅)
    (hdist : ∀ z₁ z₂ : Z, dist z₁ z₂ = naturalPseudoDist μ η β γ V z₁ z₂)
    (h_ent : repairedEntropyIntegral (Set.univ : Set Z) C₅ β γ < ⊤) :
    TotallyBounded (Set.univ : Set Z) ∧
    (∀ᵐ ω ∂μ, Continuous (fun z ↦ η z ω)) ∧
    (∀ n ≥ 1, ∀ᵐ ω ∂μ, Continuous (fun z ↦ normedSum (fun i ω ↦ η_seq i z ω) n ω)) ∧
    (∃ C₇ > 0, ∀ n ≥ 1, ∀ p ∈ Set.Ico (2 : ℝ) β,
      (∀ᵐ ω ∂μ, BddAbove (Set.range fun z : Z ↦ |normedSum (fun i ω ↦ η_seq i z ω) n ω|)) ∧
      ∫ ω, (⨆ z : Z, |normedSum (fun i ω ↦ η_seq i z ω) n ω|) ^ p ∂μ ≤
        C₇ * thetaProfile β γ V p ∧
      MemLp (fun ω ↦ ⨆ z : Z, |normedSum (fun i ω ↦ η_seq i z ω) n ω|) (ENNReal.ofReal p) μ) ∧
    (∃ C₆ > 0, ∀ u ≥ Real.exp 1,
      (⨆ (n : ℕ) (_ : 1 ≤ n),
        μ.real {ω | u < ⨆ z : Z, |normedSum (fun i ω ↦ η_seq i z ω) n ω|}) ≤
        C₆ * u ^ (-β) * (Real.log u) ^ (γ + 1) * V (Real.log u)) := by
  rcases eq_or_lt_of_le hC₅ with rfl | hC₅_pos
  · have hη_gls0 : ∀ z : Z,
        grandLebesgueIntervalENorm (β : EReal) (naturalGenFun β γ V) (η z) μ = 0 := fun z ↦
      nonpos_iff_eq_zero.mp ((h_gls z).trans_eq ENNReal.ofReal_zero)
    have hη_ae0 : ∀ z : Z, η z =ᵐ[μ] (0 : Ω → ℝ) := fun z ↦ by
      have hψ2 : 0 < naturalGenFun β γ V 2 := naturalGenFun_pos_of_gt_neg_one hγ hV_pos hβ
      have hL2 : eLpNorm (η z) (ENNReal.ofReal 2) μ = 0 := nonpos_iff_eq_zero.mp <|
        (eLpNorm_le_mul_grandLebesgueIntervalENorm (X := η z) (μ := μ) le_rfl
          (EReal.coe_lt_coe_iff.mpr hβ) hψ2).trans_eq (by rw [hη_gls0 z, mul_zero])
      exact (eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.mpr zero_lt_two).ne').mp hL2
    have hseq_ae0 : ∀ i z, η_seq i z =ᵐ[μ] (0 : Ω → ℝ) := fun i z ↦ by
      have hψ2 : 0 < naturalGenFun β γ V 2 := naturalGenFun_pos_of_gt_neg_one hγ hV_pos hβ
      have hgls_i : grandLebesgueIntervalENorm (β : EReal) (naturalGenFun β γ V)
          (η_seq i z) μ = 0 := by
        have heq := grandLebesgueIntervalENorm_congr_identDistrib (b := (β : EReal))
          (ψ := naturalGenFun β γ V) ((h_ident i).comp (measurable_pi_apply z))
        change grandLebesgueIntervalENorm (β : EReal) (naturalGenFun β γ V) (η_seq i z) μ =
          grandLebesgueIntervalENorm (β : EReal) (naturalGenFun β γ V) (η z) μ at heq
        exact heq.trans (hη_gls0 z)
      have hL2 : eLpNorm (η_seq i z) (ENNReal.ofReal 2) μ = 0 := nonpos_iff_eq_zero.mp <|
        (eLpNorm_le_mul_grandLebesgueIntervalENorm (X := η_seq i z) (μ := μ) le_rfl
          (EReal.coe_lt_coe_iff.mpr hβ) hψ2).trans_eq (by rw [hgls_i, mul_zero])
      exact (eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.mpr zero_lt_two).ne').mp hL2
    have hdist0 : ∀ z₁ z₂ : Z, dist z₁ z₂ = 0 := fun z₁ z₂ ↦ by
      rw [hdist z₁ z₂, naturalPseudoDist_def]
      have hsub : (fun ω ↦ η z₁ ω - η z₂ ω) = (fun ω ↦ η z₁ ω + (-η z₂) ω) :=
        funext fun ω ↦ sub_eq_add_neg _ _
      have h0 : grandLebesgueIntervalENorm (β : EReal) (naturalGenFun β γ V)
          (fun ω ↦ η z₁ ω - η z₂ ω) μ = 0 := nonpos_iff_eq_zero.mp <| by
        rw [hsub]
        refine (grandLebesgueIntervalENorm_add_le (β : EReal) (naturalGenFun β γ V)
          (η z₁) (-η z₂) μ).trans ?_
        rw [grandLebesgueIntervalENorm_neg, hη_gls0 z₁, hη_gls0 z₂, add_zero]
      rw [h0, ENNReal.toReal_zero]
    have htb : TotallyBounded (Set.univ : Set Z) := by
      rw [Metric.totallyBounded_iff]; intro ε hε
      by_cases hZ : Nonempty Z
      · obtain ⟨z₀⟩ := hZ; refine ⟨{z₀}, Set.finite_singleton z₀, fun z _ ↦ ?_⟩
        simp [Metric.mem_ball, hdist0 z z₀, hε]
      · exact ⟨∅, Set.finite_empty, fun z _ ↦ (hZ ⟨z⟩).elim⟩
    have hη_cont : ∀ᵐ ω ∂μ, Continuous (fun z ↦ η z ω) :=
      hη_sep.ae_continuous_of_ae_eq_continuous (Y := fun _ _ ↦ (0 : ℝ)) hη_ae0
        (ae_of_all _ fun _ ↦ continuous_const)
    have hseq_all0 : ∀ᵐ ω ∂μ, ∀ i z, η_seq i z ω = 0 := ae_all_iff.mpr fun i ↦
      (hη_seq_sep i).ae_eq_forall_of_ae_eq_continuous (Y := fun _ _ ↦ (0 : ℝ)) (hseq_ae0 i)
        (ae_of_all _ fun _ ↦ continuous_const)
    have hYn_zero : ∀ n ≥ 1, ∀ᵐ ω ∂μ, ∀ z : Z,
        normedSum (fun i ω ↦ η_seq i z ω) n ω = 0 := fun n _ ↦ by
      filter_upwards [hseq_all0] with ω hω z
      simp [normedSum_apply, hω _ z]
    have hYn_cont : ∀ n ≥ 1, ∀ᵐ ω ∂μ,
        Continuous (fun z ↦ normedSum (fun i ω ↦ η_seq i z ω) n ω) := fun n hn ↦ by
      filter_upwards [hYn_zero n hn] with ω hω
      simpa only [show (fun z ↦ normedSum (fun i ω ↦ η_seq i z ω) n ω) = fun _ ↦ 0 from
        funext hω] using continuous_const
    have hsup_zero : ∀ n ≥ 1,
        (fun ω ↦ ⨆ z : Z, |normedSum (fun i ω ↦ η_seq i z ω) n ω|) =ᵐ[μ] 0 := fun n hn ↦ by
      filter_upwards [hYn_zero n hn] with ω hω
      change (⨆ z : Z, |normedSum (fun i ω ↦ η_seq i z ω) n ω|) = (0 : ℝ)
      exact le_antisymm (Real.iSup_le (fun z ↦ by rw [hω z, abs_zero]) le_rfl)
        (Real.iSup_nonneg fun _ ↦ abs_nonneg _)
    refine ⟨htb, hη_cont, hYn_cont, ⟨1, zero_lt_one, fun n hn p hp ↦ ?_⟩, 1, zero_lt_one,
      fun u hu ↦ ?_⟩
    · refine ⟨?_, ?_, (MemLp.zero).ae_eq (hsup_zero n hn).symm⟩
      · filter_upwards [hYn_zero n hn] with ω hω
        exact ⟨0, by rintro _ ⟨z, rfl⟩; dsimp only; rw [hω z, abs_zero]⟩
      · have hp_ne0 : p ≠ 0 := by linarith [hp.1]
        have hint : ∫ ω, (⨆ z : Z, |normedSum (fun i ω ↦ η_seq i z ω) n ω|) ^ p ∂μ = 0 := by
          rw [integral_congr_ae ((hsup_zero n hn).mono fun ω hω ↦ by
            simp only [Pi.zero_apply] at hω; rw [hω, Real.zero_rpow hp_ne0]), integral_zero]
        rw [hint, one_mul]
        exact (thetaProfile_pos_of_gt_neg_one hγ hV_pos hp.2).le
    · have hu_pos : 0 < u := (Real.exp_pos 1).trans_le hu
      have hs_ge1 : 1 ≤ Real.log u := by
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hu
      have hVs_pos : 0 < V (Real.log u) := hV_pos _ (zero_lt_one.trans_le hs_ge1)
      have hprob0 : ∀ n ≥ 1,
          μ.real {ω | u < ⨆ z : Z, |normedSum (fun i ω ↦ η_seq i z ω) n ω|} = 0 := fun n hn ↦ by
        have hset_ae : {ω | u < ⨆ z : Z, |normedSum (fun i ω ↦ η_seq i z ω) n ω|} =ᵐ[μ]
            (∅ : Set Ω) := by
          have hcomp : ({ω | u < ⨆ z : Z, |normedSum (fun i ω ↦ η_seq i z ω) n ω|} : Set Ω)ᶜ =ᵐ[μ]
              (Set.univ : Set Ω) := by
            filter_upwards [hsup_zero n hn] with ω hω
            change (⨆ z : Z, |normedSum (fun i ω ↦ η_seq i z ω) n ω|) = (0 : ℝ) at hω
            simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_univ, not_lt, hω]
            exact iff_true_intro hu_pos.le
          have h1 := ae_eq_set_compl.mp hcomp; rwa [Set.compl_univ] at h1
        rw [measureReal_congr hset_ae, measureReal_empty]
      have hsup0 :
          (⨆ (n : ℕ) (_ : 1 ≤ n),
            μ.real {ω | u < ⨆ z : Z, |normedSum (fun i ω ↦ η_seq i z ω) n ω|}) = 0 :=
        le_antisymm (Real.iSup_le (fun n ↦ Real.iSup_le (fun hn ↦ (hprob0 n hn).le) le_rfl) le_rfl)
          (Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ measureReal_nonneg)
      rw [hsup0]; positivity
  · exact theorem_3_1_repaired_of_le hβ hγ hC₅_pos hV_sv hV_cont hV_pos hη_meas hη_seq_meas
      hη_sep hη_seq_sep h_indep h_ident h_cent h_gls (fun z₁ z₂ ↦ (hdist z₁ z₂).symm.le) h_ent

/-- Verbatim Theorem 3.1 (when `naturalPseudoDist ≤ dist` and `0 < C₅`) for $\gamma > 0$ under
`metricEntropyExpIntegral (Set.univ : Set Z) C₅ ((γ + 1) / β) < ⊤`. -/
theorem theorem_3_1_verbatim_of_le {Z Ω : Type*} [PseudoMetricSpace Z] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {η : Z → Ω → ℝ} {η_seq : ℕ → Z → Ω → ℝ}
    {β γ C₅ : ℝ} (hβ : 2 < β) (hγ : 0 < γ) (hC₅ : 0 < C₅)
    {V : ℝ → ℝ} (hV_sv : Asymptotics.IsSlowlyVarying V)
    (hV_cont : ContinuousOn V (Set.Ioi 0)) (hV_pos : ∀ y > 0, 0 < V y)
    (hη_meas : ∀ z, Measurable (η z))
    (hη_seq_meas : ∀ i z, Measurable (η_seq i z))
    (hη_sep : ProbabilityTheory.IsSeparableProcess η μ)
    (hη_seq_sep : ∀ i, ProbabilityTheory.IsSeparableProcess (η_seq i) μ)
    (h_indep : iIndepFun (fun i ω z ↦ η_seq i z ω) μ)
    (h_ident : ∀ i, IdentDistrib (fun ω z ↦ η_seq i z ω) (fun ω z ↦ η z ω) μ μ)
    (h_cent : ∀ z, IsWeaklyCentered μ (η z))
    (h_gls : ∀ z, grandLebesgueIntervalENorm (β : EReal) (naturalGenFun β γ V) (η z) μ ≤
      ENNReal.ofReal C₅)
    (hdist : ∀ z₁ z₂ : Z, naturalPseudoDist μ η β γ V z₁ z₂ ≤ dist z₁ z₂)
    (h_ent : metricEntropyExpIntegral (Set.univ : Set Z) C₅ ((γ + 1) / β) < ⊤) :
    TotallyBounded (Set.univ : Set Z) ∧
    (∀ᵐ ω ∂μ, Continuous (fun z ↦ η z ω)) ∧
    (∀ n ≥ 1, ∀ᵐ ω ∂μ, Continuous (fun z ↦ normedSum (fun i ω ↦ η_seq i z ω) n ω)) ∧
    (∃ C₇ > 0, ∀ n ≥ 1, ∀ p ∈ Set.Ico (2 : ℝ) β,
      (∀ᵐ ω ∂μ, BddAbove (Set.range fun z : Z ↦ |normedSum (fun i ω ↦ η_seq i z ω) n ω|)) ∧
      ∫ ω, (⨆ z : Z, |normedSum (fun i ω ↦ η_seq i z ω) n ω|) ^ p ∂μ ≤
        C₇ * thetaProfile β γ V p ∧
      MemLp (fun ω ↦ ⨆ z : Z, |normedSum (fun i ω ↦ η_seq i z ω) n ω|) (ENNReal.ofReal p) μ) ∧
    (∃ C₆ > 0, ∀ u ≥ Real.exp 1,
      (⨆ (n : ℕ) (_ : 1 ≤ n),
        μ.real {ω | u < ⨆ z : Z, |normedSum (fun i ω ↦ η_seq i z ω) n ω|}) ≤
        C₆ * u ^ (-β) * (Real.log u) ^ (γ + 1) * V (Real.log u)) :=
  theorem_3_1_repaired_of_le hβ (by linarith : -1 < γ) hC₅ hV_sv hV_cont hV_pos hη_meas
    hη_seq_meas hη_sep hη_seq_sep h_indep h_ident h_cent h_gls hdist
    (repairedEntropyIntegral_lt_top_of_metricEntropyExpIntegral_lt_top hβ hγ h_ent)

/-- Verbatim Theorem 3.1 on $(Z, \rho)$ (`0 ≤ C₅`) for $\gamma > 0$ under
`metricEntropyExpIntegral (Set.univ : Set Z) C₅ ((γ + 1) / β) < ⊤`. -/
theorem theorem_3_1_verbatim {Z Ω : Type*} [PseudoMetricSpace Z] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {η : Z → Ω → ℝ} {η_seq : ℕ → Z → Ω → ℝ}
    {β γ C₅ : ℝ} (hβ : 2 < β) (hγ : 0 < γ) (hC₅ : 0 ≤ C₅)
    {V : ℝ → ℝ} (hV_sv : Asymptotics.IsSlowlyVarying V)
    (hV_cont : ContinuousOn V (Set.Ioi 0)) (hV_pos : ∀ y > 0, 0 < V y)
    (hη_meas : ∀ z, Measurable (η z))
    (hη_seq_meas : ∀ i z, Measurable (η_seq i z))
    (hη_sep : ProbabilityTheory.IsSeparableProcess η μ)
    (hη_seq_sep : ∀ i, ProbabilityTheory.IsSeparableProcess (η_seq i) μ)
    (h_indep : iIndepFun (fun i ω z ↦ η_seq i z ω) μ)
    (h_ident : ∀ i, IdentDistrib (fun ω z ↦ η_seq i z ω) (fun ω z ↦ η z ω) μ μ)
    (h_cent : ∀ z, IsWeaklyCentered μ (η z))
    (h_gls : ∀ z, grandLebesgueIntervalENorm (β : EReal) (naturalGenFun β γ V) (η z) μ ≤
      ENNReal.ofReal C₅)
    (hdist : ∀ z₁ z₂ : Z, dist z₁ z₂ = naturalPseudoDist μ η β γ V z₁ z₂)
    (h_ent : metricEntropyExpIntegral (Set.univ : Set Z) C₅ ((γ + 1) / β) < ⊤) :
    TotallyBounded (Set.univ : Set Z) ∧
    (∀ᵐ ω ∂μ, Continuous (fun z ↦ η z ω)) ∧
    (∀ n ≥ 1, ∀ᵐ ω ∂μ, Continuous (fun z ↦ normedSum (fun i ω ↦ η_seq i z ω) n ω)) ∧
    (∃ C₇ > 0, ∀ n ≥ 1, ∀ p ∈ Set.Ico (2 : ℝ) β,
      (∀ᵐ ω ∂μ, BddAbove (Set.range fun z : Z ↦ |normedSum (fun i ω ↦ η_seq i z ω) n ω|)) ∧
      ∫ ω, (⨆ z : Z, |normedSum (fun i ω ↦ η_seq i z ω) n ω|) ^ p ∂μ ≤
        C₇ * thetaProfile β γ V p ∧
      MemLp (fun ω ↦ ⨆ z : Z, |normedSum (fun i ω ↦ η_seq i z ω) n ω|) (ENNReal.ofReal p) μ) ∧
    (∃ C₆ > 0, ∀ u ≥ Real.exp 1,
      (⨆ (n : ℕ) (_ : 1 ≤ n),
        μ.real {ω | u < ⨆ z : Z, |normedSum (fun i ω ↦ η_seq i z ω) n ω|}) ≤
        C₆ * u ^ (-β) * (Real.log u) ^ (γ + 1) * V (Real.log u)) :=
  theorem_3_1_repaired hβ (by linarith : -1 < γ) hC₅ hV_sv hV_cont hV_pos hη_meas
    hη_seq_meas hη_sep hη_seq_sep h_indep h_ident h_cent h_gls hdist
    (repairedEntropyIntegral_lt_top_of_metricEntropyExpIntegral_lt_top hβ hγ h_ent)

end Theorem3_1

end Papers.arxiv_2110_03429
