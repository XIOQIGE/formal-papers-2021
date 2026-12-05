module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Garibaldi, Irene Inoquio-Renteria,
   "A Ruelle–Perron–Frobenius theorem for expanding circle maps with an indifferent fixed
   point", arXiv:2111.12882, https://arxiv.org/abs/2111.12882, DOI:
   https://doi.org/10.1007/s11005-022-01573-8. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_12882.Moduli
public import Papers.arxiv_2111_12882.Gibbs

import PaperLib.Dynamics.Circle.OrderCocycle
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Concrete Corollaries and Joint Non-Vacuity Witnesses (`arXiv:2111.12882`)

Formalizes Corollaries A and B (`main.tex:235-253`) together with joint non-vacuity witnesses:
- `RuellePerronFrobeniusGibbs`: combined Ruelle–Perron–Frobenius and unique Gibbs–equilibrium
  conclusion for a map $T \in \mathscr{F}$, potential $f$, and eigenfunction modulus $\Omega$.
- `corollary_A_for_any_concave_alphaBeta` and `corollary_A_manneville_pomeau`: Ruelle–Perron–
  Frobenius and unique Gibbs–equilibrium results for the Manneville–Pomeau family
  $T_s(x) = x + x^{s+1} \bmod 1$ with Kloeckner moduli $\omega_{\alpha,\beta}$ and
  $\omega_{\alpha-s,\beta}$.
- `corollary_B_for_any_concave_thresholds` and `corollary_B_slowly_varying`: Ruelle–Perron–
  Frobenius and unique Gibbs–equilibrium results for slowly varying maps with $W_k(x) \sim
  A_k (\log^k (1/x))^{-1}$ and iterated-logarithm moduli.
- `exists_nonvacuous_manneville_rpf_gibbs_witness` and `exists_nonvacuous_slowly_varying_witness`:
  concrete parameter instantiations with non-constant continuous potentials verifying joint
  satisfiability of all hypotheses and conclusions.
-/

public section

namespace Papers.arxiv_2111_12882

open scoped Topology ENNReal
open Filter Function MeasureTheory Set

/-- Combined Ruelle–Perron–Frobenius and unique Gibbs–equilibrium conclusion for a circle map
$T \in \mathscr{F}$, continuous potential $f$, and eigenfunction regularity modulus $\Omega$. -/
abbrev RuellePerronFrobeniusGibbs {T : UnitAddCircle → UnitAddCircle} (hT : InFamilyF T)
    (Ω : ℝ → ℝ) (f : C(UnitAddCircle, ℝ)) : Prop :=
  ∃ (ν : ProbabilityMeasure UnitAddCircle) (χ : ℝ) (h : C(UnitAddCircle, ℝ)),
    (0 < χ ∧ (∀ x, 0 < h x) ∧ HasModulus Ω h ∧
      ∫ x, h x ∂(ν : Measure UnitAddCircle) = 1 ∧
      transferDualMeasure hT f (ν : Measure UnitAddCircle) =
        ENNReal.ofReal χ • (ν : Measure UnitAddCircle) ∧
      transferOp hT f h = χ • h ∧
      (∀ ψ : C(UnitAddCircle, ℝ), transferOp hT f ψ = χ • ψ → ∃ a : ℝ, ψ = a • h) ∧
      (∀ (c : ℂ) (ψ : C(UnitAddCircle, ℂ)), ψ ≠ 0 →
        transferOpComplex hT f ψ = c • ψ → χ ≤ ‖c‖ → c = (χ : ℂ)) ∧
      (∀ ψ : C(UnitAddCircle, ℝ),
        Tendsto (fun n : ℕ ↦ (χ⁻¹) ^ n • (transferOp hT f)^[n] ψ) atTop
          (𝓝 ((∫ x, ψ x ∂(ν : Measure UnitAddCircle)) • h)))) ∧
    (let μ := eigenEquilibriumMeasure ν h
     (IsProbabilityMeasure μ ∧ MeasurePreserving T μ μ) ∧
       (circleMeasureFreeEnergy T f μ = Real.log χ ∧
         Real.log χ = variationalPressure T f) ∧
       (∀ m : Measure UnitAddCircle, IsProbabilityMeasure m → MeasurePreserving T m m →
         m ≠ μ → circleMeasureFreeEnergy T f m < variationalPressure T f) ∧
       (∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r ∈ Set.Ioo 0 r₀, ∃ K_r : ℝ, 0 < K_r ∧
         ∀ (x : UnitAddCircle) (n : ℕ), 1 ≤ n →
           K_r⁻¹ ≤ μ.real (dynamicBall T x n r) /
             Real.exp (birkhoffSum T f n x - (n : ℝ) * variationalPressure T f) ∧
           μ.real (dynamicBall T x n r) /
             Real.exp (birkhoffSum T f n x - (n : ℝ) * variationalPressure T f) ≤ K_r))

private theorem rpf_and_equilibrium_gibbs_of_compat
    {T : UnitAddCircle → UnitAddCircle} {ω Ω : ℝ → ℝ} {f : C(UnitAddCircle, ℝ)}
    (hT : InFamilyF T) (hω : IsConcaveModulus ω) (hΩ : IsConcaveModulus Ω)
    (hcomp : IsTCompatible T ω Ω) (hf : HasModulus ω f) :
    RuellePerronFrobeniusGibbs hT Ω f := by
  obtain ⟨ν, χ, h, hχ_pos, hh_pos, hh_mod, hh_int, hν_meas, hh_eig, hsimple, hmax, hconv⟩ :=
    theorem_1_ruelle_perron_frobenius hT hω hΩ hcomp hf
  exact ⟨ν, χ, h,
    ⟨hχ_pos, hh_pos, hh_mod, hh_int, hν_meas, hh_eig, hsimple, hmax, hconv⟩,
    theorem_2_equilibrium_and_gibbs hT hω hΩ hcomp hf hχ_pos hh_pos hh_int hν_meas hh_eig⟩

private lemma hasModulus_comp_dist_zero {ω : ℝ → ℝ} (hω : IsConcaveModulus ω) :
    HasModulus ω (fun z : UnitAddCircle ↦ ω (dist z 0)) := by
  rw [hasModulus_iff]
  refine ⟨1, zero_lt_one, fun x y ↦ ?_⟩
  rw [one_mul]
  have hle : ∀ u v : UnitAddCircle, dist v 0 ≤ dist u 0 →
      ω (dist u 0) - ω (dist v 0) ≤ ω (dist u v) := fun u v huv ↦ by
    have htri : dist u 0 ≤ dist u v + dist v 0 := dist_triangle u v 0
    have hmono := hω.monotoneOn dist_nonneg (add_nonneg dist_nonneg dist_nonneg) htri
    have hsub := hω.subadditive (dist_nonneg (x := u) (y := v)) (dist_nonneg (x := v) (y := 0))
    linarith
  rcases le_total (dist y 0) (dist x 0) with hxy | hyx
  · rw [abs_of_nonneg (sub_nonneg.mpr (hω.monotoneOn dist_nonneg dist_nonneg hxy))]
    exact hle x y hxy
  · rw [abs_of_nonpos (sub_nonpos.mpr (hω.monotoneOn dist_nonneg dist_nonneg hyx)), neg_sub,
      dist_comm x y]
    exact hle y x hyx

private lemma dist_half_zero_unitAddCircle :
    dist ((1 / 2 : ℝ) : UnitAddCircle) (0 : UnitAddCircle) = 1 / 2 := by
  change dist ((1 / 2 : ℝ) : UnitAddCircle) ((0 : ℝ) : UnitAddCircle) = 1 / 2
  rw [UnitAddCircle.dist_coe_eq_abs_of_le_half] <;> norm_num

/-- Ruelle–Perron–Frobenius and unique Gibbs–equilibrium theorem for the Manneville–Pomeau map
$T_s(x) = x + x^{s+1} \bmod 1$ with any pair of concave Kloeckner moduli $\omega_{\alpha,\beta}$
and $\omega_{\alpha-s,\beta}$ ($0 < s < \alpha < 1$, $\beta \ge 0$). -/
theorem corollary_A_for_any_concave_alphaBeta {s α β x₀ y₀ : ℝ}
    (hs : 0 < s) (hsα : s < α) (hα : α < 1) (hβ : 0 ≤ β)
    (hx₀ : 0 < x₀) (hy₀ : 0 < y₀)
    (hω : IsConcaveModulus (alphaBetaModulus α β x₀))
    (hΩ : IsConcaveModulus (alphaBetaModulus (α - s) β y₀)) :
    let T_s := circleMapOfCoeff (mannevilleCoeff s)
    let ω := alphaBetaModulus α β x₀
    let Ω := alphaBetaModulus (α - s) β y₀
    let hT : InFamilyF T_s := inFamilyF_manneville ⟨hs, hsα.trans hα⟩
    InFamilyF T_s ∧
      (∀ x ∈ Set.Ico (0 : ℝ) 1,
        T_s (x : UnitAddCircle) = ((x + x ^ (s + 1) : ℝ) : UnitAddCircle)) ∧
      IsTCompatible T_s ω Ω ∧
      ∀ f : C(UnitAddCircle, ℝ), HasModulus ω f →
        RuellePerronFrobeniusGibbs hT Ω f := by
  have hs_mem : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨hs, hsα.trans hα⟩
  have hV := isIndifferentExpandingCoeff_mannevilleCoeff hs_mem
  have hT : InFamilyF (circleMapOfCoeff (mannevilleCoeff s)) := inFamilyF_manneville hs_mem
  have hcompat : IsTCompatible (circleMapOfCoeff (mannevilleCoeff s))
      (alphaBetaModulus α β x₀) (alphaBetaModulus (α - s) β y₀) :=
    proposition_sufficient_compatibility hV rfl hω hΩ
      ⟨1, zero_lt_one, fun c hc ↦ alphaBetaModulus_compat_liminf hsα hβ le_rfl hx₀ hy₀ hc.1⟩
  exact ⟨hT, fun _ hx ↦ circleMapOfCoeff_mannevilleCoeff_coe hs_mem hx, hcompat,
    fun _ hf ↦ rpf_and_equilibrium_gibbs_of_compat hT hω hΩ hcompat hf⟩

/-- Existence of concavity thresholds yielding the Ruelle–Perron–Frobenius and unique
Gibbs–equilibrium conclusions for the Manneville–Pomeau map $T_s$ with Kloeckner moduli
$\omega_{\alpha,\beta}$ and $\omega_{\alpha-s,\beta}$ ($0 < s < \alpha < 1$, $\beta \ge 0$). -/
theorem corollary_A_manneville_pomeau {s α β : ℝ}
    (hs : 0 < s) (hsα : s < α) (hα : α < 1) (hβ : 0 ≤ β) :
    let T_s := circleMapOfCoeff (mannevilleCoeff s)
    let hT : InFamilyF T_s := inFamilyF_manneville ⟨hs, hsα.trans hα⟩
    ∃ x₀ ∈ Set.Ioo (0 : ℝ) 1, ∃ y₀ ∈ Set.Ioo (0 : ℝ) 1,
      IsConcaveModulus (alphaBetaModulus α β x₀) ∧
      IsConcaveModulus (alphaBetaModulus (α - s) β y₀) ∧
      InFamilyF T_s ∧
      (∀ x ∈ Set.Ico (0 : ℝ) 1,
        T_s (x : UnitAddCircle) = ((x + x ^ (s + 1) : ℝ) : UnitAddCircle)) ∧
      IsTCompatible T_s (alphaBetaModulus α β x₀) (alphaBetaModulus (α - s) β y₀) ∧
      ∀ f : C(UnitAddCircle, ℝ), HasModulus (alphaBetaModulus α β x₀) f →
        RuellePerronFrobeniusGibbs hT (alphaBetaModulus (α - s) β y₀) f := by
  obtain ⟨x₀, hx₀, hω⟩ := exists_threshold_isConcaveModulus_alphaBeta
    (by linarith) hα hβ (by linarith)
  obtain ⟨y₀, hy₀, hΩ⟩ := exists_threshold_isConcaveModulus_alphaBeta (α := α - s) (β := β)
    (by linarith) (by linarith) hβ (by linarith)
  exact ⟨x₀, hx₀, y₀, hy₀, hω, hΩ,
    corollary_A_for_any_concave_alphaBeta hs hsα hα hβ hx₀.1 hy₀.1 hω hΩ⟩

/-- Ruelle–Perron–Frobenius and unique Gibbs–equilibrium theorem for an expanding circle map
whose coefficient function behaves asymptotically as $A (\log^k (1/x))^{-1}$ near $0^+$, for
any concave truncation thresholds of the iterated-logarithm moduli. -/
theorem corollary_B_for_any_concave_thresholds {k : ℕ} (hk : 1 ≤ k)
    {W : ℝ → ℝ} {σ A x₀ y₀ : ℝ}
    (hW : IsIndifferentExpandingCoeff W σ) (hA : 0 < A)
    (hW_asymp : ∀ᶠ x in 𝓝[>] (0 : ℝ), W x = A * (Real.iteratedLog k x⁻¹)⁻¹)
    (hx₀ : 0 < x₀) (hy₀ : 0 < y₀)
    (hω : IsConcaveModulus (slowPotModulus k x₀))
    (hΩ : IsConcaveModulus (iterLog2Modulus y₀)) :
    let S := circleMapOfCoeff W
    let ω := slowPotModulus k x₀
    let Ω := iterLog2Modulus y₀
    let hS : InFamilyF S := inFamilyF_iff.mpr ⟨W, σ, hW, rfl⟩
    InFamilyF S ∧
      IsTCompatible S ω Ω ∧
      ∀ f : C(UnitAddCircle, ℝ), HasModulus ω f →
        RuellePerronFrobeniusGibbs hS Ω f := by
  have hS : InFamilyF (circleMapOfCoeff W) := inFamilyF_iff.mpr ⟨W, σ, hW, rfl⟩
  obtain ⟨_, hcont, hmono, hzero, hone, _⟩ := isIndifferentExpandingCoeff_iff.mp hW
  have hrv0 : Asymptotics.IsRegularlyVaryingAtZero W 0 := by
    rw [Asymptotics.isRegularlyVaryingAtZero_zero_iff]
    exact (Asymptotics.isSlowlyVarying_iff_isSlowlyVaryingAtZero_inv.mp
      ((isSlowlyVarying_iteratedLog hk).inv.const_mul hA)).congr
      (hW_asymp.mono fun _ h ↦ h.symm)
  have hW₀ : IsIndifferentExpandingCoeff W 0 :=
    isIndifferentExpandingCoeff_iff.mpr ⟨le_rfl, hcont, hmono, hzero, hone, hrv0⟩
  have hcompat : IsTCompatible (circleMapOfCoeff W) (slowPotModulus k x₀) (iterLog2Modulus y₀) :=
    proposition_sufficient_compatibility hW₀ rfl hω hΩ
      ⟨1, zero_lt_one, fun c hc ↦ slowPotModulus_compat_liminf hA hW_asymp hx₀ hy₀ hc.1⟩
  exact ⟨hS, hcompat, fun _ hf ↦ rpf_and_equilibrium_gibbs_of_compat hS hω hΩ hcompat hf⟩

/-- Existence of concavity thresholds yielding the Ruelle–Perron–Frobenius and unique
Gibbs–equilibrium conclusions for an expanding circle map whose coefficient function behaves
asymptotically as $A (\log^k (1/x))^{-1}$ near $0^+$. -/
theorem corollary_B_slowly_varying {k : ℕ} (hk : 1 ≤ k)
    {W : ℝ → ℝ} {σ A : ℝ}
    (hW : IsIndifferentExpandingCoeff W σ) (hA : 0 < A)
    (hW_asymp : ∀ᶠ x in 𝓝[>] (0 : ℝ), W x = A * (Real.iteratedLog k x⁻¹)⁻¹) :
    let S := circleMapOfCoeff W
    let hS : InFamilyF S := inFamilyF_iff.mpr ⟨W, σ, hW, rfl⟩
    ∃ x₀ ∈ Set.Ioo (0 : ℝ) 1, ∃ y₀ ∈ Set.Ioo (0 : ℝ) 1,
      IsConcaveModulus (slowPotModulus k x₀) ∧
      IsConcaveModulus (iterLog2Modulus y₀) ∧
      InFamilyF S ∧
      IsTCompatible S (slowPotModulus k x₀) (iterLog2Modulus y₀) ∧
      ∀ f : C(UnitAddCircle, ℝ), HasModulus (slowPotModulus k x₀) f →
        RuellePerronFrobeniusGibbs hS (iterLog2Modulus y₀) f := by
  obtain ⟨x₀, hx₀, hx_mod⟩ := exists_threshold_isConcaveModulus_slowPot hk
  obtain ⟨y₀, hy₀, hy_mod⟩ := exists_threshold_isConcaveModulus_iterLog2
  have hω := hx_mod x₀ ⟨hx₀.1, le_rfl⟩
  have hΩ := hy_mod y₀ ⟨hy₀.1, le_rfl⟩
  exact ⟨x₀, hx₀, y₀, hy₀, hω, hΩ,
    corollary_B_for_any_concave_thresholds hk hW hA hW_asymp hx₀.1 hy₀.1 hω hΩ⟩

/-- Joint non-vacuity witness for the Manneville–Pomeau Ruelle–Perron–Frobenius and
Gibbs–equilibrium theorem with parameters $s = 1/4$, $\alpha = 1/2$, $\beta = 1$ and a
non-constant continuous potential. -/
theorem exists_nonvacuous_manneville_rpf_gibbs_witness :
    let T := circleMapOfCoeff (mannevilleCoeff (1 / 4))
    let hT : InFamilyF T := inFamilyF_manneville ⟨by norm_num, by norm_num⟩
    ∃ x₀ ∈ Set.Ioo (0 : ℝ) 1, ∃ y₀ ∈ Set.Ioo (0 : ℝ) 1, ∃ f : C(UnitAddCircle, ℝ),
      IsConcaveModulus (alphaBetaModulus (1 / 2) 1 x₀) ∧
      IsConcaveModulus (alphaBetaModulus (1 / 4) 1 y₀) ∧
      InFamilyF T ∧
      (∀ x ∈ Set.Ico (0 : ℝ) 1,
        T (x : UnitAddCircle) = ((x + x ^ ((1 / 4 : ℝ) + 1) : ℝ) : UnitAddCircle)) ∧
      IsTCompatible T (alphaBetaModulus (1 / 2) 1 x₀) (alphaBetaModulus (1 / 4) 1 y₀) ∧
      HasModulus (alphaBetaModulus (1 / 2) 1 x₀) f ∧
      (∃ z₁ z₂ : UnitAddCircle, f z₁ ≠ f z₂) ∧
      RuellePerronFrobeniusGibbs hT (alphaBetaModulus (1 / 4) 1 y₀) f := by
  obtain ⟨x₀, hx₀, y₀, hy₀, hω, hΩ, hT, hformula, hcompat, hmain⟩ :=
    corollary_A_manneville_pomeau (s := 1 / 4) (α := 1 / 2) (β := 1)
      (by norm_num) (by norm_num) (by norm_num) zero_le_one
  have hquarter : (1 / 2 : ℝ) - 1 / 4 = 1 / 4 := by norm_num
  rw [hquarter] at hΩ hcompat hmain
  let f : C(UnitAddCircle, ℝ) :=
    ⟨fun z ↦ alphaBetaModulus (1 / 2) 1 x₀ (dist z 0),
      hω.continuousOn.comp_continuous (continuous_id.dist continuous_const)
        fun _ ↦ dist_nonneg⟩
  have hf : HasModulus (alphaBetaModulus (1 / 2) 1 x₀) f := hasModulus_comp_dist_zero hω
  have hne : ∃ z₁ z₂ : UnitAddCircle, f z₁ ≠ f z₂ := by
    let t : ℝ := min x₀ (1 / 2)
    have ht_pos : 0 < t := lt_min hx₀.1 (by norm_num)
    have ht_lt1 : t < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have hlog_pos : 0 < -Real.log t := neg_pos.mpr (Real.log_neg ht_pos ht_lt1)
    have hω_t_pos : 0 < alphaBetaModulus (1 / 2) 1 x₀ t := by
      rw [alphaBetaModulus_of_pos_le ht_pos (min_le_left _ _)]
      exact mul_pos (Real.rpow_pos_of_pos ht_pos _) (Real.rpow_pos_of_pos hlog_pos _)
    have hω_half_pos : 0 < alphaBetaModulus (1 / 2) 1 x₀ (1 / 2) :=
      hω.pos_of_pos_of_ne_zero ⟨t, ht_pos, hω_t_pos.ne'⟩ (by norm_num)
    refine ⟨0, ((1 / 2 : ℝ) : UnitAddCircle), ?_⟩
    have hf0 : f 0 = 0 := by
      change alphaBetaModulus (1 / 2) 1 x₀ (dist (0 : UnitAddCircle) 0) = 0
      rw [dist_self, hω.map_zero]
    have hf1 : f ((1 / 2 : ℝ) : UnitAddCircle) = alphaBetaModulus (1 / 2) 1 x₀ (1 / 2) := by
      change alphaBetaModulus (1 / 2) 1 x₀ (dist ((1 / 2 : ℝ) : UnitAddCircle) 0) = _
      rw [dist_half_zero_unitAddCircle]
    linarith
  exact ⟨x₀, hx₀, y₀, hy₀, f, hω, hΩ, hT, hformula, hcompat, hf, hne, hmain f hf⟩

/-- Joint non-vacuity witness for the slowly varying iterated-logarithm
Ruelle–Perron–Frobenius and Gibbs–equilibrium theorem with $k = 1$,
$W = \mathrm{slowlyVaryingCoeff}\ 1\ 1$, $A = 1$, and a non-constant continuous potential. -/
theorem exists_nonvacuous_slowly_varying_witness :
    let W := slowlyVaryingCoeff 1 1
    let T := circleMapOfCoeff W
    let hT : InFamilyF T := inFamilyF_slowlyVarying le_rfl zero_lt_one
    ∃ x₀ ∈ Set.Ioo (0 : ℝ) 1, ∃ y₀ ∈ Set.Ioo (0 : ℝ) 1, ∃ f : C(UnitAddCircle, ℝ),
      IsConcaveModulus (slowPotModulus 1 x₀) ∧
      IsConcaveModulus (iterLog2Modulus y₀) ∧
      InFamilyF T ∧
      IsTCompatible T (slowPotModulus 1 x₀) (iterLog2Modulus y₀) ∧
      HasModulus (slowPotModulus 1 x₀) f ∧
      (∃ z₁ z₂ : UnitAddCircle, f z₁ ≠ f z₂) ∧
      RuellePerronFrobeniusGibbs hT (iterLog2Modulus y₀) f := by
  have hk : 1 ≤ (1 : ℕ) := le_rfl
  have hW := isIndifferentExpandingCoeff_slowlyVaryingCoeff hk zero_lt_one (A := 1)
  have hW_asymp : ∀ᶠ x in 𝓝[>] (0 : ℝ),
      slowlyVaryingCoeff 1 1 x = 1 * (Real.iteratedLog 1 x⁻¹)⁻¹ :=
    slowlyVaryingCoeff_eventually_eq
  obtain ⟨x₀, hx₀, y₀, hy₀, hω, hΩ, hT, hcompat, hmain⟩ :=
    corollary_B_slowly_varying hk hW zero_lt_one hW_asymp
  let f : C(UnitAddCircle, ℝ) :=
    ⟨fun z ↦ slowPotModulus 1 x₀ (dist z 0),
      hω.continuousOn.comp_continuous (continuous_id.dist continuous_const)
        fun _ ↦ dist_nonneg⟩
  have hf : HasModulus (slowPotModulus 1 x₀) f := hasModulus_comp_dist_zero hω
  have hne : ∃ z₁ z₂ : UnitAddCircle, f z₁ ≠ f z₂ := by
    let t : ℝ := min x₀ (Real.iteratedExp 2 1)⁻¹
    have ht_pos : 0 < t := lt_min hx₀.1
      (inv_pos.mpr (zero_lt_one.trans_le (Real.one_le_iteratedExp_one 2)))
    have ht_inv : Real.iteratedExp 2 1 ≤ t⁻¹ := by
      have := inv_anti₀ ht_pos (min_le_right x₀ (Real.iteratedExp 2 1)⁻¹)
      rwa [inv_inv] at this
    have hL1_pos : 0 < Real.iteratedLog 1 t⁻¹ := Real.iteratedLog_pos (by omega) ht_inv
    have hlog_pos : 0 < Real.log t⁻¹ := by simpa [Real.iteratedLog_one] using hL1_pos
    have hL2_pos : 0 < Real.iteratedLog 2 t⁻¹ := Real.iteratedLog_pos le_rfl ht_inv
    have hω_t_pos : 0 < slowPotModulus 1 x₀ t := by
      rw [slowPotModulus_def, ite_eq_right (not_le.mpr ht_pos), min_eq_left (min_le_left _ _)]
      exact mul_pos (mul_pos (inv_pos.mpr hL1_pos) (inv_pos.mpr hlog_pos))
        (inv_pos.mpr (sq_pos_of_pos hL2_pos))
    have hω_half_pos : 0 < slowPotModulus 1 x₀ (1 / 2) :=
      hω.pos_of_pos_of_ne_zero ⟨t, ht_pos, hω_t_pos.ne'⟩ (by norm_num)
    refine ⟨0, ((1 / 2 : ℝ) : UnitAddCircle), ?_⟩
    have hf0 : f 0 = 0 := by
      change slowPotModulus 1 x₀ (dist (0 : UnitAddCircle) 0) = 0
      rw [dist_self, hω.map_zero]
    have hf1 : f ((1 / 2 : ℝ) : UnitAddCircle) = slowPotModulus 1 x₀ (1 / 2) := by
      change slowPotModulus 1 x₀ (dist ((1 / 2 : ℝ) : UnitAddCircle) 0) = _
      rw [dist_half_zero_unitAddCircle]
    linarith
  exact ⟨x₀, hx₀, y₀, hy₀, f, hω, hΩ, hT, hcompat, hf, hne, hmain f hf⟩

end Papers.arxiv_2111_12882
