module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Kindermann, "Optimal-order
   convergence of Nesterov acceleration for linear ill-posed problems", arXiv:2101.08168 (v1),
   https://arxiv.org/abs/2101.08168, DOI: https://doi.org/10.1088/1361-6420/abf5bc. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2101_08168.DiscrepancyPrinciple

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Numerical Benchmarks, Oracle Stopping, and Infinite-Dimensional Witnesses

Formalizes Section 4 of Stefan Kindermann, *Optimal-order convergence of Nesterov acceleration for
linear ill-posed problems* (`arXiv:2101.08168v1`, `mainnest.tex`,
lines 744–937), together with the oracle stopping rule `IsOracleStop`, the three
$\ell^2(\mathbb{N}, \mathbb{R})$ exact-noise counterexamples for Theorems 4 and 5, and an explicit
non-closed-range $\ell^2(\mathbb{N}, \mathbb{R})$ joint non-vacuity witness for Theorems 3–5.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2101.08168»`:

* **Oracle stopping rule (`k_{opt}`)**: `IsOracleStop`,
  `isOracleStop_def`, `isOracleStop_iff`,
  `isOracleStop_le_of_bound`,
  `eventually_norm_sub_le_of_isOracleStop`.
* **Theorem 4 & Theorem 5 counterexamples on $\ell^2(\mathbb{N}, \mathbb{R})$**:
  `counterexample_apriori_rate_one_sided`,
  `not_discrepancy_lower_at_stop`,
  `counterexample_discrepancy_item_one_stopor`.
* **Section 4 Example 1 (`\label{fig1}`, `\label{fig2}`, Tables 1–2)**:
  `diagEx1Op`, `diagEx1Op_apply`,
  `diagEx1Sol`, `diagEx1Sol_apply`,
  `diagEx1Source`, `diagEx1Source_apply`,
  `norm_adjoint_comp_self_diagEx1Op`, `diagEx1Sol_eq_rpow`,
  `diagEx1Op_discrepancy_optimal_beta_four`,
  `diagEx1Op_suboptimal_beta_zero_and_neg_half`.
* **Section 4 `[Ne17]` Examples 5.1–5.3 & Joint $\ell^2$ Witness**:
  `neubauer_examples_regime_checks`,
  `exists_nesterov_joint_witness_l2`.

## Source correspondence

* Section 3.2, Theorem 4 one-sided stopping discrepancy (`\label{th:six}`, line 601):
  `counterexample_apriori_rate_one_sided`.
* Section 3.3, Theorem 5 Item 1 & proof lower-bound index discrepancies (`\label{th:seven}`,
  lines 675 and 697–698): `not_discrepancy_lower_at_stop`,
  `counterexample_discrepancy_item_one_stopor`.
* Section 4, Example 1 & Figures 1–2 (lines 749–818): `IsOracleStop`, `diagEx1Op` through
  `diagEx1Op_suboptimal_beta_zero_and_neg_half`.
* Section 4, `[Ne17]` Examples 5.1–5.3 (lines 896–935): `neubauer_examples_regime_checks`
  (proving smoothness-regime inequalities and abstract Hilbert-space Theorem 5 rates for
  $\mu \in \{1/8, 5/8, 17/8\}$; Figures 1–3 and Tables 1–2 are empirical plots/tables).
* Intended-domain joint non-vacuity on infinite-dimensional $\ell^2(\mathbb{N}, \mathbb{R})$:
  `exists_nesterov_joint_witness_l2`.

## Formalization Notes

* Theorem 4 (`\label{th:six}`, lines 601 and 609) states one-sided $k(\delta) = O(\delta^{-p})$
  rather than two-sided order; `counterexample_apriori_rate_one_sided` constructs a compact
  non-closed-range diagonal operator on `lp (fun _ : ℕ ↦ ℝ) 2` with exact noise
  `∀ δ > 0, ‖A x_dag - yδ δ‖ = δ` and positive stopping index `k(δ) = 1` where convergence fails.
* Theorem 5 Item 1 (line 675) states that in the optimal regime (`μ + 1/2 ≤ (β + 1)/4`), the
  discrepancy stopping index is of order `\eqref{stopor}` (`δ^{-1/(μ+(β+1)/4+1)}`, line 609) rather
  than `δ^{-1/(2μ+1)}` (line 601), and lines 697–698 write the stopping lower bound at `k = k(δ)`
  rather than `k(δ) - 1`. Both are refuted on `lp (fun _ : ℕ ↦ ℝ) 2` with compact non-closed-range
  operators (`‖A† ∘L A‖ < 1`), minimum-norm solutions, and exact noise `‖A x_dag - yδ‖ = δ` in
  `counterexample_discrepancy_item_one_stopor` and `not_discrepancy_lower_at_stop`.
* Theorem 5 (line 667) states `‖A^* A‖ < 1`, yet Section 4 Example 1 (`diagEx1Op`) has
  `‖diagEx1Op† ∘L diagEx1Op‖ = 1` (`norm_adjoint_comp_self_diagEx1Op`) and invokes Theorem 5.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2101_08168

open ContinuousLinearMap Filter Topology
open scoped InnerProduct InnerProductSpace Polynomial

/-! ### 1. Oracle Stopping Rule and Shared Diagonal Helpers -/

section OracleStopping

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [CompleteSpace Y]

/-- An index `k_opt : ℕ` is an **oracle stopping index** (`k_{opt} = argmin_k ‖x_k^δ - x_dag‖`)
for noisy data `yδ` and exact solution `x_dag` if `‖x_{k_opt}(yδ) - x_dag‖ ≤ ‖x_k(yδ) - x_dag‖`
for every `k : ℕ`. -/
def IsOracleStop (β : ℝ) (A : X →L[𝕜] Y) (yδ : Y) (x_dag : X) (k_opt : ℕ) : Prop :=
  ∀ k : ℕ, ‖nesterovIterate (nesterovAlpha β) A yδ k_opt - x_dag‖ ≤
    ‖nesterovIterate (nesterovAlpha β) A yδ k - x_dag‖

/-- Definitional expansion of `IsOracleStop`. -/
theorem isOracleStop_def (β : ℝ) (A : X →L[𝕜] Y) (yδ : Y) (x_dag : X) (k_opt : ℕ) :
    IsOracleStop β A yδ x_dag k_opt =
      (∀ k : ℕ, ‖nesterovIterate (nesterovAlpha β) A yδ k_opt - x_dag‖ ≤
        ‖nesterovIterate (nesterovAlpha β) A yδ k - x_dag‖) := rfl

@[simp, grind =]
theorem isOracleStop_iff (β : ℝ) (A : X →L[𝕜] Y) (yδ : Y) (x_dag : X) (k_opt : ℕ) :
    IsOracleStop β A yδ x_dag k_opt ↔
      ∀ k : ℕ, ‖nesterovIterate (nesterovAlpha β) A yδ k_opt - x_dag‖ ≤
        ‖nesterovIterate (nesterovAlpha β) A yδ k - x_dag‖ := Iff.rfl

/-- Any upper bound achieved by some iterate `k` also bounds every oracle stopping iterate. -/
theorem isOracleStop_le_of_bound {β : ℝ} {A : X →L[𝕜] Y} {yδ : Y} {x_dag : X} {k_opt k : ℕ}
    {B : ℝ} (hopt : IsOracleStop β A yδ x_dag k_opt)
    (hB : ‖nesterovIterate (nesterovAlpha β) A yδ k - x_dag‖ ≤ B) :
    ‖nesterovIterate (nesterovAlpha β) A yδ k_opt - x_dag‖ ≤ B := (hopt k).trans hB

/-- An oracle stopping rule achieves at least the convergence rate of any competing stopping
schedule `k : ℝ → ℕ`. -/
theorem eventually_norm_sub_le_of_isOracleStop {β : ℝ} {A : X →L[𝕜] Y} {yδ : ℝ → Y}
    {x_dag : X} {k_opt k : ℝ → ℕ} {f : ℝ → ℝ}
    (hopt : ∀ᶠ δ in 𝓝[>] (0 : ℝ), IsOracleStop β A (yδ δ) x_dag (k_opt δ))
    (hk : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ‖nesterovIterate (nesterovAlpha β) A (yδ δ) (k δ) - x_dag‖ ≤ f δ) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ‖nesterovIterate (nesterovAlpha β) A (yδ δ) (k_opt δ) - x_dag‖ ≤ f δ := by
  filter_upwards [hopt, hk] with δ h1 h2; exact isOracleStop_le_of_bound h1 h2

end OracleStopping

section DiagonalHelpers

private lemma realDiagL2_mem (d : ℕ → ℝ) (hd : ∀ n, |d n| ≤ 1)
    (x : lp (fun _ : ℕ ↦ ℝ) 2) : Memℓp (fun n : ℕ ↦ d n * x n) 2 := by
  have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have h2 : (2 : ENNReal).toReal = 2 := by norm_num
  rw [memℓp_gen_iff hp, h2]
  have hs := (lp.hasSum_norm (p := 2) hp x).summable; rw [h2] at hs
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hs
  refine Real.rpow_le_rpow (norm_nonneg _) ?_ (by norm_num)
  rw [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hd n)

private def realDiagL2 (d : ℕ → ℝ) (hd : ∀ n, |d n| ≤ 1) :
    lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun n ↦ d n * x n, realDiagL2_mem d hd x⟩
      map_add' := fun x₁ x₂ ↦ by ext n; change d n * (x₁ n + x₂ n) = d n * x₁ n + d n * x₂ n; ring
      map_smul' := fun c x ↦ by ext n; change d n * (c * x n) = c * (d n * x n); ring }
    1
    (fun x ↦ by
      have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
      have h2 : (2 : ENNReal).toReal = 2 := by norm_num
      rw [one_mul, ← Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _)
        (by norm_num : (0 : ℝ) < 2)]
      let y : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨fun n ↦ d n * x n, realDiagL2_mem d hd x⟩
      have hsum_y := lp.hasSum_norm (p := 2) hp y; have hsum_x := lp.hasSum_norm (p := 2) hp x
      rw [h2] at hsum_y hsum_x
      change ‖y‖ ^ (2 : ℝ) ≤ ‖x‖ ^ (2 : ℝ); rw [← hsum_y.tsum_eq, ← hsum_x.tsum_eq]
      refine hsum_y.summable.tsum_le_tsum (fun n ↦ ?_) hsum_x.summable
      refine Real.rpow_le_rpow (norm_nonneg _) ?_ (by norm_num)
      change ‖d n * x n‖ ≤ ‖x n‖; rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hd n))

private lemma realDiagL2_apply (d : ℕ → ℝ) (hd : ∀ n, |d n| ≤ 1)
    (x : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) : realDiagL2 d hd x n = d n * x n := rfl

private lemma realDiagL2_isSelfAdjoint (d : ℕ → ℝ) (hd : ∀ n, |d n| ≤ 1) :
    IsSelfAdjoint (realDiagL2 d hd) := by
  rw [isSelfAdjoint_iff', eq_comm, eq_adjoint_iff]; intro x y
  rw [← (lp.hasSum_inner (𝕜 := ℝ) (realDiagL2 d hd x) y).tsum_eq,
    ← (lp.hasSum_inner (𝕜 := ℝ) x (realDiagL2 d hd y)).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, realDiagL2_apply]; ring

private lemma realDiagL2_rpow_half_sq_eq (d : ℕ → ℝ) (hd : ∀ n, |d n| ≤ 1)
    (hd0 : ∀ n, 0 ≤ d n) :
    ((realDiagL2 d hd)† ∘L realDiagL2 d hd) ^ (1 / 2 : ℝ) = realDiagL2 d hd := by
  have hpos : 0 ≤ realDiagL2 d hd := by
    rw [nonneg_iff_isPositive, isPositive_def']
    refine ⟨realDiagL2_isSelfAdjoint d hd, fun x ↦ ?_⟩
    change 0 ≤ RCLike.re ⟪realDiagL2 d hd x, x⟫_ℝ
    rw [RCLike.re_to_real, ← (lp.hasSum_inner (𝕜 := ℝ) (realDiagL2 d hd x) x).tsum_eq]
    refine tsum_nonneg fun n ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, realDiagL2_apply]
    exact (mul_nonneg (mul_self_nonneg (x n)) (hd0 n)).trans_eq (by ring)
  have hadj : (realDiagL2 d hd)† = realDiagL2 d hd := (realDiagL2_isSelfAdjoint d hd).adjoint_eq
  rw [show (realDiagL2 d hd)† ∘L realDiagL2 d hd = (realDiagL2 d hd) ^ 2 by
    rw [hadj, pow_two, mul_def], ← CFC.sqrt_eq_rpow, CFC.sqrt_sq _ hpos]

private lemma rpow_restrictScalars_real_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {T : E →L[ℝ] E} (hT0 : 0 ≤ T)
    {μ : ℝ} (_hμ : 0 ≤ μ) {x ω : E} (hx : x = (T ^ μ) ω) :
    let _ := InnerProductSpace.rclikeToReal ℝ E
    x = (((T.restrictScalars ℝ) ^ μ) ω) := by
  have hTsa : IsSelfAdjoint T := (nonneg_iff_isPositive.mp hT0).isSelfAdjoint
  have hcfc := restrictScalars_cfc (fun t : ℝ ↦ t ^ μ) T
  have h1 : (T ^ μ) ω = (cfc (fun t : ℝ ↦ t ^ μ) T) ω := by rw [CFC.rpow_eq_cfc_real hT0]
  intro _
  have hTR0 : 0 ≤ T.restrictScalars ℝ := by
    rw [nonneg_iff_isPositive, isPositive_def']
    exact ⟨isSelfAdjoint_restrictScalars_iff.2 hTsa,
      fun v ↦ (nonneg_iff_isPositive.mp hT0).re_inner_nonneg_left v⟩
  rw [hx, h1, CFC.rpow_eq_cfc_real hTR0, ← hcfc]; rfl

private lemma rpow_source_and_minNorm {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] (A : E →L[ℝ] F) {μ : ℝ} (hμ : 0 < μ) (ω : E) :
    (let _ := InnerProductSpace.rclikeToReal ℝ E;
      ((A† ∘L A) ^ μ) ω = (((A† ∘L A).restrictScalars ℝ) ^ μ) ω) ∧
      IsMinNormSolution A (A (((A† ∘L A) ^ μ) ω)) (((A† ∘L A) ^ μ) ω) := by
  have hT0 : 0 ≤ A† ∘L A := nonneg_iff_isPositive.mpr (isPositive_adjoint_comp_self A)
  have hsrc := rpow_restrictScalars_real_eq hT0 hμ.le (rfl : ((A† ∘L A) ^ μ) ω = ((A† ∘L A) ^ μ) ω)
  exact ⟨hsrc, isMinNormSolution_of_rpow_source hμ rfl hsrc⟩

private lemma inv_seq_mem_l2 : Memℓp (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) 2 := by
  have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have h2 : (2 : ENNReal).toReal = 2 := by norm_num
  rw [memℓp_gen_iff hp, h2]
  have htele : Summable (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹ ^ 2) := by
    refine summable_of_sum_range_le (c := (1 : ℝ)) (fun _ ↦ by positivity) fun N ↦ ?_
    have hle : ∑ n ∈ Finset.range N, ((n : ℝ) + 2)⁻¹ ^ 2 ≤
        ∑ n ∈ Finset.range N, (((n : ℝ) + 1)⁻¹ - ((n : ℝ) + 2)⁻¹) :=
      Finset.sum_le_sum fun n _ ↦ by
        have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have h2p : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        rw [inv_pow, le_sub_iff_add_le, show (((n : ℝ) + 2) ^ 2)⁻¹ + ((n : ℝ) + 2)⁻¹ =
            ((n : ℝ) + 3) / ((n : ℝ) + 2) ^ 2 by field_simp; ring,
          ← one_div ((n : ℝ) + 1), div_le_div_iff₀ (by positivity) h1]
        nlinarith
    refine hle.trans ?_
    have hcongr : ∑ n ∈ Finset.range N, (((n : ℝ) + 1)⁻¹ - ((n : ℝ) + 2)⁻¹) =
        ∑ n ∈ Finset.range N, (((n : ℝ) + 1)⁻¹ - (((n + 1 : ℕ) : ℝ) + 1)⁻¹) :=
      Finset.sum_congr rfl fun n _ ↦ by push_cast; ring
    rw [hcongr, Finset.sum_range_sub' (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) N]
    linarith [show (0 : ℝ) ≤ ((N : ℝ) + 1)⁻¹ by positivity]
  have htele1 : Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) + 1)⁻¹ ^ 2) :=
    htele.congr fun n ↦ by push_cast; ring
  exact ((summable_nat_add_iff 1).mp htele1).congr fun n ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.rpow_two]

private lemma realDiagL2_not_isClosed_range (d : ℕ → ℝ) (hd : ∀ n, |d n| ≤ 1)
    (hd_pos : ∀ n, 0 < d n) (hd_tend : Tendsto d atTop (nhds 0)) :
    ¬ IsClosed ((realDiagL2 d hd).range : Set (lp (fun _ : ℕ ↦ ℝ) 2)) := by
  intro hclosed
  let A := realDiagL2 d hd
  have _ : CompleteSpace A.range := hclosed.completeSpace_coe
  let A₀ : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] A.range := A.codRestrict A.range fun x ↦ ⟨x, rfl⟩
  have hker : A₀.ker = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro x hx; ext n
    have hAx : A x n = 0 := congrArg (fun v : lp (fun _ : ℕ ↦ ℝ) 2 ↦ v n)
      (congrArg Subtype.val hx)
    rw [realDiagL2_apply] at hAx; exact (mul_eq_zero.mp hAx).resolve_left (hd_pos n).ne'
  have hrange : A₀.range = ⊤ := by
    rw [Submodule.eq_top_iff']; rintro ⟨y, x, rfl⟩; exact ⟨x, rfl⟩
  let e := ContinuousLinearEquiv.ofBijective A₀ hker hrange
  have hbd : ∀ n : ℕ, 1 ≤ ‖(e.symm : A.range →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)‖ * d n := fun n ↦ by
    let en : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 n (1 : ℝ)
    have hnorm_en : ‖en‖ = 1 := by simp [en, lp.norm_single]
    have hA_en : A en = d n • en := by
      ext m; rw [realDiagL2_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      rcases eq_or_ne m n with rfl | hm <;> simp [en, Pi.single_eq_of_ne, *]
    have hsymm := (e.symm : A.range →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2).le_opNorm (A₀ en)
    have hA0_norm : ‖A₀ en‖ = d n := by
      change ‖A en‖ = d n
      rw [hA_en, norm_smul, hnorm_en, mul_one, Real.norm_eq_abs, abs_of_pos (hd_pos n)]
    rwa [show (e.symm : A.range →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) (A₀ en) = en from
      e.symm_apply_apply en, hnorm_en, hA0_norm] at hsymm
  have hzero : Tendsto (fun n : ℕ ↦ ‖(e.symm : A.range →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)‖ * d n)
      atTop (nhds 0) := by simpa only [mul_zero] using hd_tend.const_mul _
  exact absurd (ge_of_tendsto hzero (Eventually.of_forall hbd)) (by norm_num)

private lemma realDiagL2_poly_apply (d : ℕ → ℝ) (hd : ∀ n, |d n| ≤ 1)
    (q : ℝ[X]) (x : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) :
    (Polynomial.aeval ((realDiagL2 d hd) ∘L (realDiagL2 d hd)) q) x n =
      q.eval ((d n) ^ 2) * x n := by
  let T := (realDiagL2 d hd) ∘L (realDiagL2 d hd)
  have hpow : ∀ m : ℕ, ∀ z : lp (fun _ : ℕ ↦ ℝ) 2, (T ^ m) z n = ((d n) ^ 2) ^ m * z n := by
    intro m z; induction m generalizing z with
    | zero => simp
    | succ m ihm =>
      rw [pow_succ', mul_apply_eq_comp, comp_apply]
      change realDiagL2 d hd (realDiagL2 d hd ((T ^ m) z)) n = _
      rw [realDiagL2_apply, realDiagL2_apply, ihm]; ring
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ =>
    rw [map_add, add_apply, lp.coeFn_add, Pi.add_apply, hp₁, hp₂, Polynomial.eval_add]; ring
  | monomial k r =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hpow k x, Polynomial.eval_monomial]
    ring

private lemma realDiagL2_opNorm_le (d : ℕ → ℝ) (hd : ∀ n, |d n| ≤ 1) {M : ℝ} (hM : 0 ≤ M)
    (hdM : ∀ n, d n ^ 2 ≤ M ^ 2) : ‖realDiagL2 d hd‖ ≤ M := by
  refine opNorm_le_bound _ hM fun x ↦ ?_
  have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have h2 : (2 : ENNReal).toReal = 2 := by norm_num
  rw [← Real.rpow_le_rpow_iff (norm_nonneg _) (by positivity) (by norm_num : (0 : ℝ) < 2)]
  let Ax : lp (fun _ : ℕ ↦ ℝ) 2 := realDiagL2 d hd x
  have hsum_Ax := lp.hasSum_norm (p := 2) hp Ax; have hsum_x := lp.hasSum_norm (p := 2) hp x
  rw [h2] at hsum_Ax hsum_x
  rw [← hsum_Ax.tsum_eq, Real.mul_rpow hM (norm_nonneg _), ← hsum_x.tsum_eq, ← tsum_mul_left]
  refine hsum_Ax.summable.tsum_le_tsum (fun n ↦ ?_) (hsum_x.summable.mul_left _)
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  change (realDiagL2 d hd x n) ^ 2 ≤ M ^ 2 * x n ^ 2
  rw [realDiagL2_apply, mul_pow]
  exact mul_le_mul_of_nonneg_right (hdM n) (sq_nonneg _)

private def realDiagFin (N : ℕ) (d : Fin N → ℝ) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (fun i ↦ d i * x i)
      map_add' := fun x₁ x₂ ↦ by ext i; simp [mul_add]
      map_smul' := fun c x ↦ by ext i; simp [mul_left_comm] }

private lemma realDiagFin_apply {N : ℕ} (d : Fin N → ℝ) (x : EuclideanSpace ℝ (Fin N))
    (i : Fin N) : realDiagFin N d x i = d i * x i := rfl

private lemma realDiagFin_isSelfAdjoint {N : ℕ} (d : Fin N → ℝ) :
    IsSelfAdjoint (realDiagFin N d) := by
  rw [isSelfAdjoint_iff', eq_comm, eq_adjoint_iff]; intro x y
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, realDiagFin_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma realDiagFin_nonneg {N : ℕ} (d : Fin N → ℝ) (hd0 : ∀ i, 0 ≤ d i) :
    0 ≤ realDiagFin N d := by
  rw [nonneg_iff_isPositive, isPositive_def']
  refine ⟨realDiagFin_isSelfAdjoint d, fun x ↦ ?_⟩
  change 0 ≤ RCLike.re ⟪realDiagFin N d x, x⟫_ℝ
  rw [RCLike.re_to_real, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  exact Finset.sum_nonneg fun i _ ↦ by
    rw [realDiagFin_apply, mul_comm (x i), mul_assoc]; exact mul_nonneg (hd0 i) (mul_self_nonneg _)

private lemma realDiagFin_pow_apply {N : ℕ} (d : Fin N → ℝ) (m : ℕ)
    (x : EuclideanSpace ℝ (Fin N)) (i : Fin N) : ((realDiagFin N d) ^ m) x i = d i ^ m * x i := by
  induction m generalizing x with
  | zero => simp
  | succ m ihm => rw [pow_succ', mul_apply_eq_comp, realDiagFin_apply, ihm]; ring

end DiagonalHelpers

/-! ### 2. Infinite-Dimensional $\ell^2(\mathbb{N}, \mathbb{R})$ Counterexamples for Theorems 4–5 -/

section ErratumCounterexamples

/-- **Counterexample on `lp (fun _ : ℕ ↦ ℝ) 2` refuting pure one-sided `k(δ) = O(δ^{-p})` a priori
stopping**: with compact non-closed-range `A = diag(1 / (2(n + 1)))` (`‖A† ∘L A‖ = 1 / 4 < 1`),
`μ = 1 / 2`, `β = 3`, `ω = e_0 ≠ 0`, nonzero minimum-norm solution `x_dag = (A† ∘L A)^{1/2} ω`,
exact noise `‖A x_dag - yδ δ‖ = δ` (`yδ δ = y + δ • e_0`), and constant positive stopping schedule
`k(δ) = 1`, every optimal-regime a priori hypothesis holds under the one-sided bound
`k(δ) ≤ 1 * δ^{-1/2}`, yet `‖x_1(yδ δ) - x_dag‖ → 3 / 8 > 0` fails to achieve `O(δ^{1/2})`. -/
theorem counterexample_apriori_rate_one_sided :
    ∃ (A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)
      (ω x_dag y : lp (fun _ : ℕ ↦ ℝ) 2)
      (yδ : ℝ → lp (fun _ : ℕ ↦ ℝ) 2) (k : ℝ → ℕ),
      let β : ℝ := 3
      let μ : ℝ := 1 / 2
      let c₂ : ℝ := 1
      ‖A† ∘L A‖ = 1 / 4 ∧ ‖A† ∘L A‖ < 1 ∧ ‖A† ∘L A‖ ≤ 1 ∧
      ¬ IsClosed (A.range : Set (lp (fun _ : ℕ ↦ ℝ) 2)) ∧
      (-1 < β) ∧ (0 < μ) ∧ (μ ≤ (β + 1) / 4) ∧
      ω ≠ 0 ∧ x_dag ≠ 0 ∧ A x_dag = y ∧ IsMinNormSolution A y x_dag ∧
      x_dag = ((A† ∘L A) ^ μ) ω ∧
      (let _ := InnerProductSpace.rclikeToReal ℝ (lp (fun _ : ℕ ↦ ℝ) 2);
        x_dag = (((A† ∘L A).restrictScalars ℝ) ^ μ) ω) ∧
      (∀ δ : ℝ, 0 < δ → ‖A x_dag - yδ δ‖ = δ) ∧
      (∀ᶠ δ in 𝓝[>] (0 : ℝ), ‖yδ δ - y‖ ≤ δ) ∧
      (∀ δ : ℝ, 1 ≤ k δ) ∧ (0 < c₂) ∧
      (∀ᶠ δ in 𝓝[>] (0 : ℝ), (k δ : ℝ) ≤ c₂ * δ ^ (-(1 / (2 * μ + 1)))) ∧
      ¬ (∃ C > 0, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        ‖nesterovIterate (nesterovAlpha β) A (yδ δ) (k δ) - x_dag‖ ≤
          C * δ ^ (2 * μ / (2 * μ + 1))) := by
  let d : ℕ → ℝ := fun n ↦ (2 * ((n : ℝ) + 1))⁻¹
  have hd : ∀ n, |d n| ≤ 1 := fun n ↦ by
    rw [abs_of_nonneg (by dsimp [d]; positivity)]
    exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hd0 : ∀ n, 0 ≤ d n := fun n ↦ by dsimp [d]; positivity
  let A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 := realDiagL2 d hd
  let e0 : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  let ω : lp (fun _ : ℕ ↦ ℝ) 2 := e0
  let x_dag : lp (fun _ : ℕ ↦ ℝ) 2 := ((A† ∘L A) ^ (1 / 2 : ℝ)) ω
  let y : lp (fun _ : ℕ ↦ ℝ) 2 := A x_dag
  let yδ : ℝ → lp (fun _ : ℕ ↦ ℝ) 2 := fun δ ↦ y + δ • e0
  let k : ℝ → ℕ := fun _ ↦ 1
  have hA_le : ‖A‖ ≤ 1 / 2 := realDiagL2_opNorm_le d hd (by norm_num) fun n ↦ by
    have h1 : (2 : ℝ) ^ 2 ≤ (2 * ((n : ℝ) + 1)) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n]) 2
    dsimp [d]; rw [inv_pow]
    exact (inv_anti₀ (by norm_num) h1).trans_eq (by norm_num)
  have he0_norm : ‖e0‖ = 1 := by simp [e0, lp.norm_single]
  have hAe0 : A e0 = (1 / 2 : ℝ) • e0 := by
    ext n; rw [realDiagL2_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    rcases eq_or_ne n 0 with rfl | hn <;> simp [e0, d, Pi.single_eq_of_ne, *]
  have hA_ge : 1 / 2 ≤ ‖A‖ := by
    have hle := A.le_opNorm e0
    rwa [hAe0, norm_smul, he0_norm, mul_one, Real.norm_eq_abs, abs_of_pos (by norm_num),
      mul_one] at hle
  have hAA_eq : ‖A† ∘L A‖ = 1 / 4 := by
    rw [norm_adjoint_comp_self, le_antisymm hA_le hA_ge]; norm_num
  have hnot_closed : ¬ IsClosed (A.range : Set (lp (fun _ : ℕ ↦ ℝ) 2)) := by
    refine realDiagL2_not_isClosed_range d hd (fun n ↦ by dsimp [d]; positivity) ?_
    have h1 : Tendsto (fun n : ℕ ↦ 2 * ((n : ℝ) + 1)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num)
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
    exact tendsto_inv_atTop_zero.comp h1
  have hxdag_eq : x_dag = A ω := by
    dsimp only [x_dag, A]; rw [realDiagL2_rpow_half_sq_eq d hd hd0]
  have hω_ne : ω ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun v : lp (fun _ : ℕ ↦ ℝ) 2 ↦ v 0) h0
    simp [ω, e0] at h1
  have hxdag_ne : x_dag ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun v : lp (fun _ : ℕ ↦ ℝ) 2 ↦ v 0) h0
    rw [hxdag_eq, realDiagL2_apply] at h1
    simp [ω, e0, d] at h1
  obtain ⟨hsrc, hmin⟩ := rpow_source_and_minNorm A (by norm_num : (0 : ℝ) < 1 / 2) ω
  have hnoise_eq : ∀ δ : ℝ, 0 < δ → ‖A x_dag - yδ δ‖ = δ := fun δ hδ ↦ by
    change ‖y - (y + δ • e0)‖ = δ
    rw [sub_add_cancel_left, norm_neg, norm_smul, he0_norm, mul_one, Real.norm_eq_abs,
      abs_of_pos hδ]
  have hyδ_ev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ‖yδ δ - y‖ ≤ δ := by
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    rw [norm_sub_rev, hnoise_eq δ hδ]
  have hk_ub : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (k δ : ℝ) ≤ (1 : ℝ) * δ ^ (-(1 / (2 * (1 / 2 : ℝ) + 1))) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
    have h1 := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ.1 hδ.2.le
      (by norm_num : -(1 / (2 * (1 / 2 : ℝ) + 1)) ≤ 0)
    simpa only [k, Nat.cast_one, one_mul] using h1
  refine ⟨A, ω, x_dag, y, yδ, k, hAA_eq, by linarith, by linarith, hnot_closed,
    by norm_num, by norm_num, by norm_num, hω_ne, hxdag_ne, rfl, hmin, rfl, hsrc,
    hnoise_eq, hyδ_ev, fun _ ↦ le_rfl, by norm_num, hk_ub, ?_⟩
  rintro ⟨C, _, hbound⟩
  have hadj : A† = A := (realDiagL2_isSelfAdjoint d hd).adjoint_eq
  have htend : Tendsto (fun δ : ℝ ↦ C * δ ^ (2 * (1 / 2 : ℝ) / (2 * (1 / 2 : ℝ) + 1)))
      (𝓝[>] (0 : ℝ)) (nhds 0) := by
    have h0 : (0 : ℝ) = C * (0 : ℝ) ^ (2 * (1 / 2 : ℝ) / (2 * (1 / 2 : ℝ) + 1)) := by
      rw [Real.zero_rpow (by norm_num), mul_zero]
    conv_rhs => rw [h0]
    exact (tendsto_const_nhds.mul
      ((Real.continuous_rpow_const (by norm_num)).continuousAt.tendsto)).mono_left
      nhdsWithin_le_nhds
  have hlt : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      C * δ ^ (2 * (1 / 2 : ℝ) / (2 * (1 / 2 : ℝ) + 1)) < 1 / 4 :=
    htend (gt_mem_nhds (by norm_num))
  have hIoo : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Set.Ioo (0 : ℝ) (1 / 4) :=
    Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨δ, ⟨hδ_pos, hδ_lt⟩, h1, h2⟩ := (hIoo.and (hbound.and hlt)).exists
  have hcoord0 : (nesterovIterate (nesterovAlpha 3) A (yδ δ) 1 - x_dag) 0 =
      δ / 2 - 3 / 8 := by
    rw [nesterovIterate_one, hadj, lp.coeFn_sub, Pi.sub_apply, realDiagL2_apply]
    change d 0 * (A x_dag 0 + (δ • e0) 0) - x_dag 0 = δ / 2 - 3 / 8
    rw [hxdag_eq, realDiagL2_apply, realDiagL2_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    simp only [ω, e0, d, lp.single_apply, Pi.single_eq_same, Nat.cast_zero, zero_add, mul_one]
    ring
  have hlb : 1 / 4 ≤ ‖nesterovIterate (nesterovAlpha 3) A (yδ δ) 1 - x_dag‖ := by
    have hc := lp.norm_apply_le_norm (p := 2) (by norm_num)
      (nesterovIterate (nesterovAlpha 3) A (yδ δ) 1 - x_dag) 0
    rw [hcoord0, Real.norm_eq_abs] at hc
    have habs : 1 / 4 ≤ |δ / 2 - 3 / 8| := by
      rw [abs_of_neg (by linarith)]; linarith
    exact habs.trans hc
  dsimp only [k] at h1
  linarith

/-- **Counterexample on `lp (fun _ : ℕ ↦ ℝ) 2` refuting the discrepancy lower bound at the stopping
index `k = k(δ)`**: with compact non-closed-range diagonal `A = diag(d_n)` (`d_0 = √7 / (2√2)`,
`d_n = 1 / (2(n + 1))` for `n ≥ 1`, so `‖A† ∘L A‖ = 7 / 8 < 1`), `β = 7`, `μ = 1 / 2`, `τ = 2`,
`δ = 1 / 4`, `ω = e_0 ≠ 0`, nonzero minimum-norm solution `x_dag = (A† ∘L A)^{1/2} ω`, and
`yδ = y - δ • e_0` (`‖A x_dag - yδ‖ = δ`), we have `discrepancyStop = 1`, yet
`‖(A† ∘L A)^1 r_1(A† ∘L A) ω‖ = 7 / 64 < 1 / 4 = (τ - 1) δ`. -/
theorem not_discrepancy_lower_at_stop :
    ∃ (A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)
      (ω x_dag y yδ : lp (fun _ : ℕ ↦ ℝ) 2),
      let β : ℝ := 7; let μ : ℝ := 1 / 2; let τ : ℝ := 2; let δ : ℝ := 1 / 4
      ‖A† ∘L A‖ = 7 / 8 ∧ ‖A† ∘L A‖ < 1 ∧
      ¬ IsClosed (A.range : Set (lp (fun _ : ℕ ↦ ℝ) 2)) ∧
      (-1 < β) ∧ (0 < μ) ∧ (μ + 1 / 2 ≤ (β + 1) / 4) ∧ (1 < τ) ∧ (0 < δ) ∧
      ω ≠ 0 ∧ x_dag ≠ 0 ∧ A x_dag = y ∧ IsMinNormSolution A y x_dag ∧
      x_dag = ((A† ∘L A) ^ μ) ω ∧
      (let _ := InnerProductSpace.rclikeToReal ℝ (lp (fun _ : ℕ ↦ ℝ) 2);
        x_dag = (((A† ∘L A).restrictScalars ℝ) ^ μ) ω) ∧
      ‖A x_dag - yδ‖ = δ ∧ ‖yδ - y‖ ≤ δ ∧ discrepancyStop β A yδ τ δ = 1 ∧
      ¬ (let _ := InnerProductSpace.rclikeToReal ℝ (lp (fun _ : ℕ ↦ ℝ) 2);
          (τ - 1) * δ ≤
            ‖cfc (nesterovResidualPoly (nesterovAlpha β)
                (discrepancyStop β A yδ τ δ)).eval
              ((A† ∘L A).restrictScalars ℝ)
              ((((A† ∘L A).restrictScalars ℝ) ^ (μ + 1 / 2)) ω)‖) := by
  let d0 : ℝ := Real.sqrt (7 / 8 : ℝ)
  have hd0_sq : d0 ^ 2 = 7 / 8 := Real.sq_sqrt (by norm_num)
  have hd0_pos : 0 < d0 := Real.sqrt_pos.mpr (by norm_num)
  have hd0_le1 : d0 ≤ 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  let d : ℕ → ℝ := fun n ↦ if n = 0 then d0 else (2 * ((n : ℝ) + 1))⁻¹
  have hd_pos : ∀ n, 0 < d n := fun n ↦ by
    dsimp [d]; split_ifs with hn
    · exact hd0_pos
    · positivity
  have hd : ∀ n, |d n| ≤ 1 := fun n ↦ by
    rw [abs_of_pos (hd_pos n)]; dsimp [d]; split_ifs with hn
    · exact hd0_le1
    · exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  let A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 := realDiagL2 d hd
  let e0 : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  let ω : lp (fun _ : ℕ ↦ ℝ) 2 := e0
  let x_dag : lp (fun _ : ℕ ↦ ℝ) 2 := ((A† ∘L A) ^ (1 / 2 : ℝ)) ω
  let y : lp (fun _ : ℕ ↦ ℝ) 2 := A x_dag
  let yδ : lp (fun _ : ℕ ↦ ℝ) 2 := y - (1 / 4 : ℝ) • e0
  have he0_norm : ‖e0‖ = 1 := by simp [e0, lp.norm_single]
  have hdn_sq : ∀ n, d n ^ 2 ≤ 7 / 8 := fun n ↦ by
    dsimp [d]; split_ifs with hn
    · exact hd0_sq.le
    · have h1 : (4 : ℝ) ≤ 2 * ((n : ℝ) + 1) := by
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
        linarith
      have h2 : (2 * ((n : ℝ) + 1))⁻¹ ^ 2 ≤ (4 : ℝ)⁻¹ ^ 2 := by
        rw [inv_pow, inv_pow]
        exact inv_anti₀ (by norm_num) (pow_le_pow_left₀ (by norm_num) h1 2)
      exact h2.trans (by norm_num)
  have hA_le : ‖A‖ ≤ d0 := realDiagL2_opNorm_le d hd hd0_pos.le fun n ↦ by
    rw [hd0_sq]; exact hdn_sq n
  have hAe0 : A e0 = d0 • e0 := by
    ext n; rw [realDiagL2_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    rcases eq_or_ne n 0 with rfl | hn <;> simp [e0, d, Pi.single_eq_of_ne, *]
  have hA_ge : d0 ≤ ‖A‖ := by
    have hle := A.le_opNorm e0
    rwa [hAe0, norm_smul, he0_norm, mul_one, Real.norm_eq_abs, abs_of_pos hd0_pos, mul_one] at hle
  have hAA_eq : ‖A† ∘L A‖ = 7 / 8 := by
    rw [norm_adjoint_comp_self, le_antisymm hA_le hA_ge, ← sq, hd0_sq]
  have hnot_closed : ¬ IsClosed (A.range : Set (lp (fun _ : ℕ ↦ ℝ) 2)) := by
    refine realDiagL2_not_isClosed_range d hd hd_pos ?_
    have htail : Tendsto (fun n : ℕ ↦ (2 * ((n : ℝ) + 1))⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (Filter.Tendsto.const_mul_atTop (by norm_num)
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
    refine htail.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    simp [d, hn]
  have hxdag_eq : x_dag = A ω := by
    dsimp only [x_dag, A]; rw [realDiagL2_rpow_half_sq_eq d hd (fun n ↦ (hd_pos n).le)]
  have hy_eq : y = (7 / 8 : ℝ) • e0 := by
    change A x_dag = (7 / 8 : ℝ) • e0
    rw [hxdag_eq, show ω = e0 from rfl, hAe0, map_smul, hAe0, smul_smul, ← sq, hd0_sq]
  have hyδ_eq : yδ = (5 / 8 : ℝ) • e0 := by
    dsimp only [yδ]; rw [hy_eq, ← sub_smul]; norm_num
  have hω_ne : ω ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun v : lp (fun _ : ℕ ↦ ℝ) 2 ↦ v 0) h0
    simp [ω, e0] at h1
  have hxdag_ne : x_dag ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun v : lp (fun _ : ℕ ↦ ℝ) 2 ↦ v 0) h0
    rw [hxdag_eq, show ω = e0 from rfl, hAe0, lp.coeFn_smul, Pi.smul_apply] at h1
    simp [e0, hd0_pos.ne'] at h1
  obtain ⟨hsrc, hmin⟩ := rpow_source_and_minNorm A (by norm_num : (0 : ℝ) < 1 / 2) ω
  have hnoise_eq : ‖A x_dag - yδ‖ = 1 / 4 := by
    change ‖y - (y - (1 / 4 : ℝ) • e0)‖ = 1 / 4
    rw [sub_sub_cancel, norm_smul, he0_norm, mul_one, Real.norm_eq_abs]; norm_num
  have hyδ_le : ‖yδ - y‖ ≤ 1 / 4 := by rw [norm_sub_rev, hnoise_eq]
  have hadj : A† = A := (realDiagL2_isSelfAdjoint d hd).adjoint_eq
  have hAA_e0 : (A† ∘L A) e0 = (7 / 8 : ℝ) • e0 := by
    rw [hadj, comp_apply, hAe0, map_smul, hAe0, smul_smul, ← sq, hd0_sq]
  have hstop : discrepancyStop 7 A yδ 2 (1 / 4) = 1 := by
    refine le_antisymm (discrepancyStop_le_of_le ?_) ?_
    · rw [nesterovIterate_one, hadj, hyδ_eq, map_smul, map_smul, hAe0, map_smul, hAe0,
        smul_smul, smul_smul, mul_assoc, ← sq, hd0_sq, ← sub_smul, norm_smul, he0_norm, mul_one,
        Real.norm_eq_abs]
      norm_num
    · by_contra hlt
      have h0 : discrepancyStop 7 A yδ 2 (1 / 4) = 0 := by omega
      have hspec := discrepancyStop_spec (by norm_num : (-1 : ℝ) < 7)
        (by rw [hAA_eq]; norm_num) (rfl : A x_dag = y) (by norm_num : (0 : ℝ) < 1 / 4)
        (by norm_num : (1 : ℝ) < 2) hyδ_le
      rw [h0, nesterovIterate_zero, map_zero, zero_sub, norm_neg, hyδ_eq, norm_smul, he0_norm,
        mul_one, Real.norm_eq_abs] at hspec
      norm_num at hspec
  refine ⟨A, ω, x_dag, y, yδ, hAA_eq, by linarith, hnot_closed, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, hω_ne, hxdag_ne, rfl, hmin, rfl, hsrc,
    hnoise_eq, hyδ_le, hstop, ?_⟩
  intro hle; dsimp only at hle; rw [hstop] at hle
  let _ := InnerProductSpace.rclikeToReal ℝ (lp (fun _ : ℕ ↦ ℝ) 2)
  let T : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 := (A† ∘L A).restrictScalars ℝ
  have hT_pos : 0 ≤ T := by
    rw [nonneg_iff_isPositive, isPositive_def']
    exact ⟨isSelfAdjoint_restrictScalars_iff.2 (isPositive_adjoint_comp_self A).isSelfAdjoint,
      fun v ↦ (isPositive_adjoint_comp_self A).re_inner_nonneg_left v⟩
  have hTsa : IsSelfAdjoint T := (nonneg_iff_isPositive.mp hT_pos).isSelfAdjoint
  have hrpow1 : T ^ ((1 / 2 : ℝ) + 1 / 2) = T := by
    rw [show (1 / 2 : ℝ) + 1 / 2 = ((1 : ℕ) : ℝ) by norm_num,
      CFC.rpow_natCast T 1 hT_pos, pow_one]
  have hpoly : (fun x : ℝ ↦ Polynomial.eval x (nesterovResidualPoly (nesterovAlpha 7) 1)) =
      fun x : ℝ ↦ 1 - x := funext fun x ↦ by rw [nesterovResidualPoly_one]; simp
  have hcfc_eval : cfc (nesterovResidualPoly (nesterovAlpha 7) 1).eval T (T ω) =
      (7 / 64 : ℝ) • e0 := by
    rw [hpoly, cfc_sub (fun _ : ℝ ↦ (1 : ℝ)) (fun x : ℝ ↦ x) T
        continuousOn_const continuousOn_id,
      cfc_const_one ℝ T hTsa, cfc_id' ℝ T hTsa]
    change ((1 : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) - T) (T e0) =
      (7 / 64 : ℝ) • e0
    have hTe0 : T e0 = (7 / 8 : ℝ) • e0 := hAA_e0
    rw [sub_apply, one_apply_eq_self, hTe0, map_smul, hTe0, smul_smul, ← sub_smul]
    norm_num
  change (2 - 1 : ℝ) * (1 / 4) ≤ ‖cfc (nesterovResidualPoly (nesterovAlpha 7) 1).eval T
      ((T ^ ((1 / 2 : ℝ) + 1 / 2)) ω)‖ at hle
  rw [hrpow1, hcfc_eval, norm_smul, he0_norm, mul_one, Real.norm_eq_abs] at hle
  norm_num at hle

/-- **Counterexample on `lp (fun _ : ℕ ↦ ℝ) 2` refuting the `δ^{-1/(μ+(β+1)/4+1)}` discrepancy
stopping order in the optimal regime `μ + 1 / 2 ≤ (β + 1) / 4`**: with compact non-closed-range
`A = diag(1 / (2(n + 1)))` (`‖A† ∘L A‖ = 1 / 4 < 1`), `μ = 1 / 2`, `β = 7`, `τ = 2`,
`ω_n = 1 / (n + 1)`, nonzero minimum-norm solution `x_dag = (A† ∘L A)^{1/2} ω`, `y = A x_dag`,
and exact noise `yδ δ = y + δ • e_0` (`∀ δ > 0, ‖A x_dag - yδ δ‖ = δ`), every optimal-regime
discrepancy-principle hypothesis holds, yet `k(δ) ≥ c δ^{-1/3}` exceeds every `C δ^{-2/7}` bound
as `δ → 0⁺`. -/
theorem counterexample_discrepancy_item_one_stopor :
    ∃ (A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)
      (ω x_dag y : lp (fun _ : ℕ ↦ ℝ) 2) (yδ : ℝ → lp (fun _ : ℕ ↦ ℝ) 2),
      ‖A† ∘L A‖ = 1 / 4 ∧ ‖A† ∘L A‖ < 1 ∧
      ¬ IsClosed (A.range : Set (lp (fun _ : ℕ ↦ ℝ) 2)) ∧
      ((-1 : ℝ) < 7) ∧ ((0 : ℝ) < 1 / 2) ∧ ((1 / 2 : ℝ) + 1 / 2 ≤ (7 + 1) / 4) ∧
      ((1 : ℝ) < 2) ∧ ω ≠ 0 ∧ x_dag ≠ 0 ∧ A x_dag = y ∧ IsMinNormSolution A y x_dag ∧
      x_dag = ((A† ∘L A) ^ (1 / 2 : ℝ)) ω ∧
      (let _ := InnerProductSpace.rclikeToReal ℝ (lp (fun _ : ℕ ↦ ℝ) 2);
        x_dag = (((A† ∘L A).restrictScalars ℝ) ^ (1 / 2 : ℝ)) ω) ∧
      (∀ δ : ℝ, 0 < δ → ‖A x_dag - yδ δ‖ = δ) ∧
      (∀ᶠ δ in 𝓝[>] (0 : ℝ), ‖yδ δ - y‖ ≤ δ) ∧
      ∀ C : ℝ, 0 < C → ¬ ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        (discrepancyStop 7 A (yδ δ) 2 δ : ℝ) ≤
          C * δ ^ (-(1 / ((1 / 2 : ℝ) + ((7 : ℝ) + 1) / 4 + 1))) := by
  let d : ℕ → ℝ := fun n ↦ (2 * ((n : ℝ) + 1))⁻¹
  have hd : ∀ n, |d n| ≤ 1 := fun n ↦ by
    rw [abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hd0 : ∀ n, 0 ≤ d n := fun n ↦ by dsimp [d]; positivity
  let A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 := realDiagL2 d hd
  let e0 : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  have he0 : ‖e0‖ = 1 := by simp [e0, lp.norm_single]
  let ω : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨fun n ↦ ((n : ℝ) + 1)⁻¹, inv_seq_mem_l2⟩
  let x_dag : lp (fun _ : ℕ ↦ ℝ) 2 := ((A† ∘L A) ^ (1 / 2 : ℝ)) ω
  let y : lp (fun _ : ℕ ↦ ℝ) 2 := A x_dag
  let yδ : ℝ → lp (fun _ : ℕ ↦ ℝ) 2 := fun δ ↦ y + δ • e0
  have hA_le : ‖A‖ ≤ 1 / 2 := realDiagL2_opNorm_le d hd (by norm_num) fun n ↦ by
    have h1 : (2 : ℝ) ^ 2 ≤ (2 * ((n : ℝ) + 1)) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n]) 2
    dsimp [d]; rw [inv_pow]
    exact (inv_anti₀ (by norm_num) h1).trans_eq (by norm_num)
  have hA_ge : 1 / 2 ≤ ‖A‖ := by
    have hAe0 : A e0 = (1 / 2 : ℝ) • e0 := by
      ext n; rw [realDiagL2_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      rcases eq_or_ne n 0 with rfl | hn <;> simp [e0, d, Pi.single_eq_of_ne, *]
    have hle := A.le_opNorm e0
    rwa [hAe0, norm_smul, he0, mul_one, Real.norm_eq_abs, abs_of_pos (by norm_num), mul_one] at hle
  have hAA_eq : ‖A† ∘L A‖ = 1 / 4 := by
    rw [norm_adjoint_comp_self, le_antisymm hA_le hA_ge]; norm_num
  have hAA_lt : ‖A† ∘L A‖ < 1 := by linarith
  have hnot_closed : ¬ IsClosed (A.range : Set (lp (fun _ : ℕ ↦ ℝ) 2)) := by
    refine realDiagL2_not_isClosed_range d hd (fun n ↦ by dsimp [d]; positivity) ?_
    exact tendsto_inv_atTop_zero.comp (Filter.Tendsto.const_mul_atTop (by norm_num)
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
  have hrpow_eq : x_dag = A ω := by
    dsimp only [x_dag, A]; rw [realDiagL2_rpow_half_sq_eq d hd hd0]
  have hω_ne : ω ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun v : lp (fun _ : ℕ ↦ ℝ) 2 ↦ v 0) h0
    rw [lp.coeFn_zero, Pi.zero_apply] at h1
    change (((0 : ℕ) : ℝ) + 1)⁻¹ = 0 at h1; norm_num at h1
  have hxdag_ne : x_dag ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun v : lp (fun _ : ℕ ↦ ℝ) 2 ↦ v 0) h0
    rw [hrpow_eq, realDiagL2_apply, lp.coeFn_zero, Pi.zero_apply] at h1
    change d 0 * (((0 : ℕ) : ℝ) + 1)⁻¹ = 0 at h1; norm_num [d] at h1
  obtain ⟨hsrc, hmin⟩ := rpow_source_and_minNorm A (by norm_num : (0 : ℝ) < 1 / 2) ω
  have hnoise_eq : ∀ δ : ℝ, 0 < δ → ‖A x_dag - yδ δ‖ = δ := fun δ hδ ↦ by
    change ‖y - (y + δ • e0)‖ = δ
    rw [sub_add_cancel_left, norm_neg, norm_smul, he0, mul_one, Real.norm_eq_abs, abs_of_pos hδ]
  have hyδ_ev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ‖yδ δ - y‖ ≤ δ := by
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    rw [norm_sub_rev, hnoise_eq δ hδ]
  refine ⟨A, ω, x_dag, y, yδ, hAA_eq, hAA_lt, hnot_closed, by norm_num, by norm_num,
    by norm_num, by norm_num, hω_ne, hxdag_ne, rfl, hmin, rfl, hsrc, hnoise_eq, hyδ_ev, ?_⟩
  intro C hC hbound
  have hy_coord : ∀ n : ℕ, y n = 1 / (4 * ((n : ℝ) + 1) ^ 3) := fun n ↦ by
    change A x_dag n = _
    rw [hrpow_eq, realDiagL2_apply, realDiagL2_apply]
    change (2 * ((n : ℝ) + 1))⁻¹ * ((2 * ((n : ℝ) + 1))⁻¹ * ((n : ℝ) + 1)⁻¹) = _
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    field_simp; ring
  have hadj : A† = A := (realDiagL2_isSelfAdjoint d hd).adjoint_eq
  have hlow_poly : ∀ k : ℕ, (3 / 4 : ℝ) ≤
      (nesterovResidualPoly (nesterovAlpha 7) k).eval (d k ^ 2) :=
    fun k ↦ by
    have hdk : d k ^ 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨sq_nonneg _, by
      have := hd k; rw [abs_le] at this; nlinarith [sq_nonneg (d k)]⟩
    have h1 := one_sub_mul_sq_le_eval_nesterovResidualPoly
      (by norm_num : (-1 : ℝ) < 7) k hdk
    have h2 : d k ^ 2 * (k : ℝ) ^ 2 ≤ 1 / 4 := by
      dsimp [d]; rw [inv_pow, mul_comm, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    linarith
  have hp_tend : Tendsto (fun δ : ℝ ↦ δ ^ (-(1 / 21 : ℝ))) (𝓝[>] (0 : ℝ)) atTop := by
    refine ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 21)).comp
      tendsto_inv_nhdsGT_zero).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    dsimp only [Function.comp_def]; rw [Real.inv_rpow hδ.le, ← Real.rpow_neg hδ.le]
  have hscaled : Tendsto (fun δ : ℝ ↦ (1 / 2 : ℝ) * (1 / 16 : ℝ) ^ (1 / 3 : ℝ) *
      δ ^ (-(1 / 3 : ℝ)) / (C * δ ^ (-(2 / 7 : ℝ)))) (𝓝[>] (0 : ℝ)) atTop := by
    refine (hp_tend.const_mul_atTop (by positivity :
        0 < (1 / 2 : ℝ) * (1 / 16 : ℝ) ^ (1 / 3 : ℝ) / C)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    have hcomb : δ ^ (-(1 / 21 : ℝ)) = δ ^ (-(1 / 3 : ℝ)) * δ ^ (2 / 7 : ℝ) := by
      rw [← Real.rpow_add hδ]; congr 1; norm_num
    have hinv_rpow : (δ ^ (-(2 / 7 : ℝ)))⁻¹ = δ ^ (2 / 7 : ℝ) := by
      rw [← Real.rpow_neg hδ.le, neg_neg]
    calc ((1 / 2 : ℝ) * (1 / 16 : ℝ) ^ (1 / 3 : ℝ) / C) * δ ^ (-(1 / 21 : ℝ))
        = ((1 / 2 : ℝ) * (1 / 16 : ℝ) ^ (1 / 3 : ℝ) / C) *
            (δ ^ (-(1 / 3 : ℝ)) * δ ^ (2 / 7 : ℝ)) := by rw [hcomb]
      _ = _ := by rw [div_eq_mul_inv _ (C * _), mul_inv, hinv_rpow]; ring
  have hIoo : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Set.Ioo (0 : ℝ) (1 / 16) :=
    Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨δ, ⟨⟨hδ_pos, hδ_lt⟩, hδ_ub⟩, hδ_ratio⟩ :=
    ((hIoo.and hbound).and (hscaled (eventually_gt_atTop 1))).exists
  let k := discrepancyStop 7 A (yδ δ) 2 δ
  have hyδ_δ : ‖yδ δ - y‖ ≤ δ := by rw [norm_sub_rev, hnoise_eq δ hδ_pos]
  have hspec := discrepancyStop_spec (by norm_num : (-1 : ℝ) < 7) hAA_lt.le (rfl : A x_dag = y)
    hδ_pos (by norm_num : (1 : ℝ) < 2) hyδ_δ
  have hnoise_k : |δ • e0 k - A (nesterovIterate (nesterovAlpha 7) A (δ • e0) k) k| ≤ δ := by
    have hres_n := congrArg (fun v : lp (fun _ : ℕ ↦ ℝ) 2 ↦ v k)
      (sub_apply_nesterovIterate_eq_aeval (nesterovAlpha 7) A (δ • e0) k)
    change (δ • e0) k - A (nesterovIterate (nesterovAlpha 7) A (δ • e0) k) k = _ at hres_n
    rw [lp.coeFn_smul, Pi.smul_apply] at hres_n
    rw [hres_n, Algebra.algebraMap_self, Polynomial.map_id,
      show A ∘L A† = A ∘L A from by rw [hadj], realDiagL2_poly_apply d hd _ (δ • e0) k,
      lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, abs_mul, abs_mul]
    have hdk : d k ^ 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨sq_nonneg _, by
      have := hd k; rw [abs_le] at this; nlinarith [sq_nonneg (d k)]⟩
    have hr_le : |(nesterovResidualPoly (nesterovAlpha 7) k).eval (d k ^ 2)| ≤ 1 :=
      abs_eval_nesterovResidualPoly_le_one (by norm_num : (-1 : ℝ) < 7) k hdk
    have he0_k : |e0 k| ≤ 1 := by
      by_cases hk0 : k = 0 <;> simp [e0, hk0]
    rw [abs_of_pos hδ_pos]
    calc |(nesterovResidualPoly (nesterovAlpha 7) k).eval (d k ^ 2)| * (δ * |e0 k|)
        ≤ 1 * (δ * 1) := mul_le_mul hr_le (mul_le_mul_of_nonneg_left he0_k hδ_pos.le)
            (by positivity) zero_le_one
      _ = δ := by ring
  have hcoord_k : |y k - A (nesterovIterate (nesterovAlpha 7) A y k) k| ≤ 3 * δ := by
    let rem_δ : lp (fun _ : ℕ ↦ ℝ) 2 :=
      yδ δ - A (nesterovIterate (nesterovAlpha 7) A (yδ δ) k)
    have hrem_norm : ‖rem_δ‖ ≤ 2 * δ := by rw [norm_sub_rev]; exact hspec
    have hc_δ : |rem_δ k| ≤ 2 * δ := by
      rw [← Real.norm_eq_abs]
      exact (lp.norm_apply_le_norm (p := 2) (by norm_num) rem_δ k).trans hrem_norm
    have hlin : y k - A (nesterovIterate (nesterovAlpha 7) A y k) k =
        rem_δ k - (δ • e0 k - A (nesterovIterate (nesterovAlpha 7) A (δ • e0) k) k) := by
      change y k - A (nesterovIterate (nesterovAlpha 7) A y k) k =
        (y + δ • e0) k - A (nesterovIterate (nesterovAlpha 7) A (y + δ • e0) k) k -
          (δ • e0 k - A (nesterovIterate (nesterovAlpha 7) A (δ • e0) k) k)
      rw [nesterovIterate_add, map_add, lp.coeFn_add, lp.coeFn_add, Pi.add_apply, Pi.add_apply,
        lp.coeFn_smul, Pi.smul_apply]
      ring
    rw [hlin]
    exact (abs_sub _ _).trans (by linarith)
  have hval_k : y k - A (nesterovIterate (nesterovAlpha 7) A y k) k =
      (nesterovResidualPoly (nesterovAlpha 7) k).eval (d k ^ 2) * y k := by
    have hres := congrArg (fun v : lp (fun _ : ℕ ↦ ℝ) 2 ↦ v k)
      (sub_apply_nesterovIterate_eq_aeval (nesterovAlpha 7) A y k)
    change y k - A (nesterovIterate (nesterovAlpha 7) A y k) k = _ at hres
    rw [hres, Algebra.algebraMap_self, Polynomial.map_id,
      show A ∘L A† = A ∘L A from by rw [hadj]]
    exact realDiagL2_poly_apply d hd _ y k
  rw [hval_k, abs_mul, abs_of_pos (by rw [hy_coord]; positivity : 0 < y k),
    abs_of_nonneg (by linarith [hlow_poly k])] at hcoord_k
  have hlower_k : 3 / (16 * ((k : ℝ) + 1) ^ 3) ≤ 3 * δ := by
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h1 : 3 / (16 * ((k : ℝ) + 1) ^ 3) = (3 / 4 : ℝ) * y k := by
      rw [hy_coord]; field_simp; ring
    have h2 := mul_le_mul_of_nonneg_right (hlow_poly k)
      (by rw [hy_coord]; positivity : 0 ≤ y k)
    linarith
  have hk_cubed : 1 / (16 * δ) ≤ ((k : ℝ) + 1) ^ 3 := by
    rw [div_le_iff₀ (by positivity)]
    have hpos16 : (16 * ((k : ℝ) + 1) ^ 3 : ℝ) ≠ 0 := by positivity
    have := mul_le_mul_of_nonneg_right hlower_k (by positivity : 0 ≤ 16 * ((k : ℝ) + 1) ^ 3)
    field_simp [hpos16] at this; linarith
  have hk_ge1 : 1 ≤ k := by
    by_contra hk0
    have hk_zero : k = 0 := by omega
    rw [hk_zero, Nat.cast_zero, zero_add, one_pow, div_le_one (by positivity)] at hk_cubed
    linarith
  have hk_rpow_lb : (1 / 2 : ℝ) * (1 / 16 : ℝ) ^ (1 / 3 : ℝ) * δ ^ (-(1 / 3 : ℝ)) ≤ (k : ℝ) := by
    have h1 := Real.rpow_le_rpow (by positivity) hk_cubed (by norm_num : (0 : ℝ) ≤ 1 / 3)
    have h2 : (((k : ℝ) + 1) ^ 3) ^ (1 / 3 : ℝ) = (k : ℝ) + 1 := by
      rw [← Real.rpow_natCast ((k : ℝ) + 1) 3, ← Real.rpow_mul (by positivity)]; norm_num
    have h3 : (1 / (16 * δ)) ^ (1 / 3 : ℝ) = (1 / 16 : ℝ) ^ (1 / 3 : ℝ) * δ ^ (-(1 / 3 : ℝ)) := by
      rw [show (1 : ℝ) / (16 * δ) = (1 / 16) * δ⁻¹ by ring,
        Real.mul_rpow (by norm_num) (inv_nonneg.mpr hδ_pos.le), Real.inv_rpow hδ_pos.le,
        ← Real.rpow_neg hδ_pos.le]
    have hk_r : (1 : ℝ) ≤ k := by exact_mod_cast hk_ge1
    rw [h2, h3] at h1; linarith
  rw [show -(1 / ((1 / 2 : ℝ) + ((7 : ℝ) + 1) / 4 + 1)) = -(2 / 7 : ℝ) by norm_num] at hδ_ub
  have hlt_one := (div_le_one (mul_pos hC (Real.rpow_pos_of_pos hδ_pos _))).mpr
    (hk_rpow_lb.trans hδ_ub)
  change 1 < (1 / 2 : ℝ) * (1 / 16 : ℝ) ^ (1 / 3 : ℝ) *
    δ ^ (-(1 / 3 : ℝ)) / (C * δ ^ (-(2 / 7 : ℝ))) at hδ_ratio
  linarith

end ErratumCounterexamples

/-! ### 3. Section 4 Example 1 (`\label{fig1}`, `\label{fig2}`, Tables 1–2) -/

section ExampleOne

/-- Forward diagonal operator `A = diag(1 / n^2)_{n=1}^{1000}` on
`EuclideanSpace ℝ (Fin 1000)`. -/
def diagEx1Op : EuclideanSpace ℝ (Fin 1000) →L[ℝ] EuclideanSpace ℝ (Fin 1000) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (fun i ↦ (1 / ((i : ℝ) + 1) ^ 2) * x i)
      map_add' := fun x₁ x₂ ↦ by ext i; simp [mul_add]
      map_smul' := fun c x ↦ by ext i; simp [mul_left_comm] }

/-- Coordinate evaluation of `diagEx1Op`. -/
@[simp]
theorem diagEx1Op_apply (x : EuclideanSpace ℝ (Fin 1000)) (i : Fin 1000) :
    diagEx1Op x i = (1 / ((i : ℝ) + 1) ^ 2) * x i := rfl

/-- Exact diagonal solution `x_dag = ((-1)^n / n^4)_{n=1}^{1000}` in
`EuclideanSpace ℝ (Fin 1000)`. -/
def diagEx1Sol : EuclideanSpace ℝ (Fin 1000) :=
  WithLp.toLp 2 (fun i : Fin 1000 ↦ (-1 : ℝ) ^ (i.val + 1) / ((i : ℝ) + 1) ^ 4)

/-- Coordinate evaluation of `diagEx1Sol`. -/
@[simp]
theorem diagEx1Sol_apply (i : Fin 1000) :
    diagEx1Sol i = (-1 : ℝ) ^ (i.val + 1) / ((i : ℝ) + 1) ^ 4 := rfl

/-- Source element `ω = ((-1)^n / n)_{n=1}^{1000}` in `EuclideanSpace ℝ (Fin 1000)` realizing
`diagEx1Sol` at smoothness index `μ = 3 / 4`. -/
def diagEx1Source : EuclideanSpace ℝ (Fin 1000) :=
  WithLp.toLp 2 (fun i : Fin 1000 ↦ (-1 : ℝ) ^ (i.val + 1) / ((i : ℝ) + 1))

/-- Coordinate evaluation of `diagEx1Source`. -/
@[simp]
theorem diagEx1Source_apply (i : Fin 1000) :
    diagEx1Source i = (-1 : ℝ) ^ (i.val + 1) / ((i : ℝ) + 1) := rfl

/-- `diagEx1Op` attains the exact unit boundary norm `‖diagEx1Op† ∘L diagEx1Op‖ = 1`. -/
theorem norm_adjoint_comp_self_diagEx1Op : ‖diagEx1Op† ∘L diagEx1Op‖ = 1 := by
  have hle : ‖diagEx1Op‖ ≤ 1 := by
    refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul, ← Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _)
      (by norm_num : (0 : ℝ) < 2), Real.rpow_two, Real.rpow_two,
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [diagEx1Op_apply, mul_pow]
    have hcoeff : (1 / ((i : ℝ) + 1) ^ 2) ^ 2 ≤ 1 := by
      have h1 : (1 : ℝ) ≤ ((i : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) i.val]
      rw [one_div, inv_pow, inv_le_one_iff₀]; exact Or.inr (by nlinarith)
    nlinarith [sq_nonneg (x i)]
  have hge : 1 ≤ ‖diagEx1Op‖ := by
    let e0 : EuclideanSpace ℝ (Fin 1000) := EuclideanSpace.single 0 (1 : ℝ)
    have he0_norm : ‖e0‖ = 1 := by simp [e0]
    have hAe0 : diagEx1Op e0 = e0 := by
      ext i; rw [diagEx1Op_apply]; by_cases hi : i = 0 <;> simp [e0, *]
    have hle_op := diagEx1Op.le_opNorm e0
    rwa [hAe0, he0_norm, mul_one] at hle_op
  rw [norm_adjoint_comp_self, le_antisymm hle hge, mul_one]

/-- Exact fractional source representation
`diagEx1Sol = ((diagEx1Op† ∘L diagEx1Op) ^ (3 / 4)) diagEx1Source` for `μ = 0.75`. -/
theorem diagEx1Sol_eq_rpow :
    diagEx1Sol = ((diagEx1Op† ∘L diagEx1Op) ^ (3 / 4 : ℝ)) diagEx1Source := by
  let d : Fin 1000 → ℝ := fun i ↦ 1 / ((i : ℝ) + 1)
  let B : EuclideanSpace ℝ (Fin 1000) →L[ℝ] EuclideanSpace ℝ (Fin 1000) := realDiagFin 1000 d
  have hB0 : 0 ≤ B := realDiagFin_nonneg d fun i ↦ by dsimp [d]; positivity
  have hdiag_fin : diagEx1Op = realDiagFin 1000 (fun i ↦ 1 / ((i : ℝ) + 1) ^ 2) := by
    ext x i; rfl
  have hdiag_sq : diagEx1Op = B ^ (2 : ℕ) := by
    ext x i; rw [diagEx1Op_apply, realDiagFin_pow_apply]; dsimp [d]
    have hpos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    field_simp
  have hgram : diagEx1Op† ∘L diagEx1Op = B ^ (4 : ℕ) := by
    have hadj : diagEx1Op† = diagEx1Op := by
      rw [hdiag_fin]; exact (realDiagFin_isSelfAdjoint _).adjoint_eq
    rw [hadj, hdiag_sq, ← mul_def, ← pow_add]
  have h4 : B ^ (4 : ℕ) = B ^ (4 : ℝ) := (CFC.rpow_natCast B 4 hB0).symm
  have hrpow : (B ^ (4 : ℕ)) ^ (3 / 4 : ℝ) = B ^ (3 : ℕ) := by
    rw [h4, CFC.rpow_rpow_of_exponent_nonneg B 4 (3 / 4) (by norm_num) (by norm_num) hB0,
      show (4 : ℝ) * (3 / 4 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, CFC.rpow_natCast B 3 hB0]
  rw [hgram, hrpow]
  ext i; rw [diagEx1Sol_apply, realDiagFin_pow_apply, diagEx1Source_apply]; dsimp [d]
  have hpos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  field_simp

/-- **Optimal-regime benchmark (`β = 4`, `τ = 1.01`, `μ = 3 / 4`) for `diagEx1Op`**:
the discrepancy principle and oracle stopping both achieve the optimal convergence rate
`O(δ^{3/5})` with discrepancy stopping order `O(δ^{-2/5})`. -/
theorem diagEx1Op_discrepancy_optimal_beta_four {yδ : ℝ → EuclideanSpace ℝ (Fin 1000)}
    (hyδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ‖yδ δ - diagEx1Op diagEx1Sol‖ ≤ δ) {k_opt : ℝ → ℕ}
    (hopt : ∀ᶠ δ in 𝓝[>] (0 : ℝ), IsOracleStop 4 diagEx1Op (yδ δ) diagEx1Sol (k_opt δ)) :
    (∃ Ck > 0, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (discrepancyStop 4 diagEx1Op (yδ δ) 1.01 δ : ℝ) ≤
        Ck * δ ^ (-(1 / (2 * (3 / 4 : ℝ) + 1)))) ∧
      (∃ C > 0, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        ‖nesterovIterate (nesterovAlpha 4) diagEx1Op (yδ δ)
            (discrepancyStop 4 diagEx1Op (yδ δ) 1.01 δ) - diagEx1Sol‖ ≤
          C * δ ^ (2 * (3 / 4 : ℝ) / (2 * (3 / 4 : ℝ) + 1))) ∧
      (∃ C_opt > 0, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        ‖nesterovIterate (nesterovAlpha 4) diagEx1Op (yδ δ) (k_opt δ) - diagEx1Sol‖ ≤
          C_opt * δ ^ (2 * (3 / 4 : ℝ) / (2 * (3 / 4 : ℝ) + 1))) := by
  have hT0 : 0 ≤ diagEx1Op† ∘L diagEx1Op :=
    nonneg_iff_isPositive.mpr (isPositive_adjoint_comp_self diagEx1Op)
  have hsrc := rpow_restrictScalars_real_eq hT0 (by norm_num : (0 : ℝ) ≤ 3 / 4) diagEx1Sol_eq_rpow
  obtain ⟨hstop, C, hC, hC_ub⟩ := discrepancy_rate_optimal (by norm_num : (-1 : ℝ) < 4)
    norm_adjoint_comp_self_diagEx1Op.le (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num)
    (by norm_num : (1 : ℝ) < 1.01) rfl hsrc hyδ
  exact ⟨hstop, ⟨C, hC, hC_ub⟩, ⟨C, hC, eventually_norm_sub_le_of_isOracleStop hopt hC_ub⟩⟩

/-- **Semi-saturation benchmark (`β = 0` and `β = -0.5`) for `diagEx1Op`**: verifies both
suboptimal discrepancy rates at `τ = 1.01`, the oracle-stopping `k_{opt}` semi-saturated upper
bounds, and the strict exponent ordering
`2ν/(2ν+1) < (μ + (β+1)/4)/(μ + (β+1)/4 + 1) < 2μ/(2μ+1)` against `ν = 0.4, 0.3` and
Landweber (`μ = 3/4`). -/
theorem diagEx1Op_suboptimal_beta_zero_and_neg_half
    {yδ : ℝ → EuclideanSpace ℝ (Fin 1000)}
    (hyδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ‖yδ δ - diagEx1Op diagEx1Sol‖ ≤ δ)
    {k_opt0 k_optm : ℝ → ℕ}
    (hopt0 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), IsOracleStop 0 diagEx1Op (yδ δ) diagEx1Sol (k_opt0 δ))
    (hoptm : ∀ᶠ δ in 𝓝[>] (0 : ℝ), IsOracleStop (-0.5) diagEx1Op (yδ δ) diagEx1Sol (k_optm δ)) :
    (∃ Ck > 0, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (discrepancyStop 0 diagEx1Op (yδ δ) 1.01 δ : ℝ) ≤
        Ck * δ ^ (-(1 / (1 / 2 + (3 / 4 : ℝ) + ((0 : ℝ) + 1) / 4)))) ∧
      (∃ C > 0, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        ‖nesterovIterate (nesterovAlpha 0) diagEx1Op (yδ δ)
            (discrepancyStop 0 diagEx1Op (yδ δ) 1.01 δ) - diagEx1Sol‖ ≤
          C * δ ^ (((3 / 4 : ℝ) + ((0 : ℝ) + 1) / 4 - 1 / 2) /
            ((3 / 4 : ℝ) + ((0 : ℝ) + 1) / 4 + 1 / 2))) ∧
      (∃ C > 0, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        ‖nesterovIterate (nesterovAlpha 0) diagEx1Op (yδ δ) (k_opt0 δ) - diagEx1Sol‖ ≤
          C * δ ^ (((3 / 4 : ℝ) + ((0 : ℝ) + 1) / 4) /
            ((3 / 4 : ℝ) + ((0 : ℝ) + 1) / 4 + 1))) ∧
      (∃ Ck > 0, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        (discrepancyStop (-0.5) diagEx1Op (yδ δ) 1.01 δ : ℝ) ≤
          Ck * δ ^ (-(1 / (1 / 2 + (3 / 4 : ℝ) + ((-0.5 : ℝ) + 1) / 4)))) ∧
      (∃ C > 0, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        ‖nesterovIterate (nesterovAlpha (-0.5)) diagEx1Op (yδ δ)
            (discrepancyStop (-0.5) diagEx1Op (yδ δ) 1.01 δ) - diagEx1Sol‖ ≤
          C * δ ^ (((3 / 4 : ℝ) + ((-0.5 : ℝ) + 1) / 4 - 1 / 2) /
            ((3 / 4 : ℝ) + ((-0.5 : ℝ) + 1) / 4 + 1 / 2))) ∧
      (∃ C > 0, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        ‖nesterovIterate (nesterovAlpha (-0.5)) diagEx1Op (yδ δ) (k_optm δ) -
            diagEx1Sol‖ ≤
          C * δ ^ (((3 / 4 : ℝ) + ((-0.5 : ℝ) + 1) / 4) /
            ((3 / 4 : ℝ) + ((-0.5 : ℝ) + 1) / 4 + 1))) ∧
      (2 * (0.4 : ℝ) / (2 * 0.4 + 1) <
        ((3 / 4 : ℝ) + ((0 : ℝ) + 1) / 4) / ((3 / 4 : ℝ) + ((0 : ℝ) + 1) / 4 + 1) ∧
        ((3 / 4 : ℝ) + ((0 : ℝ) + 1) / 4) / ((3 / 4 : ℝ) + ((0 : ℝ) + 1) / 4 + 1) <
          2 * (3 / 4 : ℝ) / (2 * (3 / 4 : ℝ) + 1) ∧
        2 * (0.3 : ℝ) / (2 * 0.3 + 1) <
          ((3 / 4 : ℝ) + ((-0.5 : ℝ) + 1) / 4) / ((3 / 4 : ℝ) + ((-0.5 : ℝ) + 1) / 4 + 1) ∧
        ((3 / 4 : ℝ) + ((-0.5 : ℝ) + 1) / 4) / ((3 / 4 : ℝ) + ((-0.5 : ℝ) + 1) / 4 + 1) <
          2 * (3 / 4 : ℝ) / (2 * (3 / 4 : ℝ) + 1)) := by
  have hT0 : 0 ≤ diagEx1Op† ∘L diagEx1Op :=
    nonneg_iff_isPositive.mpr (isPositive_adjoint_comp_self diagEx1Op)
  have hsrc := rpow_restrictScalars_real_eq hT0 (by norm_num : (0 : ℝ) ≤ 3 / 4) diagEx1Sol_eq_rpow
  have h0 := discrepancy_rate_suboptimal (by norm_num : (-1 : ℝ) < 0)
    norm_adjoint_comp_self_diagEx1Op.le (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num)
    (by norm_num : (1 : ℝ) < 1.01) rfl hsrc hyδ
  have hm := discrepancy_rate_suboptimal (by norm_num : (-1 : ℝ) < -0.5)
    norm_adjoint_comp_self_diagEx1Op.le (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num)
    (by norm_num : (1 : ℝ) < 1.01) rfl hsrc hyδ
  obtain ⟨C0, hC0, hC0_ub⟩ := apriori_rate_suboptimal (by norm_num : (-1 : ℝ) < 0)
    norm_adjoint_comp_self_diagEx1Op.le (by norm_num : ((0 : ℝ) + 1) / 4 < 3 / 4) rfl hsrc hyδ
    one_pos two_pos
    (eventually_ceil_rpow_neg_bounds
      (by norm_num : (0 : ℝ) < 1 / ((3 / 4 : ℝ) + ((0 : ℝ) + 1) / 4 + 1)))
  obtain ⟨Cm, hCm, hCm_ub⟩ := apriori_rate_suboptimal (by norm_num : (-1 : ℝ) < -0.5)
    norm_adjoint_comp_self_diagEx1Op.le (by norm_num : ((-0.5 : ℝ) + 1) / 4 < 3 / 4) rfl hsrc hyδ
    one_pos two_pos
    (eventually_ceil_rpow_neg_bounds
      (by norm_num : (0 : ℝ) < 1 / ((3 / 4 : ℝ) + ((-0.5 : ℝ) + 1) / 4 + 1)))
  refine ⟨h0.1, h0.2, ⟨C0, hC0, eventually_norm_sub_le_of_isOracleStop hopt0 hC0_ub⟩,
    hm.1, hm.2, ⟨Cm, hCm, eventually_norm_sub_le_of_isOracleStop hoptm hCm_ub⟩,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

end ExampleOne

/-! ### 4. `[Ne17]` Examples 5.1–5.3 and Infinite-Dimensional Joint Non-Vacuity Witness -/

section NeubauerAndJointWitness

/-- **Parameter-regime checks for smoothness indices `μ ∈ {1/8, 5/8, 17/8}` (`τ = 1.1`)**:
`β = 3.5` places `μ = 1/8, 5/8` in the optimal discrepancy regime, `β = 9.5` places `μ = 17/8`
in the optimal discrepancy regime (at the exact boundary `4 * (17/8) + 1 = 9.5`), and `β = 1`
places all three in the suboptimal discrepancy regime, with explicit optimal and suboptimal
convergence rates. -/
theorem neubauer_examples_regime_checks :
    ((1 / 8 : ℝ) + 1 / 2 ≤ ((3.5 : ℝ) + 1) / 4 ∧ (5 / 8 : ℝ) + 1 / 2 ≤ ((3.5 : ℝ) + 1) / 4 ∧
      (17 / 8 : ℝ) + 1 / 2 ≤ ((9.5 : ℝ) + 1) / 4 ∧ ((1 : ℝ) + 1) / 4 < (1 / 8 : ℝ) + 1 / 2 ∧
      ((1 : ℝ) + 1) / 4 < (5 / 8 : ℝ) + 1 / 2 ∧ ((1 : ℝ) + 1) / 4 < (17 / 8 : ℝ) + 1 / 2) ∧
    ∀ {𝕜 X Y : Type*} [RCLike 𝕜]
      [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
      [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [CompleteSpace Y]
      {A : X →L[𝕜] Y}, ‖A† ∘L A‖ ≤ 1 →
      ∀ {y : Y} {x_dag ω : X} {yδ : ℝ → Y},
        A x_dag = y → (∀ᶠ δ in 𝓝[>] (0 : ℝ), ‖yδ δ - y‖ ≤ δ) →
        (((let _ := InnerProductSpace.rclikeToReal 𝕜 X;
            x_dag = (((A† ∘L A).restrictScalars ℝ) ^ (1 / 8 : ℝ)) ω) →
          (∃ C > 0, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
            ‖nesterovIterate (nesterovAlpha 3.5) A (yδ δ)
                (discrepancyStop 3.5 A (yδ δ) 1.1 δ) - x_dag‖ ≤
              C * δ ^ (2 * (1 / 8 : ℝ) / (2 * (1 / 8 : ℝ) + 1))) ∧
          (∃ C > 0, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
            ‖nesterovIterate (nesterovAlpha 1) A (yδ δ)
                (discrepancyStop 1 A (yδ δ) 1.1 δ) - x_dag‖ ≤
              C * δ ^ (((1 / 8 : ℝ) + ((1 : ℝ) + 1) / 4 - 1 / 2) /
                ((1 / 8 : ℝ) + ((1 : ℝ) + 1) / 4 + 1 / 2)))) ∧
        ((let _ := InnerProductSpace.rclikeToReal 𝕜 X;
            x_dag = (((A† ∘L A).restrictScalars ℝ) ^ (5 / 8 : ℝ)) ω) →
          (∃ C > 0, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
            ‖nesterovIterate (nesterovAlpha 3.5) A (yδ δ)
                (discrepancyStop 3.5 A (yδ δ) 1.1 δ) - x_dag‖ ≤
              C * δ ^ (2 * (5 / 8 : ℝ) / (2 * (5 / 8 : ℝ) + 1))) ∧
          (∃ C > 0, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
            ‖nesterovIterate (nesterovAlpha 1) A (yδ δ)
                (discrepancyStop 1 A (yδ δ) 1.1 δ) - x_dag‖ ≤
              C * δ ^ (((5 / 8 : ℝ) + ((1 : ℝ) + 1) / 4 - 1 / 2) /
                ((5 / 8 : ℝ) + ((1 : ℝ) + 1) / 4 + 1 / 2)))) ∧
        ((let _ := InnerProductSpace.rclikeToReal 𝕜 X;
            x_dag = (((A† ∘L A).restrictScalars ℝ) ^ (17 / 8 : ℝ)) ω) →
          (∃ C > 0, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
            ‖nesterovIterate (nesterovAlpha 9.5) A (yδ δ)
                (discrepancyStop 9.5 A (yδ δ) 1.1 δ) - x_dag‖ ≤
              C * δ ^ (2 * (17 / 8 : ℝ) / (2 * (17 / 8 : ℝ) + 1))) ∧
          (∃ C > 0, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
            ‖nesterovIterate (nesterovAlpha 1) A (yδ δ)
                (discrepancyStop 1 A (yδ δ) 1.1 δ) - x_dag‖ ≤
              C * δ ^ (((17 / 8 : ℝ) + ((1 : ℝ) + 1) / 4 - 1 / 2) /
                ((17 / 8 : ℝ) + ((1 : ℝ) + 1) / 4 + 1 / 2))))) := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ?_⟩
  intro 𝕜 X Y _ _ _ _ _ _ _ A hA y x_dag ω yδ hx hyδ
  refine ⟨fun hsrc ↦ ⟨?_, ?_⟩, fun hsrc ↦ ⟨?_, ?_⟩, fun hsrc ↦ ⟨?_, ?_⟩⟩
  · exact (discrepancy_rate_optimal (by norm_num) hA (by norm_num) (by norm_num) (by norm_num)
      hx hsrc hyδ).2
  · exact (discrepancy_rate_suboptimal (by norm_num) hA (by norm_num) (by norm_num) (by norm_num)
      hx hsrc hyδ).2
  · exact (discrepancy_rate_optimal (by norm_num) hA (by norm_num) (by norm_num) (by norm_num)
      hx hsrc hyδ).2
  · exact (discrepancy_rate_suboptimal (by norm_num) hA (by norm_num) (by norm_num) (by norm_num)
      hx hsrc hyδ).2
  · exact (discrepancy_rate_optimal (by norm_num) hA (by norm_num) (by norm_num) (by norm_num)
      hx hsrc hyδ).2
  · exact (discrepancy_rate_suboptimal (by norm_num) hA (by norm_num) (by norm_num) (by norm_num)
      hx hsrc hyδ).2

/-- **Concrete infinite-dimensional joint non-vacuity witness on `lp (fun _ : ℕ ↦ ℝ) 2`**:
the non-closed-range compact diagonal operator `A e_n = (n + 1)⁻¹ e_n` with `‖A† ∘L A‖ ≤ 1`,
nonzero `ω_n = (n + 1)⁻¹`, `x_dag = ((A† ∘L A) ^ (1 / 2)) ω ≠ 0`, `y = A x_dag`, and noisy
data `yδ δ = y + δ • e_1` simultaneously witnesses non-closed-range strong a priori
convergence, optimal/suboptimal a priori rates (`β = 4`, `β = 0`), and optimal/suboptimal
discrepancy principle rates (`β = 4`, `β = 1`). -/
theorem exists_nesterov_joint_witness_l2 :
    ∃ (A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)
      (ω x_dag y : lp (fun _ : ℕ ↦ ℝ) 2)
      (yδ : ℝ → lp (fun _ : ℕ ↦ ℝ) 2) (k_ap k_sub : ℝ → ℕ),
      ‖A† ∘L A‖ ≤ 1 ∧ ¬ IsClosed (A.range : Set (lp (fun _ : ℕ ↦ ℝ) 2)) ∧
      ω ≠ 0 ∧ x_dag = ((A† ∘L A) ^ (1 / 2 : ℝ)) ω ∧ x_dag ≠ 0 ∧
      A x_dag = y ∧ IsMinNormSolution A y x_dag ∧
      (∀ᶠ δ in 𝓝[>] (0 : ℝ), ‖yδ δ - y‖ ≤ δ) ∧
      Tendsto (fun δ ↦ nesterovIterate (nesterovAlpha 4) A (yδ δ) (k_ap δ))
        (𝓝[>] (0 : ℝ)) (nhds x_dag) ∧
      (∃ C > 0, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        ‖nesterovIterate (nesterovAlpha 4) A (yδ δ) (k_ap δ) - x_dag‖ ≤
          C * δ ^ (2 * (1 / 2 : ℝ) / (2 * (1 / 2 : ℝ) + 1))) ∧
      (∃ C > 0, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        ‖nesterovIterate (nesterovAlpha 0) A (yδ δ) (k_sub δ) - x_dag‖ ≤
          C * δ ^ (((1 / 2 : ℝ) + ((0 : ℝ) + 1) / 4) / ((1 / 2 : ℝ) + ((0 : ℝ) + 1) / 4 + 1))) ∧
      (∃ Ck > 0, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        (discrepancyStop 4 A (yδ δ) 2 δ : ℝ) ≤ Ck * δ ^ (-(1 / (2 * (1 / 2 : ℝ) + 1)))) ∧
      (∃ C > 0, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        ‖nesterovIterate (nesterovAlpha 4) A (yδ δ)
            (discrepancyStop 4 A (yδ δ) 2 δ) - x_dag‖ ≤
          C * δ ^ (2 * (1 / 2 : ℝ) / (2 * (1 / 2 : ℝ) + 1))) ∧
      (∃ Ck > 0, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        (discrepancyStop 1 A (yδ δ) 2 δ : ℝ) ≤
          Ck * δ ^ (-(1 / (1 / 2 + (1 / 2 : ℝ) + ((1 : ℝ) + 1) / 4)))) ∧
      (∃ C > 0, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        ‖nesterovIterate (nesterovAlpha 1) A (yδ δ)
            (discrepancyStop 1 A (yδ δ) 2 δ) - x_dag‖ ≤
          C * δ ^ (((1 / 2 : ℝ) + ((1 : ℝ) + 1) / 4 - 1 / 2) /
            ((1 / 2 : ℝ) + ((1 : ℝ) + 1) / 4 + 1 / 2))) := by
  let d : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hd : ∀ n, |d n| ≤ 1 := fun n ↦ by
    rw [abs_of_nonneg (by dsimp [d]; positivity)]
    exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  let A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 := realDiagL2 d hd
  have hAA : ‖A† ∘L A‖ ≤ 1 := by
    have hA_le : ‖A‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
    rw [norm_adjoint_comp_self]; exact (mul_le_of_le_one_left (norm_nonneg _) hA_le).trans hA_le
  have hnot_closed := realDiagL2_not_isClosed_range d hd (fun n ↦ by dsimp [d]; positivity)
    (tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
  let ω : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨fun n ↦ d n, inv_seq_mem_l2⟩
  let x_dag : lp (fun _ : ℕ ↦ ℝ) 2 := ((A† ∘L A) ^ (1 / 2 : ℝ)) ω
  let y : lp (fun _ : ℕ ↦ ℝ) 2 := A x_dag
  let yδ : ℝ → lp (fun _ : ℕ ↦ ℝ) 2 := fun δ ↦ y + δ • lp.single 2 1 (1 : ℝ)
  let k_ap : ℝ → ℕ := fun δ ↦ Nat.ceil (δ ^ (-(1 / (2 * (1 / 2 : ℝ) + 1))))
  let k_sub : ℝ → ℕ := fun δ ↦ Nat.ceil (δ ^ (-(1 / ((1 / 2 : ℝ) + ((0 : ℝ) + 1) / 4 + 1))))
  have hω_ne : ω ≠ 0 := fun h0 ↦ by
    have h00 := congrArg (fun v : lp (fun _ : ℕ ↦ ℝ) 2 ↦ v 0) h0
    change d 0 = 0 at h00; norm_num [d] at h00
  have hxdag_eq : x_dag = A ω := by
    dsimp only [x_dag, A]; rw [realDiagL2_rpow_half_sq_eq d hd (fun n ↦ by dsimp [d]; positivity)]
  have hxdag_ne : x_dag ≠ 0 := fun h0 ↦ by
    have h00 := congrArg (fun v : lp (fun _ : ℕ ↦ ℝ) 2 ↦ v 0) h0
    rw [hxdag_eq, realDiagL2_apply] at h00
    change d 0 * d 0 = 0 at h00; norm_num [d] at h00
  have hT0 : 0 ≤ A† ∘L A := nonneg_iff_isPositive.mpr (isPositive_adjoint_comp_self A)
  have hsrc :=
    rpow_restrictScalars_real_eq hT0 (by norm_num) (rfl : x_dag = ((A† ∘L A) ^ (1 / 2 : ℝ)) ω)
  have hmin := isMinNormSolution_of_rpow_source (by norm_num : (0 : ℝ) < 1 / 2) rfl hsrc
  have hyδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ‖yδ δ - y‖ ≤ δ := by
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    dsimp only [yδ]; rw [add_sub_cancel_left, norm_smul, lp.norm_single (by norm_num), norm_one,
      mul_one, Real.norm_eq_abs, abs_of_pos hδ]
  have hk_ap_bds := eventually_ceil_rpow_neg_bounds (by norm_num : (0 : ℝ) < 1 / (2 * (1 / 2) + 1))
  have hk_sub_bds := eventually_ceil_rpow_neg_bounds
    (by norm_num : (0 : ℝ) < 1 / ((1 / 2 : ℝ) + ((0 : ℝ) + 1) / 4 + 1))
  have hk_top : Tendsto k_ap (𝓝[>] (0 : ℝ)) atTop := by
    have hrpow : Tendsto (fun δ : ℝ ↦ δ ^ (-(1 / (2 * (1 / 2 : ℝ) + 1))))
        (𝓝[>] (0 : ℝ)) atTop := by
      refine ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / (2 * (1 / 2 : ℝ) + 1))).comp
        tendsto_inv_nhdsGT_zero).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      dsimp only [Function.comp_def]; rw [Real.inv_rpow hδ.le, ← Real.rpow_neg hδ.le]
    exact tendsto_nat_ceil_atTop.comp hrpow
  have hk_zero : Tendsto (fun δ ↦ (k_ap δ : ℝ) * δ) (𝓝[>] (0 : ℝ)) (nhds 0) := by
    have hpow0 : Tendsto (fun δ : ℝ ↦ 2 * δ ^ (1 / 2 : ℝ)) (𝓝[>] (0 : ℝ)) (nhds 0) := by
      have h0 : (0 : ℝ) = 2 * (0 : ℝ) ^ (1 / 2 : ℝ) := by
        rw [Real.zero_rpow (by norm_num), mul_zero]
      conv_rhs => rw [h0]
      exact ((Real.continuous_rpow_const (by norm_num)).continuousAt.tendsto.const_mul 2).mono_left
        nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hpow0
    filter_upwards [hk_ap_bds, self_mem_nhdsWithin] with δ hkδ (hδ : 0 < δ)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hδ.le)]
    calc (k_ap δ : ℝ) * δ ≤ (2 * δ ^ (-(1 / (2 * (1 / 2 : ℝ) + 1)))) * δ :=
          mul_le_mul_of_nonneg_right hkδ.2 hδ.le
      _ = 2 * δ ^ (1 / 2 : ℝ) := by
          nth_rw 2 [← Real.rpow_one δ]; rw [mul_assoc, ← Real.rpow_add hδ]; congr 2; norm_num
  have hconv := tendsto_nesterovIterate_of_apriori (by norm_num : (-1 : ℝ) < 4) hAA hmin
    hyδ hk_top hk_zero
  have hap_opt := apriori_rate_optimal (by norm_num : (-1 : ℝ) < 4) hAA
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) rfl hsrc hyδ one_pos two_pos hk_ap_bds
  have hap_sub := apriori_rate_suboptimal (by norm_num : (-1 : ℝ) < 0) hAA (by norm_num) rfl hsrc
    hyδ one_pos two_pos hk_sub_bds
  have hdisc_opt := discrepancy_rate_optimal (by norm_num : (-1 : ℝ) < 4) hAA
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) (by norm_num : (1 : ℝ) < 2) rfl hsrc hyδ
  have hdisc_sub := discrepancy_rate_suboptimal (by norm_num : (-1 : ℝ) < 1) hAA
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) (by norm_num : (1 : ℝ) < 2) rfl hsrc hyδ
  exact ⟨A, ω, x_dag, y, yδ, k_ap, k_sub, hAA, hnot_closed, hω_ne, rfl, hxdag_ne, rfl, hmin,
    hyδ, hconv, hap_opt, hap_sub, hdisc_opt.1, hdisc_opt.2, hdisc_sub.1, hdisc_sub.2⟩

end NeubauerAndJointWitness

end Papers.arxiv_2101_08168

end
