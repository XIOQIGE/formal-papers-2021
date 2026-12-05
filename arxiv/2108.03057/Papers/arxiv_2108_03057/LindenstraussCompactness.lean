module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongyang Chen, Tomasz Kania, Yingbin Ruan,
   "$(1+)$-complemented, $(1+)$-isomorphic copies of $L_{1}$ in dual Banach spaces",
   arXiv:2108.03057, https://arxiv.org/abs/2108.03057, DOI:
   https://doi.org/10.1007/s00013-022-01778-2. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Papers.arxiv_2108_03057.FiniteDimLifting
public import Papers.arxiv_2108_03057.QuantitativeInvariants

import PaperLib.Analysis.BanachLocalTheory.ProjectionConstant
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Papers.arxiv_2108_03057.CantorPartition
import Papers.arxiv_2108_03057.ComplementedL1
import Papers.arxiv_2108_03057.DualCantorLocalEll1

/-!
# Lindenstrauss Compactness Lifting (Claim 2) and Step 1

This module formalizes **Claim 2** and **Step 1** in the proof of Theorem A (`Thm:B`) of Chen,
Kania, and Ruan (`arXiv:2108.03057`, Section 3, lines 238–244 and 313–336), building on the local
$\mathcal{L}_{1,1+}$ structure of $C(\Delta)^*$ established in `DualCantorLocalEll1`:
1. **Claim 2 (`claim2_lindenstrauss_lift`)**: for any bounded linear operator
   $R : Z \toL[\mathbb{R}] X$ bounded below by $1/c$ and any $\varepsilon > 0$, there exists an
   operator $\widetilde{T} : C(\Delta)^* \toL[\mathbb{R}] X^*$ satisfying $R^* \widetilde{T} = T^*$
   and $\|\widetilde{T}\| \le c(1 + \varepsilon)$, obtained by $1$-injective extension into
   $\ell_\infty^{m_\gamma}$ on each finite-dimensional subspace $\gamma \subseteq C(\Delta)^*$ and
   Tychonoff weak* compactness.
2. **Step 1 (`step1_beta_CCantor_dual_le_alpha`, `step1_beta_CUnitInterval_dual_le_alpha`,
   `step1_beta_L1_le_alpha`)**: $\beta_{C(\Delta)^*}(X^*) \le \alpha_{(\bigoplus_{n=1}^\infty
   \ell_\infty^n)_{\ell_1}}(X)$, together with the corresponding inequalities for $C([0,1])^*$
   and $L_1([0,1])$.

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2108_03057.claim2_lindenstrauss_lift`: Claim 2 (`main.tex:313–330`), lifting
  `dyadicToCantorOp^*` through an operator $R : Z \toL[\mathbb{R}] X$ bounded below by $1/c$.
- `Papers.arxiv_2108_03057.step1_beta_CCantor_dual_le_alpha`: Step 1
  (`main.tex:238–244, 332–336`),
  $\beta_{C(\Delta)^*}(X^*) \le \alpha_{(\bigoplus_{n=1}^\infty \ell_\infty^n)_{\ell_1}}(X)$.
- `Papers.arxiv_2108_03057.step1_beta_CUnitInterval_dual_le_alpha`,
  `Papers.arxiv_2108_03057.step1_beta_L1_le_alpha`: immediate corollaries for
  `StrongDual ℝ C(unitInterval, ℝ)` and `L1UnitInterval`.

## Source correspondence

- `main.tex` (Section 3, lines 238–244 and 313–336):
  Claim 2 via Lindenstrauss compactness and Step 1 inequality.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2108_03057

local instance instCompactSpaceCantorSetLC : CompactSpace cantorSet :=
  isCompact_iff_compactSpace.mp isCompact_cantorSet

/-- Local normed group instance on `DyadicEll1EllInftySum`. -/
noncomputable local instance instNormedAddCommGroupDyadicSumLC :
    NormedAddCommGroup DyadicEll1EllInftySum :=
  lp.normedAddCommGroup

/-- Local normed space instance on `DyadicEll1EllInftySum`. -/
noncomputable local instance instNormedSpaceDyadicSumLC :
    NormedSpace ℝ DyadicEll1EllInftySum :=
  lp.instNormedSpace

/-- Local additive group instance on `DyadicEll1EllInftySum`. -/
noncomputable local instance instAddCommGroupDyadicSumLC : AddCommGroup DyadicEll1EllInftySum :=
  instNormedAddCommGroupDyadicSumLC.toAddCommGroup

/-- Local additive commutative monoid instance on `DyadicEll1EllInftySum`. -/
noncomputable local instance instAddCommMonoidDyadicSumLC : AddCommMonoid DyadicEll1EllInftySum :=
  instNormedAddCommGroupDyadicSumLC.toAddCommMonoid

/-- Local additive monoid instance on `DyadicEll1EllInftySum`. -/
noncomputable local instance instAddMonoidDyadicSumLC : AddMonoid DyadicEll1EllInftySum :=
  instNormedAddCommGroupDyadicSumLC.toAddMonoid

/-- Local module instance on `DyadicEll1EllInftySum`. -/
noncomputable local instance instModuleDyadicSumLC : Module ℝ DyadicEll1EllInftySum :=
  instNormedSpaceDyadicSumLC.toModule

/-- Local scalar multiplication instance on `DyadicEll1EllInftySum`. -/
noncomputable local instance instSMulDyadicSumLC : SMul ℝ DyadicEll1EllInftySum :=
  instModuleDyadicSumLC.toSMul

/-- Local seminormed group instance on `StrongDual ℝ E`. -/
noncomputable local instance instSeminormedAddCommGroupDualCantorSubmoduleLC
    (E : Submodule ℝ (StrongDual ℝ C(cantorSet, ℝ))) :
    SeminormedAddCommGroup (StrongDual ℝ E) :=
  ContinuousLinearMap.toSeminormedAddCommGroup

/-- Local normed space instance on `StrongDual ℝ E`. -/
noncomputable local instance instNormedSpaceDualCantorSubmoduleLC
    (E : Submodule ℝ (StrongDual ℝ C(cantorSet, ℝ))) :
    NormedSpace ℝ (StrongDual ℝ E) :=
  ContinuousLinearMap.toNormedSpace

/-! ### Claim 2 (`main.tex:313–330`) and Step 1 (`main.tex:238–244, 332–336`) -/

section ClaimTwoAndStepOne

private noncomputable def pairL1PiTopInner (m : ℕ) (y : PiLp ∞ (fun _ : Fin m ↦ ℝ)) :
    lp (fun _ : Fin m ↦ ℝ) 1 →ₗ[ℝ] ℝ where
  toFun x := ∑ i : Fin m, x i * y i
  map_add' _ _ := by simp only [lp.coeFn_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum, mul_assoc]

private lemma pairL1PiTopInner_bound (m : ℕ) (y : PiLp ∞ (fun _ : Fin m ↦ ℝ))
    (x : lp (fun _ : Fin m ↦ ℝ) 1) :
    ‖pairL1PiTopInner m y x‖ ≤ ‖y‖ * ‖x‖ := by
  have hsum : ∑ i : Fin m, ‖x i‖ = ‖x‖ := by
    simpa [ENNReal.toReal_one, tsum_fintype] using (lp.norm_eq_tsum_rpow (p := 1) (by simp) x).symm
  calc ‖pairL1PiTopInner m y x‖
      ≤ ∑ i : Fin m, ‖x i * y i‖ := norm_sum_le Finset.univ fun i : Fin m ↦ x i * y i
    _ = ∑ i : Fin m, ‖x i‖ * ‖y i‖ := by simp only [norm_mul]
    _ ≤ ∑ i : Fin m, ‖x i‖ * ‖y‖ := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (PiLp.norm_apply_le y i) (norm_nonneg _)
    _ = (∑ i : Fin m, ‖x i‖) * ‖y‖ := (Finset.sum_mul _ _ _).symm
    _ = ‖y‖ * ‖x‖ := by rw [hsum, mul_comm]

private noncomputable def pairL1PiTop (m : ℕ) :
    PiLp ∞ (fun _ : Fin m ↦ ℝ) →L[ℝ] StrongDual ℝ (lp (fun _ : Fin m ↦ ℝ) 1) :=
  LinearMap.mkContinuous
    { toFun := fun y ↦ (pairL1PiTopInner m y).mkContinuous ‖y‖ (pairL1PiTopInner_bound m y)
      map_add' := fun _ _ ↦ by
        ext x
        simp only [pairL1PiTopInner, PiLp.add_apply, mul_add, Finset.sum_add_distrib,
          LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, add_apply]
      map_smul' := fun _ _ ↦ by
        ext x
        simp only [pairL1PiTopInner, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply,
          LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, smul_apply,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring }
    1
    fun y ↦ by
      rw [one_mul]
      exact LinearMap.mkContinuous_norm_le (pairL1PiTopInner m y) (norm_nonneg y)
        (pairL1PiTopInner_bound m y)

private lemma norm_pairL1PiTop_le (m : ℕ) : ‖pairL1PiTop m‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private noncomputable def dualCantorEvalAt
    (E : Submodule ℝ (StrongDual ℝ C(cantorSet, ℝ)))
    (z : DyadicEll1EllInftySum) : StrongDual ℝ E :=
  LinearMap.mkContinuous
    { toFun := fun φ : E ↦ φ.1 (dyadicToCantorOp z)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    ‖z‖
    fun φ ↦ by
      change |φ.1 (dyadicToCantorOp z)| ≤ ‖z‖ * ‖φ‖
      calc |φ.1 (dyadicToCantorOp z)| = ‖φ.1 (dyadicToCantorOp z)‖ :=
            (Real.norm_eq_abs _).symm
        _ ≤ ‖φ.1‖ * ‖dyadicToCantorOp z‖ := φ.1.le_opNorm _
        _ ≤ ‖φ‖ * (‖dyadicToCantorOp‖ * ‖z‖) :=
            mul_le_mul_of_nonneg_left (dyadicToCantorOp.le_opNorm z) (norm_nonneg φ)
        _ ≤ ‖φ‖ * (1 * ‖z‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right norm_dyadicToCantorOp_le (norm_nonneg z))
              (norm_nonneg φ)
        _ = ‖z‖ * ‖φ‖ := by ring

private noncomputable def dualCantorEvalSubmodule
    (E : Submodule ℝ (StrongDual ℝ C(cantorSet, ℝ))) :
    DyadicEll1EllInftySum →L[ℝ] StrongDual ℝ E :=
  LinearMap.mkContinuous
    { toFun := dualCantorEvalAt E
      map_add' := fun z₁ z₂ ↦ by
        ext φ
        change φ.1 (dyadicToCantorOp (z₁ + z₂)) =
          φ.1 (dyadicToCantorOp z₁) + φ.1 (dyadicToCantorOp z₂)
        rw [map_add, map_add]
      map_smul' := fun r z ↦ by
        ext φ
        change φ.1 (dyadicToCantorOp (r • z)) = r * φ.1 (dyadicToCantorOp z)
        rw [map_smul, map_smul, smul_eq_mul] }
    1
    fun z ↦ by
      rw [one_mul]
      dsimp [dualCantorEvalAt]
      exact LinearMap.mkContinuous_norm_le _ (norm_nonneg z) _

private lemma norm_dualCantorEvalSubmodule_le
    (E : Submodule ℝ (StrongDual ℝ C(cantorSet, ℝ))) :
    ‖dualCantorEvalSubmodule E‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private lemma opNorm_precomp_le {E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) :
    ‖(ContinuousLinearMap.precomp ℝ L : StrongDual ℝ F →L[ℝ] StrongDual ℝ E)‖ ≤ ‖L‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L) fun ψ ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  change ‖ψ (L x)‖ ≤ ‖L‖ * ‖ψ‖ * ‖x‖
  calc ‖ψ (L x)‖ ≤ ‖ψ‖ * ‖L x‖ := ψ.le_opNorm _
    _ ≤ ‖ψ‖ * (‖L‖ * ‖x‖) := mul_le_mul_of_nonneg_left (L.le_opNorm x) (norm_nonneg ψ)
    _ = ‖L‖ * ‖ψ‖ * ‖x‖ := by ring

private lemma exists_finDim_lift_through_contraction
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {R : DyadicEll1EllInftySum →L[ℝ] X} {c ε : ℝ} (hc : 0 < c)
    (hR_lb : ∀ z, ‖z‖ ≤ c * ‖R z‖)
    {m : ℕ} (E : Submodule ℝ (StrongDual ℝ C(cantorSet, ℝ)))
    (U : lp (fun _ : Fin m ↦ ℝ) 1 ≃L[ℝ] E)
    (hU_prod : ‖(U : lp (fun _ : Fin m ↦ ℝ) 1 →L[ℝ] E)‖ *
      ‖(U.symm : E →L[ℝ] lp (fun _ : Fin m ↦ ℝ) 1)‖ ≤ 1 + ε) :
    ∃ T_E : E →L[ℝ] StrongDual ℝ X,
      ‖T_E‖ ≤ c * (1 + ε) ∧
      ∀ (φ : E) (z : DyadicEll1EllInftySum), T_E φ (R z) = φ.1 (dyadicToCantorOp z) := by
  have hR_inj : Function.Injective R.toLinearMap := by
    intro z₁ z₂ h
    have h0 : R (z₁ - z₂) = 0 := by rw [R.map_sub]; exact sub_eq_zero.mpr h
    have h1 := hR_lb (z₁ - z₂)
    rw [h0, norm_zero, mul_zero] at h1
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h1)
  let M_R : Submodule ℝ X := LinearMap.range R.toLinearMap
  let eR_lin : DyadicEll1EllInftySum ≃ₗ[ℝ] M_R := LinearEquiv.ofInjective R.toLinearMap hR_inj
  have hR_inv_apply : ∀ z : DyadicEll1EllInftySum, eR_lin.symm ⟨R z, ⟨z, rfl⟩⟩ = z := fun z ↦
    hR_inj (LinearEquiv.ofInjective_symm_apply R.toLinearMap ⟨R z, ⟨z, rfl⟩⟩)
  let R_inv : M_R →L[ℝ] DyadicEll1EllInftySum :=
    eR_lin.symm.toLinearMap.mkContinuous c fun y ↦ by
      rcases y with ⟨_, z, rfl⟩
      change ‖eR_lin.symm ⟨R z, ⟨z, rfl⟩⟩‖ ≤ c * ‖(⟨R z, ⟨z, rfl⟩⟩ : M_R)‖
      rw [hR_inv_apply z]; exact hR_lb z
  have hR_inv_norm : ‖R_inv‖ ≤ c := LinearMap.mkContinuous_norm_le _ hc.le _
  let S_E := dualCantorEvalSubmodule E
  let V_E : DyadicEll1EllInftySum →L[ℝ] PiLp ∞ (fun _ : Fin m ↦ ℝ) :=
    LinearMap.mkContinuous
      { toFun := fun z ↦ WithLp.toLp ∞ fun i : Fin m ↦ S_E z (U (lp.single 1 i 1))
        map_add' := fun _ _ ↦ by ext i; simp [map_add]
        map_smul' := fun _ _ ↦ by ext i; simp [map_smul] }
      ‖(U : lp (fun _ : Fin m ↦ ℝ) 1 →L[ℝ] E)‖
      fun z ↦ by
        rw [PiLp.norm_eq_ciSup]
        rcases isEmpty_or_nonempty (Fin m) with hemp | hne
        · simp
        · refine ciSup_le fun i ↦ ?_
          change ‖S_E z (U (lp.single 1 i 1))‖ ≤
            ‖(U : lp (fun _ : Fin m ↦ ℝ) 1 →L[ℝ] E)‖ * ‖z‖
          have hsingle : ‖lp.single (E := fun _ : Fin m ↦ ℝ) 1 i (1 : ℝ)‖ ≤ 1 := by
            rw [lp.norm_single (E := fun _ : Fin m ↦ ℝ) (zero_lt_one : (0 : ℝ≥0∞) < 1) i (1 : ℝ),
              norm_one]
          calc ‖S_E z (U (lp.single 1 i 1))‖
              ≤ ‖S_E z‖ * ‖U (lp.single 1 i 1)‖ := (S_E z).le_opNorm _
            _ ≤ (‖S_E‖ * ‖z‖) * (‖(U : lp (fun _ : Fin m ↦ ℝ) 1 →L[ℝ] E)‖ *
                  ‖lp.single (E := fun _ : Fin m ↦ ℝ) 1 i (1 : ℝ)‖) :=
                mul_le_mul (S_E.le_opNorm z)
                  ((U : lp (fun _ : Fin m ↦ ℝ) 1 →L[ℝ] E).le_opNorm _)
                  (norm_nonneg _) (by positivity)
            _ ≤ (1 * ‖z‖) * (‖(U : lp (fun _ : Fin m ↦ ℝ) 1 →L[ℝ] E)‖ * 1) :=
                mul_le_mul (mul_le_mul_of_nonneg_right (norm_dualCantorEvalSubmodule_le E)
                  (norm_nonneg z))
                  (mul_le_mul_of_nonneg_left hsingle
                    (norm_nonneg (U : lp (fun _ : Fin m ↦ ℝ) 1 →L[ℝ] E)))
                  (by positivity) (by positivity)
            _ = ‖(U : lp (fun _ : Fin m ↦ ℝ) 1 →L[ℝ] E)‖ * ‖z‖ := by ring
  have hV_E_norm : ‖V_E‖ ≤ ‖(U : lp (fun _ : Fin m ↦ ℝ) 1 →L[ℝ] E)‖ :=
    LinearMap.mkContinuous_norm_le _
      (norm_nonneg (U : lp (fun _ : Fin m ↦ ℝ) 1 →L[ℝ] E)) _
  obtain ⟨R_E, hR_E_ext, hR_E_norm⟩ := M_R.exists_extension_piLp_top (V_E.comp R_inv)
  let T_E : E →L[ℝ] StrongDual ℝ X :=
    (((ContinuousLinearMap.precomp ℝ
        (U.symm : E →L[ℝ] lp (fun _ : Fin m ↦ ℝ) 1)).comp (pairL1PiTop m)).comp R_E).flip
  have hT_E_norm : ‖T_E‖ ≤ c * (1 + ε) := by
    have hR_E_le : ‖R_E‖ ≤ ‖(U : lp (fun _ : Fin m ↦ ℝ) 1 →L[ℝ] E)‖ * c := by
      have h1 := hR_E_norm.le.trans ((ContinuousLinearMap.opNorm_comp_le V_E R_inv).trans
        (mul_le_mul hV_E_norm hR_inv_norm (norm_nonneg R_inv)
          (norm_nonneg (U : lp (fun _ : Fin m ↦ ℝ) 1 →L[ℝ] E))))
      simpa only [mul_comm] using h1
    calc ‖T_E‖
        = ‖((ContinuousLinearMap.precomp ℝ
            (U.symm : E →L[ℝ] lp (fun _ : Fin m ↦ ℝ) 1)).comp (pairL1PiTop m)).comp R_E‖ :=
          ContinuousLinearMap.opNorm_flip _
      _ ≤ (‖ContinuousLinearMap.precomp ℝ (U.symm : E →L[ℝ] lp (fun _ : Fin m ↦ ℝ) 1)‖ *
            ‖pairL1PiTop m‖) * ‖R_E‖ :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ (‖(U.symm : E →L[ℝ] lp (fun _ : Fin m ↦ ℝ) 1)‖ * 1) *
            (‖(U : lp (fun _ : Fin m ↦ ℝ) 1 →L[ℝ] E)‖ * c) :=
          mul_le_mul (mul_le_mul (opNorm_precomp_le _) (norm_pairL1PiTop_le m)
            (norm_nonneg (pairL1PiTop m))
            (norm_nonneg (U.symm : E →L[ℝ] lp (fun _ : Fin m ↦ ℝ) 1)))
            hR_E_le (norm_nonneg _) (by positivity)
      _ = c * (‖(U : lp (fun _ : Fin m ↦ ℝ) 1 →L[ℝ] E)‖ *
            ‖(U.symm : E →L[ℝ] lp (fun _ : Fin m ↦ ℝ) 1)‖) := by ring
      _ ≤ c * (1 + ε) := mul_le_mul_of_nonneg_left hU_prod hc.le
  refine ⟨T_E, hT_E_norm, fun φ z ↦ ?_⟩
  have hRsRz : R_E (R z) = V_E z := by
    have h1 := hR_E_ext ⟨R z, ⟨z, rfl⟩⟩
    simp only [ContinuousLinearMap.comp_apply, R_inv, LinearMap.mkContinuous_apply,
      LinearEquiv.coe_coe, hR_inv_apply] at h1
    exact h1
  let a : lp (fun _ : Fin m ↦ ℝ) 1 := U.symm φ
  have ha_sum : a = ∑ i : Fin m, a i • lp.single 1 i 1 := by
    have hsum : ∀ s : Finset (Fin m),
        (∑ j ∈ s, a j • lp.single (E := fun _ : Fin m ↦ ℝ) 1 j (1 : ℝ)).1 =
          fun i ↦ ∑ j ∈ s, (a j • lp.single (E := fun _ : Fin m ↦ ℝ) 1 j (1 : ℝ)) i := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp; rfl
      | @insert b s hb ih =>
          simp only [Finset.sum_insert hb, lp.coeFn_add, ih]
          rfl
    ext i
    change a.1 i = (∑ j : Fin m, a j • lp.single (E := fun _ : Fin m ↦ ℝ) 1 j (1 : ℝ)).1 i
    rw [hsum Finset.univ]
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  have hφ_eq : φ = ∑ i : Fin m, a i • U (lp.single 1 i 1) := by
    calc φ = U a := (U.apply_symm_apply φ).symm
      _ = U (∑ i : Fin m, a i • lp.single 1 i 1) := by rw [← ha_sum]
      _ = ∑ i : Fin m, a i • U (lp.single 1 i 1) := by simp only [map_sum, map_smul]
  calc T_E φ (R z)
      = pairL1PiTop m (R_E (R z)) a := rfl
    _ = pairL1PiTop m (V_E z) a := by rw [hRsRz]
    _ = ∑ i : Fin m, a i * S_E z (U (lp.single 1 i 1)) := rfl
    _ = S_E z (∑ i : Fin m, a i • U (lp.single 1 i 1)) := by
        simp only [map_sum, map_smul, smul_eq_mul]
    _ = S_E z φ := by rw [← hφ_eq]
    _ = φ.1 (dyadicToCantorOp z) := rfl

/-- **Claim 2** (`main.tex`, lines 313–330): given a real normed space `X`, a bounded linear
operator `R : DyadicEll1EllInftySum →L[ℝ] X` bounded below by `1 / c` (`‖z‖ ≤ c * ‖R z‖`,
`0 < c`), and `ε > 0`, there exists
`T_tilde : StrongDual ℝ C(cantorSet, ℝ) →L[ℝ] StrongDual ℝ X` satisfying `R^* ∘ T_tilde = T^*`
and `‖T_tilde‖ ≤ c * (1 + ε)`. -/
theorem claim2_lindenstrauss_lift (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    {R : DyadicEll1EllInftySum →L[ℝ] X}
    {c : ℝ} (hc : 0 < c) (hR_lb : ∀ z, ‖z‖ ≤ c * ‖R z‖)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T_tilde : StrongDual ℝ C(cantorSet, ℝ) →L[ℝ] StrongDual ℝ X,
      (ContinuousLinearMap.precomp ℝ R).comp T_tilde =
        ContinuousLinearMap.precomp ℝ dyadicToCantorOp ∧
      ‖T_tilde‖ ≤ c * (1 + ε) := by
  classical
  let γ_of : Finset (StrongDual ℝ C(cantorSet, ℝ)) →
      Submodule ℝ (StrongDual ℝ C(cantorSet, ℝ)) := fun s ↦ Submodule.span ℝ (s : Set _)
  have hfin_γ : ∀ s, FiniteDimensional ℝ (γ_of s) := fun s ↦
    FiniteDimensional.span_of_finite ℝ s.finite_toSet
  choose m_s E_s U_s hE_fin hγ_le_E hU_prod using
    fun s : Finset (StrongDual ℝ C(cantorSet, ℝ)) ↦
      exists_finDim_ell1_approx_dualCantor (γ_of s) hε
  choose T_s hT_s_norm hT_s_eq using
    fun s : Finset (StrongDual ℝ C(cantorSet, ℝ)) ↦
      exists_finDim_lift_through_contraction hc hR_lb (E_s s) (U_s s) (hU_prod s)
  let ΦSeq : Finset (StrongDual ℝ C(cantorSet, ℝ)) →
      StrongDual ℝ C(cantorSet, ℝ) → X → ℝ := fun s φ x ↦
    if hφ : φ ∈ E_s s then T_s s ⟨φ, hφ⟩ x else 0
  let B : ℝ := c * (1 + ε)
  have hB_nonneg : 0 ≤ B := by positivity
  let K : Set (StrongDual ℝ C(cantorSet, ℝ) → X → ℝ) :=
    { Φ | ∀ (φ : StrongDual ℝ C(cantorSet, ℝ)) (x : X),
      Φ φ x ∈ Set.Icc (-(B * ‖φ‖ * ‖x‖)) (B * ‖φ‖ * ‖x‖) }
  have hK : IsCompact K :=
    isCompact_pi_infinite fun _ ↦ isCompact_pi_infinite fun _ ↦ isCompact_Icc
  have hΦSeq_mem : ∀ s : Finset (StrongDual ℝ C(cantorSet, ℝ)), ΦSeq s ∈ K := by
    intro s φ x
    dsimp [ΦSeq]
    split_ifs with hφ
    · have hb : ‖T_s s ⟨φ, hφ⟩ x‖ ≤ B * ‖φ‖ * ‖x‖ := by
        calc ‖T_s s ⟨φ, hφ⟩ x‖
            ≤ ‖T_s s ⟨φ, hφ⟩‖ * ‖x‖ := (T_s s ⟨φ, hφ⟩).le_opNorm x
          _ ≤ (‖T_s s‖ * ‖(⟨φ, hφ⟩ : E_s s)‖) * ‖x‖ :=
              mul_le_mul_of_nonneg_right ((T_s s).le_opNorm _) (norm_nonneg x)
          _ ≤ (B * ‖φ‖) * ‖x‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (hT_s_norm s) (norm_nonneg φ)) (norm_nonneg x)
          _ = B * ‖φ‖ * ‖x‖ := by ring
      rwa [Real.norm_eq_abs, abs_le] at hb
    · rw [Set.mem_Icc]
      have hnonneg : 0 ≤ B * ‖φ‖ * ‖x‖ := by positivity
      exact ⟨by linarith, hnonneg⟩
  obtain ⟨Φ₀, hΦ₀_mem, hΦ₀_cl⟩ := hK.exists_mapClusterPt (f := Filter.atTop)
    (Filter.tendsto_principal.mpr (Filter.Eventually.of_forall hΦSeq_mem))
  have : Filter.NeBot (nhds Φ₀ ⊓ Filter.map ΦSeq Filter.atTop) := hΦ₀_cl
  let U : Ultrafilter (StrongDual ℝ C(cantorSet, ℝ) → X → ℝ) :=
    Ultrafilter.of (nhds Φ₀ ⊓ Filter.map ΦSeq Filter.atTop)
  have hU_nhds : (U : Filter _) ≤ nhds Φ₀ := (Ultrafilter.of_le _).trans inf_le_left
  have hU_map : (U : Filter _) ≤ Filter.map ΦSeq Filter.atTop :=
    (Ultrafilter.of_le _).trans inf_le_right
  have hev_tendsto : ∀ (φ : StrongDual ℝ C(cantorSet, ℝ)) (x : X),
      Filter.Tendsto (fun Φ : StrongDual ℝ C(cantorSet, ℝ) → X → ℝ ↦ Φ φ x)
        (U : Filter _) (nhds (Φ₀ φ x)) := fun φ x ↦
    ((continuous_apply x).comp (continuous_apply φ)).continuousAt.tendsto.mono_left hU_nhds
  have hΦ₀_bound : ∀ (φ : StrongDual ℝ C(cantorSet, ℝ)) (x : X),
      ‖Φ₀ φ x‖ ≤ B * ‖φ‖ * ‖x‖ := fun φ x ↦ by
    rw [Real.norm_eq_abs, abs_le]; exact hΦ₀_mem φ x
  have hΦ₀_add_x : ∀ φ x₁ x₂, Φ₀ φ (x₁ + x₂) = Φ₀ φ x₁ + Φ₀ φ x₂ := by
    intro φ x₁ x₂
    have heq : (fun Φ : StrongDual ℝ C(cantorSet, ℝ) → X → ℝ ↦ Φ φ (x₁ + x₂)) =ᶠ[U]
        fun Φ ↦ Φ φ x₁ + Φ φ x₂ :=
      hU_map (Filter.mem_map.mpr (Filter.Eventually.of_forall fun s ↦ by
        dsimp [ΦSeq]; split_ifs <;> simp [map_add]))
    exact tendsto_nhds_unique (hev_tendsto φ (x₁ + x₂))
      (((hev_tendsto φ x₁).add (hev_tendsto φ x₂)).congr' heq.symm)
  have hΦ₀_smul_x : ∀ φ (r : ℝ) x, Φ₀ φ (r • x) = r * Φ₀ φ x := by
    intro φ r x
    have heq : (fun Φ : StrongDual ℝ C(cantorSet, ℝ) → X → ℝ ↦ Φ φ (r • x)) =ᶠ[U]
        fun Φ ↦ r * Φ φ x :=
      hU_map (Filter.mem_map.mpr (Filter.Eventually.of_forall fun s ↦ by
        dsimp [ΦSeq]; split_ifs <;> simp [map_smul, smul_eq_mul]))
    exact tendsto_nhds_unique (hev_tendsto φ (r • x))
      (((hev_tendsto φ x).const_mul r).congr' heq.symm)
  have hΦ₀_add_φ : ∀ φ₁ φ₂ x, Φ₀ (φ₁ + φ₂) x = Φ₀ φ₁ x + Φ₀ φ₂ x := by
    intro φ₁ φ₂ x
    let s₀ : Finset (StrongDual ℝ C(cantorSet, ℝ)) := {φ₁, φ₂, φ₁ + φ₂}
    have heq : (fun Φ : StrongDual ℝ C(cantorSet, ℝ) → X → ℝ ↦ Φ (φ₁ + φ₂) x) =ᶠ[U]
        fun Φ ↦ Φ φ₁ x + Φ φ₂ x := by
      refine hU_map (Filter.mem_map.mpr (Filter.eventually_atTop.mpr ⟨s₀, fun s hs ↦ ?_⟩))
      have h1 : φ₁ ∈ E_s s := hγ_le_E s (Submodule.subset_span (hs (by simp [s₀])))
      have h2 : φ₂ ∈ E_s s := hγ_le_E s (Submodule.subset_span (hs (by simp [s₀])))
      have h12 : φ₁ + φ₂ ∈ E_s s := hγ_le_E s (Submodule.subset_span (hs (by simp [s₀])))
      change ΦSeq s (φ₁ + φ₂) x = ΦSeq s φ₁ x + ΦSeq s φ₂ x
      simp only [ΦSeq, dite_eq_left_of_eq_true (eq_true h1),
        dite_eq_left_of_eq_true (eq_true h2), dite_eq_left_of_eq_true (eq_true h12)]
      have hsub : (⟨φ₁ + φ₂, h12⟩ : E_s s) = ⟨φ₁, h1⟩ + ⟨φ₂, h2⟩ := Subtype.ext rfl
      rw [hsub, map_add, add_apply]
    exact tendsto_nhds_unique (hev_tendsto (φ₁ + φ₂) x)
      (((hev_tendsto φ₁ x).add (hev_tendsto φ₂ x)).congr' heq.symm)
  have hΦ₀_smul_φ : ∀ (r : ℝ) φ x, Φ₀ (r • φ) x = r * Φ₀ φ x := by
    intro r φ x
    let s₀ : Finset (StrongDual ℝ C(cantorSet, ℝ)) := {φ, r • φ}
    have heq : (fun Φ : StrongDual ℝ C(cantorSet, ℝ) → X → ℝ ↦ Φ (r • φ) x) =ᶠ[U]
        fun Φ ↦ r * Φ φ x := by
      refine hU_map (Filter.mem_map.mpr (Filter.eventually_atTop.mpr ⟨s₀, fun s hs ↦ ?_⟩))
      have h1 : φ ∈ E_s s := hγ_le_E s (Submodule.subset_span (hs (by simp [s₀])))
      have hr1 : r • φ ∈ E_s s := hγ_le_E s (Submodule.subset_span (hs (by simp [s₀])))
      change ΦSeq s (r • φ) x = r * ΦSeq s φ x
      simp only [ΦSeq, dite_eq_left_of_eq_true (eq_true h1),
        dite_eq_left_of_eq_true (eq_true hr1)]
      have hsub : (⟨r • φ, hr1⟩ : E_s s) = r • ⟨φ, h1⟩ := Subtype.ext rfl
      rw [hsub, map_smul, smul_apply, smul_eq_mul]
    exact tendsto_nhds_unique (hev_tendsto (r • φ) x)
      (((hev_tendsto φ x).const_mul r).congr' heq.symm)
  let T_raw : StrongDual ℝ C(cantorSet, ℝ) → StrongDual ℝ X := fun φ ↦
    LinearMap.mkContinuous
      { toFun := Φ₀ φ
        map_add' := hΦ₀_add_x φ
        map_smul' := fun r x ↦ by simpa [smul_eq_mul] using hΦ₀_smul_x φ r x }
      (B * ‖φ‖) (hΦ₀_bound φ)
  let T_tilde : StrongDual ℝ C(cantorSet, ℝ) →L[ℝ] StrongDual ℝ X :=
    LinearMap.mkContinuous
      { toFun := T_raw
        map_add' := fun φ₁ φ₂ ↦ by ext x; exact hΦ₀_add_φ φ₁ φ₂ x
        map_smul' := fun r φ ↦ by ext x; exact hΦ₀_smul_φ r φ x }
      B
      fun φ ↦ LinearMap.mkContinuous_norm_le _ (by positivity) (hΦ₀_bound φ)
  refine ⟨T_tilde, ?_, LinearMap.mkContinuous_norm_le _ hB_nonneg _⟩
  ext φ z
  change Φ₀ φ (R z) = φ (dyadicToCantorOp z)
  have heq : (fun Φ : StrongDual ℝ C(cantorSet, ℝ) → X → ℝ ↦ Φ φ (R z)) =ᶠ[U]
      fun _ ↦ φ (dyadicToCantorOp z) := by
    refine hU_map (Filter.mem_map.mpr (Filter.eventually_atTop.mpr ⟨{φ}, fun s hs ↦ ?_⟩))
    have hφ : φ ∈ E_s s := hγ_le_E s (Submodule.subset_span (hs (by simp)))
    change ΦSeq s φ (R z) = φ (dyadicToCantorOp z)
    simp only [ΦSeq, dite_eq_left_of_eq_true (eq_true hφ)]
    exact hT_s_eq s ⟨φ, hφ⟩ z
  exact tendsto_nhds_unique (hev_tendsto φ (R z)) (tendsto_const_nhds.congr' heq.symm)

private lemma beta_CCantor_dual_le_of_dyadic_equiv
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {W : Submodule ℝ X} (e : DyadicEll1EllInftySum ≃L[ℝ] W)
    {M : ℝ} (hM : ‖(e : DyadicEll1EllInftySum →L[ℝ] W)‖ *
      ‖(e.symm : W →L[ℝ] DyadicEll1EllInftySum)‖ < M) :
    beta (StrongDual ℝ C(cantorSet, ℝ)) (StrongDual ℝ X) ≤ ENNReal.ofReal M := by
  have hnt_Z : Nontrivial DyadicEll1EllInftySum := by
    let t₀ : lp (fun _ : Fin (2 ^ 0) ↦ ℝ) ⊤ :=
      ⟨fun _ ↦ 1, memℓp_infty_iff.mpr (Set.finite_range _).bddAbove⟩
    let z₁ : DyadicEll1EllInftySum :=
      ⟨fun n ↦ if h : n = 0 then h ▸ t₀ else 0, by
        refine memℓp_gen (summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_)
        have hn0 : n ≠ 0 := by simpa using hn
        simp [hn0]⟩
    refine ⟨0, z₁, fun h ↦ ?_⟩
    have h0 := congrArg (fun z : DyadicEll1EllInftySum ↦ (z 0) ⟨0, by norm_num⟩) h
    have hz₁0 : (z₁ 0) ⟨0, by norm_num⟩ = 1 := by
      change (if h : (0 : ℕ) = 0 then h ▸ t₀ else 0) ⟨0, by norm_num⟩ = 1
      rw [dite_eq_left_of_eq_true (eq_true rfl)]
    have hz₀0 : ((0 : DyadicEll1EllInftySum) 0) ⟨0, by norm_num⟩ = 0 := rfl
    rw [hz₀0, hz₁0] at h0
    norm_num at h0
  obtain ⟨z₀, hz₀⟩ := exists_ne (0 : DyadicEll1EllInftySum)
  have he_pos : 0 < ‖(e : DyadicEll1EllInftySum →L[ℝ] W)‖ := by
    by_contra h0
    have heq0 : ‖(e : DyadicEll1EllInftySum →L[ℝ] W)‖ = 0 :=
      le_antisymm (not_lt.mp h0) (norm_nonneg _)
    have hez : e z₀ = 0 := by
      rw [← norm_le_zero_iff]
      exact ((e : DyadicEll1EllInftySum →L[ℝ] W).le_opNorm z₀).trans (by rw [heq0, zero_mul])
    exact hz₀ (e.injective (hez.trans (map_zero e).symm))
  have heinv_pos : 0 < ‖(e.symm : W →L[ℝ] DyadicEll1EllInftySum)‖ := by
    by_contra h0
    have heq0 : ‖(e.symm : W →L[ℝ] DyadicEll1EllInftySum)‖ = 0 :=
      le_antisymm (not_lt.mp h0) (norm_nonneg _)
    have hez : e.symm (e z₀) = 0 := by
      rw [← norm_le_zero_iff]
      exact ((e.symm : W →L[ℝ] DyadicEll1EllInftySum).le_opNorm _).trans (by rw [heq0, zero_mul])
    rw [e.symm_apply_apply] at hez; exact hz₀ hez
  let R : DyadicEll1EllInftySum →L[ℝ] X :=
    (‖(e : DyadicEll1EllInftySum →L[ℝ] W)‖⁻¹) •
      (W.subtypeL.comp (e : DyadicEll1EllInftySum →L[ℝ] W))
  have hR_norm : ‖R‖ ≤ 1 := by
    dsimp [R]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr he_pos)]
    calc ‖(e : DyadicEll1EllInftySum →L[ℝ] W)‖⁻¹ *
            ‖W.subtypeL.comp (e : DyadicEll1EllInftySum →L[ℝ] W)‖
        ≤ ‖(e : DyadicEll1EllInftySum →L[ℝ] W)‖⁻¹ *
            (1 * ‖(e : DyadicEll1EllInftySum →L[ℝ] W)‖) := by
          gcongr
          exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_right (Submodule.norm_subtypeL_le W) (norm_nonneg _))
      _ = 1 := by rw [one_mul, inv_mul_cancel₀ he_pos.ne']
  let c : ℝ := ‖(e : DyadicEll1EllInftySum →L[ℝ] W)‖ *
    ‖(e.symm : W →L[ℝ] DyadicEll1EllInftySum)‖
  have hc_pos : 0 < c := mul_pos he_pos heinv_pos
  have hR_lb : ∀ z : DyadicEll1EllInftySum, ‖z‖ ≤ c * ‖R z‖ := by
    intro z
    have hRz : ‖R z‖ = ‖(e : DyadicEll1EllInftySum →L[ℝ] W)‖⁻¹ * ‖e z‖ := by
      dsimp [R]
      rw [smul_apply, ContinuousLinearMap.comp_apply,
        Submodule.subtypeL_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr he_pos)]
      rfl
    rw [hRz]
    calc ‖z‖ = ‖e.symm (e z)‖ := by rw [e.symm_apply_apply]
      _ ≤ ‖(e.symm : W →L[ℝ] DyadicEll1EllInftySum)‖ * ‖e z‖ :=
          (e.symm : W →L[ℝ] DyadicEll1EllInftySum).le_opNorm _
      _ = c * (‖(e : DyadicEll1EllInftySum →L[ℝ] W)‖⁻¹ * ‖e z‖) := by
          dsimp [c]
          rw [← mul_assoc, mul_right_comm ‖(e : DyadicEll1EllInftySum →L[ℝ] W)‖,
            mul_inv_cancel₀ he_pos.ne', one_mul]
  let ε : ℝ := min 1 ((M - c) / (7 * c))
  have hε : 0 < ε := lt_min zero_lt_one (div_pos (by linarith) (by positivity))
  obtain ⟨S, hS_norm, hST⟩ := exists_dual_rightInverse_dyadicToCantor hε
  obtain ⟨T_tilde, hRT, hT_tilde_norm⟩ :=
    claim2_lindenstrauss_lift X hc_pos hR_lb hε
  let A : StrongDual ℝ X →L[ℝ] StrongDual ℝ C(cantorSet, ℝ) :=
    S.comp (ContinuousLinearMap.precomp ℝ R)
  have hAT : A.comp T_tilde = ContinuousLinearMap.id ℝ (StrongDual ℝ C(cantorSet, ℝ)) := by
    calc A.comp T_tilde
        = S.comp ((ContinuousLinearMap.precomp ℝ R).comp T_tilde) :=
          ContinuousLinearMap.comp_assoc S (ContinuousLinearMap.precomp ℝ R) T_tilde
      _ = S.comp (ContinuousLinearMap.precomp ℝ dyadicToCantorOp) := by rw [hRT]
      _ = ContinuousLinearMap.id ℝ (StrongDual ℝ C(cantorSet, ℝ)) := hST
  have hA_norm : ‖A‖ ≤ (1 + ε) ^ 2 := by
    calc ‖A‖ ≤ ‖S‖ * ‖(ContinuousLinearMap.precomp ℝ R :
          StrongDual ℝ X →L[ℝ] StrongDual ℝ DyadicEll1EllInftySum)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (1 + ε) ^ 2 * 1 :=
          mul_le_mul hS_norm ((opNorm_precomp_le R).trans hR_norm)
            (norm_nonneg _) (by positivity)
      _ = (1 + ε) ^ 2 := mul_one _
  have hε_le1 : ε ≤ 1 := min_le_left 1 ((M - c) / (7 * c))
  have hε_le2 : ε ≤ (M - c) / (7 * c) := min_le_right 1 ((M - c) / (7 * c))
  have hcube : (1 + ε) ^ 3 ≤ 1 + 7 * ε := by
    have h1 : (1 + ε) ^ 3 = 1 + 3 * ε + 3 * ε ^ 2 + ε ^ 3 := by ring
    rw [h1]; nlinarith [sq_nonneg ε]
  have hprod : ‖A‖ * ‖T_tilde‖ ≤ M := by
    calc ‖A‖ * ‖T_tilde‖
        ≤ (1 + ε) ^ 2 * (c * (1 + ε)) :=
          mul_le_mul hA_norm hT_tilde_norm (norm_nonneg _) (by positivity)
      _ = c * (1 + ε) ^ 3 := by ring
      _ ≤ c * (1 + 7 * ε) := mul_le_mul_of_nonneg_left hcube hc_pos.le
      _ = c + (7 * c) * ε := by ring
      _ ≤ c + (7 * c) * ((M - c) / (7 * c)) := by gcongr
      _ = M := by rw [mul_div_cancel₀ _ (by positivity)]; ring
  exact (beta_le_of_factor A T_tilde hAT).trans (ENNReal.ofReal_le_ofReal hprod)

/-- **Step 1 (`main.tex`, lines 238–244 and 332–336)**: for every normed space `X`,
$\beta_{C(\Delta)^*}(X^*) \le \alpha_{(\bigoplus_{n=1}^\infty \ell_\infty^n)_{\ell_1}}(X)$. -/
theorem step1_beta_CCantor_dual_le_alpha (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    beta (StrongDual ℝ C(cantorSet, ℝ)) (StrongDual ℝ X) ≤ alpha Ell1EllInftySum X := by
  refine le_trans ?_ (alpha_dyadic_le_alpha_ell1 X)
  refine le_sInf ?_
  rintro d ⟨W, _, ⟨e₀⟩, rfl⟩
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  have hδ_pos : 0 < (δ : ℝ) := NNReal.coe_pos.mpr hδ
  have hne : Nonempty (DyadicEll1EllInftySum ≃L[ℝ] W) := ⟨e₀⟩
  obtain ⟨bm, hbm⟩ : ∃ bm : ℝ, bm = TauCeti.banachMazurDist ℝ DyadicEll1EllInftySum W := ⟨_, rfl⟩
  have hbm_nonneg : 0 ≤ bm := hbm ▸ TauCeti.banachMazurDist_nonneg
  obtain ⟨e, he_norm⟩ := TauCeti.banachMazurDist_lt_iff.mp
    (hbm ▸ lt_add_of_pos_right bm hδ_pos)
  rw [← hbm] at he_norm
  calc beta (StrongDual ℝ C(cantorSet, ℝ)) (StrongDual ℝ X)
      ≤ ENNReal.ofReal (bm + (δ : ℝ)) := beta_CCantor_dual_le_of_dyadic_equiv e he_norm
    _ = ENNReal.ofReal bm + (δ : ℝ≥0∞) := by
        rw [ENNReal.ofReal_add hbm_nonneg (NNReal.coe_nonneg δ),
          ENNReal.ofReal_coe_nnreal]
    _ = ENNReal.ofReal (TauCeti.banachMazurDist ℝ DyadicEll1EllInftySum W) + (δ : ℝ≥0∞) := by
        rw [← hbm]

/-- Corollary of Step 1 for $C([0,1])^*$:
$\beta_{C([0,1])^*}(X^*) \le \alpha_{(\bigoplus_{n=1}^\infty \ell_\infty^n)_{\ell_1}}(X)$. -/
theorem step1_beta_CUnitInterval_dual_le_alpha (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] :
    beta (StrongDual ℝ C(unitInterval, ℝ)) (StrongDual ℝ X) ≤ alpha Ell1EllInftySum X :=
  (beta_CUnitInterval_dual_le_beta_CCantor_dual X).trans (step1_beta_CCantor_dual_le_alpha X)

/-- Corollary of Step 1 and Step 2 for $L_1([0,1])$:
$\beta_{L_1([0,1])}(X^*) \le \alpha_{(\bigoplus_{n=1}^\infty \ell_\infty^n)_{\ell_1}}(X)$. -/
theorem step1_beta_L1_le_alpha (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    beta L1UnitInterval (StrongDual ℝ X) ≤ alpha Ell1EllInftySum X :=
  (beta_L1_le_beta_CUnitInterval_dual X).trans (step1_beta_CUnitInterval_dual_le_alpha X)

end ClaimTwoAndStepOne

end Papers.arxiv_2108_03057
