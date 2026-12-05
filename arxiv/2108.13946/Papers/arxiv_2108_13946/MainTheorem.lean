module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ved Prakash Gupta, Lav Kumar Singh, "On
   strong Arens irregularity of projective tensor product of Hilbert-Schmidt space",
   arXiv:2108.13946, https://arxiv.org/abs/2108.13946. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
  Authors: Ved Prakash Gupta, Lav Kumar Singh
  Title: On strong Arens irregularity of projective tensor product of Hilbert-Schmidt space
  Source: arXiv:2108.13946 (https://arxiv.org/abs/2108.13946);
    Houston J. Mathematics 48 (2) (2022), 337-351
  Copyright: Copyright (c) 2021-2022 Ved Prakash Gupta, Lav Kumar Singh (retained under CC BY 4.0)
  Source license: Creative Commons Attribution 4.0 International (CC BY 4.0)
    https://creativecommons.org/licenses/by/4.0/
    https://creativecommons.org/licenses/by/4.0/legalcode
    (provided without warranties per Section 5, Disclaimer of Warranties)
  Adaptation notice: This Lean 4 file is an AI-generated formalization adapted from the source.
  Non-endorsement: No endorsement by the original authors or publisher is implied.
-/

public import Papers.arxiv_2108_13946.NonArensRegular

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import TauCeti.Analysis.Normed.Module.TensorProduct.Series
import TauCeti.Analysis.OperatorIdeal.Family.TraceClass

/-!
# Main Results: Annihilating Bidual Functionals and Failure of Strong Arens Irregularity

This module formalizes Section 3.3 (Theorems 3.5, 3.6, Corollary 3.7, Remark 3.8, Theorem 3.9,
and Remark 3.10) of Ved Prakash Gupta and Lav Kumar Singh, *"On strong Arens irregularity of
projective tensor product of Hilbert-Schmidt space"* (`arXiv:2108.13946`, Houston J. Mathematics
48 (2) (2022), 337–351):

- **Theorem 3.5**: For any non-principal ultrafilter $\mathcal U$ on
  $\mathbb N$, $(e_{nn} \otimes e_{nn}) \cdot u \to 0$ for all $u \in A$, hence
  $w^*\text{-}\lim_{\mathcal U} f_{e_{nn} \otimes e_{nn}} = 0$ for all $f \in A^*$,
  $\phi_{\mathcal U} \diamond \psi = 0$ for all $\psi \in A^{**}$, and
  $\mathcal{A}^r_{(A^{**}, \diamond)}(\{\phi_{\mathcal U}\}) = A^{**}$
  (`rightAnnihilator_phiU_arensRightBidual`).
- **Theorem 3.6**: For any non-principal ultrafilter $\mathcal U$ on
  $\mathbb N$, $\lim_{n \to \infty} \psi(f_{e_{nn} \otimes e_{nn}}) = 0$ for all $\psi \in A^{**}$
  and $f \in A^*$, hence $\phi_{\mathcal U} \Box \psi = 0$ and
  $\mathcal{A}^r_{(A^{**}, \Box)}(\{\phi_{\mathcal U}\}) = A^{**}$
  (`rightAnnihilator_phiU_arensLeftBidual`).
- **Corollary 3.7 & Remark 3.8**: Neither $(A^{**}, \Box)$ nor $(A^{**}, \diamond)$ is an
  annihilator Banach algebra (`not_isAnnihilatorBanachAlgebra_arensLeftBidual`,
  `not_isAnnihilatorBanachAlgebra_arensRightBidual`), and both right annihilator ideals of
  $\{\phi_{\mathcal U}\}$ equal $A^{**}$ (`rightAnnihilator_phiU_eq`).
- **Theorem 3.9 & Remark 3.10**: Every $\phi_{\mathcal U}$ (and hence
  $J(A) + \{\phi_{\mathcal U}\}$) lies in both $Z_t^{(l)}(A^{**})$ and $Z_t^{(r)}(A^{**})$,
  whereas $\phi_{\mathcal U} \notin J(A)$. Consequently, $A = S_2(\mathcal H) \otimes^\gamma
  S_2(\mathcal H)$ is neither Arens regular nor left, right, or two-sided strongly Arens
  irregular (`not_isArensRegular_and_not_isStronglyArensIrregular_projectiveHSSquare`).
-/

public section

noncomputable section

open Filter Topology ContinuousLinearMap InnerProductSpace UniformSpace PaperLib
  PaperLib.OperatorIdeal BanachAlgebra NormedSpace
open scoped ENNReal NNReal InnerProductSpace TensorProduct ComplexConjugate lp

namespace Papers.arxiv_2108_13946

section MainTheorem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

attribute [local instance] ContinuousLinearMap.strongDualSeminormedAddCommGroup
  ContinuousLinearMap.strongDualNormedSpace
  ContinuousLinearMap.strongBidualSeminormedAddCommGroup
  ContinuousLinearMap.strongBidualNormedSpace

/-! ### Diagonal Matrix-Unit Convergence Helpers -/

private lemma norm_sq_eq_tsum_matrixUnit (e : HilbertBasis ℕ ℂ H) (w : HSAlgebra H) :
    ‖w‖ ^ 2 = ∑' p : ℕ × ℕ, ‖⟪matrixUnit e p.1 p.2, w⟫_ℂ‖ ^ 2 := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have h1 := lp.norm_rpow_eq_tsum hp ((matrixUnitBasis e).repr w)
  rw [(matrixUnitBasis e).repr.norm_map] at h1
  have h2 : (2 : ℝ≥0∞).toReal = (2 : ℕ) := by norm_num
  simp only [h2, Real.rpow_natCast, (matrixUnitBasis e).repr_apply_apply,
    HilbertSchmidtOp.matrixUnitHilbertBasis_apply] at h1
  exact h1

private lemma summable_norm_sq_matrixUnit (e : HilbertBasis ℕ ℂ H) (w : HSAlgebra H) :
    Summable fun p : ℕ × ℕ ↦ ‖⟪matrixUnit e p.1 p.2, w⟫_ℂ‖ ^ 2 := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have h1 := (lp.memℓp ((matrixUnitBasis e).repr w)).summable hp
  have h2 : (2 : ℝ≥0∞).toReal = (2 : ℕ) := by norm_num
  simpa only [h2, Real.rpow_natCast, (matrixUnitBasis e).repr_apply_apply,
    HilbertSchmidtOp.matrixUnitHilbertBasis_apply] using h1

private lemma tendsto_matrixUnit_diag_mul_zero (e : HilbertBasis ℕ ℂ H) (v : HSAlgebra H) :
    Tendsto (fun n ↦ matrixUnit e n n * v) atTop (𝓝 0) := by
  classical
  have hsq : Tendsto (fun n ↦ ‖matrixUnit e n n * v‖ ^ 2) atTop (𝓝 0) := by
    have heq : (fun n ↦ ‖matrixUnit e n n * v‖ ^ 2) =
        fun n ↦ ∑' j : ℕ, ‖⟪matrixUnit e n j, v⟫_ℂ‖ ^ 2 := by
      ext n
      rw [norm_sq_eq_tsum_matrixUnit e]
      have hterm : ∀ p : ℕ × ℕ,
          ‖⟪matrixUnit e p.1 p.2, matrixUnit e n n * v⟫_ℂ‖ ^ 2 =
            if p.1 = n then ‖⟪matrixUnit e n p.2, v⟫_ℂ‖ ^ 2 else 0 := fun p ↦ by
        rw [HilbertSchmidtOp.inner_mul_right, matrixUnit_star, matrixUnit_mul]
        by_cases h : n = p.1
        · subst h; simp
        · have h' : p.1 ≠ n := Ne.symm h
          simp [h, h']
      simp_rw [hterm]
      have hsum_p : Summable fun p : ℕ × ℕ ↦
          if p.1 = n then ‖⟪matrixUnit e n p.2, v⟫_ℂ‖ ^ 2 else 0 := by
        have hbase := summable_norm_sq_matrixUnit e (matrixUnit e n n * v)
        simpa only [hterm] using hbase
      rw [hsum_p.tsum_prod' (fun b ↦ by
            dsimp only
            exact hsum_p.comp_injective (Prod.mk_right_injective b)),
        tsum_eq_single n]
      · simp
      · intro i hi; simp [hi]
    rw [heq]
    have hsum_n : Summable fun n : ℕ ↦ ∑' j : ℕ, ‖⟪matrixUnit e n j, v⟫_ℂ‖ ^ 2 :=
      (summable_norm_sq_matrixUnit e v).prod
    have h0 := hsum_n.tendsto_cofinite_zero
    rwa [Nat.cofinite_eq_atTop] at h0
  have hnorm : Tendsto (fun n ↦ ‖matrixUnit e n n * v‖) atTop (𝓝 0) := by
    have hs := (Real.continuous_sqrt.tendsto 0).comp hsq
    simp only [Real.sqrt_zero] at hs
    exact hs.congr fun n ↦ Real.sqrt_sq (norm_nonneg _)
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm

private lemma tendsto_mul_matrixUnit_diag_zero (e : HilbertBasis ℕ ℂ H) (v : HSAlgebra H) :
    Tendsto (fun n ↦ v * matrixUnit e n n) atTop (𝓝 0) := by
  have hleft := tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_matrixUnit_diag_mul_zero e (star v))
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (hleft.congr fun n ↦ ?_)
  calc
    ‖matrixUnit e n n * star v‖
        = ‖star (matrixUnit e n n) * star v‖ := by rw [matrixUnit_star]
    _ = ‖star (v * matrixUnit e n n)‖ := by rw [star_mul]
    _ = ‖v * matrixUnit e n n‖ := HilbertSchmidtOp.norm_star _

/-! ### Theorem 3.5: Right Annihilator of $\{\phi_{\mathcal U}\}$ in
$(A^{**}, \diamond)$ -/

/-- **Theorem 3.5, Step 1**: For every $u \in \mathcal{K} \otimes^\gamma
\mathcal{K}$, $(e_{nn} \otimes e_{nn}) \cdot u \to 0$ in norm as $n \to \infty$. -/
theorem tendsto_diagTensor_mul_zero (e : HilbertBasis ℕ ℂ H) (u : ProjectiveHSSquare H) :
    Tendsto (fun n ↦ diagTensor e n * u) atTop (𝓝 0) := by
  obtain ⟨x, y, hu, hxy, -⟩ := TauCeti.CompletedProjectiveTensor.exists_hasSum_tmul_of_norm_lt
    u (lt_add_one ‖u‖)
  have hsum_n (n : ℕ) :
      diagTensor e n * u =
        ∑' r : ℕ, pureTensor (matrixUnit e n n * x r) (matrixUnit e n n * y r) := by
    have hL := hu.map (ContinuousLinearMap.mul ℂ (ProjectiveHSSquare H) (diagTensor e n))
      (ContinuousLinearMap.mul ℂ (ProjectiveHSSquare H) (diagTensor e n)).continuous
    have hL' : HasSum (fun r ↦ pureTensor (matrixUnit e n n * x r) (matrixUnit e n n * y r))
        (diagTensor e n * u) := by
      simpa only [Function.comp_def, ContinuousLinearMap.mul_apply',
        pureTensor_mul_pureTensor] using hL
    exact hL'.tsum_eq.symm
  have hterm_tendsto (r : ℕ) :
      Tendsto (fun n ↦ pureTensor (matrixUnit e n n * x r) (matrixUnit e n n * y r))
        atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hx := tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_matrixUnit_diag_mul_zero e (x r))
    have hy := tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_matrixUnit_diag_mul_zero e (y r))
    simpa [norm_pureTensor] using hx.mul hy
  have hbound : ∀ n r : ℕ,
      ‖pureTensor (matrixUnit e n n * x r) (matrixUnit e n n * y r)‖ ≤ ‖x r‖ * ‖y r‖ := by
    intro n r
    rw [norm_pureTensor]
    calc
      ‖matrixUnit e n n * x r‖ * ‖matrixUnit e n n * y r‖
          ≤ (‖matrixUnit e n n‖ * ‖x r‖) * (‖matrixUnit e n n‖ * ‖y r‖) := by
            gcongr
            · exact HilbertSchmidtOp.norm_mul_le _ _
            · exact HilbertSchmidtOp.norm_mul_le _ _
      _ = ‖x r‖ * ‖y r‖ := by rw [norm_matrixUnit, one_mul, one_mul]
  have hdom := tendsto_tsum_of_dominated_convergence hxy hterm_tendsto
    (Eventually.of_forall hbound)
  rw [tsum_zero] at hdom
  exact hdom.congr fun n ↦ (hsum_n n).symm

/-- **Theorem 3.5, Step 2**: For every $f \in A^*$ and $u \in A$,
$f_{e_{nn} \otimes e_{nn}}(u) \to 0$ as $n \to \infty$ (i.e. $f_{e_{nn} \otimes e_{nn}}
\xrightarrow{w^*} 0$). -/
theorem tendsto_dualRightAction_diagTensor_zero (e : HilbertBasis ℕ ℂ H)
    (f : StrongDual ℂ (ProjectiveHSSquare H)) (u : ProjectiveHSSquare H) :
    Tendsto (fun n ↦ dualRightAction ℂ (ProjectiveHSSquare H) f (diagTensor e n) u)
      atTop (𝓝 0) := by
  have h := (f.continuous.tendsto 0).comp (tendsto_diagTensor_mul_zero e u)
  simpa [Function.comp_def, dualRightAction_apply] using h

/-- **Theorem 3.5, Step 3**: For any non-principal ultrafilter
$\mathcal U$ on $\mathbb N$ and $f \in A^*$,
$w^*\text{-}\lim_{\mathcal U} f_{e_{nn} \otimes e_{nn}} = 0$. -/
theorem limDualRightAction_eq_zero (e : HilbertBasis ℕ ℂ H) (U : Ultrafilter ℕ)
    (hU : ∀ n : ℕ, U ≠ pure n) (f : StrongDual ℂ (ProjectiveHSSquare H)) :
    limDualRightAction e U f = 0 := by
  refine ContinuousLinearMap.ext fun u ↦ ?_
  have hU_top : (U : Filter ℕ) ≤ atTop := (nonprincipal_iff_le_atTop U).mp hU
  have h1 : Tendsto (fun n ↦ dualRightAction ℂ (ProjectiveHSSquare H) f (diagTensor e n) u)
      U (𝓝 (limDualRightAction e U f u)) := by
    have hev := ((WeakDual.eval_continuous u).tendsto
      (StrongDual.toWeakDual (limDualRightAction e U f))).comp
      (tendsto_dualRightAction_diagTensor e U f)
    simpa [Function.comp_def] using hev
  have h2 : Tendsto (fun n ↦ dualRightAction ℂ (ProjectiveHSSquare H) f (diagTensor e n) u)
      U (𝓝 0) :=
    (tendsto_dualRightAction_diagTensor_zero e f u).mono_left hU_top
  exact tendsto_nhds_unique h1 h2

/-- **Theorem 3.5, Step 4**: For any non-principal ultrafilter
$\mathcal U$ on $\mathbb N$ and $\psi \in A^{**}$, $\phi_{\mathcal U} \diamond \psi = 0$. -/
theorem phiU_arensMulRev_eq_zero (e : HilbertBasis ℕ ℂ H) (U : Ultrafilter ℕ)
    (hU : ∀ n : ℕ, U ≠ pure n)
    (ψ : StrongDual ℂ (StrongDual ℂ (ProjectiveHSSquare H))) :
    TauCeti.arensMulRev ℂ (ProjectiveHSSquare H) (phiU e U) ψ = 0 := by
  ext f
  rw [phiU_arensMulRev_apply e U ψ f, limDualRightAction_eq_zero e U hU f, map_zero, zero_apply]

/-- **Theorem 3.5**: For any non-principal ultrafilter $\mathcal U$ on
$\mathbb N$, $\mathcal{A}^r_{(A^{**}, \diamond)}(\{\phi_{\mathcal U}\}) = A^{**}$. -/
theorem rightAnnihilator_phiU_arensRightBidual (e : HilbertBasis ℕ ℂ H) (U : Ultrafilter ℕ)
    (hU : ∀ n : ℕ, U ≠ pure n) :
    rightAnnihilator ℂ
      ({⟨phiU e U⟩} : Set (ArensRightBidual ℂ (ProjectiveHSSquare H))) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro ψ s hs
  rw [Set.mem_singleton_iff] at hs
  subst hs
  apply ArensRightBidual.ext
  rw [ArensRightBidual.toStrongDual_mul, ArensRightBidual.toStrongDual_zero]
  exact phiU_arensMulRev_eq_zero e U hU ψ.toStrongDual

/-! ### Diagonal Basis-Multiplier Operators and Dual Transpose (Theorem 3.6 & Remark 3.10) -/

private lemma memℓp_mul_repr (e : HilbertBasis ℕ ℂ H) (w : ℕ × ℕ → ℂ)
    (hw : ∀ p, ‖w p‖ ≤ 1) (X : HSAlgebra H) :
    Memℓp (fun p : ℕ × ℕ ↦ w p * (matrixUnitBasis e).repr X p) 2 := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [memℓp_gen_iff hp]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun p ↦ ?_)
    ((lp.memℓp ((matrixUnitBasis e).repr X)).summable hp)
  rw [norm_mul]
  have hle : ‖w p‖ * ‖(matrixUnitBasis e).repr X p‖ ≤ ‖(matrixUnitBasis e).repr X p‖ := by
    simpa using mul_le_mul_of_nonneg_right (hw p) (norm_nonneg _)
  exact Real.rpow_le_rpow (by positivity) hle (le_of_lt hp)

private def diagMultiplierFun (e : HilbertBasis ℕ ℂ H) (w : ℕ × ℕ → ℂ)
    (hw : ∀ p, ‖w p‖ ≤ 1) : HSAlgebra H →ₗ[ℂ] HSAlgebra H where
  toFun X := (matrixUnitBasis e).repr.symm
    ⟨fun p ↦ w p * (matrixUnitBasis e).repr X p, memℓp_mul_repr e w hw X⟩
  map_add' X₁ X₂ := by
    rw [← map_add]; congr 1; ext p
    change w p * (matrixUnitBasis e).repr (X₁ + X₂) p =
      w p * (matrixUnitBasis e).repr X₁ p + w p * (matrixUnitBasis e).repr X₂ p
    simp [mul_add]
  map_smul' c X := by
    rw [← map_smul]; congr 1; ext p
    change w p * (matrixUnitBasis e).repr (c • X) p =
      c * (w p * (matrixUnitBasis e).repr X p)
    simp only [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    ring

private lemma norm_diagMultiplierFun_le (e : HilbertBasis ℕ ℂ H) (w : ℕ × ℕ → ℂ)
    (hw : ∀ p, ‖w p‖ ≤ 1) (X : HSAlgebra H) :
    ‖diagMultiplierFun e w hw X‖ ≤ 1 * ‖X‖ := by
  let B := matrixUnitBasis e
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  dsimp only [diagMultiplierFun, LinearMap.coe_mk, AddHom.coe_mk]
  rw [one_mul, B.repr.symm.norm_map, ← B.repr.norm_map,
    ← Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hp,
    lp.norm_rpow_eq_tsum hp, lp.norm_rpow_eq_tsum hp]
  refine ((memℓp_mul_repr e w hw X).summable hp).tsum_le_tsum (fun p ↦ ?_)
    ((lp.memℓp (B.repr X)).summable hp)
  change ‖w p * B.repr X p‖ ^ (2 : ℝ≥0∞).toReal ≤ ‖B.repr X p‖ ^ (2 : ℝ≥0∞).toReal
  rw [norm_mul]
  have hle : ‖w p‖ * ‖B.repr X p‖ ≤ ‖B.repr X p‖ := by
    simpa using mul_le_mul_of_nonneg_right (hw p) (norm_nonneg _)
  exact Real.rpow_le_rpow (by positivity) hle (le_of_lt hp)

private def diagMultiplierOp (e : HilbertBasis ℕ ℂ H) (w : ℕ × ℕ → ℂ)
    (hw : ∀ p, ‖w p‖ ≤ 1) : HSAlgebra H →L[ℂ] HSAlgebra H :=
  LinearMap.mkContinuous (diagMultiplierFun e w hw) 1 (norm_diagMultiplierFun_le e w hw)

private lemma norm_diagMultiplierOp_le (e : HilbertBasis ℕ ℂ H) (w : ℕ × ℕ → ℂ)
    (hw : ∀ p, ‖w p‖ ≤ 1) :
    ‖diagMultiplierOp e w hw‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one (norm_diagMultiplierFun_le e w hw)

private lemma diagMultiplierOp_apply_matrixUnit (e : HilbertBasis ℕ ℂ H) (w : ℕ × ℕ → ℂ)
    (hw : ∀ p, ‖w p‖ ≤ 1) (i j : ℕ) :
    diagMultiplierOp e w hw (matrixUnit e i j) = w (i, j) • matrixUnit e i j := by
  classical
  let B := matrixUnitBasis e
  apply B.repr.injective
  dsimp only [diagMultiplierOp]
  rw [LinearMap.mkContinuous_apply]
  dsimp only [diagMultiplierFun, LinearMap.coe_mk, AddHom.coe_mk, B]
  rw [(matrixUnitBasis e).repr.apply_symm_apply, map_smul]
  ext p
  change w p * (matrixUnitBasis e).repr (matrixUnit e i j) p =
    (w (i, j) • (matrixUnitBasis e).repr (matrixUnit e i j)) p
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  have hrep : B.repr (matrixUnit e i j) p = if p = (i, j) then 1 else 0 := by
    have hr := B.repr_self (i, j)
    have hp := congrArg (fun v : ℓ²(ℕ × ℕ, ℂ) ↦ v p) hr
    simpa [B, HilbertSchmidtOp.matrixUnitHilbertBasis_apply, lp.single_apply, Pi.single_apply,
      eq_comm] using hp
  rw [hrep]
  split_ifs with hp
  · subst hp; ring
  · ring

private def axisWeight (idx : ℕ × ℕ → ℕ) (n : ℕ → ℕ) (α : ℕ → ℂ) (N : ℕ) (p : ℕ × ℕ) : ℂ := by
  classical
  exact if h : ∃ t < N, idx p = n t then α h.choose else 0

private lemma axisWeight_norm_le (idx : ℕ × ℕ → ℕ) (n : ℕ → ℕ) {α : ℕ → ℂ} (hα : ∀ t, ‖α t‖ ≤ 1)
    (N : ℕ) (p : ℕ × ℕ) :
    ‖axisWeight idx n α N p‖ ≤ 1 := by
  classical
  dsimp only [axisWeight]
  split_ifs with h
  · exact hα h.choose
  · norm_num

private lemma axisWeight_eq_of_strictMono (idx : ℕ × ℕ → ℕ) {n : ℕ → ℕ} (hn : StrictMono n)
    (α : ℕ → ℂ) {N t : ℕ} (ht : t < N) {p : ℕ × ℕ} (hp : idx p = n t) :
    axisWeight idx n α N p = α t := by
  classical
  have hex : ∃ s < N, idx p = n s := ⟨t, ht, hp⟩
  dsimp only [axisWeight]
  rw [dite_eq_left hex]
  congr 1
  exact hn.injective (hex.choose_spec.2.symm.trans hp)

private lemma axisWeight_eq_zero (idx : ℕ × ℕ → ℕ) {n : ℕ → ℕ} (α : ℕ → ℂ) (N : ℕ) (p : ℕ × ℕ)
    (hp : ∀ t < N, idx p ≠ n t) :
    axisWeight idx n α N p = 0 := by
  classical
  dsimp only [axisWeight]
  exact dite_eq_right fun ⟨t, ht, heq⟩ ↦ absurd heq (hp t ht)

/-- The diagonal row-multiplier operator $Q_N : \mathcal K \to \mathcal K$ from Theorem 3.6,
multiplying basis vectors $e_{n_t, j}$ ($t < N$) by $\alpha_t$ and annihilating all other rows. -/
def diagRowOperator (e : HilbertBasis ℕ ℂ H) (n : ℕ → ℕ) {α : ℕ → ℂ}
    (hα : ∀ t, ‖α t‖ ≤ 1) (N : ℕ) : HSAlgebra H →L[ℂ] HSAlgebra H :=
  diagMultiplierOp e (axisWeight Prod.fst n α N) (axisWeight_norm_le Prod.fst n hα N)

theorem norm_diagRowOperator_le (e : HilbertBasis ℕ ℂ H) (n : ℕ → ℕ) {α : ℕ → ℂ}
    (hα : ∀ t, ‖α t‖ ≤ 1) (N : ℕ) :
    ‖diagRowOperator e n hα N‖ ≤ 1 :=
  norm_diagMultiplierOp_le e _ _

@[simp]
theorem diagRowOperator_apply_matrixUnit_of_strictMono (e : HilbertBasis ℕ ℂ H)
    {n : ℕ → ℕ} (hn : StrictMono n) {α : ℕ → ℂ} (hα : ∀ t, ‖α t‖ ≤ 1)
    {N t : ℕ} (ht : t < N) (j : ℕ) :
    diagRowOperator e n hα N (matrixUnit e (n t) j) = α t • matrixUnit e (n t) j := by
  rw [diagRowOperator, diagMultiplierOp_apply_matrixUnit,
    axisWeight_eq_of_strictMono Prod.fst hn α ht rfl]

/-- The diagonal column-multiplier operator $R_N : \mathcal K \to \mathcal K$ for Remark 3.10,
multiplying basis vectors $e_{i, n_t}$ ($t < N$) by $\alpha_t$ and annihilating all other columns.
-/
def diagColOperator (e : HilbertBasis ℕ ℂ H) (n : ℕ → ℕ) {α : ℕ → ℂ}
    (hα : ∀ t, ‖α t‖ ≤ 1) (N : ℕ) : HSAlgebra H →L[ℂ] HSAlgebra H :=
  diagMultiplierOp e (axisWeight Prod.snd n α N) (axisWeight_norm_le Prod.snd n hα N)

theorem norm_diagColOperator_le (e : HilbertBasis ℕ ℂ H) (n : ℕ → ℕ) {α : ℕ → ℂ}
    (hα : ∀ t, ‖α t‖ ≤ 1) (N : ℕ) :
    ‖diagColOperator e n hα N‖ ≤ 1 :=
  norm_diagMultiplierOp_le e _ _

private def hilbertDualTransposeFun (Q : HSAlgebra H →L[ℂ] HSAlgebra H) :
    HilbertDual ℂ (HSAlgebra H) →ₗ[ℂ] HilbertDual ℂ (HSAlgebra H) where
  toFun f := (ContinuousLinearMap.HilbertDual.toStrongDualEquiv (𝕜 := ℂ) (H := HSAlgebra H)).symm
    (f.toStrongDual.comp Q)
  map_add' _ _ := by ext x; simp
  map_smul' _ _ := by ext x; simp

private lemma norm_hilbertDualTransposeFun_le (Q : HSAlgebra H →L[ℂ] HSAlgebra H)
    (f : HilbertDual ℂ (HSAlgebra H)) :
    ‖hilbertDualTransposeFun Q f‖ ≤ ‖Q‖ * ‖f‖ := by
  dsimp only [hilbertDualTransposeFun, LinearMap.coe_mk, AddHom.coe_mk]
  rw [ContinuousLinearMap.HilbertDual.toStrongDualEquiv.symm.norm_map]
  calc
    ‖f.toStrongDual.comp Q‖ ≤ ‖f.toStrongDual‖ * ‖Q‖ := opNorm_comp_le _ _
    _ = ‖Q‖ * ‖f‖ := by rw [HilbertDual.norm_eq, mul_comm]

/-- The $\mathbb{C}$-linear dual transpose $Q^* : \mathcal K^* \to \mathcal K^*$ on
`HilbertDual ℂ (HSAlgebra H)`, satisfying `(hilbertDualTranspose Q f).toStrongDual x =
f.toStrongDual (Q x)` and `‖hilbertDualTranspose Q‖ ≤ ‖Q‖`. -/
def hilbertDualTranspose (Q : HSAlgebra H →L[ℂ] HSAlgebra H) :
    HilbertDual ℂ (HSAlgebra H) →L[ℂ] HilbertDual ℂ (HSAlgebra H) :=
  LinearMap.mkContinuous (hilbertDualTransposeFun Q) ‖Q‖ (norm_hilbertDualTransposeFun_le Q)

theorem norm_hilbertDualTranspose_le (Q : HSAlgebra H →L[ℂ] HSAlgebra H) :
    ‖hilbertDualTranspose Q‖ ≤ ‖Q‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg Q) (norm_hilbertDualTransposeFun_le Q)

@[simp]
theorem hilbertDualTranspose_apply_toStrongDual (Q : HSAlgebra H →L[ℂ] HSAlgebra H)
    (f : HilbertDual ℂ (HSAlgebra H)) (x : HSAlgebra H) :
    (hilbertDualTranspose Q f).toStrongDual x = f.toStrongDual (Q x) := by
  simp [hilbertDualTranspose, hilbertDualTransposeFun]

private lemma clm_hilbertDual_ext_of_matrixUnit (e : HilbertBasis ℕ ℂ H)
    {T₁ T₂ : HSAlgebra H →L[ℂ] HilbertDual ℂ (HSAlgebra H)}
    (h : ∀ i j k l : ℕ,
      (T₁ (matrixUnit e k l)).toStrongDual (matrixUnit e i j) =
        (T₂ (matrixUnit e k l)).toStrongDual (matrixUnit e i j)) :
    T₁ = T₂ := by
  have h1 : ∀ p q : ℕ × ℕ,
      (T₁ (matrixUnitBasis e p)).toStrongDual (matrixUnitBasis e q) =
        (T₂ (matrixUnitBasis e p)).toStrongDual (matrixUnitBasis e q) := fun p q ↦ by
    simpa [HilbertSchmidtOp.matrixUnitHilbertBasis_apply] using h q.1 q.2 p.1 p.2
  have h2 : ∀ p : ℕ × ℕ, T₁ (matrixUnitBasis e p) = T₂ (matrixUnitBasis e p) := fun p ↦ by
    apply ContinuousLinearMap.HilbertDual.ext
    refine ContinuousLinearMap.ext fun w ↦ ?_
    have hL := ((matrixUnitBasis e).hasSum_repr w).map
      (T₁ (matrixUnitBasis e p)).toStrongDual.toLinearMap.toAddMonoidHom
      (T₁ (matrixUnitBasis e p)).toStrongDual.continuous
    have hR := ((matrixUnitBasis e).hasSum_repr w).map
      (T₂ (matrixUnitBasis e p)).toStrongDual.toLinearMap.toAddMonoidHom
      (T₂ (matrixUnitBasis e p)).toStrongDual.continuous
    have hterm : ∀ q,
        (T₁ (matrixUnitBasis e p)).toStrongDual ((matrixUnitBasis e).repr w q •
          matrixUnitBasis e q) =
        (T₂ (matrixUnitBasis e p)).toStrongDual ((matrixUnitBasis e).repr w q •
          matrixUnitBasis e q) := fun q ↦ by
      rw [map_smul, h1 p q, ← map_smul]
    exact ((hR.congr_fun hterm).unique hL).symm
  refine ContinuousLinearMap.ext fun z ↦ ?_
  have hL := ((matrixUnitBasis e).hasSum_repr z).map T₁.toLinearMap.toAddMonoidHom T₁.continuous
  have hR := ((matrixUnitBasis e).hasSum_repr z).map T₂.toLinearMap.toAddMonoidHom T₂.continuous
  have hterm : ∀ p, T₁ ((matrixUnitBasis e).repr z p • matrixUnitBasis e p) =
      T₂ ((matrixUnitBasis e).repr z p • matrixUnitBasis e p) := fun p ↦ by
    rw [map_smul, h2 p, ← map_smul]
  exact ((hR.congr_fun hterm).unique hL).symm

private lemma traceClass_norm_comp_comp_le
    (R : HilbertDual ℂ (HSAlgebra H) →L[ℂ] HilbertDual ℂ (HSAlgebra H))
    (S : TraceClassOp ℂ (HSAlgebra H) (HilbertDual ℂ (HSAlgebra H)))
    (T : HSAlgebra H →L[ℂ] HSAlgebra H) :
    ((TauCeti.OperatorIdealFamily.traceClass ℂ).gauge
      (R ∘L S.toContinuousLinearMap ∘L T)).toReal ≤ ‖R‖ * ‖S‖ * ‖T‖ := by
  have hle := (TauCeti.OperatorIdealFamily.traceClass ℂ).gauge_comp_le
    R S.toContinuousLinearMap T
  have hSfin : (TauCeti.OperatorIdealFamily.traceClass ℂ).gauge
      S.toContinuousLinearMap ≠ ∞ := by
    have hlt := TauCeti.OperatorGauge.mem_finiteSubmodule.mp S.mem_finiteSubmodule
    rw [TauCeti.OperatorIdealFamily.operatorGauge_apply] at hlt
    exact ne_of_lt hlt
  have hrhs_ne : ‖R‖ₑ * (TauCeti.OperatorIdealFamily.traceClass ℂ).gauge
      S.toContinuousLinearMap * ‖T‖ₑ ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top eNorm_ne_top hSfin) eNorm_ne_top
  calc
    ((TauCeti.OperatorIdealFamily.traceClass ℂ).gauge
        (R ∘L S.toContinuousLinearMap ∘L T)).toReal
        ≤ (‖R‖ₑ * (TauCeti.OperatorIdealFamily.traceClass ℂ).gauge
            S.toContinuousLinearMap * ‖T‖ₑ).toReal :=
          ENNReal.toReal_mono hrhs_ne hle
    _ = ‖R‖ * ‖S‖ * ‖T‖ := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, toReal_eNorm, toReal_eNorm,
        TauCeti.OperatorGauge.Carrier.norm_def, TauCeti.OperatorIdealFamily.operatorGauge_apply]

private def unitSqrtConj (c : ℕ → ℂ) (t : ℕ) : ℂ :=
  if ‖c t‖ = 1 then Complex.exp (Complex.log (starRingEnd ℂ (c t)) / 2) else 0

private lemma norm_unitSqrtConj_le (c : ℕ → ℂ) (t : ℕ) : ‖unitSqrtConj c t‖ ≤ 1 := by
  dsimp only [unitSqrtConj]
  split_ifs with hc
  · have hne : starRingEnd ℂ (c t) ≠ 0 := by
      intro h0
      have hn : ‖starRingEnd ℂ (c t)‖ = 0 := by rw [h0, norm_zero]
      rw [Complex.norm_conj, hc] at hn
      exact one_ne_zero hn
    have hsq : (Complex.exp (Complex.log (starRingEnd ℂ (c t)) / 2)) ^ 2 =
        starRingEnd ℂ (c t) := by
      rw [← Complex.exp_nat_mul]
      have h2 : (2 : ℕ) * (Complex.log (starRingEnd ℂ (c t)) / 2) =
          Complex.log (starRingEnd ℂ (c t)) := by push_cast; ring
      rw [h2, Complex.exp_log hne]
    have hn2 : ‖Complex.exp (Complex.log (starRingEnd ℂ (c t)) / 2)‖ ^ 2 = 1 := by
      rw [← norm_pow, hsq, Complex.norm_conj, hc]
    nlinarith [norm_nonneg (Complex.exp (Complex.log (starRingEnd ℂ (c t)) / 2))]
  · norm_num

private lemma unitSqrtConj_sq {c : ℕ → ℂ} {t : ℕ} (hc : ‖c t‖ = 1) :
    unitSqrtConj c t ^ 2 = starRingEnd ℂ (c t) := by
  dsimp only [unitSqrtConj]
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h]
  have hne : starRingEnd ℂ (c t) ≠ 0 := by
    intro h0
    have hn : ‖starRingEnd ℂ (c t)‖ = 0 := by rw [h0, norm_zero]
    rw [Complex.norm_conj, hc] at hn
    exact one_ne_zero hn
  rw [← Complex.exp_nat_mul]
  have h2 : (2 : ℕ) * (Complex.log (starRingEnd ℂ (c t)) / 2) =
      Complex.log (starRingEnd ℂ (c t)) := by push_cast; ring
  rw [h2, Complex.exp_log hne]

private def pinchPlus (c : ℕ → ℂ) (N m t : ℕ) : ℂ :=
  unitSqrtConj c t * Complex.exp (2 * Real.pi * Complex.I * (t : ℤ) / N) ^ m

private def pinchMinus (c : ℕ → ℂ) (N m t : ℕ) : ℂ :=
  unitSqrtConj c t * Complex.exp (2 * Real.pi * Complex.I * (-(t : ℤ)) / N) ^ m

private lemma norm_pinchPlus_le (c : ℕ → ℂ) (N m t : ℕ) : ‖pinchPlus c N m t‖ ≤ 1 := by
  dsimp only [pinchPlus]
  rw [norm_mul, norm_pow, Complex.norm_exp]
  have hre : (2 * Real.pi * Complex.I * (t : ℤ) / N).re = 0 := by simp [Complex.div_natCast_re]
  rw [hre, Real.exp_zero, one_pow, mul_one]
  exact norm_unitSqrtConj_le c t

private lemma norm_pinchMinus_le (c : ℕ → ℂ) (N m t : ℕ) : ‖pinchMinus c N m t‖ ≤ 1 := by
  dsimp only [pinchMinus]
  rw [norm_mul, norm_pow, Complex.norm_exp]
  have hre : (2 * Real.pi * Complex.I * (-(t : ℤ)) / N).re = 0 := by
    simp [Complex.div_natCast_re]
  rw [hre, Real.exp_zero, one_pow, mul_one]
  exact norm_unitSqrtConj_le c t

private lemma sum_pinch_prod {c : ℕ → ℂ} {N s t : ℕ} (hs : s < N) (ht : t < N)
    (hc : ∀ r < N, ‖c r‖ = 1) (z : ℂ) :
    (∑ m ∈ Finset.range N, pinchPlus c N m s * (pinchMinus c N m t * z)) =
      if s = t then (N : ℂ) * (starRingEnd ℂ (c t) * z) else 0 := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set r : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((s : ℤ) - (t : ℤ)) / N)
  have hfactor : (∑ m ∈ Finset.range N, pinchPlus c N m s * (pinchMinus c N m t * z)) =
      (unitSqrtConj c s * unitSqrtConj c t * z) * ∑ m ∈ Finset.range N, r ^ m := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp only [pinchPlus, pinchMinus, r]
    have hexp :
        Complex.exp (2 * Real.pi * Complex.I * (s : ℤ) / N) ^ m *
          Complex.exp (2 * Real.pi * Complex.I * (-(t : ℤ)) / N) ^ m =
          Complex.exp (2 * Real.pi * Complex.I * ((s : ℤ) - (t : ℤ)) / N) ^ m := by
      rw [← mul_pow, ← Complex.exp_add]; congr 2; push_cast; ring
    calc
      unitSqrtConj c s * Complex.exp (2 * Real.pi * Complex.I * (s : ℤ) / N) ^ m *
          (unitSqrtConj c t * Complex.exp (2 * Real.pi * Complex.I * (-(t : ℤ)) / N) ^ m * z)
          = unitSqrtConj c s * unitSqrtConj c t * z *
              (Complex.exp (2 * Real.pi * Complex.I * (s : ℤ) / N) ^ m *
                Complex.exp (2 * Real.pi * Complex.I * (-(t : ℤ)) / N) ^ m) := by ring
      _ = unitSqrtConj c s * unitSqrtConj c t * z *
            Complex.exp (2 * Real.pi * Complex.I * ((s : ℤ) - (t : ℤ)) / N) ^ m := by rw [hexp]
  rw [hfactor]
  split_ifs with hst
  · subst hst
    have hr1 : r = 1 := by simp [r]
    have hsq : unitSqrtConj c s * unitSqrtConj c s = starRingEnd ℂ (c s) := by
      rw [← sq]; exact unitSqrtConj_sq (hc s hs)
    simp only [hr1, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, hsq]
    ring
  · have hr_pow : r ^ N = 1 := by
      dsimp only [r]
      rw [← Complex.exp_nat_mul]
      have hexp : (N : ℂ) * (2 * Real.pi * Complex.I * ((s : ℤ) - (t : ℤ)) / N) =
          (((s : ℤ) - (t : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]; field_simp [hN]
      rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
    have hr_ne : r ≠ 1 := by
      intro hr1
      rw [Complex.exp_eq_one_iff] at hr1
      rcases hr1 with ⟨k, hk⟩
      have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hdiv : (((s : ℤ) - (t : ℤ) : ℤ) : ℂ) / (N : ℂ) = (k : ℂ) := by
        apply mul_left_cancel₀ h2pi
        calc
          2 * Real.pi * Complex.I * ((((s : ℤ) - (t : ℤ) : ℤ) : ℂ) / (N : ℂ))
              = 2 * Real.pi * Complex.I * ((s : ℤ) - (t : ℤ)) / N := by
                rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]; ring
          _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
          _ = 2 * Real.pi * Complex.I * (k : ℂ) := by ring
      have hmul : (((s : ℤ) - (t : ℤ) : ℤ) : ℂ) = ((k * (N : ℤ) : ℤ) : ℂ) := by
        rw [Int.cast_mul, Int.cast_natCast, ← hdiv]; field_simp [hN]
      have hint : (s : ℤ) - (t : ℤ) = k * (N : ℤ) := Int.cast_injective hmul
      have hsN : (s : ℤ) < (N : ℤ) := Int.ofNat_lt.mpr hs
      have htN : (t : ℤ) < (N : ℤ) := Int.ofNat_lt.mpr ht
      have hNpos : (0 : ℤ) < (N : ℤ) := by omega
      rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
      · have : k * (N : ℤ) ≤ -1 * (N : ℤ) :=
          mul_le_mul_of_nonneg_right (by omega) (le_of_lt hNpos)
        omega
      · simp at hint; omega
      · have : 1 * (N : ℤ) ≤ k * (N : ℤ) :=
          mul_le_mul_of_nonneg_right (by omega) (le_of_lt hNpos)
        omega
    have hgeom := geom_sum_mul r N
    rw [hr_pow, sub_self] at hgeom
    rw [(mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hr_ne), mul_zero]

private lemma norm_le_of_axis_pinch (e : HilbertBasis ℕ ℂ H) (idx : ℕ × ℕ → ℕ)
    (shift : ℕ → ℕ × ℕ → ℕ × ℕ) (hshift : ∀ r p, idx p = r → shift r p = p)
    {n : ℕ → ℕ} (hn : StrictMono n) {c : ℕ → ℂ} {N : ℕ} (hc : ∀ t < N, ‖c t‖ = 1)
    (S u : ProjectiveHSSquare H)
    (hS : ∀ i j k l : ℕ,
      matrixEntry e S i j k l =
        ∑ t ∈ Finset.range N,
          starRingEnd ℂ (c t) *
            if idx (i, j) = n t ∧ idx (k, l) = n t then
              matrixEntry e u (shift (n t) (i, j)).1 (shift (n t) (i, j)).2
                (shift (n t) (k, l)).1 (shift (n t) (k, l)).2
            else 0) :
    ‖S‖ ≤ ‖u‖ := by
  by_cases hN0 : N = 0
  · subst hN0
    have hS0 : S = 0 := eq_zero_of_forall_matrixEntry_eq_zero e fun i j k l ↦ by
      simp [hS i j k l]
    simp [hS0]
  let U (m : ℕ) := diagMultiplierOp e (axisWeight idx n (pinchPlus c N m) N)
    (axisWeight_norm_le idx n (norm_pinchPlus_le c N m) N)
  let V (m : ℕ) := diagMultiplierOp e (axisWeight idx n (pinchMinus c N m) N)
    (axisWeight_norm_le idx n (norm_pinchMinus_le c N m) N)
  have hop : (N : ℂ) • (theta H S).toContinuousLinearMap =
      ∑ m ∈ Finset.range N,
        (hilbertDualTranspose (V m)) ∘L (theta H u).toContinuousLinearMap ∘L (U m) := by
    refine clm_hilbertDual_ext_of_matrixUnit e fun i j k l ↦ ?_
    have hsum_eval :
        ((∑ m ∈ Finset.range N,
          (hilbertDualTranspose (V m)) ∘L (theta H u).toContinuousLinearMap ∘L (U m))
          (matrixUnit e k l)).toStrongDual (matrixUnit e i j) =
          ∑ m ∈ Finset.range N,
            (((hilbertDualTranspose (V m)) ∘L (theta H u).toContinuousLinearMap ∘L (U m))
              (matrixUnit e k l)).toStrongDual (matrixUnit e i j) := by
      induction Finset.range N using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply,
          ContinuousLinearMap.HilbertDual.toStrongDual_add, add_apply, ih]
    rw [smul_apply, ContinuousLinearMap.HilbertDual.toStrongDual_smul, smul_apply, smul_eq_mul,
      hsum_eval, ← matrixEntry_def, hS i j k l]
    have hRHS_term (m : ℕ) :
        (((hilbertDualTranspose (V m)) ∘L (theta H u).toContinuousLinearMap ∘L (U m))
          (matrixUnit e k l)).toStrongDual (matrixUnit e i j) =
          axisWeight idx n (pinchPlus c N m) N (k, l) *
            (axisWeight idx n (pinchMinus c N m) N (i, j) * matrixEntry e u i j k l) := by
      simp only [comp_apply, hilbertDualTranspose_apply_toStrongDual]
      rw [diagMultiplierOp_apply_matrixUnit, diagMultiplierOp_apply_matrixUnit, map_smul,
        map_smul, ContinuousLinearMap.HilbertDual.toStrongDual_smul, smul_apply,
        smul_eq_mul, smul_eq_mul, ← matrixEntry_def]
      ring
    simp_rw [hRHS_term]
    by_cases hp1 : ∃ t < N, idx (i, j) = n t
    · rcases hp1 with ⟨t, ht, hp1_eq⟩
      by_cases hp2 : ∃ s < N, idx (k, l) = n s
      · rcases hp2 with ⟨s, hs, hp2_eq⟩
        have hsumL : (∑ r ∈ Finset.range N,
            starRingEnd ℂ (c r) *
              if idx (i, j) = n r ∧ idx (k, l) = n r then
                matrixEntry e u (shift (n r) (i, j)).1 (shift (n r) (i, j)).2
                  (shift (n r) (k, l)).1 (shift (n r) (k, l)).2
              else 0) =
            if s = t then starRingEnd ℂ (c t) * matrixEntry e u i j k l else 0 := by
          split_ifs with hst
          · subst hst
            rw [Finset.sum_eq_single s]
            · simp [hp1_eq, hp2_eq, hshift (n s) (i, j) hp1_eq, hshift (n s) (k, l) hp2_eq]
            · intro r _ hrt
              have hnr : n s ≠ n r := fun h ↦ hrt (hn.injective h).symm
              simp [hp1_eq, hnr]
            · intro hnot; exact absurd (Finset.mem_range.mpr ht) hnot
          · refine Finset.sum_eq_zero fun r _ ↦ ?_
            have hnot : ¬ (idx (i, j) = n r ∧ idx (k, l) = n r) := fun ⟨h1, h2⟩ ↦
              hst (hn.injective ((hp2_eq.symm.trans h2).trans (h1.symm.trans hp1_eq)))
            simp [hnot]
        rw [hsumL]
        have hsumR : (∑ m ∈ Finset.range N,
            axisWeight idx n (pinchPlus c N m) N (k, l) *
              (axisWeight idx n (pinchMinus c N m) N (i, j) * matrixEntry e u i j k l)) =
            ∑ m ∈ Finset.range N,
              pinchPlus c N m s * (pinchMinus c N m t * matrixEntry e u i j k l) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [axisWeight_eq_of_strictMono idx hn _ hs hp2_eq,
            axisWeight_eq_of_strictMono idx hn _ ht hp1_eq]
        rw [hsumR, sum_pinch_prod hs ht hc]
        split_ifs <;> ring
      · push Not at hp2
        have hsumL : (∑ r ∈ Finset.range N,
            starRingEnd ℂ (c r) *
              if idx (i, j) = n r ∧ idx (k, l) = n r then
                matrixEntry e u (shift (n r) (i, j)).1 (shift (n r) (i, j)).2
                  (shift (n r) (k, l)).1 (shift (n r) (k, l)).2
              else 0) = 0 := by
          refine Finset.sum_eq_zero fun r hr ↦ ?_
          have hnot : ¬ (idx (i, j) = n r ∧ idx (k, l) = n r) := fun ⟨_, h2⟩ ↦
            hp2 r (Finset.mem_range.mp hr) h2
          simp [hnot]
        rw [hsumL, mul_zero]
        symm
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        rw [axisWeight_eq_zero idx _ N (k, l) hp2, zero_mul]
    · push Not at hp1
      have hsumL : (∑ r ∈ Finset.range N,
          starRingEnd ℂ (c r) *
            if idx (i, j) = n r ∧ idx (k, l) = n r then
              matrixEntry e u (shift (n r) (i, j)).1 (shift (n r) (i, j)).2
                (shift (n r) (k, l)).1 (shift (n r) (k, l)).2
            else 0) = 0 := by
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        have hnot : ¬ (idx (i, j) = n r ∧ idx (k, l) = n r) := fun ⟨h1, _⟩ ↦
          hp1 r (Finset.mem_range.mp hr) h1
        simp [hnot]
      rw [hsumL, mul_zero]
      symm
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      rw [axisWeight_eq_zero idx _ N (i, j) hp1]; simp
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
  let g := (TauCeti.OperatorIdealFamily.traceClass ℂ).gauge
    (E := HSAlgebra H) (F := HilbertDual ℂ (HSAlgebra H))
  have hfin : ∀ m ∈ Finset.range N,
      g ((hilbertDualTranspose (V m)) ∘L (theta H u).toContinuousLinearMap ∘L (U m)) ≠ ∞ := by
    intro m _
    have hle := (TauCeti.OperatorIdealFamily.traceClass ℂ).gauge_comp_le
      (hilbertDualTranspose (V m)) (theta H u).toContinuousLinearMap (U m)
    have hSfin : g (theta H u).toContinuousLinearMap ≠ ∞ := by
      have hlt := TauCeti.OperatorGauge.mem_finiteSubmodule.mp (theta H u).mem_finiteSubmodule
      rw [TauCeti.OperatorIdealFamily.operatorGauge_apply] at hlt
      exact ne_of_lt hlt
    exact ne_top_of_le_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top eNorm_ne_top hSfin) eNorm_ne_top) hle
  have hnorm_sum :
      (g (∑ m ∈ Finset.range N,
        (hilbertDualTranspose (V m)) ∘L (theta H u).toContinuousLinearMap ∘L (U m))).toReal ≤
        (N : ℝ) * ‖u‖ := by
    calc
      (g (∑ m ∈ Finset.range N,
          (hilbertDualTranspose (V m)) ∘L (theta H u).toContinuousLinearMap ∘L (U m))).toReal
          ≤ (∑ m ∈ Finset.range N,
              g ((hilbertDualTranspose (V m)) ∘L
                (theta H u).toContinuousLinearMap ∘L (U m))).toReal :=
            ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hfin)
              ((TauCeti.OperatorIdealFamily.traceClass ℂ).gauge_sum_le (Finset.range N) _)
      _ = ∑ m ∈ Finset.range N,
            (g ((hilbertDualTranspose (V m)) ∘L
              (theta H u).toContinuousLinearMap ∘L (U m))).toReal :=
            ENNReal.toReal_sum hfin
      _ ≤ ∑ _ ∈ Finset.range N, ‖u‖ := by
            refine Finset.sum_le_sum fun m _ ↦ ?_
            calc
              (g ((hilbertDualTranspose (V m)) ∘L
                  (theta H u).toContinuousLinearMap ∘L (U m))).toReal
                  ≤ ‖hilbertDualTranspose (V m)‖ * ‖theta H u‖ * ‖U m‖ :=
                    traceClass_norm_comp_comp_le _ (theta H u) _
              _ ≤ 1 * ‖u‖ * 1 := by
                    rw [(theta H).norm_map u]
                    gcongr
                    · exact (norm_hilbertDualTranspose_le (V m)).trans
                        (norm_diagMultiplierOp_le e _ _)
                    · exact norm_diagMultiplierOp_le e _ _
              _ = ‖u‖ := by ring
      _ = (N : ℝ) * ‖u‖ := by simp [nsmul_eq_mul]
  have hLHS_norm :
      (g ((N : ℂ) • (theta H S).toContinuousLinearMap)).toReal = (N : ℝ) * ‖S‖ := by
    have hsmul : g ((N : ℂ) • (theta H S).toContinuousLinearMap) =
        ‖(N : ℂ)‖ₑ * g (theta H S).toContinuousLinearMap := by
      have hm := ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
        (HSAlgebra H) (HilbertDual ℂ (HSAlgebra H))).map_smul (N : ℂ)
        (theta H S).toContinuousLinearMap
      simpa only [TauCeti.OperatorIdealFamily.operatorGauge_apply] using hm
    rw [hsmul, ENNReal.toReal_mul, toReal_eNorm, Complex.norm_natCast]
    congr 1
    dsimp only [g]
    rw [← TauCeti.OperatorIdealFamily.operatorGauge_apply,
      ← TauCeti.OperatorGauge.Carrier.norm_def]
    exact (theta H).norm_map S
  rw [← hop, hLHS_norm] at hnorm_sum
  exact le_of_mul_le_mul_left hnorm_sum hN_pos

private lemma tendsto_eval_action_diagTensor_zero
    (ψ : StrongDual ℂ (StrongDual ℂ (ProjectiveHSSquare H)))
    (f : StrongDual ℂ (ProjectiveHSSquare H))
    (act : ℕ → StrongDual ℂ (ProjectiveHSSquare H))
    (op : ℕ → ProjectiveHSSquare H → ProjectiveHSSquare H)
    (hact : ∀ m u, act m u = f (op m u))
    (hbound : ∀ {n : ℕ → ℕ} {c : ℕ → ℂ} {N : ℕ},
      StrictMono n → (∀ t < N, ‖c t‖ = 1) → ∀ u, ‖∑ t ∈ Finset.range N, c t • op (n t) u‖ ≤ ‖u‖) :
    Tendsto (fun m ↦ ψ (act m)) atTop (𝓝 0) := by
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  rcases hnot with ⟨ε, hε, hfreq⟩
  choose g hg_ge hg_norm using hfreq
  let n : ℕ → ℕ := Nat.rec (g 0) (fun _ prev ↦ g (prev + 1))
  have hn_succ : ∀ t : ℕ, n t < n (t + 1) := fun t ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (n t)) (hg_ge (n t + 1))
  have hn_mono : StrictMono n := strictMono_nat_of_lt_succ hn_succ
  have hn_eps : ∀ t : ℕ, ε ≤ ‖ψ (act (n t))‖ := fun t ↦ by
    cases t with
    | zero => simpa [n] using hg_norm 0
    | succ t => simpa [n] using hg_norm (n t + 1)
  let z : ℕ → ℂ := fun t ↦ ψ (act (n t))
  let c : ℕ → ℂ := fun t ↦ starRingEnd ℂ (z t) / (‖z t‖ : ℂ)
  have hz_pos : ∀ t : ℕ, 0 < ‖z t‖ := fun t ↦ lt_of_lt_of_le hε (hn_eps t)
  have hc_norm : ∀ t : ℕ, ‖c t‖ = 1 := fun t ↦ by
    dsimp only [c]
    rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (ne_of_gt (hz_pos t))]
  have hc_mul : ∀ t : ℕ, c t * z t = (‖z t‖ : ℂ) := fun t ↦ by
    dsimp only [c]
    have hne : (‖z t‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (hz_pos t))
    calc
      starRingEnd ℂ (z t) / (‖z t‖ : ℂ) * z t
          = (starRingEnd ℂ (z t) * z t) / (‖z t‖ : ℂ) := div_mul_eq_mul_div _ _ _
      _ = ((‖z t‖ : ℂ) * (‖z t‖ : ℂ)) / (‖z t‖ : ℂ) := by
          rw [Complex.conj_mul', sq]
      _ = (‖z t‖ : ℂ) := mul_div_cancel_right₀ (‖z t‖ : ℂ) hne
  let h : ℕ → StrongDual ℂ (ProjectiveHSSquare H) :=
    fun N ↦ ∑ t ∈ Finset.range N, c t • act (n t)
  have hh_norm : ∀ N : ℕ, ‖h N‖ ≤ ‖f‖ := fun N ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun u ↦ ?_
    have heval : h N u = f (∑ t ∈ Finset.range N, c t • op (n t) u) := by
      dsimp only [h]
      induction Finset.range N using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, smul_apply, hact, smul_eq_mul,
          map_add, map_smul, smul_eq_mul, ih]
    rw [heval]
    calc
      ‖f (∑ t ∈ Finset.range N, c t • op (n t) u)‖
          ≤ ‖f‖ * ‖∑ t ∈ Finset.range N, c t • op (n t) u‖ := f.le_opNorm _
      _ ≤ ‖f‖ * ‖u‖ := by gcongr; exact hbound hn_mono (fun t _ ↦ hc_norm t) u
  obtain ⟨N, hN⟩ := exists_nat_gt ((‖ψ‖ * ‖f‖) / ε)
  have hψh : ψ (h N) = ((∑ t ∈ Finset.range N, ‖z t‖ : ℝ) : ℂ) := by
    dsimp only [h]
    induction Finset.range N using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, map_add, map_smul, smul_eq_mul,
        hc_mul a, ih, Complex.ofReal_add]
  have hlower : (N : ℝ) * ε ≤ ‖ψ (h N)‖ := by
    rw [hψh, Complex.norm_real, Real.norm_of_nonneg
      (Finset.sum_nonneg fun t _ ↦ norm_nonneg (z t))]
    calc
      (N : ℝ) * ε = ∑ _ ∈ Finset.range N, ε := by simp [nsmul_eq_mul]
      _ ≤ ∑ t ∈ Finset.range N, ‖z t‖ := Finset.sum_le_sum fun t _ ↦ hn_eps t
  have hupper : ‖ψ (h N)‖ ≤ ‖ψ‖ * ‖f‖ := by
    calc
      ‖ψ (h N)‖ ≤ ‖ψ‖ * ‖h N‖ := ψ.le_opNorm _
      _ ≤ ‖ψ‖ * ‖f‖ := by gcongr; exact hh_norm N
  have hlt : ‖ψ‖ * ‖f‖ < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
  linarith

/-! ### Theorem 3.6: Right Annihilator of $\{\phi_{\mathcal U}\}$ in
$(A^{**}, \Box)$ -/

/-- **Theorem 3.6, Step 1**: For every $\psi \in A^{**}$ and $f \in A^*$,
$\lim_{n \to \infty} \psi(f_{e_{nn} \otimes e_{nn}}) = 0$. -/
theorem tendsto_eval_dualRightAction_diagTensor_zero (e : HilbertBasis ℕ ℂ H)
    (ψ : StrongDual ℂ (StrongDual ℂ (ProjectiveHSSquare H)))
    (f : StrongDual ℂ (ProjectiveHSSquare H)) :
    Tendsto (fun n ↦ ψ (dualRightAction ℂ (ProjectiveHSSquare H) f (diagTensor e n)))
      atTop (𝓝 0) :=
  tendsto_eval_action_diagTensor_zero ψ f
    (fun n ↦ dualRightAction ℂ (ProjectiveHSSquare H) f (diagTensor e n))
    (fun n u ↦ diagTensor e n * u)
    (fun n u ↦ dualRightAction_apply f (diagTensor e n) u)
    (fun hn hc u ↦ by
      refine norm_le_of_axis_pinch e Prod.fst (fun r p ↦ (r, p.2))
        (fun r p hp ↦ by ext <;> simp [hp]) hn hc _ u fun i j k l ↦ ?_
      induction Finset.range _ using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, matrixEntry_add, matrixEntry_smul,
          matrixEntry_left_mul_matrixUnit, ih])

/-- **Theorem 3.6, Step 2**: For any non-principal ultrafilter
$\mathcal U$ on $\mathbb N$ and $\psi \in A^{**}$, $\phi_{\mathcal U} \Box \psi = 0$. -/
theorem phiU_arensMul_eq_zero (e : HilbertBasis ℕ ℂ H) (U : Ultrafilter ℕ)
    (hU : ∀ n : ℕ, U ≠ pure n)
    (ψ : StrongDual ℂ (StrongDual ℂ (ProjectiveHSSquare H))) :
    TauCeti.arensMul ℂ (ProjectiveHSSquare H) (phiU e U) ψ = 0 := by
  ext f
  have hU_top : (U : Filter ℕ) ≤ atTop := (nonprincipal_iff_le_atTop U).mp hU
  have h1 := tendsto_eval_phiU_arensMul e U ψ f
  have h2 := (tendsto_eval_dualRightAction_diagTensor_zero e ψ f).mono_left hU_top
  rw [zero_apply]
  exact tendsto_nhds_unique h1 h2

/-- **Theorem 3.6**: For any non-principal ultrafilter $\mathcal U$ on
$\mathbb N$, $\mathcal{A}^r_{(A^{**}, \Box)}(\{\phi_{\mathcal U}\}) = A^{**}$. -/
theorem rightAnnihilator_phiU_arensLeftBidual (e : HilbertBasis ℕ ℂ H) (U : Ultrafilter ℕ)
    (hU : ∀ n : ℕ, U ≠ pure n) :
    rightAnnihilator ℂ
      ({⟨phiU e U⟩} : Set (ArensLeftBidual ℂ (ProjectiveHSSquare H))) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro ψ s hs
  rw [Set.mem_singleton_iff] at hs
  subst hs
  apply ArensLeftBidual.ext
  rw [ArensLeftBidual.toStrongDual_mul, ArensLeftBidual.toStrongDual_zero]
  exact phiU_arensMul_eq_zero e U hU ψ.toStrongDual

/-! ### Corollary 3.7 and Remark 3.8 -/

/-- **Corollary 3.7 (first product)**: $(A^{**}, \Box)$ is not an annihilator Banach algebra. -/
theorem not_isAnnihilatorBanachAlgebra_arensLeftBidual (e : HilbertBasis ℕ ℂ H) :
    ¬ IsAnnihilatorBanachAlgebra ℂ (ArensLeftBidual ℂ (ProjectiveHSSquare H)) := by
  let U : Ultrafilter ℕ := hyperfilter ℕ
  have hU : ∀ n : ℕ, U ≠ pure n := (nonprincipal_iff_le_atTop U).mpr Nat.hyperfilter_le_atTop
  refine not_isAnnihilatorBanachAlgebra_of_exists_left_annihilator
    ⟨⟨phiU e U⟩, ?_, rightAnnihilator_phiU_arensLeftBidual e U hU⟩
  intro h0
  exact phiU_ne_zero e U (congrArg ArensLeftBidual.toStrongDual h0)

/-- **Corollary 3.7 (second product)**: $(A^{**}, \diamond)$ is not an annihilator Banach algebra.
-/
theorem not_isAnnihilatorBanachAlgebra_arensRightBidual (e : HilbertBasis ℕ ℂ H) :
    ¬ IsAnnihilatorBanachAlgebra ℂ (ArensRightBidual ℂ (ProjectiveHSSquare H)) := by
  let U : Ultrafilter ℕ := hyperfilter ℕ
  have hU : ∀ n : ℕ, U ≠ pure n := (nonprincipal_iff_le_atTop U).mpr Nat.hyperfilter_le_atTop
  refine not_isAnnihilatorBanachAlgebra_of_exists_left_annihilator
    ⟨⟨phiU e U⟩, ?_, rightAnnihilator_phiU_arensRightBidual e U hU⟩
  intro h0
  exact phiU_ne_zero e U (congrArg ArensRightBidual.toStrongDual h0)

/-- **Remark 3.8**: For any non-principal ultrafilter $\mathcal U$ on $\mathbb N$,
$\mathcal{A}^r_{(A^{**}, \diamond)}(\{\phi_{\mathcal U}\}) = A^{**} =
\mathcal{A}^r_{(A^{**}, \Box)}(\{\phi_{\mathcal U}\})$. -/
theorem rightAnnihilator_phiU_eq (e : HilbertBasis ℕ ℂ H) (U : Ultrafilter ℕ)
    (hU : ∀ n : ℕ, U ≠ pure n) :
    rightAnnihilator ℂ
        ({⟨phiU e U⟩} : Set (ArensRightBidual ℂ (ProjectiveHSSquare H))) = ⊤ ∧
      rightAnnihilator ℂ
        ({⟨phiU e U⟩} : Set (ArensLeftBidual ℂ (ProjectiveHSSquare H))) = ⊤ :=
  ⟨rightAnnihilator_phiU_arensRightBidual e U hU, rightAnnihilator_phiU_arensLeftBidual e U hU⟩

/-! ### Theorem 3.9 and Remark 3.10 -/

/-- **Theorem 3.9, Step 1**: Every $\phi_{\mathcal U}$ (for
$\mathcal U$ non-principal) belongs to the left topological center $Z_t^{(l)}(A^{**})$. -/
theorem phiU_mem_leftTopologicalCenter (e : HilbertBasis ℕ ℂ H) (U : Ultrafilter ℕ)
    (hU : ∀ n : ℕ, U ≠ pure n) :
    phiU e U ∈ leftTopologicalCenter ℂ (ProjectiveHSSquare H) := by
  rw [mem_leftTopologicalCenter_iff]
  intro ψ
  rw [phiU_arensMul_eq_zero e U hU ψ, phiU_arensMulRev_eq_zero e U hU ψ]

/-- **Theorem 3.9, Step 2**: $J(A) + \{\phi_{\mathcal U} :
\mathcal U \text{ non-principal}\} \subseteq Z_t^{(l)}(A^{**})$. -/
theorem add_phiU_mem_leftTopologicalCenter (e : HilbertBasis ℕ ℂ H)
    (a : ProjectiveHSSquare H) (U : Ultrafilter ℕ) (hU : ∀ n : ℕ, U ≠ pure n) :
    inclusionInDoubleDual ℂ (ProjectiveHSSquare H) a + phiU e U ∈
      leftTopologicalCenter ℂ (ProjectiveHSSquare H) :=
  (leftTopologicalCenter ℂ (ProjectiveHSSquare H)).add_mem
    (inclusionInDoubleDual_mem_leftTopologicalCenter a)
    (phiU_mem_leftTopologicalCenter e U hU)

/-- **Theorem 3.9, Step 3**: $A = S_2(\mathcal H) \otimes^\gamma
S_2(\mathcal H)$ is not left strongly Arens irregular. -/
theorem not_isLeftStronglyArensIrregular_projectiveHSSquare (e : HilbertBasis ℕ ℂ H) :
    ¬ IsLeftStronglyArensIrregular ℂ (ProjectiveHSSquare H) := by
  let U : Ultrafilter ℕ := hyperfilter ℕ
  have hU : ∀ n : ℕ, U ≠ pure n := (nonprincipal_iff_le_atTop U).mpr Nat.hyperfilter_le_atTop
  exact not_isLeftStronglyArensIrregular_of_exists
    ⟨phiU e U, phiU_mem_leftTopologicalCenter e U hU, phiU_notMem_range_inclusion e U hU⟩

/-- **Remark 3.10 (right-sided Step 1)**: $u \cdot (e_{nn} \otimes e_{nn}) \to 0$ in norm as
$n \to \infty$ for all $u \in A$. -/
theorem tendsto_mul_diagTensor_zero (e : HilbertBasis ℕ ℂ H) (u : ProjectiveHSSquare H) :
    Tendsto (fun n ↦ u * diagTensor e n) atTop (𝓝 0) := by
  obtain ⟨x, y, hu, hxy, -⟩ := TauCeti.CompletedProjectiveTensor.exists_hasSum_tmul_of_norm_lt
    u (lt_add_one ‖u‖)
  have hsum_n (n : ℕ) :
      u * diagTensor e n =
        ∑' r : ℕ, pureTensor (x r * matrixUnit e n n) (y r * matrixUnit e n n) := by
    have hR := hu.map ((ContinuousLinearMap.mul ℂ (ProjectiveHSSquare H)).flip (diagTensor e n))
      ((ContinuousLinearMap.mul ℂ (ProjectiveHSSquare H)).flip (diagTensor e n)).continuous
    have hR' : HasSum (fun r ↦ pureTensor (x r * matrixUnit e n n) (y r * matrixUnit e n n))
        (u * diagTensor e n) := by
      simpa only [Function.comp_def, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.mul_apply', pureTensor_mul_pureTensor] using hR
    exact hR'.tsum_eq.symm
  have hterm_tendsto (r : ℕ) :
      Tendsto (fun n ↦ pureTensor (x r * matrixUnit e n n) (y r * matrixUnit e n n))
        atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hx := tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_mul_matrixUnit_diag_zero e (x r))
    have hy := tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_mul_matrixUnit_diag_zero e (y r))
    simpa [norm_pureTensor] using hx.mul hy
  have hbound : ∀ n r : ℕ,
      ‖pureTensor (x r * matrixUnit e n n) (y r * matrixUnit e n n)‖ ≤ ‖x r‖ * ‖y r‖ := by
    intro n r
    rw [norm_pureTensor]
    calc
      ‖x r * matrixUnit e n n‖ * ‖y r * matrixUnit e n n‖
          ≤ (‖x r‖ * ‖matrixUnit e n n‖) * (‖y r‖ * ‖matrixUnit e n n‖) := by
            gcongr
            · exact HilbertSchmidtOp.norm_mul_le _ _
            · exact HilbertSchmidtOp.norm_mul_le _ _
      _ = ‖x r‖ * ‖y r‖ := by rw [norm_matrixUnit, mul_one, mul_one]
  have hdom := tendsto_tsum_of_dominated_convergence hxy hterm_tendsto
    (Eventually.of_forall hbound)
  rw [tsum_zero] at hdom
  exact hdom.congr fun n ↦ (hsum_n n).symm

/-- **Remark 3.10 (right-sided Step 2)**: $w^*\text{-}\lim_{\mathcal U} {}_{e_{nn} \otimes e_{nn}} f
= 0$ for every non-principal ultrafilter $\mathcal U$ and $f \in A^*$. -/
theorem limDualLeftAction_eq_zero (e : HilbertBasis ℕ ℂ H) (U : Ultrafilter ℕ)
    (hU : ∀ n : ℕ, U ≠ pure n) (f : StrongDual ℂ (ProjectiveHSSquare H)) :
    limDualLeftAction e U f = 0 := by
  refine ContinuousLinearMap.ext fun u ↦ ?_
  have hU_top : (U : Filter ℕ) ≤ atTop := (nonprincipal_iff_le_atTop U).mp hU
  have h1 : Tendsto (fun n ↦ dualLeftAction ℂ (ProjectiveHSSquare H) (diagTensor e n) f u)
      U (𝓝 (limDualLeftAction e U f u)) := by
    have hev := ((WeakDual.eval_continuous u).tendsto
      (StrongDual.toWeakDual (limDualLeftAction e U f))).comp
      (tendsto_dualLeftAction_diagTensor e U f)
    simpa [Function.comp_def] using hev
  have h2 : Tendsto (fun n ↦ dualLeftAction ℂ (ProjectiveHSSquare H) (diagTensor e n) f u)
      U (𝓝 0) := by
    have hf := (f.continuous.tendsto 0).comp (tendsto_mul_diagTensor_zero e u)
    have hf' : Tendsto (fun n ↦ dualLeftAction ℂ (ProjectiveHSSquare H) (diagTensor e n) f u)
        atTop (𝓝 0) := by
      simpa [Function.comp_def, dualLeftAction_apply] using hf
    exact hf'.mono_left hU_top
  exact tendsto_nhds_unique h1 h2

/-- **Remark 3.10 (right-sided Step 3)**: $\psi \Box \phi_{\mathcal U} = 0$ for every
non-principal ultrafilter $\mathcal U$ and $\psi \in A^{**}$. -/
theorem arensMul_phiU_eq_zero (e : HilbertBasis ℕ ℂ H) (U : Ultrafilter ℕ)
    (hU : ∀ n : ℕ, U ≠ pure n)
    (ψ : StrongDual ℂ (StrongDual ℂ (ProjectiveHSSquare H))) :
    TauCeti.arensMul ℂ (ProjectiveHSSquare H) ψ (phiU e U) = 0 := by
  ext f
  rw [arensMul_phiU_apply e U ψ f, limDualLeftAction_eq_zero e U hU f, map_zero, zero_apply]

/-- **Remark 3.10 (right-sided Step 4)**:
$\mathcal{A}^l_{(A^{**}, \Box)}(\{\phi_{\mathcal U}\}) = A^{**}$. -/
theorem leftAnnihilator_phiU_arensLeftBidual (e : HilbertBasis ℕ ℂ H) (U : Ultrafilter ℕ)
    (hU : ∀ n : ℕ, U ≠ pure n) :
    leftAnnihilator ℂ
      ({⟨phiU e U⟩} : Set (ArensLeftBidual ℂ (ProjectiveHSSquare H))) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro ψ s hs
  rw [Set.mem_singleton_iff] at hs
  subst hs
  apply ArensLeftBidual.ext
  rw [ArensLeftBidual.toStrongDual_mul, ArensLeftBidual.toStrongDual_zero]
  exact arensMul_phiU_eq_zero e U hU ψ.toStrongDual

/-- **Remark 3.10 (right-sided Step 5)**: For every $\psi \in A^{**}$ and $f \in A^*$,
$\lim_{n \to \infty} \psi({}_{e_{nn} \otimes e_{nn}} f) = 0$. -/
theorem tendsto_eval_dualLeftAction_diagTensor_zero (e : HilbertBasis ℕ ℂ H)
    (ψ : StrongDual ℂ (StrongDual ℂ (ProjectiveHSSquare H)))
    (f : StrongDual ℂ (ProjectiveHSSquare H)) :
    Tendsto (fun n ↦ ψ (dualLeftAction ℂ (ProjectiveHSSquare H) (diagTensor e n) f))
      atTop (𝓝 0) :=
  tendsto_eval_action_diagTensor_zero ψ f
    (fun n ↦ dualLeftAction ℂ (ProjectiveHSSquare H) (diagTensor e n) f)
    (fun n u ↦ u * diagTensor e n)
    (fun n u ↦ dualLeftAction_apply (diagTensor e n) f u)
    (fun hn hc u ↦ by
      refine norm_le_of_axis_pinch e Prod.snd (fun r p ↦ (p.1, r))
        (fun r p hp ↦ by ext <;> simp [hp]) hn hc _ u fun i j k l ↦ ?_
      induction Finset.range _ using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, matrixEntry_add, matrixEntry_smul,
          matrixEntry_right_mul_matrixUnit, ih])

/-- **Remark 3.10 (right-sided Step 6)**: $\psi \diamond \phi_{\mathcal U} = 0$ for every
non-principal ultrafilter $\mathcal U$ and $\psi \in A^{**}$. -/
theorem arensMulRev_phiU_eq_zero (e : HilbertBasis ℕ ℂ H) (U : Ultrafilter ℕ)
    (hU : ∀ n : ℕ, U ≠ pure n)
    (ψ : StrongDual ℂ (StrongDual ℂ (ProjectiveHSSquare H))) :
    TauCeti.arensMulRev ℂ (ProjectiveHSSquare H) ψ (phiU e U) = 0 := by
  ext f
  have hU_top : (U : Filter ℕ) ≤ atTop := (nonprincipal_iff_le_atTop U).mp hU
  have h1 := tendsto_eval_arensMulRev_phiU e U ψ f
  have h2 := (tendsto_eval_dualLeftAction_diagTensor_zero e ψ f).mono_left hU_top
  rw [zero_apply]
  exact tendsto_nhds_unique h1 h2

/-- **Remark 3.10 (right-sided Step 7)**:
$\mathcal{A}^l_{(A^{**}, \diamond)}(\{\phi_{\mathcal U}\}) = A^{**}$. -/
theorem leftAnnihilator_phiU_arensRightBidual (e : HilbertBasis ℕ ℂ H) (U : Ultrafilter ℕ)
    (hU : ∀ n : ℕ, U ≠ pure n) :
    leftAnnihilator ℂ
      ({⟨phiU e U⟩} : Set (ArensRightBidual ℂ (ProjectiveHSSquare H))) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro ψ s hs
  rw [Set.mem_singleton_iff] at hs
  subst hs
  apply ArensRightBidual.ext
  rw [ArensRightBidual.toStrongDual_mul, ArensRightBidual.toStrongDual_zero]
  exact arensMulRev_phiU_eq_zero e U hU ψ.toStrongDual

/-- **Remark 3.10 (right-sided Step 8)**: Every $\phi_{\mathcal U}$ (for $\mathcal U$
non-principal) belongs to the right topological center $Z_t^{(r)}(A^{**})$. -/
theorem phiU_mem_rightTopologicalCenter (e : HilbertBasis ℕ ℂ H) (U : Ultrafilter ℕ)
    (hU : ∀ n : ℕ, U ≠ pure n) :
    phiU e U ∈ rightTopologicalCenter ℂ (ProjectiveHSSquare H) := by
  rw [mem_rightTopologicalCenter_iff]
  intro ψ
  rw [arensMul_phiU_eq_zero e U hU ψ, arensMulRev_phiU_eq_zero e U hU ψ]

/-- **Remark 3.10 (right-sided Step 9)**: $J(A) + \{\phi_{\mathcal U} :
\mathcal U \text{ non-principal}\} \subseteq Z_t^{(r)}(A^{**})$. -/
theorem add_phiU_mem_rightTopologicalCenter (e : HilbertBasis ℕ ℂ H)
    (a : ProjectiveHSSquare H) (U : Ultrafilter ℕ) (hU : ∀ n : ℕ, U ≠ pure n) :
    inclusionInDoubleDual ℂ (ProjectiveHSSquare H) a + phiU e U ∈
      rightTopologicalCenter ℂ (ProjectiveHSSquare H) :=
  (rightTopologicalCenter ℂ (ProjectiveHSSquare H)).add_mem
    (inclusionInDoubleDual_mem_rightTopologicalCenter a)
    (phiU_mem_rightTopologicalCenter e U hU)

/-- **Remark 3.10 (right-sided Step 10)**: $A = S_2(\mathcal H) \otimes^\gamma
S_2(\mathcal H)$ is not right strongly Arens irregular. -/
theorem not_isRightStronglyArensIrregular_projectiveHSSquare (e : HilbertBasis ℕ ℂ H) :
    ¬ IsRightStronglyArensIrregular ℂ (ProjectiveHSSquare H) := by
  let U : Ultrafilter ℕ := hyperfilter ℕ
  have hU : ∀ n : ℕ, U ≠ pure n := (nonprincipal_iff_le_atTop U).mpr Nat.hyperfilter_le_atTop
  exact not_isRightStronglyArensIrregular_of_exists
    ⟨phiU e U, phiU_mem_rightTopologicalCenter e U hU, phiU_notMem_range_inclusion e U hU⟩

/-- **Theorem 3.9 & Remark 3.10 (Headline Result)**: For any
separable infinite-dimensional complex Hilbert space $\mathcal H$ with orthonormal basis
`e : HilbertBasis ℕ ℂ H`, the projective tensor square Banach algebra
$A = S_2(\mathcal H) \otimes^\gamma S_2(\mathcal H)$ is neither Arens regular nor left, right,
or two-sided strongly Arens irregular. -/
theorem not_isArensRegular_and_not_isStronglyArensIrregular_projectiveHSSquare
    (e : HilbertBasis ℕ ℂ H) :
    ¬ IsArensRegular ℂ (ProjectiveHSSquare H) ∧
      ¬ IsLeftStronglyArensIrregular ℂ (ProjectiveHSSquare H) ∧
      ¬ IsRightStronglyArensIrregular ℂ (ProjectiveHSSquare H) ∧
      ¬ IsStronglyArensIrregular ℂ (ProjectiveHSSquare H) := by
  refine ⟨not_isArensRegular_projectiveHSSquare e,
    not_isLeftStronglyArensIrregular_projectiveHSSquare e,
    not_isRightStronglyArensIrregular_projectiveHSSquare e, ?_⟩
  intro hSAI
  rw [isStronglyArensIrregular_iff] at hSAI
  exact not_isLeftStronglyArensIrregular_projectiveHSSquare e hSAI.1

end MainTheorem

end Papers.arxiv_2108_13946
