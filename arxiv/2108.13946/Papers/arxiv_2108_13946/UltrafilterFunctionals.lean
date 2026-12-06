module

/-
Source paper attribution (adapted work):
  Authors: Ved Prakash Gupta, Lav Kumar Singh
  Title: On strong Arens irregularity of projective tensor product of Hilbert-Schmidt space
  Source: arXiv:2108.13946v2 (https://arxiv.org/abs/2108.13946v2);
    Houston J. Mathematics 48 (2) (2022), 337-351
  Copyright: Copyright (c) 2021-2022 Ved Prakash Gupta, Lav Kumar Singh (retained under CC BY 4.0)
  Source license: Creative Commons Attribution 4.0 International (CC BY 4.0)
    https://creativecommons.org/licenses/by/4.0/
    https://creativecommons.org/licenses/by/4.0/legalcode
    (provided without warranties per Section 5, Disclaimer of Warranties)
  Adaptation notice: This Lean 4 file is an AI-generated formalization adapted from the source.
  Non-endorsement: No endorsement by the original authors or publisher is implied.
  See README.md.
-/

public import Papers.arxiv_2108_13946.Defs
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import TauCeti.Analysis.OperatorIdeal.Family.Schatten

import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Topology.Compactness.Compact
import TauCeti.Analysis.Normed.Module.TensorProduct.Series

/-!
# Schatten Preliminaries and Ultrafilter-Induced Bidual Functionals

This module formalizes:
- **Proposition 2.1**: two-sided Schatten ideal inequality
  `‖R ∘L S ∘L T‖_p ≤ ‖R‖ * ‖S‖_p * ‖T‖` (`schatten_norm_comp_comp_le`),
- **Remark 2.2**: singular-value formula for the Schatten $p$-norm
  (`schatten_gauge_eq_tsum_singularValue`), Banach $*$-algebra structure on $S_2(H)$, and Hilbert
  space inner product on $S_2(H)$,
- **Lemma 2.3**: non-principal ultrafilters contain the cofinite
  filter (`nonprincipal_ultrafilter_le_cofinite`), uniqueness of limits in Hausdorff spaces
  (`ultrafilter_tendsto_unique`), and existence/uniqueness of limits in compact Hausdorff spaces
  (`ultrafilter_exists_unique_tendsto_of_compact`),
- **Proposition 3.4**: for any non-principal ultrafilter `U : Ultrafilter ℕ`
  (i.e. `↑U ≤ cofinite`),
  1. the weak*-limit `phiU e U ∈ A**` of `J (e_{nn} ⊗ e_{nn})` along `U` exists uniquely, lies in
     the closed unit ball of `A**`, satisfies `phiU e U ≠ 0`, `phiU e U ∉ range J`, and
     `phiU e U f = lim_U f (e_{nn} ⊗ e_{nn})`,
  2. for every `f ∈ A*`, the sequence `n ↦ dualRightAction ℂ A f (e_{nn} ⊗ e_{nn})` converges
     weak* along `U` to a unique element `limDualRightAction e U f` in the weak*-compact closed
     ball `{g : A* | ‖g‖ ≤ ‖f‖}`, and
  3. Equation (3.2):
     `(phiU e U ◇ ψ) f = ψ (limDualRightAction e U f)` and
     `Tendsto (fun n ↦ ψ (dualRightAction ℂ A f (e_{nn} ⊗ e_{nn}))) U (𝓝 ((phiU e U □ ψ) f))`.
- **Right-sided counterpart (Remark 3.10)**: for every `f ∈ A*`,
  `n ↦ dualLeftAction ℂ A (e_{nn} ⊗ e_{nn}) f` converges weak* along `U` to
  `limDualLeftAction e U f`, with
  `(ψ □ phiU e U) f = ψ (limDualLeftAction e U f)` and
  `Tendsto (fun n ↦ ψ (dualLeftAction ℂ A (e_{nn} ⊗ e_{nn}) f)) U (𝓝 ((ψ ◇ phiU e U) f))`.
-/

public section

noncomputable section

open Filter Topology ContinuousLinearMap InnerProductSpace UniformSpace PaperLib
  PaperLib.OperatorIdeal BanachAlgebra NormedSpace
open scoped ENNReal NNReal InnerProductSpace TensorProduct ComplexConjugate lp

namespace Papers.arxiv_2108_13946

/-! ### Section 2.2: Schatten-Class Preliminaries (Proposition 2.1 and Remark 2.2) -/

section SchattenPrelims

universe u v

/-- **Proposition 2.1**: Two-sided operator-ideal inequality for the Schatten
$p$-norm ($1 \le p < \infty$): if $R \in B(H_2, H_3)$, $S \in S_p(H_1, H_2)$, and
$T \in B(H_1, H_1)$, then $R S T \in S_p(H_1, H_3)$ and $\|R S T\|_p \le \|R\| \|S\|_p \|T\|$. -/
theorem schatten_norm_comp_comp_le {p : ℝ} (hp : 1 ≤ p)
    {H₁ : Type u} {H₂ H₃ : Type v}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃] [CompleteSpace H₃]
    (R : H₂ →L[ℂ] H₃)
    (S : ((TauCeti.OperatorIdealFamily.schatten.{0, u, v} ℂ p hp).operatorGauge H₁ H₂).Carrier)
    (T : H₁ →L[ℂ] H₁) :
    (TauCeti.OperatorIdealFamily.schatten.{0, u, v} ℂ p hp).gauge
        (R ∘L S.toContinuousLinearMap ∘L T) ≠ ∞ ∧
      ((TauCeti.OperatorIdealFamily.schatten.{0, u, v} ℂ p hp).gauge
        (R ∘L S.toContinuousLinearMap ∘L T)).toReal ≤ ‖R‖ * ‖S‖ * ‖T‖ := by
  have hle := (TauCeti.OperatorIdealFamily.schatten.{0, u, v} ℂ p hp).gauge_comp_le
    R S.toContinuousLinearMap T
  have hSfin : (TauCeti.OperatorIdealFamily.schatten.{0, u, v} ℂ p hp).gauge
      S.toContinuousLinearMap ≠ ∞ := by
    have hlt := TauCeti.OperatorGauge.mem_finiteSubmodule.mp S.mem_finiteSubmodule
    rw [TauCeti.OperatorIdealFamily.operatorGauge_apply] at hlt
    exact ne_of_lt hlt
  have hrhs_ne : ‖R‖ₑ * (TauCeti.OperatorIdealFamily.schatten.{0, u, v} ℂ p hp).gauge
      S.toContinuousLinearMap * ‖T‖ₑ ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top eNorm_ne_top hSfin) eNorm_ne_top
  refine ⟨ne_top_of_le_ne_top hrhs_ne hle, ?_⟩
  calc
    ((TauCeti.OperatorIdealFamily.schatten.{0, u, v} ℂ p hp).gauge
        (R ∘L S.toContinuousLinearMap ∘L T)).toReal
        ≤ (‖R‖ₑ * (TauCeti.OperatorIdealFamily.schatten.{0, u, v} ℂ p hp).gauge
            S.toContinuousLinearMap * ‖T‖ₑ).toReal :=
          ENNReal.toReal_mono hrhs_ne hle
    _ = ‖R‖ * ‖S‖ * ‖T‖ := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, toReal_eNorm, toReal_eNorm,
        TauCeti.OperatorGauge.Carrier.norm_def, TauCeti.OperatorIdealFamily.operatorGauge_apply]

/-- **Remark 2.2(1)**: The Schatten $p$-gauge of $T \in B(H_1, H_2)$ is
given by $(\sum_{n=0}^\infty s_n(T)^p)^{1/p}$ in terms of its singular values. -/
theorem schatten_gauge_eq_tsum_singularValue {p : ℝ} (hp : 1 ≤ p)
    {H₁ : Type u} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    {H₂ : Type v} [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (T : H₁ →L[ℂ] H₂) :
    (TauCeti.OperatorIdealFamily.schatten.{0, u, v} ℂ p hp).gauge T =
      (∑' n : ℕ, (T.singularValue n : ℝ≥0∞) ^ p) ^ (1 / p) :=
  TauCeti.OperatorIdealFamily.gauge_schatten p hp T

end SchattenPrelims

/-! ### Section 2.4: Limits Along Ultrafilters (Lemma 2.3) -/

section UltrafilterLemma

/-- **Lemma 2.3(1)**: Every non-principal ultrafilter on a set `X`
contains the cofinite filter on `X` (i.e. `↑U ≤ cofinite`). -/
theorem nonprincipal_ultrafilter_le_cofinite {X : Type*} (U : Ultrafilter X)
    (hU : ∀ x : X, U ≠ pure x) : (U : Filter X) ≤ cofinite := by
  intro s hs
  by_contra hsU
  have hcomp : sᶜ ∈ U := Ultrafilter.compl_mem_iff_notMem.mpr hsU
  have hfin : sᶜ.Finite := hs
  have hmem : ∀ x ∈ sᶜ, ({x} : Set X) ∉ U := fun x _ hxU ↦ by
    have hle : (U : Filter X) ≤ pure x := Filter.le_pure_iff.mpr hxU
    exact hU x (Ultrafilter.coe_inj.mp ((U.neBot.le_pure_iff).mp hle))
  have hbi : (⋃ x ∈ sᶜ, ({x} : Set X)) ∉ U :=
    (U.finite_biUnion_mem_iff (is := sᶜ) (s := fun y ↦ ({y} : Set X)) hfin).not.mpr (by
      simpa using hmem)
  have hcomp_eq : (⋃ x ∈ sᶜ, ({x} : Set X)) = sᶜ := by ext y; simp
  rw [hcomp_eq] at hbi
  exact hbi hcomp

/-- **Lemma 2.3(2)**: The limit of a map along an ultrafilter in a
Hausdorff space, if it exists, is unique. -/
theorem ultrafilter_tendsto_unique {X Y : Type*} [TopologicalSpace Y] [T2Space Y]
    (U : Ultrafilter X) (f : X → Y) {y₁ y₂ : Y}
    (h₁ : Tendsto f U (𝓝 y₁)) (h₂ : Tendsto f U (𝓝 y₂)) : y₁ = y₂ :=
  tendsto_nhds_unique h₁ h₂

/-- **Lemma 2.3(3)**: Every map from a set `X` into a compact
Hausdorff space `Y` converges along an ultrafilter `U` to a unique point in `Y`. -/
theorem ultrafilter_exists_unique_tendsto_of_compact {X Y : Type*} [TopologicalSpace Y]
    [T2Space Y] {K : Set Y} (hK : IsCompact K) (U : Ultrafilter X) (f : X → Y)
    (hf : ∀ x, f x ∈ K) : ∃! y ∈ K, Tendsto f U (𝓝 y) := by
  have hmem : (↑(U.map f) : Filter Y) ≤ 𝓟 K := by
    rw [Filter.le_principal_iff, Ultrafilter.mem_coe, Ultrafilter.mem_map]
    exact Filter.univ_mem' hf
  obtain ⟨y, hyK, hy⟩ := hK.ultrafilter_le_nhds (U.map f) hmem
  exact ⟨y, ⟨hyK, hy⟩, fun z ⟨_, hz⟩ ↦ tendsto_nhds_unique hz hy⟩

/-- An ultrafilter on `ℕ` is non-principal if and only if `↑U ≤ cofinite` (equivalently
`↑U ≤ atTop`). -/
theorem nonprincipal_iff_le_atTop (U : Ultrafilter ℕ) :
    (∀ n : ℕ, U ≠ pure n) ↔ (U : Filter ℕ) ≤ atTop := by
  rw [← Nat.cofinite_eq_atTop]
  refine ⟨nonprincipal_ultrafilter_le_cofinite U, fun h n hn ↦ ?_⟩
  subst hn
  have hmem : ({n}ᶜ : Set ℕ) ∈ (cofinite : Filter ℕ) :=
    (Set.finite_singleton n).compl_mem_cofinite
  have hmem' : ({n}ᶜ : Set ℕ) ∈ (pure n : Ultrafilter ℕ) := h hmem
  exact hmem' rfl

end UltrafilterLemma

/-! ### Section 3.2: Ultrafilter-Induced Functionals $\phi_{\mathcal U}$ (Proposition 3.4) -/

section PhiU

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

attribute [local instance] ContinuousLinearMap.strongDualSeminormedAddCommGroup
  ContinuousLinearMap.strongDualNormedSpace
  ContinuousLinearMap.strongBidualSeminormedAddCommGroup
  ContinuousLinearMap.strongBidualNormedSpace

/-- Helper: every bounded sequence `x : ℕ → StrongDual ℂ E` (`‖x n‖ ≤ r`) converges in the weak*
topology along any ultrafilter `U` to a unique element `g : StrongDual ℂ E` with `‖g‖ ≤ r`. -/
theorem exists_unique_weakDual_limit_of_norm_le {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℂ E] (U : Ultrafilter ℕ) (x : ℕ → StrongDual ℂ E) (r : ℝ)
    (hx : ∀ n, ‖x n‖ ≤ r) :
    ∃! g : StrongDual ℂ E, ‖g‖ ≤ r ∧
      Tendsto (fun n ↦ StrongDual.toWeakDual (x n)) U (𝓝 (StrongDual.toWeakDual g)) := by
  have hK : IsCompact (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ E) r) :=
    WeakDual.isCompact_closedBall (0 : StrongDual ℂ E) r
  have hmem : ∀ n, StrongDual.toWeakDual (x n) ∈
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ E) r := fun n ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hx n
  obtain ⟨w, ⟨hwK, hwt⟩, huniq⟩ :=
    ultrafilter_exists_unique_tendsto_of_compact hK U (fun n ↦ StrongDual.toWeakDual (x n)) hmem
  refine ⟨WeakDual.toStrongDual w, ⟨?_, ?_⟩, ?_⟩
  · simpa [Metric.mem_closedBall, dist_zero_right] using hwK
  · simpa using hwt
  · rintro g ⟨hgn, hgt⟩
    have hgK : StrongDual.toWeakDual g ∈
        WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ E) r := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hgn
    have heq := huniq (StrongDual.toWeakDual g) ⟨hgK, hgt⟩
    simpa using congrArg WeakDual.toStrongDual heq

private theorem norm_inclusion_diagTensor_le (e : HilbertBasis ℕ ℂ H) (n : ℕ) :
    ‖inclusionInDoubleDual ℂ (ProjectiveHSSquare H) (diagTensor e n)‖ ≤ 1 := by
  calc
    ‖inclusionInDoubleDual ℂ (ProjectiveHSSquare H) (diagTensor e n)‖
        ≤ ‖inclusionInDoubleDual ℂ (ProjectiveHSSquare H)‖ * ‖diagTensor e n‖ :=
          (inclusionInDoubleDual ℂ (ProjectiveHSSquare H)).le_opNorm (diagTensor e n)
    _ ≤ 1 * 1 := by
          gcongr
          · exact inclusionInDoubleDual_norm_le ℂ (ProjectiveHSSquare H)
          · exact le_of_eq (norm_diagTensor e n)
    _ = 1 := one_mul 1

/-- **Proposition 3.4(1)**: The canonical bidual functional
$\phi_{\mathcal U} = w^*\text{-}\lim_{\mathcal U} J(e_{nn} \otimes e_{nn}) \in A^{**}$
associated to an ultrafilter $\mathcal U$ on $\mathbb N$ and Hilbert basis `e`. -/
def phiU (e : HilbertBasis ℕ ℂ H) (U : Ultrafilter ℕ) :
    StrongDual ℂ (StrongDual ℂ (ProjectiveHSSquare H)) :=
  (exists_unique_weakDual_limit_of_norm_le U
    (fun n ↦ inclusionInDoubleDual ℂ (ProjectiveHSSquare H) (diagTensor e n)) 1
    (norm_inclusion_diagTensor_le e)).choose

theorem norm_phiU_le_one (e : HilbertBasis ℕ ℂ H) (U : Ultrafilter ℕ) :
    ‖phiU e U‖ ≤ 1 :=
  (exists_unique_weakDual_limit_of_norm_le U
    (fun n ↦ inclusionInDoubleDual ℂ (ProjectiveHSSquare H) (diagTensor e n)) 1
    (norm_inclusion_diagTensor_le e)).choose_spec.1.1

/-- **Proposition 3.4(1)**: Weak*-convergence
$J(e_{nn} \otimes e_{nn}) \xrightarrow{w^*} \phi_{\mathcal U}$ along $\mathcal U$. -/
theorem tendsto_inclusion_diagTensor_phiU (e : HilbertBasis ℕ ℂ H) (U : Ultrafilter ℕ) :
    Tendsto
      (fun n ↦ StrongDual.toWeakDual
        (inclusionInDoubleDual ℂ (ProjectiveHSSquare H) (diagTensor e n)))
      U (𝓝 (StrongDual.toWeakDual (phiU e U))) :=
  (exists_unique_weakDual_limit_of_norm_le U
    (fun n ↦ inclusionInDoubleDual ℂ (ProjectiveHSSquare H) (diagTensor e n)) 1
    (norm_inclusion_diagTensor_le e)).choose_spec.1.2

/-- Uniqueness of the weak*-limit `phiU e U` (Proposition 3.4(1)). -/
theorem phiU_unique (e : HilbertBasis ℕ ℂ H) (U : Ultrafilter ℕ)
    {φ : StrongDual ℂ (StrongDual ℂ (ProjectiveHSSquare H))}
    (hφ : Tendsto
      (fun n ↦ StrongDual.toWeakDual
        (inclusionInDoubleDual ℂ (ProjectiveHSSquare H) (diagTensor e n)))
      U (𝓝 (StrongDual.toWeakDual φ))) :
    φ = phiU e U := by
  have heq := tendsto_nhds_unique hφ (tendsto_inclusion_diagTensor_phiU e U)
  simpa using congrArg WeakDual.toStrongDual heq

/-- **Proposition 3.4(1)**: Pointwise ultrafilter-limit formula
`phiU e U f = lim_U f (e_{nn} ⊗ e_{nn})`, equivalently
`lim_U ((vartheta H).symm f (e_{nn})) (e_{nn})`. -/
theorem tendsto_apply_diagTensor_phiU (e : HilbertBasis ℕ ℂ H) (U : Ultrafilter ℕ)
    (f : StrongDual ℂ (ProjectiveHSSquare H)) :
    Tendsto (fun n ↦ f (diagTensor e n)) U (𝓝 (phiU e U f)) := by
  have hev := ((WeakDual.eval_continuous f).tendsto
    (StrongDual.toWeakDual (phiU e U))).comp (tendsto_inclusion_diagTensor_phiU e U)
  simpa [Function.comp_def, dual_def] using hev

/-- Evaluation formula using $\vartheta^{-1}$ matching
$\phi_{\mathcal U}(f) = \lim_{\mathcal U} \langle f(e_{nn}), e_{nn}\rangle$ in Proposition 3.4(1).
-/
theorem tendsto_vartheta_symm_diagTensor_phiU (e : HilbertBasis ℕ ℂ H) (U : Ultrafilter ℕ)
    (f : StrongDual ℂ (ProjectiveHSSquare H)) :
    Tendsto (fun n ↦ ((vartheta H).symm f (matrixUnit e n n)) (matrixUnit e n n))
      U (𝓝 (phiU e U f)) := by
  have h := tendsto_apply_diagTensor_phiU e U f
  refine h.congr fun n ↦ ?_
  have hv := vartheta_apply_pureTensor ((vartheta H).symm f) (matrixUnit e n n) (matrixUnit e n n)
  rw [(vartheta H).apply_symm_apply] at hv
  exact hv

/-- The functional $\eta \in A^*$ corresponding under $\vartheta$ to the $\mathbb{C}$-linear
transpose/duality pairing `X ↦ (Y ↦ ∑_{i,j} X_{ij} Y_{ij})` (with $\eta(e_{ij} \otimes e_{kl})
= \delta_{(i,j),(k,l)}$), used in Proposition 3.4(1) to verify $\phi_{\mathcal U}(\eta) = 1$. -/
def diagTraceFunctional (e : HilbertBasis ℕ ℂ H) : StrongDual ℂ (ProjectiveHSSquare H) :=
  let B := matrixUnitBasis e
  have hsum_prod : ∀ X Y : HSAlgebra H,
      Summable fun p : ℕ × ℕ ↦ B.repr X p * B.repr Y p := fun X Y ↦ by
    have hnorm : Summable fun p : ℕ × ℕ ↦ ‖B.repr X p * B.repr Y p‖ := by
      have h := lp.summable_mul (p := 2) (q := 2)
        (by norm_num [Real.holderConjugate_iff]) (B.repr X) (B.repr Y)
      simpa only [norm_mul] using h
    exact hnorm.of_norm
  let ηOp : HSAlgebra H →L[ℂ] StrongDual ℂ (HSAlgebra H) :=
    LinearMap.mkContinuous
      { toFun X :=
          LinearMap.mkContinuous
            { toFun Y := ∑' p : ℕ × ℕ, B.repr X p * B.repr Y p
              map_add' Y₁ Y₂ := by
                simp only [map_add, lp.coeFn_add, Pi.add_apply, mul_add]
                exact (hsum_prod X Y₁).tsum_add (hsum_prod X Y₂)
              map_smul' c Y := by
                simp only [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
                have hmul : (fun p : ℕ × ℕ ↦ B.repr X p * (c * B.repr Y p)) =
                    fun p : ℕ × ℕ ↦ c * (B.repr X p * B.repr Y p) := funext fun p ↦ by ring
                rw [hmul, tsum_mul_left] }
            ‖X‖ fun Y ↦ by
              have hle := lp.tsum_mul_le_mul_norm' (p := 2) (q := 2)
                (by norm_num [Real.holderConjugate_iff]) (B.repr X) (B.repr Y)
              have hsum : Summable fun p : ℕ × ℕ ↦ ‖B.repr X p * B.repr Y p‖ := by
                have h := lp.summable_mul (p := 2) (q := 2)
                  (by norm_num [Real.holderConjugate_iff]) (B.repr X) (B.repr Y)
                simpa only [norm_mul] using h
              calc
                ‖∑' p : ℕ × ℕ, B.repr X p * B.repr Y p‖
                    ≤ ∑' p : ℕ × ℕ, ‖B.repr X p * B.repr Y p‖ := norm_tsum_le_tsum_norm hsum
                _ = ∑' p : ℕ × ℕ, ‖B.repr X p‖ * ‖B.repr Y p‖ := by simp_rw [norm_mul]
                _ ≤ ‖B.repr X‖ * ‖B.repr Y‖ := hle
                _ = ‖X‖ * ‖Y‖ := by rw [B.repr.norm_map, B.repr.norm_map]
        map_add' X₁ X₂ := by
          ext Y
          change ∑' p, B.repr (X₁ + X₂) p * B.repr Y p =
            (∑' p, B.repr X₁ p * B.repr Y p) + (∑' p, B.repr X₂ p * B.repr Y p)
          simp only [map_add, lp.coeFn_add, Pi.add_apply, add_mul]
          exact (hsum_prod X₁ Y).tsum_add (hsum_prod X₂ Y)
        map_smul' c X := by
          ext Y
          change ∑' p, B.repr (c • X) p * B.repr Y p = c * ∑' p, B.repr X p * B.repr Y p
          simp only [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_assoc,
            tsum_mul_left] }
      1 fun X ↦ by
        rw [one_mul]
        exact LinearMap.mkContinuous_norm_le _ (norm_nonneg X) fun Y ↦ by
          have hle := lp.tsum_mul_le_mul_norm' (p := 2) (q := 2)
            (by norm_num [Real.holderConjugate_iff]) (B.repr X) (B.repr Y)
          have hsum : Summable fun p : ℕ × ℕ ↦ ‖B.repr X p * B.repr Y p‖ := by
            have h := lp.summable_mul (p := 2) (q := 2)
              (by norm_num [Real.holderConjugate_iff]) (B.repr X) (B.repr Y)
            simpa only [norm_mul] using h
          calc
            ‖∑' p : ℕ × ℕ, B.repr X p * B.repr Y p‖
                ≤ ∑' p : ℕ × ℕ, ‖B.repr X p * B.repr Y p‖ := norm_tsum_le_tsum_norm hsum
            _ = ∑' p : ℕ × ℕ, ‖B.repr X p‖ * ‖B.repr Y p‖ := by simp_rw [norm_mul]
            _ ≤ ‖B.repr X‖ * ‖B.repr Y‖ := hle
            _ = ‖X‖ * ‖Y‖ := by rw [B.repr.norm_map, B.repr.norm_map]
  vartheta H ηOp

theorem diagTraceFunctional_pureTensor_matrixUnit (e : HilbertBasis ℕ ℂ H) (i j k l : ℕ) :
    diagTraceFunctional e (pureTensor (matrixUnit e i j) (matrixUnit e k l)) =
      if (i, j) = (k, l) then 1 else 0 := by
  classical
  simp only [diagTraceFunctional, vartheta_apply_pureTensor, LinearMap.mkContinuous_apply,
    LinearMap.coe_mk, AddHom.coe_mk]
  have h1 : ∀ p : ℕ × ℕ, (matrixUnitBasis e).repr (matrixUnit e i j) p =
      if p = (i, j) then 1 else 0 := fun p ↦ by
    have hr := (matrixUnitBasis e).repr_self (i, j)
    have hp := congrArg (fun v : ℓ²(ℕ × ℕ, ℂ) ↦ v p) hr
    simpa [HilbertSchmidtOp.matrixUnitHilbertBasis_apply, lp.single_apply, Pi.single_apply,
      eq_comm] using hp
  have h2 : ∀ p : ℕ × ℕ, (matrixUnitBasis e).repr (matrixUnit e k l) p =
      if p = (k, l) then 1 else 0 := fun p ↦ by
    have hr := (matrixUnitBasis e).repr_self (k, l)
    have hp := congrArg (fun v : ℓ²(ℕ × ℕ, ℂ) ↦ v p) hr
    simpa [HilbertSchmidtOp.matrixUnitHilbertBasis_apply, lp.single_apply, Pi.single_apply,
      eq_comm] using hp
  simp_rw [h1, h2]
  rw [tsum_eq_single (i, j)]
  · by_cases h : (i, j) = (k, l) <;> simp [h]
  · intro p hp
    simp [hp]

theorem phiU_diagTraceFunctional (e : HilbertBasis ℕ ℂ H) (U : Ultrafilter ℕ) :
    phiU e U (diagTraceFunctional e) = 1 := by
  have h1 := tendsto_apply_diagTensor_phiU e U (diagTraceFunctional e)
  have hconst : (fun n ↦ diagTraceFunctional e (diagTensor e n)) = fun _ ↦ (1 : ℂ) :=
    funext fun n ↦ by simp [diagTraceFunctional_pureTensor_matrixUnit]
  rw [hconst] at h1
  exact tendsto_nhds_unique h1 tendsto_const_nhds

/-- **Proposition 3.4(1)**: `phiU e U` is nonzero. -/
theorem phiU_ne_zero (e : HilbertBasis ℕ ℂ H) (U : Ultrafilter ℕ) :
    phiU e U ≠ 0 := by
  intro h0
  have h1 := phiU_diagTraceFunctional e U
  rw [h0, zero_apply] at h1
  exact zero_ne_one h1

/-- Elementary coordinate-evaluation functional `u ↦ ⟪z, x⟫ * ⟪w, y⟫` on pure tensors `x ⊗ y`,
corresponding to the rank-one operator `x ↦ ⟪z, x⟫ • ⟪w, ·⟫` in $B_{00}(\mathcal K, \mathcal K^*)$.
-/
def rankOneDualFunctional (z w : HSAlgebra H) : StrongDual ℂ (ProjectiveHSSquare H) :=
  vartheta H <|
    LinearMap.mkContinuous
      { toFun x := ⟪z, x⟫_ℂ • innerSL ℂ w
        map_add' x₁ x₂ := by ext y; simp [inner_add_right, add_smul]
        map_smul' c x := by ext y; simp [inner_smul_right, mul_smul] }
      (‖z‖ * ‖w‖) fun x ↦ by
        change ‖⟪z, x⟫_ℂ • innerSL ℂ w‖ ≤ ‖z‖ * ‖w‖ * ‖x‖
        rw [norm_smul, innerSL_apply_norm]
        calc
          ‖⟪z, x⟫_ℂ‖ * ‖w‖ ≤ (‖z‖ * ‖x‖) * ‖w‖ := by
            gcongr; exact norm_inner_le_norm z x
          _ = ‖z‖ * ‖w‖ * ‖x‖ := by ring

@[simp, grind =]
theorem rankOneDualFunctional_pureTensor (z w x y : HSAlgebra H) :
    rankOneDualFunctional z w (pureTensor x y) = ⟪z, x⟫_ℂ * ⟪w, y⟫_ℂ := by
  simp [rankOneDualFunctional]

/-- For every `x, y ∈ HSAlgebra H` and `u ∈ ProjectiveHSSquare H`,
`rankOneDualFunctional (matrixUnit e k l) (matrixUnit e i j) u = conj (matrixEntry e u i j k l)`.
In particular, the rank-one functionals separate points of `ProjectiveHSSquare H`. -/
theorem rankOneDualFunctional_matrixUnit_apply (e : HilbertBasis ℕ ℂ H) (u : ProjectiveHSSquare H)
    (i j k l : ℕ) :
    rankOneDualFunctional (matrixUnit e k l) (matrixUnit e i j) u =
      starRingEnd ℂ (matrixEntry e u i j k l) := by
  obtain ⟨x, y, hu, -, -⟩ := TauCeti.CompletedProjectiveTensor.exists_hasSum_tmul_of_norm_lt
    u (lt_add_one ‖u‖)
  have hL : HasSum (fun r ↦ rankOneDualFunctional (matrixUnit e k l) (matrixUnit e i j)
      (pureTensor (x r) (y r)))
      (rankOneDualFunctional (matrixUnit e k l) (matrixUnit e i j) u) :=
    hu.map (rankOneDualFunctional (matrixUnit e k l) (matrixUnit e i j)).toLinearMap.toAddMonoidHom
      (rankOneDualFunctional (matrixUnit e k l) (matrixUnit e i j)).continuous
  have hR : HasSum (fun r ↦ starRingEnd ℂ (matrixEntry e (pureTensor (x r) (y r)) i j k l))
      (starRingEnd ℂ (matrixEntry e u i j k l)) := by
    let f : ProjectiveHSSquare H →+ ℂ :=
      { toFun := fun v ↦ matrixEntry e v i j k l
        map_zero' := matrixEntry_zero e i j k l
        map_add' := fun v₁ v₂ ↦ matrixEntry_add e v₁ v₂ i j k l }
    exact (hu.map f (continuous_matrixEntry e i j k l)).map (starRingEnd ℂ).toAddMonoidHom
      Complex.continuous_conj
  have hterm : ∀ r, rankOneDualFunctional (matrixUnit e k l) (matrixUnit e i j)
      (pureTensor (x r) (y r)) =
      starRingEnd ℂ (matrixEntry e (pureTensor (x r) (y r)) i j k l) := fun r ↦ by
    rw [rankOneDualFunctional_pureTensor, matrixEntry_pureTensor, map_mul,
      inner_conj_symm, inner_conj_symm]
  simp_rw [hterm] at hL
  exact hL.unique hR

/-- If `phiU e U` is formed along a non-principal ultrafilter `U`, then `phiU e U` vanishes on
every rank-one functional `rankOneDualFunctional z w`. -/
theorem phiU_rankOneDualFunctional (e : HilbertBasis ℕ ℂ H) (U : Ultrafilter ℕ)
    (hU : ∀ n : ℕ, U ≠ pure n) (z w : HSAlgebra H) :
    phiU e U (rankOneDualFunctional z w) = 0 := by
  have hU_top : (U : Filter ℕ) ≤ atTop := (nonprincipal_iff_le_atTop U).mp hU
  have htendsto_inner : ∀ v : HSAlgebra H,
      Tendsto (fun n ↦ ⟪v, matrixUnit e n n⟫_ℂ) atTop (𝓝 0) := fun v ↦ by
    have hsum : Summable (fun p : ℕ × ℕ ↦ ‖⟪matrixUnitBasis e p, v⟫_ℂ‖ ^ 2) := by
      have hlp := (lp.memℓp ((matrixUnitBasis e).repr v)).summable
        (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
      refine hlp.congr fun p ↦ ?_
      simp [(matrixUnitBasis e).repr_apply_apply]
    have hsum_diag : Summable (fun n : ℕ ↦ ‖⟪matrixUnit e n n, v⟫_ℂ‖ ^ 2) := by
      have hinj : Function.Injective (fun n : ℕ ↦ (n, n)) := fun _ _ h ↦ (Prod.mk.inj h).1
      exact (hsum.comp_injective hinj).congr fun n ↦ by
        simp [HilbertSchmidtOp.matrixUnitHilbertBasis_apply]
    have h0 := hsum_diag.tendsto_cofinite_zero
    rw [Nat.cofinite_eq_atTop] at h0
    have hsq : Tendsto (fun n ↦ ‖⟪v, matrixUnit e n n⟫_ℂ‖ ^ 2) atTop (𝓝 0) :=
      h0.congr fun n ↦ by rw [norm_inner_symm]
    have hnorm : Tendsto (fun n ↦ ‖⟪v, matrixUnit e n n⟫_ℂ‖) atTop (𝓝 0) := by
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
      simp only [Real.sqrt_zero] at hsqrt
      exact hsqrt.congr fun n ↦ Real.sqrt_sq (norm_nonneg _)
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  have hprod : Tendsto (fun n ↦ ⟪z, matrixUnit e n n⟫_ℂ * ⟪w, matrixUnit e n n⟫_ℂ) atTop (𝓝 0) := by
    simpa using (htendsto_inner z).mul (htendsto_inner w)
  have hUlim : Tendsto (fun n ↦ rankOneDualFunctional z w (diagTensor e n)) U (𝓝 0) := by
    simpa only [rankOneDualFunctional_pureTensor] using hprod.mono_left hU_top
  exact tendsto_nhds_unique (tendsto_apply_diagTensor_phiU e U (rankOneDualFunctional z w)) hUlim

/-- If all matrix entries `u_{ij,kl}` vanish, then `u = 0`. -/
theorem eq_zero_of_forall_matrixEntry_eq_zero (e : HilbertBasis ℕ ℂ H)
    {u : ProjectiveHSSquare H} (hu : ∀ i j k l, matrixEntry e u i j k l = 0) :
    u = 0 := by
  apply (theta H).injective
  rw [map_zero]
  apply TauCeti.OperatorGauge.Carrier.ext
  refine ContinuousLinearMap.ext fun z ↦ ?_
  apply ContinuousLinearMap.HilbertDual.ext
  refine ContinuousLinearMap.ext fun w ↦ ?_
  have hbasis : ∀ p q : ℕ × ℕ,
      ((theta H u).toContinuousLinearMap (matrixUnitBasis e p)).toStrongDual
        (matrixUnitBasis e q) = 0 := fun p q ↦ by
    simpa [matrixEntry_def, HilbertSchmidtOp.matrixUnitHilbertBasis_apply] using
      hu q.1 q.2 p.1 p.2
  have hzw_basis : ∀ p : ℕ × ℕ,
      ((theta H u).toContinuousLinearMap (matrixUnitBasis e p)).toStrongDual w = 0 := fun p ↦ by
    let φ : HSAlgebra H →L[ℂ] ℂ :=
      ((theta H u).toContinuousLinearMap (matrixUnitBasis e p)).toStrongDual
    have hsum := ((matrixUnitBasis e).hasSum_repr w).map φ.toLinearMap.toAddMonoidHom φ.continuous
    have hzero : HasSum (fun q ↦ φ ((matrixUnitBasis e).repr w q • matrixUnitBasis e q)) 0 := by
      have h0 : (fun q ↦ φ ((matrixUnitBasis e).repr w q • matrixUnitBasis e q)) = fun _ ↦ 0 :=
        funext fun q ↦ by
          rw [map_smul, show φ (matrixUnitBasis e q) = 0 from hbasis p q, smul_zero]
      rw [h0]
      exact hasSum_zero
    exact hsum.unique hzero
  have hfull : HasSum (fun p ↦ ((theta H u).toContinuousLinearMap
      ((matrixUnitBasis e).repr z p • matrixUnitBasis e p)).toStrongDual w)
      (((theta H u).toContinuousLinearMap z).toStrongDual w) := by
    let eD : ContinuousLinearMap.HilbertDual ℂ (HSAlgebra H) ≃ₗᵢ[ℂ]
        StrongDual ℂ (HSAlgebra H) :=
      ContinuousLinearMap.HilbertDual.toStrongDualEquiv
    let L : HSAlgebra H →L[ℂ] ℂ :=
      ((ContinuousLinearMap.apply ℂ ℂ w).comp
        (eD.toContinuousLinearEquiv : ContinuousLinearMap.HilbertDual ℂ (HSAlgebra H) →L[ℂ]
          StrongDual ℂ (HSAlgebra H))).comp
        (theta H u).toContinuousLinearMap
    have h := ((matrixUnitBasis e).hasSum_repr z).map L.toLinearMap.toAddMonoidHom L.continuous
    have hL : ∀ x, L x = ((theta H u).toContinuousLinearMap x).toStrongDual w := fun x ↦ by
      simp [L, eD]
    simpa [Function.comp_def, hL] using h
  have hzero : HasSum (fun p ↦ ((theta H u).toContinuousLinearMap
      ((matrixUnitBasis e).repr z p • matrixUnitBasis e p)).toStrongDual w) 0 := by
    have h0 : (fun p ↦ ((theta H u).toContinuousLinearMap
        ((matrixUnitBasis e).repr z p • matrixUnitBasis e p)).toStrongDual w) = fun _ ↦ 0 :=
      funext fun p ↦ by
        rw [map_smul, ContinuousLinearMap.HilbertDual.toStrongDual_smul, smul_apply,
          hzw_basis p, smul_zero]
    rw [h0]
    exact hasSum_zero
  exact hfull.unique hzero

/-- **Proposition 3.4(1)**: For any non-principal ultrafilter $\mathcal U$ on
$\mathbb N$, $\phi_{\mathcal U} \notin J(A)$. -/
theorem phiU_notMem_range_inclusion (e : HilbertBasis ℕ ℂ H) (U : Ultrafilter ℕ)
    (hU : ∀ n : ℕ, U ≠ pure n) :
    phiU e U ∉ (inclusionInDoubleDual ℂ (ProjectiveHSSquare H)).range := by
  rintro ⟨u, hu⟩
  have hu0 : u = 0 := eq_zero_of_forall_matrixEntry_eq_zero e fun i j k l ↦ by
    have h1 := phiU_rankOneDualFunctional e U hU (matrixUnit e k l) (matrixUnit e i j)
    rw [← hu] at h1
    change (inclusionInDoubleDual ℂ (ProjectiveHSSquare H) u)
      (rankOneDualFunctional (matrixUnit e k l) (matrixUnit e i j)) = 0 at h1
    rw [dual_def, rankOneDualFunctional_matrixUnit_apply] at h1
    exact star_eq_zero.mp h1
  subst hu0
  rw [map_zero] at hu
  exact phiU_ne_zero e U hu.symm

/-- **Proposition 3.4(2)**: The unique weak*-limit
$\lim_{\mathcal U}^{w^*} f_{e_{nn} \otimes e_{nn}} \in \{g \in A^* : \|g\| \le \|f\|\}$. -/
def limDualRightAction (e : HilbertBasis ℕ ℂ H) (U : Ultrafilter ℕ)
    (f : StrongDual ℂ (ProjectiveHSSquare H)) : StrongDual ℂ (ProjectiveHSSquare H) :=
  (exists_unique_weakDual_limit_of_norm_le U
    (fun n ↦ dualRightAction ℂ (ProjectiveHSSquare H) f (diagTensor e n)) ‖f‖
    (fun n ↦ by
      calc
        ‖dualRightAction ℂ (ProjectiveHSSquare H) f (diagTensor e n)‖
            ≤ ‖f‖ * ‖diagTensor e n‖ := norm_dualRightAction_le f (diagTensor e n)
        _ = ‖f‖ := by rw [norm_diagTensor, mul_one])).choose

theorem norm_limDualRightAction_le (e : HilbertBasis ℕ ℂ H) (U : Ultrafilter ℕ)
    (f : StrongDual ℂ (ProjectiveHSSquare H)) :
    ‖limDualRightAction e U f‖ ≤ ‖f‖ :=
  (exists_unique_weakDual_limit_of_norm_le U
    (fun n ↦ dualRightAction ℂ (ProjectiveHSSquare H) f (diagTensor e n)) ‖f‖
    (fun n ↦ by
      calc
        ‖dualRightAction ℂ (ProjectiveHSSquare H) f (diagTensor e n)‖
            ≤ ‖f‖ * ‖diagTensor e n‖ := norm_dualRightAction_le f (diagTensor e n)
        _ = ‖f‖ := by rw [norm_diagTensor, mul_one])).choose_spec.1.1

/-- **Proposition 3.4(2)**: Weak*-convergence of
$n \mapsto f_{e_{nn} \otimes e_{nn}}$ along $\mathcal U$ to `limDualRightAction e U f`. -/
theorem tendsto_dualRightAction_diagTensor (e : HilbertBasis ℕ ℂ H) (U : Ultrafilter ℕ)
    (f : StrongDual ℂ (ProjectiveHSSquare H)) :
    Tendsto
      (fun n ↦ StrongDual.toWeakDual
        (dualRightAction ℂ (ProjectiveHSSquare H) f (diagTensor e n)))
      U (𝓝 (StrongDual.toWeakDual (limDualRightAction e U f))) :=
  (exists_unique_weakDual_limit_of_norm_le U
    (fun n ↦ dualRightAction ℂ (ProjectiveHSSquare H) f (diagTensor e n)) ‖f‖
    (fun n ↦ by
      calc
        ‖dualRightAction ℂ (ProjectiveHSSquare H) f (diagTensor e n)‖
            ≤ ‖f‖ * ‖diagTensor e n‖ := norm_dualRightAction_le f (diagTensor e n)
        _ = ‖f‖ := by rw [norm_diagTensor, mul_one])).choose_spec.1.2

/-- **Proposition 3.4(3), Equation (3.2), first identity**:
$(\phi_{\mathcal U} \diamond \psi)(f) =
  \psi(w^*\text{-}\lim_{\mathcal U} f_{e_{nn} \otimes e_{nn}})$. -/
theorem phiU_arensMulRev_apply (e : HilbertBasis ℕ ℂ H) (U : Ultrafilter ℕ)
    (ψ : StrongDual ℂ (StrongDual ℂ (ProjectiveHSSquare H)))
    (f : StrongDual ℂ (ProjectiveHSSquare H)) :
    TauCeti.arensMulRev ℂ (ProjectiveHSSquare H) (phiU e U) ψ f =
      ψ (limDualRightAction e U f) :=
  arensMulRev_apply_eq_of_tendsto_weakDual (tendsto_inclusion_diagTensor_phiU e U) ψ
    (tendsto_dualRightAction_diagTensor e U f)

/-- **Proposition 3.4(3), Equation (3.2), second identity**:
$(\phi_{\mathcal U} \Box \psi)(f) = \lim_{\mathcal U} \psi(f_{e_{nn} \otimes e_{nn}})$. -/
theorem tendsto_eval_phiU_arensMul (e : HilbertBasis ℕ ℂ H) (U : Ultrafilter ℕ)
    (ψ : StrongDual ℂ (StrongDual ℂ (ProjectiveHSSquare H)))
    (f : StrongDual ℂ (ProjectiveHSSquare H)) :
    Tendsto
      (fun n ↦ ψ (dualRightAction ℂ (ProjectiveHSSquare H) f (diagTensor e n)))
      U (𝓝 (TauCeti.arensMul ℂ (ProjectiveHSSquare H) (phiU e U) ψ f)) :=
  tendsto_eval_arensMul_of_tendsto_weakDual (tendsto_inclusion_diagTensor_phiU e U) ψ f

/-! ### Right-Sided Counterpart (Remark 3.10) -/

/-- The unique weak*-limit
$\lim_{\mathcal U}^{w^*} {}_{e_{nn} \otimes e_{nn}} f \in \{g \in A^* : \|g\| \le \|f\|\}$
(Remark 3.10). -/
def limDualLeftAction (e : HilbertBasis ℕ ℂ H) (U : Ultrafilter ℕ)
    (f : StrongDual ℂ (ProjectiveHSSquare H)) : StrongDual ℂ (ProjectiveHSSquare H) :=
  (exists_unique_weakDual_limit_of_norm_le U
    (fun n ↦ dualLeftAction ℂ (ProjectiveHSSquare H) (diagTensor e n) f) ‖f‖
    (fun n ↦ by
      calc
        ‖dualLeftAction ℂ (ProjectiveHSSquare H) (diagTensor e n) f‖
            ≤ ‖f‖ * ‖diagTensor e n‖ := norm_dualLeftAction_le (diagTensor e n) f
        _ = ‖f‖ := by rw [norm_diagTensor, mul_one])).choose

theorem tendsto_dualLeftAction_diagTensor (e : HilbertBasis ℕ ℂ H) (U : Ultrafilter ℕ)
    (f : StrongDual ℂ (ProjectiveHSSquare H)) :
    Tendsto
      (fun n ↦ StrongDual.toWeakDual
        (dualLeftAction ℂ (ProjectiveHSSquare H) (diagTensor e n) f))
      U (𝓝 (StrongDual.toWeakDual (limDualLeftAction e U f))) :=
  (exists_unique_weakDual_limit_of_norm_le U
    (fun n ↦ dualLeftAction ℂ (ProjectiveHSSquare H) (diagTensor e n) f) ‖f‖
    (fun n ↦ by
      calc
        ‖dualLeftAction ℂ (ProjectiveHSSquare H) (diagTensor e n) f‖
            ≤ ‖f‖ * ‖diagTensor e n‖ := norm_dualLeftAction_le (diagTensor e n) f
        _ = ‖f‖ := by rw [norm_diagTensor, mul_one])).choose_spec.1.2

/-- **Remark 3.10, second identity**:
$(\psi \Box \phi_{\mathcal U})(f) =
  \psi(w^*\text{-}\lim_{\mathcal U} {}_{e_{nn} \otimes e_{nn}} f)$. -/
theorem arensMul_phiU_apply (e : HilbertBasis ℕ ℂ H) (U : Ultrafilter ℕ)
    (ψ : StrongDual ℂ (StrongDual ℂ (ProjectiveHSSquare H)))
    (f : StrongDual ℂ (ProjectiveHSSquare H)) :
    TauCeti.arensMul ℂ (ProjectiveHSSquare H) ψ (phiU e U) f =
      ψ (limDualLeftAction e U f) :=
  arensMul_apply_right_eq_of_tendsto_weakDual (tendsto_inclusion_diagTensor_phiU e U) ψ
    (tendsto_dualLeftAction_diagTensor e U f)

/-- **Remark 3.10, first identity**:
$(\psi \diamond \phi_{\mathcal U})(f) = \lim_{\mathcal U} \psi({}_{e_{nn} \otimes e_{nn}} f)$. -/
theorem tendsto_eval_arensMulRev_phiU (e : HilbertBasis ℕ ℂ H) (U : Ultrafilter ℕ)
    (ψ : StrongDual ℂ (StrongDual ℂ (ProjectiveHSSquare H)))
    (f : StrongDual ℂ (ProjectiveHSSquare H)) :
    Tendsto
      (fun n ↦ ψ (dualLeftAction ℂ (ProjectiveHSSquare H) (diagTensor e n) f))
      U (𝓝 (TauCeti.arensMulRev ℂ (ProjectiveHSSquare H) ψ (phiU e U) f)) :=
  tendsto_eval_arensMulRev_right_of_tendsto_weakDual (tendsto_inclusion_diagTensor_phiU e U) ψ f

end PhiU

end Papers.arxiv_2108_13946
