module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenyuan Li, Anatoly Alikhanov, Yalchin
   Efendiev, Wing Tat Leung, "Partially Explicit Time Discretization for Nonlinear Time
   Fractional Diffusion Equations", arXiv:2110.13248, https://arxiv.org/abs/2110.13248, DOI:
   https://doi.org/10.1016/j.cnsns.2022.106440. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.SaddlePoint.Brezzi
public import Papers.arxiv_2110_13248.MultiscaleAuxiliary2

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Lp.ProdLp

/-!
# Second Multiscale Space `V_{H,2}` via Two-Multiplier Saddle Point (Section 4.1.2)

This module constructs the second multiscale finite element space $V_{H,2}$ from Section 4.1.2
of `arXiv:2110.13248v1`:

1. **Oversampling saddle-point construction (`eq:v2a`–`eq:v2c`)**: solves the two-multiplier
   Brezzi saddle-point problem on `WeightedH10 (P.K_plus i) κ` against
   `WithLp 2 (oversamplingAuxSubspace ... × oversamplingAux2Subspace ...)` for
   `cem2LocalBasisFun` ($\zeta_j^{(i)}$) and multipliers `cem2LocalMultiplier1` ($\mu_j^{(i),1}$)
   and `cem2LocalMultiplier2` ($\mu_j^{(i),2}$).
2. **Global variational identities and splitting properties**: proves the global equations
   `cem2LocalBasisFun_primal_eq`, `cem2LocalBasisFun_aux1_eq`, and `cem2LocalBasisFun_aux2_eq`
   under `IsCoarseOversampling P`, kernel containment `V_{H,2} ≤ Ṽ`
   (`multiscaleAuxSubspaceVH2_le_kernelSpaceVtilde`), trivial intersection `V_cem ⊓ V_{H,2} = ⊥`
   (`disjoint_cemSubspaceVcem_multiscaleAuxSubspaceVH2`), and linear independence of
   $\{\zeta_j^{(i)}\}$ (`linearIndependent_cem2LocalBasisFun`).

## Source correspondence

- Section 4.1.2 (`paper1.tex`, lines 669–678): two-multiplier
  saddle-point system `(\ref{eq:v2a})`–`(\ref{eq:v2c})` and second multiscale space $V_{H,2}$.

-/

public section

noncomputable section

namespace Papers.arxiv_2110_13248

open Function MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace

/-! ### 1. Brezzi saddle-point construction for `V_{H,2}` (`eq:v2a`–`eq:v2c`) -/

section CEM2Construction

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
  {ι_idx : Type*} [Fintype ι_idx]
  (P : CoarseMultiscalePartition Ω ι_idx)
  (κ κ_tilde : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
  [IsSlabBoundedDomain Ω] [IsUniformlyEllipticOn Ω κ] [IsUniformlyEllipticOn Ω κ_tilde]
  [IsAlmostEverywherePartition P]
  (V_h : ∀ i : ι_idx, Submodule ℝ (WeightedH10 (P.K i) κ))
  [∀ i : ι_idx, FiniteDimensional ℝ (V_h i)]
  {n : ι_idx → ℕ} (hn : ∀ i : ι_idx, Module.finrank ℝ (V_h i) = n i)
  (L : ι_idx → ℕ)
  {n₂ : ι_idx → ℕ}
  (hn₂ : ∀ i : ι_idx, Module.finrank ℝ (localGalerkinKernelSubspace P κ κ_tilde V_h hn L i) = n₂ i)
  (J : ι_idx → ℕ)

private def cem2PrimalForm (i : ι_idx) :
    WeightedH10 (P.K_plus i) κ →L[ℝ] WeightedH10 (P.K_plus i) κ →L[ℝ] ℝ :=
  innerSL ℝ

private def cem2WeightedConstraint (i : ι_idx) :
    WeightedH10 (P.K_plus i) κ →L[ℝ]
      oversamplingAuxSubspace P κ κ_tilde V_h hn L i →L[ℝ] ℝ :=
  let Q₁ := oversamplingAuxSubspace P κ κ_tilde V_h hn L i
  (((ContinuousLinearMap.compL ℝ Q₁
      (Lp ℝ 2 (volume.restrict (P.K_plus i : Set (EuclideanSpace ℝ (Fin (d + 1)))))) ℝ).flip
    ((weightedValueL (P.K_plus i) κ).comp Q₁.subtypeL)).comp
    ((weightedL2Form (P.K_plus i) κ_tilde).comp (weightedValueL (P.K_plus i) κ)))

private def cem2UnweightedConstraint (i : ι_idx) :
    WeightedH10 (P.K_plus i) κ →L[ℝ]
      oversamplingAux2Subspace P κ κ_tilde V_h hn L hn₂ J i →L[ℝ] ℝ :=
  let Q₂ := oversamplingAux2Subspace P κ κ_tilde V_h hn L hn₂ J i
  (((ContinuousLinearMap.compL ℝ Q₂
      (Lp ℝ 2 (volume.restrict (P.K_plus i : Set (EuclideanSpace ℝ (Fin (d + 1)))))) ℝ).flip
    ((weightedValueL (P.K_plus i) κ).comp Q₂.subtypeL)).comp
    ((innerSL ℝ).comp (weightedValueL (P.K_plus i) κ)))

private def cem2ConstraintForm (i : ι_idx) :
    WeightedH10 (P.K_plus i) κ →L[ℝ]
      WithLp 2 (oversamplingAuxSubspace P κ κ_tilde V_h hn L i ×
        oversamplingAux2Subspace P κ κ_tilde V_h hn L hn₂ J i) →L[ℝ] ℝ :=
  let Q₁ := oversamplingAuxSubspace P κ κ_tilde V_h hn L i
  let Q₂ := oversamplingAux2Subspace P κ κ_tilde V_h hn L hn₂ J i
  let Qprod := WithLp 2 (Q₁ × Q₂)
  (((ContinuousLinearMap.compL ℝ Qprod Q₁ ℝ).flip (WithLp.fstL 2 ℝ Q₁ Q₂)).comp
      (cem2WeightedConstraint P κ κ_tilde V_h hn L i)) +
    (((ContinuousLinearMap.compL ℝ Qprod Q₂ ℝ).flip (WithLp.sndL 2 ℝ Q₁ Q₂)).comp
      (cem2UnweightedConstraint P κ κ_tilde V_h hn L hn₂ J i))

private lemma cem2ConstraintForm_apply (i : ι_idx) (v : WeightedH10 (P.K_plus i) κ)
    (q : WithLp 2 (oversamplingAuxSubspace P κ κ_tilde V_h hn L i ×
      oversamplingAux2Subspace P κ κ_tilde V_h hn L hn₂ J i)) :
    cem2ConstraintForm P κ κ_tilde V_h hn L hn₂ J i v q =
      weightedL2Form (P.K_plus i) κ_tilde (weightedValueL (P.K_plus i) κ v)
          (weightedValueL (P.K_plus i) κ q.fst.1) +
        ⟪weightedValueL (P.K_plus i) κ v, weightedValueL (P.K_plus i) κ q.snd.1⟫_ℝ :=
  rfl

private lemma cem2PrimalForm_coercive (i : ι_idx) (w : WeightedH10 (P.K_plus i) κ)
    (_ : w ∈ (cem2ConstraintForm P κ κ_tilde V_h hn L hn₂ J i).ker) :
    1 * ‖w‖ ^ 2 ≤ cem2PrimalForm P κ i w w := by
  rw [one_mul, cem2PrimalForm, innerSL_apply_apply, real_inner_self_eq_norm_sq]

private lemma cem2ConstraintForm_flip_ker_eq_bot (i : ι_idx) :
    LinearMap.ker ((cem2ConstraintForm P κ κ_tilde V_h hn L hn₂ J i).flip :
      WithLp 2 (oversamplingAuxSubspace P κ κ_tilde V_h hn L i ×
        oversamplingAux2Subspace P κ κ_tilde V_h hn L hn₂ J i) →ₗ[ℝ]
        StrongDual ℝ (WeightedH10 (P.K_plus i) κ)) = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro q hq
  let K_i_plus := P.K_plus i
  let val := weightedValueL K_i_plus κ
  let y : Lp ℝ 2 (volume.restrict (K_i_plus : Set (EuclideanSpace ℝ (Fin (d + 1))))) :=
    mulPermeabilityL K_i_plus κ_tilde (val q.fst.1) + val q.snd.1
  have hinner_v : ∀ v : WeightedH10 K_i_plus κ, ⟪val v, y⟫_ℝ = 0 := fun v ↦ by
    have hq_v : cem2ConstraintForm P κ κ_tilde V_h hn L hn₂ J i v q = 0 :=
      DFunLike.congr_fun hq v
    rw [cem2ConstraintForm_apply] at hq_v
    have hw : weightedL2Form K_i_plus κ_tilde (val v) (val q.fst.1) =
        ⟪val v, mulPermeabilityL K_i_plus κ_tilde (val q.fst.1)⟫_ℝ :=
      (weightedL2Form_symm K_i_plus κ_tilde _ _).trans <|
        (weightedL2Form_eq_inner K_i_plus κ_tilde _ _).trans (real_inner_comm _ _)
    dsimp only [y]
    rw [inner_add_right, ← hw]
    exact hq_v
  have hy_eq : (innerSL ℝ (E := Lp ℝ 2 (volume.restrict
      (K_i_plus : Set (EuclideanSpace ℝ (Fin (d + 1))))))).flip y = 0 := by
    have hfun : ((innerSL ℝ (E := Lp ℝ 2 (volume.restrict
        (K_i_plus : Set (EuclideanSpace ℝ (Fin (d + 1))))))).flip y : _ → ℝ) ∘ val =
        (0 : WeightedH10 K_i_plus κ → ℝ) :=
      funext hinner_v
    ext z
    exact congrFun ((denseRange_weightedValueL K_i_plus κ).equalizer
      ((innerSL ℝ).flip y).continuous continuous_const hfun) z
  have hy0 : y = 0 := by
    have hyy := DFunLike.congr_fun hy_eq y
    rw [ContinuousLinearMap.flip_apply, innerSL_apply_apply, zero_apply,
      inner_self_eq_zero] at hyy
    exact hyy
  have hy_snd : ⟪y, val q.snd.1⟫_ℝ = 0 := by rw [hy0, inner_zero_left]
  have hs_orth : weightedL2Form K_i_plus κ_tilde (val q.fst.1) (val q.snd.1) = 0 := by
    let emb₁ : WeightedH10 Ω κ := embedLocalToGlobal (P.K_plus_subset i) κ q.fst.1
    let emb₂ : WeightedH10 Ω κ := embedLocalToGlobal (P.K_plus_subset i) κ q.snd.1
    have h_sub : weightedL2Form K_i_plus κ_tilde (val q.fst.1) (val q.snd.1) =
        weightedL2Form Ω κ_tilde (weightedValueL Ω κ emb₁) (weightedValueL Ω κ emb₂) :=
      (weightedL2Form_value_embedLocalToGlobal (P.K_plus_subset i) κ κ_tilde
        q.fst.1 q.snd.1).symm
    have h_glob :
        weightedL2Form Ω κ_tilde (weightedValueL Ω κ emb₁) (weightedValueL Ω κ emb₂) =
          globalAuxForm P κ_tilde (weightedValueL Ω κ emb₁) (weightedValueL Ω κ emb₂) :=
      (globalAuxForm_eq_weightedL2Form P κ_tilde
        IsAlmostEverywherePartition.ae_mem_iUnion_K
        (weightedValueL Ω κ emb₁) (weightedValueL Ω κ emb₂)).symm
    have h_zero : globalAuxForm P κ_tilde (weightedValueL Ω κ emb₁) (weightedValueL Ω κ emb₂) = 0 :=
      globalAuxForm_eq_zero_of_mem_kernelSpaceVtilde_right P κ κ_tilde V_h hn L
        (embedLocalToGlobal_oversamplingAux_mem_globalAux P κ κ_tilde V_h hn L i q.fst.2)
        ((globalAux2Subspace_le_kernelSpaceVtilde P κ κ_tilde V_h hn L hn₂ J)
          (embedLocalToGlobal_oversamplingAux2_mem_globalAux2 P κ κ_tilde V_h hn L hn₂ J i
            q.snd.2))
    exact h_sub.trans (h_glob.trans h_zero)
  have hsplit : ⟪y, val q.snd.1⟫_ℝ =
      weightedL2Form K_i_plus κ_tilde (val q.fst.1) (val q.snd.1) + ‖val q.snd.1‖ ^ 2 := by
    dsimp only [y]
    rw [inner_add_left, ← weightedL2Form_eq_inner K_i_plus κ_tilde, real_inner_self_eq_norm_sq]
  have hnorm_snd : ‖val q.snd.1‖ ^ 2 = 0 := by linarith only [hy_snd, hs_orth, hsplit]
  have hq2_val0 : val q.snd.1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_snd)
  have hq2_zero : q.snd = 0 :=
    Subtype.ext (weightedValueL_injective K_i_plus κ (hq2_val0.trans (map_zero _).symm))
  have hq1_zero_l2 : weightedL2Form K_i_plus κ_tilde (val q.fst.1) (val q.fst.1) = 0 := by
    have h0 : ⟪val q.fst.1, y⟫_ℝ = 0 := hinner_v q.fst.1
    have h1 : ⟪val q.fst.1, mulPermeabilityL K_i_plus κ_tilde (val q.fst.1) + val q.snd.1⟫_ℝ =
        ⟪val q.fst.1, mulPermeabilityL K_i_plus κ_tilde (val q.fst.1)⟫_ℝ +
          ⟪val q.fst.1, val q.snd.1⟫_ℝ :=
      inner_add_right _ _ _
    have h2 : ⟪val q.fst.1, val q.snd.1⟫_ℝ = 0 := by rw [hq2_val0, inner_zero_right]
    have h3 : ⟪val q.fst.1, mulPermeabilityL K_i_plus κ_tilde (val q.fst.1)⟫_ℝ = 0 := by
      have hy_eq_def : y = mulPermeabilityL K_i_plus κ_tilde (val q.fst.1) + val q.snd.1 := rfl
      linarith only [h0, h1, h2, congrArg (⟪val q.fst.1, ·⟫_ℝ) hy_eq_def]
    exact (weightedL2Form_eq_inner K_i_plus κ_tilde (val q.fst.1) (val q.fst.1)).trans
      ((real_inner_comm _ _).trans h3)
  obtain ⟨C, hC, hcoerc⟩ := isCoercive_weightedL2Form K_i_plus κ_tilde
  have hle : C * ‖val q.fst.1‖ * ‖val q.fst.1‖ ≤ 0 := (hcoerc (val q.fst.1)).trans_eq hq1_zero_l2
  have hnorm_fst : ‖val q.fst.1‖ = 0 := by
    by_contra hne
    have hpos : 0 < ‖val q.fst.1‖ := (norm_nonneg _).lt_of_ne' hne
    linarith only [hle, mul_pos (mul_pos hC hpos) hpos]
  have hq1_zero : q.fst = 0 :=
    Subtype.ext (weightedValueL_injective K_i_plus κ ((norm_eq_zero.mp hnorm_fst).trans
      (map_zero _).symm))
  exact (WithLp.ofLp_injective 2) (Prod.ext hq1_zero hq2_zero)

private lemma exists_cem2Constraint_infSup (i : ι_idx) :
    ∃ β : ℝ, (cem2ConstraintForm P κ κ_tilde V_h hn L hn₂ J i).flip.SatisfiesInfSupWith β :=
  exists_satisfiesInfSupWith_of_finiteDimensional
    (cem2ConstraintForm P κ κ_tilde V_h hn L hn₂ J i).flip
    (cem2ConstraintForm_flip_ker_eq_bot P κ κ_tilde V_h hn L hn₂ J i)

private def cem2AuxVec (i : ι_idx) (k : Fin (n₂ i)) : WeightedH10 (P.K_plus i) κ :=
  embedLocalToGlobal (SetLike.coe_subset_coe.mpr (P.K_le_K_plus i)) κ
    (galerkinLocal2Eigenbasis P κ κ_tilde V_h hn L hn₂ i k : WeightedH10 (P.K i) κ)

private def cem2RhsFunc (i : ι_idx) (k : Fin (n₂ i)) :
    StrongDual ℝ (WithLp 2 (oversamplingAuxSubspace P κ κ_tilde V_h hn L i ×
      oversamplingAux2Subspace P κ κ_tilde V_h hn L hn₂ J i)) :=
  let Q₁ := oversamplingAuxSubspace P κ κ_tilde V_h hn L i
  let Q₂ := oversamplingAux2Subspace P κ κ_tilde V_h hn L hn₂ J i
  (cem2UnweightedConstraint P κ κ_tilde V_h hn L hn₂ J i
      (cem2AuxVec P κ κ_tilde V_h hn L hn₂ i k)).comp
    (WithLp.sndL 2 ℝ Q₁ Q₂)

private def cem2LocalMultiplierInOversampling (i : ι_idx) (k : Fin (n₂ i)) :
    WithLp 2 (oversamplingAuxSubspace P κ κ_tilde V_h hn L i ×
      oversamplingAux2Subspace P κ κ_tilde V_h hn L hn₂ J i) :=
  let Q₁ := oversamplingAuxSubspace P κ κ_tilde V_h hn L i
  let Q₂ := oversamplingAux2Subspace P κ κ_tilde V_h hn L hn₂ J i
  have : CompleteSpace Q₁ := FiniteDimensional.completeSpace ℝ Q₁
  have : CompleteSpace Q₂ := FiniteDimensional.completeSpace ℝ Q₂
  let b₂ := cem2ConstraintForm P κ κ_tilde V_h hn L hn₂ J i
  ContinuousLinearMap.brezziMultiplier (cem2PrimalForm P κ i) b₂ zero_lt_one
    (cem2PrimalForm_coercive P κ κ_tilde V_h hn L hn₂ J i)
    (exists_cem2Constraint_infSup P κ κ_tilde V_h hn L hn₂ J i).choose_spec
    0 (cem2RhsFunc P κ κ_tilde V_h hn L hn₂ J i k)

/-- Local second-space multiscale basis function $\zeta_j^{(i)} \in V(K_i^+)$ solving the
two-constraint Brezzi saddle-point problem `(\ref{eq:v2a})`–`(\ref{eq:v2c})` on `P.K_plus i`. -/
def cem2LocalBasisFunInOversampling (i : ι_idx) (k : Fin (n₂ i)) :
    WeightedH10 (P.K_plus i) κ :=
  let Q₁ := oversamplingAuxSubspace P κ κ_tilde V_h hn L i
  let Q₂ := oversamplingAux2Subspace P κ κ_tilde V_h hn L hn₂ J i
  have : CompleteSpace Q₁ := FiniteDimensional.completeSpace ℝ Q₁
  have : CompleteSpace Q₂ := FiniteDimensional.completeSpace ℝ Q₂
  let b₂ := cem2ConstraintForm P κ κ_tilde V_h hn L hn₂ J i
  ContinuousLinearMap.brezziPrimal (cem2PrimalForm P κ i) b₂ zero_lt_one
    (cem2PrimalForm_coercive P κ κ_tilde V_h hn L hn₂ J i)
    (exists_cem2Constraint_infSup P κ κ_tilde V_h hn L hn₂ J i).choose_spec
    0 (cem2RhsFunc P κ κ_tilde V_h hn L hn₂ J i k)

/-- Global second-space multiscale basis function $\zeta_j^{(i)} \in H^1_0(\Omega)$ obtained by
zero extension of `cem2LocalBasisFunInOversampling ... i k` from `P.K_plus i` to `Ω`. -/
def cem2LocalBasisFun (i : ι_idx) (k : Fin (n₂ i)) : WeightedH10 Ω κ :=
  embedLocalToGlobal (P.K_plus_subset i) κ
    (cem2LocalBasisFunInOversampling P κ κ_tilde V_h hn L hn₂ J i k)

/-- First Lagrange multiplier $\mu_j^{(i),1} \in V_{\mathrm{aux}}$ in `(\ref{eq:v2a})`. -/
def cem2LocalMultiplier1 (i : ι_idx) (k : Fin (n₂ i)) : WeightedH10 Ω κ :=
  embedLocalToGlobal (P.K_plus_subset i) κ
    (cem2LocalMultiplierInOversampling P κ κ_tilde V_h hn L hn₂ J i k).fst.1

/-- Second Lagrange multiplier $\mu_j^{(i),2} \in V_{\mathrm{aux},2}$ in `(\ref{eq:v2a})`. -/
def cem2LocalMultiplier2 (i : ι_idx) (k : Fin (n₂ i)) : WeightedH10 Ω κ :=
  embedLocalToGlobal (P.K_plus_subset i) κ
    (cem2LocalMultiplierInOversampling P κ κ_tilde V_h hn L hn₂ J i k).snd.1

theorem cem2LocalMultiplier1_mem_globalAuxSubspace (i : ι_idx) (k : Fin (n₂ i)) :
    cem2LocalMultiplier1 P κ κ_tilde V_h hn L hn₂ J i k ∈
      globalAuxSubspace P κ κ_tilde V_h hn L :=
  embedLocalToGlobal_oversamplingAux_mem_globalAux P κ κ_tilde V_h hn L i
    (cem2LocalMultiplierInOversampling P κ κ_tilde V_h hn L hn₂ J i k).fst.2

theorem cem2LocalMultiplier2_mem_globalAux2Subspace (i : ι_idx) (k : Fin (n₂ i)) :
    cem2LocalMultiplier2 P κ κ_tilde V_h hn L hn₂ J i k ∈
      globalAux2Subspace P κ κ_tilde V_h hn L hn₂ J :=
  embedLocalToGlobal_oversamplingAux2_mem_globalAux2 P κ κ_tilde V_h hn L hn₂ J i
    (cem2LocalMultiplierInOversampling P κ κ_tilde V_h hn L hn₂ J i k).snd.2

theorem cem2LocalMultiplier2_mem_kernelSpaceVtilde (i : ι_idx) (k : Fin (n₂ i)) :
    cem2LocalMultiplier2 P κ κ_tilde V_h hn L hn₂ J i k ∈
      kernelSpaceVtilde P κ κ_tilde V_h hn L :=
  globalAux2Subspace_le_kernelSpaceVtilde P κ κ_tilde V_h hn L hn₂ J
    (cem2LocalMultiplier2_mem_globalAux2Subspace P κ κ_tilde V_h hn L hn₂ J i k)

end CEM2Construction

/-! ### 2. Variational identities (`eq:v2a`–`eq:v2c`), `V_{H,2} ≤ Ṽ`, and basis independence -/

section CEM2Properties

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
  {ι_idx : Type*} [Fintype ι_idx]
  (P : CoarseMultiscalePartition Ω ι_idx)
  (κ κ_tilde : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
  [IsSlabBoundedDomain Ω] [IsUniformlyEllipticOn Ω κ] [IsUniformlyEllipticOn Ω κ_tilde]
  [IsAlmostEverywherePartition P]
  (V_h : ∀ i : ι_idx, Submodule ℝ (WeightedH10 (P.K i) κ))
  [∀ i : ι_idx, FiniteDimensional ℝ (V_h i)]
  {n : ι_idx → ℕ} (hn : ∀ i : ι_idx, Module.finrank ℝ (V_h i) = n i)
  (L : ι_idx → ℕ)
  {n₂ : ι_idx → ℕ}
  (hn₂ : ∀ i : ι_idx, Module.finrank ℝ (localGalerkinKernelSubspace P κ κ_tilde V_h hn L i) = n₂ i)
  (J : ι_idx → ℕ)

private lemma cem2BasisFunInOversampling_brezziPrimal_eq (i : ι_idx) (k : Fin (n₂ i))
    (v : WeightedH10 (P.K_plus i) κ) :
    cem2PrimalForm P κ i (cem2LocalBasisFunInOversampling P κ κ_tilde V_h hn L hn₂ J i k) v +
      cem2ConstraintForm P κ κ_tilde V_h hn L hn₂ J i v
        (cem2LocalMultiplierInOversampling P κ κ_tilde V_h hn L hn₂ J i k) = 0 :=
  let Q₁ := oversamplingAuxSubspace P κ κ_tilde V_h hn L i
  let Q₂ := oversamplingAux2Subspace P κ κ_tilde V_h hn L hn₂ J i
  have : CompleteSpace Q₁ := FiniteDimensional.completeSpace ℝ Q₁
  have : CompleteSpace Q₂ := FiniteDimensional.completeSpace ℝ Q₂
  let b₂ := cem2ConstraintForm P κ κ_tilde V_h hn L hn₂ J i
  ContinuousLinearMap.brezziPrimal_eq (cem2PrimalForm P κ i) b₂ zero_lt_one
    (cem2PrimalForm_coercive P κ κ_tilde V_h hn L hn₂ J i)
    (exists_cem2Constraint_infSup P κ κ_tilde V_h hn L hn₂ J i).choose_spec
    0 (cem2RhsFunc P κ κ_tilde V_h hn L hn₂ J i k) v

private lemma cem2BasisFunInOversampling_brezziConstraint_eq (i : ι_idx) (k : Fin (n₂ i))
    (q : WithLp 2 (oversamplingAuxSubspace P κ κ_tilde V_h hn L i ×
      oversamplingAux2Subspace P κ κ_tilde V_h hn L hn₂ J i)) :
    cem2ConstraintForm P κ κ_tilde V_h hn L hn₂ J i
        (cem2LocalBasisFunInOversampling P κ κ_tilde V_h hn L hn₂ J i k) q =
      cem2RhsFunc P κ κ_tilde V_h hn L hn₂ J i k q :=
  let Q₁ := oversamplingAuxSubspace P κ κ_tilde V_h hn L i
  let Q₂ := oversamplingAux2Subspace P κ κ_tilde V_h hn L hn₂ J i
  have : CompleteSpace Q₁ := FiniteDimensional.completeSpace ℝ Q₁
  have : CompleteSpace Q₂ := FiniteDimensional.completeSpace ℝ Q₂
  let b₂ := cem2ConstraintForm P κ κ_tilde V_h hn L hn₂ J i
  ContinuousLinearMap.brezziConstraint_eq (cem2PrimalForm P κ i) b₂ zero_lt_one
    (cem2PrimalForm_coercive P κ κ_tilde V_h hn L hn₂ J i)
    (exists_cem2Constraint_infSup P κ κ_tilde V_h hn L hn₂ J i).choose_spec
    0 (cem2RhsFunc P κ κ_tilde V_h hn L hn₂ J i k) q

/-- **First `V_{H,2}` saddle-point equation (`\ref{eq:v2a}`, `paper1.tex`, line 673)**:
`a(ζ_j^{(i)}, v) + s(μ_j^{(i),1}, v) + (μ_j^{(i),2}, v) = 0` for all `v ∈ V(K_i^+)`. -/
theorem cem2LocalBasisFun_primal_eq (i : ι_idx) (k : Fin (n₂ i))
    (v : WeightedH10 (P.K_plus i) κ) :
    weightedDirichletForm Ω κ (cem2LocalBasisFun P κ κ_tilde V_h hn L hn₂ J i k).toW1p0
        (embedLocalToGlobal (P.K_plus_subset i) κ v).toW1p0 +
      globalAuxForm P κ_tilde
        (weightedValueL Ω κ (cem2LocalMultiplier1 P κ κ_tilde V_h hn L hn₂ J i k))
        (weightedValueL Ω κ (embedLocalToGlobal (P.K_plus_subset i) κ v)) +
      ⟪weightedValueL Ω κ (cem2LocalMultiplier2 P κ κ_tilde V_h hn L hn₂ J i k),
        weightedValueL Ω κ (embedLocalToGlobal (P.K_plus_subset i) κ v)⟫_ℝ = 0 := by
  have hbrezzi := cem2BasisFunInOversampling_brezziPrimal_eq P κ κ_tilde V_h hn L hn₂ J i k v
  have ha_eq : weightedDirichletForm Ω κ
      (cem2LocalBasisFun P κ κ_tilde V_h hn L hn₂ J i k).toW1p0
      (embedLocalToGlobal (P.K_plus_subset i) κ v).toW1p0 =
      cem2PrimalForm P κ i (cem2LocalBasisFunInOversampling P κ κ_tilde V_h hn L hn₂ J i k) v :=
    (congrArg₂ (fun a b ↦ weightedDirichletForm Ω κ a b)
      (toW1p0_embedLocalToGlobal (P.K_plus_subset i) κ _)
      (toW1p0_embedLocalToGlobal (P.K_plus_subset i) κ v)).trans
      ((weightedDirichletForm_subdomainEmbed (P.K_plus_subset i) κ _ _).trans
        (WeightedH10.inner_apply _ _).symm)
  have hs_eq : globalAuxForm P κ_tilde
      (weightedValueL Ω κ (cem2LocalMultiplier1 P κ κ_tilde V_h hn L hn₂ J i k))
      (weightedValueL Ω κ (embedLocalToGlobal (P.K_plus_subset i) κ v)) =
      weightedL2Form (P.K_plus i) κ_tilde (weightedValueL (P.K_plus i) κ v)
        (weightedValueL (P.K_plus i) κ
          (cem2LocalMultiplierInOversampling P κ κ_tilde V_h hn L hn₂ J i k).fst.1) :=
    (globalAuxForm_eq_weightedL2Form P κ_tilde
      IsAlmostEverywherePartition.ae_mem_iUnion_K _ _).trans <|
      (weightedL2Form_value_embedLocalToGlobal (P.K_plus_subset i) κ κ_tilde _ _).trans
        (weightedL2Form_symm (P.K_plus i) κ_tilde _ _)
  have hl2_eq : ⟪weightedValueL Ω κ (cem2LocalMultiplier2 P κ κ_tilde V_h hn L hn₂ J i k),
      weightedValueL Ω κ (embedLocalToGlobal (P.K_plus_subset i) κ v)⟫_ℝ =
      ⟪weightedValueL (P.K_plus i) κ v, weightedValueL (P.K_plus i) κ
        (cem2LocalMultiplierInOversampling P κ κ_tilde V_h hn L hn₂ J i k).snd.1⟫_ℝ :=
    (congrArg₂ (inner ℝ) (weightedValueL_embedLocalToGlobal (P.K_plus_subset i) κ _)
      (weightedValueL_embedLocalToGlobal (P.K_plus_subset i) κ v)).trans <|
      (inner_l2SubdomainEmbed (P.K_plus_subset i) _ _).trans (real_inner_comm _ _)
  rw [cem2ConstraintForm_apply] at hbrezzi
  linarith only [hbrezzi, ha_eq, hs_eq, hl2_eq]

/-- Local form of `(\ref{eq:v2b})`: `s(ζ_j^{(i)}, ν) = 0` for all `ν ∈ V_aux(K_i^+)`. -/
theorem cem2LocalBasisFun_aux1_eq_local (i : ι_idx) (k : Fin (n₂ i))
    {ν : WeightedH10 (P.K_plus i) κ}
    (hν : ν ∈ oversamplingAuxSubspace P κ κ_tilde V_h hn L i) :
    globalAuxForm P κ_tilde
        (weightedValueL Ω κ (cem2LocalBasisFun P κ κ_tilde V_h hn L hn₂ J i k))
        (weightedValueL Ω κ (embedLocalToGlobal (P.K_plus_subset i) κ ν)) = 0 := by
  let Q₁ := oversamplingAuxSubspace P κ κ_tilde V_h hn L i
  let Q₂ := oversamplingAux2Subspace P κ κ_tilde V_h hn L hn₂ J i
  let q : WithLp 2 (Q₁ × Q₂) := WithLp.toLp 2 (⟨ν, hν⟩, 0)
  have hbrezzi :=
    cem2BasisFunInOversampling_brezziConstraint_eq P κ κ_tilde V_h hn L hn₂ J i k q
  have hq_snd : (WithLp.sndL 2 ℝ Q₁ Q₂) q = 0 := rfl
  have hrhs0 : cem2RhsFunc P κ κ_tilde V_h hn L hn₂ J i k q = 0 := by
    change (cem2UnweightedConstraint P κ κ_tilde V_h hn L hn₂ J i
        (cem2AuxVec P κ κ_tilde V_h hn L hn₂ i k)) ((WithLp.sndL 2 ℝ Q₁ Q₂) q) = 0
    rw [hq_snd, map_zero]
  have hb2_q : cem2ConstraintForm P κ κ_tilde V_h hn L hn₂ J i
        (cem2LocalBasisFunInOversampling P κ κ_tilde V_h hn L hn₂ J i k) q =
      weightedL2Form (P.K_plus i) κ_tilde
        (weightedValueL (P.K_plus i) κ
          (cem2LocalBasisFunInOversampling P κ κ_tilde V_h hn L hn₂ J i k))
        (weightedValueL (P.K_plus i) κ ν) := by
    have h_inner0 : ⟪weightedValueL (P.K_plus i) κ
        (cem2LocalBasisFunInOversampling P κ κ_tilde V_h hn L hn₂ J i k),
        weightedValueL (P.K_plus i) κ (q.snd : WeightedH10 (P.K_plus i) κ)⟫_ℝ = 0 := by
      have hsnd : (q.snd : WeightedH10 (P.K_plus i) κ) = 0 := rfl
      rw [hsnd, map_zero, inner_zero_right]
    have hfst : (q.fst : WeightedH10 (P.K_plus i) κ) = ν := rfl
    exact (cem2ConstraintForm_apply P κ κ_tilde V_h hn L hn₂ J i _ q).trans
      ((congrArg₂ (· + ·) (by rw [hfst]) h_inner0).trans (add_zero _))
  have hlhs : globalAuxForm P κ_tilde
      (weightedValueL Ω κ (cem2LocalBasisFun P κ κ_tilde V_h hn L hn₂ J i k))
      (weightedValueL Ω κ (embedLocalToGlobal (P.K_plus_subset i) κ ν)) =
      cem2ConstraintForm P κ κ_tilde V_h hn L hn₂ J i
        (cem2LocalBasisFunInOversampling P κ κ_tilde V_h hn L hn₂ J i k) q :=
    ((globalAuxForm_eq_weightedL2Form P κ_tilde
      IsAlmostEverywherePartition.ae_mem_iUnion_K _ _).trans
      (weightedL2Form_value_embedLocalToGlobal (P.K_plus_subset i) κ κ_tilde _ _)).trans
      hb2_q.symm
  exact hlhs.trans (hbrezzi.trans hrhs0)

/-- **Second `V_{H,2}` saddle-point equation (`\ref{eq:v2b}`, `paper1.tex`, line 674)**:
under `IsCoarseOversampling P`, `s(ζ_j^{(i)}, ν) = 0` for **every** `ν ∈ V_aux`. -/
theorem cem2LocalBasisFun_aux1_eq [IsCoarseOversampling P] (i : ι_idx) (k : Fin (n₂ i))
    {ν : WeightedH10 Ω κ} (hν : ν ∈ globalAuxSubspace P κ κ_tilde V_h hn L) :
    globalAuxForm P κ_tilde
        (weightedValueL Ω κ (cem2LocalBasisFun P κ κ_tilde V_h hn L hn₂ J i k))
        (weightedValueL Ω κ ν) = 0 := by
  classical
  rw [globalAuxSubspace_eq_span_auxBasis] at hν
  refine Submodule.span_induction (fun x hx ↦ ?_) (by simp only [map_zero])
    (fun x y _ _ hpx hpy ↦ by simp only [map_add, hpx, hpy, add_zero])
    (fun r x _ hpx ↦ by simp only [map_smul, smul_eq_mul, hpx, mul_zero]) hν
  rcases hx with ⟨⟨m, j⟩, rfl⟩
  dsimp only
  let w : WeightedH10 (P.K m) κ :=
    (galerkinLocalEigenbasis (P.K m) κ κ_tilde (V_h m) (hn m) j.1 : WeightedH10 (P.K m) κ)
  rcases IsCoarseOversampling.le_or_disjoint (P := P) i m with hm | hdisj
  · let ν_loc : WeightedH10 (P.K_plus i) κ :=
      embedLocalToGlobal (SetLike.coe_subset_coe.mpr hm) κ w
    have hν_loc : ν_loc ∈ oversamplingAuxSubspace P κ κ_tilde V_h hn L i :=
      embedLocalToGlobal_mem_oversamplingAuxSubspace P κ κ_tilde V_h hn L i m hm
        (galerkinLocalEigenbasis_mem_localAuxSubspace (P.K m) κ κ_tilde (V_h m) (hn m) j.1 j.2)
    have htrans : embedLocalToGlobal (P.K_plus_subset i) κ ν_loc =
        embedLocalToGlobal (P.K_subset m) κ w :=
      embedLocalToGlobal_trans (SetLike.coe_subset_coe.mpr hm) (P.K_plus_subset i) κ w
    rw [← htrans]
    exact cem2LocalBasisFun_aux1_eq_local P κ κ_tilde V_h hn L hn₂ J i k hν_loc
  · exact globalAuxForm_value_embedLocalToGlobal_eq_zero_of_disjoint P (P.K_plus_subset i)
      (P.K_subset m) hdisj.symm κ κ_tilde _ w

/-- Local form of `(\ref{eq:v2c})`: `(ζ_j^{(i)}, ν)_{L²(Ω)} = (ξ_j^{(i)}, ν)_{L²(Ω)}` for all
`ν ∈ V_{aux,2}(K_i^+)`. -/
theorem cem2LocalBasisFun_aux2_eq_local (i : ι_idx) (k : Fin (n₂ i))
    {ν : WeightedH10 (P.K_plus i) κ}
    (hν : ν ∈ oversamplingAux2Subspace P κ κ_tilde V_h hn L hn₂ J i) :
    ⟪weightedValueL Ω κ (cem2LocalBasisFun P κ κ_tilde V_h hn L hn₂ J i k),
        weightedValueL Ω κ (embedLocalToGlobal (P.K_plus_subset i) κ ν)⟫_ℝ =
      ⟪weightedValueL Ω κ (embedLocalToGlobal (P.K_subset i) κ
          (galerkinLocal2Eigenbasis P κ κ_tilde V_h hn L hn₂ i k : WeightedH10 (P.K i) κ)),
        weightedValueL Ω κ (embedLocalToGlobal (P.K_plus_subset i) κ ν)⟫_ℝ := by
  let Q₁ := oversamplingAuxSubspace P κ κ_tilde V_h hn L i
  let Q₂ := oversamplingAux2Subspace P κ κ_tilde V_h hn L hn₂ J i
  let q : WithLp 2 (Q₁ × Q₂) := WithLp.toLp 2 (0, ⟨ν, hν⟩)
  have hbrezzi :=
    cem2BasisFunInOversampling_brezziConstraint_eq P κ κ_tilde V_h hn L hn₂ J i k q
  have hb2_q : cem2ConstraintForm P κ κ_tilde V_h hn L hn₂ J i
        (cem2LocalBasisFunInOversampling P κ κ_tilde V_h hn L hn₂ J i k) q =
      ⟪weightedValueL (P.K_plus i) κ
          (cem2LocalBasisFunInOversampling P κ κ_tilde V_h hn L hn₂ J i k),
        weightedValueL (P.K_plus i) κ ν⟫_ℝ := by
    have h_form0 : weightedL2Form (P.K_plus i) κ_tilde
        (weightedValueL (P.K_plus i) κ
          (cem2LocalBasisFunInOversampling P κ κ_tilde V_h hn L hn₂ J i k))
        (weightedValueL (P.K_plus i) κ (q.fst : WeightedH10 (P.K_plus i) κ)) = 0 := by
      have hfst : (q.fst : WeightedH10 (P.K_plus i) κ) = 0 := rfl
      rw [hfst, map_zero, map_zero]
    have hsnd : (q.snd : WeightedH10 (P.K_plus i) κ) = ν := rfl
    exact (cem2ConstraintForm_apply P κ κ_tilde V_h hn L hn₂ J i _ q).trans
      ((congrArg₂ (· + ·) h_form0 (by rw [hsnd])).trans (zero_add _))
  have hrhs_q : cem2RhsFunc P κ κ_tilde V_h hn L hn₂ J i k q =
      ⟪weightedValueL (P.K_plus i) κ (cem2AuxVec P κ κ_tilde V_h hn L hn₂ i k),
        weightedValueL (P.K_plus i) κ ν⟫_ℝ :=
    rfl
  have hlhs : ⟪weightedValueL Ω κ (cem2LocalBasisFun P κ κ_tilde V_h hn L hn₂ J i k),
      weightedValueL Ω κ (embedLocalToGlobal (P.K_plus_subset i) κ ν)⟫_ℝ =
      ⟪weightedValueL (P.K_plus i) κ
          (cem2LocalBasisFunInOversampling P κ κ_tilde V_h hn L hn₂ J i k),
        weightedValueL (P.K_plus i) κ ν⟫_ℝ :=
    (congrArg₂ (inner ℝ) (weightedValueL_embedLocalToGlobal (P.K_plus_subset i) κ _)
      (weightedValueL_embedLocalToGlobal (P.K_plus_subset i) κ ν)).trans
      (inner_l2SubdomainEmbed (P.K_plus_subset i) _ _)
  have htrans : embedLocalToGlobal (P.K_subset i) κ
        (galerkinLocal2Eigenbasis P κ κ_tilde V_h hn L hn₂ i k : WeightedH10 (P.K i) κ) =
      embedLocalToGlobal (P.K_plus_subset i) κ (cem2AuxVec P κ κ_tilde V_h hn L hn₂ i k) :=
    (embedLocalToGlobal_trans (SetLike.coe_subset_coe.mpr (P.K_le_K_plus i))
      (P.K_plus_subset i) κ _).symm
  have hrhs : ⟪weightedValueL Ω κ (embedLocalToGlobal (P.K_subset i) κ
          (galerkinLocal2Eigenbasis P κ κ_tilde V_h hn L hn₂ i k : WeightedH10 (P.K i) κ)),
        weightedValueL Ω κ (embedLocalToGlobal (P.K_plus_subset i) κ ν)⟫_ℝ =
      ⟪weightedValueL (P.K_plus i) κ (cem2AuxVec P κ κ_tilde V_h hn L hn₂ i k),
        weightedValueL (P.K_plus i) κ ν⟫_ℝ :=
    (congrArg (fun x ↦ ⟪weightedValueL Ω κ x, _⟫_ℝ) htrans).trans <|
      (congrArg₂ (inner ℝ) (weightedValueL_embedLocalToGlobal (P.K_plus_subset i) κ _)
        (weightedValueL_embedLocalToGlobal (P.K_plus_subset i) κ ν)).trans
        (inner_l2SubdomainEmbed (P.K_plus_subset i) _ _)
  exact hlhs.trans (hb2_q.symm.trans (hbrezzi.trans (hrhs_q.trans hrhs.symm)))

/-- **Third `V_{H,2}` saddle-point equation (`\ref{eq:v2c}`, `paper1.tex`, line 675)**:
under `IsCoarseOversampling P`, `(ζ_j^{(i)}, ν)_{L²(Ω)} = (ξ_j^{(i)}, ν)_{L²(Ω)}` for
**every** `ν ∈ V_{aux,2}`. -/
theorem cem2LocalBasisFun_aux2_eq [IsCoarseOversampling P] (i : ι_idx) (k : Fin (n₂ i))
    {ν : WeightedH10 Ω κ} (hν : ν ∈ globalAux2Subspace P κ κ_tilde V_h hn L hn₂ J) :
    ⟪weightedValueL Ω κ (cem2LocalBasisFun P κ κ_tilde V_h hn L hn₂ J i k),
        weightedValueL Ω κ ν⟫_ℝ =
      ⟪weightedValueL Ω κ (embedLocalToGlobal (P.K_subset i) κ
          (galerkinLocal2Eigenbasis P κ κ_tilde V_h hn L hn₂ i k : WeightedH10 (P.K i) κ)),
        weightedValueL Ω κ ν⟫_ℝ := by
  classical
  rw [globalAux2Subspace_eq_span_aux2Basis] at hν
  refine Submodule.span_induction (fun x hx ↦ ?_) (by simp only [map_zero, inner_zero_right])
    (fun x y _ _ hpx hpy ↦ by simp only [map_add, inner_add_right, hpx, hpy])
    (fun r x _ hpx ↦ by simp only [map_smul, real_inner_smul_right, hpx]) hν
  rcases hx with ⟨⟨m, j⟩, rfl⟩
  dsimp only
  let w : WeightedH10 (P.K m) κ :=
    (galerkinLocal2Eigenbasis P κ κ_tilde V_h hn L hn₂ m j.1 : WeightedH10 (P.K m) κ)
  rcases IsCoarseOversampling.le_or_disjoint (P := P) i m with hm | hdisj
  · let ν_loc : WeightedH10 (P.K_plus i) κ :=
      embedLocalToGlobal (SetLike.coe_subset_coe.mpr hm) κ w
    have hν_loc : ν_loc ∈ oversamplingAux2Subspace P κ κ_tilde V_h hn L hn₂ J i :=
      embedLocalToGlobal_mem_oversamplingAux2Subspace P κ κ_tilde V_h hn L hn₂ J i m hm
        (galerkinLocal2Eigenbasis_mem_localAux2Subspace P κ κ_tilde V_h hn L hn₂ J m j.1 j.2)
    have htrans : embedLocalToGlobal (P.K_plus_subset i) κ ν_loc =
        embedLocalToGlobal (P.K_subset m) κ w :=
      embedLocalToGlobal_trans (SetLike.coe_subset_coe.mpr hm) (P.K_plus_subset i) κ w
    rw [← htrans]
    exact cem2LocalBasisFun_aux2_eq_local P κ κ_tilde V_h hn L hn₂ J i k hν_loc
  · have hlhs : ⟪weightedValueL Ω κ (cem2LocalBasisFun P κ κ_tilde V_h hn L hn₂ J i k),
        weightedValueL Ω κ (embedLocalToGlobal (P.K_subset m) κ w)⟫_ℝ = 0 :=
      (congrArg₂ (inner ℝ) (weightedValueL_embedLocalToGlobal (P.K_plus_subset i) κ _)
        (weightedValueL_embedLocalToGlobal (P.K_subset m) κ w)).trans
        (inner_l2SubdomainEmbed_eq_zero_of_disjoint (P.K_plus_subset i) (P.K_subset m)
          hdisj.symm _ _)
    have hdisj_im : Disjoint (P.K i : Set (EuclideanSpace ℝ (Fin (d + 1))))
        (P.K m : Set (EuclideanSpace ℝ (Fin (d + 1)))) :=
      hdisj.symm.mono_left (SetLike.coe_subset_coe.mpr (P.K_le_K_plus i))
    have hrhs : ⟪weightedValueL Ω κ (embedLocalToGlobal (P.K_subset i) κ
          (galerkinLocal2Eigenbasis P κ κ_tilde V_h hn L hn₂ i k : WeightedH10 (P.K i) κ)),
        weightedValueL Ω κ (embedLocalToGlobal (P.K_subset m) κ w)⟫_ℝ = 0 :=
      (congrArg₂ (inner ℝ) (weightedValueL_embedLocalToGlobal (P.K_subset i) κ _)
        (weightedValueL_embedLocalToGlobal (P.K_subset m) κ w)).trans
        (inner_l2SubdomainEmbed_eq_zero_of_disjoint (P.K_subset i) (P.K_subset m) hdisj_im _ _)
    exact hlhs.trans hrhs.symm

/-- Second multiscale finite element space $V_{H,2} = \mathrm{span}\{\zeta_j^{(i)} :
i \in \iota, j < J_i\}$ (`paper1.tex`, line 677). -/
def multiscaleAuxSubspaceVH2 : Submodule ℝ (WeightedH10 Ω κ) :=
  Submodule.span ℝ (Set.range fun p : (i : ι_idx) × {k : Fin (n₂ i) // (k : ℕ) < J i} ↦
    cem2LocalBasisFun P κ κ_tilde V_h hn L hn₂ J p.1 p.2.1)

/-- `multiscaleAuxSubspaceVH2` is finite-dimensional. -/
instance instFiniteDimensionalMultiscaleAuxSubspaceVH2 :
    FiniteDimensional ℝ (multiscaleAuxSubspaceVH2 P κ κ_tilde V_h hn L hn₂ J) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

/-- Defining equation for `multiscaleAuxSubspaceVH2`. -/
theorem multiscaleAuxSubspaceVH2_def :
    multiscaleAuxSubspaceVH2 P κ κ_tilde V_h hn L hn₂ J =
      Submodule.span ℝ (Set.range fun p : (i : ι_idx) × {k : Fin (n₂ i) // (k : ℕ) < J i} ↦
        cem2LocalBasisFun P κ κ_tilde V_h hn L hn₂ J p.1 p.2.1) := by
  unfold multiscaleAuxSubspaceVH2; rfl

/-- Every second-space multiscale basis function `ζ_k^{(i)}` with `(k : ℕ) < J i` belongs to
`multiscaleAuxSubspaceVH2`. -/
theorem cem2LocalBasisFun_mem_multiscaleAuxSubspaceVH2 (i : ι_idx) (k : Fin (n₂ i))
    (hk : (k : ℕ) < J i) :
    cem2LocalBasisFun P κ κ_tilde V_h hn L hn₂ J i k ∈
      multiscaleAuxSubspaceVH2 P κ κ_tilde V_h hn L hn₂ J := by
  rw [multiscaleAuxSubspaceVH2_def]
  exact Submodule.subset_span ⟨⟨i, ⟨k, hk⟩⟩, rfl⟩

/-- Under `IsCoarseOversampling P`, every second-space basis function `ζ_j^{(i)}` lies in
`kernelSpaceVtilde`. -/
theorem cem2LocalBasisFun_mem_kernelSpaceVtilde [IsCoarseOversampling P]
    (i : ι_idx) (k : Fin (n₂ i)) :
    cem2LocalBasisFun P κ κ_tilde V_h hn L hn₂ J i k ∈
      kernelSpaceVtilde P κ κ_tilde V_h hn L := by
  rw [mem_kernelSpaceVtilde_iff]
  have hproj : auxProjectorLp P κ κ_tilde V_h hn L
      (weightedValueL Ω κ (cem2LocalBasisFun P κ κ_tilde V_h hn L hn₂ J i k)) =
      weightedValueL Ω κ (0 : WeightedH10 Ω κ) :=
    eq_auxProjectorLp_of_globalAuxForm_eq P κ κ_tilde V_h hn L _
      (globalAuxSubspace P κ κ_tilde V_h hn L).zero_mem fun _ hw ↦
        (cem2LocalBasisFun_aux1_eq P κ κ_tilde V_h hn L hn₂ J i k hw).trans
          (by simp only [map_zero, zero_apply])
  exact hproj.trans (map_zero _)

/-- **Kernel containment `V_{H,2} ≤ Ṽ`**: under `IsCoarseOversampling P`,
`multiscaleAuxSubspaceVH2` is contained in `kernelSpaceVtilde`. -/
theorem multiscaleAuxSubspaceVH2_le_kernelSpaceVtilde [IsCoarseOversampling P] :
    multiscaleAuxSubspaceVH2 P κ κ_tilde V_h hn L hn₂ J ≤
      kernelSpaceVtilde P κ κ_tilde V_h hn L := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨⟨i, k⟩, rfl⟩
  exact cem2LocalBasisFun_mem_kernelSpaceVtilde P κ κ_tilde V_h hn L hn₂ J i k.1

/-- **Direct-sum disjointness `V_cem ⊓ V_{H,2} = ⊥`**: under `IsCoarseOversampling P`,
`cemSubspaceVcem` and `multiscaleAuxSubspaceVH2` intersect trivially. -/
theorem disjoint_cemSubspaceVcem_multiscaleAuxSubspaceVH2 [IsCoarseOversampling P] :
    Disjoint (cemSubspaceVcem P κ κ_tilde V_h hn L)
      (multiscaleAuxSubspaceVH2 P κ κ_tilde V_h hn L hn₂ J) :=
  (disjoint_cemSubspaceVcem_kernelSpaceVtilde P κ κ_tilde V_h hn L).mono_right
    (multiscaleAuxSubspaceVH2_le_kernelSpaceVtilde P κ κ_tilde V_h hn L hn₂ J)

private lemma embedded_aux2Basis_val_inner_eq_zero
    (p q : (i : ι_idx) × {k : Fin (n₂ i) // (k : ℕ) < J i}) (hpq : p ≠ q) :
    ⟪weightedValueL Ω κ (embedLocalToGlobal (P.K_subset p.1) κ
        (galerkinLocal2Eigenbasis P κ κ_tilde V_h hn L hn₂ p.1 p.2.1 :
          WeightedH10 (P.K p.1) κ)),
      weightedValueL Ω κ (embedLocalToGlobal (P.K_subset q.1) κ
        (galerkinLocal2Eigenbasis P κ κ_tilde V_h hn L hn₂ q.1 q.2.1 :
          WeightedH10 (P.K q.1) κ))⟫_ℝ = 0 := by
  rcases p with ⟨i₁, k₁⟩
  rcases q with ⟨i₂, k₂⟩
  rcases eq_or_ne i₁ i₂ with rfl | hne
  · have hk_ne : k₁.1 ≠ k₂.1 := fun hk ↦ hpq (Sigma.ext rfl (heq_of_eq (Subtype.ext hk)))
    exact (congrArg₂ (inner ℝ) (weightedValueL_embedLocalToGlobal (P.K_subset i₁) κ _)
      (weightedValueL_embedLocalToGlobal (P.K_subset i₁) κ _)).trans <|
      (inner_l2SubdomainEmbed (P.K_subset i₁) _ _).trans
        (inner_val_galerkinLocal2Eigenbasis_eq_zero P κ κ_tilde V_h hn L hn₂ i₁ hk_ne)
  · exact (congrArg₂ (inner ℝ) (weightedValueL_embedLocalToGlobal (P.K_subset i₁) κ _)
      (weightedValueL_embedLocalToGlobal (P.K_subset i₂) κ _)).trans
      (inner_l2SubdomainEmbed_eq_zero_of_disjoint (P.K_subset i₁) (P.K_subset i₂)
        (P.pairwise_disjoint hne) _ _)

/-- Under `IsCoarseOversampling P`, the second-space basis functions `{ζ_j^{(i)}}` are linearly
independent. -/
theorem linearIndependent_cem2LocalBasisFun [IsCoarseOversampling P] :
    LinearIndependent ℝ (fun p : (i : ι_idx) × {k : Fin (n₂ i) // (k : ℕ) < J i} ↦
      cem2LocalBasisFun P κ κ_tilde V_h hn L hn₂ J p.1 p.2.1) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hsum p
  let ξ : (i : ι_idx) × {k : Fin (n₂ i) // (k : ℕ) < J i} → WeightedH10 Ω κ := fun q ↦
    embedLocalToGlobal (P.K_subset q.1) κ
      (galerkinLocal2Eigenbasis P κ κ_tilde V_h hn L hn₂ q.1 q.2.1 :
        WeightedH10 (P.K q.1) κ)
  have hξ_mem : ξ p ∈ globalAux2Subspace P κ κ_tilde V_h hn L hn₂ J :=
    embedLocalToGlobal_mem_globalAux2Subspace P κ κ_tilde V_h hn L hn₂ J p.1
      (galerkinLocal2Eigenbasis_mem_localAux2Subspace P κ κ_tilde V_h hn L hn₂ J p.1 p.2.1 p.2.2)
  have hinner := congrArg (⟪weightedValueL Ω κ ·, weightedValueL Ω κ (ξ p)⟫_ℝ) hsum
  rw [map_zero, inner_zero_left, map_sum, sum_inner] at hinner
  have hterm : ∀ q, ⟪weightedValueL Ω κ (c q • cem2LocalBasisFun P κ κ_tilde V_h hn L hn₂ J q.1
      q.2.1), weightedValueL Ω κ (ξ p)⟫_ℝ =
      if q = p then c p * ⟪weightedValueL Ω κ (ξ p), weightedValueL Ω κ (ξ p)⟫_ℝ else 0 :=
    fun q ↦ by
      rw [map_smul, real_inner_smul_left,
        cem2LocalBasisFun_aux2_eq P κ κ_tilde V_h hn L hn₂ J q.1 q.2.1 hξ_mem]
      by_cases hqp : q = p
      · subst hqp
        simp only [↓reduceIte]
        rfl
      · simp only [hqp, ↓reduceIte]
        rw [embedded_aux2Basis_val_inner_eq_zero P κ κ_tilde V_h hn L hn₂ J q p hqp, mul_zero]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hinner
  have hpos : 0 < ⟪weightedValueL Ω κ (ξ p), weightedValueL Ω κ (ξ p)⟫_ℝ := by
    have heq : ⟪weightedValueL Ω κ (ξ p), weightedValueL Ω κ (ξ p)⟫_ℝ =
        ⟪weightedValueL (P.K p.1) κ
            (galerkinLocal2Eigenbasis P κ κ_tilde V_h hn L hn₂ p.1 p.2.1 :
              WeightedH10 (P.K p.1) κ),
          weightedValueL (P.K p.1) κ
            (galerkinLocal2Eigenbasis P κ κ_tilde V_h hn L hn₂ p.1 p.2.1 :
              WeightedH10 (P.K p.1) κ)⟫_ℝ :=
      (congrArg₂ (inner ℝ) (weightedValueL_embedLocalToGlobal (P.K_subset p.1) κ _)
        (weightedValueL_embedLocalToGlobal (P.K_subset p.1) κ _)).trans
        (inner_l2SubdomainEmbed (P.K_subset p.1) _ _)
    rw [heq]
    exact inner_val_galerkinLocal2Eigenbasis_self_pos P κ κ_tilde V_h hn L hn₂ p.1 p.2.1
  exact (mul_eq_zero.mp hinner).resolve_right hpos.ne'

end CEM2Properties

end Papers.arxiv_2110_13248
