module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Hofmann, Peter Mathé, "The degree of
   ill-posedness of composite linear ill-posed problems with focus on the impact of the
   non-compact Hausdorff moment operator", arXiv:2111.01036, https://arxiv.org/abs/2111.01036,
   DOI: https://doi.org/10.1553/etna_vol57s1. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Basic
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.MinMax
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Diagonal

/-!
# General Operator Conditional Stability and Singular Value Bounds

This module formalizes Section 2 (`\label{sec:general}`) of Hofmann and Mathé (`arXiv:2111.01036`),
relating conditional stability estimates for composite or general linear ill-posed operator
equations to the decay rates of singular values (approximation numbers).

## Main declarations

- `Papers.«arxiv-2111.01036».singularValue_pos_of_not_isClosed_range`: strict positivity of all
  singular values of a compact operator with non-closed range.
- `Papers.«arxiv-2111.01036».singularValue_le_of_conditionalStability`: forward bound
  `\sigma_i(D) \le \Psi(\sigma_i(A))` from conditional stability (`\label{thm:general}`,
  `\label{eq:eststab}`).
- `Papers.«arxiv-2111.01036».inv_singularValue_le_of_conditionalStability`: inverse bound
  `\Psi^{-1}(\sigma_i(D)) \le \sigma_i(A)` (`\label{thm:general}`, `\label{eq:estinv}`).
- `Papers.«arxiv-2111.01036».eventually_singularValue_le_of_conditionalStability`: asymptotic
  forward bound from local conditional stability for small `\delta > 0` (`\label{rem:sufficient}`).
- `Papers.«arxiv-2111.01036».eventually_inv_singularValue_le_of_conditionalStability`: asymptotic
  inverse bound from local conditional stability (`\label{rem:sufficient}`).
- `Papers.«arxiv-2111.01036».modulusOfContinuity`: modulus of continuity `\omega_M(\delta)` on a
  source set `M` (`\label{rem:modul}`, `\label{eq:modul}`).
- `Papers.«arxiv-2111.01036».modulusOfContinuity_mono`: monotonicity of `\omega_M(\delta)` in
  `\delta` for bounded `M` (`\label{rem:modul}`).
- `Papers.«arxiv-2111.01036».modulusOfContinuity_smul`: scaling `\omega_{EM}(\delta) =
  E \omega_M(\delta / E)` for `E > 0` (`\label{rem:modul}`).
- `Papers.«arxiv-2111.01036».sup_norm_le_of_conditionalStability_ball`: ball-radius bound
  `\omega_{B(0, E)}(\delta) \le E \Psi(\delta / E)` for `E > 1` (`\label{rem:modul}`).
- `Papers.«arxiv-2111.01036».conditionalStability_of_singularValue_le_of_comonotone`: repaired
  converse of `\label{thm:general}` via Jensen's inequality on `t \mapsto \Psi(\sqrt{t})^2`
  under simultaneous co-monotone diagonalization.
- `Papers.«arxiv-2111.01036».concaveOn_rpow_sq_sqrt_iff`: characterization of concavity of
  `t \mapsto (c t^{p/2})^2` on `(0, \infty)` as `p \le 1` (Remark 4).
- `Papers.«arxiv-2111.01036».counterexample_thm_general_converse`: explicit counterexample on
  `\ell^2(\mathbb{N}, \mathbb{R})` showing that commutativity of `D^* D` and `A^* A` alone does
  not imply the converse in `\label{thm:general}` without co-monotonicity of singular vectors.

## Source correspondence

- `HM-arxiv.tex`, Section 2 (`\label{sec:general}`, lines 271–407):
  `\label{eq:s-nums}`, `\label{thm:general}` (`\label{eq:condstab}`, `\label{eq:eststab}`,
  `\label{eq:estinv}`), `\label{rem:sufficient}`, `\label{rem:modul}` (`\label{eq:modul}`), and
  Remark 4.

## Formalization Notes

- In `\label{thm:general}` (`HM-arxiv.tex`, lines 309–311 and proof lines 341–354), the converse
  direction assumes `D^* D` and `A^* A` commute and concludes they share an orthonormal eigenbasis
  ordered simultaneously as the non-increasing singular values of both `D` and `A`. Without
  co-monotone ordering of the simultaneous eigenvectors, permuting the first two singular values
  gives a counterexample (`counterexample_thm_general_converse`). The repaired theorem
  `conditionalStability_of_singularValue_le_of_comonotone` records the sharp co-monotonicity
  hypothesis.
-/

namespace Papers.arxiv_2111_01036

public section

open Filter Topology
open scoped NNReal ENNReal InnerProductSpace

section SingularValuePositivity

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Every singular value `(T.singularValue n : ℝ)` of a compact linear operator `T` with
non-closed range is strictly positive. -/
theorem singularValue_pos_of_not_isClosed_range {T : X →L[ℝ] Y} (hTc : IsCompactOperator T)
    (hclosed : ¬ IsClosed (Set.range T)) (n : ℕ) :
    0 < (T.singularValue n : ℝ) := by
  obtain ⟨ι, e, f, σ, _, he, _, hσ_pos, _, hsum, _⟩ :=
    hTc.exists_orthonormal_hasSum_rankOne
  by_cases hfin : Finite ι
  · cases nonempty_fintype ι
    exfalso
    apply hclosed
    let S : Submodule ℝ Y := Submodule.span ℝ (Set.range f)
    have hS_fin : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range f)
    have hsub : Set.range T ⊆ (S : Set Y) := by
      rintro _ ⟨x, rfl⟩
      have hx : HasSum (fun i : ι ↦ σ i • InnerProductSpace.rankOne ℝ (f i) (e i) x) (T x) :=
        hsum.map (ContinuousLinearMap.apply ℝ Y x) (ContinuousLinearMap.apply ℝ Y x).continuous
      rw [← hx.tsum_eq, tsum_fintype]
      refine Submodule.sum_mem S fun i _ ↦ ?_
      rw [InnerProductSpace.rankOne_apply]
      exact S.smul_mem _ (S.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩))
    let T' : X →L[ℝ] S := T.codRestrict S fun x ↦ hsub ⟨x, rfl⟩
    have hrange_eq : Set.range T = Subtype.val '' (Set.range T') := by
      ext y
      simp only [Set.mem_range, Set.mem_image]
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨T' x, ⟨x, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
        exact ⟨x, rfl⟩
    have hclosed_T' : IsClosed (Set.range T') := by
      have hlin : (Set.range T' : Set S) = (LinearMap.range (T' : X →ₗ[ℝ] S) : Set S) := rfl
      rw [hlin]
      exact (LinearMap.range (T' : X →ₗ[ℝ] S)).isClosed_of_finiteDimensional
    rw [hrange_eq]
    exact S.isClosed_of_finiteDimensional.isClosedEmbedding_subtypeVal.isClosedMap _ hclosed_T'
  · have hinf : Infinite ι := not_finite_iff_infinite.mp hfin
    obtain ⟨s, hs_card⟩ := Infinite.exists_subset_card_eq ι (n + 1)
    have hs_ne : s.Nonempty := Finset.card_pos.mp (by omega)
    let c : ℝ := s.inf' hs_ne σ
    have hc_pos : 0 < c := (Finset.lt_inf'_iff hs_ne).mpr fun i _ ↦ hσ_pos i
    have hT_apply : ∀ i : ι, T (e i) = σ i • f i := by
      intro i
      have hx := (hsum.map (ContinuousLinearMap.apply ℝ Y (e i))
        (ContinuousLinearMap.apply ℝ Y (e i)).continuous).tsum_eq
      change ∑' k : ι, σ k • InnerProductSpace.rankOne ℝ (f k) (e k) (e i) = T (e i) at hx
      rw [← hx]
      refine (tsum_eq_single i fun k hki ↦ ?_).trans ?_
      · simp [InnerProductSpace.rankOne_apply, he.inner_eq_zero hki]
      · simp [InnerProductSpace.rankOne_apply, he.norm_eq_one]
    have hc_le : c ≤ (T.singularValue n : ℝ) := by
      let emb : Fin (n + 1) ↪ ι :=
        ((finCongr hs_card.symm).toEmbedding.trans s.equivFin.symm.toEmbedding).trans
          ⟨Subtype.val, Subtype.val_injective⟩
      have hemb_mem : ∀ j : Fin (n + 1), emb j ∈ s := fun j ↦
        (s.equivFin.symm (finCongr hs_card.symm j)).2
      have hlin : LinearIndependent ℝ (fun j : Fin (n + 1) ↦ e (emb j)) :=
        he.linearIndependent.comp emb emb.injective
      refine T.le_singularValue_of_linearIndependent hlin fun x hx ↦ ?_
      rw [Submodule.mem_span_range_iff_exists_fun] at hx
      obtain ⟨a, rfl⟩ := hx
      have horth_e : Orthonormal ℝ (fun j : Fin (n + 1) ↦ e (emb j)) :=
        he.comp emb emb.injective
      have horth_Tf : Pairwise (fun j₁ j₂ : Fin (n + 1) ↦
          ⟪T (e (emb j₁)), T (e (emb j₂))⟫_ℝ = 0) := by
        intro j₁ j₂ hj
        rw [hT_apply, hT_apply, inner_smul_left, inner_smul_right,
          (‹Orthonormal ℝ f›).inner_eq_zero (emb.injective.ne hj), mul_zero, mul_zero]
      have hx_norm_sq : ‖∑ j : Fin (n + 1), a j • e (emb j)‖ ^ 2 = ∑ j : Fin (n + 1), a j ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, horth_e.inner_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [conj_trivial, sq]
      have hTx_norm_sq : ‖T (∑ j : Fin (n + 1), a j • e (emb j))‖ ^ 2 =
          ∑ j : Fin (n + 1), a j ^ 2 * σ (emb j) ^ 2 := by
        rw [map_sum]
        simp_rw [map_smul]
        rw [← real_inner_self_eq_norm_sq, inner_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [sum_inner, Finset.sum_eq_single j]
        · rw [inner_smul_left, inner_smul_right, conj_trivial, real_inner_self_eq_norm_sq,
            hT_apply, norm_smul, Real.norm_of_nonneg (hσ_pos _).le,
            (‹Orthonormal ℝ f›).norm_eq_one, mul_one]
          ring
        · intro k _ hkj
          rw [inner_smul_left, inner_smul_right, horth_Tf hkj, mul_zero, mul_zero]
        · intro hj_mem; exact False.elim (hj_mem (Finset.mem_univ j))
      have hsq_le : (c * ‖∑ j : Fin (n + 1), a j • e (emb j)‖) ^ 2 ≤
          ‖T (∑ j : Fin (n + 1), a j • e (emb j))‖ ^ 2 := by
        rw [mul_pow, hx_norm_sq, hTx_norm_sq, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hcj : c ≤ σ (emb j) := Finset.inf'_le σ (hemb_mem j)
        have hcsq : c ^ 2 ≤ σ (emb j) ^ 2 := by nlinarith [hc_pos]
        calc c ^ 2 * a j ^ 2 ≤ σ (emb j) ^ 2 * a j ^ 2 :=
              mul_le_mul_of_nonneg_right hcsq (sq_nonneg _)
          _ = a j ^ 2 * σ (emb j) ^ 2 := mul_comm _ _
      exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq_le
    exact hc_pos.trans_le hc_le

end SingularValuePositivity

section ForwardGeneralTheorem

variable {X Y Z : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

/-- **Theorem 1 (`\label{thm:general}`, forward bound `\label{eq:eststab}`)**:
If `D : X →L[ℝ] Z` and `A : X →L[ℝ] Y` satisfy the conditional stability bound
`‖D x‖ ≤ Ψ δ` whenever `‖x‖ ≤ 1` and `‖A x‖ ≤ δ` for `0 < δ ≤ ‖A‖`, with `Ψ` continuous on
`[0, ∞)`, then `(D.singularValue n : ℝ) ≤ Ψ (A.singularValue n)` for every `n` with
`0 < (A.singularValue n : ℝ)`. -/
theorem singularValue_le_of_conditionalStability {D : X →L[ℝ] Z} {A : X →L[ℝ] Y}
    {Ψ : ℝ → ℝ} (hΨ_cont : ContinuousOn Ψ (Set.Ici 0))
    (hstab : ∀ δ ∈ Set.Ioc (0 : ℝ) ‖A‖, ∀ x : X, ‖x‖ ≤ 1 → ‖A x‖ ≤ δ → ‖D x‖ ≤ Ψ δ)
    {n : ℕ} (hAn : 0 < (A.singularValue n : ℝ)) :
    (D.singularValue n : ℝ) ≤ Ψ (A.singularValue n) := by
  have hstep : ∀ V : {V : Submodule ℝ X // Module.rank ℝ V ≤ n},
      (D.singularValue n : ℝ) ≤ Ψ ‖A ∘L V.1ᗮ.subtypeL‖ := by
    intro V
    have hV_fin : Module.Finite ℝ V.1 :=
      Module.rank_lt_aleph0_iff.mp
        ((by simpa using V.2 : Module.rank ℝ V.1 ≤ n).trans_lt Cardinal.natCast_lt_aleph0)
    have hD_le : (D.singularValue n : ℝ) ≤ ‖D - D ∘L V.1.starProjection‖ := by
      exact_mod_cast D.singularValue_le_nnnorm_sub
        (D.rank_comp_starProjection_le (by simpa using V.2))
    have hAV_pos : 0 < ‖A ∘L V.1ᗮ.subtypeL‖ := by
      have hle : (A.singularValue n : ℝ) ≤ ‖A ∘L V.1ᗮ.subtypeL‖ := by
        have h := ContinuousLinearMap.singularValue_eq_iInf_nnnorm_comp_orthogonal A n
        have hbdd : BddBelow (Set.range fun U : {U : Submodule ℝ X // Module.rank ℝ U ≤ n} ↦
            ‖A ∘L U.1ᗮ.subtypeL‖₊) := ⟨0, fun _ _ ↦ zero_le⟩
        exact_mod_cast (show A.singularValue n ≤ ‖A ∘L V.1ᗮ.subtypeL‖₊ from h ▸ ciInf_le hbdd V)
      exact hAn.trans_le hle
    have hAV_le : ‖A ∘L V.1ᗮ.subtypeL‖ ≤ ‖A‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun y ↦ ?_
      calc ‖(A ∘L V.1ᗮ.subtypeL) y‖ = ‖A (y : X)‖ := rfl
        _ ≤ ‖A‖ * ‖(y : X)‖ := A.le_opNorm _
        _ = ‖A‖ * ‖y‖ := rfl
    have hsub_le : ‖D - D ∘L V.1.starProjection‖ ≤ Ψ ‖A ∘L V.1ᗮ.subtypeL‖ := by
      have hΨ_nonneg : 0 ≤ Ψ ‖A ∘L V.1ᗮ.subtypeL‖ := by
        have h0 := hstab ‖A ∘L V.1ᗮ.subtypeL‖ ⟨hAV_pos, hAV_le⟩ 0 (by simp) (by simp [hAV_pos.le])
        have hD0 : (0 : ℝ) ≤ ‖D 0‖ := norm_nonneg _
        linarith
      refine ContinuousLinearMap.opNorm_le_bound _ hΨ_nonneg fun x ↦ ?_
      let u : X := V.1ᗮ.starProjection x
      have hu_eq : (D - D ∘L V.1.starProjection) x = D u := by
        simp only [sub_apply, ContinuousLinearMap.comp_apply, ← map_sub]
        congr 1
        have hsum_proj : x = V.1.starProjection x + V.1ᗮ.starProjection x :=
          DFunLike.congr_fun Submodule.id_eq_sum_starProjection_self_orthogonalComplement x
        calc x - V.1.starProjection x =
              (V.1.starProjection x + V.1ᗮ.starProjection x) - V.1.starProjection x := by
                rw [← hsum_proj]
          _ = u := add_sub_cancel_left _ _
      have hu_norm : ‖u‖ ≤ ‖x‖ := Submodule.norm_starProjection_apply_le V.1ᗮ x
      by_cases hx0 : x = 0
      · subst hx0; simp
      · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        let v : X := ‖x‖⁻¹ • u
        have hv_norm : ‖v‖ ≤ 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le)]
          exact (mul_le_mul_of_nonneg_left hu_norm (inv_nonneg.mpr hx_pos.le)).trans_eq
            (inv_mul_cancel₀ hx_pos.ne')
        have hAv_norm : ‖A v‖ ≤ ‖A ∘L V.1ᗮ.subtypeL‖ := by
          have hv_mem : v ∈ V.1ᗮ := V.1ᗮ.smul_mem _ (Submodule.starProjection_apply_mem V.1ᗮ x)
          calc ‖A v‖ = ‖(A ∘L V.1ᗮ.subtypeL) ⟨v, hv_mem⟩‖ := rfl
            _ ≤ ‖A ∘L V.1ᗮ.subtypeL‖ * ‖(⟨v, hv_mem⟩ : V.1ᗮ)‖ :=
                (A ∘L V.1ᗮ.subtypeL).le_opNorm _
            _ ≤ ‖A ∘L V.1ᗮ.subtypeL‖ * 1 :=
                mul_le_mul_of_nonneg_left hv_norm (norm_nonneg _)
            _ = ‖A ∘L V.1ᗮ.subtypeL‖ := mul_one _
        have hDv := hstab ‖A ∘L V.1ᗮ.subtypeL‖ ⟨hAV_pos, hAV_le⟩ v hv_norm hAv_norm
        rw [hu_eq]
        have hu_v : u = ‖x‖ • v := by
          dsimp only [v]
          rw [smul_smul, mul_inv_cancel₀ hx_pos.ne', one_smul]
        rw [hu_v, map_smul, norm_smul, Real.norm_of_nonneg hx_pos.le]
        exact (mul_le_mul_of_nonneg_left hDv hx_pos.le).trans_eq (mul_comm _ _)
    exact hD_le.trans hsub_le
  by_contra! hlt
  have hcont_at := hΨ_cont (A.singularValue n : ℝ) (NNReal.coe_nonneg _)
  rw [Metric.continuousWithinAt_iff] at hcont_at
  obtain ⟨ε, hε_pos, hε⟩ := hcont_at ((D.singularValue n : ℝ) - Ψ (A.singularValue n))
    (sub_pos.mpr hlt)
  have hinf := ContinuousLinearMap.singularValue_eq_iInf_nnnorm_comp_orthogonal A n
  have hlt_inf : A.singularValue n < A.singularValue n + ⟨ε / 2, half_pos hε_pos |>.le⟩ :=
    lt_add_of_pos_right _ (Subtype.mk_lt_mk.mpr (half_pos hε_pos))
  rw [hinf] at hlt_inf
  have : Nonempty {U : Submodule ℝ X // Module.rank ℝ U ≤ n} := ⟨⟨⊥, by simp⟩⟩
  obtain ⟨V, hV_lt⟩ := exists_lt_of_ciInf_lt hlt_inf
  have hle_V : (A.singularValue n : ℝ) ≤ ‖A ∘L V.1ᗮ.subtypeL‖ := by
    have hbdd : BddBelow (Set.range fun U : {U : Submodule ℝ X // Module.rank ℝ U ≤ n} ↦
        ‖A ∘L U.1ᗮ.subtypeL‖₊) := ⟨0, fun _ _ ↦ zero_le⟩
    exact_mod_cast (show A.singularValue n ≤ ‖A ∘L V.1ᗮ.subtypeL‖₊ from hinf ▸ ciInf_le hbdd V)
  have hdist : dist ‖A ∘L V.1ᗮ.subtypeL‖ (A.singularValue n : ℝ) < ε := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle_V)]
    have hV_lt_real : ‖A ∘L V.1ᗮ.subtypeL‖ < (A.singularValue n : ℝ) + ε / 2 := by
      rw [hinf]
      exact_mod_cast hV_lt
    linarith
  have hΨ_close := hε (show ‖A ∘L V.1ᗮ.subtypeL‖ ∈ Set.Ici (0 : ℝ) from norm_nonneg _) hdist
  rw [Real.dist_eq] at hΨ_close
  have hΨ_le := hstep V
  linarith [abs_lt.mp hΨ_close]

/-- **Theorem 1 (`\label{thm:general}`, inverse bound `\label{eq:estinv}`)**:
Under the hypotheses of `singularValue_le_of_conditionalStability`, if `Ψ_inv` is monotone on
`[0, ∞)` and left-inverts `Ψ` at `(A.singularValue n : ℝ)`, then
`Ψ_inv (D.singularValue n) ≤ (A.singularValue n : ℝ)`. -/
theorem inv_singularValue_le_of_conditionalStability {D : X →L[ℝ] Z} {A : X →L[ℝ] Y}
    {Ψ Ψ_inv : ℝ → ℝ} (hΨ_cont : ContinuousOn Ψ (Set.Ici 0))
    (hΨ_inv_mono : MonotoneOn Ψ_inv (Set.Ici 0))
    (hstab : ∀ δ ∈ Set.Ioc (0 : ℝ) ‖A‖, ∀ x : X, ‖x‖ ≤ 1 → ‖A x‖ ≤ δ → ‖D x‖ ≤ Ψ δ)
    {n : ℕ} (hAn : 0 < (A.singularValue n : ℝ))
    (hleft : Ψ_inv (Ψ (A.singularValue n)) = (A.singularValue n : ℝ)) :
    Ψ_inv (D.singularValue n) ≤ (A.singularValue n : ℝ) := by
  have h1 := singularValue_le_of_conditionalStability hΨ_cont hstab hAn
  calc Ψ_inv (D.singularValue n) ≤ Ψ_inv (Ψ (A.singularValue n)) :=
        hΨ_inv_mono (NNReal.coe_nonneg _) ((NNReal.coe_nonneg _).trans h1) h1
    _ = (A.singularValue n : ℝ) := hleft

/-- **Remark 2 (`\label{rem:sufficient}`)**: If `A` is compact with non-closed range and
conditional stability holds for `0 < δ ≤ δ₀` (`0 < δ₀`), then `(D.singularValue n : ℝ) ≤
Ψ (A.singularValue n)` holds for all sufficiently large `n`. -/
theorem eventually_singularValue_le_of_conditionalStability {D : X →L[ℝ] Z} {A : X →L[ℝ] Y}
    (hAc : IsCompactOperator A) (hclosed : ¬ IsClosed (Set.range A))
    {Ψ : ℝ → ℝ} (hΨ_cont : ContinuousOn Ψ (Set.Ici 0))
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hstab : ∀ δ ∈ Set.Ioc (0 : ℝ) δ₀, ∀ x : X, ‖x‖ ≤ 1 → ‖A x‖ ≤ δ → ‖D x‖ ≤ Ψ δ) :
    ∀ᶠ n in atTop, (D.singularValue n : ℝ) ≤ Ψ (A.singularValue n) := by
  classical
  obtain ⟨ι, e, f, σ, _, he, hf, hσ_pos, hσ_tendsto, hsum, _⟩ :=
    hAc.exists_orthonormal_hasSum_rankOne
  have hδ₂ : 0 < δ₀ / 2 := half_pos hδ₀
  have hA_small : ∀ᶠ n in atTop, (A.singularValue n : ℝ) ≤ δ₀ / 2 := by
    have hfin : {i : ι | δ₀ / 2 ≤ σ i}.Finite := by
      have h := hσ_tendsto.eventually (eventually_lt_nhds hδ₂)
      exact h.subset fun i hi ↦ not_lt.mpr hi
    refine eventually_atTop.mpr ⟨hfin.toFinset.card, fun n hn ↦ ?_⟩
    let S := hfin.toFinset
    let V : Submodule ℝ X := Submodule.span ℝ (e '' (S : Set ι))
    have hV_rank : Module.rank ℝ V ≤ n := by
      calc Module.rank ℝ V ≤ Cardinal.mk (e '' (S : Set ι)) := rank_span_le _
        _ ≤ Cardinal.mk (S : Set ι) := Cardinal.mk_image_le
        _ = (S.card : Cardinal) := by simp
        _ ≤ n := Nat.cast_le.mpr hn
    have hle_orth : (A.singularValue n : ℝ) ≤ ‖A ∘L Vᗮ.subtypeL‖ := by
      exact_mod_cast A.singularValue_le_nnnorm_comp_orthogonal hV_rank
    refine hle_orth.trans (ContinuousLinearMap.opNorm_le_bound _ hδ₂.le fun u ↦ ?_)
    have hu_orth : ∀ i ∈ S, ⟪e i, (u : X)⟫_ℝ = 0 := fun i hi ↦
      (Submodule.mem_orthogonal _ _).1 u.2 (e i)
        (Submodule.subset_span ⟨i, Finset.mem_coe.mpr hi, rfl⟩)
    by_cases hAu0 : A (u : X) = 0
    · change ‖A (u : X)‖ ≤ δ₀ / 2 * ‖u‖
      rw [hAu0, norm_zero]
      exact mul_nonneg hδ₂.le (norm_nonneg _)
    · have hAu_pos : 0 < ‖A (u : X)‖ := norm_pos_iff.mpr hAu0
      let y : Y := ‖A (u : X)‖⁻¹ • A (u : X)
      have hy_norm : ‖y‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hAu_pos.le), inv_mul_cancel₀ hAu_pos.ne']
      have hinner_eq : HasSum (fun i : ι ↦ (σ i * ⟪e i, (u : X)⟫_ℝ) * ⟪y, f i⟫_ℝ) ‖A (u : X)‖ := by
        have hx := (hsum.map (ContinuousLinearMap.apply ℝ Y (u : X))
          (ContinuousLinearMap.apply ℝ Y (u : X)).continuous).map (innerSL ℝ y)
          (innerSL ℝ y).continuous
        have hLHS : ((innerSL ℝ y) (((ContinuousLinearMap.apply ℝ Y (u : X)) A))) =
            ‖A (u : X)‖ := by
          change ⟪y, A (u : X)⟫_ℝ = ‖A (u : X)‖
          rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, sq,
            ← mul_assoc, inv_mul_cancel₀ hAu_pos.ne', one_mul]
        rw [hLHS] at hx
        refine hx.congr_fun fun k ↦ ?_
        simp only [Function.comp_apply, ContinuousLinearMap.apply_apply, innerSL_apply_apply,
          FunLike.coe_smul, Pi.smul_apply, InnerProductSpace.rankOne_apply, inner_smul_right]
        exact mul_assoc (σ k) ⟪e k, (u : X)⟫_ℝ ⟪y, f k⟫_ℝ
      set r : ℝ := ‖(u : X)‖
      have hr_pos : 0 < r := norm_pos_iff.mpr fun hu0 ↦ hAu0 (by rw [hu0, map_zero])
      have hterm_le : ∀ k : ι, (σ k * ⟪e k, (u : X)⟫_ℝ) * ⟪y, f k⟫_ℝ ≤
          (δ₀ / (4 * r)) * (⟪e k, (u : X)⟫_ℝ ^ 2 + r ^ 2 * ⟪y, f k⟫_ℝ ^ 2) := by
        intro k
        by_cases hk : k ∈ S
        · simp only [hu_orth k hk, mul_zero, zero_mul, sq, zero_add]
          exact mul_nonneg (by positivity) (mul_nonneg (mul_self_nonneg r) (mul_self_nonneg _))
        · have hσk : σ k ≤ δ₀ / 2 := le_of_not_ge (by simpa [S] using hk)
          have h1 : (σ k * ⟪e k, (u : X)⟫_ℝ) * ⟪y, f k⟫_ℝ ≤
              σ k * (|⟪e k, (u : X)⟫_ℝ| * |⟪y, f k⟫_ℝ|) := by
            have habs := le_abs_self ((σ k * ⟪e k, (u : X)⟫_ℝ) * ⟪y, f k⟫_ℝ)
            rw [abs_mul, abs_mul, abs_of_pos (hσ_pos k)] at habs
            exact habs.trans_eq (mul_assoc _ _ _)
          have ham : |⟪e k, (u : X)⟫_ℝ| * |⟪y, f k⟫_ℝ| ≤
              (⟪e k, (u : X)⟫_ℝ ^ 2 + r ^ 2 * ⟪y, f k⟫_ℝ ^ 2) / (2 * r) := by
            rw [le_div_iff₀ (by positivity)]
            have hsq : 0 ≤ (|⟪e k, (u : X)⟫_ℝ| - r * |⟪y, f k⟫_ℝ|) ^ 2 := sq_nonneg _
            nlinarith [sq_abs ⟪e k, (u : X)⟫_ℝ, sq_abs ⟪y, f k⟫_ℝ]
          calc (σ k * ⟪e k, (u : X)⟫_ℝ) * ⟪y, f k⟫_ℝ
              ≤ σ k * (|⟪e k, (u : X)⟫_ℝ| * |⟪y, f k⟫_ℝ|) := h1
            _ ≤ (δ₀ / 2) * ((⟪e k, (u : X)⟫_ℝ ^ 2 + r ^ 2 * ⟪y, f k⟫_ℝ ^ 2) / (2 * r)) :=
                mul_le_mul hσk ham (by positivity) hδ₂.le
            _ = (δ₀ / (4 * r)) * (⟪e k, (u : X)⟫_ℝ ^ 2 + r ^ 2 * ⟪y, f k⟫_ℝ ^ 2) := by
                field_simp [hr_pos.ne']; ring
      have hbessel_u : ∀ F : Finset ι,
          ∑ k ∈ F, ⟪e k, (u : X)⟫_ℝ ^ 2 ≤ r ^ 2 := fun F ↦ by
        simpa [r, Real.norm_eq_abs, sq_abs] using he.sum_inner_products_le (u : X) (s := F)
      have hbessel_y : ∀ F : Finset ι,
          ∑ k ∈ F, ⟪y, f k⟫_ℝ ^ 2 ≤ 1 := fun F ↦ by
        have h := hf.sum_inner_products_le y (s := F)
        rw [hy_norm, one_pow] at h
        simpa [real_inner_comm (f _), Real.norm_eq_abs, sq_abs] using h
      calc ‖A (u : X)‖ ≤ (δ₀ / (4 * r)) * (r ^ 2 + r ^ 2 * 1) := by
            refine hasSum_le_of_sum_le hinner_eq fun F ↦ ?_
            calc ∑ k ∈ F, (σ k * ⟪e k, (u : X)⟫_ℝ) * ⟪y, f k⟫_ℝ
                ≤ ∑ k ∈ F, (δ₀ / (4 * r)) * (⟪e k, (u : X)⟫_ℝ ^ 2 + r ^ 2 * ⟪y, f k⟫_ℝ ^ 2) :=
                  Finset.sum_le_sum fun k _ ↦ hterm_le k
              _ = (δ₀ / (4 * r)) * (∑ k ∈ F, ⟪e k, (u : X)⟫_ℝ ^ 2 +
                    r ^ 2 * ∑ k ∈ F, ⟪y, f k⟫_ℝ ^ 2) := by
                  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
              _ ≤ (δ₀ / (4 * r)) * (r ^ 2 + r ^ 2 * 1) :=
                  mul_le_mul_of_nonneg_left
                    (add_le_add (hbessel_u F)
                      (mul_le_mul_of_nonneg_left (hbessel_y F) (sq_nonneg r)))
                    (by positivity)
        _ = (δ₀ / 2) * r := by field_simp [hr_pos.ne']; ring
  filter_upwards [hA_small] with n hn
  have hAn_pos := singularValue_pos_of_not_isClosed_range hAc hclosed n
  have hAn_lt : (A.singularValue n : ℝ) < δ₀ := hn.trans_lt (half_lt_self hδ₀)
  by_contra! hlt
  have hcont_at := hΨ_cont (A.singularValue n : ℝ) (NNReal.coe_nonneg _)
  rw [Metric.continuousWithinAt_iff] at hcont_at
  obtain ⟨ε, hε_pos, hε⟩ := hcont_at ((D.singularValue n : ℝ) - Ψ (A.singularValue n))
    (sub_pos.mpr hlt)
  have hinf := ContinuousLinearMap.singularValue_eq_iInf_nnnorm_comp_orthogonal A n
  set rad : ℝ := min (ε / 2) ((δ₀ - (A.singularValue n : ℝ)) / 2)
  have hrad_pos : 0 < rad := lt_min (half_pos hε_pos) (half_pos (sub_pos.mpr hAn_lt))
  have hlt_inf : A.singularValue n < A.singularValue n + ⟨rad, hrad_pos.le⟩ :=
    lt_add_of_pos_right _ (Subtype.mk_lt_mk.mpr hrad_pos)
  rw [hinf] at hlt_inf
  have : Nonempty {U : Submodule ℝ X // Module.rank ℝ U ≤ n} := ⟨⟨⊥, by simp⟩⟩
  obtain ⟨V, hV_lt⟩ := exists_lt_of_ciInf_lt hlt_inf
  have hV_fin : Module.Finite ℝ V.1 :=
    Module.rank_lt_aleph0_iff.mp
      ((by simpa using V.2 : Module.rank ℝ V.1 ≤ n).trans_lt Cardinal.natCast_lt_aleph0)
  have hle_V : (A.singularValue n : ℝ) ≤ ‖A ∘L V.1ᗮ.subtypeL‖ := by
    have hbdd : BddBelow (Set.range fun U : {U : Submodule ℝ X // Module.rank ℝ U ≤ n} ↦
        ‖A ∘L U.1ᗮ.subtypeL‖₊) := ⟨0, fun _ _ ↦ zero_le⟩
    exact_mod_cast (show A.singularValue n ≤ ‖A ∘L V.1ᗮ.subtypeL‖₊ from hinf ▸ ciInf_le hbdd V)
  have hV_lt_real : ‖A ∘L V.1ᗮ.subtypeL‖ < (A.singularValue n : ℝ) + rad := by
    rw [hinf]
    exact_mod_cast hV_lt
  have hAV_pos : 0 < ‖A ∘L V.1ᗮ.subtypeL‖ := hAn_pos.trans_le hle_V
  have hAV_le_δ₀ : ‖A ∘L V.1ᗮ.subtypeL‖ ≤ δ₀ := by
    have := min_le_right (ε / 2) ((δ₀ - (A.singularValue n : ℝ)) / 2)
    dsimp only [rad] at hV_lt_real
    linarith
  have hD_le : (D.singularValue n : ℝ) ≤ ‖D - D ∘L V.1.starProjection‖ := by
    exact_mod_cast
      D.singularValue_le_nnnorm_sub (D.rank_comp_starProjection_le (by simpa using V.2))
  have hsub_le : ‖D - D ∘L V.1.starProjection‖ ≤ Ψ ‖A ∘L V.1ᗮ.subtypeL‖ := by
    have hΨ_nonneg : 0 ≤ Ψ ‖A ∘L V.1ᗮ.subtypeL‖ := by
      have h0 := hstab ‖A ∘L V.1ᗮ.subtypeL‖ ⟨hAV_pos, hAV_le_δ₀⟩ 0 (by simp) (by simp [hAV_pos.le])
      have hD0 : (0 : ℝ) ≤ ‖D 0‖ := norm_nonneg _
      linarith
    refine ContinuousLinearMap.opNorm_le_bound _ hΨ_nonneg fun x ↦ ?_
    let u : X := V.1ᗮ.starProjection x
    have hu_eq : (D - D ∘L V.1.starProjection) x = D u := by
      simp only [sub_apply, ContinuousLinearMap.comp_apply, ← map_sub]
      congr 1
      have hsum_proj : x = V.1.starProjection x + V.1ᗮ.starProjection x :=
        DFunLike.congr_fun Submodule.id_eq_sum_starProjection_self_orthogonalComplement x
      calc x - V.1.starProjection x =
            (V.1.starProjection x + V.1ᗮ.starProjection x) - V.1.starProjection x := by
              rw [← hsum_proj]
        _ = u := add_sub_cancel_left _ _
    by_cases hx0 : x = 0
    · subst hx0; simp
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      let v : X := ‖x‖⁻¹ • u
      have hv_norm : ‖v‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le)]
        exact (mul_le_mul_of_nonneg_left (Submodule.norm_starProjection_apply_le V.1ᗮ x)
          (inv_nonneg.mpr hx_pos.le)).trans_eq (inv_mul_cancel₀ hx_pos.ne')
      have hAv_norm : ‖A v‖ ≤ ‖A ∘L V.1ᗮ.subtypeL‖ := by
        have hv_mem : v ∈ V.1ᗮ := V.1ᗮ.smul_mem _ (Submodule.starProjection_apply_mem V.1ᗮ x)
        calc ‖A v‖ = ‖(A ∘L V.1ᗮ.subtypeL) ⟨v, hv_mem⟩‖ := rfl
          _ ≤ ‖A ∘L V.1ᗮ.subtypeL‖ * ‖(⟨v, hv_mem⟩ : V.1ᗮ)‖ :=
              (A ∘L V.1ᗮ.subtypeL).le_opNorm _
          _ ≤ ‖A ∘L V.1ᗮ.subtypeL‖ * 1 :=
              mul_le_mul_of_nonneg_left hv_norm (norm_nonneg _)
          _ = ‖A ∘L V.1ᗮ.subtypeL‖ := mul_one _
      have hDv := hstab ‖A ∘L V.1ᗮ.subtypeL‖ ⟨hAV_pos, hAV_le_δ₀⟩ v hv_norm hAv_norm
      rw [hu_eq]
      have hu_v : u = ‖x‖ • v := by
        dsimp only [v]
        rw [smul_smul, mul_inv_cancel₀ hx_pos.ne', one_smul]
      rw [hu_v, map_smul, norm_smul, Real.norm_of_nonneg hx_pos.le]
      exact (mul_le_mul_of_nonneg_left hDv hx_pos.le).trans_eq (mul_comm _ _)
  have hdist : dist ‖A ∘L V.1ᗮ.subtypeL‖ (A.singularValue n : ℝ) < ε := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle_V)]
    have := min_le_left (ε / 2) ((δ₀ - (A.singularValue n : ℝ)) / 2)
    dsimp only [rad] at hV_lt_real
    linarith
  have hΨ_close := hε (show ‖A ∘L V.1ᗮ.subtypeL‖ ∈ Set.Ici (0 : ℝ) from norm_nonneg _) hdist
  rw [Real.dist_eq] at hΨ_close
  linarith [abs_lt.mp hΨ_close, hD_le.trans hsub_le]

/-- **Remark 2 (`\label{rem:sufficient}`, inverse asymptotic bound)**:
Under the hypotheses of `eventually_singularValue_le_of_conditionalStability`, if `Ψ_inv` is
monotone on `[0, ∞)` and left-inverts `Ψ` on `[0, ∞)`, then
`Ψ_inv (D.singularValue n) ≤ (A.singularValue n : ℝ)` holds for all sufficiently large `n`. -/
theorem eventually_inv_singularValue_le_of_conditionalStability {D : X →L[ℝ] Z} {A : X →L[ℝ] Y}
    (hAc : IsCompactOperator A) (hclosed : ¬ IsClosed (Set.range A))
    {Ψ Ψ_inv : ℝ → ℝ} (hΨ_cont : ContinuousOn Ψ (Set.Ici 0))
    (hΨ_inv_mono : MonotoneOn Ψ_inv (Set.Ici 0))
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hstab : ∀ δ ∈ Set.Ioc (0 : ℝ) δ₀, ∀ x : X, ‖x‖ ≤ 1 → ‖A x‖ ≤ δ → ‖D x‖ ≤ Ψ δ)
    (hleft : ∀ t : ℝ, 0 ≤ t → Ψ_inv (Ψ t) = t) :
    ∀ᶠ n in atTop, Ψ_inv (D.singularValue n) ≤ (A.singularValue n : ℝ) := by
  filter_upwards [eventually_singularValue_le_of_conditionalStability
    hAc hclosed hΨ_cont hδ₀ hstab] with n hn
  calc Ψ_inv (D.singularValue n) ≤ Ψ_inv (Ψ (A.singularValue n)) :=
        hΨ_inv_mono (NNReal.coe_nonneg _) ((NNReal.coe_nonneg _).trans hn) hn
    _ = (A.singularValue n : ℝ) := hleft (A.singularValue n : ℝ) (NNReal.coe_nonneg _)

end ForwardGeneralTheorem

section ModulusOfContinuity

open scoped Pointwise

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- **Remark 3 (`\label{rem:modul}`, `\label{eq:modul}`)**: The modulus of continuity
`ω_M(δ) = sup { ‖D x‖ : x ∈ M, ‖A x‖ ≤ δ }` for linear operators `D : X →L[ℝ] Z`,
`A : X →L[ℝ] Y`, and a source set `M ⊆ X`. -/
@[expose] noncomputable def modulusOfContinuity (D : X →L[ℝ] Z) (A : X →L[ℝ] Y)
    (M : Set X) (δ : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x ∈ M, ‖A x‖ ≤ δ ∧ r = ‖D x‖}

/-- Definitional unfolding of `modulusOfContinuity`. -/
theorem modulusOfContinuity_def (D : X →L[ℝ] Z) (A : X →L[ℝ] Y) (M : Set X) (δ : ℝ) :
    modulusOfContinuity D A M δ = sSup {r : ℝ | ∃ x ∈ M, ‖A x‖ ≤ δ ∧ r = ‖D x‖} :=
  rfl

private lemma bddAbove_modulusOfContinuity_set (D : X →L[ℝ] Z) (A : X →L[ℝ] Y)
    {M : Set X} (hM : Bornology.IsBounded M) (δ : ℝ) :
    BddAbove {r : ℝ | ∃ x ∈ M, ‖A x‖ ≤ δ ∧ r = ‖D x‖} := by
  obtain ⟨C, _, hC⟩ := hM.exists_pos_norm_le
  refine ⟨‖D‖ * C, ?_⟩
  rintro r ⟨x, hx, -, rfl⟩
  exact (D.le_opNorm x).trans (mul_le_mul_of_nonneg_left (hC x hx) (norm_nonneg D))

/-- **Remark 3 (`\label{rem:modul}`, monotonicity)**: For a bounded source set `M`, the modulus
of continuity `δ ↦ ω_M(δ)` is monotone in `δ`. -/
theorem modulusOfContinuity_mono (D : X →L[ℝ] Z) (A : X →L[ℝ] Y)
    {M : Set X} (hM : Bornology.IsBounded M) {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    modulusOfContinuity D A M δ₁ ≤ modulusOfContinuity D A M δ₂ := by
  rw [modulusOfContinuity_def, modulusOfContinuity_def]
  set S₁ := {r : ℝ | ∃ x ∈ M, ‖A x‖ ≤ δ₁ ∧ r = ‖D x‖}
  set S₂ := {r : ℝ | ∃ x ∈ M, ‖A x‖ ≤ δ₂ ∧ r = ‖D x‖}
  have hS₂_bdd : BddAbove S₂ := bddAbove_modulusOfContinuity_set D A hM δ₂
  rcases S₁.eq_empty_or_nonempty with hS₁ | hS₁
  · rw [hS₁, Real.sSup_empty]
    rcases S₂.eq_empty_or_nonempty with hS₂ | ⟨r, hr⟩
    · rw [hS₂, Real.sSup_empty]
    · obtain ⟨x, _, _, rfl⟩ := hr
      exact (norm_nonneg (D x)).trans (le_csSup hS₂_bdd ⟨x, ‹_›, ‹_›, rfl⟩)
  · refine csSup_le_csSup hS₂_bdd hS₁ ?_
    rintro r ⟨x, hxM, hxA, rfl⟩
    exact ⟨x, hxM, hxA.trans hδ, rfl⟩

/-- **Remark 3 (`\label{rem:modul}`, scaling)**: For `E > 0` and any source set `M ⊆ X`,
`ω_{E • M}(δ) = E * ω_M(δ / E)`. -/
theorem modulusOfContinuity_smul (D : X →L[ℝ] Z) (A : X →L[ℝ] Y) (M : Set X)
    {E δ : ℝ} (hE : 0 < E) :
    modulusOfContinuity D A (E • M) δ = E * modulusOfContinuity D A M (δ / E) := by
  rw [modulusOfContinuity_def, modulusOfContinuity_def]
  set S := {r : ℝ | ∃ x ∈ M, ‖A x‖ ≤ δ / E ∧ r = ‖D x‖}
  have hset : {r : ℝ | ∃ y ∈ E • M, ‖A y‖ ≤ δ ∧ r = ‖D y‖} = (fun r ↦ E * r) '' S := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_image, S]
    constructor
    · rintro ⟨y, ⟨x, hxM, rfl⟩, hyA, rfl⟩
      refine ⟨‖D x‖, ⟨x, hxM, ?_, rfl⟩, ?_⟩
      · rw [map_smul, norm_smul, Real.norm_of_nonneg hE.le] at hyA
        exact (le_div_iff₀' hE).mpr hyA
      · rw [map_smul, norm_smul, Real.norm_of_nonneg hE.le]
    · rintro ⟨r', ⟨x, hxM, hxA, rfl⟩, rfl⟩
      refine ⟨E • x, ⟨x, hxM, rfl⟩, ?_, ?_⟩
      · rw [map_smul, norm_smul, Real.norm_of_nonneg hE.le]
        exact (le_div_iff₀' hE).mp hxA
      · rw [map_smul, norm_smul, Real.norm_of_nonneg hE.le]
  rw [hset]
  rcases S.eq_empty_or_nonempty with hS | hS
  · simp [hS]
  · by_cases hbdd : BddAbove S
    · have hbdd' : BddAbove ((fun r ↦ E * r) '' S) := by
        obtain ⟨B, hB⟩ := hbdd
        refine ⟨E * B, ?_⟩
        rintro _ ⟨r, hr, rfl⟩
        exact mul_le_mul_of_nonneg_left (hB hr) hE.le
      refine le_antisymm ?_ ?_
      · refine csSup_le (hS.image _) ?_
        rintro _ ⟨r, hr, rfl⟩
        exact mul_le_mul_of_nonneg_left (le_csSup hbdd hr) hE.le
      · rw [← le_div_iff₀' hE]
        refine csSup_le hS fun r hr ↦ ?_
        rw [le_div_iff₀' hE]
        exact le_csSup hbdd' ⟨r, hr, rfl⟩
    · have hbdd' : ¬ BddAbove ((fun r ↦ E * r) '' S) := by
        intro ⟨B, hB⟩
        refine hbdd ⟨B / E, fun r hr ↦ ?_⟩
        rw [le_div_iff₀' hE]
        exact hB ⟨r, hr, rfl⟩
      rw [Real.sSup_of_not_bddAbove hbdd, Real.sSup_of_not_bddAbove hbdd', mul_zero]

/-- **Remark 3 (`\label{rem:modul}`, ball-radius bound)**: If conditional stability holds on the
unit ball for `0 < δ' ≤ ‖A‖`, then for every `E > 1` and `0 < δ ≤ ‖A‖`,
`ω_{closedBall 0 E}(δ) ≤ E * Ψ(δ / E)`. -/
theorem sup_norm_le_of_conditionalStability_ball (D : X →L[ℝ] Z) (A : X →L[ℝ] Y)
    {Ψ : ℝ → ℝ} {E δ : ℝ} (hE : 1 < E) (hδ : δ ∈ Set.Ioc (0 : ℝ) ‖A‖)
    (hstab : ∀ δ' ∈ Set.Ioc (0 : ℝ) ‖A‖, ∀ x : X, ‖x‖ ≤ 1 → ‖A x‖ ≤ δ' → ‖D x‖ ≤ Ψ δ') :
    modulusOfContinuity D A (Metric.closedBall 0 E) δ ≤ E * Ψ (δ / E) := by
  have hE_pos : 0 < E := zero_lt_one.trans hE
  have hball : Metric.closedBall (0 : X) E = E • Metric.closedBall (0 : X) 1 := by
    ext x
    simp only [Metric.mem_closedBall, dist_zero_right, Set.mem_smul_set]
    constructor
    · intro hx
      refine ⟨E⁻¹ • x, ?_, smul_inv_smul₀ hE_pos.ne' x⟩
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hE_pos.le)]
      exact (inv_mul_le_iff₀ hE_pos).mpr (by simpa using hx)
    · rintro ⟨y, hy, rfl⟩
      rw [norm_smul, Real.norm_of_nonneg hE_pos.le]
      exact mul_le_of_le_one_right hE_pos.le hy
  rw [hball, modulusOfContinuity_smul D A _ hE_pos]
  refine mul_le_mul_of_nonneg_left ?_ hE_pos.le
  have hδE : δ / E ∈ Set.Ioc (0 : ℝ) ‖A‖ :=
    ⟨div_pos hδ.1 hE_pos, (div_le_self hδ.1.le hE.le).trans hδ.2⟩
  rw [modulusOfContinuity_def]
  refine csSup_le ⟨0, ⟨0, by simp, by simp [hδE.1.le], by simp⟩⟩ ?_
  rintro r ⟨x, hx, hxA, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  exact hstab (δ / E) hδE x hx hxA

end ModulusOfContinuity

section ConverseAndCounterexample

/-- **Remark 4 (power-type concavity characterization)**: For `c > 0` and `p > 0`, the function
`t ↦ (c * (√t) ^ p) ^ 2` is concave on `(0, ∞)` if and only if `p ≤ 1`. -/
theorem concaveOn_rpow_sq_sqrt_iff {c p : ℝ} (hc : 0 < c) (hp : 0 < p) :
    ConcaveOn ℝ (Set.Ioi (0 : ℝ)) (fun t ↦ (c * (Real.sqrt t) ^ p) ^ 2) ↔ p ≤ 1 := by
  have heq : Set.EqOn (fun t ↦ (c * (Real.sqrt t) ^ p) ^ 2) (fun t ↦ c ^ 2 * t ^ p)
      (Set.Ioi (0 : ℝ)) := by
    intro t (ht : 0 < t)
    dsimp only
    rw [mul_pow, Real.sqrt_eq_rpow, ← Real.rpow_mul ht.le]
    have h2 : (t ^ (1 / 2 * p)) ^ (2 : ℕ) = t ^ p := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
      congr 1
      norm_num
      ring
    rw [h2]
  constructor
  · intro hconc0
    have hconc := hconc0.congr heq
    by_contra! hp1
    have hsc := (strictConvexOn_rpow hp1).subset Set.Ioi_subset_Ici_self (convex_Ioi 0)
    have h1 : (1 : ℝ) ∈ Set.Ioi (0 : ℝ) := zero_lt_one
    have h2 : (2 : ℝ) ∈ Set.Ioi (0 : ℝ) := zero_lt_two
    have hlt := hsc.2 h1 h2 (by norm_num) (by positivity : (0 : ℝ) < 1 / 2)
      (by positivity : (0 : ℝ) < 1 / 2) (by norm_num)
    have hle := hconc.2 h1 h2 (by positivity : (0 : ℝ) ≤ 1 / 2)
      (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    dsimp only [smul_eq_mul] at hlt hle
    have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
    nlinarith
  · intro hp1
    exact (((Real.concaveOn_rpow hp.le hp1).subset Set.Ioi_subset_Ici_self (convex_Ioi 0)).smul
      (sq_nonneg c)).congr heq.symm

section ConverseTheorem

variable {X Y Z : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

private lemma tsum_mul_le_of_concaveOn {f : ℝ → ℝ} (hf_conc : ConcaveOn ℝ (Set.Ici 0) f)
    (hf0 : f 0 = 0) (hf_mono : MonotoneOn f (Set.Ici 0)) {w p : ℕ → ℝ} {S R : ℝ}
    (hw_nonneg : ∀ i, 0 ≤ w i) (hw_sum : HasSum w 1)
    (hp_nonneg : ∀ i, 0 ≤ p i) (hwp_sum : HasSum (fun i ↦ w i * p i) S)
    {g : ℕ → ℝ} (hg_sum : HasSum g R)
    (hg_le : ∀ i, g i ≤ w i * f (p i)) :
    R ≤ f S := by
  have hS_nonneg : 0 ≤ S := hasSum_le (fun i ↦ mul_nonneg (hw_nonneg i) (hp_nonneg i))
    hasSum_zero hwp_sum
  refine hasSum_le_of_sum_le hg_sum fun s ↦ ?_
  refine (Finset.sum_le_sum fun i _ ↦ hg_le i).trans ?_
  set W : ℝ := ∑ i ∈ s, w i
  set P : ℝ := ∑ i ∈ s, w i * p i
  have hW_nonneg : 0 ≤ W := Finset.sum_nonneg fun i _ ↦ hw_nonneg i
  have hW_le_one : W ≤ 1 := sum_le_hasSum s (fun i _ ↦ hw_nonneg i) hw_sum
  have hP_nonneg : 0 ≤ P := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw_nonneg i) (hp_nonneg i)
  have hP_le_S : P ≤ S := sum_le_hasSum s (fun i _ ↦ mul_nonneg (hw_nonneg i) (hp_nonneg i)) hwp_sum
  rcases hW_nonneg.eq_or_lt with hW0 | hW_pos
  · have hwi0 : ∀ i ∈ s, w i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hw_nonneg i).mp hW0.symm
    have hsum0 : ∑ i ∈ s, w i * f (p i) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [hwi0 i hi]
    rw [hsum0, ← hf0]
    exact hf_mono (le_refl (0 : ℝ)) hS_nonneg hS_nonneg
  · have hjensen := hf_conc.le_map_sum (t := s) (w := fun i ↦ w i / W) (p := p)
      (fun i _ ↦ div_nonneg (hw_nonneg i) hW_pos.le)
      (by rw [← Finset.sum_div, div_self hW_pos.ne'])
      (fun i _ ↦ hp_nonneg i)
    dsimp only [smul_eq_mul] at hjensen
    have hmul : ∑ i ∈ s, w i * f (p i) ≤ W * f (P / W) := by
      have h1 := mul_le_mul_of_nonneg_left hjensen hW_pos.le
      have hlhs : W * ∑ i ∈ s, w i / W * f (p i) = ∑ i ∈ s, w i * f (p i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        field_simp [hW_pos.ne']
      have hrhs : ∑ i ∈ s, w i / W * p i = P / W := by
        simp_rw [div_mul_eq_mul_div]
        rw [← Finset.sum_div]
      rwa [hlhs, hrhs] at h1
    have hconc0 := hf_conc.2 (le_refl (0 : ℝ)) (div_nonneg hP_nonneg hW_pos.le)
      (sub_nonneg.mpr hW_le_one) hW_pos.le (sub_add_cancel 1 W)
    dsimp only [smul_eq_mul] at hconc0
    rw [hf0, mul_zero, zero_add, zero_add, mul_div_cancel₀ _ hW_pos.ne'] at hconc0
    exact hmul.trans (hconc0.trans (hf_mono hP_nonneg hS_nonneg hP_le_S))

omit [CompleteSpace X] in
/-- **Theorem 1 (`\label{thm:general}`, repaired converse)**: If `D` and `A` admit a common
Hilbert basis `(u_i)` of right singular vectors with `‖D (u i)‖ = σ_i(D)` and
`‖A (u i)‖ = σ_i(A)` simultaneously, `t ↦ (Ψ (√t)) ^ 2` is concave on `[0, ∞)` with `Ψ 0 = 0`
and `Ψ` monotone on `[0, ∞)`, and `σ_i(D) ≤ Ψ(σ_i(A))` for all `i`, then the conditional
stability estimate `‖x‖ ≤ 1 → ‖A x‖ ≤ δ → ‖D x‖ ≤ Ψ δ` holds for all `δ > 0`. -/
theorem conditionalStability_of_singularValue_le_of_comonotone {D : X →L[ℝ] Z} {A : X →L[ℝ] Y}
    (u : HilbertBasis ℕ ℝ X)
    (hD_orth : Pairwise (fun i j ↦ ⟪D (u i), D (u j)⟫_ℝ = 0))
    (hA_orth : Pairwise (fun i j ↦ ⟪A (u i), A (u j)⟫_ℝ = 0))
    (hD_sv : ∀ i : ℕ, ‖D (u i)‖ = (D.singularValue i : ℝ))
    (hA_sv : ∀ i : ℕ, ‖A (u i)‖ = (A.singularValue i : ℝ))
    {Ψ : ℝ → ℝ} (hΨ_zero : Ψ 0 = 0) (hΨ_mono : MonotoneOn Ψ (Set.Ici 0))
    (hΨ_conc : ConcaveOn ℝ (Set.Ici 0) (fun t ↦ (Ψ (Real.sqrt t)) ^ 2))
    (h_est : ∀ i : ℕ, (D.singularValue i : ℝ) ≤ Ψ (A.singularValue i)) :
    ∀ δ > 0, ∀ x : X, ‖x‖ ≤ 1 → ‖A x‖ ≤ δ → ‖D x‖ ≤ Ψ δ := by
  intro δ hδ x hx_norm hAx
  have hΨ_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ Ψ t := fun t ht ↦
    hΨ_zero ▸ hΨ_mono (le_refl (0 : ℝ)) ht ht
  by_cases hx0 : x = 0
  · subst hx0
    simpa [hΨ_zero] using hΨ_nonneg δ hδ.le
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    let y : X := ‖x‖⁻¹ • x
    have hy_norm : ‖y‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_cancel₀ hx_pos.ne']
    let f : ℝ → ℝ := fun t ↦ (Ψ (Real.sqrt t)) ^ 2
    have hf0 : f 0 = 0 := by simp [f, hΨ_zero]
    have hf_mono : MonotoneOn f (Set.Ici 0) := by
      intro s hs t ht hst
      dsimp only [f]
      have hsq : Real.sqrt s ≤ Real.sqrt t := Real.sqrt_le_sqrt hst
      exact sq_le_sq.mpr (by
        rw [abs_of_nonneg (hΨ_nonneg _ (Real.sqrt_nonneg s)),
          abs_of_nonneg (hΨ_nonneg _ (Real.sqrt_nonneg t))]
        exact hΨ_mono (Real.sqrt_nonneg s) (Real.sqrt_nonneg t) hsq)
    have hw_sum : HasSum (fun i ↦ ⟪u i, y⟫_ℝ ^ 2) 1 := by
      have h := u.hasSum_norm_sq_inner y
      rw [hy_norm, one_pow] at h
      simpa [Real.norm_eq_abs, sq_abs] using h
    have hA_sum : HasSum (fun i ↦ ⟪u i, y⟫_ℝ ^ 2 * (A.singularValue i : ℝ) ^ 2) (‖A y‖ ^ 2) := by
      simpa [hA_sv, Real.norm_eq_abs, sq_abs] using
        u.hasSum_norm_sq_inner_mul_norm_sq_apply hA_orth y
    have hD_sum : HasSum (fun i ↦ ⟪u i, y⟫_ℝ ^ 2 * (D.singularValue i : ℝ) ^ 2) (‖D y‖ ^ 2) := by
      simpa [hD_sv, Real.norm_eq_abs, sq_abs] using
        u.hasSum_norm_sq_inner_mul_norm_sq_apply hD_orth y
    have hDy_sq : ‖D y‖ ^ 2 ≤ f (‖A y‖ ^ 2) := by
      refine tsum_mul_le_of_concaveOn hΨ_conc hf0 hf_mono
        (fun i ↦ sq_nonneg _) hw_sum
        (fun i ↦ sq_nonneg _) hA_sum hD_sum fun i ↦ ?_
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have h1 : (D.singularValue i : ℝ) ^ 2 ≤ (Ψ (A.singularValue i : ℝ)) ^ 2 := by
        have hAi := hΨ_nonneg _ (NNReal.coe_nonneg (A.singularValue i))
        have hDi : 0 ≤ (D.singularValue i : ℝ) := NNReal.coe_nonneg _
        nlinarith [h_est i]
      simpa [f, Real.sqrt_sq (NNReal.coe_nonneg (A.singularValue i))] using h1
    let a : ℝ := ‖x‖ ^ 2
    have ha_nonneg : 0 ≤ a := sq_nonneg _
    have ha_le_one : a ≤ 1 := by nlinarith
    have hx_y : x = ‖x‖ • y := by
      dsimp only [y]
      rw [smul_smul, mul_inv_cancel₀ hx_pos.ne', one_smul]
    have hAx_sq : ‖A x‖ ^ 2 = a * ‖A y‖ ^ 2 := by
      rw [hx_y, map_smul, norm_smul, Real.norm_of_nonneg hx_pos.le, mul_pow]
    have hDx_sq : ‖D x‖ ^ 2 = a * ‖D y‖ ^ 2 := by
      rw [hx_y, map_smul, norm_smul, Real.norm_of_nonneg hx_pos.le, mul_pow]
    have hconc_a := hΨ_conc.2 (le_refl (0 : ℝ)) (sq_nonneg ‖A y‖)
      (sub_nonneg.mpr ha_le_one) ha_nonneg (sub_add_cancel 1 a)
    dsimp only [smul_eq_mul] at hconc_a
    change (1 - a) * f 0 + a * f (‖A y‖ ^ 2) ≤ f ((1 - a) * 0 + a * ‖A y‖ ^ 2) at hconc_a
    rw [hf0, mul_zero, zero_add, zero_add, ← hAx_sq] at hconc_a
    have hDx_le_Ax : ‖D x‖ ^ 2 ≤ (Ψ ‖A x‖) ^ 2 := by
      calc ‖D x‖ ^ 2 = a * ‖D y‖ ^ 2 := hDx_sq
        _ ≤ a * f (‖A y‖ ^ 2) := mul_le_mul_of_nonneg_left hDy_sq ha_nonneg
        _ ≤ f (‖A x‖ ^ 2) := hconc_a
        _ = (Ψ ‖A x‖) ^ 2 := by simp [f, Real.sqrt_sq (norm_nonneg (A x))]
    have hDx_le : ‖D x‖ ≤ Ψ ‖A x‖ := by
      have h1 := hΨ_nonneg ‖A x‖ (norm_nonneg _)
      have h2 := norm_nonneg (D x)
      nlinarith
    exact hDx_le.trans (hΨ_mono (norm_nonneg _) hδ.le hAx)

end ConverseTheorem

section Counterexample

private abbrev SeqL2 := lp (fun _ : ℕ ↦ ℝ) 2

private noncomputable def seqA : lp (fun _ : ℕ ↦ ℝ) ⊤ :=
  ⟨fun n ↦ (n + 1 : ℝ)⁻¹, memℓp_infty ⟨1, by
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩⟩

private noncomputable def seqD : lp (fun _ : ℕ ↦ ℝ) ⊤ :=
  ⟨fun n ↦ if n = 0 then 1 / 2 else if n = 1 then 1 else (n + 1 : ℝ)⁻¹, memℓp_infty ⟨1, by
    rintro _ ⟨n, rfl⟩
    dsimp only
    split_ifs <;> norm_num
    rw [abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩⟩

private lemma tendsto_seqA : Tendsto (fun n : ℕ ↦ ‖seqA n‖) cofinite (𝓝 0) := by
  rw [Nat.cofinite_eq_atTop]
  have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  refine h1.congr fun n ↦ ?_
  change ((n : ℝ) + 1)⁻¹ = ‖((n + 1 : ℝ)⁻¹)‖
  rw [Real.norm_of_nonneg (by positivity)]

private lemma tendsto_seqD : Tendsto (fun n : ℕ ↦ ‖seqD n‖) cofinite (𝓝 0) := by
  refine tendsto_seqA.congr' ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn0 : n ≠ 0 := by omega
  have hn1 : n ≠ 1 := by omega
  change ‖seqA n‖ = ‖if n = 0 then (1 / 2 : ℝ) else if n = 1 then 1 else (n + 1 : ℝ)⁻¹‖
  simp [seqA, hn0, hn1]

private lemma not_isClosed_range_diagOp (d : lp (fun _ : ℕ ↦ ℝ) ⊤)
    (hd_pos : ∀ n : ℕ, 0 < d n) (hd_tail : ∀ n : ℕ, 2 ≤ n → d n = (n + 1 : ℝ)⁻¹) :
    ¬ IsClosed (Set.range (lp.diagonalCLM (p := 2) d)) := by
  have hy_mem : Memℓp (fun n : ℕ ↦ (n + 1 : ℝ)⁻¹) 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs]
    have hsum : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (2 : ℝ))⁻¹) :=
      Real.summable_nat_rpow_inv.2 one_lt_two
    simpa [Real.rpow_two, inv_pow] using (summable_nat_add_iff 1).2 hsum
  let y : SeqL2 := ⟨fun n ↦ (n + 1 : ℝ)⁻¹, hy_mem⟩
  intro hclosed
  have hy_clos : y ∈ closure (Set.range (lp.diagonalCLM (p := 2) d)) := by
    refine mem_closure_of_tendsto (lp.hasSum_single (by norm_num) y).tendsto_sum_nat
      (Eventually.of_forall fun N ↦ ?_)
    refine ⟨∑ n ∈ Finset.range N, lp.single 2 n ((d n)⁻¹ * y n), ?_⟩
    rw [map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [lp.diagonalCLM_single, mul_inv_cancel_left₀ (hd_pos n).ne']
  obtain ⟨x, hx⟩ := hclosed.closure_eq ▸ hy_clos
  have hx_tend : Tendsto (fun n : ℕ ↦ ‖x n‖ ^ (2 : ℝ≥0∞).toReal) cofinite (𝓝 0) :=
    ((lp.memℓp x).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).tendsto_cofinite_zero
  rw [Nat.cofinite_eq_atTop] at hx_tend
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hx_tend (1 / 4 : ℝ) (by norm_num)
  let k := max M 2
  have hxk : (lp.diagonalCLM (p := 2) d x) k = y k := congrFun (congrArg Subtype.val hx) k
  simp only [lp.diagonalCLM_apply, hd_tail k (le_max_right M 2)] at hxk
  have hk_ne : ((k : ℝ) + 1)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
  have hxk_one : x k = 1 := mul_left_cancel₀ hk_ne (by simpa [y] using hxk)
  have hMk := hM k (le_max_left M 2)
  rw [Real.dist_eq, sub_zero, hxk_one] at hMk
  norm_num at hMk

private lemma adjoint_diagonalCLM (d : lp (fun _ : ℕ ↦ ℝ) ⊤) :
    ContinuousLinearMap.adjoint (lp.diagonalCLM (p := 2) d) = lp.diagonalCLM (p := 2) d := by
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_right ℝ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [lp.inner_eq_tsum, lp.diagonalCLM_apply, RCLike.inner_apply, conj_trivial]
  exact tsum_congr fun n ↦ by ring

private lemma swap01_memℓp (x : SeqL2) : Memℓp (fun k ↦ x (Equiv.swap 0 1 k)) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  exact (Equiv.swap (0 : ℕ) 1).summable_iff.mpr
    ((lp.memℓp x).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal))

private lemma norm_swap01 (x : SeqL2) :
    ‖(⟨fun k ↦ x (Equiv.swap 0 1 k), swap01_memℓp x⟩ : SeqL2)‖ = ‖x‖ := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have h1 := lp.norm_eq_tsum_rpow hp (⟨fun k ↦ x (Equiv.swap 0 1 k), swap01_memℓp x⟩ : SeqL2)
  have h2 := lp.norm_eq_tsum_rpow hp x
  rw [h1, h2]
  congr 1
  exact (Equiv.swap (0 : ℕ) 1).tsum_eq fun k ↦ ‖x k‖ ^ (2 : ℝ≥0∞).toReal

/-- **Counterexample to the unguarded converse of Theorem 1 (`\label{thm:general}`)**:
On `X = Y = Z = lp (fun _ : ℕ ↦ ℝ) 2`, taking diagonal operators `A` with eigenvalues
`(1, 1/2, 1/3, 1/4, ...)` and `D` with eigenvalues `(1/2, 1, 1/3, 1/4, ...)`, and `Ψ = id`:
- `A` and `D` are compact operators with non-closed ranges;
- `D^* D` and `A^* A` commute;
- `t ↦ (Ψ (√t)) ^ 2` is concave on `[0, ∞)`;
- `σ_n(D) = σ_n(A)` and `σ_n(D) ≤ Ψ (σ_n(A))` for all `n : ℕ`;
- yet conditional stability fails at `δ = 1 / 2` on the unit vector `x = lp.single 2 1 1`. -/
theorem counterexample_thm_general_converse :
    ∃ (A D : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) (Ψ : ℝ → ℝ),
      ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      IsCompactOperator A ∧ IsCompactOperator D ∧
      ¬ IsClosed (Set.range A) ∧ ¬ IsClosed (Set.range D) ∧
      StrictMonoOn Ψ (Set.Ici 0) ∧ ContinuousOn Ψ (Set.Ici 0) ∧ Ψ 0 = 0 ∧
      (∀ δ : ℝ, 0 < δ → 0 < Ψ δ) ∧ (1 / 2 : ℝ) ≤ ‖A‖ ∧
      (ContinuousLinearMap.adjoint D ∘L D) ∘L (ContinuousLinearMap.adjoint A ∘L A) =
        (ContinuousLinearMap.adjoint A ∘L A) ∘L (ContinuousLinearMap.adjoint D ∘L D) ∧
      ConcaveOn ℝ (Set.Ici 0) (fun t ↦ (Ψ (Real.sqrt t)) ^ 2) ∧
      (∀ n : ℕ, D.singularValue n = A.singularValue n) ∧
      (∀ n : ℕ, (D.singularValue n : ℝ) ≤ Ψ (A.singularValue n)) ∧
      ∃ x : lp (fun _ : ℕ ↦ ℝ) 2, ‖x‖ ≤ 1 ∧ ‖A x‖ ≤ 1 / 2 ∧ Ψ (1 / 2) < ‖D x‖ := by
  let A : SeqL2 →L[ℝ] SeqL2 := lp.diagonalCLM (p := 2) seqA
  let D : SeqL2 →L[ℝ] SeqL2 := lp.diagonalCLM (p := 2) seqD
  have hA_not_closed : ¬ IsClosed (Set.range A) :=
    not_isClosed_range_diagOp seqA (fun n ↦ by change 0 < ((n : ℝ) + 1)⁻¹; positivity)
      (fun _ _ ↦ rfl)
  have hsv : ∀ n : ℕ, D.singularValue n = A.singularValue n := by
    intro n
    let W_lin : SeqL2 →ₗ[ℝ] SeqL2 :=
      { toFun := fun x ↦ ⟨fun k ↦ x (Equiv.swap 0 1 k), swap01_memℓp x⟩
        map_add' := fun x y ↦ by ext k; rfl
        map_smul' := fun c x ↦ by ext k; rfl }
    let W : SeqL2 →L[ℝ] SeqL2 :=
      { toLinearMap := W_lin
        cont := AddMonoidHomClass.continuous_of_bound W_lin 1 fun x ↦ by
          rw [one_mul]
          exact le_of_eq (norm_swap01 x) }
    have hW_norm : ‖W‖₊ ≤ 1 := by
      rw [← NNReal.coe_le_coe]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
      change ‖W_lin x‖ ≤ 1 * ‖x‖
      rw [one_mul]
      exact le_of_eq (norm_swap01 x)
    have hW_coord : ∀ (y : SeqL2) (i : ℕ), (W y) i = y (Equiv.swap 0 1 i) := fun _ _ ↦ rfl
    have hDA : D = W.comp (A.comp W) := by
      refine ContinuousLinearMap.ext fun x ↦ lp.ext <| funext fun k ↦ ?_
      simp only [ContinuousLinearMap.comp_apply, D, A, lp.diagonalCLM_apply, hW_coord,
        Equiv.swap_apply_self]
      rcases eq_or_ne k 0 with rfl | hk0
      · norm_num [seqD, seqA, Equiv.swap_apply_left]
      · rcases eq_or_ne k 1 with rfl | hk1
        · norm_num [seqD, seqA, Equiv.swap_apply_right]
        · have hsw : Equiv.swap 0 1 k = k := Equiv.swap_apply_of_ne_of_ne hk0 hk1
          simp [seqD, seqA, hk0, hk1, hsw]
    have hWW : ∀ y : SeqL2, W (W y) = y := fun y ↦ lp.ext <| funext fun i ↦ by
      simp only [hW_coord, Equiv.swap_apply_self]
    have hAD : A = W.comp (D.comp W) := by
      rw [hDA]
      refine ContinuousLinearMap.ext fun x ↦ ?_
      simp only [ContinuousLinearMap.comp_apply, hWW]
    refine le_antisymm ?_ ?_
    · rw [hDA]
      calc (W.comp (A.comp W)).singularValue n ≤ ‖W‖₊ * A.singularValue n * ‖W‖₊ :=
            ContinuousLinearMap.singularValue_comp_comp_le W A W n
        _ ≤ 1 * A.singularValue n * 1 := by gcongr
        _ = A.singularValue n := by ring
    · rw [hAD]
      calc (W.comp (D.comp W)).singularValue n ≤ ‖W‖₊ * D.singularValue n * ‖W‖₊ :=
            ContinuousLinearMap.singularValue_comp_comp_le W D W n
        _ ≤ 1 * D.singularValue n * 1 := by gcongr
        _ = D.singularValue n := by ring
  refine ⟨A, D, id, ?_, ?_, ?_, ?_, hA_not_closed, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_, hsv,
    fun n ↦ (congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) (hsv n)).le, ?_⟩
  · intro hfin
    exact hA_not_closed (LinearMap.range (A : SeqL2 →ₗ[ℝ] SeqL2)).isClosed_of_finiteDimensional
  · exact lp.separableSpace (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  · exact lp.isCompactOperator_diagonalCLM seqA tendsto_seqA
  · exact lp.isCompactOperator_diagonalCLM seqD tendsto_seqD
  · refine not_isClosed_range_diagOp seqD (fun n ↦ ?_) (fun n hn ↦ ?_)
    · change 0 < if n = 0 then (1 / 2 : ℝ) else if n = 1 then 1 else (n + 1 : ℝ)⁻¹
      split_ifs <;> positivity
    · have hn0 : n ≠ 0 := by omega
      have hn1 : n ≠ 1 := by omega
      change (if n = 0 then (1 / 2 : ℝ) else if n = 1 then 1 else (n + 1 : ℝ)⁻¹) = _
      simp [hn0, hn1]
  · intro _ _ _ _ hlt
    exact hlt
  · exact continuousOn_id
  · intro δ hδ
    exact hδ
  · have hx0_norm : ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)‖ = 1 := by
      rw [lp.norm_single (by norm_num), norm_one]
    have hAx0 : ‖A (lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ))‖ = 1 := by
      dsimp only [A]
      rw [lp.diagonalCLM_single, lp.norm_single (by norm_num)]
      norm_num [seqA]
    have h1_le : 1 ≤ ‖A‖ := by
      simpa only [hAx0, hx0_norm, mul_one] using
        A.le_opNorm (lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ))
    linarith
  · have hDD : ContinuousLinearMap.adjoint D ∘L D = lp.diagonalCLM (p := 2) (seqD * seqD) := by
      dsimp only [D]
      rw [adjoint_diagonalCLM, ← lp.diagonalCLM_mul]
    have hAA : ContinuousLinearMap.adjoint A ∘L A = lp.diagonalCLM (p := 2) (seqA * seqA) := by
      dsimp only [A]
      rw [adjoint_diagonalCLM, ← lp.diagonalCLM_mul]
    rw [hDD, hAA, ← lp.diagonalCLM_mul, ← lp.diagonalCLM_mul, mul_comm]
  · refine ConcaveOn.congr (f := id)
      ⟨convex_Ici 0, fun x _ y _ a b _ _ _ ↦ by simp only [id_eq, smul_eq_mul]; linarith⟩
      fun t (ht : 0 ≤ t) ↦ ?_
    simp only [id_eq]
    rw [Real.sq_sqrt ht]
  · refine ⟨lp.single 2 1 (1 : ℝ), ?_, ?_, ?_⟩
    · rw [lp.norm_single (by norm_num), norm_one]
    · dsimp only [A]
      rw [lp.diagonalCLM_single, lp.norm_single (by norm_num)]
      norm_num [seqA]
    · dsimp only [D]
      rw [lp.diagonalCLM_single, lp.norm_single (by norm_num)]
      norm_num [seqD]

end Counterexample

end ConverseAndCounterexample

end

end Papers.arxiv_2111_01036
