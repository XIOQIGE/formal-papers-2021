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

public import PaperLib.Analysis.Approximation.LegendreBasis
public import Papers.arxiv_2111_01036.Operators
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Basic

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.HilbertSchmidt
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.MinMax
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt

/-!
# Improved Singular-Value Decay for $B^{(H)} \circ J$

This module formalizes Section 5 (`\label{sec:bounding-sing-numbers}`, lines 856–1038) of Hofmann
and Mathé (`arXiv:2111.01036v2`), proving the improved upper singular-value decay rate
$\sigma_n(B^{(H)} \circ J) = O((n + 1)^{-3/2})$ via shifted Legendre Hilbert–Schmidt remainder
bounds. Section 6 (`\label{sec:discussion}`) is formalized in
`Papers.arxiv_2111_01036.UnitaryDiscussion`.

## Main declarations

- `Papers.arxiv_2111_01036.tsum_singularValue_sq_tail_le_hilbertSchmidtNorm_sq_of_rank_le`,
  `Papers.arxiv_2111_01036.tsum_singularValue_sq_tail_le_hilbertSchmidtNorm_sq_of_starProjection`,
  `Papers.arxiv_2111_01036.tsum_singularValue_sq_tail_le_hilbertSchmidtNorm_sq`,
  `Papers.arxiv_2111_01036.exists_singularProj_tsum_singularValue_sq_tail_eq`: Proposition 3
  (`\label{pro:Baumeister}`) bounding the tail sum of squared singular values by the
  Hilbert–Schmidt norm squared of $A(I - Q_n)$, with equality for a top-$n$ singular projection.
- `Papers.arxiv_2111_01036.rpow_mul_sq_le_of_tsum_tail_le`: Lemma 4 (`\label{lem:sj-kappa}`)
  converting tail square-sum decay $O(n^{-2\kappa})$ of an antitone nonnegative sequence into
  pointwise decay $O(i^{-(1 + 2\kappa)})$.
- `Papers.arxiv_2111_01036.monomialNormalizedLp`,
  `Papers.arxiv_2111_01036.norm_monomialNormalizedLp`,
  `Papers.arxiv_2111_01036.inner_hausdorff_comp_integrationOp_legendre_eq`: $L^2$-normalized
  monomials $h_i(s) = \sqrt{2i + 1}\, s^i$ and Lemma 5 (`\label{lem:ji}`) expressing
  $[B^{(H)} J \varphi_j]_m$ via $\langle h_{m+1}, \varphi_j \rangle$.
- `Papers.arxiv_2111_01036.hilbertSchmidtNorm_sq_comp_sub_legendreProjOp`,
  `Papers.arxiv_2111_01036.tsum_inv_sq_mul_two_mul_add_one_le`,
  `Papers.arxiv_2111_01036.hilbertSchmidtNorm_sq_comp_sub_legendreProjOp_le`: exact Legendre
  Hilbert–Schmidt remainder identity (`\label{eq:HS-expand}`, `\label{eq:hope}`) and the
  $O(n^{-2})$ bound.
- `Papers.arxiv_2111_01036.singularValue_hausdorff_comp_integrationOp_le`,
  `singularValue_hausdorff_comp_integrationOp_div_singularValue_integrationOp_le`
  (Theorem 3, `\label{thm:improvedrate}`, `\label{eq:rough2}`): establishing
  $\sigma_n(B^{(H)} \circ J) \le C (n + 1)^{-3/2}$ and
  $\sigma_n(B^{(H)} \circ J) / \sigma_n(J) \le K (n + 1)^{-1/2}$.

## Source correspondence

- `HM-arxiv.tex`, Section 5
  (`\label{sec:bounding-sing-numbers}`, lines 856–1038): `\label{thm:improvedrate}`,
  `\label{eq:rough2}`, `\label{pro:Baumeister}`, `\label{lem:sj-kappa}`, `\label{lem:ji}`,
  `\label{eq:HS-expand}`, and `\label{eq:hope}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2111_01036

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal Polynomial Real

section BaumeisterProjectionBound

private lemma rank_comp_le_of_rank_le.{u, v} {X : Type u} {Y : Type v}
    [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    (A : X →L[ℝ] Y) {Q : X →L[ℝ] X} {n : ℕ} (hQ : Q.rank ≤ n) :
    (A.comp Q).rank ≤ n := by
  have h1 : Cardinal.lift.{u, v} (A.comp Q).rank ≤ Cardinal.lift.{v, u} Q.rank :=
    LinearMap.lift_rank_comp_le_right (Q : X →ₗ[ℝ] X) (A : X →ₗ[ℝ] Y)
  have h2 : Cardinal.lift.{v, u} Q.rank ≤ (n : Cardinal.{max u v}) := by
    simpa only [Cardinal.lift_natCast] using Cardinal.lift_le.{v, u}.mpr hQ
  have h3 : Cardinal.lift.{u, v} (A.comp Q).rank ≤ Cardinal.lift.{u, v} (n : Cardinal.{v}) := by
    simpa only [Cardinal.lift_natCast] using le_trans h1 h2
  exact Cardinal.lift_le.{u, v}.mp h3

/-- **Proposition 3 (`\label{pro:Baumeister}`), general finite-rank projection form**: for any
bounded linear operator $A : X \to Y$ between real Hilbert spaces and any $Q : X \to X$ with
$\mathrm{rank}(Q) \le n$,
$\sum_{i=0}^\infty \sigma_{n + i}(A)^2 \le \|A(I - Q)\|_{HS}^2$. -/
theorem tsum_singularValue_sq_tail_le_hilbertSchmidtNorm_sq_of_rank_le
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (A : X →L[ℝ] Y) {Q : X →L[ℝ] X} {n : ℕ} (hQ : Q.rank ≤ n) :
    ∑' i : ℕ, (A.singularValue (n + i) : ℝ) ^ 2 ≤
      (A.comp (ContinuousLinearMap.id ℝ X - Q)).hilbertSchmidtNorm ^ 2 := by
  set R : X →L[ℝ] Y := A.comp (ContinuousLinearMap.id ℝ X - Q)
  have hdecomp : A = A.comp Q + R := by
    ext x
    simp [R]
  have hAQ_zero : (A.comp Q).singularValue n = 0 :=
    ContinuousLinearMap.singularValue_eq_zero_of_rank_le (rank_comp_le_of_rank_le A hQ)
  have hterm : ∀ i : ℕ, (A.singularValue (n + i) : ℝ) ^ 2 ≤ (R.singularValue i : ℝ) ^ 2 := by
    intro i
    have hle : A.singularValue (n + i) ≤ R.singularValue i := by
      have hadd := (A.comp Q).singularValue_add_index_le R n i
      rw [← hdecomp, hAQ_zero, zero_add] at hadd
      exact hadd
    have hle_r : (A.singularValue (n + i) : ℝ) ≤ (R.singularValue i : ℝ) := by
      exact_mod_cast hle
    exact pow_le_pow_left₀ (NNReal.coe_nonneg _) hle_r 2
  rw [R.sq_hilbertSchmidtNorm_eq_tsum_singularValue_sq]
  by_cases hsumm : Summable fun i : ℕ ↦ (R.singularValue i : ℝ) ^ 2
  · have hsumm_lhs : Summable fun i : ℕ ↦ (A.singularValue (n + i) : ℝ) ^ 2 :=
      Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hterm hsumm
    exact hsumm_lhs.tsum_le_tsum hterm hsumm
  · have hnot_lhs : ¬ Summable fun i : ℕ ↦ (A.singularValue (n + i) : ℝ) ^ 2 := by
      intro hlhs
      obtain ⟨_, b, -⟩ := exists_hilbertBasis ℝ X
      have hlhs' : Summable fun i : ℕ ↦ (A.singularValue (i + n) : ℝ) ^ 2 := by
        simpa [Nat.add_comm] using hlhs
      have hsumm_all : Summable fun k : ℕ ↦ (A.singularValue k : ℝ) ^ 2 :=
        (summable_nat_add_iff n).1 hlhs'
      have hA_fin : A.hilbertSchmidtEnergy b ≠ ∞ :=
        (A.hilbertSchmidtEnergy_ne_top_iff_summable_singularValue_sq b).2 hsumm_all
      have hR_fin : R.hilbertSchmidtEnergy b ≠ ∞ := by
        have hle := A.hilbertSchmidtEnergy_comp_le_right (ContinuousLinearMap.id ℝ X - Q) b b
        exact ne_top_of_le_ne_top
          (ENNReal.mul_ne_top hA_fin (ENNReal.pow_ne_top eNorm_ne_top)) hle
      exact hsumm ((R.hilbertSchmidtEnergy_ne_top_iff_summable_singularValue_sq b).1 hR_fin)
    rw [tsum_eq_zero_of_not_summable hnot_lhs]
    exact tsum_nonneg fun _ ↦ sq_nonneg _

/-- **Proposition 3 (`\label{pro:Baumeister}`), orthogonal-projection form**: for any subspace
$V \le X$ with orthogonal projection and $\mathrm{rank}(V) \le n$,
$\sum_{i=0}^\infty \sigma_{n + i}(A)^2 \le \|A(I - P_V)\|_{HS}^2$. -/
theorem tsum_singularValue_sq_tail_le_hilbertSchmidtNorm_sq_of_starProjection
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (A : X →L[ℝ] Y) (V : Submodule ℝ X) [V.HasOrthogonalProjection] {n : ℕ}
    (hV : Module.rank ℝ V ≤ n) :
    ∑' i : ℕ, (A.singularValue (n + i) : ℝ) ^ 2 ≤
      (A.comp (ContinuousLinearMap.id ℝ X - V.starProjection)).hilbertSchmidtNorm ^ 2 := by
  have hrank : V.starProjection.rank ≤ n := by
    have hsub : LinearMap.range (V.starProjection : X →ₗ[ℝ] X) ≤ V := by
      rintro _ ⟨x, rfl⟩
      exact Submodule.starProjection_apply_mem V x
    exact (Submodule.rank_mono hsub).trans hV
  exact tsum_singularValue_sq_tail_le_hilbertSchmidtNorm_sq_of_rank_le A hrank

/-- **Proposition 3 (`\label{pro:Baumeister}`), Legendre-projection form**: for any bounded
operator $A : L^2(0, 1) \to Y$ and $n \in \mathbb{N}$,
$\sum_{i=0}^\infty \sigma_{n + i}(A)^2 \le \|A(I - Q_n)\|_{HS}^2$. -/
theorem tsum_singularValue_sq_tail_le_hilbertSchmidtNorm_sq
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (A : L2Unit →L[ℝ] Y) (n : ℕ) :
    ∑' i : ℕ, (A.singularValue (n + i) : ℝ) ^ 2 ≤
      (A.comp (ContinuousLinearMap.id ℝ L2Unit - Polynomial.legendreProjL n)).hilbertSchmidtNorm ^
        2 :=
  tsum_singularValue_sq_tail_le_hilbertSchmidtNorm_sq_of_rank_le A
    (Polynomial.rank_legendreProjL_le n)

/-- **Proposition 3 (`\label{pro:Baumeister}`), equality for top-$n$ singular projection**: for any
compact operator $A : X \to Y$ and $n \in \mathbb{N}$, there exists a finite-dimensional subspace
$V \le X$ of rank at most $n$ such that
$\sum_{i=0}^\infty \sigma_{n + i}(A)^2 = \|A(I - P_V)\|_{HS}^2$. -/
theorem exists_singularProj_tsum_singularValue_sq_tail_eq
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {A : X →L[ℝ] Y} (hAc : IsCompactOperator A) (n : ℕ) :
    ∃ (V : Submodule ℝ X) (_ : FiniteDimensional ℝ V), Module.rank ℝ V ≤ n ∧
      ∑' i : ℕ, (A.singularValue (n + i) : ℝ) ^ 2 =
        (A.comp (ContinuousLinearMap.id ℝ X - V.starProjection)).hilbertSchmidtNorm ^ 2 := by
  classical
  obtain ⟨ι, e, f, σ, _, he, hf, hσ_pos, htend, hsum, hσ_eq⟩ :=
    hAc.exists_orthonormal_hasSum_rankOne
  have hσ_bdd : BddAbove (Set.range σ) := htend.bddAbove_range_of_cofinite
  by_cases hzero : (A.singularValue n : ℝ) = 0
  · have hfin : {i : ι | 0 < σ i}.Finite := by
      have h := htend.countable_compl_preimage_ker
      rw [ker_nhds] at h
      have hcard_le : ∀ s : Finset ι, (∀ i ∈ s, 0 < σ i) → s.card ≤ n := by
        intro s hs
        by_contra! hgt
        obtain ⟨t, hts, ht⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hgt)
        have hpos_r := (TauCeti.lt_decreasingRearrangement_iff hσ_bdd le_rfl n).2
          ⟨t, ht, fun i hi ↦ hs i (hts hi)⟩
        rw [← hσ_eq n, hzero] at hpos_r
        exact lt_irrefl 0 hpos_r
      by_contra hinf
      obtain ⟨s, hs, hscard⟩ := Set.Infinite.exists_subset_card_eq hinf (n + 1)
      have := hcard_le s fun i hi ↦ hs hi
      omega
    have huniv : (Set.univ : Set ι) = {i : ι | 0 < σ i} := by
      ext i; simp [hσ_pos i]
    have hfin_univ : (Set.univ : Set ι).Finite := huniv ▸ hfin
    have hcard : hfin_univ.toFinset.card ≤ n := by
      by_contra! hgt
      obtain ⟨t, _, ht⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hgt)
      have hpos_r := (TauCeti.lt_decreasingRearrangement_iff hσ_bdd le_rfl n).2
        ⟨t, ht, fun i _ ↦ hσ_pos i⟩
      rw [← hσ_eq n, hzero] at hpos_r
      exact lt_irrefl 0 hpos_r
    let V : Submodule ℝ X := Submodule.span ℝ (hfin_univ.toFinset.image e : Set X)
    have hV_fin : FiniteDimensional ℝ V :=
      FiniteDimensional.span_of_finite ℝ ((hfin_univ.toFinset.image e : Finset X).finite_toSet)
    have hV_rank : Module.rank ℝ V ≤ n :=
      (rank_span_finset_le _).trans (by exact_mod_cast Finset.card_image_le.trans hcard)
    refine ⟨V, hV_fin, hV_rank, ?_⟩
    have hlhs : ∑' i : ℕ, (A.singularValue (n + i) : ℝ) ^ 2 = 0 := by
      have hterm0 : ∀ i : ℕ, (A.singularValue (n + i) : ℝ) ^ 2 = 0 := by
        intro i
        have hle : A.singularValue (n + i) ≤ A.singularValue n :=
          A.antitone_singularValue (Nat.le_add_right n i)
        have h0 : (A.singularValue (n + i) : ℝ) = 0 :=
          le_antisymm ((NNReal.coe_le_coe.2 hle).trans_eq hzero) (NNReal.coe_nonneg _)
        simp [h0]
      simp [hterm0]
    have hcomp_zero : A.comp (ContinuousLinearMap.id ℝ X - V.starProjection) = 0 := by
      ext x
      simp only [ContinuousLinearMap.comp_apply, sub_apply,
        ContinuousLinearMap.id_apply, zero_apply]
      have hx_orth : x - V.starProjection x ∈ Vᗮ := Submodule.sub_starProjection_mem_orthogonal x
      have hx_sum := hsum.map (ContinuousLinearMap.apply ℝ Y (x - V.starProjection x))
        (ContinuousLinearMap.apply ℝ Y (x - V.starProjection x)).continuous
      have hterm0 : ∀ i : ι,
          (ContinuousLinearMap.apply ℝ Y (x - V.starProjection x))
            (σ i • InnerProductSpace.rankOne ℝ (f i) (e i)) = 0 := by
        intro i
        have hei_mem : e i ∈ V :=
          Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem e
            (hfin_univ.mem_toFinset.2 (Set.mem_univ i))))
        have hei : ⟪e i, x - V.starProjection x⟫_ℝ = 0 :=
          (Submodule.mem_orthogonal _ _).1 hx_orth (e i) hei_mem
        simp only [ContinuousLinearMap.apply_apply, smul_apply,
          InnerProductSpace.rankOne_apply, hei, zero_smul, smul_zero]
      have hx0 : HasSum (fun _ : ι ↦ (0 : Y)) (A (x - V.starProjection x)) :=
        hx_sum.congr_fun fun i ↦ (hterm0 i).symm
      exact hx0.unique hasSum_zero
    rw [hlhs, hcomp_zero, ContinuousLinearMap.hilbertSchmidtNorm_zero]
    ring
  · set r : ℝ := (A.singularValue n : ℝ)
    have hr_pos : 0 < r := lt_of_le_of_ne (NNReal.coe_nonneg _) (Ne.symm hzero)
    have hfin_ge : {i : ι | r ≤ σ i}.Finite :=
      (htend (Iio_mem_nhds hr_pos)).subset fun _ hi ↦ not_lt.2 hi
    have hfin_gt : {i : ι | r < σ i}.Finite :=
      hfin_ge.subset fun _ (hi : r < σ _) ↦ le_of_lt hi
    have hgt_card : hfin_gt.toFinset.card ≤ n := by
      refine TauCeti.card_le_of_forall_decreasingRearrangement_lt hσ_bdd fun i hi ↦ ?_
      rw [← hσ_eq n]
      exact hfin_gt.mem_toFinset.1 hi
    have hge_card : n + 1 ≤ hfin_ge.toFinset.card := by
      by_contra! hlt
      have houtside : ∀ i ∉ hfin_ge.toFinset, σ i < r := fun i hi ↦
        lt_of_not_ge fun hge ↦ hi (hfin_ge.mem_toFinset.2 hge)
      have hset_fin : {i : ι | r / 2 < σ i}.Finite :=
        (htend (Iio_mem_nhds (half_pos hr_pos))).subset fun i (hi : r / 2 < σ i) ↦
          by simpa using le_of_lt hi
      let rem := hset_fin.toFinset \ hfin_ge.toFinset
      let thresh : ℝ := if hrem : rem.Nonempty then rem.sup' hrem σ else r / 2
      have hthresh_lt : thresh < r := by
        dsimp only [thresh]
        split_ifs with hrem
        · rw [Finset.sup'_lt_iff]
          intro i hi
          exact houtside i (Finset.mem_sdiff.1 hi).2
        · linarith
      have hall_le : ∀ i ∉ hfin_ge.toFinset, σ i ≤ thresh := by
        intro i hi
        by_cases hhalf : r / 2 < σ i
        · have hirem : i ∈ rem := Finset.mem_sdiff.2 ⟨hset_fin.mem_toFinset.2 hhalf, hi⟩
          have hrem : rem.Nonempty := ⟨i, hirem⟩
          simp only [thresh, hrem, ↓reduceDIte]
          exact Finset.le_sup' σ hirem
        · push Not at hhalf
          refine hhalf.trans ?_
          dsimp only [thresh]
          split_ifs with hrem
          · obtain ⟨j, hj⟩ := hrem
            exact (le_of_lt (hset_fin.mem_toFinset.1 (Finset.mem_sdiff.1 hj).1)).trans
              (Finset.le_sup' σ hj)
          · exact le_rfl
      have hthresh_nn : 0 ≤ thresh := by
        dsimp only [thresh]
        split_ifs with hrem
        · obtain ⟨j, hj⟩ := hrem
          exact (hσ_pos j).le.trans (Finset.le_sup' σ hj)
        · linarith
      have hle_r := TauCeti.decreasingRearrangement_le_of_card_le hthresh_nn
        (Nat.le_of_lt_succ hlt) hall_le
      rw [← hσ_eq n] at hle_r
      exact not_lt_of_ge hle_r hthresh_lt
    have hgt_sub_ge : hfin_gt.toFinset ⊆ hfin_ge.toFinset := fun i hi ↦
      hfin_ge.mem_toFinset.2 (le_of_lt (by simpa using hfin_gt.mem_toFinset.1 hi))
    have hdiff_card : n - hfin_gt.toFinset.card ≤ (hfin_ge.toFinset \ hfin_gt.toFinset).card := by
      rw [Finset.card_sdiff_of_subset hgt_sub_ge]
      omega
    obtain ⟨d, hd_sub, hd_card⟩ := Finset.exists_subset_card_eq hdiff_card
    let s : Finset ι := hfin_gt.toFinset ∪ d
    have hgt_sub : hfin_gt.toFinset ⊆ s := Finset.subset_union_left
    have hs_sub : s ⊆ hfin_ge.toFinset :=
      Finset.union_subset hgt_sub_ge (hd_sub.trans Finset.sdiff_subset)
    have hdisj_gd : Disjoint hfin_gt.toFinset d :=
      Finset.disjoint_left.2 fun i hi hid ↦ (Finset.mem_sdiff.1 (hd_sub hid)).2 hi
    have hs_card : s.card = n := by
      rw [Finset.card_union_of_disjoint hdisj_gd, hd_card]
      omega
    let V : Submodule ℝ X := Submodule.span ℝ (s.image e : Set X)
    have hV_fin : FiniteDimensional ℝ V :=
      FiniteDimensional.span_of_finite ℝ ((s.image e : Finset X).finite_toSet)
    have hV_rank : Module.rank ℝ V ≤ n :=
      (rank_span_finset_le _).trans (by exact_mod_cast Finset.card_image_le.trans hs_card.le)
    refine ⟨V, hV_fin, hV_rank, ?_⟩
    let R : X →L[ℝ] Y := A.comp (ContinuousLinearMap.id ℝ X - V.starProjection)
    have he_inj : Function.Injective e := fun i j hij ↦ by
      by_contra hne
      have h0 := he.inner_eq_zero hne
      rw [hij, real_inner_self_eq_norm_sq, he.norm_eq_one j, one_pow] at h0
      norm_num at h0
    have he_self : ∀ i : ι, ⟪e i, e i⟫_ℝ = 1 := fun i ↦ by
      rw [real_inner_self_eq_norm_sq, he.norm_eq_one i, one_pow]
    obtain ⟨w, b, he_sub, hb_val⟩ :=
      ((orthonormal_subtype_range he_inj).2 he).exists_hilbertBasis_extension
    have hR_apply : ∀ x : X,
        HasSum
          (fun i : ι ↦ if i ∈ s then (0 : Y) else σ i • InnerProductSpace.rankOne ℝ (f i) (e i) x)
          (R x) := by
      intro x
      have hx_sum := hsum.map (ContinuousLinearMap.apply ℝ Y (x - V.starProjection x))
        (ContinuousLinearMap.apply ℝ Y (x - V.starProjection x)).continuous
      refine hx_sum.congr_fun fun i ↦ ?_
      dsimp only [Function.comp_apply]
      split_ifs with his
      · have hei_V : e i ∈ V :=
          Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem e his))
        have hproj : ⟪e i, x - V.starProjection x⟫_ℝ = 0 :=
          (Submodule.mem_orthogonal _ _).1 (Submodule.sub_starProjection_mem_orthogonal x)
            (e i) hei_V
        simp only [ContinuousLinearMap.apply_apply, smul_apply,
          InnerProductSpace.rankOne_apply, hproj, zero_smul, smul_zero]
      · have hei_orth : e i ∈ Vᗮ := by
          rw [Submodule.mem_orthogonal]
          intro v hv
          refine Submodule.span_induction ?_ (by simp)
            (fun a c _ _ ha hc ↦ by rw [inner_add_left, ha, hc, add_zero])
            (fun c a _ ha ↦ by rw [inner_smul_left, RCLike.conj_to_real, ha, mul_zero]) hv
          intro y hy
          rw [Finset.mem_coe, Finset.mem_image] at hy
          rcases hy with ⟨j, hj, rfl⟩
          exact he.inner_eq_zero fun hji ↦ his (hji ▸ hj)
        have horth : ⟪e i, V.starProjection x⟫_ℝ = 0 := by
          rw [real_inner_comm]
          exact (Submodule.mem_orthogonal _ _).1 hei_orth (V.starProjection x)
            (Submodule.starProjection_apply_mem V x)
        have hproj : ⟪e i, x - V.starProjection x⟫_ℝ = ⟪e i, x⟫_ℝ := by
          rw [inner_sub_right, horth, sub_zero]
        simp only [ContinuousLinearMap.apply_apply, smul_apply, InnerProductSpace.rankOne_apply]
        rw [hproj]
        simp only [RCLike.ofReal_real_eq_id, id_eq]
    have hR_ortho : Pairwise fun u₁ u₂ : w ↦ ⟪R (b u₁), R (b u₂)⟫_ℝ = 0 := by
      intro u₁ u₂ hu
      by_cases hu1 : (u₁ : X) ∈ Set.range e
      · obtain ⟨i₁, hi1⟩ := hu1
        by_cases hs1 : i₁ ∈ s
        · have h0 : R (b u₁) = 0 := by
            refine (hR_apply (b u₁)).unique ?_
            refine hasSum_zero.congr_fun fun i ↦ ?_
            split_ifs with his
            · rfl
            · have hne : i ≠ i₁ := fun h ↦ his (h ▸ hs1)
              have horth : ⟪e i, b u₁⟫_ℝ = 0 := by
                rw [hb_val, ← hi1]
                exact he.inner_eq_zero hne
              simp [InnerProductSpace.rankOne_apply, horth]
          simp [h0]
        · have hval1 : R (b u₁) = σ i₁ • f i₁ := by
            refine (hR_apply (b u₁)).unique ?_
            convert hasSum_single i₁ (fun i hi ↦ ?_) using 1
            · rw [ite_eq_right_iff.2 fun h ↦ absurd h hs1, InnerProductSpace.rankOne_apply,
                hb_val, ← hi1, he_self i₁, one_smul]
            · split_ifs with his
              · rfl
              · have horth : ⟪e i, b u₁⟫_ℝ = 0 := by
                  rw [hb_val, ← hi1]
                  exact he.inner_eq_zero hi
                simp [InnerProductSpace.rankOne_apply, horth]
          by_cases hu2 : (u₂ : X) ∈ Set.range e
          · obtain ⟨i₂, hi2⟩ := hu2
            have hi12 : i₁ ≠ i₂ := fun h ↦ hu (Subtype.ext (by rw [← hi1, ← hi2, h]))
            by_cases hs2 : i₂ ∈ s
            · have h0 : R (b u₂) = 0 := by
                refine (hR_apply (b u₂)).unique ?_
                refine hasSum_zero.congr_fun fun i ↦ ?_
                split_ifs with his
                · rfl
                · have hne : i ≠ i₂ := fun h ↦ his (h ▸ hs2)
                  have horth : ⟪e i, b u₂⟫_ℝ = 0 := by
                    rw [hb_val, ← hi2]
                    exact he.inner_eq_zero hne
                  simp [InnerProductSpace.rankOne_apply, horth]
              simp [h0]
            · have hval2 : R (b u₂) = σ i₂ • f i₂ := by
                refine (hR_apply (b u₂)).unique ?_
                convert hasSum_single i₂ (fun i hi ↦ ?_) using 1
                · rw [ite_eq_right_iff.2 fun h ↦ absurd h hs2, InnerProductSpace.rankOne_apply,
                    hb_val, ← hi2, he_self i₂, one_smul]
                · split_ifs with his
                  · rfl
                  · have horth : ⟪e i, b u₂⟫_ℝ = 0 := by
                      rw [hb_val, ← hi2]
                      exact he.inner_eq_zero hi
                    simp [InnerProductSpace.rankOne_apply, horth]
              rw [hval1, hval2, inner_smul_left, inner_smul_right,
                hf.inner_eq_zero hi12, mul_zero, mul_zero]
          · have h0 : R (b u₂) = 0 := by
              refine (hR_apply (b u₂)).unique ?_
              refine hasSum_zero.congr_fun fun i ↦ ?_
              split_ifs with his
              · rfl
              · have hne_w : (⟨e i, he_sub ⟨i, rfl⟩⟩ : w) ≠ u₂ := fun h ↦
                  hu2 ⟨i, congrArg Subtype.val h⟩
                have horth : ⟪e i, b u₂⟫_ℝ = 0 := by
                  have hb_ortho := b.orthonormal.inner_eq_zero hne_w
                  simpa [hb_val] using hb_ortho
                simp [InnerProductSpace.rankOne_apply, horth]
            simp [h0]
      · have h0 : R (b u₁) = 0 := by
          refine (hR_apply (b u₁)).unique ?_
          refine hasSum_zero.congr_fun fun i ↦ ?_
          split_ifs with his
          · rfl
          · have hne_w : (⟨e i, he_sub ⟨i, rfl⟩⟩ : w) ≠ u₁ := fun h ↦
              hu1 ⟨i, congrArg Subtype.val h⟩
            have horth : ⟪e i, b u₁⟫_ℝ = 0 := by
              have hb_ortho := b.orthonormal.inner_eq_zero hne_w
              simpa [hb_val] using hb_ortho
            simp [InnerProductSpace.rankOne_apply, horth]
        simp [h0]
    have hR_sv : ∀ k : ℕ, (R.singularValue k : ℝ) = (A.singularValue (n + k) : ℝ) := by
      intro k
      rw [b.singularValue_eq_decreasingRearrangement hR_ortho k, hσ_eq (n + k)]
      have hnorm_u : ∀ u : w, ‖R (b u)‖ =
          if hu : (u : X) ∈ Set.range e then
            if Classical.choose hu ∈ s then 0 else σ (Classical.choose hu)
          else 0 := by
        intro u
        split_ifs with hu hs_mem
        · set i := Classical.choose hu
          have hi : e i = u := Classical.choose_spec hu
          have h0 : R (b u) = 0 := by
            refine (hR_apply (b u)).unique ?_
            refine hasSum_zero.congr_fun fun j ↦ ?_
            split_ifs with hjs
            · rfl
            · have horth : ⟪e j, b u⟫_ℝ = 0 := by
                rw [hb_val, ← hi]
                exact he.inner_eq_zero fun h ↦ hjs (h ▸ hs_mem)
              simp [InnerProductSpace.rankOne_apply, horth]
          simp [h0]
        · set i := Classical.choose hu
          have hi : e i = u := Classical.choose_spec hu
          have hval : R (b u) = σ i • f i := by
            refine (hR_apply (b u)).unique ?_
            convert hasSum_single i (fun j hj ↦ ?_) using 1
            · rw [ite_eq_right_iff.2 fun h ↦ absurd h hs_mem, InnerProductSpace.rankOne_apply,
                hb_val, ← hi, he_self i, one_smul]
            · split_ifs with hjs
              · rfl
              · have horth : ⟪e j, b u⟫_ℝ = 0 := by
                  rw [hb_val, ← hi]
                  exact he.inner_eq_zero hj
                simp [InnerProductSpace.rankOne_apply, horth]
          rw [hval, norm_smul, Real.norm_of_nonneg (hσ_pos i).le, hf.norm_eq_one, mul_one]
        · have h0 : R (b u) = 0 := by
            refine (hR_apply (b u)).unique ?_
            refine hasSum_zero.congr_fun fun j ↦ ?_
            split_ifs with hjs
            · rfl
            · have hne_w : (⟨e j, he_sub ⟨j, rfl⟩⟩ : w) ≠ u := fun h ↦
                hu ⟨j, congrArg Subtype.val h⟩
              have horth : ⟪e j, b u⟫_ℝ = 0 := by
                have hb_ortho := b.orthonormal.inner_eq_zero hne_w
                simpa [hb_val] using hb_ortho
              simp [InnerProductSpace.rankOne_apply, horth]
          simp [h0]
      have hR_bdd : BddAbove (Set.range fun u : w ↦ ‖R (b u)‖) := by
        obtain ⟨M, hM⟩ := hσ_bdd
        refine ⟨max 0 M, ?_⟩
        rintro _ ⟨u, rfl⟩
        dsimp only
        rw [hnorm_u u]
        split_ifs
        · exact le_max_left _ _
        · exact (hM ⟨_, rfl⟩).trans (le_max_right _ _)
        · exact le_max_left _ _
      refine le_antisymm ?_ ?_
      · refine le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_
        rcases lt_or_ge a 0 with ha0 | ha0
        · exact ha0.le.trans (TauCeti.decreasingRearrangement_nonneg _)
        obtain ⟨t, ht_card, ht⟩ := (TauCeti.lt_decreasingRearrangement_iff hR_bdd ha0 k).1 ha
        have ht_in : ∀ u ∈ t, ∃ i : ι, e i = u ∧ i ∉ s ∧ a < σ i := by
          intro u hu
          have hpos_u := ht u hu
          rw [hnorm_u u] at hpos_u
          split_ifs at hpos_u with heu hsi
          · linarith
          · exact ⟨Classical.choose heu, Classical.choose_spec heu, hsi, hpos_u⟩
          · linarith
        choose idx hidx_e hidx_s hidx_gt using fun u (hu : u ∈ t) ↦ ht_in u hu
        let t_ι : Finset ι := t.attach.image fun u ↦ idx u.1 u.2
        have hinj : Function.Injective fun u : {u // u ∈ t} ↦ idx u.1 u.2 := by
          intro u₁ u₂ h
          dsimp only at h
          apply Subtype.ext
          apply Subtype.ext
          rw [← hidx_e u₁.1 u₁.2, ← hidx_e u₂.1 u₂.2, h]
        have ht_ι_card : t_ι.card = k + 1 := by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_attach, ht_card]
        have hdisj : Disjoint s t_ι := by
          rw [Finset.disjoint_left]
          intro i his hit
          rcases Finset.mem_image.1 hit with ⟨u, _, rfl⟩
          exact hidx_s u.1 u.2 his
        have hunion_card : (s ∪ t_ι).card = n + k + 1 := by
          rw [Finset.card_union_of_disjoint hdisj, hs_card, ht_ι_card]
          ring
        refine TauCeti.le_decreasingRearrangement hσ_bdd hunion_card fun i hi ↦ ?_
        rcases Finset.mem_union.1 hi with his | hit
        · have hr_le_i : r ≤ σ i := hfin_ge.mem_toFinset.1 (hs_sub his)
          obtain ⟨u₀, hu₀⟩ := Finset.card_pos.1 (by omega : 0 < t.card)
          have hns₀ : idx u₀ hu₀ ∉ s := hidx_s u₀ hu₀
          have hnot_gt : idx u₀ hu₀ ∉ hfin_gt.toFinset := fun hmem ↦ hns₀ (hgt_sub hmem)
          have hle_r : σ (idx u₀ hu₀) ≤ r := by
            by_contra! hgt
            exact hnot_gt (hfin_gt.mem_toFinset.2 hgt)
          exact ((hidx_gt u₀ hu₀).le.trans hle_r).trans hr_le_i
        · rcases Finset.mem_image.1 hit with ⟨u, _, rfl⟩
          exact (hidx_gt u.1 u.2).le
      · refine le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_
        rcases lt_or_ge a 0 with ha0 | ha0
        · exact ha0.le.trans (TauCeti.decreasingRearrangement_nonneg _)
        obtain ⟨u_set, hu_card, hu⟩ :=
          (TauCeti.lt_decreasingRearrangement_iff hσ_bdd ha0 (n + k)).1 ha
        let rem_ι : Finset ι := u_set \ s
        have hrem_card : k + 1 ≤ rem_ι.card := by
          have hle := Finset.card_le_card_sdiff_add_card (s := u_set) (t := s)
          change k + 1 ≤ (u_set \ s).card
          omega
        obtain ⟨sub_ι, hsub_rem, hsub_card⟩ := Finset.exists_subset_card_eq hrem_card
        let t_w : Finset w := sub_ι.image fun i ↦ ⟨e i, he_sub ⟨i, rfl⟩⟩
        have hinj_w : Function.Injective fun i : ι ↦ (⟨e i, he_sub ⟨i, rfl⟩⟩ : w) := by
          intro i₁ i₂ h
          exact he_inj (congrArg Subtype.val h)
        have htw_card : t_w.card = k + 1 := by
          rw [Finset.card_image_of_injective _ hinj_w, hsub_card]
        refine TauCeti.le_decreasingRearrangement hR_bdd htw_card fun u huw ↦ ?_
        rcases Finset.mem_image.1 huw with ⟨i, hi_sub, rfl⟩
        have hi_rem := hsub_rem hi_sub
        have hi_u := (Finset.mem_sdiff.1 hi_rem).1
        have hi_ns := (Finset.mem_sdiff.1 hi_rem).2
        have hheu : ((⟨e i, he_sub ⟨i, rfl⟩⟩ : w) : X) ∈ Set.range e := ⟨i, rfl⟩
        have hchoose_eq : Classical.choose hheu = i := he_inj (Classical.choose_spec hheu)
        rw [hnorm_u]
        split_ifs with hmem
        · exact absurd (hchoose_eq ▸ hmem) hi_ns
        · rw [hchoose_eq]
          exact (hu i hi_u).le
    rw [R.sq_hilbertSchmidtNorm_eq_tsum_singularValue_sq]
    exact tsum_congr fun k ↦ by rw [hR_sv k]

end BaumeisterProjectionBound

section TailToPointwiseDecay

/-- **Lemma 4 (`\label{lem:sj-kappa}`)**: if $s : \mathbb{N} \to \mathbb{R}$ is antitone,
nonnegative, and square-summable with $\sum_{i=0}^\infty s(n + i)^2 \le C_1 n^{-2\kappa}$ for all
$n \ge 1$ ($\kappa > 0$), then there exists $C_2 > 0$ such that
$s(i)^2 \le C_2 i^{-(1 + 2\kappa)}$ for all $i \ge 1$. -/
theorem rpow_mul_sq_le_of_tsum_tail_le {s : ℕ → ℝ} (hs_anti : Antitone s)
    (hs_nonneg : ∀ i : ℕ, 0 ≤ s i) (hs_sum : Summable fun i : ℕ ↦ s i ^ 2)
    {κ C₁ : ℝ} (hκ : 0 < κ) (hC₁ : 0 ≤ C₁)
    (htail : ∀ n : ℕ, 1 ≤ n → ∑' i : ℕ, s (n + i) ^ 2 ≤ C₁ * (n : ℝ) ^ (-2 * κ)) :
    ∃ C₂ > 0, ∀ i : ℕ, 1 ≤ i → s i ^ 2 ≤ C₂ * (i : ℝ) ^ (-(1 + 2 * κ)) := by
  have hbase_pos : 0 < max (C₁ + 1) (s 1 ^ 2 + 1) := by positivity
  have hexp_pos : 0 < 1 + 2 * κ := by linarith
  refine ⟨max (C₁ + 1) (s 1 ^ 2 + 1) * (3 : ℝ) ^ (1 + 2 * κ), by positivity, ?_⟩
  intro i hi
  rcases eq_or_lt_of_le hi with rfl | hi2
  · simp only [Nat.cast_one, Real.one_rpow, mul_one]
    have h1 : s 1 ^ 2 ≤ max (C₁ + 1) (s 1 ^ 2 + 1) := le_trans (by linarith) (le_max_right _ _)
    have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ (1 + 2 * κ) := Real.one_le_rpow (by norm_num) hexp_pos.le
    calc s 1 ^ 2 ≤ max (C₁ + 1) (s 1 ^ 2 + 1) * 1 := by linarith
      _ ≤ max (C₁ + 1) (s 1 ^ 2 + 1) * (3 : ℝ) ^ (1 + 2 * κ) :=
          mul_le_mul_of_nonneg_left h3 hbase_pos.le
  · set n : ℕ := i / 2
    have hn1 : 1 ≤ n := by dsimp only [n]; omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
    have hi_le_3n : (i : ℝ) ≤ 3 * (n : ℝ) := by
      have : i ≤ 3 * n := by dsimp only [n]; omega
      exact_mod_cast this
    have hsum_n : Summable fun k : ℕ ↦ s (n + k) ^ 2 :=
      hs_sum.comp_injective (add_right_injective n)
    have hnsq : (n : ℝ) * s i ^ 2 ≤ C₁ * (n : ℝ) ^ (-2 * κ) := by
      have hterm : ∀ k ∈ Finset.range n, s i ^ 2 ≤ s (n + k) ^ 2 := by
        intro k hk
        have hk_lt : k < n := Finset.mem_range.1 hk
        have hnk_le : n + k ≤ i := by dsimp only [n]; omega
        exact pow_le_pow_left₀ (hs_nonneg i) (hs_anti hnk_le) 2
      calc (n : ℝ) * s i ^ 2 = ∑ _k ∈ Finset.range n, s i ^ 2 := by simp
        _ ≤ ∑ k ∈ Finset.range n, s (n + k) ^ 2 := Finset.sum_le_sum hterm
        _ ≤ ∑' k : ℕ, s (n + k) ^ 2 := hsum_n.sum_le_tsum (Finset.range n) fun _ _ ↦ sq_nonneg _
        _ ≤ C₁ * (n : ℝ) ^ (-2 * κ) := htail n hn1
    have hsi_n : s i ^ 2 ≤ C₁ * (n : ℝ) ^ (-(1 + 2 * κ)) := by
      have hdiv : s i ^ 2 ≤ C₁ * (n : ℝ) ^ (-2 * κ) / (n : ℝ) :=
        (le_div_iff₀' hn_pos).2 hnsq
      refine hdiv.trans_eq ?_
      rw [div_eq_mul_inv, mul_assoc, ← Real.rpow_neg_one (n : ℝ),
        ← Real.rpow_add hn_pos]
      congr 2; ring
    have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.2 (by omega)
    have hrpow_comp :
        (n : ℝ) ^ (-(1 + 2 * κ)) ≤ (3 : ℝ) ^ (1 + 2 * κ) * (i : ℝ) ^ (-(1 + 2 * κ)) := by
      have hpos_pow : (i : ℝ) ^ (1 + 2 * κ) ≤ (3 : ℝ) ^ (1 + 2 * κ) * (n : ℝ) ^ (1 + 2 * κ) := by
        calc (i : ℝ) ^ (1 + 2 * κ) ≤ (3 * (n : ℝ)) ^ (1 + 2 * κ) :=
              Real.rpow_le_rpow hi_pos.le hi_le_3n hexp_pos.le
          _ = (3 : ℝ) ^ (1 + 2 * κ) * (n : ℝ) ^ (1 + 2 * κ) :=
              Real.mul_rpow (by norm_num) hn_pos.le
      set a : ℝ := (n : ℝ) ^ (1 + 2 * κ)
      set b : ℝ := (i : ℝ) ^ (1 + 2 * κ)
      have ha_pos : 0 < a := Real.rpow_pos_of_pos hn_pos _
      have hb_pos : 0 < b := Real.rpow_pos_of_pos hi_pos _
      have hab_pos : 0 < a * b := mul_pos ha_pos hb_pos
      rw [Real.rpow_neg hn_pos.le, Real.rpow_neg hi_pos.le]
      refine le_of_mul_le_mul_right ?_ hab_pos
      calc a⁻¹ * (a * b) = b := by field_simp [ha_pos.ne', hb_pos.ne']
        _ ≤ (3 : ℝ) ^ (1 + 2 * κ) * a := hpos_pow
        _ = ((3 : ℝ) ^ (1 + 2 * κ) * b⁻¹) * (a * b) := by field_simp [ha_pos.ne', hb_pos.ne']
    calc s i ^ 2 ≤ C₁ * (n : ℝ) ^ (-(1 + 2 * κ)) := hsi_n
      _ ≤ C₁ * ((3 : ℝ) ^ (1 + 2 * κ) * (i : ℝ) ^ (-(1 + 2 * κ))) :=
          mul_le_mul_of_nonneg_left hrpow_comp hC₁
      _ = (C₁ * (3 : ℝ) ^ (1 + 2 * κ)) * (i : ℝ) ^ (-(1 + 2 * κ)) := by ring
      _ ≤ (max (C₁ + 1) (s 1 ^ 2 + 1) * (3 : ℝ) ^ (1 + 2 * κ)) * (i : ℝ) ^ (-(1 + 2 * κ)) := by
          gcongr
          exact le_trans (by linarith) (le_max_left _ _)

end TailToPointwiseDecay

section NormalizedMonomialsAndMoments

private abbrev unitMeasure : Measure ℝ :=
  MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)

private lemma intervalIntegral_eq_unit (f : ℝ → ℝ) :
    ∫ t in (0 : ℝ)..1, f t = ∫ t, f t ∂unitMeasure := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

private lemma inner_l2Unit_eq_integral (x y : L2Unit) :
    ⟪x, y⟫_ℝ = ∫ t in (0 : ℝ)..1, x t * y t := by
  rw [L2.inner_def, intervalIntegral_eq_unit]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

/-- The $L^2(0, 1)$-normalized monomial $h_i(s) = \sqrt{2i + 1}\, s^i$ ($i \in \mathbb{N}$). -/
def monomialNormalizedLp (i : ℕ) : L2Unit :=
  (Polynomial.memLp_of_continuousOn_Icc
    ((continuous_const.mul (continuous_pow i) :
      Continuous fun s : ℝ ↦ Real.sqrt (2 * (i : ℝ) + 1) * s ^ i).continuousOn)).toLp
    (fun s : ℝ ↦ Real.sqrt (2 * (i : ℝ) + 1) * s ^ i)

/-- Almost-everywhere evaluation of `monomialNormalizedLp i` on $(0, 1)$. -/
theorem monomialNormalizedLp_coeFn_ae (i : ℕ) :
    ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1),
      monomialNormalizedLp i s = Real.sqrt (2 * (i : ℝ) + 1) * s ^ i :=
  (Polynomial.memLp_of_continuousOn_Icc
    ((continuous_const.mul (continuous_pow i) :
      Continuous fun s : ℝ ↦ Real.sqrt (2 * (i : ℝ) + 1) * s ^ i).continuousOn)).coeFn_toLp

/-- Unit $L^2(0, 1)$ norm $\|h_i\|_{L^2(0, 1)} = 1$. -/
@[simp]
theorem norm_monomialNormalizedLp (i : ℕ) : ‖monomialNormalizedLp i‖ = 1 := by
  have hsq : ‖monomialNormalizedLp i‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_l2Unit_eq_integral, intervalIntegral_eq_unit]
    have hae : (fun s : ℝ ↦ monomialNormalizedLp i s * monomialNormalizedLp i s) =ᵐ[unitMeasure]
        fun s : ℝ ↦ (2 * (i : ℝ) + 1) * s ^ (2 * i) := by
      filter_upwards [monomialNormalizedLp_coeFn_ae i] with s hs
      rw [hs]
      have hpos : (0 : ℝ) ≤ 2 * (i : ℝ) + 1 := by positivity
      calc (Real.sqrt (2 * (i : ℝ) + 1) * s ^ i) * (Real.sqrt (2 * (i : ℝ) + 1) * s ^ i)
          = (Real.sqrt (2 * (i : ℝ) + 1) * Real.sqrt (2 * (i : ℝ) + 1)) * (s ^ i * s ^ i) := by
            ring
        _ = (2 * (i : ℝ) + 1) * s ^ (2 * i) := by
            rw [Real.mul_self_sqrt hpos, ← pow_add]
            congr 1
            ring
    rw [integral_congr_ae hae, ← intervalIntegral_eq_unit,
      intervalIntegral.integral_const_mul, integral_pow, one_pow, zero_pow (by omega), sub_zero]
    have hden : ((2 * i : ℕ) : ℝ) + 1 = 2 * (i : ℝ) + 1 := by push_cast; ring
    have hne : 2 * (i : ℝ) + 1 ≠ 0 := by positivity
    rw [hden]
    field_simp [hne]
  nlinarith [norm_nonneg (monomialNormalizedLp i)]

/-- For $i < n$, the normalized monomial $h_i$ lies in `Polynomial.legendreSubspace n`. -/
theorem monomialNormalizedLp_mem_legendreSubspace {i n : ℕ} (hin : i < n) :
    monomialNormalizedLp i ∈ Polynomial.legendreSubspace n := by
  let p : ℝ[X] := Polynomial.C (Real.sqrt (2 * (i : ℝ) + 1)) * Polynomial.X ^ i
  have hp_deg : p.natDegree < n := by
    refine lt_of_le_of_lt ((Polynomial.natDegree_C_mul_le _ _).trans ?_) hin
    simp
  have heq : monomialNormalizedLp i = (Polynomial.memLp_poly_eval p).toLp (fun x ↦ p.eval x) := by
    apply Lp.ext
    filter_upwards [monomialNormalizedLp_coeFn_ae i, (Polynomial.memLp_poly_eval p).coeFn_toLp]
      with x hx1 hx2
    rw [hx1, hx2]
    simp [p, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [heq]
  exact Polynomial.mem_legendreSubspace_of_natDegree_lt hp_deg

/-- **Lemma 5 (`\label{lem:ji}`)**: for every coordinate $m \in \mathbb{N}$ (corresponding to
1-indexed $i = m + 1 \ge 1$) and every $j \ge 1$ (corresponding to $j' = j + 1 \ge 2$),
$[B^{(H)} J \varphi_j]_m = -\frac{1}{(m + 1)\sqrt{2(m + 1) + 1}}
\langle h_{m + 1}, \varphi_j \rangle$. -/
theorem inner_hausdorff_comp_integrationOp_legendre_eq (m j : ℕ) (hj : 1 ≤ j) :
    (hausdorffMomentOp.comp integrationOp) (Polynomial.shiftedLegendreLp j) m =
      -(1 / (((m + 1 : ℕ) : ℝ) * Real.sqrt (2 * ((m + 1 : ℕ) : ℝ) + 1))) *
        ⟪monomialNormalizedLp (m + 1), Polynomial.shiftedLegendreLp j⟫_ℝ := by
  rw [hausdorffMomentOp_comp_integrationOp_apply]
  have hint_phi : IntervalIntegrable (fun t : ℝ ↦ Polynomial.shiftedLegendreLp j t)
      MeasureTheory.volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    exact (Lp.memLp (Polynomial.shiftedLegendreLp j)).integrable one_le_two
  have hint_pow : IntervalIntegrable (fun t : ℝ ↦ t ^ (m + 1) * Polynomial.shiftedLegendreLp j t)
      MeasureTheory.volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    have hpow_cont : Continuous fun t : ℝ ↦ t ^ (m + 1) := continuous_pow (m + 1)
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hpow_cont.continuousOn
    refine ((Lp.memLp (Polynomial.shiftedLegendreLp j)).integrable one_le_two).bdd_mul (c := C)
      hpow_cont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hC t (Ioo_subset_Icc_self ht)
  have horth0 : ∫ t in (0 : ℝ)..1, Polynomial.shiftedLegendreLp j t = 0 := by
    have h0 : ⟪Polynomial.shiftedLegendreLp 0, Polynomial.shiftedLegendreLp j⟫_ℝ = 0 := by
      rw [Polynomial.inner_shiftedLegendreLp]
      simp [show (0 : ℕ) ≠ j by omega]
    rw [inner_l2Unit_eq_integral, intervalIntegral_eq_unit] at h0
    have hae : (fun t : ℝ ↦ Polynomial.shiftedLegendreLp 0 t * Polynomial.shiftedLegendreLp j t) =ᵐ[
        unitMeasure] fun t : ℝ ↦ Polynomial.shiftedLegendreLp j t := by
      filter_upwards [Polynomial.shiftedLegendreLp_apply_ae 0] with t ht
      rw [ht, Polynomial.shiftedLegendreOrthonormal_zero, one_mul]
    rw [integral_congr_ae hae, ← intervalIntegral_eq_unit] at h0
    exact h0
  have hsub_int : ∫ t in (0 : ℝ)..1, (1 - t ^ (m + 1)) * Polynomial.shiftedLegendreLp j t =
      -(∫ t in (0 : ℝ)..1, t ^ (m + 1) * Polynomial.shiftedLegendreLp j t) := by
    have hfun : (fun t : ℝ ↦ (1 - t ^ (m + 1)) * Polynomial.shiftedLegendreLp j t) =
        fun t : ℝ ↦ Polynomial.shiftedLegendreLp j t -
          t ^ (m + 1) * Polynomial.shiftedLegendreLp j t := by
      ext t; ring
    rw [hfun, intervalIntegral.integral_sub hint_phi hint_pow, horth0, zero_sub]
  have hinner_h : ⟪monomialNormalizedLp (m + 1), Polynomial.shiftedLegendreLp j⟫_ℝ =
      Real.sqrt (2 * ((m + 1 : ℕ) : ℝ) + 1) *
        ∫ t in (0 : ℝ)..1, t ^ (m + 1) * Polynomial.shiftedLegendreLp j t := by
    rw [inner_l2Unit_eq_integral, intervalIntegral_eq_unit]
    have hae : (fun t : ℝ ↦ monomialNormalizedLp (m + 1) t * Polynomial.shiftedLegendreLp j t) =ᵐ[
        unitMeasure] fun t : ℝ ↦ Real.sqrt (2 * ((m + 1 : ℕ) : ℝ) + 1) *
          (t ^ (m + 1) * Polynomial.shiftedLegendreLp j t) := by
      filter_upwards [monomialNormalizedLp_coeFn_ae (m + 1)] with t ht
      rw [ht]; ring
    rw [integral_congr_ae hae, integral_const_mul, ← intervalIntegral_eq_unit]
  rw [hsub_int, hinner_h]
  have hsqrt_ne : Real.sqrt (2 * ((m + 1 : ℕ) : ℝ) + 1) ≠ 0 :=
    (Real.sqrt_pos.2 (by positivity)).ne'
  have hm_cast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  have hm_ne : (m : ℝ) + 1 ≠ 0 := by positivity
  rw [hm_cast]
  field_simp [hsqrt_ne, hm_ne]

end NormalizedMonomialsAndMoments

section HilbertSchmidtRemainderBound

private lemma norm_sub_legendreProjL_sq_eq_tsum (n : ℕ) (x : L2Unit) :
    ‖(ContinuousLinearMap.id ℝ L2Unit - Polynomial.legendreProjL n) x‖ ^ 2 =
      ∑' k : ℕ, ⟪Polynomial.shiftedLegendreLp (n + k), x⟫_ℝ ^ 2 := by
  have hpy := (Polynomial.legendreSubspace n).norm_sq_eq_add_norm_sq_starProjection x
  rw [Submodule.starProjection_orthogonal_val, ← Polynomial.legendreProjL_def] at hpy
  have hproj : ‖Polynomial.legendreProjL n x‖ ^ 2 =
      ∑ m ∈ Finset.range n, ⟪Polynomial.shiftedLegendreLp m, x⟫_ℝ ^ 2 := by
    rw [Polynomial.legendreProjL_apply_eq_sum, ← real_inner_self_eq_norm_sq,
      Polynomial.shiftedLegendreHilbertBasis.orthonormal.inner_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [conj_trivial, Polynomial.shiftedLegendreHilbertBasis_apply, sq]
  have hparseval : (∑ m ∈ Finset.range n, ⟪Polynomial.shiftedLegendreLp m, x⟫_ℝ ^ 2) +
      ∑' k : ℕ, ⟪Polynomial.shiftedLegendreLp (n + k), x⟫_ℝ ^ 2 = ‖x‖ ^ 2 := by
    have h1 := (Polynomial.hasSum_sq_inner_shiftedLegendreLp x).summable.sum_add_tsum_nat_add n
    rw [(Polynomial.hasSum_sq_inner_shiftedLegendreLp x).tsum_eq] at h1
    simpa [Nat.add_comm] using h1
  have hsub_eq : (ContinuousLinearMap.id ℝ L2Unit - Polynomial.legendreProjL n) x =
      x - Polynomial.legendreProjL n x := rfl
  rw [hsub_eq]
  linarith

private lemma norm_sub_legendreProjL_sq_le (n : ℕ) (x : L2Unit) :
    ‖(ContinuousLinearMap.id ℝ L2Unit - Polynomial.legendreProjL n) x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have hpy := (Polynomial.legendreSubspace n).norm_sq_eq_add_norm_sq_starProjection x
  rw [Submodule.starProjection_orthogonal_val, ← Polynomial.legendreProjL_def] at hpy
  have hsub_eq : (ContinuousLinearMap.id ℝ L2Unit - Polynomial.legendreProjL n) x =
      x - Polynomial.legendreProjL n x := rfl
  rw [hsub_eq]
  linarith [sq_nonneg ‖Polynomial.legendreProjL n x‖]

/-- **Telescoping tail bound**: for every $n \ge 1$,
$\sum_{i=0}^\infty \frac{1}{(n + i)^2 (2(n + i) + 1)} \le \frac{1}{2 n^2}$. -/
theorem tsum_inv_sq_mul_two_mul_add_one_le {n : ℕ} (hn : 1 ≤ n) :
    ∑' i : ℕ, (1 / (((n + i : ℕ) : ℝ) ^ 2 * (2 * ((n + i : ℕ) : ℝ) + 1))) ≤
      1 / (2 * (n : ℝ) ^ 2) := by
  refine Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity) fun N ↦ ?_
  have hterm : ∀ i : ℕ,
      1 / (((n + i : ℕ) : ℝ) ^ 2 * (2 * ((n + i : ℕ) : ℝ) + 1)) ≤
        (1 / 2 : ℝ) * (1 / ((n + i : ℕ) : ℝ) ^ 2 - 1 / ((n + i + 1 : ℕ) : ℝ) ^ 2) := by
    intro i
    set x : ℝ := ((n + i : ℕ) : ℝ)
    have hx1 : (1 : ℝ) ≤ x := by
      have : 1 ≤ n + i := by omega
      change (1 : ℝ) ≤ ((n + i : ℕ) : ℝ)
      exact_mod_cast this
    have hx_pos : 0 < x := by linarith
    have hx1_pos : 0 < x + 1 := by linarith
    have h2x1_pos : 0 < 2 * x + 1 := by linarith
    have hcast : ((n + i + 1 : ℕ) : ℝ) = x + 1 := by dsimp only [x]; push_cast; ring
    rw [hcast]
    have hrhs : (1 / 2 : ℝ) * (1 / x ^ 2 - 1 / (x + 1) ^ 2) =
        (2 * x + 1) / (2 * x ^ 2 * (x + 1) ^ 2) := by
      field_simp [hx_pos.ne', hx1_pos.ne']
      ring
    rw [hrhs, div_le_div_iff₀ (by positivity) (by positivity)]
    have hid : (2 * x + 1) * (x ^ 2 * (2 * x + 1)) - 1 * (2 * x ^ 2 * (x + 1) ^ 2) =
        x ^ 2 * (2 * x ^ 2 - 1) := by ring
    have h4 : 0 ≤ x ^ 2 * (2 * x ^ 2 - 1) := mul_nonneg (sq_nonneg x) (by nlinarith)
    linarith
  calc ∑ i ∈ Finset.range N, 1 / (((n + i : ℕ) : ℝ) ^ 2 * (2 * ((n + i : ℕ) : ℝ) + 1))
      ≤ ∑ i ∈ Finset.range N,
          (1 / 2 : ℝ) * (1 / ((n + i : ℕ) : ℝ) ^ 2 - 1 / ((n + i + 1 : ℕ) : ℝ) ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (1 / 2 : ℝ) *
          ∑ i ∈ Finset.range N, (1 / ((n + i : ℕ) : ℝ) ^ 2 - 1 / ((n + i + 1 : ℕ) : ℝ) ^ 2) :=
        (Finset.mul_sum _ _ _).symm
    _ = (1 / 2 : ℝ) * (1 / ((n + 0 : ℕ) : ℝ) ^ 2 - 1 / ((n + N : ℕ) : ℝ) ^ 2) := by
        congr 1
        exact Finset.sum_range_sub' (fun k : ℕ ↦ 1 / ((n + k : ℕ) : ℝ) ^ 2) N
    _ ≤ (1 / 2 : ℝ) * (1 / (n : ℝ) ^ 2) := by
        simp only [add_zero]
        gcongr
        exact sub_le_self _ (by positivity)
    _ = 1 / (2 * (n : ℝ) ^ 2) := by ring

private lemma tsum_ennreal_eq_tsum_nat_add (g : ℕ → ℝ≥0∞) (n : ℕ)
    (h0 : ∀ j < n, g j = 0) : (∑' j : ℕ, g j) = ∑' k : ℕ, g (n + k) := by
  have hN : Tendsto (fun k : ℕ ↦ n + k) atTop atTop :=
    Filter.tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun k hk ↦ by omega⟩
  rw [ENNReal.tsum_eq_iSup_nat' hN, ENNReal.tsum_eq_iSup_nat]
  refine iSup_congr fun k ↦ ?_
  rw [Finset.sum_range_add, Finset.sum_eq_zero fun j hj ↦ h0 j (Finset.mem_range.1 hj),
    zero_add]

/-- **Legendre Hilbert–Schmidt remainder expansion (`\label{eq:HS-expand}`, `\label{eq:hope}`)**:
for every $n \ge 1$,
$\|(B^{(H)} \circ J)(I - Q_n)\|_{HS}^2 =
  \sum_{i=0}^\infty \frac{1}{(n + i)^2 (2(n + i) + 1)} \|(I - Q_n) h_{n + i}\|_{L^2(0, 1)}^2$. -/
theorem hilbertSchmidtNorm_sq_comp_sub_legendreProjOp {n : ℕ} (hn : 1 ≤ n) :
    ((hausdorffMomentOp.comp integrationOp).comp
      (ContinuousLinearMap.id ℝ L2Unit - Polynomial.legendreProjL n)).hilbertSchmidtNorm ^ 2 =
      ∑' i : ℕ, (1 / (((n + i : ℕ) : ℝ) ^ 2 * (2 * ((n + i : ℕ) : ℝ) + 1))) *
        ‖(ContinuousLinearMap.id ℝ L2Unit - Polynomial.legendreProjL n)
          (monomialNormalizedLp (n + i))‖ ^ 2 := by
  let A : L2Unit →L[ℝ] SeqL2 := hausdorffMomentOp.comp integrationOp
  let P : L2Unit →L[ℝ] L2Unit := ContinuousLinearMap.id ℝ L2Unit - Polynomial.legendreProjL n
  let T : L2Unit →L[ℝ] SeqL2 := A.comp P
  let b : HilbertBasis ℕ ℝ L2Unit := Polynomial.shiftedLegendreHilbertBasis
  let c : HilbertBasis ℕ ℝ SeqL2 := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ SeqL2)
  have hc_inner : ∀ (m : ℕ) (y : SeqL2), ⟪c m, y⟫_ℝ = y m := fun m y ↦ by
    simpa [c] using (c.repr_apply_apply y m).symm
  have hP_lt : ∀ j < n, P (b j) = 0 := by
    intro j hj
    have hmem : Polynomial.shiftedLegendreLp j ∈ Polynomial.legendreSubspace n :=
      Polynomial.shiftedLegendreLp_mem_legendreSubspace hj
    simp [P, b, Polynomial.legendreProjL_eq_self_of_mem hmem, sub_self]
  have hP_ge : ∀ k : ℕ, P (b (n + k)) = Polynomial.shiftedLegendreLp (n + k) := by
    intro k
    have hproj : Polynomial.legendreProjL n (Polynomial.shiftedLegendreLp (n + k)) = 0 := by
      rw [Polynomial.legendreProjL_apply_eq_sum]
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hr_lt : r < n := Finset.mem_range.1 hr
      have horth :
          ⟪Polynomial.shiftedLegendreLp r, Polynomial.shiftedLegendreLp (n + k)⟫_ℝ = 0 := by
        rw [Polynomial.inner_shiftedLegendreLp]
        simp [show r ≠ n + k by omega]
      rw [Polynomial.shiftedLegendreHilbertBasis_apply, horth, zero_smul]
    simp [P, b, hproj]
  rw [show ((hausdorffMomentOp.comp integrationOp).comp
      (ContinuousLinearMap.id ℝ L2Unit - Polynomial.legendreProjL n)) = T from rfl,
    T.sq_hilbertSchmidtNorm b, T.hilbertSchmidtEnergy_eq_tsum_tsum b c]
  have hsplit_j : (∑' j : ℕ, ∑' m : ℕ, ‖⟪c m, T (b j)⟫_ℝ‖ₑ ^ 2) =
      ∑' k : ℕ, ∑' m : ℕ, ‖⟪c m, T (b (n + k))⟫_ℝ‖ₑ ^ 2 := by
    refine tsum_ennreal_eq_tsum_nat_add
      (fun j : ℕ ↦ ∑' m : ℕ, ‖⟪c m, T (b j)⟫_ℝ‖ₑ ^ 2) n fun j hj ↦ ?_
    have hj0 : T (b j) = 0 := by simp [T, hP_lt j hj]
    simp [hj0]
  rw [hsplit_j, tsum_comm]
  have hinner_m : ∀ m : ℕ,
      (∑' k : ℕ, ‖⟪c m, T (b (n + k))⟫_ℝ‖ₑ ^ 2) =
        ENNReal.ofReal ((1 / (((m + 1 : ℕ) : ℝ) ^ 2 * (2 * ((m + 1 : ℕ) : ℝ) + 1))) *
          ‖P (monomialNormalizedLp (m + 1))‖ ^ 2) := by
    intro m
    set w : ℝ := 1 / (((m + 1 : ℕ) : ℝ) ^ 2 * (2 * ((m + 1 : ℕ) : ℝ) + 1))
    have hw_nn : 0 ≤ w := by positivity
    have hterm_k : ∀ k : ℕ, ‖⟪c m, T (b (n + k))⟫_ℝ‖ₑ ^ 2 =
        ENNReal.ofReal (w * ⟪monomialNormalizedLp (m + 1),
          Polynomial.shiftedLegendreLp (n + k)⟫_ℝ ^ 2) := by
      intro k
      have hcoord : ⟪c m, T (b (n + k))⟫_ℝ =
          -(1 / (((m + 1 : ℕ) : ℝ) * Real.sqrt (2 * ((m + 1 : ℕ) : ℝ) + 1))) *
            ⟪monomialNormalizedLp (m + 1), Polynomial.shiftedLegendreLp (n + k)⟫_ℝ := by
        rw [hc_inner]
        change A (P (b (n + k))) m = _
        rw [hP_ge k]
        exact inner_hausdorff_comp_integrationOp_legendre_eq m (n + k) (by omega)
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs, hcoord]
      congr 1
      have hpos : (0 : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ) + 1 := by positivity
      calc (-(1 / (((m + 1 : ℕ) : ℝ) * Real.sqrt (2 * ((m + 1 : ℕ) : ℝ) + 1))) *
              ⟪monomialNormalizedLp (m + 1), Polynomial.shiftedLegendreLp (n + k)⟫_ℝ) ^ 2
          = (1 / (((m + 1 : ℕ) : ℝ) ^ 2 *
              (Real.sqrt (2 * ((m + 1 : ℕ) : ℝ) + 1) * Real.sqrt (2 * ((m + 1 : ℕ) : ℝ) + 1)))) *
              ⟪monomialNormalizedLp (m + 1), Polynomial.shiftedLegendreLp (n + k)⟫_ℝ ^ 2 := by
            ring
        _ = w * ⟪monomialNormalizedLp (m + 1), Polynomial.shiftedLegendreLp (n + k)⟫_ℝ ^ 2 := by
            rw [Real.mul_self_sqrt hpos]
    simp_rw [hterm_k]
    have hsumm_all := (Polynomial.hasSum_sq_inner_shiftedLegendreLp
      (monomialNormalizedLp (m + 1))).summable
    have hsumm_tail : Summable fun k : ℕ ↦
        ⟪monomialNormalizedLp (m + 1), Polynomial.shiftedLegendreLp (n + k)⟫_ℝ ^ 2 := by
      have hshift : Summable fun k : ℕ ↦
          ⟪Polynomial.shiftedLegendreLp (n + k), monomialNormalizedLp (m + 1)⟫_ℝ ^ 2 :=
        hsumm_all.comp_injective (add_right_injective n)
      refine hshift.congr fun k ↦ ?_
      rw [real_inner_comm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (hsumm_tail.mul_left w),
      tsum_mul_left]
    congr 2
    have hcomm_sum : ∑' k : ℕ, ⟪monomialNormalizedLp (m + 1),
        Polynomial.shiftedLegendreLp (n + k)⟫_ℝ ^ 2 =
        ∑' k : ℕ, ⟪Polynomial.shiftedLegendreLp (n + k), monomialNormalizedLp (m + 1)⟫_ℝ ^ 2 :=
      tsum_congr fun k ↦ by rw [real_inner_comm]
    rw [hcomm_sum, ← norm_sub_legendreProjL_sq_eq_tsum n (monomialNormalizedLp (m + 1))]
  simp_rw [hinner_m]
  have hsplit_m :
      (∑' m : ℕ, ENNReal.ofReal ((1 / (((m + 1 : ℕ) : ℝ) ^ 2 * (2 * ((m + 1 : ℕ) : ℝ) + 1))) *
        ‖P (monomialNormalizedLp (m + 1))‖ ^ 2)) =
      ∑' i : ℕ, ENNReal.ofReal ((1 / (((n + i : ℕ) : ℝ) ^ 2 * (2 * ((n + i : ℕ) : ℝ) + 1))) *
        ‖P (monomialNormalizedLp (n + i))‖ ^ 2) := by
    have h1 := tsum_ennreal_eq_tsum_nat_add
      (fun m : ℕ ↦ ENNReal.ofReal
        ((1 / (((m + 1 : ℕ) : ℝ) ^ 2 * (2 * ((m + 1 : ℕ) : ℝ) + 1))) *
          ‖P (monomialNormalizedLp (m + 1))‖ ^ 2))
      (n - 1) fun m hm ↦ by
        have hm_lt : m + 1 < n := by omega
        have hmem := monomialNormalizedLp_mem_legendreSubspace hm_lt
        have hP0 : P (monomialNormalizedLp (m + 1)) = 0 := by
          simp [P, Polynomial.legendreProjL_eq_self_of_mem hmem, sub_self]
        simp [hP0]
    rw [h1]
    refine tsum_congr fun i ↦ ?_
    have hidx : n - 1 + i + 1 = n + i := by omega
    rw [hidx]
  rw [hsplit_m, ENNReal.tsum_toReal_eq fun _ ↦ ENNReal.ofReal_ne_top]
  refine tsum_congr fun i ↦ ?_
  exact ENNReal.toReal_ofReal (by positivity)

/-- **Upper Hilbert–Schmidt remainder bound (`\label{eq:psi2}`)**: for every $n \ge 1$,
$\|(B^{(H)} \circ J)(I - Q_n)\|_{HS}^2 \le \frac{1}{2 n^2}$. -/
theorem hilbertSchmidtNorm_sq_comp_sub_legendreProjOp_le {n : ℕ} (hn : 1 ≤ n) :
    ((hausdorffMomentOp.comp integrationOp).comp
      (ContinuousLinearMap.id ℝ L2Unit - Polynomial.legendreProjL n)).hilbertSchmidtNorm ^ 2 ≤
      1 / (2 * (n : ℝ) ^ 2) := by
  rw [hilbertSchmidtNorm_sq_comp_sub_legendreProjOp hn]
  have hterm : ∀ i : ℕ,
      (1 / (((n + i : ℕ) : ℝ) ^ 2 * (2 * ((n + i : ℕ) : ℝ) + 1))) *
        ‖(ContinuousLinearMap.id ℝ L2Unit - Polynomial.legendreProjL n)
          (monomialNormalizedLp (n + i))‖ ^ 2 ≤
      1 / (((n + i : ℕ) : ℝ) ^ 2 * (2 * ((n + i : ℕ) : ℝ) + 1)) := by
    intro i
    have hnorm1 : ‖(ContinuousLinearMap.id ℝ L2Unit - Polynomial.legendreProjL n)
        (monomialNormalizedLp (n + i))‖ ^ 2 ≤ 1 := by
      refine (norm_sub_legendreProjL_sq_le n (monomialNormalizedLp (n + i))).trans_eq ?_
      rw [norm_monomialNormalizedLp, one_pow]
    calc (1 / (((n + i : ℕ) : ℝ) ^ 2 * (2 * ((n + i : ℕ) : ℝ) + 1))) *
          ‖(ContinuousLinearMap.id ℝ L2Unit - Polynomial.legendreProjL n)
            (monomialNormalizedLp (n + i))‖ ^ 2
        ≤ (1 / (((n + i : ℕ) : ℝ) ^ 2 * (2 * ((n + i : ℕ) : ℝ) + 1))) * 1 :=
          mul_le_mul_of_nonneg_left hnorm1 (by positivity)
      _ = 1 / (((n + i : ℕ) : ℝ) ^ 2 * (2 * ((n + i : ℕ) : ℝ) + 1)) := mul_one _
  have hsumm_dom : Summable fun i : ℕ ↦
      1 / (((n + i : ℕ) : ℝ) ^ 2 * (2 * ((n + i : ℕ) : ℝ) + 1)) := by
    have hdom2 : ∀ i : ℕ,
        1 / (((n + i : ℕ) : ℝ) ^ 2 * (2 * ((n + i : ℕ) : ℝ) + 1)) ≤
          1 / ((i : ℝ) + 1) ^ 2 := by
      intro i
      have hle : (i : ℝ) + 1 ≤ ((n + i : ℕ) : ℝ) := by
        have : i + 1 ≤ n + i := by omega
        exact_mod_cast this
      refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
      calc ((i : ℝ) + 1) ^ 2 ≤ ((n + i : ℕ) : ℝ) ^ 2 := by gcongr
        _ = ((n + i : ℕ) : ℝ) ^ 2 * 1 := (mul_one _).symm
        _ ≤ ((n + i : ℕ) : ℝ) ^ 2 * (2 * ((n + i : ℕ) : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α := ℝ) (n + i)]) (sq_nonneg _)
    have hp2 : Summable fun i : ℕ ↦ 1 / ((i : ℝ) + 1) ^ 2 := by
      simpa [Real.rpow_two] using
        (Real.summable_one_div_nat_add_rpow 1 (s := 2)).2 (by norm_num)
    exact Summable.of_nonneg_of_le (fun _ ↦ by positivity) hdom2 hp2
  have hsumm_lhs : Summable fun i : ℕ ↦
      (1 / (((n + i : ℕ) : ℝ) ^ 2 * (2 * ((n + i : ℕ) : ℝ) + 1))) *
        ‖(ContinuousLinearMap.id ℝ L2Unit - Polynomial.legendreProjL n)
          (monomialNormalizedLp (n + i))‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm hsumm_dom
  exact (hsumm_lhs.tsum_le_tsum hterm hsumm_dom).trans (tsum_inv_sq_mul_two_mul_add_one_le hn)

/-- **Theorem 3 (`\label{thm:improvedrate}`, `\label{eq:rough2}`), first bound**: there exists
$C > 0$ such that for all $n \in \mathbb{N}$,
$\sigma_n(B^{(H)} \circ J) \le \frac{C}{(n + 1)^{3/2}}$. -/
theorem singularValue_hausdorff_comp_integrationOp_le :
    ∃ C > 0, ∀ n : ℕ,
      ((hausdorffMomentOp.comp integrationOp).singularValue n : ℝ) ≤
        C / ((n : ℝ) + 1) ^ (3 / 2 : ℝ) := by
  let A : L2Unit →L[ℝ] SeqL2 := hausdorffMomentOp.comp integrationOp
  let s : ℕ → ℝ := fun k ↦ (A.singularValue k : ℝ)
  have hs_anti : Antitone s := NNReal.coe_mono.comp_antitone A.antitone_singularValue
  have hs_nonneg : ∀ k : ℕ, 0 ≤ s k := fun k ↦ NNReal.coe_nonneg _
  have hs_sum : Summable fun k : ℕ ↦ s k ^ 2 := by
    have hdom : ∀ k : ℕ, s k ^ 2 ≤ (4 / Real.pi) * (1 / ((k : ℝ) + 1) ^ 2) := by
      intro k
      have hk_le : s k ≤ Real.sqrt Real.pi * (2 / (Real.pi * ((k : ℝ) + 1))) :=
        (singularValue_hausdorff_comp_integrationOp_le_sqrt_pi k).trans
          (mul_le_mul_of_nonneg_left (singularValue_integrationOp_le_two_div k)
            (Real.sqrt_nonneg _))
      calc s k ^ 2 ≤ (Real.sqrt Real.pi * (2 / (Real.pi * ((k : ℝ) + 1)))) ^ 2 :=
            pow_le_pow_left₀ (hs_nonneg k) hk_le 2
        _ = (4 / Real.pi) * (1 / ((k : ℝ) + 1) ^ 2) := by
            rw [mul_pow, Real.sq_sqrt Real.pi_pos.le]
            have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
            field_simp [hpi]
            ring
    have hp2 : Summable fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 2 := by
      simpa [Real.rpow_two] using
        (Real.summable_one_div_nat_add_rpow 1 (s := 2)).2 (by norm_num)
    exact Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hdom (hp2.mul_left _)
  have htail : ∀ n : ℕ, 1 ≤ n →
      ∑' i : ℕ, s (n + i) ^ 2 ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-2 * (1 : ℝ)) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
    calc ∑' i : ℕ, s (n + i) ^ 2
        ≤ (A.comp
            (ContinuousLinearMap.id ℝ L2Unit - Polynomial.legendreProjL n)).hilbertSchmidtNorm ^
            2 :=
          tsum_singularValue_sq_tail_le_hilbertSchmidtNorm_sq A n
      _ ≤ 1 / (2 * (n : ℝ) ^ 2) := hilbertSchmidtNorm_sq_comp_sub_legendreProjOp_le hn
      _ = (1 / 2 : ℝ) * (n : ℝ) ^ (-2 * (1 : ℝ)) := by
          rw [show (-2 * (1 : ℝ)) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg,
            zpow_ofNat]
          ring
  obtain ⟨C₂, hC₂_pos, hC₂⟩ :=
    rpow_mul_sq_le_of_tsum_tail_le hs_anti hs_nonneg hs_sum zero_lt_one (by norm_num) htail
  let C₃ : ℝ := max (8 * C₂) (s 0 ^ 2 + 1)
  have hC₃_pos : 0 < C₃ := by positivity
  refine ⟨Real.sqrt C₃, Real.sqrt_pos.2 hC₃_pos, fun n ↦ ?_⟩
  have hsq_n : s n ^ 2 ≤ C₃ / (((n : ℝ) + 1) ^ (3 / 2 : ℝ)) ^ 2 := by
    have hpow_3 : (((n : ℝ) + 1) ^ (3 / 2 : ℝ)) ^ 2 = ((n : ℝ) + 1) ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [hpow_3]
    cases n with
    | zero =>
      simp only [Nat.cast_zero, zero_add, one_pow, div_one]
      exact le_trans (by linarith) (le_max_right _ _)
    | succ m =>
      have hm1 : 1 ≤ m + 1 := by omega
      have h1 := hC₂ (m + 1) hm1
      have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      rw [hcast] at h1
      have hpow_neg3 : ((m : ℝ) + 1) ^ (-(1 + 2 * (1 : ℝ))) = 1 / ((m : ℝ) + 1) ^ (3 : ℕ) := by
        rw [show -(1 + 2 * (1 : ℝ)) = ((-3 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg,
          zpow_ofNat, one_div]
      rw [hpow_neg3] at h1
      have h2_le : ((m : ℝ) + 1 + 1) ^ (3 : ℕ) ≤ 8 * ((m : ℝ) + 1) ^ (3 : ℕ) := by
        nlinarith [sq_nonneg ((m : ℝ) + 1)]
      calc s (m + 1) ^ 2 ≤ C₂ * (1 / ((m : ℝ) + 1) ^ (3 : ℕ)) := h1
        _ = (8 * C₂) / (8 * ((m : ℝ) + 1) ^ (3 : ℕ)) := by field_simp
        _ ≤ (8 * C₂) / ((m : ℝ) + 1 + 1) ^ (3 : ℕ) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) h2_le
        _ ≤ C₃ / (((m + 1 : ℕ) : ℝ) + 1) ^ (3 : ℕ) := by
            push_cast
            gcongr
            exact le_max_left _ _
  have hden_pos : 0 < ((n : ℝ) + 1) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  have hrhs_sq : (Real.sqrt C₃ / ((n : ℝ) + 1) ^ (3 / 2 : ℝ)) ^ 2 =
      C₃ / (((n : ℝ) + 1) ^ (3 / 2 : ℝ)) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hC₃_pos.le]
  rw [← hrhs_sq] at hsq_n
  nlinarith [hs_nonneg n, div_nonneg (Real.sqrt_nonneg C₃) hden_pos.le]

/-- **Theorem 3 (`\label{thm:improvedrate}`), ratio bound**: there exists $K > 0$ such that
for all $n \in \mathbb{N}$,
$\frac{\sigma_n(B^{(H)} \circ J)}{\sigma_n(J)} \le \frac{K}{(n + 1)^{1/2}}$. -/
theorem singularValue_hausdorff_comp_integrationOp_div_singularValue_integrationOp_le :
    ∃ K > 0, ∀ n : ℕ,
      ((hausdorffMomentOp.comp integrationOp).singularValue n : ℝ) /
        (integrationOp.singularValue n : ℝ) ≤
        K / ((n : ℝ) + 1) ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC_pos, hC⟩ := singularValue_hausdorff_comp_integrationOp_le
  refine ⟨C * Real.pi, mul_pos hC_pos Real.pi_pos, fun n ↦ ?_⟩
  have hx_pos : 0 < (n : ℝ) + 1 := by positivity
  have hJ_low := one_div_pi_mul_le_singularValue_integrationOp n
  have hJ_pos : 0 < (integrationOp.singularValue n : ℝ) :=
    lt_of_lt_of_le (by positivity) hJ_low
  calc ((hausdorffMomentOp.comp integrationOp).singularValue n : ℝ) /
        (integrationOp.singularValue n : ℝ)
      ≤ (C / ((n : ℝ) + 1) ^ (3 / 2 : ℝ)) / (1 / (Real.pi * ((n : ℝ) + 1))) :=
        div_le_div₀ (by positivity) (hC n) (by positivity) hJ_low
    _ = (C * Real.pi) / ((n : ℝ) + 1) ^ (1 / 2 : ℝ) := by
        have h32 : ((n : ℝ) + 1) ^ (3 / 2 : ℝ) =
            ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ (1 / 2 : ℝ) := by
          rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx_pos, Real.rpow_one]
        rw [h32]
        have h12_ne : ((n : ℝ) + 1) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hx_pos _).ne'
        have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
        field_simp [hx_pos.ne', h12_ne, hpi_ne]

end HilbertSchmidtRemainderBound

end Papers.arxiv_2111_01036
