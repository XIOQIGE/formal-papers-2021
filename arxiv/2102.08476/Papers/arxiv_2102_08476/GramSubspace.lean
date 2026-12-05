module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew McGregor, David Tench, Hoa T. Vu,
   "Maximum Coverage in the Data Stream Model: Parameterized and Generalized", arXiv:2102.08476,
   https://arxiv.org/abs/2102.08476. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_08476.TalagrandCube
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gram–Schmidt Determinant and Singular-Value Subspace Lemma (Section 5.3)

This helper module proves the spectral lower bound used in `AntiConcentration53.lean`: any `m`
vectors `y : Fin m → ℝ^d` of squared norm `d` whose Gram–Schmidt orthogonal residuals are at least
`(2 / 5) * √d` span a matrix with at least `m / 2` singular values `≥ √(d / 256)`.

## Main definitions

* `Papers.arxiv_2102_08476.prevSpan`: span of preceding rows `y s` (`s < t`).

## Main results

* `Papers.arxiv_2102_08476.exists_large_singular_subspace`: large singular-value subspace.
-/

public section

namespace Papers.arxiv_2102_08476

open Finset
open scoped RealInnerProductSpace Matrix

/-- Span of preceding vectors `y s` (`s < t`). -/
@[expose] noncomputable def prevSpan {m d : ℕ} (y : Fin m → EuclideanSpace ℝ (Fin d))
    (t : Fin m) : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
  Submodule.span ℝ {v | ∃ s : Fin m, s.val < t.val ∧ y s = v}

/-- Characterization of `prevSpan y t` as the span of the range over strictly preceding indices
`{s : Fin m // s.val < t.val}`. -/
theorem prevSpan_eq_span_range {m d : ℕ} (y : Fin m → EuclideanSpace ℝ (Fin d)) (t : Fin m) :
    prevSpan y t = Submodule.span ℝ (Set.range fun s : {s : Fin m // s.val < t.val} => y s.1) := by
  unfold prevSpan
  congr 1
  ext v
  simp [Set.mem_range]

/-- Gram–Schmidt determinant identity: if `Y` has rows `y t`, then
`det (Y * Yᵀ) = ∏ t, ‖y t - P_{prevSpan y t} (y t)‖ ^ 2`. -/
private theorem det_gram_eq_prod_residual_sq {m d : ℕ} (y : Fin m → EuclideanSpace ℝ (Fin d)) :
    let Y : Matrix (Fin m) (Fin d) ℝ := Matrix.of fun t i => y t i
    (Y * Yᵀ).det = ∏ t : Fin m, ‖y t - (prevSpan y t).starProjection (y t)‖ ^ 2 := by
  intro Y
  have hex_coeff (t : Fin m) :
      ∃ c : Fin m → ℝ, (∀ s : Fin m, t.val ≤ s.val → c s = 0) ∧
        (prevSpan y t).starProjection (y t) = ∑ s : Fin m, c s • y s := by
    have hmem : (prevSpan y t).starProjection (y t) ∈ prevSpan y t :=
      Submodule.starProjection_apply_mem _ _
    have hfin : prevSpan y t =
        Submodule.span ℝ (Set.range fun s : {s : Fin m // s.val < t.val} => y s.1) := by
      unfold prevSpan
      congr 1; ext v; simp
    have hmem' : (prevSpan y t).starProjection (y t) ∈
        Submodule.span ℝ (Set.range fun s : {s : Fin m // s.val < t.val} => y s.1) :=
      hfin ▸ hmem
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem'
    obtain ⟨c0, hsum⟩ := hmem'
    refine ⟨fun s => if h : s.val < t.val then c0 ⟨s, h⟩ else 0,
      fun s hs => by simp [not_lt.mpr hs], ?_⟩
    have hsum_eq : (∑ s : Fin m, (if h : s.val < t.val then c0 ⟨s, h⟩ else 0) • y s) =
        ∑ s : {s : Fin m // s.val < t.val}, c0 s • y s.1 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s : Fin m => s.val < t.val)]
      have hzero : ∑ s ∈ Finset.univ.filter (fun s : Fin m => ¬s.val < t.val),
          (if h : s.val < t.val then c0 ⟨s, h⟩ else 0) • y s = 0 :=
        Finset.sum_eq_zero fun s hs => by simp [(Finset.mem_filter.mp hs).2]
      rw [hzero, add_zero]
      symm
      refine Finset.sum_bij (fun s _ => s.1)
        (fun s _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun s hs => ⟨⟨s, (Finset.mem_filter.mp hs).2⟩, Finset.mem_univ _, rfl⟩)
        (fun s _ => by simp [s.2])
    rw [hsum_eq, hsum]
  choose c hc_zero hc_eq using hex_coeff
  let L : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.of fun t s => if t = s then 1 else -c t s
  have hLt_tri : Lᵀ.BlockTriangular id := by
    intro s t hst
    have hne : t ≠ s := ne_of_lt hst
    have hle : t.val ≤ s.val := le_of_lt hst
    simp [L, Matrix.transpose_apply, hne, hc_zero t s hle]
  have hL_det : L.det = 1 := by
    rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular hLt_tri]
    simp [L]
  let w (t : Fin m) : EuclideanSpace ℝ (Fin d) := y t - (prevSpan y t).starProjection (y t)
  have hLY (t : Fin m) (i : Fin d) : (L * Y) t i = w t i := by
    rw [Matrix.mul_apply]
    have hsplit : ∑ s : Fin m, L t s * Y s i =
        L t t * Y t i + ∑ s ∈ Finset.univ.erase t, L t s * Y s i :=
      (Finset.add_sum_erase Finset.univ _ (mem_univ t)).symm
    rw [hsplit]
    have hdiag : L t t * Y t i = y t i := by simp [L, Y]
    have hoff : ∑ s ∈ Finset.univ.erase t, L t s * Y s i =
        -((prevSpan y t).starProjection (y t)) i := by
      have hterm (s : Fin m) (hs : s ∈ Finset.univ.erase t) :
          L t s * Y s i = -(c t s * y s i) := by
        have hne : t ≠ s := (mem_erase.mp hs).1.symm
        simp [L, Y, hne]
      rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib]
      have hct : c t t = 0 := hc_zero t t le_rfl
      have hadd : ∑ s ∈ Finset.univ.erase t, c t s * y s i = ∑ s : Fin m, c t s * y s i := by
        rw [← Finset.add_sum_erase Finset.univ _ (mem_univ t), hct, zero_mul, zero_add]
      rw [hadd, hc_eq t]
      simp [WithLp.ofLp_sum, Finset.sum_apply]
    rw [hdiag, hoff]
    simp [w, sub_eq_add_neg]
  have horth (t s : Fin m) (hne : t ≠ s) : ⟪w t, w s⟫ = 0 := by
    wlog hlt : s.val < t.val generalizing t s
    · rw [real_inner_comm]
      exact this s t hne.symm (by omega)
    have hws_mem : w s ∈ prevSpan y t := by
      have hys : y s ∈ prevSpan y t := Submodule.subset_span ⟨s, hlt, rfl⟩
      have hps : (prevSpan y s).starProjection (y s) ∈ prevSpan y t := by
        have hsub : prevSpan y s ≤ prevSpan y t :=
          Submodule.span_mono fun v ⟨u, hu, hEq⟩ => ⟨u, hu.trans hlt, hEq⟩
        exact hsub (Submodule.starProjection_apply_mem _ _)
      exact Submodule.sub_mem _ hys hps
    have hwt_orth : w t ∈ (prevSpan y t)ᗮ := Submodule.sub_starProjection_mem_orthogonal (y t)
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal (prevSpan y t) (w t)).mp hwt_orth (w s) hws_mem
  have hprod : L * (Y * Yᵀ) * Lᵀ = Matrix.diagonal fun t : Fin m => ‖w t‖ ^ 2 := by
    ext t s
    have h1 : (L * (Y * Yᵀ) * Lᵀ) t s = ((L * Y) * (L * Y)ᵀ) t s := by
      rw [Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc L Y]
    rw [h1, Matrix.mul_apply]
    have hinner : ∑ i : Fin d, (L * Y) t i * (L * Y)ᵀ i s = ⟪w t, w s⟫ := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.transpose_apply, hLY t i, hLY s i, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [hinner, Matrix.diagonal_apply]
    by_cases hts : t = s
    · subst hts; simp
    · rw [ite_eq_right hts, horth t s hts]
  have hdet := congrArg Matrix.det hprod
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hL_det, one_mul, mul_one,
    Matrix.det_diagonal] at hdet
  exact hdet

/-- Elementary AM–GM eigenvalue counting: if `m` nonnegative reals sum to `m` and have product at
least `(4 / 25) ^ m`, then at least `m / 2` of them are at least `1 / 256`. -/
private theorem card_large_eigenvalues_ge {m : ℕ} (hm : 2 ≤ m) (lam : Fin m → ℝ)
    (hnn : ∀ j, 0 ≤ lam j) (hsum : ∑ j : Fin m, lam j = (m : ℝ))
    (hprod : (4 / 25 : ℝ) ^ m ≤ ∏ j : Fin m, lam j) :
    m / 2 ≤ (Finset.univ.filter fun j : Fin m => (1 / 256 : ℝ) ≤ lam j).card := by
  classical
  let S := Finset.univ.filter fun j : Fin m => (1 / 256 : ℝ) ≤ lam j
  by_contra hlt; push Not at hlt
  have hS_lt : S.card < m / 2 := hlt
  let T := Finset.univ \ S
  have hT_card : m - S.card = T.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
  have hT_ge : m / 2 ≤ T.card := by omega
  have hT_prod : ∏ j ∈ T, lam j ≤ (1 / 256 : ℝ) ^ T.card := by
    calc ∏ j ∈ T, lam j
        ≤ ∏ _j ∈ T, (1 / 256 : ℝ) :=
          Finset.prod_le_prod₀ (fun j _ => hnn j) fun j hj => by
            have hnotS : j ∉ S := (mem_sdiff.mp hj).2
            simp only [S, mem_filter, mem_univ, true_and, not_le] at hnotS
            exact hnotS.le
      _ = (1 / 256 : ℝ) ^ T.card := by rw [Finset.prod_const]
  have hT_pow : (1 / 256 : ℝ) ^ T.card ≤ (1 / 16 : ℝ) ^ m := by
    have h2 : (1 / 256 : ℝ) = (1 / 16 : ℝ) ^ 2 := by norm_num
    rw [h2, ← pow_mul]
    have hle : m ≤ 2 * T.card := by omega
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hle
  have hS_prod : ∏ j ∈ S, lam j ≤ (2 : ℝ) ^ m := by
    by_cases hSne : S.Nonempty
    · have hkpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hSne.card_pos
      have ham : ∏ j ∈ S, lam j ≤ ((∑ j ∈ S, lam j) / (S.card : ℝ)) ^ S.card := by
        have hgeom := Real.geom_mean_le_arith_mean_weighted S (fun _ => (S.card : ℝ)⁻¹) lam
          (fun _ _ => by positivity) (by simp [hkpos.ne']) (fun j _ => hnn j)
        have hpow := pow_le_pow_left₀ (Finset.prod_nonneg fun j _ =>
          Real.rpow_nonneg (hnn j) _) hgeom S.card
        have hlhs : (∏ j ∈ S, lam j ^ (S.card : ℝ)⁻¹) ^ S.card = ∏ j ∈ S, lam j := by
          rw [← Finset.prod_pow]
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [← Real.rpow_natCast, ← Real.rpow_mul (hnn j), inv_mul_cancel₀ hkpos.ne',
            Real.rpow_one]
        have hrhs : ∑ j ∈ S, (S.card : ℝ)⁻¹ * lam j = (∑ j ∈ S, lam j) / (S.card : ℝ) := by
          rw [← Finset.mul_sum, inv_mul_eq_div]
        rwa [hlhs, hrhs] at hpow
      have hsumS : ∑ j ∈ S, lam j ≤ (m : ℝ) := by
        rw [← hsum]
        exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ S) fun j _ _ => hnn j
      have hfrac : ((∑ j ∈ S, lam j) / (S.card : ℝ)) ^ S.card ≤
          ((m : ℝ) / (S.card : ℝ)) ^ S.card :=
        pow_le_pow_left₀ (div_nonneg (Finset.sum_nonneg fun j _ => hnn j) hkpos.le)
          (div_le_div_of_nonneg_right hsumS hkpos.le) _
      have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlog_bd : ((m : ℝ) / (S.card : ℝ)) ^ S.card ≤ (2 : ℝ) ^ m := by
        have h1 : Real.log (((m : ℝ) / (S.card : ℝ)) ^ S.card) ≤ Real.log ((2 : ℝ) ^ m) := by
          rw [Real.log_pow, Real.log_pow]
          have hlog_u : Real.log ((m : ℝ) / (S.card : ℝ)) ≤
              ((m : ℝ) / (S.card : ℝ)) / Real.exp 1 := by
            have hpos : 0 < ((m : ℝ) / (S.card : ℝ)) / Real.exp 1 := by positivity
            have hle := Real.log_le_sub_one_of_pos hpos
            rw [Real.log_div (by positivity) (Real.exp_pos 1).ne', Real.log_exp] at hle
            linarith
          have hmul : (S.card : ℝ) * Real.log ((m : ℝ) / (S.card : ℝ)) ≤
              (m : ℝ) / Real.exp 1 := by
            calc (S.card : ℝ) * Real.log ((m : ℝ) / (S.card : ℝ))
                ≤ (S.card : ℝ) * (((m : ℝ) / (S.card : ℝ)) / Real.exp 1) :=
                  mul_le_mul_of_nonneg_left hlog_u hkpos.le
              _ = (m : ℝ) / Real.exp 1 := by field_simp [hkpos.ne']
          have hinv_e : 1 / Real.exp 1 ≤ Real.log 2 := by
            have he : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
            have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
              have hlt : Real.exp (1 / 2 : ℝ) ≤ 2 := by
                have h2 : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
                  rw [← Real.exp_nat_mul]; norm_num
                have he3 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
                nlinarith [Real.exp_pos (1 / 2 : ℝ)]
              have := Real.log_le_log (Real.exp_pos _) hlt
              rwa [Real.log_exp] at this
            have h1e : 1 / Real.exp 1 ≤ 1 / 2 :=
              one_div_le_one_div_of_le (by norm_num) (by linarith)
            linarith
          calc (S.card : ℝ) * Real.log ((m : ℝ) / (S.card : ℝ))
              ≤ (m : ℝ) * (1 / Real.exp 1) := by linarith [mul_one_div (m : ℝ) (Real.exp 1)]
            _ ≤ (m : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_left hinv_e hmpos.le
        exact (Real.log_le_log_iff (by positivity) (by positivity)).mp h1
      exact ham.trans (hfrac.trans hlog_bd)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hSne, Finset.prod_empty]
      exact one_le_pow₀ (by norm_num)
  have hsplit : ∏ j : Fin m, lam j = (∏ j ∈ S, lam j) * (∏ j ∈ T, lam j) := by
    rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset (subset_univ S)]
  have hupper : ∏ j : Fin m, lam j ≤ (1 / 8 : ℝ) ^ m := by
    rw [hsplit]
    calc (∏ j ∈ S, lam j) * (∏ j ∈ T, lam j)
        ≤ (2 : ℝ) ^ m * (1 / 16 : ℝ) ^ m :=
          mul_le_mul hS_prod (hT_prod.trans hT_pow)
            (Finset.prod_nonneg fun j _ => hnn j) (by positivity)
      _ = (1 / 8 : ℝ) ^ m := by rw [← mul_pow]; norm_num
  have hlt_pow : (1 / 8 : ℝ) ^ m < (4 / 25 : ℝ) ^ m :=
    pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
  linarith

/-- **Singular-Value Subspace Lemma**: if `y : Fin m → ℝ^d` (`m ≥ 2`, `d ≥ 1`) has `‖y t‖² = d`
and orthogonal residual `‖y t - P_{prevSpan y t}(y t)‖ ≥ (2 / 5) * √d` for all `t`, then there
exists a subspace `V ⊆ ℝ^d` with `finrank ℝ V ≥ m / 2` such that for every `x : ℝ^d`,
`(d / 256) * ‖P_V x‖² ≤ ∑ t, ⟪y t, x⟫²`. -/
theorem exists_large_singular_subspace {m d : ℕ} (hm : 2 ≤ m) (hd : 1 ≤ d)
    (y : Fin m → EuclideanSpace ℝ (Fin d))
    (hnorm : ∀ t : Fin m, ‖y t‖ ^ 2 = (d : ℝ))
    (hres : ∀ t : Fin m, (2 / 5 : ℝ) * Real.sqrt d ≤
      ‖y t - (prevSpan y t).starProjection (y t)‖) :
    ∃ V : Submodule ℝ (EuclideanSpace ℝ (Fin d)),
      m / 2 ≤ Module.finrank ℝ V ∧
      ∀ x : EuclideanSpace ℝ (Fin d),
        ((d : ℝ) / 256) * ‖V.starProjection x‖ ^ 2 ≤ ∑ t : Fin m, ⟪y t, x⟫ ^ 2 := by
  classical
  let Y : Matrix (Fin m) (Fin d) ℝ := Matrix.of fun t i => y t i
  let G : Matrix (Fin m) (Fin m) ℝ := Y * Yᵀ
  have hG : G.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp [G, Matrix.transpose_mul]
  let ev := hG.eigenvalues
  let eb := hG.eigenvectorBasis
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hquad_gen (u₁ u₂ : Fin m → ℝ) :
      ∑ i : Fin d, (Yᵀ *ᵥ u₁) i * (Yᵀ *ᵥ u₂) i = ∑ t : Fin m, u₁ t * (G *ᵥ u₂) t := by
    simp only [G, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply]
    calc ∑ i : Fin d, (∑ t : Fin m, Y t i * u₁ t) * (∑ s : Fin m, Y s i * u₂ s)
        = ∑ i : Fin d, ∑ t : Fin m, (Y t i * u₁ t) * ∑ s : Fin m, Y s i * u₂ s :=
          Finset.sum_congr rfl fun i _ => Finset.sum_mul _ _ _
      _ = ∑ t : Fin m, ∑ i : Fin d, u₁ t * (Y t i * ∑ s : Fin m, Y s i * u₂ s) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ t : Fin m, u₁ t * ∑ i : Fin d, ∑ s : Fin m, (Y t i * Y s i) * u₂ s := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [← Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => by ring
      _ = ∑ t : Fin m, u₁ t * ∑ s : Fin m, (∑ i : Fin d, Y t i * Y s i) * u₂ s := by
          refine Finset.sum_congr rfl fun t _ => ?_
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => (Finset.sum_mul _ _ _).symm
  have hev_nn (j : Fin m) : 0 ≤ ev j := by
    let u := eb j
    have hmul : G *ᵥ (u : Fin m → ℝ) = ev j • (u : Fin m → ℝ) := hG.mulVec_eigenvectorBasis j
    have hunorm : ∑ t : Fin m, (u t) ^ 2 = 1 := by
      have h1 := congrArg (· ^ 2) (eb.orthonormal.1 j)
      rw [EuclideanSpace.norm_sq_eq, one_pow] at h1
      simpa only [Real.norm_eq_abs, sq_abs] using h1
    have hquad : ∑ i : Fin d, ((Yᵀ *ᵥ (u : Fin m → ℝ)) i) ^ 2 = ev j := by
      have h1 : ∑ t : Fin m, u t * (G *ᵥ (u : Fin m → ℝ)) t = ev j := by
        rw [hmul]
        calc ∑ t : Fin m, u t * (ev j * u t)
            = ev j * ∑ t : Fin m, (u t) ^ 2 := by rw [Finset.mul_sum]; congr 1; ext t; ring
          _ = ev j := by rw [hunorm, mul_one]
      have h2 := hquad_gen (u : Fin m → ℝ) (u : Fin m → ℝ)
      simp_rw [sq]
      exact h2.trans h1
    rw [← hquad]
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  have htr : ∑ j : Fin m, ev j = (m : ℝ) * (d : ℝ) := by
    have h1 := hG.trace_eq_sum_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id_eq] at h1
    dsimp only [ev]
    rw [← h1, Matrix.trace]
    have hdiag (t : Fin m) : G.diag t = (d : ℝ) := by
      simp only [Matrix.diag, G, Matrix.mul_apply, Matrix.transpose_apply, Y, Matrix.of_apply]
      have h2 := hnorm t
      rw [EuclideanSpace.norm_sq_eq] at h2
      simpa only [sq, Real.norm_eq_abs, abs_mul_abs_self] using h2
    simp_rw [hdiag, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  have hdet : ((4 / 25 : ℝ) * (d : ℝ)) ^ m ≤ ∏ j : Fin m, ev j := by
    have h1 := hG.det_eq_prod_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id_eq] at h1
    dsimp only [ev]
    rw [← h1, det_gram_eq_prod_residual_sq y]
    calc ((4 / 25 : ℝ) * (d : ℝ)) ^ m
        = ∏ _t : Fin m, ((2 / 5 : ℝ) * Real.sqrt d) ^ 2 := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          congr 1; rw [mul_pow, Real.sq_sqrt hdpos.le]; norm_num
      _ ≤ ∏ t : Fin m, ‖y t - (prevSpan y t).starProjection (y t)‖ ^ 2 :=
          Finset.prod_le_prod₀ (fun _ _ => by positivity) fun t _ =>
            pow_le_pow_left₀ (by positivity) (hres t) 2
  let lam (j : Fin m) : ℝ := ev j / (d : ℝ)
  have hlam_sum : ∑ j : Fin m, lam j = (m : ℝ) := by
    simp only [lam, ← Finset.sum_div, htr]
    exact mul_div_cancel_right₀ (m : ℝ) hdpos.ne'
  have hlam_prod : (4 / 25 : ℝ) ^ m ≤ ∏ j : Fin m, lam j := by
    simp only [lam, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [le_div_iff₀ (by positivity), ← mul_pow]
    exact hdet
  have hcardS := card_large_eigenvalues_ge hm lam (fun j => div_nonneg (hev_nn j) hdpos.le)
    hlam_sum hlam_prod
  let S := Finset.univ.filter fun j : Fin m => (1 / 256 : ℝ) ≤ lam j
  have hS_ev (j : Fin m) (hj : j ∈ S) : (d : ℝ) / 256 ≤ ev j := by
    have h := (mem_filter.mp hj).2
    dsimp only [lam] at h
    have := (le_div_iff₀ hdpos).mp h
    linarith
  let v (j : {j : Fin m // j ∈ S}) : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 fun i => (Real.sqrt (ev j.1))⁻¹ * (Yᵀ *ᵥ (eb j.1 : Fin m → ℝ)) i
  have hv_ortho : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro j₁ j₂
    have hj₁_pos : 0 < ev j₁.1 := lt_of_lt_of_le (by positivity) (hS_ev j₁.1 j₁.2)
    have hj₂_pos : 0 < ev j₂.1 := lt_of_lt_of_le (by positivity) (hS_ev j₂.1 j₂.2)
    have hinner_Yu : ∑ i : Fin d,
          (Yᵀ *ᵥ (eb j₁.1 : Fin m → ℝ)) i * (Yᵀ *ᵥ (eb j₂.1 : Fin m → ℝ)) i =
        ev j₂.1 * ⟪eb j₁.1, eb j₂.1⟫ := by
      rw [hquad_gen, hG.mulVec_eigenvectorBasis j₂.1, PiLp.inner_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => by
        simp only [Pi.smul_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial]; ring
    rw [PiLp.inner_apply]
    have hpull : ∑ i : Fin d, ⟪v j₁ i, v j₂ i⟫ =
        (Real.sqrt (ev j₁.1))⁻¹ * (Real.sqrt (ev j₂.1))⁻¹ *
          ∑ i : Fin d, (Yᵀ *ᵥ (eb j₁.1 : Fin m → ℝ)) i * (Yᵀ *ᵥ (eb j₂.1 : Fin m → ℝ)) i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by
        simp only [v, RCLike.inner_apply, conj_trivial]; ring
    rw [hpull, hinner_Yu, orthonormal_iff_ite.mp eb.orthonormal j₁.1 j₂.1]
    by_cases h12 : j₁ = j₂
    · subst h12
      simp only [ite_true, mul_one]
      have hsq : Real.sqrt (ev j₁.1) * Real.sqrt (ev j₁.1) = ev j₁.1 :=
        Real.mul_self_sqrt hj₁_pos.le
      field_simp [(Real.sqrt_pos.mpr hj₁_pos).ne']
      linarith
    · have hval : j₁.1 ≠ j₂.1 := fun h => h12 (Subtype.ext h)
      simp [h12, hval]
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℝ (Set.range v)
  have hV_rank : Module.finrank ℝ V = S.card := by
    have hli : LinearIndependent ℝ v := hv_ortho.linearIndependent
    rw [finrank_span_eq_card hli, Fintype.card_coe]
  refine ⟨V, hV_rank.symm ▸ hcardS, fun x => ?_⟩
  let vSub : {j : Fin m // j ∈ S} → V := fun j => ⟨v j, Submodule.subset_span ⟨j, rfl⟩⟩
  have hvSub_ortho : Orthonormal ℝ vSub := hv_ortho
  let hvSub_basis : OrthonormalBasis {j : Fin m // j ∈ S} ℝ V :=
    OrthonormalBasis.mkOfOrthogonalEqBot hvSub_ortho (by
      rw [Submodule.eq_bot_iff]
      intro z hz
      have hspan : Submodule.span ℝ (Set.range vSub) = ⊤ := by
        rw [eq_top_iff]
        intro w _
        have himg : Submodule.map V.subtype (Submodule.span ℝ (Set.range vSub)) = V := by
          rw [Submodule.map_span, ← Set.range_comp]; rfl
        have : (w : EuclideanSpace ℝ (Fin d)) ∈
            Submodule.map V.subtype (Submodule.span ℝ (Set.range vSub)) := by
          rw [himg]; exact w.2
        obtain ⟨u, hu, huw⟩ := this
        have : u = w := Subtype.ext huw
        rwa [← this]
      rw [hspan, Submodule.top_orthogonal_eq_bot] at hz
      exact hz)
  have hproj_sq : ‖V.starProjection x‖ ^ 2 = ∑ j : {j : Fin m // j ∈ S}, ⟪v j, x⟫ ^ 2 := by
    rw [norm_sq_starProjection_eq_sum_inner V hvSub_basis x]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hcoe : (hvSub_basis j : EuclideanSpace ℝ (Fin d)) = v j := by
      dsimp only [hvSub_basis]
      simp [vSub]
    rw [hcoe]
  let z : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun t => ⟪y t, x⟫
  have hz_norm : ∑ t : Fin m, ⟪y t, x⟫ ^ 2 = ∑ j : Fin m, ⟪eb j, z⟫ ^ 2 := by
    have h1 := eb.sum_sq_norm_inner_right z
    rw [EuclideanSpace.norm_sq_eq] at h1
    simp only [Real.norm_eq_abs, sq_abs, z] at h1 ⊢
    exact h1.symm
  have hinner_v (j : {j : Fin m // j ∈ S}) :
      ev j.1 * ⟪v j, x⟫ ^ 2 = ⟪eb j.1, z⟫ ^ 2 := by
    have hj_pos : 0 < ev j.1 := lt_of_lt_of_le (by positivity) (hS_ev j.1 j.2)
    have heq : Real.sqrt (ev j.1) * ⟪v j, x⟫ = ⟪eb j.1, z⟫ := by
      rw [PiLp.inner_apply, PiLp.inner_apply, Finset.mul_sum]
      have hlhs : ∑ i : Fin d, Real.sqrt (ev j.1) * ⟪v j i, x i⟫ =
          ∑ i : Fin d, x i * (Yᵀ *ᵥ (eb j.1 : Fin m → ℝ)) i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [v, RCLike.inner_apply, conj_trivial]
        field_simp [(Real.sqrt_pos.mpr hj_pos).ne']
      rw [hlhs]
      simp only [z, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply, Y, Matrix.of_apply]
      calc ∑ i : Fin d, x i * ∑ t : Fin m, y t i * eb j.1 t
          = ∑ i : Fin d, ∑ t : Fin m, (x i * y t i) * eb j.1 t := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
        _ = ∑ t : Fin m, ∑ i : Fin d, (x i * y t i) * eb j.1 t := Finset.sum_comm
        _ = ∑ t : Fin m, (∑ i : Fin d, x i * y t i) * eb j.1 t :=
            Finset.sum_congr rfl fun t _ => (Finset.sum_mul _ _ _).symm
    calc ev j.1 * ⟪v j, x⟫ ^ 2
        = (Real.sqrt (ev j.1) * ⟪v j, x⟫) ^ 2 := by rw [mul_pow, Real.sq_sqrt hj_pos.le]
      _ = ⟪eb j.1, z⟫ ^ 2 := by rw [heq]
  rw [hproj_sq, hz_norm, Finset.mul_sum]
  calc ∑ j : {j : Fin m // j ∈ S}, ((d : ℝ) / 256) * ⟪v j, x⟫ ^ 2
      ≤ ∑ j : {j : Fin m // j ∈ S}, ev j.1 * ⟪v j, x⟫ ^ 2 :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hS_ev j.1 j.2) (sq_nonneg _)
    _ = ∑ j : {j : Fin m // j ∈ S}, ⟪eb j.1, z⟫ ^ 2 := Finset.sum_congr rfl fun j _ => hinner_v j
    _ = ∑ j ∈ S, ⟪eb j, z⟫ ^ 2 := Finset.sum_coe_sort S fun j => ⟪eb j, z⟫ ^ 2
    _ ≤ ∑ j : Fin m, ⟪eb j, z⟫ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_univ S) fun _ _ _ => sq_nonneg _

end Papers.arxiv_2102_08476

end
