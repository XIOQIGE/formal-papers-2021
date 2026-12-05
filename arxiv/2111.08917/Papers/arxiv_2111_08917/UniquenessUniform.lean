module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ta Thi Hoai An, Nguyen Viet Phuong,
   "Non-Archimedean second main theorem sharing small functions", arXiv:2111.08917,
   https://arxiv.org/abs/2111.08917. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_08917.UniquenessGeneral
public import Mathlib.Data.EReal.Basic
public import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Data.EReal.Inv
import Mathlib.RingTheory.PowerSeries.GaussNorm
import TauCeti.RingTheory.PowerSeries.Entire.Basic
import TauCeti.RingTheory.PowerSeries.GaussNorm

/-!
# Section 5: High-Multiplicity Bound, Uniform Uniqueness Theorem, and Five-Target Corollary

This module formalizes Section 5 and Corollary 1 of `main.tex`:

* `lemma3` (`\ref{lm3}`, lines 416–433): For `q ≥ 5` distinct small functions `a_1, ..., a_q`
  with respect to a nonconstant meromorphic function `f` over an algebraically closed complete
  ultrametric field `K` of characteristic zero and any `k : ℕ∞` with `1 ≤ k`,
  `∑ i, \overline{N}_{(k+1}(r, 1/(f - a_i)) ≤ (3 * q / (5 * k)) * T(r, f) + S(r, f)`
  (with both `[CharZero K]` and `5 ≤ q`; see `README.md#formalization-notes`).
* `theorem3` (`\ref{th3}`, lines 103–106 and 435–449): Uniqueness for two nonconstant
  meromorphic functions `f, g` sharing `q ≥ 5` distinct small functions at uniform truncation level
  `k > 3 * (q + 4) / (2 * (q - 4))`.
* `corollary1` (`\ref{cor1}`, lines 110–111): Five-small-function uniqueness ignoring
  multiplicities (`k = ⊤`).
* Joint-satisfiability witnesses over `PadicComplex 2` (`ℂ_[2]`):
  - `witness_padicComplex2_small_targets_and_uniform`: a transcendental entire function
    `∑ 2^(n^2) z^n` together with five distinct small targets mixing `⊤`, constants, and the
    nonconstant coordinate `coord`.
  - `witness_padicComplex2_lemma2_distinct`: two distinct meromorphic functions `coord ^ 2` and
    `(coord ^ 2)⁻¹` sharing four targets `{0, ⊤, 1, -1}` at levels `(1, 1, ⊤, ⊤)`.

## Source correspondence

* `main.tex`:
  - Section 5, Lemma `\ref{lm3}` (lines 416–433): `lemma3` (with `[CharZero K]` and `5 ≤ q`; see
    `README.md#formalization-notes`).
  - Section 1 & 5, Theorem `\ref{th3}` (lines 103–106, 435–449): `theorem3` (with `[CharZero K]`).
  - Section 1, Corollary `\ref{cor1}` (lines 110–111): `corollary1` (with `[CharZero K]`).
-/

public section

namespace Papers.arxiv_2111_08917

open Filter PaperLib.NonarchimedeanNevanlinna Real Set
open scoped Topology Asymptotics ENNReal PowerSeries

section Section5Results

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]

/-- High-multiplicity reduced counting upper bound: for `q ≥ 5` distinct small functions
`a : Fin q → WithTop (MeromorphicFun K)` of a nonconstant meromorphic function `f` in
characteristic zero and any `k : ℕ∞` with `1 ≤ k`,
`∑ i, \overline{N}_{(k+1}(r, 1/(f - a i)) ≤ (3 * q / 5) * k⁻¹ * T(r, f) + S(r, f)`. -/
theorem lemma3 [CharZero K] {q : ℕ} (hq : 5 ≤ q)
    {f : MeromorphicFun K} (hf : ¬ f.IsConst)
    (a : Fin q → WithTop (MeromorphicFun K)) (hinj : Function.Injective a)
    (hsmall : ∀ i : Fin q, IsSmallFun f (a i))
    {k : ℕ∞} (hk1 : 1 ≤ k) :
    ∃ S : ℝ → ℝ, IsSmallError f S ∧ ∀ᶠ r in atTop,
      (∑ i : Fin q, targetReducedValenceGT f (a i) k r) ≤
        (3 * (q : ℝ) / 5) * ((k : ℝ≥0∞)⁻¹).toReal * characteristic f r + S r := by
  classical
  cases hk : k with
  | top =>
    refine ⟨fun _ ↦ 0, isSmallError_zero f, Eventually.of_forall fun r ↦ ?_⟩
    simp
  | coe n =>
    rw [hk] at hk1
    have hn1 : 1 ≤ n := Nat.cast_le.mp hk1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    obtain ⟨S₁, hS₁, hth1⟩ := theorem1 hq hf a hinj hsmall
    choose S_v hSv hv using fun i : Fin q ↦
      targetValence_le_characteristic_add_isSmallError hf (hsmall i)
    let S : ℝ → ℝ := fun r ↦ (n : ℝ)⁻¹ * (S₁ r + ∑ i : Fin q, S_v i r)
    have hS : IsSmallError f S :=
      (hS₁.add (IsSmallError.sum Finset.univ _ fun i _ ↦ hSv i)).const_mul _
    refine ⟨S, hS, ?_⟩
    filter_upwards [hth1, Filter.eventually_ge_atTop (1 : ℝ)] with r hr_th1 hr1
    have hsum_i :
        (n : ℝ) * (∑ i : Fin q, targetReducedValenceGT f (a i) n r) +
          (∑ i : Fin q, targetReducedValence f (a i) r) ≤
          (q : ℝ) * characteristic f r + ∑ i : Fin q, S_v i r := by
      have hterm : ∀ i : Fin q,
          (n : ℝ) * targetReducedValenceGT f (a i) n r + targetReducedValence f (a i) r ≤
            characteristic f r + S_v i r := fun i ↦
        (mul_targetReducedValenceGT_add_targetReducedValence_le f (a i) n hr1).trans (hv i r)
      have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] at hsum
      exact hsum
    have hmul_le :
        (n : ℝ) * (∑ i : Fin q, targetReducedValenceGT f (a i) (n : ℕ∞) r) ≤
          (n : ℝ) * ((3 * (q : ℝ) / 5) * (((((n : ℕ∞) : ℝ≥0∞)⁻¹).toReal)) *
            characteristic f r + S r) := by
      have hk_inv : (((((n : ℕ∞) : ℝ≥0∞)⁻¹).toReal)) = (n : ℝ)⁻¹ := by
        rw [ENat.toENNReal_coe, ENNReal.toReal_inv, ENNReal.toReal_natCast]
      rw [hk_inv]
      have hR :
          (n : ℝ) * ((3 * (q : ℝ) / 5) * (n : ℝ)⁻¹ * characteristic f r + S r) =
            (3 * (q : ℝ) / 5) * characteristic f r + (S₁ r + ∑ i : Fin q, S_v i r) := by
        dsimp only [S]
        field_simp
      rw [hR]
      linarith
    exact le_of_mul_le_mul_left hmul_le hn_pos

/-- Uniform-truncation uniqueness theorem: if two nonconstant meromorphic functions `f` and `g`
over an algebraically closed complete ultrametric field `K` of characteristic zero share `q ≥ 5`
distinct small functions `a_j` up to uniform multiplicity `k : ℕ∞` with `1 ≤ k` and
`3 * (q + 4) / (2 * (q - 4)) < k`, then `f = g`. -/
theorem theorem3 [CharZero K] {q : ℕ} (hq : 5 ≤ q)
    {f g : MeromorphicFun K} (hf : ¬ f.IsConst) (hg : ¬ g.IsConst)
    (a : Fin q → WithTop (MeromorphicFun K)) (hinj : Function.Injective a)
    (hsf : ∀ j : Fin q, IsSmallFun f (a j)) (hsg : ∀ j : Fin q, IsSmallFun g (a j))
    {k : ℕ∞} (hk1 : 1 ≤ k)
    (hk_gt : ((3 * ((q : ℝ) + 4)) / (2 * ((q : ℝ) - 4)) : EReal) < (k : EReal))
    (hshare : ∀ j : Fin q, targetZeroSet f (a j) k = targetZeroSet g (a j) k) :
    f = g := by
  by_contra hfg
  let w : ℝ := ((k : ℝ≥0∞)⁻¹).toReal
  obtain ⟨S_s1, S_s2, hSs1, hSs2, hshare_bnd⟩ :=
    sharing_reducedValence_bound hq hf hg a hinj hsf hsg (fun _ ↦ k) hshare hfg
  obtain ⟨S_t1, hSt1, hth1f⟩ := theorem1 hq hf a hinj hsf
  obtain ⟨S_t2, hSt2, hth1g⟩ := theorem1 hq hg a hinj hsg
  obtain ⟨S_l1, hSl1, hlm3f⟩ := lemma3 hq hf a hinj hsf hk1
  obtain ⟨S_l2, hSl2, hlm3g⟩ := lemma3 hq hg a hinj hsg hk1
  have hq5 : (5 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hq_sub4_pos : (0 : ℝ) < (q : ℝ) - 4 := by linarith
  have hq_add4_pos : (0 : ℝ) < (q : ℝ) + 4 := by linarith
  let c : ℝ := ((q : ℝ) / 5) * (2 * ((q : ℝ) - 4) - 3 * ((q : ℝ) + 4) * w)
  have hc_pos : 0 < c := by
    dsimp only [c, w]
    cases hk : k with
    | top =>
      rw [ENat.toENNReal_top, ENNReal.inv_top, ENNReal.toReal_zero, mul_zero, sub_zero]
      positivity
    | coe n =>
      rw [hk] at hk1 hk_gt
      have hn1 : 1 ≤ n := Nat.cast_le.mp hk1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hk_real : (3 * ((q : ℝ) + 4)) / (2 * ((q : ℝ) - 4)) < (n : ℝ) := by
        have hcoe : (((3 * ((q : ℝ) + 4)) / (2 * ((q : ℝ) - 4)) : ℝ) : EReal) =
            ((3 * ((q : ℝ) + 4)) / (2 * ((q : ℝ) - 4)) : EReal) := by
          push_cast [EReal.coe_div]
          rfl
        have h' : (((3 * ((q : ℝ) + 4)) / (2 * ((q : ℝ) - 4)) : ℝ) : EReal) <
            ((n : ℝ) : EReal) := by
          rw [hcoe]
          simpa using hk_gt
        exact EReal.coe_lt_coe_iff.mp h'
      have hmul : 3 * ((q : ℝ) + 4) < (n : ℝ) * (2 * ((q : ℝ) - 4)) := by
        have := mul_lt_mul_of_pos_right hk_real (by linarith : (0 : ℝ) < 2 * ((q : ℝ) - 4))
        rwa [div_mul_cancel₀ _ (by linarith : 2 * ((q : ℝ) - 4) ≠ 0)] at this
      have hinv : 3 * ((q : ℝ) + 4) * (n : ℝ)⁻¹ < 2 * ((q : ℝ) - 4) := by
        have := mul_lt_mul_of_pos_right hmul (inv_pos.mpr hn_pos)
        calc 3 * ((q : ℝ) + 4) * (n : ℝ)⁻¹
            < (n : ℝ) * (2 * ((q : ℝ) - 4)) * (n : ℝ)⁻¹ := this
          _ = 2 * ((q : ℝ) - 4) := by field_simp
      have hw_eq : ((((n : ℕ∞) : ℝ≥0∞)⁻¹).toReal) = (n : ℝ)⁻¹ := by
        rw [ENat.toENNReal_coe, ENNReal.toReal_inv, ENNReal.toReal_natCast]
      rw [hw_eq]
      exact mul_pos (by positivity) (sub_pos.mpr hinv)
  let S₁ : ℝ → ℝ := fun r ↦ ((q : ℝ) - 4) * S_t1 r + S_s1 r + ((q : ℝ) + 4) * S_l1 r
  let S₂ : ℝ → ℝ := fun r ↦ ((q : ℝ) - 4) * S_t2 r + S_s2 r + ((q : ℝ) + 4) * S_l2 r
  have hS₁ : IsSmallError f S₁ := ((hSt1.const_mul _).add hSs1).add (hSl1.const_mul _)
  have hS₂ : IsSmallError g S₂ := ((hSt2.const_mul _).add hSs2).add (hSl2.const_mul _)
  have hcontr : ∀ᶠ r in atTop, c * (characteristic f r + characteristic g r) ≤ S₁ r + S₂ r := by
    filter_upwards [hshare_bnd, hth1f, hth1g, hlm3f, hlm3g]
      with r hr_sh hr_t1f hr_t1g hr_l3f hr_l3g
    have h1 := mul_le_mul_of_nonneg_left (add_le_add hr_t1f hr_t1g) hq_sub4_pos.le
    have h2 := mul_le_mul_of_nonneg_left (add_le_add hr_l3f hr_l3g) hq_add4_pos.le
    simp only [Finset.sum_add_distrib] at hr_sh
    have hL1 : ((q : ℝ) - 4) * (2 * (q : ℝ) / 5 * characteristic f r +
        2 * (q : ℝ) / 5 * characteristic g r) =
      ((q : ℝ) / 5) * (2 * ((q : ℝ) - 4)) * (characteristic f r + characteristic g r) := by
      ring
    have hR1 : ((q : ℝ) - 4) * ((∑ i : Fin q, targetReducedValence f (a i) r) + S_t1 r +
        ((∑ i : Fin q, targetReducedValence g (a i) r) + S_t2 r)) =
      ((q : ℝ) - 4) * ((∑ i : Fin q, targetReducedValence f (a i) r) +
        (∑ i : Fin q, targetReducedValence g (a i) r)) +
        ((q : ℝ) - 4) * S_t1 r + ((q : ℝ) - 4) * S_t2 r := by ring
    have hR2 : ((q : ℝ) + 4) * ((3 * (q : ℝ) / 5 * w * characteristic f r + S_l1 r) +
        (3 * (q : ℝ) / 5 * w * characteristic g r + S_l2 r)) =
      ((q : ℝ) / 5) * (3 * ((q : ℝ) + 4) * w) * (characteristic f r + characteristic g r) +
        ((q : ℝ) + 4) * S_l1 r + ((q : ℝ) + 4) * S_l2 r := by
      dsimp only [w]; ring
    have hc_eq : c * (characteristic f r + characteristic g r) =
        ((q : ℝ) / 5) * (2 * ((q : ℝ) - 4)) * (characteristic f r + characteristic g r) -
          ((q : ℝ) / 5) * (3 * ((q : ℝ) + 4) * w) * (characteristic f r + characteristic g r) := by
      dsimp only [c]; ring
    rw [hL1, hR1] at h1
    rw [hR2] at h2
    dsimp only [S₁, S₂]
    linarith
  exact false_of_mul_add_characteristic_le_isSmallError hf hg hc_pos hS₁ hS₂ hcontr

/-- Five-small-function uniqueness theorem ignoring multiplicities: if two nonconstant
meromorphic functions `f, g` over an algebraically closed complete ultrametric field `K` of
characteristic zero share `5` distinct small functions ignoring multiplicities, then `f = g`. -/
theorem corollary1 [CharZero K] {f g : MeromorphicFun K}
    (hf : ¬ f.IsConst) (hg : ¬ g.IsConst)
    (a : Fin 5 → WithTop (MeromorphicFun K)) (hinj : Function.Injective a)
    (hsf : ∀ j : Fin 5, IsSmallFun f (a j)) (hsg : ∀ j : Fin 5, IsSmallFun g (a j))
    (hshare : ∀ j : Fin 5, targetZeroSet f (a j) ⊤ = targetZeroSet g (a j) ⊤) :
    f = g :=
  theorem3 (le_refl 5) hf hg a hinj hsf hsg le_top (EReal.coe_lt_top _) hshare

end Section5Results

section NonVacuityPadicComplex

private theorem norm_two_padicComplex2 : ‖(2 : ℂ_[2])‖ = (1 : ℝ) / 2 := by
  have h := PadicComplex.norm_extends' 2 ((2 : ℕ) : ℚ_[2])
  rw [map_natCast, PadicComplex.coe_natCast, Padic.norm_p] at h
  simpa [one_div] using h

private noncomputable def thetaPow2Series : PowerSeries ℂ_[2] :=
  PowerSeries.mk fun n ↦ (2 : ℂ_[2]) ^ (n ^ 2)

private noncomputable def thetaPow2 : PowerSeries.IsEntire.subring ℂ_[2] :=
  ⟨thetaPow2Series, PowerSeries.IsEntire.mem_subring.mpr
    (PowerSeries.isEntire_mk_pow_sq (a := (2 : ℂ_[2])) (by rw [norm_two_padicComplex2]; norm_num))⟩

private noncomputable def thetaFun2 : MeromorphicFun ℂ_[2] :=
  ofEntire ℂ_[2] thetaPow2

private theorem thetaFun2_growth (N : ℕ) {r : ℝ} (hr : 1 ≤ r) :
    (N : ℝ) * Real.log r - ((N ^ 2 : ℕ) : ℝ) * Real.log 2 ≤ characteristic thetaFun2 r := by
  have hrpos : 0 < r := zero_lt_one.trans_le hr
  have hgn : ((1 : ℝ) / 2) ^ (N ^ 2) * r ^ N ≤ entireGaussNorm thetaPow2 r := by
    have hcoeff : ((thetaPow2 : PowerSeries ℂ_[2])).coeff N = (2 : ℂ_[2]) ^ (N ^ 2) := by
      simp [thetaPow2, thetaPow2Series]
    have hnorm : ‖(thetaPow2 : PowerSeries ℂ_[2]).coeff N‖ = ((1 : ℝ) / 2) ^ (N ^ 2) := by
      rw [hcoeff, norm_pow, norm_two_padicComplex2]
    have hle := PowerSeries.le_gaussNorm norm r (thetaPow2 : PowerSeries ℂ_[2])
      (TauCeti.PowerSeries.hasGaussNorm_of_isRestricted ((isEntire_coe thetaPow2).isRestricted r))
      N
    rw [entireGaussNorm_def, ← hnorm]
    exact hle
  have hpos : 0 < ((1 : ℝ) / 2) ^ (N ^ 2) * r ^ N := by positivity
  have hlog : Real.log (((1 : ℝ) / 2) ^ (N ^ 2) * r ^ N) ≤ Real.log (entireGaussNorm thetaPow2 r) :=
    Real.log_le_log hpos hgn
  have hpow : Real.log (((1 : ℝ) / 2) ^ (N ^ 2) * r ^ N) =
      (N : ℝ) * Real.log r - ((N ^ 2 : ℕ) : ℝ) * Real.log 2 := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, one_div,
      Real.log_inv]
    ring
  rw [characteristic_def, thetaFun2, valence_ofEntire, add_zero, proximity_def,
    gaussNorm_ofEntire thetaPow2 hrpos, Real.posLog_def]
  calc (N : ℝ) * Real.log r - ((N ^ 2 : ℕ) : ℝ) * Real.log 2
      = Real.log (((1 : ℝ) / 2) ^ (N ^ 2) * r ^ N) := hpow.symm
    _ ≤ Real.log (entireGaussNorm thetaPow2 r) := hlog
    _ ≤ max 0 (Real.log (entireGaussNorm thetaPow2 r)) := le_max_right _ _

private theorem thetaFun2_not_isConst : ¬ thetaFun2.IsConst := by
  rw [isConst_def]
  rintro ⟨c, hc⟩
  let r : ℝ := Real.exp (Real.posLog ‖c‖ + 2)
  have hr1 : 1 ≤ r := Real.one_le_exp (by linarith [Real.posLog_nonneg (x := ‖c‖)])
  have hrpos : 0 < r := zero_lt_one.trans_le hr1
  have h1 := thetaFun2_growth 1 hr1
  rw [hc, characteristic_algebraMap c hrpos, Nat.cast_one, one_mul, one_pow,
    Nat.cast_one, one_mul] at h1
  dsimp only [r] at h1
  rw [Real.log_exp] at h1
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (zero_lt_two' ℝ)]
  linarith

private theorem isSmallFun_thetaFun2_coord :
    IsSmallFun thetaFun2 ((coord ℂ_[2] : MeromorphicFun ℂ_[2]) : WithTop _) := by
  rw [isSmallFun_coe_iff, isSmallError_def, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / c)
  have hNpos : (0 : ℝ) < (N : ℝ) := (div_pos zero_lt_two hc).trans hN
  have hMc : 1 ≤ c * ((N : ℝ) / 2) := by
    have := mul_lt_mul_of_pos_left hN hc
    rw [mul_div_cancel₀ _ hc.ne'] at this
    linarith
  let C : ℝ := ((N ^ 2 : ℕ) : ℝ) * Real.log 2
  let R : ℝ := Real.exp (max 0 (2 * C / (N : ℝ)))
  filter_upwards [Filter.eventually_ge_atTop R] with r hr
  have hR1 : 1 ≤ R := Real.one_le_exp (le_max_left _ _)
  have hr1 : 1 ≤ r := hR1.trans hr
  have hlog_ge : 2 * C / (N : ℝ) ≤ Real.log r := by
    have hlog := Real.log_le_log (zero_lt_one.trans_le hR1) hr
    dsimp only [R] at hlog
    rw [Real.log_exp] at hlog
    exact (le_max_right _ _).trans hlog
  have hC_le : C ≤ ((N : ℝ) / 2) * Real.log r := by
    have := mul_le_mul_of_nonneg_left hlog_ge hNpos.le
    calc C = (N : ℝ) * (2 * C / (N : ℝ)) / 2 := by field_simp
      _ ≤ (N : ℝ) * Real.log r / 2 := by linarith
      _ = ((N : ℝ) / 2) * Real.log r := by ring
  have hch := thetaFun2_growth N hr1
  have hch_pos : 0 ≤ characteristic thetaFun2 r := characteristic_nonneg thetaFun2 hr1
  have hhalf : ((N : ℝ) / 2) * Real.log r ≤ characteristic thetaFun2 r := by
    dsimp only [C] at hC_le
    linarith
  rw [characteristic_coord hr1, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hr1),
    Real.norm_eq_abs, abs_of_nonneg hch_pos]
  calc Real.log r = 1 * Real.log r := (one_mul _).symm
    _ ≤ (c * ((N : ℝ) / 2)) * Real.log r :=
        mul_le_mul_of_nonneg_right hMc (Real.log_nonneg hr1)
    _ = c * (((N : ℝ) / 2) * Real.log r) := mul_assoc _ _ _
    _ ≤ c * characteristic thetaFun2 r := mul_le_mul_of_nonneg_left hhalf hc.le

/-- Joint-satisfiability witness over `ℂ_[2]` (`PadicComplex 2`): the transcendental entire
function `thetaFun2(z) = ∑ 2^(n^2) z^n` together with five distinct small targets mixing `⊤`,
constants `0, 1, 2`, and the nonconstant coordinate `coord` jointly inhabit the hypotheses of
`lemma1`, `theorem1`, `lemma3`, `theorem2`, `theorem3`, and `corollary1`. -/
theorem witness_padicComplex2_small_targets_and_uniform :
    ∃ (f : MeromorphicFun ℂ_[2]) (a : Fin 5 → WithTop (MeromorphicFun ℂ_[2])),
      ¬ f.IsConst ∧
      Function.Injective a ∧
      (∀ i : Fin 5, IsSmallFun f (a i)) ∧
      ((∑ _ : Fin 5, (((((25 : ℕ∞) : ℝ≥0∞) + 1)⁻¹).toReal)) <
        (2 * (5 : ℝ) * ((5 : ℝ) - 4)) / (5 * ((5 : ℝ) + 4))) ∧
      (((3 * ((5 : ℝ) + 4)) / (2 * ((5 : ℝ) - 4)) : EReal) < ((14 : ℕ∞) : EReal)) ∧
      (∃ S : ℝ → ℝ, IsSmallError f S ∧ ∀ᶠ r in atTop,
        2 * characteristic f r ≤ (∑ i : Fin 5, targetReducedValence f (a i) r) + S r) ∧
      (∃ S : ℝ → ℝ, IsSmallError f S ∧ ∀ᶠ r in atTop,
        (∑ i : Fin 5, targetReducedValenceGT f (a i) (14 : ℕ∞) r) ≤
          (3 * (5 : ℝ) / 5) * ((((14 : ℕ∞) : ℝ≥0∞)⁻¹).toReal) * characteristic f r + S r) := by
  let a : Fin 5 → WithTop (MeromorphicFun ℂ_[2]) := fun i ↦
    match i.1 with
    | 0 => ⊤
    | 1 => (0 : MeromorphicFun ℂ_[2])
    | 2 => (1 : MeromorphicFun ℂ_[2])
    | 3 => (algebraMap ℂ_[2] (MeromorphicFun ℂ_[2]) 2 : MeromorphicFun ℂ_[2])
    | _ => (coord ℂ_[2] : MeromorphicFun ℂ_[2])
  have hinj : Function.Injective a := by
    have hc_ne : ∀ c : ℂ_[2], algebraMap ℂ_[2] (MeromorphicFun ℂ_[2]) c ≠ coord ℂ_[2] := fun c h ↦
      not_isConst_coord (isConst_def.mpr ⟨c, h.symm⟩)
    have h01 : (0 : MeromorphicFun ℂ_[2]) ≠ 1 := zero_ne_one
    have h02 : (0 : MeromorphicFun ℂ_[2]) ≠ algebraMap ℂ_[2] (MeromorphicFun ℂ_[2]) 2 := by
      rw [← map_zero (algebraMap ℂ_[2] (MeromorphicFun ℂ_[2]))]
      exact algebraMap_injective.ne (by norm_num)
    have h12 : (1 : MeromorphicFun ℂ_[2]) ≠ algebraMap ℂ_[2] (MeromorphicFun ℂ_[2]) 2 := by
      rw [← map_one (algebraMap ℂ_[2] (MeromorphicFun ℂ_[2]))]
      exact algebraMap_injective.ne (by norm_num)
    have h0z : (0 : MeromorphicFun ℂ_[2]) ≠ coord ℂ_[2] := by
      rw [← map_zero (algebraMap ℂ_[2] (MeromorphicFun ℂ_[2]))]; exact hc_ne 0
    have h1z : (1 : MeromorphicFun ℂ_[2]) ≠ coord ℂ_[2] := by
      rw [← map_one (algebraMap ℂ_[2] (MeromorphicFun ℂ_[2]))]; exact hc_ne 1
    have h2z := hc_ne 2
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [a] at hij
    all_goals try rfl
    all_goals try exact absurd hij WithTop.top_ne_coe
    all_goals try exact absurd hij WithTop.coe_ne_top
    all_goals rw [WithTop.coe_inj] at hij
    all_goals first
      | exact absurd hij h01
      | exact absurd hij h02
      | exact absurd hij h12
      | exact absurd hij h0z
      | exact absurd hij h1z
      | exact absurd hij h2z
      | exact absurd hij.symm h01
      | exact absurd hij.symm h02
      | exact absurd hij.symm h12
      | exact absurd hij.symm h0z
      | exact absurd hij.symm h1z
      | exact absurd hij.symm h2z
  have hsmall : ∀ i : Fin 5, IsSmallFun thetaFun2 (a i) := by
    intro i
    fin_cases i <;> simp only [a]
    · exact isSmallFun_top thetaFun2
    · exact isSmallFun_zero thetaFun2
    · exact isSmallFun_one thetaFun2_not_isConst
    · exact isSmallFun_algebraMap thetaFun2_not_isConst 2
    · exact isSmallFun_thetaFun2_coord
  have hk_gt : ((3 * ((5 : ℝ) + 4)) / (2 * ((5 : ℝ) - 4)) : EReal) < ((14 : ℕ∞) : EReal) := by
    have hcoe : (((3 * ((5 : ℝ) + 4)) / (2 * ((5 : ℝ) - 4)) : ℝ) : EReal) =
        ((3 * ((5 : ℝ) + 4)) / (2 * ((5 : ℝ) - 4)) : EReal) := by
      push_cast [EReal.coe_div]; rfl
    rw [← hcoe]
    have hnat : ((14 : ℕ∞) : EReal) = ((14 : ℝ) : EReal) := by norm_cast
    rw [hnat, EReal.coe_lt_coe_iff]
    norm_num
  have hsum2 : (∑ _ : Fin 5, (((((25 : ℕ∞) : ℝ≥0∞) + 1)⁻¹).toReal)) <
      (2 * (5 : ℝ) * ((5 : ℝ) - 4)) / (5 * ((5 : ℝ) + 4)) := by
    simp
    norm_num
  exact ⟨thetaFun2, a, thetaFun2_not_isConst, hinj, hsmall, hsum2, hk_gt,
    lemma1 thetaFun2_not_isConst a hinj hsmall,
    lemma3 (le_refl 5) thetaFun2_not_isConst a hinj hsmall (by norm_cast : (1 : ℕ∞) ≤ 14)⟩

/-- Joint-satisfiability witness for `lemma2` with two distinct nonconstant meromorphic functions
over `ℂ_[2]`: `f = coord ^ 2` and `g = (coord ^ 2)⁻¹` share the four targets `{0, ⊤, 1, -1}` at
levels `(1, 1, ⊤, ⊤)`. -/
theorem witness_padicComplex2_lemma2_distinct :
    ∃ (f g : MeromorphicFun ℂ_[2]) (a : Fin 4 → WithTop (MeromorphicFun ℂ_[2]))
      (k : Fin 4 → ℕ∞),
      ¬ f.IsConst ∧ ¬ g.IsConst ∧ f ≠ g ∧ Function.Injective a ∧
      (∀ j : Fin 4, 1 ≤ k j) ∧
      (∀ j : Fin 4, IsSmallFun f (a j)) ∧ (∀ j : Fin 4, IsSmallFun g (a j)) ∧
      (∀ j : Fin 4, targetZeroSet f (a j) (k j) = targetZeroSet g (a j) (k j)) := by
  let f : MeromorphicFun ℂ_[2] := (coord ℂ_[2]) ^ 2
  let g : MeromorphicFun ℂ_[2] := ((coord ℂ_[2]) ^ 2)⁻¹
  let a : Fin 4 → WithTop (MeromorphicFun ℂ_[2]) := fun j ↦
    match j.1 with
    | 0 => (0 : MeromorphicFun ℂ_[2])
    | 1 => ⊤
    | 2 => (1 : MeromorphicFun ℂ_[2])
    | _ => (-1 : MeromorphicFun ℂ_[2])
  let k : Fin 4 → ℕ∞ := fun j ↦
    match j.1 with
    | 0 => 1
    | 1 => 1
    | _ => ⊤
  have hnot_const : ∀ u : MeromorphicFun ℂ_[2], ¬ u.IsConst → ¬ u⁻¹.IsConst := by
    intro u hu huc
    rcases isConst_def.mp huc with ⟨c, hc⟩
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [map_zero, inv_eq_zero] at hc
      exact hu (hc ▸ isConst_zero)
    exact hu (isConst_def.mpr ⟨c⁻¹, by rw [← inv_inv u, hc, ← map_inv₀]⟩)
  have hf_nc : ¬ f.IsConst := by
    rw [isConst_def]
    rintro ⟨c, hc⟩
    have hch := congrArg (fun u ↦ characteristic u (Real.exp (Real.posLog ‖c‖ + 1))) hc
    have hr1 : (1 : ℝ) ≤ Real.exp (Real.posLog ‖c‖ + 1) :=
      Real.one_le_exp (by linarith [Real.posLog_nonneg (x := ‖c‖)])
    rw [characteristic_pow _ _ hr1, characteristic_coord hr1, Real.log_exp,
      characteristic_algebraMap c (zero_lt_one.trans_le hr1)] at hch
    norm_num at hch
    linarith [Real.posLog_nonneg (x := ‖c‖)]
  have hg_nc : ¬ g.IsConst := hnot_const f hf_nc
  have hfg : f ≠ g := by
    intro heq
    have hg2 := congrArg (fun u ↦ gaussNorm u 2) heq
    rw [gaussNorm_pow _ 2 (by norm_num), gaussNorm_inv _ (by norm_num),
      gaussNorm_pow _ 2 (by norm_num), gaussNorm_coord (by norm_num)] at hg2
    norm_num at hg2
  have hinj : Function.Injective a := by
    have h01 : (0 : MeromorphicFun ℂ_[2]) ≠ 1 := zero_ne_one
    have h0n1 : (0 : MeromorphicFun ℂ_[2]) ≠ -1 := by
      rw [← map_zero (algebraMap ℂ_[2] (MeromorphicFun ℂ_[2])),
        ← map_one (algebraMap ℂ_[2] (MeromorphicFun ℂ_[2])), ← map_neg]
      exact algebraMap_injective.ne (by norm_num)
    have h1n1 : (1 : MeromorphicFun ℂ_[2]) ≠ -1 := by
      rw [← map_one (algebraMap ℂ_[2] (MeromorphicFun ℂ_[2])), ← map_neg]
      exact algebraMap_injective.ne (by norm_num)
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [a] at hij
    all_goals try rfl
    all_goals try exact absurd hij WithTop.top_ne_coe
    all_goals try exact absurd hij WithTop.coe_ne_top
    all_goals rw [WithTop.coe_inj] at hij
    all_goals first
      | exact absurd hij h01
      | exact absurd hij h0n1
      | exact absurd hij h1n1
      | exact absurd hij.symm h01
      | exact absurd hij.symm h0n1
      | exact absurd hij.symm h1n1
  have hf0 : f ≠ 0 := fun h ↦ hf_nc (h ▸ isConst_zero)
  have hdiv_coord0 : divOrder (coord ℂ_[2]) 0 = 1 := by
    let xEnt : PowerSeries.IsEntire.subring ℂ_[2] :=
      ⟨PowerSeries.X, PowerSeries.IsEntire.mem_subring.mpr PowerSeries.isEntire_X⟩
    have hx_ne : xEnt ≠ 0 := fun h0 ↦ by
      have hc := congrArg (fun u : PowerSeries.IsEntire.subring ℂ_[2] ↦
        PowerSeries.coeff 1 (u : ℂ_[2]⟦X⟧)) h0
      simp [xEnt] at hc
    have hord : entireOrder xEnt 0 = 1 := by
      rw [entireOrder_def]
      change (PowerSeries.taylor (0 : ℂ_[2]) PowerSeries.X).order.toNat = 1
      have ht : PowerSeries.taylor (0 : ℂ_[2]) PowerSeries.X = PowerSeries.X := by
        ext n
        rw [PowerSeries.coeff_taylor]
        cases n with
        | zero => simp
        | succ n =>
          cases n with
          | zero => simp [PowerSeries.coeff_X]
          | succ n =>
            have hdn : PowerSeries.hasseDeriv (n + 2) (PowerSeries.X : ℂ_[2]⟦X⟧) = 0 := by
              ext m
              rw [PowerSeries.coeff_hasseDeriv]
              have hne : m + (n + 2) ≠ 1 := by omega
              simp [PowerSeries.coeff_X, hne]
            simp [hdn, PowerSeries.coeff_X]
      rw [ht, PowerSeries.order_X]
      rfl
    rw [coord_def, divOrder_ofEntire hx_ne, hord]
    rfl
  have hdiv_coord_ne {z : ℂ_[2]} (hz : z ≠ 0) : divOrder (coord ℂ_[2]) z = 0 := by
    let xEnt : PowerSeries.IsEntire.subring ℂ_[2] :=
      ⟨PowerSeries.X, PowerSeries.IsEntire.mem_subring.mpr PowerSeries.isEntire_X⟩
    have hx_ne : xEnt ≠ 0 := fun h0 ↦ by
      have hc := congrArg (fun u : PowerSeries.IsEntire.subring ℂ_[2] ↦
        PowerSeries.coeff 1 (u : ℂ_[2]⟦X⟧)) h0
      simp [xEnt] at hc
    have hord : entireOrder xEnt z = 0 := by
      rw [entireOrder_eq_zero_iff hx_ne z]
      simpa [xEnt] using hz
    rw [coord_def, divOrder_ofEntire hx_ne, hord]
    rfl
  have hdiv_f0 : divOrder f 0 = 2 := by
    rw [show f = (coord ℂ_[2]) ^ 2 from rfl, divOrder_pow, hdiv_coord0]; ring
  have hdiv_f_ne {z : ℂ_[2]} (hz : z ≠ 0) : divOrder f z = 0 := by
    rw [show f = (coord ℂ_[2]) ^ 2 from rfl, divOrder_pow, hdiv_coord_ne hz, mul_zero]
  have hpole_f_all (z : ℂ_[2]) : poleOrder f z = 0 := by
    dsimp [f]
    rw [coord_def, ← map_pow]
    exact poleOrder_ofEntire _ z
  have hpole_finv (z : ℂ_[2]) : poleOrder f⁻¹ z ≤ 1 → poleOrder f⁻¹ z = 0 := by
    intro hle
    rcases eq_or_ne z 0 with rfl | hz
    · have hp : poleOrder f⁻¹ 0 = 2 := by rw [poleOrder_def, divOrder_inv, hdiv_f0]; rfl
      omega
    · have hp : poleOrder f⁻¹ z = 0 := by
        rw [poleOrder_def, divOrder_inv, hdiv_f_ne hz]; rfl
      exact hp
  have hshare : ∀ j : Fin 4, targetZeroSet f (a j) (k j) = targetZeroSet g (a j) (k j) := by
    intro j
    fin_cases j <;> simp only [a, k]
    · ext z
      simp only [mem_targetZeroSet_iff, targetRecip_coe, sub_zero]
      rw [show g = f⁻¹ from rfl, inv_inv]
      constructor
      · rintro ⟨hzp, hle⟩
        have hle' : poleOrder f⁻¹ z ≤ 1 := Nat.cast_le.mp hle
        exact absurd (hpole_finv z hle') hzp.ne'
      · rintro ⟨hzp, _⟩
        rw [hpole_f_all z] at hzp
        exact absurd hzp (lt_irrefl 0)
    · ext z
      simp only [mem_targetZeroSet_iff, targetRecip_top]
      rw [show g = f⁻¹ from rfl]
      constructor
      · rintro ⟨hzp, _⟩
        rw [hpole_f_all z] at hzp
        exact absurd hzp (lt_irrefl 0)
      · rintro ⟨hzp, hle⟩
        have hle' : poleOrder f⁻¹ z ≤ 1 := Nat.cast_le.mp hle
        exact absurd (hpole_finv z hle') hzp.ne'
    · ext z
      simp only [mem_targetZeroSet_top_iff, targetRecip_coe, poleOrder_inv]
      have hfac : g - 1 = -(f⁻¹ * (f - 1)) := by rw [show g = f⁻¹ from rfl]; field_simp; ring
      rw [hfac, zeroOrder_neg]
      rcases eq_or_ne z 0 with rfl | hz
      · have h0a : zeroOrder (f - 1) 0 = 0 := by
          have hdiv : divOrder (f - 1) 0 = 0 := by
            rw [divOrder_sub_eq_min hf0 one_ne_zero 0 (by rw [divOrder_one, hdiv_f0]; omega),
              divOrder_one, hdiv_f0]; rfl
          rw [zeroOrder_def, hdiv]; rfl
        have h0b : zeroOrder (f⁻¹ * (f - 1)) 0 = 0 := by
          have hdiv : divOrder (f⁻¹ * (f - 1)) 0 = -2 := by
            rw [divOrder_mul (inv_ne_zero hf0)
              (fun h ↦ hf_nc (isConst_def.mpr ⟨1, by simpa using sub_eq_zero.mp h⟩)) 0,
              divOrder_inv, hdiv_f0]
            have hdiv1 : divOrder (f - 1) 0 = 0 := by
              rw [divOrder_sub_eq_min hf0 one_ne_zero 0 (by rw [divOrder_one, hdiv_f0]; omega),
                divOrder_one, hdiv_f0]; rfl
            rw [hdiv1, add_zero]
          rw [zeroOrder_def, hdiv]; rfl
        rw [h0a, h0b]
      · have hdf : divOrder f⁻¹ z = 0 := by rw [divOrder_inv, hdiv_f_ne hz, neg_zero]
        have hmul : divOrder (f⁻¹ * (f - 1)) z = divOrder (f - 1) z := by
          rw [divOrder_mul (inv_ne_zero hf0)
            (fun h ↦ hf_nc (isConst_def.mpr ⟨1, by simpa using sub_eq_zero.mp h⟩)) z,
            hdf, zero_add]
        simp only [zeroOrder_def, hmul]
    · ext z
      simp only [mem_targetZeroSet_top_iff, targetRecip_coe, poleOrder_inv, sub_neg_eq_add]
      have hfac : g + 1 = f⁻¹ * (f + 1) := by rw [show g = f⁻¹ from rfl]; field_simp; ring
      rw [hfac]
      rcases eq_or_ne z 0 with rfl | hz
      · have h0a : zeroOrder (f + 1) 0 = 0 := by
          have hdiv : divOrder (f + 1) 0 = 0 := by
            rw [divOrder_add_eq_min hf0 one_ne_zero 0 (by rw [divOrder_one, hdiv_f0]; omega),
              divOrder_one, hdiv_f0]; rfl
          rw [zeroOrder_def, hdiv]; rfl
        have h0b : zeroOrder (f⁻¹ * (f + 1)) 0 = 0 := by
          have hdiv : divOrder (f⁻¹ * (f + 1)) 0 = -2 := by
            rw [divOrder_mul (inv_ne_zero hf0)
              (fun h ↦ hf_nc (isConst_def.mpr ⟨-1, by simpa using eq_neg_of_add_eq_zero_left h⟩)) 0,
              divOrder_inv, hdiv_f0]
            have hdiv1 : divOrder (f + 1) 0 = 0 := by
              rw [divOrder_add_eq_min hf0 one_ne_zero 0 (by rw [divOrder_one, hdiv_f0]; omega),
                divOrder_one, hdiv_f0]; rfl
            rw [hdiv1, add_zero]
          rw [zeroOrder_def, hdiv]; rfl
        rw [h0a, h0b]
      · have hdf : divOrder f⁻¹ z = 0 := by rw [divOrder_inv, hdiv_f_ne hz, neg_zero]
        have hmul : divOrder (f⁻¹ * (f + 1)) z = divOrder (f + 1) z := by
          rw [divOrder_mul (inv_ne_zero hf0)
            (fun h ↦ hf_nc (isConst_def.mpr ⟨-1, by simpa using eq_neg_of_add_eq_zero_left h⟩)) z,
            hdf, zero_add]
        simp only [zeroOrder_def, hmul]
  refine ⟨f, g, a, k, hf_nc, hg_nc, hfg, hinj, ?_, ?_, ?_, hshare⟩
  · intro j; fin_cases j <;> simp only [k] <;> simp
  · intro j; fin_cases j <;> simp only [a]
    · exact isSmallFun_zero f
    · exact isSmallFun_top f
    · exact isSmallFun_one hf_nc
    · exact (isSmallFun_one hf_nc).neg
  · intro j; fin_cases j <;> simp only [a]
    · exact isSmallFun_zero g
    · exact isSmallFun_top g
    · exact isSmallFun_one hg_nc
    · exact (isSmallFun_one hg_nc).neg

end NonVacuityPadicComplex

end Papers.arxiv_2111_08917
