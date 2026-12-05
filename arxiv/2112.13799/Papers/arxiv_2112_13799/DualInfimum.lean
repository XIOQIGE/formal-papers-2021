module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John J. F. Fournier, Dean Vrecko, "Minimal
   Fourier majorants in $L^p$", arXiv:2112.13799, https://arxiv.org/abs/2112.13799. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_13799.PartialMajorants

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Fourier.Uniqueness
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.UniformConvex

/-!
# Dual Infimum $K_p(c)$, Lemma `\ref{th:norm}`, and Corollary `\ref{th:classical}`

Formalizes the variational duality characterization of $L^p$ partial majorants via $K_p(c)$ in
Section 2 (L1410–1757) of John J. F. Fournier and Dean Vrecko,
*"Minimal Fourier majorants in $L^p$"* (`arXiv:2112.13799`, 2021-12-24).

## Main declarations

* `lemma_th_norm`: Lemma `\ref{th:norm}` (existence iff `0 < Kp p c`, minimal norm `1 / Kp p c`,
  dual factorization `Kp(c)^{-p'} LpPowDual q h`, support, and slackness).
* `corollary_th_classical`: Corollary `\ref{th:classical}` deduced from `lemma_th_norm` (covering
  both nontrivial and `c ≡ 0` cases).

## Formalization Notes

See `README.md#formalization-notes` and `Errata.lean` for the rescaling exponents in the
proof of Lemma `\ref{th:norm}` (L1717–1755); the corrected rescaling factor `Kp p c ^ (-q)`
(`p' = q`) is proved here.
-/

@[expose] public section

open MeasureTheory Filter Metric
open scoped ENNReal Topology ComplexConjugate

namespace Papers.arxiv_2112_13799

section LemmaNorm

private def rsetLp (T : ℝ) [Fact (0 < T)] (q : ℝ) (c : ℤ → ℂ) :
    Set (Lp ℂ (ENNReal.ofReal q) (AddCircle.haarAddCircle (T := T))) :=
  {gLp | ∃ g ∈ RSet T c, ∃ hm : MemLp g (ENNReal.ofReal q) AddCircle.haarAddCircle,
    gLp = hm.toLp g}

variable {T : ℝ} [Fact (0 < T)]

private lemma summable_norm_mul_re_fourierCoeff (c : ℤ → ℂ) {g : AddCircle T → ℂ}
    (hg : IsTrigPoly g) :
    Summable fun n : ℤ ↦ ‖c n‖ * (fourierCoeff g n).re := by
  refine summable_of_ne_finset_zero (s := hg.finite_support_fourierCoeff.toFinset) fun n hn ↦ ?_
  have h0 : fourierCoeff g n = 0 := by
    by_contra hne
    exact hn ((Set.Finite.mem_toFinset _).mpr hne)
  rw [h0, Complex.zero_re, mul_zero]

private lemma rset_nonempty {c : ℤ → ℂ} (hc : ∃ n : ℤ, c n ≠ 0) : (RSet T c).Nonempty := by
  obtain ⟨n₀, hn₀⟩ := hc
  let a : ℂ := ((‖c n₀‖⁻¹ : ℝ) : ℂ)
  let g₀ : AddCircle T → ℂ := AddCircle.trigExpSum {n₀} (fun _ ↦ a)
  have hg₀_coeff : ∀ n : ℤ, fourierCoeff g₀ n = if n = n₀ then a else 0 := fun n ↦ by
    simp [g₀, AddCircle.fourierCoeff_trigExpSum]
  refine ⟨g₀, isTrigPoly_trigExpSum _ _, fun n ↦ ?_, fun n hn ↦ ?_, ?_⟩
  · rw [hg₀_coeff n]
    split_ifs
    · simp only [a, Complex.ofReal_im, Complex.ofReal_re]
      exact ⟨trivial, inv_nonneg.mpr (norm_nonneg _)⟩
    · simp
  · rw [hg₀_coeff n]
    split_ifs with hne
    · exfalso; exact hn₀ (hne ▸ hn)
    · rfl
  · have heq : (fun n : ℤ ↦ ‖c n‖ * (fourierCoeff g₀ n).re) =
        fun n : ℤ ↦ if n = n₀ then ‖c n₀‖ * ‖c n₀‖⁻¹ else 0 := by
      ext n
      rw [hg₀_coeff n]
      split_ifs with hne
      · subst hne; simp [a]
      · simp
    rw [heq, tsum_ite_eq, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hn₀)]

private lemma tsum_norm_mul_re_eq_integral_of_rset {c : ℤ → ℂ} {g E : AddCircle T → ℂ}
    (hg : g ∈ RSet T c) (hE : IsPartialMajorant c E) :
    (∑' n : ℤ, ‖c n‖ * (fourierCoeff g n).re) ≤
      (∫ x, g x * starRingEnd ℂ (E x) ∂AddCircle.haarAddCircle).re := by
  rcases hg with ⟨hg_trig, hg_nn, hg_supp, _⟩
  let S : Finset ℤ := hg_trig.finite_support_fourierCoeff.toFinset
  have hsupp : ∀ n, n ∉ S → fourierCoeff g n = 0 := fun n hn ↦ by
    by_contra hne
    exact hn ((Set.Finite.mem_toFinset _).mpr hne)
  have htsum_eq : (∑' n : ℤ, ‖c n‖ * (fourierCoeff g n).re) =
      ∑ n ∈ S, ‖c n‖ * (fourierCoeff g n).re :=
    tsum_eq_sum fun n hn ↦ by rw [hsupp n hn, Complex.zero_re, mul_zero]
  have hg_sum : g = AddCircle.trigExpSum S (fourierCoeff g) := by
    have hcoeff : ∀ n : ℤ,
        fourierCoeff (AddCircle.trigExpSum (T := T) S (fourierCoeff g)) n = fourierCoeff g n :=
      fun n ↦ by
      rw [AddCircle.fourierCoeff_trigExpSum (T := T)]
      split_ifs with hn
      · rfl
      · exact (hsupp n hn).symm
    have hae : (AddCircle.trigExpSum S (fourierCoeff g)) =ᵐ[AddCircle.haarAddCircle] g :=
      (AddCircle.integrable_trigExpSum S (fourierCoeff g)).ae_eq_of_forall_fourierCoeff_eq
        hg_trig.integrable hcoeff
    exact (Measure.eq_of_ae_eq hae (AddCircle.continuous_trigExpSum S (fourierCoeff g))
      hg_trig.continuous).symm
  have hint_eq : (∫ x, g x * starRingEnd ℂ (E x) ∂AddCircle.haarAddCircle) =
      ∑ n ∈ S, fourierCoeff g n * starRingEnd ℂ (fourierCoeff E n) := by
    have heq : (fun x ↦ g x * starRingEnd ℂ (E x)) =
        fun x ↦ ∑ n ∈ S, fourierCoeff g n * (fourier n x * starRingEnd ℂ (E x)) := by
      ext x
      conv_lhs => rw [hg_sum, AddCircle.trigExpSum_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      ring
    rw [heq, integral_finsetSum S]
    · refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [integral_const_mul]
      congr 1
      rw [fourierCoeff, ← integral_conj]
      congr 1 with x
      simp [smul_eq_mul]
    · intro n _
      exact ((((memLp_conj (memLp_one_iff_integrable.mpr hE.1)).integrable le_rfl).fourier_smul
        n).congr (ae_of_all _ fun x ↦ by simp [smul_eq_mul])).const_mul _
  rw [htsum_eq, hint_eq, Complex.re_sum]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  by_cases hcn : c n = 0
  · rw [hg_supp n hcn, Complex.zero_re, zero_mul, Complex.zero_re, mul_zero]
  · have hg_im := (hg_nn n).1
    have hg_re := (hg_nn n).2
    have hE_im := (hE.2 n hcn).1
    have hE_re := (hE.2 n hcn).2
    rw [Complex.mul_re, Complex.conj_re, Complex.conj_im, hg_im, hE_im]
    simp only [neg_zero, mul_zero, sub_zero]
    rw [mul_comm (fourierCoeff g n).re]
    exact mul_le_mul_of_nonneg_right hE_re hg_re

private lemma trigExpSum_add_smul_fourier {c : ℤ → ℂ} {g : AddCircle T → ℂ} (hg : g ∈ RSet T c)
    {n : ℤ} (hn : c n ≠ 0) {r : ℝ} (hpos : 0 < 1 + r * ‖c n‖)
    (hre : 0 ≤ (fourierCoeff g n).re + r) :
    (fun x ↦ (((1 + r * ‖c n‖)⁻¹ : ℝ) : ℂ) * (g x + (r : ℂ) * fourier n x)) ∈ RSet T c := by
  rcases hg with ⟨⟨S, d, rfl⟩, hg_nn, hg_supp, hg_sum⟩
  let scale : ℝ := (1 + r * ‖c n‖)⁻¹
  have hscale_pos : 0 < scale := inv_pos.mpr hpos
  let d' : ℤ → ℂ := fun k ↦
    (scale : ℂ) * ((if k ∈ S then d k else 0) + (if k = n then (r : ℂ) else 0))
  have hfun : (fun x : AddCircle T ↦ (scale : ℂ) *
      (AddCircle.trigExpSum S d x + (r : ℂ) * fourier n x)) =
      AddCircle.trigExpSum (insert n S) d' := by
    ext x
    rw [AddCircle.trigExpSum_apply, AddCircle.trigExpSum_apply]
    have hadd_sum : (∑ k ∈ insert n S, d' k * fourier (T := T) k x) =
        (∑ k ∈ insert n S, (scale : ℂ) * ((if k ∈ S then d k else 0) * fourier (T := T) k x)) +
          (∑ k ∈ insert n S,
            (scale : ℂ) * ((if k = n then (r : ℂ) else 0) * fourier (T := T) k x)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [d']
      ring
    have hs1 : (∑ k ∈ insert n S, (scale : ℂ) *
          ((if k ∈ S then d k else 0) * fourier (T := T) k x)) =
        (scale : ℂ) * ∑ k ∈ S, d k * fourier (T := T) k x := by
      rw [← Finset.mul_sum]
      congr 1
      rw [← Finset.sum_subset (Finset.subset_insert n S) (fun k _ hkS ↦ by simp [hkS])]
      refine Finset.sum_congr rfl fun k hk ↦ by simp [hk]
    have hs2 : (∑ k ∈ insert n S, (scale : ℂ) *
          ((if k = n then (r : ℂ) else 0) * fourier (T := T) k x)) =
        (scale : ℂ) * ((r : ℂ) * fourier (T := T) n x) := by
      rw [← Finset.mul_sum]
      congr 1
      have hite : ∀ k : ℤ, (if k = n then (r : ℂ) else 0) * fourier (T := T) k x =
          if k = n then (r : ℂ) * fourier (T := T) n x else 0 := fun k ↦ by
        split_ifs with hkn
        · subst hkn; rfl
        · exact zero_mul _
      simp_rw [hite]
      rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_insert_self n S) h)]
    rw [hadd_sum, hs1, hs2, ← mul_add]
  rw [hfun]
  have hcoeff : ∀ k : ℤ,
      fourierCoeff (AddCircle.trigExpSum (T := T) (insert n S) d') k =
        (scale : ℂ) * (fourierCoeff (AddCircle.trigExpSum (T := T) S d) k +
          if k = n then (r : ℂ) else 0) := fun k ↦ by
    rw [AddCircle.fourierCoeff_trigExpSum (T := T), AddCircle.fourierCoeff_trigExpSum (T := T)]
    dsimp only [d']
    by_cases hkS : k ∈ S
    · simp [Finset.mem_insert_of_mem hkS, hkS]
    · by_cases hkn : k = n
      · subst hkn; simp [hkS]
      · simp [hkS, hkn]
  refine ⟨isTrigPoly_trigExpSum _ _, fun k ↦ ?_, fun k hk ↦ ?_, ?_⟩
  · rw [hcoeff k]
    have hg_im := (hg_nn k).1
    have hg_re := (hg_nn k).2
    by_cases hkn : k = n
    · subst hkn
      simp only [↓reduceIte, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
        hg_im, add_zero, mul_zero, zero_mul, Complex.mul_re, Complex.add_re, sub_zero]
      exact ⟨trivial, mul_nonneg hscale_pos.le hre⟩
    · simp only [hkn, ↓reduceIte, add_zero, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        hg_im, mul_zero, zero_mul, add_zero, Complex.mul_re, sub_zero]
      exact ⟨trivial, mul_nonneg hscale_pos.le hg_re⟩
  · rw [hcoeff k]
    have hkne : k ≠ n := fun h ↦ hn (h ▸ hk)
    rw [hg_supp k hk, ite_eq_right_iff.mpr fun h ↦ absurd h hkne, add_zero, mul_zero]
  · have heq : (fun k : ℤ ↦
        ‖c k‖ * (fourierCoeff (AddCircle.trigExpSum (T := T) (insert n S) d') k).re) =
        fun k : ℤ ↦ scale * (‖c k‖ * (fourierCoeff (AddCircle.trigExpSum (T := T) S d) k).re) +
          if k = n then scale * (‖c n‖ * r) else 0 := by
      ext k
      rw [hcoeff k]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.add_re]
      split_ifs with hkn
      · subst hkn; rw [Complex.ofReal_re]; ring
      · rw [Complex.zero_re, add_zero]; ring
    rw [heq]
    have hs1 : Summable (fun k : ℤ ↦
        scale * (‖c k‖ * (fourierCoeff (AddCircle.trigExpSum (T := T) S d) k).re)) :=
      (summable_norm_mul_re_fourierCoeff c (isTrigPoly_trigExpSum S d)).mul_left scale
    have hs2 : Summable (fun k : ℤ ↦ if k = n then scale * (‖c n‖ * r) else 0) :=
      summable_of_ne_finset_zero (s := {n}) fun k hk ↦ by simp_all
    rw [hs1.tsum_add hs2, tsum_mul_left, hg_sum, tsum_ite_eq]
    dsimp only [scale]
    field_simp [hpos.ne']

private lemma rsetLp_convex {q : ℝ} (c : ℤ → ℂ) :
    Convex ℝ (rsetLp T q c) := by
  rintro g₁Lp ⟨g₁, hg₁, hm₁, rfl⟩ g₂Lp ⟨g₂, hg₂, hm₂, rfl⟩ a b ha hb hab
  let g : AddCircle T → ℂ := fun x ↦ (a : ℂ) * g₁ x + (b : ℂ) * g₂ x
  have hg_trig : IsTrigPoly g := by
    rcases hg₁.1 with ⟨S₁, c₁, rfl⟩
    rcases hg₂.1 with ⟨S₂, c₂, rfl⟩
    refine ⟨S₁ ∪ S₂, fun n ↦ (a : ℂ) * (if n ∈ S₁ then c₁ n else 0) +
      (b : ℂ) * (if n ∈ S₂ then c₂ n else 0), funext fun x ↦ ?_⟩
    dsimp only [g]
    simp only [AddCircle.trigExpSum_apply]
    have hs1 : (∑ n ∈ S₁, c₁ n * fourier (T := T) n x) =
        ∑ n ∈ S₁ ∪ S₂, (if n ∈ S₁ then c₁ n else 0) * fourier (T := T) n x := by
      rw [← Finset.sum_subset Finset.subset_union_left (fun n _ hn ↦ by simp [hn])]
      refine Finset.sum_congr rfl fun n hn ↦ by simp [hn]
    have hs2 : (∑ n ∈ S₂, c₂ n * fourier (T := T) n x) =
        ∑ n ∈ S₁ ∪ S₂, (if n ∈ S₂ then c₂ n else 0) * fourier (T := T) n x := by
      rw [← Finset.sum_subset Finset.subset_union_right (fun n _ hn ↦ by simp [hn])]
      refine Finset.sum_congr rfl fun n hn ↦ by simp [hn]
    rw [hs1, hs2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ by ring
  have hg_coeff : ∀ n : ℤ, fourierCoeff g n =
      (a : ℂ) * fourierCoeff g₁ n + (b : ℂ) * fourierCoeff g₂ n := fun n ↦ by
    have h1 := hg₁.1.integrable.const_mul (a : ℂ)
    have h2 := hg₂.1.integrable.const_mul (b : ℂ)
    rw [show g = (fun x ↦ (a : ℂ) * g₁ x) + (fun x ↦ (b : ℂ) * g₂ x) from rfl,
      fourierCoeff.add h1 h2, Pi.add_apply, fourierCoeff.const_mul, fourierCoeff.const_mul]
  have hg_nn : HasNonnegFourierCoeff g := fun n ↦ by
    rw [hg_coeff n]
    have him₁ := (hg₁.2.1 n).1
    have hre₁ := (hg₁.2.1 n).2
    have him₂ := (hg₂.2.1 n).1
    have hre₂ := (hg₂.2.1 n).2
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_re, Complex.mul_re, him₁, him₂, zero_mul, sub_zero, add_zero, mul_zero]
    exact ⟨trivial, add_nonneg (mul_nonneg ha hre₁) (mul_nonneg hb hre₂)⟩
  have hg_supp : ∀ n : ℤ, c n = 0 → fourierCoeff g n = 0 := fun n hn ↦ by
    rw [hg_coeff n, hg₁.2.2.1 n hn, hg₂.2.2.1 n hn, mul_zero, mul_zero, add_zero]
  have hg_sum : (∑' n : ℤ, ‖c n‖ * (fourierCoeff g n).re) = 1 := by
    have heq_f : (fun n : ℤ ↦ ‖c n‖ * (fourierCoeff g n).re) =
        fun n : ℤ ↦ a * (‖c n‖ * (fourierCoeff g₁ n).re) +
          b * (‖c n‖ * (fourierCoeff g₂ n).re) := by
      ext n
      rw [hg_coeff n]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      ring
    have hs1 := (summable_norm_mul_re_fourierCoeff c hg₁.1).mul_left a
    have hs2 := (summable_norm_mul_re_fourierCoeff c hg₂.1).mul_left b
    rw [heq_f, hs1.tsum_add hs2, tsum_mul_left, tsum_mul_left, hg₁.2.2.2, hg₂.2.2.2,
      mul_one, mul_one, hab]
  have hm_g : MemLp g (ENNReal.ofReal q) AddCircle.haarAddCircle := hg_trig.memLp _
  refine ⟨g, ⟨hg_trig, hg_nn, hg_supp, hg_sum⟩, hm_g, ?_⟩
  ext1
  refine Filter.EventuallyEq.trans ?_ hm_g.coeFn_toLp.symm
  filter_upwards [Lp.coeFn_add (a • hm₁.toLp g₁) (b • hm₂.toLp g₂),
    Lp.coeFn_smul a (hm₁.toLp g₁), Lp.coeFn_smul b (hm₂.toLp g₂),
    hm₁.coeFn_toLp, hm₂.coeFn_toLp] with x hadd hsa hsb h1 h2
  rw [hadd, Pi.add_apply, hsa, hsb, Pi.smul_apply, Pi.smul_apply,
    Complex.real_smul, Complex.real_smul, h1, h2]

private lemma hasDerivAt_kp_mul_one_add {K q c : ℝ} (hK : 0 < K) :
    HasDerivAt (fun r : ℝ ↦ (K * (1 + r * c)) ^ q) (q * (K ^ q * c)) 0 := by
  have hl : HasDerivAt (fun r : ℝ ↦ K * (1 + r * c)) (K * c) 0 := by
    have h1 : HasDerivAt (fun r : ℝ ↦ 1 + r * c) c 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const c).const_add 1
    simpa using h1.const_mul K
  have hrpow : HasDerivAt (fun t : ℝ ↦ t ^ q) (q * K ^ (q - 1)) (K * (1 + 0 * c)) := by
    rw [zero_mul, add_zero, mul_one]
    exact Real.hasDerivAt_rpow_const (Or.inl hK.ne')
  have hcomp := hrpow.comp 0 hl
  have hceq : q * K ^ (q - 1) * (K * c) = q * (K ^ q * c) := by
    have hpow : K ^ (q - 1) * K = K ^ q := by
      calc K ^ (q - 1) * K = K ^ (q - 1) * K ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = K ^ ((q - 1) + 1) := (Real.rpow_add hK _ _).symm
        _ = K ^ q := by rw [sub_add_cancel]
    calc q * K ^ (q - 1) * (K * c) = q * ((K ^ (q - 1) * K) * c) := by ring
      _ = q * (K ^ q * c) := by rw [hpow]
  exact hceq ▸ hcomp

private lemma rset_closure_perturb_bound {p q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)]
    {c : ℤ → ℂ} {hLp : Lp ℂ (ENNReal.ofReal q) (AddCircle.haarAddCircle (T := T))}
    (hhLp_mem : hLp ∈ closure (rsetLp T q c))
    (hhLp_min : ∀ y ∈ closure (rsetLp T q c), ‖hLp‖ ≤ ‖y‖)
    (hhLp_norm : ‖hLp‖ = Kp T p c) {n : ℤ} (hn : c n ≠ 0) {r : ℝ} (hpos : 0 < 1 + r * ‖c n‖)
    (hcond : 0 ≤ r ∨ 0 < (fourierCoeff (⇑hLp) n).re + r) :
    Kp T p c * (1 + r * ‖c n‖) ≤
      (eLpNorm (fun x ↦ hLp x + (r : ℂ) * fourier n x) (ENNReal.ofReal q)
        AddCircle.haarAddCircle).toReal := by
  obtain ⟨seq, hseq_mem, hseq_lim⟩ := mem_closure_iff_seq_limit.mp hhLp_mem
  choose g hg hm hseq_eq using hseq_mem
  have hcoeff_seq : Tendsto (fun m ↦ fourierCoeff (⇑(seq m)) n) atTop
      (𝓝 (fourierCoeff (⇑hLp) n)) :=
    ((continuous_fourierCoeff_lp n).continuousAt.tendsto).comp hseq_lim
  have hzn_mem : MemLp (fun x : AddCircle T ↦ fourier n x) (ENNReal.ofReal q)
      AddCircle.haarAddCircle :=
    ((fourier (T := T) n).continuous.memLp_top_of_hasCompactSupport
      (.of_compactSpace _) _).mono_exponent le_top
  let znLp : Lp ℂ (ENNReal.ofReal q) (AddCircle.haarAddCircle (T := T)) :=
    hzn_mem.toLp (fun x ↦ fourier n x)
  have hzn_coe : ⇑znLp =ᵐ[AddCircle.haarAddCircle] fun x ↦ fourier n x := hzn_mem.coeFn_toLp
  let scale : ℝ := (1 + r * ‖c n‖)⁻¹
  let targetLp : Lp ℂ (ENNReal.ofReal q) (AddCircle.haarAddCircle (T := T)) :=
    scale • (hLp + r • znLp)
  have hev_re : ∀ᶠ m in atTop, 0 ≤ (fourierCoeff (g m) n).re + r := by
    rcases hcond with hr0 | hr_neg
    · exact Eventually.of_forall fun m ↦ add_nonneg ((hg m).2.1 n).2 hr0
    · have hre_lim : Tendsto (fun m ↦ (fourierCoeff (⇑(seq m)) n).re + r) atTop
          (𝓝 ((fourierCoeff (⇑hLp) n).re + r)) :=
        ((Complex.continuous_re.continuousAt.tendsto).comp hcoeff_seq).add tendsto_const_nhds
      filter_upwards [hre_lim.eventually (lt_mem_nhds hr_neg)] with m hm_lt
      have hce : fourierCoeff (⇑(seq m)) n = fourierCoeff (g m) n := by
        rw [hseq_eq m]; exact congrFun (fourierCoeff_congr_ae (hm m).coeFn_toLp) n
      rw [hce] at hm_lt
      exact hm_lt.le
  have hseq_perturb : ∀ᶠ m in atTop, scale • (seq m + r • znLp) ∈ rsetLp T q c := by
    filter_upwards [hev_re] with m hm_re
    let g' : AddCircle T → ℂ := fun x ↦ (scale : ℂ) * (g m x + (r : ℂ) * fourier n x)
    have hg'_mem_R : g' ∈ RSet T c := trigExpSum_add_smul_fourier (hg m) hn hpos hm_re
    have hm' : MemLp g' (ENNReal.ofReal q) AddCircle.haarAddCircle := hg'_mem_R.1.memLp _
    refine ⟨g', hg'_mem_R, hm', ?_⟩
    ext1
    refine Filter.EventuallyEq.trans ?_ hm'.coeFn_toLp.symm
    have hsm_ae : ⇑(seq m) =ᵐ[AddCircle.haarAddCircle] g m :=
      (hseq_eq m) ▸ (hm m).coeFn_toLp
    filter_upwards [Lp.coeFn_smul scale (seq m + r • znLp), Lp.coeFn_add (seq m) (r • znLp),
      Lp.coeFn_smul r znLp, hzn_coe, hsm_ae] with x hsc hadd hsm hzn_x hm_x
    rw [hsc, Pi.smul_apply, hadd, Pi.add_apply, hsm, Pi.smul_apply,
      Complex.real_smul, Complex.real_smul, hzn_x, hm_x]
  have htend_target : Tendsto (fun m ↦ scale • (seq m + r • znLp)) atTop (𝓝 targetLp) :=
    (hseq_lim.add tendsto_const_nhds).const_smul scale
  have hmin_le := hhLp_min targetLp
    (isClosed_closure.mem_of_tendsto htend_target (hseq_perturb.mono fun _ h ↦ subset_closure h))
  rw [hhLp_norm] at hmin_le
  have hnorm_target : ‖targetLp‖ = scale * ‖hLp + r • znLp‖ := by
    dsimp only [targetLp]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
  have hnorm_add : ‖hLp + r • znLp‖ =
      (eLpNorm (fun x ↦ hLp x + (r : ℂ) * fourier n x) (ENNReal.ofReal q)
        AddCircle.haarAddCircle).toReal := by
    rw [Lp.norm_def]
    congr 1
    refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_add hLp (r • znLp), Lp.coeFn_smul r znLp, hzn_coe] with x
      hadd hsm hzn_x
    rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, Complex.real_smul, hzn_x]
  rw [hnorm_target, hnorm_add] at hmin_le
  calc Kp T p c * (1 + r * ‖c n‖)
      ≤ (scale * (eLpNorm (fun x ↦ hLp x + (r : ℂ) * fourier n x) (ENNReal.ofReal q)
        AddCircle.haarAddCircle).toReal) * (1 + r * ‖c n‖) :=
        mul_le_mul_of_nonneg_right hmin_le hpos.le
    _ = (eLpNorm (fun x ↦ hLp x + (r : ℂ) * fourier n x) (ENNReal.ofReal q)
        AddCircle.haarAddCircle).toReal := by dsimp only [scale]; field_simp [hpos.ne']

/-- **Lemma `\ref{th:norm}`** (Section 2, L1410–1443):
Let `1 < p` with conjugate exponent `q = p / (p - 1)`, and let `c : ℤ → ℂ` be a nontrivial
sequence (boundedness holds automatically whenever an $L^p$ partial majorant exists).
1. `c` admits an $L^p$ partial majorant iff `0 < Kp T p c`.
2. In that case, there is a minimal $L^p$ partial majorant `F` of `c` with `‖F‖_p = 1 / Kp T p c`,
   which is given a.e. by `((Kp T p c ^ (-q) : ℝ) : ℂ) * LpPowDual q h` where `h` is the
   minimal-$L^q$-norm element of `closure (rsetLp T q c)` (the $L^q$-closure of `RSet T c`), with
   `‖h‖_q = Kp T p c`, `HasNonnegFourierCoeff h`, `∀ n, c n = 0 → fourierCoeff h n = 0`, and
   `∀ n, c n ≠ 0 → ‖c n‖ < (fourierCoeff F n).re → fourierCoeff h n = 0`. -/
theorem lemma_th_norm {p : ℝ} (hp : 1 < p) {c : ℤ → ℂ} (hc_ne : ∃ n : ℤ, c n ≠ 0) :
    let q := p / (p - 1)
    ((∃ E : AddCircle T → ℂ, IsPartialMajorant c E ∧
        MemLp E (ENNReal.ofReal p) AddCircle.haarAddCircle) ↔ 0 < Kp T p c) ∧
      (0 < Kp T p c → ∃ F h : AddCircle T → ℂ,
        IsMinimalPartialMajorant p c F ∧
        (eLpNorm F (ENNReal.ofReal p) AddCircle.haarAddCircle).toReal = 1 / Kp T p c ∧
        MemLp h (ENNReal.ofReal q) AddCircle.haarAddCircle ∧
        (eLpNorm h (ENNReal.ofReal q) AddCircle.haarAddCircle).toReal = Kp T p c ∧
        HasNonnegFourierCoeff h ∧
        (∀ n : ℤ, c n = 0 → fourierCoeff h n = 0) ∧
        (∀ n : ℤ, c n ≠ 0 → ‖c n‖ < (fourierCoeff F n).re → fourierCoeff h n = 0) ∧
        F =ᵐ[AddCircle.haarAddCircle]
          (fun x ↦ ((Kp T p c ^ (-q) : ℝ) : ℂ) * LpPowDual q h x) ∧
        (∀ ε : ℝ, 0 < ε → ∃ g ∈ RSet T c,
          (eLpNorm (h - g) (ENNReal.ofReal q) AddCircle.haarAddCircle).toReal < ε) ∧
        (∀ u : AddCircle T → ℂ, MemLp u (ENNReal.ofReal q) AddCircle.haarAddCircle →
          (∀ ε : ℝ, 0 < ε → ∃ g ∈ RSet T c,
            (eLpNorm (u - g) (ENNReal.ofReal q) AddCircle.haarAddCircle).toReal < ε) →
          eLpNorm h (ENNReal.ofReal q) AddCircle.haarAddCircle ≤
            eLpNorm u (ENNReal.ofReal q) AddCircle.haarAddCircle)) := by
  intro q
  have hpq : Real.HolderConjugate p q := holderConjugate_dualExponent hp
  have hqp : Real.HolderConjugate q p := hpq.symm
  have hq : 1 < q := hqp.lt
  have hp1_enn : (1 : ℝ≥0∞) < ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff hpq.pos).mpr hp
  have hq1_enn : (1 : ℝ≥0∞) < ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff hqp.pos).mpr hq
  have hp_le : Fact (1 ≤ ENNReal.ofReal p) := ⟨hp1_enn.le⟩
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨hq1_enn.le⟩
  have : ENNReal.HolderConjugate (ENNReal.ofReal q) (ENNReal.ofReal p) :=
    ennreal_holderConjugate_ofReal hqp
  have : ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal q) :=
    ennreal_holderConjugate_ofReal hpq
  have : UniformConvexSpace (Lp ℂ (ENNReal.ofReal q) (AddCircle.haarAddCircle (T := T))) :=
    MeasureTheory.Lp.uniformConvexSpace hq1_enn ENNReal.ofReal_ne_top
  have hR_ne : (RSet T c).Nonempty := rset_nonempty hc_ne
  let normsSet : Set ℝ := (fun g : AddCircle T → ℂ ↦
    (eLpNorm g (ENNReal.ofReal q) AddCircle.haarAddCircle).toReal) '' RSet T c
  have hnorms_ne : normsSet.Nonempty := hR_ne.image _
  have hnorms_bdd : BddBelow normsSet := ⟨0, by rintro _ ⟨g, _, rfl⟩; exact ENNReal.toReal_nonneg⟩
  have hKp_le : ∀ g ∈ RSet T c,
      Kp T p c ≤ (eLpNorm g (ENNReal.ofReal q) AddCircle.haarAddCircle).toReal :=
    fun g hg ↦ csInf_le hnorms_bdd ⟨g, hg, rfl⟩
  have hlower_of_majorant : ∀ E : AddCircle T → ℂ, IsPartialMajorant c E →
      MemLp E (ENNReal.ofReal p) AddCircle.haarAddCircle →
      ∀ g ∈ RSet T c, 1 ≤ (eLpNorm g (ENNReal.ofReal q) AddCircle.haarAddCircle).toReal *
        (eLpNorm E (ENNReal.ofReal p) AddCircle.haarAddCircle).toReal := fun E hE hmE g hg ↦ by
    have hsum1 : (∑' n : ℤ, ‖c n‖ * (fourierCoeff g n).re) = 1 := hg.2.2.2
    have hre_ge := hsum1 ▸ tsum_norm_mul_re_eq_integral_of_rset hg hE
    have hre_norm : (∫ x, g x * starRingEnd ℂ (E x) ∂AddCircle.haarAddCircle).re ≤
        ‖∫ x, g x * starRingEnd ℂ (E x) ∂AddCircle.haarAddCircle‖ :=
      (le_abs_self _).trans (Complex.abs_re_le_norm _)
    have hholder := TauCeti.enorm_integral_mul_le (μ := AddCircle.haarAddCircle (T := T))
      (p := ENNReal.ofReal q) (q := ENNReal.ofReal p)
      (u := g) (v := fun x ↦ starRingEnd ℂ (E x))
    have hconj_e : eLpNorm (fun x ↦ starRingEnd ℂ (E x)) (ENNReal.ofReal p)
        AddCircle.haarAddCircle = eLpNorm E (ENNReal.ofReal p) AddCircle.haarAddCircle :=
      eLpNorm_star (f := E) (p := ENNReal.ofReal p) (μ := AddCircle.haarAddCircle)
    rw [hconj_e] at hholder
    have hg_mem : MemLp g (ENNReal.ofReal q) AddCircle.haarAddCircle := hg.1.memLp _
    have htoReal :=
      ENNReal.toReal_mono (ENNReal.mul_ne_top hg_mem.eLpNorm_ne_top hmE.eLpNorm_ne_top) hholder
    rw [eNorm_eq_nnNorm, ENNReal.coe_toReal, coe_nnNorm, ENNReal.toReal_mul] at htoReal
    exact hre_ge.trans (hre_norm.trans htoReal)
  have hlower_Kp : ∀ E : AddCircle T → ℂ, IsPartialMajorant c E →
      MemLp E (ENNReal.ofReal p) AddCircle.haarAddCircle →
      0 < (eLpNorm E (ENNReal.ofReal p) AddCircle.haarAddCircle).toReal ∧
        1 / (eLpNorm E (ENNReal.ofReal p) AddCircle.haarAddCircle).toReal ≤ Kp T p c :=
    fun E hE hmE ↦ by
    have hE_pos : 0 < (eLpNorm E (ENNReal.ofReal p) AddCircle.haarAddCircle).toReal := by
      have hg₀ := hR_ne.some_mem
      have h1 := hlower_of_majorant E hE hmE hR_ne.some hg₀
      by_contra! hle
      have h0 : (eLpNorm E (ENNReal.ofReal p) AddCircle.haarAddCircle).toReal = 0 :=
        le_antisymm hle ENNReal.toReal_nonneg
      rw [h0, mul_zero] at h1
      linarith
    refine ⟨hE_pos, le_csInf hnorms_ne ?_⟩
    rintro _ ⟨g, hg, rfl⟩
    dsimp only
    rw [div_le_iff₀ hE_pos]
    exact hlower_of_majorant E hE hmE g hg
  have hconverse : 0 < Kp T p c →
      ∃ F h : AddCircle T → ℂ,
        IsMinimalPartialMajorant p c F ∧
        (eLpNorm F (ENNReal.ofReal p) AddCircle.haarAddCircle).toReal = 1 / Kp T p c ∧
        MemLp h (ENNReal.ofReal q) AddCircle.haarAddCircle ∧
        (eLpNorm h (ENNReal.ofReal q) AddCircle.haarAddCircle).toReal = Kp T p c ∧
        HasNonnegFourierCoeff h ∧
        (∀ n : ℤ, c n = 0 → fourierCoeff h n = 0) ∧
        (∀ n : ℤ, c n ≠ 0 → ‖c n‖ < (fourierCoeff F n).re → fourierCoeff h n = 0) ∧
        F =ᵐ[AddCircle.haarAddCircle]
          (fun x ↦ ((Kp T p c ^ (-q) : ℝ) : ℂ) * LpPowDual q h x) ∧
        (∀ ε : ℝ, 0 < ε → ∃ g ∈ RSet T c,
          (eLpNorm (h - g) (ENNReal.ofReal q) AddCircle.haarAddCircle).toReal < ε) ∧
        (∀ u : AddCircle T → ℂ, MemLp u (ENNReal.ofReal q) AddCircle.haarAddCircle →
          (∀ ε : ℝ, 0 < ε → ∃ g ∈ RSet T c,
            (eLpNorm (u - g) (ENNReal.ofReal q) AddCircle.haarAddCircle).toReal < ε) →
          eLpNorm h (ENNReal.ofReal q) AddCircle.haarAddCircle ≤
            eLpNorm u (ENNReal.ofReal q) AddCircle.haarAddCircle) := by
    intro hKp_pos
    have hSR_ne : (rsetLp T q c).Nonempty := by
      obtain ⟨g₀, hg₀⟩ := hR_ne
      have hm₀ := hg₀.1.memLp (ENNReal.ofReal q)
      exact ⟨hm₀.toLp g₀, g₀, hg₀, hm₀, rfl⟩
    obtain ⟨hLp, ⟨hhLp_mem, hhLp_min⟩, _⟩ := existsUnique_minimal_norm_of_isClosed_of_convex
      hSR_ne.closure isClosed_closure (rsetLp_convex c).closure
    have hhLp_norm : ‖hLp‖ = Kp T p c := by
      have hle_s : ∀ gLp ∈ rsetLp T q c, Kp T p c ≤ ‖gLp‖ := by
        rintro gLp ⟨g, hg, hm, rfl⟩
        rw [Lp.norm_def, eLpNorm_congr_ae hm.coeFn_toLp]
        exact hKp_le g hg
      have hle_c : ∀ u ∈ closure (rsetLp T q c), Kp T p c ≤ ‖u‖ := fun u hu ↦ by
        obtain ⟨s, hs_mem, hs_lim⟩ := mem_closure_iff_seq_limit.mp hu
        exact ge_of_tendsto hs_lim.norm (Eventually.of_forall fun m ↦ hle_s (s m) (hs_mem m))
      have h2 : ‖hLp‖ ≤ Kp T p c := by
        refine le_csInf hnorms_ne ?_
        rintro _ ⟨g, hg, rfl⟩
        have hm := hg.1.memLp (ENNReal.ofReal q)
        have hmem_cr : hm.toLp g ∈ closure (rsetLp T q c) := subset_closure ⟨g, hg, hm, rfl⟩
        simpa only [Lp.norm_def, eLpNorm_congr_ae hm.coeFn_toLp] using hhLp_min _ hmem_cr
      exact le_antisymm h2 (hle_c hLp hhLp_mem)
    let h : AddCircle T → ℂ := ⇑hLp
    have hh_mem : MemLp h (ENNReal.ofReal q) AddCircle.haarAddCircle := Lp.memLp hLp
    have hh_norm : (eLpNorm h (ENNReal.ofReal q) AddCircle.haarAddCircle).toReal = Kp T p c := by
      simpa only [Lp.norm_def] using hhLp_norm
    obtain ⟨seq, hseq_mem, hseq_lim⟩ := mem_closure_iff_seq_limit.mp hhLp_mem
    have hcoeff_seq : ∀ n : ℤ, Tendsto (fun m ↦ fourierCoeff (⇑(seq m)) n) atTop
        (𝓝 (fourierCoeff h n)) := fun n ↦
      ((continuous_fourierCoeff_lp n).continuousAt.tendsto).comp hseq_lim
    have hh_nn : HasNonnegFourierCoeff h := fun n ↦ by
      have him_m : ∀ m, (fourierCoeff (⇑(seq m)) n).im = 0 := fun m ↦ by
        obtain ⟨g, hg, hm, hseq_eq⟩ := hseq_mem m
        rw [hseq_eq, fourierCoeff_congr_ae hm.coeFn_toLp]
        exact (hg.2.1 n).1
      have hre_m : ∀ m, 0 ≤ (fourierCoeff (⇑(seq m)) n).re := fun m ↦ by
        obtain ⟨g, hg, hm, hseq_eq⟩ := hseq_mem m
        rw [hseq_eq, fourierCoeff_congr_ae hm.coeFn_toLp]
        exact (hg.2.1 n).2
      have him_lim : Tendsto (fun m ↦ (fourierCoeff (⇑(seq m)) n).im) atTop
          (𝓝 (fourierCoeff h n).im) :=
        (Complex.continuous_im.continuousAt.tendsto).comp (hcoeff_seq n)
      have hre_lim : Tendsto (fun m ↦ (fourierCoeff (⇑(seq m)) n).re) atTop
          (𝓝 (fourierCoeff h n).re) :=
        (Complex.continuous_re.continuousAt.tendsto).comp (hcoeff_seq n)
      exact ⟨tendsto_nhds_unique him_lim (by simp [him_m]),
        ge_of_tendsto hre_lim (Eventually.of_forall hre_m)⟩
    have hh_supp : ∀ n : ℤ, c n = 0 → fourierCoeff h n = 0 := fun n hn ↦ by
      have h0_m : ∀ m, fourierCoeff (⇑(seq m)) n = 0 := fun m ↦ by
        obtain ⟨g, hg, hm, hseq_eq⟩ := hseq_mem m
        rw [hseq_eq, fourierCoeff_congr_ae hm.coeFn_toLp]
        exact hg.2.2.1 n hn
      exact tendsto_nhds_unique (hcoeff_seq n) (by simp [h0_m])
    have hdual_ge : ∀ n : ℤ, c n ≠ 0 →
        Kp T p c ^ q * ‖c n‖ ≤ (fourierCoeff (LpPowDual q h) n).re := fun n hn ↦ by
      let Φ : ℝ → ℝ := fun r ↦ (eLpNorm (fun x ↦ h x + (r : ℂ) * fourier n x)
        (ENNReal.ofReal q) AddCircle.haarAddCircle).toReal ^ q
      let Ψ : ℝ → ℝ := fun r ↦ (Kp T p c * (1 + r * ‖c n‖)) ^ q
      have hΦ_deriv := hasDerivAt_eLpNorm_rpow_add_smul_fourier hqp hh_mem n
      have hΨ_deriv := hasDerivAt_kp_mul_one_add (q := q) (c := ‖c n‖) hKp_pos
      have hΦ0 : Φ 0 = Kp T p c ^ q := by simp [Φ, hh_norm]
      have hΨ0 : Ψ 0 = Kp T p c ^ q := by simp [Ψ]
      have hslope_le : ∀ᶠ r in 𝓝[>] (0 : ℝ), slope Ψ 0 r ≤ slope Φ 0 r := by
        filter_upwards [self_mem_nhdsWithin] with r hr
        have hr0 : 0 < r := Set.mem_Ioi.mp hr
        have hpos : 0 < 1 + r * ‖c n‖ := by positivity
        have hbound := rset_closure_perturb_bound hhLp_mem hhLp_min hhLp_norm
          hn hpos (Or.inl hr0.le)
        have hle := Real.rpow_le_rpow (by positivity) hbound hqp.pos.le
        rw [slope_def_field, slope_def_field, hΨ0, hΦ0, sub_zero]
        exact div_le_div_of_nonneg_right (sub_le_sub_right hle _) hr0.le
      have h1 := (hasDerivAt_iff_tendsto_slope.mp hΨ_deriv).mono_left
        (nhdsWithin_mono 0 fun _ hx ↦ (Set.mem_Ioi.mp hx).ne')
      have h2 := (hasDerivAt_iff_tendsto_slope.mp hΦ_deriv).mono_left
        (nhdsWithin_mono 0 fun _ hx ↦ (Set.mem_Ioi.mp hx).ne')
      have hderiv_le : q * (Kp T p c ^ q * ‖c n‖) ≤ q * (fourierCoeff (LpPowDual q h) n).re :=
        le_of_tendsto_of_tendsto (by simpa [Φ, Ψ, slope_fun_def] using h1)
          (by simpa [Φ, Ψ, slope_fun_def] using h2) hslope_le
      exact le_of_mul_le_mul_left hderiv_le hqp.pos
    have hdual_slack : ∀ n : ℤ, c n ≠ 0 → 0 < (fourierCoeff h n).re →
        (fourierCoeff (LpPowDual q h) n).re = Kp T p c ^ q * ‖c n‖ := fun n hn hre_pos ↦ by
      refine le_antisymm ?_ (hdual_ge n hn)
      let Φ : ℝ → ℝ := fun r ↦ (eLpNorm (fun x ↦ h x + (r : ℂ) * fourier n x)
        (ENNReal.ofReal q) AddCircle.haarAddCircle).toReal ^ q
      let Ψ : ℝ → ℝ := fun r ↦ (Kp T p c * (1 + r * ‖c n‖)) ^ q
      have hΦ_deriv := hasDerivAt_eLpNorm_rpow_add_smul_fourier hqp hh_mem n
      have hΨ_deriv := hasDerivAt_kp_mul_one_add (q := q) (c := ‖c n‖) hKp_pos
      have hΦ0 : Φ 0 = Kp T p c ^ q := by simp [Φ, hh_norm]
      have hΨ0 : Ψ 0 = Kp T p c ^ q := by simp [Ψ]
      let δ : ℝ := min (fourierCoeff h n).re (‖c n‖⁻¹)
      have hδ_pos : 0 < δ := lt_min hre_pos (inv_pos.mpr (norm_pos_iff.mpr hn))
      have hslope_ge : ∀ᶠ r in 𝓝[<] (0 : ℝ), slope Φ 0 r ≤ slope Ψ 0 r := by
        filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr hδ_pos)] with r ⟨hr_gt, hr_lt⟩
        have hpos : 0 < 1 + r * ‖c n‖ := by
          have hr1 : -(‖c n‖⁻¹) < r := lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) hr_gt
          have hc_pos : 0 < ‖c n‖ := norm_pos_iff.mpr hn
          nlinarith [mul_inv_cancel₀ hc_pos.ne']
        have hre_cond : 0 < (fourierCoeff h n).re + r := by
          linarith [min_le_left (fourierCoeff h n).re (‖c n‖⁻¹)]
        have hbound := rset_closure_perturb_bound hhLp_mem hhLp_min hhLp_norm
          hn hpos (Or.inr hre_cond)
        have hle := Real.rpow_le_rpow (by positivity) hbound hqp.pos.le
        rw [slope_def_field, slope_def_field, hΨ0, hΦ0, sub_zero,
          ← neg_div_neg_eq (Φ r - Kp T p c ^ q) r, ← neg_div_neg_eq (Ψ r - Kp T p c ^ q) r]
        exact div_le_div_of_nonneg_right
          (neg_le_neg (sub_le_sub_right hle _)) (neg_pos.mpr hr_lt).le
      have h1 := (hasDerivAt_iff_tendsto_slope.mp hΦ_deriv).mono_left
        (nhdsWithin_mono 0 fun _ hx ↦ (Set.mem_Iio.mp hx).ne)
      have h2 := (hasDerivAt_iff_tendsto_slope.mp hΨ_deriv).mono_left
        (nhdsWithin_mono 0 fun _ hx ↦ (Set.mem_Iio.mp hx).ne)
      have hderiv_le : q * (fourierCoeff (LpPowDual q h) n).re ≤ q * (Kp T p c ^ q * ‖c n‖) :=
        le_of_tendsto_of_tendsto (by simpa [Φ, Ψ, slope_fun_def] using h1)
          (by simpa [Φ, Ψ, slope_fun_def] using h2) hslope_ge
      exact le_of_mul_le_mul_left hderiv_le hqp.pos
    let F : AddCircle T → ℂ := fun x ↦ ((Kp T p c ^ (-q) : ℝ) : ℂ) * LpPowDual q h x
    have hF_mem : MemLp F (ENNReal.ofReal p) AddCircle.haarAddCircle :=
      (memLp_LpPowDual hqp hh_mem).const_mul _
    have hF_norm :
        (eLpNorm F (ENNReal.ofReal p) AddCircle.haarAddCircle).toReal = 1 / Kp T p c := by
      have hsm : F = ((Kp T p c ^ (-q) : ℝ) : ℂ) • LpPowDual q h := rfl
      rw [hsm, eLpNorm_const_smul, ENNReal.toReal_mul, eNorm_eq_nnNorm, ENNReal.coe_toReal,
        coe_nnNorm, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hKp_pos.le _),
        eLpNorm_LpPowDual hqp hh_mem, ← ENNReal.toReal_rpow, hh_norm, ← Real.rpow_add hKp_pos]
      have hexp : -q + q / p = -1 := by
        have hinv := hpq.inv_add_inv_eq_one
        field_simp [hpq.pos.ne', hqp.pos.ne'] at hinv ⊢
        linarith
      rw [hexp, Real.rpow_neg_one, one_div]
    have hF_coeff : ∀ n : ℤ, fourierCoeff F n =
        ((Kp T p c ^ (-q) : ℝ) : ℂ) * fourierCoeff (LpPowDual q h) n := fun n ↦ by
      change fourierCoeff (((Kp T p c ^ (-q) : ℝ) : ℂ) • LpPowDual q h) n = _
      exact fourierCoeff.const_mul _ _ _
    have hF_real : ∀ n : ℤ, (fourierCoeff F n).im = 0 := fun n ↦ by
      have him := forall_im_fourierCoeff_LpPowDual_eq_zero hqp hh_mem (fun m ↦ (hh_nn m).1) n
      rw [hF_coeff n, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, him, mul_zero,
        zero_mul, add_zero]
    have hF_part : IsPartialMajorant c F := by
      refine ⟨hF_mem.integrable hp_le.out, fun n hn ↦ ⟨hF_real n, ?_⟩⟩
      rw [hF_coeff n, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have hge := mul_le_mul_of_nonneg_left (hdual_ge n hn) (Real.rpow_nonneg hKp_pos.le (-q))
      have hsimp : Kp T p c ^ (-q) * (Kp T p c ^ q * ‖c n‖) = ‖c n‖ := by
        rw [← mul_assoc, ← Real.rpow_add hKp_pos, neg_add_cancel, Real.rpow_zero, one_mul]
      exact hsimp ▸ hge
    have hF_min : IsMinimalPartialMajorant p c F := by
      refine ⟨hF_part, hF_mem, fun E hE hmE ↦ ?_⟩
      obtain ⟨hE_pos, hE_Kp⟩ := hlower_Kp E hE hmE
      have hle_real : (eLpNorm F (ENNReal.ofReal p) AddCircle.haarAddCircle).toReal ≤
          (eLpNorm E (ENNReal.ofReal p) AddCircle.haarAddCircle).toReal := by
        rw [hF_norm, one_div]
        exact inv_le_of_inv_le₀ hE_pos (by simpa only [one_div] using hE_Kp)
      rw [← ENNReal.ofReal_toReal hF_mem.eLpNorm_ne_top,
        ← ENNReal.ofReal_toReal hmE.eLpNorm_ne_top]
      exact ENNReal.ofReal_le_ofReal hle_real
    have hclos_approx : ∀ ε : ℝ, 0 < ε → ∃ g ∈ RSet T c,
        (eLpNorm (h - g) (ENNReal.ofReal q) AddCircle.haarAddCircle).toReal < ε := by
      intro ε hε
      obtain ⟨y, hy_mem, hy_dist⟩ := Metric.mem_closure_iff.mp hhLp_mem ε hε
      obtain ⟨g, hg, hm_g, rfl⟩ := hy_mem
      refine ⟨g, hg, ?_⟩
      have hdist_eq : dist hLp (hm_g.toLp g) =
          (eLpNorm (h - g) (ENNReal.ofReal q) AddCircle.haarAddCircle).toReal := by
        rw [dist_eq_norm, Lp.norm_def]
        congr 1
        refine eLpNorm_congr_ae ?_
        filter_upwards [Lp.coeFn_sub hLp (hm_g.toLp g), hm_g.coeFn_toLp] with x hsub hcoe
        rw [hsub, Pi.sub_apply, hcoe]
        rfl
      exact hdist_eq ▸ hy_dist
    have hclos_min : ∀ u : AddCircle T → ℂ,
        MemLp u (ENNReal.ofReal q) AddCircle.haarAddCircle →
        (∀ ε : ℝ, 0 < ε → ∃ g ∈ RSet T c,
          (eLpNorm (u - g) (ENNReal.ofReal q) AddCircle.haarAddCircle).toReal < ε) →
        eLpNorm h (ENNReal.ofReal q) AddCircle.haarAddCircle ≤
          eLpNorm u (ENNReal.ofReal q) AddCircle.haarAddCircle := by
      intro u hu_mem hu_approx
      have hu_clos : hu_mem.toLp u ∈ closure (rsetLp T q c) := by
        rw [Metric.mem_closure_iff]
        intro ε hε
        obtain ⟨g, hg, hdist⟩ := hu_approx ε hε
        have hm_g : MemLp g (ENNReal.ofReal q) AddCircle.haarAddCircle := hg.1.memLp _
        refine ⟨hm_g.toLp g, ⟨g, hg, hm_g, rfl⟩, ?_⟩
        rw [dist_eq_norm, Lp.norm_def]
        have heq : ⇑(hu_mem.toLp u - hm_g.toLp g) =ᵐ[AddCircle.haarAddCircle] u - g := by
          filter_upwards [Lp.coeFn_sub (hu_mem.toLp u) (hm_g.toLp g), hu_mem.coeFn_toLp,
            hm_g.coeFn_toLp] with x hsub hu_x hg_x
          rw [hsub, Pi.sub_apply, hu_x, hg_x]
          rfl
        rwa [eLpNorm_congr_ae heq]
      have hnorm_le : (eLpNorm h (ENNReal.ofReal q) AddCircle.haarAddCircle).toReal ≤
          (eLpNorm u (ENNReal.ofReal q) AddCircle.haarAddCircle).toReal := by
        have hmin := hhLp_min (hu_mem.toLp u) hu_clos
        simpa only [Lp.norm_def, eLpNorm_congr_ae hu_mem.coeFn_toLp] using hmin
      rw [← ENNReal.ofReal_toReal hh_mem.eLpNorm_ne_top,
        ← ENNReal.ofReal_toReal hu_mem.eLpNorm_ne_top]
      exact ENNReal.ofReal_le_ofReal hnorm_le
    refine ⟨F, h, hF_min, hF_norm, hh_mem, hh_norm, hh_nn, hh_supp, fun n hn hgt ↦ ?_,
      EventuallyEq.rfl, hclos_approx, hclos_min⟩
    have hre0 : (fourierCoeff h n).re = 0 := by
      by_contra hne0
      have hpos_re : 0 < (fourierCoeff h n).re :=
        lt_of_le_of_ne (hh_nn n).2 (Ne.symm hne0)
      have heq := hdual_slack n hn hpos_re
      rw [hF_coeff n, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        heq, ← mul_assoc, ← Real.rpow_add hKp_pos, neg_add_cancel, Real.rpow_zero, one_mul] at hgt
      exact lt_irrefl _ hgt
    exact Complex.ext hre0 (hh_nn n).1
  constructor
  · constructor
    · rintro ⟨E, hE, hmE⟩
      obtain ⟨hE_pos, hle⟩ := hlower_Kp E hE hmE
      exact lt_of_lt_of_le (one_div_pos.mpr hE_pos) hle
    · intro hKp_pos
      obtain ⟨F, _, hF_min, _, _⟩ := hconverse hKp_pos
      exact ⟨F, hF_min.1, hF_min.2.1⟩
  · exact hconverse

/-- **Corollary `\ref{th:classical}`** (Section 2, L1445–1465, proved via `lemma_th_norm`):
if `1 < p` and `F` is the minimal $L^p$ partial majorant of `\check c`, then `G = LpPowDual p F`
satisfies `HasNonnegFourierCoeff G`, `fourierCoeff G n = 0` off the support of `c`, and
`fourierCoeff G n = 0` wherever `c n ≠ 0` and `‖c n‖ < (fourierCoeff F n).re`. -/
theorem corollary_th_classical {p : ℝ} (hp : 1 < p) {c : ℤ → ℂ} {F : AddCircle T → ℂ}
    (hF : IsMinimalPartialMajorant p c F) :
    let G := LpPowDual p F
    HasNonnegFourierCoeff G ∧
      (∀ n : ℤ, c n = 0 → fourierCoeff G n = 0) ∧
      (∀ n : ℤ, c n ≠ 0 → ‖c n‖ < (fourierCoeff F n).re → fourierCoeff G n = 0) := by
  intro G
  by_cases hc_ne : ∃ n : ℤ, c n ≠ 0
  · obtain ⟨hEx, hStr⟩ := lemma_th_norm (T := T) hp hc_ne
    have hKp_pos : 0 < Kp T p c := hEx.mp ⟨F, hF.1, hF.2.1⟩
    obtain ⟨F₀, h, hF₀_min, _, _, _, hh_nn, hh_supp, hh_slack, hF₀_eq, _, _⟩ := hStr hKp_pos
    have hF_eq : F =ᵐ[AddCircle.haarAddCircle] F₀ :=
      (existsUnique_minimalPartialMajorant hp hF.1 hF.2.1).choose_spec.2 F hF |>.trans
        ((existsUnique_minimalPartialMajorant hp hF.1 hF.2.1).choose_spec.2 F₀ hF₀_min).symm
    let q := p / (p - 1)
    have hpq : Real.HolderConjugate p q := holderConjugate_dualExponent hp
    let sc : ℝ := Kp T p c ^ (-q * (p - 1))
    have hsc_pos : 0 < sc := Real.rpow_pos_of_pos hKp_pos _
    have hG_eq : G =ᵐ[AddCircle.haarAddCircle] fun x ↦ (sc : ℂ) * h x := by
      have h1 : LpPowDual p F =ᵐ[AddCircle.haarAddCircle] LpPowDual p F₀ := LpPowDual_congr_ae hF_eq
      have h2 : LpPowDual p F₀ =ᵐ[AddCircle.haarAddCircle]
          LpPowDual p (fun x ↦ ((Kp T p c ^ (-q) : ℝ) : ℂ) * LpPowDual q h x) :=
        LpPowDual_congr_ae hF₀_eq
      have h3 : LpPowDual p (fun x ↦ ((Kp T p c ^ (-q) : ℝ) : ℂ) * LpPowDual q h x) =
          fun x ↦ (sc : ℂ) * h x := by
        have hkpos : 0 < Kp T p c ^ (-q) := Real.rpow_pos_of_pos hKp_pos (-q)
        rw [LpPowDual_smul_pos hkpos, LpPowDual_LpPowDual hpq.symm]
        ext x
        rw [← Real.rpow_mul hKp_pos.le]
      exact h1.trans (h2.trans (EventuallyEq.of_eq h3))
    have hcoeff_eq : ∀ n : ℤ, fourierCoeff G n = (sc : ℂ) * fourierCoeff h n := fun n ↦ by
      rw [fourierCoeff_congr_ae hG_eq]
      exact fourierCoeff.const_mul h (sc : ℂ) n
    refine ⟨fun n ↦ ?_, fun n hn ↦ ?_, fun n hn hlt ↦ ?_⟩
    · rw [hcoeff_eq n]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, (hh_nn n).1, mul_zero,
        zero_mul, add_zero, Complex.mul_re, sub_zero]
      exact ⟨trivial, mul_nonneg hsc_pos.le (hh_nn n).2⟩
    · rw [hcoeff_eq n, hh_supp n hn, mul_zero]
    · rw [hcoeff_eq n]
      have hlt0 : ‖c n‖ < (fourierCoeff F₀ n).re := by rwa [← fourierCoeff_congr_ae hF_eq]
      rw [hh_slack n hn hlt0, mul_zero]
  · push Not at hc_ne
    have h0_part : IsPartialMajorant c (0 : AddCircle T → ℂ) :=
      ⟨integrable_zero _ _ _, fun n hn ↦ absurd (hc_ne n) hn⟩
    have hnorm0 : eLpNorm F (ENNReal.ofReal p) AddCircle.haarAddCircle ≤ 0 := by
      simpa using hF.2.2 0 h0_part MemLp.zero
    have hF0 : F =ᵐ[AddCircle.haarAddCircle] 0 :=
      (eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.mpr (zero_lt_one.trans hp)).ne').mp
        (le_bot_iff.mp hnorm0)
    have hG0 : G =ᵐ[AddCircle.haarAddCircle] 0 := by
      refine (LpPowDual_congr_ae hF0).trans (EventuallyEq.of_eq ?_)
      ext x; simp [LpPowDual_apply]
    have hcoeff0 : ∀ n : ℤ, fourierCoeff G n = 0 := fun n ↦ by
      rw [fourierCoeff_congr_ae hG0]
      simp [fourierCoeff]
    exact ⟨fun n ↦ by simp [hcoeff0 n], fun n _ ↦ hcoeff0 n, fun n hn _ ↦ absurd (hc_ne n) hn⟩

end LemmaNorm

end Papers.arxiv_2112_13799
