module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parth Chavan, Sarth Chavan, Christophe
   Vignat, Tanay Wakhare, "Dirichlet Series Under Standard Convolutions: Variations on
   Ramanujan's Identity for Odd Zeta Values", arXiv:2107.06457,
   https://arxiv.org/abs/2107.06457, DOI: https://doi.org/10.1007/s11139-022-00624-x. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import PaperLib.NumberTheory.BernoulliPolynomial.EulerPolynomial
public import Mathlib.NumberTheory.ZetaValues
public import Papers.arxiv_2107_06457.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.ContinuousMap.Compact
import Papers.arxiv_2107_06457.BernoulliFourier
import Papers.arxiv_2107_06457.FiniteConv

/-!
# Bernoulli and Euler Polynomial Convolutions

Two-fold and $n$-fold Bernoulli and Euler polynomial convolution identities
(`eq:Bernoulli 2 terms`, `thm:Bernoulli n terms`, `bernoulli_n_fold_conv_one_tsum`,
`bernoulli_n_fold_conv_one`, `cor:Euler`) from `arXiv:2107.06457`. All results hold under
standard Lean axioms.
-/

open scoped BigOperators

public section

namespace Papers.arxiv_2107_06457

private lemma summable_div_abs_pow_sub (P : ℤ → Prop) (hP : ∀ m, P m → m ≠ 0)
    {p : ℕ} (hp : 2 ≤ p) (C : ℝ) :
    Summable (fun m : {m : ℤ // P m} ↦ C / |(m.1 : ℝ)| ^ p) := by
  have hnat : Summable (fun k : ℕ ↦ if k = 0 then (0 : ℝ) else C / (k : ℝ) ^ p) :=
    ((summable_nat_add_iff 1).mpr (((Real.summable_one_div_nat_pow (p := p)).mpr hp).mul_left
      C)).congr (fun k ↦ by simp [div_eq_mul_inv]) |> (summable_nat_add_iff 1).mp
  have hz : Summable (fun m : ℤ ↦ if m = 0 then (0 : ℝ) else C / |(m : ℝ)| ^ p) :=
    summable_int_iff_summable_nat_and_neg.mpr
      ⟨hnat.congr fun k ↦ by rcases eq_or_ne k 0 with rfl | hk <;> [simp; simp [hk]],
       hnat.congr fun k ↦ by rcases eq_or_ne k 0 with rfl | hk <;> [simp; simp [hk]]⟩
  exact (hz.subtype P).congr fun m ↦ by simp [hP m.1 m.2]

private lemma norm_exp_two_pi_I_real (a : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (a : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]; simp [Complex.mul_re]

private lemma sum_erase_zero_Icc_eq_add {G : Type*} [AddCommMonoid G] (M : ℕ) (f : ℤ → G) :
    ∑ m ∈ (Finset.Icc (-(M : ℤ)) M).erase 0, f m =
      (∑ m ∈ Finset.Icc 1 M, f m) + ∑ m ∈ Finset.Icc 1 M, f (-m) := by
  induction M with | zero => simp | succ M ih =>
    have hs : (Finset.Icc (-((M + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ)).erase 0 = insert
        ((M + 1 : ℕ) : ℤ) (insert (-((M + 1 : ℕ) : ℤ)) ((Finset.Icc (-(M : ℤ)) M).erase 0)) := by
      ext k; simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hs, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), ih,
      Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]; push_cast; abel

private lemma norm_exp_two_pi_I_int_real (m : ℤ) (y : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (y : ℂ))‖ = 1 := by
  simpa [mul_assoc] using norm_exp_two_pi_I_real ((m : ℝ) * y)

private lemma norm_two_pi_I_int (m : ℤ) :
    ‖2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)‖ = 2 * Real.pi * |(m : ℝ)| := by simp

private lemma norm_inv_two_pi_I_mul_div_pow {ω : ℂ} (hω : ω ≠ 0) {m : ℤ} (hm : m ≠ 0) (p : ℕ) :
    ‖(2 * Real.pi * Complex.I * (m : ℂ) / ω) ^ p‖⁻¹ =
      (‖ω‖ / (2 * Real.pi)) ^ p / |(m : ℝ)| ^ p := by
  rw [norm_pow, norm_div, norm_two_pi_I_int, div_pow, mul_pow, div_pow]
  field_simp [(by positivity : (2 * Real.pi) ^ p ≠ 0), pow_ne_zero p
    (abs_ne_zero.mpr (Int.cast_ne_zero.mpr hm : (m : ℝ) ≠ 0)),
    pow_ne_zero p (norm_ne_zero_iff.mpr hω)]

private lemma tendsto_exp_mul_ofReal (c : ℂ) {s : ℕ → ℝ} {a : ℝ}
    (hs : Filter.Tendsto s Filter.atTop (nhds a)) : Filter.Tendsto
      (fun r ↦ Complex.exp (c * (s r : ℂ))) Filter.atTop (nhds (Complex.exp (c * (a : ℂ)))) :=
  (Complex.continuous_exp.comp
    (continuous_const.mul Complex.continuous_ofReal)).continuousAt.tendsto.comp hs

private abbrev convIdx (n N : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.range (N + n)).filter (fun k ↦ ∑ i, k i = N + n - 1)

private lemma card_univ_erase_fin {n : ℕ} (i : Fin n) : (Finset.univ.erase i).card = n - 1 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]

private lemma one_sub_exp_neg_pos {a : ℝ} (ha : 0 < a) : 0 < 1 - Real.exp (-a) := by
  linarith [Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha)]

private lemma one_div_one_sub_exp_neg_nonneg {c : ℝ} (hc : 0 < c) {w : ℂ} (hw : w.im ≠ 0) :
    0 ≤ 1 / (1 - Real.exp (-c * |w.im|)) := by
  rw [show -c * |w.im| = -(c * |w.im|) by ring]
  exact div_nonneg zero_le_one (one_sub_exp_neg_pos (mul_pos hc (abs_pos.mpr hw))).le

private lemma exists_ne_fin {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : ∃ j : Fin n, j ≠ i :=
  ⟨if i = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩, by
    split_ifs with h <;> [rw [h]; exact Ne.symm h]; simp [Fin.ext_iff]⟩

private lemma exp_neg_mul_le_div {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    Real.exp (-c * t) ≤ (1 / c) / t := by
  rw [show -c * t = -(c * t) by ring, Real.exp_neg, inv_eq_one_div, div_div]
  exact one_div_le_one_div_of_le (mul_pos hc ht) (by linarith [Real.add_one_le_exp (c * t)])

private lemma abs_ge_one_of_ne_zero {m : ℤ} (hm : m ≠ 0) : 1 ≤ |(m : ℝ)| := by
  exact_mod_cast Int.one_le_abs hm

private lemma tendsto_convLhs_poly {n N : ℕ} (f : ℕ → ℝ → ℝ) (hf : ∀ k, Continuous (f k))
    (ω : Fin n → ℂ) {ySeq : ℕ → Fin n → ℝ} {y : Fin n → ℝ}
    (hy : ∀ i, Filter.Tendsto (fun r ↦ ySeq r i) Filter.atTop (nhds (y i))) :
    Filter.Tendsto (fun r ↦ ∑ k ∈ convIdx n N, ∏ i : Fin n,
        ω i ^ ((k i : ℤ) - 1) * (f (k i) (ySeq r i) : ℂ) / ((k i).factorial : ℂ))
      Filter.atTop (nhds (∑ k ∈ convIdx n N, ∏ i : Fin n,
        ω i ^ ((k i : ℤ) - 1) * (f (k i) (y i) : ℂ) / ((k i).factorial : ℂ))) :=
  tendsto_finsetSum _ fun k _ ↦ tendsto_finsetProd _ fun i _ ↦
    (tendsto_const_nhds.mul ((Complex.continuous_ofReal.comp
      (hf (k i))).continuousAt.tendsto.comp (hy i))).div_const _

private lemma tendsto_erase_zero_symmSum_of_hasSum {f : ℤ → ℂ} {L : ℂ} (hf : HasSum f L) :
    Filter.Tendsto (fun M : ℕ ↦ ∑ m ∈ (Finset.Icc (-(M : ℤ)) M).erase 0, f m)
      Filter.atTop (nhds (L - f 0)) :=
  ((hf.comp (Filter.tendsto_atTop_atTop.mpr fun s ↦ ⟨s.sup Int.natAbs, fun M hM m hm ↦
      Finset.mem_Icc.mpr <| by have := (Finset.le_sup hm).trans hM; omega⟩)).sub_const
    (f 0)).congr fun M ↦ (Finset.sum_erase_eq_sub (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).symm

private lemma tendsto_symmSum_of_hasSum_nz {f : {m : ℤ // m ≠ 0} → ℂ} {L : ℂ} (hf : HasSum f L) :
    Filter.Tendsto (fun M : ℕ ↦ ∑ m ∈ (Finset.Icc (-(M : ℤ)) M).erase 0,
      if h : m = 0 then (0 : ℂ) else f ⟨m, h⟩) Filter.atTop (nhds L) := by
  let g : ℤ → ℂ := fun m ↦ if h : m = 0 then 0 else f ⟨m, h⟩
  have hg : HasSum g L := (hasSum_subtype_iff_of_support_subset (f := g) (s := {m : ℤ | m ≠ 0})
    fun m hm h0 ↦ hm (by simp [g, h0])).mp (hf.congr_fun fun m ↦ by simp [g, m.2])
  simpa [g] using tendsto_erase_zero_symmSum_of_hasSum hg


section BernoulliConvolutions

private noncomputable def expSubOneQuot (m : ℤ) (w : ℂ) (t : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * w * (t : ℂ)) /
    (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * w) - 1)

private noncomputable def bConvLhs {n : ℕ} (N : ℕ) (ω : Fin n → ℂ) (y : Fin n → ℝ) : ℂ :=
  ∑ k ∈ (Fintype.piFinset fun _ : Fin n ↦ Finset.range (N + n)).filter
      (fun k ↦ ∑ i, k i = N + n - 1),
    ∏ i : Fin n, ω i ^ ((k i : ℤ) - 1) * (bernoulliFun (k i) (y i) : ℂ) / ((k i).factorial : ℂ)

private noncomputable def bConvTerm {n : ℕ} (N : ℕ) (ω : Fin n → ℂ) (y : Fin n → ℝ)
    (i : Fin n) (m : ℤ) : ℂ :=
  (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (y i : ℂ)) /
    (2 * Real.pi * Complex.I * (m : ℂ) / ω i) ^ N) *
    ∏ j ∈ Finset.univ.erase i, expSubOneQuot m (ω j / ω i) (y j)

private lemma im_div_swap_ne_zero {ω₁ ω₂ : ℂ} (hω : (ω₁ / ω₂).im ≠ 0) : (ω₂ / ω₁).im ≠ 0 := by
  have hne : ω₁ / ω₂ ≠ 0 := fun h0 ↦ hω (by simp [h0])
  rw [show ω₂ / ω₁ = (ω₁ / ω₂)⁻¹ from (inv_div ω₁ ω₂).symm, Complex.inv_im]
  exact div_ne_zero (neg_ne_zero.mpr hω) (Complex.normSq_pos.mpr hne).ne'

private lemma omega_ne_zero_of_im_div_ne_zero {n : ℕ} (hn : 2 ≤ n) {ω : Fin n → ℂ}
    (hω_im : ∀ i j, i ≠ j → (ω i / ω j).im ≠ 0) (i : Fin n) : ω i ≠ 0 := by
  intro hi; obtain ⟨j, hj⟩ := exists_ne_fin hn i
  have him := hω_im i j hj.symm; rw [hi, zero_div, Complex.zero_im] at him; exact him rfl

private lemma two_pi_I_mul_div_ne_zero {ω : ℂ} (hω : ω ≠ 0) {m : ℤ} (hm : m ≠ 0) :
    2 * Real.pi * Complex.I * (m : ℂ) / ω ≠ 0 :=
  div_ne_zero (mul_ne_zero Complex.two_pi_I_ne_zero (Int.cast_ne_zero.mpr hm)) hω

private lemma two_pi_I_mul_div_ne_of_im_ne {ω₁ ω₂ : ℂ} (hω₁ : ω₁ ≠ 0) (hω₂ : ω₂ ≠ 0)
    (him : (ω₁ / ω₂).im ≠ 0) {m₁ m₂ : ℤ} (_hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) :
    2 * Real.pi * Complex.I * (m₁ : ℂ) / ω₁ ≠ 2 * Real.pi * Complex.I * (m₂ : ℂ) / ω₂ := by
  intro heq
  have heq' := mul_left_cancel₀ Complex.two_pi_I_ne_zero (by simpa [mul_div_assoc] using heq)
  rw [div_eq_div_iff hω₁ hω₂] at heq'; apply him
  rw [show ω₁ / ω₂ = (((m₁ : ℝ) / (m₂ : ℝ) : ℝ) : ℂ) by
    rw [Complex.ofReal_div, Complex.ofReal_intCast, Complex.ofReal_intCast,
      div_eq_div_iff hω₂ (Int.cast_ne_zero.mpr hm₂), mul_comm ω₁, ← heq', mul_comm],
    Complex.ofReal_im]

private lemma zero_padded_iteratedDirichletConv_finite {n R : ℕ} (hR : 1 ≤ R)
    {ι : Type*} (S : Fin n → Finset ι) (x a : Fin n → ι → ℂ) (ω : Fin n → ℂ)
    (hx0 : ∀ i, ∀ p ∈ S i, x i p ≠ 0)
    (hdisj : ∀ i j, i ≠ j → ∀ p ∈ S i, ∀ q ∈ S j, x i p ≠ x j q) :
    ∑ k ∈ (Fintype.piFinset fun _ : Fin n ↦ Finset.range (R + 1)).filter (fun k ↦ ∑ i, k i = R),
      ∏ i : Fin n,
        (if k i = 0 then 1 / ω i else -(1 / ω i) * dirichletFiniteSum (S i) (x i) (a i) (k i)) =
    -(∏ l : Fin n, 1 / ω l) * ∑ i : Fin n, dirichletFiniteSum (S i) (x i)
      (fun p ↦ a i p *
        ∏ j ∈ Finset.univ.erase i, (1 - zetaGenFunFinite (S j) (x j) (a j) (x i p))) R := by
  classical
  let D := fun i r ↦ dirichletFiniteSum (S i) (x i) (a i) r
  let Z := fun j z ↦ zetaGenFunFinite (S j) (x j) (a j) z
  let K := (Fintype.piFinset fun _ : Fin n ↦ Finset.range (R + 1)).filter (fun k ↦ ∑ i, k i = R)
  let G (T : Finset (Fin n)) (i : Fin n) : ℂ :=
    dirichletFiniteSum (S i) (x i) (fun p ↦ a i p * ∏ j ∈ T.erase i, Z j (x i p)) R
  rw [show (∑ k ∈ K, ∏ i : Fin n, if k i = 0 then 1 / ω i else -(1 / ω i) * D i (k i)) =
      (∏ l : Fin n, 1 / ω l) * ∑ k ∈ K, ∏ i : Fin n, if k i = 0 then (1 : ℂ) else -D i (k i) by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun _ _ ↦ by split_ifs <;> ring,
    neg_mul, ← mul_neg]; congr 1
  let supp : (Fin n → ℕ) → Finset (Fin n) := fun k ↦ Finset.univ.filter fun i ↦ k i ≠ 0
  have hT_eval : ∀ T : Finset (Fin n), (∑ k ∈ K.filter (fun k ↦ supp k = T),
      ∏ i : Fin n, if k i = 0 then (1 : ℂ) else -D i (k i)) =
      (-1 : ℂ) ^ T.card * ∑ i ∈ T, G T i := by
    intro T
    by_cases hTne : T.Nonempty; swap
    · rw [Finset.not_nonempty_iff_eq_empty.mp hTne, Finset.sum_empty, mul_zero,
        Finset.filter_eq_empty_iff.mpr fun k hk h ↦ ?_, Finset.sum_empty]
      have h0 : ∑ i, k i = 0 := Finset.sum_eq_zero fun i _ ↦ by_contra fun hi ↦
        Finset.notMem_empty i (h ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
      have := (Finset.mem_filter.mp hk).2; omega
    have hk0 : ∀ k ∈ K.filter (fun k ↦ supp k = T), ∀ i ∉ T, k i = 0 := fun k hk i hi ↦
      by_contra fun h ↦
        hi ((Finset.mem_filter.mp hk).2 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    rw [show (∑ k ∈ K.filter (fun k ↦ supp k = T),
          ∏ i : Fin n, if k i = 0 then (1 : ℂ) else -D i (k i)) =
        (-1 : ℂ) ^ T.card * ∑ k ∈ K.filter (fun k ↦ supp k = T), ∏ i ∈ T, D i (k i) by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [← Finset.prod_sdiff (Finset.subset_univ T), Finset.prod_eq_one (fun i hi ↦
          ite_eq_left_iff.mpr fun hne ↦ absurd (hk0 k hk i (Finset.mem_sdiff.mp hi).2) hne),
        one_mul, Finset.prod_congr rfl (fun i hi ↦ by
          rw [ite_eq_right (Finset.mem_filter.mp ((Finset.mem_filter.mp hk).2 ▸ hi :
            i ∈ supp k)).2, neg_eq_neg_one_mul]), Finset.prod_mul_distrib, Finset.prod_const]]
    congr 1; rcases eq_or_lt_of_le (Nat.succ_le_of_lt hTne.card_pos) with hcard1 | hcard2
    · obtain ⟨i₀, rfl⟩ := Finset.card_eq_one.mp hcard1.symm
      let k₀ : Fin n → ℕ := fun i ↦ if i = i₀ then R else 0
      refine (Finset.sum_eq_single k₀ (fun k hk hne ↦ absurd (funext fun i ↦ ?_) hne)
          fun h ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Fintype.mem_piFinset.mpr fun i ↦ by dsimp [k₀]; split_ifs <;> simp, by simp [k₀]⟩,
            by ext i; simp [supp, k₀, show R ≠ 0 by omega]⟩) h).trans (by simp [k₀, G, D])
      by_cases hii : i = i₀ <;> simp only [k₀, hii, ↓reduceIte]
      · have hs := Finset.add_sum_erase Finset.univ k (Finset.mem_univ i₀)
        rw [Finset.sum_eq_zero (fun j hj ↦ hk0 k hk j (by simp [(Finset.mem_erase.mp hj).1])),
          add_zero, (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2] at hs
        subst hii; exact hs
      · exact hk0 k hk i (by simp [hii])
    · let m := T.card; let e : Fin m ≃ T := (Finset.equivFin T).symm
      let toC : (Fin n → ℕ) → (Fin m → ℕ) := fun k r ↦ k (e r)
      let ofC : (Fin m → ℕ) → (Fin n → ℕ) := fun c i ↦ if hi : i ∈ T then c (e.symm ⟨i, hi⟩) else 0
      rw [show (∑ k ∈ K.filter (fun k ↦ supp k = T), ∏ i ∈ T, D i (k i)) =
          ∑ c ∈ convIndexSet m (R - 1), ∏ r : Fin m, D (e r) (c r) by
        refine Finset.sum_nbij' toC ofC (fun k hk ↦ ?_) (fun c hc ↦ ?_)
          (fun k hk ↦ funext fun i ↦ by
            dsimp [toC, ofC]; split_ifs with hi <;> [simp; exact (hk0 k hk i hi).symm])
          (fun _ _ ↦ funext fun r ↦ by simp [toC, ofC])
          (fun k _ ↦ ((Fintype.prod_equiv e (fun r ↦ D (e r) (k (e r))) (fun i ↦ D i.1 (k i.1))
            fun _ ↦ rfl).trans (Finset.prod_coe_sort T fun i ↦ D i (k i))).symm)
        · have hpos (r : Fin m) : 1 ≤ k (e r) := Nat.pos_of_ne_zero
            (Finset.mem_filter.mp ((Finset.mem_filter.mp hk).2 ▸ (e r).2 : (e r).1 ∈ supp k)).2
          have hsum_T : ∑ r : Fin m, k (e r) = R := by
            rw [Fintype.sum_equiv e (fun r ↦ k (e r)) (fun i ↦ k i.1) fun _ ↦ rfl,
              Finset.sum_coe_sort T k, Finset.sum_subset (Finset.subset_univ T) fun i _ hi ↦
                hk0 k hk i hi]
            exact (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2
          refine mem_convIndexSet.mpr ⟨fun r ↦ ⟨hpos r, ?_⟩, by dsimp [toC]; omega⟩
          obtain ⟨r', hr'⟩ := exists_ne_fin hcard2 r
          have hle := Finset.sum_le_sum_of_subset (f := fun s ↦ k (e s))
            (Finset.subset_univ {r, r'})
          rw [Finset.sum_pair hr'.symm] at hle; have := hpos r'; dsimp [toC]; omega
        · rw [mem_convIndexSet] at hc
          have hk_sum : ∑ i, ofC c i = R := by
            rw [← Finset.sum_subset (Finset.subset_univ T) fun i _ hi ↦ by simp [ofC, hi],
              ← Finset.sum_coe_sort T (ofC c), Fintype.sum_equiv e.symm (fun i ↦ ofC c i.1) c
                fun i ↦ by simp [ofC, i.2], hc.2]; omega
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦
              Finset.mem_range.mpr (by
                dsimp [ofC]; split_ifs with hi
                · have := (hc.1 (e.symm ⟨i, hi⟩)).2; omega
                · omega), hk_sum⟩, by
            ext i; simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, ofC]
            split_ifs with hi
            · exact ⟨fun _ ↦ hi, fun _ ↦ by have := (hc.1 (e.symm ⟨i, hi⟩)).1; omega⟩
            · simp [hi]⟩]
      have hfin := iteratedDirichletConv_finite hcard2 (fun r ↦ S (e r)) (fun r ↦ x (e r))
        (fun r ↦ a (e r)) (R - 1) (fun r ↦ hx0 (e r))
        (fun r₁ r₂ hr ↦ hdisj (e r₁) (e r₂) fun hv ↦ hr (e.injective (Subtype.ext hv)))
      simp only [iteratedDirichletConv_apply, Nat.sub_add_cancel hR] at hfin
      rw [hfin, ← Finset.sum_coe_sort T]; refine Fintype.sum_equiv e _ _ fun r ↦ ?_
      congr 1; ext p; congr 1
      exact Finset.prod_bij (fun s _ ↦ (e s).1) (fun s hs ↦ Finset.mem_erase.mpr
          ⟨fun h ↦ (Finset.mem_erase.mp hs).1 (e.injective (Subtype.ext h)), (e s).2⟩)
        (fun _ _ _ _ h ↦ e.injective (Subtype.ext h)) (fun j hj ↦ ⟨e.symm ⟨j,
          (Finset.mem_erase.mp hj).2⟩, Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hj).1
            (congrArg Subtype.val (e.symm_apply_eq.mp h)), Finset.mem_univ _⟩, by simp⟩)
        (fun _ _ ↦ rfl)
  have hswap : (∑ T : Finset (Fin n), (-1 : ℂ) ^ T.card * ∑ i ∈ T, G T i) = ∑ i : Fin n,
      ∑ T ∈ Finset.univ.filter (i ∈ ·), (-1 : ℂ) ^ T.card * G T i := by
    have hT (T : Finset (Fin n)) : (∑ i ∈ T, (-1 : ℂ) ^ T.card * G T i) =
        ∑ i : Fin n, if i ∈ T then (-1 : ℂ) ^ T.card * G T i else 0 := by
      rw [← Finset.sum_filter]; congr 1; ext; simp
    simp only [Finset.mul_sum, Finset.sum_filter, hT]; exact Finset.sum_comm
  rw [← Finset.sum_fiberwise_of_maps_to (s := K) (t := Finset.univ) (g := supp)
      (fun _ _ ↦ Finset.mem_univ _)
      (f := fun k ↦ ∏ i : Fin n, (if k i = 0 then (1 : ℂ) else -D i (k i))),
    Finset.sum_congr rfl (fun T _ ↦ hT_eval T), hswap, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show (∑ T ∈ Finset.univ.filter (i ∈ ·), (-1 : ℂ) ^ T.card * G T i) =
      -∑ U ∈ (Finset.univ.erase i).powerset, (-1 : ℂ) ^ U.card *
        dirichletFiniteSum (S i) (x i) (fun p ↦ a i p * ∏ j ∈ U, Z j (x i p)) R by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_nbij' (fun T ↦ T.erase i) (fun U ↦ insert i U)
      (fun T _ ↦ Finset.mem_powerset.mpr (Finset.erase_subset_erase i (Finset.subset_univ T)))
      (fun U _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self i U⟩)
      (fun T hT ↦ Finset.insert_erase (Finset.mem_filter.mp hT).2)
      (fun U hU ↦ Finset.erase_insert fun hiU ↦
        (Finset.mem_erase.mp (Finset.mem_powerset.mp hU hiU)).1 rfl)
      (fun T hT ↦ by
        rw [← Finset.card_erase_add_one (Finset.mem_filter.mp hT).2, pow_succ]
        dsimp [G]; ring)]
  congr 1; simp only [dirichletFiniteSum_apply, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp_rw [show ∀ U : Finset (Fin n), (-1 : ℂ) ^ U.card * (a i p * (∏ j ∈ U, Z j (x i p)) /
    x i p ^ R) = (a i p / x i p ^ R) * ((-1 : ℂ) ^ U.card * ∏ j ∈ U, Z j (x i p)) from
    fun _ ↦ by ring, ← Finset.mul_sum]
  have hps :=
    Finset.prod_sub (fun _ : Fin n ↦ (1 : ℂ)) (fun j ↦ Z j (x i p)) (Finset.univ.erase i)
  simp only [Finset.prod_const_one, mul_one] at hps; rw [← hps]; ring

private lemma sum_range_sub_mul (S u : ℕ → ℂ) (hS0 : S 0 = 0) (M : ℕ) :
    ∑ k ∈ Finset.range M, (S (k + 1) - S k) * u (k + 1) =
      S M * u (M + 1) - ∑ k ∈ Finset.range M, S (k + 1) * (u (k + 2) - u (k + 1)) := by
  induction M with | zero => simp [hS0] | succ M ih => simp [Finset.sum_range_succ, ih]; ring

private lemma sum_Ico_sub_le (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k) (a b : ℕ) (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (f k - f (k + 1)) ≤ f a := by
  have h : ∑ k ∈ Finset.Ico a b, (f k - f (k + 1)) = f a - f b := by
    induction b, hab using Nat.le_induction with
    | base => simp | succ b hb ih => rw [Finset.sum_Ico_succ_top hb, ih]; ring
  linarith [hf b]

private lemma exists_bound_ray_sum {r : ℂ} (hr : r.im ≠ 0) {θ : ℝ}
    (hα : Complex.exp (2 * Real.pi * Complex.I * θ) ≠ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : ℕ) {m : ℤ}, m ≠ 0 →
      ‖∑ k ∈ Finset.Icc 1 M, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * θ) *
          (((m : ℂ) * r) / ((k : ℂ) - (m : ℂ) * r))‖ ≤ C := by
  let α := Complex.exp (2 * Real.pi * Complex.I * θ)
  let B := 2 / ‖α - 1‖; let δ := |r.im|; let R := ‖r‖
  have hδ : 0 < δ := abs_pos.mpr hr
  refine ⟨B * (R / δ + (2 * R + 1) * R / δ ^ 2 + 2), by positivity, fun M {m} hm ↦ ?_⟩
  let S : ℕ → ℂ := fun k ↦ α * (α ^ k - 1) / (α - 1)
  have hS_step (k : ℕ) : S (k + 1) - S k = α ^ (k + 1) := by
    dsimp [S]; rw [← sub_div]; exact div_eq_of_eq_mul (sub_ne_zero.mpr hα) (by ring)
  have hS_norm (k : ℕ) : ‖S k‖ ≤ B := by
    have hαn : ‖α‖ = 1 := norm_exp_two_pi_I_real θ
    dsimp [S, B]; rw [norm_div, norm_mul, hαn, one_mul]
    exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans
      (by rw [norm_pow, hαn, one_pow, norm_one]; norm_num)) (norm_nonneg _)
  let w := (m : ℂ) * r; let u : ℕ → ℂ := fun k ↦ w / ((k : ℂ) - w)
  have hm_pos : 0 < |(m : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hm)
  have hw_norm : ‖w‖ = |(m : ℝ)| * R := by dsimp [w, R]; rw [norm_mul, Complex.norm_intCast]
  have hden_im (k : ℕ) : |(m : ℝ)| * δ ≤ ‖(k : ℂ) - w‖ := by
    simpa [w, δ, abs_mul] using Complex.abs_im_le_norm ((k : ℂ) - w)
  rw [show (∑ k ∈ Finset.Icc 1 M, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * θ) *
        (((m : ℂ) * r) / ((k : ℂ) - (m : ℂ) * r))) =
      ∑ k ∈ Finset.range M, (S (k + 1) - S k) * u (k + 1) by
    rw [show Finset.Icc 1 M = Finset.Ico 1 (M + 1) from rfl, Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [add_comm 1 k, hS_step k, show Complex.exp (2 * Real.pi * Complex.I * ((k + 1 : ℕ) : ℂ) *
        θ) = α ^ (k + 1) by dsimp [α]; rw [← Complex.exp_nat_mul]; congr 1; ring],
    sum_range_sub_mul S u (by simp [S]) M]
  let K₁ := Nat.ceil (2 * ‖w‖)
  have hdiff_eq (k : ℕ) :
      u (k + 2) - u (k + 1) = -w / (((k + 2 : ℂ) - w) * ((k + 1 : ℂ) - w)) := by
    have hkj (j : ℕ) : ((k + j : ℕ) : ℂ) - w ≠ 0 :=
      norm_pos_iff.mp (lt_of_lt_of_le (mul_pos hm_pos hδ) (hden_im (k + j)))
    dsimp [u]; rw [div_sub_div _ _ (hkj 2) (hkj 1)]; push_cast; ring
  have hlo :
      ∑ k ∈ Finset.range (min M K₁), ‖u (k + 2) - u (k + 1)‖ ≤ (2 * R + 1) * R / δ ^ 2 := by
    have hcard : ((min M K₁ : ℕ) : ℝ) ≤ (2 * R + 1) * |(m : ℝ)| := by
      have := Nat.cast_le (α := ℝ).mpr (min_le_right M K₁)
      have := Nat.ceil_lt_add_one (show 0 ≤ 2 * ‖w‖ by positivity)
      have := abs_ge_one_of_ne_zero hm; linarith [hw_norm]
    calc _ ≤ ∑ _ ∈ Finset.range (min M K₁), R / (|(m : ℝ)| * δ ^ 2) :=
          Finset.sum_le_sum fun k _ ↦ by
            have h1 : |(m : ℝ)| * δ ≤ ‖(k + 1 : ℂ) - w‖ := by simpa using hden_im (k + 1)
            have h2 : |(m : ℝ)| * δ ≤ ‖(k + 2 : ℂ) - w‖ := by simpa using hden_im (k + 2)
            rw [hdiff_eq, norm_div, norm_neg, norm_mul ((k + 2 : ℂ) - w), hw_norm]
            exact (div_le_div_of_nonneg_left (by positivity) (by positivity)
              (mul_le_mul h2 h1 (by positivity) (by positivity))).trans_eq
              (by field_simp [hm_pos.ne', hδ.ne'])
      _ ≤ _ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq
            (by field_simp [hm_pos.ne', hδ.ne'])
  have hhi : ∑ k ∈ Finset.Ico (min M K₁) M, ‖u (k + 2) - u (k + 1)‖ ≤ 2 := by
    by_cases hM : M ≤ K₁; · simp [min_eq_left hM]
    rw [min_eq_right (by omega)]
    calc _ ≤ 4 * ‖w‖ * ∑ k ∈ Finset.Ico K₁ M, (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk' : 2 * ‖w‖ ≤ (k : ℝ) :=
            (Nat.le_ceil _).trans (Nat.cast_le.mpr (Finset.mem_Ico.mp hk).1)
          have hb (j : ℕ) (hj : 1 ≤ j) : ((k : ℝ) + j) / 2 ≤ ‖(k + j : ℂ) - w‖ := by
            have h := norm_sub_norm_le (((k + j : ℕ) : ℂ)) w; rw [Complex.norm_natCast] at h
            push_cast at h; linarith [(by exact_mod_cast hj : (1 : ℝ) ≤ j)]
          rw [hdiff_eq, norm_div, norm_neg, norm_mul ((k + 2 : ℂ) - w)]
          have h12 := mul_le_mul (hb 2 (by omega)) (hb 1 le_rfl) (by positivity) (by positivity)
          push_cast at h12
          exact (div_le_div₀ (norm_nonneg _) le_rfl (by positivity) h12).trans_eq (by
            field_simp [(by positivity : (k : ℝ) + 1 ≠ 0), (by positivity : (k : ℝ) + 2 ≠ 0)]
            ring)
      _ ≤ 4 * ‖w‖ * (1 / ((K₁ : ℝ) + 1)) := by
          gcongr; simpa [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using
            sum_Ico_sub_le (fun k ↦ 1 / ((k : ℝ) + 1)) (fun _ ↦ by positivity) K₁ M (by omega)
      _ ≤ 2 := by rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith [Nat.le_ceil (2 * ‖w‖)]
  have hu_bd : ‖u (M + 1)‖ ≤ R / δ := by
    dsimp [u]; rw [norm_div, hw_norm]
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity) (hden_im (M + 1))).trans_eq
      (by field_simp [hm_pos.ne', hδ.ne'])
  have hsum_diff := (Finset.sum_range_add_sum_Ico (fun k ↦ ‖u (k + 2) - u (k + 1)‖)
    (Nat.min_le_left M K₁)).symm.trans_le (add_le_add hlo hhi)
  calc ‖S M * u (M + 1) - ∑ k ∈ Finset.range M, S (k + 1) * (u (k + 2) - u (k + 1))‖
      ≤ ‖S M‖ * ‖u (M + 1)‖ + ∑ k ∈ Finset.range M, ‖S (k + 1)‖ * ‖u (k + 2) - u (k + 1)‖ := by
        refine (norm_sub_le _ _).trans (add_le_add (by rw [norm_mul]) ?_)
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ by rw [norm_mul])
    _ ≤ B * (R / δ) + B * ∑ k ∈ Finset.range M, ‖u (k + 2) - u (k + 1)‖ := by
        rw [Finset.mul_sum]; exact add_le_add (mul_le_mul (hS_norm M) hu_bd (norm_nonneg _)
          (by positivity)) (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right
            (hS_norm _) (norm_nonneg _))
    _ ≤ B * (R / δ + (2 * R + 1) * R / δ ^ 2 + 2) := by nlinarith [(by positivity : 0 ≤ B)]

private lemma exists_bound_zetaGenFunFinite {ω₁ ω₂ : ℂ} (hω₁ : ω₁ ≠ 0) (hω₂ : ω₂ ≠ 0)
    (him : (ω₁ / ω₂).im ≠ 0) {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : ℕ) {m : ℤ}, m ≠ 0 →
      ‖zetaGenFunFinite ((Finset.Icc (-(M : ℤ)) M).erase 0)
        (fun k : ℤ ↦ 2 * Real.pi * Complex.I * (k : ℂ) / ω₂)
        (fun k : ℤ ↦ Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (y : ℂ)))
        (2 * Real.pi * Complex.I * (m : ℂ) / ω₁)‖ ≤ C := by
  have him' : (ω₂ / ω₁).im ≠ 0 := im_div_swap_ne_zero him
  have hexp_pos : Complex.exp (2 * Real.pi * Complex.I * y) ≠ 1 := fun h ↦ by
    rcases Complex.exp_eq_one_iff.mp h with ⟨k, hk⟩
    have : y = (k : ℝ) := Complex.ofReal_inj.mp
      (mul_left_cancel₀ Complex.two_pi_I_ne_zero (by rw [hk, Complex.ofReal_intCast]; ring))
    rcases (by exact_mod_cast (by omega : k ≤ 0 ∨ 1 ≤ k) : (k : ℝ) ≤ 0 ∨ 1 ≤ (k : ℝ)) with
      h0 | h1 <;> linarith [hy.1, hy.2]
  have hexp_neg : Complex.exp (2 * Real.pi * Complex.I * ((-y : ℝ) : ℂ)) ≠ 1 := fun h ↦
    hexp_pos <| by rwa [Complex.ofReal_neg, show 2 * (Real.pi : ℂ) * Complex.I * -(y : ℂ) =
      -(2 * Real.pi * Complex.I * (y : ℂ)) by ring, Complex.exp_neg, inv_eq_one] at h
  obtain ⟨C₁, hC₁, hB₁⟩ := exists_bound_ray_sum him' hexp_pos
  obtain ⟨C₂, hC₂, hB₂⟩ := exists_bound_ray_sum (r := (-ω₂) / ω₁)
    (by rw [neg_div, Complex.neg_im]; exact neg_ne_zero.mpr him') hexp_neg
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun M {m} hm ↦ ?_⟩
  rw [zetaGenFunFinite_apply, sum_erase_zero_Icc_eq_add]
  have hsum_sign (s : ℤ) (hs : s = 1 ∨ s = -1) :
      (∑ k ∈ Finset.Icc 1 M, Complex.exp (2 * Real.pi * Complex.I * ((s * k : ℤ) : ℂ) * (y : ℂ)) *
        ((2 * Real.pi * Complex.I * (m : ℂ) / ω₁) / (2 * Real.pi * Complex.I * ((s * k : ℤ) : ℂ) /
          ω₂ - 2 * Real.pi * Complex.I * (m : ℂ) / ω₁))) =
      ∑ k ∈ Finset.Icc 1 M, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((s : ℝ) * y : ℝ)) *
        (((m : ℂ) * (((s : ℂ) * ω₂) / ω₁)) / ((k : ℂ) - (m : ℂ) * (((s : ℂ) * ω₂) / ω₁))) := by
    have hs_ne : s ≠ 0 := by rcases hs with rfl | rfl <;> omega
    have hs_im : (((s : ℂ) * ω₂) / ω₁).im ≠ 0 := by
      rcases hs with rfl | rfl <;> simpa [neg_div] using him'
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk0 : (k : ℤ) ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
    have hden2 : (k : ℂ) - (m : ℂ) * (((s : ℂ) * ω₂) / ω₁) ≠ 0 := fun h0 ↦ by
      have him0 := congrArg Complex.im h0
      simp only [Complex.sub_im, Complex.natCast_im, zero_sub, Complex.mul_im, Complex.intCast_re,
        Complex.intCast_im, zero_mul, add_zero, Complex.zero_im] at him0
      exact hs_im ((mul_eq_zero.mp (neg_eq_zero.mp him0)).resolve_left (Int.cast_ne_zero.mpr hm))
    congr 1; · congr 1; push_cast; ring
    rw [div_eq_div_iff (sub_ne_zero.mpr (two_pi_I_mul_div_ne_of_im_ne hω₂ hω₁ him'
      (mul_ne_zero hs_ne hk0) hm)) hden2]
    push_cast; field_simp [hω₁, hω₂, Complex.two_pi_I_ne_zero]
    rcases hs with rfl | rfl <;> norm_num; ring
  have h1 := hsum_sign 1 (Or.inl rfl); simp only [one_mul, Int.cast_one] at h1
  have h2 := hsum_sign (-1) (Or.inr rfl); conv_lhs at h2 => simp only [neg_one_mul]
  conv_rhs at h2 => simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, Complex.ofReal_one]
  rw [h1, h2]; exact (norm_add_le _ _).trans (add_le_add (hB₁ M hm) (hB₂ M hm))

private lemma div_norm_exp_add_unit_le {α M r E : ℝ} (hM : 0 < M) (hα : M ≤ |α|)
    {w c : ℂ} (hw : ‖w‖ = Real.exp α) (hc : ‖c‖ = 1) (hE : 0 ≤ E)
    (hneg : α < 0 → r ≤ E) (hpos : 0 < α → r ≤ Real.exp α * E) :
    r / ‖w + c‖ ≤ E / (1 - Real.exp (-M)) := by
  have hden_pos : 0 < 1 - Real.exp (-M) := one_sub_exp_neg_pos hM
  have hα0 : α ≠ 0 := fun h ↦ by rw [h, abs_zero] at hα; linarith
  rcases lt_or_gt_of_ne hα0 with hn | hp
  · have htri := norm_sub_norm_le c (-w); rw [hc, norm_neg, hw, sub_neg_eq_add, add_comm] at htri
    exact div_le_div₀ hE (hneg hn) hden_pos
      (by linarith [Real.exp_le_exp.mpr (by linarith [abs_of_neg hn] : α ≤ -M)])
  · have htri := norm_sub_norm_le w (-c); rw [norm_neg, hc, hw, sub_neg_eq_add] at htri
    calc r / ‖w + c‖ ≤ (Real.exp α * E) / (Real.exp α - 1) := div_le_div₀
          (mul_nonneg (Real.exp_nonneg _) hE) (hpos hp)
          (by linarith [Real.one_lt_exp_iff.mpr hp]) htri
      _ = E / (1 - Real.exp (-α)) := by rw [Real.exp_neg]; field_simp [Real.exp_ne_zero α]
      _ ≤ E / (1 - Real.exp (-M)) := div_le_div_of_nonneg_left hE hden_pos
          (by linarith [Real.exp_le_exp.mpr (by linarith [abs_of_pos hp] : -α ≤ -M)])

private lemma norm_exp_div_exp_sub_one_le {w : ℂ} (hw : w.im ≠ 0) {δ : ℝ} (_hδ : 0 ≤ δ)
    {t : ℝ} (ht : t ∈ Set.Icc δ (1 - δ)) {m : ℤ} (hm : m ≠ 0) :
    ‖expSubOneQuot m w t‖ ≤ Real.exp (-2 * Real.pi * |w.im| * δ * |(m : ℝ)|) /
        (1 - Real.exp (-2 * Real.pi * |w.im|)) := by
  let α : ℝ := -2 * Real.pi * (m : ℝ) * w.im
  have hnorm_s (s : ℝ) : ‖Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * w * (s : ℂ))‖ =
      Real.exp (α * s) := by
    rw [Complex.norm_exp]; congr 1; simp [α, Complex.mul_re, Complex.mul_im]
  have hα_abs : |α| = 2 * Real.pi * |w.im| * |(m : ℝ)| := by
    dsimp [α]; rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos two_pos, abs_of_pos Real.pi_pos]
    ring
  rw [expSubOneQuot, norm_div, hnorm_s t, sub_eq_add_neg]
  nth_rw 2 [show -2 * Real.pi * |w.im| = -(2 * Real.pi * |w.im|) by ring]
  refine div_norm_exp_add_unit_le (α := α) (M := 2 * Real.pi * |w.im|) (r := Real.exp (α * t))
    (w := Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * w)) (c := -1)
    (E := Real.exp (-2 * Real.pi * |w.im| * δ * |(m : ℝ)|))
    (mul_pos (by positivity) (abs_pos.mpr hw))
    (hα_abs ▸ le_mul_of_one_le_right (by positivity) (abs_ge_one_of_ne_zero hm))
    (by simpa using hnorm_s 1) (by simp) (Real.exp_nonneg _)
    (fun hn ↦ Real.exp_le_exp.mpr (by
      rw [show α = -|α| from by rw [abs_of_neg hn]; ring, neg_mul, hα_abs]
      nlinarith [ht.1, (by positivity : 0 ≤ 2 * Real.pi * |w.im| * |(m : ℝ)|)]))
    (fun hp ↦ by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have : α * (t - 1) ≤ -2 * Real.pi * |w.im| * δ * |(m : ℝ)| := by
        calc α * (t - 1) ≤ α * (-δ) := by gcongr; linarith [ht.2]
          _ = -2 * Real.pi * |w.im| * δ * |(m : ℝ)| := by rw [← abs_of_pos hp, hα_abs]; ring
      linarith)

private lemma bernoulli_n_fold_conv_Ioo {n N : ℕ} (hn : 2 ≤ n) (hN : 1 ≤ N)
    {ω : Fin n → ℂ} (hω_im : ∀ i j, i ≠ j → (ω i / ω j).im ≠ 0)
    {y : Fin n → ℝ} (hy : ∀ i, y i ∈ Set.Ioo (0 : ℝ) 1) :
    (∀ i : Fin n, Summable fun m : {m : ℤ // m ≠ 0} ↦ bConvTerm N ω y i m.1) ∧
      bConvLhs N ω y =
        -∑ i : Fin n, (1 / ω i) * ∑' m : {m : ℤ // m ≠ 0}, bConvTerm N ω y i m.1 := by
  have hω0 : ∀ i, ω i ≠ 0 := omega_ne_zero_of_im_div_ne_zero hn hω_im
  let R := N + n - 1; have hR : 1 ≤ R := by dsimp [R]; omega
  let S : ℕ → Finset ℤ := fun M ↦ (Finset.Icc (-(M : ℤ)) M).erase 0
  let x : Fin n → ℤ → ℂ := fun i m ↦ 2 * Real.pi * Complex.I * (m : ℂ) / ω i
  let a : Fin n → ℤ → ℂ := fun i m ↦ Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (y i : ℂ))
  have hfin (M : ℕ) : ∑ k ∈ convIdx n N, ∏ i : Fin n, (if k i = 0 then 1 / ω i else -(1 / ω i) *
        dirichletFiniteSum (S M) (x i) (a i) (k i)) = -(∏ l : Fin n, 1 / ω l) * ∑ i : Fin n,
      dirichletFiniteSum (S M) (x i) (fun m ↦ a i m * ∏ j ∈ Finset.univ.erase i,
        (1 - zetaGenFunFinite (S M) (x j) (a j) (x i m))) R := by
    dsimp [convIdx]; rw [show N + n = R + 1 by dsimp [R]; omega]
    exact zero_padded_iteratedDirichletConv_finite hR (fun _ ↦ S M) x a ω
      (fun i m hm ↦ two_pi_I_mul_div_ne_zero (hω0 i) (Finset.mem_erase.mp hm).1)
      (fun i j hij m₁ hm₁ m₂ hm₂ ↦ two_pi_I_mul_div_ne_of_im_ne (hω0 i) (hω0 j) (hω_im i j hij)
        (Finset.mem_erase.mp hm₁).1 (Finset.mem_erase.mp hm₂).1)
  have hLHS_lim : Filter.Tendsto (fun M : ℕ ↦ ∑ k ∈ convIdx n N, ∏ i : Fin n,
        (if k i = 0 then 1 / ω i else -(1 / ω i) * dirichletFiniteSum (S M) (x i) (a i) (k i)))
      Filter.atTop (nhds (bConvLhs N ω y)) := by
    refine tendsto_finsetSum _ fun k _ ↦ tendsto_finsetProd _ fun i _ ↦ ?_
    rcases eq_or_ne (k i) 0 with h0 | hpos; · simp [h0, one_div]
    simp only [hpos, ↓reduceIte]
    have hpow_alg : -(1 / ω i) * (-ω i ^ k i * (bernoulliFun (k i) (y i) : ℂ) /
          ((k i).factorial : ℂ)) =
        ω i ^ ((k i : ℤ) - 1) * (bernoulliFun (k i) (y i) : ℂ) / ((k i).factorial : ℂ) := by
      rw [zpow_sub₀ (hω0 i) (k i) 1, zpow_natCast, zpow_one]
      field_simp [hω0 i, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k i))]
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hpos)) with h1 | hk2
    · have ht := (tendsto_bernoulli_dirichletFiniteSum_one (hy i) (hω0 i)).const_mul (-(1 / ω i))
      rw [show -(1 / ω i) * (-ω i * (bernoulliFun 1 (y i) : ℂ)) = ω i ^ ((k i : ℤ) - 1) *
        (bernoulliFun (k i) (y i) : ℂ) / ((k i).factorial : ℂ) from by
        simpa [← h1] using hpow_alg] at ht
      exact ht.congr fun M ↦ by rw [← h1]
    · have ht := (tendsto_bernoulli_dirichletFiniteSum_ge_two hk2
        (Set.Ioo_subset_Icc_self (hy i)) (hω0 i)).const_mul (-(1 / ω i))
      rwa [hpow_alg] at ht
  have hRHS_lim_i : ∀ i : Fin n, Summable (fun m : {m : ℤ // m ≠ 0} ↦ bConvTerm N ω y i m.1) ∧
      Filter.Tendsto (fun M : ℕ ↦ -(∏ l : Fin n, 1 / ω l) * dirichletFiniteSum (S M) (x i)
        (fun m ↦ a i m * ∏ j ∈ Finset.univ.erase i,
          (1 - zetaGenFunFinite (S M) (x j) (a j) (x i m))) R)
      Filter.atTop (nhds ((1 / ω i) * -∑' m : {m : ℤ // m ≠ 0}, bConvTerm N ω y i m.1)) := by
    intro i
    let F : ℕ → {m : ℤ // m ≠ 0} → ℂ := fun M m ↦
      if m.1.natAbs ≤ M then -(∏ l : Fin n, 1 / ω l) * (a i m.1 * ∏ j ∈ Finset.univ.erase i,
        (1 - zetaGenFunFinite (S M) (x j) (a j) (x i m.1))) / (x i m.1) ^ R else 0
    have hC : ∀ j : Fin n, ∃ Cj ≥ 0, (j ≠ i → ∀ (M : ℕ) {m : ℤ}, m ≠ 0 →
        ‖1 - zetaGenFunFinite (S M) (x j) (a j) (x i m)‖ ≤ Cj) := fun j ↦ by
      by_cases hji : j = i; · exact ⟨0, le_rfl, fun h _ _ ↦ absurd hji h⟩
      obtain ⟨Cj, _, hBj⟩ :=
        exists_bound_zetaGenFunFinite (hω0 i) (hω0 j) (hω_im i j (Ne.symm hji)) (hy j)
      exact ⟨1 + Cj, by linarith, fun _ M {m} hm ↦
        (norm_sub_le (1 : ℂ) _).trans (by rw [norm_one]; linarith [hBj M hm])⟩
    choose Cj hCj_nn hBj using hC
    let Cp := ∏ j ∈ Finset.univ.erase i, Cj j
    let Ct := (∏ l : Fin n, 1 / ‖ω l‖) * Cp * (‖ω i‖ / (2 * Real.pi)) ^ R
    have hCt : 0 ≤ Ct := mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ by positivity)
      (Finset.prod_nonneg fun j _ ↦ hCj_nn j)) (by positivity)
    have hbound (M : ℕ) (m : {m : ℤ // m ≠ 0}) : ‖F M m‖ ≤ Ct / |(m.1 : ℝ)| ^ 2 := by
      dsimp [F]; split_ifs; swap; · rw [norm_zero]; exact div_nonneg hCt (sq_nonneg _)
      have hpl : ‖∏ j ∈ Finset.univ.erase i, (1 - zetaGenFunFinite (S M) (x j) (a j) (x i m.1))‖
          ≤ Cp := (norm_prod _ _).trans_le (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
        fun j hj ↦ hBj j (Finset.mem_erase.mp hj).1 M m.2)
      rw [norm_div, div_eq_mul_inv, norm_mul, norm_mul, norm_neg, norm_prod,
        norm_exp_two_pi_I_int_real, one_mul, norm_inv_two_pi_I_mul_div_pow (hω0 i) m.2 R]
      simp only [one_div, norm_inv]
      calc _ ≤ (∏ l : Fin n, ‖ω l‖⁻¹) * Cp * ((‖ω i‖ / (2 * Real.pi)) ^ R / |(m.1 : ℝ)| ^ R) :=
            by gcongr
        _ = Ct / |(m.1 : ℝ)| ^ R := by dsimp [Ct]; simp only [one_div]; ring
        _ ≤ Ct / |(m.1 : ℝ)| ^ 2 := div_le_div_of_nonneg_left hCt
            (sq_pos_of_pos (abs_pos.mpr (Int.cast_ne_zero.mpr m.2)))
            (pow_le_pow_right₀ (abs_ge_one_of_ne_zero m.2) (by dsimp [R]; omega))
    have hpt (m : {m : ℤ // m ≠ 0}) : Filter.Tendsto (fun M ↦ F M m) Filter.atTop
        (nhds (-(1 / ω i) * bConvTerm N ω y i m.1)) := by
      have htot := (((tendsto_finsetProd (Finset.univ.erase i) fun j hj ↦ by
        have ht := (tendsto_const_nhds (x := (1 : ℂ))).sub (psi_bernoulli_genfun (hω0 j)
          (two_pi_I_mul_div_ne_zero (hω0 i) m.2) (fun k hk ↦ two_pi_I_mul_div_ne_of_im_ne
            (hω0 j) (hω0 i) (im_div_swap_ne_zero (hω_im i j
              (Finset.mem_erase.mp hj).1.symm)) hk m.2) (hy j))
        rwa [sub_sub_cancel, show ω j * x i m.1 * Complex.exp (ω j * x i m.1 * (y j : ℂ)) /
            (Complex.exp (ω j * x i m.1) - 1) = (ω j * x i m.1) * expSubOneQuot m.1 (ω j / ω i)
            (y j) by dsimp [x, expSubOneQuot]; field_simp [hω0 i]] at ht
        ).const_mul (a i m.1)).const_mul (-(∏ l : Fin n, 1 / ω l))).div_const ((x i m.1) ^ R)
      have hωp : (∏ l : Fin n, 1 / ω l) * ∏ j ∈ Finset.univ.erase i, ω j = 1 / ω i := by
        rw [← Finset.mul_prod_erase Finset.univ (fun l ↦ 1 / ω l) (Finset.mem_univ i), mul_assoc,
          ← Finset.prod_mul_distrib, Finset.prod_eq_one fun j _ ↦ one_div_mul_cancel (hω0 j),
          mul_one]
      have hX_ne := two_pi_I_mul_div_ne_zero (hω0 i) m.2
      have hX0 : (x i m.1) ^ (n - 1) ≠ 0 := pow_ne_zero _ hX_ne
      have hXN : (x i m.1) ^ N ≠ 0 := pow_ne_zero _ hX_ne
      rw [show -(∏ l : Fin n, 1 / ω l) * (a i m.1 * ∏ j ∈ Finset.univ.erase i,
            (ω j * x i m.1 * expSubOneQuot m.1 (ω j / ω i) (y j))) / (x i m.1) ^ R =
          -(1 / ω i) * bConvTerm N ω y i m.1 by
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
          card_univ_erase_fin, show (x i m.1) ^ R = (x i m.1) ^ (n - 1) * (x i m.1) ^ N by
            rw [← pow_add]; congr 1; dsimp [R]; omega]
        dsimp [bConvTerm, a]
        change -(∏ l : Fin n, 1 / ω l) * (a i m.1 * ((∏ j ∈ Finset.univ.erase i, ω j) *
            (x i m.1) ^ (n - 1) * ∏ j ∈ Finset.univ.erase i,
              expSubOneQuot m.1 (ω j / ω i) (y j))) /
          ((x i m.1) ^ (n - 1) * (x i m.1) ^ N) =
          -(1 / ω i) * (a i m.1 / (x i m.1) ^ N *
            ∏ j ∈ Finset.univ.erase i, expSubOneQuot m.1 (ω j / ω i) (y j))
        rw [← hωp]; field_simp [hX0, hXN]] at htot
      exact htot.congr' (by
        filter_upwards [Filter.eventually_ge_atTop m.1.natAbs] with M hM
        simp only [F, hM, ↓reduceIte, S, x, a])
    have hsum_bd := summable_div_abs_pow_sub (· ≠ 0) (fun _ h ↦ h) (le_refl 2) Ct
    have htan :=
      tendsto_tsum_of_dominated_convergence hsum_bd hpt (Filter.Eventually.of_forall hbound)
    have hsum_neg : Summable (fun m : {m : ℤ // m ≠ 0} ↦ -(1 / ω i) * bConvTerm N ω y i m.1) :=
      hsum_bd.of_norm_bounded fun m ↦ by
        simpa using le_of_tendsto (hpt m).norm (Filter.Eventually.of_forall fun M ↦ hbound M m)
    refine ⟨by simpa [mul_assoc, hω0 i] using hsum_neg.mul_left (-ω i), ?_⟩
    have htsum_eq (M : ℕ) : ∑' m : {m : ℤ // m ≠ 0}, F M m = -(∏ l : Fin n, 1 / ω l) *
        dirichletFiniteSum (S M) (x i) (fun m ↦ a i m * ∏ j ∈ Finset.univ.erase i,
          (1 - zetaGenFunFinite (S M) (x j) (a j) (x i m))) R := by
      rw [tsum_eq_sum (s := (S M).subtype (· ≠ 0)) fun m hm ↦ by
        simp only [Finset.mem_subtype, S, Finset.mem_erase, Finset.mem_Icc, m.2, ne_eq,
          not_false_eq_true, true_and, not_and, not_le] at hm
        simp [F, Nat.not_le_of_gt (by omega : M < m.1.natAbs)], dirichletFiniteSum_apply,
        Finset.mul_sum]
      exact Finset.sum_bij (fun m _ ↦ m.1) (fun _ hm ↦ Finset.mem_subtype.mp hm)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun m hm ↦ ⟨⟨m, (Finset.mem_erase.mp hm).1⟩, Finset.mem_subtype.mpr hm, rfl⟩)
        (fun m hm ↦ by
          have := Finset.mem_Icc.mp (Finset.mem_erase.mp (Finset.mem_subtype.mp hm)).2
          simp only [F, (by omega : m.1.natAbs ≤ M), ↓reduceIte]; ring)
    simp_rw [htsum_eq] at htan; rw [tsum_mul_left] at htan
    rwa [show -(1 / ω i) * ∑' m : {m : ℤ // m ≠ 0}, bConvTerm N ω y i m.1 =
      (1 / ω i) * -∑' m : {m : ℤ // m ≠ 0}, bConvTerm N ω y i m.1 by ring] at htan
  refine ⟨fun i ↦ (hRHS_lim_i i).1, ?_⟩
  have hRHS_lim := tendsto_finsetSum Finset.univ fun i _ ↦ (hRHS_lim_i i).2
  simp_rw [← Finset.mul_sum] at hRHS_lim; simp_rw [hfin] at hLHS_lim
  rw [tendsto_nhds_unique hLHS_lim hRHS_lim, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma exists_seq_Ioo_tendsto {n : ℕ} {b : ℝ} (hb : 0 < b) {x : Fin n → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc 0 b) :
    ∃ s : ℕ → Fin n → ℝ, (∀ r i, s r i ∈ Set.Ioo 0 b) ∧
      ∀ i, Filter.Tendsto (fun r ↦ s r i) Filter.atTop (nhds (x i)) := by
  refine ⟨fun r i ↦ (1 - 1 / ((r + 3 : ℕ) : ℝ)) * x i + b / (2 * ((r + 3 : ℕ) : ℝ)),
    fun r i ↦ ?_, fun i ↦ ?_⟩
  · have hr3 : (3 : ℝ) ≤ ((r + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ r + 3)
    have : 0 ≤ 1 - 1 / ((r + 3 : ℕ) : ℝ) := by
      linarith [div_le_one_of_le₀ (by linarith : (1 : ℝ) ≤ ((r + 3 : ℕ) : ℝ)) (by linarith)]
    have : (1 - 1 / ((r + 3 : ℕ) : ℝ)) * b + b / (2 * ((r + 3 : ℕ) : ℝ)) =
        b - b / (2 * ((r + 3 : ℕ) : ℝ)) := by
      field_simp [(by linarith : ((r + 3 : ℕ) : ℝ) ≠ 0)]; ring
    exact ⟨by nlinarith [(hx i).1, (by positivity : 0 < b / (2 * ((r + 3 : ℕ) : ℝ)))],
      by nlinarith [(hx i).2, (by positivity : 0 < b / (2 * ((r + 3 : ℕ) : ℝ)))]⟩
  · have h3 := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (Filter.tendsto_add_atTop_nat 3)
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop h3)).mul_const (x i)).add
      ((tendsto_const_nhds (x := b)).div_atTop (Filter.Tendsto.const_mul_atTop zero_lt_two h3))

private lemma tendsto_tsum_exp_prod_of_bound {n : ℕ} {P : ℤ → Prop} (hP : ∀ m, P m → m ≠ 0)
    {p : ℕ} (hp : 2 ≤ p) (main : Fin n → {m : ℤ // P m} → ℝ → ℂ)
    (other : Fin n → Fin n → {m : ℤ // P m} → ℝ → ℂ) {ySeq : ℕ → Fin n → ℝ} {y : Fin n → ℝ}
    (hmain_t : ∀ i m,
      Filter.Tendsto (fun r ↦ main i m (ySeq r i)) Filter.atTop (nhds (main i m (y i))))
    (hother_t : ∀ i j m, j ∈ Finset.univ.erase i →
      Filter.Tendsto (fun r ↦ other i j m (ySeq r j)) Filter.atTop (nhds (other i j m (y j))))
    (hbd : ∀ i, ∃ C ≥ 0, ∀ r m,
      ‖main i m (ySeq r i) * ∏ j ∈ Finset.univ.erase i, other i j m (ySeq r j)‖ ≤
        C / |(m.1 : ℝ)| ^ p) (i : Fin n) :
    Filter.Tendsto (fun r ↦ ∑' m : {m : ℤ // P m},
        main i m (ySeq r i) * ∏ j ∈ Finset.univ.erase i, other i j m (ySeq r j))
      Filter.atTop (nhds (∑' m : {m : ℤ // P m},
        main i m (y i) * ∏ j ∈ Finset.univ.erase i, other i j m (y j))) := by
  obtain ⟨C, _, hC⟩ := hbd i
  exact tendsto_tsum_of_dominated_convergence (summable_div_abs_pow_sub P hP hp C)
    (fun m ↦ (hmain_t i m).mul (tendsto_finsetProd _ fun j hj ↦ hother_t i j m hj))
    (Filter.Eventually.of_forall fun r m ↦ hC r m)

/-- $n$-fold Bernoulli polynomial convolution identity (`thm:Bernoulli n terms`,
`eq:Bernoulli n terms`) for `2 ≤ N` on `[0, 1]^n`. -/
theorem bernoulli_n_fold_conv {n N : ℕ} (hn : 2 ≤ n) (hN : 2 ≤ N) {ω : Fin n → ℂ}
    (hω_im : ∀ i j, i ≠ j → (ω i / ω j).im ≠ 0)
    {y : Fin n → ℝ} (hy : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1) :
    ∑ k ∈ (Fintype.piFinset fun _ : Fin n ↦ Finset.range (N + n)).filter
        (fun k ↦ ∑ i, k i = N + n - 1),
      ∏ i : Fin n,
        ω i ^ ((k i : ℤ) - 1) * (bernoulliFun (k i) (y i) : ℂ) / ((k i).factorial : ℂ) =
    -∑ i : Fin n, (1 / ω i) *
      ∑' m : {m : ℤ // m ≠ 0},
        (Complex.exp (2 * Real.pi * Complex.I * (m.1 : ℂ) * (y i : ℂ)) /
          (2 * Real.pi * Complex.I * (m.1 : ℂ) / ω i) ^ N) *
          ∏ j ∈ Finset.univ.erase i,
            Complex.exp (2 * Real.pi * Complex.I * (m.1 : ℂ) * (ω j / ω i) * (y j : ℂ)) /
              (Complex.exp (2 * Real.pi * Complex.I * (m.1 : ℂ) * (ω j / ω i)) - 1) := by
  have hω0 := omega_ne_zero_of_im_div_ne_zero hn hω_im
  obtain ⟨ySeq, hySeq_mem, hySeq_lim⟩ := exists_seq_Ioo_tendsto zero_lt_one hy
  change bConvLhs N ω y = -∑ i : Fin n, (1 / ω i) * ∑' m : {m : ℤ // m ≠ 0}, bConvTerm N ω y i m.1
  have hLHS_lim : Filter.Tendsto (fun r ↦ bConvLhs N ω (ySeq r)) Filter.atTop
      (nhds (bConvLhs N ω y)) :=
    tendsto_convLhs_poly (N := N) bernoulliFun continuous_bernoulliFun ω hySeq_lim
  have hRHS_lim : Filter.Tendsto (fun r ↦ -∑ i : Fin n, (1 / ω i) *
        ∑' m : {m : ℤ // m ≠ 0}, bConvTerm N ω (ySeq r) i m.1) Filter.atTop
      (nhds (-∑ i : Fin n, (1 / ω i) * ∑' m : {m : ℤ // m ≠ 0}, bConvTerm N ω y i m.1)) := by
    refine Filter.Tendsto.neg (tendsto_finsetSum _ fun i _ ↦ Filter.Tendsto.const_mul _ ?_)
    refine tendsto_tsum_exp_prod_of_bound (fun _ h ↦ h) hN (fun i m t ↦ Complex.exp
      (2 * Real.pi * Complex.I * (m.1 : ℂ) * (t : ℂ)) / (2 * Real.pi * Complex.I * (m.1 : ℂ) /
      ω i) ^ N) (fun i j m t ↦ expSubOneQuot m.1 (ω j / ω i) t)
      (fun i m ↦ (tendsto_exp_mul_ofReal _ (hySeq_lim i)).div_const _)
      (fun i j m _ ↦ (tendsto_exp_mul_ofReal _ (hySeq_lim j)).div_const _) (fun i ↦ ?_) i
    let Cp := ∏ j ∈ Finset.univ.erase i, (1 / (1 - Real.exp (-2 * Real.pi * |(ω j / ω i).im|)))
    have hCp : 0 ≤ Cp := Finset.prod_nonneg fun j hj ↦ by
      rw [show -2 * Real.pi * |(ω j / ω i).im| = -(2 * Real.pi) * |(ω j / ω i).im| by ring]
      exact one_div_one_sub_exp_neg_nonneg (by positivity) (hω_im j i (Finset.mem_erase.mp hj).1)
    refine ⟨(‖ω i‖ / (2 * Real.pi)) ^ N * Cp, mul_nonneg (by positivity) hCp, fun r m ↦ ?_⟩
    rw [norm_mul, norm_div, div_eq_mul_inv, norm_exp_two_pi_I_int_real, one_mul,
      norm_inv_two_pi_I_mul_div_pow (hω0 i) m.2 N]
    refine (mul_le_mul_of_nonneg_left ((norm_prod _ _).trans_le (Finset.prod_le_prod₀
      (fun _ _ ↦ norm_nonneg _) fun j hj ↦ by
        have hle := norm_exp_div_exp_sub_one_le (hω_im j i (Finset.mem_erase.mp hj).1) le_rfl
          (by rw [sub_zero]; exact Set.Ioo_subset_Icc_self (hySeq_mem r j)) m.2
        simpa only [mul_zero, zero_mul, Real.exp_zero] using hle))
      (by positivity)).trans_eq (by ring)
  simp_rw [fun r ↦ (bernoulli_n_fold_conv_Ioo hn (le_trans one_le_two hN) hω_im
    (hySeq_mem r)).2] at hLHS_lim
  exact tendsto_nhds_unique hLHS_lim hRHS_lim

/-- $n$-fold Bernoulli polynomial convolution identity (`N = 1`) in `tsum` form on `(0, 1)^n`. -/
theorem bernoulli_n_fold_conv_one_tsum {n : ℕ} (hn : 2 ≤ n) {ω : Fin n → ℂ}
    (hω_im : ∀ i j, i ≠ j → (ω i / ω j).im ≠ 0)
    {y : Fin n → ℝ} (hy : ∀ i, y i ∈ Set.Ioo (0 : ℝ) 1) :
    ∑ k ∈ (Fintype.piFinset fun _ : Fin n ↦ Finset.range (1 + n)).filter
        (fun k ↦ ∑ i, k i = n),
      ∏ i : Fin n,
        ω i ^ ((k i : ℤ) - 1) * (bernoulliFun (k i) (y i) : ℂ) / ((k i).factorial : ℂ) =
    -∑ i : Fin n, (1 / ω i) *
      ∑' m : {m : ℤ // m ≠ 0},
        (Complex.exp (2 * Real.pi * Complex.I * (m.1 : ℂ) * (y i : ℂ)) /
          (2 * Real.pi * Complex.I * (m.1 : ℂ) / ω i)) *
          ∏ j ∈ Finset.univ.erase i,
            Complex.exp (2 * Real.pi * Complex.I * (m.1 : ℂ) * (ω j / ω i) * (y j : ℂ)) /
              (Complex.exp (2 * Real.pi * Complex.I * (m.1 : ℂ) * (ω j / ω i)) - 1) := by
  simpa [bConvLhs, bConvTerm, expSubOneQuot] using
    (bernoulli_n_fold_conv_Ioo hn le_rfl hω_im hy).2

/-- $n$-fold Bernoulli polynomial convolution identity (`N = 1`) via symmetric partial sums on
`(0, 1)^n`. -/
theorem bernoulli_n_fold_conv_one {n : ℕ} (hn : 2 ≤ n) {ω : Fin n → ℂ}
    (hω_im : ∀ i j, i ≠ j → (ω i / ω j).im ≠ 0)
    {y : Fin n → ℝ} (hy : ∀ i, y i ∈ Set.Ioo (0 : ℝ) 1) :
    Filter.Tendsto
      (fun M : ℕ ↦ -∑ i : Fin n, (1 / ω i) *
        ∑ m ∈ (Finset.Icc (-(M : ℤ)) M).erase 0,
          (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (y i : ℂ)) /
            (2 * Real.pi * Complex.I * (m : ℂ) / ω i)) *
            ∏ j ∈ Finset.univ.erase i,
              Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (ω j / ω i) * (y j : ℂ)) /
                (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (ω j / ω i)) - 1))
      Filter.atTop
      (nhds (∑ k ∈ (Fintype.piFinset fun _ : Fin n ↦ Finset.range (1 + n)).filter
          (fun k ↦ ∑ i, k i = n),
        ∏ i : Fin n,
          ω i ^ ((k i : ℤ) - 1) * (bernoulliFun (k i) (y i) : ℂ) / ((k i).factorial : ℂ))) := by
  obtain ⟨hsum, heq⟩ := bernoulli_n_fold_conv_Ioo hn le_rfl hω_im hy
  dsimp [bConvLhs, bConvTerm, expSubOneQuot] at hsum heq
  simp only [Nat.add_sub_cancel_left, pow_one] at hsum heq; rw [heq]
  refine Filter.Tendsto.neg (tendsto_finsetSum _ fun i _ ↦ Filter.Tendsto.const_mul _ ?_)
  exact (tendsto_symmSum_of_hasSum_nz (hsum i).hasSum).congr fun M ↦
    Finset.sum_congr rfl fun m hm ↦ by simp [(Finset.mem_erase.mp hm).1]

private lemma two_fold_im_ne_zero {ω₁ ω₂ : ℂ} (hω : (ω₁ / ω₂).im ≠ 0) :
    (∀ i j : Fin 2, i ≠ j → (![ω₁, ω₂] i / ![ω₁, ω₂] j).im ≠ 0) ∧ ω₁ ≠ 0 ∧ ω₂ ≠ 0 := by
  have him : ∀ i j : Fin 2, i ≠ j → (![ω₁, ω₂] i / ![ω₁, ω₂] j).im ≠ 0 := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | exact hω | exact im_div_swap_ne_zero hω
  exact ⟨him, omega_ne_zero_of_im_div_ne_zero (le_refl 2) him 0,
    omega_ne_zero_of_im_div_ne_zero (le_refl 2) him 1⟩

private lemma two_fold_lhs_eq (N : ℕ) {ω₁ ω₂ : ℂ} (hω1 : ω₁ ≠ 0) (hω2 : ω₂ ≠ 0) (y₁ y₂ : ℝ) :
    (ω₁ * ω₂) * ∑ k ∈ (Fintype.piFinset fun _ : Fin 2 ↦ Finset.range (N + 2)).filter
        (fun k ↦ ∑ i, k i = N + 1), ∏ i : Fin 2, ![ω₁, ω₂] i ^ ((k i : ℤ) - 1) *
        (bernoulliFun (k i) (![y₁, y₂] i) : ℂ) / ((k i).factorial : ℂ) =
      ∑ k ∈ Finset.range (N + 2), ω₁ ^ k * (bernoulliFun k y₁ : ℂ) / (k.factorial : ℂ) *
        (ω₂ ^ (N + 1 - k) * (bernoulliFun (N + 1 - k) y₂ : ℂ) / ((N + 1 - k).factorial : ℂ)) := by
  have hs {k : Fin 2 → ℕ} (hk : k ∈ (Fintype.piFinset fun _ : Fin 2 ↦
      Finset.range (N + 2)).filter (fun k ↦ ∑ i, k i = N + 1)) : k 0 + k 1 = N + 1 := by
    simpa [Fin.sum_univ_two] using (Finset.mem_filter.mp hk).2
  rw [Finset.mul_sum]; refine Finset.sum_nbij' (fun k ↦ k 0) (fun k ↦ ![k, N + 1 - k])
    (fun k hk ↦ (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hk).1) 0)
    (fun k hk ↦ Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr
      (by fin_cases i <;> dsimp <;> rw [Finset.mem_range] at hk <;> omega),
      by simp [Fin.sum_univ_two]; rw [Finset.mem_range] at hk; omega⟩)
    (fun k hk ↦ by have := hs hk; ext i; fin_cases i <;> [simp; (simp; omega)]) (fun _ _ ↦ rfl)
    (fun k hk ↦ by
      have := hs hk
      have hz {c : ℂ} (hc : c ≠ 0) (d : ℕ) : c * c ^ ((d : ℤ) - 1) = c ^ d := by
        rw [← zpow_one_add₀ hc, show (1 : ℤ) + ((d : ℤ) - 1) = (d : ℤ) by ring, zpow_natCast]
      rw [Fin.prod_univ_two, show N + 1 - k 0 = k 1 by omega]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [← hz hω1 (k 0), ← hz hω2 (k 1)]; ring)

private lemma two_fold_rhs_eq {ω₁ ω₂ : ℂ} (hω1 : ω₁ ≠ 0) (hω2 : ω₂ ≠ 0) (a b : ℂ) :
    (ω₁ * ω₂) * -(1 / ω₁ * a + 1 / ω₂ * b) = -ω₁ * b - ω₂ * a := by
  field_simp [hω1, hω2]; ring

/-- Two-fold Bernoulli polynomial convolution identity (`eq:Bernoulli 2 terms`) for `2 ≤ N` on
`[0, 1] × [0, 1]`. -/
theorem bernoulli_two_fold_conv {N : ℕ} (hN : 2 ≤ N) {ω₁ ω₂ : ℂ}
    (hω : (ω₁ / ω₂).im ≠ 0) {y₁ y₂ : ℝ} (hy₁ : y₁ ∈ Set.Icc (0 : ℝ) 1)
    (hy₂ : y₂ ∈ Set.Icc (0 : ℝ) 1) :
    ∑ k ∈ Finset.range (N + 2),
        ω₁ ^ k * (bernoulliFun k y₁ : ℂ) / (k.factorial : ℂ) *
          (ω₂ ^ (N + 1 - k) * (bernoulliFun (N + 1 - k) y₂ : ℂ) /
            ((N + 1 - k).factorial : ℂ)) =
      -ω₁ *
        ∑' m : {m : ℤ // m ≠ 0},
          (Complex.exp (2 * Real.pi * Complex.I * (m.1 : ℂ) * (y₂ : ℂ)) /
            (2 * Real.pi * Complex.I * (m.1 : ℂ) / ω₂) ^ N) *
            (Complex.exp (2 * Real.pi * Complex.I * (m.1 : ℂ) * (ω₁ / ω₂) * (y₁ : ℂ)) /
              (Complex.exp (2 * Real.pi * Complex.I * (m.1 : ℂ) * (ω₁ / ω₂)) - 1)) -
      ω₂ *
        ∑' m : {m : ℤ // m ≠ 0},
          (Complex.exp (2 * Real.pi * Complex.I * (m.1 : ℂ) * (y₁ : ℂ)) /
            (2 * Real.pi * Complex.I * (m.1 : ℂ) / ω₁) ^ N) *
            (Complex.exp (2 * Real.pi * Complex.I * (m.1 : ℂ) * (ω₂ / ω₁) * (y₂ : ℂ)) /
              (Complex.exp (2 * Real.pi * Complex.I * (m.1 : ℂ) * (ω₂ / ω₁)) - 1)) := by
  obtain ⟨hω_im, hω1, hω2⟩ := two_fold_im_ne_zero hω
  have hconv := congrArg (fun z ↦ (ω₁ * ω₂) * z) (bernoulli_n_fold_conv (le_refl 2) hN hω_im
    (y := ![y₁, y₂]) fun i ↦ by fin_cases i <;> [exact hy₁; exact hy₂])
  rw [show N + 2 - 1 = N + 1 by omega, two_fold_lhs_eq N hω1 hω2 y₁ y₂] at hconv
  rw [hconv, Fin.sum_univ_two, show Finset.univ.erase (0 : Fin 2) = {1} by decide,
    show Finset.univ.erase (1 : Fin 2) = {0} by decide]
  simp only [Finset.prod_singleton, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]; exact two_fold_rhs_eq hω1 hω2 _ _

/-- Two-fold Bernoulli polynomial convolution identity (`N = 1`) via symmetric partial sums on
`(0, 1) × (0, 1)`. -/
theorem bernoulli_two_fold_conv_one {ω₁ ω₂ : ℂ} (hω : (ω₁ / ω₂).im ≠ 0) {y₁ y₂ : ℝ}
    (hy₁ : y₁ ∈ Set.Ioo (0 : ℝ) 1) (hy₂ : y₂ ∈ Set.Ioo (0 : ℝ) 1) :
    Filter.Tendsto
      (fun M : ℕ ↦
        -ω₁ *
          ∑ m ∈ (Finset.Icc (-(M : ℤ)) M).erase 0,
            (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (y₂ : ℂ)) /
              (2 * Real.pi * Complex.I * (m : ℂ) / ω₂)) *
              (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (ω₁ / ω₂) * (y₁ : ℂ)) /
                (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (ω₁ / ω₂)) - 1)) -
        ω₂ *
          ∑ m ∈ (Finset.Icc (-(M : ℤ)) M).erase 0,
            (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (y₁ : ℂ)) /
              (2 * Real.pi * Complex.I * (m : ℂ) / ω₁)) *
              (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (ω₂ / ω₁) * (y₂ : ℂ)) /
                (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (ω₂ / ω₁)) - 1)))
      Filter.atTop
      (nhds (∑ k ∈ Finset.range 3,
        ω₁ ^ k * (bernoulliFun k y₁ : ℂ) / (k.factorial : ℂ) *
          (ω₂ ^ (2 - k) * (bernoulliFun (2 - k) y₂ : ℂ) / ((2 - k).factorial : ℂ)))) := by
  obtain ⟨hω_im, hω1, hω2⟩ := two_fold_im_ne_zero hω
  have ht := (bernoulli_n_fold_conv_one (le_refl 2) hω_im (y := ![y₁, y₂])
    fun i ↦ by fin_cases i <;> [exact hy₁; exact hy₂]).const_mul (ω₁ * ω₂)
  have hlhs := two_fold_lhs_eq 1 hω1 hω2 y₁ y₂
  simp only [show 1 + 2 = 3 by rfl, show 1 + 1 = 2 by rfl] at hlhs; rw [hlhs] at ht
  refine ht.congr fun M ↦ ?_
  simp only [Fin.sum_univ_two, show Finset.univ.erase (0 : Fin 2) = {1} by decide,
    show Finset.univ.erase (1 : Fin 2) = {0} by decide, Finset.prod_singleton,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  exact two_fold_rhs_eq hω1 hω2 _ _

end BernoulliConvolutions

section EulerConvolutions

private noncomputable def expAddOneQuot (m : ℤ) (w : ℂ) (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * w * (x : ℂ)) /
    (Complex.exp (Real.pi * Complex.I * (m : ℂ) * w) + 1)

private noncomputable def eulerLhs {n : ℕ} (N : ℕ) (ω : Fin n → ℂ) (x : Fin n → ℝ) : ℂ :=
  ∑ k ∈ convIdx n N, ∏ i : Fin n,
    ω i ^ ((k i : ℤ) - 1) * (eulerFun (k i) (2 * x i) : ℂ) / ((k i).factorial : ℂ)

private noncomputable def eulerFinalTerm {n : ℕ} (N : ℕ) (ω : Fin n → ℂ) (x : Fin n → ℝ)
    (i : Fin n) (m : ℤ) : ℂ :=
  (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (x i : ℂ)) /
      (2 * Real.pi * Complex.I * (m : ℂ)) /
    (2 * Real.pi * Complex.I * (m : ℂ) / ω i) ^ (N + n - 1)) *
    ∏ j ∈ Finset.univ.erase i, expAddOneQuot m (ω j / ω i) (x j)

/-- Integral representation of Euler polynomials in terms of Bernoulli polynomials:
$\int_x^{x + 1/2} B_k(y)\,\mathrm{d}y = E_k(2 x) / 2^{k + 1}$. -/
theorem integral_bernoulliFun_eq_eulerFun (k : ℕ) (x : ℝ) :
    ∫ y in x..(x + 1 / 2), bernoulliFun k y = eulerFun k (2 * x) / 2 ^ (k + 1) := by
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ by
      simpa [Nat.cast_add, Nat.cast_one, mul_div_cancel_left₀ _ hk1] using
        (hasDerivAt_bernoulliFun (k + 1) y).div_const ((k : ℝ) + 1))
    ((continuous_bernoulliFun k).intervalIntegrable _ _)]
  have hdup := bernoulliFun_duplication (k + 1) (2 * x)
  have heul := eulerFun_eq_bernoulliFun k (2 * x)
  rw [show 2 * x / 2 = x by ring, show (2 * x + 1) / 2 = x + 1 / 2 by ring] at hdup
  rw [show 2 * x / 2 = x by ring] at heul; rw [heul]
  set B1 := bernoulliFun (k + 1) x; set B2 := bernoulliFun (k + 1) (x + 1 / 2)
  set B3 := bernoulliFun (k + 1) (2 * x)
  field_simp [hk1, (by positivity : (2 : ℝ) ^ (k + 1) ≠ 0)]; linear_combination hdup

private lemma integral_exp_two_pi_I_mul_int {m : ℤ} (hm : m ≠ 0) (x : ℝ) :
    (∫ y in x..(x + 1 / 2), Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (y : ℂ))) =
      if Odd m then -2 * (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ)) /
        (2 * Real.pi * Complex.I * (m : ℂ))) else 0 := by
  rw [integral_exp_mul_complex (mul_ne_zero Complex.two_pi_I_ne_zero (Int.cast_ne_zero.mpr hm)),
    show 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * ((x + 1 / 2 : ℝ) : ℂ) = 2 * Real.pi *
      Complex.I * (m : ℂ) * (x : ℂ) + Real.pi * Complex.I * (m : ℂ) by push_cast; ring,
    Complex.exp_add]
  rcases Int.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Int.not_odd_iff_even.mpr ⟨k, rfl⟩), show Real.pi *
      Complex.I * ((k + k : ℤ) : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I]; simp
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨k, rfl⟩ h, show Real.pi * Complex.I * ((2 * k + 1 :
      ℤ) : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I]; ring

private lemma integral_exp_two_pi_I_mul_div {w : ℂ} (hw : w.im ≠ 0) {m : ℤ} (hm : m ≠ 0)
    (x : ℝ) : (∫ y in x..(x + 1 / 2), expSubOneQuot m w y) =
      expAddOneQuot m w x / (2 * Real.pi * Complex.I * (m : ℂ) * w) := by
  let α := Real.pi * Complex.I * (m : ℂ) * w
  have hc : 2 * Real.pi * Complex.I * (m : ℂ) * w ≠ 0 := mul_ne_zero
    (mul_ne_zero Complex.two_pi_I_ne_zero (Int.cast_ne_zero.mpr hm)) fun h ↦ hw (by simp [h])
  have hnorm : ‖Complex.exp α‖ ≠ 1 := by
    rw [Complex.norm_exp, ne_eq, Real.exp_eq_one_iff]
    simp [α, Complex.mul_re, Complex.mul_im, Real.pi_ne_zero, hm, hw]
  have h1 : Complex.exp α - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ hnorm (by rw [h, norm_one])
  have h2 : Complex.exp α + 1 ≠ 0 :=
    fun h ↦ hnorm (by rw [eq_neg_of_add_eq_zero_left h, norm_neg, norm_one])
  dsimp [expSubOneQuot, expAddOneQuot]
  rw [intervalIntegral.integral_div, integral_exp_mul_complex hc, show 2 * (Real.pi : ℂ) *
      Complex.I * (m : ℂ) * w * ((x + 1 / 2 : ℝ) : ℂ) = 2 * Real.pi * Complex.I * (m : ℂ) * w *
      (x : ℂ) + α by dsimp [α]; push_cast; ring, Complex.exp_add, show Complex.exp (2 * Real.pi
      * Complex.I * (m : ℂ) * w) - 1 = (Complex.exp α - 1) * (Complex.exp α + 1) by
      rw [show 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * w = α + α by dsimp [α]; ring,
        Complex.exp_add]; ring]
  dsimp [α] at h1 h2 ⊢; field_simp [hc, h1, h2]

private lemma norm_exp_div_exp_add_one_le {w : ℂ} (hw : w.im ≠ 0)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (1 / 2)) {m : ℤ} (hm : m ≠ 0) :
    ‖expAddOneQuot m w t‖ ≤ 1 / (1 - Real.exp (-Real.pi * |w.im|)) := by
  let β : ℝ := -Real.pi * (m : ℝ) * w.im
  have hns (s : ℝ) : ‖Complex.exp (Real.pi * Complex.I * (m : ℂ) * w * (s : ℂ))‖ =
      Real.exp (β * s) := by
    rw [Complex.norm_exp]; congr 1; simp [β, Complex.mul_re, Complex.mul_im]
  rw [expAddOneQuot, norm_div, show 2 * Real.pi * Complex.I * (m : ℂ) * w * (t : ℂ) =
      Real.pi * Complex.I * (m : ℂ) * w * ((2 * t : ℝ) : ℂ) by push_cast; ring, hns (2 * t),
    show -Real.pi * |w.im| = -(Real.pi * |w.im|) by ring]
  refine div_norm_exp_add_unit_le (mul_pos Real.pi_pos (abs_pos.mpr hw)) ?_ (by simpa using hns 1)
    norm_one zero_le_one (fun _ ↦ Real.exp_le_one_iff.mpr (by nlinarith [ht.1]))
    (fun _ ↦ by rw [mul_one]; exact Real.exp_le_exp.mpr (by nlinarith [ht.2]))
  rw [show |β| = Real.pi * |w.im| * |(m : ℝ)| from by
    dsimp [β]; rw [abs_mul, abs_mul, abs_neg, abs_of_pos Real.pi_pos]; ring]
  exact le_mul_of_one_le_right (by positivity) (abs_ge_one_of_ne_zero hm)

private noncomputable def eulerLhsFac {n : ℕ} (ω : Fin n → ℂ) (x : Fin n → ℝ)
    (k : ℕ) (y : Fin n → ℝ) (d : Fin n → ℕ) (i : Fin n) : ℂ :=
  if i.1 < k then ω i ^ ((d i : ℤ) - 1) *
    ((eulerFun (d i) (2 * x i) / 2 ^ (d i + 1) : ℝ) : ℂ) / ((d i).factorial : ℂ)
  else ω i ^ ((d i : ℤ) - 1) * (bernoulliFun (d i) (y i) : ℂ) / ((d i).factorial : ℂ)

private noncomputable def eulerRhsMain {n : ℕ} (N : ℕ) (ω : Fin n → ℂ) (x : Fin n → ℝ)
    (k : ℕ) (i : Fin n) (y : Fin n → ℝ) (m : {m : ℤ // m ≠ 0}) : ℂ :=
  if i.1 < k then
    if Odd m.1 then -2 * (Complex.exp (2 * Real.pi * Complex.I * (m.1 : ℂ) * (x i : ℂ)) /
      (2 * Real.pi * Complex.I * (m.1 : ℂ))) / (2 * Real.pi * Complex.I * (m.1 : ℂ) / ω i) ^ N
    else 0
  else Complex.exp (2 * Real.pi * Complex.I * (m.1 : ℂ) * (y i : ℂ)) /
    (2 * Real.pi * Complex.I * (m.1 : ℂ) / ω i) ^ N

private noncomputable def eulerRhsOther {n : ℕ} (ω : Fin n → ℂ) (x : Fin n → ℝ)
    (k : ℕ) (i j : Fin n) (y : Fin n → ℝ) (m : {m : ℤ // m ≠ 0}) : ℂ :=
  if j.1 < k then
    expAddOneQuot m.1 (ω j / ω i) (x j) / (2 * Real.pi * Complex.I * (m.1 : ℂ) * (ω j / ω i))
  else expSubOneQuot m.1 (ω j / ω i) (y j)

private noncomputable def eulerRhsTerm {n : ℕ} (N : ℕ) (ω : Fin n → ℂ) (x : Fin n → ℝ)
    (k : ℕ) (i : Fin n) (y : Fin n → ℝ) (m : {m : ℤ // m ≠ 0}) : ℂ :=
  eulerRhsMain N ω x k i y m * ∏ j ∈ Finset.univ.erase i, eulerRhsOther ω x k i j y m

private lemma eulerRhsTerm_continuous {n N : ℕ} (ω : Fin n → ℂ) (x : Fin n → ℝ)
    (k : ℕ) (i r₀ : Fin n) (y : Fin n → ℝ) (m : {m : ℤ // m ≠ 0}) :
    Continuous (fun t : ℝ ↦ eulerRhsTerm N ω x k i (Function.update y r₀ t) m) := by
  refine Continuous.mul ?_ (continuous_finsetProd _ fun j _ ↦ ?_)
  · by_cases hik : i.1 < k; · simpa [eulerRhsMain, hik] using continuous_const
    by_cases hir : i = r₀; · subst hir; simp only [eulerRhsMain, hik, ↓reduceIte,
      Function.update_self]; fun_prop
    simpa [eulerRhsMain, hik, hir] using continuous_const
  · by_cases hjk : j.1 < k; · simpa [eulerRhsOther, hjk] using continuous_const
    by_cases hjr : j = r₀; · subst hjr; simp only [eulerRhsOther, expSubOneQuot, hjk, ↓reduceIte,
      Function.update_self]; fun_prop
    simpa [eulerRhsOther, hjk, hjr] using continuous_const

private lemma eulerRhsTerm_bound {n N : ℕ} (hn : 2 ≤ n) (hN : 1 ≤ N) {ω : Fin n → ℂ}
    (hω_im : ∀ i j, i ≠ j → (ω i / ω j).im ≠ 0) {x : Fin n → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) (1 / 2)) {δ : ℝ} (hδ : 0 < δ) (i : Fin n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (z : Fin n → ℝ),
      (∀ r : Fin n, k ≤ r.1 → z r ∈ Set.Icc δ (1 - δ)) →
      ∀ m : {m : ℤ // m ≠ 0}, ‖eulerRhsTerm N ω x k i z m‖ ≤ C / |(m.1 : ℝ)| ^ 2 := by
  have hω0 := omega_ne_zero_of_im_div_ne_zero hn hω_im
  let Cmain := 2 * (‖ω i‖ / (2 * Real.pi)) ^ N
  let Bdec (j : Fin n) := max
    ((1 / (1 - Real.exp (-Real.pi * |(ω j / ω i).im|))) / (2 * Real.pi * ‖ω j / ω i‖))
    ((1 / (1 - Real.exp (-2 * Real.pi * |(ω j / ω i).im|))) / (2 * Real.pi * |(ω j / ω i).im| * δ))
  have hBnn j (hj : j ≠ i) : 0 ≤ Bdec j := le_max_of_le_left
    (div_nonneg (one_div_one_sub_exp_neg_nonneg Real.pi_pos (hω_im j i hj)) (by positivity))
  obtain ⟨j₀, hj₀⟩ := exists_ne_fin hn i
  have hj₀_m : j₀ ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hj₀, Finset.mem_univ _⟩
  let C := Cmain * Bdec j₀ * ∏ j ∈ (Finset.univ.erase i).erase j₀, Bdec j
  refine ⟨C, mul_nonneg (mul_nonneg (by positivity) (hBnn j₀ hj₀)) (Finset.prod_nonneg fun j hj ↦
    hBnn j (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1), fun k z hz m ↦ ?_⟩
  have hm1 := abs_ge_one_of_ne_zero m.2; have hm_pos : 0 < |(m.1 : ℝ)| := by linarith
  have hN_bd : ‖(2 * Real.pi * Complex.I * (m.1 : ℂ) / ω i) ^ N‖⁻¹ ≤
      (‖ω i‖ / (2 * Real.pi)) ^ N / |(m.1 : ℝ)| := by
    rw [norm_inv_two_pi_I_mul_div_pow (hω0 i) m.2 N]
    exact div_le_div_of_nonneg_left (by positivity) hm_pos (le_self_pow₀ hm1 (by omega))
  have hmain : ‖eulerRhsMain N ω x k i z m‖ ≤ Cmain / |(m.1 : ℝ)| := by
    dsimp [eulerRhsMain, Cmain]; split_ifs
    · have h1 : 1 / (2 * Real.pi * |(m.1 : ℝ)|) ≤ 1 :=
        div_le_one_of_le₀ (by nlinarith [Real.two_le_pi]) (by positivity)
      rw [norm_div, div_eq_mul_inv, norm_mul, norm_div, norm_neg, Complex.norm_ofNat,
        norm_exp_two_pi_I_int_real, norm_two_pi_I_int]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left h1 zero_le_two) hN_bd (by positivity)
        (by positivity)).trans_eq (by ring)
    · rw [norm_zero]; positivity
    · rw [norm_div, div_eq_mul_inv, norm_exp_two_pi_I_int_real, one_mul]
      exact (hN_bd.trans (le_mul_of_one_le_left (by positivity) one_le_two)).trans_eq (by ring)
  have hother j (hj : j ∈ Finset.univ.erase i) :
      ‖eulerRhsOther ω x k i j z m‖ ≤ Bdec j / |(m.1 : ℝ)| := by
    have hw := hω_im j i (Finset.mem_erase.mp hj).1; dsimp [eulerRhsOther]; split_ifs with hjk
    · rw [norm_div, show ‖2 * Real.pi * Complex.I * (m.1 : ℂ) * (ω j / ω i)‖ = 2 * Real.pi *
        ‖ω j / ω i‖ * |(m.1 : ℝ)| by rw [norm_mul, norm_two_pi_I_int]; ring]
      exact ((div_le_div_of_nonneg_right (norm_exp_div_exp_add_one_le hw (hx j) m.2)
        (by positivity)).trans_eq (by ring)).trans (div_le_div_of_nonneg_right
        (le_max_left _ _) hm_pos.le)
    · let c := 2 * Real.pi * |(ω j / ω i).im| * δ
      have hdp : 0 < 1 - Real.exp (-2 * Real.pi * |(ω j / ω i).im|) := by
        rw [show -2 * Real.pi * |(ω j / ω i).im| = -(2 * Real.pi * |(ω j / ω i).im|) by ring]
        exact one_sub_exp_neg_pos (by positivity)
      calc ‖expSubOneQuot m.1 (ω j / ω i) (z j)‖ ≤ Real.exp (-c * |(m.1 : ℝ)|) /
              (1 - Real.exp (-2 * Real.pi * |(ω j / ω i).im|)) := by
            simpa [c, mul_assoc] using norm_exp_div_exp_sub_one_le hw hδ.le (hz j (by omega)) m.2
        _ ≤ ((1 / (1 - Real.exp (-2 * Real.pi * |(ω j / ω i).im|))) / c) / |(m.1 : ℝ)| :=
            (div_le_div_of_nonneg_right (exp_neg_mul_le_div (by dsimp [c]; positivity) hm_pos)
              hdp.le).trans_eq (by ring)
        _ ≤ Bdec j / |(m.1 : ℝ)| := by gcongr; exact le_max_right _ _
  have hrest : ‖∏ j ∈ (Finset.univ.erase i).erase j₀, eulerRhsOther ω x k i j z m‖ ≤
      ∏ j ∈ (Finset.univ.erase i).erase j₀, Bdec j := (norm_prod _ _).trans_le
    (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j hj ↦ (hother j
      (Finset.mem_erase.mp hj).2).trans (div_le_self (hBnn j (Finset.mem_erase.mp
        (Finset.mem_erase.mp hj).2).1) hm1))
  dsimp [eulerRhsTerm]; rw [norm_mul, ← Finset.mul_prod_erase (Finset.univ.erase i) _ hj₀_m,
    norm_mul]
  exact (mul_le_mul hmain (mul_le_mul (hother j₀ hj₀_m) hrest (norm_nonneg _) (div_nonneg
    (hBnn j₀ hj₀) hm_pos.le)) (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)).trans_eq
    (by dsimp [C]; ring)

private lemma euler_n_fold_conv_step {n N : ℕ} (hn : 2 ≤ n) (hN : 1 ≤ N) {ω : Fin n → ℂ}
    (hω_im : ∀ i j, i ≠ j → (ω i / ω j).im ≠ 0) {x : Fin n → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) (1 / 2)) {δ : ℝ} (hδ : 0 < δ)
    (hsub_x : ∀ i, ∀ t ∈ Set.Icc (x i) (x i + 1 / 2), t ∈ Set.Icc δ (1 - δ)) {k : ℕ} (hk : k < n)
    (ih : ∀ y : Fin n → ℝ, (∀ r : Fin n, k ≤ r.1 → y r ∈ Set.Icc δ (1 - δ)) →
      ∑ d ∈ convIdx n N, ∏ i : Fin n, eulerLhsFac ω x k y d i =
      -∑ i : Fin n, (1 / ω i) * ∑' m : {m : ℤ // m ≠ 0}, eulerRhsTerm N ω x k i y m) :
    ∀ y : Fin n → ℝ, (∀ r : Fin n, k + 1 ≤ r.1 → y r ∈ Set.Icc δ (1 - δ)) →
      ∑ d ∈ convIdx n N, ∏ i : Fin n, eulerLhsFac ω x (k + 1) y d i =
      -∑ i : Fin n, (1 / ω i) * ∑' m : {m : ℤ // m ≠ 0}, eulerRhsTerm N ω x (k + 1) i y m := by
  intro y hy; let r₀ : Fin n := ⟨k, hk⟩
  have hiff {q : Fin n} (hq : q ≠ r₀) : q.1 < k + 1 ↔ q.1 < k := by
    have : q.1 ≠ k := fun h ↦ hq (Fin.ext h); omega
  have hr₀_lt : ¬(r₀.1 < k) := Nat.lt_irrefl k; have hr₀_succ : r₀.1 < k + 1 := Nat.lt_succ_self k
  have hsub_y {t : ℝ} (ht : t ∈ Set.Icc (x r₀) (x r₀ + 1 / 2)) (r : Fin n) (hr : k ≤ r.1) :
      Function.update y r₀ t r ∈ Set.Icc δ (1 - δ) := by
    by_cases hrr : r = r₀; · subst hrr; simpa using hsub_x r₀ _ ht
    · have : r.1 ≠ k := fun h ↦ hrr (Fin.ext h); simpa [Function.update, hrr] using hy r (by omega)
  have hIcc_eq := Set.uIcc_of_le (show x r₀ ≤ x r₀ + 1 / 2 by linarith)
  have hcongr := intervalIntegral.integral_congr (μ := MeasureTheory.volume)
    (a := x r₀) (b := x r₀ + 1 / 2) fun t ht ↦ ih (Function.update y r₀ t) (hsub_y (hIcc_eq ▸ ht))
  have hfac (d : Fin n → ℕ) (t : ℝ) : (∏ i : Fin n, eulerLhsFac ω x k (Function.update y r₀ t) d i)
      = (∏ i ∈ Finset.univ.erase r₀, eulerLhsFac ω x (k + 1) y d i) *
        (ω r₀ ^ ((d r₀ : ℤ) - 1) / ((d r₀).factorial : ℂ) * (bernoulliFun (d r₀) t : ℂ)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀), mul_comm]; congr 1
    · exact Finset.prod_congr rfl fun i hi ↦ by
        have hir := (Finset.mem_erase.mp hi).1
        dsimp [eulerLhsFac]; simp only [hiff hir, Function.update_of_ne hir]
    · dsimp [eulerLhsFac]; simp only [hr₀_lt, ↓reduceIte, Function.update_self]; ring
  have hLHS_int : (∫ t in x r₀..(x r₀ + 1 / 2), ∑ d ∈ convIdx n N,
        ∏ i : Fin n, eulerLhsFac ω x k (Function.update y r₀ t) d i) =
      ∑ d ∈ convIdx n N, ∏ i : Fin n, eulerLhsFac ω x (k + 1) y d i := by
    simp_rw [hfac]
    rw [intervalIntegral.integral_finsetSum fun d _ ↦ (continuous_const.mul (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_bernoulliFun (d r₀))))).intervalIntegrable _ _]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      show (∫ t in x r₀..(x r₀ + 1 / 2), (bernoulliFun (d r₀) t : ℂ)) =
        ((∫ t in x r₀..(x r₀ + 1 / 2), bernoulliFun (d r₀) t : ℝ) : ℂ) from by
        simpa only [Complex.ofRealCLM_apply] using Complex.ofRealCLM.intervalIntegral_comp_comm
          ((continuous_bernoulliFun (d r₀)).intervalIntegrable _ _),
      integral_bernoulliFun_eq_eulerFun, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
    dsimp [eulerLhsFac]; simp only [hr₀_succ, ↓reduceIte]; ring
  have hRHS_int : (∫ t in x r₀..(x r₀ + 1 / 2), -∑ i : Fin n, (1 / ω i) *
        ∑' m : {m : ℤ // m ≠ 0}, eulerRhsTerm N ω x k i (Function.update y r₀ t) m) =
      -∑ i : Fin n, (1 / ω i) * ∑' m : {m : ℤ // m ≠ 0}, eulerRhsTerm N ω x (k + 1) i y m := by
    have hbd_all i := eulerRhsTerm_bound hn hN hω_im hx hδ i
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_finsetSum fun i _ ↦ by
      obtain ⟨C, _, hbd⟩ := hbd_all i
      exact ((continuousOn_tsum (fun m ↦ (eulerRhsTerm_continuous ω x k i r₀ y m).continuousOn)
        (summable_div_abs_pow_sub (· ≠ 0) (fun _ h ↦ h) (le_refl 2) C) fun m t ht ↦ hbd k _
          (hsub_y ht) m).intervalIntegrable_of_Icc (by linarith)).const_mul _]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [intervalIntegral.integral_const_mul]
    congr 1; obtain ⟨C, hC, hbd⟩ := hbd_all i
    let K : TopologicalSpace.Compacts ℝ := ⟨Set.uIcc (x r₀) (x r₀ + 1 / 2), isCompact_uIcc⟩
    let fC : {m : ℤ // m ≠ 0} → C(ℝ, ℂ) := fun m ↦ ⟨fun t ↦
      eulerRhsTerm N ω x k i (Function.update y r₀ t) m, eulerRhsTerm_continuous ω x k i r₀ y m⟩
    have hnorm_sum : Summable fun m : {m : ℤ // m ≠ 0} ↦ ‖(fC m).restrict K‖ :=
      (summable_div_abs_pow_sub (· ≠ 0) (fun _ h ↦ h) (le_refl 2) C).of_nonneg_of_le
        (fun _ ↦ norm_nonneg _) fun m ↦ (ContinuousMap.norm_le _
          (div_nonneg hC (sq_nonneg _))).mpr fun ⟨t, ht⟩ ↦ hbd k _ (hsub_y (hIcc_eq ▸ ht)) m
    have htsum_sw := intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm hnorm_sum
    simp only [fC, ContinuousMap.coe_mk] at htsum_sw; rw [← htsum_sw]; refine tsum_congr fun m ↦ ?_
    have hother {i' j : Fin n} {t : ℝ} (hjr : j ≠ r₀) :
        eulerRhsOther ω x k i' j (Function.update y r₀ t) m = eulerRhsOther ω x (k + 1) i' j y m :=
      by dsimp [eulerRhsOther]; simp only [hiff hjr, Function.update_of_ne hjr]
    change (∫ t in x r₀..(x r₀ + 1 / 2), eulerRhsTerm N ω x k i (Function.update y r₀ t) m) = _
    by_cases hir : i = r₀
    · rw [hir]
      have hterm (t : ℝ) : eulerRhsTerm N ω x k r₀ (Function.update y r₀ t) m =
          (Complex.exp (2 * Real.pi * Complex.I * (m.1 : ℂ) * (t : ℂ)) /
            (2 * Real.pi * Complex.I * (m.1 : ℂ) / ω r₀) ^ N) *
            ∏ j ∈ Finset.univ.erase r₀, eulerRhsOther ω x (k + 1) r₀ j y m := by
        dsimp [eulerRhsTerm, eulerRhsMain]; simp only [hr₀_lt, ↓reduceIte, Function.update_self]
        exact congrArg _ (Finset.prod_congr rfl fun j hj ↦ hother (Finset.mem_erase.mp hj).1)
      simp_rw [hterm, intervalIntegral.integral_mul_const, intervalIntegral.integral_div,
        integral_exp_two_pi_I_mul_int m.2 (x r₀)]
      dsimp [eulerRhsTerm, eulerRhsMain]; simp only [hr₀_succ, ↓reduceIte]; split_ifs <;> ring
    · have hr0_m : r₀ ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hir, Finset.mem_univ _⟩
      have hterm (t : ℝ) : eulerRhsTerm N ω x k i (Function.update y r₀ t) m =
          (eulerRhsMain N ω x (k + 1) i y m * ∏ j ∈ (Finset.univ.erase i).erase r₀,
            eulerRhsOther ω x (k + 1) i j y m) * expSubOneQuot m.1 (ω r₀ / ω i) t := by
        dsimp [eulerRhsTerm]; rw [← Finset.mul_prod_erase (Finset.univ.erase i) _ hr0_m,
          Finset.prod_congr rfl fun j hj ↦ hother (Finset.mem_erase.mp hj).1]
        dsimp [eulerRhsMain, eulerRhsOther]
        simp only [hiff hir, Function.update_of_ne hir, hr₀_lt, ↓reduceIte, Function.update_self]
        ring
      simp_rw [hterm, intervalIntegral.integral_const_mul,
        integral_exp_two_pi_I_mul_div (hω_im r₀ i (Ne.symm hir)) m.2 (x r₀)]
      dsimp [eulerRhsTerm, eulerRhsOther]
      rw [← Finset.mul_prod_erase (Finset.univ.erase i) _ hr0_m]; simp only [hr₀_succ, ↓reduceIte]
      ring
  rw [← hLHS_int, hcongr, hRHS_int]

private lemma euler_n_fold_conv_Ioo {n N : ℕ} (hn : 2 ≤ n) (hN : 1 ≤ N) {ω : Fin n → ℂ}
    (hω_im : ∀ i j, i ≠ j → (ω i / ω j).im ≠ 0)
    {x : Fin n → ℝ} (hx : ∀ i, x i ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    eulerLhs N ω x = ((2 : ℂ) ^ (N + 2 * n) / ∏ i : Fin n, ω i) *
      ∑ i : Fin n, ∑' m : {m : ℤ // Odd m}, eulerFinalTerm N ω x i m.1 := by
  let δ := Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun i ↦ min (x i) (1 / 2 - x i)
  have hδ_pos : 0 < δ :=
    (Finset.lt_inf'_iff _).mpr fun i _ ↦ lt_min (hx i).1 (by linarith [(hx i).2])
  have hstep : ∀ k ≤ n, ∀ (y : Fin n → ℝ), (∀ r : Fin n, k ≤ r.1 → y r ∈ Set.Icc δ (1 - δ)) →
      ∑ d ∈ convIdx n N, ∏ i : Fin n, eulerLhsFac ω x k y d i =
      -∑ i : Fin n, (1 / ω i) * ∑' m : {m : ℤ // m ≠ 0}, eulerRhsTerm N ω x k i y m := by
    intro k; induction k with
    | zero => intro _ y hy; simpa [eulerLhsFac, eulerRhsTerm, eulerRhsMain, eulerRhsOther,
        bConvLhs, bConvTerm] using (bernoulli_n_fold_conv_Ioo hn hN hω_im fun r ↦
          ⟨lt_of_lt_of_le hδ_pos (hy r (Nat.zero_le _)).1,
            lt_of_le_of_lt (hy r (Nat.zero_le _)).2 (by linarith)⟩).2
    | succ k ih =>
      refine fun hk y hy ↦ euler_n_fold_conv_step hn hN hω_im
        (fun i ↦ Set.Ioo_subset_Icc_self (hx i)) hδ_pos (fun i t ht ↦ ?_) hk
        (ih (Nat.le_of_lt hk)) y hy
      have hm := Finset.inf'_le (fun i ↦ min (x i) (1 / 2 - x i)) (Finset.mem_univ i)
      exact ⟨(hm.trans (min_le_left _ _)).trans ht.1,
        ht.2.trans (by linarith [hm.trans (min_le_right _ _)])⟩
  have hfinal := hstep n le_rfl x fun r _ ↦ absurd r.isLt (by omega)
  have hLHS : (∑ d ∈ convIdx n N, ∏ i : Fin n, eulerLhsFac ω x n x d i) =
      (1 / (2 : ℂ) ^ (N + 2 * n - 1)) * eulerLhs N ω x := by
    dsimp [eulerLhs]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd1 : ∑ i : Fin n, (d i + 1) = N + 2 * n - 1 := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul,
        (Finset.mem_filter.mp hd).2]; omega
    rw [Finset.prod_congr rfl (fun i _ ↦ show eulerLhsFac ω x n x d i =
        (ω i ^ ((d i : ℤ) - 1) * (eulerFun (d i) (2 * x i) : ℂ) / ((d i).factorial : ℂ)) *
          (1 / (2 : ℂ) ^ (d i + 1)) by
        dsimp [eulerLhsFac]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd i.isLt h)]; push_cast; ring),
      Finset.prod_mul_distrib]; simp_rw [Finset.prod_div_distrib]
    rw [Finset.prod_const_one, Finset.prod_pow_eq_pow_sum, hd1]; ring
  have hRHS : (-∑ i : Fin n, (1 / ω i) * ∑' m : {m : ℤ // m ≠ 0}, eulerRhsTerm N ω x n i x m) =
      ((2 : ℂ) / ∏ l : Fin n, ω l) *
        ∑ i : Fin n, ∑' m : {m : ℤ // Odd m}, eulerFinalTerm N ω x i m.1 := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hterm_eq (m : {m : ℤ // m ≠ 0}) : -((1 / ω i) * eulerRhsTerm N ω x n i x m) =
        if Odd m.1 then ((2 : ℂ) / ∏ l : Fin n, ω l) * eulerFinalTerm N ω x i m.1 else 0 := by
      dsimp [eulerRhsTerm, eulerRhsMain, eulerRhsOther]; simp only [Fin.is_lt, ↓reduceIte]
      split_ifs; swap; · simp
      rw [Finset.prod_div_distrib, show (∏ j ∈ Finset.univ.erase i, (2 * Real.pi * Complex.I *
            (m.1 : ℂ) * (ω j / ω i))) = (∏ j ∈ Finset.univ.erase i, ω j) *
          (2 * Real.pi * Complex.I * (m.1 : ℂ) / ω i) ^ (n - 1) by
          rw [← card_univ_erase_fin i, ← Finset.prod_const, ← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun _ _ ↦ by ring]
      dsimp [eulerFinalTerm]
      rw [← Finset.mul_prod_erase Finset.univ ω (Finset.mem_univ i),
        ← show (2 * Real.pi * Complex.I * (m.1 : ℂ) / ω i) ^ N * (2 * Real.pi * Complex.I *
          (m.1 : ℂ) / ω i) ^ (n - 1) = (2 * Real.pi * Complex.I * (m.1 : ℂ) / ω i) ^ (N + n - 1)
          by rw [← pow_add]; congr 1; omega]; ring
    let e : {m : ℤ // Odd m} → {m : ℤ // m ≠ 0} := fun m ↦ ⟨m.1, by rcases m.2 with ⟨k, hk⟩; omega⟩
    have he_inj : Function.Injective e :=
      fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : {m : ℤ // m ≠ 0} → ℤ) h)
    rw [← tsum_mul_left, ← tsum_neg, tsum_congr hterm_eq, (he_inj.tsum_eq fun m hm ↦
        ⟨⟨m.1, by_contra fun h ↦ hm (ite_eq_right_iff.mpr fun h' ↦ absurd h' h)⟩, rfl⟩).symm.trans
        (tsum_congr fun m ↦ ite_eq_left_iff.mpr fun h ↦ absurd m.2 h), tsum_mul_left]
  rw [hLHS, hRHS] at hfinal
  have hres := congrArg (fun z ↦ (2 : ℂ) ^ (N + 2 * n - 1) * z) hfinal
  rwa [← mul_assoc, mul_one_div_cancel (pow_ne_zero _ two_ne_zero), one_mul, ← mul_assoc,
    mul_div_assoc', ← pow_succ, show N + 2 * n - 1 + 1 = N + 2 * n by omega] at hres

/-- $n$-fold Euler polynomial convolution identity (`cor:Euler`, with repaired index sum
`∑ i, k i = N + n - 1` and repaired exponent `2 ^ (N + 2 * n)`), valid for `2 ≤ n`, `1 ≤ N`,
and `x i ∈ [0, 1/2]`. -/
theorem euler_n_fold_conv {n N : ℕ} (hn : 2 ≤ n) (hN : 1 ≤ N) {ω : Fin n → ℂ}
    (hω_im : ∀ i j, i ≠ j → (ω i / ω j).im ≠ 0)
    {x : Fin n → ℝ} (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    ∑ k ∈ (Fintype.piFinset fun _ : Fin n ↦ Finset.range (N + n)).filter
        (fun k ↦ ∑ i, k i = N + n - 1),
      ∏ i : Fin n,
        ω i ^ ((k i : ℤ) - 1) * (eulerFun (k i) (2 * x i) : ℂ) / ((k i).factorial : ℂ) =
    ((2 : ℂ) ^ (N + 2 * n) / ∏ i : Fin n, ω i) *
      ∑ i : Fin n, ∑' m : {m : ℤ // Odd m},
        ((Complex.exp (2 * Real.pi * Complex.I * (m.1 : ℂ) * (x i : ℂ)) /
            (2 * Real.pi * Complex.I * (m.1 : ℂ))) /
          (2 * Real.pi * Complex.I * (m.1 : ℂ) / ω i) ^ (N + n - 1)) *
          ∏ j ∈ Finset.univ.erase i,
            Complex.exp (2 * Real.pi * Complex.I * (m.1 : ℂ) * (ω j / ω i) * (x j : ℂ)) /
              (Complex.exp (Real.pi * Complex.I * (m.1 : ℂ) * (ω j / ω i)) + 1) := by
  have hω0 := omega_ne_zero_of_im_div_ne_zero hn hω_im
  obtain ⟨xSeq, hxSeq_mem, hxSeq_lim⟩ := exists_seq_Ioo_tendsto (by norm_num : (0 : ℝ) < 1 / 2) hx
  change eulerLhs N ω x = ((2 : ℂ) ^ (N + 2 * n) / ∏ i : Fin n, ω i) *
    ∑ i : Fin n, ∑' m : {m : ℤ // Odd m}, eulerFinalTerm N ω x i m.1
  have hLHS_lim : Filter.Tendsto (fun r ↦ eulerLhs N ω (xSeq r)) Filter.atTop
      (nhds (eulerLhs N ω x)) := tendsto_convLhs_poly (fun k t ↦ eulerFun k (2 * t))
    (fun k ↦ (Polynomial.continuous_aeval _).comp (continuous_const.mul continuous_id)) ω hxSeq_lim
  have hodd_nz : ∀ m : ℤ, Odd m → m ≠ 0 := by rintro m ⟨k, rfl⟩; omega
  have hRHS_lim : Filter.Tendsto (fun r ↦ ((2 : ℂ) ^ (N + 2 * n) / ∏ i : Fin n, ω i) *
        ∑ i : Fin n, ∑' m : {m : ℤ // Odd m}, eulerFinalTerm N ω (xSeq r) i m.1)
      Filter.atTop (nhds (((2 : ℂ) ^ (N + 2 * n) / ∏ i : Fin n, ω i) *
        ∑ i : Fin n, ∑' m : {m : ℤ // Odd m}, eulerFinalTerm N ω x i m.1)) := by
    refine Filter.Tendsto.const_mul _ (tendsto_finsetSum _ fun i _ ↦
      tendsto_tsum_exp_prod_of_bound hodd_nz (le_refl 2) (fun i m t ↦ (Complex.exp (2 * Real.pi *
        Complex.I * (m.1 : ℂ) * (t : ℂ)) / (2 * Real.pi * Complex.I * (m.1 : ℂ))) / (2 * Real.pi
        * Complex.I * (m.1 : ℂ) / ω i) ^ (N + n - 1)) (fun i j m t ↦ expAddOneQuot m.1 (ω j / ω i)
        t) (fun i m ↦ ((tendsto_exp_mul_ofReal _ (hxSeq_lim i)).div_const _).div_const _)
        (fun i j m _ ↦ (tendsto_exp_mul_ofReal _ (hxSeq_lim j)).div_const _) (fun i ↦ ?_) i)
    let Cp := ∏ j ∈ Finset.univ.erase i, (1 / (1 - Real.exp (-Real.pi * |(ω j / ω i).im|)))
    have hCp : 0 ≤ Cp := Finset.prod_nonneg fun j hj ↦
      one_div_one_sub_exp_neg_nonneg Real.pi_pos (hω_im j i (Finset.mem_erase.mp hj).1)
    let Ctot := (‖ω i‖ / (2 * Real.pi)) ^ (N + n - 1) / (2 * Real.pi) * Cp
    refine ⟨Ctot, mul_nonneg (by positivity) hCp, fun r m ↦ ?_⟩
    have hm := hodd_nz m.1 m.2
    have hpl : ‖∏ j ∈ Finset.univ.erase i, expAddOneQuot m.1 (ω j / ω i) (xSeq r j)‖ ≤ Cp :=
      (norm_prod _ _).trans_le (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j hj ↦
        norm_exp_div_exp_add_one_le (hω_im j i (Finset.mem_erase.mp hj).1)
          (Set.Ioo_subset_Icc_self (hxSeq_mem r j)) hm)
    rw [norm_mul, norm_div, div_eq_mul_inv, norm_div, norm_exp_two_pi_I_int_real,
      norm_two_pi_I_int, norm_inv_two_pi_I_mul_div_pow (hω0 i) hm (N + n - 1)]
    calc _ ≤ (1 / (2 * Real.pi * |(m.1 : ℝ)|) * ((‖ω i‖ / (2 * Real.pi)) ^ (N + n - 1) /
            |(m.1 : ℝ)| ^ (N + n - 1))) * Cp := by gcongr
      _ = Ctot / (|(m.1 : ℝ)| * |(m.1 : ℝ)| ^ (N + n - 1)) := by dsimp [Ctot]; ring
      _ ≤ Ctot / |(m.1 : ℝ)| ^ 2 := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega)]
          exact div_le_div_of_nonneg_left (mul_nonneg (by positivity) hCp) (by positivity)
            (pow_le_pow_right₀ (abs_ge_one_of_ne_zero hm) (by omega))
  simp_rw [fun r ↦ euler_n_fold_conv_Ioo hn hN hω_im (hxSeq_mem r)] at hLHS_lim
  exact tendsto_nhds_unique hLHS_lim hRHS_lim

end EulerConvolutions

end Papers.arxiv_2107_06457
