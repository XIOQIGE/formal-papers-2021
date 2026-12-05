module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun-Ming Zhu, "A semi-finite proof of
   Jacobi's triple product identity", arXiv:2106.16156 (v1), https://arxiv.org/abs/2106.16156.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_16156.SemiFinite
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# Jacobi's Triple Product Identity via the Semi-Finite Limit

Completion of the semi-finite proof of Jacobi's triple product identity from Section 1 and Section 2
of Jun-Ming Zhu, *A semi-finite proof of Jacobi's triple product identity*, `arXiv:2106.16156v1`.

Taking $m \to \infty$ in `Papers.arxiv_2106_16156.semiFinite_identity` and
`Papers.arxiv_2106_16156.semiFinite_split` uniformly on any compact subset of
$\{z \in \mathbb{C} \mid z \ne 0\}$ (and handling $q = 0$ directly) yields Jacobi's triple product
identity for all $\lVert q \rVert < 1$ and $z \ne 0$.

## Main declarations

* `Papers.arxiv_2106_16156.qPochhammerInf_norm_le_norm_complexQPochhammer_qPow_succ`: uniform
  lower bound $(\lVert q \rVert; \lVert q \rVert)_\infty \le \lVert (q^{m+1}; q)_n \rVert$.
* `Papers.arxiv_2106_16156.norm_qPochhammer_qPow_succ_sub_le`: uniform upper bound
  $\lVert (q^{m+1-(n+1)}; q)_{n+1} \rVert \le \exp(\lVert q \rVert / (1 - \lVert q \rVert))$.
* `Papers.arxiv_2106_16156.tendstoUniformlyOn_semiFinite_pos`,
  `Papers.arxiv_2106_16156.tendstoUniformlyOn_semiFinite_neg`,
  `Papers.arxiv_2106_16156.tendstoUniformlyOn_semiFinite_lhs`,
  `Papers.arxiv_2106_16156.tendstoUniformlyOn_semiFinite_rhs`: uniform convergence as
  $m \to \infty$ of both sides of the semi-finite identity on compact subsets of
  $\{z \in \mathbb{C} \mid z \ne 0\}$.
* `Papers.arxiv_2106_16156.summable_jacobi_triple_product`,
  `Papers.arxiv_2106_16156.jacobi_triple_product`,
  `Papers.arxiv_2106_16156.hasSum_jacobi_triple_product`: Jacobi's triple product identity
  $(q; q)_\infty (-q/z; q)_\infty (-z; q)_\infty = \sum_{n=-\infty}^\infty q^{n(n-1)/2} z^n$.
* `Papers.arxiv_2106_16156.semiFinite_identity_witness`,
  `Papers.arxiv_2106_16156.jacobi_triple_product_witness`: concrete non-vacuity checks.

## Source correspondence

* `main.tex` (Section 2, limit as $m \to \infty$):
  `tendstoUniformlyOn_semiFinite_pos`, `tendstoUniformlyOn_semiFinite_neg`,
  `tendstoUniformlyOn_semiFinite_lhs`, `tendstoUniformlyOn_semiFinite_rhs`.
* `main.tex` (Theorem 1.1, eq. (1.1)):
  `summable_jacobi_triple_product`, `jacobi_triple_product`, `hasSum_jacobi_triple_product`.
-/

public section

namespace Papers.arxiv_2106_16156

open Filter
open scoped Topology

/-! ### Uniform bounds and termwise limits as $m \to \infty$ -/

section BoundsAndLimits

private def intSplitEquiv : ℤ ≃ ℕ ⊕ ℕ where
  toFun n := if 0 ≤ n then Sum.inl n.toNat else Sum.inr ((-n).toNat - 1)
  invFun
    | Sum.inl n => (n : ℤ)
    | Sum.inr n => -((n + 1 : ℕ) : ℤ)
  left_inv n := by
    by_cases hn : 0 ≤ n
    · simp only [hn, ↓reduceIte]; omega
    · simp only [hn, ↓reduceIte]; omega
  right_inv
    | Sum.inl n => by simp
    | Sum.inr n => by
      have h : ¬ (0 : ℤ) ≤ -((n + 1 : ℕ) : ℤ) := by omega
      simp only [h, ↓reduceIte]
      rw [neg_neg, Int.toNat_natCast, Nat.add_sub_cancel]

private lemma nat_mul_pred_div_two_zpow (q : ℂ) (n : ℕ) :
    q ^ ((n : ℤ) * ((n : ℤ) - 1) / 2) = q ^ (n * (n - 1) / 2) := by
  have hnat : ((n * (n - 1) : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
    cases n with
    | zero => simp
    | succ n => push_cast; ring
  have h2nat : 2 * (n * (n - 1) / 2) = n * (n - 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
  have h2int : 2 * ((n : ℤ) * ((n : ℤ) - 1) / 2) = (n : ℤ) * ((n : ℤ) - 1) :=
    Int.mul_ediv_cancel' (Int.even_mul_pred_self (n : ℤ)).two_dvd
  have hexp : (n : ℤ) * ((n : ℤ) - 1) / 2 = ((n * (n - 1) / 2 : ℕ) : ℤ) := by
    refine Int.eq_of_mul_eq_mul_left (by norm_num : (2 : ℤ) ≠ 0) ?_
    rw [h2int, ← hnat]
    exact_mod_cast h2nat.symm
  rw [hexp, zpow_natCast]

private lemma int_neg_succ_mul_pred_div_two (n : ℕ) :
    (-((n + 1 : ℕ) : ℤ)) * (-((n + 1 : ℕ) : ℤ) - 1) / 2 = (((n + 1) * (n + 2) / 2 : ℕ) : ℤ) := by
  have hev : Even ((n + 1) * (n + 2)) := by
    rcases Nat.even_or_odd n with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · exact ⟨(2 * r + 1) * (r + 1), by ring⟩
    · exact ⟨(r + 1) * (2 * r + 3), by ring⟩
  have h2nat : 2 * ((n + 1) * (n + 2) / 2) = (n + 1) * (n + 2) := Nat.mul_div_cancel' hev.two_dvd
  have h2int : 2 * (((n + 1) * (n + 2) / 2 : ℕ) : ℤ) =
      (-((n + 1 : ℕ) : ℤ)) * (-((n + 1 : ℕ) : ℤ) - 1) := by
    have h' : 2 * (((n + 1) * (n + 2) / 2 : ℕ) : ℤ) = (((n + 1) * (n + 2) : ℕ) : ℤ) := by
      exact_mod_cast h2nat
    rw [h']
    push_cast
    ring
  have hdiv : 2 * ((-((n + 1 : ℕ) : ℤ)) * (-((n + 1 : ℕ) : ℤ) - 1) / 2) =
      (-((n + 1 : ℕ) : ℤ)) * (-((n + 1 : ℕ) : ℤ) - 1) :=
    Int.mul_ediv_cancel' (Int.even_mul_pred_self (-((n + 1 : ℕ) : ℤ))).two_dvd
  exact Int.eq_of_mul_eq_mul_left (by norm_num : (2 : ℤ) ≠ 0) (hdiv.trans h2int.symm)

private lemma tendsto_prod_range {f : ℕ → ℕ → ℂ} {g : ℕ → ℂ}
    (hf : ∀ k, Tendsto (fun m ↦ f k m) atTop (𝓝 (g k))) (n : ℕ) :
    Tendsto (fun m ↦ ∏ k ∈ Finset.range n, f k m) atTop (𝓝 (∏ k ∈ Finset.range n, g k)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Finset.prod_range_succ]
    exact ih.mul (hf n)

private lemma norm_qPochhammerInf_norm_pos {q : ℂ} (hq : ‖q‖ < 1) :
    0 < TauCeti.qPochhammerInf ‖q‖ ‖q‖ := by
  have hq' : ‖‖q‖‖ < 1 := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg q)] using hq
  have hlim : Tendsto (TauCeti.qPochhammer ‖q‖ ‖q‖) atTop
      (𝓝 (TauCeti.qPochhammerInf ‖q‖ ‖q‖)) :=
    TauCeti.tendsto_qPochhammer hq' ‖q‖
  have hnonneg : 0 ≤ TauCeti.qPochhammerInf ‖q‖ ‖q‖ :=
    ge_of_tendsto hlim (Eventually.of_forall fun n ↦
      (TauCeti.qPochhammer_pos hq (norm_nonneg q) hq.le n).le)
  have hne : TauCeti.qPochhammerInf ‖q‖ ‖q‖ ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq' hq'
  exact lt_of_le_of_ne hnonneg hne.symm

/-- Uniform positive lower bound
$(\lVert q \rVert; \lVert q \rVert)_\infty \le \lVert (q^{m+1}; q)_n \rVert$ valid for all
$m, n \in \mathbb{N}$ when $\lVert q \rVert < 1$. -/
theorem qPochhammerInf_norm_le_norm_complexQPochhammer_qPow_succ {q : ℂ} (hq : ‖q‖ < 1)
    (m n : ℕ) :
    TauCeti.qPochhammerInf ‖q‖ ‖q‖ ≤
      ‖QCalculus.complexQPochhammer (q ^ (m + 1)) q (n : ℂ)‖ := by
  have hq' : ‖‖q‖‖ < 1 := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg q)] using hq
  have hanti : Antitone (TauCeti.qPochhammer ‖q‖ ‖q‖) := by
    refine antitone_nat_of_succ_le fun k ↦ ?_
    rw [TauCeti.qPochhammer_succ]
    have hpos := (TauCeti.qPochhammer_pos hq (norm_nonneg q) hq.le k).le
    have hle1 : 1 - ‖q‖ * ‖q‖ ^ k ≤ 1 := by
      have : 0 ≤ ‖q‖ * ‖q‖ ^ k := by positivity
      linarith
    exact mul_le_of_le_one_right hpos hle1
  have hlim : Tendsto (TauCeti.qPochhammer ‖q‖ ‖q‖) atTop
      (𝓝 (TauCeti.qPochhammerInf ‖q‖ ‖q‖)) :=
    TauCeti.tendsto_qPochhammer hq' ‖q‖
  have hinf_le : TauCeti.qPochhammerInf ‖q‖ ‖q‖ ≤ TauCeti.qPochhammer ‖q‖ ‖q‖ n :=
    le_of_tendsto hlim (eventually_atTop.mpr ⟨n, fun k hk ↦ hanti hk⟩)
  have hqm : ‖q ^ (m + 1)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero m)
  rw [QCalculus.complexQPochhammer_natCast_of_norm_lt_one hqm hq n]
  refine hinf_le.trans ?_
  rw [TauCeti.qPochhammer_def, TauCeti.qPochhammer_def, norm_prod]
  refine Finset.prod_le_prod₀ (fun k _ ↦ ?_) (fun k _ ↦ ?_)
  · have hmul : ‖q‖ * ‖q‖ ^ k ≤ 1 := by
      have hq1 : ‖q‖ ≤ 1 := hq.le
      have hqk : ‖q‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
      have : ‖q‖ * ‖q‖ ^ k ≤ 1 * 1 :=
        mul_le_mul hq1 hqk (pow_nonneg (norm_nonneg q) k) zero_le_one
      linarith
    linarith
  · have hpow : ‖q ^ (m + 1)‖ ≤ ‖q‖ := by
      rw [norm_pow]
      simpa only [pow_one] using pow_le_pow_of_le_one (norm_nonneg q) hq.le (Nat.succ_pos m)
    have hterm : ‖q ^ (m + 1) * q ^ k‖ ≤ ‖q‖ * ‖q‖ ^ k := by
      rw [norm_mul]
      calc ‖q ^ (m + 1)‖ * ‖q ^ k‖
          ≤ ‖q‖ * ‖q ^ k‖ := mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
        _ = ‖q‖ * ‖q‖ ^ k := by rw [norm_pow]
    have hsub : 1 - ‖q ^ (m + 1) * q ^ k‖ ≤ ‖(1 : ℂ) - q ^ (m + 1) * q ^ k‖ := by
      simpa only [norm_one] using norm_sub_norm_le (1 : ℂ) (q ^ (m + 1) * q ^ k)
    linarith

/-- Uniform upper bound
$\lVert (q^{m+1-(n+1)}; q)_{n+1} \rVert \le \exp(\lVert q \rVert / (1 - \lVert q \rVert))$ valid
for all $m, n \in \mathbb{N}$ when $0 < \lVert q \rVert < 1$. -/
theorem norm_qPochhammer_qPow_succ_sub_le {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (m n : ℕ) :
    ‖TauCeti.qPochhammer (q ^ ((m + 1 : ℤ) - ((n + 1 : ℕ) : ℤ))) q (n + 1)‖ ≤
      Real.exp (‖q‖ / (1 - ‖q‖)) := by
  by_cases hnm : n + 1 ≤ m
  · have hexp : ((m + 1 : ℤ) - ((n + 1 : ℕ) : ℤ)) = ((m - n : ℕ) : ℤ) := by omega
    rw [hexp, zpow_natCast]
    have hle : ‖TauCeti.qPochhammer (q ^ (m - n)) q (n + 1)‖ ≤
        Real.exp (‖q ^ (m - n)‖ / (1 - ‖q‖)) :=
      QCalculus.norm_qPochhammer_le_exp (q ^ (m - n)) hq (n + 1)
    refine hle.trans (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ (sub_pos.mpr hq).le))
    rw [norm_pow]
    simpa only [pow_one] using pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega : 1 ≤ m - n)
  · have hlt : m < n + 1 := Nat.lt_of_not_le hnm
    rw [qPochhammer_qPow_succ_sub_eq_zero_of_lt hq0 hlt, norm_zero]
    exact (Real.exp_pos _).le

/-- Termwise limit $\lim_{m \to \infty} (q^{m+1}; q)_n = 1$ for $\lVert q \rVert < 1$ and
$n \in \mathbb{N}$. -/
theorem tendsto_complexQPochhammer_qPow_succ {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) :
    Tendsto (fun m : ℕ ↦ QCalculus.complexQPochhammer (q ^ (m + 1)) q (n : ℂ)) atTop (𝓝 1) := by
  have hcon : (fun m : ℕ ↦ QCalculus.complexQPochhammer (q ^ (m + 1)) q (n : ℂ)) =
      fun m : ℕ ↦ ∏ k ∈ Finset.range n, (1 - q ^ (m + 1) * q ^ k) := by
    ext m
    have hqm : ‖q ^ (m + 1)‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero m)
    rw [QCalculus.complexQPochhammer_natCast_of_norm_lt_one hqm hq n, TauCeti.qPochhammer_def]
  rw [hcon]
  have hpow : Tendsto (fun m : ℕ ↦ q ^ (m + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).comp (tendsto_add_atTop_nat 1)
  have hterm : ∀ k : ℕ, Tendsto (fun m : ℕ ↦ 1 - q ^ (m + 1) * q ^ k) atTop (𝓝 1) := by
    intro k
    simpa only [zero_mul, sub_zero] using tendsto_const_nhds.sub (hpow.mul_const (q ^ k))
  simpa only [Finset.prod_const_one] using tendsto_prod_range hterm n

/-- Termwise limit $\lim_{m \to \infty} (q^{m+1-(n+1)}; q)_{n+1} = 1$ for $\lVert q \rVert < 1$ and
$n \in \mathbb{N}$. -/
theorem tendsto_qPochhammer_qPow_succ_sub {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) :
    Tendsto (fun m : ℕ ↦
        TauCeti.qPochhammer (q ^ ((m + 1 : ℤ) - ((n + 1 : ℕ) : ℤ))) q (n + 1))
      atTop (𝓝 1) := by
  have hpow : Tendsto (fun m : ℕ ↦ q ^ (m - n)) atTop (𝓝 0) := by
    have hshift := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq
    refine tendsto_atTop'.mpr fun s hs ↦ ?_
    obtain ⟨N, hN⟩ := tendsto_atTop'.mp hshift s hs
    exact ⟨N + n, fun m hm ↦ hN (m - n) (by omega)⟩
  have hterm : ∀ k : ℕ, Tendsto (fun m : ℕ ↦ 1 - q ^ (m - n) * q ^ k) atTop (𝓝 1) := by
    intro k
    simpa only [zero_mul, sub_zero] using tendsto_const_nhds.sub (hpow.mul_const (q ^ k))
  have hlim : Tendsto (fun m : ℕ ↦ ∏ k ∈ Finset.range (n + 1), (1 - q ^ (m - n) * q ^ k))
      atTop (𝓝 1) := by
    simpa only [Finset.prod_const_one] using tendsto_prod_range hterm (n + 1)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (n + 1)] with m hm
  have hexp : ((m + 1 : ℤ) - ((n + 1 : ℕ) : ℤ)) = ((m - n : ℕ) : ℤ) := by omega
  rw [hexp, zpow_natCast, TauCeti.qPochhammer_def]

private lemma summable_norm_pow_div_two_mul_pow {q : ℂ} (hq : ‖q‖ < 1) (R : ℝ) :
    Summable fun n : ℕ ↦ ‖q‖ ^ (n * (n - 1) / 2) * |R| ^ n := by
  have hE := QCalculus.summable_norm_euler_qPochhammerInf hq (R : ℂ)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    (hE.mul_left (Real.exp (‖q‖ / (1 - ‖q‖))))
  have hne : ‖TauCeti.qPochhammer q q n‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq n)
  have hle := mul_le_mul_of_nonneg_right (QCalculus.norm_qPochhammer_le_exp q hq n)
    (div_nonneg (by positivity : 0 ≤ ‖q‖ ^ (n * (n - 1) / 2) * |R| ^ n)
      (norm_nonneg (TauCeti.qPochhammer q q n)))
  rw [mul_div_cancel₀ _ hne] at hle
  refine hle.trans_eq ?_
  have hch : n.choose 2 = n * (n - 1) / 2 := Nat.choose_two_right n
  have hnorm : ‖(-1 : ℂ) ^ n * q ^ n.choose 2 * (R : ℂ) ^ n / TauCeti.qPochhammer q q n‖ =
      ‖q‖ ^ (n * (n - 1) / 2) * |R| ^ n / ‖TauCeti.qPochhammer q q n‖ := by
    rw [norm_div, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
      norm_pow, Complex.norm_real, Real.norm_eq_abs, hch]
  rw [hnorm, mul_div_assoc']

private lemma succ_mul_succ_div_two (n : ℕ) :
    (n + 1) * (n + 2) / 2 = (n + 1) * ((n + 1) - 1) / 2 + (n + 1) := by
  have h1 : (n + 1) * (n + 2) = (n + 1) * n + 2 * (n + 1) := by ring
  rw [Nat.add_sub_cancel, h1, Nat.add_mul_div_left _ _ (by norm_num)]

private lemma summable_norm_pow_succ_mul_pow {q : ℂ} (hq : ‖q‖ < 1) (M : ℝ) :
    Summable fun n : ℕ ↦ ‖q‖ ^ ((n + 1) * (n + 2) / 2) * |M| ^ (n + 1) := by
  have hs := (summable_norm_pow_div_two_mul_pow hq (‖q‖ * |M|)).comp_injective Nat.succ_injective
  refine hs.congr fun n ↦ ?_
  dsimp only [Function.comp_apply]
  have habs : abs (‖q‖ * |M|) = ‖q‖ * |M| := abs_of_nonneg (by positivity)
  rw [habs, succ_mul_succ_div_two, pow_add, mul_pow, mul_assoc]

private lemma summable_jacobi_pos {q z : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ q ^ (n * (n - 1) / 2) * z ^ n := by
  refine (summable_norm_pow_div_two_mul_pow hq ‖z‖).of_norm_bounded fun n ↦ ?_
  rw [norm_mul, norm_pow, norm_pow, abs_of_nonneg (norm_nonneg z)]

private lemma summable_jacobi_neg {q z : ℂ} (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    Summable fun n : ℕ ↦ q ^ ((n + 1) * (n + 2) / 2) * z ^ (-((n + 1 : ℕ) : ℤ)) := by
  have hs := (summable_norm_pow_div_two_mul_pow hq ‖q / z‖).comp_injective Nat.succ_injective
  refine hs.of_norm_bounded fun n ↦ ?_
  dsimp only [Function.comp_apply]
  have hzn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  rw [zpow_neg, zpow_natCast, norm_mul, norm_pow, norm_inv, norm_pow,
    abs_of_nonneg (norm_nonneg (q / z)), norm_div, div_pow, succ_mul_succ_div_two, pow_add]
  field_simp [hzn]
  exact le_rfl

private lemma tendstoUniformlyOn_of_norm_bound {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {K : Set ℂ}
    {B : ℕ → ℝ} (hB_nonneg : ∀ m, 0 ≤ B m) (hB_lim : Tendsto B atTop (𝓝 0))
    (hbound : ∀ m, ∀ z ∈ K, ‖F m z - f z‖ ≤ B m) :
    TendstoUniformlyOn F f atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hev : ∀ᶠ m in atTop, B m < ε := by
    filter_upwards [eventually_atTop.mpr (Metric.tendsto_atTop.mp hB_lim ε hε)] with m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hB_nonneg m)] at hm
    exact hm
  filter_upwards [hev] with m hm
  intro z hz
  rw [dist_comm, Complex.dist_eq]
  exact (hbound m z hz).trans_lt hm

/-- For $\lVert q \rVert < 1$ and any compact subset $K \subseteq \mathbb{C}$, uniform convergence
for $z \in K$ as $m \to \infty$ of the nonnegative tail series:
$$\sum_{n=0}^\infty \frac{q^{n(n-1)/2} z^n}{(q^{m+1}; q)_n} \to
\sum_{n=0}^\infty q^{n(n-1)/2} z^n.$$ -/
theorem tendstoUniformlyOn_semiFinite_pos {q : ℂ} (hq : ‖q‖ < 1) {K : Set ℂ}
    (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun m z ↦ ∑' n : ℕ,
        q ^ (n * (n - 1) / 2) * z ^ n /
          QCalculus.complexQPochhammer (q ^ (m + 1)) q (n : ℂ))
      (fun z ↦ ∑' n : ℕ, q ^ (n * (n - 1) / 2) * z ^ n)
      atTop K := by
  obtain ⟨R, hR⟩ :=
    hK.exists_bound_of_continuousOn (continuousOn_id : ContinuousOn (fun z : ℂ ↦ z) K)
  let R' : ℝ := max R 0
  have hR'_nonneg : 0 ≤ R' := le_max_right R 0
  have hR'_bound : ∀ z ∈ K, ‖z‖ ≤ R' := fun z hz ↦ (hR z hz).trans (le_max_left R 0)
  have hsum_R : Summable fun n : ℕ ↦ ‖q‖ ^ (n * (n - 1) / 2) * R' ^ n := by
    simpa only [abs_of_nonneg hR'_nonneg] using summable_norm_pow_div_two_mul_pow hq R'
  let c : ℝ := (TauCeti.qPochhammerInf ‖q‖ ‖q‖)⁻¹
  let B : ℕ → ℝ := fun m ↦ ∑' n : ℕ,
    ‖q‖ ^ (n * (n - 1) / 2) * R' ^ n *
      ‖(QCalculus.complexQPochhammer (q ^ (m + 1)) q (n : ℂ))⁻¹ - 1‖
  have hinv_bound : ∀ m n : ℕ,
      ‖(QCalculus.complexQPochhammer (q ^ (m + 1)) q (n : ℂ))⁻¹ - 1‖ ≤ c + 1 := by
    intro m n
    have hinv : ‖(QCalculus.complexQPochhammer (q ^ (m + 1)) q (n : ℂ))⁻¹‖ ≤ c := by
      rw [norm_inv]
      exact inv_anti₀ (norm_qPochhammerInf_norm_pos hq)
        (qPochhammerInf_norm_le_norm_complexQPochhammer_qPow_succ hq m n)
    exact (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  have hB_lim : Tendsto B atTop (𝓝 0) := by
    have hlim : Tendsto B atTop (𝓝 (∑' _n : ℕ, (0 : ℝ))) := by
      refine tendsto_tsum_of_dominated_convergence (hsum_R.mul_left (c + 1)) (fun n ↦ ?_)
        (Eventually.of_forall fun m n ↦ ?_)
      · have ht1 : Tendsto (fun m : ℕ ↦
            ‖(QCalculus.complexQPochhammer (q ^ (m + 1)) q (n : ℂ))⁻¹ - 1‖) atTop (𝓝 0) := by
          have ht := ((tendsto_complexQPochhammer_qPow_succ hq n).inv₀ one_ne_zero).sub
            (tendsto_const_nhds (x := (1 : ℂ)))
          simpa only [inv_one, sub_self, norm_zero] using ht.norm
        simpa only [mul_zero] using ht1.const_mul (‖q‖ ^ (n * (n - 1) / 2) * R' ^ n)
      · rw [Real.norm_of_nonneg (by positivity), mul_comm (c + 1)]
        exact mul_le_mul_of_nonneg_left (hinv_bound m n) (by positivity)
    simpa only [tsum_zero] using hlim
  refine tendstoUniformlyOn_of_norm_bound (fun _ ↦ tsum_nonneg fun _ ↦ by positivity) hB_lim
    fun m z hz ↦ ?_
  have hzR : ‖z‖ ≤ R' := hR'_bound z hz
  have hsum1 : Summable fun n : ℕ ↦
      q ^ (n * (n - 1) / 2) * z ^ n /
        QCalculus.complexQPochhammer (q ^ (m + 1)) q (n : ℂ) := by
    refine (hsum_R.mul_left c).of_norm_bounded fun n ↦ ?_
    have hinv : ‖(QCalculus.complexQPochhammer (q ^ (m + 1)) q (n : ℂ))⁻¹‖ ≤ c := by
      rw [norm_inv]
      exact inv_anti₀ (norm_qPochhammerInf_norm_pos hq)
        (qPochhammerInf_norm_le_norm_complexQPochhammer_qPow_succ hq m n)
    rw [div_eq_mul_inv, norm_mul, norm_mul, norm_pow, norm_pow, mul_comm c]
    exact mul_le_mul (by gcongr) hinv (norm_nonneg _) (by positivity)
  have hsum2 : Summable fun n : ℕ ↦ q ^ (n * (n - 1) / 2) * z ^ n := summable_jacobi_pos hq
  have hsumB : Summable fun n : ℕ ↦
      ‖q‖ ^ (n * (n - 1) / 2) * R' ^ n *
        ‖(QCalculus.complexQPochhammer (q ^ (m + 1)) q (n : ℂ))⁻¹ - 1‖ := by
    refine (hsum_R.mul_left (c + 1)).of_norm_bounded fun n ↦ ?_
    rw [Real.norm_of_nonneg (by positivity), mul_comm (c + 1)]
    exact mul_le_mul_of_nonneg_left (hinv_bound m n) (by positivity)
  rw [← hsum1.tsum_sub hsum2]
  refine (norm_tsum_le_tsum_norm (hsum1.sub hsum2).norm).trans ?_
  refine (hsum1.sub hsum2).norm.tsum_le_tsum (fun n ↦ ?_) hsumB
  rw [show q ^ (n * (n - 1) / 2) * z ^ n /
        QCalculus.complexQPochhammer (q ^ (m + 1)) q (n : ℂ) -
      q ^ (n * (n - 1) / 2) * z ^ n =
      q ^ (n * (n - 1) / 2) * z ^ n *
        ((QCalculus.complexQPochhammer (q ^ (m + 1)) q (n : ℂ))⁻¹ - 1) by ring,
    norm_mul, norm_mul, norm_pow, norm_pow]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by gcongr) (by positivity))
    (norm_nonneg _)

/-- For $0 < \lVert q \rVert < 1$ and any compact subset
$K \subseteq \{z \in \mathbb{C} \mid z \ne 0\}$, uniform convergence for $z \in K$ as
$m \to \infty$ of the negative-index branch:
$$\sum_{n=1}^\infty (q^{m+1-n}; q)_n q^{n(n+1)/2} z^{-n} \to
\sum_{n=1}^\infty q^{n(n+1)/2} z^{-n}.$$ -/
theorem tendstoUniformlyOn_semiFinite_neg {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) {K : Set ℂ}
    (hK : IsCompact K) (hK0 : K ⊆ {z : ℂ | z ≠ 0}) :
    TendstoUniformlyOn
      (fun (m : ℕ) (z : ℂ) ↦ ∑' n : ℕ,
        TauCeti.qPochhammer (q ^ ((m + 1 : ℤ) - ((n + 1 : ℕ) : ℤ))) q (n + 1) *
          q ^ ((n + 1) * (n + 2) / 2) * z ^ (-((n + 1 : ℕ) : ℤ)))
      (fun z ↦ ∑' n : ℕ, q ^ ((n + 1) * (n + 2) / 2) * z ^ (-((n + 1 : ℕ) : ℤ)))
      atTop K := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    ((continuousOn_inv₀ (G₀ := ℂ)).mono hK0)
  let M' : ℝ := max M 0
  have hM'_nonneg : 0 ≤ M' := le_max_right M 0
  have hM'_bound : ∀ z ∈ K, ‖z⁻¹‖ ≤ M' := fun z hz ↦ (hM z hz).trans (le_max_left M 0)
  have hsum_M : Summable fun n : ℕ ↦ ‖q‖ ^ ((n + 1) * (n + 2) / 2) * M' ^ (n + 1) := by
    simpa only [abs_of_nonneg hM'_nonneg] using summable_norm_pow_succ_mul_pow hq M'
  let C : ℝ := Real.exp (‖q‖ / (1 - ‖q‖))
  let B : ℕ → ℝ := fun m ↦ ∑' n : ℕ,
    ‖TauCeti.qPochhammer (q ^ ((m + 1 : ℤ) - ((n + 1 : ℕ) : ℤ))) q (n + 1) - 1‖ *
      (‖q‖ ^ ((n + 1) * (n + 2) / 2) * M' ^ (n + 1))
  have hp_bound : ∀ m n : ℕ,
      ‖TauCeti.qPochhammer (q ^ ((m + 1 : ℤ) - ((n + 1 : ℕ) : ℤ))) q (n + 1) - 1‖ ≤
        C + 1 := by
    intro m n
    have h1 := norm_qPochhammer_qPow_succ_sub_le hq hq0 m n
    have h2 := norm_sub_le
      (TauCeti.qPochhammer (q ^ ((m + 1 : ℤ) - ((n + 1 : ℕ) : ℤ))) q (n + 1)) 1
    rw [norm_one] at h2
    linarith
  have hB_lim : Tendsto B atTop (𝓝 0) := by
    have hlim : Tendsto B atTop (𝓝 (∑' _n : ℕ, (0 : ℝ))) := by
      refine tendsto_tsum_of_dominated_convergence (hsum_M.mul_left (C + 1)) (fun n ↦ ?_)
        (Eventually.of_forall fun m n ↦ ?_)
      · have ht1 : Tendsto (fun m : ℕ ↦
            ‖TauCeti.qPochhammer (q ^ ((m + 1 : ℤ) - ((n + 1 : ℕ) : ℤ))) q (n + 1) - 1‖)
            atTop (𝓝 0) := by
          have ht := (tendsto_qPochhammer_qPow_succ_sub hq n).sub
            (tendsto_const_nhds (x := (1 : ℂ)))
          simpa only [sub_self, norm_zero] using ht.norm
        simpa only [zero_mul] using ht1.mul_const (‖q‖ ^ ((n + 1) * (n + 2) / 2) * M' ^ (n + 1))
      · rw [Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_right (hp_bound m n) (by positivity)
    simpa only [tsum_zero] using hlim
  refine tendstoUniformlyOn_of_norm_bound (fun _ ↦ tsum_nonneg fun _ ↦ by positivity) hB_lim
    fun m z hz ↦ ?_
  have hzM : ‖z‖⁻¹ ≤ M' := by rw [← norm_inv]; exact hM'_bound z hz
  have hsum1 : Summable fun n : ℕ ↦
      TauCeti.qPochhammer (q ^ ((m + 1 : ℤ) - ((n + 1 : ℕ) : ℤ))) q (n + 1) *
        q ^ ((n + 1) * (n + 2) / 2) * z ^ (-((n + 1 : ℕ) : ℤ)) := by
    refine (hsum_M.mul_left C).of_norm_bounded fun n ↦ ?_
    rw [zpow_neg, zpow_natCast, norm_mul, norm_mul, norm_pow, norm_inv, norm_pow, ← inv_pow,
      mul_assoc]
    exact mul_le_mul (norm_qPochhammer_qPow_succ_sub_le hq hq0 m n)
      (mul_le_mul_of_nonneg_left (by gcongr) (by positivity)) (by positivity) (Real.exp_pos _).le
  have hsum2 : Summable fun n : ℕ ↦ q ^ ((n + 1) * (n + 2) / 2) * z ^ (-((n + 1 : ℕ) : ℤ)) :=
    summable_jacobi_neg hq (hK0 hz)
  have hsumB : Summable fun n : ℕ ↦
      ‖TauCeti.qPochhammer (q ^ ((m + 1 : ℤ) - ((n + 1 : ℕ) : ℤ))) q (n + 1) - 1‖ *
        (‖q‖ ^ ((n + 1) * (n + 2) / 2) * M' ^ (n + 1)) := by
    refine (hsum_M.mul_left (C + 1)).of_norm_bounded fun n ↦ ?_
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (hp_bound m n) (by positivity)
  rw [← hsum1.tsum_sub hsum2]
  refine (norm_tsum_le_tsum_norm (hsum1.sub hsum2).norm).trans ?_
  refine (hsum1.sub hsum2).norm.tsum_le_tsum (fun n ↦ ?_) hsumB
  rw [show TauCeti.qPochhammer (q ^ ((m + 1 : ℤ) - ((n + 1 : ℕ) : ℤ))) q (n + 1) *
        q ^ ((n + 1) * (n + 2) / 2) * z ^ (-((n + 1 : ℕ) : ℤ)) -
      q ^ ((n + 1) * (n + 2) / 2) * z ^ (-((n + 1 : ℕ) : ℤ)) =
      (TauCeti.qPochhammer (q ^ ((m + 1 : ℤ) - ((n + 1 : ℕ) : ℤ))) q (n + 1) - 1) *
        (q ^ ((n + 1) * (n + 2) / 2) * z ^ (-((n + 1 : ℕ) : ℤ))) by ring,
    norm_mul, norm_mul, norm_pow, zpow_neg, zpow_natCast, norm_inv, norm_pow, ← inv_pow]
  exact mul_le_mul_of_nonneg_left (by gcongr) (norm_nonneg _)

/-- Summability of the bilateral Jacobi triple product series
$\sum_{n \in \mathbb{Z}} q^{n(n-1)/2} z^n$ for $\lVert q \rVert < 1$ and $z \ne 0$. -/
theorem summable_jacobi_triple_product {q z : ℂ} (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    Summable fun n : ℤ ↦ q ^ (n * (n - 1) / 2) * z ^ n := by
  rw [← intSplitEquiv.symm.summable_iff]
  refine Summable.sum _ ?_ ?_
  · refine (summable_jacobi_pos (z := z) hq).congr fun n ↦ ?_
    dsimp only [intSplitEquiv, Equiv.coe_fn_symm_mk, Function.comp_apply]
    rw [nat_mul_pred_div_two_zpow, zpow_natCast]
  · refine (summable_jacobi_neg (z := z) hq hz).congr fun n ↦ ?_
    dsimp only [intSplitEquiv, Equiv.coe_fn_symm_mk, Function.comp_apply]
    rw [int_neg_succ_mul_pred_div_two, zpow_natCast]

private lemma tsum_jacobi_eq_split {q z : ℂ} (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    (∑' n : ℤ, q ^ (n * (n - 1) / 2) * z ^ n) =
      (∑' n : ℕ, q ^ (n * (n - 1) / 2) * z ^ n) +
        ∑' n : ℕ, q ^ ((n + 1) * (n + 2) / 2) * z ^ (-((n + 1 : ℕ) : ℤ)) := by
  let f : ℤ → ℂ := fun k ↦ q ^ (k * (k - 1) / 2) * z ^ k
  have h1 : HasSum ((f ∘ intSplitEquiv.symm) ∘ Sum.inl)
      (∑' n : ℕ, q ^ (n * (n - 1) / 2) * z ^ n) := by
    refine (summable_jacobi_pos (z := z) hq).hasSum.congr_fun fun n ↦ ?_
    dsimp only [f, intSplitEquiv, Equiv.coe_fn_symm_mk, Function.comp_apply]
    rw [nat_mul_pred_div_two_zpow, zpow_natCast]
  have h2 : HasSum ((f ∘ intSplitEquiv.symm) ∘ Sum.inr)
      (∑' n : ℕ, q ^ ((n + 1) * (n + 2) / 2) * z ^ (-((n + 1 : ℕ) : ℤ))) := by
    refine (summable_jacobi_neg (z := z) hq hz).hasSum.congr_fun fun n ↦ ?_
    dsimp only [f, intSplitEquiv, Equiv.coe_fn_symm_mk, Function.comp_apply]
    rw [int_neg_succ_mul_pred_div_two, zpow_natCast]
  exact (intSplitEquiv.symm.hasSum_iff.mp (HasSum.sum h1 h2)).tsum_eq

private lemma qPochhammerInf_sub_one_norm_le {q : ℂ} (hq : ‖q‖ < 1) {R : ℝ} (hR : 1 ≤ R)
    {w : ℂ} (hw : ‖w‖ ≤ R) :
    ‖TauCeti.qPochhammerInf w q - 1‖ ≤
      ‖w‖ * ∑' k : ℕ, ‖q‖ ^ (k + 1).choose 2 * R ^ k / ‖TauCeti.qPochhammer q q (k + 1)‖ := by
  let g : ℕ → ℂ := fun k ↦ (-1 : ℂ) ^ k * q ^ k.choose 2 * w ^ k / TauCeti.qPochhammer q q k
  have hgs : Summable g := (QCalculus.summable_norm_euler_qPochhammerInf hq w).of_norm
  have heq : TauCeti.qPochhammerInf w q = 1 + ∑' k : ℕ, g (k + 1) := by
    rw [← (QCalculus.hasSum_euler_qPochhammerInf hq w).tsum_eq, hgs.tsum_eq_zero_add]
    simp [g]
  have hsum_R : Summable fun k : ℕ ↦
      ‖q‖ ^ (k + 1).choose 2 * R ^ k / ‖TauCeti.qPochhammer q q (k + 1)‖ := by
    have hE := (QCalculus.summable_norm_euler_qPochhammerInf hq (R : ℂ)).comp_injective
      Nat.succ_injective
    have hR0 : 0 < R := by linarith
    refine (hE.mul_left R⁻¹).congr fun k ↦ ?_
    dsimp only [Function.comp_apply]
    have hqk : ‖TauCeti.qPochhammer q q (k + 1)‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq (k + 1))
    rw [norm_div, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
      norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR0, pow_succ']
    field_simp [hR0.ne', hqk]
  have hsum_g1 : Summable fun k : ℕ ↦ g (k + 1) := hgs.comp_injective Nat.succ_injective
  rw [heq, add_sub_cancel_left]
  refine (norm_tsum_le_tsum_norm hsum_g1.norm).trans ?_
  rw [← tsum_mul_left]
  refine hsum_g1.norm.tsum_le_tsum (fun k ↦ ?_) (hsum_R.mul_left ‖w‖)
  dsimp only [g]
  rw [norm_div, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
    norm_pow, pow_succ']
  have hpow : ‖w‖ ^ k ≤ R ^ k := pow_le_pow_left₀ (norm_nonneg w) hw k
  calc ‖q‖ ^ (k + 1).choose 2 * (‖w‖ * ‖w‖ ^ k) / ‖TauCeti.qPochhammer q q (k + 1)‖
      ≤ ‖q‖ ^ (k + 1).choose 2 * (‖w‖ * R ^ k) / ‖TauCeti.qPochhammer q q (k + 1)‖ := by gcongr
    _ = ‖w‖ * (‖q‖ ^ (k + 1).choose 2 * R ^ k / ‖TauCeti.qPochhammer q q (k + 1)‖) := by ring

/-- For $0 < \lVert q \rVert < 1$ and any compact subset
$K \subseteq \{z \in \mathbb{C} \mid z \ne 0\}$, uniform convergence for $z \in K$ as
$m \to \infty$ of the full semi-finite series:
$$\sum_{n=-m}^\infty \frac{q^{n(n-1)/2} z^n}{(q^{m+1}; q)_n} \to
\sum_{n=-\infty}^\infty q^{n(n-1)/2} z^n.$$ -/
theorem tendstoUniformlyOn_semiFinite_lhs {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) {K : Set ℂ}
    (hK : IsCompact K) (hK0 : K ⊆ {z : ℂ | z ≠ 0}) :
    TendstoUniformlyOn
      (fun (m : ℕ) (z : ℂ) ↦ ∑' n : {n : ℤ // -(m : ℤ) ≤ n},
        q ^ (n.1 * (n.1 - 1) / 2) * z ^ n.1 /
          QCalculus.complexQPochhammer (q ^ (m + 1)) q (n.1 : ℂ))
      (fun z ↦ ∑' n : ℤ, q ^ (n * (n - 1) / 2) * z ^ n)
      atTop K := by
  have hpos := Metric.tendstoUniformlyOn_iff.mp (tendstoUniformlyOn_semiFinite_pos hq hK)
  have hneg := Metric.tendstoUniformlyOn_iff.mp (tendstoUniformlyOn_semiFinite_neg hq hq0 hK hK0)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hpos (ε / 2) (half_pos hε), hneg (ε / 2) (half_pos hε)] with m hm1 hm2
  intro z hz
  have hz0 : z ≠ 0 := hK0 hz
  rw [semiFinite_split hq hq0 hz0 m, tsum_jacobi_eq_split hq hz0, dist_eq_norm]
  have hsplit :
      (∑' n : ℕ, q ^ (n * (n - 1) / 2) * z ^ n) +
          (∑' n : ℕ, q ^ ((n + 1) * (n + 2) / 2) * z ^ (-((n + 1 : ℕ) : ℤ))) -
        ((∑' n : ℕ, q ^ (n * (n - 1) / 2) * z ^ n /
            QCalculus.complexQPochhammer (q ^ (m + 1)) q (n : ℂ)) +
          (∑' n : ℕ, TauCeti.qPochhammer (q ^ ((m + 1 : ℤ) - ((n + 1 : ℕ) : ℤ))) q (n + 1) *
            q ^ ((n + 1) * (n + 2) / 2) * z ^ (-((n + 1 : ℕ) : ℤ)))) =
        ((∑' n : ℕ, q ^ (n * (n - 1) / 2) * z ^ n) -
          (∑' n : ℕ, q ^ (n * (n - 1) / 2) * z ^ n /
            QCalculus.complexQPochhammer (q ^ (m + 1)) q (n : ℂ))) +
        ((∑' n : ℕ, q ^ ((n + 1) * (n + 2) / 2) * z ^ (-((n + 1 : ℕ) : ℤ))) -
          (∑' n : ℕ, TauCeti.qPochhammer (q ^ ((m + 1 : ℤ) - ((n + 1 : ℕ) : ℤ))) q (n + 1) *
            q ^ ((n + 1) * (n + 2) / 2) * z ^ (-((n + 1 : ℕ) : ℤ)))) := by ring
  rw [hsplit]
  refine (norm_add_le _ _).trans_lt ?_
  have h1 := hm1 z hz
  have h2 := hm2 z hz
  rw [dist_eq_norm] at h1 h2
  linarith

/-- For $\lVert q \rVert < 1$ and any compact subset
$K \subseteq \{z \in \mathbb{C} \mid z \ne 0\}$, uniform convergence for $z \in K$ as
$m \to \infty$ of the finite-product right-hand side:
$$(q; q)_m (-q/z; q)_m (-z; q)_\infty \to (q; q)_\infty (-q/z; q)_\infty (-z; q)_\infty.$$ -/
theorem tendstoUniformlyOn_semiFinite_rhs {q : ℂ} (hq : ‖q‖ < 1) {K : Set ℂ}
    (hK : IsCompact K) (hK0 : K ⊆ {z : ℂ | z ≠ 0}) :
    TendstoUniformlyOn
      (fun m z ↦ TauCeti.qPochhammer q q m * TauCeti.qPochhammer (-q / z) q m *
        TauCeti.qPochhammerInf (-z) q)
      (fun z ↦ TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (-q / z) q *
        TauCeti.qPochhammerInf (-z) q)
      atTop K := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    ((continuousOn_inv₀ (G₀ := ℂ)).mono hK0)
  have hcont_z : Continuous fun z : ℂ ↦ TauCeti.qPochhammerInf (-z) q :=
    (TauCeti.continuous_qPochhammerInf_left hq).comp continuous_neg
  obtain ⟨Cinf, hCinf⟩ := hK.exists_bound_of_continuousOn hcont_z.continuousOn
  have hcont_qz : ContinuousOn (fun z : ℂ ↦ TauCeti.qPochhammerInf (-q / z) q) K :=
    (TauCeti.continuous_qPochhammerInf_left hq).comp_continuousOn
      (continuousOn_const.div continuousOn_id (fun z hz ↦ hK0 hz))
  obtain ⟨Cqz, hCqz⟩ := hK.exists_bound_of_continuousOn hcont_qz
  let R : ℝ := max (‖q‖ * max M 0) 1
  have hR_ge1 : 1 ≤ R := le_max_right _ 1
  let K_exp : ℝ :=
    ∑' k : ℕ, ‖q‖ ^ (k + 1).choose 2 * R ^ k / ‖TauCeti.qPochhammer q q (k + 1)‖
  let D : ℝ := Real.exp (R / (1 - ‖q‖)) * (R * K_exp)
  have hqz_bound : ∀ z ∈ K, ‖-q / z‖ ≤ R := by
    intro z hz
    rw [div_eq_mul_inv, norm_mul, norm_neg]
    exact (mul_le_mul_of_nonneg_left ((hM z hz).trans (le_max_left M 0)) (norm_nonneg q)).trans
      (le_max_left _ 1)
  have hD_unif : ∀ m : ℕ, ∀ z ∈ K,
      ‖TauCeti.qPochhammer (-q / z) q m - TauCeti.qPochhammerInf (-q / z) q‖ ≤ D * ‖q‖ ^ m := by
    intro m z hz
    have hfac := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (-q / z) m
    rw [norm_sub_rev, show TauCeti.qPochhammerInf (-q / z) q - TauCeti.qPochhammer (-q / z) q m =
        TauCeti.qPochhammer (-q / z) q m *
          (TauCeti.qPochhammerInf (-q / z * q ^ m) q - 1) by rw [hfac]; ring,
      norm_mul]
    have h1 : ‖TauCeti.qPochhammer (-q / z) q m‖ ≤ Real.exp (R / (1 - ‖q‖)) :=
      (QCalculus.norm_qPochhammer_le_exp (-q / z) hq m).trans
        (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (hqz_bound z hz) (sub_pos.mpr hq).le))
    have hw : ‖-q / z * q ^ m‖ ≤ R := by
      rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ (norm_nonneg q) hq.le)).trans (hqz_bound z hz)
    have h2 : ‖TauCeti.qPochhammerInf (-q / z * q ^ m) q - 1‖ ≤ R * K_exp * ‖q‖ ^ m := by
      refine (qPochhammerInf_sub_one_norm_le hq hR_ge1 hw).trans ?_
      rw [norm_mul, norm_pow]
      have hK_nn : 0 ≤ K_exp := tsum_nonneg fun _ ↦ by positivity
      calc ‖-q / z‖ * ‖q‖ ^ m * K_exp
          ≤ R * ‖q‖ ^ m * K_exp := by gcongr; exact hqz_bound z hz
        _ = R * K_exp * ‖q‖ ^ m := by ring
    calc ‖TauCeti.qPochhammer (-q / z) q m‖ * ‖TauCeti.qPochhammerInf (-q / z * q ^ m) q - 1‖
        ≤ Real.exp (R / (1 - ‖q‖)) * (R * K_exp * ‖q‖ ^ m) :=
          mul_le_mul h1 h2 (norm_nonneg _) (Real.exp_pos _).le
      _ = D * ‖q‖ ^ m := by ring
  let C_inf : ℝ := max Cinf 0
  let C_qz : ℝ := max Cqz 0
  let B : ℕ → ℝ := fun m ↦
    ‖TauCeti.qPochhammer q q m - TauCeti.qPochhammerInf q q‖ * (C_qz * C_inf) +
      ‖TauCeti.qPochhammer q q m‖ * (D * ‖q‖ ^ m) * C_inf
  have hB_nonneg : ∀ m, 0 ≤ B m := fun m ↦ by
    have h1 : 0 ≤ C_qz * C_inf := mul_nonneg (le_max_right _ 0) (le_max_right _ 0)
    have h2 : 0 ≤ D * ‖q‖ ^ m := mul_nonneg (by positivity) (by positivity)
    positivity
  have hB_lim : Tendsto B atTop (𝓝 0) := by
    have htq : Tendsto (fun m : ℕ ↦ ‖TauCeti.qPochhammer q q m - TauCeti.qPochhammerInf q q‖)
        atTop (𝓝 0) := by
      simpa only [sub_self, norm_zero] using
        ((TauCeti.tendsto_qPochhammer hq q).sub
          (tendsto_const_nhds (x := TauCeti.qPochhammerInf q q))).norm
    have htp : Tendsto (fun m : ℕ ↦ ‖TauCeti.qPochhammer q q m‖) atTop
        (𝓝 ‖TauCeti.qPochhammerInf q q‖) :=
      (TauCeti.tendsto_qPochhammer hq q).norm
    have hq_real : ‖‖q‖‖ < 1 := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg q)] using hq
    have htpow : Tendsto (fun m : ℕ ↦ D * ‖q‖ ^ m) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq_real).const_mul D
    have hterm1 : Tendsto (fun m : ℕ ↦
        ‖TauCeti.qPochhammer q q m - TauCeti.qPochhammerInf q q‖ * (C_qz * C_inf))
        atTop (𝓝 0) := by
      simpa only [zero_mul] using htq.mul_const (C_qz * C_inf)
    have hterm2 : Tendsto (fun m : ℕ ↦ ‖TauCeti.qPochhammer q q m‖ * (D * ‖q‖ ^ m) * C_inf)
        atTop (𝓝 0) := by
      simpa only [mul_zero, zero_mul] using ((htp.mul htpow).mul_const C_inf)
    simpa only [add_zero] using hterm1.add hterm2
  refine tendstoUniformlyOn_of_norm_bound hB_nonneg hB_lim fun m z hz ↦ ?_
  have hdiff :
      TauCeti.qPochhammer q q m * TauCeti.qPochhammer (-q / z) q m * TauCeti.qPochhammerInf (-z) q -
        TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (-q / z) q *
          TauCeti.qPochhammerInf (-z) q =
      (TauCeti.qPochhammer q q m - TauCeti.qPochhammerInf q q) *
        (TauCeti.qPochhammerInf (-q / z) q * TauCeti.qPochhammerInf (-z) q) +
      TauCeti.qPochhammer q q m *
        (TauCeti.qPochhammer (-q / z) q m - TauCeti.qPochhammerInf (-q / z) q) *
        TauCeti.qPochhammerInf (-z) q := by ring
  rw [hdiff]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_mul, norm_mul]
  have hz_inf : ‖TauCeti.qPochhammerInf (-z) q‖ ≤ C_inf := (hCinf z hz).trans (le_max_left _ 0)
  have hqz_inf : ‖TauCeti.qPochhammerInf (-q / z) q‖ ≤ C_qz := (hCqz z hz).trans (le_max_left _ 0)
  have hd := hD_unif m z hz
  exact add_le_add (by gcongr) (by gcongr)

end BoundsAndLimits

/-! ### Jacobi's triple product identity -/

section MainTheorem

private lemma jacobi_triple_product_zero (z : ℂ) :
    TauCeti.qPochhammerInf 0 0 * TauCeti.qPochhammerInf (-0 / z) 0 *
        TauCeti.qPochhammerInf (-z) 0 =
      ∑' n : ℤ, (0 : ℂ) ^ (n * (n - 1) / 2) * z ^ n := by
  have hlhs : TauCeti.qPochhammerInf 0 0 * TauCeti.qPochhammerInf (-0 / z) 0 *
      TauCeti.qPochhammerInf (-z) 0 = 1 + z := by
    rw [TauCeti.qPochhammerInf_zero_right, neg_zero, zero_div, TauCeti.qPochhammerInf_zero_right,
      TauCeti.qPochhammerInf_zero_right]
    ring
  have hrhs : (∑' n : ℤ, (0 : ℂ) ^ (n * (n - 1) / 2) * z ^ n) = 1 + z := by
    have hsupport : (∑' n : ℤ, (0 : ℂ) ^ (n * (n - 1) / 2) * z ^ n) =
        ∑ n ∈ ({0, 1} : Finset ℤ), (0 : ℂ) ^ (n * (n - 1) / 2) * z ^ n := by
      refine tsum_eq_sum fun n hn ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      have hpos : 0 < n * (n - 1) / 2 := by
        have h2 : 2 ≤ n * (n - 1) := by
          rcases lt_trichotomy n 0 with hneg | rfl | hpos'
          · nlinarith
          · exact absurd rfl hn.1
          · have : 2 ≤ n := by omega
            nlinarith
        omega
      rw [zero_zpow _ hpos.ne', zero_mul]
    rw [hsupport, Finset.sum_pair (by norm_num : (0 : ℤ) ≠ 1)]
    simp
  rw [hlhs, hrhs]

/-- Jacobi's triple product identity: for any complex numbers $q, z$ with $\lVert q \rVert < 1$
and $z \ne 0$,
$$(q; q)_\infty (-q/z; q)_\infty (-z; q)_\infty = \sum_{n=-\infty}^\infty q^{n(n-1)/2} z^n.$$ -/
theorem jacobi_triple_product {q z : ℂ} (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (-q / z) q *
        TauCeti.qPochhammerInf (-z) q =
      ∑' n : ℤ, q ^ (n * (n - 1) / 2) * z ^ n := by
  by_cases hq0 : q = 0
  · subst hq0
    exact jacobi_triple_product_zero z
  · have hK : IsCompact ({z} : Set ℂ) := isCompact_singleton
    have hK0 : ({z} : Set ℂ) ⊆ {w : ℂ | w ≠ 0} := by
      intro w hw
      rw [Set.mem_singleton_iff] at hw
      rwa [hw]
    have hlhs := ((tendstoUniformlyOn_semiFinite_lhs hq hq0 hK hK0).tendsto_at
      (Set.mem_singleton z)).congr (semiFinite_identity hq hq0 hz)
    have hrhs := (tendstoUniformlyOn_semiFinite_rhs hq hK hK0).tendsto_at
      (Set.mem_singleton z)
    exact tendsto_nhds_unique hrhs hlhs

/-- `HasSum` formulation of Jacobi's triple product identity for $\lVert q \rVert < 1$ and
$z \ne 0$. -/
theorem hasSum_jacobi_triple_product {q z : ℂ} (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    HasSum (fun n : ℤ ↦ q ^ (n * (n - 1) / 2) * z ^ n)
      (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (-q / z) q *
        TauCeti.qPochhammerInf (-z) q) := by
  rw [jacobi_triple_product hq hz]
  exact (summable_jacobi_triple_product hq hz).hasSum

end MainTheorem

/-! ### Non-vacuity witnesses -/

section Witnesses

/-- Concrete non-vacuity witness for Zhu's semi-finite identity at $(q, z, m) = (1/2, 1, 1)$
(including nonvanishing of the right-hand side). -/
theorem semiFinite_identity_witness :
    (∑' n : {n : ℤ // -(1 : ℤ) ≤ n},
        (1 / 2 : ℂ) ^ (n.1 * (n.1 - 1) / 2) * (1 : ℂ) ^ n.1 /
          QCalculus.complexQPochhammer ((1 / 2 : ℂ) ^ 2) (1 / 2) (n.1 : ℂ)) =
      TauCeti.qPochhammer (1 / 2 : ℂ) (1 / 2) 1 *
        TauCeti.qPochhammer (-(1 / 2 : ℂ) / 1) (1 / 2) 1 *
        TauCeti.qPochhammerInf (-1) (1 / 2) ∧
    TauCeti.qPochhammer (1 / 2 : ℂ) (1 / 2) 1 *
      TauCeti.qPochhammer (-(1 / 2 : ℂ) / 1) (1 / 2) 1 *
      TauCeti.qPochhammerInf (-1) (1 / 2) ≠ 0 := by
  refine ⟨semiFinite_identity (q := (1 / 2 : ℂ)) (z := (1 : ℂ))
    (by norm_num) (by norm_num) one_ne_zero 1, ?_⟩
  rw [TauCeti.qPochhammer_one, TauCeti.qPochhammer_one]
  exact mul_ne_zero (by norm_num)
    (TauCeti.qPochhammerInf_ne_zero_of_norm_le_one (by norm_num) (by norm_num) (by norm_num))

/-- Concrete non-vacuity witnesses for Jacobi's triple product identity at $(q, z) = (1/2, 1)$
(including nonvanishing of the triple product) and at the boundary base $q = 0, z = 2$. -/
theorem jacobi_triple_product_witness :
    (HasSum (fun n : ℤ ↦ (1 / 2 : ℂ) ^ (n * (n - 1) / 2) * (1 : ℂ) ^ n)
        (TauCeti.qPochhammerInf (1 / 2 : ℂ) (1 / 2) *
          TauCeti.qPochhammerInf (-(1 / 2 : ℂ) / 1) (1 / 2) *
          TauCeti.qPochhammerInf (-1) (1 / 2)) ∧
      TauCeti.qPochhammerInf (1 / 2 : ℂ) (1 / 2) *
          TauCeti.qPochhammerInf (-(1 / 2 : ℂ) / 1) (1 / 2) *
          TauCeti.qPochhammerInf (-1) (1 / 2) ≠ 0) ∧
      (∑' n : ℤ, (0 : ℂ) ^ (n * (n - 1) / 2) * (2 : ℂ) ^ n) = 3 := by
  refine ⟨⟨hasSum_jacobi_triple_product (by norm_num) one_ne_zero, ?_⟩, ?_⟩
  · have h1 : TauCeti.qPochhammerInf (1 / 2 : ℂ) (1 / 2) ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (by norm_num) (by norm_num)
    have h2 : TauCeti.qPochhammerInf (-(1 / 2 : ℂ) / 1) (1 / 2) ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (by norm_num) (by norm_num)
    have h3 : TauCeti.qPochhammerInf (-1 : ℂ) (1 / 2) ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_le_one (by norm_num) (by norm_num) (by norm_num)
    exact mul_ne_zero (mul_ne_zero h1 h2) h3
  · rw [← jacobi_triple_product (q := (0 : ℂ)) (z := (2 : ℂ)) (by norm_num) (by norm_num),
      TauCeti.qPochhammerInf_zero_right, neg_zero, zero_div, TauCeti.qPochhammerInf_zero_right,
      TauCeti.qPochhammerInf_zero_right]
    norm_num

end Witnesses

end Papers.arxiv_2106_16156
