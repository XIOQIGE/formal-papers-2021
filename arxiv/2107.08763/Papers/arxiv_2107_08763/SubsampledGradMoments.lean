module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonious M. Girgis, Deepesh Data, Suhas
   Diggavi, "Renyi Differential Privacy of the Subsampled Shuffle Model in Distributed
   Learning", arXiv:2107.08763 (v1), https://arxiv.org/abs/2107.08763. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2107_08763.UpperLowerBounds
public import PaperLib.Optimization.FirstOrder.ProjectedSubgradient

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Subsampled Shuffled Gradient Moments for CLDP-SGD

This module formalizes finite-dimensional $\ell_p$-to-$\ell_2$ norm comparisons, dual-norm
Lipschitz subgradient bounds, zero clipping bias, exact unbiasedness, and the second-moment bound
for subsampled shuffled gradient estimators in Girgis, Data, and Diggavi, *Renyi Differential
Privacy of the Subsampled Shuffle Model in Distributed Learning* (`arXiv:2107.08763v1`).

## Main declarations

- `Papers.arxiv_2107_08763.lpToL2Factor`,
  `Papers.arxiv_2107_08763.norm_euclidean_sq_le_withLp_sq`:
  $\|\mathbf{u}\|_2^2 \le \max\{d^{1 - 2/p}, 1\} \|\mathbf{u}\|_p^2$ for $1 \le p \le \infty$.
- `Papers.arxiv_2107_08763.norm_withLp_le_of_mem_hilbertSubdiff_dualLipschitz`,
  `Papers.arxiv_2107_08763.cldpClip_eq_self_of_norm_le`:
  dual-norm subgradient bound and zero clipping bias when subgradients lie in $\mathcal{B}_p^d(L)$.
- `Papers.arxiv_2107_08763.decodeMsgAvg`, `Papers.arxiv_2107_08763.decodeHistogramAvg`,
  `Papers.arxiv_2107_08763.subsampledShuffle_decode_unbiased`,
  `Papers.arxiv_2107_08763.subsampledShuffle_decode_second_moment_le`:
  exact unbiasedness and second-moment bound
  $\mathbb{E}\|\overline{\mathbf{g}}_t\|_2^2 \le \max\{d^{1 - 2/p}, 1\} L^2 + G_p^2(L) / (\gamma n)$
  for any unbiased bounded-variance $\varepsilon_0$-LDP randomizer $\mathcal{R}_p$.

## Source correspondence

From `arXiv:2107.08763v1`:
- `app_optimization_performance.tex:19, 27` (Section 8):
  `lpToL2Factor`, `norm_euclidean_sq_le_withLp_sq`,
  `norm_withLp_le_of_mem_hilbertSubdiff_dualLipschitz`, `cldpClip_eq_self_of_norm_le`.
- `preliminaries.tex:74-75`, `main_results.tex:12-17`, `app_optimization_performance.tex:8-9`
  (Section 8): `decodeMsgAvg`, `decodeHistogramAvg`, `subsampledShuffle_decode_unbiased`.
- `app_optimization_performance.tex:11-28` (``, Lemma 8 / Section 8):
  `subsampledShuffle_decode_second_moment_le`.

## Formalization Notes

- `app_optimization_performance.tex:11-17` (``, Lemma 8): the display
  in line 14 specializes to hardcoded constants from prior randomizer constructions rather than the
  general variance bound $G_p^2(L)$ derived in line 25 and used in Theorem 3 (see
  `counterexample_lemma8_hardcoded_bound` in `Errata.lean`).
- `app_optimization_performance.tex:24` (step `(b)` of Lemma 8): omits the without-replacement
  subsampling variance across heterogeneous client gradients when $1 \le k < n$ (see
  `counterexample_lemma8_step_b_variance` in `Errata.lean`); conditioning on each sampled
  $k$-subset first establishes line 25 directly in `subsampledShuffle_decode_second_moment_le`.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory InformationTheory Optimization
open scoped BigOperators ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2107_08763

/-! ### 1. Finite-Dimensional $\ell_p$-to-$\ell_2$ Norm Comparison and Dual Subgradient Bounds -/

section NormBounds

/-- Scaling factor $\max\{d^{1 - 2/p}, 1\}$ converting squared $\ell_p$-norm bounds to squared
$\ell_2$-norm bounds on $\mathbb{R}^d$, with $1/p = 0$ when $p = \infty$. -/
noncomputable def lpToL2Factor (d : ℕ) (p : ℝ≥0∞) : ℝ :=
  if p = ⊤ then max (d : ℝ) 1
  else max ((d : ℝ) ^ (1 - 2 / p.toReal)) 1

/-- Unfolding formula for `lpToL2Factor`. -/
lemma lpToL2Factor_def (d : ℕ) (p : ℝ≥0∞) :
    lpToL2Factor d p =
      if p = ⊤ then max (d : ℝ) 1
      else max ((d : ℝ) ^ (1 - 2 / p.toReal)) 1 :=
  rfl

/-- `lpToL2Factor d p` is always at least `1`. -/
lemma one_le_lpToL2Factor (d : ℕ) (p : ℝ≥0∞) : 1 ≤ lpToL2Factor d p := by
  rw [lpToL2Factor_def]
  split_ifs <;> exact le_max_right _ 1

/-- `lpToL2Factor d p` is strictly positive. -/
lemma lpToL2Factor_pos (d : ℕ) (p : ℝ≥0∞) : 0 < lpToL2Factor d p :=
  zero_lt_one.trans_le (one_le_lpToL2Factor d p)

/-- Sum of `r`-th powers of nonnegative reals is at most the `r`-th power of their sum when
`1 ≤ r`. -/
private lemma sum_rpow_le_rpow_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) {r : ℝ} (hr : 1 ≤ r) :
    ∑ i ∈ s, f i ^ r ≤ (∑ i ∈ s, f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, Real.zero_rpow (by linarith)]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hih : ∑ i ∈ s, f i ^ r ≤ (∑ i ∈ s, f i) ^ r :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    set x := f a
    set y := ∑ i ∈ s, f i
    by_cases hxy : x + y = 0
    · have hx0 : x = 0 := by linarith
      have hy0 : y = 0 := by linarith
      have hr0 : r ≠ 0 := by linarith
      calc
        x ^ r + ∑ i ∈ s, f i ^ r ≤ x ^ r + y ^ r := add_le_add_right hih _
        _ = 0 := by rw [hx0, hy0, Real.zero_rpow hr0, add_zero]
        _ = (x + y) ^ r := by rw [hxy, Real.zero_rpow hr0]
    · have hxy_pos : 0 < x + y := lt_of_le_of_ne (add_nonneg ha0 hs0) (Ne.symm hxy)
      have hdiv_x : x / (x + y) ≤ 1 := (div_le_one hxy_pos).mpr (by linarith)
      have hdiv_y : y / (x + y) ≤ 1 := (div_le_one hxy_pos).mpr (by linarith)
      have hpx : (x / (x + y)) ^ r ≤ x / (x + y) := by
        rcases eq_or_lt_of_le (div_nonneg ha0 hxy_pos.le) with h0 | hpos
        · rw [← h0, Real.zero_rpow (by linarith)]
        · simpa using Real.rpow_le_rpow_of_exponent_ge hpos hdiv_x hr
      have hpy : (y / (x + y)) ^ r ≤ y / (x + y) := by
        rcases eq_or_lt_of_le (div_nonneg hs0 hxy_pos.le) with h0 | hpos
        · rw [← h0, Real.zero_rpow (by linarith)]
        · simpa using Real.rpow_le_rpow_of_exponent_ge hpos hdiv_y hr
      have hsum1 : (x / (x + y)) ^ r + (y / (x + y)) ^ r ≤ 1 := by
        calc
          (x / (x + y)) ^ r + (y / (x + y)) ^ r ≤ x / (x + y) + y / (x + y) := add_le_add hpx hpy
          _ = 1 := by rw [← add_div, div_self hxy_pos.ne']
      have hmul := mul_le_mul_of_nonneg_right hsum1 (Real.rpow_nonneg hxy_pos.le r)
      rw [one_mul, add_mul, ← Real.mul_rpow (div_nonneg ha0 hxy_pos.le) hxy_pos.le,
        ← Real.mul_rpow (div_nonneg hs0 hxy_pos.le) hxy_pos.le,
        div_mul_cancel₀ _ hxy_pos.ne', div_mul_cancel₀ _ hxy_pos.ne'] at hmul
      exact (add_le_add_right hih _).trans hmul

/-- Finite-dimensional $\ell_p$-to-$\ell_2$ norm comparison: for every $d \in \mathbb{N}$,
$1 \le p \le \infty$, and $x \in \mathrm{WithLp}\,p\,(\mathrm{Fin}\,d \to \mathbb{R})$,
$$\|\mathrm{toLp}\,2\,x.\mathrm{ofLp}\|_2^2 \le \mathrm{lpToL2Factor}(d, p) \cdot \|x\|_p^2.$$ -/
theorem norm_euclidean_sq_le_withLp_sq {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (x : WithLp p (Fin d → ℝ)) :
    ‖(WithLp.toLp 2 x.ofLp : EuclideanSpace ℝ (Fin d))‖ ^ 2 ≤
      lpToL2Factor d p * ‖x‖ ^ 2 := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  have hl2_sq :
      ‖(WithLp.toLp 2 x.ofLp : EuclideanSpace ℝ (Fin d))‖ ^ 2 =
        ∑ i : Fin d, ‖x.ofLp i‖ ^ 2 := by
    rw [PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
  rw [hl2_sq]
  rcases eq_or_ne d 0 with rfl | hd0
  · simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact mul_nonneg (lpToL2Factor_pos 0 p).le (sq_nonneg _)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
  by_cases htop : p = ⊤
  · subst htop
    rw [lpToL2Factor_def, ite_eq_left rfl]
    have hcoord : ∀ i : Fin d, ‖x.ofLp i‖ ^ 2 ≤ ‖x‖ ^ 2 := fun i ↦ by
      have hle : ‖x.ofLp i‖ ≤ ‖x‖ := by
        rw [PiLp.norm_eq_ciSup]
        exact le_ciSup (f := fun j : Fin d ↦ ‖x.ofLp j‖) (Finite.bddAbove_range _) i
      exact sq_le_sq' (by linarith [norm_nonneg (x.ofLp i), norm_nonneg x]) hle
    calc
      ∑ i : Fin d, ‖x.ofLp i‖ ^ 2 ≤ ∑ _i : Fin d, ‖x‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = (d : ℝ) * ‖x‖ ^ 2 := by simp
      _ ≤ max (d : ℝ) 1 * ‖x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  · rw [lpToL2Factor_def, ite_eq_right htop]
    set pr : ℝ := p.toReal
    have hpr_ge1 : 1 ≤ pr := by
      have h1 : (1 : ℝ≥0∞).toReal ≤ p.toReal := ENNReal.toReal_mono htop hp
      simpa [pr] using h1
    have hpr_pos : 0 < pr := zero_lt_one.trans_le hpr_ge1
    have hp_norm : ‖x‖ = (∑ i : Fin d, ‖x.ofLp i‖ ^ pr) ^ (1 / pr) :=
      PiLp.norm_eq_sum hpr_pos x
    rcases le_or_gt pr 2 with hpr_le2 | hpr_gt2
    · have hr : 1 ≤ 2 / pr := (one_le_div hpr_pos).mpr hpr_le2
      have h1 : ∑ i : Fin d, ‖x.ofLp i‖ ^ 2 =
          ∑ i : Fin d, (‖x.ofLp i‖ ^ pr) ^ (2 / pr) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ hpr_pos.ne', Real.rpow_two]
      have h2 : ∑ i : Fin d, (‖x.ofLp i‖ ^ pr) ^ (2 / pr) ≤
          (∑ i : Fin d, ‖x.ofLp i‖ ^ pr) ^ (2 / pr) :=
        sum_rpow_le_rpow_sum Finset.univ (fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hr
      have h3 : (∑ i : Fin d, ‖x.ofLp i‖ ^ pr) ^ (2 / pr) = ‖x‖ ^ 2 := by
        rw [hp_norm, ← Real.rpow_natCast _ 2,
          ← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
        congr 1
        ring
      calc
        ∑ i : Fin d, ‖x.ofLp i‖ ^ 2 ≤ ‖x‖ ^ 2 := by linarith
        _ = 1 * ‖x‖ ^ 2 := (one_mul _).symm
        _ ≤ max ((d : ℝ) ^ (1 - 2 / pr)) 1 * ‖x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
    · set r : ℝ := pr / 2
      set r' : ℝ := pr / (pr - 2)
      have hr_gt1 : 1 < r := by dsimp [r]; linarith
      have hr'_pos : 0 < r' := div_pos hpr_pos (by linarith)
      have hconj : r.HolderConjugate r' := by
        rw [Real.holderConjugate_iff]
        refine ⟨hr_gt1, ?_⟩
        dsimp [r, r']
        field_simp [hpr_pos.ne', (show pr - 2 ≠ 0 by linarith)]
        ring
      have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hconj
        (f := fun i : Fin d ↦ ‖x.ofLp i‖ ^ 2)
        (g := fun _ : Fin d ↦ (1 : ℝ))
        (fun i _ ↦ sq_nonneg _) (fun _ _ ↦ zero_le_one)
      have hfg : (∑ i ∈ Finset.univ, ‖x.ofLp i‖ ^ 2 * (1 : ℝ)) = ∑ i : Fin d, ‖x.ofLp i‖ ^ 2 := by
        simp
      have hf_r : (∑ i ∈ Finset.univ, (‖x.ofLp i‖ ^ 2) ^ r) ^ (1 / r) = ‖x‖ ^ 2 := by
        have hsum_eq : (∑ i ∈ Finset.univ, (‖x.ofLp i‖ ^ 2) ^ r) =
            ∑ i : Fin d, ‖x.ofLp i‖ ^ pr := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]
          congr 1
          dsimp [r]
          ring
        rw [hsum_eq, hp_norm, ← Real.rpow_natCast _ 2,
          ← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
        congr 1
        dsimp [r]
        ring
      have hg_r' : (∑ _i ∈ (Finset.univ : Finset (Fin d)), (1 : ℝ) ^ r') ^ (1 / r') =
          (d : ℝ) ^ (1 - 2 / pr) := by
        simp only [Real.one_rpow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one]
        congr 1
        dsimp [r']
        field_simp [hpr_pos.ne', (show pr - 2 ≠ 0 by linarith)]
      rw [hfg, hf_r, hg_r', mul_comm (‖x‖ ^ 2)] at hholder
      exact hholder.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))

/-- Dual-norm subgradient bound: if
$\phi : \mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,d) \to \mathbb{R}$
is $L$-Lipschitz with respect to the $\ell_g$-norm ($1/p + 1/g = 1$) and
$v \in \mathrm{hilbertSubdiff}\,\phi\,\theta$, then $\|v\|_p \le L$. -/
theorem norm_withLp_le_of_mem_hilbertSubdiff_dualLipschitz {d : ℕ} {p g : ℝ≥0∞}
    (hp : 1 ≤ p) (hg : 1 ≤ g) (hdual : p⁻¹ + g⁻¹ = 1) {L : ℝ} (hL : 0 ≤ L)
    {ϕ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLip : ∀ x y : EuclideanSpace ℝ (Fin d),
      |ϕ x - ϕ y| ≤ L * ‖(WithLp.toLp g (x.ofLp - y.ofLp) : WithLp g (Fin d → ℝ))‖)
    {θ v : EuclideanSpace ℝ (Fin d)} (hv : v ∈ hilbertSubdiff ϕ θ) :
    ‖(WithLp.toLp p v.ofLp : WithLp p (Fin d → ℝ))‖ ≤ L := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  have : Fact (1 ≤ g) := ⟨hg⟩
  have hpair : ∀ u : Fin d → ℝ,
      ∑ i : Fin d, v.ofLp i * u i ≤
        L * ‖(WithLp.toLp g u : WithLp g (Fin d → ℝ))‖ := by
    intro u
    let θ' : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (θ.ofLp + u)
    have hsub := mem_hilbertSubdiff_iff.mp hv θ'
    have hdiff : θ' - θ = WithLp.toLp 2 u := by
      ext i; simp [θ']
    have hinner : ⟪v, θ' - θ⟫_ℝ = ∑ i : Fin d, v.ofLp i * u i := by
      rw [hdiff, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [mul_comm]
    have hlip_step := hLip θ' θ
    have hdiff_g : θ'.ofLp - θ.ofLp = u := by
      ext i; simp [θ']
    rw [hdiff_g] at hlip_step
    linarith [(le_abs_self (ϕ θ' - ϕ θ)).trans hlip_step]
  by_cases hp1 : p = 1
  · subst hp1
    have hg_top : g = ⊤ := by
      rw [inv_one] at hdual
      have h0 : g⁻¹ = 0 := by
        have hsub := congrArg (fun x : ℝ≥0∞ ↦ x - 1) hdual
        rwa [ENNReal.add_sub_cancel_left ENNReal.one_ne_top, tsub_self] at hsub
      exact ENNReal.inv_eq_zero.mp h0
    subst hg_top
    let u : Fin d → ℝ := fun i ↦ if 0 ≤ v.ofLp i then 1 else -1
    have hsum_v : ∑ i : Fin d, v.ofLp i * u i =
        ‖(WithLp.toLp 1 v.ofLp : WithLp 1 (Fin d → ℝ))‖ := by
      rw [PiLp.norm_eq_of_L1]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [u]
      split_ifs with hvi
      · simp [abs_of_nonneg hvi]
      · push Not at hvi
        simp [abs_of_neg hvi]
    have hu_le : ‖(WithLp.toLp ⊤ u : WithLp ⊤ (Fin d → ℝ))‖ ≤ 1 := by
      rcases eq_or_ne d 0 with rfl | hd0
      · simp [PiLp.norm_eq_ciSup]
      · have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd0⟩⟩
        rw [PiLp.norm_eq_ciSup]
        refine ciSup_le fun i ↦ ?_
        dsimp [u]
        split_ifs <;> simp
    calc
      ‖(WithLp.toLp 1 v.ofLp : WithLp 1 (Fin d → ℝ))‖ = ∑ i : Fin d, v.ofLp i * u i := hsum_v.symm
      _ ≤ L * ‖(WithLp.toLp ⊤ u : WithLp ⊤ (Fin d → ℝ))‖ := hpair u
      _ ≤ L * 1 := mul_le_mul_of_nonneg_left hu_le hL
      _ = L := mul_one L
  · by_cases hp_top : p = ⊤
    · subst hp_top
      have hg1 : g = 1 := by
        rw [ENNReal.inv_top, zero_add] at hdual
        simpa using congrArg Inv.inv hdual
      subst hg1
      rcases eq_or_ne d 0 with rfl | hd0
      · simpa [PiLp.norm_eq_ciSup] using hL
      · have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd0⟩⟩
        rw [PiLp.norm_eq_ciSup]
        refine ciSup_le fun i₀ ↦ ?_
        let u : Fin d → ℝ := fun i ↦ if i = i₀ then (if 0 ≤ v.ofLp i₀ then 1 else -1) else 0
        have hsum_v : ∑ i : Fin d, v.ofLp i * u i = ‖v.ofLp i₀‖ := by
          simp only [u, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          split_ifs with hv0
          · simp [abs_of_nonneg hv0]
          · push Not at hv0
            simp [abs_of_neg hv0]
        have hu_norm : ‖(WithLp.toLp 1 u : WithLp 1 (Fin d → ℝ))‖ = 1 := by
          rw [PiLp.norm_eq_of_L1]
          have hterm : ∀ i : Fin d, ‖u i‖ = if i = i₀ then 1 else 0 := fun i ↦ by
            dsimp [u]
            split_ifs <;> simp
          simp [hterm]
        calc
          ‖v.ofLp i₀‖ = ∑ i : Fin d, v.ofLp i * u i := hsum_v.symm
          _ ≤ L * ‖(WithLp.toLp 1 u : WithLp 1 (Fin d → ℝ))‖ := hpair u
          _ = L := by rw [hu_norm, mul_one]
    · have hg_ne_top : g ≠ ⊤ := by
        intro hgt
        rw [hgt, ENNReal.inv_top, add_zero] at hdual
        exact hp1 (by simpa using congrArg Inv.inv hdual)
      have hg_ne_one : g ≠ 1 := by
        intro hg1'
        rw [hg1', inv_one] at hdual
        have h0 : p⁻¹ = 0 := by
          have hsub := congrArg (fun x : ℝ≥0∞ ↦ x - 1) hdual
          rwa [ENNReal.add_sub_cancel_right ENNReal.one_ne_top, tsub_self] at hsub
        exact hp_top (ENNReal.inv_eq_zero.mp h0)
      set pr : ℝ := p.toReal
      set gr : ℝ := g.toReal
      have hp_gt1 : 1 < p := lt_of_le_of_ne hp (Ne.symm hp1)
      have hpr_gt1 : 1 < pr := by
        have := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).mpr hp_gt1
        simpa [pr] using this
      have hgr_gt1 : 1 < gr := by
        have hg_gt1 : 1 < g := lt_of_le_of_ne hg (Ne.symm hg_ne_one)
        have := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hg_ne_top).mpr hg_gt1
        simpa [gr] using this
      have hrel : 1 / pr + 1 / gr = 1 := by
        have hp0 : p ≠ 0 := (zero_lt_one.trans hp_gt1).ne'
        have hg0 : g ≠ 0 := (zero_lt_one.trans_le hg).ne'
        have htr := congrArg ENNReal.toReal hdual
        rw [ENNReal.toReal_add (ENNReal.inv_ne_top.mpr hp0) (ENNReal.inv_ne_top.mpr hg0),
          ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_one] at htr
        simpa [pr, gr, one_div] using htr
      have hpr_sub : (pr - 1) * gr = pr := by
        have hpr0 : pr ≠ 0 := (zero_lt_one.trans hpr_gt1).ne'
        have hgr0 : gr ≠ 0 := (zero_lt_one.trans hgr_gt1).ne'
        field_simp [hpr0, hgr0] at hrel
        linarith
      set S : ℝ := ∑ i : Fin d, |v.ofLp i| ^ pr
      have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _
      have hv_norm : ‖(WithLp.toLp p v.ofLp : WithLp p (Fin d → ℝ))‖ = S ^ (1 / pr) :=
        PiLp.norm_eq_sum (zero_lt_one.trans hpr_gt1) _
      rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
      · rw [hv_norm, ← hS0, Real.zero_rpow (one_div_ne_zero (zero_lt_one.trans hpr_gt1).ne')]
        exact hL
      · let u : Fin d → ℝ := fun i ↦
          (if 0 ≤ v.ofLp i then 1 else -1) * |v.ofLp i| ^ (pr - 1)
        have hvu : ∑ i : Fin d, v.ofLp i * u i = S := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp [u]
          have hsign : v.ofLp i * (if 0 ≤ v.ofLp i then 1 else -1) = |v.ofLp i| := by
            split_ifs with hv0
            · simp [abs_of_nonneg hv0]
            · push Not at hv0
              simp [abs_of_neg hv0]
          calc
            v.ofLp i * ((if 0 ≤ v.ofLp i then 1 else -1) * |v.ofLp i| ^ (pr - 1))
              = (v.ofLp i * (if 0 ≤ v.ofLp i then 1 else -1)) * |v.ofLp i| ^ (pr - 1) :=
                (mul_assoc _ _ _).symm
            _ = |v.ofLp i| * |v.ofLp i| ^ (pr - 1) := by rw [hsign]
            _ = |v.ofLp i| ^ pr := by
                rcases eq_or_lt_of_le (abs_nonneg (v.ofLp i)) with ha0 | hapos
                · rw [← ha0, zero_mul, Real.zero_rpow (zero_lt_one.trans hpr_gt1).ne']
                · have hadd := Real.rpow_add hapos 1 (pr - 1)
                  rw [Real.rpow_one, add_sub_cancel] at hadd
                  exact hadd.symm
        have hu_norm : ‖(WithLp.toLp g u : WithLp g (Fin d → ℝ))‖ = S ^ (1 / gr) := by
          rw [PiLp.norm_eq_sum (zero_lt_one.trans hgr_gt1)]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have habs : ‖u i‖ = |v.ofLp i| ^ (pr - 1) := by
            change |(if 0 ≤ v.ofLp i then 1 else -1) * |v.ofLp i| ^ (pr - 1)| = _
            rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
            split_ifs <;> simp
          rw [habs, ← Real.rpow_mul (abs_nonneg _), hpr_sub]
        have hineq := hpair u
        rw [hvu, hu_norm] at hineq
        have hdiv : S / S ^ (1 / gr) = S ^ (1 / pr) := by
          have hsub := Real.rpow_sub hS_pos 1 (1 / gr)
          rw [Real.rpow_one, (show 1 - 1 / gr = 1 / pr by linarith)] at hsub
          exact hsub.symm
        have hSgr_pos : 0 < S ^ (1 / gr) := Real.rpow_pos_of_pos hS_pos _
        rw [hv_norm, ← hdiv, div_le_iff₀ hSgr_pos]
        exact hineq

/-- When `‖g‖_p ≤ C` (`0 < C`), `cldpClip C g = g` (no clipping bias). -/
lemma cldpClip_eq_self_of_norm_le {d : ℕ} {p : ℝ≥0∞} {C : ℝ} (hC : 0 < C)
    {g : WithLp p (Fin d → ℝ)} (hg : ‖g‖ ≤ C) :
    cldpClip C g = g := by
  rw [cldpClip_def, max_eq_left ((div_le_one hC).mpr hg), inv_one, one_smul]

end NormBounds

/-! ### 2. Unbiasedness and Second-Moment Bound -/

section SecondMomentBound

/-- Decoded aggregated gradient vector from a `k`-client message tuple `y : Fin k → Fin B`:
$\frac{1}{k} \sum_{u=1}^k \mathrm{decode}(y_u)$. -/
noncomputable def decodeMsgAvg {d B k : ℕ}
    (decode : Fin B → EuclideanSpace ℝ (Fin d)) (y : Fin k → Fin B) :
    EuclideanSpace ℝ (Fin d) :=
  ((k : ℝ)⁻¹) • ∑ u : Fin k, decode (y u)

/-- Unfolding formula for `decodeMsgAvg`. -/
lemma decodeMsgAvg_def {d B k : ℕ}
    (decode : Fin B → EuclideanSpace ℝ (Fin d)) (y : Fin k → Fin B) :
    decodeMsgAvg decode y = ((k : ℝ)⁻¹) • ∑ u : Fin k, decode (y u) :=
  rfl

/-- Histogram-level decoded aggregated gradient vector
$\frac{1}{k} \sum_{b=1}^B h_b \cdot \mathrm{decode}(b)$. -/
noncomputable def decodeHistogramAvg {d B k : ℕ}
    (decode : Fin B → EuclideanSpace ℝ (Fin d)) (h : histogramSet B k) :
    EuclideanSpace ℝ (Fin d) :=
  ((k : ℝ)⁻¹) • ∑ b : Fin B, (h.1 b : ℝ) • decode b

/-- Histogram aggregation equals message-tuple averaging:
`decodeHistogramAvg decode ⟨msgHistogram y, ...⟩ = decodeMsgAvg decode y`. -/
lemma decodeHistogramAvg_msgHistogram {d B k : ℕ}
    (decode : Fin B → EuclideanSpace ℝ (Fin d)) (y : Fin k → Fin B) :
    decodeHistogramAvg decode ⟨msgHistogram y, msgHistogram_mem_histogramSet y⟩ =
      decodeMsgAvg decode y := by
  unfold decodeHistogramAvg decodeMsgAvg
  congr 1
  ext j
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  have hsum : ∀ j' : Fin d,
      ∑ u : Fin k, (decode (y u)).ofLp j' =
        ∑ b : Fin B, (msgHistogram y b : ℝ) * (decode b).ofLp j' := fun j' ↦ by
    classical
    rw [← Finset.sum_fiberwise_of_maps_to (g := y) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hconst : ∀ u ∈ Finset.univ.filter (fun u : Fin k ↦ y u = b),
        (decode (y u)).ofLp j' = (decode b).ofLp j' := fun u hu ↦ by
      rw [(Finset.mem_filter.mp hu).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, msgHistogram_apply]
  exact (hsum j).symm

/-- Pushing `subsampledShuffleMech` forward along `decodeHistogramAvg` reproduces the exact
expectation over uniform $k$-subset sampling without replacement and independent $\mathcal{R}_p$
draws. -/
lemma sum_subsampledShuffleMech_decodeHistogramAvg {d B n k : ℕ} {p : ℝ≥0∞}
    (R : WithLp p (Fin d → ℝ) → Fin B → ℝ)
    (decode : Fin B → EuclideanSpace ℝ (Fin d))
    (gTil : Fin n → WithLp p (Fin d → ℝ))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∑ h : histogramSet B k,
        subsampledShuffleMech n k R gTil h * φ (decodeHistogramAvg decode h) =
      ((Nat.choose n k : ℝ)⁻¹) *
        ∑ S ∈ ((Finset.univ : Finset (Fin n)).powersetCard k).attach,
          ∑ y : Fin k → Fin B,
            (∏ u : Fin k, R (gTil (S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2 u)) (y u)) *
              φ (decodeMsgAvg decode y) := by
  classical
  have hlhs :
      ∑ h : histogramSet B k,
        subsampledShuffleMech n k R gTil h * φ (decodeHistogramAvg decode h) =
      ((Nat.choose n k : ℝ)⁻¹) *
        ∑ S ∈ ((Finset.univ : Finset (Fin n)).powersetCard k).attach,
          ∑ h : histogramSet B k,
            shuffleMech R
              (fun i : Fin k ↦ gTil (S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2 i)) h *
              φ (decodeHistogramAvg decode h) := by
    have h1 : ∀ h : histogramSet B k,
        subsampledShuffleMech n k R gTil h * φ (decodeHistogramAvg decode h) =
          ((Nat.choose n k : ℝ)⁻¹) *
            ∑ S ∈ ((Finset.univ : Finset (Fin n)).powersetCard k).attach,
              shuffleMech R
                (fun i : Fin k ↦ gTil (S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2 i)) h *
                φ (decodeHistogramAvg decode h) := fun h ↦ by
      rw [subsampledShuffleMech_def, mul_assoc, Finset.sum_mul]
    simp_rw [h1, ← Finset.mul_sum]
    congr 1
    exact Finset.sum_comm
  rw [hlhs]
  congr 1
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  simp_rw [shuffleMech_eq_prodShuffleDist, prodShuffleDist_def, Finset.sum_mul]
  let f : (Fin k → Fin B) → histogramSet B k :=
    fun y ↦ ⟨msgHistogram y, msgHistogram_mem_histogramSet y⟩
  have hpart := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin k → Fin B)))
    (t := (Finset.univ : Finset (histogramSet B k))) (g := f)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun y ↦ (∏ u : Fin k,
      R (gTil (S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2 u)) (y u)) *
        φ (decodeMsgAvg decode y))
  rw [← hpart]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  have hfib : Finset.univ.filter (fun y : Fin k → Fin B ↦ f y = h) =
      Finset.univ.filter (fun y : Fin k → Fin B ↦ msgHistogram y = h.1) := by
    ext y
    simp [f, Subtype.ext_iff]
  rw [hfib]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  have hhy : h = ⟨msgHistogram y, msgHistogram_mem_histogramSet y⟩ :=
    Subtype.ext (Finset.mem_filter.mp hy).2.symm
  rw [hhy, decodeHistogramAvg_msgHistogram]

/-- Fixed-subset conditional expectation, conditional variance, and conditional second moment of
`decodeMsgAvg` under independent $\mathcal{R}_p$ draws satisfying `IsUnbiasedBoundedVarLdp`. -/
private lemma fixed_subset_unbiased_and_second_moment {d B k : ℕ} {p : ℝ≥0∞} {a ε₀ : ℝ}
    {R : WithLp p (Fin d → ℝ) → Fin B → ℝ}
    {decode : Fin B → EuclideanSpace ℝ (Fin d)} {GpSq : ℝ → ℝ}
    (hk : 1 ≤ k) (hLdp : IsUnbiasedBoundedVarLdp p a ε₀ R decode GpSq)
    {x : Fin k → WithLp p (Fin d → ℝ)} (hx : ∀ u : Fin k, x u ∈ lpBall d p a) :
    let xBar : EuclideanSpace ℝ (Fin d) :=
      ((k : ℝ)⁻¹) • ∑ u : Fin k, (WithLp.toLp 2 (x u).ofLp : EuclideanSpace ℝ (Fin d))
    (∀ j : Fin d,
      ∑ y : Fin k → Fin B, (∏ u : Fin k, R (x u) (y u)) * (decodeMsgAvg decode y).ofLp j =
        xBar.ofLp j) ∧
    (∑ y : Fin k → Fin B, (∏ u : Fin k, R (x u) (y u)) * ‖decodeMsgAvg decode y‖ ^ 2 ≤
      ‖xBar‖ ^ 2 + GpSq a / (k : ℝ)) := by
  obtain ⟨hK, _, hunb, hvar⟩ := hLdp
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  intro xBar
  have hsum_prob : ∑ y : Fin k → Fin B, ∏ u : Fin k, R (x u) (y u) = 1 := by
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun u _ ↦ hK.sum_eq_one (x u)
  have hmarg1 : ∀ (u : Fin k) (φ : Fin B → ℝ),
      ∑ y : Fin k → Fin B, (∏ v : Fin k, R (x v) (y v)) * φ (y u) =
        ∑ b : Fin B, R (x u) b * φ b := by
    intro u φ
    classical
    let e : (Fin k → Fin B) ≃ Fin B × ({v : Fin k // v ≠ u} → Fin B) :=
      { toFun := fun y ↦ (y u, fun v ↦ y v.1)
        invFun := fun q v ↦ if hv : v = u then q.1 else q.2 ⟨v, hv⟩
        left_inv := fun y ↦ by ext v; by_cases hv : v = u <;> simp [hv]
        right_inv := fun ⟨b, rest⟩ ↦ by
          refine Prod.ext (by simp) ?_
          ext v; simp [v.2] }
    rw [Fintype.sum_equiv e _ (fun q ↦
      (R (x u) q.1 * ∏ v : {v : Fin k // v ≠ u}, R (x v.1) (q.2 v)) * φ q.1) (fun y ↦ by
        congr 1
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u)]
        congr 1
        refine Finset.prod_bij (fun (v : Fin k) (hv : v ∈ Finset.univ.erase u) ↦
            (⟨v, (Finset.mem_erase.mp hv).1⟩ : {v : Fin k // v ≠ u}))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun v _ ↦ ⟨v.1, Finset.mem_erase.mpr ⟨v.2, Finset.mem_univ _⟩, rfl⟩)
          (fun _ _ ↦ rfl))]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hrest_one : ∑ rest : {v : Fin k // v ≠ u} → Fin B,
        ∏ v : {v : Fin k // v ≠ u}, R (x v.1) (rest v) = 1 := by
      rw [← Fintype.prod_sum]
      exact Finset.prod_eq_one fun v _ ↦ hK.sum_eq_one (x v.1)
    calc
      ∑ rest : {v : Fin k // v ≠ u} → Fin B,
          (R (x u) b * ∏ v : {v : Fin k // v ≠ u}, R (x v.1) (rest v)) * φ b
        = R (x u) b * φ b *
            ∑ rest : {v : Fin k // v ≠ u} → Fin B,
              ∏ v : {v : Fin k // v ≠ u}, R (x v.1) (rest v) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun rest _ ↦ by ring
      _ = R (x u) b * φ b := by rw [hrest_one, mul_one]
  have hmarg2 : ∀ {u₁ u₂ : Fin k} (hne : u₁ ≠ u₂) (φ₁ φ₂ : Fin B → ℝ),
      ∑ y : Fin k → Fin B, (∏ v : Fin k, R (x v) (y v)) * (φ₁ (y u₁) * φ₂ (y u₂)) =
        (∑ b₁ : Fin B, R (x u₁) b₁ * φ₁ b₁) * (∑ b₂ : Fin B, R (x u₂) b₂ * φ₂ b₂) := by
    intro u₁ u₂ hne φ₁ φ₂
    classical
    let e : (Fin k → Fin B) ≃ Fin B × Fin B × ({v : Fin k // v ≠ u₁ ∧ v ≠ u₂} → Fin B) :=
      { toFun := fun y ↦ (y u₁, y u₂, fun v ↦ y v.1)
        invFun := fun q v ↦
          if hv₁ : v = u₁ then q.1 else if hv₂ : v = u₂ then q.2.1 else q.2.2 ⟨v, ⟨hv₁, hv₂⟩⟩
        left_inv := fun y ↦ by
          ext v
          by_cases hv₁ : v = u₁
          · simp [hv₁]
          · by_cases hv₂ : v = u₂
            · subst hv₂; simp [hne.symm]
            · simp [hv₁, hv₂]
        right_inv := fun ⟨b₁, b₂, rest⟩ ↦ by
          refine Prod.ext (by simp) (Prod.ext (by simp [hne.symm]) ?_)
          ext v; simp [v.2.1, v.2.2] }
    rw [Fintype.sum_equiv e _ (fun q ↦
      (R (x u₁) q.1 * R (x u₂) q.2.1 *
        ∏ v : {v : Fin k // v ≠ u₁ ∧ v ≠ u₂}, R (x v.1) (q.2.2 v)) *
        (φ₁ q.1 * φ₂ q.2.1)) (fun y ↦ by
        congr 1
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u₁),
          ← Finset.mul_prod_erase (Finset.univ.erase u₁) _
            (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ u₂⟩), ← mul_assoc]
        congr 1
        refine Finset.prod_bij
          (fun (v : Fin k) (hv : v ∈ (Finset.univ.erase u₁).erase u₂) ↦
            (⟨v, ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1,
              (Finset.mem_erase.mp hv).1⟩⟩ : {v : Fin k // v ≠ u₁ ∧ v ≠ u₂}))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun v _ ↦ ⟨v.1, Finset.mem_erase.mpr ⟨v.2.2,
            Finset.mem_erase.mpr ⟨v.2.1, Finset.mem_univ _⟩⟩, rfl⟩)
          (fun _ _ ↦ rfl))]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have hrest_one : ∑ rest : {v : Fin k // v ≠ u₁ ∧ v ≠ u₂} → Fin B,
        ∏ v : {v : Fin k // v ≠ u₁ ∧ v ≠ u₂}, R (x v.1) (rest v) = 1 := by
      rw [← Fintype.prod_sum]
      exact Finset.prod_eq_one fun v _ ↦ hK.sum_eq_one (x v.1)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b₂ _ ↦ ?_
    calc
      ∑ rest : {v : Fin k // v ≠ u₁ ∧ v ≠ u₂} → Fin B,
          (R (x u₁) b₁ * R (x u₂) b₂ *
            ∏ v : {v : Fin k // v ≠ u₁ ∧ v ≠ u₂}, R (x v.1) (rest v)) * (φ₁ b₁ * φ₂ b₂)
        = (R (x u₁) b₁ * φ₁ b₁) * (R (x u₂) b₂ * φ₂ b₂) *
            ∑ rest : {v : Fin k // v ≠ u₁ ∧ v ≠ u₂} → Fin B,
              ∏ v : {v : Fin k // v ≠ u₁ ∧ v ≠ u₂}, R (x v.1) (rest v) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun rest _ ↦ by ring
      _ = (R (x u₁) b₁ * φ₁ b₁) * (R (x u₂) b₂ * φ₂ b₂) := by rw [hrest_one, mul_one]
  have hmean : ∀ j : Fin d,
      ∑ y : Fin k → Fin B, (∏ u : Fin k, R (x u) (y u)) * (decodeMsgAvg decode y).ofLp j =
        xBar.ofLp j := by
    intro j
    have hexp :
        ∑ y : Fin k → Fin B, (∏ u : Fin k, R (x u) (y u)) * (decodeMsgAvg decode y).ofLp j =
          ((k : ℝ)⁻¹) * ∑ y : Fin k → Fin B,
            ∑ u : Fin k, (∏ v : Fin k, R (x v) (y v)) * (decode (y u)).ofLp j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      unfold decodeMsgAvg
      simp only [WithLp.ofLp_smul, WithLp.ofLp_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [← mul_assoc, mul_comm (∏ u : Fin k, R (x u) (y u)), mul_assoc, Finset.mul_sum]
    rw [hexp, Finset.sum_comm]
    have hu_eq : ∀ u : Fin k,
        ∑ y : Fin k → Fin B, (∏ v : Fin k, R (x v) (y v)) * (decode (y u)).ofLp j =
          (x u).ofLp j := fun u ↦ by
      rw [hmarg1 u (fun b ↦ (decode b).ofLp j)]
      exact hunb (x u) (hx u) j
    simp_rw [hu_eq]
    simp [xBar, WithLp.ofLp_sum]
  refine ⟨hmean, ?_⟩
  -- Decompose squared norm via `‖decodeMsgAvg y‖^2 = ‖xBar‖^2 + 2⟪..., xBar⟫ + ‖... - xBar‖^2`.
  have hpyth :
      ∑ y : Fin k → Fin B, (∏ u : Fin k, R (x u) (y u)) * ‖decodeMsgAvg decode y‖ ^ 2 =
        ‖xBar‖ ^ 2 +
          ∑ y : Fin k → Fin B,
            (∏ u : Fin k, R (x u) (y u)) * ‖decodeMsgAvg decode y - xBar‖ ^ 2 := by
    have hpt : ∀ y : Fin k → Fin B,
        ‖decodeMsgAvg decode y‖ ^ 2 =
          ‖xBar‖ ^ 2 + 2 * ⟪decodeMsgAvg decode y - xBar, xBar⟫_ℝ +
            ‖decodeMsgAvg decode y - xBar‖ ^ 2 := fun y ↦ by
      have h1 : decodeMsgAvg decode y = (decodeMsgAvg decode y - xBar) + xBar := by abel
      conv_lhs => rw [h1, norm_add_sq_real]
      ring
    simp_rw [hpt, mul_add, Finset.sum_add_distrib]
    have hconst : ∑ y : Fin k → Fin B, (∏ u : Fin k, R (x u) (y u)) * ‖xBar‖ ^ 2 = ‖xBar‖ ^ 2 := by
      rw [← Finset.sum_mul, hsum_prob, one_mul]
    have hlin :
        ∑ y : Fin k → Fin B,
          (∏ u : Fin k, R (x u) (y u)) * (2 * ⟪decodeMsgAvg decode y - xBar, xBar⟫_ℝ) = 0 := by
      have hcoord : ∀ y : Fin k → Fin B,
          (∏ u : Fin k, R (x u) (y u)) * (2 * ⟪decodeMsgAvg decode y - xBar, xBar⟫_ℝ) =
            2 * ∑ j : Fin d, xBar.ofLp j *
              ((∏ u : Fin k, R (x u) (y u)) * (decodeMsgAvg decode y).ofLp j -
                (∏ u : Fin k, R (x u) (y u)) * xBar.ofLp j) := fun y ↦ by
        rw [PiLp.inner_apply, ← mul_assoc, mul_comm (∏ u : Fin k, R (x u) (y u)) 2, mul_assoc,
          Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [WithLp.ofLp_sub, Pi.sub_apply, RCLike.inner_apply, conj_trivial]
        ring
      simp_rw [hcoord, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      have hzero : ∀ j : Fin d,
          ∑ y : Fin k → Fin B,
            xBar.ofLp j * ((∏ u : Fin k, R (x u) (y u)) * (decodeMsgAvg decode y).ofLp j -
              (∏ u : Fin k, R (x u) (y u)) * xBar.ofLp j) = 0 := fun j ↦ by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, hmean j, ← Finset.sum_mul, hsum_prob,
          one_mul, sub_self, mul_zero]
      simp [hzero]
    rw [hconst, hlin, add_zero]
  rw [hpyth]
  refine add_le_add_right ?_ _
  -- Bound conditional variance `∑ y, (∏ R) * ‖decodeMsgAvg y - xBar‖^2 ≤ GpSq a / k`.
  let δ : Fin k → Fin B → EuclideanSpace ℝ (Fin d) :=
    fun u b ↦ decode b - (WithLp.toLp 2 (x u).ofLp : EuclideanSpace ℝ (Fin d))
  have hdiff_eq : ∀ y : Fin k → Fin B,
      decodeMsgAvg decode y - xBar = ((k : ℝ)⁻¹) • ∑ u : Fin k, δ u (y u) := fun y ↦ by
    ext j
    simp [decodeMsgAvg, xBar, δ, Finset.sum_sub_distrib, smul_sub]
  have hnorm_sq : ∀ y : Fin k → Fin B,
      ‖decodeMsgAvg decode y - xBar‖ ^ 2 =
        ((k : ℝ) ^ 2)⁻¹ *
          ((∑ u : Fin k, ‖δ u (y u)‖ ^ 2) +
            ∑ u₁ : Fin k, ∑ u₂ ∈ Finset.univ.erase u₁,
              ⟪δ u₁ (y u₁), δ u₂ (y u₂)⟫_ℝ) := fun y ↦ by
    rw [hdiff_eq y, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hk_pos.le), mul_pow, inv_pow]
    congr 1
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp_rw [inner_sum]
    have hsplit : ∀ u₁ : Fin k,
        ∑ u₂ : Fin k, ⟪δ u₁ (y u₁), δ u₂ (y u₂)⟫_ℝ =
          ‖δ u₁ (y u₁)‖ ^ 2 +
            ∑ u₂ ∈ Finset.univ.erase u₁, ⟪δ u₁ (y u₁), δ u₂ (y u₂)⟫_ℝ := fun u₁ ↦ by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u₁),
        real_inner_self_eq_norm_sq]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib]
  simp_rw [hnorm_sq]
  have hcross_zero :
      ∑ y : Fin k → Fin B,
        (∏ v : Fin k, R (x v) (y v)) *
          (∑ u₁ : Fin k, ∑ u₂ ∈ Finset.univ.erase u₁, ⟪δ u₁ (y u₁), δ u₂ (y u₂)⟫_ℝ) = 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun u₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun u₂ hu₂ ↦ ?_
    have hne : u₁ ≠ u₂ := (Finset.mem_erase.mp hu₂).1.symm
    have hinner_coord : ∀ y : Fin k → Fin B,
        ⟪δ u₁ (y u₁), δ u₂ (y u₂)⟫_ℝ =
          ∑ j : Fin d, (δ u₁ (y u₁)).ofLp j * (δ u₂ (y u₂)).ofLp j := fun y ↦ by
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    simp_rw [hinner_coord, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [hmarg2 hne (fun b ↦ (δ u₁ b).ofLp j) (fun b ↦ (δ u₂ b).ofLp j)]
    have hz1 : ∑ b₁ : Fin B, R (x u₁) b₁ * (δ u₁ b₁).ofLp j = 0 := by
      have hterm : ∀ b₁ : Fin B,
          R (x u₁) b₁ * (δ u₁ b₁).ofLp j =
            R (x u₁) b₁ * (decode b₁).ofLp j - R (x u₁) b₁ * (x u₁).ofLp j := fun b₁ ↦ by
        change R (x u₁) b₁ * ((decode b₁).ofLp j - (x u₁).ofLp j) = _
        exact mul_sub _ _ _
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hK.sum_eq_one (x u₁), one_mul,
        hunb (x u₁) (hx u₁) j, sub_self]
    rw [hz1, zero_mul]
  have hdiag_le :
      ∑ y : Fin k → Fin B,
        (∏ v : Fin k, R (x v) (y v)) * (∑ u : Fin k, ‖δ u (y u)‖ ^ 2) ≤
      (k : ℝ) * GpSq a := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      ∑ u : Fin k, ∑ y : Fin k → Fin B, (∏ v : Fin k, R (x v) (y v)) * ‖δ u (y u)‖ ^ 2
        = ∑ u : Fin k, ∑ b : Fin B, R (x u) b * ‖δ u b‖ ^ 2 :=
          Finset.sum_congr rfl fun u _ ↦ hmarg1 u (fun b ↦ ‖δ u b‖ ^ 2)
      _ ≤ ∑ _u : Fin k, GpSq a := Finset.sum_le_sum fun u _ ↦ hvar (x u) (hx u)
      _ = (k : ℝ) * GpSq a := by simp
  have hlhs_rew :
      (∑ y : Fin k → Fin B,
        (∏ u : Fin k, R (x u) (y u)) *
          (((k : ℝ) ^ 2)⁻¹ *
            ((∑ u : Fin k, ‖δ u (y u)‖ ^ 2) +
              ∑ u₁ : Fin k, ∑ u₂ ∈ Finset.univ.erase u₁,
                ⟪δ u₁ (y u₁), δ u₂ (y u₂)⟫_ℝ))) =
      ((k : ℝ) ^ 2)⁻¹ *
        ((∑ y : Fin k → Fin B, (∏ u : Fin k, R (x u) (y u)) * (∑ u : Fin k, ‖δ u (y u)‖ ^ 2)) +
          ∑ y : Fin k → Fin B, (∏ u : Fin k, R (x u) (y u)) *
            (∑ u₁ : Fin k, ∑ u₂ ∈ Finset.univ.erase u₁, ⟪δ u₁ (y u₁), δ u₂ (y u₂)⟫_ℝ)) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ by ring
  rw [hlhs_rew, hcross_zero, add_zero]
  calc
    ((k : ℝ) ^ 2)⁻¹ *
        ∑ y : Fin k → Fin B, (∏ u : Fin k, R (x u) (y u)) * ∑ u : Fin k, ‖δ u (y u)‖ ^ 2
      ≤ ((k : ℝ) ^ 2)⁻¹ * ((k : ℝ) * GpSq a) :=
        mul_le_mul_of_nonneg_left hdiag_le (inv_nonneg.mpr (sq_nonneg _))
    _ = GpSq a / (k : ℝ) := by field_simp [hk_pos.ne']

/-- Exact unbiasedness of the subsampled shuffled gradient estimator: for $1 \le k \le n$ and
client vectors $g_1, \dots, g_n \in \mathcal{B}_p^d(L)$, the expectation of
`decodeHistogramAvg decode` under `subsampledShuffleMech n k R g` equals the exact empirical mean
$\frac{1}{n} \sum_{i=1}^n g_i$. -/
theorem subsampledShuffle_decode_unbiased {d B n k : ℕ} {p : ℝ≥0∞} {L ε₀ : ℝ}
    {R : WithLp p (Fin d → ℝ) → Fin B → ℝ}
    {decode : Fin B → EuclideanSpace ℝ (Fin d)} {GpSq : ℝ → ℝ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (hLdp : IsUnbiasedBoundedVarLdp p L ε₀ R decode GpSq)
    {g : Fin n → WithLp p (Fin d → ℝ)} (hg : ∀ i : Fin n, g i ∈ lpBall d p L)
    (j : Fin d) :
    ∑ h : histogramSet B k,
        subsampledShuffleMech n k R g h * (decodeHistogramAvg decode h).ofLp j =
      ((n : ℝ)⁻¹) * ∑ i : Fin n, (g i).ofLp j := by
  classical
  rw [sum_subsampledShuffleMech_decodeHistogramAvg R decode g (fun v ↦ v.ofLp j)]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (hk.trans hkn)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hS_mean : ∀ S ∈ ((Finset.univ : Finset (Fin n)).powersetCard k).attach,
      ∑ y : Fin k → Fin B,
        (∏ u : Fin k, R (g (S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2 u)) (y u)) *
          (decodeMsgAvg decode y).ofLp j =
      ((k : ℝ)⁻¹) * ∑ i ∈ S.1, (g i).ofLp j := by
    intro S _
    have h1 := (fixed_subset_unbiased_and_second_moment hk hLdp
      (x := fun u : Fin k ↦ g (S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2 u))
      (fun u ↦ hg _)).1 j
    rw [h1]
    simp only [WithLp.ofLp_smul, WithLp.ofLp_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    congr 1
    let emb := S.1.orderIsoOfFin (Finset.mem_powersetCard.mp S.2).2
    calc
      ∑ u : Fin k, (g (emb u).1).ofLp j
        = ∑ x : S.1, (g x.1).ofLp j := Fintype.sum_equiv emb _ _ fun _ ↦ rfl
      _ = ∑ i ∈ S.1, (g i).ofLp j := Finset.sum_coe_sort S.1 (fun i ↦ (g i).ofLp j)
  rw [Finset.sum_congr rfl hS_mean, ← Finset.mul_sum]
  have hswap :
      ∑ S ∈ ((Finset.univ : Finset (Fin n)).powersetCard k).attach, ∑ i ∈ S.1, (g i).ofLp j =
        (Nat.choose (n - 1) (k - 1) : ℝ) * ∑ i : Fin n, (g i).ofLp j := by
    rw [Finset.sum_attach ((Finset.univ : Finset (Fin n)).powersetCard k)
      (fun S ↦ ∑ i ∈ S, (g i).ofLp j)]
    have h1 :
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∑ i ∈ S, (g i).ofLp j =
          ∑ i : Fin n,
            ∑ S ∈ ((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun S ↦ i ∈ S),
              (g i).ofLp j := by
      calc
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∑ i ∈ S, (g i).ofLp j
          = ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
              ∑ i : Fin n, if i ∈ S then (g i).ofLp j else 0 :=
            Finset.sum_congr rfl fun S _ ↦ by simp
        _ = ∑ i : Fin n,
              ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
                if i ∈ S then (g i).ofLp j else 0 := Finset.sum_comm
        _ = ∑ i : Fin n,
              ∑ S ∈ ((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun S ↦ i ∈ S),
                (g i).ofLp j :=
            Finset.sum_congr rfl fun i _ ↦ (Finset.sum_filter _ _).symm
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    congr 1
    have himg :
        ((Finset.univ.erase i : Finset (Fin n)).powersetCard (k - 1)).image (insert i) =
          ((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun S ↦ i ∈ S) := by
      ext S
      simp only [Finset.mem_image, Finset.mem_powersetCard, Finset.subset_erase, Finset.mem_filter]
      constructor
      · rintro ⟨T, ⟨⟨_, hni⟩, hTcard⟩, rfl⟩
        exact ⟨⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hni, hTcard]; omega⟩,
          Finset.mem_insert_self _ _⟩
      · rintro ⟨⟨_, hScard⟩, hiS⟩
        refine ⟨S.erase i, ⟨⟨Finset.subset_univ _, Finset.notMem_erase _ _⟩, ?_⟩,
          Finset.insert_erase hiS⟩
        rw [Finset.card_erase_of_mem hiS, hScard]
    rw [← himg, Finset.card_image_of_injOn, Finset.card_powersetCard,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    intro T₁ hT₁ T₂ hT₂ heq
    have h1' : (insert i T₁).erase i = T₁ :=
      Finset.erase_insert (Finset.subset_erase.mp (Finset.mem_powersetCard.mp hT₁).1).2
    have h2' : (insert i T₂).erase i = T₂ :=
      Finset.erase_insert (Finset.subset_erase.mp (Finset.mem_powersetCard.mp hT₂).1).2
    rw [← h1', ← h2', heq]
  rw [hswap]
  have hch_nat : n * Nat.choose (n - 1) (k - 1) = Nat.choose n k * k := by
    have h := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
    rwa [Nat.sub_add_cancel (hk.trans hkn), Nat.sub_add_cancel hk] at h
  have hch_real : (n : ℝ) * (Nat.choose (n - 1) (k - 1) : ℝ) =
      (Nat.choose n k : ℝ) * (k : ℝ) := by exact_mod_cast hch_nat
  have hch_ne : (Nat.choose n k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'
  field_simp [hch_ne, hk_pos.ne', hn_pos.ne']
  calc
    ((Nat.choose (n - 1) (k - 1) : ℝ) * ∑ i : Fin n, (g i).ofLp j) * (n : ℝ)
      = ((n : ℝ) * (Nat.choose (n - 1) (k - 1) : ℝ)) * ∑ i : Fin n, (g i).ofLp j := by ring
    _ = (Nat.choose n k : ℝ) * (k : ℝ) * ∑ i : Fin n, (g i).ofLp j := by rw [hch_real]

/-- Second-moment bound for the subsampled shuffled gradient estimator: for $1 \le k \le n$,
$1 \le p \le \infty$, $L \ge 0$, any $\varepsilon_0$-LDP unbiased bounded-variance local randomizer
$\mathcal{R}_p$ with variance bound $G_p^2(L)$, and any client gradient vectors
$g_1, \dots, g_n \in \mathcal{B}_p^d(L)$, the decoded subsampled shuffled gradient
$\overline{\mathbf{g}}_t = \mathrm{decodeHistogramAvg}\,\mathrm{decode}\,h$ satisfies
$$\mathbb{E}\|\overline{\mathbf{g}}_t\|_2^2 \le
\max\{d^{1 - 2/p}, 1\} L^2 + \frac{G_p^2(L)}{\gamma n}, \qquad \gamma = \frac{k}{n}.$$ -/
theorem subsampledShuffle_decode_second_moment_le {d B n k : ℕ} {p : ℝ≥0∞} {L ε₀ : ℝ}
    {R : WithLp p (Fin d → ℝ) → Fin B → ℝ}
    {decode : Fin B → EuclideanSpace ℝ (Fin d)} {GpSq : ℝ → ℝ}
    (hp : 1 ≤ p) (hk : 1 ≤ k) (hkn : k ≤ n) (hL : 0 ≤ L)
    (hLdp : IsUnbiasedBoundedVarLdp p L ε₀ R decode GpSq)
    {g : Fin n → WithLp p (Fin d → ℝ)} (hg : ∀ i : Fin n, g i ∈ lpBall d p L) :
    let γ : ℝ := (k : ℝ) / (n : ℝ)
    ∑ h : histogramSet B k,
        subsampledShuffleMech n k R g h * ‖decodeHistogramAvg decode h‖ ^ 2 ≤
      lpToL2Factor d p * L ^ 2 + GpSq L / (γ * (n : ℝ)) := by
  classical
  have : Fact (1 ≤ p) := ⟨hp⟩
  intro γ
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (hk.trans hkn)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hγn : γ * (n : ℝ) = (k : ℝ) := div_mul_cancel₀ _ hn_pos.ne'
  rw [hγn, sum_subsampledShuffleMech_decodeHistogramAvg R decode g (fun v ↦ ‖v‖ ^ 2)]
  have hch_pos : (0 : ℝ) < (Nat.choose n k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkn)
  -- For every size-`k` subset `S`, bound `‖((k:ℝ)⁻¹) • ∑_{i ∈ S} g_i‖₂^2 ≤ lpToL2Factor d p * L^2`
  -- by the triangle inequality and `norm_euclidean_sq_le_withLp_sq`.
  have hS_bound : ∀ S ∈ ((Finset.univ : Finset (Fin n)).powersetCard k).attach,
      ∑ y : Fin k → Fin B,
        (∏ u : Fin k, R (g (S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2 u)) (y u)) *
          ‖decodeMsgAvg decode y‖ ^ 2 ≤
        lpToL2Factor d p * L ^ 2 + GpSq L / (k : ℝ) := by
    intro S _
    set x : Fin k → WithLp p (Fin d → ℝ) :=
      fun u ↦ g (S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2 u)
    have hx : ∀ u : Fin k, x u ∈ lpBall d p L := fun u ↦ hg _
    have hstep := (fixed_subset_unbiased_and_second_moment hk hLdp hx).2
    refine hstep.trans (add_le_add_left ?_ _)
    have hnorm_each : ∀ u : Fin k,
        ‖(WithLp.toLp 2 (x u).ofLp : EuclideanSpace ℝ (Fin d))‖ ≤
          Real.sqrt (lpToL2Factor d p) * L := fun u ↦ by
      have hsq : ‖(WithLp.toLp 2 (x u).ofLp : EuclideanSpace ℝ (Fin d))‖ ^ 2 ≤
          (Real.sqrt (lpToL2Factor d p) * L) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (lpToL2Factor_pos d p).le]
        have h1 := norm_euclidean_sq_le_withLp_sq hp (x u)
        have h2 : ‖x u‖ ^ 2 ≤ L ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg (x u), hL]) (mem_lpBall_iff.mp (hx u))
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (lpToL2Factor_pos d p).le)
      have habs := abs_le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) hL)
      rwa [abs_of_nonneg (norm_nonneg _)] at habs
    have hbar_norm :
        ‖((k : ℝ)⁻¹) • ∑ u : Fin k, (WithLp.toLp 2 (x u).ofLp : EuclideanSpace ℝ (Fin d))‖ ≤
          Real.sqrt (lpToL2Factor d p) * L := by
      calc
        ‖((k : ℝ)⁻¹) • ∑ u : Fin k, (WithLp.toLp 2 (x u).ofLp : EuclideanSpace ℝ (Fin d))‖
          = ((k : ℝ)⁻¹) *
              ‖∑ u : Fin k, (WithLp.toLp 2 (x u).ofLp : EuclideanSpace ℝ (Fin d))‖ := by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hk_pos.le)]
        _ ≤ ((k : ℝ)⁻¹) *
              ∑ u : Fin k, ‖(WithLp.toLp 2 (x u).ofLp : EuclideanSpace ℝ (Fin d))‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hk_pos.le)
        _ ≤ ((k : ℝ)⁻¹) * ∑ _u : Fin k, (Real.sqrt (lpToL2Factor d p) * L) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ ↦ hnorm_each u)
              (inv_nonneg.mpr hk_pos.le)
        _ = Real.sqrt (lpToL2Factor d p) * L := by
            simp [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hk_pos.ne']
    have hsq := sq_le_sq'
      (by linarith [norm_nonneg (((k : ℝ)⁻¹) •
        ∑ u : Fin k, (WithLp.toLp 2 (x u).ofLp : EuclideanSpace ℝ (Fin d))),
        mul_nonneg (Real.sqrt_nonneg (lpToL2Factor d p)) hL]) hbar_norm
    rwa [mul_pow, Real.sq_sqrt (lpToL2Factor_pos d p).le] at hsq
  calc
    ((Nat.choose n k : ℝ)⁻¹) *
        ∑ S ∈ ((Finset.univ : Finset (Fin n)).powersetCard k).attach,
          ∑ y : Fin k → Fin B,
            (∏ u : Fin k, R (g (S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2 u)) (y u)) *
              ‖decodeMsgAvg decode y‖ ^ 2
      ≤ ((Nat.choose n k : ℝ)⁻¹) *
          ∑ _S ∈ ((Finset.univ : Finset (Fin n)).powersetCard k).attach,
            (lpToL2Factor d p * L ^ 2 + GpSq L / (k : ℝ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hS_bound) (inv_nonneg.mpr hch_pos.le)
    _ = lpToL2Factor d p * L ^ 2 + GpSq L / (k : ℝ) := by
        rw [Finset.sum_const, Finset.card_attach, Finset.card_powersetCard,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hch_pos.ne']

end SecondMomentBound


end Papers.arxiv_2107_08763
