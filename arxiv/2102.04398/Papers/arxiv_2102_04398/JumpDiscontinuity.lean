module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Sathish Kumar, Prashant Kumar, P.
   Devaraj, "Approximation of discontinuous functions by Kantorovich exponential sampling
   series", arXiv:2102.04398 (v1), https://arxiv.org/abs/2102.04398. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_04398.Defs

import Mathlib.Analysis.Fourier.AddCircle

/-!
# Kantorovich Exponential Sampling Series at Jump Discontinuities

This module formalizes the representation formula and asymptotic convergence theory of the
Kantorovich exponential sampling series $(I_w^\chi f)(t)$ at jump discontinuities of bounded
Lebesgue-measurable signals $f : \mathbb{R}^+ \to \mathbb{R}$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2102_04398.rightLim`, `Papers.arxiv_2102_04398.leftLim`,
  `Papers.arxiv_2102_04398.HasOneSidedLimitsAt`,
  `Papers.arxiv_2102_04398.HasNonRemovableJumpAt`,
  `Papers.arxiv_2102_04398.HasRemovableJumpAt`: one-sided limits $f(t+0)$ and $f(t-0)$ and
  predicates for non-removable and removable jump discontinuities.
* `Papers.arxiv_2102_04398.jumpRemainder`,
  `Papers.arxiv_2102_04398.tendsto_kantorovichExpSeries_jumpRemainder`: the auxiliary signal
  $h_t$ removing the jump at $t$, together with boundedness, measurability, continuity at $t$,
  and $(I_w^\chi h_t)(t) \to 0$ as $w \to \infty$.
* `Papers.arxiv_2102_04398.psiPlus`, `Papers.arxiv_2102_04398.psiMinus`: the one-sided
  exponential kernel sums $\psi_\chi^+(u) = \sum_{k < \log u} \chi(u e^{-k})$ and
  $\psi_\chi^-(u) = \sum_{k > \log u} \chi(u e^{-k})$, their multiplicative $e$-recurrence, and
  partition-of-unity identities.
* `Papers.arxiv_2102_04398.kantorovichExpSeries_eq_of_not_int`,
  `Papers.arxiv_2102_04398.kantorovichExpSeries_eq_of_int`: exact decomposition of
  $(I_w^\chi f)(t)$ in terms of $(I_w^\chi h_t)(t)$, $f(t-0)$, $f(t+0)$, and $\psi_\chi^-(t^w)$
  when $w \log t \notin \mathbb{Z}$ and when $w \log t \in \mathbb{Z}$.
* `Papers.arxiv_2102_04398.intLogFilter`, `Papers.arxiv_2102_04398.nonIntLogFilter`,
  `Papers.arxiv_2102_04398.tendsto_intLogFilter_iff_psiMinus_one_eq`,
  `Papers.arxiv_2102_04398.tendsto_nonIntLogFilter_iff_psiMinus_eq`,
  `Papers.arxiv_2102_04398.not_exists_tendsto_kantorovichExpSeries_nonIntLogFilter`,
  `Papers.arxiv_2102_04398.not_exists_tendsto_kantorovichExpSeries_atTop`: convergence
  characterizations along $w \log t \in \mathbb{Z}$ and $w \log t \notin \mathbb{Z}$, and
  divergence when $\chi$ does not vanish identically on $(1, e)$.
* `Papers.arxiv_2102_04398.tendsto_kantorovichExpSeries_of_psiMinus_eq_const`,
  `Papers.arxiv_2102_04398.tendsto_atTop_iff_psiMinus_eq_on_Ico`,
  `Papers.arxiv_2102_04398.psiMinus_eq_on_Ico_iff_integral_Ioo_eq`,
  `Papers.arxiv_2102_04398.integral_Ioo_eq_iff_integral_Ioi_eq`,
  `Papers.arxiv_2102_04398.tendsto_kantorovichExpSeries_of_removableJump`: full $w \to \infty$
  jump-convergence equivalences, truncated Mellin–Fourier characterizations on $(0, 1)$ and
  $(1, \infty)$, and convergence at removable jump discontinuities.

## Source correspondence

* Section 2 (`Kantorovich_Sampling.tex`, lines 96–163):
  one-sided limits $f(t\pm 0)$, recurrent sums $\psi_\chi^\pm$, remainder $h_t$, and the
  representation lemma ``.
* Section 2 (`Kantorovich_Sampling.tex`, lines 174–380):
  jump-convergence characterizations ``, ``, ``, ``, and
  the removable-discontinuity remark (lines 375–380).

## Formalization Notes

* In `arXiv:2102.04398v1`, Section 2 (``, lines 220–230, and ``, lines
  257–259), at the degenerate point $t = 1$ one has $\log 1 = 0$, so $w \log 1 = 0 \in \mathbb{Z}$
  for every $w \in \mathbb{R}$. Consequently $\{w \in \mathbb{R} : w \log 1 \notin \mathbb{Z}\}$
  is empty (`nonIntLogFilter 1 = ⊥`), making condition (i) of `` vacuously true at
  $t = 1$ regardless of $\alpha$, while $(I_w^\chi f)(1)$ converges as $w \to \infty$ by
  `` even when $\chi$ is nonzero on $(1, e)$. Adding `ht1 : t ≠ 1` ensures
  `(nonIntLogFilter t).NeBot` and makes both `` and `` sharp, while ``
  and the sufficiency direction of `` hold for every $t > 0$ including $t = 1$.
-/

public section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace Papers.arxiv_2102_04398

/-! ### One-sided limits, jump discontinuities, and the remainder signal $h_t$ -/

/-- The right-hand limit $f(t+0) = \lim_{x \to t^+} f(x)$ at $t \in \mathbb{R}$. -/
noncomputable def rightLim (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  limUnder (𝓝[>] t) f

/-- Unfolding lemma for `rightLim`. -/
theorem rightLim_def (f : ℝ → ℝ) (t : ℝ) :
    rightLim f t = limUnder (𝓝[>] t) f := by rfl

/-- The left-hand limit $f(t-0) = \lim_{x \to t^-} f(x)$ at $t \in \mathbb{R}$. -/
noncomputable def leftLim (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  limUnder (𝓝[<] t) f

/-- Unfolding lemma for `leftLim`. -/
theorem leftLim_def (f : ℝ → ℝ) (t : ℝ) :
    leftLim f t = limUnder (𝓝[<] t) f := by rfl

/-- If $f(x) \to l$ as $x \to t^-$, then `leftLim f t = l`. -/
theorem leftLim_eq_of_tendsto {f : ℝ → ℝ} {t l : ℝ} (h : Tendsto f (𝓝[<] t) (𝓝 l)) :
    leftLim f t = l := by
  have : (𝓝[<] t).NeBot := nhdsLT_neBot t
  exact h.limUnder_eq

/-- If $f(x) \to r$ as $x \to t^+$, then `rightLim f t = r`. -/
theorem rightLim_eq_of_tendsto {f : ℝ → ℝ} {t r : ℝ} (h : Tendsto f (𝓝[>] t) (𝓝 r)) :
    rightLim f t = r := by
  have : (𝓝[>] t).NeBot := nhdsGT_neBot t
  exact h.limUnder_eq

/-- Existence of finite left-hand and right-hand limits of $f$ at $t \in \mathbb{R}$. -/
def HasOneSidedLimitsAt (f : ℝ → ℝ) (t : ℝ) : Prop :=
  (∃ l : ℝ, Tendsto f (𝓝[<] t) (𝓝 l)) ∧ (∃ r : ℝ, Tendsto f (𝓝[>] t) (𝓝 r))

/-- Unfolding lemma for `HasOneSidedLimitsAt`. -/
theorem hasOneSidedLimitsAt_def (f : ℝ → ℝ) (t : ℝ) :
    HasOneSidedLimitsAt f t =
      ((∃ l : ℝ, Tendsto f (𝓝[<] t) (𝓝 l)) ∧ (∃ r : ℝ, Tendsto f (𝓝[>] t) (𝓝 r))) := by rfl

/-- Equivalence unfolding for `HasOneSidedLimitsAt`. -/
theorem hasOneSidedLimitsAt_iff {f : ℝ → ℝ} {t : ℝ} :
    HasOneSidedLimitsAt f t ↔
      (∃ l : ℝ, Tendsto f (𝓝[<] t) (𝓝 l)) ∧ (∃ r : ℝ, Tendsto f (𝓝[>] t) (𝓝 r)) := Iff.rfl

/-- If `HasOneSidedLimitsAt f t` holds, then $f(x) \to \mathrm{leftLim}(f, t)$ as $x \to t^-$. -/
theorem HasOneSidedLimitsAt.tendsto_left {f : ℝ → ℝ} {t : ℝ} (h : HasOneSidedLimitsAt f t) :
    Tendsto f (𝓝[<] t) (𝓝 (leftLim f t)) :=
  tendsto_nhds_limUnder h.1

/-- If `HasOneSidedLimitsAt f t` holds, then $f(x) \to \mathrm{rightLim}(f, t)$ as $x \to t^+$. -/
theorem HasOneSidedLimitsAt.tendsto_right {f : ℝ → ℝ} {t : ℝ} (h : HasOneSidedLimitsAt f t) :
    Tendsto f (𝓝[>] t) (𝓝 (rightLim f t)) :=
  tendsto_nhds_limUnder h.2

/-- A signal $f$ has a non-removable jump discontinuity at $t$ if both finite one-sided limits
exist and $f(t+0) \ne f(t-0)$. -/
def HasNonRemovableJumpAt (f : ℝ → ℝ) (t : ℝ) : Prop :=
  HasOneSidedLimitsAt f t ∧ rightLim f t ≠ leftLim f t

/-- Unfolding lemma for `HasNonRemovableJumpAt`. -/
theorem hasNonRemovableJumpAt_def (f : ℝ → ℝ) (t : ℝ) :
    HasNonRemovableJumpAt f t = (HasOneSidedLimitsAt f t ∧ rightLim f t ≠ leftLim f t) := by rfl

/-- Equivalence unfolding for `HasNonRemovableJumpAt`. -/
theorem hasNonRemovableJumpAt_iff {f : ℝ → ℝ} {t : ℝ} :
    HasNonRemovableJumpAt f t ↔ HasOneSidedLimitsAt f t ∧ rightLim f t ≠ leftLim f t := Iff.rfl

/-- A signal $f$ has a removable jump discontinuity at $t$ with common one-sided limit $\ell$ if
both left-hand and right-hand limits at $t$ equal $\ell$. -/
def HasRemovableJumpAt (f : ℝ → ℝ) (t ℓ : ℝ) : Prop :=
  Tendsto f (𝓝[<] t) (𝓝 ℓ) ∧ Tendsto f (𝓝[>] t) (𝓝 ℓ)

/-- Unfolding lemma for `HasRemovableJumpAt`. -/
theorem hasRemovableJumpAt_def (f : ℝ → ℝ) (t ℓ : ℝ) :
    HasRemovableJumpAt f t ℓ = (Tendsto f (𝓝[<] t) (𝓝 ℓ) ∧ Tendsto f (𝓝[>] t) (𝓝 ℓ)) := by rfl

/-- Equivalence unfolding for `HasRemovableJumpAt`. -/
theorem hasRemovableJumpAt_iff {f : ℝ → ℝ} {t ℓ : ℝ} :
    HasRemovableJumpAt f t ℓ ↔ Tendsto f (𝓝[<] t) (𝓝 ℓ) ∧ Tendsto f (𝓝[>] t) (𝓝 ℓ) := Iff.rfl

/-- A removable jump discontinuity implies existence of both finite one-sided limits. -/
theorem HasRemovableJumpAt.hasOneSidedLimitsAt {f : ℝ → ℝ} {t ℓ : ℝ}
    (h : HasRemovableJumpAt f t ℓ) : HasOneSidedLimitsAt f t :=
  ⟨⟨ℓ, h.1⟩, ⟨ℓ, h.2⟩⟩

/-- At a removable jump with limit $\ell$, the left-hand limit equals $\ell$. -/
theorem HasRemovableJumpAt.leftLim_eq {f : ℝ → ℝ} {t ℓ : ℝ} (h : HasRemovableJumpAt f t ℓ) :
    leftLim f t = ℓ :=
  leftLim_eq_of_tendsto h.1

/-- At a removable jump with limit $\ell$, the right-hand limit equals $\ell$. -/
theorem HasRemovableJumpAt.rightLim_eq {f : ℝ → ℝ} {t ℓ : ℝ} (h : HasRemovableJumpAt f t ℓ) :
    rightLim f t = ℓ :=
  rightLim_eq_of_tendsto h.2

/-- The jump-removed remainder signal $h_t(x)$, equal to $f(x) - f(t-0)$ for $x < t$,
$f(x) - f(t+0)$ for $x > t$, and $0$ at $x = t$. -/
noncomputable def jumpRemainder (f : ℝ → ℝ) (t x : ℝ) : ℝ :=
  if x < t then f x - leftLim f t else if t < x then f x - rightLim f t else 0

/-- Unfolding lemma for `jumpRemainder`. -/
theorem jumpRemainder_def (f : ℝ → ℝ) (t x : ℝ) :
    jumpRemainder f t x =
      if x < t then f x - leftLim f t else if t < x then f x - rightLim f t else 0 := by rfl

/-- The jump remainder vanishes at the base point $t$. -/
@[simp, grind =]
theorem jumpRemainder_self (f : ℝ → ℝ) (t : ℝ) : jumpRemainder f t t = 0 := by
  simp [jumpRemainder]

/-- Value of `jumpRemainder` strictly to the left of $t$. -/
theorem jumpRemainder_of_lt {f : ℝ → ℝ} {t x : ℝ} (hx : x < t) :
    jumpRemainder f t x = f x - leftLim f t := by
  simp [jumpRemainder, hx]

/-- Value of `jumpRemainder` strictly to the right of $t$. -/
theorem jumpRemainder_of_gt {f : ℝ → ℝ} {t x : ℝ} (hx : t < x) :
    jumpRemainder f t x = f x - rightLim f t := by
  have hnot : ¬ x < t := hx.not_gt
  simp [jumpRemainder, hnot, hx]

/-- If $f$ is a bounded measurable signal on $(0, \infty)$, then so is `jumpRemainder f t` for
every $t \in \mathbb{R}$. -/
theorem isBoundedMeasurableSignal_jumpRemainder {f : ℝ → ℝ}
    (hf : IsBoundedMeasurableSignal f) (t : ℝ) :
    IsBoundedMeasurableSignal (jumpRemainder f t) := by
  obtain ⟨hmeas, hbdd⟩ := isBoundedMeasurableSignal_iff.mp hf
  rw [isBoundedMeasurableSignal_iff]
  refine ⟨?_, ?_⟩
  · have hind : jumpRemainder f t =
        (Iio t).indicator (fun x ↦ f x - leftLim f t) +
          (Ioi t).indicator (fun x ↦ f x - rightLim f t) := by
      ext x
      simp only [jumpRemainder, Pi.add_apply, Set.indicator_apply, mem_Iio, mem_Ioi]
      rcases lt_trichotomy x t with hlt | rfl | hgt
      · have hng : ¬ t < x := hlt.not_gt
        simp [hlt, hng]
      · simp
      · have hnl : ¬ x < t := hgt.not_gt
        simp [hnl, hgt]
    rw [hind]
    exact ((hmeas.sub aestronglyMeasurable_const).indicator measurableSet_Iio).add
      ((hmeas.sub aestronglyMeasurable_const).indicator measurableSet_Ioi)
  · obtain ⟨M, hM⟩ := isBoundedOnPos_iff.mp hbdd
    rw [isBoundedOnPos_iff]
    refine ⟨|M| + |leftLim f t| + |rightLim f t|, fun x hx ↦ ?_⟩
    have hfx : |f x| ≤ |M| := (hM x hx).trans (le_abs_self M)
    dsimp [jumpRemainder]
    split_ifs
    · linarith [abs_sub (f x) (leftLim f t), abs_nonneg (rightLim f t)]
    · linarith [abs_sub (f x) (rightLim f t), abs_nonneg (leftLim f t)]
    · rw [abs_zero]
      positivity

/-- If $f$ has finite left-hand and right-hand limits at $t$, then `jumpRemainder f t` is
continuous at $t$. -/
theorem continuousAt_jumpRemainder {f : ℝ → ℝ} {t : ℝ} (hlim : HasOneSidedLimitsAt f t) :
    ContinuousAt (jumpRemainder f t) t := by
  rw [continuousAt_iff_continuous_left'_right']
  refine ⟨?_, ?_⟩
  · rw [ContinuousWithinAt, jumpRemainder_self]
    have hsub : Tendsto (fun x ↦ f x - leftLim f t) (𝓝[<] t) (𝓝 0) := by
      simpa using hlim.tendsto_left.sub_const (leftLim f t)
    refine hsub.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (jumpRemainder_of_lt hx).symm
  · rw [ContinuousWithinAt, jumpRemainder_self]
    have hsub : Tendsto (fun x ↦ f x - rightLim f t) (𝓝[>] t) (𝓝 0) := by
      simpa using hlim.tendsto_right.sub_const (rightLim f t)
    refine hsub.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (jumpRemainder_of_gt hx).symm

/-- For any exponential sampling kernel $\chi$ and bounded measurable signal $f$ admitting finite
one-sided limits at $t > 0$, $(I_w^\chi h_t)(t) \to 0$ as $w \to \infty$. -/
theorem tendsto_kantorovichExpSeries_jumpRemainder {χ f : ℝ → ℝ}
    (hχ : IsExpSamplingKernel χ) (hf : IsBoundedMeasurableSignal f)
    {t : ℝ} (ht : 0 < t) (hlim : HasOneSidedLimitsAt f t) :
    Tendsto (fun w : ℝ ↦ kantorovichExpSeries χ w (jumpRemainder f t) t) atTop (𝓝 0) := by
  simpa [jumpRemainder_self] using
    tendsto_kantorovichExpSeries_of_continuousAt hχ
      (isBoundedMeasurableSignal_jumpRemainder hf t) ht (continuousAt_jumpRemainder hlim)

/-! ### One-sided exponential kernel sums $\psi_\chi^+$ and $\psi_\chi^-$ -/

/-- The upper-truncated exponential kernel sum $\psi_\chi^+(u) = \sum_{k < \log u} \chi(u e^{-k})$.
-/
noncomputable def psiPlus (χ : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∑' k : {k : ℤ // (k : ℝ) < Real.log u}, χ (u * Real.exp (-k.1))

/-- Unfolding lemma for `psiPlus`. -/
theorem psiPlus_def (χ : ℝ → ℝ) (u : ℝ) :
    psiPlus χ u = ∑' k : {k : ℤ // (k : ℝ) < Real.log u}, χ (u * Real.exp (-k.1)) := by rfl

/-- The lower-truncated exponential kernel sum $\psi_\chi^-(u) = \sum_{k > \log u} \chi(u e^{-k})$.
-/
noncomputable def psiMinus (χ : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∑' k : {k : ℤ // Real.log u < (k : ℝ)}, χ (u * Real.exp (-k.1))

/-- Unfolding lemma for `psiMinus`. -/
theorem psiMinus_def (χ : ℝ → ℝ) (u : ℝ) :
    psiMinus χ u = ∑' k : {k : ℤ // Real.log u < (k : ℝ)}, χ (u * Real.exp (-k.1)) := by rfl

/-- Indicator-series representation of `psiPlus χ u` over $\mathbb{Z}$. -/
theorem psiPlus_eq_tsum_ite (χ : ℝ → ℝ) (u : ℝ) :
    psiPlus χ u = ∑' k : ℤ, if (k : ℝ) < Real.log u then χ (u * Real.exp (-k)) else 0 := by
  let g : ℤ → ℝ := fun n ↦ χ (u * Real.exp (-n))
  change (∑' k : ({k : ℤ | (k : ℝ) < Real.log u} : Set ℤ), g k) = _
  rw [_root_.tsum_subtype]; rfl

/-- Indicator-series representation of `psiMinus χ u` over $\mathbb{Z}$. -/
theorem psiMinus_eq_tsum_ite (χ : ℝ → ℝ) (u : ℝ) :
    psiMinus χ u = ∑' k : ℤ, if Real.log u < (k : ℝ) then χ (u * Real.exp (-k)) else 0 := by
  let g : ℤ → ℝ := fun n ↦ χ (u * Real.exp (-n))
  change (∑' k : ({k : ℤ | Real.log u < (k : ℝ)} : Set ℤ), g k) = _
  rw [_root_.tsum_subtype]; rfl

/-- Multiplicative $e$-periodicity of `psiPlus`: $\psi_\chi^+(e^m u) = \psi_\chi^+(u)$ for $u > 0$
and $m \in \mathbb{Z}$. -/
theorem psiPlus_mul_exp_zpow (χ : ℝ → ℝ) {u : ℝ} (hu : 0 < u) (m : ℤ) :
    psiPlus χ (Real.exp m * u) = psiPlus χ u := by
  rw [psiPlus_eq_tsum_ite, psiPlus_eq_tsum_ite, ← (Equiv.addRight m).tsum_eq]
  have hlog : Real.log (Real.exp m * u) = (m : ℝ) + Real.log u := by
    rw [Real.log_mul (Real.exp_pos _).ne' hu.ne', Real.log_exp]
  congr 1; ext k
  dsimp only [Equiv.coe_addRight]
  rw [hlog]
  have hiff : (↑(k + m) : ℝ) < (m : ℝ) + Real.log u ↔ (k : ℝ) < Real.log u := by
    push_cast; constructor <;> intro h <;> linarith
  have hexp : Real.exp m * u * Real.exp (-(↑(k + m) : ℝ)) = u * Real.exp (-k) := by
    push_cast; rw [mul_comm (Real.exp (m : ℝ)) u, mul_assoc, ← Real.exp_add]; ring_nf
  by_cases hk : (k : ℝ) < Real.log u
  · simp only [hk, hiff.mpr hk, ↓reduceIte, hexp]
  · simp only [hk, mt hiff.mp hk, ↓reduceIte]

/-- Multiplicative $e$-periodicity of `psiMinus`: $\psi_\chi^-(e^m u) = \psi_\chi^-(u)$ for $u > 0$
and $m \in \mathbb{Z}$. -/
theorem psiMinus_mul_exp_zpow (χ : ℝ → ℝ) {u : ℝ} (hu : 0 < u) (m : ℤ) :
    psiMinus χ (Real.exp m * u) = psiMinus χ u := by
  rw [psiMinus_eq_tsum_ite, psiMinus_eq_tsum_ite, ← (Equiv.addRight m).tsum_eq]
  have hlog : Real.log (Real.exp m * u) = (m : ℝ) + Real.log u := by
    rw [Real.log_mul (Real.exp_pos _).ne' hu.ne', Real.log_exp]
  congr 1; ext k
  dsimp only [Equiv.coe_addRight]
  rw [hlog]
  have hiff : (m : ℝ) + Real.log u < (↑(k + m) : ℝ) ↔ Real.log u < (k : ℝ) := by
    push_cast; constructor <;> intro h <;> linarith
  have hexp : Real.exp m * u * Real.exp (-(↑(k + m) : ℝ)) = u * Real.exp (-k) := by
    push_cast; rw [mul_comm (Real.exp (m : ℝ)) u, mul_assoc, ← Real.exp_add]; ring_nf
  by_cases hk : Real.log u < (k : ℝ)
  · simp only [hk, hiff.mpr hk, ↓reduceIte, hexp]
  · simp only [hk, mt hiff.mp hk, ↓reduceIte]

private theorem summable_ite_chi_mul_exp {χ : ℝ → ℝ} (hχ : IsExpSamplingKernel χ)
    {u : ℝ} (hu : 0 < u) (P : ℤ → Prop) [DecidablePred P] :
    Summable (fun k : ℤ ↦ if P k then χ (u * Real.exp (-k)) else 0) := by
  refine Summable.of_norm_bounded (hχ.summable_abs hu) fun k ↦ ?_
  simp only [Real.norm_eq_abs]; rw [mul_comm u]
  split_ifs
  · exact le_rfl
  · simp

/-- Partition of unity at $u = 1$: $\psi_\chi^+(1) + \chi(1) + \psi_\chi^-(1) = 1$. -/
theorem psiPlus_one_add_chi_one_add_psiMinus_one {χ : ℝ → ℝ} (hχ : IsExpSamplingKernel χ) :
    psiPlus χ 1 + χ 1 + psiMinus χ 1 = 1 := by
  have hs_lt := summable_ite_chi_mul_exp hχ zero_lt_one (fun k : ℤ ↦ (k : ℝ) < Real.log 1)
  have hs_eq := summable_ite_chi_mul_exp hχ zero_lt_one (fun k : ℤ ↦ k = 0)
  have hs_gt := summable_ite_chi_mul_exp hχ zero_lt_one (fun k : ℤ ↦ Real.log 1 < (k : ℝ))
  have hchi1 : χ 1 = ∑' k : ℤ, if k = 0 then χ (1 * Real.exp (-k)) else 0 := by
    rw [tsum_ite_eq]; simp
  rw [psiPlus_eq_tsum_ite, psiMinus_eq_tsum_ite, hchi1, ← hs_lt.tsum_add hs_eq,
    ← (hs_lt.add hs_eq).tsum_add hs_gt]
  have htsum : (∑' k : ℤ,
      ((if (k : ℝ) < Real.log 1 then χ (1 * Real.exp (-k)) else 0) +
        (if k = 0 then χ (1 * Real.exp (-k)) else 0) +
        (if Real.log 1 < (k : ℝ) then χ (1 * Real.exp (-k)) else 0))) =
      ∑' k : ℤ, χ (Real.exp (-k) * 1) := by
    congr 1; ext k; rw [Real.log_one, one_mul, mul_one]
    rcases lt_trichotomy k 0 with hk | rfl | hk
    · have hk' : (k : ℝ) < 0 := Int.cast_lt_zero.mpr hk
      simp [hk', hk'.not_gt, hk.ne]
    · simp
    · have hk' : (0 : ℝ) < (k : ℝ) := Int.cast_pos.mpr hk
      simp [hk', hk'.not_gt, hk.ne']
  rw [htsum]; exact hχ.tsum_eq_one zero_lt_one

/-- Partition of unity when $\log u \notin \mathbb{Z}$: $\psi_\chi^+(u) + \psi_\chi^-(u) = 1$ for
$u > 0$. -/
theorem psiPlus_add_psiMinus_of_not_int {χ : ℝ → ℝ} (hχ : IsExpSamplingKernel χ)
    {u : ℝ} (hu : 0 < u) (hn : ¬ ∃ m : ℤ, Real.log u = m) :
    psiPlus χ u + psiMinus χ u = 1 := by
  have hs_lt := summable_ite_chi_mul_exp hχ hu (fun k : ℤ ↦ (k : ℝ) < Real.log u)
  have hs_gt := summable_ite_chi_mul_exp hχ hu (fun k : ℤ ↦ Real.log u < (k : ℝ))
  rw [psiPlus_eq_tsum_ite, psiMinus_eq_tsum_ite, ← hs_lt.tsum_add hs_gt]
  have htsum : (∑' k : ℤ,
      ((if (k : ℝ) < Real.log u then χ (u * Real.exp (-k)) else 0) +
        (if Real.log u < (k : ℝ) then χ (u * Real.exp (-k)) else 0))) =
      ∑' k : ℤ, χ (Real.exp (-k) * u) := by
    congr 1; ext k; rw [mul_comm u]
    rcases lt_trichotomy (k : ℝ) (Real.log u) with hk | heq | hk
    · simp [hk, hk.not_gt]
    · exact False.elim (hn ⟨k, heq.symm⟩)
    · simp [hk, hk.not_gt]
  rw [htsum]; exact hχ.tsum_eq_one hu

/-- Partition of unity on $[1, e)$ when $\chi(1) = 0$: $\psi_\chi^+(u) + \psi_\chi^-(u) = 1$ for
every $u \in [1, e)$. -/
theorem psiPlus_add_psiMinus_of_mem_Ico {χ : ℝ → ℝ} (hχ : IsExpSamplingKernel χ)
    (hχ1 : χ 1 = 0) {u : ℝ} (hu : u ∈ Ico (1 : ℝ) (Real.exp 1)) :
    psiPlus χ u + psiMinus χ u = 1 := by
  rcases eq_or_lt_of_le hu.1 with rfl | hu1
  · linarith [psiPlus_one_add_chi_one_add_psiMinus_one hχ]
  · have hu_pos : 0 < u := zero_lt_one.trans hu1
    refine psiPlus_add_psiMinus_of_not_int hχ hu_pos ?_
    rintro ⟨m, hm⟩
    have hpos : 0 < Real.log u := Real.log_pos hu1
    have hlt1 : Real.log u < 1 := (Real.log_lt_iff_lt_exp hu_pos).mpr hu.2
    rw [hm] at hpos hlt1
    have hm0 : (0 : ℤ) < m := Int.cast_pos.mp hpos
    have hm1 : m < (1 : ℤ) := by exact_mod_cast hlt1
    omega

/-! ### Representation lemma for $(I_w^\chi f)(t)$ -/

private theorem intervalIntegral_sub_jumpRemainder_of_le_log
    {f : ℝ → ℝ} {t a b : ℝ} (ht : 0 < t) (hab : a ≤ b) (hb : b ≤ Real.log t) :
    (∫ u in a..b, (f (Real.exp u) - jumpRemainder f t (Real.exp u))) =
      leftLim f t * (b - a) := by
  have hcongr :
      (∫ u in a..b, (f (Real.exp u) - jumpRemainder f t (Real.exp u))) =
        ∫ _ in a..b, leftLim f t := by
    refine intervalIntegral.integral_congr_Ioo_of_le hab fun u hu ↦ ?_
    have hexp_lt : Real.exp u < t := by
      rw [← Real.exp_log ht]
      exact Real.exp_lt_exp.mpr (hu.2.trans_le hb)
    rw [jumpRemainder_of_lt hexp_lt]
    ring
  rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_comm]

private theorem intervalIntegral_sub_jumpRemainder_of_log_le
    {f : ℝ → ℝ} {t a b : ℝ} (ht : 0 < t) (hab : a ≤ b) (ha : Real.log t ≤ a) :
    (∫ u in a..b, (f (Real.exp u) - jumpRemainder f t (Real.exp u))) =
      rightLim f t * (b - a) := by
  have hcongr :
      (∫ u in a..b, (f (Real.exp u) - jumpRemainder f t (Real.exp u))) =
        ∫ _ in a..b, rightLim f t := by
    refine intervalIntegral.integral_congr_Ioo_of_le hab fun u hu ↦ ?_
    have hexp_gt : t < Real.exp u := by
      rw [← Real.exp_log ht]
      exact Real.exp_lt_exp.mpr (ha.trans_lt hu.1)
    rw [jumpRemainder_of_gt hexp_gt]
    ring
  rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_comm]

private theorem kantorovichExpSeries_sub_jumpRemainder_eq
    {χ f : ℝ → ℝ} (hχ : IsExpSamplingKernel χ) (hf : IsBoundedMeasurableSignal f)
    {t w l r c₀ : ℝ} (ht : 0 < t) (hw : 0 < w) (m : ℤ)
    (hterm : ∀ k : ℤ,
      w * (∫ u in ((k : ℝ) / w)..(((k : ℝ) + 1) / w),
          (f (Real.exp u) - jumpRemainder f t (Real.exp u))) =
        l + (if k = m then c₀ else 0) +
          (if Real.log (t ^ w) < (k : ℝ) then r - l else 0)) :
    kantorovichExpSeries χ w f t - kantorovichExpSeries χ w (jumpRemainder f t) t =
      l + χ (Real.exp (-m) * t ^ w) * c₀ + psiMinus χ (t ^ w) * (r - l) := by
  have hh : IsBoundedMeasurableSignal (jumpRemainder f t) :=
    isBoundedMeasurableSignal_jumpRemainder hf t
  have htw_pos : 0 < t ^ w := Real.rpow_pos_of_pos ht w
  have hsum_f := summable_kantorovichExpSeries_term hχ hf hw ht
  have hsum_h := summable_kantorovichExpSeries_term hχ hh hw ht
  have hdiff : kantorovichExpSeries χ w f t - kantorovichExpSeries χ w (jumpRemainder f t) t =
      ∑' k : ℤ, χ (Real.exp (-k) * t ^ w) *
        (w * ∫ u in ((k : ℝ) / w)..(((k : ℝ) + 1) / w),
          (f (Real.exp u) - jumpRemainder f t (Real.exp u))) := by
    rw [kantorovichExpSeries_def, kantorovichExpSeries_def, ← hsum_f.tsum_sub hsum_h]
    congr 1
    ext k
    rw [← mul_sub, ← mul_sub,
      ← intervalIntegral.integral_sub (intervalIntegrable_comp_exp hf _ _)
        (intervalIntegrable_comp_exp hh _ _)]
  rw [hdiff]
  simp_rw [hterm]
  have hs1 : Summable (fun k : ℤ ↦ χ (Real.exp (-k) * t ^ w) * l) :=
    (hχ.hasSum_one (t ^ w) htw_pos).summable.mul_right l
  have hs2 : Summable (fun k : ℤ ↦ if k = m then χ (Real.exp (-k) * t ^ w) * c₀ else 0) :=
    summable_of_ne_finset_zero (s := {m}) fun k hk ↦ by simp at hk; simp [hk]
  have hs3 : Summable (fun k : ℤ ↦
      (if Real.log (t ^ w) < (k : ℝ) then χ (t ^ w * Real.exp (-k)) else 0) * (r - l)) :=
    (summable_ite_chi_mul_exp hχ htw_pos (fun k : ℤ ↦ Real.log (t ^ w) < (k : ℝ))).mul_right
      (r - l)
  have hsplit : (fun k : ℤ ↦ χ (Real.exp (-k) * t ^ w) *
      (l + (if k = m then c₀ else 0) +
        (if Real.log (t ^ w) < (k : ℝ) then r - l else 0))) =
      fun k : ℤ ↦ χ (Real.exp (-k) * t ^ w) * l +
        (if k = m then χ (Real.exp (-k) * t ^ w) * c₀ else 0) +
        (if Real.log (t ^ w) < (k : ℝ) then χ (t ^ w * Real.exp (-k)) else 0) * (r - l) := by
    ext k
    rw [mul_comm (t ^ w)]
    split_ifs <;> ring
  rw [hsplit, (hs1.add hs2).tsum_add hs3, hs1.tsum_add hs2, tsum_mul_right,
    hχ.tsum_eq_one htw_pos, one_mul, tsum_ite_eq, tsum_mul_right, ← psiMinus_eq_tsum_ite]

/-- Representation formula for $(I_w^\chi f)(t)$ when $w \log t \notin \mathbb{Z}$ and $w > 0$. -/
theorem kantorovichExpSeries_eq_of_not_int
    {χ f : ℝ → ℝ} (hχ : IsExpSamplingKernel χ) (hf : IsBoundedMeasurableSignal f)
    {t : ℝ} (ht : 0 < t) (hlim : HasOneSidedLimitsAt f t)
    {w : ℝ} (hw : 0 < w) (hnint : ¬ ∃ m : ℤ, w * Real.log t = m) :
    kantorovichExpSeries χ w f t =
      kantorovichExpSeries χ w (jumpRemainder f t) t + leftLim f t +
        (χ (Real.exp (w * Real.log t - ⌊w * Real.log t⌋)) + psiMinus χ (t ^ w)) *
          (rightLim f t - leftLim f t) -
        χ (Real.exp (w * Real.log t - ⌊w * Real.log t⌋)) *
          (w * Real.log t - ⌊w * Real.log t⌋) * (rightLim f t - leftLim f t) := by
  obtain ⟨⟨l, hl⟩, ⟨r, hr⟩⟩ := hlim
  have hl_eq : leftLim f t = l := leftLim_eq_of_tendsto hl
  have hr_eq : rightLim f t = r := rightLim_eq_of_tendsto hr
  have hh : IsBoundedMeasurableSignal (jumpRemainder f t) :=
    isBoundedMeasurableSignal_jumpRemainder hf t
  let m : ℤ := ⌊w * Real.log t⌋
  let θ : ℝ := w * Real.log t - (m : ℝ)
  have hlog_tw : Real.log (t ^ w) = w * Real.log t := Real.log_rpow ht w
  have hm_lt : (m : ℝ) < w * Real.log t :=
    lt_of_le_of_ne (Int.floor_le _) fun heq ↦ hnint ⟨m, heq.symm⟩
  have hlt_m1 : w * Real.log t < (m : ℝ) + 1 := Int.lt_floor_add_one _
  have hsub := kantorovichExpSeries_sub_jumpRemainder_eq hχ hf ht hw m
    (l := l) (r := r) (c₀ := (1 - θ) * (r - l)) fun k ↦ by
      have hkle : (k : ℝ) / w ≤ ((k : ℝ) + 1) / w :=
        div_le_div_of_nonneg_right (by linarith) hw.le
      have hlen : ((k : ℝ) + 1) / w - (k : ℝ) / w = w⁻¹ := by
        rw [add_div, add_sub_cancel_left, one_div]
      rcases lt_trichotomy k m with hkm | hkeq | hmk
      · have hk1 : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hkm
        have hb : ((k : ℝ) + 1) / w ≤ Real.log t := by
          rw [div_le_iff₀ hw, mul_comm]
          exact hk1.trans hm_lt.le
        have hng : ¬ Real.log (t ^ w) < (k : ℝ) := by rw [hlog_tw]; linarith
        rw [intervalIntegral_sub_jumpRemainder_of_le_log ht hkle hb, hl_eq, hlen]
        simp only [hkm.ne, ↓reduceIte, hng, add_zero]
        field_simp [hw.ne']
      · subst hkeq
        have ha : (m : ℝ) / w ≤ Real.log t := (div_le_iff₀ hw).mpr (by linarith)
        have hb : Real.log t ≤ ((m : ℝ) + 1) / w := (le_div_iff₀ hw).mpr (by linarith)
        have hint_fg : ∀ x y : ℝ,
            IntervalIntegrable (fun u ↦ f (Real.exp u) - jumpRemainder f t (Real.exp u))
              volume x y :=
          fun x y ↦ (intervalIntegrable_comp_exp hf x y).sub (intervalIntegrable_comp_exp hh x y)
        rw [← intervalIntegral.integral_add_adjacent_intervals (hint_fg ((m : ℝ) / w) (Real.log t))
          (hint_fg (Real.log t) (((m : ℝ) + 1) / w)),
          intervalIntegral_sub_jumpRemainder_of_le_log ht ha le_rfl,
          intervalIntegral_sub_jumpRemainder_of_log_le ht hb le_rfl, hl_eq, hr_eq]
        have hng : ¬ Real.log (t ^ w) < (m : ℝ) := by rw [hlog_tw]; exact hm_lt.not_gt
        simp only [↓reduceIte, hng, add_zero]
        dsimp [θ]
        field_simp [hw.ne']
        ring
      · have hgt : Real.log (t ^ w) < (k : ℝ) := by
          rw [hlog_tw]
          have hk_ge : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hmk
          exact hlt_m1.trans_le hk_ge
        have ha : Real.log t ≤ (k : ℝ) / w := by
          rw [le_div_iff₀ hw, mul_comm]
          rw [hlog_tw] at hgt
          exact hgt.le
        rw [intervalIntegral_sub_jumpRemainder_of_log_le ht hkle ha, hr_eq, hlen]
        simp only [hmk.ne', ↓reduceIte, hgt, add_zero]
        field_simp [hw.ne']
        ring
  have hexp_m : Real.exp (-(m : ℝ)) * t ^ w = Real.exp θ := by
    rw [Real.rpow_def_of_pos ht, ← Real.exp_add]
    congr 1
    dsimp [θ]
    ring
  rw [hexp_m] at hsub
  rw [hl_eq, hr_eq]
  dsimp [θ, m] at hsub ⊢
  linarith

/-- Representation formula for $(I_w^\chi f)(t)$ when $w \log t \in \mathbb{Z}$ and $w > 0$. -/
theorem kantorovichExpSeries_eq_of_int
    {χ f : ℝ → ℝ} (hχ : IsExpSamplingKernel χ) (hf : IsBoundedMeasurableSignal f)
    {t : ℝ} (ht : 0 < t) (hlim : HasOneSidedLimitsAt f t)
    {w : ℝ} (hw : 0 < w) (hint : ∃ m : ℤ, w * Real.log t = m) :
    kantorovichExpSeries χ w f t =
      kantorovichExpSeries χ w (jumpRemainder f t) t + leftLim f t +
        (χ 1 + psiMinus χ (t ^ w)) * (rightLim f t - leftLim f t) := by
  obtain ⟨m, hm⟩ := hint
  obtain ⟨⟨l, hl⟩, ⟨r, hr⟩⟩ := hlim
  have hl_eq : leftLim f t = l := leftLim_eq_of_tendsto hl
  have hr_eq : rightLim f t = r := rightLim_eq_of_tendsto hr
  have hlog_tw : Real.log (t ^ w) = (m : ℝ) := by rw [Real.log_rpow ht w, hm]
  have hsub := kantorovichExpSeries_sub_jumpRemainder_eq hχ hf ht hw m
    (l := l) (r := r) (c₀ := r - l) fun k ↦ by
      have hkle : (k : ℝ) / w ≤ ((k : ℝ) + 1) / w :=
        div_le_div_of_nonneg_right (by linarith) hw.le
      have hlen : ((k : ℝ) + 1) / w - (k : ℝ) / w = w⁻¹ := by
        rw [add_div, add_sub_cancel_left, one_div]
      rcases lt_trichotomy k m with hkm | hkeq | hmk
      · have hk1 : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hkm
        have hb : ((k : ℝ) + 1) / w ≤ Real.log t := by
          rw [div_le_iff₀ hw, mul_comm, hm]
          exact hk1
        have hng : ¬ Real.log (t ^ w) < (k : ℝ) := by
          rw [hlog_tw]
          exact (Int.cast_lt.mpr hkm).not_gt
        rw [intervalIntegral_sub_jumpRemainder_of_le_log ht hkle hb, hl_eq, hlen]
        simp only [hkm.ne, ↓reduceIte, hng, add_zero]
        field_simp [hw.ne']
      · subst hkeq
        have ha : Real.log t ≤ (k : ℝ) / w := by rw [le_div_iff₀ hw, mul_comm, hm]
        have hng : ¬ Real.log (t ^ w) < (k : ℝ) := by rw [hlog_tw]; exact lt_irrefl _
        rw [intervalIntegral_sub_jumpRemainder_of_log_le ht hkle ha, hr_eq, hlen]
        simp only [↓reduceIte, hng, add_zero]
        field_simp [hw.ne']
        ring
      · have hgt : Real.log (t ^ w) < (k : ℝ) := by rw [hlog_tw]; exact Int.cast_lt.mpr hmk
        have ha : Real.log t ≤ (k : ℝ) / w := by
          rw [le_div_iff₀ hw, mul_comm, hm]
          exact (Int.cast_lt.mpr hmk).le
        rw [intervalIntegral_sub_jumpRemainder_of_log_le ht hkle ha, hr_eq, hlen]
        simp only [hmk.ne', ↓reduceIte, hgt, add_zero]
        field_simp [hw.ne']
        ring
  have hexp_m : Real.exp (-(m : ℝ)) * t ^ w = 1 := by
    rw [Real.rpow_def_of_pos ht, mul_comm (Real.log t) w, hm, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero]
  rw [hexp_m] at hsub
  rw [hl_eq, hr_eq]
  linarith

/-! ### Scale-lattice filters and jump-convergence characterizations -/

/-- The filter of scales $w \to \infty$ restricted to the lattice $\{w \in \mathbb{R} :
w \log t \in \mathbb{Z}\}$. -/
def intLogFilter (t : ℝ) : Filter ℝ :=
  atTop ⊓ 𝓟 {w : ℝ | ∃ m : ℤ, w * Real.log t = m}

/-- Unfolding lemma for `intLogFilter`. -/
theorem intLogFilter_def (t : ℝ) :
    intLogFilter t = atTop ⊓ 𝓟 {w : ℝ | ∃ m : ℤ, w * Real.log t = m} := by rfl

/-- `intLogFilter t` is nontrivial (`NeBot`) for every $t > 0$ (including $t = 1$). -/
theorem intLogFilter_neBot {t : ℝ} (ht : 0 < t) : (intLogFilter t).NeBot := by
  rw [intLogFilter_def, Filter.inf_principal_neBot_iff]
  intro s hs
  obtain ⟨W, hW⟩ := mem_atTop_sets.mp hs
  rcases eq_or_ne t 1 with rfl | ht1
  · exact ⟨W, hW W le_rfl, 0, by simp⟩
  · have hlog_ne : Real.log t ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one ht ht1
    rcases lt_or_gt_of_ne hlog_ne with hneg | hpos
    · obtain ⟨n, hn⟩ := exists_nat_ge (W * (-Real.log t))
      let w : ℝ := -(n : ℝ) / Real.log t
      have hw : W ≤ w := by
        have hpos' : 0 < -Real.log t := neg_pos.mpr hneg
        have hw_eq : w = (n : ℝ) / (-Real.log t) := by dsimp [w]; ring
        rw [hw_eq, le_div_iff₀ hpos']
        exact hn
      exact ⟨w, hW w hw, -(n : ℤ), by dsimp [w]; push_cast; exact div_mul_cancel₀ _ hlog_ne⟩
    · obtain ⟨n, hn⟩ := exists_nat_ge (W * Real.log t)
      let w : ℝ := (n : ℝ) / Real.log t
      have hw : W ≤ w := (le_div_iff₀ hpos).mpr hn
      exact ⟨w, hW w hw, (n : ℤ), by dsimp [w]; push_cast; exact div_mul_cancel₀ _ hlog_ne⟩

/-- The filter of scales $w \to \infty$ restricted to the complement $\{w \in \mathbb{R} :
w \log t \notin \mathbb{Z}\}$. -/
def nonIntLogFilter (t : ℝ) : Filter ℝ :=
  atTop ⊓ 𝓟 {w : ℝ | ¬ ∃ m : ℤ, w * Real.log t = m}

/-- Unfolding lemma for `nonIntLogFilter`. -/
theorem nonIntLogFilter_def (t : ℝ) :
    nonIntLogFilter t = atTop ⊓ 𝓟 {w : ℝ | ¬ ∃ m : ℤ, w * Real.log t = m} := by rfl

/-- At the degenerate point $t = 1$, $\log 1 = 0 \in \mathbb{Z}$ for every $w \in \mathbb{R}$, so
`nonIntLogFilter 1` is the bottom filter `⊥`. -/
@[simp]
theorem nonIntLogFilter_one : nonIntLogFilter 1 = ⊥ := by
  have hempty : {w : ℝ | ¬ ∃ m : ℤ, w * Real.log 1 = m} = ∅ := by
    ext w
    simp only [Real.log_one, mul_zero, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_not]
    exact ⟨0, by simp⟩
  rw [nonIntLogFilter_def, hempty, principal_empty, inf_bot_eq]

private noncomputable def seqOfFract (t θ : ℝ) (n : ℕ) : ℝ :=
  if 0 < Real.log t then ((n : ℝ) + θ) / Real.log t else (-(n : ℝ) - 1 + θ) / Real.log t

private theorem seqOfFract_fract_and_not_int {t θ : ℝ} (ht : 0 < t) (ht1 : t ≠ 1)
    (hθ : θ ∈ Ioo (0 : ℝ) 1) (n : ℕ) :
    seqOfFract t θ n * Real.log t - ⌊seqOfFract t θ n * Real.log t⌋ = θ ∧
      ¬ ∃ m : ℤ, seqOfFract t θ n * Real.log t = m := by
  have hlog_ne : Real.log t ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one ht ht1
  have hprod : ∃ k : ℤ, seqOfFract t θ n * Real.log t = (k : ℝ) + θ := by
    dsimp [seqOfFract]
    split_ifs with hpos
    · exact ⟨(n : ℤ), by push_cast; exact div_mul_cancel₀ _ hlog_ne⟩
    · refine ⟨-(n : ℤ) - 1, ?_⟩
      push_cast
      exact div_mul_cancel₀ _ hlog_ne
  obtain ⟨k, hk⟩ := hprod
  have hfloor : ⌊seqOfFract t θ n * Real.log t⌋ = k := by
    rw [hk, Int.floor_eq_iff]
    exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  refine ⟨by rw [hfloor, hk]; ring, ?_⟩
  rintro ⟨m, hm⟩
  have hkm : m = k := by
    have : ⌊(m : ℝ)⌋ = k := by rw [← hm, hfloor]
    simpa using this
  subst hkm
  linarith [hk, hm, hθ.1]

private theorem tendsto_seqOfFract_atTop {t θ : ℝ} (ht : 0 < t) (ht1 : t ≠ 1) :
    Tendsto (seqOfFract t θ) atTop atTop := by
  have hlog_ne : Real.log t ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one ht ht1
  unfold seqOfFract
  split_ifs with hpos
  · have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + θ) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa [div_eq_mul_inv] using h1.atTop_mul_const (inv_pos.mpr hpos)
  · have hneg : Real.log t < 0 := lt_of_le_of_ne (not_lt.mp hpos) hlog_ne
    have hpos' : 0 < (-Real.log t)⁻¹ := inv_pos.mpr (neg_pos.mpr hneg)
    have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + (1 - θ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    refine (h1.atTop_mul_const hpos').congr fun n ↦ ?_
    rw [inv_neg, div_eq_mul_inv]
    ring

private theorem tendsto_seqOfFract_nonIntLogFilter {t θ : ℝ} (ht : 0 < t) (ht1 : t ≠ 1)
    (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    Tendsto (seqOfFract t θ) atTop (nonIntLogFilter t) := by
  rw [nonIntLogFilter_def, tendsto_inf]
  refine ⟨tendsto_seqOfFract_atTop ht ht1, tendsto_principal.mpr (Eventually.of_forall fun n ↦ ?_)⟩
  exact (seqOfFract_fract_and_not_int ht ht1 hθ n).2

/-- `nonIntLogFilter t` is nontrivial (`NeBot`) whenever $t > 0$ and $t \ne 1$. -/
theorem nonIntLogFilter_neBot {t : ℝ} (ht : 0 < t) (ht1 : t ≠ 1) :
    (nonIntLogFilter t).NeBot :=
  (tendsto_seqOfFract_nonIntLogFilter ht ht1 (θ := 1 / 2) ⟨by norm_num, by norm_num⟩).neBot

/-- Unconditional limit of $(I_w^\chi f)(t)$ along `intLogFilter t` for any $t > 0$ when both
finite one-sided limits exist. -/
theorem tendsto_kantorovichExpSeries_intLogFilter
    {χ f : ℝ → ℝ} (hχ : IsExpSamplingKernel χ) (hf : IsBoundedMeasurableSignal f)
    {t : ℝ} (ht : 0 < t) (hlim : HasOneSidedLimitsAt f t) :
    Tendsto (fun w : ℝ ↦ kantorovichExpSeries χ w f t) (intLogFilter t)
      (𝓝 ((χ 1 + psiMinus χ 1) * rightLim f t + (1 - psiMinus χ 1 - χ 1) * leftLim f t)) := by
  have hle : intLogFilter t ≤ atTop := by rw [intLogFilter_def]; exact inf_le_left
  have hrem := (tendsto_kantorovichExpSeries_jumpRemainder hχ hf ht hlim).mono_left hle
  have hconst :
      (χ 1 + psiMinus χ 1) * rightLim f t + (1 - psiMinus χ 1 - χ 1) * leftLim f t =
        0 + (leftLim f t + (χ 1 + psiMinus χ 1) * (rightLim f t - leftLim f t)) := by
    ring
  rw [hconst]
  refine (hrem.add_const _).congr' ?_
  have hw_pos : ∀ᶠ w in intLogFilter t, 0 < w :=
    Filter.Eventually.filter_mono hle (eventually_gt_atTop 0)
  have hw_int : ∀ᶠ w in intLogFilter t, ∃ m : ℤ, w * Real.log t = m := by
    rw [intLogFilter_def]
    exact mem_inf_of_right (mem_principal_self _)
  filter_upwards [hw_pos, hw_int] with w hw hint
  obtain ⟨m, hm⟩ := hint
  have htw : t ^ w = Real.exp m * 1 := by
    rw [Real.rpow_def_of_pos ht, mul_comm (Real.log t) w, hm, mul_one]
  rw [kantorovichExpSeries_eq_of_int hχ hf ht hlim hw ⟨m, hm⟩, htw,
    psiMinus_mul_exp_zpow χ zero_lt_one m, add_assoc]

/-- Equivalence `(ii) ↔ (iii)` at $u = 1$: $\psi_\chi^-(1) = \alpha$ if and only if
$\psi_\chi^+(1) = 1 - \alpha - \chi(1)$. -/
theorem psiMinus_one_eq_iff_psiPlus_one_eq {χ : ℝ → ℝ} (hχ : IsExpSamplingKernel χ) (α : ℝ) :
    psiMinus χ 1 = α ↔ psiPlus χ 1 = 1 - α - χ 1 := by
  have hpart := psiPlus_one_add_chi_one_add_psiMinus_one hχ
  constructor <;> intro h <;> linarith

/-- Jump-convergence characterization along $w \log t \in \mathbb{Z}$ (`(i) ↔ (ii)`): at any
non-removable jump discontinuity $t > 0$ (including $t = 1$), $(I_w^\chi f)(t)$ converges along
`intLogFilter t` to $(\chi(1) + \alpha) f(t+0) + (1 - \alpha - \chi(1)) f(t-0)$ if and only if
$\psi_\chi^-(1) = \alpha$. -/
theorem tendsto_intLogFilter_iff_psiMinus_one_eq
    {χ f : ℝ → ℝ} (hχ : IsExpSamplingKernel χ) (hf : IsBoundedMeasurableSignal f)
    {t : ℝ} (ht : 0 < t) (hjump : HasNonRemovableJumpAt f t) (α : ℝ) :
    Tendsto (fun w : ℝ ↦ kantorovichExpSeries χ w f t) (intLogFilter t)
        (𝓝 ((χ 1 + α) * rightLim f t + (1 - α - χ 1) * leftLim f t)) ↔
      psiMinus χ 1 = α := by
  have hbase := tendsto_kantorovichExpSeries_intLogFilter hχ hf ht hjump.1
  have : (intLogFilter t).NeBot := intLogFilter_neBot ht
  constructor
  · intro h
    have heq := tendsto_nhds_unique h hbase
    have hdiff : rightLim f t - leftLim f t ≠ 0 := sub_ne_zero.mpr hjump.2
    have hmul : (α - psiMinus χ 1) * (rightLim f t - leftLim f t) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h0 | h0
    · linarith
    · exact False.elim (hdiff h0)
  · rintro rfl
    exact hbase

/-- Jump-convergence characterization along $w \log t \in \mathbb{Z}$ (`(i) ↔ (iii)`): at any
non-removable jump discontinuity $t > 0$, $(I_w^\chi f)(t)$ converges along `intLogFilter t` to
$(\chi(1) + \alpha) f(t+0) + (1 - \alpha - \chi(1)) f(t-0)$ if and only if
$\psi_\chi^+(1) = 1 - \alpha - \chi(1)$. -/
theorem tendsto_intLogFilter_iff_psiPlus_one_eq
    {χ f : ℝ → ℝ} (hχ : IsExpSamplingKernel χ) (hf : IsBoundedMeasurableSignal f)
    {t : ℝ} (ht : 0 < t) (hjump : HasNonRemovableJumpAt f t) (α : ℝ) :
    Tendsto (fun w : ℝ ↦ kantorovichExpSeries χ w f t) (intLogFilter t)
        (𝓝 ((χ 1 + α) * rightLim f t + (1 - α - χ 1) * leftLim f t)) ↔
      psiPlus χ 1 = 1 - α - χ 1 :=
  (tendsto_intLogFilter_iff_psiMinus_one_eq hχ hf ht hjump α).trans
    (psiMinus_one_eq_iff_psiPlus_one_eq hχ α)

private theorem eq_of_tendsto_nonIntLogFilter
    {χ f : ℝ → ℝ} (hχ : IsExpSamplingKernel χ) (hf : IsBoundedMeasurableSignal f)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≠ 1) (hlim : HasOneSidedLimitsAt f t)
    {ℓ : ℝ} (hℓ : Tendsto (fun w : ℝ ↦ kantorovichExpSeries χ w f t) (nonIntLogFilter t) (𝓝 ℓ))
    {u : ℝ} (hu : u ∈ Ioo (1 : ℝ) (Real.exp 1)) :
    ℓ = leftLim f t + (χ u + psiMinus χ u) * (rightLim f t - leftLim f t) -
      χ u * Real.log u * (rightLim f t - leftLim f t) := by
  have hu_pos : 0 < u := zero_lt_one.trans hu.1
  let θ : ℝ := Real.log u
  have hθ : θ ∈ Ioo (0 : ℝ) 1 :=
    ⟨Real.log_pos hu.1, (Real.log_lt_iff_lt_exp hu_pos).mpr hu.2⟩
  have hseq_filt := tendsto_seqOfFract_nonIntLogFilter ht ht1 hθ
  have hseq_top := tendsto_seqOfFract_atTop (θ := θ) ht ht1
  have hseq_lim : Tendsto (fun n : ℕ ↦ kantorovichExpSeries χ (seqOfFract t θ n) f t)
      atTop (𝓝 ℓ) := hℓ.comp hseq_filt
  have hrem_lim :
      Tendsto (fun n : ℕ ↦ kantorovichExpSeries χ (seqOfFract t θ n) (jumpRemainder f t) t)
        atTop (𝓝 0) :=
    (tendsto_kantorovichExpSeries_jumpRemainder hχ hf ht hlim).comp hseq_top
  let C : ℝ := leftLim f t + (χ u + psiMinus χ u) * (rightLim f t - leftLim f t) -
    χ u * Real.log u * (rightLim f t - leftLim f t)
  have hseq_C : Tendsto (fun n : ℕ ↦ kantorovichExpSeries χ (seqOfFract t θ n) f t)
      atTop (𝓝 C) := by
    have h0C : (0 : ℝ) + C = C := zero_add C
    rw [← h0C]
    refine (hrem_lim.add_const C).congr' ?_
    filter_upwards [hseq_top.eventually (eventually_gt_atTop 0)] with n hn_pos
    obtain ⟨hfr, hnint⟩ := seqOfFract_fract_and_not_int ht ht1 hθ n
    have hexp_θ : Real.exp θ = u := Real.exp_log hu_pos
    have htw_eq : t ^ seqOfFract t θ n =
        Real.exp (⌊seqOfFract t θ n * Real.log t⌋ : ℝ) * u := by
      rw [Real.rpow_def_of_pos ht, mul_comm (Real.log t), ← hexp_θ, ← Real.exp_add]
      congr 1
      linarith [hfr]
    rw [kantorovichExpSeries_eq_of_not_int hχ hf ht hlim hn_pos hnint, hfr, hexp_θ, htw_eq,
      psiMinus_mul_exp_zpow χ hu_pos]
    dsimp [C, θ]
    ring
  exact tendsto_nhds_unique hseq_lim hseq_C

private theorem kantorovichExpSeries_eq_of_chi_zero_of_not_int
    {χ f : ℝ → ℝ} (hχ : IsExpSamplingKernel χ) (hf : IsBoundedMeasurableSignal f)
    {t w α : ℝ} (ht : 0 < t) (hlim : HasOneSidedLimitsAt f t)
    (hw : 0 < w) (hnint : ¬ ∃ m : ℤ, w * Real.log t = m)
    (hχ0 : ∀ u ∈ Ioo (1 : ℝ) (Real.exp 1), χ u = 0)
    (hpsi : ∀ u ∈ Ioo (1 : ℝ) (Real.exp 1), psiMinus χ u = α) :
    kantorovichExpSeries χ w f t =
      kantorovichExpSeries χ w (jumpRemainder f t) t +
        (leftLim f t + α * (rightLim f t - leftLim f t)) := by
  let m : ℤ := ⌊w * Real.log t⌋
  let θ : ℝ := w * Real.log t - (m : ℝ)
  have hθ_pos : 0 < θ :=
    sub_pos.mpr (lt_of_le_of_ne (Int.floor_le _) fun heq ↦ hnint ⟨m, heq.symm⟩)
  have hθ_lt1 : θ < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)
  have hexp_mem : Real.exp θ ∈ Ioo (1 : ℝ) (Real.exp 1) :=
    ⟨Real.one_lt_exp_iff.mpr hθ_pos, Real.exp_lt_exp.mpr hθ_lt1⟩
  have htw_eq : t ^ w = Real.exp m * Real.exp θ := by
    rw [Real.rpow_def_of_pos ht, mul_comm (Real.log t) w, ← Real.exp_add]
    congr 1; dsimp only [θ]; ring
  rw [kantorovichExpSeries_eq_of_not_int hχ hf ht hlim hw hnint]
  change kantorovichExpSeries χ w (jumpRemainder f t) t + leftLim f t +
      (χ (Real.exp θ) + psiMinus χ (t ^ w)) * (rightLim f t - leftLim f t) -
      χ (Real.exp θ) * θ * (rightLim f t - leftLim f t) = _
  rw [hχ0 _ hexp_mem, htw_eq, psiMinus_mul_exp_zpow χ (Real.exp_pos θ) m, hpsi _ hexp_mem]
  ring

/-- Equivalence `(ii) ↔ (iii)` on $(1, e)$: $\psi_\chi^-(u) = \alpha$ on $(1, e)$ if and only if
$\psi_\chi^+(u) = 1 - \alpha$ on $(1, e)$. -/
theorem psiMinus_eq_iff_psiPlus_eq_on_Ioo {χ : ℝ → ℝ} (hχ : IsExpSamplingKernel χ) (α : ℝ) :
    (∀ u ∈ Ioo (1 : ℝ) (Real.exp 1), psiMinus χ u = α) ↔
      (∀ u ∈ Ioo (1 : ℝ) (Real.exp 1), psiPlus χ u = 1 - α) := by
  have hpart : ∀ u ∈ Ioo (1 : ℝ) (Real.exp 1), psiPlus χ u + psiMinus χ u = 1 := by
    intro u hu
    have hu_pos : 0 < u := zero_lt_one.trans hu.1
    refine psiPlus_add_psiMinus_of_not_int hχ hu_pos ?_
    rintro ⟨m, hm⟩
    have hpos : 0 < Real.log u := Real.log_pos hu.1
    have hlt1 : Real.log u < 1 := (Real.log_lt_iff_lt_exp hu_pos).mpr hu.2
    rw [hm] at hpos hlt1
    have hm0 : (0 : ℤ) < m := Int.cast_pos.mp hpos
    have hm1 : m < (1 : ℤ) := by exact_mod_cast hlt1
    omega
  refine ⟨fun h u hu ↦ ?_, fun h u hu ↦ ?_⟩ <;> linarith [hpart u hu, h u hu]

/-- Jump-convergence characterization along $w \log t \notin \mathbb{Z}$ (`(i) ↔ (ii)`): when
$t > 0$, $t \ne 1$, $f$ has a non-removable jump at $t$, and $\chi = 0$ on $(1, e)$,
$(I_w^\chi f)(t)$ converges along `nonIntLogFilter t` to $\alpha f(t+0) + (1 - \alpha) f(t-0)$ if
and only if $\psi_\chi^-(u) = \alpha$ for every $u \in (1, e)$. -/
theorem tendsto_nonIntLogFilter_iff_psiMinus_eq
    {χ f : ℝ → ℝ} (hχ : IsExpSamplingKernel χ) (hf : IsBoundedMeasurableSignal f)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≠ 1) (hjump : HasNonRemovableJumpAt f t) (α : ℝ)
    (hχ0 : ∀ u ∈ Ioo (1 : ℝ) (Real.exp 1), χ u = 0) :
    Tendsto (fun w : ℝ ↦ kantorovichExpSeries χ w f t) (nonIntLogFilter t)
        (𝓝 (α * rightLim f t + (1 - α) * leftLim f t)) ↔
      ∀ u ∈ Ioo (1 : ℝ) (Real.exp 1), psiMinus χ u = α := by
  constructor
  · intro h u hu
    have heq := eq_of_tendsto_nonIntLogFilter hχ hf ht ht1 hjump.1 h hu
    rw [hχ0 u hu, zero_add, zero_mul, zero_mul, sub_zero] at heq
    have hdiff : rightLim f t - leftLim f t ≠ 0 := sub_ne_zero.mpr hjump.2
    have hmul : (psiMinus χ u - α) * (rightLim f t - leftLim f t) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hdiff)
  · intro hpsi
    have hle : nonIntLogFilter t ≤ atTop := by rw [nonIntLogFilter_def]; exact inf_le_left
    have hrem := (tendsto_kantorovichExpSeries_jumpRemainder hχ hf ht hjump.1).mono_left hle
    have hconst : α * rightLim f t + (1 - α) * leftLim f t =
        0 + (leftLim f t + α * (rightLim f t - leftLim f t)) := by ring
    rw [hconst]
    refine (hrem.add_const _).congr' ?_
    have hw_pos : ∀ᶠ w in nonIntLogFilter t, 0 < w :=
      Filter.Eventually.filter_mono hle (eventually_gt_atTop 0)
    have hw_nint : ∀ᶠ w in nonIntLogFilter t, ¬ ∃ m : ℤ, w * Real.log t = m := by
      rw [nonIntLogFilter_def]; exact mem_inf_of_right (mem_principal_self _)
    filter_upwards [hw_pos, hw_nint] with w hw hnint
    exact (kantorovichExpSeries_eq_of_chi_zero_of_not_int hχ hf ht hjump.1 hw hnint hχ0 hpsi).symm

/-- Jump-convergence characterization along $w \log t \notin \mathbb{Z}$ (`(i) ↔ (iii)`): when
$t > 0$, $t \ne 1$, $f$ has a non-removable jump at $t$, and $\chi = 0$ on $(1, e)$,
$(I_w^\chi f)(t)$ converges along `nonIntLogFilter t` to $\alpha f(t+0) + (1 - \alpha) f(t-0)$ if
and only if $\psi_\chi^+(u) = 1 - \alpha$ for every $u \in (1, e)$. -/
theorem tendsto_nonIntLogFilter_iff_psiPlus_eq
    {χ f : ℝ → ℝ} (hχ : IsExpSamplingKernel χ) (hf : IsBoundedMeasurableSignal f)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≠ 1) (hjump : HasNonRemovableJumpAt f t) (α : ℝ)
    (hχ0 : ∀ u ∈ Ioo (1 : ℝ) (Real.exp 1), χ u = 0) :
    Tendsto (fun w : ℝ ↦ kantorovichExpSeries χ w f t) (nonIntLogFilter t)
        (𝓝 (α * rightLim f t + (1 - α) * leftLim f t)) ↔
      ∀ u ∈ Ioo (1 : ℝ) (Real.exp 1), psiPlus χ u = 1 - α :=
  (tendsto_nonIntLogFilter_iff_psiMinus_eq hχ hf ht ht1 hjump α hχ0).trans
    (psiMinus_eq_iff_psiPlus_eq_on_Ioo hχ α)

/-- Divergence along `nonIntLogFilter t` when $\psi_\chi^- = \alpha$ on $(1, e)$ and $\chi$ is
nonzero at some point of $(1, e)$, at any non-removable jump discontinuity $t \in (0, \infty)
\setminus \{1\}$. -/
theorem not_exists_tendsto_kantorovichExpSeries_nonIntLogFilter
    {χ f : ℝ → ℝ} (hχ : IsExpSamplingKernel χ) {α : ℝ}
    (hpsi : ∀ u ∈ Ioo (1 : ℝ) (Real.exp 1), psiMinus χ u = α)
    (hχ_ne : ∃ u ∈ Ioo (1 : ℝ) (Real.exp 1), χ u ≠ 0)
    (hf : IsBoundedMeasurableSignal f) {t : ℝ} (ht : 0 < t) (ht1 : t ≠ 1)
    (hjump : HasNonRemovableJumpAt f t) :
    ¬ ∃ ℓ : ℝ, Tendsto (fun w : ℝ ↦ kantorovichExpSeries χ w f t) (nonIntLogFilter t) (𝓝 ℓ) := by
  rintro ⟨ℓ, hℓ⟩
  have hdiff : rightLim f t - leftLim f t ≠ 0 := sub_ne_zero.mpr hjump.2
  let C : ℝ := (ℓ - leftLim f t) / (rightLim f t - leftLim f t) - α
  have hrel : ∀ u ∈ Ioo (1 : ℝ) (Real.exp 1), χ u * (1 - Real.log u) = C := by
    intro u hu
    have heq := eq_of_tendsto_nonIntLogFilter hχ hf ht ht1 hjump.1 hℓ hu
    rw [hpsi u hu] at heq
    have hmul : (χ u * (1 - Real.log u) - C) * (rightLim f t - leftLim f t) = 0 := by
      dsimp [C]; field_simp [hdiff]; linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hdiff)
  rcases eq_or_ne C 0 with hC0 | hC_ne
  · obtain ⟨u₀, hu₀, hne₀⟩ := hχ_ne
    have h1 := hrel u₀ hu₀; rw [hC0] at h1
    have hlog_lt : Real.log u₀ < 1 :=
      (Real.log_lt_iff_lt_exp (zero_lt_one.trans hu₀.1)).mpr hu₀.2
    exact hne₀ ((mul_eq_zero.mp h1).resolve_right (sub_ne_zero.mpr hlog_lt.ne'))
  · obtain ⟨B, hB⟩ := hχ.bddOn_fund
    have hC_pos : 0 < |C| := abs_pos.mpr hC_ne
    let B' : ℝ := max B 0 + 1
    have hB'_pos : 0 < B' := by positivity
    let δ : ℝ := min (1 / 2) (|C| / (2 * B'))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hC_pos (by positivity))
    have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
    have hδ_le_div : δ ≤ |C| / (2 * B') := min_le_right _ _
    let u : ℝ := Real.exp (1 - δ)
    have hu_Ioo : u ∈ Ioo (1 : ℝ) (Real.exp 1) :=
      ⟨Real.one_lt_exp_iff.mpr (by linarith), Real.exp_lt_exp.mpr (by linarith)⟩
    have hu_Icc : u ∈ Icc (Real.exp (-1)) (Real.exp 1) :=
      ⟨Real.exp_le_exp.mpr (by linarith), hu_Ioo.2.le⟩
    have hlog_u : 1 - Real.log u = δ := by dsimp [u]; rw [Real.log_exp]; ring
    have habs_C : |C| = |χ u| * δ := by
      rw [← hrel u hu_Ioo, abs_mul, hlog_u, abs_of_pos hδ_pos]
    have hchi_le : |χ u| ≤ B' :=
      (hB u hu_Icc).trans (by dsimp [B']; linarith [le_max_left B 0])
    have hbound : |C| ≤ B' * (|C| / (2 * B')) :=
      habs_C.trans_le (mul_le_mul hchi_le hδ_le_div hδ_pos.le hB'_pos.le)
    have hhalf : B' * (|C| / (2 * B')) = |C| / 2 := by field_simp [hB'_pos.ne']
    linarith

/-- Divergence as $w \to \infty$ (`atTop`) when $\psi_\chi^- = \alpha$ on $(1, e)$ and $\chi$ is
nonzero at some point of $(1, e)$, at any non-removable jump discontinuity $t \in (0, \infty)
\setminus \{1\}$. -/
theorem not_exists_tendsto_kantorovichExpSeries_atTop
    {χ f : ℝ → ℝ} (hχ : IsExpSamplingKernel χ) {α : ℝ}
    (hpsi : ∀ u ∈ Ioo (1 : ℝ) (Real.exp 1), psiMinus χ u = α)
    (hχ_ne : ∃ u ∈ Ioo (1 : ℝ) (Real.exp 1), χ u ≠ 0)
    (hf : IsBoundedMeasurableSignal f) {t : ℝ} (ht : 0 < t) (ht1 : t ≠ 1)
    (hjump : HasNonRemovableJumpAt f t) :
    ¬ ∃ ℓ : ℝ, Tendsto (fun w : ℝ ↦ kantorovichExpSeries χ w f t) atTop (𝓝 ℓ) := by
  rintro ⟨ℓ, hℓ⟩
  have hle : nonIntLogFilter t ≤ atTop := by rw [nonIntLogFilter_def]; exact inf_le_left
  exact not_exists_tendsto_kantorovichExpSeries_nonIntLogFilter hχ hpsi hχ_ne hf ht ht1 hjump
    ⟨ℓ, hℓ.mono_left hle⟩

/-! ### Full $w \to \infty$ jump convergence, Mellin–Fourier equivalences, and removable jumps -/

/-- Unconditional sufficiency of $\chi = 0$ and $\psi_\chi^- = \alpha$ on $[1, e)$ for convergence
$(I_w^\chi f)(t) \to \alpha f(t+0) + (1 - \alpha) f(t-0)$ as $w \to \infty$, valid for every
$t > 0$ (including $t = 1$) whenever both finite one-sided limits exist. -/
theorem tendsto_kantorovichExpSeries_of_psiMinus_eq_const
    {χ f : ℝ → ℝ} (hχ : IsExpSamplingKernel χ) (hf : IsBoundedMeasurableSignal f)
    {t : ℝ} (ht : 0 < t) (hlim : HasOneSidedLimitsAt f t) {α : ℝ}
    (hχ0 : ∀ u ∈ Ico (1 : ℝ) (Real.exp 1), χ u = 0)
    (hpsi : ∀ u ∈ Ico (1 : ℝ) (Real.exp 1), psiMinus χ u = α) :
    Tendsto (fun w : ℝ ↦ kantorovichExpSeries χ w f t) atTop
      (𝓝 (α * rightLim f t + (1 - α) * leftLim f t)) := by
  have hrem := tendsto_kantorovichExpSeries_jumpRemainder hχ hf ht hlim
  have hconst :
      α * rightLim f t + (1 - α) * leftLim f t =
        0 + (leftLim f t + α * (rightLim f t - leftLim f t)) := by
    ring
  rw [hconst]
  refine (hrem.add_const _).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with w hw
  have h1_mem : (1 : ℝ) ∈ Ico (1 : ℝ) (Real.exp 1) :=
    ⟨le_rfl, Real.one_lt_exp_iff.mpr zero_lt_one⟩
  by_cases hint : ∃ m : ℤ, w * Real.log t = m
  · obtain ⟨m, hm⟩ := hint
    have htw : t ^ w = Real.exp m * 1 := by
      rw [Real.rpow_def_of_pos ht, mul_comm (Real.log t) w, hm, mul_one]
    rw [kantorovichExpSeries_eq_of_int hχ hf ht hlim hw ⟨m, hm⟩, hχ0 1 h1_mem, htw,
      psiMinus_mul_exp_zpow χ zero_lt_one m, hpsi 1 h1_mem, zero_add, add_assoc]
  · exact (kantorovichExpSeries_eq_of_chi_zero_of_not_int hχ hf ht hlim hw hint
      (fun u hu ↦ hχ0 u (Ioo_subset_Ico_self hu))
      (fun u hu ↦ hpsi u (Ioo_subset_Ico_self hu))).symm

/-- Equivalence `(ii) ↔ (iii)` on $[1, e)$ when $\chi = 0$ on $[1, e)$: $\psi_\chi^-(u) = \alpha$
on $[1, e)$ if and only if $\psi_\chi^+(u) = 1 - \alpha$ on $[1, e)$. -/
theorem psiMinus_eq_iff_psiPlus_eq_on_Ico {χ : ℝ → ℝ} (hχ : IsExpSamplingKernel χ)
    (hχ0 : ∀ u ∈ Ico (1 : ℝ) (Real.exp 1), χ u = 0) (α : ℝ) :
    (∀ u ∈ Ico (1 : ℝ) (Real.exp 1), psiMinus χ u = α) ↔
      (∀ u ∈ Ico (1 : ℝ) (Real.exp 1), psiPlus χ u = 1 - α) := by
  have hχ1 : χ 1 = 0 := hχ0 1 ⟨le_rfl, Real.one_lt_exp_iff.mpr zero_lt_one⟩
  refine ⟨fun h u hu ↦ ?_, fun h u hu ↦ ?_⟩
  · linarith [psiPlus_add_psiMinus_of_mem_Ico hχ hχ1 hu, h u hu]
  · linarith [psiPlus_add_psiMinus_of_mem_Ico hχ hχ1 hu, h u hu]

/-- Full $w \to \infty$ jump-convergence characterization (`(i) ↔ (ii)`): for $t \in (0, \infty)
\setminus \{1\}$ a non-removable jump discontinuity of $f$ and $\chi = 0$ on $[1, e)$,
$(I_w^\chi f)(t) \to \alpha f(t+0) + (1 - \alpha) f(t-0)$ as $w \to \infty$ if and only if
$\psi_\chi^-(u) = \alpha$ for every $u \in [1, e)$. -/
theorem tendsto_atTop_iff_psiMinus_eq_on_Ico
    {χ f : ℝ → ℝ} (hχ : IsExpSamplingKernel χ) (hf : IsBoundedMeasurableSignal f)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≠ 1) (hjump : HasNonRemovableJumpAt f t) (α : ℝ)
    (hχ0 : ∀ u ∈ Ico (1 : ℝ) (Real.exp 1), χ u = 0) :
    Tendsto (fun w : ℝ ↦ kantorovichExpSeries χ w f t) atTop
        (𝓝 (α * rightLim f t + (1 - α) * leftLim f t)) ↔
      ∀ u ∈ Ico (1 : ℝ) (Real.exp 1), psiMinus χ u = α := by
  refine ⟨fun h u hu ↦ ?_, tendsto_kantorovichExpSeries_of_psiMinus_eq_const hχ hf ht hjump.1 hχ0⟩
  rcases eq_or_lt_of_le hu.1 with rfl | hu1
  · have hχ1 : χ 1 = 0 := hχ0 1 ⟨le_rfl, Real.one_lt_exp_iff.mpr zero_lt_one⟩
    have hle : intLogFilter t ≤ atTop := by rw [intLogFilter_def]; exact inf_le_left
    have hint0 := h.mono_left hle
    have hint : Tendsto (fun w : ℝ ↦ kantorovichExpSeries χ w f t) (intLogFilter t)
        (𝓝 ((χ 1 + α) * rightLim f t + (1 - α - χ 1) * leftLim f t)) := by
      simpa [hχ1] using hint0
    exact (tendsto_intLogFilter_iff_psiMinus_one_eq hχ hf ht hjump α).mp hint
  · have hle : nonIntLogFilter t ≤ atTop := by rw [nonIntLogFilter_def]; exact inf_le_left
    have hnint := h.mono_left hle
    exact (tendsto_nonIntLogFilter_iff_psiMinus_eq hχ hf ht ht1 hjump α
      (fun v hv ↦ hχ0 v (Ioo_subset_Ico_self hv))).mp hnint u ⟨hu1, hu.2⟩

/-- Full $w \to \infty$ jump-convergence characterization (`(i) ↔ (iii)`): for $t \in (0, \infty)
\setminus \{1\}$ a non-removable jump discontinuity of $f$ and $\chi = 0$ on $[1, e)$,
$(I_w^\chi f)(t) \to \alpha f(t+0) + (1 - \alpha) f(t-0)$ as $w \to \infty$ if and only if
$\psi_\chi^+(u) = 1 - \alpha$ for every $u \in [1, e)$. -/
theorem tendsto_atTop_iff_psiPlus_eq_on_Ico
    {χ f : ℝ → ℝ} (hχ : IsExpSamplingKernel χ) (hf : IsBoundedMeasurableSignal f)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≠ 1) (hjump : HasNonRemovableJumpAt f t) (α : ℝ)
    (hχ0 : ∀ u ∈ Ico (1 : ℝ) (Real.exp 1), χ u = 0) :
    Tendsto (fun w : ℝ ↦ kantorovichExpSeries χ w f t) atTop
        (𝓝 (α * rightLim f t + (1 - α) * leftLim f t)) ↔
      ∀ u ∈ Ico (1 : ℝ) (Real.exp 1), psiPlus χ u = 1 - α :=
  (tendsto_atTop_iff_psiMinus_eq_on_Ico hχ hf ht ht1 hjump α hχ0).trans
    (psiMinus_eq_iff_psiPlus_eq_on_Ico hχ hχ0 α)

private noncomputable def truncKernelBelowOne (χ : ℝ → ℝ) (u : ℝ) : ℝ :=
  if u < 1 then χ u else 0

private theorem psiMinus_eq_tsum_truncKernelBelowOne (χ : ℝ → ℝ) {u : ℝ} (hu : 0 < u) :
    psiMinus χ u = ∑' k : ℤ, truncKernelBelowOne χ (u * Real.exp (-k)) := by
  rw [psiMinus_eq_tsum_ite]
  congr 1
  ext k
  dsimp [truncKernelBelowOne]
  have hiff : u * Real.exp (-k) < 1 ↔ Real.log u < (k : ℝ) := by
    rw [← Real.log_lt_log_iff (mul_pos hu (Real.exp_pos _)) zero_lt_one,
      Real.log_mul hu.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_one]
    constructor <;> intro h <;> linarith
  simp [hiff]

private theorem continuousOn_truncKernelBelowOne {χ : ℝ → ℝ}
    (hχ1 : χ 1 = 0) (hcont : ContinuousOn χ (Ioi 0)) :
    ContinuousOn (truncKernelBelowOne χ) (Ioi 0) := by
  refine continuousOn_of_forall_continuousAt fun u hu ↦ ?_
  have hu_pos : 0 < u := mem_Ioi.mp hu
  rcases lt_trichotomy u 1 with hlt | rfl | hgt
  · have hcat : ContinuousAt χ u := hcont.continuousAt (Ioi_mem_nhds hu_pos)
    have heq : truncKernelBelowOne χ =ᶠ[𝓝 u] χ := by
      filter_upwards [Iio_mem_nhds hlt] with v hv
      have hv' : v < 1 := hv
      simp [truncKernelBelowOne, hv']
    exact hcat.congr heq.symm
  · have hcat : ContinuousAt χ 1 := hcont.continuousAt (Ioi_mem_nhds zero_lt_one)
    rw [Metric.continuousAt_iff] at hcat ⊢
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := hcat ε hε
    refine ⟨δ, hδ_pos, fun v hv ↦ ?_⟩
    have hv' := hδ hv; rw [Real.dist_eq, hχ1, sub_zero] at hv'
    have h0 : truncKernelBelowOne χ 1 = 0 := by simp [truncKernelBelowOne]
    rw [Real.dist_eq, h0, sub_zero]; dsimp [truncKernelBelowOne]
    split_ifs
    · exact hv'
    · simpa using hε
  · have heq : truncKernelBelowOne χ =ᶠ[𝓝 u] 0 := by
      filter_upwards [Ioi_mem_nhds hgt] with v hv
      have hnl : ¬ v < 1 := hv.not_gt
      simp [truncKernelBelowOne, hnl]
    exact continuousAt_const.congr heq.symm

private theorem continuous_psiMinus_comp_exp {χ : ℝ → ℝ} (hχ : IsExpSamplingKernel χ)
    (hχ1 : χ 1 = 0) (hcont : ContinuousOn χ (Ioi 0)) :
    Continuous (fun x : ℝ ↦ psiMinus χ (Real.exp x)) := by
  rw [continuous_iff_continuousAt]; intro x₀
  obtain ⟨ν, hν_pos, hν_lt⟩ := hχ.exists_moment_lt_top
  let Mν : ℝ := (expAbsMoment ν χ).toReal
  let R : ℝ := |x₀| + 1
  have hx₀_mem : Icc (-R) R ∈ 𝓝 x₀ :=
    Icc_mem_nhds (by dsimp [R]; linarith [neg_abs_le x₀]) (by dsimp [R]; linarith [le_abs_self x₀])
  let F : ℕ → ℝ → ℝ := fun N x ↦
    ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), truncKernelBelowOne χ (Real.exp x * Real.exp (-k))
  have htrunc_cont : ContinuousOn (truncKernelBelowOne χ) (Ioi 0) :=
    continuousOn_truncKernelBelowOne hχ1 hcont
  have hF_cont : ∀ N : ℕ, ContinuousOn (F N) (Icc (-R) R) := fun N ↦
    continuousOn_finsetSum _ fun k _ ↦
      htrunc_cont.comp (by fun_prop : Continuous fun x ↦ Real.exp x * Real.exp (-k)).continuousOn
        fun x _ ↦ mul_pos (Real.exp_pos x) (Real.exp_pos _)
  have hunif : TendstoUniformlyOn F (fun x : ℝ ↦ psiMinus χ (Real.exp x)) atTop (Icc (-R) R) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    have hdecay : Tendsto (fun N : ℕ ↦ (((N : ℝ) - R) ^ ν)⁻¹ * Mν) atTop (𝓝 0) := by
      have hsub : Tendsto (fun N : ℕ ↦ (N : ℝ) - R) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      simpa [zero_mul] using
        (tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop hν_pos).comp hsub)).mul
          tendsto_const_nhds
    filter_upwards [(tendsto_order.mp hdecay).2 ε hε,
      tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (R + 1))] with N hN_ε hN_R x hx
    have hNR_pos : 0 < (N : ℝ) - R := by linarith
    let S : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
    let a : ℤ → ℝ := fun k ↦ truncKernelBelowOne χ (Real.exp x * Real.exp (-k))
    have ha_sum : Summable a := by
      refine Summable.of_norm_bounded (hχ.summable_abs (Real.exp_pos x)) fun k ↦ ?_
      simp only [Real.norm_eq_abs, a, truncKernelBelowOne]; rw [mul_comm (Real.exp x)]
      split_ifs
      · exact le_rfl
      · simp
    have hS_sum : Summable (fun k : ℤ ↦ if k ∈ S then a k else 0) :=
      summable_of_ne_finset_zero (s := S) fun k hk ↦ by simp [hk]
    have hF_eq : F N x = ∑' k : ℤ, if k ∈ S then a k else 0 := by
      dsimp [F]; rw [tsum_eq_sum (s := S) (fun k hk ↦ by simp [hk])]
      exact Finset.sum_congr rfl fun k hk ↦ by simp [hk, a]
    have hpsi_eq : psiMinus χ (Real.exp x) - F N x = ∑' k : ℤ, if k ∈ S then 0 else a k := by
      rw [psiMinus_eq_tsum_truncKernelBelowOne χ (Real.exp_pos x), hF_eq, ← ha_sum.tsum_sub hS_sum]
      congr 1; ext k; split_ifs <;> ring
    have htail_sum : Summable (fun k : ℤ ↦ if k ∈ S then (0 : ℝ) else a k) :=
      (ha_sum.sub hS_sum).congr fun k ↦ by split_ifs <;> ring
    let c : ℝ := (((N : ℝ) - R) ^ ν)⁻¹
    have hc_pos : 0 < c := inv_pos.mpr (Real.rpow_pos_of_pos hNR_pos ν)
    have hdom_sum : Summable (fun k : ℤ ↦
        c * (|χ (Real.exp (-k) * Real.exp x)| * |(k : ℝ) - Real.log (Real.exp x)| ^ ν)) :=
      (summable_abs_mul_rpow_of_expAbsMoment_lt_top hν_lt (Real.exp_pos x)).mul_left c
    have hterm_le : ∀ k : ℤ,
        ‖if k ∈ S then (0 : ℝ) else a k‖ ≤
          c * (|χ (Real.exp (-k) * Real.exp x)| * |(k : ℝ) - Real.log (Real.exp x)| ^ ν) := by
      intro k
      by_cases hkS : k ∈ S
      · simp only [hkS, ↓reduceIte, norm_zero]; positivity
      · simp only [hkS, ↓reduceIte, Real.norm_eq_abs, Real.log_exp]
        have hk_out : (N : ℝ) < |(k : ℝ)| := by
          simp only [S, Finset.mem_Icc, not_and_or, not_le] at hkS
          rcases hkS with hlt | hgt
          · have h1 : (k : ℝ) < -(N : ℝ) := by exact_mod_cast hlt
            rw [abs_of_neg (by linarith)]; linarith
          · have h1 : (N : ℝ) < (k : ℝ) := by exact_mod_cast hgt
            rw [abs_of_pos ((Nat.cast_nonneg N).trans_lt h1)]; exact h1
        have hx_abs : |x| ≤ R := abs_le.mpr hx
        have hkx_ge : (N : ℝ) - R ≤ |(k : ℝ) - x| := by
          have htri : |(k : ℝ)| ≤ |(k : ℝ) - x| + |x| := by simpa using abs_add_le ((k : ℝ) - x) x
          linarith
        have h1_le : 1 ≤ c * |(k : ℝ) - x| ^ ν := by
          dsimp [c]
          have hpos_rpow : 0 < ((N : ℝ) - R) ^ ν := Real.rpow_pos_of_pos hNR_pos ν
          rw [← inv_mul_cancel₀ hpos_rpow.ne', mul_le_mul_iff_right₀ (inv_pos.mpr hpos_rpow)]
          exact Real.rpow_le_rpow hNR_pos.le hkx_ge hν_pos.le
        have ha_le : |a k| ≤ |χ (Real.exp (-k) * Real.exp x)| := by
          dsimp [a, truncKernelBelowOne]; rw [mul_comm (Real.exp x)]
          split_ifs
          · exact le_rfl
          · simp
        calc
          |a k| ≤ |χ (Real.exp (-k) * Real.exp x)| * 1 := by rw [mul_one]; exact ha_le
          _ ≤ |χ (Real.exp (-k) * Real.exp x)| * (c * |(k : ℝ) - x| ^ ν) :=
            mul_le_mul_of_nonneg_left h1_le (abs_nonneg _)
          _ = c * (|χ (Real.exp (-k) * Real.exp x)| * |(k : ℝ) - x| ^ ν) := by ring
    rw [Real.dist_eq, hpsi_eq]
    calc
      |∑' k : ℤ, if k ∈ S then (0 : ℝ) else a k|
          ≤ ∑' k : ℤ, ‖if k ∈ S then (0 : ℝ) else a k‖ := norm_tsum_le_tsum_norm htail_sum.norm
      _ ≤ ∑' k : ℤ,
            c * (|χ (Real.exp (-k) * Real.exp x)| * |(k : ℝ) - Real.log (Real.exp x)| ^ ν) :=
        htail_sum.norm.tsum_le_tsum hterm_le hdom_sum
      _ = c * ∑' k : ℤ,
            |χ (Real.exp (-k) * Real.exp x)| * |(k : ℝ) - Real.log (Real.exp x)| ^ ν :=
        tsum_mul_left
      _ ≤ c * Mν :=
        mul_le_mul_of_nonneg_left (tsum_abs_mul_rpow_le_toReal hν_lt (Real.exp_pos x)) hc_pos.le
      _ < ε := hN_ε
  exact (hunif.continuousOn (Frequently.of_forall hF_cont)).continuousAt hx₀_mem

private theorem integral_Ioo_chi_eq_intervalIntegral_psiMinus
    {χ : ℝ → ℝ} (hχ : IsExpSamplingKernel χ) (k : ℤ) :
    (∫ u in Ioo (0 : ℝ) 1,
        (χ u : ℂ) * (u : ℂ) ^ (2 * (k : ℂ) * Real.pi * Complex.I) / (u : ℂ)) =
      ∫ x in (0 : ℝ)..1,
        Complex.exp (2 * (k : ℂ) * Real.pi * Complex.I * x) * (psiMinus χ (Real.exp x) : ℂ) := by
  let s : ℂ := 2 * (k : ℂ) * Real.pi * Complex.I
  let χ₀ : ℝ → ℝ := truncKernelBelowOne χ
  let H₀ : ℝ → ℂ := fun y ↦ (χ₀ (Real.exp y) : ℂ) * Complex.exp (s * y)
  have hs_re : ∀ y : ℝ, (s * (y : ℂ)).re = 0 := fun y ↦ by simp [s, mul_assoc]
  have hnorm_exp : ∀ y : ℝ, ‖Complex.exp (s * y)‖ = 1 := fun y ↦ by
    rw [Complex.norm_exp, hs_re y, Real.exp_zero]
  have hχ₀_comp_eq : (fun y : ℝ ↦ χ₀ (Real.exp y)) =
      (Iio (0 : ℝ)).indicator (fun y : ℝ ↦ χ (Real.exp y)) := by
    ext y; simp [χ₀, truncKernelBelowOne, Set.indicator, Real.exp_lt_one_iff]
  have hχ₀_int : Integrable (fun y : ℝ ↦ χ₀ (Real.exp y)) volume := by
    rw [hχ₀_comp_eq]; exact hχ.integrable_comp_exp.indicator measurableSet_Iio
  have hH₀_int : Integrable H₀ volume := by
    refine ⟨hχ₀_int.ofReal.1.mul (by fun_prop), ?_⟩
    refine hχ₀_int.norm.hasFiniteIntegral.mono' (Eventually.of_forall fun y ↦ ?_)
    dsimp [H₀]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hnorm_exp y, mul_one]
  have hIoo_eq :
      (∫ u in Ioo (0 : ℝ) 1, (χ u : ℂ) * (u : ℂ) ^ s / (u : ℂ)) = ∫ y : ℝ, H₀ y := by
    have hmellin_conv : MellinConvergent (fun u : ℝ ↦ (χ₀ u : ℂ)) s := by
      have hconv0 := hχ.memMellinSpace_zero.mellinConvergent_add_mul_I (2 * (k : ℝ) * Real.pi)
      have hs_eq : ((0 : ℝ) : ℂ) + ↑(2 * (k : ℝ) * Real.pi) * Complex.I = s := by
        dsimp [s]; push_cast; ring
      rw [hs_eq] at hconv0
      have hind : (fun u : ℝ ↦ (u : ℂ) ^ (s - 1) • (χ₀ u : ℂ)) =
          (Iio (1 : ℝ)).indicator (fun u : ℝ ↦ (u : ℂ) ^ (s - 1) • (χ u : ℂ)) := by
        ext u
        by_cases hu1 : u < 1 <;> simp [χ₀, truncKernelBelowOne, Set.indicator, mem_Iio, hu1]
      change IntegrableOn (fun u : ℝ ↦ (u : ℂ) ^ (s - 1) • (χ₀ u : ℂ)) (Ioi 0) volume
      rw [hind]; exact hconv0.indicator measurableSet_Iio
    have hmellin_eq : mellin (fun u : ℝ ↦ (χ₀ u : ℂ)) s = ∫ y : ℝ, H₀ y := by
      rw [mellin, ← integral_comp_exp]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp [H₀]
      have hlog : Complex.log (Real.exp y : ℂ) = (y : ℂ) := by
        rw [← Complex.ofReal_log (Real.exp_pos y).le, Real.log_exp]
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos y).ne'), hlog,
        Complex.ofReal_exp, ← mul_assoc, ← Complex.exp_add]
      have hexp_eq : (y : ℂ) + (y : ℂ) * (s - 1) = s * (y : ℂ) := by ring
      rw [hexp_eq, mul_comm]
    rw [← hmellin_eq, mellin]
    have hsplit_set : Ioi (0 : ℝ) = Ioc (0 : ℝ) 1 ∪ Ioi (1 : ℝ) :=
      (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    rw [hsplit_set, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hmellin_conv.mono_set Ioc_subset_Ioi_self)
      (hmellin_conv.mono_set (Ioi_subset_Ioi zero_le_one))]
    have hzero_Ioi : (∫ u in Ioi (1 : ℝ), (u : ℂ) ^ (s - 1) • (χ₀ u : ℂ)) = 0 := by
      have hcongr : EqOn (fun u : ℝ ↦ (u : ℂ) ^ (s - 1) • (χ₀ u : ℂ)) 0 (Ioi 1) := fun u hu ↦ by
        simp [χ₀, truncKernelBelowOne, (mem_Ioi.mp hu).not_gt]
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr]; simp
    rw [hzero_Ioi, add_zero, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hu0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.1.ne'
    simp only [χ₀, truncKernelBelowOne, hu.2, ↓reduceIte, smul_eq_mul]
    rw [Complex.cpow_sub _ _ hu0, Complex.cpow_one]; ring
  rw [hIoo_eq]
  have hdecomp : (∫ y : ℝ, H₀ y) = ∑' n : ℤ, ∫ x in Ioc (0 : ℝ) 1, H₀ (x + n) := by
    rw [← hH₀_int.hasSum_intervalIntegral_comp_add_int.tsum_eq]
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
  rw [hdecomp]
  have hF_int : ∀ n : ℤ, Integrable (fun x : ℝ ↦ H₀ (x + n)) (volume.restrict (Ioc 0 1)) :=
    fun n ↦ (hH₀_int.comp_add_right (n : ℝ)).integrableOn
  have hF_sum : Summable (fun n : ℤ ↦ ∫ x in Ioc (0 : ℝ) 1, ‖H₀ (x + n)‖) := by
    simpa [intervalIntegral.integral_of_le zero_le_one] using
      hH₀_int.norm.hasSum_intervalIntegral_comp_add_int.summable
  rw [integral_tsum_of_summable_integral_norm hF_int hF_sum]
  have hinner : ∀ x : ℝ, (∑' n : ℤ, H₀ (x + n)) =
      Complex.exp (s * x) * (psiMinus χ (Real.exp x) : ℂ) := by
    intro x
    have hper : ∀ n : ℤ, H₀ (x + n) = (χ₀ (Real.exp (x + n)) : ℂ) * Complex.exp (s * x) := by
      intro n; dsimp [H₀]; congr 1
      have harg : s * ↑(x + (n : ℝ)) = s * x + ↑(n * k) * (2 * Real.pi * Complex.I) := by
        push_cast [s]; ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    simp_rw [hper, tsum_mul_right]
    rw [← (Equiv.neg ℤ).tsum_eq]
    have hrew : (fun m : ℤ ↦ (χ₀ (Real.exp (x + ↑((Equiv.neg ℤ) m))) : ℂ)) =
        fun m : ℤ ↦ (χ₀ (Real.exp x * Real.exp (-m)) : ℂ) := by
      ext m; simp only [Equiv.neg_apply]; rw [Int.cast_neg, Real.exp_add]
    rw [hrew, ← Complex.ofReal_tsum, ← psiMinus_eq_tsum_truncKernelBelowOne χ (Real.exp_pos x),
      mul_comm]
  simp_rw [hinner, ← intervalIntegral.integral_of_le zero_le_one]; rfl

/-- Mellin–Fourier characterization `(ii) ↔ (iv)`: for an exponential sampling kernel $\chi$
continuous on $(0, \infty)$ and vanishing on $[1, e)$, $\psi_\chi^-(u) = \alpha$ for every
$u \in [1, e)$ if and only if $\int_0^1 \chi(u) u^{2 k \pi i}\,\frac{du}{u}$ equals $\alpha$ for
$k = 0$ and $0$ for $k \ne 0$. -/
theorem psiMinus_eq_on_Ico_iff_integral_Ioo_eq
    {χ : ℝ → ℝ} (hχ : IsExpSamplingKernel χ)
    (hχ0 : ∀ u ∈ Ico (1 : ℝ) (Real.exp 1), χ u = 0)
    (hcont : ContinuousOn χ (Ioi 0)) (α : ℝ) :
    (∀ u ∈ Ico (1 : ℝ) (Real.exp 1), psiMinus χ u = α) ↔
      ∀ k : ℤ,
        (∫ u in Ioo (0 : ℝ) 1,
          (χ u : ℂ) * (u : ℂ) ^ (2 * (k : ℂ) * Real.pi * Complex.I) / (u : ℂ)) =
          if k = 0 then (α : ℂ) else 0 := by
  have hχ1 : χ 1 = 0 := hχ0 1 ⟨le_rfl, Real.one_lt_exp_iff.mpr zero_lt_one⟩
  let g : ℝ → ℂ := fun x ↦ (psiMinus χ (Real.exp x) : ℂ)
  have hg_cont : Continuous g :=
    Complex.continuous_ofReal.comp (continuous_psiMinus_comp_exp hχ hχ1 hcont)
  have hg01 : g 0 = g 1 := by
    dsimp [g]; congr 1
    have h1 : Real.exp 1 = Real.exp (1 : ℤ) * Real.exp 0 := by simp
    rw [h1, psiMinus_mul_exp_zpow χ (Real.exp_pos 0) 1]
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  let P : C(AddCircle (1 : ℝ), ℂ) :=
    ⟨AddCircle.liftIco (1 : ℝ) 0 g, AddCircle.liftIco_zero_continuous hg01 hg_cont.continuousOn⟩
  have hcoeff : ∀ m : ℤ, fourierCoeff P m =
      ∫ u in Ioo (0 : ℝ) 1,
        (χ u : ℂ) * (u : ℂ) ^ (2 * ((-m : ℤ) : ℂ) * Real.pi * Complex.I) / (u : ℂ) := by
    intro m
    change fourierCoeff (AddCircle.liftIco (1 : ℝ) 0 g) m = _
    rw [fourierCoeff_liftIco_eq, fourierCoeffOn_eq_integral,
      integral_Ioo_chi_eq_intervalIntegral_psiMinus hχ (-m)]
    simp only [zero_add, sub_zero, one_div, inv_one, one_smul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [fourier_coe_apply]; simp only [smul_eq_mul]; congr 1; push_cast; ring_nf
  constructor
  · intro hpsi k
    rw [integral_Ioo_chi_eq_intervalIntegral_psiMinus hχ k]
    have hcongr :
        (∫ x in (0 : ℝ)..1,
          Complex.exp (2 * (k : ℂ) * Real.pi * Complex.I * x) * (psiMinus χ (Real.exp x) : ℂ)) =
        ∫ x in (0 : ℝ)..1,
          Complex.exp ((2 * (k : ℂ) * Real.pi * Complex.I) * x) * (α : ℂ) := by
      refine intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun x hx ↦ ?_
      exact congrArg _ (congrArg _
        (hpsi _ ⟨(Real.one_lt_exp_iff.mpr hx.1).le, Real.exp_lt_exp.mpr hx.2⟩))
    rw [hcongr, intervalIntegral.integral_mul_const]
    by_cases hk : k = 0
    · subst hk; simp
    · simp only [hk, ↓reduceIte]
      let s : ℂ := 2 * (k : ℂ) * Real.pi * Complex.I
      have hs_ne : s ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (Int.cast_ne_zero.mpr hk))
          (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
      change (∫ x in (0 : ℝ)..1, Complex.exp (s * x)) * (α : ℂ) = 0
      rw [integral_exp_mul_complex hs_ne]
      have hs1 : s * 1 = (k : ℂ) * (2 * Real.pi * Complex.I) := by dsimp [s]; ring
      rw [Complex.ofReal_one, Complex.ofReal_zero, hs1, Complex.exp_int_mul_two_pi_mul_I,
        mul_zero, Complex.exp_zero, sub_self, zero_div, zero_mul]
  · intro hiv u hu
    have hu_pos : 0 < u := zero_lt_one.trans_le hu.1
    let x : ℝ := Real.log u
    have hx_Ico : x ∈ Ico (0 : ℝ) 1 :=
      ⟨Real.log_nonneg hu.1, (Real.log_lt_iff_lt_exp hu_pos).mpr hu.2⟩
    have hcoeff_eq : fourierCoeff P = fun m : ℤ ↦ if m = 0 then (α : ℂ) else 0 := by
      ext m; rw [hcoeff m, hiv (-m)]; by_cases hm : m = 0 <;> simp [hm]
    have hsum_coeff : Summable (fourierCoeff P) := by
      rw [hcoeff_eq]
      exact summable_of_ne_finset_zero (s := {0}) fun m hm ↦ by simp at hm; simp [hm]
    have hpt := has_pointwise_sum_fourier_series_of_summable hsum_coeff (x : AddCircle (1 : ℝ))
    have hPx : P (x : AddCircle (1 : ℝ)) = (α : ℂ) := by
      rw [← hpt.tsum_eq]; simp_rw [hcoeff_eq]
      have hite : (fun m : ℤ ↦ (if m = 0 then (α : ℂ) else 0) •
          fourier m (x : AddCircle (1 : ℝ))) =
          fun m : ℤ ↦ if m = 0 then (α : ℂ) else 0 := by
        ext m; split_ifs with hm <;> simp [hm]
      rw [hite, tsum_ite_eq]
    have hPx_eval : P (x : AddCircle (1 : ℝ)) = (psiMinus χ u : ℂ) := by
      change AddCircle.liftIco (1 : ℝ) 0 g (x : AddCircle (1 : ℝ)) = _
      rw [AddCircle.liftIco_zero_coe_apply hx_Ico]; dsimp [g, x]; rw [Real.exp_log hu_pos]
    exact Complex.ofReal_inj.mp (hPx_eval.symm.trans hPx)

/-- Complementary Mellin–Fourier characterization `(iv) ↔ (v)`: for any exponential sampling
kernel $\chi$, $\int_0^1 \chi(u) u^{2 k \pi i}\,\frac{du}{u} = \alpha \delta_{k, 0}$ for all
$k \in \mathbb{Z}$ if and only if $\int_1^\infty \chi(u) u^{2 k \pi i}\,\frac{du}{u} =
(1 - \alpha) \delta_{k, 0}$ for all $k \in \mathbb{Z}$. -/
theorem integral_Ioo_eq_iff_integral_Ioi_eq
    {χ : ℝ → ℝ} (hχ : IsExpSamplingKernel χ) (α : ℝ) :
    (∀ k : ℤ,
      (∫ u in Ioo (0 : ℝ) 1,
        (χ u : ℂ) * (u : ℂ) ^ (2 * (k : ℂ) * Real.pi * Complex.I) / (u : ℂ)) =
        if k = 0 then (α : ℂ) else 0) ↔
    (∀ k : ℤ,
      (∫ u in Ioi (1 : ℝ),
        (χ u : ℂ) * (u : ℂ) ^ (2 * (k : ℂ) * Real.pi * Complex.I) / (u : ℂ)) =
        if k = 0 then 1 - (α : ℂ) else 0) := by
  have hsum : ∀ k : ℤ,
      (∫ u in Ioo (0 : ℝ) 1,
          (χ u : ℂ) * (u : ℂ) ^ (2 * (k : ℂ) * Real.pi * Complex.I) / (u : ℂ)) +
        (∫ u in Ioi (1 : ℝ),
          (χ u : ℂ) * (u : ℂ) ^ (2 * (k : ℂ) * Real.pi * Complex.I) / (u : ℂ)) =
        if k = 0 then 1 else 0 := by
    intro k
    let s : ℂ := 2 * (k : ℂ) * Real.pi * Complex.I
    let F : ℝ → ℂ := fun u ↦ (χ u : ℂ) * (u : ℂ) ^ s / (u : ℂ)
    have hconv : MellinConvergent (fun u : ℝ ↦ (χ u : ℂ)) s := by
      have h0 := hχ.memMellinSpace_zero.mellinConvergent_add_mul_I (2 * (k : ℝ) * Real.pi)
      have hs_eq : ((0 : ℝ) : ℂ) + ↑(2 * (k : ℝ) * Real.pi) * Complex.I = s := by
        dsimp [s]
        push_cast
        ring
      rwa [hs_eq] at h0
    have hcongr_F : EqOn (fun u : ℝ ↦ (u : ℂ) ^ (s - 1) • (χ u : ℂ)) F (Ioi 0) := by
      intro u hu
      have hu0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mem_Ioi.mp hu).ne'
      simp only [F, smul_eq_mul]
      rw [Complex.cpow_sub _ _ hu0, Complex.cpow_one]
      ring
    have hF_int : IntegrableOn F (Ioi 0) volume :=
      hconv.congr_fun hcongr_F measurableSet_Ioi
    have hmellin_F : mellin (fun u : ℝ ↦ (χ u : ℂ)) s = ∫ u in Ioi (0 : ℝ), F u := by
      rw [mellin]
      exact setIntegral_congr_fun measurableSet_Ioi hcongr_F
    have hsplit_set : Ioi (0 : ℝ) = Ioc (0 : ℝ) 1 ∪ Ioi (1 : ℝ) :=
      (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    rw [← hχ.mellin_two_pi_int_mul_I k]
    change (∫ u in Ioo (0 : ℝ) 1, F u) + (∫ u in Ioi (1 : ℝ), F u) =
      mellin (fun u : ℝ ↦ (χ u : ℂ)) s
    rw [hmellin_F, hsplit_set, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hF_int.mono_set Ioc_subset_Ioi_self) (hF_int.mono_set (Ioi_subset_Ioi zero_le_one)),
      integral_Ioc_eq_integral_Ioo]
  refine ⟨fun h k ↦ ?_, fun h k ↦ ?_⟩
  · have hk := hsum k
    rw [h k] at hk
    split_ifs at hk ⊢ <;> linear_combination hk
  · have hk := hsum k
    rw [h k] at hk
    split_ifs at hk ⊢ <;> linear_combination hk

/-- At any removable jump discontinuity $t > 0$ with common one-sided limit $\ell$, the Kantorovich
exponential sampling series $(I_w^\chi f)(t)$ converges to $\ell$ as $w \to \infty$. -/
theorem tendsto_kantorovichExpSeries_of_removableJump
    {χ f : ℝ → ℝ} (hχ : IsExpSamplingKernel χ) (hf : IsBoundedMeasurableSignal f)
    {t ℓ : ℝ} (ht : 0 < t) (hrem : HasRemovableJumpAt f t ℓ) :
    Tendsto (fun w : ℝ ↦ kantorovichExpSeries χ w f t) atTop (𝓝 ℓ) := by
  have hlim := hrem.hasOneSidedLimitsAt
  have hj := tendsto_kantorovichExpSeries_jumpRemainder hχ hf ht hlim
  have h0ℓ : (0 : ℝ) + ℓ = ℓ := zero_add ℓ
  rw [← h0ℓ]
  refine (hj.add_const ℓ).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with w hw
  by_cases hint : ∃ m : ℤ, w * Real.log t = m
  · rw [kantorovichExpSeries_eq_of_int hχ hf ht hlim hw hint, hrem.leftLim_eq, hrem.rightLim_eq]
    ring
  · rw [kantorovichExpSeries_eq_of_not_int hχ hf ht hlim hw hint, hrem.leftLim_eq,
      hrem.rightLim_eq]
    ring

/-- Convergence along `intLogFilter t` at a removable jump discontinuity $t > 0$ with common
one-sided limit $\ell$. -/
theorem tendsto_kantorovichExpSeries_intLogFilter_of_removableJump
    {χ f : ℝ → ℝ} (hχ : IsExpSamplingKernel χ) (hf : IsBoundedMeasurableSignal f)
    {t ℓ : ℝ} (ht : 0 < t) (hrem : HasRemovableJumpAt f t ℓ) :
    Tendsto (fun w : ℝ ↦ kantorovichExpSeries χ w f t) (intLogFilter t) (𝓝 ℓ) := by
  have hle : intLogFilter t ≤ atTop := by rw [intLogFilter_def]; exact inf_le_left
  exact (tendsto_kantorovichExpSeries_of_removableJump hχ hf ht hrem).mono_left hle

/-- Convergence along `nonIntLogFilter t` at a removable jump discontinuity $t > 0$ with common
one-sided limit $\ell$. -/
theorem tendsto_kantorovichExpSeries_nonIntLogFilter_of_removableJump
    {χ f : ℝ → ℝ} (hχ : IsExpSamplingKernel χ) (hf : IsBoundedMeasurableSignal f)
    {t ℓ : ℝ} (ht : 0 < t) (hrem : HasRemovableJumpAt f t ℓ) :
    Tendsto (fun w : ℝ ↦ kantorovichExpSeries χ w f t) (nonIntLogFilter t) (𝓝 ℓ) := by
  have hle : nonIntLogFilter t ≤ atTop := by rw [nonIntLogFilter_def]; exact inf_le_left
  exact (tendsto_kantorovichExpSeries_of_removableJump hχ hf ht hrem).mono_left hle

end Papers.arxiv_2102_04398
