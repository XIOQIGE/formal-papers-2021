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

public import Mathlib.Analysis.MellinTransform

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Exponential Sampling Kernels, Kantorovich Series, and Pointwise Convergence

This module formalizes the foundational function spaces, exponential sampling kernels,
algebraic and absolute moments, classical and Kantorovich exponential sampling series, and
pointwise convergence at points of continuity under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2102_04398.MemMellinSpace`,
  `Papers.arxiv_2102_04398.mellinSpaceNorm`,
  `Papers.arxiv_2102_04398.IsMellinBandLimited`: the weighted Mellin–Lebesgue space $X_c$
  with norm $\int_0^\infty |f(v)| v^{c-1}\,dv$ and Mellin band-limited signals on
  $[-\kappa, \kappa]$.
* `Papers.arxiv_2102_04398.IsBoundedOnPos`,
  `Papers.arxiv_2102_04398.IsBoundedMeasurableSignal`,
  `Papers.arxiv_2102_04398.supNormPos`: bounded Lebesgue-measurable signals on
  $\mathbb{R}^+ = (0, \infty)$ equipped with the supremum norm $\sup_{x > 0} |f(x)|$.
* `Papers.arxiv_2102_04398.expAlgMoment`,
  `Papers.arxiv_2102_04398.expAbsMomentAt`,
  `Papers.arxiv_2102_04398.expAbsMoment`,
  `Papers.arxiv_2102_04398.IsExpSamplingKernel`: algebraic moments $m_\nu(\chi, u)$,
  absolute moments $M_\nu(\chi, u)$ and $M_\nu(\chi)$, exponential sampling kernels, moment
  monotonicity (`expAbsMoment_zero_lt_top`, `exists_sublinear_moment_lt_top`), and the
  Mellin–Poisson kernel identity `IsExpSamplingKernel.mellin_two_pi_int_mul_I`.
* `Papers.arxiv_2102_04398.expSamplingSeries`,
  `Papers.arxiv_2102_04398.kantorovichExpSeries`: the classical exponential sampling series
  $S_w^\chi f$ and the Kantorovich exponential sampling series $I_w^\chi f$.
* `Papers.arxiv_2102_04398.tendsto_kantorovichExpSeries_of_continuousWithinAt`: pointwise
  convergence $(I_w^\chi f)(t) \to f(t)$ as $w \to \infty$ at any point $t \in \mathbb{R}^+$
  of continuity of a bounded measurable signal $f$.

## Source correspondence

* Section 1.1 (`Kantorovich_Sampling.tex`, lines 58–83):
  $X_c$, $\|\cdot\|_{X_c}$, Mellin band-limitedness, equation ``, moments
  $m_\nu(\chi, u)$, $M_\nu(\chi, u)$, $M_\nu(\chi)$, and kernel conditions (i)–(iii).
* Section 1.2 (`Kantorovich_Sampling.tex`, lines 85–93):
  equation `` defining $(I_w^\chi f)(x)$.
* Section 2 (`Kantorovich_Sampling.tex`, lines 166–167):
  pointwise convergence statement in ``.

## Formalization Notes

* In condition (iii) of Section 1.1 (line 81), the source writes
  $M_\nu(\chi, u) = \sup_{u \in \mathbb{R}^+} \sum_{k=-\infty}^{+\infty} |\chi(e^{-k}u)|
  |k - \log u|^\nu < +\infty$, which is a typographical slip for $M_\nu(\chi) < +\infty$
  consistent with line 75 ($M_\nu(\chi) := \sup_{u \in \mathbb{R}^+} M_\nu(\chi, u)$); this is
  formalized via `expAbsMoment ν χ < ⊤`.
-/

public section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace Papers.arxiv_2102_04398

/-! ### Mellin–Lebesgue spaces and Mellin band-limited signals -/

/-- Membership in the Mellin–Lebesgue space $X_c$, requiring that $v \mapsto v^{c-1} f(v)$ is
Lebesgue integrable on $(0, \infty)$. -/
def MemMellinSpace (c : ℝ) (f : ℝ → ℂ) : Prop :=
  MellinConvergent f c

/-- Unfolding lemma for `MemMellinSpace`. -/
theorem memMellinSpace_def (c : ℝ) (f : ℝ → ℂ) :
    MemMellinSpace c f = MellinConvergent f c := by rfl

/-- `MemMellinSpace c f` is equivalent to Bochner integrability of $v \mapsto v^{c-1} f(v)$
on $(0, \infty)$. -/
@[simp]
theorem memMellinSpace_iff_integrableOn {c : ℝ} {f : ℝ → ℂ} :
    MemMellinSpace c f ↔
      IntegrableOn (fun v : ℝ ↦ (v : ℂ) ^ ((c : ℂ) - 1) • f v) (Ioi 0) volume := by
  rfl

/-- Any function in `MemMellinSpace c` is almost everywhere strongly measurable on $(0, \infty)$. -/
theorem MemMellinSpace.aestronglyMeasurable {c : ℝ} {f : ℝ → ℂ} (hf : MemMellinSpace c f) :
    AEStronglyMeasurable f (volume.restrict (Ioi 0)) := by
  have hcont : ContinuousOn (fun v : ℝ ↦ (v : ℂ) ^ (1 - (c : ℂ))) (Ioi 0) :=
    continuousOn_of_forall_continuousAt fun v hv ↦
      Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr (ne_of_gt hv))
  have hmul : AEStronglyMeasurable
      (fun v : ℝ ↦ (v : ℂ) ^ (1 - (c : ℂ)) * ((v : ℂ) ^ ((c : ℂ) - 1) • f v))
      (volume.restrict (Ioi 0)) :=
    (hcont.aestronglyMeasurable measurableSet_Ioi).mul hf.1
  refine hmul.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  have hv0 : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv.ne'
  rw [smul_eq_mul, ← mul_assoc, ← Complex.cpow_add _ _ hv0]
  simp

/-- Real-weight characterization of `MemMellinSpace c f` for functions that are almost everywhere
strongly measurable on $(0, \infty)$. -/
theorem memMellinSpace_iff_integrableOn_norm_mul_rpow {c : ℝ} {f : ℝ → ℂ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi 0))) :
    MemMellinSpace c f ↔
      IntegrableOn (fun v : ℝ ↦ ‖f v‖ * v ^ (c - 1)) (Ioi 0) volume := by
  rw [memMellinSpace_iff_integrableOn,
    mellin_convergent_iff_norm Subset.rfl measurableSet_Ioi hf]
  refine integrableOn_congr_fun (fun v _ ↦ ?_) measurableSet_Ioi
  simp [mul_comm]

/-- Full characterization of `MemMellinSpace c f` in terms of measurability and integrability of
$v \mapsto \|f(v)\| v^{c-1}$ on $(0, \infty)$. -/
theorem memMellinSpace_iff_aestronglyMeasurable_and_integrableOn_norm_mul_rpow
    {c : ℝ} {f : ℝ → ℂ} :
    MemMellinSpace c f ↔
      AEStronglyMeasurable f (volume.restrict (Ioi 0)) ∧
        IntegrableOn (fun v : ℝ ↦ ‖f v‖ * v ^ (c - 1)) (Ioi 0) volume :=
  ⟨fun h ↦ ⟨h.aestronglyMeasurable,
    (memMellinSpace_iff_integrableOn_norm_mul_rpow h.aestronglyMeasurable).mp h⟩,
   fun ⟨hmeas, hint⟩ ↦ (memMellinSpace_iff_integrableOn_norm_mul_rpow hmeas).mpr hint⟩

/-- Membership in `MemMellinSpace c` implies integrability of the real weight
$v \mapsto \|f(v)\| v^{c-1}$ on $(0, \infty)$. -/
theorem MemMellinSpace.integrableOn_norm_mul_rpow {c : ℝ} {f : ℝ → ℂ} (hf : MemMellinSpace c f) :
    IntegrableOn (fun v : ℝ ↦ ‖f v‖ * v ^ (c - 1)) (Ioi 0) volume :=
  (memMellinSpace_iff_integrableOn_norm_mul_rpow hf.aestronglyMeasurable).mp hf

/-- Membership in `MemMellinSpace c` implies convergence of the Mellin transform along the entire
vertical line $s = c + i t$. -/
theorem MemMellinSpace.mellinConvergent_add_mul_I {c : ℝ} {f : ℝ → ℂ}
    (hf : MemMellinSpace c f) (t : ℝ) :
    MellinConvergent f ((c : ℂ) + (t : ℂ) * Complex.I) := by
  rw [MellinConvergent,
    mellin_convergent_iff_norm Subset.rfl measurableSet_Ioi hf.aestronglyMeasurable]
  refine hf.integrableOn_norm_mul_rpow.congr_fun (fun v _ ↦ ?_) measurableSet_Ioi
  simp [mul_comm]

/-- The Mellin–Lebesgue norm $\|f\|_{X_c} = \int_0^\infty \|f(v)\| v^{c-1}\,dv$. -/
noncomputable def mellinSpaceNorm (c : ℝ) (f : ℝ → ℂ) : ℝ :=
  ∫ v in Ioi (0 : ℝ), ‖f v‖ * v ^ (c - 1)

/-- Unfolding lemma for `mellinSpaceNorm`. -/
theorem mellinSpaceNorm_def (c : ℝ) (f : ℝ → ℂ) :
    mellinSpaceNorm c f = ∫ v in Ioi (0 : ℝ), ‖f v‖ * v ^ (c - 1) := by rfl

/-- The Mellin–Lebesgue norm is nonnegative. -/
theorem mellinSpaceNorm_nonneg (c : ℝ) (f : ℝ → ℂ) : 0 ≤ mellinSpaceNorm c f :=
  setIntegral_nonneg measurableSet_Ioi fun _ hv ↦
    mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hv.le _)

/-- For $f \in X_c$ and $t \in \mathbb{R}$, the Mellin transform at $c + i t$ is bounded in norm
by $\|f\|_{X_c}$. -/
theorem norm_mellin_le_mellinSpaceNorm {c t : ℝ} {f : ℝ → ℂ} (hf : MemMellinSpace c f) :
    ‖mellin f ((c : ℂ) + (t : ℂ) * Complex.I)‖ ≤ mellinSpaceNorm c f := by
  have hint := (hf.mellinConvergent_add_mul_I t).norm
  calc
    ‖mellin f ((c : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ ∫ v in Ioi (0 : ℝ), ‖(v : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I - 1) • f v‖ :=
      norm_integral_le_integral_norm _
    _ ≤ mellinSpaceNorm c f := by
      refine setIntegral_mono_on hint hf.integrableOn_norm_mul_rpow measurableSet_Ioi fun v hv ↦ ?_
      rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hv]
      simp [mul_comm]

/-- A function $f : \mathbb{R} \to \mathbb{C}$ is Mellin band-limited on $[-\kappa, \kappa]$ in
$X_c$ if $f \in X_c$ and its Mellin transform vanishes at $c + i t$ whenever $|t| > \kappa$. -/
def IsMellinBandLimited (c κ : ℝ) (f : ℝ → ℂ) : Prop :=
  MemMellinSpace c f ∧ ∀ t : ℝ, κ < |t| → mellin f ((c : ℂ) + (t : ℂ) * Complex.I) = 0

/-- Unfolding lemma for `IsMellinBandLimited`. -/
theorem isMellinBandLimited_def (c κ : ℝ) (f : ℝ → ℂ) :
    IsMellinBandLimited c κ f =
      (MemMellinSpace c f ∧ ∀ t : ℝ, κ < |t| → mellin f ((c : ℂ) + (t : ℂ) * Complex.I) = 0) := by
  rfl

/-- Equivalence form of `IsMellinBandLimited`. -/
theorem isMellinBandLimited_iff {c κ : ℝ} {f : ℝ → ℂ} :
    IsMellinBandLimited c κ f ↔
      MemMellinSpace c f ∧ ∀ t : ℝ, κ < |t| → mellin f ((c : ℂ) + (t : ℂ) * Complex.I) = 0 := by
  rfl

/-! ### Bounded measurable signals on $\mathbb{R}^+$ and supremum norm -/

/-- Pointwise boundedness of a real-valued signal on $\mathbb{R}^+ = (0, \infty)$. -/
def IsBoundedOnPos (f : ℝ → ℝ) : Prop :=
  ∃ M : ℝ, ∀ x > 0, |f x| ≤ M

/-- Unfolding lemma for `IsBoundedOnPos`. -/
theorem isBoundedOnPos_def (f : ℝ → ℝ) :
    IsBoundedOnPos f = (∃ M : ℝ, ∀ x > 0, |f x| ≤ M) := by rfl

/-- Equivalence form of `IsBoundedOnPos`. -/
theorem isBoundedOnPos_iff {f : ℝ → ℝ} :
    IsBoundedOnPos f ↔ ∃ M : ℝ, ∀ x > 0, |f x| ≤ M := by rfl

/-- Pointwise agreement on $(0, \infty)$ preserves `IsBoundedOnPos`. -/
theorem IsBoundedOnPos.congr {f g : ℝ → ℝ} (hf : IsBoundedOnPos f) (h : EqOn f g (Ioi 0)) :
    IsBoundedOnPos g := by
  obtain ⟨M, hM⟩ := hf
  exact ⟨M, fun x hx ↦ by rw [← h hx]; exact hM x hx⟩

/-- A bounded Lebesgue-measurable real-valued signal on $\mathbb{R}^+ = (0, \infty)$. -/
def IsBoundedMeasurableSignal (f : ℝ → ℝ) : Prop :=
  AEStronglyMeasurable f (volume.restrict (Ioi 0)) ∧ IsBoundedOnPos f

/-- Unfolding lemma for `IsBoundedMeasurableSignal`. -/
theorem isBoundedMeasurableSignal_def (f : ℝ → ℝ) :
    IsBoundedMeasurableSignal f =
      (AEStronglyMeasurable f (volume.restrict (Ioi 0)) ∧ IsBoundedOnPos f) := by rfl

/-- Equivalence form of `IsBoundedMeasurableSignal`. -/
theorem isBoundedMeasurableSignal_iff {f : ℝ → ℝ} :
    IsBoundedMeasurableSignal f ↔
      AEStronglyMeasurable f (volume.restrict (Ioi 0)) ∧ IsBoundedOnPos f := by rfl

/-- Pointwise agreement on $(0, \infty)$ preserves `IsBoundedMeasurableSignal`. -/
theorem IsBoundedMeasurableSignal.congr {f g : ℝ → ℝ}
    (hf : IsBoundedMeasurableSignal f) (h : EqOn f g (Ioi 0)) :
    IsBoundedMeasurableSignal g := by
  refine ⟨hf.1.congr ?_, hf.2.congr h⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact h hx

/-- The supremum norm $\sup_{x > 0} |f(x)|$ of a signal on $\mathbb{R}^+$. -/
noncomputable def supNormPos (f : ℝ → ℝ) : ℝ :=
  sSup ((fun x : ℝ ↦ |f x|) '' Ioi 0)

/-- Unfolding lemma for `supNormPos`. -/
theorem supNormPos_def (f : ℝ → ℝ) :
    supNormPos f = sSup ((fun x : ℝ ↦ |f x|) '' Ioi 0) := by rfl

/-- `supNormPos` depends only on the values of the signal on $(0, \infty)$. -/
theorem supNormPos_congr {f g : ℝ → ℝ} (h : EqOn f g (Ioi 0)) :
    supNormPos f = supNormPos g := by
  unfold supNormPos
  congr 1
  exact image_congr fun x hx ↦ by simp [h hx]

private theorem IsBoundedOnPos.bddAbove_image_abs {f : ℝ → ℝ} (hf : IsBoundedOnPos f) :
    BddAbove ((fun x : ℝ ↦ |f x|) '' Ioi 0) := by
  obtain ⟨M, hM⟩ := hf
  refine ⟨M, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact hM x hx

/-- Pointwise bound $|f(x)| \le \sup_{y > 0} |f(y)|$ for $x > 0$. -/
theorem abs_le_supNormPos {f : ℝ → ℝ} (hf : IsBoundedOnPos f) {x : ℝ} (hx : 0 < x) :
    |f x| ≤ supNormPos f :=
  le_csSup hf.bddAbove_image_abs ⟨x, hx, rfl⟩

/-- Nonnegativity of `supNormPos f` for any signal bounded on $(0, \infty)$. -/
theorem supNormPos_nonneg {f : ℝ → ℝ} (hf : IsBoundedOnPos f) : 0 ≤ supNormPos f :=
  (abs_nonneg (f 1)).trans (abs_le_supNormPos hf zero_lt_one)

/-- Least-upper-bound characterization of `supNormPos f`. -/
theorem supNormPos_le_iff {f : ℝ → ℝ} (hf : IsBoundedOnPos f) {B : ℝ} (hB : 0 ≤ B) :
    supNormPos f ≤ B ↔ ∀ x > 0, |f x| ≤ B :=
  ⟨fun h _ hx ↦ (abs_le_supNormPos hf hx).trans h,
   fun h ↦ Real.sSup_le (by rintro _ ⟨x, hx, rfl⟩; exact h x hx) hB⟩

/-- The zero function is bounded on $(0, \infty)$. -/
theorem isBoundedOnPos_zero : IsBoundedOnPos 0 :=
  ⟨0, fun _ _ ↦ by simp⟩

/-- Any constant function is bounded on $(0, \infty)$. -/
theorem isBoundedOnPos_const (c : ℝ) : IsBoundedOnPos (fun _ ↦ c) :=
  ⟨|c|, fun _ _ ↦ le_rfl⟩

/-- Negation preserves boundedness on $(0, \infty)$. -/
theorem IsBoundedOnPos.neg {f : ℝ → ℝ} (hf : IsBoundedOnPos f) : IsBoundedOnPos (-f) := by
  obtain ⟨M, hM⟩ := hf
  exact ⟨M, fun x hx ↦ by simpa using hM x hx⟩

/-- Pointwise addition preserves boundedness on $(0, \infty)$. -/
theorem IsBoundedOnPos.add {f g : ℝ → ℝ} (hf : IsBoundedOnPos f) (hg : IsBoundedOnPos g) :
    IsBoundedOnPos (f + g) := by
  obtain ⟨Mf, hMf⟩ := hf
  obtain ⟨Mg, hMg⟩ := hg
  exact ⟨Mf + Mg, fun x hx ↦ (abs_add_le _ _).trans (add_le_add (hMf x hx) (hMg x hx))⟩

/-- Pointwise subtraction preserves boundedness on $(0, \infty)$. -/
theorem IsBoundedOnPos.sub {f g : ℝ → ℝ} (hf : IsBoundedOnPos f) (hg : IsBoundedOnPos g) :
    IsBoundedOnPos (f - g) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

/-- Scalar multiplication preserves boundedness on $(0, \infty)$. -/
theorem IsBoundedOnPos.const_mul {f : ℝ → ℝ} (hf : IsBoundedOnPos f) (c : ℝ) :
    IsBoundedOnPos (fun x ↦ c * f x) := by
  obtain ⟨M, hM⟩ := hf
  refine ⟨|c| * M, fun x hx ↦ ?_⟩
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hM x hx) (abs_nonneg c)

/-- Scalar action preserves boundedness on $(0, \infty)$. -/
theorem IsBoundedOnPos.smul {f : ℝ → ℝ} (hf : IsBoundedOnPos f) (c : ℝ) :
    IsBoundedOnPos (c • f) :=
  hf.const_mul c

/-- The zero function is a bounded measurable signal on $(0, \infty)$. -/
theorem isBoundedMeasurableSignal_zero : IsBoundedMeasurableSignal 0 :=
  ⟨aestronglyMeasurable_zero, isBoundedOnPos_zero⟩

/-- Any constant function is a bounded measurable signal on $(0, \infty)$. -/
theorem isBoundedMeasurableSignal_const (c : ℝ) : IsBoundedMeasurableSignal (fun _ ↦ c) :=
  ⟨aestronglyMeasurable_const, isBoundedOnPos_const c⟩

/-- Negation preserves `IsBoundedMeasurableSignal`. -/
theorem IsBoundedMeasurableSignal.neg {f : ℝ → ℝ} (hf : IsBoundedMeasurableSignal f) :
    IsBoundedMeasurableSignal (-f) :=
  ⟨hf.1.neg, hf.2.neg⟩

/-- Addition preserves `IsBoundedMeasurableSignal`. -/
theorem IsBoundedMeasurableSignal.add {f g : ℝ → ℝ}
    (hf : IsBoundedMeasurableSignal f) (hg : IsBoundedMeasurableSignal g) :
    IsBoundedMeasurableSignal (f + g) :=
  ⟨hf.1.add hg.1, hf.2.add hg.2⟩

/-- Subtraction preserves `IsBoundedMeasurableSignal`. -/
theorem IsBoundedMeasurableSignal.sub {f g : ℝ → ℝ}
    (hf : IsBoundedMeasurableSignal f) (hg : IsBoundedMeasurableSignal g) :
    IsBoundedMeasurableSignal (f - g) :=
  ⟨hf.1.sub hg.1, hf.2.sub hg.2⟩

/-- Multiplication by a constant preserves `IsBoundedMeasurableSignal`. -/
theorem IsBoundedMeasurableSignal.const_mul {f : ℝ → ℝ}
    (hf : IsBoundedMeasurableSignal f) (c : ℝ) :
    IsBoundedMeasurableSignal (fun x ↦ c * f x) :=
  ⟨hf.1.const_mul c, hf.2.const_mul c⟩

/-- Scalar multiplication preserves `IsBoundedMeasurableSignal`. -/
theorem IsBoundedMeasurableSignal.smul {f : ℝ → ℝ}
    (hf : IsBoundedMeasurableSignal f) (c : ℝ) :
    IsBoundedMeasurableSignal (c • f) :=
  ⟨hf.1.const_smul c, hf.2.smul c⟩

/-- The supremum norm of the zero function on $(0, \infty)$ is $0$. -/
@[simp]
theorem supNormPos_zero : supNormPos 0 = 0 := by
  apply le_antisymm
  · exact (supNormPos_le_iff isBoundedOnPos_zero le_rfl).mpr fun _ _ ↦ by simp
  · exact supNormPos_nonneg isBoundedOnPos_zero

/-- The supremum norm of a constant function $c$ on $(0, \infty)$ is $|c|$. -/
@[simp]
theorem supNormPos_const (c : ℝ) : supNormPos (fun _ ↦ c) = |c| := by
  apply le_antisymm
  · exact (supNormPos_le_iff (isBoundedOnPos_const c) (abs_nonneg c)).mpr fun _ _ ↦ le_rfl
  · exact abs_le_supNormPos (isBoundedOnPos_const c) zero_lt_one

/-- Invariance of `supNormPos` under negation. -/
@[simp]
theorem supNormPos_neg (f : ℝ → ℝ) : supNormPos (-f) = supNormPos f := by
  simp [supNormPos]

/-- Homogeneity of `supNormPos` under multiplication by a real constant. -/
theorem supNormPos_const_mul {f : ℝ → ℝ} (hf : IsBoundedOnPos f) (c : ℝ) :
    supNormPos (fun x ↦ c * f x) = |c| * supNormPos f := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · apply le_antisymm
    · refine (supNormPos_le_iff (hf.const_mul c)
        (mul_nonneg (abs_nonneg c) (supNormPos_nonneg hf))).mpr fun x hx ↦ ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_le_supNormPos hf hx) (abs_nonneg c)
    · have hpos : 0 < |c| := abs_pos.mpr hc
      rw [← le_div_iff₀' hpos]
      refine (supNormPos_le_iff hf
        (div_nonneg (supNormPos_nonneg (hf.const_mul c)) hpos.le)).mpr fun x hx ↦ ?_
      rw [le_div_iff₀' hpos, ← abs_mul]
      exact abs_le_supNormPos (hf.const_mul c) hx

/-- Homogeneity of `supNormPos` under scalar multiplication. -/
theorem supNormPos_smul {f : ℝ → ℝ} (hf : IsBoundedOnPos f) (c : ℝ) :
    supNormPos (c • f) = |c| * supNormPos f :=
  supNormPos_const_mul hf c

/-- Triangle inequality for `supNormPos` under addition. -/
theorem supNormPos_add_le {f g : ℝ → ℝ} (hf : IsBoundedOnPos f) (hg : IsBoundedOnPos g) :
    supNormPos (f + g) ≤ supNormPos f + supNormPos g := by
  refine (supNormPos_le_iff (hf.add hg)
    (add_nonneg (supNormPos_nonneg hf) (supNormPos_nonneg hg))).mpr fun x hx ↦ ?_
  exact (abs_add_le (f x) (g x)).trans
    (add_le_add (abs_le_supNormPos hf hx) (abs_le_supNormPos hg hx))

/-- Triangle inequality for `supNormPos` under subtraction. -/
theorem supNormPos_sub_le {f g : ℝ → ℝ} (hf : IsBoundedOnPos f) (hg : IsBoundedOnPos g) :
    supNormPos (f - g) ≤ supNormPos f + supNormPos g := by
  simpa [sub_eq_add_neg] using supNormPos_add_le hf hg.neg

/-- Precomposing any bounded measurable signal on $(0, \infty)$ with `Real.exp` yields an
interval-integrable function on every compact interval. -/
theorem intervalIntegrable_comp_exp {f : ℝ → ℝ} (hf : IsBoundedMeasurableSignal f) (a b : ℝ) :
    IntervalIntegrable (fun u : ℝ ↦ f (Real.exp u)) volume a b := by
  rw [intervalIntegrable_iff]
  let T : Set ℝ := Icc (Real.exp (min a b)) (Real.exp (max a b))
  have hT_pos : ∀ y ∈ T, 0 < y := fun y hy ↦ (Real.exp_pos _).trans_le hy.1
  have hT_sub : T ⊆ Ioi 0 := fun y hy ↦ hT_pos y hy
  have h_inv_cont : ContinuousOn (fun y : ℝ ↦ y⁻¹) T :=
    continuousOn_inv₀.mono fun y hy ↦ (hT_pos y hy).ne'
  have h_meas_T : AEStronglyMeasurable (fun y : ℝ ↦ y⁻¹ * f y) (volume.restrict T) :=
    (h_inv_cont.aestronglyMeasurable measurableSet_Icc).mul (hf.1.mono_set hT_sub)
  have h_fin_T : IsFiniteMeasure (volume.restrict T) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  have h_int_T : IntegrableOn (fun y : ℝ ↦ y⁻¹ * f y) T volume := by
    refine (memLp_top_of_bound h_meas_T ((Real.exp (min a b))⁻¹ * supNormPos f) ?_).integrable
      le_top
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr (hT_pos y hy))]
    exact mul_le_mul (inv_anti₀ (Real.exp_pos _) hy.1)
      (abs_le_supNormPos hf.2 (hT_pos y hy)) (abs_nonneg _) (inv_nonneg.mpr (Real.exp_pos _).le)
  have h_img_sub : Real.exp '' uIoc a b ⊆ T := by
    rintro _ ⟨u, hu, rfl⟩
    have hu' := uIoc_subset_uIcc hu
    exact ⟨Real.exp_le_exp.mpr hu'.1, Real.exp_le_exp.mpr hu'.2⟩
  have h_pull := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_uIoc
    (fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn
    (fun y : ℝ ↦ y⁻¹ * f y)).mp (h_int_T.mono_set h_img_sub)
  refine h_pull.congr_fun (fun u _ ↦ ?_) measurableSet_uIoc
  dsimp only
  rw [abs_of_pos (Real.exp_pos u), smul_eq_mul, mul_inv_cancel_left₀ (Real.exp_pos u).ne']

private theorem mul_intervalIntegral_const {w : ℝ} (hw : 0 < w) (k : ℤ) (c : ℝ) :
    w * (∫ _ in ((k : ℝ) / w)..(((k : ℝ) + 1) / w), c) = c := by
  rw [intervalIntegral.integral_const, smul_eq_mul]
  have hlen : ((k : ℝ) + 1) / w - (k : ℝ) / w = w⁻¹ := by
    rw [add_div, add_sub_cancel_left, one_div]
  rw [hlen, ← mul_assoc, mul_inv_cancel₀ hw.ne', one_mul]

/-- The normalized Kantorovich local average of $u \mapsto f(e^u)$ over $[k/w, (k+1)/w]$ is bounded
in absolute value by `supNormPos f`. -/
theorem abs_mul_intervalIntegral_comp_exp_le {f : ℝ → ℝ} (hf : IsBoundedMeasurableSignal f)
    {w : ℝ} (hw : 0 < w) (k : ℤ) :
    |w * ∫ u in ((k : ℝ) / w)..(((k : ℝ) + 1) / w), f (Real.exp u)| ≤ supNormPos f := by
  have hlen : |((k : ℝ) + 1) / w - (k : ℝ) / w| = w⁻¹ := by
    have hsub : ((k : ℝ) + 1) / w - (k : ℝ) / w = w⁻¹ := by
      rw [add_div, add_sub_cancel_left, one_div]
    rw [hsub, abs_of_pos (inv_pos.mpr hw)]
  rw [abs_mul, abs_of_pos hw]
  calc
    w * |∫ u in ((k : ℝ) / w)..(((k : ℝ) + 1) / w), f (Real.exp u)|
        ≤ w * (supNormPos f * |((k : ℝ) + 1) / w - (k : ℝ) / w|) := by
      refine mul_le_mul_of_nonneg_left ?_ hw.le
      rw [← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun u _ ↦ ?_
      simpa using abs_le_supNormPos hf.2 (Real.exp_pos u)
    _ = supNormPos f := by
      rw [hlen, mul_comm (supNormPos f), ← mul_assoc, mul_inv_cancel₀ hw.ne', one_mul]

/-! ### Algebraic moments, absolute moments, and exponential sampling kernels -/

/-- Algebraic moment $m_\nu(\chi, u) = \sum_{k \in \mathbb{Z}} \chi(e^{-k} u) (k - \log u)^\nu$ of
integer order $\nu \in \mathbb{N}$. -/
noncomputable def expAlgMoment (ν : ℕ) (χ : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∑' k : ℤ, χ (Real.exp (-k) * u) * ((k : ℝ) - Real.log u) ^ ν

/-- Unfolding lemma for `expAlgMoment`. -/
theorem expAlgMoment_def (ν : ℕ) (χ : ℝ → ℝ) (u : ℝ) :
    expAlgMoment ν χ u = ∑' k : ℤ, χ (Real.exp (-k) * u) * ((k : ℝ) - Real.log u) ^ ν := by rfl

/-- Pointwise absolute moment
$M_\nu(\chi, u) = \sum_{k \in \mathbb{Z}} |\chi(e^{-k} u)|\,|k - \log u|^\nu$ valued in
`ℝ≥0∞`. -/
noncomputable def expAbsMomentAt (ν : ℝ) (χ : ℝ → ℝ) (u : ℝ) : ℝ≥0∞ :=
  ∑' k : ℤ, ENNReal.ofReal (|χ (Real.exp (-k) * u)| * |(k : ℝ) - Real.log u| ^ ν)

/-- Unfolding lemma for `expAbsMomentAt`. -/
theorem expAbsMomentAt_def (ν : ℝ) (χ : ℝ → ℝ) (u : ℝ) :
    expAbsMomentAt ν χ u =
      ∑' k : ℤ, ENNReal.ofReal (|χ (Real.exp (-k) * u)| * |(k : ℝ) - Real.log u| ^ ν) := by rfl

/-- Uniform absolute moment $M_\nu(\chi) = \sup_{u > 0} M_\nu(\chi, u)$ valued in `ℝ≥0∞`. -/
noncomputable def expAbsMoment (ν : ℝ) (χ : ℝ → ℝ) : ℝ≥0∞ :=
  ⨆ u ∈ Ioi (0 : ℝ), expAbsMomentAt ν χ u

/-- Unfolding lemma for `expAbsMoment`. -/
theorem expAbsMoment_def (ν : ℝ) (χ : ℝ → ℝ) :
    expAbsMoment ν χ = ⨆ u ∈ Ioi (0 : ℝ), expAbsMomentAt ν χ u := by rfl

/-- An exponential sampling kernel $\chi : \mathbb{R} \to \mathbb{R}$ satisfying integrability on
$(0, \infty)$, boundedness on $[e^{-1}, e]$, partition of unity $\sum_{k \in \mathbb{Z}}
\chi(e^{-k} u) = 1$ for $u > 0$, and finiteness of some positive-order absolute moment. -/
structure IsExpSamplingKernel (χ : ℝ → ℝ) : Prop where
  /-- $\chi \in L^1(\mathbb{R}^+)$. -/
  integrable : IntegrableOn χ (Ioi 0) volume
  /-- $\chi$ is bounded on the fundamental interval $[e^{-1}, e]$. -/
  bddOn_fund : ∃ B : ℝ, ∀ u ∈ Icc (Real.exp (-1)) (Real.exp 1), |χ u| ≤ B
  /-- Partition of unity $\sum_{k \in \mathbb{Z}} \chi(e^{-k} u) = 1$ for every $u > 0$. -/
  hasSum_one : ∀ u > 0, HasSum (fun k : ℤ ↦ χ (Real.exp (-k) * u)) 1
  /-- Finiteness of the uniform absolute moment $M_\nu(\chi)$ for some $\nu > 0$. -/
  exists_moment_lt_top : ∃ ν > (0 : ℝ), expAbsMoment ν χ < ⊤

/-- Equivalence characterization for `IsExpSamplingKernel`. -/
theorem isExpSamplingKernel_iff {χ : ℝ → ℝ} :
    IsExpSamplingKernel χ ↔
      IntegrableOn χ (Ioi 0) volume ∧
      (∃ B : ℝ, ∀ u ∈ Icc (Real.exp (-1)) (Real.exp 1), |χ u| ≤ B) ∧
      (∀ u > 0, HasSum (fun k : ℤ ↦ χ (Real.exp (-k) * u)) 1) ∧
      (∃ ν > (0 : ℝ), expAbsMoment ν χ < ⊤) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Multiplicative $e$-periodicity of the pointwise absolute moment $M_\nu(\chi, u)$ on
$(0, \infty)$. -/
theorem expAbsMomentAt_mul_exp_zpow (ν : ℝ) (χ : ℝ → ℝ) {u : ℝ} (hu : 0 < u) (m : ℤ) :
    expAbsMomentAt ν χ (Real.exp m * u) = expAbsMomentAt ν χ u := by
  unfold expAbsMomentAt
  rw [← (Equiv.addRight m).tsum_eq]
  congr 1
  ext k
  simp only [Equiv.coe_addRight]
  have hlog : Real.log (Real.exp m * u) = (m : ℝ) + Real.log u := by
    rw [Real.log_mul (Real.exp_pos _).ne' hu.ne', Real.log_exp]
  have hexp : Real.exp (-(↑(k + m) : ℝ)) * (Real.exp m * u) = Real.exp (-k) * u := by
    rw [Int.cast_add, ← mul_assoc, ← Real.exp_add]
    ring_nf
  have hsub : (↑(k + m) : ℝ) - Real.log (Real.exp m * u) = (k : ℝ) - Real.log u := by
    rw [Int.cast_add, hlog]
    ring
  rw [hexp, hsub]

/-- Reduction of the supremum in `expAbsMoment` from $(0, \infty)$ to the fundamental half-open
interval $[1, e)$. -/
theorem expAbsMoment_eq_iSup_Ico (ν : ℝ) (χ : ℝ → ℝ) :
    expAbsMoment ν χ = ⨆ u ∈ Ico (1 : ℝ) (Real.exp 1), expAbsMomentAt ν χ u := by
  apply le_antisymm
  · refine iSup₂_le fun u hu ↦ ?_
    let m : ℤ := ⌊Real.log u⌋
    let v : ℝ := Real.exp (-m) * u
    have hv_pos : 0 < v := mul_pos (Real.exp_pos _) hu
    have hv_log : Real.log v = Real.log u - (m : ℝ) := by
      rw [Real.log_mul (Real.exp_pos _).ne' hu.ne', Real.log_exp]
      ring
    have hv_Ico : v ∈ Ico (1 : ℝ) (Real.exp 1) := by
      rw [← Real.exp_log hv_pos, hv_log]
      refine ⟨Real.one_le_exp (sub_nonneg.mpr (Int.floor_le _)),
        Real.exp_lt_exp.mpr (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _))⟩
    have huv : Real.exp m * v = u := by
      dsimp [v]
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    rw [← huv, expAbsMomentAt_mul_exp_zpow ν χ hv_pos m]
    exact le_biSup (expAbsMomentAt ν χ) hv_Ico
  · exact biSup_mono fun u hu ↦ zero_lt_one.trans_le hu.1

/-- Monotonicity bound for uniform absolute moments of a function bounded on $[e^{-1}, e]$:
if $|\chi(u)| \le B$ on $[e^{-1}, e]$ and $0 \le \mu \le \nu$, then
$M_\mu(\chi) \le 2 B + M_\nu(\chi)$. -/
theorem expAbsMoment_le_of_le {χ : ℝ → ℝ} {B μ ν : ℝ}
    (hB : ∀ u ∈ Icc (Real.exp (-1)) (Real.exp 1), |χ u| ≤ B)
    (hμ : 0 ≤ μ) (hμν : μ ≤ ν) :
    expAbsMoment μ χ ≤ 2 * ENNReal.ofReal B + expAbsMoment ν χ := by
  rw [expAbsMoment_eq_iSup_Ico]
  refine iSup₂_le fun u hu ↦ ?_
  have hu_pos : 0 < u := zero_lt_one.trans_le hu.1
  have hlog_nonneg : 0 ≤ Real.log u := Real.log_nonneg hu.1
  have hlog_lt_one : Real.log u < 1 := (Real.log_lt_iff_lt_exp hu_pos).mpr hu.2
  let S : Finset ℤ := {0, 1}
  have hterm : ∀ k : ℤ,
      ENNReal.ofReal (|χ (Real.exp (-k) * u)| * |(k : ℝ) - Real.log u| ^ μ) ≤
        (if k ∈ S then ENNReal.ofReal B else 0) +
          ENNReal.ofReal (|χ (Real.exp (-k) * u)| * |(k : ℝ) - Real.log u| ^ ν) := by
    intro k
    by_cases hk0 : k = 0
    · subst hk0
      have hkS : (0 : ℤ) ∈ S := by simp [S]
      simp only [hkS, ↓reduceIte, Int.cast_zero, neg_zero, Real.exp_zero, one_mul, zero_sub,
        abs_neg, abs_of_nonneg hlog_nonneg]
      have hu_Icc : u ∈ Icc (Real.exp (-1)) (Real.exp 1) :=
        ⟨(Real.exp_le_one_iff.mpr (by norm_num)).trans hu.1, hu.2.le⟩
      have hrpow : (Real.log u) ^ μ ≤ 1 := Real.rpow_le_one hlog_nonneg hlog_lt_one.le hμ
      have hprod : |χ u| * (Real.log u) ^ μ ≤ B := by
        calc
          |χ u| * (Real.log u) ^ μ ≤ |χ u| * 1 :=
            mul_le_mul_of_nonneg_left hrpow (abs_nonneg _)
          _ = |χ u| := mul_one _
          _ ≤ B := hB u hu_Icc
      exact (ENNReal.ofReal_le_ofReal hprod).trans le_self_add
    · by_cases hk1 : k = 1
      · subst hk1
        have hkS : (1 : ℤ) ∈ S := by simp [S]
        simp only [hkS, ↓reduceIte, Int.cast_one]
        have hu_Icc : Real.exp (-1) * u ∈ Icc (Real.exp (-1)) (Real.exp 1) := by
          refine ⟨le_mul_of_one_le_right (Real.exp_pos _).le hu.1, ?_⟩
          calc
            Real.exp (-1) * u ≤ Real.exp (-1) * Real.exp 1 :=
              mul_le_mul_of_nonneg_left hu.2.le (Real.exp_pos _).le
            _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
            _ ≤ Real.exp 1 := Real.one_le_exp zero_le_one
        have h1log : |(1 : ℝ) - Real.log u| = 1 - Real.log u :=
          abs_of_nonneg (sub_nonneg.mpr hlog_lt_one.le)
        have hrpow : |(1 : ℝ) - Real.log u| ^ μ ≤ 1 := by
          rw [h1log]
          exact Real.rpow_le_one (sub_nonneg.mpr hlog_lt_one.le) (sub_le_self _ hlog_nonneg) hμ
        have hprod : |χ (Real.exp (-1) * u)| * |(1 : ℝ) - Real.log u| ^ μ ≤ B := by
          calc
            |χ (Real.exp (-1) * u)| * |(1 : ℝ) - Real.log u| ^ μ ≤ |χ (Real.exp (-1) * u)| * 1 :=
              mul_le_mul_of_nonneg_left hrpow (abs_nonneg _)
            _ = |χ (Real.exp (-1) * u)| := mul_one _
            _ ≤ B := hB _ hu_Icc
        exact (ENNReal.ofReal_le_ofReal hprod).trans le_self_add
      · have hkS : k ∉ S := by simp [S, hk0, hk1]
        simp only [hkS, ↓reduceIte, zero_add]
        have hge1 : 1 ≤ |(k : ℝ) - Real.log u| := by
          rcases ( show k ≤ -1 ∨ 2 ≤ k by omega ) with hkle | hkge
          · have hcast : (k : ℝ) ≤ -1 := by exact_mod_cast hkle
            have hneg : (k : ℝ) - Real.log u ≤ -1 := by linarith
            rw [abs_of_nonpos (by linarith)]
            linarith
          · have hcast : (2 : ℝ) ≤ k := by exact_mod_cast hkge
            have hpos : 1 ≤ (k : ℝ) - Real.log u := by linarith
            exact hpos.trans (le_abs_self _)
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hge1 hμν) (abs_nonneg _))
  have hsum_S : (∑' k : ℤ, if k ∈ S then ENNReal.ofReal B else 0) = 2 * ENNReal.ofReal B := by
    rw [tsum_eq_sum (s := S) (fun k hk ↦ by simp [hk])]
    simp [S, two_mul]
  calc
    expAbsMomentAt μ χ u
        ≤ ∑' k : ℤ, ((if k ∈ S then ENNReal.ofReal B else 0) +
            ENNReal.ofReal (|χ (Real.exp (-k) * u)| * |(k : ℝ) - Real.log u| ^ ν)) :=
      tsum_le_tsum hterm
    _ = (∑' k : ℤ, if k ∈ S then ENNReal.ofReal B else 0) + expAbsMomentAt ν χ u :=
      tsum_add
    _ ≤ 2 * ENNReal.ofReal B + expAbsMoment ν χ := by
      rw [hsum_S, expAbsMoment_def]
      gcongr
      exact le_biSup (expAbsMomentAt ν χ) (mem_Ioi.mpr hu_pos)

/-- Every exponential sampling kernel has finite zeroth absolute moment $M_0(\chi) < \infty$. -/
theorem IsExpSamplingKernel.expAbsMoment_zero_lt_top {χ : ℝ → ℝ} (hχ : IsExpSamplingKernel χ) :
    expAbsMoment 0 χ < ⊤ := by
  obtain ⟨B, hB⟩ := hχ.bddOn_fund
  obtain ⟨ν, hν_pos, hν_lt⟩ := hχ.exists_moment_lt_top
  refine (expAbsMoment_le_of_le hB le_rfl hν_pos.le).trans_lt ?_
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top, hν_lt⟩

/-- Every exponential sampling kernel admits some sublinear order $\nu \in (0, 1)$ with
$M_\nu(\chi) < \infty$. -/
theorem IsExpSamplingKernel.exists_sublinear_moment_lt_top {χ : ℝ → ℝ}
    (hχ : IsExpSamplingKernel χ) :
    ∃ ν ∈ Ioo (0 : ℝ) 1, expAbsMoment ν χ < ⊤ := by
  obtain ⟨B, hB⟩ := hχ.bddOn_fund
  obtain ⟨ν₀, hν₀_pos, hν₀_lt⟩ := hχ.exists_moment_lt_top
  let ν : ℝ := min (ν₀ / 2) (1 / 2)
  have hν_pos : 0 < ν := lt_min (half_pos hν₀_pos) (by norm_num)
  have hν_lt1 : ν < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hν_le : ν ≤ ν₀ := (min_le_left _ _).trans (half_le_self hν₀_pos.le)
  refine ⟨ν, ⟨hν_pos, hν_lt1⟩, (expAbsMoment_le_of_le hB hν_pos.le hν_le).trans_lt ?_⟩
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top, hν₀_lt⟩

/-- If $M_\nu(\chi) < \infty$, then the weighted absolute series
$\sum_{k \in \mathbb{Z}} |\chi(e^{-k} u)|\,|k - \log u|^\nu$ is summable in $\mathbb{R}$ for every
$u > 0$. -/
theorem summable_abs_mul_rpow_of_expAbsMoment_lt_top {ν : ℝ} {χ : ℝ → ℝ}
    (h : expAbsMoment ν χ < ⊤) {u : ℝ} (hu : 0 < u) :
    Summable (fun k : ℤ ↦ |χ (Real.exp (-k) * u)| * |(k : ℝ) - Real.log u| ^ ν) := by
  have hat : expAbsMomentAt ν χ u ≠ ⊤ :=
    ((le_biSup (expAbsMomentAt ν χ) (mem_Ioi.mpr hu)).trans_lt h).ne
  have hsum := ENNReal.summable_toReal hat
  refine hsum.congr fun k ↦ ?_
  exact ENNReal.toReal_ofReal (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _))

/-- If $M_\nu(\chi) < \infty$, then the real series
$\sum_{k \in \mathbb{Z}} |\chi(e^{-k} u)|\,|k - \log u|^\nu$ is bounded by
`(expAbsMoment ν χ).toReal` for every $u > 0$. -/
theorem tsum_abs_mul_rpow_le_toReal {ν : ℝ} {χ : ℝ → ℝ}
    (h : expAbsMoment ν χ < ⊤) {u : ℝ} (hu : 0 < u) :
    (∑' k : ℤ, |χ (Real.exp (-k) * u)| * |(k : ℝ) - Real.log u| ^ ν) ≤
      (expAbsMoment ν χ).toReal := by
  have h_eq : (∑' k : ℤ, |χ (Real.exp (-k) * u)| * |(k : ℝ) - Real.log u| ^ ν) =
      (expAbsMomentAt ν χ u).toReal := by
    unfold expAbsMomentAt
    rw [ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.ofReal_ne_top)]
    congr 1
    ext k
    exact (ENNReal.toReal_ofReal
      (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _))).symm
  rw [h_eq]
  exact ENNReal.toReal_mono h.ne (le_biSup (expAbsMomentAt ν χ) (mem_Ioi.mpr hu))

/-- Absolute summability of $k \mapsto |\chi(e^{-k} u)|$ for any exponential sampling kernel and
$u > 0$. -/
theorem IsExpSamplingKernel.summable_abs {χ : ℝ → ℝ} (hχ : IsExpSamplingKernel χ)
    {u : ℝ} (hu : 0 < u) :
    Summable (fun k : ℤ ↦ |χ (Real.exp (-k) * u)|) := by
  simpa using summable_abs_mul_rpow_of_expAbsMoment_lt_top hχ.expAbsMoment_zero_lt_top hu

/-- Uniform bound $\sum_{k \in \mathbb{Z}} |\chi(e^{-k} u)| \le M_0(\chi)$ for any exponential
sampling kernel and $u > 0$. -/
theorem IsExpSamplingKernel.tsum_abs_le {χ : ℝ → ℝ} (hχ : IsExpSamplingKernel χ)
    {u : ℝ} (hu : 0 < u) :
    (∑' k : ℤ, |χ (Real.exp (-k) * u)|) ≤ (expAbsMoment 0 χ).toReal := by
  simpa using tsum_abs_mul_rpow_le_toReal hχ.expAbsMoment_zero_lt_top hu

/-- Partition of unity $\sum_{k \in \mathbb{Z}} \chi(e^{-k} u) = 1$ in `tsum` form for $u > 0$. -/
@[simp]
theorem IsExpSamplingKernel.tsum_eq_one {χ : ℝ → ℝ} (hχ : IsExpSamplingKernel χ)
    {u : ℝ} (hu : 0 < u) :
    (∑' k : ℤ, χ (Real.exp (-k) * u)) = 1 :=
  (hχ.hasSum_one u hu).tsum_eq

/-! ### Mellin–Poisson identity for exponential sampling kernels -/

/-- For any exponential sampling kernel $\chi$, the log-pulled-back function $y \mapsto \chi(e^y)$
is Lebesgue integrable on $\mathbb{R}$. -/
theorem IsExpSamplingKernel.integrable_comp_exp {χ : ℝ → ℝ} (hχ : IsExpSamplingKernel χ) :
    Integrable (fun y : ℝ ↦ χ (Real.exp y)) volume := by
  have hexp_int : Integrable (fun y : ℝ ↦ Real.exp y * χ (Real.exp y)) volume := by
    simpa [smul_eq_mul] using (MeasureTheory.integrable_comp_exp χ).mpr hχ.integrable
  have hmeas : AEStronglyMeasurable (fun y : ℝ ↦ χ (Real.exp y)) volume := by
    have hneg_cont : Continuous (fun y : ℝ ↦ Real.exp (-y)) :=
      Real.continuous_exp.comp continuous_neg
    have h1 := hneg_cont.aestronglyMeasurable.mul hexp_int.1
    refine h1.congr (Eventually.of_forall fun y ↦ ?_)
    simp only [Pi.mul_apply]
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_def]
  have huniv : (⋃ n : ℤ, Ioc ((0 : ℝ) + n) (0 + n + 1)) = univ :=
    iUnion_Ioc_add_intCast 0
  have hdisj : Pairwise (Function.onFun Disjoint fun n : ℤ ↦ Ioc ((0 : ℝ) + n) (0 + n + 1)) := by
    intro m n hmn
    rw [Function.onFun, Set.disjoint_left]
    intro x hxm hxn
    rcases (show m + 1 ≤ n ∨ n + 1 ≤ m by omega) with hle | hle
    · have hcast : (m : ℝ) + 1 ≤ n := by exact_mod_cast hle
      linarith [hxm.2, hxn.1]
    · have hcast : (n : ℝ) + 1 ≤ m := by exact_mod_cast hle
      linarith [hxn.2, hxm.1]
  rw [← setLIntegral_univ, ← huniv, lintegral_iUnion (fun _ ↦ measurableSet_Ioc) hdisj]
  have hshift : ∀ n : ℤ,
      (∫⁻ y in Ioc ((0 : ℝ) + n) (0 + n + 1), ‖χ (Real.exp y)‖ₑ) =
        ∫⁻ s in Ioc (0 : ℝ) 1, ‖χ (Real.exp (s + n))‖ₑ := by
    intro n
    rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc,
      ← lintegral_add_right_eq_self _ (n : ℝ)]
    congr 1
    ext s
    by_cases hs : s ∈ Ioc (0 : ℝ) 1
    · have hsn : s + (n : ℝ) ∈ Ioc ((0 : ℝ) + n) (0 + n + 1) :=
        ⟨by linarith [hs.1], by linarith [hs.2]⟩
      rw [indicator_of_mem hsn, indicator_of_mem hs]
    · have hsn : s + (n : ℝ) ∉ Ioc ((0 : ℝ) + n) (0 + n + 1) := by
        intro hmem
        exact hs ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
      rw [indicator_of_notMem hsn, indicator_of_notMem hs]
  simp_rw [hshift]
  have haemeas : ∀ n : ℤ,
      AEMeasurable (fun s : ℝ ↦ ‖χ (Real.exp (s + n))‖ₑ) (volume.restrict (Ioc 0 1)) := by
    intro n
    exact (hmeas.eNorm.comp_quasiMeasurePreserving
      (measurePreserving_add_right volume (n : ℝ)).quasiMeasurePreserving).restrict
  rw [← lintegral_tsum haemeas]
  have hbound : ∀ s : ℝ,
      (∑' n : ℤ, ‖χ (Real.exp (s + n))‖ₑ) ≤ expAbsMoment 0 χ := by
    intro s
    rw [← (Equiv.neg ℤ).tsum_eq]
    have heq : (∑' k : ℤ, ‖χ (Real.exp (s + ↑((Equiv.neg ℤ) k)))‖ₑ) =
        expAbsMomentAt 0 χ (Real.exp s) := by
      unfold expAbsMomentAt
      congr 1
      ext k
      simp only [Equiv.neg_apply]
      rw [Real.eNorm_eq_ofReal_abs, Int.cast_neg, add_comm s, Real.exp_add, Real.rpow_zero,
        mul_one]
    rw [heq]
    exact le_biSup (expAbsMomentAt 0 χ) (mem_Ioi.mpr (Real.exp_pos s))
  calc
    (∫⁻ s in Ioc (0 : ℝ) 1, ∑' n : ℤ, ‖χ (Real.exp (s + n))‖ₑ)
        ≤ ∫⁻ _ in Ioc (0 : ℝ) 1, expAbsMoment 0 χ := lintegral_mono hbound
    _ = expAbsMoment 0 χ * volume (Ioc (0 : ℝ) 1) := by simp
    _ < ⊤ := ENNReal.mul_lt_top hχ.expAbsMoment_zero_lt_top measure_Ioc_lt_top

/-- Every exponential sampling kernel belongs to the Mellin–Lebesgue space $X_0$
($\int_0^\infty |\chi(u)|\,\frac{du}{u} < \infty$). -/
theorem IsExpSamplingKernel.memMellinSpace_zero {χ : ℝ → ℝ} (hχ : IsExpSamplingKernel χ) :
    MemMellinSpace 0 (fun u : ℝ ↦ (χ u : ℂ)) := by
  rw [memMellinSpace_iff_integrableOn]
  have h_log := (integrableOn_comp_log_Ioi_zero (fun y : ℝ ↦ (χ (Real.exp y) : ℂ))).mpr
    hχ.integrable_comp_exp.ofReal
  refine h_log.congr_fun (fun u hu ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [Real.exp_log (mem_Ioi.mp hu), Complex.ofReal_zero, zero_sub, Complex.cpow_neg_one,
    Complex.real_smul, smul_eq_mul, Complex.ofReal_inv]

/-- Mellin–Poisson identity for exponential sampling kernels: for every $k \in \mathbb{Z}$,
$\widehat{[\chi]}_M(2 k \pi i) = 1$ if $k = 0$ and $0$ otherwise. -/
theorem IsExpSamplingKernel.mellin_two_pi_int_mul_I {χ : ℝ → ℝ} (hχ : IsExpSamplingKernel χ)
    (k : ℤ) :
    mellin (fun u : ℝ ↦ (χ u : ℂ)) (2 * (k : ℂ) * Real.pi * Complex.I) =
      if k = 0 then 1 else 0 := by
  let s : ℂ := 2 * (k : ℂ) * Real.pi * Complex.I
  let H : ℝ → ℂ := fun y ↦ (χ (Real.exp y) : ℂ) * Complex.exp (s * y)
  have hs_re : ∀ y : ℝ, (s * (y : ℂ)).re = 0 := by
    intro y
    simp [s, mul_assoc]
  have hnorm_exp : ∀ y : ℝ, ‖Complex.exp (s * y)‖ = 1 := by
    intro y
    rw [Complex.norm_exp, hs_re y, Real.exp_zero]
  have hmellin : mellin (fun u : ℝ ↦ (χ u : ℂ)) s = ∫ y : ℝ, H y := by
    rw [mellin, ← integral_comp_exp]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp [H]
    have hlog : Complex.log (Real.exp y : ℂ) = (y : ℂ) := by
      rw [← Complex.ofReal_log (Real.exp_pos y).le, Real.log_exp]
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos y).ne'), hlog,
      Complex.ofReal_exp, ← mul_assoc, ← Complex.exp_add]
    have hexp_eq : (y : ℂ) + (y : ℂ) * (s - 1) = s * (y : ℂ) := by ring
    rw [hexp_eq, mul_comm]
  rw [hmellin]
  have hH_int : Integrable H volume := by
    refine ⟨hχ.integrable_comp_exp.ofReal.1.mul (by fun_prop), ?_⟩
    refine hχ.integrable_comp_exp.norm.hasFiniteIntegral.mono' (Eventually.of_forall fun y ↦ ?_)
    dsimp [H]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hnorm_exp y, mul_one]
  have hH_norm : Integrable (fun y : ℝ ↦ ‖H y‖) volume := hH_int.norm
  have hdecomp : (∫ y : ℝ, H y) = ∑' n : ℤ, ∫ x in Ioc (0 : ℝ) 1, H (x + n) := by
    have hsum := hH_int.hasSum_intervalIntegral_comp_add_int
    rw [← hsum.tsum_eq]
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
  rw [hdecomp]
  have hF_int : ∀ n : ℤ, Integrable (fun x : ℝ ↦ H (x + n)) (volume.restrict (Ioc 0 1)) :=
    fun n ↦ (hH_int.comp_add_right (n : ℝ)).integrableOn
  have hF_sum : Summable (fun n : ℤ ↦ ∫ x in Ioc (0 : ℝ) 1, ‖H (x + n)‖) := by
    simpa [intervalIntegral.integral_of_le zero_le_one] using
      hH_norm.hasSum_intervalIntegral_comp_add_int.summable
  rw [integral_tsum_of_summable_integral_norm hF_int hF_sum]
  have h_inner : ∀ x : ℝ, (∑' n : ℤ, H (x + n)) = Complex.exp (s * x) := by
    intro x
    have hper : ∀ n : ℤ, H (x + n) = (χ (Real.exp (x + n)) : ℂ) * Complex.exp (s * x) := by
      intro n
      dsimp [H]
      congr 1
      have harg : s * ↑(x + (n : ℝ)) = s * x + ↑(n * k) * (2 * Real.pi * Complex.I) := by
        push_cast [s]
        ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    simp_rw [hper, tsum_mul_right]
    rw [← (Equiv.neg ℤ).tsum_eq]
    have hrew : (fun m : ℤ ↦ (χ (Real.exp (x + ↑((Equiv.neg ℤ) m))) : ℂ)) =
        fun m : ℤ ↦ (χ (Real.exp (-m) * Real.exp x) : ℂ) := by
      ext m
      simp only [Equiv.neg_apply]
      rw [Int.cast_neg, add_comm x, Real.exp_add]
    rw [hrew, (Complex.hasSum_ofReal.mpr (hχ.hasSum_one (Real.exp x) (Real.exp_pos x))).tsum_eq,
      Complex.ofReal_one, one_mul]
  simp_rw [h_inner, ← intervalIntegral.integral_of_le zero_le_one]
  by_cases hk : k = 0
  · subst hk
    simp [s]
  · simp only [hk, ↓reduceIte]
    have hs_ne : s ≠ 0 := by
      dsimp [s]
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) ?_) Complex.I_ne_zero
      · exact Int.cast_ne_zero.mpr hk
      · exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [integral_exp_mul_complex hs_ne]
    have hs1 : s * 1 = (k : ℂ) * (2 * Real.pi * Complex.I) := by
      dsimp [s]
      ring
    rw [Complex.ofReal_one, Complex.ofReal_zero, hs1, Complex.exp_int_mul_two_pi_mul_I,
      mul_zero, Complex.exp_zero, sub_self, zero_div]

/-! ### Classical and Kantorovich exponential sampling series and pointwise convergence -/

/-- The classical exponential sampling series
$(S_w^\chi f)(t) = \sum_{k \in \mathbb{Z}} \chi(e^{-k} t^w) f(e^{k/w})$. -/
noncomputable def expSamplingSeries (χ : ℝ → ℝ) (w : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑' k : ℤ, χ (Real.exp (-k) * t ^ w) * f (Real.exp ((k : ℝ) / w))

/-- Unfolding lemma for `expSamplingSeries`. -/
theorem expSamplingSeries_def (χ : ℝ → ℝ) (w : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    expSamplingSeries χ w f t =
      ∑' k : ℤ, χ (Real.exp (-k) * t ^ w) * f (Real.exp ((k : ℝ) / w)) := by rfl

/-- Summability of the classical exponential sampling series for any kernel $\chi$, signal $f$
bounded on $(0, \infty)$, parameter $w \in \mathbb{R}$, and evaluation point $t > 0$. -/
theorem summable_expSamplingSeries_term {χ f : ℝ → ℝ}
    (hχ : IsExpSamplingKernel χ) (hf : IsBoundedOnPos f) (w : ℝ) {t : ℝ} (ht : 0 < t) :
    Summable (fun k : ℤ ↦ χ (Real.exp (-k) * t ^ w) * f (Real.exp ((k : ℝ) / w))) := by
  refine Summable.of_norm_bounded
    ((hχ.summable_abs (Real.rpow_pos_of_pos ht w)).mul_right (supNormPos f)) fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_le_supNormPos hf (Real.exp_pos _)) (abs_nonneg _)

/-- Uniform bound $|(S_w^\chi f)(t)| \le M_0(\chi)\,\|f\|_\infty$ for $t > 0$. -/
theorem abs_expSamplingSeries_le {χ f : ℝ → ℝ}
    (hχ : IsExpSamplingKernel χ) (hf : IsBoundedOnPos f) (w : ℝ) {t : ℝ} (ht : 0 < t) :
    |expSamplingSeries χ w f t| ≤ (expAbsMoment 0 χ).toReal * supNormPos f := by
  have htw : 0 < t ^ w := Real.rpow_pos_of_pos ht w
  have hsum_dom := (hχ.summable_abs htw).mul_right (supNormPos f)
  calc
    |expSamplingSeries χ w f t|
        ≤ ∑' k : ℤ, ‖χ (Real.exp (-k) * t ^ w) * f (Real.exp ((k : ℝ) / w))‖ :=
      norm_tsum_le_tsum_norm (summable_expSamplingSeries_term hχ hf w ht).norm
    _ ≤ ∑' k : ℤ, |χ (Real.exp (-k) * t ^ w)| * supNormPos f := by
      refine (summable_expSamplingSeries_term hχ hf w ht).norm.tsum_le_tsum (fun k ↦ ?_) hsum_dom
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_le_supNormPos hf (Real.exp_pos _)) (abs_nonneg _)
    _ = (∑' k : ℤ, |χ (Real.exp (-k) * t ^ w)|) * supNormPos f := tsum_mul_right
    _ ≤ (expAbsMoment 0 χ).toReal * supNormPos f :=
      mul_le_mul_of_nonneg_right (hχ.tsum_abs_le htw) (supNormPos_nonneg hf)

/-- The Kantorovich exponential sampling series
$(I_w^\chi f)(x) = \sum_{k \in \mathbb{Z}} \chi(e^{-k} x^w)\, w \int_{k/w}^{(k+1)/w} f(e^u)\,du$. -/
noncomputable def kantorovichExpSeries (χ : ℝ → ℝ) (w : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑' k : ℤ, χ (Real.exp (-k) * x ^ w) *
    (w * ∫ u in ((k : ℝ) / w)..(((k : ℝ) + 1) / w), f (Real.exp u))

/-- Unfolding lemma for `kantorovichExpSeries`. -/
theorem kantorovichExpSeries_def (χ : ℝ → ℝ) (w : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    kantorovichExpSeries χ w f x =
      ∑' k : ℤ, χ (Real.exp (-k) * x ^ w) *
        (w * ∫ u in ((k : ℝ) / w)..(((k : ℝ) + 1) / w), f (Real.exp u)) := by rfl

/-- Summability of the Kantorovich exponential sampling series for any kernel $\chi$, bounded
measurable signal $f$, scale $w > 0$, and point $x > 0$. -/
theorem summable_kantorovichExpSeries_term {χ f : ℝ → ℝ}
    (hχ : IsExpSamplingKernel χ) (hf : IsBoundedMeasurableSignal f)
    {w x : ℝ} (hw : 0 < w) (hx : 0 < x) :
    Summable (fun k : ℤ ↦ χ (Real.exp (-k) * x ^ w) *
      (w * ∫ u in ((k : ℝ) / w)..(((k : ℝ) + 1) / w), f (Real.exp u))) := by
  refine Summable.of_norm_bounded
    ((hχ.summable_abs (Real.rpow_pos_of_pos hx w)).mul_right (supNormPos f)) fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_mul_intervalIntegral_comp_exp_le hf hw k) (abs_nonneg _)

/-- Uniform operator-norm bound $|(I_w^\chi f)(x)| \le M_0(\chi)\,\|f\|_\infty$ for $w > 0$ and
$x > 0$. -/
theorem abs_kantorovichExpSeries_le {χ f : ℝ → ℝ}
    (hχ : IsExpSamplingKernel χ) (hf : IsBoundedMeasurableSignal f)
    {w x : ℝ} (hw : 0 < w) (hx : 0 < x) :
    |kantorovichExpSeries χ w f x| ≤ (expAbsMoment 0 χ).toReal * supNormPos f := by
  have hxw : 0 < x ^ w := Real.rpow_pos_of_pos hx w
  have hsum := summable_kantorovichExpSeries_term hχ hf hw hx
  have hsum_dom := (hχ.summable_abs hxw).mul_right (supNormPos f)
  calc
    |kantorovichExpSeries χ w f x|
        ≤ ∑' k : ℤ, ‖χ (Real.exp (-k) * x ^ w) *
            (w * ∫ u in ((k : ℝ) / w)..(((k : ℝ) + 1) / w), f (Real.exp u))‖ :=
      norm_tsum_le_tsum_norm hsum.norm
    _ ≤ ∑' k : ℤ, |χ (Real.exp (-k) * x ^ w)| * supNormPos f := by
      refine hsum.norm.tsum_le_tsum (fun k ↦ ?_) hsum_dom
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_mul_intervalIntegral_comp_exp_le hf hw k) (abs_nonneg _)
    _ = (∑' k : ℤ, |χ (Real.exp (-k) * x ^ w)|) * supNormPos f := tsum_mul_right
    _ ≤ (expAbsMoment 0 χ).toReal * supNormPos f :=
      mul_le_mul_of_nonneg_right (hχ.tsum_abs_le hxw) (supNormPos_nonneg hf.2)

/-- Reproduction of constants by the Kantorovich exponential sampling series:
$(I_w^\chi c)(x) = c$ for $w > 0$ and $x > 0$. -/
theorem kantorovichExpSeries_const {χ : ℝ → ℝ} (hχ : IsExpSamplingKernel χ) (c : ℝ)
    {w x : ℝ} (hw : 0 < w) (hx : 0 < x) :
    kantorovichExpSeries χ w (fun _ ↦ c) x = c := by
  unfold kantorovichExpSeries
  simp_rw [mul_intervalIntegral_const hw _ c, tsum_mul_right,
    hχ.tsum_eq_one (Real.rpow_pos_of_pos hx w), one_mul]

/-- Additivity of `kantorovichExpSeries` on bounded measurable signals. -/
theorem kantorovichExpSeries_add {χ f g : ℝ → ℝ}
    (hχ : IsExpSamplingKernel χ)
    (hf : IsBoundedMeasurableSignal f) (hg : IsBoundedMeasurableSignal g)
    {w x : ℝ} (hw : 0 < w) (hx : 0 < x) :
    kantorovichExpSeries χ w (f + g) x =
      kantorovichExpSeries χ w f x + kantorovichExpSeries χ w g x := by
  unfold kantorovichExpSeries
  rw [← (summable_kantorovichExpSeries_term hχ hf hw hx).tsum_add
    (summable_kantorovichExpSeries_term hχ hg hw hx)]
  congr 1
  ext k
  simp only [Pi.add_apply]
  rw [intervalIntegral.integral_add (intervalIntegrable_comp_exp hf _ _)
    (intervalIntegrable_comp_exp hg _ _)]
  ring

/-- Compatibility of `kantorovichExpSeries` with subtraction of bounded measurable signals. -/
theorem kantorovichExpSeries_sub {χ f g : ℝ → ℝ}
    (hχ : IsExpSamplingKernel χ)
    (hf : IsBoundedMeasurableSignal f) (hg : IsBoundedMeasurableSignal g)
    {w x : ℝ} (hw : 0 < w) (hx : 0 < x) :
    kantorovichExpSeries χ w (f - g) x =
      kantorovichExpSeries χ w f x - kantorovichExpSeries χ w g x := by
  unfold kantorovichExpSeries
  rw [← (summable_kantorovichExpSeries_term hχ hf hw hx).tsum_sub
    (summable_kantorovichExpSeries_term hχ hg hw hx)]
  congr 1
  ext k
  simp only [Pi.sub_apply]
  rw [intervalIntegral.integral_sub (intervalIntegrable_comp_exp hf _ _)
    (intervalIntegrable_comp_exp hg _ _)]
  ring

/-- Homogeneity of `kantorovichExpSeries` under scalar multiplication. -/
theorem kantorovichExpSeries_smul {χ f : ℝ → ℝ} (c : ℝ) (w x : ℝ) :
    kantorovichExpSeries χ w (c • f) x = c * kantorovichExpSeries χ w f x := by
  unfold kantorovichExpSeries
  simp only [Pi.smul_apply, smul_eq_mul, intervalIntegral.integral_const_mul]
  rw [← tsum_mul_left]
  congr 1
  ext k
  ring

/-- Homogeneity of `kantorovichExpSeries` under pointwise constant multiplication. -/
theorem kantorovichExpSeries_const_mul {χ f : ℝ → ℝ} (c : ℝ) (w x : ℝ) :
    kantorovichExpSeries χ w (fun y ↦ c * f y) x = c * kantorovichExpSeries χ w f x :=
  kantorovichExpSeries_smul c w x

/-- `expSamplingSeries` depends only on the values of $f$ on $(0, \infty)$. -/
theorem expSamplingSeries_congr_pos {χ : ℝ → ℝ} {w : ℝ} {f g : ℝ → ℝ}
    (h : EqOn f g (Ioi 0)) (t : ℝ) :
    expSamplingSeries χ w f t = expSamplingSeries χ w g t := by
  unfold expSamplingSeries
  congr 1
  ext k
  rw [h (Real.exp_pos _)]

/-- `kantorovichExpSeries` depends only on the values of $f$ on $(0, \infty)$. -/
theorem kantorovichExpSeries_congr_pos {χ : ℝ → ℝ} {w : ℝ} {f g : ℝ → ℝ}
    (h : EqOn f g (Ioi 0)) (x : ℝ) :
    kantorovichExpSeries χ w f x = kantorovichExpSeries χ w g x := by
  unfold kantorovichExpSeries
  congr 1
  ext k
  have hint : (fun u : ℝ ↦ f (Real.exp u)) = fun u : ℝ ↦ g (Real.exp u) := by
    ext u
    exact h (Real.exp_pos u)
  rw [hint]

/-- Pointwise convergence of the Kantorovich exponential sampling series $(I_w^\chi f)(t) \to f(t)$
as $w \to \infty$ at any point $t > 0$ where a bounded measurable signal $f$ is continuous within
$(0, \infty)$. -/
theorem tendsto_kantorovichExpSeries_of_continuousWithinAt
    {χ f : ℝ → ℝ} (hχ : IsExpSamplingKernel χ) (hf : IsBoundedMeasurableSignal f)
    {t : ℝ} (ht : 0 < t) (hcont : ContinuousWithinAt f (Ioi 0) t) :
    Tendsto (fun w : ℝ ↦ kantorovichExpSeries χ w f t) atTop (nhds (f t)) := by
  obtain ⟨ν, hν_pos, hν_lt⟩ := hχ.exists_moment_lt_top
  let M₀ : ℝ := (expAbsMoment 0 χ).toReal
  let Mν : ℝ := (expAbsMoment ν χ).toReal
  let Fsup : ℝ := supNormPos f
  have hM₀_nonneg : 0 ≤ M₀ := ENNReal.toReal_nonneg
  have hMν_nonneg : 0 ≤ Mν := ENNReal.toReal_nonneg
  have hF_nonneg : 0 ≤ Fsup := supNormPos_nonneg hf.2
  have hcomp_cont : ContinuousAt (fun u : ℝ ↦ f (Real.exp u)) (Real.log t) := by
    rw [← continuousWithinAt_univ]
    have h1 : ContinuousWithinAt f (Ioi 0) (Real.exp (Real.log t)) := by
      rwa [Real.exp_log ht]
    exact h1.comp Real.continuous_exp.continuousWithinAt (fun u _ ↦ Real.exp_pos u)
  rw [Metric.tendsto_atTop]
  intro ε hε
  let ε₁ : ℝ := ε / (2 * (M₀ + 1))
  have hε₁_pos : 0 < ε₁ := div_pos hε (by positivity)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcomp_cont ε₁ hε₁_pos
  have h_decay : Tendsto (fun w : ℝ ↦ (2 * Fsup * Mν) * ((w * (δ / 2)) ^ ν)⁻¹) atTop (nhds 0) := by
    have hlin : Tendsto (fun w : ℝ ↦ w * (δ / 2)) atTop atTop :=
      Filter.Tendsto.atTop_mul_const (half_pos hδ_pos) tendsto_id
    have hrpow : Tendsto (fun w : ℝ ↦ (w * (δ / 2)) ^ ν) atTop atTop :=
      (tendsto_rpow_atTop hν_pos).comp hlin
    simpa [mul_zero] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hrpow)
  obtain ⟨W₁, hW₁⟩ := Metric.tendsto_atTop.mp h_decay (ε / 2) (half_pos hε)
  refine ⟨max (2 / δ + 1) W₁, fun w hw ↦ ?_⟩
  have hw_gt : 2 / δ < w := by
    have := le_trans (le_max_left _ _) hw
    linarith
  have hw_pos : 0 < w := lt_trans (div_pos zero_lt_two hδ_pos) hw_gt
  have htw_pos : 0 < t ^ w := Real.rpow_pos_of_pos ht w
  have hinv_w : w⁻¹ < δ / 2 := by
    rw [inv_lt_comm₀ hw_pos (half_pos hδ_pos)]
    linarith [ (show 2 / δ = (δ / 2)⁻¹ by field_simp) ]
  have hdiff_eq : kantorovichExpSeries χ w f t - f t =
      kantorovichExpSeries χ w (f - fun _ ↦ f t) t := by
    rw [kantorovichExpSeries_sub hχ hf (isBoundedMeasurableSignal_const (f t)) hw_pos ht,
      kantorovichExpSeries_const hχ (f t) hw_pos ht]
  rw [Real.dist_eq, hdiff_eq]
  let g : ℝ → ℝ := f - fun _ ↦ f t
  have hg : IsBoundedMeasurableSignal g := hf.sub (isBoundedMeasurableSignal_const (f t))
  have hg_sum := summable_kantorovichExpSeries_term hχ hg hw_pos ht
  let c_tail : ℝ := (2 * Fsup) * ((w * (δ / 2)) ^ ν)⁻¹
  have hc_tail_nonneg : 0 ≤ c_tail := by
    dsimp [c_tail]
    positivity
  have hdom_near : Summable (fun k : ℤ ↦ ε₁ * |χ (Real.exp (-k) * t ^ w)|) :=
    (hχ.summable_abs htw_pos).mul_left ε₁
  have hdom_far : Summable (fun k : ℤ ↦
      c_tail * (|χ (Real.exp (-k) * t ^ w)| * |(k : ℝ) - Real.log (t ^ w)| ^ ν)) :=
    (summable_abs_mul_rpow_of_expAbsMoment_lt_top hν_lt htw_pos).mul_left c_tail
  have hterm : ∀ k : ℤ,
      ‖χ (Real.exp (-k) * t ^ w) *
        (w * ∫ u in ((k : ℝ) / w)..(((k : ℝ) + 1) / w), g (Real.exp u))‖ ≤
      ε₁ * |χ (Real.exp (-k) * t ^ w)| +
        c_tail * (|χ (Real.exp (-k) * t ^ w)| * |(k : ℝ) - Real.log (t ^ w)| ^ ν) := by
    intro k
    rw [Real.norm_eq_abs, abs_mul]
    have hfar_nonneg :
        0 ≤ c_tail * (|χ (Real.exp (-k) * t ^ w)| * |(k : ℝ) - Real.log (t ^ w)| ^ ν) := by
      positivity
    have hnear_nonneg : 0 ≤ ε₁ * |χ (Real.exp (-k) * t ^ w)| := by positivity
    by_cases hk : |(k : ℝ) - w * Real.log t| < w * (δ / 2)
    · have hk_div : |(k : ℝ) / w - Real.log t| < δ / 2 := by
        have h1 : (k : ℝ) / w - Real.log t = ((k : ℝ) - w * Real.log t) / w := by
          field_simp [hw_pos.ne']
        rw [h1, abs_div, abs_of_pos hw_pos, div_lt_iff₀ hw_pos]
        simpa [mul_comm] using hk
      have hint_le : |w * ∫ u in ((k : ℝ) / w)..(((k : ℝ) + 1) / w), g (Real.exp u)| ≤ ε₁ := by
        have hlen : |((k : ℝ) + 1) / w - (k : ℝ) / w| = w⁻¹ := by
          have hsub : ((k : ℝ) + 1) / w - (k : ℝ) / w = w⁻¹ := by
            rw [add_div, add_sub_cancel_left, one_div]
          rw [hsub, abs_of_pos (inv_pos.mpr hw_pos)]
        rw [abs_mul, abs_of_pos hw_pos]
        calc
          w * |∫ u in ((k : ℝ) / w)..(((k : ℝ) + 1) / w), g (Real.exp u)|
              ≤ w * (ε₁ * |((k : ℝ) + 1) / w - (k : ℝ) / w|) := by
            refine mul_le_mul_of_nonneg_left ?_ hw_pos.le
            rw [← Real.norm_eq_abs]
            refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ ?_
            have hle : (k : ℝ) / w ≤ ((k : ℝ) + 1) / w :=
              div_le_div_of_nonneg_right (by linarith) hw_pos.le
            rw [uIoc_of_le hle] at hu
            have hu_dist : |u - (k : ℝ) / w| ≤ w⁻¹ := by
              rw [abs_of_nonneg (sub_nonneg.mpr hu.1.le)]
              have : ((k : ℝ) + 1) / w - (k : ℝ) / w = w⁻¹ := by
                rw [add_div, add_sub_cancel_left, one_div]
              linarith [hu.2]
            have hu_log : |u - Real.log t| < δ := by
              calc
                |u - Real.log t| = |(u - (k : ℝ) / w) + ((k : ℝ) / w - Real.log t)| := by ring_nf
                _ ≤ |u - (k : ℝ) / w| + |(k : ℝ) / w - Real.log t| := abs_add_le _ _
                _ < δ / 2 + δ / 2 := add_lt_add_of_le_of_lt (hu_dist.trans hinv_w.le) hk_div
                _ = δ := add_halves δ
            have hfu := hδ hu_log
            rw [Real.dist_eq, Real.exp_log ht] at hfu
            simpa [g] using hfu.le
          _ = ε₁ := by rw [hlen, mul_comm ε₁, ← mul_assoc, mul_inv_cancel₀ hw_pos.ne', one_mul]
      calc
        |χ (Real.exp (-k) * t ^ w)| *
            |w * ∫ u in ((k : ℝ) / w)..(((k : ℝ) + 1) / w), g (Real.exp u)|
            ≤ ε₁ * |χ (Real.exp (-k) * t ^ w)| := by
          rw [mul_comm ε₁]
          exact mul_le_mul_of_nonneg_left hint_le (abs_nonneg _)
        _ ≤ _ := le_add_of_nonneg_right hfar_nonneg
    · push Not at hk
      have hg_sup : supNormPos g ≤ 2 * Fsup := by
        calc
          supNormPos g ≤ supNormPos f + supNormPos (fun _ ↦ f t) :=
            supNormPos_sub_le hf.2 (isBoundedOnPos_const (f t))
          _ = Fsup + |f t| := by simp [Fsup]
          _ ≤ 2 * Fsup := by linarith [abs_le_supNormPos hf.2 ht]
      have hint_le :
          |w * ∫ u in ((k : ℝ) / w)..(((k : ℝ) + 1) / w), g (Real.exp u)| ≤ 2 * Fsup :=
        (abs_mul_intervalIntegral_comp_exp_le hg hw_pos k).trans hg_sup
      have hrpow_le : (w * (δ / 2)) ^ ν ≤ |(k : ℝ) - Real.log (t ^ w)| ^ ν := by
        rw [Real.log_rpow ht]
        exact Real.rpow_le_rpow (by positivity) hk hν_pos.le
      have h1_le : 1 ≤ ((w * (δ / 2)) ^ ν)⁻¹ * |(k : ℝ) - Real.log (t ^ w)| ^ ν := by
        have hwδ_pos : 0 < (w * (δ / 2)) ^ ν := Real.rpow_pos_of_pos (by positivity) ν
        rwa [← inv_mul_cancel₀ hwδ_pos.ne', mul_le_mul_iff_right₀ (inv_pos.mpr hwδ_pos)]
      have hbound_far :
          |χ (Real.exp (-k) * t ^ w)| *
            |w * ∫ u in ((k : ℝ) / w)..(((k : ℝ) + 1) / w), g (Real.exp u)| ≤
          c_tail * (|χ (Real.exp (-k) * t ^ w)| * |(k : ℝ) - Real.log (t ^ w)| ^ ν) := by
        calc
          |χ (Real.exp (-k) * t ^ w)| *
              |w * ∫ u in ((k : ℝ) / w)..(((k : ℝ) + 1) / w), g (Real.exp u)|
              ≤ |χ (Real.exp (-k) * t ^ w)| * (2 * Fsup) :=
            mul_le_mul_of_nonneg_left hint_le (abs_nonneg _)
          _ = (2 * Fsup * |χ (Real.exp (-k) * t ^ w)|) * 1 := by ring
          _ ≤ (2 * Fsup * |χ (Real.exp (-k) * t ^ w)|) *
                (((w * (δ / 2)) ^ ν)⁻¹ * |(k : ℝ) - Real.log (t ^ w)| ^ ν) :=
            mul_le_mul_of_nonneg_left h1_le (by positivity)
          _ = c_tail * (|χ (Real.exp (-k) * t ^ w)| * |(k : ℝ) - Real.log (t ^ w)| ^ ν) := by
            dsimp [c_tail]
            ring
      exact hbound_far.trans (le_add_of_nonneg_left hnear_nonneg)
  have hsum_bound :
      |kantorovichExpSeries χ w g t| ≤ ε₁ * M₀ + (2 * Fsup * Mν) * ((w * (δ / 2)) ^ ν)⁻¹ := by
    calc
      |kantorovichExpSeries χ w g t|
          ≤ ∑' k : ℤ, ‖χ (Real.exp (-k) * t ^ w) *
              (w * ∫ u in ((k : ℝ) / w)..(((k : ℝ) + 1) / w), g (Real.exp u))‖ :=
        norm_tsum_le_tsum_norm hg_sum.norm
      _ ≤ ∑' k : ℤ, (ε₁ * |χ (Real.exp (-k) * t ^ w)| +
            c_tail * (|χ (Real.exp (-k) * t ^ w)| * |(k : ℝ) - Real.log (t ^ w)| ^ ν)) :=
        hg_sum.norm.tsum_le_tsum hterm (hdom_near.add hdom_far)
      _ = ε₁ * (∑' k : ℤ, |χ (Real.exp (-k) * t ^ w)|) +
            c_tail * (∑' k : ℤ, |χ (Real.exp (-k) * t ^ w)| *
              |(k : ℝ) - Real.log (t ^ w)| ^ ν) := by
        rw [hdom_near.tsum_add hdom_far, tsum_mul_left, tsum_mul_left]
      _ ≤ ε₁ * M₀ + c_tail * Mν := by
        refine add_le_add
          (mul_le_mul_of_nonneg_left (hχ.tsum_abs_le htw_pos) hε₁_pos.le)
          (mul_le_mul_of_nonneg_left (tsum_abs_mul_rpow_le_toReal hν_lt htw_pos) hc_tail_nonneg)
      _ = ε₁ * M₀ + (2 * Fsup * Mν) * ((w * (δ / 2)) ^ ν)⁻¹ := by
        dsimp [c_tail]
        ring
  have hfirst_lt : ε₁ * M₀ < ε / 2 := by
    dsimp [ε₁]
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) zero_lt_two]
    nlinarith
  have hsecond_lt : (2 * Fsup * Mν) * ((w * (δ / 2)) ^ ν)⁻¹ < ε / 2 := by
    have hw1 := hW₁ w (le_trans (le_max_right _ _) hw)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hw1
    exact hw1
  linarith

/-- Pointwise convergence of the Kantorovich exponential sampling series $(I_w^\chi f)(t) \to f(t)$
as $w \to \infty$ at any point $t > 0$ where a bounded measurable signal $f$ is continuous. -/
theorem tendsto_kantorovichExpSeries_of_continuousAt
    {χ f : ℝ → ℝ} (hχ : IsExpSamplingKernel χ) (hf : IsBoundedMeasurableSignal f)
    {t : ℝ} (ht : 0 < t) (hcont : ContinuousAt f t) :
    Tendsto (fun w : ℝ ↦ kantorovichExpSeries χ w f t) atTop (nhds (f t)) :=
  tendsto_kantorovichExpSeries_of_continuousWithinAt hχ hf ht hcont.continuousWithinAt

end Papers.arxiv_2102_04398
