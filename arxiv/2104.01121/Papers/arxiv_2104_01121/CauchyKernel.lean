module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurii Belov, Aleksei Kulikov, Yurii
   Lyubarskii, "Irregular Gabor frames of Cauchy kernels", arXiv:2104.01121,
   https://arxiv.org/abs/2104.01121, DOI: https://doi.org/10.1016/j.acha.2021.11.001. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.PaleyWienerConvex
public import PaperLib.Analysis.Gabor.Basic

import Mathlib.Analysis.PSeries
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv

/-!
# Irregular Gabor Systems of Cauchy Kernels: Symmetries and Plancherel Pairing

Pointwise and $L^2(\mathbb{R}, \mathbb{C})$ Cauchy kernel windows $t \mapsto (t - i w)^{-1}$ for
$\mathrm{Re}\,w \neq 0$, irregular Cauchy Gabor systems
$\mathcal{G}(\Lambda, M) = \{e^{-2\pi i \mu t} / (t - \lambda - i w)\}$ over $\Lambda \times M$,
conjugation and half-plane reflection symmetries, exact one-sided Fourier transform of the
conjugated Cauchy Gabor atoms for $\mathrm{Re}\,w > 0$, and the resulting frequency-side
Plancherel inner product formula.

## Main declarations

- Cauchy kernel window (`Papers.arxiv_2104_01121`): `cauchyKernelFun`,
  `continuous_cauchyKernelFun`, `norm_cauchyKernelFun_sq`, `memLp_cauchyKernelFun`,
  `not_memLp_cauchyKernelFun_of_re_eq_zero`, `not_integrable_cauchyKernelFun`,
  `not_memWienerShiftSpace_cauchyKernelFun`, `cauchyKernelLp`, `coeFn_cauchyKernelLp`,
  `cauchyKernelLp_ne_zero`, `norm_cauchyKernelLp_sq`.
- Irregular Cauchy Gabor systems & frames (`Papers.arxiv_2104_01121`): `cauchyGaborAtomFun`,
  `cauchyGaborAtomLp`, `coeFn_cauchyGaborAtomLp`, `modulateLp_cauchyGaborAtomLp`,
  `translateLp_cauchyGaborAtomLp`, `cauchyGaborSystemLp`, `IsCauchyGaborFrameWith`,
  `IsCauchyGaborFrame`, `IsCauchyGaborFrameWith.nonempty_left`,
  `IsCauchyGaborFrameWith.nonempty_right`.
- Conjugation & reflection symmetries (`Papers.arxiv_2104_01121`): `conjCauchyGaborAtomLp`,
  `coeFn_conjCauchyGaborAtomLp`, `inner_conjCauchyGaborAtomLp_eq_time_integral`,
  `norm_inner_cauchyGaborAtomLp_star_eq`, `isCauchyGaborFrameWith_iff_conj`,
  `isCauchyGaborFrameWith_neg_iff`, `isCauchyGaborFrame_neg_iff`.
- Exact Fourier transform & Plancherel Cauchy pairing (`Papers.arxiv_2104_01121`):
  `coeFn_fourier_conjCauchyGaborAtomLp`, `integrableOn_fourier_mul_exp_Ioi`,
  `inner_conjCauchyGaborAtomLp_eq_integral`, `inner_conjCauchyGaborAtomLp_self_of_le`.

## Source correspondence

From `main.tex` (`arXiv:2104.01121v2`):
- ``: `cauchyKernelFun`, `cauchyKernelLp`, `cauchyGaborAtomFun`, `cauchyGaborAtomLp`,
  `cauchyGaborSystemLp`.
- ``: `IsCauchyGaborFrameWith`, `IsCauchyGaborFrame`, `isCauchyGaborFrameWith_neg_iff`,
  `isCauchyGaborFrame_neg_iff`.
- ``: `conjCauchyGaborAtomLp`, `inner_conjCauchyGaborAtomLp_eq_time_integral`,
  `norm_inner_cauchyGaborAtomLp_star_eq`, `isCauchyGaborFrameWith_iff_conj`.
- ``: `coeFn_fourier_conjCauchyGaborAtomLp`, `integrableOn_fourier_mul_exp_Ioi`,
  `inner_conjCauchyGaborAtomLp_eq_integral`.

## Formalization Notes

Formalization note on ``: the displayed residue evaluation omits the constant Cauchy
integral prefactor $2\pi i$ (`2 * Real.pi * Complex.I`), which scales all coefficients uniformly
by $|2\pi i| = 2\pi > 0$ and leaves the two-sided frame equivalence unaffected.
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace Pointwise

namespace Papers.arxiv_2104_01121

open Gabor

/-! ### 1. Cauchy kernel window in `L²(ℝ, ℂ)` -/

/-- The single Cauchy kernel window `t ↦ (t - i w)⁻¹` on `ℝ` for `w : ℂ`. -/
def cauchyKernelFun (w : ℂ) (t : ℝ) : ℂ := ((t : ℂ) - Complex.I * w)⁻¹

theorem cauchyKernelFun_def (w : ℂ) :
    cauchyKernelFun w = fun t : ℝ ↦ ((t : ℂ) - Complex.I * w)⁻¹ := by rfl

@[simp, grind =] theorem cauchyKernelFun_apply (w : ℂ) (t : ℝ) :
    cauchyKernelFun w t = ((t : ℂ) - Complex.I * w)⁻¹ := by rfl

private lemma normSq_sub_I_mul (w : ℂ) (t : ℝ) :
    Complex.normSq ((t : ℂ) - Complex.I * w) = (t + w.im) ^ 2 + w.re ^ 2 := by
  rw [Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
    Complex.I_im, one_mul, zero_sub, sub_neg_eq_add, Complex.sub_im, Complex.ofReal_im,
    Complex.mul_im]
  ring

private lemma sub_I_mul_ne_zero {w : ℂ} (hw : w.re ≠ 0) (t : ℝ) :
    (t : ℂ) - Complex.I * w ≠ 0 := by
  intro h
  have hsq : Complex.normSq ((t : ℂ) - Complex.I * w) = 0 := by rw [h, map_zero]
  rw [normSq_sub_I_mul] at hsq
  linarith [sq_nonneg (t + w.im), sq_pos_of_ne_zero hw]

/-- For `w.re ≠ 0`, the Cauchy kernel `cauchyKernelFun w` vanishes nowhere on `ℝ`. -/
theorem cauchyKernelFun_ne_zero {w : ℂ} (hw : w.re ≠ 0) (t : ℝ) : cauchyKernelFun w t ≠ 0 :=
  inv_ne_zero (sub_I_mul_ne_zero hw t)

/-- For `w.re ≠ 0`, `cauchyKernelFun w` is continuous on `ℝ`. -/
theorem continuous_cauchyKernelFun {w : ℂ} (hw : w.re ≠ 0) : Continuous (cauchyKernelFun w) :=
  Continuous.inv₀ (by fun_prop) (sub_I_mul_ne_zero hw)

/-- Squared norm identity `‖cauchyKernelFun w t‖ ^ 2 = ((t + w.im) ^ 2 + w.re ^ 2)⁻¹`. -/
theorem norm_cauchyKernelFun_sq (w : ℂ) (t : ℝ) :
    ‖cauchyKernelFun w t‖ ^ 2 = ((t + w.im) ^ 2 + w.re ^ 2)⁻¹ := by
  rw [cauchyKernelFun_apply, norm_inv, inv_pow, ← Complex.normSq_eq_norm_sq, normSq_sub_I_mul]

/-- Uniform pointwise bound `‖cauchyKernelFun w t‖ ≤ |w.re|⁻¹` for `w.re ≠ 0`. -/
theorem norm_cauchyKernelFun_le {w : ℂ} (hw : w.re ≠ 0) (t : ℝ) :
    ‖cauchyKernelFun w t‖ ≤ |w.re|⁻¹ := by
  have habs : 0 < |w.re| := abs_pos.mpr hw
  rw [← sq_le_sq₀ (norm_nonneg _) (inv_nonneg.mpr habs.le), norm_cauchyKernelFun_sq, inv_pow,
    sq_abs]
  exact inv_anti₀ (sq_pos_of_ne_zero hw) (by linarith [sq_nonneg (t + w.im)])

/-- For `w.re ≠ 0`, the Cauchy kernel `cauchyKernelFun w` belongs to `L²(ℝ, ℂ)`. -/
theorem memLp_cauchyKernelFun {w : ℂ} (hw : w.re ≠ 0) :
    MemLp (cauchyKernelFun w) 2 (volume : Measure ℝ) := by
  let q : ℝ → ℂ := fun x ↦ ((1 + x ^ 2 : ℝ) : ℂ)⁻¹
  have hq : MemWienerShiftSpace q :=
    memWienerShiftSpace_of_inv_one_add_sq
      (Continuous.inv₀ (by fun_prop) fun x h ↦ by
        have hx : (1 : ℝ) + x ^ 2 = 0 := Complex.ofReal_eq_zero.mp h
        linarith [sq_nonneg x]).aestronglyMeasurable
      zero_le_one fun x ↦ by
        have hpos : 0 < 1 + x ^ 2 := by positivity
        simp only [q, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le, one_div, le_rfl]
  have hint_shift : Integrable (fun t : ℝ ↦ ‖q ((t + w.im) / w.re)‖) volume :=
    ((hq.comp_div hw).integrable.comp_add_right w.im).norm
  refine (memLp_two_iff_integrable_sq_norm (continuous_cauchyKernelFun hw).aestronglyMeasurable).mpr
    ((hint_shift.const_mul (w.re ^ 2)⁻¹).congr (.of_forall fun t ↦ ?_))
  have hpos : 0 < 1 + ((t + w.im) / w.re) ^ 2 := by positivity
  simp only [q, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le, norm_cauchyKernelFun_sq]
  rw [← mul_inv]
  congr 1
  field_simp [hw]
  ring

/-- Sharpness of `w.re ≠ 0`: when `w.re = 0`, `cauchyKernelFun w` does not belong to `L²(ℝ, ℂ)`. -/
theorem not_memLp_cauchyKernelFun_of_re_eq_zero {w : ℂ} (hw : w.re = 0) :
    ¬ MemLp (cauchyKernelFun w) 2 (volume : Measure ℝ) := by
  intro hmem
  have hint_sq : Integrable (fun t : ℝ ↦ ‖cauchyKernelFun w t‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
  have hint : Integrable (fun u : ℝ ↦ (u ^ 2)⁻¹) volume :=
    (hint_sq.comp_sub_right w.im).congr (.of_forall fun u ↦ by
      dsimp only
      rw [norm_cauchyKernelFun_sq, sub_add_cancel, hw]
      ring)
  have hint_Ioc : IntegrableOn (fun u : ℝ ↦ (u ^ 2)⁻¹) (Set.Ioc 0 1) volume := hint.integrableOn
  set C : ℝ := ∫ u in Set.Ioc (0 : ℝ) 1, (u ^ 2)⁻¹
  let M : ℝ := max 1 (2 * C + 2)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMpos : 0 < M := zero_lt_one.trans_le hM1
  let J : Set ℝ := Set.Ioc (1 / (2 * M)) (1 / M)
  have hJ_sub : J ⊆ Set.Ioc 0 1 := fun u ⟨hu1, hu2⟩ ↦
    ⟨(by positivity : (0 : ℝ) < 1 / (2 * M)).trans hu1, hu2.trans (div_le_one_of_le₀ hM1 hMpos.le)⟩
  have hle1 : ∫ u in J, M ^ 2 ≤ ∫ u in J, (u ^ 2)⁻¹ := by
    refine setIntegral_mono_on
      (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
      (hint_Ioc.mono_set hJ_sub) measurableSet_Ioc fun u ⟨hu1, hu2⟩ ↦ ?_
    have hu_pos : 0 < u := (by positivity : (0 : ℝ) < 1 / (2 * M)).trans hu1
    have hMu : M * u ≤ 1 := (le_div_iff₀' hMpos).mp hu2
    have h1 : M ^ 2 * u ^ 2 ≤ 1 := by nlinarith [mul_nonneg hMpos.le hu_pos.le]
    calc M ^ 2 = M ^ 2 * (u ^ 2 * (u ^ 2)⁻¹) := by
          rw [mul_inv_cancel₀ (pow_pos hu_pos 2).ne', mul_one]
      _ = (M ^ 2 * u ^ 2) * (u ^ 2)⁻¹ := by ring
      _ ≤ 1 * (u ^ 2)⁻¹ := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (u ^ 2)⁻¹ := one_mul _
  have hle2 : ∫ u in J, (u ^ 2)⁻¹ ≤ C :=
    setIntegral_mono_set hint_Ioc (.of_forall fun u ↦ by positivity) hJ_sub.eventuallySubset
  have hval : ∫ u in J, M ^ 2 = M / 2 := by
    rw [setIntegral_const, Measure.real, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (one_div_le_one_div_of_le hMpos (by linarith))),
      smul_eq_mul]
    field_simp [hMpos.ne']
    ring
  have hM_gt : 2 * C + 2 ≤ M := le_max_right _ _
  linarith

/-- For every `w : ℂ`, `cauchyKernelFun w` is not Lebesgue integrable on `ℝ` (`1 / |t|` decay). -/
theorem not_integrable_cauchyKernelFun (w : ℂ) :
    ¬ Integrable (cauchyKernelFun w) (volume : Measure ℝ) := by
  intro hint
  let N₀ : ℕ := ⌊‖w‖⌋₊ + 2
  have hsum_int : Summable (fun k : ℤ ↦ ∫ t in Set.Ico (k : ℝ) ((k : ℝ) + 1),
      ‖cauchyKernelFun w t‖) := by
    have hdisj : Pairwise (Function.onFun Disjoint fun k : ℤ ↦ Set.Ico (k : ℝ) ((k : ℝ) + 1)) := by
      intro j k hjk; rw [Function.onFun, Set.disjoint_left]; intro x ⟨hj1, hj2⟩ ⟨hk1, hk2⟩
      have h1 : j < k + 1 := by exact_mod_cast hj1.trans_lt hk2
      have h2 : k < j + 1 := by exact_mod_cast hk1.trans_lt hj2
      omega
    have hunion : (⋃ k : ℤ, Set.Ico (k : ℝ) ((k : ℝ) + 1)) = Set.univ := by
      ext x; exact ⟨fun _ ↦ trivial,
        fun _ ↦ mem_iUnion.mpr ⟨⌊x⌋, Int.floor_le x, Int.lt_floor_add_one x⟩⟩
    have hs := hasSum_integral_iUnion (fun _ ↦ measurableSet_Ico) hdisj hint.norm.integrableOn
    rw [hunion, Measure.restrict_univ] at hs
    exact hs.summable
  have hsum_nat : Summable (fun n : ℕ ↦ ∫ t in Set.Ico ((n + N₀ : ℕ) : ℝ) (((n + N₀ : ℕ) : ℝ) + 1),
      ‖cauchyKernelFun w t‖) :=
    hsum_int.comp_injective fun m n hmn ↦ by
      have : (m + N₀ : ℤ) = (n + N₀ : ℤ) := by exact_mod_cast hmn
      omega
  have hhar : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / ((n + N₀ + 1 : ℕ) : ℝ))) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hsum_nat
    set a : ℝ := ((n + N₀ : ℕ) : ℝ)
    have ha_gt : ‖w‖ + 1 ≤ a := by
      have hfl : ‖w‖ < (⌊‖w‖⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one ‖w‖
      simp only [a, N₀, Nat.cast_add, Nat.cast_ofNat]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hconst : (1 / 2 : ℝ) * (1 / ((n + N₀ + 1 : ℕ) : ℝ)) =
        ∫ _ in Set.Ico a (a + 1), (1 / 2 : ℝ) * (1 / (a + 1)) := by
      rw [setIntegral_const, Measure.real, Real.volume_Ico, add_sub_cancel_left,
        ENNReal.ofReal_one, ENNReal.toReal_one, one_smul,
        show ((n + N₀ + 1 : ℕ) : ℝ) = a + 1 by simp [a, Nat.cast_add]]
    rw [hconst]
    refine setIntegral_mono_on
      (integrableOn_const
        (by rw [Real.volume_Ico, add_sub_cancel_left]; exact ENNReal.ofReal_ne_top))
      hint.norm.integrableOn measurableSet_Ico fun t ht ↦ ?_
    have ht_pos : 0 < t := (by positivity : (0 : ℝ) < ‖w‖ + 1).trans_le (ha_gt.trans ht.1)
    have hnorm_le : ‖(t : ℂ) - Complex.I * w‖ ≤ 2 * (a + 1) := by
      calc ‖(t : ℂ) - Complex.I * w‖ ≤ ‖(t : ℂ)‖ + ‖Complex.I * w‖ := norm_sub_le _ _
        _ = t + ‖w‖ := by rw [Complex.norm_real, Real.norm_of_nonneg ht_pos.le, norm_mul,
            Complex.norm_I, one_mul]
        _ ≤ 2 * (a + 1) := by linarith [ht.2]
    have hne : (t : ℂ) - Complex.I * w ≠ 0 := by
      intro h0
      have heq : ‖(t : ℂ)‖ = ‖Complex.I * w‖ := congrArg norm (sub_eq_zero.mp h0)
      rw [Complex.norm_real, Real.norm_of_nonneg ht_pos.le, norm_mul, Complex.norm_I,
        one_mul] at heq
      linarith [ht.1]
    rw [cauchyKernelFun_apply, norm_inv, one_div, one_div, ← mul_inv]
    exact inv_anti₀ (norm_pos_iff.mpr hne) hnorm_le
  have hdiv := ((summable_mul_left_iff (by norm_num : (1 / 2 : ℝ) ≠ 0)).mp hhar)
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff (N₀ + 1)).mp hdiv)

/-- For every `w : ℂ`, `cauchyKernelFun w` does not belong to the Wiener amalgam space
`W(L∞, ℓ¹)`. -/
theorem not_memWienerShiftSpace_cauchyKernelFun (w : ℂ) :
    ¬ MemWienerShiftSpace (cauchyKernelFun w) :=
  fun hg ↦ not_integrable_cauchyKernelFun w hg.integrable

/-- The Cauchy kernel window `t ↦ (t - i w)⁻¹` in `L²(ℝ, ℂ)` for `w.re ≠ 0`. -/
def cauchyKernelLp (w : ℂ) (hw : w.re ≠ 0) : Lp ℂ 2 (volume : Measure ℝ) :=
  (memLp_cauchyKernelFun hw).toLp (cauchyKernelFun w)

theorem cauchyKernelLp_def (w : ℂ) (hw : w.re ≠ 0) :
    cauchyKernelLp w hw = (memLp_cauchyKernelFun hw).toLp (cauchyKernelFun w) := by rfl

/-- Almost-everywhere evaluation formula for `cauchyKernelLp`. -/
theorem coeFn_cauchyKernelLp (w : ℂ) (hw : w.re ≠ 0) :
    (cauchyKernelLp w hw : ℝ → ℂ) =ᵐ[volume] cauchyKernelFun w :=
  (memLp_cauchyKernelFun hw).coeFn_toLp

/-- For `w.re ≠ 0`, `cauchyKernelLp w hw` is a nonzero element of `L²(ℝ, ℂ)`. -/
theorem cauchyKernelLp_ne_zero (w : ℂ) (hw : w.re ≠ 0) : cauchyKernelLp w hw ≠ 0 := by
  intro h0
  have hae : cauchyKernelFun w =ᵐ[volume] (0 : ℝ → ℂ) :=
    (coeFn_cauchyKernelLp w hw).symm.trans (h0 ▸ Lp.coeFn_zero ℂ 2 volume)
  have heq : cauchyKernelFun w = 0 :=
    ((continuous_cauchyKernelFun hw).ae_eq_iff_eq volume continuous_zero).mp hae
  exact cauchyKernelFun_ne_zero hw 0 (congrFun heq 0)

/-- Strict positivity of the `L²` norm `‖cauchyKernelLp w hw‖`. -/
theorem norm_cauchyKernelLp_pos (w : ℂ) (hw : w.re ≠ 0) : 0 < ‖cauchyKernelLp w hw‖ :=
  norm_pos_iff.mpr (cauchyKernelLp_ne_zero w hw)

/-! ### 2. Irregular Cauchy Gabor atoms, systems, and frames -/

/-- Pointwise Cauchy Gabor atom `t ↦ exp (-2π i μ t) / (t - λ - i w)` on `ℝ`. -/
def cauchyGaborAtomFun (w : ℂ) (lam mu t : ℝ) : ℂ :=
  Complex.exp (-2 * Real.pi * Complex.I * (mu : ℂ) * (t : ℂ)) /
    ((t : ℂ) - (lam : ℂ) - Complex.I * w)

theorem cauchyGaborAtomFun_def (w : ℂ) (lam mu : ℝ) :
    cauchyGaborAtomFun w lam mu = fun t : ℝ ↦
      Complex.exp (-2 * Real.pi * Complex.I * (mu : ℂ) * (t : ℂ)) /
        ((t : ℂ) - (lam : ℂ) - Complex.I * w) := by rfl

@[simp, grind =] theorem cauchyGaborAtomFun_apply (w : ℂ) (lam mu t : ℝ) :
    cauchyGaborAtomFun w lam mu t =
      Complex.exp (-2 * Real.pi * Complex.I * (mu : ℂ) * (t : ℂ)) /
        ((t : ℂ) - (lam : ℂ) - Complex.I * w) := by rfl

/-- `cauchyGaborAtomFun w lam mu` equals `timeFreqShiftFun lam (-mu) (cauchyKernelFun w)`. -/
theorem cauchyGaborAtomFun_eq_timeFreqShiftFun (w : ℂ) (lam mu t : ℝ) :
    cauchyGaborAtomFun w lam mu t = timeFreqShiftFun lam (-mu) (cauchyKernelFun w) t := by
  simp only [cauchyGaborAtomFun_apply, timeFreqShiftFun_apply, cauchyKernelFun_apply,
    Complex.ofReal_neg, Complex.ofReal_sub, div_eq_mul_inv]
  congr 2
  ring

/-- Continuity of `cauchyGaborAtomFun w lam mu` for `w.re ≠ 0`. -/
theorem continuous_cauchyGaborAtomFun {w : ℂ} (hw : w.re ≠ 0) (lam mu : ℝ) :
    Continuous (cauchyGaborAtomFun w lam mu) :=
  Continuous.div (by fun_prop) (by fun_prop) fun t h ↦
    sub_I_mul_ne_zero hw (t - lam) (by push_cast; linear_combination h)

private lemma norm_exp_ofReal_im (c : ℝ) : ‖Complex.exp ((c : ℂ) * Complex.I)‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I c

/-- Pointwise norm identity `‖cauchyGaborAtomFun w lam mu t‖ = ‖cauchyKernelFun w (t - lam)‖`. -/
theorem norm_cauchyGaborAtomFun (w : ℂ) (lam mu t : ℝ) :
    ‖cauchyGaborAtomFun w lam mu t‖ = ‖cauchyKernelFun w (t - lam)‖ := by
  rw [cauchyGaborAtomFun_eq_timeFreqShiftFun, timeFreqShiftFun_apply, norm_mul,
    show 2 * (Real.pi : ℂ) * Complex.I * ((-mu : ℝ) : ℂ) * (t : ℂ) =
      ((-2 * Real.pi * mu * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
    norm_exp_ofReal_im, one_mul]

/-- The Cauchy Gabor atom `timeFreqShiftLp lam (-mu) (cauchyKernelLp w hw)` in `L²(ℝ, ℂ)`. -/
def cauchyGaborAtomLp (w : ℂ) (hw : w.re ≠ 0) (lam mu : ℝ) : Lp ℂ 2 (volume : Measure ℝ) :=
  timeFreqShiftLp lam (-mu) (cauchyKernelLp w hw)

theorem cauchyGaborAtomLp_def (w : ℂ) (hw : w.re ≠ 0) (lam mu : ℝ) :
    cauchyGaborAtomLp w hw lam mu = timeFreqShiftLp lam (-mu) (cauchyKernelLp w hw) := by rfl

/-- Almost-everywhere evaluation formula for `cauchyGaborAtomLp`. -/
theorem coeFn_cauchyGaborAtomLp (w : ℂ) (hw : w.re ≠ 0) (lam mu : ℝ) :
    (cauchyGaborAtomLp w hw lam mu : ℝ → ℂ) =ᵐ[volume] cauchyGaborAtomFun w lam mu :=
  (coeFn_timeFreqShiftLp_toLp lam (-mu) (memLp_cauchyKernelFun hw)).mono fun t ht ↦
    ht.trans (cauchyGaborAtomFun_eq_timeFreqShiftFun w lam mu t).symm

@[simp, grind =] theorem cauchyGaborAtomLp_zero_zero (w : ℂ) (hw : w.re ≠ 0) :
    cauchyGaborAtomLp w hw 0 0 = cauchyKernelLp w hw := by
  rw [cauchyGaborAtomLp_def, neg_zero, timeFreqShiftLp_zero_zero]

@[simp] theorem norm_cauchyGaborAtomLp (w : ℂ) (hw : w.re ≠ 0) (lam mu : ℝ) :
    ‖cauchyGaborAtomLp w hw lam mu‖ = ‖cauchyKernelLp w hw‖ :=
  (timeFreqShiftLp lam (-mu)).norm_map (cauchyKernelLp w hw)

/-- Every Cauchy Gabor atom is nonzero in `L²(ℝ, ℂ)`. -/
theorem cauchyGaborAtomLp_ne_zero (w : ℂ) (hw : w.re ≠ 0) (lam mu : ℝ) :
    cauchyGaborAtomLp w hw lam mu ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_cauchyGaborAtomLp]
  exact (norm_cauchyKernelLp_pos w hw).ne'

/-- Modulation shifts the frequency parameter of `cauchyGaborAtomLp` by `-b`. -/
theorem modulateLp_cauchyGaborAtomLp (b : ℝ) (w : ℂ) (hw : w.re ≠ 0) (lam mu : ℝ) :
    modulateLp b (cauchyGaborAtomLp w hw lam mu) = cauchyGaborAtomLp w hw lam (mu - b) := by
  rw [cauchyGaborAtomLp_def, cauchyGaborAtomLp_def, timeFreqShiftLp_apply, timeFreqShiftLp_apply,
    ← modulateLp_add, show b + -mu = -(mu - b) by ring]

/-- Translation shifts the time parameter of `cauchyGaborAtomLp` up to a unimodular phase. -/
theorem translateLp_cauchyGaborAtomLp (a : ℝ) (w : ℂ) (hw : w.re ≠ 0) (lam mu : ℝ) :
    translateLp a (cauchyGaborAtomLp w hw lam mu) =
      Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (mu : ℂ)) •
        cauchyGaborAtomLp w hw (lam + a) mu := by
  rw [cauchyGaborAtomLp_def, cauchyGaborAtomLp_def, timeFreqShiftLp_apply,
    translateLp_modulateLp_comm, timeFreqShiftLp_apply, ← translateLp_add, add_comm a lam,
    ← timeFreqShiftLp_apply]
  congr 2
  push_cast
  ring

/-- Irregular Cauchy Gabor system `{φ_{λ, μ}}_{(λ, μ) ∈ Λ × M}` in `L²(ℝ, ℂ)`. -/
def cauchyGaborSystemLp (w : ℂ) (hw : w.re ≠ 0) (Λ M : Set ℝ) :
    ↥Λ × ↥M → Lp ℂ 2 (volume : Measure ℝ) :=
  fun p ↦ cauchyGaborAtomLp w hw p.1 p.2

theorem cauchyGaborSystemLp_def (w : ℂ) (hw : w.re ≠ 0) (Λ M : Set ℝ) :
    cauchyGaborSystemLp w hw Λ M = fun p ↦ cauchyGaborAtomLp w hw p.1 p.2 := by rfl

@[simp, grind =] theorem cauchyGaborSystemLp_apply (w : ℂ) (hw : w.re ≠ 0) (Λ M : Set ℝ)
    (p : ↥Λ × ↥M) :
    cauchyGaborSystemLp w hw Λ M p = cauchyGaborAtomLp w hw p.1 p.2 := by rfl

/-- Predicate that `cauchyGaborSystemLp w hw Λ M` forms an `(A, B)`-Hilbert frame in `L²(ℝ, ℂ)`. -/
def IsCauchyGaborFrameWith (w : ℂ) (hw : w.re ≠ 0) (Λ M : Set ℝ) (A B : ℝ) : Prop :=
  InnerProductSpace.IsHilbertFrame ℂ (cauchyGaborSystemLp w hw Λ M) A B

theorem isCauchyGaborFrameWith_def (w : ℂ) (hw : w.re ≠ 0) (Λ M : Set ℝ) (A B : ℝ) :
    IsCauchyGaborFrameWith w hw Λ M A B =
      InnerProductSpace.IsHilbertFrame ℂ (cauchyGaborSystemLp w hw Λ M) A B := by rfl

@[simp, grind =] theorem isCauchyGaborFrameWith_iff {w : ℂ} {hw : w.re ≠ 0} {Λ M : Set ℝ}
    {A B : ℝ} :
    IsCauchyGaborFrameWith w hw Λ M A B ↔
      InnerProductSpace.IsHilbertFrame ℂ (cauchyGaborSystemLp w hw Λ M) A B := by rfl

/-- Predicate that `cauchyGaborSystemLp w hw Λ M` forms a Hilbert frame in `L²(ℝ, ℂ)`. -/
def IsCauchyGaborFrame (w : ℂ) (hw : w.re ≠ 0) (Λ M : Set ℝ) : Prop :=
  ∃ A B : ℝ, IsCauchyGaborFrameWith w hw Λ M A B

theorem isCauchyGaborFrame_def (w : ℂ) (hw : w.re ≠ 0) (Λ M : Set ℝ) :
    IsCauchyGaborFrame w hw Λ M = ∃ A B : ℝ, IsCauchyGaborFrameWith w hw Λ M A B := by rfl

@[simp, grind =] theorem isCauchyGaborFrame_iff {w : ℂ} {hw : w.re ≠ 0} {Λ M : Set ℝ} :
    IsCauchyGaborFrame w hw Λ M ↔ ∃ A B : ℝ, IsCauchyGaborFrameWith w hw Λ M A B := by rfl

/-- Packaging explicit frame bounds into `IsCauchyGaborFrame`. -/
theorem IsCauchyGaborFrameWith.isCauchyGaborFrame {w : ℂ} {hw : w.re ≠ 0} {Λ M : Set ℝ}
    {A B : ℝ} (hf : IsCauchyGaborFrameWith w hw Λ M A B) :
    IsCauchyGaborFrame w hw Λ M :=
  ⟨A, B, hf⟩

/-- Any Cauchy Gabor frame has a nonempty time-shift set `Λ`. -/
theorem IsCauchyGaborFrameWith.nonempty_left {w : ℂ} {hw : w.re ≠ 0} {Λ M : Set ℝ} {A B : ℝ}
    (hf : IsCauchyGaborFrameWith w hw Λ M A B) : Λ.Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  subst hemp
  exact cauchyKernelLp_ne_zero w hw
    (hf.eq_zero_of_forall_inner_eq_zero fun p ↦ False.elim (Set.notMem_empty _ p.1.2))

/-- Any Cauchy Gabor frame has a nonempty frequency-shift set `M`. -/
theorem IsCauchyGaborFrameWith.nonempty_right {w : ℂ} {hw : w.re ≠ 0} {Λ M : Set ℝ} {A B : ℝ}
    (hf : IsCauchyGaborFrameWith w hw Λ M A B) : M.Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  subst hemp
  exact cauchyKernelLp_ne_zero w hw
    (hf.eq_zero_of_forall_inner_eq_zero fun p ↦ False.elim (Set.notMem_empty _ p.2.2))

/-- Any Cauchy Gabor frame has a nonempty time-shift set `Λ`. -/
theorem IsCauchyGaborFrame.nonempty_left {w : ℂ} {hw : w.re ≠ 0} {Λ M : Set ℝ}
    (hf : IsCauchyGaborFrame w hw Λ M) : Λ.Nonempty := by
  obtain ⟨_, _, h⟩ := hf; exact h.nonempty_left

/-- Any Cauchy Gabor frame has a nonempty frequency-shift set `M`. -/
theorem IsCauchyGaborFrame.nonempty_right {w : ℂ} {hw : w.re ≠ 0} {Λ M : Set ℝ}
    (hf : IsCauchyGaborFrame w hw Λ M) : M.Nonempty := by
  obtain ⟨_, _, h⟩ := hf; exact h.nonempty_right

/-! ### 3. Conjugation duality and half-plane reflection symmetry -/

private lemma lp_star_star (f : Lp ℂ 2 (volume : Measure ℝ)) : star (star f) = f := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_star (star f), Lp.coeFn_star f] with t h1 h2
  rw [h1, Pi.star_apply, h2, Pi.star_apply, star_star]

private lemma lp_norm_star (f : Lp ℂ 2 (volume : Measure ℝ)) : ‖star f‖ = ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (Lp.coeFn_star f)]
  exact congrArg ENNReal.toReal
    (eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable f).star (Lp.aestronglyMeasurable f)
      (.of_forall fun _ ↦ norm_star _))

/-- Conjugated Cauchy Gabor atom `star (cauchyGaborAtomLp w hw lam mu)` in `L²(ℝ, ℂ)`. -/
def conjCauchyGaborAtomLp (w : ℂ) (hw : w.re ≠ 0) (lam mu : ℝ) : Lp ℂ 2 (volume : Measure ℝ) :=
  star (cauchyGaborAtomLp w hw lam mu)

theorem conjCauchyGaborAtomLp_def (w : ℂ) (hw : w.re ≠ 0) (lam mu : ℝ) :
    conjCauchyGaborAtomLp w hw lam mu = star (cauchyGaborAtomLp w hw lam mu) := by rfl

/-- Almost-everywhere evaluation formula for `conjCauchyGaborAtomLp`. -/
theorem coeFn_conjCauchyGaborAtomLp (w : ℂ) (hw : w.re ≠ 0) (lam mu : ℝ) :
    (conjCauchyGaborAtomLp w hw lam mu : ℝ → ℂ) =ᵐ[volume]
      fun t ↦ star (cauchyGaborAtomFun w lam mu t) := by
  filter_upwards [Lp.coeFn_star (cauchyGaborAtomLp w hw lam mu),
    coeFn_cauchyGaborAtomLp w hw lam mu] with t h1 h2
  rw [conjCauchyGaborAtomLp_def, h1, Pi.star_apply, h2]

@[simp] theorem star_cauchyGaborAtomLp (w : ℂ) (hw : w.re ≠ 0) (lam mu : ℝ) :
    star (cauchyGaborAtomLp w hw lam mu) = conjCauchyGaborAtomLp w hw lam mu := by rfl

@[simp] theorem star_conjCauchyGaborAtomLp (w : ℂ) (hw : w.re ≠ 0) (lam mu : ℝ) :
    star (conjCauchyGaborAtomLp w hw lam mu) = cauchyGaborAtomLp w hw lam mu :=
  lp_star_star (cauchyGaborAtomLp w hw lam mu)

@[simp] theorem norm_conjCauchyGaborAtomLp (w : ℂ) (hw : w.re ≠ 0) (lam mu : ℝ) :
    ‖conjCauchyGaborAtomLp w hw lam mu‖ = ‖cauchyKernelLp w hw‖ := by
  rw [conjCauchyGaborAtomLp_def, lp_norm_star, norm_cauchyGaborAtomLp]

/-- Every conjugated Cauchy Gabor atom is nonzero in `L²(ℝ, ℂ)`. -/
theorem conjCauchyGaborAtomLp_ne_zero (w : ℂ) (hw : w.re ≠ 0) (lam mu : ℝ) :
    conjCauchyGaborAtomLp w hw lam mu ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_conjCauchyGaborAtomLp]
  exact (norm_cauchyKernelLp_pos w hw).ne'

/-- Modulation shifts the frequency parameter of `conjCauchyGaborAtomLp` by `+b`. -/
theorem modulateLp_conjCauchyGaborAtomLp (b : ℝ) (w : ℂ) (hw : w.re ≠ 0) (lam mu : ℝ) :
    modulateLp b (conjCauchyGaborAtomLp w hw lam mu) = conjCauchyGaborAtomLp w hw lam (mu + b) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_modulateLp b (conjCauchyGaborAtomLp w hw lam mu),
    coeFn_conjCauchyGaborAtomLp w hw lam mu,
    coeFn_conjCauchyGaborAtomLp w hw lam (mu + b)] with t hmod h1 h2
  rw [hmod, modulateFun_apply, h1, h2]
  simp only [cauchyGaborAtomFun_apply, Complex.ofReal_add, RCLike.star_def, map_div₀,
    ← Complex.exp_conj, map_mul, map_add, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  rw [mul_div_assoc', ← Complex.exp_add]
  congr 2
  ring

/-- Translation shifts the time parameter of `conjCauchyGaborAtomLp` up to a unimodular phase. -/
theorem translateLp_conjCauchyGaborAtomLp (a : ℝ) (w : ℂ) (hw : w.re ≠ 0) (lam mu : ℝ) :
    translateLp a (conjCauchyGaborAtomLp w hw lam mu) =
      Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (mu : ℂ)) •
        conjCauchyGaborAtomLp w hw (lam + a) mu := by
  refine Lp.ext ?_
  filter_upwards [coeFn_translateLp a (conjCauchyGaborAtomLp w hw lam mu),
    (measurePreserving_sub_right volume a).quasiMeasurePreserving.ae_eq_comp
      (coeFn_conjCauchyGaborAtomLp w hw lam mu),
    Lp.coeFn_smul (Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (mu : ℂ)))
      (conjCauchyGaborAtomLp w hw (lam + a) mu),
    coeFn_conjCauchyGaborAtomLp w hw (lam + a) mu] with t htr h1 hsm h2
  simp only [Function.comp_apply, translateFun_apply, Pi.smul_apply, smul_eq_mul] at htr h1 hsm
  rw [htr, h1, hsm, h2]
  simp only [cauchyGaborAtomFun_apply, Complex.ofReal_sub, Complex.ofReal_add, RCLike.star_def,
    map_div₀, ← Complex.exp_conj, map_mul, map_add, map_sub, map_neg, map_ofNat,
    Complex.conj_ofReal, Complex.conj_I]
  rw [mul_div_assoc', ← Complex.exp_add]
  congr 1
  · congr 1; ring
  · ring

/-- For any `f ∈ L²(ℝ, ℂ)` and `w.re ≠ 0`, `t ↦ f t * cauchyGaborAtomFun w lam mu t` is Lebesgue
integrable on `ℝ`. -/
theorem integrable_mul_cauchyGaborAtomFun {w : ℂ} (hw : w.re ≠ 0) (lam mu : ℝ)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Integrable (fun t : ℝ ↦ f t * cauchyGaborAtomFun w lam mu t) volume := by
  refine (L2.integrable_inner (conjCauchyGaborAtomLp w hw lam mu) f).congr ?_
  filter_upwards [coeFn_conjCauchyGaborAtomLp w hw lam mu] with t ht
  rw [RCLike.inner_apply, ht, ← RCLike.star_def, star_star]

/-- Time-domain Cauchy inner product
`⟪conjCauchyGaborAtomLp w hw lam mu, f⟫_ℂ = ∫ f(t) φ_{λ,μ}(t)`. -/
theorem inner_conjCauchyGaborAtomLp_eq_time_integral (w : ℂ) (hw : w.re ≠ 0) (lam mu : ℝ)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ⟪conjCauchyGaborAtomLp w hw lam mu, f⟫_ℂ =
      ∫ t : ℝ, f t * cauchyGaborAtomFun w lam mu t := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_conjCauchyGaborAtomLp w hw lam mu] with t ht
  rw [RCLike.inner_apply, ht, ← RCLike.star_def, star_star]

/-- Sesquilinear conjugation identity `⟪φ_{λ,μ}, star f⟫_ℂ = star ⟪star φ_{λ,μ}, f⟫_ℂ`. -/
theorem inner_cauchyGaborAtomLp_star_eq (w : ℂ) (hw : w.re ≠ 0) (lam mu : ℝ)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ⟪cauchyGaborAtomLp w hw lam mu, star f⟫_ℂ =
      star ⟪conjCauchyGaborAtomLp w hw lam mu, f⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def, RCLike.star_def, ← integral_conj]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_cauchyGaborAtomLp w hw lam mu, Lp.coeFn_star f,
    coeFn_conjCauchyGaborAtomLp w hw lam mu] with t ha hsf hca
  rw [RCLike.inner_apply, RCLike.inner_apply, ha, hsf, Pi.star_apply, hca,
    RCLike.star_def, map_mul, starRingEnd_self_apply]

/-- Norm duality
`‖⟪cauchyGaborAtomLp w hw lam mu, star f⟫_ℂ‖ = ‖⟪conjCauchyGaborAtomLp w hw lam mu, f⟫_ℂ‖`. -/
theorem norm_inner_cauchyGaborAtomLp_star_eq (w : ℂ) (hw : w.re ≠ 0) (lam mu : ℝ)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖⟪cauchyGaborAtomLp w hw lam mu, star f⟫_ℂ‖ =
      ‖⟪conjCauchyGaborAtomLp w hw lam mu, f⟫_ℂ‖ := by
  rw [inner_cauchyGaborAtomLp_star_eq, norm_star]

/-- Dual norm identity
`‖⟪conjCauchyGaborAtomLp w hw lam mu, star f⟫_ℂ‖ = ‖⟪cauchyGaborAtomLp w hw lam mu, f⟫_ℂ‖`. -/
theorem norm_inner_conjCauchyGaborAtomLp_star_eq (w : ℂ) (hw : w.re ≠ 0) (lam mu : ℝ)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖⟪conjCauchyGaborAtomLp w hw lam mu, star f⟫_ℂ‖ =
      ‖⟪cauchyGaborAtomLp w hw lam mu, f⟫_ℂ‖ := by
  simpa only [lp_star_star] using (norm_inner_cauchyGaborAtomLp_star_eq w hw lam mu (star f)).symm

/-- Conjugated-atom characterization of `IsCauchyGaborFrameWith` matching the analysis coefficients
`c_{λ, μ} = ⟪φ_{λ, μ}, bar f⟫ = ⟪conjCauchyGaborAtomLp w hw λ μ, f⟫_ℂ`. -/
theorem isCauchyGaborFrameWith_iff_conj {w : ℂ} {hw : w.re ≠ 0} {Λ M : Set ℝ} {A B : ℝ} :
    IsCauchyGaborFrameWith w hw Λ M A B ↔
      0 < A ∧ A ≤ B ∧ ∀ f : Lp ℂ 2 (volume : Measure ℝ),
        Summable (fun p : ↥Λ × ↥M ↦ ‖⟪conjCauchyGaborAtomLp w hw p.1 p.2, f⟫_ℂ‖ ^ 2) ∧
          A * ‖f‖ ^ 2 ≤ (∑' p : ↥Λ × ↥M, ‖⟪conjCauchyGaborAtomLp w hw p.1 p.2, f⟫_ℂ‖ ^ 2) ∧
          (∑' p : ↥Λ × ↥M, ‖⟪conjCauchyGaborAtomLp w hw p.1 p.2, f⟫_ℂ‖ ^ 2) ≤ B * ‖f‖ ^ 2 := by
  rw [isCauchyGaborFrameWith_iff, InnerProductSpace.isHilbertFrame_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun hf f ↦ ?_, fun hf f ↦ ?_⟩
  · simpa only [cauchyGaborSystemLp_apply, norm_inner_cauchyGaborAtomLp_star_eq, lp_norm_star]
      using hf (star f)
  · simpa only [cauchyGaborSystemLp_apply, norm_inner_conjCauchyGaborAtomLp_star_eq, lp_norm_star]
      using hf (star f)

/-- Conjugated-atom characterization of `IsCauchyGaborFrame`. -/
theorem isCauchyGaborFrame_iff_conj {w : ℂ} {hw : w.re ≠ 0} {Λ M : Set ℝ} :
    IsCauchyGaborFrame w hw Λ M ↔
      ∃ A B : ℝ, 0 < A ∧ A ≤ B ∧ ∀ f : Lp ℂ 2 (volume : Measure ℝ),
        Summable (fun p : ↥Λ × ↥M ↦ ‖⟪conjCauchyGaborAtomLp w hw p.1 p.2, f⟫_ℂ‖ ^ 2) ∧
          A * ‖f‖ ^ 2 ≤ (∑' p : ↥Λ × ↥M, ‖⟪conjCauchyGaborAtomLp w hw p.1 p.2, f⟫_ℂ‖ ^ 2) ∧
          (∑' p : ↥Λ × ↥M, ‖⟪conjCauchyGaborAtomLp w hw p.1 p.2, f⟫_ℂ‖ ^ 2) ≤ B * ‖f‖ ^ 2 := by
  simp only [isCauchyGaborFrame_iff, isCauchyGaborFrameWith_iff_conj]

private def reflectLp : Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  Lp.compMeasurePreservingₗᵢEquiv ℂ (Measure.measurePreserving_neg volume)
    (Measure.measurePreserving_neg volume) (.of_eq (funext neg_neg))

private lemma coeFn_reflectLp (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (reflectLp f : ℝ → ℂ) =ᵐ[volume] fun t ↦ f (-t) :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ (Measure.measurePreserving_neg volume)
    (Measure.measurePreserving_neg volume) (.of_eq (funext neg_neg)) f

private lemma neg_reflectLp_cauchyGaborAtomLp {w : ℂ} (hw : w.re ≠ 0) (hw' : (-w).re ≠ 0)
    (lam mu : ℝ) :
    -reflectLp (cauchyGaborAtomLp w hw lam mu) = cauchyGaborAtomLp (-w) hw' (-lam) (-mu) := by
  have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_neg (reflectLp (cauchyGaborAtomLp w hw lam mu)),
    coeFn_reflectLp (cauchyGaborAtomLp w hw lam mu),
    hmp.quasiMeasurePreserving.ae_eq_comp (coeFn_cauchyGaborAtomLp w hw lam mu),
    coeFn_cauchyGaborAtomLp (-w) hw' (-lam) (-mu)] with t hneg hrefl hatom1 hatom2
  simp only [Pi.neg_apply, Function.comp_apply] at hneg hatom1
  rw [hneg, hrefl, hatom1, hatom2]
  simp only [cauchyGaborAtomFun_apply, Complex.ofReal_neg]
  rw [show -2 * (Real.pi : ℂ) * Complex.I * (mu : ℂ) * -(t : ℂ) =
      -2 * (Real.pi : ℂ) * Complex.I * -(mu : ℂ) * (t : ℂ) by ring,
    show -(t : ℂ) - (lam : ℂ) - Complex.I * w =
      -((t : ℂ) - -(lam : ℂ) - Complex.I * -w) by ring,
    div_neg, neg_neg]

private def negSetEquiv (S : Set ℝ) : ↥(-S) ≃ ↥S where
  toFun x := ⟨-x.1, Set.mem_neg.mp x.2⟩
  invFun y := ⟨-y.1, Set.mem_neg.mpr (by simpa only [neg_neg] using y.2)⟩
  left_inv x := Subtype.ext (neg_neg x.1)
  right_inv y := Subtype.ext (neg_neg y.1)

/-- Half-plane reflection symmetry for `(A, B)`-Cauchy Gabor frames: negating `w`, `Λ`, and `M`
simultaneously preserves `IsCauchyGaborFrameWith` with identical frame bounds. -/
theorem isCauchyGaborFrameWith_neg_iff {w : ℂ} (hw : w.re ≠ 0) (hw' : (-w).re ≠ 0)
    {Λ M : Set ℝ} {A B : ℝ} :
    IsCauchyGaborFrameWith (-w) hw' (-Λ) (-M) A B ↔ IsCauchyGaborFrameWith w hw Λ M A B := by
  let e : Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
    reflectLp.trans (LinearIsometryEquiv.neg ℂ)
  let σ : ↥(-Λ) × ↥(-M) ≃ ↥Λ × ↥M := Equiv.prodCongr (negSetEquiv Λ) (negSetEquiv M)
  have hsys : cauchyGaborSystemLp (-w) hw' (-Λ) (-M) =
      fun p ↦ e ((cauchyGaborSystemLp w hw Λ M ∘ σ) p) := by
    ext1 p
    change cauchyGaborAtomLp (-w) hw' p.1.1 p.2.1 =
      -reflectLp (cauchyGaborAtomLp w hw (-p.1.1) (-p.2.1))
    rw [neg_reflectLp_cauchyGaborAtomLp hw hw' (-p.1.1) (-p.2.1), neg_neg, neg_neg]
  rw [isCauchyGaborFrameWith_iff, isCauchyGaborFrameWith_iff, hsys,
    InnerProductSpace.isHilbertFrame_map_linearIsometryEquiv_iff e,
    InnerProductSpace.isHilbertFrame_comp_equiv_iff σ]

/-- Half-plane reflection symmetry for Cauchy Gabor frames:
`IsCauchyGaborFrame (-w) hw' (-Λ) (-M) ↔ IsCauchyGaborFrame w hw Λ M`. -/
theorem isCauchyGaborFrame_neg_iff {w : ℂ} (hw : w.re ≠ 0) (hw' : (-w).re ≠ 0) {Λ M : Set ℝ} :
    IsCauchyGaborFrame (-w) hw' (-Λ) (-M) ↔ IsCauchyGaborFrame w hw Λ M :=
  exists₂_congr fun _ _ ↦ isCauchyGaborFrameWith_neg_iff hw hw'

/-! ### 4. Exact Fourier transform and Plancherel Cauchy inner product (`Re w > 0`) -/

private def conjCauchyFourierFun (w : ℂ) (lam mu : ℝ) : ℝ → ℂ :=
  (Set.Ioi mu).indicator fun ξ : ℝ ↦
    -2 * Real.pi * Complex.I *
      Complex.exp (-2 * Real.pi * Complex.I * (lam : ℂ) * ((ξ - mu : ℝ) : ℂ)) *
      Complex.exp (-2 * Real.pi * star w * ((ξ - mu : ℝ) : ℂ))

private lemma integrableOn_exp_neg_sub_Ioi {α : ℝ} (hα : 0 < α) (mu : ℝ) :
    IntegrableOn (fun ξ : ℝ ↦ Real.exp (-α * (ξ - mu))) (Set.Ioi mu) volume := by
  have h0 : Integrable ((Set.Ioi (0 : ℝ)).indicator fun u : ℝ ↦ Real.exp (-α * u)) volume :=
    (integrable_indicator_iff measurableSet_Ioi).mpr (exp_neg_integrableOn_Ioi 0 hα)
  have hshift : Integrable ((Set.Ioi mu).indicator fun ξ : ℝ ↦ Real.exp (-α * (ξ - mu))) volume :=
    (h0.comp_sub_right mu).congr (.of_forall fun ξ ↦ by
      dsimp only
      by_cases hξ : ξ ∈ Set.Ioi mu
      · rw [Set.indicator_of_mem (sub_pos.mpr hξ), Set.indicator_of_mem hξ]
      · rw [Set.indicator_of_notMem (fun h ↦ hξ (sub_pos.mp h)), Set.indicator_of_notMem hξ])
  exact (integrable_indicator_iff measurableSet_Ioi).mp hshift

private lemma norm_conjCauchyFourierFun_on_Ioi (w : ℂ) (lam mu : ℝ) {ξ : ℝ} (hξ : ξ ∈ Set.Ioi mu) :
    ‖conjCauchyFourierFun w lam mu ξ‖ =
      2 * Real.pi * Real.exp (-2 * Real.pi * w.re * (ξ - mu)) := by
  rw [conjCauchyFourierFun, Set.indicator_of_mem hξ, norm_mul, norm_mul]
  have h1 : ‖-2 * (Real.pi : ℂ) * Complex.I‖ = 2 * Real.pi := by
    rw [norm_mul, norm_mul, norm_neg, RCLike.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  have h2 : ‖Complex.exp (-2 * Real.pi * Complex.I * (lam : ℂ) * ((ξ - mu : ℝ) : ℂ))‖ = 1 := by
    rw [show -2 * (Real.pi : ℂ) * Complex.I * (lam : ℂ) * ((ξ - mu : ℝ) : ℂ) =
        ((-2 * Real.pi * lam * (ξ - mu) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      norm_exp_ofReal_im]
  have h3 : ‖Complex.exp (-2 * Real.pi * star w * ((ξ - mu : ℝ) : ℂ))‖ =
      Real.exp (-2 * Real.pi * w.re * (ξ - mu)) := by
    rw [show -2 * (Real.pi : ℂ) * star w * ((ξ - mu : ℝ) : ℂ) =
        ((-2 * Real.pi * (ξ - mu) : ℝ) : ℂ) * star w by push_cast; ring,
      Complex.norm_exp, Complex.re_ofReal_mul, RCLike.star_def, Complex.conj_re]
    congr 1; ring
  rw [h1, h2, h3, mul_one]

private lemma integrable_conjCauchyFourierFun {w : ℂ} (hw_pos : 0 < w.re) (lam mu : ℝ) :
    Integrable (conjCauchyFourierFun w lam mu) volume := by
  rw [conjCauchyFourierFun, integrable_indicator_iff measurableSet_Ioi]
  have hexp : IntegrableOn (fun ξ : ℝ ↦ 2 * Real.pi * Real.exp (-(2 * Real.pi * w.re) * (ξ - mu)))
      (Set.Ioi mu) volume :=
    (integrableOn_exp_neg_sub_Ioi (mul_pos (mul_pos two_pos Real.pi_pos) hw_pos) mu).const_mul
      (2 * Real.pi)
  refine hexp.mono' ?_ (ae_restrict_of_forall_mem measurableSet_Ioi fun ξ hξ ↦ ?_)
  · exact (by fun_prop : Continuous fun ξ : ℝ ↦
      -2 * Real.pi * Complex.I *
        Complex.exp (-2 * Real.pi * Complex.I * (lam : ℂ) * ((ξ - mu : ℝ) : ℂ)) *
        Complex.exp (-2 * Real.pi * star w * ((ξ - mu : ℝ) : ℂ))).aestronglyMeasurable
  · have hnorm := norm_conjCauchyFourierFun_on_Ioi w lam mu hξ
    rw [conjCauchyFourierFun, Set.indicator_of_mem hξ] at hnorm
    rw [hnorm]
    exact le_of_eq (by ring_nf)

private lemma memLp_conjCauchyFourierFun {w : ℂ} (hw_pos : 0 < w.re) (lam mu : ℝ) :
    MemLp (conjCauchyFourierFun w lam mu) 2 volume := by
  have hmeas : AEStronglyMeasurable (conjCauchyFourierFun w lam mu) volume :=
    (integrable_conjCauchyFourierFun hw_pos lam mu).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
  have hexp : Integrable ((Set.Ioi mu).indicator fun ξ : ℝ ↦
      (4 * Real.pi ^ 2) * Real.exp (-(4 * Real.pi * w.re) * (ξ - mu))) volume :=
    (integrable_indicator_iff measurableSet_Ioi).mpr
      ((integrableOn_exp_neg_sub_Ioi (by positivity [Real.pi_pos]) mu).const_mul (4 * Real.pi ^ 2))
  refine hexp.congr (.of_forall fun ξ ↦ ?_)
  dsimp only
  by_cases hξ : ξ ∈ Set.Ioi mu
  · rw [Set.indicator_of_mem hξ, norm_conjCauchyFourierFun_on_Ioi w lam mu hξ, mul_pow,
      ← Real.exp_nat_mul]
    congr 1
    · ring
    · congr 1; push_cast; ring
  · simp [conjCauchyFourierFun, Set.indicator_of_notMem hξ]

private lemma fourierInv_conjCauchyFourierFun {w : ℂ} (hw_pos : 0 < w.re) (lam mu t : ℝ) :
    𝓕⁻ (conjCauchyFourierFun w lam mu) t = star (cauchyGaborAtomFun w lam mu t) := by
  rw [Real.fourierInv_eq']
  simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul]
  set z : ℂ := (t : ℂ) - (lam : ℂ) + Complex.I * star w
  set c : ℂ := ((2 * Real.pi : ℝ) : ℂ) * (Complex.I * z)
  have hz_im : z.im = w.re := by
    simp [z, Complex.add_im, Complex.sub_im, Complex.mul_im, RCLike.star_def]
  have hz_ne : z ≠ 0 := fun hz0 ↦ hw_pos.ne' (by rw [← hz_im, hz0, Complex.zero_im])
  have hc_re : c.re = -2 * Real.pi * w.re := by
    rw [Complex.re_ofReal_mul, Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, one_mul,
      zero_sub, hz_im]
    ring
  have hc_neg : c.re < 0 := by rw [hc_re]; nlinarith [Real.pi_pos]
  have hc_ne : c ≠ 0 := fun h0 ↦ hc_neg.ne (by rw [h0, Complex.zero_re])
  have hshift : (∫ v : ℝ, Complex.exp (↑(2 * Real.pi * (t * v)) * Complex.I) *
        conjCauchyFourierFun w lam mu v) =
      (-2 * Real.pi * Complex.I * Complex.exp (2 * Real.pi * Complex.I * (mu : ℂ) * (t : ℂ))) *
        ∫ u in Set.Ioi (0 : ℝ), Complex.exp (c * (u : ℂ)) := by
    rw [← integral_add_right_eq_self _ mu]
    have hind : (fun u : ℝ ↦ Complex.exp (↑(2 * Real.pi * (t * (u + mu))) * Complex.I) *
          conjCauchyFourierFun w lam mu (u + mu)) =
        (Set.Ioi (0 : ℝ)).indicator fun u : ℝ ↦
          (-2 * Real.pi * Complex.I * Complex.exp (2 * Real.pi * Complex.I * (mu : ℂ) * (t : ℂ))) *
            Complex.exp (c * (u : ℂ)) := by
      ext u
      by_cases hu : u ∈ Set.Ioi (0 : ℝ)
      · have hum : u + mu ∈ Set.Ioi mu := Set.mem_Ioi.mpr (by linarith [Set.mem_Ioi.mp hu])
        rw [Set.indicator_of_mem hu, conjCauchyFourierFun, Set.indicator_of_mem hum,
          add_sub_cancel_right]
        have hlhs :
            Complex.exp (↑(2 * Real.pi * (t * (u + mu))) * Complex.I) *
              (-2 * Real.pi * Complex.I *
                Complex.exp (-2 * Real.pi * Complex.I * (lam : ℂ) * (u : ℂ)) *
                Complex.exp (-2 * Real.pi * star w * (u : ℂ))) =
            (-2 * Real.pi * Complex.I) *
              Complex.exp (↑(2 * Real.pi * (t * (u + mu))) * Complex.I +
                (-2 * Real.pi * Complex.I * (lam : ℂ) * (u : ℂ) +
                  -2 * Real.pi * star w * (u : ℂ))) := by
          simp only [Complex.exp_add]; ring
        have hrhs :
            (-2 * Real.pi * Complex.I *
              Complex.exp (2 * Real.pi * Complex.I * (mu : ℂ) * (t : ℂ))) *
              Complex.exp (c * (u : ℂ)) =
            (-2 * Real.pi * Complex.I) *
              Complex.exp (2 * Real.pi * Complex.I * (mu : ℂ) * (t : ℂ) + c * (u : ℂ)) := by
          simp only [Complex.exp_add]; ring
        rw [hlhs, hrhs]
        congr 2
        simp only [c, z]; push_cast
        linear_combination -2 * (Real.pi : ℂ) * (u : ℂ) * star w * Complex.I_sq
      · have hum : u + mu ∉ Set.Ioi mu :=
          fun h ↦ hu (Set.mem_Ioi.mpr (by linarith [Set.mem_Ioi.mp h]))
        simp [conjCauchyFourierFun, hu, hum]
    rw [hind, integral_indicator measurableSet_Ioi, integral_const_mul]
  have hftc : ∫ u in Set.Ioi (0 : ℝ), Complex.exp (c * (u : ℂ)) = -c⁻¹ := by
    let F : ℝ → ℂ := fun u ↦ Complex.exp (c * (u : ℂ)) / c
    have hderiv : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivAt F (Complex.exp (c * (u : ℂ))) u := fun u _ ↦ by
      have hd1 : HasDerivAt (fun x : ℝ ↦ c * (x : ℂ)) c u := by
        simpa only [Complex.ofReal_one, mul_one] using (hasDerivAt_id' u).ofReal_comp.const_mul c
      simpa only [F, mul_div_cancel_right₀ _ hc_ne] using hd1.cexp.div_const c
    have hint_c : IntegrableOn (fun u : ℝ ↦ Complex.exp (c * (u : ℂ))) (Set.Ioi 0) volume := by
      refine (exp_neg_integrableOn_Ioi 0 (neg_pos.mpr hc_neg)).mono'
        (by fun_prop : Continuous fun u : ℝ ↦ Complex.exp (c * (u : ℂ))).aestronglyMeasurable ?_
      refine .of_forall fun u ↦ ?_
      rw [Complex.norm_exp]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, neg_neg,
        le_rfl]
    have htend : Tendsto F atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hnormF : (fun u : ℝ ↦ ‖F u‖) = fun u : ℝ ↦ Real.exp (c.re * u) / ‖c‖ := by
        ext u; simp [F, Complex.norm_exp]
      rw [hnormF, show (0 : ℝ) = 0 / ‖c‖ by simp]
      exact (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg hc_neg)).div_const ‖c‖
    have hI := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_c htend
    simpa [F, Complex.exp_zero, one_div] using hI
  rw [hshift, hftc]
  have h2pi_ne : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
      Complex.I_ne_zero
  have hstar : star (cauchyGaborAtomFun w lam mu t) =
      Complex.exp (2 * Real.pi * Complex.I * (mu : ℂ) * (t : ℂ)) / z := by
    simp only [cauchyGaborAtomFun_apply, RCLike.star_def, map_div₀, ← Complex.exp_conj, map_mul,
      map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_sub]
    congr 1
    · congr 1; ring
    · simp only [z, RCLike.star_def]; ring
  rw [hstar]
  simp only [c, Complex.ofReal_mul, Complex.ofReal_ofNat]
  field_simp [h2pi_ne, hz_ne]

private lemma coeFn_fourierInv_toLp {g : ℝ → ℂ} (hg : Integrable g volume)
    (hg₂ : MemLp g 2 volume) :
    ⇑(𝓕⁻ (hg₂.toLp g) : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume] 𝓕⁻ g := by
  refine Lp.ae_eq_of_toTemperedDistribution_apply_eq _ hg.continuous_fourierInv.locallyIntegrable
    fun φ ↦ ?_
  rw [← Lp.fourierInv_toTemperedDistribution_eq]
  exact Lp.fourierInv_toTemperedDistribution_apply _ hg hg₂.coeFn_toLp φ

/-- **Exact `L²` Fourier transform of `conjCauchyGaborAtomLp` for `0 < w.re`.** -/
theorem coeFn_fourier_conjCauchyGaborAtomLp {w : ℂ} {hw : w.re ≠ 0} (hw_pos : 0 < w.re)
    (lam mu : ℝ) :
    ⇑(Lp.fourierTransformₗᵢ ℝ ℂ (conjCauchyGaborAtomLp w hw lam mu)) =ᵐ[volume]
      (Set.Ioi mu).indicator (fun ξ : ℝ ↦
        -2 * Real.pi * Complex.I *
          Complex.exp (-2 * Real.pi * Complex.I * (lam : ℂ) * ((ξ - mu : ℝ) : ℂ)) *
          Complex.exp (-2 * Real.pi * star w * ((ξ - mu : ℝ) : ℂ))) := by
  have hg₁ := integrable_conjCauchyFourierFun hw_pos lam mu
  have hg₂ := memLp_conjCauchyFourierFun hw_pos lam mu
  set G : Lp ℂ 2 (volume : Measure ℝ) := hg₂.toLp (conjCauchyFourierFun w lam mu)
  have heq : conjCauchyGaborAtomLp w hw lam mu = (Lp.fourierTransformₗᵢ ℝ ℂ).symm G := by
    refine Lp.ext ?_
    filter_upwards [coeFn_conjCauchyGaborAtomLp w hw lam mu, coeFn_fourierInv_toLp hg₁ hg₂] with
      t ht1 ht2
    rw [ht1, ← fourierInv_conjCauchyFourierFun hw_pos lam mu t]
    exact ht2.symm
  rw [heq, (Lp.fourierTransformₗᵢ ℝ ℂ).apply_symm_apply G]
  exact hg₂.coeFn_toLp

/-- For `0 < w.re` and `f ∈ L²(ℝ, ℂ)`, the frequency-side Cauchy pairing integrand is integrable
on `(mu, ∞)`. -/
theorem integrableOn_fourier_mul_exp_Ioi {w : ℂ} (hw_pos : 0 < w.re) (lam mu : ℝ)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    IntegrableOn (fun ξ : ℝ ↦
      Complex.exp (2 * Real.pi * Complex.I * (lam : ℂ) * ((ξ - mu : ℝ) : ℂ)) *
        Complex.exp (-2 * Real.pi * w * ((ξ - mu : ℝ) : ℂ)) *
        (Lp.fourierTransformₗᵢ ℝ ℂ f) ξ) (Set.Ioi mu) volume := by
  have hw : w.re ≠ 0 := hw_pos.ne'
  have hc_ne : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
      Complex.I_ne_zero
  have hint := ((L2.integrable_inner
      (Lp.fourierTransformₗᵢ ℝ ℂ (conjCauchyGaborAtomLp w hw lam mu))
      (Lp.fourierTransformₗᵢ ℝ ℂ f)).integrableOn (s := Set.Ioi mu)).const_mul
    ((2 : ℂ) * Real.pi * Complex.I)⁻¹
  refine hint.congr ?_
  filter_upwards [ae_restrict_of_ae (coeFn_fourier_conjCauchyGaborAtomLp (hw := hw) hw_pos lam mu),
    ae_restrict_mem measurableSet_Ioi] with ξ hF hξ
  rw [hF, Set.indicator_of_mem hξ, RCLike.inner_apply]
  simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    ← Complex.exp_conj, RCLike.star_def, starRingEnd_self_apply]
  have he1 : -(2 : ℂ) * Real.pi * -Complex.I * (lam : ℂ) * ((ξ - mu : ℝ) : ℂ) =
      2 * Real.pi * Complex.I * (lam : ℂ) * ((ξ - mu : ℝ) : ℂ) := by ring
  rw [he1]
  field_simp [hc_ne]

/-- **Plancherel Cauchy inner product formula (`0 < w.re`).** -/
theorem inner_conjCauchyGaborAtomLp_eq_integral {w : ℂ} {hw : w.re ≠ 0} (hw_pos : 0 < w.re)
    (lam mu : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ⟪conjCauchyGaborAtomLp w hw lam mu, f⟫_ℂ =
      2 * Real.pi * Complex.I * ∫ ξ in Set.Ioi mu,
        Complex.exp (2 * Real.pi * Complex.I * (lam : ℂ) * ((ξ - mu : ℝ) : ℂ)) *
          Complex.exp (-2 * Real.pi * w * ((ξ - mu : ℝ) : ℂ)) *
          (Lp.fourierTransformₗᵢ ℝ ℂ f) ξ := by
  rw [← Lp.inner_fourier_eq, L2.inner_def]
  change ∫ ξ : ℝ, ⟪(Lp.fourierTransformₗᵢ ℝ ℂ (conjCauchyGaborAtomLp w hw lam mu)) ξ,
    (Lp.fourierTransformₗᵢ ℝ ℂ f) ξ⟫_ℂ = _
  rw [← integral_const_mul, ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_fourier_conjCauchyGaborAtomLp hw_pos lam mu] with ξ hF
  rw [hF]
  by_cases hξ : ξ ∈ Set.Ioi mu
  · rw [Set.indicator_of_mem hξ, Set.indicator_of_mem hξ, RCLike.inner_apply]
    simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
      ← Complex.exp_conj, RCLike.star_def, starRingEnd_self_apply]
    have he1 : -(2 : ℂ) * Real.pi * -Complex.I * (lam : ℂ) * ((ξ - mu : ℝ) : ℂ) =
        2 * Real.pi * Complex.I * (lam : ℂ) * ((ξ - mu : ℝ) : ℂ) := by ring
    rw [he1]
    ring
  · rw [Set.indicator_of_notMem hξ, Set.indicator_of_notMem hξ, inner_zero_left]

/-- Exact Gram pairing of two conjugated Cauchy Gabor atoms sharing `lam` when `0 < w.re` and
`mu₁ ≤ mu₂`. -/
theorem inner_conjCauchyGaborAtomLp_self_of_le {w : ℂ} {hw : w.re ≠ 0} (hw_pos : 0 < w.re)
    (lam : ℝ) {mu₁ mu₂ : ℝ} (hmu : mu₁ ≤ mu₂) :
    ⟪conjCauchyGaborAtomLp w hw lam mu₁, conjCauchyGaborAtomLp w hw lam mu₂⟫_ℂ =
      ((Real.pi / w.re : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (lam : ℂ) * ((mu₂ - mu₁ : ℝ) : ℂ)) *
        Complex.exp (-2 * Real.pi * w * ((mu₂ - mu₁ : ℝ) : ℂ)) := by
  rw [inner_conjCauchyGaborAtomLp_eq_integral hw_pos]
  have hsub : Set.Ioi mu₂ ⊆ Set.Ioi mu₁ := Set.Ioi_subset_Ioi hmu
  have hind : ∫ ξ in Set.Ioi mu₁,
        Complex.exp (2 * Real.pi * Complex.I * (lam : ℂ) * ((ξ - mu₁ : ℝ) : ℂ)) *
          Complex.exp (-2 * Real.pi * w * ((ξ - mu₁ : ℝ) : ℂ)) *
          (Lp.fourierTransformₗᵢ ℝ ℂ (conjCauchyGaborAtomLp w hw lam mu₂)) ξ =
      ∫ ξ in Set.Ioi mu₂,
        (-2 * Real.pi * Complex.I *
          Complex.exp (2 * Real.pi * Complex.I * (lam : ℂ) * ((mu₂ - mu₁ : ℝ) : ℂ)) *
          Complex.exp (-2 * Real.pi * w * ((mu₂ - mu₁ : ℝ) : ℂ))) *
          ((Real.exp (-(4 * Real.pi * w.re) * (ξ - mu₂)) : ℝ) : ℂ) := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_fourier_conjCauchyGaborAtomLp (hw := hw) hw_pos lam mu₂] with ξ hF
    by_cases hξ2 : ξ ∈ Set.Ioi mu₂
    · have hξ1 : ξ ∈ Set.Ioi mu₁ := hsub hξ2
      rw [Set.indicator_of_mem hξ1, Set.indicator_of_mem hξ2, hF, Set.indicator_of_mem hξ2,
        Complex.ofReal_exp]
      have hlhs :
          Complex.exp (2 * Real.pi * Complex.I * (lam : ℂ) * ((ξ - mu₁ : ℝ) : ℂ)) *
            Complex.exp (-2 * Real.pi * w * ((ξ - mu₁ : ℝ) : ℂ)) *
            (-2 * Real.pi * Complex.I *
              Complex.exp (-2 * Real.pi * Complex.I * (lam : ℂ) * ((ξ - mu₂ : ℝ) : ℂ)) *
              Complex.exp (-2 * Real.pi * star w * ((ξ - mu₂ : ℝ) : ℂ))) =
          (-2 * Real.pi * Complex.I) *
            Complex.exp (2 * Real.pi * Complex.I * (lam : ℂ) * ((ξ - mu₁ : ℝ) : ℂ) +
              (-2 * Real.pi * w * ((ξ - mu₁ : ℝ) : ℂ) +
                (-2 * Real.pi * Complex.I * (lam : ℂ) * ((ξ - mu₂ : ℝ) : ℂ) +
                  -2 * Real.pi * star w * ((ξ - mu₂ : ℝ) : ℂ)))) := by
        simp only [Complex.exp_add]; ring
      have hrhs :
          (-2 * Real.pi * Complex.I *
            Complex.exp (2 * Real.pi * Complex.I * (lam : ℂ) * ((mu₂ - mu₁ : ℝ) : ℂ)) *
            Complex.exp (-2 * Real.pi * w * ((mu₂ - mu₁ : ℝ) : ℂ))) *
            Complex.exp ↑(-(4 * Real.pi * w.re) * (ξ - mu₂)) =
          (-2 * Real.pi * Complex.I) *
            Complex.exp (2 * Real.pi * Complex.I * (lam : ℂ) * ((mu₂ - mu₁ : ℝ) : ℂ) +
              (-2 * Real.pi * w * ((mu₂ - mu₁ : ℝ) : ℂ) +
                ↑(-(4 * Real.pi * w.re) * (ξ - mu₂)))) := by
        simp only [Complex.exp_add]; ring
      rw [hlhs, hrhs]
      congr 2
      have hw_add : w + star w = 2 * (w.re : ℂ) := by
        rw [RCLike.star_def, Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat]
      push_cast
      linear_combination -2 * (Real.pi : ℂ) * ((ξ : ℂ) - (mu₂ : ℂ)) * hw_add
    · rw [Set.indicator_of_notMem hξ2]
      by_cases hξ1 : ξ ∈ Set.Ioi mu₁
      · rw [Set.indicator_of_mem hξ1, hF, Set.indicator_of_notMem hξ2, mul_zero]
      · rw [Set.indicator_of_notMem hξ1]
  rw [hind, integral_const_mul, integral_complex_ofReal]
  have hreal_int : ∫ ξ in Set.Ioi mu₂, Real.exp (-(4 * Real.pi * w.re) * (ξ - mu₂)) =
      (4 * Real.pi * w.re)⁻¹ := by
    set α : ℝ := 4 * Real.pi * w.re
    have hα : 0 < α := by positivity [Real.pi_pos]
    let F : ℝ → ℝ := fun ξ ↦ -α⁻¹ * Real.exp (-α * (ξ - mu₂))
    have hderiv : ∀ ξ ∈ Set.Ici mu₂, HasDerivAt F (Real.exp (-α * (ξ - mu₂))) ξ := fun ξ _ ↦ by
      have hd1 : HasDerivAt (fun x : ℝ ↦ -α * (x - mu₂)) (-α) ξ := by
        simpa only [mul_one] using ((hasDerivAt_id' ξ).sub_const mu₂).const_mul (-α)
      refine (hd1.exp.const_mul (-α⁻¹)).congr_deriv ?_
      field_simp [hα.ne']
    have hint_r : IntegrableOn (fun ξ : ℝ ↦ Real.exp (-α * (ξ - mu₂))) (Set.Ioi mu₂) volume :=
      integrableOn_exp_neg_sub_Ioi hα mu₂
    have htend : Tendsto F atTop (𝓝 0) := by
      rw [show (0 : ℝ) = -α⁻¹ * 0 by simp]
      exact (Real.tendsto_exp_atBot.comp
        ((tendsto_atTop_add_const_right atTop (-mu₂) tendsto_id).const_mul_atTop_of_neg
          (neg_lt_zero.mpr hα))).const_mul (-α⁻¹)
    have hI := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_r htend
    rw [hI]
    simp only [F, sub_self, mul_zero, Real.exp_zero]
    ring
  rw [hreal_int, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_div]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hw_ne : (w.re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw_pos.ne'
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  calc 2 * (Real.pi : ℂ) * Complex.I *
      ((-2 * Real.pi * Complex.I *
        Complex.exp (2 * Real.pi * Complex.I * (lam : ℂ) * ((mu₂ - mu₁ : ℝ) : ℂ)) *
        Complex.exp (-2 * Real.pi * w * ((mu₂ - mu₁ : ℝ) : ℂ))) *
        (4 * (Real.pi : ℂ) * (w.re : ℂ))⁻¹)
    _ = (-4 * (Real.pi : ℂ) ^ 2 * (Complex.I * Complex.I) * (4 * (Real.pi : ℂ) * (w.re : ℂ))⁻¹) *
        Complex.exp (2 * Real.pi * Complex.I * (lam : ℂ) * ((mu₂ - mu₁ : ℝ) : ℂ)) *
        Complex.exp (-2 * Real.pi * w * ((mu₂ - mu₁ : ℝ) : ℂ)) := by ring
    _ = ((Real.pi : ℂ) / (w.re : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (lam : ℂ) * ((mu₂ - mu₁ : ℝ) : ℂ)) *
        Complex.exp (-2 * Real.pi * w * ((mu₂ - mu₁ : ℝ) : ℂ)) := by
      rw [hI2]; congr 2; field_simp [hpi, hw_ne]

/-- Exact squared `L²` norm `‖cauchyKernelLp w hw‖ ^ 2 = π / |w.re|` for all `w.re ≠ 0`. -/
theorem norm_cauchyKernelLp_sq (w : ℂ) (hw : w.re ≠ 0) :
    ‖cauchyKernelLp w hw‖ ^ 2 = Real.pi / |w.re| := by
  have hpos_case : ∀ {z : ℂ} (hz : z.re ≠ 0), 0 < z.re →
      ‖cauchyKernelLp z hz‖ ^ 2 = Real.pi / z.re := fun {z} hz hz_pos ↦ by
    have hself := congrArg RCLike.re
      (inner_conjCauchyGaborAtomLp_self_of_le (hw := hz) hz_pos 0 (le_refl (0 : ℝ)))
    rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re,
      norm_conjCauchyGaborAtomLp] at hself
    simpa only [sub_self, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
      RCLike.re_eq_complex_re, Complex.ofReal_re] using hself
  rcases lt_or_gt_of_ne hw with hneg | hpos
  · have hw' : (-w).re ≠ 0 := by simp [hw]
    have hpos' : 0 < (-w).re := by simp [hneg]
    have heq : ‖cauchyKernelLp w hw‖ = ‖cauchyKernelLp (-w) hw'‖ := by
      rw [← cauchyGaborAtomLp_zero_zero w hw, ← cauchyGaborAtomLp_zero_zero (-w) hw']
      simpa only [neg_zero, norm_neg, LinearIsometryEquiv.norm_map] using
        congrArg norm (neg_reflectLp_cauchyGaborAtomLp hw hw' 0 0)
    rw [heq, hpos_case hw' hpos', Complex.neg_re, abs_of_neg hneg]
  · rw [hpos_case hw hpos, abs_of_pos hpos]

end Papers.arxiv_2104_01121
