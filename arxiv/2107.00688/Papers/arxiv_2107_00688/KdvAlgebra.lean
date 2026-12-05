module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Alberto Grünbaum, "Commuting integral and
   differential operators and the master symmetries of the Korteweg–de Vries equation",
   arXiv:2107.00688, https://arxiv.org/abs/2107.00688, DOI:
   https://doi.org/10.1088/1361-6420/ac11c6. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The KdV Hierarchy, Master Symmetries, and Their Lie Algebra

Formalization of Section 4 (`\eqref{trans}`–`\eqref{Niuh}`, the KdV translation hierarchy
`\mathbb{X}_j`, the master symmetries `\tau_j`, explicit formulas `\tau_0, \tau_1, \tau_2`, and
the infinite Lie algebra `[\mathbb{X}_j, \mathbb{X}_l] = 0`,
`[\mathbb{X}_j, \tau_l] = -(j + 1/2) \mathbb{X}_{l+j}`, and
`[\tau_j, \tau_l] = (l - j) \tau_{l+j}`) for functions smooth and decaying like `O(x^{-2-m})`
near `+∞`.

## Main declarations

* `Papers.arxiv_2107_00688.SmoothRightDecay`: functions smooth on `(R, +∞)` whose `m`-th
  derivatives decay as `O(x^{-2-m})` as `x → +∞`.
* `rightAntideriv`: integration operator `\partial_x^{-1}` normalized to vanish at `+∞`.
* `kdvEq`, `kdvNext`, `kdvTrans0`, `kdvTrans`, `kdvMaster0`, `kdvMaster`.
* `kdvTrans_one_eq_neg_kdvEq`, `kdvMaster_zero_eq`, `kdvMaster_one_eq`, `kdvMaster_two_eq`.
* `dirDeriv`, `vfBracket`, `PolyInEps`, `IsPolyVF`, `lieDerivNext`.
* `kdvNext_dirDeriv_leibniz`, `nijenhuis_kdvNext`, `lieDerivNext_kdvNext`,
  `lieDerivNext_trans`, `lieDerivNext_master`.
* `vfBracket_kdvTrans_kdvTrans`, `vfBracket_kdvTrans_kdvMaster`, `vfBracket_kdvMaster_kdvMaster`.

## Source correspondence

* Section 4 of `main.tex` (`arXiv:2107.00688`), lines 678–815.

## Notes

* Line 723 writes `\mathbb{X}_j(u) = \mathbb{N}_u^j u_x, j = 2, 3, 4, \dots`; the formula holds
  for all `j ≥ 0` (with `\mathbb{X}_1 = -\mathrm{KdV}(u)`).
-/

public section

namespace Papers.arxiv_2107_00688

open scoped Topology ContDiff
open MeasureTheory Filter Set

/-! ### 1. Right-Decaying Smooth Functions -/

/-- General decay class of functions smooth on `(R, +∞)` whose `m`-th derivative is bounded by
`C * x ^ (-p - m)` for large `x`. -/
private def SmoothRightDecayOf (p : ℤ) (R : ℝ) (f : ℝ → ℝ) : Prop :=
  0 ≤ R ∧ ContDiffOn ℝ ∞ f (Set.Ioi R) ∧
    ∀ m : ℕ, ∃ C R₀ : ℝ, 0 ≤ C ∧ R < R₀ ∧
      ∀ x : ℝ, R₀ ≤ x → |iteratedDeriv m f x| ≤ C * x ^ (-p - (m : ℤ))

/-- Functions smooth on `(R, +∞)` (`0 ≤ R`) whose `m`-th derivative decays as `O(x^{-2-m})` as
`x → +∞`. This class contains rational KdV/bispectral potentials `V_k(x) ~ c / x^2`. -/
def SmoothRightDecay (R : ℝ) (f : ℝ → ℝ) : Prop :=
  0 ≤ R ∧ ContDiffOn ℝ ∞ f (Set.Ioi R) ∧
    ∀ m : ℕ, ∃ C R₀ : ℝ, 0 ≤ C ∧ R < R₀ ∧
      ∀ x : ℝ, R₀ ≤ x → |iteratedDeriv m f x| ≤ C * x ^ (-2 - (m : ℤ))

theorem smoothRightDecay_def (R : ℝ) (f : ℝ → ℝ) :
    SmoothRightDecay R f ↔
      0 ≤ R ∧ ContDiffOn ℝ ∞ f (Set.Ioi R) ∧
        ∀ m : ℕ, ∃ C R₀ : ℝ, 0 ≤ C ∧ R < R₀ ∧
          ∀ x : ℝ, R₀ ≤ x → |iteratedDeriv m f x| ≤ C * x ^ (-2 - (m : ℤ)) := by
  simp [SmoothRightDecay]

theorem SmoothRightDecay.nonneg {R : ℝ} {f : ℝ → ℝ} (hf : SmoothRightDecay R f) : 0 ≤ R := by
  rw [smoothRightDecay_def] at hf; exact hf.1

theorem SmoothRightDecay.contDiffOn {R : ℝ} {f : ℝ → ℝ} (hf : SmoothRightDecay R f) :
    ContDiffOn ℝ ∞ f (Set.Ioi R) := by
  rw [smoothRightDecay_def] at hf; exact hf.2.1

theorem SmoothRightDecay.contDiffAt {R : ℝ} {f : ℝ → ℝ} (hf : SmoothRightDecay R f)
    {x : ℝ} (hx : R < x) : ContDiffAt ℝ ∞ f x :=
  hf.contDiffOn.contDiffAt (Ioi_mem_nhds hx)

theorem SmoothRightDecay.differentiableAt {R : ℝ} {f : ℝ → ℝ} (hf : SmoothRightDecay R f)
    {x : ℝ} (hx : R < x) : DifferentiableAt ℝ f x :=
  (hf.contDiffAt hx).differentiableAt (by simp)

theorem SmoothRightDecay.hasDerivAt {R : ℝ} {f : ℝ → ℝ} (hf : SmoothRightDecay R f)
    {x : ℝ} (hx : R < x) : HasDerivAt f (_root_.deriv f x) x :=
  (hf.differentiableAt hx).hasDerivAt

theorem SmoothRightDecay.bound {R : ℝ} {f : ℝ → ℝ} (hf : SmoothRightDecay R f) (m : ℕ) :
    ∃ C R₀ : ℝ, 0 ≤ C ∧ R < R₀ ∧
      ∀ x : ℝ, R₀ ≤ x → |_root_.iteratedDeriv m f x| ≤ C * x ^ (-2 - (m : ℤ)) := by
  rw [smoothRightDecay_def] at hf; exact hf.2.2 m

private lemma toDecayOf {R : ℝ} {f : ℝ → ℝ} (hf : SmoothRightDecay R f) :
    SmoothRightDecayOf 2 R f :=
  ⟨hf.nonneg, hf.contDiffOn, hf.bound⟩

private lemma ofDecayOf {R : ℝ} {f : ℝ → ℝ} (hf : SmoothRightDecayOf 2 R f) :
    SmoothRightDecay R f := by
  rw [smoothRightDecay_def]; exact hf

private lemma decayOf_mono {p q : ℤ} {R : ℝ} {f : ℝ → ℝ} (hqp : q ≤ p)
    (hf : SmoothRightDecayOf p R f) : SmoothRightDecayOf q R f := by
  refine ⟨hf.1, hf.2.1, fun m ↦ ?_⟩
  obtain ⟨C, R₀, hC, hR₀, hbd⟩ := hf.2.2 m
  refine ⟨C, max R₀ 1, hC, lt_of_lt_of_le hR₀ (le_max_left _ _), fun x hx ↦ ?_⟩
  have hle : x ^ (-p - (m : ℤ)) ≤ x ^ (-q - (m : ℤ)) :=
    zpow_le_zpow_right₀ (le_trans (le_max_right _ _) hx) (by omega)
  exact (hbd x (le_trans (le_max_left _ _) hx)).trans (mul_le_mul_of_nonneg_left hle hC)

private lemma decayOf_congr {p : ℤ} {R : ℝ} {f g : ℝ → ℝ} (hfg : Set.EqOn f g (Set.Ioi R))
    (hf : SmoothRightDecayOf p R f) : SmoothRightDecayOf p R g := by
  refine ⟨hf.1, hf.2.1.congr fun x hx ↦ (hfg hx).symm, fun m ↦ ?_⟩
  obtain ⟨C, R₀, hC, hR₀, hbd⟩ := hf.2.2 m
  exact ⟨C, R₀, hC, hR₀, fun x hx ↦ by
    rw [← hfg.iteratedDeriv_of_isOpen isOpen_Ioi m (lt_of_lt_of_le hR₀ hx)]; exact hbd x hx⟩

theorem SmoothRightDecay.congr_Ioi {R : ℝ} {f g : ℝ → ℝ}
    (hfg : Set.EqOn f g (Set.Ioi R)) (hf : SmoothRightDecay R f) :
    SmoothRightDecay R g :=
  ofDecayOf (decayOf_congr hfg (toDecayOf hf))

private lemma decayOf_zero {p : ℤ} {R : ℝ} (hR : 0 ≤ R) : SmoothRightDecayOf p R 0 :=
  ⟨hR, contDiffOn_const, fun _ ↦ ⟨0, R + 1, le_rfl, by linarith, fun _ _ ↦ by simp⟩⟩

private lemma decayOf_neg {p : ℤ} {R : ℝ} {f : ℝ → ℝ} (hf : SmoothRightDecayOf p R f) :
    SmoothRightDecayOf p R (-f) := by
  refine ⟨hf.1, hf.2.1.neg, fun m ↦ ?_⟩
  obtain ⟨C, R₀, hC, hR₀, hbd⟩ := hf.2.2 m
  exact ⟨C, R₀, hC, hR₀, fun x hx ↦ by simpa [iteratedDeriv_neg] using hbd x hx⟩

private lemma decayOf_add {p : ℤ} {R : ℝ} {f g : ℝ → ℝ} (hf : SmoothRightDecayOf p R f)
    (hg : SmoothRightDecayOf p R g) : SmoothRightDecayOf p R (f + g) := by
  refine ⟨hf.1, hf.2.1.add hg.2.1, fun m ↦ ?_⟩
  obtain ⟨Cf, Rf, hCf, hRf, hbdf⟩ := hf.2.2 m
  obtain ⟨Cg, Rg, hCg, hRg, hbdg⟩ := hg.2.2 m
  refine ⟨Cf + Cg, max Rf Rg, add_nonneg hCf hCg, lt_of_lt_of_le hRf (le_max_left _ _), ?_⟩
  intro x hx
  have hxR : R < x := lt_of_lt_of_le hRf (le_trans (le_max_left _ _) hx)
  rw [iteratedDeriv_add ((hf.2.1.contDiffAt (Ioi_mem_nhds hxR)).of_le (by simp))
    ((hg.2.1.contDiffAt (Ioi_mem_nhds hxR)).of_le (by simp))]
  exact (abs_add_le _ _).trans (by
    linarith [hbdf x (le_trans (le_max_left _ _) hx), hbdg x (le_trans (le_max_right _ _) hx)])

private lemma decayOf_sub {p : ℤ} {R : ℝ} {f g : ℝ → ℝ} (hf : SmoothRightDecayOf p R f)
    (hg : SmoothRightDecayOf p R g) : SmoothRightDecayOf p R (f - g) := by
  simpa [sub_eq_add_neg] using decayOf_add hf (decayOf_neg hg)

private lemma decayOf_smul {p : ℤ} {R : ℝ} (c : ℝ) {f : ℝ → ℝ} (hf : SmoothRightDecayOf p R f) :
    SmoothRightDecayOf p R (fun x ↦ c * f x) := by
  refine ⟨hf.1, contDiffOn_const.mul hf.2.1, fun m ↦ ?_⟩
  obtain ⟨C, R₀, hC, hR₀, hbd⟩ := hf.2.2 m
  exact ⟨|c| * C, R₀, mul_nonneg (abs_nonneg c) hC, hR₀, fun x hx ↦ by
    rw [iteratedDeriv_const_mul_field, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hbd x hx) (abs_nonneg c)⟩

private lemma decayOf_mul {p q : ℤ} {R : ℝ} {f g : ℝ → ℝ} (hf : SmoothRightDecayOf p R f)
    (hg : SmoothRightDecayOf q R g) : SmoothRightDecayOf (p + q) R (f * g) := by
  refine ⟨hf.1, hf.2.1.mul hg.2.1, fun m ↦ ?_⟩
  choose Cf Rf hCf hRf hbdf using hf.2.2
  choose Cg Rg hCg hRg hbdg using hg.2.2
  have hne : (Finset.range (m + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ m)⟩
  let R₀ := max (R + 1)
    (max ((Finset.range (m + 1)).sup' hne Rf) ((Finset.range (m + 1)).sup' hne Rg))
  let C := ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * Cf i * Cg (m - i)
  refine ⟨C, R₀, Finset.sum_nonneg fun i _ ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hCf i)) (hCg (m - i)),
    lt_of_lt_of_le (by linarith) (le_max_left _ _), fun x hx ↦ ?_⟩
  have hxR : R < x := lt_of_lt_of_le (lt_of_lt_of_le (by linarith) (le_max_left _ _)) hx
  have hx_pos : 0 < x := lt_of_le_of_lt hf.1 hxR
  rw [iteratedDeriv_mul ((hf.2.1.contDiffAt (Ioi_mem_nhds hxR)).of_le (by simp))
    ((hg.2.1.contDiffAt (Ioi_mem_nhds hxR)).of_le (by simp))]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i hi ↦ ?_).trans_eq
    (Finset.sum_mul _ _ _).symm)
  have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hRf_le : Rf i ≤ x := le_trans (Finset.le_sup' Rf hi)
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hx))
  have hRg_le : Rg (m - i) ≤ x := le_trans (Finset.le_sup' Rg
    (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le _ _))))
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hx))
  have hexp : x ^ (-p - (i : ℤ)) * x ^ (-q - ((m - i : ℕ) : ℤ)) =
      x ^ (-(p + q) - (m : ℤ)) := by
    rw [← zpow_add₀ hx_pos.ne']; congr 1; omega
  rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (hbdf i x hRf_le) (Nat.cast_nonneg _))
    (hbdg (m - i) x hRg_le) (abs_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hCf i) (by positivity)))).trans_eq ?_
  rw [← hexp]; ring

private lemma decayOf_deriv {p : ℤ} {R : ℝ} {f : ℝ → ℝ} (hf : SmoothRightDecayOf p R f) :
    SmoothRightDecayOf (p + 1) R (deriv f) := by
  refine ⟨hf.1, hf.2.1.deriv_of_isOpen isOpen_Ioi le_rfl, fun m ↦ ?_⟩
  obtain ⟨C, R₀, hC, hR₀, hbd⟩ := hf.2.2 (m + 1)
  exact ⟨C, R₀, hC, hR₀, fun x hx ↦ by
    rw [← iteratedDeriv_succ', show -(p + 1) - (m : ℤ) = -p - ((m + 1 : ℕ) : ℤ) by omega]
    exact hbd x hx⟩

private lemma decayOf_iteratedDeriv {p : ℤ} {R : ℝ} {f : ℝ → ℝ}
    (hf : SmoothRightDecayOf p R f) (k : ℕ) : SmoothRightDecayOf (p + k) R (iteratedDeriv k f) := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    rw [iteratedDeriv_succ, show p + ((k + 1 : ℕ) : ℤ) = (p + k) + 1 by omega]
    exact decayOf_deriv ih

private lemma iteratedDeriv_x_mul (m : ℕ) {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ (m + 1) f x) :
    iteratedDeriv (m + 1) (fun t ↦ t * f t) x =
      x * iteratedDeriv (m + 1) f x + (m + 1 : ℝ) * iteratedDeriv m f x := by
  have hmul := iteratedDeriv_mul (n := m + 1) (contDiffAt_id : ContDiffAt ℝ (m + 1) id x) hf
  have hfn : (id * f : ℝ → ℝ) = fun t ↦ t * f t := rfl
  rw [hfn, Finset.sum_range_succ', Finset.sum_range_succ'] at hmul
  have hsum0 : ∑ i ∈ Finset.range m,
      ↑((m + 1).choose (i + 1 + 1)) * iteratedDeriv (i + 1 + 1) (id : ℝ → ℝ) x *
        iteratedDeriv (m + 1 - (i + 1 + 1)) f x = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by simp [iteratedDeriv_id]
  have hid0 : iteratedDeriv 0 (id : ℝ → ℝ) x = x := by simp
  have hid1 : iteratedDeriv 1 (id : ℝ → ℝ) x = 1 := by simp [iteratedDeriv_id]
  rw [hmul, hsum0, hid0, hid1]
  simp only [zero_add, Nat.choose_one_right, Nat.cast_add, Nat.cast_one, mul_one,
    Nat.choose_zero_right, one_mul, Nat.sub_zero, Nat.add_sub_cancel]; ring

private lemma decayOf_mul_x {p : ℤ} {R : ℝ} {f : ℝ → ℝ} (hf : SmoothRightDecayOf p R f) :
    SmoothRightDecayOf (p - 1) R (fun x ↦ x * f x) := by
  refine ⟨hf.1, contDiffOn_id.mul hf.2.1, fun m ↦ ?_⟩
  cases m with
  | zero =>
    obtain ⟨C, R₀, hC, hR₀, hbd⟩ := hf.2.2 0
    refine ⟨C, R₀, hC, hR₀, fun x hx ↦ ?_⟩
    have hx_pos : 0 < x := lt_of_le_of_lt hf.1 (lt_of_lt_of_le hR₀ hx)
    have h0 := hbd x hx
    simp only [iteratedDeriv_zero, Nat.cast_zero, sub_zero] at h0 ⊢
    rw [abs_mul, abs_of_pos hx_pos]
    refine (mul_le_mul_of_nonneg_left h0 hx_pos.le).trans_eq ?_
    rw [show x * (C * x ^ (-p)) = C * (x ^ (1 : ℤ) * x ^ (-p)) by rw [zpow_one]; ring,
      ← zpow_add₀ hx_pos.ne']
    congr 2; omega
  | succ m =>
    obtain ⟨C₁, R₁, hC₁, hR₁, hbd₁⟩ := hf.2.2 (m + 1)
    obtain ⟨C₀, R₀, hC₀, hR₀, hbd₀⟩ := hf.2.2 m
    refine ⟨C₁ + (m + 1 : ℝ) * C₀, max R₁ R₀,
      add_nonneg hC₁ (mul_nonneg (by positivity) hC₀),
      lt_of_lt_of_le hR₁ (le_max_left _ _), fun x hx ↦ ?_⟩
    have hxR : R < x := lt_of_lt_of_le hR₁ (le_trans (le_max_left _ _) hx)
    have hx_pos : 0 < x := lt_of_le_of_lt hf.1 hxR
    rw [iteratedDeriv_x_mul m ((hf.2.1.contDiffAt (Ioi_mem_nhds hxR)).of_le (by simp))]
    have hexp1 : x * x ^ (-p - ((m + 1 : ℕ) : ℤ)) = x ^ (-(p - 1) - ((m + 1 : ℕ) : ℤ)) := by
      nth_rw 1 [← zpow_one x]; rw [mul_comm, ← zpow_add₀ hx_pos.ne']; congr 1; omega
    have hexp0 : x ^ (-p - (m : ℤ)) = x ^ (-(p - 1) - ((m + 1 : ℕ) : ℤ)) := by congr 1; omega
    have hm1_nonneg : (0 : ℝ) ≤ (m + 1 : ℝ) := by positivity
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hx_pos, abs_of_nonneg hm1_nonneg]
    calc
      x * |iteratedDeriv (m + 1) f x| + (m + 1 : ℝ) * |iteratedDeriv m f x|
        ≤ x * (C₁ * x ^ (-p - ((m + 1 : ℕ) : ℤ))) +
            (m + 1 : ℝ) * (C₀ * x ^ (-p - (m : ℤ))) :=
          add_le_add (mul_le_mul_of_nonneg_left (hbd₁ x (le_trans (le_max_left _ _) hx)) hx_pos.le)
            (mul_le_mul_of_nonneg_left (hbd₀ x (le_trans (le_max_right _ _) hx)) hm1_nonneg)
      _ = C₁ * (x * x ^ (-p - ((m + 1 : ℕ) : ℤ))) +
            (m + 1 : ℝ) * C₀ * x ^ (-p - (m : ℤ)) := by ring
      _ = (C₁ + (m + 1 : ℝ) * C₀) * x ^ (-(p - 1) - ((m + 1 : ℕ) : ℤ)) := by
          rw [hexp1, hexp0]; ring

private lemma decayOf_tendsto_zero {p : ℤ} {R : ℝ} {f : ℝ → ℝ} (hp : 1 ≤ p)
    (hf : SmoothRightDecayOf p R f) : Tendsto f atTop (𝓝 0) := by
  obtain ⟨C, R₀, hC, hR₀, hbd⟩ := (decayOf_mono hp hf).2.2 0
  have hlim : Tendsto (fun x : ℝ ↦ C * x ^ (-1 : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop zero_lt_one).const_mul C
  refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
    squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [Ici_mem_atTop (max R₀ 1)] with x hx
  have h0 := hbd x (le_trans (le_max_left _ _) hx)
  simp only [iteratedDeriv_zero, Nat.cast_zero, sub_zero] at h0
  rw [Real.norm_eq_abs, show x ^ (-1 : ℝ) = x ^ (-1 : ℤ) by
    rw [← Real.rpow_intCast x (-1)]; norm_num]
  exact h0

private lemma decayOf_integrableOn_Ioi {p : ℤ} {R a : ℝ} {f : ℝ → ℝ} (hp : 2 ≤ p)
    (hf : SmoothRightDecayOf p R f) (ha : R < a) : IntegrableOn f (Set.Ioi a) := by
  have hf2 := decayOf_mono hp hf
  obtain ⟨C, R₀, hC, hR₀, hbd⟩ := hf2.2.2 0
  let M : ℝ := max a (max R₀ 1)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) (le_max_right _ _))
  have hInt_Icc : IntegrableOn f (Set.Icc a M) :=
    (hf2.2.1.continuousOn.mono (show Set.Icc a M ⊆ Set.Ioi R from
      fun _ ht ↦ lt_of_lt_of_le ha ht.1)).integrableOn_Icc
  have hdom : IntegrableOn (fun t : ℝ ↦ C * t ^ (-2 : ℝ)) (Set.Ioi M) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hM_pos).const_mul C
  have hmeas : AEStronglyMeasurable f (volume.restrict (Set.Ioi M)) :=
    (hf2.2.1.continuousOn.mono fun _ ht ↦
      lt_trans (lt_of_lt_of_le ha (le_max_left _ _)) ht).aestronglyMeasurable measurableSet_Ioi
  have hInt_Ioi : IntegrableOn f (Set.Ioi M) := by
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have h0 := hbd x (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hx.le))
    simp only [iteratedDeriv_zero, Nat.cast_zero, sub_zero] at h0
    rw [Real.norm_eq_abs, show x ^ (-2 : ℝ) = x ^ (-2 : ℤ) by
      rw [← Real.rpow_intCast x (-2)]; norm_num]
    exact h0
  refine (hInt_Icc.union hInt_Ioi).mono_set fun t ht ↦
    (le_or_gt t M).imp (fun h ↦ ⟨ht.le, h⟩) id

theorem SmoothRightDecay.zero {R : ℝ} (hR : 0 ≤ R) : SmoothRightDecay R 0 :=
  ofDecayOf (decayOf_zero hR)

theorem SmoothRightDecay.neg {R : ℝ} {f : ℝ → ℝ} (hf : SmoothRightDecay R f) :
    SmoothRightDecay R (-f) := ofDecayOf (decayOf_neg (toDecayOf hf))

theorem SmoothRightDecay.add {R : ℝ} {f g : ℝ → ℝ} (hf : SmoothRightDecay R f)
    (hg : SmoothRightDecay R g) : SmoothRightDecay R (f + g) :=
  ofDecayOf (decayOf_add (toDecayOf hf) (toDecayOf hg))

theorem SmoothRightDecay.sub {R : ℝ} {f g : ℝ → ℝ} (hf : SmoothRightDecay R f)
    (hg : SmoothRightDecay R g) : SmoothRightDecay R (f - g) :=
  ofDecayOf (decayOf_sub (toDecayOf hf) (toDecayOf hg))

theorem SmoothRightDecay.smul {R : ℝ} (c : ℝ) {f : ℝ → ℝ} (hf : SmoothRightDecay R f) :
    SmoothRightDecay R (fun x ↦ c * f x) := ofDecayOf (decayOf_smul c (toDecayOf hf))

theorem SmoothRightDecay.mul {R : ℝ} {f g : ℝ → ℝ} (hf : SmoothRightDecay R f)
    (hg : SmoothRightDecay R g) : SmoothRightDecay R (f * g) :=
  ofDecayOf (decayOf_mono (by omega : (2 : ℤ) ≤ 2 + 2) (decayOf_mul (toDecayOf hf) (toDecayOf hg)))

theorem SmoothRightDecay.deriv {R : ℝ} {f : ℝ → ℝ} (hf : SmoothRightDecay R f) :
    SmoothRightDecay R (_root_.deriv f) :=
  ofDecayOf (decayOf_mono (by omega : (2 : ℤ) ≤ 2 + 1) (decayOf_deriv (toDecayOf hf)))

theorem SmoothRightDecay.iteratedDeriv {R : ℝ} {f : ℝ → ℝ} (hf : SmoothRightDecay R f)
    (k : ℕ) : SmoothRightDecay R (_root_.iteratedDeriv k f) :=
  ofDecayOf (decayOf_mono (by omega : (2 : ℤ) ≤ 2 + k)
    (decayOf_iteratedDeriv (toDecayOf hf) k))

theorem SmoothRightDecay.mul_x_deriv {R : ℝ} {f : ℝ → ℝ} (hf : SmoothRightDecay R f) :
    SmoothRightDecay R (fun x ↦ x * _root_.deriv f x) :=
  ofDecayOf (decayOf_mul_x (decayOf_deriv (toDecayOf hf)))

theorem SmoothRightDecay.tendsto_zero_atTop {R : ℝ} {f : ℝ → ℝ}
    (hf : SmoothRightDecay R f) : Tendsto f atTop (𝓝 0) :=
  decayOf_tendsto_zero (by omega) (toDecayOf hf)

theorem SmoothRightDecay.tendsto_mul_x_zero_atTop {R : ℝ} {f : ℝ → ℝ}
    (hf : SmoothRightDecay R f) : Tendsto (fun x ↦ x * f x) atTop (𝓝 0) :=
  decayOf_tendsto_zero (by omega) (decayOf_mul_x (toDecayOf hf))

theorem SmoothRightDecay.integrableOn_Ioi {R a : ℝ} {f : ℝ → ℝ}
    (hf : SmoothRightDecay R f) (ha : R < a) : IntegrableOn f (Set.Ioi a) :=
  decayOf_integrableOn_Ioi (by omega) (toDecayOf hf) ha

/-! ### 2. Integration Operator Vanishing at `+∞` -/

/-- Integration operator `\partial_x^{-1} f(x) = -\int_x^{+\infty} f(t)\,dt` normalized to
vanish at `+∞`. -/
noncomputable def rightAntideriv (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  -∫ t in Set.Ioi x, f t

theorem rightAntideriv_def (f : ℝ → ℝ) (x : ℝ) :
    rightAntideriv f x = -∫ t in Set.Ioi x, f t := by simp [rightAntideriv]

@[simp]
theorem rightAntideriv_apply (f : ℝ → ℝ) (x : ℝ) :
    rightAntideriv f x = -∫ t in Set.Ioi x, f t := by simp [rightAntideriv]

theorem rightAntideriv_congr_Ioi {R : ℝ} {f g : ℝ → ℝ} (hfg : Set.EqOn f g (Set.Ioi R))
    {x : ℝ} (hx : R ≤ x) : rightAntideriv f x = rightAntideriv g x := by
  simp only [rightAntideriv_apply]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ hfg (lt_of_le_of_lt hx ht)

theorem rightAntideriv_neg (f : ℝ → ℝ) (x : ℝ) :
    rightAntideriv (-f) x = -rightAntideriv f x := by simp [rightAntideriv_apply, integral_neg]

theorem rightAntideriv_smul (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    rightAntideriv (fun t ↦ c * f t) x = c * rightAntideriv f x := by
  simp only [rightAntideriv_apply, integral_const_mul, mul_neg]

theorem rightAntideriv_add {R : ℝ} {f g : ℝ → ℝ} {x : ℝ} (hf : SmoothRightDecay R f)
    (hg : SmoothRightDecay R g) (hx : R < x) :
    rightAntideriv (f + g) x = rightAntideriv f x + rightAntideriv g x := by
  simp only [rightAntideriv_apply, Pi.add_apply]
  rw [integral_add (hf.integrableOn_Ioi hx) (hg.integrableOn_Ioi hx)]; ring

theorem rightAntideriv_sub {R : ℝ} {f g : ℝ → ℝ} {x : ℝ} (hf : SmoothRightDecay R f)
    (hg : SmoothRightDecay R g) (hx : R < x) :
    rightAntideriv (f - g) x = rightAntideriv f x - rightAntideriv g x := by
  simp only [rightAntideriv_apply, Pi.sub_apply]
  rw [integral_sub (hf.integrableOn_Ioi hx) (hg.integrableOn_Ioi hx)]; ring

private lemma rightAntideriv_hasDerivAt_of {p : ℤ} {R x : ℝ} {f : ℝ → ℝ} (hp : 2 ≤ p)
    (hf : SmoothRightDecayOf p R f) (hx : R < x) : HasDerivAt (rightAntideriv f) (f x) x := by
  set a : ℝ := (R + x) / 2
  have hRa : R < a := by dsimp [a]; linarith
  have hax : a < x := by dsimp [a]; linarith
  have hInt_a : IntegrableOn f (Set.Ioi a) := decayOf_integrableOn_Ioi hp hf hRa
  have hev : rightAntideriv f =ᶠ[𝓝 x]
      fun y ↦ (-∫ t in Set.Ioi a, f t) + ∫ t in a..y, f t := by
    filter_upwards [Ioi_mem_nhds hax] with y hy
    have hsub := intervalIntegral.integral_Ioi_sub_Ioi hInt_a hy.le
    rw [rightAntideriv_apply]; linarith
  have h_int : IntervalIntegrable f volume a x := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hax.le]
    exact hInt_a.mono_set Ioc_subset_Ioi_self
  have h_cont : ContinuousAt f x := hf.2.1.continuousOn.continuousAt (Ioi_mem_nhds hx)
  have h_meas : StronglyMeasurableAtFilter f (𝓝 x) volume :=
    hf.2.1.continuousOn.stronglyMeasurableAtFilter isOpen_Ioi x hx
  have hd : HasDerivAt (fun y ↦ (-∫ t in Set.Ioi a, f t) + ∫ t in a..y, f t) (f x) x :=
    ((hasDerivAt_const x (-∫ t in Set.Ioi a, f t)).fun_add
      (intervalIntegral.integral_hasDerivAt_right h_int h_meas h_cont)).congr_deriv
      (zero_add (f x))
  exact hd.congr_of_eventuallyEq hev

theorem rightAntideriv_hasDerivAt {R x : ℝ} {f : ℝ → ℝ} (hf : SmoothRightDecay R f)
    (hx : R < x) : HasDerivAt (rightAntideriv f) (f x) x :=
  rightAntideriv_hasDerivAt_of (by omega) (toDecayOf hf) hx

theorem rightAntideriv_deriv_eq {R x : ℝ} {f : ℝ → ℝ} (hf : SmoothRightDecay R f)
    (hx : R < x) : deriv (rightAntideriv f) x = f x :=
  (rightAntideriv_hasDerivAt hf hx).deriv

theorem rightAntideriv_contDiffOn {R : ℝ} {f : ℝ → ℝ} (hf : SmoothRightDecay R f) :
    ContDiffOn ℝ ∞ (rightAntideriv f) (Set.Ioi R) := by
  rw [contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi]
  exact ⟨fun x hx ↦ (rightAntideriv_hasDerivAt hf hx).differentiableAt.differentiableWithinAt,
    hf.contDiffOn.congr fun x hx ↦ rightAntideriv_deriv_eq hf hx⟩

theorem rightAntideriv_tendsto_zero_atTop (f : ℝ → ℝ) :
    Tendsto (rightAntideriv f) atTop (𝓝 0) := by
  rw [show rightAntideriv f = fun x ↦ -∫ t in Set.Ioi x, f t from
    funext (rightAntideriv_apply f)]
  simpa only [id_eq, neg_zero] using
    (MeasureTheory.tendsto_integral_Ioi_zero (f := f) tendsto_id).neg

private lemma decayOf_rightAntideriv {p : ℤ} {R : ℝ} {f : ℝ → ℝ} (hp : 2 ≤ p)
    (hf : SmoothRightDecayOf p R f) : SmoothRightDecayOf (p - 1) R (rightAntideriv f) := by
  have hcd : ContDiffOn ℝ ∞ (rightAntideriv f) (Set.Ioi R) := by
    rw [contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi]
    exact ⟨fun x hx ↦
        (rightAntideriv_hasDerivAt_of hp hf hx).differentiableAt.differentiableWithinAt,
      hf.2.1.congr fun x hx ↦ (rightAntideriv_hasDerivAt_of hp hf hx).deriv⟩
  refine ⟨hf.1, hcd, fun m ↦ ?_⟩
  cases m with
  | zero =>
    obtain ⟨C, R₀, hC, hR₀, hbd⟩ := hf.2.2 0
    have hp1_pos : (0 : ℝ) < ((p - 1 : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < p - 1)
    refine ⟨C / ((p - 1 : ℤ) : ℝ), max R₀ 1, div_nonneg hC hp1_pos.le,
      lt_of_lt_of_le hR₀ (le_max_left _ _), fun x hx ↦ ?_⟩
    have hxR₀ : R₀ ≤ x := le_trans (le_max_left _ _) hx
    have hxR : R < x := lt_of_lt_of_le hR₀ hxR₀
    have hx_pos : 0 < x := lt_of_le_of_lt hf.1 hxR
    have hInt_f := decayOf_integrableOn_Ioi hp hf hxR
    have hInt_pow : IntegrableOn (fun t : ℝ ↦ C * t ^ ((-p : ℤ) : ℝ)) (Set.Ioi x) :=
      (integrableOn_Ioi_rpow_of_lt (by exact_mod_cast (by omega : -p < -1)) hx_pos).const_mul C
    have hle : ∫ t in Set.Ioi x, ‖f t‖ ≤ ∫ t in Set.Ioi x, C * t ^ ((-p : ℤ) : ℝ) := by
      refine setIntegral_mono_on hInt_f.norm hInt_pow measurableSet_Ioi fun t ht ↦ ?_
      have h0 := hbd t (le_trans hxR₀ ht.le)
      simp only [iteratedDeriv_zero, Nat.cast_zero, sub_zero] at h0
      rw [Real.norm_eq_abs, Real.rpow_intCast]; exact h0
    have hint_val : ∫ t in Set.Ioi x, C * t ^ ((-p : ℤ) : ℝ) =
        (C / ((p - 1 : ℤ) : ℝ)) * x ^ (-(p - 1) : ℤ) := by
      rw [integral_const_mul,
        integral_Ioi_rpow_of_lt (by exact_mod_cast (by omega : -p < -1)) hx_pos,
        show x ^ (((-p : ℤ) : ℝ) + 1) = x ^ (-(p - 1) : ℤ) by
          rw [← Real.rpow_intCast x (-(p - 1))]; congr 1; push_cast; ring,
        show ((-p : ℤ) : ℝ) + 1 = -((p - 1 : ℤ) : ℝ) by push_cast; ring]
      ring
    simp only [iteratedDeriv_zero, Nat.cast_zero, sub_zero, rightAntideriv_apply]
    rw [abs_neg, ← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans (hle.trans_eq hint_val)
  | succ k =>
    obtain ⟨C, R₀, hC, hR₀, hbd⟩ := hf.2.2 k
    refine ⟨C, R₀, hC, hR₀, fun x hx ↦ ?_⟩
    have hev : deriv (rightAntideriv f) =ᶠ[𝓝 x] f := by
      filter_upwards [Ioi_mem_nhds (lt_of_lt_of_le hR₀ hx)] with t ht
      exact (rightAntideriv_hasDerivAt_of hp hf ht).deriv
    rw [iteratedDeriv_succ', hev.iteratedDeriv_eq k,
      show -(p - 1) - ((k + 1 : ℕ) : ℤ) = -p - (k : ℤ) by omega]
    exact hbd x hx

theorem rightAntideriv_bound {R : ℝ} {f : ℝ → ℝ} (hf : SmoothRightDecay R f) :
    ∃ C R₀ : ℝ, 0 ≤ C ∧ R < R₀ ∧ ∀ x : ℝ, R₀ ≤ x → |rightAntideriv f x| ≤ C * x ^ (-1 : ℤ) := by
  obtain ⟨C, R₀, hC, hR₀, hbd⟩ := (decayOf_rightAntideriv (by omega) (toDecayOf hf)).2.2 0
  exact ⟨C, R₀, hC, hR₀, fun x hx ↦ by simpa using hbd x hx⟩

theorem SmoothRightDecay.deriv_mul_rightAntideriv {R : ℝ} {u w : ℝ → ℝ}
    (hu : SmoothRightDecay R u) (hw : SmoothRightDecay R w) :
    SmoothRightDecay R (fun x ↦ _root_.deriv u x * rightAntideriv w x) :=
  ofDecayOf (decayOf_mono (by omega : (2 : ℤ) ≤ (2 + 1) + (2 - 1))
    (decayOf_mul (decayOf_deriv (toDecayOf hu)) (decayOf_rightAntideriv (by omega) (toDecayOf hw))))

private lemma rightAntideriv_deriv_of_decay1 {R x : ℝ} {g : ℝ → ℝ}
    (hg : SmoothRightDecayOf 1 R g) (hx : R < x) : rightAntideriv (deriv g) x = g x := by
  have hint := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t ht ↦ ((hg.2.1.contDiffAt (Ioi_mem_nhds (lt_of_lt_of_le hx ht))).differentiableAt
      (by simp)).hasDerivAt)
    (decayOf_integrableOn_Ioi (by omega) (decayOf_deriv hg) hx) (decayOf_tendsto_zero (by omega) hg)
  simp only [rightAntideriv_apply, hint]; ring

theorem rightAntideriv_deriv {R x : ℝ} {f : ℝ → ℝ} (hf : SmoothRightDecay R f) (hx : R < x) :
    rightAntideriv (deriv f) x = f x :=
  rightAntideriv_deriv_of_decay1 (decayOf_mono (by omega : (1 : ℤ) ≤ 2) (toDecayOf hf)) hx

/-! ### 3. KdV Equation, Recursion Tensor, and Symmetries -/

/-- The Korteweg–de Vries differential expression `u_{xxx} - 6 u u_x`. -/
noncomputable def kdvEq (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  iteratedDeriv 3 u x - 6 * u x * deriv u x

theorem kdvEq_def (u : ℝ → ℝ) (x : ℝ) :
    kdvEq u x = iteratedDeriv 3 u x - 6 * u x * deriv u x := by simp [kdvEq]

@[simp]
theorem kdvEq_apply (u : ℝ → ℝ) (x : ℝ) :
    kdvEq u x = iteratedDeriv 3 u x - 6 * u x * deriv u x := by simp [kdvEq]

/-- The KdV recursion operator `\mathbb{N}_u w = -w_{xx} + 4 u w + 2 u_x \partial_x^{-1} w`. -/
noncomputable def kdvNext (u w : ℝ → ℝ) (x : ℝ) : ℝ :=
  -iteratedDeriv 2 w x + 4 * u x * w x + 2 * deriv u x * rightAntideriv w x

theorem kdvNext_def (u w : ℝ → ℝ) (x : ℝ) :
    kdvNext u w x = -iteratedDeriv 2 w x + 4 * u x * w x + 2 * deriv u x * rightAntideriv w x := by
  simp [kdvNext]

@[simp]
theorem kdvNext_apply (u w : ℝ → ℝ) (x : ℝ) :
    kdvNext u w x = -iteratedDeriv 2 w x + 4 * u x * w x + 2 * deriv u x * rightAntideriv w x := by
  simp [kdvNext]

/-- Translation generator `\mathbb{X}_0(u) = u_x`. -/
noncomputable def kdvTrans0 (u : ℝ → ℝ) (x : ℝ) : ℝ := deriv u x

theorem kdvTrans0_def (u : ℝ → ℝ) (x : ℝ) : kdvTrans0 u x = deriv u x := by simp [kdvTrans0]

@[simp]
theorem kdvTrans0_apply (u : ℝ → ℝ) (x : ℝ) : kdvTrans0 u x = deriv u x := by simp [kdvTrans0]

/-- Higher KdV vector fields `\mathbb{X}_j(u) = \mathbb{N}_u^j(u_x)`. -/
noncomputable def kdvTrans (j : ℕ) (u : ℝ → ℝ) : ℝ → ℝ := (kdvNext u)^[j] (kdvTrans0 u)

theorem kdvTrans_def (j : ℕ) (u : ℝ → ℝ) :
    kdvTrans j u = (kdvNext u)^[j] (kdvTrans0 u) := by simp [kdvTrans]

@[simp]
theorem kdvTrans_zero (u : ℝ → ℝ) : kdvTrans 0 u = kdvTrans0 u := by simp [kdvTrans]

theorem kdvTrans_succ (j : ℕ) (u : ℝ → ℝ) : kdvTrans (j + 1) u = kdvNext u (kdvTrans j u) := by
  simp only [kdvTrans]; exact Function.iterate_succ_apply' (kdvNext u) j (kdvTrans0 u)

/-- Scaling/dilation master symmetry generator `\tau_0(u) = \frac{1}{2} x u_x + u`. -/
noncomputable def kdvMaster0 (u : ℝ → ℝ) (x : ℝ) : ℝ := (1 / 2 : ℝ) * x * deriv u x + u x

theorem kdvMaster0_def (u : ℝ → ℝ) (x : ℝ) :
    kdvMaster0 u x = (1 / 2 : ℝ) * x * deriv u x + u x := by simp [kdvMaster0]

@[simp]
theorem kdvMaster0_apply (u : ℝ → ℝ) (x : ℝ) :
    kdvMaster0 u x = (1 / 2 : ℝ) * x * deriv u x + u x := by simp [kdvMaster0]

/-- Higher KdV master symmetries `\tau_j(u) = \mathbb{N}_u^j(\tau_0(u))`. -/
noncomputable def kdvMaster (j : ℕ) (u : ℝ → ℝ) : ℝ → ℝ := (kdvNext u)^[j] (kdvMaster0 u)

theorem kdvMaster_def (j : ℕ) (u : ℝ → ℝ) :
    kdvMaster j u = (kdvNext u)^[j] (kdvMaster0 u) := by simp [kdvMaster]

@[simp]
theorem kdvMaster_zero (u : ℝ → ℝ) : kdvMaster 0 u = kdvMaster0 u := by simp [kdvMaster]

theorem kdvMaster_succ (j : ℕ) (u : ℝ → ℝ) : kdvMaster (j + 1) u = kdvNext u (kdvMaster j u) := by
  simp only [kdvMaster]; exact Function.iterate_succ_apply' (kdvNext u) j (kdvMaster0 u)

theorem SmoothRightDecay.kdvMaster0 {R : ℝ} {u : ℝ → ℝ} (hu : SmoothRightDecay R u) :
    SmoothRightDecay R (kdvMaster0 u) :=
  (((hu.mul_x_deriv).smul (1 / 2 : ℝ)).add hu).congr_Ioi fun x _ ↦ by
    simp only [Pi.add_apply, kdvMaster0_apply]; ring

theorem rightAntideriv_master0 {R x : ℝ} {f : ℝ → ℝ} (hf : SmoothRightDecay R f)
    (hx : R < x) :
    rightAntideriv (kdvMaster0 f) x = (1 / 2 : ℝ) * x * f x + (1 / 2 : ℝ) * rightAntideriv f x := by
  let g : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * (t * f t)
  have heq : Set.EqOn (deriv g) (fun t ↦ kdvMaster0 f t - (1 / 2 : ℝ) * f t) (Set.Ioi R) := by
    intro t ht
    have hd : HasDerivAt g ((1 / 2 : ℝ) * (1 * f t + t * deriv f t)) t :=
      ((hasDerivAt_id t).fun_mul (hf.hasDerivAt ht)).const_mul (1 / 2 : ℝ)
    rw [hd.deriv]; dsimp only; rw [kdvMaster0_apply]; ring
  have h1 := rightAntideriv_deriv_of_decay1
    (decayOf_smul (1 / 2 : ℝ) (decayOf_mul_x (toDecayOf hf))) hx
  rw [rightAntideriv_congr_Ioi heq hx.le] at h1
  have hsub : rightAntideriv (fun t ↦ kdvMaster0 f t - (1 / 2 : ℝ) * f t) x =
      rightAntideriv (kdvMaster0 f) x - (1 / 2 : ℝ) * rightAntideriv f x := by
    change rightAntideriv (kdvMaster0 f - fun t ↦ (1 / 2 : ℝ) * f t) x = _
    rw [rightAntideriv_sub hf.kdvMaster0 (hf.smul (1 / 2 : ℝ)) hx, rightAntideriv_smul]
  rw [hsub] at h1; linarith

theorem kdvNext_congr_Ioi {R x : ℝ} {u w₁ w₂ : ℝ → ℝ} (hw : Set.EqOn w₁ w₂ (Set.Ioi R))
    (hx : R < x) : kdvNext u w₁ x = kdvNext u w₂ x := by
  simp only [kdvNext_apply]
  rw [hw hx, hw.iteratedDeriv_of_isOpen isOpen_Ioi 2 hx, rightAntideriv_congr_Ioi hw hx.le]

theorem kdvNext_neg {x : ℝ} {u w : ℝ → ℝ} : kdvNext u (-w) x = -kdvNext u w x := by
  simp only [kdvNext_apply, iteratedDeriv_neg, Pi.neg_apply, rightAntideriv_neg]; ring

theorem kdvNext_smul {x : ℝ} (c : ℝ) {u w : ℝ → ℝ} :
    kdvNext u (fun t ↦ c * w t) x = c * kdvNext u w x := by
  simp only [kdvNext_apply, iteratedDeriv_const_mul_field, rightAntideriv_smul]; ring

theorem kdvNext_add {R x : ℝ} {u w₁ w₂ : ℝ → ℝ} (hw₁ : SmoothRightDecay R w₁)
    (hw₂ : SmoothRightDecay R w₂) (hx : R < x) :
    kdvNext u (w₁ + w₂) x = kdvNext u w₁ x + kdvNext u w₂ x := by
  simp only [kdvNext_apply, Pi.add_apply]
  rw [iteratedDeriv_add ((hw₁.contDiffAt hx).of_le (by simp))
    ((hw₂.contDiffAt hx).of_le (by simp)), rightAntideriv_add hw₁ hw₂ hx]; ring

theorem kdvNext_sub {R x : ℝ} {u w₁ w₂ : ℝ → ℝ} (hw₁ : SmoothRightDecay R w₁)
    (hw₂ : SmoothRightDecay R w₂) (hx : R < x) :
    kdvNext u (w₁ - w₂) x = kdvNext u w₁ x - kdvNext u w₂ x := by
  simp only [kdvNext_apply, Pi.sub_apply]
  rw [iteratedDeriv_sub ((hw₁.contDiffAt hx).of_le (by simp))
    ((hw₂.contDiffAt hx).of_le (by simp)), rightAntideriv_sub hw₁ hw₂ hx]; ring

theorem SmoothRightDecay.kdvNext {R : ℝ} {u w : ℝ → ℝ} (hu : SmoothRightDecay R u)
    (hw : SmoothRightDecay R w) : SmoothRightDecay R (kdvNext u w) :=
  (((hw.iteratedDeriv 2).neg.add ((hu.mul hw).smul 4)).add
    ((hu.deriv_mul_rightAntideriv hw).smul 2)).congr_Ioi fun x _ ↦ by
    simp only [Pi.add_apply, Pi.neg_apply, Pi.mul_apply, kdvNext_apply]; ring

theorem SmoothRightDecay.kdvTrans {R : ℝ} {u : ℝ → ℝ} (hu : SmoothRightDecay R u) (j : ℕ) :
    SmoothRightDecay R (kdvTrans j u) := by
  induction j with
  | zero => rw [kdvTrans_zero]; exact hu.deriv.congr_Ioi fun x _ ↦ by simp [kdvTrans0_apply]
  | succ j ih => rw [kdvTrans_succ]; exact hu.kdvNext ih

theorem SmoothRightDecay.kdvMaster {R : ℝ} {u : ℝ → ℝ} (hu : SmoothRightDecay R u) (j : ℕ) :
    SmoothRightDecay R (kdvMaster j u) := by
  induction j with
  | zero => rw [kdvMaster_zero]; exact hu.kdvMaster0
  | succ j ih => rw [kdvMaster_succ]; exact hu.kdvNext ih

private lemma hdIter {R t : ℝ} {u : ℝ → ℝ} (hu : SmoothRightDecay R u) (ht : R < t) (k : ℕ) :
    HasDerivAt (iteratedDeriv k u) (iteratedDeriv (k + 1) u t) t := by
  rw [iteratedDeriv_succ]; exact (hu.iteratedDeriv k).hasDerivAt ht

private lemma hdDeriv {R t : ℝ} {u : ℝ → ℝ} (hu : SmoothRightDecay R u) (ht : R < t) :
    HasDerivAt (deriv u) (iteratedDeriv 2 u t) t := by
  simpa using hdIter hu ht 1

private lemma deriv_kdvMaster0 {R x : ℝ} {w : ℝ → ℝ} (hw : SmoothRightDecay R w) (hx : R < x) :
    deriv (kdvMaster0 w) x = (3 / 2 : ℝ) * deriv w x + (1 / 2 : ℝ) * x * iteratedDeriv 2 w x := by
  have hd := (((hasDerivAt_id x).const_mul (1 / 2 : ℝ)).fun_mul (hdDeriv hw hx)).fun_add
    (hw.hasDerivAt hx)
  have hcongr : (fun s ↦ (1 / 2 : ℝ) * id s * deriv w s + w s) = kdvMaster0 w := by
    ext s; simp [kdvMaster0_apply]
  rw [hcongr] at hd
  rw [hd.deriv]; simp only [id_eq]; ring

private lemma iteratedDeriv2_kdvMaster0 {R x : ℝ} {w : ℝ → ℝ} (hw : SmoothRightDecay R w)
    (hx : R < x) :
    iteratedDeriv 2 (kdvMaster0 w) x =
      2 * iteratedDeriv 2 w x + (1 / 2 : ℝ) * x * iteratedDeriv 3 w x := by
  have hev : deriv (kdvMaster0 w) =ᶠ[𝓝 x]
      fun t ↦ (3 / 2 : ℝ) * deriv w t + (1 / 2 : ℝ) * t * iteratedDeriv 2 w t := by
    filter_upwards [Ioi_mem_nhds hx] with t ht; exact deriv_kdvMaster0 hw ht
  have hd2 : HasDerivAt (fun t ↦ (3 / 2 : ℝ) * deriv w t + (1 / 2 : ℝ) * t * iteratedDeriv 2 w t)
      ((3 / 2 : ℝ) * iteratedDeriv 2 w x +
        ((1 / 2 : ℝ) * 1 * iteratedDeriv 2 w x + (1 / 2 : ℝ) * x * iteratedDeriv 3 w x)) x := by
    simpa only [id_eq] using ((hdDeriv hw hx).const_mul (3 / 2 : ℝ)).fun_add
      (((hasDerivAt_id x).const_mul (1 / 2 : ℝ)).fun_mul (hdIter hw hx 2))
  rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq, hd2.deriv]; ring

private lemma deriv_kdvNext {R x : ℝ} {u w : ℝ → ℝ} (hu : SmoothRightDecay R u)
    (hw : SmoothRightDecay R w) (hx : R < x) :
    deriv (kdvNext u w) x =
      -iteratedDeriv 3 w x + 6 * deriv u x * w x + 4 * u x * deriv w x +
        2 * iteratedDeriv 2 u x * rightAntideriv w x := by
  have hfn : kdvNext u w =
      fun t ↦ -iteratedDeriv 2 w t + 4 * (u t * w t) + 2 * (deriv u t * rightAntideriv w t) := by
    ext t; simp [kdvNext_apply]; ring
  have hd := ((hdIter hw hx 2).fun_neg.fun_add
    (((hu.hasDerivAt hx).fun_mul (hw.hasDerivAt hx)).const_mul 4)).fun_add
    (((hdDeriv hu hx).fun_mul (rightAntideriv_hasDerivAt hw hx)).const_mul 2)
  rw [← hfn] at hd
  rw [hd.deriv]; ring

theorem kdvTrans_one_eq_neg_kdvEq {R : ℝ} {u : ℝ → ℝ} {x : ℝ}
    (hu : SmoothRightDecay R u) (hx : R < x) : kdvTrans 1 u x = -kdvEq u x := by
  rw [kdvTrans_succ, kdvTrans_zero, kdvNext_apply, kdvEq_apply,
    show kdvTrans0 u = deriv u from funext fun _ ↦ kdvTrans0_apply _ _,
    ← iteratedDeriv_succ' (n := 2) (f := u), rightAntideriv_deriv hu hx]; ring

theorem kdvMaster_zero_eq (u : ℝ → ℝ) (x : ℝ) :
    kdvMaster 0 u x = (1 / 2 : ℝ) * x * deriv u x + u x := by
  simp [kdvMaster_zero, kdvMaster0_apply]

theorem kdvMaster_one_eq {R : ℝ} {u : ℝ → ℝ} {x : ℝ}
    (hu : SmoothRightDecay R u) (hx : R < x) :
    kdvMaster 1 u x =
      -(x / 2) * (iteratedDeriv 3 u x - 6 * u x * deriv u x) -
        2 * iteratedDeriv 2 u x + deriv u x * rightAntideriv u x + 4 * u x ^ 2 := by
  rw [kdvMaster_succ, kdvMaster_zero, kdvNext_apply, iteratedDeriv2_kdvMaster0 hu hx,
    rightAntideriv_master0 hu hx, kdvMaster0_apply]; ring

theorem kdvMaster_two_eq {R : ℝ} {u : ℝ → ℝ} {x : ℝ}
    (hu : SmoothRightDecay R u) (hx : R < x) :
    kdvMaster 2 u x =
      (x / 2) * (iteratedDeriv 5 u x - 10 * u x * iteratedDeriv 3 u x -
        18 * deriv u x * iteratedDeriv 2 u x + 24 * u x ^ 2 * deriv u x) +
      3 * iteratedDeriv 4 u x - iteratedDeriv 3 u x * rightAntideriv u x -
      24 * u x * iteratedDeriv 2 u x - 15 * deriv u x ^ 2 +
      deriv u x * (4 * u x * rightAntideriv u x + 2 * rightAntideriv (kdvMaster 1 u) x) +
      16 * u x ^ 3 := by
  let φ : ℝ → ℝ := fun t ↦
    (-(t * (2 : ℝ)⁻¹) * (iteratedDeriv 3 u t - 6 * (u t * deriv u t)) -
      2 * iteratedDeriv 2 u t) + deriv u t * rightAntideriv u t + 4 * u t ^ 2
  let φ₁ : ℝ → ℝ := fun t ↦
    -(t * (2 : ℝ)⁻¹) * iteratedDeriv 4 u t - (5 / 2 : ℝ) * iteratedDeriv 3 u t +
      3 * (t * (u t * iteratedDeriv 2 u t)) + 3 * (t * deriv u t ^ 2) +
      12 * (u t * deriv u t) + iteratedDeriv 2 u t * rightAntideriv u t
  have hcongr : Set.EqOn (kdvMaster 1 u) φ (Set.Ioi R) := fun t ht ↦ by
    rw [kdvMaster_one_eq hu ht]; dsimp [φ]; ring
  have hev_deriv : deriv φ =ᶠ[𝓝 x] φ₁ := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    have ht2 : HasDerivAt (fun s : ℝ ↦ -(s * (2 : ℝ)⁻¹)) (-(2 : ℝ)⁻¹) t := by
      simpa only [id_eq, one_mul] using ((hasDerivAt_id t).mul_const (2 : ℝ)⁻¹).fun_neg
    have hterm1 := ht2.fun_mul ((hdIter hu ht 3).fun_sub
      (((hu.hasDerivAt ht).fun_mul (hdDeriv hu ht)).const_mul 6))
    have hd := (((hterm1.fun_sub ((hdIter hu ht 2).const_mul 2)).fun_add
      ((hdDeriv hu ht).fun_mul (rightAntideriv_hasDerivAt hu ht))).fun_add
      (((hu.hasDerivAt ht).fun_pow 2).const_mul 4))
    rw [hd.deriv]; dsimp [φ₁]; ring
  have hd_φ₁ : HasDerivAt φ₁
      (-(x / 2) * iteratedDeriv 5 u x - 3 * iteratedDeriv 4 u x +
        3 * x * u x * iteratedDeriv 3 u x + 9 * x * deriv u x * iteratedDeriv 2 u x +
        16 * u x * iteratedDeriv 2 u x + 15 * deriv u x ^ 2 +
        iteratedDeriv 3 u x * rightAntideriv u x) x := by
    have ht2 := ((hasDerivAt_id x).mul_const (2 : ℝ)⁻¹).fun_neg
    have ha := ht2.fun_mul (hdIter hu hx 4)
    have hb := (hdIter hu hx 3).const_mul (5 / 2 : ℝ)
    have hc :=
      ((hasDerivAt_id x).fun_mul ((hu.hasDerivAt hx).fun_mul (hdIter hu hx 2))).const_mul 3
    have hd := ((hasDerivAt_id x).fun_mul ((hdDeriv hu hx).fun_pow 2)).const_mul 3
    have he := ((hu.hasDerivAt hx).fun_mul (hdDeriv hu hx)).const_mul 12
    have hf := (hdIter hu hx 2).fun_mul (rightAntideriv_hasDerivAt hu hx)
    have hEq : φ₁ =ᶠ[𝓝 x] fun s ↦ -(id s * (2 : ℝ)⁻¹) * iteratedDeriv 4 u s -
        (5 / 2 : ℝ) * iteratedDeriv 3 u s + 3 * (id s * (u s * iteratedDeriv 2 u s)) +
        3 * (id s * deriv u s ^ 2) + 12 * (u s * deriv u s) +
        iteratedDeriv 2 u s * rightAntideriv u s :=
      Eventually.of_forall fun _ ↦ rfl
    exact (((((ha.fun_sub hb).fun_add hc).fun_add hd).fun_add he).fun_add hf
      |>.congr_of_eventuallyEq hEq).congr_deriv (by simp only [id_eq]; ring)
  rw [kdvMaster_succ (j := 1), kdvNext_apply, hcongr.iteratedDeriv_of_isOpen isOpen_Ioi 2 hx,
    iteratedDeriv_succ, iteratedDeriv_one, hev_deriv.deriv_eq, hd_φ₁.deriv, kdvMaster_one_eq hu hx]
  ring

/-! ### 4. Directional Derivatives, Lie Brackets, Polynomial Perturbations, and Nijenhuis -/

/-- Directional (Gâteaux) derivative of a vector field `F` at `u` in direction `h`:
`D F(u)[h](x) = d/dε|_{ε=0} F(u + ε h)(x)`. -/
noncomputable def dirDeriv (F : (ℝ → ℝ) → (ℝ → ℝ)) (u h : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv (fun ε : ℝ ↦ F (fun t ↦ u t + ε * h t) x) 0

theorem dirDeriv_def (F : (ℝ → ℝ) → (ℝ → ℝ)) (u h : ℝ → ℝ) (x : ℝ) :
    dirDeriv F u h x = deriv (fun ε : ℝ ↦ F (fun t ↦ u t + ε * h t) x) 0 := by simp [dirDeriv]

@[simp]
theorem dirDeriv_apply (F : (ℝ → ℝ) → (ℝ → ℝ)) (u h : ℝ → ℝ) (x : ℝ) :
    dirDeriv F u h x = deriv (fun ε : ℝ ↦ F (fun t ↦ u t + ε * h t) x) 0 := by simp [dirDeriv]

/-- Lie bracket of vector fields `[A, B](u)(x) = D B(u)[A(u)](x) - D A(u)[B(u)](x)`. -/
noncomputable def vfBracket (A B : (ℝ → ℝ) → (ℝ → ℝ)) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  dirDeriv B u (A u) x - dirDeriv A u (B u) x

theorem vfBracket_def (A B : (ℝ → ℝ) → (ℝ → ℝ)) (u : ℝ → ℝ) (x : ℝ) :
    vfBracket A B u x = dirDeriv B u (A u) x - dirDeriv A u (B u) x := by simp [vfBracket]

@[simp]
theorem vfBracket_apply (A B : (ℝ → ℝ) → (ℝ → ℝ)) (u : ℝ → ℝ) (x : ℝ) :
    vfBracket A B u x = dirDeriv B u (A u) x - dirDeriv A u (B u) x := by simp [vfBracket]

theorem vfBracket_antisymm (A B : (ℝ → ℝ) → (ℝ → ℝ)) (u : ℝ → ℝ) (x : ℝ) :
    vfBracket A B u x = -vfBracket B A u x := by simp [vfBracket_apply]

theorem vfBracket_self (A : (ℝ → ℝ) → (ℝ → ℝ)) (u : ℝ → ℝ) (x : ℝ) :
    vfBracket A A u x = 0 := by simp [vfBracket_apply]

/-- Families `f : ℝ → ℝ → ℝ` polynomial in `ε` with `SmoothRightDecay R` coefficients on
`(R, +∞)`. -/
def PolyInEps (R : ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  ∃ (N : ℕ) (c : ℕ → ℝ → ℝ), (∀ r ≤ N, SmoothRightDecay R (c r)) ∧
    ∀ ε x : ℝ, R < x → f ε x = ∑ r ∈ Finset.range (N + 1), ε ^ r * c r x

theorem polyInEps_def (R : ℝ) (f : ℝ → ℝ → ℝ) :
    PolyInEps R f ↔
      ∃ (N : ℕ) (c : ℕ → ℝ → ℝ), (∀ r ≤ N, SmoothRightDecay R (c r)) ∧
        ∀ ε x : ℝ, R < x → f ε x = ∑ r ∈ Finset.range (N + 1), ε ^ r * c r x := by
  simp [PolyInEps]

private lemma poly_linear {R : ℝ} {u h : ℝ → ℝ} (hu : SmoothRightDecay R u)
    (hh : SmoothRightDecay R h) : PolyInEps R (fun ε x ↦ u x + ε * h x) :=
  (polyInEps_def _ _).mpr ⟨1, fun r ↦ if r = 0 then u else h,
    fun r _ ↦ by dsimp only; split_ifs <;> assumption,
    fun ε x _ ↦ by simp [Finset.sum_range_succ]⟩

theorem PolyInEps.neg {R : ℝ} {f : ℝ → ℝ → ℝ} (hf : PolyInEps R f) :
    PolyInEps R (fun ε x ↦ -f ε x) := by
  rw [polyInEps_def] at hf ⊢; rcases hf with ⟨N, c, hc, heq⟩
  refine ⟨N, fun r ↦ -c r, fun r hr ↦ (hc r hr).neg, fun ε x hx ↦ ?_⟩
  dsimp only; rw [heq ε x hx, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_neg]

theorem PolyInEps.smul {R : ℝ} (a : ℝ) {f : ℝ → ℝ → ℝ} (hf : PolyInEps R f) :
    PolyInEps R (fun ε x ↦ a * f ε x) := by
  rw [polyInEps_def] at hf ⊢; rcases hf with ⟨N, c, hc, heq⟩
  refine ⟨N, fun r t ↦ a * c r t, fun r hr ↦ (hc r hr).smul a, fun ε x hx ↦ ?_⟩
  dsimp only; rw [heq ε x hx, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma poly_pad {R : ℝ} {f : ℝ → ℝ → ℝ} (hf : PolyInEps R f) :
    ∃ (N : ℕ) (c : ℕ → ℝ → ℝ), (∀ r, SmoothRightDecay R (c r)) ∧ (∀ r, N < r → c r = 0) ∧
      ∀ ε x : ℝ, R < x → f ε x = ∑ r ∈ Finset.range (N + 1), ε ^ r * c r x := by
  rw [polyInEps_def] at hf; rcases hf with ⟨N, c, hc, heq⟩
  let c' : ℕ → ℝ → ℝ := fun r ↦ if r ≤ N then c r else 0
  refine ⟨N, c', fun r ↦ ?_,
    fun r hr ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hr), fun ε x hx ↦ ?_⟩
  · by_cases hr : r ≤ N
    · simpa [c', hr] using hc r hr
    · simpa [c', hr] using SmoothRightDecay.zero (hc 0 (Nat.zero_le _)).nonneg
  · rw [heq ε x hx]
    exact Finset.sum_congr rfl fun r hr ↦ by
      simp [c', Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)]

theorem PolyInEps.add {R : ℝ} {f g : ℝ → ℝ → ℝ} (hf : PolyInEps R f) (hg : PolyInEps R g) :
    PolyInEps R (fun ε x ↦ f ε x + g ε x) := by
  rcases poly_pad hf with ⟨N₁, c₁, hc₁, hz₁, heq₁⟩
  rcases poly_pad hg with ⟨N₂, c₂, hc₂, hz₂, heq₂⟩
  refine (polyInEps_def _ _).mpr
    ⟨max N₁ N₂, fun r ↦ c₁ r + c₂ r, fun r _ ↦ (hc₁ r).add (hc₂ r), fun ε x hx ↦ ?_⟩
  have ext : ∀ (M : ℕ) (c : ℕ → ℝ → ℝ), (∀ r, M < r → c r = 0) → M ≤ max N₁ N₂ →
      ∑ r ∈ Finset.range (M + 1), ε ^ r * c r x =
        ∑ r ∈ Finset.range (max N₁ N₂ + 1), ε ^ r * c r x := fun M c hz hle ↦
    Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hle)) fun r _ hr₂ ↦ by
      simp [hz r (Nat.lt_of_not_ge fun h ↦ hr₂ (Finset.mem_range.mpr (Nat.lt_succ_of_le h)))]
  dsimp only
  rw [heq₁ ε x hx, heq₂ ε x hx, ext N₁ c₁ hz₁ (le_max_left _ _),
    ext N₂ c₂ hz₂ (le_max_right _ _), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Pi.add_apply]; ring

theorem PolyInEps.sub {R : ℝ} {f g : ℝ → ℝ → ℝ} (hf : PolyInEps R f) (hg : PolyInEps R g) :
    PolyInEps R (fun ε x ↦ f ε x - g ε x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

private lemma poly_mul_decay {R : ℝ} {u : ℝ → ℝ} (hu : SmoothRightDecay R u) {g : ℝ → ℝ → ℝ}
    (hg : PolyInEps R g) : PolyInEps R (fun ε x ↦ u x * g ε x) := by
  rw [polyInEps_def] at hg; rcases hg with ⟨N, c, hc, heq⟩
  refine (polyInEps_def _ _).mpr ⟨N, fun r x ↦ u x * c r x,
    fun r hr ↦ hu.mul (hc r hr), fun ε x hx ↦ ?_⟩
  dsimp only; rw [heq ε x hx, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma poly_pow_eps {R : ℝ} {f : ℝ → ℝ → ℝ} (hf : PolyInEps R f) :
    PolyInEps R (fun ε x ↦ ε * f ε x) := by
  rw [polyInEps_def] at hf; rcases hf with ⟨N, c, hc, heq⟩
  let c' : ℕ → ℝ → ℝ := fun r ↦ match r with | 0 => 0 | r + 1 => c r
  refine (polyInEps_def _ _).mpr ⟨N + 1, c', fun r hr ↦ ?_, fun ε x hx ↦ ?_⟩
  · cases r with
    | zero => exact SmoothRightDecay.zero (hc 0 (Nat.zero_le _)).nonneg
    | succ r => exact hc r (Nat.succ_le_succ_iff.mp hr)
  · rw [heq ε x hx, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_range_succ', pow_zero, one_mul]
    dsimp only [c']; simp only [Pi.zero_apply, add_zero]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [pow_succ']; ring

private lemma poly_mul_aux (N : ℕ) : ∀ {R : ℝ} {f g : ℝ → ℝ → ℝ} {c : ℕ → ℝ → ℝ},
    (∀ r ≤ N, SmoothRightDecay R (c r)) →
    (∀ ε x : ℝ, R < x → f ε x = ∑ r ∈ Finset.range (N + 1), ε ^ r * c r x) →
    PolyInEps R g → PolyInEps R (fun ε x ↦ f ε x * g ε x) := by
  induction N with
  | zero =>
    intro R f g c hc heq hg
    have h0 := poly_mul_decay (hc 0 le_rfl) hg
    rw [polyInEps_def] at h0 ⊢; rcases h0 with ⟨M, d, hd, hdeq⟩
    refine ⟨M, d, hd, fun ε x hx ↦ ?_⟩
    rw [heq ε x hx]
    simpa only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul] using
      hdeq ε x hx
  | succ N ih =>
    intro R f g c hc heq hg
    let tail : ℝ → ℝ → ℝ := fun ε x ↦ ∑ r ∈ Finset.range (N + 1), ε ^ r * c (r + 1) x
    have htail : PolyInEps R (fun ε x ↦ tail ε x * g ε x) :=
      ih (fun r hr ↦ hc (r + 1) (Nat.succ_le_succ hr)) (fun _ _ _ ↦ rfl) hg
    have hsum := (poly_mul_decay (hc 0 (Nat.zero_le _)) hg).add (poly_pow_eps htail)
    rw [polyInEps_def] at hsum ⊢; rcases hsum with ⟨M, d, hd, hdeq⟩
    refine ⟨M, d, hd, fun ε x hx ↦ ?_⟩
    have h1 := hdeq ε x hx
    have htail_eq : ∑ r ∈ Finset.range (N + 1), ε ^ (r + 1) * c (r + 1) x = ε * tail ε x := by
      dsimp only [tail]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [pow_succ']; ring
    rw [← h1, heq ε x hx, Finset.sum_range_succ', pow_zero, one_mul, htail_eq]; ring

theorem PolyInEps.mul {R : ℝ} {f g : ℝ → ℝ → ℝ} (hf : PolyInEps R f) (hg : PolyInEps R g) :
    PolyInEps R (fun ε x ↦ f ε x * g ε x) := by
  rw [polyInEps_def] at hf; rcases hf with ⟨N, c, hc, heq⟩
  exact poly_mul_aux N hc heq hg

theorem PolyInEps.deriv {R : ℝ} {f : ℝ → ℝ → ℝ} (hf : PolyInEps R f) :
    PolyInEps R (fun ε x ↦ _root_.deriv (f ε) x) := by
  rw [polyInEps_def] at hf ⊢; rcases hf with ⟨N, c, hc, heq⟩
  refine ⟨N, fun r ↦ _root_.deriv (c r), fun r hr ↦ (hc r hr).deriv, fun ε x hx ↦ ?_⟩
  dsimp only
  have hev : f ε =ᶠ[𝓝 x] fun t ↦ ∑ r ∈ Finset.range (N + 1), ε ^ r * c r t := by
    filter_upwards [Ioi_mem_nhds hx] with t ht; exact heq ε t ht
  rw [hev.deriv_eq]
  exact (HasDerivAt.fun_sum fun r hr ↦
    ((hc r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))).hasDerivAt hx).const_mul (ε ^ r)).deriv

theorem PolyInEps.iteratedDeriv {R : ℝ} {f : ℝ → ℝ → ℝ} (hf : PolyInEps R f) (m : ℕ) :
    PolyInEps R (fun ε x ↦ _root_.iteratedDeriv m (f ε) x) := by
  induction m with
  | zero => simpa only [iteratedDeriv_zero] using hf
  | succ m ih => simpa only [iteratedDeriv_succ] using ih.deriv

theorem PolyInEps.mul_x_deriv {R : ℝ} {f : ℝ → ℝ → ℝ} (hf : PolyInEps R f) :
    PolyInEps R (fun ε x ↦ x * _root_.deriv (f ε) x) := by
  rw [polyInEps_def] at hf ⊢; rcases hf with ⟨N, c, hc, heq⟩
  refine ⟨N, fun r x ↦ x * _root_.deriv (c r) x, fun r hr ↦ (hc r hr).mul_x_deriv,
    fun ε x hx ↦ ?_⟩
  dsimp only
  have hev : f ε =ᶠ[𝓝 x] fun t ↦ ∑ r ∈ Finset.range (N + 1), ε ^ r * c r t := by
    filter_upwards [Ioi_mem_nhds hx] with t ht; exact heq ε t ht
  rw [hev.deriv_eq, (HasDerivAt.fun_sum fun r hr ↦
    ((hc r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))).hasDerivAt hx).const_mul (ε ^ r)).deriv,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma rightAntideriv_poly_sum {R x ε : ℝ} {f : ℝ → ℝ} {N : ℕ} {c : ℕ → ℝ → ℝ}
    (hc : ∀ r ≤ N, SmoothRightDecay R (c r))
    (heq : ∀ t : ℝ, R < t → f t = ∑ r ∈ Finset.range (N + 1), ε ^ r * c r t) (hx : R < x) :
    rightAntideriv f x = ∑ r ∈ Finset.range (N + 1), ε ^ r * rightAntideriv (c r) x := by
  simp only [rightAntideriv_apply]
  rw [setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ heq t (lt_trans hx ht),
    integral_finsetSum (Finset.range (N + 1)) fun r hr ↦
      ((hc r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))).integrableOn_Ioi hx).const_mul _]
  simp only [integral_const_mul, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma poly_deriv_mul_rightAntideriv {R : ℝ} {v : ℝ → ℝ} {w : ℝ → ℝ → ℝ}
    (hv : SmoothRightDecay R v) (hw : PolyInEps R w) :
    PolyInEps R (fun ε x ↦ deriv v x * rightAntideriv (w ε) x) := by
  rw [polyInEps_def] at hw; rcases hw with ⟨N, c, hc, heq⟩
  refine (polyInEps_def _ _).mpr ⟨N, fun r x ↦ deriv v x * rightAntideriv (c r) x,
    fun r hr ↦ hv.deriv_mul_rightAntideriv (hc r hr), fun ε x hx ↦ ?_⟩
  dsimp only; rw [rightAntideriv_poly_sum hc (heq ε) hx, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem PolyInEps.kdvNext {R : ℝ} {u h : ℝ → ℝ} {w : ℝ → ℝ → ℝ}
    (hu : SmoothRightDecay R u) (hh : SmoothRightDecay R h) (hw : PolyInEps R w) :
    PolyInEps R (fun ε x ↦ kdvNext (fun t ↦ u t + ε * h t) (w ε) x) := by
  have hsum := ((hw.iteratedDeriv 2).neg.add (((poly_linear hu hh).mul hw).smul 4)).add
    (((poly_deriv_mul_rightAntideriv hu hw).add
      (poly_pow_eps (poly_deriv_mul_rightAntideriv hh hw))).smul 2)
  rw [polyInEps_def] at hsum ⊢; rcases hsum with ⟨N, c, hc, heq⟩
  refine ⟨N, c, hc, fun ε x hx ↦ ?_⟩
  have h1 := heq ε x hx
  rw [← h1, kdvNext_apply, ((hu.hasDerivAt hx).fun_add ((hh.hasDerivAt hx).const_mul ε)).deriv]
  ring

private lemma hasDerivAt_poly_zero (N : ℕ) (a : ℕ → ℝ) :
    HasDerivAt (fun ε : ℝ ↦ ∑ r ∈ Finset.range (N + 1), ε ^ r * a r)
      (if 1 ≤ N then a 1 else 0) 0 := by
  cases N with
  | zero => simpa using hasDerivAt_const (0 : ℝ) (a 0)
  | succ k =>
    simp only [Nat.le_add_left, ↓reduceIte]
    have hsplit : (fun ε : ℝ ↦ ∑ r ∈ Finset.range (k + 2), ε ^ r * a r) =
        fun ε : ℝ ↦ a 0 + ε * a 1 + ∑ r ∈ Finset.range k, ε ^ (r + 2) * a (r + 2) := by
      ext ε; rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [pow_zero, one_mul]; ring
    have htail : HasDerivAt (fun ε : ℝ ↦ ∑ r ∈ Finset.range k, ε ^ (r + 2) * a (r + 2)) 0 0 := by
      have hs := HasDerivAt.fun_sum (u := Finset.range k)
        (A := fun r (ε : ℝ) ↦ ε ^ (r + 2) * a (r + 2)) (A' := fun _ ↦ (0 : ℝ)) fun r _ ↦
        ((hasDerivAt_pow (r + 2) (0 : ℝ)).mul_const (a (r + 2))).congr_deriv
          (by simp [zero_pow (Nat.succ_ne_zero r)])
      simpa using hs
    have h1 : HasDerivAt (fun ε : ℝ ↦ ε * a 1) (a 1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const (a 1)
    rw [hsplit]
    exact (((hasDerivAt_const (0 : ℝ) (a 0)).fun_add h1).fun_add htail).congr_deriv (by ring)

private lemma poly_deriv_zero_eq {R : ℝ} {f : ℝ → ℝ → ℝ} {N : ℕ} {c : ℕ → ℝ → ℝ}
    (heq : ∀ ε x : ℝ, R < x → f ε x = ∑ r ∈ Finset.range (N + 1), ε ^ r * c r x) :
    Set.EqOn (fun t ↦ deriv (fun ε ↦ f ε t) 0) (if 1 ≤ N then c 1 else 0) (Set.Ioi R) := by
  intro t ht
  have hfun : (fun ε : ℝ ↦ f ε t) = fun ε : ℝ ↦ ∑ r ∈ Finset.range (N + 1), ε ^ r * c r t := by
    ext ε; exact heq ε t ht
  dsimp only; rw [hfun, (hasDerivAt_poly_zero N (fun r ↦ c r t)).deriv]
  split_ifs <;> rfl

theorem PolyInEps.smoothRightDecay_zero {R : ℝ} {f : ℝ → ℝ → ℝ} (hf : PolyInEps R f) :
    SmoothRightDecay R (f 0) := by
  rw [polyInEps_def] at hf; rcases hf with ⟨N, c, hc, heq⟩
  refine (hc 0 (Nat.zero_le _)).congr_Ioi fun x hx ↦ ?_
  rw [heq 0 x hx, Finset.sum_range_succ',
    Finset.sum_eq_zero fun r _ ↦ by simp [zero_pow (Nat.succ_ne_zero r)]]
  simp

theorem PolyInEps.smoothRightDecay_deriv_zero {R : ℝ} {f : ℝ → ℝ → ℝ} (hf : PolyInEps R f) :
    SmoothRightDecay R (fun x ↦ _root_.deriv (fun ε ↦ f ε x) 0) := by
  rw [polyInEps_def] at hf; rcases hf with ⟨N, c, hc, heq⟩
  have hd_dec : SmoothRightDecay R (if 1 ≤ N then c 1 else 0) := by
    split_ifs with h1
    · exact hc 1 h1
    · exact SmoothRightDecay.zero (hc 0 (Nat.zero_le _)).nonneg
  exact hd_dec.congr_Ioi (poly_deriv_zero_eq heq).symm

theorem PolyInEps.differentiableAt_eps {R x : ℝ} {f : ℝ → ℝ → ℝ} (hf : PolyInEps R f)
    (hx : R < x) : DifferentiableAt ℝ (fun ε ↦ f ε x) 0 := by
  rw [polyInEps_def] at hf; rcases hf with ⟨N, c, _, heq⟩
  have hfun : (fun ε : ℝ ↦ f ε x) = fun ε : ℝ ↦ ∑ r ∈ Finset.range (N + 1), ε ^ r * c r x := by
    ext ε; exact heq ε x hx
  rw [hfun]; exact (hasDerivAt_poly_zero N (fun r ↦ c r x)).differentiableAt

private lemma iteratedDeriv_finset_sum (s : Finset ℕ) (g : ℕ → ℝ → ℝ) (x : ℝ) (m : ℕ)
    (hg : ∀ r ∈ s, ContDiffAt ℝ m (g r) x) :
    iteratedDeriv m (fun t ↦ ∑ r ∈ s, g r t) x = ∑ r ∈ s, iteratedDeriv m (g r) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun t ↦ ∑ r ∈ insert a s, g r t) = g a + fun t ↦ ∑ r ∈ s, g r t := by
      ext t; simp [Finset.sum_insert ha]
    rw [hfun, iteratedDeriv_add (hg a (Finset.mem_insert_self a s))
      (ContDiffAt.sum fun r hr ↦ hg r (Finset.mem_insert_of_mem hr)),
      ih fun r hr ↦ hg r (Finset.mem_insert_of_mem hr), Finset.sum_insert ha]

theorem PolyInEps.deriv_iteratedDeriv_comm {R x : ℝ} {f : ℝ → ℝ → ℝ} (hf : PolyInEps R f)
    (m : ℕ) (hx : R < x) :
    _root_.deriv (fun ε ↦ _root_.iteratedDeriv m (f ε) x) 0 =
      _root_.iteratedDeriv m (fun t ↦ _root_.deriv (fun ε ↦ f ε t) 0) x := by
  rw [polyInEps_def] at hf; rcases hf with ⟨N, c, hc, heq⟩
  rw [(poly_deriv_zero_eq heq).iteratedDeriv_of_isOpen isOpen_Ioi m hx]
  have hfun_m : (fun ε : ℝ ↦ _root_.iteratedDeriv m (f ε) x) =
      fun ε : ℝ ↦ ∑ r ∈ Finset.range (N + 1), ε ^ r * _root_.iteratedDeriv m (c r) x := by
    ext ε
    have hev : f ε =ᶠ[𝓝 x] fun t ↦ ∑ r ∈ Finset.range (N + 1), ε ^ r * c r t := by
      filter_upwards [Ioi_mem_nhds hx] with t ht; exact heq ε t ht
    rw [hev.iteratedDeriv_eq m, iteratedDeriv_finset_sum _ _ x m fun r hr ↦ contDiffAt_const.mul
      (((hc r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))).contDiffAt hx).of_le (by simp))]
    exact Finset.sum_congr rfl fun r _ ↦ iteratedDeriv_const_mul_field _ _
  rw [hfun_m, (hasDerivAt_poly_zero N (fun r ↦ _root_.iteratedDeriv m (c r) x)).deriv]
  split_ifs <;> simp

theorem PolyInEps.deriv_deriv_comm {R x : ℝ} {f : ℝ → ℝ → ℝ} (hf : PolyInEps R f) (hx : R < x) :
    _root_.deriv (fun ε ↦ _root_.deriv (f ε) x) 0 =
      _root_.deriv (fun t ↦ _root_.deriv (fun ε ↦ f ε t) 0) x := by
  simpa only [iteratedDeriv_one] using hf.deriv_iteratedDeriv_comm 1 hx

theorem PolyInEps.deriv_rightAntideriv_comm {R x : ℝ} {f : ℝ → ℝ → ℝ} (hf : PolyInEps R f)
    (hx : R < x) :
    _root_.deriv (fun ε ↦ rightAntideriv (f ε) x) 0 =
      rightAntideriv (fun t ↦ _root_.deriv (fun ε ↦ f ε t) 0) x := by
  rw [polyInEps_def] at hf; rcases hf with ⟨N, c, hc, heq⟩
  rw [rightAntideriv_congr_Ioi (poly_deriv_zero_eq heq) hx.le]
  have hfun_I : (fun ε : ℝ ↦ rightAntideriv (f ε) x) =
      fun ε : ℝ ↦ ∑ r ∈ Finset.range (N + 1), ε ^ r * rightAntideriv (c r) x := by
    ext ε; exact rightAntideriv_poly_sum hc (heq ε) hx
  rw [hfun_I, (hasDerivAt_poly_zero N (fun r ↦ rightAntideriv (c r) x)).deriv]
  split_ifs <;> simp [rightAntideriv_apply]

/-- Vector fields whose linear perturbations `ε ↦ V (u + ε h)` are `PolyInEps R` on `(R, +∞)`. -/
def IsPolyVF (R : ℝ) (V : (ℝ → ℝ) → (ℝ → ℝ)) : Prop :=
  ∀ u h : ℝ → ℝ, SmoothRightDecay R u → SmoothRightDecay R h →
    PolyInEps R (fun ε x ↦ V (fun t ↦ u t + ε * h t) x)

theorem IsPolyVF.apply {R : ℝ} {V : (ℝ → ℝ) → (ℝ → ℝ)} (hV : IsPolyVF R V)
    {u : ℝ → ℝ} (hu : SmoothRightDecay R u) : SmoothRightDecay R (V u) :=
  (hV u u hu hu).smoothRightDecay_zero.congr_Ioi fun _ _ ↦ by simp

theorem IsPolyVF.dirDeriv {R : ℝ} {V : (ℝ → ℝ) → (ℝ → ℝ)} (hV : IsPolyVF R V)
    {u h : ℝ → ℝ} (hu : SmoothRightDecay R u) (hh : SmoothRightDecay R h) :
    SmoothRightDecay R (_root_.Papers.arxiv_2107_00688.dirDeriv V u h) := by
  have hp := (hV u h hu hh).smoothRightDecay_deriv_zero
  exact hp.congr_Ioi fun _ _ ↦ by simp [dirDeriv_apply]

theorem IsPolyVF.kdvTrans0 (R : ℝ) : IsPolyVF R kdvTrans0 := by
  intro u h hu hh
  refine (polyInEps_def _ _).mpr ⟨1, fun r ↦ if r = 0 then _root_.deriv u else _root_.deriv h,
    fun r _ ↦ by dsimp only; split_ifs; exacts [hu.deriv, hh.deriv], fun ε x hx ↦ ?_⟩
  simp only [kdvTrans0_apply, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, pow_zero, one_mul, pow_one, ↓reduceIte]
  exact ((hu.hasDerivAt hx).fun_add ((hh.hasDerivAt hx).const_mul ε)).deriv

theorem IsPolyVF.kdvMaster0 (R : ℝ) : IsPolyVF R kdvMaster0 := by
  intro u h hu hh
  refine (polyInEps_def _ _).mpr ⟨1, fun r ↦
    if r = 0 then _root_.Papers.arxiv_2107_00688.kdvMaster0 u
    else _root_.Papers.arxiv_2107_00688.kdvMaster0 h,
    fun r _ ↦ by dsimp only; split_ifs; exacts [hu.kdvMaster0, hh.kdvMaster0], fun ε x hx ↦ ?_⟩
  simp only [kdvMaster0_apply, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, pow_zero, one_mul, pow_one, Nat.one_ne_zero, ↓reduceIte]
  rw [((hu.hasDerivAt hx).fun_add ((hh.hasDerivAt hx).const_mul ε)).deriv]; ring

theorem IsPolyVF.kdvNext {R : ℝ} {V : (ℝ → ℝ) → (ℝ → ℝ)} (hV : IsPolyVF R V) :
    IsPolyVF R (fun v ↦ kdvNext v (V v)) :=
  fun u h hu hh ↦ (hV u h hu hh).kdvNext hu hh

theorem IsPolyVF.kdvTrans (R : ℝ) (j : ℕ) : IsPolyVF R (kdvTrans j) := by
  induction j with
  | zero => intro u h hu hh; simpa only [kdvTrans_zero] using IsPolyVF.kdvTrans0 R u h hu hh
  | succ j ih => intro u h hu hh; simpa only [kdvTrans_succ] using ih.kdvNext u h hu hh

theorem IsPolyVF.kdvMaster (R : ℝ) (j : ℕ) : IsPolyVF R (kdvMaster j) := by
  induction j with
  | zero => intro u h hu hh; simpa only [kdvMaster_zero] using IsPolyVF.kdvMaster0 R u h hu hh
  | succ j ih => intro u h hu hh; simpa only [kdvMaster_succ] using ih.kdvNext u h hu hh

/-- Lie derivative of the recursion operator `\mathbb{N}` along `A`:
`(L_A \mathbb{N})_u(w) = D_u \mathbb{N}(w)[A(u)] - D A(u)[\mathbb{N}_u w] +`
`\mathbb{N}_u(D A(u)[w])`. -/
noncomputable def lieDerivNext (A : (ℝ → ℝ) → (ℝ → ℝ)) (u w : ℝ → ℝ) (x : ℝ) : ℝ :=
  dirDeriv (fun v ↦ kdvNext v w) u (A u) x - dirDeriv A u (kdvNext u w) x +
    kdvNext u (dirDeriv A u w) x

theorem lieDerivNext_def (A : (ℝ → ℝ) → (ℝ → ℝ)) (u w : ℝ → ℝ) (x : ℝ) :
    lieDerivNext A u w x =
      dirDeriv (fun v ↦ kdvNext v w) u (A u) x - dirDeriv A u (kdvNext u w) x +
        kdvNext u (dirDeriv A u w) x := by simp [lieDerivNext]

@[simp]
theorem lieDerivNext_apply (A : (ℝ → ℝ) → (ℝ → ℝ)) (u w : ℝ → ℝ) (x : ℝ) :
    lieDerivNext A u w x =
      dirDeriv (fun v ↦ kdvNext v w) u (A u) x - dirDeriv A u (kdvNext u w) x +
        kdvNext u (dirDeriv A u w) x := by simp [lieDerivNext]

private lemma hasDerivAt_linear0 (c d : ℝ) : HasDerivAt (fun ε : ℝ ↦ c + ε * d) d 0 := by
  simpa only [id_eq, zero_add, one_mul] using
    (hasDerivAt_const (0 : ℝ) c).fun_add ((hasDerivAt_id (0 : ℝ)).mul_const d)

private lemma dirDeriv_kdvTrans0 {R x : ℝ} {u h : ℝ → ℝ} (hu : SmoothRightDecay R u)
    (hh : SmoothRightDecay R h) (hx : R < x) : dirDeriv kdvTrans0 u h x = deriv h x := by
  have hfun : (fun ε : ℝ ↦ kdvTrans0 (fun t ↦ u t + ε * h t) x) =
      fun ε : ℝ ↦ deriv u x + ε * deriv h x := by
    ext ε
    simp [kdvTrans0_apply, ((hu.hasDerivAt hx).fun_add ((hh.hasDerivAt hx).const_mul ε)).deriv]
  rw [dirDeriv_apply, hfun]
  exact (hasDerivAt_linear0 (deriv u x) (deriv h x)).deriv

private lemma dirDeriv_kdvMaster0 {R x : ℝ} {u h : ℝ → ℝ} (hu : SmoothRightDecay R u)
    (hh : SmoothRightDecay R h) (hx : R < x) : dirDeriv kdvMaster0 u h x = kdvMaster0 h x := by
  have hfun : (fun ε : ℝ ↦ kdvMaster0 (fun t ↦ u t + ε * h t) x) =
      fun ε : ℝ ↦ kdvMaster0 u x + ε * kdvMaster0 h x := by
    ext ε
    simp only [kdvMaster0_apply,
      ((hu.hasDerivAt hx).fun_add ((hh.hasDerivAt hx).const_mul ε)).deriv]
    ring
  rw [dirDeriv_apply, hfun]
  exact (hasDerivAt_linear0 (kdvMaster0 u x) (kdvMaster0 h x)).deriv

private lemma dirDeriv_kdvNext_left {R x : ℝ} {u h w : ℝ → ℝ}
    (hu : SmoothRightDecay R u) (hh : SmoothRightDecay R h) (hx : R < x) :
    dirDeriv (fun v ↦ kdvNext v w) u h x =
      4 * h x * w x + 2 * deriv h x * rightAntideriv w x := by
  have hfun : (fun ε : ℝ ↦ kdvNext (fun t ↦ u t + ε * h t) w x) =
      fun ε : ℝ ↦ kdvNext u w x + ε * (4 * h x * w x + 2 * deriv h x * rightAntideriv w x) := by
    ext ε
    simp only [kdvNext_apply, ((hu.hasDerivAt hx).fun_add ((hh.hasDerivAt hx).const_mul ε)).deriv]
    ring
  rw [dirDeriv_apply, hfun]
  exact (hasDerivAt_linear0 _ _).deriv

private lemma dirDeriv_kdvNext_comp {R x : ℝ} {V : (ℝ → ℝ) → (ℝ → ℝ)} (hV : IsPolyVF R V)
    {u h : ℝ → ℝ} (hu : SmoothRightDecay R u) (hh : SmoothRightDecay R h) (hx : R < x) :
    dirDeriv (fun v ↦ kdvNext v (V v)) u h x =
      4 * h x * V u x + 2 * deriv h x * rightAntideriv (V u) x +
        kdvNext u (dirDeriv V u h) x := by
  let w : ℝ → ℝ → ℝ := fun ε t ↦ V (fun s ↦ u s + ε * h s) t
  have hw : PolyInEps R w := hV u h hu hh
  have hw0 : w 0 = V u := by ext t; simp [w]
  have hdw : (fun t ↦ deriv (fun ε ↦ w ε t) 0) = dirDeriv V u h := by
    ext t; simp [w, dirDeriv_apply]
  have hfun : (fun ε : ℝ ↦ kdvNext (fun t ↦ u t + ε * h t) (V (fun t ↦ u t + ε * h t)) x) =
      fun ε : ℝ ↦ -iteratedDeriv 2 (w ε) x + 4 * ((u x + ε * h x) * w ε x) +
        2 * ((deriv u x + ε * deriv h x) * rightAntideriv (w ε) x) := by
    ext ε
    simp only [kdvNext_apply,
      ((hu.hasDerivAt hx).fun_add ((hh.hasDerivAt hx).const_mul ε)).deriv, w]
    ring
  have hw_diff : HasDerivAt (fun ε ↦ w ε x) (dirDeriv V u h x) 0 := by
    rw [dirDeriv_apply]; exact (hw.differentiableAt_eps hx).hasDerivAt
  have h2_diff : HasDerivAt (fun ε ↦ iteratedDeriv 2 (w ε) x)
      (iteratedDeriv 2 (dirDeriv V u h) x) 0 := by
    rw [← hdw, ← hw.deriv_iteratedDeriv_comm 2 hx]
    exact ((hw.iteratedDeriv 2).differentiableAt_eps hx).hasDerivAt
  have hI_diff : HasDerivAt (fun ε ↦ rightAntideriv (w ε) x)
      (rightAntideriv (dirDeriv V u h) x) 0 := by
    rw [← hdw, ← hw.deriv_rightAntideriv_comm hx]
    rcases (polyInEps_def R w).mp hw with ⟨N, c, hc, heq⟩
    have hfun_I : (fun ε : ℝ ↦ rightAntideriv (w ε) x) =
        fun ε : ℝ ↦ ∑ r ∈ Finset.range (N + 1), ε ^ r * rightAntideriv (c r) x :=
      funext fun ε ↦ rightAntideriv_poly_sum hc (heq ε) hx
    have hdiff_I : DifferentiableAt ℝ (fun ε ↦ rightAntideriv (w ε) x) 0 := by
      rw [hfun_I]
      exact (hasDerivAt_poly_zero N (fun r ↦ rightAntideriv (c r) x)).differentiableAt
    exact hdiff_I.hasDerivAt
  have hfull := (h2_diff.fun_neg.fun_add
    (((hasDerivAt_linear0 (u x) (h x)).fun_mul hw_diff).const_mul 4)).fun_add
    (((hasDerivAt_linear0 (deriv u x) (deriv h x)).fun_mul hI_diff).const_mul 2)
  rw [dirDeriv_apply, hfun, hfull.deriv, hw0]
  simp only [zero_mul, add_zero, kdvNext_apply]; ring

theorem kdvNext_dirDeriv_leibniz {R x : ℝ} {A W : (ℝ → ℝ) → (ℝ → ℝ)}
    (hA : IsPolyVF R A) (hW : IsPolyVF R W) {u : ℝ → ℝ} (hu : SmoothRightDecay R u)
    (hx : R < x) :
    vfBracket A (fun v ↦ kdvNext v (W v)) u x =
      kdvNext u (vfBracket A W u) x + lieDerivNext A u (W u) x := by
  have hAu := hA.apply hu
  have hbr : vfBracket A W u = dirDeriv W u (A u) - dirDeriv A u (W u) := by
    ext t; simp [vfBracket_apply]
  rw [vfBracket_apply, dirDeriv_kdvNext_comp hW hu hAu hx, lieDerivNext_apply, hbr,
    kdvNext_sub (hW.dirDeriv hu hAu) (hA.dirDeriv hu (hW.apply hu)) hx,
    dirDeriv_kdvNext_left hu hAu hx]
  ring

theorem lieDerivNext_trans0 {R x : ℝ} {u w : ℝ → ℝ} (hu : SmoothRightDecay R u)
    (hw : SmoothRightDecay R w) (hx : R < x) :
    lieDerivNext kdvTrans0 u w x = 0 := by
  have hcongr_dir : Set.EqOn (dirDeriv kdvTrans0 u w) (deriv w) (Set.Ioi R) :=
    fun t ht ↦ dirDeriv_kdvTrans0 hu hw ht
  have htr : kdvTrans0 u = deriv u := funext fun _ ↦ kdvTrans0_apply _ _
  have h2u : deriv (deriv u) x = iteratedDeriv 2 u x := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [lieDerivNext_apply, dirDeriv_kdvNext_left hu (htr ▸ hu.deriv) hx,
    dirDeriv_kdvTrans0 hu (hu.kdvNext hw) hx, kdvNext_congr_Ioi hcongr_dir hx,
    kdvNext_apply, deriv_kdvNext hu hw hx, rightAntideriv_deriv hw hx, ← iteratedDeriv_succ',
    htr, h2u]
  ring

theorem lieDerivNext_master0 {R x : ℝ} {u w : ℝ → ℝ} (hu : SmoothRightDecay R u)
    (hw : SmoothRightDecay R w) (hx : R < x) :
    lieDerivNext kdvMaster0 u w x = kdvNext u w x := by
  rw [lieDerivNext_apply, dirDeriv_kdvNext_left hu hu.kdvMaster0 hx,
    dirDeriv_kdvMaster0 hu (hu.kdvNext hw) hx,
    kdvNext_congr_Ioi (fun t ht ↦ dirDeriv_kdvMaster0 hu hw ht) hx,
    kdvNext_apply, iteratedDeriv2_kdvMaster0 hw hx, rightAntideriv_master0 hw hx,
    kdvMaster0_apply, kdvMaster0_apply, deriv_kdvNext hu hw hx, deriv_kdvMaster0 hu hx,
    kdvMaster0_apply, kdvNext_apply]
  ring

private lemma decay_quadTerm {R : ℝ} {a b : ℝ → ℝ} (ha : SmoothRightDecay R a)
    (hb : SmoothRightDecay R b) :
    SmoothRightDecay R (fun t ↦ 4 * a t * b t + 2 * deriv a t * rightAntideriv b t) :=
  (((ha.mul hb).smul 4).add ((ha.deriv_mul_rightAntideriv hb).smul 2)).congr_Ioi
    fun _ _ ↦ by simp only [Pi.add_apply, Pi.mul_apply]; ring

theorem nijenhuis_kdvNext {R x : ℝ} {u a b : ℝ → ℝ} (hu : SmoothRightDecay R u)
    (ha : SmoothRightDecay R a) (hb : SmoothRightDecay R b) (hx : R < x) :
    4 * kdvNext u a x * b x + 2 * deriv (kdvNext u a) x * rightAntideriv b x -
      kdvNext u (fun t ↦ 4 * a t * b t + 2 * deriv a t * rightAntideriv b t) x =
    4 * kdvNext u b x * a x + 2 * deriv (kdvNext u b) x * rightAntideriv a x -
      kdvNext u (fun t ↦ 4 * b t * a t + 2 * deriv b t * rightAntideriv a t) x := by
  let F₁ : ℝ → ℝ := fun t ↦ 4 * a t * b t + 2 * deriv a t * rightAntideriv b t
  let F₂ : ℝ → ℝ := fun t ↦ 4 * b t * a t + 2 * deriv b t * rightAntideriv a t
  have hF₁ : SmoothRightDecay R F₁ := decay_quadTerm ha hb
  have hF₂ : SmoothRightDecay R F₂ := decay_quadTerm hb ha
  let S : ℝ → ℝ := F₁ - F₂
  let P : ℝ → ℝ := fun t ↦ 2 * (a t * rightAntideriv b t - b t * rightAntideriv a t)
  have hP_dec : SmoothRightDecayOf 1 R P := decayOf_smul 2 (decayOf_sub
    (decayOf_mono (by omega) (decayOf_mul (toDecayOf ha) (decayOf_rightAntideriv (by omega)
      (toDecayOf hb))))
    (decayOf_mono (by omega) (decayOf_mul (toDecayOf hb) (decayOf_rightAntideriv (by omega)
      (toDecayOf ha)))))
  have hdP : Set.EqOn S (deriv P) (Set.Ioi R) := fun t ht ↦ by
    have hd := (((ha.hasDerivAt ht).fun_mul (rightAntideriv_hasDerivAt hb ht)).fun_sub
      ((hb.hasDerivAt ht).fun_mul (rightAntideriv_hasDerivAt ha ht))).const_mul 2
    rw [hd.deriv]; simp only [S, Pi.sub_apply, F₁, F₂]; ring
  have hIS : rightAntideriv S x = P x := by
    rw [rightAntideriv_congr_Ioi hdP hx.le]; exact rightAntideriv_deriv_of_decay1 hP_dec hx
  let S₁ : ℝ → ℝ := fun t ↦
    4 * (deriv a t * b t + a t * deriv b t) +
      2 * (iteratedDeriv 2 a t * rightAntideriv b t + deriv a t * b t) -
    (4 * (deriv b t * a t + b t * deriv a t) +
      2 * (iteratedDeriv 2 b t * rightAntideriv a t + deriv b t * a t))
  have hevS : deriv S =ᶠ[𝓝 x] S₁ := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    have hd := ((((ha.hasDerivAt ht).fun_mul (hb.hasDerivAt ht)).const_mul 4).fun_add
      (((hdDeriv ha ht).fun_mul (rightAntideriv_hasDerivAt hb ht)).const_mul 2)).fun_sub
      ((((hb.hasDerivAt ht).fun_mul (ha.hasDerivAt ht)).const_mul 4).fun_add
        (((hdDeriv hb ht).fun_mul (rightAntideriv_hasDerivAt ha ht)).const_mul 2))
    have hSfn : (fun i ↦ 4 * (a i * b i) + 2 * (deriv a i * rightAntideriv b i) -
        (4 * (b i * a i) + 2 * (deriv b i * rightAntideriv a i))) = S := by
      ext i; simp only [S, Pi.sub_apply, F₁, F₂]; ring
    rw [hSfn] at hd; exact hd.deriv
  have hdS₁ : HasDerivAt S₁
      (2 * (iteratedDeriv 3 a x * rightAntideriv b x + 2 * iteratedDeriv 2 a x * b x -
        (iteratedDeriv 3 b x * rightAntideriv a x + 2 * iteratedDeriv 2 b x * a x))) x := by
    have hta := ((hdIter ha hx 2).fun_mul (rightAntideriv_hasDerivAt hb hx)).fun_add
      ((hdDeriv ha hx).fun_mul (hb.hasDerivAt hx))
    have htb := ((hdIter hb hx 2).fun_mul (rightAntideriv_hasDerivAt ha hx)).fun_add
      ((hdDeriv hb hx).fun_mul (ha.hasDerivAt hx))
    have hEq : S₁ =ᶠ[𝓝 x] fun t ↦ 2 * ((iteratedDeriv 2 a t * rightAntideriv b t +
        deriv a t * b t) - (iteratedDeriv 2 b t * rightAntideriv a t + deriv b t * a t)) :=
      Eventually.of_forall fun t ↦ by dsimp [S₁]; ring
    exact (((hta.fun_sub htb).const_mul 2).congr_of_eventuallyEq hEq).congr_deriv
      (by rw [show (2 + 1 : ℕ) = 3 by rfl]; ring)
  apply sub_eq_zero.mp
  calc
    (4 * kdvNext u a x * b x + 2 * deriv (kdvNext u a) x * rightAntideriv b x - kdvNext u F₁ x) -
      (4 * kdvNext u b x * a x + 2 * deriv (kdvNext u b) x * rightAntideriv a x -
        kdvNext u F₂ x)
      = 4 * kdvNext u a x * b x + 2 * deriv (kdvNext u a) x * rightAntideriv b x -
          (4 * kdvNext u b x * a x + 2 * deriv (kdvNext u b) x * rightAntideriv a x) -
          kdvNext u S x := by
        rw [kdvNext_sub hF₁ hF₂ hx]; ring
    _ = 0 := by
        rw [kdvNext_apply (w := S), iteratedDeriv_succ, iteratedDeriv_one, hevS.deriv_eq,
          hdS₁.deriv, hIS, deriv_kdvNext hu ha hx, deriv_kdvNext hu hb hx,
          kdvNext_apply (w := a), kdvNext_apply (w := b)]
        have hS0 : S x = 2 * deriv a x * rightAntideriv b x -
            2 * deriv b x * rightAntideriv a x := by simp only [S, Pi.sub_apply, F₁, F₂]; ring
        rw [hS0]; dsimp [P]; ring

theorem lieDerivNext_kdvNext {R x : ℝ} {V : (ℝ → ℝ) → (ℝ → ℝ)} (hV : IsPolyVF R V)
    {u w : ℝ → ℝ} (hu : SmoothRightDecay R u) (hw : SmoothRightDecay R w) (hx : R < x) :
    lieDerivNext (fun v ↦ kdvNext v (V v)) u w x =
      kdvNext u (fun t ↦ lieDerivNext V u w t) x := by
  have hVu := hV.apply hu
  have hdw := hV.dirDeriv hu hw
  have hdNuw := hV.dirDeriv hu (hu.kdvNext hw)
  have hL_dec := decay_quadTerm hVu hw
  have hR_dec := decay_quadTerm hw hVu
  have hcongr_lie : Set.EqOn (fun t ↦ lieDerivNext V u w t)
      ((fun t ↦ 4 * V u t * w t + 2 * deriv (V u) t * rightAntideriv w t) -
        dirDeriv V u (kdvNext u w) + kdvNext u (dirDeriv V u w)) (Set.Ioi R) := fun t ht ↦ by
    simp only [Pi.add_apply, Pi.sub_apply, lieDerivNext_apply, dirDeriv_kdvNext_left hu hVu ht]
  have hcongr_comp : Set.EqOn (dirDeriv (fun v ↦ kdvNext v (V v)) u w)
      ((fun t ↦ 4 * w t * V u t + 2 * deriv w t * rightAntideriv (V u) t) +
        kdvNext u (dirDeriv V u w)) (Set.Ioi R) := fun t ht ↦ by
    simp only [Pi.add_apply, dirDeriv_kdvNext_comp hV hu hw ht]
  rw [lieDerivNext_apply, dirDeriv_kdvNext_left hu (hu.kdvNext hVu) hx,
    dirDeriv_kdvNext_comp hV hu (hu.kdvNext hw) hx,
    kdvNext_congr_Ioi hcongr_comp hx, kdvNext_add hR_dec (hu.kdvNext hdw) hx,
    kdvNext_congr_Ioi hcongr_lie hx, kdvNext_add (hL_dec.sub hdNuw) (hu.kdvNext hdw) hx,
    kdvNext_sub hL_dec hdNuw hx]
  linarith [nijenhuis_kdvNext hu hVu hw hx]

theorem lieDerivNext_trans (j : ℕ) {R x : ℝ} {u w : ℝ → ℝ}
    (hu : SmoothRightDecay R u) (hw : SmoothRightDecay R w) (hx : R < x) :
    lieDerivNext (kdvTrans j) u w x = 0 := by
  induction j generalizing x with
  | zero =>
    rw [show kdvTrans 0 = kdvTrans0 from funext kdvTrans_zero]
    exact lieDerivNext_trans0 hu hw hx
  | succ j ih =>
    rw [show kdvTrans (j + 1) = fun v ↦ kdvNext v (kdvTrans j v) from funext (kdvTrans_succ j),
      lieDerivNext_kdvNext (IsPolyVF.kdvTrans R j) hu hw hx,
      kdvNext_congr_Ioi (fun t ht ↦ ih ht) hx]
    simp [kdvNext_apply]

theorem lieDerivNext_master (l : ℕ) {R x : ℝ} {u w : ℝ → ℝ}
    (hu : SmoothRightDecay R u) (hw : SmoothRightDecay R w) (hx : R < x) :
    lieDerivNext (kdvMaster l) u w x = (kdvNext u)^[l + 1] w x := by
  induction l generalizing x with
  | zero =>
    rw [show kdvMaster 0 = kdvMaster0 from funext kdvMaster_zero, Function.iterate_one]
    exact lieDerivNext_master0 hu hw hx
  | succ l ih =>
    rw [show kdvMaster (l + 1) = fun v ↦ kdvNext v (kdvMaster l v) from funext (kdvMaster_succ l),
      lieDerivNext_kdvNext (IsPolyVF.kdvMaster R l) hu hw hx,
      kdvNext_congr_Ioi (fun t ht ↦ ih ht) hx,
      ← Function.iterate_succ_apply' (kdvNext u) (l + 1) w]

/-! ### 5. Infinite Lie Algebra of Translations and Master Symmetries -/

private lemma vfBracket_kdvTrans0_kdvTrans (l : ℕ) {R x : ℝ} {u : ℝ → ℝ}
    (hu : SmoothRightDecay R u) (hx : R < x) :
    vfBracket (kdvTrans 0) (kdvTrans l) u x = 0 := by
  induction l generalizing x with
  | zero => exact vfBracket_self _ u x
  | succ l ih =>
    rw [show kdvTrans (l + 1) = fun v ↦ kdvNext v (kdvTrans l v) from funext (kdvTrans_succ l),
      kdvNext_dirDeriv_leibniz (IsPolyVF.kdvTrans R 0) (IsPolyVF.kdvTrans R l) hu hx,
      kdvNext_congr_Ioi (fun t ht ↦ ih ht) hx, lieDerivNext_trans 0 hu (hu.kdvTrans l) hx]
    simp [kdvNext_apply]

theorem vfBracket_kdvTrans_kdvTrans (j l : ℕ) {R x : ℝ} {u : ℝ → ℝ}
    (hu : SmoothRightDecay R u) (hx : R < x) :
    vfBracket (kdvTrans j) (kdvTrans l) u x = 0 := by
  induction l generalizing x with
  | zero => rw [vfBracket_antisymm, vfBracket_kdvTrans0_kdvTrans j hu hx, neg_zero]
  | succ l ih =>
    rw [show kdvTrans (l + 1) = fun v ↦ kdvNext v (kdvTrans l v) from funext (kdvTrans_succ l),
      kdvNext_dirDeriv_leibniz (IsPolyVF.kdvTrans R j) (IsPolyVF.kdvTrans R l) hu hx,
      kdvNext_congr_Ioi (fun t ht ↦ ih ht) hx, lieDerivNext_trans j hu (hu.kdvTrans l) hx]
    simp [kdvNext_apply]

private lemma vfBracket_kdvTrans0_kdvMaster0 {R x : ℝ} {u : ℝ → ℝ}
    (hu : SmoothRightDecay R u) (hx : R < x) :
    vfBracket (kdvTrans 0) (kdvMaster 0) u x = -(1 / 2 : ℝ) * kdvTrans 0 u x := by
  have htr : kdvTrans 0 = kdvTrans0 := funext kdvTrans_zero
  have hm0 : kdvMaster 0 = kdvMaster0 := funext kdvMaster_zero
  have htr0 : kdvTrans0 u = deriv u := funext fun _ ↦ kdvTrans0_apply _ _
  have htr_dec : SmoothRightDecay R (kdvTrans0 u) :=
    hu.deriv.congr_Ioi fun _ _ ↦ by simp [kdvTrans0_apply]
  have h2u : deriv (kdvTrans0 u) x = iteratedDeriv 2 u x := by
    rw [htr0, iteratedDeriv_succ, iteratedDeriv_one]
  rw [vfBracket_apply, htr, hm0, dirDeriv_kdvMaster0 hu htr_dec hx,
    dirDeriv_kdvTrans0 hu hu.kdvMaster0 hx, kdvMaster0_apply, deriv_kdvMaster0 hu hx,
    h2u, kdvTrans0_apply]
  ring

private lemma vfBracket_kdvTrans_kdvMaster0 (j : ℕ) {R x : ℝ} {u : ℝ → ℝ}
    (hu : SmoothRightDecay R u) (hx : R < x) :
    vfBracket (kdvTrans j) (kdvMaster 0) u x = -((j : ℝ) + 1 / 2) * kdvTrans j u x := by
  induction j generalizing x with
  | zero => simpa only [Nat.cast_zero, zero_add] using vfBracket_kdvTrans0_kdvMaster0 hu hx
  | succ j ih =>
    rw [vfBracket_antisymm,
      show kdvTrans (j + 1) = fun v ↦ kdvNext v (kdvTrans j v) from funext (kdvTrans_succ j),
      kdvNext_dirDeriv_leibniz (IsPolyVF.kdvMaster R 0) (IsPolyVF.kdvTrans R j) hu hx,
      kdvNext_congr_Ioi (w₂ := fun t ↦ ((j : ℝ) + 1 / 2) * kdvTrans j u t)
        (fun t ht ↦ by rw [vfBracket_antisymm, ih ht]; ring) hx,
      kdvNext_smul, lieDerivNext_master 0 hu (hu.kdvTrans j) hx, Function.iterate_one]
    dsimp only; rw [← kdvTrans_succ]; push_cast; ring

theorem vfBracket_kdvTrans_kdvMaster (j l : ℕ) {R x : ℝ} {u : ℝ → ℝ}
    (hu : SmoothRightDecay R u) (hx : R < x) :
    vfBracket (kdvTrans j) (kdvMaster l) u x = -((j : ℝ) + 1 / 2) * kdvTrans (l + j) u x := by
  induction l generalizing x with
  | zero => simpa only [Nat.zero_add] using vfBracket_kdvTrans_kdvMaster0 j hu hx
  | succ l ih =>
    rw [show kdvMaster (l + 1) = fun v ↦ kdvNext v (kdvMaster l v) from funext (kdvMaster_succ l),
      kdvNext_dirDeriv_leibniz (IsPolyVF.kdvTrans R j) (IsPolyVF.kdvMaster R l) hu hx,
      kdvNext_congr_Ioi (fun t ht ↦ ih ht) hx, kdvNext_smul, ← kdvTrans_succ,
      lieDerivNext_trans j hu (hu.kdvMaster l) hx, add_zero, show l + 1 + j = l + j + 1 by omega]

private lemma vfBracket_kdvMaster0_kdvMaster (l : ℕ) {R x : ℝ} {u : ℝ → ℝ}
    (hu : SmoothRightDecay R u) (hx : R < x) :
    vfBracket (kdvMaster 0) (kdvMaster l) u x = (l : ℝ) * kdvMaster l u x := by
  induction l generalizing x with
  | zero => simp
  | succ l ih =>
    rw [show kdvMaster (l + 1) = fun v ↦ kdvNext v (kdvMaster l v) from funext (kdvMaster_succ l),
      kdvNext_dirDeriv_leibniz (IsPolyVF.kdvMaster R 0) (IsPolyVF.kdvMaster R l) hu hx,
      kdvNext_congr_Ioi (fun t ht ↦ ih ht) hx, kdvNext_smul,
      lieDerivNext_master 0 hu (hu.kdvMaster l) hx, Function.iterate_one]
    dsimp only; push_cast; ring

theorem vfBracket_kdvMaster_kdvMaster (j l : ℕ) {R x : ℝ} {u : ℝ → ℝ}
    (hu : SmoothRightDecay R u) (hx : R < x) :
    vfBracket (kdvMaster j) (kdvMaster l) u x = ((l : ℝ) - (j : ℝ)) * kdvMaster (l + j) u x := by
  induction l generalizing x with
  | zero =>
    rw [vfBracket_antisymm, vfBracket_kdvMaster0_kdvMaster j hu hx, Nat.zero_add]; simp
  | succ l ih =>
    have hiter : (kdvNext u)^[j + 1] (kdvMaster l u) = kdvMaster (l + 1 + j) u := by
      rw [kdvMaster_def, ← Function.iterate_add_apply, show j + 1 + l = l + 1 + j by omega,
        ← kdvMaster_def]
    rw [show kdvMaster (l + 1) = fun v ↦ kdvNext v (kdvMaster l v) from funext (kdvMaster_succ l),
      kdvNext_dirDeriv_leibniz (IsPolyVF.kdvMaster R j) (IsPolyVF.kdvMaster R l) hu hx,
      kdvNext_congr_Ioi (fun t ht ↦ ih ht) hx, kdvNext_smul, ← kdvMaster_succ,
      lieDerivNext_master j hu (hu.kdvMaster l) hx, hiter, show l + j + 1 = l + 1 + j by omega]
    push_cast; ring

end Papers.arxiv_2107_00688
