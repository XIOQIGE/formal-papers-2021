module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangtao Li, "A continuous version of
   multiple zeta functions and multiple zeta values", arXiv:2111.15062,
   https://arxiv.org/abs/2111.15062, DOI: https://doi.org/10.5802/crmath.440. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Contour.Residue.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# One-Variable Mellin Continuation (Lemma `\label{an}`)

This module formalizes Lemma `\label{an}` of Jiangtao Li's paper `"A continuous version of
multiple zeta functions"` (`arXiv:2111.15062v2`, `main.tex`,
v2 lines 226–245): for a smooth function $\varphi$ on $(-\varepsilon, 1 + \varepsilon)$ with
$\varepsilon > 0$, the Mellin integral

$$
I_\varphi(s) = \int_0^1 \varphi(t) t^{s - 1}\,dt
$$

admits a meromorphic continuation to $\mathbb{C}$ with at most simple poles at $s = -n$
($n \in \mathbb{N}$) and residues $\mathrm{Res}_{s = -n} I_\varphi(s) = \varphi^{(n)}(0) / n!$.

## Main declarations

- `Papers.arxiv_2111_15062.oneVarMellinPhi`: the Mellin integral $I_\varphi(s)$.
- `Papers.arxiv_2111_15062.oneVarMellinPhiTrunc`: order-$k$ Taylor-subtracted continuation.
- `Papers.arxiv_2111_15062.oneVarMellinPhiCont`: global meromorphic continuation on $\mathbb{C}$.
- `Papers.arxiv_2111_15062.oneVarMellinPhiCont_eq_of_re_pos`: agreement with $I_\varphi$ on
  $\mathrm{Re}(s) > 0$.
- `Papers.arxiv_2111_15062.analyticOnNhd_oneVarMellinPhiCont`: holomorphicity away from
  $-\mathbb{N}$.
- `Papers.arxiv_2111_15062.meromorphicOn_oneVarMellinPhiCont`: global meromorphicity on
  $\mathbb{C}$.
- `Papers.arxiv_2111_15062.simplePole_oneVarMellinPhiCont`: poles at $s = -n$ are at most
  simple (`-1 ≤ meromorphicOrderAt`).
- `Papers.arxiv_2111_15062.residue_oneVarMellinPhiCont`: exact residue formula
  $\mathrm{Res}_{s = -n} I_\varphi(s) = \varphi^{(n)}(0) / n!$.

## Source correspondence

- Lemma `\label{an}` (`v2 lines 226–245`): `oneVarMellinPhi`, `oneVarMellinPhiCont`,
  `oneVarMellinPhiCont_eq_of_re_pos`, `analyticOnNhd_oneVarMellinPhiCont`,
  `meromorphicOn_oneVarMellinPhiCont`, `simplePole_oneVarMellinPhiCont`,
  `residue_oneVarMellinPhiCont`.

## Formalization Notes

Compactness of $[0, 1] \subset (-\varepsilon, 1 + \varepsilon)$ makes the separate boundedness
hypothesis on $\varphi$ in Lemma `\label{an}` redundant, so the formalized lemma assumes only
smoothness on $(-\varepsilon, 1 + \varepsilon)$ (`Papers/arxiv_2111_15062/README.md`).
-/

public section

namespace Papers.arxiv_2111_15062

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENat

/-! ### 1. One-Variable Mellin Continuation (Lemma `\label{an}`) -/

section OneVarMellin

/-- The one-variable Mellin integral $I_\varphi(s) = \int_0^1 \varphi(t) t^{s-1}\,dt$. -/
noncomputable def oneVarMellinPhi (φ : ℝ → ℂ) (s : ℂ) : ℂ :=
  ∫ t in Set.Ioo (0 : ℝ) 1, φ t * (t : ℂ) ^ (s - 1)

/-- Definitional characterization of `oneVarMellinPhi`. -/
lemma oneVarMellinPhi_def (φ : ℝ → ℂ) (s : ℂ) :
    oneVarMellinPhi φ s = ∫ t in Set.Ioo (0 : ℝ) 1, φ t * (t : ℂ) ^ (s - 1) := by rfl

/-- Order-$k$ Taylor-subtracted Mellin continuation formula for $I_\varphi(s)$, valid for
$\mathrm{Re}(s) > -k$ away from $\{0, -1, \dots, -(k-1)\}$. -/
noncomputable def oneVarMellinPhiTrunc (k : ℕ) (φ : ℝ → ℂ) (s : ℂ) : ℂ :=
  (∫ t in Set.Ioo (0 : ℝ) 1,
    (φ t - ∑ n ∈ Finset.range k,
      (iteratedDeriv n φ 0 / (n.factorial : ℂ)) * (t : ℂ) ^ n) * (t : ℂ) ^ (s - 1)) +
    ∑ n ∈ Finset.range k, (iteratedDeriv n φ 0 / (n.factorial : ℂ)) / (s + n)

/-- Definitional characterization of `oneVarMellinPhiTrunc`. -/
lemma oneVarMellinPhiTrunc_def (k : ℕ) (φ : ℝ → ℂ) (s : ℂ) :
    oneVarMellinPhiTrunc k φ s =
      (∫ t in Set.Ioo (0 : ℝ) 1,
        (φ t - ∑ n ∈ Finset.range k,
          (iteratedDeriv n φ 0 / (n.factorial : ℂ)) * (t : ℂ) ^ n) * (t : ℂ) ^ (s - 1)) +
        ∑ n ∈ Finset.range k, (iteratedDeriv n φ 0 / (n.factorial : ℂ)) / (s + n) := by rfl

/-- Global meromorphic continuation of $I_\varphi(s)$ to $\mathbb{C}$ via `oneVarMellinPhiTrunc`
at truncation order `Nat.floor (max 0 (-s.re)) + 1`. -/
noncomputable def oneVarMellinPhiCont (φ : ℝ → ℂ) (s : ℂ) : ℂ :=
  oneVarMellinPhiTrunc (Nat.floor (max 0 (-s.re)) + 1) φ s

/-- Definitional characterization of `oneVarMellinPhiCont`. -/
lemma oneVarMellinPhiCont_def (φ : ℝ → ℂ) (s : ℂ) :
    oneVarMellinPhiCont φ s =
      oneVarMellinPhiTrunc (Nat.floor (max 0 (-s.re)) + 1) φ s := by rfl

private lemma neg_log_mul_rpow_le {t η : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hη : 0 < η) :
    (-Real.log t) * t ^ η ≤ η⁻¹ := by
  have ht1 : 0 < t⁻¹ := inv_pos.mpr ht.1
  have hlog : Real.log ((t⁻¹) ^ η) ≤ (t⁻¹) ^ η - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht1 η)
  rw [Real.log_rpow ht1, Real.log_inv] at hlog
  have hle : η * (-Real.log t) ≤ (t⁻¹) ^ η := by linarith
  have htη : 0 < t ^ η := Real.rpow_pos_of_pos ht.1 η
  calc (-Real.log t) * t ^ η = η⁻¹ * (η * (-Real.log t)) * t ^ η := by
        field_simp [hη.ne']
    _ ≤ η⁻¹ * ((t⁻¹) ^ η) * t ^ η := by gcongr
    _ = η⁻¹ := by
        rw [Real.inv_rpow ht.1.le, mul_assoc, inv_mul_cancel₀ htη.ne', mul_one]

private lemma oneVarMellin_taylor_bound {ε : ℝ} (hε : 0 < ε) {φ : ℝ → ℂ}
    (hφ : ContDiffOn ℝ ∞ φ (Set.Ioo (-ε) (1 + ε))) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖φ t - ∑ n ∈ Finset.range k,
        (iteratedDeriv n φ 0 / (n.factorial : ℂ)) * (t : ℂ) ^ n‖ ≤ C * t ^ k := by
  have hsub : Set.Icc (0 : ℝ) 1 ⊆ Set.Ioo (-ε) (1 + ε) := fun t ht ↦
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  cases k with
  | zero =>
    have hcont : ContinuousOn φ (Set.Icc (0 : ℝ) 1) :=
      (hφ.continuousOn).mono hsub
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    refine ⟨max C 0, le_max_right _ _, fun t ht ↦ ?_⟩
    simpa only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, mul_one] using
      (hC t ht).trans (le_max_left C 0)
  | succ n =>
    have hle_n : ((n + 1 : ℕ) : WithTop ℕ∞) ≤ ∞ := by simp
    have hφn : ContDiffOn ℝ (n + 1 : ℕ) φ (Set.Icc (0 : ℝ) 1) :=
      (hφ.of_le hle_n).mono hsub
    obtain ⟨C, hC⟩ := exists_taylor_mean_remainder_bound hφn
    have h_eq : ∀ t : ℝ,
        taylorWithinEval φ n (Set.Icc (0 : ℝ) 1) 0 t =
          ∑ m ∈ Finset.range (n + 1),
            (iteratedDeriv m φ 0 / (m.factorial : ℂ)) * (t : ℂ) ^ m := fun t ↦ by
      rw [taylor_within_apply]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have h0mem : (0 : ℝ) ∈ Set.Ioo (-ε) (1 + ε) := ⟨by linarith, by linarith⟩
      have hContAt : ContDiffAt ℝ m φ 0 :=
        ((hφ.of_le (by simp : ((m : ℕ) : WithTop ℕ∞) ≤ ∞)).contDiffWithinAt
          h0mem).contDiffAt (isOpen_Ioo.mem_nhds h0mem)
      have hid := iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
        hContAt (Set.left_mem_Icc.mpr zero_le_one)
      rw [hid, sub_zero, Complex.real_smul]
      push_cast
      rw [div_eq_mul_inv]
      ring
    refine ⟨max C 0, le_max_right _ _, fun t ht ↦ ?_⟩
    have h1 := hC t ht
    rw [h_eq t, sub_zero] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg ht.1 _))

private lemma oneVarMellin_rem_continuousOn {ε : ℝ} (hε : 0 < ε) {φ : ℝ → ℂ}
    (hφ : ContDiffOn ℝ ∞ φ (Set.Ioo (-ε) (1 + ε))) (k : ℕ) :
    ContinuousOn (fun t : ℝ ↦ φ t - ∑ n ∈ Finset.range k,
      (iteratedDeriv n φ 0 / (n.factorial : ℂ)) * (t : ℂ) ^ n) (Set.Icc (0 : ℝ) 1) := by
  have hsub : Set.Icc (0 : ℝ) 1 ⊆ Set.Ioo (-ε) (1 + ε) := fun t ht ↦
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine (hφ.continuousOn.mono hsub).sub (Continuous.continuousOn ?_)
  fun_prop

private lemma oneVarMellin_rem_integrableOn {ε : ℝ} (hε : 0 < ε) {φ : ℝ → ℂ}
    (hφ : ContDiffOn ℝ ∞ φ (Set.Ioo (-ε) (1 + ε)))
    (k : ℕ) {s : ℂ} (hs : -(k : ℝ) < s.re) :
    IntegrableOn (fun t : ℝ ↦
      (φ t - ∑ n ∈ Finset.range k,
        (iteratedDeriv n φ 0 / (n.factorial : ℂ)) * (t : ℂ) ^ n) * (t : ℂ) ^ (s - 1))
      (Set.Ioo (0 : ℝ) 1) := by
  obtain ⟨C, _, hC⟩ := oneVarMellin_taylor_bound hε hφ k
  have hpow : IntegrableOn (fun t : ℝ ↦ C * t ^ ((k : ℝ) + s.re - 1)) (Set.Ioo (0 : ℝ) 1) := by
    have h1 : IntegrableOn (fun t : ℝ ↦ t ^ ((k : ℝ) + s.re - 1)) (Set.Ioo (0 : ℝ) 1) :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith)
    exact h1.const_mul C
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦
      (φ t - ∑ n ∈ Finset.range k,
        (iteratedDeriv n φ 0 / (n.factorial : ℂ)) * (t : ℂ) ^ n) * (t : ℂ) ^ (s - 1))
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    refine ((oneVarMellin_rem_continuousOn hε hφ k).mono Set.Ioo_subset_Icc_self).mul ?_
    intro t ht
    exact (Complex.continuousAt_ofReal_cpow_const t (s - 1)
      (Or.inr ht.1.ne')).continuousWithinAt
  refine hpow.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht.1, Complex.sub_re, Complex.one_re]
  have hC_t := hC t (Set.Ioo_subset_Icc_self ht)
  calc ‖φ t - ∑ n ∈ Finset.range k,
        (iteratedDeriv n φ 0 / (n.factorial : ℂ)) * (t : ℂ) ^ n‖ * t ^ (s.re - 1)
      ≤ (C * t ^ k) * t ^ (s.re - 1) :=
        mul_le_mul_of_nonneg_right hC_t (Real.rpow_nonneg ht.1.le _)
    _ = C * t ^ ((k : ℝ) + s.re - 1) := by
        rw [← Real.rpow_natCast t k, mul_assoc, ← Real.rpow_add ht.1]
        congr 2; ring

private lemma integral_Ioo_ofReal_cpow_add_nat_sub_one {s : ℂ} {n : ℕ}
    (hs : -(n : ℝ) < s.re) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ n * (t : ℂ) ^ (s - 1)) (Set.Ioo (0 : ℝ) 1) ∧
    (∫ t in Set.Ioo (0 : ℝ) 1, (t : ℂ) ^ n * (t : ℂ) ^ (s - 1)) = (s + n)⁻¹ := by
  have heq : Set.EqOn (fun t : ℝ ↦ (t : ℂ) ^ n * (t : ℂ) ^ (s - 1))
      (fun t : ℝ ↦ (t : ℂ) ^ (s + n - 1)) (Set.Ioo (0 : ℝ) 1) := fun t ht ↦ by
    dsimp only
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
    rw [← Complex.cpow_natCast (t : ℂ) n, ← Complex.cpow_add _ _ ht_ne]
    congr 1; ring
  have hre : -1 < (s + n - 1).re := by simp; linarith
  have hint : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s + n - 1)) (Set.Ioo (0 : ℝ) 1) :=
    (intervalIntegral.integrableOn_Ioo_cpow_iff zero_lt_one).mpr hre
  refine ⟨hint.congr_fun (fun t ht ↦ (heq ht).symm) measurableSet_Ioo, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioo heq,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    integral_cpow (Or.inl hre)]
  have hne : s + n ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hadd : s + n - 1 + 1 = s + n := by ring
  rw [hadd, Complex.ofReal_zero, Complex.zero_cpow hne, Complex.ofReal_one, Complex.one_cpow,
    sub_zero, one_div]

private lemma oneVarMellinPhiTrunc_eq_of_le {ε : ℝ} (hε : 0 < ε) {φ : ℝ → ℂ}
    (hφ : ContDiffOn ℝ ∞ φ (Set.Ioo (-ε) (1 + ε)))
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {s : ℂ} (hs : -(k₁ : ℝ) < s.re) :
    oneVarMellinPhiTrunc k₂ φ s = oneVarMellinPhiTrunc k₁ φ s := by
  have hrem1 := oneVarMellin_rem_integrableOn hε hφ k₁ hs
  have hterm_int : ∀ n ∈ Finset.Ico k₁ k₂,
      IntegrableOn (fun t : ℝ ↦ (iteratedDeriv n φ 0 / (n.factorial : ℂ)) *
        ((t : ℂ) ^ n * (t : ℂ) ^ (s - 1))) (Set.Ioo (0 : ℝ) 1) := fun n hn ↦ by
    have hn_ge : -(n : ℝ) < s.re := by
      have : (k₁ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Finset.mem_Ico.mp hn).1
      linarith
    exact (integral_Ioo_ofReal_cpow_add_nat_sub_one hn_ge).1.const_mul _
  have hsum_int : IntegrableOn (fun t : ℝ ↦
      ∑ n ∈ Finset.Ico k₁ k₂,
        (iteratedDeriv n φ 0 / (n.factorial : ℂ)) * ((t : ℂ) ^ n * (t : ℂ) ^ (s - 1)))
      (Set.Ioo (0 : ℝ) 1) := MeasureTheory.integrable_finsetSum _ hterm_int
  have hdecomp : (fun t : ℝ ↦
      (φ t - ∑ n ∈ Finset.range k₂,
        (iteratedDeriv n φ 0 / (n.factorial : ℂ)) * (t : ℂ) ^ n) * (t : ℂ) ^ (s - 1)) =
      fun t : ℝ ↦
        (φ t - ∑ n ∈ Finset.range k₁,
          (iteratedDeriv n φ 0 / (n.factorial : ℂ)) * (t : ℂ) ^ n) * (t : ℂ) ^ (s - 1) -
        ∑ n ∈ Finset.Ico k₁ k₂,
          (iteratedDeriv n φ 0 / (n.factorial : ℂ)) * ((t : ℂ) ^ n * (t : ℂ) ^ (s - 1)) := by
    ext t
    rw [← Finset.sum_range_add_sum_Ico _ hk, sub_add_eq_sub_sub, sub_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    ring
  have h_int_eq : (∫ t in Set.Ioo (0 : ℝ) 1,
      (φ t - ∑ n ∈ Finset.range k₂,
        (iteratedDeriv n φ 0 / (n.factorial : ℂ)) * (t : ℂ) ^ n) * (t : ℂ) ^ (s - 1)) =
      (∫ t in Set.Ioo (0 : ℝ) 1,
        (φ t - ∑ n ∈ Finset.range k₁,
          (iteratedDeriv n φ 0 / (n.factorial : ℂ)) * (t : ℂ) ^ n) * (t : ℂ) ^ (s - 1)) -
      ∑ n ∈ Finset.Ico k₁ k₂, (iteratedDeriv n φ 0 / (n.factorial : ℂ)) / (s + n) := by
    rw [hdecomp, integral_sub hrem1 hsum_int, MeasureTheory.integral_finsetSum _ hterm_int]
    congr 1
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn_ge : -(n : ℝ) < s.re := by
      have : (k₁ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Finset.mem_Ico.mp hn).1
      linarith
    rw [integral_const_mul, (integral_Ioo_ofReal_cpow_add_nat_sub_one hn_ge).2]
    ring
  rw [oneVarMellinPhiTrunc_def, oneVarMellinPhiTrunc_def, h_int_eq,
    ← Finset.sum_range_add_sum_Ico _ hk]
  ring

private lemma oneVarMellinPhiCont_eq_trunc {ε : ℝ} (hε : 0 < ε) {φ : ℝ → ℂ}
    (hφ : ContDiffOn ℝ ∞ φ (Set.Ioo (-ε) (1 + ε)))
    {k : ℕ} {s : ℂ} (hs : -(k : ℝ) < s.re) :
    oneVarMellinPhiCont φ s = oneVarMellinPhiTrunc k φ s := by
  let k₀ := Nat.floor (max 0 (-s.re)) + 1
  have hs₀ : -(k₀ : ℝ) < s.re := by
    have hlt : max 0 (-s.re) < (k₀ : ℝ) := by
      dsimp [k₀]
      exact_mod_cast Nat.lt_floor_add_one (max 0 (-s.re))
    linarith [le_max_right 0 (-s.re)]
  rw [oneVarMellinPhiCont_def]
  change oneVarMellinPhiTrunc k₀ φ s = oneVarMellinPhiTrunc k φ s
  rcases le_total k₀ k with h | h
  · exact (oneVarMellinPhiTrunc_eq_of_le hε hφ h hs₀).symm
  · exact oneVarMellinPhiTrunc_eq_of_le hε hφ h hs

/-- For $\mathrm{Re}(s) > 0$, `oneVarMellinPhiCont φ s` agrees with the original Mellin integral
`oneVarMellinPhi φ s`. -/
theorem oneVarMellinPhiCont_eq_of_re_pos {ε : ℝ} (hε : 0 < ε) {φ : ℝ → ℂ}
    (hφ : ContDiffOn ℝ ∞ φ (Set.Ioo (-ε) (1 + ε)))
    {s : ℂ} (hs : 0 < s.re) :
    oneVarMellinPhiCont φ s = oneVarMellinPhi φ s := by
  have hs0 : -((0 : ℕ) : ℝ) < s.re := by simpa using hs
  rw [oneVarMellinPhiCont_eq_trunc hε hφ hs0, oneVarMellinPhiTrunc_def, oneVarMellinPhi_def]
  simp

private lemma analyticOnNhd_oneVarMellin_rem_integral {ε : ℝ} (hε : 0 < ε) {φ : ℝ → ℂ}
    (hφ : ContDiffOn ℝ ∞ φ (Set.Ioo (-ε) (1 + ε))) (k : ℕ) :
    AnalyticOnNhd ℂ
      (fun s : ℂ ↦ ∫ t in Set.Ioo (0 : ℝ) 1,
        (φ t - ∑ n ∈ Finset.range k,
          (iteratedDeriv n φ 0 / (n.factorial : ℂ)) * (t : ℂ) ^ n) * (t : ℂ) ^ (s - 1))
      {s : ℂ | -(k : ℝ) < s.re} := by
  have hopen : IsOpen {s : ℂ | -(k : ℝ) < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  refine DifferentiableOn.analyticOnNhd_of_finiteDimensional ?_ hopen
  intro s₀ hs₀
  have hs₀' : -(k : ℝ) < s₀.re := hs₀
  let rem : ℝ → ℂ := fun t ↦ φ t - ∑ n ∈ Finset.range k,
    (iteratedDeriv n φ 0 / (n.factorial : ℂ)) * (t : ℂ) ^ n
  obtain ⟨C, hC_nn, hC⟩ := oneVarMellin_taylor_bound hε hφ k
  let η : ℝ := (s₀.re + k) / 4
  have hη : 0 < η := by dsimp [η]; linarith
  let F : ℂ → ℝ → ℂ := fun s t ↦ rem t * (t : ℂ) ^ (s - 1)
  let F' : ℂ → ℝ → ℂ := fun s t ↦ rem t * ((t : ℂ) ^ (s - 1) * ((Real.log t : ℝ) : ℂ))
  let bound : ℝ → ℝ := fun t ↦ (C * η⁻¹) * t ^ ((k : ℝ) + s₀.re - 2 * η - 1)
  have hF_meas :
      ∀ᶠ s in 𝓝 s₀, AEStronglyMeasurable (F s) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    refine Filter.Eventually.of_forall fun s ↦
      ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    refine ((oneVarMellin_rem_continuousOn hε hφ k).mono Set.Ioo_subset_Icc_self).mul ?_
    intro t ht
    exact (Complex.continuousAt_ofReal_cpow_const t (s - 1)
      (Or.inr ht.1.ne')).continuousWithinAt
  have hF_int : Integrable (F s₀) (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    oneVarMellin_rem_integrableOn hε hφ k hs₀'
  have hF'_meas : AEStronglyMeasurable (F' s₀) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    refine ((oneVarMellin_rem_continuousOn hε hφ k).mono Set.Ioo_subset_Icc_self).mul ?_
    refine ContinuousOn.mul ?_ ?_
    · intro t ht
      exact (Complex.continuousAt_ofReal_cpow_const t (s₀ - 1)
        (Or.inr ht.1.ne')).continuousWithinAt
    · exact Complex.continuous_ofReal.comp_continuousOn
        (Real.continuousOn_log.mono fun t ht ↦ ht.1.ne')
  have hbound_int : Integrable bound (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    have hre : -1 < (k : ℝ) + s₀.re - 2 * η - 1 := by dsimp [η]; linarith
    exact ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr hre).const_mul _
  have h_bound :
      ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), ∀ s ∈ ball s₀ η, ‖F' s t‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht s hs
    have hre : s₀.re - η < s.re := by
      have h1 : |s.re - s₀.re| ≤ ‖s - s₀‖ := Complex.abs_re_le_norm (s - s₀)
      have h2 : ‖s - s₀‖ < η := mem_ball_iff_norm.mp hs
      linarith [abs_lt.mp (h1.trans_lt h2)]
    have hlog_nn : 0 ≤ -Real.log t := neg_nonneg.mpr (Real.log_nonpos ht.1.le ht.2.le)
    rw [show F' s t = rem t * ((t : ℂ) ^ (s - 1) * ((Real.log t : ℝ) : ℂ)) from rfl,
      norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht.1, Complex.norm_real,
      Real.norm_eq_abs, Complex.sub_re, Complex.one_re,
      abs_of_nonpos (Real.log_nonpos ht.1.le ht.2.le)]
    have hpow_le : t ^ (s.re - 1) ≤ t ^ (s₀.re - η - 1) :=
      Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2.le (by linarith)
    have hrem_le : ‖rem t‖ ≤ C * t ^ k := hC t (Set.Ioo_subset_Icc_self ht)
    have hprod_nn : 0 ≤ t ^ (s₀.re - η - 1) * (-Real.log t) :=
      mul_nonneg (Real.rpow_nonneg ht.1.le _) hlog_nn
    have hct_nn : 0 ≤ C * t ^ ((k : ℝ) + s₀.re - 2 * η - 1) :=
      mul_nonneg hC_nn (Real.rpow_nonneg ht.1.le _)
    calc ‖rem t‖ * (t ^ (s.re - 1) * (-Real.log t))
        ≤ ‖rem t‖ * (t ^ (s₀.re - η - 1) * (-Real.log t)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow_le hlog_nn) (norm_nonneg _)
      _ ≤ (C * t ^ k) * (t ^ (s₀.re - η - 1) * (-Real.log t)) :=
          mul_le_mul_of_nonneg_right hrem_le hprod_nn
      _ = C * t ^ ((k : ℝ) + s₀.re - 2 * η - 1) * ((-Real.log t) * t ^ η) := by
          rw [← Real.rpow_natCast t k]
          have heq :
              t ^ ((k : ℝ) + s₀.re - 2 * η - 1) * t ^ η = t ^ (k : ℝ) * t ^ (s₀.re - η - 1) := by
            rw [← Real.rpow_add ht.1, ← Real.rpow_add ht.1]
            congr 1; ring
          calc (C * t ^ (k : ℝ)) * (t ^ (s₀.re - η - 1) * (-Real.log t))
              = C * (t ^ (k : ℝ) * t ^ (s₀.re - η - 1)) * (-Real.log t) := by ring
            _ = C * (t ^ ((k : ℝ) + s₀.re - 2 * η - 1) * t ^ η) * (-Real.log t) := by rw [heq]
            _ = C * t ^ ((k : ℝ) + s₀.re - 2 * η - 1) * ((-Real.log t) * t ^ η) := by ring
      _ ≤ C * t ^ ((k : ℝ) + s₀.re - 2 * η - 1) * η⁻¹ :=
          mul_le_mul_of_nonneg_left (neg_log_mul_rpow_le ht hη) hct_nn
      _ = bound t := by dsimp [bound]; ring
  have h_diff : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      ∀ s ∈ ball s₀ η, HasDerivAt (fun w ↦ F w t) (F' s t) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht s _
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
    have hd1 : HasDerivAt (fun w : ℂ ↦ w - 1) 1 s := (hasDerivAt_id s).sub_const 1
    have hd2 := hd1.const_cpow (c := (t : ℂ)) (Or.inl ht_ne)
    have hlog : Complex.log (t : ℂ) = ((Real.log t : ℝ) : ℂ) :=
      (Complex.ofReal_log ht.1.le).symm
    have hd3 := hd2.const_mul (rem t)
    convert hd3 using 1
    simp [F', hlog]
  have hasD := hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds s₀ hη)
    hF_meas hF_int hF'_meas h_bound hbound_int h_diff
  exact hasD.2.differentiableAt.differentiableWithinAt

private lemma analyticOnNhd_oneVarMellinPhiTrunc {ε : ℝ} (hε : 0 < ε) {φ : ℝ → ℂ}
    (hφ : ContDiffOn ℝ ∞ φ (Set.Ioo (-ε) (1 + ε))) (k : ℕ) :
    AnalyticOnNhd ℂ (oneVarMellinPhiTrunc k φ)
      ({s : ℂ | -(k : ℝ) < s.re} \ Set.range (fun n : ℕ ↦ -(n : ℂ))) := by
  have hint : AnalyticOnNhd ℂ
      (fun s : ℂ ↦ ∫ t in Set.Ioo (0 : ℝ) 1,
        (φ t - ∑ n ∈ Finset.range k,
          (iteratedDeriv n φ 0 / (n.factorial : ℂ)) * (t : ℂ) ^ n) * (t : ℂ) ^ (s - 1))
      ({s : ℂ | -(k : ℝ) < s.re} \ Set.range (fun n : ℕ ↦ -(n : ℂ))) :=
    (analyticOnNhd_oneVarMellin_rem_integral hε hφ k).mono Set.sdiff_subset
  have hsum : AnalyticOnNhd ℂ
      (fun s : ℂ ↦ ∑ n ∈ Finset.range k, (iteratedDeriv n φ 0 / (n.factorial : ℂ)) / (s + n))
      ({s : ℂ | -(k : ℝ) < s.re} \ Set.range (fun n : ℕ ↦ -(n : ℂ))) := by
    refine Finset.analyticOnNhd_fun_sum _ fun n _ s hs ↦ ?_
    refine AnalyticAt.div analyticAt_const (analyticAt_id.add analyticAt_const) ?_
    intro hzero
    exact hs.2 ⟨n, by linear_combination -hzero⟩
  have hfun : oneVarMellinPhiTrunc k φ =
      (fun s : ℂ ↦ ∫ t in Set.Ioo (0 : ℝ) 1,
        (φ t - ∑ n ∈ Finset.range k,
          (iteratedDeriv n φ 0 / (n.factorial : ℂ)) * (t : ℂ) ^ n) * (t : ℂ) ^ (s - 1)) +
      (fun s : ℂ ↦ ∑ n ∈ Finset.range k, (iteratedDeriv n φ 0 / (n.factorial : ℂ)) / (s + n)) :=
    funext fun s ↦ oneVarMellinPhiTrunc_def k φ s
  rw [hfun]
  exact hint.add hsum

/-- Holomorphicity of `oneVarMellinPhiCont φ` away from the nonpositive integers. -/
theorem analyticOnNhd_oneVarMellinPhiCont {ε : ℝ} (hε : 0 < ε) {φ : ℝ → ℂ}
    (hφ : ContDiffOn ℝ ∞ φ (Set.Ioo (-ε) (1 + ε))) :
    AnalyticOnNhd ℂ (oneVarMellinPhiCont φ) (Set.univ \ Set.range (fun n : ℕ ↦ -(n : ℂ))) := by
  intro s₀ hs₀
  let k := Nat.floor (max 0 (1 - s₀.re)) + 1
  have hs₀_gt : -(k : ℝ) < s₀.re - 1 := by
    have hlt : max 0 (1 - s₀.re) < (k : ℝ) := by
      dsimp [k]; exact_mod_cast Nat.lt_floor_add_one (max 0 (1 - s₀.re))
    linarith [le_max_right 0 (1 - s₀.re)]
  have htrunc := analyticOnNhd_oneVarMellinPhiTrunc hε hφ k s₀
    ⟨by change -(k : ℝ) < s₀.re; linarith, hs₀.2⟩
  refine htrunc.congr ?_
  filter_upwards [ball_mem_nhds s₀ (zero_lt_one)] with s hs
  have hs_re : -(k : ℝ) < s.re := by
    have h1 : |s.re - s₀.re| ≤ ‖s - s₀‖ := Complex.abs_re_le_norm (s - s₀)
    have h2 : ‖s - s₀‖ < 1 := mem_ball_iff_norm.mp hs
    linarith [abs_lt.mp (h1.trans_lt h2)]
  exact (oneVarMellinPhiCont_eq_trunc hε hφ hs_re).symm

private lemma oneVarMellinPhiCont_nhds_negNat {ε : ℝ} (hε : 0 < ε) {φ : ℝ → ℂ}
    (hφ : ContDiffOn ℝ ∞ φ (Set.Ioo (-ε) (1 + ε))) (n : ℕ) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (-(n : ℂ)) ∧
      oneVarMellinPhiCont φ =ᶠ[𝓝 (-(n : ℂ))]
        fun s ↦ g s + (iteratedDeriv n φ 0 / (n.factorial : ℂ)) / (s - (-(n : ℂ))) := by
  let g : ℂ → ℂ := fun s ↦
    (∫ t in Set.Ioo (0 : ℝ) 1,
      (φ t - ∑ m ∈ Finset.range (n + 1),
        (iteratedDeriv m φ 0 / (m.factorial : ℂ)) * (t : ℂ) ^ m) * (t : ℂ) ^ (s - 1)) +
      ∑ m ∈ Finset.range n, (iteratedDeriv m φ 0 / (m.factorial : ℂ)) / (s + m)
  have hg_an : AnalyticAt ℂ g (-(n : ℂ)) := by
    have h1 := analyticOnNhd_oneVarMellin_rem_integral hε hφ (n + 1) (-(n : ℂ)) (by
      change -((n + 1 : ℕ) : ℝ) < (-(n : ℂ)).re
      simp)
    have h2 : AnalyticAt ℂ
        (fun s : ℂ ↦ ∑ m ∈ Finset.range n, (iteratedDeriv m φ 0 / (m.factorial : ℂ)) / (s + m))
        (-(n : ℂ)) := by
      refine Finset.analyticAt_fun_sum _ fun m hm ↦ ?_
      refine AnalyticAt.div analyticAt_const (analyticAt_id.add analyticAt_const) ?_
      intro hzero
      have hre := congrArg Complex.re hzero
      simp only [Complex.add_re, Complex.neg_re, Complex.natCast_re, Complex.zero_re] at hre
      have hmn : (m : ℝ) < (n : ℝ) := Nat.cast_lt.mpr (Finset.mem_range.mp hm)
      linarith
    exact h1.add h2
  refine ⟨g, hg_an, ?_⟩
  filter_upwards [ball_mem_nhds (-(n : ℂ)) (by norm_num : (0 : ℝ) < 1 / 2)] with s hs
  have hs_re : -((n + 1 : ℕ) : ℝ) < s.re := by
    have h1 : |s.re - (-(n : ℂ)).re| ≤ ‖s - (-(n : ℂ))‖ :=
      Complex.abs_re_le_norm (s - (-(n : ℂ)))
    have h2 : ‖s - (-(n : ℂ))‖ < 1 / 2 := mem_ball_iff_norm.mp hs
    simp only [Complex.neg_re, Complex.natCast_re] at h1
    push_cast
    linarith [abs_lt.mp (h1.trans_lt h2)]
  rw [oneVarMellinPhiCont_eq_trunc hε hφ hs_re, oneVarMellinPhiTrunc_def, Finset.sum_range_succ]
  dsimp [g]
  rw [sub_neg_eq_add]
  ring

/-- Global meromorphicity on $\mathbb{C}$ of `oneVarMellinPhiCont φ` (Lemma `\label{an}`). -/
theorem meromorphicOn_oneVarMellinPhiCont {ε : ℝ} (hε : 0 < ε) {φ : ℝ → ℂ}
    (hφ : ContDiffOn ℝ ∞ φ (Set.Ioo (-ε) (1 + ε))) :
    MeromorphicOn (oneVarMellinPhiCont φ) Set.univ := by
  intro s _
  by_cases hs : s ∈ Set.range (fun n : ℕ ↦ -(n : ℂ))
  · rcases hs with ⟨n, rfl⟩
    obtain ⟨g, hg, heq⟩ := oneVarMellinPhiCont_nhds_negNat hε hφ n
    have hpol : MeromorphicAt (fun s ↦ (iteratedDeriv n φ 0 / (n.factorial : ℂ)) / (s - -(n : ℂ)))
        (-(n : ℂ)) :=
      (MeromorphicAt.const _ _).div ((MeromorphicAt.id _).sub (MeromorphicAt.const _ _))
    exact (hg.meromorphicAt.add hpol).congr (heq.symm.filter_mono nhdsWithin_le_nhds)
  · exact (analyticOnNhd_oneVarMellinPhiCont hε hφ s ⟨trivial, hs⟩).meromorphicAt

/-- Every pole of `oneVarMellinPhiCont φ` at $s = -n$ ($n \in \mathbb{N}$) is at most simple
(Lemma `\label{an}`). -/
theorem simplePole_oneVarMellinPhiCont {ε : ℝ} (hε : 0 < ε) {φ : ℝ → ℂ}
    (hφ : ContDiffOn ℝ ∞ φ (Set.Ioo (-ε) (1 + ε))) (n : ℕ) :
    (-1 : WithTop ℤ) ≤ meromorphicOrderAt (oneVarMellinPhiCont φ) (-(n : ℂ)) := by
  obtain ⟨g, hg, heq⟩ := oneVarMellinPhiCont_nhds_negNat hε hφ n
  rw [meromorphicOrderAt_congr (heq.filter_mono nhdsWithin_le_nhds)]
  let z₀ : ℂ := -(n : ℂ)
  let c : ℂ := iteratedDeriv n φ 0 / (n.factorial : ℂ)
  have h1 : MeromorphicAt g z₀ := hg.meromorphicAt
  have h2 : MeromorphicAt (fun s ↦ c / (s - z₀)) z₀ :=
    (MeromorphicAt.const c z₀).div ((MeromorphicAt.id z₀).sub (MeromorphicAt.const z₀ z₀))
  change (-1 : WithTop ℤ) ≤ meromorphicOrderAt (g + fun s ↦ c / (s - z₀)) z₀
  refine (le_min ?_ ?_).trans (meromorphicOrderAt_add h1 h2)
  · exact le_trans (by decide) hg.meromorphicOrderAt_nonneg
  · have hden_ord : meromorphicOrderAt (fun s : ℂ ↦ s - z₀) z₀ = (1 : ℤ) := by simp
    have hden : MeromorphicAt (fun s : ℂ ↦ s - z₀) z₀ :=
      (MeromorphicAt.id z₀).sub (MeromorphicAt.const z₀ z₀)
    have hdiv_eq : (fun s : ℂ ↦ c / (s - z₀)) = (fun _ : ℂ ↦ c) / (fun s : ℂ ↦ s - z₀) := rfl
    rw [hdiv_eq, meromorphicOrderAt_div (MeromorphicAt.const c z₀) hden, hden_ord]
    rcases eq_or_ne c 0 with hc | hc
    · simp [hc, meromorphicOrderAt_const]
    · have : meromorphicOrderAt (fun _ : ℂ ↦ c) z₀ = 0 := by simp [meromorphicOrderAt_const, hc]
      rw [this]
      simp

/-- Exact residue $\mathrm{Res}_{s=-n} I_\varphi(s) = \varphi^{(n)}(0)/n!$ (Lemma `\label{an}`). -/
theorem residue_oneVarMellinPhiCont {ε : ℝ} (hε : 0 < ε) {φ : ℝ → ℂ}
    (hφ : ContDiffOn ℝ ∞ φ (Set.Ioo (-ε) (1 + ε))) (n : ℕ) :
    TauCeti.Contour.residue (oneVarMellinPhiCont φ) (-(n : ℂ)) =
      iteratedDeriv n φ 0 / (n.factorial : ℂ) := by
  obtain ⟨g, hg, heq⟩ := oneVarMellinPhiCont_nhds_negNat hε hφ n
  rw [TauCeti.Contour.residue_congr_nhdsNE (heq.filter_mono nhdsWithin_le_nhds)]
  let z₀ : ℂ := -(n : ℂ)
  let c : ℂ := iteratedDeriv n φ 0 / (n.factorial : ℂ)
  have h2 : MeromorphicAt (fun s ↦ c / (s - z₀)) z₀ :=
    (MeromorphicAt.const c z₀).div ((MeromorphicAt.id z₀).sub (MeromorphicAt.const z₀ z₀))
  rw [show (fun s ↦ g s + c / (s - z₀)) = g + fun s ↦ c / (s - z₀) from rfl,
    TauCeti.Contour.residue_add hg.meromorphicAt h2,
    TauCeti.Contour.residue_eq_zero_of_analyticAt hg, zero_add]
  simpa using TauCeti.Contour.residue_const_div_sub_pow c z₀ 0

end OneVarMellin

end Papers.arxiv_2111_15062
