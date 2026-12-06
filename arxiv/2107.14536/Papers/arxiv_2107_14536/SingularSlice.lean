module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantinos Poulias, "Diophantine
   inequalities of fractional degree", arXiv:2107.14536 (v1), https://arxiv.org/abs/2107.14536,
   DOI: https://doi.org/10.1112/mtk.12112. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_14536.Kernels

import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Singular Slice Integral: Nonnegativity, Compact Support, Integrability, and Continuity

Analytic theory of the singular slice integral $\Psi_0(\widetilde{\beta})$ for Constantinos Poulias,
*Diophantine Inequalities of Fractional Degree*, *Mathematika* (2021), `arXiv:2107.14536v1`,
proved under standard Lean axioms. Iterated 1D singular-exponent scaling bounds and uniform
compactly supported approximations establish nonnegativity, compact support, global continuity
`continuous_singularSliceIntegral`, integrability `integrable_singularSliceIntegral`, and the
uniform upper bound `exists_singularSliceIntegral_le` for `singularSliceIntegral`. (Fourier
inversion, Lemma 6.1, positivity of singular constants, and the truncation counterexample live in
`Papers/arxiv-2107.14536/SingularSliceFourier.lean`.)

## Main declarations

- `Papers.«arxiv-2107.14536».singularSliceIntegral_nonneg`: nonnegativity $\Psi_0 \ge 0$.
- `Papers.«arxiv-2107.14536».singularSliceIntegral_eq_zero_of_abs_gt`: compact support inside
  $[-\sum |\lambda_i|, \sum |\lambda_i|]$.
- `Papers.«arxiv-2107.14536».continuous_singularSliceIntegral`: global continuity of
  `singularSliceIntegral` on $\mathbb{R}$ for $\theta > 2$ and $s > 2\theta$.
- `Papers.«arxiv-2107.14536».integrable_singularSliceIntegral`: $L^1(\mathbb{R})$ integrability
  of `singularSliceIntegral`.
- `Papers.«arxiv-2107.14536».exists_singularSliceIntegral_le`: global upper bound on
  `singularSliceIntegral`.

## Source correspondence

- `main.tex` (`\label{eq2.6.7}`–`\label{eq2.6.9}`).

## Formalization notes

See `Papers/arxiv-2107.14536/SingularSliceFourier.lean` and `README.md#formalization-notes` for
the `[0, |\lambda_s|]` truncation issue in `\label{eq2.6.9}`.
-/

public section

namespace Papers.arxiv_2107_14536

open MeasureTheory Set Filter
open scoped BigOperators ENNReal FourierTransform Topology

/-! ### Part 1: Basic algebraic, nonnegativity, and compact-support properties -/

private lemma finset_prod_rpow_of_nonneg {ι : Type*} (A : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ A, 0 ≤ f i) (r : ℝ) :
    (∏ i ∈ A, f i) ^ r = ∏ i ∈ A, f i ^ r := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a S)
    have hS0 : ∀ i ∈ S, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Real.mul_rpow ha0 (Finset.prod_nonneg hS0),
      ih hS0, Finset.prod_insert ha]

private lemma finset_prod_le_prod_of_nonneg {ι : Type*} (A : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ A, 0 ≤ f i) (hfg : ∀ i ∈ A, f i ≤ g i) :
    ∏ i ∈ A, f i ≤ ∏ i ∈ A, g i := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a S)
    have hS0 : ∀ i ∈ S, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a S))
      (ih hS0 fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))
      (Finset.prod_nonneg hS0) (ha0.trans (hfg a (Finset.mem_insert_self a S)))

private lemma abs_signCoeff_le_one (x : ℝ) : |signCoeff x| ≤ 1 := by
  by_cases hx : x = 0
  · simp [signCoeff_def, hx]
  · rw [abs_signCoeff_of_ne_zero hx]

private lemma measurableSet_singularSliceDomain {s : ℕ} (hs : 1 ≤ s) (lam : Fin s → ℝ)
    (βtilde : ℝ) : MeasurableSet (singularSliceDomain lam βtilde) := by
  rw [singularSliceDomain_of_one_le hs]
  have h1 : IsClosed {β : Fin (s - 1) → ℝ |
      ∀ i : Fin (s - 1), β i ∈ Set.Icc 0 |lam ⟨i.val, by omega⟩|} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i : Fin (s - 1) ↦ isClosed_Icc.preimage (continuous_apply i)
  have h2 : IsClosed {β : Fin (s - 1) → ℝ |
      βtilde - ∑ i : Fin (s - 1),
        signCoeff (lam ⟨s - 1, by omega⟩) * signCoeff (lam ⟨i.val, by omega⟩) * β i ∈
      Set.Icc 0 |lam ⟨s - 1, by omega⟩|} :=
    isClosed_Icc.preimage (by fun_prop)
  exact (h1.inter h2).measurableSet

private lemma singularSliceIntegrand_nonneg_on {s : ℕ} (hs : 1 ≤ s) (θ : ℝ) (lam : Fin s → ℝ)
    (βtilde : ℝ) {β : Fin (s - 1) → ℝ} (hβ : β ∈ singularSliceDomain lam βtilde) :
    0 ≤ singularSliceIntegrand θ lam βtilde β := by
  rw [singularSliceDomain_of_one_le hs] at hβ
  rw [singularSliceIntegrand_of_one_le hs]
  exact mul_nonneg (Real.rpow_nonneg hβ.2.1 _)
    (Real.rpow_nonneg (Finset.prod_nonneg fun i _ ↦ (hβ.1 i).1) _)

/-- Nonnegativity $0 \le \Psi_0(\widetilde{\beta})$ of `singularSliceIntegral` for $1 \le s$. -/
theorem singularSliceIntegral_nonneg {s : ℕ} (hs : 1 ≤ s) (θ : ℝ) (lam : Fin s → ℝ)
    (βtilde : ℝ) : 0 ≤ singularSliceIntegral θ lam βtilde := by
  rw [singularSliceIntegral_def]
  exact setIntegral_nonneg (measurableSet_singularSliceDomain hs lam βtilde)
    (fun β hβ ↦ singularSliceIntegrand_nonneg_on hs θ lam βtilde hβ)

/-- Compact support of `singularSliceIntegral`: for $1 \le s$, $\Psi_0(\widetilde{\beta}) = 0$
whenever $|\widetilde{\beta}| > \sum_{i=1}^s |\lambda_i|$. -/
theorem singularSliceIntegral_eq_zero_of_abs_gt {s : ℕ} (hs : 1 ≤ s) (θ : ℝ) (lam : Fin s → ℝ)
    {βtilde : ℝ} (hgt : (∑ i : Fin s, |lam i|) < |βtilde|) :
    singularSliceIntegral θ lam βtilde = 0 := by
  have hemp : singularSliceDomain lam βtilde = ∅ := by
    rw [singularSliceDomain_of_one_le hs]
    ext β
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨hbox, hlast⟩
    set last : Fin s := ⟨s - 1, by omega⟩
    set S : ℝ := ∑ i : Fin (s - 1),
      signCoeff (lam last) * signCoeff (lam ⟨i.val, by omega⟩) * β i
    have hS_le : |S| ≤ ∑ i : Fin (s - 1), |lam ⟨i.val, by omega⟩| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [abs_mul, abs_mul, abs_of_nonneg (hbox i).1]
      have h12 : |signCoeff (lam last)| * |signCoeff (lam ⟨i.val, by omega⟩)| ≤ 1 := by
        nlinarith [abs_signCoeff_le_one (lam last),
          abs_signCoeff_le_one (lam ⟨i.val, by omega⟩),
          abs_nonneg (signCoeff (lam last)),
          abs_nonneg (signCoeff (lam ⟨i.val, by omega⟩))]
      nlinarith [(hbox i).1, (hbox i).2,
        mul_nonneg (abs_nonneg (signCoeff (lam last)))
          (abs_nonneg (signCoeff (lam ⟨i.val, by omega⟩)))]
    have hsub : |βtilde - S| ≤ |lam last| := by rw [abs_of_nonneg hlast.1]; exact hlast.2
    have hβ_le : |βtilde| ≤ (∑ i : Fin (s - 1), |lam ⟨i.val, by omega⟩|) + |lam last| := by
      calc |βtilde| = |(βtilde - S) + S| := by ring_nf
        _ ≤ |βtilde - S| + |S| := abs_add_le _ _
        _ ≤ |lam last| + ∑ i : Fin (s - 1), |lam ⟨i.val, by omega⟩| := add_le_add hsub hS_le
        _ = (∑ i : Fin (s - 1), |lam ⟨i.val, by omega⟩|) + |lam last| := add_comm _ _
    have hsum_eq : (∑ i : Fin (s - 1), |lam ⟨i.val, by omega⟩|) + |lam last| =
        ∑ i : Fin s, |lam i| := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
      exact (Fin.sum_univ_castSucc (fun i : Fin (m + 1) ↦ |lam i|)).symm
    linarith
  rw [singularSliceIntegral_def, hemp, setIntegral_empty]

/-! ### Part 2: Iterated singular-exponent scaling, boundedness, and continuity -/

private lemma integrable_indicator_Ioc_rpow {M r : ℝ} (hM : 0 ≤ M) (hr : -1 < r) :
    Integrable ((Set.Ioc 0 M).indicator (fun u : ℝ ↦ u ^ r)) ∧
      ∫ u : ℝ, (Set.Ioc 0 M).indicator (fun u : ℝ ↦ u ^ r) u = M ^ (r + 1) / (r + 1) := by
  have hint : IntegrableOn (fun u : ℝ ↦ u ^ r) (Set.Ioc 0 M) volume := by
    simpa [Set.uIoc_of_le hM] using
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := M) hr).1
  refine ⟨(integrable_indicator_iff measurableSet_Ioc).mpr hint, ?_⟩
  rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hM,
    integral_rpow (Or.inl hr), Real.zero_rpow (by linarith), sub_zero]

private lemma integrable_indicator_Icc_abs_rpow {M r : ℝ} (hM : 0 < M) (hr : -1 < r) :
    Integrable ((Set.Icc (-M) M).indicator (fun u : ℝ ↦ |u| ^ r)) ∧
      ∫ u : ℝ, (Set.Icc (-M) M).indicator (fun u : ℝ ↦ |u| ^ r) u =
        2 * M ^ (r + 1) / (r + 1) := by
  have hpos := integrable_indicator_Ioc_rpow hM.le hr
  have heq : ((Set.Icc (-M) M).indicator fun v : ℝ ↦ |v| ^ r) =ᵐ[volume]
      fun u : ℝ ↦ (Set.Ioc 0 M).indicator (fun v : ℝ ↦ v ^ r) u +
        (Set.Ioc 0 M).indicator (fun v : ℝ ↦ v ^ r) (-u) := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with u hu
    rcases lt_or_gt_of_ne (hu : u ≠ 0) with hlt | hgt
    · have hn1 : u ∉ Set.Ioc 0 M := fun h ↦ not_lt_of_ge h.1.le hlt
      by_cases hMle : -M ≤ u
      · have hm1 : u ∈ Set.Icc (-M) M := ⟨hMle, hlt.le.trans hM.le⟩
        have hm2 : -u ∈ Set.Ioc 0 M := ⟨by linarith, by linarith⟩
        simp [hm1, hn1, hm2, abs_of_neg hlt]
      · have hn0 : u ∉ Set.Icc (-M) M := fun h ↦ hMle h.1
        have hn2 : -u ∉ Set.Ioc 0 M := fun h ↦ hMle (by linarith [h.2])
        simp [hn0, hn1, hn2]
    · have hn2 : -u ∉ Set.Ioc 0 M := fun h ↦ not_lt_of_ge h.1.le (by linarith)
      by_cases hleM : u ≤ M
      · have hm1 : u ∈ Set.Icc (-M) M := ⟨by linarith, hleM⟩
        have hm2 : u ∈ Set.Ioc 0 M := ⟨hgt, hleM⟩
        simp [hm1, hm2, hn2, abs_of_pos hgt]
      · have hn0 : u ∉ Set.Icc (-M) M := fun h ↦ hleM h.2
        have hn1 : u ∉ Set.Ioc 0 M := fun h ↦ hleM h.2
        simp [hn0, hn1, hn2]
  refine ⟨(hpos.1.add hpos.1.comp_neg).congr heq.symm, ?_⟩
  rw [integral_congr_ae heq, integral_add hpos.1 hpos.1.comp_neg, integral_neg_eq_self, hpos.2]
  ring

private lemma hfun_eq_ofReal_h {η α a σ : ℝ} (h : ℝ → ℝ)
    (hh_def : h = fun u ↦ (Set.Ioi 0).indicator (fun u ↦ u ^ (η - 1) * |a - σ * u| ^ α) u) :
    (fun u : ℝ ↦ ENNReal.ofReal ((Set.Ioi 0).indicator (fun u ↦ u ^ (η - 1)) u) *
        ENNReal.ofReal (|a - σ * u| ^ α)) = fun u : ℝ ↦ ENNReal.ofReal (h u) := by
  subst hh_def; ext u
  rw [← ENNReal.ofReal_mul (indicator_nonneg (fun v (hv : v ∈ Set.Ioi 0) ↦
    Real.rpow_nonneg (mem_Ioi.mp hv).le _) u)]
  by_cases hu : u ∈ Set.Ioi (0 : ℝ) <;> simp [hu]

private lemma lintegral_rpow_mul_abs_sub_rpow_le {η α : ℝ} (hη0 : 0 < η)
    (hα1 : -1 < α) (hα0 : α < 0) (hsum : α + η < 0) :
    ∃ B : ℝ, 0 < B ∧ ∀ {a σ : ℝ}, a ≠ 0 → (σ = 1 ∨ σ = -1) →
      ∫⁻ u : ℝ, ENNReal.ofReal ((Set.Ioi 0).indicator (fun u ↦ u ^ (η - 1)) u) *
          ENNReal.ofReal (|a - σ * u| ^ α) ≤
        ENNReal.ofReal (B * |a| ^ (α + η)) := by
  let dom : ℝ → ℝ := fun t ↦
    (2 : ℝ) ^ (-α) * (Set.Ioc 0 1).indicator (fun u ↦ u ^ (η - 1)) t +
      (2 : ℝ) ^ (1 - η) * (Set.Icc (-1) 1).indicator (fun v ↦ |v| ^ α) (t - 1) +
      (3 : ℝ) ^ (-α) * (Set.Ioi 1).indicator (fun u ↦ u ^ (α + η - 1)) t
  have hdom_int : Integrable dom :=
    ((((integrable_indicator_Ioc_rpow zero_le_one (by linarith)).1.const_mul _).add
      (((integrable_indicator_Icc_abs_rpow one_pos hα1).1.comp_sub_right 1).const_mul _)).add
      (((integrable_indicator_iff measurableSet_Ioi).mpr
        (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos)).const_mul _))
  set B : ℝ := max 1 (∫ t : ℝ, dom t)
  refine ⟨B, lt_max_of_lt_left one_pos, fun {a σ} ha hσ ↦ ?_⟩
  set δ : ℝ := signCoeff a * σ
  have hδ : δ = 1 ∨ δ = -1 := by
    rcases lt_or_gt_of_ne ha with han | hap <;> rcases hσ with rfl | rfl <;> simp [δ, *]
  let g : ℝ → ℝ := fun t ↦ (Set.Ioi 0).indicator (fun t ↦ t ^ (η - 1) * |t - δ| ^ α) t
  have hg_nn : ∀ t : ℝ, 0 ≤ g t := fun t ↦ indicator_nonneg
    (fun u (hu : u ∈ Set.Ioi 0) ↦ mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp hu).le _)
      (Real.rpow_nonneg (abs_nonneg _) _)) t
  have hg_le_dom : ∀ᵐ t : ℝ, g t ≤ dom t := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with t ht1
    have h1_nn : 0 ≤ (2 : ℝ) ^ (-α) * (Set.Ioc 0 1).indicator (fun u ↦ u ^ (η - 1)) t :=
      mul_nonneg (by positivity)
        (indicator_nonneg (fun u (hu : u ∈ Set.Ioc 0 1) ↦ Real.rpow_nonneg hu.1.le _) t)
    have h2_nn : 0 ≤ (2 : ℝ) ^ (1 - η) *
        (Set.Icc (-1) 1).indicator (fun v ↦ |v| ^ α) (t - 1) :=
      mul_nonneg (by positivity)
        (indicator_nonneg (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (t - 1))
    have h3_nn : 0 ≤ (3 : ℝ) ^ (-α) *
        (Set.Ioi 1).indicator (fun u ↦ u ^ (α + η - 1)) t :=
      mul_nonneg (by positivity) (indicator_nonneg (fun u (hu : u ∈ Set.Ioi 1) ↦
        Real.rpow_nonneg (zero_le_one.trans (mem_Ioi.mp hu).le) _) t)
    dsimp only [g, dom]
    by_cases ht0 : 0 < t
    · rw [indicator_of_mem (mem_Ioi.mpr ht0)]
      have hδ_le : |t - δ| ^ α ≤ |t - 1| ^ α := by
        rcases hδ with h1' | h1'
        · rw [h1']
        · rw [h1', sub_neg_eq_add]
          refine Real.rpow_le_rpow_of_nonpos (abs_pos.mpr (sub_ne_zero.mpr ht1)) ?_ hα0.le
          rw [abs_of_pos (by linarith : 0 < t + 1)]
          rcases le_or_gt t 1 with hle | hgt
          · rw [abs_of_nonpos (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
      rcases le_or_gt t (1 / 2) with ht_half | ht_half
      · have hrp : |t - 1| ^ α ≤ (2 : ℝ) ^ (-α) :=
          (Real.rpow_le_rpow_of_nonpos (by positivity)
            (by rw [abs_of_neg (by linarith)]; linarith : 1 / 2 ≤ |t - 1|) hα0.le).trans_eq
            (by rw [one_div, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two])
        have hm : t ^ (η - 1) * |t - δ| ^ α ≤
            (2 : ℝ) ^ (-α) * (Set.Ioc 0 1).indicator (fun u ↦ u ^ (η - 1)) t := by
          rw [indicator_of_mem (⟨ht0, by linarith⟩ : t ∈ Set.Ioc 0 1), mul_comm ((2 : ℝ) ^ (-α))]
          exact mul_le_mul_of_nonneg_left (hδ_le.trans hrp) (Real.rpow_nonneg ht0.le _)
        linarith
      · rcases le_or_gt t (3 / 2) with ht_three | ht_three
        · have hrp : t ^ (η - 1) ≤ (2 : ℝ) ^ (1 - η) :=
            (Real.rpow_le_rpow_of_nonpos (by positivity) ht_half.le (by linarith)).trans_eq
              (by rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, neg_sub])
          have hm : t ^ (η - 1) * |t - δ| ^ α ≤
              (2 : ℝ) ^ (1 - η) * (Set.Icc (-1) 1).indicator (fun v ↦ |v| ^ α) (t - 1) := by
            rw [indicator_of_mem (⟨by linarith, by linarith⟩ : t - 1 ∈ Set.Icc (-1) 1)]
            exact mul_le_mul hrp hδ_le (Real.rpow_nonneg (abs_nonneg _) _) (by positivity)
          linarith
        · have hrp : |t - 1| ^ α ≤ (3 : ℝ) ^ (-α) * t ^ α := by
            calc |t - 1| ^ α ≤ (t / 3) ^ α := Real.rpow_le_rpow_of_nonpos (by positivity)
                  (by rw [abs_of_pos (by linarith)]; linarith) hα0.le
              _ = (3 : ℝ) ^ (-α) * t ^ α := by
                  rw [div_eq_mul_inv, Real.mul_rpow ht0.le (by positivity),
                    Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), mul_comm]
          have hm : t ^ (η - 1) * |t - δ| ^ α ≤
              (3 : ℝ) ^ (-α) * (Set.Ioi 1).indicator (fun u ↦ u ^ (α + η - 1)) t := by
            rw [indicator_of_mem (mem_Ioi.mpr (by linarith))]
            calc t ^ (η - 1) * |t - δ| ^ α
                ≤ t ^ (η - 1) * ((3 : ℝ) ^ (-α) * t ^ α) :=
                  mul_le_mul_of_nonneg_left (hδ_le.trans hrp) (Real.rpow_nonneg ht0.le _)
              _ = (3 : ℝ) ^ (-α) * t ^ (α + η - 1) := by
                  rw [mul_left_comm, ← Real.rpow_add ht0]; ring_nf
          linarith
    · rw [indicator_of_notMem (fun hm ↦ ht0 (mem_Ioi.mp hm))]; linarith
  have hg_int : Integrable g := hdom_int.mono'
    (Measurable.indicator (by fun_prop) measurableSet_Ioi).aestronglyMeasurable
    (by filter_upwards [hg_le_dom] with t ht; rwa [Real.norm_eq_abs, abs_of_nonneg (hg_nn t)])
  have hg_int_le : ∫ t : ℝ, g t ≤ B :=
    (integral_mono_ae hg_int hdom_int hg_le_dom).trans (le_max_right 1 _)
  have ha_pos : 0 < |a| := abs_pos.mpr ha
  let h : ℝ → ℝ := fun u ↦ (Set.Ioi 0).indicator (fun u ↦ u ^ (η - 1) * |a - σ * u| ^ α) u
  have hh_eq : ∀ u : ℝ, h u = |a| ^ (α + η - 1) * g (|a|⁻¹ * u) := fun u ↦ by
    dsimp only [h, g]
    by_cases hu : 0 < u
    · have hu' : 0 < |a|⁻¹ * u := mul_pos (inv_pos.mpr ha_pos) hu
      rw [indicator_of_mem (mem_Ioi.mpr hu), indicator_of_mem (mem_Ioi.mpr hu')]
      have hurp : u ^ (η - 1) = |a| ^ (η - 1) * (|a|⁻¹ * u) ^ (η - 1) := by
        conv_lhs => rw [show u = |a| * (|a|⁻¹ * u) by field_simp [ha_pos.ne']]
        exact Real.mul_rpow ha_pos.le hu'.le
      have hsub_eq : |a - σ * u| = |a| * |(|a|⁻¹ * u - δ)| := by
        have hσ_sq : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
        have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
        have h1 : a - σ * u = -(σ * (|a| * (|a|⁻¹ * u - δ))) := by
          dsimp [δ]
          calc a - σ * u = (σ ^ 2) * (signCoeff a * |a|) - σ * u := by
                rw [hσ_sq, signCoeff_mul_abs a, one_mul]
            _ = -(σ * (|a| * (|a|⁻¹ * u - signCoeff a * σ))) := by field_simp [ha_pos.ne']; ring
        rw [h1, abs_neg, abs_mul, hσ_abs, one_mul, abs_mul, abs_of_pos ha_pos]
      rw [hurp, hsub_eq, Real.mul_rpow ha_pos.le (abs_nonneg _), mul_mul_mul_comm,
        ← Real.rpow_add ha_pos]; ring_nf
    · have hu' : ¬(0 < |a|⁻¹ * u) := fun hpos ↦ hu (by
        have hmul := mul_pos ha_pos hpos
        rwa [← mul_assoc, mul_inv_cancel₀ ha_pos.ne', one_mul] at hmul)
      rw [indicator_of_notMem (fun hm ↦ hu (mem_Ioi.mp hm)),
        indicator_of_notMem (fun hm ↦ hu' (mem_Ioi.mp hm)), mul_zero]
  have hh_int : Integrable h := by
    rw [funext hh_eq]; exact (hg_int.comp_mul_left' (inv_ne_zero ha_pos.ne')).const_mul _
  have hint_eq : ∫ u : ℝ, h u ≤ B * |a| ^ (α + η) := by
    have hpow1 : |a| ^ (α + η - 1) * |a| = |a| ^ (α + η) := by
      rw [← Real.rpow_add_one ha_pos.ne']; ring_nf
    rw [funext hh_eq, integral_const_mul, Measure.integral_comp_mul_left g |a|⁻¹,
      inv_inv, abs_of_pos ha_pos, smul_eq_mul, ← mul_assoc, hpow1, mul_comm]
    exact mul_le_mul_of_nonneg_right hg_int_le (Real.rpow_nonneg ha_pos.le _)
  rw [hfun_eq_ofReal_h h rfl, ← ofReal_integral_eq_lintegral_ofReal hh_int
    (Filter.Eventually.of_forall fun u ↦ by rw [hh_eq]; exact mul_nonneg (by positivity) (hg_nn _))]
  exact ENNReal.ofReal_le_ofReal hint_eq

private lemma lintegral_pi_peel_coord_le {η : ℝ} (hη0 : 0 < η) :
    ∀ (n : ℕ), (((n + 1 : ℕ) : ℝ) * η < 1) →
      ∃ C : ℝ, 0 < C ∧ ∀ (σ : Fin (n + 1) → ℝ), (∀ i, σ i = 1 ∨ σ i = -1) →
        ∀ (r : Fin (n + 1)) {h : ℝ → ℝ}, Measurable h → ∀ (βtilde : ℝ),
          ∫⁻ x : Fin (n + 1) → ℝ, ENNReal.ofReal (h (x r)) *
              (∏ j : Fin n, ENNReal.ofReal
                ((Set.Ioi 0).indicator (fun u ↦ u ^ (η - 1)) (x (r.succAbove j)))) *
              ENNReal.ofReal (|βtilde - ∑ i : Fin (n + 1), σ i * x i| ^ (η - 1)) ≤
            ENNReal.ofReal C * ∫⁻ u : ℝ, ENNReal.ofReal (h u) *
              ENNReal.ofReal (|βtilde - σ r * u| ^ (((n + 1 : ℕ) : ℝ) * η - 1))
  | 0, _ => ⟨1, one_pos, fun σ _ r {h} hh_meas βtilde ↦ by
      have hr0 : r = 0 := Fin.eq_zero r
      subst hr0
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 1 ↦ ℝ) 0
      have hmp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 1 ↦ ℝ) 0
      let f : ℝ → ℝ≥0∞ := fun u ↦ ENNReal.ofReal (h u) *
        ENNReal.ofReal (|βtilde - σ 0 * u| ^ (η - 1))
      have hf_meas : Measurable f := (ENNReal.measurable_ofReal.comp hh_meas).mul
        (ENNReal.measurable_ofReal.comp (by fun_prop))
      have hpt : (fun x : Fin 1 → ℝ ↦ ENNReal.ofReal (h (x 0)) * (∏ j : Fin 0, ENNReal.ofReal
          ((Set.Ioi 0).indicator (fun u ↦ u ^ (η - 1)) (x ((0 : Fin 1).succAbove j)))) *
          ENNReal.ofReal (|βtilde - ∑ i : Fin 1, σ i * x i| ^ (η - 1))) = fun x ↦ f (x 0) := by
        ext x; simp [f]
      have heq1 : ∫⁻ x : Fin 1 → ℝ, f (x 0) = ∫⁻ p : ℝ × (Fin 0 → ℝ), f p.1 :=
        (hmp.symm.lintegral_comp (hf_meas.comp (measurable_pi_apply 0))).symm.trans
          (lintegral_congr fun p ↦ by simp)
      have heq2 : ∫⁻ p : ℝ × (Fin 0 → ℝ), f p.1 = ∫⁻ u : ℝ, f u := by
        have hv : (volume : Measure (ℝ × (Fin 0 → ℝ))) = volume.prod volume :=
          Measure.volume_eq_prod ℝ (Fin 0 → ℝ)
        rw [hv, MeasureTheory.lintegral_prod (fun p : ℝ × (Fin 0 → ℝ) ↦ f p.1)
          (hf_meas.comp measurable_fst).aemeasurable]
        have hvol : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
          simpa using MeasureTheory.volume_pi_pi (fun _ : Fin 0 ↦ (Set.univ : Set ℝ))
        simp [hvol]
      simp only [Nat.zero_add, Nat.cast_one, one_mul, ENNReal.ofReal_one]
      rw [hpt, heq1, heq2]⟩
  | k + 1, hn => by
    have hk : ((k + 1 : ℕ) : ℝ) * η < 1 := by
      have : ((k + 1 : ℕ) : ℝ) < ((k + 1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self _
      nlinarith
    obtain ⟨Cₖ, hCₖ, ih⟩ := lintegral_pi_peel_coord_le hη0 k hk
    set αₖ : ℝ := ((k + 1 : ℕ) : ℝ) * η - 1
    have hsum : αₖ + η < 0 := by
      have : αₖ + η = ((k + 1 + 1 : ℕ) : ℝ) * η - 1 := by dsimp [αₖ]; push_cast; ring
      linarith
    obtain ⟨B, hB, h1d⟩ := lintegral_rpow_mul_abs_sub_rpow_le hη0
      (by dsimp [αₖ]; linarith [mul_pos (by positivity : (0 : ℝ) < (k + 1 : ℕ)) hη0])
      (by dsimp [αₖ]; linarith) hsum
    refine ⟨Cₖ * B, mul_pos hCₖ hB, fun σ hσ r {h} hh_meas βtilde ↦ ?_⟩
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 2) ↦ ℝ) r
    have hmp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (k + 2) ↦ ℝ) r
    let F : (Fin (k + 2) → ℝ) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (h (x r)) *
      (∏ j : Fin (k + 1), ENNReal.ofReal
        ((Set.Ioi 0).indicator (fun u ↦ u ^ (η - 1)) (x (r.succAbove j)))) *
      ENNReal.ofReal (|βtilde - ∑ i : Fin (k + 2), σ i * x i| ^ (η - 1))
    have hF_meas : Measurable F := Measurable.mul (Measurable.mul
      (ENNReal.measurable_ofReal.comp (hh_meas.comp (measurable_pi_apply r)))
      (Finset.measurable_prod _ fun j _ ↦ ENNReal.measurable_ofReal.comp
        ((Measurable.indicator (by fun_prop) measurableSet_Ioi).comp
          (measurable_pi_apply (r.succAbove j)))))
      (ENNReal.measurable_ofReal.comp (by fun_prop))
    have heq1 : ∫⁻ x : Fin (k + 2) → ℝ, F x =
        ∫⁻ u : ℝ, ∫⁻ y : Fin (k + 1) → ℝ, F (e.symm (u, y)) := by
      trans ∫⁻ p : ℝ × (Fin (k + 1) → ℝ), F (e.symm p)
      · exact (hmp.symm.lintegral_comp hF_meas).symm
      · exact MeasureTheory.lintegral_prod _ (hF_meas.comp e.symm.measurable).aemeasurable
    rw [heq1]
    have hinner : ∀ᵐ u : ℝ, ∫⁻ y : Fin (k + 1) → ℝ, F (e.symm (u, y)) ≤
        ENNReal.ofReal (Cₖ * B) * (ENNReal.ofReal (h u) *
          ENNReal.ofReal (|βtilde - σ r * u| ^ (((k + 1 + 1 : ℕ) : ℝ) * η - 1))) := by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (σ r * βtilde))] with u hu
      have ha' : βtilde - σ r * u ≠ 0 := fun h0 ↦ hu (by
        have hsq : σ r ^ 2 = 1 := by rcases hσ r with hs1 | hs1 <;> simp [hs1]
        simp only [mem_singleton_iff]
        calc u = σ r ^ 2 * u := by rw [hsq, one_mul]
          _ = σ r * (σ r * u) := by ring
          _ = σ r * βtilde := by rw [sub_eq_zero.mp h0])
      let h0 : ℝ → ℝ := (Set.Ioi 0).indicator (fun v ↦ v ^ (η - 1))
      have hh0_meas : Measurable h0 := Measurable.indicator (by fun_prop) measurableSet_Ioi
      let σ' : Fin (k + 1) → ℝ := fun j ↦ σ (r.succAbove j)
      have hrew : ∀ y : Fin (k + 1) → ℝ, F (e.symm (u, y)) = ENNReal.ofReal (h u) *
          (ENNReal.ofReal (h0 (y 0)) *
            (∏ m : Fin k, ENNReal.ofReal (h0 (y ((0 : Fin (k + 1)).succAbove m)))) *
            ENNReal.ofReal (|(βtilde - σ r * u) - ∑ j : Fin (k + 1), σ' j * y j| ^ (η - 1))) :=
        fun y ↦ by
          dsimp [F, e, σ', h0]
          rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
            Fin.sum_univ_succAbove _ r, Fin.prod_univ_succ]
          simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, mul_assoc, sub_sub]
      simp_rw [hrew, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hstep := ih σ' (fun j ↦ hσ _) 0 hh0_meas (βtilde - σ r * u)
      have h1d_step := h1d (a := βtilde - σ r * u) (σ := σ' 0) ha' (hσ _)
      have hα_eq : αₖ + η = ((k + 1 + 1 : ℕ) : ℝ) * η - 1 := by dsimp [αₖ]; push_cast; ring
      calc ENNReal.ofReal (h u) * _
          ≤ ENNReal.ofReal (h u) * (ENNReal.ofReal Cₖ * ∫⁻ v : ℝ,
              ENNReal.ofReal (h0 v) * ENNReal.ofReal (|(βtilde - σ r * u) - σ' 0 * v| ^ αₖ)) := by
            gcongr
        _ ≤ ENNReal.ofReal (h u) * (ENNReal.ofReal Cₖ *
              ENNReal.ofReal (B * |βtilde - σ r * u| ^ (αₖ + η))) := by gcongr
        _ = ENNReal.ofReal (Cₖ * B) * (ENNReal.ofReal (h u) *
              ENNReal.ofReal (|βtilde - σ r * u| ^ (((k + 1 + 1 : ℕ) : ℝ) * η - 1))) := by
            rw [hα_eq, ENNReal.ofReal_mul hB.le, ENNReal.ofReal_mul hCₖ.le]
            ring
    exact (lintegral_mono_ae hinner).trans_eq (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)

private lemma lintegral_pi_peel_last_le {n : ℕ} {η : ℝ} (hη0 : 0 < η)
    (hn : ((n + 1 : ℕ) : ℝ) * η < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (σ : Fin (n + 1) → ℝ), (∀ i, σ i = 1 ∨ σ i = -1) →
      ∀ {h : ℝ → ℝ}, Measurable h → ∀ (βtilde : ℝ),
        ∫⁻ x : Fin (n + 1) → ℝ,
            (∏ i : Fin (n + 1),
              ENNReal.ofReal ((Set.Ioi 0).indicator (fun u ↦ u ^ (η - 1)) (x i))) *
            ENNReal.ofReal (h (βtilde - ∑ i : Fin (n + 1), σ i * x i)) ≤
          ENNReal.ofReal C * ∫⁻ u : ℝ, ENNReal.ofReal (h u) *
            ENNReal.ofReal (|βtilde - u| ^ (((n + 1 : ℕ) : ℝ) * η - 1)) := by
  obtain ⟨Cₙ, hCₙ, hcoord⟩ := lintegral_pi_peel_coord_le hη0 n hn
  refine ⟨Cₙ, hCₙ, fun σ hσ {h} hh_meas βtilde ↦ ?_⟩
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
  have hmp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
  let h0 : ℝ → ℝ := (Set.Ioi 0).indicator (fun v ↦ v ^ (η - 1))
  have hh0_meas : Measurable h0 := Measurable.indicator (by fun_prop) measurableSet_Ioi
  let F : (Fin (n + 1) → ℝ) → ℝ≥0∞ := fun x ↦
    (∏ i : Fin (n + 1), ENNReal.ofReal (h0 (x i))) *
      ENNReal.ofReal (h (βtilde - ∑ i : Fin (n + 1), σ i * x i))
  have hF_meas : Measurable F := Measurable.mul
    (Finset.measurable_prod _ fun i _ ↦ ENNReal.measurable_ofReal.comp
      (hh0_meas.comp (measurable_pi_apply i)))
    (ENNReal.measurable_ofReal.comp (hh_meas.comp (by fun_prop)))
  have heq1 : ∫⁻ x : Fin (n + 1) → ℝ, F x =
      ∫⁻ y : Fin n → ℝ, ∫⁻ u₀ : ℝ, F (e.symm (u₀, y)) := by
    trans ∫⁻ p : ℝ × (Fin n → ℝ), F (e.symm p)
    · exact (hmp.symm.lintegral_comp hF_meas).symm
    · rw [Measure.volume_eq_prod]
      exact MeasureTheory.lintegral_prod_symm _ (hF_meas.comp e.symm.measurable).aemeasurable
  let G : (Fin n → ℝ) → ℝ → ℝ≥0∞ := fun y u ↦ ENNReal.ofReal (h u) *
    ((∏ j : Fin n, ENNReal.ofReal (h0 (y j))) *
      ENNReal.ofReal (|(βtilde - u) - ∑ j : Fin n, σ j.succ * y j| ^ (η - 1)))
  have hG_meas : Measurable (Function.uncurry G) := Measurable.mul
    (ENNReal.measurable_ofReal.comp (hh_meas.comp measurable_snd))
    (Measurable.mul (Finset.measurable_prod _ fun j _ ↦ ENNReal.measurable_ofReal.comp
      (hh0_meas.comp ((measurable_pi_apply j).comp measurable_fst)))
      (ENNReal.measurable_ofReal.comp (by fun_prop)))
  have hind_le : ∀ w : ℝ, h0 w ≤ |w| ^ (η - 1) := fun w ↦ by
    by_cases hw : w ∈ Set.Ioi (0 : ℝ)
    · rw [show h0 w = w ^ (η - 1) from indicator_of_mem hw _, abs_of_pos (mem_Ioi.mp hw)]
    · rw [show h0 w = 0 from indicator_of_notMem hw _]; exact Real.rpow_nonneg (abs_nonneg w) _
  have hsub_y : ∀ y : Fin n → ℝ, ∫⁻ u₀ : ℝ, F (e.symm (u₀, y)) ≤ ∫⁻ u : ℝ, G y u := fun y ↦ by
    set A : ℝ := βtilde - ∑ j : Fin n, σ j.succ * y j
    have hrew : ∀ u₀ : ℝ, F (e.symm (u₀, y)) =
        (∏ j : Fin n, ENNReal.ofReal (h0 (y j))) * ENNReal.ofReal (h0 u₀) *
          ENNReal.ofReal (h (A - σ 0 * u₀)) := fun u₀ ↦ by
      dsimp [F, e, A]
      rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
        Fin.prod_univ_succ, Fin.sum_univ_succ]
      simp only [Fin.insertNth_zero, Fin.cons_zero, Fin.cons_succ, cast_eq]
      rw [mul_comm (ENNReal.ofReal (h0 u₀)), sub_add_eq_sub_sub, sub_right_comm]
    simp_rw [hrew]
    rcases hσ 0 with h0_eq | h0_eq
    · simp_rw [h0_eq, one_mul]; rw [← lintegral_sub_left_eq_self _ A]
      refine lintegral_mono fun u ↦ ?_
      have habs : |A - u| = |(βtilde - u) - ∑ j : Fin n, σ j.succ * y j| := by dsimp [A]; ring_nf
      rw [sub_sub_self]
      calc _ ≤ (∏ j : Fin n, ENNReal.ofReal (h0 (y j))) *
              ENNReal.ofReal (|(βtilde - u) - ∑ j : Fin n, σ j.succ * y j| ^ (η - 1)) *
              ENNReal.ofReal (h u) := by gcongr; exact (hind_le _).trans_eq (by rw [habs])
        _ = G y u := by dsimp [G]; ring
    · simp_rw [h0_eq, neg_one_mul, sub_neg_eq_add]; rw [← lintegral_add_left_eq_self _ (-A)]
      refine lintegral_mono fun u ↦ ?_
      have habs : |-A + u| = |(βtilde - u) - ∑ j : Fin n, σ j.succ * y j| := by
        dsimp [A]; rw [← abs_neg]; ring_nf
      rw [show A + (-A + u) = u by ring]
      calc _ ≤ (∏ j : Fin n, ENNReal.ofReal (h0 (y j))) *
              ENNReal.ofReal (|(βtilde - u) - ∑ j : Fin n, σ j.succ * y j| ^ (η - 1)) *
              ENNReal.ofReal (h u) := by gcongr; exact (hind_le _).trans_eq (by rw [habs])
        _ = G y u := by dsimp [G]; ring
  rw [heq1]
  refine (lintegral_mono hsub_y).trans ?_
  rw [MeasureTheory.lintegral_lintegral_swap hG_meas.aemeasurable]
  let σ' : Fin (n + 1) → ℝ := Fin.cons 1 (fun j ↦ σ j.succ)
  have hσ' : ∀ i, σ' i = 1 ∨ σ' i = -1 := Fin.cases (Or.inl rfl) (fun j ↦ hσ j.succ)
  have heq2 : ∫⁻ u : ℝ, ∫⁻ y : Fin n → ℝ, G y u =
      ∫⁻ x : Fin (n + 1) → ℝ, ENNReal.ofReal (h (x 0)) *
        (∏ j : Fin n, ENNReal.ofReal (h0 (x ((0 : Fin (n + 1)).succAbove j)))) *
        ENNReal.ofReal (|βtilde - ∑ i : Fin (n + 1), σ' i * x i| ^ (η - 1)) := by
    let F' : (Fin (n + 1) → ℝ) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (h (x 0)) *
      (∏ j : Fin n, ENNReal.ofReal (h0 (x ((0 : Fin (n + 1)).succAbove j)))) *
      ENNReal.ofReal (|βtilde - ∑ i : Fin (n + 1), σ' i * x i| ^ (η - 1))
    have hF'_meas : Measurable F' := Measurable.mul (Measurable.mul
      (ENNReal.measurable_ofReal.comp (hh_meas.comp (measurable_pi_apply 0)))
      (Finset.measurable_prod _ fun j _ ↦ ENNReal.measurable_ofReal.comp
        (hh0_meas.comp (measurable_pi_apply _)))) (ENNReal.measurable_ofReal.comp (by fun_prop))
    have hswap : ∫⁻ x : Fin (n + 1) → ℝ, F' x =
        ∫⁻ u : ℝ, ∫⁻ y : Fin n → ℝ, F' (e.symm (u, y)) := by
      trans ∫⁻ p : ℝ × (Fin n → ℝ), F' (e.symm p)
      · exact (hmp.symm.lintegral_comp hF'_meas).symm
      · exact MeasureTheory.lintegral_prod _ (hF'_meas.comp e.symm.measurable).aemeasurable
    rw [hswap]
    refine lintegral_congr fun u ↦ lintegral_congr fun y ↦ ?_
    dsimp [F', G, e, σ']
    rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply, Fin.sum_univ_succ]
    simp only [Fin.insertNth_zero, Fin.cons_zero, Fin.cons_succ, cast_eq, one_mul, sub_sub]
    ring_nf
  rw [heq2]
  simpa only [σ', Fin.cons_zero, one_mul] using hcoord σ' hσ' 0 hh_meas βtilde

private lemma lintegral_weighted_young_le {η α M ε : ℝ} (hη1 : η < 1)
    (hα0 : α < 0) (hsum : 0 < α + η) (hM : 0 < M) (hε : 0 < ε)
    {h : ℝ → ℝ} (hh_meas : Measurable h) (hh_nn : ∀ u, 0 ≤ h u)
    (hh_supp : ∀ u, u ∉ Set.Icc 0 M → h u = 0) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (a : ℝ) :
    let w₁ : ℝ := ((1 - η) + (1 + α)) / 2
    let w₂ : ℝ := 1 - w₁
    let γ₂ : ℝ := α / w₂
    ∫⁻ u : ℝ, ENNReal.ofReal (h u) * ENNReal.ofReal (|a - σ * u| ^ α) ≤
      ENNReal.ofReal (w₁ * ε ^ (-1 / w₁)) * (∫⁻ u : ℝ, ENNReal.ofReal (h u ^ (1 / w₁))) +
        ENNReal.ofReal (w₂ * ε ^ (1 / w₂) * ((2 / (γ₂ + 1) + 1) * M ^ (γ₂ + 1))) := by
  intro w₁ w₂ γ₂
  have hw₁_pos : 0 < w₁ := by dsimp [w₁]; linarith
  have hw₂_pos : 0 < w₂ := by dsimp [w₂, w₁]; linarith
  have hw_sum : w₁ + w₂ = 1 := by dsimp [w₂]; ring
  have hγ₂_gt : -1 < γ₂ := by
    dsimp [γ₂]; rw [lt_div_iff₀ hw₂_pos]; have : w₁ < 1 + α := by dsimp [w₁]; linarith
    dsimp [w₂]; linarith
  have hγ₂_lt : γ₂ < 0 := div_neg_of_neg_of_pos hα0 hw₂_pos
  let K : ℝ → ℝ := fun u ↦ (Set.Icc (-M) M).indicator (fun v ↦ |v| ^ γ₂) (a - σ * u) +
    (Set.Icc 0 M).indicator (fun _ ↦ M ^ γ₂) u
  have hK_nn : ∀ u : ℝ, 0 ≤ K u := fun u ↦ add_nonneg
    (indicator_nonneg (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)
    (indicator_nonneg (fun _ _ ↦ Real.rpow_nonneg hM.le _) _)
  have hpt : ∀ u : ℝ, h u * |a - σ * u| ^ α ≤
      w₁ * ε ^ (-1 / w₁) * h u ^ (1 / w₁) + w₂ * ε ^ (1 / w₂) * K u := fun u ↦ by
    have hrhs_nn : 0 ≤ w₁ * ε ^ (-1 / w₁) * h u ^ (1 / w₁) + w₂ * ε ^ (1 / w₂) * K u :=
      add_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (hh_nn u) _))
        (mul_nonneg (by positivity) (hK_nn u))
    by_cases hu_mem : u ∈ Set.Icc 0 M
    · have hK_ge : |a - σ * u| ^ γ₂ ≤ K u := by
        rcases le_or_gt |a - σ * u| M with hle | hgt
        · have h2 := indicator_nonneg (fun (_ : ℝ) (_ : _ ∈ Set.Icc 0 M) ↦
            Real.rpow_nonneg hM.le γ₂) u
          dsimp [K]; rw [indicator_of_mem (abs_le.mp hle)]; linarith
        · have hrp := Real.rpow_le_rpow_of_nonpos hM hgt.le hγ₂_lt.le
          have h1 := indicator_nonneg (fun (v : ℝ) (_ : v ∈ Set.Icc (-M) M) ↦
            Real.rpow_nonneg (abs_nonneg v) γ₂) (a - σ * u)
          dsimp [K]; rw [indicator_of_mem hu_mem]; linarith
      by_cases hh0 : h u = 0
      · rw [hh0, zero_mul]
        exact add_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg le_rfl _))
          (mul_nonneg (by positivity) (hK_nn u))
      · have hhu_pos : 0 < h u := lt_of_le_of_ne (hh_nn u) (Ne.symm hh0)
        by_cases ha0 : a - σ * u = 0
        · rw [ha0, abs_zero, Real.zero_rpow hα0.ne, mul_zero]; exact hrhs_nn
        · have habs_pos : 0 < |a - σ * u| := abs_pos.mpr ha0
          set p₁ : ℝ := ε ^ (-1 / w₁) * h u ^ (1 / w₁)
          set p₂ : ℝ := ε ^ (1 / w₂) * |a - σ * u| ^ γ₂
          have hprod : p₁ ^ w₁ * p₂ ^ w₂ = h u * |a - σ * u| ^ α := by
            dsimp [p₁, p₂, γ₂]
            rw [Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hε.le,
              ← Real.rpow_mul hhu_pos.le, ← Real.rpow_mul hε.le, ← Real.rpow_mul habs_pos.le,
              div_mul_cancel₀ _ hw₁_pos.ne', one_div_mul_cancel hw₁_pos.ne',
              one_div_mul_cancel hw₂_pos.ne', div_mul_cancel₀ _ hw₂_pos.ne',
              Real.rpow_one, Real.rpow_neg_one, Real.rpow_one]
            field_simp [hε.ne']
          have hy := Real.geom_mean_le_arith_mean2_weighted hw₁_pos.le hw₂_pos.le
            (by positivity : 0 ≤ p₁) (by positivity : 0 ≤ p₂) hw_sum
          rw [hprod] at hy
          have hstep : w₂ * p₂ ≤ w₂ * ε ^ (1 / w₂) * K u := by
            dsimp [p₂]; rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hK_ge (by positivity)
          dsimp [p₁] at hy; linarith [hy, hstep]
    · rw [hh_supp u hu_mem, zero_mul]
      exact add_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg le_rfl _))
        (mul_nonneg (by positivity) (hK_nn u))
  have hK_int1 := integrable_indicator_Icc_abs_rpow hM hγ₂_gt
  have hK_sub_int : Integrable (fun u : ℝ ↦
      (Set.Icc (-M) M).indicator (fun v ↦ |v| ^ γ₂) (a - σ * u)) ∧
      ∫ u : ℝ, (Set.Icc (-M) M).indicator (fun v ↦ |v| ^ γ₂) (a - σ * u) =
        2 * M ^ (γ₂ + 1) / (γ₂ + 1) := by
    rcases hσ with rfl | rfl
    · simp only [one_mul]
      exact ⟨hK_int1.1.comp_sub_left a, by rw [integral_sub_left_eq_self _ volume a, hK_int1.2]⟩
    · simp only [neg_one_mul, sub_neg_eq_add]
      exact ⟨hK_int1.1.comp_add_left a, by rw [integral_add_left_eq_self _ a, hK_int1.2]⟩
  have hK_int2 : Integrable ((Set.Icc 0 M).indicator fun _ : ℝ ↦ M ^ γ₂) ∧
      ∫ u : ℝ, (Set.Icc 0 M).indicator (fun _ : ℝ ↦ M ^ γ₂) u = M ^ (γ₂ + 1) := by
    refine ⟨(integrable_indicator_iff measurableSet_Icc).mpr
      continuousOn_const.integrableOn_Icc, ?_⟩
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
      Real.volume_real_Icc_of_le hM.le, sub_zero, mul_comm, ← Real.rpow_add_one hM.ne']
  have hK_lint : ∫⁻ u : ℝ, ENNReal.ofReal (K u) =
      ENNReal.ofReal ((2 / (γ₂ + 1) + 1) * M ^ (γ₂ + 1)) := by
    have hK_int : Integrable K := hK_sub_int.1.add hK_int2.1
    rw [← ofReal_integral_eq_lintegral_ofReal hK_int (Filter.Eventually.of_forall hK_nn)]
    congr 1; dsimp [K]; rw [integral_add hK_sub_int.1 hK_int2.1, hK_sub_int.2, hK_int2.2]; ring
  have hpt_enn : ∀ u : ℝ, ENNReal.ofReal (h u) * ENNReal.ofReal (|a - σ * u| ^ α) ≤
      ENNReal.ofReal (w₁ * ε ^ (-1 / w₁)) * ENNReal.ofReal (h u ^ (1 / w₁)) +
        ENNReal.ofReal (w₂ * ε ^ (1 / w₂)) * ENNReal.ofReal (K u) := fun u ↦ by
    rw [← ENNReal.ofReal_mul (hh_nn u), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (mul_nonneg (by positivity) (Real.rpow_nonneg (hh_nn u) _))
        (mul_nonneg (by positivity) (hK_nn u))]
    exact ENNReal.ofReal_le_ofReal (hpt u)
  have hm1 : Measurable fun u : ℝ ↦
      ENNReal.ofReal (w₁ * ε ^ (-1 / w₁)) * ENNReal.ofReal (h u ^ (1 / w₁)) :=
    Measurable.const_mul (ENNReal.measurable_ofReal.comp (hh_meas.pow_const _)) _
  refine (lintegral_mono hpt_enn).trans ?_
  rw [lintegral_add_left hm1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hK_lint, ← ENNReal.ofReal_mul (by positivity)]

private noncomputable def sliceProfile (M r u : ℝ) : ℝ :=
  (Set.Icc 0 M).indicator (fun v ↦ v ^ r) u

private lemma sliceProfile_nonneg (M r u : ℝ) : 0 ≤ sliceProfile M r u :=
  indicator_nonneg (fun v (hv : v ∈ Set.Icc 0 M) ↦ Real.rpow_nonneg hv.1 r) u

private lemma measurable_sliceProfile (M r : ℝ) : Measurable (sliceProfile M r) :=
  Measurable.indicator (by fun_prop) measurableSet_Icc

private lemma sliceProfile_le_rpow_Ioi {M r η : ℝ} (hM : 0 < M) (hr : η - 1 < r) (r_neg : r < 0)
    (u : ℝ) :
    sliceProfile M r u ≤ M ^ (r - (η - 1)) * (Set.Ioi 0).indicator (fun v ↦ v ^ (η - 1)) u := by
  unfold sliceProfile
  have hioi_nn : 0 ≤ (Set.Ioi 0).indicator (fun v : ℝ ↦ v ^ (η - 1)) u :=
    indicator_nonneg (fun v (hv : v ∈ Set.Ioi 0) ↦ Real.rpow_nonneg (mem_Ioi.mp hv).le _) u
  by_cases hu0 : 0 < u
  · rw [indicator_of_mem (mem_Ioi.mpr hu0)]
    by_cases huM : u ≤ M
    · rw [indicator_of_mem (⟨hu0.le, huM⟩ : u ∈ Set.Icc 0 M)]
      calc u ^ r = u ^ (r - (η - 1)) * u ^ (η - 1) := by rw [← Real.rpow_add hu0]; ring_nf
        _ ≤ M ^ (r - (η - 1)) * u ^ (η - 1) :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hu0.le huM (by linarith))
              (Real.rpow_nonneg hu0.le _)
    · rw [indicator_of_notMem (fun (h : u ∈ Set.Icc 0 M) ↦ huM h.2)]; positivity
  · rcases eq_or_lt_of_le (not_lt.mp hu0) with rfl | hneg
    · rw [indicator_of_mem (⟨le_rfl, hM.le⟩ : (0 : ℝ) ∈ Set.Icc 0 M), Real.zero_rpow r_neg.ne]
      exact mul_nonneg (Real.rpow_nonneg hM.le _) hioi_nn
    · rw [indicator_of_notMem (fun (h : u ∈ Set.Icc 0 M) ↦ not_lt_of_ge h.1 hneg)]
      exact mul_nonneg (Real.rpow_nonneg hM.le _) hioi_nn

private noncomputable def cutoffRamp (M δ u : ℝ) : ℝ :=
  max 0 (min 1 (min ((u - δ) / δ) ((M - δ - u) / δ)))

private noncomputable def approxProfile (M δ r u : ℝ) : ℝ :=
  cutoffRamp M δ u * (max δ u) ^ r

private lemma continuous_approxProfile (M : ℝ) {δ : ℝ} (hδ : 0 < δ) (r : ℝ) :
    Continuous (approxProfile M δ r) :=
  (by unfold cutoffRamp; fun_prop : Continuous (cutoffRamp M δ)).mul
    ((continuous_const.max continuous_id).rpow_const fun _ ↦ Or.inl (lt_max_of_lt_left hδ).ne')

private lemma approxProfile_props {M δ r : ℝ} (hδ : 0 < δ) (_h4δ : 4 * δ ≤ M) (hr : r < 0) :
    (∀ u, 0 ≤ approxProfile M δ r u) ∧
    (∀ u, approxProfile M δ r u ≤ δ ^ r) ∧
    (∀ u, approxProfile M δ r u ≤ sliceProfile M r u) ∧
    (∀ u ∈ Set.Icc (2 * δ) (M - 2 * δ), approxProfile M δ r u = sliceProfile M r u) := by
  have hcut_nn : ∀ u, 0 ≤ cutoffRamp M δ u := fun _ ↦ le_max_left 0 _
  have hcut_le : ∀ u, cutoffRamp M δ u ≤ 1 := fun _ ↦ max_le zero_le_one (min_le_left 1 _)
  refine ⟨fun u ↦ mul_nonneg (hcut_nn u) (Real.rpow_nonneg (by positivity) r),
    fun u ↦ (mul_le_of_le_one_left (Real.rpow_nonneg (by positivity) r) (hcut_le u)).trans
      (Real.rpow_le_rpow_of_nonpos hδ (le_max_left δ u) hr.le),
    fun u ↦ ?_, fun u hu ↦ ?_⟩
  · by_cases hu1 : u ≤ δ
    · have hc0 : cutoffRamp M δ u = 0 := max_eq_left (min_le_of_right_le
        (min_le_of_left_le (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)))
      rw [approxProfile, hc0, zero_mul]; exact sliceProfile_nonneg M r u
    · push Not at hu1
      by_cases hu2 : M - δ ≤ u
      · have hc0 : cutoffRamp M δ u = 0 := max_eq_left (min_le_of_right_le
          (min_le_of_right_le (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)))
        rw [approxProfile, hc0, zero_mul]; exact sliceProfile_nonneg M r u
      · push Not at hu2
        rw [approxProfile, max_eq_right hu1.le, sliceProfile,
          indicator_of_mem (⟨by linarith, by linarith⟩ : u ∈ Set.Icc 0 M)]
        exact mul_le_of_le_one_left (Real.rpow_nonneg (hδ.trans hu1).le r) (hcut_le u)
  · have hc1 : cutoffRamp M δ u = 1 := by
      unfold cutoffRamp
      rw [min_eq_left (le_min ((one_le_div hδ).mpr (by linarith [hu.1]))
        ((one_le_div hδ).mpr (by linarith [hu.2]))), max_eq_right zero_le_one]
    rw [approxProfile, hc1, one_mul, max_eq_right (by linarith [hu.1]), sliceProfile,
      indicator_of_mem (⟨by linarith [hu.1], by linarith [hu.2]⟩ : u ∈ Set.Icc 0 M)]

private lemma lintegral_diffProfile_rpow_le {M δ r p : ℝ} (hδ : 0 < δ) (h4δ : 4 * δ ≤ M)
    (hr : r < 0) (hp : 0 < p) (hrp : -1 < r * p) :
    ∫⁻ u : ℝ, ENNReal.ofReal ((sliceProfile M r u - approxProfile M δ r u) ^ p) ≤
      ENNReal.ofReal ((2 * δ) ^ (r * p + 1) / (r * p + 1) + 2 * δ * (M / 2) ^ (r * p)) := by
  obtain ⟨hnn, _, hle, heq⟩ := approxProfile_props hδ h4δ hr
  have hM : 0 < M := by linarith
  let dom : ℝ → ℝ := fun u ↦ (Set.Ioc 0 (2 * δ)).indicator (fun v ↦ v ^ (r * p)) u +
    (Set.Icc (M - 2 * δ) M).indicator (fun _ ↦ (M / 2) ^ (r * p)) u
  have hdom_nn : ∀ u : ℝ, 0 ≤ dom u := fun u ↦ add_nonneg
    (indicator_nonneg (fun v (hv : v ∈ Set.Ioc 0 (2 * δ)) ↦ Real.rpow_nonneg hv.1.le _) u)
    (indicator_nonneg (fun _ _ ↦ Real.rpow_nonneg (by positivity) _) u)
  have hpt : ∀ u : ℝ, (sliceProfile M r u - approxProfile M δ r u) ^ p ≤ dom u := fun u ↦ by
    dsimp only [dom]
    by_cases hm : u ∈ Set.Icc 0 M
    · rcases eq_or_lt_of_le hm.1 with h0 | hu_pos
      · have hsp0 : sliceProfile M r 0 = 0 := by
          rw [sliceProfile, indicator_of_mem (⟨le_rfl, hM.le⟩ : (0 : ℝ) ∈ Set.Icc 0 M),
            Real.zero_rpow hr.ne]
        rw [← h0, hsp0, le_antisymm ((hle 0).trans_eq hsp0) (hnn 0), sub_zero,
          Real.zero_rpow hp.ne']; exact hdom_nn 0
      · rcases lt_or_ge u (2 * δ) with hlt1 | hge1
        · have hsub_le : sliceProfile M r u - approxProfile M δ r u ≤ u ^ r := by
            have : sliceProfile M r u = u ^ r := by rw [sliceProfile, indicator_of_mem hm]
            linarith [hnn u]
          have hrp_le : (sliceProfile M r u - approxProfile M δ r u) ^ p ≤ u ^ (r * p) :=
            (Real.rpow_le_rpow (sub_nonneg.mpr (hle u)) hsub_le hp.le).trans_eq
              (Real.rpow_mul hu_pos.le r p).symm
          rw [indicator_of_mem (⟨hu_pos, hlt1.le⟩ : u ∈ Set.Ioc 0 (2 * δ))]
          have h2_nn : 0 ≤ (Set.Icc (M - 2 * δ) M).indicator
              (fun _ : ℝ ↦ (M / 2) ^ (r * p)) u :=
            indicator_nonneg (fun _ _ ↦ Real.rpow_nonneg (by positivity) _) u
          linarith
        · rcases le_or_gt u (M - 2 * δ) with hle2 | hgt2
          · rw [heq u ⟨hge1, hle2⟩, sub_self, Real.zero_rpow hp.ne']; exact hdom_nn u
          · have hsub_le : sliceProfile M r u - approxProfile M δ r u ≤ (M / 2) ^ r := by
              have : sliceProfile M r u = u ^ r := by rw [sliceProfile, indicator_of_mem hm]
              have := Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith : M / 2 ≤ u) hr.le
              linarith [hnn u]
            have hrp_le : (sliceProfile M r u - approxProfile M δ r u) ^ p ≤ (M / 2) ^ (r * p) :=
              (Real.rpow_le_rpow (sub_nonneg.mpr (hle u)) hsub_le hp.le).trans_eq
                (Real.rpow_mul (by positivity) r p).symm
            rw [indicator_of_mem (⟨hgt2.le, hm.2⟩ : u ∈ Set.Icc (M - 2 * δ) M)
              (fun _ : ℝ ↦ (M / 2) ^ (r * p))]
            have h1_nn : 0 ≤ (Set.Ioc 0 (2 * δ)).indicator (fun v : ℝ ↦ v ^ (r * p)) u :=
              indicator_nonneg (fun v (hv : v ∈ Set.Ioc 0 (2 * δ)) ↦
                Real.rpow_nonneg hv.1.le (r * p)) u
            linarith
    · have hsp0 : sliceProfile M r u = 0 := indicator_of_notMem hm _
      rw [hsp0, le_antisymm ((hle u).trans_eq hsp0) (hnn u), sub_zero, Real.zero_rpow hp.ne']
      exact hdom_nn u
  have hi1 := integrable_indicator_Ioc_rpow (by positivity : 0 ≤ 2 * δ) hrp
  have hi2 : Integrable ((Set.Icc (M - 2 * δ) M).indicator fun _ : ℝ ↦ (M / 2) ^ (r * p)) ∧
      ∫ u : ℝ, (Set.Icc (M - 2 * δ) M).indicator (fun _ ↦ (M / 2) ^ (r * p)) u =
        2 * δ * (M / 2) ^ (r * p) := by
    refine ⟨(integrable_indicator_iff measurableSet_Icc).mpr
      continuousOn_const.integrableOn_Icc, ?_⟩
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
      Real.volume_real_Icc_of_le (by linarith)]; ring
  refine (lintegral_mono fun u ↦ ENNReal.ofReal_le_ofReal (hpt u)).trans ?_
  have hdom_int : Integrable dom := hi1.1.add hi2.1
  rw [← ofReal_integral_eq_lintegral_ofReal hdom_int (Filter.Eventually.of_forall hdom_nn)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  dsimp [dom]; rw [integral_add hi1.1 hi2.1, hi1.2, hi2.2]

private lemma prod_sub_prod_nonneg_le :
    ∀ {n : ℕ} {a b : Fin (n + 1) → ℝ}, (∀ i, 0 ≤ b i) → (∀ i, b i ≤ a i) →
      0 ≤ (∏ i : Fin (n + 1), a i) - (∏ i : Fin (n + 1), b i) ∧
        (∏ i : Fin (n + 1), a i) - (∏ i : Fin (n + 1), b i) ≤
          ∑ r : Fin (n + 1), (a r - b r) * ∏ j : Fin n, a (r.succAbove j)
  | 0, a, b, _, hle => by simp [sub_nonneg.mpr (hle 0)]
  | k + 1, a, b, hb0, hle => by
    have ha0 : ∀ i, 0 ≤ a i := fun i ↦ (hb0 i).trans (hle i)
    refine ⟨sub_nonneg.mpr (finset_prod_le_prod_of_nonneg _
      (fun i _ ↦ hb0 i) (fun i _ ↦ hle i)), ?_⟩
    have hsplit : (∏ i : Fin (k + 2), a i) - (∏ i : Fin (k + 2), b i) =
        (a 0 - b 0) * (∏ i : Fin (k + 1), a i.succ) +
          b 0 * ((∏ i : Fin (k + 1), a i.succ) - (∏ i : Fin (k + 1), b i.succ)) := by
      conv_lhs => arg 1; rw [Fin.prod_univ_succ]
      conv_lhs => arg 2; rw [Fin.prod_univ_succ]
      ring
    obtain ⟨hdiff0, hstep⟩ := prod_sub_prod_nonneg_le (fun i ↦ hb0 i.succ) (fun i ↦ hle i.succ)
    have hmul : b 0 * ((∏ i : Fin (k + 1), a i.succ) - (∏ i : Fin (k + 1), b i.succ)) ≤
        ∑ i : Fin (k + 1), (a i.succ - b i.succ) * ∏ j : Fin (k + 1), a (i.succ.succAbove j) := by
      calc b 0 * ((∏ i : Fin (k + 1), a i.succ) - (∏ i : Fin (k + 1), b i.succ))
          ≤ a 0 * ∑ i : Fin (k + 1),
              (a i.succ - b i.succ) * ∏ j : Fin k, a (i.succAbove j).succ :=
            mul_le_mul (hle 0) hstep hdiff0 (ha0 0)
        _ = ∑ i : Fin (k + 1),
              (a i.succ - b i.succ) * (a 0 * ∏ j : Fin k, a (i.succAbove j).succ) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = ∑ i : Fin (k + 1),
              (a i.succ - b i.succ) * ∏ j : Fin (k + 1), a (i.succ.succAbove j) := by
            refine Finset.sum_congr rfl fun i _ ↦ congrArg ((a i.succ - b i.succ) * ·) ?_
            conv_rhs => rw [Fin.prod_univ_succ]
            simp only [Fin.succ_succAbove_zero, Fin.succ_succAbove_succ]
    rw [hsplit]; conv_rhs => rw [Fin.sum_univ_succ]
    rw [show (∏ j : Fin (k + 1), a ((0 : Fin (k + 2)).succAbove j)) =
      ∏ i : Fin (k + 1), a i.succ from Finset.prod_congr rfl fun _ _ ↦ rfl]
    exact add_le_add le_rfl hmul

private lemma singularSliceIntegrand_indicator_eq_sliceProfile {m : ℕ} (θ : ℝ)
    (lam : Fin (m + 1) → ℝ) (βtilde : ℝ) (x : Fin m → ℝ) :
    (singularSliceDomain lam βtilde).indicator (singularSliceIntegrand θ lam βtilde) x =
      sliceProfile |lam (Fin.last m)| (1 / θ - 1)
        (βtilde - ∑ i : Fin m, signCoeff (lam (Fin.last m)) * signCoeff (lam i.castSucc) * x i) *
      ∏ i : Fin m, sliceProfile |lam i.castSucc| (1 / θ - 1) (x i) := by
  have hs1 : 1 ≤ m + 1 := Nat.succ_pos m
  have heq_dom : singularSliceDomain lam βtilde =
      {β : Fin m → ℝ | (∀ i : Fin m, β i ∈ Set.Icc 0 |lam i.castSucc|) ∧
        βtilde - ∑ i : Fin m,
          signCoeff (lam (Fin.last m)) * signCoeff (lam i.castSucc) * β i ∈
          Set.Icc 0 |lam (Fin.last m)|} :=
    singularSliceDomain_of_one_le hs1 lam βtilde
  by_cases hx : x ∈ singularSliceDomain lam βtilde
  · rw [indicator_of_mem hx, singularSliceIntegrand_of_one_le hs1]
    rw [heq_dom] at hx
    change (βtilde - ∑ i : Fin m,
        signCoeff (lam (Fin.last m)) * signCoeff (lam i.castSucc) * x i) ^ (1 / θ - 1) *
        (∏ i : Fin m, x i) ^ (1 / θ - 1) = _
    rw [finset_prod_rpow_of_nonneg Finset.univ (fun i _ ↦ (hx.1 i).1)]
    dsimp only [sliceProfile]
    congr 1
    · exact (indicator_of_mem hx.2 (fun v : ℝ ↦ v ^ (1 / θ - 1))).symm
    · exact Finset.prod_congr rfl fun i _ ↦
        (indicator_of_mem (hx.1 i) (fun v : ℝ ↦ v ^ (1 / θ - 1))).symm
  · rw [indicator_of_notMem hx]
    rw [heq_dom, Set.mem_ofPred_eq, not_and_or] at hx
    rcases hx with hnot_box | hnot_last
    · push Not at hnot_box; obtain ⟨i₀, hi₀⟩ := hnot_box
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (indicator_of_notMem hi₀ _), mul_zero]
    · rw [show sliceProfile |lam (Fin.last m)| (1 / θ - 1) _ = 0 from
        indicator_of_notMem hnot_last _, zero_mul]

private lemma slice_diff_pointwise_le {n : ℕ} {θ η δ r₀ : ℝ} {lam : Fin (n + 2) → ℝ}
    (hlam : ∀ i, lam i ≠ 0) (hδ : 0 < δ) (h4δ : ∀ j, 4 * δ ≤ |lam j|)
    (hr₀_neg : r₀ < 0) (hr₀_def : r₀ = 1 / θ - 1) (hr₀_gt : η - 1 < r₀)
    (σ : Fin (n + 1) → ℝ)
    (hσ_def : σ = fun i ↦ signCoeff (lam (Fin.last (n + 1))) * signCoeff (lam i.castSucc))
    (βtilde : ℝ) (x : Fin (n + 1) → ℝ) :
    let K_prod : ℝ := (1 + |lam (Fin.last (n + 1))| ^ (r₀ - (η - 1))) *
      ∏ i : Fin (n + 1), (1 + |lam i.castSucc| ^ (r₀ - (η - 1)))
    let Δ_last : ℝ → ℝ := fun u ↦ sliceProfile |lam (Fin.last (n + 1))| r₀ u -
      approxProfile |lam (Fin.last (n + 1))| δ r₀ u
    let Δ_i : Fin (n + 1) → ℝ → ℝ := fun r u ↦
      sliceProfile |lam r.castSucc| r₀ u - approxProfile |lam r.castSucc| δ r₀ u
    let approxInt : ℝ := approxProfile |lam (Fin.last (n + 1))| δ r₀
        (βtilde - ∑ i, σ i * x i) *
      ∏ i : Fin (n + 1), approxProfile |lam i.castSucc| δ r₀ (x i)
    0 ≤ (singularSliceDomain lam βtilde).indicator
        (singularSliceIntegrand θ lam βtilde) x - approxInt ∧
      ENNReal.ofReal ((singularSliceDomain lam βtilde).indicator
          (singularSliceIntegrand θ lam βtilde) x - approxInt) ≤
        ENNReal.ofReal K_prod *
          ((∏ i : Fin (n + 1),
              ENNReal.ofReal ((Set.Ioi 0).indicator (fun u ↦ u ^ (η - 1)) (x i))) *
            ENNReal.ofReal (Δ_last (βtilde - ∑ i : Fin (n + 1), σ i * x i)) +
          ∑ r : Fin (n + 1), ENNReal.ofReal (Δ_i r (x r)) *
            (∏ j : Fin n, ENNReal.ofReal
              ((Set.Ioi 0).indicator (fun u ↦ u ^ (η - 1)) (x (r.succAbove j)))) *
            ENNReal.ofReal (|βtilde - ∑ i : Fin (n + 1), σ i * x i| ^ (η - 1))) := by
  subst hr₀_def hσ_def
  intro K_prod Δ_last Δ_i approxInt
  set r₀ := 1 / θ - 1
  set M_L := |lam (Fin.last (n + 1))|
  set u_L : ℝ := βtilde - ∑ i : Fin (n + 1),
    signCoeff (lam (Fin.last (n + 1))) * signCoeff (lam i.castSucc) * x i
  set sp : Fin (n + 1) → ℝ := fun i ↦ sliceProfile |lam i.castSucc| r₀ (x i)
  set ap : Fin (n + 1) → ℝ := fun i ↦ approxProfile |lam i.castSucc| δ r₀ (x i)
  set spL : ℝ := sliceProfile M_L r₀ u_L
  set apL : ℝ := approxProfile M_L δ r₀ u_L
  set ioi : Fin (n + 1) → ℝ := fun i ↦ (Set.Ioi 0).indicator (fun u ↦ u ^ (η - 1)) (x i)
  set cL : ℝ := 1 + M_L ^ (r₀ - (η - 1))
  set ci : Fin (n + 1) → ℝ := fun i ↦ 1 + |lam (Fin.castSucc i)| ^ (r₀ - (η - 1))
  have hpL := approxProfile_props hδ (h4δ (Fin.last (n + 1))) hr₀_neg
  have hpi : ∀ i : Fin (n + 1), _ := fun i ↦ approxProfile_props hδ (h4δ i.castSucc) hr₀_neg
  have hpr_diff := prod_sub_prod_nonneg_le (a := sp) (b := ap)
    (fun i ↦ (hpi i).1 _) (fun i ↦ (hpi i).2.2.1 _)
  have hnn : 0 ≤ (singularSliceDomain lam βtilde).indicator
      (singularSliceIntegrand θ lam βtilde) x - approxInt := by
    rw [singularSliceIntegrand_indicator_eq_sliceProfile θ lam βtilde x]
    exact sub_nonneg.mpr (mul_le_mul (hpL.2.2.1 _) (finset_prod_le_prod_of_nonneg _
      (fun i _ ↦ (hpi i).1 _) (fun i _ ↦ (hpi i).2.2.1 _))
      (Finset.prod_nonneg fun i _ ↦ (hpi i).1 _) (sliceProfile_nonneg _ _ _))
  refine ⟨hnn, ?_⟩
  have hioi_nn : ∀ i, 0 ≤ ioi i := fun _ ↦
    indicator_nonneg (fun v (hv : v ∈ Set.Ioi 0) ↦ Real.rpow_nonneg (mem_Ioi.mp hv).le _) _
  have hdom_i : ∀ i, sp i ≤ ci i * ioi i := fun i ↦
    (sliceProfile_le_rpow_Ioi (abs_pos.mpr (hlam _)) hr₀_gt hr₀_neg _).trans
      (mul_le_mul_of_nonneg_right (by dsimp [ci]; linarith) (hioi_nn i))
  have hdom_L : spL ≤ cL * |u_L| ^ (η - 1) := by
    refine (sliceProfile_le_rpow_Ioi (abs_pos.mpr (hlam _)) hr₀_gt hr₀_neg _).trans
      (mul_le_mul (by dsimp [cL]; linarith) ?_ (indicator_nonneg (fun v (hv : v ∈ Set.Ioi 0) ↦
        Real.rpow_nonneg (mem_Ioi.mp hv).le _) _) (by positivity))
    by_cases hpos : 0 < u_L
    · rw [indicator_of_mem (mem_Ioi.mpr hpos), abs_of_pos hpos]
    · rw [indicator_of_notMem (fun hm ↦ hpos (mem_Ioi.mp hm))]
      exact Real.rpow_nonneg (abs_nonneg u_L) _
  have hΔl_nn : 0 ≤ Δ_last u_L := sub_nonneg.mpr (hpL.2.2.1 u_L)
  have hΔr_nn : ∀ r, 0 ≤ Δ_i r (x r) := fun r ↦ sub_nonneg.mpr ((hpi r).2.2.1 _)
  have hreal1 : (singularSliceDomain lam βtilde).indicator
      (singularSliceIntegrand θ lam βtilde) x - approxInt ≤
      Δ_last u_L * (∏ i, sp i) + spL * ∑ r, Δ_i r (x r) * ∏ j, sp (r.succAbove j) := by
    rw [singularSliceIntegrand_indicator_eq_sliceProfile θ lam βtilde x]
    change spL * (∏ i, sp i) - apL * (∏ i, ap i) ≤ _
    rw [show spL * (∏ i, sp i) - apL * (∏ i, ap i) =
      (spL - apL) * (∏ i, sp i) + apL * ((∏ i, sp i) - (∏ i, ap i)) by ring]
    exact add_le_add le_rfl (mul_le_mul (hpL.2.2.1 u_L) hpr_diff.2 hpr_diff.1
      (sliceProfile_nonneg _ _ _))
  have hpr_ci : ∏ i, sp i ≤ (∏ i, ci i) * ∏ i, ioi i := by
    rw [← Finset.prod_mul_distrib]
    exact finset_prod_le_prod_of_nonneg _ (fun _ _ ↦ sliceProfile_nonneg _ _ _)
      (fun i _ ↦ hdom_i i)
  have hpr_ci_le : ∏ i, ci i ≤ K_prod :=
    le_mul_of_one_le_left (Finset.prod_nonneg fun _ _ ↦ by positivity)
      (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _))
  have hterm1 : Δ_last u_L * (∏ i, sp i) ≤ K_prod * ((∏ i, ioi i) * Δ_last u_L) := by
    calc Δ_last u_L * (∏ i, sp i) ≤ Δ_last u_L * (K_prod * ∏ i, ioi i) :=
          mul_le_mul_of_nonneg_left (hpr_ci.trans (mul_le_mul_of_nonneg_right hpr_ci_le
            (Finset.prod_nonneg fun i _ ↦ hioi_nn i))) hΔl_nn
      _ = K_prod * ((∏ i, ioi i) * Δ_last u_L) := by ring
  have hterm2 : spL * (∑ r, Δ_i r (x r) * ∏ j, sp (r.succAbove j)) ≤
      K_prod * ∑ r, Δ_i r (x r) * (∏ j, ioi (r.succAbove j)) * |u_L| ^ (η - 1) := by
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_le_sum fun r _ ↦ ?_
    have hpr_r : ∏ j, sp (r.succAbove j) ≤
        (∏ j, ci (r.succAbove j)) * ∏ j, ioi (r.succAbove j) := by
      rw [← Finset.prod_mul_distrib]
      exact finset_prod_le_prod_of_nonneg _ (fun _ _ ↦ sliceProfile_nonneg _ _ _)
        (fun j _ ↦ hdom_i (r.succAbove j))
    have hconst_le : cL * ∏ j, ci (r.succAbove j) ≤ K_prod := by
      dsimp [K_prod]; change cL * ∏ j, ci (r.succAbove j) ≤ cL * ∏ i, ci i
      rw [Fin.prod_univ_succAbove ci r]
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (Finset.prod_nonneg fun _ _ ↦
        by positivity) (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _)))
        (by positivity)
    have hm1 := mul_le_mul hdom_L (mul_le_mul_of_nonneg_left hpr_r (hΔr_nn r))
      (mul_nonneg (hΔr_nn r) (Finset.prod_nonneg fun _ _ ↦ sliceProfile_nonneg _ _ _))
      (by positivity)
    calc spL * _ ≤ (cL * ∏ j, ci (r.succAbove j)) *
          (Δ_i r (x r) * (∏ j, ioi (r.succAbove j)) * |u_L| ^ (η - 1)) := by linarith [hm1]
      _ ≤ K_prod * _ := mul_le_mul_of_nonneg_right hconst_le
          (mul_nonneg (mul_nonneg (hΔr_nn r) (Finset.prod_nonneg fun j _ ↦ hioi_nn _))
            (by positivity))
  have hcomb := (hreal1.trans (add_le_add hterm1 hterm2)).trans_eq (mul_add _ _ _).symm
  refine (ENNReal.ofReal_le_ofReal hcomb).trans_eq ?_
  have hsum_nn : 0 ≤ ∑ r, Δ_i r (x r) * (∏ j, ioi (r.succAbove j)) * |u_L| ^ (η - 1) :=
    Finset.sum_nonneg fun r _ ↦
      mul_nonneg (mul_nonneg (hΔr_nn r) (Finset.prod_nonneg fun _ _ ↦ hioi_nn _)) (by positivity)
  have hK_nn : 0 ≤ K_prod := mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ ↦ by positivity)
  rw [ENNReal.ofReal_mul hK_nn,
    ENNReal.ofReal_add (mul_nonneg (Finset.prod_nonneg fun i _ ↦ hioi_nn i) hΔl_nn) hsum_nn,
    ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ ↦ hioi_nn i),
    ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ hioi_nn i),
    ENNReal.ofReal_sum_of_nonneg (fun r _ ↦ mul_nonneg (mul_nonneg (hΔr_nn r)
      (Finset.prod_nonneg fun _ _ ↦ hioi_nn _)) (by positivity))]
  refine congrArg (ENNReal.ofReal K_prod * ·) (congrArg _ (Finset.sum_congr rfl fun r _ ↦ ?_))
  rw [ENNReal.ofReal_mul (mul_nonneg (hΔr_nn r) (Finset.prod_nonneg fun _ _ ↦ hioi_nn _)),
    ENNReal.ofReal_mul (hΔr_nn r), ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ hioi_nn _)]

private lemma integrable_and_continuous_singularSliceIntegral_of_lt {s : ℕ} {θ : ℝ} (hθ : 1 < θ)
    (hs : θ < (s : ℝ)) {lam : Fin s → ℝ} (hlam : ∀ i : Fin s, lam i ≠ 0) :
    (∀ βtilde : ℝ,
      IntegrableOn (singularSliceIntegrand θ lam βtilde) (singularSliceDomain lam βtilde)) ∧
      Continuous (singularSliceIntegral θ lam) := by
  have hθ0 : 0 < θ := zero_lt_one.trans hθ
  have hs2 : 2 ≤ s := by
    have : (1 : ℝ) < (s : ℝ) := hθ.trans hs
    exact_mod_cast (by exact_mod_cast this : 1 < s)
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, s = n + 2 := ⟨s - 2, by omega⟩
  have hs1 : 1 ≤ n + 2 := by omega
  set S : ℝ := ((n + 2 : ℕ) : ℝ)
  set η : ℝ := (1 / S + min (1 / θ) (1 / (S - 1))) / 2
  have hS_pos : 0 < S := by dsimp [S]; positivity
  have hS1_pos : 0 < S - 1 := by
    have : (2 : ℝ) ≤ S := by dsimp [S]; exact_mod_cast hs2
    linarith
  have hmin_gt : 1 / S < min (1 / θ) (1 / (S - 1)) :=
    lt_min (one_div_lt_one_div_of_lt hθ0 hs) (one_div_lt_one_div_of_lt hS1_pos (by linarith))
  have hη0 : 0 < η := by dsimp [η]; positivity
  have hη_lt_θ : η < 1 / θ := by
    have := min_le_left (1 / θ) (1 / (S - 1)); dsimp [η]; linarith
  have hη_lt_S1 : η < 1 / (S - 1) := by
    have := min_le_right (1 / θ) (1 / (S - 1)); dsimp [η]; linarith
  have hη_gt_S : 1 / S < η := by dsimp [η]; linarith
  have hη1 : η < 1 := hη_lt_θ.trans ((div_lt_one hθ0).mpr hθ)
  have hn_eta : ((n + 1 : ℕ) : ℝ) * η < 1 := by
    rw [show ((n + 1 : ℕ) : ℝ) = S - 1 by dsimp [S]; push_cast; ring]
    exact (lt_div_iff₀' hS1_pos).mp hη_lt_S1
  set α : ℝ := ((n + 1 : ℕ) : ℝ) * η - 1
  have hα0 : α < 0 := by dsimp [α]; linarith
  have hsum_pos : 0 < α + η := by
    have hcast : ((n + 1 : ℕ) : ℝ) + 1 = S := by dsimp [S]; push_cast; ring
    have hmul : 1 < S * η := (div_lt_iff₀' hS_pos).mp hη_gt_S
    dsimp [α]; nlinarith
  set r₀ : ℝ := 1 / θ - 1
  have hr₀_neg : r₀ < 0 := sub_neg.mpr ((div_lt_one hθ0).mpr hθ)
  have hr₀_gt : η - 1 < r₀ := by dsimp [r₀]; linarith
  let σ : Fin (n + 1) → ℝ := fun i ↦
    signCoeff (lam (Fin.last (n + 1))) * signCoeff (lam i.castSucc)
  have hσ : ∀ i, σ i = 1 ∨ σ i = -1 := fun i ↦ by
    rcases lt_or_gt_of_ne (hlam (Fin.last (n + 1))) with hl | hl <;>
      rcases lt_or_gt_of_ne (hlam i.castSucc) with hi | hi <;> simp [σ, hl, hi]
  set μ : ℝ := Finset.univ.inf' Finset.univ_nonempty fun j : Fin (n + 2) ↦ |lam j|
  have hμ_pos : 0 < μ := (Finset.lt_inf'_iff _).mpr fun j _ ↦ abs_pos.mpr (hlam j)
  have hμ_le : ∀ j : Fin (n + 2), μ ≤ |lam j| := fun j ↦ Finset.inf'_le _ (Finset.mem_univ j)
  let δseq : ℕ → ℝ := fun k ↦ μ / (4 * ((k : ℝ) + 1))
  have hδ_pos : ∀ k, 0 < δseq k := fun k ↦ div_pos hμ_pos (by positivity)
  have h4δ_le : ∀ k (j : Fin (n + 2)), 4 * δseq k ≤ |lam j| := fun k j ↦ by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    calc 4 * δseq k = μ / ((k : ℝ) + 1) := by dsimp [δseq]; field_simp
      _ ≤ μ / 1 := div_le_div_of_nonneg_left hμ_pos.le one_pos hk1
      _ ≤ |lam j| := by linarith [hμ_le j]
  let approxIntegrand : ℕ → ℝ → (Fin (n + 1) → ℝ) → ℝ := fun k βtilde x ↦
    approxProfile |lam (Fin.last (n + 1))| (δseq k) r₀ (βtilde - ∑ i, σ i * x i) *
      ∏ i : Fin (n + 1), approxProfile |lam i.castSucc| (δseq k) r₀ (x i)
  let approxSlice : ℕ → ℝ → ℝ := fun k βtilde ↦ ∫ x : Fin (n + 1) → ℝ, approxIntegrand k βtilde x
  set B_box : Set (Fin (n + 1) → ℝ) :=
    Set.pi Set.univ fun i : Fin (n + 1) ↦ Set.Icc 0 |lam i.castSucc|
  have hB_box_fin : volume B_box < ⊤ := by
    rw [MeasureTheory.volume_pi_pi]
    exact ENNReal.prod_lt_top fun i _ ↦ by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  have happrox_dom : ∀ k βtilde x,
      approxIntegrand k βtilde x ≤ B_box.indicator (fun _ ↦ ((δseq k) ^ r₀) ^ (n + 2)) x ∧
      0 ≤ approxIntegrand k βtilde x := fun k βtilde x ↦ by
    have hp_last := approxProfile_props (hδ_pos k) (h4δ_le k (Fin.last (n + 1))) hr₀_neg
    have hp_i : ∀ i : Fin (n + 1), _ := fun i ↦
      approxProfile_props (hδ_pos k) (h4δ_le k i.castSucc) hr₀_neg
    refine ⟨?_, mul_nonneg (hp_last.1 _) (Finset.prod_nonneg fun i _ ↦ (hp_i i).1 _)⟩
    by_cases hx : x ∈ B_box
    · rw [indicator_of_mem hx]
      calc approxIntegrand k βtilde x
          ≤ (δseq k) ^ r₀ * ∏ _i : Fin (n + 1), (δseq k) ^ r₀ := mul_le_mul (hp_last.2.1 _)
            (finset_prod_le_prod_of_nonneg _ (fun i _ ↦ (hp_i i).1 _) (fun i _ ↦ (hp_i i).2.1 _))
            (Finset.prod_nonneg fun i _ ↦ (hp_i i).1 _) (by positivity)
        _ = ((δseq k) ^ r₀) ^ (n + 2) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_succ']
    · rw [indicator_of_notMem hx]
      have hex : ∃ i : Fin (n + 1), x i ∉ Set.Icc 0 |lam i.castSucc| := by
        by_contra hall; push Not at hall; exact hx fun i _ ↦ hall i
      obtain ⟨i₀, hi₀⟩ := hex
      have h0 : approxProfile |lam i₀.castSucc| (δseq k) r₀ (x i₀) = 0 :=
        le_antisymm (((hp_i i₀).2.2.1 _).trans_eq (indicator_of_notMem hi₀ _)) ((hp_i i₀).1 _)
      dsimp [approxIntegrand]; rw [Finset.prod_eq_zero (Finset.mem_univ i₀) h0, mul_zero]
  have hbox_int : ∀ k, Integrable (B_box.indicator fun _ ↦ ((δseq k) ^ r₀) ^ (n + 2)) := fun k ↦
    (integrable_indicator_iff (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)).mpr
      (integrableOn_const hB_box_fin.ne)
  have happrox_cont_x : ∀ k βtilde, Continuous (approxIntegrand k βtilde) := fun k βtilde ↦
    ((continuous_approxProfile _ (hδ_pos k) r₀).comp (by fun_prop)).mul
      (continuous_finsetProd Finset.univ fun i _ ↦
        (continuous_approxProfile _ (hδ_pos k) r₀).comp (continuous_apply i))
  have happrox_cont : ∀ k, Continuous (approxSlice k) := fun k ↦
    MeasureTheory.continuous_of_dominated
      (fun βtilde ↦ (happrox_cont_x k βtilde).aestronglyMeasurable)
      (fun βtilde ↦ Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (happrox_dom k βtilde x).2]
        exact (happrox_dom k βtilde x).1) (hbox_int k)
      (Filter.Eventually.of_forall fun x ↦
        ((continuous_approxProfile _ (hδ_pos k) r₀).comp (by fun_prop)).mul continuous_const)
  have happrox_int : ∀ k βtilde, Integrable (approxIntegrand k βtilde) := fun k βtilde ↦
    (hbox_int k).mono' (happrox_cont_x k βtilde).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (happrox_dom k βtilde x).2]
        exact (happrox_dom k βtilde x).1)
  obtain ⟨C_coord, hC_coord, hpeel_coord⟩ := lintegral_pi_peel_coord_le hη0 n hn_eta
  obtain ⟨C_last, _, hpeel_last⟩ := lintegral_pi_peel_last_le hη0 hn_eta
  set K_prod : ℝ := (1 + |lam (Fin.last (n + 1))| ^ (r₀ - (η - 1))) *
    ∏ i : Fin (n + 1), (1 + |lam (Fin.castSucc i)| ^ (r₀ - (η - 1)))
  have hK_prod_pos : 0 < K_prod :=
    mul_pos (by positivity) (Finset.prod_pos fun _ _ ↦ by positivity)
  set C_all : ℝ := max C_coord C_last * K_prod
  have hC_all_pos : 0 < C_all := mul_pos (lt_max_of_lt_left hC_coord) hK_prod_pos
  set w₁ : ℝ := ((1 - η) + (1 + α)) / 2
  set w₂ : ℝ := 1 - w₁
  set γ₂ : ℝ := α / w₂
  have hw₁_pos : 0 < w₁ := by dsimp [w₁]; linarith
  have hw₂_pos : 0 < w₂ := by dsimp [w₂, w₁]; linarith
  have hγ₂_gt : -1 < γ₂ := by
    dsimp [γ₂]; rw [lt_div_iff₀ hw₂_pos]; have : w₁ < 1 + α := by dsimp [w₁]; linarith
    dsimp [w₂]; linarith
  have hr₀p : -1 < r₀ * (1 / w₁) := by
    have h1 : (η - 1) / w₁ < r₀ * (1 / w₁) := by
      rw [mul_one_div]; exact div_lt_div_of_pos_right hr₀_gt hw₁_pos
    have h2 : -1 < (η - 1) / w₁ := by
      rw [lt_div_iff₀ hw₁_pos]; have : 1 - η < w₁ := by dsimp [w₁]; linarith
      linarith
    linarith
  have hdiff_lintegral : ∀ {ξ : ℝ}, 0 < ξ → ∃ N : ℕ, ∀ k ≥ N, ∀ βtilde : ℝ,
      ∫⁻ x : Fin (n + 1) → ℝ,
        ENNReal.ofReal ((singularSliceDomain lam βtilde).indicator
          (singularSliceIntegrand θ lam βtilde) x - approxIntegrand k βtilde x) ≤
        ENNReal.ofReal (ξ / 2) := by
    intro ξ hξ
    set ξ_part : ℝ := ξ / (2 * S * C_all)
    have hξ_part_pos : 0 < ξ_part := by dsimp [ξ_part]; positivity
    set M_max : ℝ := ∑ j : Fin (n + 2), |lam j|
    have hM_le_max : ∀ j : Fin (n + 2), |lam j| ≤ M_max := fun j ↦
      Finset.single_le_sum (fun m _ ↦ abs_nonneg (lam m)) (Finset.mem_univ j)
    set K_tail : ℝ := (2 / (γ₂ + 1) + 1) * M_max ^ (γ₂ + 1)
    have hK_tail_pos : 0 < K_tail := by
      have hM_pos : 0 < M_max :=
        Finset.sum_pos (fun j _ ↦ abs_pos.mpr (hlam j)) Finset.univ_nonempty
      have : 0 < γ₂ + 1 := by linarith
      dsimp [K_tail]; positivity
    set ε : ℝ := (ξ_part / (2 * w₂ * K_tail)) ^ w₂
    have hε_pos : 0 < ε := by dsimp [ε]; positivity
    have hε_term : w₂ * ε ^ (1 / w₂) * K_tail = ξ_part / 2 := by
      dsimp [ε]
      rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hw₂_pos.ne', Real.rpow_one]
      field_simp [hw₂_pos.ne', hK_tail_pos.ne']
    have h2δ : Tendsto (fun k : ℕ ↦ 2 * δseq k) atTop (𝓝 0) := by
      have h1 := (tendsto_const_nhds (x := μ / 2)).mul tendsto_one_div_add_atTop_nhds_zero_nat
      rw [mul_zero] at h1
      exact h1.congr fun k ↦ by dsimp [δseq]; field_simp; norm_num
    have hexp_pos : 0 < r₀ * (1 / w₁) + 1 := by linarith
    have hrpow_tend : Tendsto (fun k : ℕ ↦ (2 * δseq k) ^ (r₀ * (1 / w₁) + 1)) atTop (𝓝 0) := by
      have h0 := (Real.continuousAt_rpow_const 0 (r₀ * (1 / w₁) + 1)
        (Or.inr hexp_pos.le)).tendsto.comp h2δ
      rwa [Real.zero_rpow hexp_pos.ne'] at h0
    have htend0 : Tendsto (fun k : ℕ ↦
        w₁ * ε ^ (-1 / w₁) *
          ((2 * δseq k) ^ (r₀ * (1 / w₁) + 1) / (r₀ * (1 / w₁) + 1) +
            2 * δseq k * (μ / 2) ^ (r₀ * (1 / w₁)))) atTop (𝓝 0) := by
      have hs1 := hrpow_tend.div_const (r₀ * (1 / w₁) + 1)
      have hs2 := h2δ.mul_const ((μ / 2) ^ (r₀ * (1 / w₁)))
      rw [zero_div] at hs1; rw [zero_mul] at hs2
      simpa using (hs1.add hs2).const_mul (w₁ * ε ^ (-1 / w₁))
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((tendsto_order.mp htend0).2 (ξ_part / 2) (half_pos hξ_part_pos))
    refine ⟨N, fun k hk βtilde ↦ ?_⟩
    have h1d_bound : ∀ (j : Fin (n + 2)) {σ₀ : ℝ}, (σ₀ = 1 ∨ σ₀ = -1) →
        ∫⁻ u : ℝ, ENNReal.ofReal
            (sliceProfile |lam j| r₀ u - approxProfile |lam j| (δseq k) r₀ u) *
          ENNReal.ofReal (|βtilde - σ₀ * u| ^ α) ≤ ENNReal.ofReal ξ_part := by
      intro j σ₀ hσ₀
      set Mⱼ : ℝ := |lam j|
      have hMⱼ : 0 < Mⱼ := abs_pos.mpr (hlam j)
      have hp_j := approxProfile_props (hδ_pos k) (h4δ_le k j) hr₀_neg
      have hy := lintegral_weighted_young_le hη1 hα0 hsum_pos hMⱼ hε_pos
        ((measurable_sliceProfile Mⱼ r₀).sub
          (continuous_approxProfile Mⱼ (hδ_pos k) r₀).measurable)
        (fun u ↦ sub_nonneg.mpr (hp_j.2.2.1 u)) (fun u hu ↦ by
          have hsp0 : sliceProfile Mⱼ r₀ u = 0 := indicator_of_notMem hu _
          change sliceProfile Mⱼ r₀ u - approxProfile Mⱼ (δseq k) r₀ u = 0
          rw [hsp0, le_antisymm ((hp_j.2.2.1 u).trans_eq hsp0) (hp_j.1 u), sub_zero]) hσ₀ βtilde
      dsimp only at hy
      have hdiff_int := lintegral_diffProfile_rpow_le (hδ_pos k) (h4δ_le k j) hr₀_neg
        (one_div_pos.mpr hw₁_pos) hr₀p
      have hμ_le_j : (Mⱼ / 2) ^ (r₀ * (1 / w₁)) ≤ (μ / 2) ^ (r₀ * (1 / w₁)) :=
        Real.rpow_le_rpow_of_nonpos (half_pos hμ_pos) (by linarith [hμ_le j])
          (mul_neg_of_neg_of_pos hr₀_neg (one_div_pos.mpr hw₁_pos)).le
      have hMⱼ_le : Mⱼ ^ (γ₂ + 1) ≤ M_max ^ (γ₂ + 1) :=
        Real.rpow_le_rpow hMⱼ.le (hM_le_max j) (by linarith)
      have hc2_nn : 0 ≤ 2 / (γ₂ + 1) + 1 := by
        have hpos : 0 < γ₂ + 1 := by linarith
        positivity
      refine hy.trans ?_
      calc _ ≤ ENNReal.ofReal (w₁ * ε ^ (-1 / w₁)) *
              ENNReal.ofReal ((2 * δseq k) ^ (r₀ * (1 / w₁) + 1) / (r₀ * (1 / w₁) + 1) +
                2 * δseq k * (μ / 2) ^ (r₀ * (1 / w₁))) +
              ENNReal.ofReal (w₂ * ε ^ (1 / w₂) * K_tail) := by
            gcongr
            · exact hdiff_int.trans (ENNReal.ofReal_le_ofReal (by gcongr))
            · exact mul_le_mul_of_nonneg_left hMⱼ_le hc2_nn
        _ ≤ ENNReal.ofReal (ξ_part / 2) + ENNReal.ofReal (ξ_part / 2) := by
            rw [← ENNReal.ofReal_mul (by positivity), hε_term]
            exact add_le_add (ENNReal.ofReal_le_ofReal (hN k hk).le) le_rfl
        _ = ENNReal.ofReal ξ_part := by
            rw [← ENNReal.ofReal_add (half_pos hξ_part_pos).le (half_pos hξ_part_pos).le,
              add_halves]
    let Δ_last : ℝ → ℝ := fun u ↦ sliceProfile |lam (Fin.last (n + 1))| r₀ u -
      approxProfile |lam (Fin.last (n + 1))| (δseq k) r₀ u
    let Δ_i : Fin (n + 1) → ℝ → ℝ := fun r u ↦
      sliceProfile |lam r.castSucc| r₀ u - approxProfile |lam r.castSucc| (δseq k) r₀ u
    have hm_last : Measurable fun x : Fin (n + 1) → ℝ ↦
        (∏ i : Fin (n + 1), ENNReal.ofReal ((Set.Ioi 0).indicator (fun u ↦ u ^ (η - 1)) (x i))) *
        ENNReal.ofReal (Δ_last (βtilde - ∑ i : Fin (n + 1), σ i * x i)) :=
      Measurable.mul (Finset.measurable_prod _ fun i _ ↦ ENNReal.measurable_ofReal.comp
        ((Measurable.indicator (by fun_prop) measurableSet_Ioi).comp (measurable_pi_apply i)))
        (ENNReal.measurable_ofReal.comp (((measurable_sliceProfile _ _).sub
          (continuous_approxProfile _ (hδ_pos k) r₀).measurable).comp (by fun_prop)))
    have hm_r : ∀ r : Fin (n + 1), Measurable fun x : Fin (n + 1) → ℝ ↦
        ENNReal.ofReal (Δ_i r (x r)) * (∏ j : Fin n, ENNReal.ofReal
          ((Set.Ioi 0).indicator (fun u ↦ u ^ (η - 1)) (x (r.succAbove j)))) *
        ENNReal.ofReal (|βtilde - ∑ i : Fin (n + 1), σ i * x i| ^ (η - 1)) := fun r ↦
      Measurable.mul (Measurable.mul
        (ENNReal.measurable_ofReal.comp (((measurable_sliceProfile _ _).sub
          (continuous_approxProfile _ (hδ_pos k) r₀).measurable).comp (measurable_pi_apply r)))
        (Finset.measurable_prod _ fun j _ ↦ ENNReal.measurable_ofReal.comp
          ((Measurable.indicator (by fun_prop) measurableSet_Ioi).comp
            (measurable_pi_apply (r.succAbove j)))))
        (ENNReal.measurable_ofReal.comp (by fun_prop))
    refine (lintegral_mono fun x ↦ (slice_diff_pointwise_le hlam (hδ_pos k) (h4δ_le k) hr₀_neg
      rfl hr₀_gt σ rfl βtilde x).2).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_add_left hm_last, lintegral_finsetSum _ fun r _ ↦ hm_r r]
    have hb_last : ∫⁻ x : Fin (n + 1) → ℝ,
        (∏ i : Fin (n + 1), ENNReal.ofReal ((Set.Ioi 0).indicator (fun u ↦ u ^ (η - 1)) (x i))) *
        ENNReal.ofReal (Δ_last (βtilde - ∑ i : Fin (n + 1), σ i * x i)) ≤
        ENNReal.ofReal (max C_coord C_last * ξ_part) := by
      refine (hpeel_last σ hσ (h := Δ_last) ((measurable_sliceProfile _ _).sub
        (continuous_approxProfile _ (hδ_pos k) r₀).measurable) βtilde).trans ?_
      calc ENNReal.ofReal C_last * _
          ≤ ENNReal.ofReal (max C_coord C_last) * ENNReal.ofReal ξ_part := by
            gcongr; exacts [le_max_right _ _,
              by simpa only [α, Δ_last, one_mul] using h1d_bound (Fin.last (n + 1)) (Or.inl rfl)]
        _ = ENNReal.ofReal (max C_coord C_last * ξ_part) :=
            (ENNReal.ofReal_mul (hC_coord.le.trans (le_max_left _ _))).symm
    have hb_r : ∀ r : Fin (n + 1), ∫⁻ x : Fin (n + 1) → ℝ,
        ENNReal.ofReal (Δ_i r (x r)) * (∏ j : Fin n, ENNReal.ofReal
          ((Set.Ioi 0).indicator (fun u ↦ u ^ (η - 1)) (x (r.succAbove j)))) *
        ENNReal.ofReal (|βtilde - ∑ i : Fin (n + 1), σ i * x i| ^ (η - 1)) ≤
        ENNReal.ofReal (max C_coord C_last * ξ_part) := fun r ↦ by
      refine (hpeel_coord σ hσ r (h := Δ_i r) ((measurable_sliceProfile _ _).sub
        (continuous_approxProfile _ (hδ_pos k) r₀).measurable) βtilde).trans ?_
      calc ENNReal.ofReal C_coord * _
          ≤ ENNReal.ofReal (max C_coord C_last) * ENNReal.ofReal ξ_part := by
            gcongr; exacts [le_max_left _ _, h1d_bound r.castSucc (hσ r)]
        _ = ENNReal.ofReal (max C_coord C_last * ξ_part) :=
            (ENNReal.ofReal_mul (hC_coord.le.trans (le_max_left _ _))).symm
    calc ENNReal.ofReal K_prod * _
        ≤ ENNReal.ofReal K_prod *
            (ENNReal.ofReal (max C_coord C_last * ξ_part) +
              ∑ _r : Fin (n + 1), ENNReal.ofReal (max C_coord C_last * ξ_part)) := by
          gcongr with r; exact hb_r r
      _ = ENNReal.ofReal (ξ / 2) := by
          have hmax_pos : 0 < max C_coord C_last := lt_max_of_lt_left hC_coord
          have hS_eq : (1 : ℝ) + ((n + 1 : ℕ) : ℝ) = S := by dsimp [S]; push_cast; ring
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul hK_prod_pos.le]
          congr 1
          calc K_prod * (max C_coord C_last * ξ_part +
                ((n + 1 : ℕ) : ℝ) * (max C_coord C_last * ξ_part))
              = (1 + ((n + 1 : ℕ) : ℝ)) * (K_prod * max C_coord C_last) * ξ_part := by ring
            _ = S * C_all * (ξ / (2 * S * C_all)) := by rw [hS_eq]; dsimp [C_all, ξ_part]; ring
            _ = ξ / 2 := by field_simp [hS_pos.ne', hC_all_pos.ne']
  have hdiff_nn : ∀ k βtilde (x : Fin (n + 1) → ℝ),
      0 ≤ (singularSliceDomain lam βtilde).indicator
        (singularSliceIntegrand θ lam βtilde) x - approxIntegrand k βtilde x := fun k βtilde x ↦
    (slice_diff_pointwise_le hlam (hδ_pos k) (h4δ_le k) hr₀_neg rfl hr₀_gt σ rfl βtilde x).1
  have hmeas_ind : ∀ βtilde : ℝ, AEStronglyMeasurable
      ((singularSliceDomain lam βtilde).indicator (singularSliceIntegrand θ lam βtilde)) :=
    fun βtilde ↦ by
      refine Measurable.aestronglyMeasurable (Measurable.indicator ?_
        (measurableSet_singularSliceDomain hs1 lam βtilde))
      rw [funext (singularSliceIntegrand_of_one_le hs1 θ lam βtilde)]
      exact Measurable.mul ((by fun_prop : Measurable _).pow_const _)
        ((Finset.measurable_prod _ fun i _ ↦ measurable_pi_apply i).pow_const _)
  have hint_all : ∀ βtilde : ℝ,
      IntegrableOn (singularSliceIntegrand θ lam βtilde) (singularSliceDomain lam βtilde) := by
    intro βtilde
    obtain ⟨N, hN⟩ := hdiff_lintegral one_pos
    have hfin : ∫⁻ x : Fin (n + 1) → ℝ, ‖(singularSliceDomain lam βtilde).indicator
        (singularSliceIntegrand θ lam βtilde) x - approxIntegrand N βtilde x‖ₑ < ⊤ :=
      (lintegral_congr fun x ↦ Real.eNorm_eq_ofReal (hdiff_nn N βtilde x)).trans_lt
        ((hN N le_rfl βtilde).trans_lt ENNReal.ofReal_lt_top)
    have hdiff_int : Integrable (fun x ↦ (singularSliceDomain lam βtilde).indicator
        (singularSliceIntegrand θ lam βtilde) x - approxIntegrand N βtilde x) :=
      ⟨(hmeas_ind βtilde).sub (happrox_cont_x N βtilde).aestronglyMeasurable,
        hasFiniteIntegral_iff_eNorm.mpr hfin⟩
    exact (integrable_indicator_iff (measurableSet_singularSliceDomain hs1 lam βtilde)).mp
      ((hdiff_int.add (happrox_int N βtilde)).congr
        (Filter.Eventually.of_forall fun x ↦ sub_add_cancel _ _))
  refine ⟨hint_all, ?_⟩
  have hunif : TendstoUniformly approxSlice (singularSliceIntegral θ lam) atTop := by
    rw [Metric.tendstoUniformly_iff]; intro ξ hξ
    obtain ⟨N, hN⟩ := hdiff_lintegral hξ
    filter_upwards [eventually_ge_atTop N] with k hk βtilde
    have hfull_int : Integrable
        (((singularSliceDomain lam βtilde).indicator (singularSliceIntegrand θ lam βtilde)) :
          (Fin (n + 1) → ℝ) → ℝ) :=
      (integrable_indicator_iff (measurableSet_singularSliceDomain hs1 lam βtilde)).mpr
        (hint_all βtilde)
    have hint_diff : singularSliceIntegral θ lam βtilde - approxSlice k βtilde =
        ∫ x : Fin (n + 1) → ℝ, ((singularSliceDomain lam βtilde).indicator
          (singularSliceIntegrand θ lam βtilde) x - approxIntegrand k βtilde x) := by
      rw [singularSliceIntegral_def,
        ← integral_indicator (measurableSet_singularSliceDomain hs1 lam βtilde)]
      exact (integral_sub hfull_int (happrox_int k βtilde)).symm
    have hlint : ENNReal.ofReal (∫ x : Fin (n + 1) → ℝ, ((singularSliceDomain lam βtilde).indicator
        (singularSliceIntegrand θ lam βtilde) x - approxIntegrand k βtilde x)) ≤
        ENNReal.ofReal (ξ / 2) :=
      (ofReal_integral_eq_lintegral_ofReal (hfull_int.sub (happrox_int k βtilde))
        (Filter.Eventually.of_forall (hdiff_nn k βtilde))).trans_le
        (by simpa using hN k hk βtilde)
    rw [← hint_diff] at hlint
    have hreal_le := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hlint
    have hreal_nn : 0 ≤ singularSliceIntegral θ lam βtilde - approxSlice k βtilde := by
      rw [hint_diff]; exact integral_nonneg (hdiff_nn k βtilde)
    rw [Real.dist_eq, abs_of_nonneg hreal_nn]; linarith [half_lt_self hξ]
  exact hunif.continuous (Filter.Frequently.of_forall happrox_cont)

private lemma integrableOn_singularSliceIntegrand {s : ℕ} {θ : ℝ} (hθ0 : 0 < θ)
    (hs : θ < (s : ℝ)) {lam : Fin s → ℝ} (hlam : ∀ i : Fin s, lam i ≠ 0) (βtilde : ℝ) :
    IntegrableOn (singularSliceIntegrand θ lam βtilde) (singularSliceDomain lam βtilde) := by
  rcases le_or_gt θ 1 with hθ_le1 | hθ_gt1
  · have hs1 : 1 ≤ s := by
      by_contra hlt; push Not at hlt; have hs0 : s = 0 := by omega
      subst hs0; simp at hs; linarith
    have hr_nn : 0 ≤ 1 / θ - 1 := sub_nonneg.mpr ((one_le_div hθ0).mpr hθ_le1)
    set B_box : Set (Fin (s - 1) → ℝ) :=
      Set.pi Set.univ fun i : Fin (s - 1) ↦ Set.Icc 0 |lam ⟨i.val, by omega⟩|
    have hB_fin : volume B_box < ⊤ := by
      rw [MeasureTheory.volume_pi_pi]
      exact ENNReal.prod_lt_top fun i _ ↦ by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
    set C_max : ℝ := |lam ⟨s - 1, by omega⟩| ^ (1 / θ - 1) *
      (∏ i : Fin (s - 1), |lam ⟨i.val, by omega⟩|) ^ (1 / θ - 1)
    have hdom_int : Integrable (B_box.indicator fun _ ↦ C_max) :=
      (integrable_indicator_iff (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)).mpr
        (integrableOn_const hB_fin.ne)
    have hmeas_ind : AEStronglyMeasurable
        ((singularSliceDomain lam βtilde).indicator (singularSliceIntegrand θ lam βtilde)) := by
      refine Measurable.aestronglyMeasurable (Measurable.indicator ?_
        (measurableSet_singularSliceDomain hs1 lam βtilde))
      rw [funext (singularSliceIntegrand_of_one_le hs1 θ lam βtilde)]
      exact Measurable.mul ((by fun_prop : Measurable _).pow_const _)
        ((Finset.measurable_prod _ fun i _ ↦ measurable_pi_apply i).pow_const _)
    refine (integrable_indicator_iff (measurableSet_singularSliceDomain hs1 lam βtilde)).mp ?_
    refine hdom_int.mono' hmeas_ind (Filter.Eventually.of_forall fun β ↦ ?_)
    rw [Real.norm_eq_abs]
    by_cases hβ : β ∈ singularSliceDomain lam βtilde
    · have hβ' := hβ; rw [singularSliceDomain_of_one_le hs1] at hβ'
      rw [indicator_of_mem hβ, indicator_of_mem (fun i _ ↦ hβ'.1 i),
        abs_of_nonneg (singularSliceIntegrand_nonneg_on hs1 θ lam βtilde hβ),
        singularSliceIntegrand_of_one_le hs1]
      exact mul_le_mul (Real.rpow_le_rpow hβ'.2.1 hβ'.2.2 hr_nn)
        (Real.rpow_le_rpow (Finset.prod_nonneg fun i _ ↦ (hβ'.1 i).1)
          (finset_prod_le_prod_of_nonneg _ (fun i _ ↦ (hβ'.1 i).1) (fun i _ ↦ (hβ'.1 i).2)) hr_nn)
        (Real.rpow_nonneg (Finset.prod_nonneg fun i _ ↦ (hβ'.1 i).1) _)
        (Real.rpow_nonneg (abs_nonneg _) _)
    · rw [indicator_of_notMem hβ, abs_zero]
      exact indicator_nonneg (fun _ _ ↦ by dsimp [C_max]; positivity) β
  · exact (integrable_and_continuous_singularSliceIntegral_of_lt hθ_gt1 hs hlam).1 βtilde

/-- Continuity of `singularSliceIntegral` on $\mathbb{R}$ for $\theta > 2$, $2\theta < s$, and
nonzero coefficients $\lambda_i \ne 0$. -/
theorem continuous_singularSliceIntegral {s : ℕ} {θ : ℝ} {lam : Fin s → ℝ}
    (hθ : 2 < θ) (hs : 2 * θ < (s : ℝ)) (hlam : ∀ i : Fin s, lam i ≠ 0) :
    Continuous (singularSliceIntegral θ lam) :=
  (integrable_and_continuous_singularSliceIntegral_of_lt (by linarith) (by linarith) hlam).2

/-- Integrability of `singularSliceIntegral` on $\mathbb{R}$ for $\theta > 2$, $2\theta < s$, and
nonzero coefficients $\lambda_i \ne 0$. -/
theorem integrable_singularSliceIntegral {s : ℕ} {θ : ℝ} {lam : Fin s → ℝ}
    (hθ : 2 < θ) (hs : 2 * θ < (s : ℝ)) (hlam : ∀ i : Fin s, lam i ≠ 0) :
    Integrable (singularSliceIntegral θ lam) := by
  have hs1 : 1 ≤ s := by
    have : (4 : ℝ) < (s : ℝ) := by linarith
    exact_mod_cast (by exact_mod_cast this : 4 < s).le.trans' (by decide : 1 ≤ 4)
  set R : ℝ := ∑ i : Fin s, |lam i|
  refine (continuous_singularSliceIntegral hθ hs hlam).integrable_of_hasCompactSupport
    (HasCompactSupport.intro (K := Set.Icc (-R) R) isCompact_Icc fun x hx ↦ ?_)
  exact singularSliceIntegral_eq_zero_of_abs_gt hs1 θ lam (not_le.mp fun hle ↦ hx (abs_le.mp hle))

/-- Uniform global upper bound on `singularSliceIntegral` for $\theta > 2$, $2\theta < s$, and
nonzero coefficients $\lambda_i \ne 0$. -/
theorem exists_singularSliceIntegral_le {s : ℕ} {θ : ℝ} {lam : Fin s → ℝ}
    (hθ : 2 < θ) (hs : 2 * θ < (s : ℝ)) (hlam : ∀ i : Fin s, lam i ≠ 0) :
    ∃ M₀ : ℝ, 0 < M₀ ∧ ∀ βtilde : ℝ, singularSliceIntegral θ lam βtilde ≤ M₀ := by
  have hs1 : 1 ≤ s := by
    have : (4 : ℝ) < (s : ℝ) := by linarith
    exact_mod_cast (by exact_mod_cast this : 4 < s).le.trans' (by decide : 1 ≤ 4)
  set R : ℝ := ∑ i : Fin s, |lam i|
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (-R) R) (continuous_singularSliceIntegral hθ hs hlam).continuousOn
  refine ⟨max 1 M, lt_max_of_lt_left one_pos, fun βtilde ↦ ?_⟩
  by_cases hmem : βtilde ∈ Set.Icc (-R) R
  · have hle := hM βtilde hmem
    rw [Real.norm_eq_abs, abs_of_nonneg (singularSliceIntegral_nonneg hs1 θ lam βtilde)] at hle
    exact hle.trans (le_max_right 1 M)
  · rw [singularSliceIntegral_eq_zero_of_abs_gt hs1 θ lam
      (not_le.mp fun hle ↦ hmem (abs_le.mp hle))]
    exact (lt_max_of_lt_left one_pos).le

end Papers.arxiv_2107_14536
