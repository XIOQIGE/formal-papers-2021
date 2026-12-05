module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangtao Li, "A continuous version of
   multiple zeta functions and multiple zeta values", arXiv:2111.15062 (v2),
   https://arxiv.org/abs/2111.15062, DOI: https://doi.org/10.5802/crmath.440. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.RingTheory.Algebraic.Basic
public import Papers.arxiv_2111_15062.DepthExamples
public import Papers.arxiv_2111_15062.PolylogValues
public import Papers.arxiv_2111_15062.ShuffleAlgebra

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.RingTheory.RootsOfUnity.Complex
import PaperLib.NumberTheory.Transcendental.ElementaryValues

/-!
# Polylogarithm Evaluations, Period Representations, and Cyclotomic MZVs

Formalizes Section 4 (Theorem `\label{szag}`, the explicit polylogarithmic evaluation of
$\zeta^{\mathcal{C}}(1, 1, 2)$ in `main.tex:733`, and Remark 4.3 on period representations and
transcendence of $\log 2, \log 3 \in \mathcal{Z}^{\mathcal{C}}$) and Section 5.2 (cyclotomic
multiple zeta values of level $N$, $\log N$ as a level-$N$ cyclotomic MZV for $N \ge 2$, and
common elements $\log 2, \log 3$) of `main.tex` (v2, lines
663–817), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2111_15062.iterLogPoly`, `Papers.arxiv_2111_15062.integral_cube_iterLogPoly`,
  `Papers.arxiv_2111_15062.contMZVReal_ones_two_eq_iterLogPoly`,
  `Papers.arxiv_2111_15062.iterLogPoly_add_eq_sum_goncharovIntegral`,
  `Papers.arxiv_2111_15062.contMZVReal_ones_two_mem_ratPolylogSubalgebra`,
  `Papers.arxiv_2111_15062.contMZVList_replicate_one_two_mem_ratPolylogSubalgebra`,
  `Papers.arxiv_2111_15062.contMZVReal_one_one_two_eq`,
  `Papers.arxiv_2111_15062.contMZVReal_one_one_two_eq_polylog`:
  iterated log-integral representation of $\zeta^{\mathcal{C}}(1, \dots, 1, 2)$, Goncharov
  expansion, Theorem `\label{szag}`, and the explicit evaluation of $\zeta^{\mathcal{C}}(1, 1, 2)$.
- `Papers.arxiv_2111_15062.contMZVReal_eq_unitCube_inv_integral`,
  `Papers.arxiv_2111_15062.exists_mvPolynomial_div_eq_unitCube_integrand`,
  `Papers.arxiv_2111_15062.depthSpace_le_contMZVSpace`,
  `Papers.arxiv_2111_15062.log_two_mem_contMZVSpace`,
  `Papers.arxiv_2111_15062.log_three_mem_contMZVSpace`,
  `Papers.arxiv_2111_15062.transcendental_rat_log_two`,
  `Papers.arxiv_2111_15062.transcendental_rat_log_three`:
  unit-cube rational period representation (Remark 4.3) and transcendence of $\log 2, \log 3$.
- `Papers.arxiv_2111_15062.cyclotomicMZV`, `Papers.arxiv_2111_15062.cyclotomicMZVSpace`,
  `Papers.arxiv_2111_15062.cyclotomicMZVSubalgebra`,
  `Papers.arxiv_2111_15062.cyclotomicMZVSpace_mono_dvd`,
  `Papers.arxiv_2111_15062.log_nat_eq_neg_sum_cyclotomicMZV`,
  `Papers.arxiv_2111_15062.log_nat_mem_cyclotomicMZVSpace`,
  `Papers.arxiv_2111_15062.log_two_mem_contMZVSpace_and_cyclotomicMZVSpace`,
  `Papers.arxiv_2111_15062.log_three_mem_contMZVSpace_and_cyclotomicMZVSpace`:
  cyclotomic MZVs of level $N$, $\log N$ representation, and common elements $\log 2, \log 3$.

## Source correspondence

- Section 4, Theorem `\label{szag}` (`v2`, `lines 691–775`) and `line 733`:
  `iterLogPoly`, `integral_cube_iterLogPoly`, `contMZVReal_ones_two_eq_iterLogPoly`,
  `iterLogPoly_add_eq_sum_goncharovIntegral`,
  `contMZVList_replicate_one_two_mem_ratPolylogSubalgebra`,
  `contMZVReal_one_one_two_eq`, `contMZVReal_one_one_two_eq_polylog`.
- Section 4, Remark 4.3 (`v2`, `lines 777–790`):
  `contMZVReal_eq_unitCube_inv_integral`, `exists_mvPolynomial_div_eq_unitCube_integrand`,
  `depthSpace_le_contMZVSpace`, `log_two_mem_contMZVSpace`, `log_three_mem_contMZVSpace`,
  `transcendental_rat_log_two`, `transcendental_rat_log_three`.
- Section 5.2 (`v2`, `lines 801–817`):
  `cyclotomicMZV`, `cyclotomicMZVSpace`, `cyclotomicMZVSubalgebra`,
  `cyclotomicMZVSpace_mono_dvd`, `log_nat_eq_neg_sum_cyclotomicMZV`,
  `log_nat_mem_cyclotomicMZVSpace`, `log_two_mem_contMZVSpace_and_cyclotomicMZVSpace`,
  `log_three_mem_contMZVSpace_and_cyclotomicMZVSpace`.

## Formalization Notes

- In `main.tex` (v2, `line 733`), $\zeta(1, 1, 2)$ omits the superscript $\mathcal{C}$ (classical
  $\zeta(1, 1, 2)$ diverges, whereas $\zeta^{\mathcal{C}}(1, 1, 2)$ has the displayed value).
- In `main.tex` (v2, `lines 738–761`), $\zeta(1, 1, 1, 2)$ likewise omits the superscript
  $\mathcal{C}$; `line 739` drops the inner sum $\sum_{1 \le n_1 < n}$ from equation `(1)`
  (`line 728`) and replaces $(2 + y)^{-(n_1 + 1)}$ with $(2 + y)^{-(n + 1)}$, propagating into
  `lines 740, 742, 758, 760`; `line 757` writes $n_1(n_1 + n_2)^2$ in the denominator; and
  `line 759` abbreviates two-variable $\mathrm{Li}_{1, 2}(1, -1)$ and $\mathrm{Li}_{1, 2}(1, -1/2)$
  with single arguments.
- In Remark 4.3 (`main.tex` v2, `line 780`), $i = 1, \dots, x_r$ is a display typo for
  $i = 1, \dots, r$.
- In Section 5.2 (`main.tex` v2, `line 812`), $x^n - 1$ is a display typo for $x^N - 1$.
-/

public section

namespace Papers.arxiv_2111_15062

open Filter MeasureTheory Set Topology

/-! ### 1. Iterated Log-Integral, Theorem `\label{szag}`, and $\zeta^{\mathcal{C}}(1, 1, 2)$ -/

section IteratedLogPoly

/-- Iterated logarithmic integral sequence used in the proof of Theorem `\label{szag}`:
$I_0(x) = 1$, $I_{k+1}(x) = \int_0^x \frac{I_k(t + 1)}{t + 1}\,dt$. -/
@[expose] noncomputable def iterLogPoly : ℕ → ℝ → ℝ
  | 0, _ => 1
  | k + 1, x => ∫ t in (0 : ℝ)..x, iterLogPoly k (t + 1) / (t + 1)

@[simp, grind =]
theorem iterLogPoly_zero (x : ℝ) : iterLogPoly 0 x = 1 := rfl

theorem iterLogPoly_succ (k : ℕ) (x : ℝ) :
    iterLogPoly (k + 1) x = ∫ t in (0 : ℝ)..x, iterLogPoly k (t + 1) / (t + 1) := rfl

@[simp]
theorem iterLogPoly_at_zero (k : ℕ) : iterLogPoly (k + 1) 0 = 0 := by
  simp [iterLogPoly_succ]

/-- For $-1 < x$, `iterLogPoly 1 x = Real.log (1 + x)`. -/
theorem iterLogPoly_one {x : ℝ} (hx : -1 < x) : iterLogPoly 1 x = Real.log (1 + x) := by
  rw [iterLogPoly_succ]
  simp_rw [iterLogPoly_zero]
  have hpos : ∀ t ∈ Set.uIcc (0 : ℝ) x, 0 < 1 + t := fun t ht ↦ by
    rcases le_total 0 x with hx0 | hx0
    · rw [Set.uIcc_of_le hx0] at ht; linarith [ht.1]
    · rw [Set.uIcc_of_ge hx0] at ht; linarith [ht.1]
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 / (t + 1)) t := fun t ht ↦ by
    have hne : 1 + t ≠ 0 := (hpos t ht).ne'
    have h1 := ((hasDerivAt_id' t).const_add (1 : ℝ)).log hne
    convert h1 using 1
    rw [add_comm]
  have hadd : ContinuousOn (fun t : ℝ ↦ t + 1) (Set.uIcc 0 x) := by fun_prop
  have hint : IntervalIntegrable (fun t : ℝ ↦ 1 / (t + 1)) volume 0 x :=
    ((continuousOn_const.div hadd fun t ht ↦ by linarith [hpos t ht]).intervalIntegrable)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  simp

private lemma continuousOn_intervalIntegral_zero_Ioi_neg_one {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ioi (-1 : ℝ))) :
    ContinuousOn (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, f t) (Set.Ioi (-1 : ℝ)) := fun x₀ hx₀ ↦ by
  have hconv : Convex ℝ (Set.Ioi (-1 : ℝ)) := convex_Ioi (-1 : ℝ)
  have h0 : (0 : ℝ) ∈ Set.Ioi (-1 : ℝ) := by norm_num
  let c₁ : ℝ := min 0 ((-1 + x₀) / 2)
  let c₂ : ℝ := max 0 (x₀ + 1)
  have hc₁ : c₁ ∈ Set.Ioi (-1 : ℝ) := lt_min h0 (by linarith [mem_Ioi.mp hx₀])
  have hc₂ : c₂ ∈ Set.Ioi (-1 : ℝ) := lt_max_of_lt_left h0
  have hc₁₂ : c₁ ≤ c₂ := (min_le_left _ _).trans (le_max_left _ _)
  have hsub : Set.uIcc c₁ c₂ ⊆ Set.Ioi (-1 : ℝ) := by
    rw [Set.uIcc_of_le hc₁₂]; exact hconv.ordConnected.out hc₁ hc₂
  have hint : IntervalIntegrable f volume c₁ c₂ := (hf.mono hsub).intervalIntegrable
  have hprim := intervalIntegral.continuousOn_primitive_interval' hint
    (by rw [Set.uIcc_of_le hc₁₂]; exact ⟨min_le_left _ _, le_max_left _ _⟩)
  have hx₀_int : x₀ ∈ Set.Ioo c₁ c₂ := by
    refine ⟨(min_le_right _ _).trans_lt ?_, lt_of_lt_of_le (by linarith) (le_max_right _ _)⟩
    linarith [mem_Ioi.mp hx₀]
  have hx₀_uIcc : x₀ ∈ Set.uIcc c₁ c₂ := by
    rw [Set.uIcc_of_le hc₁₂]; exact ⟨hx₀_int.1.le, hx₀_int.2.le⟩
  have hnhds : Set.uIcc c₁ c₂ ∈ 𝓝[Set.Ioi (-1 : ℝ)] x₀ := by
    rw [Set.uIcc_of_le hc₁₂]
    exact nhdsWithin_le_nhds (Icc_mem_nhds hx₀_int.1 hx₀_int.2)
  exact (hprim x₀ hx₀_uIcc).mono_of_mem_nhdsWithin hnhds

/-- Continuity of `iterLogPoly k` on `(-1, +∞)`. -/
theorem continuousOn_iterLogPoly (k : ℕ) : ContinuousOn (iterLogPoly k) (Set.Ioi (-1 : ℝ)) := by
  induction k with
  | zero =>
    change ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioi (-1 : ℝ))
    exact continuousOn_const
  | succ k ih =>
    have hadd : ContinuousOn (fun t : ℝ ↦ t + 1) (Set.Ioi (-1 : ℝ)) := by fun_prop
    have hshift :
        ContinuousOn (fun t : ℝ ↦ iterLogPoly k (t + 1) / (t + 1)) (Set.Ioi (-1 : ℝ)) := by
      refine ContinuousOn.div ?_ hadd fun t ht ↦ ?_
      · exact ih.comp hadd fun t ht ↦ by
          change (-1 : ℝ) < t + 1; linarith [mem_Ioi.mp ht]
      · linarith [mem_Ioi.mp ht]
    rw [show iterLogPoly (k + 1) = fun x : ℝ ↦ ∫ t in (0 : ℝ)..x,
        iterLogPoly k (t + 1) / (t + 1) from funext (iterLogPoly_succ k)]
    exact continuousOn_intervalIntegral_zero_Ioi_neg_one hshift

private lemma intervalIntegrable_iterLogPoly_shift (k : ℕ) {a b : ℝ}
    (ha : -1 < a) (hb : -1 < b) :
    IntervalIntegrable (fun t : ℝ ↦ iterLogPoly k (t + 1) / (t + 1)) volume a b := by
  have hadd : ContinuousOn (fun t : ℝ ↦ t + 1) (Set.Ioi (-1 : ℝ)) := by fun_prop
  have hcont : ContinuousOn (fun t : ℝ ↦ iterLogPoly k (t + 1) / (t + 1)) (Set.Ioi (-1 : ℝ)) := by
    refine ContinuousOn.div ?_ hadd fun t ht ↦ ?_
    · exact (continuousOn_iterLogPoly k).comp hadd fun t ht ↦ by
        change (-1 : ℝ) < t + 1; linarith [mem_Ioi.mp ht]
    · linarith [mem_Ioi.mp ht]
  exact (hcont.mono ((convex_Ioi (-1 : ℝ)).ordConnected.uIcc_subset ha hb)).intervalIntegrable

private lemma prod_Iic_castSucc_eq {m : ℕ} (y : Fin (m + 1) → ℝ) (j : Fin m) :
    ∏ i ∈ Finset.Iic j.castSucc, y i =
      ∏ i ∈ Finset.Iic j, y i.castSucc := by
  have hIic : Finset.Iic j.castSucc = (Finset.Iic j).map Fin.castSuccEmb := by
    ext i
    simp only [Finset.mem_Iic, Finset.mem_map, Fin.castSuccEmb_apply]
    constructor
    · intro hi
      obtain ⟨k, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last i
      · exact ⟨k, Fin.castSucc_le_castSucc_iff.mp hi, rfl⟩
      · have := Fin.le_def.mp hi; simp at this; omega
    · rintro ⟨k, hk, rfl⟩; exact Fin.castSucc_le_castSucc_iff.mpr hk
  rw [hIic, Finset.prod_map]; rfl

/-- Unit-cube integral representation of `iterLogPoly (m + 1) x` for `x ≥ 0`:
$I_{m+1}(x) = \int_{[0, 1]^{m+1}}
\frac{x}{1 + y_0 + \dots + y_0 \cdots y_{m-1} + x y_0 \cdots y_m}\,dy$. -/
theorem integral_cube_iterLogPoly (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    iterLogPoly (m + 1) x =
      ∫ y in Set.univ.pi (fun _ : Fin (m + 1) ↦ Set.Icc (0 : ℝ) 1),
        x / (1 + (∑ j : Fin m, ∏ i ∈ Finset.Iic j.castSucc, y i) +
          x * ∏ i : Fin (m + 1), y i) := by
  induction m generalizing x with
  | zero =>
    rw [iterLogPoly_one (by linarith)]
    let em := MeasurableEquiv.piUnique (fun _ : Fin 1 ↦ ℝ)
    have hmp := (volume_preserving_piUnique (fun _ : Fin 1 ↦ ℝ)).symm
    have hpre : em.symm ⁻¹' (Set.univ.pi fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1) =
      Set.Icc (0 : ℝ) 1 := by
      ext u; simp only [mem_preimage, mem_univ_pi, mem_Icc, em]
      exact ⟨fun h ↦ h 0, fun h _ ↦ h⟩
    rw [← hmp.setIntegral_preimage_emb em.symm.measurableEmbedding _ _, hpre]
    have hfun : (fun u : ℝ ↦ x / (1 + (∑ j : Fin 0, ∏ i ∈ Finset.Iic j.castSucc, em.symm u i) +
        x * ∏ i : Fin 1, em.symm u i)) = fun u : ℝ ↦ x / (1 + x * u) := funext fun u ↦ by
      simp [em]
    rw [hfun, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one]
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · simp
    · have hd : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun b : ℝ ↦ Real.log (1 + x * b)) (x / (1 + x * u)) u := fun u hu ↦ by
        rw [Set.uIcc_of_le zero_le_one] at hu
        have hpos : 0 < 1 + x * u := by nlinarith [hu.1, hx_pos]
        have hlin : HasDerivAt (fun b : ℝ ↦ 1 + x * b) x u := by
          simpa using ((hasDerivAt_id' u).const_mul x).const_add (1 : ℝ)
        convert (hlin.log hpos.ne').congr_deriv _ using 1
        rw [mul_comm, div_eq_mul_inv]
      have hint : IntervalIntegrable (fun u : ℝ ↦ x / (1 + x * u)) volume 0 1 := by
        refine (continuousOn_const.div (by fun_prop) fun u hu ↦ ?_).intervalIntegrable
        rw [Set.uIcc_of_le zero_le_one] at hu; nlinarith [hu.1, hx_pos]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]; simp
  | succ m ih =>
    have hsub : iterLogPoly (m + 2) x =
        x * ∫ b in (0 : ℝ)..1, iterLogPoly (m + 1) (x * b + 1) / (x * b + 1) := by
      rw [iterLogPoly_succ]
      rcases eq_or_lt_of_le hx with rfl | hx_pos
      · simp
      · rw [intervalIntegral.integral_comp_mul_left
          (fun t : ℝ ↦ iterLogPoly (m + 1) (t + 1) / (t + 1)) hx_pos.ne']
        simp only [mul_zero, mul_one, smul_eq_mul]
        field_simp [hx_pos.ne']
    rw [hsub]
    let Qm : Set (Fin (m + 1) → ℝ) := Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1
    have hQm_comp : IsCompact Qm := isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hinner : ∀ b ∈ Set.Icc (0 : ℝ) 1,
        iterLogPoly (m + 1) (x * b + 1) / (x * b + 1) =
          ∫ y' in Qm, (1 + (∑ j : Fin (m + 1), ∏ i ∈ Finset.Iic j, y' i) +
            x * b * ∏ i : Fin (m + 1), y' i)⁻¹ := fun b hb ↦ by
      have hxb : 0 ≤ x * b + 1 := by nlinarith [hb.1, hx]
      have hxb_pos : 0 < x * b + 1 := by nlinarith [hb.1, hx]
      rw [ih hxb, ← integral_div]
      refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)
        fun y' _ ↦ ?_
      have hsum_split : (∑ j : Fin m, ∏ i ∈ Finset.Iic j.castSucc, y' i) +
          ∏ i : Fin (m + 1), y' i = ∑ j : Fin (m + 1), ∏ i ∈ Finset.Iic j, y' i := by
        rw [Fin.sum_univ_castSucc]; congr 1
        rw [show Finset.Iic (Fin.last m) = Finset.univ from by ext i; simp [Fin.le_last]]
      have hden : 1 + (∑ j : Fin m, ∏ i ∈ Finset.Iic j.castSucc, y' i) +
          (x * b + 1) * ∏ i : Fin (m + 1), y' i =
          1 + (∑ j : Fin (m + 1), ∏ i ∈ Finset.Iic j, y' i) +
            x * b * ∏ i : Fin (m + 1), y' i := by
        calc 1 + (∑ j : Fin m, ∏ i ∈ Finset.Iic j.castSucc, y' i) +
              (x * b + 1) * ∏ i : Fin (m + 1), y' i
            = 1 + ((∑ j : Fin m, ∏ i ∈ Finset.Iic j.castSucc, y' i) +
                ∏ i : Fin (m + 1), y' i) + x * b * ∏ i : Fin (m + 1), y' i := by ring
          _ = 1 + (∑ j : Fin (m + 1), ∏ i ∈ Finset.Iic j, y' i) +
                x * b * ∏ i : Fin (m + 1), y' i := by rw [hsum_split]
      rw [hden]
      field_simp [hxb_pos.ne']
    have houter_eq : (∫ b in (0 : ℝ)..1, iterLogPoly (m + 1) (x * b + 1) / (x * b + 1)) =
        ∫ b in Set.Icc (0 : ℝ) 1,
          ∫ y' in Qm, (1 + (∑ j : Fin (m + 1), ∏ i ∈ Finset.Iic j, y' i) +
            x * b * ∏ i : Fin (m + 1), y' i)⁻¹ := by
      rw [intervalIntegral.integral_of_le zero_le_one, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      exact setIntegral_congr_fun measurableSet_Icc hinner
    rw [houter_eq]
    let g : ℝ × (Fin (m + 1) → ℝ) → ℝ := fun q ↦
      (1 + (∑ j : Fin (m + 1), ∏ i ∈ Finset.Iic j, q.2 i) +
        x * q.1 * ∏ i : Fin (m + 1), q.2 i)⁻¹
    have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1 ×ˢ Qm) := by
      refine ContinuousOn.inv₀ ?_ fun q hq ↦ ?_
      · fun_prop
      · have hq1 : 0 ≤ q.1 := hq.1.1
        have hq2 : ∀ i, 0 ≤ q.2 i := fun i ↦ (hq.2 i trivial).1
        have hs1 : 0 ≤ ∑ j : Fin (m + 1), ∏ i ∈ Finset.Iic j, q.2 i :=
          Finset.sum_nonneg fun j _ ↦ Finset.prod_nonneg fun i _ ↦ hq2 i
        have hs2 : 0 ≤ x * q.1 * ∏ i : Fin (m + 1), q.2 i :=
          mul_nonneg (mul_nonneg hx hq1) (Finset.prod_nonneg fun i _ ↦ hq2 i)
        linarith
    have hg_int : IntegrableOn g (Set.Icc (0 : ℝ) 1 ×ˢ Qm) (volume.prod volume) :=
      hg_cont.integrableOn_compact (isCompact_Icc.prod hQm_comp)
    rw [← MeasureTheory.setIntegral_prod g hg_int, ← Measure.volume_eq_prod]
    let em := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) ↦ ℝ) (Fin.last (m + 1))
    have hmp :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 2) ↦ ℝ) (Fin.last (m + 1))).symm
    have hpre : em.symm ⁻¹' (Set.univ.pi fun _ : Fin (m + 2) ↦ Set.Icc (0 : ℝ) 1) =
        Set.Icc (0 : ℝ) 1 ×ˢ Qm := by
      ext ⟨b, y'⟩
      simp only [mem_preimage, mem_univ_pi, mem_prod, Qm]
      constructor
      · intro h
        refine ⟨by simpa [em] using h (Fin.last (m + 1)), fun i ↦ ?_⟩
        simpa [em, Fin.succAbove_last] using h i.castSucc
      · rintro ⟨hb, hy'⟩ i
        obtain ⟨j, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last i
        · simpa [em, Fin.succAbove_last] using hy' j
        · simpa [em] using hb
    rw [← integral_const_mul, ← hmp.setIntegral_preimage_emb em.symm.measurableEmbedding _ _, hpre]
    refine setIntegral_congr_fun (measurableSet_Icc.prod (MeasurableSet.univ_pi fun _ ↦
      measurableSet_Icc)) fun q _ ↦ ?_
    have hsum_eq : (∑ j : Fin (m + 1), ∏ i ∈ Finset.Iic j.castSucc, em.symm q i) =
        ∑ j : Fin (m + 1), ∏ i ∈ Finset.Iic j, q.2 i :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [prod_Iic_castSucc_eq]
        exact Finset.prod_congr rfl fun i _ ↦ by simp [em]
    have hprod_eq : (∏ i : Fin (m + 2), em.symm q i) = q.1 * ∏ i : Fin (m + 1), q.2 i := by
      rw [Fin.prod_univ_castSucc, mul_comm]
      congr 1
      · simp [em]
      · exact Finset.prod_congr rfl fun i _ ↦ by simp [em]
    rw [hsum_eq, hprod_eq, div_eq_mul_inv]
    simp only [g]
    ring

/-- Bridge between $\zeta^{\mathcal{C}}(1, \dots, 1, 2)$ and `iterLogPoly r 1` (`main.tex` v2,
lines 696–703): for `1 ≤ r`, `contMZVReal (unitTwoIndex (r + 1)) = iterLogPoly r 1`. -/
theorem contMZVReal_ones_two_eq_iterLogPoly {r : ℕ} (hr : 1 ≤ r) :
    contMZVReal (unitTwoIndex (r + 1)) = iterLogPoly r 1 := by
  cases r with
  | zero => omega
  | succ m =>
    have hcube : contMZVReal (unitTwoIndex (m + 2)) =
        ∫ y in Set.univ.pi (fun _ : Fin (m + 1) ↦ Set.Icc (0 : ℝ) 1),
          (1 + ∑ j : Fin (m + 1), ∏ i ∈ Finset.Iic j, y i)⁻¹ :=
      contMZVReal_ones_two_eq_cube_integral (by omega)
    rw [hcube, integral_cube_iterLogPoly m zero_le_one]
    refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun y _ ↦ ?_
    have hsum : (∑ j : Fin m, ∏ i ∈ Finset.Iic j.castSucc, y i) + 1 * ∏ i : Fin (m + 1), y i =
        ∑ j : Fin (m + 1), ∏ i ∈ Finset.Iic j, y i := by
      rw [one_mul, Fin.sum_univ_castSucc]; congr 1
      rw [show Finset.Iic (Fin.last m) = Finset.univ from by ext i; simp [Fin.le_last]]
    rw [one_div, add_assoc, hsum]

private lemma intervalIntegral_add_split_shift (k a : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    iterLogPoly (k + 1) (a + x) = iterLogPoly (k + 1) a +
      ∫ u in (0 : ℝ)..x, iterLogPoly k ((a + 1 : ℕ) + u) / (u - (-(a + 1 : ℕ) : ℝ)) := by
  rw [iterLogPoly_succ, iterLogPoly_succ]
  have ha_gt : (-1 : ℝ) < a := by linarith [Nat.cast_nonneg (α := ℝ) a]
  have hax_gt : (-1 : ℝ) < a + x := by linarith [Nat.cast_nonneg (α := ℝ) a]
  have h0_gt : (-1 : ℝ) < 0 := by norm_num
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_iterLogPoly_shift k h0_gt ha_gt)
    (intervalIntegrable_iterLogPoly_shift k ha_gt hax_gt)
  rw [← h1]
  congr 1
  rw [show (a : ℝ) = 0 + (a : ℝ) by ring, show 0 + (a : ℝ) + x = x + (a : ℝ) by ring,
    ← intervalIntegral.integral_comp_add_right
      (fun t : ℝ ↦ iterLogPoly k (t + 1) / (t + 1)) (a : ℝ)]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  push_cast; ring_nf

private lemma goncharovIntegral_intervalIntegrable_zero {as : List ℕ} (hpos : ∀ b ∈ as, 1 ≤ b)
    (a : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    IntervalIntegrable (fun u : ℝ ↦
      MultipleZeta.goncharovIntegral (as.map fun b : ℕ ↦ -(b : ℝ)) u /
        (u - (-(a + 1 : ℕ) : ℝ))) volume 0 x := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) x := ⟨le_rfl, hx⟩
  have havoid : ∀ r ∈ as.map (fun b : ℕ ↦ -(b : ℝ)), r ∉ Set.Icc (0 : ℝ) x := by
    intro r hr hrI
    rcases List.mem_map.mp hr with ⟨b, hb, rfl⟩
    have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hpos b hb
    linarith [hrI.1]
  have hcont := MultipleZeta.continuousOn_goncharovIntegral h0 (convex_Icc 0 x) havoid
  have hquot : ContinuousOn (fun u : ℝ ↦
      MultipleZeta.goncharovIntegral (as.map fun b : ℕ ↦ -(b : ℝ)) u /
        (u - (-(a + 1 : ℕ) : ℝ))) (Set.Icc (0 : ℝ) x) :=
    hcont.div (by fun_prop) fun u hu ↦ by
      have ha1 : (1 : ℝ) ≤ ((a + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos a
      linarith [hu.1]
  exact (hquot.mono (by rw [Set.uIcc_of_le hx])).intervalIntegrable

private lemma list_map_sum_div {α : Type*} (l : List α) (f : α → ℝ) (c : ℝ) :
    (l.map f).sum / c = (l.map fun a ↦ f a / c).sum := by
  induction l with
  | nil => simp
  | cons a rest ih => simp only [List.map_cons, List.sum_cons, add_div, ih]

private lemma intervalIntegrable_list_map_sum {α : Type*} (l : List α) (f : α → ℝ → ℝ)
    {c d : ℝ} (hf : ∀ a ∈ l, IntervalIntegrable (f a) volume c d) :
    IntervalIntegrable (fun u ↦ (l.map (fun a ↦ f a u)).sum) volume c d := by
  induction l with
  | nil => simp [intervalIntegrable_const]
  | cons b bs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hf b List.mem_cons_self).add (ih fun x hx ↦ hf x (List.mem_cons_of_mem b hx))

private lemma intervalIntegral_list_map_sum {α : Type*} (l : List α) (f : α → ℝ → ℝ)
    {c d : ℝ} (hf : ∀ a ∈ l, IntervalIntegrable (f a) volume c d) :
    (∫ u in c..d, (l.map (fun a ↦ f a u)).sum) = (l.map (fun a ↦ ∫ u in c..d, f a u)).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha : IntervalIntegrable (f a) volume c d := hf a List.mem_cons_self
    have hrest_int : ∀ b ∈ rest, IntervalIntegrable (f b) volume c d :=
      fun b hb ↦ hf b (List.mem_cons_of_mem a hb)
    rw [intervalIntegral.integral_add ha (intervalIntegrable_list_map_sum rest f hrest_int),
      ih hrest_int]

private lemma iterLogPoly_succ_step (k a : ℕ)
    (hmem : iterLogPoly (k + 1) a ∈ ratPolylogSubalgebra)
    (ih : ∃ terms : List (ℝ × List ℕ),
      (∀ p ∈ terms, p.1 ∈ ratPolylogSubalgebra ∧ p.2.Pairwise (· < ·) ∧
        (∀ b ∈ p.2, a + 1 < b) ∧ (∀ b ∈ p.2, 1 ≤ b)) ∧
      ∀ u : ℝ, 0 ≤ u → iterLogPoly k ((a + 1 : ℕ) + u) =
        (terms.map fun p ↦ p.1 * MultipleZeta.goncharovIntegral
          (p.2.map fun b : ℕ ↦ -(b : ℝ)) u).sum) :
    ∃ terms : List (ℝ × List ℕ),
      (∀ p ∈ terms, p.1 ∈ ratPolylogSubalgebra ∧ p.2.Pairwise (· < ·) ∧
        (∀ b ∈ p.2, a < b) ∧ (∀ b ∈ p.2, 1 ≤ b)) ∧
      ∀ x : ℝ, 0 ≤ x → iterLogPoly (k + 1) (a + x) =
        (terms.map fun p ↦ p.1 * MultipleZeta.goncharovIntegral
          (p.2.map fun b : ℕ ↦ -(b : ℝ)) x).sum := by
  rcases ih with ⟨terms', hp', heval'⟩
  refine ⟨(iterLogPoly (k + 1) a, []) :: terms'.map (fun p ↦ (p.1, (a + 1) :: p.2)), ?_, ?_⟩
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp_tail
    · refine ⟨hmem, List.Pairwise.nil, ?_, ?_⟩ <;> (intro _ h; simp at h)
    · rcases List.mem_map.mp hp_tail with ⟨q, hq, rfl⟩
      obtain ⟨hq1, hq2, hq3, hq4⟩ := hp' q hq
      refine ⟨hq1, List.pairwise_cons.mpr ⟨hq3, hq2⟩, fun b hb ↦ ?_, fun b hb ↦ ?_⟩
      · rcases List.mem_cons.mp hb with rfl | hb'
        · omega
        · exact lt_trans (Nat.lt_succ_self a) (hq3 b hb')
      · rcases List.mem_cons.mp hb with rfl | hb'
        · omega
        · exact hq4 b hb'
  · intro x hx
    rw [intervalIntegral_add_split_shift k a hx]
    have hcongr : ∫ u in (0 : ℝ)..x,
          iterLogPoly k ((a + 1 : ℕ) + u) / (u - (-(a + 1 : ℕ) : ℝ)) =
        ∫ u in (0 : ℝ)..x, (terms'.map fun p ↦ p.1 *
          (MultipleZeta.goncharovIntegral (p.2.map fun b : ℕ ↦ -(b : ℝ)) u /
            (u - (-(a + 1 : ℕ) : ℝ)))).sum := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le hx] at hu
      rw [heval' u hu.1, list_map_sum_div]
      congr 1; refine List.map_congr_left fun p _ ↦ ?_; ring
    have hint : ∀ p ∈ terms', IntervalIntegrable (fun u : ℝ ↦ p.1 *
        (MultipleZeta.goncharovIntegral (p.2.map fun b : ℕ ↦ -(b : ℝ)) u /
          (u - (-(a + 1 : ℕ) : ℝ)))) volume 0 x := fun p hp ↦
      (goncharovIntegral_intervalIntegrable_zero (hp' p hp).2.2.2 a hx).const_mul p.1
    rw [hcongr, intervalIntegral_list_map_sum terms' _ hint]
    simp only [List.map_cons, List.map_nil, MultipleZeta.goncharovIntegral_nil, mul_one,
      List.sum_cons, List.map_map, Function.comp_def]
    congr 1
    rw [show (terms'.map fun a_1 ↦ ∫ u in (0 : ℝ)..x,
          a_1.1 * (MultipleZeta.goncharovIntegral (a_1.2.map fun b : ℕ ↦ -(b : ℝ)) u /
            (u - (-(a + 1 : ℕ) : ℝ)))).sum =
        (terms'.map fun x_1 ↦ x_1.1 *
          MultipleZeta.goncharovIntegral (-(a + 1 : ℕ) :: x_1.2.map fun b : ℕ ↦ -(b : ℝ)) x).sum
      from congrArg List.sum (List.map_congr_left fun p _ ↦ by
        rw [intervalIntegral.integral_const_mul, ← MultipleZeta.goncharovIntegral_cons])]

/-- Explicit Goncharov-integral expansion of `iterLogPoly k (a + x)` and rational-polylogarithm
membership of `iterLogPoly k a` (`main.tex` v2, proof of Theorem `\label{szag}`). -/
theorem iterLogPoly_add_eq_sum_goncharovIntegral (k a : ℕ) :
    iterLogPoly k (a : ℝ) ∈ ratPolylogSubalgebra ∧
      ∃ terms : List (ℝ × List ℕ),
        (∀ p ∈ terms, p.1 ∈ ratPolylogSubalgebra ∧ p.2.Pairwise (· < ·) ∧
          (∀ b ∈ p.2, a < b) ∧ (∀ b ∈ p.2, 1 ≤ b)) ∧
        ∀ x : ℝ, 0 ≤ x → iterLogPoly k (a + x) =
          (terms.map fun p ↦ p.1 * MultipleZeta.goncharovIntegral
            (p.2.map fun b : ℕ ↦ -(b : ℝ)) x).sum := by
  induction k generalizing a with
  | zero =>
    refine ⟨ratPolylogSubalgebra.one_mem, [(1, [])], fun p hp ↦ ?_, fun x _ ↦ ?_⟩
    · rcases List.mem_singleton.mp hp with rfl
      refine ⟨ratPolylogSubalgebra.one_mem, List.Pairwise.nil, ?_, ?_⟩ <;> (intro _ h; simp at h)
    · simp
  | succ k ih_k =>
    induction a with
    | zero =>
      have hmem0 : iterLogPoly (k + 1) ((0 : ℕ) : ℝ) ∈ ratPolylogSubalgebra := by
        simp [ratPolylogSubalgebra.zero_mem]
      exact ⟨hmem0, iterLogPoly_succ_step k 0 hmem0 (ih_k 1).2⟩
    | succ a ih_a =>
      obtain ⟨_, terms, hterms, heval⟩ := ih_a
      have hmem_succ : iterLogPoly (k + 1) ((a + 1 : ℕ) : ℝ) ∈ ratPolylogSubalgebra := by
        have h1 := heval 1 zero_le_one
        rw [show (a : ℝ) + 1 = ((a + 1 : ℕ) : ℝ) by push_cast; rfl] at h1
        rw [h1]
        refine Subalgebra.list_sum_mem _ fun v hv ↦ ?_
        rcases List.mem_map.mp hv with ⟨p, hp, rfl⟩
        obtain ⟨hp1, hp2, _, hp4⟩ := hterms p hp
        exact Subalgebra.mul_mem _ hp1
          (goncharovIntegral_neg_strictMono_one_mem_ratPolylogSubalgebra hp2 hp4)
      exact ⟨hmem_succ, iterLogPoly_succ_step k (a + 1) hmem_succ (ih_k (a + 2)).2⟩

/-- For `1 ≤ r`, $\zeta^{\mathcal{C}}(1, \dots, 1, 2) \in \mathfrak{L}_{\mathbb{Q}}$
(index-function form of Theorem `\label{szag}`). -/
theorem contMZVReal_ones_two_mem_ratPolylogSubalgebra {r : ℕ} (hr : 1 ≤ r) :
    contMZVReal (unitTwoIndex (r + 1)) ∈ ratPolylogSubalgebra := by
  rw [contMZVReal_ones_two_eq_iterLogPoly hr]
  simpa using (iterLogPoly_add_eq_sum_goncharovIntegral r 1).1

private lemma contMZVReal_congr_len {r₁ r₂ : ℕ} (h : r₁ = r₂) (k₁ : Fin r₁ → ℕ)
    (k₂ : Fin r₂ → ℕ) (hk : ∀ i : Fin r₁, k₁ i = k₂ (i.cast h)) :
    contMZVReal k₁ = contMZVReal k₂ := by
  subst h
  have : k₁ = k₂ := funext hk
  rw [this]

/-- **Theorem 4.2** (`\label{szag}`, `main.tex` v2 lines 691–694): for $r \ge 1$,
$\zeta^{\mathcal{C}}(1, \dots, 1, 2) \in \mathfrak{L}_{\mathbb{Q}}$. -/
theorem contMZVList_replicate_one_two_mem_ratPolylogSubalgebra {r : ℕ} (hr : 1 ≤ r) :
    contMZVList (List.replicate r 1 ++ [2]) ∈ ratPolylogSubalgebra := by
  rw [contMZVList_def]
  have hlen : (List.replicate r 1 ++ [2]).length = r + 1 := by simp
  have heq : contMZVReal (fun j : Fin (List.replicate r 1 ++ [2]).length ↦
        (List.replicate r 1 ++ [2])[j]) =
      contMZVReal (unitTwoIndex (r + 1)) := by
    refine contMZVReal_congr_len hlen _ _ fun i ↦ ?_
    simp only [Fin.getElem_fin, unitTwoIndex_apply, Fin.val_cast]
    by_cases hi : i.1 = r
    · simp [hi]
    · have hlt : i.1 < r := by have := i.isLt; omega
      rw [ite_eq_right_iff.mpr (by omega), List.getElem_append_left (by simp [hlt]),
        List.getElem_replicate]
  rw [heq]
  exact contMZVReal_ones_two_mem_ratPolylogSubalgebra hr

private lemma integral_inv_add_one_pow_succ (n : ℕ) :
    ∫ t in (0 : ℝ)..1, (t + 1)⁻¹ ^ (n + 2) =
      (n + 1 : ℝ)⁻¹ * (1 - (2 : ℝ)⁻¹ ^ (n + 1)) := by
  let F : ℝ → ℝ := fun t ↦ -((n + 1 : ℝ)⁻¹ * (t + 1)⁻¹ ^ (n + 1))
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F ((t + 1)⁻¹ ^ (n + 2)) t := fun t ht ↦ by
    rw [Set.uIcc_of_le zero_le_one] at ht
    have ht1 : 0 < t + 1 := by linarith [ht.1]
    have hinv : HasDerivAt (fun s : ℝ ↦ (s + 1)⁻¹) (-((t + 1) ^ 2)⁻¹) t := by
      have h0 := ((hasDerivAt_id' t).add_const (1 : ℝ)).inv ht1.ne'
      convert h0 using 1; ring
    have hpow := hinv.pow (n + 1)
    convert (hpow.const_mul ((n + 1 : ℝ)⁻¹)).neg using 1
    have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
    simp only [Nat.add_sub_cancel]
    push_cast
    rw [inv_pow, inv_pow]
    field_simp [hn1, ht1.ne']
    ring
  have hint : IntervalIntegrable (fun t : ℝ ↦ (t + 1)⁻¹ ^ (n + 2)) volume 0 1 := by
    refine (ContinuousOn.pow (ContinuousOn.inv₀ (by fun_prop) fun t ht ↦ ?_) _).intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one] at ht; linarith [ht.1]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  dsimp only [F]
  norm_num
  ring

private lemma geom_alt_series_remainder (N : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    |Real.log (1 + u) - ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n / (n + 1 : ℝ) * u ^ (n + 1)| ≤
      (N + 1 : ℝ)⁻¹ := by
  have hlog_int : Real.log (1 + u) = ∫ s in (0 : ℝ)..u, (1 + s)⁻¹ := by
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) u, HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) ((1 + s)⁻¹) s :=
      fun s hs ↦ by
        rw [Set.uIcc_of_le hu0] at hs
        have hs1 : 0 < 1 + s := by linarith [hs.1]
        simpa using ((hasDerivAt_id' s).const_add (1 : ℝ)).log hs1.ne'
    have hint : IntervalIntegrable (fun s : ℝ ↦ (1 + s)⁻¹) volume 0 u :=
      (ContinuousOn.inv₀ (by fun_prop) fun s hs ↦ by
        rw [Set.uIcc_of_le hu0] at hs; linarith [hs.1]).intervalIntegrable
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]; simp
  have hpow_int : ∀ n : ℕ, (-1 : ℝ) ^ n / (n + 1 : ℝ) * u ^ (n + 1) =
      ∫ s in (0 : ℝ)..u, (-1 : ℝ) ^ n * s ^ n := fun n ↦ by
    rw [intervalIntegral.integral_const_mul, integral_pow]; norm_num; ring
  have hsum_int : (∑ n ∈ Finset.range N, (-1 : ℝ) ^ n / (n + 1 : ℝ) * u ^ (n + 1)) =
      ∫ s in (0 : ℝ)..u, ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * s ^ n := by
    simp_rw [hpow_int]
    rw [intervalIntegral.integral_finsetSum]
    intro n _
    exact (continuous_const.mul (continuous_pow n)).intervalIntegrable 0 u
  have hdiff_fun : ∀ s ∈ Set.Icc (0 : ℝ) u,
      (1 + s)⁻¹ - ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * s ^ n = (-1 : ℝ) ^ N * s ^ N / (1 + s) :=
    fun s hs ↦ by
      have hs1 : (1 + s : ℝ) ≠ 0 := by linarith [hs.1]
      have hgeom : (∑ n ∈ Finset.range N, (-s) ^ n) * (1 + s) = 1 - (-s) ^ N := by
        linear_combination -geom_sum_mul (-s) N
      have hsum_eq : ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * s ^ n =
          ∑ n ∈ Finset.range N, (-s) ^ n :=
        Finset.sum_congr rfl fun n _ ↦ by rw [← mul_pow]; ring_nf
      have hdiv : ∑ n ∈ Finset.range N, (-s) ^ n = (1 - (-s) ^ N) / (1 + s) :=
        eq_div_of_mul_eq hs1 hgeom
      rw [hsum_eq, hdiv, show (-s) ^ N = (-1 : ℝ) ^ N * s ^ N by rw [← mul_pow]; ring_nf]
      field_simp [hs1]; ring
  have hint1 : IntervalIntegrable (fun s : ℝ ↦ (1 + s)⁻¹) volume 0 u :=
    (ContinuousOn.inv₀ (by fun_prop) fun s hs ↦ by
      rw [Set.uIcc_of_le hu0] at hs; linarith [hs.1]).intervalIntegrable
  have hint2 : IntervalIntegrable (fun s : ℝ ↦ ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * s ^ n)
      volume 0 u :=
    (Continuous.intervalIntegrable (by fun_prop) 0 u)
  rw [hlog_int, hsum_int, ← intervalIntegral.integral_sub hint1 hint2]
  have hcongr : ∫ s in (0 : ℝ)..u, ((1 + s)⁻¹ - ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * s ^ n) =
      ∫ s in (0 : ℝ)..u, (-1 : ℝ) ^ N * s ^ N / (1 + s) :=
    intervalIntegral.integral_congr fun s hs ↦ hdiff_fun s (by rwa [Set.uIcc_of_le hu0] at hs)
  rw [hcongr]
  calc |∫ s in (0 : ℝ)..u, (-1 : ℝ) ^ N * s ^ N / (1 + s)|
      = ‖∫ s in (0 : ℝ)..u, (-1 : ℝ) ^ N * s ^ N / (1 + s)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ s in (0 : ℝ)..u, s ^ N := by
        refine intervalIntegral.norm_integral_le_of_norm_le hu0 (Filter.Eventually.of_forall
          fun s hs ↦ ?_) ((continuous_pow N).intervalIntegrable 0 u)
        have hs1 : 1 ≤ 1 + s := by linarith [hs.1]
        rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (pow_nonneg hs.1.le N), abs_of_pos (by linarith)]
        exact div_le_self (pow_nonneg hs.1.le N) hs1
    _ = u ^ (N + 1) / (N + 1 : ℝ) := by rw [integral_pow]; simp
    _ ≤ 1 ^ (N + 1) / (N + 1 : ℝ) := by gcongr
    _ = (N + 1 : ℝ)⁻¹ := by rw [one_pow, one_div]

/-- Explicit series evaluation of $\zeta^{\mathcal{C}}(1, 1, 2)$ (`main.tex` v2, line 733):
$\zeta^{\mathcal{C}}(1, 1, 2) = \frac{\log^2 2}{2} +
\sum_{n=0}^\infty \frac{(-1)^n}{(n+1)^2}\left(1 - \frac{1}{2^{n+1}}\right)$. -/
theorem contMZVReal_one_one_two_eq :
    contMZVReal ![1, 1, 2] = Real.log 2 ^ 2 / 2 +
      ∑' n : ℕ, (-1 : ℝ) ^ n / (n + 1 : ℝ) ^ 2 * (1 - (2 : ℝ)⁻¹ ^ (n + 1)) := by
  have h112 : (![1, 1, 2] : Fin 3 → ℕ) = unitTwoIndex 3 := by ext i; fin_cases i <;> simp
  rw [h112, contMZVReal_ones_two_eq_iterLogPoly (by omega), iterLogPoly_succ]
  have hlog_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      iterLogPoly 1 (t + 1) / (t + 1) =
        Real.log (t + 1) / (t + 1) + Real.log (1 + (t + 1)⁻¹) / (t + 1) := fun t ht ↦ by
    have ht1 : 0 < t + 1 := by linarith [ht.1]
    rw [iterLogPoly_one (by linarith)]
    have hmul : 1 + (t + 1) = (t + 1) * (1 + (t + 1)⁻¹) := by field_simp [ht1.ne']; ring
    rw [hmul, Real.log_mul ht1.ne' (by positivity), add_div]
  have hcongr : (∫ t in (0 : ℝ)..1, iterLogPoly 1 (t + 1) / (t + 1)) =
      (∫ t in (0 : ℝ)..1, Real.log (t + 1) / (t + 1)) +
        ∫ t in (0 : ℝ)..1, Real.log (1 + (t + 1)⁻¹) / (t + 1) := by
    have hc1 : ContinuousOn (fun t : ℝ ↦ Real.log (t + 1) / (t + 1)) (Set.uIcc 0 1) := by
      rw [Set.uIcc_of_le zero_le_one]
      refine ContinuousOn.div (ContinuousOn.log (by fun_prop) fun t ht ↦ by linarith [ht.1])
        (by fun_prop) fun t ht ↦ by linarith [ht.1]
    have hc2 : ContinuousOn (fun t : ℝ ↦ Real.log (1 + (t + 1)⁻¹) / (t + 1)) (Set.uIcc 0 1) := by
      rw [Set.uIcc_of_le zero_le_one]
      refine ContinuousOn.div (ContinuousOn.log (continuousOn_const.add
        (ContinuousOn.inv₀ (by fun_prop) fun t ht ↦ by linarith [ht.1])) fun t ht ↦ ?_)
        (by fun_prop) fun t ht ↦ by linarith [ht.1]
      have ht1 : 0 < t + 1 := by linarith [ht.1]
      positivity
    rw [intervalIntegral.integral_congr fun t ht ↦
        hlog_eq t (by rwa [Set.uIcc_of_le zero_le_one] at ht),
      intervalIntegral.integral_add hc1.intervalIntegrable hc2.intervalIntegrable]
  have hfirst : (∫ t in (0 : ℝ)..1, Real.log (t + 1) / (t + 1)) = Real.log 2 ^ 2 / 2 := by
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ Real.log (s + 1) ^ 2 / 2) (Real.log (t + 1) / (t + 1)) t :=
      fun t ht ↦ by
        rw [Set.uIcc_of_le zero_le_one] at ht
        have ht1 : 0 < t + 1 := by linarith [ht.1]
        have hlogd : HasDerivAt (fun s : ℝ ↦ Real.log (s + 1)) ((t + 1)⁻¹) t := by
          simpa using ((hasDerivAt_id' t).add_const (1 : ℝ)).log ht1.ne'
        convert (hlogd.pow 2).div_const 2 using 1
        simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
    have hint : IntervalIntegrable (fun t : ℝ ↦ Real.log (t + 1) / (t + 1)) volume 0 1 := by
      refine (ContinuousOn.div (ContinuousOn.log (by fun_prop) fun t ht ↦ ?_) (by fun_prop)
        fun t ht ↦ ?_).intervalIntegrable
      · rw [Set.uIcc_of_le zero_le_one] at ht; linarith [ht.1]
      · rw [Set.uIcc_of_le zero_le_one] at ht; linarith [ht.1]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]; norm_num
  have hsummable : Summable (fun n : ℕ ↦
      (-1 : ℝ) ^ n / (n + 1 : ℝ) ^ 2 * (1 - (2 : ℝ)⁻¹ ^ (n + 1))) := by
    have hs : Summable (fun n : ℕ ↦ ((n + 1 : ℝ) ^ 2)⁻¹) := by
      have h := (Real.summable_nat_pow_inv (p := 2)).mpr (by norm_num)
      simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
        h.comp_injective (add_left_injective 1)
    refine Summable.of_norm_bounded hs fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos (by positivity : (0 : ℝ) < (n + 1 : ℝ) ^ 2), one_div]
    have h2 : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (n + 1) := by positivity
    have h2le : (2 : ℝ)⁻¹ ^ (n + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [abs_of_nonneg (sub_nonneg.mpr h2le)]
    exact mul_le_of_le_one_right (by positivity) (by linarith)
  have hpart : ∀ N : ℕ,
      |(∫ t in (0 : ℝ)..1, Real.log (1 + (t + 1)⁻¹) / (t + 1)) -
        ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n / (n + 1 : ℝ) ^ 2 * (1 - (2 : ℝ)⁻¹ ^ (n + 1))| ≤
      (N + 1 : ℝ)⁻¹ := fun N ↦ by
    have hsum_int : (∑ n ∈ Finset.range N,
          (-1 : ℝ) ^ n / (n + 1 : ℝ) ^ 2 * (1 - (2 : ℝ)⁻¹ ^ (n + 1))) =
        ∫ t in (0 : ℝ)..1, ∑ n ∈ Finset.range N,
          (-1 : ℝ) ^ n / (n + 1 : ℝ) * (t + 1)⁻¹ ^ (n + 2) := by
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [intervalIntegral.integral_const_mul, integral_inv_add_one_pow_succ]
        field_simp
      · intro n _
        refine (ContinuousOn.mul continuousOn_const (ContinuousOn.pow (ContinuousOn.inv₀
          (by fun_prop) fun t ht ↦ ?_) _)).intervalIntegrable
        rw [Set.uIcc_of_le zero_le_one] at ht; linarith [ht.1]
    have hint1 : IntervalIntegrable (fun t : ℝ ↦ Real.log (1 + (t + 1)⁻¹) / (t + 1))
        volume 0 1 := by
      have hadd1 : ContinuousOn (fun t : ℝ ↦ t + 1) (Set.uIcc 0 1) := by fun_prop
      have hadd2 : ContinuousOn (fun t : ℝ ↦ 1 + (t + 1)⁻¹) (Set.uIcc 0 1) :=
        continuousOn_const.add (ContinuousOn.inv₀ hadd1 fun t ht ↦ by
          rw [Set.uIcc_of_le zero_le_one] at ht; linarith [ht.1])
      refine (ContinuousOn.div (ContinuousOn.log hadd2 fun t ht ↦ ?_) hadd1
        fun t ht ↦ ?_).intervalIntegrable
      · rw [Set.uIcc_of_le zero_le_one] at ht
        have ht1 : 0 < t + 1 := by linarith [ht.1]
        change 1 + (t + 1)⁻¹ ≠ 0
        linarith [inv_pos.mpr ht1]
      · rw [Set.uIcc_of_le zero_le_one] at ht; linarith [ht.1]
    have hint2 : IntervalIntegrable (fun t : ℝ ↦
        ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n / (n + 1 : ℝ) * (t + 1)⁻¹ ^ (n + 2)) volume 0 1 := by
      refine (continuousOn_finsetSum _ fun n _ ↦ ContinuousOn.mul continuousOn_const
        (ContinuousOn.pow (ContinuousOn.inv₀ (by fun_prop) fun t ht ↦ ?_) _)).intervalIntegrable
      rw [Set.uIcc_of_le zero_le_one] at ht; linarith [ht.1]
    rw [hsum_int, ← intervalIntegral.integral_sub hint1 hint2]
    calc |∫ t in (0 : ℝ)..1,
          (Real.log (1 + (t + 1)⁻¹) / (t + 1) -
            ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n / (n + 1 : ℝ) * (t + 1)⁻¹ ^ (n + 2))|
        = ‖∫ t in (0 : ℝ)..1,
            (Real.log (1 + (t + 1)⁻¹) / (t + 1) -
              ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n / (n + 1 : ℝ) * (t + 1)⁻¹ ^ (n + 2))‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ∫ _t in (0 : ℝ)..1, (N + 1 : ℝ)⁻¹ := by
          refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
            (Filter.Eventually.of_forall fun t ht ↦ ?_) intervalIntegrable_const
          have ht1 : 1 ≤ t + 1 := by linarith [ht.1]
          have hu0 : 0 ≤ (t + 1)⁻¹ := by positivity
          have hu1 : (t + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht1
          have hsub_eq : Real.log (1 + (t + 1)⁻¹) / (t + 1) -
                ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n / (n + 1 : ℝ) * (t + 1)⁻¹ ^ (n + 2) =
              (t + 1)⁻¹ * (Real.log (1 + (t + 1)⁻¹) -
                ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n / (n + 1 : ℝ) * (t + 1)⁻¹ ^ (n + 1)) := by
            rw [mul_sub, Finset.mul_sum, div_eq_inv_mul]
            congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
            rw [pow_succ']; ring
          rw [hsub_eq, Real.norm_eq_abs, abs_mul, abs_of_nonneg hu0]
          exact (mul_le_mul_of_nonneg_left (geom_alt_series_remainder N hu0 hu1) hu0).trans
            (mul_le_of_le_one_left (by positivity) hu1)
      _ = (N + 1 : ℝ)⁻¹ := by simp
  have htend_part : Tendsto (fun N : ℕ ↦
      ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n / (n + 1 : ℝ) ^ 2 * (1 - (2 : ℝ)⁻¹ ^ (n + 1)))
      atTop (𝓝 (∫ t in (0 : ℝ)..1, Real.log (1 + (t + 1)⁻¹) / (t + 1))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hε
    refine ⟨N₀, fun N hN ↦ ?_⟩
    rw [Real.dist_eq, abs_sub_comm]
    refine (hpart N).trans_lt ?_
    have h1 : (N + 1 : ℝ)⁻¹ ≤ (N₀ + 1 : ℝ)⁻¹ := by gcongr
    exact h1.trans_lt (by simpa [one_div] using hN₀)
  have hsecond : (∫ t in (0 : ℝ)..1, Real.log (1 + (t + 1)⁻¹) / (t + 1)) =
      ∑' n : ℕ, (-1 : ℝ) ^ n / (n + 1 : ℝ) ^ 2 * (1 - (2 : ℝ)⁻¹ ^ (n + 1)) :=
    tendsto_nhds_unique htend_part hsummable.hasSum.tendsto_sum_nat
  rw [hcongr, hfirst, hsecond]

private lemma summable_pow_div_sq_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) :
    Summable (fun n : ℕ ↦ x ^ (n + 1) / (n + 1 : ℝ) ^ 2) := by
  have hs : Summable (fun n : ℕ ↦ ((n + 1 : ℝ) ^ 2)⁻¹) := by
    have h := (Real.summable_nat_pow_inv (p := 2)).mpr (by norm_num)
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      h.comp_injective (add_left_injective 1)
  refine Summable.of_norm_bounded hs fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < (n + 1 : ℝ) ^ 2),
    ← one_div]
  exact div_le_div_of_nonneg_right (pow_le_one₀ (abs_nonneg x) hx) (by positivity)

private lemma ascMvPolylog_two_singleton_re (x : ℝ) (hx : |x| ≤ 1) :
    (ascMvPolylog [2] [(x : ℂ)]).re = ∑' n : ℕ, x ^ (n + 1) / (n + 1 : ℝ) ^ 2 := by
  have hts := ascMvPolylog_eq_tsum (k := [2]) (z := [(x : ℂ)]) rfl
    (fun c hc ↦ by simp only [List.mem_singleton] at hc; omega)
    (Or.inr ⟨fun _ ↦ by simp, fun w hw ↦ by
      rcases List.mem_singleton.mp hw with rfl
      simpa [Complex.norm_real, Real.norm_eq_abs] using hx⟩)
  let e : ℕ ≃ {n : Fin [2].length → ℕ // StrictMono n} :=
    { toFun := fun m ↦ ⟨fun _ ↦ m, fun a b hab ↦ absurd hab (by fin_cases a; fin_cases b; simp)⟩
      invFun := fun n ↦ n.1 0
      left_inv := fun _ ↦ rfl
      right_inv := fun n ↦ Subtype.ext (funext fun i ↦ by fin_cases i; rfl) }
  rw [hts, ← e.tsum_eq]
  have hterm : (fun n : ℕ ↦ ∏ i : Fin [2].length,
        ([(x : ℂ)] : List ℂ)[i.cast rfl] ^ ((e n).1 i + 1) / (((e n).1 i + 1 : ℂ) ^ [2][i])) =
      fun n : ℕ ↦ ((x ^ (n + 1) / (n + 1 : ℝ) ^ 2 : ℝ) : ℂ) := funext fun n ↦ by
    simp only [List.length_singleton, Fin.prod_univ_one, Fin.getElem_fin, List.getElem_singleton,
      e, Equiv.coe_fn_mk]
    push_cast; rfl
  rw [hterm]
  have hsum_r := summable_pow_div_sq_of_abs_le_one hx
  have hhs : HasSum (fun n : ℕ ↦ ((x ^ (n + 1) / (n + 1 : ℝ) ^ 2 : ℝ) : ℂ))
      (((∑' n : ℕ, x ^ (n + 1) / (n + 1 : ℝ) ^ 2 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.hasSum hsum_r.hasSum
  rw [hhs.tsum_eq, Complex.ofReal_re]

/-- Polylogarithmic evaluation of $\zeta^{\mathcal{C}}(1, 1, 2)$ (`main.tex` v2, line 733):
$\zeta^{\mathcal{C}}(1, 1, 2) =
\frac{(\mathrm{Re}\,\mathrm{Li}_1(-1))^2}{2} - \mathrm{Re}\,\mathrm{Li}_2(-1) +
\mathrm{Re}\,\mathrm{Li}_2(-1/2)$. -/
theorem contMZVReal_one_one_two_eq_polylog :
    contMZVReal ![1, 1, 2] =
      (ascMvPolylog [1] [(-1 : ℂ)]).re ^ 2 / 2 -
        (ascMvPolylog [2] [(-1 : ℂ)]).re +
        (ascMvPolylog [2] [((-1 / 2 : ℚ) : ℂ)]).re := by
  rw [contMZVReal_one_one_two_eq]
  have h1 : (ascMvPolylog [1] [(-1 : ℂ)]).re = -Real.log 2 := by
    rw [ascMvPolylog_one_singleton_eq_neg_log (by simp) (by norm_num)]
    have h2 : (1 : ℂ) - (-1 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
    rw [h2, ← Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2), Complex.neg_re, Complex.ofReal_re]
  have h2a : (ascMvPolylog [2] [(-1 : ℂ)]).re =
      ∑' n : ℕ, (-1 : ℝ) ^ (n + 1) / (n + 1 : ℝ) ^ 2 := by
    simpa using ascMvPolylog_two_singleton_re (-1 : ℝ) (by norm_num)
  have h2b : (ascMvPolylog [2] [((-1 / 2 : ℚ) : ℂ)]).re =
      ∑' n : ℕ, (-(2 : ℝ)⁻¹) ^ (n + 1) / (n + 1 : ℝ) ^ 2 := by
    have hcast : (((-1 / 2 : ℚ) : ℂ)) = (((-(2 : ℝ)⁻¹ : ℝ) : ℂ)) := by push_cast; norm_num
    rw [hcast]
    exact ascMvPolylog_two_singleton_re (-(2 : ℝ)⁻¹) (by norm_num)
  have hsa : Summable (fun n : ℕ ↦ (-1 : ℝ) ^ (n + 1) / (n + 1 : ℝ) ^ 2) :=
    summable_pow_div_sq_of_abs_le_one (by norm_num)
  have hsb : Summable (fun n : ℕ ↦ (-(2 : ℝ)⁻¹) ^ (n + 1) / (n + 1 : ℝ) ^ 2) :=
    summable_pow_div_sq_of_abs_le_one (by norm_num)
  rw [h1, h2a, h2b, neg_sq, sub_eq_add_neg, add_assoc]
  congr 1
  rw [add_comm, ← tsum_neg, ← hsb.tsum_add hsa.neg]
  refine tsum_congr fun n ↦ ?_
  rw [pow_succ (-1 : ℝ), show (-(2 : ℝ)⁻¹) ^ (n + 1) = (-1 : ℝ) ^ (n + 1) * (2 : ℝ)⁻¹ ^ (n + 1) by
    rw [← mul_pow]; ring_nf, pow_succ (-1 : ℝ)]
  ring

end IteratedLogPoly

/-! ### 2. Remark 4.3: Unit-Cube Rational Period Representation and Transcendence -/

section Remark43

private lemma cmzvDomain_ae_eq_Ioi (r : ℕ) :
    cmzvDomain r =ᵐ[volume] Set.univ.pi (fun _ : Fin r ↦ Set.Ioi (1 : ℝ)) := by
  have hsub : Set.univ.pi (fun _ : Fin r ↦ Set.Ioi (1 : ℝ)) ⊆ cmzvDomain r := by
    intro x hx
    rw [mem_cmzvDomain_iff]
    intro j
    exact le_of_lt (hx j trivial)
  have hnull : volume (cmzvDomain r \ Set.univ.pi (fun _ : Fin r ↦ Set.Ioi (1 : ℝ))) = 0 := by
    have hdiff_sub : cmzvDomain r \ Set.univ.pi (fun _ : Fin r ↦ Set.Ioi (1 : ℝ)) ⊆
        ⋃ i : Fin r, Set.univ.pi (Function.update (fun _ : Fin r ↦ Set.univ) i {(1 : ℝ)}) := by
      intro x hx
      rcases hx with ⟨hx1, hx2⟩
      simp only [mem_univ_pi, mem_Ioi, not_forall] at hx2
      rcases hx2 with ⟨i, hi⟩
      refine mem_iUnion.mpr ⟨i, fun j _ ↦ ?_⟩
      by_cases hij : j = i
      · subst hij
        have hle : x j ≤ 1 := by by_contra hgt; exact hi (not_le.mp hgt)
        simp [le_antisymm hle (mem_cmzvDomain_iff.mp hx1 j)]
      · simp [Function.update_of_ne hij]
    refine measure_mono_null hdiff_sub (measure_iUnion_null fun i ↦ ?_)
    rw [MeasureTheory.volume_pi, Measure.pi_pi]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  rw [MeasureTheory.ae_eq_set]
  refine ⟨hnull, ?_⟩
  rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]

/-- Unit-cube inverse-substitution integral representation (Remark 4.3, `main.tex` v2, lines
777–788): via $t_i = 1 / x_i$,
$\zeta^{\mathcal{C}}(k_1, \dots, k_r) =
\int_{[0, 1]^r} \left(\left(\prod_j \left(\sum_{i \le j} t_i^{-1}\right)^{k_j}\right)
\prod_l t_l^2\right)^{-1}\,dt$. -/
theorem contMZVReal_eq_unitCube_inv_integral {r : ℕ} {k : Fin r → ℕ}
    (_hk : (fun j ↦ (k j : ℝ)) ∈ cmzvRealConvRegion r) :
    contMZVReal k =
      ∫ t in Set.univ.pi (fun _ : Fin r ↦ Set.Icc (0 : ℝ) 1),
        ((∏ j : Fin r, (∑ i ∈ Finset.Iic j, (t i)⁻¹) ^ k j) * ∏ l : Fin r, t l ^ 2)⁻¹ := by
  let U : Set (Fin r → ℝ) := Set.univ.pi fun _ ↦ Set.Ioo (0 : ℝ) 1
  let D_open : Set (Fin r → ℝ) := Set.univ.pi fun _ ↦ Set.Ioi (1 : ℝ)
  have hU_meas : MeasurableSet U := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  have hU_ae : U =ᵐ[volume] Set.univ.pi (fun _ : Fin r ↦ Set.Icc (0 : ℝ) 1) := by
    rw [MeasureTheory.volume_pi]; exact Measure.pi_Ioo_ae_eq_pi_Icc (μ := fun _ : Fin r ↦ volume)
  let Φ : (Fin r → ℝ) → (Fin r → ℝ) := fun t i ↦ (t i)⁻¹
  let df : (Fin r → ℝ) → (Fin r → ℝ) →L[ℝ] (Fin r → ℝ) := fun t ↦
    ContinuousLinearMap.pi fun i ↦
      (-((t i) ^ 2)⁻¹) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r ↦ ℝ) i
  have hfderiv : ∀ t ∈ U, HasFDerivWithinAt Φ (df t) U t := fun t ht ↦
    (hasFDerivAt_pi.mpr fun i ↦ by
      have hti : t i ≠ 0 := (ht i trivial).1.ne'
      have hd : HasDerivAt (fun s : ℝ ↦ s⁻¹) (-((t i) ^ 2)⁻¹) (t i) := hasDerivAt_inv hti
      exact ((hd.comp_hasFDerivAt t
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r ↦ ℝ) i).hasFDerivAt)).congr_fderiv
        (by ext v; simp [smul_eq_mul, mul_comm])).hasFDerivWithinAt
  have himg : Φ '' U = D_open := by
    ext x; constructor
    · rintro ⟨t, ht, rfl⟩ i _
      have ht01 := ht i trivial
      exact (one_lt_inv₀ ht01.1).mpr ht01.2
    · intro hx
      refine ⟨fun i ↦ (x i)⁻¹, fun i _ ↦ ?_, funext fun i ↦ inv_inv (x i)⟩
      have hx1 : 1 < x i := hx i trivial
      exact ⟨inv_pos.mpr (zero_lt_one.trans hx1), inv_lt_one_of_one_lt₀ hx1⟩
  have hinj : Set.InjOn Φ U := fun _ _ _ _ h ↦ funext fun i ↦ inv_inj.mp (congrFun h i)
  have hdet : ∀ t ∈ U, |(df t).det| = (∏ l : Fin r, t l ^ 2)⁻¹ := fun t ht ↦ by
    have hdet_eq : (df t).det = ∏ l : Fin r, (-((t l) ^ 2)⁻¹) := by
      rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin r))]
      let M := LinearMap.toMatrix (Pi.basisFun ℝ (Fin r)) (Pi.basisFun ℝ (Fin r))
        (df t : (Fin r → ℝ) →ₗ[ℝ] (Fin r → ℝ))
      have hM : M = Matrix.diagonal fun i ↦ -((t i) ^ 2)⁻¹ := by
        ext i j
        simp only [M, LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply,
          ContinuousLinearMap.coe_coe, df, ContinuousLinearMap.pi_apply, smul_apply,
          ContinuousLinearMap.proj_apply, Pi.single_apply, smul_eq_mul, Matrix.diagonal_apply]
        split_ifs with hij <;> simp [hij]
      change M.det = _
      rw [hM, Matrix.det_diagonal]
    rw [hdet_eq, Finset.abs_prod, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    have hl : 0 < t l ^ 2 := sq_pos_of_pos (ht l trivial).1
    rw [abs_neg, abs_of_pos (inv_pos.mpr hl)]
  rw [contMZVReal_def, Measure.restrict_congr_set (cmzvDomain_ae_eq_Ioi r)]
  change ∫ x in D_open, cmzvRealIntegrand k x = _
  rw [← himg, integral_image_eq_integral_abs_det_fderiv_smul volume hU_meas hfderiv hinj]
  have hcongr : (∫ t in U, |(df t).det| • cmzvRealIntegrand k (Φ t)) =
      ∫ t in U, ((∏ j : Fin r, (∑ i ∈ Finset.Iic j, (t i)⁻¹) ^ k j) * ∏ l : Fin r, t l ^ 2)⁻¹ :=
    setIntegral_congr_fun hU_meas fun t ht ↦ by
      dsimp only [Φ]
      rw [smul_eq_mul, hdet t ht, cmzvRealIntegrand_apply, Finset.prod_inv_distrib, ← mul_inv,
        mul_comm]
  rw [hcongr, Measure.restrict_congr_set hU_ae]

/-- Rational-function representation of the Remark 4.3 unit-cube integrand: there exist
polynomials `P Q : MvPolynomial (Fin r) ℚ` such that `Q` does not vanish on `(0, 1)^r` and
`P / Q` equals `((∏ j, (∑ i ≤ j, t_i⁻¹)^{k_j}) * ∏ l, t_l^2)⁻¹` on `(0, 1)^r`. -/
theorem exists_mvPolynomial_div_eq_unitCube_integrand (r : ℕ) (k : Fin r → ℕ) :
    ∃ P Q : MvPolynomial (Fin r) ℚ,
      ∀ t ∈ Set.univ.pi (fun _ : Fin r ↦ Set.Ioo (0 : ℝ) 1),
        MvPolynomial.aeval t Q ≠ 0 ∧
        MvPolynomial.aeval t P / MvPolynomial.aeval t Q =
          ((∏ j : Fin r, (∑ i ∈ Finset.Iic j, (t i)⁻¹) ^ k j) * ∏ l : Fin r, t l ^ 2)⁻¹ := by
  let S : Fin r → MvPolynomial (Fin r) ℚ := fun j ↦
    ∑ i ∈ Finset.Iic j, ∏ a ∈ (Finset.Iic j).erase i, MvPolynomial.X a
  let P : MvPolynomial (Fin r) ℚ :=
    ∏ j : Fin r, (∏ a ∈ Finset.Iic j, MvPolynomial.X a) ^ k j
  let Q : MvPolynomial (Fin r) ℚ :=
    (∏ j : Fin r, S j ^ k j) * ∏ l : Fin r, MvPolynomial.X l ^ 2
  refine ⟨P, Q, fun t ht ↦ ?_⟩
  have ht_pos : ∀ i : Fin r, 0 < t i := fun i ↦ (ht i trivial).1
  have hS_eval : ∀ j : Fin r,
      MvPolynomial.aeval t (S j) = (∏ a ∈ Finset.Iic j, t a) * ∑ i ∈ Finset.Iic j, (t i)⁻¹ :=
    fun j ↦ by
      simp only [S, map_sum, map_prod, MvPolynomial.aeval_X, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [← Finset.mul_prod_erase (Finset.Iic j) t hi]
      have hti : t i ≠ 0 := (ht_pos i).ne'
      field_simp [hti]
  have hS_pos : ∀ j : Fin r, 0 < MvPolynomial.aeval t (S j) := fun j ↦ by
    rw [hS_eval j]
    exact mul_pos (Finset.prod_pos fun a _ ↦ ht_pos a)
      (Finset.sum_pos (fun i _ ↦ inv_pos.mpr (ht_pos i)) ⟨j, Finset.mem_Iic.mpr le_rfl⟩)
  have hQ_pos : 0 < MvPolynomial.aeval t Q := by
    simp only [Q, map_mul, map_prod, map_pow, MvPolynomial.aeval_X]
    exact mul_pos (Finset.prod_pos fun j _ ↦ pow_pos (hS_pos j) _)
      (Finset.prod_pos fun l _ ↦ sq_pos_of_pos (ht_pos l))
  refine ⟨hQ_pos.ne', ?_⟩
  have hP_eval : MvPolynomial.aeval t P = ∏ j : Fin r, (∏ a ∈ Finset.Iic j, t a) ^ k j := by
    simp [P]
  have hQ_eval : MvPolynomial.aeval t Q =
      ((∏ j : Fin r, (∏ a ∈ Finset.Iic j, t a) ^ k j) *
        ∏ j : Fin r, (∑ i ∈ Finset.Iic j, (t i)⁻¹) ^ k j) * ∏ l : Fin r, t l ^ 2 := by
    simp only [Q, map_mul, map_prod, map_pow, MvPolynomial.aeval_X]
    congr 1
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [hS_eval j, mul_pow]
  have hP_ne : ∏ j : Fin r, (∏ a ∈ Finset.Iic j, t a) ^ k j ≠ 0 :=
    (Finset.prod_pos fun j _ ↦ pow_pos (Finset.prod_pos fun a _ ↦ ht_pos a) _).ne'
  rw [hP_eval, hQ_eval, mul_assoc, div_mul_cancel_left₀ hP_ne]

/-- Every depth-$r$ subspace $\mathfrak{D}_r \mathcal{Z}^{\mathcal{C}}$ lies in the full
continuous MZV space $\mathcal{Z}^{\mathcal{C}}$. -/
theorem depthSpace_le_contMZVSpace : ∀ r : ℕ, depthSpace r ≤ contMZVSpace := fun r ↦ by
  rw [depthSpace_def, Submodule.span_le]
  rintro v ⟨k, h1, h2, rfl⟩
  rw [SetLike.mem_coe]
  let l : List ℕ := List.ofFn k
  have hk_mem : ∀ c ∈ l, 1 ≤ c := fun c hc ↦ by
    rcases List.mem_ofFn.mp hc with ⟨i, rfl⟩
    by_cases hi : i.1 + 1 < r
    · exact h1 i hi
    · have hi_eq : i.1 + 1 = r := by omega
      exact le_trans (by decide) (h2 i hi_eq)
  have hl_last : ∀ hne : l ≠ [], 2 ≤ l.getLast hne := fun hne ↦ by
    cases r with
    | zero => simp [l] at hne
    | succ m =>
      have heq : l.getLast hne = k (Fin.last m) := by
        rw [List.getLast_eq_getElem]
        simp only [l, List.length_ofFn, List.getElem_ofFn]
        rfl
      rw [heq]
      exact h2 (Fin.last m) (by simp)
  have heq : contMZVReal k = contMZVList l := by
    rw [contMZVList_def]
    refine contMZVReal_congr_len (List.length_ofFn (f := k)).symm _ _ fun i ↦ ?_
    simp [l]
  rw [heq]
  exact contMZVList_mem_contMZVSpace hk_mem hl_last

/-- $\log 2 \in \mathcal{Z}^{\mathcal{C}}$ (Remark 4.3, `main.tex` v2 line 789). -/
theorem log_two_mem_contMZVSpace : Real.log 2 ∈ contMZVSpace := by
  rw [← contMZVReal_one_two]
  refine depthSpace_le_contMZVSpace 2 (contMZVReal_mem_depthSpace ?_ ?_)
  · intro i _
    fin_cases i <;> simp
  · intro i hi
    fin_cases i
    · simp at hi
    · simp

/-- $\log 3 \in \mathcal{Z}^{\mathcal{C}}$ (Remark 4.3, `main.tex` v2 line 789). -/
theorem log_three_mem_contMZVSpace : Real.log 3 ∈ contMZVSpace :=
  depthSpace_le_contMZVSpace 3 log_three_mem_depthSpace_three

/-- $\log 2$ is transcendental over $\mathbb{Q}$ (Remark 4.3, `main.tex` v2 line 789). -/
theorem transcendental_rat_log_two : Transcendental ℚ (Real.log 2) :=
  Real.transcendental_rat_log_two

/-- $\log 3$ is transcendental over $\mathbb{Q}$ (Remark 4.3, `main.tex` v2 line 789). -/
theorem transcendental_rat_log_three : Transcendental ℚ (Real.log 3) := by
  simpa using Real.transcendental_rat_log_natCast (by decide : 2 ≤ 3)

end Remark43

/-! ### 3. Section 5.2: Cyclotomic Multiple Zeta Values and Common Elements -/

section CyclotomicMZVs

/-- Cyclotomic multiple zeta value (`main.tex` v2, line 804):
$\zeta\binom{k_1, \dots, k_r}{\epsilon_1, \dots, \epsilon_r} =
\mathrm{Li}_{k_1, \dots, k_r}(\epsilon_1, \dots, \epsilon_r)$. -/
noncomputable def cyclotomicMZV (k : List ℕ) (ε : List ℂ) : ℂ :=
  ascMvPolylog k ε

theorem cyclotomicMZV_def (k : List ℕ) (ε : List ℂ) :
    cyclotomicMZV k ε = ascMvPolylog k ε := by
  unfold cyclotomicMZV; rfl

/-- Absolute series expansion of `cyclotomicMZV k ε` when $k_r \ge 2$ and $\epsilon_i^N = 1$
(`main.tex` v2, line 804). -/
theorem cyclotomicMZV_eq_tsum {N : ℕ} (hN : 1 ≤ N) {k : List ℕ} {ε : List ℂ}
    (hlen : k.length = ε.length) (hk : ∀ c ∈ k, 1 ≤ c) (hε : ∀ w ∈ ε, w ^ N = 1)
    (hlast : ∀ hne : k ≠ [], 2 ≤ k.getLast hne) :
    cyclotomicMZV k ε = ∑' n : {n : Fin k.length → ℕ // StrictMono n},
      ∏ i : Fin k.length, ε[i.cast hlen] ^ (n.1 i + 1) / ((n.1 i + 1 : ℂ) ^ k[i]) := by
  have hnorm : ∀ w ∈ ε, ‖w‖ ≤ 1 := fun w hw ↦ by
    have hpow : ‖w‖ ^ N = 1 := by rw [← norm_pow, hε w hw, norm_one]
    by_contra hlt
    push Not at hlt
    have hgt : 1 < ‖w‖ ^ N := one_lt_pow₀ hlt (by omega)
    linarith
  exact ascMvPolylog_eq_tsum hlen hk (Or.inr ⟨hlast, hnorm⟩)

private def cyclotomicMZVGenerators (N : ℕ) : Set ℂ :=
  {v : ℂ | ∃ (k : List ℕ) (ε : List ℂ), k.length = ε.length ∧ (∀ c ∈ k, 1 ≤ c) ∧
    (∀ z ∈ ε, z ^ N = 1) ∧ (k.getLast? ≠ some 1 ∨ ε.getLast? ≠ some 1) ∧
    v = cyclotomicMZV k ε}

/-- The $\mathbb{Q}$-linear space generated by cyclotomic multiple zeta values of level $N$
(`main.tex` v2, lines 802–807). -/
noncomputable def cyclotomicMZVSpace (N : ℕ) : Submodule ℚ ℂ :=
  Submodule.span ℚ (cyclotomicMZVGenerators N)

theorem cyclotomicMZVSpace_def (N : ℕ) :
    cyclotomicMZVSpace N = Submodule.span ℚ {v : ℂ | ∃ (k : List ℕ) (ε : List ℂ),
      k.length = ε.length ∧ (∀ c ∈ k, 1 ≤ c) ∧ (∀ z ∈ ε, z ^ N = 1) ∧
      (k.getLast? ≠ some 1 ∨ ε.getLast? ≠ some 1) ∧ v = cyclotomicMZV k ε} := by
  unfold cyclotomicMZVSpace cyclotomicMZVGenerators; rfl

/-- The $\mathbb{Q}$-subalgebra generated by cyclotomic multiple zeta values of level $N$
(`main.tex` v2, line 807). -/
noncomputable def cyclotomicMZVSubalgebra (N : ℕ) : Subalgebra ℚ ℂ :=
  Algebra.adjoin ℚ (cyclotomicMZVGenerators N)

theorem cyclotomicMZVSubalgebra_def (N : ℕ) :
    cyclotomicMZVSubalgebra N = Algebra.adjoin ℚ {v : ℂ | ∃ (k : List ℕ) (ε : List ℂ),
      k.length = ε.length ∧ (∀ c ∈ k, 1 ≤ c) ∧ (∀ z ∈ ε, z ^ N = 1) ∧
      (k.getLast? ≠ some 1 ∨ ε.getLast? ≠ some 1) ∧ v = cyclotomicMZV k ε} := by
  unfold cyclotomicMZVSubalgebra cyclotomicMZVGenerators; rfl

theorem cyclotomicMZV_mem_cyclotomicMZVSpace {N : ℕ} {k : List ℕ} {ε : List ℂ}
    (hlen : k.length = ε.length) (hk : ∀ c ∈ k, 1 ≤ c) (hε : ∀ z ∈ ε, z ^ N = 1)
    (hadm : k.getLast? ≠ some 1 ∨ ε.getLast? ≠ some 1) :
    cyclotomicMZV k ε ∈ cyclotomicMZVSpace N :=
  Submodule.subset_span ⟨k, ε, hlen, hk, hε, hadm, rfl⟩

theorem cyclotomicMZVSpace_le_cyclotomicMZVSubalgebra (N : ℕ) :
    cyclotomicMZVSpace N ≤ (cyclotomicMZVSubalgebra N).toSubmodule :=
  Submodule.span_le.mpr fun _ hv ↦ Algebra.subset_adjoin hv

/-- Divisibility monotonicity of level-$N$ cyclotomic MZV spaces: if $d \mid N$ and $N \neq 0$,
then `cyclotomicMZVSpace d ≤ cyclotomicMZVSpace N`. -/
theorem cyclotomicMZVSpace_mono_dvd {d N : ℕ} (hd : d ∣ N) (_hN : N ≠ 0) :
    cyclotomicMZVSpace d ≤ cyclotomicMZVSpace N := by
  rw [cyclotomicMZVSpace_def, cyclotomicMZVSpace_def, Submodule.span_le]
  rintro v ⟨k, ε, hlen, hk, hε, hadm, rfl⟩
  rcases hd with ⟨m, rfl⟩
  refine Submodule.subset_span ⟨k, ε, hlen, hk, fun z hz ↦ ?_, hadm, rfl⟩
  rw [pow_mul, hε z hz, one_pow]

/-- Representation of $\log N$ as a level-$N$ cyclotomic multiple zeta value (`main.tex` v2,
lines 810–814): for $N \ge 2$,
$\log N = -\sum_{\epsilon \in \mu_N \setminus \{1\}} \zeta\binom{1}{\epsilon}$. -/
theorem log_nat_eq_neg_sum_cyclotomicMZV {N : ℕ} (hN : 2 ≤ N) :
    ((Real.log N : ℝ) : ℂ) =
      -∑ ε ∈ (Polynomial.nthRootsFinset N (1 : ℂ)).erase 1, cyclotomicMZV [1] [ε] := by
  let S : Finset ℂ := (Polynomial.nthRootsFinset N (1 : ℂ)).erase 1
  have hprod_val : ∏ ε ∈ S, (1 - ε) = (N : ℂ) := by
    let p : Polynomial ℂ := Polynomial.X ^ N - 1
    have hp_ne : p ≠ 0 := Polynomial.X_pow_sub_C_ne_zero (by omega) 1
    have hp_monic : p.Monic := Polynomial.monic_X_pow_sub_C 1 (by omega)
    have hζ := Complex.isPrimitiveRoot_exp N (by omega)
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)
    let S₀ : Finset ℂ := (Finset.range N).image (fun k ↦ ζ ^ k)
    have hS₀_card : S₀.card = N := by
      rw [Finset.card_image_of_injOn]
      · exact Finset.card_range N
      · intro i hi j hj hij
        exact hζ.pow_inj (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hij
    have hS₀_sub : S₀ ⊆ Polynomial.nthRootsFinset N (1 : ℂ) := by
      intro ε hε
      rcases Finset.mem_image.mp hε with ⟨k, _, rfl⟩
      rw [Polynomial.mem_nthRootsFinset (by omega), ← pow_mul, mul_comm, pow_mul,
        hζ.pow_eq_one, one_pow]
    have hcard_le : (Polynomial.nthRootsFinset N (1 : ℂ)).card ≤ N := by
      rw [Polynomial.nthRootsFinset_def]
      exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots N 1)
    have hS₀_eq : S₀ = Polynomial.nthRootsFinset N (1 : ℂ) :=
      Finset.eq_of_subset_of_card_le hS₀_sub (by omega)
    have hsub_roots : S₀.val ≤ p.roots := by
      rw [Multiset.le_iff_subset S₀.nodup]
      intro ε hε
      rw [Polynomial.mem_roots hp_ne, Polynomial.IsRoot, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, sub_eq_zero]
      exact (Polynomial.mem_nthRootsFinset (by omega) 1).mp (hS₀_eq ▸ hε)
    have hcard_roots : p.roots.card ≤ S₀.val.card := by
      have hdeg : p.natDegree = N := Polynomial.natDegree_X_pow_sub_C (1 : ℂ)
      rw [show S₀.val.card = S₀.card from rfl, hS₀_card]
      exact (Polynomial.card_roots' p).trans_eq hdeg
    have hroots_eq : p.roots = S₀.val :=
      (Multiset.eq_of_le_of_card_le hsub_roots hcard_roots).symm
    have hprod_p : p =
      ∏ ε ∈ Polynomial.nthRootsFinset N (1 : ℂ), (Polynomial.X - Polynomial.C ε) := by
      have hsp := (IsAlgClosed.splits p).eq_prod_roots_of_monic hp_monic
      rwa [hroots_eq, hS₀_eq] at hsp
    have h1_mem : (1 : ℂ) ∈ Polynomial.nthRootsFinset N (1 : ℂ) := by
      rw [Polynomial.mem_nthRootsFinset (by omega), one_pow]
    have hgeom : p = (Polynomial.X - 1) * ∑ k ∈ Finset.range N, Polynomial.X ^ k := by
      dsimp only [p]
      rw [← geom_sum_mul Polynomial.X N, mul_comm]
    have hfactor : (Polynomial.X - 1) * ∏ ε ∈ S, (Polynomial.X - Polynomial.C ε) =
        (Polynomial.X - 1) * ∑ k ∈ Finset.range N, Polynomial.X ^ k := by
      rw [← hgeom, hprod_p, ← Finset.mul_prod_erase _ _ h1_mem, map_one]
    have hX1 : (Polynomial.X - 1 : Polynomial ℂ) ≠ 0 := Polynomial.X_sub_C_ne_zero 1
    have hpoly_eq := mul_left_cancel₀ hX1 hfactor
    have heval := congrArg (Polynomial.eval (1 : ℂ)) hpoly_eq
    simpa [Polynomial.eval_prod, Polynomial.eval_sum] using heval
  have hS_norm : ∀ ε ∈ S, ‖ε‖ = 1 ∧ ε ≠ 1 := fun ε hε ↦ by
    have hmem := Finset.mem_erase.mp hε
    have hpow := (Polynomial.mem_nthRootsFinset (by omega) 1).mp hmem.2
    have hnorm_pow : ‖ε‖ ^ N = 1 := by rw [← norm_pow, hpow, norm_one]
    have hnorm : ‖ε‖ = 1 := by
      rcases lt_trichotomy ‖ε‖ 1 with hlt | heq | hgt
      · have : ‖ε‖ ^ N < 1 := pow_lt_one₀ (norm_nonneg ε) hlt (by omega)
        linarith
      · exact heq
      · have : 1 < ‖ε‖ ^ N := one_lt_pow₀ hgt (by omega)
        linarith
    exact ⟨hnorm, hmem.1⟩
  have hsum_eq : -∑ ε ∈ S, cyclotomicMZV [1] [ε] = ∑ ε ∈ S, Complex.log (1 - ε) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ε hε ↦ ?_
    obtain ⟨hn, hne⟩ := hS_norm ε hε
    rw [cyclotomicMZV_def, ascMvPolylog_one_singleton_eq_neg_log hn.le hne, neg_neg]
  rw [hsum_eq]
  let w : ℂ := ∑ ε ∈ S, Complex.log (1 - ε)
  have hexp : Complex.exp w = (N : ℂ) := by
    dsimp only [w]
    rw [Complex.exp_sum]
    calc ∏ ε ∈ S, Complex.exp (Complex.log (1 - ε))
        = ∏ ε ∈ S, (1 - ε) := Finset.prod_congr rfl fun ε hε ↦
            Complex.exp_log (sub_ne_zero.mpr (hS_norm ε hε).2.symm)
      _ = (N : ℂ) := hprod_val
  have hre_pos : ∀ ε ∈ S, 0 < (1 - ε).re := fun ε hε ↦ by
    obtain ⟨hn, hne⟩ := hS_norm ε hε
    have hsq : ε.re ^ 2 + ε.im ^ 2 = 1 := by
      rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hn, one_pow]
    have hre_lt : ε.re < 1 := by
      by_contra hge; push Not at hge
      have him0 : ε.im = 0 := by nlinarith
      exact hne (Complex.ext (by simp only [Complex.one_re]; nlinarith)
        (by simp only [Complex.one_im]; exact him0))
    simp [sub_pos.mpr hre_lt]
  have him_zero : w.im = 0 := by
    let conjS : S → S := fun ⟨ε, hε⟩ ↦ ⟨starRingEnd ℂ ε, by
      have hmem := Finset.mem_erase.mp hε
      have hpow := (Polynomial.mem_nthRootsFinset (by omega) 1).mp hmem.2
      refine Finset.mem_erase.mpr ⟨?_, (Polynomial.mem_nthRootsFinset (by omega) 1).mpr ?_⟩
      · intro hst
        have hst' := congrArg (starRingEnd ℂ) hst
        simp only [starRingEnd_self_apply, map_one] at hst'
        exact hmem.1 hst'
      · rw [← map_pow, hpow, map_one]⟩
    let conjEquiv : S ≃ S :=
      { toFun := conjS
        invFun := conjS
        left_inv := fun ⟨ε, _⟩ ↦ Subtype.ext (starRingEnd_self_apply ε)
        right_inv := fun ⟨ε, _⟩ ↦ Subtype.ext (starRingEnd_self_apply ε) }
    have hsum_neg : w.im = -w.im := by
      calc w.im = ∑ ε ∈ S, (Complex.log (1 - ε)).im := by simp [w, Complex.im_sum]
        _ = ∑ ε : S, (Complex.log (1 - ε.1)).im :=
            (Finset.sum_coe_sort S (fun ε ↦ (Complex.log (1 - ε)).im)).symm
        _ = ∑ ε : S, (Complex.log (1 - (conjEquiv ε).1)).im :=
            (Equiv.sum_comp conjEquiv _).symm
        _ = ∑ ε : S, -(Complex.log (1 - ε.1)).im := by
            refine Finset.sum_congr rfl fun ⟨ε, hε⟩ _ ↦ ?_
            have harg : (1 - ε).arg ≠ Real.pi := by
              intro hp
              have hre := (Complex.arg_eq_pi_iff.mp hp).1
              linarith [hre_pos ε hε]
            have h1 : 1 - starRingEnd ℂ ε = starRingEnd ℂ (1 - ε) := by
              rw [map_sub, map_one]
            change (Complex.log (1 - starRingEnd ℂ ε)).im = _
            rw [h1, Complex.log_conj _ harg, Complex.conj_im]
        _ = -w.im := by
            rw [Finset.sum_neg_distrib, Finset.sum_coe_sort S (fun ε ↦ (Complex.log (1 - ε)).im)]
            simp [w, Complex.im_sum]
    linarith
  have hw_real : w = ((w.re : ℝ) : ℂ) := Complex.ext rfl (by simp [him_zero])
  have hexp_real : Real.exp w.re = (N : ℝ) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_exp, ← hw_real, hexp, Complex.ofReal_natCast]
  have hre_log : w.re = Real.log N := by
    rw [← hexp_real, Real.log_exp]
  rw [← hre_log, ← hw_real]

/-- For $N \ge 2$, $\log N$ lies in `cyclotomicMZVSpace N` (`main.tex` v2, line 814). -/
theorem log_nat_mem_cyclotomicMZVSpace {N : ℕ} (hN : 2 ≤ N) :
    ((Real.log N : ℝ) : ℂ) ∈ cyclotomicMZVSpace N := by
  rw [log_nat_eq_neg_sum_cyclotomicMZV hN]
  refine Submodule.neg_mem _ (Submodule.sum_mem _ fun ε hε ↦ ?_)
  have hmem := Finset.mem_erase.mp hε
  have hpow := (Polynomial.mem_nthRootsFinset (by omega) 1).mp hmem.2
  exact cyclotomicMZV_mem_cyclotomicMZVSpace rfl
    (fun c hc ↦ by simp only [List.mem_singleton] at hc; omega)
    (fun z hz ↦ by rcases List.mem_singleton.mp hz with rfl; exact hpow)
    (Or.inr (by simp [hmem.1]))

/-- For $N \ge 2$, $\log N$ lies in `cyclotomicMZVSubalgebra N`. -/
theorem log_nat_mem_cyclotomicMZVSubalgebra {N : ℕ} (hN : 2 ≤ N) :
    ((Real.log N : ℝ) : ℂ) ∈ cyclotomicMZVSubalgebra N :=
  cyclotomicMZVSpace_le_cyclotomicMZVSubalgebra N (log_nat_mem_cyclotomicMZVSpace hN)

/-- $\log 2$ belongs to both $\mathcal{Z}^{\mathcal{C}}$ and the level-$2$ cyclotomic MZV space
(`main.tex` v2, lines 809, 816). -/
theorem log_two_mem_contMZVSpace_and_cyclotomicMZVSpace :
    Real.log 2 ∈ contMZVSpace ∧ ((Real.log 2 : ℝ) : ℂ) ∈ cyclotomicMZVSpace 2 :=
  ⟨log_two_mem_contMZVSpace, by simpa using log_nat_mem_cyclotomicMZVSpace (N := 2) le_rfl⟩

/-- $\log 3$ belongs to both $\mathcal{Z}^{\mathcal{C}}$ and the level-$3$ cyclotomic MZV space
(`main.tex` v2, line 816). -/
theorem log_three_mem_contMZVSpace_and_cyclotomicMZVSpace :
    Real.log 3 ∈ contMZVSpace ∧ ((Real.log 3 : ℝ) : ℂ) ∈ cyclotomicMZVSpace 3 :=
  ⟨log_three_mem_contMZVSpace, by simpa using log_nat_mem_cyclotomicMZVSpace (N := 3) (by decide)⟩

end CyclotomicMZVs

end Papers.arxiv_2111_15062
