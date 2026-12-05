module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinming Wen, Xiao Wen Chang, "On the
   Success Probability of Three Detectors for the Box-Constrained Integer Linear Model",
   arXiv:2108.00492 (v1), https://arxiv.org/abs/2108.00492. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Data.Matrix.Block
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Shifted Gaussian Integral Inequality for Triangular Matrices

We formalize the multidimensional Gaussian box-integral inequality (Lemma 1 and Appendix D of
Wen--Chang, `arXiv:2108.00492v1`): for any upper triangular matrix $U \in \mathbb{R}^{n \times n}$
with positive diagonal entries and any symmetric coordinate intervals $[-a_i, a_i]$ with
$a_i \in (0, \infty]$,
$$
  \int_{-a_n}^{a_n} \cdots \int_{-a_1}^{a_1} \exp\!\left(-\|U\xi\|_2^2\right)
    \mathrm{d}\xi_1 \cdots \mathrm{d}\xi_n
  \le \prod_{i=1}^n \int_{-a_i}^{a_i} \exp\!\left(-u_{ii}^2 t^2\right)\mathrm{d}t,
$$
together with its one-dimensional shifted Gaussian integral inequality, binary-choice interval
specialization, finite-box specialization, and lower triangular companion.

## Main declarations

- `Papers.arxiv_2108_00492.symmERealInterval`: the symmetric interval
  $\{t \in \mathbb{R} \mid |t| \le a\}$ for $a \in \overline{\mathbb{R}}$, equal to $[-r, r]$ for
  finite $a = r$ and $\mathbb{R}$ for $a = \infty$.
- `Papers.arxiv_2108_00492.symmChoiceInterval`: the binary-choice symmetric interval
  ($[-a, a]$ when `b = true`, $\mathbb{R}$ when `b = false`).
- `Papers.arxiv_2108_00492.integral_Icc_exp_neg_mul_sq_add_le`: one-dimensional shifted Gaussian
  integral inequality on $[-a, a]$.
- `Papers.arxiv_2108_00492.integral_univ_exp_neg_mul_sq_add_eq`: translation invariance of the
  full-line Gaussian integral.
- `Papers.arxiv_2108_00492.integral_symmERealInterval_exp_neg_mul_sq_add_le`: unified
  one-dimensional shifted Gaussian integral inequality on `symmERealInterval a`.
- `Papers.arxiv_2108_00492.integral_exp_neg_norm_upperTriangular_le_prod_ereal`: Lemma 1 for
  upper triangular matrices over `symmERealInterval` boxes.
- `Papers.arxiv_2108_00492.integral_exp_neg_norm_upperTriangular_le_prod_choice`: binary-choice
  specialization of Lemma 1 for upper triangular matrices.
- `Papers.arxiv_2108_00492.integral_exp_neg_norm_upperTriangular_le_prod_Icc`: finite-box
  specialization of Lemma 1 for upper triangular matrices.
- `Papers.arxiv_2108_00492.integral_exp_neg_norm_lowerTriangular_le_prod_ereal`: lower triangular
  companion of Lemma 1 over `symmERealInterval` boxes.
- `Papers.arxiv_2108_00492.integral_exp_neg_norm_lowerTriangular_le_prod_choice`: binary-choice
  specialization of the lower triangular companion.

## Source correspondence

- Paper: Jinming Wen and Xiao-Wen Chang, *"On the Success Probability of Three Detectors for the
  Box-Constrained Integer Linear Model"*, `arXiv:2108.00492v1`
  (`TCOM-TPS-20-1582.tex`)
  - Lemma 1 (`\label{l:integralineq1}`, `\eqref{e:integralineq1}`):
    `Papers.arxiv_2108_00492.integral_exp_neg_norm_upperTriangular_le_prod_ereal`,
    `Papers.arxiv_2108_00492.integral_exp_neg_norm_upperTriangular_le_prod_choice`,
    `Papers.arxiv_2108_00492.integral_exp_neg_norm_upperTriangular_le_prod_Icc`,
    `Papers.arxiv_2108_00492.integral_exp_neg_norm_lowerTriangular_le_prod_ereal`,
    `Papers.arxiv_2108_00492.integral_exp_neg_norm_lowerTriangular_le_prod_choice`
  - Appendix D (`\label{ss:pfintegralineq1}`, `\eqref{e:Gaussianine}`):
    `Papers.arxiv_2108_00492.integral_Icc_exp_neg_mul_sq_add_le`,
    `Papers.arxiv_2108_00492.integral_univ_exp_neg_mul_sq_add_eq`,
    `Papers.arxiv_2108_00492.integral_symmERealInterval_exp_neg_mul_sq_add_le`
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Set
open scoped ENNReal

namespace Papers.arxiv_2108_00492

/-! ### Symmetric Intervals -/

/-- The symmetric interval $\{t \in \mathbb{R} \mid |t| \le a\}$ associated with an extended real
radius $a \in \overline{\mathbb{R}}$, yielding $[-r, r]$ for finite $a = r$ and $\mathbb{R}$ for
$a = \top$. -/
def symmERealInterval (a : EReal) : Set ℝ :=
  {t : ℝ | (↑|t| : EReal) ≤ a}

theorem symmERealInterval_def (a : EReal) :
    symmERealInterval a = {t : ℝ | (↑|t| : EReal) ≤ a} :=
  rfl

@[simp, grind =]
theorem mem_symmERealInterval_iff {a : EReal} {t : ℝ} :
    t ∈ symmERealInterval a ↔ (↑|t| : EReal) ≤ a :=
  Iff.rfl

@[simp]
theorem symmERealInterval_coe (r : ℝ) :
    symmERealInterval (r : EReal) = Set.Icc (-r) r := by
  ext t
  simp [symmERealInterval, abs_le]

@[simp]
theorem symmERealInterval_top :
    symmERealInterval ⊤ = Set.univ := by
  ext t
  simp [symmERealInterval]

@[simp]
theorem symmERealInterval_bot :
    symmERealInterval ⊥ = ∅ := by
  ext t
  simp [symmERealInterval]

/-- For every $a \in \overline{\mathbb{R}}$, `symmERealInterval a` is measurable. -/
theorem measurableSet_symmERealInterval (a : EReal) :
    MeasurableSet (symmERealInterval a) := by
  induction a using EReal.rec with
  | bot => simp
  | coe r => simp [measurableSet_Icc]
  | top => simp

/-- The binary-choice symmetric interval equal to $[-a, a]$ when `b = true` and $\mathbb{R}$ when
`b = false`. -/
def symmChoiceInterval (a : ℝ) (b : Bool) : Set ℝ :=
  if b then Set.Icc (-a) a else Set.univ

theorem symmChoiceInterval_def (a : ℝ) (b : Bool) :
    symmChoiceInterval a b = if b then Set.Icc (-a) a else Set.univ :=
  rfl

@[simp]
theorem symmChoiceInterval_true (a : ℝ) :
    symmChoiceInterval a true = Set.Icc (-a) a :=
  rfl

@[simp]
theorem symmChoiceInterval_false (a : ℝ) :
    symmChoiceInterval a false = Set.univ :=
  rfl

/-- `symmChoiceInterval a b` coincides with `symmERealInterval` at radius `(a : EReal)` when
`b = true` and `⊤` when `b = false`. -/
theorem symmChoiceInterval_eq_symmERealInterval (a : ℝ) (b : Bool) :
    symmChoiceInterval a b = symmERealInterval (if b then (a : EReal) else ⊤) := by
  cases b <;> simp

/-- For every $a \in \mathbb{R}$ and $b \in \mathrm{Bool}$, `symmChoiceInterval a b` is
measurable. -/
theorem measurableSet_symmChoiceInterval (a : ℝ) (b : Bool) :
    MeasurableSet (symmChoiceInterval a b) := by
  cases b <;> simp [measurableSet_Icc]

/-! ### One-Dimensional Shifted Gaussian Integral Inequality -/

private lemma integral_Icc_exp_neg_mul_sq_add_le_of_nonneg (u : ℝ) {a : ℝ} (ha : 0 ≤ a)
    {c : ℝ} (hc : 0 ≤ c) :
    (∫ t in Set.Icc (-a) a, Real.exp (-(u ^ 2 * (t + c) ^ 2))) ≤
      ∫ t in Set.Icc (-a) a, Real.exp (-(u ^ 2 * t ^ 2)) := by
  let f : ℝ → ℝ := fun x ↦ Real.exp (-(u ^ 2 * x ^ 2))
  have hf_cont : Continuous f := by unfold f; fun_prop
  have hf_int : ∀ p q : ℝ, IntervalIntegrable f volume p q :=
    fun p q ↦ hf_cont.intervalIntegrable p q
  have hmono : (∫ t in (0 : ℝ)..c, f (t + a)) ≤ ∫ t in (0 : ℝ)..c, f (t + -a) := by
    refine intervalIntegral.integral_mono_on hc
      ((hf_cont.comp (by fun_prop)).intervalIntegrable _ _)
      ((hf_cont.comp (by fun_prop)).intervalIntegrable _ _) fun t ht ↦ ?_
    have hprod : 0 ≤ 4 * u ^ 2 * a * t :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg u)) ha) ht.1
    exact Real.exp_le_exp.mpr (by linarith)
  rw [intervalIntegral.integral_comp_add_right, zero_add] at hmono
  have hshift_neg : (∫ t in (0 : ℝ)..c, f (t + -a)) = ∫ x in (-a)..(c + -a), f x := by
    simp [zero_add]
  rw [hshift_neg] at hmono
  have hshift_main : (∫ t in (-a)..a, f (t + c)) = ∫ x in (-a + c)..(a + c), f x :=
    intervalIntegral.integral_comp_add_right f c (a := -a) (b := a)
  have hadj₁ : (∫ x in (-a)..a, f x) + (∫ x in a..(a + c), f x) = ∫ x in (-a)..(a + c), f x :=
    intervalIntegral.integral_add_adjacent_intervals (hf_int (-a) a) (hf_int a (a + c))
  have hadj₂ : (∫ x in (-a)..(-a + c), f x) + (∫ x in (-a + c)..(a + c), f x) =
      ∫ x in (-a)..(a + c), f x :=
    intervalIntegral.integral_add_adjacent_intervals (hf_int (-a) (-a + c))
      (hf_int (-a + c) (a + c))
  have hca : c + a = a + c := add_comm c a
  have hcna : c + -a = -a + c := add_comm c (-a)
  rw [hca, hcna] at hmono
  have hle_ivl : (∫ t in (-a)..a, f (t + c)) ≤ ∫ x in (-a)..a, f x := by
    linarith
  have ha_le : -a ≤ a := by linarith
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le ha_le, ← intervalIntegral.integral_of_le ha_le]
  exact hle_ivl

/-- **One-dimensional shifted Gaussian integral inequality** on a symmetric compact interval
$[-a, a]$ ($a \ge 0$): shifting the center of $\exp(-u^2 t^2)$ by any $c \in \mathbb{R}$ cannot
increase its integral over $[-a, a]$. -/
theorem integral_Icc_exp_neg_mul_sq_add_le (u : ℝ) {a : ℝ} (ha : 0 ≤ a) (c : ℝ) :
    (∫ t in Set.Icc (-a) a, Real.exp (-(u ^ 2 * (t + c) ^ 2))) ≤
      ∫ t in Set.Icc (-a) a, Real.exp (-(u ^ 2 * t ^ 2)) := by
  rcases le_total 0 c with hc | hc
  · exact integral_Icc_exp_neg_mul_sq_add_le_of_nonneg u ha hc
  · have hneg_c : 0 ≤ -c := neg_nonneg.mpr hc
    have hsymm : (∫ t in Set.Icc (-a) a, Real.exp (-(u ^ 2 * (t + c) ^ 2))) =
        ∫ t in Set.Icc (-a) a, Real.exp (-(u ^ 2 * (t + -c) ^ 2)) := by
      have ha_le : -a ≤ a := by linarith
      have hcomp :=
        intervalIntegral.integral_comp_neg (fun t ↦ Real.exp (-(u ^ 2 * (t + -c) ^ 2)))
          (a := -a) (b := a)
      rw [neg_neg] at hcomp
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le ha_le, ← intervalIntegral.integral_of_le ha_le, ← hcomp]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      congr 1
      ring
    rw [hsymm]
    exact integral_Icc_exp_neg_mul_sq_add_le_of_nonneg u ha hneg_c

/-- Translation invariance of the one-dimensional Gaussian integral over $\mathbb{R}$. -/
theorem integral_univ_exp_neg_mul_sq_add_eq (u c : ℝ) :
    (∫ t in (Set.univ : Set ℝ), Real.exp (-(u ^ 2 * (t + c) ^ 2))) =
      ∫ t in (Set.univ : Set ℝ), Real.exp (-(u ^ 2 * t ^ 2)) := by
  simp only [Measure.restrict_univ]
  exact integral_add_right_eq_self (fun t : ℝ ↦ Real.exp (-(u ^ 2 * t ^ 2))) c

/-- **Unified one-dimensional shifted Gaussian integral inequality** over `symmERealInterval a`
for any $a \in \overline{\mathbb{R}}$ with $0 \le a$. -/
theorem integral_symmERealInterval_exp_neg_mul_sq_add_le (u : ℝ) {a : EReal} (ha : 0 ≤ a)
    (c : ℝ) :
    (∫ t in symmERealInterval a, Real.exp (-(u ^ 2 * (t + c) ^ 2))) ≤
      ∫ t in symmERealInterval a, Real.exp (-(u ^ 2 * t ^ 2)) := by
  induction a using EReal.rec with
  | bot => exact absurd ha (not_le_of_gt EReal.bot_lt_zero)
  | coe r =>
    simp only [symmERealInterval_coe]
    exact integral_Icc_exp_neg_mul_sq_add_le u (EReal.coe_nonneg.mp ha) c
  | top =>
    simp only [symmERealInterval_top]
    exact (integral_univ_exp_neg_mul_sq_add_eq u c).le

/-! ### Multidimensional Upper Triangular Gaussian Box-Integral Inequality (Lemma 1) -/

private lemma integrableOn_symmERealInterval_exp_neg_mul_sq_add {u : ℝ} (hu : 0 < u)
    (a : EReal) (c : ℝ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-(u ^ 2 * (t + c) ^ 2))) (symmERealInterval a) volume := by
  simpa only [neg_mul] using
    ((integrable_exp_neg_mul_sq (sq_pos_of_pos hu)).comp_add_right c).integrableOn

private lemma setLIntegral_symmERealInterval_exp_neg_mul_sq_add_le {u : ℝ} (hu : 0 < u)
    {a : EReal} (ha : 0 ≤ a) (c : ℝ) :
    (∫⁻ t in symmERealInterval a, ENNReal.ofReal (Real.exp (-(u ^ 2 * (t + c) ^ 2)))) ≤
      ∫⁻ t in symmERealInterval a, ENNReal.ofReal (Real.exp (-(u ^ 2 * t ^ 2))) := by
  have hint_c := integrableOn_symmERealInterval_exp_neg_mul_sq_add hu a c
  have hint_0 : IntegrableOn (fun t : ℝ ↦ Real.exp (-(u ^ 2 * t ^ 2)))
      (symmERealInterval a) volume := by
    simpa using integrableOn_symmERealInterval_exp_neg_mul_sq_add hu a 0
  rw [← ofReal_integral_eq_lintegral_ofReal hint_c (.of_forall fun _ ↦ Real.exp_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hint_0 (.of_forall fun _ ↦ Real.exp_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (integral_symmERealInterval_exp_neg_mul_sq_add_le u ha c)

private lemma setLIntegral_symmERealInterval_exp_neg_mul_sq_ne_top {u : ℝ} (hu : 0 < u)
    (a : EReal) :
    (∫⁻ t in symmERealInterval a, ENNReal.ofReal (Real.exp (-(u ^ 2 * t ^ 2)))) ≠ ⊤ := by
  have hint : IntegrableOn (fun t : ℝ ↦ Real.exp (-(u ^ 2 * t ^ 2)))
      (symmERealInterval a) volume := by
    simpa using integrableOn_symmERealInterval_exp_neg_mul_sq_add hu a 0
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ Real.exp_nonneg _)]
  exact ENNReal.ofReal_ne_top

private lemma piFinSuccAbove_zero_symm_eq_cons {m : ℕ} (t : ℝ) (η : Fin m → ℝ) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm (t, η) =
      Fin.cons t η := by
  ext i
  refine Fin.cases ?_ ?_ i
  · simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
  · intro j
    simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]

private lemma norm_sq_upperTriangular_cons {m : ℕ}
    {U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hU_tri : U.BlockTriangular id)
    (hU0 : U 0 0 ≠ 0) (t : ℝ) (η : Fin m → ℝ) :
    let U_tail : Matrix (Fin m) (Fin m) ℝ := U.submatrix Fin.succ Fin.succ
    let c : ℝ := (U 0 0)⁻¹ * ∑ j : Fin m, U 0 j.succ * η j
    ‖WithLp.toLp 2 (U *ᵥ (Fin.cons t η : Fin (m + 1) → ℝ))‖ ^ 2 =
      U 0 0 ^ 2 * (t + c) ^ 2 + ‖WithLp.toLp 2 (U_tail *ᵥ η)‖ ^ 2 := by
  intro U_tail c
  let ξ : Fin (m + 1) → ℝ := Fin.cons t η
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
  simp only [Real.norm_eq_abs, sq_abs]
  congr 1
  · have h0 : (U *ᵥ ξ) 0 = U 0 0 * (t + c) := by
      simp only [mulVec, dotProduct, Fin.sum_univ_succ, ξ, Fin.cons_zero, Fin.cons_succ, c]
      rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hU0, one_mul]
    rw [h0, mul_pow]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : (U *ᵥ ξ) i.succ = (U_tail *ᵥ η) i := by
      simp only [mulVec, dotProduct, Fin.sum_univ_succ, ξ, Fin.cons_zero, Fin.cons_succ,
        U_tail, submatrix_apply]
      have hzero : U i.succ 0 = 0 := hU_tri (Fin.succ_pos i)
      rw [hzero, zero_mul, zero_add]
    rw [hi]

private lemma lintegral_exp_neg_norm_upperTriangular_le_prod_ereal :
    ∀ {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ},
      U.BlockTriangular id → (∀ i, 0 < U i i) →
      ∀ {a : Fin n → EReal}, (∀ i, 0 < a i) →
        (∫⁻ ξ in Set.pi Set.univ (fun i ↦ symmERealInterval (a i)),
            ENNReal.ofReal (Real.exp (-‖WithLp.toLp 2 (U *ᵥ ξ)‖ ^ 2))) ≤
          ∏ i : Fin n, ∫⁻ t in symmERealInterval (a i),
            ENNReal.ofReal (Real.exp (-(U i i ^ 2 * t ^ 2)))
  | 0, U, _, _, a, _ => by
    have hset : Set.pi Set.univ (fun i : Fin 0 ↦ symmERealInterval (a i)) = Set.univ := by
      ext ξ
      simp
    have hfn : (fun ξ : Fin 0 → ℝ ↦
        ENNReal.ofReal (Real.exp (-‖WithLp.toLp 2 (U *ᵥ ξ)‖ ^ 2))) = fun _ ↦ 1 := by
      ext ξ
      rw [PiLp.norm_sq_eq_of_L2]
      simp
    have hvol : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
      rw [volume_pi, Measure.pi_univ]
      simp
    rw [hset, hfn]
    simp [hvol]
  | m + 1, U, hU_tri, hU_diag, a, ha => by
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm
    have hpres : MeasurePreserving e volume volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm
    let S : Set (Fin (m + 1) → ℝ) := Set.pi Set.univ (fun i ↦ symmERealInterval (a i))
    let S₀ : Set ℝ := symmERealInterval (a 0)
    let S_tail : Set (Fin m → ℝ) :=
      Set.pi Set.univ (fun i : Fin m ↦ symmERealInterval (a i.succ))
    have hpre : e ⁻¹' S = S₀ ×ˢ S_tail := by
      ext ⟨t, η⟩
      simp only [mem_preimage, S, mem_univ_pi, Fin.forall_fin_succ, e,
        piFinSuccAbove_zero_symm_eq_cons, Fin.cons_zero, Fin.cons_succ, mem_prod, S₀, S_tail]
    let g : (Fin (m + 1) → ℝ) → ℝ≥0∞ :=
      fun ξ ↦ ENNReal.ofReal (Real.exp (-‖WithLp.toLp 2 (U *ᵥ ξ)‖ ^ 2))
    have hg_meas : Measurable g := by unfold g; fun_prop
    have hchg : (∫⁻ ξ in S, g ξ) = ∫⁻ p in S₀ ×ˢ S_tail, g (e p) := by
      rw [← hpres.setLIntegral_comp_preimage_emb e.measurableEmbedding g S, hpre]
    let U_tail : Matrix (Fin m) (Fin m) ℝ := U.submatrix Fin.succ Fin.succ
    have hUtail_tri : U_tail.BlockTriangular id := fun i j hij ↦
      hU_tri (Fin.succ_lt_succ_iff.mpr hij)
    have hUtail_diag : ∀ i : Fin m, 0 < U_tail i i := fun i ↦ hU_diag i.succ
    have ha_tail : ∀ i : Fin m, 0 < a i.succ := fun i ↦ ha i.succ
    have hprod_split : (∫⁻ p in S₀ ×ˢ S_tail, g (e p)) =
        ∫⁻ η in S_tail, ∫⁻ t in S₀, g (e (t, η)) := by
      rw [Measure.volume_eq_prod]
      exact setLIntegral_prod_symm (fun p ↦ g (e p)) (hg_meas.comp e.measurable).aemeasurable
    rw [hchg, hprod_split, Fin.prod_univ_succ]
    have hinner_le : ∀ η : Fin m → ℝ,
        (∫⁻ t in S₀, g (e (t, η))) ≤
          (∫⁻ t in S₀, ENNReal.ofReal (Real.exp (-(U 0 0 ^ 2 * t ^ 2)))) *
            ENNReal.ofReal (Real.exp (-‖WithLp.toLp 2 (U_tail *ᵥ η)‖ ^ 2)) := fun η ↦ by
      let c : ℝ := (U 0 0)⁻¹ * ∑ j : Fin m, U 0 j.succ * η j
      have hfactor : ∀ t : ℝ, g (e (t, η)) =
          ENNReal.ofReal (Real.exp (-(U 0 0 ^ 2 * (t + c) ^ 2))) *
            ENNReal.ofReal (Real.exp (-‖WithLp.toLp 2 (U_tail *ᵥ η)‖ ^ 2)) := fun t ↦ by
        simp only [g, e, piFinSuccAbove_zero_symm_eq_cons]
        rw [norm_sq_upperTriangular_cons hU_tri (hU_diag 0).ne' t η,
          neg_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
      simp_rw [hfactor]
      rw [lintegral_mul_const _ (by fun_prop)]
      exact mul_le_mul_left
        (setLIntegral_symmERealInterval_exp_neg_mul_sq_add_le (hU_diag 0) (ha 0).le c) _
    calc
      (∫⁻ η in S_tail, ∫⁻ t in S₀, g (e (t, η)))
          ≤ ∫⁻ η in S_tail,
              (∫⁻ t in S₀, ENNReal.ofReal (Real.exp (-(U 0 0 ^ 2 * t ^ 2)))) *
                ENNReal.ofReal (Real.exp (-‖WithLp.toLp 2 (U_tail *ᵥ η)‖ ^ 2)) :=
        lintegral_mono hinner_le
      _ = (∫⁻ t in S₀, ENNReal.ofReal (Real.exp (-(U 0 0 ^ 2 * t ^ 2)))) *
            ∫⁻ η in S_tail, ENNReal.ofReal (Real.exp (-‖WithLp.toLp 2 (U_tail *ᵥ η)‖ ^ 2)) :=
        lintegral_const_mul _ (by fun_prop)
      _ ≤ (∫⁻ t in S₀, ENNReal.ofReal (Real.exp (-(U 0 0 ^ 2 * t ^ 2)))) *
            ∏ i : Fin m, ∫⁻ t in symmERealInterval (a i.succ),
              ENNReal.ofReal (Real.exp (-(U_tail i i ^ 2 * t ^ 2))) :=
        mul_le_mul_right
          (lintegral_exp_neg_norm_upperTriangular_le_prod_ereal hUtail_tri hUtail_diag ha_tail) _

/-- **Multidimensional Gaussian integral inequality for upper triangular matrices** over
`symmERealInterval` boxes: if $U \in \mathbb{R}^{n \times n}$ is upper triangular with positive
diagonal entries and $a_i > 0$ in $\overline{\mathbb{R}}$ for every $i$, then
$\int_{\prod_i [-a_i, a_i]} \exp(-\|U\xi\|_2^2)\,\mathrm{d}\xi \le
\prod_i \int_{-a_i}^{a_i} \exp(-u_{ii}^2 t^2)\,\mathrm{d}t$. -/
theorem integral_exp_neg_norm_upperTriangular_le_prod_ereal {n : ℕ}
    {U : Matrix (Fin n) (Fin n) ℝ} (hU_tri : U.BlockTriangular id) (hU_diag : ∀ i, 0 < U i i)
    {a : Fin n → EReal} (ha : ∀ i, 0 < a i) :
    (∫ ξ in Set.pi Set.univ (fun i => symmERealInterval (a i)),
        Real.exp (-‖WithLp.toLp 2 (U *ᵥ ξ)‖ ^ 2)) ≤
      ∏ i : Fin n, ∫ t in symmERealInterval (a i), Real.exp (-(U i i ^ 2 * t ^ 2)) := by
  have hle := lintegral_exp_neg_norm_upperTriangular_le_prod_ereal hU_tri hU_diag ha
  have hne_top : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      (∫⁻ t in symmERealInterval (a i),
        ENNReal.ofReal (Real.exp (-(U i i ^ 2 * t ^ 2)))) ≠ ⊤ :=
    fun i _ ↦ setLIntegral_symmERealInterval_exp_neg_mul_sq_ne_top (hU_diag i) (a i)
  have hprod_ne_top : (∏ i : Fin n, ∫⁻ t in symmERealInterval (a i),
      ENNReal.ofReal (Real.exp (-(U i i ^ 2 * t ^ 2)))) ≠ ⊤ :=
    ENNReal.prod_ne_top hne_top
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ Real.exp_nonneg _) (by fun_prop)]
  have hrhs : (∏ i : Fin n, ∫ t in symmERealInterval (a i), Real.exp (-(U i i ^ 2 * t ^ 2))) =
      (∏ i : Fin n, ∫⁻ t in symmERealInterval (a i),
        ENNReal.ofReal (Real.exp (-(U i i ^ 2 * t ^ 2)))).toReal := by
    rw [ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ Real.exp_nonneg _) (by fun_prop)
  rw [hrhs]
  exact ENNReal.toReal_mono hprod_ne_top hle

/-- **Binary-choice specialization of the upper triangular Gaussian integral inequality** over
`symmChoiceInterval` boxes. -/
theorem integral_exp_neg_norm_upperTriangular_le_prod_choice {n : ℕ}
    {U : Matrix (Fin n) (Fin n) ℝ} (hU_tri : U.BlockTriangular id) (hU_diag : ∀ i, 0 < U i i)
    {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) (b : Fin n → Bool) :
    (∫ ξ in Set.pi Set.univ (fun i => symmChoiceInterval (a i) (b i)),
        Real.exp (-‖WithLp.toLp 2 (U *ᵥ ξ)‖ ^ 2)) ≤
      ∏ i : Fin n, ∫ t in symmChoiceInterval (a i) (b i), Real.exp (-(U i i ^ 2 * t ^ 2)) := by
  let aE : Fin n → EReal := fun i ↦ if b i then (a i : EReal) else ⊤
  have haE : ∀ i, 0 < aE i := fun i ↦ by
    dsimp [aE]
    split_ifs
    · exact EReal.coe_pos.mpr (ha i)
    · exact EReal.zero_lt_top
  simp_rw [symmChoiceInterval_eq_symmERealInterval]
  exact integral_exp_neg_norm_upperTriangular_le_prod_ereal hU_tri hU_diag haE

/-- **Finite-box specialization of the upper triangular Gaussian integral inequality** over
$\prod_{i=1}^n [-a_i, a_i]$. -/
theorem integral_exp_neg_norm_upperTriangular_le_prod_Icc {n : ℕ}
    {U : Matrix (Fin n) (Fin n) ℝ} (hU_tri : U.BlockTriangular id) (hU_diag : ∀ i, 0 < U i i)
    {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) :
    (∫ ξ in Set.pi Set.univ (fun i => Set.Icc (-a i) (a i)),
        Real.exp (-‖WithLp.toLp 2 (U *ᵥ ξ)‖ ^ 2)) ≤
      ∏ i : Fin n, ∫ t in Set.Icc (-a i) (a i), Real.exp (-(U i i ^ 2 * t ^ 2)) := by
  simpa using integral_exp_neg_norm_upperTriangular_le_prod_choice hU_tri hU_diag ha (fun _ ↦ true)

/-! ### Lower Triangular Companion -/

/-- **Multidimensional Gaussian integral inequality for lower triangular matrices** over
`symmERealInterval` boxes: if $L \in \mathbb{R}^{n \times n}$ has upper triangular transpose
(`Lᵀ.BlockTriangular id`) and positive diagonal entries, and $a_i > 0$ in $\overline{\mathbb{R}}$
for every $i$, then
$\int_{\prod_i [-a_i, a_i]} \exp(-\|L\xi\|_2^2)\,\mathrm{d}\xi \le
\prod_i \int_{-a_i}^{a_i} \exp(-\ell_{ii}^2 t^2)\,\mathrm{d}t$. -/
theorem integral_exp_neg_norm_lowerTriangular_le_prod_ereal {n : ℕ}
    {L : Matrix (Fin n) (Fin n) ℝ} (hL_tri : Lᵀ.BlockTriangular id) (hL_diag : ∀ i, 0 < L i i)
    {a : Fin n → EReal} (ha : ∀ i, 0 < a i) :
    (∫ ξ in Set.pi Set.univ (fun i => symmERealInterval (a i)),
        Real.exp (-‖WithLp.toLp 2 (L *ᵥ ξ)‖ ^ 2)) ≤
      ∏ i : Fin n, ∫ t in symmERealInterval (a i), Real.exp (-(L i i ^ 2 * t ^ 2)) := by
  let σ : Fin n ≃ Fin n := Fin.revPerm
  let U : Matrix (Fin n) (Fin n) ℝ := L.submatrix σ σ
  have hU_tri : U.BlockTriangular id := fun i j hij ↦ by
    have hrev : σ i < σ j := Fin.rev_lt_rev.mpr hij
    simpa [U, transpose_apply] using hL_tri hrev
  have hU_diag : ∀ i, 0 < U i i := fun i ↦ hL_diag (σ i)
  have ha_σ : ∀ i, 0 < a (σ i) := fun i ↦ ha (σ i)
  have hupper := integral_exp_neg_norm_upperTriangular_le_prod_ereal hU_tri hU_diag ha_σ
  let e : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) := MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) σ
  have hpres : MeasurePreserving e volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin n ↦ ℝ) σ
  have he_apply : ∀ (η : Fin n → ℝ) (i : Fin n), e η (σ i) = η i := fun η i ↦
    MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ ↦ ℝ) σ η i
  have hpre : e ⁻¹' Set.pi Set.univ (fun i ↦ symmERealInterval (a i)) =
      Set.pi Set.univ (fun i ↦ symmERealInterval (a (σ i))) := by
    rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_preimage_univ_pi]
  have hnorm_eq : ∀ η : Fin n → ℝ,
      ‖WithLp.toLp 2 (L *ᵥ e η)‖ ^ 2 = ‖WithLp.toLp 2 (U *ᵥ η)‖ ^ 2 := fun η ↦ by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, ← σ.sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Real.norm_eq_abs, sq_abs]
    congr 1
    simp only [mulVec, dotProduct, U, submatrix_apply]
    rw [← σ.sum_comp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [he_apply]
  have hlhs : (∫ ξ in Set.pi Set.univ (fun i ↦ symmERealInterval (a i)),
        Real.exp (-‖WithLp.toLp 2 (L *ᵥ ξ)‖ ^ 2)) =
      ∫ η in Set.pi Set.univ (fun i ↦ symmERealInterval (a (σ i))),
        Real.exp (-‖WithLp.toLp 2 (U *ᵥ η)‖ ^ 2) := by
    rw [← hpres.setIntegral_preimage_emb e.measurableEmbedding, hpre]
    refine setIntegral_congr_fun
      (MeasurableSet.univ_pi fun i ↦ measurableSet_symmERealInterval (a (σ i))) fun η _ ↦ ?_
    simp only [hnorm_eq η]
  have hrhs : (∏ i : Fin n, ∫ t in symmERealInterval (a (σ i)),
        Real.exp (-(U i i ^ 2 * t ^ 2))) =
      ∏ i : Fin n, ∫ t in symmERealInterval (a i), Real.exp (-(L i i ^ 2 * t ^ 2)) :=
    σ.prod_comp (fun i : Fin n ↦
      ∫ t in symmERealInterval (a i), Real.exp (-(L i i ^ 2 * t ^ 2)))
  rw [hlhs, ← hrhs]
  exact hupper

/-- **Binary-choice specialization of the lower triangular Gaussian integral inequality** over
`symmChoiceInterval` boxes. -/
theorem integral_exp_neg_norm_lowerTriangular_le_prod_choice {n : ℕ}
    {L : Matrix (Fin n) (Fin n) ℝ} (hL_tri : Lᵀ.BlockTriangular id) (hL_diag : ∀ i, 0 < L i i)
    {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) (b : Fin n → Bool) :
    (∫ ξ in Set.pi Set.univ (fun i => symmChoiceInterval (a i) (b i)),
        Real.exp (-‖WithLp.toLp 2 (L *ᵥ ξ)‖ ^ 2)) ≤
      ∏ i : Fin n, ∫ t in symmChoiceInterval (a i) (b i), Real.exp (-(L i i ^ 2 * t ^ 2)) := by
  let aE : Fin n → EReal := fun i ↦ if b i then (a i : EReal) else ⊤
  have haE : ∀ i, 0 < aE i := fun i ↦ by
    dsimp [aE]
    split_ifs
    · exact EReal.coe_pos.mpr (ha i)
    · exact EReal.zero_lt_top
  simp_rw [symmChoiceInterval_eq_symmERealInterval]
  exact integral_exp_neg_norm_lowerTriangular_le_prod_ereal hL_tri hL_diag haE

end Papers.arxiv_2108_00492
