module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Cruz-Uribe, Michael Penrod, Scott
   Rodney, "Poincaré Inequalities and Neumann Problems for the Variable Exponent Setting",
   arXiv:2108.09514v1, https://arxiv.org/abs/2108.09514. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.MeasureTheory.Function.Holder

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Constant-Exponent Weighted Poincaré Average Equivalences (`arXiv:2108.09514v1`)

Formalization in Lean with standard Lean axioms of the constant-exponent weighted $L^p(v; E)$
seminorms, weighted integral averages, explicit comparison estimates between $v$-weighted,
$v^p$-weighted, and unweighted averages, and the counterexample to the uncorrected unweighted
average constant in Appendix A of David Cruz-Uribe, Michael Penrod, and Scott Rodney,
*Poincaré Inequalities and Neumann Problems for the Variable Exponent Setting*
(`arXiv:2108.09514v1`).

## Main declarations

- `Papers.arxiv_2108_09514.constWeight`, `Papers.arxiv_2108_09514.constWeightedLpNorm`,
  `Papers.arxiv_2108_09514.constWeightedAvg`: power weight $v^p$, weighted $L^p(v; E)$ seminorm,
  and weighted integral average $f_{E,v}$, together with nonnegativity, homogeneity, constant
  evaluation, and Minkowski subadditivity (`constWeightedLpNorm_add_le`,
  `constWeightedLpNorm_const`).
- `Papers.arxiv_2108_09514.constWeightedAvg_sub_pow_le`,
  `Papers.arxiv_2108_09514.norm_sub_weightedAvg_le_pow`: explicit bound comparing $f_{E, v^p}$
  and $f_{E, v}$ with constant $K_1 = |E|^{1 - 1/p} / v(E)$.
- `Papers.arxiv_2108_09514.constWeightedAvg_sub_pow_le_symm`,
  `Papers.arxiv_2108_09514.norm_sub_pow_le_two_mul`: symmetric comparison with constant
  $K_2 = (\int_E v^p)^{-1/p}$ yielding the factor-$2$ upper bound.
- `Papers.arxiv_2108_09514.norm_sub_weightedAvg_le_unweighted_sharp`: sharp repaired unweighted
  comparison bound with constant $K_3' = |E|^{1 - 1/p} (\int_E v^p)^{1/p} / v(E)$.
- `Papers.arxiv_2108_09514.norm_sub_unweighted_le_weightedAvg`: converse unweighted comparison
  under $v^{-1} \in L^{p/(p-1)}(E)$ with constant
  $K_4 = |E|^{-1} (\int_E v^{-p/(p-1)})^{1 - 1/p}$.
- `Papers.arxiv_2108_09514.constantExponent_poincare_equivalences`: full uniform-constant
  equivalence theorem bundling all three comparisons.
- `Papers.arxiv_2108_09514.appendixA_false_constant_counterexample`: explicit $1$-dimensional
  smooth counterexample refuting the uncorrected constant $K_3 = |E| / v(E)$.

## Source correspondence

- `main.tex` (`arXiv:2108.09514v1`):
  - Proposition 1.9 and Appendix A.

## Formalization Notes

- In Appendix A, the bound $\|f - f_{E,v}\|_{L^p(v;E)} \le
  (1 + K_3) \|f - f_E\|_{L^p(v;E)}$ states $K_3 = |E| / v(E)$, omitting the factor
  $(\int_E v^p)^{1/p}$ and writing $|E|$ in place of $|E|^{1 - 1/p}$. The sharp constant is
  $K_3' = |E|^{1 - 1/p} (\int_E v^p)^{1/p} / v(E)$ (`norm_sub_weightedAvg_le_unweighted_sharp`),
  and `appendixA_false_constant_counterexample` refutes $1 + |E| / v(E)$ on $(0, 1)$ for $p = 2$.
-/

@[expose] public section

namespace Papers.arxiv_2108_09514

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-! ### Constant-exponent weighted `L^p` seminorm and weighted average -/

section BasicDefs

/-- The constant-exponent power weight $w(x) = v(x)^p$ associated with a weight $v$ and
exponent $p$. -/
noncomputable def constWeight {n : ℕ} (p : ℝ)
    (v : EuclideanSpace ℝ (Fin n) → ℝ) : EuclideanSpace ℝ (Fin n) → ℝ :=
  fun x ↦ v x ^ p

/-- Definitional unfolding of `constWeight`. -/
theorem constWeight_def {n : ℕ} (p : ℝ) (v : EuclideanSpace ℝ (Fin n) → ℝ) :
    constWeight p v = fun x ↦ v x ^ p :=
  rfl

/-- Pointwise evaluation of `constWeight`. -/
@[simp, grind =]
theorem constWeight_apply {n : ℕ} (p : ℝ) (v : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    constWeight p v x = v x ^ p :=
  rfl

/-- The weighted constant-exponent $L^p(v; E)$ seminorm
$\|f\|_{L^p(v; E)} = \left(\int_E |f(x) v(x)|^p \, dx\right)^{1/p}$. -/
noncomputable def constWeightedLpNorm {n : ℕ} (p : ℝ)
    (E : Set (EuclideanSpace ℝ (Fin n)))
    (v f : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  (∫ x in E, |f x * v x| ^ p) ^ (1 / p)

/-- Definitional unfolding of `constWeightedLpNorm`. -/
theorem constWeightedLpNorm_def {n : ℕ} (p : ℝ)
    (E : Set (EuclideanSpace ℝ (Fin n)))
    (v f : EuclideanSpace ℝ (Fin n) → ℝ) :
    constWeightedLpNorm p E v f = (∫ x in E, |f x * v x| ^ p) ^ (1 / p) :=
  rfl

/-- The $v$-weighted integral average
$f_{E, v} = \left(\int_E v(x) \, dx\right)^{-1} \int_E f(x) v(x) \, dx$. -/
noncomputable def constWeightedAvg {n : ℕ}
    (E : Set (EuclideanSpace ℝ (Fin n)))
    (v f : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  (∫ x in E, v x)⁻¹ * ∫ x in E, f x * v x

/-- Definitional unfolding of `constWeightedAvg`. -/
theorem constWeightedAvg_def {n : ℕ}
    (E : Set (EuclideanSpace ℝ (Fin n)))
    (v f : EuclideanSpace ℝ (Fin n) → ℝ) :
    constWeightedAvg E v f = (∫ x in E, v x)⁻¹ * ∫ x in E, f x * v x :=
  rfl

/-- Nonnegativity of the weighted constant-exponent $L^p(v; E)$ seminorm. -/
theorem constWeightedLpNorm_nonneg {n : ℕ} (p : ℝ)
    (E : Set (EuclideanSpace ℝ (Fin n)))
    (v f : EuclideanSpace ℝ (Fin n) → ℝ) :
    0 ≤ constWeightedLpNorm p E v f := by
  rw [constWeightedLpNorm_def]
  exact Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p) _

/-- The weighted $L^p(v; E)$ seminorm of the zero function vanishes for positive $p$. -/
@[simp]
theorem constWeightedLpNorm_zero {n : ℕ} {p : ℝ} (hp : 0 < p)
    (E : Set (EuclideanSpace ℝ (Fin n)))
    (v : EuclideanSpace ℝ (Fin n) → ℝ) :
    constWeightedLpNorm p E v 0 = 0 := by
  rw [constWeightedLpNorm_def]
  simp [Real.zero_rpow hp.ne', Real.zero_rpow (inv_ne_zero hp.ne')]

/-- Negation invariance of the weighted $L^p(v; E)$ seminorm. -/
@[simp]
theorem constWeightedLpNorm_neg {n : ℕ} (p : ℝ)
    (E : Set (EuclideanSpace ℝ (Fin n)))
    (v f : EuclideanSpace ℝ (Fin n) → ℝ) :
    constWeightedLpNorm p E v (-f) = constWeightedLpNorm p E v f := by
  simp [constWeightedLpNorm_def, neg_mul, abs_neg]

/-- Symmetry of `constWeightedLpNorm p E v (f - g)`. -/
theorem constWeightedLpNorm_sub_comm {n : ℕ} (p : ℝ)
    (E : Set (EuclideanSpace ℝ (Fin n)))
    (v f g : EuclideanSpace ℝ (Fin n) → ℝ) :
    constWeightedLpNorm p E v (f - g) = constWeightedLpNorm p E v (g - f) := by
  rw [← constWeightedLpNorm_neg]
  simp [neg_sub]

/-- Positive homogeneity of the weighted $L^p(v; E)$ seminorm under scalar multiplication. -/
theorem constWeightedLpNorm_const_mul {n : ℕ} {p : ℝ} (hp : 0 < p)
    (E : Set (EuclideanSpace ℝ (Fin n)))
    (v f : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ) :
    constWeightedLpNorm p E v (fun x ↦ c * f x) = |c| * constWeightedLpNorm p E v f := by
  rw [constWeightedLpNorm_def, constWeightedLpNorm_def]
  have h_eq : (fun x ↦ |(c * f x) * v x| ^ p) = fun x ↦ |c| ^ p * |f x * v x| ^ p := by
    ext x
    rw [mul_assoc, abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg _)]
  rw [h_eq, integral_const_mul,
    Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) p)
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p),
    ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hp.ne', Real.rpow_one]

/-- Positive homogeneity of `constWeightedLpNorm` with respect to `•`. -/
theorem constWeightedLpNorm_smul {n : ℕ} {p : ℝ} (hp : 0 < p)
    (E : Set (EuclideanSpace ℝ (Fin n)))
    (v f : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ) :
    constWeightedLpNorm p E v (c • f) = |c| * constWeightedLpNorm p E v f :=
  constWeightedLpNorm_const_mul hp E v f c

/-- Weighted $L^p(v; E)$ seminorm of a constant function. -/
theorem constWeightedLpNorm_const {n : ℕ} {p : ℝ} (hp : 0 < p)
    (E : Set (EuclideanSpace ℝ (Fin n)))
    (v : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ) :
    constWeightedLpNorm p E v (fun _ ↦ c) = |c| * (∫ x in E, |v x| ^ p) ^ (1 / p) := by
  simpa [constWeightedLpNorm_def] using
    constWeightedLpNorm_const_mul hp E v (fun _ ↦ 1) c

/-- Weighted $L^p(v; E)$ seminorm of a constant function for an almost-everywhere nonnegative
weight $v$. -/
theorem constWeightedLpNorm_const_of_nonneg {n : ℕ} {p : ℝ} (hp : 0 < p)
    {E : Set (EuclideanSpace ℝ (Fin n))} {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv0 : 0 ≤ᵐ[volume.restrict E] v) (c : ℝ) :
    constWeightedLpNorm p E v (fun _ ↦ c) = |c| * (∫ x in E, v x ^ p) ^ (1 / p) := by
  rw [constWeightedLpNorm_const hp E v c]
  congr 2
  refine integral_congr_ae ?_
  filter_upwards [hv0] with x hx
  rw [abs_of_nonneg hx]

private lemma memLp_abs_of_integrableOn_rpow {n : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {E : Set (EuclideanSpace ℝ (Fin n))} {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh : IntegrableOn (fun x ↦ |h x| ^ p) E volume) :
    MemLp (fun x ↦ |h x|) (ENNReal.ofReal p) (volume.restrict E) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hmeas_pow : AEStronglyMeasurable (fun x ↦ |h x| ^ p) (volume.restrict E) :=
    hh.aestronglyMeasurable
  have hcont : Continuous (fun t : ℝ ↦ t ^ (1 / p)) :=
    continuous_id.rpow_const fun _ ↦ Or.inr (one_div_nonneg.mpr hp_pos.le)
  have hmeas_abs : AEStronglyMeasurable (fun x ↦ |h x|) (volume.restrict E) := by
    refine (hcont.comp_aestronglyMeasurable hmeas_pow).congr ?_
    refine Eventually.of_forall fun x ↦ ?_
    dsimp only [Function.comp_apply]
    rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  have hp0 : ENNReal.ofReal p ≠ 0 := by positivity
  have hptop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [← integrable_norm_rpow_iff hmeas_abs hp0 hptop, ENNReal.toReal_ofReal hp_pos.le]
  simpa only [IntegrableOn, Real.norm_eq_abs, abs_abs] using hh

/-- Minkowski's triangle inequality for the weighted constant-exponent $L^p(v; E)$ seminorm
when $1 \le p$. -/
theorem constWeightedLpNorm_add_le {n : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {E : Set (EuclideanSpace ℝ (Fin n))} {v f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IntegrableOn (fun x ↦ |f x * v x| ^ p) E volume)
    (hg : IntegrableOn (fun x ↦ |g x * v x| ^ p) E volume) :
    constWeightedLpNorm p E v (f + g) ≤
      constWeightedLpNorm p E v f + constWeightedLpNorm p E v g := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  by_cases hfg : IntegrableOn (fun x ↦ |(f x + g x) * v x| ^ p) E volume
  · let μ : Measure (EuclideanSpace ℝ (Fin n)) := volume.restrict E
    have hF : MemLp (fun x ↦ |f x * v x|) (ENNReal.ofReal p) μ :=
      memLp_abs_of_integrableOn_rpow hp hf
    have hG : MemLp (fun x ↦ |g x * v x|) (ENNReal.ofReal p) μ :=
      memLp_abs_of_integrableOn_rpow hp hg
    have hFG : MemLp (fun x ↦ |(f x + g x) * v x|) (ENNReal.ofReal p) μ :=
      memLp_abs_of_integrableOn_rpow hp hfg
    have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp
    have hp0 : ENNReal.ofReal p ≠ 0 := by positivity
    have hptop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
    have hmono : lpNorm (fun x ↦ |(f x + g x) * v x|) (ENNReal.ofReal p) μ ≤
        lpNorm ((fun x ↦ |f x * v x|) + (fun x ↦ |g x * v x|)) (ENNReal.ofReal p) μ := by
      refine lpNorm_mono_real (hF.add hG) fun x ↦ ?_
      rw [Real.norm_of_nonneg (abs_nonneg _), Pi.add_apply, add_mul]
      exact abs_add_le (f x * v x) (g x * v x)
    have htri : lpNorm ((fun x ↦ |f x * v x|) + (fun x ↦ |g x * v x|)) (ENNReal.ofReal p) μ ≤
        lpNorm (fun x ↦ |f x * v x|) (ENNReal.ofReal p) μ +
          lpNorm (fun x ↦ |g x * v x|) (ENNReal.ofReal p) μ :=
      lpNorm_add_le hF hp1
    have hle := hmono.trans htri
    rw [lpNorm_eq_integral_norm_rpow_toReal hp0 hptop hFG.aestronglyMeasurable,
      lpNorm_eq_integral_norm_rpow_toReal hp0 hptop hF.aestronglyMeasurable,
      lpNorm_eq_integral_norm_rpow_toReal hp0 hptop hG.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp_pos.le, ← one_div p] at hle
    simpa only [constWeightedLpNorm_def, Pi.add_apply, Real.norm_eq_abs, abs_abs] using hle
  · have hfg' : ¬ IntegrableOn (fun x ↦ |(f + g) x * v x| ^ p) E volume := hfg
    rw [constWeightedLpNorm_def, integral_undef hfg',
      Real.zero_rpow (one_div_ne_zero hp_pos.ne')]
    exact add_nonneg (constWeightedLpNorm_nonneg p E v f) (constWeightedLpNorm_nonneg p E v g)

/-- Subadditivity of `constWeightedLpNorm` under subtraction when $1 \le p$. -/
theorem constWeightedLpNorm_sub_le {n : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {E : Set (EuclideanSpace ℝ (Fin n))} {v f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IntegrableOn (fun x ↦ |f x * v x| ^ p) E volume)
    (hg : IntegrableOn (fun x ↦ |g x * v x| ^ p) E volume) :
    constWeightedLpNorm p E v (f - g) ≤
      constWeightedLpNorm p E v f + constWeightedLpNorm p E v g := by
  rw [sub_eq_add_neg]
  have hg_neg : IntegrableOn (fun x ↦ |(-g) x * v x| ^ p) E volume := by
    simpa only [Pi.neg_apply, neg_mul, abs_neg] using hg
  simpa only [constWeightedLpNorm_neg] using constWeightedLpNorm_add_le hp hf hg_neg

/-- The weighted average of a constant equals that constant whenever the weight has nonzero
integral. -/
theorem constWeightedAvg_const {n : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin n))} {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hvne : ∫ x in E, v x ≠ 0) (c : ℝ) :
    constWeightedAvg E v (fun _ ↦ c) = c := by
  rw [constWeightedAvg_def, integral_const_mul, mul_comm c, inv_mul_cancel_left₀ hvne]

/-- Shifting a function by a constant shifts its weighted average by the same constant. -/
theorem constWeightedAvg_sub_const {n : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin n))} {v f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : IntegrableOn v E volume)
    (hfv : IntegrableOn (fun x ↦ f x * v x) E volume)
    (hvne : ∫ x in E, v x ≠ 0) (c : ℝ) :
    constWeightedAvg E v (fun x ↦ f x - c) = constWeightedAvg E v f - c := by
  have hsub_int : ∫ x in E, (f x - c) * v x =
      (∫ x in E, f x * v x) - c * ∫ x in E, v x := by
    rw [← integral_const_mul c, ← integral_sub hfv (hv.const_mul c)]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ sub_mul (f x) c (v x))
  rw [constWeightedAvg_def, constWeightedAvg_def, hsub_int, mul_sub]
  congr 1
  field_simp [hvne]

end BasicDefs

/-! ### Weighted average comparison estimates and Proposition 1.9 equivalences -/

section ComparisonEstimates

private lemma holderConjugate_conj {p : ℝ} (hp : 1 < p) :
    p.HolderConjugate (p / (p - 1)) :=
  Real.HolderConjugate.conjExponent hp

private lemma one_div_conj {p : ℝ} (hp : 1 < p) :
    1 / (p / (p - 1)) = 1 - 1 / p := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  field_simp

private lemma isFiniteMeasure_restrict_of_isBounded {n : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin n))} (hEb : Bornology.IsBounded E) :
    IsFiniteMeasure (volume.restrict E) :=
  isFiniteMeasure_restrict.2 hEb.measure_lt_top.ne

private lemma memLp_of_integrableOn_abs_rpow {n : ℕ} {p : ℝ} (hp : 1 < p)
    {E : Set (EuclideanSpace ℝ (Fin n))} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hgm : AEStronglyMeasurable g (volume.restrict E))
    (hg : IntegrableOn (fun x ↦ |g x| ^ p) E volume) :
    MemLp g (ENNReal.ofReal p) (volume.restrict E) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp0 : ENNReal.ofReal p ≠ 0 := by positivity
  have hptop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [← integrable_norm_rpow_iff hgm hp0 hptop, ENNReal.toReal_ofReal hp_pos.le]
  simpa only [IntegrableOn, Real.norm_eq_abs] using hg

private lemma memLp_weight {n : ℕ} {p : ℝ} (hp : 1 < p)
    {E : Set (EuclideanSpace ℝ (Fin n))} {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hvm : AEStronglyMeasurable v (volume.restrict E))
    (hv0 : 0 ≤ᵐ[volume.restrict E] v)
    (hvp : IntegrableOn (fun x ↦ v x ^ p) E volume) :
    MemLp v (ENNReal.ofReal p) (volume.restrict E) := by
  refine memLp_of_integrableOn_abs_rpow hp hvm (hvp.congr ?_)
  filter_upwards [hv0] with x hx
  rw [abs_of_nonneg hx]

private lemma integrableOn_of_memLp {n : ℕ} {p : ℝ} (hp : 1 < p)
    {E : Set (EuclideanSpace ℝ (Fin n))} (hEb : Bornology.IsBounded E)
    {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : MemLp g (ENNReal.ofReal p) (volume.restrict E)) :
    IntegrableOn g E volume := by
  have : IsFiniteMeasure (volume.restrict E) := isFiniteMeasure_restrict_of_isBounded hEb
  rw [IntegrableOn, ← memLp_one_iff_integrable]
  exact hg.mono_exponent (ENNReal.one_le_ofReal.mpr hp.le)

private lemma integrableOn_sub_const_mul_rpow {n : ℕ} {p : ℝ} (hp : 1 < p)
    {E : Set (EuclideanSpace ℝ (Fin n))} {v f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hvm : AEStronglyMeasurable v (volume.restrict E))
    (hv0 : 0 ≤ᵐ[volume.restrict E] v)
    (hvp : IntegrableOn (fun x ↦ v x ^ p) E volume)
    (hfm : AEStronglyMeasurable (fun x ↦ f x * v x) (volume.restrict E))
    (hfv : IntegrableOn (fun x ↦ |f x * v x| ^ p) E volume) (c : ℝ) :
    IntegrableOn (fun x ↦ |(f x - c) * v x| ^ p) E volume := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hmem_fv : MemLp (fun x ↦ f x * v x) (ENNReal.ofReal p) (volume.restrict E) :=
    memLp_of_integrableOn_abs_rpow hp hfm hfv
  have hmem_v : MemLp v (ENNReal.ofReal p) (volume.restrict E) :=
    memLp_weight hp hvm hv0 hvp
  have hmem_sub : MemLp (fun x ↦ f x * v x - c * v x) (ENNReal.ofReal p) (volume.restrict E) :=
    hmem_fv.sub (hmem_v.const_mul c)
  have hint := hmem_sub.integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp_pos.le] at hint
  refine hint.congr (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [Real.norm_eq_abs, sub_mul]

private lemma memLp_abs_sub_const_mul {n : ℕ} {p : ℝ} (hp : 1 < p)
    {E : Set (EuclideanSpace ℝ (Fin n))} {v f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hvm : AEStronglyMeasurable v (volume.restrict E))
    (hv0 : 0 ≤ᵐ[volume.restrict E] v)
    (hvp : IntegrableOn (fun x ↦ v x ^ p) E volume)
    (hfm : AEStronglyMeasurable (fun x ↦ f x * v x) (volume.restrict E))
    (hfv : IntegrableOn (fun x ↦ |f x * v x| ^ p) E volume) (c : ℝ) :
    MemLp (fun x ↦ |(f x - c) * v x|) (ENNReal.ofReal p) (volume.restrict E) := by
  have hmeas_sub : AEStronglyMeasurable (fun x ↦ (f x - c) * v x) (volume.restrict E) := by
    have hfn : (fun x ↦ f x * v x) - (fun x ↦ c * v x) = fun x ↦ (f x - c) * v x :=
      funext fun x ↦ (sub_mul (f x) c (v x)).symm
    exact hfn ▸ hfm.sub (hvm.const_mul c)
  have hint : IntegrableOn (fun x ↦ |(|(f x - c) * v x|)| ^ p) E volume := by
    simpa only [abs_abs] using integrableOn_sub_const_mul_rpow hp hvm hv0 hvp hfm hfv c
  exact memLp_of_integrableOn_abs_rpow hp (continuous_abs.comp_aestronglyMeasurable hmeas_sub) hint

private lemma not_aestronglyMeasurable_pow_weight {n : ℕ} {p : ℝ} (hp : 1 < p)
    {E : Set (EuclideanSpace ℝ (Fin n))} {v f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hvm : AEStronglyMeasurable v (volume.restrict E))
    (hv0 : 0 ≤ᵐ[volume.restrict E] v)
    (hfm : ¬ AEStronglyMeasurable (fun x ↦ f x * v x) (volume.restrict E)) :
    ¬ AEStronglyMeasurable (fun x ↦ f x * v x ^ p) (volume.restrict E) := by
  intro hfp
  have hpow : AEStronglyMeasurable (fun x ↦ v x ^ (1 - p)) (volume.restrict E) :=
    (hvm.aemeasurable.pow_const (1 - p)).aestronglyMeasurable
  refine hfm ((hfp.mul hpow).congr ?_)
  filter_upwards [hv0] with x hx
  simp only [Pi.zero_apply] at hx
  rcases hx.eq_or_lt with hx0 | hxpos
  · change (f x * v x ^ p) * v x ^ (1 - p) = f x * v x
    have h1p : (1 - p : ℝ) ≠ 0 := sub_ne_zero.mpr hp.ne
    rw [← hx0, Real.zero_rpow h1p, mul_zero, mul_zero]
  · change (f x * v x ^ p) * v x ^ (1 - p) = f x * v x
    rw [mul_assoc, ← Real.rpow_add hxpos, add_sub_cancel, Real.rpow_one]

private lemma integral_pow_weight_pos {n : ℕ} {p : ℝ} (hp : 1 < p)
    {E : Set (EuclideanSpace ℝ (Fin n))} (hEb : Bornology.IsBounded E)
    {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hvm : AEStronglyMeasurable v (volume.restrict E))
    (hv0 : 0 ≤ᵐ[volume.restrict E] v) (hvint : 0 < ∫ x in E, v x)
    (hvp : IntegrableOn (fun x ↦ v x ^ p) E volume) :
    0 < ∫ x in E, v x ^ p := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hnonneg : 0 ≤ ∫ x in E, v x ^ p :=
    integral_nonneg_of_ae (hv0.mono fun _ h ↦ Real.rpow_nonneg h p)
  by_contra! hle
  have hzero : ∫ x in E, v x ^ p = 0 := le_antisymm hle hnonneg
  have : IsFiniteMeasure (volume.restrict E) := isFiniteMeasure_restrict_of_isBounded hEb
  have hpq := holderConjugate_conj hp
  have hmem_v : MemLp v (ENNReal.ofReal p) (volume.restrict E) :=
    memLp_weight hp hvm hv0 hvp
  have hmem_one : MemLp (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ))
      (ENNReal.ofReal (p / (p - 1))) (volume.restrict E) :=
    memLp_const 1
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hpq hv0
    (Eventually.of_forall fun _ ↦ zero_le_one) hmem_v hmem_one
  rw [hzero, Real.zero_rpow (one_div_ne_zero hp_pos.ne'), zero_mul] at hholder
  simp only [mul_one] at hholder
  linarith

private lemma abs_constWeightedAvg_sub_le_holder {n : ℕ} {p : ℝ} (hp : 1 < p)
    {E : Set (EuclideanSpace ℝ (Fin n))} (hEb : Bornology.IsBounded E)
    {v f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hvm : AEStronglyMeasurable v (volume.restrict E))
    (hv0 : 0 ≤ᵐ[volume.restrict E] v) (hvint : 0 < ∫ x in E, v x)
    (hvp : IntegrableOn (fun x ↦ v x ^ p) E volume)
    (hfm : AEStronglyMeasurable (fun x ↦ f x * v x) (volume.restrict E))
    (hfv : IntegrableOn (fun x ↦ |f x * v x| ^ p) E volume) (c : ℝ) :
    |c - constWeightedAvg E v f| ≤
      ((MeasureTheory.volume E).toReal ^ (1 - 1 / p) / ∫ x in E, v x) *
        constWeightedLpNorm p E v (fun x ↦ f x - c) := by
  have : IsFiniteMeasure (volume.restrict E) := isFiniteMeasure_restrict_of_isBounded hEb
  have hmem_v : MemLp v (ENNReal.ofReal p) (volume.restrict E) :=
    memLp_weight hp hvm hv0 hvp
  have hmem_fv : MemLp (fun x ↦ f x * v x) (ENNReal.ofReal p) (volume.restrict E) :=
    memLp_of_integrableOn_abs_rpow hp hfm hfv
  have hv_int : IntegrableOn v E volume := integrableOn_of_memLp hp hEb hmem_v
  have hfv_int : IntegrableOn (fun x ↦ f x * v x) E volume :=
    integrableOn_of_memLp hp hEb hmem_fv
  have hdiff_eq : c - constWeightedAvg E v f =
      (∫ x in E, v x)⁻¹ * ∫ x in E, (c - f x) * v x := by
    have hsub_int : ∫ x in E, (c - f x) * v x =
        (c * ∫ x in E, v x) - ∫ x in E, f x * v x := by
      rw [← integral_const_mul c, ← integral_sub (hv_int.const_mul c) hfv_int]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ sub_mul c (f x) (v x))
    rw [constWeightedAvg_def, hsub_int, mul_sub, mul_left_comm,
      inv_mul_cancel₀ hvint.ne', mul_one]
  have habs_eq : |c - constWeightedAvg E v f| =
      (∫ x in E, v x)⁻¹ * |∫ x in E, (c - f x) * v x| := by
    rw [hdiff_eq, abs_mul, abs_of_pos (inv_pos.mpr hvint)]
  have hpq := holderConjugate_conj hp
  have hmem_abs : MemLp (fun x ↦ |(f x - c) * v x|) (ENNReal.ofReal p) (volume.restrict E) :=
    memLp_abs_sub_const_mul hp hvm hv0 hvp hfm hfv c
  have hmem_one : MemLp (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ))
      (ENNReal.ofReal (p / (p - 1))) (volume.restrict E) :=
    memLp_const 1
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (Eventually.of_forall fun _ ↦ abs_nonneg _)
    (Eventually.of_forall fun _ ↦ zero_le_one) hmem_abs hmem_one
  have hone_int : (∫ _ in E, (1 : ℝ) ^ (p / (p - 1))) ^ (1 / (p / (p - 1))) =
      (MeasureTheory.volume E).toReal ^ (1 - 1 / p) := by
    simp only [Real.one_rpow, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real_def, one_div_conj hp]
  rw [hone_int] at hholder
  have hint_abs : |∫ x in E, (c - f x) * v x| ≤
      constWeightedLpNorm p E v (fun x ↦ f x - c) *
        (MeasureTheory.volume E).toReal ^ (1 - 1 / p) := by
    refine (abs_integral_le_integral_abs).trans ?_
    have habs_sub : (fun x ↦ |(c - f x) * v x|) =
        fun x ↦ |(f x - c) * v x| * (1 : ℝ) := by
      ext x
      rw [mul_one, ← neg_sub (f x) c, neg_mul, abs_neg]
    rw [habs_sub, constWeightedLpNorm_def]
    exact hholder
  rw [habs_eq]
  calc (∫ x in E, v x)⁻¹ * |∫ x in E, (c - f x) * v x|
      ≤ (∫ x in E, v x)⁻¹ * (constWeightedLpNorm p E v (fun x ↦ f x - c) *
          (MeasureTheory.volume E).toReal ^ (1 - 1 / p)) :=
        mul_le_mul_of_nonneg_left hint_abs (inv_nonneg.mpr hvint.le)
    _ = ((MeasureTheory.volume E).toReal ^ (1 - 1 / p) / ∫ x in E, v x) *
          constWeightedLpNorm p E v (fun x ↦ f x - c) := by
        ring

private lemma norm_sub_le_of_avg_sub_le {n : ℕ} {p : ℝ} (hp : 1 < p)
    {E : Set (EuclideanSpace ℝ (Fin n))} {v f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hvm : AEStronglyMeasurable v (volume.restrict E))
    (hv0 : 0 ≤ᵐ[volume.restrict E] v)
    (hvp : IntegrableOn (fun x ↦ v x ^ p) E volume)
    (hfm : AEStronglyMeasurable (fun x ↦ f x * v x) (volume.restrict E))
    (hfv : IntegrableOn (fun x ↦ |f x * v x| ^ p) E volume)
    {c d K : ℝ}
    (hcd : |c - d| ≤ K * constWeightedLpNorm p E v (fun x ↦ f x - c)) :
    constWeightedLpNorm p E v (fun x ↦ f x - d) ≤
      (1 + K * (∫ x in E, v x ^ p) ^ (1 / p)) *
        constWeightedLpNorm p E v (fun x ↦ f x - c) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hsplit : (fun x ↦ f x - d) = (fun x ↦ f x - c) + (fun _ ↦ c - d) := by
    ext x
    simp [sub_add_sub_cancel]
  have hInt1 : IntegrableOn (fun x ↦ |(f x - c) * v x| ^ p) E volume :=
    integrableOn_sub_const_mul_rpow hp hvm hv0 hvp hfm hfv c
  have hInt2 : IntegrableOn (fun x ↦ |(c - d) * v x| ^ p) E volume := by
    have h_eq : (fun x ↦ |c - d| ^ p * v x ^ p) =ᵐ[volume.restrict E]
        fun x ↦ |(c - d) * v x| ^ p := by
      filter_upwards [hv0] with x hx
      rw [abs_mul, abs_of_nonneg hx, Real.mul_rpow (abs_nonneg _) hx]
    exact (hvp.const_mul (|c - d| ^ p)).congr h_eq
  have htri : constWeightedLpNorm p E v (fun x ↦ f x - d) ≤
      constWeightedLpNorm p E v (fun x ↦ f x - c) +
        constWeightedLpNorm p E v (fun _ ↦ c - d) := by
    rw [hsplit]
    exact constWeightedLpNorm_add_le hp.le hInt1 hInt2
  rw [constWeightedLpNorm_const_of_nonneg hp_pos hv0 (c - d)] at htri
  have hw_nonneg : 0 ≤ (∫ x in E, v x ^ p) ^ (1 / p) :=
    Real.rpow_nonneg (integral_nonneg_of_ae (hv0.mono fun _ h ↦ Real.rpow_nonneg h p)) _
  calc constWeightedLpNorm p E v (fun x ↦ f x - d)
      ≤ constWeightedLpNorm p E v (fun x ↦ f x - c) +
          |c - d| * (∫ x in E, v x ^ p) ^ (1 / p) := htri
    _ ≤ constWeightedLpNorm p E v (fun x ↦ f x - c) +
          (K * constWeightedLpNorm p E v (fun x ↦ f x - c)) *
            (∫ x in E, v x ^ p) ^ (1 / p) :=
        add_le_add_right (mul_le_mul_of_nonneg_right hcd hw_nonneg) _
    _ = (1 + K * (∫ x in E, v x ^ p) ^ (1 / p)) *
          constWeightedLpNorm p E v (fun x ↦ f x - c) := by
        ring

/-- Bound on $|f_{E, v^p} - f_{E, v}|$ in terms of $\|f - f_{E, v^p}\|_{L^p(v; E)}$ with explicit
constant $K_1 = |E|^{1 - 1/p} / v(E)$. -/
theorem constWeightedAvg_sub_pow_le {n : ℕ} {p : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin n))} {v f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp : 1 < p) (hEb : Bornology.IsBounded E)
    (hvm : AEStronglyMeasurable v (volume.restrict E))
    (hv0 : 0 ≤ᵐ[volume.restrict E] v) (hvint : 0 < ∫ x in E, v x)
    (hvp : IntegrableOn (fun x ↦ v x ^ p) E volume)
    (hfv : IntegrableOn (fun x ↦ |f x * v x| ^ p) E volume) :
    |constWeightedAvg E (constWeight p v) f - constWeightedAvg E v f| ≤
      ((MeasureTheory.volume E).toReal ^ (1 - 1 / p) / ∫ x in E, v x) *
        constWeightedLpNorm p E v
          (fun x ↦ f x - constWeightedAvg E (constWeight p v) f) := by
  by_cases hfm : AEStronglyMeasurable (fun x ↦ f x * v x) (volume.restrict E)
  · exact abs_constWeightedAvg_sub_le_holder hp hEb hvm hv0 hvint hvp hfm hfv _
  · have hfp := not_aestronglyMeasurable_pow_weight hp hvm hv0 hfm
    have h1 : constWeightedAvg E (constWeight p v) f = 0 := by
      simp [constWeightedAvg_def, integral_non_aestronglyMeasurable hfp]
    have h2 : constWeightedAvg E v f = 0 := by
      simp [constWeightedAvg_def, integral_non_aestronglyMeasurable hfm]
    rw [h1, h2, sub_zero, abs_zero]
    exact mul_nonneg (div_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) hvint.le)
      (constWeightedLpNorm_nonneg _ _ _ _)

/-- Comparison bound $\|f - f_{E, v}\|_{L^p(v; E)} \le (1 + K_1 (\int_E v^p)^{1/p})
\|f - f_{E, v^p}\|_{L^p(v; E)}$ with $K_1 = |E|^{1 - 1/p} / v(E)$. -/
theorem norm_sub_weightedAvg_le_pow {n : ℕ} {p : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin n))} {v f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp : 1 < p) (hEb : Bornology.IsBounded E)
    (hvm : AEStronglyMeasurable v (volume.restrict E))
    (hv0 : 0 ≤ᵐ[volume.restrict E] v) (hvint : 0 < ∫ x in E, v x)
    (hvp : IntegrableOn (fun x ↦ v x ^ p) E volume)
    (hfv : IntegrableOn (fun x ↦ |f x * v x| ^ p) E volume) :
    constWeightedLpNorm p E v (fun x ↦ f x - constWeightedAvg E v f) ≤
      (1 + ((MeasureTheory.volume E).toReal ^ (1 - 1 / p) / ∫ x in E, v x) *
        (∫ x in E, v x ^ p) ^ (1 / p)) *
        constWeightedLpNorm p E v
          (fun x ↦ f x - constWeightedAvg E (constWeight p v) f) := by
  by_cases hfm : AEStronglyMeasurable (fun x ↦ f x * v x) (volume.restrict E)
  · exact norm_sub_le_of_avg_sub_le hp hvm hv0 hvp hfm hfv
      (constWeightedAvg_sub_pow_le hp hEb hvm hv0 hvint hvp hfv)
  · have hfp := not_aestronglyMeasurable_pow_weight hp hvm hv0 hfm
    have h1 : constWeightedAvg E (constWeight p v) f = 0 := by
      simp [constWeightedAvg_def, integral_non_aestronglyMeasurable hfp]
    have h2 : constWeightedAvg E v f = 0 := by
      simp [constWeightedAvg_def, integral_non_aestronglyMeasurable hfm]
    rw [h1, h2]
    have hK1 : 0 ≤ ((MeasureTheory.volume E).toReal ^ (1 - 1 / p) / ∫ x in E, v x) *
        (∫ x in E, v x ^ p) ^ (1 / p) := by
      refine mul_nonneg (div_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) hvint.le) ?_
      exact Real.rpow_nonneg (integral_nonneg_of_ae (hv0.mono fun _ h ↦ Real.rpow_nonneg h p)) _
    exact le_mul_of_one_le_left (constWeightedLpNorm_nonneg _ _ _ _) (le_add_of_nonneg_right hK1)

/-- Symmetric bound on $|f_{E, v^p} - f_{E, v}|$ in terms of $\|f - f_{E, v}\|_{L^p(v; E)}$ with
explicit constant $K_2 = (\int_E v^p)^{-1/p}$. -/
theorem constWeightedAvg_sub_pow_le_symm {n : ℕ} {p : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin n))} {v f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp : 1 < p) (hEb : Bornology.IsBounded E)
    (hvm : AEStronglyMeasurable v (volume.restrict E))
    (hv0 : 0 ≤ᵐ[volume.restrict E] v) (hvint : 0 < ∫ x in E, v x)
    (hvp : IntegrableOn (fun x ↦ v x ^ p) E volume)
    (hfv : IntegrableOn (fun x ↦ |f x * v x| ^ p) E volume) :
    |constWeightedAvg E (constWeight p v) f - constWeightedAvg E v f| ≤
      (∫ x in E, v x ^ p) ^ (-(1 / p)) *
        constWeightedLpNorm p E v (fun x ↦ f x - constWeightedAvg E v f) := by
  have hwpos : 0 < ∫ x in E, v x ^ p :=
    integral_pow_weight_pos hp hEb hvm hv0 hvint hvp
  by_cases hfm : AEStronglyMeasurable (fun x ↦ f x * v x) (volume.restrict E)
  · set q : ℝ := p / (p - 1)
    have hpq : p.HolderConjugate q := holderConjugate_conj hp
    have hq_pos : 0 < q := hpq.symm.pos
    have hp_pos : 0 < p := zero_lt_one.trans hp
    have hvp1_meas : AEStronglyMeasurable (fun x ↦ v x ^ (p - 1)) (volume.restrict E) :=
      (hvm.aemeasurable.pow_const (p - 1)).aestronglyMeasurable
    have hvp1_nonneg : 0 ≤ᵐ[volume.restrict E] (fun x ↦ v x ^ (p - 1)) :=
      hv0.mono fun _ h ↦ Real.rpow_nonneg h (p - 1)
    have hvp1_pow : (fun x ↦ (v x ^ (p - 1)) ^ q) =ᵐ[volume.restrict E] fun x ↦ v x ^ p := by
      filter_upwards [hv0] with x hx
      rw [← Real.rpow_mul hx, show (p - 1) * q = p by dsimp [q]; field_simp]
    have hmem_vp1 : MemLp (fun x ↦ v x ^ (p - 1)) (ENNReal.ofReal q) (volume.restrict E) := by
      have hq0 : ENNReal.ofReal q ≠ 0 := by positivity
      have hqtop : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
      rw [← integrable_norm_rpow_iff hvp1_meas hq0 hqtop, ENNReal.toReal_ofReal hq_pos.le]
      refine hvp.congr ?_
      filter_upwards [hv0, hvp1_pow] with x hx hpow
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hx _), hpow]
    have hmem_fv : MemLp (fun x ↦ f x * v x) (ENNReal.ofReal p) (volume.restrict E) :=
      memLp_of_integrableOn_abs_rpow hp hfm hfv
    have hfp_ae : (fun x ↦ f x * v x) * (fun x ↦ v x ^ (p - 1)) =ᵐ[volume.restrict E]
        fun x ↦ f x * v x ^ p := by
      filter_upwards [hv0] with x hx
      simp only [Pi.zero_apply] at hx
      rcases hx.eq_or_lt with hx0 | hxpos
      · change (f x * v x) * v x ^ (p - 1) = f x * v x ^ p
        rw [← hx0, Real.zero_rpow hp_pos.ne', mul_zero, zero_mul]
      · change (f x * v x) * v x ^ (p - 1) = f x * v x ^ p
        rw [mul_assoc, ← Real.rpow_one_add' hxpos.le (by linarith : 1 + (p - 1) ≠ 0),
          add_sub_cancel]
    have hfp_int : IntegrableOn (fun x ↦ f x * v x ^ p) E volume := by
      have : ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal q) := hpq.ennrealOfReal
      exact (memLp_one_iff_integrable.mp (hmem_fv.mul hmem_vp1)).congr hfp_ae
    set d : ℝ := constWeightedAvg E v f
    have hdiff_eq : constWeightedAvg E (constWeight p v) f - d =
        (∫ x in E, v x ^ p)⁻¹ * ∫ x in E, (f x - d) * v x ^ p := by
      have hsub_int : ∫ x in E, (f x - d) * v x ^ p =
          (∫ x in E, f x * v x ^ p) - d * ∫ x in E, v x ^ p := by
        rw [← integral_const_mul d, ← integral_sub hfp_int (hvp.const_mul d)]
        exact integral_congr_ae (Eventually.of_forall fun x ↦ sub_mul (f x) d (v x ^ p))
      rw [constWeightedAvg_def]
      simp only [constWeight_apply]
      rw [hsub_int, mul_sub]
      congr 1
      field_simp [hwpos.ne']
    have habs_eq : |constWeightedAvg E (constWeight p v) f - d| =
        (∫ x in E, v x ^ p)⁻¹ * |∫ x in E, (f x - d) * v x ^ p| := by
      rw [hdiff_eq, abs_mul, abs_of_pos (inv_pos.mpr hwpos)]
    have hmem_abs : MemLp (fun x ↦ |(f x - d) * v x|) (ENNReal.ofReal p) (volume.restrict E) :=
      memLp_abs_sub_const_mul hp hvm hv0 hvp hfm hfv d
    have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
      (Eventually.of_forall fun _ ↦ abs_nonneg _) hvp1_nonneg hmem_abs hmem_vp1
    have hvp1_int : ∫ x in E, (v x ^ (p - 1)) ^ q = ∫ x in E, v x ^ p :=
      integral_congr_ae hvp1_pow
    rw [hvp1_int, one_div_conj hp] at hholder
    have hint_le : |∫ x in E, (f x - d) * v x ^ p| ≤
        constWeightedLpNorm p E v (fun x ↦ f x - d) *
          (∫ x in E, v x ^ p) ^ (1 - 1 / p) := by
      refine (abs_integral_le_integral_abs).trans ?_
      have h_eq : (fun x ↦ |(f x - d) * v x ^ p|) =ᵐ[volume.restrict E]
          fun x ↦ |(f x - d) * v x| * v x ^ (p - 1) := by
        filter_upwards [hv0] with x hx
        simp only [Pi.zero_apply] at hx
        rcases hx.eq_or_lt with hx0 | hxpos
        · rw [← hx0, Real.zero_rpow hp_pos.ne', mul_zero, abs_zero, zero_mul]
        · have hv_eq : v x ^ p = v x * v x ^ (p - 1) := by
            rw [← Real.rpow_one_add' hxpos.le (by linarith : 1 + (p - 1) ≠ 0), add_sub_cancel]
          rw [hv_eq, ← mul_assoc, abs_mul, abs_of_nonneg (Real.rpow_nonneg hx _)]
      rw [integral_congr_ae h_eq, constWeightedLpNorm_def]
      exact hholder
    have hexp : (∫ x in E, v x ^ p)⁻¹ * (∫ x in E, v x ^ p) ^ (1 - 1 / p) =
        (∫ x in E, v x ^ p) ^ (-(1 / p)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hwpos]
      ring_nf
    rw [habs_eq]
    calc (∫ x in E, v x ^ p)⁻¹ * |∫ x in E, (f x - d) * v x ^ p|
        ≤ (∫ x in E, v x ^ p)⁻¹ * (constWeightedLpNorm p E v (fun x ↦ f x - d) *
            (∫ x in E, v x ^ p) ^ (1 - 1 / p)) :=
          mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hwpos.le)
      _ = ((∫ x in E, v x ^ p)⁻¹ * (∫ x in E, v x ^ p) ^ (1 - 1 / p)) *
            constWeightedLpNorm p E v (fun x ↦ f x - d) := by
          ring
      _ = (∫ x in E, v x ^ p) ^ (-(1 / p)) *
            constWeightedLpNorm p E v (fun x ↦ f x - d) := by
          rw [hexp]
  · have hfp := not_aestronglyMeasurable_pow_weight hp hvm hv0 hfm
    have h1 : constWeightedAvg E (constWeight p v) f = 0 := by
      simp [constWeightedAvg_def, integral_non_aestronglyMeasurable hfp]
    have h2 : constWeightedAvg E v f = 0 := by
      simp [constWeightedAvg_def, integral_non_aestronglyMeasurable hfm]
    rw [h1, h2, sub_zero, abs_zero]
    exact mul_nonneg (Real.rpow_nonneg hwpos.le _) (constWeightedLpNorm_nonneg _ _ _ _)

/-- Factor-$2$ comparison bound $\|f - f_{E, v^p}\|_{L^p(v; E)} \le 2 \|f - f_{E, v}\|_{L^p(v; E)}$.
-/
theorem norm_sub_pow_le_two_mul {n : ℕ} {p : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin n))} {v f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp : 1 < p) (hEb : Bornology.IsBounded E)
    (hvm : AEStronglyMeasurable v (volume.restrict E))
    (hv0 : 0 ≤ᵐ[volume.restrict E] v) (hvint : 0 < ∫ x in E, v x)
    (hvp : IntegrableOn (fun x ↦ v x ^ p) E volume)
    (hfv : IntegrableOn (fun x ↦ |f x * v x| ^ p) E volume) :
    constWeightedLpNorm p E v
      (fun x ↦ f x - constWeightedAvg E (constWeight p v) f) ≤
      2 * constWeightedLpNorm p E v (fun x ↦ f x - constWeightedAvg E v f) := by
  have hwpos : 0 < ∫ x in E, v x ^ p :=
    integral_pow_weight_pos hp hEb hvm hv0 hvint hvp
  by_cases hfm : AEStronglyMeasurable (fun x ↦ f x * v x) (volume.restrict E)
  · have hsymm : |constWeightedAvg E v f - constWeightedAvg E (constWeight p v) f| ≤
        (∫ x in E, v x ^ p) ^ (-(1 / p)) *
          constWeightedLpNorm p E v (fun x ↦ f x - constWeightedAvg E v f) := by
      rw [abs_sub_comm]
      exact constWeightedAvg_sub_pow_le_symm hp hEb hvm hv0 hvint hvp hfv
    have hle := norm_sub_le_of_avg_sub_le hp hvm hv0 hvp hfm hfv hsymm
    have hcancel : (∫ x in E, v x ^ p) ^ (-(1 / p)) * (∫ x in E, v x ^ p) ^ (1 / p) = 1 := by
      rw [← Real.rpow_add hwpos, neg_add_cancel, Real.rpow_zero]
    rw [hcancel, one_add_one_eq_two] at hle
    exact hle
  · have hfp := not_aestronglyMeasurable_pow_weight hp hvm hv0 hfm
    have h1 : constWeightedAvg E (constWeight p v) f = 0 := by
      simp [constWeightedAvg_def, integral_non_aestronglyMeasurable hfp]
    have h2 : constWeightedAvg E v f = 0 := by
      simp [constWeightedAvg_def, integral_non_aestronglyMeasurable hfm]
    rw [h1, h2]
    exact le_mul_of_one_le_left (constWeightedLpNorm_nonneg _ _ _ _) one_le_two

/-- Sharp repaired unweighted comparison bound $\|f - f_{E, v}\|_{L^p(v; E)} \le
(1 + K_3') \|f - f_E\|_{L^p(v; E)}$ with $K_3' = |E|^{1 - 1/p} (\int_E v^p)^{1/p} / v(E)$. -/
theorem norm_sub_weightedAvg_le_unweighted_sharp {n : ℕ} {p : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin n))} {v f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp : 1 < p) (hEb : Bornology.IsBounded E)
    (hvm : AEStronglyMeasurable v (volume.restrict E))
    (hv0 : 0 ≤ᵐ[volume.restrict E] v) (hvint : 0 < ∫ x in E, v x)
    (hvp : IntegrableOn (fun x ↦ v x ^ p) E volume)
    (hfv : IntegrableOn (fun x ↦ |f x * v x| ^ p) E volume) :
    constWeightedLpNorm p E v (fun x ↦ f x - constWeightedAvg E v f) ≤
      (1 + (MeasureTheory.volume E).toReal ^ (1 - 1 / p) *
        (∫ x in E, v x ^ p) ^ (1 / p) / ∫ x in E, v x) *
        constWeightedLpNorm p E v
          (fun x ↦ f x - constWeightedAvg E (fun _ ↦ 1) f) := by
  by_cases hfm : AEStronglyMeasurable (fun x ↦ f x * v x) (volume.restrict E)
  · have havg := abs_constWeightedAvg_sub_le_holder hp hEb hvm hv0 hvint hvp hfm hfv
      (constWeightedAvg E (fun _ ↦ 1) f)
    have hle := norm_sub_le_of_avg_sub_le hp hvm hv0 hvp hfm hfv havg
    have hconst_eq : ((MeasureTheory.volume E).toReal ^ (1 - 1 / p) / ∫ x in E, v x) *
        (∫ x in E, v x ^ p) ^ (1 / p) =
        (MeasureTheory.volume E).toReal ^ (1 - 1 / p) *
          (∫ x in E, v x ^ p) ^ (1 / p) / ∫ x in E, v x := by
      ring
    rwa [hconst_eq] at hle
  · have h1 : constWeightedAvg E v f = 0 := by
      simp [constWeightedAvg_def, integral_non_aestronglyMeasurable hfm]
    have hfm_unw : ¬ AEStronglyMeasurable f (volume.restrict E) := by
      intro hf_meas
      exact hfm ((hf_meas.mul hvm).congr (Eventually.of_forall fun _ ↦ rfl))
    have h2 : constWeightedAvg E (fun _ ↦ 1) f = 0 := by
      simp [constWeightedAvg_def, integral_non_aestronglyMeasurable hfm_unw]
    rw [h1, h2]
    have hK3 : 0 ≤ (MeasureTheory.volume E).toReal ^ (1 - 1 / p) *
        (∫ x in E, v x ^ p) ^ (1 / p) / ∫ x in E, v x := by
      refine div_nonneg (mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) ?_) hvint.le
      exact Real.rpow_nonneg (integral_nonneg_of_ae (hv0.mono fun _ h ↦ Real.rpow_nonneg h p)) _
    exact le_mul_of_one_le_left (constWeightedLpNorm_nonneg _ _ _ _) (le_add_of_nonneg_right hK3)

/-- Converse unweighted comparison bound $\|f - f_E\|_{L^p(v; E)} \le
(1 + K_4 (\int_E v^p)^{1/p}) \|f - f_{E, v}\|_{L^p(v; E)}$ when $v^{-1} \in L^{p/(p-1)}(E)$,
with $K_4 = |E|^{-1} (\int_E v^{-p/(p-1)})^{1 - 1/p}$. -/
theorem norm_sub_unweighted_le_weightedAvg {n : ℕ} {p : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin n))} {v f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp : 1 < p) (hEb : Bornology.IsBounded E)
    (hEpos : 0 < (MeasureTheory.volume E).toReal)
    (hvm : AEStronglyMeasurable v (volume.restrict E))
    (hvpos : ∀ᵐ x ∂(volume.restrict E), 0 < v x)
    (hvp : IntegrableOn (fun x ↦ v x ^ p) E volume)
    (hfv : IntegrableOn (fun x ↦ |f x * v x| ^ p) E volume)
    (hvinv : IntegrableOn (fun x ↦ (v x)⁻¹ ^ (p / (p - 1))) E volume) :
    constWeightedLpNorm p E v (fun x ↦ f x - constWeightedAvg E (fun _ ↦ 1) f) ≤
      (1 + (MeasureTheory.volume E).toReal⁻¹ *
        (∫ x in E, (v x)⁻¹ ^ (p / (p - 1))) ^ (1 - 1 / p) *
        (∫ x in E, v x ^ p) ^ (1 / p)) *
        constWeightedLpNorm p E v (fun x ↦ f x - constWeightedAvg E v f) := by
  have hv0 : 0 ≤ᵐ[volume.restrict E] v := hvpos.mono fun _ h ↦ h.le
  have hvinv_nonneg : 0 ≤ᵐ[volume.restrict E] fun x ↦ (v x)⁻¹ :=
    hvpos.mono fun _ h ↦ inv_nonneg.mpr h.le
  by_cases hfm : AEStronglyMeasurable (fun x ↦ f x * v x) (volume.restrict E)
  · set q : ℝ := p / (p - 1)
    have hpq : p.HolderConjugate q := holderConjugate_conj hp
    have hq_pos : 0 < q := hpq.symm.pos
    have hvinv_meas : AEStronglyMeasurable (fun x ↦ (v x)⁻¹) (volume.restrict E) :=
      hvm.aemeasurable.inv.aestronglyMeasurable
    have hmem_vinv : MemLp (fun x ↦ (v x)⁻¹) (ENNReal.ofReal q) (volume.restrict E) := by
      have hq0 : ENNReal.ofReal q ≠ 0 := by positivity
      have hqtop : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
      rw [← integrable_norm_rpow_iff hvinv_meas hq0 hqtop, ENNReal.toReal_ofReal hq_pos.le]
      refine hvinv.congr ?_
      filter_upwards [hvinv_nonneg] with x hx
      rw [Real.norm_of_nonneg hx]
    have hmem_fv : MemLp (fun x ↦ f x * v x) (ENNReal.ofReal p) (volume.restrict E) :=
      memLp_of_integrableOn_abs_rpow hp hfm hfv
    have hf_ae : (fun x ↦ f x * v x) * (fun x ↦ (v x)⁻¹) =ᵐ[volume.restrict E] f := by
      filter_upwards [hvpos] with x hx
      rw [Pi.mul_apply, mul_inv_cancel_right₀ hx.ne']
    have hf_int : IntegrableOn f E volume := by
      have : ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal q) := hpq.ennrealOfReal
      exact (memLp_one_iff_integrable.mp (hmem_fv.mul hmem_vinv)).congr hf_ae
    have : IsFiniteMeasure (volume.restrict E) := isFiniteMeasure_restrict_of_isBounded hEb
    have hd_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin n) ↦ constWeightedAvg E v f) E
        volume :=
      integrable_const _
    set d : ℝ := constWeightedAvg E v f
    have havg1 : constWeightedAvg E (fun _ ↦ 1) f =
        (MeasureTheory.volume E).toReal⁻¹ * ∫ x in E, f x := by
      simp [constWeightedAvg_def, Measure.real_def]
    have hdiff_eq : d - constWeightedAvg E (fun _ ↦ 1) f =
        (MeasureTheory.volume E).toReal⁻¹ * ∫ x in E, d - f x := by
      have hsub_int : ∫ x in E, d - f x = (MeasureTheory.volume E).toReal * d - ∫ x in E, f x := by
        rw [integral_sub hd_int hf_int, setIntegral_const, smul_eq_mul, Measure.real_def]
      rw [havg1, hsub_int, mul_sub, inv_mul_cancel_left₀ hEpos.ne']
    have habs_eq : |d - constWeightedAvg E (fun _ ↦ 1) f| =
        (MeasureTheory.volume E).toReal⁻¹ * |∫ x in E, d - f x| := by
      rw [hdiff_eq, abs_mul, abs_of_pos (inv_pos.mpr hEpos)]
    have hmem_abs : MemLp (fun x ↦ |(f x - d) * v x|) (ENNReal.ofReal p) (volume.restrict E) :=
      memLp_abs_sub_const_mul hp hvm hv0 hvp hfm hfv d
    have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
      (Eventually.of_forall fun _ ↦ abs_nonneg _) hvinv_nonneg hmem_abs hmem_vinv
    rw [one_div_conj hp] at hholder
    have hint_le : |∫ x in E, d - f x| ≤
        constWeightedLpNorm p E v (fun x ↦ f x - d) *
          (∫ x in E, (v x)⁻¹ ^ q) ^ (1 - 1 / p) := by
      refine (abs_integral_le_integral_abs).trans ?_
      have h_eq : (fun x ↦ |d - f x|) =ᵐ[volume.restrict E]
          fun x ↦ |(f x - d) * v x| * (v x)⁻¹ := by
        filter_upwards [hvpos] with x hx
        calc |d - f x|
            = |f x - d| := abs_sub_comm d (f x)
          _ = |(f x - d) * (v x * (v x)⁻¹)| := by rw [mul_inv_cancel₀ hx.ne', mul_one]
          _ = |(f x - d) * v x| * (v x)⁻¹ := by
              rw [← mul_assoc, abs_mul, abs_of_pos (inv_pos.mpr hx)]
      rw [integral_congr_ae h_eq, constWeightedLpNorm_def]
      exact hholder
    have havg_le : |d - constWeightedAvg E (fun _ ↦ 1) f| ≤
        ((MeasureTheory.volume E).toReal⁻¹ *
          (∫ x in E, (v x)⁻¹ ^ q) ^ (1 - 1 / p)) *
          constWeightedLpNorm p E v (fun x ↦ f x - d) := by
      rw [habs_eq]
      calc (MeasureTheory.volume E).toReal⁻¹ * |∫ x in E, d - f x|
          ≤ (MeasureTheory.volume E).toReal⁻¹ *
              (constWeightedLpNorm p E v (fun x ↦ f x - d) *
                (∫ x in E, (v x)⁻¹ ^ q) ^ (1 - 1 / p)) :=
            mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hEpos.le)
        _ = ((MeasureTheory.volume E).toReal⁻¹ *
              (∫ x in E, (v x)⁻¹ ^ q) ^ (1 - 1 / p)) *
              constWeightedLpNorm p E v (fun x ↦ f x - d) := by
            ring
    have hle := norm_sub_le_of_avg_sub_le hp hvm hv0 hvp hfm hfv havg_le
    simpa only [mul_assoc] using hle
  · have h1 : constWeightedAvg E v f = 0 := by
      simp [constWeightedAvg_def, integral_non_aestronglyMeasurable hfm]
    have hfm_unw : ¬ AEStronglyMeasurable f (volume.restrict E) := by
      intro hf_meas
      exact hfm ((hf_meas.mul hvm).congr (Eventually.of_forall fun _ ↦ rfl))
    have h2 : constWeightedAvg E (fun _ ↦ 1) f = 0 := by
      simp [constWeightedAvg_def, integral_non_aestronglyMeasurable hfm_unw]
    rw [h1, h2]
    have hK4 : 0 ≤ (MeasureTheory.volume E).toReal⁻¹ *
        (∫ x in E, (v x)⁻¹ ^ (p / (p - 1))) ^ (1 - 1 / p) *
        (∫ x in E, v x ^ p) ^ (1 / p) := by
      refine mul_nonneg (mul_nonneg (inv_nonneg.mpr hEpos.le) ?_) ?_
      · exact Real.rpow_nonneg (integral_nonneg_of_ae
          (hvinv_nonneg.mono fun _ h ↦ Real.rpow_nonneg h _)) _
      · exact Real.rpow_nonneg (integral_nonneg_of_ae
          (hv0.mono fun _ h ↦ Real.rpow_nonneg h p)) _
    exact le_mul_of_one_le_left (constWeightedLpNorm_nonneg _ _ _ _) (le_add_of_nonneg_right hK4)

/-- Full constant-exponent Poincaré average equivalence theorem: for $1 < p$, bounded $E$ with
$|E| > 0$, and weight $v \in L^p(E)$ with $v \ge 0$ a.e. and $\int_E v > 0$, the seminorms
$\|f - f_{E, v}\|_{L^p(v; E)}$ and $\|f - f_{E, v^p}\|_{L^p(v; E)}$ are uniformly equivalent in
$f$, $\|f - f_{E, v}\|_{L^p(v; E)} \lesssim \|f - f_E\|_{L^p(v; E)}$ holds unconditionally, and
the converse holds when $v^{-1} \in L^{p/(p-1)}(E)$. -/
theorem constantExponent_poincare_equivalences {n : ℕ} {p : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin n))} {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp : 1 < p) (hEb : Bornology.IsBounded E)
    (hEpos : 0 < (MeasureTheory.volume E).toReal)
    (hvm : AEStronglyMeasurable v (volume.restrict E))
    (hv0 : 0 ≤ᵐ[volume.restrict E] v) (hvint : 0 < ∫ x in E, v x)
    (hvp : IntegrableOn (fun x ↦ v x ^ p) E volume) :
    (∃ C₁ > 0, ∃ C₂ > 0, ∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
      IntegrableOn (fun x ↦ |f x * v x| ^ p) E volume →
        constWeightedLpNorm p E v (fun x ↦ f x - constWeightedAvg E v f) ≤
          C₁ * constWeightedLpNorm p E v
            (fun x ↦ f x - constWeightedAvg E (constWeight p v) f) ∧
        constWeightedLpNorm p E v
          (fun x ↦ f x - constWeightedAvg E (constWeight p v) f) ≤
          C₂ * constWeightedLpNorm p E v (fun x ↦ f x - constWeightedAvg E v f)) ∧
    (∃ C₃ > 0, ∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
      IntegrableOn (fun x ↦ |f x * v x| ^ p) E volume →
        constWeightedLpNorm p E v (fun x ↦ f x - constWeightedAvg E v f) ≤
          C₃ * constWeightedLpNorm p E v
            (fun x ↦ f x - constWeightedAvg E (fun _ ↦ 1) f)) ∧
    ((∀ᵐ x ∂(volume.restrict E), 0 < v x) →
      IntegrableOn (fun x ↦ (v x)⁻¹ ^ (p / (p - 1))) E volume →
      ∃ C₄ > 0, ∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
        IntegrableOn (fun x ↦ |f x * v x| ^ p) E volume →
          constWeightedLpNorm p E v
            (fun x ↦ f x - constWeightedAvg E (fun _ ↦ 1) f) ≤
            C₄ * constWeightedLpNorm p E v (fun x ↦ f x - constWeightedAvg E v f)) := by
  have hw_nonneg : 0 ≤ (∫ x in E, v x ^ p) ^ (1 / p) :=
    Real.rpow_nonneg (integral_nonneg_of_ae (hv0.mono fun _ h ↦ Real.rpow_nonneg h p)) _
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨1 + ((MeasureTheory.volume E).toReal ^ (1 - 1 / p) / ∫ x in E, v x) *
        (∫ x in E, v x ^ p) ^ (1 / p), ?_, 2, two_pos, fun f hfv ↦ ?_⟩
    · have hK : 0 ≤ ((MeasureTheory.volume E).toReal ^ (1 - 1 / p) / ∫ x in E, v x) *
          (∫ x in E, v x ^ p) ^ (1 / p) :=
        mul_nonneg (div_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) hvint.le) hw_nonneg
      linarith
    · exact ⟨norm_sub_weightedAvg_le_pow hp hEb hvm hv0 hvint hvp hfv,
        norm_sub_pow_le_two_mul hp hEb hvm hv0 hvint hvp hfv⟩
  · refine ⟨1 + (MeasureTheory.volume E).toReal ^ (1 - 1 / p) *
        (∫ x in E, v x ^ p) ^ (1 / p) / ∫ x in E, v x, ?_, fun f hfv ↦ ?_⟩
    · have hK : 0 ≤ (MeasureTheory.volume E).toReal ^ (1 - 1 / p) *
          (∫ x in E, v x ^ p) ^ (1 / p) / ∫ x in E, v x :=
        div_nonneg (mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) hw_nonneg) hvint.le
      linarith
    · exact norm_sub_weightedAvg_le_unweighted_sharp hp hEb hvm hv0 hvint hvp hfv
  · intro hvpos hvinv
    refine ⟨1 + (MeasureTheory.volume E).toReal⁻¹ *
        (∫ x in E, (v x)⁻¹ ^ (p / (p - 1))) ^ (1 - 1 / p) *
        (∫ x in E, v x ^ p) ^ (1 / p), ?_, fun f hfv ↦ ?_⟩
    · have hvinv_nonneg : 0 ≤ᵐ[volume.restrict E] fun x ↦ (v x)⁻¹ :=
        hvpos.mono fun _ h ↦ inv_nonneg.mpr h.le
      have hK4 : 0 ≤ (MeasureTheory.volume E).toReal⁻¹ *
          (∫ x in E, (v x)⁻¹ ^ (p / (p - 1))) ^ (1 - 1 / p) *
          (∫ x in E, v x ^ p) ^ (1 / p) := by
        refine mul_nonneg (mul_nonneg (inv_nonneg.mpr hEpos.le) ?_) hw_nonneg
        exact Real.rpow_nonneg (integral_nonneg_of_ae
          (hvinv_nonneg.mono fun _ h ↦ Real.rpow_nonneg h _)) _
      linarith
    · exact norm_sub_unweighted_le_weightedAvg hp hEb hEpos hvm hvpos hvp hfv hvinv

end ComparisonEstimates

/-! ### Counterexample to the uncorrected unweighted comparison constant -/

section Counterexample

private noncomputable def unitIntervalEquiv : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) :=
  (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))

private lemma unitIntervalEquiv_coord (t : ℝ) :
    (unitIntervalEquiv t) 0 = t :=
  rfl

private lemma unitIntervalEquiv_measurePreserving :
    MeasurePreserving unitIntervalEquiv volume volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).symm.comp
    ((volume_preserving_funUnique (Fin 1) ℝ).symm _)

private lemma unitIntervalEquiv_preimage_Ioo :
    unitIntervalEquiv ⁻¹' {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Ioo (0 : ℝ) 1} =
      Set.Ioo (0 : ℝ) 1 := by
  ext t
  simp [unitIntervalEquiv_coord]

private lemma volume_unitIoo_toReal :
    (MeasureTheory.volume {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Ioo (0 : ℝ) 1}).toReal =
      1 := by
  have hmeas : MeasurableSet {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Ioo (0 : ℝ) 1} :=
    measurableSet_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable
  rw [← unitIntervalEquiv_measurePreserving.measure_preimage hmeas.nullMeasurableSet,
    unitIntervalEquiv_preimage_Ioo, Real.volume_Ioo]
  norm_num

private lemma setIntegral_unitIoo_eq_intervalIntegral (g : ℝ → ℝ) :
    (∫ x in {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Ioo (0 : ℝ) 1}, g (x 0)) =
      ∫ t in (0 : ℝ)..1, g t := by
  have hmp := unitIntervalEquiv_measurePreserving
  have heq : (∫ x in {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Ioo (0 : ℝ) 1}, g (x 0)) =
      ∫ t in Set.Ioo (0 : ℝ) 1, g t := by
    rw [← unitIntervalEquiv_preimage_Ioo]
    exact (hmp.setIntegral_preimage_emb unitIntervalEquiv.measurableEmbedding
      (fun x ↦ g (x 0)) _).symm
  rw [heq, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one]

private lemma intervalIntegral_weight_unit :
    ∫ t in (0 : ℝ)..1, (10 ^ 8 : ℝ) * (1 + t) = (3 / 2 : ℝ) * 10 ^ 8 := by
  let G : ℝ → ℝ := fun t ↦ (10 ^ 8 : ℝ) * (t + t ^ 2 / 2)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt G ((10 ^ 8 : ℝ) * (1 + t)) t := by
    intro t _
    have h1 := ((hasDerivAt_id' t).add ((hasDerivAt_pow 2 t).div_const 2)).const_mul (10 ^ 8 : ℝ)
    convert h1 using 1
    ring
  have hint : IntervalIntegrable (fun t ↦ (10 ^ 8 : ℝ) * (1 + t)) volume 0 1 :=
    (by fun_prop : Continuous fun t ↦ (10 ^ 8 : ℝ) * (1 + t)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [G]
  norm_num

private lemma intervalIntegral_unweighted_f_unit :
    ∫ t in (0 : ℝ)..1, (t ^ 2 - (46 / 45 : ℝ) * t + (8 / 45 : ℝ)) * 1 = 0 := by
  let G : ℝ → ℝ := fun t ↦ t ^ 3 / 3 - (23 / 45 : ℝ) * t ^ 2 + (8 / 45 : ℝ) * t
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt G ((t ^ 2 - (46 / 45 : ℝ) * t + (8 / 45 : ℝ)) * 1) t := by
    intro t _
    have h1 := ((hasDerivAt_pow 3 t).div_const 3).sub ((hasDerivAt_pow 2 t).const_mul (23 / 45 : ℝ))
    have h2 := h1.add ((hasDerivAt_id' t).const_mul (8 / 45 : ℝ))
    convert h2 using 1
    ring
  have hint : IntervalIntegrable (fun t ↦ (t ^ 2 - (46 / 45 : ℝ) * t + (8 / 45 : ℝ)) * 1)
      volume 0 1 :=
    (by fun_prop : Continuous fun t ↦
      (t ^ 2 - (46 / 45 : ℝ) * t + (8 / 45 : ℝ)) * 1).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [G]
  norm_num

private lemma intervalIntegral_weighted_f_unit :
    ∫ t in (0 : ℝ)..1,
      (t ^ 2 - (46 / 45 : ℝ) * t + (8 / 45 : ℝ)) * ((10 ^ 8 : ℝ) * (1 + t)) =
      -(1 / 540 : ℝ) * 10 ^ 8 := by
  let G : ℝ → ℝ :=
    fun t ↦ (10 ^ 8 : ℝ) * (t ^ 4 / 4 - (1 / 135 : ℝ) * t ^ 3 - (19 / 45 : ℝ) * t ^ 2 +
      (8 / 45 : ℝ) * t)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt G
        ((t ^ 2 - (46 / 45 : ℝ) * t + (8 / 45 : ℝ)) * ((10 ^ 8 : ℝ) * (1 + t))) t := by
    intro t _
    have h1 := ((hasDerivAt_pow 4 t).div_const 4).sub ((hasDerivAt_pow 3 t).const_mul (1 / 135 : ℝ))
    have h2 := h1.sub ((hasDerivAt_pow 2 t).const_mul (19 / 45 : ℝ))
    have h3 := (h2.add ((hasDerivAt_id' t).const_mul (8 / 45 : ℝ))).const_mul (10 ^ 8 : ℝ)
    convert h3 using 1
    ring
  have hint : IntervalIntegrable
      (fun t ↦ (t ^ 2 - (46 / 45 : ℝ) * t + (8 / 45 : ℝ)) * ((10 ^ 8 : ℝ) * (1 + t)))
      volume 0 1 :=
    (by fun_prop : Continuous fun t ↦
      (t ^ 2 - (46 / 45 : ℝ) * t + (8 / 45 : ℝ)) *
        ((10 ^ 8 : ℝ) * (1 + t))).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [G]
  norm_num

private lemma intervalIntegral_sq_unweighted_unit :
    ∫ t in (0 : ℝ)..1,
      ((t ^ 2 - (46 / 45 : ℝ) * t + (8 / 45 : ℝ)) * ((10 ^ 8 : ℝ) * (1 + t))) ^ 2 =
      (10 ^ 16 : ℝ) * (892 / 70875 : ℝ) := by
  let G : ℝ → ℝ := fun t ↦ (10 ^ 16 : ℝ) * (
    t ^ 7 / 7 - (1 / 135 : ℝ) * t ^ 6 - (3419 / 10125 : ℝ) * t ^ 5 +
    (199 / 2025 : ℝ) * t ^ 4 + (476 / 2025 : ℝ) * t ^ 3 -
    (304 / 2025 : ℝ) * t ^ 2 + (64 / 2025 : ℝ) * t)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt G
        (((t ^ 2 - (46 / 45 : ℝ) * t + (8 / 45 : ℝ)) * ((10 ^ 8 : ℝ) * (1 + t))) ^ 2) t := by
    intro t _
    have h1 := ((hasDerivAt_pow 7 t).div_const 7).sub
      ((hasDerivAt_pow 6 t).const_mul (1 / 135 : ℝ))
    have h2 := h1.sub ((hasDerivAt_pow 5 t).const_mul (3419 / 10125 : ℝ))
    have h3 := h2.add ((hasDerivAt_pow 4 t).const_mul (199 / 2025 : ℝ))
    have h4 := h3.add ((hasDerivAt_pow 3 t).const_mul (476 / 2025 : ℝ))
    have h5 := h4.sub ((hasDerivAt_pow 2 t).const_mul (304 / 2025 : ℝ))
    have h6 := (h5.add ((hasDerivAt_id' t).const_mul (64 / 2025 : ℝ))).const_mul (10 ^ 16 : ℝ)
    convert h6 using 1
    ring
  have hint : IntervalIntegrable
      (fun t ↦ ((t ^ 2 - (46 / 45 : ℝ) * t + (8 / 45 : ℝ)) * ((10 ^ 8 : ℝ) * (1 + t))) ^ 2)
      volume 0 1 :=
    (by fun_prop : Continuous fun t ↦
      ((t ^ 2 - (46 / 45 : ℝ) * t + (8 / 45 : ℝ)) *
        ((10 ^ 8 : ℝ) * (1 + t))) ^ 2).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [G]
  norm_num

private lemma intervalIntegral_sq_weighted_unit :
    ∫ t in (0 : ℝ)..1,
      (((t ^ 2 - (46 / 45 : ℝ) * t + (8 / 45 : ℝ)) - -(1 / 810 : ℝ)) *
        ((10 ^ 8 : ℝ) * (1 + t))) ^ 2 =
      (10 ^ 16 : ℝ) * (892 / 70875 + 7 / 1968300 : ℝ) := by
  let G : ℝ → ℝ := fun t ↦ (10 ^ 16 : ℝ) * (
    t ^ 7 / 7 - (1 / 135 : ℝ) * t ^ 6 - (1138 / 3375 : ℝ) * t ^ 5 +
    (1802 / 18225 : ℝ) * t ^ 4 + (461269 / 1968300 : ℝ) * t ^ 3 -
    (19807 / 131220 : ℝ) * t ^ 2 + (841 / 26244 : ℝ) * t)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt G
        ((((t ^ 2 - (46 / 45 : ℝ) * t + (8 / 45 : ℝ)) - -(1 / 810 : ℝ)) *
          ((10 ^ 8 : ℝ) * (1 + t))) ^ 2) t := by
    intro t _
    have h1 := ((hasDerivAt_pow 7 t).div_const 7).sub
      ((hasDerivAt_pow 6 t).const_mul (1 / 135 : ℝ))
    have h2 := h1.sub ((hasDerivAt_pow 5 t).const_mul (1138 / 3375 : ℝ))
    have h3 := h2.add ((hasDerivAt_pow 4 t).const_mul (1802 / 18225 : ℝ))
    have h4 := h3.add ((hasDerivAt_pow 3 t).const_mul (461269 / 1968300 : ℝ))
    have h5 := h4.sub ((hasDerivAt_pow 2 t).const_mul (19807 / 131220 : ℝ))
    have h6 := (h5.add ((hasDerivAt_id' t).const_mul (841 / 26244 : ℝ))).const_mul (10 ^ 16 : ℝ)
    convert h6 using 1
    ring
  have hint : IntervalIntegrable
      (fun t ↦ (((t ^ 2 - (46 / 45 : ℝ) * t + (8 / 45 : ℝ)) - -(1 / 810 : ℝ)) *
        ((10 ^ 8 : ℝ) * (1 + t))) ^ 2)
      volume 0 1 :=
    (by fun_prop : Continuous fun t ↦
      (((t ^ 2 - (46 / 45 : ℝ) * t + (8 / 45 : ℝ)) - -(1 / 810 : ℝ)) *
        ((10 ^ 8 : ℝ) * (1 + t))) ^ 2).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [G]
  norm_num

/-- Explicit $1$-dimensional counterexample refuting the uncorrected constant $K_3 = |E| / v(E)$
in the unweighted average comparison inequality for $p = 2$. -/
theorem appendixA_false_constant_counterexample :
    let E : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Ioo (0 : ℝ) 1}
    let v : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (10 ^ 8 : ℝ) * (1 + x 0)
    let f : EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun x ↦ x 0 ^ 2 - (46 / 45 : ℝ) * x 0 + (8 / 45 : ℝ)
    constWeightedLpNorm 2 E v (fun x ↦ f x - constWeightedAvg E v f) >
      (1 + (MeasureTheory.volume E).toReal / ∫ x in E, v x) *
        constWeightedLpNorm 2 E v
          (fun x ↦ f x - constWeightedAvg E (fun _ ↦ 1) f) := by
  dsimp only
  set E : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Ioo (0 : ℝ) 1}
  set v : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (10 ^ 8 : ℝ) * (1 + x 0)
  set f : EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun x ↦ x 0 ^ 2 - (46 / 45 : ℝ) * x 0 + (8 / 45 : ℝ)
  have hvol : (MeasureTheory.volume E).toReal = 1 := volume_unitIoo_toReal
  have hv_int : ∫ x in E, v x = (3 / 2 : ℝ) * 10 ^ 8 := by
    rw [setIntegral_unitIoo_eq_intervalIntegral (fun t ↦ (10 ^ 8 : ℝ) * (1 + t))]
    exact intervalIntegral_weight_unit
  have havg_unw : constWeightedAvg E (fun _ ↦ 1) f = 0 := by
    rw [constWeightedAvg_def]
    have hf_unw : ∫ x in E, f x * 1 = 0 := by
      rw [setIntegral_unitIoo_eq_intervalIntegral
        (fun t ↦ (t ^ 2 - (46 / 45 : ℝ) * t + (8 / 45 : ℝ)) * 1)]
      exact intervalIntegral_unweighted_f_unit
    rw [hf_unw, mul_zero]
  have havg_v : constWeightedAvg E v f = -(1 / 810 : ℝ) := by
    rw [constWeightedAvg_def, hv_int]
    have hfv_int : ∫ x in E, f x * v x = -(1 / 540 : ℝ) * 10 ^ 8 := by
      rw [setIntegral_unitIoo_eq_intervalIntegral
        (fun t ↦ (t ^ 2 - (46 / 45 : ℝ) * t + (8 / 45 : ℝ)) * ((10 ^ 8 : ℝ) * (1 + t)))]
      exact intervalIntegral_weighted_f_unit
    rw [hfv_int]
    norm_num
  have hnorm_lhs : constWeightedLpNorm 2 E v (fun x ↦ f x - constWeightedAvg E v f) =
      ((10 ^ 16 : ℝ) * (892 / 70875 + 7 / 1968300 : ℝ)) ^ (1 / 2 : ℝ) := by
    rw [constWeightedLpNorm_def, havg_v]
    have habs_sq : (fun x ↦ |(f x - -(1 / 810 : ℝ)) * v x| ^ (2 : ℝ)) =
        fun x ↦ (((x 0 ^ 2 - (46 / 45 : ℝ) * x 0 + (8 / 45 : ℝ)) - -(1 / 810 : ℝ)) *
          ((10 ^ 8 : ℝ) * (1 + x 0))) ^ 2 := by
      ext x
      simp only [Real.rpow_two, sq_abs, f, v]
    dsimp only [E]
    rw [habs_sq, setIntegral_unitIoo_eq_intervalIntegral
      (fun t ↦ (((t ^ 2 - (46 / 45 : ℝ) * t + (8 / 45 : ℝ)) - -(1 / 810 : ℝ)) *
        ((10 ^ 8 : ℝ) * (1 + t))) ^ 2), intervalIntegral_sq_weighted_unit]
  have hnorm_rhs : constWeightedLpNorm 2 E v
      (fun x ↦ f x - constWeightedAvg E (fun _ ↦ 1) f) =
      ((10 ^ 16 : ℝ) * (892 / 70875 : ℝ)) ^ (1 / 2 : ℝ) := by
    rw [constWeightedLpNorm_def, havg_unw]
    have habs_sq : (fun x ↦ |(f x - 0) * v x| ^ (2 : ℝ)) =
        fun x ↦ ((x 0 ^ 2 - (46 / 45 : ℝ) * x 0 + (8 / 45 : ℝ)) *
          ((10 ^ 8 : ℝ) * (1 + x 0))) ^ 2 := by
      ext x
      simp only [sub_zero, Real.rpow_two, sq_abs, f, v]
    dsimp only [E]
    rw [habs_sq, setIntegral_unitIoo_eq_intervalIntegral
      (fun t ↦ ((t ^ 2 - (46 / 45 : ℝ) * t + (8 / 45 : ℝ)) *
        ((10 ^ 8 : ℝ) * (1 + t))) ^ 2), intervalIntegral_sq_unweighted_unit]
  rw [gt_iff_lt, hnorm_lhs, hnorm_rhs, hvol, hv_int]
  set c : ℝ := 1 + 1 / ((3 / 2 : ℝ) * 10 ^ 8)
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hc_eq : c = (c ^ 2) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast c 2, ← Real.rpow_mul hc_pos.le]
    norm_num
  have hmul_rpow : c * ((10 ^ 16 : ℝ) * (892 / 70875 : ℝ)) ^ (1 / 2 : ℝ) =
      (c ^ 2 * ((10 ^ 16 : ℝ) * (892 / 70875 : ℝ))) ^ (1 / 2 : ℝ) := by
    nth_rw 1 [hc_eq]
    rw [← Real.mul_rpow (sq_nonneg c) (by positivity)]
  rw [hmul_rpow]
  refine Real.rpow_lt_rpow (by positivity) ?_ (by norm_num)
  dsimp [c]
  norm_num

/-- Verification that the counterexample domain, weight, and test function satisfy all standing
smoothness, domain, positivity, and integrability hypotheses. -/
theorem appendixA_counterexample_admissible :
    let E : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Ioo (0 : ℝ) 1}
    let v : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (10 ^ 8 : ℝ) * (1 + x 0)
    let f : EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun x ↦ x 0 ^ 2 - (46 / 45 : ℝ) * x 0 + (8 / 45 : ℝ)
    IsOpen E ∧ Bornology.IsBounded E ∧ IsConnected E ∧ MeasurableSet E ∧
      (MeasureTheory.volume E).toReal = 1 ∧
      ContDiff ℝ ⊤ v ∧ (∀ x ∈ closure E, 0 < v x) ∧
      ContDiff ℝ ⊤ f ∧ 0 < ∫ x in E, v x ∧
      IntegrableOn (fun x ↦ v x ^ (2 : ℝ)) E volume ∧
      IntegrableOn (fun x ↦ |f x * v x| ^ (2 : ℝ)) E volume ∧
      IntegrableOn (fun x ↦ (v x)⁻¹ ^ ((2 : ℝ) / (2 - 1))) E volume := by
  dsimp only
  set E : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Ioo (0 : ℝ) 1}
  set K : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Icc (0 : ℝ) 1}
  set v : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (10 ^ 8 : ℝ) * (1 + x 0)
  set f : EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun x ↦ x 0 ^ 2 - (46 / 45 : ℝ) * x 0 + (8 / 45 : ℝ)
  have hcoord_cont : Continuous fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0 :=
    PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0
  have hcoord_smooth : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
    (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff
  have hE_open : IsOpen E := isOpen_Ioo.preimage hcoord_cont
  have hE_meas : MeasurableSet E := hE_open.measurableSet
  have hE_bdd : Bornology.IsBounded E := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Real.norm_eq_abs,
      sq_abs, Real.sqrt_sq_eq_abs]
    exact (abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩).le
  have hcont_equiv : Continuous unitIntervalEquiv :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.continuous.comp
      (continuous_pi fun _ ↦ continuous_id)
  have hE_conn : IsConnected E := by
    have himg : E = unitIntervalEquiv '' Set.Ioo (0 : ℝ) 1 := by
      ext x
      simp only [E, Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · intro hx
        refine ⟨x 0, hx, ?_⟩
        ext i
        fin_cases i
        rfl
      · rintro ⟨t, ht, rfl⟩
        exact ht
    rw [himg]
    exact isConnected_Ioo zero_lt_one |>.image unitIntervalEquiv hcont_equiv.continuousOn
  have hE_vol : (MeasureTheory.volume E).toReal = 1 := volume_unitIoo_toReal
  have hv_smooth : ContDiff ℝ ⊤ v := by
    dsimp [v]
    fun_prop
  have hf_smooth : ContDiff ℝ ⊤ f := by
    dsimp [f]
    fun_prop
  have hEK : E ⊆ K := fun _ hx ↦ Set.Ioo_subset_Icc_self hx
  have hv_K_pos : ∀ x ∈ K, 0 < v x := fun x hx ↦ by dsimp [v]; linarith [hx.1]
  have hv_closure_pos : ∀ x ∈ closure E, 0 < v x := fun x hx ↦
    hv_K_pos x (closure_minimal hEK (isClosed_Icc.preimage hcoord_cont) hx)
  have hv_int_pos : 0 < ∫ x in E, v x := by
    rw [setIntegral_unitIoo_eq_intervalIntegral (fun t ↦ (10 ^ 8 : ℝ) * (1 + t)),
      intervalIntegral_weight_unit]
    norm_num
  have hK_compact : IsCompact K := by
    have himg : K = unitIntervalEquiv '' Set.Icc (0 : ℝ) 1 := by
      ext x
      simp only [K, Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · intro hx
        refine ⟨x 0, hx, ?_⟩
        ext i
        fin_cases i
        rfl
      · rintro ⟨t, ht, rfl⟩
        exact ht
    rw [himg]
    exact isCompact_Icc.image hcont_equiv
  have hvp_int : IntegrableOn (fun x ↦ v x ^ (2 : ℝ)) E volume := by
    have hcontOn : ContinuousOn (fun x ↦ v x ^ (2 : ℝ)) K :=
      hv_smooth.continuous.continuousOn.rpow_const fun _ _ ↦ Or.inr (by norm_num)
    exact (hcontOn.integrableOn_compact hK_compact).mono_set hEK
  have hfv_int : IntegrableOn (fun x ↦ |f x * v x| ^ (2 : ℝ)) E volume := by
    have hcontOn : ContinuousOn (fun x ↦ |f x * v x| ^ (2 : ℝ)) K :=
      (continuous_abs.comp (hf_smooth.continuous.mul hv_smooth.continuous)).continuousOn.rpow_const
        fun _ _ ↦ Or.inr (by norm_num)
    exact (hcontOn.integrableOn_compact hK_compact).mono_set hEK
  have hvinv_int : IntegrableOn (fun x ↦ (v x)⁻¹ ^ ((2 : ℝ) / (2 - 1))) E volume := by
    have hcontOn : ContinuousOn (fun x ↦ (v x)⁻¹ ^ ((2 : ℝ) / (2 - 1))) K := by
      have hsub : ContinuousOn (fun x ↦ (v x)⁻¹) K :=
        hv_smooth.continuous.continuousOn.inv₀ fun x hx ↦ (hv_K_pos x hx).ne'
      exact hsub.rpow_const fun _ _ ↦ Or.inr (by norm_num)
    exact (hcontOn.integrableOn_compact hK_compact).mono_set hEK
  exact ⟨hE_open, hE_bdd, hE_conn, hE_meas, hE_vol, hv_smooth, hv_closure_pos, hf_smooth,
    hv_int_pos, hvp_int, hfv_int, hvinv_int⟩

/-- Intended-domain sanity check instantiating `constantExponent_poincare_equivalences` on the
counterexample domain and weight for $p = 2$. -/
theorem appendixA_counterexample_equivalences_inhabited :
    let E : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Ioo (0 : ℝ) 1}
    let v : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (10 ^ 8 : ℝ) * (1 + x 0)
    (∃ C₁ > 0, ∃ C₂ > 0, ∀ f : EuclideanSpace ℝ (Fin 1) → ℝ,
      IntegrableOn (fun x ↦ |f x * v x| ^ (2 : ℝ)) E volume →
        constWeightedLpNorm 2 E v (fun x ↦ f x - constWeightedAvg E v f) ≤
          C₁ * constWeightedLpNorm 2 E v
            (fun x ↦ f x - constWeightedAvg E (constWeight 2 v) f) ∧
        constWeightedLpNorm 2 E v
          (fun x ↦ f x - constWeightedAvg E (constWeight 2 v) f) ≤
          C₂ * constWeightedLpNorm 2 E v (fun x ↦ f x - constWeightedAvg E v f)) ∧
    (∃ C₃ > 0, ∀ f : EuclideanSpace ℝ (Fin 1) → ℝ,
      IntegrableOn (fun x ↦ |f x * v x| ^ (2 : ℝ)) E volume →
        constWeightedLpNorm 2 E v (fun x ↦ f x - constWeightedAvg E v f) ≤
          C₃ * constWeightedLpNorm 2 E v
            (fun x ↦ f x - constWeightedAvg E (fun _ ↦ 1) f)) ∧
    (∃ C₄ > 0, ∀ f : EuclideanSpace ℝ (Fin 1) → ℝ,
      IntegrableOn (fun x ↦ |f x * v x| ^ (2 : ℝ)) E volume →
        constWeightedLpNorm 2 E v
          (fun x ↦ f x - constWeightedAvg E (fun _ ↦ 1) f) ≤
          C₄ * constWeightedLpNorm 2 E v (fun x ↦ f x - constWeightedAvg E v f)) := by
  dsimp only
  set E : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Ioo (0 : ℝ) 1}
  set v : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (10 ^ 8 : ℝ) * (1 + x 0)
  have hadm := appendixA_counterexample_admissible
  dsimp only at hadm
  obtain ⟨_, hEb, _, hE_meas, hE_vol, hv_smooth, hv_closure, _, hv_int, hvp, _, hvinv⟩ := hadm
  have hvpos : ∀ᵐ x ∂(volume.restrict E), 0 < v x :=
    (ae_restrict_mem hE_meas).mono fun x hx ↦ hv_closure x (subset_closure hx)
  have hv0 : 0 ≤ᵐ[volume.restrict E] v := hvpos.mono fun _ h ↦ h.le
  have hEpos : 0 < (MeasureTheory.volume E).toReal := by
    rw [hE_vol]
    exact zero_lt_one
  obtain ⟨h1, h2, h3⟩ := constantExponent_poincare_equivalences (n := 1) (p := 2) (E := E) (v := v)
    one_lt_two hEb hEpos hv_smooth.continuous.aestronglyMeasurable hv0 hv_int hvp
  exact ⟨h1, h2, h3 hvpos hvinv⟩

end Counterexample

end Papers.arxiv_2108_09514
