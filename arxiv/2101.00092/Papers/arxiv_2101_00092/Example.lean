module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yijin Zhang, Honggang Li, Maoming Jin,
   Zongbing Lin, "Fuzzy Rate Analysis of Operators and its Applications in Linear Spaces",
   arXiv:2101.00092 (v1), https://arxiv.org/abs/2101.00092. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Papers.arxiv_2101_00092.Defs

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2 Example and Fuzzy Rate Evaluation

This module formalizes the planar ellipse membership example and the follow-up fuzzy rate
calculation for the diagonal scaling operator `(x, y) ↦ (x, b * y)` on `ℝ × ℝ`.

## Main declarations

- `Papers.«arxiv-2101.00092».ellipseCurve`: planar ellipse `x ^ 2 + lam * y ^ 2 = r ^ 2`.
- `Papers.«arxiv-2101.00092».ellipseMembership`: Gaussian-type curve membership function.
- `Papers.«arxiv-2101.00092».diagOperator`: linear operator `(x, y) ↦ (x, b * y)` on `ℝ × ℝ`.
- `Papers.«arxiv-2101.00092».ellipseFamily`: one-parameter family `{ellipseMembership mu r}`
  over `mu > 0` for fixed `r`.
- `Papers.«arxiv-2101.00092».fuzzyRate_diagOperator_eq_top`,
  `Papers.«arxiv-2101.00092».hasFuzzyRate_diagOperator`,
  `Papers.«arxiv-2101.00092».fuzzyRate_diagOperator_eq_ofReal`,
  `Papers.«arxiv-2101.00092».fuzzyRateReal_diagOperator_eq`: exact fuzzy rates of `diagOperator`.

## Source correspondence

Formalizes Example 2.1 (`main.tex:133-188`, `\label{e3.47}`) and the follow-up calculation
(`main.tex:216-228`) of `main.tex` (`arXiv:2101.00092v1`):

- Eq. (2.1) (`main.tex:141`): `ellipseCurve`.
- Eq. (2.2) (`main.tex:146-152`, `\label{e3.47}`): `ellipseMembership`.
- Example 2.1 evaluations (`main.tex:155-188`): `ellipseMembership_zero_right`,
  `ellipseMembership_sqrt2_sqrt6`, `ellipseMembership_diag`, `diagOperator`,
  `ellipseMembership_diagOperator`, `ellipseMembership_diagOperator_ratio`,
  `ellipseMembership_diagOperator_sqrt2`.
- Follow-up calculation (`main.tex:216-228`, under the standing `b ≠ 0` condition from
  `main.tex:166`): `ellipseFamily`, `fuzzyRate_diagOperator_eq_top`,
  `hasFuzzyRate_diagOperator`, `fuzzyRate_diagOperator_eq_ofReal`,
  `fuzzyRateReal_diagOperator_eq`.
-/

public section

namespace Papers.arxiv_2101_00092

open unitInterval
open scoped ENNReal

section EllipseMembership

/-- Planar ellipse centered at the origin with parameters `lam` and `r`, defined as the set of
points `(x, y) : ℝ × ℝ` satisfying `x ^ 2 + lam * y ^ 2 = r ^ 2`. -/
def ellipseCurve (lam r : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ^ 2 + lam * p.2 ^ 2 = r ^ 2}

/-- Definitional unfolding of `ellipseCurve`. -/
lemma ellipseCurve_def (lam r : ℝ) :
    ellipseCurve lam r = {p | p.1 ^ 2 + lam * p.2 ^ 2 = r ^ 2} := by
  unfold ellipseCurve
  rfl

/-- Membership characterization for `ellipseCurve`. -/
@[simp]
theorem mem_ellipseCurve_iff {lam r : ℝ} {p : ℝ × ℝ} :
    p ∈ ellipseCurve lam r ↔ p.1 ^ 2 + lam * p.2 ^ 2 = r ^ 2 :=
  Iff.rfl

private lemma exp_neg_sq_mem_unitInterval (x : ℝ) :
    Real.exp (-(x ^ 2)) ∈ unitInterval :=
  ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg x))⟩

/-- Membership function for belonging to `ellipseCurve mu r` on `ℝ × ℝ`, taking value `1` on
`ellipseCurve mu r`, `Real.exp (-((lam - mu) ^ 2))` on `ellipseCurve lam r` when `p.1 ^ 2 < r ^ 2`
and `p.2 ≠ 0` (so `lam = (r ^ 2 - p.1 ^ 2) / p.2 ^ 2`), and `0` otherwise. -/
noncomputable def ellipseMembership (mu r : ℝ) (p : ℝ × ℝ) : unitInterval := by
  classical
  exact if p ∈ ellipseCurve mu r then 1
  else if p.1 ^ 2 < r ^ 2 ∧ p.2 ≠ 0 then
    ⟨Real.exp (-((((r ^ 2 - p.1 ^ 2) / p.2 ^ 2) - mu) ^ 2)),
      exp_neg_sq_mem_unitInterval (((r ^ 2 - p.1 ^ 2) / p.2 ^ 2) - mu)⟩
  else 0

/-- `ellipseMembership mu r` evaluates to `1` at every point on `ellipseCurve mu r`. -/
theorem ellipseMembership_eq_one_of_mem {mu r : ℝ} {p : ℝ × ℝ} (hp : p ∈ ellipseCurve mu r) :
    ellipseMembership mu r p = 1 := by
  unfold ellipseMembership
  split_ifs
  rfl

/-- Evaluation of `ellipseMembership mu r` at a point on `ellipseCurve lam r` with `0 < lam` and
`p.2 ≠ 0`. -/
theorem ellipseMembership_of_mem_curve {mu lam r : ℝ} {p : ℝ × ℝ}
    (hlam : 0 < lam) (hp : p ∈ ellipseCurve lam r) (hp2 : p.2 ≠ 0) :
    (ellipseMembership mu r p : ℝ) = Real.exp (-((lam - mu) ^ 2)) := by
  rw [mem_ellipseCurve_iff] at hp
  have hsq : 0 < p.2 ^ 2 := sq_pos_of_ne_zero hp2
  have hp1 : p.1 ^ 2 < r ^ 2 := by nlinarith
  have hdiv : (r ^ 2 - p.1 ^ 2) / p.2 ^ 2 = lam := by
    rw [show r ^ 2 - p.1 ^ 2 = lam * p.2 ^ 2 by linarith]
    exact mul_div_cancel_right₀ lam hsq.ne'
  unfold ellipseMembership
  split_ifs with hmu hcond
  · rw [mem_ellipseCurve_iff] at hmu
    have hmul : lam * p.2 ^ 2 = mu * p.2 ^ 2 := by linarith
    have heq : lam = mu := mul_right_cancel₀ hsq.ne' hmul
    simp [heq]
  · change Real.exp (-((((r ^ 2 - p.1 ^ 2) / p.2 ^ 2) - mu) ^ 2)) = Real.exp (-((lam - mu) ^ 2))
    rw [hdiv]
  · exact False.elim (hcond ⟨hp1, hp2⟩)

/-- `ellipseMembership mu r` is strictly positive at every point on `ellipseCurve lam r` with
`0 < lam`. -/
theorem ellipseMembership_pos_of_mem_curve {mu lam r : ℝ} {p : ℝ × ℝ}
    (hlam : 0 < lam) (hp : p ∈ ellipseCurve lam r) :
    0 < ellipseMembership mu r p := by
  by_cases hp2 : p.2 = 0
  · have hmem : p ∈ ellipseCurve mu r := by
      rw [mem_ellipseCurve_iff] at hp ⊢
      rw [hp2] at hp ⊢
      linarith
    rw [ellipseMembership_eq_one_of_mem hmem]
    exact zero_lt_one
  · rw [← unitInterval.coe_pos]
    unfold ellipseMembership
    split_ifs with hmu hcond
    · exact zero_lt_one
    · exact Real.exp_pos _
    · rw [mem_ellipseCurve_iff] at hp
      have hsq : 0 < p.2 ^ 2 := sq_pos_of_ne_zero hp2
      have hlt : p.1 ^ 2 < r ^ 2 := by nlinarith
      exact False.elim (hcond ⟨hlt, hp2⟩)

/-- `ellipseMembership mu r` vanishes at any point outside `ellipseCurve lam r` for all `lam > 0`,
assuming `0 < mu`. -/
theorem ellipseMembership_eq_zero_of_not_mem {mu r : ℝ} {p : ℝ × ℝ}
    (hmu : 0 < mu) (hnot : ∀ lam > 0, p ∉ ellipseCurve lam r) :
    ellipseMembership mu r p = 0 := by
  unfold ellipseMembership
  split_ifs with h1 h2
  · exact False.elim (hnot mu hmu h1)
  · rcases h2 with ⟨hlt, hp2⟩
    have hpos : 0 < p.2 ^ 2 := sq_pos_of_ne_zero hp2
    have hlam : 0 < (r ^ 2 - p.1 ^ 2) / p.2 ^ 2 := div_pos (sub_pos.mpr hlt) hpos
    refine False.elim (hnot _ hlam ?_)
    rw [mem_ellipseCurve_iff, div_mul_cancel₀ _ hpos.ne']
    ring
  · rfl

end EllipseMembership

section ExampleEvaluations

/-- Diagonal linear operator `(x, y) ↦ (x, b * y)` on `ℝ × ℝ`. -/
def diagOperator (b : ℝ) : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ where
  toFun p := (p.1, b * p.2)
  map_add' p q := by ext <;> simp [mul_add]
  map_smul' c p := by ext <;> simp [mul_left_comm]

/-- Pointwise evaluation of `diagOperator b`. -/
@[simp]
theorem diagOperator_apply (b : ℝ) (p : ℝ × ℝ) :
    diagOperator b p = (p.1, b * p.2) := by
  unfold diagOperator
  rfl

/-- Evaluation of `ellipseMembership 1 r` at `(0, r)`. -/
theorem ellipseMembership_zero_right (r : ℝ) :
    ellipseMembership 1 r (0, r) = 1 := by
  apply ellipseMembership_eq_one_of_mem
  simp

/-- Evaluation of `ellipseMembership 1 r` at `(r / √2, r / √6)` for `0 < r`. -/
theorem ellipseMembership_sqrt2_sqrt6 {r : ℝ} (hr : 0 < r) :
    (ellipseMembership 1 r (r / Real.sqrt 2, r / Real.sqrt 6) : ℝ) = Real.exp (-4) := by
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq6 : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hpos6 : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have hmem : (r / Real.sqrt 2, r / Real.sqrt 6) ∈ ellipseCurve 3 r := by
    rw [mem_ellipseCurve_iff]
    dsimp only
    rw [div_pow, div_pow, hsq2, hsq6]
    ring
  have hp2 : (r / Real.sqrt 2, r / Real.sqrt 6).2 ≠ 0 := div_ne_zero hr.ne' hpos6.ne'
  rw [ellipseMembership_of_mem_curve (by norm_num : (0 : ℝ) < 3) hmem hp2]
  norm_num

/-- Evaluation of `ellipseMembership 1 r` at `(r, r)` for `0 < r`. -/
theorem ellipseMembership_diag {r : ℝ} (hr : 0 < r) :
    ellipseMembership 1 r (r, r) = 0 := by
  refine ellipseMembership_eq_zero_of_not_mem zero_lt_one fun lam hlam hmem ↦ ?_
  rw [mem_ellipseCurve_iff] at hmem
  dsimp only at hmem
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hpos : 0 < lam * r ^ 2 := mul_pos hlam hr2
  linarith

/-- Evaluation of `ellipseMembership 1 r` at `diagOperator b (0, r)` for `b ≠ 0` and `0 < r`. -/
theorem ellipseMembership_diagOperator {b r : ℝ} (hb : b ≠ 0) (hr : 0 < r) :
    (ellipseMembership 1 r (diagOperator b (0, r)) : ℝ) =
      Real.exp (-((1 / b ^ 2 - 1) ^ 2)) := by
  have hmem : diagOperator b (0, r) ∈ ellipseCurve (1 / b ^ 2) r := by
    rw [diagOperator_apply, mem_ellipseCurve_iff]
    dsimp only
    field_simp
    ring
  have hlam : 0 < 1 / b ^ 2 := one_div_pos.mpr (sq_pos_of_ne_zero hb)
  have hp2 : (diagOperator b (0, r)).2 ≠ 0 := by
    rw [diagOperator_apply]
    exact mul_ne_zero hb hr.ne'
  exact ellipseMembership_of_mem_curve hlam hmem hp2

/-- Membership ratio of `diagOperator b` at `(0, r)` with respect to `ellipseMembership 1 r`. -/
theorem ellipseMembership_diagOperator_ratio {b r : ℝ} (hb : b ≠ 0) (hr : 0 < r) :
    (ellipseMembership 1 r (diagOperator b (0, r)) : ℝ) /
        (ellipseMembership 1 r (0, r) : ℝ) =
      Real.exp (-((1 / b ^ 2 - 1) ^ 2)) := by
  rw [ellipseMembership_diagOperator hb hr, ellipseMembership_zero_right]
  simp

/-- Specialization of the membership ratio of `diagOperator b` at `r = 1` and `b = √2`. -/
theorem ellipseMembership_diagOperator_sqrt2 :
    (ellipseMembership 1 1 (diagOperator (Real.sqrt 2) (0, 1)) : ℝ) /
        (ellipseMembership 1 1 (0, 1) : ℝ) =
      Real.exp (-(1 / 4 : ℝ)) := by
  have hb : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [ellipseMembership_diagOperator_ratio hb zero_lt_one, Real.sq_sqrt (by norm_num)]
  norm_num

end ExampleEvaluations

section FollowUpRate

/-- One-parameter family `{ellipseMembership mu r | mu > 0}` for a fixed radius parameter `r`. -/
def ellipseFamily (r : ℝ) : Set ((ℝ × ℝ) → unitInterval) :=
  {F | ∃ mu > 0, F = ellipseMembership mu r}

/-- Definitional unfolding of `ellipseFamily`. -/
lemma ellipseFamily_def (r : ℝ) :
    ellipseFamily r = {F | ∃ mu > 0, F = ellipseMembership mu r} := by
  unfold ellipseFamily
  rfl

/-- Membership characterization for `ellipseFamily`. -/
@[simp]
theorem mem_ellipseFamily_iff {r : ℝ} {F : (ℝ × ℝ) → unitInterval} :
    F ∈ ellipseFamily r ↔ ∃ mu > 0, F = ellipseMembership mu r :=
  Iff.rfl

private lemma ellipseFamily_nonempty (r : ℝ) : (ellipseFamily r).Nonempty :=
  ⟨ellipseMembership 1 r, 1, zero_lt_one, rfl⟩

private lemma ellipseMembership_ratio_diagOperator {mu b r : ℝ} (hb : b ≠ 0) (hr : 0 < r) :
    (ellipseMembership mu r (diagOperator b (0, r)) : ℝ) /
        (ellipseMembership mu r (0, r) : ℝ) =
      Real.exp ((1 - 1 / b ^ 4) + 2 * mu * (1 / b ^ 2 - 1)) := by
  have hmem0 : ((0 : ℝ), r) ∈ ellipseCurve 1 r := by simp
  have h0 : (ellipseMembership mu r (0, r) : ℝ) = Real.exp (-((1 - mu) ^ 2)) :=
    ellipseMembership_of_mem_curve zero_lt_one hmem0 hr.ne'
  have hmemB : diagOperator b (0, r) ∈ ellipseCurve (1 / b ^ 2) r := by
    rw [diagOperator_apply, mem_ellipseCurve_iff]
    dsimp only
    field_simp
    ring
  have hlam : 0 < 1 / b ^ 2 := one_div_pos.mpr (sq_pos_of_ne_zero hb)
  have hp2 : (diagOperator b (0, r)).2 ≠ 0 := by
    rw [diagOperator_apply]
    exact mul_ne_zero hb hr.ne'
  have hB : (ellipseMembership mu r (diagOperator b (0, r)) : ℝ) =
      Real.exp (-((1 / b ^ 2 - mu) ^ 2)) :=
    ellipseMembership_of_mem_curve hlam hmemB hp2
  rw [hB, h0, ← Real.exp_sub]
  congr 1
  field_simp
  ring

private lemma ennreal_ratio_diagOperator {mu b r : ℝ} (hb : b ≠ 0) (hr : 0 < r) :
    ENNReal.ofReal (ellipseMembership mu r (diagOperator b (0, r)) : ℝ) /
        ENNReal.ofReal (ellipseMembership mu r (0, r) : ℝ) =
      ENNReal.ofReal (Real.exp ((1 - 1 / b ^ 4) + 2 * mu * (1 / b ^ 2 - 1))) := by
  have hpos : 0 < (ellipseMembership mu r (0, r) : ℝ) :=
    unitInterval.coe_pos.mpr (ellipseMembership_pos_of_mem_curve zero_lt_one (by simp))
  rw [← ENNReal.ofReal_div_of_pos hpos, ellipseMembership_ratio_diagOperator hb hr]

/-- When `0 < r` and `0 < |b| < 1`, the extended fuzzy rate of `diagOperator b` on
`ellipseFamily r` at `(0, r)` equals `⊤`. -/
theorem fuzzyRate_diagOperator_eq_top {b r : ℝ} (hr : 0 < r) (hb0 : 0 < |b|) (hb1 : |b| < 1) :
    fuzzyRate (diagOperator b) (ellipseFamily r) (0, r) = ⊤ := by
  have hb : b ≠ 0 := abs_pos.mp hb0
  have hb_sq : b ^ 2 < 1 := by
    have : |b| ^ 2 < 1 ^ 2 := by nlinarith [abs_nonneg b]
    simpa [sq_abs] using this
  have hc : 0 < 1 / b ^ 2 - 1 := sub_pos.mpr (one_lt_one_div (sq_pos_of_ne_zero hb) hb_sq)
  have hbound : ∀ M : ℝ,
      ENNReal.ofReal M ≤ fuzzyRate (diagOperator b) (ellipseFamily r) (0, r) := by
    intro M
    let a : ℝ := 1 - 1 / b ^ 4
    let mu : ℝ := (max (M - 1 - a) 0 + 1) / (2 * (1 / b ^ 2 - 1))
    have hmu : 0 < mu := by positivity
    have hle_exp : M ≤ Real.exp (a + 2 * mu * (1 / b ^ 2 - 1)) := by
      have hmul : 2 * mu * (1 / b ^ 2 - 1) = max (M - 1 - a) 0 + 1 := by
        dsimp only [mu]
        field_simp [hc.ne']
      have hlin : M ≤ (a + 2 * mu * (1 / b ^ 2 - 1)) + 1 := by
        have := le_max_left (M - 1 - a) 0
        linarith
      exact hlin.trans (Real.add_one_le_exp _)
    have hmem : ellipseMembership mu r ∈ ellipseFamily r :=
      mem_ellipseFamily_iff.mpr ⟨mu, hmu, rfl⟩
    calc
      ENNReal.ofReal M
          ≤ ENNReal.ofReal (Real.exp (a + 2 * mu * (1 / b ^ 2 - 1))) :=
        ENNReal.ofReal_le_ofReal hle_exp
      _ = ENNReal.ofReal (ellipseMembership mu r (diagOperator b (0, r)) : ℝ) /
            ENNReal.ofReal (ellipseMembership mu r (0, r) : ℝ) :=
        (ennreal_ratio_diagOperator hb hr).symm
      _ ≤ fuzzyRate (diagOperator b) (ellipseFamily r) (0, r) :=
        ratio_le_fuzzyRate hmem
  by_contra hne
  have hle := (ENNReal.ofReal_le_iff_le_toReal hne).mp
    (hbound ((fuzzyRate (diagOperator b) (ellipseFamily r) (0, r)).toReal + 1))
  linarith

/-- When `0 < r` and `1 ≤ |b|`, `diagOperator b` has a finite fuzzy rate on `ellipseFamily r`
at `(0, r)`. -/
theorem hasFuzzyRate_diagOperator {b r : ℝ} (hr : 0 < r) (hb1 : 1 ≤ |b|) :
    HasFuzzyRate (diagOperator b) (ellipseFamily r) (0, r) := by
  have hb : b ≠ 0 := abs_pos.mp (by linarith)
  have h1_le_sq : 1 ≤ b ^ 2 := by
    have : 1 ^ 2 ≤ |b| ^ 2 := by nlinarith
    simpa [sq_abs] using this
  have hc : 1 / b ^ 2 - 1 ≤ 0 :=
    sub_nonpos.mpr ((div_le_one (sq_pos_of_ne_zero hb)).mpr h1_le_sq)
  refine hasFuzzyRate_of_le (ellipseFamily_nonempty r) ?_
    (M := Real.exp (1 - 1 / b ^ 4)) ?_
  · intro F hF
    rcases mem_ellipseFamily_iff.mp hF with ⟨mu, _, rfl⟩
    exact ellipseMembership_pos_of_mem_curve zero_lt_one (by simp)
  · intro F hF
    rcases mem_ellipseFamily_iff.mp hF with ⟨mu, hmu, rfl⟩
    rw [ellipseMembership_ratio_diagOperator hb hr]
    exact Real.exp_le_exp.mpr (by nlinarith)

/-- When `0 < r` and `1 ≤ |b|`, the real-valued fuzzy rate of `diagOperator b` on
`ellipseFamily r` at `(0, r)` equals `Real.exp (1 - 1 / b ^ 4)`. -/
theorem fuzzyRateReal_diagOperator_eq {b r : ℝ} (hr : 0 < r) (hb1 : 1 ≤ |b|) :
    fuzzyRateReal (diagOperator b) (ellipseFamily r) (0, r) = Real.exp (1 - 1 / b ^ 4) := by
  have hb : b ≠ 0 := abs_pos.mp (by linarith)
  have h1_le_sq : 1 ≤ b ^ 2 := by
    have : 1 ^ 2 ≤ |b| ^ 2 := by nlinarith
    simpa [sq_abs] using this
  have hc : 1 / b ^ 2 - 1 ≤ 0 :=
    sub_nonpos.mpr ((div_le_one (sq_pos_of_ne_zero hb)).mpr h1_le_sq)
  have hHas : HasFuzzyRate (diagOperator b) (ellipseFamily r) (0, r) :=
    hasFuzzyRate_diagOperator hr hb1
  refine le_antisymm ?_ ?_
  · refine hHas.fuzzyRateReal_le (Real.exp_pos _).le fun F hF ↦ ?_
    rcases mem_ellipseFamily_iff.mp hF with ⟨mu, hmu, rfl⟩
    rw [ellipseMembership_ratio_diagOperator hb hr]
    exact Real.exp_le_exp.mpr (by nlinarith)
  · by_contra hnot
    have hlt : fuzzyRateReal (diagOperator b) (ellipseFamily r) (0, r) <
        Real.exp (1 - 1 / b ^ 4) := lt_of_not_ge hnot
    let R : ℝ := fuzzyRateReal (diagOperator b) (ellipseFamily r) (0, r)
    let a : ℝ := 1 - 1 / b ^ 4
    let c : ℝ := 1 / b ^ 2 - 1
    have hRa_lt : R / Real.exp a < 1 := (div_lt_one (Real.exp_pos a)).mpr hlt
    rcases eq_or_lt_of_le hc with hc0 | hc_neg
    · have hmem : ellipseMembership 1 r ∈ ellipseFamily r :=
        mem_ellipseFamily_iff.mpr ⟨1, zero_lt_one, rfl⟩
      have hle := hHas.ratio_le_fuzzyRateReal hmem
      rw [ellipseMembership_ratio_diagOperator hb hr] at hle
      have heq : 1 - 1 / b ^ 4 + 2 * 1 * (1 / b ^ 2 - 1) = a := by
        rw [hc0]
        ring
      rw [heq] at hle
      exact not_le_of_gt hlt hle
    · have hc_ne : c ≠ 0 := hc_neg.ne
      have hmu : 0 < (1 - R / Real.exp a) / (4 * (-c)) :=
        div_pos (sub_pos.mpr hRa_lt) (mul_pos (by norm_num) (neg_pos.mpr hc_neg))
      let mu : ℝ := (1 - R / Real.exp a) / (4 * (-c))
      have hmem : ellipseMembership mu r ∈ ellipseFamily r :=
        mem_ellipseFamily_iff.mpr ⟨mu, hmu, rfl⟩
      have hle := hHas.ratio_le_fuzzyRateReal hmem
      rw [ellipseMembership_ratio_diagOperator hb hr] at hle
      have hmul : 2 * mu * c = -(1 - R / Real.exp a) / 2 := by
        dsimp only [mu]
        field_simp [hc_ne]
        ring
      have hadd : R / Real.exp a < 2 * mu * c + 1 := by
        rw [hmul]
        linarith
      have hexp : R / Real.exp a < Real.exp (2 * mu * c) :=
        hadd.trans_le (Real.add_one_le_exp _)
      have hmul_exp : R < Real.exp (a + 2 * mu * c) := by
        rw [Real.exp_add, mul_comm]
        exact (div_lt_iff₀ (Real.exp_pos a)).mp hexp
      exact not_le_of_gt hmul_exp hle

/-- When `0 < r` and `1 ≤ |b|`, the extended fuzzy rate of `diagOperator b` on
`ellipseFamily r` at `(0, r)` equals `ENNReal.ofReal (Real.exp (1 - 1 / b ^ 4))`. -/
theorem fuzzyRate_diagOperator_eq_ofReal {b r : ℝ} (hr : 0 < r) (hb1 : 1 ≤ |b|) :
    fuzzyRate (diagOperator b) (ellipseFamily r) (0, r) =
      ENNReal.ofReal (Real.exp (1 - 1 / b ^ 4)) := by
  rw [← (hasFuzzyRate_diagOperator hr hb1).ofReal_fuzzyRateReal,
    fuzzyRateReal_diagOperator_eq hr hb1]

end FollowUpRate

end Papers.arxiv_2101_00092
