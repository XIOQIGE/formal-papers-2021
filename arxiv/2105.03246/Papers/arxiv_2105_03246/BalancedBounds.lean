module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ehud Friedgut, Gil Kalai, and Assaf Naor,
"FKN, first proof, rewritten", arXiv:2105.03246 (v1, 2021-05-06),
https://arxiv.org/abs/2105.03246. Original paper copyright (c) 2021 Ehud Friedgut, Gil Kalai,
and Assaf Naor, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2105_03246.Defs

/-!
# Balanced Degree-One Spectral Bounds and Witnesses (`arxiv-2105.03246`)

Degree-one Walsh–Fourier projection identities, antipodal $L^1$–$L^2$ spectral lower bounds for
balanced $\{0, 1\}$-valued Boolean functions, normalized degree-one projections, exact dictator
and anti-dictator $L^2$ distances, non-vacuity/sharpness witnesses, and the $\delta = 0$
counterexample to the literal strict-inequality formulation of Theorem `` from
Friedgut–Kalai–Naor, *FKN, first proof, rewritten* (`arXiv:2105.03246v1`), corresponding to
`main.tex` (lines 105–114, 122–157).

## Main declarations

- `Papers.arxiv_2105_03246.fourierLevelProj_one_eq_sum_singleton`,
  `Papers.arxiv_2105_03246.fourierLevelProj_one_antipodal`,
  `Papers.arxiv_2105_03246.cubeLpNorm_two_fourierLevelProj_one_sq_eq_sum`,
  `Papers.arxiv_2105_03246.cubeInner_self_fourierLevelProj_one`: degree-one Walsh–Fourier
  projection identities.
- `Papers.arxiv_2105_03246.IsZeroOneValued.cubeLpNorm_two_fourierLevelProj_one_sq`,
  `Papers.arxiv_2105_03246.IsZeroOneValued.highDegreeFourierWeight_le_quarter`,
  `Papers.arxiv_2105_03246.IsZeroOneValued.cubeLpNorm_two_fourierLevelProj_one_le_half_sub`:
  spectral and antipodal $L^1$–$L^2$ bounds for balanced $\{0, 1\}$-valued functions.
- `Papers.arxiv_2105_03246.fknNormalizedLinear`,
  `Papers.arxiv_2105_03246.IsZeroOneValued.cubeLpNorm_two_fknNormalizedLinear`,
  `Papers.arxiv_2105_03246.IsZeroOneValued.div_le_cubeLpNorm_one_fknNormalizedLinear`:
  $L^2$-normalized linear projection $h = f^{=1} / \|f^{=1}\|_2$ and its $L^1$ lower bounds.
- `Papers.arxiv_2105_03246.IsZeroOneValued.cubeLpNorm_two_sub_coordBit_sq`,
  `Papers.arxiv_2105_03246.IsZeroOneValued.cubeLpNorm_two_sub_antiCoordBit_sq`,
  `Papers.arxiv_2105_03246.IsZeroOneValued.min_cubeLpNorm_two_sub_coordBit_antiCoordBit_sq`:
  exact squared $L^2$ distances from a balanced function to coordinate dictators/anti-dictators.
- `Papers.arxiv_2105_03246.not_fkn_strict_constant_bound_zero`,
  `Papers.arxiv_2105_03246.not_friedgut_kalai_naor_strict_unconditional`,
  `Papers.arxiv_2105_03246.exists_balanced_isZeroOneValued_lt_quarter_fin_two`,
  `Papers.arxiv_2105_03246.exists_balanced_highDegreeFourierWeight_eq_quarter_fin_two`:
  strict-inequality counterexample and non-vacuity/sharpness witnesses on `Fin 2 → Bool`.
-/

public section
noncomputable section

namespace Papers.arxiv_2105_03246

open BooleanFunction
open scoped BigOperators BooleanFunction

local notation "Ω[" ι "]" => (ι → Bool)

/-! ### Balanced Degree-One Spectral and $L^1$–$L^2$ Bounds -/

section BalancedBounds
variable {ι : Type*} [Fintype ι]

/-- Singleton Walsh expansion of the degree-1 projection:
$f^{=1}(x) = \sum_{i \in \iota} \widehat{f}(\{i\})\,\chi_{\{i\}}(x)$. -/
theorem fourierLevelProj_one_eq_sum_singleton (f : Ω[ι] → ℝ) (x : Ω[ι]) :
    fourierLevelProj 1 f x = ∑ i : ι, fourierCoeff f {i} * walshChar {i} x := by
  rw [fourierLevelProj_def, Finset.powersetCard_one, Finset.sum_map]; rfl

/-- Oddness of the degree-1 projection under the antipodal map:
$f^{=1}(\bar{x}) = -f^{=1}(x)$. -/
theorem fourierLevelProj_one_antipodal (f : Ω[ι] → ℝ) (x : Ω[ι]) :
    fourierLevelProj 1 f (antipodal x) = -fourierLevelProj 1 f x := by
  rw [fourierLevelProj_one_eq_sum_singleton, fourierLevelProj_one_eq_sum_singleton,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [walshChar_antipodal]; simp

/-- Walsh–Fourier coefficients of `BooleanFunction.fourierLevelProj 1 f`. -/
theorem fourierCoeff_fourierLevelProj_one (f : Ω[ι] → ℝ) (S : Finset ι) :
    fourierCoeff (fourierLevelProj 1 f) S = if S.card = 1 then fourierCoeff f S else 0 := by
  classical
  have hfn : fourierLevelProj 1 f = fun x ↦ ∑ i : ι, fourierCoeff f {i} * walshChar {i} x :=
    funext (fourierLevelProj_one_eq_sum_singleton f)
  rw [hfn, fourierCoeff_sum]
  simp_rw [fourierCoeff_smul, fourierCoeff_walshChar]
  split_ifs with hcard
  · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard
    subst hi
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji])
      (fun hm ↦ absurd (Finset.mem_univ i) hm)]
    simp
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hne : ({i} : Finset ι) ≠ S := fun h ↦ hcard (by rw [← h, Finset.card_singleton])
    simp [hne]

/-- Parseval identity for the degree-1 projection:
$\|f^{=1}\|_2^2 = \sum_{i \in \iota} \widehat{f}(\{i\})^2$. -/
theorem cubeLpNorm_two_fourierLevelProj_one_sq_eq_sum (f : Ω[ι] → ℝ) :
    cubeLpNorm 2 (fourierLevelProj 1 f) ^ 2 = ∑ i : ι, fourierCoeff f {i} ^ 2 := by
  classical
  rw [cubeLpNorm_two_sq, parseval]
  simp_rw [fourierCoeff_fourierLevelProj_one]
  have hpow : ∀ S : Finset ι, (if S.card = 1 then fourierCoeff f S else 0) ^ 2 =
      if S.card = 1 then fourierCoeff f S ^ 2 else 0 := fun S ↦ by split_ifs <;> simp
  simp_rw [hpow, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  have hflt : Finset.univ.filter (fun S : Finset ι ↦ S.card = 1) =
      (Finset.univ : Finset ι).powersetCard 1 := by ext S; simp [Finset.mem_powersetCard]
  rw [hflt, Finset.powersetCard_one, Finset.sum_map]; rfl

/-- Orthogonal projection inner-product identity:
$\langle f, f^{=1} \rangle = \|f^{=1}\|_2^2$. -/
theorem cubeInner_self_fourierLevelProj_one (f : Ω[ι] → ℝ) :
    cubeInner f (fourierLevelProj 1 f) = cubeLpNorm 2 (fourierLevelProj 1 f) ^ 2 := by
  classical
  rw [plancherel, cubeLpNorm_two_sq, parseval]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [fourierCoeff_fourierLevelProj_one]; split_ifs <;> ring

/-- For balanced $\{0, 1\}$-valued $f$ ($\|f\|_2^2 = 1/2$),
$\|f^{=1}\|_2^2 = 1/4 - \delta(f)$. -/
theorem IsZeroOneValued.cubeLpNorm_two_fourierLevelProj_one_sq {f : Ω[ι] → ℝ}
    (hf : IsZeroOneValued f) (hp : cubeLpNorm 2 f ^ 2 = 1 / 2) :
    cubeLpNorm 2 (fourierLevelProj 1 f) ^ 2 = 1 / 4 - highDegreeFourierWeight f := by
  have hsplit := fourierCoeff_empty_sq_add_sum_singleton_add_highDegreeFourierWeight f
  have h0 : fourierCoeff f ∅ = 1 / 2 := by
    rw [fourierCoeff_empty, ← hf.cubeLpNorm_two_sq_eq_cubeExpect, hp]
  rw [← cubeLpNorm_two_fourierLevelProj_one_sq_eq_sum, h0, hp] at hsplit; linarith

/-- For balanced $\{0, 1\}$-valued $f$ ($\|f\|_2^2 = 1/2$), $\delta(f) \le 1/4$. -/
theorem IsZeroOneValued.highDegreeFourierWeight_le_quarter {f : Ω[ι] → ℝ}
    (hf : IsZeroOneValued f) (hp : cubeLpNorm 2 f ^ 2 = 1 / 2) :
    highDegreeFourierWeight f ≤ 1 / 4 := by
  linarith [hf.cubeLpNorm_two_fourierLevelProj_one_sq hp,
    sq_nonneg (cubeLpNorm 2 (fourierLevelProj 1 f))]

/-- Antipodal pairing $L^1$ bound for $\{0, 1\}$-valued functions:
$\langle f, f^{=1} \rangle \le \frac{1}{2} \|f^{=1}\|_1$. -/
theorem IsZeroOneValued.cubeInner_fourierLevelProj_one_le_half_cubeLpNorm_one {f : Ω[ι] → ℝ}
    (hf : IsZeroOneValued f) :
    cubeInner f (fourierLevelProj 1 f) ≤ (1 / 2 : ℝ) * cubeLpNorm 1 (fourierLevelProj 1 f) := by
  have hid : cubeInner f (fourierLevelProj 1 f) =
      cubeExpect (fun x ↦ fourierLevelProj 1 f x * ((f x - f (antipodal x)) / 2)) := by
    have hanti : cubeExpect (fun x ↦ f (antipodal x) * fourierLevelProj 1 f (antipodal x)) =
        cubeInner f (fourierLevelProj 1 f) := by
      rw [cubeExpect_antipodal (fun x ↦ f x * fourierLevelProj 1 f x), cubeInner_def]
    have hneg : cubeExpect (fun x ↦ f (antipodal x) * fourierLevelProj 1 f x) =
        -cubeInner f (fourierLevelProj 1 f) := by
      rw [← hanti, ← cubeExpect_neg]
      exact congr_arg cubeExpect (funext fun x ↦ by rw [fourierLevelProj_one_antipodal]; ring)
    have havg : (fun x : Ω[ι] ↦ fourierLevelProj 1 f x * ((f x - f (antipodal x)) / 2)) =
        fun x ↦ (1 / 2 : ℝ) * (f x * fourierLevelProj 1 f x -
          f (antipodal x) * fourierLevelProj 1 f x) := funext fun x ↦ by ring
    rw [havg, cubeExpect_smul, cubeExpect_sub, ← cubeInner_def, hneg]; ring
  rw [hid, cubeLpNorm_one, ← cubeExpect_smul]
  refine cubeExpect_mono fun x ↦ ?_
  have hdiff : |(f x - f (antipodal x)) / 2| ≤ 1 / 2 := by
    rw [abs_le]; constructor <;>
      linarith [hf.nonneg x, hf.le_one x, hf.nonneg (antipodal x), hf.le_one (antipodal x)]
  calc fourierLevelProj 1 f x * ((f x - f (antipodal x)) / 2)
      ≤ |fourierLevelProj 1 f x * ((f x - f (antipodal x)) / 2)| := le_abs_self _
    _ = |fourierLevelProj 1 f x| * |(f x - f (antipodal x)) / 2| := abs_mul _ _
    _ ≤ |fourierLevelProj 1 f x| * (1 / 2) := mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)
    _ = (1 / 2 : ℝ) * |fourierLevelProj 1 f x| := mul_comm _ _

/-- For balanced $\{0, 1\}$-valued $f$ ($\|f\|_2^2 = 1/2$),
$1/4 - \delta(f) \le \frac{1}{2} \|f^{=1}\|_1$. -/
theorem IsZeroOneValued.one_div_four_sub_highDegreeFourierWeight_le_half_cubeLpNorm_one
    {f : Ω[ι] → ℝ} (hf : IsZeroOneValued f) (hp : cubeLpNorm 2 f ^ 2 = 1 / 2) :
    1 / 4 - highDegreeFourierWeight f ≤ (1 / 2 : ℝ) * cubeLpNorm 1 (fourierLevelProj 1 f) := by
  rw [← hf.cubeLpNorm_two_fourierLevelProj_one_sq hp, ← cubeInner_self_fourierLevelProj_one]
  exact hf.cubeInner_fourierLevelProj_one_le_half_cubeLpNorm_one

/-- For balanced $\{0, 1\}$-valued $f$ ($\|f\|_2^2 = 1/2$),
$1/2 - 2\,\delta(f) \le \|f^{=1}\|_1$. -/
theorem IsZeroOneValued.half_sub_two_mul_le_cubeLpNorm_one_fourierLevelProj_one
    {f : Ω[ι] → ℝ} (hf : IsZeroOneValued f) (hp : cubeLpNorm 2 f ^ 2 = 1 / 2) :
    1 / 2 - 2 * highDegreeFourierWeight f ≤ cubeLpNorm 1 (fourierLevelProj 1 f) := by
  linarith [hf.one_div_four_sub_highDegreeFourierWeight_le_half_cubeLpNorm_one hp]

/-- For balanced $\{0, 1\}$-valued $f$ ($\|f\|_2^2 = 1/2$),
$\|f^{=1}\|_2 = \sqrt{1/4 - \delta(f)}$. -/
theorem IsZeroOneValued.cubeLpNorm_two_fourierLevelProj_one_eq_sqrt {f : Ω[ι] → ℝ}
    (hf : IsZeroOneValued f) (hp : cubeLpNorm 2 f ^ 2 = 1 / 2) :
    cubeLpNorm 2 (fourierLevelProj 1 f) = Real.sqrt (1 / 4 - highDegreeFourierWeight f) := by
  rw [← Real.sqrt_sq (cubeLpNorm_nonneg 2 _), hf.cubeLpNorm_two_fourierLevelProj_one_sq hp]

/-- For balanced $\{0, 1\}$-valued $f$ ($\|f\|_2^2 = 1/2$),
$\|f^{=1}\|_2 \le 1/2 - \delta(f)$. -/
theorem IsZeroOneValued.cubeLpNorm_two_fourierLevelProj_one_le_half_sub {f : Ω[ι] → ℝ}
    (hf : IsZeroOneValued f) (hp : cubeLpNorm 2 f ^ 2 = 1 / 2) :
    cubeLpNorm 2 (fourierLevelProj 1 f) ≤ 1 / 2 - highDegreeFourierWeight f := by
  have hsq : cubeLpNorm 2 (fourierLevelProj 1 f) ^ 2 ≤
      (1 / 2 - highDegreeFourierWeight f) ^ 2 := by
    rw [hf.cubeLpNorm_two_fourierLevelProj_one_sq hp]
    nlinarith [sq_nonneg (highDegreeFourierWeight f)]
  have hle := hf.highDegreeFourierWeight_le_quarter hp
  nlinarith [cubeLpNorm_nonneg 2 (fourierLevelProj 1 f)]

/-- $L^2$-normalized degree-one projection $h := f^{=1} / \|f^{=1}\|_2$. -/
def fknNormalizedLinear (f : Ω[ι] → ℝ) (x : Ω[ι]) : ℝ :=
  fourierLevelProj 1 f x / cubeLpNorm 2 (fourierLevelProj 1 f)

lemma fknNormalizedLinear_def (f : Ω[ι] → ℝ) (x : Ω[ι]) :
    fknNormalizedLinear f x =
      fourierLevelProj 1 f x / cubeLpNorm 2 (fourierLevelProj 1 f) := by rfl

/-- Walsh–Fourier coefficients of `Papers.arxiv_2105_03246.fknNormalizedLinear f`. -/
theorem fourierCoeff_fknNormalizedLinear (f : Ω[ι] → ℝ) (S : Finset ι) :
    fourierCoeff (fknNormalizedLinear f) S =
      if S.card = 1 then fourierCoeff f S / cubeLpNorm 2 (fourierLevelProj 1 f) else 0 := by
  have hfn : fknNormalizedLinear f =
      fun x ↦ (cubeLpNorm 2 (fourierLevelProj 1 f))⁻¹ * fourierLevelProj 1 f x :=
    funext fun x ↦ by rw [fknNormalizedLinear_def, div_eq_inv_mul]
  rw [hfn, fourierCoeff_smul, fourierCoeff_fourierLevelProj_one]; split_ifs <;> ring

@[simp]
lemma fourierCoeff_fknNormalizedLinear_singleton (f : Ω[ι] → ℝ) (i : ι) :
    fourierCoeff (fknNormalizedLinear f) {i} =
      fourierCoeff f {i} / cubeLpNorm 2 (fourierLevelProj 1 f) := by
  rw [fourierCoeff_fknNormalizedLinear]; simp

/-- Linear Walsh expansion of `Papers.arxiv_2105_03246.fknNormalizedLinear f`:
$h(x) = \sum_{i \in \iota} \widehat{h}(\{i\})\,\chi_{\{i\}}(x)$. -/
theorem fknNormalizedLinear_eq_sum_singleton (f : Ω[ι] → ℝ) (x : Ω[ι]) :
    fknNormalizedLinear f x =
      ∑ i : ι, fourierCoeff (fknNormalizedLinear f) {i} * walshChar {i} x := by
  rw [fknNormalizedLinear_def, fourierLevelProj_one_eq_sum_singleton, div_eq_mul_inv,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [fourierCoeff_fknNormalizedLinear_singleton, div_eq_mul_inv]; ring

/-- For balanced $\{0, 1\}$-valued $f$ with $\delta(f) < 1/4$, $\|f^{=1}\|_2 > 0$. -/
theorem IsZeroOneValued.cubeLpNorm_two_fourierLevelProj_one_pos {f : Ω[ι] → ℝ}
    (hf : IsZeroOneValued f) (hp : cubeLpNorm 2 f ^ 2 = 1 / 2)
    (hδ : highDegreeFourierWeight f < 1 / 4) : 0 < cubeLpNorm 2 (fourierLevelProj 1 f) := by
  have hsq : 0 < cubeLpNorm 2 (fourierLevelProj 1 f) ^ 2 := by
    rw [hf.cubeLpNorm_two_fourierLevelProj_one_sq hp]; linarith
  nlinarith [cubeLpNorm_nonneg 2 (fourierLevelProj 1 f)]

/-- Unit $L^2$-norm identity for `Papers.arxiv_2105_03246.fknNormalizedLinear f` whenever
$\|f^{=1}\|_2 > 0$. -/
theorem cubeLpNorm_two_fknNormalizedLinear_of_pos {f : Ω[ι] → ℝ}
    (hpos : 0 < cubeLpNorm 2 (fourierLevelProj 1 f)) :
    cubeLpNorm 2 (fknNormalizedLinear f) = 1 := by
  have hfn : fknNormalizedLinear f =
      fun x ↦ (cubeLpNorm 2 (fourierLevelProj 1 f))⁻¹ * fourierLevelProj 1 f x :=
    funext fun x ↦ by rw [fknNormalizedLinear_def, div_eq_inv_mul]
  rw [hfn, cubeLpNorm_smul zero_lt_two, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']

/-- For balanced $\{0, 1\}$-valued $f$ with $\delta(f) < 1/4$, $\|h\|_2 = 1$. -/
theorem IsZeroOneValued.cubeLpNorm_two_fknNormalizedLinear {f : Ω[ι] → ℝ}
    (hf : IsZeroOneValued f) (hp : cubeLpNorm 2 f ^ 2 = 1 / 2)
    (hδ : highDegreeFourierWeight f < 1 / 4) : cubeLpNorm 2 (fknNormalizedLinear f) = 1 :=
  cubeLpNorm_two_fknNormalizedLinear_of_pos (hf.cubeLpNorm_two_fourierLevelProj_one_pos hp hδ)

/-- For balanced $\{0, 1\}$-valued $f$ with $\delta(f) < 1/4$, the linear Fourier coefficients
of $h = f^{=1} / \|f^{=1}\|_2$ satisfy $\sum_{i \in \iota} \widehat{h}(\{i\})^2 = 1$. -/
theorem IsZeroOneValued.sum_fourierCoeff_fknNormalizedLinear_singleton_sq {f : Ω[ι] → ℝ}
    (hf : IsZeroOneValued f) (hp : cubeLpNorm 2 f ^ 2 = 1 / 2)
    (hδ : highDegreeFourierWeight f < 1 / 4) :
    ∑ i : ι, fourierCoeff (fknNormalizedLinear f) {i} ^ 2 = 1 := by
  have hpos := hf.cubeLpNorm_two_fourierLevelProj_one_pos hp hδ
  simp_rw [fourierCoeff_fknNormalizedLinear_singleton, div_pow, div_eq_mul_inv, ← Finset.sum_mul,
    ← cubeLpNorm_two_fourierLevelProj_one_sq_eq_sum]
  exact mul_inv_cancel₀ (sq_pos_of_pos hpos).ne'

/-- Ratio lower bound on the $L^1$ norm of `Papers.arxiv_2105_03246.fknNormalizedLinear f`:
$\frac{1/2 - 2\delta(f)}{1/2 - \delta(f)} \le \|h\|_1$. -/
theorem IsZeroOneValued.div_le_cubeLpNorm_one_fknNormalizedLinear {f : Ω[ι] → ℝ}
    (hf : IsZeroOneValued f) (hp : cubeLpNorm 2 f ^ 2 = 1 / 2)
    (hδ : highDegreeFourierWeight f < 1 / 4) :
    (1 / 2 - 2 * highDegreeFourierWeight f) / (1 / 2 - highDegreeFourierWeight f) ≤
      cubeLpNorm 1 (fknNormalizedLinear f) := by
  have hpos := hf.cubeLpNorm_two_fourierLevelProj_one_pos hp hδ
  have hfn : fknNormalizedLinear f =
      fun x ↦ (cubeLpNorm 2 (fourierLevelProj 1 f))⁻¹ * fourierLevelProj 1 f x :=
    funext fun x ↦ by rw [fknNormalizedLinear_def, div_eq_inv_mul]
  rw [hfn, cubeLpNorm_smul zero_lt_one, abs_of_pos (inv_pos.mpr hpos), inv_mul_eq_div]
  have hnum : 0 ≤ 1 / 2 - 2 * highDegreeFourierWeight f := by linarith
  calc (1 / 2 - 2 * highDegreeFourierWeight f) / (1 / 2 - highDegreeFourierWeight f)
      ≤ (1 / 2 - 2 * highDegreeFourierWeight f) / cubeLpNorm 2 (fourierLevelProj 1 f) :=
        div_le_div_of_nonneg_left hnum hpos (hf.cubeLpNorm_two_fourierLevelProj_one_le_half_sub hp)
    _ ≤ cubeLpNorm 1 (fourierLevelProj 1 f) / cubeLpNorm 2 (fourierLevelProj 1 f) :=
        div_le_div_of_nonneg_right
          (hf.half_sub_two_mul_le_cubeLpNorm_one_fourierLevelProj_one hp) hpos.le

/-- Linear lower bound on the $L^1$ norm of `Papers.arxiv_2105_03246.fknNormalizedLinear f`:
$1 - 4\,\delta(f) \le \|h\|_1$. -/
theorem IsZeroOneValued.one_sub_four_mul_le_cubeLpNorm_one_fknNormalizedLinear {f : Ω[ι] → ℝ}
    (hf : IsZeroOneValued f) (hp : cubeLpNorm 2 f ^ 2 = 1 / 2)
    (hδ : highDegreeFourierWeight f < 1 / 4) :
    1 - 4 * highDegreeFourierWeight f ≤ cubeLpNorm 1 (fknNormalizedLinear f) := by
  have hden_pos : 0 < 1 / 2 - highDegreeFourierWeight f := by linarith
  have hδ_nn := highDegreeFourierWeight_nonneg f
  have hratio : 1 - 4 * highDegreeFourierWeight f ≤
      (1 / 2 - 2 * highDegreeFourierWeight f) / (1 / 2 - highDegreeFourierWeight f) := by
    rw [le_div_iff₀ hden_pos]; nlinarith
  exact hratio.trans (hf.div_le_cubeLpNorm_one_fknNormalizedLinear hp hδ)

/-- Exact squared $L^2$ distance from a balanced $\{0, 1\}$-valued function $g$ to the coordinate
dictator $x_i$: $\|g - x_i\|_2^2 = 1/2 + \widehat{g}(\{i\})$. -/
theorem IsZeroOneValued.cubeLpNorm_two_sub_coordBit_sq {g : Ω[ι] → ℝ} (hg : IsZeroOneValued g)
    (hp : cubeLpNorm 2 g ^ 2 = 1 / 2) (i : ι) :
    cubeLpNorm 2 (g - coordBit i) ^ 2 = 1 / 2 + fourierCoeff g {i} := by
  have hg_exp : cubeExpect g = 1 / 2 := by rw [← hg.cubeLpNorm_two_sq_eq_cubeExpect, hp]
  have hinner : cubeInner g (coordBit i) = (1 / 2 - fourierCoeff g {i}) / 2 := by
    have hpt : (fun x : Ω[ι] ↦ g x * coordBit i x) =
        fun x ↦ (1 / 2 : ℝ) * (g x - g x * walshChar {i} x) := funext fun x ↦ by
      rw [coordBit_eq_one_sub_walshChar_div_two]; ring
    rw [cubeInner_def, hpt, cubeExpect_smul, cubeExpect_sub, hg_exp, ← cubeInner_def,
      ← fourierCoeff_def]
    ring
  have hexp : (fun x : Ω[ι] ↦ (g x - coordBit i x) ^ 2) =
      fun x ↦ (g x ^ 2 + coordBit i x ^ 2) - 2 * (g x * coordBit i x) := funext fun x ↦ by ring
  rw [cubeLpNorm_two_sq]
  change cubeExpect (fun x ↦ (g x - coordBit i x) ^ 2) = _
  rw [hexp, cubeExpect_sub, cubeExpect_add, cubeExpect_smul, ← cubeLpNorm_two_sq,
    ← cubeLpNorm_two_sq, ← cubeInner_def, hp, cubeLpNorm_two_coordBit_sq, hinner]
  ring

/-- Exact squared $L^2$ distance from a balanced $\{0, 1\}$-valued function $g$ to the coordinate
anti-dictator $1 - x_i$: $\|g - (1 - x_i)\|_2^2 = 1/2 - \widehat{g}(\{i\})$. -/
theorem IsZeroOneValued.cubeLpNorm_two_sub_antiCoordBit_sq {g : Ω[ι] → ℝ} (hg : IsZeroOneValued g)
    (hp : cubeLpNorm 2 g ^ 2 = 1 / 2) (i : ι) :
    cubeLpNorm 2 (g - antiCoordBit i) ^ 2 = 1 / 2 - fourierCoeff g {i} := by
  have hpt : (fun x : Ω[ι] ↦ (g x - antiCoordBit i x) ^ 2) =
      fun x ↦ ((g x - coordBit i x) ^ 2 + 2 * (g x * (2 * coordBit i x - 1))) +
        (1 - 2 * coordBit i x) := funext fun x ↦ by rw [antiCoordBit_def]; ring
  have hinner : cubeExpect (fun x ↦ g x * (2 * coordBit i x - 1)) = -fourierCoeff g {i} := by
    have hpt2 : (fun x : Ω[ι] ↦ g x * (2 * coordBit i x - 1)) =
        fun x ↦ -(g x * walshChar {i} x) := funext fun x ↦ by
      rw [coordBit_eq_one_sub_walshChar_div_two]; ring
    rw [hpt2, cubeExpect_neg, ← cubeInner_def, ← fourierCoeff_def]
  have hlin : cubeExpect (fun x ↦ 1 - 2 * coordBit i x) = 0 := by
    rw [cubeExpect_sub, cubeExpect_const, cubeExpect_smul, cubeExpect_coordBit]; ring
  have hsub : cubeExpect (fun x ↦ (g x - coordBit i x) ^ 2) = 1 / 2 + fourierCoeff g {i} := by
    simpa only [cubeLpNorm_two_sq, Pi.sub_apply] using hg.cubeLpNorm_two_sub_coordBit_sq hp i
  rw [cubeLpNorm_two_sq]
  change cubeExpect (fun x ↦ (g x - antiCoordBit i x) ^ 2) = _
  rw [hpt, cubeExpect_add, cubeExpect_add, cubeExpect_smul, hinner, hlin, hsub]; ring

/-- Minimum squared $L^2$ distance from a balanced $\{0, 1\}$-valued function $g$ to the pair
$\{x_i, 1 - x_i\}$ equals $1/2 - |\widehat{g}(\{i\})|$. -/
theorem IsZeroOneValued.min_cubeLpNorm_two_sub_coordBit_antiCoordBit_sq {g : Ω[ι] → ℝ}
    (hg : IsZeroOneValued g) (hp : cubeLpNorm 2 g ^ 2 = 1 / 2) (i : ι) :
    min (cubeLpNorm 2 (g - coordBit i) ^ 2) (cubeLpNorm 2 (g - antiCoordBit i) ^ 2) =
      1 / 2 - |fourierCoeff g {i}| := by
  rw [hg.cubeLpNorm_two_sub_coordBit_sq hp i, hg.cubeLpNorm_two_sub_antiCoordBit_sq hp i]
  rcases le_total 0 (fourierCoeff g {i}) with hnonneg | hnonpos
  · rw [abs_of_nonneg hnonneg, min_eq_right (by linarith)]
  · rw [abs_of_nonpos hnonpos, min_eq_left (by linarith)]; ring

end BalancedBounds

/-! ### Non-Vacuity Witnesses and Statement-Discrepancy Counterexample -/

section Witnesses

/-- Counterexample witness at $\delta = 0$ for the strict-inequality formulation of the main
theorem in `main.tex`: for every $n \in \mathbb{N}$ and every pair
of constants $K', K \in \mathbb{R}$, the constant zero function has $\delta = 0$ and $p = 0$,
refuting all four disjuncts when `p < K' * δ` and `1 - K' * δ < p` are strict. -/
theorem not_fkn_strict_constant_bound_zero (n : ℕ) (K' K : ℝ) :
    ∃ f : Ω[Fin n] → ℝ, IsZeroOneValued f ∧ highDegreeFourierWeight f = 0 ∧
      ¬ (cubeLpNorm 2 f ^ 2 < K' * highDegreeFourierWeight f ∨
        1 - K' * highDegreeFourierWeight f < cubeLpNorm 2 f ^ 2 ∨
        (∃ i : Fin n, cubeLpNorm 2 (f - coordBit i) ^ 2 ≤ K * highDegreeFourierWeight f) ∨
        (∃ i : Fin n, cubeLpNorm 2 (f - antiCoordBit i) ^ 2 ≤
          K * highDegreeFourierWeight f)) := by
  refine ⟨0, isZeroOneValued_zero, highDegreeFourierWeight_zero, fun h ↦ ?_⟩
  rw [highDegreeFourierWeight_zero, cubeLpNorm_zero zero_lt_two] at h
  rcases h with h1 | h2 | ⟨i, hi⟩ | ⟨i, hi⟩
  · linarith
  · linarith
  · rw [zero_sub, show (-coordBit i : Ω[Fin n] → ℝ) = fun x ↦ -coordBit i x from rfl,
      cubeLpNorm_neg, cubeLpNorm_two_coordBit_sq] at hi
    linarith
  · rw [zero_sub, show (-antiCoordBit i : Ω[Fin n] → ℝ) = fun x ↦ -antiCoordBit i x from rfl,
      cubeLpNorm_neg, cubeLpNorm_two_antiCoordBit_sq] at hi
    linarith

/-- Direct negation of the literal unconditional strict-inequality formulation of Theorem
`` (`main.tex`, lines 108–113): no constants $K', K \in \mathbb{R}$ make the strict
bound hold for all $n \in \mathbb{N}$ and all $\{0, 1\}$-valued $f$. -/
theorem not_friedgut_kalai_naor_strict_unconditional :
    ¬ ∃ K' K : ℝ, ∀ (n : ℕ) (f : Ω[Fin n] → ℝ), IsZeroOneValued f →
      cubeLpNorm 2 f ^ 2 < K' * highDegreeFourierWeight f ∨
        1 - K' * highDegreeFourierWeight f < cubeLpNorm 2 f ^ 2 ∨
        (∃ i : Fin n, cubeLpNorm 2 (f - coordBit i) ^ 2 ≤ K * highDegreeFourierWeight f) ∨
        (∃ i : Fin n, cubeLpNorm 2 (f - antiCoordBit i) ^ 2 ≤
          K * highDegreeFourierWeight f) := by
  rintro ⟨K', K, h⟩
  obtain ⟨f, hf, _, hnot⟩ := not_fkn_strict_constant_bound_zero 1 K' K
  exact hnot (h 1 f hf)

/-- Non-vacuity witness on `Fin 2 → Bool`: `coordBit 0` is balanced, $\{0, 1\}$-valued, and has
vanishing high-degree tail, so `fknNormalizedLinear` has unit $L^2$ norm. -/
theorem exists_balanced_isZeroOneValued_lt_quarter_fin_two :
    ∃ f : Ω[Fin 2] → ℝ, IsZeroOneValued f ∧ cubeLpNorm 2 f ^ 2 = 1 / 2 ∧
      highDegreeFourierWeight f < 1 / 4 ∧ cubeLpNorm 2 (fknNormalizedLinear f) = 1 := by
  have h0 : highDegreeFourierWeight (coordBit (0 : Fin 2)) = 0 := by
    rw [highDegreeFourierWeight_def]
    refine Finset.sum_eq_zero fun S hS ↦ ?_
    rw [fourierCoeff_coordBit]
    have hcard := (Finset.mem_filter.mp hS).2
    have hne0 : S ≠ ∅ := fun h ↦ by simp [h] at hcard
    have hne1 : S ≠ {0} := fun h ↦ by simp [h] at hcard
    simp [hne0, hne1]
  exact ⟨coordBit 0, isZeroOneValued_coordBit 0, cubeLpNorm_two_coordBit_sq 0, by linarith,
    (isZeroOneValued_coordBit 0).cubeLpNorm_two_fknNormalizedLinear
      (cubeLpNorm_two_coordBit_sq 0) (by linarith)⟩

/-- Sharpness witness for the normalization threshold $\delta(f) < 1/4$: two-bit parity on
`Fin 2 → Bool` is balanced and $\{0, 1\}$-valued with $\delta(f) = 1/4$ and $f^{=1} = 0$. -/
theorem exists_balanced_highDegreeFourierWeight_eq_quarter_fin_two :
    ∃ f : Ω[Fin 2] → ℝ, IsZeroOneValued f ∧ cubeLpNorm 2 f ^ 2 = 1 / 2 ∧
      highDegreeFourierWeight f = 1 / 4 ∧ fourierLevelProj 1 f = 0 := by
  let f : Ω[Fin 2] → ℝ := fun x ↦ (1 - walshChar Finset.univ x) / 2
  have hf_zo : IsZeroOneValued f := isZeroOneValued_iff.mpr fun x ↦ by
    dsimp [f]
    rcases walshChar_eq_one_or_neg_one (Finset.univ : Finset (Fin 2)) x with h | h <;>
      [exact Or.inl (by simp [h]); exact Or.inr (by norm_num [h])]
  have hfc : ∀ S : Finset (Fin 2),
      fourierCoeff f S = if S = ∅ then 1 / 2 else if S = Finset.univ then -(1 / 2) else 0 := by
    intro S
    have hfn : f = fun x ↦ (1 / 2 : ℝ) * 1 - (1 / 2 : ℝ) * walshChar Finset.univ x :=
      funext fun x ↦ by dsimp [f]; ring
    rw [hfn, fourierCoeff_sub, fourierCoeff_smul, fourierCoeff_smul, fourierCoeff_const,
      fourierCoeff_walshChar]
    by_cases h0 : S = ∅
    · subst h0; simp [show (Finset.univ : Finset (Fin 2)) ≠ ∅ by decide]
    · have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr h0
      by_cases hu : S = Finset.univ
      · subst hu; simp [h0]
      · simp [h0, hne, hu, Ne.symm hu]
  have hsing : ∀ i : Fin 2, fourierCoeff f {i} = 0 := fun i ↦ by
    have hne0 : ({i} : Finset (Fin 2)) ≠ ∅ := Finset.singleton_ne_empty i
    have hneu : ({i} : Finset (Fin 2)) ≠ Finset.univ := fun h ↦ by
      have hc := congr_arg Finset.card h; simp at hc
    simp [hfc {i}, hne0, hneu]
  have hp : cubeLpNorm 2 f ^ 2 = 1 / 2 := by
    rw [hf_zo.cubeLpNorm_two_sq_eq_cubeExpect, ← fourierCoeff_empty, hfc]; simp
  have hproj : fourierLevelProj 1 f = 0 := by
    ext x; rw [fourierLevelProj_one_eq_sum_singleton]
    exact Finset.sum_eq_zero fun i _ ↦ by simp [hsing i]
  have hδ : highDegreeFourierWeight f = 1 / 4 := by
    have hsplit := fourierCoeff_empty_sq_add_sum_singleton_add_highDegreeFourierWeight f
    simp_rw [hsing, zero_pow two_ne_zero, Finset.sum_const_zero] at hsplit
    rw [hfc ∅, hp] at hsplit; simp only [↓reduceIte] at hsplit; linarith
  exact ⟨f, hf_zo, hp, hδ, hproj⟩

end Witnesses

end Papers.arxiv_2105_03246
