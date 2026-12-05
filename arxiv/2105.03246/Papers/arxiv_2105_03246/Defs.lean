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

public import PaperLib.Analysis.BooleanFunction.NoiseOperator

/-!
# Core Definitions for `{0, 1}`-Valued Boolean Functions (`arxiv-2105.03246`)

Core definitions and basic Walsh–Fourier properties of `{0, 1}`-valued Boolean functions,
coordinate dictators/anti-dictators, and the high-degree Fourier tail weight from
Friedgut–Kalai–Naor, *FKN, first proof, rewritten* (`arXiv:2105.03246v1`), corresponding to
Theorem `` (lines 105–114 of `main.tex`).

## Main declarations

- `Papers.arxiv_2105_03246.IsZeroOneValued`,
  `Papers.arxiv_2105_03246.IsZeroOneValued.isBoolValued_one_sub_two_mul`,
  `Papers.arxiv_2105_03246.isZeroOneValued_iff_isBoolValued_two_mul_sub_one`: `{0, 1}`-valued
  functions on `ι → Bool` and bridges to `BooleanFunction.IsBoolValued`.
- `Papers.arxiv_2105_03246.coordBit`, `Papers.arxiv_2105_03246.antiCoordBit`,
  `Papers.arxiv_2105_03246.fourierCoeff_coordBit`,
  `Papers.arxiv_2105_03246.fourierCoeff_antiCoordBit`: coordinate dictators $x_i$ and
  anti-dictators $1 - x_i$ with their exact Walsh–Fourier expansions.
- `Papers.arxiv_2105_03246.highDegreeFourierWeight`,
  `Papers.arxiv_2105_03246.highDegreeFourierWeight_eq_cubeExpect_sub_fourierTruncProj_sq`,
  `Papers.arxiv_2105_03246.fourierCoeff_empty_sq_add_sum_singleton_add_highDegreeFourierWeight`:
  high-degree Fourier tail weight $\delta(f) = \sum_{|S| > 1} \widehat{f}(S)^2$ and its Parseval
  decomposition.
-/

public section
noncomputable section

namespace Papers.arxiv_2105_03246

open BooleanFunction
open scoped BigOperators BooleanFunction
open CommunicationComplexity (boolSign_false boolSign_true)

local notation "Ω[" ι "]" => (ι → Bool)

/-! ### Zero-One Valued Boolean Functions -/

section ZeroOneValued
variable {ι : Type*}

/-- Predicate asserting that $f : (\iota \to \mathrm{Bool}) \to \mathbb{R}$ takes values in
$\{0, 1\}$. -/
def IsZeroOneValued (f : Ω[ι] → ℝ) : Prop := ∀ x, f x = 0 ∨ f x = 1

lemma isZeroOneValued_def (f : Ω[ι] → ℝ) : IsZeroOneValued f = (∀ x, f x = 0 ∨ f x = 1) := by rfl

@[simp, grind =] lemma isZeroOneValued_iff {f : Ω[ι] → ℝ} :
    IsZeroOneValued f ↔ ∀ x, f x = 0 ∨ f x = 1 := by rfl

lemma isZeroOneValued_zero : IsZeroOneValued (0 : Ω[ι] → ℝ) := by intro _; exact Or.inl rfl

lemma isZeroOneValued_const_one : IsZeroOneValued (fun _ : Ω[ι] ↦ 1) := by intro _; exact Or.inr rfl

lemma IsZeroOneValued.nonneg {f : Ω[ι] → ℝ} (hf : IsZeroOneValued f) (x : Ω[ι]) : 0 ≤ f x := by
  rcases hf x with hx | hx <;> simp [hx]

lemma IsZeroOneValued.le_one {f : Ω[ι] → ℝ} (hf : IsZeroOneValued f) (x : Ω[ι]) : f x ≤ 1 := by
  rcases hf x with hx | hx <;> simp [hx]

lemma IsZeroOneValued.sq_eq_self {f : Ω[ι] → ℝ} (hf : IsZeroOneValued f) (x : Ω[ι]) :
    f x ^ 2 = f x := by rcases hf x with hx | hx <;> simp [hx]

lemma IsZeroOneValued.one_sub {f : Ω[ι] → ℝ} (hf : IsZeroOneValued f) :
    IsZeroOneValued (fun x ↦ 1 - f x) := fun x ↦ by
  rcases hf x with hx | hx <;> [exact Or.inr (by simp [hx]); exact Or.inl (by simp [hx])]

lemma IsZeroOneValued.comp_antipodal {f : Ω[ι] → ℝ} (hf : IsZeroOneValued f) :
    IsZeroOneValued (fun x ↦ f (antipodal x)) := fun x ↦ hf (antipodal x)

/-- Converting a $\{0, 1\}$-valued function $f$ to $1 - 2f$ yields a $\{\pm 1\}$-valued
`BooleanFunction.IsBoolValued` function. -/
theorem IsZeroOneValued.isBoolValued_one_sub_two_mul {f : Ω[ι] → ℝ} (hf : IsZeroOneValued f) :
    IsBoolValued (fun x ↦ 1 - 2 * f x) := by
  rw [isBoolValued_iff]; intro x
  rcases hf x with hx | hx <;> [exact Or.inl (by norm_num [hx]); exact Or.inr (by norm_num [hx])]

/-- A function $f : (\iota \to \mathrm{Bool}) \to \mathbb{R}$ is $\{0, 1\}$-valued if and only if
$2f - 1$ takes values in $\{\pm 1\}$. -/
theorem isZeroOneValued_iff_isBoolValued_two_mul_sub_one {f : Ω[ι] → ℝ} :
    IsZeroOneValued f ↔ IsBoolValued (fun x ↦ 2 * f x - 1) := by
  rw [isZeroOneValued_iff, isBoolValued_iff]
  refine ⟨fun hf x ↦ ?_, fun hf x ↦ ?_⟩
  · rcases hf x with hx | hx <;> [exact Or.inr (by norm_num [hx]); exact Or.inl (by norm_num [hx])]
  · rcases hf x with hx | hx <;> [exact Or.inr (by linarith); exact Or.inl (by linarith)]

end ZeroOneValued

section ZeroOneExpect
variable {ι : Type*} [Fintype ι]

/-- For $\{0, 1\}$-valued $f$, $\|f\|_2^2 = \mathbb{E}[f]$. -/
theorem IsZeroOneValued.cubeLpNorm_two_sq_eq_cubeExpect {f : Ω[ι] → ℝ} (hf : IsZeroOneValued f) :
    cubeLpNorm 2 f ^ 2 = cubeExpect f := by
  rw [cubeLpNorm_two_sq]; exact congr_arg cubeExpect (funext hf.sq_eq_self)

lemma IsZeroOneValued.cubeExpect_nonneg {f : Ω[ι] → ℝ} (hf : IsZeroOneValued f) :
    0 ≤ cubeExpect f := BooleanFunction.cubeExpect_nonneg hf.nonneg

lemma IsZeroOneValued.cubeExpect_le_one {f : Ω[ι] → ℝ} (hf : IsZeroOneValued f) :
    cubeExpect f ≤ 1 := (cubeExpect_mono hf.le_one).trans_eq (cubeExpect_const 1)

end ZeroOneExpect

/-! ### Coordinate Dictators, Anti-Dictators, and High-Degree Fourier Tail -/

section CoordBitsAndTail
variable {ι : Type*}

/-- Coordinate dictator $x \mapsto x_i \in \{0, 1\}$ on $\iota \to \mathrm{Bool}$, sending `false`
to $0$ and `true` to $1$. -/
def coordBit (i : ι) (x : Ω[ι]) : ℝ := if x i then 1 else 0

lemma coordBit_def (i : ι) (x : Ω[ι]) : coordBit i x = if x i then 1 else 0 := by rfl

@[simp, grind =] lemma coordBit_apply (i : ι) (x : Ω[ι]) :
    coordBit i x = if x i then 1 else 0 := by rfl

/-- Coordinate anti-dictator $x \mapsto 1 - x_i \in \{0, 1\}$ on $\iota \to \mathrm{Bool}$. -/
def antiCoordBit (i : ι) (x : Ω[ι]) : ℝ := 1 - coordBit i x

lemma antiCoordBit_def (i : ι) (x : Ω[ι]) : antiCoordBit i x = 1 - coordBit i x := by rfl

@[simp, grind =] lemma antiCoordBit_apply (i : ι) (x : Ω[ι]) :
    antiCoordBit i x = if x i then 0 else 1 := by
  cases hxi : x i <;> simp [antiCoordBit_def, hxi]

/-- Character representation $x_i = (1 - \chi_{\{i\}}(x)) / 2$ of `coordBit`. -/
theorem coordBit_eq_one_sub_walshChar_div_two (i : ι) (x : Ω[ι]) :
    coordBit i x = (1 - walshChar {i} x) / 2 := by
  rw [coordBit_def, walshChar_singleton]
  cases hxi : x i <;> simp [boolSign_false, boolSign_true]

/-- Character representation $1 - x_i = (1 + \chi_{\{i\}}(x)) / 2$ of `antiCoordBit`. -/
theorem antiCoordBit_eq_one_add_walshChar_div_two (i : ι) (x : Ω[ι]) :
    antiCoordBit i x = (1 + walshChar {i} x) / 2 := by
  rw [antiCoordBit_def, coordBit_eq_one_sub_walshChar_div_two]; ring

lemma coordBit_antipodal (i : ι) (x : Ω[ι]) : coordBit i (antipodal x) = antiCoordBit i x := by
  rw [coordBit_def, antipodal_apply, antiCoordBit_apply]; cases hxi : x i <;> simp

lemma antiCoordBit_antipodal (i : ι) (x : Ω[ι]) : antiCoordBit i (antipodal x) = coordBit i x := by
  rw [← coordBit_antipodal, antipodal_antipodal]

lemma isZeroOneValued_coordBit (i : ι) : IsZeroOneValued (coordBit i) := fun x ↦ by
  by_cases hxi : x i <;> simp [hxi]

lemma isZeroOneValued_antiCoordBit (i : ι) : IsZeroOneValued (antiCoordBit i) :=
  (isZeroOneValued_coordBit i).one_sub

section TailExpect
variable [Fintype ι]

@[simp] lemma cubeExpect_coordBit (i : ι) : cubeExpect (coordBit i) = 1 / 2 := by
  have hfn : coordBit i = fun x ↦ (1 / 2 : ℝ) * (1 - walshChar {i} x) := funext fun x ↦ by
    rw [coordBit_eq_one_sub_walshChar_div_two]; ring
  rw [hfn, cubeExpect_smul, cubeExpect_sub, cubeExpect_const, cubeExpect_walshChar]; simp

@[simp] lemma cubeExpect_antiCoordBit (i : ι) : cubeExpect (antiCoordBit i) = 1 / 2 := by
  have hfn : antiCoordBit i = fun x ↦ 1 - coordBit i x := funext fun x ↦ antiCoordBit_def i x
  rw [hfn, cubeExpect_sub, cubeExpect_const, cubeExpect_coordBit]; ring

@[simp] lemma cubeLpNorm_two_coordBit_sq (i : ι) : cubeLpNorm 2 (coordBit i) ^ 2 = 1 / 2 := by
  rw [(isZeroOneValued_coordBit i).cubeLpNorm_two_sq_eq_cubeExpect, cubeExpect_coordBit]

@[simp] lemma cubeLpNorm_two_antiCoordBit_sq (i : ι) :
    cubeLpNorm 2 (antiCoordBit i) ^ 2 = 1 / 2 := by
  rw [(isZeroOneValued_antiCoordBit i).cubeLpNorm_two_sq_eq_cubeExpect, cubeExpect_antiCoordBit]

/-- Exact Walsh–Fourier coefficients of `coordBit`:
$\widehat{x_i}(\emptyset) = 1/2$, $\widehat{x_i}(\{i\}) = -1/2$, and $0$ elsewhere. -/
theorem fourierCoeff_coordBit [DecidableEq ι] (i : ι) (S : Finset ι) :
    fourierCoeff (coordBit i) S = if S = ∅ then 1 / 2 else if S = {i} then -(1 / 2) else 0 := by
  have hfn : coordBit i = fun x ↦ (1 / 2 : ℝ) * 1 - (1 / 2 : ℝ) * walshChar {i} x :=
    funext fun x ↦ by rw [coordBit_eq_one_sub_walshChar_div_two]; ring
  rw [hfn, fourierCoeff_sub, fourierCoeff_smul, fourierCoeff_smul, fourierCoeff_const,
    fourierCoeff_walshChar]
  by_cases h0 : S = ∅
  · subst h0; simp
  · have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr h0
    by_cases hsi : S = {i}
    · subst hsi; simp [h0]
    · simp [h0, hne, hsi, Ne.symm hsi]

/-- Exact Walsh–Fourier coefficients of `antiCoordBit`:
$\widehat{1 - x_i}(\emptyset) = 1/2$, $\widehat{1 - x_i}(\{i\}) = 1/2$, and $0$ elsewhere. -/
theorem fourierCoeff_antiCoordBit [DecidableEq ι] (i : ι) (S : Finset ι) :
    fourierCoeff (antiCoordBit i) S = if S = ∅ then 1 / 2 else if S = {i} then 1 / 2 else 0 := by
  have hfn : antiCoordBit i = fun x ↦ 1 - coordBit i x := funext fun x ↦ antiCoordBit_def i x
  rw [hfn, fourierCoeff_sub, fourierCoeff_const, fourierCoeff_coordBit]
  by_cases h0 : S = ∅
  · subst h0; simp only [Finset.not_nonempty_empty, ↓reduceIte]; norm_num
  · have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr h0
    by_cases hsi : S = {i} <;> simp [h0, hne, hsi]

@[simp] lemma fourierCoeff_coordBit_singleton (i : ι) :
    fourierCoeff (coordBit i) {i} = -(1 / 2) := by
  classical rw [fourierCoeff_coordBit]; simp [Finset.singleton_ne_empty]

@[simp] lemma fourierCoeff_antiCoordBit_singleton (i : ι) :
    fourierCoeff (antiCoordBit i) {i} = 1 / 2 := by
  classical rw [fourierCoeff_antiCoordBit]; simp [Finset.singleton_ne_empty]

/-- High-degree Walsh–Fourier tail weight $\delta(f) := \sum_{|S| > 1} \widehat{f}(S)^2$. -/
def highDegreeFourierWeight (f : Ω[ι] → ℝ) : ℝ :=
  ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ 1 < S.card), fourierCoeff f S ^ 2

lemma highDegreeFourierWeight_def (f : Ω[ι] → ℝ) :
    highDegreeFourierWeight f =
      ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ 1 < S.card), fourierCoeff f S ^ 2 := by rfl

lemma highDegreeFourierWeight_nonneg (f : Ω[ι] → ℝ) : 0 ≤ highDegreeFourierWeight f :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

@[simp] lemma highDegreeFourierWeight_zero : highDegreeFourierWeight (0 : Ω[ι] → ℝ) = 0 := by
  simp [highDegreeFourierWeight_def]

/-- Bridge identifying `highDegreeFourierWeight` with the squared $L^2$ error of
the degree-$\le 1$ Walsh–Fourier truncation $f^{\le 1}$. -/
theorem highDegreeFourierWeight_eq_cubeExpect_sub_fourierTruncProj_sq (f : Ω[ι] → ℝ) :
    highDegreeFourierWeight f = cubeExpect (fun x ↦ (f x - fourierTruncProj 1 f x) ^ 2) :=
  (cubeExpect_sub_fourierTruncProj_sq 1 f).symm

/-- Parseval decomposition into constant, linear, and high-degree Fourier weights:
$\widehat{f}(\emptyset)^2 + \sum_{i \in \iota} \widehat{f}(\{i\})^2 +
\sum_{|S| > 1} \widehat{f}(S)^2 = \|f\|_2^2$. -/
theorem fourierCoeff_empty_sq_add_sum_singleton_add_highDegreeFourierWeight (f : Ω[ι] → ℝ) :
    fourierCoeff f ∅ ^ 2 + (∑ i : ι, fourierCoeff f {i} ^ 2) + highDegreeFourierWeight f =
      cubeLpNorm 2 f ^ 2 := by
  classical
  rw [cubeLpNorm_two_sq, parseval, highDegreeFourierWeight_def]
  have hsplit : (∑ S : Finset ι, fourierCoeff f S ^ 2) =
      (∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ 1), fourierCoeff f S ^ 2) +
        ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ 1 < S.card), fourierCoeff f S ^ 2 := by
    have hnot : Finset.univ.filter (fun S : Finset ι ↦ 1 < S.card) =
        Finset.univ.filter (fun S : Finset ι ↦ ¬ S.card ≤ 1) := by ext S; simp [not_le]
    rw [hnot, Finset.sum_filter_add_sum_filter_not]
  have hle1 : (Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ 1)) =
      insert ∅ ((Finset.univ : Finset ι).powersetCard 1) := by
    ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_powersetCard, Finset.subset_univ, ← Finset.card_eq_zero]; omega
  rw [hsplit, hle1, Finset.sum_insert (by simp), Finset.powersetCard_one, Finset.sum_map]; rfl

end TailExpect
end CoordBitsAndTail

end Papers.arxiv_2105_03246
