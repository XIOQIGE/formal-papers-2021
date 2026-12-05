module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shayan Mohajer Hamidi, Amir Keyvan
   Khandani, Ehsan Bateni, "A Secure Key Sharing Algorithm Exploiting Phase Reciprocity in
   Wireless Channels", arXiv:2111.15046 (v1), https://arxiv.org/abs/2111.15046. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.ToIntervalMod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Uniform.AddCircle
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Modulo-$2\pi$ Phase Arithmetic, Uniform Phase Law, and Independence Preservation

This module formalizes the modulo-$2\pi$ phase arithmetic on $[0, 2\pi)$ and the uniform phase
masking theorem from Sections I and II of Hamidi, Khandani, and Bateni, *A Secure Key Sharing
Algorithm Exploiting Phase Reciprocity in Wireless Channels* (`arXiv:2111.15046v1`).

## Main declarations

- `Papers.arxiv_2111_15046.phaseIco`: the half-open phase interval $[0, 2\pi) \subset \mathbb{R}$.
- `Papers.arxiv_2111_15046.modTwoPi`, `Papers.arxiv_2111_15046.addModTwoPi`,
  `Papers.arxiv_2111_15046.subModTwoPi`, `Papers.arxiv_2111_15046.negModTwoPi`:
  reduction modulo $2\pi$ into $[0, 2\pi)$ and the modulo-$2\pi$ addition ($x \oplus y$),
  subtraction ($x \ominus y$), and negation operations, together with their quotient bridge to
  `AddCircle (2 * Real.pi)` and group cancellation identities (including common hardware phase
  offset cancellation `subModTwoPi_addModTwoPi_addModTwoPi_right`).
- `Papers.arxiv_2111_15046.uniformPhaseMeasure`: the uniform probability measure on $[0, 2\pi)$,
  connected both to `MeasureTheory.pdf.IsUniform` on `phaseIco` and to normalized Haar probability
  `AddCircle.haarAddCircle` on `AddCircle (2 * Real.pi)`.
- `Papers.arxiv_2111_15046.uniformPhasePDF`, `Papers.arxiv_2111_15046.phaseSumConvPDF`,
  `Papers.arxiv_2111_15046.phaseCDF`: the real uniform density on $[0, 2\pi)$, its additive
  convolution with an arbitrary phase density $f_Y$ supported on $[0, 2\pi)$, the piecewise CDF
  formulas on $[0, 2\pi]$ and $[2\pi, 4\pi]$, and the wrapped modulo-$2\pi$ density identity
  $f_{X+Y}(t) + f_{X+Y}(t + 2\pi) = (2\pi)^{-1}$.
- `Papers.arxiv_2111_15046.map_prod_uniformPhaseMeasure_addModTwoPi_left`,
  `Papers.arxiv_2111_15046.hasLaw_addModTwoPi_of_indepFun_left`,
  `Papers.arxiv_2111_15046.isUniform_addModTwoPi_of_indepFun_left`,
  `Papers.arxiv_2111_15046.hasLaw_addModTwoPi_of_hasPDF`,
  `Papers.arxiv_2111_15046.indepFun_addModTwoPi_self_right`,
  `Papers.arxiv_2111_15046.indepFun_addModTwoPi_comp_left`:
  uniform distribution invariance and statistical independence of modulo-$2\pi$ masked phases.
- `Papers.arxiv_2111_15046.not_hasLaw_addModTwoPi_negModTwoPi_self`:
  sharpness counterexample showing that without independence between the summands, the modulo-$2\pi$
  sum of two uniformly distributed phases need not be uniformly distributed.

## Source correspondence

- `main.tex`, Section I, line 127:
  modulo-$2\pi$ addition notation $\oplus$ (`addModTwoPi`) and phase domain $[0, 2\pi)$
  (`phaseIco`).
- `main.tex`, Section II, Theorem 1
  (lines 131–133):
  `hasLaw_addModTwoPi_of_indepFun_left`, `isUniform_addModTwoPi_of_indepFun_left`,
  `hasLaw_addModTwoPi_of_hasPDF`, `isUniform_addModTwoPi_of_hasPDF`, and
  `indepFun_addModTwoPi_self_right`.
- `main.tex`, Section II, Proof of Theorem 1, Equations
  `\eqref{conv}` (line 140), `\eqref{conv1}` (lines 146–149), `\eqref{conv2}` (lines 151–155),
  and `\eqref{CDF_x+y}` / wrapped density identity (lines 160–182):
  `addModTwoPi_eq_ite_of_mem_phaseIco`, `phaseSumConvPDF_of_mem_Icc_zero_two_pi`,
  `phaseSumConvPDF_of_mem_Icc_two_pi_four_pi`, `phaseSumConvPDF_of_nonpos`,
  `phaseSumConvPDF_of_four_pi_le`, `phaseSumConvPDF_add_shift_two_pi`,
  `wrapped_cdf_phaseSumConvPDF`, and `integral_phaseSumConvPDF_add_shift_two_pi`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Papers.arxiv_2111_15046

/-! ### 1. Modulo-$2\pi$ Phase Domain and Operations -/

/-- The canonical half-open phase interval $[0, 2\pi) \subset \mathbb{R}$. -/
noncomputable def phaseIco : Set ℝ := Set.Ico 0 (2 * Real.pi)
/-- Unfolding lemma for `phaseIco`. -/
theorem phaseIco_def : phaseIco = Set.Ico 0 (2 * Real.pi) := rfl
/-- Membership in `phaseIco` means nonnegativity and strict upper bound $2\pi$. -/
@[simp, grind =] theorem mem_phaseIco {x : ℝ} : x ∈ phaseIco ↔ 0 ≤ x ∧ x < 2 * Real.pi := Iff.rfl
/-- Decidability of membership in `phaseIco`. -/
noncomputable instance decidableMemPhaseIco (x : ℝ) : Decidable (x ∈ phaseIco) :=
  inferInstanceAs (Decidable (0 ≤ x ∧ x < 2 * Real.pi))
/-- The phase interval $[0, 2\pi)$ is Borel measurable. -/
@[measurability] theorem measurableSet_phaseIco : MeasurableSet phaseIco := measurableSet_Ico
/-- Zero belongs to the phase interval $[0, 2\pi)$. -/
theorem zero_mem_phaseIco : (0 : ℝ) ∈ phaseIco := ⟨le_rfl, Real.two_pi_pos⟩
/-- The phase interval $[0, 2\pi)$ is nonempty. -/
theorem nonempty_phaseIco : phaseIco.Nonempty := ⟨0, zero_mem_phaseIco⟩
/-- The Lebesgue measure of `phaseIco` is $2\pi$. -/
@[simp] theorem volume_phaseIco : volume phaseIco = ENNReal.ofReal (2 * Real.pi) := by
  simp [phaseIco, Real.volume_Ico]

/-- Reduction of a real angle modulo $2\pi$ into the canonical interval $[0, 2\pi)$. -/
noncomputable def modTwoPi (x : ℝ) : ℝ := toIcoMod Real.two_pi_pos 0 x
/-- Modulo-$2\pi$ addition $x \oplus y \in [0, 2\pi)$ of two real phase angles. -/
noncomputable def addModTwoPi (x y : ℝ) : ℝ := toIcoMod Real.two_pi_pos 0 (x + y)
/-- Modulo-$2\pi$ subtraction $x \ominus y \in [0, 2\pi)$ of two real phase angles. -/
noncomputable def subModTwoPi (x y : ℝ) : ℝ := toIcoMod Real.two_pi_pos 0 (x - y)
/-- Modulo-$2\pi$ negation $\ominus x \in [0, 2\pi)$ of a real phase angle. -/
noncomputable def negModTwoPi (x : ℝ) : ℝ := toIcoMod Real.two_pi_pos 0 (-x)

/-- Unfolding lemma for `modTwoPi`. -/
theorem modTwoPi_def (x : ℝ) : modTwoPi x = toIcoMod Real.two_pi_pos 0 x := rfl
/-- Unfolding lemma for `addModTwoPi`. -/
theorem addModTwoPi_def (x y : ℝ) : addModTwoPi x y = toIcoMod Real.two_pi_pos 0 (x + y) := rfl
/-- Unfolding lemma for `subModTwoPi`. -/
theorem subModTwoPi_def (x y : ℝ) : subModTwoPi x y = toIcoMod Real.two_pi_pos 0 (x - y) := rfl
/-- Unfolding lemma for `negModTwoPi`. -/
theorem negModTwoPi_def (x : ℝ) : negModTwoPi x = toIcoMod Real.two_pi_pos 0 (-x) := rfl
/-- `addModTwoPi` is `modTwoPi` applied to the real sum. -/
theorem addModTwoPi_eq_modTwoPi_add (x y : ℝ) : addModTwoPi x y = modTwoPi (x + y) := rfl
/-- `subModTwoPi` is `modTwoPi` applied to the real difference. -/
theorem subModTwoPi_eq_modTwoPi_sub (x y : ℝ) : subModTwoPi x y = modTwoPi (x - y) := rfl
/-- `negModTwoPi` is `modTwoPi` applied to the real negation. -/
theorem negModTwoPi_eq_modTwoPi_neg (x : ℝ) : negModTwoPi x = modTwoPi (-x) := rfl

/-- `modTwoPi x` always lies in `phaseIco`. -/
theorem modTwoPi_mem_phaseIco (x : ℝ) : modTwoPi x ∈ phaseIco :=
  toIcoMod_mem_Ico' Real.two_pi_pos x
/-- `modTwoPi x` is nonnegative. -/
@[simp] theorem modTwoPi_nonneg (x : ℝ) : 0 ≤ modTwoPi x := (modTwoPi_mem_phaseIco x).1
/-- `modTwoPi x` is strictly less than $2\pi$. -/
@[simp] theorem modTwoPi_lt_two_pi (x : ℝ) : modTwoPi x < 2 * Real.pi := (modTwoPi_mem_phaseIco x).2
/-- `addModTwoPi x y` always lies in `phaseIco`. -/
theorem addModTwoPi_mem_phaseIco (x y : ℝ) : addModTwoPi x y ∈ phaseIco :=
  modTwoPi_mem_phaseIco (x + y)
/-- `addModTwoPi x y` is nonnegative. -/
@[simp] theorem addModTwoPi_nonneg (x y : ℝ) : 0 ≤ addModTwoPi x y := (modTwoPi_nonneg (x + y))
/-- `addModTwoPi x y` is strictly less than $2\pi$. -/
@[simp] theorem addModTwoPi_lt_two_pi (x y : ℝ) : addModTwoPi x y < 2 * Real.pi :=
  modTwoPi_lt_two_pi (x + y)
/-- `subModTwoPi x y` always lies in `phaseIco`. -/
theorem subModTwoPi_mem_phaseIco (x y : ℝ) : subModTwoPi x y ∈ phaseIco :=
  modTwoPi_mem_phaseIco (x - y)
/-- `subModTwoPi x y` is nonnegative. -/
@[simp] theorem subModTwoPi_nonneg (x y : ℝ) : 0 ≤ subModTwoPi x y := modTwoPi_nonneg (x - y)
/-- `subModTwoPi x y` is strictly less than $2\pi$. -/
@[simp] theorem subModTwoPi_lt_two_pi (x y : ℝ) : subModTwoPi x y < 2 * Real.pi :=
  modTwoPi_lt_two_pi (x - y)
/-- `negModTwoPi x` always lies in `phaseIco`. -/
theorem negModTwoPi_mem_phaseIco (x : ℝ) : negModTwoPi x ∈ phaseIco :=
  modTwoPi_mem_phaseIco (-x)
/-- `negModTwoPi x` is nonnegative. -/
@[simp] theorem negModTwoPi_nonneg (x : ℝ) : 0 ≤ negModTwoPi x := modTwoPi_nonneg (-x)
/-- `negModTwoPi x` is strictly less than $2\pi$. -/
@[simp] theorem negModTwoPi_lt_two_pi (x : ℝ) : negModTwoPi x < 2 * Real.pi :=
  modTwoPi_lt_two_pi (-x)

/-! ### 2. Quotient Bridge to `AddCircle (2 * Real.pi)` and Algebraic Identities -/

/-- Positivity of the period $2\pi$ as a `Fact` instance for `AddCircle (2 * Real.pi)`. -/
instance fact_two_pi_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
/-- `modTwoPi x` coincides with the canonical representative of `(x : AddCircle (2 * Real.pi))`
in $[0, 2\pi)$ via `AddCircle.equivIco`. -/
theorem modTwoPi_eq_equivIco_coe (x : ℝ) :
    modTwoPi x = (AddCircle.equivIco (2 * Real.pi) 0 (x : AddCircle (2 * Real.pi)) : ℝ) := rfl
/-- Projecting `modTwoPi x` to `AddCircle (2 * Real.pi)` recovers
`(x : AddCircle (2 * Real.pi))`. -/
@[simp] theorem coe_modTwoPi (x : ℝ) :
    ((modTwoPi x : ℝ) : AddCircle (2 * Real.pi)) = (x : AddCircle (2 * Real.pi)) := by
  rw [modTwoPi_eq_equivIco_coe]; exact AddCircle.coe_equivIco
/-- Projecting `addModTwoPi x y` to `AddCircle (2 * Real.pi)` gives the sum of projections. -/
@[simp] theorem coe_addModTwoPi (x y : ℝ) :
    ((addModTwoPi x y : ℝ) : AddCircle (2 * Real.pi)) =
      (x : AddCircle (2 * Real.pi)) + (y : AddCircle (2 * Real.pi)) := by
  rw [addModTwoPi_eq_modTwoPi_add, coe_modTwoPi, AddCircle.coe_add]
/-- Projecting `subModTwoPi x y` to `AddCircle (2 * Real.pi)` gives the difference of
projections. -/
@[simp] theorem coe_subModTwoPi (x y : ℝ) :
    ((subModTwoPi x y : ℝ) : AddCircle (2 * Real.pi)) =
      (x : AddCircle (2 * Real.pi)) - (y : AddCircle (2 * Real.pi)) := by
  rw [subModTwoPi_eq_modTwoPi_sub, coe_modTwoPi, AddCircle.coe_sub]
/-- Projecting `negModTwoPi x` to `AddCircle (2 * Real.pi)` gives the negation of the projection. -/
@[simp] theorem coe_negModTwoPi (x : ℝ) :
    ((negModTwoPi x : ℝ) : AddCircle (2 * Real.pi)) = -(x : AddCircle (2 * Real.pi)) := by
  rw [negModTwoPi_eq_modTwoPi_neg, coe_modTwoPi, AddCircle.coe_neg]
/-- `modTwoPi` acts as the identity on `phaseIco`. -/
theorem modTwoPi_eq_self {x : ℝ} (hx : x ∈ phaseIco) : modTwoPi x = x := by
  rw [modTwoPi, toIcoMod_eq_self]; simpa [phaseIco] using hx
/-- Two elements of `phaseIco` that project to the same element of `AddCircle (2 * Real.pi)` are
equal. -/
theorem eq_of_coe_addCircle_eq_of_mem_phaseIco {x y : ℝ} (hx : x ∈ phaseIco) (hy : y ∈ phaseIco)
    (h : (x : AddCircle (2 * Real.pi)) = (y : AddCircle (2 * Real.pi))) : x = y := by
  have h1 := congrArg (fun θ : AddCircle (2 * Real.pi) ↦
    (AddCircle.equivIco (2 * Real.pi) 0 θ : ℝ)) h
  rwa [← modTwoPi_eq_equivIco_coe, ← modTwoPi_eq_equivIco_coe,
    modTwoPi_eq_self hx, modTwoPi_eq_self hy] at h1

/-- `modTwoPi` is Borel measurable. -/
@[fun_prop] theorem measurable_modTwoPi : Measurable modTwoPi :=
  (measurable_subtype_coe.comp
    (AddCircle.measurableEquivIco (2 * Real.pi) 0).measurable).comp AddCircle.measurable_mk'
/-- `addModTwoPi` is Borel measurable on `ℝ × ℝ`. -/
@[fun_prop] theorem measurable_addModTwoPi : Measurable (fun p : ℝ × ℝ ↦ addModTwoPi p.1 p.2) :=
  measurable_modTwoPi.comp measurable_add
/-- `subModTwoPi` is Borel measurable on `ℝ × ℝ`. -/
@[fun_prop] theorem measurable_subModTwoPi : Measurable (fun p : ℝ × ℝ ↦ subModTwoPi p.1 p.2) :=
  measurable_modTwoPi.comp measurable_sub
/-- `negModTwoPi` is Borel measurable. -/
@[fun_prop] theorem measurable_negModTwoPi : Measurable negModTwoPi :=
  measurable_modTwoPi.comp measurable_neg
/-- Composition of measurable functions with `addModTwoPi` is measurable. -/
@[fun_prop] theorem measurable_comp_addModTwoPi {α : Type*} [MeasurableSpace α] {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun a ↦ addModTwoPi (f a) (g a)) :=
  measurable_modTwoPi.comp (hf.add hg)
/-- Composition of measurable functions with `subModTwoPi` is measurable. -/
@[fun_prop] theorem measurable_comp_subModTwoPi {α : Type*} [MeasurableSpace α] {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun a ↦ subModTwoPi (f a) (g a)) :=
  measurable_modTwoPi.comp (hf.sub hg)

/-- Reduction of $0$ modulo $2\pi$ is $0$. -/
@[simp, grind =] theorem modTwoPi_zero : modTwoPi 0 = 0 := modTwoPi_eq_self zero_mem_phaseIco
/-- Reduction of $2\pi$ modulo $2\pi$ is $0$. -/
@[simp, grind =] theorem modTwoPi_two_pi : modTwoPi (2 * Real.pi) = 0 := by
  apply eq_of_coe_addCircle_eq_of_mem_phaseIco (modTwoPi_mem_phaseIco _) zero_mem_phaseIco
  rw [coe_modTwoPi, AddCircle.coe_period, AddCircle.coe_zero]
/-- Modulo-$2\pi$ negation of $0$ is $0$. -/
@[simp, grind =] theorem negModTwoPi_zero : negModTwoPi 0 = 0 := by
  simp [negModTwoPi_eq_modTwoPi_neg]
/-- `modTwoPi` is idempotent. -/
@[simp, grind =] theorem modTwoPi_idem (x : ℝ) : modTwoPi (modTwoPi x) = modTwoPi x :=
  modTwoPi_eq_self (modTwoPi_mem_phaseIco x)
/-- Modulo-$2\pi$ addition is commutative. -/
theorem addModTwoPi_comm (x y : ℝ) : addModTwoPi x y = addModTwoPi y x := by
  rw [addModTwoPi, addModTwoPi, add_comm]
/-- Modulo-$2\pi$ addition is associative. -/
theorem addModTwoPi_assoc (x y z : ℝ) :
    addModTwoPi (addModTwoPi x y) z = addModTwoPi x (addModTwoPi y z) := by
  apply eq_of_coe_addCircle_eq_of_mem_phaseIco
    (addModTwoPi_mem_phaseIco _ _) (addModTwoPi_mem_phaseIco _ _); simp [add_assoc]
/-- `addModTwoPi` absorbs `modTwoPi` in its left argument. -/
@[simp, grind =] theorem addModTwoPi_modTwoPi_left (x y : ℝ) :
    addModTwoPi (modTwoPi x) y = addModTwoPi x y := by
  apply eq_of_coe_addCircle_eq_of_mem_phaseIco
    (addModTwoPi_mem_phaseIco _ _) (addModTwoPi_mem_phaseIco _ _); simp
/-- `addModTwoPi` absorbs `modTwoPi` in its right argument. -/
@[simp, grind =] theorem addModTwoPi_modTwoPi_right (x y : ℝ) :
    addModTwoPi x (modTwoPi y) = addModTwoPi x y := by
  apply eq_of_coe_addCircle_eq_of_mem_phaseIco
    (addModTwoPi_mem_phaseIco _ _) (addModTwoPi_mem_phaseIco _ _); simp
/-- `subModTwoPi` absorbs `modTwoPi` in its left argument. -/
@[simp, grind =] theorem subModTwoPi_modTwoPi_left (x y : ℝ) :
    subModTwoPi (modTwoPi x) y = subModTwoPi x y := by
  apply eq_of_coe_addCircle_eq_of_mem_phaseIco
    (subModTwoPi_mem_phaseIco _ _) (subModTwoPi_mem_phaseIco _ _); simp
/-- `subModTwoPi` absorbs `modTwoPi` in its right argument. -/
@[simp, grind =] theorem subModTwoPi_modTwoPi_right (x y : ℝ) :
    subModTwoPi x (modTwoPi y) = subModTwoPi x y := by
  apply eq_of_coe_addCircle_eq_of_mem_phaseIco
    (subModTwoPi_mem_phaseIco _ _) (subModTwoPi_mem_phaseIco _ _); simp
/-- Right identity of modulo-$2\pi$ addition on `phaseIco`. -/
theorem addModTwoPi_zero_right {x : ℝ} (hx : x ∈ phaseIco) : addModTwoPi x 0 = x := by
  rw [addModTwoPi_eq_modTwoPi_add, add_zero, modTwoPi_eq_self hx]
/-- Left identity of modulo-$2\pi$ addition on `phaseIco`. -/
theorem addModTwoPi_zero_left {x : ℝ} (hx : x ∈ phaseIco) : addModTwoPi 0 x = x := by
  rw [addModTwoPi_comm, addModTwoPi_zero_right hx]
/-- Right zero subtraction on `phaseIco`. -/
theorem subModTwoPi_zero_right {x : ℝ} (hx : x ∈ phaseIco) : subModTwoPi x 0 = x := by
  rw [subModTwoPi_eq_modTwoPi_sub, sub_zero, modTwoPi_eq_self hx]
/-- Modulo-$2\pi$ self-subtraction vanishes. -/
@[simp, grind =] theorem subModTwoPi_self (x : ℝ) : subModTwoPi x x = 0 := by
  rw [subModTwoPi_eq_modTwoPi_sub, sub_self, modTwoPi_zero]
/-- Adding a phase and its modulo-$2\pi$ negation yields $0$. -/
@[simp, grind =] theorem addModTwoPi_negModTwoPi_self (x : ℝ) :
    addModTwoPi x (negModTwoPi x) = 0 := by
  apply eq_of_coe_addCircle_eq_of_mem_phaseIco (addModTwoPi_mem_phaseIco _ _) zero_mem_phaseIco
  simp
/-- Adding a modulo-$2\pi$ negated phase to itself yields $0$. -/
@[simp, grind =] theorem addModTwoPi_self_negModTwoPi (x : ℝ) :
    addModTwoPi (negModTwoPi x) x = 0 := by
  rw [addModTwoPi_comm, addModTwoPi_negModTwoPi_self]
/-- De-rotation recovery identity $(x \oplus y) \ominus y = x$ for $x \in [0, 2\pi)$. -/
theorem subModTwoPi_addModTwoPi_cancel_right {x : ℝ} (hx : x ∈ phaseIco) (y : ℝ) :
    subModTwoPi (addModTwoPi x y) y = x := by
  apply eq_of_coe_addCircle_eq_of_mem_phaseIco (subModTwoPi_mem_phaseIco _ _) hx; simp
/-- Left cancellation $(x \oplus y) \ominus x = y$ for $y \in [0, 2\pi)$. -/
theorem subModTwoPi_addModTwoPi_cancel_left {y : ℝ} (hy : y ∈ phaseIco) (x : ℝ) :
    subModTwoPi (addModTwoPi x y) x = y := by
  rw [addModTwoPi_comm, subModTwoPi_addModTwoPi_cancel_right hy]
/-- Addition after modulo-$2\pi$ subtraction $(x \ominus y) \oplus y = x$ for $x \in [0, 2\pi)$. -/
theorem addModTwoPi_subModTwoPi_cancel {x : ℝ} (hx : x ∈ phaseIco) (y : ℝ) :
    addModTwoPi (subModTwoPi x y) y = x := by
  apply eq_of_coe_addCircle_eq_of_mem_phaseIco (addModTwoPi_mem_phaseIco _ _) hx; simp
/-- Modulo-$2\pi$ subtraction equals modulo-$2\pi$ addition with `negModTwoPi`. -/
theorem subModTwoPi_eq_addModTwoPi_negModTwoPi (x y : ℝ) :
    subModTwoPi x y = addModTwoPi x (negModTwoPi y) := by
  apply eq_of_coe_addCircle_eq_of_mem_phaseIco
    (subModTwoPi_mem_phaseIco _ _) (addModTwoPi_mem_phaseIco _ _); simp [sub_eq_add_neg]
/-- Modulo-$2\pi$ negation of a modulo-$2\pi$ difference reverses the arguments. -/
theorem negModTwoPi_subModTwoPi (x y : ℝ) :
    negModTwoPi (subModTwoPi x y) = subModTwoPi y x := by
  apply eq_of_coe_addCircle_eq_of_mem_phaseIco
    (negModTwoPi_mem_phaseIco _) (subModTwoPi_mem_phaseIco _ _); simp
/-- Cancellation of a common right phase offset:
$(a \oplus c) \ominus (b \oplus c) = a \ominus b$. -/
theorem subModTwoPi_addModTwoPi_addModTwoPi_right (a b c : ℝ) :
    subModTwoPi (addModTwoPi a c) (addModTwoPi b c) = subModTwoPi a b := by
  apply eq_of_coe_addCircle_eq_of_mem_phaseIco
    (subModTwoPi_mem_phaseIco _ _) (subModTwoPi_mem_phaseIco _ _); simp
/-- Cancellation of a common left phase offset:
$(c \oplus a) \ominus (c \oplus b) = a \ominus b$. -/
theorem subModTwoPi_addModTwoPi_addModTwoPi_left (c a b : ℝ) :
    subModTwoPi (addModTwoPi c a) (addModTwoPi c b) = subModTwoPi a b := by
  rw [addModTwoPi_comm c a, addModTwoPi_comm c b, subModTwoPi_addModTwoPi_addModTwoPi_right]
/-- The real sum of two angles in $[0, 2\pi)$ lies in $[0, 4\pi)$. -/
theorem add_mem_Ico_zero_four_pi_of_mem_phaseIco {x y : ℝ} (hx : x ∈ phaseIco)
    (hy : y ∈ phaseIco) : x + y ∈ Set.Ico 0 (4 * Real.pi) :=
  ⟨add_nonneg hx.1 hy.1, by linarith [hx.2, hy.2]⟩

/-- Two-case branch decomposition of $x \oplus y$ for $x, y \in [0, 2\pi)$: either
$x + y < 2\pi$ and $x \oplus y = x + y$, or $2\pi \le x + y < 4\pi$ and
$x \oplus y = x + y - 2\pi$. -/
theorem addModTwoPi_eq_ite_of_mem_phaseIco {x y : ℝ} (hx : x ∈ phaseIco) (hy : y ∈ phaseIco) :
    addModTwoPi x y = if x + y < 2 * Real.pi then x + y else x + y - 2 * Real.pi := by
  have hsum := add_mem_Ico_zero_four_pi_of_mem_phaseIco hx hy
  split_ifs with hlt
  · exact modTwoPi_eq_self ⟨hsum.1, hlt⟩
  · have hmem : x + y - 2 * Real.pi ∈ phaseIco :=
      ⟨sub_nonneg.mpr (not_lt.mp hlt), by linarith [hsum.2]⟩
    apply eq_of_coe_addCircle_eq_of_mem_phaseIco (addModTwoPi_mem_phaseIco x y) hmem
    rw [coe_addModTwoPi, ← AddCircle.coe_add, AddCircle.coe_sub, AddCircle.coe_period, sub_zero]

/-! ### 3. Uniform Phase Law on $[0, 2\pi)$ and Haar Circle Transport -/

/-- The uniform probability measure on $[0, 2\pi)$. -/
noncomputable def uniformPhaseMeasure : Measure ℝ :=
  TauCeti.Probability.uniformMeasure 0 (2 * Real.pi)
/-- Unfolding lemma for `uniformPhaseMeasure`. -/
theorem uniformPhaseMeasure_def :
    uniformPhaseMeasure = TauCeti.Probability.uniformMeasure 0 (2 * Real.pi) := rfl
/-- `uniformPhaseMeasure` is a probability measure on `ℝ`. -/
instance isProbabilityMeasure_uniformPhaseMeasure : IsProbabilityMeasure uniformPhaseMeasure :=
  TauCeti.Probability.isProbabilityMeasure_uniformMeasure Real.two_pi_pos
/-- `uniformPhaseMeasure` equals Lebesgue measure restricted to `phaseIco` and scaled by
$(2\pi)^{-1}$. -/
theorem uniformPhaseMeasure_eq_restrict_phaseIco :
    uniformPhaseMeasure = (ENNReal.ofReal (2 * Real.pi))⁻¹ • volume.restrict phaseIco := by
  rw [uniformPhaseMeasure, TauCeti.Probability.uniformMeasure_eq_smul, sub_zero,
    phaseIco, Measure.restrict_congr_set Ico_ae_eq_Ioc.symm]
/-- Under `uniformPhaseMeasure`, almost every angle lies in `phaseIco`. -/
theorem ae_mem_phaseIco_uniformPhaseMeasure : ∀ᵐ x ∂uniformPhaseMeasure, x ∈ phaseIco := by
  rw [ae_iff, uniformPhaseMeasure_eq_restrict_phaseIco, _root_.smul_apply,
    Measure.restrict_apply' measurableSet_phaseIco]
  have hcompl : {x : ℝ | x ∉ phaseIco} ∩ phaseIco = ∅ := compl_inter_self phaseIco
  rw [hcompl, measure_empty, smul_zero]
/-- Conditioning Lebesgue measure on `phaseIco = [0, 2π)` yields `uniformPhaseMeasure`. -/
theorem cond_phaseIco_eq_uniformPhaseMeasure :
    ProbabilityTheory.cond volume phaseIco = uniformPhaseMeasure := by
  rw [ProbabilityTheory.cond, volume_phaseIco, uniformPhaseMeasure_eq_restrict_phaseIco]
/-- Having law `uniformPhaseMeasure` is equivalent to `MeasureTheory.pdf.IsUniform` on
`phaseIco = [0, 2π)`. -/
theorem hasLaw_uniformPhaseMeasure_iff_isUniform_phaseIco {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} :
    HasLaw X uniformPhaseMeasure P ↔ MeasureTheory.pdf.IsUniform X phaseIco P volume := by
  rw [MeasureTheory.pdf.IsUniform, cond_phaseIco_eq_uniformPhaseMeasure]
/-- Projecting `uniformPhaseMeasure` to `AddCircle (2 * Real.pi)` yields normalized Haar measure
`AddCircle.haarAddCircle`. -/
theorem map_coe_uniformPhaseMeasure :
    uniformPhaseMeasure.map ((↑) : ℝ → AddCircle (2 * Real.pi)) = AddCircle.haarAddCircle := by
  have h := TauCeti.Probability.map_coe_uniformMeasure (T := 2 * Real.pi) 0; rwa [zero_add] at h
/-- Mapping `AddCircle.haarAddCircle` back to `ℝ` via `AddCircle.equivIco (2 * Real.pi) 0`
recovers `uniformPhaseMeasure`. -/
theorem map_equivIco_haarAddCircle :
    (AddCircle.haarAddCircle : Measure (AddCircle (2 * Real.pi))).map
        (fun θ ↦ (AddCircle.equivIco (2 * Real.pi) 0 θ : ℝ)) = uniformPhaseMeasure := by
  have h := TauCeti.Probability.map_coe_equivIco_haarAddCircle (T := 2 * Real.pi) 0
  conv_rhs at h => rw [zero_add]
  exact h
/-- `uniformPhaseMeasure` is invariant under `modTwoPi`. -/
@[simp] theorem map_modTwoPi_uniformPhaseMeasure :
    uniformPhaseMeasure.map modTwoPi = uniformPhaseMeasure := by
  have hι : Measurable (fun θ : AddCircle (2 * Real.pi) ↦
      (AddCircle.equivIco (2 * Real.pi) 0 θ : ℝ)) :=
    measurable_subtype_coe.comp (AddCircle.measurableEquivIco (2 * Real.pi) 0).measurable
  have hcomp : modTwoPi = (fun θ : AddCircle (2 * Real.pi) ↦
      (AddCircle.equivIco (2 * Real.pi) 0 θ : ℝ)) ∘ ((↑) : ℝ → AddCircle (2 * Real.pi)) := rfl
  rw [hcomp, ← Measure.map_map hι AddCircle.measurable_mk',
    map_coe_uniformPhaseMeasure, map_equivIco_haarAddCircle]
/-- `uniformPhaseMeasure` is invariant under modulo-$2\pi$ negation `negModTwoPi`. -/
@[simp] theorem map_negModTwoPi_uniformPhaseMeasure :
    uniformPhaseMeasure.map negModTwoPi = uniformPhaseMeasure := by
  let π : ℝ → AddCircle (2 * Real.pi) := (↑)
  let ι : AddCircle (2 * Real.pi) → ℝ := fun θ ↦ (AddCircle.equivIco (2 * Real.pi) 0 θ : ℝ)
  have hπ : Measurable π := AddCircle.measurable_mk'
  have hι : Measurable ι :=
    measurable_subtype_coe.comp (AddCircle.measurableEquivIco (2 * Real.pi) 0).measurable
  have hcomp : negModTwoPi = ι ∘ Neg.neg ∘ π := rfl
  rw [hcomp, ← Measure.map_map hι (measurable_neg.comp hπ),
    ← Measure.map_map measurable_neg hπ, map_coe_uniformPhaseMeasure,
    Measure.map_neg_eq_self (AddCircle.haarAddCircle : Measure (AddCircle (2 * Real.pi))),
    map_equivIco_haarAddCircle]
/-- Right modulo-$2\pi$ translation by any constant $y \in \mathbb{R}$ preserves
`uniformPhaseMeasure`. -/
@[simp] theorem map_addModTwoPi_const_right (y : ℝ) :
    uniformPhaseMeasure.map (fun x ↦ addModTwoPi x y) = uniformPhaseMeasure := by
  let π : ℝ → AddCircle (2 * Real.pi) := (↑)
  let ι : AddCircle (2 * Real.pi) → ℝ := fun θ ↦ (AddCircle.equivIco (2 * Real.pi) 0 θ : ℝ)
  have hπ : Measurable π := AddCircle.measurable_mk'
  have hι : Measurable ι :=
    measurable_subtype_coe.comp (AddCircle.measurableEquivIco (2 * Real.pi) 0).measurable
  have hadd : Measurable (fun θ : AddCircle (2 * Real.pi) ↦ θ + π y) := by fun_prop
  have hcomp : (fun x : ℝ ↦ addModTwoPi x y) = ι ∘ (fun θ ↦ θ + π y) ∘ π := rfl
  rw [hcomp, ← Measure.map_map hι (hadd.comp hπ), ← Measure.map_map hadd hπ,
    map_coe_uniformPhaseMeasure,
    map_add_right_eq_self (AddCircle.haarAddCircle : Measure (AddCircle (2 * Real.pi))) (π y),
    map_equivIco_haarAddCircle]
/-- Left modulo-$2\pi$ translation by any constant $x \in \mathbb{R}$ preserves
`uniformPhaseMeasure`. -/
@[simp] theorem map_addModTwoPi_const_left (x : ℝ) :
    uniformPhaseMeasure.map (fun y ↦ addModTwoPi x y) = uniformPhaseMeasure := by
  simp_rw [addModTwoPi_comm x]; exact map_addModTwoPi_const_right x
/-- Modulo-$2\pi$ subtraction of a constant $y \in \mathbb{R}$ on the right preserves
`uniformPhaseMeasure`. -/
@[simp] theorem map_subModTwoPi_const_right (y : ℝ) :
    uniformPhaseMeasure.map (fun x ↦ subModTwoPi x y) = uniformPhaseMeasure := by
  simp_rw [subModTwoPi_eq_addModTwoPi_negModTwoPi]
  exact map_addModTwoPi_const_right (negModTwoPi y)
/-- Modulo-$2\pi$ subtraction from a constant $x \in \mathbb{R}$ on the left preserves
`uniformPhaseMeasure`. -/
@[simp] theorem map_subModTwoPi_const_left (x : ℝ) :
    uniformPhaseMeasure.map (fun y ↦ subModTwoPi x y) = uniformPhaseMeasure := by
  have hcomp : (fun y : ℝ ↦ subModTwoPi x y) = (fun z ↦ addModTwoPi x z) ∘ negModTwoPi := by
    ext y; exact subModTwoPi_eq_addModTwoPi_negModTwoPi x y
  rw [hcomp, ← Measure.map_map (by fun_prop) measurable_negModTwoPi,
    map_negModTwoPi_uniformPhaseMeasure, map_addModTwoPi_const_left]

/-! ### 4. Analytical PDF Convolution and Wrapped Density Formulas -/

/-- The real-valued probability density function of the uniform phase distribution on
`phaseIco = [0, 2π)`, equal to $(2\pi)^{-1}$ on $[0, 2\pi)$ and $0$ outside. -/
noncomputable def uniformPhasePDF (x : ℝ) : ℝ := if x ∈ phaseIco then (2 * Real.pi)⁻¹ else 0
/-- Unfolding lemma for `uniformPhasePDF`. -/
theorem uniformPhasePDF_def (x : ℝ) :
    uniformPhasePDF x = if x ∈ phaseIco then (2 * Real.pi)⁻¹ else 0 := rfl
/-- On `phaseIco`, `uniformPhasePDF` takes the constant value $(2\pi)^{-1}$. -/
@[simp, grind =] theorem uniformPhasePDF_of_mem {x : ℝ} (hx : x ∈ phaseIco) :
    uniformPhasePDF x = (2 * Real.pi)⁻¹ := by simp [uniformPhasePDF, hx]
/-- Outside `phaseIco`, `uniformPhasePDF` vanishes. -/
@[simp, grind =] theorem uniformPhasePDF_of_notMem {x : ℝ} (hx : x ∉ phaseIco) :
    uniformPhasePDF x = 0 := by simp [uniformPhasePDF, hx]
/-- `uniformPhasePDF` is everywhere nonnegative. -/
theorem uniformPhasePDF_nonneg (x : ℝ) : 0 ≤ uniformPhasePDF x := by
  unfold uniformPhasePDF; split_ifs
  · exact inv_nonneg.mpr Real.two_pi_pos.le
  · exact le_rfl
/-- `uniformPhasePDF` is Borel measurable. -/
@[fun_prop] theorem measurable_uniformPhasePDF : Measurable uniformPhasePDF := by
  unfold uniformPhasePDF; exact measurable_const.ite measurableSet_phaseIco measurable_const
/-- `uniformPhasePDF` agrees almost everywhere with `TauCeti.Probability.uniformPDFReal 0 (2 * π)`
since `[0, 2π)` and `(0, 2π]` differ only at the two-point Lebesgue-null set `{0, 2π}`. -/
theorem uniformPhasePDF_ae_eq_uniformPDFReal :
    uniformPhasePDF =ᵐ[volume] TauCeti.Probability.uniformPDFReal 0 (2 * Real.pi) := by
  have h0 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by rw [ae_iff]; simp
  have h2pi : ∀ᵐ x : ℝ ∂volume, x ≠ 2 * Real.pi := by rw [ae_iff]; simp
  filter_upwards [h0, h2pi] with x hx0 hx2
  have hiff : x ∈ phaseIco ↔ x ∈ Set.Ioc 0 (2 * Real.pi) := by
    simp only [mem_phaseIco, mem_Ioc]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨lt_of_le_of_ne' h1 hx0, h2.le⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1.le, lt_of_le_of_ne h2 hx2⟩⟩
  by_cases hx : x ∈ phaseIco
  · rw [uniformPhasePDF_of_mem hx,
      TauCeti.Probability.uniformPDFReal_of_mem (hiff.mp hx), sub_zero]
  · rw [uniformPhasePDF_of_notMem hx,
      TauCeti.Probability.uniformPDFReal_of_notMem (hiff.not.mp hx)]

/-- The additive convolution density
$f_{X+Y}(t) = \int_{-\infty}^{\infty} f_X(t - \tau) f_Y(\tau)\,d\tau$ of the uniform phase density
$f_X = \text{uniformPhasePDF}$ with a phase density $f_Y$. -/
noncomputable def phaseSumConvPDF (fY : ℝ → ℝ) (t : ℝ) : ℝ := ∫ τ, uniformPhasePDF (t - τ) * fY τ
/-- Unfolding lemma for `phaseSumConvPDF`. -/
theorem phaseSumConvPDF_def (fY : ℝ → ℝ) (t : ℝ) :
    phaseSumConvPDF fY t = ∫ τ, uniformPhasePDF (t - τ) * fY τ := rfl
/-- The cumulative integral $F_Y(t) = \int_0^t f_Y(\tau)\,d\tau$ of a phase density supported on
$[0, 2\pi)$. -/
noncomputable def phaseCDF (fY : ℝ → ℝ) (t : ℝ) : ℝ := ∫ τ in (0 : ℝ)..t, fY τ
/-- Unfolding lemma for `phaseCDF`. -/
theorem phaseCDF_def (fY : ℝ → ℝ) (t : ℝ) : phaseCDF fY t = ∫ τ in (0 : ℝ)..t, fY τ := rfl
/-- The cumulative integral `phaseCDF fY` vanishes at $0$. -/
@[simp, grind =] theorem phaseCDF_zero (fY : ℝ → ℝ) : phaseCDF fY 0 = 0 :=
  intervalIntegral.integral_same
/-- For $t \le 0$ and any density $f_Y$ supported on $[0, 2\pi)$, the convolution density
$f_{X+Y}(t)$ vanishes. -/
theorem phaseSumConvPDF_of_nonpos {fY : ℝ → ℝ} (hsupp : ∀ τ ∉ phaseIco, fY τ = 0)
    {t : ℝ} (ht : t ≤ 0) : phaseSumConvPDF fY t = 0 := by
  rw [phaseSumConvPDF]
  have hae : (fun τ : ℝ ↦ uniformPhasePDF (t - τ) * fY τ) =ᵐ[volume] fun _ ↦ (0 : ℝ) := by
    have h0 : ∀ᵐ τ : ℝ ∂volume, τ ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [h0] with τ hτ0
    by_cases hτ : τ ∈ phaseIco
    · have hτ_pos : 0 < τ := lt_of_le_of_ne' hτ.1 hτ0
      have hnot : t - τ ∉ phaseIco := fun h ↦ by linarith [h.1]
      simp [uniformPhasePDF_of_notMem hnot]
    · simp [hsupp τ hτ]
  rw [integral_congr_ae hae, integral_zero]
/-- For $4\pi \le t$ and any density $f_Y$ supported on $[0, 2\pi)$, the convolution density
$f_{X+Y}(t)$ vanishes. -/
theorem phaseSumConvPDF_of_four_pi_le {fY : ℝ → ℝ} (hsupp : ∀ τ ∉ phaseIco, fY τ = 0)
    {t : ℝ} (ht : 4 * Real.pi ≤ t) : phaseSumConvPDF fY t = 0 := by
  rw [phaseSumConvPDF]
  have hzero : (fun τ : ℝ ↦ uniformPhasePDF (t - τ) * fY τ) = fun _ ↦ (0 : ℝ) := by
    ext τ; by_cases hτ : τ ∈ phaseIco
    · have hnot : t - τ ∉ phaseIco := fun h ↦ by linarith [hτ.2, h.2]
      simp [uniformPhasePDF_of_notMem hnot]
    · simp [hsupp τ hτ]
  rw [hzero, integral_zero]
/-- On the lower branch $t \in [0, 2\pi]$, the convolution density $f_{X+Y}(t)$ of a uniform phase
with a density $f_Y$ supported on $[0, 2\pi)$ equals $(2\pi)^{-1} \int_0^t f_Y(\tau)\,d\tau$. -/
theorem phaseSumConvPDF_eq_intervalIntegral_of_mem_Icc_zero_two_pi {fY : ℝ → ℝ}
    (hsupp : ∀ τ ∉ phaseIco, fY τ = 0) {t : ℝ} (ht : t ∈ Set.Icc 0 (2 * Real.pi)) :
    phaseSumConvPDF fY t = (2 * Real.pi)⁻¹ * ∫ τ in (0 : ℝ)..t, fY τ := by
  rw [phaseSumConvPDF]
  have hae : (fun τ : ℝ ↦ uniformPhasePDF (t - τ) * fY τ) =ᵐ[volume]
      (Set.Ioc 0 t).indicator (fun τ ↦ (2 * Real.pi)⁻¹ * fY τ) := by
    have h0 : ∀ᵐ τ : ℝ ∂volume, τ ≠ 0 := by rw [ae_iff]; simp
    have h2pi : ∀ᵐ τ : ℝ ∂volume, τ ≠ 2 * Real.pi := by rw [ae_iff]; simp
    filter_upwards [h0, h2pi] with τ hτ0 hτ2pi
    by_cases hmem : τ ∈ Set.Ioc 0 t
    · have hτ_phase : τ ∈ phaseIco := ⟨hmem.1.le, lt_of_le_of_ne (hmem.2.trans ht.2) hτ2pi⟩
      have htτ_phase : t - τ ∈ phaseIco := ⟨sub_nonneg.mpr hmem.2, by linarith [hmem.1, ht.2]⟩
      rw [indicator_of_mem hmem, uniformPhasePDF_of_mem htτ_phase]
    · rw [indicator_of_notMem hmem]
      by_cases hτ_phase : τ ∈ phaseIco
      · have hτ_pos : 0 < τ := lt_of_le_of_ne' hτ_phase.1 hτ0
        have hgt : t < τ := lt_of_not_ge fun hle ↦ hmem ⟨hτ_pos, hle⟩
        have htτ_not : t - τ ∉ phaseIco := fun h ↦ by linarith [h.1]
        simp [uniformPhasePDF_of_notMem htτ_not]
      · simp [hsupp τ hτ_phase]
  rw [integral_congr_ae hae, integral_indicator measurableSet_Ioc,
    integral_const_mul, intervalIntegral.integral_of_le ht.1]
/-- On the lower branch $t \in [0, 2\pi]$, $f_{X+Y}(t) = (2\pi)^{-1} F_Y(t)$. -/
theorem phaseSumConvPDF_of_mem_Icc_zero_two_pi {fY : ℝ → ℝ}
    (hsupp : ∀ τ ∉ phaseIco, fY τ = 0) {t : ℝ} (ht : t ∈ Set.Icc 0 (2 * Real.pi)) :
    phaseSumConvPDF fY t = (2 * Real.pi)⁻¹ * phaseCDF fY t :=
  phaseSumConvPDF_eq_intervalIntegral_of_mem_Icc_zero_two_pi hsupp ht
/-- On the upper branch $t \in [2\pi, 4\pi]$, the convolution density $f_{X+Y}(t)$ equals
$(2\pi)^{-1} \int_{t - 2\pi}^{2\pi} f_Y(\tau)\,d\tau$. -/
theorem phaseSumConvPDF_eq_intervalIntegral_of_mem_Icc_two_pi_four_pi {fY : ℝ → ℝ}
    (hsupp : ∀ τ ∉ phaseIco, fY τ = 0) {t : ℝ} (ht : t ∈ Set.Icc (2 * Real.pi) (4 * Real.pi)) :
    phaseSumConvPDF fY t = (2 * Real.pi)⁻¹ * ∫ τ in (t - 2 * Real.pi)..(2 * Real.pi), fY τ := by
  rw [phaseSumConvPDF]
  have hae : (fun τ : ℝ ↦ uniformPhasePDF (t - τ) * fY τ) =ᵐ[volume]
      (Set.Ioc (t - 2 * Real.pi) (2 * Real.pi)).indicator (fun τ ↦ (2 * Real.pi)⁻¹ * fY τ) := by
    have h2pi : ∀ᵐ τ : ℝ ∂volume, τ ≠ 2 * Real.pi := by rw [ae_iff]; simp
    filter_upwards [h2pi] with τ hτ2pi
    by_cases hmem : τ ∈ Set.Ioc (t - 2 * Real.pi) (2 * Real.pi)
    · have hτ_phase : τ ∈ phaseIco := ⟨by linarith [ht.1, hmem.1], lt_of_le_of_ne hmem.2 hτ2pi⟩
      have htτ_phase : t - τ ∈ phaseIco := ⟨by linarith [hmem.2, ht.1], by linarith [hmem.1]⟩
      rw [indicator_of_mem hmem, uniformPhasePDF_of_mem htτ_phase]
    · rw [indicator_of_notMem hmem]
      by_cases hτ_phase : τ ∈ phaseIco
      · have hle : τ ≤ t - 2 * Real.pi := le_of_not_gt fun hgt ↦ hmem ⟨hgt, hτ_phase.2.le⟩
        have htτ_not : t - τ ∉ phaseIco := fun h ↦ by linarith [h.2]
        simp [uniformPhasePDF_of_notMem htτ_not]
      · simp [hsupp τ hτ_phase]
  have hle : t - 2 * Real.pi ≤ 2 * Real.pi := by linarith [ht.2]
  rw [integral_congr_ae hae, integral_indicator measurableSet_Ioc,
    integral_const_mul, intervalIntegral.integral_of_le hle]
/-- On the upper branch $t \in [2\pi, 4\pi]$, for an integrable density $f_Y$ supported on
$[0, 2\pi)$ with total mass $F_Y(2\pi) = 1$, $f_{X+Y}(t) = (2\pi)^{-1} (1 - F_Y(t - 2\pi))$. -/
theorem phaseSumConvPDF_of_mem_Icc_two_pi_four_pi {fY : ℝ → ℝ} (hfY : Integrable fY volume)
    (hsupp : ∀ τ ∉ phaseIco, fY τ = 0) (hmass : phaseCDF fY (2 * Real.pi) = 1)
    {t : ℝ} (ht : t ∈ Set.Icc (2 * Real.pi) (4 * Real.pi)) :
    phaseSumConvPDF fY t = (2 * Real.pi)⁻¹ * (1 - phaseCDF fY (t - 2 * Real.pi)) := by
  rw [phaseSumConvPDF_eq_intervalIntegral_of_mem_Icc_two_pi_four_pi hsupp ht]
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hfY.intervalIntegrable (a := 0) (b := t - 2 * Real.pi))
    (hfY.intervalIntegrable (a := t - 2 * Real.pi) (b := 2 * Real.pi))
  change phaseCDF fY (t - 2 * Real.pi) + (∫ τ in (t - 2 * Real.pi)..(2 * Real.pi), fY τ) =
    phaseCDF fY (2 * Real.pi) at hadj
  rw [hmass] at hadj; rw [eq_sub_of_add_eq' hadj]
/-- Wrapped modulo-$2\pi$ density identity: for any integrable probability density $f_Y$ supported
on $[0, 2\pi)$ with $\int_0^{2\pi} f_Y(\tau)\,d\tau = 1$ and any $t \in [0, 2\pi]$, the two
branches of $f_{X+Y}$ wrapping to $t$ sum to the constant uniform density $(2\pi)^{-1}$. -/
theorem phaseSumConvPDF_add_shift_two_pi {fY : ℝ → ℝ} (hfY : Integrable fY volume)
    (hsupp : ∀ τ ∉ phaseIco, fY τ = 0) (hmass : phaseCDF fY (2 * Real.pi) = 1)
    {t : ℝ} (ht : t ∈ Set.Icc 0 (2 * Real.pi)) :
    phaseSumConvPDF fY t + phaseSumConvPDF fY (t + 2 * Real.pi) = (2 * Real.pi)⁻¹ := by
  have ht2 : t + 2 * Real.pi ∈ Set.Icc (2 * Real.pi) (4 * Real.pi) :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [phaseSumConvPDF_of_mem_Icc_zero_two_pi hsupp ht,
    phaseSumConvPDF_of_mem_Icc_two_pi_four_pi hfY hsupp hmass ht2, add_sub_cancel_right]; ring
/-- The wrapped cumulative distribution integral
$\int_0^t f_{X+Y}(\tau)\,d\tau + \int_{2\pi}^{t+2\pi} f_{X+Y}(\tau)\,d\tau$ equals the uniform CDF
$t / (2\pi)$ for every $t \in [0, 2\pi]$. -/
theorem wrapped_cdf_phaseSumConvPDF {fY : ℝ → ℝ} (hfY : Integrable fY volume)
    (hsupp : ∀ τ ∉ phaseIco, fY τ = 0) (hmass : phaseCDF fY (2 * Real.pi) = 1)
    {t : ℝ} (ht : t ∈ Set.Icc 0 (2 * Real.pi)) :
    (∫ τ in (0 : ℝ)..t, phaseSumConvPDF fY τ) +
        (∫ τ in (2 * Real.pi)..(t + 2 * Real.pi), phaseSumConvPDF fY τ) = t / (2 * Real.pi) := by
  have hshift : (∫ τ in (2 * Real.pi)..(t + 2 * Real.pi), phaseSumConvPDF fY τ) =
      ∫ τ in (0 : ℝ)..t, phaseSumConvPDF fY (τ + 2 * Real.pi) := by
    have h := (intervalIntegral.integral_comp_add_right (fun τ ↦ phaseSumConvPDF fY τ)
      (2 * Real.pi) (a := 0) (b := t)).symm
    rwa [zero_add] at h
  have hcont_cdf : Continuous (phaseCDF fY) :=
    intervalIntegral.continuous_primitive (fun a b ↦ hfY.intervalIntegrable) 0
  have hint1 : IntervalIntegrable (phaseSumConvPDF fY) volume 0 t := by
    refine ((hcont_cdf.const_mul (2 * Real.pi)⁻¹).intervalIntegrable 0 t).congr fun τ hτ ↦ ?_
    rw [Set.uIoc_of_le ht.1] at hτ
    exact (phaseSumConvPDF_of_mem_Icc_zero_two_pi hsupp ⟨hτ.1.le, hτ.2.trans ht.2⟩).symm
  have hint2 : IntervalIntegrable (fun τ ↦ phaseSumConvPDF fY (τ + 2 * Real.pi)) volume 0 t := by
    have hcont2 : Continuous (fun τ ↦ (2 * Real.pi)⁻¹ * (1 - phaseCDF fY τ)) :=
      continuous_const.mul (continuous_const.sub hcont_cdf)
    refine (hcont2.intervalIntegrable 0 t).congr fun τ hτ ↦ ?_
    rw [Set.uIoc_of_le ht.1] at hτ
    have hτ2 : τ + 2 * Real.pi ∈ Set.Icc (2 * Real.pi) (4 * Real.pi) :=
      ⟨by linarith [hτ.1], by linarith [hτ.2, ht.2]⟩
    simpa [add_sub_cancel_right] using
      (phaseSumConvPDF_of_mem_Icc_two_pi_four_pi hfY hsupp hmass hτ2).symm
  rw [hshift, ← intervalIntegral.integral_add hint1 hint2]
  have hcongr : ∫ τ in (0 : ℝ)..t, (phaseSumConvPDF fY τ + phaseSumConvPDF fY (τ + 2 * Real.pi)) =
      ∫ _ in (0 : ℝ)..t, (2 * Real.pi)⁻¹ := by
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [Set.uIcc_of_le ht.1] at hτ
    exact phaseSumConvPDF_add_shift_two_pi hfY hsupp hmass ⟨hτ.1, hτ.2.trans ht.2⟩
  rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul, div_eq_mul_inv]
/-- Integrating the wrapped density $f_{X+Y}(\tau) + f_{X+Y}(\tau + 2\pi)$ over $[0, t]$ for
$t \in [0, 2\pi]$ yields `ProbabilityTheory.cdf uniformPhaseMeasure t`. -/
theorem integral_phaseSumConvPDF_add_shift_two_pi {fY : ℝ → ℝ} (hfY : Integrable fY volume)
    (hsupp : ∀ τ ∉ phaseIco, fY τ = 0) (hmass : phaseCDF fY (2 * Real.pi) = 1)
    {t : ℝ} (ht : t ∈ Set.Icc 0 (2 * Real.pi)) :
    (∫ τ in (0 : ℝ)..t, (phaseSumConvPDF fY τ + phaseSumConvPDF fY (τ + 2 * Real.pi))) =
      ProbabilityTheory.cdf uniformPhaseMeasure t := by
  have hcongr : ∫ τ in (0 : ℝ)..t, (phaseSumConvPDF fY τ + phaseSumConvPDF fY (τ + 2 * Real.pi)) =
      ∫ _ in (0 : ℝ)..t, (2 * Real.pi)⁻¹ := by
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [Set.uIcc_of_le ht.1] at hτ
    exact phaseSumConvPDF_add_shift_two_pi hfY hsupp hmass ⟨hτ.1, hτ.2.trans ht.2⟩
  rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    uniformPhaseMeasure, TauCeti.Probability.cdf_uniformMeasure Real.two_pi_pos t]
  rcases eq_or_lt_of_le ht.1 with rfl | hpos
  · simp
  · have hnot0 : ¬ t ≤ 0 := not_le.mpr hpos
    rcases lt_or_eq_of_le ht.2 with hlt | rfl
    · simp [hnot0, hlt, div_eq_mul_inv]
    · simp [hnot0]; field_simp [Real.pi_ne_zero]

/-! ### 5. Product-Measure Shearing, Uniform Masking, and Independence Preservation -/

/-- Shearing `uniformPhaseMeasure.prod ν` along `(x, b) ↦ (addModTwoPi x (g b), b)` preserves
`uniformPhaseMeasure.prod ν` for any sigma-finite measure `ν` and measurable phase shift
`g : β → ℝ`. -/
theorem map_prod_uniformPhaseMeasure_addModTwoPi_left {β : Type*} [MeasurableSpace β]
    (ν : Measure β) [SigmaFinite ν] {g : β → ℝ} (hg : Measurable g) :
    (uniformPhaseMeasure.prod ν).map (fun p : ℝ × β ↦ (addModTwoPi p.1 (g p.2), p.2)) =
      uniformPhaseMeasure.prod ν := by
  let T : ℝ × β → ℝ × β := fun p ↦ (addModTwoPi p.1 (g p.2), p.2)
  have hT : Measurable T :=
    (measurable_comp_addModTwoPi measurable_fst (hg.comp measurable_snd)).prodMk measurable_snd
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  rw [Measure.map_apply hT (MeasurableSet.prod hs ht),
    ← lintegral_indicator_one (hT (MeasurableSet.prod hs ht))]
  change ∫⁻ p : ℝ × β, (T ⁻¹' (s ×ˢ t)).indicator (fun _ ↦ (1 : ℝ≥0∞)) p
    ∂(uniformPhaseMeasure.prod ν) = uniformPhaseMeasure s * ν t
  rw [lintegral_prod_symm _
    (measurable_const.indicator (hT (MeasurableSet.prod hs ht))).aemeasurable]
  have h_inner : ∀ b : β,
      (∫⁻ x : ℝ, (T ⁻¹' (s ×ˢ t)).indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, b) ∂uniformPhaseMeasure) =
        t.indicator (fun _ ↦ uniformPhaseMeasure s) b := by
    intro b; by_cases hbt : b ∈ t
    · have h_ind : (fun x : ℝ ↦ (T ⁻¹' (s ×ˢ t)).indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, b)) =
          fun x ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (addModTwoPi x (g b)) := by
        ext x; by_cases hxs : addModTwoPi x (g b) ∈ s <;> simp [T, hxs, hbt]
      rw [h_ind, indicator_of_mem hbt]
      have hmap := lintegral_map (f := s.indicator (fun _ ↦ (1 : ℝ≥0∞)))
        (measurable_const.indicator hs)
        (by fun_prop : Measurable (fun x : ℝ ↦ addModTwoPi x (g b))) (μ := uniformPhaseMeasure)
      rw [← hmap, map_addModTwoPi_const_right (g b)]; exact lintegral_indicator_one hs
    · have h_ind : (fun x : ℝ ↦ (T ⁻¹' (s ×ˢ t)).indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, b)) = 0 := by
        ext x; simp [T, hbt]
      rw [h_ind, indicator_of_notMem hbt]; exact lintegral_zero
  simp_rw [h_inner]; rw [lintegral_indicator ht, setLIntegral_const, mul_comm]
/-- Pushing `uniformPhaseMeasure.prod ν` forward by `(x, y) ↦ addModTwoPi x y` yields
`uniformPhaseMeasure` for any probability measure `ν` on `ℝ`. -/
theorem map_addModTwoPi_prod_uniformPhaseMeasure_left (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    (uniformPhaseMeasure.prod ν).map (fun p : ℝ × ℝ ↦ addModTwoPi p.1 p.2) =
      uniformPhaseMeasure := by
  have hcomp : (fun p : ℝ × ℝ ↦ addModTwoPi p.1 p.2) =
      Prod.fst ∘ (fun p : ℝ × ℝ ↦ (addModTwoPi p.1 p.2, p.2)) := rfl
  have hshear := map_prod_uniformPhaseMeasure_addModTwoPi_left ν (g := fun y ↦ y) measurable_id
  rw [hcomp, ← Measure.map_map measurable_fst (by fun_prop), hshear, measurePreserving_fst.map_eq]
/-- General joint law and independence theorem for modulo-$2\pi$ phase masking: if `X` has law
`uniformPhaseMeasure` and is independent of an a.e.-measurable random variable `Z : Ω → β`, then
for any measurable phase shift `g : β → ℝ`, `ω ↦ addModTwoPi (X ω) (g (Z ω))` has law
`uniformPhaseMeasure` and is independent of `Z`. -/
theorem hasLaw_and_indepFun_addModTwoPi_comp_right {Ω β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace β] {P : Measure Ω}
    {X : Ω → ℝ} {Z : Ω → β} {g : β → ℝ}
    (hX : HasLaw X uniformPhaseMeasure P) (hZ : AEMeasurable Z P)
    (hXZ : IndepFun X Z P) (hg : Measurable g) :
    HasLaw (fun ω ↦ addModTwoPi (X ω) (g (Z ω))) uniformPhaseMeasure P ∧
      IndepFun (fun ω ↦ addModTwoPi (X ω) (g (Z ω))) Z P := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let ν : Measure β := P.map Z
  have : IsProbabilityMeasure ν := ⟨by
    rw [Measure.map_apply_of_aemeasurable hZ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hZ_law : HasLaw Z ν P := ⟨hZ, rfl⟩
  let G : ℝ × β → ℝ × β := fun p ↦ (addModTwoPi p.1 (g p.2), p.2)
  have hG : Measurable G :=
    (measurable_comp_addModTwoPi measurable_fst (hg.comp measurable_snd)).prodMk measurable_snd
  have hm : AEMeasurable (fun ω ↦ (X ω, Z ω)) P := hX.aemeasurable.prodMk hZ
  have hjoint : HasLaw (fun ω ↦ (addModTwoPi (X ω) (g (Z ω)), Z ω))
      (uniformPhaseMeasure.prod ν) P := by
    refine ⟨hG.comp_aemeasurable hm, ?_⟩
    rw [show (fun ω ↦ (addModTwoPi (X ω) (g (Z ω)), Z ω)) = G ∘ (fun ω ↦ (X ω, Z ω)) from rfl,
      ← AEMeasurable.map_map_of_aemeasurable hG.aemeasurable hm,
      (hXZ.hasLaw_prod hX hZ_law).map_eq]
    exact map_prod_uniformPhaseMeasure_addModTwoPi_left ν hg
  have hsum_law : HasLaw (fun ω ↦ addModTwoPi (X ω) (g (Z ω))) uniformPhaseMeasure P := by
    simpa [Function.comp_def, measurePreserving_fst.map_eq] using
      (measurePreserving_fst (μ := uniformPhaseMeasure) (ν := ν)).comp_hasLaw hjoint
  exact ⟨hsum_law, (indepFun_iff_hasLaw_prodMk_prod hsum_law hZ_law).mpr hjoint⟩
/-- If angle `X` is uniformly distributed in $[0, 2\pi)$ and independent of an a.e.-measurable
random angle `Y`, then their modulo-$2\pi$ sum `ω ↦ addModTwoPi (X ω) (Y ω)` is uniformly
distributed in $[0, 2\pi)`. -/
theorem hasLaw_addModTwoPi_of_indepFun_left {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hX : HasLaw X uniformPhaseMeasure P) (hY : AEMeasurable Y P)
    (hXY : IndepFun X Y P) : HasLaw (fun ω ↦ addModTwoPi (X ω) (Y ω)) uniformPhaseMeasure P :=
  (hasLaw_and_indepFun_addModTwoPi_comp_right hX hY hXY measurable_id).1
/-- `MeasureTheory.pdf.IsUniform` formulation of uniform phase masking: if `X` is uniformly
distributed on `phaseIco = [0, 2π)` and independent of `Y`, then `ω ↦ addModTwoPi (X ω) (Y ω)`
is uniformly distributed on `phaseIco`. -/
theorem isUniform_addModTwoPi_of_indepFun_left {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hX : MeasureTheory.pdf.IsUniform X phaseIco P volume)
    (hY : AEMeasurable Y P) (hXY : IndepFun X Y P) :
    MeasureTheory.pdf.IsUniform (fun ω ↦ addModTwoPi (X ω) (Y ω)) phaseIco P volume := by
  rw [← hasLaw_uniformPhaseMeasure_iff_isUniform_phaseIco] at hX ⊢
  exact hasLaw_addModTwoPi_of_indepFun_left hX hY hXY
/-- Uniform phase masking when `Y` admits a probability density function (`HasPDF Y P`): if `X` has
law `uniformPhaseMeasure` and is independent of `Y`, then `ω ↦ addModTwoPi (X ω) (Y ω)` has law
`uniformPhaseMeasure`. -/
theorem hasLaw_addModTwoPi_of_hasPDF {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hX : HasLaw X uniformPhaseMeasure P) [HasPDF Y P] (hXY : IndepFun X Y P) :
    HasLaw (fun ω ↦ addModTwoPi (X ω) (Y ω)) uniformPhaseMeasure P :=
  hasLaw_addModTwoPi_of_indepFun_left hX (HasPDF.aemeasurable Y P volume) hXY
/-- `MeasureTheory.pdf.IsUniform` formulation of uniform phase masking when `Y` admits a
probability density function (`HasPDF Y P`). -/
theorem isUniform_addModTwoPi_of_hasPDF {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hX : MeasureTheory.pdf.IsUniform X phaseIco P volume) [HasPDF Y P]
    (hXY : IndepFun X Y P) :
    MeasureTheory.pdf.IsUniform (fun ω ↦ addModTwoPi (X ω) (Y ω)) phaseIco P volume :=
  isUniform_addModTwoPi_of_indepFun_left hX (HasPDF.aemeasurable Y P volume) hXY
/-- If `X` has law `uniformPhaseMeasure` and is independent of `Y`, then the modulo-$2\pi$ sum
`ω ↦ addModTwoPi (X ω) (Y ω)` is statistically independent of `Y`. -/
theorem indepFun_addModTwoPi_self_right {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hX : HasLaw X uniformPhaseMeasure P) (hY : AEMeasurable Y P)
    (hXY : IndepFun X Y P) : IndepFun (fun ω ↦ addModTwoPi (X ω) (Y ω)) Y P :=
  (hasLaw_and_indepFun_addModTwoPi_comp_right hX hY hXY measurable_id).2
/-- Symmetric right-uniform masking: if `Y` has law `uniformPhaseMeasure` and is independent of an
a.e.-measurable random angle `X`, then `ω ↦ addModTwoPi (X ω) (Y ω)` has law
`uniformPhaseMeasure`. -/
theorem hasLaw_addModTwoPi_of_indepFun_right {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : HasLaw Y uniformPhaseMeasure P)
    (hXY : IndepFun X Y P) : HasLaw (fun ω ↦ addModTwoPi (X ω) (Y ω)) uniformPhaseMeasure P := by
  simp_rw [addModTwoPi_comm (X _)]; exact hasLaw_addModTwoPi_of_indepFun_left hY hX hXY.symm
/-- `MeasureTheory.pdf.IsUniform` formulation of right-uniform phase masking. -/
theorem isUniform_addModTwoPi_of_indepFun_right {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hX : AEMeasurable X P)
    (hY : MeasureTheory.pdf.IsUniform Y phaseIco P volume) (hXY : IndepFun X Y P) :
    MeasureTheory.pdf.IsUniform (fun ω ↦ addModTwoPi (X ω) (Y ω)) phaseIco P volume := by
  rw [← hasLaw_uniformPhaseMeasure_iff_isUniform_phaseIco] at hY ⊢
  exact hasLaw_addModTwoPi_of_indepFun_right hX hY hXY
/-- If `Y` has law `uniformPhaseMeasure` and is independent of `X`, then `X` and
`ω ↦ addModTwoPi (X ω) (Y ω)` are statistically independent. -/
theorem indepFun_self_addModTwoPi_right {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : HasLaw Y uniformPhaseMeasure P)
    (hXY : IndepFun X Y P) : IndepFun X (fun ω ↦ addModTwoPi (X ω) (Y ω)) P := by
  simp_rw [addModTwoPi_comm (X _)]; exact (indepFun_addModTwoPi_self_right hY hX hXY.symm).symm
/-- Modulo-$2\pi$ subtraction with a left uniform phase: if `X` has law `uniformPhaseMeasure` and is
independent of `Y`, then `ω ↦ subModTwoPi (X ω) (Y ω)` has law `uniformPhaseMeasure`. -/
theorem hasLaw_subModTwoPi_of_indepFun_left {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hX : HasLaw X uniformPhaseMeasure P) (hY : AEMeasurable Y P)
    (hXY : IndepFun X Y P) : HasLaw (fun ω ↦ subModTwoPi (X ω) (Y ω)) uniformPhaseMeasure P := by
  simp_rw [subModTwoPi_eq_addModTwoPi_negModTwoPi]
  exact (hasLaw_and_indepFun_addModTwoPi_comp_right hX hY hXY measurable_negModTwoPi).1
/-- If `X` has law `uniformPhaseMeasure` and is independent of `Y`, then
`ω ↦ subModTwoPi (X ω) (Y ω)` is independent of `Y`. -/
theorem indepFun_subModTwoPi_self_right {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hX : HasLaw X uniformPhaseMeasure P) (hY : AEMeasurable Y P)
    (hXY : IndepFun X Y P) : IndepFun (fun ω ↦ subModTwoPi (X ω) (Y ω)) Y P := by
  simp_rw [subModTwoPi_eq_addModTwoPi_negModTwoPi]
  exact (hasLaw_and_indepFun_addModTwoPi_comp_right hX hY hXY measurable_negModTwoPi).2
/-- Modulo-$2\pi$ subtraction with a right uniform phase: if `Y` has law `uniformPhaseMeasure` and
is independent of `X`, then `ω ↦ subModTwoPi (X ω) (Y ω)` has law `uniformPhaseMeasure`. -/
theorem hasLaw_subModTwoPi_of_indepFun_right {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : HasLaw Y uniformPhaseMeasure P)
    (hXY : IndepFun X Y P) : HasLaw (fun ω ↦ subModTwoPi (X ω) (Y ω)) uniformPhaseMeasure P := by
  have hY_neg : HasLaw (fun ω ↦ negModTwoPi (Y ω)) uniformPhaseMeasure P := by
    rw [← map_negModTwoPi_uniformPhaseMeasure]
    exact (hasLaw_map measurable_negModTwoPi.aemeasurable).comp hY
  simp_rw [subModTwoPi_eq_addModTwoPi_negModTwoPi]
  exact hasLaw_addModTwoPi_of_indepFun_right hX hY_neg
    (hXY.comp measurable_id measurable_negModTwoPi)
/-- If `Y` has law `uniformPhaseMeasure` and is independent of `X`, then `X` and
`ω ↦ subModTwoPi (X ω) (Y ω)` are statistically independent. -/
theorem indepFun_self_subModTwoPi_right {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : HasLaw Y uniformPhaseMeasure P)
    (hXY : IndepFun X Y P) : IndepFun X (fun ω ↦ subModTwoPi (X ω) (Y ω)) P := by
  have hY_neg : HasLaw (fun ω ↦ negModTwoPi (Y ω)) uniformPhaseMeasure P := by
    rw [← map_negModTwoPi_uniformPhaseMeasure]
    exact (hasLaw_map measurable_negModTwoPi.aemeasurable).comp hY
  simp_rw [subModTwoPi_eq_addModTwoPi_negModTwoPi]
  exact indepFun_self_addModTwoPi_right hX hY_neg
    (hXY.comp measurable_id measurable_negModTwoPi)
/-- Conditioner generalization: if a uniform phase `Φ` is independent of a random variable
`Z : Ω → β` and `f : β → ℝ` is measurable, then `ω ↦ addModTwoPi (f (Z ω)) (Φ ω)` has law
`uniformPhaseMeasure`. -/
theorem hasLaw_addModTwoPi_comp_left {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Ω} {Φ : Ω → ℝ} {Z : Ω → β} {f : β → ℝ}
    (hΦ : HasLaw Φ uniformPhaseMeasure P) (hZ : AEMeasurable Z P)
    (hZΦ : IndepFun Z Φ P) (hf : Measurable f) :
    HasLaw (fun ω ↦ addModTwoPi (f (Z ω)) (Φ ω)) uniformPhaseMeasure P := by
  simp_rw [addModTwoPi_comm (f (Z _))]
  exact (hasLaw_and_indepFun_addModTwoPi_comp_right hΦ hZ hZΦ.symm hf).1
/-- Conditioner generalization: if a uniform phase `Φ` is independent of a random variable
`Z : Ω → β` and `f : β → ℝ` is measurable, then `ω ↦ addModTwoPi (f (Z ω)) (Φ ω)` is statistically
independent of `Z`. -/
theorem indepFun_addModTwoPi_comp_left {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Ω} {Φ : Ω → ℝ} {Z : Ω → β} {f : β → ℝ}
    (hΦ : HasLaw Φ uniformPhaseMeasure P) (hZ : AEMeasurable Z P)
    (hZΦ : IndepFun Z Φ P) (hf : Measurable f) :
    IndepFun (fun ω ↦ addModTwoPi (f (Z ω)) (Φ ω)) Z P := by
  simp_rw [addModTwoPi_comm (f (Z _))]
  exact (hasLaw_and_indepFun_addModTwoPi_comp_right hΦ hZ hZΦ.symm hf).2
/-- Symmetric form of `indepFun_addModTwoPi_comp_left`: `Z` is independent of
`ω ↦ addModTwoPi (f (Z ω)) (Φ ω)`. -/
theorem indepFun_comp_addModTwoPi_left {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Ω} {Φ : Ω → ℝ} {Z : Ω → β} {f : β → ℝ}
    (hΦ : HasLaw Φ uniformPhaseMeasure P) (hZ : AEMeasurable Z P)
    (hZΦ : IndepFun Z Φ P) (hf : Measurable f) :
    IndepFun Z (fun ω ↦ addModTwoPi (f (Z ω)) (Φ ω)) P :=
  (indepFun_addModTwoPi_comp_left hΦ hZ hZΦ hf).symm

/-! ### 6. Non-Vacuity and Sharpness Witnesses -/

/-- Canonical joint non-vacuity witness on `(ℝ × ℝ, uniformPhaseMeasure.prod uniformPhaseMeasure)`:
the coordinate projections `Prod.fst` and `Prod.snd` have law `uniformPhaseMeasure`, are
independent, and their modulo-$2\pi$ sum has law `uniformPhaseMeasure` and is independent of
`Prod.snd`. -/
theorem hasLaw_and_indepFun_addModTwoPi_fst_snd_uniformPhaseMeasure :
    HasLaw (Prod.fst : ℝ × ℝ → ℝ) uniformPhaseMeasure
        (uniformPhaseMeasure.prod uniformPhaseMeasure) ∧
      HasLaw (Prod.snd : ℝ × ℝ → ℝ) uniformPhaseMeasure
        (uniformPhaseMeasure.prod uniformPhaseMeasure) ∧
      IndepFun (Prod.fst : ℝ × ℝ → ℝ) (Prod.snd : ℝ × ℝ → ℝ)
        (uniformPhaseMeasure.prod uniformPhaseMeasure) ∧
      HasLaw (fun p : ℝ × ℝ ↦ addModTwoPi p.1 p.2) uniformPhaseMeasure
        (uniformPhaseMeasure.prod uniformPhaseMeasure) ∧
      IndepFun (fun p : ℝ × ℝ ↦ addModTwoPi p.1 p.2) (Prod.snd : ℝ × ℝ → ℝ)
        (uniformPhaseMeasure.prod uniformPhaseMeasure) := by
  let μ := uniformPhaseMeasure
  have hfst : HasLaw (Prod.fst : ℝ × ℝ → ℝ) μ (μ.prod μ) :=
    ⟨measurable_fst.aemeasurable, measurePreserving_fst.map_eq⟩
  have hsnd : HasLaw (Prod.snd : ℝ × ℝ → ℝ) μ (μ.prod μ) :=
    ⟨measurable_snd.aemeasurable, measurePreserving_snd.map_eq⟩
  have hind : IndepFun (Prod.fst : ℝ × ℝ → ℝ) (Prod.snd : ℝ × ℝ → ℝ) (μ.prod μ) :=
    (indepFun_iff_hasLaw_prodMk_prod hfst hsnd).mpr ⟨measurable_id.aemeasurable, Measure.map_id⟩
  exact ⟨hfst, hsnd, hind, hasLaw_addModTwoPi_of_indepFun_left hfst hsnd.aemeasurable hind,
    indepFun_addModTwoPi_self_right hfst hsnd.aemeasurable hind⟩
/-- On `(ℝ, uniformPhaseMeasure)`, both `id` and `negModTwoPi` have law `uniformPhaseMeasure`. -/
theorem hasLaw_negModTwoPi_id_uniformPhaseMeasure :
    HasLaw (id : ℝ → ℝ) uniformPhaseMeasure uniformPhaseMeasure ∧
      HasLaw negModTwoPi uniformPhaseMeasure uniformPhaseMeasure :=
  ⟨⟨measurable_id.aemeasurable, Measure.map_id⟩,
    ⟨measurable_negModTwoPi.aemeasurable, map_negModTwoPi_uniformPhaseMeasure⟩⟩
/-- Sharpness counterexample for the independence hypothesis in uniform phase masking: on
`(ℝ, uniformPhaseMeasure)`, both `X = id` and `Y = negModTwoPi` have law `uniformPhaseMeasure`,
yet their modulo-$2\pi$ sum `ω ↦ addModTwoPi ω (negModTwoPi ω)` is identically $0$ and therefore
does not have law `uniformPhaseMeasure`. -/
theorem not_hasLaw_addModTwoPi_negModTwoPi_self :
    ¬ HasLaw (fun ω : ℝ ↦ addModTwoPi ω (negModTwoPi ω))
        uniformPhaseMeasure uniformPhaseMeasure := by
  intro hlaw; have hmap := hlaw.map_eq; simp only [addModTwoPi_negModTwoPi_self] at hmap
  have happly := congrArg (fun μ : Measure ℝ ↦ μ (Set.Iio Real.pi)) hmap
  rw [Measure.map_const, measure_univ, one_smul, Measure.dirac_apply' 0 measurableSet_Iio,
    Set.indicator_of_mem (mem_Iio.mpr Real.pi_pos), Pi.one_apply, uniformPhaseMeasure,
    TauCeti.Probability.uniformMeasure_Iio Real.two_pi_pos (by linarith [Real.pi_pos])] at happly
  have hreal := congrArg ENNReal.toReal happly
  have hdiv : (Real.pi - 0) / (2 * Real.pi - 0) = (2 : ℝ)⁻¹ := by
    field_simp [Real.pi_ne_zero]; ring
  rw [hdiv, ENNReal.toReal_one, ENNReal.toReal_ofReal (by norm_num)] at hreal; norm_num at hreal

end Papers.arxiv_2111_15046
