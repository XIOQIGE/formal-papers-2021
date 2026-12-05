module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazumasa Nomura, Paul Terwilliger,
   "Compatibility and companions for Leonard pairs", arXiv:2112.13326 (v1),
   https://arxiv.org/abs/2112.13326. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2112_13326.OmegaCharacterization
public import Papers.arxiv_2112_13326.LeonardType

import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Parameter Arrays of Type IV

Formalization of Section 28 of Kazumasa Nomura and Paul Terwilliger,
*Compatibility and companions for Leonard pairs* (`arXiv:2112.13326v1`), under standard Lean
axioms:

1. **Type-$\mathrm{IV}$ parameter array construction (`typeIVParamArray`)**: explicit diameter
   $d = 3$ parameter array associated with a 7-tuple $(\delta, h, s, \delta^*, h^*, s^*, r)$ of
   scalars in a field $F$, together with entrywise evaluation lemmas at $0, 1, 2, 3$ (for
   $\theta, \theta^*$) and $0, 1, 2$ (for $\varphi, \phi$).
2. **Nonvanishing characterization, admissibility, and uniqueness**: equivalence in characteristic
   $2$ between injectivity of $\theta, \theta^*$ plus nonvanishing of $\varphi, \phi$ and the ten
   scalar inequalities on $(h, s, h^*, s^*, r)$; admissibility and type-$\mathrm{IV}$
   membership ($\beta = 2$, $\mathrm{char}(F) = 2$) of `typeIVParamArray`; and existence and
   uniqueness of the representing tuple $(\delta, h, s, \delta^*, h^*, s^*, r)$ for every
   admissible type-$\mathrm{IV}$ parameter array.
3. **Basic sequences for parameter arrays and Leonard systems of type $\mathrm{IV}$
   (`IsTypeIVBasicSeq`, `IsLeonardSysTypeIVBasicSeq`)**: canonical basic-sequence predicates in
   the order $(\delta, h, s, \delta^*, h^*, s^*, r)$, nonvanishing projections, uniqueness,
   dual-parameter agreement under shared $\theta^*$, and transformation laws under
   $\Phi^\downarrow$, $\Phi^\Downarrow$, $\Phi^\vee$, and nondegenerate affine transformations.
4. **Invariant value $\kappa = h^2$, the type-$\mathrm{IV}$ `(R, S, T)` identity, and the
   compatibility refinement**: proof that $\kappa = h^2$, verification of
   `SatisfiesRSTEquation P (le_refl 3) rstRTypeIV rstSTypeIV rstTTypeIV`, and deduction of the
   compatibility criterion in terms of $\kappa$, $\varphi_1 \phi_1$, and $\varphi_3 \phi_3$ (as
   well as endpoint intersection numbers $a_0$ and $a_3$) for type $\mathrm{IV}$.

## Main declarations

- `typeIVParamArray`, `typeIVParamArray_def`, `typeIVParamArray_cond_iff`,
  `isAdmissible_and_typeIV_of_cond`, `isAdmissible_typeIVParamArray_iff`,
  `existsUnique_typeIVParamArray`, `existsUnique_typeIVParamArray_of_typeIV`.
- `IsTypeIVBasicSeq`, `IsLeonardSysTypeIVBasicSeq`, `IsTypeIVBasicSeq.eq`,
  `exists_isTypeIVBasicSeq`, `IsTypeIVBasicSeq.star_eq_of_thetaStar_eq`,
  `IsTypeIVBasicSeq.exists_of_thetaStar_eq`, `IsLeonardSysTypeIVBasicSeq.star_eq_of_thetaStar_eq`,
  `IsLeonardSysTypeIVBasicSeq.exists_of_thetaStar_eq`.
- `IsLeonardSysTypeIVBasicSeq.down`, `IsLeonardSysTypeIVBasicSeq.ddown`,
  `IsLeonardSysTypeIVBasicSeq.bondPartner`, `exists_counterexample_lem_type4_paramDown`,
  `IsLeonardSysTypeIVBasicSeq.affine`, `IsLeonardSysTypeIVBasicSeq.affine_of_mul_ne_zero`.
- `IsTypeIVBasicSeq.invVal_eq`, `IsLeonardSysTypeIVBasicSeq.invVal_eq`,
  `satisfiesRSTEquation_typeIV`, `isOmegaCompatible_iff_invVal_and_endpoints_typeIV`,
  `isOmegaCompatible_iff_invVal_and_interA_endpoints_typeIV`.

## Source correspondence

- `main.tex` (`arXiv:2112.13326v1`), Section 28
  (`\label{sec:parraytype4}`, lines 5657–5826):
  - `\label{lem:type4param}` (lines 5666–5715): `typeIVParamArray`,
    `isAdmissible_and_typeIV_of_ineq`, `isAdmissible_and_typeIV_of_cond`,
    `existsUnique_typeIVParamArray`, `existsUnique_typeIVParamArray_of_typeIV`.
  - `\label{def:type4pseq}` (lines 5717–5725): `IsTypeIVBasicSeq`, `isTypeIVBasicSeq_def`,
    `IsTypeIVBasicSeq.eq`, `exists_isTypeIVBasicSeq`, `existsUnique_isTypeIVBasicSeq`.
  - `\label{lem:type4cond}` (lines 5727–5749): `typeIVParamArray_cond_iff`,
    `isAdmissible_typeIVParamArray_iff`, `isTypeIVBasicSeq_typeIVParamArray_iff`.
  - `\label{def:type4pseqLS}` (lines 5758–5762): `IsLeonardSysTypeIVBasicSeq`,
    `isLeonardSysTypeIVBasicSeq_def`, `IsLeonardSysTypeIVBasicSeq.eq`,
    `exists_isLeonardSysTypeIVBasicSeq`.
  - `\label{lem:type4paramDown}` (lines 5769–5790): `IsTypeIVBasicSeq.down`,
    `IsTypeIVBasicSeq.ddown`, `IsLeonardSysTypeIVBasicSeq.down`,
    `IsLeonardSysTypeIVBasicSeq.ddown`, `IsLeonardSysTypeIVBasicSeq.bondPartner`,
    `exists_counterexample_lem_type4_paramDown`.
  - `\label{lem:type4affine}` (lines 5792–5808): `typeIVParamArray_affine`,
    `IsTypeIVBasicSeq.affine`, `IsLeonardSysTypeIVBasicSeq.affine`,
    `IsLeonardSysTypeIVBasicSeq.affine_of_mul_ne_zero`.
  - `\label{lem:type4kappa}` (lines 5810–5818): `IsTypeIVBasicSeq.invVal_eq`,
    `IsLeonardSysTypeIVBasicSeq.invVal_eq`.
  - Proof of `\label{prop:RST}` for type $\mathrm{IV}$ and `\label{thm:kappamain}` note
    (lines 5820–5825): `IsTypeIVBasicSeq.satisfiesRSTEquation`, `satisfiesRSTEquation_typeIV`,
    `isOmegaCompatible_iff_invVal_and_endpoints_typeIV`,
    `isOmegaCompatible_iff_invVal_and_interA_endpoints_typeIV`,
    `isOmegaCompatible_iff_invVal_and_endpoints_of_typeIV`.

## Formalization notes

1. **`\label{lem:type4paramDown}` (`arXiv:2112.13326v1`, Section 28, lines 5769–5784)**:
   `\label{def:type4pseq}` (line 5723) and line 5765 fix the basic sequence order of a
   type-$\mathrm{IV}$ parameter array or Leonard system as
   $(\delta, h, s, \delta^*, h^*, s^*, r)$, whereas all three rows of the table in
   `\label{lem:type4paramDown}` (lines 5777–5781) transpose positions $2 \leftrightarrow 3$
   ($h, s$ written as $s, h$) and positions $5 \leftrightarrow 6$ ($h^*, s^*$ written as
   $s^*, h^*$), including the third row $\Phi^\vee$ (even though $\Phi^\vee = \Phi$ in
   characteristic $2$ by `\label{note:veeLS2b}`). Whenever $h \neq s$ (for instance $h = 1$ and
   $s = \omega$ with $\omega^2 + \omega + 1 = 0$ over $\overline{\mathbb{F}_2}$), uniqueness of
   the basic sequence refutes all three printed rows
   (`exists_counterexample_lem_type4_paramDown`). We prove the exact basic sequences in the
   $(\delta, h, s, \delta^*, h^*, s^*, r)$ order:
   $(\delta, h, s, \delta^* + h^* s^*, h^*, s^*, r + s^* + s s^*)$ for $\Phi^\downarrow$
   (`IsLeonardSysTypeIVBasicSeq.down`),
   $(\delta + h s, h, s, \delta^*, h^*, s^*, r + s + s s^*)$ for $\Phi^\Downarrow$
   (`IsLeonardSysTypeIVBasicSeq.ddown`), and
   $(\delta, h, s, \delta^*, h^*, s^*, r)$ for $\Phi^\vee$
   (`IsLeonardSysTypeIVBasicSeq.bondPartner`).
-/

@[expose] public section

namespace Papers.arxiv_2112_13326

open Finset Matrix Module.End Polynomial

private lemma two_eq_zero_of_ringChar_eq_two {F : Type*} [Field F] (hc : ringChar F = 2) :
    (2 : F) = 0 := by
  have : CharP F 2 := hc ▸ ringChar.charP F
  exact CharTwo.two_eq_zero

section TypeIVParamArray

variable {F : Type*} [Field F]

/-- The diameter $d = 3$ parameter array associated with scalars
$(\delta, h, s, \delta^*, h^*, s^*, r)$ in $F$. -/
def typeIVParamArray (δ h s δstar hstar sstar r : F) : ParamArray F 3 where
  theta := ![δ, δ + h * (s + 1), δ + h, δ + h * s]
  thetaStar := ![δstar, δstar + hstar * (sstar + 1), δstar + hstar, δstar + hstar * sstar]
  varphi := ![h * hstar * r, h * hstar, h * hstar * (r + s + sstar)]
  phi := ![h * hstar * (r + s + s * sstar), h * hstar, h * hstar * (r + sstar + s * sstar)]

/-- Definitional expansion of `typeIVParamArray`. -/
theorem typeIVParamArray_def (δ h s δstar hstar sstar r : F) :
    typeIVParamArray δ h s δstar hstar sstar r =
      ⟨![δ, δ + h * (s + 1), δ + h, δ + h * s],
        ![δstar, δstar + hstar * (sstar + 1), δstar + hstar, δstar + hstar * sstar],
        ![h * hstar * r, h * hstar, h * hstar * (r + s + sstar)],
        ![h * hstar * (r + s + s * sstar), h * hstar, h * hstar * (r + sstar + s * sstar)]⟩ :=
  rfl

/-- Evaluation of `(typeIVParamArray ...).theta 0`. -/
@[simp, grind =]
theorem typeIVParamArray_theta_zero (δ h s δstar hstar sstar r : F) :
    (typeIVParamArray δ h s δstar hstar sstar r).theta 0 = δ := rfl

/-- Evaluation of `(typeIVParamArray ...).theta 1`. -/
@[simp, grind =]
theorem typeIVParamArray_theta_one (δ h s δstar hstar sstar r : F) :
    (typeIVParamArray δ h s δstar hstar sstar r).theta 1 = δ + h * (s + 1) := rfl

/-- Evaluation of `(typeIVParamArray ...).theta 2`. -/
@[simp, grind =]
theorem typeIVParamArray_theta_two (δ h s δstar hstar sstar r : F) :
    (typeIVParamArray δ h s δstar hstar sstar r).theta 2 = δ + h := rfl

/-- Evaluation of `(typeIVParamArray ...).theta 3`. -/
@[simp, grind =]
theorem typeIVParamArray_theta_three (δ h s δstar hstar sstar r : F) :
    (typeIVParamArray δ h s δstar hstar sstar r).theta 3 = δ + h * s := rfl

/-- Evaluation of `(typeIVParamArray ...).thetaStar 0`. -/
@[simp, grind =]
theorem typeIVParamArray_thetaStar_zero (δ h s δstar hstar sstar r : F) :
    (typeIVParamArray δ h s δstar hstar sstar r).thetaStar 0 = δstar := rfl

/-- Evaluation of `(typeIVParamArray ...).thetaStar 1`. -/
@[simp, grind =]
theorem typeIVParamArray_thetaStar_one (δ h s δstar hstar sstar r : F) :
    (typeIVParamArray δ h s δstar hstar sstar r).thetaStar 1 = δstar + hstar * (sstar + 1) := rfl

/-- Evaluation of `(typeIVParamArray ...).thetaStar 2`. -/
@[simp, grind =]
theorem typeIVParamArray_thetaStar_two (δ h s δstar hstar sstar r : F) :
    (typeIVParamArray δ h s δstar hstar sstar r).thetaStar 2 = δstar + hstar := rfl

/-- Evaluation of `(typeIVParamArray ...).thetaStar 3`. -/
@[simp, grind =]
theorem typeIVParamArray_thetaStar_three (δ h s δstar hstar sstar r : F) :
    (typeIVParamArray δ h s δstar hstar sstar r).thetaStar 3 = δstar + hstar * sstar := rfl

/-- Evaluation of `(typeIVParamArray ...).varphi 0`. -/
@[simp, grind =]
theorem typeIVParamArray_varphi_zero (δ h s δstar hstar sstar r : F) :
    (typeIVParamArray δ h s δstar hstar sstar r).varphi 0 = h * hstar * r := rfl

/-- Evaluation of `(typeIVParamArray ...).varphi 1`. -/
@[simp, grind =]
theorem typeIVParamArray_varphi_one (δ h s δstar hstar sstar r : F) :
    (typeIVParamArray δ h s δstar hstar sstar r).varphi 1 = h * hstar := rfl

/-- Evaluation of `(typeIVParamArray ...).varphi 2`. -/
@[simp, grind =]
theorem typeIVParamArray_varphi_two (δ h s δstar hstar sstar r : F) :
    (typeIVParamArray δ h s δstar hstar sstar r).varphi 2 = h * hstar * (r + s + sstar) := rfl

/-- Evaluation of `(typeIVParamArray ...).phi 0`. -/
@[simp, grind =]
theorem typeIVParamArray_phi_zero (δ h s δstar hstar sstar r : F) :
    (typeIVParamArray δ h s δstar hstar sstar r).phi 0 = h * hstar * (r + s + s * sstar) := rfl

/-- Evaluation of `(typeIVParamArray ...).phi 1`. -/
@[simp, grind =]
theorem typeIVParamArray_phi_one (δ h s δstar hstar sstar r : F) :
    (typeIVParamArray δ h s δstar hstar sstar r).phi 1 = h * hstar := rfl

/-- Evaluation of `(typeIVParamArray ...).phi 2`. -/
@[simp, grind =]
theorem typeIVParamArray_phi_two (δ h s δstar hstar sstar r : F) :
    (typeIVParamArray δ h s δstar hstar sstar r).phi 2 = h * hstar * (r + sstar + s * sstar) :=
  rfl

private lemma injective_typeIV_seq_iff (hc : ringChar F = 2) (δ h s : F) :
    Function.Injective (![δ, δ + h * (s + 1), δ + h, δ + h * s] : Fin 4 → F) ↔
      h ≠ 0 ∧ s ≠ 0 ∧ s + 1 ≠ 0 := by
  have h2 : (2 : F) = 0 := two_eq_zero_of_ringChar_eq_two hc
  let θ : Fin 4 → F := ![δ, δ + h * (s + 1), δ + h, δ + h * s]
  constructor
  · intro hinj
    have hh : h ≠ 0 := fun hh0 ↦ by
      have h02 : θ 0 = θ 2 := by simp [θ, hh0]
      exact absurd (hinj h02) (by decide)
    have hs : s ≠ 0 := fun hs0 ↦ by
      have h03 : θ 0 = θ 3 := by simp [θ, hs0]
      exact absurd (hinj h03) (by decide)
    have hs1 : s + 1 ≠ 0 := fun hs10 ↦ by
      have h01 : θ 0 = θ 1 := by simp [θ, hs10]
      exact absurd (hinj h01) (by decide)
    exact ⟨hh, hs, hs1⟩
  · rintro ⟨hh, hs, hs1⟩ i j hij
    have hhs : h * s ≠ 0 := mul_ne_zero hh hs
    have hhs1 : h * (s + 1) ≠ 0 := mul_ne_zero hh hs1
    have hdiff : θ i - θ j = 0 := sub_eq_zero.mpr hij
    fin_cases i <;> fin_cases j
    · rfl
    · simp [θ, hh, hs1] at hdiff
    · simp [θ, hh] at hdiff
    · simp [θ, hh, hs] at hdiff
    · simp [θ, hh, hs1] at hdiff
    · rfl
    · exact absurd (show h * s = 0 by simp [θ] at hdiff; linear_combination hdiff) hhs
    · exact absurd (show h = 0 by simp [θ] at hdiff; linear_combination hdiff) hh
    · exact absurd (show h = 0 by simp [θ] at hdiff; linear_combination hdiff) hh
    · exact absurd (show h * s = 0 by simp [θ] at hdiff; linear_combination -hdiff) hhs
    · rfl
    · exact absurd (show h * (s + 1) = 0 by
        simp [θ] at hdiff; linear_combination hdiff + h * s * h2) hhs1
    · simp [θ, hh, hs] at hdiff
    · exact absurd (show h = 0 by simp [θ] at hdiff; linear_combination -hdiff) hh
    · exact absurd (show h * (s + 1) = 0 by
        simp [θ] at hdiff; linear_combination -hdiff + h * s * h2) hhs1
    · rfl

/-- Over a field of characteristic $2$, injectivity of $\theta, \theta^*$ and nonvanishing of
$\varphi, \phi$ for `typeIVParamArray δ h s δstar hstar sstar r` hold if and only if the ten
scalar nonvanishing conditions hold. -/
theorem typeIVParamArray_cond_iff (hc : ringChar F = 2) (δ h s δstar hstar sstar r : F) :
    ((Function.Injective (typeIVParamArray δ h s δstar hstar sstar r).theta ∧
        Function.Injective (typeIVParamArray δ h s δstar hstar sstar r).thetaStar) ∧
      (∀ k : Fin 3, (typeIVParamArray δ h s δstar hstar sstar r).varphi k ≠ 0) ∧
      (∀ k : Fin 3, (typeIVParamArray δ h s δstar hstar sstar r).phi k ≠ 0)) ↔
      h ≠ 0 ∧ s ≠ 0 ∧ s + 1 ≠ 0 ∧ hstar ≠ 0 ∧ sstar ≠ 0 ∧ sstar + 1 ≠ 0 ∧
        r ≠ 0 ∧ r + s + sstar ≠ 0 ∧ r + s + s * sstar ≠ 0 ∧ r + sstar + s * sstar ≠ 0 := by
  let P := typeIVParamArray δ h s δstar hstar sstar r
  have hθ : Function.Injective P.theta ↔ h ≠ 0 ∧ s ≠ 0 ∧ s + 1 ≠ 0 :=
    injective_typeIV_seq_iff hc δ h s
  have hθs : Function.Injective P.thetaStar ↔ hstar ≠ 0 ∧ sstar ≠ 0 ∧ sstar + 1 ≠ 0 :=
    injective_typeIV_seq_iff hc δstar hstar sstar
  constructor
  · rintro ⟨⟨hinj, hinjs⟩, hφ, hϕ⟩
    rcases hθ.mp hinj with ⟨hh, hs, hs1⟩
    rcases hθs.mp hinjs with ⟨hhs, hss, hss1⟩
    exact ⟨hh, hs, hs1, hhs, hss, hss1,
      right_ne_zero_of_mul (hφ 0), right_ne_zero_of_mul (hφ 2),
      right_ne_zero_of_mul (hϕ 0), right_ne_zero_of_mul (hϕ 2)⟩
  · rintro ⟨hh, hs, hs1, hhs, hss, hss1, hr, hr1, hr2, hr3⟩
    have hhh : h * hstar ≠ 0 := mul_ne_zero hh hhs
    refine ⟨⟨hθ.mpr ⟨hh, hs, hs1⟩, hθs.mpr ⟨hhs, hss, hss1⟩⟩, fun k ↦ ?_, fun k ↦ ?_⟩
    · fin_cases k
      · exact mul_ne_zero hhh hr
      · exact hhh
      · exact mul_ne_zero hhh hr1
    · fin_cases k
      · exact mul_ne_zero hhh hr2
      · exact hhh
      · exact mul_ne_zero hhh hr3

private lemma typeIVParamArray_symSum_two (δ h s δstar hstar sstar r : F) :
    (typeIVParamArray δ h s δstar hstar sstar r).symSum 2 = 0 := by
  let P := typeIVParamArray δ h s δstar hstar sstar r
  rw [ParamArray.symSum_def]
  have hfilt : (univ.filter fun l : Fin 4 ↦ (l : ℕ) < 2) = ({0, 1} : Finset (Fin 4)) := by decide
  rw [hfilt, Finset.sum_pair (by decide), ← add_div]
  have hnum : P.theta 0 - P.theta (Fin.rev 0) + (P.theta 1 - P.theta (Fin.rev 1)) = 0 := by
    change P.theta 0 - P.theta 3 + (P.theta 1 - P.theta 2) = 0
    simp only [P, typeIVParamArray_theta_zero, typeIVParamArray_theta_one,
      typeIVParamArray_theta_two, typeIVParamArray_theta_three]
    ring
  rw [hnum, zero_div]

private lemma typeIVParamArray_iii_and_iv {δ h s δstar hstar sstar r : F}
    (h03 : (typeIVParamArray δ h s δstar hstar sstar r).theta 0 ≠
      (typeIVParamArray δ h s δstar hstar sstar r).theta (Fin.last 3)) :
    let P := typeIVParamArray δ h s δstar hstar sstar r
    (∀ k : Fin 3, P.varphi k = P.phi 0 * P.symSum ((k : ℕ) + 1) +
        (P.thetaStar k.succ - P.thetaStar 0) * (P.theta k.castSucc - P.theta (Fin.last 3))) ∧
      (∀ k : Fin 3, P.phi k = P.varphi 0 * P.symSum ((k : ℕ) + 1) +
        (P.thetaStar k.succ - P.thetaStar 0) * (P.theta (Fin.rev k.castSucc) - P.theta 0)) := by
  let P := typeIVParamArray δ h s δstar hstar sstar r
  have hS1 : P.symSum 1 = 1 := P.symSum_one h03
  have hS2 : P.symSum 2 = 0 := typeIVParamArray_symSum_two δ h s δstar hstar sstar r
  have hS3 : P.symSum 3 = 1 := P.symSum_d_eq_one (by decide) h03
  change (∀ k : Fin 3, P.varphi k = P.phi 0 * P.symSum ((k : ℕ) + 1) +
      (P.thetaStar k.succ - P.thetaStar 0) * (P.theta k.castSucc - P.theta 3)) ∧
    (∀ k : Fin 3, P.phi k = P.varphi 0 * P.symSum ((k : ℕ) + 1) +
      (P.thetaStar k.succ - P.thetaStar 0) * (P.theta (Fin.rev k.castSucc) - P.theta 0))
  refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
  · fin_cases k
    · change P.varphi 0 = P.phi 0 * P.symSum 1 + (P.thetaStar 1 - P.thetaStar 0) *
        (P.theta 0 - P.theta 3)
      rw [hS1]; simp only [P, typeIVParamArray_varphi_zero, typeIVParamArray_phi_zero,
        typeIVParamArray_thetaStar_one, typeIVParamArray_thetaStar_zero,
        typeIVParamArray_theta_zero, typeIVParamArray_theta_three]; ring
    · change P.varphi 1 = P.phi 0 * P.symSum 2 + (P.thetaStar 2 - P.thetaStar 0) *
        (P.theta 1 - P.theta 3)
      rw [hS2]; simp only [P, typeIVParamArray_varphi_one, typeIVParamArray_phi_zero,
        typeIVParamArray_thetaStar_two, typeIVParamArray_thetaStar_zero,
        typeIVParamArray_theta_one, typeIVParamArray_theta_three]; ring
    · change P.varphi 2 = P.phi 0 * P.symSum 3 + (P.thetaStar 3 - P.thetaStar 0) *
        (P.theta 2 - P.theta 3)
      rw [hS3]; simp only [P, typeIVParamArray_varphi_two, typeIVParamArray_phi_zero,
        typeIVParamArray_thetaStar_three, typeIVParamArray_thetaStar_zero,
        typeIVParamArray_theta_two, typeIVParamArray_theta_three]; ring
  · fin_cases k
    · change P.phi 0 = P.varphi 0 * P.symSum 1 + (P.thetaStar 1 - P.thetaStar 0) *
        (P.theta 3 - P.theta 0)
      rw [hS1]; simp only [P, typeIVParamArray_phi_zero, typeIVParamArray_varphi_zero,
        typeIVParamArray_thetaStar_one, typeIVParamArray_thetaStar_zero,
        typeIVParamArray_theta_three, typeIVParamArray_theta_zero]; ring
    · change P.phi 1 = P.varphi 0 * P.symSum 2 + (P.thetaStar 2 - P.thetaStar 0) *
        (P.theta 2 - P.theta 0)
      rw [hS2]; simp only [P, typeIVParamArray_phi_one, typeIVParamArray_varphi_zero,
        typeIVParamArray_thetaStar_two, typeIVParamArray_thetaStar_zero,
        typeIVParamArray_theta_two, typeIVParamArray_theta_zero]; ring
    · change P.phi 2 = P.varphi 0 * P.symSum 3 + (P.thetaStar 3 - P.thetaStar 0) *
        (P.theta 1 - P.theta 0)
      rw [hS3]; simp only [P, typeIVParamArray_phi_two, typeIVParamArray_varphi_zero,
        typeIVParamArray_thetaStar_three, typeIVParamArray_thetaStar_zero,
        typeIVParamArray_theta_one, typeIVParamArray_theta_zero]; ring

/-- In characteristic $2$, whenever `typeIVParamArray δ h s δstar hstar sstar r` satisfies
injectivity of $\theta, \theta^*$ and nonvanishing of $\varphi, \phi$, it is an admissible
parameter array of type $\mathrm{IV}$ with fundamental constant $\beta = 2$. -/
theorem isAdmissible_and_typeIV_of_ineq (hc : ringChar F = 2)
    {δ h s δstar hstar sstar r : F}
    (hineq : (Function.Injective (typeIVParamArray δ h s δstar hstar sstar r).theta ∧
        Function.Injective (typeIVParamArray δ h s δstar hstar sstar r).thetaStar) ∧
      (∀ k : Fin 3, (typeIVParamArray δ h s δstar hstar sstar r).varphi k ≠ 0) ∧
      (∀ k : Fin 3, (typeIVParamArray δ h s δstar hstar sstar r).phi k ≠ 0)) :
    (typeIVParamArray δ h s δstar hstar sstar r).IsAdmissible ∧
      HasParamArrayType (typeIVParamArray δ h s δstar hstar sstar r) .typeIV ∧
      (typeIVParamArray δ h s δstar hstar sstar r).fundConst (le_refl 3) = 2 := by
  let P := typeIVParamArray δ h s δstar hstar sstar r
  have h2 : (2 : F) = 0 := two_eq_zero_of_ringChar_eq_two hc
  rcases (typeIVParamArray_cond_iff hc δ h s δstar hstar sstar r).mp hineq with
    ⟨hh, hs, _, hhs, hss, _, _, _, _, _⟩
  have h03 : P.theta 0 ≠ P.theta (Fin.last 3) := hineq.1.1.ne (by decide)
  rcases typeIVParamArray_iii_and_iv h03 with ⟨hiii, hiv⟩
  have hrat : (P.theta 0 - P.theta 3) / (P.theta 1 - P.theta 2) = -1 := by
    have h12 : P.theta 1 - P.theta 2 = h * s := by
      simp only [P, typeIVParamArray_theta_one, typeIVParamArray_theta_two]; ring
    have h03' : P.theta 0 - P.theta 3 = -(h * s) := by
      simp only [P, typeIVParamArray_theta_zero, typeIVParamArray_theta_three]; ring
    rw [h03', h12, neg_div, div_self (mul_ne_zero hh hs)]
  have hrats : (P.thetaStar 0 - P.thetaStar 3) / (P.thetaStar 1 - P.thetaStar 2) = -1 := by
    have h12 : P.thetaStar 1 - P.thetaStar 2 = hstar * sstar := by
      simp only [P, typeIVParamArray_thetaStar_one, typeIVParamArray_thetaStar_two]; ring
    have h03' : P.thetaStar 0 - P.thetaStar 3 = -(hstar * sstar) := by
      simp only [P, typeIVParamArray_thetaStar_zero, typeIVParamArray_thetaStar_three]; ring
    rw [h03', h12, neg_div, div_self (mul_ne_zero hhs hss)]
  have hAdm : P.IsAdmissible := by
    rw [isAdmissible_paramArray_iff]
    refine ⟨hineq.1, hineq.2, fun _ k ↦ hiii k, fun _ k ↦ hiv k, ?_, ?_⟩
    · intro i hi
      obtain rfl : i = 0 := by omega
      exact hrat.trans hrats.symm
    · intro i j hi hj
      obtain rfl : i = 0 := by omega
      obtain rfl : j = 0 := by omega
      rfl
  have hβ : P.fundConst (le_refl 3) = 2 := by
    rw [ParamArray.fundConst_def]
    change (P.theta 0 - P.theta 3) / (P.theta 1 - P.theta 2) - 1 = 2
    rw [hrat]
    linear_combination -2 * h2
  exact ⟨hAdm, ⟨le_refl 3, hβ, hc⟩, hβ⟩

/-- In characteristic $2$, whenever the ten scalar inequalities hold,
`typeIVParamArray δ h s δstar hstar sstar r` is admissible, has type $\mathrm{IV}$, and has
fundamental constant $\beta = 2$. -/
theorem isAdmissible_and_typeIV_of_cond (hc : ringChar F = 2)
    {δ h s δstar hstar sstar r : F}
    (hh : h ≠ 0) (hs : s ≠ 0) (hs1 : s + 1 ≠ 0)
    (hhs : hstar ≠ 0) (hss : sstar ≠ 0) (hss1 : sstar + 1 ≠ 0)
    (hr : r ≠ 0) (hr1 : r + s + sstar ≠ 0) (hr2 : r + s + s * sstar ≠ 0)
    (hr3 : r + sstar + s * sstar ≠ 0) :
    (typeIVParamArray δ h s δstar hstar sstar r).IsAdmissible ∧
      HasParamArrayType (typeIVParamArray δ h s δstar hstar sstar r) .typeIV ∧
      (typeIVParamArray δ h s δstar hstar sstar r).fundConst (le_refl 3) = 2 :=
  isAdmissible_and_typeIV_of_ineq hc <|
    (typeIVParamArray_cond_iff hc δ h s δstar hstar sstar r).mpr
      ⟨hh, hs, hs1, hhs, hss, hss1, hr, hr1, hr2, hr3⟩

/-- In characteristic $2$, `typeIVParamArray δ h s δstar hstar sstar r` is admissible if and only
if the ten scalar nonvanishing conditions hold. -/
theorem isAdmissible_typeIVParamArray_iff (hc : ringChar F = 2)
    (δ h s δstar hstar sstar r : F) :
    (typeIVParamArray δ h s δstar hstar sstar r).IsAdmissible ↔
      h ≠ 0 ∧ s ≠ 0 ∧ s + 1 ≠ 0 ∧ hstar ≠ 0 ∧ sstar ≠ 0 ∧ sstar + 1 ≠ 0 ∧
        r ≠ 0 ∧ r + s + sstar ≠ 0 ∧ r + s + s * sstar ≠ 0 ∧ r + sstar + s * sstar ≠ 0 := by
  refine ⟨fun hP ↦ (typeIVParamArray_cond_iff hc δ h s δstar hstar sstar r).mp ⟨hP.1, hP.2.1⟩,
    fun ⟨hh, hs, hs1, hhs, hss, hss1, hr, hr1, hr2, hr3⟩ ↦
      (isAdmissible_and_typeIV_of_cond hc hh hs hs1 hhs hss hss1 hr hr1 hr2 hr3).1⟩

private lemma typeIVParamArray_inj
    {δ h s δstar hstar sstar r δ' h' s' δstar' hstar' sstar' r' : F}
    (hh : h ≠ 0) (hhs : hstar ≠ 0)
    (heq : typeIVParamArray δ h s δstar hstar sstar r =
      typeIVParamArray δ' h' s' δstar' hstar' sstar' r') :
    δ = δ' ∧ h = h' ∧ s = s' ∧ δstar = δstar' ∧ hstar = hstar' ∧ sstar = sstar' ∧ r = r' := by
  have hθ0 : δ = δ' := congr_fun (congrArg ParamArray.theta heq) 0
  subst hθ0
  have hθ2 : δ + h = δ + h' := congr_fun (congrArg ParamArray.theta heq) 2
  have hh_eq : h = h' := add_left_cancel hθ2
  subst hh_eq
  have hθ3 : δ + h * s = δ + h * s' := congr_fun (congrArg ParamArray.theta heq) 3
  have hs_eq : s = s' := mul_left_cancel₀ hh (add_left_cancel hθ3)
  subst hs_eq
  have hθs0 : δstar = δstar' := congr_fun (congrArg ParamArray.thetaStar heq) 0
  subst hθs0
  have hθs2 : δstar + hstar = δstar + hstar' := congr_fun (congrArg ParamArray.thetaStar heq) 2
  have hhs_eq : hstar = hstar' := add_left_cancel hθs2
  subst hhs_eq
  have hθs3 : δstar + hstar * sstar = δstar + hstar * sstar' :=
    congr_fun (congrArg ParamArray.thetaStar heq) 3
  have hss_eq : sstar = sstar' := mul_left_cancel₀ hhs (add_left_cancel hθs3)
  subst hss_eq
  have hφ0 : h * hstar * r = h * hstar * r' := congr_fun (congrArg ParamArray.varphi heq) 0
  have hr_eq : r = r' := mul_left_cancel₀ (mul_ne_zero hh hhs) hφ0
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hr_eq⟩

/-- Every admissible type-$\mathrm{IV}$ parameter array of diameter $3$ over $F$ is represented by
a unique 7-tuple $(\delta, h, s, \delta^*, h^*, s^*, r) \in F^7$ via `typeIVParamArray`. -/
theorem existsUnique_typeIVParamArray {P : ParamArray F 3} (hP : P.IsAdmissible)
    (hT : HasParamArrayType P .typeIV) :
    ∃! u : F × F × F × F × F × F × F,
      P =
        typeIVParamArray u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2.1 u.2.2.2.2.2.2 := by
  rcases hT with ⟨_, hβ, hc⟩
  have h2 : (2 : F) = 0 := two_eq_zero_of_ringChar_eq_two hc
  let δ : F := P.theta 0
  let h : F := P.theta 2 - P.theta 0
  have hh : h ≠ 0 := sub_ne_zero.mpr (hP.1.1.ne (by decide))
  let s : F := (P.theta 3 - P.theta 0) / h
  let δstar : F := P.thetaStar 0
  let hstar : F := P.thetaStar 2 - P.thetaStar 0
  have hhs : hstar ≠ 0 := sub_ne_zero.mpr (hP.1.2.ne (by decide))
  let sstar : F := (P.thetaStar 3 - P.thetaStar 0) / hstar
  let r : F := P.varphi 0 / (h * hstar)
  let Q := typeIVParamArray δ h s δstar hstar sstar r
  have hθ2 : P.theta 2 = δ + h := by dsimp only [δ, h]; ring
  have hθ3 : P.theta 3 = δ + h * s := by
    have hm : h * s = P.theta 3 - P.theta 0 := mul_div_cancel₀ _ hh
    dsimp only [δ]; linear_combination -hm
  have hθ1 : P.theta 1 = δ + h * (s + 1) := by
    have hrat := hP.theta_ratio_eq_fundConst_add_one (le_refl 3) 0 (le_refl 3)
    change (P.theta 0 - P.theta 3) / (P.theta 1 - P.theta 2) = P.fundConst (le_refl 3) + 1 at hrat
    rw [hβ] at hrat
    have h12_ne : P.theta 1 - P.theta 2 ≠ 0 := sub_ne_zero.mpr (hP.1.1.ne (by decide))
    have hmul : P.theta 0 - P.theta 3 = (2 + 1) * (P.theta 1 - P.theta 2) :=
      (div_eq_iff h12_ne).mp hrat
    change P.theta 1 = P.theta 0 + h * (s + 1)
    rw [hθ2, hθ3] at hmul
    change P.theta 1 = δ + h * (s + 1)
    linear_combination -hmul - (P.theta 1 - δ - h + h * s) * h2
  have hθ_eq : P.theta = Q.theta := by
    ext i; fin_cases i
    · rfl
    · exact hθ1
    · exact hθ2
    · exact hθ3
  have hθs2 : P.thetaStar 2 = δstar + hstar := by dsimp only [δstar, hstar]; ring
  have hθs3 : P.thetaStar 3 = δstar + hstar * sstar := by
    have hm : hstar * sstar = P.thetaStar 3 - P.thetaStar 0 := mul_div_cancel₀ _ hhs
    dsimp only [δstar]; linear_combination -hm
  have hθs1 : P.thetaStar 1 = δstar + hstar * (sstar + 1) := by
    have hrat := hP.thetaStar_ratio_eq_fundConst_add_one (le_refl 3) 0 (le_refl 3)
    change (P.thetaStar 0 - P.thetaStar 3) / (P.thetaStar 1 - P.thetaStar 2) =
      P.fundConst (le_refl 3) + 1 at hrat
    rw [hβ] at hrat
    have h12_ne : P.thetaStar 1 - P.thetaStar 2 ≠ 0 := sub_ne_zero.mpr (hP.1.2.ne (by decide))
    have hmul : P.thetaStar 0 - P.thetaStar 3 = (2 + 1) * (P.thetaStar 1 - P.thetaStar 2) :=
      (div_eq_iff h12_ne).mp hrat
    rw [hθs2, hθs3] at hmul
    change P.thetaStar 1 = δstar + hstar * (sstar + 1)
    linear_combination -hmul - (P.thetaStar 1 - δstar - hstar + hstar * sstar) * h2
  have hθs_eq : P.thetaStar = Q.thetaStar := by
    ext i; fin_cases i
    · rfl
    · exact hθs1
    · exact hθs2
    · exact hθs3
  have hφ0_eq : P.varphi 0 = Q.varphi 0 := by
    change P.varphi 0 = h * hstar * (P.varphi 0 / (h * hstar))
    exact (mul_div_cancel₀ _ (mul_ne_zero hh hhs)).symm
  have hQ03 : Q.theta 0 ≠ Q.theta (Fin.last 3) := by
    rw [← hθ_eq]; exact hP.1.1.ne (by decide)
  rcases typeIVParamArray_iii_and_iv hQ03 with ⟨hQ_iii, hQ_iv⟩
  have hPQ : P = Q := ParamArray.eq_of_varphi_zero_eq (by decide)
    (hP.2.2.1 (by decide)) (hP.2.2.2.1 (by decide)) hQ_iii hQ_iv hθ_eq hθs_eq hφ0_eq
  refine ⟨(δ, h, s, δstar, hstar, sstar, r), hPQ, ?_⟩
  rintro ⟨δ', h', s', δstar', hstar', sstar', r'⟩ hPQ'
  rcases typeIVParamArray_inj hh hhs (hPQ.symm.trans hPQ') with
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rfl

/-- Diameter-polymorphic classification of admissible type-$\mathrm{IV}$ parameter arrays: any
such parameter array has diameter $d = 3$ and a unique representing 7-tuple in `typeIVParamArray`.
-/
theorem existsUnique_typeIVParamArray_of_typeIV {d : ℕ} {P : ParamArray F d}
    (hP : P.IsAdmissible) (hT : HasParamArrayType P .typeIV) :
    ∃ hd : d = 3, ∃! u : F × F × F × F × F × F × F,
      hd ▸ P =
        typeIVParamArray u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2.1 u.2.2.2.2.2.2 := by
  obtain rfl : d = 3 := diameter_eq_three_of_typeIV hP hT
  exact ⟨rfl, existsUnique_typeIVParamArray hP hT⟩

end TypeIVParamArray

section BasicSequence

variable {F V V' : Type*} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup V'] [Module F V']

/-- Predicate stating that $(\delta, h, s, \delta^*, h^*, s^*, r)$ is the basic sequence of an
admissible type-$\mathrm{IV}$ parameter array $P$ over a field $F$ of characteristic $2$. -/
def IsTypeIVBasicSeq (P : ParamArray F 3) (δ h s δstar hstar sstar r : F) : Prop :=
  ringChar F = 2 ∧ P.IsAdmissible ∧ P = typeIVParamArray δ h s δstar hstar sstar r

/-- Definitional expansion of `IsTypeIVBasicSeq`. -/
theorem isTypeIVBasicSeq_def (P : ParamArray F 3) (δ h s δstar hstar sstar r : F) :
    IsTypeIVBasicSeq P δ h s δstar hstar sstar r ↔
      ringChar F = 2 ∧ P.IsAdmissible ∧ P = typeIVParamArray δ h s δstar hstar sstar r :=
  Iff.rfl

/-- Characteristic-$2$ projection from `IsTypeIVBasicSeq`. -/
theorem IsTypeIVBasicSeq.ringChar_eq_two {P : ParamArray F 3} {δ h s δstar hstar sstar r : F}
    (hB : IsTypeIVBasicSeq P δ h s δstar hstar sstar r) : ringChar F = 2 := hB.1

/-- `CharP F 2` witness extracted from `IsTypeIVBasicSeq`. -/
theorem IsTypeIVBasicSeq.charP_two {P : ParamArray F 3} {δ h s δstar hstar sstar r : F}
    (hB : IsTypeIVBasicSeq P δ h s δstar hstar sstar r) : CharP F 2 :=
  hB.1 ▸ ringChar.charP F

/-- `(2 : F) = 0` extracted from `IsTypeIVBasicSeq`. -/
theorem IsTypeIVBasicSeq.two_eq_zero {P : ParamArray F 3} {δ h s δstar hstar sstar r : F}
    (hB : IsTypeIVBasicSeq P δ h s δstar hstar sstar r) : (2 : F) = 0 :=
  two_eq_zero_of_ringChar_eq_two hB.1

/-- Admissibility projection from `IsTypeIVBasicSeq`. -/
theorem IsTypeIVBasicSeq.isAdmissible {P : ParamArray F 3} {δ h s δstar hstar sstar r : F}
    (hB : IsTypeIVBasicSeq P δ h s δstar hstar sstar r) : P.IsAdmissible := hB.2.1

/-- Parameter-array equation `P = typeIVParamArray ...` from `IsTypeIVBasicSeq`. -/
theorem IsTypeIVBasicSeq.paramArray_eq {P : ParamArray F 3} {δ h s δstar hstar sstar r : F}
    (hB : IsTypeIVBasicSeq P δ h s δstar hstar sstar r) :
    P = typeIVParamArray δ h s δstar hstar sstar r := hB.2.2

/-- Every parameter array with a type-$\mathrm{IV}$ basic sequence has type $\mathrm{IV}$. -/
theorem IsTypeIVBasicSeq.hasParamArrayType {P : ParamArray F 3} {δ h s δstar hstar sstar r : F}
    (hB : IsTypeIVBasicSeq P δ h s δstar hstar sstar r) :
    HasParamArrayType P .typeIV := by
  have hQ : (typeIVParamArray δ h s δstar hstar sstar r).IsAdmissible :=
    hB.paramArray_eq ▸ hB.isAdmissible
  have ht := (isAdmissible_and_typeIV_of_ineq hB.ringChar_eq_two ⟨hQ.1, hQ.2.1⟩).2.1
  rwa [← hB.paramArray_eq] at ht

/-- Every parameter array with a type-$\mathrm{IV}$ basic sequence has fundamental constant
$\beta = 2$. -/
theorem IsTypeIVBasicSeq.fundConst_eq {P : ParamArray F 3} {δ h s δstar hstar sstar r : F}
    (hB : IsTypeIVBasicSeq P δ h s δstar hstar sstar r) :
    P.fundConst (le_refl 3) = 2 := by
  have hQ : (typeIVParamArray δ h s δstar hstar sstar r).IsAdmissible :=
    hB.paramArray_eq ▸ hB.isAdmissible
  have hβ := (isAdmissible_and_typeIV_of_ineq hB.ringChar_eq_two ⟨hQ.1, hQ.2.1⟩).2.2
  rwa [← hB.paramArray_eq] at hβ

/-- All ten scalar nonvanishing conditions hold for any `IsTypeIVBasicSeq`. -/
theorem IsTypeIVBasicSeq.cond {P : ParamArray F 3} {δ h s δstar hstar sstar r : F}
    (hB : IsTypeIVBasicSeq P δ h s δstar hstar sstar r) :
    h ≠ 0 ∧ s ≠ 0 ∧ s + 1 ≠ 0 ∧ hstar ≠ 0 ∧ sstar ≠ 0 ∧ sstar + 1 ≠ 0 ∧
      r ≠ 0 ∧ r + s + sstar ≠ 0 ∧ r + s + s * sstar ≠ 0 ∧ r + sstar + s * sstar ≠ 0 :=
  (isAdmissible_typeIVParamArray_iff hB.ringChar_eq_two δ h s δstar hstar sstar r).mp
    (hB.paramArray_eq ▸ hB.isAdmissible)

/-- Nonvanishing $h \neq 0$ for a type-$\mathrm{IV}$ basic sequence. -/
theorem IsTypeIVBasicSeq.h_ne_zero {P : ParamArray F 3} {δ h s δstar hstar sstar r : F}
    (hB : IsTypeIVBasicSeq P δ h s δstar hstar sstar r) : h ≠ 0 := hB.cond.1

/-- Nonvanishing $s \neq 0$ for a type-$\mathrm{IV}$ basic sequence. -/
theorem IsTypeIVBasicSeq.s_ne_zero {P : ParamArray F 3} {δ h s δstar hstar sstar r : F}
    (hB : IsTypeIVBasicSeq P δ h s δstar hstar sstar r) : s ≠ 0 := hB.cond.2.1

/-- Nonvanishing $s + 1 \neq 0$ for a type-$\mathrm{IV}$ basic sequence. -/
theorem IsTypeIVBasicSeq.s_add_one_ne_zero {P : ParamArray F 3} {δ h s δstar hstar sstar r : F}
    (hB : IsTypeIVBasicSeq P δ h s δstar hstar sstar r) : s + 1 ≠ 0 := hB.cond.2.2.1

/-- Nonvanishing $h^* \neq 0$ for a type-$\mathrm{IV}$ basic sequence. -/
theorem IsTypeIVBasicSeq.hstar_ne_zero {P : ParamArray F 3} {δ h s δstar hstar sstar r : F}
    (hB : IsTypeIVBasicSeq P δ h s δstar hstar sstar r) : hstar ≠ 0 := hB.cond.2.2.2.1

/-- Nonvanishing $s^* \neq 0$ for a type-$\mathrm{IV}$ basic sequence. -/
theorem IsTypeIVBasicSeq.sstar_ne_zero {P : ParamArray F 3} {δ h s δstar hstar sstar r : F}
    (hB : IsTypeIVBasicSeq P δ h s δstar hstar sstar r) : sstar ≠ 0 := hB.cond.2.2.2.2.1

/-- Nonvanishing $s^* + 1 \neq 0$ for a type-$\mathrm{IV}$ basic sequence. -/
theorem IsTypeIVBasicSeq.sstar_add_one_ne_zero {P : ParamArray F 3}
    {δ h s δstar hstar sstar r : F}
    (hB : IsTypeIVBasicSeq P δ h s δstar hstar sstar r) : sstar + 1 ≠ 0 := hB.cond.2.2.2.2.2.1

/-- Nonvanishing $r \neq 0$ for a type-$\mathrm{IV}$ basic sequence. -/
theorem IsTypeIVBasicSeq.r_ne_zero {P : ParamArray F 3} {δ h s δstar hstar sstar r : F}
    (hB : IsTypeIVBasicSeq P δ h s δstar hstar sstar r) : r ≠ 0 := hB.cond.2.2.2.2.2.2.1

/-- Nonvanishing $r + s + s^* \neq 0$ for a type-$\mathrm{IV}$ basic sequence. -/
theorem IsTypeIVBasicSeq.r_add_s_add_sstar_ne_zero {P : ParamArray F 3}
    {δ h s δstar hstar sstar r : F}
    (hB : IsTypeIVBasicSeq P δ h s δstar hstar sstar r) : r + s + sstar ≠ 0 :=
  hB.cond.2.2.2.2.2.2.2.1

/-- Nonvanishing $r + s + s s^* \neq 0$ for a type-$\mathrm{IV}$ basic sequence. -/
theorem IsTypeIVBasicSeq.r_add_s_add_mul_ne_zero {P : ParamArray F 3}
    {δ h s δstar hstar sstar r : F}
    (hB : IsTypeIVBasicSeq P δ h s δstar hstar sstar r) : r + s + s * sstar ≠ 0 :=
  hB.cond.2.2.2.2.2.2.2.2.1

/-- Nonvanishing $r + s^* + s s^* \neq 0$ for a type-$\mathrm{IV}$ basic sequence. -/
theorem IsTypeIVBasicSeq.r_add_sstar_add_mul_ne_zero {P : ParamArray F 3}
    {δ h s δstar hstar sstar r : F}
    (hB : IsTypeIVBasicSeq P δ h s δstar hstar sstar r) : r + sstar + s * sstar ≠ 0 :=
  hB.cond.2.2.2.2.2.2.2.2.2

/-- In characteristic $2$, `typeIVParamArray δ h s δstar hstar sstar r` has basic sequence
$(\delta, h, s, \delta^*, h^*, s^*, r)$ if and only if the ten scalar inequalities hold. -/
theorem isTypeIVBasicSeq_typeIVParamArray_iff (hc : ringChar F = 2)
    (δ h s δstar hstar sstar r : F) :
    IsTypeIVBasicSeq (typeIVParamArray δ h s δstar hstar sstar r) δ h s δstar hstar sstar r ↔
      h ≠ 0 ∧ s ≠ 0 ∧ s + 1 ≠ 0 ∧ hstar ≠ 0 ∧ sstar ≠ 0 ∧ sstar + 1 ≠ 0 ∧
        r ≠ 0 ∧ r + s + sstar ≠ 0 ∧ r + s + s * sstar ≠ 0 ∧ r + sstar + s * sstar ≠ 0 :=
  ⟨IsTypeIVBasicSeq.cond, fun hcond ↦
    ⟨hc, (isAdmissible_typeIVParamArray_iff hc δ h s δstar hstar sstar r).mpr hcond, rfl⟩⟩

/-- Uniqueness of the basic sequence of a type-$\mathrm{IV}$ parameter array. -/
theorem IsTypeIVBasicSeq.eq {P : ParamArray F 3}
    {δ h s δstar hstar sstar r δ' h' s' δstar' hstar' sstar' r' : F}
    (hB : IsTypeIVBasicSeq P δ h s δstar hstar sstar r)
    (hB' : IsTypeIVBasicSeq P δ' h' s' δstar' hstar' sstar' r') :
    δ = δ' ∧ h = h' ∧ s = s' ∧ δstar = δstar' ∧ hstar = hstar' ∧ sstar = sstar' ∧ r = r' :=
  typeIVParamArray_inj hB.h_ne_zero hB.hstar_ne_zero
    (hB.paramArray_eq.symm.trans hB'.paramArray_eq)

/-- Every admissible type-$\mathrm{IV}$ parameter array admits a basic sequence. -/
theorem exists_isTypeIVBasicSeq {P : ParamArray F 3} (hP : P.IsAdmissible)
    (hT : HasParamArrayType P .typeIV) :
    ∃ δ h s δstar hstar sstar r : F, IsTypeIVBasicSeq P δ h s δstar hstar sstar r := by
  have hc : ringChar F = 2 := by rcases hT with ⟨_, _, hc⟩; exact hc
  obtain ⟨⟨δ, h, s, δstar, hstar, sstar, r⟩, hPQ, -⟩ := existsUnique_typeIVParamArray hP hT
  exact ⟨δ, h, s, δstar, hstar, sstar, r, hc, hP, hPQ⟩

/-- Existence and uniqueness of the basic sequence of an admissible type-$\mathrm{IV}$ parameter
array. -/
theorem existsUnique_isTypeIVBasicSeq {P : ParamArray F 3} (hP : P.IsAdmissible)
    (hT : HasParamArrayType P .typeIV) :
    ∃! u : F × F × F × F × F × F × F,
      IsTypeIVBasicSeq P u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2.1 u.2.2.2.2.2.2 := by
  obtain ⟨δ, h, s, δstar, hstar, sstar, r, hB⟩ := exists_isTypeIVBasicSeq hP hT
  refine ⟨(δ, h, s, δstar, hstar, sstar, r), hB, ?_⟩
  rintro ⟨δ', h', s', δstar', hstar', sstar', r'⟩ hB'
  rcases hB.eq hB' with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rfl

/-- Two type-$\mathrm{IV}$ parameter arrays sharing $\theta^*$ share the dual basic variables
$(\delta^*, h^*, s^*)$. -/
theorem IsTypeIVBasicSeq.star_eq_of_thetaStar_eq {P P' : ParamArray F 3}
    {δ h s δstar hstar sstar r δ' h' s' δstar' hstar' sstar' r' : F}
    (hB : IsTypeIVBasicSeq P δ h s δstar hstar sstar r)
    (hB' : IsTypeIVBasicSeq P' δ' h' s' δstar' hstar' sstar' r')
    (hθs : P'.thetaStar = P.thetaStar) :
    δstar' = δstar ∧ hstar' = hstar ∧ sstar' = sstar := by
  rw [hB.paramArray_eq, hB'.paramArray_eq] at hθs
  have h0 : δstar' = δstar := congr_fun hθs 0
  subst h0
  have h2 : δstar' + hstar' = δstar' + hstar := congr_fun hθs 2
  have hh : hstar' = hstar := add_left_cancel h2
  subst hh
  have h3 : δstar' + hstar' * sstar' = δstar' + hstar' * sstar := congr_fun hθs 3
  exact ⟨rfl, rfl, mul_left_cancel₀ hB'.hstar_ne_zero (add_left_cancel h3)⟩

/-- If $P$ has basic sequence $(\delta, h, s, \delta^*, h^*, s^*, r)$ and $P'$ is an admissible
parameter array with $P'.\mathrm{thetaStar} = P.\mathrm{thetaStar}$, then $P'$ has a basic
sequence of the form $(\delta', h', s', \delta^*, h^*, s^*, r')$. -/
theorem IsTypeIVBasicSeq.exists_of_thetaStar_eq {P P' : ParamArray F 3}
    {δ h s δstar hstar sstar r : F}
    (hB : IsTypeIVBasicSeq P δ h s δstar hstar sstar r)
    (hP' : P'.IsAdmissible) (hθs : P'.thetaStar = P.thetaStar) :
    ∃ δ' h' s' r' : F, IsTypeIVBasicSeq P' δ' h' s' δstar hstar sstar r' := by
  have hT' : HasParamArrayType P' .typeIV :=
    (hasParamArrayType_iff_of_thetaStar_eq hB.isAdmissible hP' hθs .typeIV).mp
      hB.hasParamArrayType
  obtain ⟨δ', h', s', δstar', hstar', sstar', r', hB'⟩ := exists_isTypeIVBasicSeq hP' hT'
  rcases hB.star_eq_of_thetaStar_eq hB' hθs with ⟨rfl, rfl, rfl⟩
  exact ⟨δ', h', s', r', hB'⟩

/-- Predicate stating that $(\delta, h, s, \delta^*, h^*, s^*, r)$ is the basic sequence of a
type-$\mathrm{IV}$ Leonard system $\Phi$ of diameter $3$ over $F$. -/
def IsLeonardSysTypeIVBasicSeq (Φ : LeonardSys F V 3) (δ h s δstar hstar sstar r : F) : Prop :=
  IsTypeIVBasicSeq Φ.paramArray δ h s δstar hstar sstar r

/-- Definitional expansion of `IsLeonardSysTypeIVBasicSeq`. -/
theorem isLeonardSysTypeIVBasicSeq_def (Φ : LeonardSys F V 3)
    (δ h s δstar hstar sstar r : F) :
    IsLeonardSysTypeIVBasicSeq Φ δ h s δstar hstar sstar r ↔
      IsTypeIVBasicSeq Φ.paramArray δ h s δstar hstar sstar r :=
  Iff.rfl

/-- Parameter-array basic-sequence projection from `IsLeonardSysTypeIVBasicSeq`. -/
theorem IsLeonardSysTypeIVBasicSeq.isTypeIVBasicSeq {Φ : LeonardSys F V 3}
    {δ h s δstar hstar sstar r : F}
    (hB : IsLeonardSysTypeIVBasicSeq Φ δ h s δstar hstar sstar r) :
    IsTypeIVBasicSeq Φ.paramArray δ h s δstar hstar sstar r := hB

/-- Characteristic-$2$ projection from `IsLeonardSysTypeIVBasicSeq`. -/
theorem IsLeonardSysTypeIVBasicSeq.ringChar_eq_two {Φ : LeonardSys F V 3}
    {δ h s δstar hstar sstar r : F}
    (hB : IsLeonardSysTypeIVBasicSeq Φ δ h s δstar hstar sstar r) : ringChar F = 2 :=
  hB.isTypeIVBasicSeq.ringChar_eq_two

/-- `CharP F 2` witness extracted from `IsLeonardSysTypeIVBasicSeq`. -/
theorem IsLeonardSysTypeIVBasicSeq.charP_two {Φ : LeonardSys F V 3}
    {δ h s δstar hstar sstar r : F}
    (hB : IsLeonardSysTypeIVBasicSeq Φ δ h s δstar hstar sstar r) : CharP F 2 :=
  hB.isTypeIVBasicSeq.charP_two

/-- `(2 : F) = 0` extracted from `IsLeonardSysTypeIVBasicSeq`. -/
theorem IsLeonardSysTypeIVBasicSeq.two_eq_zero {Φ : LeonardSys F V 3}
    {δ h s δstar hstar sstar r : F}
    (hB : IsLeonardSysTypeIVBasicSeq Φ δ h s δstar hstar sstar r) : (2 : F) = 0 :=
  hB.isTypeIVBasicSeq.two_eq_zero

/-- Parameter-array formula `Φ.paramArray = typeIVParamArray ...` from
`IsLeonardSysTypeIVBasicSeq`. -/
theorem IsLeonardSysTypeIVBasicSeq.paramArray_eq {Φ : LeonardSys F V 3}
    {δ h s δstar hstar sstar r : F}
    (hB : IsLeonardSysTypeIVBasicSeq Φ δ h s δstar hstar sstar r) :
    Φ.paramArray = typeIVParamArray δ h s δstar hstar sstar r :=
  hB.isTypeIVBasicSeq.paramArray_eq

/-- Every Leonard system with a type-$\mathrm{IV}$ basic sequence satisfies
`HasLeonardSysType Φ .typeIV`. -/
theorem IsLeonardSysTypeIVBasicSeq.hasLeonardSysType {Φ : LeonardSys F V 3}
    {δ h s δstar hstar sstar r : F}
    (hB : IsLeonardSysTypeIVBasicSeq Φ δ h s δstar hstar sstar r) :
    HasLeonardSysType Φ .typeIV :=
  hB.isTypeIVBasicSeq.hasParamArrayType

/-- Fundamental constant $\beta = 2$ for a Leonard system with a type-$\mathrm{IV}$ basic
sequence. -/
theorem IsLeonardSysTypeIVBasicSeq.fundConst_eq {Φ : LeonardSys F V 3}
    {δ h s δstar hstar sstar r : F}
    (hB : IsLeonardSysTypeIVBasicSeq Φ δ h s δstar hstar sstar r) :
    Φ.fundConst (le_refl 3) = 2 := by
  rw [LeonardSys.fundConst_def]; exact hB.isTypeIVBasicSeq.fundConst_eq

/-- Evaluation of `Φ.theta` at $0, 1, 2, 3$ under `IsLeonardSysTypeIVBasicSeq`. -/
theorem IsLeonardSysTypeIVBasicSeq.theta_apply {Φ : LeonardSys F V 3}
    {δ h s δstar hstar sstar r : F}
    (hB : IsLeonardSysTypeIVBasicSeq Φ δ h s δstar hstar sstar r) :
    Φ.theta 0 = δ ∧ Φ.theta 1 = δ + h * (s + 1) ∧
      Φ.theta 2 = δ + h ∧ Φ.theta 3 = δ + h * s := by
  have hθ : Φ.theta = (typeIVParamArray δ h s δstar hstar sstar r).theta := by
    rw [← Φ.paramArray_theta, hB.paramArray_eq]
  rw [hθ]; exact ⟨rfl, rfl, rfl, rfl⟩

/-- Evaluation of `Φ.thetaStar` at $0, 1, 2, 3$ under `IsLeonardSysTypeIVBasicSeq`. -/
theorem IsLeonardSysTypeIVBasicSeq.thetaStar_apply {Φ : LeonardSys F V 3}
    {δ h s δstar hstar sstar r : F}
    (hB : IsLeonardSysTypeIVBasicSeq Φ δ h s δstar hstar sstar r) :
    Φ.thetaStar 0 = δstar ∧ Φ.thetaStar 1 = δstar + hstar * (sstar + 1) ∧
      Φ.thetaStar 2 = δstar + hstar ∧ Φ.thetaStar 3 = δstar + hstar * sstar := by
  have hθs : Φ.thetaStar = (typeIVParamArray δ h s δstar hstar sstar r).thetaStar := by
    rw [← Φ.paramArray_thetaStar, hB.paramArray_eq]
  rw [hθs]; exact ⟨rfl, rfl, rfl, rfl⟩

/-- Evaluation of `Φ.firstSplitSeq` at $0, 1, 2$ under `IsLeonardSysTypeIVBasicSeq`. -/
theorem IsLeonardSysTypeIVBasicSeq.firstSplitSeq_apply {Φ : LeonardSys F V 3}
    {δ h s δstar hstar sstar r : F}
    (hB : IsLeonardSysTypeIVBasicSeq Φ δ h s δstar hstar sstar r) :
    Φ.firstSplitSeq 0 = h * hstar * r ∧ Φ.firstSplitSeq 1 = h * hstar ∧
      Φ.firstSplitSeq 2 = h * hstar * (r + s + sstar) := by
  have hφ : Φ.firstSplitSeq = (typeIVParamArray δ h s δstar hstar sstar r).varphi := by
    rw [← Φ.paramArray_varphi, hB.paramArray_eq]
  rw [hφ]; exact ⟨rfl, rfl, rfl⟩

/-- Evaluation of `Φ.secondSplitSeq` at $0, 1, 2$ under `IsLeonardSysTypeIVBasicSeq`. -/
theorem IsLeonardSysTypeIVBasicSeq.secondSplitSeq_apply {Φ : LeonardSys F V 3}
    {δ h s δstar hstar sstar r : F}
    (hB : IsLeonardSysTypeIVBasicSeq Φ δ h s δstar hstar sstar r) :
    Φ.secondSplitSeq 0 = h * hstar * (r + s + s * sstar) ∧ Φ.secondSplitSeq 1 = h * hstar ∧
      Φ.secondSplitSeq 2 = h * hstar * (r + sstar + s * sstar) := by
  have hϕ : Φ.secondSplitSeq = (typeIVParamArray δ h s δstar hstar sstar r).phi := by
    rw [← Φ.paramArray_phi, hB.paramArray_eq]
  rw [hϕ]; exact ⟨rfl, rfl, rfl⟩

/-- All ten scalar nonvanishing conditions hold for any `IsLeonardSysTypeIVBasicSeq`. -/
theorem IsLeonardSysTypeIVBasicSeq.cond {Φ : LeonardSys F V 3} {δ h s δstar hstar sstar r : F}
    (hB : IsLeonardSysTypeIVBasicSeq Φ δ h s δstar hstar sstar r) :
    h ≠ 0 ∧ s ≠ 0 ∧ s + 1 ≠ 0 ∧ hstar ≠ 0 ∧ sstar ≠ 0 ∧ sstar + 1 ≠ 0 ∧
      r ≠ 0 ∧ r + s + sstar ≠ 0 ∧ r + s + s * sstar ≠ 0 ∧ r + sstar + s * sstar ≠ 0 :=
  hB.isTypeIVBasicSeq.cond

/-- Nonvanishing $h \neq 0$ for `IsLeonardSysTypeIVBasicSeq`. -/
theorem IsLeonardSysTypeIVBasicSeq.h_ne_zero {Φ : LeonardSys F V 3}
    {δ h s δstar hstar sstar r : F}
    (hB : IsLeonardSysTypeIVBasicSeq Φ δ h s δstar hstar sstar r) : h ≠ 0 :=
  hB.isTypeIVBasicSeq.h_ne_zero

/-- Nonvanishing $s \neq 0$ for `IsLeonardSysTypeIVBasicSeq`. -/
theorem IsLeonardSysTypeIVBasicSeq.s_ne_zero {Φ : LeonardSys F V 3}
    {δ h s δstar hstar sstar r : F}
    (hB : IsLeonardSysTypeIVBasicSeq Φ δ h s δstar hstar sstar r) : s ≠ 0 :=
  hB.isTypeIVBasicSeq.s_ne_zero

/-- Nonvanishing $s + 1 \neq 0$ for `IsLeonardSysTypeIVBasicSeq`. -/
theorem IsLeonardSysTypeIVBasicSeq.s_add_one_ne_zero {Φ : LeonardSys F V 3}
    {δ h s δstar hstar sstar r : F}
    (hB : IsLeonardSysTypeIVBasicSeq Φ δ h s δstar hstar sstar r) : s + 1 ≠ 0 :=
  hB.isTypeIVBasicSeq.s_add_one_ne_zero

/-- Nonvanishing $h^* \neq 0$ for `IsLeonardSysTypeIVBasicSeq`. -/
theorem IsLeonardSysTypeIVBasicSeq.hstar_ne_zero {Φ : LeonardSys F V 3}
    {δ h s δstar hstar sstar r : F}
    (hB : IsLeonardSysTypeIVBasicSeq Φ δ h s δstar hstar sstar r) : hstar ≠ 0 :=
  hB.isTypeIVBasicSeq.hstar_ne_zero

/-- Nonvanishing $s^* \neq 0$ for `IsLeonardSysTypeIVBasicSeq`. -/
theorem IsLeonardSysTypeIVBasicSeq.sstar_ne_zero {Φ : LeonardSys F V 3}
    {δ h s δstar hstar sstar r : F}
    (hB : IsLeonardSysTypeIVBasicSeq Φ δ h s δstar hstar sstar r) : sstar ≠ 0 :=
  hB.isTypeIVBasicSeq.sstar_ne_zero

/-- Nonvanishing $s^* + 1 \neq 0$ for `IsLeonardSysTypeIVBasicSeq`. -/
theorem IsLeonardSysTypeIVBasicSeq.sstar_add_one_ne_zero {Φ : LeonardSys F V 3}
    {δ h s δstar hstar sstar r : F}
    (hB : IsLeonardSysTypeIVBasicSeq Φ δ h s δstar hstar sstar r) : sstar + 1 ≠ 0 :=
  hB.isTypeIVBasicSeq.sstar_add_one_ne_zero

/-- Nonvanishing $r \neq 0$ for `IsLeonardSysTypeIVBasicSeq`. -/
theorem IsLeonardSysTypeIVBasicSeq.r_ne_zero {Φ : LeonardSys F V 3}
    {δ h s δstar hstar sstar r : F}
    (hB : IsLeonardSysTypeIVBasicSeq Φ δ h s δstar hstar sstar r) : r ≠ 0 :=
  hB.isTypeIVBasicSeq.r_ne_zero

/-- Nonvanishing $r + s + s^* \neq 0$ for `IsLeonardSysTypeIVBasicSeq`. -/
theorem IsLeonardSysTypeIVBasicSeq.r_add_s_add_sstar_ne_zero {Φ : LeonardSys F V 3}
    {δ h s δstar hstar sstar r : F}
    (hB : IsLeonardSysTypeIVBasicSeq Φ δ h s δstar hstar sstar r) : r + s + sstar ≠ 0 :=
  hB.isTypeIVBasicSeq.r_add_s_add_sstar_ne_zero

/-- Nonvanishing $r + s + s s^* \neq 0$ for `IsLeonardSysTypeIVBasicSeq`. -/
theorem IsLeonardSysTypeIVBasicSeq.r_add_s_add_mul_ne_zero {Φ : LeonardSys F V 3}
    {δ h s δstar hstar sstar r : F}
    (hB : IsLeonardSysTypeIVBasicSeq Φ δ h s δstar hstar sstar r) : r + s + s * sstar ≠ 0 :=
  hB.isTypeIVBasicSeq.r_add_s_add_mul_ne_zero

/-- Nonvanishing $r + s^* + s s^* \neq 0$ for `IsLeonardSysTypeIVBasicSeq`. -/
theorem IsLeonardSysTypeIVBasicSeq.r_add_sstar_add_mul_ne_zero {Φ : LeonardSys F V 3}
    {δ h s δstar hstar sstar r : F}
    (hB : IsLeonardSysTypeIVBasicSeq Φ δ h s δstar hstar sstar r) : r + sstar + s * sstar ≠ 0 :=
  hB.isTypeIVBasicSeq.r_add_sstar_add_mul_ne_zero

/-- Uniqueness of the basic sequence of a type-$\mathrm{IV}$ Leonard system. -/
theorem IsLeonardSysTypeIVBasicSeq.eq {Φ : LeonardSys F V 3}
    {δ h s δstar hstar sstar r δ' h' s' δstar' hstar' sstar' r' : F}
    (hB : IsLeonardSysTypeIVBasicSeq Φ δ h s δstar hstar sstar r)
    (hB' : IsLeonardSysTypeIVBasicSeq Φ δ' h' s' δstar' hstar' sstar' r') :
    δ = δ' ∧ h = h' ∧ s = s' ∧ δstar = δstar' ∧ hstar = hstar' ∧ sstar = sstar' ∧ r = r' :=
  hB.isTypeIVBasicSeq.eq hB'.isTypeIVBasicSeq

/-- Every Leonard system $\Phi$ of type $\mathrm{IV}$ admits a basic sequence. -/
theorem exists_isLeonardSysTypeIVBasicSeq {Φ : LeonardSys F V 3}
    (hT : HasLeonardSysType Φ .typeIV) :
    ∃ δ h s δstar hstar sstar r : F,
      IsLeonardSysTypeIVBasicSeq Φ δ h s δstar hstar sstar r :=
  exists_isTypeIVBasicSeq Φ.isAdmissible_paramArray hT

/-- Two type-$\mathrm{IV}$ Leonard systems sharing $\theta^*$ share the dual basic variables
$(\delta^*, h^*, s^*)$. -/
theorem IsLeonardSysTypeIVBasicSeq.star_eq_of_thetaStar_eq
    {Φ : LeonardSys F V 3} {Φ' : LeonardSys F V' 3}
    {δ h s δstar hstar sstar r δ' h' s' δstar' hstar' sstar' r' : F}
    (hB : IsLeonardSysTypeIVBasicSeq Φ δ h s δstar hstar sstar r)
    (hB' : IsLeonardSysTypeIVBasicSeq Φ' δ' h' s' δstar' hstar' sstar' r')
    (hθs : Φ'.thetaStar = Φ.thetaStar) :
    δstar' = δstar ∧ hstar' = hstar ∧ sstar' = sstar :=
  hB.isTypeIVBasicSeq.star_eq_of_thetaStar_eq hB'.isTypeIVBasicSeq
    (by rw [Φ'.paramArray_thetaStar, Φ.paramArray_thetaStar, hθs])

/-- If $\Phi$ has basic sequence $(\delta, h, s, \delta^*, h^*, s^*, r)$ and $\Phi'$ satisfies
$\Phi'.\mathrm{thetaStar} = \Phi.\mathrm{thetaStar}$, then $\Phi'$ also has type $\mathrm{IV}$ and
admits a basic sequence $(\delta', h', s', \delta^*, h^*, s^*, r')$. -/
theorem IsLeonardSysTypeIVBasicSeq.exists_of_thetaStar_eq
    {Φ : LeonardSys F V 3} {Φ' : LeonardSys F V' 3}
    {δ h s δstar hstar sstar r : F}
    (hB : IsLeonardSysTypeIVBasicSeq Φ δ h s δstar hstar sstar r)
    (hθs : Φ'.thetaStar = Φ.thetaStar) :
    ∃ δ' h' s' r' : F, IsLeonardSysTypeIVBasicSeq Φ' δ' h' s' δstar hstar sstar r' :=
  hB.isTypeIVBasicSeq.exists_of_thetaStar_eq Φ'.isAdmissible_paramArray
    (by rw [Φ'.paramArray_thetaStar, Φ.paramArray_thetaStar, hθs])

end BasicSequence

section SymmetriesAndCounterexample

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- Basic sequence of $P^\downarrow$ for a type-$\mathrm{IV}$ parameter array $P$ with basic
sequence $(\delta, h, s, \delta^*, h^*, s^*, r)$. -/
theorem IsTypeIVBasicSeq.down {P : ParamArray F 3} {δ h s δstar hstar sstar r : F}
    (hB : IsTypeIVBasicSeq P δ h s δstar hstar sstar r) :
    IsTypeIVBasicSeq P.down δ h s (δstar + hstar * sstar) hstar sstar
      (r + sstar + s * sstar) := by
  have h2 : (2 : F) = 0 := hB.two_eq_zero
  refine ⟨hB.ringChar_eq_two, hB.isAdmissible.down, ?_⟩
  rw [hB.paramArray_eq, ParamArray.down_def, typeIVParamArray_def]
  congr 1
  · ext i; fin_cases i
    · rfl
    · change δstar + hstar = δstar + hstar * sstar + hstar * (sstar + 1)
      linear_combination -(hstar * sstar) * h2
    · change δstar + hstar * (sstar + 1) = δstar + hstar * sstar + hstar; ring
    · change δstar = δstar + hstar * sstar + hstar * sstar
      linear_combination -(hstar * sstar) * h2
  · ext k; fin_cases k
    · rfl
    · rfl
    · change h * hstar * (r + s + s * sstar) =
        h * hstar * (r + sstar + s * sstar + s + sstar)
      linear_combination -(h * hstar * sstar) * h2
  · ext k; fin_cases k
    · change h * hstar * (r + s + sstar) =
        h * hstar * (r + sstar + s * sstar + s + s * sstar)
      linear_combination -(h * hstar * s * sstar) * h2
    · rfl
    · change h * hstar * r = h * hstar * (r + sstar + s * sstar + sstar + s * sstar)
      linear_combination -(h * hstar * (sstar + s * sstar)) * h2

/-- Basic sequence of $P^\Downarrow$ for a type-$\mathrm{IV}$ parameter array $P$ with basic
sequence $(\delta, h, s, \delta^*, h^*, s^*, r)$. -/
theorem IsTypeIVBasicSeq.ddown {P : ParamArray F 3} {δ h s δstar hstar sstar r : F}
    (hB : IsTypeIVBasicSeq P δ h s δstar hstar sstar r) :
    IsTypeIVBasicSeq P.ddown (δ + h * s) h s δstar hstar sstar (r + s + s * sstar) := by
  have h2 : (2 : F) = 0 := hB.two_eq_zero
  refine ⟨hB.ringChar_eq_two, hB.isAdmissible.ddown, ?_⟩
  rw [hB.paramArray_eq, ParamArray.ddown_def, typeIVParamArray_def]
  congr 1
  · ext i; fin_cases i
    · rfl
    · change δ + h = δ + h * s + h * (s + 1)
      linear_combination -(h * s) * h2
    · change δ + h * (s + 1) = δ + h * s + h; ring
    · change δ = δ + h * s + h * s
      linear_combination -(h * s) * h2
  · ext k; fin_cases k
    · rfl
    · rfl
    · change h * hstar * (r + sstar + s * sstar) =
        h * hstar * (r + s + s * sstar + s + sstar)
      linear_combination -(h * hstar * s) * h2
  · ext k; fin_cases k
    · change h * hstar * r = h * hstar * (r + s + s * sstar + s + s * sstar)
      linear_combination -(h * hstar * (s + s * sstar)) * h2
    · rfl
    · change h * hstar * (r + s + sstar) =
        h * hstar * (r + s + s * sstar + sstar + s * sstar)
      linear_combination -(h * hstar * s * sstar) * h2

/-- Basic sequence of $\Phi^\downarrow$ for a type-$\mathrm{IV}$ Leonard system $\Phi$ with basic
sequence $(\delta, h, s, \delta^*, h^*, s^*, r)$:
$(\delta, h, s, \delta^* + h^* s^*, h^*, s^*, r + s^* + s s^*)$. -/
theorem IsLeonardSysTypeIVBasicSeq.down {Φ : LeonardSys F V 3}
    {δ h s δstar hstar sstar r : F}
    (hB : IsLeonardSysTypeIVBasicSeq Φ δ h s δstar hstar sstar r) :
    IsLeonardSysTypeIVBasicSeq Φ.down δ h s (δstar + hstar * sstar) hstar sstar
      (r + sstar + s * sstar) := by
  rw [isLeonardSysTypeIVBasicSeq_def, show Φ.down.paramArray = Φ.paramArray.down by
    rw [Φ.down_paramArray, ParamArray.down_def]; rfl]
  exact hB.isTypeIVBasicSeq.down

/-- Basic sequence of $\Phi^\Downarrow$ for a type-$\mathrm{IV}$ Leonard system $\Phi$ with basic
sequence $(\delta, h, s, \delta^*, h^*, s^*, r)$:
$(\delta + h s, h, s, \delta^*, h^*, s^*, r + s + s s^*)$. -/
theorem IsLeonardSysTypeIVBasicSeq.ddown {Φ : LeonardSys F V 3}
    {δ h s δstar hstar sstar r : F}
    (hB : IsLeonardSysTypeIVBasicSeq Φ δ h s δstar hstar sstar r) :
    IsLeonardSysTypeIVBasicSeq Φ.ddown (δ + h * s) h s δstar hstar sstar
      (r + s + s * sstar) := by
  rw [isLeonardSysTypeIVBasicSeq_def, show Φ.ddown.paramArray = Φ.paramArray.ddown by
    rw [Φ.ddown_paramArray, ParamArray.ddown_def]; rfl]
  exact hB.isTypeIVBasicSeq.ddown

/-- Basic sequence of $\Phi^\vee$ (`leonardSysBondPartner Φ`) for a type-$\mathrm{IV}$ Leonard
system $\Phi$ with basic sequence $(\delta, h, s, \delta^*, h^*, s^*, r)$: since
$\Phi^\vee = \Phi$ in characteristic $2$, the basic sequence is
$(\delta, h, s, \delta^*, h^*, s^*, r)$. -/
theorem IsLeonardSysTypeIVBasicSeq.bondPartner {Φ : LeonardSys F V 3}
    {δ h s δstar hstar sstar r : F}
    (hB : IsLeonardSysTypeIVBasicSeq Φ δ h s δstar hstar sstar r) :
    IsLeonardSysTypeIVBasicSeq (leonardSysBondPartner Φ) δ h s δstar hstar sstar r := by
  rw [leonardSysBondPartner_of_ringChar_eq_two Φ hB.ringChar_eq_two]
  exact hB

/-- Counterexample over $\overline{\mathbb{F}_2}$ (`AlgebraicClosure (ZMod 2)`, satisfying
`[Field F]`, `[IsAlgClosed F]`, `ringChar F = 2`, and $d = 3$) refuting all three transposed
basic-sequence formulas for $\Phi^\downarrow$, $\Phi^\Downarrow$, and $\Phi^\vee$: there exists a
type-$\mathrm{IV}$ Leonard system $\Phi$ on $F^4$ with basic sequence
$(\delta, h, s, \delta^*, h^*, s^*, r)$ for which none of
$(\delta, s, h, \delta^* + h^* s^*, s^*, h^*, r + s^* + s s^*)$,
$(\delta + h s, s, h, \delta^*, s^*, h^*, r + s + s s^*)$, or
$(\delta, s, h, \delta^*, s^*, h^*, r)$ is the basic sequence of $\Phi^\downarrow$,
$\Phi^\Downarrow$, or $\Phi^\vee$, respectively. -/
theorem exists_counterexample_lem_type4_paramDown :
    ∃ (F : Type) (_ : Field F) (_ : IsAlgClosed F)
      (Φ : LeonardSys F (Fin 4 → F) 3) (δ h s δstar hstar sstar r : F),
      ringChar F = 2 ∧
        HasLeonardSysType Φ .typeIV ∧
        IsLeonardSysTypeIVBasicSeq Φ δ h s δstar hstar sstar r ∧
        ¬ IsLeonardSysTypeIVBasicSeq Φ.down
            δ s h (δstar + hstar * sstar) sstar hstar (r + sstar + s * sstar) ∧
        ¬ IsLeonardSysTypeIVBasicSeq Φ.ddown
            (δ + h * s) s h δstar sstar hstar (r + s + s * sstar) ∧
        ¬ IsLeonardSysTypeIVBasicSeq (leonardSysBondPartner Φ)
            δ s h δstar sstar hstar r := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let K := AlgebraicClosure (ZMod 2)
  have hchar : CharP K 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) K).injective 2
  have hc : ringChar K = 2 := ringChar.eq K 2
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  have hdeg : (X ^ 2 + X + 1 : K[X]).degree ≠ 0 := fun hd0 ↦ by
    have hc2 : (X ^ 2 + X + 1 : K[X]).coeff 2 = 0 :=
      coeff_eq_zero_of_degree_lt (by rw [hd0]; decide)
    simp [coeff_X, coeff_one] at hc2
  obtain ⟨ω, hω_root⟩ := IsAlgClosed.exists_root (X ^ 2 + X + 1 : K[X]) hdeg
  have hω_eq : ω ^ 2 + ω + 1 = 0 := by simpa [IsRoot.def] using hω_root
  have hω0 : ω ≠ 0 := fun h0 ↦ by rw [h0] at hω_eq; simp at hω_eq
  have hω1 : ω + 1 ≠ 0 := fun h1 ↦
    one_ne_zero (by linear_combination hω_eq - ω * h1)
  have hω_ne_one : (1 : K) ≠ ω := fun h1 ↦
    one_ne_zero (by rw [← h1] at hω_eq; linear_combination hω_eq - h2)
  have hsum1 : ω + ω + ω ≠ 0 := by
    have heq : ω + ω + ω = ω := by linear_combination ω * h2
    rw [heq]; exact hω0
  have hsum2 : ω + ω + ω * ω ≠ 0 := by
    have heq : ω + ω + ω * ω = ω + 1 := by linear_combination hω_eq - h2
    rw [heq]; exact hω1
  have hBP : IsTypeIVBasicSeq (typeIVParamArray (0 : K) 1 ω 0 1 ω ω) 0 1 ω 0 1 ω ω :=
    (isTypeIVBasicSeq_typeIVParamArray_iff hc 0 1 ω 0 1 ω ω).mpr
      ⟨one_ne_zero, hω0, hω1, one_ne_zero, hω0, hω1, hω0, hsum1, hsum2, hsum2⟩
  obtain ⟨Φ, hΦP⟩ := hBP.isAdmissible.exists_leonardSys
  have hBΦ : IsLeonardSysTypeIVBasicSeq Φ 0 1 ω 0 1 ω ω :=
    ⟨hc, Φ.isAdmissible_paramArray, hΦP⟩
  refine ⟨K, inferInstance, inferInstance, Φ, 0, 1, ω, 0, 1, ω, ω, hc,
    hBΦ.hasLeonardSysType, hBΦ, ?_, ?_, ?_⟩
  · intro hbad
    exact hω_ne_one (hBΦ.down.eq hbad).2.1
  · intro hbad
    exact hω_ne_one (hBΦ.ddown.eq hbad).2.1
  · intro hbad
    exact hω_ne_one (hBΦ.bondPartner.eq hbad).2.1

/-- Action of `ParamArray.affine` on `typeIVParamArray`. -/
theorem typeIVParamArray_affine (δ h s δstar hstar sstar r ξ ζ ξstar ζstar : F) :
    (typeIVParamArray δ h s δstar hstar sstar r).affine ξ ζ ξstar ζstar =
      typeIVParamArray (ξ * δ + ζ) (ξ * h) s (ξstar * δstar + ζstar) (ξstar * hstar) sstar r := by
  rw [ParamArray.affine_def, typeIVParamArray_def]
  congr 1
  · ext i; fin_cases i <;> simp <;> ring
  · ext i; fin_cases i <;> simp <;> ring
  · ext k; fin_cases k <;> simp <;> ring
  · ext k; fin_cases k <;> simp <;> ring

/-- Basic sequence of `P.affine ξ ζ ξstar ζstar` ($\xi \neq 0$, $\xi^* \neq 0$) for a
type-$\mathrm{IV}$ parameter array $P$. -/
theorem IsTypeIVBasicSeq.affine {P : ParamArray F 3} {δ h s δstar hstar sstar r : F}
    (hB : IsTypeIVBasicSeq P δ h s δstar hstar sstar r)
    {ξ ξstar : F} (ζ ζstar : F) (hξ : ξ ≠ 0) (hξstar : ξstar ≠ 0) :
    IsTypeIVBasicSeq (P.affine ξ ζ ξstar ζstar)
      (ξ * δ + ζ) (ξ * h) s (ξstar * δstar + ζstar) (ξstar * hstar) sstar r := by
  refine ⟨hB.ringChar_eq_two, hB.isAdmissible.affine ζ ζstar hξ hξstar, ?_⟩
  rw [hB.paramArray_eq, typeIVParamArray_affine]

/-- Basic sequence of `Φ.affine ξ ζ ξstar ζstar hξ hξstar` for a type-$\mathrm{IV}$ Leonard system
$\Phi$: $(\xi \delta + \zeta, \xi h, s, \xi^* \delta^* + \zeta^*, \xi^* h^*, s^*, r)$. -/
theorem IsLeonardSysTypeIVBasicSeq.affine {Φ : LeonardSys F V 3}
    {δ h s δstar hstar sstar r : F}
    (hB : IsLeonardSysTypeIVBasicSeq Φ δ h s δstar hstar sstar r)
    (ξ ζ ξstar ζstar : F) (hξ : ξ ≠ 0) (hξstar : ξstar ≠ 0) :
    IsLeonardSysTypeIVBasicSeq (Φ.affine ξ ζ ξstar ζstar hξ hξstar)
      (ξ * δ + ζ) (ξ * h) s (ξstar * δstar + ζstar) (ξstar * hstar) sstar r := by
  rw [isLeonardSysTypeIVBasicSeq_def,
    show (Φ.affine ξ ζ ξstar ζstar hξ hξstar).paramArray = Φ.paramArray.affine ξ ζ ξstar ζstar by
      rw [Φ.affine_paramArray, ParamArray.affine_def]; rfl]
  exact hB.isTypeIVBasicSeq.affine ζ ζstar hξ hξstar

/-- Product-hypothesis variant of `IsLeonardSysTypeIVBasicSeq.affine` assuming
$\xi \xi^* \neq 0$. -/
theorem IsLeonardSysTypeIVBasicSeq.affine_of_mul_ne_zero {Φ : LeonardSys F V 3}
    {δ h s δstar hstar sstar r ξ ξstar : F}
    (hB : IsLeonardSysTypeIVBasicSeq Φ δ h s δstar hstar sstar r)
    (ζ ζstar : F) (hξ : ξ * ξstar ≠ 0) :
    IsLeonardSysTypeIVBasicSeq
      (Φ.affine ξ ζ ξstar ζstar (left_ne_zero_of_mul hξ) (right_ne_zero_of_mul hξ))
      (ξ * δ + ζ) (ξ * h) s (ξstar * δstar + ζstar) (ξstar * hstar) sstar r :=
  hB.affine ξ ζ ξstar ζstar (left_ne_zero_of_mul hξ) (right_ne_zero_of_mul hξ)

end SymmetriesAndCounterexample

section InvariantValueAndRST

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- The invariant value $\kappa$ of a type-$\mathrm{IV}$ parameter array with basic sequence
$(\delta, h, s, \delta^*, h^*, s^*, r)$ equals $h^2$. -/
theorem IsTypeIVBasicSeq.invVal_eq {P : ParamArray F 3} {δ h s δstar hstar sstar r : F}
    (hB : IsTypeIVBasicSeq P δ h s δstar hstar sstar r) :
    P.invVal (le_refl 3) = h ^ 2 := by
  have h22 : (2 + 2 : F) = 0 := by linear_combination 2 * hB.two_eq_zero
  rw [invVal_eq_three_point_of_isAdmissible hB.isAdmissible (le_refl 3) 1 le_rfl (by omega),
    hB.fundConst_eq, h22, zero_mul, zero_mul, add_zero]
  change (P.theta 0 - P.theta 2) ^ 2 = h ^ 2
  rw [hB.paramArray_eq, typeIVParamArray_theta_zero, typeIVParamArray_theta_two]
  ring

/-- The invariant value $\kappa$ of a type-$\mathrm{IV}$ Leonard system $\Phi$ with basic sequence
$(\delta, h, s, \delta^*, h^*, s^*, r)$ equals $h^2$. -/
theorem IsLeonardSysTypeIVBasicSeq.invVal_eq {Φ : LeonardSys F V 3}
    {δ h s δstar hstar sstar r : F}
    (hB : IsLeonardSysTypeIVBasicSeq Φ δ h s δstar hstar sstar r) :
    Φ.invVal (le_refl 3) = h ^ 2 := by
  rw [LeonardSys.invVal_def]; exact hB.isTypeIVBasicSeq.invVal_eq

/-- Every parameter array with a type-$\mathrm{IV}$ basic sequence satisfies the `(R, S, T)`
split-product relation with `(rstRTypeIV, rstSTypeIV, rstTTypeIV)`. -/
theorem IsTypeIVBasicSeq.satisfiesRSTEquation {P : ParamArray F 3}
    {δ h s δstar hstar sstar r : F}
    (hB : IsTypeIVBasicSeq P δ h s δstar hstar sstar r) :
    SatisfiesRSTEquation P (le_refl 3) rstRTypeIV rstSTypeIV rstTTypeIV := by
  intro k
  rcases rstTypeIV_apply (F := F) with ⟨hR0, hR1, hR2, hS0, hS1, hS2, hT0, hT1, hT2⟩
  fin_cases k
  · change P.varphi 0 * P.phi 0 / ((P.thetaStar 0 - P.thetaStar 3) *
        (P.thetaStar 1 - P.thetaStar 0)) =
      rstRTypeIV 0 * P.varphi 0 * P.phi 0 /
          ((P.thetaStar 1 - P.thetaStar 0) * (P.thetaStar 0 - P.thetaStar 3)) +
        rstSTypeIV 0 * P.varphi 2 * P.phi 2 /
          ((P.thetaStar 3 - P.thetaStar 0) * (P.thetaStar 0 - P.thetaStar 3)) +
        rstTTypeIV 0 * P.invVal (le_refl 3)
    rw [hR0, hS0, hT0]; ring
  · change P.varphi 1 * P.phi 1 / ((P.thetaStar 1 - P.thetaStar 3) *
        (P.thetaStar 2 - P.thetaStar 0)) =
      rstRTypeIV 1 * P.varphi 0 * P.phi 0 /
          ((P.thetaStar 2 - P.thetaStar 0) * (P.thetaStar 0 - P.thetaStar 3)) +
        rstSTypeIV 1 * P.varphi 2 * P.phi 2 /
          ((P.thetaStar 3 - P.thetaStar 1) * (P.thetaStar 0 - P.thetaStar 3)) +
        rstTTypeIV 1 * P.invVal (le_refl 3)
    rw [hR1, hS1, hT1, hB.invVal_eq, hB.paramArray_eq,
      typeIVParamArray_varphi_one, typeIVParamArray_phi_one,
      typeIVParamArray_thetaStar_zero, typeIVParamArray_thetaStar_one,
      typeIVParamArray_thetaStar_two, typeIVParamArray_thetaStar_three]
    have hden : (δstar + hstar * (sstar + 1) - (δstar + hstar * sstar)) *
        (δstar + hstar - δstar) = hstar * hstar := by ring
    have hnum : h * hstar * (h * hstar) = h ^ 2 * (hstar * hstar) := by ring
    rw [hden, hnum, mul_div_cancel_right₀ _ (mul_ne_zero hB.hstar_ne_zero hB.hstar_ne_zero)]
    ring
  · change P.varphi 2 * P.phi 2 / ((P.thetaStar 2 - P.thetaStar 3) *
        (P.thetaStar 3 - P.thetaStar 0)) =
      rstRTypeIV 2 * P.varphi 0 * P.phi 0 /
          ((P.thetaStar 3 - P.thetaStar 0) * (P.thetaStar 0 - P.thetaStar 3)) +
        rstSTypeIV 2 * P.varphi 2 * P.phi 2 /
          ((P.thetaStar 3 - P.thetaStar 2) * (P.thetaStar 0 - P.thetaStar 3)) +
        rstTTypeIV 2 * P.invVal (le_refl 3)
    rw [hR2, hS2, hT2]
    have hden : (P.thetaStar 2 - P.thetaStar 3) * (P.thetaStar 3 - P.thetaStar 0) =
        (P.thetaStar 3 - P.thetaStar 2) * (P.thetaStar 0 - P.thetaStar 3) := by ring
    rw [hden]; ring

/-- Every admissible type-$\mathrm{IV}$ parameter array satisfies the `(R, S, T)` split-product
equation with `(rstRTypeIV, rstSTypeIV, rstTTypeIV)`. -/
theorem satisfiesRSTEquation_typeIV {P : ParamArray F 3} (hP : P.IsAdmissible)
    (hT : HasParamArrayType P .typeIV) :
    SatisfiesRSTEquation P (le_refl 3) rstRTypeIV rstSTypeIV rstTTypeIV := by
  obtain ⟨δ, h, s, δstar, hstar, sstar, r, hB⟩ := exists_isTypeIVBasicSeq hP hT
  exact hB.satisfiesRSTEquation

/-- Compatibility refinement on $\Omega(\theta^*)$ for type $\mathrm{IV}$ ($d = 3$): matrices
$A, B \in \Omega(\theta^*)$ with associated Leonard systems $\Phi, \Phi'$ of type $\mathrm{IV}$
are compatible if and only if $\kappa = \kappa'$, $\varphi_1 \phi_1 = \varphi'_1 \phi'_1$, and
$\varphi_3 \phi_3 = \varphi'_3 \phi'_3$. -/
theorem isOmegaCompatible_iff_invVal_and_endpoints_typeIV
    {θstar : Fin 4 → F} {A B : Matrix (Fin 4) (Fin 4) F}
    {Φ Φ' : LeonardSys F (Fin 4 → F) 3}
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ')
    (hT : HasLeonardSysType Φ .typeIV) :
    IsOmegaCompatible θstar A B ↔
      Φ.invVal (le_refl 3) = Φ'.invVal (le_refl 3) ∧
        Φ.firstSplitSeq 0 * Φ.secondSplitSeq 0 = Φ'.firstSplitSeq 0 * Φ'.secondSplitSeq 0 ∧
        Φ.firstSplitSeq 2 * Φ.secondSplitSeq 2 = Φ'.firstSplitSeq 2 * Φ'.secondSplitSeq 2 := by
  have hT' : HasLeonardSysType Φ' .typeIV :=
    (hasLeonardSysType_iff_of_thetaStar_eq
      (hΦ'.thetaStar_eq.trans hΦ.thetaStar_eq.symm) .typeIV).mp hT
  exact isOmegaCompatible_iff_invVal_and_endpoints_of_rst' (le_refl 3) hΦ hΦ'
    rstRTypeIV rstSTypeIV rstTTypeIV exists_rstTTypeIV_ne_zero
    (satisfiesRSTEquation_typeIV Φ.isAdmissible_paramArray hT)
    (satisfiesRSTEquation_typeIV Φ'.isAdmissible_paramArray hT')

/-- Endpoint intersection-number compatibility criterion on $\Omega(\theta^*)$ for type
$\mathrm{IV}$ ($d = 3$) in terms of $\kappa$, $(a_0 - \theta_0)(a_0 - \theta_3)$, and
$(a_3 - \theta_0)(a_3 - \theta_3)$. -/
theorem isOmegaCompatible_iff_invVal_and_interA_endpoints_typeIV
    {θstar : Fin 4 → F} {A B : Matrix (Fin 4) (Fin 4) F}
    {Φ Φ' : LeonardSys F (Fin 4 → F) 3}
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ')
    (hT : HasLeonardSysType Φ .typeIV) :
    IsOmegaCompatible θstar A B ↔
      Φ.invVal (le_refl 3) = Φ'.invVal (le_refl 3) ∧
        (Φ.interA 0 - Φ.theta 0) * (Φ.interA 0 - Φ.theta 3) =
          (Φ'.interA 0 - Φ'.theta 0) * (Φ'.interA 0 - Φ'.theta 3) ∧
        (Φ.interA 3 - Φ.theta 0) * (Φ.interA 3 - Φ.theta 3) =
          (Φ'.interA 3 - Φ'.theta 0) * (Φ'.interA 3 - Φ'.theta 3) := by
  have hT' : HasLeonardSysType Φ' .typeIV :=
    (hasLeonardSysType_iff_of_thetaStar_eq
      (hΦ'.thetaStar_eq.trans hΦ.thetaStar_eq.symm) .typeIV).mp hT
  exact isOmegaCompatible_iff_invVal_and_interA_endpoints_of_rst (le_refl 3) hΦ hΦ'
    rstRTypeIV rstSTypeIV rstTTypeIV exists_rstTTypeIV_ne_zero
    (satisfiesRSTEquation_typeIV Φ.isAdmissible_paramArray hT)
    (satisfiesRSTEquation_typeIV Φ'.isAdmissible_paramArray hT')

/-- Diameter-polymorphic compatibility refinement on $\Omega(\theta^*)$ for type $\mathrm{IV}$
($d \ge 3$). -/
theorem isOmegaCompatible_iff_invVal_and_endpoints_of_typeIV
    {d : ℕ} (hd : 3 ≤ d) {θstar : Fin (d + 1) → F}
    {A B : Matrix (Fin (d + 1)) (Fin (d + 1)) F}
    {Φ Φ' : LeonardSys F (Fin (d + 1) → F) d}
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ')
    (hT : HasLeonardSysType Φ .typeIV) :
    IsOmegaCompatible θstar A B ↔
      Φ.invVal hd = Φ'.invVal hd ∧
        Φ.firstSplitSeq ⟨0, by omega⟩ * Φ.secondSplitSeq ⟨0, by omega⟩ =
          Φ'.firstSplitSeq ⟨0, by omega⟩ * Φ'.secondSplitSeq ⟨0, by omega⟩ ∧
        Φ.firstSplitSeq ⟨d - 1, by omega⟩ * Φ.secondSplitSeq ⟨d - 1, by omega⟩ =
          Φ'.firstSplitSeq ⟨d - 1, by omega⟩ * Φ'.secondSplitSeq ⟨d - 1, by omega⟩ := by
  obtain rfl : d = 3 := diameter_eq_three_of_typeIV Φ.isAdmissible_paramArray hT
  exact isOmegaCompatible_iff_invVal_and_endpoints_typeIV hΦ hΦ' hT

end InvariantValueAndRST

end Papers.arxiv_2112_13326
