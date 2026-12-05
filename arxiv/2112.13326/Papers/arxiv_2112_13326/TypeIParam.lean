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

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# The Parameter Arrays of Type I

Formalization of Section 16 and the Type-$\mathrm{I}$ cases of Proposition 14.1 and Theorem 14.3
of Kazumasa Nomura and Paul Terwilliger, *Compatibility and companions for Leonard pairs*
(`arXiv:2112.13326v1`), under standard Lean axioms over an arbitrary field $F$:

1. **Type-$\mathrm{I}$ parameter array (`typeIParamArray`) and eigenvalue differences**:
   closed-form parameter array attached to $q \in F$ and $(\delta, \mu, h, \delta^*, \mu^*, h^*,
   \tau)$, with factored formulas for $\theta_i - \theta_j$ and $\theta^*_i - \theta^*_j$.
2. **Parameterization, uniqueness, and basic sequences (`typeIParamArray_isAdmissible_and_typeI`,
   `existsUnique_typeIParamArray`, `IsTypeIBasicSeq`, `IsLeonardSysTypeIBasicSeq`)**:
   forward admissibility and fundamental constant $\beta = q^2 + q^{-2}$; existence and
   uniqueness of the basic sequence with respect to $q$; coincidence of $(\delta^*, \mu^*, h^*)$
   across parameter arrays and Leonard systems sharing $\theta^*$.
3. **Scalar nondegeneracy characterization (`typeIParamArray_injective_and_ne_zero_iff`,
   `isAdmissible_typeIParamArray_iff`)**: equivalence with the five root-of-unity and
   parameter-exclusion conditions on $(q, \mu, h, \mu^*, h^*, \tau)$.
4. **Symmetries, affine transformations, reduced systems, and $\kappa$
   (`IsLeonardSysTypeIBasicSeq.down`, `ddown`, `bondPartner`, `affine`, `IsTypeIReduced`,
   `IsTypeIBasicSeq.invVal_eq`)**: transformation laws for the basic sequence, reduction to
   $\delta = \delta^* = 0$, and $\kappa = \mu h (q - q^{-1})^2 (q^2 - q^{-2})^2$.
5. **Type-$\mathrm{I}$ $(R, S, T)$ identity and compatibility criterion
   (`satisfiesRSTEquation_typeI`, `isOmegaCompatible_iff_invVal_and_endpoints_typeI`)**:
   verification of the $(R, S, T)$ split-product equation for Type $\mathrm{I}$ and the resulting
   three-condition compatibility criterion on $\Omega(\theta^*)$ over an arbitrary field $F$.

## Main declarations

- `typeIParamArray`, `typeIParamArray_isAdmissible_and_typeI`, `existsUnique_typeIParamArray`,
  `IsTypeIBasicSeq`, `IsLeonardSysTypeIBasicSeq`, `isAdmissible_typeIParamArray_iff`.
- `IsLeonardSysTypeIBasicSeq.{down,ddown,bondPartner,affine,invVal_eq}`, `IsTypeIReduced`,
  `satisfiesRSTEquation_typeI`, `isOmegaCompatible_iff_invVal_and_endpoints_typeI`.

## Source correspondence

- `main.tex` (`arXiv:2112.13326v1`), Section 16
  (`\label{sec:parraytype1}`, lines 3443–3637):
  - `\eqref{eq:type1th}`–`\eqref{eq:type1phi}`, `\label{lem:type1param}`: `typeIParamArray`,
    `typeIParamArray_isAdmissible_and_typeI`, `existsUnique_typeIParamArray`.
  - `\label{def:type1pseq}`, `\label{def:pseqLS}`: `IsTypeIBasicSeq`,
    `IsLeonardSysTypeIBasicSeq`, `IsTypeIBasicSeq.eq`, `exists_isTypeIBasicSeq`,
    `IsTypeIBasicSeq.star_eq_of_thetaStar_eq`, `IsTypeIBasicSeq.exists_of_thetaStar_eq`.
  - `\label{lem:type1condpre}`, `\label{lem:type1cond}`: `typeIParamArray_theta_sub`,
    `typeIParamArray_thetaStar_sub`, `isAdmissible_typeIParamArray_iff`.
  - `\label{lem:type1paramDown}`, `\label{lem:type1kappa}`: `IsLeonardSysTypeIBasicSeq.down`,
    `ddown`, `bondPartner`, `affine`, `IsTypeIReduced`, `IsLeonardSysTypeIBasicSeq.invVal_eq`.
  - `\label{prop:RST}` & `\label{thm:kappamain}` for Type $\mathrm{I}$ (lines 3629–3636):
    `satisfiesRSTEquation_typeI`, `isOmegaCompatible_iff_invVal_and_endpoints_typeI`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_13326

open Finset Matrix Module.End

section TypeIParamArray

variable {F : Type*} [Field F] {d : ℕ}

/-- Parameter array of diameter $d$ over $F$ attached to $q \in F$ and a seven-tuple of scalars
$(\delta, \mu, h, \delta^*, \mu^*, h^*, \tau)$ by the Type-$\mathrm{I}$ closed formulas. -/
noncomputable def typeIParamArray (q δ μ h δstar μstar hstar τ : F) : ParamArray F d where
  theta i := δ + μ * q ^ (2 * (i : ℤ) - (d : ℤ)) + h * q ^ ((d : ℤ) - 2 * (i : ℤ))
  thetaStar i :=
    δstar + μstar * q ^ (2 * (i : ℤ) - (d : ℤ)) + hstar * q ^ ((d : ℤ) - 2 * (i : ℤ))
  varphi k :=
    let i : ℤ := (k : ℕ) + 1
    (q ^ i - q ^ (-i)) * (q ^ ((d : ℤ) - i + 1) - q ^ (i - (d : ℤ) - 1)) *
      (τ - μ * μstar * q ^ (2 * i - (d : ℤ) - 1) - h * hstar * q ^ ((d : ℤ) - 2 * i + 1))
  phi k :=
    let i : ℤ := (k : ℕ) + 1
    (q ^ i - q ^ (-i)) * (q ^ ((d : ℤ) - i + 1) - q ^ (i - (d : ℤ) - 1)) *
      (τ - h * μstar * q ^ (2 * i - (d : ℤ) - 1) - μ * hstar * q ^ ((d : ℤ) - 2 * i + 1))

/-- Definitional expansion of `typeIParamArray`. -/
theorem typeIParamArray_def (q δ μ h δstar μstar hstar τ : F) :
    typeIParamArray (d := d) q δ μ h δstar μstar hstar τ =
      { theta := fun i ↦ δ + μ * q ^ (2 * (i : ℤ) - (d : ℤ)) + h * q ^ ((d : ℤ) - 2 * (i : ℤ))
        thetaStar := fun i ↦
          δstar + μstar * q ^ (2 * (i : ℤ) - (d : ℤ)) + hstar * q ^ ((d : ℤ) - 2 * (i : ℤ))
        varphi := fun k ↦
          let i : ℤ := (k : ℕ) + 1
          (q ^ i - q ^ (-i)) * (q ^ ((d : ℤ) - i + 1) - q ^ (i - (d : ℤ) - 1)) *
            (τ - μ * μstar * q ^ (2 * i - (d : ℤ) - 1) - h * hstar * q ^ ((d : ℤ) - 2 * i + 1))
        phi := fun k ↦
          let i : ℤ := (k : ℕ) + 1
          (q ^ i - q ^ (-i)) * (q ^ ((d : ℤ) - i + 1) - q ^ (i - (d : ℤ) - 1)) *
            (τ - h * μstar * q ^ (2 * i - (d : ℤ) - 1) -
              μ * hstar * q ^ ((d : ℤ) - 2 * i + 1)) } := rfl

/-- Primary eigenvalue entry $\theta_i$ of `typeIParamArray`. -/
@[simp, grind =]
theorem typeIParamArray_theta (q δ μ h δstar μstar hstar τ : F) (i : Fin (d + 1)) :
    (typeIParamArray (d := d) q δ μ h δstar μstar hstar τ).theta i =
      δ + μ * q ^ (2 * (i : ℤ) - (d : ℤ)) + h * q ^ ((d : ℤ) - 2 * (i : ℤ)) := rfl

/-- Dual eigenvalue entry $\theta^*_i$ of `typeIParamArray`. -/
@[simp, grind =]
theorem typeIParamArray_thetaStar (q δ μ h δstar μstar hstar τ : F) (i : Fin (d + 1)) :
    (typeIParamArray (d := d) q δ μ h δstar μstar hstar τ).thetaStar i =
      δstar + μstar * q ^ (2 * (i : ℤ) - (d : ℤ)) + hstar * q ^ ((d : ℤ) - 2 * (i : ℤ)) := rfl

/-- First split-sequence entry $\varphi_{k+1}$ of `typeIParamArray`. -/
@[simp, grind =]
theorem typeIParamArray_varphi (q δ μ h δstar μstar hstar τ : F) (k : Fin d) :
    (typeIParamArray (d := d) q δ μ h δstar μstar hstar τ).varphi k =
      let i : ℤ := (k : ℕ) + 1
      (q ^ i - q ^ (-i)) * (q ^ ((d : ℤ) - i + 1) - q ^ (i - (d : ℤ) - 1)) *
        (τ - μ * μstar * q ^ (2 * i - (d : ℤ) - 1) -
          h * hstar * q ^ ((d : ℤ) - 2 * i + 1)) := rfl

/-- Second split-sequence entry $\phi_{k+1}$ of `typeIParamArray`. -/
@[simp, grind =]
theorem typeIParamArray_phi (q δ μ h δstar μstar hstar τ : F) (k : Fin d) :
    (typeIParamArray (d := d) q δ μ h δstar μstar hstar τ).phi k =
      let i : ℤ := (k : ℕ) + 1
      (q ^ i - q ^ (-i)) * (q ^ ((d : ℤ) - i + 1) - q ^ (i - (d : ℤ) - 1)) *
        (τ - h * μstar * q ^ (2 * i - (d : ℤ) - 1) -
          μ * hstar * q ^ ((d : ℤ) - 2 * i + 1)) := rfl

/-- Action of `ParamArray.ddown` on `typeIParamArray`: swaps $\mu$ and $h$. -/
@[simp, grind =]
theorem typeIParamArray_ddown (q δ μ h δstar μstar hstar τ : F) :
    (typeIParamArray (d := d) q δ μ h δstar μstar hstar τ).ddown =
      typeIParamArray (d := d) q δ h μ δstar μstar hstar τ := by
  rw [ParamArray.ddown_def]
  refine ParamArray.ext (funext fun i ↦ ?_) rfl rfl rfl
  simp only [Function.comp_apply, typeIParamArray_theta]
  rw [show ((Fin.rev i : ℕ) : ℤ) = (d : ℤ) - (i : ℤ) by rw [Fin.val_rev]; omega,
    show 2 * ((d : ℤ) - (i : ℤ)) - (d : ℤ) = (d : ℤ) - 2 * (i : ℤ) by ring,
    show (d : ℤ) - 2 * ((d : ℤ) - (i : ℤ)) = 2 * (i : ℤ) - (d : ℤ) by ring]
  ring

private lemma zpow_two_mul_eq (q : F) (a : ℤ) : q ^ (2 * a) = (q ^ a) ^ 2 := by
  rw [mul_comm, zpow_mul, zpow_ofNat]

private lemma typeI_seq_sub {q : F} (hq : q ≠ 0) (δ μ h : F) (i j : ℤ) :
    (δ + μ * q ^ (2 * i - (d : ℤ)) + h * q ^ ((d : ℤ) - 2 * i)) -
        (δ + μ * q ^ (2 * j - (d : ℤ)) + h * q ^ ((d : ℤ) - 2 * j)) =
      (q ^ (i - j) - q ^ (j - i)) *
        (μ * q ^ (i + j - (d : ℤ)) - h * q ^ ((d : ℤ) - i - j)) := by
  have hqi : q ^ i ≠ 0 := zpow_ne_zero i hq
  have hqj : q ^ j ≠ 0 := zpow_ne_zero j hq
  have hqd : q ^ (d : ℤ) ≠ 0 := zpow_ne_zero (d : ℤ) hq
  simp only [zpow_sub₀ hq, zpow_add₀ hq, zpow_two_mul_eq]
  field_simp [hqi, hqj, hqd]; ring

/-- Factored primary eigenvalue difference
$\theta_i - \theta_j = (q^{i-j} - q^{j-i})(\mu q^{i+j-d} - h q^{d-i-j})$ for `typeIParamArray`. -/
theorem typeIParamArray_theta_sub {q : F} (hq : q ≠ 0) (δ μ h δstar μstar hstar τ : F)
    (i j : Fin (d + 1)) :
    (typeIParamArray (d := d) q δ μ h δstar μstar hstar τ).theta i -
        (typeIParamArray (d := d) q δ μ h δstar μstar hstar τ).theta j =
      (q ^ ((i : ℤ) - (j : ℤ)) - q ^ ((j : ℤ) - (i : ℤ))) *
        (μ * q ^ ((i : ℤ) + (j : ℤ) - (d : ℤ)) - h * q ^ ((d : ℤ) - (i : ℤ) - (j : ℤ))) :=
  typeI_seq_sub hq δ μ h (i : ℤ) (j : ℤ)

/-- Factored dual eigenvalue difference
$\theta^*_i - \theta^*_j = (q^{i-j} - q^{j-i})(\mu^* q^{i+j-d} - h^* q^{d-i-j})$ for
`typeIParamArray`. -/
theorem typeIParamArray_thetaStar_sub {q : F} (hq : q ≠ 0) (δ μ h δstar μstar hstar τ : F)
    (i j : Fin (d + 1)) :
    (typeIParamArray (d := d) q δ μ h δstar μstar hstar τ).thetaStar i -
        (typeIParamArray (d := d) q δ μ h δstar μstar hstar τ).thetaStar j =
      (q ^ ((i : ℤ) - (j : ℤ)) - q ^ ((j : ℤ) - (i : ℤ))) *
        (μstar * q ^ ((i : ℤ) + (j : ℤ) - (d : ℤ)) -
          hstar * q ^ ((d : ℤ) - (i : ℤ) - (j : ℤ))) :=
  typeI_seq_sub hq δstar μstar hstar (i : ℤ) (j : ℤ)

private lemma zpow_filter_telescoping {q : F} (hq : q ≠ 0) {m : ℕ} (hm : m ≤ d + 1) :
    (q - q⁻¹) *
        ∑ l ∈ Finset.univ.filter (fun l : Fin (d + 1) ↦ (l : ℕ) < m),
          (q ^ (2 * (l : ℤ) - (d : ℤ)) - q ^ ((d : ℤ) - 2 * (l : ℤ))) =
      -(q ^ (m : ℤ) - q ^ (-(m : ℤ))) *
        (q ^ ((d : ℤ) + 1 - (m : ℤ)) - q ^ ((m : ℤ) - (d : ℤ) - 1)) := by
  have hsum :
      (∑ l ∈ Finset.univ.filter (fun l : Fin (d + 1) ↦ (l : ℕ) < m),
          (q ^ (2 * (l : ℤ) - (d : ℤ)) - q ^ ((d : ℤ) - 2 * (l : ℤ)))) =
        ∑ l ∈ Finset.range m,
          (q ^ (2 * (l : ℤ) - (d : ℤ)) - q ^ ((d : ℤ) - 2 * (l : ℤ))) :=
    Finset.sum_bij (fun (l : Fin (d + 1)) _ ↦ (l : ℕ))
      (fun _ hl ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hl).2)
      (fun _ _ _ _ hval ↦ Fin.ext hval)
      (fun k hk ↦ ⟨⟨k, by have := Finset.mem_range.mp hk; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hsum]
  clear hsum hm
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hqn : q ^ (n : ℤ) ≠ 0 := zpow_ne_zero (n : ℤ) hq
    have hqd : q ^ (d : ℤ) ≠ 0 := zpow_ne_zero (d : ℤ) hq
    push_cast
    simp only [zpow_sub₀ hq, zpow_add₀ hq, zpow_neg, zpow_two_mul_eq, zpow_one]
    field_simp [hq, hqn, hqd]; ring

private lemma q_sub_inv_and_qd_ne_zero_of_injective_theta (hd : 1 ≤ d) {q : F} (hq : q ≠ 0)
    {δ μ h δstar μstar hstar τ : F}
    (hinj : Function.Injective (typeIParamArray (d := d) q δ μ h δstar μstar hstar τ).theta) :
    q - q⁻¹ ≠ 0 ∧ q ^ (d : ℤ) - q ^ (-(d : ℤ)) ≠ 0 ∧ μ - h ≠ 0 := by
  let P := typeIParamArray (d := d) q δ μ h δstar μstar hstar τ
  have h10 : P.theta ⟨1, by omega⟩ - P.theta 0 ≠ 0 :=
    sub_ne_zero.mpr (hinj.ne (Fin.ne_of_val_ne (by simp)))
  rw [typeIParamArray_theta_sub hq] at h10
  simp only [Fin.val_zero, CharP.cast_eq_zero, Nat.cast_one, sub_zero, zero_sub, zpow_one,
    zpow_neg_one] at h10
  have hd0 : P.theta (Fin.last d) - P.theta 0 ≠ 0 :=
    sub_ne_zero.mpr (hinj.ne (Fin.ne_of_val_ne (by simp; omega)))
  rw [typeIParamArray_theta_sub hq] at hd0
  simp only [Fin.val_last, Fin.val_zero, CharP.cast_eq_zero, sub_zero, zero_sub, add_zero,
    sub_self, zpow_zero, mul_one] at hd0
  exact ⟨left_ne_zero_of_mul h10, left_ne_zero_of_mul hd0, right_ne_zero_of_mul hd0⟩

private lemma typeIParamArray_symSum_eq (hd : 1 ≤ d) {q : F} (hq : q ≠ 0)
    {δ μ h δstar μstar hstar τ : F}
    (hinj : Function.Injective (typeIParamArray (d := d) q δ μ h δstar μstar hstar τ).theta)
    {m : ℕ} (hm : m ≤ d + 1) :
    (typeIParamArray (d := d) q δ μ h δstar μstar hstar τ).symSum m =
      (q ^ (m : ℤ) - q ^ (-(m : ℤ))) *
        (q ^ ((d : ℤ) + 1 - (m : ℤ)) - q ^ ((m : ℤ) - (d : ℤ) - 1)) /
        ((q - q⁻¹) * (q ^ (d : ℤ) - q ^ (-(d : ℤ)))) := by
  let P := typeIParamArray (d := d) q δ μ h δstar μstar hstar τ
  rcases q_sub_inv_and_qd_ne_zero_of_injective_theta hd hq hinj with ⟨hq1, hqd, hμh⟩
  have h0d : P.theta 0 - P.theta (Fin.last d) = -(μ - h) * (q ^ (d : ℤ) - q ^ (-(d : ℤ))) := by
    rw [typeIParamArray_theta_sub hq]
    simp only [Fin.val_zero, Fin.val_last, CharP.cast_eq_zero, zero_sub, sub_zero, zero_add,
      sub_self, zpow_zero, mul_one]
    ring
  have hrev : ∀ l : Fin (d + 1),
      (P.theta l - P.theta (Fin.rev l)) / (P.theta 0 - P.theta (Fin.last d)) =
        (-(q ^ (2 * (l : ℤ) - (d : ℤ)) - q ^ ((d : ℤ) - 2 * (l : ℤ)))) /
          (q ^ (d : ℤ) - q ^ (-(d : ℤ))) := fun l ↦ by
    have hcast : ((Fin.rev l : ℕ) : ℤ) = (d : ℤ) - (l : ℤ) := by rw [Fin.val_rev]; omega
    have hnum : P.theta l - P.theta (Fin.rev l) =
        (μ - h) * (q ^ (2 * (l : ℤ) - (d : ℤ)) - q ^ ((d : ℤ) - 2 * (l : ℤ))) := by
      simp only [P, typeIParamArray_theta, hcast,
        show 2 * ((d : ℤ) - (l : ℤ)) - (d : ℤ) = (d : ℤ) - 2 * (l : ℤ) by ring,
        show (d : ℤ) - 2 * ((d : ℤ) - (l : ℤ)) = 2 * (l : ℤ) - (d : ℤ) by ring]
      ring
    rw [hnum, h0d]; field_simp [hqd, hμh]
  change P.symSum m = _
  rw [ParamArray.symSum_def,
    Finset.sum_congr rfl fun l _ ↦ (hrev l).trans (div_eq_mul_inv _ _),
    ← Finset.sum_mul, Finset.sum_neg_distrib, ← div_eq_mul_inv,
    div_eq_div_iff hqd (mul_ne_zero hq1 hqd)]
  linear_combination -(q ^ (d : ℤ) - q ^ (-(d : ℤ))) * zpow_filter_telescoping hq hm

private lemma typeIParamArray_varphi_cond_iii {P : ParamArray F d} (hd : 1 ≤ d) {q : F}
    (hq : q ≠ 0) {δ μ h δstar μstar hstar τ : F}
    (hP_eq : P = typeIParamArray (d := d) q δ μ h δstar μstar hstar τ)
    (hinj : Function.Injective P.theta) (k : Fin d) :
    P.varphi k = P.phi ⟨0, hd⟩ * P.symSum ((k : ℕ) + 1) +
      (P.thetaStar k.succ - P.thetaStar 0) * (P.theta k.castSucc - P.theta (Fin.last d)) := by
  subst hP_eq
  rcases q_sub_inv_and_qd_ne_zero_of_injective_theta hd hq hinj with ⟨hq1, hqd, _⟩
  rw [typeIParamArray_symSum_eq hd hq hinj (by omega)]
  let i : ℤ := (k : ℕ) + 1
  have hm : (((k : ℕ) + 1 : ℕ) : ℤ) = i := by push_cast; rfl
  have hden : (q - q⁻¹) * (q ^ (d : ℤ) - q ^ (-(d : ℤ))) ≠ 0 := mul_ne_zero hq1 hqd
  have hterm1 :
      (typeIParamArray (d := d) q δ μ h δstar μstar hstar τ).phi ⟨0, hd⟩ *
          ((q ^ (((k : ℕ) + 1 : ℕ) : ℤ) - q ^ (-(((k : ℕ) + 1 : ℕ) : ℤ))) *
            (q ^ ((d : ℤ) + 1 - (((k : ℕ) + 1 : ℕ) : ℤ)) -
              q ^ ((((k : ℕ) + 1 : ℕ) : ℤ) - (d : ℤ) - 1)) /
            ((q - q⁻¹) * (q ^ (d : ℤ) - q ^ (-(d : ℤ))))) =
        (q ^ i - q ^ (-i)) * (q ^ ((d : ℤ) - i + 1) - q ^ (i - (d : ℤ) - 1)) *
          (τ - h * μstar * q ^ (1 - (d : ℤ)) - μ * hstar * q ^ ((d : ℤ) - 1)) := by
    rw [typeIParamArray_phi, hm, show (d : ℤ) + 1 - i = (d : ℤ) - i + 1 by ring]; dsimp only
    simp only [CharP.cast_eq_zero, zero_add, zpow_one, zpow_neg_one, mul_one,
      show (d : ℤ) - 1 + 1 = (d : ℤ) by ring, show 1 - (d : ℤ) - 1 = -(d : ℤ) by ring,
      show 2 - (d : ℤ) - 1 = 1 - (d : ℤ) by ring, show (d : ℤ) - 2 + 1 = (d : ℤ) - 1 by ring]
    rw [mul_div_assoc', div_eq_iff hden]; ring
  have hterm2 :
      ((typeIParamArray (d := d) q δ μ h δstar μstar hstar τ).thetaStar k.succ -
          (typeIParamArray (d := d) q δ μ h δstar μstar hstar τ).thetaStar 0) *
        ((typeIParamArray (d := d) q δ μ h δstar μstar hstar τ).theta k.castSucc -
          (typeIParamArray (d := d) q δ μ h δstar μstar hstar τ).theta (Fin.last d)) =
        -(q ^ i - q ^ (-i)) * (q ^ ((d : ℤ) - i + 1) - q ^ (i - (d : ℤ) - 1)) *
          ((μstar * q ^ (i - (d : ℤ)) - hstar * q ^ ((d : ℤ) - i)) *
            (μ * q ^ (i - 1) - h * q ^ (1 - i))) := by
    rw [typeIParamArray_thetaStar_sub hq, typeIParamArray_theta_sub hq,
      show ((k.succ : ℕ) : ℤ) = i by simp [i], show ((k.castSucc : ℕ) : ℤ) = i - 1 by simp [i]]
    simp only [Fin.val_zero, Fin.val_last, CharP.cast_eq_zero, sub_zero, zero_sub, add_zero,
      show i - 1 - (d : ℤ) = i - (d : ℤ) - 1 by ring,
      show (d : ℤ) - (i - 1) = (d : ℤ) - i + 1 by ring,
      show i - 1 + (d : ℤ) - (d : ℤ) = i - 1 by ring,
      show (d : ℤ) - i + 1 - (d : ℤ) = 1 - i by ring]; ring
  rw [hterm1, hterm2, typeIParamArray_varphi]; dsimp only
  have hqi : q ^ i ≠ 0 := zpow_ne_zero i hq
  have hqd_z : q ^ (d : ℤ) ≠ 0 := zpow_ne_zero (d : ℤ) hq
  have hinner :
      (τ - h * μstar * q ^ (1 - (d : ℤ)) - μ * hstar * q ^ ((d : ℤ) - 1)) -
          (μstar * q ^ (i - (d : ℤ)) - hstar * q ^ ((d : ℤ) - i)) *
            (μ * q ^ (i - 1) - h * q ^ (1 - i)) =
        τ - μ * μstar * q ^ (2 * i - (d : ℤ) - 1) - h * hstar * q ^ ((d : ℤ) - 2 * i + 1) := by
    simp only [zpow_sub₀ hq, zpow_add₀ hq, zpow_two_mul_eq, zpow_one]
    field_simp [hq, hqi, hqd_z]; ring
  linear_combination (q ^ i - q ^ (-i)) * (q ^ ((d : ℤ) - i + 1) - q ^ (i - (d : ℤ) - 1)) *
    hinner.symm

private lemma typeIParamArray_phi_cond_iv {P : ParamArray F d} (hd : 1 ≤ d) {q : F}
    (hq : q ≠ 0) {δ μ h δstar μstar hstar τ : F}
    (hP_eq : P = typeIParamArray (d := d) q δ μ h δstar μstar hstar τ)
    (hinj : Function.Injective P.theta) (k : Fin d) :
    P.phi k = P.varphi ⟨0, hd⟩ * P.symSum ((k : ℕ) + 1) +
      (P.thetaStar k.succ - P.thetaStar 0) * (P.theta (Fin.rev k.castSucc) - P.theta 0) := by
  have hdd : P.ddown = typeIParamArray (d := d) q δ h μ δstar μstar hstar τ := by
    rw [hP_eq, typeIParamArray_ddown]
  have hinj_dd : Function.Injective P.ddown.theta := by
    rw [ParamArray.ddown_def]; exact hinj.comp Fin.rev_injective
  have h3 := typeIParamArray_varphi_cond_iii hd hq hdd hinj_dd k
  rw [ParamArray.ddown_symSum] at h3
  simpa only [ParamArray.ddown_def, Function.comp_apply, Fin.rev_last] using h3

private lemma typeI_four_term_ratio {q : F} (hq : q ≠ 0) {δ μ h : F}
    (i : ℕ) (hi : i + 3 ≤ d)
    (hne :
      let f : Fin (d + 1) → F :=
        fun r ↦ δ + μ * q ^ (2 * (r : ℤ) - (d : ℤ)) + h * q ^ ((d : ℤ) - 2 * (r : ℤ))
      f ⟨i + 1, by omega⟩ - f ⟨i + 2, by omega⟩ ≠ 0) :
    let f : Fin (d + 1) → F :=
      fun r ↦ δ + μ * q ^ (2 * (r : ℤ) - (d : ℤ)) + h * q ^ ((d : ℤ) - 2 * (r : ℤ))
    (f ⟨i, by omega⟩ - f ⟨i + 3, by omega⟩) / (f ⟨i + 1, by omega⟩ - f ⟨i + 2, by omega⟩) =
      q ^ 2 + (q ^ 2)⁻¹ + 1 := by
  intro f
  have hrel : f ⟨i, by omega⟩ - f ⟨i + 3, by omega⟩ =
      (q ^ 2 + (q ^ 2)⁻¹ + 1) * (f ⟨i + 1, by omega⟩ - f ⟨i + 2, by omega⟩) := by
    dsimp only [f]
    rw [typeI_seq_sub (d := d) hq δ μ h (i : ℤ) ((i + 3 : ℕ) : ℤ),
      typeI_seq_sub (d := d) hq δ μ h ((i + 1 : ℕ) : ℤ) ((i + 2 : ℕ) : ℤ)]
    push_cast
    rw [show (i : ℤ) - ((i : ℤ) + 3) = -3 by ring, show (i : ℤ) + 3 - (i : ℤ) = 3 by ring,
      show (i : ℤ) + ((i : ℤ) + 3) - (d : ℤ) = 2 * (i : ℤ) + 3 - (d : ℤ) by ring,
      show (d : ℤ) - (i : ℤ) - ((i : ℤ) + 3) = (d : ℤ) - 2 * (i : ℤ) - 3 by ring,
      show (i : ℤ) + 1 - ((i : ℤ) + 2) = -1 by ring,
      show (i : ℤ) + 2 - ((i : ℤ) + 1) = 1 by ring,
      show (i : ℤ) + 1 + ((i : ℤ) + 2) - (d : ℤ) = 2 * (i : ℤ) + 3 - (d : ℤ) by ring,
      show (d : ℤ) - ((i : ℤ) + 1) - ((i : ℤ) + 2) = (d : ℤ) - 2 * (i : ℤ) - 3 by ring,
      show q ^ (-3 : ℤ) - q ^ (3 : ℤ) =
        (q ^ 2 + (q ^ 2)⁻¹ + 1) * (q ^ (-1 : ℤ) - q ^ (1 : ℤ)) by
        rw [zpow_neg, zpow_neg, zpow_one, zpow_ofNat]; field_simp [hq]; ring,
      mul_assoc]
  rw [hrel, mul_div_cancel_right₀ _ hne]

/-- If `P := typeIParamArray q δ μ h δstar μstar hstar τ` ($q \neq 0$) has injective eigenvalue
sequences and nowhere-vanishing split sequences, then $P$ is an admissible parameter array. -/
theorem isAdmissible_typeIParamArray {q : F} (hq : q ≠ 0)
    {δ μ h δstar μstar hstar τ : F}
    (hcond :
      let P := typeIParamArray (d := d) q δ μ h δstar μstar hstar τ;
      (Function.Injective P.theta ∧ Function.Injective P.thetaStar) ∧
        (∀ k : Fin d, P.varphi k ≠ 0) ∧ (∀ k : Fin d, P.phi k ≠ 0)) :
    (typeIParamArray (d := d) q δ μ h δstar μstar hstar τ).IsAdmissible := by
  rcases hcond with ⟨⟨hinj, hinjs⟩, hφ, hϕ⟩
  rw [ParamArray.isAdmissible_def]
  refine ⟨⟨hinj, hinjs⟩, ⟨hφ, hϕ⟩,
    fun hd k ↦ typeIParamArray_varphi_cond_iii hd hq rfl hinj k,
    fun hd k ↦ typeIParamArray_phi_cond_iv hd hq rfl hinj k,
    ⟨q ^ 2 + (q ^ 2)⁻¹,
      fun i hi ↦ typeI_four_term_ratio hq i hi
        (sub_ne_zero.mpr (hinj.ne (Fin.ne_of_val_ne (by simp)))),
      fun i hi ↦ typeI_four_term_ratio hq i hi
        (sub_ne_zero.mpr (hinjs.ne (Fin.ne_of_val_ne (by simp))))⟩⟩

/-- Any parameter array $P$ of diameter $d \ge 3$ whose fundamental constant equals
$q^2 + (q^2)^{-1}$ for some $0 \neq q \in F$ with $q^4 \neq 1$ has Type $\mathrm{I}$. -/
theorem hasParamArrayType_typeI_of_fundConst_eq {P : ParamArray F d} (hd : 3 ≤ d)
    {q : F} (hq : q ≠ 0) (hq4 : q ^ 4 ≠ 1) (hβ : P.fundConst hd = q ^ 2 + (q ^ 2)⁻¹) :
    HasParamArrayType P .typeI := by
  have hq2 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq
  refine ⟨hd, fun h2 ↦ hq4 ?_, fun hm2 ↦ hq4 ?_⟩
  · have h1 : q ^ 2 = 1 := sub_eq_zero.mp <| sq_eq_zero_iff.mp <| by
      linear_combination q ^ 2 * (hβ.symm.trans h2) - mul_inv_cancel₀ hq2
    calc q ^ 4 = (q ^ 2) ^ 2 := by ring
      _ = 1 := by rw [h1]; norm_num
  · have hm1 : q ^ 2 = -1 := eq_neg_of_add_eq_zero_left <| sq_eq_zero_iff.mp <| by
      linear_combination q ^ 2 * (hβ.symm.trans hm2) - mul_inv_cancel₀ hq2
    calc q ^ 4 = (q ^ 2) ^ 2 := by ring
      _ = 1 := by rw [hm1]; norm_num

/-- Forward Type-$\mathrm{I}$ parameterization: for $d \ge 3$ and $0 \neq q \in F$ with
$q^4 \neq 1$, if `P := typeIParamArray q δ μ h δstar μstar hstar τ` has injective $\theta,
\theta^*$ and nonzero $\varphi, \phi$, then $P$ is admissible of Type $\mathrm{I}$ with
fundamental constant $\beta = q^2 + (q^2)^{-1}$. -/
theorem typeIParamArray_isAdmissible_and_typeI (hd : 3 ≤ d) {q : F} (hq : q ≠ 0)
    (hq4 : q ^ 4 ≠ 1) {δ μ h δstar μstar hstar τ : F}
    (hcond :
      let P := typeIParamArray (d := d) q δ μ h δstar μstar hstar τ;
      (Function.Injective P.theta ∧ Function.Injective P.thetaStar) ∧
        (∀ k : Fin d, P.varphi k ≠ 0) ∧ (∀ k : Fin d, P.phi k ≠ 0)) :
    let P := typeIParamArray (d := d) q δ μ h δstar μstar hstar τ
    P.IsAdmissible ∧ HasParamArrayType P .typeI ∧ P.fundConst hd = q ^ 2 + (q ^ 2)⁻¹ := by
  intro P
  have hP : P.IsAdmissible := isAdmissible_typeIParamArray hq hcond
  have hβ : P.fundConst hd = q ^ 2 + (q ^ 2)⁻¹ := by
    rw [ParamArray.fundConst_def]
    have hrat := typeI_four_term_ratio (d := d) hq (δ := δ) (μ := μ) (h := h) 0 (by omega)
      (sub_ne_zero.mpr (hcond.1.1.ne (Fin.ne_of_val_ne (by simp))))
    simp only [P, typeIParamArray_theta]
    simp only [zero_add] at hrat
    linear_combination hrat
  exact ⟨hP, hasParamArrayType_typeI_of_fundConst_eq hd hq hq4 hβ, hβ⟩

private lemma sq_sub_inv_sq_ne_zero {q : F} (hq : q ≠ 0) (hq4 : q ^ 4 ≠ 1) :
    q ^ 2 - (q ^ 2)⁻¹ ≠ 0 :=
  sub_ne_zero.mpr fun h1 ↦ hq4 <| by
    have hsq : (q ^ 2) ^ 2 = 1 := by
      linear_combination q ^ 2 * h1 + mul_inv_cancel₀ (pow_ne_zero 2 hq)
    simpa [← pow_mul] using hsq

private lemma typeI_seq_unique (hd : 2 ≤ d) {q : F} (hq : q ≠ 0) (hq4 : q ^ 4 ≠ 1)
    {δ₁ μ₁ h₁ δ₂ μ₂ h₂ : F}
    (heq : ∀ i : Fin (d + 1),
      δ₁ + μ₁ * q ^ (2 * (i : ℤ) - (d : ℤ)) + h₁ * q ^ ((d : ℤ) - 2 * (i : ℤ)) =
        δ₂ + μ₂ * q ^ (2 * (i : ℤ) - (d : ℤ)) + h₂ * q ^ ((d : ℤ) - 2 * (i : ℤ))) :
    δ₁ = δ₂ ∧ μ₁ = μ₂ ∧ h₁ = h₂ := by
  let w : F := q ^ 2
  have hw : w ≠ 0 := pow_ne_zero 2 hq
  have hw1 : w ≠ 1 := fun h1 ↦ hq4 (by calc q ^ 4 = w ^ 2 := by ring
    _ = 1 := by rw [h1, one_pow])
  have hww : w - w⁻¹ ≠ 0 := sq_sub_inv_sq_ne_zero hq hq4
  have h2ww : 2 - w - w⁻¹ ≠ 0 := fun h0 ↦ hw1 <| sub_eq_zero.mp <| sq_eq_zero_iff.mp <| by
    linear_combination -w * h0 - mul_inv_cancel₀ hw
  let Δδ : F := δ₁ - δ₂
  let a : F := (μ₁ - μ₂) * q ^ (-(d : ℤ))
  let b : F := (h₁ - h₂) * q ^ (d : ℤ)
  have e0 : Δδ + a + b = 0 := by
    have h0 := sub_eq_zero.mpr (heq ⟨0, by omega⟩)
    simp only [CharP.cast_eq_zero, mul_zero, zero_sub, sub_zero] at h0
    dsimp only [Δδ, a, b]; linear_combination h0
  have e1 : Δδ + a * w + b * w⁻¹ = 0 := by
    have h1 := sub_eq_zero.mpr (heq ⟨1, by omega⟩)
    simp only [Nat.cast_one,
      show q ^ (2 * (1 : ℤ) - (d : ℤ)) = q ^ (-(d : ℤ)) * w by
        rw [show 2 * (1 : ℤ) - (d : ℤ) = -(d : ℤ) + 2 by ring, zpow_add₀ hq, zpow_ofNat],
      show q ^ ((d : ℤ) - 2 * (1 : ℤ)) = q ^ (d : ℤ) * w⁻¹ by
        rw [show (d : ℤ) - 2 * (1 : ℤ) = (d : ℤ) - 2 by ring, zpow_sub₀ hq, zpow_ofNat,
          div_eq_mul_inv]] at h1
    dsimp only [Δδ, a, b]; linear_combination h1
  have e2 : Δδ + a * w ^ 2 + b * (w⁻¹) ^ 2 = 0 := by
    have h2 := sub_eq_zero.mpr (heq ⟨2, by omega⟩)
    simp only [Nat.cast_ofNat,
      show q ^ (2 * (2 : ℤ) - (d : ℤ)) = q ^ (-(d : ℤ)) * w ^ 2 by
        rw [show 2 * (2 : ℤ) - (d : ℤ) = -(d : ℤ) + 2 * 2 by ring, zpow_add₀ hq,
          zpow_two_mul_eq, zpow_ofNat],
      show q ^ ((d : ℤ) - 2 * (2 : ℤ)) = q ^ (d : ℤ) * (w⁻¹) ^ 2 by
        rw [show (d : ℤ) - 2 * (2 : ℤ) = (d : ℤ) - 2 * 2 by ring, zpow_sub₀ hq,
          zpow_two_mul_eq, zpow_ofNat, div_eq_mul_inv, inv_pow]] at h2
    dsimp only [Δδ, a, b]; linear_combination h2
  have hΔδ_mul : (2 - w - w⁻¹) * Δδ = 0 := by
    linear_combination e0 - (w + w⁻¹) * e1 + e2 + (a + b) * mul_inv_cancel₀ hw
  have hΔδ : Δδ = 0 := (mul_eq_zero.mp hΔδ_mul).resolve_left h2ww
  have ha_mul : (w - w⁻¹) * a = 0 := by linear_combination e1 - w⁻¹ * e0 - (1 - w⁻¹) * hΔδ
  have ha : a = 0 := (mul_eq_zero.mp ha_mul).resolve_left hww
  have hb : b = 0 := by linear_combination e0 - hΔδ - ha
  exact ⟨sub_eq_zero.mp hΔδ,
    sub_eq_zero.mp ((mul_eq_zero.mp ha).resolve_right (zpow_ne_zero _ hq)),
    sub_eq_zero.mp ((mul_eq_zero.mp hb).resolve_right (zpow_ne_zero _ hq))⟩

private lemma exists_typeI_seq_of_admissible {P : ParamArray F d} (hd : 3 ≤ d)
    {q : F} (hq : q ≠ 0) (hq4 : q ^ 4 ≠ 1) (hP : P.IsAdmissible)
    (hβ : P.fundConst hd = q ^ 2 + (q ^ 2)⁻¹) :
    ∃ δ μ h : F, ∀ i : Fin (d + 1),
      P.theta i = δ + μ * q ^ (2 * (i : ℤ) - (d : ℤ)) + h * q ^ ((d : ℤ) - 2 * (i : ℤ)) := by
  rcases hasParamArrayType_typeI_of_fundConst_eq hd hq hq4 hβ with ⟨_, hβ2, _⟩
  let w : F := q ^ 2
  have hw : w ≠ 0 := pow_ne_zero 2 hq
  have hww : w - w⁻¹ ≠ 0 := sq_sub_inv_sq_ne_zero hq hq4
  let δ : F := P.gamma hd / (2 - P.fundConst hd)
  let u : Fin (d + 1) → F := fun j ↦ P.theta j - δ
  have hδ : (2 - (w + w⁻¹)) * δ = P.gamma hd := by
    rw [← hβ]; exact mul_div_cancel₀ _ (sub_ne_zero.mpr hβ2.symm)
  have hu_rec : ∀ r : ℕ, (hr : r + 2 ≤ d) →
      u ⟨r + 2, by omega⟩ = (w + w⁻¹) * u ⟨r + 1, by omega⟩ - u ⟨r, by omega⟩ := fun r hr ↦ by
    have hθr := hP.isBetaGammaRecurrent_theta hd r hr
    rw [hβ] at hθr; dsimp only [u]; linear_combination hθr - hδ
  let c₁ : F := (u ⟨1, by omega⟩ - w⁻¹ * u 0) / (w - w⁻¹)
  let c₂ : F := (w * u 0 - u ⟨1, by omega⟩) / (w - w⁻¹)
  have hu_form : ∀ r : ℕ, (hr : r ≤ d) → u ⟨r, by omega⟩ = c₁ * w ^ r + c₂ * (w⁻¹) ^ r := by
    intro r
    induction r using Nat.strongRecOn with
    | ind r ih =>
      intro hr
      match r with
      | 0 =>
        have hsum : c₁ + c₂ = u 0 := by
          dsimp only [c₁, c₂]
          rw [← add_div, show u ⟨1, by omega⟩ - w⁻¹ * u 0 + (w * u 0 - u ⟨1, by omega⟩) =
            (w - w⁻¹) * u 0 by ring, mul_div_cancel_left₀ _ hww]
        simpa [show (⟨0, by omega⟩ : Fin (d + 1)) = 0 from rfl] using hsum.symm
      | 1 =>
        dsimp only [c₁, c₂]
        rw [pow_one, pow_one, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
          show (u ⟨1, by omega⟩ - w⁻¹ * u 0) * w + (w * u 0 - u ⟨1, by omega⟩) * w⁻¹ =
            (w - w⁻¹) * u ⟨1, by omega⟩ by
            linear_combination u 0 * mul_inv_cancel₀ hw - u 0 * inv_mul_cancel₀ hw,
          mul_div_cancel_left₀ _ hww]
      | r + 2 =>
        rw [hu_rec r (by omega), ih (r + 1) (by omega) (by omega), ih r (by omega) (by omega)]
        linear_combination (c₁ * w ^ r) * inv_mul_cancel₀ hw +
          (c₂ * (w⁻¹) ^ r) * mul_inv_cancel₀ hw
  refine ⟨δ, c₁ * q ^ (d : ℤ), c₂ * q ^ (-(d : ℤ)), fun i ↦ ?_⟩
  have hi := hu_form (i : ℕ) (Nat.le_of_lt_succ i.isLt)
  dsimp only [u] at hi
  rw [Fin.eta, show w ^ (i : ℕ) = q ^ (d : ℤ) * q ^ (2 * (i : ℤ) - (d : ℤ)) by
      rw [← zpow_add₀ hq, show (d : ℤ) + (2 * (i : ℤ) - (d : ℤ)) = 2 * (i : ℤ) by ring,
        zpow_mul, zpow_ofNat, zpow_natCast],
    show (w⁻¹) ^ (i : ℕ) = q ^ (-(d : ℤ)) * q ^ ((d : ℤ) - 2 * (i : ℤ)) by
      rw [← zpow_add₀ hq, show -(d : ℤ) + ((d : ℤ) - 2 * (i : ℤ)) = -(2 * (i : ℤ)) by ring,
        zpow_neg, zpow_mul, zpow_ofNat, zpow_natCast, inv_pow]] at hi
  linear_combination hi

/-- Converse and uniqueness of the Type-$\mathrm{I}$ parameterization: if $P$ is an admissible
parameter array of diameter $d \ge 3$ and Type $\mathrm{I}$ with fundamental constant
$\beta = q^2 + (q^2)^{-1}$ ($q \neq 0$), then there exists a unique seven-tuple
$(\delta, \mu, h, \delta^*, \mu^*, h^*, \tau) \in F^7$ representing $P$ as `typeIParamArray`. -/
theorem existsUnique_typeIParamArray {P : ParamArray F d} (hd : 3 ≤ d) {q : F} (hq : q ≠ 0)
    (hP : P.IsAdmissible) (hT : HasParamArrayType P .typeI)
    (hβ : P.fundConst hd = q ^ 2 + (q ^ 2)⁻¹) :
    ∃! s : F × F × F × F × F × F × F,
      P = typeIParamArray q s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2.1
        s.2.2.2.2.2.2 := by
  have hq4 : q ^ 4 ≠ 1 := (typeI_q_pow_ne_one_of_fundConst_eq hP hT hq hβ).1
  obtain ⟨δ, μ, h, hθ⟩ := exists_typeI_seq_of_admissible hd hq hq4 hP hβ
  obtain ⟨δstar, μstar, hstar, hθs_dual⟩ :=
    exists_typeI_seq_of_admissible hd hq hq4 hP.dual ((hP.dual_fundConst hd).trans hβ)
  have hθs : ∀ i : Fin (d + 1), P.thetaStar i =
      δstar + μstar * q ^ (2 * (i : ℤ) - (d : ℤ)) + hstar * q ^ ((d : ℤ) - 2 * (i : ℤ)) :=
    fun i ↦ by simpa [ParamArray.dual_def] using hθs_dual i
  rcases rstTypeI_denom_ne_zero hP hT hd hq hβ with ⟨hq1, -, hqd, -⟩
  have hpref_ne : (q - q⁻¹) * (q ^ (d : ℤ) - q ^ (-(d : ℤ))) ≠ 0 := mul_ne_zero hq1 hqd
  let τ : F :=
    P.varphi ⟨0, by omega⟩ / ((q - q⁻¹) * (q ^ (d : ℤ) - q ^ (-(d : ℤ)))) +
      μ * μstar * q ^ (1 - (d : ℤ)) + h * hstar * q ^ ((d : ℤ) - 1)
  let Q := typeIParamArray (d := d) q δ μ h δstar μstar hstar τ
  have hPQ_θ : P.theta = Q.theta := funext hθ
  have hPQ_θs : P.thetaStar = Q.thetaStar := funext hθs
  have hinjQ : Function.Injective Q.theta := hPQ_θ ▸ hP.1.1
  have hφ0 : P.varphi ⟨0, by omega⟩ = Q.varphi ⟨0, by omega⟩ := by
    dsimp only [Q, τ]; rw [typeIParamArray_varphi]; dsimp only
    simp only [CharP.cast_eq_zero, zero_add, zpow_one, zpow_neg_one,
      show (d : ℤ) - 1 + 1 = (d : ℤ) by ring, show 1 - (d : ℤ) - 1 = -(d : ℤ) by ring,
      show 2 * (1 : ℤ) - (d : ℤ) - 1 = 1 - (d : ℤ) by ring,
      show (d : ℤ) - 2 * (1 : ℤ) + 1 = (d : ℤ) - 1 by ring]
    rw [show P.varphi ⟨0, by omega⟩ / ((q - q⁻¹) * (q ^ (d : ℤ) - q ^ (-(d : ℤ)))) +
        μ * μstar * q ^ (1 - (d : ℤ)) + h * hstar * q ^ ((d : ℤ) - 1) -
        μ * μstar * q ^ (1 - (d : ℤ)) - h * hstar * q ^ ((d : ℤ) - 1) =
      P.varphi ⟨0, by omega⟩ / ((q - q⁻¹) * (q ^ (d : ℤ) - q ^ (-(d : ℤ)))) by ring,
      mul_div_cancel₀ _ hpref_ne]
  have hd1 : 1 ≤ d := by omega
  have hPQ : P = Q :=
    ParamArray.eq_of_varphi_zero_eq hd1 (hP.2.2.1 hd1) (hP.2.2.2.1 hd1)
      (typeIParamArray_varphi_cond_iii hd1 hq rfl hinjQ)
      (typeIParamArray_phi_cond_iv hd1 hq rfl hinjQ) hPQ_θ hPQ_θs hφ0
  refine ⟨(δ, μ, h, δstar, μstar, hstar, τ), hPQ, ?_⟩
  rintro ⟨δ', μ', h', δstar', μstar', hstar', τ'⟩ hPQ'
  rcases typeI_seq_unique (d := d) (by omega) hq hq4 (fun i ↦ by
    simpa [Q] using congr_fun (congrArg ParamArray.theta (hPQ'.symm.trans hPQ)) i) with
    ⟨rfl, rfl, rfl⟩
  rcases typeI_seq_unique (d := d) (by omega) hq hq4 (fun i ↦ by
    simpa [Q] using congr_fun (congrArg ParamArray.thetaStar (hPQ'.symm.trans hPQ)) i) with
    ⟨rfl, rfl, rfl⟩
  have heq_φ0 := congr_fun (congrArg ParamArray.varphi (hPQ'.symm.trans hPQ)) ⟨0, by omega⟩
  simp only [Q, typeIParamArray_varphi, CharP.cast_eq_zero, zero_add, zpow_one, zpow_neg_one,
    show (d : ℤ) - 1 + 1 = (d : ℤ) by ring, show 1 - (d : ℤ) - 1 = -(d : ℤ) by ring] at heq_φ0
  have hτ : τ' = τ := by linear_combination mul_left_cancel₀ hpref_ne heq_φ0
  subst hτ; rfl

end TypeIParamArray

section BasicSequenceAndConditions

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] {d : ℕ}
  {P P' : ParamArray F d} {Φ : LeonardSys F V d} {q δ μ h δstar μstar hstar τ : F}

/-- Predicate stating that $(\delta, \mu, h, \delta^*, \mu^*, h^*, \tau)$ is the basic sequence of
an admissible Type-$\mathrm{I}$ parameter array $P$ of diameter $d \ge 3$ with respect to
$0 \neq q \in F$ ($q^4 \neq 1$). -/
def IsTypeIBasicSeq {d : ℕ} (P : ParamArray F d) (q δ μ h δstar μstar hstar τ : F) : Prop :=
  3 ≤ d ∧ q ≠ 0 ∧ q ^ 4 ≠ 1 ∧ P.IsAdmissible ∧ P = typeIParamArray q δ μ h δstar μstar hstar τ

/-- Definitional expansion of `IsTypeIBasicSeq`. -/
theorem isTypeIBasicSeq_def (P : ParamArray F d) (q δ μ h δstar μstar hstar τ : F) :
    IsTypeIBasicSeq P q δ μ h δstar μstar hstar τ ↔
      3 ≤ d ∧ q ≠ 0 ∧ q ^ 4 ≠ 1 ∧ P.IsAdmissible ∧
        P = typeIParamArray q δ μ h δstar μstar hstar τ := Iff.rfl

/-- Diameter bound $3 \le d$ from `IsTypeIBasicSeq`. -/
theorem IsTypeIBasicSeq.three_le (hseq : IsTypeIBasicSeq P q δ μ h δstar μstar hstar τ) : 3 ≤ d :=
  hseq.1

/-- Nonvanishing $q \neq 0$ from `IsTypeIBasicSeq`. -/
theorem IsTypeIBasicSeq.q_ne_zero (hseq : IsTypeIBasicSeq P q δ μ h δstar μstar hstar τ) :
    q ≠ 0 := hseq.2.1

/-- Fourth-root exclusion $q^4 \neq 1$ from `IsTypeIBasicSeq`. -/
theorem IsTypeIBasicSeq.q_pow_four_ne_one (hseq : IsTypeIBasicSeq P q δ μ h δstar μstar hstar τ) :
    q ^ 4 ≠ 1 := hseq.2.2.1

/-- Admissibility projection `P.IsAdmissible` from `IsTypeIBasicSeq`. -/
theorem IsTypeIBasicSeq.isAdmissible (hseq : IsTypeIBasicSeq P q δ μ h δstar μstar hstar τ) :
    P.IsAdmissible := hseq.2.2.2.1

/-- Parameter-array equation from `IsTypeIBasicSeq`. -/
theorem IsTypeIBasicSeq.paramArray_eq (hseq : IsTypeIBasicSeq P q δ μ h δstar μstar hstar τ) :
    P = typeIParamArray q δ μ h δstar μstar hstar τ := hseq.2.2.2.2

/-- Fundamental constant $\beta = q^2 + (q^2)^{-1}$ from `IsTypeIBasicSeq`. -/
theorem IsTypeIBasicSeq.fundConst_eq (hseq : IsTypeIBasicSeq P q δ μ h δstar μstar hstar τ)
    (hd : 3 ≤ d) : P.fundConst hd = q ^ 2 + (q ^ 2)⁻¹ := by
  have hcond : (Function.Injective P.theta ∧ Function.Injective P.thetaStar) ∧
      (∀ k : Fin d, P.varphi k ≠ 0) ∧ (∀ k : Fin d, P.phi k ≠ 0) :=
    ⟨hseq.isAdmissible.1, hseq.isAdmissible.2.1⟩
  rw [hseq.paramArray_eq] at hcond ⊢
  exact (typeIParamArray_isAdmissible_and_typeI hd hseq.q_ne_zero hseq.q_pow_four_ne_one
    hcond).2.2

/-- Type-$\mathrm{I}$ classification `HasParamArrayType P .typeI` from `IsTypeIBasicSeq`. -/
theorem IsTypeIBasicSeq.hasParamArrayType (hseq : IsTypeIBasicSeq P q δ μ h δstar μstar hstar τ) :
    HasParamArrayType P .typeI :=
  hasParamArrayType_typeI_of_fundConst_eq hseq.three_le hseq.q_ne_zero hseq.q_pow_four_ne_one
    (hseq.fundConst_eq hseq.three_le)

/-- Uniqueness of the basic sequence of $P$ with respect to $q$. -/
theorem IsTypeIBasicSeq.eq
    {δ₁ μ₁ h₁ δstar₁ μstar₁ hstar₁ τ₁ δ₂ μ₂ h₂ δstar₂ μstar₂ hstar₂ τ₂ : F}
    (hseq₁ : IsTypeIBasicSeq P q δ₁ μ₁ h₁ δstar₁ μstar₁ hstar₁ τ₁)
    (hseq₂ : IsTypeIBasicSeq P q δ₂ μ₂ h₂ δstar₂ μstar₂ hstar₂ τ₂) :
    δ₁ = δ₂ ∧ μ₁ = μ₂ ∧ h₁ = h₂ ∧ δstar₁ = δstar₂ ∧ μstar₁ = μstar₂ ∧
      hstar₁ = hstar₂ ∧ τ₁ = τ₂ := by
  have hunique := existsUnique_typeIParamArray hseq₁.three_le hseq₁.q_ne_zero hseq₁.isAdmissible
    hseq₁.hasParamArrayType (hseq₁.fundConst_eq hseq₁.three_le)
  let s₁ : F × F × F × F × F × F × F := (δ₁, μ₁, h₁, δstar₁, μstar₁, hstar₁, τ₁)
  let s₂ : F × F × F × F × F × F × F := (δ₂, μ₂, h₂, δstar₂, μstar₂, hstar₂, τ₂)
  simpa only [s₁, s₂, Prod.mk.injEq] using
    (hunique.unique hseq₁.paramArray_eq hseq₂.paramArray_eq : s₁ = s₂)

/-- Every admissible Type-$\mathrm{I}$ parameter array $P$ of diameter $d \ge 3$ with
$\beta = q^2 + (q^2)^{-1}$ ($q \neq 0$) admits a basic sequence with respect to $q$. -/
theorem exists_isTypeIBasicSeq (hd : 3 ≤ d) (hq : q ≠ 0) (hP : P.IsAdmissible)
    (hT : HasParamArrayType P .typeI) (hβ : P.fundConst hd = q ^ 2 + (q ^ 2)⁻¹) :
    ∃ δ μ h δstar μstar hstar τ : F, IsTypeIBasicSeq P q δ μ h δstar μstar hstar τ := by
  obtain ⟨⟨δ, μ, h, δstar, μstar, hstar, τ⟩, hPQ, -⟩ :=
    existsUnique_typeIParamArray hd hq hP hT hβ
  exact ⟨δ, μ, h, δstar, μstar, hstar, τ, hd, hq,
    (typeI_q_pow_ne_one_of_fundConst_eq hP hT hq hβ).1, hP, hPQ⟩

/-- Two parameter arrays having Type-$\mathrm{I}$ basic sequences with respect to $q$ and sharing
$\theta^*$ have identical dual basic variables $(\delta^*, \mu^*, h^*)$. -/
theorem IsTypeIBasicSeq.star_eq_of_thetaStar_eq {δ' μ' h' δstar' μstar' hstar' τ' : F}
    (hseq : IsTypeIBasicSeq P q δ μ h δstar μstar hstar τ)
    (hseq' : IsTypeIBasicSeq P' q δ' μ' h' δstar' μstar' hstar' τ')
    (hθs : P'.thetaStar = P.thetaStar) :
    δstar' = δstar ∧ μstar' = μstar ∧ hstar' = hstar := by
  refine typeI_seq_unique (d := d) (by have := hseq.three_le; omega)
    hseq.q_ne_zero hseq.q_pow_four_ne_one fun i ↦ ?_
  have hi := congr_fun hθs i
  rwa [hseq'.paramArray_eq, hseq.paramArray_eq, typeIParamArray_thetaStar,
    typeIParamArray_thetaStar] at hi

/-- If $P$ has basic sequence $(\delta, \mu, h, \delta^*, \mu^*, h^*, \tau)$ with respect to $q$
and $P'$ is an admissible parameter array with $P'.\theta^* = P.\theta^*$, then $P'$ admits a
basic sequence $(\delta', \mu', h', \delta^*, \mu^*, h^*, \tau')$ with respect to $q$. -/
theorem IsTypeIBasicSeq.exists_of_thetaStar_eq
    (hseq : IsTypeIBasicSeq P q δ μ h δstar μstar hstar τ)
    (hP' : P'.IsAdmissible) (hθs : P'.thetaStar = P.thetaStar) :
    ∃ δ' μ' h' τ' : F, IsTypeIBasicSeq P' q δ' μ' h' δstar μstar hstar τ' := by
  have hd := hseq.three_le
  have hT' : HasParamArrayType P' .typeI :=
    (hasParamArrayType_iff_of_thetaStar_eq hseq.isAdmissible hP' hθs .typeI).mp
      hseq.hasParamArrayType
  have hβ' : P'.fundConst hd = q ^ 2 + (q ^ 2)⁻¹ :=
    (fundConst_eq_of_thetaStar_eq hseq.isAdmissible hP' hθs hd).symm.trans (hseq.fundConst_eq hd)
  obtain ⟨δ', μ', h', δstar', μstar', hstar', τ', hseq'⟩ :=
    exists_isTypeIBasicSeq hd hseq.q_ne_zero hP' hT' hβ'
  rcases hseq.star_eq_of_thetaStar_eq hseq' hθs with ⟨rfl, rfl, rfl⟩
  exact ⟨δ', μ', h', τ', hseq'⟩

/-- Predicate stating that $(\delta, \mu, h, \delta^*, \mu^*, h^*, \tau)$ is the basic sequence of
a Leonard system $\Phi$ over $F$ with respect to $q$, defined via its parameter array. -/
def IsLeonardSysTypeIBasicSeq {d : ℕ} (Φ : LeonardSys F V d)
    (q δ μ h δstar μstar hstar τ : F) : Prop :=
  IsTypeIBasicSeq Φ.paramArray q δ μ h δstar μstar hstar τ

/-- Definitional expansion of `IsLeonardSysTypeIBasicSeq`. -/
theorem isLeonardSysTypeIBasicSeq_def (Φ : LeonardSys F V d) (q δ μ h δstar μstar hstar τ : F) :
    IsLeonardSysTypeIBasicSeq Φ q δ μ h δstar μstar hstar τ ↔
      IsTypeIBasicSeq Φ.paramArray q δ μ h δstar μstar hstar τ := Iff.rfl

/-- Diameter bound $3 \le d$ from `IsLeonardSysTypeIBasicSeq`. -/
theorem IsLeonardSysTypeIBasicSeq.three_le
    (hΦ : IsLeonardSysTypeIBasicSeq Φ q δ μ h δstar μstar hstar τ) : 3 ≤ d :=
  IsTypeIBasicSeq.three_le hΦ

/-- Nonvanishing $q \neq 0$ from `IsLeonardSysTypeIBasicSeq`. -/
theorem IsLeonardSysTypeIBasicSeq.q_ne_zero
    (hΦ : IsLeonardSysTypeIBasicSeq Φ q δ μ h δstar μstar hstar τ) : q ≠ 0 :=
  IsTypeIBasicSeq.q_ne_zero hΦ

/-- Fourth-root exclusion $q^4 \neq 1$ from `IsLeonardSysTypeIBasicSeq`. -/
theorem IsLeonardSysTypeIBasicSeq.q_pow_four_ne_one
    (hΦ : IsLeonardSysTypeIBasicSeq Φ q δ μ h δstar μstar hstar τ) : q ^ 4 ≠ 1 :=
  IsTypeIBasicSeq.q_pow_four_ne_one hΦ

/-- Parameter-array equation from `IsLeonardSysTypeIBasicSeq`. -/
theorem IsLeonardSysTypeIBasicSeq.paramArray_eq
    (hΦ : IsLeonardSysTypeIBasicSeq Φ q δ μ h δstar μstar hstar τ) :
    Φ.paramArray = typeIParamArray q δ μ h δstar μstar hstar τ :=
  IsTypeIBasicSeq.paramArray_eq hΦ

/-- Fundamental constant $\beta = q^2 + (q^2)^{-1}$ from `IsLeonardSysTypeIBasicSeq`. -/
theorem IsLeonardSysTypeIBasicSeq.fundConst_eq
    (hΦ : IsLeonardSysTypeIBasicSeq Φ q δ μ h δstar μstar hstar τ) (hd : 3 ≤ d) :
    Φ.fundConst hd = q ^ 2 + (q ^ 2)⁻¹ := by
  rw [LeonardSys.fundConst_def]; exact IsTypeIBasicSeq.fundConst_eq hΦ hd

/-- Type-$\mathrm{I}$ classification from `IsLeonardSysTypeIBasicSeq`. -/
theorem IsLeonardSysTypeIBasicSeq.hasLeonardSysType
    (hΦ : IsLeonardSysTypeIBasicSeq Φ q δ μ h δstar μstar hstar τ) :
    HasLeonardSysType Φ .typeI := IsTypeIBasicSeq.hasParamArrayType hΦ

/-- Uniqueness of the basic sequence of $\Phi$ with respect to $q$. -/
theorem IsLeonardSysTypeIBasicSeq.eq
    {δ₁ μ₁ h₁ δstar₁ μstar₁ hstar₁ τ₁ δ₂ μ₂ h₂ δstar₂ μstar₂ hstar₂ τ₂ : F}
    (hseq₁ : IsLeonardSysTypeIBasicSeq Φ q δ₁ μ₁ h₁ δstar₁ μstar₁ hstar₁ τ₁)
    (hseq₂ : IsLeonardSysTypeIBasicSeq Φ q δ₂ μ₂ h₂ δstar₂ μstar₂ hstar₂ τ₂) :
    δ₁ = δ₂ ∧ μ₁ = μ₂ ∧ h₁ = h₂ ∧ δstar₁ = δstar₂ ∧ μstar₁ = μstar₂ ∧
      hstar₁ = hstar₂ ∧ τ₁ = τ₂ := IsTypeIBasicSeq.eq hseq₁ hseq₂

/-- Every Type-$\mathrm{I}$ Leonard system $\Phi$ of diameter $d \ge 3$ with
$\beta = q^2 + (q^2)^{-1}$ ($q \neq 0$) admits a basic sequence with respect to $q$. -/
theorem exists_isLeonardSysTypeIBasicSeq (hd : 3 ≤ d) (hq : q ≠ 0)
    (hT : HasLeonardSysType Φ .typeI) (hβ : Φ.fundConst hd = q ^ 2 + (q ^ 2)⁻¹) :
    ∃ δ μ h δstar μstar hstar τ : F,
      IsLeonardSysTypeIBasicSeq Φ q δ μ h δstar μstar hstar τ :=
  exists_isTypeIBasicSeq hd hq Φ.isAdmissible_paramArray hT (by rwa [← LeonardSys.fundConst_def])

/-- Leonard systems sharing $\theta^*$ and having Type-$\mathrm{I}$ basic sequences with respect
to $q$ share the same dual basic variables $(\delta^*, \mu^*, h^*)$. -/
theorem IsLeonardSysTypeIBasicSeq.star_eq_of_thetaStar_eq {V' : Type*} [AddCommGroup V']
    [Module F V'] {Φ' : LeonardSys F V' d} {δ' μ' h' δstar' μstar' hstar' τ' : F}
    (hΦ : IsLeonardSysTypeIBasicSeq Φ q δ μ h δstar μstar hstar τ)
    (hΦ' : IsLeonardSysTypeIBasicSeq Φ' q δ' μ' h' δstar' μstar' hstar' τ')
    (hθs : Φ'.thetaStar = Φ.thetaStar) :
    δstar' = δstar ∧ μstar' = μstar ∧ hstar' = hstar :=
  IsTypeIBasicSeq.star_eq_of_thetaStar_eq hΦ hΦ'
    (by rw [Φ'.paramArray_thetaStar, Φ.paramArray_thetaStar, hθs])

/-- If $\Phi$ has Type-$\mathrm{I}$ basic sequence $(\delta, \mu, h, \delta^*, \mu^*, h^*, \tau)$
with respect to $q$ and $\Phi'$ shares $\theta^*$ with $\Phi$, then $\Phi'$ admits a basic
sequence with respect to $q$ sharing $(\delta^*, \mu^*, h^*)$. -/
theorem IsLeonardSysTypeIBasicSeq.exists_of_thetaStar_eq {V' : Type*} [AddCommGroup V']
    [Module F V'] {Φ' : LeonardSys F V' d}
    (hΦ : IsLeonardSysTypeIBasicSeq Φ q δ μ h δstar μstar hstar τ)
    (hθs : Φ'.thetaStar = Φ.thetaStar) :
    ∃ δ' μ' h' τ' : F, IsLeonardSysTypeIBasicSeq Φ' q δ' μ' h' δstar μstar hstar τ' :=
  IsTypeIBasicSeq.exists_of_thetaStar_eq hΦ Φ'.isAdmissible_paramArray
    (by rw [Φ'.paramArray_thetaStar, Φ.paramArray_thetaStar, hθs])

private lemma q_zpow_sub_neg_eq_zero_iff (hq : q ≠ 0) (i : ℕ) :
    q ^ (i : ℤ) - q ^ (-(i : ℤ)) = 0 ↔ q ^ (2 * i) = 1 := by
  have hqi : q ^ i ≠ 0 := pow_ne_zero i hq
  rw [zpow_natCast, zpow_neg, zpow_natCast, sub_eq_zero]
  refine ⟨fun heq ↦ ?_, fun h2i ↦ mul_left_cancel₀ hqi ?_⟩
  · calc q ^ (2 * i) = q ^ i * q ^ i := by rw [two_mul, pow_add]
      _ = q ^ i * (q ^ i)⁻¹ := by rw [← heq]
      _ = 1 := mul_inv_cancel₀ hqi
  · rw [mul_inv_cancel₀ hqi, ← pow_add, ← two_mul, h2i]

private lemma typeI_seq_injective_iff (hq : q ≠ 0) (δ μ h : F)
    (hq_pow : ∀ i : ℕ, 1 ≤ i → i ≤ d → q ^ (2 * i) ≠ 1) :
    Function.Injective
        (fun i : Fin (d + 1) ↦
          δ + μ * q ^ (2 * (i : ℤ) - (d : ℤ)) + h * q ^ ((d : ℤ) - 2 * (i : ℤ))) ↔
      ∀ s : ℤ, 1 - (d : ℤ) ≤ s → s ≤ (d : ℤ) - 1 → μ ≠ h * q ^ (2 * s) := by
  constructor
  · intro hinj s hs1 hs2 hμ
    let N : ℕ := ((d : ℤ) - s).toNat
    have hN_cast : (N : ℤ) = (d : ℤ) - s := Int.toNat_of_nonneg (by omega)
    obtain ⟨j₁, j₂, hj_ne, hj_sum⟩ :
        ∃ j₁ j₂ : Fin (d + 1), j₁ ≠ j₂ ∧ (j₁ : ℤ) + (j₂ : ℤ) = (d : ℤ) - s := by
      by_cases hNd : N ≤ d
      · exact ⟨⟨0, by omega⟩, ⟨N, by omega⟩, Fin.ne_of_val_ne (by simp; omega),
          by simp [hN_cast]⟩
      · exact ⟨⟨N - d, by omega⟩, ⟨d, by omega⟩, Fin.ne_of_val_ne (by simp; omega),
          by simp only; omega⟩
    have hsub := typeI_seq_sub (d := d) hq δ μ h (j₁ : ℤ) (j₂ : ℤ)
    have hsec : μ * q ^ ((j₁ : ℤ) + (j₂ : ℤ) - (d : ℤ)) -
        h * q ^ ((d : ℤ) - (j₁ : ℤ) - (j₂ : ℤ)) = 0 := by
      rw [show (j₁ : ℤ) + (j₂ : ℤ) - (d : ℤ) = -s by omega,
        show (d : ℤ) - (j₁ : ℤ) - (j₂ : ℤ) = s by omega,
        hμ, mul_assoc, ← zpow_add₀ hq, show 2 * s + -s = s by ring, sub_self]
    rw [hsec, mul_zero] at hsub
    exact hj_ne (hinj (sub_eq_zero.mp hsub))
  · intro hμ j₁ j₂ heq
    by_contra hj_ne
    have hfac1 : q ^ ((j₁ : ℤ) - (j₂ : ℤ)) - q ^ ((j₂ : ℤ) - (j₁ : ℤ)) ≠ 0 := by
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne (Ne.symm hj_ne)) with hlt | hlt
      · let r : ℕ := (j₁ : ℕ) - (j₂ : ℕ)
        rw [show (j₁ : ℤ) - (j₂ : ℤ) = (r : ℤ) by omega,
          show (j₂ : ℤ) - (j₁ : ℤ) = -(r : ℤ) by omega]
        exact fun h0 ↦ hq_pow r (by omega) (by omega) ((q_zpow_sub_neg_eq_zero_iff hq r).mp h0)
      · let r : ℕ := (j₂ : ℕ) - (j₁ : ℕ)
        rw [show (j₁ : ℤ) - (j₂ : ℤ) = -(r : ℤ) by omega,
          show (j₂ : ℤ) - (j₁ : ℤ) = (r : ℤ) by omega,
          show q ^ (-(r : ℤ)) - q ^ (r : ℤ) = -(q ^ (r : ℤ) - q ^ (-(r : ℤ))) by ring,
          neg_ne_zero]
        exact fun h0 ↦ hq_pow r (by omega) (by omega) ((q_zpow_sub_neg_eq_zero_iff hq r).mp h0)
    let s : ℤ := (d : ℤ) - (j₁ : ℤ) - (j₂ : ℤ)
    have hval_ne : (j₁ : ℕ) ≠ (j₂ : ℕ) := Fin.val_ne_of_ne hj_ne
    have hfac2 : μ * q ^ ((j₁ : ℤ) + (j₂ : ℤ) - (d : ℤ)) -
        h * q ^ ((d : ℤ) - (j₁ : ℤ) - (j₂ : ℤ)) ≠ 0 := fun h0 ↦ by
      apply hμ s (by omega) (by omega)
      rw [show (j₁ : ℤ) + (j₂ : ℤ) - (d : ℤ) = -s by omega,
        show (d : ℤ) - (j₁ : ℤ) - (j₂ : ℤ) = s from rfl, sub_eq_zero] at h0
      calc μ = μ * q ^ (-s) * q ^ s := by
            rw [mul_assoc, ← zpow_add₀ hq, neg_add_cancel, zpow_zero, mul_one]
        _ = h * q ^ s * q ^ s := by rw [h0]
        _ = h * q ^ (2 * s) := by rw [mul_assoc, ← zpow_add₀ hq, ← two_mul]
    have hprod := typeI_seq_sub (d := d) hq δ μ h (j₁ : ℤ) (j₂ : ℤ)
    rw [sub_eq_zero.mpr heq] at hprod
    exact mul_ne_zero hfac1 hfac2 hprod.symm

private lemma typeI_splitFactor_ne_zero (hq : q ≠ 0)
    (hq_pow : ∀ i : ℕ, 1 ≤ i → i ≤ d → q ^ (2 * i) ≠ 1) {a b τ : F}
    (hτ : ∀ i : ℕ, 1 ≤ i → i ≤ d →
      τ ≠ a * q ^ (2 * (i : ℤ) - (d : ℤ) - 1) + b * q ^ ((d : ℤ) - 2 * (i : ℤ) + 1))
    (k : Fin d) :
    let i : ℤ := (k : ℕ) + 1
    (q ^ i - q ^ (-i)) * (q ^ ((d : ℤ) - i + 1) - q ^ (i - (d : ℤ) - 1)) *
      (τ - a * q ^ (2 * i - (d : ℤ) - 1) - b * q ^ ((d : ℤ) - 2 * i + 1)) ≠ 0 := by
  let i_nat : ℕ := (k : ℕ) + 1
  let r : ℕ := d - (k : ℕ)
  have hf1 : q ^ ((k : ℕ) + 1 : ℤ) - q ^ (-((k : ℕ) + 1 : ℤ)) ≠ 0 := by
    simpa [i_nat] using fun h0 ↦ hq_pow i_nat (by omega) (by omega)
      ((q_zpow_sub_neg_eq_zero_iff hq i_nat).mp h0)
  have hf2 : q ^ ((d : ℤ) - ((k : ℕ) + 1 : ℤ) + 1) -
      q ^ (((k : ℕ) + 1 : ℤ) - (d : ℤ) - 1) ≠ 0 := by
    rw [show (d : ℤ) - ((k : ℕ) + 1 : ℤ) + 1 = (r : ℤ) by omega,
      show ((k : ℕ) + 1 : ℤ) - (d : ℤ) - 1 = -(r : ℤ) by omega]
    exact fun h0 ↦ hq_pow r (by omega) (by omega) ((q_zpow_sub_neg_eq_zero_iff hq r).mp h0)
  have hf3 : τ - a * q ^ (2 * ((k : ℕ) + 1 : ℤ) - (d : ℤ) - 1) -
      b * q ^ ((d : ℤ) - 2 * ((k : ℕ) + 1 : ℤ) + 1) ≠ 0 := fun h0 ↦ by
    apply hτ i_nat (by omega) (by omega)
    rw [show (i_nat : ℤ) = (k : ℕ) + 1 by push_cast [i_nat]; rfl]; linear_combination h0
  exact mul_ne_zero (mul_ne_zero hf1 hf2) hf3

/-- Necessary and sufficient scalar conditions for `typeIParamArray` ($q \neq 0$) to have
injective eigenvalue sequences $\theta, \theta^*$ and nowhere-vanishing split sequences
$\varphi, \phi$. -/
theorem typeIParamArray_injective_and_ne_zero_iff (hq : q ≠ 0) (δ μ h δstar μstar hstar τ : F) :
    (let P := typeIParamArray (d := d) q δ μ h δstar μstar hstar τ;
      (Function.Injective P.theta ∧ Function.Injective P.thetaStar) ∧
        (∀ k : Fin d, P.varphi k ≠ 0) ∧ (∀ k : Fin d, P.phi k ≠ 0)) ↔
      (∀ i : ℕ, 1 ≤ i → i ≤ d → q ^ (2 * i) ≠ 1) ∧
        (∀ i : ℤ, 1 - (d : ℤ) ≤ i → i ≤ (d : ℤ) - 1 → μ ≠ h * q ^ (2 * i)) ∧
        (∀ i : ℤ, 1 - (d : ℤ) ≤ i → i ≤ (d : ℤ) - 1 → μstar ≠ hstar * q ^ (2 * i)) ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ d →
          τ ≠ μ * μstar * q ^ (2 * (i : ℤ) - (d : ℤ) - 1) +
            h * hstar * q ^ ((d : ℤ) - 2 * (i : ℤ) + 1)) ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ d →
          τ ≠ h * μstar * q ^ (2 * (i : ℤ) - (d : ℤ) - 1) +
            μ * hstar * q ^ ((d : ℤ) - 2 * (i : ℤ) + 1)) := by
  constructor
  · rintro ⟨⟨hinj, hinjs⟩, hφ, hϕ⟩
    have hq_pow : ∀ i : ℕ, 1 ≤ i → i ≤ d → q ^ (2 * i) ≠ 1 := fun i hi1 hid h2i ↦ by
      have h0 : q ^ (i : ℤ) - q ^ (-(i : ℤ)) = 0 := (q_zpow_sub_neg_eq_zero_iff hq i).mpr h2i
      have hsub := typeIParamArray_theta_sub (d := d) hq δ μ h δstar μstar hstar τ ⟨i, by omega⟩ 0
      simp only [Fin.val_zero, CharP.cast_eq_zero, sub_zero, zero_sub, h0, zero_mul] at hsub
      exact absurd (congrArg Fin.val (hinj (sub_eq_zero.mp hsub))) (by simp; omega)
    refine ⟨hq_pow,
      (typeI_seq_injective_iff hq δ μ h hq_pow).mp hinj,
      (typeI_seq_injective_iff hq δstar μstar hstar hq_pow).mp hinjs,
      fun i hi1 hid hτ ↦ hφ ⟨i - 1, by omega⟩ ?_,
      fun i hi1 hid hτ ↦ hϕ ⟨i - 1, by omega⟩ ?_⟩
    · rw [typeIParamArray_varphi]; dsimp only
      rw [show (((i - 1 : ℕ) : ℕ) : ℤ) + 1 = (i : ℤ) by omega, hτ]; ring
    · rw [typeIParamArray_phi]; dsimp only
      rw [show (((i - 1 : ℕ) : ℕ) : ℤ) + 1 = (i : ℤ) by omega, hτ]; ring
  · rintro ⟨hq_pow, hμ, hμs, hτ1, hτ2⟩
    exact ⟨⟨(typeI_seq_injective_iff hq δ μ h hq_pow).mpr hμ,
      (typeI_seq_injective_iff hq δstar μstar hstar hq_pow).mpr hμs⟩,
      typeI_splitFactor_ne_zero hq hq_pow hτ1,
      typeI_splitFactor_ne_zero hq hq_pow hτ2⟩

/-- Admissibility of `typeIParamArray` ($q \neq 0$) is equivalent to the five scalar nondegeneracy
conditions on $(q, \mu, h, \mu^*, h^*, \tau)$. -/
theorem isAdmissible_typeIParamArray_iff (hq : q ≠ 0) (δ μ h δstar μstar hstar τ : F) :
    (typeIParamArray (d := d) q δ μ h δstar μstar hstar τ).IsAdmissible ↔
      (∀ i : ℕ, 1 ≤ i → i ≤ d → q ^ (2 * i) ≠ 1) ∧
        (∀ i : ℤ, 1 - (d : ℤ) ≤ i → i ≤ (d : ℤ) - 1 → μ ≠ h * q ^ (2 * i)) ∧
        (∀ i : ℤ, 1 - (d : ℤ) ≤ i → i ≤ (d : ℤ) - 1 → μstar ≠ hstar * q ^ (2 * i)) ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ d →
          τ ≠ μ * μstar * q ^ (2 * (i : ℤ) - (d : ℤ) - 1) +
            h * hstar * q ^ ((d : ℤ) - 2 * (i : ℤ) + 1)) ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ d →
          τ ≠ h * μstar * q ^ (2 * (i : ℤ) - (d : ℤ) - 1) +
            μ * hstar * q ^ ((d : ℤ) - 2 * (i : ℤ) + 1)) :=
  ⟨fun hP ↦ (typeIParamArray_injective_and_ne_zero_iff hq δ μ h δstar μstar hstar τ).mp
      ⟨hP.1, hP.2.1⟩,
    fun hc ↦ isAdmissible_typeIParamArray hq
      ((typeIParamArray_injective_and_ne_zero_iff hq δ μ h δstar μstar hstar τ).mpr hc)⟩

/-- Root-of-unity exclusion $q^{2 i} \neq 1$ ($1 \le i \le d$) from `IsTypeIBasicSeq`. -/
theorem IsTypeIBasicSeq.q_pow_two_mul_ne_one
    (hseq : IsTypeIBasicSeq P q δ μ h δstar μstar hstar τ) :
    ∀ i : ℕ, 1 ≤ i → i ≤ d → q ^ (2 * i) ≠ 1 :=
  ((isAdmissible_typeIParamArray_iff hseq.q_ne_zero δ μ h δstar μstar hstar τ).mp
    (hseq.paramArray_eq ▸ hseq.isAdmissible)).1

/-- Primary parameter exclusion $\mu \neq h q^{2 i}$ ($1 - d \le i \le d - 1$) from
`IsTypeIBasicSeq`. -/
theorem IsTypeIBasicSeq.mu_ne_mul_zpow (hseq : IsTypeIBasicSeq P q δ μ h δstar μstar hstar τ) :
    ∀ i : ℤ, 1 - (d : ℤ) ≤ i → i ≤ (d : ℤ) - 1 → μ ≠ h * q ^ (2 * i) :=
  ((isAdmissible_typeIParamArray_iff hseq.q_ne_zero δ μ h δstar μstar hstar τ).mp
    (hseq.paramArray_eq ▸ hseq.isAdmissible)).2.1

/-- Dual parameter exclusion $\mu^* \neq h^* q^{2 i}$ ($1 - d \le i \le d - 1$) from
`IsTypeIBasicSeq`. -/
theorem IsTypeIBasicSeq.mustar_ne_mul_zpow
    (hseq : IsTypeIBasicSeq P q δ μ h δstar μstar hstar τ) :
    ∀ i : ℤ, 1 - (d : ℤ) ≤ i → i ≤ (d : ℤ) - 1 → μstar ≠ hstar * q ^ (2 * i) :=
  ((isAdmissible_typeIParamArray_iff hseq.q_ne_zero δ μ h δstar μstar hstar τ).mp
    (hseq.paramArray_eq ▸ hseq.isAdmissible)).2.2.1

/-- First split-parameter exclusion
$\tau \neq \mu \mu^* q^{2 i - d - 1} + h h^* q^{d - 2 i + 1}$ ($1 \le i \le d$) from
`IsTypeIBasicSeq`. -/
theorem IsTypeIBasicSeq.tau_ne_mu_mustar_add
    (hseq : IsTypeIBasicSeq P q δ μ h δstar μstar hstar τ) :
    ∀ i : ℕ, 1 ≤ i → i ≤ d →
      τ ≠ μ * μstar * q ^ (2 * (i : ℤ) - (d : ℤ) - 1) +
        h * hstar * q ^ ((d : ℤ) - 2 * (i : ℤ) + 1) :=
  ((isAdmissible_typeIParamArray_iff hseq.q_ne_zero δ μ h δstar μstar hstar τ).mp
    (hseq.paramArray_eq ▸ hseq.isAdmissible)).2.2.2.1

/-- Second split-parameter exclusion
$\tau \neq h \mu^* q^{2 i - d - 1} + \mu h^* q^{d - 2 i + 1}$ ($1 \le i \le d$) from
`IsTypeIBasicSeq`. -/
theorem IsTypeIBasicSeq.tau_ne_h_mustar_add
    (hseq : IsTypeIBasicSeq P q δ μ h δstar μstar hstar τ) :
    ∀ i : ℕ, 1 ≤ i → i ≤ d →
      τ ≠ h * μstar * q ^ (2 * (i : ℤ) - (d : ℤ) - 1) +
        μ * hstar * q ^ ((d : ℤ) - 2 * (i : ℤ) + 1) :=
  ((isAdmissible_typeIParamArray_iff hseq.q_ne_zero δ μ h δstar μstar hstar τ).mp
    (hseq.paramArray_eq ▸ hseq.isAdmissible)).2.2.2.2

end BasicSequenceAndConditions

section SymmetriesAndReduced

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] {d : ℕ}
  {P : ParamArray F d} {Φ : LeonardSys F V d} {q δ μ h δstar μstar hstar τ : F}

private lemma splitFactor_rev_eq (q a b τ : F) (k : Fin d) :
    (let i : ℤ := (Fin.rev k : ℕ) + 1;
      (q ^ i - q ^ (-i)) * (q ^ ((d : ℤ) - i + 1) - q ^ (i - (d : ℤ) - 1)) *
        (τ - a * q ^ (2 * i - (d : ℤ) - 1) - b * q ^ ((d : ℤ) - 2 * i + 1))) =
      (let i : ℤ := (k : ℕ) + 1;
        (q ^ i - q ^ (-i)) * (q ^ ((d : ℤ) - i + 1) - q ^ (i - (d : ℤ) - 1)) *
          (τ - b * q ^ (2 * i - (d : ℤ) - 1) - a * q ^ ((d : ℤ) - 2 * i + 1))) := by
  dsimp only
  have hrev : ((Fin.rev k : ℕ) : ℤ) + 1 = (d : ℤ) - ((k : ℕ) + 1 : ℤ) + 1 := by
    rw [Fin.val_rev]; omega
  rw [hrev, show -((d : ℤ) - ((k : ℕ) + 1 : ℤ) + 1) = ((k : ℕ) + 1 : ℤ) - (d : ℤ) - 1 by ring,
    show (d : ℤ) - ((d : ℤ) - ((k : ℕ) + 1 : ℤ) + 1) + 1 = ((k : ℕ) + 1 : ℤ) by ring,
    show ((d : ℤ) - ((k : ℕ) + 1 : ℤ) + 1) - (d : ℤ) - 1 = -((k : ℕ) + 1 : ℤ) by ring,
    show 2 * ((d : ℤ) - ((k : ℕ) + 1 : ℤ) + 1) - (d : ℤ) - 1 =
      (d : ℤ) - 2 * ((k : ℕ) + 1 : ℤ) + 1 by ring,
    show (d : ℤ) - 2 * ((d : ℤ) - ((k : ℕ) + 1 : ℤ) + 1) + 1 =
      2 * ((k : ℕ) + 1 : ℤ) - (d : ℤ) - 1 by ring]
  ring

/-- Action of `ParamArray.down` on `typeIParamArray`: swaps $\mu^*$ and $h^*$. -/
@[simp, grind =]
theorem typeIParamArray_down (q δ μ h δstar μstar hstar τ : F) :
    (typeIParamArray (d := d) q δ μ h δstar μstar hstar τ).down =
      typeIParamArray (d := d) q δ μ h δstar hstar μstar τ := by
  rw [ParamArray.down_def]
  refine ParamArray.ext rfl (funext fun i ↦ ?_) (funext fun k ↦ ?_) (funext fun k ↦ ?_)
  · simp only [Function.comp_apply, typeIParamArray_thetaStar]
    rw [show ((Fin.rev i : ℕ) : ℤ) = (d : ℤ) - (i : ℤ) by rw [Fin.val_rev]; omega,
      show 2 * ((d : ℤ) - (i : ℤ)) - (d : ℤ) = (d : ℤ) - 2 * (i : ℤ) by ring,
      show (d : ℤ) - 2 * ((d : ℤ) - (i : ℤ)) = 2 * (i : ℤ) - (d : ℤ) by ring]
    ring
  · simpa only [Function.comp_apply, typeIParamArray_phi, typeIParamArray_varphi, mul_comm h,
      mul_comm μ] using splitFactor_rev_eq q (μstar * h) (hstar * μ) τ k
  · simpa only [Function.comp_apply, typeIParamArray_varphi, typeIParamArray_phi, mul_comm μ,
      mul_comm h] using splitFactor_rev_eq q (μstar * μ) (hstar * h) τ k

/-- Action of `ParamArray.affine` on `typeIParamArray`. -/
@[simp, grind =]
theorem typeIParamArray_affine (q δ μ h δstar μstar hstar τ ξ ζ ξstar ζstar : F) :
    (typeIParamArray (d := d) q δ μ h δstar μstar hstar τ).affine ξ ζ ξstar ζstar =
      typeIParamArray (d := d) q (ξ * δ + ζ) (ξ * μ) (ξ * h)
        (ξstar * δstar + ζstar) (ξstar * μstar) (ξstar * hstar) (ξ * ξstar * τ) := by
  rw [ParamArray.affine_def]
  refine ParamArray.ext (funext fun i ↦ by simp only [typeIParamArray_theta]; ring)
    (funext fun i ↦ by simp only [typeIParamArray_thetaStar]; ring)
    (funext fun k ↦ by simp only [typeIParamArray_varphi]; ring)
    (funext fun k ↦ by simp only [typeIParamArray_phi]; ring)

/-- Basic sequence of `P.down` with respect to $q$:
$(\delta, \mu, h, \delta^*, h^*, \mu^*, \tau)$. -/
theorem IsTypeIBasicSeq.down (hseq : IsTypeIBasicSeq P q δ μ h δstar μstar hstar τ) :
    IsTypeIBasicSeq P.down q δ μ h δstar hstar μstar τ :=
  ⟨hseq.three_le, hseq.q_ne_zero, hseq.q_pow_four_ne_one, hseq.isAdmissible.down,
    by rw [hseq.paramArray_eq, typeIParamArray_down]⟩

/-- Basic sequence of `P.ddown` with respect to $q$. -/
theorem IsTypeIBasicSeq.ddown (hseq : IsTypeIBasicSeq P q δ μ h δstar μstar hstar τ) :
    IsTypeIBasicSeq P.ddown q δ h μ δstar μstar hstar τ :=
  ⟨hseq.three_le, hseq.q_ne_zero, hseq.q_pow_four_ne_one, hseq.isAdmissible.ddown,
    by rw [hseq.paramArray_eq, typeIParamArray_ddown]⟩

/-- Basic sequence of `P.affine ξ ζ ξstar ζstar` ($\xi \neq 0$, $\xi^* \neq 0$) with respect to
$q$. -/
theorem IsTypeIBasicSeq.affine (hseq : IsTypeIBasicSeq P q δ μ h δstar μstar hstar τ)
    {ξ ξstar : F} (ζ ζstar : F) (hξ : ξ ≠ 0) (hξstar : ξstar ≠ 0) :
    IsTypeIBasicSeq (P.affine ξ ζ ξstar ζstar) q (ξ * δ + ζ) (ξ * μ) (ξ * h)
      (ξstar * δstar + ζstar) (ξstar * μstar) (ξstar * hstar) (ξ * ξstar * τ) :=
  ⟨hseq.three_le, hseq.q_ne_zero, hseq.q_pow_four_ne_one,
    hseq.isAdmissible.affine ζ ζstar hξ hξstar,
    by rw [hseq.paramArray_eq, typeIParamArray_affine]⟩

/-- Basic sequence of $\Phi^\downarrow$ with respect to $q$. -/
theorem IsLeonardSysTypeIBasicSeq.down
    (hΦ : IsLeonardSysTypeIBasicSeq Φ q δ μ h δstar μstar hstar τ) :
    IsLeonardSysTypeIBasicSeq Φ.down q δ μ h δstar hstar μstar τ := by
  rw [isLeonardSysTypeIBasicSeq_def, show Φ.down.paramArray = Φ.paramArray.down by
    rw [Φ.down_paramArray, ParamArray.down_def]; rfl]; exact IsTypeIBasicSeq.down hΦ

/-- Basic sequence of $\Phi^\Downarrow$ with respect to $q$. -/
theorem IsLeonardSysTypeIBasicSeq.ddown
    (hΦ : IsLeonardSysTypeIBasicSeq Φ q δ μ h δstar μstar hstar τ) :
    IsLeonardSysTypeIBasicSeq Φ.ddown q δ h μ δstar μstar hstar τ := by
  rw [isLeonardSysTypeIBasicSeq_def, show Φ.ddown.paramArray = Φ.paramArray.ddown by
    rw [Φ.ddown_paramArray, ParamArray.ddown_def]; rfl]; exact IsTypeIBasicSeq.ddown hΦ

/-- Basic sequence of `Φ.affine ξ ζ ξstar ζstar hξ hξstar` with respect to $q$. -/
theorem IsLeonardSysTypeIBasicSeq.affine
    (hΦ : IsLeonardSysTypeIBasicSeq Φ q δ μ h δstar μstar hstar τ)
    (ξ ζ ξstar ζstar : F) (hξ : ξ ≠ 0) (hξstar : ξstar ≠ 0) :
    IsLeonardSysTypeIBasicSeq (Φ.affine ξ ζ ξstar ζstar hξ hξstar) q
      (ξ * δ + ζ) (ξ * μ) (ξ * h)
      (ξstar * δstar + ζstar) (ξstar * μstar) (ξstar * hstar) (ξ * ξstar * τ) := by
  rw [isLeonardSysTypeIBasicSeq_def, show (Φ.affine ξ ζ ξstar ζstar hξ hξstar).paramArray =
    Φ.paramArray.affine ξ ζ ξstar ζstar by rw [Φ.affine_paramArray, ParamArray.affine_def]; rfl]
  exact IsTypeIBasicSeq.affine hΦ ζ ζstar hξ hξstar

/-- Variant of `IsLeonardSysTypeIBasicSeq.affine` taking $\xi \xi^* \neq 0$. -/
theorem IsLeonardSysTypeIBasicSeq.affine_of_mul_ne_zero {ξ ζ ξstar ζstar : F}
    (hΦ : IsLeonardSysTypeIBasicSeq Φ q δ μ h δstar μstar hstar τ) (hξs : ξ * ξstar ≠ 0) :
    IsLeonardSysTypeIBasicSeq
      (Φ.affine ξ ζ ξstar ζstar (left_ne_zero_of_mul hξs) (right_ne_zero_of_mul hξs)) q
      (ξ * δ + ζ) (ξ * μ) (ξ * h)
      (ξstar * δstar + ζstar) (ξstar * μstar) (ξstar * hstar) (ξ * ξstar * τ) :=
  hΦ.affine ξ ζ ξstar ζstar (left_ne_zero_of_mul hξs) (right_ne_zero_of_mul hξs)

/-- Basic sequence of $\Phi^\vee$ (`leonardSysBondPartner Φ`) with respect to $q$. -/
theorem IsLeonardSysTypeIBasicSeq.bondPartner
    (hΦ : IsLeonardSysTypeIBasicSeq Φ q δ μ h δstar μstar hstar τ) :
    IsLeonardSysTypeIBasicSeq (leonardSysBondPartner Φ) q
      (-δ) (-μ) (-h) δstar μstar hstar (-τ) := by
  have hpar : (leonardSysBondPartner Φ).paramArray =
      (Φ.affine (-1) 0 1 0 (neg_ne_zero.mpr one_ne_zero) one_ne_zero).paramArray :=
    (isIsomorphic_leonardSysBondPartner_affine Φ).symm.paramArray_eq
  have haff := hΦ.affine (-1) 0 1 0 (neg_ne_zero.mpr one_ne_zero) one_ne_zero
  rw [isLeonardSysTypeIBasicSeq_def] at haff ⊢; rw [hpar]
  simpa only [neg_one_mul, add_zero, one_mul, mul_one] using haff

/-- Shifting $A$ by $-\delta I$ and $A^*$ by $-\delta^* I$ produces the basic sequence
$(0, \mu, h, 0, \mu^*, h^*, \tau)$ with respect to $q$. -/
theorem IsLeonardSysTypeIBasicSeq.affine_sub_delta
    (hΦ : IsLeonardSysTypeIBasicSeq Φ q δ μ h δstar μstar hstar τ) :
    IsLeonardSysTypeIBasicSeq
      (Φ.affine 1 (-δ) 1 (-δstar) one_ne_zero one_ne_zero) q 0 μ h 0 μstar hstar τ := by
  simpa only [one_mul, add_neg_cancel] using
    hΦ.affine 1 (-δ) 1 (-δstar) one_ne_zero one_ne_zero

/-- A Type-$\mathrm{I}$ Leonard system $\Phi$ is reduced with respect to $q$ when its basic
sequence with respect to $q$ has $\delta = 0$ and $\delta^* = 0$. -/
def IsTypeIReduced {d : ℕ} (Φ : LeonardSys F V d) (q : F) : Prop :=
  ∃ μ h μstar hstar τ : F, IsLeonardSysTypeIBasicSeq Φ q 0 μ h 0 μstar hstar τ

/-- Definitional expansion of `IsTypeIReduced`. -/
theorem isTypeIReduced_def (Φ : LeonardSys F V d) (q : F) :
    IsTypeIReduced Φ q ↔
      ∃ μ h μstar hstar τ : F, IsLeonardSysTypeIBasicSeq Φ q 0 μ h 0 μstar hstar τ := Iff.rfl

/-- Given `IsLeonardSysTypeIBasicSeq Φ q δ μ h δstar μstar hstar τ`, $\Phi$ is reduced with
respect to $q$ if and only if $\delta = 0$ and $\delta^* = 0$. -/
theorem IsLeonardSysTypeIBasicSeq.isTypeIReduced_iff
    (hΦ : IsLeonardSysTypeIBasicSeq Φ q δ μ h δstar μstar hstar τ) :
    IsTypeIReduced Φ q ↔ δ = 0 ∧ δstar = 0 := by
  constructor
  · rintro ⟨μ', h', μstar', hstar', τ', hred⟩
    rcases hΦ.eq hred with ⟨hδ, -, -, hδs, -⟩; exact ⟨hδ, hδs⟩
  · rintro ⟨rfl, rfl⟩; exact ⟨μ, h, μstar, hstar, τ, hΦ⟩

/-- The shifted Leonard system `Φ.affine 1 (-δ) 1 (-δstar) one_ne_zero one_ne_zero` is reduced
with respect to $q$. -/
theorem IsLeonardSysTypeIBasicSeq.isTypeIReduced_affine_sub_delta
    (hΦ : IsLeonardSysTypeIBasicSeq Φ q δ μ h δstar μstar hstar τ) :
    IsTypeIReduced (Φ.affine 1 (-δ) 1 (-δstar) one_ne_zero one_ne_zero) q :=
  ⟨μ, h, μstar, hstar, τ, hΦ.affine_sub_delta⟩

end SymmetriesAndReduced

section InvariantValueAndRST

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] {d : ℕ}

/-- Closed-form invariant value $\kappa = \mu h (q - q^{-1})^2 (q^2 - q^{-2})^2$ for a parameter
array with Type-$\mathrm{I}$ basic sequence $(\delta, \mu, h, \delta^*, \mu^*, h^*, \tau)$. -/
theorem IsTypeIBasicSeq.invVal_eq {P : ParamArray F d} {q δ μ h δstar μstar hstar τ : F}
    (hseq : IsTypeIBasicSeq P q δ μ h δstar μstar hstar τ) (hd : 3 ≤ d) :
    P.invVal hd = μ * h * (q - q⁻¹) ^ 2 * (q ^ (2 : ℤ) - q ^ (-2 : ℤ)) ^ 2 := by
  have hq : q ≠ 0 := hseq.q_ne_zero
  have hqd : q ^ (d : ℤ) ≠ 0 := zpow_ne_zero (d : ℤ) hq
  rw [hseq.isAdmissible.invVal_eq hd 1 le_rfl (by omega), hseq.fundConst_eq hd]
  simp only [Nat.sub_self, Nat.reduceAdd, hseq.paramArray_eq, typeIParamArray_theta,
    CharP.cast_eq_zero, mul_zero, zero_sub, sub_zero, Nat.cast_one, Nat.cast_ofNat]
  simp only [zpow_sub₀ hq, zpow_neg, zpow_two_mul_eq, zpow_ofNat]
  field_simp [hq, hqd]; ring

/-- Closed-form invariant value $\kappa = \mu h (q - q^{-1})^2 (q^2 - q^{-2})^2$ for a Leonard
system $\Phi$ with Type-$\mathrm{I}$ basic sequence. -/
theorem IsLeonardSysTypeIBasicSeq.invVal_eq {Φ : LeonardSys F V d}
    {q δ μ h δstar μstar hstar τ : F}
    (hΦ : IsLeonardSysTypeIBasicSeq Φ q δ μ h δstar μstar hstar τ) (hd : 3 ≤ d) :
    Φ.invVal hd = μ * h * (q - q⁻¹) ^ 2 * (q ^ (2 : ℤ) - q ^ (-2 : ℤ)) ^ 2 := by
  rw [LeonardSys.invVal_def]; exact IsTypeIBasicSeq.invVal_eq hΦ hd

private lemma rst_lhs_simp {qi qdi1 u v fg : F} (hqi : qi ≠ 0) (hqdi1 : qdi1 ≠ 0)
    (hu : u ≠ 0) (hv : v ≠ 0) :
    (qi * qdi1) ^ 2 * fg / ((-qdi1 * v) * (qi * u)) = -(qi * qdi1) * (fg / (u * v)) := by
  field_simp [hqi, hqdi1, hu, hv]

private lemma rst_termR_simp {q1 qi qdi qdi1 qd qd1 u w fg1 : F}
    (hq1 : q1 ≠ 0) (hqi : qi ≠ 0) (hqd : qd ≠ 0) (hqd1 : qd1 ≠ 0) (hu : u ≠ 0) (hw : w ≠ 0) :
    (qi ^ 2 * qdi * qdi1 / (q1 ^ 2 * qd * qd1)) * (q1 ^ 2 * qd ^ 2 * fg1) /
        ((qi * u) * (-qd * w)) = -(qi * qdi1) * (qdi * fg1 / (qd1 * u * w)) := by
  field_simp [hq1, hqi, hqd, hqd1, hu, hw]

private lemma rst_termS_simp {q1 qi qi1 qdi1 qd qd1 v w fgd : F}
    (hq1 : q1 ≠ 0) (hqdi1 : qdi1 ≠ 0) (hqd : qd ≠ 0) (hqd1 : qd1 ≠ 0) (hv : v ≠ 0)
    (hw : w ≠ 0) :
    (qdi1 ^ 2 * qi * qi1 / (q1 ^ 2 * qd * qd1)) * (q1 ^ 2 * qd ^ 2 * fgd) /
        ((qdi1 * v) * (-qd * w)) = -(qi * qdi1) * (qi1 * fgd / (qd1 * v * w)) := by
  field_simp [hq1, hqdi1, hqd, hqd1, hv, hw]

private lemma rst_termT_simp {qi qi1 qdi qdi1 denT mh : F} (hdenT : denT ≠ 0) :
    (qi * qi1 * qdi * qdi1 / denT) * (mh * denT) = (qi * qdi1) * (qi1 * qdi * mh) := by
  field_simp [hdenT]

/-- Type-$\mathrm{I}$ case of the $(R, S, T)$ split-product decomposition: every admissible
Type-$\mathrm{I}$ parameter array $P$ of diameter $d \ge 3$ with $\beta = q^2 + (q^2)^{-1}$
($q \neq 0$) satisfies `SatisfiesRSTEquation P hd (rstRTypeI q d) (rstSTypeI q d)
(rstTTypeI q d)`. -/
theorem satisfiesRSTEquation_typeI {P : ParamArray F d} (hd : 3 ≤ d) (hP : P.IsAdmissible)
    (hT : HasParamArrayType P .typeI) {q : F} (hq : q ≠ 0)
    (hβ : P.fundConst hd = q ^ 2 + (q ^ 2)⁻¹) :
    SatisfiesRSTEquation P hd (rstRTypeI q d) (rstSTypeI q d) (rstTTypeI q d) := by
  obtain ⟨δ, μ, h, δstar, μstar, hstar, τ, hseq⟩ := exists_isTypeIBasicSeq hd hq hP hT hβ
  rcases rstTypeI_denom_ne_zero hP hT hd hq hβ with ⟨hq1, _, hqd_sub, hqd1_sub, _, hT_den⟩
  intro k
  let i : ℤ := (k : ℕ) + 1
  let qi_sub : F := q ^ i - q ^ (-i)
  let qdi1_sub : F := q ^ ((d : ℤ) - i + 1) - q ^ (i - (d : ℤ) - 1)
  let U_i : F := μstar * q ^ (i - (d : ℤ)) - hstar * q ^ ((d : ℤ) - i)
  let V_i : F := μstar * q ^ (i - 1) - hstar * q ^ (1 - i)
  let W : F := μstar - hstar
  let F_i : F := τ - μ * μstar * q ^ (2 * i - (d : ℤ) - 1) - h * hstar * q ^ ((d : ℤ) - 2 * i + 1)
  let G_i : F := τ - h * μstar * q ^ (2 * i - (d : ℤ) - 1) - μ * hstar * q ^ ((d : ℤ) - 2 * i + 1)
  let F_1 : F := τ - μ * μstar * q ^ (1 - (d : ℤ)) - h * hstar * q ^ ((d : ℤ) - 1)
  let G_1 : F := τ - h * μstar * q ^ (1 - (d : ℤ)) - μ * hstar * q ^ ((d : ℤ) - 1)
  let F_d : F := τ - μ * μstar * q ^ ((d : ℤ) - 1) - h * hstar * q ^ (1 - (d : ℤ))
  let G_d : F := τ - h * μstar * q ^ ((d : ℤ) - 1) - μ * hstar * q ^ (1 - (d : ℤ))
  have hθs_succ0 : P.thetaStar k.succ - P.thetaStar 0 = qi_sub * U_i := by
    rw [hseq.paramArray_eq, typeIParamArray_thetaStar_sub hq,
      show ((k.succ : ℕ) : ℤ) = i by simp [i]]
    simp [qi_sub, U_i]
  have hθs_last_cast : P.thetaStar (Fin.last d) - P.thetaStar k.castSucc = qdi1_sub * V_i := by
    rw [hseq.paramArray_eq, typeIParamArray_thetaStar_sub hq,
      show ((k.castSucc : ℕ) : ℤ) = i - 1 by simp [i]]
    simp only [Fin.val_last, qdi1_sub, V_i,
      show (d : ℤ) - (i - 1) = (d : ℤ) - i + 1 by ring,
      show i - 1 - (d : ℤ) = i - (d : ℤ) - 1 by ring,
      show (d : ℤ) + (i - 1) - (d : ℤ) = i - 1 by ring,
      show (d : ℤ) - (d : ℤ) - (i - 1) = 1 - i by ring]
  have hθs_cast_last : P.thetaStar k.castSucc - P.thetaStar (Fin.last d) = -qdi1_sub * V_i := by
    linear_combination -hθs_last_cast
  have hθs_0last : P.thetaStar 0 - P.thetaStar (Fin.last d) =
      -(q ^ (d : ℤ) - q ^ (-(d : ℤ))) * W := by
    rw [hseq.paramArray_eq, typeIParamArray_thetaStar_sub hq]
    simp only [Fin.val_zero, Fin.val_last, CharP.cast_eq_zero, zero_sub, sub_zero, zero_add,
      sub_self, zpow_zero, mul_one, W]; ring
  have hsucc0_ne : P.thetaStar k.succ - P.thetaStar 0 ≠ 0 :=
    sub_ne_zero.mpr (hP.1.2.ne (Fin.succ_ne_zero k))
  have hlast_cast_ne : P.thetaStar (Fin.last d) - P.thetaStar k.castSucc ≠ 0 :=
    sub_ne_zero.mpr (hP.1.2.ne (Fin.ne_of_val_ne (by simp [Fin.val_castSucc]; omega)))
  have h0last_ne : P.thetaStar 0 - P.thetaStar (Fin.last d) ≠ 0 :=
    sub_ne_zero.mpr (hP.1.2.ne (Fin.ne_of_val_ne (by simp; omega)))
  have hqi_sub_ne : qi_sub ≠ 0 := left_ne_zero_of_mul (hθs_succ0 ▸ hsucc0_ne)
  have hqdi_sub_ne : qdi1_sub ≠ 0 := left_ne_zero_of_mul (hθs_last_cast ▸ hlast_cast_ne)
  have hU_ne : U_i ≠ 0 := right_ne_zero_of_mul (hθs_succ0 ▸ hsucc0_ne)
  have hV_ne : V_i ≠ 0 := right_ne_zero_of_mul (hθs_last_cast ▸ hlast_cast_ne)
  have hW_ne : W ≠ 0 := right_ne_zero_of_mul (hθs_0last ▸ h0last_ne)
  have hφϕ_k : P.varphi k * P.phi k = (qi_sub * qdi1_sub) ^ 2 * (F_i * G_i) := by
    rw [hseq.paramArray_eq, typeIParamArray_varphi, typeIParamArray_phi]
    dsimp only [qi_sub, qdi1_sub, F_i, G_i, i]; ring
  have hφϕ_0 : P.varphi ⟨0, by omega⟩ * P.phi ⟨0, by omega⟩ =
      (q - q⁻¹) ^ 2 * (q ^ (d : ℤ) - q ^ (-(d : ℤ))) ^ 2 * (F_1 * G_1) := by
    rw [hseq.paramArray_eq, typeIParamArray_varphi, typeIParamArray_phi]; dsimp only [F_1, G_1]
    simp only [CharP.cast_eq_zero, zero_add, zpow_one, zpow_neg_one,
      show (d : ℤ) - 1 + 1 = (d : ℤ) by ring, show 1 - (d : ℤ) - 1 = -(d : ℤ) by ring,
      show 2 * (1 : ℤ) - (d : ℤ) - 1 = 1 - (d : ℤ) by ring,
      show (d : ℤ) - 2 * (1 : ℤ) + 1 = (d : ℤ) - 1 by ring]; ring
  have hφϕ_last : P.varphi ⟨d - 1, by omega⟩ * P.phi ⟨d - 1, by omega⟩ =
      (q - q⁻¹) ^ 2 * (q ^ (d : ℤ) - q ^ (-(d : ℤ))) ^ 2 * (F_d * G_d) := by
    rw [hseq.paramArray_eq, typeIParamArray_varphi, typeIParamArray_phi]; dsimp only [F_d, G_d]
    rw [show ((d - 1 : ℕ) : ℤ) + 1 = (d : ℤ) by omega, show (d : ℤ) - (d : ℤ) + 1 = 1 by ring,
      show (d : ℤ) - (d : ℤ) - 1 = -1 by ring, zpow_one, zpow_neg_one,
      show 2 * (d : ℤ) - (d : ℤ) - 1 = (d : ℤ) - 1 by ring,
      show (d : ℤ) - 2 * (d : ℤ) + 1 = 1 - (d : ℤ) by ring]; ring
  have hLHS : P.varphi k * P.phi k / ((P.thetaStar k.castSucc - P.thetaStar (Fin.last d)) *
        (P.thetaStar k.succ - P.thetaStar 0)) =
      -(qi_sub * qdi1_sub) * (F_i * G_i / (U_i * V_i)) := by
    rw [hφϕ_k, hθs_cast_last, hθs_succ0]; exact rst_lhs_simp hqi_sub_ne hqdi_sub_ne hU_ne hV_ne
  have hTermR : rstRTypeI q d k * P.varphi ⟨0, by omega⟩ * P.phi ⟨0, by omega⟩ /
        ((P.thetaStar k.succ - P.thetaStar 0) * (P.thetaStar 0 - P.thetaStar (Fin.last d))) =
      -(qi_sub * qdi1_sub) * ((q ^ ((d : ℤ) - i) - q ^ (i - (d : ℤ))) * (F_1 * G_1) /
        ((q ^ ((d : ℤ) - 1) - q ^ (1 - (d : ℤ))) * U_i * W)) := by
    rw [mul_assoc, hφϕ_0, hθs_succ0, hθs_0last, rstRTypeI_def]
    exact rst_termR_simp hq1 hqi_sub_ne hqd_sub hqd1_sub hU_ne hW_ne
  have hTermS : rstSTypeI q d k * P.varphi ⟨d - 1, by omega⟩ * P.phi ⟨d - 1, by omega⟩ /
        ((P.thetaStar (Fin.last d) - P.thetaStar k.castSucc) *
          (P.thetaStar 0 - P.thetaStar (Fin.last d))) =
      -(qi_sub * qdi1_sub) * ((q ^ (i - 1) - q ^ (1 - i)) * (F_d * G_d) /
        ((q ^ ((d : ℤ) - 1) - q ^ (1 - (d : ℤ))) * V_i * W)) := by
    rw [mul_assoc, hφϕ_last, hθs_last_cast, hθs_0last, rstSTypeI_def]
    exact rst_termS_simp hq1 hqdi_sub_ne hqd_sub hqd1_sub hV_ne hW_ne
  have hTermT : rstTTypeI q d k * P.invVal hd =
      (qi_sub * qdi1_sub) *
        ((q ^ (i - 1) - q ^ (1 - i)) * (q ^ ((d : ℤ) - i) - q ^ (i - (d : ℤ))) * (μ * h)) := by
    rw [hseq.invVal_eq hd, show μ * h * (q - q⁻¹) ^ 2 * (q ^ (2 : ℤ) - q ^ (-2 : ℤ)) ^ 2 =
      (μ * h) * ((q - q⁻¹) ^ 2 * (q ^ (2 : ℤ) - q ^ (-2 : ℤ)) ^ 2) by ring, rstTTypeI_def]
    exact rst_termT_simp hT_den
  rw [hLHS, hTermR, hTermS, hTermT]
  have hpoly : (q ^ ((d : ℤ) - 1) - q ^ (1 - (d : ℤ))) * W * (F_i * G_i) =
      (q ^ ((d : ℤ) - i) - q ^ (i - (d : ℤ))) * V_i * (F_1 * G_1) +
        (q ^ (i - 1) - q ^ (1 - i)) * U_i * (F_d * G_d) -
        (q ^ ((d : ℤ) - 1) - q ^ (1 - (d : ℤ))) *
          (q ^ (i - 1) - q ^ (1 - i)) * (q ^ ((d : ℤ) - i) - q ^ (i - (d : ℤ))) *
          U_i * V_i * W * (μ * h) := by
    have hqi : q ^ i ≠ 0 := zpow_ne_zero i hq
    have hqd_z : q ^ (d : ℤ) ≠ 0 := zpow_ne_zero (d : ℤ) hq
    dsimp only [U_i, V_i, W, F_i, G_i, F_1, G_1, F_d, G_d]
    simp only [zpow_sub₀ hq, zpow_add₀ hq, zpow_two_mul_eq, zpow_one]
    field_simp [hq, hqi, hqd_z]; ring
  have hcore : F_i * G_i / (U_i * V_i) =
      (q ^ ((d : ℤ) - i) - q ^ (i - (d : ℤ))) * (F_1 * G_1) /
          ((q ^ ((d : ℤ) - 1) - q ^ (1 - (d : ℤ))) * U_i * W) +
        (q ^ (i - 1) - q ^ (1 - i)) * (F_d * G_d) /
          ((q ^ ((d : ℤ) - 1) - q ^ (1 - (d : ℤ))) * V_i * W) -
        (q ^ (i - 1) - q ^ (1 - i)) * (q ^ ((d : ℤ) - i) - q ^ (i - (d : ℤ))) * (μ * h) := by
    field_simp [hqd1_sub, hU_ne, hV_ne, hW_ne]; linear_combination hpoly
  linear_combination -(qi_sub * qdi1_sub) * hcore

/-- Three-condition compatibility characterization on $\Omega(\theta^*)$ for Type $\mathrm{I}$
when a root $0 \neq q \in F$ satisfying $\beta = q^2 + (q^2)^{-1}$ is given explicitly. -/
theorem isOmegaCompatible_iff_invVal_and_endpoints_typeI_of_fundConst_eq
    {θstar : Fin (d + 1) → F} {A B : Matrix (Fin (d + 1)) (Fin (d + 1)) F}
    {Φ Φ' : LeonardSys F (Fin (d + 1) → F) d}
    (hd : 3 ≤ d) (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ')
    (hT : HasLeonardSysType Φ .typeI) {q : F} (hq : q ≠ 0)
    (hβ : Φ.fundConst hd = q ^ 2 + (q ^ 2)⁻¹) :
    IsOmegaCompatible θstar A B ↔
      Φ.invVal hd = Φ'.invVal hd ∧
        Φ.firstSplitSeq ⟨0, by omega⟩ * Φ.secondSplitSeq ⟨0, by omega⟩ =
          Φ'.firstSplitSeq ⟨0, by omega⟩ * Φ'.secondSplitSeq ⟨0, by omega⟩ ∧
        Φ.firstSplitSeq ⟨d - 1, by omega⟩ * Φ.secondSplitSeq ⟨d - 1, by omega⟩ =
          Φ'.firstSplitSeq ⟨d - 1, by omega⟩ * Φ'.secondSplitSeq ⟨d - 1, by omega⟩ := by
  have hθs : Φ'.thetaStar = Φ.thetaStar := hΦ'.thetaStar_eq.trans hΦ.thetaStar_eq.symm
  have hT' : HasLeonardSysType Φ' .typeI :=
    (hasLeonardSysType_iff_of_thetaStar_eq hθs .typeI).mp hT
  have hβ_par : Φ.paramArray.fundConst hd = q ^ 2 + (q ^ 2)⁻¹ := by
    rwa [← LeonardSys.fundConst_def]
  have hβ'_par : Φ'.paramArray.fundConst hd = q ^ 2 + (q ^ 2)⁻¹ := by
    rw [← LeonardSys.fundConst_def, ← hΦ.fundConst_eq hd hΦ', hβ]
  exact isOmegaCompatible_iff_invVal_and_endpoints_of_rst' hd hΦ hΦ'
    (rstRTypeI q d) (rstSTypeI q d) (rstTTypeI q d)
    (exists_rstTTypeI_ne_zero Φ.isAdmissible_paramArray hT hq hβ_par)
    (satisfiesRSTEquation_typeI hd Φ.isAdmissible_paramArray hT hq hβ_par)
    (satisfiesRSTEquation_typeI hd Φ'.isAdmissible_paramArray hT' hq hβ'_par)

private def mapParamArray {K : Type*} [Field K] (f : F →+* K) (P : ParamArray F d) :
    ParamArray K d :=
  ⟨fun i ↦ f (P.theta i), fun i ↦ f (P.thetaStar i),
    fun k ↦ f (P.varphi k), fun k ↦ f (P.phi k)⟩

private lemma mapParamArray_symSum {K : Type*} [Field K] (f : F →+* K) (P : ParamArray F d)
    (m : ℕ) : (mapParamArray f P).symSum m = f (P.symSum m) := by
  simp only [ParamArray.symSum_def, mapParamArray, map_sum, map_div₀, map_sub]

private lemma mapParamArray_fundConst {K : Type*} [Field K] (f : F →+* K) (P : ParamArray F d)
    (hd : 3 ≤ d) : (mapParamArray f P).fundConst hd = f (P.fundConst hd) := by
  simp only [ParamArray.fundConst_def, mapParamArray, map_sub, map_div₀, map_one]

private lemma mapParamArray_invVal {K : Type*} [Field K] (f : F →+* K) (P : ParamArray F d)
    (hd : 3 ≤ d) : (mapParamArray f P).invVal hd = f (P.invVal hd) := by
  rw [ParamArray.invVal_def, ParamArray.invVal_def, ParamArray.rho_def, ParamArray.rho_def,
    ParamArray.gamma_def, ParamArray.gamma_def, mapParamArray_fundConst]
  simp only [mapParamArray, map_add, map_sub, map_mul, map_pow, map_ofNat]

private lemma mapParamArray_isAdmissible {K : Type*} [Field K] (f : F →+* K)
    {P : ParamArray F d} (hP : P.IsAdmissible) : (mapParamArray f P).IsAdmissible := by
  rcases (ParamArray.isAdmissible_def P).mp hP with
    ⟨⟨hinj, hinjs⟩, ⟨hφ, hϕ⟩, hiii, hiv, ⟨β, hβ1, hβ2⟩⟩
  rw [ParamArray.isAdmissible_def]
  refine ⟨⟨f.injective.comp hinj, f.injective.comp hinjs⟩,
    ⟨fun k ↦ (map_ne_zero_iff f f.injective).mpr (hφ k),
      fun k ↦ (map_ne_zero_iff f f.injective).mpr (hϕ k)⟩,
    fun hd1 k ↦ ?_, fun hd1 k ↦ ?_, ⟨f β, fun i hi ↦ ?_, fun i hi ↦ ?_⟩⟩
  · rw [mapParamArray_symSum]; simp only [mapParamArray]
    rw [hiii hd1 k, map_add, map_mul, map_mul, map_sub, map_sub]
  · rw [mapParamArray_symSum]; simp only [mapParamArray]
    rw [hiv hd1 k, map_add, map_mul, map_mul, map_sub, map_sub]
  · simp only [mapParamArray]; rw [← map_sub, ← map_sub, ← map_div₀, hβ1 i hi, map_add, map_one]
  · simp only [mapParamArray]; rw [← map_sub, ← map_sub, ← map_div₀, hβ2 i hi, map_add, map_one]

private lemma mapParamArray_hasParamArrayType_typeI {K : Type*} [Field K] (f : F →+* K)
    {P : ParamArray F d} (hT : HasParamArrayType P .typeI) :
    HasParamArrayType (mapParamArray f P) .typeI := by
  rcases hT with ⟨hd, h2, hm2⟩
  refine ⟨hd, fun h ↦ h2 ?_, fun h ↦ hm2 ?_⟩
  · rw [mapParamArray_fundConst, ← map_ofNat f 2] at h; exact f.injective h
  · rw [mapParamArray_fundConst, ← map_ofNat f 2, ← map_neg] at h; exact f.injective h

/-- Three-condition compatibility characterization on $\Omega(\theta^*)$ for Type $\mathrm{I}$
over an arbitrary field $F$: for $d \ge 3$ and Type-$\mathrm{I}$ systems $\Phi, \Phi'$ associated
with $A, B \in \Omega(\theta^*)$, $A$ and $B$ are compatible if and only if $\kappa = \kappa'$,
$\varphi_1 \phi_1 = \varphi'_1 \phi'_1$, and $\varphi_d \phi_d = \varphi'_d \phi'_d$. -/
theorem isOmegaCompatible_iff_invVal_and_endpoints_typeI
    {θstar : Fin (d + 1) → F} {A B : Matrix (Fin (d + 1)) (Fin (d + 1)) F}
    {Φ Φ' : LeonardSys F (Fin (d + 1) → F) d}
    (hd : 3 ≤ d) (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ')
    (hT : HasLeonardSysType Φ .typeI) :
    IsOmegaCompatible θstar A B ↔
      Φ.invVal hd = Φ'.invVal hd ∧
        Φ.firstSplitSeq ⟨0, by omega⟩ * Φ.secondSplitSeq ⟨0, by omega⟩ =
          Φ'.firstSplitSeq ⟨0, by omega⟩ * Φ'.secondSplitSeq ⟨0, by omega⟩ ∧
        Φ.firstSplitSeq ⟨d - 1, by omega⟩ * Φ.secondSplitSeq ⟨d - 1, by omega⟩ =
          Φ'.firstSplitSeq ⟨d - 1, by omega⟩ * Φ'.secondSplitSeq ⟨d - 1, by omega⟩ := by
  let f : F →+* AlgebraicClosure F := algebraMap F (AlgebraicClosure F)
  let P_K := mapParamArray f Φ.paramArray
  let P'_K := mapParamArray f Φ'.paramArray
  have hP_K : P_K.IsAdmissible := mapParamArray_isAdmissible f Φ.isAdmissible_paramArray
  have hP'_K : P'_K.IsAdmissible := mapParamArray_isAdmissible f Φ'.isAdmissible_paramArray
  have hT_K : HasParamArrayType P_K .typeI := mapParamArray_hasParamArrayType_typeI f hT
  have hθs_K : P'_K.thetaStar = P_K.thetaStar := by
    ext i
    simp only [P_K, P'_K, mapParamArray, Φ.paramArray_thetaStar, Φ'.paramArray_thetaStar,
      hΦ.thetaStar_eq, hΦ'.thetaStar_eq]
  have hT'_K : HasParamArrayType P'_K .typeI :=
    (hasParamArrayType_iff_of_thetaStar_eq hP_K hP'_K hθs_K .typeI).mp hT_K
  obtain ⟨q, hq, hβ_K, -⟩ := exists_typeI_q_of_hasParamArrayType hP_K hT_K hd
  have hβ'_K : P'_K.fundConst hd = q ^ 2 + (q ^ 2)⁻¹ :=
    (fundConst_eq_of_thetaStar_eq hP_K hP'_K hθs_K hd).symm.trans hβ_K
  have hRST := satisfiesRSTEquation_typeI hd hP_K hT_K hq hβ_K
  have hRST' := satisfiesRSTEquation_typeI hd hP'_K hT'_K hq hβ'_K
  obtain ⟨k₀, hk₀⟩ := exists_rstTTypeI_ne_zero hP_K hT_K hq hβ_K
  have hmul_iff : ∀ k : Fin d, P_K.varphi k * P_K.phi k = P'_K.varphi k * P'_K.phi k ↔
      Φ.firstSplitSeq k * Φ.secondSplitSeq k = Φ'.firstSplitSeq k * Φ'.secondSplitSeq k :=
    fun k ↦ by
      simp only [P_K, P'_K, mapParamArray, Φ.paramArray_varphi, Φ.paramArray_phi,
        Φ'.paramArray_varphi, Φ'.paramArray_phi, ← map_mul, f.injective.eq_iff]
  have hκ_iff : P_K.invVal hd = P'_K.invVal hd ↔ Φ.invVal hd = Φ'.invVal hd := by
    dsimp only [P_K, P'_K]
    rw [mapParamArray_invVal, mapParamArray_invVal, ← LeonardSys.invVal_def,
      ← LeonardSys.invVal_def, f.injective.eq_iff]
  rw [isOmegaCompatible_iff_splitSeq_mul_eq hΦ hΦ']
  simp_rw [← hmul_iff, ← hκ_iff]
  constructor
  · intro hall
    refine ⟨?_, hall ⟨0, by omega⟩, hall ⟨d - 1, by omega⟩⟩
    have e1 := hRST k₀; have e2 := hRST' k₀
    rw [mul_assoc (rstRTypeI q d k₀), mul_assoc (rstSTypeI q d k₀)] at e1
    rw [hθs_K, mul_assoc (rstRTypeI q d k₀), mul_assoc (rstSTypeI q d k₀),
      ← hall k₀, ← hall ⟨0, by omega⟩, ← hall ⟨d - 1, by omega⟩] at e2
    exact mul_left_cancel₀ hk₀ (by linear_combination e2 - e1)
  · rintro ⟨hκ, h0, hd1⟩ k
    have hden : (P_K.thetaStar k.castSucc - P_K.thetaStar (Fin.last d)) *
        (P_K.thetaStar k.succ - P_K.thetaStar 0) ≠ 0 :=
      mul_ne_zero
        (sub_ne_zero.mpr (hP_K.1.2.ne (Fin.ne_of_val_ne (by simp [Fin.val_castSucc]; omega))))
        (sub_ne_zero.mpr (hP_K.1.2.ne (Fin.succ_ne_zero k)))
    have e1 := hRST k; have e2 := hRST' k
    rw [mul_assoc (rstRTypeI q d k), mul_assoc (rstSTypeI q d k)] at e1
    rw [hθs_K, mul_assoc (rstRTypeI q d k), mul_assoc (rstSTypeI q d k),
      ← h0, ← hd1, ← hκ] at e2
    exact (div_left_inj₀ hden).mp (e1.trans e2.symm)

/-- Endpoint-intersection-number compatibility criterion on $\Omega(\theta^*)$ for Type
$\mathrm{I}$ over an arbitrary field $F$. -/
theorem isOmegaCompatible_iff_invVal_and_interA_endpoints_typeI
    {θstar : Fin (d + 1) → F} {A B : Matrix (Fin (d + 1)) (Fin (d + 1)) F}
    {Φ Φ' : LeonardSys F (Fin (d + 1) → F) d}
    (hd : 3 ≤ d) (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ')
    (hT : HasLeonardSysType Φ .typeI) :
    IsOmegaCompatible θstar A B ↔
      Φ.invVal hd = Φ'.invVal hd ∧
        (Φ.interA 0 - Φ.theta 0) * (Φ.interA 0 - Φ.theta (Fin.last d)) =
          (Φ'.interA 0 - Φ'.theta 0) * (Φ'.interA 0 - Φ'.theta (Fin.last d)) ∧
        (Φ.interA (Fin.last d) - Φ.theta 0) * (Φ.interA (Fin.last d) - Φ.theta (Fin.last d)) =
          (Φ'.interA (Fin.last d) - Φ'.theta 0) *
            (Φ'.interA (Fin.last d) - Φ'.theta (Fin.last d)) :=
  (isOmegaCompatible_iff_invVal_and_endpoints_typeI hd hΦ hΦ' hT).trans <|
    and_congr_right' <|
      and_congr (splitSeq_zero_mul_eq_iff_interA_zero (by omega) hΦ hΦ')
        (splitSeq_last_mul_eq_iff_interA_last (by omega) hΦ hΦ')

end InvariantValueAndRST

section NonVacuityWitnesses

/-- Concrete diameter $d = 3$ Type-$\mathrm{I}$ witness over $\mathbb{Q}$ exhibiting a reduced
Leonard system on $\mathbb{Q}^4$ associated with $A \in \Omega(\theta^*)$ having basic sequence
$(0, 1, -1, 0, 1, -1, 0)$ with respect to $q = 2$ and nonzero invariant value $\kappa$. -/
theorem exists_isOmegaLeonardSys_typeI_fin_four :
    ∃ (θstar : Fin 4 → ℚ) (A : Matrix (Fin 4) (Fin 4) ℚ)
        (Φ : LeonardSys ℚ (Fin 4 → ℚ) 3),
      IsOmegaLeonardSys θstar A Φ ∧
        IsLeonardSysTypeIBasicSeq Φ 2 0 1 (-1) 0 1 (-1) 0 ∧
        IsTypeIReduced Φ 2 ∧
        Φ.invVal (le_refl 3) ≠ 0 := by
  let P : ParamArray ℚ 3 := typeIParamArray 2 0 1 (-1) 0 1 (-1) 0
  have hP : P.IsAdmissible := by
    refine (isAdmissible_typeIParamArray_iff (d := 3) (by norm_num : (2 : ℚ) ≠ 0)
      0 1 (-1) 0 1 (-1) 0).mpr ⟨fun i _ _ ↦ ne_of_gt (one_lt_pow₀ (by norm_num) (by omega)),
      fun i _ _ ↦ by linarith [zpow_pos (a := (2 : ℚ)) (by norm_num) (2 * i)],
      fun i _ _ ↦ by linarith [zpow_pos (a := (2 : ℚ)) (by norm_num) (2 * i)],
      fun i _ _ h0 ↦ ?_, fun i _ _ h0 ↦ ?_⟩
    · norm_num at h0
      linarith [zpow_pos (a := (2 : ℚ)) (by norm_num) (2 * (i : ℤ) - 3 - 1),
        zpow_pos (a := (2 : ℚ)) (by norm_num) (3 - 2 * (i : ℤ) + 1)]
    · norm_num at h0
      linarith [zpow_pos (a := (2 : ℚ)) (by norm_num) (2 * (i : ℤ) - 3 - 1),
        zpow_pos (a := (2 : ℚ)) (by norm_num) (3 - 2 * (i : ℤ) + 1)]
  obtain ⟨Ψ, hΨP⟩ := hP.exists_leonardSys
  obtain ⟨A, Φ, hΦ_omega, hiso⟩ := exists_isOmegaLeonardSys_isIsomorphic Ψ
  have hbasic : IsLeonardSysTypeIBasicSeq Φ 2 0 1 (-1) 0 1 (-1) 0 :=
    ⟨le_refl 3, by norm_num, by norm_num, Φ.isAdmissible_paramArray, hiso.paramArray_eq.trans hΨP⟩
  refine ⟨Ψ.thetaStar, A, Φ, hΦ_omega, hbasic, ⟨1, -1, 1, -1, 0, hbasic⟩, ?_⟩
  rw [hbasic.invVal_eq (le_refl 3)]; norm_num

end NonVacuityWitnesses

end Papers.arxiv_2112_13326
