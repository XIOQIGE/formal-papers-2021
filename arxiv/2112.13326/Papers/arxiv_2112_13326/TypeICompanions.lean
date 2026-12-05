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

public import Papers.arxiv_2112_13326.TypeIParam

import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Basic-Sequence Compatibility and Companions for Type I

Formalization of Sections 17 and 18 (`\label{sec:characterizetype1}` and
`\label{sec:companiontype1}`) of Kazumasa Nomura and Paul Terwilliger, *Compatibility and
companions for Leonard pairs* (`arXiv:2112.13326v1`), under standard Lean axioms:

1. **Basic-sequence characterization (`isOmegaCompatible_iff_typeIBasicSeq`)**: for Leonard
   systems $\Phi, \Phi'$ on $F^{d+1}$ associated with $A, B \in \Omega(\theta^*)$ and
   Type-$\mathrm{I}$ basic sequences wrt $q$, $A$ and $B$ are compatible iff $\mu h = \mu' h'$,
   $\tau(\mu + h) = \tau'(\mu' + h')$, and
   $\tau^2 + (\mu + h)^2 \mu^* h^* = \tau'^2 + (\mu' + h')^2 \mu^* h^*$.
2. **Compatibility equations (`typeICompat_eqns_iff_of_sq_eq`, `typeICompat_eqns_iff`,
   `typeICompat_eqns_iff_of_ringChar_eq_two`)**: five-branch resolution via $\sigma^2 = \mu^* h^*$
   (arbitrary characteristic, generalizing $\mathrm{char}(F) \neq 2$), three-branch collapse for
   $\mathrm{char}(F) = 2$, and shift/bond characterizations.
3. **Closed-form companion entries**: diagonal entries of $K = A - B$ across all branches in
   arbitrary characteristic and characteristic $2$, plus diameter-$3$ witnesses over $\mathbb{Q}$
   and $\overline{\mathbb{F}_2}$.

## Main declarations

- `IsOmegaLeonardSys.exists_typeIBasicSeq`, `isOmegaCompatible_iff_typeIBasicSeq`,
  `typeICompat_eqns_iff_of_sq_eq`, `typeICompat_eqns_iff`,
  `typeICompat_eqns_iff_of_ringChar_eq_two`, `isOmegaCompatible_iff_typeIBasicSeq_sol`.
- `companion_diag_typeI_sol3_of_mul_eq_one`, `companion_diag_typeI_sol4_of_mul_eq_one`,
  `companion_diag_typeI_sol5`, `companion_diag_typeI_sol3b_of_ringChar_eq_two`,
  `companion_diag_typeI_sol5b_of_ringChar_eq_two`.

## Source correspondence

- `main.tex` (`arXiv:2112.13326v1`), Section 17
  (`\label{sec:characterizetype1}`, lines 3658–3926):
  - Shared dual basic variables (lines 3666–3674): `IsOmegaLeonardSys.exists_typeIBasicSeq`.
  - `\label{thm:type1main}` (lines 3676–3720): `isOmegaCompatible_iff_typeIBasicSeq`.
  - `\label{thm:type1sol}` (lines 3728–3835): `typeICompat_eqns_iff_of_sq_eq`,
    `typeICompat_eqns_iff`, `isOmegaCompatible_iff_typeIBasicSeq_sol_of_sq_eq`,
    `isOmegaCompatible_iff_typeIBasicSeq_sol`.
  - Shift and bond comments (lines 3837–3842, 3922–3925):
    `exists_eq_add_smul_one_iff_typeIBasicSeq`,
    `exists_eq_bondPartner_add_smul_one_iff_typeIBasicSeq`.
  - `\label{thm:type1sol2}` (lines 3846–3920):
    `typeICompat_eqns_iff_of_ringChar_eq_two_of_sq_eq`,
    `typeICompat_eqns_iff_of_ringChar_eq_two`,
    `isOmegaCompatible_iff_typeIBasicSeq_sol_of_ringChar_eq_two_of_sq_eq`,
    `isOmegaCompatible_iff_typeIBasicSeq_sol_of_ringChar_eq_two`.
- `main.tex` (`arXiv:2112.13326v1`), Section 18
  (`\label{sec:companiontype1}`, lines 3952–4115):
  - Reduced shift and bond prose cases (lines 3976–3986, 4059–4062):
    `eq_and_companion_zero_of_typeIBasicSeq_sol1`,
    `eq_bondPartner_and_companion_diag_of_typeIBasicSeq_sol2`.
  - `\label{thm:ex2}` (lines 3992–4027): `companion_diag_typeI_sol3_of_mul_eq_one`,
    `companion_diag_typeI_sol4_of_mul_eq_one`,
    `companion_diag_typeI_sol3_and_sol4_of_mul_eq_one`.
  - `\label{thm:ex3}` & `\label{thm:ex3b}` (lines 4031–4053, 4091–4113):
    `companion_diag_typeI_sol5_of_mustar_eq_zero`,
    `companion_diag_typeI_sol5_of_hstar_eq_zero`, `companion_diag_typeI_sol5`,
    `companion_diag_typeI_sol5b_of_ringChar_eq_two`.
  - `\label{thm:ex2b}` (lines 4067–4086): `companion_diag_typeI_sol3b_of_ringChar_eq_two`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_13326

open Finset Matrix Module.End Polynomial

private lemma two_eq_zero_of_ringChar_eq_two {F : Type*} [Field F] (hc : ringChar F = 2) :
    (2 : F) = 0 := by
  have : CharP F 2 := hc ▸ ringChar.charP F
  exact CharTwo.two_eq_zero

private lemma neg_eq_self_of_ringChar_eq_two {F : Type*} [Field F] (hc : ringChar F = 2)
    (x : F) : -x = x := by
  linear_combination -x * two_eq_zero_of_ringChar_eq_two hc

private lemma exists_sq_eq_of_isAlgClosed {F : Type*} [Field F] [IsAlgClosed F] (a : F) :
    ∃ σ : F, σ ^ 2 = a := by
  have hdeg : (X ^ 2 - C a : F[X]).degree ≠ 0 := fun hd0 ↦ by
    have hc2 : (X ^ 2 - C a : F[X]).coeff 2 = 0 :=
      coeff_eq_zero_of_degree_lt (by rw [hd0]; decide)
    simp at hc2
  obtain ⟨σ, hroot⟩ := IsAlgClosed.exists_root (X ^ 2 - C a : F[X]) hdeg
  exact ⟨σ, sub_eq_zero.mp (by simpa [IsRoot.def] using hroot)⟩

private lemma pair_perm_of_add_eq_and_mul_eq {F : Type*} [Field F] {μ h μ' h' : F}
    (hadd : μ' + h' = μ + h) (hmul : μ' * h' = μ * h) :
    (μ' = μ ∧ h' = h) ∨ (μ' = h ∧ h' = μ) := by
  have hfac : (μ' - μ) * (μ' - h) = 0 := by
    linear_combination μ' * hadd - hmul
  rcases mul_eq_zero.mp hfac with h1 | h2
  · have hμ : μ' = μ := sub_eq_zero.mp h1
    exact Or.inl ⟨hμ, by linear_combination hadd - hμ⟩
  · have hμ : μ' = h := sub_eq_zero.mp h2
    exact Or.inr ⟨hμ, by linear_combination hadd - hμ⟩

private lemma zpow_sub_neg_ne_zero_of_basicSeq {F : Type*} [Field F] {d : ℕ}
    {P : ParamArray F d} {q δ μ h δstar μstar hstar τ : F}
    (hb : IsTypeIBasicSeq P q δ μ h δstar μstar hstar τ) {m : ℕ} (hm1 : 1 ≤ m) (hmd : m ≤ d) :
    q ^ (m : ℤ) - q ^ (-(m : ℤ)) ≠ 0 :=
  typeI_q_zpow_sub_neg_ne_zero hb.isAdmissible hb.hasParamArrayType hb.q_ne_zero
    (hb.fundConst_eq hb.three_le) hm1 hmd

section BasicSequenceCompatibility

variable {F : Type*} [Field F] {d : ℕ} {θstar : Fin (d + 1) → F}
  {A B : Matrix (Fin (d + 1)) (Fin (d + 1)) F}
  {Φ Φ' : LeonardSys F (Fin (d + 1) → F) d}

/-- If $\Phi$ and $\Phi'$ are associated with $A, B \in \Omega(\theta^*)$ and $\Phi$ has
Type-$\mathrm{I}$ basic sequence $(\delta, \mu, h, \delta^*, \mu^*, h^*, \tau)$ with respect to
$q$, then $\Phi'$ also has Type $\mathrm{I}$ with fundamental constant $q^2 + (q^2)^{-1}$ and
admits a basic sequence $(\delta', \mu', h', \delta^*, \mu^*, h^*, \tau')$ with respect to $q$. -/
theorem IsOmegaLeonardSys.exists_typeIBasicSeq
    {q δ μ h δstar μstar hstar τ : F}
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ')
    (hb : IsLeonardSysTypeIBasicSeq Φ q δ μ h δstar μstar hstar τ) :
    HasLeonardSysType Φ' .typeI ∧
      Φ'.fundConst hb.three_le = q ^ 2 + (q ^ 2)⁻¹ ∧
      ∃ δ' μ' h' τ' : F, IsLeonardSysTypeIBasicSeq Φ' q δ' μ' h' δstar μstar hstar τ' := by
  have hθs : Φ'.thetaStar = Φ.thetaStar := hΦ'.thetaStar_eq.trans hΦ.thetaStar_eq.symm
  obtain ⟨δ', μ', h', τ', hb'⟩ := hb.exists_of_thetaStar_eq hθs
  exact ⟨hb'.hasLeonardSysType, hb'.fundConst_eq hb.three_le, δ', μ', h', τ', hb'⟩

/-- Characterization of compatibility on $\Omega(\theta^*)$ for Type $\mathrm{I}$ in terms of the
basic sequences $(\delta, \mu, h, \delta^*, \mu^*, h^*, \tau)$ and
$(\delta', \mu', h', \delta^*, \mu^*, h^*, \tau')$ with respect to $q$. -/
theorem isOmegaCompatible_iff_typeIBasicSeq
    {q δ μ h δ' μ' h' δstar μstar hstar τ τ' : F}
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ')
    (hb : IsLeonardSysTypeIBasicSeq Φ q δ μ h δstar μstar hstar τ)
    (hb' : IsLeonardSysTypeIBasicSeq Φ' q δ' μ' h' δstar μstar hstar τ') :
    IsOmegaCompatible θstar A B ↔
      μ * h = μ' * h' ∧
        τ * (μ + h) = τ' * (μ' + h') ∧
        τ ^ 2 + (μ + h) ^ 2 * μstar * hstar = τ' ^ 2 + (μ' + h') ^ 2 * μstar * hstar := by
  have hd : 3 ≤ d := hb.three_le
  have hq : q ≠ 0 := hb.q_ne_zero
  have hq1 : q - q⁻¹ ≠ 0 := by
    simpa [zpow_one, zpow_neg_one] using zpow_sub_neg_ne_zero_of_basicSeq hb (m := 1) (by omega)
      (by omega)
  have hq2 : q ^ (2 : ℤ) - q ^ (-2 : ℤ) ≠ 0 :=
    zpow_sub_neg_ne_zero_of_basicSeq hb (m := 2) (by omega) (by omega)
  have hqd : q ^ (d : ℤ) - q ^ (-(d : ℤ)) ≠ 0 :=
    zpow_sub_neg_ne_zero_of_basicSeq hb (m := d) (by omega) le_rfl
  have hqd1 : q ^ ((d : ℤ) - 1) - q ^ (1 - (d : ℤ)) ≠ 0 := by
    have h := zpow_sub_neg_ne_zero_of_basicSeq hb (m := d - 1) (by omega) (by omega)
    rwa [show ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 by omega,
      show -((d : ℤ) - 1) = 1 - (d : ℤ) by ring] at h
  have hms_ne : μstar - hstar ≠ 0 := sub_ne_zero.mpr <| by
    simpa using hb.mustar_ne_mul_zpow 0 (by omega) (by omega)
  have hκ_iff : Φ.invVal hd = Φ'.invVal hd ↔ μ * h = μ' * h' := by
    rw [hb.invVal_eq hd, hb'.invVal_eq hd, mul_assoc (μ * h), mul_assoc (μ' * h')]
    exact mul_left_inj' (mul_ne_zero (pow_ne_zero 2 hq1) (pow_ne_zero 2 hq2))
  let X : F := q ^ ((d : ℤ) - 1)
  have hXinv : q ^ (1 - (d : ℤ)) = X⁻¹ := by
    rw [show 1 - (d : ℤ) = -((d : ℤ) - 1) by ring, zpow_neg]
  let C : F := (q - q⁻¹) ^ 2 * (q ^ (d : ℤ) - q ^ (-(d : ℤ))) ^ 2
  have hC_ne : C ≠ 0 := mul_ne_zero (pow_ne_zero 2 hq1) (pow_ne_zero 2 hqd)
  have hsplit0 : ∀ {δ₀ μ₀ h₀ τ₀ : F} {Ψ : LeonardSys F (Fin (d + 1) → F) d},
      IsLeonardSysTypeIBasicSeq Ψ q δ₀ μ₀ h₀ δstar μstar hstar τ₀ →
      Ψ.firstSplitSeq ⟨0, by omega⟩ * Ψ.secondSplitSeq ⟨0, by omega⟩ =
        C * ((τ₀ - μ₀ * μstar * X⁻¹ - h₀ * hstar * X) *
          (τ₀ - h₀ * μstar * X⁻¹ - μ₀ * hstar * X)) := by
    intro δ₀ μ₀ h₀ τ₀ Ψ hΨ
    rw [← Ψ.paramArray_varphi, ← Ψ.paramArray_phi, hΨ.paramArray_eq,
      typeIParamArray_varphi, typeIParamArray_phi]
    dsimp only [C]
    simp only [CharP.cast_eq_zero, zero_add, zpow_one, zpow_neg_one,
      show (d : ℤ) - 1 + 1 = (d : ℤ) by ring, show 1 - (d : ℤ) - 1 = -(d : ℤ) by ring,
      show 2 * (1 : ℤ) - (d : ℤ) - 1 = 1 - (d : ℤ) by ring,
      show (d : ℤ) - 2 * (1 : ℤ) + 1 = (d : ℤ) - 1 by ring, hXinv]
    change ((q - q⁻¹) * (q ^ (d : ℤ) - q ^ (-(d : ℤ))) *
        (τ₀ - μ₀ * μstar * X⁻¹ - h₀ * hstar * X)) *
      ((q - q⁻¹) * (q ^ (d : ℤ) - q ^ (-(d : ℤ))) *
        (τ₀ - h₀ * μstar * X⁻¹ - μ₀ * hstar * X)) = _
    ring
  have hsplitd : ∀ {δ₀ μ₀ h₀ τ₀ : F} {Ψ : LeonardSys F (Fin (d + 1) → F) d},
      IsLeonardSysTypeIBasicSeq Ψ q δ₀ μ₀ h₀ δstar μstar hstar τ₀ →
      Ψ.firstSplitSeq ⟨d - 1, by omega⟩ * Ψ.secondSplitSeq ⟨d - 1, by omega⟩ =
        C * ((τ₀ - μ₀ * μstar * X - h₀ * hstar * X⁻¹) *
          (τ₀ - h₀ * μstar * X - μ₀ * hstar * X⁻¹)) := by
    intro δ₀ μ₀ h₀ τ₀ Ψ hΨ
    rw [← Ψ.paramArray_varphi, ← Ψ.paramArray_phi, hΨ.paramArray_eq,
      typeIParamArray_varphi, typeIParamArray_phi]
    dsimp only [C]
    rw [show ((d - 1 : ℕ) : ℤ) + 1 = (d : ℤ) by omega,
      show (d : ℤ) - (d : ℤ) + 1 = 1 by ring, show (d : ℤ) - (d : ℤ) - 1 = -1 by ring,
      zpow_one, zpow_neg_one, show 2 * (d : ℤ) - (d : ℤ) - 1 = (d : ℤ) - 1 by ring,
      show (d : ℤ) - 2 * (d : ℤ) + 1 = 1 - (d : ℤ) by ring, hXinv]
    change ((q ^ (d : ℤ) - q ^ (-(d : ℤ))) * (q - q⁻¹) *
        (τ₀ - μ₀ * μstar * X - h₀ * hstar * X⁻¹)) *
      ((q ^ (d : ℤ) - q ^ (-(d : ℤ))) * (q - q⁻¹) *
        (τ₀ - h₀ * μstar * X - μ₀ * hstar * X⁻¹)) = _
    ring
  rw [isOmegaCompatible_iff_invVal_and_endpoints_typeI hd hΦ hΦ' hb.hasLeonardSysType, hκ_iff,
    hsplit0 hb, hsplit0 hb', hsplitd hb, hsplitd hb']
  refine and_congr_right fun hmh ↦ ?_
  have hdiff12 :
      C * ((τ - μ * μstar * X⁻¹ - h * hstar * X) * (τ - h * μstar * X⁻¹ - μ * hstar * X)) -
        C * ((τ' - μ' * μstar * X⁻¹ - h' * hstar * X) *
          (τ' - h' * μstar * X⁻¹ - μ' * hstar * X)) -
        (C * ((τ - μ * μstar * X - h * hstar * X⁻¹) * (τ - h * μstar * X - μ * hstar * X⁻¹)) -
          C * ((τ' - μ' * μstar * X - h' * hstar * X⁻¹) *
            (τ' - h' * μstar * X - μ' * hstar * X⁻¹))) =
        C * (X - X⁻¹) * (μstar - hstar) * (τ * (μ + h) - τ' * (μ' + h')) := by
    linear_combination C * (μstar ^ 2 * (X⁻¹ ^ 2 - X ^ 2) + hstar ^ 2 * (X ^ 2 - X⁻¹ ^ 2)) * hmh
  have hdiff1 : ∀ (hτm : τ * (μ + h) = τ' * (μ' + h')),
      C * ((τ - μ * μstar * X⁻¹ - h * hstar * X) * (τ - h * μstar * X⁻¹ - μ * hstar * X)) -
        C * ((τ' - μ' * μstar * X⁻¹ - h' * hstar * X) *
          (τ' - h' * μstar * X⁻¹ - μ' * hstar * X)) =
        C * (τ ^ 2 + (μ + h) ^ 2 * μstar * hstar -
          (τ' ^ 2 + (μ' + h') ^ 2 * μstar * hstar)) := fun hτm ↦ by
    have hXX : X * X⁻¹ = 1 := mul_inv_cancel₀ (zpow_ne_zero _ hq)
    linear_combination -C * (μstar * X⁻¹ + hstar * X) * hτm +
      C * (μstar ^ 2 * X⁻¹ ^ 2 + hstar ^ 2 * X ^ 2 - 2 * μstar * hstar) * hmh +
      C * ((μ ^ 2 + h ^ 2 - μ' ^ 2 - h' ^ 2) * μstar * hstar) * hXX
  have hXX_ne : X - X⁻¹ ≠ 0 := by rwa [← hXinv]
  constructor
  · rintro ⟨heq0, heqd⟩
    have h0 : C * (X - X⁻¹) * (μstar - hstar) * (τ * (μ + h) - τ' * (μ' + h')) = 0 := by
      rw [← hdiff12, heq0, heqd, sub_self, sub_self, sub_self]
    have hτm : τ * (μ + h) = τ' * (μ' + h') := sub_eq_zero.mp <|
      (mul_eq_zero.mp h0).resolve_left (mul_ne_zero (mul_ne_zero hC_ne hXX_ne) hms_ne)
    have h1 : C * (τ ^ 2 + (μ + h) ^ 2 * μstar * hstar -
        (τ' ^ 2 + (μ' + h') ^ 2 * μstar * hstar)) = 0 := by rw [← hdiff1 hτm, heq0, sub_self]
    exact ⟨hτm, sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hC_ne)⟩
  · rintro ⟨hτm, hτ2⟩
    have heq0 :
        C * ((τ - μ * μstar * X⁻¹ - h * hstar * X) * (τ - h * μstar * X⁻¹ - μ * hstar * X)) =
          C * ((τ' - μ' * μstar * X⁻¹ - h' * hstar * X) *
            (τ' - h' * μstar * X⁻¹ - μ' * hstar * X)) :=
      sub_eq_zero.mp (by rw [hdiff1 hτm, hτ2, sub_self, mul_zero])
    refine ⟨heq0, sub_eq_zero.mp ?_⟩
    have hsub := hdiff12
    rw [heq0, sub_self, hτm, sub_self, mul_zero] at hsub
    linear_combination -hsub

/-- Algebraic resolution of the Type-$\mathrm{I}$ compatibility equations over an arbitrary field
$F$ (valid in arbitrary characteristic) in terms of any square root $\sigma \in F$ satisfying
$\sigma^2 = \mu^* h^*$. -/
theorem typeICompat_eqns_iff_of_sq_eq {μ h τ μ' h' τ' μstar hstar σ : F}
    (hσ : σ ^ 2 = μstar * hstar) :
    (μ * h = μ' * h' ∧
      τ * (μ + h) = τ' * (μ' + h') ∧
      τ ^ 2 + (μ + h) ^ 2 * μstar * hstar = τ' ^ 2 + (μ' + h') ^ 2 * μstar * hstar) ↔
      (τ' = τ ∧ ((μ' = μ ∧ h' = h) ∨ (μ' = h ∧ h' = μ))) ∨
      (τ' = -τ ∧ ((μ' = -μ ∧ h' = -h) ∨ (μ' = -h ∧ h' = -μ))) ∨
      (μstar * hstar ≠ 0 ∧ μ' * h' = μ * h ∧ μ' + h' = τ * σ⁻¹ ∧ τ' = (μ + h) * σ) ∨
      (μstar * hstar ≠ 0 ∧ μ' * h' = μ * h ∧ μ' + h' = -τ * σ⁻¹ ∧ τ' = -(μ + h) * σ) ∨
      (μstar * hstar = 0 ∧ τ' = 0 ∧ τ = 0 ∧ μ' * h' = μ * h) := by
  constructor
  · rintro ⟨hmh, hτm, hτ2⟩
    have hclaim : τ' ^ 2 = τ ^ 2 → τ ≠ 0 →
        (τ' = τ ∧ ((μ' = μ ∧ h' = h) ∨ (μ' = h ∧ h' = μ))) ∨
          (τ' = -τ ∧ ((μ' = -μ ∧ h' = -h) ∨ (μ' = -h ∧ h' = -μ))) := by
      intro hsq hτ_ne
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | hneg
      · exact Or.inl ⟨rfl,
          pair_perm_of_add_eq_and_mul_eq (mul_left_cancel₀ hτ_ne hτm.symm) hmh.symm⟩
      · have hadd : μ' + h' = -μ + -h :=
          mul_left_cancel₀ hτ_ne (by rw [hneg] at hτm; linear_combination hτm)
        exact Or.inr ⟨hneg, pair_perm_of_add_eq_and_mul_eq hadd (by linear_combination -hmh)⟩
    by_cases hms : μstar * hstar = 0
    · have hsq : τ' ^ 2 = τ ^ 2 := by
        linear_combination -hτ2 + ((μ + h) ^ 2 - (μ' + h') ^ 2) * hms
      by_cases hτ0 : τ = 0
      · exact Or.inr (Or.inr (Or.inr (Or.inr
          ⟨hms, sq_eq_zero_iff.mp (by rw [hsq, hτ0, sq, zero_mul]), hτ0, hmh.symm⟩)))
      · rcases hclaim hsq hτ0 with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
    · have hσ_ne : σ ≠ 0 := fun h0 ↦ hms (by rw [← hσ, h0, sq, zero_mul])
      have hquartic : (τ ^ 2 - τ' ^ 2) * (τ' ^ 2 - (μ + h) ^ 2 * (μstar * hstar)) = 0 := by
        linear_combination
          τ' ^ 2 * hτ2 - (τ * (μ + h) + τ' * (μ' + h')) * (μstar * hstar) * hτm
      rcases mul_eq_zero.mp hquartic with haux1 | haux2
      · have hsq : τ' ^ 2 = τ ^ 2 := (sub_eq_zero.mp haux1).symm
        by_cases hτ0 : τ = 0
        · have hτ'0 : τ' = 0 := sq_eq_zero_iff.mp (by rw [hsq, hτ0, sq, zero_mul])
          have hadd_sq : (μ' + h') ^ 2 = (μ + h) ^ 2 := mul_right_cancel₀ hms <| by
            rw [hτ0, hτ'0] at hτ2; linear_combination -hτ2
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hadd_sq with hadd | hadd_neg
          · exact Or.inl ⟨by rw [hτ'0, hτ0], pair_perm_of_add_eq_and_mul_eq hadd hmh.symm⟩
          · exact Or.inr (Or.inl ⟨by rw [hτ'0, hτ0, neg_zero],
              pair_perm_of_add_eq_and_mul_eq (by linear_combination hadd_neg)
                (by linear_combination -hmh)⟩)
        · rcases hclaim hsq hτ0 with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
      · have hτ'_sq : τ' ^ 2 = ((μ + h) * σ) ^ 2 := by
          linear_combination sub_eq_zero.mp haux2 - (μ + h) ^ 2 * hσ
        have hτ_sq : τ ^ 2 = ((μ' + h') * σ) ^ 2 := by
          linear_combination hτ2 + sub_eq_zero.mp haux2 - (μ' + h') ^ 2 * hσ
        by_cases hτ0 : τ = 0
        · have hadd0 : μ' + h' = 0 := (mul_eq_zero.mp
            (sq_eq_zero_iff.mp (by rw [← hτ_sq, hτ0, sq, zero_mul]))).resolve_right hσ_ne
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hτ'_sq with hτ'_pos | hτ'_neg
          · exact Or.inr (Or.inr (Or.inl ⟨hms, hmh.symm, by rw [hadd0, hτ0, zero_mul], hτ'_pos⟩))
          · exact Or.inr (Or.inr (Or.inr (Or.inl
              ⟨hms, hmh.symm, by rw [hadd0, hτ0, neg_zero, zero_mul],
                by linear_combination hτ'_neg⟩)))
        · have hadd_ne : μ' + h' ≠ 0 := fun h0 ↦ hτ0 <| sq_eq_zero_iff.mp <| by
            rw [hτ_sq, h0, zero_mul, sq, zero_mul]
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hτ_sq with haux4 | haux5
          · exact Or.inr (Or.inr (Or.inl ⟨hms, hmh.symm,
              by rw [haux4, mul_assoc, mul_inv_cancel₀ hσ_ne, mul_one],
              mul_left_cancel₀ hadd_ne (by linear_combination -hτm + (μ + h) * haux4)⟩))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hms, hmh.symm,
              by rw [haux5]; linear_combination -(μ' + h') * mul_inv_cancel₀ hσ_ne,
              mul_left_cancel₀ hadd_ne (by linear_combination -hτm + (μ + h) * haux5)⟩)))
  · rintro (⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
        ⟨hms, hmh, hsum, rfl⟩ | ⟨hms, hmh, hsum, rfl⟩ | ⟨hms, rfl, rfl, hmh⟩)
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨by ring, by ring, by ring⟩
    · exact ⟨by ring, by ring, by ring⟩
    · exact ⟨by ring, by ring, by ring⟩
    · have hσ_ne : σ ≠ 0 := fun h0 ↦ hms (by rw [← hσ, h0, sq, zero_mul])
      refine ⟨hmh.symm, by rw [hsum]; linear_combination -τ * (μ + h) * mul_inv_cancel₀ hσ_ne, ?_⟩
      rw [hsum]; field_simp [hσ_ne]; linear_combination (τ ^ 2 - (μ + h) ^ 2 * σ ^ 2) * hσ
    · have hσ_ne : σ ≠ 0 := fun h0 ↦ hms (by rw [← hσ, h0, sq, zero_mul])
      refine ⟨hmh.symm, by rw [hsum]; linear_combination -τ * (μ + h) * mul_inv_cancel₀ hσ_ne, ?_⟩
      rw [hsum]; field_simp [hσ_ne]; linear_combination (τ ^ 2 - (μ + h) ^ 2 * σ ^ 2) * hσ
    · exact ⟨hmh.symm, by ring, by linear_combination ((μ + h) ^ 2 - (μ' + h') ^ 2) * hms⟩

/-- Resolution of the Type-$\mathrm{I}$ compatibility equations over an algebraically closed field
$F$ (valid in arbitrary characteristic). -/
theorem typeICompat_eqns_iff [IsAlgClosed F] {μ h τ μ' h' τ' μstar hstar : F} :
    (μ * h = μ' * h' ∧
      τ * (μ + h) = τ' * (μ' + h') ∧
      τ ^ 2 + (μ + h) ^ 2 * μstar * hstar = τ' ^ 2 + (μ' + h') ^ 2 * μstar * hstar) ↔
      (τ' = τ ∧ ((μ' = μ ∧ h' = h) ∨ (μ' = h ∧ h' = μ))) ∨
      (τ' = -τ ∧ ((μ' = -μ ∧ h' = -h) ∨ (μ' = -h ∧ h' = -μ))) ∨
      (∃ σ : F, σ ^ 2 = μstar * hstar ∧
        ((μstar * hstar ≠ 0 ∧ μ' * h' = μ * h ∧ μ' + h' = τ * σ⁻¹ ∧ τ' = (μ + h) * σ) ∨
          (μstar * hstar ≠ 0 ∧ μ' * h' = μ * h ∧ μ' + h' = -τ * σ⁻¹ ∧ τ' = -(μ + h) * σ))) ∨
      (μstar * hstar = 0 ∧ τ' = 0 ∧ τ = 0 ∧ μ' * h' = μ * h) := by
  obtain ⟨σ₀, hσ₀⟩ := exists_sq_eq_of_isAlgClosed (μstar * hstar)
  constructor
  · intro heqns
    rcases (typeICompat_eqns_iff_of_sq_eq hσ₀).mp heqns with h1 | h2 | h3 | h4 | h5
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl ⟨σ₀, hσ₀, Or.inl h3⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨σ₀, hσ₀, Or.inr h4⟩))
    · exact Or.inr (Or.inr (Or.inr h5))
  · rintro (h1 | h2 | ⟨σ, hσ, h3 | h4⟩ | h5)
    · exact (typeICompat_eqns_iff_of_sq_eq hσ₀).mpr (Or.inl h1)
    · exact (typeICompat_eqns_iff_of_sq_eq hσ₀).mpr (Or.inr (Or.inl h2))
    · exact (typeICompat_eqns_iff_of_sq_eq hσ).mpr (Or.inr (Or.inr (Or.inl h3)))
    · exact (typeICompat_eqns_iff_of_sq_eq hσ).mpr (Or.inr (Or.inr (Or.inr (Or.inl h4))))
    · exact (typeICompat_eqns_iff_of_sq_eq hσ₀).mpr (Or.inr (Or.inr (Or.inr (Or.inr h5))))

/-- Combined five-branch compatibility criterion on $\Omega(\theta^*)$ for Type-$\mathrm{I}$ basic
sequences given an explicit square root $\sigma^2 = \mu^* h^*$. -/
theorem isOmegaCompatible_iff_typeIBasicSeq_sol_of_sq_eq
    {q δ μ h δ' μ' h' δstar μstar hstar τ τ' σ : F}
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ')
    (hb : IsLeonardSysTypeIBasicSeq Φ q δ μ h δstar μstar hstar τ)
    (hb' : IsLeonardSysTypeIBasicSeq Φ' q δ' μ' h' δstar μstar hstar τ')
    (hσ : σ ^ 2 = μstar * hstar) :
    IsOmegaCompatible θstar A B ↔
      (τ' = τ ∧ ((μ' = μ ∧ h' = h) ∨ (μ' = h ∧ h' = μ))) ∨
      (τ' = -τ ∧ ((μ' = -μ ∧ h' = -h) ∨ (μ' = -h ∧ h' = -μ))) ∨
      (μstar * hstar ≠ 0 ∧ μ' * h' = μ * h ∧ μ' + h' = τ * σ⁻¹ ∧ τ' = (μ + h) * σ) ∨
      (μstar * hstar ≠ 0 ∧ μ' * h' = μ * h ∧ μ' + h' = -τ * σ⁻¹ ∧ τ' = -(μ + h) * σ) ∨
      (μstar * hstar = 0 ∧ τ' = 0 ∧ τ = 0 ∧ μ' * h' = μ * h) :=
  (isOmegaCompatible_iff_typeIBasicSeq hΦ hΦ' hb hb').trans (typeICompat_eqns_iff_of_sq_eq hσ)

/-- Combined five-branch compatibility criterion on $\Omega(\theta^*)$ for Type-$\mathrm{I}$ basic
sequences over an algebraically closed field $F$. -/
theorem isOmegaCompatible_iff_typeIBasicSeq_sol [IsAlgClosed F]
    {q δ μ h δ' μ' h' δstar μstar hstar τ τ' : F}
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ')
    (hb : IsLeonardSysTypeIBasicSeq Φ q δ μ h δstar μstar hstar τ)
    (hb' : IsLeonardSysTypeIBasicSeq Φ' q δ' μ' h' δstar μstar hstar τ') :
    IsOmegaCompatible θstar A B ↔
      (τ' = τ ∧ ((μ' = μ ∧ h' = h) ∨ (μ' = h ∧ h' = μ))) ∨
      (τ' = -τ ∧ ((μ' = -μ ∧ h' = -h) ∨ (μ' = -h ∧ h' = -μ))) ∨
      (∃ σ : F, σ ^ 2 = μstar * hstar ∧
        ((μstar * hstar ≠ 0 ∧ μ' * h' = μ * h ∧ μ' + h' = τ * σ⁻¹ ∧ τ' = (μ + h) * σ) ∨
          (μstar * hstar ≠ 0 ∧ μ' * h' = μ * h ∧ μ' + h' = -τ * σ⁻¹ ∧ τ' = -(μ + h) * σ))) ∨
      (μstar * hstar = 0 ∧ τ' = 0 ∧ τ = 0 ∧ μ' * h' = μ * h) :=
  (isOmegaCompatible_iff_typeIBasicSeq hΦ hΦ' hb hb').trans typeICompat_eqns_iff

/-- Basic-sequence characterization of scalar shifts $B = A + \zeta I$ on $\Omega(\theta^*)$ for
Type $\mathrm{I}$ (valid in arbitrary characteristic): there exists $\zeta \in F$ with
$B = A + \zeta I$ iff $\tau' = \tau$ and $(\mu', h')$ is a permutation of $(\mu, h)$. -/
theorem exists_eq_add_smul_one_iff_typeIBasicSeq
    {q δ μ h δ' μ' h' δstar μstar hstar τ τ' : F}
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ')
    (hb : IsLeonardSysTypeIBasicSeq Φ q δ μ h δstar μstar hstar τ)
    (hb' : IsLeonardSysTypeIBasicSeq Φ' q δ' μ' h' δstar μstar hstar τ') :
    (∃ ζ : F, B = A + ζ • 1) ↔
      τ' = τ ∧ ((μ' = μ ∧ h' = h) ∨ (μ' = h ∧ h' = μ)) := by
  constructor
  · rintro ⟨ζ, rfl⟩
    let Ψ := Φ.affine 1 ζ 1 0 one_ne_zero one_ne_zero
    have hΨ_omega : IsOmegaLeonardSys θstar (A + ζ • 1) Ψ := hΦ.add_smul_one ζ
    have hbΨ : IsLeonardSysTypeIBasicSeq Ψ q (δ + ζ) μ h δstar μstar hstar τ := by
      simpa only [one_mul, add_zero] using hb.affine 1 ζ 1 0 one_ne_zero one_ne_zero
    rcases hΨ_omega.eq_or_eq_ddown hΦ' with rfl | rfl
    · rcases hb'.eq hbΨ with ⟨_, rfl, rfl, _, _, _, rfl⟩; exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
    · rcases hb'.eq hbΨ.ddown with ⟨_, rfl, rfl, _, _, _, rfl⟩; exact ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
  · rintro ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · refine (exists_eq_add_smul_one_iff_splitSeq hΦ hΦ').mpr (Or.inl fun k ↦ ?_)
      simp only [← Φ.paramArray_varphi, ← Φ.paramArray_phi, ← Φ'.paramArray_varphi,
        ← Φ'.paramArray_phi, hb.paramArray_eq, hb'.paramArray_eq, typeIParamArray_varphi,
        typeIParamArray_phi, and_self]
    · refine (exists_eq_add_smul_one_iff_splitSeq hΦ hΦ').mpr (Or.inr fun k ↦ ?_)
      simp only [← Φ.paramArray_varphi, ← Φ.paramArray_phi, ← Φ'.paramArray_varphi,
        ← Φ'.paramArray_phi, hb.paramArray_eq, hb'.paramArray_eq, typeIParamArray_varphi,
        typeIParamArray_phi, and_self]

/-- Basic-sequence characterization of shifted bond partners $B = A^\vee + \zeta I$ on
$\Omega(\theta^*)$ for Type $\mathrm{I}$: there exists $\zeta \in F$ with
$B = A^\vee + \zeta I$ if and only if $\tau' = -\tau$ and $(\mu', h')$ is a permutation of
$(-\mu, -h)$. -/
theorem exists_eq_bondPartner_add_smul_one_iff_typeIBasicSeq
    {q δ μ h δ' μ' h' δstar μstar hstar τ τ' : F}
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ')
    (hb : IsLeonardSysTypeIBasicSeq Φ q δ μ h δstar μstar hstar τ)
    (hb' : IsLeonardSysTypeIBasicSeq Φ' q δ' μ' h' δstar μstar hstar τ') :
    (∃ ζ : F, B = bondPartner A + ζ • 1) ↔
      τ' = -τ ∧ ((μ' = -μ ∧ h' = -h) ∨ (μ' = -h ∧ h' = -μ)) :=
  exists_eq_add_smul_one_iff_typeIBasicSeq hΦ.bondPartner hΦ' hb.bondPartner hb'

/-- Characteristic-$2$ resolution of the Type-$\mathrm{I}$ compatibility equations given an
explicit square root $\sigma \in F$ satisfying $\sigma^2 = \mu^* h^*$. -/
theorem typeICompat_eqns_iff_of_ringChar_eq_two_of_sq_eq (hc : ringChar F = 2)
    {μ h τ μ' h' τ' μstar hstar σ : F} (hσ : σ ^ 2 = μstar * hstar) :
    (μ * h = μ' * h' ∧
      τ * (μ + h) = τ' * (μ' + h') ∧
      τ ^ 2 + (μ + h) ^ 2 * μstar * hstar = τ' ^ 2 + (μ' + h') ^ 2 * μstar * hstar) ↔
      (τ' = τ ∧ ((μ' = μ ∧ h' = h) ∨ (μ' = h ∧ h' = μ))) ∨
      (μstar * hstar ≠ 0 ∧ μ' * h' = μ * h ∧ μ' + h' = τ * σ⁻¹ ∧ τ' = (μ + h) * σ) ∨
      (μstar * hstar = 0 ∧ τ' = 0 ∧ τ = 0 ∧ μ' * h' = μ * h) := by
  rw [typeICompat_eqns_iff_of_sq_eq hσ]
  simp only [neg_eq_self_of_ringChar_eq_two hc]; tauto

/-- Characteristic-$2$ resolution of the Type-$\mathrm{I}$ compatibility equations over an
algebraically closed field $F$. -/
theorem typeICompat_eqns_iff_of_ringChar_eq_two [IsAlgClosed F] (hc : ringChar F = 2)
    {μ h τ μ' h' τ' μstar hstar : F} :
    (μ * h = μ' * h' ∧
      τ * (μ + h) = τ' * (μ' + h') ∧
      τ ^ 2 + (μ + h) ^ 2 * μstar * hstar = τ' ^ 2 + (μ' + h') ^ 2 * μstar * hstar) ↔
      (τ' = τ ∧ ((μ' = μ ∧ h' = h) ∨ (μ' = h ∧ h' = μ))) ∨
      (∃ σ : F, σ ^ 2 = μstar * hstar ∧
        μstar * hstar ≠ 0 ∧ μ' * h' = μ * h ∧ μ' + h' = τ * σ⁻¹ ∧ τ' = (μ + h) * σ) ∨
      (μstar * hstar = 0 ∧ τ' = 0 ∧ τ = 0 ∧ μ' * h' = μ * h) := by
  obtain ⟨σ₀, hσ₀⟩ := exists_sq_eq_of_isAlgClosed (μstar * hstar)
  constructor
  · intro heqns
    rcases (typeICompat_eqns_iff_of_ringChar_eq_two_of_sq_eq hc hσ₀).mp heqns with h1 | h3 | h5
    · exact Or.inl h1
    · exact Or.inr (Or.inl ⟨σ₀, hσ₀, h3⟩)
    · exact Or.inr (Or.inr h5)
  · rintro (h1 | ⟨σ, hσ, h3⟩ | h5)
    · exact (typeICompat_eqns_iff_of_ringChar_eq_two_of_sq_eq hc hσ₀).mpr (Or.inl h1)
    · exact (typeICompat_eqns_iff_of_ringChar_eq_two_of_sq_eq hc hσ).mpr (Or.inr (Or.inl h3))
    · exact (typeICompat_eqns_iff_of_ringChar_eq_two_of_sq_eq hc hσ₀).mpr (Or.inr (Or.inr h5))

/-- Combined characteristic-$2$ three-branch compatibility criterion on $\Omega(\theta^*)$ for
Type-$\mathrm{I}$ basic sequences given $\sigma^2 = \mu^* h^*$. -/
theorem isOmegaCompatible_iff_typeIBasicSeq_sol_of_ringChar_eq_two_of_sq_eq
    (hc : ringChar F = 2) {q δ μ h δ' μ' h' δstar μstar hstar τ τ' σ : F}
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ')
    (hb : IsLeonardSysTypeIBasicSeq Φ q δ μ h δstar μstar hstar τ)
    (hb' : IsLeonardSysTypeIBasicSeq Φ' q δ' μ' h' δstar μstar hstar τ')
    (hσ : σ ^ 2 = μstar * hstar) :
    IsOmegaCompatible θstar A B ↔
      (τ' = τ ∧ ((μ' = μ ∧ h' = h) ∨ (μ' = h ∧ h' = μ))) ∨
      (μstar * hstar ≠ 0 ∧ μ' * h' = μ * h ∧ μ' + h' = τ * σ⁻¹ ∧ τ' = (μ + h) * σ) ∨
      (μstar * hstar = 0 ∧ τ' = 0 ∧ τ = 0 ∧ μ' * h' = μ * h) :=
  (isOmegaCompatible_iff_typeIBasicSeq hΦ hΦ' hb hb').trans
    (typeICompat_eqns_iff_of_ringChar_eq_two_of_sq_eq hc hσ)

/-- Combined characteristic-$2$ three-branch compatibility criterion on $\Omega(\theta^*)$ for
Type-$\mathrm{I}$ basic sequences over an algebraically closed field $F$. -/
theorem isOmegaCompatible_iff_typeIBasicSeq_sol_of_ringChar_eq_two [IsAlgClosed F]
    (hc : ringChar F = 2) {q δ μ h δ' μ' h' δstar μstar hstar τ τ' : F}
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ')
    (hb : IsLeonardSysTypeIBasicSeq Φ q δ μ h δstar μstar hstar τ)
    (hb' : IsLeonardSysTypeIBasicSeq Φ' q δ' μ' h' δstar μstar hstar τ') :
    IsOmegaCompatible θstar A B ↔
      (τ' = τ ∧ ((μ' = μ ∧ h' = h) ∨ (μ' = h ∧ h' = μ))) ∨
      (∃ σ : F, σ ^ 2 = μstar * hstar ∧
        μstar * hstar ≠ 0 ∧ μ' * h' = μ * h ∧ μ' + h' = τ * σ⁻¹ ∧ τ' = (μ + h) * σ) ∨
      (μstar * hstar = 0 ∧ τ' = 0 ∧ τ = 0 ∧ μ' * h' = μ * h) :=
  (isOmegaCompatible_iff_typeIBasicSeq hΦ hΦ' hb hb').trans
    (typeICompat_eqns_iff_of_ringChar_eq_two hc)

end BasicSequenceCompatibility

section ReducedTypeICompanions

variable {F : Type*} [Field F] {d : ℕ} {θstar : Fin (d + 1) → F}
  {A B : Matrix (Fin (d + 1)) (Fin (d + 1)) F}
  {Φ Φ' : LeonardSys F (Fin (d + 1) → F) d}

private lemma zpow_two_mul_sq (q : F) (a : ℤ) : q ^ (2 * a) = (q ^ a) ^ 2 := by
  rw [mul_comm, zpow_mul, zpow_ofNat]

private lemma single_fraction_eq {t N P R Q : F} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hpoly : (t * P + N) * Q = R * P) : t + N / P = R / Q := by
  apply mul_right_cancel₀ (mul_ne_zero hP hQ)
  have cP : N / P * (P * Q) = N * Q := by rw [← mul_assoc, div_mul_cancel₀ N hP]
  have cQ : R / Q * (P * Q) = R * P := by rw [mul_comm P Q, ← mul_assoc, div_mul_cancel₀ R hQ]
  linear_combination hpoly + cP - cQ

private lemma same_den_sub_eq_div {A₁ A₂ D R Q : F} (hD : D ≠ 0) (hQ : Q ≠ 0)
    (hpoly : (A₁ - A₂) * Q = R * D) : A₁ / D - A₂ / D = R / Q := by
  apply mul_right_cancel₀ (mul_ne_zero hD hQ)
  have c1 : A₁ / D * (D * Q) = A₁ * Q := by rw [← mul_assoc, div_mul_cancel₀ A₁ hD]
  have c2 : A₂ / D * (D * Q) = A₂ * Q := by rw [← mul_assoc, div_mul_cancel₀ A₂ hD]
  have cQ : R / Q * (D * Q) = R * D := by rw [mul_comm D Q, ← mul_assoc, div_mul_cancel₀ R hQ]
  linear_combination hpoly + c1 - c2 - cQ

/-- Nonvanishing of $\mu^* - q^s$ and $\mu^* + q^s$ for all $1 - d \le s \le d - 1$ whenever a
Type-$\mathrm{I}$ basic sequence satisfies $\mu^* h^* = 1$. -/
theorem IsLeonardSysTypeIBasicSeq.mustar_sub_and_add_zpow_ne_zero
    {V : Type*} [AddCommGroup V] [Module F V] {Ψ : LeonardSys F V d}
    {q δ μ h δstar μstar hstar τ : F}
    (hb : IsLeonardSysTypeIBasicSeq Ψ q δ μ h δstar μstar hstar τ)
    (hmh_star : μstar * hstar = 1) {s : ℤ} (hs1 : 1 - (d : ℤ) ≤ s) (hs2 : s ≤ (d : ℤ) - 1) :
    μstar - q ^ s ≠ 0 ∧ μstar + q ^ s ≠ 0 := by
  have hμs_ne : μstar ≠ 0 := left_ne_zero_of_mul (hmh_star.trans_ne one_ne_zero)
  have hne := hb.mustar_ne_mul_zpow s hs1 hs2
  have hprod : (μstar - q ^ s) * (μstar + q ^ s) ≠ 0 := fun h0 ↦ hne <| by
    apply mul_left_cancel₀ hμs_ne
    rw [← mul_assoc, hmh_star, one_mul, zpow_two_mul_sq]; linear_combination h0
  exact ⟨left_ne_zero_of_mul hprod, right_ne_zero_of_mul hprod⟩

private lemma reduced_typeI_interA_zero {V : Type*} [AddCommGroup V] [Module F V]
    {Ψ : LeonardSys F V d} {q μ h μstar hstar τ : F}
    (hb : IsLeonardSysTypeIBasicSeq Ψ q 0 μ h 0 μstar hstar τ) :
    (μstar * q ^ (1 - (d : ℤ)) - hstar * q ^ ((d : ℤ) - 1) ≠ 0) ∧
      Ψ.interA 0 =
        ((μ + h) * (μstar * q - hstar * q⁻¹) - (q ^ (d : ℤ) - q ^ (-(d : ℤ))) * τ) /
          (μstar * q ^ (1 - (d : ℤ)) - hstar * q ^ ((d : ℤ) - 1)) := by
  have hd : 3 ≤ d := hb.three_le
  have hq : q ≠ 0 := hb.q_ne_zero
  have hqd : q ^ (d : ℤ) ≠ 0 := zpow_ne_zero (d : ℤ) hq
  have hθs_ne : Ψ.thetaStar 0 - Ψ.thetaStar ⟨1, by omega⟩ ≠ 0 :=
    sub_ne_zero.mpr (Ψ.injective_thetaStar.ne (Fin.ne_of_val_ne (by simp)))
  have hθs_eq : Ψ.thetaStar 0 - Ψ.thetaStar ⟨1, by omega⟩ =
      -(q - q⁻¹) * (μstar * q ^ (1 - (d : ℤ)) - hstar * q ^ ((d : ℤ) - 1)) := by
    rw [← Ψ.paramArray_thetaStar, hb.paramArray_eq, typeIParamArray_thetaStar_sub hq]
    simp only [Fin.val_zero, CharP.cast_eq_zero, Nat.cast_one, zero_sub, sub_zero, zero_add,
      zpow_one, zpow_neg_one]; ring
  have hD_ne : μstar * q ^ (1 - (d : ℤ)) - hstar * q ^ ((d : ℤ) - 1) ≠ 0 :=
    right_ne_zero_of_mul (hθs_eq ▸ hθs_ne)
  refine ⟨hD_ne, ?_⟩
  rw [(interA_eq_of_firstSplitSeq Ψ (by omega)).1, ← Ψ.paramArray_theta,
    ← Ψ.paramArray_varphi, hb.paramArray_eq, typeIParamArray_theta, typeIParamArray_varphi]
  refine single_fraction_eq hθs_ne hD_ne ?_
  rw [hθs_eq]; dsimp only
  simp only [Fin.val_zero, CharP.cast_eq_zero, mul_zero, zero_add, zero_sub, sub_zero, zpow_one,
    show (d : ℤ) - 1 + 1 = (d : ℤ) by ring, show 1 - (d : ℤ) - 1 = -(d : ℤ) by ring,
    show 2 * (1 : ℤ) - (d : ℤ) - 1 = 1 - (d : ℤ) by ring,
    show (d : ℤ) - 2 * (1 : ℤ) + 1 = (d : ℤ) - 1 by ring,
    show q ^ (1 - (d : ℤ)) = q * (q ^ (d : ℤ))⁻¹ by rw [zpow_sub₀ hq, zpow_one, div_eq_mul_inv],
    show q ^ ((d : ℤ) - 1) = q ^ (d : ℤ) * q⁻¹ by rw [zpow_sub₀ hq, zpow_one, div_eq_mul_inv],
    zpow_neg]
  field_simp [hq, hqd]; ring

private lemma reduced_typeI_interA_last {V : Type*} [AddCommGroup V] [Module F V]
    {Ψ : LeonardSys F V d} {q μ h μstar hstar τ : F}
    (hb : IsLeonardSysTypeIBasicSeq Ψ q 0 μ h 0 μstar hstar τ) :
    (μstar * q ^ ((d : ℤ) - 1) - hstar * q ^ (1 - (d : ℤ)) ≠ 0) ∧
      Ψ.interA (Fin.last d) =
        ((μ + h) * (μstar * q⁻¹ - hstar * q) + (q ^ (d : ℤ) - q ^ (-(d : ℤ))) * τ) /
          (μstar * q ^ ((d : ℤ) - 1) - hstar * q ^ (1 - (d : ℤ))) := by
  have hd : 3 ≤ d := hb.three_le
  have hq : q ≠ 0 := hb.q_ne_zero
  have hqd : q ^ (d : ℤ) ≠ 0 := zpow_ne_zero (d : ℤ) hq
  have hθs_ne : Ψ.thetaStar (Fin.last d) - Ψ.thetaStar ⟨d - 1, by omega⟩ ≠ 0 :=
    sub_ne_zero.mpr (Ψ.injective_thetaStar.ne (Fin.ne_of_val_ne (by simp; omega)))
  have hθs_eq : Ψ.thetaStar (Fin.last d) - Ψ.thetaStar ⟨d - 1, by omega⟩ =
      (q - q⁻¹) * (μstar * q ^ ((d : ℤ) - 1) - hstar * q ^ (1 - (d : ℤ))) := by
    rw [← Ψ.paramArray_thetaStar, hb.paramArray_eq, typeIParamArray_thetaStar_sub hq,
      Fin.val_last, show ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 by omega,
      show (d : ℤ) - ((d : ℤ) - 1) = 1 by ring, show (d : ℤ) - 1 - (d : ℤ) = -1 by ring,
      show (d : ℤ) + ((d : ℤ) - 1) - (d : ℤ) = (d : ℤ) - 1 by ring,
      show (d : ℤ) - (d : ℤ) - ((d : ℤ) - 1) = 1 - (d : ℤ) by ring, zpow_one, zpow_neg_one]
  have hD_ne : μstar * q ^ ((d : ℤ) - 1) - hstar * q ^ (1 - (d : ℤ)) ≠ 0 :=
    right_ne_zero_of_mul (hθs_eq ▸ hθs_ne)
  refine ⟨hD_ne, ?_⟩
  have hinter := (interA_eq_of_firstSplitSeq Ψ (by omega)).2.2
  change Ψ.interA (Fin.last d) = Ψ.theta (Fin.last d) +
    Ψ.firstSplitSeq ⟨d - 1, by omega⟩ /
      (Ψ.thetaStar (Fin.last d) - Ψ.thetaStar ⟨d - 1, by omega⟩) at hinter
  rw [hinter, ← Ψ.paramArray_theta, ← Ψ.paramArray_varphi, hb.paramArray_eq,
    typeIParamArray_theta, typeIParamArray_varphi]
  refine single_fraction_eq hθs_ne hD_ne ?_
  rw [hθs_eq]; dsimp only
  rw [Fin.val_last, show ((d - 1 : ℕ) : ℤ) + 1 = (d : ℤ) by omega,
    show 2 * (d : ℤ) - (d : ℤ) = (d : ℤ) by ring, show (d : ℤ) - 2 * (d : ℤ) = -(d : ℤ) by ring,
    show (d : ℤ) - (d : ℤ) + 1 = 1 by ring, show (d : ℤ) - (d : ℤ) - 1 = -1 by ring,
    show -(d : ℤ) + 1 = 1 - (d : ℤ) by ring, zpow_one, zpow_neg_one, zero_add,
    show q ^ (1 - (d : ℤ)) = q * (q ^ (d : ℤ))⁻¹ by rw [zpow_sub₀ hq, zpow_one, div_eq_mul_inv],
    show q ^ ((d : ℤ) - 1) = q ^ (d : ℤ) * q⁻¹ by rw [zpow_sub₀ hq, zpow_one, div_eq_mul_inv],
    zpow_neg]
  field_simp [hq, hqd]; ring

private lemma reduced_typeI_interA_mid {V : Type*} [AddCommGroup V] [Module F V]
    {Ψ : LeonardSys F V d} {q μ h μstar hstar τ : F}
    (hb : IsLeonardSysTypeIBasicSeq Ψ q 0 μ h 0 μstar hstar τ)
    {i : Fin (d + 1)} (hi1 : 1 ≤ (i : ℕ)) (hid : (i : ℕ) ≤ d - 1) :
    (μstar * (q ^ (i : ℤ)) ^ 4 - hstar * q ^ 2 * (q ^ (d : ℤ)) ^ 2 ≠ 0) ∧
      (μstar * q ^ 2 * (q ^ (i : ℤ)) ^ 4 - hstar * (q ^ (d : ℤ)) ^ 2 ≠ 0) ∧
      Ψ.interA i =
        ((μ + h) * (q ^ (i : ℤ)) ^ 2 * q ^ (d : ℤ) *
            (q ^ 2 * (μstar ^ 2 * (q ^ (i : ℤ)) ^ 4 + hstar ^ 2 * (q ^ (d : ℤ)) ^ 2) +
              μstar * hstar * (q ^ 2 * ((q ^ (i : ℤ)) ^ 4 + (q ^ (d : ℤ)) ^ 2) -
                (q ^ 2 + 1) * (q ^ (i : ℤ)) ^ 2 * (1 + q ^ 2 * (q ^ (d : ℤ)) ^ 2))) +
          τ * q * (q ^ (i : ℤ)) ^ 2 *
            ((μstar * (q ^ (i : ℤ)) ^ 4 + hstar * (q ^ (d : ℤ)) ^ 2) *
                (1 + q ^ 2 * (q ^ (d : ℤ)) ^ 2) -
              (μstar + hstar) * (q ^ (i : ℤ)) ^ 2 * (q ^ (d : ℤ)) ^ 2 * (1 + q ^ 2))) /
          ((μstar * (q ^ (i : ℤ)) ^ 4 - hstar * q ^ 2 * (q ^ (d : ℤ)) ^ 2) *
            (μstar * q ^ 2 * (q ^ (i : ℤ)) ^ 4 - hstar * (q ^ (d : ℤ)) ^ 2)) := by
  have hd : 3 ≤ d := hb.three_le
  have hq : q ≠ 0 := hb.q_ne_zero
  let u : F := q ^ (i : ℤ)
  let v : F := q ^ (d : ℤ)
  have hu : u ≠ 0 := zpow_ne_zero (i : ℤ) hq
  have hv : v ≠ 0 := zpow_ne_zero (d : ℤ) hq
  have hq1 : q - q⁻¹ ≠ 0 := by
    simpa [zpow_one, zpow_neg_one] using zpow_sub_neg_ne_zero_of_basicSeq hb (m := 1) (by omega)
      (by omega)
  have hz1 : q ^ (2 * (i : ℤ) - (d : ℤ)) = u ^ 2 * v⁻¹ := by
    rw [zpow_sub₀ hq, zpow_two_mul_sq, div_eq_mul_inv]
  have hz2 : q ^ ((d : ℤ) - 2 * (i : ℤ)) = v * (u ^ 2)⁻¹ := by
    rw [zpow_sub₀ hq, zpow_two_mul_sq, div_eq_mul_inv]
  have hz3 : q ^ (2 * (i : ℤ) - (d : ℤ) - 1) = u ^ 2 * v⁻¹ * q⁻¹ := by
    rw [zpow_sub₀ hq, hz1, zpow_one, div_eq_mul_inv]
  have hz4 : q ^ ((d : ℤ) - 2 * (i : ℤ) + 1) = v * (u ^ 2)⁻¹ * q := by
    rw [zpow_add₀ hq, hz2, zpow_one]
  have hz5 : q ^ (2 * (i : ℤ) - (d : ℤ) + 1) = u ^ 2 * v⁻¹ * q := by
    rw [zpow_add₀ hq, hz1, zpow_one]
  have hz6 : q ^ ((d : ℤ) - 2 * (i : ℤ) - 1) = v * (u ^ 2)⁻¹ * q⁻¹ := by
    rw [zpow_sub₀ hq, hz2, zpow_one, div_eq_mul_inv]
  have hθs_prev_ne : Ψ.thetaStar i - Ψ.thetaStar ⟨(i : ℕ) - 1, by omega⟩ ≠ 0 :=
    sub_ne_zero.mpr (Ψ.injective_thetaStar.ne (Fin.ne_of_val_ne (by dsimp; omega)))
  have hθs_next_ne : Ψ.thetaStar i - Ψ.thetaStar ⟨(i : ℕ) + 1, by omega⟩ ≠ 0 :=
    sub_ne_zero.mpr (Ψ.injective_thetaStar.ne (Fin.ne_of_val_ne (by dsimp; omega)))
  let D₁ : F := μstar * (u ^ 2 * v⁻¹ * q⁻¹) - hstar * (v * (u ^ 2)⁻¹ * q)
  let D₂ : F := μstar * (u ^ 2 * v⁻¹ * q) - hstar * (v * (u ^ 2)⁻¹ * q⁻¹)
  have hθs_prev : Ψ.thetaStar i - Ψ.thetaStar ⟨(i : ℕ) - 1, by omega⟩ = (q - q⁻¹) * D₁ := by
    rw [← Ψ.paramArray_thetaStar, hb.paramArray_eq, typeIParamArray_thetaStar_sub hq,
      show (((i : ℕ) - 1 : ℕ) : ℤ) = (i : ℤ) - 1 by omega,
      show (i : ℤ) - ((i : ℤ) - 1) = 1 by ring, show (i : ℤ) - 1 - (i : ℤ) = -1 by ring,
      show (i : ℤ) + ((i : ℤ) - 1) - (d : ℤ) = 2 * (i : ℤ) - (d : ℤ) - 1 by ring,
      show (d : ℤ) - (i : ℤ) - ((i : ℤ) - 1) = (d : ℤ) - 2 * (i : ℤ) + 1 by ring,
      zpow_one, zpow_neg_one, hz3, hz4]
  have hθs_next : Ψ.thetaStar i - Ψ.thetaStar ⟨(i : ℕ) + 1, by omega⟩ = -(q - q⁻¹) * D₂ := by
    rw [← Ψ.paramArray_thetaStar, hb.paramArray_eq, typeIParamArray_thetaStar_sub hq,
      show (((i : ℕ) + 1 : ℕ) : ℤ) = (i : ℤ) + 1 by push_cast; rfl,
      show (i : ℤ) - ((i : ℤ) + 1) = -1 by ring, show (i : ℤ) + 1 - (i : ℤ) = 1 by ring,
      show (i : ℤ) + ((i : ℤ) + 1) - (d : ℤ) = 2 * (i : ℤ) - (d : ℤ) + 1 by ring,
      show (d : ℤ) - (i : ℤ) - ((i : ℤ) + 1) = (d : ℤ) - 2 * (i : ℤ) - 1 by ring,
      zpow_one, zpow_neg_one, hz5, hz6]; ring
  have hD₁ : D₁ ≠ 0 := right_ne_zero_of_mul (hθs_prev ▸ hθs_prev_ne)
  have hD₂ : D₂ ≠ 0 := right_ne_zero_of_mul (hθs_next ▸ hθs_next_ne)
  let E₁ : F := μstar * u ^ 4 - hstar * q ^ 2 * v ^ 2
  let E₂ : F := μstar * q ^ 2 * u ^ 4 - hstar * v ^ 2
  have hE₁ : E₁ = u ^ 2 * v * q * D₁ := by dsimp [E₁, D₁]; field_simp [hq, hu, hv]
  have hE₂ : E₂ = u ^ 2 * v * q * D₂ := by dsimp [E₂, D₂]; field_simp [hq, hu, hv]
  have hE₁_ne : E₁ ≠ 0 :=
    hE₁ ▸ mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hu) hv) hq) hD₁
  have hE₂_ne : E₂ ≠ 0 :=
    hE₂ ▸ mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hu) hv) hq) hD₂
  refine ⟨hE₁_ne, hE₂_ne, ?_⟩
  rw [(interA_eq_of_firstSplitSeq Ψ (by omega)).2.1 i (by omega) (by omega), hθs_prev, hθs_next,
    ← Ψ.paramArray_theta, ← Ψ.paramArray_varphi, hb.paramArray_eq,
    typeIParamArray_theta, typeIParamArray_varphi, typeIParamArray_varphi]
  dsimp only
  rw [zero_add, hz1, hz2, show (((i : ℕ) - 1 : ℕ) : ℤ) + 1 = (i : ℤ) by omega,
    show ((i : ℕ) : ℤ) + 1 = (i : ℤ) + 1 from rfl, hz3, hz4,
    show 2 * ((i : ℤ) + 1) - (d : ℤ) - 1 = 2 * (i : ℤ) - (d : ℤ) + 1 by ring,
    show (d : ℤ) - 2 * ((i : ℤ) + 1) + 1 = (d : ℤ) - 2 * (i : ℤ) - 1 by ring, hz5, hz6,
    show q ^ (-(i : ℤ)) = u⁻¹ from zpow_neg q (i : ℤ),
    show q ^ ((d : ℤ) - (i : ℤ) + 1) = v * u⁻¹ * q by
      rw [zpow_add₀ hq, zpow_sub₀ hq, zpow_one, div_eq_mul_inv],
    show q ^ ((i : ℤ) - (d : ℤ) - 1) = u * v⁻¹ * q⁻¹ by
      rw [zpow_sub₀ hq, zpow_sub₀ hq, zpow_one, div_eq_mul_inv, div_eq_mul_inv],
    show q ^ ((i : ℤ) + 1) = u * q by rw [zpow_add₀ hq, zpow_one],
    show q ^ (-((i : ℤ) + 1)) = u⁻¹ * q⁻¹ by
      rw [neg_add, zpow_add₀ hq, zpow_neg, zpow_neg_one],
    show q ^ ((d : ℤ) - ((i : ℤ) + 1) + 1) = v * u⁻¹ by
      rw [show (d : ℤ) - ((i : ℤ) + 1) + 1 = (d : ℤ) - (i : ℤ) by ring, zpow_sub₀ hq,
        div_eq_mul_inv],
    show q ^ ((i : ℤ) + 1 - (d : ℤ) - 1) = u * v⁻¹ by
      rw [show (i : ℤ) + 1 - (d : ℤ) - 1 = (i : ℤ) - (d : ℤ) by ring, zpow_sub₀ hq,
        div_eq_mul_inv],
    neg_mul, div_neg, ← sub_eq_add_neg]
  have hu_def : q ^ (i : ℤ) = u := rfl
  have hv_def : q ^ (d : ℤ) = v := rfl
  rw [hu_def, hv_def]
  apply mul_right_cancel₀ (mul_ne_zero hq1 (mul_ne_zero hE₁_ne hE₂_ne))
  have hc1 : ∀ x : F, x / ((q - q⁻¹) * D₁) * ((q - q⁻¹) * (E₁ * E₂)) =
      x * (u ^ 2 * v * q * E₂) := fun x ↦ by
    rw [show x / ((q - q⁻¹) * D₁) * ((q - q⁻¹) * (E₁ * E₂)) =
      x / ((q - q⁻¹) * D₁) * (((q - q⁻¹) * D₁) * (u ^ 2 * v * q * E₂)) by rw [hE₁]; ring,
      ← mul_assoc, div_mul_cancel₀ x (mul_ne_zero hq1 hD₁)]
  have hc2 : ∀ x : F, x / ((q - q⁻¹) * D₂) * ((q - q⁻¹) * (E₁ * E₂)) =
      x * (u ^ 2 * v * q * E₁) := fun x ↦ by
    rw [show x / ((q - q⁻¹) * D₂) * ((q - q⁻¹) * (E₁ * E₂)) =
      x / ((q - q⁻¹) * D₂) * (((q - q⁻¹) * D₂) * (u ^ 2 * v * q * E₁)) by rw [hE₂]; ring,
      ← mul_assoc, div_mul_cancel₀ x (mul_ne_zero hq1 hD₂)]
  have hc3 : ∀ y : F, y / (E₁ * E₂) * ((q - q⁻¹) * (E₁ * E₂)) = y * (q - q⁻¹) := fun y ↦ by
    rw [mul_comm (q - q⁻¹), ← mul_assoc, div_mul_cancel₀ y (mul_ne_zero hE₁_ne hE₂_ne)]
  rw [sub_mul, add_mul, hc1, hc2, hc3]; dsimp only [E₁, E₂]; field_simp [hq, hu, hv]; ring

/-- For reduced Type-$\mathrm{I}$ Leonard systems $\Phi, \Phi'$ associated with
$A, B \in \Omega(\theta^*)$, if $\tau' = \tau$ and $(\mu', h')$ is a permutation of $(\mu, h)$,
then $B = A$ and the companion $K = A - B$ is $0$. -/
theorem eq_and_companion_zero_of_typeIBasicSeq_sol1
    {q μ h μ' h' μstar hstar τ τ' : F}
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ')
    (hb : IsLeonardSysTypeIBasicSeq Φ q 0 μ h 0 μstar hstar τ)
    (hb' : IsLeonardSysTypeIBasicSeq Φ' q 0 μ' h' 0 μstar hstar τ')
    (hsol : τ' = τ ∧ ((μ' = μ ∧ h' = h) ∨ (μ' = h ∧ h' = μ))) :
    B = A ∧ A - B = 0 ∧ IsOmegaCompanion θstar A (A - B) := by
  obtain ⟨ζ, rfl⟩ := (exists_eq_add_smul_one_iff_typeIBasicSeq hΦ hΦ' hb hb').mpr hsol
  let Ψ := Φ.affine 1 ζ 1 0 one_ne_zero one_ne_zero
  have hΨ_omega : IsOmegaLeonardSys θstar (A + ζ • 1) Ψ := hΦ.add_smul_one ζ
  have hbΨ : IsLeonardSysTypeIBasicSeq Ψ q ζ μ h 0 μstar hstar τ := by
    simpa only [one_mul, zero_add, add_zero] using hb.affine 1 ζ 1 0 one_ne_zero one_ne_zero
  have hζ0 : ζ = 0 := by
    rcases hΨ_omega.eq_or_eq_ddown hΦ' with rfl | rfl
    · exact (hb'.eq hbΨ).1.symm
    · exact (hb'.eq hbΨ.ddown).1.symm
  subst hζ0
  have hself : IsOmegaCompatible θstar A A :=
    (isOmegaCompatible_iff_sub_isDiag hΦ.mem_omegaSet hΦ.mem_omegaSet).mpr
      (by rw [sub_self]; exact isDiag_zero)
  simp only [zero_smul, add_zero, sub_self, true_and]
  exact (sub_self A) ▸ hself.isOmegaCompanion_sub

/-- For reduced Type-$\mathrm{I}$ Leonard systems $\Phi, \Phi'$ associated with
$A, B \in \Omega(\theta^*)$, if $\tau' = -\tau$ and $(\mu', h')$ is a permutation of $(-\mu, -h)$,
then $B = A^\vee$ and $K = A - B$ is a diagonal companion with $K_{i, i} = 2 a_i$. -/
theorem eq_bondPartner_and_companion_diag_of_typeIBasicSeq_sol2
    {q μ h μ' h' μstar hstar τ τ' : F}
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ')
    (hb : IsLeonardSysTypeIBasicSeq Φ q 0 μ h 0 μstar hstar τ)
    (hb' : IsLeonardSysTypeIBasicSeq Φ' q 0 μ' h' 0 μstar hstar τ')
    (hsol : τ' = -τ ∧ ((μ' = -μ ∧ h' = -h) ∨ (μ' = -h ∧ h' = -μ))) :
    B = bondPartner A ∧ IsOmegaCompanion θstar A (A - B) ∧ (A - B).IsDiag ∧
      ∀ i : Fin (d + 1), (A - B) i i = 2 * Φ.interA i := by
  have hb_bond : IsLeonardSysTypeIBasicSeq (leonardSysBondPartner Φ) q 0 (-μ) (-h) 0 μstar hstar
      (-τ) := by simpa only [neg_zero] using hb.bondPartner
  obtain ⟨rfl, -, -⟩ :=
    eq_and_companion_zero_of_typeIBasicSeq_sol1 hΦ.bondPartner hΦ' hb_bond hb' hsol
  have hcomp : IsOmegaCompatible θstar A (bondPartner A) :=
    isOmegaCompatible_bondPartner hΦ.mem_omegaSet
  have hbond : IsBonded A (bondPartner A) :=
    isBonded_bondPartner hΦ.mem_omegaSet.1.isIrredTridiagonal
  rcases (isBonded_iff_sub_isDiag_and_diag_eq_of_mem_omegaSet hΦ.mem_omegaSet
    (bondPartner_mem_omegaSet hΦ.mem_omegaSet)).mp hbond with ⟨hdiag, hentries⟩
  exact ⟨rfl, hcomp.isOmegaCompanion_sub, hdiag,
    fun i ↦ (hentries i).trans (by rw [hΦ.diag_eq_interA i])⟩

private lemma companion_diag_typeI_sol_eps_mid_ring {R : Type*} [CommRing R]
    {q u v μ h τ μstar hstar ε : R} (hmh : μstar * hstar = 1) (hε : ε = -1 ∨ ε = 1) :
    (u ^ 2 * (μ + h + ε * τ) *
      (v * (q ^ 2 * (μstar ^ 2 * u ^ 4 + hstar ^ 2 * v ^ 2) +
          μstar * hstar * (q ^ 2 * (u ^ 4 + v ^ 2) -
            (q ^ 2 + 1) * u ^ 2 * (1 + q ^ 2 * v ^ 2))) +
        ε * q * ((μstar * u ^ 4 + hstar * v ^ 2) * (1 + q ^ 2 * v ^ 2) -
          (μstar + hstar) * u ^ 2 * v ^ 2 * (1 + q ^ 2)))) *
      (μstar * q * u ^ 2 + ε * v) * (μstar * u ^ 2 + ε * q * v) * μstar ^ 2 =
    u ^ 2 * (μ + h + ε * τ) * (μstar * q * v + ε) * (μstar + ε * q * v) *
      ((μstar * u ^ 4 - hstar * q ^ 2 * v ^ 2) * (μstar * q ^ 2 * u ^ 4 - hstar * v ^ 2)) *
      μstar ^ 2 := by
  set A := q ^ 2 * (u ^ 4 + v ^ 2) - (q ^ 2 + 1) * u ^ 2 * (1 + q ^ 2 * v ^ 2)
  set B := (μstar * u ^ 4 + hstar * v ^ 2) * (1 + q ^ 2 * v ^ 2) -
    (μstar + hstar) * u ^ 2 * v ^ 2 * (1 + q ^ 2)
  have hE12 : ((μstar * u ^ 4 - hstar * q ^ 2 * v ^ 2) *
      (μstar * q ^ 2 * u ^ 4 - hstar * v ^ 2)) * μstar ^ 2 =
      (μstar ^ 2 * u ^ 4 - q ^ 2 * v ^ 2) * (μstar ^ 2 * q ^ 2 * u ^ 4 - v ^ 2) := by
    rw [show ((μstar * u ^ 4 - hstar * q ^ 2 * v ^ 2) *
        (μstar * q ^ 2 * u ^ 4 - hstar * v ^ 2)) * μstar ^ 2 =
      (μstar ^ 2 * u ^ 4 - (μstar * hstar) * q ^ 2 * v ^ 2) *
        (μstar ^ 2 * q ^ 2 * u ^ 4 - (μstar * hstar) * v ^ 2) by ring, hmh, one_mul, one_mul]
  have hCS : (q ^ 2 * (μstar ^ 2 * u ^ 4 + hstar ^ 2 * v ^ 2) + μstar * hstar * A) *
      μstar ^ 2 = q ^ 2 * (μstar ^ 4 * u ^ 4 + v ^ 2) + μstar ^ 2 * A := by
    rw [show (q ^ 2 * (μstar ^ 2 * u ^ 4 + hstar ^ 2 * v ^ 2) + μstar * hstar * A) * μstar ^ 2 =
      q ^ 2 * (μstar ^ 4 * u ^ 4 + (μstar * hstar) ^ 2 * v ^ 2) +
        (μstar * hstar) * μstar ^ 2 * A by ring, hmh, one_pow, one_mul, one_mul]
  have hCT : B * μstar ^ 2 = (μstar ^ 3 * u ^ 4 + μstar * v ^ 2) * (1 + q ^ 2 * v ^ 2) -
      (μstar ^ 3 + μstar) * u ^ 2 * v ^ 2 * (1 + q ^ 2) := by
    dsimp [B]
    linear_combination ((1 + q ^ 2 * v ^ 2) - (1 + q ^ 2) * u ^ 2) * μstar * v ^ 2 * hmh
  have hfac : (v * (q ^ 2 * (μstar ^ 4 * u ^ 4 + v ^ 2) + μstar ^ 2 * A) +
        ε * q * ((μstar ^ 3 * u ^ 4 + μstar * v ^ 2) * (1 + q ^ 2 * v ^ 2) -
          (μstar ^ 3 + μstar) * u ^ 2 * v ^ 2 * (1 + q ^ 2))) *
        (μstar * q * u ^ 2 + ε * v) * (μstar * u ^ 2 + ε * q * v) =
      (μstar * q * v + ε) * (μstar + ε * q * v) *
        ((μstar ^ 2 * u ^ 4 - q ^ 2 * v ^ 2) * (μstar ^ 2 * q ^ 2 * u ^ 4 - v ^ 2)) := by
    dsimp only [A]; rcases hε with rfl | rfl <;> ring
  rw [show (u ^ 2 * (μ + h + ε * τ) * (v * (q ^ 2 * (μstar ^ 2 * u ^ 4 + hstar ^ 2 * v ^ 2) +
        μstar * hstar * A) + ε * q * B)) *
      (μstar * q * u ^ 2 + ε * v) * (μstar * u ^ 2 + ε * q * v) * μstar ^ 2 =
    u ^ 2 * (μ + h + ε * τ) *
      ((v * ((q ^ 2 * (μstar ^ 2 * u ^ 4 + hstar ^ 2 * v ^ 2) + μstar * hstar * A) * μstar ^ 2) +
        ε * q * (B * μstar ^ 2)) *
        (μstar * q * u ^ 2 + ε * v) * (μstar * u ^ 2 + ε * q * v)) by ring,
    hCS, hCT, hfac, ← hE12]
  ring

private lemma companion_diag_typeI_sol_eps
    {q μ h μ' h' μstar hstar τ τ' ε : F}
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ')
    (hb : IsLeonardSysTypeIBasicSeq Φ q 0 μ h 0 μstar hstar τ)
    (hb' : IsLeonardSysTypeIBasicSeq Φ' q 0 μ' h' 0 μstar hstar τ')
    (hmh_star : μstar * hstar = 1) (hε : ε = -1 ∨ ε = 1)
    (hsum : μ' + h' = -ε * τ) (hτ' : τ' = -ε * (μ + h)) :
    (A - B) 0 0 =
        q ^ (d : ℤ) * (μstar + ε * q ^ (-(d : ℤ) - 1)) * (μ + h + ε * τ) /
          (μstar + ε * q ^ ((d : ℤ) - 1)) ∧
      (∀ i : Fin (d + 1), 1 ≤ (i : ℕ) → (i : ℕ) ≤ d - 1 →
        (A - B) i i =
          q ^ ((d : ℤ) - 2 * (i : ℤ)) * (μstar + ε * q ^ (-(d : ℤ) - 1)) *
            (μstar + ε * q ^ ((d : ℤ) + 1)) * (μ + h + ε * τ) /
            ((μstar + ε * q ^ ((d : ℤ) - 2 * (i : ℤ) - 1)) *
              (μstar + ε * q ^ ((d : ℤ) - 2 * (i : ℤ) + 1)))) ∧
      (A - B) (Fin.last d) (Fin.last d) =
        q ^ (-(d : ℤ)) * (μstar + ε * q ^ ((d : ℤ) + 1)) * (μ + h + ε * τ) /
          (μstar + ε * q ^ (1 - (d : ℤ))) := by
  have hd : 3 ≤ d := hb.three_le
  have hq : q ≠ 0 := hb.q_ne_zero
  have hqd : q ^ (d : ℤ) ≠ 0 := zpow_ne_zero (d : ℤ) hq
  have hμs_ne : μstar ≠ 0 := left_ne_zero_of_mul (hmh_star.trans_ne one_ne_zero)
  have hhstar : hstar = μstar⁻¹ := eq_inv_of_mul_eq_one_right hmh_star
  have hden_eps : ∀ {s : ℤ}, 1 - (d : ℤ) ≤ s → s ≤ (d : ℤ) - 1 → μstar + ε * q ^ s ≠ 0 := by
    intro s hs1 hs2
    rcases hb.mustar_sub_and_add_zpow_ne_zero hmh_star hs1 hs2 with ⟨hsub, hadd⟩
    rcases hε with rfl | rfl <;> [simpa [sub_eq_add_neg] using hsub; simpa using hadd]
  refine ⟨?_, ?_, ?_⟩
  · rcases reduced_typeI_interA_zero hb with ⟨hD0, ha0⟩
    rcases reduced_typeI_interA_zero hb' with ⟨_, ha0'⟩
    rw [hΦ.sub_diag_eq_interA_sub hΦ' 0, ha0, ha0', hsum, hτ']
    refine same_den_sub_eq_div hD0 (hden_eps (by omega) le_rfl) ?_
    simp only [hhstar,
      show q ^ (-(d : ℤ) - 1) = (q ^ (d : ℤ))⁻¹ * q⁻¹ by
        rw [sub_eq_add_neg, zpow_add₀ hq, zpow_neg, zpow_neg_one],
      show q ^ ((d : ℤ) - 1) = q ^ (d : ℤ) * q⁻¹ by
        rw [zpow_sub₀ hq, zpow_one, div_eq_mul_inv],
      show q ^ (1 - (d : ℤ)) = q * (q ^ (d : ℤ))⁻¹ by
        rw [zpow_sub₀ hq, zpow_one, div_eq_mul_inv], zpow_neg]
    field_simp [hq, hqd, hμs_ne]; rcases hε with rfl | rfl <;> ring
  · intro i hi1 hid
    let u : F := q ^ (i : ℤ)
    let v : F := q ^ (d : ℤ)
    have hu : u ≠ 0 := zpow_ne_zero (i : ℤ) hq
    have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu
    rcases reduced_typeI_interA_mid hb hi1 hid with ⟨hE1, hE2, hai⟩
    rcases reduced_typeI_interA_mid hb' hi1 hid with ⟨_, _, hai'⟩
    rw [hΦ.sub_diag_eq_interA_sub hΦ' i, hai, hai', eq_sub_of_add_eq' hsum, hτ']
    refine same_den_sub_eq_div (mul_ne_zero hE1 hE2)
      (mul_ne_zero (hden_eps (by omega) (by omega)) (hden_eps (by omega) (by omega))) ?_
    have hz_main : q ^ ((d : ℤ) - 2 * (i : ℤ)) = v * (u ^ 2)⁻¹ := by
      rw [zpow_sub₀ hq, zpow_two_mul_sq, div_eq_mul_inv]
    rw [hz_main,
      show q ^ (-(d : ℤ) - 1) = v⁻¹ * q⁻¹ by
        rw [sub_eq_add_neg, zpow_add₀ hq, zpow_neg, zpow_neg_one],
      show q ^ ((d : ℤ) + 1) = v * q by rw [zpow_add₀ hq, zpow_one],
      show q ^ ((d : ℤ) - 2 * (i : ℤ) - 1) = v * (u ^ 2)⁻¹ * q⁻¹ by
        rw [zpow_sub₀ hq, hz_main, zpow_one, div_eq_mul_inv],
      show q ^ ((d : ℤ) - 2 * (i : ℤ) + 1) = v * (u ^ 2)⁻¹ * q by
        rw [zpow_add₀ hq, hz_main, zpow_one]]
    apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hq (pow_ne_zero 4 hu)) hqd)
    have c1 : (μstar + ε * (v⁻¹ * q⁻¹)) * (μstar + ε * (v * q)) * (q * u ^ 4 * v) =
        u ^ 4 * (μstar * q * v + ε) * (μstar + ε * q * v) := by
      have hl : (μstar + ε * (v⁻¹ * q⁻¹)) * (q * v) = μstar * q * v + ε := by
        rw [add_mul, show ε * (v⁻¹ * q⁻¹) * (q * v) = ε * (v⁻¹ * v) * (q⁻¹ * q) by ring,
          inv_mul_cancel₀ hqd, inv_mul_cancel₀ hq, mul_one, mul_one]; ring
      rw [show (μstar + ε * (v⁻¹ * q⁻¹)) * (μstar + ε * (v * q)) * (q * u ^ 4 * v) =
        ((μstar + ε * (v⁻¹ * q⁻¹)) * (q * v)) * (μstar + ε * (v * q)) * u ^ 4 by ring, hl]; ring
    have c2 : (μstar + ε * (v * (u ^ 2)⁻¹ * q⁻¹)) * (μstar + ε * (v * (u ^ 2)⁻¹ * q)) *
        (q * u ^ 4 * v) = v * (μstar * q * u ^ 2 + ε * v) * (μstar * u ^ 2 + ε * q * v) := by
      have hl1 :
          (μstar + ε * (v * (u ^ 2)⁻¹ * q⁻¹)) * (q * u ^ 2) = μstar * q * u ^ 2 + ε * v := by
        rw [add_mul, show ε * (v * (u ^ 2)⁻¹ * q⁻¹) * (q * u ^ 2) =
          ε * v * ((u ^ 2)⁻¹ * u ^ 2) * (q⁻¹ * q) by ring, inv_mul_cancel₀ hu2,
          inv_mul_cancel₀ hq, mul_one, mul_one]; ring
      have hl2 : (μstar + ε * (v * (u ^ 2)⁻¹ * q)) * u ^ 2 = μstar * u ^ 2 + ε * q * v := by
        rw [add_mul, show ε * (v * (u ^ 2)⁻¹ * q) * u ^ 2 =
          ε * q * v * ((u ^ 2)⁻¹ * u ^ 2) by ring, inv_mul_cancel₀ hu2, mul_one]
      rw [show (μstar + ε * (v * (u ^ 2)⁻¹ * q⁻¹)) * (μstar + ε * (v * (u ^ 2)⁻¹ * q)) *
          (q * u ^ 4 * v) = ((μstar + ε * (v * (u ^ 2)⁻¹ * q⁻¹)) * (q * u ^ 2)) *
          ((μstar + ε * (v * (u ^ 2)⁻¹ * q)) * u ^ 2) * v by ring, hl1, hl2]; ring
    have hu_def : q ^ (i : ℤ) = u := rfl
    have hv_def : q ^ (d : ℤ) = v := rfl
    rw [hu_def, hv_def]
    apply mul_right_cancel₀ (pow_ne_zero 2 hμs_ne)
    let C1 : F := q ^ 2 * (μstar ^ 2 * u ^ 4 + hstar ^ 2 * v ^ 2) +
      μstar * hstar * (q ^ 2 * (u ^ 4 + v ^ 2) - (q ^ 2 + 1) * u ^ 2 * (1 + q ^ 2 * v ^ 2))
    let C2 : F := (μstar * u ^ 4 + hstar * v ^ 2) * (1 + q ^ 2 * v ^ 2) -
      (μstar + hstar) * u ^ 2 * v ^ 2 * (1 + q ^ 2)
    change ((μ + h) * u ^ 2 * v * C1 + τ * q * u ^ 2 * C2 -
        ((μ' + (-ε * τ - μ')) * u ^ 2 * v * C1 + -ε * (μ + h) * q * u ^ 2 * C2)) *
        ((μstar + ε * (v * (u ^ 2)⁻¹ * q⁻¹)) * (μstar + ε * (v * (u ^ 2)⁻¹ * q))) *
        (q * u ^ 4 * v) * μstar ^ 2 = _
    rw [show (μ + h) * u ^ 2 * v * C1 + τ * q * u ^ 2 * C2 -
        ((μ' + (-ε * τ - μ')) * u ^ 2 * v * C1 + -ε * (μ + h) * q * u ^ 2 * C2) =
      u ^ 2 * (μ + h + ε * τ) * (v * C1 + ε * q * C2) by rcases hε with rfl | rfl <;> ring]
    have hring := companion_diag_typeI_sol_eps_mid_ring (q := q) (u := u) (v := v)
      (μ := μ) (h := h) (τ := τ) hmh_star hε
    have hu4_inv : u ^ 4 * (u ^ 2)⁻¹ = u ^ 2 := by
      rw [show u ^ 4 = u ^ 2 * u ^ 2 by ring, mul_assoc, mul_inv_cancel₀ hu2, mul_one]
    rw [show u ^ 2 * (μ + h + ε * τ) * (v * C1 + ε * q * C2) *
        ((μstar + ε * (v * (u ^ 2)⁻¹ * q⁻¹)) * (μstar + ε * (v * (u ^ 2)⁻¹ * q))) *
        (q * u ^ 4 * v) * μstar ^ 2 =
      u ^ 2 * (μ + h + ε * τ) * (v * C1 + ε * q * C2) *
        ((μstar + ε * (v * (u ^ 2)⁻¹ * q⁻¹)) * (μstar + ε * (v * (u ^ 2)⁻¹ * q)) *
          (q * u ^ 4 * v)) * μstar ^ 2 by ring, c2,
      show u ^ 2 * (μ + h + ε * τ) * (v * C1 + ε * q * C2) *
        (v * (μstar * q * u ^ 2 + ε * v) * (μstar * u ^ 2 + ε * q * v)) * μstar ^ 2 =
      (u ^ 2 * (μ + h + ε * τ) * (v * C1 + ε * q * C2) *
        (μstar * q * u ^ 2 + ε * v) * (μstar * u ^ 2 + ε * q * v) * μstar ^ 2) * v by ring]
    dsimp [C1, C2]; rw [hring]
    rw [show u ^ 2 * (μ + h + ε * τ) * (μstar * q * v + ε) * (μstar + ε * q * v) *
        ((μstar * u ^ 4 - hstar * q ^ 2 * v ^ 2) * (μstar * q ^ 2 * u ^ 4 - hstar * v ^ 2)) *
        μstar ^ 2 * v =
      (u ^ 4 * (u ^ 2)⁻¹) * (μ + h + ε * τ) * (μstar * q * v + ε) * (μstar + ε * q * v) *
        ((μstar * u ^ 4 - hstar * q ^ 2 * v ^ 2) * (μstar * q ^ 2 * u ^ 4 - hstar * v ^ 2)) *
        μstar ^ 2 * v by rw [hu4_inv],
      show (u ^ 4 * (u ^ 2)⁻¹) * (μ + h + ε * τ) * (μstar * q * v + ε) * (μstar + ε * q * v) *
        ((μstar * u ^ 4 - hstar * q ^ 2 * v ^ 2) * (μstar * q ^ 2 * u ^ 4 - hstar * v ^ 2)) *
        μstar ^ 2 * v =
      v * (u ^ 2)⁻¹ * (u ^ 4 * (μstar * q * v + ε) * (μstar + ε * q * v)) * (μ + h + ε * τ) *
        ((μstar * u ^ 4 - hstar * q ^ 2 * v ^ 2) * (μstar * q ^ 2 * u ^ 4 - hstar * v ^ 2)) *
        μstar ^ 2 by ring, ← c1]; ring
  · rcases reduced_typeI_interA_last hb with ⟨hDd, had⟩
    rcases reduced_typeI_interA_last hb' with ⟨_, had'⟩
    rw [hΦ.sub_diag_eq_interA_sub hΦ' (Fin.last d), had, had', hsum, hτ']
    refine same_den_sub_eq_div hDd (hden_eps le_rfl (by omega)) ?_
    simp only [hhstar, show q ^ ((d : ℤ) + 1) = q ^ (d : ℤ) * q by rw [zpow_add₀ hq, zpow_one],
      show q ^ ((d : ℤ) - 1) = q ^ (d : ℤ) * q⁻¹ by
        rw [zpow_sub₀ hq, zpow_one, div_eq_mul_inv],
      show q ^ (1 - (d : ℤ)) = q * (q ^ (d : ℤ))⁻¹ by
        rw [zpow_sub₀ hq, zpow_one, div_eq_mul_inv], zpow_neg]
    field_simp [hq, hqd, hμs_ne]; rcases hε with rfl | rfl <;> ring

/-- Closed-form diagonal entries of the companion $K = A - B$ for reduced Type-$\mathrm{I}$
Leonard systems under branch `(eq:type1sol3)` normalized to $\mu^* h^* = 1$ with square root $1$
(valid over an arbitrary field $F$, generalizing $\mathrm{char}(F) \neq 2$). -/
theorem companion_diag_typeI_sol3_of_mul_eq_one
    {q μ h μ' h' μstar hstar τ τ' : F}
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ')
    (hb : IsLeonardSysTypeIBasicSeq Φ q 0 μ h 0 μstar hstar τ)
    (hb' : IsLeonardSysTypeIBasicSeq Φ' q 0 μ' h' 0 μstar hstar τ')
    (hmh_star : μstar * hstar = 1) (hmh : μ' * h' = μ * h)
    (hsum : μ' + h' = τ) (hτ' : τ' = μ + h) :
    IsOmegaCompatible θstar A B ∧ IsOmegaCompanion θstar A (A - B) ∧ (A - B).IsDiag ∧
      (A - B) 0 0 =
        q ^ (d : ℤ) * (μstar - q ^ (-(d : ℤ) - 1)) * (μ + h - τ) /
          (μstar - q ^ ((d : ℤ) - 1)) ∧
      (∀ i : Fin (d + 1), 1 ≤ (i : ℕ) → (i : ℕ) ≤ d - 1 →
        (A - B) i i =
          q ^ ((d : ℤ) - 2 * (i : ℤ)) * (μstar - q ^ (-(d : ℤ) - 1)) *
            (μstar - q ^ ((d : ℤ) + 1)) * (μ + h - τ) /
            ((μstar - q ^ ((d : ℤ) - 2 * (i : ℤ) - 1)) *
              (μstar - q ^ ((d : ℤ) - 2 * (i : ℤ) + 1)))) ∧
      (A - B) (Fin.last d) (Fin.last d) =
        q ^ (-(d : ℤ)) * (μstar - q ^ ((d : ℤ) + 1)) * (μ + h - τ) /
          (μstar - q ^ (1 - (d : ℤ))) := by
  have hcomp : IsOmegaCompatible θstar A B :=
    (isOmegaCompatible_iff_typeIBasicSeq_sol_of_sq_eq hΦ hΦ' hb hb'
      (σ := 1) (by rw [one_pow, hmh_star])).mpr
      (Or.inr (Or.inr (Or.inl ⟨hmh_star.trans_ne one_ne_zero, hmh,
        by simpa using hsum, by simpa using hτ'⟩)))
  have heps := companion_diag_typeI_sol_eps hΦ hΦ' hb hb' hmh_star (ε := -1) (Or.inl rfl)
    (by linear_combination hsum) (by linear_combination hτ')
  simp only [neg_one_mul, ← sub_eq_add_neg] at heps
  exact ⟨hcomp, hcomp.isOmegaCompanion_sub, hcomp.isOmegaCompanion_sub.isDiag, heps⟩

/-- Closed-form diagonal entries of the companion $K = A - B$ for reduced Type-$\mathrm{I}$
Leonard systems under branch `(eq:type1sol4)` normalized to $\mu^* h^* = 1$ with square root $1$
(valid over an arbitrary field $F$, generalizing $\mathrm{char}(F) \neq 2$). -/
theorem companion_diag_typeI_sol4_of_mul_eq_one
    {q μ h μ' h' μstar hstar τ τ' : F}
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ')
    (hb : IsLeonardSysTypeIBasicSeq Φ q 0 μ h 0 μstar hstar τ)
    (hb' : IsLeonardSysTypeIBasicSeq Φ' q 0 μ' h' 0 μstar hstar τ')
    (hmh_star : μstar * hstar = 1) (hmh : μ' * h' = μ * h)
    (hsum : μ' + h' = -τ) (hτ' : τ' = -(μ + h)) :
    IsOmegaCompatible θstar A B ∧ IsOmegaCompanion θstar A (A - B) ∧ (A - B).IsDiag ∧
      (A - B) 0 0 =
        q ^ (d : ℤ) * (μstar + q ^ (-(d : ℤ) - 1)) * (μ + h + τ) /
          (μstar + q ^ ((d : ℤ) - 1)) ∧
      (∀ i : Fin (d + 1), 1 ≤ (i : ℕ) → (i : ℕ) ≤ d - 1 →
        (A - B) i i =
          q ^ ((d : ℤ) - 2 * (i : ℤ)) * (μstar + q ^ (-(d : ℤ) - 1)) *
            (μstar + q ^ ((d : ℤ) + 1)) * (μ + h + τ) /
            ((μstar + q ^ ((d : ℤ) - 2 * (i : ℤ) - 1)) *
              (μstar + q ^ ((d : ℤ) - 2 * (i : ℤ) + 1)))) ∧
      (A - B) (Fin.last d) (Fin.last d) =
        q ^ (-(d : ℤ)) * (μstar + q ^ ((d : ℤ) + 1)) * (μ + h + τ) /
          (μstar + q ^ (1 - (d : ℤ))) := by
  have hcomp : IsOmegaCompatible θstar A B :=
    (isOmegaCompatible_iff_typeIBasicSeq_sol_of_sq_eq hΦ hΦ' hb hb'
      (σ := 1) (by rw [one_pow, hmh_star])).mpr
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨hmh_star.trans_ne one_ne_zero, hmh,
        by simpa using hsum, by simpa using hτ'⟩))))
  have heps := companion_diag_typeI_sol_eps hΦ hΦ' hb hb' hmh_star (ε := 1) (Or.inr rfl)
    (by linear_combination hsum) (by linear_combination hτ')
  simp only [one_mul] at heps
  exact ⟨hcomp, hcomp.isOmegaCompanion_sub, hcomp.isOmegaCompanion_sub.isDiag, heps⟩

/-- Combined statement of parts (i) and (ii) for the normalized $\mu^* h^* = 1$ Type-$\mathrm{I}$
companion formulas. -/
theorem companion_diag_typeI_sol3_and_sol4_of_mul_eq_one
    {q μ h μ' h' μstar hstar τ τ' : F}
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ')
    (hb : IsLeonardSysTypeIBasicSeq Φ q 0 μ h 0 μstar hstar τ)
    (hb' : IsLeonardSysTypeIBasicSeq Φ' q 0 μ' h' 0 μstar hstar τ')
    (hmh_star : μstar * hstar = 1) (hmh : μ' * h' = μ * h) :
    ((μ' + h' = τ ∧ τ' = μ + h) →
      (A - B) 0 0 =
          q ^ (d : ℤ) * (μstar - q ^ (-(d : ℤ) - 1)) * (μ + h - τ) /
            (μstar - q ^ ((d : ℤ) - 1)) ∧
        (∀ i : Fin (d + 1), 1 ≤ (i : ℕ) → (i : ℕ) ≤ d - 1 →
          (A - B) i i =
            q ^ ((d : ℤ) - 2 * (i : ℤ)) * (μstar - q ^ (-(d : ℤ) - 1)) *
              (μstar - q ^ ((d : ℤ) + 1)) * (μ + h - τ) /
              ((μstar - q ^ ((d : ℤ) - 2 * (i : ℤ) - 1)) *
                (μstar - q ^ ((d : ℤ) - 2 * (i : ℤ) + 1)))) ∧
        (A - B) (Fin.last d) (Fin.last d) =
          q ^ (-(d : ℤ)) * (μstar - q ^ ((d : ℤ) + 1)) * (μ + h - τ) /
            (μstar - q ^ (1 - (d : ℤ)))) ∧
    ((μ' + h' = -τ ∧ τ' = -(μ + h)) →
      (A - B) 0 0 =
          q ^ (d : ℤ) * (μstar + q ^ (-(d : ℤ) - 1)) * (μ + h + τ) /
            (μstar + q ^ ((d : ℤ) - 1)) ∧
        (∀ i : Fin (d + 1), 1 ≤ (i : ℕ) → (i : ℕ) ≤ d - 1 →
          (A - B) i i =
            q ^ ((d : ℤ) - 2 * (i : ℤ)) * (μstar + q ^ (-(d : ℤ) - 1)) *
              (μstar + q ^ ((d : ℤ) + 1)) * (μ + h + τ) /
              ((μstar + q ^ ((d : ℤ) - 2 * (i : ℤ) - 1)) *
                (μstar + q ^ ((d : ℤ) - 2 * (i : ℤ) + 1)))) ∧
        (A - B) (Fin.last d) (Fin.last d) =
          q ^ (-(d : ℤ)) * (μstar + q ^ ((d : ℤ) + 1)) * (μ + h + τ) /
            (μstar + q ^ (1 - (d : ℤ)))) :=
  ⟨fun ⟨hs, ht⟩ ↦
      (companion_diag_typeI_sol3_of_mul_eq_one hΦ hΦ' hb hb' hmh_star hmh hs ht).2.2.2,
   fun ⟨hs, ht⟩ ↦
      (companion_diag_typeI_sol4_of_mul_eq_one hΦ hΦ' hb hb' hmh_star hmh hs ht).2.2.2⟩

private lemma reduced_typeI_interA_of_mustar_zero_tau_zero {V : Type*} [AddCommGroup V]
    [Module F V] {Ψ : LeonardSys F V d} {q μ h hstar : F}
    (hb : IsLeonardSysTypeIBasicSeq Ψ q 0 μ h 0 0 hstar 0) (i : Fin (d + 1)) :
    Ψ.interA i = q ^ (2 * (i : ℤ) - (d : ℤ)) * (μ + h) := by
  have hd : 3 ≤ d := hb.three_le
  have hq : q ≠ 0 := hb.q_ne_zero
  have hqd : q ^ (d : ℤ) ≠ 0 := zpow_ne_zero (d : ℤ) hq
  have hhs : hstar ≠ 0 := fun hh0 ↦ hb.mustar_ne_mul_zpow 0 (by omega) (by omega) (by simp [hh0])
  by_cases hi0 : i = 0
  · subst hi0; rcases reduced_typeI_interA_zero hb with ⟨_, ha0⟩; rw [ha0]
    simp only [Fin.val_zero, CharP.cast_eq_zero, mul_zero, zero_sub, zero_mul, sub_zero]
    rw [show q ^ ((d : ℤ) - 1) = q ^ (d : ℤ) * q⁻¹ by
      rw [zpow_sub₀ hq, zpow_one, div_eq_mul_inv], zpow_neg]; field_simp [hq, hqd, hhs]
  · by_cases hid : i = Fin.last d
    · subst hid; rcases reduced_typeI_interA_last hb with ⟨_, had⟩
      rw [had, Fin.val_last, show 2 * (d : ℤ) - (d : ℤ) = (d : ℤ) by ring]
      simp only [zero_mul, mul_zero, zero_sub, add_zero]
      rw [show q ^ (1 - (d : ℤ)) = q * (q ^ (d : ℤ))⁻¹ by
        rw [zpow_sub₀ hq, zpow_one, div_eq_mul_inv]]; field_simp [hq, hqd, hhs]
    · have hi1 : 1 ≤ (i : ℕ) := Nat.pos_of_ne_zero fun h0 ↦ hi0 (Fin.ext h0)
      have hle : (i : ℕ) ≤ d - 1 := Nat.le_sub_one_of_lt
        (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) fun hd_eq ↦ hid (Fin.ext hd_eq))
      rcases reduced_typeI_interA_mid hb hi1 hle with ⟨hE1, hE2, hai⟩
      rw [hai, show q ^ (2 * (i : ℤ) - (d : ℤ)) = (q ^ (i : ℤ)) ^ 2 * (q ^ (d : ℤ))⁻¹ by
        rw [zpow_sub₀ hq, zpow_two_mul_sq, div_eq_mul_inv], div_eq_iff (mul_ne_zero hE1 hE2)]
      simp only [zero_mul, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      field_simp [hqd]; ring

private lemma reduced_typeI_interA_of_hstar_zero_tau_zero {V : Type*} [AddCommGroup V]
    [Module F V] {Ψ : LeonardSys F V d} {q μ h μstar : F}
    (hb : IsLeonardSysTypeIBasicSeq Ψ q 0 μ h 0 μstar 0 0) (i : Fin (d + 1)) :
    Ψ.interA i = q ^ ((d : ℤ) - 2 * (i : ℤ)) * (μ + h) := by
  have hd : 3 ≤ d := hb.three_le
  have hq : q ≠ 0 := hb.q_ne_zero
  have hqd : q ^ (d : ℤ) ≠ 0 := zpow_ne_zero (d : ℤ) hq
  have hμs : μstar ≠ 0 := by simpa using hb.mustar_ne_mul_zpow 0 (by omega) (by omega)
  by_cases hi0 : i = 0
  · subst hi0; rcases reduced_typeI_interA_zero hb with ⟨_, ha0⟩; rw [ha0]
    simp only [Fin.val_zero, CharP.cast_eq_zero, mul_zero, sub_zero, zero_mul]
    rw [show q ^ (1 - (d : ℤ)) = q * (q ^ (d : ℤ))⁻¹ by
      rw [zpow_sub₀ hq, zpow_one, div_eq_mul_inv]]; field_simp [hq, hqd, hμs]
  · by_cases hid : i = Fin.last d
    · subst hid; rcases reduced_typeI_interA_last hb with ⟨_, had⟩
      rw [had, Fin.val_last, show (d : ℤ) - 2 * (d : ℤ) = -(d : ℤ) by ring]
      simp only [zero_mul, mul_zero, sub_zero, add_zero]
      rw [show q ^ ((d : ℤ) - 1) = q ^ (d : ℤ) * q⁻¹ by
        rw [zpow_sub₀ hq, zpow_one, div_eq_mul_inv], zpow_neg]; field_simp [hq, hqd, hμs]
    · have hi1 : 1 ≤ (i : ℕ) := Nat.pos_of_ne_zero fun h0 ↦ hi0 (Fin.ext h0)
      have hle : (i : ℕ) ≤ d - 1 := Nat.le_sub_one_of_lt
        (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) fun hd_eq ↦ hid (Fin.ext hd_eq))
      have hu : q ^ (i : ℤ) ≠ 0 := zpow_ne_zero (i : ℤ) hq
      rcases reduced_typeI_interA_mid hb hi1 hle with ⟨hE1, hE2, hai⟩
      rw [hai, show q ^ ((d : ℤ) - 2 * (i : ℤ)) = q ^ (d : ℤ) * ((q ^ (i : ℤ)) ^ 2)⁻¹ by
        rw [zpow_sub₀ hq, zpow_two_mul_sq, div_eq_mul_inv], div_eq_iff (mul_ne_zero hE1 hE2)]
      simp only [zero_mul, mul_zero, add_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow]
      field_simp [hu]

/-- Closed-form diagonal entries $K_{i, i} = q^{2 i - d} (\mu + h - \mu' - h')$ of the companion
$K = A - B$ for reduced Type-$\mathrm{I}$ Leonard systems under branch `(eq:type1sol5)` /
`(eq:type1sol5b)` with $\mu^* = 0$ (valid over an arbitrary field $F$). -/
theorem companion_diag_typeI_sol5_of_mustar_eq_zero
    {q μ h μ' h' μstar hstar τ τ' : F}
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ')
    (hb : IsLeonardSysTypeIBasicSeq Φ q 0 μ h 0 μstar hstar τ)
    (hb' : IsLeonardSysTypeIBasicSeq Φ' q 0 μ' h' 0 μstar hstar τ')
    (hμs : μstar = 0) (hτ' : τ' = 0) (hτ : τ = 0) (hmh : μ' * h' = μ * h) :
    IsOmegaCompatible θstar A B ∧ IsOmegaCompanion θstar A (A - B) ∧ (A - B).IsDiag ∧
      ∀ i : Fin (d + 1), (A - B) i i = q ^ (2 * (i : ℤ) - (d : ℤ)) * (μ + h - μ' - h') := by
  subst hμs hτ hτ'
  have hcomp : IsOmegaCompatible θstar A B :=
    (isOmegaCompatible_iff_typeIBasicSeq hΦ hΦ' hb hb').mpr ⟨hmh.symm, by simp, by simp⟩
  refine ⟨hcomp, hcomp.isOmegaCompanion_sub, hcomp.isOmegaCompanion_sub.isDiag, fun i ↦ ?_⟩
  rw [hΦ.sub_diag_eq_interA_sub hΦ' i, reduced_typeI_interA_of_mustar_zero_tau_zero hb i,
    reduced_typeI_interA_of_mustar_zero_tau_zero hb' i]; ring

/-- Closed-form diagonal entries $K_{i, i} = q^{d - 2 i} (\mu + h - \mu' - h')$ of the companion
$K = A - B$ for reduced Type-$\mathrm{I}$ Leonard systems under branch `(eq:type1sol5)` /
`(eq:type1sol5b)` with $h^* = 0$ (valid over an arbitrary field $F$). -/
theorem companion_diag_typeI_sol5_of_hstar_eq_zero
    {q μ h μ' h' μstar hstar τ τ' : F}
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ')
    (hb : IsLeonardSysTypeIBasicSeq Φ q 0 μ h 0 μstar hstar τ)
    (hb' : IsLeonardSysTypeIBasicSeq Φ' q 0 μ' h' 0 μstar hstar τ')
    (hhs : hstar = 0) (hτ' : τ' = 0) (hτ : τ = 0) (hmh : μ' * h' = μ * h) :
    IsOmegaCompatible θstar A B ∧ IsOmegaCompanion θstar A (A - B) ∧ (A - B).IsDiag ∧
      ∀ i : Fin (d + 1), (A - B) i i = q ^ ((d : ℤ) - 2 * (i : ℤ)) * (μ + h - μ' - h') := by
  subst hhs hτ hτ'
  have hcomp : IsOmegaCompatible θstar A B :=
    (isOmegaCompatible_iff_typeIBasicSeq hΦ hΦ' hb hb').mpr ⟨hmh.symm, by simp, by simp⟩
  refine ⟨hcomp, hcomp.isOmegaCompanion_sub, hcomp.isOmegaCompanion_sub.isDiag, fun i ↦ ?_⟩
  rw [hΦ.sub_diag_eq_interA_sub hΦ' i, reduced_typeI_interA_of_hstar_zero_tau_zero hb i,
    reduced_typeI_interA_of_hstar_zero_tau_zero hb' i]; ring

/-- Combined companion description under `(eq:type1sol5)` / `(eq:type1sol5b)`
($\mu^* h^* = 0$, $\tau' = \tau = 0$, $\mu' h' = \mu h$) over an arbitrary field $F$. -/
theorem companion_diag_typeI_sol5
    {q μ h μ' h' μstar hstar τ τ' : F}
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ')
    (hb : IsLeonardSysTypeIBasicSeq Φ q 0 μ h 0 μstar hstar τ)
    (hb' : IsLeonardSysTypeIBasicSeq Φ' q 0 μ' h' 0 μstar hstar τ')
    (hmh_star : μstar * hstar = 0) (hτ' : τ' = 0) (hτ : τ = 0) (hmh : μ' * h' = μ * h) :
    IsOmegaCompatible θstar A B ∧ IsOmegaCompanion θstar A (A - B) ∧ (A - B).IsDiag ∧
      ((μstar = 0 ∧
          ∀ i : Fin (d + 1), (A - B) i i = q ^ (2 * (i : ℤ) - (d : ℤ)) * (μ + h - μ' - h')) ∨
        (hstar = 0 ∧
          ∀ i : Fin (d + 1), (A - B) i i = q ^ ((d : ℤ) - 2 * (i : ℤ)) * (μ + h - μ' - h'))) := by
  rcases mul_eq_zero.mp hmh_star with hμs | hhs
  · rcases companion_diag_typeI_sol5_of_mustar_eq_zero hΦ hΦ' hb hb' hμs hτ' hτ hmh with
      ⟨hcomp, hK, hdiag, hform⟩
    exact ⟨hcomp, hK, hdiag, Or.inl ⟨hμs, hform⟩⟩
  · rcases companion_diag_typeI_sol5_of_hstar_eq_zero hΦ hΦ' hb hb' hhs hτ' hτ hmh with
      ⟨hcomp, hK, hdiag, hform⟩
    exact ⟨hcomp, hK, hdiag, Or.inr ⟨hhs, hform⟩⟩

/-- Characteristic-$2$ companion formulas for reduced Type-$\mathrm{I}$ Leonard systems under
branch `(eq:type1sol3b)` normalized to $\mu^* h^* = 1$. -/
theorem companion_diag_typeI_sol3b_of_ringChar_eq_two
    (hc : ringChar F = 2) {q μ h μ' h' μstar hstar τ τ' : F}
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ')
    (hb : IsLeonardSysTypeIBasicSeq Φ q 0 μ h 0 μstar hstar τ)
    (hb' : IsLeonardSysTypeIBasicSeq Φ' q 0 μ' h' 0 μstar hstar τ')
    (hmh_star : μstar * hstar = 1) (hmh : μ' * h' = μ * h)
    (hsum : μ' + h' = τ) (hτ' : τ' = μ + h) :
    IsOmegaCompatible θstar A B ∧ IsOmegaCompanion θstar A (A - B) ∧ (A - B).IsDiag ∧
      (A - B) 0 0 =
        q ^ (d : ℤ) * (μstar + q ^ (-(d : ℤ) - 1)) * (μ + h + τ) /
          (μstar + q ^ ((d : ℤ) - 1)) ∧
      (∀ i : Fin (d + 1), 1 ≤ (i : ℕ) → (i : ℕ) ≤ d - 1 →
        (A - B) i i =
          q ^ ((d : ℤ) - 2 * (i : ℤ)) * (μstar + q ^ (-(d : ℤ) - 1)) *
            (μstar + q ^ ((d : ℤ) + 1)) * (μ + h + τ) /
            ((μstar + q ^ ((d : ℤ) - 2 * (i : ℤ) - 1)) *
              (μstar + q ^ ((d : ℤ) - 2 * (i : ℤ) + 1)))) ∧
      (A - B) (Fin.last d) (Fin.last d) =
        q ^ (-(d : ℤ)) * (μstar + q ^ ((d : ℤ) + 1)) * (μ + h + τ) /
          (μstar + q ^ (1 - (d : ℤ))) :=
  companion_diag_typeI_sol4_of_mul_eq_one hΦ hΦ' hb hb' hmh_star hmh
    (hsum.trans (neg_eq_self_of_ringChar_eq_two hc τ).symm)
    (hτ'.trans (neg_eq_self_of_ringChar_eq_two hc (μ + h)).symm)

/-- Characteristic-$2$ companion formulas under branch `(eq:type1sol5b)`
($\mu^* h^* = 0$, $\tau' = \tau = 0$, $\mu' h' = \mu h$), giving both the difference and sum
expressions for $K_{i, i}$. -/
theorem companion_diag_typeI_sol5b_of_ringChar_eq_two
    (hc : ringChar F = 2) {q μ h μ' h' μstar hstar τ τ' : F}
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ')
    (hb : IsLeonardSysTypeIBasicSeq Φ q 0 μ h 0 μstar hstar τ)
    (hb' : IsLeonardSysTypeIBasicSeq Φ' q 0 μ' h' 0 μstar hstar τ')
    (hmh_star : μstar * hstar = 0) (hτ' : τ' = 0) (hτ : τ = 0) (hmh : μ' * h' = μ * h) :
    IsOmegaCompatible θstar A B ∧ IsOmegaCompanion θstar A (A - B) ∧ (A - B).IsDiag ∧
      ((μstar = 0 ∧
          (∀ i : Fin (d + 1),
            (A - B) i i = q ^ (2 * (i : ℤ) - (d : ℤ)) * (μ + h - μ' - h') ∧
              (A - B) i i = q ^ (2 * (i : ℤ) - (d : ℤ)) * (μ + h + μ' + h'))) ∨
        (hstar = 0 ∧
          (∀ i : Fin (d + 1),
            (A - B) i i = q ^ ((d : ℤ) - 2 * (i : ℤ)) * (μ + h - μ' - h') ∧
              (A - B) i i = q ^ ((d : ℤ) - 2 * (i : ℤ)) * (μ + h + μ' + h')))) := by
  have hsum_eq : μ + h - μ' - h' = μ + h + μ' + h' := by
    linear_combination -(μ' + h') * two_eq_zero_of_ringChar_eq_two hc
  rcases companion_diag_typeI_sol5 hΦ hΦ' hb hb' hmh_star hτ' hτ hmh with
    ⟨hcomp, hK, hdiag, ⟨hμs, hf⟩ | ⟨hhs, hf⟩⟩
  · exact ⟨hcomp, hK, hdiag, Or.inl ⟨hμs, fun i ↦ ⟨hf i, by rw [hf i, hsum_eq]⟩⟩⟩
  · exact ⟨hcomp, hK, hdiag, Or.inr ⟨hhs, fun i ↦ ⟨hf i, by rw [hf i, hsum_eq]⟩⟩⟩

end ReducedTypeICompanions

section NonVacuityWitnesses

private lemma omegaSet_pair_of_admissible_thetaStar_eq {F : Type*} [Field F] {d : ℕ}
    {P P' : ParamArray F d} (hP : P.IsAdmissible) (hP' : P'.IsAdmissible)
    (hθs : P'.thetaStar = P.thetaStar) :
    ∃ (θstar : Fin (d + 1) → F) (A B : Matrix (Fin (d + 1)) (Fin (d + 1)) F)
        (Φ Φ' : LeonardSys F (Fin (d + 1) → F) d),
      IsOmegaLeonardSys θstar A Φ ∧ IsOmegaLeonardSys θstar B Φ' ∧
        Φ.paramArray = P ∧ Φ'.paramArray = P' := by
  obtain ⟨Ψ, hΨP⟩ := hP.exists_leonardSys
  obtain ⟨Ψ', hΨ'P'⟩ := hP'.exists_leonardSys
  obtain ⟨A, Φ, hΦ_om, hiso⟩ := exists_isOmegaLeonardSys_isIsomorphic Ψ
  obtain ⟨B, Φ', hΦ'_om, hiso'⟩ := exists_isOmegaLeonardSys_isIsomorphic Ψ'
  have hθs_Ψ : Ψ'.thetaStar = Ψ.thetaStar := by
    rw [← Ψ'.paramArray_thetaStar, ← Ψ.paramArray_thetaStar, hΨ'P', hΨP, hθs]
  rw [hθs_Ψ] at hΦ'_om
  exact ⟨Ψ.thetaStar, A, B, Φ, Φ', hΦ_om, hΦ'_om,
    hiso.paramArray_eq.trans hΨP, hiso'.paramArray_eq.trans hΨ'P'⟩

/-- Concrete diameter $d = 3$ Type-$\mathrm{I}$ witness over $\mathbb{Q}$ in branch
`(eq:type1sol5)` ($q = 2$, $\mu^* = 1$, $h^* = 0$, $\tau = \tau' = 0$, $\mu = 1, h = 6$,
$\mu' = 2, h' = 3$) exhibiting distinct reduced compatible matrices $A, B \in \Omega(\theta^*)$
with $B \neq A^\vee$ and non-scalar companion $K = A - B$. -/
theorem exists_nontrivial_typeICompanion_sol5_fin_four :
    ∃ (θstar : Fin 4 → ℚ) (A B : Matrix (Fin 4) (Fin 4) ℚ)
        (Φ Φ' : LeonardSys ℚ (Fin 4 → ℚ) 3),
      IsOmegaLeonardSys θstar A Φ ∧ IsOmegaLeonardSys θstar B Φ' ∧
        IsLeonardSysTypeIBasicSeq Φ 2 0 1 6 0 1 0 0 ∧
        IsLeonardSysTypeIBasicSeq Φ' 2 0 2 3 0 1 0 0 ∧
        IsOmegaCompatible θstar A B ∧ A ≠ B ∧ B ≠ bondPartner A ∧
        ∀ ζ : ℚ, A - B ≠ ζ • (1 : Matrix (Fin 4) (Fin 4) ℚ) := by
  let P : ParamArray ℚ 3 := typeIParamArray 2 0 1 6 0 1 0 0
  let P' : ParamArray ℚ 3 := typeIParamArray 2 0 2 3 0 1 0 0
  have hq_pow : ∀ i : ℕ, 1 ≤ i → i ≤ 3 → (2 : ℚ) ^ (2 * i) ≠ 1 :=
    fun i _ _ ↦ ne_of_gt (one_lt_pow₀ (by norm_num) (by omega))
  have hP : P.IsAdmissible :=
    (isAdmissible_typeIParamArray_iff (d := 3) (by norm_num : (2 : ℚ) ≠ 0) 0 1 6 0 1 0 0).mpr
      ⟨hq_pow, fun s _ _ ↦ by interval_cases s <;> norm_num, fun _ _ _ ↦ by norm_num,
        fun i _ _ ↦ by interval_cases i <;> norm_num,
        fun i _ _ ↦ by interval_cases i <;> norm_num⟩
  have hP' : P'.IsAdmissible :=
    (isAdmissible_typeIParamArray_iff (d := 3) (by norm_num : (2 : ℚ) ≠ 0) 0 2 3 0 1 0 0).mpr
      ⟨hq_pow, fun s _ _ ↦ by interval_cases s <;> norm_num, fun _ _ _ ↦ by norm_num,
        fun i _ _ ↦ by interval_cases i <;> norm_num,
        fun i _ _ ↦ by interval_cases i <;> norm_num⟩
  obtain ⟨θstar, A, B, Φ, Φ', hΦ, hΦ', hΦP, hΦ'P'⟩ :=
    omegaSet_pair_of_admissible_thetaStar_eq hP hP' rfl
  have hb : IsLeonardSysTypeIBasicSeq Φ 2 0 1 6 0 1 0 0 :=
    ⟨le_refl 3, by norm_num, by norm_num, Φ.isAdmissible_paramArray, hΦP⟩
  have hb' : IsLeonardSysTypeIBasicSeq Φ' 2 0 2 3 0 1 0 0 :=
    ⟨le_refl 3, by norm_num, by norm_num, Φ'.isAdmissible_paramArray, hΦ'P'⟩
  rcases companion_diag_typeI_sol5_of_hstar_eq_zero hΦ hΦ' hb hb' rfl rfl rfl (by norm_num) with
    ⟨hcomp, _, _, hdiag⟩
  have h00 : (A - B) 0 0 = 16 := by have := hdiag 0; norm_num at this; exact this
  have h33 : (A - B) 3 3 = 1 / 4 := by have := hdiag 3; norm_num at this; exact this
  refine ⟨θstar, A, B, Φ, Φ', hΦ, hΦ', hb, hb', hcomp,
    fun hAB ↦ by rw [hAB, sub_self, Matrix.zero_apply] at h00; norm_num at h00,
    fun hbond ↦ by
      have hsol2 := (exists_eq_bondPartner_add_smul_one_iff_typeIBasicSeq hΦ hΦ' hb hb').mp
        ⟨0, by rw [hbond, zero_smul, add_zero]⟩
      norm_num at hsol2,
    fun ζ hζ ↦ by
      have e0 : (A - B) 0 0 = ζ := by rw [hζ]; simp
      have e3 : (A - B) 3 3 = ζ := by rw [hζ]; simp
      linarith⟩

/-- Concrete diameter $d = 3$ Type-$\mathrm{I}$ witness over $\mathbb{Q}$ in branch
`(eq:type1sol3)` with $\mu^* h^* = 1$ ($q = 2$, $\mu^* = 3$, $h^* = 1 / 3$, $\mu = 1, h = 10,
\tau = 7$, $\mu' = 2, h' = 5, \tau' = 11$) exhibiting distinct reduced compatible matrices
$A, B \in \Omega(\theta^*)$ with $B \neq A^\vee$ and non-scalar companion $K = A - B$. -/
theorem exists_nontrivial_typeICompanion_sol3_fin_four :
    ∃ (θstar : Fin 4 → ℚ) (A B : Matrix (Fin 4) (Fin 4) ℚ)
        (Φ Φ' : LeonardSys ℚ (Fin 4 → ℚ) 3),
      IsOmegaLeonardSys θstar A Φ ∧ IsOmegaLeonardSys θstar B Φ' ∧
        IsLeonardSysTypeIBasicSeq Φ 2 0 1 10 0 3 (1 / 3) 7 ∧
        IsLeonardSysTypeIBasicSeq Φ' 2 0 2 5 0 3 (1 / 3) 11 ∧
        IsOmegaCompatible θstar A B ∧ A ≠ B ∧ B ≠ bondPartner A ∧
        ∀ ζ : ℚ, A - B ≠ ζ • (1 : Matrix (Fin 4) (Fin 4) ℚ) := by
  let P : ParamArray ℚ 3 := typeIParamArray 2 0 1 10 0 3 (1 / 3) 7
  let P' : ParamArray ℚ 3 := typeIParamArray 2 0 2 5 0 3 (1 / 3) 11
  have hq_pow : ∀ i : ℕ, 1 ≤ i → i ≤ 3 → (2 : ℚ) ^ (2 * i) ≠ 1 :=
    fun i _ _ ↦ ne_of_gt (one_lt_pow₀ (by norm_num) (by omega))
  have hP : P.IsAdmissible := (isAdmissible_typeIParamArray_iff (d := 3)
    (by norm_num : (2 : ℚ) ≠ 0) 0 1 10 0 3 (1 / 3) 7).mpr
      ⟨hq_pow, fun s _ _ ↦ by interval_cases s <;> norm_num,
        fun s _ _ ↦ by interval_cases s <;> norm_num,
        fun i _ _ ↦ by interval_cases i <;> norm_num,
        fun i _ _ ↦ by interval_cases i <;> norm_num⟩
  have hP' : P'.IsAdmissible := (isAdmissible_typeIParamArray_iff (d := 3)
    (by norm_num : (2 : ℚ) ≠ 0) 0 2 5 0 3 (1 / 3) 11).mpr
      ⟨hq_pow, fun s _ _ ↦ by interval_cases s <;> norm_num,
        fun s _ _ ↦ by interval_cases s <;> norm_num,
        fun i _ _ ↦ by interval_cases i <;> norm_num,
        fun i _ _ ↦ by interval_cases i <;> norm_num⟩
  obtain ⟨θstar, A, B, Φ, Φ', hΦ, hΦ', hΦP, hΦ'P'⟩ :=
    omegaSet_pair_of_admissible_thetaStar_eq hP hP' rfl
  have hb : IsLeonardSysTypeIBasicSeq Φ 2 0 1 10 0 3 (1 / 3) 7 :=
    ⟨le_refl 3, by norm_num, by norm_num, Φ.isAdmissible_paramArray, hΦP⟩
  have hb' : IsLeonardSysTypeIBasicSeq Φ' 2 0 2 5 0 3 (1 / 3) 11 :=
    ⟨le_refl 3, by norm_num, by norm_num, Φ'.isAdmissible_paramArray, hΦ'P'⟩
  rcases companion_diag_typeI_sol3_of_mul_eq_one hΦ hΦ' hb hb' (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) with ⟨hcomp, _, _, h00_eq, _, h33_eq⟩
  have h00 : (A - B) 0 0 = -94 := by norm_num at h00_eq; exact h00_eq
  have h33 : (A - B) 3 3 = -(26 / 11) := by
    change (A - B) 3 3 = _ at h33_eq; norm_num at h33_eq; exact h33_eq
  refine ⟨θstar, A, B, Φ, Φ', hΦ, hΦ', hb, hb', hcomp,
    fun hAB ↦ by rw [hAB, sub_self, Matrix.zero_apply] at h00; norm_num at h00,
    fun hbond ↦ by
      have hsol2 := (exists_eq_bondPartner_add_smul_one_iff_typeIBasicSeq hΦ hΦ' hb hb').mp
        ⟨0, by rw [hbond, zero_smul, add_zero]⟩
      norm_num at hsol2,
    fun ζ hζ ↦ by
      have e0 : (A - B) 0 0 = ζ := by rw [hζ]; simp
      have e3 : (A - B) 3 3 = ζ := by rw [hζ]; simp
      linarith⟩

/-- Concrete characteristic-$2$ algebraically closed diameter $d = 3$ Type-$\mathrm{I}$ witness
exhibiting distinct reduced compatible matrices $A, B \in \Omega(\theta^*)$ with non-scalar
companion $K = A - B$. -/
theorem exists_nontrivial_typeICompanion_char_two_fin_four :
    ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K),
      ringChar K = 2 ∧
        ∃ (θstar : Fin 4 → K) (A B : Matrix (Fin 4) (Fin 4) K)
            (Φ Φ' : LeonardSys K (Fin 4 → K) 3) (q μ' h' : K),
          IsOmegaLeonardSys θstar A Φ ∧ IsOmegaLeonardSys θstar B Φ' ∧
            IsLeonardSysTypeIBasicSeq Φ q 0 1 q 0 1 0 0 ∧
            IsLeonardSysTypeIBasicSeq Φ' q 0 μ' h' 0 1 0 0 ∧
            IsOmegaCompatible θstar A B ∧ A ≠ B ∧
            ∀ ζ : K, A - B ≠ ζ • (1 : Matrix (Fin 4) (Fin 4) K) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let K := AlgebraicClosure (ZMod 2)
  have hc : ringChar K = 2 := by
    rw [← Algebra.ringChar_eq (ZMod 2) K, ZMod.ringChar_zmod_n]
  have h2 : (2 : K) = 0 := two_eq_zero_of_ringChar_eq_two hc
  refine ⟨K, inferInstance, inferInstance, hc, ?_⟩
  have hdeg : (X ^ 4 + X + 1 : K[X]).degree ≠ 0 := fun hd0 ↦ by
    have hc4 : (X ^ 4 + X + 1 : K[X]).coeff 4 = 0 :=
      coeff_eq_zero_of_degree_lt (by rw [hd0]; decide)
    rw [coeff_add, coeff_add, coeff_X_pow, coeff_X_of_ne_one (by decide), coeff_one] at hc4
    simp at hc4
  obtain ⟨q, hq_root⟩ := IsAlgClosed.exists_root (X ^ 4 + X + 1 : K[X]) hdeg
  have hq4_eq : q ^ 4 + q + 1 = 0 := by simpa [IsRoot.def] using hq_root
  have hq : q ≠ 0 := fun h0 ↦ (one_ne_zero : (1 : K) ≠ 0) (by simp [h0] at hq4_eq)
  have hq1 : q ≠ 1 := fun h1 ↦ (one_ne_zero : (1 : K) ≠ 0) <| by
    have h111 : (1 : K) + 1 + 1 = 0 := by simpa [h1] using hq4_eq
    linear_combination h111 - h2
  have hq2 : q ^ 2 ≠ 1 := fun h ↦ hq <| by
    have h4 : q ^ 4 = (q ^ 2) ^ 2 := by ring
    rw [h, one_pow] at h4; linear_combination hq4_eq - h4 - h2
  have hq3 : q ^ 3 ≠ 1 := fun h ↦ (one_ne_zero : (1 : K) ≠ 0) <| by
    linear_combination hq4_eq - q * h - q * h2
  have hq4 : q ^ 4 ≠ 1 := fun h ↦ hq <| by linear_combination hq4_eq - h - h2
  have hq5 : q ^ 5 ≠ 1 := fun h ↦ hq1 <| by
    have hq2q : q ^ 2 + q + 1 = 0 := by
      have : q ^ 5 + q ^ 2 + q = 0 := by linear_combination q * hq4_eq
      linear_combination this - h
    have hsq : q ^ 2 + q = 0 := by
      linear_combination -hq4_eq + (q ^ 2 + q + 1) * hq2q - (q ^ 3 + q ^ 2) * h2
    exact mul_left_cancel₀ hq (by linear_combination hsq - q * h2)
  have hq6 : q ^ 6 ≠ 1 := fun h ↦ hq3 <| by
    have hsq : (q ^ 3 - 1) ^ 2 = 0 := by linear_combination h + (1 - q ^ 3) * h2
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsq)
  have hq15 : q ^ 15 = 1 := sub_eq_zero.mp <| by
    linear_combination (q ^ 11 + q ^ 8 + q ^ 7 + q ^ 5 + q ^ 3 + q ^ 2 + q + 1) * hq4_eq -
      (q ^ 12 + q ^ 11 + q ^ 9 + q ^ 8 + q ^ 7 + q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) *
        h2
  have hq7 : q ^ 7 ≠ 1 := fun h ↦ hq1 <| by
    have h14 : q ^ 14 = (q ^ 7) ^ 2 := by ring
    rw [h, one_pow] at h14; linear_combination -q * h14 + hq15
  have hzpow_ne : ∀ r : ℤ, r ≠ 0 → -7 ≤ r → r ≤ 7 → q ^ r ≠ 1 := by
    have hpow_ne : ∀ m : ℕ, 1 ≤ m → m ≤ 7 → q ^ m ≠ 1 := fun m hm1 hm7 ↦ by
      interval_cases m
      · simpa using hq1
      · exact hq2
      · exact hq3
      · exact hq4
      · exact hq5
      · exact hq6
      · exact hq7
    intro r hr0 hr1 hr2
    by_cases hr_pos : 0 < r
    · rw [show r = (r.toNat : ℤ) by omega, zpow_natCast]
      exact hpow_ne r.toNat (by omega) (by omega)
    · rw [show r = -((-r).toNat : ℤ) by omega, zpow_neg, zpow_natCast, inv_ne_one]
      exact hpow_ne (-r).toNat (by omega) (by omega)
  have hq_even : ∀ i : ℕ, 1 ≤ i → i ≤ 3 → q ^ (2 * i) ≠ 1 := fun i hi1 hi3 ↦ by
    rw [← zpow_natCast]; exact hzpow_ne ((2 * i : ℕ) : ℤ) (by omega) (by omega) (by omega)
  let P : ParamArray K 3 := typeIParamArray q 0 1 q 0 1 0 0
  let P' : ParamArray K 3 := typeIParamArray q 0 (q ^ 2) q⁻¹ 0 1 0 0
  have hP : P.IsAdmissible := (isAdmissible_typeIParamArray_iff (d := 3) hq 0 1 q 0 1 0 0).mpr
    ⟨hq_even, fun s _ _ heq ↦ hzpow_ne (2 * s + 1) (by omega) (by omega) (by omega)
      (by rw [zpow_add₀ hq, zpow_one, mul_comm]; exact heq.symm),
    fun _ _ _ ↦ by simp,
    fun i _ _ h0 ↦ by simp only [one_mul, mul_zero, zero_mul, add_zero] at h0
                      exact zpow_ne_zero _ hq h0.symm,
    fun i _ _ h0 ↦ by simp only [mul_one, mul_zero, zero_mul, add_zero] at h0
                      exact mul_ne_zero hq (zpow_ne_zero _ hq) h0.symm⟩
  have hP' : P'.IsAdmissible :=
    (isAdmissible_typeIParamArray_iff (d := 3) hq 0 (q ^ 2) q⁻¹ 0 1 0 0).mpr
      ⟨hq_even, fun s _ _ heq ↦ hzpow_ne (2 * s - 3) (by omega) (by omega) (by omega) <| by
        have hsub : q ^ (2 * s - 3) = q⁻¹ * q ^ (2 * s) * (q ^ 2)⁻¹ := by
          rw [show 2 * s - 3 = -1 + 2 * s - 2 by ring, zpow_sub₀ hq, zpow_add₀ hq, zpow_neg_one,
            zpow_ofNat, div_eq_mul_inv]
        rw [hsub, ← heq, mul_inv_cancel₀ (pow_ne_zero 2 hq)],
      fun _ _ _ ↦ by simp,
      fun i _ _ h0 ↦ by simp only [mul_one, mul_zero, zero_mul, add_zero] at h0
                        exact mul_ne_zero (pow_ne_zero 2 hq) (zpow_ne_zero _ hq) h0.symm,
      fun i _ _ h0 ↦ by simp only [mul_one, mul_zero, zero_mul, add_zero] at h0
                        exact mul_ne_zero (inv_ne_zero hq) (zpow_ne_zero _ hq) h0.symm⟩
  obtain ⟨θstar, A, B, Φ, Φ', hΦ, hΦ', hΦP, hΦ'P'⟩ :=
    omegaSet_pair_of_admissible_thetaStar_eq hP hP' rfl
  have hb : IsLeonardSysTypeIBasicSeq Φ q 0 1 q 0 1 0 0 :=
    ⟨le_refl 3, hq, hq4, Φ.isAdmissible_paramArray, hΦP⟩
  have hb' : IsLeonardSysTypeIBasicSeq Φ' q 0 (q ^ 2) q⁻¹ 0 1 0 0 :=
    ⟨le_refl 3, hq, hq4, Φ'.isAdmissible_paramArray, hΦ'P'⟩
  have hmh : q ^ 2 * q⁻¹ = 1 * q := by field_simp [hq]
  rcases companion_diag_typeI_sol5_of_hstar_eq_zero hΦ hΦ' hb hb' rfl rfl rfl hmh with
    ⟨hcomp, _, _, hdiag⟩
  have hΔ_ne : (1 : K) + q - q ^ 2 - q⁻¹ ≠ 0 := fun h0 ↦ hq1 <| by
    have hfac : (q - 1) ^ 3 = 0 := by
      linear_combination -q * h0 - mul_inv_cancel₀ hq + (-q ^ 2 + 2 * q - 1) * h2
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hfac)
  have h00_ne : (A - B) 0 0 ≠ 0 := by
    rw [hdiag 0]; exact mul_ne_zero (zpow_ne_zero _ hq) hΔ_ne
  refine ⟨θstar, A, B, Φ, Φ', q, q ^ 2, q⁻¹, hΦ, hΦ', hb, hb', hcomp,
    fun hAB ↦ h00_ne (by rw [hAB, sub_self, Matrix.zero_apply]), fun ζ hζ ↦ ?_⟩
  have e0 : (A - B) 0 0 = ζ := by rw [hζ]; simp
  have e3 : (A - B) 3 3 = ζ := by rw [hζ]; simp
  have heq : q ^ (3 : ℤ) * (1 + q - q ^ 2 - q⁻¹) = q ^ (-3 : ℤ) * (1 + q - q ^ 2 - q⁻¹) := by
    have d0 := hdiag 0; have d3 := hdiag 3
    simp only [Fin.val_zero, CharP.cast_eq_zero, mul_zero, sub_zero] at d0
    have d3_val : (A - B) 3 3 = q ^ (-3 : ℤ) * (1 + q - q ^ 2 - q⁻¹) := by
      convert d3 using 2; norm_num
    exact (d0.symm.trans e0).trans (e3.symm.trans d3_val)
  have hq6_1 : q ^ 6 = 1 := by
    have hcanc := mul_right_cancel₀ hΔ_ne heq
    rw [zpow_ofNat, zpow_neg, zpow_ofNat] at hcanc
    rw [show q ^ 6 = q ^ 3 * q ^ 3 by ring]
    nth_rw 1 [hcanc]
    exact inv_mul_cancel₀ (pow_ne_zero 3 hq)
  exact hq6 hq6_1

end NonVacuityWitnesses

end Papers.arxiv_2112_13326
