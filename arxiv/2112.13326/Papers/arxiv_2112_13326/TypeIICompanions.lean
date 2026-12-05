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

public import Papers.arxiv_2112_13326.TypeIIParam

/-!
# Compatibility and Companions for Leonard Pairs of Type II

Formalization of Sections 20 and 21 of Kazumasa Nomura and Paul Terwilliger, *Compatibility and
companions for Leonard pairs* (`arXiv:2112.13326v1`), under standard Lean axioms over an arbitrary
field $F$:

1. **Basic-sequence characterization of compatibility (`isOmegaCompatible_iff_typeII`)**: for
   matrices $A, B \in \Omega(\theta^*)$ of diameter $d \ge 3$ with associated type-$\mathrm{II}$
   Leonard systems $\Phi, \Phi'$ and basic sequences $(\delta, \mu, h, \delta^*, \mu^*, h^*, \tau)$
   and $(\delta', \mu', h', \delta^*, \mu^*, h^*, \tau')$, compatibility in $\Omega(\theta^*)$ is
   equivalent to the three polynomial equations
   $h^2 = h'^2$,
   $2 h \tau + \mu^2 h^* = 2 h' \tau' + \mu'^2 h^*$, and
   $4 \tau^2 - \mu^2 (\mu^{* 2} + (d - 1)^2 h^{* 2}) =
     4 \tau'^2 - \mu'^2 (\mu^{* 2} + (d - 1)^2 h^{* 2})$.
2. **Complete solution of the compatibility equations and shift/bond characterizations
   (`typeII_compat_eqns_iff`, `isOmegaCompatible_iff_sol_typeII`,
   `typeII_sol1_iff_exists_eq_add_smul_one`,
   `typeII_sol2_iff_exists_eq_bondPartner_add_smul_one`)**: explicit five-branch resolution of the
   compatibility system when $\mathrm{char}(F) \neq 2$ and $\mu^* \neq 0$, together with the
   equivalences characterizing the first two branches by $B = A + \zeta I$ (with
   $\zeta = \delta' - \delta$) and $B = A^\vee + \zeta I$ (with $\zeta = \delta' + \delta$).
3. **Diagonal intersection numbers and closed-form companions for reduced type-$\mathrm{II}$
   systems**: explicit rational formulas for $a_0$, $a_i$ ($1 \le i \le d - 1$), and $a_d$ in terms
   of the type-$\mathrm{II}$ basic sequence (showing exact cancellation of $\mu$ and $\delta^*$),
   reduction of the first two solution branches to $B = A$ ($K = 0$) and $B = A^\vee$
   ($K_{i, i} = 2 a_i$), closed-form diagonal entries of the companion $K = A - B$ in the
   non-trivial $h^* \neq 0$ branches (`companion_diag_typeII_of_sol3`,
   `companion_diag_typeII_of_sol4`) and the $h^* = 0$ branch (`companion_diag_typeII_of_sol5`),
   and explicit diameter $d = 3$ non-vacuity witnesses over $\mathbb{Q}$ realizing all three
   non-trivial companion branches.

## Main declarations

- `IsOmegaLeonardSys.exists_typeIIBasicSeq`,
  `IsLeonardSysTypeIIBasicSeq.star_eq_of_isOmegaLeonardSys`.
- `invVal_eq_iff_typeII`, `splitSeq_endpoints_alt_sub_typeII`, `splitSeq_zero_mul_sub_typeII`,
  `isOmegaCompatible_iff_typeII`.
- `typeII_compat_eqns_iff`, `typeII_compat_eqns_iff_of_basicSeq`,
  `isOmegaCompatible_iff_sol_typeII`.
- `eq_add_sub_smul_one_of_typeII_sol1`, `typeII_sol1_iff_exists_eq_add_smul_one`,
  `eq_bondPartner_add_add_smul_one_of_typeII_sol2`,
  `typeII_sol2_iff_exists_eq_bondPartner_add_smul_one`.
- `IsLeonardSysTypeIIBasicSeq.interA_zero`, `IsLeonardSysTypeIIBasicSeq.interA_last`,
  `IsLeonardSysTypeIIBasicSeq.interA_interior`,
  `IsLeonardSysTypeIIBasicSeq.interA_zero_of_hstar_ne_zero`,
  `IsLeonardSysTypeIIBasicSeq.interA_interior_of_hstar_ne_zero`,
  `IsLeonardSysTypeIIBasicSeq.interA_last_of_hstar_ne_zero`,
  `IsLeonardSysTypeIIBasicSeq.interA_of_hstar_eq_zero`.
- `eq_and_sub_eq_zero_of_typeII_sol1_reduced`,
  `eq_bondPartner_and_sub_diag_of_typeII_sol2_reduced`,
  `companion_diag_typeII_of_sol3`, `companion_diag_typeII_of_sol4`,
  `companion_diag_typeII_of_sol3_and_sol4`, `companion_diag_typeII_of_sol5`.
- `exists_nontrivial_typeII_companion`, `exists_nontrivial_typeII_companion_sol3`,
  `exists_nontrivial_typeII_companion_sol4`.

## Source correspondence

- `main.tex` (`arXiv:2112.13326v1`), Section 20
  (`\label{sec:characterizetype2}`, lines 4353–4547):
  - Shared dual basic variables (lines 4360–4368): `IsOmegaLeonardSys.exists_typeIIBasicSeq`,
    `IsLeonardSysTypeIIBasicSeq.star_eq_of_isOmegaLeonardSys`.
  - `\label{thm:type2main}` (lines 4371–4413): `invVal_eq_iff_typeII`,
    `splitSeq_endpoints_alt_sub_typeII`, `splitSeq_zero_mul_sub_typeII`,
    `isOmegaCompatible_iff_typeII`.
  - `\label{thm:type2sol}` (lines 4418–4538): `typeII_compat_eqns_iff`,
    `typeII_compat_eqns_iff_of_basicSeq`, `isOmegaCompatible_iff_sol_typeII`.
  - Shift and bond characterizations below `\label{thm:type2sol}` (lines 4541–4545):
    `eq_add_sub_smul_one_of_typeII_sol1`, `typeII_sol1_iff_exists_eq_add_smul_one`,
    `eq_bondPartner_add_add_smul_one_of_typeII_sol2`,
    `typeII_sol2_iff_exists_eq_bondPartner_add_smul_one`.
- `main.tex` (`arXiv:2112.13326v1`), Section 21
  (`\label{sec:companiontype2}`, lines 4560–4653):
  - Reduced shift and bond prose cases (lines 4582–4593):
    `eq_and_sub_eq_zero_of_typeII_sol1_reduced`,
    `eq_bondPartner_and_sub_diag_of_typeII_sol2_reduced`.
  - `\label{thm:type2ex2}` (lines 4596–4635): `IsLeonardSysTypeIIBasicSeq.interA_zero`,
    `IsLeonardSysTypeIIBasicSeq.interA_last`, `IsLeonardSysTypeIIBasicSeq.interA_interior`,
    `IsLeonardSysTypeIIBasicSeq.interA_zero_of_hstar_ne_zero`,
    `IsLeonardSysTypeIIBasicSeq.interA_interior_of_hstar_ne_zero`,
    `IsLeonardSysTypeIIBasicSeq.interA_last_of_hstar_ne_zero`,
    `companion_diag_typeII_of_sol3`, `companion_diag_typeII_of_sol4`,
    `companion_diag_typeII_of_sol3_and_sol4`.
  - `\label{thm:type2ex1}` (lines 4639–4652): `IsLeonardSysTypeIIBasicSeq.interA_of_hstar_eq_zero`,
    `companion_diag_typeII_of_sol5`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_13326

open Matrix Module.End

private lemma two_ne_zero_of_ringChar_ne_two' {F : Type*} [Field F] (hc : ringChar F ≠ 2) :
    (2 : F) ≠ 0 := fun h20 ↦ by
  have hdiv : ringChar F ∣ 2 := (ringChar.spec F 2).mp (by simpa [Nat.cast_ofNat] using h20)
  rcases CharP.char_is_prime_or_zero F (ringChar F) with hp | hzero
  · exact hc ((Nat.dvd_prime Nat.prime_two).mp hdiv |>.resolve_left hp.ne_one)
  · rw [hzero] at hdiv; exact absurd (zero_dvd_iff.mp hdiv) (by decide)

private lemma mustar_add_d_sub_one_mul_ne_zero {F : Type*} [Field F] {V : Type*}
    [AddCommGroup V] [Module F V] {d : ℕ} {Φ : LeonardSys F V d}
    {δ μ h δstar μstar hstar τ : F}
    (hb : IsLeonardSysTypeIIBasicSeq Φ δ μ h δstar μstar hstar τ) :
    μstar + ((d : F) - 1) * hstar ≠ 0 := by
  have hd : 3 ≤ d := hb.three_le
  have hm := IsTypeIIBasicSeq.mustar_ne_mul hb (1 - (d : ℤ)) le_rfl (by omega)
  push_cast at hm
  exact fun h0 ↦ hm (by linear_combination h0)

private lemma neg_mustar_add_d_sub_one_mul_ne_zero {F : Type*} [Field F] {V : Type*}
    [AddCommGroup V] [Module F V] {d : ℕ} {Φ : LeonardSys F V d}
    {δ μ h δstar μstar hstar τ : F}
    (hb : IsLeonardSysTypeIIBasicSeq Φ δ μ h δstar μstar hstar τ) :
    -μstar + ((d : F) - 1) * hstar ≠ 0 := by
  have hd : 3 ≤ d := hb.three_le
  have hm := IsTypeIIBasicSeq.mustar_ne_mul hb ((d : ℤ) - 1) (by omega) le_rfl
  push_cast at hm
  exact fun h0 ↦ hm (by linear_combination -h0)

private lemma mustar_add_interior_denoms_ne_zero {F : Type*} [Field F] {V : Type*}
    [AddCommGroup V] [Module F V] {d : ℕ} {Φ : LeonardSys F V d}
    {δ μ h δstar μstar hstar τ : F}
    (hb : IsLeonardSysTypeIIBasicSeq Φ δ μ h δstar μstar hstar τ)
    {i : Fin (d + 1)} (hi1 : 1 ≤ (i : ℕ)) (hi2 : (i : ℕ) ≤ d - 1) :
    μstar + ((d : F) - 2 * ((i : ℕ) : F) - 1) * hstar ≠ 0 ∧
      μstar + ((d : F) - 2 * ((i : ℕ) : F) + 1) * hstar ≠ 0 := by
  have hd : 3 ≤ d := hb.three_le
  have hm1 := IsTypeIIBasicSeq.mustar_ne_mul hb (2 * ((i : ℕ) : ℤ) - (d : ℤ) + 1)
    (by omega) (by omega)
  have hm2 := IsTypeIIBasicSeq.mustar_ne_mul hb (2 * ((i : ℕ) : ℤ) - (d : ℤ) - 1)
    (by omega) (by omega)
  push_cast at hm1 hm2
  exact ⟨fun h0 ↦ hm1 (by linear_combination h0), fun h0 ↦ hm2 (by linear_combination h0)⟩

section BasicSeqCompatibility

variable {F : Type*} [Field F] {d : ℕ} {θstar : Fin (d + 1) → F}
  {A B : Matrix (Fin (d + 1)) (Fin (d + 1)) F}
  {Φ Φ' : LeonardSys F (Fin (d + 1) → F) d}

/-- If $\Phi$ and $\Phi'$ are associated with $A, B \in \Omega(\theta^*)$ and $\Phi$ has
type-$\mathrm{II}$ basic sequence $(\delta, \mu, h, \delta^*, \mu^*, h^*, \tau)$, then $\Phi'$ also
has type $\mathrm{II}$ and admits a basic sequence
$(\delta', \mu', h', \delta^*, \mu^*, h^*, \tau')$ sharing $(\delta^*, \mu^*, h^*)$. -/
theorem IsOmegaLeonardSys.exists_typeIIBasicSeq
    {δ μ h δstar μstar hstar τ : F}
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ')
    (hb : IsLeonardSysTypeIIBasicSeq Φ δ μ h δstar μstar hstar τ) :
    HasLeonardSysType Φ' .typeII ∧
      ∃ δ' μ' h' τ' : F, IsLeonardSysTypeIIBasicSeq Φ' δ' μ' h' δstar μstar hstar τ' :=
  hb.exists_of_thetaStar_eq (hΦ'.thetaStar_eq.trans hΦ.thetaStar_eq.symm)

/-- Two type-$\mathrm{II}$ Leonard systems associated with matrices $A, B \in \Omega(\theta^*)$
have identical dual basic variables $(\delta^*, \mu^*, h^*)$. -/
theorem IsLeonardSysTypeIIBasicSeq.star_eq_of_isOmegaLeonardSys
    {δ μ h δstar μstar hstar τ δ' μ' h' δstar' μstar' hstar' τ' : F}
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ')
    (hb : IsLeonardSysTypeIIBasicSeq Φ δ μ h δstar μstar hstar τ)
    (hb' : IsLeonardSysTypeIIBasicSeq Φ' δ' μ' h' δstar' μstar' hstar' τ') :
    δstar' = δstar ∧ μstar' = μstar ∧ hstar' = hstar :=
  IsTypeIIBasicSeq.star_eq_of_thetaStar_eq hb hb' (by
    rw [Φ'.paramArray_thetaStar, Φ.paramArray_thetaStar, hΦ'.thetaStar_eq, hΦ.thetaStar_eq])

/-- For type-$\mathrm{II}$ Leonard systems $\Phi, \Phi'$ of diameter $d \ge 3$, equality of
invariant values $\kappa = \kappa'$ is equivalent to $h^2 = h'^2$. -/
theorem invVal_eq_iff_typeII {V V' : Type*} [AddCommGroup V] [Module F V]
    [AddCommGroup V'] [Module F V']
    {Ψ : LeonardSys F V d} {Ψ' : LeonardSys F V' d}
    {δ μ h δstar μstar hstar τ δ' μ' h' δstar' μstar' hstar' τ' : F}
    (hd : 3 ≤ d)
    (hb : IsLeonardSysTypeIIBasicSeq Ψ δ μ h δstar μstar hstar τ)
    (hb' : IsLeonardSysTypeIIBasicSeq Ψ' δ' μ' h' δstar' μstar' hstar' τ') :
    Ψ.invVal hd = Ψ'.invVal hd ↔ h ^ 2 = h' ^ 2 := by
  have h4 : (4 : F) ≠ 0 := (IsTypeIIBasicSeq.denom_ne_zero hb).2.2.2
  rw [hb.invVal_eq hd, hb'.invVal_eq hd]
  exact mul_right_inj' h4

/-- Alternating endpoint split-product factorization for type-$\mathrm{II}$ Leonard systems sharing
$(\mu^*, h^*)$:
$\varphi_1 \phi_1 - \varphi'_1 \phi'_1 - \varphi_d \phi_d + \varphi'_d \phi'_d =
d^2 (1 - d) \mu^* (2 h \tau + \mu^2 h^* - 2 h' \tau' - \mu'^2 h^*)$. -/
theorem splitSeq_endpoints_alt_sub_typeII {V V' : Type*} [AddCommGroup V] [Module F V]
    [AddCommGroup V'] [Module F V']
    {Ψ : LeonardSys F V d} {Ψ' : LeonardSys F V' d}
    {δ μ h δ' μ' h' δstar δstar' μstar hstar τ τ' : F}
    (hb : IsLeonardSysTypeIIBasicSeq Ψ δ μ h δstar μstar hstar τ)
    (hb' : IsLeonardSysTypeIIBasicSeq Ψ' δ' μ' h' δstar' μstar hstar τ') :
    Ψ.firstSplitSeq ⟨0, by have := hb.three_le; omega⟩ *
        Ψ.secondSplitSeq ⟨0, by have := hb.three_le; omega⟩ -
      Ψ'.firstSplitSeq ⟨0, by have := hb.three_le; omega⟩ *
        Ψ'.secondSplitSeq ⟨0, by have := hb.three_le; omega⟩ -
      Ψ.firstSplitSeq ⟨d - 1, by have := hb.three_le; omega⟩ *
        Ψ.secondSplitSeq ⟨d - 1, by have := hb.three_le; omega⟩ +
      Ψ'.firstSplitSeq ⟨d - 1, by have := hb.three_le; omega⟩ *
        Ψ'.secondSplitSeq ⟨d - 1, by have := hb.three_le; omega⟩ =
      (d : F) ^ 2 * (1 - (d : F)) * μstar *
        (2 * h * τ + μ ^ 2 * hstar - 2 * h' * τ' - μ' ^ 2 * hstar) := by
  have hd : 3 ≤ d := hb.three_le
  have h2 : (2 : F) ≠ 0 := (IsTypeIIBasicSeq.denom_ne_zero hb).2.2.1
  have hd1 : ((d - 1 : ℕ) : F) = (d : F) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  rw [hb.firstSplitSeq_eq, hb.secondSplitSeq_eq, hb'.firstSplitSeq_eq, hb'.secondSplitSeq_eq,
    hb.firstSplitSeq_eq, hb.secondSplitSeq_eq, hb'.firstSplitSeq_eq, hb'.secondSplitSeq_eq]
  simp only [Nat.cast_zero, zero_add, hd1]
  field_simp
  ring

/-- First-endpoint split-product factorization for type-$\mathrm{II}$ Leonard systems sharing
$(\mu^*, h^*)$: under $h^2 = h'^2$ and $2 h \tau + \mu^2 h^* = 2 h' \tau' + \mu'^2 h^*$,
$\varphi_1 \phi_1 - \varphi'_1 \phi'_1 = \frac{d^2}{4} \bigl(4 \tau^2 - \mu^2 (\mu^{* 2} +
(d - 1)^2 h^{* 2}) - 4 \tau'^2 + \mu'^2 (\mu^{* 2} + (d - 1)^2 h^{* 2})\bigr)$. -/
theorem splitSeq_zero_mul_sub_typeII {V V' : Type*} [AddCommGroup V] [Module F V]
    [AddCommGroup V'] [Module F V']
    {Ψ : LeonardSys F V d} {Ψ' : LeonardSys F V' d}
    {δ μ h δ' μ' h' δstar δstar' μstar hstar τ τ' : F}
    (hb : IsLeonardSysTypeIIBasicSeq Ψ δ μ h δstar μstar hstar τ)
    (hb' : IsLeonardSysTypeIIBasicSeq Ψ' δ' μ' h' δstar' μstar hstar τ')
    (hh : h ^ 2 = h' ^ 2)
    (hlin : 2 * h * τ + μ ^ 2 * hstar = 2 * h' * τ' + μ' ^ 2 * hstar) :
    Ψ.firstSplitSeq ⟨0, by have := hb.three_le; omega⟩ *
        Ψ.secondSplitSeq ⟨0, by have := hb.three_le; omega⟩ -
      Ψ'.firstSplitSeq ⟨0, by have := hb.three_le; omega⟩ *
        Ψ'.secondSplitSeq ⟨0, by have := hb.three_le; omega⟩ =
      (d : F) ^ 2 / 4 *
        (4 * τ ^ 2 - μ ^ 2 * (μstar ^ 2 + ((d : F) - 1) ^ 2 * hstar ^ 2) -
          4 * τ' ^ 2 + μ' ^ 2 * (μstar ^ 2 + ((d : F) - 1) ^ 2 * hstar ^ 2)) := by
  have h2 : (2 : F) ≠ 0 := (IsTypeIIBasicSeq.denom_ne_zero hb).2.2.1
  have h4 : (4 : F) ≠ 0 := (IsTypeIIBasicSeq.denom_ne_zero hb).2.2.2
  rw [hb.firstSplitSeq_eq, hb.secondSplitSeq_eq, hb'.firstSplitSeq_eq, hb'.secondSplitSeq_eq]
  simp only [Nat.cast_zero, zero_add]
  field_simp
  linear_combination
    4 * ((d : F) ^ 2 * ((d : F) - 1) ^ 2 * μstar ^ 2 * hh -
      2 * (d : F) ^ 2 * ((d : F) - 1) * μstar * hlin)

/-- Basic-sequence characterization of compatibility on $\Omega(\theta^*)$ for type-$\mathrm{II}$
Leonard systems ($d \ge 3$): $A$ and $B$ are compatible if and only if
$h^2 = h'^2$,
$2 h \tau + \mu^2 h^* = 2 h' \tau' + \mu'^2 h^*$, and
$4 \tau^2 - \mu^2 (\mu^{* 2} + (d - 1)^2 h^{* 2}) =
  4 \tau'^2 - \mu'^2 (\mu^{* 2} + (d - 1)^2 h^{* 2})$. -/
theorem isOmegaCompatible_iff_typeII
    {δ μ h δ' μ' h' δstar μstar hstar τ τ' : F}
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ')
    (hb : IsLeonardSysTypeIIBasicSeq Φ δ μ h δstar μstar hstar τ)
    (hb' : IsLeonardSysTypeIIBasicSeq Φ' δ' μ' h' δstar μstar hstar τ') :
    IsOmegaCompatible θstar A B ↔
      h ^ 2 = h' ^ 2 ∧
        2 * h * τ + μ ^ 2 * hstar = 2 * h' * τ' + μ' ^ 2 * hstar ∧
        4 * τ ^ 2 - μ ^ 2 * (μstar ^ 2 + ((d : F) - 1) ^ 2 * hstar ^ 2) =
          4 * τ' ^ 2 - μ' ^ 2 * (μstar ^ 2 + ((d : F) - 1) ^ 2 * hstar ^ 2) := by
  have hd : 3 ≤ d := hb.three_le
  rcases IsTypeIIBasicSeq.denom_ne_zero hb with ⟨hdF, hd1F, _, h4⟩
  have hμs : μstar ≠ 0 := IsTypeIIBasicSeq.mustar_ne_zero hb
  have hfac1 : (d : F) ^ 2 * (1 - (d : F)) * μstar ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hdF)
      (fun h0 ↦ hd1F (by linear_combination -h0))) hμs
  have hfac2 : (d : F) ^ 2 / 4 ≠ 0 := div_ne_zero (pow_ne_zero 2 hdF) h4
  rw [isOmegaCompatible_iff_invVal_and_endpoints_typeII hd hΦ hΦ' hb.hasLeonardSysType,
    invVal_eq_iff_typeII hd hb hb']
  refine and_congr_right fun hh ↦ ?_
  have halt := splitSeq_endpoints_alt_sub_typeII hb hb'
  constructor
  · rintro ⟨h0, hd_eq⟩
    have h0' :
        (d : F) ^ 2 * (1 - (d : F)) * μstar *
          (2 * h * τ + μ ^ 2 * hstar - 2 * h' * τ' - μ' ^ 2 * hstar) = 0 := by
      linear_combination -halt + h0 - hd_eq
    have hlin : 2 * h * τ + μ ^ 2 * hstar = 2 * h' * τ' + μ' ^ 2 * hstar :=
      sub_eq_zero.mp (by
        have hz := (mul_eq_zero.mp h0').resolve_left hfac1
        linear_combination hz)
    have hzero := splitSeq_zero_mul_sub_typeII hb hb' hh hlin
    have h1' :
        (d : F) ^ 2 / 4 *
          (4 * τ ^ 2 - μ ^ 2 * (μstar ^ 2 + ((d : F) - 1) ^ 2 * hstar ^ 2) -
            4 * τ' ^ 2 + μ' ^ 2 * (μstar ^ 2 + ((d : F) - 1) ^ 2 * hstar ^ 2)) = 0 := by
      linear_combination -hzero + h0
    have hquad :
        4 * τ ^ 2 - μ ^ 2 * (μstar ^ 2 + ((d : F) - 1) ^ 2 * hstar ^ 2) =
          4 * τ' ^ 2 - μ' ^ 2 * (μstar ^ 2 + ((d : F) - 1) ^ 2 * hstar ^ 2) := by
      have hz := (mul_eq_zero.mp h1').resolve_left hfac2
      linear_combination hz
    exact ⟨hlin, hquad⟩
  · rintro ⟨hlin, hquad⟩
    have hzero := splitSeq_zero_mul_sub_typeII hb hb' hh hlin
    have h0 :
        Φ.firstSplitSeq ⟨0, by omega⟩ * Φ.secondSplitSeq ⟨0, by omega⟩ =
          Φ'.firstSplitSeq ⟨0, by omega⟩ * Φ'.secondSplitSeq ⟨0, by omega⟩ := by
      have hdiff :
          Φ.firstSplitSeq ⟨0, by omega⟩ * Φ.secondSplitSeq ⟨0, by omega⟩ -
            Φ'.firstSplitSeq ⟨0, by omega⟩ * Φ'.secondSplitSeq ⟨0, by omega⟩ = 0 := by
        rw [hzero, show 4 * τ ^ 2 - μ ^ 2 * (μstar ^ 2 + ((d : F) - 1) ^ 2 * hstar ^ 2) -
            4 * τ' ^ 2 + μ' ^ 2 * (μstar ^ 2 + ((d : F) - 1) ^ 2 * hstar ^ 2) = 0 by
            linear_combination hquad, mul_zero]
      exact sub_eq_zero.mp hdiff
    have hd_eq :
        Φ.firstSplitSeq ⟨d - 1, by omega⟩ * Φ.secondSplitSeq ⟨d - 1, by omega⟩ =
          Φ'.firstSplitSeq ⟨d - 1, by omega⟩ * Φ'.secondSplitSeq ⟨d - 1, by omega⟩ := by
      have hrhs :
          (d : F) ^ 2 * (1 - (d : F)) * μstar *
            (2 * h * τ + μ ^ 2 * hstar - 2 * h' * τ' - μ' ^ 2 * hstar) = 0 := by
        rw [show 2 * h * τ + μ ^ 2 * hstar - 2 * h' * τ' - μ' ^ 2 * hstar = 0 by
          linear_combination hlin, mul_zero]
      linear_combination -halt - hrhs + h0
    exact ⟨h0, hd_eq⟩

/-- Complete five-branch solution of the type-$\mathrm{II}$ compatibility equations over any field
$F$ with $\mathrm{char}(F) \neq 2$ and $\mu^* \neq 0$. -/
theorem typeII_compat_eqns_iff (hc : ringChar F ≠ 2) {d : ℕ}
    {μ h μ' h' μstar hstar τ τ' : F} (hμs : μstar ≠ 0) :
    (h ^ 2 = h' ^ 2 ∧
      2 * h * τ + μ ^ 2 * hstar = 2 * h' * τ' + μ' ^ 2 * hstar ∧
      4 * τ ^ 2 - μ ^ 2 * (μstar ^ 2 + ((d : F) - 1) ^ 2 * hstar ^ 2) =
        4 * τ' ^ 2 - μ' ^ 2 * (μstar ^ 2 + ((d : F) - 1) ^ 2 * hstar ^ 2)) ↔
      (h' = h ∧ τ' = τ ∧ μ' ^ 2 = μ ^ 2) ∨
      (h' = -h ∧ τ' = -τ ∧ μ' ^ 2 = μ ^ 2) ∨
      (hstar ≠ 0 ∧ h' = h ∧ h ≠ 0 ∧
        τ' = -τ - h / (2 * hstar) * (μstar ^ 2 + ((d : F) - 1) ^ 2 * hstar ^ 2) ∧
        μ' ^ 2 = μ ^ 2 + h / hstar ^ 2 *
          (4 * hstar * τ + h * (μstar ^ 2 + ((d : F) - 1) ^ 2 * hstar ^ 2))) ∨
      (hstar ≠ 0 ∧ h' = -h ∧ h ≠ 0 ∧
        τ' = τ + h / (2 * hstar) * (μstar ^ 2 + ((d : F) - 1) ^ 2 * hstar ^ 2) ∧
        μ' ^ 2 = μ ^ 2 + h / hstar ^ 2 *
          (4 * hstar * τ + h * (μstar ^ 2 + ((d : F) - 1) ^ 2 * hstar ^ 2))) ∨
      (hstar = 0 ∧ h' = h ∧ h = 0 ∧
        4 * (τ ^ 2 - τ' ^ 2) = (μ ^ 2 - μ' ^ 2) * μstar ^ 2) := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_ringChar_ne_two' hc
  have h4 : (4 : F) ≠ 0 := by
    have : (4 : F) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  let C : F := μstar ^ 2 + ((d : F) - 1) ^ 2 * hstar ^ 2
  constructor
  · rintro ⟨heq1, heq2, heq3⟩
    by_cases hhs : hstar = 0
    · have h2b : h * τ = h' * τ' := by
        have hmul : 2 * (h * τ - h' * τ') = 0 := by
          rw [hhs] at heq2; linear_combination heq2
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left h2)
      have h3b : 4 * (τ ^ 2 - τ' ^ 2) = (μ ^ 2 - μ' ^ 2) * μstar ^ 2 := by
        rw [hhs] at heq3; linear_combination heq3
      by_cases hh0 : h = 0
      · have hh'0 : h' = 0 := by
          have : h' ^ 2 = 0 := by rw [← heq1, hh0]; ring
          exact eq_zero_of_pow_eq_zero this
        exact Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨hhs, by rw [hh0, hh'0], hh0, h3b⟩
      · rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq1.symm with hh' | hh'
        · have hτ' : τ' = τ :=
            mul_left_cancel₀ hh0 (by rw [hh'] at h2b; exact h2b.symm)
          have hμ' : μ' ^ 2 = μ ^ 2 := by
            have hmul : (μ ^ 2 - μ' ^ 2) * μstar ^ 2 = 0 := by
              rw [hτ'] at h3b; linear_combination -h3b
            exact (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (pow_ne_zero 2 hμs))).symm
          exact Or.inl ⟨hh', hτ', hμ'⟩
        · have hτ' : τ' = -τ := by
            have hmul : h * (τ + τ') = 0 := by rw [hh'] at h2b; linear_combination h2b
            have hsum : τ + τ' = 0 := (mul_eq_zero.mp hmul).resolve_left hh0
            linear_combination hsum
          have hμ' : μ' ^ 2 = μ ^ 2 := by
            have hmul : (μ ^ 2 - μ' ^ 2) * μstar ^ 2 = 0 := by
              rw [hτ'] at h3b; linear_combination -h3b
            exact (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (pow_ne_zero 2 hμs))).symm
          exact Or.inr <| Or.inl ⟨hh', hτ', hμ'⟩
    · by_cases hh0 : h = 0
      · have hh'0 : h' = 0 := by
          have : h' ^ 2 = 0 := by rw [← heq1, hh0]; ring
          exact eq_zero_of_pow_eq_zero this
        have hμ' : μ' ^ 2 = μ ^ 2 := by
          have hmul : (μ' ^ 2 - μ ^ 2) * hstar = 0 := by
            rw [hh0, hh'0] at heq2; linear_combination -heq2
          exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hhs)
        have hτsq : τ' ^ 2 = τ ^ 2 := by
          have hmul : 4 * (τ' ^ 2 - τ ^ 2) = 0 := by
            rw [hμ'] at heq3; linear_combination -heq3
          exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left h4)
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hτsq with hτ' | hτ'
        · exact Or.inl ⟨by rw [hh0, hh'0], hτ', hμ'⟩
        · exact Or.inr <| Or.inl ⟨by rw [hh0, hh'0]; ring, hτ', hμ'⟩
      · rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq1.symm with hh' | hh'
        · have hμ'aux : μ' ^ 2 = μ ^ 2 + 2 * h * (τ - τ') / hstar := by
            rw [hh'] at heq2
            have hmul : (μ' ^ 2 - μ ^ 2) * hstar = 2 * h * (τ - τ') := by
              linear_combination -heq2
            field_simp
            linear_combination hmul
          have hfac : (τ - τ') * (2 * (τ + τ') + h / hstar * C) = 0 := by
            have h1 : 4 * (τ ^ 2 - τ' ^ 2) + (μ' ^ 2 - μ ^ 2) * C = 0 := by
              dsimp only [C]; linear_combination heq3
            rw [hμ'aux] at h1
            have h2fac : 2 * ((τ - τ') * (2 * (τ + τ') + h / hstar * C)) = 0 := by
              field_simp at h1 ⊢
              linear_combination h1
            exact (mul_eq_zero.mp h2fac).resolve_left h2
          rcases mul_eq_zero.mp hfac with hτeq | hτlin
          · have hτ' : τ' = τ := (sub_eq_zero.mp hτeq).symm
            have hμ' : μ' ^ 2 = μ ^ 2 := by rw [hμ'aux, hτ']; simp
            exact Or.inl ⟨hh', hτ', hμ'⟩
          · have hτ' : τ' = -τ - h / (2 * hstar) * C := by
              field_simp at hτlin ⊢
              linear_combination hτlin
            have hμ' : μ' ^ 2 = μ ^ 2 + h / hstar ^ 2 * (4 * hstar * τ + h * C) := by
              rw [hμ'aux, hτ']
              field_simp
              ring
            exact Or.inr <| Or.inr <| Or.inl ⟨hhs, hh', hh0, hτ', hμ'⟩
        · have hμ'aux : μ' ^ 2 = μ ^ 2 + 2 * h * (τ + τ') / hstar := by
            rw [hh'] at heq2
            have hmul : (μ' ^ 2 - μ ^ 2) * hstar = 2 * h * (τ + τ') := by
              linear_combination -heq2
            field_simp
            linear_combination hmul
          have hfac : (τ + τ') * (2 * (τ - τ') + h / hstar * C) = 0 := by
            have h1 : 4 * (τ ^ 2 - τ' ^ 2) + (μ' ^ 2 - μ ^ 2) * C = 0 := by
              dsimp only [C]; linear_combination heq3
            rw [hμ'aux] at h1
            have h2fac : 2 * ((τ + τ') * (2 * (τ - τ') + h / hstar * C)) = 0 := by
              field_simp at h1 ⊢
              linear_combination h1
            exact (mul_eq_zero.mp h2fac).resolve_left h2
          rcases mul_eq_zero.mp hfac with hτeq | hτlin
          · have hτ' : τ' = -τ := by linear_combination hτeq
            have hμ' : μ' ^ 2 = μ ^ 2 := by rw [hμ'aux, hτ']; simp
            exact Or.inr <| Or.inl ⟨hh', hτ', hμ'⟩
          · have hτ' : τ' = τ + h / (2 * hstar) * C := by
              field_simp at hτlin ⊢
              linear_combination -hτlin
            have hμ' : μ' ^ 2 = μ ^ 2 + h / hstar ^ 2 * (4 * hstar * τ + h * C) := by
              rw [hμ'aux, hτ']
              field_simp
              ring
            exact Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨hhs, hh', hh0, hτ', hμ'⟩
  · rintro (⟨rfl, rfl, hμ'⟩ | ⟨rfl, rfl, hμ'⟩ | ⟨hhs, rfl, _, rfl, hμ'⟩ |
      ⟨hhs, rfl, _, rfl, hμ'⟩ | ⟨rfl, rfl, rfl, h3b⟩)
    · exact ⟨rfl, by rw [hμ'], by rw [hμ']⟩
    · exact ⟨by ring, by rw [hμ']; ring, by rw [hμ']; ring⟩
    · refine ⟨rfl, ?_, ?_⟩
      · rw [hμ']; field_simp; ring
      · rw [hμ']; field_simp; ring
    · refine ⟨by ring, ?_, ?_⟩
      · rw [hμ']; field_simp; ring
      · rw [hμ']; field_simp; ring
    · exact ⟨rfl, by ring, by linear_combination h3b⟩

/-- Specialization of `typeII_compat_eqns_iff` to a type-$\mathrm{II}$ basic sequence, discharging
$\mathrm{char}(F) \neq 2$ and $\mu^* \neq 0$ automatically. -/
theorem typeII_compat_eqns_iff_of_basicSeq {V : Type*} [AddCommGroup V] [Module F V]
    {Ψ : LeonardSys F V d} {δ μ h δstar μstar hstar τ μ' h' τ' : F}
    (hb : IsLeonardSysTypeIIBasicSeq Ψ δ μ h δstar μstar hstar τ) :
    (h ^ 2 = h' ^ 2 ∧
      2 * h * τ + μ ^ 2 * hstar = 2 * h' * τ' + μ' ^ 2 * hstar ∧
      4 * τ ^ 2 - μ ^ 2 * (μstar ^ 2 + ((d : F) - 1) ^ 2 * hstar ^ 2) =
        4 * τ' ^ 2 - μ' ^ 2 * (μstar ^ 2 + ((d : F) - 1) ^ 2 * hstar ^ 2)) ↔
      (h' = h ∧ τ' = τ ∧ μ' ^ 2 = μ ^ 2) ∨
      (h' = -h ∧ τ' = -τ ∧ μ' ^ 2 = μ ^ 2) ∨
      (hstar ≠ 0 ∧ h' = h ∧ h ≠ 0 ∧
        τ' = -τ - h / (2 * hstar) * (μstar ^ 2 + ((d : F) - 1) ^ 2 * hstar ^ 2) ∧
        μ' ^ 2 = μ ^ 2 + h / hstar ^ 2 *
          (4 * hstar * τ + h * (μstar ^ 2 + ((d : F) - 1) ^ 2 * hstar ^ 2))) ∨
      (hstar ≠ 0 ∧ h' = -h ∧ h ≠ 0 ∧
        τ' = τ + h / (2 * hstar) * (μstar ^ 2 + ((d : F) - 1) ^ 2 * hstar ^ 2) ∧
        μ' ^ 2 = μ ^ 2 + h / hstar ^ 2 *
          (4 * hstar * τ + h * (μstar ^ 2 + ((d : F) - 1) ^ 2 * hstar ^ 2))) ∨
      (hstar = 0 ∧ h' = h ∧ h = 0 ∧
        4 * (τ ^ 2 - τ' ^ 2) = (μ ^ 2 - μ' ^ 2) * μstar ^ 2) :=
  typeII_compat_eqns_iff hb.ringChar_ne_two (IsTypeIIBasicSeq.mustar_ne_zero hb)

/-- Five-branch characterization of compatibility on $\Omega(\theta^*)$ for type-$\mathrm{II}$
Leonard systems in terms of their basic sequences. -/
theorem isOmegaCompatible_iff_sol_typeII
    {δ μ h δ' μ' h' δstar μstar hstar τ τ' : F}
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ')
    (hb : IsLeonardSysTypeIIBasicSeq Φ δ μ h δstar μstar hstar τ)
    (hb' : IsLeonardSysTypeIIBasicSeq Φ' δ' μ' h' δstar μstar hstar τ') :
    IsOmegaCompatible θstar A B ↔
      (h' = h ∧ τ' = τ ∧ μ' ^ 2 = μ ^ 2) ∨
      (h' = -h ∧ τ' = -τ ∧ μ' ^ 2 = μ ^ 2) ∨
      (hstar ≠ 0 ∧ h' = h ∧ h ≠ 0 ∧
        τ' = -τ - h / (2 * hstar) * (μstar ^ 2 + ((d : F) - 1) ^ 2 * hstar ^ 2) ∧
        μ' ^ 2 = μ ^ 2 + h / hstar ^ 2 *
          (4 * hstar * τ + h * (μstar ^ 2 + ((d : F) - 1) ^ 2 * hstar ^ 2))) ∨
      (hstar ≠ 0 ∧ h' = -h ∧ h ≠ 0 ∧
        τ' = τ + h / (2 * hstar) * (μstar ^ 2 + ((d : F) - 1) ^ 2 * hstar ^ 2) ∧
        μ' ^ 2 = μ ^ 2 + h / hstar ^ 2 *
          (4 * hstar * τ + h * (μstar ^ 2 + ((d : F) - 1) ^ 2 * hstar ^ 2))) ∨
      (hstar = 0 ∧ h' = h ∧ h = 0 ∧
        4 * (τ ^ 2 - τ' ^ 2) = (μ ^ 2 - μ' ^ 2) * μstar ^ 2) :=
  (isOmegaCompatible_iff_typeII hΦ hΦ' hb hb').trans (typeII_compat_eqns_iff_of_basicSeq hb)

/-- In the first compatibility branch ($h' = h$, $\tau' = \tau$, $\mu'^2 = \mu^2$), the matrices
$A, B \in \Omega(\theta^*)$ satisfy $B = A + (\delta' - \delta) I$. -/
theorem eq_add_sub_smul_one_of_typeII_sol1
    {δ μ h δ' μ' h' δstar μstar hstar τ τ' : F}
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ')
    (hb : IsLeonardSysTypeIIBasicSeq Φ δ μ h δstar μstar hstar τ)
    (hb' : IsLeonardSysTypeIIBasicSeq Φ' δ' μ' h' δstar μstar hstar τ')
    (hsol : h' = h ∧ τ' = τ ∧ μ' ^ 2 = μ ^ 2) :
    B = A + (δ' - δ) • 1 := by
  rcases hsol with ⟨hh', hτ', hμsq⟩
  have hshift :
      ∀ {Ψ : LeonardSys F (Fin (d + 1) → F) d} {μ₀ : F},
        IsOmegaLeonardSys θstar A Ψ →
        IsLeonardSysTypeIIBasicSeq Ψ δ μ₀ h δstar μstar hstar τ →
        μ' = μ₀ → B = A + (δ' - δ) • 1 := by
    intro Ψ μ₀ hΨ hbΨ hμeq
    subst hμeq
    let Ψ₁ := Ψ.affine 1 (δ' - δ) 1 0 one_ne_zero one_ne_zero
    have hΨ₁ : IsOmegaLeonardSys θstar (A + (δ' - δ) • 1) Ψ₁ := hΨ.add_smul_one (δ' - δ)
    have hbΨ₁ : IsLeonardSysTypeIIBasicSeq Ψ₁ δ' μ' h' δstar μstar hstar τ' := by
      rw [hh', hτ']
      simpa [Ψ₁] using hbΨ.affine 1 (δ' - δ) 1 0 one_ne_zero one_ne_zero
    have hpar : Ψ₁.paramArray = Φ'.paramArray :=
      hbΨ₁.paramArray_eq.trans hb'.paramArray_eq.symm
    rcases (Ψ₁.isIsomorphic_iff_paramArray_eq Φ').mpr hpar with ⟨σ, hσA, hσAs, _, _⟩
    have hLPiso : IsLeonardPairIso (Matrix.toLin' (A + (δ' - δ) • 1))
        (Matrix.toLin' (diagonal θstar))
        (Matrix.toLin' B) (Matrix.toLin' (diagonal θstar)) :=
      ⟨σ, (congrArg σ hΨ₁.A_eq.symm).trans (hσA.trans hΦ'.A_eq),
        (congrArg σ hΨ₁.Astar_eq.symm).trans (hσAs.trans hΦ'.Astar_eq)⟩
    exact ((isLeonardPairIso_toLin'_iff_eq_of_mem_omegaSet
      hΨ₁.mem_omegaSet hΦ'.mem_omegaSet).mp hLPiso).symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hμsq with hμeq | hμeq
  · exact hshift hΦ hb hμeq
  · exact hshift hΦ.ddown hb.ddown hμeq

/-- The first compatibility branch ($h' = h$, $\tau' = \tau$, $\mu'^2 = \mu^2$) holds if and only
if there exists $\zeta \in F$ such that $B = A + \zeta I$. -/
theorem typeII_sol1_iff_exists_eq_add_smul_one
    {δ μ h δ' μ' h' δstar μstar hstar τ τ' : F}
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ')
    (hb : IsLeonardSysTypeIIBasicSeq Φ δ μ h δstar μstar hstar τ)
    (hb' : IsLeonardSysTypeIIBasicSeq Φ' δ' μ' h' δstar μstar hstar τ') :
    (h' = h ∧ τ' = τ ∧ μ' ^ 2 = μ ^ 2) ↔ ∃ ζ : F, B = A + ζ • 1 := by
  constructor
  · intro hsol
    exact ⟨δ' - δ, eq_add_sub_smul_one_of_typeII_sol1 hΦ hΦ' hb hb' hsol⟩
  · rintro ⟨ζ, rfl⟩
    let Ψ := Φ.affine 1 ζ 1 0 one_ne_zero one_ne_zero
    have hΨ : IsOmegaLeonardSys θstar (A + ζ • 1) Ψ := hΦ.add_smul_one ζ
    have hbΨ : IsLeonardSysTypeIIBasicSeq Ψ (δ + ζ) μ h δstar μstar hstar τ := by
      simpa [Ψ] using hb.affine 1 ζ 1 0 one_ne_zero one_ne_zero
    rcases hΨ.eq_or_eq_ddown hΦ' with rfl | rfl
    · rcases hb'.eq hbΨ with ⟨-, rfl, rfl, -, -, -, rfl⟩
      exact ⟨rfl, rfl, rfl⟩
    · rcases hb'.eq hbΨ.ddown with ⟨-, rfl, rfl, -, -, -, rfl⟩
      exact ⟨rfl, rfl, by ring⟩

/-- In the second compatibility branch ($h' = -h$, $\tau' = -\tau$, $\mu'^2 = \mu^2$), the
matrices $A, B \in \Omega(\theta^*)$ satisfy $B = A^\vee + (\delta' + \delta) I$. -/
theorem eq_bondPartner_add_add_smul_one_of_typeII_sol2
    {δ μ h δ' μ' h' δstar μstar hstar τ τ' : F}
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ')
    (hb : IsLeonardSysTypeIIBasicSeq Φ δ μ h δstar μstar hstar τ)
    (hb' : IsLeonardSysTypeIIBasicSeq Φ' δ' μ' h' δstar μstar hstar τ')
    (hsol : h' = -h ∧ τ' = -τ ∧ μ' ^ 2 = μ ^ 2) :
    B = bondPartner A + (δ' + δ) • 1 := by
  have h1 := eq_add_sub_smul_one_of_typeII_sol1 hΦ.bondPartner hΦ' hb.bondPartner hb'
    ⟨hsol.1, hsol.2.1, by rw [hsol.2.2]; ring⟩
  simpa [sub_neg_eq_add] using h1

/-- The second compatibility branch ($h' = -h$, $\tau' = -\tau$, $\mu'^2 = \mu^2$) holds if and
only if there exists $\zeta \in F$ such that $B = A^\vee + \zeta I$. -/
theorem typeII_sol2_iff_exists_eq_bondPartner_add_smul_one
    {δ μ h δ' μ' h' δstar μstar hstar τ τ' : F}
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ')
    (hb : IsLeonardSysTypeIIBasicSeq Φ δ μ h δstar μstar hstar τ)
    (hb' : IsLeonardSysTypeIIBasicSeq Φ' δ' μ' h' δstar μstar hstar τ') :
    (h' = -h ∧ τ' = -τ ∧ μ' ^ 2 = μ ^ 2) ↔ ∃ ζ : F, B = bondPartner A + ζ • 1 := by
  simpa [neg_sq] using
    typeII_sol1_iff_exists_eq_add_smul_one hΦ.bondPartner hΦ' hb.bondPartner hb'

end BasicSeqCompatibility

section TypeIIIntersectionNumbers

variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V] {d : ℕ}
  {Φ : LeonardSys F V d}

/-- Closed-form expression for the initial diagonal intersection number $a_0$ of a
type-$\mathrm{II}$ Leonard system in terms of its basic sequence (independent of $\mu$ and
$\delta^*$). -/
theorem IsLeonardSysTypeIIBasicSeq.interA_zero {δ μ h δstar μstar hstar τ : F}
    (hb : IsLeonardSysTypeIIBasicSeq Φ δ μ h δstar μstar hstar τ) :
    Φ.interA 0 =
      δ - (d : F) * (2 * τ - ((d : F) - 1) * h * μstar) /
        (2 * (μstar + ((d : F) - 1) * hstar)) := by
  have hd : 3 ≤ d := hb.three_le
  have h2 : (2 : F) ≠ 0 := (IsTypeIIBasicSeq.denom_ne_zero hb).2.2.1
  have hden : μstar + ((d : F) - 1) * hstar ≠ 0 := mustar_add_d_sub_one_mul_ne_zero hb
  rw [Φ.interA_zero_eq_theta_add (by omega), hb.theta_eq, hb.firstSplitSeq_eq,
    hb.thetaStar_eq, hb.thetaStar_eq]
  simp only [Fin.val_zero, Nat.cast_zero, Nat.cast_one, zero_add]
  have hsub :
      (δstar + μstar * (0 - (d : F) / 2) + hstar * 0 * ((d : F) - 0)) -
        (δstar + μstar * (1 - (d : F) / 2) + hstar * 1 * ((d : F) - 1)) =
      -(μstar + ((d : F) - 1) * hstar) := by ring
  rw [hsub]
  field_simp
  ring

/-- Closed-form expression for the final diagonal intersection number $a_d$ of a
type-$\mathrm{II}$ Leonard system in terms of its basic sequence (independent of $\mu$ and
$\delta^*$). -/
theorem IsLeonardSysTypeIIBasicSeq.interA_last {δ μ h δstar μstar hstar τ : F}
    (hb : IsLeonardSysTypeIIBasicSeq Φ δ μ h δstar μstar hstar τ) :
    Φ.interA (Fin.last d) =
      δ - (d : F) * (2 * τ + ((d : F) - 1) * h * μstar) /
        (2 * (-μstar + ((d : F) - 1) * hstar)) := by
  have hd : 3 ≤ d := hb.three_le
  have h2 : (2 : F) ≠ 0 := (IsTypeIIBasicSeq.denom_ne_zero hb).2.2.1
  have hden : -μstar + ((d : F) - 1) * hstar ≠ 0 := neg_mustar_add_d_sub_one_mul_ne_zero hb
  have hd1 : ((d - 1 : ℕ) : F) = (d : F) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  change Φ.interA ⟨d, Nat.lt_succ_self d⟩ = _
  rw [Φ.interA_last_eq_theta_add (by omega), hb.theta_eq, hb.firstSplitSeq_eq,
    hb.thetaStar_eq, hb.thetaStar_eq]
  simp only [hd1]
  have hsub :
      (δstar + μstar * ((d : F) - (d : F) / 2) + hstar * (d : F) * ((d : F) - (d : F))) -
        (δstar + μstar * ((d : F) - 1 - (d : F) / 2) +
          hstar * ((d : F) - 1) * ((d : F) - ((d : F) - 1))) =
      -(-μstar + ((d : F) - 1) * hstar) := by ring
  rw [hsub]
  field_simp
  ring

/-- Closed-form expression for an interior diagonal intersection number $a_i$ ($1 \le i \le d - 1$)
of a type-$\mathrm{II}$ Leonard system in terms of its basic sequence (independent of $\mu$ and
$\delta^*$). -/
theorem IsLeonardSysTypeIIBasicSeq.interA_interior {δ μ h δstar μstar hstar τ : F}
    (hb : IsLeonardSysTypeIIBasicSeq Φ δ μ h δstar μstar hstar τ)
    {i : Fin (d + 1)} (hi1 : 1 ≤ (i : ℕ)) (hi2 : (i : ℕ) ≤ d - 1) :
    Φ.interA i =
      δ +
        (h * (2 * (((d : F) - 2 * ((i : ℕ) : F)) ^ 2 - (d : F)) * μstar ^ 2 +
            2 * ((d : F) - 2 * ((i : ℕ) : F)) *
              (((d : F) - 2 * ((i : ℕ) : F)) ^ 2 - 1) * μstar * hstar +
            ((((d : F) - 2 * ((i : ℕ) : F)) ^ 2 - 1) *
                ((d : F) * ((d : F) - 1) - 2 * ((i : ℕ) : F) * ((d : F) - ((i : ℕ) : F))) -
              ((d : F) * ((d : F) + 1) - 2 * ((i : ℕ) : F) * ((d : F) - ((i : ℕ) : F))) *
                ((d : F) - 1) ^ 2) * hstar ^ 2) -
          4 * (((d : F) - 2 * ((i : ℕ) : F)) * μstar +
            ((d : F) * ((d : F) + 1) - 2 * ((i : ℕ) : F) * ((d : F) - ((i : ℕ) : F))) * hstar) *
            τ) /
          (4 * (μstar + ((d : F) - 2 * ((i : ℕ) : F) - 1) * hstar) *
            (μstar + ((d : F) - 2 * ((i : ℕ) : F) + 1) * hstar)) := by
  have hd : 3 ≤ d := hb.three_le
  have h2 : (2 : F) ≠ 0 := (IsTypeIIBasicSeq.denom_ne_zero hb).2.2.1
  have h4 : (4 : F) ≠ 0 := (IsTypeIIBasicSeq.denom_ne_zero hb).2.2.2
  rcases mustar_add_interior_denoms_ne_zero hb hi1 hi2 with ⟨hDm, hDp⟩
  have hi_sub : (((i : ℕ) - 1 : ℕ) : F) = ((i : ℕ) : F) - 1 := by
    rw [Nat.cast_sub hi1, Nat.cast_one]
  rw [Φ.interA_eq_theta_add (by omega) (by omega), hb.theta_eq, hb.firstSplitSeq_eq,
    hb.firstSplitSeq_eq, hb.thetaStar_eq, hb.thetaStar_eq, hb.thetaStar_eq]
  simp only [hi_sub, Nat.cast_add, Nat.cast_one]
  set D1 : F := μstar + ((d : F) - 2 * ((i : ℕ) : F) - 1) * hstar
  set D2 : F := μstar + ((d : F) - 2 * ((i : ℕ) : F) + 1) * hstar
  have hD1 : D1 ≠ 0 := hDm
  have hD2 : D2 ≠ 0 := hDp
  have hsub1 :
      (δstar + μstar * (((i : ℕ) : F) - (d : F) / 2) +
          hstar * ((i : ℕ) : F) * ((d : F) - ((i : ℕ) : F))) -
        (δstar + μstar * (((i : ℕ) : F) - 1 - (d : F) / 2) +
          hstar * (((i : ℕ) : F) - 1) * ((d : F) - (((i : ℕ) : F) - 1))) = D2 := by
    dsimp only [D2]; ring
  have hsub2 :
      (δstar + μstar * (((i : ℕ) : F) - (d : F) / 2) +
          hstar * ((i : ℕ) : F) * ((d : F) - ((i : ℕ) : F))) -
        (δstar + μstar * (((i : ℕ) : F) + 1 - (d : F) / 2) +
          hstar * (((i : ℕ) : F) + 1) * ((d : F) - (((i : ℕ) : F) + 1))) = -D1 := by
    dsimp only [D1]; ring
  rw [hsub1, hsub2]
  change _ = δ + _ / (4 * D1 * D2)
  field_simp
  dsimp only [D1, D2]
  ring

/-- Decomposition of $a_0$ when $h^* \neq 0$ into parts separated under the companion involutions
of type $\mathrm{II}$. -/
theorem IsLeonardSysTypeIIBasicSeq.interA_zero_of_hstar_ne_zero
    {δ μ h δstar μstar hstar τ : F}
    (hb : IsLeonardSysTypeIIBasicSeq Φ δ μ h δstar μstar hstar τ) (hhs : hstar ≠ 0) :
    Φ.interA 0 =
      δ + (d : F) * h * (μstar + ((d : F) - 1) * hstar) / (4 * hstar) -
        (d : F) * (4 * hstar * τ + h * (μstar ^ 2 + ((d : F) - 1) ^ 2 * hstar ^ 2)) /
          (4 * hstar * (μstar + ((d : F) - 1) * hstar)) := by
  have h2 : (2 : F) ≠ 0 := (IsTypeIIBasicSeq.denom_ne_zero hb).2.2.1
  have h4 : (4 : F) ≠ 0 := (IsTypeIIBasicSeq.denom_ne_zero hb).2.2.2
  have hden : μstar + ((d : F) - 1) * hstar ≠ 0 := mustar_add_d_sub_one_mul_ne_zero hb
  rw [hb.interA_zero]
  field_simp
  ring

/-- Decomposition of $a_i$ ($1 \le i \le d - 1$) when $h^* \neq 0$ into parts separated under the
companion involutions of type $\mathrm{II}$. -/
theorem IsLeonardSysTypeIIBasicSeq.interA_interior_of_hstar_ne_zero
    {δ μ h δstar μstar hstar τ : F}
    (hb : IsLeonardSysTypeIIBasicSeq Φ δ μ h δstar μstar hstar τ) (hhs : hstar ≠ 0)
    {i : Fin (d + 1)} (hi1 : 1 ≤ (i : ℕ)) (hi2 : (i : ℕ) ≤ d - 1) :
    Φ.interA i =
      δ +
        h * (((d : F) - 2 * ((i : ℕ) : F)) * μstar +
          ((d : F) * ((d : F) - 1) - 2 * ((i : ℕ) : F) * ((d : F) - ((i : ℕ) : F))) * hstar) /
            (4 * hstar) -
        ((((d : F) - 2 * ((i : ℕ) : F)) * μstar +
            ((d : F) * ((d : F) + 1) - 2 * ((i : ℕ) : F) * ((d : F) - ((i : ℕ) : F))) * hstar) *
          (4 * hstar * τ + h * (μstar ^ 2 + ((d : F) - 1) ^ 2 * hstar ^ 2))) /
            (4 * hstar * (μstar + ((d : F) - 2 * ((i : ℕ) : F) - 1) * hstar) *
              (μstar + ((d : F) - 2 * ((i : ℕ) : F) + 1) * hstar)) := by
  have h4 : (4 : F) ≠ 0 := (IsTypeIIBasicSeq.denom_ne_zero hb).2.2.2
  rcases mustar_add_interior_denoms_ne_zero hb hi1 hi2 with ⟨hDm, hDp⟩
  rw [hb.interA_interior hi1 hi2]
  set D1 : F := μstar + ((d : F) - 2 * ((i : ℕ) : F) - 1) * hstar
  set D2 : F := μstar + ((d : F) - 2 * ((i : ℕ) : F) + 1) * hstar
  have hD1 : D1 ≠ 0 := hDm
  have hD2 : D2 ≠ 0 := hDp
  change δ + _ / (4 * D1 * D2) = δ + _ / (4 * hstar) - _ / (4 * hstar * D1 * D2)
  field_simp
  dsimp only [D1, D2]
  ring

/-- Decomposition of $a_d$ when $h^* \neq 0$ into parts separated under the companion involutions
of type $\mathrm{II}$. -/
theorem IsLeonardSysTypeIIBasicSeq.interA_last_of_hstar_ne_zero
    {δ μ h δstar μstar hstar τ : F}
    (hb : IsLeonardSysTypeIIBasicSeq Φ δ μ h δstar μstar hstar τ) (hhs : hstar ≠ 0) :
    Φ.interA (Fin.last d) =
      δ + (d : F) * h * (-μstar + ((d : F) - 1) * hstar) / (4 * hstar) -
        (d : F) * (4 * hstar * τ + h * (μstar ^ 2 + ((d : F) - 1) ^ 2 * hstar ^ 2)) /
          (4 * hstar * (-μstar + ((d : F) - 1) * hstar)) := by
  have h2 : (2 : F) ≠ 0 := (IsTypeIIBasicSeq.denom_ne_zero hb).2.2.1
  have h4 : (4 : F) ≠ 0 := (IsTypeIIBasicSeq.denom_ne_zero hb).2.2.2
  have hden : -μstar + ((d : F) - 1) * hstar ≠ 0 := neg_mustar_add_d_sub_one_mul_ne_zero hb
  rw [hb.interA_last]
  field_simp
  ring

/-- Uniform closed-form expression for all diagonal intersection numbers $a_i$ ($0 \le i \le d$)
of a type-$\mathrm{II}$ Leonard system when $h^* = 0$:
$a_i = \delta + h \frac{(d - 2i)^2 - d}{2} - \frac{(d - 2i) \tau}{\mu^*}$. -/
theorem IsLeonardSysTypeIIBasicSeq.interA_of_hstar_eq_zero
    {δ μ h δstar μstar τ : F}
    (hb : IsLeonardSysTypeIIBasicSeq Φ δ μ h δstar μstar 0 τ) (i : Fin (d + 1)) :
    Φ.interA i =
      δ + h * (((d : F) - 2 * ((i : ℕ) : F)) ^ 2 - (d : F)) / 2 -
        ((d : F) - 2 * ((i : ℕ) : F)) * τ / μstar := by
  have hd : 3 ≤ d := hb.three_le
  have h2 : (2 : F) ≠ 0 := (IsTypeIIBasicSeq.denom_ne_zero hb).2.2.1
  have h4 : (4 : F) ≠ 0 := (IsTypeIIBasicSeq.denom_ne_zero hb).2.2.2
  have hμs : μstar ≠ 0 := IsTypeIIBasicSeq.mustar_ne_zero hb
  by_cases hi0 : (i : ℕ) = 0
  · have hi : i = 0 := Fin.ext hi0
    subst hi
    rw [hb.interA_zero]
    simp only [Fin.val_zero, Nat.cast_zero, mul_zero, add_zero]
    field_simp
    ring
  · by_cases hid : (i : ℕ) = d
    · have hi : i = Fin.last d := Fin.ext hid
      subst hi
      rw [hb.interA_last]
      simp only [Fin.val_last, mul_zero, add_zero]
      field_simp
      ring
    · have hi1 : 1 ≤ (i : ℕ) := by omega
      have hi2 : (i : ℕ) ≤ d - 1 := by have := i.isLt; omega
      rw [hb.interA_interior hi1 hi2]
      simp only [mul_zero, add_zero]
      field_simp
      ring

end TypeIIIntersectionNumbers

section TypeIICompanions

variable {F : Type*} [Field F] {d : ℕ} {θstar : Fin (d + 1) → F}
  {A B : Matrix (Fin (d + 1)) (Fin (d + 1)) F}
  {Φ Φ' : LeonardSys F (Fin (d + 1) → F) d}

/-- For reduced type-$\mathrm{II}$ Leonard systems ($\delta = \delta' = \delta^* = 0$), the first
compatibility branch ($h' = h$, $\tau' = \tau$, $\mu'^2 = \mu^2$) forces $B = A$, so the companion
$K = A - B$ vanishes identically. -/
theorem eq_and_sub_eq_zero_of_typeII_sol1_reduced
    {μ h μ' h' μstar hstar τ τ' : F}
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ')
    (hb : IsLeonardSysTypeIIBasicSeq Φ 0 μ h 0 μstar hstar τ)
    (hb' : IsLeonardSysTypeIIBasicSeq Φ' 0 μ' h' 0 μstar hstar τ')
    (hsol : h' = h ∧ τ' = τ ∧ μ' ^ 2 = μ ^ 2) :
    IsOmegaCompatible θstar A B ∧ B = A ∧ A - B = 0 := by
  have hBA : B = A := by
    simpa using eq_add_sub_smul_one_of_typeII_sol1 hΦ hΦ' hb hb' hsol
  refine ⟨(isOmegaCompatible_iff_sol_typeII hΦ hΦ' hb hb').mpr (Or.inl hsol), hBA, ?_⟩
  rw [hBA, sub_self]

/-- For reduced type-$\mathrm{II}$ Leonard systems ($\delta = \delta' = \delta^* = 0$), the second
compatibility branch ($h' = -h$, $\tau' = -\tau$, $\mu'^2 = \mu^2$) forces $B = A^\vee$, so
$K = A - B$ is diagonal with entries $K_{i, i} = 2 a_i$ for all $0 \le i \le d$. -/
theorem eq_bondPartner_and_sub_diag_of_typeII_sol2_reduced
    {μ h μ' h' μstar hstar τ τ' : F}
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ')
    (hb : IsLeonardSysTypeIIBasicSeq Φ 0 μ h 0 μstar hstar τ)
    (hb' : IsLeonardSysTypeIIBasicSeq Φ' 0 μ' h' 0 μstar hstar τ')
    (hsol : h' = -h ∧ τ' = -τ ∧ μ' ^ 2 = μ ^ 2) :
    IsOmegaCompatible θstar A B ∧ B = bondPartner A ∧ (A - B).IsDiag ∧
      ∀ i : Fin (d + 1), (A - B) i i = 2 * Φ.interA i := by
  have hBA : B = bondPartner A := by
    simpa using eq_bondPartner_add_add_smul_one_of_typeII_sol2 hΦ hΦ' hb hb' hsol
  have hbond : IsBonded A B := hBA ▸ isBonded_bondPartner hΦ.mem_omegaSet.1.isIrredTridiagonal
  rcases (isBonded_iff_sub_isDiag_and_diag_eq_of_mem_omegaSet
    hΦ.mem_omegaSet hΦ'.mem_omegaSet).mp hbond with ⟨hdiag, hentry⟩
  refine ⟨hbond.isOmegaCompatible hΦ.mem_omegaSet hΦ'.mem_omegaSet, hBA, hdiag, fun i ↦ ?_⟩
  rw [hentry i, hΦ.diag_eq_interA i]

/-- Closed-form diagonal entries of the companion $K = A - B$ for reduced type-$\mathrm{II}$
Leonard systems in the third compatibility branch ($h^* \neq 0$, $h' = h \neq 0$). -/
theorem companion_diag_typeII_of_sol3
    {μ h μ' h' μstar hstar τ τ' : F}
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ')
    (hb : IsLeonardSysTypeIIBasicSeq Φ 0 μ h 0 μstar hstar τ)
    (hb' : IsLeonardSysTypeIIBasicSeq Φ' 0 μ' h' 0 μstar hstar τ')
    (hsol : hstar ≠ 0 ∧ h' = h ∧ h ≠ 0 ∧
      τ' = -τ - h / (2 * hstar) * (μstar ^ 2 + ((d : F) - 1) ^ 2 * hstar ^ 2) ∧
      μ' ^ 2 = μ ^ 2 + h / hstar ^ 2 *
        (4 * hstar * τ + h * (μstar ^ 2 + ((d : F) - 1) ^ 2 * hstar ^ 2))) :
    IsOmegaCompatible θstar A B ∧ IsOmegaCompanion θstar A (A - B) ∧ (A - B).IsDiag ∧
      (A - B) 0 0 =
        -((d : F) * (4 * hstar * τ + h * (μstar ^ 2 + ((d : F) - 1) ^ 2 * hstar ^ 2))) /
          (2 * hstar * (μstar + ((d : F) - 1) * hstar)) ∧
      (∀ i : Fin (d + 1), 1 ≤ (i : ℕ) → (i : ℕ) ≤ d - 1 →
        (A - B) i i =
          -((((d : F) - 2 * ((i : ℕ) : F)) * μstar +
              ((d : F) * ((d : F) + 1) - 2 * ((i : ℕ) : F) * ((d : F) - ((i : ℕ) : F))) * hstar) *
            (4 * hstar * τ + h * (μstar ^ 2 + ((d : F) - 1) ^ 2 * hstar ^ 2))) /
              (2 * hstar * (μstar + ((d : F) - 2 * ((i : ℕ) : F) - 1) * hstar) *
                (μstar + ((d : F) - 2 * ((i : ℕ) : F) + 1) * hstar))) ∧
      (A - B) (Fin.last d) (Fin.last d) =
        -((d : F) * (4 * hstar * τ + h * (μstar ^ 2 + ((d : F) - 1) ^ 2 * hstar ^ 2))) /
          (2 * hstar * (-μstar + ((d : F) - 1) * hstar)) := by
  have hcomp : IsOmegaCompatible θstar A B :=
    (isOmegaCompatible_iff_sol_typeII hΦ hΦ' hb hb').mpr (Or.inr <| Or.inr <| Or.inl hsol)
  rcases hsol with ⟨hhs, hh', _, hτ', _⟩
  have h2 : (2 : F) ≠ 0 := (IsTypeIIBasicSeq.denom_ne_zero hb).2.2.1
  have h4 : (4 : F) ≠ 0 := (IsTypeIIBasicSeq.denom_ne_zero hb).2.2.2
  refine ⟨hcomp, hcomp.isOmegaCompanion_sub, hcomp.isOmegaCompanion_sub.isDiag, ?_, ?_, ?_⟩
  · have hden : μstar + ((d : F) - 1) * hstar ≠ 0 := mustar_add_d_sub_one_mul_ne_zero hb
    rw [hΦ.sub_diag_eq_interA_sub hΦ' 0, hb.interA_zero_of_hstar_ne_zero hhs,
      hb'.interA_zero_of_hstar_ne_zero hhs, hh', hτ']
    field_simp
    ring
  · intro i hi1 hi2
    rcases mustar_add_interior_denoms_ne_zero hb hi1 hi2 with ⟨hDm, hDp⟩
    rw [hΦ.sub_diag_eq_interA_sub hΦ' i, hb.interA_interior_of_hstar_ne_zero hhs hi1 hi2,
      hb'.interA_interior_of_hstar_ne_zero hhs hi1 hi2, hh', hτ']
    field_simp
    ring
  · have hden : -μstar + ((d : F) - 1) * hstar ≠ 0 := neg_mustar_add_d_sub_one_mul_ne_zero hb
    rw [hΦ.sub_diag_eq_interA_sub hΦ' (Fin.last d), hb.interA_last_of_hstar_ne_zero hhs,
      hb'.interA_last_of_hstar_ne_zero hhs, hh', hτ']
    field_simp
    ring

/-- Closed-form diagonal entries of the companion $K = A - B$ for reduced type-$\mathrm{II}$
Leonard systems in the fourth compatibility branch ($h^* \neq 0$, $h' = -h \neq 0$). -/
theorem companion_diag_typeII_of_sol4
    {μ h μ' h' μstar hstar τ τ' : F}
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ')
    (hb : IsLeonardSysTypeIIBasicSeq Φ 0 μ h 0 μstar hstar τ)
    (hb' : IsLeonardSysTypeIIBasicSeq Φ' 0 μ' h' 0 μstar hstar τ')
    (hsol : hstar ≠ 0 ∧ h' = -h ∧ h ≠ 0 ∧
      τ' = τ + h / (2 * hstar) * (μstar ^ 2 + ((d : F) - 1) ^ 2 * hstar ^ 2) ∧
      μ' ^ 2 = μ ^ 2 + h / hstar ^ 2 *
        (4 * hstar * τ + h * (μstar ^ 2 + ((d : F) - 1) ^ 2 * hstar ^ 2))) :
    IsOmegaCompatible θstar A B ∧ IsOmegaCompanion θstar A (A - B) ∧ (A - B).IsDiag ∧
      (A - B) 0 0 = (d : F) * h * (μstar + ((d : F) - 1) * hstar) / (2 * hstar) ∧
      (∀ i : Fin (d + 1), 1 ≤ (i : ℕ) → (i : ℕ) ≤ d - 1 →
        (A - B) i i =
          h * (((d : F) - 2 * ((i : ℕ) : F)) * μstar +
            ((d : F) * ((d : F) - 1) - 2 * ((i : ℕ) : F) * ((d : F) - ((i : ℕ) : F))) * hstar) /
              (2 * hstar)) ∧
      (A - B) (Fin.last d) (Fin.last d) =
        (d : F) * h * (-μstar + ((d : F) - 1) * hstar) / (2 * hstar) := by
  have hcomp : IsOmegaCompatible θstar A B :=
    (isOmegaCompatible_iff_sol_typeII hΦ hΦ' hb hb').mpr
      (Or.inr <| Or.inr <| Or.inr <| Or.inl hsol)
  rcases hsol with ⟨hhs, hh', _, hτ', _⟩
  have h2 : (2 : F) ≠ 0 := (IsTypeIIBasicSeq.denom_ne_zero hb).2.2.1
  have h4 : (4 : F) ≠ 0 := (IsTypeIIBasicSeq.denom_ne_zero hb).2.2.2
  refine ⟨hcomp, hcomp.isOmegaCompanion_sub, hcomp.isOmegaCompanion_sub.isDiag, ?_, ?_, ?_⟩
  · have hden : μstar + ((d : F) - 1) * hstar ≠ 0 := mustar_add_d_sub_one_mul_ne_zero hb
    rw [hΦ.sub_diag_eq_interA_sub hΦ' 0, hb.interA_zero_of_hstar_ne_zero hhs,
      hb'.interA_zero_of_hstar_ne_zero hhs, hh', hτ']
    field_simp
    ring
  · intro i hi1 hi2
    rcases mustar_add_interior_denoms_ne_zero hb hi1 hi2 with ⟨hDm, hDp⟩
    rw [hΦ.sub_diag_eq_interA_sub hΦ' i, hb.interA_interior_of_hstar_ne_zero hhs hi1 hi2,
      hb'.interA_interior_of_hstar_ne_zero hhs hi1 hi2, hh', hτ']
    field_simp
    ring
  · have hden : -μstar + ((d : F) - 1) * hstar ≠ 0 := neg_mustar_add_d_sub_one_mul_ne_zero hb
    rw [hΦ.sub_diag_eq_interA_sub hΦ' (Fin.last d), hb.interA_last_of_hstar_ne_zero hhs,
      hb'.interA_last_of_hstar_ne_zero hhs, hh', hτ']
    field_simp
    ring

/-- Combined companion description for reduced type-$\mathrm{II}$ Leonard systems in the two
$h^* \neq 0$ branches. -/
theorem companion_diag_typeII_of_sol3_and_sol4
    {μ h μ' h' μstar hstar τ τ' : F}
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ')
    (hb : IsLeonardSysTypeIIBasicSeq Φ 0 μ h 0 μstar hstar τ)
    (hb' : IsLeonardSysTypeIIBasicSeq Φ' 0 μ' h' 0 μstar hstar τ') :
    ((hstar ≠ 0 ∧ h' = h ∧ h ≠ 0 ∧
        τ' = -τ - h / (2 * hstar) * (μstar ^ 2 + ((d : F) - 1) ^ 2 * hstar ^ 2) ∧
        μ' ^ 2 = μ ^ 2 + h / hstar ^ 2 *
          (4 * hstar * τ + h * (μstar ^ 2 + ((d : F) - 1) ^ 2 * hstar ^ 2))) →
      IsOmegaCompatible θstar A B ∧
        (A - B) 0 0 =
          -((d : F) * (4 * hstar * τ + h * (μstar ^ 2 + ((d : F) - 1) ^ 2 * hstar ^ 2))) /
            (2 * hstar * (μstar + ((d : F) - 1) * hstar)) ∧
        (∀ i : Fin (d + 1), 1 ≤ (i : ℕ) → (i : ℕ) ≤ d - 1 →
          (A - B) i i =
            -((((d : F) - 2 * ((i : ℕ) : F)) * μstar +
                ((d : F) * ((d : F) + 1) - 2 * ((i : ℕ) : F) * ((d : F) - ((i : ℕ) : F))) *
                  hstar) *
              (4 * hstar * τ + h * (μstar ^ 2 + ((d : F) - 1) ^ 2 * hstar ^ 2))) /
                (2 * hstar * (μstar + ((d : F) - 2 * ((i : ℕ) : F) - 1) * hstar) *
                  (μstar + ((d : F) - 2 * ((i : ℕ) : F) + 1) * hstar))) ∧
        (A - B) (Fin.last d) (Fin.last d) =
          -((d : F) * (4 * hstar * τ + h * (μstar ^ 2 + ((d : F) - 1) ^ 2 * hstar ^ 2))) /
            (2 * hstar * (-μstar + ((d : F) - 1) * hstar))) ∧
    ((hstar ≠ 0 ∧ h' = -h ∧ h ≠ 0 ∧
        τ' = τ + h / (2 * hstar) * (μstar ^ 2 + ((d : F) - 1) ^ 2 * hstar ^ 2) ∧
        μ' ^ 2 = μ ^ 2 + h / hstar ^ 2 *
          (4 * hstar * τ + h * (μstar ^ 2 + ((d : F) - 1) ^ 2 * hstar ^ 2))) →
      IsOmegaCompatible θstar A B ∧
        (A - B) 0 0 = (d : F) * h * (μstar + ((d : F) - 1) * hstar) / (2 * hstar) ∧
        (∀ i : Fin (d + 1), 1 ≤ (i : ℕ) → (i : ℕ) ≤ d - 1 →
          (A - B) i i =
            h * (((d : F) - 2 * ((i : ℕ) : F)) * μstar +
              ((d : F) * ((d : F) - 1) - 2 * ((i : ℕ) : F) * ((d : F) - ((i : ℕ) : F))) * hstar) /
                (2 * hstar)) ∧
        (A - B) (Fin.last d) (Fin.last d) =
          (d : F) * h * (-μstar + ((d : F) - 1) * hstar) / (2 * hstar)) := by
  refine ⟨fun h3 ↦ ?_, fun h4 ↦ ?_⟩
  · rcases companion_diag_typeII_of_sol3 hΦ hΦ' hb hb' h3 with ⟨hc, _, _, h0, hi, hd⟩
    exact ⟨hc, h0, hi, hd⟩
  · rcases companion_diag_typeII_of_sol4 hΦ hΦ' hb hb' h4 with ⟨hc, _, _, h0, hi, hd⟩
    exact ⟨hc, h0, hi, hd⟩

/-- Closed-form diagonal entries of the companion $K = A - B$ for reduced type-$\mathrm{II}$
Leonard systems in the fifth compatibility branch ($h^* = 0$, $h' = h = 0$,
$4 (\tau^2 - \tau'^2) = (\mu^2 - \mu'^2) \mu^{* 2}$):
$K_{i, i} = -\frac{(d - 2 i)(\tau - \tau')}{\mu^*}$ for all $0 \le i \le d$. -/
theorem companion_diag_typeII_of_sol5
    {μ h μ' h' μstar hstar τ τ' : F}
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ')
    (hb : IsLeonardSysTypeIIBasicSeq Φ 0 μ h 0 μstar hstar τ)
    (hb' : IsLeonardSysTypeIIBasicSeq Φ' 0 μ' h' 0 μstar hstar τ')
    (hsol : hstar = 0 ∧ h' = h ∧ h = 0 ∧
      4 * (τ ^ 2 - τ' ^ 2) = (μ ^ 2 - μ' ^ 2) * μstar ^ 2) :
    IsOmegaCompatible θstar A B ∧ IsOmegaCompanion θstar A (A - B) ∧ (A - B).IsDiag ∧
      ∀ i : Fin (d + 1),
        (A - B) i i = -(((d : F) - 2 * ((i : ℕ) : F)) * (τ - τ') / μstar) := by
  have hcomp : IsOmegaCompatible θstar A B :=
    (isOmegaCompatible_iff_sol_typeII hΦ hΦ' hb hb').mpr
      (Or.inr <| Or.inr <| Or.inr <| Or.inr hsol)
  rcases hsol with ⟨rfl, rfl, rfl, _⟩
  refine ⟨hcomp, hcomp.isOmegaCompanion_sub, hcomp.isOmegaCompanion_sub.isDiag, fun i ↦ ?_⟩
  rw [hΦ.sub_diag_eq_interA_sub hΦ' i, hb.interA_of_hstar_eq_zero i,
    hb'.interA_of_hstar_eq_zero i]
  ring

end TypeIICompanions

section NonVacuityWitnesses

private lemma omega_of_admissible_typeII_rat {μ h μstar hstar τ : ℚ}
    (hAdm : (typeIIParamArray (d := 3) 0 μ h 0 μstar hstar τ).IsAdmissible) :
    ∃ (A : Matrix (Fin 4) (Fin 4) ℚ) (Φ : LeonardSys ℚ (Fin 4 → ℚ) 3),
      IsOmegaLeonardSys (typeIIParamArray (d := 3) 0 μ h 0 μstar hstar τ).thetaStar A Φ ∧
        IsLeonardSysTypeIIBasicSeq Φ 0 μ h 0 μstar hstar τ := by
  obtain ⟨Ψ, hΨP⟩ := hAdm.exists_leonardSys
  obtain ⟨A, Φ, hΦ, hiso⟩ := exists_isOmegaLeonardSys_isIsomorphic Ψ
  have hθs : Ψ.thetaStar = (typeIIParamArray (d := 3) 0 μ h 0 μstar hstar τ).thetaStar := by
    rw [← Ψ.paramArray_thetaStar, hΨP]
  have hΦP : Φ.paramArray = typeIIParamArray (d := 3) 0 μ h 0 μstar hstar τ :=
    hiso.paramArray_eq.trans hΨP
  refine ⟨A, Φ, hθs ▸ hΦ, le_refl 3, by rw [ringChar.eq_zero]; decide,
    Φ.isAdmissible_paramArray, hΦP⟩

/-- Intended-domain non-vacuity witness over $\mathbb{Q}$ ($d = 3$) realizing the fifth
type-$\mathrm{II}$ compatibility branch ($h = h' = h^* = 0$, $\mu^* = 1$, $\mu = 3$, $\mu' = 5$,
$\tau = 0$, $\tau' = 2$) with reduced Leonard systems on $\mathbb{Q}^4$ whose companion
$K = A - B$ is diagonal with entries $K_{i, i} = 2 (3 - 2 i)$, non-scalar, and distinct from
$0$ and $A - A^\vee$. -/
theorem exists_nontrivial_typeII_companion :
    ∃ (θstar : Fin 4 → ℚ) (A B : Matrix (Fin 4) (Fin 4) ℚ)
        (Φ Φ' : LeonardSys ℚ (Fin 4 → ℚ) 3),
      IsOmegaLeonardSys θstar A Φ ∧ IsOmegaLeonardSys θstar B Φ' ∧
        IsLeonardSysTypeIIBasicSeq Φ 0 3 0 0 1 0 0 ∧
        IsLeonardSysTypeIIBasicSeq Φ' 0 5 0 0 1 0 2 ∧
        IsTypeIIReduced Φ ∧ IsTypeIIReduced Φ' ∧
        IsOmegaCompatible θstar A B ∧
        (∀ i : Fin 4, (A - B) i i = 2 * (3 - 2 * ((i : ℕ) : ℚ))) ∧
        A ≠ B ∧ B ≠ bondPartner A ∧
        ∀ ζ : ℚ, A - B ≠ ζ • (1 : Matrix (Fin 4) (Fin 4) ℚ) := by
  have hAdm : (typeIIParamArray (d := 3) (0 : ℚ) 3 0 0 1 0 0).IsAdmissible := by
    rw [isAdmissible_typeIIParamArray_iff (le_refl 3) (by rw [ringChar.eq_zero]; decide)]
    refine ⟨Or.inl ringChar.eq_zero, ?_, ?_, ?_, ?_⟩
    · intro i hi1 hi2; norm_num
    · intro i hi1 hi2; norm_num
    · intro i hi1 hi2; norm_num
    · intro i hi1 hi2; norm_num
  have hAdm' : (typeIIParamArray (d := 3) (0 : ℚ) 5 0 0 1 0 2).IsAdmissible := by
    rw [isAdmissible_typeIIParamArray_iff (le_refl 3) (by rw [ringChar.eq_zero]; decide)]
    refine ⟨Or.inl ringChar.eq_zero, ?_, ?_, ?_, ?_⟩
    · intro i hi1 hi2; norm_num
    · intro i hi1 hi2; norm_num
    · intro i hi1 hi2; norm_num
    · intro i hi1 hi2; norm_num
  obtain ⟨A, Φ, hΦ, hb⟩ := omega_of_admissible_typeII_rat hAdm
  obtain ⟨B, Φ', hΦ', hb'⟩ := omega_of_admissible_typeII_rat hAdm'
  have hθs_eq :
      (typeIIParamArray (d := 3) (0 : ℚ) 5 0 0 1 0 2).thetaStar =
        (typeIIParamArray (d := 3) (0 : ℚ) 3 0 0 1 0 0).thetaStar := rfl
  rw [hθs_eq] at hΦ'
  have hsol : (0 : ℚ) = 0 ∧ (0 : ℚ) = 0 ∧ (0 : ℚ) = 0 ∧
      4 * ((0 : ℚ) ^ 2 - 2 ^ 2) = (3 ^ 2 - 5 ^ 2) * 1 ^ 2 := by norm_num
  rcases companion_diag_typeII_of_sol5 hΦ hΦ' hb hb' hsol with ⟨hcomp, _, _, hdiag⟩
  have hdiag' : ∀ i : Fin 4, (A - B) i i = 2 * (3 - 2 * ((i : ℕ) : ℚ)) := fun i ↦ by
    rw [hdiag i]; norm_num; ring
  have h00 : (A - B) 0 0 = 6 := by rw [hdiag' 0]; norm_num
  have h11 : (A - B) 1 1 = 2 := by rw [hdiag' 1]; norm_num
  have hAB : A ≠ B := fun hEq ↦ by
    have : (A - B) 0 0 = 0 := by rw [hEq, sub_self]; rfl
    linarith
  have hBbond : B ≠ bondPartner A := fun hEq ↦ by
    have hA0 : A 0 0 = 0 := by
      rw [hΦ.diag_eq_interA 0, hb.interA_of_hstar_eq_zero 0]; norm_num
    have hsub : (A - B) 0 0 = 2 * A 0 0 := by
      rw [hEq]
      exact ((isBonded_iff_sub_isDiag_and_diag_eq_of_mem_omegaSet hΦ.mem_omegaSet
        (bondPartner_mem_omegaSet hΦ.mem_omegaSet)).mp
        (isBonded_bondPartner hΦ.mem_omegaSet.1.isIrredTridiagonal)).2 0
    linarith
  have hnonscalar : ∀ ζ : ℚ, A - B ≠ ζ • (1 : Matrix (Fin 4) (Fin 4) ℚ) := fun ζ hEq ↦ by
    have e0 := congr_fun (congr_fun hEq 0) 0
    have e1 := congr_fun (congr_fun hEq 1) 1
    simp [h00, h11] at e0 e1
    linarith
  exact ⟨(typeIIParamArray (d := 3) (0 : ℚ) 3 0 0 1 0 0).thetaStar, A, B, Φ, Φ',
    hΦ, hΦ', hb, hb', ⟨3, 0, 1, 0, 0, hb⟩, ⟨5, 0, 1, 0, 2, hb'⟩,
    hcomp, hdiag', hAB, hBbond, hnonscalar⟩

/-- Intended-domain non-vacuity witness over $\mathbb{Q}$ ($d = 3$) realizing the third
type-$\mathrm{II}$ compatibility branch ($h = h' = h^* = 1$, $\mu^* = 3$, $\mu = 3$, $\mu' = 5$,
$\tau = 3 / 4$, $\tau' = -29 / 4$) with a non-scalar diagonal companion $K = A - B$. -/
theorem exists_nontrivial_typeII_companion_sol3 :
    ∃ (θstar : Fin 4 → ℚ) (A B : Matrix (Fin 4) (Fin 4) ℚ)
        (Φ Φ' : LeonardSys ℚ (Fin 4 → ℚ) 3),
      IsOmegaLeonardSys θstar A Φ ∧ IsOmegaLeonardSys θstar B Φ' ∧
        IsLeonardSysTypeIIBasicSeq Φ 0 3 1 0 3 1 (3 / 4) ∧
        IsLeonardSysTypeIIBasicSeq Φ' 0 5 1 0 3 1 (-29 / 4) ∧
        IsOmegaCompatible θstar A B ∧
        (A - B) 0 0 = -24 / 5 ∧ (A - B) (Fin.last 3) (Fin.last 3) = 24 ∧
        ∀ ζ : ℚ, A - B ≠ ζ • (1 : Matrix (Fin 4) (Fin 4) ℚ) := by
  have hAdm : (typeIIParamArray (d := 3) (0 : ℚ) 3 1 0 3 1 (3 / 4)).IsAdmissible := by
    rw [isAdmissible_typeIIParamArray_iff (le_refl 3) (by rw [ringChar.eq_zero]; decide)]
    refine ⟨Or.inl ringChar.eq_zero, ?_, ?_, ?_, ?_⟩
    · intro i hi1 hi2
      have : i = -2 ∨ i = -1 ∨ i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> norm_num
    · intro i hi1 hi2
      have : i = -2 ∨ i = -1 ∨ i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> norm_num
    · intro i hi1 hi2
      have : i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases this with rfl | rfl | rfl <;> norm_num
    · intro i hi1 hi2
      have : i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases this with rfl | rfl | rfl <;> norm_num
  have hAdm' : (typeIIParamArray (d := 3) (0 : ℚ) 5 1 0 3 1 (-29 / 4)).IsAdmissible := by
    rw [isAdmissible_typeIIParamArray_iff (le_refl 3) (by rw [ringChar.eq_zero]; decide)]
    refine ⟨Or.inl ringChar.eq_zero, ?_, ?_, ?_, ?_⟩
    · intro i hi1 hi2
      have : i = -2 ∨ i = -1 ∨ i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> norm_num
    · intro i hi1 hi2
      have : i = -2 ∨ i = -1 ∨ i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> norm_num
    · intro i hi1 hi2
      have : i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases this with rfl | rfl | rfl <;> norm_num
    · intro i hi1 hi2
      have : i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases this with rfl | rfl | rfl <;> norm_num
  obtain ⟨A, Φ, hΦ, hb⟩ := omega_of_admissible_typeII_rat hAdm
  obtain ⟨B, Φ', hΦ', hb'⟩ := omega_of_admissible_typeII_rat hAdm'
  have hθs_eq :
      (typeIIParamArray (d := 3) (0 : ℚ) 5 1 0 3 1 (-29 / 4)).thetaStar =
        (typeIIParamArray (d := 3) (0 : ℚ) 3 1 0 3 1 (3 / 4)).thetaStar := rfl
  rw [hθs_eq] at hΦ'
  have hsol : (1 : ℚ) ≠ 0 ∧ (1 : ℚ) = 1 ∧ (1 : ℚ) ≠ 0 ∧
      (-29 / 4 : ℚ) = -(3 / 4) - 1 / (2 * 1) * (3 ^ 2 + ((3 : ℚ) - 1) ^ 2 * 1 ^ 2) ∧
      (5 : ℚ) ^ 2 = 3 ^ 2 + 1 / 1 ^ 2 *
        (4 * 1 * (3 / 4) + 1 * (3 ^ 2 + ((3 : ℚ) - 1) ^ 2 * 1 ^ 2)) := by norm_num
  rcases companion_diag_typeII_of_sol3 hΦ hΦ' hb hb' hsol with ⟨hcomp, _, _, h0, _, hd⟩
  have h00 : (A - B) 0 0 = -24 / 5 := by rw [h0]; norm_num
  have h33 : (A - B) (Fin.last 3) (Fin.last 3) = 24 := by rw [hd]; norm_num
  have hnonscalar : ∀ ζ : ℚ, A - B ≠ ζ • (1 : Matrix (Fin 4) (Fin 4) ℚ) := fun ζ hEq ↦ by
    have e0 := congr_fun (congr_fun hEq 0) 0
    have e3 := congr_fun (congr_fun hEq (Fin.last 3)) (Fin.last 3)
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at e0 e3
    rw [h00] at e0; rw [h33] at e3
    linarith
  exact ⟨(typeIIParamArray (d := 3) (0 : ℚ) 3 1 0 3 1 (3 / 4)).thetaStar, A, B, Φ, Φ',
    hΦ, hΦ', hb, hb', hcomp, h00, h33, hnonscalar⟩

/-- Intended-domain non-vacuity witness over $\mathbb{Q}$ ($d = 3$) realizing the fourth
type-$\mathrm{II}$ compatibility branch ($h = h^* = 1$, $h' = -1$, $\mu^* = 3$, $\mu = 3$,
$\mu' = -5$, $\tau = 3 / 4$, $\tau' = 29 / 4$) with a non-scalar diagonal companion
$K = A - B$. -/
theorem exists_nontrivial_typeII_companion_sol4 :
    ∃ (θstar : Fin 4 → ℚ) (A B : Matrix (Fin 4) (Fin 4) ℚ)
        (Φ Φ' : LeonardSys ℚ (Fin 4 → ℚ) 3),
      IsOmegaLeonardSys θstar A Φ ∧ IsOmegaLeonardSys θstar B Φ' ∧
        IsLeonardSysTypeIIBasicSeq Φ 0 3 1 0 3 1 (3 / 4) ∧
        IsLeonardSysTypeIIBasicSeq Φ' 0 (-5) (-1) 0 3 1 (29 / 4) ∧
        IsOmegaCompatible θstar A B ∧
        (A - B) 0 0 = 15 / 2 ∧ (A - B) (Fin.last 3) (Fin.last 3) = -3 / 2 ∧
        ∀ ζ : ℚ, A - B ≠ ζ • (1 : Matrix (Fin 4) (Fin 4) ℚ) := by
  obtain ⟨θstar, A, B, Φ, Φ', hΦ, hΦ', hb, hb', -, -, -, -⟩ :=
    exists_nontrivial_typeII_companion_sol3
  have hb'' : IsLeonardSysTypeIIBasicSeq (leonardSysBondPartner Φ') 0 (-5) (-1) 0 3 1 (29 / 4) := by
    have h := hb'.bondPartner
    norm_num at h
    exact h
  have hsol : (1 : ℚ) ≠ 0 ∧ (-1 : ℚ) = -(1 : ℚ) ∧ (1 : ℚ) ≠ 0 ∧
      (29 / 4 : ℚ) = (3 / 4) + 1 / (2 * 1) * (3 ^ 2 + ((3 : ℚ) - 1) ^ 2 * 1 ^ 2) ∧
      (-5 : ℚ) ^ 2 = 3 ^ 2 + 1 / 1 ^ 2 *
        (4 * 1 * (3 / 4) + 1 * (3 ^ 2 + ((3 : ℚ) - 1) ^ 2 * 1 ^ 2)) := by norm_num
  rcases companion_diag_typeII_of_sol4 hΦ hΦ'.bondPartner hb hb'' hsol with
    ⟨hcomp, _, _, h0, _, hd⟩
  have h00 : (A - bondPartner B) 0 0 = 15 / 2 := by rw [h0]; norm_num
  have h33 : (A - bondPartner B) (Fin.last 3) (Fin.last 3) = -3 / 2 := by rw [hd]; norm_num
  have hnonscalar : ∀ ζ : ℚ, A - bondPartner B ≠ ζ • (1 : Matrix (Fin 4) (Fin 4) ℚ) :=
    fun ζ hEq ↦ by
      have e0 := congr_fun (congr_fun hEq 0) 0
      have e3 := congr_fun (congr_fun hEq (Fin.last 3)) (Fin.last 3)
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at e0 e3
      rw [h00] at e0; rw [h33] at e3
      linarith
  exact ⟨θstar, A, bondPartner B, Φ, leonardSysBondPartner Φ',
    hΦ, hΦ'.bondPartner, hb, hb'', hcomp, h00, h33, hnonscalar⟩

end NonVacuityWitnesses

end Papers.arxiv_2112_13326
