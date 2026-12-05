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

public import Papers.arxiv_2112_13326.TypeIIIMinusParam

/-!
# Compatibility and Companions for Leonard Pairs of Type $\mathrm{III}^-$

Formalization of Sections 26 and 27 of Kazumasa Nomura and Paul Terwilliger, *Compatibility and
companions for Leonard pairs* (`arXiv:2112.13326v1`), under standard Lean axioms over an arbitrary
field $F$:

1. **Basic-sequence characterization of compatibility (`isOmegaCompatible_iff_typeIIIMinus`)**:
   for matrices $A, B \in \Omega(\theta^*)$ of odd diameter $d \ge 3$ with associated
   type-$\mathrm{III}^-$ Leonard systems $\Phi, \Phi'$ and basic sequences
   $(\delta, s, h, \delta^*, s^*, h^*, \tau)$ and $(\delta', s', h', \delta^*, s^*, h^*, \tau')$,
   compatibility in $\Omega(\theta^*)$ is equivalent to the three polynomial equations
   $h^2 = h'^2$, $h \tau + 2 h^* s^2 = h' \tau' + 2 h^* s'^2$, and
   $2 h^* \tau^2 + (4 s^{* 2} + (d + 1)^2 h^{* 2}) h \tau =
     2 h^* \tau'^2 + (4 s^{* 2} + (d + 1)^2 h^{* 2}) h' \tau'$.
2. **Complete solution of the compatibility equations and shift/bond characterizations
   (`typeIIIMinus_compat_eqns_iff`, `isOmegaCompatible_iff_sol_typeIIIMinus`,
   `typeIIIMinus_sol1_iff_exists_eq_add_smul_one`,
   `typeIIIMinus_sol2_iff_exists_eq_bondPartner_add_smul_one`)**: explicit four-branch resolution
   of the compatibility system when $\mathrm{char}(F) \neq 2$, $h \neq 0$, and $h^* \neq 0$,
   together with the equivalences characterizing the first two branches by $B = A + \zeta I$
   (with $\zeta = \delta' - \delta$) and $B = A^\vee + \zeta I$ (with $\zeta = \delta' + \delta$).
3. **Diagonal intersection numbers and closed-form companions for reduced type-$\mathrm{III}^-$
   systems**: explicit parity-dependent closed-form formulas for $a_0$, $a_i$
   ($1 \le i \le d - 1$, even and odd), and $a_d$ in terms of the type-$\mathrm{III}^-$ basic
   sequence, reduction of the first two solution branches to $B = A$ ($K = 0$) and $B = A^\vee$
   ($K_{i, i} = 2 a_i$), closed-form diagonal entries of the companion $K = A - B$ in the
   non-trivial third and fourth branches (`companion_diag_typeIIIMinus_of_sol3`,
   `companion_diag_typeIIIMinus_of_sol4`), and explicit diameter $d = 3$ non-vacuity witnesses
   over $\mathbb{Q}$ realizing both non-trivial companion branches.

## Main declarations

- `IsOmegaLeonardSys.exists_typeIIIMinusBasicSeq`,
  `IsLeonardSysTypeIIIMinusBasicSeq.star_eq_of_isOmegaLeonardSys`.
- `invVal_eq_iff_typeIIIMinus`, `splitSeq_endpoints_alt_sub_typeIIIMinus`,
  `splitSeq_zero_mul_sub_typeIIIMinus`, `isOmegaCompatible_iff_typeIIIMinus`.
- `typeIIIMinus_compat_eqns_iff`, `typeIIIMinus_compat_eqns_iff_of_basicSeq`,
  `isOmegaCompatible_iff_sol_typeIIIMinus`.
- `eq_add_sub_smul_one_of_typeIIIMinus_sol1`, `typeIIIMinus_sol1_iff_exists_eq_add_smul_one`,
  `eq_bondPartner_add_add_smul_one_of_typeIIIMinus_sol2`,
  `typeIIIMinus_sol2_iff_exists_eq_bondPartner_add_smul_one`.
- `IsLeonardSysTypeIIIMinusBasicSeq.sstar_sub_pred_half_mul_ne_zero`,
  `IsLeonardSysTypeIIIMinusBasicSeq.sstar_sub_succ_half_mul_ne_zero`,
  `IsLeonardSysTypeIIIMinusBasicSeq.sstar_sub_pred_half_mul_ne_zero_of_even`,
  `IsLeonardSysTypeIIIMinusBasicSeq.sstar_sub_succ_half_mul_ne_zero_of_odd`,
  `IsLeonardSysTypeIIIMinusBasicSeq.interA_zero`,
  `IsLeonardSysTypeIIIMinusBasicSeq.interA_last`,
  `IsLeonardSysTypeIIIMinusBasicSeq.interA_interior_even`,
  `IsLeonardSysTypeIIIMinusBasicSeq.interA_interior_odd`.
- `eq_and_sub_eq_zero_of_typeIIIMinus_sol1_reduced`,
  `eq_bondPartner_and_sub_diag_of_typeIIIMinus_sol2_reduced`,
  `companion_diag_typeIIIMinus_of_sol3`, `companion_diag_typeIIIMinus_of_sol4`,
  `companion_diag_typeIIIMinus_of_sol3_and_sol4`.
- `exists_nontrivial_typeIIIMinus_companion_sol3`,
  `exists_nontrivial_typeIIIMinus_companion_sol4`.

## Source correspondence

- `main.tex` (`arXiv:2112.13326v1`), Section 26
  (`\label{sec:characterizetype3-}`, lines 5398–5547):
  - Shared dual basic variables (lines 5408–5416):
    `IsOmegaLeonardSys.exists_typeIIIMinusBasicSeq`,
    `IsLeonardSysTypeIIIMinusBasicSeq.star_eq_of_isOmegaLeonardSys`.
  - `\label{thm:type3-main}` (lines 5419–5461): `invVal_eq_iff_typeIIIMinus`,
    `splitSeq_endpoints_alt_sub_typeIIIMinus`, `splitSeq_zero_mul_sub_typeIIIMinus`,
    `isOmegaCompatible_iff_typeIIIMinus`.
  - `\label{thm:type3-sol}` (lines 5466–5539): `typeIIIMinus_compat_eqns_iff`,
    `typeIIIMinus_compat_eqns_iff_of_basicSeq`, `isOmegaCompatible_iff_sol_typeIIIMinus`.
  - Shift and bond characterizations below `\label{thm:type3-sol}` (lines 5541–5545):
    `eq_add_sub_smul_one_of_typeIIIMinus_sol1`, `typeIIIMinus_sol1_iff_exists_eq_add_smul_one`,
    `eq_bondPartner_add_add_smul_one_of_typeIIIMinus_sol2`,
    `typeIIIMinus_sol2_iff_exists_eq_bondPartner_add_smul_one`.
- `main.tex` (`arXiv:2112.13326v1`), Section 27
  (`\label{sec:companiontype3-}`, lines 5559–5639):
  - Reduced shift and bond prose cases (lines 5581–5591):
    `eq_and_sub_eq_zero_of_typeIIIMinus_sol1_reduced`,
    `eq_bondPartner_and_sub_diag_of_typeIIIMinus_sol2_reduced`.
  - `\label{thm:type3-ex2}` (lines 5594–5638):
    `IsLeonardSysTypeIIIMinusBasicSeq.interA_zero`,
    `IsLeonardSysTypeIIIMinusBasicSeq.interA_last`,
    `IsLeonardSysTypeIIIMinusBasicSeq.interA_interior_even`,
    `IsLeonardSysTypeIIIMinusBasicSeq.interA_interior_odd`,
    `companion_diag_typeIIIMinus_of_sol3`, `companion_diag_typeIIIMinus_of_sol4`,
    `companion_diag_typeIIIMinus_of_sol3_and_sol4`.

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

section BasicSeqCompatibility

variable {F : Type*} [Field F] {d : ℕ} {θstar : Fin (d + 1) → F}
  {A B : Matrix (Fin (d + 1)) (Fin (d + 1)) F}
  {Φ Φ' : LeonardSys F (Fin (d + 1) → F) d}

/-- If $\Phi$ and $\Phi'$ are associated with $A, B \in \Omega(\theta^*)$ and $\Phi$ has
type-$\mathrm{III}^-$ basic sequence $(\delta, s, h, \delta^*, s^*, h^*, \tau)$, then $\Phi'$ also
has type $\mathrm{III}^-$ and admits a basic sequence
$(\delta', s', h', \delta^*, s^*, h^*, \tau')$ sharing $(\delta^*, s^*, h^*)$. -/
theorem IsOmegaLeonardSys.exists_typeIIIMinusBasicSeq
    {δ s h δstar sstar hstar τ : F}
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ')
    (hb : IsLeonardSysTypeIIIMinusBasicSeq Φ δ s h δstar sstar hstar τ) :
    HasLeonardSysType Φ' .typeIIIMinus ∧
      ∃ δ' s' h' τ' : F,
        IsLeonardSysTypeIIIMinusBasicSeq Φ' δ' s' h' δstar sstar hstar τ' := by
  obtain ⟨δ', s', h', τ', hb'⟩ :=
    hb.exists_of_thetaStar_eq (hΦ'.thetaStar_eq.trans hΦ.thetaStar_eq.symm)
  exact ⟨hb'.hasLeonardSysType, δ', s', h', τ', hb'⟩

/-- Two type-$\mathrm{III}^-$ Leonard systems associated with matrices
$A, B \in \Omega(\theta^*)$ have identical dual basic variables $(\delta^*, s^*, h^*)$. -/
theorem IsLeonardSysTypeIIIMinusBasicSeq.star_eq_of_isOmegaLeonardSys
    {δ s h δstar sstar hstar τ δ' s' h' δstar' sstar' hstar' τ' : F}
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ')
    (hb : IsLeonardSysTypeIIIMinusBasicSeq Φ δ s h δstar sstar hstar τ)
    (hb' : IsLeonardSysTypeIIIMinusBasicSeq Φ' δ' s' h' δstar' sstar' hstar' τ') :
    δstar' = δstar ∧ sstar' = sstar ∧ hstar' = hstar :=
  hb.star_eq_of_thetaStar_eq hb' (hΦ'.thetaStar_eq.trans hΦ.thetaStar_eq.symm)

/-- For type-$\mathrm{III}^-$ Leonard systems $\Phi, \Phi'$ of diameter $d \ge 3$, equality of
invariant values $\kappa = \kappa'$ is equivalent to $h^2 = h'^2$. -/
theorem invVal_eq_iff_typeIIIMinus {V V' : Type*} [AddCommGroup V] [Module F V]
    [AddCommGroup V'] [Module F V']
    {Ψ : LeonardSys F V d} {Ψ' : LeonardSys F V' d}
    {δ s h δstar sstar hstar τ δ' s' h' δstar' sstar' hstar' τ' : F}
    (hd : 3 ≤ d)
    (hb : IsLeonardSysTypeIIIMinusBasicSeq Ψ δ s h δstar sstar hstar τ)
    (hb' : IsLeonardSysTypeIIIMinusBasicSeq Ψ' δ' s' h' δstar' sstar' hstar' τ') :
    Ψ.invVal hd = Ψ'.invVal hd ↔ h ^ 2 = h' ^ 2 := by
  have h4 : (4 : F) ≠ 0 := by
    have h2 := two_ne_zero_of_ringChar_ne_two' hb.ringChar_ne_two
    simpa [show (4 : F) = 2 * 2 by norm_num] using mul_ne_zero h2 h2
  rw [hb.invVal_eq hd, hb'.invVal_eq hd]
  exact mul_right_inj' h4

/-- Alternating endpoint split-product factorization for type-$\mathrm{III}^-$ Leonard systems
sharing $(s^*, h^*)$ under $h^2 = h'^2$:
$\varphi_1 \phi_1 - \varphi'_1 \phi'_1 - \varphi_d \phi_d + \varphi'_d \phi'_d =
4 (d - 1) s^* (h \tau + 2 h^* s^2 - h' \tau' - 2 h^* s'^2)$. -/
theorem splitSeq_endpoints_alt_sub_typeIIIMinus {V V' : Type*} [AddCommGroup V] [Module F V]
    [AddCommGroup V'] [Module F V']
    {Ψ : LeonardSys F V d} {Ψ' : LeonardSys F V' d}
    {δ s h δ' s' h' δstar δstar' sstar hstar τ τ' : F}
    (hb : IsLeonardSysTypeIIIMinusBasicSeq Ψ δ s h δstar sstar hstar τ)
    (hb' : IsLeonardSysTypeIIIMinusBasicSeq Ψ' δ' s' h' δstar' sstar hstar τ')
    (hh : h ^ 2 = h' ^ 2) :
    Ψ.firstSplitSeq ⟨0, by have := hb.three_le; omega⟩ *
        Ψ.secondSplitSeq ⟨0, by have := hb.three_le; omega⟩ -
      Ψ'.firstSplitSeq ⟨0, by have := hb.three_le; omega⟩ *
        Ψ'.secondSplitSeq ⟨0, by have := hb.three_le; omega⟩ -
      Ψ.firstSplitSeq ⟨d - 1, by have := hb.three_le; omega⟩ *
        Ψ.secondSplitSeq ⟨d - 1, by have := hb.three_le; omega⟩ +
      Ψ'.firstSplitSeq ⟨d - 1, by have := hb.three_le; omega⟩ *
        Ψ'.secondSplitSeq ⟨d - 1, by have := hb.three_le; omega⟩ =
      4 * ((d : F) - 1) * sstar *
        (h * τ + 2 * hstar * s ^ 2 - h' * τ' - 2 * hstar * s' ^ 2) := by
  have hd : 3 ≤ d := hb.three_le
  have hodd : ¬ Even d := Nat.not_even_iff_odd.mpr hb.odd
  have hd1 : ((d - 1 : ℕ) + 1 : ℕ) = d := by omega
  rw [hb.firstSplitSeq_eq, hb.secondSplitSeq_eq, hb'.firstSplitSeq_eq, hb'.secondSplitSeq_eq,
    hb.firstSplitSeq_eq, hb.secondSplitSeq_eq, hb'.firstSplitSeq_eq, hb'.secondSplitSeq_eq]
  simp only [show ¬ Even ((0 : ℕ) + 1) by decide, hd1, hodd, ↓reduceIte, zero_add, Nat.cast_one]
  linear_combination 4 * ((d : F) - 1) * (d : F) * sstar * hstar * hh

/-- First-endpoint split-product factorization for type-$\mathrm{III}^-$ Leonard systems sharing
$(s^*, h^*)$ under $h^2 = h'^2$ and $h \tau + 2 h^* s^2 = h' \tau' + 2 h^* s'^2$:
$\varphi_1 \phi_1 - \varphi'_1 \phi'_1 =
\frac{2 h^* \tau^2 + (4 s^{* 2} + (d + 1)^2 h^{* 2}) h \tau - 2 h^* \tau'^2 -
(4 s^{* 2} + (d + 1)^2 h^{* 2}) h' \tau'}{2 h^*}$. -/
theorem splitSeq_zero_mul_sub_typeIIIMinus {V V' : Type*} [AddCommGroup V] [Module F V]
    [AddCommGroup V'] [Module F V']
    {Ψ : LeonardSys F V d} {Ψ' : LeonardSys F V' d}
    {δ s h δ' s' h' δstar δstar' sstar hstar τ τ' : F}
    (hb : IsLeonardSysTypeIIIMinusBasicSeq Ψ δ s h δstar sstar hstar τ)
    (hb' : IsLeonardSysTypeIIIMinusBasicSeq Ψ' δ' s' h' δstar' sstar hstar τ')
    (hh : h ^ 2 = h' ^ 2)
    (hlin : h * τ + 2 * hstar * s ^ 2 = h' * τ' + 2 * hstar * s' ^ 2) :
    Ψ.firstSplitSeq ⟨0, by have := hb.three_le; omega⟩ *
        Ψ.secondSplitSeq ⟨0, by have := hb.three_le; omega⟩ -
      Ψ'.firstSplitSeq ⟨0, by have := hb.three_le; omega⟩ *
        Ψ'.secondSplitSeq ⟨0, by have := hb.three_le; omega⟩ =
      (2 * hstar * τ ^ 2 + (4 * sstar ^ 2 + ((d : F) + 1) ^ 2 * hstar ^ 2) * h * τ -
          2 * hstar * τ' ^ 2 -
          (4 * sstar ^ 2 + ((d : F) + 1) ^ 2 * hstar ^ 2) * h' * τ') /
        (2 * hstar) := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_ringChar_ne_two' hb.ringChar_ne_two
  have hhs : hstar ≠ 0 := hb.hstar_ne_zero
  rw [hb.firstSplitSeq_eq, hb.secondSplitSeq_eq, hb'.firstSplitSeq_eq, hb'.secondSplitSeq_eq]
  simp only [show ¬ Even ((0 : ℕ) + 1) by decide, ↓reduceIte, zero_add, Nat.cast_one]
  field_simp
  linear_combination
    2 * hstar * (((d : F) * hstar + ((d : F) - 1) * sstar) ^ 2 * hh) -
      (((d : F) - 1) * hstar - 2 * sstar) ^ 2 * hlin

/-- Basic-sequence characterization of compatibility on $\Omega(\theta^*)$ for
type-$\mathrm{III}^-$ Leonard systems ($d \ge 3$): $A$ and $B$ are compatible if and only if
$h^2 = h'^2$,
$h \tau + 2 h^* s^2 = h' \tau' + 2 h^* s'^2$, and
$2 h^* \tau^2 + (4 s^{* 2} + (d + 1)^2 h^{* 2}) h \tau =
  2 h^* \tau'^2 + (4 s^{* 2} + (d + 1)^2 h^{* 2}) h' \tau'$. -/
theorem isOmegaCompatible_iff_typeIIIMinus
    {δ s h δ' s' h' δstar sstar hstar τ τ' : F}
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ')
    (hb : IsLeonardSysTypeIIIMinusBasicSeq Φ δ s h δstar sstar hstar τ)
    (hb' : IsLeonardSysTypeIIIMinusBasicSeq Φ' δ' s' h' δstar sstar hstar τ') :
    IsOmegaCompatible θstar A B ↔
      h ^ 2 = h' ^ 2 ∧
        h * τ + 2 * hstar * s ^ 2 = h' * τ' + 2 * hstar * s' ^ 2 ∧
        2 * hstar * τ ^ 2 + (4 * sstar ^ 2 + ((d : F) + 1) ^ 2 * hstar ^ 2) * h * τ =
          2 * hstar * τ' ^ 2 + (4 * sstar ^ 2 + ((d : F) + 1) ^ 2 * hstar ^ 2) * h' * τ' := by
  have hd : 3 ≤ d := hb.three_le
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_ringChar_ne_two' hb.ringChar_ne_two
  have h4 : (4 : F) ≠ 0 := by
    simpa [show (4 : F) = 2 * 2 by norm_num] using mul_ne_zero h2 h2
  have hhs : hstar ≠ 0 := hb.hstar_ne_zero
  have hss : sstar ≠ 0 := hb.sstar_ne_zero
  have hpred : (d : F) - 1 ≠ 0 := hb.pred_d_ne_zero
  have hfac1 : 4 * ((d : F) - 1) * sstar ≠ 0 := mul_ne_zero (mul_ne_zero h4 hpred) hss
  have h2hs : 2 * hstar ≠ 0 := mul_ne_zero h2 hhs
  rw [isOmegaCompatible_iff_invVal_and_endpoints_typeIIIMinus hΦ hΦ' hb.hasLeonardSysType hd,
    invVal_eq_iff_typeIIIMinus hd hb hb']
  refine and_congr_right fun hh ↦ ?_
  have halt := splitSeq_endpoints_alt_sub_typeIIIMinus hb hb' hh
  constructor
  · rintro ⟨h0, hd_eq⟩
    have h0' :
        4 * ((d : F) - 1) * sstar *
          (h * τ + 2 * hstar * s ^ 2 - h' * τ' - 2 * hstar * s' ^ 2) = 0 := by
      linear_combination -halt + h0 - hd_eq
    have hlin : h * τ + 2 * hstar * s ^ 2 = h' * τ' + 2 * hstar * s' ^ 2 :=
      sub_eq_zero.mp (by
        have hz := (mul_eq_zero.mp h0').resolve_left hfac1
        linear_combination hz)
    have hzero := splitSeq_zero_mul_sub_typeIIIMinus hb hb' hh hlin
    have h1' :
        2 * hstar * τ ^ 2 + (4 * sstar ^ 2 + ((d : F) + 1) ^ 2 * hstar ^ 2) * h * τ -
          2 * hstar * τ' ^ 2 -
          (4 * sstar ^ 2 + ((d : F) + 1) ^ 2 * hstar ^ 2) * h' * τ' = 0 := by
      have hdiv0 :
          (2 * hstar * τ ^ 2 + (4 * sstar ^ 2 + ((d : F) + 1) ^ 2 * hstar ^ 2) * h * τ -
              2 * hstar * τ' ^ 2 -
              (4 * sstar ^ 2 + ((d : F) + 1) ^ 2 * hstar ^ 2) * h' * τ') /
            (2 * hstar) = 0 := by
        linear_combination -hzero + h0
      exact (div_eq_zero_iff.mp hdiv0).resolve_right h2hs
    exact ⟨hlin, by linear_combination h1'⟩
  · rintro ⟨hlin, hquad⟩
    have hzero := splitSeq_zero_mul_sub_typeIIIMinus hb hb' hh hlin
    have h0 :
        Φ.firstSplitSeq ⟨0, by omega⟩ * Φ.secondSplitSeq ⟨0, by omega⟩ =
          Φ'.firstSplitSeq ⟨0, by omega⟩ * Φ'.secondSplitSeq ⟨0, by omega⟩ := by
      have hdiff :
          Φ.firstSplitSeq ⟨0, by omega⟩ * Φ.secondSplitSeq ⟨0, by omega⟩ -
            Φ'.firstSplitSeq ⟨0, by omega⟩ * Φ'.secondSplitSeq ⟨0, by omega⟩ = 0 := by
        rw [hzero,
          show 2 * hstar * τ ^ 2 + (4 * sstar ^ 2 + ((d : F) + 1) ^ 2 * hstar ^ 2) * h * τ -
              2 * hstar * τ' ^ 2 -
              (4 * sstar ^ 2 + ((d : F) + 1) ^ 2 * hstar ^ 2) * h' * τ' = 0 by
            linear_combination hquad,
          zero_div]
      exact sub_eq_zero.mp hdiff
    have hd_eq :
        Φ.firstSplitSeq ⟨d - 1, by omega⟩ * Φ.secondSplitSeq ⟨d - 1, by omega⟩ =
          Φ'.firstSplitSeq ⟨d - 1, by omega⟩ * Φ'.secondSplitSeq ⟨d - 1, by omega⟩ := by
      have hrhs :
          4 * ((d : F) - 1) * sstar *
            (h * τ + 2 * hstar * s ^ 2 - h' * τ' - 2 * hstar * s' ^ 2) = 0 := by
        rw [show h * τ + 2 * hstar * s ^ 2 - h' * τ' - 2 * hstar * s' ^ 2 = 0 by
          linear_combination hlin, mul_zero]
      linear_combination -halt - hrhs + h0
    exact ⟨h0, hd_eq⟩

/-- Complete four-branch solution of the type-$\mathrm{III}^-$ compatibility equations over any
field $F$ with $\mathrm{char}(F) \neq 2$, $h \neq 0$, and $h^* \neq 0$. -/
theorem typeIIIMinus_compat_eqns_iff (hc : ringChar F ≠ 2) {d : ℕ}
    {s h s' h' sstar hstar τ τ' : F} (hh : h ≠ 0) (hhs : hstar ≠ 0) :
    (h ^ 2 = h' ^ 2 ∧
      h * τ + 2 * hstar * s ^ 2 = h' * τ' + 2 * hstar * s' ^ 2 ∧
      2 * hstar * τ ^ 2 + (4 * sstar ^ 2 + ((d : F) + 1) ^ 2 * hstar ^ 2) * h * τ =
        2 * hstar * τ' ^ 2 + (4 * sstar ^ 2 + ((d : F) + 1) ^ 2 * hstar ^ 2) * h' * τ') ↔
      (h' = h ∧ τ' = τ ∧ s' ^ 2 = s ^ 2) ∨
      (h' = -h ∧ τ' = -τ ∧ s' ^ 2 = s ^ 2) ∨
      (h' = h ∧
        τ' = -τ - 2 * h * hstar * ((sstar / hstar) ^ 2 + (((d : F) + 1) / 2) ^ 2) ∧
        s' ^ 2 = s ^ 2 + h / hstar * τ +
          h ^ 2 * ((sstar / hstar) ^ 2 + (((d : F) + 1) / 2) ^ 2)) ∨
      (h' = -h ∧
        τ' = τ + 2 * h * hstar * ((sstar / hstar) ^ 2 + (((d : F) + 1) / 2) ^ 2) ∧
        s' ^ 2 = s ^ 2 + h / hstar * τ +
          h ^ 2 * ((sstar / hstar) ^ 2 + (((d : F) + 1) / 2) ^ 2)) := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_ringChar_ne_two' hc
  have h2hs : 2 * hstar ≠ 0 := mul_ne_zero h2 hhs
  let C : F := 4 * sstar ^ 2 + ((d : F) + 1) ^ 2 * hstar ^ 2
  constructor
  · rintro ⟨heq1, heq2, heq3⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq1.symm with hh' | hh'
    · by_cases hτ : τ' = τ
      · have hs' : s' ^ 2 = s ^ 2 := by
          have hmul : 2 * hstar * (s' ^ 2 - s ^ 2) = 0 := by
            rw [hh', hτ] at heq2; linear_combination -heq2
          exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left h2hs)
        exact Or.inl ⟨hh', hτ, hs'⟩
      · have hfac : (τ - τ') * (2 * hstar * (τ + τ') + h * C) = 0 := by
          dsimp only [C]; rw [hh'] at heq3; linear_combination heq3
        have hlin : 2 * hstar * (τ + τ') + h * C = 0 :=
          (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr (Ne.symm hτ))
        have hτ' :
            τ' = -τ - 2 * h * hstar * ((sstar / hstar) ^ 2 + (((d : F) + 1) / 2) ^ 2) := by
          have hsub :
              2 * hstar *
                  (τ' - (-τ - 2 * h * hstar * ((sstar / hstar) ^ 2 + (((d : F) + 1) / 2) ^ 2))) =
                0 := by
            calc
              _ = 2 * hstar * (τ + τ') + h * C := by
                dsimp only [C]; simp only [div_pow]; field_simp; ring
              _ = 0 := hlin
          exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left h2hs)
        have hs' :
            s' ^ 2 = s ^ 2 + h / hstar * τ +
              h ^ 2 * ((sstar / hstar) ^ 2 + (((d : F) + 1) / 2) ^ 2) := by
          have h2eq : 2 * hstar * (s' ^ 2 - s ^ 2) = h * (τ - τ') := by
            rw [hh'] at heq2; linear_combination -heq2
          rw [hτ'] at h2eq
          simp only [div_pow] at h2eq ⊢
          field_simp at h2eq ⊢
          linear_combination h2eq
        exact Or.inr <| Or.inr <| Or.inl ⟨hh', hτ', hs'⟩
    · by_cases hτ : τ' = -τ
      · have hs' : s' ^ 2 = s ^ 2 := by
          have hmul : 2 * hstar * (s' ^ 2 - s ^ 2) = 0 := by
            rw [hh', hτ] at heq2; linear_combination -heq2
          exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left h2hs)
        exact Or.inr <| Or.inl ⟨hh', hτ, hs'⟩
      · have hfac : (τ + τ') * (2 * hstar * (τ - τ') + h * C) = 0 := by
          dsimp only [C]; rw [hh'] at heq3; linear_combination heq3
        have hlin : 2 * hstar * (τ - τ') + h * C = 0 :=
          (mul_eq_zero.mp hfac).resolve_left (fun hsum ↦ hτ (by linear_combination hsum))
        have hτ' :
            τ' = τ + 2 * h * hstar * ((sstar / hstar) ^ 2 + (((d : F) + 1) / 2) ^ 2) := by
          have hsub :
              2 * hstar *
                  (τ' - (τ + 2 * h * hstar * ((sstar / hstar) ^ 2 + (((d : F) + 1) / 2) ^ 2))) =
                0 := by
            calc
              _ = -(2 * hstar * (τ - τ') + h * C) := by
                dsimp only [C]; simp only [div_pow]; field_simp; ring
              _ = 0 := by rw [hlin, neg_zero]
          exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left h2hs)
        have hs' :
            s' ^ 2 = s ^ 2 + h / hstar * τ +
              h ^ 2 * ((sstar / hstar) ^ 2 + (((d : F) + 1) / 2) ^ 2) := by
          have h2eq : 2 * hstar * (s' ^ 2 - s ^ 2) = h * (τ + τ') := by
            rw [hh'] at heq2; linear_combination -heq2
          rw [hτ'] at h2eq
          simp only [div_pow] at h2eq ⊢
          field_simp at h2eq ⊢
          linear_combination h2eq
        exact Or.inr <| Or.inr <| Or.inr ⟨hh', hτ', hs'⟩
  · rintro (⟨hh', hτ', hs'⟩ | ⟨hh', hτ', hs'⟩ | ⟨hh', hτ', hs'⟩ | ⟨hh', hτ', hs'⟩)
    · rw [hh', hτ', hs']; exact ⟨rfl, rfl, rfl⟩
    · rw [hh', hτ', hs']; exact ⟨by ring, by ring, by ring⟩
    · refine ⟨by rw [hh'], ?_, ?_⟩
      · rw [hh', hτ', hs']; simp only [div_pow]; field_simp; ring
      · rw [hh', hτ']; have hne : h ≠ 0 := hh; simp only [div_pow]; field_simp; ring
    · refine ⟨by rw [hh']; ring, ?_, ?_⟩
      · rw [hh', hτ', hs']; simp only [div_pow]; field_simp; ring
      · rw [hh', hτ']; have hne : h ≠ 0 := hh; simp only [div_pow]; field_simp; ring

/-- Specialization of `typeIIIMinus_compat_eqns_iff` to a type-$\mathrm{III}^-$ basic sequence,
discharging $\mathrm{char}(F) \neq 2$, $h \neq 0$, and $h^* \neq 0$ automatically. -/
theorem typeIIIMinus_compat_eqns_iff_of_basicSeq {V : Type*} [AddCommGroup V] [Module F V]
    {Ψ : LeonardSys F V d} {δ s h δstar sstar hstar τ s' h' τ' : F}
    (hb : IsLeonardSysTypeIIIMinusBasicSeq Ψ δ s h δstar sstar hstar τ) :
    (h ^ 2 = h' ^ 2 ∧
      h * τ + 2 * hstar * s ^ 2 = h' * τ' + 2 * hstar * s' ^ 2 ∧
      2 * hstar * τ ^ 2 + (4 * sstar ^ 2 + ((d : F) + 1) ^ 2 * hstar ^ 2) * h * τ =
        2 * hstar * τ' ^ 2 + (4 * sstar ^ 2 + ((d : F) + 1) ^ 2 * hstar ^ 2) * h' * τ') ↔
      (h' = h ∧ τ' = τ ∧ s' ^ 2 = s ^ 2) ∨
      (h' = -h ∧ τ' = -τ ∧ s' ^ 2 = s ^ 2) ∨
      (h' = h ∧
        τ' = -τ - 2 * h * hstar * ((sstar / hstar) ^ 2 + (((d : F) + 1) / 2) ^ 2) ∧
        s' ^ 2 = s ^ 2 + h / hstar * τ +
          h ^ 2 * ((sstar / hstar) ^ 2 + (((d : F) + 1) / 2) ^ 2)) ∨
      (h' = -h ∧
        τ' = τ + 2 * h * hstar * ((sstar / hstar) ^ 2 + (((d : F) + 1) / 2) ^ 2) ∧
        s' ^ 2 = s ^ 2 + h / hstar * τ +
          h ^ 2 * ((sstar / hstar) ^ 2 + (((d : F) + 1) / 2) ^ 2)) :=
  typeIIIMinus_compat_eqns_iff hb.ringChar_ne_two hb.h_ne_zero hb.hstar_ne_zero

/-- Four-branch characterization of compatibility on $\Omega(\theta^*)$ for type-$\mathrm{III}^-$
Leonard systems in terms of their basic sequences. -/
theorem isOmegaCompatible_iff_sol_typeIIIMinus
    {δ s h δ' s' h' δstar sstar hstar τ τ' : F}
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ')
    (hb : IsLeonardSysTypeIIIMinusBasicSeq Φ δ s h δstar sstar hstar τ)
    (hb' : IsLeonardSysTypeIIIMinusBasicSeq Φ' δ' s' h' δstar sstar hstar τ') :
    IsOmegaCompatible θstar A B ↔
      (h' = h ∧ τ' = τ ∧ s' ^ 2 = s ^ 2) ∨
      (h' = -h ∧ τ' = -τ ∧ s' ^ 2 = s ^ 2) ∨
      (h' = h ∧
        τ' = -τ - 2 * h * hstar * ((sstar / hstar) ^ 2 + (((d : F) + 1) / 2) ^ 2) ∧
        s' ^ 2 = s ^ 2 + h / hstar * τ +
          h ^ 2 * ((sstar / hstar) ^ 2 + (((d : F) + 1) / 2) ^ 2)) ∨
      (h' = -h ∧
        τ' = τ + 2 * h * hstar * ((sstar / hstar) ^ 2 + (((d : F) + 1) / 2) ^ 2) ∧
        s' ^ 2 = s ^ 2 + h / hstar * τ +
          h ^ 2 * ((sstar / hstar) ^ 2 + (((d : F) + 1) / 2) ^ 2)) :=
  (isOmegaCompatible_iff_typeIIIMinus hΦ hΦ' hb hb').trans
    (typeIIIMinus_compat_eqns_iff_of_basicSeq hb)

/-- In the first compatibility branch ($h' = h$, $\tau' = \tau$, $s'^2 = s^2$), the matrices
$A, B \in \Omega(\theta^*)$ satisfy $B = A + (\delta' - \delta) I$. -/
theorem eq_add_sub_smul_one_of_typeIIIMinus_sol1
    {δ s h δ' s' h' δstar sstar hstar τ τ' : F}
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ')
    (hb : IsLeonardSysTypeIIIMinusBasicSeq Φ δ s h δstar sstar hstar τ)
    (hb' : IsLeonardSysTypeIIIMinusBasicSeq Φ' δ' s' h' δstar sstar hstar τ')
    (hsol : h' = h ∧ τ' = τ ∧ s' ^ 2 = s ^ 2) :
    B = A + (δ' - δ) • 1 := by
  rcases hsol with ⟨hh', hτ', hssq⟩
  have hshift :
      ∀ {Ψ : LeonardSys F (Fin (d + 1) → F) d} {s₀ : F},
        IsOmegaLeonardSys θstar A Ψ →
        IsLeonardSysTypeIIIMinusBasicSeq Ψ δ s₀ h δstar sstar hstar τ →
        s' = s₀ → B = A + (δ' - δ) • 1 := by
    intro Ψ s₀ hΨ hbΨ hseq
    subst hseq
    let Ψ₁ := Ψ.affine 1 (δ' - δ) 1 0 one_ne_zero one_ne_zero
    have hΨ₁ : IsOmegaLeonardSys θstar (A + (δ' - δ) • 1) Ψ₁ := hΨ.add_smul_one (δ' - δ)
    have hbΨ₁ : IsLeonardSysTypeIIIMinusBasicSeq Ψ₁ δ' s' h' δstar sstar hstar τ' := by
      rw [hh', hτ']
      simpa [Ψ₁] using hbΨ.affine (ξ := 1) (ξstar := 1) (δ' - δ) 0 one_ne_zero one_ne_zero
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
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hssq with hseq | hseq
  · exact hshift hΦ hb hseq
  · exact hshift hΦ.ddown hb.ddown hseq

/-- The first compatibility branch ($h' = h$, $\tau' = \tau$, $s'^2 = s^2$) holds if and only
if there exists $\zeta \in F$ such that $B = A + \zeta I$. -/
theorem typeIIIMinus_sol1_iff_exists_eq_add_smul_one
    {δ s h δ' s' h' δstar sstar hstar τ τ' : F}
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ')
    (hb : IsLeonardSysTypeIIIMinusBasicSeq Φ δ s h δstar sstar hstar τ)
    (hb' : IsLeonardSysTypeIIIMinusBasicSeq Φ' δ' s' h' δstar sstar hstar τ') :
    (h' = h ∧ τ' = τ ∧ s' ^ 2 = s ^ 2) ↔ ∃ ζ : F, B = A + ζ • 1 := by
  constructor
  · intro hsol
    exact ⟨δ' - δ, eq_add_sub_smul_one_of_typeIIIMinus_sol1 hΦ hΦ' hb hb' hsol⟩
  · rintro ⟨ζ, rfl⟩
    let Ψ := Φ.affine 1 ζ 1 0 one_ne_zero one_ne_zero
    have hΨ : IsOmegaLeonardSys θstar (A + ζ • 1) Ψ := hΦ.add_smul_one ζ
    have hbΨ : IsLeonardSysTypeIIIMinusBasicSeq Ψ (δ + ζ) s h δstar sstar hstar τ := by
      simpa [Ψ] using hb.affine (ξ := 1) (ξstar := 1) ζ 0 one_ne_zero one_ne_zero
    rcases hΨ.eq_or_eq_ddown hΦ' with rfl | rfl
    · rcases hb'.eq hbΨ with ⟨-, rfl, rfl, -, -, -, rfl⟩
      exact ⟨rfl, rfl, rfl⟩
    · rcases hb'.eq hbΨ.ddown with ⟨-, rfl, rfl, -, -, -, rfl⟩
      exact ⟨rfl, rfl, by ring⟩

/-- In the second compatibility branch ($h' = -h$, $\tau' = -\tau$, $s'^2 = s^2$), the
matrices $A, B \in \Omega(\theta^*)$ satisfy $B = A^\vee + (\delta' + \delta) I$. -/
theorem eq_bondPartner_add_add_smul_one_of_typeIIIMinus_sol2
    {δ s h δ' s' h' δstar sstar hstar τ τ' : F}
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ')
    (hb : IsLeonardSysTypeIIIMinusBasicSeq Φ δ s h δstar sstar hstar τ)
    (hb' : IsLeonardSysTypeIIIMinusBasicSeq Φ' δ' s' h' δstar sstar hstar τ')
    (hsol : h' = -h ∧ τ' = -τ ∧ s' ^ 2 = s ^ 2) :
    B = bondPartner A + (δ' + δ) • 1 := by
  have h1 := eq_add_sub_smul_one_of_typeIIIMinus_sol1 hΦ.bondPartner hΦ' hb.bondPartner hb'
    ⟨hsol.1, hsol.2.1, by rw [hsol.2.2]; ring⟩
  simpa [sub_neg_eq_add] using h1

/-- The second compatibility branch ($h' = -h$, $\tau' = -\tau$, $s'^2 = s^2$) holds if and
only if there exists $\zeta \in F$ such that $B = A^\vee + \zeta I$. -/
theorem typeIIIMinus_sol2_iff_exists_eq_bondPartner_add_smul_one
    {δ s h δ' s' h' δstar sstar hstar τ τ' : F}
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ')
    (hb : IsLeonardSysTypeIIIMinusBasicSeq Φ δ s h δstar sstar hstar τ)
    (hb' : IsLeonardSysTypeIIIMinusBasicSeq Φ' δ' s' h' δstar sstar hstar τ') :
    (h' = -h ∧ τ' = -τ ∧ s' ^ 2 = s ^ 2) ↔ ∃ ζ : F, B = bondPartner A + ζ • 1 := by
  simpa [neg_sq] using
    typeIIIMinus_sol1_iff_exists_eq_add_smul_one hΦ.bondPartner hΦ' hb.bondPartner hb'

end BasicSeqCompatibility

section TypeIIIMinusIntersectionNumbers

variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V] {d : ℕ}
  {Φ : LeonardSys F V d}

/-- Nonvanishing of $s^* - \bigl(\frac{d - 1}{2} - i\bigr) h^*$ for all $0 \le i \le d - 1$ in a
type-$\mathrm{III}^-$ Leonard system (covering every even $0 \le i \le d$ and every odd
$1 \le i \le d - 1$). -/
theorem IsLeonardSysTypeIIIMinusBasicSeq.sstar_sub_pred_half_mul_ne_zero
    {δ s h δstar sstar hstar τ : F}
    (hb : IsLeonardSysTypeIIIMinusBasicSeq Φ δ s h δstar sstar hstar τ)
    {i : Fin (d + 1)} (hi : (i : ℕ) ≤ d - 1) :
    sstar - (((d : F) - 1) / 2 - (i : F)) * hstar ≠ 0 := by
  have hd : 3 ≤ d := hb.three_le
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_ringChar_ne_two' hb.ringChar_ne_two
  rcases hb.odd with ⟨m, hm⟩
  let j : ℤ := (d : ℤ) - 1 - 2 * ((i : ℕ) : ℤ)
  have hj_ev : Even j := ⟨(m : ℤ) - ((i : ℕ) : ℤ), by dsimp only [j]; omega⟩
  have hne := IsTypeIIIMinusBasicSeq.two_mul_sstar_ne hb (i := j) hj_ev (by omega) (by omega)
  have hj_cast : (j : F) = (d : F) - 1 - 2 * (i : F) := by
    dsimp only [j]; push_cast; ring
  rw [hj_cast] at hne
  intro h0
  apply hne
  field_simp at h0 ⊢
  linear_combination h0

/-- Nonvanishing of $s^* - \bigl(\frac{d + 1}{2} - i\bigr) h^*$ for all $1 \le i \le d$ in a
type-$\mathrm{III}^-$ Leonard system (covering every odd $1 \le i \le d$ and every even
$1 \le i \le d - 1$). -/
theorem IsLeonardSysTypeIIIMinusBasicSeq.sstar_sub_succ_half_mul_ne_zero
    {δ s h δstar sstar hstar τ : F}
    (hb : IsLeonardSysTypeIIIMinusBasicSeq Φ δ s h δstar sstar hstar τ)
    {i : Fin (d + 1)} (hi : 1 ≤ (i : ℕ)) :
    sstar - (((d : F) + 1) / 2 - (i : F)) * hstar ≠ 0 := by
  have hd : 3 ≤ d := hb.three_le
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_ringChar_ne_two' hb.ringChar_ne_two
  rcases hb.odd with ⟨m, hm⟩
  let j : ℤ := (d : ℤ) + 1 - 2 * ((i : ℕ) : ℤ)
  have hj_ev : Even j := ⟨(m : ℤ) + 1 - ((i : ℕ) : ℤ), by dsimp only [j]; omega⟩
  have hle : (i : ℕ) ≤ d := Nat.le_of_lt_succ i.isLt
  have hne := IsTypeIIIMinusBasicSeq.two_mul_sstar_ne hb (i := j) hj_ev (by omega) (by omega)
  have hj_cast : (j : F) = (d : F) + 1 - 2 * (i : F) := by
    dsimp only [j]; push_cast; ring
  rw [hj_cast] at hne
  intro h0
  apply hne
  field_simp at h0 ⊢
  linear_combination h0

/-- Nonvanishing of $s^* - \bigl(\frac{d - 1}{2} - i\bigr) h^*$ for every even index
$0 \le i \le d$ in a type-$\mathrm{III}^-$ Leonard system. -/
theorem IsLeonardSysTypeIIIMinusBasicSeq.sstar_sub_pred_half_mul_ne_zero_of_even
    {δ s h δstar sstar hstar τ : F}
    (hb : IsLeonardSysTypeIIIMinusBasicSeq Φ δ s h δstar sstar hstar τ)
    {i : Fin (d + 1)} (hi_ev : Even (i : ℕ)) :
    sstar - (((d : F) - 1) / 2 - (i : F)) * hstar ≠ 0 := by
  have hid : (i : ℕ) ≤ d - 1 := by
    have hlt : (i : ℕ) < d + 1 := i.isLt
    have hne : (i : ℕ) ≠ d := fun h ↦ Nat.not_even_iff_odd.mpr hb.odd (h ▸ hi_ev)
    omega
  exact hb.sstar_sub_pred_half_mul_ne_zero hid

/-- Nonvanishing of $s^* - \bigl(\frac{d + 1}{2} - i\bigr) h^*$ for every odd index
$1 \le i \le d$ in a type-$\mathrm{III}^-$ Leonard system. -/
theorem IsLeonardSysTypeIIIMinusBasicSeq.sstar_sub_succ_half_mul_ne_zero_of_odd
    {δ s h δstar sstar hstar τ : F}
    (hb : IsLeonardSysTypeIIIMinusBasicSeq Φ δ s h δstar sstar hstar τ)
    {i : Fin (d + 1)} (hi_odd : Odd (i : ℕ)) :
    sstar - (((d : F) + 1) / 2 - (i : F)) * hstar ≠ 0 := by
  have hi1 : 1 ≤ (i : ℕ) := by
    rcases hi_odd with ⟨t, ht⟩; omega
  exact hb.sstar_sub_succ_half_mul_ne_zero hi1

/-- Closed-form expression for the initial diagonal intersection number $a_0$ of a
type-$\mathrm{III}^-$ Leonard system in terms of its basic sequence (independent of $s$ and
$\delta^*$). -/
theorem IsLeonardSysTypeIIIMinusBasicSeq.interA_zero {δ s h δstar sstar hstar τ : F}
    (hb : IsLeonardSysTypeIIIMinusBasicSeq Φ δ s h δstar sstar hstar τ) :
    Φ.interA 0 =
      δ +
        (τ + h * hstar * ((sstar / hstar) ^ 2 + (((d : F) + 1) / 2) ^ 2)) /
          (2 * (sstar - (((d : F) - 1) / 2) * hstar)) -
        h * (sstar / hstar + ((d : F) + 1) / 2) / 2 := by
  have hd : 3 ≤ d := hb.three_le
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_ringChar_ne_two' hb.ringChar_ne_two
  have hhs : hstar ≠ 0 := hb.hstar_ne_zero
  have hden : sstar - (((d : F) - 1) / 2) * hstar ≠ 0 := by
    simpa using hb.sstar_sub_pred_half_mul_ne_zero (i := 0) (by simp)
  rw [Φ.interA_zero_eq_theta_add (by omega), hb.theta_eq, hb.firstSplitSeq_eq,
    hb.thetaStar_eq, hb.thetaStar_eq]
  simp only [Fin.val_zero, Nat.cast_zero, Nat.cast_one, zero_add,
    show Even (0 : ℕ) by decide, show ¬ Even (1 : ℕ) by decide, ↓reduceIte]
  set D : F := sstar - (((d : F) - 1) / 2) * hstar
  have hD : D ≠ 0 := hden
  have hsub :
      (δstar + sstar + hstar * (0 - (d : F) / 2)) -
        (δstar - sstar - hstar * (1 - (d : F) / 2)) = 2 * D := by
    dsimp only [D]; field_simp; ring
  rw [hsub]
  change _ = δ + _ / (2 * D) - _
  simp only [div_pow]
  field_simp
  dsimp only [D]
  field_simp
  ring

/-- Closed-form expression for the final diagonal intersection number $a_d$ of a
type-$\mathrm{III}^-$ Leonard system in terms of its basic sequence (independent of $s$ and
$\delta^*$). -/
theorem IsLeonardSysTypeIIIMinusBasicSeq.interA_last {δ s h δstar sstar hstar τ : F}
    (hb : IsLeonardSysTypeIIIMinusBasicSeq Φ δ s h δstar sstar hstar τ) :
    Φ.interA (Fin.last d) =
      δ -
        (τ + h * hstar * ((sstar / hstar) ^ 2 + (((d : F) + 1) / 2) ^ 2)) /
          (2 * (sstar + (((d : F) - 1) / 2) * hstar)) +
        h * (sstar / hstar - ((d : F) + 1) / 2) / 2 := by
  have hd : 3 ≤ d := hb.three_le
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_ringChar_ne_two' hb.ringChar_ne_two
  have hhs : hstar ≠ 0 := hb.hstar_ne_zero
  have hodd : ¬ Even d := Nat.not_even_iff_odd.mpr hb.odd
  have hd1_nat : (d - 1) + 1 = d := by omega
  have hd1_even : Even (d - 1) := by
    rcases hb.odd with ⟨m, rfl⟩; exact ⟨m, by omega⟩
  have hd1_cast : ((d - 1 : ℕ) : F) = (d : F) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  have hden : sstar + (((d : F) - 1) / 2) * hstar ≠ 0 := by
    have h0 := hb.sstar_sub_succ_half_mul_ne_zero (i := Fin.last d) (by simp; omega)
    simpa [show (((d : F) + 1) / 2 - (d : F)) = -(((d : F) - 1) / 2) by
      field_simp; ring] using h0
  change Φ.interA ⟨d, Nat.lt_succ_self d⟩ = _
  rw [Φ.interA_last_eq_theta_add (by omega), hb.theta_eq, hb.firstSplitSeq_eq,
    hb.thetaStar_eq, hb.thetaStar_eq]
  simp only [hd1_nat, hodd, hd1_even, hd1_cast, ↓reduceIte]
  set D : F := sstar + (((d : F) - 1) / 2) * hstar
  have hD : D ≠ 0 := hden
  have hsub :
      (δstar - sstar - hstar * ((d : F) - (d : F) / 2)) -
        (δstar + sstar + hstar * ((d : F) - 1 - (d : F) / 2)) = -(2 * D) := by
    dsimp only [D]; field_simp; ring
  rw [hsub]
  change _ = δ - _ / (2 * D) + _
  simp only [div_pow]
  field_simp
  dsimp only [D]
  field_simp
  ring

/-- Closed-form expression for an even-indexed interior diagonal intersection number $a_i$
($1 \le i \le d - 1$, $i$ even) of a type-$\mathrm{III}^-$ Leonard system in terms of its basic
sequence (independent of $s$ and $\delta^*$). -/
theorem IsLeonardSysTypeIIIMinusBasicSeq.interA_interior_even
    {δ s h δstar sstar hstar τ : F}
    (hb : IsLeonardSysTypeIIIMinusBasicSeq Φ δ s h δstar sstar hstar τ)
    {i : Fin (d + 1)} (hi1 : 1 ≤ (i : ℕ)) (hi2 : (i : ℕ) ≤ d - 1) (hi_ev : Even (i : ℕ)) :
    Φ.interA i =
      δ +
        (τ + h * hstar * ((sstar / hstar) ^ 2 + (((d : F) + 1) / 2) ^ 2)) /
          (2 * (sstar - (((d : F) - 1) / 2 - (i : F)) * hstar)) -
        h * hstar * ((sstar / hstar) ^ 2 - (((d : F) + 1) / 2) ^ 2) /
          (2 * (sstar - (((d : F) + 1) / 2 - (i : F)) * hstar)) := by
  have hd : 3 ≤ d := hb.three_le
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_ringChar_ne_two' hb.ringChar_ne_two
  have hhs : hstar ≠ 0 := hb.hstar_ne_zero
  have hD1 : sstar - (((d : F) - 1) / 2 - (i : F)) * hstar ≠ 0 :=
    hb.sstar_sub_pred_half_mul_ne_zero hi2
  have hD2 : sstar - (((d : F) + 1) / 2 - (i : F)) * hstar ≠ 0 :=
    hb.sstar_sub_succ_half_mul_ne_zero hi1
  have him1_odd : ¬ Even ((i : ℕ) - 1) := by
    rw [Nat.even_sub hi1]; simp [hi_ev, show ¬ Even 1 by decide]
  have hip1_odd : ¬ Even ((i : ℕ) + 1) := by
    rw [Nat.even_add_one]; exact not_not.mpr hi_ev
  have him1_add : ((i : ℕ) - 1) + 1 = (i : ℕ) := by omega
  have him1_cast : (((i : ℕ) - 1 : ℕ) : F) = (i : F) - 1 := by
    rw [Nat.cast_sub hi1, Nat.cast_one]
  rw [Φ.interA_eq_theta_add (by omega) (by omega), hb.theta_eq, hb.firstSplitSeq_eq,
    hb.firstSplitSeq_eq, hb.thetaStar_eq, hb.thetaStar_eq, hb.thetaStar_eq]
  simp only [hi_ev, him1_odd, hip1_odd, him1_add, him1_cast, Nat.cast_add, Nat.cast_one,
    ↓reduceIte]
  set D1 : F := sstar - (((d : F) - 1) / 2 - (i : F)) * hstar
  set D2 : F := sstar - (((d : F) + 1) / 2 - (i : F)) * hstar
  have hsub1 :
      (δstar + sstar + hstar * ((i : F) - (d : F) / 2)) -
        (δstar - sstar - hstar * ((i : F) - 1 - (d : F) / 2)) = 2 * D2 := by
    dsimp only [D2]; field_simp; ring
  have hsub2 :
      (δstar + sstar + hstar * ((i : F) - (d : F) / 2)) -
        (δstar - sstar - hstar * ((i : F) + 1 - (d : F) / 2)) = 2 * D1 := by
    dsimp only [D1]; field_simp; ring
  rw [hsub1, hsub2]
  change _ = δ + _ / (2 * D1) - _ / (2 * D2)
  simp only [div_pow]
  field_simp
  dsimp only [D1, D2]
  field_simp
  ring

/-- Closed-form expression for an odd-indexed interior diagonal intersection number $a_i$
($1 \le i \le d - 1$, $i$ odd) of a type-$\mathrm{III}^-$ Leonard system in terms of its basic
sequence (independent of $s$ and $\delta^*$). -/
theorem IsLeonardSysTypeIIIMinusBasicSeq.interA_interior_odd
    {δ s h δstar sstar hstar τ : F}
    (hb : IsLeonardSysTypeIIIMinusBasicSeq Φ δ s h δstar sstar hstar τ)
    {i : Fin (d + 1)} (hi1 : 1 ≤ (i : ℕ)) (hi2 : (i : ℕ) ≤ d - 1) (hi_odd : Odd (i : ℕ)) :
    Φ.interA i =
      δ -
        (τ + h * hstar * ((sstar / hstar) ^ 2 + (((d : F) + 1) / 2) ^ 2)) /
          (2 * (sstar - (((d : F) + 1) / 2 - (i : F)) * hstar)) +
        h * hstar * ((sstar / hstar) ^ 2 - (((d : F) + 1) / 2) ^ 2) /
          (2 * (sstar - (((d : F) - 1) / 2 - (i : F)) * hstar)) := by
  have hd : 3 ≤ d := hb.three_le
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_ringChar_ne_two' hb.ringChar_ne_two
  have hhs : hstar ≠ 0 := hb.hstar_ne_zero
  have hD1 : sstar - (((d : F) - 1) / 2 - (i : F)) * hstar ≠ 0 :=
    hb.sstar_sub_pred_half_mul_ne_zero hi2
  have hD2 : sstar - (((d : F) + 1) / 2 - (i : F)) * hstar ≠ 0 :=
    hb.sstar_sub_succ_half_mul_ne_zero hi1
  have hi_ne_ev : ¬ Even (i : ℕ) := Nat.not_even_iff_odd.mpr hi_odd
  have him1_ev : Even ((i : ℕ) - 1) := by
    rw [Nat.even_sub hi1]; simp [hi_ne_ev, show ¬ Even 1 by decide]
  have hip1_ev : Even ((i : ℕ) + 1) := by
    rw [Nat.even_add_one]; exact hi_ne_ev
  have him1_add : ((i : ℕ) - 1) + 1 = (i : ℕ) := by omega
  have him1_cast : (((i : ℕ) - 1 : ℕ) : F) = (i : F) - 1 := by
    rw [Nat.cast_sub hi1, Nat.cast_one]
  rw [Φ.interA_eq_theta_add (by omega) (by omega), hb.theta_eq, hb.firstSplitSeq_eq,
    hb.firstSplitSeq_eq, hb.thetaStar_eq, hb.thetaStar_eq, hb.thetaStar_eq]
  simp only [hi_ne_ev, him1_ev, hip1_ev, him1_add, him1_cast, Nat.cast_add, Nat.cast_one,
    ↓reduceIte]
  set D1 : F := sstar - (((d : F) - 1) / 2 - (i : F)) * hstar
  set D2 : F := sstar - (((d : F) + 1) / 2 - (i : F)) * hstar
  have hsub1 :
      (δstar - sstar - hstar * ((i : F) - (d : F) / 2)) -
        (δstar + sstar + hstar * ((i : F) - 1 - (d : F) / 2)) = -(2 * D2) := by
    dsimp only [D2]; field_simp; ring
  have hsub2 :
      (δstar - sstar - hstar * ((i : F) - (d : F) / 2)) -
        (δstar + sstar + hstar * ((i : F) + 1 - (d : F) / 2)) = -(2 * D1) := by
    dsimp only [D1]; field_simp; ring
  rw [hsub1, hsub2]
  change _ = δ - _ / (2 * D2) + _ / (2 * D1)
  simp only [div_pow]
  field_simp
  dsimp only [D1, D2]
  field_simp
  ring

end TypeIIIMinusIntersectionNumbers

section TypeIIIMinusCompanions

variable {F : Type*} [Field F] {d : ℕ} {θstar : Fin (d + 1) → F}
  {A B : Matrix (Fin (d + 1)) (Fin (d + 1)) F}
  {Φ Φ' : LeonardSys F (Fin (d + 1) → F) d}

/-- For reduced type-$\mathrm{III}^-$ Leonard systems ($\delta = \delta' = \delta^* = 0$), the
first compatibility branch ($h' = h$, $\tau' = \tau$, $s'^2 = s^2$) forces $B = A$, so the
companion $K = A - B$ vanishes identically. -/
theorem eq_and_sub_eq_zero_of_typeIIIMinus_sol1_reduced
    {s h s' h' sstar hstar τ τ' : F}
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ')
    (hb : IsLeonardSysTypeIIIMinusBasicSeq Φ 0 s h 0 sstar hstar τ)
    (hb' : IsLeonardSysTypeIIIMinusBasicSeq Φ' 0 s' h' 0 sstar hstar τ')
    (hsol : h' = h ∧ τ' = τ ∧ s' ^ 2 = s ^ 2) :
    IsOmegaCompatible θstar A B ∧ B = A ∧ A - B = 0 := by
  have hBA : B = A := by
    simpa using eq_add_sub_smul_one_of_typeIIIMinus_sol1 hΦ hΦ' hb hb' hsol
  refine ⟨(isOmegaCompatible_iff_sol_typeIIIMinus hΦ hΦ' hb hb').mpr (Or.inl hsol), hBA, ?_⟩
  rw [hBA, sub_self]

/-- For reduced type-$\mathrm{III}^-$ Leonard systems ($\delta = \delta' = \delta^* = 0$), the
second compatibility branch ($h' = -h$, $\tau' = -\tau$, $s'^2 = s^2$) forces $B = A^\vee$, so
$K = A - B$ is diagonal with entries $K_{i, i} = 2 a_i$ for all $0 \le i \le d$. -/
theorem eq_bondPartner_and_sub_diag_of_typeIIIMinus_sol2_reduced
    {s h s' h' sstar hstar τ τ' : F}
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ')
    (hb : IsLeonardSysTypeIIIMinusBasicSeq Φ 0 s h 0 sstar hstar τ)
    (hb' : IsLeonardSysTypeIIIMinusBasicSeq Φ' 0 s' h' 0 sstar hstar τ')
    (hsol : h' = -h ∧ τ' = -τ ∧ s' ^ 2 = s ^ 2) :
    IsOmegaCompatible θstar A B ∧ B = bondPartner A ∧ (A - B).IsDiag ∧
      ∀ i : Fin (d + 1), (A - B) i i = 2 * Φ.interA i := by
  have hBA : B = bondPartner A := by
    simpa using eq_bondPartner_add_add_smul_one_of_typeIIIMinus_sol2 hΦ hΦ' hb hb' hsol
  have hbond : IsBonded A B := hBA ▸ isBonded_bondPartner hΦ.mem_omegaSet.1.isIrredTridiagonal
  rcases (isBonded_iff_sub_isDiag_and_diag_eq_of_mem_omegaSet
    hΦ.mem_omegaSet hΦ'.mem_omegaSet).mp hbond with ⟨hdiag, hentry⟩
  refine ⟨hbond.isOmegaCompatible hΦ.mem_omegaSet hΦ'.mem_omegaSet, hBA, hdiag, fun i ↦ ?_⟩
  rw [hentry i, hΦ.diag_eq_interA i]

/-- Closed-form diagonal entries of the companion $K = A - B$ for reduced type-$\mathrm{III}^-$
Leonard systems in the third compatibility branch. -/
theorem companion_diag_typeIIIMinus_of_sol3
    {s h s' h' sstar hstar τ τ' : F}
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ')
    (hb : IsLeonardSysTypeIIIMinusBasicSeq Φ 0 s h 0 sstar hstar τ)
    (hb' : IsLeonardSysTypeIIIMinusBasicSeq Φ' 0 s' h' 0 sstar hstar τ')
    (hsol : h' = h ∧
      τ' = -τ - 2 * h * hstar * ((sstar / hstar) ^ 2 + (((d : F) + 1) / 2) ^ 2) ∧
      s' ^ 2 = s ^ 2 + h / hstar * τ +
        h ^ 2 * ((sstar / hstar) ^ 2 + (((d : F) + 1) / 2) ^ 2)) :
    IsOmegaCompatible θstar A B ∧ IsOmegaCompanion θstar A (A - B) ∧ (A - B).IsDiag ∧
      ∀ i : Fin (d + 1), (A - B) i i =
        if Even (i : ℕ) then
          (τ + h * hstar * ((sstar / hstar) ^ 2 + (((d : F) + 1) / 2) ^ 2)) /
            (sstar - (((d : F) - 1) / 2 - (i : F)) * hstar)
        else
          -(τ + h * hstar * ((sstar / hstar) ^ 2 + (((d : F) + 1) / 2) ^ 2)) /
            (sstar - (((d : F) + 1) / 2 - (i : F)) * hstar) := by
  have hcomp : IsOmegaCompatible θstar A B :=
    (isOmegaCompatible_iff_sol_typeIIIMinus hΦ hΦ' hb hb').mpr (Or.inr <| Or.inr <| Or.inl hsol)
  rcases hsol with ⟨hh', hτ', _⟩
  have hd : 3 ≤ d := hb.three_le
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_ringChar_ne_two' hb.ringChar_ne_two
  have hhs : hstar ≠ 0 := hb.hstar_ne_zero
  refine ⟨hcomp, hcomp.isOmegaCompanion_sub, hcomp.isOmegaCompanion_sub.isDiag, fun i ↦ ?_⟩
  by_cases hi0 : (i : ℕ) = 0
  · have hi : i = 0 := Fin.ext hi0
    subst hi
    have hD : sstar - (((d : F) - 1) / 2) * hstar ≠ 0 := by
      simpa using hb.sstar_sub_pred_half_mul_ne_zero (i := 0) (by simp)
    simp only [Fin.val_zero, Nat.cast_zero, show Even (0 : ℕ) by decide, ↓reduceIte, sub_zero]
    rw [hΦ.sub_diag_eq_interA_sub hΦ' 0, hb.interA_zero, hb'.interA_zero, hh', hτ']
    set D : F := sstar - (((d : F) - 1) / 2) * hstar
    change _ + _ / (2 * D) - _ - (_ + _ / (2 * D) - _) = _ / D
    simp only [div_pow]
    field_simp
    ring
  · by_cases hid : (i : ℕ) = d
    · have hi : i = Fin.last d := Fin.ext hid
      subst hi
      have hodd : ¬ Even d := Nat.not_even_iff_odd.mpr hb.odd
      have hD : sstar + (((d : F) - 1) / 2) * hstar ≠ 0 := by
        have h0 := hb.sstar_sub_succ_half_mul_ne_zero (i := Fin.last d) (by simp; omega)
        simpa [show (((d : F) + 1) / 2 - (d : F)) = -(((d : F) - 1) / 2) by
          field_simp; ring] using h0
      simp only [Fin.val_last, hodd, ↓reduceIte,
        show (((d : F) + 1) / 2 - (d : F)) = -(((d : F) - 1) / 2) by field_simp; ring,
        neg_mul, sub_neg_eq_add]
      rw [hΦ.sub_diag_eq_interA_sub hΦ' (Fin.last d), hb.interA_last, hb'.interA_last, hh', hτ']
      set D : F := sstar + (((d : F) - 1) / 2) * hstar
      change _ - _ / (2 * D) + _ - (_ - _ / (2 * D) + _) = -_ / D
      simp only [div_pow]
      field_simp
      ring
    · have hi1 : 1 ≤ (i : ℕ) := by omega
      have hi2 : (i : ℕ) ≤ d - 1 := by have := i.isLt; omega
      have hD1 : sstar - (((d : F) - 1) / 2 - (i : F)) * hstar ≠ 0 :=
        hb.sstar_sub_pred_half_mul_ne_zero hi2
      have hD2 : sstar - (((d : F) + 1) / 2 - (i : F)) * hstar ≠ 0 :=
        hb.sstar_sub_succ_half_mul_ne_zero hi1
      by_cases hi_ev : Even (i : ℕ)
      · simp only [hi_ev, ↓reduceIte]
        rw [hΦ.sub_diag_eq_interA_sub hΦ' i, hb.interA_interior_even hi1 hi2 hi_ev,
          hb'.interA_interior_even hi1 hi2 hi_ev, hh', hτ']
        set D1 : F := sstar - (((d : F) - 1) / 2 - (i : F)) * hstar
        set D2 : F := sstar - (((d : F) + 1) / 2 - (i : F)) * hstar
        change _ + _ / (2 * D1) - _ / (2 * D2) - (_ + _ / (2 * D1) - _ / (2 * D2)) = _ / D1
        simp only [div_pow]
        field_simp
        ring
      · have hi_odd : Odd (i : ℕ) := Nat.not_even_iff_odd.mp hi_ev
        simp only [hi_ev, ↓reduceIte]
        rw [hΦ.sub_diag_eq_interA_sub hΦ' i, hb.interA_interior_odd hi1 hi2 hi_odd,
          hb'.interA_interior_odd hi1 hi2 hi_odd, hh', hτ']
        set D1 : F := sstar - (((d : F) - 1) / 2 - (i : F)) * hstar
        set D2 : F := sstar - (((d : F) + 1) / 2 - (i : F)) * hstar
        change _ - _ / (2 * D2) + _ / (2 * D1) - (_ - _ / (2 * D2) + _ / (2 * D1)) = -_ / D2
        simp only [div_pow]
        field_simp
        ring

/-- Closed-form diagonal entries of the companion $K = A - B$ for reduced type-$\mathrm{III}^-$
Leonard systems in the fourth compatibility branch. -/
theorem companion_diag_typeIIIMinus_of_sol4
    {s h s' h' sstar hstar τ τ' : F}
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ')
    (hb : IsLeonardSysTypeIIIMinusBasicSeq Φ 0 s h 0 sstar hstar τ)
    (hb' : IsLeonardSysTypeIIIMinusBasicSeq Φ' 0 s' h' 0 sstar hstar τ')
    (hsol : h' = -h ∧
      τ' = τ + 2 * h * hstar * ((sstar / hstar) ^ 2 + (((d : F) + 1) / 2) ^ 2) ∧
      s' ^ 2 = s ^ 2 + h / hstar * τ +
        h ^ 2 * ((sstar / hstar) ^ 2 + (((d : F) + 1) / 2) ^ 2)) :
    IsOmegaCompatible θstar A B ∧ IsOmegaCompanion θstar A (A - B) ∧ (A - B).IsDiag ∧
      (A - B) 0 0 = -h * (sstar / hstar + ((d : F) + 1) / 2) ∧
      (∀ i : Fin (d + 1), 1 ≤ (i : ℕ) → (i : ℕ) ≤ d - 1 →
        (A - B) i i =
          if Even (i : ℕ) then
            -(h * hstar * ((sstar / hstar) ^ 2 - (((d : F) + 1) / 2) ^ 2)) /
              (sstar - (((d : F) + 1) / 2 - (i : F)) * hstar)
          else
            h * hstar * ((sstar / hstar) ^ 2 - (((d : F) + 1) / 2) ^ 2) /
              (sstar - (((d : F) - 1) / 2 - (i : F)) * hstar)) ∧
      (A - B) (Fin.last d) (Fin.last d) = h * (sstar / hstar - ((d : F) + 1) / 2) := by
  have hcomp : IsOmegaCompatible θstar A B :=
    (isOmegaCompatible_iff_sol_typeIIIMinus hΦ hΦ' hb hb').mpr (Or.inr <| Or.inr <| Or.inr hsol)
  rcases hsol with ⟨hh', hτ', _⟩
  have hd : 3 ≤ d := hb.three_le
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_ringChar_ne_two' hb.ringChar_ne_two
  have hhs : hstar ≠ 0 := hb.hstar_ne_zero
  refine ⟨hcomp, hcomp.isOmegaCompanion_sub, hcomp.isOmegaCompanion_sub.isDiag, ?_, ?_, ?_⟩
  · have hD : sstar - (((d : F) - 1) / 2) * hstar ≠ 0 := by
      simpa using hb.sstar_sub_pred_half_mul_ne_zero (i := 0) (by simp)
    rw [hΦ.sub_diag_eq_interA_sub hΦ' 0, hb.interA_zero, hb'.interA_zero, hh', hτ']
    set D : F := sstar - (((d : F) - 1) / 2) * hstar
    change _ + _ / (2 * D) - _ - (_ + _ / (2 * D) - _) = _
    simp only [div_pow]
    field_simp
    ring
  · intro i hi1 hi2
    have hD1 : sstar - (((d : F) - 1) / 2 - (i : F)) * hstar ≠ 0 :=
      hb.sstar_sub_pred_half_mul_ne_zero hi2
    have hD2 : sstar - (((d : F) + 1) / 2 - (i : F)) * hstar ≠ 0 :=
      hb.sstar_sub_succ_half_mul_ne_zero hi1
    by_cases hi_ev : Even (i : ℕ)
    · simp only [hi_ev, ↓reduceIte]
      rw [hΦ.sub_diag_eq_interA_sub hΦ' i, hb.interA_interior_even hi1 hi2 hi_ev,
        hb'.interA_interior_even hi1 hi2 hi_ev, hh', hτ']
      set D1 : F := sstar - (((d : F) - 1) / 2 - (i : F)) * hstar
      set D2 : F := sstar - (((d : F) + 1) / 2 - (i : F)) * hstar
      change _ + _ / (2 * D1) - _ / (2 * D2) - (_ + _ / (2 * D1) - _ / (2 * D2)) = _ / D2
      simp only [div_pow]
      field_simp
      ring
    · have hi_odd : Odd (i : ℕ) := Nat.not_even_iff_odd.mp hi_ev
      simp only [hi_ev, ↓reduceIte]
      rw [hΦ.sub_diag_eq_interA_sub hΦ' i, hb.interA_interior_odd hi1 hi2 hi_odd,
        hb'.interA_interior_odd hi1 hi2 hi_odd, hh', hτ']
      set D1 : F := sstar - (((d : F) - 1) / 2 - (i : F)) * hstar
      set D2 : F := sstar - (((d : F) + 1) / 2 - (i : F)) * hstar
      change _ - _ / (2 * D2) + _ / (2 * D1) - (_ - _ / (2 * D2) + _ / (2 * D1)) = _ / D1
      simp only [div_pow]
      field_simp
      ring
  · have hD : sstar + (((d : F) - 1) / 2) * hstar ≠ 0 := by
      have h0 := hb.sstar_sub_succ_half_mul_ne_zero (i := Fin.last d) (by simp; omega)
      simpa [show (((d : F) + 1) / 2 - (d : F)) = -(((d : F) - 1) / 2) by
        field_simp; ring] using h0
    rw [hΦ.sub_diag_eq_interA_sub hΦ' (Fin.last d), hb.interA_last, hb'.interA_last, hh', hτ']
    set D : F := sstar + (((d : F) - 1) / 2) * hstar
    change _ - _ / (2 * D) + _ - (_ - _ / (2 * D) + _) = _
    simp only [div_pow]
    field_simp
    ring

/-- Combined companion description for reduced type-$\mathrm{III}^-$ Leonard systems in the third
and fourth compatibility branches. -/
theorem companion_diag_typeIIIMinus_of_sol3_and_sol4
    {s h s' h' sstar hstar τ τ' : F}
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ')
    (hb : IsLeonardSysTypeIIIMinusBasicSeq Φ 0 s h 0 sstar hstar τ)
    (hb' : IsLeonardSysTypeIIIMinusBasicSeq Φ' 0 s' h' 0 sstar hstar τ') :
    ((h' = h ∧
        τ' = -τ - 2 * h * hstar * ((sstar / hstar) ^ 2 + (((d : F) + 1) / 2) ^ 2) ∧
        s' ^ 2 = s ^ 2 + h / hstar * τ +
          h ^ 2 * ((sstar / hstar) ^ 2 + (((d : F) + 1) / 2) ^ 2)) →
      IsOmegaCompatible θstar A B ∧
        ∀ i : Fin (d + 1), (A - B) i i =
          if Even (i : ℕ) then
            (τ + h * hstar * ((sstar / hstar) ^ 2 + (((d : F) + 1) / 2) ^ 2)) /
              (sstar - (((d : F) - 1) / 2 - (i : F)) * hstar)
          else
            -(τ + h * hstar * ((sstar / hstar) ^ 2 + (((d : F) + 1) / 2) ^ 2)) /
              (sstar - (((d : F) + 1) / 2 - (i : F)) * hstar)) ∧
    ((h' = -h ∧
        τ' = τ + 2 * h * hstar * ((sstar / hstar) ^ 2 + (((d : F) + 1) / 2) ^ 2) ∧
        s' ^ 2 = s ^ 2 + h / hstar * τ +
          h ^ 2 * ((sstar / hstar) ^ 2 + (((d : F) + 1) / 2) ^ 2)) →
      IsOmegaCompatible θstar A B ∧
        (A - B) 0 0 = -h * (sstar / hstar + ((d : F) + 1) / 2) ∧
        (∀ i : Fin (d + 1), 1 ≤ (i : ℕ) → (i : ℕ) ≤ d - 1 →
          (A - B) i i =
            if Even (i : ℕ) then
              -(h * hstar * ((sstar / hstar) ^ 2 - (((d : F) + 1) / 2) ^ 2)) /
                (sstar - (((d : F) + 1) / 2 - (i : F)) * hstar)
            else
              h * hstar * ((sstar / hstar) ^ 2 - (((d : F) + 1) / 2) ^ 2) /
                (sstar - (((d : F) - 1) / 2 - (i : F)) * hstar)) ∧
        (A - B) (Fin.last d) (Fin.last d) = h * (sstar / hstar - ((d : F) + 1) / 2)) := by
  refine ⟨fun h3 ↦ ?_, fun h4 ↦ ?_⟩
  · rcases companion_diag_typeIIIMinus_of_sol3 hΦ hΦ' hb hb' h3 with ⟨hc, _, _, hdiag⟩
    exact ⟨hc, hdiag⟩
  · rcases companion_diag_typeIIIMinus_of_sol4 hΦ hΦ' hb hb' h4 with ⟨hc, _, _, h0, hi, hd⟩
    exact ⟨hc, h0, hi, hd⟩

end TypeIIIMinusCompanions

section NonVacuityWitnesses

private lemma omega_of_admissible_typeIIIMinus_rat {s h sstar hstar τ : ℚ}
    (hAdm : (typeIIIMinusParamArray (d := 3) 0 s h 0 sstar hstar τ).IsAdmissible) :
    ∃ (A : Matrix (Fin 4) (Fin 4) ℚ) (Φ : LeonardSys ℚ (Fin 4 → ℚ) 3),
      IsOmegaLeonardSys (typeIIIMinusParamArray (d := 3) 0 s h 0 sstar hstar τ).thetaStar A Φ ∧
        IsLeonardSysTypeIIIMinusBasicSeq Φ 0 s h 0 sstar hstar τ := by
  obtain ⟨Ψ, hΨP⟩ := hAdm.exists_leonardSys
  obtain ⟨A, Φ, hΦ, hiso⟩ := exists_isOmegaLeonardSys_isIsomorphic Ψ
  have hθs : Ψ.thetaStar =
      (typeIIIMinusParamArray (d := 3) 0 s h 0 sstar hstar τ).thetaStar := by
    rw [← Ψ.paramArray_thetaStar, hΨP]
  have hΦP : Φ.paramArray = typeIIIMinusParamArray (d := 3) 0 s h 0 sstar hstar τ :=
    hiso.paramArray_eq.trans hΨP
  have hc : ringChar ℚ ≠ 2 := by rw [ringChar.eq_zero]; decide
  have hT : HasParamArrayType Φ.paramArray .typeIIIMinus := by
    rw [hΦP]
    exact (isAdmissible_and_hasParamArrayType_typeIIIMinus (le_refl 3) ⟨1, rfl⟩ hc
      hAdm.1 hAdm.2.1).2.1
  exact ⟨A, Φ, hθs ▸ hΦ, Φ.isAdmissible_paramArray, hT, hΦP⟩

/-- Intended-domain non-vacuity witness over $\mathbb{Q}$ ($d = 3$) realizing the third
type-$\mathrm{III}^-$ compatibility branch ($h = h' = h^* = 1$, $s^* = 3$, $s = 6$, $s' = 7$,
$\tau = 0$, $\tau' = -26$) with reduced Leonard systems on $\mathbb{Q}^4$ whose companion
$K = A - B$ is diagonal, non-scalar, and distinct from $0$ and $A - A^\vee$. -/
theorem exists_nontrivial_typeIIIMinus_companion_sol3 :
    ∃ (θstar : Fin 4 → ℚ) (A B : Matrix (Fin 4) (Fin 4) ℚ)
        (Φ Φ' : LeonardSys ℚ (Fin 4 → ℚ) 3),
      IsOmegaLeonardSys θstar A Φ ∧ IsOmegaLeonardSys θstar B Φ' ∧
        IsLeonardSysTypeIIIMinusBasicSeq Φ 0 6 1 0 3 1 0 ∧
        IsLeonardSysTypeIIIMinusBasicSeq Φ' 0 7 1 0 3 1 (-26) ∧
        IsTypeIIIMinusReduced Φ ∧ IsTypeIIIMinusReduced Φ' ∧
        IsOmegaCompatible θstar A B ∧
        (A - B) 0 0 = 13 / 2 ∧ (A - B) 1 1 = -13 / 2 ∧
        A ≠ B ∧ B ≠ bondPartner A ∧
        ∀ ζ : ℚ, A - B ≠ ζ • (1 : Matrix (Fin 4) (Fin 4) ℚ) := by
  have hc : ringChar ℚ ≠ 2 := by rw [ringChar.eq_zero]; decide
  have hodd : Odd 3 := ⟨1, rfl⟩
  have hAdm : (typeIIIMinusParamArray (d := 3) (0 : ℚ) 6 1 0 3 1 0).IsAdmissible := by
    rw [isAdmissible_typeIIIMinusParamArray_iff (le_refl 3) hodd hc]
    refine ⟨Or.inl ringChar.eq_zero, ⟨one_ne_zero, one_ne_zero⟩, ?_, ?_, ?_, ?_⟩
    · intro i ⟨r, hr⟩ hlo hhi
      rcases (show i = -2 ∨ i = 0 ∨ i = 2 by omega) with rfl | rfl | rfl <;> norm_num
    · intro i ⟨r, hr⟩ hlo hhi
      rcases (show i = -2 ∨ i = 0 ∨ i = 2 by omega) with rfl | rfl | rfl <;> norm_num
    · intro i ⟨r, hr⟩ hi1 hi3
      rcases (show i = 1 ∨ i = 3 by omega) with rfl | rfl <;> norm_num
    · intro i ⟨r, hr⟩ hi1 hi3
      rcases (show i = 1 ∨ i = 3 by omega) with rfl | rfl <;> norm_num
  have hAdm' : (typeIIIMinusParamArray (d := 3) (0 : ℚ) 7 1 0 3 1 (-26)).IsAdmissible := by
    rw [isAdmissible_typeIIIMinusParamArray_iff (le_refl 3) hodd hc]
    refine ⟨Or.inl ringChar.eq_zero, ⟨one_ne_zero, one_ne_zero⟩, ?_, ?_, ?_, ?_⟩
    · intro i ⟨r, hr⟩ hlo hhi
      rcases (show i = -2 ∨ i = 0 ∨ i = 2 by omega) with rfl | rfl | rfl <;> norm_num
    · intro i ⟨r, hr⟩ hlo hhi
      rcases (show i = -2 ∨ i = 0 ∨ i = 2 by omega) with rfl | rfl | rfl <;> norm_num
    · intro i ⟨r, hr⟩ hi1 hi3
      rcases (show i = 1 ∨ i = 3 by omega) with rfl | rfl <;> norm_num
    · intro i ⟨r, hr⟩ hi1 hi3
      rcases (show i = 1 ∨ i = 3 by omega) with rfl | rfl <;> norm_num
  obtain ⟨A, Φ, hΦ, hb⟩ := omega_of_admissible_typeIIIMinus_rat hAdm
  obtain ⟨B, Φ', hΦ', hb'⟩ := omega_of_admissible_typeIIIMinus_rat hAdm'
  have hθs_eq :
      (typeIIIMinusParamArray (d := 3) (0 : ℚ) 7 1 0 3 1 (-26)).thetaStar =
        (typeIIIMinusParamArray (d := 3) (0 : ℚ) 6 1 0 3 1 0).thetaStar := rfl
  rw [hθs_eq] at hΦ'
  have hsol :
      (1 : ℚ) = 1 ∧
      (-26 : ℚ) = -0 - 2 * 1 * 1 * ((3 / 1) ^ 2 + (((3 : ℚ) + 1) / 2) ^ 2) ∧
      (7 : ℚ) ^ 2 = 6 ^ 2 + 1 / 1 * 0 +
        1 ^ 2 * ((3 / 1) ^ 2 + (((3 : ℚ) + 1) / 2) ^ 2) := by norm_num
  rcases companion_diag_typeIIIMinus_of_sol3 hΦ hΦ' hb hb' hsol with ⟨hcomp, _, _, hdiag⟩
  have h00 : (A - B) 0 0 = 13 / 2 := by
    have h0 := hdiag 0
    simp only [Fin.val_zero, show Even (0 : ℕ) by decide, ↓reduceIte] at h0
    rw [h0]; norm_num
  have h11 : (A - B) 1 1 = -13 / 2 := by
    have h1 := hdiag 1
    simp only [Fin.val_one, show ¬ Even (1 : ℕ) by decide, ↓reduceIte] at h1
    rw [h1]; norm_num
  have hAB : A ≠ B := fun hEq ↦ by
    have : (A - B) 0 0 = 0 := by rw [hEq, sub_self]; rfl
    linarith
  have hBbond : B ≠ bondPartner A := fun hEq ↦ by
    have hA0 : A 0 0 = 3 / 4 := by
      rw [hΦ.diag_eq_interA 0, hb.interA_zero]; norm_num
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
  exact ⟨(typeIIIMinusParamArray (d := 3) (0 : ℚ) 6 1 0 3 1 0).thetaStar, A, B, Φ, Φ',
    hΦ, hΦ', hb, hb', ⟨6, 1, 3, 1, 0, hb⟩, ⟨7, 1, 3, 1, -26, hb'⟩,
    hcomp, h00, h11, hAB, hBbond, hnonscalar⟩

/-- Intended-domain non-vacuity witness over $\mathbb{Q}$ ($d = 3$) realizing the fourth
type-$\mathrm{III}^-$ compatibility branch ($h = h^* = 1$, $h' = -1$, $s^* = 3$, $s = 6$,
$s' = -7$, $\tau = 0$, $\tau' = 26$) with reduced Leonard systems on $\mathbb{Q}^4$ whose
companion $K = A - B$ is diagonal, non-scalar, and distinct from $0$ and $A - A^\vee$. -/
theorem exists_nontrivial_typeIIIMinus_companion_sol4 :
    ∃ (θstar : Fin 4 → ℚ) (A B : Matrix (Fin 4) (Fin 4) ℚ)
        (Φ Φ' : LeonardSys ℚ (Fin 4 → ℚ) 3),
      IsOmegaLeonardSys θstar A Φ ∧ IsOmegaLeonardSys θstar B Φ' ∧
        IsLeonardSysTypeIIIMinusBasicSeq Φ 0 6 1 0 3 1 0 ∧
        IsLeonardSysTypeIIIMinusBasicSeq Φ' 0 (-7) (-1) 0 3 1 26 ∧
        IsTypeIIIMinusReduced Φ ∧ IsTypeIIIMinusReduced Φ' ∧
        IsOmegaCompatible θstar A B ∧
        (A - B) 0 0 = -5 ∧ (A - B) (Fin.last 3) (Fin.last 3) = 1 ∧
        A ≠ B ∧ B ≠ bondPartner A ∧
        ∀ ζ : ℚ, A - B ≠ ζ • (1 : Matrix (Fin 4) (Fin 4) ℚ) := by
  obtain ⟨θstar, A, B, Φ, Φ', hΦ, hΦ', hb, hb', hred, -, -, -, -, -, -, -⟩ :=
    exists_nontrivial_typeIIIMinus_companion_sol3
  have hb'' :
      IsLeonardSysTypeIIIMinusBasicSeq (leonardSysBondPartner Φ') 0 (-7) (-1) 0 3 1 26 := by
    have h := hb'.bondPartner
    norm_num at h
    exact h
  have hsol :
      (-1 : ℚ) = -(1 : ℚ) ∧
      (26 : ℚ) = 0 + 2 * 1 * 1 * ((3 / 1) ^ 2 + (((3 : ℚ) + 1) / 2) ^ 2) ∧
      (-7 : ℚ) ^ 2 = 6 ^ 2 + 1 / 1 * 0 +
        1 ^ 2 * ((3 / 1) ^ 2 + (((3 : ℚ) + 1) / 2) ^ 2) := by norm_num
  rcases companion_diag_typeIIIMinus_of_sol4 hΦ hΦ'.bondPartner hb hb'' hsol with
    ⟨hcomp, _, _, h0, _, hd⟩
  have h00 : (A - bondPartner B) 0 0 = -5 := by rw [h0]; norm_num
  have h33 : (A - bondPartner B) (Fin.last 3) (Fin.last 3) = 1 := by rw [hd]; norm_num
  have hAB : A ≠ bondPartner B := fun hEq ↦ by
    have : (A - bondPartner B) 0 0 = 0 := by rw [hEq, sub_self]; rfl
    linarith
  have hBbond : bondPartner B ≠ bondPartner A := fun hEq ↦ by
    have hA0 : A 0 0 = 3 / 4 := by
      rw [hΦ.diag_eq_interA 0, hb.interA_zero]; norm_num
    have hsub : (A - bondPartner B) 0 0 = 2 * A 0 0 := by
      rw [hEq]
      exact ((isBonded_iff_sub_isDiag_and_diag_eq_of_mem_omegaSet hΦ.mem_omegaSet
        (bondPartner_mem_omegaSet hΦ.mem_omegaSet)).mp
        (isBonded_bondPartner hΦ.mem_omegaSet.1.isIrredTridiagonal)).2 0
    linarith
  have hnonscalar : ∀ ζ : ℚ, A - bondPartner B ≠ ζ • (1 : Matrix (Fin 4) (Fin 4) ℚ) :=
    fun ζ hEq ↦ by
      have e0 := congr_fun (congr_fun hEq 0) 0
      have e3 := congr_fun (congr_fun hEq (Fin.last 3)) (Fin.last 3)
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at e0 e3
      rw [h00] at e0; rw [h33] at e3
      linarith
  exact ⟨θstar, A, bondPartner B, Φ, leonardSysBondPartner Φ',
    hΦ, hΦ'.bondPartner, hb, hb'', hred, ⟨-7, -1, 3, 1, 26, hb''⟩,
    hcomp, h00, h33, hAB, hBbond, hnonscalar⟩

end NonVacuityWitnesses

end Papers.arxiv_2112_13326
