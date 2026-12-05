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

public import Papers.arxiv_2112_13326.TypeIIIPlusParam

/-!
# Compatibility and Companions for Leonard Pairs of Type $\mathrm{III}^+$

Formalization of Sections 23 and 24 of Kazumasa Nomura and Paul Terwilliger, *Compatibility and
companions for Leonard pairs* (`arXiv:2112.13326v1`), under standard Lean axioms over an arbitrary
field $F$:

1. **Basic-sequence characterization of compatibility (`isOmegaCompatible_iff_typeIIIPlus`)**: for
   matrices $A, B \in \Omega(\theta^*)$ of even diameter $d \ge 3$ with associated
   type-$\mathrm{III}^+$ Leonard systems $\Phi, \Phi'$ and basic sequences
   $(\delta, s, h, \delta^*, s^*, h^*, \tau)$ and $(\delta', s', h', \delta^*, s^*, h^*, \tau')$,
   compatibility in $\Omega(\theta^*)$ is equivalent to the three equations
   $h^2 = h'^2$, $(\tau + s h^*)^2 = (\tau' + s' h^*)^2$, and
   $(\tau - s h^*)^2 = (\tau' - s' h^*)^2$.
2. **Complete solution of the compatibility equations and shift/bond characterizations
   (`typeIIIPlus_compat_eqns_iff`, `isOmegaCompatible_iff_sol_typeIIIPlus`,
   `typeIIIPlus_sol1_iff_exists_eq_add_smul_one`,
   `typeIIIPlus_sol2_iff_exists_eq_bondPartner_add_smul_one`)**: explicit four-branch resolution
   of the compatibility equations when $\mathrm{char}(F) \neq 2$ and $h^* \neq 0$, together with
   the equivalences characterizing the first two branches by $B = A + \zeta I$ (with
   $\zeta = \delta' - \delta$) and $B = A^\vee + \zeta I$ (with $\zeta = \delta' + \delta$).
3. **Diagonal intersection numbers and closed-form companions for reduced type-$\mathrm{III}^+$
   systems**: explicit rational formulas for $a_0$, $a_d$, and $a_i$ ($0 \le i \le d$, split by
   parity of $i$) in terms of the type-$\mathrm{III}^+$ basic sequence (showing exact cancellation
   of $h$ and $\delta^*$), reduction of the first two solution branches to $B = A$ ($K = 0$) and
   $B = A^\vee$ ($K_{i, i} = 2 a_i$), closed-form diagonal entries of the companion $K = A - B$ in
   the third and fourth branches (`companion_diag_typeIIIPlus_of_sol3`,
   `companion_diag_typeIIIPlus_of_sol4`), and explicit diameter $d = 4$ non-vacuity witnesses over
   $\mathbb{Q}$ realizing both non-trivial companion branches.

## Main declarations

- `IsOmegaLeonardSys.exists_typeIIIPlusBasicSeq`,
  `IsLeonardSysTypeIIIPlusBasicSeq.star_eq_of_isOmegaLeonardSys`.
- `invVal_eq_iff_typeIIIPlus`, `splitSeq_zero_mul_sub_typeIIIPlus`,
  `splitSeq_last_mul_sub_typeIIIPlus`, `isOmegaCompatible_iff_typeIIIPlus`.
- `typeIIIPlus_compat_eqns_iff`, `typeIIIPlus_compat_eqns_iff_of_basicSeq`,
  `isOmegaCompatible_iff_sol_typeIIIPlus`.
- `eq_add_sub_smul_one_of_typeIIIPlus_sol1`, `typeIIIPlus_sol1_iff_exists_eq_add_smul_one`,
  `eq_bondPartner_add_add_smul_one_of_typeIIIPlus_sol2`,
  `typeIIIPlus_sol2_iff_exists_eq_bondPartner_add_smul_one`.
- `IsLeonardSysTypeIIIPlusBasicSeq.interA_zero`, `IsLeonardSysTypeIIIPlusBasicSeq.interA_last`,
  `IsLeonardSysTypeIIIPlusBasicSeq.interA_interior_even`,
  `IsLeonardSysTypeIIIPlusBasicSeq.interA_even`, `IsLeonardSysTypeIIIPlusBasicSeq.interA_odd`.
- `eq_and_sub_eq_zero_of_typeIIIPlus_sol1_reduced`,
  `eq_bondPartner_and_sub_diag_of_typeIIIPlus_sol2_reduced`,
  `companion_diag_typeIIIPlus_of_sol3`, `companion_diag_typeIIIPlus_of_sol4`,
  `companion_diag_typeIIIPlus_of_sol3_and_sol4`.
- `exists_nontrivial_typeIIIPlus_companion_sol3`,
  `exists_nontrivial_typeIIIPlus_companion_sol4`.

## Source correspondence

- `main.tex` (`arXiv:2112.13326v1`), Section 23
  (`\label{sec:characterizetype3+}`, lines 4928–5032):
  - Shared dual basic variables (lines 4935–4943):
    `IsOmegaLeonardSys.exists_typeIIIPlusBasicSeq`,
    `IsLeonardSysTypeIIIPlusBasicSeq.star_eq_of_isOmegaLeonardSys`.
  - `\label{thm:type3+main}` (lines 4948–4985): `invVal_eq_iff_typeIIIPlus`,
    `splitSeq_zero_mul_sub_typeIIIPlus`, `splitSeq_last_mul_sub_typeIIIPlus`,
    `isOmegaCompatible_iff_typeIIIPlus`.
  - `\label{thm:type3+sol}` (lines 4990–5023): `typeIIIPlus_compat_eqns_iff`,
    `typeIIIPlus_compat_eqns_iff_of_basicSeq`, `isOmegaCompatible_iff_sol_typeIIIPlus`.
  - Shift and bond characterizations below `\label{thm:type3+sol}` (lines 5026–5030):
    `eq_add_sub_smul_one_of_typeIIIPlus_sol1`, `typeIIIPlus_sol1_iff_exists_eq_add_smul_one`,
    `eq_bondPartner_add_add_smul_one_of_typeIIIPlus_sol2`,
    `typeIIIPlus_sol2_iff_exists_eq_bondPartner_add_smul_one`.
- `main.tex` (`arXiv:2112.13326v1`), Section 24
  (`\label{sec:companiontype3+}`, lines 5040–5120):
  - Reduced shift and bond prose cases (lines 5062–5072):
    `eq_and_sub_eq_zero_of_typeIIIPlus_sol1_reduced`,
    `eq_bondPartner_and_sub_diag_of_typeIIIPlus_sol2_reduced`.
  - `\label{thm:type3+ex2}` (lines 5076–5120):
    `IsLeonardSysTypeIIIPlusBasicSeq.interA_zero`, `IsLeonardSysTypeIIIPlusBasicSeq.interA_last`,
    `IsLeonardSysTypeIIIPlusBasicSeq.interA_interior_even`,
    `IsLeonardSysTypeIIIPlusBasicSeq.interA_even`, `IsLeonardSysTypeIIIPlusBasicSeq.interA_odd`,
    `companion_diag_typeIIIPlus_of_sol3`, `companion_diag_typeIIIPlus_of_sol4`,
    `companion_diag_typeIIIPlus_of_sol3_and_sol4`.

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

private lemma two_mul_sstar_sub_ne_zero {F : Type*} [Field F] {V : Type*}
    [AddCommGroup V] [Module F V] {d : ℕ} {Φ : LeonardSys F V d}
    {δ s h δstar sstar hstar τ : F}
    (hb : IsLeonardSysTypeIIIPlusBasicSeq Φ δ s h δstar sstar hstar τ)
    {m : ℤ} (hm_odd : Odd m) (hm_lo : 1 - (d : ℤ) ≤ m) (hm_hi : m ≤ (d : ℤ) - 1) :
    2 * sstar - (m : F) * hstar ≠ 0 := by
  have hne := (hb.two_mul_s_ne hm_odd hm_lo hm_hi).2
  exact fun h0 ↦ hne (sub_eq_zero.mp h0)

private lemma two_mul_sstar_sub_add_one_ne_zero {F : Type*} [Field F] {V : Type*}
    [AddCommGroup V] [Module F V] {d : ℕ} {Φ : LeonardSys F V d}
    {δ s h δstar sstar hstar τ : F}
    (hb : IsLeonardSysTypeIIIPlusBasicSeq Φ δ s h δstar sstar hstar τ)
    {i : Fin (d + 1)} (hi1 : 1 ≤ (i : ℕ)) :
    2 * sstar - ((d : F) - 2 * ((i : ℕ) : F) + 1) * hstar ≠ 0 := by
  have hi_le : (i : ℕ) ≤ d := by have := i.isLt; omega
  have hm_odd : Odd ((d : ℤ) - 2 * ((i : ℕ) : ℤ) + 1) := by
    rcases hb.even with ⟨r, hr⟩
    exact ⟨(r : ℤ) - ((i : ℕ) : ℤ), by omega⟩
  have hne := two_mul_sstar_sub_ne_zero hb hm_odd (by omega) (by omega)
  push_cast at hne
  exact hne

private lemma two_mul_sstar_sub_sub_one_ne_zero {F : Type*} [Field F] {V : Type*}
    [AddCommGroup V] [Module F V] {d : ℕ} {Φ : LeonardSys F V d}
    {δ s h δstar sstar hstar τ : F}
    (hb : IsLeonardSysTypeIIIPlusBasicSeq Φ δ s h δstar sstar hstar τ)
    {i : Fin (d + 1)} (hi2 : (i : ℕ) ≤ d - 1) :
    2 * sstar - ((d : F) - 2 * ((i : ℕ) : F) - 1) * hstar ≠ 0 := by
  have hd : 3 ≤ d := hb.three_le
  have hm_odd : Odd ((d : ℤ) - 2 * ((i : ℕ) : ℤ) - 1) := by
    rcases hb.even with ⟨r, hr⟩
    exact ⟨(r : ℤ) - ((i : ℕ) : ℤ) - 1, by omega⟩
  have hne := two_mul_sstar_sub_ne_zero hb hm_odd (by omega) (by omega)
  push_cast at hne
  exact hne

private lemma two_mul_sstar_sub_d_sub_one_ne_zero {F : Type*} [Field F] {V : Type*}
    [AddCommGroup V] [Module F V] {d : ℕ} {Φ : LeonardSys F V d}
    {δ s h δstar sstar hstar τ : F}
    (hb : IsLeonardSysTypeIIIPlusBasicSeq Φ δ s h δstar sstar hstar τ) :
    2 * sstar - ((d : F) - 1) * hstar ≠ 0 := by
  have hd : 3 ≤ d := hb.three_le
  have hne := two_mul_sstar_sub_sub_one_ne_zero hb (i := 0) (by simp)
  simp only [Fin.val_zero, Nat.cast_zero, mul_zero, sub_zero] at hne
  exact hne

private lemma two_mul_sstar_add_d_sub_one_ne_zero {F : Type*} [Field F] {V : Type*}
    [AddCommGroup V] [Module F V] {d : ℕ} {Φ : LeonardSys F V d}
    {δ s h δstar sstar hstar τ : F}
    (hb : IsLeonardSysTypeIIIPlusBasicSeq Φ δ s h δstar sstar hstar τ) :
    2 * sstar + ((d : F) - 1) * hstar ≠ 0 := by
  have hd : 3 ≤ d := hb.three_le
  have hne := two_mul_sstar_sub_add_one_ne_zero hb (i := Fin.last d) (by simp; omega)
  simp only [Fin.val_last] at hne
  exact fun h0 ↦ hne (by linear_combination h0)

section BasicSeqCompatibility

variable {F : Type*} [Field F] {d : ℕ} {θstar : Fin (d + 1) → F}
  {A B : Matrix (Fin (d + 1)) (Fin (d + 1)) F}
  {Φ Φ' : LeonardSys F (Fin (d + 1) → F) d}

/-- If $\Phi$ and $\Phi'$ are associated with $A, B \in \Omega(\theta^*)$ and $\Phi$ has
type-$\mathrm{III}^+$ basic sequence $(\delta, s, h, \delta^*, s^*, h^*, \tau)$, then $\Phi'$
also has type $\mathrm{III}^+$ and admits a basic sequence
$(\delta', s', h', \delta^*, s^*, h^*, \tau')$ sharing $(\delta^*, s^*, h^*)$. -/
theorem IsOmegaLeonardSys.exists_typeIIIPlusBasicSeq
    {δ s h δstar sstar hstar τ : F}
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ')
    (hb : IsLeonardSysTypeIIIPlusBasicSeq Φ δ s h δstar sstar hstar τ) :
    HasLeonardSysType Φ' .typeIIIPlus ∧
      ∃ δ' s' h' τ' : F,
        IsLeonardSysTypeIIIPlusBasicSeq Φ' δ' s' h' δstar sstar hstar τ' := by
  have hθs : Φ'.thetaStar = Φ.thetaStar := hΦ'.thetaStar_eq.trans hΦ.thetaStar_eq.symm
  have hT' : HasLeonardSysType Φ' .typeIIIPlus :=
    (hasLeonardSysType_iff_of_thetaStar_eq hθs .typeIIIPlus).mp hb.hasLeonardSysType.1
  obtain ⟨δ', s', h', δstar', sstar', hstar', τ', hb'⟩ :=
    exists_isLeonardSysTypeIIIPlusBasicSeq hT'
  rcases hb.star_eq_of_thetaStar_eq hb' hθs with ⟨rfl, rfl, rfl⟩
  exact ⟨hT', δ', s', h', τ', hb'⟩

/-- Two type-$\mathrm{III}^+$ Leonard systems associated with matrices $A, B \in \Omega(\theta^*)$
have identical dual basic variables $(\delta^*, s^*, h^*)$. -/
theorem IsLeonardSysTypeIIIPlusBasicSeq.star_eq_of_isOmegaLeonardSys
    {δ s h δstar sstar hstar τ δ' s' h' δstar' sstar' hstar' τ' : F}
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ')
    (hb : IsLeonardSysTypeIIIPlusBasicSeq Φ δ s h δstar sstar hstar τ)
    (hb' : IsLeonardSysTypeIIIPlusBasicSeq Φ' δ' s' h' δstar' sstar' hstar' τ') :
    δstar' = δstar ∧ sstar' = sstar ∧ hstar' = hstar :=
  hb.star_eq_of_thetaStar_eq hb' (hΦ'.thetaStar_eq.trans hΦ.thetaStar_eq.symm)

/-- For type-$\mathrm{III}^+$ Leonard systems $\Phi, \Phi'$ of diameter $d \ge 3$, equality of
invariant values $\kappa = \kappa'$ is equivalent to $h^2 = h'^2$. -/
theorem invVal_eq_iff_typeIIIPlus {V V' : Type*} [AddCommGroup V] [Module F V]
    [AddCommGroup V'] [Module F V']
    {Ψ : LeonardSys F V d} {Ψ' : LeonardSys F V' d}
    {δ s h δstar sstar hstar τ δ' s' h' δstar' sstar' hstar' τ' : F}
    (hd : 3 ≤ d)
    (hb : IsLeonardSysTypeIIIPlusBasicSeq Ψ δ s h δstar sstar hstar τ)
    (hb' : IsLeonardSysTypeIIIPlusBasicSeq Ψ' δ' s' h' δstar' sstar' hstar' τ') :
    Ψ.invVal hd = Ψ'.invVal hd ↔ h ^ 2 = h' ^ 2 := by
  have h4 : (4 : F) ≠ 0 := hb.ne_zero.2.2.2.2.2
  rw [hb.invVal_eq hd, hb'.invVal_eq hd]
  exact mul_right_inj' h4

/-- First-endpoint split-product difference for type-$\mathrm{III}^+$ Leonard systems sharing
$(s^*, h^*)$: under $h^2 = h'^2$,
$\varphi_1 \phi_1 - \varphi'_1 \phi'_1 = d^2 ((\tau + s h^*)^2 - (\tau' + s' h^*)^2)$. -/
theorem splitSeq_zero_mul_sub_typeIIIPlus {V V' : Type*} [AddCommGroup V] [Module F V]
    [AddCommGroup V'] [Module F V']
    {Ψ : LeonardSys F V d} {Ψ' : LeonardSys F V' d}
    {δ s h δ' s' h' δstar δstar' sstar hstar τ τ' : F}
    (hb : IsLeonardSysTypeIIIPlusBasicSeq Ψ δ s h δstar sstar hstar τ)
    (hb' : IsLeonardSysTypeIIIPlusBasicSeq Ψ' δ' s' h' δstar' sstar hstar τ')
    (hh : h ^ 2 = h' ^ 2) :
    Ψ.firstSplitSeq ⟨0, by have := hb.three_le; omega⟩ *
        Ψ.secondSplitSeq ⟨0, by have := hb.three_le; omega⟩ -
      Ψ'.firstSplitSeq ⟨0, by have := hb.three_le; omega⟩ *
        Ψ'.secondSplitSeq ⟨0, by have := hb.three_le; omega⟩ =
      (d : F) ^ 2 * ((τ + s * hstar) ^ 2 - (τ' + s' * hstar) ^ 2) := by
  have h2 : (2 : F) ≠ 0 := hb.ne_zero.2.2.2.2.1
  have hodd : ¬ Even ((0 : ℕ) + 1) := by decide
  rw [hb.firstSplitSeq_eq, hb.secondSplitSeq_eq, hb'.firstSplitSeq_eq, hb'.secondSplitSeq_eq]
  simp only [zero_add, hodd, ↓reduceIte, Nat.cast_one]
  field_simp
  linear_combination -(d : F) ^ 2 * (2 * sstar - ((d : F) - 1) * hstar) ^ 2 * hh

/-- Final-endpoint split-product difference for type-$\mathrm{III}^+$ Leonard systems sharing
$(s^*, h^*)$: under $h^2 = h'^2$,
$\varphi_d \phi_d - \varphi'_d \phi'_d = d^2 ((\tau - s h^*)^2 - (\tau' - s' h^*)^2)$. -/
theorem splitSeq_last_mul_sub_typeIIIPlus {V V' : Type*} [AddCommGroup V] [Module F V]
    [AddCommGroup V'] [Module F V']
    {Ψ : LeonardSys F V d} {Ψ' : LeonardSys F V' d}
    {δ s h δ' s' h' δstar δstar' sstar hstar τ τ' : F}
    (hb : IsLeonardSysTypeIIIPlusBasicSeq Ψ δ s h δstar sstar hstar τ)
    (hb' : IsLeonardSysTypeIIIPlusBasicSeq Ψ' δ' s' h' δstar' sstar hstar τ')
    (hh : h ^ 2 = h' ^ 2) :
    Ψ.firstSplitSeq ⟨d - 1, by have := hb.three_le; omega⟩ *
        Ψ.secondSplitSeq ⟨d - 1, by have := hb.three_le; omega⟩ -
      Ψ'.firstSplitSeq ⟨d - 1, by have := hb.three_le; omega⟩ *
        Ψ'.secondSplitSeq ⟨d - 1, by have := hb.three_le; omega⟩ =
      (d : F) ^ 2 * ((τ - s * hstar) ^ 2 - (τ' - s' * hstar) ^ 2) := by
  have hd : 3 ≤ d := hb.three_le
  have h2 : (2 : F) ≠ 0 := hb.ne_zero.2.2.2.2.1
  have hmd : d - 1 + 1 = d := by omega
  have hev : Even d := hb.even
  rw [hb.firstSplitSeq_eq, hb.secondSplitSeq_eq, hb'.firstSplitSeq_eq, hb'.secondSplitSeq_eq]
  simp only [hmd, hev, ↓reduceIte]
  field_simp
  linear_combination -(d : F) ^ 2 * (2 * sstar + ((d : F) - 1) * hstar) ^ 2 * hh

/-- Basic-sequence characterization of compatibility on $\Omega(\theta^*)$ for
type-$\mathrm{III}^+$ Leonard systems (even $d \ge 3$): $A$ and $B$ are compatible if and only if
$h^2 = h'^2$, $(\tau + s h^*)^2 = (\tau' + s' h^*)^2$, and
$(\tau - s h^*)^2 = (\tau' - s' h^*)^2$. -/
theorem isOmegaCompatible_iff_typeIIIPlus
    {δ s h δ' s' h' δstar sstar hstar τ τ' : F}
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ')
    (hb : IsLeonardSysTypeIIIPlusBasicSeq Φ δ s h δstar sstar hstar τ)
    (hb' : IsLeonardSysTypeIIIPlusBasicSeq Φ' δ' s' h' δstar sstar hstar τ') :
    IsOmegaCompatible θstar A B ↔
      h ^ 2 = h' ^ 2 ∧
        (τ + s * hstar) ^ 2 = (τ' + s' * hstar) ^ 2 ∧
        (τ - s * hstar) ^ 2 = (τ' - s' * hstar) ^ 2 := by
  have hd : 3 ≤ d := hb.three_le
  have hd_sq_ne : (d : F) ^ 2 ≠ 0 := pow_ne_zero 2 hb.ne_zero.2.2.2.1
  rw [isOmegaCompatible_iff_invVal_and_endpoints_typeIIIPlus hd hΦ hΦ' hb.hasLeonardSysType.1,
    invVal_eq_iff_typeIIIPlus hd hb hb']
  refine and_congr_right fun hh ↦ ?_
  have h0_sub := splitSeq_zero_mul_sub_typeIIIPlus hb hb' hh
  have hd_sub := splitSeq_last_mul_sub_typeIIIPlus hb hb' hh
  constructor
  · rintro ⟨h0, hd_eq⟩
    have h0_mul : (d : F) ^ 2 * ((τ + s * hstar) ^ 2 - (τ' + s' * hstar) ^ 2) = 0 := by
      rw [← h0_sub, h0, sub_self]
    have hd_mul : (d : F) ^ 2 * ((τ - s * hstar) ^ 2 - (τ' - s' * hstar) ^ 2) = 0 := by
      rw [← hd_sub, hd_eq, sub_self]
    exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp h0_mul).resolve_left hd_sq_ne),
      sub_eq_zero.mp ((mul_eq_zero.mp hd_mul).resolve_left hd_sq_ne)⟩
  · rintro ⟨hp, hm⟩
    have h0 :
        Φ.firstSplitSeq ⟨0, by omega⟩ * Φ.secondSplitSeq ⟨0, by omega⟩ =
          Φ'.firstSplitSeq ⟨0, by omega⟩ * Φ'.secondSplitSeq ⟨0, by omega⟩ := by
      apply sub_eq_zero.mp
      rw [h0_sub, hp, sub_self, mul_zero]
    have hd_eq :
        Φ.firstSplitSeq ⟨d - 1, by omega⟩ * Φ.secondSplitSeq ⟨d - 1, by omega⟩ =
          Φ'.firstSplitSeq ⟨d - 1, by omega⟩ * Φ'.secondSplitSeq ⟨d - 1, by omega⟩ := by
      apply sub_eq_zero.mp
      rw [hd_sub, hm, sub_self, mul_zero]
    exact ⟨h0, hd_eq⟩

/-- Complete four-branch solution of the type-$\mathrm{III}^+$ compatibility equations over any
field $F$ with $\mathrm{char}(F) \neq 2$ and $h^* \neq 0$. -/
theorem typeIIIPlus_compat_eqns_iff (hc : ringChar F ≠ 2)
    {s h s' h' hstar τ τ' : F} (hhs : hstar ≠ 0) :
    (h ^ 2 = h' ^ 2 ∧
      (τ + s * hstar) ^ 2 = (τ' + s' * hstar) ^ 2 ∧
      (τ - s * hstar) ^ 2 = (τ' - s' * hstar) ^ 2) ↔
      (s' = s ∧ τ' = τ ∧ h' ^ 2 = h ^ 2) ∨
      (s' = -s ∧ τ' = -τ ∧ h' ^ 2 = h ^ 2) ∨
      (s' = τ / hstar ∧ τ' = s * hstar ∧ h' ^ 2 = h ^ 2) ∨
      (s' = -τ / hstar ∧ τ' = -s * hstar ∧ h' ^ 2 = h ^ 2) := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_ringChar_ne_two' hc
  constructor
  · rintro ⟨heq1, heq2, heq3⟩
    have hhsq : h' ^ 2 = h ^ 2 := heq1.symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq2 with hp | hp <;>
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq3 with hm | hm
    · have hτ : τ' = τ := mul_left_cancel₀ h2 (by linear_combination -hp - hm)
      have hs : s' = s := by
        have hmul : 2 * hstar * (s' - s) = 0 := by linear_combination -hp + hm
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero h2 hhs))
      exact Or.inl ⟨hs, hτ, hhsq⟩
    · have hs : s' = τ / hstar := by
        have hmul : s' * hstar = τ := mul_left_cancel₀ h2 (by linear_combination -hp - hm)
        exact eq_div_of_mul_eq hhs hmul
      have hτ : τ' = s * hstar := mul_left_cancel₀ h2 (by linear_combination -hp + hm)
      exact Or.inr <| Or.inr <| Or.inl ⟨hs, hτ, hhsq⟩
    · have hs : s' = -τ / hstar := by
        have hmul : s' * hstar = -τ := mul_left_cancel₀ h2 (by linear_combination hp + hm)
        exact eq_div_of_mul_eq hhs hmul
      have hτ : τ' = -s * hstar := mul_left_cancel₀ h2 (by linear_combination hp - hm)
      exact Or.inr <| Or.inr <| Or.inr ⟨hs, hτ, hhsq⟩
    · have hτ : τ' = -τ := mul_left_cancel₀ h2 (by linear_combination hp + hm)
      have hs : s' = -s := by
        have hmul : 2 * hstar * (s' + s) = 0 := by linear_combination hp - hm
        exact eq_neg_of_add_eq_zero_left
          ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero h2 hhs))
      exact Or.inr <| Or.inl ⟨hs, hτ, hhsq⟩
  · rintro (⟨rfl, rfl, hhsq⟩ | ⟨rfl, rfl, hhsq⟩ | ⟨rfl, rfl, hhsq⟩ | ⟨rfl, rfl, hhsq⟩)
    · exact ⟨hhsq.symm, rfl, rfl⟩
    · exact ⟨hhsq.symm, by ring, by ring⟩
    · refine ⟨hhsq.symm, ?_, ?_⟩
      · field_simp; ring
      · field_simp; ring
    · refine ⟨hhsq.symm, ?_, ?_⟩
      · field_simp; ring
      · field_simp; ring

/-- Specialization of `typeIIIPlus_compat_eqns_iff` to a type-$\mathrm{III}^+$ basic sequence,
discharging $\mathrm{char}(F) \neq 2$ and $h^* \neq 0$ automatically. -/
theorem typeIIIPlus_compat_eqns_iff_of_basicSeq {V : Type*} [AddCommGroup V] [Module F V]
    {Ψ : LeonardSys F V d} {δ s h δstar sstar hstar τ s' h' τ' : F}
    (hb : IsLeonardSysTypeIIIPlusBasicSeq Ψ δ s h δstar sstar hstar τ) :
    (h ^ 2 = h' ^ 2 ∧
      (τ + s * hstar) ^ 2 = (τ' + s' * hstar) ^ 2 ∧
      (τ - s * hstar) ^ 2 = (τ' - s' * hstar) ^ 2) ↔
      (s' = s ∧ τ' = τ ∧ h' ^ 2 = h ^ 2) ∨
      (s' = -s ∧ τ' = -τ ∧ h' ^ 2 = h ^ 2) ∨
      (s' = τ / hstar ∧ τ' = s * hstar ∧ h' ^ 2 = h ^ 2) ∨
      (s' = -τ / hstar ∧ τ' = -s * hstar ∧ h' ^ 2 = h ^ 2) :=
  typeIIIPlus_compat_eqns_iff hb.ringChar_ne_two hb.ne_zero.2.2.1

/-- Four-branch characterization of compatibility on $\Omega(\theta^*)$ for type-$\mathrm{III}^+$
Leonard systems in terms of their basic sequences. -/
theorem isOmegaCompatible_iff_sol_typeIIIPlus
    {δ s h δ' s' h' δstar sstar hstar τ τ' : F}
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ')
    (hb : IsLeonardSysTypeIIIPlusBasicSeq Φ δ s h δstar sstar hstar τ)
    (hb' : IsLeonardSysTypeIIIPlusBasicSeq Φ' δ' s' h' δstar sstar hstar τ') :
    IsOmegaCompatible θstar A B ↔
      (s' = s ∧ τ' = τ ∧ h' ^ 2 = h ^ 2) ∨
      (s' = -s ∧ τ' = -τ ∧ h' ^ 2 = h ^ 2) ∨
      (s' = τ / hstar ∧ τ' = s * hstar ∧ h' ^ 2 = h ^ 2) ∨
      (s' = -τ / hstar ∧ τ' = -s * hstar ∧ h' ^ 2 = h ^ 2) :=
  (isOmegaCompatible_iff_typeIIIPlus hΦ hΦ' hb hb').trans
    (typeIIIPlus_compat_eqns_iff_of_basicSeq hb)

/-- In the first compatibility branch ($s' = s$, $\tau' = \tau$, $h'^2 = h^2$), the matrices
$A, B \in \Omega(\theta^*)$ satisfy $B = A + (\delta' - \delta) I$. -/
theorem eq_add_sub_smul_one_of_typeIIIPlus_sol1
    {δ s h δ' s' h' δstar sstar hstar τ τ' : F}
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ')
    (hb : IsLeonardSysTypeIIIPlusBasicSeq Φ δ s h δstar sstar hstar τ)
    (hb' : IsLeonardSysTypeIIIPlusBasicSeq Φ' δ' s' h' δstar sstar hstar τ')
    (hsol : s' = s ∧ τ' = τ ∧ h' ^ 2 = h ^ 2) :
    B = A + (δ' - δ) • 1 := by
  rcases hsol with ⟨hs', hτ', hhsq⟩
  have hshift :
      ∀ {Ψ : LeonardSys F (Fin (d + 1) → F) d} {h₀ : F},
        IsOmegaLeonardSys θstar A Ψ →
        IsLeonardSysTypeIIIPlusBasicSeq Ψ δ s h₀ δstar sstar hstar τ →
        h' = h₀ → B = A + (δ' - δ) • 1 := by
    intro Ψ h₀ hΨ hbΨ hheq
    subst hheq
    let Ψ₁ := Ψ.affine 1 (δ' - δ) 1 0 one_ne_zero one_ne_zero
    have hΨ₁ : IsOmegaLeonardSys θstar (A + (δ' - δ) • 1) Ψ₁ := hΨ.add_smul_one (δ' - δ)
    have hbΨ₁ : IsLeonardSysTypeIIIPlusBasicSeq Ψ₁ δ' s' h' δstar sstar hstar τ' := by
      rw [hs', hτ']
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
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hhsq with hheq | hheq
  · exact hshift hΦ hb hheq
  · exact hshift hΦ.ddown hb.ddown hheq

/-- The first compatibility branch ($s' = s$, $\tau' = \tau$, $h'^2 = h^2$) holds if and only if
there exists $\zeta \in F$ such that $B = A + \zeta I$. -/
theorem typeIIIPlus_sol1_iff_exists_eq_add_smul_one
    {δ s h δ' s' h' δstar sstar hstar τ τ' : F}
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ')
    (hb : IsLeonardSysTypeIIIPlusBasicSeq Φ δ s h δstar sstar hstar τ)
    (hb' : IsLeonardSysTypeIIIPlusBasicSeq Φ' δ' s' h' δstar sstar hstar τ') :
    (s' = s ∧ τ' = τ ∧ h' ^ 2 = h ^ 2) ↔ ∃ ζ : F, B = A + ζ • 1 := by
  constructor
  · intro hsol
    exact ⟨δ' - δ, eq_add_sub_smul_one_of_typeIIIPlus_sol1 hΦ hΦ' hb hb' hsol⟩
  · rintro ⟨ζ, rfl⟩
    let Ψ := Φ.affine 1 ζ 1 0 one_ne_zero one_ne_zero
    have hΨ : IsOmegaLeonardSys θstar (A + ζ • 1) Ψ := hΦ.add_smul_one ζ
    have hbΨ : IsLeonardSysTypeIIIPlusBasicSeq Ψ (δ + ζ) s h δstar sstar hstar τ := by
      simpa [Ψ] using hb.affine 1 ζ 1 0 one_ne_zero one_ne_zero
    rcases hΨ.eq_or_eq_ddown hΦ' with rfl | rfl
    · rcases hb'.eq hbΨ with ⟨-, rfl, rfl, -, -, -, rfl⟩
      exact ⟨rfl, rfl, rfl⟩
    · rcases hb'.eq hbΨ.ddown with ⟨-, rfl, rfl, -, -, -, rfl⟩
      exact ⟨rfl, rfl, by ring⟩

/-- In the second compatibility branch ($s' = -s$, $\tau' = -\tau$, $h'^2 = h^2$), the matrices
$A, B \in \Omega(\theta^*)$ satisfy $B = A^\vee + (\delta' + \delta) I$. -/
theorem eq_bondPartner_add_add_smul_one_of_typeIIIPlus_sol2
    {δ s h δ' s' h' δstar sstar hstar τ τ' : F}
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ')
    (hb : IsLeonardSysTypeIIIPlusBasicSeq Φ δ s h δstar sstar hstar τ)
    (hb' : IsLeonardSysTypeIIIPlusBasicSeq Φ' δ' s' h' δstar sstar hstar τ')
    (hsol : s' = -s ∧ τ' = -τ ∧ h' ^ 2 = h ^ 2) :
    B = bondPartner A + (δ' + δ) • 1 := by
  have h1 := eq_add_sub_smul_one_of_typeIIIPlus_sol1 hΦ.bondPartner hΦ' hb.bondPartner hb'
    ⟨hsol.1, hsol.2.1, by rw [hsol.2.2]; ring⟩
  simpa [sub_neg_eq_add] using h1

/-- The second compatibility branch ($s' = -s$, $\tau' = -\tau$, $h'^2 = h^2$) holds if and only
if there exists $\zeta \in F$ such that $B = A^\vee + \zeta I$. -/
theorem typeIIIPlus_sol2_iff_exists_eq_bondPartner_add_smul_one
    {δ s h δ' s' h' δstar sstar hstar τ τ' : F}
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ')
    (hb : IsLeonardSysTypeIIIPlusBasicSeq Φ δ s h δstar sstar hstar τ)
    (hb' : IsLeonardSysTypeIIIPlusBasicSeq Φ' δ' s' h' δstar sstar hstar τ') :
    (s' = -s ∧ τ' = -τ ∧ h' ^ 2 = h ^ 2) ↔ ∃ ζ : F, B = bondPartner A + ζ • 1 := by
  simpa [neg_sq] using
    typeIIIPlus_sol1_iff_exists_eq_add_smul_one hΦ.bondPartner hΦ' hb.bondPartner hb'

end BasicSeqCompatibility

section TypeIIIPlusIntersectionNumbers

variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V] {d : ℕ}
  {Φ : LeonardSys F V d}

/-- Closed-form expression for the initial diagonal intersection number $a_0$ of a
type-$\mathrm{III}^+$ Leonard system in terms of its basic sequence (independent of $h$ and
$\delta^*$): $a_0 = \delta + s + \frac{d (\tau + s h^*)}{2 s^* - (d - 1) h^*}$. -/
theorem IsLeonardSysTypeIIIPlusBasicSeq.interA_zero {δ s h δstar sstar hstar τ : F}
    (hb : IsLeonardSysTypeIIIPlusBasicSeq Φ δ s h δstar sstar hstar τ) :
    Φ.interA 0 =
      δ + s + (d : F) * (τ + s * hstar) / (2 * sstar - ((d : F) - 1) * hstar) := by
  have hd : 3 ≤ d := hb.three_le
  have h2 : (2 : F) ≠ 0 := hb.ne_zero.2.2.2.2.1
  have hden : 2 * sstar - ((d : F) - 1) * hstar ≠ 0 := two_mul_sstar_sub_d_sub_one_ne_zero hb
  have hodd : ¬ Even ((0 : ℕ) + 1) := by decide
  rw [Φ.interA_zero_eq_theta_add (by omega), hb.theta_eq, hb.firstSplitSeq_eq,
    hb.thetaStar_eq, hb.thetaStar_eq]
  simp only [Fin.val_zero, Nat.cast_zero, Even.zero, ↓reduceIte, hodd, Nat.cast_one, zero_add]
  have hsub :
      (δstar + sstar + hstar * (0 - (d : F) / 2)) -
        (δstar - sstar - hstar * (1 - (d : F) / 2)) =
      2 * sstar - ((d : F) - 1) * hstar := by
    field_simp; ring
  rw [hsub]
  field_simp
  ring

/-- Closed-form expression for the final diagonal intersection number $a_d$ of a
type-$\mathrm{III}^+$ Leonard system in terms of its basic sequence (independent of $h$ and
$\delta^*$): $a_d = \delta + s + \frac{d (\tau - s h^*)}{2 s^* + (d - 1) h^*}$. -/
theorem IsLeonardSysTypeIIIPlusBasicSeq.interA_last {δ s h δstar sstar hstar τ : F}
    (hb : IsLeonardSysTypeIIIPlusBasicSeq Φ δ s h δstar sstar hstar τ) :
    Φ.interA (Fin.last d) =
      δ + s + (d : F) * (τ - s * hstar) / (2 * sstar + ((d : F) - 1) * hstar) := by
  have hd : 3 ≤ d := hb.three_le
  have hev : Even d := hb.even
  have h2 : (2 : F) ≠ 0 := hb.ne_zero.2.2.2.2.1
  have hden : 2 * sstar + ((d : F) - 1) * hstar ≠ 0 := two_mul_sstar_add_d_sub_one_ne_zero hb
  have hodd_d1 : ¬ Even (d - 1) := by
    rcases hev with ⟨r, rfl⟩
    exact Nat.not_even_iff_odd.mpr ⟨r - 1, by omega⟩
  have hmd : d - 1 + 1 = d := by omega
  have hd1 : ((d - 1 : ℕ) : F) = (d : F) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  change Φ.interA ⟨d, Nat.lt_succ_self d⟩ = _
  rw [Φ.interA_last_eq_theta_add (by omega), hb.theta_eq, hb.firstSplitSeq_eq,
    hb.thetaStar_eq, hb.thetaStar_eq]
  simp only [hev, ↓reduceIte, hmd, hodd_d1, hd1]
  set D : F := 2 * sstar + ((d : F) - 1) * hstar
  have hD : D ≠ 0 := hden
  have hsub :
      (δstar + sstar + hstar * ((d : F) - (d : F) / 2)) -
        (δstar - sstar - hstar * ((d : F) - 1 - (d : F) / 2)) = D := by
    dsimp only [D]; field_simp; ring
  rw [hsub]
  change _ = δ + s + (d : F) * (τ - s * hstar) / D
  field_simp
  dsimp only [D]
  ring

/-- Closed-form expression for an interior even-indexed diagonal intersection number $a_i$
($1 \le i \le d - 1$, $i$ even) of a type-$\mathrm{III}^+$ Leonard system in terms of its basic
sequence. -/
theorem IsLeonardSysTypeIIIPlusBasicSeq.interA_interior_even
    {δ s h δstar sstar hstar τ : F}
    (hb : IsLeonardSysTypeIIIPlusBasicSeq Φ δ s h δstar sstar hstar τ)
    {i : Fin (d + 1)} (hi1 : 1 ≤ (i : ℕ)) (hi2 : (i : ℕ) ≤ d - 1) (hiev : Even (i : ℕ)) :
    Φ.interA i =
      δ + s +
        ((i : ℕ) : F) * (τ - s * hstar) /
          (2 * sstar - ((d : F) - 2 * ((i : ℕ) : F) + 1) * hstar) +
        ((d : F) - ((i : ℕ) : F)) * (τ + s * hstar) /
          (2 * sstar - ((d : F) - 2 * ((i : ℕ) : F) - 1) * hstar) := by
  have hd : 3 ≤ d := hb.three_le
  have h2 : (2 : F) ≠ 0 := hb.ne_zero.2.2.2.2.1
  have hD1 : 2 * sstar - ((d : F) - 2 * ((i : ℕ) : F) + 1) * hstar ≠ 0 :=
    two_mul_sstar_sub_add_one_ne_zero hb hi1
  have hD2 : 2 * sstar - ((d : F) - 2 * ((i : ℕ) : F) - 1) * hstar ≠ 0 :=
    two_mul_sstar_sub_sub_one_ne_zero hb hi2
  have hi_sub : (((i : ℕ) - 1 : ℕ) : F) = ((i : ℕ) : F) - 1 := by
    rw [Nat.cast_sub hi1, Nat.cast_one]
  have him1_odd : ¬ Even ((i : ℕ) - 1) := by
    rcases hiev with ⟨a, ha⟩
    exact Nat.not_even_iff_odd.mpr ⟨a - 1, by omega⟩
  have hip1_odd : ¬ Even ((i : ℕ) + 1) := by
    rw [Nat.even_add_one]; exact not_not.mpr hiev
  have hm1 : (i : ℕ) - 1 + 1 = (i : ℕ) := by omega
  rw [Φ.interA_eq_theta_add (by omega) (by omega), hb.theta_eq, hb.firstSplitSeq_eq,
    hb.firstSplitSeq_eq, hb.thetaStar_eq, hb.thetaStar_eq, hb.thetaStar_eq]
  simp only [hiev, him1_odd, hip1_odd, hm1, ↓reduceIte, hi_sub, Nat.cast_add, Nat.cast_one]
  set D1 : F := 2 * sstar - ((d : F) - 2 * ((i : ℕ) : F) + 1) * hstar
  set D2 : F := 2 * sstar - ((d : F) - 2 * ((i : ℕ) : F) - 1) * hstar
  have hD1' : D1 ≠ 0 := hD1
  have hD2' : D2 ≠ 0 := hD2
  have hsub1 :
      (δstar + sstar + hstar * (((i : ℕ) : F) - (d : F) / 2)) -
        (δstar - sstar - hstar * (((i : ℕ) : F) - 1 - (d : F) / 2)) = D1 := by
    dsimp only [D1]; field_simp; ring
  have hsub2 :
      (δstar + sstar + hstar * (((i : ℕ) : F) - (d : F) / 2)) -
        (δstar - sstar - hstar * (((i : ℕ) : F) + 1 - (d : F) / 2)) = D2 := by
    dsimp only [D2]; field_simp; ring
  rw [hsub1, hsub2]
  change _ = δ + s + ((i : ℕ) : F) * (τ - s * hstar) / D1 +
    ((d : F) - ((i : ℕ) : F)) * (τ + s * hstar) / D2
  field_simp
  dsimp only [D1, D2]
  ring

/-- Uniform closed-form expression for every even-indexed diagonal intersection number $a_i$
($0 \le i \le d$, $i$ even) of a type-$\mathrm{III}^+$ Leonard system in terms of its basic
sequence. -/
theorem IsLeonardSysTypeIIIPlusBasicSeq.interA_even
    {δ s h δstar sstar hstar τ : F}
    (hb : IsLeonardSysTypeIIIPlusBasicSeq Φ δ s h δstar sstar hstar τ)
    {i : Fin (d + 1)} (hiev : Even (i : ℕ)) :
    Φ.interA i =
      δ + s +
        ((i : ℕ) : F) * (τ - s * hstar) /
          (2 * sstar - ((d : F) - 2 * ((i : ℕ) : F) + 1) * hstar) +
        ((d : F) - ((i : ℕ) : F)) * (τ + s * hstar) /
          (2 * sstar - ((d : F) - 2 * ((i : ℕ) : F) - 1) * hstar) := by
  by_cases hi0 : (i : ℕ) = 0
  · have hi : i = 0 := Fin.ext hi0
    subst hi
    rw [hb.interA_zero]
    simp only [Fin.val_zero, Nat.cast_zero, zero_mul, zero_div, add_zero, mul_zero, sub_zero]
  · by_cases hid : (i : ℕ) = d
    · have hi : i = Fin.last d := Fin.ext hid
      subst hi
      rw [hb.interA_last]
      simp only [Fin.val_last, sub_self, zero_mul, zero_div, add_zero]
      have hden : 2 * sstar - ((d : F) - 2 * (d : F) + 1) * hstar =
          2 * sstar + ((d : F) - 1) * hstar := by ring
      rw [hden]
    · have hi1 : 1 ≤ (i : ℕ) := by omega
      have hi2 : (i : ℕ) ≤ d - 1 := by have := i.isLt; omega
      exact hb.interA_interior_even hi1 hi2 hiev

/-- Closed-form expression for every odd-indexed diagonal intersection number $a_i$
($1 \le i \le d - 1$, $i$ odd) of a type-$\mathrm{III}^+$ Leonard system in terms of its basic
sequence. -/
theorem IsLeonardSysTypeIIIPlusBasicSeq.interA_odd
    {δ s h δstar sstar hstar τ : F}
    (hb : IsLeonardSysTypeIIIPlusBasicSeq Φ δ s h δstar sstar hstar τ)
    {i : Fin (d + 1)} (hiodd : Odd (i : ℕ)) :
    Φ.interA i =
      δ - s -
        ((d : F) - ((i : ℕ) : F) + 1) * (τ + s * hstar) /
          (2 * sstar - ((d : F) - 2 * ((i : ℕ) : F) + 1) * hstar) -
        (((i : ℕ) : F) + 1) * (τ - s * hstar) /
          (2 * sstar - ((d : F) - 2 * ((i : ℕ) : F) - 1) * hstar) := by
  have hd : 3 ≤ d := hb.three_le
  have h2 : (2 : F) ≠ 0 := hb.ne_zero.2.2.2.2.1
  have hi1 : 1 ≤ (i : ℕ) := by
    rcases hiodd with ⟨a, ha⟩; omega
  have hi2 : (i : ℕ) ≤ d - 1 := by
    rcases hb.even with ⟨r, hr⟩
    rcases hiodd with ⟨a, ha⟩
    have := i.isLt
    omega
  have hD1 : 2 * sstar - ((d : F) - 2 * ((i : ℕ) : F) + 1) * hstar ≠ 0 :=
    two_mul_sstar_sub_add_one_ne_zero hb hi1
  have hD2 : 2 * sstar - ((d : F) - 2 * ((i : ℕ) : F) - 1) * hstar ≠ 0 :=
    two_mul_sstar_sub_sub_one_ne_zero hb hi2
  have hi_nev : ¬ Even (i : ℕ) := Nat.not_even_iff_odd.mpr hiodd
  have him1_ev : Even ((i : ℕ) - 1) := by
    rcases hiodd with ⟨a, ha⟩; exact ⟨a, by omega⟩
  have hip1_ev : Even ((i : ℕ) + 1) := by
    rw [Nat.even_add_one]; exact hi_nev
  have hm1 : (i : ℕ) - 1 + 1 = (i : ℕ) := by omega
  have hi_sub : (((i : ℕ) - 1 : ℕ) : F) = ((i : ℕ) : F) - 1 := by
    rw [Nat.cast_sub hi1, Nat.cast_one]
  rw [Φ.interA_eq_theta_add (by omega) (by omega), hb.theta_eq, hb.firstSplitSeq_eq,
    hb.firstSplitSeq_eq, hb.thetaStar_eq, hb.thetaStar_eq, hb.thetaStar_eq]
  simp only [hi_nev, him1_ev, hip1_ev, hm1, ↓reduceIte, hi_sub, Nat.cast_add, Nat.cast_one]
  set D1 : F := 2 * sstar - ((d : F) - 2 * ((i : ℕ) : F) + 1) * hstar
  set D2 : F := 2 * sstar - ((d : F) - 2 * ((i : ℕ) : F) - 1) * hstar
  have hD1' : D1 ≠ 0 := hD1
  have hD2' : D2 ≠ 0 := hD2
  have hsub1 :
      (δstar - sstar - hstar * (((i : ℕ) : F) - (d : F) / 2)) -
        (δstar + sstar + hstar * (((i : ℕ) : F) - 1 - (d : F) / 2)) = -D1 := by
    dsimp only [D1]; field_simp; ring
  have hsub2 :
      (δstar - sstar - hstar * (((i : ℕ) : F) - (d : F) / 2)) -
        (δstar + sstar + hstar * (((i : ℕ) : F) + 1 - (d : F) / 2)) = -D2 := by
    dsimp only [D2]; field_simp; ring
  rw [hsub1, hsub2]
  change _ = δ - s - ((d : F) - ((i : ℕ) : F) + 1) * (τ + s * hstar) / D1 -
    (((i : ℕ) : F) + 1) * (τ - s * hstar) / D2
  field_simp
  dsimp only [D1, D2]
  ring

end TypeIIIPlusIntersectionNumbers

section TypeIIIPlusCompanions

variable {F : Type*} [Field F] {d : ℕ} {θstar : Fin (d + 1) → F}
  {A B : Matrix (Fin (d + 1)) (Fin (d + 1)) F}
  {Φ Φ' : LeonardSys F (Fin (d + 1) → F) d}

/-- For reduced type-$\mathrm{III}^+$ Leonard systems ($\delta = \delta' = \delta^* = 0$), the
first compatibility branch ($s' = s$, $\tau' = \tau$, $h'^2 = h^2$) forces $B = A$, so the
companion $K = A - B$ vanishes identically. -/
theorem eq_and_sub_eq_zero_of_typeIIIPlus_sol1_reduced
    {s h s' h' sstar hstar τ τ' : F}
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ')
    (hb : IsLeonardSysTypeIIIPlusBasicSeq Φ 0 s h 0 sstar hstar τ)
    (hb' : IsLeonardSysTypeIIIPlusBasicSeq Φ' 0 s' h' 0 sstar hstar τ')
    (hsol : s' = s ∧ τ' = τ ∧ h' ^ 2 = h ^ 2) :
    IsOmegaCompatible θstar A B ∧ B = A ∧ A - B = 0 := by
  have hBA : B = A := by
    simpa using eq_add_sub_smul_one_of_typeIIIPlus_sol1 hΦ hΦ' hb hb' hsol
  refine ⟨(isOmegaCompatible_iff_sol_typeIIIPlus hΦ hΦ' hb hb').mpr (Or.inl hsol), hBA, ?_⟩
  rw [hBA, sub_self]

/-- For reduced type-$\mathrm{III}^+$ Leonard systems ($\delta = \delta' = \delta^* = 0$), the
second compatibility branch ($s' = -s$, $\tau' = -\tau$, $h'^2 = h^2$) forces $B = A^\vee$, so
$K = A - B$ is diagonal with entries $K_{i, i} = 2 a_i$ for all $0 \le i \le d$. -/
theorem eq_bondPartner_and_sub_diag_of_typeIIIPlus_sol2_reduced
    {s h s' h' sstar hstar τ τ' : F}
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ')
    (hb : IsLeonardSysTypeIIIPlusBasicSeq Φ 0 s h 0 sstar hstar τ)
    (hb' : IsLeonardSysTypeIIIPlusBasicSeq Φ' 0 s' h' 0 sstar hstar τ')
    (hsol : s' = -s ∧ τ' = -τ ∧ h' ^ 2 = h ^ 2) :
    IsOmegaCompatible θstar A B ∧ B = bondPartner A ∧ (A - B).IsDiag ∧
      ∀ i : Fin (d + 1), (A - B) i i = 2 * Φ.interA i := by
  have hBA : B = bondPartner A := by
    simpa using eq_bondPartner_add_add_smul_one_of_typeIIIPlus_sol2 hΦ hΦ' hb hb' hsol
  have hbond : IsBonded A B := hBA ▸ isBonded_bondPartner hΦ.mem_omegaSet.1.isIrredTridiagonal
  rcases (isBonded_iff_sub_isDiag_and_diag_eq_of_mem_omegaSet
    hΦ.mem_omegaSet hΦ'.mem_omegaSet).mp hbond with ⟨hdiag, hentry⟩
  refine ⟨hbond.isOmegaCompatible hΦ.mem_omegaSet hΦ'.mem_omegaSet, hBA, hdiag, fun i ↦ ?_⟩
  rw [hentry i, hΦ.diag_eq_interA i]

/-- Closed-form diagonal entries of the companion $K = A - B$ for reduced type-$\mathrm{III}^+$
Leonard systems in the third compatibility branch ($s' = \tau / h^*$, $\tau' = s h^*$,
$h'^2 = h^2$). -/
theorem companion_diag_typeIIIPlus_of_sol3
    {s h s' h' sstar hstar τ τ' : F}
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ')
    (hb : IsLeonardSysTypeIIIPlusBasicSeq Φ 0 s h 0 sstar hstar τ)
    (hb' : IsLeonardSysTypeIIIPlusBasicSeq Φ' 0 s' h' 0 sstar hstar τ')
    (hsol : s' = τ / hstar ∧ τ' = s * hstar ∧ h' ^ 2 = h ^ 2) :
    IsOmegaCompatible θstar A B ∧ IsOmegaCompanion θstar A (A - B) ∧ (A - B).IsDiag ∧
      (A - B) 0 0 = s - τ / hstar ∧
      ∀ i : Fin (d + 1), 1 ≤ (i : ℕ) →
        (A - B) i i =
          if Even (i : ℕ) then
            (s - τ / hstar) * (2 * sstar - ((d : F) + 1) * hstar) /
              (2 * sstar - ((d : F) - 2 * ((i : ℕ) : F) + 1) * hstar)
          else
            -((s - τ / hstar) * (2 * sstar - ((d : F) + 1) * hstar)) /
              (2 * sstar - ((d : F) - 2 * ((i : ℕ) : F) - 1) * hstar) := by
  have hcomp : IsOmegaCompatible θstar A B :=
    (isOmegaCompatible_iff_sol_typeIIIPlus hΦ hΦ' hb hb').mpr (Or.inr <| Or.inr <| Or.inl hsol)
  rcases hsol with ⟨hs', hτ', _⟩
  have hhs : hstar ≠ 0 := hb.ne_zero.2.2.1
  refine ⟨hcomp, hcomp.isOmegaCompanion_sub, hcomp.isOmegaCompanion_sub.isDiag, ?_, ?_⟩
  · have hden : 2 * sstar - ((d : F) - 1) * hstar ≠ 0 := two_mul_sstar_sub_d_sub_one_ne_zero hb
    rw [hΦ.sub_diag_eq_interA_sub hΦ' 0, hb.interA_zero, hb'.interA_zero, hs', hτ']
    field_simp
    ring
  · intro i hi1
    rcases Nat.even_or_odd (i : ℕ) with hiev | hiodd
    · simp only [hiev, ↓reduceIte]
      have hD1 : 2 * sstar - ((d : F) - 2 * ((i : ℕ) : F) + 1) * hstar ≠ 0 :=
        two_mul_sstar_sub_add_one_ne_zero hb hi1
      by_cases hid : (i : ℕ) = d
      · have hi : i = Fin.last d := Fin.ext hid
        subst hi
        have hden : 2 * sstar + ((d : F) - 1) * hstar ≠ 0 :=
          two_mul_sstar_add_d_sub_one_ne_zero hb
        rw [hΦ.sub_diag_eq_interA_sub hΦ' (Fin.last d), hb.interA_last, hb'.interA_last,
          hs', hτ']
        simp only [Fin.val_last]
        set D : F := 2 * sstar + ((d : F) - 1) * hstar
        have hD : D ≠ 0 := hden
        have hdeq : 2 * sstar - ((d : F) - 2 * (d : F) + 1) * hstar = D := by
          dsimp only [D]; ring
        rw [hdeq]
        change _ = (s - τ / hstar) * (2 * sstar - ((d : F) + 1) * hstar) / D
        field_simp
        dsimp only [D]
        ring
      · have hi2 : (i : ℕ) ≤ d - 1 := by have := i.isLt; omega
        have hD2 : 2 * sstar - ((d : F) - 2 * ((i : ℕ) : F) - 1) * hstar ≠ 0 :=
          two_mul_sstar_sub_sub_one_ne_zero hb hi2
        rw [hΦ.sub_diag_eq_interA_sub hΦ' i, hb.interA_interior_even hi1 hi2 hiev,
          hb'.interA_interior_even hi1 hi2 hiev, hs', hτ']
        set D1 : F := 2 * sstar - ((d : F) - 2 * ((i : ℕ) : F) + 1) * hstar
        set D2 : F := 2 * sstar - ((d : F) - 2 * ((i : ℕ) : F) - 1) * hstar
        have hD1' : D1 ≠ 0 := hD1
        have hD2' : D2 ≠ 0 := hD2
        change _ = (s - τ / hstar) * (2 * sstar - ((d : F) + 1) * hstar) / D1
        field_simp
        dsimp only [D1]
        ring
    · have hi_nev : ¬ Even (i : ℕ) := Nat.not_even_iff_odd.mpr hiodd
      simp only [hi_nev, ↓reduceIte]
      have hi2 : (i : ℕ) ≤ d - 1 := by
        rcases hb.even with ⟨r, hr⟩
        rcases hiodd with ⟨a, ha⟩
        have := i.isLt
        omega
      have hD1 : 2 * sstar - ((d : F) - 2 * ((i : ℕ) : F) + 1) * hstar ≠ 0 :=
        two_mul_sstar_sub_add_one_ne_zero hb hi1
      have hD2 : 2 * sstar - ((d : F) - 2 * ((i : ℕ) : F) - 1) * hstar ≠ 0 :=
        two_mul_sstar_sub_sub_one_ne_zero hb hi2
      rw [hΦ.sub_diag_eq_interA_sub hΦ' i, hb.interA_odd hiodd, hb'.interA_odd hiodd, hs', hτ']
      set D1 : F := 2 * sstar - ((d : F) - 2 * ((i : ℕ) : F) + 1) * hstar
      set D2 : F := 2 * sstar - ((d : F) - 2 * ((i : ℕ) : F) - 1) * hstar
      have hD1' : D1 ≠ 0 := hD1
      have hD2' : D2 ≠ 0 := hD2
      change _ = -((s - τ / hstar) * (2 * sstar - ((d : F) + 1) * hstar)) / D2
      field_simp
      dsimp only [D2]
      ring

/-- Closed-form diagonal entries of the companion $K = A - B$ for reduced type-$\mathrm{III}^+$
Leonard systems in the fourth compatibility branch ($s' = -\tau / h^*$, $\tau' = -s h^*$,
$h'^2 = h^2$). -/
theorem companion_diag_typeIIIPlus_of_sol4
    {s h s' h' sstar hstar τ τ' : F}
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ')
    (hb : IsLeonardSysTypeIIIPlusBasicSeq Φ 0 s h 0 sstar hstar τ)
    (hb' : IsLeonardSysTypeIIIPlusBasicSeq Φ' 0 s' h' 0 sstar hstar τ')
    (hsol : s' = -τ / hstar ∧ τ' = -s * hstar ∧ h' ^ 2 = h ^ 2) :
    IsOmegaCompatible θstar A B ∧ IsOmegaCompanion θstar A (A - B) ∧ (A - B).IsDiag ∧
      (∀ i : Fin (d + 1), (i : ℕ) ≤ d - 1 →
        (A - B) i i =
          if Even (i : ℕ) then
            (s + τ / hstar) * (2 * sstar + ((d : F) + 1) * hstar) /
              (2 * sstar - ((d : F) - 2 * ((i : ℕ) : F) - 1) * hstar)
          else
            -((s + τ / hstar) * (2 * sstar + ((d : F) + 1) * hstar)) /
              (2 * sstar - ((d : F) - 2 * ((i : ℕ) : F) + 1) * hstar)) ∧
      (A - B) (Fin.last d) (Fin.last d) = s + τ / hstar := by
  have hcomp : IsOmegaCompatible θstar A B :=
    (isOmegaCompatible_iff_sol_typeIIIPlus hΦ hΦ' hb hb').mpr
      (Or.inr <| Or.inr <| Or.inr hsol)
  rcases hsol with ⟨hs', hτ', _⟩
  have hhs : hstar ≠ 0 := hb.ne_zero.2.2.1
  refine ⟨hcomp, hcomp.isOmegaCompanion_sub, hcomp.isOmegaCompanion_sub.isDiag, ?_, ?_⟩
  · intro i hi2
    rcases Nat.even_or_odd (i : ℕ) with hiev | hiodd
    · simp only [hiev, ↓reduceIte]
      have hD2 : 2 * sstar - ((d : F) - 2 * ((i : ℕ) : F) - 1) * hstar ≠ 0 :=
        two_mul_sstar_sub_sub_one_ne_zero hb hi2
      by_cases hi0 : (i : ℕ) = 0
      · have hi : i = 0 := Fin.ext hi0
        subst hi
        have hden : 2 * sstar - ((d : F) - 1) * hstar ≠ 0 :=
          two_mul_sstar_sub_d_sub_one_ne_zero hb
        rw [hΦ.sub_diag_eq_interA_sub hΦ' 0, hb.interA_zero, hb'.interA_zero, hs', hτ']
        simp only [Fin.val_zero, Nat.cast_zero, mul_zero, sub_zero]
        set D : F := 2 * sstar - ((d : F) - 1) * hstar
        have hD : D ≠ 0 := hden
        change _ = (s + τ / hstar) * (2 * sstar + ((d : F) + 1) * hstar) / D
        field_simp
        dsimp only [D]
        ring
      · have hi1 : 1 ≤ (i : ℕ) := by omega
        have hD1 : 2 * sstar - ((d : F) - 2 * ((i : ℕ) : F) + 1) * hstar ≠ 0 :=
          two_mul_sstar_sub_add_one_ne_zero hb hi1
        rw [hΦ.sub_diag_eq_interA_sub hΦ' i, hb.interA_interior_even hi1 hi2 hiev,
          hb'.interA_interior_even hi1 hi2 hiev, hs', hτ']
        set D1 : F := 2 * sstar - ((d : F) - 2 * ((i : ℕ) : F) + 1) * hstar
        set D2 : F := 2 * sstar - ((d : F) - 2 * ((i : ℕ) : F) - 1) * hstar
        have hD1' : D1 ≠ 0 := hD1
        have hD2' : D2 ≠ 0 := hD2
        change _ = (s + τ / hstar) * (2 * sstar + ((d : F) + 1) * hstar) / D2
        field_simp
        dsimp only [D2]
        ring
    · have hi_nev : ¬ Even (i : ℕ) := Nat.not_even_iff_odd.mpr hiodd
      simp only [hi_nev, ↓reduceIte]
      have hi1 : 1 ≤ (i : ℕ) := by
        rcases hiodd with ⟨a, ha⟩; omega
      have hD1 : 2 * sstar - ((d : F) - 2 * ((i : ℕ) : F) + 1) * hstar ≠ 0 :=
        two_mul_sstar_sub_add_one_ne_zero hb hi1
      have hD2 : 2 * sstar - ((d : F) - 2 * ((i : ℕ) : F) - 1) * hstar ≠ 0 :=
        two_mul_sstar_sub_sub_one_ne_zero hb hi2
      rw [hΦ.sub_diag_eq_interA_sub hΦ' i, hb.interA_odd hiodd, hb'.interA_odd hiodd, hs', hτ']
      set D1 : F := 2 * sstar - ((d : F) - 2 * ((i : ℕ) : F) + 1) * hstar
      set D2 : F := 2 * sstar - ((d : F) - 2 * ((i : ℕ) : F) - 1) * hstar
      have hD1' : D1 ≠ 0 := hD1
      have hD2' : D2 ≠ 0 := hD2
      change _ = -((s + τ / hstar) * (2 * sstar + ((d : F) + 1) * hstar)) / D1
      field_simp
      dsimp only [D1]
      ring
  · have hden : 2 * sstar + ((d : F) - 1) * hstar ≠ 0 := two_mul_sstar_add_d_sub_one_ne_zero hb
    rw [hΦ.sub_diag_eq_interA_sub hΦ' (Fin.last d), hb.interA_last, hb'.interA_last, hs', hτ']
    set D : F := 2 * sstar + ((d : F) - 1) * hstar
    have hD : D ≠ 0 := hden
    change _ = s + τ / hstar
    field_simp
    ring

/-- Combined companion description for reduced type-$\mathrm{III}^+$ Leonard systems in the third
and fourth compatibility branches. -/
theorem companion_diag_typeIIIPlus_of_sol3_and_sol4
    {s h s' h' sstar hstar τ τ' : F}
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ')
    (hb : IsLeonardSysTypeIIIPlusBasicSeq Φ 0 s h 0 sstar hstar τ)
    (hb' : IsLeonardSysTypeIIIPlusBasicSeq Φ' 0 s' h' 0 sstar hstar τ') :
    ((s' = τ / hstar ∧ τ' = s * hstar ∧ h' ^ 2 = h ^ 2) →
      IsOmegaCompatible θstar A B ∧
        (A - B) 0 0 = s - τ / hstar ∧
        ∀ i : Fin (d + 1), 1 ≤ (i : ℕ) →
          (A - B) i i =
            if Even (i : ℕ) then
              (s - τ / hstar) * (2 * sstar - ((d : F) + 1) * hstar) /
                (2 * sstar - ((d : F) - 2 * ((i : ℕ) : F) + 1) * hstar)
            else
              -((s - τ / hstar) * (2 * sstar - ((d : F) + 1) * hstar)) /
                (2 * sstar - ((d : F) - 2 * ((i : ℕ) : F) - 1) * hstar)) ∧
    ((s' = -τ / hstar ∧ τ' = -s * hstar ∧ h' ^ 2 = h ^ 2) →
      IsOmegaCompatible θstar A B ∧
        (∀ i : Fin (d + 1), (i : ℕ) ≤ d - 1 →
          (A - B) i i =
            if Even (i : ℕ) then
              (s + τ / hstar) * (2 * sstar + ((d : F) + 1) * hstar) /
                (2 * sstar - ((d : F) - 2 * ((i : ℕ) : F) - 1) * hstar)
            else
              -((s + τ / hstar) * (2 * sstar + ((d : F) + 1) * hstar)) /
                (2 * sstar - ((d : F) - 2 * ((i : ℕ) : F) + 1) * hstar)) ∧
        (A - B) (Fin.last d) (Fin.last d) = s + τ / hstar) := by
  refine ⟨fun h3 ↦ ?_, fun h4 ↦ ?_⟩
  · rcases companion_diag_typeIIIPlus_of_sol3 hΦ hΦ' hb hb' h3 with ⟨hc, _, _, h0, hi⟩
    exact ⟨hc, h0, hi⟩
  · rcases companion_diag_typeIIIPlus_of_sol4 hΦ hΦ' hb hb' h4 with ⟨hc, _, _, hi, hd⟩
    exact ⟨hc, hi, hd⟩

end TypeIIIPlusCompanions

section NonVacuityWitnesses

private lemma omega_of_admissible_typeIIIPlus_rat {s h sstar hstar τ : ℚ}
    (hAdm : (typeIIIPlusParamArray (d := 4) 0 s h 0 sstar hstar τ).IsAdmissible) :
    ∃ (A : Matrix (Fin 5) (Fin 5) ℚ) (Φ : LeonardSys ℚ (Fin 5 → ℚ) 4),
      IsOmegaLeonardSys
        (typeIIIPlusParamArray (d := 4) 0 s h 0 sstar hstar τ).thetaStar A Φ ∧
        IsLeonardSysTypeIIIPlusBasicSeq Φ 0 s h 0 sstar hstar τ := by
  obtain ⟨Ψ, hΨP⟩ := hAdm.exists_leonardSys
  obtain ⟨A, Φ, hΦ, hiso⟩ := exists_isOmegaLeonardSys_isIsomorphic Ψ
  have hθs : Ψ.thetaStar =
      (typeIIIPlusParamArray (d := 4) 0 s h 0 sstar hstar τ).thetaStar := by
    rw [← Ψ.paramArray_thetaStar, hΨP]
  have hΦP : Φ.paramArray = typeIIIPlusParamArray (d := 4) 0 s h 0 sstar hstar τ :=
    hiso.paramArray_eq.trans hΨP
  refine ⟨A, Φ, hθs ▸ hΦ, by decide, by decide, by rw [ringChar.eq_zero]; decide,
    Φ.isAdmissible_paramArray, hΦP⟩

/-- Intended-domain non-vacuity witness over $\mathbb{Q}$ ($d = 4$) realizing the third
type-$\mathrm{III}^+$ compatibility branch ($s = 1$, $h = 1$, $s^* = 10$, $h^* = 1$, $\tau = 2$,
$s' = 2$, $h' = 1$, $\tau' = 1$) with reduced Leonard systems on $\mathbb{Q}^5$ whose companion
$K = A - B$ is diagonal, non-scalar, and distinct from $0$ and $A - A^\vee$. -/
theorem exists_nontrivial_typeIIIPlus_companion_sol3 :
    ∃ (θstar : Fin 5 → ℚ) (A B : Matrix (Fin 5) (Fin 5) ℚ)
        (Φ Φ' : LeonardSys ℚ (Fin 5 → ℚ) 4),
      IsOmegaLeonardSys θstar A Φ ∧ IsOmegaLeonardSys θstar B Φ' ∧
        IsLeonardSysTypeIIIPlusBasicSeq Φ 0 1 1 0 10 1 2 ∧
        IsLeonardSysTypeIIIPlusBasicSeq Φ' 0 2 1 0 10 1 1 ∧
        IsTypeIIIPlusReduced Φ ∧ IsTypeIIIPlusReduced Φ' ∧
        IsOmegaCompatible θstar A B ∧
        (A - B) 0 0 = -1 ∧ (A - B) (Fin.last 4) (Fin.last 4) = -15 / 23 ∧
        A ≠ B ∧ B ≠ bondPartner A ∧
        ∀ ζ : ℚ, A - B ≠ ζ • (1 : Matrix (Fin 5) (Fin 5) ℚ) := by
  have hc : ringChar ℚ ≠ 2 := by simp
  have hAdm : (typeIIIPlusParamArray (d := 4) (0 : ℚ) 1 1 0 10 1 2).IsAdmissible := by
    rw [isAdmissible_typeIIIPlusParamArray_iff (by decide) (by decide) hc]
    refine ⟨Or.inl (by simp), ⟨one_ne_zero, one_ne_zero⟩,
      fun m hm hm1 hm2 h0 ↦ ?_, fun m hm hm1 hm2 h0 ↦ ?_,
      fun i hi1 hi4 _ h0 ↦ ?_, fun i hi1 hi4 _ h0 ↦ ?_,
      fun i hi1 hi4 _ h0 ↦ ?_, fun i hi1 hi4 _ h0 ↦ ?_⟩
    · rcases hm with ⟨u, rfl⟩
      rcases (by omega : u = -2 ∨ u = -1 ∨ u = 0 ∨ u = 1) with rfl | rfl | rfl | rfl <;>
        norm_num at h0
    · rcases hm with ⟨u, rfl⟩
      rcases (by omega : u = -2 ∨ u = -1 ∨ u = 0 ∨ u = 1) with rfl | rfl | rfl | rfl <;>
        norm_num at h0
    · interval_cases i <;> norm_num at h0
    · interval_cases i <;> norm_num at h0
    · interval_cases i <;> norm_num at h0
    · interval_cases i <;> norm_num at h0
  have hAdm' : (typeIIIPlusParamArray (d := 4) (0 : ℚ) 2 1 0 10 1 1).IsAdmissible := by
    rw [isAdmissible_typeIIIPlusParamArray_iff (by decide) (by decide) hc]
    refine ⟨Or.inl (by simp), ⟨one_ne_zero, one_ne_zero⟩,
      fun m hm hm1 hm2 h0 ↦ ?_, fun m hm hm1 hm2 h0 ↦ ?_,
      fun i hi1 hi4 _ h0 ↦ ?_, fun i hi1 hi4 _ h0 ↦ ?_,
      fun i hi1 hi4 _ h0 ↦ ?_, fun i hi1 hi4 _ h0 ↦ ?_⟩
    · rcases hm with ⟨u, rfl⟩
      rcases (by omega : u = -2 ∨ u = -1 ∨ u = 0 ∨ u = 1) with rfl | rfl | rfl | rfl <;>
        norm_num at h0
    · rcases hm with ⟨u, rfl⟩
      rcases (by omega : u = -2 ∨ u = -1 ∨ u = 0 ∨ u = 1) with rfl | rfl | rfl | rfl <;>
        norm_num at h0
    · interval_cases i <;> norm_num at h0
    · interval_cases i <;> norm_num at h0
    · interval_cases i <;> norm_num at h0
    · interval_cases i <;> norm_num at h0
  obtain ⟨A, Φ, hΦ, hb⟩ := omega_of_admissible_typeIIIPlus_rat hAdm
  obtain ⟨B, Φ', hΦ', hb'⟩ := omega_of_admissible_typeIIIPlus_rat hAdm'
  have hθs_eq :
      (typeIIIPlusParamArray (d := 4) (0 : ℚ) 2 1 0 10 1 1).thetaStar =
        (typeIIIPlusParamArray (d := 4) (0 : ℚ) 1 1 0 10 1 2).thetaStar := rfl
  rw [hθs_eq] at hΦ'
  have hsol : (2 : ℚ) = 2 / 1 ∧ (1 : ℚ) = 1 * 1 ∧ (1 : ℚ) ^ 2 = 1 ^ 2 := by norm_num
  rcases companion_diag_typeIIIPlus_of_sol3 hΦ hΦ' hb hb' hsol with ⟨hcomp, _, _, h0, hi⟩
  have h00 : (A - B) 0 0 = -1 := by rw [h0]; norm_num
  have h44 : (A - B) (Fin.last 4) (Fin.last 4) = -15 / 23 := by
    have hlast := hi (Fin.last 4) (by decide)
    have hev : Even ((Fin.last 4 : Fin 5) : ℕ) := by decide
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hev h] at hlast
    rw [hlast]
    norm_num
  have hAB : A ≠ B := fun hEq ↦ by
    have : (A - B) 0 0 = 0 := by rw [hEq, sub_self]; rfl
    linarith
  have hBbond : B ≠ bondPartner A := fun hEq ↦ by
    have hA0 : A 0 0 = 29 / 17 := by
      rw [hΦ.diag_eq_interA 0, hb.interA_zero]; norm_num
    have hsub : (A - B) 0 0 = 2 * A 0 0 := by
      rw [hEq]
      exact ((isBonded_iff_sub_isDiag_and_diag_eq_of_mem_omegaSet hΦ.mem_omegaSet
        (bondPartner_mem_omegaSet hΦ.mem_omegaSet)).mp
        (isBonded_bondPartner hΦ.mem_omegaSet.1.isIrredTridiagonal)).2 0
    linarith
  have hnonscalar : ∀ ζ : ℚ, A - B ≠ ζ • (1 : Matrix (Fin 5) (Fin 5) ℚ) := fun ζ hEq ↦ by
    have e0 := congr_fun (congr_fun hEq 0) 0
    have e4 := congr_fun (congr_fun hEq (Fin.last 4)) (Fin.last 4)
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at e0 e4
    rw [h00] at e0; rw [h44] at e4
    linarith
  exact ⟨(typeIIIPlusParamArray (d := 4) (0 : ℚ) 1 1 0 10 1 2).thetaStar, A, B, Φ, Φ',
    hΦ, hΦ', hb, hb', ⟨1, 1, 10, 1, 2, hb⟩, ⟨2, 1, 10, 1, 1, hb'⟩,
    hcomp, h00, h44, hAB, hBbond, hnonscalar⟩

/-- Intended-domain non-vacuity witness over $\mathbb{Q}$ ($d = 4$) realizing the fourth
type-$\mathrm{III}^+$ compatibility branch ($s = 1$, $h = 1$, $s^* = 10$, $h^* = 1$, $\tau = 2$,
$s' = -2$, $h' = -1$, $\tau' = -1$) via the bond partner, with companion $K = A - B$ distinct
from $0$, $A - A^\vee$, and all scalar multiples of $I$. -/
theorem exists_nontrivial_typeIIIPlus_companion_sol4 :
    ∃ (θstar : Fin 5 → ℚ) (A B : Matrix (Fin 5) (Fin 5) ℚ)
        (Φ Φ' : LeonardSys ℚ (Fin 5 → ℚ) 4),
      IsOmegaLeonardSys θstar A Φ ∧ IsOmegaLeonardSys θstar B Φ' ∧
        IsLeonardSysTypeIIIPlusBasicSeq Φ 0 1 1 0 10 1 2 ∧
        IsLeonardSysTypeIIIPlusBasicSeq Φ' 0 (-2) (-1) 0 10 1 (-1) ∧
        IsTypeIIIPlusReduced Φ ∧ IsTypeIIIPlusReduced Φ' ∧
        IsOmegaCompatible θstar A B ∧
        (A - B) 0 0 = 75 / 17 ∧ (A - B) (Fin.last 4) (Fin.last 4) = 3 ∧
        A ≠ B ∧ B ≠ bondPartner A ∧
        ∀ ζ : ℚ, A - B ≠ ζ • (1 : Matrix (Fin 5) (Fin 5) ℚ) := by
  obtain ⟨θstar, A, B, Φ, Φ', hΦ, hΦ', hb, hb', hred, -, -, -, -, -, -, -⟩ :=
    exists_nontrivial_typeIIIPlus_companion_sol3
  have hb'' : IsLeonardSysTypeIIIPlusBasicSeq (leonardSysBondPartner Φ')
      0 (-2) (-1) 0 10 1 (-1) := by
    have h := hb'.bondPartner
    norm_num at h
    exact h
  have hsol : (-2 : ℚ) = -(2 : ℚ) / 1 ∧ (-1 : ℚ) = -(1 : ℚ) * 1 ∧
      (-1 : ℚ) ^ 2 = (1 : ℚ) ^ 2 := by norm_num
  rcases companion_diag_typeIIIPlus_of_sol4 hΦ hΦ'.bondPartner hb hb'' hsol with
    ⟨hcomp, _, _, hi, hlast⟩
  have h00 : (A - bondPartner B) 0 0 = 75 / 17 := by
    have hi0 := hi 0 (by decide)
    have hev : Even ((0 : Fin 5) : ℕ) := by decide
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hev h] at hi0
    rw [hi0]
    norm_num
  have h44 : (A - bondPartner B) (Fin.last 4) (Fin.last 4) = 3 := by rw [hlast]; norm_num
  have hAB : A ≠ bondPartner B := fun hEq ↦ by
    have : (A - bondPartner B) 0 0 = 0 := by rw [hEq, sub_self]; rfl
    linarith
  have hBbond : bondPartner B ≠ bondPartner A := fun hEq ↦ by
    have hA0 : A 0 0 = 29 / 17 := by
      rw [hΦ.diag_eq_interA 0, hb.interA_zero]; norm_num
    have hsub : (A - bondPartner B) 0 0 = 2 * A 0 0 := by
      rw [hEq]
      exact ((isBonded_iff_sub_isDiag_and_diag_eq_of_mem_omegaSet hΦ.mem_omegaSet
        (bondPartner_mem_omegaSet hΦ.mem_omegaSet)).mp
        (isBonded_bondPartner hΦ.mem_omegaSet.1.isIrredTridiagonal)).2 0
    linarith
  have hnonscalar : ∀ ζ : ℚ, A - bondPartner B ≠ ζ • (1 : Matrix (Fin 5) (Fin 5) ℚ) :=
    fun ζ hEq ↦ by
      have e0 := congr_fun (congr_fun hEq 0) 0
      have e4 := congr_fun (congr_fun hEq (Fin.last 4)) (Fin.last 4)
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at e0 e4
      rw [h00] at e0; rw [h44] at e4
      linarith
  exact ⟨θstar, A, bondPartner B, Φ, leonardSysBondPartner Φ',
    hΦ, hΦ'.bondPartner, hb, hb'', hred, ⟨-2, -1, 10, 1, -1, hb''⟩,
    hcomp, h00, h44, hAB, hBbond, hnonscalar⟩

end NonVacuityWitnesses

end Papers.arxiv_2112_13326
