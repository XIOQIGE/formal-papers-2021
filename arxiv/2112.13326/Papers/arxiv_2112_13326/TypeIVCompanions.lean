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

public import Papers.arxiv_2112_13326.TypeIVParam

import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Compatibility and Companions for Leonard Pairs of Type IV

Formalization of Sections 29 and 30 of Kazumasa Nomura and Paul Terwilliger, *Compatibility and
companions for Leonard pairs* (`arXiv:2112.13326v1`), under standard Lean axioms:

1. **Basic-sequence characterization of compatibility for type $\mathrm{IV}$**: for matrices
   $A, B \in \Omega(\theta^*)$ of diameter $d = 3$ with associated type-$\mathrm{IV}$ Leonard
   systems $\Phi, \Phi'$ and basic sequences $(\delta, h, s, \delta^*, h^*, s^*, r)$ and
   $(\delta', h', s', \delta^*, h^*, s^*, r')$, compatibility in $\Omega(\theta^*)$ is equivalent
   to the three polynomial equations $h = h'$, $s(1 + s + s^*) = s'(1 + s' + s^*)$, and
   $r(r + s + s s^*) = r'(r' + s' + s' s^*)$.
2. **Complete solution of the type-$\mathrm{IV}$ compatibility equations and scalar-shift
   analysis**: over any field of characteristic $2$ (with $r' \neq 0$ and $s^* + 1 \neq 0$), the
   three compatibility equations hold if and only if either
   $h' = h \wedge s' = s \wedge (r' = r \vee r' = r + s + s s^*)$ or
   $h' = h \wedge s' = 1 + s + s^* \wedge
   \frac{r + r'}{1 + s^*} + \frac{r'(1 + s^*)}{r + r'} = s \wedge r' + r \neq 0$. The first branch
   holds if and only if $B = A + \zeta I$ for some $\zeta \in F$, with $\zeta = \delta' - \delta$
   when $r' = r$ and $\zeta = \delta' - \delta + h s$ when $r' = r + s + s s^*$.
3. **Intersection numbers $a_0, a_1, a_2, a_3$ and companions $K = A - B$ for
   type $\mathrm{IV}$**: closed-form expressions for the diagonal intersection numbers of any
   type-$\mathrm{IV}$ Leonard system in terms of its basic sequence, explicit diagonal entries of
   the non-scalar companion $K = A - B$ in the second compatibility branch, and an explicit
   non-vacuity witness over $\overline{\mathbb{F}_2}$ realizing the non-scalar
   type-$\mathrm{IV}$ companion branch.

## Main declarations

- `exists_isLeonardSysTypeIVBasicSeq_of_isOmegaLeonardSys`,
  `IsLeonardSysTypeIVBasicSeq.star_eq_of_isOmegaLeonardSys`.
- `invVal_eq_iff_typeIV`, `splitSeq_zero_mul_sub_typeIV`, `splitSeq_two_mul_sub_typeIV`,
  `isOmegaCompatible_iff_typeIV`.
- `typeIV_compat_eqns_iff`, `typeIV_compat_eqns_iff_of_basicSeq`,
  `isOmegaCompatible_iff_sol_typeIV`.
- `eq_add_sub_smul_one_of_typeIV_sol1_left`,
  `eq_add_sub_add_mul_smul_one_of_typeIV_sol1_right`,
  `typeIV_sol1_iff_exists_eq_add_smul_one`, `companion_eq_of_typeIV_sol1_disj`,
  `companion_eq_of_typeIV_sol1_ite`, `exists_counterexample_type4_sol1_shift`.
- `IsLeonardSysTypeIVBasicSeq.interA_zero`, `IsLeonardSysTypeIVBasicSeq.interA_one`,
  `IsLeonardSysTypeIVBasicSeq.interA_two`, `IsLeonardSysTypeIVBasicSeq.interA_three`,
  `IsLeonardSysTypeIVBasicSeq.interA_apply`.
- `companion_diag_typeIV_of_sol3`, `nonscalar_companion_of_typeIV_sol3`,
  `companion_classification_typeIV`, `exists_nontrivial_typeIV_companion`.

## Source correspondence

- `main.tex` (`arXiv:2112.13326v1`), Section 29
  (`\label{sec:characterizetype4}`, lines 5846–5965):
  - Standing observation that $\Phi'$ has type $\mathrm{IV}$ with shared $(\delta^*, h^*, s^*)$
    (lines 5856–5864): `exists_isLeonardSysTypeIVBasicSeq_of_isOmegaLeonardSys`,
    `IsLeonardSysTypeIVBasicSeq.star_eq_of_isOmegaLeonardSys`.
  - `\label{thm:type4main}` (lines 5866–5905): `invVal_eq_iff_typeIV`,
    `splitSeq_zero_mul_sub_typeIV`, `splitSeq_two_mul_sub_typeIV`,
    `isOmegaCompatible_iff_typeIV`.
  - `\label{thm:type4sol}` (lines 5910–5958): `typeIV_compat_eqns_iff`,
    `typeIV_compat_eqns_iff_of_basicSeq`, `isOmegaCompatible_iff_sol_typeIV`.
  - Scalar-shift comment below `\label{thm:type4sol}` (lines 5960–5964):
    `typeIV_sol1_iff_exists_eq_add_smul_one`, `eq_add_sub_smul_one_of_typeIV_sol1_left`,
    `eq_add_sub_add_mul_smul_one_of_typeIV_sol1_right`, `companion_eq_of_typeIV_sol1_disj`,
    `companion_eq_of_typeIV_sol1_ite`, `exists_counterexample_type4_sol1_shift`.
- `main.tex` (`arXiv:2112.13326v1`), Section 30
  (`\label{sec:companiontype4}`, lines 5985–6028):
  - Companion in branch `\eqref{eq:type4sol1}` (lines 6004–6007):
    `companion_eq_of_typeIV_sol1_disj`, `companion_eq_of_typeIV_sol1_ite`.
  - `\label{thm:type4K}` (lines 6010–6027): `IsLeonardSysTypeIVBasicSeq.interA_zero`,
    `IsLeonardSysTypeIVBasicSeq.interA_one`, `IsLeonardSysTypeIVBasicSeq.interA_two`,
    `IsLeonardSysTypeIVBasicSeq.interA_three`, `IsLeonardSysTypeIVBasicSeq.interA_apply`,
    `companion_diag_typeIV_of_sol3`, `nonscalar_companion_of_typeIV_sol3`,
    `companion_classification_typeIV`, `exists_nontrivial_typeIV_companion`.

## Formalization notes

1. **Scalar shift $\zeta$ under `\eqref{eq:type4sol1}` (`arXiv:2112.13326v1`, Section 29,
   line 5963, and Section 30, lines 6004–6007)**:
   Lines 5961–5962 state correctly that `\eqref{eq:type4sol1}`
   ($h' = h$, $s' = s$, and either $r' = r$ or $r' = r + s + s s^*$) holds if and only if
   $B = A + \zeta I$ for some $\zeta \in F$ (`typeIV_sol1_iff_exists_eq_add_smul_one`). Line 5963
   then asserts that $\zeta = \delta' - \delta$ in this case, and lines 6006–6007 deduce
   $B = A + (\delta' - \delta) I$ and $K = (\delta - \delta') I$ whenever `\eqref{eq:type4sol1}`
   holds. While $\zeta = \delta' - \delta$ holds in the first subcase $r' = r$
   (`eq_add_sub_smul_one_of_typeIV_sol1_left`), in the second subcase $r' = r + s + s s^*$ the
   system $\Phi'$ is an affine scalar shift of $\Phi^\Downarrow$, whose initial eigenvalue is
   $\theta_3 = \delta + h s$ rather than $\delta$ (`IsLeonardSysTypeIVBasicSeq.ddown`). Because
   $\mathrm{char}(F) = 2$ and $h s \neq 0$, the second subcase always
   satisfies $B = A + (\delta' - \delta + h s) I$ and $K = (\delta - \delta' + h s) I$, with
   $B \neq A + (\delta' - \delta) I$ and $K \neq (\delta - \delta') I$
   (`eq_add_sub_add_mul_smul_one_of_typeIV_sol1_right`). In particular, taking $B = A$ and
   $\Phi' = \Phi^\Downarrow$ over $\overline{\mathbb{F}_2}$ gives $\delta' = \delta + h s \neq
   \delta$ and $K = 0 \neq (\delta - \delta') I$ (`exists_counterexample_type4_sol1_shift`).
-/

@[expose] public section

namespace Papers.arxiv_2112_13326

open Matrix Module.End Polynomial

private lemma two_eq_zero_of_ringChar_two {F : Type*} [Field F] (hc : ringChar F = 2) :
    (2 : F) = 0 := by
  have : CharP F 2 := hc ▸ ringChar.charP F
  exact CharTwo.two_eq_zero

section CompatibilityTypeIV

variable {F : Type*} [Field F]

/-- If $A, B \in \Omega(\theta^*)$ have associated Leonard systems $\Phi, \Phi'$ on $F^4$ via
`IsOmegaLeonardSys` and $\Phi$ has type-$\mathrm{IV}$ basic sequence
$(\delta, h, s, \delta^*, h^*, s^*, r)$, then $\Phi'$ also admits a type-$\mathrm{IV}$ basic
sequence $(\delta', h', s', \delta^*, h^*, s^*, r')$ sharing $(\delta^*, h^*, s^*)$. -/
theorem exists_isLeonardSysTypeIVBasicSeq_of_isOmegaLeonardSys
    {θstar : Fin 4 → F} {A B : Matrix (Fin 4) (Fin 4) F}
    {Φ Φ' : LeonardSys F (Fin 4 → F) 3}
    {δ h s δstar hstar sstar r : F}
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ')
    (hb : IsLeonardSysTypeIVBasicSeq Φ δ h s δstar hstar sstar r) :
    ∃ δ' h' s' r' : F, IsLeonardSysTypeIVBasicSeq Φ' δ' h' s' δstar hstar sstar r' :=
  hb.exists_of_thetaStar_eq (hΦ'.thetaStar_eq.trans hΦ.thetaStar_eq.symm)

/-- Any two type-$\mathrm{IV}$ Leonard systems associated with matrices in $\Omega(\theta^*)$ via
`IsOmegaLeonardSys` have identical dual basic variables $(\delta^*, h^*, s^*)$. -/
theorem IsLeonardSysTypeIVBasicSeq.star_eq_of_isOmegaLeonardSys
    {θstar : Fin 4 → F} {A B : Matrix (Fin 4) (Fin 4) F}
    {Φ Φ' : LeonardSys F (Fin 4 → F) 3}
    {δ h s δstar hstar sstar r δ' h' s' δstar' hstar' sstar' r' : F}
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ')
    (hb : IsLeonardSysTypeIVBasicSeq Φ δ h s δstar hstar sstar r)
    (hb' : IsLeonardSysTypeIVBasicSeq Φ' δ' h' s' δstar' hstar' sstar' r') :
    δstar' = δstar ∧ hstar' = hstar ∧ sstar' = sstar :=
  hb.star_eq_of_thetaStar_eq hb' (hΦ'.thetaStar_eq.trans hΦ.thetaStar_eq.symm)

/-- For type-$\mathrm{IV}$ Leonard systems $\Phi, \Phi'$ with basic variables $h, h'$, equality of
invariant values $\kappa = \kappa'$ holds if and only if $h = h'$. -/
theorem invVal_eq_iff_typeIV {V V' : Type*} [AddCommGroup V] [Module F V]
    [AddCommGroup V'] [Module F V']
    {Φ : LeonardSys F V 3} {Φ' : LeonardSys F V' 3}
    {δ h s δstar hstar sstar r δ' h' s' δstar' hstar' sstar' r' : F}
    (hb : IsLeonardSysTypeIVBasicSeq Φ δ h s δstar hstar sstar r)
    (hb' : IsLeonardSysTypeIVBasicSeq Φ' δ' h' s' δstar' hstar' sstar' r') :
    Φ.invVal (le_refl 3) = Φ'.invVal (le_refl 3) ↔ h = h' := by
  have h2 : (2 : F) = 0 := hb.two_eq_zero
  rw [hb.invVal_eq, hb'.invVal_eq]
  refine ⟨fun hsq ↦ sub_eq_zero.mp (by_contra fun hne ↦ pow_ne_zero 2 hne ?_),
    fun heq ↦ heq ▸ rfl⟩
  linear_combination hsq + (h' ^ 2 - h * h') * h2

/-- For type-$\mathrm{IV}$ Leonard systems $\Phi, \Phi'$ sharing $h^*$ and satisfying $h = h'$,
$\varphi_1 \phi_1 - \varphi'_1 \phi'_1 =
h^2 h^{*2} (r(r + s + s s^*) - r'(r' + s' + s' s^*))$. -/
theorem splitSeq_zero_mul_sub_typeIV {V V' : Type*} [AddCommGroup V] [Module F V]
    [AddCommGroup V'] [Module F V']
    {Φ : LeonardSys F V 3} {Φ' : LeonardSys F V' 3}
    {δ h s δstar hstar sstar r δ' h' s' δstar' sstar' r' : F}
    (hb : IsLeonardSysTypeIVBasicSeq Φ δ h s δstar hstar sstar r)
    (hb' : IsLeonardSysTypeIVBasicSeq Φ' δ' h' s' δstar' hstar sstar' r')
    (hh : h = h') :
    Φ.firstSplitSeq 0 * Φ.secondSplitSeq 0 - Φ'.firstSplitSeq 0 * Φ'.secondSplitSeq 0 =
      h ^ 2 * hstar ^ 2 * (r * (r + s + s * sstar) - r' * (r' + s' + s' * sstar')) := by
  rw [hb.firstSplitSeq_apply.1, hb.secondSplitSeq_apply.1,
    hb'.firstSplitSeq_apply.1, hb'.secondSplitSeq_apply.1, ← hh]
  ring

/-- For type-$\mathrm{IV}$ Leonard systems $\Phi, \Phi'$ sharing $(h^*, s^*)$ and satisfying
$h = h'$, $\varphi_3 \phi_3 - \varphi'_3 \phi'_3 =
h^2 h^{*2} ((r + s + s^*)(r + s^* + s s^*) - (r' + s' + s^*)(r' + s^* + s' s^*))$. -/
theorem splitSeq_two_mul_sub_typeIV {V V' : Type*} [AddCommGroup V] [Module F V]
    [AddCommGroup V'] [Module F V']
    {Φ : LeonardSys F V 3} {Φ' : LeonardSys F V' 3}
    {δ h s δstar hstar sstar r δ' h' s' δstar' r' : F}
    (hb : IsLeonardSysTypeIVBasicSeq Φ δ h s δstar hstar sstar r)
    (hb' : IsLeonardSysTypeIVBasicSeq Φ' δ' h' s' δstar' hstar sstar r')
    (hh : h = h') :
    Φ.firstSplitSeq 2 * Φ.secondSplitSeq 2 - Φ'.firstSplitSeq 2 * Φ'.secondSplitSeq 2 =
      h ^ 2 * hstar ^ 2 *
        ((r + s + sstar) * (r + sstar + s * sstar) -
          (r' + s' + sstar) * (r' + sstar + s' * sstar)) := by
  rw [hb.firstSplitSeq_apply.2.2, hb.secondSplitSeq_apply.2.2,
    hb'.firstSplitSeq_apply.2.2, hb'.secondSplitSeq_apply.2.2, ← hh]
  ring

/-- Characterization of compatibility in $\Omega(\theta^*)$ for type-$\mathrm{IV}$ Leonard systems
in terms of their basic sequences $(\delta, h, s, \delta^*, h^*, s^*, r)$ and
$(\delta', h', s', \delta^*, h^*, s^*, r')$: $A$ and $B$ are compatible if and only if $h = h'$,
$s(1 + s + s^*) = s'(1 + s' + s^*)$, and $r(r + s + s s^*) = r'(r' + s' + s' s^*)$. -/
theorem isOmegaCompatible_iff_typeIV
    {θstar : Fin 4 → F} {A B : Matrix (Fin 4) (Fin 4) F}
    {Φ Φ' : LeonardSys F (Fin 4 → F) 3}
    {δ h s δstar hstar sstar r δ' h' s' r' : F}
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ')
    (hb : IsLeonardSysTypeIVBasicSeq Φ δ h s δstar hstar sstar r)
    (hb' : IsLeonardSysTypeIVBasicSeq Φ' δ' h' s' δstar hstar sstar r') :
    IsOmegaCompatible θstar A B ↔
      h = h' ∧
        s * (1 + s + sstar) = s' * (1 + s' + sstar) ∧
        r * (r + s + s * sstar) = r' * (r' + s' + s' * sstar) := by
  have h2 : (2 : F) = 0 := hb.two_eq_zero
  have hhsq : h ^ 2 * hstar ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hb.h_ne_zero) (pow_ne_zero 2 hb.hstar_ne_zero)
  rw [isOmegaCompatible_iff_invVal_and_endpoints_typeIV hΦ hΦ' hb.hasLeonardSysType,
    invVal_eq_iff_typeIV hb hb']
  refine and_congr_right fun hh ↦ ?_
  have h0_iff :
      Φ.firstSplitSeq 0 * Φ.secondSplitSeq 0 = Φ'.firstSplitSeq 0 * Φ'.secondSplitSeq 0 ↔
        r * (r + s + s * sstar) = r' * (r' + s' + s' * sstar) := by
    rw [← sub_eq_zero, splitSeq_zero_mul_sub_typeIV hb hb' hh, mul_eq_zero,
      or_iff_right hhsq, sub_eq_zero]
  have h2_id : ∀ x y : F,
      (x + y + sstar) * (x + sstar + y * sstar) =
        x * (x + y + y * sstar) + sstar * (y * (1 + y + sstar)) + sstar ^ 2 := fun x y ↦ by
    linear_combination x * sstar * h2
  rw [h0_iff]
  constructor
  · rintro ⟨hr_eq, hsp2⟩
    have hdiff : (r + s + sstar) * (r + sstar + s * sstar) -
        (r' + s' + sstar) * (r' + sstar + s' * sstar) = 0 := by
      have hm := splitSeq_two_mul_sub_typeIV hb hb' hh
      rw [sub_eq_zero.mpr hsp2, eq_comm, mul_eq_zero] at hm
      exact hm.resolve_left hhsq
    rw [h2_id r s, h2_id r' s', hr_eq] at hdiff
    have hss : sstar * (s * (1 + s + sstar) - s' * (1 + s' + sstar)) = 0 := by
      linear_combination hdiff
    exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hss).resolve_left hb.sstar_ne_zero), hr_eq⟩
  · rintro ⟨hs_eq, hr_eq⟩
    refine ⟨hr_eq, sub_eq_zero.mp ?_⟩
    rw [splitSeq_two_mul_sub_typeIV hb hb' hh, h2_id r s, h2_id r' s', hr_eq, hs_eq]
    ring

end CompatibilityTypeIV

section CompatibilitySolutionsAndShifts

variable {F : Type*} [Field F]

/-- Over a field of characteristic $2$ with $r' \neq 0$ and $s^* + 1 \neq 0$, the compatibility
system $h = h'$, $s(1 + s + s^*) = s'(1 + s' + s^*)$, and
$r(r + s + s s^*) = r'(r' + s' + s' s^*)$ holds if and only if either
$h' = h \wedge s' = s \wedge (r' = r \vee r' = r + s + s s^*)$ or
$h' = h \wedge s' = 1 + s + s^* \wedge
\frac{r + r'}{1 + s^*} + \frac{r'(1 + s^*)}{r + r'} = s \wedge r' + r \neq 0$. -/
theorem typeIV_compat_eqns_iff (hc : ringChar F = 2) {h h' s s' sstar r r' : F}
    (hr' : r' ≠ 0) (hsstar1 : sstar + 1 ≠ 0) :
    (h = h' ∧
      s * (1 + s + sstar) = s' * (1 + s' + sstar) ∧
      r * (r + s + s * sstar) = r' * (r' + s' + s' * sstar)) ↔
      (h' = h ∧ s' = s ∧ (r' = r ∨ r' = r + s + s * sstar)) ∨
        (h' = h ∧ s' = 1 + s + sstar ∧
          (r + r') / (1 + sstar) + r' * (1 + sstar) / (r + r') = s ∧ r' + r ≠ 0) := by
  have h2 : (2 : F) = 0 := two_eq_zero_of_ringChar_two hc
  have h1sstar : 1 + sstar ≠ 0 := by rwa [add_comm]
  constructor
  · rintro ⟨hh, hs_eq, hr_eq⟩
    have hs_fac : (s' - s) * (s' - (1 + s + sstar)) = 0 := by
      have hid : (s' - s) * (s' - (1 + s + sstar)) =
          s' * (1 + s' + sstar) - s * (1 + s + sstar) +
            2 * (s * (1 + s + sstar) - s' * s - s' * (1 + sstar)) := by ring
      rw [hid, ← hs_eq, sub_self, h2, zero_mul, add_zero]
    rcases mul_eq_zero.mp hs_fac with hs1 | hs2
    · have hs' : s' = s := sub_eq_zero.mp hs1
      left
      refine ⟨hh.symm, hs', ?_⟩
      rw [hs'] at hr_eq
      have hr_fac : (r' - r) * (r' - (r + s + s * sstar)) = 0 := by
        have hid : (r' - r) * (r' - (r + s + s * sstar)) =
            r' * (r' + s + s * sstar) - r * (r + s + s * sstar) +
              2 * (r * (r + s + s * sstar) - r' * r - r' * (s + s * sstar)) := by ring
        rw [hid, ← hr_eq, sub_self, h2, zero_mul, add_zero]
      rcases mul_eq_zero.mp hr_fac with hr1 | hr2
      · exact Or.inl (sub_eq_zero.mp hr1)
      · exact Or.inr (sub_eq_zero.mp hr2)
    · have hs' : s' = 1 + s + sstar := sub_eq_zero.mp hs2
      right
      rw [hs'] at hr_eq
      have hquad :
          (r + r') ^ 2 - s * (r + r') * (1 + sstar) + r' * (1 + sstar) ^ 2 = 0 := by
        have hid : (r + r') ^ 2 - s * (r + r') * (1 + sstar) + r' * (1 + sstar) ^ 2 =
            r * (r + s + s * sstar) - r' * (r' + (1 + s + sstar) + (1 + s + sstar) * sstar) +
              2 * (r * r' + r' ^ 2 - r * s * (1 + sstar) + r' * (1 + sstar) ^ 2) := by ring
        rw [hid, ← hr_eq, sub_self, h2, zero_mul, add_zero]
      have hrr'_ne : r' + r ≠ 0 := fun hrr0 ↦ by
        have hsum0 : r + r' = 0 := by rwa [add_comm]
        rw [hsum0] at hquad
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
          zero_mul, sub_zero, zero_add] at hquad
        exact mul_ne_zero hr' (pow_ne_zero 2 h1sstar) hquad
      have hrr_ne : r + r' ≠ 0 := by rwa [add_comm]
      refine ⟨hh.symm, hs', ?_, hrr'_ne⟩
      have hprod : (r + r') * (1 + sstar) ≠ 0 := mul_ne_zero hrr_ne h1sstar
      have hadd_div :
          (r + r') / (1 + sstar) + r' * (1 + sstar) / (r + r') =
            ((r + r') ^ 2 + r' * (1 + sstar) ^ 2) / ((r + r') * (1 + sstar)) := by
        field_simp [hrr_ne, h1sstar]
      have hnum : (r + r') ^ 2 + r' * (1 + sstar) ^ 2 = s * ((r + r') * (1 + sstar)) := by
        linear_combination hquad
      rw [hadd_div, hnum, mul_div_cancel_right₀ s hprod]
  · rintro (⟨hh, hs', rfl | rfl⟩ | ⟨hh, hs', hfrac, hrr'_ne⟩)
    · exact ⟨hh.symm, hs' ▸ rfl, hs' ▸ rfl⟩
    · refine ⟨hh.symm, hs' ▸ rfl, ?_⟩
      rw [hs']
      have hid : r * (r + s + s * sstar) -
          (r + s + s * sstar) * ((r + s + s * sstar) + s + s * sstar) =
          -2 * (r + s + s * sstar) * (s + s * sstar) := by ring
      linear_combination -hid + -(r + s + s * sstar) * (s + s * sstar) * h2
    · refine ⟨hh.symm, ?_, ?_⟩
      · rw [hs']
        have hid : s * (1 + s + sstar) - (1 + s + sstar) * (1 + (1 + s + sstar) + sstar) =
            -2 * (1 + s + sstar) * (1 + sstar) := by ring
        linear_combination -hid + -(1 + s + sstar) * (1 + sstar) * h2
      · rw [hs', ← sub_eq_zero]
        have hrr_ne : r + r' ≠ 0 := by rwa [add_comm]
        have hadd_div :
            (r + r') / (1 + sstar) + r' * (1 + sstar) / (r + r') =
              ((r + r') ^ 2 + r' * (1 + sstar) ^ 2) / ((r + r') * (1 + sstar)) := by
          field_simp [hrr_ne, h1sstar]
        rw [hadd_div] at hfrac
        have hquad : (r + r') ^ 2 + r' * (1 + sstar) ^ 2 - s * ((r + r') * (1 + sstar)) = 0 :=
          sub_eq_zero.mpr ((div_eq_iff (mul_ne_zero hrr_ne h1sstar)).mp hfrac)
        have hid : r * (r + s + s * sstar) -
            r' * (r' + (1 + s + sstar) + (1 + s + sstar) * sstar) =
            ((r + r') ^ 2 + r' * (1 + sstar) ^ 2 - s * ((r + r') * (1 + sstar))) -
              2 * (r * r' + r' ^ 2 - r * s * (1 + sstar) + r' * (1 + sstar) ^ 2) := by ring
        rw [hid, hquad, h2, zero_mul, sub_zero]

/-- Specialization of `typeIV_compat_eqns_iff` to the basic sequences of two type-$\mathrm{IV}$
Leonard systems sharing $(\delta^*, h^*, s^*)$. -/
theorem typeIV_compat_eqns_iff_of_basicSeq {V V' : Type*} [AddCommGroup V] [Module F V]
    [AddCommGroup V'] [Module F V']
    {Φ : LeonardSys F V 3} {Φ' : LeonardSys F V' 3}
    {δ h s δstar hstar sstar r δ' h' s' r' : F}
    (hb : IsLeonardSysTypeIVBasicSeq Φ δ h s δstar hstar sstar r)
    (hb' : IsLeonardSysTypeIVBasicSeq Φ' δ' h' s' δstar hstar sstar r') :
    (h = h' ∧
      s * (1 + s + sstar) = s' * (1 + s' + sstar) ∧
      r * (r + s + s * sstar) = r' * (r' + s' + s' * sstar)) ↔
      (h' = h ∧ s' = s ∧ (r' = r ∨ r' = r + s + s * sstar)) ∨
        (h' = h ∧ s' = 1 + s + sstar ∧
          (r + r') / (1 + sstar) + r' * (1 + sstar) / (r + r') = s ∧ r' + r ≠ 0) :=
  typeIV_compat_eqns_iff hb.ringChar_eq_two hb'.r_ne_zero hb.sstar_add_one_ne_zero

/-- Explicit two-branch basic-sequence characterization of compatibility on $\Omega(\theta^*)$ for
type $\mathrm{IV}$. -/
theorem isOmegaCompatible_iff_sol_typeIV
    {θstar : Fin 4 → F} {A B : Matrix (Fin 4) (Fin 4) F}
    {Φ Φ' : LeonardSys F (Fin 4 → F) 3}
    {δ h s δstar hstar sstar r δ' h' s' r' : F}
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ')
    (hb : IsLeonardSysTypeIVBasicSeq Φ δ h s δstar hstar sstar r)
    (hb' : IsLeonardSysTypeIVBasicSeq Φ' δ' h' s' δstar hstar sstar r') :
    IsOmegaCompatible θstar A B ↔
      (h' = h ∧ s' = s ∧ (r' = r ∨ r' = r + s + s * sstar)) ∨
        (h' = h ∧ s' = 1 + s + sstar ∧
          (r + r') / (1 + sstar) + r' * (1 + sstar) / (r + r') = s ∧ r' + r ≠ 0) :=
  (isOmegaCompatible_iff_typeIV hΦ hΦ' hb hb').trans
    (typeIV_compat_eqns_iff_of_basicSeq hb hb')

/-- In the first scalar-shift subcase $h' = h$, $s' = s$, $r' = r$, the matrices satisfy
$B = A + (\delta' - \delta) I$ and $A - B = (\delta - \delta') I$. -/
theorem eq_add_sub_smul_one_of_typeIV_sol1_left
    {θstar : Fin 4 → F} {A B : Matrix (Fin 4) (Fin 4) F}
    {Φ Φ' : LeonardSys F (Fin 4 → F) 3}
    {δ h s δstar hstar sstar r δ' h' s' r' : F}
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ')
    (hb : IsLeonardSysTypeIVBasicSeq Φ δ h s δstar hstar sstar r)
    (hb' : IsLeonardSysTypeIVBasicSeq Φ' δ' h' s' δstar hstar sstar r')
    (hh : h' = h) (hs : s' = s) (hr : r' = r) :
    B = A + (δ' - δ) • 1 ∧ A - B = (δ - δ') • 1 := by
  rw [hh, hs, hr] at hb'
  let Ψ := Φ.affine 1 (δ' - δ) 1 0 one_ne_zero one_ne_zero
  have hΨ : IsOmegaLeonardSys θstar (A + (δ' - δ) • 1) Ψ := hΦ.add_smul_one (δ' - δ)
  have hbΨ : IsLeonardSysTypeIVBasicSeq Ψ δ' h s δstar hstar sstar r := by
    have hraw := hb.affine 1 (δ' - δ) 1 0 one_ne_zero one_ne_zero
    have hd : (1 : F) * δ + (δ' - δ) = δ' := by ring
    have hh1 : (1 : F) * h = h := one_mul h
    have hd1 : (1 : F) * δstar + 0 = δstar := by ring
    have hhs1 : (1 : F) * hstar = hstar := one_mul hstar
    rwa [hd, hh1, hd1, hhs1] at hraw
  have hpar : Ψ.paramArray = Φ'.paramArray := hbΨ.paramArray_eq.trans hb'.paramArray_eq.symm
  rcases (Ψ.isIsomorphic_iff_paramArray_eq Φ').mpr hpar with ⟨σ, hσA, hσAs, _, _⟩
  have hLPiso :
      IsLeonardPairIso (Matrix.toLin' (A + (δ' - δ) • 1)) (Matrix.toLin' (diagonal θstar))
        (Matrix.toLin' B) (Matrix.toLin' (diagonal θstar)) :=
    ⟨σ, (congrArg σ hΨ.A_eq.symm).trans (hσA.trans hΦ'.A_eq),
      (congrArg σ hΨ.Astar_eq.symm).trans (hσAs.trans hΦ'.Astar_eq)⟩
  have hB : B = A + (δ' - δ) • 1 :=
    ((isLeonardPairIso_toLin'_iff_eq_of_mem_omegaSet hΨ.mem_omegaSet hΦ'.mem_omegaSet).mp
      hLPiso).symm
  refine ⟨hB, ?_⟩
  rw [hB]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- In the second scalar-shift subcase $h' = h$, $s' = s$, $r' = r + s + s s^*$, $\Phi'$ is a
scalar shift of $\Phi^\Downarrow$, so $B = A + (\delta' - \delta + h s) I$,
$A - B = (\delta - \delta' + h s) I$, $B \neq A + (\delta' - \delta) I$, and
$A - B \neq (\delta - δ') I$. -/
theorem eq_add_sub_add_mul_smul_one_of_typeIV_sol1_right
    {θstar : Fin 4 → F} {A B : Matrix (Fin 4) (Fin 4) F}
    {Φ Φ' : LeonardSys F (Fin 4 → F) 3}
    {δ h s δstar hstar sstar r δ' h' s' r' : F}
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ')
    (hb : IsLeonardSysTypeIVBasicSeq Φ δ h s δstar hstar sstar r)
    (hb' : IsLeonardSysTypeIVBasicSeq Φ' δ' h' s' δstar hstar sstar r')
    (hh : h' = h) (hs : s' = s) (hr : r' = r + s + s * sstar) :
    B = A + (δ' - δ + h * s) • 1 ∧
      A - B = (δ - δ' + h * s) • 1 ∧
      B ≠ A + (δ' - δ) • 1 ∧
      A - B ≠ (δ - δ') • 1 := by
  have h2 : (2 : F) = 0 := hb.two_eq_zero
  have hhs : h * s ≠ 0 := mul_ne_zero hb.h_ne_zero hb.s_ne_zero
  rcases eq_add_sub_smul_one_of_typeIV_sol1_left hΦ.ddown hΦ' hb.ddown hb' hh hs hr with
    ⟨hB_raw, hK_raw⟩
  have hζ1 : δ' - (δ + h * s) = δ' - δ + h * s := by
    linear_combination -(h * s) * h2
  have hζ2 : δ + h * s - δ' = δ - δ' + h * s := by ring
  rw [hζ1] at hB_raw
  rw [hζ2] at hK_raw
  refine ⟨hB_raw, hK_raw, fun hbadB ↦ ?_, fun hbadK ↦ ?_⟩
  · have h00 := congr_fun (congr_fun (hB_raw.symm.trans hbadB) 0) 0
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one] at h00
    exact hhs (by linear_combination h00)
  · have h00 := congr_fun (congr_fun (hK_raw.symm.trans hbadK) 0) 0
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
    exact hhs (by linear_combination h00)

/-- For type-$\mathrm{IV}$ Leonard systems $\Phi, \Phi'$ associated with
$A, B \in \Omega(\theta^*)$ via `IsOmegaLeonardSys`, the first solution branch
$h' = h \wedge s' = s \wedge (r' = r \vee r' = r + s + s s^*)$ holds if and only if
$B = A + \zeta I$ for some $\zeta \in F$. -/
theorem typeIV_sol1_iff_exists_eq_add_smul_one
    {θstar : Fin 4 → F} {A B : Matrix (Fin 4) (Fin 4) F}
    {Φ Φ' : LeonardSys F (Fin 4 → F) 3}
    {δ h s δstar hstar sstar r δ' h' s' r' : F}
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ')
    (hb : IsLeonardSysTypeIVBasicSeq Φ δ h s δstar hstar sstar r)
    (hb' : IsLeonardSysTypeIVBasicSeq Φ' δ' h' s' δstar hstar sstar r') :
    (h' = h ∧ s' = s ∧ (r' = r ∨ r' = r + s + s * sstar)) ↔ ∃ ζ : F, B = A + ζ • 1 := by
  constructor
  · rintro ⟨hh, hs, hr | hr⟩
    · exact ⟨δ' - δ, (eq_add_sub_smul_one_of_typeIV_sol1_left hΦ hΦ' hb hb' hh hs hr).1⟩
    · exact ⟨δ' - δ + h * s,
        (eq_add_sub_add_mul_smul_one_of_typeIV_sol1_right hΦ hΦ' hb hb' hh hs hr).1⟩
  · rintro ⟨ζ, rfl⟩
    let Ψ := Φ.affine 1 ζ 1 0 one_ne_zero one_ne_zero
    have hΨ : IsOmegaLeonardSys θstar (A + ζ • 1) Ψ := hΦ.add_smul_one ζ
    have hbΨ : IsLeonardSysTypeIVBasicSeq Ψ (1 * δ + ζ) (1 * h) s
        (1 * δstar + 0) (1 * hstar) sstar r :=
      hb.affine 1 ζ 1 0 one_ne_zero one_ne_zero
    rcases hΨ.eq_or_eq_ddown hΦ' with rfl | rfl
    · rcases hbΨ.eq hb' with ⟨-, hh, hs, -, -, -, hr⟩
      exact ⟨hh.symm.trans (one_mul h), hs.symm, Or.inl hr.symm⟩
    · rcases hbΨ.ddown.eq hb' with ⟨-, hh, hs, -, -, -, hr⟩
      exact ⟨hh.symm.trans (one_mul h), hs.symm, Or.inr hr.symm⟩

/-- Complete disjunctive characterization of $B$ and the companion $K = A - B$ under the first
compatibility branch $h' = h \wedge s' = s \wedge (r' = r \vee r' = r + s + s s^*)$. -/
theorem companion_eq_of_typeIV_sol1_disj
    {θstar : Fin 4 → F} {A B : Matrix (Fin 4) (Fin 4) F}
    {Φ Φ' : LeonardSys F (Fin 4 → F) 3}
    {δ h s δstar hstar sstar r δ' h' s' r' : F}
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ')
    (hb : IsLeonardSysTypeIVBasicSeq Φ δ h s δstar hstar sstar r)
    (hb' : IsLeonardSysTypeIVBasicSeq Φ' δ' h' s' δstar hstar sstar r')
    (hsol1 : h' = h ∧ s' = s ∧ (r' = r ∨ r' = r + s + s * sstar)) :
    IsOmegaCompatible θstar A B ∧
      IsOmegaCompanion θstar A (A - B) ∧
      ((r' = r ∧ B = A + (δ' - δ) • 1 ∧ A - B = (δ - δ') • 1) ∨
        (r' = r + s + s * sstar ∧ r' ≠ r ∧
          B = A + (δ' - δ + h * s) • 1 ∧ A - B = (δ - δ' + h * s) • 1 ∧
          B ≠ A + (δ' - δ) • 1 ∧ A - B ≠ (δ - δ') • 1)) := by
  have hcomp : IsOmegaCompatible θstar A B :=
    (isOmegaCompatible_iff_sol_typeIV hΦ hΦ' hb hb').mpr (Or.inl hsol1)
  refine ⟨hcomp, hcomp.isOmegaCompanion_sub, ?_⟩
  rcases hsol1 with ⟨hh, hs, hr | hr⟩
  · rcases eq_add_sub_smul_one_of_typeIV_sol1_left hΦ hΦ' hb hb' hh hs hr with ⟨hB, hK⟩
    exact Or.inl ⟨hr, hB, hK⟩
  · rcases eq_add_sub_add_mul_smul_one_of_typeIV_sol1_right hΦ hΦ' hb hb' hh hs hr with
      ⟨hB, hK, hBne, hKne⟩
    have hr_ne : r' ≠ r := fun hrr ↦ by
      have hmul : s * (sstar + 1) = 0 := by linear_combination hrr - hr
      exact mul_ne_zero hb.s_ne_zero hb.sstar_add_one_ne_zero hmul
    exact Or.inr ⟨hr, hr_ne, hB, hK, hBne, hKne⟩

/-- Conditional `ite` formula for $B$ and $K = A - B$ under the first compatibility branch
$h' = h \wedge s' = s \wedge (r' = r \vee r' = r + s + s s^*)$. -/
theorem companion_eq_of_typeIV_sol1_ite
    {θstar : Fin 4 → F} {A B : Matrix (Fin 4) (Fin 4) F}
    {Φ Φ' : LeonardSys F (Fin 4 → F) 3}
    {δ h s δstar hstar sstar r δ' h' s' r' : F}
    [Decidable (r' = r)]
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ')
    (hb : IsLeonardSysTypeIVBasicSeq Φ δ h s δstar hstar sstar r)
    (hb' : IsLeonardSysTypeIVBasicSeq Φ' δ' h' s' δstar hstar sstar r')
    (hsol1 : h' = h ∧ s' = s ∧ (r' = r ∨ r' = r + s + s * sstar)) :
    B = A + (if r' = r then δ' - δ else δ' - δ + h * s) • 1 ∧
      A - B = (if r' = r then δ - δ' else δ - δ' + h * s) • 1 := by
  rcases (companion_eq_of_typeIV_sol1_disj hΦ hΦ' hb hb' hsol1).2.2 with
    ⟨hr, hB, hK⟩ | ⟨_, hr_ne, hB, hK, _, _⟩
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hr h,
      ite_eq_left_iff.mpr fun h ↦ absurd hr h]
    exact ⟨hB, hK⟩
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr_ne,
      ite_eq_right_iff.mpr fun h ↦ absurd h hr_ne]
    exact ⟨hB, hK⟩

/-- Counterexample over $\overline{\mathbb{F}_2}$ (`[Field F]`, `[IsAlgClosed F]`,
`ringChar F = 2`) exhibiting compatible matrices $A, B \in \Omega(\theta^*)$ with associated
type-$\mathrm{IV}$ Leonard systems $\Phi$ and $\Phi' = \Phi^\Downarrow$ whose basic sequences
satisfy $h' = h$, $s' = s$, and $r' = r + s + s s^*$, yet $B \neq A + (\delta' - \delta) I$ and
$A - B \neq (\delta - \delta') I$. -/
theorem exists_counterexample_type4_sol1_shift :
    ∃ (F : Type) (_ : Field F) (_ : IsAlgClosed F)
      (θstar : Fin 4 → F) (A B : Matrix (Fin 4) (Fin 4) F)
      (Φ Φ' : LeonardSys F (Fin 4 → F) 3)
      (δ h s δstar hstar sstar r δ' h' s' r' : F),
      ringChar F = 2 ∧
        IsOmegaLeonardSys θstar A Φ ∧
        IsOmegaLeonardSys θstar B Φ' ∧
        HasLeonardSysType Φ .typeIV ∧
        HasLeonardSysType Φ' .typeIV ∧
        IsLeonardSysTypeIVBasicSeq Φ δ h s δstar hstar sstar r ∧
        IsLeonardSysTypeIVBasicSeq Φ' δ' h' s' δstar hstar sstar r' ∧
        IsOmegaCompatible θstar A B ∧
        (h' = h ∧ s' = s ∧ (r' = r ∨ r' = r + s + s * sstar)) ∧
        B ≠ A + (δ' - δ) • 1 ∧
        A - B ≠ (δ - δ') • 1 := by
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
  have hsum1 : ω + ω + ω ≠ 0 := by
    have heq : ω + ω + ω = ω := by linear_combination ω * h2
    rw [heq]; exact hω0
  have hsum2 : ω + ω + ω * ω ≠ 0 := by
    have heq : ω + ω + ω * ω = ω + 1 := by linear_combination hω_eq - h2
    rw [heq]; exact hω1
  have hBP : IsTypeIVBasicSeq (typeIVParamArray (0 : K) 1 ω 0 1 ω ω) 0 1 ω 0 1 ω ω :=
    (isTypeIVBasicSeq_typeIVParamArray_iff hc 0 1 ω 0 1 ω ω).mpr
      ⟨one_ne_zero, hω0, hω1, one_ne_zero, hω0, hω1, hω0, hsum1, hsum2, hsum2⟩
  obtain ⟨Ψ, hΨP⟩ := hBP.isAdmissible.exists_leonardSys
  obtain ⟨A, Φ, hΦ, hiso⟩ := exists_isOmegaLeonardSys_isIsomorphic Ψ
  have hb : IsLeonardSysTypeIVBasicSeq Φ 0 1 ω 0 1 ω ω :=
    ⟨hc, Φ.isAdmissible_paramArray, hiso.paramArray_eq.trans hΨP⟩
  have hΦ' : IsOmegaLeonardSys Ψ.thetaStar A Φ.ddown := hΦ.ddown
  have hb' :
      IsLeonardSysTypeIVBasicSeq Φ.ddown (0 + 1 * ω) 1 ω 0 1 ω (ω + ω + ω * ω) := hb.ddown
  rcases eq_add_sub_add_mul_smul_one_of_typeIV_sol1_right hΦ hΦ' hb hb' rfl rfl rfl with
    ⟨_, _, hBne, hKne⟩
  exact ⟨K, inferInstance, inferInstance, Ψ.thetaStar, A, A, Φ, Φ.ddown,
    0, 1, ω, 0, 1, ω, ω, 0 + 1 * ω, 1, ω, ω + ω + ω * ω,
    hc, hΦ, hΦ', hb.hasLeonardSysType, hb'.hasLeonardSysType, hb, hb',
    isOmegaCompatible_self hΦ.mem_omegaSet, ⟨rfl, rfl, Or.inr rfl⟩, hBne, hKne⟩

end CompatibilitySolutionsAndShifts

section CompanionsTypeIV

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- Formula for the intersection number $a_0$ of a type-$\mathrm{IV}$ Leonard system in terms of
its basic sequence: $a_0 = \delta + \frac{h r}{s^* + 1}$. -/
theorem IsLeonardSysTypeIVBasicSeq.interA_zero {Φ : LeonardSys F V 3}
    {δ h s δstar hstar sstar r : F}
    (hb : IsLeonardSysTypeIVBasicSeq Φ δ h s δstar hstar sstar r) :
    Φ.interA 0 = δ + h * r / (sstar + 1) := by
  have h2 : (2 : F) = 0 := hb.two_eq_zero
  have heq := Φ.interA_zero_eq_theta_add (by decide)
  change Φ.interA 0 = Φ.theta 0 + Φ.firstSplitSeq 0 / (Φ.thetaStar 0 - Φ.thetaStar 1) at heq
  rw [heq, hb.theta_apply.1, hb.firstSplitSeq_apply.1,
    hb.thetaStar_apply.1, hb.thetaStar_apply.2.1]
  have hden : δstar - (δstar + hstar * (sstar + 1)) = hstar * (sstar + 1) := by
    linear_combination -(hstar * (sstar + 1)) * h2
  have hnum : h * hstar * r = hstar * (h * r) := by ring
  rw [hden, hnum, mul_div_mul_left (h * r) (sstar + 1) hb.hstar_ne_zero]

/-- Formula for the intersection number $a_1$ of a type-$\mathrm{IV}$ Leonard system in terms of
its basic sequence: $a_1 = \delta + h(s + 1) + \frac{h r}{s^* + 1} + \frac{h}{s^*}$. -/
theorem IsLeonardSysTypeIVBasicSeq.interA_one {Φ : LeonardSys F V 3}
    {δ h s δstar hstar sstar r : F}
    (hb : IsLeonardSysTypeIVBasicSeq Φ δ h s δstar hstar sstar r) :
    Φ.interA 1 = δ + h * (s + 1) + h * r / (sstar + 1) + h / sstar := by
  have heq := Φ.interA_eq_theta_add (i := 1) (by decide) (by decide)
  change Φ.interA 1 = Φ.theta 1 + Φ.firstSplitSeq 0 / (Φ.thetaStar 1 - Φ.thetaStar 0) +
    Φ.firstSplitSeq 1 / (Φ.thetaStar 1 - Φ.thetaStar 2) at heq
  rw [heq, hb.theta_apply.2.1, hb.firstSplitSeq_apply.1, hb.firstSplitSeq_apply.2.1,
    hb.thetaStar_apply.1, hb.thetaStar_apply.2.1, hb.thetaStar_apply.2.2.1]
  have hden1 : δstar + hstar * (sstar + 1) - δstar = hstar * (sstar + 1) := by ring
  have hnum1 : h * hstar * r = hstar * (h * r) := by ring
  have hden2 : δstar + hstar * (sstar + 1) - (δstar + hstar) = hstar * sstar := by ring
  have hnum2 : h * hstar = hstar * h := by ring
  rw [hden1, hnum1, mul_div_mul_left (h * r) (sstar + 1) hb.hstar_ne_zero,
    hden2, hnum2, mul_div_mul_left h sstar hb.hstar_ne_zero]

/-- Formula for the intersection number $a_2$ of a type-$\mathrm{IV}$ Leonard system in terms of
its basic sequence:
$a_2 = \delta + h + \frac{h}{s^*} + \frac{h(r + s + s^*)}{s^* + 1}$. -/
theorem IsLeonardSysTypeIVBasicSeq.interA_two {Φ : LeonardSys F V 3}
    {δ h s δstar hstar sstar r : F}
    (hb : IsLeonardSysTypeIVBasicSeq Φ δ h s δstar hstar sstar r) :
    Φ.interA 2 = δ + h + h / sstar + h * (r + s + sstar) / (sstar + 1) := by
  have h2 : (2 : F) = 0 := hb.two_eq_zero
  have heq := Φ.interA_eq_theta_add (i := 2) (by decide) (by decide)
  change Φ.interA 2 = Φ.theta 2 + Φ.firstSplitSeq 1 / (Φ.thetaStar 2 - Φ.thetaStar 1) +
    Φ.firstSplitSeq 2 / (Φ.thetaStar 2 - Φ.thetaStar 3) at heq
  rw [heq, hb.theta_apply.2.2.1, hb.firstSplitSeq_apply.2.1, hb.firstSplitSeq_apply.2.2,
    hb.thetaStar_apply.2.1, hb.thetaStar_apply.2.2.1, hb.thetaStar_apply.2.2.2]
  have hden1 : δstar + hstar - (δstar + hstar * (sstar + 1)) = hstar * sstar := by
    linear_combination -(hstar * sstar) * h2
  have hnum1 : h * hstar = hstar * h := by ring
  have hden2 : δstar + hstar - (δstar + hstar * sstar) = hstar * (sstar + 1) := by
    linear_combination -(hstar * sstar) * h2
  have hnum2 : hstar * h * (r + s + sstar) = hstar * (h * (r + s + sstar)) := by ring
  rw [hden1, hnum1, mul_div_mul_left h sstar hb.hstar_ne_zero,
    hden2, hnum2, mul_div_mul_left (h * (r + s + sstar)) (sstar + 1) hb.hstar_ne_zero]

/-- Formula for the intersection number $a_3$ of a type-$\mathrm{IV}$ Leonard system in terms of
its basic sequence: $a_3 = \delta + h s + \frac{h(r + s + s^*)}{s^* + 1}$. -/
theorem IsLeonardSysTypeIVBasicSeq.interA_three {Φ : LeonardSys F V 3}
    {δ h s δstar hstar sstar r : F}
    (hb : IsLeonardSysTypeIVBasicSeq Φ δ h s δstar hstar sstar r) :
    Φ.interA 3 = δ + h * s + h * (r + s + sstar) / (sstar + 1) := by
  have h2 : (2 : F) = 0 := hb.two_eq_zero
  have heq := Φ.interA_last_eq_theta_add (by decide)
  change Φ.interA 3 = Φ.theta 3 + Φ.firstSplitSeq 2 / (Φ.thetaStar 3 - Φ.thetaStar 2) at heq
  rw [heq, hb.theta_apply.2.2.2, hb.firstSplitSeq_apply.2.2,
    hb.thetaStar_apply.2.2.1, hb.thetaStar_apply.2.2.2]
  have hden : δstar + hstar * sstar - (δstar + hstar) = hstar * (sstar + 1) := by
    linear_combination -hstar * h2
  have hnum : h * hstar * (r + s + sstar) = hstar * (h * (r + s + sstar)) := by ring
  rw [hden, hnum, mul_div_mul_left (h * (r + s + sstar)) (sstar + 1) hb.hstar_ne_zero]

/-- Combined evaluation of all four intersection numbers $a_0, a_1, a_2, a_3$ of a
type-$\mathrm{IV}$ Leonard system. -/
theorem IsLeonardSysTypeIVBasicSeq.interA_apply {Φ : LeonardSys F V 3}
    {δ h s δstar hstar sstar r : F}
    (hb : IsLeonardSysTypeIVBasicSeq Φ δ h s δstar hstar sstar r) :
    Φ.interA 0 = δ + h * r / (sstar + 1) ∧
      Φ.interA 1 = δ + h * (s + 1) + h * r / (sstar + 1) + h / sstar ∧
      Φ.interA 2 = δ + h + h / sstar + h * (r + s + sstar) / (sstar + 1) ∧
      Φ.interA 3 = δ + h * s + h * (r + s + sstar) / (sstar + 1) :=
  ⟨hb.interA_zero, hb.interA_one, hb.interA_two, hb.interA_three⟩

/-- Companion diagonal entries for type $\mathrm{IV}$ in the non-scalar compatibility branch
$h' = h$, $s' = 1 + s + s^*$, $\frac{r + r'}{1 + s^*} + \frac{r'(1 + s^*)}{r + r'} = s$, and
$r' + r \neq 0$: $A$ and $B$ are compatible in $\Omega(\theta^*)$, $K = A - B$ is a diagonal
companion of $A$, and its diagonal entries $K_{0, 0}, K_{1, 1}, K_{2, 2}, K_{3, 3}$ are given by
closed rational formulas in the basic variables. -/
theorem companion_diag_typeIV_of_sol3
    {θstar : Fin 4 → F} {A B : Matrix (Fin 4) (Fin 4) F}
    {Φ Φ' : LeonardSys F (Fin 4 → F) 3}
    {δ h s δstar hstar sstar r δ' h' s' r' : F}
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ')
    (hb : IsLeonardSysTypeIVBasicSeq Φ δ h s δstar hstar sstar r)
    (hb' : IsLeonardSysTypeIVBasicSeq Φ' δ' h' s' δstar hstar sstar r')
    (hsol3 : h' = h ∧ s' = 1 + s + sstar ∧
      (r + r') / (1 + sstar) + r' * (1 + sstar) / (r + r') = s ∧ r' + r ≠ 0) :
    IsOmegaCompatible θstar A B ∧
      IsOmegaCompanion θstar A (A - B) ∧
      (A - B).IsDiag ∧
      (A - B) 0 0 = δ - δ' + h * (r + r') / (sstar + 1) ∧
      (A - B) 1 1 = δ - δ' + h * (1 + sstar + (r + r') / (sstar + 1)) ∧
      (A - B) 2 2 = δ - δ' + h * (1 + (r + r') / (sstar + 1)) ∧
      (A - B) 3 3 = δ - δ' + h * (sstar + (r + r') / (sstar + 1)) := by
  have hcomp : IsOmegaCompatible θstar A B :=
    (isOmegaCompatible_iff_sol_typeIV hΦ hΦ' hb hb').mpr (Or.inr hsol3)
  have h2 : (2 : F) = 0 := hb.two_eq_zero
  have hsstar1 : sstar + 1 ≠ 0 := hb.sstar_add_one_ne_zero
  rcases hsol3 with ⟨hh, hs', _, _⟩
  have hq0 :
      h * r / (sstar + 1) - h' * r' / (sstar + 1) = h * (r + r') / (sstar + 1) := by
    rw [hh, ← sub_div]
    have hid : h * r - h * r' = h * (r + r') - 2 * (h * r') := by ring
    rw [hid, h2, zero_mul, sub_zero]
  have hq2 :
      h * (r + s + sstar) / (sstar + 1) - h' * (r' + s' + sstar) / (sstar + 1) =
        h + h * (r + r') / (sstar + 1) := by
    rw [hh, hs', ← sub_div]
    have hid : h * (r + s + sstar) - h * (r' + (1 + s + sstar) + sstar) =
        h * (sstar + 1) + h * (r + r') - 2 * (h * (r' + sstar + 1)) := by ring
    rw [hid, h2, zero_mul, sub_zero, add_div, mul_div_cancel_right₀ h hsstar1]
  refine ⟨hcomp, hcomp.isOmegaCompanion_sub, hcomp.isOmegaCompanion_sub.isDiag,
    ?_, ?_, ?_, ?_⟩
  · rw [hΦ.sub_diag_eq_interA_sub hΦ' 0, hb.interA_zero, hb'.interA_zero]
    linear_combination hq0
  · rw [hΦ.sub_diag_eq_interA_sub hΦ' 1, hb.interA_one, hb'.interA_one, hh, hs']
    have hdiff1 : δ + h * (s + 1) + h * r / (sstar + 1) + h / sstar -
        (δ' + h * ((1 + s + sstar) + 1) + h * r' / (sstar + 1) + h / sstar) =
        (δ - δ' + h * (1 + sstar)) + (h * r / (sstar + 1) - h * r' / (sstar + 1)) -
          2 * (h * (1 + sstar)) := by ring
    have hq0' : h * r / (sstar + 1) - h * r' / (sstar + 1) = h * (r + r') / (sstar + 1) := by
      simpa [hh] using hq0
    rw [hdiff1, h2, zero_mul, sub_zero, hq0', mul_div_assoc]
    ring
  · rw [hΦ.sub_diag_eq_interA_sub hΦ' 2, hb.interA_two, hb'.interA_two]
    have hdiff2 : δ + h + h / sstar + h * (r + s + sstar) / (sstar + 1) -
        (δ' + h' + h' / sstar + h' * (r' + s' + sstar) / (sstar + 1)) =
        (δ - δ' + (h - h') + (h / sstar - h' / sstar)) +
          (h * (r + s + sstar) / (sstar + 1) - h' * (r' + s' + sstar) / (sstar + 1)) := by ring
    rw [hdiff2, hq2, hh, sub_self, sub_self, add_zero, add_zero, mul_div_assoc]
    ring
  · rw [hΦ.sub_diag_eq_interA_sub hΦ' 3, hb.interA_three, hb'.interA_three]
    have hdiff3 : δ + h * s + h * (r + s + sstar) / (sstar + 1) -
        (δ' + h' * s' + h' * (r' + s' + sstar) / (sstar + 1)) =
        (δ - δ' + h * s - h' * s') +
          (h * (r + s + sstar) / (sstar + 1) - h' * (r' + s' + sstar) / (sstar + 1)) := by ring
    rw [hdiff3, hq2, hh, hs']
    have hid3 : δ - δ' + h * s - h * (1 + s + sstar) + (h + h * (r + r') / (sstar + 1)) =
        δ - δ' + h * (sstar + (r + r') / (sstar + 1)) - 2 * (h * sstar) := by ring
    rw [hid3, h2, zero_mul, sub_zero]

/-- Every pair $(A, B)$ in the second type-$\mathrm{IV}$ compatibility branch yields a genuinely
non-scalar companion $K = A - B$ with pairwise distinct $(0, 0)$ and $(1, 1)$ entries. -/
theorem nonscalar_companion_of_typeIV_sol3
    {θstar : Fin 4 → F} {A B : Matrix (Fin 4) (Fin 4) F}
    {Φ Φ' : LeonardSys F (Fin 4 → F) 3}
    {δ h s δstar hstar sstar r δ' h' s' r' : F}
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ')
    (hb : IsLeonardSysTypeIVBasicSeq Φ δ h s δstar hstar sstar r)
    (hb' : IsLeonardSysTypeIVBasicSeq Φ' δ' h' s' δstar hstar sstar r')
    (hsol3 : h' = h ∧ s' = 1 + s + sstar ∧
      (r + r') / (1 + sstar) + r' * (1 + sstar) / (r + r') = s ∧ r' + r ≠ 0) :
    (A - B) 0 0 ≠ (A - B) 1 1 ∧ ∀ ζ : F, A - B ≠ ζ • 1 := by
  rcases companion_diag_typeIV_of_sol3 hΦ hΦ' hb hb' hsol3 with
    ⟨_, _, _, h00, h11, _, _⟩
  have h1sstar : 1 + sstar ≠ 0 := by
    have h := hb.sstar_add_one_ne_zero; rwa [add_comm] at h
  have hne : (A - B) 0 0 ≠ (A - B) 1 1 := fun heq ↦ by
    rw [h00, h11, mul_div_assoc] at heq
    exact mul_ne_zero hb.h_ne_zero h1sstar (by linear_combination -heq)
  refine ⟨hne, fun ζ hζ ↦ hne ?_⟩
  have e0 := congr_fun (congr_fun hζ 0) 0
  have e1 := congr_fun (congr_fun hζ 1) 1
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at e0 e1
  exact e0.trans e1.symm

/-- Complete companion classification for compatible matrices $A, B \in \Omega(\theta^*)$ of type
$\mathrm{IV}$: $K = A - B$ is a diagonal companion of $A$, and either $K$ is a scalar multiple of
$I$ given by $(\delta - \delta') I$ or $(\delta - \delta' + h s) I$, or $K$ is non-scalar with
diagonal entries determined by `companion_diag_typeIV_of_sol3`. -/
theorem companion_classification_typeIV
    {θstar : Fin 4 → F} {A B : Matrix (Fin 4) (Fin 4) F}
    {Φ Φ' : LeonardSys F (Fin 4 → F) 3}
    {δ h s δstar hstar sstar r δ' h' s' r' : F}
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ')
    (hb : IsLeonardSysTypeIVBasicSeq Φ δ h s δstar hstar sstar r)
    (hb' : IsLeonardSysTypeIVBasicSeq Φ' δ' h' s' δstar hstar sstar r')
    (hcomp : IsOmegaCompatible θstar A B) :
    IsOmegaCompanion θstar A (A - B) ∧
      (A - B).IsDiag ∧
      ((h' = h ∧ s' = s ∧
          ((r' = r ∧ A - B = (δ - δ') • 1) ∨
            (r' = r + s + s * sstar ∧ A - B = (δ - δ' + h * s) • 1))) ∨
        (h' = h ∧ s' = 1 + s + sstar ∧
          (r + r') / (1 + sstar) + r' * (1 + sstar) / (r + r') = s ∧ r' + r ≠ 0 ∧
          (A - B) 0 0 = δ - δ' + h * (r + r') / (sstar + 1) ∧
          (A - B) 1 1 = δ - δ' + h * (1 + sstar + (r + r') / (sstar + 1)) ∧
          (A - B) 2 2 = δ - δ' + h * (1 + (r + r') / (sstar + 1)) ∧
          (A - B) 3 3 = δ - δ' + h * (sstar + (r + r') / (sstar + 1)) ∧
          ∀ ζ : F, A - B ≠ ζ • 1)) := by
  refine ⟨hcomp.isOmegaCompanion_sub, hcomp.isOmegaCompanion_sub.isDiag, ?_⟩
  rcases (isOmegaCompatible_iff_sol_typeIV hΦ hΦ' hb hb').mp hcomp with hsol1 | hsol3
  · left
    refine ⟨hsol1.1, hsol1.2.1, ?_⟩
    rcases (companion_eq_of_typeIV_sol1_disj hΦ hΦ' hb hb' hsol1).2.2 with
      ⟨hr, _, hK⟩ | ⟨hr, _, _, hK, _, _⟩
    · exact Or.inl ⟨hr, hK⟩
    · exact Or.inr ⟨hr, hK⟩
  · right
    rcases companion_diag_typeIV_of_sol3 hΦ hΦ' hb hb' hsol3 with
      ⟨_, _, _, h00, h11, h22, h33⟩
    rcases nonscalar_companion_of_typeIV_sol3 hΦ hΦ' hb hb' hsol3 with ⟨_, hnonsc⟩
    exact ⟨hsol3.1, hsol3.2.1, hsol3.2.2.1, hsol3.2.2.2, h00, h11, h22, h33, hnonsc⟩

end CompanionsTypeIV

section NonVacuityWitness

/-- Non-vacuity witness over $\overline{\mathbb{F}_2}$ (`[Field F]`, `[IsAlgClosed F]`,
`ringChar F = 2`) exhibiting $\theta^* : \mathrm{Fin}\,4 \to F$, compatible matrices
$A, B \in \Omega(\theta^*)$, and associated type-$\mathrm{IV}$ Leonard systems $\Phi, \Phi'$ whose
basic sequences satisfy the non-scalar compatibility branch
$h' = h \wedge s' = 1 + s + s^* \wedge
\frac{r + r'}{1 + s^*} + \frac{r'(1 + s^*)}{r + r'} = s \wedge r' + r \neq 0$, so that $K = A - B$
is a non-scalar companion of $A$ with $(A - B)_{0, 0} \neq (A - B)_{1, 1}$. -/
theorem exists_nontrivial_typeIV_companion :
    ∃ (F : Type) (_ : Field F) (_ : IsAlgClosed F)
      (θstar : Fin 4 → F) (A B : Matrix (Fin 4) (Fin 4) F)
      (Φ Φ' : LeonardSys F (Fin 4 → F) 3)
      (δ h s δstar hstar sstar r δ' h' s' r' : F),
      ringChar F = 2 ∧
        IsOmegaLeonardSys θstar A Φ ∧
        IsOmegaLeonardSys θstar B Φ' ∧
        IsLeonardSysTypeIVBasicSeq Φ δ h s δstar hstar sstar r ∧
        IsLeonardSysTypeIVBasicSeq Φ' δ' h' s' δstar hstar sstar r' ∧
        (h' = h ∧ s' = 1 + s + sstar ∧
          (r + r') / (1 + sstar) + r' * (1 + sstar) / (r + r') = s ∧ r' + r ≠ 0) ∧
        IsOmegaCompatible θstar A B ∧
        IsOmegaCompanion θstar A (A - B) ∧
        (A - B) 0 0 ≠ (A - B) 1 1 ∧
        ∀ ζ : F, A - B ≠ ζ • 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let K := AlgebraicClosure (ZMod 2)
  have hchar : CharP K 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) K).injective 2
  have hc : ringChar K = 2 := ringChar.eq K 2
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  have hdeg : (X ^ 4 + X + 1 : K[X]).degree ≠ 0 := fun hd0 ↦ by
    have hc4 : (X ^ 4 + X + 1 : K[X]).coeff 4 = 0 :=
      coeff_eq_zero_of_degree_lt (by rw [hd0]; decide)
    simp [coeff_X, coeff_one] at hc4
  obtain ⟨α, hα_root⟩ := IsAlgClosed.exists_root (X ^ 4 + X + 1 : K[X]) hdeg
  have hα : α ^ 4 + α + 1 = 0 := by simpa [IsRoot.def] using hα_root
  have hα0 : α ≠ 0 := fun h0 ↦ by rw [h0] at hα; simp at hα
  have hα1 : α + 1 ≠ 0 := by
    have heq : α + 1 = α ^ 4 := by linear_combination -hα + (α + 1) * h2
    rw [heq]; exact pow_ne_zero 4 hα0
  let sstar : K := α
  let s : K := α ^ 2 + α ^ 3
  let r : K := α + α ^ 3
  let s' : K := 1 + α + α ^ 2 + α ^ 3
  let r' : K := α + α ^ 2
  have hs_ne : s ≠ 0 := by
    have heq : s = α ^ 2 * (α + 1) := by dsimp [s]; ring
    rw [heq]; exact mul_ne_zero (pow_ne_zero 2 hα0) hα1
  have hs1_ne : s + 1 ≠ 0 := fun hs10 ↦
    one_ne_zero (by
      have hid : (1 : K) = -α ^ 2 * (s + 1) + (α + 1) * (α ^ 4 + α + 1) - 2 * α := by
        dsimp [s]; ring
      rw [hid, hs10, hα, h2]; ring)
  have hr_ne : r ≠ 0 := by
    have heq : r = α * (α + 1) ^ 2 := by
      dsimp [r]; linear_combination -α ^ 2 * h2
    rw [heq]; exact mul_ne_zero hα0 (pow_ne_zero 2 hα1)
  have hrs1_ne : r + s + sstar ≠ 0 := by
    have heq : r + s + sstar = α ^ 2 := by
      dsimp [r, s, sstar]; linear_combination (α + α ^ 3) * h2
    rw [heq]; exact pow_ne_zero 2 hα0
  have hrs2_ne : r + s + s * sstar ≠ 0 := by
    have heq : r + s + s * sstar = s + 1 := by
      dsimp [r, s, sstar]; linear_combination hα + (α ^ 3 - 1) * h2
    rw [heq]; exact hs1_ne
  have hrs3_ne : r + sstar + s * sstar ≠ 0 := by
    have heq : r + sstar + s * sstar = α + 1 := by
      dsimp [r, s, sstar]; linear_combination hα + (α ^ 3 - 1) * h2
    rw [heq]; exact hα1
  have hs'_ne : s' ≠ 0 := fun hs'0 ↦
    hα0 (by
      dsimp [s'] at hs'0
      linear_combination -(1 - α) * hs'0 - hα + (1 + α) * h2)
  have hs'1_ne : s' + 1 ≠ 0 := fun hs'10 ↦
    one_ne_zero (by
      dsimp [s'] at hs'10
      linear_combination -(α + 1) * hs'10 + hα + (α ^ 3 + α ^ 2 + α + 1) * h2)
  have hr'_ne : r' ≠ 0 := by
    have heq : r' = α * (α + 1) := by dsimp [r']; ring
    rw [heq]; exact mul_ne_zero hα0 hα1
  have hr's1_ne : r' + s' + sstar ≠ 0 := fun h0 ↦
    pow_ne_zero 2 hα1 (by
      dsimp [r', s', sstar] at h0
      linear_combination α * h0 - hα + (1 + α - α ^ 2 - α ^ 3) * h2)
  have hr's2_ne : r' + s' + s' * sstar ≠ 0 := by
    have heq : r' + s' + s' * sstar = α ^ 2 := by
      dsimp [r', s', sstar]; linear_combination hα + (α + α ^ 2 + α ^ 3) * h2
    rw [heq]; exact pow_ne_zero 2 hα0
  have hr's3_ne : r' + sstar + s' * sstar ≠ 0 := fun h0 ↦
    one_ne_zero (by
      dsimp [r', s', sstar] at h0
      linear_combination -α * h0 + (1 + α) * hα + (α ^ 3 + α ^ 2 - α) * h2)
  have hBP : IsTypeIVBasicSeq (typeIVParamArray (0 : K) 1 s 0 1 sstar r) 0 1 s 0 1 sstar r :=
    (isTypeIVBasicSeq_typeIVParamArray_iff hc 0 1 s 0 1 sstar r).mpr
      ⟨one_ne_zero, hs_ne, hs1_ne, one_ne_zero, hα0, hα1, hr_ne, hrs1_ne, hrs2_ne, hrs3_ne⟩
  have hBP' : IsTypeIVBasicSeq (typeIVParamArray (0 : K) 1 s' 0 1 sstar r') 0 1 s' 0 1 sstar r' :=
    (isTypeIVBasicSeq_typeIVParamArray_iff hc 0 1 s' 0 1 sstar r').mpr
      ⟨one_ne_zero, hs'_ne, hs'1_ne, one_ne_zero, hα0, hα1, hr'_ne, hr's1_ne, hr's2_ne, hr's3_ne⟩
  obtain ⟨Ψ, hΨP⟩ := hBP.isAdmissible.exists_leonardSys
  obtain ⟨A, Φ, hΦ, hiso⟩ := exists_isOmegaLeonardSys_isIsomorphic Ψ
  obtain ⟨Ψ', hΨ'P⟩ := hBP'.isAdmissible.exists_leonardSys
  obtain ⟨B, Φ', hΦ'_raw, hiso'⟩ := exists_isOmegaLeonardSys_isIsomorphic Ψ'
  have hθs_eq : Ψ'.thetaStar = Ψ.thetaStar := by
    rw [← Ψ'.paramArray_thetaStar, hΨ'P, ← Ψ.paramArray_thetaStar, hΨP]
    rfl
  have hΦ' : IsOmegaLeonardSys Ψ.thetaStar B Φ' := hθs_eq ▸ hΦ'_raw
  have hb : IsLeonardSysTypeIVBasicSeq Φ 0 1 s 0 1 sstar r :=
    ⟨hc, Φ.isAdmissible_paramArray, hiso.paramArray_eq.trans hΨP⟩
  have hb' : IsLeonardSysTypeIVBasicSeq Φ' 0 1 s' 0 1 sstar r' :=
    ⟨hc, Φ'.isAdmissible_paramArray, hiso'.paramArray_eq.trans hΨ'P⟩
  have h1sstar : 1 + sstar ≠ 0 := by dsimp [sstar]; rwa [add_comm]
  have hrr_eq : r + r' = s := by
    dsimp [r, r', s]; linear_combination α * h2
  have hrr'_ne : r' + r ≠ 0 := by rw [add_comm, hrr_eq]; exact hs_ne
  have hrr_ne : r + r' ≠ 0 := by rw [hrr_eq]; exact hs_ne
  have hdiv1 : (r + r') / (1 + sstar) = α ^ 2 := by
    have hm : r + r' = α ^ 2 * (1 + sstar) := by
      rw [hrr_eq]; dsimp [s, sstar]; ring
    rw [hm, mul_div_cancel_right₀ (α ^ 2) h1sstar]
  have hdiv2 : r' * (1 + sstar) / (r + r') = α ^ 3 := by
    have hm : r' * (1 + sstar) = α ^ 3 * (r + r') := by
      rw [hrr_eq]; dsimp [r', s, sstar]
      linear_combination (α + α ^ 2) * hα - α ^ 3 * (α ^ 2 + α ^ 3) * h2
    rw [hm, mul_div_cancel_right₀ (α ^ 3) hrr_ne]
  have hsol3 :
      (1 : K) = 1 ∧ s' = 1 + s + sstar ∧
        (r + r') / (1 + sstar) + r' * (1 + sstar) / (r + r') = s ∧ r' + r ≠ 0 := by
    refine ⟨rfl, ?_, ?_, hrr'_ne⟩
    · dsimp [s', s, sstar]; ring
    · rw [hdiv1, hdiv2]
  rcases companion_diag_typeIV_of_sol3 hΦ hΦ' hb hb' hsol3 with ⟨hcomp, hcompan, _, _, _, _, _⟩
  rcases nonscalar_companion_of_typeIV_sol3 hΦ hΦ' hb hb' hsol3 with ⟨hne01, hnonsc⟩
  exact ⟨K, inferInstance, inferInstance, Ψ.thetaStar, A, B, Φ, Φ',
    0, 1, s, 0, 1, sstar, r, 0, 1, s', r',
    hc, hΦ, hΦ', hb, hb', hsol3, hcomp, hcompan, hne01, hnonsc⟩

end NonVacuityWitness

end Papers.arxiv_2112_13326
