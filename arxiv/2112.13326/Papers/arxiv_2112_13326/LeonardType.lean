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

public import PaperLib.LinearAlgebra.LeonardPair.Classification
public import Papers.arxiv_2112_13326.LeonardBond
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Classification Types of Leonard Systems and `(R, S, T)` Coefficients

Formalization of Section 13 and the `(R, S, T)` coefficient framework and denominator
nonvanishing of Section 14 of Kazumasa Nomura and Paul Terwilliger, *Compatibility and companions
for Leonard pairs* (`arXiv:2112.13326v1`), under standard Lean axioms:

1. **Classification types of parameter arrays, Leonard systems, and Leonard pairs**
   (`LeonardType`, `HasParamArrayType`, `existsUnique_hasParamArrayType`, `paramArrayType`,
   `HasLeonardSysType`, `leonardSysType`, `HasLeonardPairType`): partition of positive-diameter
   parameter arrays over an arbitrary field $F$ into types $\mathrm{O}$, $\mathrm{I}$,
   $\mathrm{II}$, $\mathrm{III}^+$, $\mathrm{III}^-$, and $\mathrm{IV}$, together with invariance
   under $D_4$ symmetries, nondegenerate affine transformations, the bond partner, Leonard-system
   isomorphism, shared dual eigenvalue sequences, and passage among associated Leonard systems.
2. **Characteristic, root-of-unity, and diameter constraints**
   (`typeI_q_pow_ne_one_of_fundConst_eq`, `exists_typeI_q_of_hasParamArrayType`,
   `ringChar_eq_zero_or_lt_of_typeII`, `ringChar_eq_zero_or_div_two_lt_of_typeIIIPlus`,
   `ringChar_eq_zero_or_pred_div_two_lt_of_typeIIIMinus`, `diameter_eq_three_of_typeIV`):
   complete proofs of parts (i)–(v) over arbitrary fields (and existence of $q \neq 0$ with
   $\beta = q^2 + q^{-2}$ over algebraically closed fields).
3. **Section 14 `(R, S, T)` coefficients, $q$-choice invariance, and denominator nonvanishing**
   (`rstRTypeI`–`rstTTypeIV`, `SatisfiesRSTEquation`, `rstTypeI_eq_of_sq_add_inv_eq`,
   `rstTypeI_denom_ne_zero`–`rstTypeIIIMinus_denom_ne_zero`,
   `rstTTypeI_one_ne_zero`–`rstTTypeIV_one_ne_zero`): explicit 1-indexed coefficient families for
   types $\mathrm{I}$–$\mathrm{IV}$, invariance of the type-$\mathrm{I}$ coefficients under
   replacing $q$ by any nonzero $q'$ with $q'^2 + q'^{-2} = q^2 + q^{-2}$, nonvanishing of all
   denominators, and nonvanishing of $T_2$ (`k = ⟨1, _⟩`) for every type
   $\mathrm{I}$–$\mathrm{IV}$.

## Main declarations

- `LeonardType`, `HasParamArrayType`, `existsUnique_hasParamArrayType`, `paramArrayType`,
  `fundConst_eq_of_thetaStar_eq`, `hasParamArrayType_iff_of_thetaStar_eq`.
- `HasLeonardSysType`, `leonardSysType`, `HasLeonardPairType`, `hasLeonardPairType_iff`,
  `hasLeonardPairType_iff_forall`.
- `typeI_q_pow_ne_one_of_fundConst_eq`, `exists_typeI_q_of_hasParamArrayType`,
  `ringChar_eq_zero_or_lt_of_typeII`, `ringChar_eq_zero_or_div_two_lt_of_typeIIIPlus`,
  `ringChar_eq_zero_or_pred_div_two_lt_of_typeIIIMinus`, `diameter_eq_three_of_typeIV`.
- `rstRTypeI`, `rstSTypeI`, `rstTTypeI`, `rstTypeI_eq_of_sq_add_inv_eq`,
  `rstRTypeII`, `rstSTypeII`, `rstTTypeII`,
  `rstRTypeIIIPlus`, `rstSTypeIIIPlus`, `rstTTypeIIIPlus`,
  `rstRTypeIIIMinus`, `rstSTypeIIIMinus`, `rstTTypeIIIMinus`,
  `rstRTypeIV`, `rstSTypeIV`, `rstTTypeIV`, `SatisfiesRSTEquation`.
- `rstTypeI_denom_ne_zero`, `rstTypeII_denom_ne_zero`, `rstTypeIIIPlus_denom_ne_zero`,
  `rstTypeIIIMinus_denom_ne_zero`, `rstTTypeI_one_ne_zero`, `rstTTypeII_one_ne_zero`,
  `rstTTypeIIIPlus_one_ne_zero`, `rstTTypeIIIMinus_one_ne_zero`, `rstTTypeIV_one_ne_zero`.

## Source correspondence

- `main.tex` (`arXiv:2112.13326v1`), Section 13
  (`\label{sec:type}`, lines 3036–3103):
  - `\label{def:type}` (lines 3049–3072): `LeonardType`, `HasParamArrayType`,
    `existsUnique_hasParamArrayType`, `paramArrayType`.
  - `\label{def:typeLS}` (lines 3074–3079): `HasLeonardSysType`, `leonardSysType`,
    `HasLeonardPairType`, `hasLeonardPairType_iff`, `hasLeonardPairType_iff_forall`.
  - `\label{lem:q}` (lines 3082–3103): `typeI_q_pow_ne_one_of_fundConst_eq`,
    `exists_typeI_q_of_hasParamArrayType`, `ringChar_eq_zero_or_lt_of_typeII`,
    `ringChar_eq_zero_or_div_two_lt_of_typeIIIPlus`,
    `ringChar_eq_zero_or_pred_div_two_lt_of_typeIIIMinus`, `diameter_eq_three_of_typeIV`.
- `main.tex` (`arXiv:2112.13326v1`), Section 14
  (`\label{sec:refine}`, lines 3127–3231, 3285–3292):
  - `\label{prop:RST}` equations `\label{eq:RST}`–`\label{eq:Ttype4}` (lines 3136–3224):
    `SatisfiesRSTEquation`, `rstRTypeI`–`rstTTypeIV`, `rstTypeI_eq_of_sq_add_inv_eq`.
  - `\label{note:denom}` (lines 3227–3231) and nonvanishing $T_i$ observation (lines 3291–3292):
    `rstTypeI_denom_ne_zero`–`rstTypeIIIMinus_denom_ne_zero`,
    `rstTTypeI_one_ne_zero`–`rstTTypeIV_one_ne_zero`,
    `exists_rstTTypeI_ne_zero`–`exists_rstTTypeIV_ne_zero`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_13326

open Finset Matrix Module.End Polynomial

private lemma two_ne_zero_of_char_ne_two {F : Type*} [Field F] (hc : ringChar F ≠ 2) :
    (2 : F) ≠ 0 := fun h20 ↦ by
  have hdiv : ringChar F ∣ 2 := (ringChar.spec F 2).mp (by simpa [Nat.cast_ofNat] using h20)
  rcases CharP.char_is_prime_or_zero F (ringChar F) with hp | hzero
  · exact hc ((Nat.dvd_prime Nat.prime_two).mp hdiv |>.resolve_left hp.ne_one)
  · rw [hzero] at hdiv; exact absurd (zero_dvd_iff.mp hdiv) (by decide)

private lemma two_eq_zero_of_char_eq_two {F : Type*} [Field F] (hc : ringChar F = 2) :
    (2 : F) = 0 := by
  have : CharP F 2 := hc ▸ ringChar.charP F
  exact CharTwo.two_eq_zero

private lemma natCast_ne_zero_of_ringChar_zero_or_gt {F : Type*} [Field F] {n i : ℕ}
    (hc : ringChar F = 0 ∨ n < ringChar F) (hi1 : 1 ≤ i) (hi2 : i ≤ n) :
    (i : F) ≠ 0 := fun hi0 ↦ by
  have hdiv : ringChar F ∣ i := (ringChar.spec F i).mp hi0
  rcases hc with hzero | hlt
  · rw [hzero, zero_dvd_iff] at hdiv; omega
  · have := Nat.le_of_dvd (by omega) hdiv; omega

section ParameterArrayType

/-- The six classification types of positive-diameter parameter arrays, Leonard systems, and
Leonard pairs over a field. -/
inductive LeonardType
  /-- Type $\mathrm{O}$: small diameter $1 \le d \le 2$. -/
  | typeO
  /-- Type $\mathrm{I}$: diameter $d \ge 3$ with $\beta \neq 2$ and $\beta \neq -2$. -/
  | typeI
  /-- Type $\mathrm{II}$: diameter $d \ge 3$ with $\beta = 2$ and $\mathrm{char}(F) \neq 2$. -/
  | typeII
  /-- Type $\mathrm{III}^+$: even diameter $d \ge 3$ with $\beta = -2$ and
  $\mathrm{char}(F) \neq 2$. -/
  | typeIIIPlus
  /-- Type $\mathrm{III}^-$: odd diameter $d \ge 3$ with $\beta = -2$ and
  $\mathrm{char}(F) \neq 2$. -/
  | typeIIIMinus
  /-- Type $\mathrm{IV}$: diameter $d \ge 3$ with $\beta = 2$ and $\mathrm{char}(F) = 2$. -/
  | typeIV
  deriving DecidableEq, Repr

variable {F : Type*} [Field F] {d : ℕ}

/-- Type assignment for a parameter array $P$ of diameter $d$ over a field $F$. -/
def HasParamArrayType (P : ParamArray F d) : LeonardType → Prop
  | .typeO => 1 ≤ d ∧ d ≤ 2
  | .typeI => ∃ hd : 3 ≤ d, P.fundConst hd ≠ 2 ∧ P.fundConst hd ≠ -2
  | .typeII => ∃ hd : 3 ≤ d, P.fundConst hd = 2 ∧ ringChar F ≠ 2
  | .typeIIIPlus => ∃ hd : 3 ≤ d, P.fundConst hd = -2 ∧ ringChar F ≠ 2 ∧ Even d
  | .typeIIIMinus => ∃ hd : 3 ≤ d, P.fundConst hd = -2 ∧ ringChar F ≠ 2 ∧ Odd d
  | .typeIV => ∃ hd : 3 ≤ d, P.fundConst hd = 2 ∧ ringChar F = 2

/-- Definitional expansion of `HasParamArrayType`. -/
theorem hasParamArrayType_def (P : ParamArray F d) (t : LeonardType) :
    HasParamArrayType P t ↔
      match t with
      | .typeO => 1 ≤ d ∧ d ≤ 2
      | .typeI => ∃ hd : 3 ≤ d, P.fundConst hd ≠ 2 ∧ P.fundConst hd ≠ -2
      | .typeII => ∃ hd : 3 ≤ d, P.fundConst hd = 2 ∧ ringChar F ≠ 2
      | .typeIIIPlus => ∃ hd : 3 ≤ d, P.fundConst hd = -2 ∧ ringChar F ≠ 2 ∧ Even d
      | .typeIIIMinus => ∃ hd : 3 ≤ d, P.fundConst hd = -2 ∧ ringChar F ≠ 2 ∧ Odd d
      | .typeIV => ∃ hd : 3 ≤ d, P.fundConst hd = 2 ∧ ringChar F = 2 := by
  cases t <;> rfl

/-- Characterization of `HasParamArrayType P .typeO`. -/
@[simp, grind =]
theorem hasParamArrayType_typeO_iff (P : ParamArray F d) :
    HasParamArrayType P .typeO ↔ 1 ≤ d ∧ d ≤ 2 := Iff.rfl

/-- Characterization of `HasParamArrayType P .typeI`. -/
@[simp, grind =]
theorem hasParamArrayType_typeI_iff (P : ParamArray F d) :
    HasParamArrayType P .typeI ↔ ∃ hd : 3 ≤ d, P.fundConst hd ≠ 2 ∧ P.fundConst hd ≠ -2 :=
  Iff.rfl

/-- Characterization of `HasParamArrayType P .typeII`. -/
@[simp, grind =]
theorem hasParamArrayType_typeII_iff (P : ParamArray F d) :
    HasParamArrayType P .typeII ↔ ∃ hd : 3 ≤ d, P.fundConst hd = 2 ∧ ringChar F ≠ 2 := Iff.rfl

/-- Characterization of `HasParamArrayType P .typeIIIPlus`. -/
@[simp, grind =]
theorem hasParamArrayType_typeIIIPlus_iff (P : ParamArray F d) :
    HasParamArrayType P .typeIIIPlus ↔
      ∃ hd : 3 ≤ d, P.fundConst hd = -2 ∧ ringChar F ≠ 2 ∧ Even d := Iff.rfl

/-- Characterization of `HasParamArrayType P .typeIIIMinus`. -/
@[simp, grind =]
theorem hasParamArrayType_typeIIIMinus_iff (P : ParamArray F d) :
    HasParamArrayType P .typeIIIMinus ↔
      ∃ hd : 3 ≤ d, P.fundConst hd = -2 ∧ ringChar F ≠ 2 ∧ Odd d := Iff.rfl

/-- Characterization of `HasParamArrayType P .typeIV`. -/
@[simp, grind =]
theorem hasParamArrayType_typeIV_iff (P : ParamArray F d) :
    HasParamArrayType P .typeIV ↔ ∃ hd : 3 ≤ d, P.fundConst hd = 2 ∧ ringChar F = 2 := Iff.rfl

/-- Any parameter array having a `LeonardType` has positive diameter $d \ge 1$. -/
theorem HasParamArrayType.one_le {P : ParamArray F d} {t : LeonardType}
    (h : HasParamArrayType P t) : 1 ≤ d := by
  cases t
  · exact h.1
  all_goals rcases h with ⟨hd, -⟩; omega

/-- No diameter-$0$ parameter array has a `LeonardType`. -/
@[simp]
theorem not_hasParamArrayType_zero (P : ParamArray F 0) (t : LeonardType) :
    ¬ HasParamArrayType P t :=
  fun h ↦ Nat.not_succ_le_zero 0 h.one_le

/-- At most one `LeonardType` applies to a given parameter array $P$. -/
theorem HasParamArrayType.eq {P : ParamArray F d} {t₁ t₂ : LeonardType}
    (h₁ : HasParamArrayType P t₁) (h₂ : HasParamArrayType P t₂) : t₁ = t₂ := by
  have h2m2 : ringChar F ≠ 2 → (2 : F) ≠ -2 := fun hc h ↦
    two_ne_zero_of_char_ne_two hc (mul_self_eq_zero.mp (by linear_combination h))
  cases t₁ <;> cases t₂
  · rfl
  · rcases h₁ with ⟨_, hd2⟩; rcases h₂ with ⟨hd3, -⟩; omega
  · rcases h₁ with ⟨_, hd2⟩; rcases h₂ with ⟨hd3, -⟩; omega
  · rcases h₁ with ⟨_, hd2⟩; rcases h₂ with ⟨hd3, -⟩; omega
  · rcases h₁ with ⟨_, hd2⟩; rcases h₂ with ⟨hd3, -⟩; omega
  · rcases h₁ with ⟨_, hd2⟩; rcases h₂ with ⟨hd3, -⟩; omega
  · rcases h₁ with ⟨hd3, -⟩; rcases h₂ with ⟨_, hd2⟩; omega
  · rfl
  · rcases h₁ with ⟨_, hne, _⟩; rcases h₂ with ⟨_, heq, _⟩; exact absurd heq hne
  · rcases h₁ with ⟨_, _, hne⟩; rcases h₂ with ⟨_, heq, _⟩; exact absurd heq hne
  · rcases h₁ with ⟨_, _, hne⟩; rcases h₂ with ⟨_, heq, _⟩; exact absurd heq hne
  · rcases h₁ with ⟨_, hne, _⟩; rcases h₂ with ⟨_, heq, _⟩; exact absurd heq hne
  · rcases h₁ with ⟨hd3, -⟩; rcases h₂ with ⟨_, hd2⟩; omega
  · rcases h₁ with ⟨_, heq, _⟩; rcases h₂ with ⟨_, hne, _⟩; exact absurd heq hne
  · rfl
  · rcases h₁ with ⟨_, hp, hc⟩; rcases h₂ with ⟨_, hm, _⟩
    exact absurd (hp.symm.trans hm) (h2m2 hc)
  · rcases h₁ with ⟨_, hp, hc⟩; rcases h₂ with ⟨_, hm, _⟩
    exact absurd (hp.symm.trans hm) (h2m2 hc)
  · rcases h₁ with ⟨_, _, hne⟩; rcases h₂ with ⟨_, _, heq⟩; exact absurd heq hne
  · rcases h₁ with ⟨hd3, -⟩; rcases h₂ with ⟨_, hd2⟩; omega
  · rcases h₁ with ⟨_, heq, _⟩; rcases h₂ with ⟨_, _, hne⟩; exact absurd heq hne
  · rcases h₁ with ⟨_, hm, hc, _⟩; rcases h₂ with ⟨_, hp, _⟩
    exact absurd (hp.symm.trans hm) (h2m2 hc)
  · rfl
  · rcases h₁ with ⟨_, _, _, he⟩; rcases h₂ with ⟨_, _, _, ho⟩
    exact absurd ho (Nat.not_odd_iff_even.mpr he)
  · rcases h₁ with ⟨_, _, hne, _⟩; rcases h₂ with ⟨_, _, heq⟩; exact absurd heq hne
  · rcases h₁ with ⟨hd3, -⟩; rcases h₂ with ⟨_, hd2⟩; omega
  · rcases h₁ with ⟨_, heq, _⟩; rcases h₂ with ⟨_, _, hne⟩; exact absurd heq hne
  · rcases h₁ with ⟨_, hm, hc, _⟩; rcases h₂ with ⟨_, hp, _⟩
    exact absurd (hp.symm.trans hm) (h2m2 hc)
  · rcases h₁ with ⟨_, _, _, ho⟩; rcases h₂ with ⟨_, _, _, he⟩
    exact absurd he (Nat.not_even_iff_odd.mpr ho)
  · rfl
  · rcases h₁ with ⟨_, _, hne, _⟩; rcases h₂ with ⟨_, _, heq⟩; exact absurd heq hne
  · rcases h₁ with ⟨hd3, -⟩; rcases h₂ with ⟨_, hd2⟩; omega
  · rcases h₁ with ⟨_, heq, _⟩; rcases h₂ with ⟨_, hne, _⟩; exact absurd heq hne
  · rcases h₁ with ⟨_, _, heq⟩; rcases h₂ with ⟨_, _, hne⟩; exact absurd heq hne
  · rcases h₁ with ⟨_, _, heq⟩; rcases h₂ with ⟨_, _, hne, _⟩; exact absurd heq hne
  · rcases h₁ with ⟨_, _, heq⟩; rcases h₂ with ⟨_, _, hne, _⟩; exact absurd heq hne
  · rfl

/-- Every parameter array of diameter $d \ge 1$ over $F$ has a unique `LeonardType`. -/
theorem existsUnique_hasParamArrayType (P : ParamArray F d) (hd : 1 ≤ d) :
    ∃! t : LeonardType, HasParamArrayType P t := by
  suffices ∃ t : LeonardType, HasParamArrayType P t by
    rcases this with ⟨t, ht⟩; exact ⟨t, ht, fun t' ht' ↦ ht'.eq ht⟩
  by_cases hd2 : d ≤ 2
  · exact ⟨.typeO, hd, hd2⟩
  · have hd3 : 3 ≤ d := by omega
    by_cases hc : ringChar F = 2
    · by_cases hβ : P.fundConst hd3 = 2
      · exact ⟨.typeIV, hd3, hβ, hc⟩
      · have hm2 : (-2 : F) = 2 := by rw [two_eq_zero_of_char_eq_two hc, neg_zero]
        exact ⟨.typeI, hd3, hβ, fun h ↦ hβ (h.trans hm2)⟩
    · by_cases hβ2 : P.fundConst hd3 = 2
      · exact ⟨.typeII, hd3, hβ2, hc⟩
      · by_cases hβm2 : P.fundConst hd3 = -2
        · rcases Nat.even_or_odd d with hev | hodd
          · exact ⟨.typeIIIPlus, hd3, hβm2, hc, hev⟩
          · exact ⟨.typeIIIMinus, hd3, hβm2, hc, hodd⟩
        · exact ⟨.typeI, hd3, hβ2, hβm2⟩

/-- Canonical `LeonardType` of a parameter array $P$ of positive diameter $d \ge 1$. -/
noncomputable def paramArrayType (P : ParamArray F d) (hd : 1 ≤ d) : LeonardType :=
  (existsUnique_hasParamArrayType P hd).choose

/-- Definitional expansion of `paramArrayType`. -/
theorem paramArrayType_def (P : ParamArray F d) (hd : 1 ≤ d) :
    paramArrayType P hd = (existsUnique_hasParamArrayType P hd).choose := rfl

/-- `P` satisfies `HasParamArrayType` at `paramArrayType P hd`. -/
theorem hasParamArrayType_paramArrayType (P : ParamArray F d) (hd : 1 ≤ d) :
    HasParamArrayType P (paramArrayType P hd) :=
  (existsUnique_hasParamArrayType P hd).choose_spec.1

/-- For $d \ge 1$, `HasParamArrayType P t` holds if and only if `paramArrayType P hd = t`. -/
theorem hasParamArrayType_iff_eq (P : ParamArray F d) (hd : 1 ≤ d) {t : LeonardType} :
    HasParamArrayType P t ↔ paramArrayType P hd = t :=
  ⟨fun ht ↦ ((existsUnique_hasParamArrayType P hd).choose_spec.2 t ht).symm,
    fun h ↦ h ▸ hasParamArrayType_paramArrayType P hd⟩

/-- `paramArrayType P hd = t` holds if and only if `HasParamArrayType P t`. -/
theorem paramArrayType_eq_iff (P : ParamArray F d) (hd : 1 ≤ d) {t : LeonardType} :
    paramArrayType P hd = t ↔ HasParamArrayType P t :=
  (hasParamArrayType_iff_eq P hd).symm

/-- Parameter arrays of the same diameter sharing `fundConst` for $d \ge 3$ share
`HasParamArrayType`. -/
theorem hasParamArrayType_iff_of_fundConst_eq {P P' : ParamArray F d}
    (hβ : ∀ hd : 3 ≤ d, P.fundConst hd = P'.fundConst hd) (t : LeonardType) :
    HasParamArrayType P t ↔ HasParamArrayType P' t := by
  cases t
  · rfl
  all_goals simp only [hasParamArrayType_typeI_iff, hasParamArrayType_typeII_iff,
    hasParamArrayType_typeIIIPlus_iff, hasParamArrayType_typeIIIMinus_iff,
    hasParamArrayType_typeIV_iff]; exact exists_congr fun hd ↦ by rw [hβ hd]

/-- Parameter arrays of diameter $d \ge 1$ sharing `fundConst` for $d \ge 3$ have equal
`paramArrayType`. -/
theorem paramArrayType_eq_of_fundConst_eq {P P' : ParamArray F d} (hd : 1 ≤ d)
    (hβ : ∀ hd3 : 3 ≤ d, P.fundConst hd3 = P'.fundConst hd3) :
    paramArrayType P hd = paramArrayType P' hd :=
  (paramArrayType_eq_iff P hd).mpr
    ((hasParamArrayType_iff_of_fundConst_eq hβ _).mpr (hasParamArrayType_paramArrayType P' hd))

/-- Invariance of `HasParamArrayType` under `ParamArray.dual` for admissible parameter arrays. -/
theorem hasParamArrayType_dual_iff {P : ParamArray F d} (hP : P.IsAdmissible) (t : LeonardType) :
    HasParamArrayType P.dual t ↔ HasParamArrayType P t :=
  hasParamArrayType_iff_of_fundConst_eq (fun hd ↦ hP.dual_fundConst hd) t

/-- Invariance of `paramArrayType` under `ParamArray.dual` for admissible parameter arrays. -/
theorem paramArrayType_dual {P : ParamArray F d} (hP : P.IsAdmissible) (hd : 1 ≤ d) :
    paramArrayType P.dual hd = paramArrayType P hd :=
  paramArrayType_eq_of_fundConst_eq hd fun hd3 ↦ hP.dual_fundConst hd3

/-- Invariance of `HasParamArrayType` under `ParamArray.down`. -/
@[simp, grind =]
theorem hasParamArrayType_down_iff (P : ParamArray F d) (t : LeonardType) :
    HasParamArrayType P.down t ↔ HasParamArrayType P t :=
  hasParamArrayType_iff_of_fundConst_eq (fun hd ↦ P.down_fundConst hd) t

/-- Invariance of `paramArrayType` under `ParamArray.down`. -/
@[simp, grind =]
theorem paramArrayType_down (P : ParamArray F d) (hd : 1 ≤ d) :
    paramArrayType P.down hd = paramArrayType P hd :=
  paramArrayType_eq_of_fundConst_eq hd fun hd3 ↦ P.down_fundConst hd3

/-- Invariance of `HasParamArrayType` under `ParamArray.ddown` for admissible parameter arrays. -/
theorem hasParamArrayType_ddown_iff {P : ParamArray F d} (hP : P.IsAdmissible)
    (t : LeonardType) :
    HasParamArrayType P.ddown t ↔ HasParamArrayType P t :=
  hasParamArrayType_iff_of_fundConst_eq (fun hd ↦ hP.ddown_fundConst hd) t

/-- Invariance of `paramArrayType` under `ParamArray.ddown` for admissible parameter arrays. -/
theorem paramArrayType_ddown {P : ParamArray F d} (hP : P.IsAdmissible) (hd : 1 ≤ d) :
    paramArrayType P.ddown hd = paramArrayType P hd :=
  paramArrayType_eq_of_fundConst_eq hd fun hd3 ↦ hP.ddown_fundConst hd3

/-- Invariance of `HasParamArrayType` under `ParamArray.affine` when $\xi \neq 0$. -/
theorem hasParamArrayType_affine_iff (P : ParamArray F d) {ξ : F} (ζ ξstar ζstar : F)
    (hξ : ξ ≠ 0) (t : LeonardType) :
    HasParamArrayType (P.affine ξ ζ ξstar ζstar) t ↔ HasParamArrayType P t :=
  hasParamArrayType_iff_of_fundConst_eq (fun hd ↦ P.affine_fundConst hd ζ ξstar ζstar hξ) t

/-- Invariance of `paramArrayType` under `ParamArray.affine` when $\xi \neq 0$. -/
theorem paramArrayType_affine (P : ParamArray F d) (hd : 1 ≤ d) {ξ : F} (ζ ξstar ζstar : F)
    (hξ : ξ ≠ 0) :
    paramArrayType (P.affine ξ ζ ξstar ζstar) hd = paramArrayType P hd :=
  paramArrayType_eq_of_fundConst_eq hd fun hd3 ↦ P.affine_fundConst hd3 ζ ξstar ζstar hξ

/-- Admissible parameter arrays sharing $\theta^*$ have the same fundamental constant $\beta$
when $d \ge 3$. -/
theorem fundConst_eq_of_thetaStar_eq {P P' : ParamArray F d} (hP : P.IsAdmissible)
    (hP' : P'.IsAdmissible) (hθs : P'.thetaStar = P.thetaStar) (hd : 3 ≤ d) :
    P.fundConst hd = P'.fundConst hd := by
  have h1 := hP.thetaStar_ratio_eq_fundConst_add_one hd 0 (by omega)
  have h2 := hP'.thetaStar_ratio_eq_fundConst_add_one hd 0 (by omega)
  rw [hθs] at h2; linear_combination h2 - h1

/-- Admissible parameter arrays sharing $\theta^*$ have the same `HasParamArrayType` predicate. -/
theorem hasParamArrayType_iff_of_thetaStar_eq {P P' : ParamArray F d} (hP : P.IsAdmissible)
    (hP' : P'.IsAdmissible) (hθs : P'.thetaStar = P.thetaStar) (t : LeonardType) :
    HasParamArrayType P t ↔ HasParamArrayType P' t :=
  hasParamArrayType_iff_of_fundConst_eq (fundConst_eq_of_thetaStar_eq hP hP' hθs) t

/-- Admissible parameter arrays of diameter $d \ge 1$ sharing $\theta^*$ have equal
`paramArrayType`. -/
theorem paramArrayType_eq_of_thetaStar_eq {P P' : ParamArray F d} (hP : P.IsAdmissible)
    (hP' : P'.IsAdmissible) (hθs : P'.thetaStar = P.thetaStar) (hd : 1 ≤ d) :
    paramArrayType P hd = paramArrayType P' hd :=
  paramArrayType_eq_of_fundConst_eq hd (fundConst_eq_of_thetaStar_eq hP hP' hθs)

end ParameterArrayType

section LeonardSysAndPairType

variable {F V V' : Type*} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup V'] [Module F V'] {d : ℕ}

/-- Type assignment for a Leonard system $\Phi$, defined as the type of its parameter array. -/
def HasLeonardSysType (Φ : LeonardSys F V d) (t : LeonardType) : Prop :=
  HasParamArrayType Φ.paramArray t

/-- Definitional expansion of `HasLeonardSysType`. -/
theorem hasLeonardSysType_def (Φ : LeonardSys F V d) (t : LeonardType) :
    HasLeonardSysType Φ t ↔ HasParamArrayType Φ.paramArray t := Iff.rfl

/-- Every Leonard system of positive diameter $d \ge 1$ has a unique `LeonardType`. -/
theorem existsUnique_hasLeonardSysType (Φ : LeonardSys F V d) (hd : 1 ≤ d) :
    ∃! t : LeonardType, HasLeonardSysType Φ t :=
  existsUnique_hasParamArrayType Φ.paramArray hd

/-- Canonical `LeonardType` of a Leonard system $\Phi$ of diameter $d \ge 1$. -/
noncomputable def leonardSysType (Φ : LeonardSys F V d) (hd : 1 ≤ d) : LeonardType :=
  paramArrayType Φ.paramArray hd

/-- Definitional expansion of `leonardSysType`. -/
theorem leonardSysType_def (Φ : LeonardSys F V d) (hd : 1 ≤ d) :
    leonardSysType Φ hd = paramArrayType Φ.paramArray hd := rfl

/-- `Φ` satisfies `HasLeonardSysType` at `leonardSysType Φ hd`. -/
theorem hasLeonardSysType_leonardSysType (Φ : LeonardSys F V d) (hd : 1 ≤ d) :
    HasLeonardSysType Φ (leonardSysType Φ hd) :=
  hasParamArrayType_paramArrayType Φ.paramArray hd

/-- For $d \ge 1$, `HasLeonardSysType Φ t` holds if and only if `leonardSysType Φ hd = t`. -/
theorem hasLeonardSysType_iff_eq (Φ : LeonardSys F V d) (hd : 1 ≤ d) {t : LeonardType} :
    HasLeonardSysType Φ t ↔ leonardSysType Φ hd = t :=
  hasParamArrayType_iff_eq Φ.paramArray hd

/-- `leonardSysType Φ hd = t` holds if and only if `HasLeonardSysType Φ t`. -/
theorem leonardSysType_eq_iff (Φ : LeonardSys F V d) (hd : 1 ≤ d) {t : LeonardType} :
    leonardSysType Φ hd = t ↔ HasLeonardSysType Φ t :=
  paramArrayType_eq_iff Φ.paramArray hd

/-- Invariance of `HasLeonardSysType` under `LeonardSys.dual`. -/
@[simp, grind =]
theorem hasLeonardSysType_dual_iff (Φ : LeonardSys F V d) (t : LeonardType) :
    HasLeonardSysType Φ.dual t ↔ HasLeonardSysType Φ t := by
  rw [hasLeonardSysType_def, hasLeonardSysType_def, show Φ.dual.paramArray = Φ.paramArray.dual by
    rw [Φ.dual_paramArray, ParamArray.dual_def]; rfl]
  exact hasParamArrayType_dual_iff Φ.isAdmissible_paramArray t

/-- Invariance of `leonardSysType` under `LeonardSys.dual`. -/
@[simp, grind =]
theorem leonardSysType_dual (Φ : LeonardSys F V d) (hd : 1 ≤ d) :
    leonardSysType Φ.dual hd = leonardSysType Φ hd :=
  (leonardSysType_eq_iff Φ.dual hd).mpr
    ((hasLeonardSysType_dual_iff Φ _).mpr (hasLeonardSysType_leonardSysType Φ hd))

/-- Invariance of `HasLeonardSysType` under `LeonardSys.down`. -/
@[simp, grind =]
theorem hasLeonardSysType_down_iff (Φ : LeonardSys F V d) (t : LeonardType) :
    HasLeonardSysType Φ.down t ↔ HasLeonardSysType Φ t := by
  rw [hasLeonardSysType_def, hasLeonardSysType_def, show Φ.down.paramArray = Φ.paramArray.down by
    rw [Φ.down_paramArray, ParamArray.down_def]; rfl]
  exact hasParamArrayType_down_iff Φ.paramArray t

/-- Invariance of `leonardSysType` under `LeonardSys.down`. -/
@[simp, grind =]
theorem leonardSysType_down (Φ : LeonardSys F V d) (hd : 1 ≤ d) :
    leonardSysType Φ.down hd = leonardSysType Φ hd :=
  (leonardSysType_eq_iff Φ.down hd).mpr
    ((hasLeonardSysType_down_iff Φ _).mpr (hasLeonardSysType_leonardSysType Φ hd))

/-- Invariance of `HasLeonardSysType` under `LeonardSys.ddown`. -/
@[simp, grind =]
theorem hasLeonardSysType_ddown_iff (Φ : LeonardSys F V d) (t : LeonardType) :
    HasLeonardSysType Φ.ddown t ↔ HasLeonardSysType Φ t := by
  rw [hasLeonardSysType_def, hasLeonardSysType_def,
    show Φ.ddown.paramArray = Φ.paramArray.ddown by
      rw [Φ.ddown_paramArray, ParamArray.ddown_def]; rfl]
  exact hasParamArrayType_ddown_iff Φ.isAdmissible_paramArray t

/-- Invariance of `leonardSysType` under `LeonardSys.ddown`. -/
@[simp, grind =]
theorem leonardSysType_ddown (Φ : LeonardSys F V d) (hd : 1 ≤ d) :
    leonardSysType Φ.ddown hd = leonardSysType Φ hd :=
  (leonardSysType_eq_iff Φ.ddown hd).mpr
    ((hasLeonardSysType_ddown_iff Φ _).mpr (hasLeonardSysType_leonardSysType Φ hd))

/-- Invariance of `HasLeonardSysType` under `LeonardSys.affine`. -/
theorem hasLeonardSysType_affine_iff (Φ : LeonardSys F V d)
    (ξ ζ ξstar ζstar : F) (hξ : ξ ≠ 0) (hξstar : ξstar ≠ 0) (t : LeonardType) :
    HasLeonardSysType (Φ.affine ξ ζ ξstar ζstar hξ hξstar) t ↔ HasLeonardSysType Φ t := by
  rw [hasLeonardSysType_def, hasLeonardSysType_def,
    show (Φ.affine ξ ζ ξstar ζstar hξ hξstar).paramArray = Φ.paramArray.affine ξ ζ ξstar ζstar by
      rw [Φ.affine_paramArray, ParamArray.affine_def]; rfl]
  exact hasParamArrayType_affine_iff Φ.paramArray ζ ξstar ζstar hξ t

/-- Invariance of `leonardSysType` under `LeonardSys.affine`. -/
theorem leonardSysType_affine (Φ : LeonardSys F V d) (hd : 1 ≤ d)
    (ξ ζ ξstar ζstar : F) (hξ : ξ ≠ 0) (hξstar : ξstar ≠ 0) :
    leonardSysType (Φ.affine ξ ζ ξstar ζstar hξ hξstar) hd = leonardSysType Φ hd :=
  (leonardSysType_eq_iff _ hd).mpr
    ((hasLeonardSysType_affine_iff Φ ξ ζ ξstar ζstar hξ hξstar _).mpr
      (hasLeonardSysType_leonardSysType Φ hd))

/-- Isomorphic Leonard systems have the same `HasLeonardSysType` predicate. -/
theorem hasLeonardSysType_iff_of_isIsomorphic {Φ : LeonardSys F V d} {Φ' : LeonardSys F V' d}
    (hiso : Φ.IsIsomorphic Φ') (t : LeonardType) :
    HasLeonardSysType Φ t ↔ HasLeonardSysType Φ' t := by
  rw [hasLeonardSysType_def, hasLeonardSysType_def, hiso.paramArray_eq]

/-- Isomorphic Leonard systems of diameter $d \ge 1$ have equal `leonardSysType`. -/
theorem leonardSysType_eq_of_isIsomorphic {Φ : LeonardSys F V d} {Φ' : LeonardSys F V' d}
    (hiso : Φ.IsIsomorphic Φ') (hd : 1 ≤ d) :
    leonardSysType Φ hd = leonardSysType Φ' hd := by
  rw [leonardSysType_def, leonardSysType_def, hiso.paramArray_eq]

/-- Leonard systems sharing $\theta^*$ have the same `HasLeonardSysType` predicate. -/
theorem hasLeonardSysType_iff_of_thetaStar_eq {Φ : LeonardSys F V d} {Φ' : LeonardSys F V' d}
    (hθs : Φ'.thetaStar = Φ.thetaStar) (t : LeonardType) :
    HasLeonardSysType Φ t ↔ HasLeonardSysType Φ' t :=
  hasParamArrayType_iff_of_thetaStar_eq Φ.isAdmissible_paramArray Φ'.isAdmissible_paramArray
    hθs t

/-- Leonard systems of diameter $d \ge 1$ sharing $\theta^*$ have equal `leonardSysType`. -/
theorem leonardSysType_eq_of_thetaStar_eq {Φ : LeonardSys F V d} {Φ' : LeonardSys F V' d}
    (hθs : Φ'.thetaStar = Φ.thetaStar) (hd : 1 ≤ d) :
    leonardSysType Φ hd = leonardSysType Φ' hd :=
  paramArrayType_eq_of_thetaStar_eq Φ.isAdmissible_paramArray Φ'.isAdmissible_paramArray hθs hd

/-- Invariance of `HasLeonardSysType` under `leonardSysBondPartner`. -/
@[simp, grind =]
theorem hasLeonardSysType_leonardSysBondPartner_iff (Φ : LeonardSys F V d) (t : LeonardType) :
    HasLeonardSysType (leonardSysBondPartner Φ) t ↔ HasLeonardSysType Φ t :=
  (hasLeonardSysType_iff_of_thetaStar_eq (leonardSysBondPartner_thetaStar Φ) t).symm

/-- Invariance of `leonardSysType` under `leonardSysBondPartner`. -/
@[simp, grind =]
theorem leonardSysType_leonardSysBondPartner (Φ : LeonardSys F V d) (hd : 1 ≤ d) :
    leonardSysType (leonardSysBondPartner Φ) hd = leonardSysType Φ hd :=
  (leonardSysType_eq_of_thetaStar_eq (leonardSysBondPartner_thetaStar Φ) hd).symm

/-- Leonard systems on $V$ associated with the same Leonard pair have the same
`HasLeonardSysType`. -/
theorem hasLeonardSysType_iff_of_associated {d₁ d₂ : ℕ} {Φ : LeonardSys F V d₁}
    {Φ' : LeonardSys F V d₂} (hA : Φ'.A = Φ.A) (hAs : Φ'.Astar = Φ.Astar) (t : LeonardType) :
    HasLeonardSysType Φ' t ↔ HasLeonardSysType Φ t := by
  obtain rfl : d₂ = d₁ := Nat.succ.inj (Φ'.finrank_eq.symm.trans Φ.finrank_eq)
  rcases Φ.eq_of_associated hA hAs with rfl | rfl | rfl | rfl <;> simp

/-- Leonard systems of diameter $d \ge 1$ on $V$ associated with the same Leonard pair have equal
`leonardSysType`. -/
theorem leonardSysType_eq_of_associated {Φ Φ' : LeonardSys F V d} (hd : 1 ≤ d)
    (hA : Φ'.A = Φ.A) (hAs : Φ'.Astar = Φ.Astar) :
    leonardSysType Φ' hd = leonardSysType Φ hd :=
  (leonardSysType_eq_iff Φ' hd).mpr
    ((hasLeonardSysType_iff_of_associated hA hAs _).mpr (hasLeonardSysType_leonardSysType Φ hd))

/-- Type assignment for a Leonard pair $(A, A^*)$ on $V$, defined as the type of an associated
Leonard system. -/
def HasLeonardPairType {A Astar : Module.End F V} (hLP : FormsLeonardPair A Astar)
    (t : LeonardType) : Prop :=
  HasLeonardSysType hLP.exists_leonardSys.choose_spec.choose t

/-- Definitional expansion of `HasLeonardPairType`. -/
theorem hasLeonardPairType_def {A Astar : Module.End F V} (hLP : FormsLeonardPair A Astar)
    (t : LeonardType) :
    HasLeonardPairType hLP t ↔
      HasLeonardSysType hLP.exists_leonardSys.choose_spec.choose t := Iff.rfl

/-- `HasLeonardPairType hLP t` agrees with `HasLeonardSysType Φ t` on any associated Leonard
system $\Phi$. -/
theorem hasLeonardPairType_iff_of_associated {A Astar : Module.End F V}
    (hLP : FormsLeonardPair A Astar) (Φ : LeonardSys F V d)
    (hA : Φ.A = A) (hAs : Φ.Astar = Astar) (t : LeonardType) :
    HasLeonardPairType hLP t ↔ HasLeonardSysType Φ t := by
  have hΦ₀ := hLP.exists_leonardSys.choose_spec.choose_spec
  exact hasLeonardSysType_iff_of_associated (hΦ₀.1.trans hA.symm) (hΦ₀.2.trans hAs.symm) t

/-- `HasLeonardPairType hLP t` holds if and only if some associated Leonard system has type
$t$. -/
@[grind =]
theorem hasLeonardPairType_iff {A Astar : Module.End F V} (hLP : FormsLeonardPair A Astar)
    (t : LeonardType) :
    HasLeonardPairType hLP t ↔
      ∃ (d : ℕ) (Φ : LeonardSys F V d), Φ.A = A ∧ Φ.Astar = Astar ∧ HasLeonardSysType Φ t := by
  have hΦ₀ := hLP.exists_leonardSys.choose_spec.choose_spec
  exact ⟨fun h ↦ ⟨_, _, hΦ₀.1, hΦ₀.2, h⟩,
    fun ⟨_, Φ, hA, hAs, h⟩ ↦ (hasLeonardPairType_iff_of_associated hLP Φ hA hAs t).mpr h⟩

/-- `HasLeonardPairType hLP t` holds if and only if every associated Leonard system has type
$t$. -/
theorem hasLeonardPairType_iff_forall {A Astar : Module.End F V} (hLP : FormsLeonardPair A Astar)
    (t : LeonardType) :
    HasLeonardPairType hLP t ↔
      ∀ (d : ℕ) (Φ : LeonardSys F V d), Φ.A = A → Φ.Astar = Astar → HasLeonardSysType Φ t := by
  have hΦ₀ := hLP.exists_leonardSys.choose_spec.choose_spec
  exact ⟨fun h _ Φ hA hAs ↦ (hasLeonardPairType_iff_of_associated hLP Φ hA hAs t).mp h,
    fun hall ↦ hall _ _ hΦ₀.1 hΦ₀.2⟩

/-- Symmetry of `HasLeonardPairType` under swapping $(A, A^*) \mapsto (A^*, A)$. -/
theorem hasLeonardPairType_symm_iff {A Astar : Module.End F V} (hLP : FormsLeonardPair A Astar)
    (t : LeonardType) :
    HasLeonardPairType hLP.symm t ↔ HasLeonardPairType hLP t := by
  rcases hLP.exists_leonardSys with ⟨d, Φ, rfl, rfl⟩
  rw [hasLeonardPairType_iff_of_associated hLP Φ rfl rfl,
    hasLeonardPairType_iff_of_associated hLP.symm Φ.dual rfl rfl, hasLeonardSysType_dual_iff]

/-- Invariance of `HasLeonardPairType` under nondegenerate affine transformations. -/
theorem hasLeonardPairType_affine_iff {A Astar : Module.End F V} (hLP : FormsLeonardPair A Astar)
    {ξ ξstar : F} (ζ ζstar : F) (hξ : ξ ≠ 0) (hξstar : ξstar ≠ 0) (t : LeonardType) :
    HasLeonardPairType (hLP.affine ζ ζstar hξ hξstar) t ↔ HasLeonardPairType hLP t := by
  rcases hLP.exists_leonardSys with ⟨d, Φ, rfl, rfl⟩
  rw [hasLeonardPairType_iff_of_associated hLP Φ rfl rfl,
    hasLeonardPairType_iff_of_associated (hLP.affine ζ ζstar hξ hξstar)
      (Φ.affine ξ ζ ξstar ζstar hξ hξstar) rfl rfl,
    hasLeonardSysType_affine_iff]

/-- Invariance of `HasLeonardPairType` under `leonardPairBondPartner`. -/
@[simp, grind =]
theorem hasLeonardPairType_leonardPairBondPartner_iff {A Astar : Module.End F V}
    (hLP : FormsLeonardPair A Astar) (t : LeonardType) :
    HasLeonardPairType (formsLeonardPair_leonardPairBondPartner hLP) t ↔
      HasLeonardPairType hLP t := by
  rcases hLP.exists_leonardSys with ⟨d, Φ, rfl, rfl⟩
  rcases leonardSysBondPartner_associated hLP Φ rfl rfl with ⟨hA', hAs'⟩
  rw [hasLeonardPairType_iff_of_associated hLP Φ rfl rfl,
    hasLeonardPairType_iff_of_associated _ (leonardSysBondPartner Φ) hA' hAs',
    hasLeonardSysType_leonardSysBondPartner_iff]

/-- Invariance of `HasLeonardPairType` under Leonard-pair isomorphism. -/
theorem hasLeonardPairType_iff_of_isLeonardPairIso {A Astar : Module.End F V}
    {B Bstar : Module.End F V'} (hLP : FormsLeonardPair A Astar)
    (hLP' : FormsLeonardPair B Bstar) (hiso : IsLeonardPairIso A Astar B Bstar)
    (t : LeonardType) :
    HasLeonardPairType hLP t ↔ HasLeonardPairType hLP' t := by
  rcases hLP.exists_leonardSys with ⟨d, Φ, rfl, rfl⟩
  rcases hiso with ⟨σ, hA, hAs⟩
  have hmapIso : Φ.IsIsomorphic (Φ.mapAlgEquiv σ) := ⟨σ, rfl, rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [hasLeonardPairType_iff_of_associated hLP Φ rfl rfl,
    hasLeonardPairType_iff_of_associated hLP' (Φ.mapAlgEquiv σ) hA hAs,
    hasLeonardSysType_iff_of_isIsomorphic hmapIso]

end LeonardSysAndPairType

section TypeParameterConstraints

variable {F : Type*} [Field F] {d : ℕ}

/-- Type $\mathrm{I}$ root-of-unity exclusion over an arbitrary field: if an admissible parameter
array $P$ has type $\mathrm{I}$ ($d \ge 3$) and $0 \neq q \in F$ satisfies
$\beta = q^2 + (q^2)^{-1}$, then $q^4 \neq 1$ and $q^{2 i} \neq 1$ for all $1 \le i \le d$. -/
theorem typeI_q_pow_ne_one_of_fundConst_eq {P : ParamArray F d} (hP : P.IsAdmissible)
    (hT : HasParamArrayType P .typeI) {hd : 3 ≤ d} {q : F} (hq : q ≠ 0)
    (hβ : P.fundConst hd = q ^ 2 + (q ^ 2)⁻¹) :
    q ^ 4 ≠ 1 ∧ ∀ i : ℕ, 1 ≤ i → i ≤ d → q ^ (2 * i) ≠ 1 := by
  rcases hT with ⟨_, hβ2, hβm2⟩
  let w : F := q ^ 2
  have hw : w ≠ 0 := pow_ne_zero 2 hq
  have hq4 : q ^ 4 ≠ 1 := fun h4 ↦ by
    have hfac : (w - 1) * (w + 1) = 0 := by
      have : w ^ 2 = 1 := by simpa [w, ← pow_mul] using h4
      linear_combination this
    rcases mul_eq_zero.mp hfac with hw1 | hwm1
    · apply hβ2; rw [hβ, show q ^ 2 = 1 from sub_eq_zero.mp hw1, inv_one, one_add_one_eq_two]
    · apply hβm2
      rw [hβ, show q ^ 2 = -1 from eq_neg_of_add_eq_zero_left hwm1, inv_neg, inv_one]; ring
  refine ⟨hq4, fun i hi1 hid hqi ↦ ?_⟩
  have hww : w - w⁻¹ ≠ 0 := sub_ne_zero.mpr fun heq ↦ hq4 (by
    have hsq : w ^ 2 = 1 := by linear_combination w * heq + mul_inv_cancel₀ hw
    simpa [w, ← pow_mul] using hsq)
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
  have hu_form : ∀ r : ℕ, (hr : r ≤ d) →
      u ⟨r, by omega⟩ = c₁ * w ^ r + c₂ * (w⁻¹) ^ r := by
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
        rw [pow_one, pow_one, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
        have hnum : (u ⟨1, by omega⟩ - w⁻¹ * u 0) * w + (w * u 0 - u ⟨1, by omega⟩) * w⁻¹ =
            (w - w⁻¹) * u ⟨1, by omega⟩ := by
          linear_combination u 0 * mul_inv_cancel₀ hw - u 0 * inv_mul_cancel₀ hw
        rw [hnum, mul_div_cancel_left₀ _ hww]
      | r + 2 =>
        rw [hu_rec r (by omega), ih (r + 1) (by omega) (by omega), ih r (by omega) (by omega)]
        linear_combination (c₁ * w ^ r) * inv_mul_cancel₀ hw +
          (c₂ * (w⁻¹) ^ r) * mul_inv_cancel₀ hw
  have hwi : w ^ i = 1 := by rwa [pow_mul] at hqi
  have hwinvi : (w⁻¹) ^ i = 1 := by rw [inv_pow, hwi, inv_one]
  have hui0 : u ⟨i, by omega⟩ = u 0 := by
    rw [hu_form i hid, show u 0 = u ⟨0, by omega⟩ from rfl, hu_form 0 (by omega), hwi, hwinvi,
      pow_zero, pow_zero]
  have hθi0 : P.theta ⟨i, by omega⟩ = P.theta 0 := by
    dsimp only [u] at hui0; linear_combination hui0
  exact absurd (congrArg Fin.val (hP.1.1 hθi0)) (by simp; omega)

/-- Variant of `typeI_q_pow_ne_one_of_fundConst_eq` with integer powers $\beta = q^2 + q^{-2}$. -/
theorem typeI_q_zpow_ne_one_of_fundConst_eq {P : ParamArray F d} (hP : P.IsAdmissible)
    (hT : HasParamArrayType P .typeI) {hd : 3 ≤ d} {q : F} (hq : q ≠ 0)
    (hβ : P.fundConst hd = q ^ (2 : ℤ) + q ^ (-2 : ℤ)) :
    q ^ 4 ≠ 1 ∧ ∀ i : ℕ, 1 ≤ i → i ≤ d → q ^ (2 * i) ≠ 1 :=
  typeI_q_pow_ne_one_of_fundConst_eq (hd := hd) hP hT hq
    (by simpa [zpow_neg, zpow_ofNat] using hβ)

/-- For an admissible type-$\mathrm{I}$ parameter array with $\beta = q^2 + (q^2)^{-1}$
($q \neq 0$), $q^i - q^{-i} \neq 0$ for every $1 \le i \le d$. -/
theorem typeI_q_zpow_sub_neg_ne_zero {P : ParamArray F d} (hP : P.IsAdmissible)
    (hT : HasParamArrayType P .typeI) {hd : 3 ≤ d} {q : F} (hq : q ≠ 0)
    (hβ : P.fundConst hd = q ^ 2 + (q ^ 2)⁻¹) {i : ℕ} (hi1 : 1 ≤ i) (hid : i ≤ d) :
    q ^ (i : ℤ) - q ^ (-(i : ℤ)) ≠ 0 := fun hsub ↦ by
  have heq : q ^ i = (q ^ i)⁻¹ := by simpa [zpow_natCast, zpow_neg] using sub_eq_zero.mp hsub
  have hqi : q ^ (2 * i) = 1 := by
    rw [mul_comm, pow_mul]
    linear_combination q ^ i * heq + mul_inv_cancel₀ (pow_ne_zero i hq)
  exact (typeI_q_pow_ne_one_of_fundConst_eq hP hT hq hβ).2 i hi1 hid hqi

/-- Over an algebraically closed field $F$, every admissible type-$\mathrm{I}$ parameter array
admits $q \in F^\times$ with $\beta = q^2 + (q^2)^{-1}$, $q^4 \neq 1$, and $q^{2 i} \neq 1$ for
all $1 \le i \le d$. -/
theorem exists_typeI_q_of_hasParamArrayType [IsAlgClosed F] {P : ParamArray F d}
    (hP : P.IsAdmissible) (hT : HasParamArrayType P .typeI) (hd : 3 ≤ d) :
    ∃ q : F, q ≠ 0 ∧ P.fundConst hd = q ^ 2 + (q ^ 2)⁻¹ ∧ q ^ 4 ≠ 1 ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ d → q ^ (2 * i) ≠ 1 := by
  let β := P.fundConst hd
  have hdeg₁ : (X ^ 2 - C β * X + C 1 : F[X]).degree ≠ 0 := fun hd0 ↦ by
    have hc2 : (X ^ 2 - C β * X + C 1 : F[X]).coeff 2 = 0 :=
      coeff_eq_zero_of_degree_lt (by rw [hd0]; decide)
    simp [coeff_one] at hc2
  obtain ⟨u, hu_root⟩ := IsAlgClosed.exists_root (X ^ 2 - C β * X + C 1 : F[X]) hdeg₁
  have hu_eq : u ^ 2 - β * u + 1 = 0 := by simpa [IsRoot.def] using hu_root
  have hu_ne : u ≠ 0 := fun hu0 ↦ by simp [hu0] at hu_eq
  have hdeg₂ : (X ^ 2 - C u : F[X]).degree ≠ 0 := fun hd0 ↦ by
    have hc2 : (X ^ 2 - C u : F[X]).coeff 2 = 0 :=
      coeff_eq_zero_of_degree_lt (by rw [hd0]; decide)
    simp at hc2
  obtain ⟨q, hq_root⟩ := IsAlgClosed.exists_root (X ^ 2 - C u : F[X]) hdeg₂
  have hq2 : q ^ 2 = u := sub_eq_zero.mp (by simpa [IsRoot.def] using hq_root)
  have hq_ne : q ≠ 0 := fun hq0 ↦ hu_ne (by rw [← hq2, hq0, zero_pow (by decide)])
  have hβ_eq : P.fundConst hd = q ^ 2 + (q ^ 2)⁻¹ := by
    rw [hq2]; apply mul_right_cancel₀ hu_ne
    rw [add_mul, inv_mul_cancel₀ hu_ne]; linear_combination -hu_eq
  rcases typeI_q_pow_ne_one_of_fundConst_eq hP hT hq_ne hβ_eq with ⟨hq4, hqi⟩
  exact ⟨q, hq_ne, hβ_eq, hq4, hqi⟩

/-- Type $\mathrm{II}$ characteristic bound: for an admissible type-$\mathrm{II}$ parameter array
of diameter $d$ over $F$, either $\mathrm{char}(F) = 0$ or $d < \mathrm{char}(F)$. -/
theorem ringChar_eq_zero_or_lt_of_typeII {P : ParamArray F d} (hP : P.IsAdmissible)
    (hT : HasParamArrayType P .typeII) :
    ringChar F = 0 ∨ d < ringChar F := by
  rcases hT with ⟨hd, hβ, hc⟩
  have h2ne : (2 : F) ≠ 0 := two_ne_zero_of_char_ne_two hc
  have hθ_form : ∀ r : ℕ, (hr : r ≤ d) →
      P.theta ⟨r, by omega⟩ - P.theta 0 =
        (r : F) * (P.theta ⟨1, by omega⟩ - P.theta 0 + ((r : F) - 1) * (P.gamma hd / 2)) := by
    intro r
    induction r using Nat.strongRecOn with
    | ind r ih =>
      intro hr
      match r with
      | 0 => simp [show (⟨0, by omega⟩ : Fin (d + 1)) = 0 from rfl]
      | 1 => simp
      | r + 2 =>
        have hrec := hP.isBetaGammaRecurrent_theta hd r (by omega)
        rw [hβ] at hrec
        have ih0 := ih r (by omega) (by omega)
        have ih1 := ih (r + 1) (by omega) (by omega)
        have hγ2 : 2 * (P.gamma hd / 2) = P.gamma hd := mul_div_cancel₀ _ h2ne
        push_cast at ih1 ⊢
        linear_combination hrec - hγ2 + 2 * ih1 - ih0
  rcases Nat.eq_zero_or_pos (ringChar F) with hp0 | hp_pos
  · exact Or.inl hp0
  · refine Or.inr (lt_of_not_ge fun hpd ↦ ?_)
    let p := ringChar F
    have h0 := hθ_form p hpd
    rw [(ringChar.spec F p).mpr dvd_rfl, zero_mul, sub_eq_zero] at h0
    exact absurd (congrArg Fin.val (hP.1.1 h0)) (by simp [p]; omega)

private lemma theta_two_mul_sub_zero_of_fundConst_eq_neg_two {P : ParamArray F d}
    (hP : P.IsAdmissible) (hd : 3 ≤ d) (hβ : P.fundConst hd = -2) :
    ∀ k : ℕ, (hk : 2 * k ≤ d) →
      P.theta ⟨2 * k, by omega⟩ - P.theta 0 =
        (k : F) * (P.theta ⟨2, by omega⟩ - P.theta 0) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    match k with
    | 0 => simp [show (⟨0, by omega⟩ : Fin (d + 1)) = 0 from rfl]
    | 1 => simp
    | k + 2 =>
      have eq1 := hP.isBetaGammaRecurrent_theta hd (2 * k) (by omega)
      have eq2 := hP.isBetaGammaRecurrent_theta hd (2 * k + 1) (by omega)
      have eq3 := hP.isBetaGammaRecurrent_theta hd (2 * k + 2) (by omega)
      rw [hβ] at eq1 eq2 eq3
      have ih0 := ih k (by omega) (by omega)
      have ih1 := ih (k + 1) (by omega) (by omega)
      rw [show (⟨2 * (k + 1), by omega⟩ : Fin (d + 1)) = ⟨2 * k + 2, by omega⟩ from rfl] at ih1
      rw [show (⟨2 * (k + 2), by omega⟩ : Fin (d + 1)) = ⟨2 * k + 2 + 2, by omega⟩ from rfl]
      push_cast at ih1 ⊢
      linear_combination eq1 - 2 * eq2 + eq3 + 2 * ih1 - ih0

/-- Type $\mathrm{III}^+$ characteristic bound: for an admissible type-$\mathrm{III}^+$ parameter
array of diameter $d$ over $F$, either $\mathrm{char}(F) = 0$ or $d / 2 < \mathrm{char}(F)$. -/
theorem ringChar_eq_zero_or_div_two_lt_of_typeIIIPlus {P : ParamArray F d} (hP : P.IsAdmissible)
    (hT : HasParamArrayType P .typeIIIPlus) :
    ringChar F = 0 ∨ d / 2 < ringChar F := by
  rcases hT with ⟨hd, hβ, _, heven⟩
  rcases Nat.eq_zero_or_pos (ringChar F) with hp0 | hp_pos
  · exact Or.inl hp0
  · refine Or.inr (lt_of_not_ge fun hpd ↦ ?_)
    let p := ringChar F
    have h2p : 2 * p ≤ d := by
      have := Nat.mul_div_cancel' (even_iff_two_dvd.mp heven); omega
    have h0 := theta_two_mul_sub_zero_of_fundConst_eq_neg_two hP hd hβ p h2p
    rw [(ringChar.spec F p).mpr dvd_rfl, zero_mul, sub_eq_zero] at h0
    exact absurd (congrArg Fin.val (hP.1.1 h0)) (by simp [p]; omega)

/-- Type $\mathrm{III}^-$ characteristic bound: for an admissible type-$\mathrm{III}^-$ parameter
array of diameter $d$ over $F$, either $\mathrm{char}(F) = 0$ or
$(d - 1) / 2 < \mathrm{char}(F)$. -/
theorem ringChar_eq_zero_or_pred_div_two_lt_of_typeIIIMinus {P : ParamArray F d}
    (hP : P.IsAdmissible) (hT : HasParamArrayType P .typeIIIMinus) :
    ringChar F = 0 ∨ (d - 1) / 2 < ringChar F := by
  rcases hT with ⟨hd, hβ, _, _⟩
  rcases Nat.eq_zero_or_pos (ringChar F) with hp0 | hp_pos
  · exact Or.inl hp0
  · refine Or.inr (lt_of_not_ge fun hpd ↦ ?_)
    let p := ringChar F
    have h0 := theta_two_mul_sub_zero_of_fundConst_eq_neg_two hP hd hβ p (by omega)
    rw [(ringChar.spec F p).mpr dvd_rfl, zero_mul, sub_eq_zero] at h0
    exact absurd (congrArg Fin.val (hP.1.1 h0)) (by simp [p]; omega)

/-- Type $\mathrm{IV}$ diameter determination: every admissible type-$\mathrm{IV}$ parameter array
has diameter $d = 3$. -/
theorem diameter_eq_three_of_typeIV {P : ParamArray F d} (hP : P.IsAdmissible)
    (hT : HasParamArrayType P .typeIV) : d = 3 := by
  rcases hT with ⟨hd, hβ, hc⟩
  by_contra hd_ne
  have hβ0 : P.fundConst hd = 0 := hβ.trans (two_eq_zero_of_char_eq_two hc)
  have eq0 := hP.isBetaGammaRecurrent_theta hd 0 (by omega)
  have eq2 := hP.isBetaGammaRecurrent_theta hd 2 (by omega)
  rw [hβ0, show P.theta ⟨0, by omega⟩ = P.theta 0 from rfl] at eq0
  rw [hβ0] at eq2
  have hθ40 : P.theta ⟨4, by omega⟩ = P.theta 0 := by linear_combination eq2 - eq0
  exact absurd (congrArg Fin.val (hP.1.1 hθ40)) (by simp)

end TypeParameterConstraints

section RSTCoefficientsAndDenominators

variable {F : Type*} [Field F] {d : ℕ}

/-- Type-$\mathrm{I}$ coefficient $R_i$ (`i = (k : ℕ) + 1` for `k : Fin d`). -/
noncomputable def rstRTypeI (q : F) (d : ℕ) (k : Fin d) : F :=
  let i : ℤ := (k : ℕ) + 1
  (q ^ i - q ^ (-i)) ^ 2 * (q ^ ((d : ℤ) - i) - q ^ (i - (d : ℤ))) *
      (q ^ ((d : ℤ) - i + 1) - q ^ (i - (d : ℤ) - 1)) /
    ((q - q⁻¹) ^ 2 * (q ^ (d : ℤ) - q ^ (-(d : ℤ))) *
      (q ^ ((d : ℤ) - 1) - q ^ (1 - (d : ℤ))))

/-- Definitional expansion of `rstRTypeI`. -/
theorem rstRTypeI_def (q : F) (d : ℕ) (k : Fin d) :
    rstRTypeI q d k =
      let i : ℤ := (k : ℕ) + 1
      (q ^ i - q ^ (-i)) ^ 2 * (q ^ ((d : ℤ) - i) - q ^ (i - (d : ℤ))) *
          (q ^ ((d : ℤ) - i + 1) - q ^ (i - (d : ℤ) - 1)) /
        ((q - q⁻¹) ^ 2 * (q ^ (d : ℤ) - q ^ (-(d : ℤ))) *
          (q ^ ((d : ℤ) - 1) - q ^ (1 - (d : ℤ)))) := rfl

/-- Type-$\mathrm{I}$ coefficient $S_i$ (`i = (k : ℕ) + 1` for `k : Fin d`). -/
noncomputable def rstSTypeI (q : F) (d : ℕ) (k : Fin d) : F :=
  let i : ℤ := (k : ℕ) + 1
  (q ^ ((d : ℤ) - i + 1) - q ^ (i - (d : ℤ) - 1)) ^ 2 * (q ^ i - q ^ (-i)) *
      (q ^ (i - 1) - q ^ (1 - i)) /
    ((q - q⁻¹) ^ 2 * (q ^ (d : ℤ) - q ^ (-(d : ℤ))) *
      (q ^ ((d : ℤ) - 1) - q ^ (1 - (d : ℤ))))

/-- Definitional expansion of `rstSTypeI`. -/
theorem rstSTypeI_def (q : F) (d : ℕ) (k : Fin d) :
    rstSTypeI q d k =
      let i : ℤ := (k : ℕ) + 1
      (q ^ ((d : ℤ) - i + 1) - q ^ (i - (d : ℤ) - 1)) ^ 2 * (q ^ i - q ^ (-i)) *
          (q ^ (i - 1) - q ^ (1 - i)) /
        ((q - q⁻¹) ^ 2 * (q ^ (d : ℤ) - q ^ (-(d : ℤ))) *
          (q ^ ((d : ℤ) - 1) - q ^ (1 - (d : ℤ)))) := rfl

/-- Type-$\mathrm{I}$ coefficient $T_i$ (`i = (k : ℕ) + 1` for `k : Fin d`). -/
noncomputable def rstTTypeI (q : F) (d : ℕ) (k : Fin d) : F :=
  let i : ℤ := (k : ℕ) + 1
  (q ^ i - q ^ (-i)) * (q ^ (i - 1) - q ^ (1 - i)) *
      (q ^ ((d : ℤ) - i) - q ^ (i - (d : ℤ))) *
      (q ^ ((d : ℤ) - i + 1) - q ^ (i - (d : ℤ) - 1)) /
    ((q - q⁻¹) ^ 2 * (q ^ (2 : ℤ) - q ^ (-2 : ℤ)) ^ 2)

/-- Definitional expansion of `rstTTypeI`. -/
theorem rstTTypeI_def (q : F) (d : ℕ) (k : Fin d) :
    rstTTypeI q d k =
      let i : ℤ := (k : ℕ) + 1
      (q ^ i - q ^ (-i)) * (q ^ (i - 1) - q ^ (1 - i)) *
          (q ^ ((d : ℤ) - i) - q ^ (i - (d : ℤ))) *
          (q ^ ((d : ℤ) - i + 1) - q ^ (i - (d : ℤ) - 1)) /
        ((q - q⁻¹) ^ 2 * (q ^ (2 : ℤ) - q ^ (-2 : ℤ)) ^ 2) := rfl

private lemma inv_zpow_sub_pair (q : F) {a b : ℤ} (hab : b = -a) :
    (q⁻¹) ^ a - (q⁻¹) ^ b = -(q ^ a - q ^ b) := by
  subst hab; rw [inv_zpow, inv_zpow, ← zpow_neg, ← zpow_neg, neg_neg, neg_sub]

private lemma neg_zpow_sub_pair (q : F) {a b : ℤ} (hab : b = -a) :
    (-q) ^ a - (-q) ^ b = (-1 : F) ^ a * (q ^ a - q ^ b) := by
  subst hab
  have hmul : ∀ m : ℤ, (-q) ^ m = (-1 : F) ^ m * q ^ m := fun m ↦ by
    rw [show -q = (-1 : F) * q by ring, mul_zpow]
  have hn : (-1 : F) ^ (-a) = (-1 : F) ^ a := by rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]
  rw [hmul a, hmul (-a), hn, mul_sub]

private lemma neg_one_zpow_even {m : ℤ} (k : ℤ) (hm : m = 2 * k) : (-1 : F) ^ m = 1 := by
  subst hm; rw [zpow_mul]; simp

private lemma neg_one_zpow_odd {m : ℤ} (k : ℤ) (hm : m = 2 * k + 1) : (-1 : F) ^ m = -1 := by
  subst hm; rw [zpow_add₀ (neg_ne_zero.mpr one_ne_zero), zpow_mul]; simp

/-- Invariance of `rstRTypeI` under $q \mapsto q^{-1}$. -/
@[simp, grind =]
theorem rstRTypeI_inv (q : F) (d : ℕ) (k : Fin d) :
    rstRTypeI q⁻¹ d k = rstRTypeI q d k := by
  dsimp only [rstRTypeI]
  rw [inv_inv, inv_zpow_sub_pair q rfl, inv_zpow_sub_pair q (by omega),
    inv_zpow_sub_pair q (by omega), inv_zpow_sub_pair q rfl, inv_zpow_sub_pair q (by omega)]
  congr 1 <;> ring

/-- Invariance of `rstSTypeI` under $q \mapsto q^{-1}$. -/
@[simp, grind =]
theorem rstSTypeI_inv (q : F) (d : ℕ) (k : Fin d) :
    rstSTypeI q⁻¹ d k = rstSTypeI q d k := by
  dsimp only [rstSTypeI]
  rw [inv_inv, inv_zpow_sub_pair q (by omega), inv_zpow_sub_pair q rfl,
    inv_zpow_sub_pair q (by omega), inv_zpow_sub_pair q rfl, inv_zpow_sub_pair q (by omega)]
  congr 1 <;> ring

/-- Invariance of `rstTTypeI` under $q \mapsto q^{-1}$. -/
@[simp, grind =]
theorem rstTTypeI_inv (q : F) (d : ℕ) (k : Fin d) :
    rstTTypeI q⁻¹ d k = rstTTypeI q d k := by
  dsimp only [rstTTypeI]
  rw [inv_inv, inv_zpow_sub_pair q rfl, inv_zpow_sub_pair q (by omega),
    inv_zpow_sub_pair q (by omega), inv_zpow_sub_pair q (by omega),
    inv_zpow_sub_pair q (a := 2) (b := -2) rfl]
  congr 1 <;> ring

/-- Invariance of `rstRTypeI` under $q \mapsto -q$. -/
@[simp, grind =]
theorem rstRTypeI_neg (q : F) (d : ℕ) (k : Fin d) :
    rstRTypeI (-q) d k = rstRTypeI q d k := by
  dsimp only [rstRTypeI]
  let i : ℤ := (k : ℕ) + 1
  have hn1 : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  rw [inv_neg, show -q - -q⁻¹ = -(q - q⁻¹) by ring,
    neg_zpow_sub_pair q (a := i) rfl, neg_zpow_sub_pair q (a := (d : ℤ) - i) (by omega),
    neg_zpow_sub_pair q (a := (d : ℤ) - i + 1) (by omega), neg_zpow_sub_pair q (a := (d : ℤ)) rfl,
    neg_zpow_sub_pair q (a := (d : ℤ) - 1) (by omega)]
  have hs1 : ((-1 : F) ^ i) ^ 2 * (-1 : F) ^ ((d : ℤ) - i) *
      (-1 : F) ^ ((d : ℤ) - i + 1) = -1 := by
    rw [← zpow_natCast ((-1 : F) ^ i) 2, ← zpow_mul, ← zpow_add₀ hn1, ← zpow_add₀ hn1]
    exact neg_one_zpow_odd d (by ring)
  have hs2 : (-1 : F) ^ (d : ℤ) * (-1 : F) ^ ((d : ℤ) - 1) = -1 := by
    rw [← zpow_add₀ hn1]; exact neg_one_zpow_odd (d - 1) (by ring)
  have hnum : ((-1 : F) ^ i * (q ^ i - q ^ (-i))) ^ 2 *
      ((-1 : F) ^ ((d : ℤ) - i) * (q ^ ((d : ℤ) - i) - q ^ (i - (d : ℤ)))) *
      ((-1 : F) ^ ((d : ℤ) - i + 1) * (q ^ ((d : ℤ) - i + 1) - q ^ (i - (d : ℤ) - 1))) =
      -((q ^ i - q ^ (-i)) ^ 2 * (q ^ ((d : ℤ) - i) - q ^ (i - (d : ℤ))) *
        (q ^ ((d : ℤ) - i + 1) - q ^ (i - (d : ℤ) - 1))) := by
    linear_combination ((q ^ i - q ^ (-i)) ^ 2 * (q ^ ((d : ℤ) - i) - q ^ (i - (d : ℤ))) *
      (q ^ ((d : ℤ) - i + 1) - q ^ (i - (d : ℤ) - 1))) * hs1
  have hden : (-(q - q⁻¹)) ^ 2 * ((-1 : F) ^ (d : ℤ) * (q ^ (d : ℤ) - q ^ (-(d : ℤ)))) *
      ((-1 : F) ^ ((d : ℤ) - 1) * (q ^ ((d : ℤ) - 1) - q ^ (1 - (d : ℤ)))) =
      -((q - q⁻¹) ^ 2 * (q ^ (d : ℤ) - q ^ (-(d : ℤ))) *
        (q ^ ((d : ℤ) - 1) - q ^ (1 - (d : ℤ)))) := by
    linear_combination ((q - q⁻¹) ^ 2 * (q ^ (d : ℤ) - q ^ (-(d : ℤ))) *
      (q ^ ((d : ℤ) - 1) - q ^ (1 - (d : ℤ)))) * hs2
  rw [hnum, hden, neg_div_neg_eq]

/-- Invariance of `rstSTypeI` under $q \mapsto -q$. -/
@[simp, grind =]
theorem rstSTypeI_neg (q : F) (d : ℕ) (k : Fin d) :
    rstSTypeI (-q) d k = rstSTypeI q d k := by
  dsimp only [rstSTypeI]
  let i : ℤ := (k : ℕ) + 1
  have hn1 : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  rw [inv_neg, show -q - -q⁻¹ = -(q - q⁻¹) by ring,
    neg_zpow_sub_pair q (a := (d : ℤ) - i + 1) (by omega), neg_zpow_sub_pair q (a := i) rfl,
    neg_zpow_sub_pair q (a := i - 1) (by omega), neg_zpow_sub_pair q (a := (d : ℤ)) rfl,
    neg_zpow_sub_pair q (a := (d : ℤ) - 1) (by omega)]
  have hs1 : ((-1 : F) ^ ((d : ℤ) - i + 1)) ^ 2 * (-1 : F) ^ i * (-1 : F) ^ (i - 1) = -1 := by
    rw [← zpow_natCast ((-1 : F) ^ ((d : ℤ) - i + 1)) 2, ← zpow_mul, ← zpow_add₀ hn1,
      ← zpow_add₀ hn1]
    exact neg_one_zpow_odd (d - i + 1 + i - 1) (by ring)
  have hs2 : (-1 : F) ^ (d : ℤ) * (-1 : F) ^ ((d : ℤ) - 1) = -1 := by
    rw [← zpow_add₀ hn1]; exact neg_one_zpow_odd (d - 1) (by ring)
  have hnum :
      ((-1 : F) ^ ((d : ℤ) - i + 1) * (q ^ ((d : ℤ) - i + 1) - q ^ (i - (d : ℤ) - 1))) ^ 2 *
        ((-1 : F) ^ i * (q ^ i - q ^ (-i))) *
        ((-1 : F) ^ (i - 1) * (q ^ (i - 1) - q ^ (1 - i))) =
      -((q ^ ((d : ℤ) - i + 1) - q ^ (i - (d : ℤ) - 1)) ^ 2 * (q ^ i - q ^ (-i)) *
        (q ^ (i - 1) - q ^ (1 - i))) := by
    linear_combination ((q ^ ((d : ℤ) - i + 1) - q ^ (i - (d : ℤ) - 1)) ^ 2 *
      (q ^ i - q ^ (-i)) * (q ^ (i - 1) - q ^ (1 - i))) * hs1
  have hden : (-(q - q⁻¹)) ^ 2 * ((-1 : F) ^ (d : ℤ) * (q ^ (d : ℤ) - q ^ (-(d : ℤ)))) *
      ((-1 : F) ^ ((d : ℤ) - 1) * (q ^ ((d : ℤ) - 1) - q ^ (1 - (d : ℤ)))) =
      -((q - q⁻¹) ^ 2 * (q ^ (d : ℤ) - q ^ (-(d : ℤ))) *
        (q ^ ((d : ℤ) - 1) - q ^ (1 - (d : ℤ)))) := by
    linear_combination ((q - q⁻¹) ^ 2 * (q ^ (d : ℤ) - q ^ (-(d : ℤ))) *
      (q ^ ((d : ℤ) - 1) - q ^ (1 - (d : ℤ)))) * hs2
  rw [hnum, hden, neg_div_neg_eq]

/-- Invariance of `rstTTypeI` under $q \mapsto -q$. -/
@[simp, grind =]
theorem rstTTypeI_neg (q : F) (d : ℕ) (k : Fin d) :
    rstTTypeI (-q) d k = rstTTypeI q d k := by
  dsimp only [rstTTypeI]
  let i : ℤ := (k : ℕ) + 1
  have hn1 : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  rw [inv_neg, show -q - -q⁻¹ = -(q - q⁻¹) by ring,
    neg_zpow_sub_pair q (a := i) rfl, neg_zpow_sub_pair q (a := i - 1) (by omega),
    neg_zpow_sub_pair q (a := (d : ℤ) - i) (by omega),
    neg_zpow_sub_pair q (a := (d : ℤ) - i + 1) (by omega),
    neg_zpow_sub_pair q (a := 2) (b := -2) rfl, show (-1 : F) ^ (2 : ℤ) = 1 by simp]
  have hs1 : (-1 : F) ^ i * (-1 : F) ^ (i - 1) * (-1 : F) ^ ((d : ℤ) - i) *
      (-1 : F) ^ ((d : ℤ) - i + 1) = 1 := by
    rw [← zpow_add₀ hn1, ← zpow_add₀ hn1, ← zpow_add₀ hn1]; exact neg_one_zpow_even d (by ring)
  congr 1
  · linear_combination ((q ^ i - q ^ (-i)) * (q ^ (i - 1) - q ^ (1 - i)) *
      (q ^ ((d : ℤ) - i) - q ^ (i - (d : ℤ))) *
      (q ^ ((d : ℤ) - i + 1) - q ^ (i - (d : ℤ) - 1))) * hs1
  · ring

private lemma eq_or_neg_or_inv_of_sq_add_inv_eq {q₁ q₂ : F} (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0)
    (hβ : q₁ ^ 2 + (q₁ ^ 2)⁻¹ = q₂ ^ 2 + (q₂ ^ 2)⁻¹) :
    q₂ = q₁ ∨ q₂ = -q₁ ∨ q₂ = q₁⁻¹ ∨ q₂ = -q₁⁻¹ := by
  have hfac : (q₂ - q₁) * (q₂ + q₁) * (q₂ * q₁ - 1) * (q₂ * q₁ + 1) = 0 := by
    linear_combination -q₁ ^ 2 * q₂ ^ 2 * hβ + q₂ ^ 2 * mul_inv_cancel₀ (pow_ne_zero 2 hq₁) -
      q₁ ^ 2 * mul_inv_cancel₀ (pow_ne_zero 2 hq₂)
  rcases mul_eq_zero.mp hfac with hfac3 | h4
  · rcases mul_eq_zero.mp hfac3 with hfac2 | h3
    · rcases mul_eq_zero.mp hfac2 with h1 | h2
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (Or.inl (eq_neg_of_add_eq_zero_left h2))
    · exact Or.inr (Or.inr (Or.inl (mul_right_cancel₀ hq₁
        (by rw [inv_mul_cancel₀ hq₁]; linear_combination h3))))
  · exact Or.inr (Or.inr (Or.inr (mul_right_cancel₀ hq₁
      (by rw [neg_mul, inv_mul_cancel₀ hq₁]; linear_combination h4))))

/-- Invariance of `rstRTypeI` under replacing $q_1$ by $q_2 \neq 0$ with
$q_1^2 + (q_1^2)^{-1} = q_2^2 + (q_2^2)^{-1}$. -/
theorem rstRTypeI_eq_of_sq_add_inv_eq {q₁ q₂ : F} (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0)
    (hβ : q₁ ^ 2 + (q₁ ^ 2)⁻¹ = q₂ ^ 2 + (q₂ ^ 2)⁻¹) (d : ℕ) (k : Fin d) :
    rstRTypeI q₁ d k = rstRTypeI q₂ d k := by
  rcases eq_or_neg_or_inv_of_sq_add_inv_eq hq₁ hq₂ hβ with rfl | rfl | rfl | rfl <;> simp

/-- Invariance of `rstSTypeI` under replacing $q_1$ by $q_2 \neq 0$ with
$q_1^2 + (q_1^2)^{-1} = q_2^2 + (q_2^2)^{-1}$. -/
theorem rstSTypeI_eq_of_sq_add_inv_eq {q₁ q₂ : F} (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0)
    (hβ : q₁ ^ 2 + (q₁ ^ 2)⁻¹ = q₂ ^ 2 + (q₂ ^ 2)⁻¹) (d : ℕ) (k : Fin d) :
    rstSTypeI q₁ d k = rstSTypeI q₂ d k := by
  rcases eq_or_neg_or_inv_of_sq_add_inv_eq hq₁ hq₂ hβ with rfl | rfl | rfl | rfl <;> simp

/-- Invariance of `rstTTypeI` under replacing $q_1$ by $q_2 \neq 0$ with
$q_1^2 + (q_1^2)^{-1} = q_2^2 + (q_2^2)^{-1}$. -/
theorem rstTTypeI_eq_of_sq_add_inv_eq {q₁ q₂ : F} (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0)
    (hβ : q₁ ^ 2 + (q₁ ^ 2)⁻¹ = q₂ ^ 2 + (q₂ ^ 2)⁻¹) (d : ℕ) (k : Fin d) :
    rstTTypeI q₁ d k = rstTTypeI q₂ d k := by
  rcases eq_or_neg_or_inv_of_sq_add_inv_eq hq₁ hq₂ hβ with rfl | rfl | rfl | rfl <;> simp

/-- Combined $q$-choice invariance of `(rstRTypeI, rstSTypeI, rstTTypeI)`. -/
theorem rstTypeI_eq_of_sq_add_inv_eq {q₁ q₂ : F} (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0)
    (hβ : q₁ ^ 2 + (q₁ ^ 2)⁻¹ = q₂ ^ 2 + (q₂ ^ 2)⁻¹) (d : ℕ) (k : Fin d) :
    rstRTypeI q₁ d k = rstRTypeI q₂ d k ∧
      rstSTypeI q₁ d k = rstSTypeI q₂ d k ∧
      rstTTypeI q₁ d k = rstTTypeI q₂ d k :=
  ⟨rstRTypeI_eq_of_sq_add_inv_eq hq₁ hq₂ hβ d k,
    rstSTypeI_eq_of_sq_add_inv_eq hq₁ hq₂ hβ d k,
    rstTTypeI_eq_of_sq_add_inv_eq hq₁ hq₂ hβ d k⟩

/-- Type-$\mathrm{II}$ coefficient $R_i = i^2 (d - i)(d - i + 1) / (d(d - 1))$
(`i = (k : ℕ) + 1` for `k : Fin d`). -/
noncomputable def rstRTypeII (d : ℕ) (k : Fin d) : F :=
  let i : F := (k : ℕ) + 1
  i ^ 2 * ((d : F) - i) * ((d : F) - i + 1) / ((d : F) * ((d : F) - 1))

/-- Definitional expansion of `rstRTypeII`. -/
theorem rstRTypeII_def (d : ℕ) (k : Fin d) :
    (rstRTypeII d k : F) =
      let i : F := (k : ℕ) + 1
      i ^ 2 * ((d : F) - i) * ((d : F) - i + 1) / ((d : F) * ((d : F) - 1)) := rfl

/-- Type-$\mathrm{II}$ coefficient $S_i = i(i - 1)(d - i + 1)^2 / (d(d - 1))$
(`i = (k : ℕ) + 1` for `k : Fin d`). -/
noncomputable def rstSTypeII (d : ℕ) (k : Fin d) : F :=
  let i : F := (k : ℕ) + 1
  i * (i - 1) * ((d : F) - i + 1) ^ 2 / ((d : F) * ((d : F) - 1))

/-- Definitional expansion of `rstSTypeII`. -/
theorem rstSTypeII_def (d : ℕ) (k : Fin d) :
    (rstSTypeII d k : F) =
      let i : F := (k : ℕ) + 1
      i * (i - 1) * ((d : F) - i + 1) ^ 2 / ((d : F) * ((d : F) - 1)) := rfl

/-- Type-$\mathrm{II}$ coefficient $T_i = i(i - 1)(d - i)(d - i + 1) / 4$
(`i = (k : ℕ) + 1` for `k : Fin d`). -/
noncomputable def rstTTypeII (d : ℕ) (k : Fin d) : F :=
  let i : F := (k : ℕ) + 1
  i * (i - 1) * ((d : F) - i) * ((d : F) - i + 1) / 4

/-- Definitional expansion of `rstTTypeII`. -/
theorem rstTTypeII_def (d : ℕ) (k : Fin d) :
    (rstTTypeII d k : F) =
      let i : F := (k : ℕ) + 1
      i * (i - 1) * ((d : F) - i) * ((d : F) - i + 1) / 4 := rfl

/-- Type-$\mathrm{III}^+$ coefficient $R_i$ (`0` for $i$ even, $(d - i + 1) / d$ for $i$ odd,
where `i = (k : ℕ) + 1`). -/
noncomputable def rstRTypeIIIPlus (d : ℕ) (k : Fin d) : F :=
  let i : F := (k : ℕ) + 1
  if Even ((k : ℕ) + 1) then 0 else ((d : F) - i + 1) / (d : F)

/-- Definitional expansion of `rstRTypeIIIPlus`. -/
theorem rstRTypeIIIPlus_def (d : ℕ) (k : Fin d) :
    (rstRTypeIIIPlus d k : F) =
      let i : F := (k : ℕ) + 1
      if Even ((k : ℕ) + 1) then 0 else ((d : F) - i + 1) / (d : F) := rfl

/-- Type-$\mathrm{III}^+$ coefficient $S_i$ ($i / d$ for $i$ even, `0` for $i$ odd, where
`i = (k : ℕ) + 1`). -/
noncomputable def rstSTypeIIIPlus (d : ℕ) (k : Fin d) : F :=
  let i : F := (k : ℕ) + 1
  if Even ((k : ℕ) + 1) then i / (d : F) else 0

/-- Definitional expansion of `rstSTypeIIIPlus`. -/
theorem rstSTypeIIIPlus_def (d : ℕ) (k : Fin d) :
    (rstSTypeIIIPlus d k : F) =
      let i : F := (k : ℕ) + 1
      if Even ((k : ℕ) + 1) then i / (d : F) else 0 := rfl

/-- Type-$\mathrm{III}^+$ coefficient $T_i$ ($-i(d - i) / 4$ for $i$ even,
$-(i - 1)(d - i + 1) / 4$ for $i$ odd, where `i = (k : ℕ) + 1`). -/
noncomputable def rstTTypeIIIPlus (d : ℕ) (k : Fin d) : F :=
  let i : F := (k : ℕ) + 1
  if Even ((k : ℕ) + 1) then -(i * ((d : F) - i)) / 4
  else -((i - 1) * ((d : F) - i + 1)) / 4

/-- Definitional expansion of `rstTTypeIIIPlus`. -/
theorem rstTTypeIIIPlus_def (d : ℕ) (k : Fin d) :
    (rstTTypeIIIPlus d k : F) =
      let i : F := (k : ℕ) + 1
      if Even ((k : ℕ) + 1) then -(i * ((d : F) - i)) / 4
      else -((i - 1) * ((d : F) - i + 1)) / 4 := rfl

/-- Type-$\mathrm{III}^-$ coefficient $R_i$ (`0` for $i$ even, $(d - i) / (d - 1)$ for $i$ odd,
where `i = (k : ℕ) + 1`). -/
noncomputable def rstRTypeIIIMinus (d : ℕ) (k : Fin d) : F :=
  let i : F := (k : ℕ) + 1
  if Even ((k : ℕ) + 1) then 0 else ((d : F) - i) / ((d : F) - 1)

/-- Definitional expansion of `rstRTypeIIIMinus`. -/
theorem rstRTypeIIIMinus_def (d : ℕ) (k : Fin d) :
    (rstRTypeIIIMinus d k : F) =
      let i : F := (k : ℕ) + 1
      if Even ((k : ℕ) + 1) then 0 else ((d : F) - i) / ((d : F) - 1) := rfl

/-- Type-$\mathrm{III}^-$ coefficient $S_i$ (`0` for $i$ even, $(i - 1) / (d - 1)$ for $i$ odd,
where `i = (k : ℕ) + 1`). -/
noncomputable def rstSTypeIIIMinus (d : ℕ) (k : Fin d) : F :=
  let i : F := (k : ℕ) + 1
  if Even ((k : ℕ) + 1) then 0 else (i - 1) / ((d : F) - 1)

/-- Definitional expansion of `rstSTypeIIIMinus`. -/
theorem rstSTypeIIIMinus_def (d : ℕ) (k : Fin d) :
    (rstSTypeIIIMinus d k : F) =
      let i : F := (k : ℕ) + 1
      if Even ((k : ℕ) + 1) then 0 else (i - 1) / ((d : F) - 1) := rfl

/-- Type-$\mathrm{III}^-$ coefficient $T_i$ ($i(d - i + 1) / 4$ for $i$ even,
$(i - 1)(d - i) / 4$ for $i$ odd, where `i = (k : ℕ) + 1`). -/
noncomputable def rstTTypeIIIMinus (d : ℕ) (k : Fin d) : F :=
  let i : F := (k : ℕ) + 1
  if Even ((k : ℕ) + 1) then i * ((d : F) - i + 1) / 4
  else (i - 1) * ((d : F) - i) / 4

/-- Definitional expansion of `rstTTypeIIIMinus`. -/
theorem rstTTypeIIIMinus_def (d : ℕ) (k : Fin d) :
    (rstTTypeIIIMinus d k : F) =
      let i : F := (k : ℕ) + 1
      if Even ((k : ℕ) + 1) then i * ((d : F) - i + 1) / 4
      else (i - 1) * ((d : F) - i) / 4 := rfl

/-- Type-$\mathrm{IV}$ coefficient vector $(R_1, R_2, R_3) = (1, 0, 0)$ on `Fin 3`. -/
def rstRTypeIV : Fin 3 → F := ![1, 0, 0]

/-- Definitional expansion of `rstRTypeIV`. -/
theorem rstRTypeIV_def : (rstRTypeIV : Fin 3 → F) = ![1, 0, 0] := rfl

/-- Type-$\mathrm{IV}$ coefficient vector $(S_1, S_2, S_3) = (0, 0, 1)$ on `Fin 3`. -/
def rstSTypeIV : Fin 3 → F := ![0, 0, 1]

/-- Definitional expansion of `rstSTypeIV`. -/
theorem rstSTypeIV_def : (rstSTypeIV : Fin 3 → F) = ![0, 0, 1] := rfl

/-- Type-$\mathrm{IV}$ coefficient vector $(T_1, T_2, T_3) = (0, 1, 0)$ on `Fin 3`. -/
def rstTTypeIV : Fin 3 → F := ![0, 1, 0]

/-- Definitional expansion of `rstTTypeIV`. -/
theorem rstTTypeIV_def : (rstTTypeIV : Fin 3 → F) = ![0, 1, 0] := rfl

/-- Evaluation of `(rstRTypeIV, rstSTypeIV, rstTTypeIV)` at the three indices of `Fin 3`. -/
theorem rstTypeIV_apply :
    (rstRTypeIV : Fin 3 → F) 0 = 1 ∧ (rstRTypeIV : Fin 3 → F) 1 = 0 ∧
      (rstRTypeIV : Fin 3 → F) 2 = 0 ∧
      (rstSTypeIV : Fin 3 → F) 0 = 0 ∧ (rstSTypeIV : Fin 3 → F) 1 = 0 ∧
      (rstSTypeIV : Fin 3 → F) 2 = 1 ∧
      (rstTTypeIV : Fin 3 → F) 0 = 0 ∧ (rstTTypeIV : Fin 3 → F) 1 = 1 ∧
      (rstTTypeIV : Fin 3 → F) 2 = 0 := by
  simp [rstRTypeIV, rstSTypeIV, rstTTypeIV]

/-- The `(R, S, T)` split-product relation expressing $\varphi_i \phi_i$ ($1 \le i \le d$) for a
parameter array $P$ of diameter $d \ge 3$ as a linear combination of $\varphi_1 \phi_1$,
$\varphi_d \phi_d$, and the invariant value $\kappa$. -/
def SatisfiesRSTEquation (P : ParamArray F d) (hd : 3 ≤ d) (R S T : Fin d → F) : Prop :=
  ∀ k : Fin d,
    P.varphi k * P.phi k /
        ((P.thetaStar k.castSucc - P.thetaStar (Fin.last d)) *
          (P.thetaStar k.succ - P.thetaStar 0)) =
      R k * P.varphi ⟨0, by omega⟩ * P.phi ⟨0, by omega⟩ /
          ((P.thetaStar k.succ - P.thetaStar 0) * (P.thetaStar 0 - P.thetaStar (Fin.last d))) +
        S k * P.varphi ⟨d - 1, by omega⟩ * P.phi ⟨d - 1, by omega⟩ /
          ((P.thetaStar (Fin.last d) - P.thetaStar k.castSucc) *
            (P.thetaStar 0 - P.thetaStar (Fin.last d))) +
        T k * P.invVal hd

/-- Definitional expansion of `SatisfiesRSTEquation`. -/
theorem satisfiesRSTEquation_def (P : ParamArray F d) (hd : 3 ≤ d) (R S T : Fin d → F) :
    SatisfiesRSTEquation P hd R S T ↔
      ∀ k : Fin d,
        P.varphi k * P.phi k /
            ((P.thetaStar k.castSucc - P.thetaStar (Fin.last d)) *
              (P.thetaStar k.succ - P.thetaStar 0)) =
          R k * P.varphi ⟨0, by omega⟩ * P.phi ⟨0, by omega⟩ /
              ((P.thetaStar k.succ - P.thetaStar 0) *
                (P.thetaStar 0 - P.thetaStar (Fin.last d))) +
            S k * P.varphi ⟨d - 1, by omega⟩ * P.phi ⟨d - 1, by omega⟩ /
              ((P.thetaStar (Fin.last d) - P.thetaStar k.castSucc) *
                (P.thetaStar 0 - P.thetaStar (Fin.last d))) +
            T k * P.invVal hd := Iff.rfl

/-- Nonvanishing of all denominators in `rstRTypeI`, `rstSTypeI`, and `rstTTypeI` for an
admissible type-$\mathrm{I}$ parameter array. -/
theorem rstTypeI_denom_ne_zero {P : ParamArray F d} (hP : P.IsAdmissible)
    (hT : HasParamArrayType P .typeI) (hd : 3 ≤ d) {q : F} (hq : q ≠ 0)
    (hβ : P.fundConst hd = q ^ 2 + (q ^ 2)⁻¹) :
    (q - q⁻¹) ≠ 0 ∧
      (q ^ (2 : ℤ) - q ^ (-2 : ℤ)) ≠ 0 ∧
      (q ^ (d : ℤ) - q ^ (-(d : ℤ))) ≠ 0 ∧
      (q ^ ((d : ℤ) - 1) - q ^ (1 - (d : ℤ))) ≠ 0 ∧
      (q - q⁻¹) ^ 2 * (q ^ (d : ℤ) - q ^ (-(d : ℤ))) *
        (q ^ ((d : ℤ) - 1) - q ^ (1 - (d : ℤ))) ≠ 0 ∧
      (q - q⁻¹) ^ 2 * (q ^ (2 : ℤ) - q ^ (-2 : ℤ)) ^ 2 ≠ 0 := by
  have h1 : q - q⁻¹ ≠ 0 := by
    simpa using typeI_q_zpow_sub_neg_ne_zero hP hT hq hβ (i := 1) le_rfl (by omega)
  have h2 : q ^ (2 : ℤ) - q ^ (-2 : ℤ) ≠ 0 := by
    simpa using typeI_q_zpow_sub_neg_ne_zero hP hT hq hβ (i := 2) (by omega) (by omega)
  have hd_ne : q ^ (d : ℤ) - q ^ (-(d : ℤ)) ≠ 0 :=
    typeI_q_zpow_sub_neg_ne_zero hP hT hq hβ (i := d) (by omega) le_rfl
  have hd1_ne : q ^ ((d : ℤ) - 1) - q ^ (1 - (d : ℤ)) ≠ 0 := by
    have h := typeI_q_zpow_sub_neg_ne_zero hP hT hq hβ (i := d - 1) (by omega) (by omega)
    rwa [show ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 by omega,
      show -((d : ℤ) - 1) = 1 - (d : ℤ) by ring] at h
  exact ⟨h1, h2, hd_ne, hd1_ne,
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h1) hd_ne) hd1_ne,
    mul_ne_zero (pow_ne_zero 2 h1) (pow_ne_zero 2 h2)⟩

/-- Nonvanishing of $T_2$ (`k = ⟨1, _⟩`) for an admissible type-$\mathrm{I}$ parameter array. -/
theorem rstTTypeI_one_ne_zero {P : ParamArray F d} (hP : P.IsAdmissible)
    (hT : HasParamArrayType P .typeI) (hd : 3 ≤ d) {q : F} (hq : q ≠ 0)
    (hβ : P.fundConst hd = q ^ 2 + (q ^ 2)⁻¹) :
    rstTTypeI q d ⟨1, by omega⟩ ≠ 0 := by
  rcases rstTypeI_denom_ne_zero hP hT hd hq hβ with ⟨h1, h2, _, hd1_ne, _, hTden⟩
  have hd2_ne : q ^ ((d : ℤ) - 2) - q ^ (2 - (d : ℤ)) ≠ 0 := by
    have h := typeI_q_zpow_sub_neg_ne_zero hP hT hq hβ (i := d - 2) (by omega) (by omega)
    rwa [show ((d - 2 : ℕ) : ℤ) = (d : ℤ) - 2 by omega,
      show -((d : ℤ) - 2) = 2 - (d : ℤ) by ring] at h
  rw [rstTTypeI_def]; dsimp only
  rw [show ((1 : ℕ) : ℤ) + 1 = 2 by ring, show (2 : ℤ) - 1 = 1 by ring,
    show (1 : ℤ) - 2 = -1 by ring, show (d : ℤ) - 2 + 1 = (d : ℤ) - 1 by ring,
    show 2 - (d : ℤ) - 1 = 1 - (d : ℤ) by ring, zpow_one, zpow_neg_one]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h2 h1) hd2_ne) hd1_ne) hTden

/-- Existence of $k : \mathrm{Fin}\,d$ with `rstTTypeI q d k ≠ 0` in type $\mathrm{I}$. -/
theorem exists_rstTTypeI_ne_zero {P : ParamArray F d} (hP : P.IsAdmissible)
    (hT : HasParamArrayType P .typeI) {hd : 3 ≤ d} {q : F} (hq : q ≠ 0)
    (hβ : P.fundConst hd = q ^ 2 + (q ^ 2)⁻¹) :
    ∃ k : Fin d, rstTTypeI q d k ≠ 0 :=
  ⟨⟨1, by omega⟩, rstTTypeI_one_ne_zero hP hT hd hq hβ⟩

/-- Nonvanishing of all denominators in `rstRTypeII`, `rstSTypeII`, and `rstTTypeII` for an
admissible type-$\mathrm{II}$ parameter array. -/
theorem rstTypeII_denom_ne_zero {P : ParamArray F d} (hP : P.IsAdmissible)
    (hT : HasParamArrayType P .typeII) :
    (d : F) ≠ 0 ∧ ((d : F) - 1) ≠ 0 ∧ (d : F) * ((d : F) - 1) ≠ 0 ∧ (4 : F) ≠ 0 := by
  have hc_bound := ringChar_eq_zero_or_lt_of_typeII hP hT
  rcases hT with ⟨hd, _, hc⟩
  have hd_ne : (d : F) ≠ 0 := natCast_ne_zero_of_ringChar_zero_or_gt hc_bound (by omega) le_rfl
  have hd1_ne : (d : F) - 1 ≠ 0 := by
    have h := natCast_ne_zero_of_ringChar_zero_or_gt hc_bound (i := d - 1) (by omega) (by omega)
    rwa [Nat.cast_sub (by omega), Nat.cast_one] at h
  have h2_ne : (2 : F) ≠ 0 := two_ne_zero_of_char_ne_two hc
  exact ⟨hd_ne, hd1_ne, mul_ne_zero hd_ne hd1_ne,
    by simpa [show (4 : F) = 2 * 2 by norm_num] using mul_ne_zero h2_ne h2_ne⟩

/-- Nonvanishing of $T_2$ (`k = ⟨1, _⟩`) for an admissible type-$\mathrm{II}$ parameter array. -/
theorem rstTTypeII_one_ne_zero {P : ParamArray F d} (hP : P.IsAdmissible)
    (hT : HasParamArrayType P .typeII) (hd : 3 ≤ d) :
    (rstTTypeII d ⟨1, by omega⟩ : F) ≠ 0 := by
  have hc_bound := ringChar_eq_zero_or_lt_of_typeII hP hT
  rcases rstTypeII_denom_ne_zero hP hT with ⟨_, hd1_ne, _, h4_ne⟩
  rcases hT with ⟨_, _, hc⟩
  have h2_ne : (2 : F) ≠ 0 := two_ne_zero_of_char_ne_two hc
  have hd2_ne : (d : F) - 2 ≠ 0 := by
    have h := natCast_ne_zero_of_ringChar_zero_or_gt hc_bound (i := d - 2) (by omega) (by omega)
    have hcast : ((d - 2 : ℕ) : F) = (d : F) - 2 := by
      have hd_eq : d = (d - 2) + 2 := by omega
      conv_rhs => rw [hd_eq]
      push_cast; ring
    rwa [hcast] at h
  rw [rstTTypeII_def]; dsimp only
  rw [show ((1 : ℕ) : F) + 1 = 2 by norm_num, show (2 : F) - 1 = 1 by norm_num, mul_one,
    show (d : F) - 2 + 1 = (d : F) - 1 by ring]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero h2_ne hd2_ne) hd1_ne) h4_ne

/-- Existence of $k : \mathrm{Fin}\,d$ with `rstTTypeII d k ≠ 0` in type $\mathrm{II}$. -/
theorem exists_rstTTypeII_ne_zero {P : ParamArray F d} (hP : P.IsAdmissible)
    (hT : HasParamArrayType P .typeII) :
    ∃ k : Fin d, (rstTTypeII d k : F) ≠ 0 := by
  rcases hT with ⟨hd, hβ, hc⟩
  exact ⟨⟨1, by omega⟩, rstTTypeII_one_ne_zero hP ⟨hd, hβ, hc⟩ hd⟩

/-- Nonvanishing of all denominators in `rstRTypeIIIPlus`, `rstSTypeIIIPlus`, and
`rstTTypeIIIPlus` for an admissible type-$\mathrm{III}^+$ parameter array. -/
theorem rstTypeIIIPlus_denom_ne_zero {P : ParamArray F d} (hP : P.IsAdmissible)
    (hT : HasParamArrayType P .typeIIIPlus) :
    (d : F) ≠ 0 ∧ (4 : F) ≠ 0 := by
  have hc_bound := ringChar_eq_zero_or_div_two_lt_of_typeIIIPlus hP hT
  rcases hT with ⟨hd, _, hc, heven⟩
  have h2_ne : (2 : F) ≠ 0 := two_ne_zero_of_char_ne_two hc
  have hhalf_ne : ((d / 2 : ℕ) : F) ≠ 0 :=
    natCast_ne_zero_of_ringChar_zero_or_gt hc_bound (by omega) le_rfl
  have hd_eq : d = 2 * (d / 2) := (Nat.mul_div_cancel' (even_iff_two_dvd.mp heven)).symm
  have hd_ne : (d : F) ≠ 0 := by
    conv_lhs => rw [hd_eq]
    push_cast
    exact mul_ne_zero h2_ne hhalf_ne
  exact ⟨hd_ne, by simpa [show (4 : F) = 2 * 2 by norm_num] using mul_ne_zero h2_ne h2_ne⟩

/-- Nonvanishing of $T_2$ (`k = ⟨1, _⟩`) for an admissible type-$\mathrm{III}^+$ parameter
array. -/
theorem rstTTypeIIIPlus_one_ne_zero {P : ParamArray F d} (hP : P.IsAdmissible)
    (hT : HasParamArrayType P .typeIIIPlus) (hd : 3 ≤ d) :
    (rstTTypeIIIPlus d ⟨1, by omega⟩ : F) ≠ 0 := by
  have hc_bound := ringChar_eq_zero_or_div_two_lt_of_typeIIIPlus hP hT
  rcases rstTypeIIIPlus_denom_ne_zero hP hT with ⟨_, h4_ne⟩
  rcases hT with ⟨_, _, hc, heven⟩
  have h2_ne : (2 : F) ≠ 0 := two_ne_zero_of_char_ne_two hc
  have hd_eq : d = 2 * (d / 2 - 1) + 2 := by have := even_iff_two_dvd.mp heven; omega
  have hhalf1_ne : ((d / 2 - 1 : ℕ) : F) ≠ 0 :=
    natCast_ne_zero_of_ringChar_zero_or_gt hc_bound (by omega) (by omega)
  have hd2_ne : (d : F) - 2 ≠ 0 := by
    have hcast : (d : F) - 2 = 2 * ((d / 2 - 1 : ℕ) : F) := by
      conv_lhs => rw [hd_eq]
      push_cast; ring
    rw [hcast]; exact mul_ne_zero h2_ne hhalf1_ne
  rw [rstTTypeIIIPlus_def]
  simp only [show Even ((1 : ℕ) + 1) by decide, ↓reduceIte,
    show ((1 : ℕ) : F) + 1 = 2 by norm_num]
  exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero h2_ne hd2_ne)) h4_ne

/-- Existence of $k : \mathrm{Fin}\,d$ with `rstTTypeIIIPlus d k ≠ 0` in type $\mathrm{III}^+$. -/
theorem exists_rstTTypeIIIPlus_ne_zero {P : ParamArray F d} (hP : P.IsAdmissible)
    (hT : HasParamArrayType P .typeIIIPlus) :
    ∃ k : Fin d, (rstTTypeIIIPlus d k : F) ≠ 0 := by
  rcases hT with ⟨hd, hβ, hc, hev⟩
  exact ⟨⟨1, by omega⟩, rstTTypeIIIPlus_one_ne_zero hP ⟨hd, hβ, hc, hev⟩ hd⟩

/-- Nonvanishing of all denominators in `rstRTypeIIIMinus`, `rstSTypeIIIMinus`, and
`rstTTypeIIIMinus` for an admissible type-$\mathrm{III}^-$ parameter array. -/
theorem rstTypeIIIMinus_denom_ne_zero {P : ParamArray F d} (hP : P.IsAdmissible)
    (hT : HasParamArrayType P .typeIIIMinus) :
    ((d : F) - 1) ≠ 0 ∧ (4 : F) ≠ 0 := by
  have hc_bound := ringChar_eq_zero_or_pred_div_two_lt_of_typeIIIMinus hP hT
  rcases hT with ⟨hd, _, hc, hodd⟩
  have h2_ne : (2 : F) ≠ 0 := two_ne_zero_of_char_ne_two hc
  have hhalf_ne : (((d - 1) / 2 : ℕ) : F) ≠ 0 :=
    natCast_ne_zero_of_ringChar_zero_or_gt hc_bound (by omega) le_rfl
  have hd1_eq : d = 2 * ((d - 1) / 2) + 1 := by rcases hodd with ⟨m, rfl⟩; omega
  have hd1_ne : (d : F) - 1 ≠ 0 := by
    have hcast : (d : F) - 1 = 2 * (((d - 1) / 2 : ℕ) : F) := by
      conv_lhs => rw [hd1_eq]
      push_cast; ring
    rw [hcast]; exact mul_ne_zero h2_ne hhalf_ne
  exact ⟨hd1_ne, by simpa [show (4 : F) = 2 * 2 by norm_num] using mul_ne_zero h2_ne h2_ne⟩

/-- Nonvanishing of $T_2$ (`k = ⟨1, _⟩`) for an admissible type-$\mathrm{III}^-$ parameter
array. -/
theorem rstTTypeIIIMinus_one_ne_zero {P : ParamArray F d} (hP : P.IsAdmissible)
    (hT : HasParamArrayType P .typeIIIMinus) (hd : 3 ≤ d) :
    (rstTTypeIIIMinus d ⟨1, by omega⟩ : F) ≠ 0 := by
  rcases rstTypeIIIMinus_denom_ne_zero hP hT with ⟨hd1_ne, h4_ne⟩
  rcases hT with ⟨_, _, hc, _⟩
  have h2_ne : (2 : F) ≠ 0 := two_ne_zero_of_char_ne_two hc
  rw [rstTTypeIIIMinus_def]
  simp only [show Even ((1 : ℕ) + 1) by decide, ↓reduceIte,
    show ((1 : ℕ) : F) + 1 = 2 by norm_num, show (d : F) - 2 + 1 = (d : F) - 1 by ring]
  exact div_ne_zero (mul_ne_zero h2_ne hd1_ne) h4_ne

/-- Existence of $k : \mathrm{Fin}\,d$ with `rstTTypeIIIMinus d k ≠ 0` in type
$\mathrm{III}^-$. -/
theorem exists_rstTTypeIIIMinus_ne_zero {P : ParamArray F d} (hP : P.IsAdmissible)
    (hT : HasParamArrayType P .typeIIIMinus) :
    ∃ k : Fin d, (rstTTypeIIIMinus d k : F) ≠ 0 := by
  rcases hT with ⟨hd, hβ, hc, hodd⟩
  exact ⟨⟨1, by omega⟩, rstTTypeIIIMinus_one_ne_zero hP ⟨hd, hβ, hc, hodd⟩ hd⟩

/-- Nonvanishing of $T_2$ (`k = 1 : Fin 3`) for `rstTTypeIV`. -/
theorem rstTTypeIV_one_ne_zero : (rstTTypeIV : Fin 3 → F) 1 ≠ 0 :=
  one_ne_zero

/-- Existence of $k : \mathrm{Fin}\,3$ with `rstTTypeIV k ≠ 0`. -/
theorem exists_rstTTypeIV_ne_zero : ∃ k : Fin 3, (rstTTypeIV : Fin 3 → F) k ≠ 0 :=
  ⟨1, rstTTypeIV_one_ne_zero⟩

end RSTCoefficientsAndDenominators

end Papers.arxiv_2112_13326
