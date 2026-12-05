module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianrui Xie, "On Symmetric Invertible
   Binary Pairing Functions", arXiv:2105.10752 (v1, 2021-05-22),
   https://arxiv.org/abs/2105.10752. Original paper copyright (c) 2021 Jianrui Xie, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode; Section 5). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import PaperLib.Data.Nat.SymmetricPairing
public import Papers.arxiv_2105_10752.Defs
public import Papers.arxiv_2105_10752.SymmetricBijection

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Closed-Form Inversion Formulas, Natural Pairing Corollaries, and Errata

This module formalizes Theorem 5, Corollaries 1–2, Figure 3, the Section 4 generalization to
countable sets of integers, and the concrete errata witnesses and repairs from Jianrui Xie,
*On Symmetric Invertible Binary Pairing Functions* (`arXiv:2105.10752v1`, 2021-05-22), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2105_10752.invFormulaPosInt`, `Papers.arxiv_2105_10752.invFormulaPos`,
  `Papers.arxiv_2105_10752.theorem5_diff_formula`,
  `Papers.arxiv_2105_10752.theorem5_pos_apply`, `Papers.arxiv_2105_10752.theorem5_pos_unique`,
  `Papers.arxiv_2105_10752.theorem5_pos_unique_formula`,
  `Papers.arxiv_2105_10752.theorem5_eq_symmUnpair`:
  closed-form inversion of `PNat.symmPair` on `orderedPairSet`.
* `Papers.arxiv_2105_10752.corollary1_symmPairNat_rat`,
  `Papers.arxiv_2105_10752.corollary1_symmPairNat_comm`,
  `Papers.arxiv_2105_10752.corollary1_symmPairNat_surjective`,
  `Papers.arxiv_2105_10752.corollary1_symmPairNat_ordered_bijective`,
  `Papers.arxiv_2105_10752.corollary1_symmPairNat_sym2_equiv`,
  `Papers.arxiv_2105_10752.corollary1_symmPairNat_pair_properties`,
  `Papers.arxiv_2105_10752.symmPairNat_fig3_rows`:
  shifted symmetric pairing on `ℕ` deduced from `PNat.symmPair` and `10 × 10` table check.
* `Papers.arxiv_2105_10752.invFormulaNatInt`, `Papers.arxiv_2105_10752.invFormulaNat`,
  `Papers.arxiv_2105_10752.corollary2_nat_apply`,
  `Papers.arxiv_2105_10752.corollary2_nat_unique`,
  `Papers.arxiv_2105_10752.corollary2_nat_unique_formula`,
  `Papers.arxiv_2105_10752.corollary2_eq_symmUnpair`:
  closed-form inversion of `Nat.symmPair` on ordered natural pairs.
* `Papers.arxiv_2105_10752.customIntSetSymmPair`,
  `Papers.arxiv_2105_10752.customIntSetSymmPair_comm`,
  `Papers.arxiv_2105_10752.customIntSetSymmPair_surjective`,
  `Papers.arxiv_2105_10752.customIntSetSymmPair_eq_iff`,
  `Papers.arxiv_2105_10752.customIntSetSymmEquiv`,
  `Papers.arxiv_2105_10752.customIntSetSymmEquiv_mk`:
  transfer of symmetric pairing to any countable integer subset `D ≃ ℕ`.
* `Papers.arxiv_2105_10752.erratum_fig1_counterexample`,
  `Papers.arxiv_2105_10752.erratum_thm4_proof_typo_counterexample`,
  `Papers.arxiv_2105_10752.erratum_thm5_proof_case2_counterexample`,
  `Papers.arxiv_2105_10752.erratum_thm5_proof_case2_counterexample_upper`,
  `Papers.arxiv_2105_10752.erratum_thm5_proof_case2_repaired`:
  formal counterexamples and repair for statement and proof discrepancies in `20210522.tex`.

## Source correspondence

* `20210522.tex` (`arXiv:2105.10752v1`):
  - Section 3, `` (lines 416–450): `invFormulaPosInt`,
    `theorem5_diff_formula`, `invFormulaPos`, `theorem5_pos_apply`, `theorem5_pos_unique`,
    `theorem5_pos_unique_formula`, `theorem5_eq_symmUnpair`.
  - Section 3, Corollary 1 (lines 455–460) & Figure 3 (lines 462–480):
    `corollary1_symmPairNat_*`, `symmPairNat_fig3_rows`.
  - Section 3, Corollary 2 (lines 487–503): `invFormulaNatInt`, `invFormulaNat`,
    `corollary2_nat_apply`, `corollary2_nat_unique`, `corollary2_nat_unique_formula`,
    `corollary2_eq_symmUnpair`.
  - Section 4, Conclusions (lines 505–508): `customIntSetSymmPair`,
    `customIntSetSymmPair_comm`, `customIntSetSymmPair_surjective`,
    `customIntSetSymmPair_eq_iff`, `customIntSetSymmEquiv`, `customIntSetSymmEquiv_mk`.

## Formalization Notes

* Section 1, Figure 1 (`20210522.tex:89`, `arXiv:2105.10752v1`): prints `104` at `(5, 9)` instead
  of `114` (`erratum_fig1_counterexample`).
* Section 3, Theorem 4 proof (`20210522.tex:382`, `arXiv:2105.10752v1`): prints `F(x_2, y_1)`
  instead of `F(x_2, y_2)` (`erratum_thm4_proof_typo_counterexample`).
* Section 3, Theorem 5 proof, Case (2) (`20210522.tex:437`, `arXiv:2105.10752v1`): prints
  `t^2 ≤ C ≥ t^2 + t` instead of `t^2 < C ≤ t^2 + t` (`erratum_thm5_proof_case2_counterexample`,
  `erratum_thm5_proof_case2_counterexample_upper`, `erratum_thm5_proof_case2_repaired`).
-/

public section

namespace Papers.arxiv_2105_10752

open Function

/-! ### Private square-root arithmetic helpers -/

private theorem one_le_sqrt_pnat (C : ℕ+) : 1 ≤ Nat.sqrt (C : ℕ) := by
  have h1 : (1 : ℕ) ≤ C := C.pos
  have hle : Nat.sqrt 1 ≤ Nat.sqrt (C : ℕ) := Nat.sqrt_le_sqrt h1
  simpa using hle

private theorem int_sqrt_sq_le (n : ℕ) : ((Nat.sqrt n : ℕ) : ℤ) ^ 2 ≤ (n : ℤ) := by
  exact_mod_cast Nat.sqrt_le' n

private theorem int_lt_succ_sqrt_sq (n : ℕ) :
    (n : ℤ) < (((Nat.sqrt n : ℕ) : ℤ) + 1) ^ 2 := by
  exact_mod_cast Nat.lt_succ_sqrt' n

private theorem nat_sqrt_eq_two {n : ℕ} (h1 : 4 ≤ n) (h2 : n < 9) : Nat.sqrt n = 2 := by
  have hlo : (Nat.sqrt n) ^ 2 ≤ n := Nat.sqrt_le' n
  have hhi : n < (Nat.sqrt n + 1) ^ 2 := Nat.lt_succ_sqrt' n
  have hu : Nat.sqrt n ≤ 2 := by nlinarith
  have hl : 2 ≤ Nat.sqrt n := by nlinarith
  omega

/-! ### Section 3, Theorem 5: Closed-form inversion on `ℕ+` -/

/-- Closed-form integer inversion pair `(m, n)` for positive pairing code `C : ℕ+` with
`t = ⌊√C⌋`, `a = sgn(C - t²)`, and `b = sgn'(C - t² - t)`. -/
def invFormulaPosInt (C : ℕ+) : ℤ × ℤ :=
  let t : ℤ := Nat.sqrt C
  let a : ℤ := Int.sign ((C : ℤ) - t ^ 2)
  let b : ℤ := sgnPrime ((C : ℤ) - t ^ 2 - t)
  ((1 - a) * t + a * ((t + 1) * (t + 1 + b) - C),
   (1 - a) * t + a * (C - t * (t + b)))

/-- Definitional formula for `invFormulaPosInt`. -/
theorem invFormulaPosInt_def (C : ℕ+) :
    invFormulaPosInt C =
      let t : ℤ := Nat.sqrt C
      let a : ℤ := Int.sign ((C : ℤ) - t ^ 2)
      let b : ℤ := sgnPrime ((C : ℤ) - t ^ 2 - t)
      ((1 - a) * t + a * ((t + 1) * (t + 1 + b) - C),
       (1 - a) * t + a * (C - t * (t + b))) := by
  rfl

private theorem invFormulaPosInt_case1 {C : ℕ+}
    (heq : (C : ℤ) = (Nat.sqrt (C : ℕ) : ℤ) ^ 2) :
    invFormulaPosInt C = ((Nat.sqrt (C : ℕ) : ℤ), (Nat.sqrt (C : ℕ) : ℤ)) := by
  have ht : (1 : ℤ) ≤ Nat.sqrt (C : ℕ) := by exact_mod_cast one_le_sqrt_pnat C
  have ha : Int.sign ((C : ℤ) - (Nat.sqrt (C : ℕ) : ℤ) ^ 2) = 0 := by
    rw [heq, sub_self, Int.sign_zero]
  have hb : sgnPrime ((C : ℤ) - (Nat.sqrt (C : ℕ) : ℤ) ^ 2 - Nat.sqrt (C : ℕ)) = 0 :=
    sgnPrime_of_nonpos (by omega)
  rw [invFormulaPosInt_def]; dsimp only; rw [ha, hb]; ext <;> ring

private theorem invFormulaPosInt_case2 {C : ℕ+}
    (h1 : (Nat.sqrt (C : ℕ) : ℤ) ^ 2 < C)
    (h2 : (C : ℤ) ≤ (Nat.sqrt (C : ℕ) : ℤ) ^ 2 + Nat.sqrt (C : ℕ)) :
    invFormulaPosInt C =
      (((Nat.sqrt (C : ℕ) : ℤ) + 1) ^ 2 - C, (C : ℤ) - (Nat.sqrt (C : ℕ) : ℤ) ^ 2) := by
  have ha : Int.sign ((C : ℤ) - (Nat.sqrt (C : ℕ) : ℤ) ^ 2) = 1 :=
    Int.sign_eq_one_iff_pos.mpr (by omega)
  have hb : sgnPrime ((C : ℤ) - (Nat.sqrt (C : ℕ) : ℤ) ^ 2 - Nat.sqrt (C : ℕ)) = 0 :=
    sgnPrime_of_nonpos (by omega)
  rw [invFormulaPosInt_def]; dsimp only; rw [ha, hb]; ext <;> ring

private theorem invFormulaPosInt_case3 {C : ℕ+}
    (h : (Nat.sqrt (C : ℕ) : ℤ) ^ 2 + Nat.sqrt (C : ℕ) < C) :
    invFormulaPosInt C =
      (((Nat.sqrt (C : ℕ) : ℤ) + 1) * ((Nat.sqrt (C : ℕ) : ℤ) + 2) - C,
       (C : ℤ) - (Nat.sqrt (C : ℕ) : ℤ) * ((Nat.sqrt (C : ℕ) : ℤ) + 1)) := by
  have ht : (1 : ℤ) ≤ Nat.sqrt (C : ℕ) := by exact_mod_cast one_le_sqrt_pnat C
  have ha : Int.sign ((C : ℤ) - (Nat.sqrt (C : ℕ) : ℤ) ^ 2) = 1 :=
    Int.sign_eq_one_iff_pos.mpr (by omega)
  have hb : sgnPrime ((C : ℤ) - (Nat.sqrt (C : ℕ) : ℤ) ^ 2 - Nat.sqrt (C : ℕ)) = 1 :=
    sgnPrime_of_pos (by omega)
  rw [invFormulaPosInt_def]; dsimp only; rw [ha, hb]; ext <;> ring

/-- Difference identity `m - n = a * (2t² + 2t + 1 + 2bt + b - 2C)` together with the sector
bounds `1 ≤ n` and `n ≤ m` for `invFormulaPosInt C`. -/
theorem theorem5_diff_formula (C : ℕ+) :
    let t : ℤ := Nat.sqrt C
    let a : ℤ := Int.sign ((C : ℤ) - t ^ 2)
    let b : ℤ := sgnPrime ((C : ℤ) - t ^ 2 - t)
    (invFormulaPosInt C).1 - (invFormulaPosInt C).2 =
      a * (2 * t ^ 2 + 2 * t + 1 + 2 * b * t + b - 2 * C) ∧
    1 ≤ (invFormulaPosInt C).2 ∧
    (invFormulaPosInt C).2 ≤ (invFormulaPosInt C).1 := by
  intro t a b
  have ht1 : (1 : ℤ) ≤ Nat.sqrt (C : ℕ) := by exact_mod_cast one_le_sqrt_pnat C
  have hlo : (Nat.sqrt (C : ℕ) : ℤ) ^ 2 ≤ C := int_sqrt_sq_le C
  have hhi : (C : ℤ) < ((Nat.sqrt (C : ℕ) : ℤ) + 1) ^ 2 := int_lt_succ_sqrt_sq C
  have hdiff : (invFormulaPosInt C).1 - (invFormulaPosInt C).2 =
      a * (2 * t ^ 2 + 2 * t + 1 + 2 * b * t + b - 2 * C) := by
    rw [invFormulaPosInt_def]; dsimp only; ring
  refine ⟨hdiff, ?_⟩
  rcases lt_or_eq_of_le hlo with hgt | heq
  · rcases le_or_gt (C : ℤ) ((Nat.sqrt (C : ℕ) : ℤ) ^ 2 + Nat.sqrt (C : ℕ)) with hle | hlt
    · rw [invFormulaPosInt_case2 hgt hle]; constructor <;> nlinarith
    · rw [invFormulaPosInt_case3 hlt]; constructor <;> nlinarith
  · rw [invFormulaPosInt_case1 heq.symm]; exact ⟨ht1, le_rfl⟩

/-- Lift of the closed-form inversion pair `invFormulaPosInt C` into `orderedPairSet`. -/
def invFormulaPos (C : ℕ+) : orderedPairSet :=
  let p := invFormulaPosInt C
  have h1 : 1 ≤ p.2 := (theorem5_diff_formula C).2.1
  have h2 : p.2 ≤ p.1 := (theorem5_diff_formula C).2.2
  ⟨(⟨p.1.toNat, Int.lt_toNat.mpr (by omega)⟩, ⟨p.2.toNat, Int.lt_toNat.mpr (by omega)⟩),
    (PNat.coe_le_coe _ _).mp (by change p.2.toNat ≤ p.1.toNat; omega)⟩

/-- Integer coercion of the first coordinate of `invFormulaPos C`. -/
@[simp, grind =]
theorem invFormulaPos_fst_coe (C : ℕ+) :
    ((invFormulaPos C).1.1 : ℤ) = (invFormulaPosInt C).1 := by
  have h1 : 1 ≤ (invFormulaPosInt C).2 := (theorem5_diff_formula C).2.1
  have h2 : (invFormulaPosInt C).2 ≤ (invFormulaPosInt C).1 := (theorem5_diff_formula C).2.2
  exact Int.toNat_of_nonneg (by omega)

/-- Integer coercion of the second coordinate of `invFormulaPos C`. -/
@[simp, grind =]
theorem invFormulaPos_snd_coe (C : ℕ+) :
    ((invFormulaPos C).1.2 : ℤ) = (invFormulaPosInt C).2 := by
  have h1 : 1 ≤ (invFormulaPosInt C).2 := (theorem5_diff_formula C).2.1
  exact Int.toNat_of_nonneg (by omega)

/-- Right-inverse identity: evaluating `PNat.symmPair` on `invFormulaPos C` yields `C`. -/
theorem theorem5_pos_apply (C : ℕ+) :
    PNat.symmPair (invFormulaPos C).1.1 (invFormulaPos C).1.2 = C := by
  apply PNat.eq
  have hm_int : ((invFormulaPos C).1.1 : ℤ) = (invFormulaPosInt C).1 := invFormulaPos_fst_coe C
  have hn_int : ((invFormulaPos C).1.2 : ℤ) = (invFormulaPosInt C).2 := invFormulaPos_snd_coe C
  have hle : ((invFormulaPos C).1.2 : ℕ) ≤ (invFormulaPos C).1.1 :=
    (PNat.coe_le_coe _ _).mpr (invFormulaPos C).2
  rw [PNat.coe_symmPair, min_eq_right hle]
  set t0 : ℕ := Nat.sqrt (C : ℕ)
  have ht0 : 1 ≤ t0 := one_le_sqrt_pnat C
  have hlo : (t0 : ℤ) ^ 2 ≤ C := int_sqrt_sq_le C
  have hhi : (C : ℤ) < ((t0 : ℤ) + 1) ^ 2 := int_lt_succ_sqrt_sq C
  rcases lt_or_eq_of_le hlo with hgt | heq
  · rcases le_or_gt (C : ℤ) ((t0 : ℤ) ^ 2 + t0) with hle2 | hlt2
    · have hpair := invFormulaPosInt_case2 hgt hle2
      have hm_val : ((invFormulaPos C).1.1 : ℤ) = ((t0 : ℤ) + 1) ^ 2 - C := by rw [hm_int, hpair]
      have hn_val : ((invFormulaPos C).1.2 : ℤ) = (C : ℤ) - (t0 : ℤ) ^ 2 := by rw [hn_int, hpair]
      have hsum_nat : ((invFormulaPos C).1.1 : ℕ) + (invFormulaPos C).1.2 - 1 = 2 * t0 := by
        zify [show 1 ≤ ((invFormulaPos C).1.1 : ℕ) + (invFormulaPos C).1.2 by
          have := (invFormulaPos C).1.1.pos; omega]
        rw [hm_val, hn_val]; ring
      have hlo_nat : t0 ^ 2 ≤ (C : ℕ) := by exact_mod_cast hlo
      have hn_nat : ((invFormulaPos C).1.2 : ℕ) = (C : ℕ) - t0 ^ 2 := by
        zify [hlo_nat]; exact hn_val
      rw [hsum_nat, Nat.quarterSq_two_mul, hn_nat]; omega
    · have hpair := invFormulaPosInt_case3 hlt2
      have hm_val : ((invFormulaPos C).1.1 : ℤ) = ((t0 : ℤ) + 1) * ((t0 : ℤ) + 2) - C := by
        rw [hm_int, hpair]
      have hn_val : ((invFormulaPos C).1.2 : ℤ) = (C : ℤ) - (t0 : ℤ) * ((t0 : ℤ) + 1) := by
        rw [hn_int, hpair]
      have hsum_nat : ((invFormulaPos C).1.1 : ℕ) + (invFormulaPos C).1.2 - 1 = 2 * t0 + 1 := by
        zify [show 1 ≤ ((invFormulaPos C).1.1 : ℕ) + (invFormulaPos C).1.2 by
          have := (invFormulaPos C).1.1.pos; omega]
        rw [hm_val, hn_val]; ring
      have hle_nat : t0 * (t0 + 1) ≤ (C : ℕ) := by
        have h' : (t0 : ℤ) * ((t0 : ℤ) + 1) ≤ C := by nlinarith
        exact_mod_cast h'
      have hn_nat : ((invFormulaPos C).1.2 : ℕ) = (C : ℕ) - t0 * (t0 + 1) := by
        zify [hle_nat]; exact hn_val
      rw [hsum_nat, Nat.quarterSq_two_mul_add_one, hn_nat]; omega
  · have hpair := invFormulaPosInt_case1 heq.symm
    have hm_val : ((invFormulaPos C).1.1 : ℤ) = t0 := by rw [hm_int, hpair]
    have hn_val : ((invFormulaPos C).1.2 : ℤ) = t0 := by rw [hn_int, hpair]
    have hm_nat : ((invFormulaPos C).1.1 : ℕ) = t0 := by exact_mod_cast hm_val
    have hn_nat : ((invFormulaPos C).1.2 : ℕ) = t0 := by exact_mod_cast hn_val
    have hsum_nat : t0 + t0 - 1 = 2 * (t0 - 1) + 1 := by omega
    rw [hm_nat, hn_nat, hsum_nat, Nat.quarterSq_two_mul_add_one]
    have hC_nat : (C : ℕ) = t0 ^ 2 := by exact_mod_cast heq.symm
    have hsub : t0 - 1 + 1 = t0 := Nat.sub_add_cancel ht0
    rw [hsub, hC_nat]
    calc
      (t0 - 1) * t0 + t0 = (t0 - 1 + 1) * t0 := by ring
      _ = t0 ^ 2 := by rw [hsub, sq]

/-- Uniqueness of the ordered positive solution to `PNat.symmPair p.1.1 p.1.2 = C`. -/
theorem theorem5_pos_unique (C : ℕ+) :
    ∃! p : orderedPairSet, PNat.symmPair p.1.1 p.1.2 = C := by
  refine ⟨invFormulaPos C, theorem5_pos_apply C, ?_⟩
  intro p hp
  exact theorem3_bijective_on_orderedPairSet.1 (hp.trans (theorem5_pos_apply C).symm)

/-- Uniqueness of the ordered positive solution expressed via the closed-form coordinates of
`invFormulaPosInt C`. -/
theorem theorem5_pos_unique_formula (C : ℕ+) {m n : ℕ+} (hle : n ≤ m)
    (h : PNat.symmPair m n = C) :
    (m : ℤ) = (invFormulaPosInt C).1 ∧ (n : ℤ) = (invFormulaPosInt C).2 := by
  have hp : (⟨(m, n), hle⟩ : orderedPairSet) = invFormulaPos C :=
    theorem3_bijective_on_orderedPairSet.1 (h.trans (theorem5_pos_apply C).symm)
  have hm : m = (invFormulaPos C).1.1 := congrArg (fun q : orderedPairSet ↦ q.1.1) hp
  have hn : n = (invFormulaPos C).1.2 := congrArg (fun q : orderedPairSet ↦ q.1.2) hp
  exact ⟨by rw [hm]; exact invFormulaPos_fst_coe C, by rw [hn]; exact invFormulaPos_snd_coe C⟩

/-- Agreement of the closed-form inversion `invFormulaPos C` with `PNat.symmUnpair C`. -/
theorem theorem5_eq_symmUnpair (C : ℕ+) :
    (invFormulaPos C).1 = (PNat.symmUnpair C).1 := by
  have hp : invFormulaPos C = ⟨(PNat.symmUnpair C).1, (PNat.symmUnpair C).2⟩ :=
    theorem3_bijective_on_orderedPairSet.1
      ((theorem5_pos_apply C).trans (PNat.symmPair_symmUnpair C).symm)
  exact congrArg Subtype.val hp

/-! ### Natural symmetric pairing via positive shift -/

private theorem symmPairPos_succ_coe (m n : ℕ) :
    (PNat.symmPair ⟨m + 1, Nat.succ_pos _⟩ ⟨n + 1, Nat.succ_pos _⟩ : ℕ) =
      Nat.symmPair m n + 1 :=
  rfl

/-- Exact rational expression for the shifted symmetric pairing on `ℕ`. -/
theorem corollary1_symmPairNat_rat (m n : ℕ) :
    (Nat.symmPair m n : ℚ) =
      (1 / 4 : ℚ) * (((m : ℚ) + n + 1) ^ 2 - ((((m + n + 1) % 2 : ℕ) : ℚ))) +
        min (m : ℚ) n :=
  Nat.cast_symmPair_rat m n

/-- Symmetry of the pairing function on `ℕ`. -/
theorem corollary1_symmPairNat_comm (m n : ℕ) : Nat.symmPair m n = Nat.symmPair n m := by
  have h := symmPairPos_comm ⟨m + 1, Nat.succ_pos _⟩ ⟨n + 1, Nat.succ_pos _⟩
  have hcoe := congrArg (fun k : ℕ+ ↦ (k : ℕ)) h
  rw [symmPairPos_succ_coe, symmPairPos_succ_coe] at hcoe
  omega

/-- Surjectivity of `Function.uncurry Nat.symmPair : ℕ × ℕ → ℕ`. -/
theorem corollary1_symmPairNat_surjective : Surjective (uncurry Nat.symmPair) := by
  intro z
  obtain ⟨p, hp⟩ := theorem2_surjective_on_orderedPairSet ⟨z + 1, Nat.succ_pos _⟩
  dsimp at hp
  refine ⟨((p.1.1 : ℕ) - 1, (p.1.2 : ℕ) - 1), ?_⟩
  rw [PNat.symmPair_def] at hp
  have hcoe := congrArg (fun k : ℕ+ ↦ (k : ℕ)) hp
  dsimp [uncurry] at hcoe ⊢
  omega

/-- Bijectivity of `Nat.symmPair` restricted to ordered natural pairs `n ≤ m`. -/
theorem corollary1_symmPairNat_ordered_bijective :
    Bijective (fun p : {p : ℕ × ℕ // p.2 ≤ p.1} ↦ Nat.symmPair p.1.1 p.1.2) := by
  constructor
  · intro p₁ p₂ heq
    dsimp at heq
    let q₁ : orderedPairSet :=
      ⟨(⟨p₁.1.1 + 1, Nat.succ_pos _⟩, ⟨p₁.1.2 + 1, Nat.succ_pos _⟩),
        (PNat.coe_le_coe _ _).mp (Nat.succ_le_succ p₁.2)⟩
    let q₂ : orderedPairSet :=
      ⟨(⟨p₂.1.1 + 1, Nat.succ_pos _⟩, ⟨p₂.1.2 + 1, Nat.succ_pos _⟩),
        (PNat.coe_le_coe _ _).mp (Nat.succ_le_succ p₂.2)⟩
    have hq : PNat.symmPair q₁.1.1 q₁.1.2 = PNat.symmPair q₂.1.1 q₂.1.2 := by
      apply PNat.eq
      dsimp [q₁, q₂]
      rw [symmPairPos_succ_coe, symmPairPos_succ_coe, heq]
    have hqeq := theorem1_injective_on_orderedPairSet hq
    have hfst : p₁.1.1 + 1 = p₂.1.1 + 1 :=
      congrArg (fun q : orderedPairSet ↦ (q.1.1 : ℕ)) hqeq
    have hsnd : p₁.1.2 + 1 = p₂.1.2 + 1 :=
      congrArg (fun q : orderedPairSet ↦ (q.1.2 : ℕ)) hqeq
    exact Subtype.ext (Prod.ext (by omega) (by omega))
  · intro z
    obtain ⟨q, hq⟩ := theorem3_bijective_on_orderedPairSet.2 ⟨z + 1, Nat.succ_pos _⟩
    dsimp at hq
    refine ⟨⟨((q.1.1 : ℕ) - 1, (q.1.2 : ℕ) - 1), Nat.sub_le_sub_right q.2 1⟩, ?_⟩
    rw [PNat.symmPair_def] at hq
    have hcoe := congrArg (fun k : ℕ+ ↦ (k : ℕ)) hq
    dsimp at hcoe ⊢
    omega

/-- Equivalence `Sym2 ℕ ≃ ℕ` induced by `Nat.symmPair`. -/
def corollary1_symmPairNat_sym2_equiv : Sym2 ℕ ≃ ℕ :=
  Nat.symmPairEquiv

/-- Definitional formula for `corollary1_symmPairNat_sym2_equiv`. -/
theorem corollary1_symmPairNat_sym2_equiv_def :
    corollary1_symmPairNat_sym2_equiv = Nat.symmPairEquiv := by
  rfl

@[simp, grind =]
theorem corollary1_symmPairNat_sym2_equiv_mk (m n : ℕ) :
    corollary1_symmPairNat_sym2_equiv s(m, n) = Nat.symmPair m n := by
  rw [corollary1_symmPairNat_sym2_equiv_def, Nat.symmPairEquiv_mk]

/-- Characterization of value coincidences and distinctness of `Nat.symmPair` on distinct pairs
in `ℕ × ℕ`. -/
theorem corollary1_symmPairNat_pair_properties {x₁ y₁ x₂ y₂ : ℕ}
    (hne : (x₁, y₁) ≠ (x₂, y₂)) :
    ((x₁, y₁) = (y₂, x₂) → Nat.symmPair x₁ y₁ = Nat.symmPair x₂ y₂) ∧
    ((x₁, y₁) ≠ (y₂, x₂) → Nat.symmPair x₁ y₁ ≠ Nat.symmPair x₂ y₂) := by
  let X₁ : ℕ+ := ⟨x₁ + 1, Nat.succ_pos _⟩
  let Y₁ : ℕ+ := ⟨y₁ + 1, Nat.succ_pos _⟩
  let X₂ : ℕ+ := ⟨x₂ + 1, Nat.succ_pos _⟩
  let Y₂ : ℕ+ := ⟨y₂ + 1, Nat.succ_pos _⟩
  have hne' : (X₁, Y₁) ≠ (X₂, Y₂) := by
    intro h
    rcases Prod.ext_iff.mp h with ⟨hx, hy⟩
    have hx' : x₁ + 1 = x₂ + 1 := congrArg (fun k : ℕ+ ↦ (k : ℕ)) hx
    have hy' : y₁ + 1 = y₂ + 1 := congrArg (fun k : ℕ+ ↦ (k : ℕ)) hy
    exact hne (Prod.ext (by omega) (by omega))
  have hprops := theorem4_pair_properties hne'
  constructor
  · intro hswap
    rcases Prod.ext_iff.mp hswap with ⟨rfl, rfl⟩
    exact corollary1_symmPairNat_comm _ _
  · intro hnswap heq
    have hnswap' : (X₁, Y₁) ≠ (Y₂, X₂) := by
      intro h
      rcases Prod.ext_iff.mp h with ⟨hx, hy⟩
      have hx' : x₁ + 1 = y₂ + 1 := congrArg (fun k : ℕ+ ↦ (k : ℕ)) hx
      have hy' : y₁ + 1 = x₂ + 1 := congrArg (fun k : ℕ+ ↦ (k : ℕ)) hy
      exact hnswap (Prod.ext (by omega) (by omega))
    refine hprops.2 hnswap' (PNat.eq ?_)
    dsimp [X₁, Y₁, X₂, Y₂]
    rw [symmPairPos_succ_coe, symmPairPos_succ_coe, heq]

/-- Verification of the `10 × 10` table of `Nat.symmPair m n` values for `0 ≤ m, n ≤ 9`. -/
theorem symmPairNat_fig3_rows :
    (List.range 10).map (fun m ↦ (List.range 10).map (fun n ↦ Nat.symmPair m n)) =
      [ [ 0,  1,  2,  4,  6,  9, 12, 16, 20, 25],
        [ 1,  3,  5,  7, 10, 13, 17, 21, 26, 31],
        [ 2,  5,  8, 11, 14, 18, 22, 27, 32, 38],
        [ 4,  7, 11, 15, 19, 23, 28, 33, 39, 45],
        [ 6, 10, 14, 19, 24, 29, 34, 40, 46, 53],
        [ 9, 13, 18, 23, 29, 35, 41, 47, 54, 61],
        [12, 17, 22, 28, 34, 41, 48, 55, 62, 70],
        [16, 21, 27, 33, 40, 47, 55, 63, 71, 79],
        [20, 26, 32, 39, 46, 54, 62, 71, 80, 89],
        [25, 31, 38, 45, 53, 61, 70, 79, 89, 99] ] := by
  simp only [Nat.symmPair_eq_sq_div_four]
  decide

/-! ### Section 3, Corollary 2: Closed-form inversion on `ℕ` -/

/-- Closed-form integer inversion pair `(m, n)` for natural pairing code `C : ℕ` with
`t = ⌊√C⌋`, `a = sgn(C - t²)`, `b = sgn'(t² + t - C)`, and `c = sgn(t)`. -/
def invFormulaNatInt (C : ℕ) : ℤ × ℤ :=
  let t : ℤ := Nat.sqrt C
  let a : ℤ := Int.sign ((C : ℤ) - t ^ 2)
  let b : ℤ := sgnPrime (t ^ 2 + t - (C : ℤ))
  let c : ℤ := Int.sign t
  (c * ((2 * t - 1) * (1 - a) + a * (t * (t + 3) - (t + 1) * b - C)),
   c * a * ((C : ℤ) - t * (t + 1 - b)))

/-- Definitional formula for `invFormulaNatInt`. -/
theorem invFormulaNatInt_def (C : ℕ) :
    invFormulaNatInt C =
      let t : ℤ := Nat.sqrt C
      let a : ℤ := Int.sign ((C : ℤ) - t ^ 2)
      let b : ℤ := sgnPrime (t ^ 2 + t - (C : ℤ))
      let c : ℤ := Int.sign t
      (c * ((2 * t - 1) * (1 - a) + a * (t * (t + 3) - (t + 1) * b - C)),
       c * a * ((C : ℤ) - t * (t + 1 - b))) := by
  rfl

private theorem invFormulaNatInt_zero : invFormulaNatInt 0 = (0, 0) := by
  rw [invFormulaNatInt_def]; simp

private theorem invFormulaNatInt_case1 {C : ℕ} (hC : 0 < C)
    (heq : (C : ℤ) = (Nat.sqrt C : ℤ) ^ 2) :
    invFormulaNatInt C = (2 * (Nat.sqrt C : ℤ) - 1, 0) := by
  have ht : (1 : ℤ) ≤ Nat.sqrt C := by exact_mod_cast Nat.sqrt_pos.mpr hC
  have hc : Int.sign (Nat.sqrt C : ℤ) = 1 := Int.sign_eq_one_iff_pos.mpr (by omega)
  have ha : Int.sign ((C : ℤ) - (Nat.sqrt C : ℤ) ^ 2) = 0 := by
    rw [heq, sub_self, Int.sign_zero]
  rw [invFormulaNatInt_def]; dsimp only; rw [hc, ha]; ext <;> ring

private theorem invFormulaNatInt_case2 {C : ℕ}
    (h1 : (Nat.sqrt C : ℤ) ^ 2 < C)
    (h2 : (C : ℤ) < (Nat.sqrt C : ℤ) ^ 2 + Nat.sqrt C) :
    invFormulaNatInt C =
      ((Nat.sqrt C : ℤ) ^ 2 + 2 * Nat.sqrt C - 1 - C, (C : ℤ) - (Nat.sqrt C : ℤ) ^ 2) := by
  have hC : 0 < C := by
    rcases Nat.eq_zero_or_pos C with rfl | hpos
    · simp at h1
    · exact hpos
  have ht : (1 : ℤ) ≤ Nat.sqrt C := by exact_mod_cast Nat.sqrt_pos.mpr hC
  have hc : Int.sign (Nat.sqrt C : ℤ) = 1 := Int.sign_eq_one_iff_pos.mpr (by omega)
  have ha : Int.sign ((C : ℤ) - (Nat.sqrt C : ℤ) ^ 2) = 1 :=
    Int.sign_eq_one_iff_pos.mpr (by omega)
  have hb : sgnPrime ((Nat.sqrt C : ℤ) ^ 2 + Nat.sqrt C - C) = 1 := sgnPrime_of_pos (by omega)
  rw [invFormulaNatInt_def]; dsimp only; rw [hc, ha, hb]; ext <;> ring

private theorem invFormulaNatInt_case3 {C : ℕ} (hC : 0 < C)
    (h : (Nat.sqrt C : ℤ) ^ 2 + Nat.sqrt C ≤ C) :
    invFormulaNatInt C =
      ((Nat.sqrt C : ℤ) ^ 2 + 3 * Nat.sqrt C - C,
       (C : ℤ) - (Nat.sqrt C : ℤ) * ((Nat.sqrt C : ℤ) + 1)) := by
  have ht : (1 : ℤ) ≤ Nat.sqrt C := by exact_mod_cast Nat.sqrt_pos.mpr hC
  have hc : Int.sign (Nat.sqrt C : ℤ) = 1 := Int.sign_eq_one_iff_pos.mpr (by omega)
  have ha : Int.sign ((C : ℤ) - (Nat.sqrt C : ℤ) ^ 2) = 1 :=
    Int.sign_eq_one_iff_pos.mpr (by omega)
  have hb : sgnPrime ((Nat.sqrt C : ℤ) ^ 2 + Nat.sqrt C - C) = 0 :=
    sgnPrime_of_nonpos (by omega)
  rw [invFormulaNatInt_def]; dsimp only; rw [hc, ha, hb]; ext <;> ring

private theorem invFormulaNatInt_bounds (C : ℕ) :
    0 ≤ (invFormulaNatInt C).2 ∧ (invFormulaNatInt C).2 ≤ (invFormulaNatInt C).1 := by
  rcases Nat.eq_zero_or_pos C with rfl | hC
  · rw [invFormulaNatInt_zero]; exact ⟨le_rfl, le_rfl⟩
  · have ht : (1 : ℤ) ≤ Nat.sqrt C := by exact_mod_cast Nat.sqrt_pos.mpr hC
    have hlo : (Nat.sqrt C : ℤ) ^ 2 ≤ C := int_sqrt_sq_le C
    have hhi : (C : ℤ) < ((Nat.sqrt C : ℤ) + 1) ^ 2 := int_lt_succ_sqrt_sq C
    rcases lt_or_eq_of_le hlo with hgt | heq
    · rcases lt_or_ge (C : ℤ) ((Nat.sqrt C : ℤ) ^ 2 + Nat.sqrt C) with hlt2 | hge2
      · rw [invFormulaNatInt_case2 hgt hlt2]; constructor <;> nlinarith
      · rw [invFormulaNatInt_case3 hC hge2]; constructor <;> nlinarith
    · rw [invFormulaNatInt_case1 hC heq.symm]; constructor <;> omega

/-- Nonnegativity of the second coordinate of `invFormulaNatInt C`. -/
theorem invFormulaNatInt_snd_nonneg (C : ℕ) : 0 ≤ (invFormulaNatInt C).2 :=
  (invFormulaNatInt_bounds C).1

/-- Ordering `n ≤ m` between the coordinates of `invFormulaNatInt C`. -/
theorem invFormulaNatInt_snd_le_fst (C : ℕ) :
    (invFormulaNatInt C).2 ≤ (invFormulaNatInt C).1 :=
  (invFormulaNatInt_bounds C).2

/-- Lift of `invFormulaNatInt C` into `{p : ℕ × ℕ // p.2 ≤ p.1}`. -/
def invFormulaNat (C : ℕ) : {p : ℕ × ℕ // p.2 ≤ p.1} :=
  let p := invFormulaNatInt C
  have h0 : 0 ≤ p.2 := invFormulaNatInt_snd_nonneg C
  have hle : p.2 ≤ p.1 := invFormulaNatInt_snd_le_fst C
  ⟨(p.1.toNat, p.2.toNat), by omega⟩

/-- Integer coercion of the first coordinate of `invFormulaNat C`. -/
@[simp, grind =]
theorem invFormulaNat_fst_coe (C : ℕ) :
    ((invFormulaNat C).1.1 : ℤ) = (invFormulaNatInt C).1 := by
  have h0 : 0 ≤ (invFormulaNatInt C).2 := invFormulaNatInt_snd_nonneg C
  have hle : (invFormulaNatInt C).2 ≤ (invFormulaNatInt C).1 := invFormulaNatInt_snd_le_fst C
  exact Int.toNat_of_nonneg (by omega)

/-- Integer coercion of the second coordinate of `invFormulaNat C`. -/
@[simp, grind =]
theorem invFormulaNat_snd_coe (C : ℕ) :
    ((invFormulaNat C).1.2 : ℤ) = (invFormulaNatInt C).2 :=
  Int.toNat_of_nonneg (invFormulaNatInt_snd_nonneg C)

/-- Right-inverse identity: evaluating `Nat.symmPair` on `invFormulaNat C` yields `C`. -/
theorem corollary2_nat_apply (C : ℕ) :
    Nat.symmPair (invFormulaNat C).1.1 (invFormulaNat C).1.2 = C := by
  rcases Nat.eq_zero_or_pos C with rfl | hC
  · have h1 : (invFormulaNat 0).1.1 = 0 := by
      apply Int.natCast_inj.mp; rw [invFormulaNat_fst_coe, invFormulaNatInt_zero]; rfl
    have h2 : (invFormulaNat 0).1.2 = 0 := by
      apply Int.natCast_inj.mp; rw [invFormulaNat_snd_coe, invFormulaNatInt_zero]; rfl
    rw [h1, h2, Nat.symmPair_zero_zero]
  · have hm_int : ((invFormulaNat C).1.1 : ℤ) = (invFormulaNatInt C).1 := invFormulaNat_fst_coe C
    have hn_int : ((invFormulaNat C).1.2 : ℤ) = (invFormulaNatInt C).2 := invFormulaNat_snd_coe C
    have hle : (invFormulaNat C).1.2 ≤ (invFormulaNat C).1.1 := (invFormulaNat C).2
    rw [Nat.symmPair_def, min_eq_right hle]
    set t0 : ℕ := Nat.sqrt C
    have ht0 : 1 ≤ t0 := Nat.sqrt_pos.mpr hC
    have hlo : (t0 : ℤ) ^ 2 ≤ C := int_sqrt_sq_le C
    have hhi : (C : ℤ) < ((t0 : ℤ) + 1) ^ 2 := int_lt_succ_sqrt_sq C
    rcases lt_or_eq_of_le hlo with hgt | heq
    · rcases lt_or_ge (C : ℤ) ((t0 : ℤ) ^ 2 + t0) with hlt2 | hge2
      · have hpair := invFormulaNatInt_case2 hgt hlt2
        have hm_val : ((invFormulaNat C).1.1 : ℤ) = (t0 : ℤ) ^ 2 + 2 * t0 - 1 - C := by
          rw [hm_int, hpair]
        have hn_val : ((invFormulaNat C).1.2 : ℤ) = (C : ℤ) - (t0 : ℤ) ^ 2 := by
          rw [hn_int, hpair]
        have hsum_nat : (invFormulaNat C).1.1 + (invFormulaNat C).1.2 + 1 = 2 * t0 := by
          zify; rw [hm_val, hn_val]; ring
        have hlo_nat : t0 ^ 2 ≤ C := by exact_mod_cast hlo
        have hn_nat : (invFormulaNat C).1.2 = C - t0 ^ 2 := by zify [hlo_nat]; exact hn_val
        rw [hsum_nat, Nat.quarterSq_two_mul, hn_nat]; omega
      · have hpair := invFormulaNatInt_case3 hC hge2
        have hm_val : ((invFormulaNat C).1.1 : ℤ) = (t0 : ℤ) ^ 2 + 3 * t0 - C := by
          rw [hm_int, hpair]
        have hn_val : ((invFormulaNat C).1.2 : ℤ) = (C : ℤ) - (t0 : ℤ) * ((t0 : ℤ) + 1) := by
          rw [hn_int, hpair]
        have hsum_nat : (invFormulaNat C).1.1 + (invFormulaNat C).1.2 + 1 = 2 * t0 + 1 := by
          zify; rw [hm_val, hn_val]; ring
        have hle_nat : t0 * (t0 + 1) ≤ C := by
          have h' : (t0 : ℤ) * ((t0 : ℤ) + 1) ≤ C := by nlinarith
          exact_mod_cast h'
        have hn_nat : (invFormulaNat C).1.2 = C - t0 * (t0 + 1) := by
          zify [hle_nat]; exact hn_val
        rw [hsum_nat, Nat.quarterSq_two_mul_add_one, hn_nat]; omega
    · have hpair := invFormulaNatInt_case1 hC heq.symm
      have hm_val : ((invFormulaNat C).1.1 : ℤ) = 2 * t0 - 1 := by rw [hm_int, hpair]
      have hn_val : ((invFormulaNat C).1.2 : ℤ) = 0 := by rw [hn_int, hpair]
      have hsum_nat : (invFormulaNat C).1.1 + (invFormulaNat C).1.2 + 1 = 2 * t0 := by
        zify; rw [hm_val, hn_val]; ring
      have hn_nat : (invFormulaNat C).1.2 = 0 := by exact_mod_cast hn_val
      have hC_nat : C = t0 ^ 2 := by exact_mod_cast heq.symm
      rw [hsum_nat, Nat.quarterSq_two_mul, hn_nat, add_zero, hC_nat]

/-- Uniqueness of the ordered natural solution to `Nat.symmPair p.1.1 p.1.2 = C`. -/
theorem corollary2_nat_unique (C : ℕ) :
    ∃! p : {p : ℕ × ℕ // p.2 ≤ p.1}, Nat.symmPair p.1.1 p.1.2 = C := by
  refine ⟨invFormulaNat C, corollary2_nat_apply C, ?_⟩
  intro p hp
  exact corollary1_symmPairNat_ordered_bijective.1 (hp.trans (corollary2_nat_apply C).symm)

/-- Uniqueness of the ordered natural solution expressed via `invFormulaNatInt C`. -/
theorem corollary2_nat_unique_formula (C : ℕ) {m n : ℕ} (hle : n ≤ m)
    (h : Nat.symmPair m n = C) :
    (m : ℤ) = (invFormulaNatInt C).1 ∧ (n : ℤ) = (invFormulaNatInt C).2 := by
  have hp : (⟨(m, n), hle⟩ : {p : ℕ × ℕ // p.2 ≤ p.1}) = invFormulaNat C :=
    corollary1_symmPairNat_ordered_bijective.1 (h.trans (corollary2_nat_apply C).symm)
  have hm : m = (invFormulaNat C).1.1 := congrArg (fun q : {p : ℕ × ℕ // p.2 ≤ p.1} ↦ q.1.1) hp
  have hn : n = (invFormulaNat C).1.2 := congrArg (fun q : {p : ℕ × ℕ // p.2 ≤ p.1} ↦ q.1.2) hp
  exact ⟨by rw [hm]; exact invFormulaNat_fst_coe C, by rw [hn]; exact invFormulaNat_snd_coe C⟩

/-- Agreement of the closed-form inversion `invFormulaNat C` with `Nat.symmUnpair C`. -/
theorem corollary2_eq_symmUnpair (C : ℕ) :
    (invFormulaNat C).1 = (Nat.symmUnpair C).1 := by
  have hp : invFormulaNat C = Nat.symmUnpair C :=
    corollary1_symmPairNat_ordered_bijective.1
      ((corollary2_nat_apply C).trans (Nat.symmPair_symmUnpair C).symm)
  exact congrArg Subtype.val hp

/-! ### Transfer to countable sets of integers -/

/-- Symmetric binary pairing function `D → D → D` on any set of integers `D : Set ℤ` equipped with
an explicit enumeration `e : D ≃ ℕ`. -/
def customIntSetSymmPair (D : Set ℤ) (e : D ≃ ℕ) (x y : D) : D :=
  e.symm (Nat.symmPair (e x) (e y))

/-- Definitional formula for `customIntSetSymmPair`. -/
theorem customIntSetSymmPair_def (D : Set ℤ) (e : D ≃ ℕ) (x y : D) :
    customIntSetSymmPair D e x y = e.symm (Nat.symmPair (e x) (e y)) := by
  rfl

/-- Symmetry of `customIntSetSymmPair D e`. -/
theorem customIntSetSymmPair_comm (D : Set ℤ) (e : D ≃ ℕ) (x y : D) :
    customIntSetSymmPair D e x y = customIntSetSymmPair D e y x := by
  rw [customIntSetSymmPair_def, customIntSetSymmPair_def, corollary1_symmPairNat_comm]

/-- Surjectivity of `Function.uncurry (customIntSetSymmPair D e) : D × D → D`. -/
theorem customIntSetSymmPair_surjective (D : Set ℤ) (e : D ≃ ℕ) :
    Surjective (uncurry (customIntSetSymmPair D e)) := by
  intro d
  obtain ⟨⟨m, n⟩, hmn⟩ := corollary1_symmPairNat_surjective (e d)
  dsimp [uncurry] at hmn
  refine ⟨(e.symm m, e.symm n), ?_⟩
  simp only [uncurry, customIntSetSymmPair_def, Equiv.apply_symm_apply, hmn,
    Equiv.symm_apply_apply]

/-- Collision characterization of `customIntSetSymmPair D e`: two pairs map to the same element iff
they are equal or transposed. -/
theorem customIntSetSymmPair_eq_iff (D : Set ℤ) (e : D ≃ ℕ) {x₁ y₁ x₂ y₂ : D} :
    customIntSetSymmPair D e x₁ y₁ = customIntSetSymmPair D e x₂ y₂ ↔
      (x₁, y₁) = (x₂, y₂) ∨ (x₁, y₁) = (y₂, x₂) := by
  constructor
  · intro heq
    by_cases hsame : (x₁, y₁) = (x₂, y₂)
    · exact Or.inl hsame
    · refine Or.inr ?_
      by_contra hnswap
      have he_ne : (e x₁, e y₁) ≠ (e x₂, e y₂) := fun h ↦
        hsame (Prod.ext (e.injective (Prod.ext_iff.mp h).1) (e.injective (Prod.ext_iff.mp h).2))
      have he_nswap : (e x₁, e y₁) ≠ (e y₂, e x₂) := fun h ↦
        hnswap (Prod.ext (e.injective (Prod.ext_iff.mp h).1) (e.injective (Prod.ext_iff.mp h).2))
      have hnat : Nat.symmPair (e x₁) (e y₁) = Nat.symmPair (e x₂) (e y₂) :=
        e.symm.injective heq
      exact (corollary1_symmPairNat_pair_properties he_ne).2 he_nswap hnat
  · rintro (heq | hswap)
    · rcases Prod.ext_iff.mp heq with ⟨rfl, rfl⟩
      rfl
    · rcases Prod.ext_iff.mp hswap with ⟨rfl, rfl⟩
      exact customIntSetSymmPair_comm D e x₁ y₁

/-- Symmetric pairing equivalence `Sym2 D ≃ D` on any set of integers `D : Set ℤ` equipped with
an explicit enumeration `e : D ≃ ℕ`. -/
def customIntSetSymmEquiv (D : Set ℤ) (e : D ≃ ℕ) : Sym2 D ≃ D :=
  Equiv.symmEquivOfEquiv e

/-- Definitional formula for `customIntSetSymmEquiv`. -/
theorem customIntSetSymmEquiv_def (D : Set ℤ) (e : D ≃ ℕ) :
    customIntSetSymmEquiv D e = Equiv.symmEquivOfEquiv e := by
  rfl

/-- Explicit evaluation of `customIntSetSymmEquiv D e` on an unordered pair `s(x, y)`. -/
@[simp, grind =]
theorem customIntSetSymmEquiv_mk (D : Set ℤ) (e : D ≃ ℕ) (x y : D) :
    customIntSetSymmEquiv D e s(x, y) = customIntSetSymmPair D e x y := by
  rw [customIntSetSymmEquiv_def, Equiv.symmEquivOfEquiv_mk, customIntSetSymmPair_def]

/-! ### Errata witnesses and repaired interval condition -/

/-- Counterexample witnessing the printed entry `104` at `(5, 9)` in the Cantor pairing table,
whereas `Nat.cantorPair 5 9 = 114`. -/
theorem erratum_fig1_counterexample :
    Nat.cantorPair 5 9 = 114 ∧ Nat.cantorPair 5 9 ≠ 104 := by
  rw [Nat.cantorPair_eq_mul_div_two]; decide

/-- Counterexample at `(x₁, y₁) = (2, 1)` and `(x₂, y₂) = (3, 2)` satisfying `(x₁, y₁) ≠ (x₂, y₂)`
and `(x₁, y₁) ≠ (y₂, x₂)` where the printed equation `F(x₂, y₁) = F(max(x₂, y₂), min(x₂, y₂))`
fails. -/
theorem erratum_thm4_proof_typo_counterexample :
    ((2 : ℕ+), (1 : ℕ+)) ≠ (3, 2) ∧ ((2 : ℕ+), (1 : ℕ+)) ≠ (2, 3) ∧
      PNat.symmPair 3 1 ≠ PNat.symmPair (max 3 2) (min 3 2) := by
  decide

/-- Counterexample at `C = 5` showing that the printed middle-case inequality `t² ≤ C ≥ t² + t`
fails for inputs satisfying `sgn(C - t²) = 1` and `sgn'(C - t² - t) = 0`. -/
theorem erratum_thm5_proof_case2_counterexample :
    let C : ℕ+ := 5
    let t : ℤ := Nat.sqrt C
    ¬ ((t ^ 2 ≤ (C : ℤ) ∧ (C : ℤ) ≥ t ^ 2 + t)) ∧
      (Int.sign ((C : ℤ) - t ^ 2) = 1 ∧ sgnPrime ((C : ℤ) - t ^ 2 - t) = 0) := by
  dsimp only
  have hsqrt : Nat.sqrt (((5 : ℕ+) : ℕ)) = 2 := nat_sqrt_eq_two (by decide) (by decide)
  rw [hsqrt]
  norm_num [sgnPrime_of_nonpos]

/-- Upper counterexample at `C = 7` showing that `t² ≤ C ≥ t² + t` holds even when
`sgn'(C - t² - t) ≠ 0`. -/
theorem erratum_thm5_proof_case2_counterexample_upper :
    let C : ℕ+ := 7
    let t : ℤ := Nat.sqrt C
    (t ^ 2 ≤ (C : ℤ) ∧ (C : ℤ) ≥ t ^ 2 + t) ∧ sgnPrime ((C : ℤ) - t ^ 2 - t) ≠ 0 := by
  dsimp only
  have hsqrt : Nat.sqrt (((7 : ℕ+) : ℕ)) = 2 := nat_sqrt_eq_two (by decide) (by decide)
  rw [hsqrt]
  norm_num [sgnPrime_of_pos]

/-- Repaired middle-case interval characterization `t² < C ≤ t² + t ↔ sgn(C - t²) = 1 ∧
sgn'(C - t² - t) = 0`. -/
theorem erratum_thm5_proof_case2_repaired (C : ℕ+) :
    let t : ℤ := Nat.sqrt C
    t ^ 2 < (C : ℤ) ∧ (C : ℤ) ≤ t ^ 2 + t ↔
      Int.sign ((C : ℤ) - t ^ 2) = 1 ∧ sgnPrime ((C : ℤ) - t ^ 2 - t) = 0 := by
  intro t
  constructor
  · rintro ⟨hlt, hle⟩
    exact ⟨Int.sign_eq_one_iff_pos.mpr (by omega), sgnPrime_of_nonpos (by omega)⟩
  · rintro ⟨ha, hb⟩
    have hpos : 0 < (C : ℤ) - t ^ 2 := Int.sign_eq_one_iff_pos.mp ha
    have hnonpos : (C : ℤ) - t ^ 2 - t ≤ 0 := by
      by_contra h; push Not at h; rw [sgnPrime_of_pos h] at hb; norm_num at hb
    exact ⟨by omega, by omega⟩

end Papers.arxiv_2105_10752
