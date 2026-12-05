module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melissa Antonelli, Ugo Dal Lago, Paolo
   Pistone, "On Measure Quantifiers in First-Order Arithmetic (Long Version)", arXiv:2104.12124
   (v1), https://arxiv.org/abs/2104.12124. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_12124.Semantics
public import Papers.arxiv_2104_12124.ArithmeticCoding
public import Mathlib.Probability.BorelCantelli
public import TauCeti.Probability.MarkovChain.Examples.IntegerWalk.Recurrence

import Mathlib.Data.Nat.Pairing

/-!
# Probability Examples in Measure-Quantified Peano Arithmetic

This module formalizes Section 3 (`monkey.tex`) of Antonelli, Dal Lago, and Pistone,
*On Measure Quantifiers in First-Order Arithmetic (Long Version)* (`arXiv:2104.12124v1`):

- **Second Borel–Cantelli Lemma (`Theorem 1`, ``)**: instantiated on
  Cantor space `CantorSpace = ℕ → Bool` under `Computability.fairCoinMeasure`, showing that
  any independent sequence `U : ℕ → Set CantorSpace` of measurable events with divergent measure
  sum satisfies `Computability.fairCoinMeasure (⋂ y : ℕ, ⋃ z : ℕ, ⋂ (_ : y < z), U z) = 1`.
- **The Infinite Monkey Theorem (`F_{\mathtt{IMT}}`)**:
  - Concrete arithmetic coding of finite binary strings `n : ℕ` using length-plus-one binary coding
    (`binaryStringLen`, `binaryStringBit`, together with pure arithmetic `MQPA` formulas
    `bitLengthFormula` and `nthBitFormula` using `betaFormula` and `pow2Formula`).
  - The `MQPA` formula `imtFormula` (`\forall x.\, \mathbf{C}^{1/1}\forall y.\,\exists z.\,
    \forall w.\, F(x, w) \to (G(x, w) \leftrightarrow \mathsf{FLIP}(y+z+w))`) and its unconditional
    validity proof `valid_imtFormula` via `second_borel_cantelli_cantor`.
- **Simple Random Walk Recurrence (`Theorem 2`, ``)**:
  - `walkPosition ω i n`: position after `n` steps of the simple random walk on `ℤ` starting at
    `i`, with `true` stepping `+1` and `false` stepping `-1`, and events `walkHitEvent i j n`.
  - Equivalence with `TauCeti.Probability.markovChainLaw (Measure.dirac 1) (integerWalk (1/2))`
    via finite-prefix product measures (`hasLaw_walkPosition_fairCoinMeasure`), proving
    `fairCoinMeasure_limsup_walkHitEvent_one_one` (`Theorem 2`:
    `μ_C(⋂ x, ⋃ y ≥ x, U_{11}^{(y)}) = 1`).
- **The Random Walk Theorem (`F_{\mathtt{RW}}`)**:
  - Pure arithmetic formulas `subsetCardHalfFormula` ($H(y,z)$) and `subsetMemFormula`
    ($K(y,z,v)$) expressing that $y$ is even and $z$ codes a subset of $\{0, \dots, y-1\}$ of
    cardinality $y/2$ via Gödel's $\beta$-function (`betaFormula`).
  - The `MQPA` formula `rwFormula` and its unconditional validity proof `valid_rwFormula`.

## Main declarations

- `Papers.arxiv_2104_12124.second_borel_cantelli_cantor`: Second Borel–Cantelli Lemma on
  Cantor space (``).
- `Papers.arxiv_2104_12124.binaryStringLen`, `Papers.arxiv_2104_12124.binaryStringBit`,
  `Papers.arxiv_2104_12124.bitLengthFormula`, `Papers.arxiv_2104_12124.nthBitFormula`:
  arithmetic formulas for binary string length and bit extraction.
- `Papers.arxiv_2104_12124.imtFormula`, `Papers.arxiv_2104_12124.valid_imtFormula`:
  Infinite Monkey Theorem formula $F_{\mathtt{IMT}}$ and its validity in `MQPA`.
- `Papers.arxiv_2104_12124.walkPosition`, `Papers.arxiv_2104_12124.walkHitEvent`,
  `Papers.arxiv_2104_12124.fairCoinMeasure_limsup_walkHitEvent_one_one`:
  simple random walk recurrence on Cantor space (``).
- `Papers.arxiv_2104_12124.subsetCardHalfFormula`,
  `Papers.arxiv_2104_12124.subsetMemFormula`, `Papers.arxiv_2104_12124.rwFormula`,
  `Papers.arxiv_2104_12124.valid_rwFormula`: Random Walk Theorem formula $F_{\mathtt{RW}}$ and
  its validity in `MQPA`.

## Source correspondence

Corresponds to `monkey.tex` (`arXiv:2104.12124v1`):

- Theorem 1 (``, `monkey.tex`, lines 21–25):
  `second_borel_cantelli_cantor`.
- Infinite Monkey Theorem (`monkey.tex`, lines 7–47): `binaryStringLen`, `binaryStringBit`,
  `bitLengthFormula`, `nthBitFormula`, `imtFormula`, `valid_imtFormula`.
- Theorem 2 (``, `monkey.tex`, lines 55–57): `walkPosition`,
  `walkHitEvent`, `fairCoinMeasure_limsup_walkHitEvent_one_one`.
- Random Walk Theorem (`monkey.tex`, lines 59–85): `subsetCardHalfFormula`, `subsetMemFormula`,
  `rwFormula`, `valid_rwFormula`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2104_12124

open scoped ENNReal

section BorelCantelliCantor

/-- Theorem 1 (``, `monkey.tex`): Second Borel–Cantelli Lemma on Cantor
space. If `U : ℕ → Set CantorSpace` is a sequence of independent measurable events with
`∑' y, fairCoinMeasure (U y) = ∞`, then `fairCoinMeasure (⋂ y, ⋃ z > y, U z) = 1`. -/
theorem second_borel_cantelli_cantor {U : ℕ → Set CantorSpace}
    (hUm : ∀ y : ℕ, MeasurableSet (U y))
    (hUi : ProbabilityTheory.iIndepSet U Computability.fairCoinMeasure)
    (hUsum : (∑' y : ℕ, Computability.fairCoinMeasure (U y)) = ⊤) :
    Computability.fairCoinMeasure (⋂ y : ℕ, ⋃ z : ℕ, ⋃ (_ : y < z), U z) = 1 := by
  have hbc := ProbabilityTheory.measure_limsup_eq_one hUm hUi hUsum
  have hlim : (⋂ y : ℕ, ⋃ z : ℕ, ⋃ (_ : y < z), U z) = Filter.limsup U Filter.atTop := by
    rw [Filter.limsup_eq_iInf_iSup_of_nat]
    ext ω
    simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion, exists_prop]
    exact ⟨fun h y ↦ let ⟨z, hyz, hω⟩ := h y; ⟨z, le_of_lt hyz, hω⟩,
      fun h y ↦ let ⟨z, hyz, hω⟩ := h (y + 1); ⟨z, hyz, hω⟩⟩
  rw [hlim, hbc]

end BorelCantelliCantor

section InfiniteMonkeyTheorem

/-- Length `ℓ(n)` of the binary string encoded by `n : ℕ` via length-plus-one binary coding:
each `s : List Bool` of length `L` maps to `2^L + bits(s) - 1`, so `0` encodes `[]`, `1, 2` encode
strings of length `1`, and in general `ℓ(n) = L` iff `2^L ≤ n + 1 < 2^(L + 1)`. -/
def binaryStringLen (n : ℕ) : ℕ :=
  Nat.log2 (n + 1)

/-- The `k`-th bit (`Bool`) of the binary string encoded by `n : ℕ` (`k < binaryStringLen n`). -/
def binaryStringBit (n k : ℕ) : Bool :=
  ((n + 1 - 2 ^ binaryStringLen n) / 2 ^ k) % 2 = 1

lemma binaryStringLen_zero : binaryStringLen 0 = 0 := by
  simp [binaryStringLen]

lemma two_pow_binaryStringLen_le (n : ℕ) : 2 ^ binaryStringLen n ≤ n + 1 := by
  rw [binaryStringLen]
  exact Nat.log2_self_le (Nat.succ_ne_zero n)

lemma lt_two_pow_binaryStringLen_succ (n : ℕ) : n + 1 < 2 ^ (binaryStringLen n + 1) := by
  have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (n + 1)
  simpa [binaryStringLen, Nat.log2_eq_log_two] using this

lemma binaryStringLen_eq_iff (n L : ℕ) :
    binaryStringLen n = L ↔ 2 ^ L ≤ n + 1 ∧ n + 1 < 2 ^ (L + 1) := by
  refine ⟨fun h ↦ h ▸ ⟨two_pow_binaryStringLen_le n, lt_two_pow_binaryStringLen_succ n⟩, ?_⟩
  rintro ⟨hle, hlt⟩
  have h1 := two_pow_binaryStringLen_le n
  have h2 := lt_two_pow_binaryStringLen_succ n
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have : 2 ^ (binaryStringLen n + 1) ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) h
    omega
  · have : 2 ^ (L + 1) ≤ 2 ^ binaryStringLen n := Nat.pow_le_pow_right (by norm_num) h
    omega

/-- Pure arithmetic `MQPA` formula `bitLengthFormula x y` expressing `y < binaryStringLen x`. -/
def bitLengthFormula (x y : Term) : Formula :=
  let v := max (maxTermVar x) (maxTermVar y) + 1
  let L := Term.var v
  let pL := Term.var (v + 1)
  let pL1 := Term.var (v + 2)
  Formula.exists v (Formula.exists (v + 1) (Formula.exists (v + 2)
    (Formula.and
      (pow2Formula L pL)
      (Formula.and
        (pow2Formula (Term.succ L) pL1)
        (Formula.and
          (Formula.leTerm pL (Term.succ x) (v + 3))
          (Formula.and
            (Formula.ltTerm (Term.succ x) pL1 (v + 3))
            (Formula.ltTerm y L (v + 3))))))))

/-- `bitLengthFormula x y` is a pure first-order arithmetic formula. -/
@[simp] lemma isArithmeticFormula_bitLengthFormula (x y : Term) :
    IsArithmeticFormula (bitLengthFormula x y) := by
  simp [bitLengthFormula]

/-- Semantic characterization of `bitLengthFormula x y`: evaluates to `Set.univ` iff
`evalTerm ξ y < binaryStringLen (evalTerm ξ x)`, and `∅` otherwise. -/
theorem evalFormula_bitLengthFormula (ξ : Env) (x y : Term) :
    evalFormula ξ (bitLengthFormula x y) =
      if evalTerm ξ y < binaryStringLen (evalTerm ξ x) then Set.univ else ∅ := by
  refine evalFormula_eq_ite_of_isArithmetic (by simp) ξ ?_
  dsimp only [bitLengthFormula]
  generalize hv : max (maxTermVar x) (maxTermVar y) + 1 = v
  have hfx : ∀ k, v + k ∉ freeVarsTerm x := fun k hx ↦ by
    have := lt_succ_maxTermVar x hx; omega
  have hfy : ∀ k, v + k ∉ freeVarsTerm y := fun k hy ↦ by
    have := lt_succ_maxTermVar y hy; omega
  rw [evalFormula_exists_eq_univ_iff (by simp)]
  have hbody : ∀ L : ℕ,
      evalFormula (envUpdate ξ v L)
        (.exists (v + 1) (.exists (v + 2)
          (.and (pow2Formula (.var v) (.var (v + 1)))
            (.and (pow2Formula (.succ (.var v)) (.var (v + 2)))
              (.and (.leTerm (.var (v + 1)) (.succ x) (v + 3))
                (.and (.ltTerm (.succ x) (.var (v + 2)) (v + 3))
                  (.ltTerm y (.var v) (v + 3)))))))) = Set.univ ↔
      2 ^ L ≤ evalTerm ξ x + 1 ∧ evalTerm ξ x + 1 < 2 ^ (L + 1) ∧ evalTerm ξ y < L := by
    intro L
    rw [evalFormula_exists_eq_univ_iff (by simp)]
    have hpL : ∀ pL : ℕ,
        evalFormula (envUpdate (envUpdate ξ v L) (v + 1) pL)
          (.exists (v + 2)
            (.and (pow2Formula (.var v) (.var (v + 1)))
              (.and (pow2Formula (.succ (.var v)) (.var (v + 2)))
                (.and (.leTerm (.var (v + 1)) (.succ x) (v + 3))
                  (.and (.ltTerm (.succ x) (.var (v + 2)) (v + 3))
                    (.ltTerm y (.var v) (v + 3))))))) = Set.univ ↔
        pL = 2 ^ L ∧ 2 ^ L ≤ evalTerm ξ x + 1 ∧
          evalTerm ξ x + 1 < 2 ^ (L + 1) ∧ evalTerm ξ y < L := by
      intro pL
      rw [evalFormula_exists_eq_univ_iff (by simp)]
      have hpL1 : ∀ pL1 : ℕ,
          evalFormula (envUpdate (envUpdate (envUpdate ξ v L) (v + 1) pL) (v + 2) pL1)
            (.and (pow2Formula (.var v) (.var (v + 1)))
              (.and (pow2Formula (.succ (.var v)) (.var (v + 2)))
                (.and (.leTerm (.var (v + 1)) (.succ x) (v + 3))
                  (.and (.ltTerm (.succ x) (.var (v + 2)) (v + 3))
                    (.ltTerm y (.var v) (v + 3)))))) = Set.univ ↔
          pL = 2 ^ L ∧ pL1 = 2 ^ (L + 1) ∧ pL ≤ evalTerm ξ x + 1 ∧
            evalTerm ξ x + 1 < pL1 ∧ evalTerm ξ y < L := by
        intro pL1
        let ξ₃ := envUpdate (envUpdate (envUpdate ξ v L) (v + 1) pL) (v + 2) pL1
        have hv0 : ξ₃ v = L := by
          dsimp only [ξ₃]
          rw [envUpdate_of_ne _ _ (by omega), envUpdate_of_ne _ _ (by omega), envUpdate_same]
        have hv1 : ξ₃ (v + 1) = pL := by
          dsimp only [ξ₃]; rw [envUpdate_of_ne _ _ (by omega), envUpdate_same]
        have hv2 : ξ₃ (v + 2) = pL1 := envUpdate_same _ _ _
        have hx3 : evalTerm ξ₃ x = evalTerm ξ x := evalTerm_congr_env fun z hz ↦ by
          have := lt_succ_maxTermVar x hz
          dsimp only [ξ₃]
          rw [envUpdate_of_ne _ _ (by omega), envUpdate_of_ne _ _ (by omega),
            envUpdate_of_ne _ _ (by omega)]
        have hy3 : evalTerm ξ₃ y = evalTerm ξ y := evalTerm_congr_env fun z hz ↦ by
          have := lt_succ_maxTermVar y hz
          dsimp only [ξ₃]
          rw [envUpdate_of_ne _ _ (by omega), envUpdate_of_ne _ _ (by omega),
            envUpdate_of_ne _ _ (by omega)]
        have h1 : evalFormula ξ₃ (pow2Formula (.var v) (.var (v + 1))) = Set.univ ↔
            pL = 2 ^ L := by
          rw [evalFormula_pow2Formula, evalTerm_var, evalTerm_var, hv0, hv1]
          split_ifs with hc <;> simp [hc, Set.empty_ne_univ]
        have h2 : evalFormula ξ₃ (pow2Formula (.succ (.var v)) (.var (v + 2))) = Set.univ ↔
            pL1 = 2 ^ (L + 1) := by
          rw [evalFormula_pow2Formula, evalTerm_succ, evalTerm_var, evalTerm_var, hv0, hv2]
          split_ifs with hc <;> simp [hc, Set.empty_ne_univ]
        have h3 : evalFormula ξ₃ (.leTerm (.var (v + 1)) (.succ x) (v + 3)) = Set.univ ↔
            pL ≤ evalTerm ξ x + 1 := by
          rw [evalFormula_leTerm_eq_univ_iff _ (by simp) (by simp [hfx 3]),
            evalTerm_var, evalTerm_succ, hv1, hx3]
        have h4 : evalFormula ξ₃ (.ltTerm (.succ x) (.var (v + 2)) (v + 3)) = Set.univ ↔
            evalTerm ξ x + 1 < pL1 := by
          rw [evalFormula_ltTerm_eq_univ_iff _ (by simp [hfx 3]) (by simp),
            evalTerm_succ, evalTerm_var, hx3, hv2]
        have h5 : evalFormula ξ₃ (.ltTerm y (.var v) (v + 3)) = Set.univ ↔
            evalTerm ξ y < L := by
          rw [evalFormula_ltTerm_eq_univ_iff _ (hfy 3) (by simp),
            evalTerm_var, hy3, hv0]
        dsimp only [ξ₃] at h1 h2 h3 h4 h5
        simp only [evalFormula_and_eq_univ_iff, h1, h2, h3, h4, h5]
      simp_rw [hpL1]
      exact ⟨fun ⟨pL1, hpL_eq, hpL1_eq, hle, hlt, hyL⟩ ↦
        ⟨hpL_eq, hpL_eq ▸ hle, hpL1_eq ▸ hlt, hyL⟩,
        fun ⟨hpL_eq, hle, hlt, hyL⟩ ↦ ⟨2 ^ (L + 1), hpL_eq, rfl, hpL_eq.symm ▸ hle, hlt, hyL⟩⟩
    simp_rw [hpL]
    exact ⟨fun ⟨_, _, hle, hlt, hyL⟩ ↦ ⟨hle, hlt, hyL⟩,
      fun ⟨hle, hlt, hyL⟩ ↦ ⟨2 ^ L, rfl, hle, hlt, hyL⟩⟩
  simp_rw [hbody]
  refine ⟨fun ⟨L, hle, hlt, hyL⟩ ↦ ?_, fun hyl ↦ ?_⟩
  · have hL : binaryStringLen (evalTerm ξ x) = L := (binaryStringLen_eq_iff _ L).mpr ⟨hle, hlt⟩
    exact hL ▸ hyL
  · exact ⟨binaryStringLen (evalTerm ξ x), two_pow_binaryStringLen_le _,
      lt_two_pow_binaryStringLen_succ _, hyl⟩

/-- Pure arithmetic `MQPA` formula `nthBitFormula x y` expressing `binaryStringBit x y = true`
(when `y < binaryStringLen x`; more generally `((x + 1 - 2 ^ binaryStringLen x) / 2 ^ y) % 2 = 1`).
-/
def nthBitFormula (x y : Term) : Formula :=
  let v := max (maxTermVar x) (maxTermVar y) + 1
  let L := Term.var v
  let pL := Term.var (v + 1)
  let pL1 := Term.var (v + 2)
  let py := Term.var (v + 3)
  let m := Term.var (v + 4)
  let q := Term.var (v + 5)
  let r := Term.var (v + 6)
  let w := Term.var (v + 7)
  Formula.exists v (Formula.exists (v + 1) (Formula.exists (v + 2) (Formula.exists (v + 3)
    (Formula.exists (v + 4) (Formula.exists (v + 5) (Formula.exists (v + 6)
      (Formula.and (pow2Formula L pL)
        (Formula.and (pow2Formula (Term.succ L) pL1)
          (Formula.and (Formula.leTerm pL (Term.succ x) (v + 7))
            (Formula.and (Formula.ltTerm (Term.succ x) pL1 (v + 7))
              (Formula.and (Formula.eq (Term.add pL m) (Term.succ x))
                (Formula.and (pow2Formula y py)
                  (Formula.and (Formula.eq m (Term.add (Term.mul py q) r))
                    (Formula.and (Formula.ltTerm r py (v + 7))
                      (Formula.exists (v + 7)
                        (Formula.eq q
                          (Term.add (Term.mul (numeral 2) w) (numeral 1))))))))))))))))))

/-- `nthBitFormula x y` is a pure first-order arithmetic formula. -/
@[simp] lemma isArithmeticFormula_nthBitFormula (x y : Term) :
    IsArithmeticFormula (nthBitFormula x y) := by
  simp [nthBitFormula]

/-- Semantic characterization of `nthBitFormula x y`: evaluates to `Set.univ` iff
`binaryStringBit (evalTerm ξ x) (evalTerm ξ y) = true`, and `∅` otherwise. -/
theorem evalFormula_nthBitFormula (ξ : Env) (x y : Term) :
    evalFormula ξ (nthBitFormula x y) =
      if binaryStringBit (evalTerm ξ x) (evalTerm ξ y) = true then Set.univ else ∅ := by
  refine evalFormula_eq_ite_of_isArithmetic (by simp) ξ ?_
  dsimp only [nthBitFormula]
  generalize hv : max (maxTermVar x) (maxTermVar y) + 1 = v
  have hfx : ∀ k, v + k ∉ freeVarsTerm x := fun k hx ↦ by
    have := lt_succ_maxTermVar x hx; omega
  have hfy : ∀ k, v + k ∉ freeVarsTerm y := fun k hy ↦ by
    have := lt_succ_maxTermVar y hy; omega
  have hbody : ∀ L pL pL1 py m q r : ℕ,
      evalFormula
        (envUpdate (envUpdate (envUpdate (envUpdate (envUpdate (envUpdate (envUpdate ξ v L)
          (v + 1) pL) (v + 2) pL1) (v + 3) py) (v + 4) m) (v + 5) q) (v + 6) r)
        (.and (pow2Formula (.var v) (.var (v + 1)))
          (.and (pow2Formula (.succ (.var v)) (.var (v + 2)))
            (.and (.leTerm (.var (v + 1)) (.succ x) (v + 7))
              (.and (.ltTerm (.succ x) (.var (v + 2)) (v + 7))
                (.and (.eq (.add (.var (v + 1)) (.var (v + 4))) (.succ x))
                  (.and (pow2Formula y (.var (v + 3)))
                    (.and (.eq (.var (v + 4))
                        (.add (.mul (.var (v + 3)) (.var (v + 5))) (.var (v + 6))))
                      (.and (.ltTerm (.var (v + 6)) (.var (v + 3)) (v + 7))
                        (.exists (v + 7)
                          (.eq (.var (v + 5))
                            (.add (.mul (numeral 2) (.var (v + 7))) (numeral 1)))))))))))) =
        Set.univ ↔
      pL = 2 ^ L ∧ pL1 = 2 ^ (L + 1) ∧ pL ≤ evalTerm ξ x + 1 ∧ evalTerm ξ x + 1 < pL1 ∧
        pL + m = evalTerm ξ x + 1 ∧ py = 2 ^ evalTerm ξ y ∧ m = py * q + r ∧ r < py ∧
        q % 2 = 1 := by
    intro L pL pL1 py m q r
    let ξ₇ := envUpdate (envUpdate (envUpdate (envUpdate (envUpdate (envUpdate (envUpdate ξ v L)
      (v + 1) pL) (v + 2) pL1) (v + 3) py) (v + 4) m) (v + 5) q) (v + 6) r
    have hv0 : ξ₇ v = L := by
      dsimp only [ξ₇]
      iterate 6 rw [envUpdate_of_ne _ _ (by omega)]
      exact envUpdate_same _ _ _
    have hv1 : ξ₇ (v + 1) = pL := by
      dsimp only [ξ₇]
      iterate 5 rw [envUpdate_of_ne _ _ (by omega)]
      exact envUpdate_same _ _ _
    have hv2 : ξ₇ (v + 2) = pL1 := by
      dsimp only [ξ₇]
      iterate 4 rw [envUpdate_of_ne _ _ (by omega)]
      exact envUpdate_same _ _ _
    have hv3 : ξ₇ (v + 3) = py := by
      dsimp only [ξ₇]
      iterate 3 rw [envUpdate_of_ne _ _ (by omega)]
      exact envUpdate_same _ _ _
    have hv4 : ξ₇ (v + 4) = m := by
      dsimp only [ξ₇]
      iterate 2 rw [envUpdate_of_ne _ _ (by omega)]
      exact envUpdate_same _ _ _
    have hv5 : ξ₇ (v + 5) = q := by
      dsimp only [ξ₇]
      rw [envUpdate_of_ne _ _ (by omega), envUpdate_same]
    have hv6 : ξ₇ (v + 6) = r := envUpdate_same _ _ _
    have hx7 : evalTerm ξ₇ x = evalTerm ξ x := evalTerm_congr_env fun z hz ↦ by
      have := lt_succ_maxTermVar x hz
      dsimp only [ξ₇]
      iterate 7 rw [envUpdate_of_ne _ _ (by omega)]
    have hy7 : evalTerm ξ₇ y = evalTerm ξ y := evalTerm_congr_env fun z hz ↦ by
      have := lt_succ_maxTermVar y hz
      dsimp only [ξ₇]
      iterate 7 rw [envUpdate_of_ne _ _ (by omega)]
    have h1 : evalFormula ξ₇ (pow2Formula (.var v) (.var (v + 1))) = Set.univ ↔ pL = 2 ^ L := by
      rw [evalFormula_pow2Formula, evalTerm_var, evalTerm_var, hv0, hv1]
      split_ifs with hc <;> simp [hc, Set.empty_ne_univ]
    have h2 : evalFormula ξ₇ (pow2Formula (.succ (.var v)) (.var (v + 2))) = Set.univ ↔
        pL1 = 2 ^ (L + 1) := by
      rw [evalFormula_pow2Formula, evalTerm_succ, evalTerm_var, evalTerm_var, hv0, hv2]
      split_ifs with hc <;> simp [hc, Set.empty_ne_univ]
    have h3 : evalFormula ξ₇ (.leTerm (.var (v + 1)) (.succ x) (v + 7)) = Set.univ ↔
        pL ≤ evalTerm ξ x + 1 := by
      rw [evalFormula_leTerm_eq_univ_iff _ (by simp) (by simp [hfx 7]),
        evalTerm_var, evalTerm_succ, hv1, hx7]
    have h4 : evalFormula ξ₇ (.ltTerm (.succ x) (.var (v + 2)) (v + 7)) = Set.univ ↔
        evalTerm ξ x + 1 < pL1 := by
      rw [evalFormula_ltTerm_eq_univ_iff _ (by simp [hfx 7]) (by simp),
        evalTerm_succ, evalTerm_var, hx7, hv2]
    have h5 : evalFormula ξ₇ (.eq (.add (.var (v + 1)) (.var (v + 4))) (.succ x)) = Set.univ ↔
        pL + m = evalTerm ξ x + 1 := by
      rw [evalFormula_eq_eq_univ_iff, evalTerm_add, evalTerm_var, evalTerm_var, evalTerm_succ,
        hv1, hv4, hx7]
    have h6 : evalFormula ξ₇ (pow2Formula y (.var (v + 3))) = Set.univ ↔
        py = 2 ^ evalTerm ξ y := by
      rw [evalFormula_pow2Formula, evalTerm_var, hy7, hv3]
      split_ifs with hc <;> simp [hc, Set.empty_ne_univ]
    have h7 : evalFormula ξ₇
        (.eq (.var (v + 4)) (.add (.mul (.var (v + 3)) (.var (v + 5))) (.var (v + 6)))) =
        Set.univ ↔ m = py * q + r := by
      rw [evalFormula_eq_eq_univ_iff, evalTerm_var, evalTerm_add, evalTerm_mul, evalTerm_var,
        evalTerm_var, evalTerm_var, hv4, hv3, hv5, hv6]
    have h8 : evalFormula ξ₇ (.ltTerm (.var (v + 6)) (.var (v + 3)) (v + 7)) = Set.univ ↔
        r < py := by
      rw [evalFormula_ltTerm_eq_univ_iff _ (by simp) (by simp),
        evalTerm_var, evalTerm_var, hv6, hv3]
    have h9 : evalFormula ξ₇
        (.exists (v + 7) (.eq (.var (v + 5))
          (.add (.mul (numeral 2) (.var (v + 7))) (numeral 1)))) = Set.univ ↔ q % 2 = 1 := by
      rw [evalFormula_exists_eq_univ_iff (by simp)]
      have hw_iff : ∀ w : ℕ,
          evalFormula (envUpdate ξ₇ (v + 7) w)
            (.eq (.var (v + 5)) (.add (.mul (numeral 2) (.var (v + 7))) (numeral 1))) =
            Set.univ ↔ q = 2 * w + 1 := by
        intro w
        rw [evalFormula_eq_eq_univ_iff, evalTerm_var, evalTerm_add, evalTerm_mul, evalTerm_numeral,
          evalTerm_var, evalTerm_numeral, envUpdate_of_ne _ _ (by omega), envUpdate_same, hv5]
      simp_rw [hw_iff]
      exact ⟨fun ⟨w, hw⟩ ↦ by omega, fun hodd ↦ ⟨q / 2, by omega⟩⟩
    dsimp only [ξ₇] at h1 h2 h3 h4 h5 h6 h7 h8 h9
    simp only [evalFormula_and_eq_univ_iff, h1, h2, h3, h4, h5, h6, h7, h8, h9]
  let vx := evalTerm ξ x
  let vy := evalTerm ξ y
  refine ⟨fun h ↦ ?_, fun hbit ↦ ?_⟩
  · rw [evalFormula_exists_eq_univ_iff (by simp)] at h; rcases h with ⟨L, h⟩
    rw [evalFormula_exists_eq_univ_iff (by simp)] at h; rcases h with ⟨pL, h⟩
    rw [evalFormula_exists_eq_univ_iff (by simp)] at h; rcases h with ⟨pL1, h⟩
    rw [evalFormula_exists_eq_univ_iff (by simp)] at h; rcases h with ⟨py, h⟩
    rw [evalFormula_exists_eq_univ_iff (by simp)] at h; rcases h with ⟨m, h⟩
    rw [evalFormula_exists_eq_univ_iff (by simp)] at h; rcases h with ⟨q, h⟩
    rw [evalFormula_exists_eq_univ_iff (by simp)] at h; rcases h with ⟨r, h⟩
    obtain ⟨hpL, hpL1, hle, hlt, hm, hpy, hmqr, hr, hq2⟩ := (hbody L pL pL1 py m q r).mp h
    subst hpL hpL1 hpy
    have hL : binaryStringLen vx = L := (binaryStringLen_eq_iff vx L).mpr ⟨hle, hlt⟩
    have hm' : m = vx + 1 - 2 ^ binaryStringLen vx := by rw [hL]; omega
    have hq : q = m / 2 ^ vy := by
      rw [hmqr, Nat.mul_add_div (pow_pos (by norm_num) vy), Nat.div_eq_of_lt hr, add_zero]
    dsimp only [vx, vy] at hm' hq
    rw [hq, hm'] at hq2
    simpa [binaryStringBit, decide_eq_true_eq] using hq2
  · let L := binaryStringLen vx
    let m := vx + 1 - 2 ^ L
    let py := 2 ^ vy
    let q := m / py
    let r := m % py
    have hbit' : q % 2 = 1 := by
      simpa [binaryStringBit, L, m, py, q, decide_eq_true_eq] using hbit
    have hpy : 0 < py := pow_pos (by norm_num) vy
    rw [evalFormula_exists_eq_univ_iff (by simp)]; refine ⟨L, ?_⟩
    rw [evalFormula_exists_eq_univ_iff (by simp)]; refine ⟨2 ^ L, ?_⟩
    rw [evalFormula_exists_eq_univ_iff (by simp)]; refine ⟨2 ^ (L + 1), ?_⟩
    rw [evalFormula_exists_eq_univ_iff (by simp)]; refine ⟨py, ?_⟩
    rw [evalFormula_exists_eq_univ_iff (by simp)]; refine ⟨m, ?_⟩
    rw [evalFormula_exists_eq_univ_iff (by simp)]; refine ⟨q, ?_⟩
    rw [evalFormula_exists_eq_univ_iff (by simp)]; refine ⟨r, ?_⟩
    exact (hbody L (2 ^ L) (2 ^ (L + 1)) py m q r).mpr ⟨rfl, rfl, two_pow_binaryStringLen_le vx,
      lt_two_pow_binaryStringLen_succ vx, Nat.add_sub_of_le (two_pow_binaryStringLen_le vx),
      rfl, (Nat.div_add_mod m py).symm, Nat.mod_lt m hpy, hbit'⟩

/-- The Infinite Monkey Theorem formula $F_{\mathtt{IMT}}$ (`monkey.tex`, line 12):
`∀ x. C^{1/1} ∀ y. ∃ z. ∀ w. F(x, w) → (G(x, w) ↔ FLIP(y + z + w))`. -/
def imtFormula : Formula :=
  .forall 0 (.box (numeral 1) (numeral 1)
    (.forall 1 (.exists 2 (.forall 3
      (.imp (bitLengthFormula (.var 0) (.var 3))
        (.iff (nthBitFormula (.var 0) (.var 3))
          (.flip (.add (.add (.var 1) (.var 2)) (.var 3)))))))))

/-- Helper cylinder of sequences matching binary string `n : ℕ` starting at position `p : ℕ`. -/
private def imtMatchEvent (n p : ℕ) : Set CantorSpace :=
  {ω : CantorSpace | ∀ w < binaryStringLen n, ω (p + w) = binaryStringBit n w}

private lemma imtMatchEvent_eq_setPi (n p : ℕ) :
    imtMatchEvent n p =
      Set.pi ((Finset.range (binaryStringLen n)).image (fun w ↦ p + w) : Set ℕ)
        (fun i ↦ {binaryStringBit n (i - p)}) := by
  ext ω
  simp only [imtMatchEvent, Set.mem_ofPred_eq, Set.mem_pi, Finset.coe_image, Finset.coe_range,
    Set.mem_image, Set.mem_Iio, Set.mem_singleton_iff, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, Nat.add_sub_cancel_left]

private lemma measurableSet_imtMatchEvent (n p : ℕ) : MeasurableSet (imtMatchEvent n p) := by
  rw [imtMatchEvent_eq_setPi]
  exact MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦ MeasurableSet.of_discrete

private lemma fairCoinMeasure_imtMatchEvent (n p : ℕ) :
    Computability.fairCoinMeasure (imtMatchEvent n p) = (2 : ℝ≥0∞)⁻¹ ^ binaryStringLen n := by
  rw [imtMatchEvent_eq_setPi]
  let s : Finset ℕ := (Finset.range (binaryStringLen n)).image (fun w ↦ p + w)
  have hpi :
      Set.pi (s : Set ℕ) (fun i ↦ {binaryStringBit n (i - p)}) =
        Set.pi (s : Finset ℕ) (fun i ↦ ({binaryStringBit n (i - p)} : Set Bool)) := rfl
  rw [Computability.fairCoinMeasure_def, hpi, MeasureTheory.Measure.infinitePi_pi]
  · have hprod : (∏ i ∈ s, Computability.fairCoinBitMeasure {binaryStringBit n (i - p)}) =
        ∏ _i ∈ s, (2 : ℝ≥0∞)⁻¹ :=
      Finset.prod_congr rfl fun i _ ↦ Computability.fairCoinBitMeasure_singleton _
    have hcard : s.card = binaryStringLen n := by
      rw [Finset.card_image_of_injective _ (fun a b h ↦ by omega), Finset.card_range]
    rw [hprod, Finset.prod_const, hcard]
  · exact fun _ _ ↦ MeasurableSet.of_discrete

/-- Disjointness on indices `q ↦ q * L + 1` gives independence of the block events `V_q^n`
(`monkey.tex`, line 33). -/
private lemma iIndepSet_imtBlock (n : ℕ) (_hn : 0 < binaryStringLen n) :
    ProbabilityTheory.iIndepSet (fun q : ℕ ↦ imtMatchEvent n (q * binaryStringLen n + 1))
      Computability.fairCoinMeasure := by
  let L := binaryStringLen n
  let blockFinset : ℕ → Finset ℕ := fun q ↦ (Finset.range L).image (fun w ↦ q * L + 1 + w)
  have hdisj : Pairwise fun q₁ q₂ ↦ Disjoint (blockFinset q₁) (blockFinset q₂) := by
    intro q₁ q₂ hne
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    simp only [blockFinset, Finset.mem_image, Finset.mem_range] at hi₁ hi₂
    rcases hi₁ with ⟨w₁, hw₁, hi₁_eq⟩
    rcases hi₂ with ⟨w₂, hw₂, hi₂_eq⟩
    have h1 : q₁ * L + 1 + w₁ < (q₁ + 1) * L + 1 := by nlinarith
    have h2 : q₂ * L + 1 + w₂ < (q₂ + 1) * L + 1 := by nlinarith
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have : (q₁ + 1) * L ≤ q₂ * L := Nat.mul_le_mul_right L hlt
      omega
    · have : (q₂ + 1) * L ≤ q₁ * L := Nat.mul_le_mul_right L hlt
      omega
  rw [ProbabilityTheory.iIndepSet_iff_meas_biInter (fun q ↦ measurableSet_imtMatchEvent n _)]
  intro s
  let B : Finset ℕ := s.biUnion blockFinset
  have hev : (⋂ q ∈ s, imtMatchEvent n (q * L + 1)) =
      Set.pi (B : Set ℕ) (fun i ↦ {binaryStringBit n ((i - 1) % L)}) := by
    ext ω
    simp only [Set.mem_iInter, imtMatchEvent, Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe,
      B, Finset.mem_biUnion, blockFinset, Finset.mem_image, Finset.mem_range,
      Set.mem_singleton_iff]
    refine ⟨fun h i ⟨q, hqs, w, hwL, hi_eq⟩ ↦ ?_, fun h q hqs w hwL ↦ ?_⟩
    · subst hi_eq
      have hmod : (q * L + 1 + w - 1) % L = w := by
        have hsub : q * L + 1 + w - 1 = w + L * q := by rw [mul_comm q L]; omega
        rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hwL]
      rw [hmod]
      exact h q hqs w hwL
    · have hmem : ∃ q' ∈ s, ∃ w' < L, q' * L + 1 + w' = q * L + 1 + w := ⟨q, hqs, w, hwL, rfl⟩
      have hmod : (q * L + 1 + w - 1) % L = w := by
        have hsub : q * L + 1 + w - 1 = w + L * q := by rw [mul_comm q L]; omega
        rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hwL]
      have hval := h (q * L + 1 + w) hmem
      rwa [hmod] at hval
  have hpi : Set.pi (B : Set ℕ) (fun i ↦ {binaryStringBit n ((i - 1) % L)}) =
      Set.pi (B : Finset ℕ) (fun i ↦ ({binaryStringBit n ((i - 1) % L)} : Set Bool)) := rfl
  rw [hev]
  nth_rw 1 [Computability.fairCoinMeasure_def]
  rw [hpi, MeasureTheory.Measure.infinitePi_pi]
  · have hprodL : (∏ i ∈ B, Computability.fairCoinBitMeasure {binaryStringBit n ((i - 1) % L)}) =
        ∏ _i ∈ B, (2 : ℝ≥0∞)⁻¹ :=
      Finset.prod_congr rfl fun _ _ ↦ Computability.fairCoinBitMeasure_singleton _
    have hcardB : B.card = s.card * L := by
      rw [Finset.card_biUnion (fun q₁ _ q₂ _ hne ↦ hdisj hne)]
      have hcard_each : ∀ q ∈ s, (blockFinset q).card = L := fun q _ ↦ by
        dsimp only [blockFinset]
        rw [Finset.card_image_of_injective _ (fun a b h ↦ by omega), Finset.card_range]
      rw [Finset.sum_congr rfl hcard_each, Finset.sum_const, smul_eq_mul]
    have hprodR : (∏ q ∈ s, Computability.fairCoinMeasure (imtMatchEvent n (q * L + 1))) =
        ((2 : ℝ≥0∞)⁻¹ ^ L) ^ s.card := by
      have heach : ∀ q ∈ s, Computability.fairCoinMeasure (imtMatchEvent n (q * L + 1)) =
          (2 : ℝ≥0∞)⁻¹ ^ L := fun q _ ↦ fairCoinMeasure_imtMatchEvent n _
      rw [Finset.prod_congr rfl heach, Finset.prod_const]
    rw [hprodL, Finset.prod_const, hcardB, hprodR, ← pow_mul, mul_comm]
  · exact fun _ _ ↦ MeasurableSet.of_discrete

/-- Theorem (`monkey.tex`, lines 11–47): the Infinite Monkey Theorem formula `imtFormula` is
valid in `MQPA`. -/
theorem valid_imtFormula : Valid imtFormula := by
  rw [valid_def]
  intro ξ
  rw [imtFormula, evalFormula_forall_eq_univ_iff]
  intro n
  rw [evalFormula_box_eq_univ_iff_ennreal]
  suffices h : (1 : ℝ≥0∞) ≤ Computability.fairCoinMeasure
      (evalFormula (envUpdate ξ 0 n)
        (.forall 1 (.exists 2 (.forall 3
          (.imp (bitLengthFormula (.var 0) (.var 3))
            (.iff (nthBitFormula (.var 0) (.var 3))
              (.flip (.add (.add (.var 1) (.var 2)) (.var 3))))))))) by
    refine ⟨by simp, ?_⟩
    simpa [evalTerm_numeral] using h
  have hinner_eq :
      evalFormula (envUpdate ξ 0 n)
        (.forall 1 (.exists 2 (.forall 3
          (.imp (bitLengthFormula (.var 0) (.var 3))
            (.iff (nthBitFormula (.var 0) (.var 3))
              (.flip (.add (.add (.var 1) (.var 2)) (.var 3)))))))) =
      ⋂ p : ℕ, ⋃ z : ℕ, imtMatchEvent n (p + z) := by
    ext ω'
    simp only [evalFormula_forall, evalFormula_exists, Set.mem_iInter, Set.mem_iUnion]
    refine forall_congr' fun p ↦ exists_congr fun z ↦ ?_
    simp only [imtMatchEvent, Set.mem_ofPred_eq]
    refine forall_congr' fun w ↦ ?_
    let ξ₃ := envUpdate (envUpdate (envUpdate (envUpdate ξ 0 n) 1 p) 2 z) 3 w
    have hx3 : ξ₃ 0 = n := by
      dsimp only [ξ₃]; iterate 3 rw [envUpdate_of_ne _ _ (by omega)]
      exact envUpdate_same _ _ _
    have hy3 : ξ₃ 1 = p := by
      dsimp only [ξ₃]; iterate 2 rw [envUpdate_of_ne _ _ (by omega)]
      exact envUpdate_same _ _ _
    have hz3 : ξ₃ 2 = z := by
      dsimp only [ξ₃]; rw [envUpdate_of_ne _ _ (by omega), envUpdate_same]
    have hw3 : ξ₃ 3 = w := envUpdate_same _ _ _
    dsimp only [ξ₃] at hx3 hy3 hz3 hw3
    simp only [evalFormula_imp, Formula.iff_def, evalFormula_and, evalFormula_bitLengthFormula,
      evalFormula_nthBitFormula, evalFormula_flip, evalTerm_add, evalTerm_var,
      hx3, hy3, hz3, hw3, mem_flipSet_iff, Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff]
    by_cases hwlen : w < binaryStringLen n
    · simp only [hwlen, ↓reduceIte, Set.mem_univ, not_true_eq_false, false_or]
      cases hbit : binaryStringBit n w <;> cases hωw : ω' (p + z + w) <;> simp
    · simp [hwlen]
  rw [hinner_eq]
  by_cases hlen : binaryStringLen n = 0
  · have huniv : (⋂ p : ℕ, ⋃ z : ℕ, imtMatchEvent n (p + z)) = Set.univ := by
      ext ω'
      simp [imtMatchEvent, hlen]
    rw [huniv, Computability.fairCoinMeasure_univ]
  · have hpos : 0 < binaryStringLen n := Nat.pos_of_ne_zero hlen
    let V : ℕ → Set CantorSpace := fun q ↦ imtMatchEvent n (q * binaryStringLen n + 1)
    have hVm : ∀ q, MeasurableSet (V q) := fun q ↦ measurableSet_imtMatchEvent n _
    have hVi : ProbabilityTheory.iIndepSet V Computability.fairCoinMeasure :=
      iIndepSet_imtBlock n hpos
    have hVsum : (∑' q : ℕ, Computability.fairCoinMeasure (V q)) = ⊤ := by
      have hconst : ∀ q : ℕ, Computability.fairCoinMeasure (V q) =
          (2 : ℝ≥0∞)⁻¹ ^ binaryStringLen n :=
        fun q ↦ fairCoinMeasure_imtMatchEvent n (q * binaryStringLen n + 1)
      simp_rw [hconst]
      rw [ENNReal.tsum_const]
      simp [ENNReal.top_mul]
    have hbc := second_borel_cantelli_cantor hVm hVi hVsum
    have hsub : (⋂ p : ℕ, ⋃ q : ℕ, ⋃ (_ : p < q), V q) ⊆
        ⋂ p : ℕ, ⋃ z : ℕ, imtMatchEvent n (p + z) := by
      intro ω' hω'
      simp only [Set.mem_iInter, Set.mem_iUnion, exists_prop] at hω' ⊢
      intro p
      obtain ⟨q, hq, hV⟩ := hω' p
      have hpq : p ≤ q * binaryStringLen n + 1 := by
        have h1 : p + 1 ≤ q := hq
        have h2 : q ≤ q * binaryStringLen n := Nat.le_mul_of_pos_right q hpos
        omega
      refine ⟨q * binaryStringLen n + 1 - p, ?_⟩
      simpa [Nat.add_sub_of_le hpq] using hV
    calc (1 : ℝ≥0∞)
        = Computability.fairCoinMeasure (⋂ p : ℕ, ⋃ q : ℕ, ⋃ (_ : p < q), V q) := hbc.symm
      _ ≤ Computability.fairCoinMeasure (⋂ p : ℕ, ⋃ z : ℕ, imtMatchEvent n (p + z)) :=
          MeasureTheory.measure_mono hsub

end InfiniteMonkeyTheorem

section RandomWalkTheorem

/-- Position after `n` steps of the simple random walk on `ℤ` starting at `i : ℤ` induced by
`ω : CantorSpace`: step `k` moves `+1` if `ω k = true` and `-1` if `ω k = false`. -/
def walkPosition (ω : CantorSpace) (i : ℤ) : ℕ → ℤ
  | 0 => i
  | n + 1 => walkPosition ω i n + if ω n then 1 else -1

@[simp] lemma walkPosition_zero (ω : CantorSpace) (i : ℤ) : walkPosition ω i 0 = i := by rfl

@[simp] lemma walkPosition_succ (ω : CantorSpace) (i : ℤ) (n : ℕ) :
    walkPosition ω i (n + 1) = walkPosition ω i n + if ω n then 1 else -1 := by rfl

/-- Event `U_{ij}^{(n)} ⊆ CantorSpace` that the simple random walk starting from `i` is at `j`
after `n` steps (`monkey.tex`, Theorem 2). -/
def walkHitEvent (i j : ℤ) (n : ℕ) : Set CantorSpace :=
  {ω : CantorSpace | walkPosition ω i n = j}

/-- Number of `true` steps (`ω v = true`) among `v < n`. -/
def countTrueSteps (ω : CantorSpace) (n : ℕ) : ℕ :=
  ((Finset.range n).filter (fun v ↦ ω v = true)).card

lemma countTrueSteps_zero (ω : CantorSpace) : countTrueSteps ω 0 = 0 := by rfl

lemma countTrueSteps_succ (ω : CantorSpace) (n : ℕ) :
    countTrueSteps ω (n + 1) = countTrueSteps ω n + if ω n then 1 else 0 := by
  simp only [countTrueSteps, Finset.range_add_one, Finset.filter_insert]
  split_ifs with h <;> simp [h]

/-- Exact formula `walkPosition ω i n = i + 2 * countTrueSteps ω n - n`. -/
theorem walkPosition_eq_countTrueSteps (ω : CantorSpace) (i : ℤ) (n : ℕ) :
    walkPosition ω i n = i + 2 * (countTrueSteps ω n : ℤ) - n := by
  induction n with
  | zero => simp [walkPosition_zero, countTrueSteps_zero]
  | succ n ih =>
    rw [walkPosition_succ, ih, countTrueSteps_succ]
    cases h : ω n <;> simp <;> omega

/-- `walkPosition ω i n = i` iff `n` is even and `countTrueSteps ω n = n / 2`. -/
theorem walkPosition_eq_self_iff (ω : CantorSpace) (i : ℤ) (n : ℕ) :
    walkPosition ω i n = i ↔ n % 2 = 0 ∧ countTrueSteps ω n = n / 2 := by
  rw [walkPosition_eq_countTrueSteps]
  omega

/-- Every `walkPosition · i n` is measurable on Cantor space. -/
lemma measurable_walkPosition (i : ℤ) (n : ℕ) :
    Measurable (fun ω : CantorSpace ↦ walkPosition ω i n) := by
  induction n with
  | zero =>
    have h0 : (fun ω : CantorSpace ↦ walkPosition ω i 0) = fun _ ↦ i := by ext ω; simp
    rw [h0]
    exact measurable_const
  | succ n ih =>
    have hbit : MeasurableSet {ω : CantorSpace | ω n = true} := by
      have heq : {ω : CantorSpace | ω n = true} = flipSet n := by ext ω; simp
      rw [heq]
      exact measurableSet_flipSet n
    have hstep : Measurable (fun ω : CantorSpace ↦ if ω n then (1 : ℤ) else -1) :=
      Measurable.ite hbit measurable_const measurable_const
    exact ih.add hstep

/-- Every `walkHitEvent i j n` is measurable on Cantor space. -/
lemma measurableSet_walkHitEvent (i j : ℤ) (n : ℕ) :
    MeasurableSet (walkHitEvent i j n) :=
  (measurable_walkPosition i n) (measurableSet_singleton j)

/-- A finite prefix of `walkPosition ω i` determines and is determined by `ω 0, ..., ω (n - 1)`. -/
private lemma walkPosition_prefix_eq_iff (i : ℤ) (n : ℕ) (w : Fin (n + 1) → ℤ) :
    (∀ k : Fin (n + 1), walkPosition · i k = w k) =
      fun ω ↦ walkPosition ω i 0 = w 0 ∧
        ∀ k : Fin n, (if ω k.1 then (w k.castSucc + 1 : ℤ) else w k.castSucc - 1) = w k.succ := by
  ext ω
  simp only [Fin.forall_iff]
  constructor
  · intro h
    refine ⟨h 0 (Nat.zero_lt_succ n), fun k hk ↦ ?_⟩
    have h0 := h k (Nat.lt_succ_of_lt hk)
    have h1 := h (k + 1) (Nat.succ_lt_succ hk)
    rw [walkPosition_succ, h0] at h1
    cases hω : ω k <;> simp [hω] at h1 ⊢ <;> omega
  · rintro ⟨h0, hstep⟩ k hk
    induction k with
    | zero => exact h0
    | succ k ih =>
      have hk' := ih (Nat.lt_of_succ_lt hk)
      have hs := hstep k (Nat.lt_of_succ_lt_succ hk)
      rw [walkPosition_succ, hk']
      cases hω : ω k <;> simp [hω] at hs ⊢ <;> omega

/-- Under `fairCoinMeasure`, `ω ↦ walkPosition ω i` has the law of the symmetric integer walk
starting at `i`. -/
theorem hasLaw_walkPosition_fairCoinMeasure (i : ℤ) :
    ProbabilityTheory.HasLaw (fun (ω : CantorSpace) (n : ℕ) ↦ walkPosition ω i n)
      (TauCeti.Probability.markovChainLaw (MeasureTheory.Measure.dirac i)
        (TauCeti.Probability.integerWalk ⟨1 / 2, by constructor <;> norm_num⟩))
      Computability.fairCoinMeasure := by
  let p : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  let κ := TauCeti.Probability.integerWalk p
  rw [TauCeti.Probability.hasLaw_markovChainLaw_iff_prefixLaw_singleton
    (MeasureTheory.Measure.dirac i) κ (fun n ↦ (measurable_walkPosition i n).aemeasurable)]
  intro n w
  have hpref :
      TauCeti.Probability.prefixLaw Computability.fairCoinMeasure
          (fun n ω ↦ walkPosition ω i n) (n + 1) {w} =
        Computability.fairCoinMeasure
          {ω : CantorSpace | ∀ k : Fin (n + 1), walkPosition ω i k = w k} := by
    rw [TauCeti.Probability.prefixLaw_singleton_eq_measure
      (fun k ↦ (measurable_walkPosition i k).aemeasurable)]
  rw [hpref]
  by_cases hw : w 0 = i ∧ ∀ k : Fin n, w k.succ = w k.castSucc + 1 ∨ w k.succ = w k.castSucc - 1
  · obtain ⟨hw0, hwstep⟩ := hw
    have hb : ∀ k : Fin n, ∃ b : Bool,
        w k.succ = w k.castSucc + if b then 1 else -1 := fun k ↦ by
      rcases hwstep k with h | h
      · exact ⟨true, by simp [h]⟩
      · exact ⟨false, by simp [h]; ring⟩
    choose b hb using hb
    have hev : {ω : CantorSpace | ∀ k : Fin (n + 1), walkPosition ω i k = w k} =
        Set.pi ((Finset.range n) : Set ℕ) (fun k ↦
          if hk : k < n then {b ⟨k, hk⟩} else Set.univ) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_range]
      constructor
      · intro h k hk
        let kf : Fin n := ⟨k, hk⟩
        have h0 : walkPosition ω i k = w kf.castSucc := h kf.castSucc
        have h1 : walkPosition ω i (k + 1) = w kf.succ := h kf.succ
        have hbs : w kf.succ = w kf.castSucc + if b kf then 1 else -1 := hb kf
        rw [walkPosition_succ, h0] at h1
        simp only [hk, ↓reduceDIte, Set.mem_singleton_iff]
        change ω k = b kf
        cases hω : ω k <;> cases hbk : b kf
        · rfl
        · exfalso; simp only [hω, hbk, Bool.false_eq_true, ↓reduceIte] at h1 hbs; omega
        · exfalso; simp only [hω, hbk, Bool.false_eq_true, ↓reduceIte] at h1 hbs; omega
        · rfl
      · intro h ⟨k, hk⟩
        induction k with
        | zero => simp [walkPosition_zero, hw0]
        | succ k ih =>
          have hlt : k < n := Nat.lt_of_succ_lt_succ hk
          have hk' := ih (Nat.lt_succ_of_lt hlt)
          have hωk : ω k = b ⟨k, hlt⟩ := by
            have h' := h k hlt
            simpa [hlt] using h'
          rw [walkPosition_succ, hk', hωk]
          exact (hb ⟨k, hlt⟩).symm
    rw [hev, Computability.fairCoinMeasure_def, MeasureTheory.Measure.infinitePi_pi]
    · have hprodL :
          (∏ k ∈ Finset.range n, Computability.fairCoinBitMeasure
            (if hk : k < n then {b ⟨k, hk⟩} else Set.univ)) = (2 : ℝ≥0∞)⁻¹ ^ n := by
        have hcongr :
            (∏ k ∈ Finset.range n, Computability.fairCoinBitMeasure
              (if hk : k < n then {b ⟨k, hk⟩} else Set.univ)) =
              ∏ _k ∈ Finset.range n, (2 : ℝ≥0∞)⁻¹ := by
          refine Finset.prod_congr rfl fun k hk ↦ ?_
          rw [Finset.mem_range] at hk
          simp [hk]
        rw [hcongr, Finset.prod_const, Finset.card_range]
      have hdirac : (MeasureTheory.Measure.dirac i) {w 0} = 1 := by simp [hw0]
      have hprodR : (∏ k : Fin n, κ (w k.castSucc) {w k.succ}) = (2 : ℝ≥0∞)⁻¹ ^ n := by
        have hterm : ∀ k : Fin n, κ (w k.castSucc) {w k.succ} = (2 : ℝ≥0∞)⁻¹ := by
          intro k
          rcases hwstep k with hk | hk
          · rw [hk, TauCeti.Probability.integerWalk_apply_add_one]
            simp [p, ENNReal.ofReal_inv_of_pos]
          · rw [hk, TauCeti.Probability.integerWalk_apply_sub_one]
            change ENNReal.ofReal (1 - (1 / 2 : ℝ)) = 2⁻¹
            rw [show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos zero_lt_two]
            simp
        simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hprodL, hdirac, hprodR, one_mul]
    · exact fun _ _ ↦ MeasurableSet.of_discrete
  · have hempty : {ω : CantorSpace | ∀ k : Fin (n + 1), walkPosition ω i k = w k} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h
      apply hw
      refine ⟨(h 0).symm.trans (walkPosition_zero ω i), fun k ↦ ?_⟩
      have h0 : walkPosition ω i (k.castSucc : ℕ) = w k.castSucc := h k.castSucc
      have h1 : walkPosition ω i ((k.castSucc : ℕ) + 1) = w k.succ := h k.succ
      rw [walkPosition_succ, h0] at h1
      cases hω : ω (k.castSucc : ℕ)
      · right; simp only [hω, Bool.false_eq_true, ↓reduceIte] at h1; omega
      · left; simp only [hω, ↓reduceIte] at h1; omega
    rw [hempty, MeasureTheory.measure_empty]
    push Not at hw
    by_cases hw0 : w 0 = i
    · obtain ⟨k, hk⟩ := hw hw0
      have hzero : κ (w k.castSucc) {w k.succ} = 0 := by
        rw [TauCeti.Probability.integerWalk_apply,
          ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_notMem _
            (measurableSet_singleton _)]
        · rw [Set.mem_singleton_iff]; exact hk.1.symm
        · rw [Set.mem_singleton_iff]; exact hk.2.symm
      rw [Finset.prod_eq_zero (Finset.mem_univ k) hzero, mul_zero]
    · have hdirac : (MeasureTheory.Measure.dirac i) {w 0} = 0 := by simp [Ne.symm hw0]
      rw [hdirac, zero_mul]

/-- Theorem 2 (``, `monkey.tex`, lines 55–57):
$\mu_{\mathscr{C}}(\bigcap_x \bigcup_{y \ge x} U_{11}^{(y)}) = 1$. -/
theorem fairCoinMeasure_limsup_walkHitEvent_one_one :
    Computability.fairCoinMeasure (⋂ x : ℕ, ⋃ y : ℕ, ⋃ (_ : x ≤ y), walkHitEvent 1 1 y) = 1 := by
  let p : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  have hrec := TauCeti.Probability.integerWalk_ae_infinite_setOf_eq p rfl 1
  have hlaw := hasLaw_walkPosition_fairCoinMeasure 1
  have hae : ∀ᵐ ω ∂Computability.fairCoinMeasure, {n : ℕ | walkPosition ω 1 n = 1}.Infinite := by
    rw [← hlaw.map_eq] at hrec
    exact MeasureTheory.ae_of_ae_map hlaw.aemeasurable hrec
  have hmeas : MeasurableSet (⋂ x : ℕ, ⋃ y : ℕ, ⋃ (_ : x ≤ y), walkHitEvent 1 1 y) :=
    MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦
      measurableSet_walkHitEvent 1 1 _
  rw [← MeasureTheory.prob_compl_eq_zero_iff hmeas]
  have hsub : {ω : CantorSpace | {n : ℕ | walkPosition ω 1 n = 1}.Infinite} ⊆
      ⋂ x : ℕ, ⋃ y : ℕ, ⋃ (_ : x ≤ y), walkHitEvent 1 1 y := by
    intro ω hinf
    simp only [Set.mem_iInter, Set.mem_iUnion, exists_prop]
    intro x
    obtain ⟨y, hy, hxy⟩ := Set.Infinite.exists_gt hinf x
    exact ⟨y, le_of_lt hxy, hy⟩
  exact MeasureTheory.measure_mono_null (Set.compl_subset_compl.mpr hsub)
    (MeasureTheory.ae_iff.mp hae)

/-- Pure arithmetic formula `subsetCardHalfFormula y z` ($H(y, z)$ in `monkey.tex`, lines 62–66):
expresses that $y$ is even and $z$ encodes via Gödel's $\beta$-function an injective sequence of
length $y / 2$ inside $\{0, \dots, y - 1\}$. -/
def subsetCardHalfFormula (y z : Term) : Formula :=
  let v := max (maxTermVar y) (maxTermVar z) + 1
  let h := Term.var v
  let i := Term.var (v + 1)
  let j := Term.var (v + 2)
  let a := Term.var (v + 3)
  let b := Term.var (v + 4)
  Formula.exists v
    (Formula.and
      (Formula.eq y (Term.mul (numeral 2) h))
      (Formula.forall (v + 1)
        (Formula.imp (Formula.ltTerm i h (v + 5))
          (Formula.exists (v + 3)
            (Formula.and (betaFormula z i a)
              (Formula.and (Formula.ltTerm a y (v + 5))
                (Formula.forall (v + 2)
                  (Formula.imp (Formula.ltTerm j h (v + 5))
                    (Formula.forall (v + 4)
                      (Formula.imp (betaFormula z j b)
                        (Formula.imp (Formula.eq a b) (Formula.eq i j))))))))))))

/-- Pure arithmetic formula `subsetMemFormula y z u` ($K(y, z, u)$ in `monkey.tex`, line 67):
`H(y, z) ∧ ∃ i. i < y / 2 ∧ β(z, i) = u`. -/
def subsetMemFormula (y z u : Term) : Formula :=
  let v := max (maxTermVar y) (max (maxTermVar z) (maxTermVar u)) + 1
  let h := Term.var v
  let i := Term.var (v + 1)
  Formula.and
    (subsetCardHalfFormula y z)
    (Formula.exists v
      (Formula.and
        (Formula.eq y (Term.mul (numeral 2) h))
        (Formula.exists (v + 1)
          (Formula.and
            (Formula.ltTerm i h (v + 2))
            (betaFormula z i u)))))

/-- `subsetCardHalfFormula y z` is a pure first-order arithmetic formula. -/
@[simp] lemma isArithmeticFormula_subsetCardHalfFormula (y z : Term) :
    IsArithmeticFormula (subsetCardHalfFormula y z) := by
  simp [subsetCardHalfFormula]

/-- `subsetMemFormula y z u` is a pure first-order arithmetic formula. -/
@[simp] lemma isArithmeticFormula_subsetMemFormula (y z u : Term) :
    IsArithmeticFormula (subsetMemFormula y z u) := by
  simp [subsetMemFormula]

/-- Semantic characterization of `subsetCardHalfFormula y z` ($H(y, z)$). -/
theorem evalFormula_subsetCardHalfFormula (ξ : Env) (y z : Term) :
    evalFormula ξ (subsetCardHalfFormula y z) =
      if evalTerm ξ y % 2 = 0 ∧
          (∀ i < evalTerm ξ y / 2, Nat.beta (evalTerm ξ z) i < evalTerm ξ y) ∧
          (∀ i < evalTerm ξ y / 2, ∀ j < evalTerm ξ y / 2,
            Nat.beta (evalTerm ξ z) i = Nat.beta (evalTerm ξ z) j → i = j) then
        Set.univ else ∅ := by
  refine evalFormula_eq_ite_of_isArithmetic (by simp) ξ ?_
  dsimp only [subsetCardHalfFormula]
  generalize hv : max (maxTermVar y) (maxTermVar z) + 1 = v
  have hfy : ∀ k, v + k ∉ freeVarsTerm y := fun k hy ↦ by
    have := lt_succ_maxTermVar y hy; omega
  have hfz : ∀ k, v + k ∉ freeVarsTerm z := fun k hz ↦ by
    have := lt_succ_maxTermVar z hz; omega
  rw [evalFormula_exists_eq_univ_iff (by simp)]
  have hh_iff : ∀ h : ℕ,
      evalFormula (envUpdate ξ v h)
        (.and (.eq y (.mul (numeral 2) (.var v)))
          (.forall (v + 1)
            (.imp (.ltTerm (.var (v + 1)) (.var v) (v + 5))
              (.exists (v + 3)
                (.and (betaFormula z (.var (v + 1)) (.var (v + 3)))
                  (.and (.ltTerm (.var (v + 3)) y (v + 5))
                    (.forall (v + 2)
                      (.imp (.ltTerm (.var (v + 2)) (.var v) (v + 5))
                        (.forall (v + 4)
                          (.imp (betaFormula z (.var (v + 2)) (.var (v + 4)))
                            (.imp (.eq (.var (v + 3)) (.var (v + 4)))
                              (.eq (.var (v + 1)) (.var (v + 2)))))))))))))) = Set.univ ↔
      evalTerm ξ y = 2 * h ∧
        (∀ i < h, Nat.beta (evalTerm ξ z) i < evalTerm ξ y) ∧
        (∀ i < h, ∀ j < h, Nat.beta (evalTerm ξ z) i = Nat.beta (evalTerm ξ z) j → i = j) := by
    intro h
    rw [evalFormula_and_eq_univ_iff, evalFormula_eq_eq_univ_iff, evalFormula_forall_eq_univ_iff]
    have hy0 : evalTerm (envUpdate ξ v h) y = evalTerm ξ y := evalTerm_congr_env fun x hx ↦ by
      have := lt_succ_maxTermVar y hx; exact envUpdate_of_ne _ _ (by omega)
    have heq_left : evalTerm (envUpdate ξ v h) (.mul (numeral 2) (.var v)) = 2 * h := by simp
    rw [hy0, heq_left]
    refine and_congr_right fun _ ↦ ?_
    have hi_iff : ∀ i : ℕ,
        evalFormula (envUpdate (envUpdate ξ v h) (v + 1) i)
          (.imp (.ltTerm (.var (v + 1)) (.var v) (v + 5))
            (.exists (v + 3)
              (.and (betaFormula z (.var (v + 1)) (.var (v + 3)))
                (.and (.ltTerm (.var (v + 3)) y (v + 5))
                  (.forall (v + 2)
                    (.imp (.ltTerm (.var (v + 2)) (.var v) (v + 5))
                      (.forall (v + 4)
                        (.imp (betaFormula z (.var (v + 2)) (.var (v + 4)))
                          (.imp (.eq (.var (v + 3)) (.var (v + 4)))
                            (.eq (.var (v + 1)) (.var (v + 2)))))))))))) = Set.univ ↔
        (i < h → Nat.beta (evalTerm ξ z) i < evalTerm ξ y ∧
          ∀ j < h, Nat.beta (evalTerm ξ z) i = Nat.beta (evalTerm ξ z) j → i = j) := by
      intro i
      rw [evalFormula_imp_eq_univ_iff (by simp) (by simp),
        evalFormula_ltTerm_eq_univ_iff _ (by simp) (by simp)]
      have hi_lt : evalTerm (envUpdate (envUpdate ξ v h) (v + 1) i) (.var (v + 1)) = i ∧
          evalTerm (envUpdate (envUpdate ξ v h) (v + 1) i) (.var v) = h := by
        refine ⟨by simp, ?_⟩
        rw [evalTerm_var, envUpdate_of_ne _ _ (by omega), envUpdate_same]
      rw [hi_lt.1, hi_lt.2, evalFormula_exists_eq_univ_iff (by simp)]
      refine imp_congr_right fun _ ↦ ?_
      have ha_iff : ∀ a : ℕ,
          evalFormula (envUpdate (envUpdate (envUpdate ξ v h) (v + 1) i) (v + 3) a)
            (.and (betaFormula z (.var (v + 1)) (.var (v + 3)))
              (.and (.ltTerm (.var (v + 3)) y (v + 5))
                (.forall (v + 2)
                  (.imp (.ltTerm (.var (v + 2)) (.var v) (v + 5))
                    (.forall (v + 4)
                      (.imp (betaFormula z (.var (v + 2)) (.var (v + 4)))
                        (.imp (.eq (.var (v + 3)) (.var (v + 4)))
                          (.eq (.var (v + 1)) (.var (v + 2)))))))))) = Set.univ ↔
          Nat.beta (evalTerm ξ z) i = a ∧ a < evalTerm ξ y ∧
            ∀ j < h, Nat.beta (evalTerm ξ z) j = a → i = j := by
        intro a
        let ξa := envUpdate (envUpdate (envUpdate ξ v h) (v + 1) i) (v + 3) a
        have hza : evalTerm ξa z = evalTerm ξ z := evalTerm_congr_env fun x hx ↦ by
          have := lt_succ_maxTermVar z hx
          dsimp only [ξa]
          rw [envUpdate_of_ne _ _ (by omega), envUpdate_of_ne _ _ (by omega),
            envUpdate_of_ne _ _ (by omega)]
        have hya : evalTerm ξa y = evalTerm ξ y := evalTerm_congr_env fun x hx ↦ by
          have := lt_succ_maxTermVar y hx
          dsimp only [ξa]
          rw [envUpdate_of_ne _ _ (by omega), envUpdate_of_ne _ _ (by omega),
            envUpdate_of_ne _ _ (by omega)]
        have hia : ξa (v + 1) = i := by
          dsimp only [ξa]; rw [envUpdate_of_ne _ _ (by omega), envUpdate_same]
        have haa : ξa (v + 3) = a := envUpdate_same _ _ _
        have hba : evalFormula ξa (betaFormula z (.var (v + 1)) (.var (v + 3))) = Set.univ ↔
            Nat.beta (evalTerm ξ z) i = a := by
          rw [evalFormula_betaFormula, hza, evalTerm_var, evalTerm_var, hia, haa]
          split_ifs with hb <;> simp [hb, Set.empty_ne_univ]
        have hlta : evalFormula ξa (.ltTerm (.var (v + 3)) y (v + 5)) = Set.univ ↔
            a < evalTerm ξ y := by
          rw [evalFormula_ltTerm_eq_univ_iff _ (by simp) (hfy 5), evalTerm_var, haa, hya]
        have hj_iff : evalFormula ξa
            (.forall (v + 2)
              (.imp (.ltTerm (.var (v + 2)) (.var v) (v + 5))
                (.forall (v + 4)
                  (.imp (betaFormula z (.var (v + 2)) (.var (v + 4)))
                    (.imp (.eq (.var (v + 3)) (.var (v + 4)))
                      (.eq (.var (v + 1)) (.var (v + 2)))))))) = Set.univ ↔
            ∀ j < h, Nat.beta (evalTerm ξ z) j = a → i = j := by
          rw [evalFormula_forall_eq_univ_iff]
          refine forall_congr' fun j ↦ ?_
          rw [evalFormula_imp_eq_univ_iff (by simp) (by simp),
            evalFormula_ltTerm_eq_univ_iff _ (by simp) (by simp)]
          have hjv : evalTerm (envUpdate ξa (v + 2) j) (.var (v + 2)) = j ∧
              evalTerm (envUpdate ξa (v + 2) j) (.var v) = h := by
            refine ⟨by simp, ?_⟩
            dsimp only [ξa]
            rw [evalTerm_var, envUpdate_of_ne _ _ (by omega), envUpdate_of_ne _ _ (by omega),
              envUpdate_of_ne _ _ (by omega), envUpdate_same]
          rw [hjv.1, hjv.2, evalFormula_forall_eq_univ_iff]
          refine imp_congr_right fun _ ↦ ?_
          have hb_iff : ∀ b : ℕ,
              evalFormula (envUpdate (envUpdate ξa (v + 2) j) (v + 4) b)
                (.imp (betaFormula z (.var (v + 2)) (.var (v + 4)))
                  (.imp (.eq (.var (v + 3)) (.var (v + 4)))
                    (.eq (.var (v + 1)) (.var (v + 2))))) = Set.univ ↔
              (Nat.beta (evalTerm ξ z) j = b → a = b → i = j) := by
            intro b
            let ξb := envUpdate (envUpdate ξa (v + 2) j) (v + 4) b
            rw [evalFormula_imp_eq_univ_iff (by simp) (by simp),
              evalFormula_imp_eq_univ_iff (by simp) (by simp),
              evalFormula_eq_eq_univ_iff, evalFormula_eq_eq_univ_iff]
            have hzb : evalTerm ξb z = evalTerm ξ z := evalTerm_congr_env fun x hx ↦ by
              have := lt_succ_maxTermVar z hx
              dsimp only [ξb, ξa]
              rw [envUpdate_of_ne _ _ (by omega), envUpdate_of_ne _ _ (by omega),
                envUpdate_of_ne _ _ (by omega), envUpdate_of_ne _ _ (by omega),
                envUpdate_of_ne _ _ (by omega)]
            have hjb : ξb (v + 2) = j := by
              dsimp only [ξb]; rw [envUpdate_of_ne _ _ (by omega), envUpdate_same]
            have hbb : ξb (v + 4) = b := envUpdate_same _ _ _
            have hab : ξb (v + 3) = a := by
              dsimp only [ξb, ξa]
              rw [envUpdate_of_ne _ _ (by omega), envUpdate_of_ne _ _ (by omega), envUpdate_same]
            have hib : ξb (v + 1) = i := by
              dsimp only [ξb, ξa]
              rw [envUpdate_of_ne _ _ (by omega), envUpdate_of_ne _ _ (by omega),
                envUpdate_of_ne _ _ (by omega), envUpdate_same]
            have hbetab : evalFormula ξb (betaFormula z (.var (v + 2)) (.var (v + 4))) = Set.univ ↔
                Nat.beta (evalTerm ξ z) j = b := by
              rw [evalFormula_betaFormula, hzb, evalTerm_var, evalTerm_var, hjb, hbb]
              split_ifs with hb' <;> simp [hb', Set.empty_ne_univ]
            dsimp only [ξb] at hbetab hab hbb hib hjb
            rw [hbetab]
            simp only [evalTerm_var, hab, hbb, hib, hjb]
          simp_rw [hb_iff]
          exact ⟨fun hall hja ↦ hall _ rfl hja.symm, fun hinj b hjb hab ↦ hinj (hjb.trans hab.symm)⟩
        dsimp only [ξa] at hba hlta hj_iff
        rw [evalFormula_and_eq_univ_iff, evalFormula_and_eq_univ_iff, hba, hlta, hj_iff]
      simp_rw [ha_iff]
      refine ⟨fun ⟨a, hba, hlt, hinj⟩ ↦
        ⟨hba ▸ hlt, fun j hj hjeq ↦ hinj j hj (hjeq.symm.trans hba)⟩,
        fun ⟨hlt, hinj⟩ ↦ ⟨_, rfl, hlt, fun j hj hjeq ↦ hinj j hj hjeq.symm⟩⟩
    simp_rw [hi_iff]
    exact ⟨fun hall ↦ ⟨fun i hi ↦ (hall i hi).1, fun i hi j hj heq ↦ (hall i hi).2 j hj heq⟩,
      fun ⟨h1, h2⟩ i hi ↦ ⟨h1 i hi, fun j hj heq ↦ h2 i hi j hj heq⟩⟩
  simp_rw [hh_iff]
  refine ⟨fun ⟨h, hyh, h1, h2⟩ ↦ ?_, fun ⟨heven, h1, h2⟩ ↦ ⟨evalTerm ξ y / 2, by omega, h1, h2⟩⟩
  have hdiv : evalTerm ξ y / 2 = h := by omega
  exact ⟨by omega, hdiv ▸ h1, hdiv ▸ h2⟩

/-- Semantic characterization of `subsetMemFormula y z u` ($K(y, z, u)$). -/
theorem evalFormula_subsetMemFormula (ξ : Env) (y z u : Term) :
    evalFormula ξ (subsetMemFormula y z u) =
      if (evalTerm ξ y % 2 = 0 ∧
          (∀ i < evalTerm ξ y / 2, Nat.beta (evalTerm ξ z) i < evalTerm ξ y) ∧
          (∀ i < evalTerm ξ y / 2, ∀ j < evalTerm ξ y / 2,
            Nat.beta (evalTerm ξ z) i = Nat.beta (evalTerm ξ z) j → i = j)) ∧
          (∃ i < evalTerm ξ y / 2, Nat.beta (evalTerm ξ z) i = evalTerm ξ u) then
        Set.univ else ∅ := by
  refine evalFormula_eq_ite_of_isArithmetic (by simp) ξ ?_
  dsimp only [subsetMemFormula]
  generalize hv : max (maxTermVar y) (max (maxTermVar z) (maxTermVar u)) + 1 = v
  rw [evalFormula_and_eq_univ_iff]
  have hcard : evalFormula ξ (subsetCardHalfFormula y z) = Set.univ ↔
      evalTerm ξ y % 2 = 0 ∧
        (∀ i < evalTerm ξ y / 2, Nat.beta (evalTerm ξ z) i < evalTerm ξ y) ∧
        (∀ i < evalTerm ξ y / 2, ∀ j < evalTerm ξ y / 2,
          Nat.beta (evalTerm ξ z) i = Nat.beta (evalTerm ξ z) j → i = j) := by
    rw [evalFormula_subsetCardHalfFormula]
    split_ifs with hc
    · exact ⟨fun _ ↦ hc, fun _ ↦ rfl⟩
    · exact ⟨fun h ↦ False.elim (Set.empty_ne_univ h), fun h ↦ False.elim (hc h)⟩
  rw [hcard]
  refine and_congr_right fun hcard_val ↦ ?_
  rw [evalFormula_exists_eq_univ_iff (by simp)]
  have hh_iff : ∀ h : ℕ,
      evalFormula (envUpdate ξ v h)
        (.and (.eq y (.mul (numeral 2) (.var v)))
          (.exists (v + 1)
            (.and (.ltTerm (.var (v + 1)) (.var v) (v + 2))
              (betaFormula z (.var (v + 1)) u)))) = Set.univ ↔
      evalTerm ξ y = 2 * h ∧ ∃ i < h, Nat.beta (evalTerm ξ z) i = evalTerm ξ u := by
    intro h
    rw [evalFormula_and_eq_univ_iff, evalFormula_eq_eq_univ_iff,
      evalFormula_exists_eq_univ_iff (by simp)]
    have hy0 : evalTerm (envUpdate ξ v h) y = evalTerm ξ y := evalTerm_congr_env fun x hx ↦ by
      have := lt_succ_maxTermVar y hx; exact envUpdate_of_ne _ _ (by omega)
    have hrhs : evalTerm (envUpdate ξ v h) (.mul (numeral 2) (.var v)) = 2 * h := by simp
    rw [hy0, hrhs]
    refine and_congr_right fun _ ↦ exists_congr fun i ↦ ?_
    rw [evalFormula_and_eq_univ_iff,
      evalFormula_ltTerm_eq_univ_iff _ (by simp) (by simp)]
    let ξi := envUpdate (envUpdate ξ v h) (v + 1) i
    have hi_val : ξi (v + 1) = i := envUpdate_same _ _ _
    have hh_val : ξi v = h := by
      dsimp only [ξi]; rw [envUpdate_of_ne _ _ (by omega), envUpdate_same]
    have hzi : evalTerm ξi z = evalTerm ξ z := evalTerm_congr_env fun x hx ↦ by
      have := lt_succ_maxTermVar z hx
      dsimp only [ξi]; rw [envUpdate_of_ne _ _ (by omega), envUpdate_of_ne _ _ (by omega)]
    have hui : evalTerm ξi u = evalTerm ξ u := evalTerm_congr_env fun x hx ↦ by
      have := lt_succ_maxTermVar u hx
      dsimp only [ξi]; rw [envUpdate_of_ne _ _ (by omega), envUpdate_of_ne _ _ (by omega)]
    have hbi : evalFormula ξi (betaFormula z (.var (v + 1)) u) = Set.univ ↔
        Nat.beta (evalTerm ξ z) i = evalTerm ξ u := by
      rw [evalFormula_betaFormula, hzi, evalTerm_var, hi_val, hui]
      split_ifs with hb <;> simp [hb, Set.empty_ne_univ]
    dsimp only [ξi] at hi_val hh_val hbi
    rw [evalTerm_var, evalTerm_var, hi_val, hh_val, hbi]
  simp_rw [hh_iff]
  refine ⟨fun ⟨h, hyh, i, hi, hbi⟩ ↦ ⟨i, by omega, hbi⟩,
    fun ⟨i, hi, hbi⟩ ↦ ⟨evalTerm ξ y / 2, by omega, i, hi, hbi⟩⟩

private lemma length_filter_range_eq_countTrueSteps (ω : CantorSpace) (n : ℕ) :
    ((List.range n).filter (fun u ↦ ω u)).length = countTrueSteps ω n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih, countTrueSteps_succ]
    cases h : ω n <;> simp [h]

/-- `MQPA` formula `rwFormula` ($F_{\mathtt{RW}}$ in `monkey.tex`, line 72):
`C^{1/1} ∀ x. ∃ y. ∃ z. y ≥ x ∧ H(y, z) ∧ ∀ v. (v < y → (K(y, z, v) ↔ FLIP(v)))`. -/
def rwFormula : Formula :=
  .box (numeral 1) (numeral 1)
    (.forall 0 (.exists 1 (.exists 2
      (.and (Formula.leTerm (.var 0) (.var 1) 4)
        (.and (subsetCardHalfFormula (.var 1) (.var 2))
          (.forall 3
            (.imp (Formula.ltTerm (.var 3) (.var 1) 4)
              (.iff (subsetMemFormula (.var 1) (.var 2) (.var 3))
                (.flip (.var 3))))))))))

/-- Theorem (`monkey.tex`, lines 71–85): the Random Walk Theorem formula `rwFormula`
($F_{\mathtt{RW}}$) is valid in `MQPA`. -/
theorem valid_rwFormula : Valid rwFormula := by
  rw [valid_def]
  intro ξ
  rw [rwFormula, evalFormula_box_eq_univ_iff_ennreal]
  refine ⟨by simp, ?_⟩
  have hsub :
      (⋂ x : ℕ, ⋃ y : ℕ, ⋃ (_ : x ≤ y), walkHitEvent 1 1 y) ⊆
        evalFormula ξ
          (.forall 0 (.exists 1 (.exists 2
            (.and (Formula.leTerm (.var 0) (.var 1) 4)
              (.and (subsetCardHalfFormula (.var 1) (.var 2))
                (.forall 3
                  (.imp (Formula.ltTerm (.var 3) (.var 1) 4)
                    (.iff (subsetMemFormula (.var 1) (.var 2) (.var 3))
                      (.flip (.var 3)))))))))) := by
    intro ω hω
    simp only [Set.mem_iInter, Set.mem_iUnion, exists_prop] at hω
    simp only [evalFormula_forall, evalFormula_exists, Set.mem_iInter, Set.mem_iUnion]
    intro vx
    obtain ⟨vy, hxy, hhit⟩ := hω vx
    have ⟨heven, hcard⟩ := (walkPosition_eq_self_iff ω 1 vy).mp hhit
    let l : List ℕ := (List.range vy).filter (fun u ↦ ω u)
    have hl_len : l.length = vy / 2 := (length_filter_range_eq_countTrueSteps ω vy).trans hcard
    have hl_nodup : l.Nodup := List.Nodup.filter _ List.nodup_range
    let vz : ℕ := Nat.unbeta l
    have hbeta_lt : ∀ i < vy / 2, Nat.beta vz i < vy := by
      intro i hi
      have hi' : i < l.length := hl_len ▸ hi
      have hcoe : Nat.beta vz i = l[i] := Nat.beta_unbeta_coe l ⟨i, hi'⟩
      have hmem : l[i] ∈ l := List.getElem_mem hi'
      rw [hcoe]
      exact List.mem_range.mp (List.mem_filter.mp hmem).1
    have hbeta_inj : ∀ i < vy / 2, ∀ j < vy / 2, Nat.beta vz i = Nat.beta vz j → i = j := by
      intro i hi j hj heq
      have hi' : i < l.length := hl_len ▸ hi
      have hj' : j < l.length := hl_len ▸ hj
      rw [Nat.beta_unbeta_coe l ⟨i, hi'⟩, Nat.beta_unbeta_coe l ⟨j, hj'⟩] at heq
      exact (List.Nodup.getElem_inj_iff hl_nodup).mp heq
    refine ⟨vy, vz, ?_⟩
    let ξ₂ := envUpdate (envUpdate (envUpdate ξ 0 vx) 1 vy) 2 vz
    have hvx : evalTerm ξ₂ (.var 0) = vx := by
      dsimp only [ξ₂]
      rw [evalTerm_var, envUpdate_of_ne _ _ (by omega), envUpdate_of_ne _ _ (by omega),
        envUpdate_same]
    have hvy : evalTerm ξ₂ (.var 1) = vy := by
      dsimp only [ξ₂]; rw [evalTerm_var, envUpdate_of_ne _ _ (by omega), envUpdate_same]
    have hvz : evalTerm ξ₂ (.var 2) = vz := by simp [ξ₂]
    have hle_univ : evalFormula ξ₂ (Formula.leTerm (.var 0) (.var 1) 4) = Set.univ := by
      rw [evalFormula_leTerm_eq_univ_iff _ (by simp) (by simp), hvx, hvy]
      exact hxy
    have hcard_cond : vy % 2 = 0 ∧ (∀ i < vy / 2, Nat.beta vz i < vy) ∧
        (∀ i < vy / 2, ∀ j < vy / 2, Nat.beta vz i = Nat.beta vz j → i = j) :=
      ⟨heven, hbeta_lt, hbeta_inj⟩
    have hH_univ : evalFormula ξ₂ (subsetCardHalfFormula (.var 1) (.var 2)) = Set.univ := by
      rw [evalFormula_subsetCardHalfFormula, hvy, hvz,
        ite_eq_left_iff.mpr fun h ↦ False.elim (h hcard_cond)]
    dsimp only [ξ₂] at hle_univ hH_univ
    rw [evalFormula_and, evalFormula_and, hle_univ, hH_univ, Set.univ_inter, Set.univ_inter,
      evalFormula_forall]
    simp only [Set.mem_iInter]
    intro vu
    let ξ₃ := envUpdate ξ₂ 3 vu
    have hvy3 : evalTerm ξ₃ (.var 1) = vy := by
      dsimp only [ξ₃, ξ₂]
      rw [evalTerm_var, envUpdate_of_ne _ _ (by omega), envUpdate_of_ne _ _ (by omega),
        envUpdate_same]
    have hvz3 : evalTerm ξ₃ (.var 2) = vz := by
      dsimp only [ξ₃, ξ₂]; rw [evalTerm_var, envUpdate_of_ne _ _ (by omega), envUpdate_same]
    have hvu3 : evalTerm ξ₃ (.var 3) = vu := by simp [ξ₃]
    rw [evalFormula_imp]
    by_cases hvu_lt : vu < vy
    · right
      rw [Formula.iff_def, evalFormula_and, evalFormula_imp, evalFormula_imp,
        evalFormula_subsetMemFormula, evalFormula_flip, hvy3, hvz3, hvu3]
      have hmem_iff : (∃ i < vy / 2, Nat.beta vz i = vu) ↔ ω vu = true := by
        refine ⟨fun ⟨i, hi, hbi⟩ ↦ ?_, fun hωu ↦ ?_⟩
        · have hi' : i < l.length := hl_len ▸ hi
          rw [Nat.beta_unbeta_coe l ⟨i, hi'⟩] at hbi
          have hmem : vu ∈ l := hbi ▸ List.getElem_mem hi'
          exact (List.mem_filter.mp hmem).2
        · have hmem : vu ∈ l := List.mem_filter.mpr ⟨List.mem_range.mpr hvu_lt, hωu⟩
          obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem
          exact ⟨i, hl_len ▸ hi, (Nat.beta_unbeta_coe l ⟨i, hi⟩).trans hget⟩
      by_cases hωu : ω vu = true
      · have hex : ∃ i < vy / 2, Nat.beta vz i = vu := hmem_iff.mpr hωu
        rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨hcard_cond, hex⟩)]
        simp [mem_flipSet_iff, hωu]
      · have hnex : ¬ ((vy % 2 = 0 ∧ (∀ i < vy / 2, Nat.beta vz i < vy) ∧
            ∀ i < vy / 2, ∀ j < vy / 2, Nat.beta vz i = Nat.beta vz j → i = j) ∧
            ∃ i < vy / 2, Nat.beta vz i = vu) := fun ⟨_, hex⟩ ↦ hωu (hmem_iff.mp hex)
        rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hnex h)]
        simp [mem_flipSet_iff, hωu]
    · left
      have hlt_empty : evalFormula ξ₃ (Formula.ltTerm (.var 3) (.var 1) 4) = ∅ := by
        have harith : IsArithmeticFormula (Formula.ltTerm (.var 3) (.var 1) 4) := by simp
        rcases evalFormula_eq_univ_or_empty_of_isArithmetic harith ξ₃ with hu | he
        · exfalso
          rw [evalFormula_ltTerm_eq_univ_iff _ (by simp) (by simp), hvu3, hvy3] at hu
          exact hvu_lt hu
        · exact he
      dsimp only [ξ₃, ξ₂] at hlt_empty
      simp [hlt_empty]
  have hmeas_ge : (1 : ℝ≥0∞) ≤ Computability.fairCoinMeasure
      (evalFormula ξ
        (.forall 0 (.exists 1 (.exists 2
          (.and (Formula.leTerm (.var 0) (.var 1) 4)
            (.and (subsetCardHalfFormula (.var 1) (.var 2))
              (.forall 3
                (.imp (Formula.ltTerm (.var 3) (.var 1) 4)
                  (.iff (subsetMemFormula (.var 1) (.var 2) (.var 3))
                    (.flip (.var 3))))))))))) := by
    rw [← fairCoinMeasure_limsup_walkHitEvent_one_one]
    exact MeasureTheory.measure_mono hsub
  simpa [evalTerm_numeral] using hmeas_ge

end RandomWalkTheorem

end Papers.arxiv_2104_12124
