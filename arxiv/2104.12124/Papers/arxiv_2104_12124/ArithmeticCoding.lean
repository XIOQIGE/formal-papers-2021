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
public import Mathlib.Logic.Godel.GodelBetaFunction

/-!
# Arithmetic Coding, Gödel's $\beta$-Function, and Example 2 in `MQPA`

This module formalizes the pure first-order arithmetic coding infrastructure and Section 2's
Example 2 (`Semantics.tex`, lines 216–222) of Antonelli, Dal Lago, and Pistone,
*On Measure Quantifiers in First-Order Arithmetic (Long Version)* (`arXiv:2104.12124v1`):

- **Bounded $\Delta_0$ combinators**: `delta0ExistsLe`, `delta0ForallLt`, `delta0Le`, `delta0Lt`,
  and `pairFormula`, all simultaneously belonging to `IsDelta0Formula` and `IsArithmeticFormula`.
- **Gödel's $\beta$-function and exponentiation in `MQPA`**: `betaFormula` (a $\Delta_0$ pure
  arithmetic formula expressing `Nat.beta c i = r`) and `pow2Formula` (expressing `z = 2 ^ x`).
- **Section 2, Example 2 and Footnote 2 (`Semantics.tex`, lines 216–222)**:
  - `example2FootnoteFormula` and `not_valid_example2_footnote` (Footnote 2 with free `z`).
  - `example2LiteralFormula` and `not_valid_example2_literal` (inclusive bound `y ≤ x` fails at
    `x = 0` since `1 / 2 < 1 / 2^0`).
  - `example2Formula` and `valid_example2` (sharp repair using `y < x` constraining the first `x`
    random bits, valid in `MQPA`).

## Main declarations

- `Papers.arxiv_2104_12124.betaFormula`, `Papers.arxiv_2104_12124.evalFormula_betaFormula`,
  `Papers.arxiv_2104_12124.isDelta0Formula_betaFormula`: $\Delta_0$ Gödel $\beta$-function
  formula and its semantic characterization.
- `Papers.arxiv_2104_12124.pow2Formula`, `Papers.arxiv_2104_12124.evalFormula_pow2Formula`:
  arithmetic formula expressing `z = 2 ^ x`.
- `Papers.arxiv_2104_12124.example2FootnoteFormula`,
  `Papers.arxiv_2104_12124.not_valid_example2_footnote`,
  `Papers.arxiv_2104_12124.example2LiteralFormula`,
  `Papers.arxiv_2104_12124.not_valid_example2_literal`,
  `Papers.arxiv_2104_12124.example2Formula`,
  `Papers.arxiv_2104_12124.valid_example2`: Example 2 counterexamples and sharp valid repair.

## Source correspondence

Corresponds to `Semantics.tex` (lines 216–222) and the arithmetic
representation prerequisites used in `monkey.tex` and `Arit.tex` (`arXiv:2104.12124v1`).

## Formalization notes

In `Semantics.tex`, Example 2 (lines 216–222), the formula
$\forall x.\,\mathbf{C}^{1/2^x}\forall_{y \le x}.\,\mathsf{FLIP}(y)$ constrains the $x + 1$ bits
$0, \dots, x$, whose fair-coin measure is $1 / 2^{x + 1} < 1 / 2^x$ (`not_valid_example2_literal`),
and Footnote 2 leaves $z$ unquantified (`not_valid_example2_footnote`). Replacing $y \le x$ by
$y < x$ and binding $z$ via $\forall z.\, \mathrm{EXP}(z, x) \to \dots$ yields the valid formula
`example2Formula` (`valid_example2`). Documented in `Papers/arxiv_2104_12124/README.md`
(`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2104_12124

section Delta0Combinators

/-- Upper bound on free variables occurring in `t : Term`. -/
def maxTermVar (t : Term) : ℕ :=
  (freeVarsTerm t).sup id

/-- Every free variable of `t` is strictly less than `maxTermVar t + 1`. -/
lemma lt_succ_maxTermVar (t : Term) {x : ℕ} (hx : x ∈ freeVarsTerm t) :
    x < maxTermVar t + 1 :=
  Nat.lt_succ_of_le (Finset.le_sup (f := id) hx)

/-- Any variable strictly greater than `maxTermVar t` does not occur free in `t`. -/
lemma not_mem_freeVarsTerm_of_maxTermVar_lt (t : Term) {x : ℕ} (hx : maxTermVar t < x) :
    x ∉ freeVarsTerm t := fun hmem ↦ by
  have hlt := lt_succ_maxTermVar t hmem
  omega

/-- Semantic evaluation of `Formula.leTerm t s w` when `w` is fresh for `t` and `s`. -/
lemma evalFormula_leTerm_eq_univ_iff (ξ : Env) {t s : Term} {w : ℕ}
    (ht : w ∉ freeVarsTerm t) (hs : w ∉ freeVarsTerm s) :
    evalFormula ξ (Formula.leTerm t s w) = Set.univ ↔ evalTerm ξ t ≤ evalTerm ξ s := by
  have harith : IsArithmeticFormula (.eq (.add t (.var w)) s) := by simp
  rw [Formula.leTerm_def, evalFormula_exists_eq_univ_iff harith]
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun hle ↦ ⟨evalTerm ξ s - evalTerm ξ t, ?_⟩⟩
  · have ht_eq : evalTerm (envUpdate ξ w i) t = evalTerm ξ t :=
      evalTerm_congr_env fun z hz ↦ by simp [show z ≠ w by rintro rfl; exact ht hz]
    have hs_eq : evalTerm (envUpdate ξ w i) s = evalTerm ξ s :=
      evalTerm_congr_env fun z hz ↦ by simp [show z ≠ w by rintro rfl; exact hs hz]
    rw [evalFormula_eq_eq_univ_iff, evalTerm_add, evalTerm_var, ht_eq, hs_eq, envUpdate_same] at hi
    omega
  · have ht_eq : evalTerm (envUpdate ξ w (evalTerm ξ s - evalTerm ξ t)) t = evalTerm ξ t :=
      evalTerm_congr_env fun z hz ↦ by simp [show z ≠ w by rintro rfl; exact ht hz]
    have hs_eq : evalTerm (envUpdate ξ w (evalTerm ξ s - evalTerm ξ t)) s = evalTerm ξ s :=
      evalTerm_congr_env fun z hz ↦ by simp [show z ≠ w by rintro rfl; exact hs hz]
    rw [evalFormula_eq_eq_univ_iff, evalTerm_add, evalTerm_var, ht_eq, hs_eq, envUpdate_same]
    omega

/-- Semantic evaluation of `Formula.ltTerm t s w` when `w` is fresh for `t` and `s`. -/
lemma evalFormula_ltTerm_eq_univ_iff (ξ : Env) {t s : Term} {w : ℕ}
    (ht : w ∉ freeVarsTerm t) (hs : w ∉ freeVarsTerm s) :
    evalFormula ξ (Formula.ltTerm t s w) = Set.univ ↔ evalTerm ξ t < evalTerm ξ s := by
  have harith : IsArithmeticFormula (.eq (.add t (.succ (.var w))) s) := by simp
  rw [Formula.ltTerm_def, evalFormula_exists_eq_univ_iff harith]
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun hlt ↦ ⟨evalTerm ξ s - evalTerm ξ t - 1, ?_⟩⟩
  · have ht_eq : evalTerm (envUpdate ξ w i) t = evalTerm ξ t :=
      evalTerm_congr_env fun z hz ↦ by simp [show z ≠ w by rintro rfl; exact ht hz]
    have hs_eq : evalTerm (envUpdate ξ w i) s = evalTerm ξ s :=
      evalTerm_congr_env fun z hz ↦ by simp [show z ≠ w by rintro rfl; exact hs hz]
    rw [evalFormula_eq_eq_univ_iff, evalTerm_add, evalTerm_succ, evalTerm_var, ht_eq, hs_eq,
      envUpdate_same] at hi
    omega
  · have ht_eq : evalTerm (envUpdate ξ w (evalTerm ξ s - evalTerm ξ t - 1)) t = evalTerm ξ t :=
      evalTerm_congr_env fun z hz ↦ by simp [show z ≠ w by rintro rfl; exact ht hz]
    have hs_eq : evalTerm (envUpdate ξ w (evalTerm ξ s - evalTerm ξ t - 1)) s = evalTerm ξ s :=
      evalTerm_congr_env fun z hz ↦ by simp [show z ≠ w by rintro rfl; exact hs hz]
    rw [evalFormula_eq_eq_univ_iff, evalTerm_add, evalTerm_succ, evalTerm_var, ht_eq, hs_eq,
      envUpdate_same]
    omega

/-- Bounded existential quantification `∃ x ≤ t, F` in canonical `IsDelta0Formula` syntax. -/
def delta0ExistsLe (x w : ℕ) (t : Term) (F : Formula) : Formula :=
  .exists x (.and (.exists w (.eq (.add (.var x) (.var w)) t)) F)

lemma delta0ExistsLe_def (x w : ℕ) (t : Term) (F : Formula) :
    delta0ExistsLe x w t F =
      .exists x (.and (.exists w (.eq (.add (.var x) (.var w)) t)) F) := by rfl

lemma isDelta0Formula_delta0ExistsLe {x w : ℕ} (t : Term) {F : Formula}
    (hxw : x ≠ w) (hxt : x ∉ freeVarsTerm t) (hwt : w ∉ freeVarsTerm t) (hF : IsDelta0Formula F) :
    IsDelta0Formula (delta0ExistsLe x w t F) :=
  .existsLe x w t hxw hxt hwt hF

@[simp] lemma isArithmeticFormula_delta0ExistsLe (x w : ℕ) (t : Term) (F : Formula) :
    IsArithmeticFormula (delta0ExistsLe x w t F) ↔ IsArithmeticFormula F := by
  simp [delta0ExistsLe]

lemma freeVars_delta0ExistsLe_subset (x w : ℕ) (t : Term) (F : Formula) :
    freeVars (delta0ExistsLe x w t F) ⊆ (freeVarsTerm t ∪ freeVars F).erase x := by
  intro v hv
  simp only [delta0ExistsLe, freeVars_exists, freeVars_and, freeVars_eq, freeVarsTerm_add,
    freeVarsTerm_var, Finset.mem_erase, Finset.mem_union, Finset.mem_singleton] at hv ⊢
  tauto

lemma evalFormula_delta0ExistsLe_eq_univ_iff {ξ : Env} {x w : ℕ} {t : Term} {F : Formula}
    (hF : IsArithmeticFormula F) (hxw : x ≠ w) (hxt : x ∉ freeVarsTerm t)
    (hwt : w ∉ freeVarsTerm t) :
    evalFormula ξ (delta0ExistsLe x w t F) = Set.univ ↔
      ∃ vx ≤ evalTerm ξ t, evalFormula (envUpdate ξ x vx) F = Set.univ := by
  have ha : IsArithmeticFormula (.and (.exists w (.eq (.add (.var x) (.var w)) t)) F) := by
    simp [hF]
  rw [delta0ExistsLe, evalFormula_exists_eq_univ_iff ha]
  refine exists_congr fun vx ↦ ?_
  rw [evalFormula_and_eq_univ_iff, evalFormula_exists_eq_univ_iff (by simp)]
  have hle : (∃ vw : ℕ, evalFormula (envUpdate (envUpdate ξ x vx) w vw)
      (.eq (.add (.var x) (.var w)) t) = Set.univ) ↔ vx ≤ evalTerm ξ t := by
    refine ⟨fun ⟨vw, hvw⟩ ↦ ?_, fun hle ↦ ⟨evalTerm ξ t - vx, ?_⟩⟩
    · have ht_eq : evalTerm (envUpdate (envUpdate ξ x vx) w vw) t = evalTerm ξ t :=
        evalTerm_congr_env fun z hz ↦ by
          simp [show z ≠ w by rintro rfl; exact hwt hz, show z ≠ x by rintro rfl; exact hxt hz]
      rw [evalFormula_eq_eq_univ_iff, evalTerm_add, evalTerm_var, evalTerm_var, ht_eq,
        envUpdate_same, envUpdate_of_ne _ _ hxw, envUpdate_same] at hvw
      omega
    · have ht_eq :
          evalTerm (envUpdate (envUpdate ξ x vx) w (evalTerm ξ t - vx)) t = evalTerm ξ t :=
        evalTerm_congr_env fun z hz ↦ by
          simp [show z ≠ w by rintro rfl; exact hwt hz, show z ≠ x by rintro rfl; exact hxt hz]
      rw [evalFormula_eq_eq_univ_iff, evalTerm_add, evalTerm_var, evalTerm_var, ht_eq,
        envUpdate_same, envUpdate_of_ne _ _ hxw, envUpdate_same]
      omega
  rw [hle]

/-- Bounded universal quantification `∀ x < t, F` in canonical `IsDelta0Formula` syntax. -/
def delta0ForallLt (x w : ℕ) (t : Term) (F : Formula) : Formula :=
  .forall x (.or (.neg (.exists w (.eq (.add (.var x) (.succ (.var w))) t))) F)

lemma delta0ForallLt_def (x w : ℕ) (t : Term) (F : Formula) :
    delta0ForallLt x w t F =
      .forall x (.or (.neg (.exists w (.eq (.add (.var x) (.succ (.var w))) t))) F) := by rfl

lemma isDelta0Formula_delta0ForallLt {x w : ℕ} (t : Term) {F : Formula}
    (hxw : x ≠ w) (hxt : x ∉ freeVarsTerm t) (hwt : w ∉ freeVarsTerm t) (hF : IsDelta0Formula F) :
    IsDelta0Formula (delta0ForallLt x w t F) :=
  .forallLt x w t hxw hxt hwt hF

@[simp] lemma isArithmeticFormula_delta0ForallLt (x w : ℕ) (t : Term) (F : Formula) :
    IsArithmeticFormula (delta0ForallLt x w t F) ↔ IsArithmeticFormula F := by
  simp [delta0ForallLt]

lemma freeVars_delta0ForallLt_subset (x w : ℕ) (t : Term) (F : Formula) :
    freeVars (delta0ForallLt x w t F) ⊆ (freeVarsTerm t ∪ freeVars F).erase x := by
  intro v hv
  simp only [delta0ForallLt, freeVars_forall, freeVars_or, freeVars_neg, freeVars_exists,
    freeVars_eq, freeVarsTerm_add, freeVarsTerm_succ, freeVarsTerm_var, Finset.mem_erase,
    Finset.mem_union, Finset.mem_singleton] at hv ⊢
  tauto

lemma evalFormula_delta0ForallLt_eq_univ_iff {ξ : Env} {x w : ℕ} {t : Term} {F : Formula}
    (hF : IsArithmeticFormula F) (hxw : x ≠ w) (hxt : x ∉ freeVarsTerm t)
    (hwt : w ∉ freeVarsTerm t) :
    evalFormula ξ (delta0ForallLt x w t F) = Set.univ ↔
      ∀ vx < evalTerm ξ t, evalFormula (envUpdate ξ x vx) F = Set.univ := by
  rw [delta0ForallLt, evalFormula_forall_eq_univ_iff]
  refine forall_congr' fun vx ↦ ?_
  have haL : IsArithmeticFormula (.neg (.exists w (.eq (.add (.var x) (.succ (.var w))) t))) := by
    simp
  rw [evalFormula_or_eq_univ_iff haL hF, evalFormula_neg_eq_univ_iff (by simp),
    evalFormula_exists_eq_univ_iff (by simp)]
  have hlt : (∃ vw : ℕ, evalFormula (envUpdate (envUpdate ξ x vx) w vw)
      (.eq (.add (.var x) (.succ (.var w))) t) = Set.univ) ↔ vx < evalTerm ξ t := by
    refine ⟨fun ⟨vw, hvw⟩ ↦ ?_, fun hlt ↦ ⟨evalTerm ξ t - vx - 1, ?_⟩⟩
    · have ht_eq : evalTerm (envUpdate (envUpdate ξ x vx) w vw) t = evalTerm ξ t :=
        evalTerm_congr_env fun z hz ↦ by
          simp [show z ≠ w by rintro rfl; exact hwt hz, show z ≠ x by rintro rfl; exact hxt hz]
      rw [evalFormula_eq_eq_univ_iff, evalTerm_add, evalTerm_succ, evalTerm_var, evalTerm_var,
        ht_eq, envUpdate_same, envUpdate_of_ne _ _ hxw, envUpdate_same] at hvw
      omega
    · have ht_eq :
          evalTerm (envUpdate (envUpdate ξ x vx) w (evalTerm ξ t - vx - 1)) t = evalTerm ξ t :=
        evalTerm_congr_env fun z hz ↦ by
          simp [show z ≠ w by rintro rfl; exact hwt hz, show z ≠ x by rintro rfl; exact hxt hz]
      rw [evalFormula_eq_eq_univ_iff, evalTerm_add, evalTerm_succ, evalTerm_var, evalTerm_var,
        ht_eq, envUpdate_same, envUpdate_of_ne _ _ hxw, envUpdate_same]
      omega
  rw [hlt]
  tauto

/-- Bounded $\Delta_0$ inequality `t ≤ s` (`∃ w₁ ≤ s, t + w₁ = s`). -/
def delta0Le (t s : Term) (w1 w2 : ℕ) : Formula :=
  delta0ExistsLe w1 w2 s (.eq (.add t (.var w1)) s)

lemma isDelta0Formula_delta0Le (t s : Term) {w1 w2 : ℕ} (hw : w1 ≠ w2)
    (hw1 : w1 ∉ freeVarsTerm s) (hw2 : w2 ∉ freeVarsTerm s) :
    IsDelta0Formula (delta0Le t s w1 w2) :=
  isDelta0Formula_delta0ExistsLe s hw hw1 hw2 (.eq _ _)

@[simp] lemma isArithmeticFormula_delta0Le (t s : Term) (w1 w2 : ℕ) :
    IsArithmeticFormula (delta0Le t s w1 w2) := by
  simp [delta0Le]

lemma freeVars_delta0Le_subset (t s : Term) (w1 w2 : ℕ) :
    freeVars (delta0Le t s w1 w2) ⊆ freeVarsTerm t ∪ freeVarsTerm s := by
  intro v hv
  have hv' := freeVars_delta0ExistsLe_subset _ _ _ _ hv
  simp only [freeVars_eq, freeVarsTerm_add, freeVarsTerm_var, Finset.mem_erase, Finset.mem_union,
    Finset.mem_singleton] at hv' ⊢
  tauto

lemma evalFormula_delta0Le_eq_univ_iff {ξ : Env} {t s : Term} {w1 w2 : ℕ}
    (hw : w1 ≠ w2) (h1t : w1 ∉ freeVarsTerm t) (h1s : w1 ∉ freeVarsTerm s)
    (h2s : w2 ∉ freeVarsTerm s) :
    evalFormula ξ (delta0Le t s w1 w2) = Set.univ ↔ evalTerm ξ t ≤ evalTerm ξ s := by
  rw [delta0Le, evalFormula_delta0ExistsLe_eq_univ_iff (by simp) hw h1s h2s]
  refine ⟨fun ⟨vw1, _, heq⟩ ↦ ?_, fun hle ↦ ⟨evalTerm ξ s - evalTerm ξ t, by omega, ?_⟩⟩
  · have ht_eq : evalTerm (envUpdate ξ w1 vw1) t = evalTerm ξ t :=
      evalTerm_congr_env fun z hz ↦ by simp [show z ≠ w1 by rintro rfl; exact h1t hz]
    have hs_eq : evalTerm (envUpdate ξ w1 vw1) s = evalTerm ξ s :=
      evalTerm_congr_env fun z hz ↦ by simp [show z ≠ w1 by rintro rfl; exact h1s hz]
    rw [evalFormula_eq_eq_univ_iff, evalTerm_add, evalTerm_var, ht_eq, hs_eq, envUpdate_same] at heq
    omega
  · have ht_eq : evalTerm (envUpdate ξ w1 (evalTerm ξ s - evalTerm ξ t)) t = evalTerm ξ t :=
      evalTerm_congr_env fun z hz ↦ by simp [show z ≠ w1 by rintro rfl; exact h1t hz]
    have hs_eq : evalTerm (envUpdate ξ w1 (evalTerm ξ s - evalTerm ξ t)) s = evalTerm ξ s :=
      evalTerm_congr_env fun z hz ↦ by simp [show z ≠ w1 by rintro rfl; exact h1s hz]
    rw [evalFormula_eq_eq_univ_iff, evalTerm_add, evalTerm_var, ht_eq, hs_eq, envUpdate_same]
    omega

/-- Bounded $\Delta_0$ strict inequality `t < s` (`∃ w₁ ≤ s, t + S(w₁) = s`). -/
def delta0Lt (t s : Term) (w1 w2 : ℕ) : Formula :=
  delta0ExistsLe w1 w2 s (.eq (.add t (.succ (.var w1))) s)

lemma isDelta0Formula_delta0Lt (t s : Term) {w1 w2 : ℕ} (hw : w1 ≠ w2)
    (hw1 : w1 ∉ freeVarsTerm s) (hw2 : w2 ∉ freeVarsTerm s) :
    IsDelta0Formula (delta0Lt t s w1 w2) :=
  isDelta0Formula_delta0ExistsLe s hw hw1 hw2 (.eq _ _)

@[simp] lemma isArithmeticFormula_delta0Lt (t s : Term) (w1 w2 : ℕ) :
    IsArithmeticFormula (delta0Lt t s w1 w2) := by
  simp [delta0Lt]

lemma freeVars_delta0Lt_subset (t s : Term) (w1 w2 : ℕ) :
    freeVars (delta0Lt t s w1 w2) ⊆ freeVarsTerm t ∪ freeVarsTerm s := by
  intro v hv
  have hv' := freeVars_delta0ExistsLe_subset _ _ _ _ hv
  simp only [freeVars_eq, freeVarsTerm_add, freeVarsTerm_succ, freeVarsTerm_var, Finset.mem_erase,
    Finset.mem_union, Finset.mem_singleton] at hv' ⊢
  tauto

lemma evalFormula_delta0Lt_eq_univ_iff {ξ : Env} {t s : Term} {w1 w2 : ℕ}
    (hw : w1 ≠ w2) (h1t : w1 ∉ freeVarsTerm t) (h1s : w1 ∉ freeVarsTerm s)
    (h2s : w2 ∉ freeVarsTerm s) :
    evalFormula ξ (delta0Lt t s w1 w2) = Set.univ ↔ evalTerm ξ t < evalTerm ξ s := by
  rw [delta0Lt, evalFormula_delta0ExistsLe_eq_univ_iff (by simp) hw h1s h2s]
  refine ⟨fun ⟨vw1, _, heq⟩ ↦ ?_, fun hlt ↦ ⟨evalTerm ξ s - evalTerm ξ t - 1, by omega, ?_⟩⟩
  · have ht_eq : evalTerm (envUpdate ξ w1 vw1) t = evalTerm ξ t :=
      evalTerm_congr_env fun z hz ↦ by simp [show z ≠ w1 by rintro rfl; exact h1t hz]
    have hs_eq : evalTerm (envUpdate ξ w1 vw1) s = evalTerm ξ s :=
      evalTerm_congr_env fun z hz ↦ by simp [show z ≠ w1 by rintro rfl; exact h1s hz]
    rw [evalFormula_eq_eq_univ_iff, evalTerm_add, evalTerm_succ, evalTerm_var, ht_eq, hs_eq,
      envUpdate_same] at heq
    omega
  · have ht_eq : evalTerm (envUpdate ξ w1 (evalTerm ξ s - evalTerm ξ t - 1)) t = evalTerm ξ t :=
      evalTerm_congr_env fun z hz ↦ by simp [show z ≠ w1 by rintro rfl; exact h1t hz]
    have hs_eq : evalTerm (envUpdate ξ w1 (evalTerm ξ s - evalTerm ξ t - 1)) s = evalTerm ξ s :=
      evalTerm_congr_env fun z hz ↦ by simp [show z ≠ w1 by rintro rfl; exact h1s hz]
    rw [evalFormula_eq_eq_univ_iff, evalTerm_add, evalTerm_succ, evalTerm_var, ht_eq, hs_eq,
      envUpdate_same]
    omega

/-- Bounded $\Delta_0$ arithmetic formula expressing `Nat.pair u d = c`. -/
def pairFormula (u d c : Term) : Formula :=
  let v := max (maxTermVar u) (max (maxTermVar d) (maxTermVar c)) + 1
  .or (.and (delta0Lt u d v (v + 1)) (.eq c (.add (.mul d d) u)))
      (.and (delta0Le d u v (v + 1)) (.eq c (.add (.add (.mul u u) u) d)))

lemma isDelta0Formula_pairFormula (u d c : Term) : IsDelta0Formula (pairFormula u d c) := by
  dsimp only [pairFormula]
  have h1d : max (maxTermVar u) (max (maxTermVar d) (maxTermVar c)) + 1 ∉ freeVarsTerm d :=
    not_mem_freeVarsTerm_of_maxTermVar_lt d (by omega)
  have h2d : max (maxTermVar u) (max (maxTermVar d) (maxTermVar c)) + 1 + 1 ∉ freeVarsTerm d :=
    not_mem_freeVarsTerm_of_maxTermVar_lt d (by omega)
  have h1u : max (maxTermVar u) (max (maxTermVar d) (maxTermVar c)) + 1 ∉ freeVarsTerm u :=
    not_mem_freeVarsTerm_of_maxTermVar_lt u (by omega)
  have h2u : max (maxTermVar u) (max (maxTermVar d) (maxTermVar c)) + 1 + 1 ∉ freeVarsTerm u :=
    not_mem_freeVarsTerm_of_maxTermVar_lt u (by omega)
  exact .or (.and (isDelta0Formula_delta0Lt _ _ (by omega) h1d h2d) (.eq _ _))
    (.and (isDelta0Formula_delta0Le _ _ (by omega) h1u h2u) (.eq _ _))

@[simp] lemma isArithmeticFormula_pairFormula (u d c : Term) :
    IsArithmeticFormula (pairFormula u d c) := by
  simp [pairFormula]

lemma freeVars_pairFormula_subset (u d c : Term) :
    freeVars (pairFormula u d c) ⊆ freeVarsTerm u ∪ freeVarsTerm d ∪ freeVarsTerm c := by
  intro x hx
  dsimp only [pairFormula] at hx
  simp only [freeVars_or, freeVars_and, freeVars_eq, freeVarsTerm_add, freeVarsTerm_mul,
    Finset.mem_union] at hx ⊢
  rcases hx with (h1 | h2) | (h3 | h4)
  · have h' := freeVars_delta0Lt_subset _ _ _ _ h1
    simp only [Finset.mem_union] at h'; tauto
  · tauto
  · have h' := freeVars_delta0Le_subset _ _ _ _ h3
    simp only [Finset.mem_union] at h'; tauto
  · tauto

lemma evalFormula_pairFormula_eq_univ_iff (ξ : Env) (u d c : Term) :
    evalFormula ξ (pairFormula u d c) = Set.univ ↔
      Nat.pair (evalTerm ξ u) (evalTerm ξ d) = evalTerm ξ c := by
  dsimp only [pairFormula]
  generalize hv : max (maxTermVar u) (max (maxTermVar d) (maxTermVar c)) + 1 = v
  have h1u : v ∉ freeVarsTerm u := fun hx ↦ by have := lt_succ_maxTermVar u hx; omega
  have h2u : v + 1 ∉ freeVarsTerm u := fun hx ↦ by have := lt_succ_maxTermVar u hx; omega
  have h1d : v ∉ freeVarsTerm d := fun hx ↦ by have := lt_succ_maxTermVar d hx; omega
  have h2d : v + 1 ∉ freeVarsTerm d := fun hx ↦ by have := lt_succ_maxTermVar d hx; omega
  rw [evalFormula_or_eq_univ_iff (by simp) (by simp), evalFormula_and_eq_univ_iff,
    evalFormula_and_eq_univ_iff, evalFormula_delta0Lt_eq_univ_iff (by omega) h1u h1d h2d,
    evalFormula_delta0Le_eq_univ_iff (by omega) h1d h1u h2u, evalFormula_eq_eq_univ_iff,
    evalFormula_eq_eq_univ_iff]
  simp only [evalTerm_add, evalTerm_mul]
  rw [Nat.pair]
  by_cases hlt : evalTerm ξ u < evalTerm ξ d
  · simp [hlt, not_le.mpr hlt, eq_comm]
  · simp [hlt, le_of_not_gt hlt, eq_comm]

private lemma le_of_nat_pair_eq {u d c : ℕ} (h : Nat.pair u d = c) : u ≤ c ∧ d ≤ c := by
  rw [Nat.pair] at h
  split_ifs at h with hlt
  · exact ⟨by nlinarith, by nlinarith⟩
  · exact ⟨by nlinarith, by nlinarith⟩

end Delta0Combinators

section BetaAndPow2

/-- Bounded $\Delta_0$ pure arithmetic formula `betaFormula c i r` expressing
`Nat.beta c i = r`. -/
def betaFormula (c i r : Term) : Formula :=
  let v := max (maxTermVar c) (max (maxTermVar i) (maxTermVar r)) + 1
  let u := Term.var v
  let d := Term.var (v + 1)
  let q := Term.var (v + 2)
  let m := Term.add (Term.mul (Term.succ i) d) (Term.succ Term.zero)
  delta0ExistsLe v (v + 3) c
    (delta0ExistsLe (v + 1) (v + 4) c
      (.and (pairFormula u d c)
        (delta0ExistsLe (v + 2) (v + 5) c
          (.and (.eq u (.add (.mul m q) r))
            (delta0Lt r m (v + 6) (v + 7))))))

/-- `betaFormula c i r` is a $\Delta_0$ formula. -/
lemma isDelta0Formula_betaFormula (c i r : Term) : IsDelta0Formula (betaFormula c i r) := by
  dsimp only [betaFormula]
  set v := max (maxTermVar c) (max (maxTermVar i) (maxTermVar r)) + 1
  have hfc : ∀ k : ℕ, v + k ∉ freeVarsTerm c := fun k ↦
    not_mem_freeVarsTerm_of_maxTermVar_lt c (by omega)
  have hfi : ∀ k : ℕ, v + k ∉ freeVarsTerm i := fun k ↦
    not_mem_freeVarsTerm_of_maxTermVar_lt i (by omega)
  have hm : ∀ k ∈ ({6, 7} : Finset ℕ),
      v + k ∉ freeVarsTerm (.add (.mul (.succ i) (.var (v + 1))) (.succ .zero)) := by
    intro k hk
    simp only [freeVarsTerm_add, freeVarsTerm_mul, freeVarsTerm_succ, freeVarsTerm_var,
      freeVarsTerm_zero, Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty]
    rintro ((hi | h1) | h0)
    · exact hfi k hi
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega
    · exact h0
  exact isDelta0Formula_delta0ExistsLe _ (by omega) (by simpa using hfc 0) (hfc 3)
    (isDelta0Formula_delta0ExistsLe _ (by omega) (hfc 1) (hfc 4)
      (.and (isDelta0Formula_pairFormula _ _ _)
        (isDelta0Formula_delta0ExistsLe _ (by omega) (hfc 2) (hfc 5)
          (.and (.eq _ _) (isDelta0Formula_delta0Lt _ _ (by omega)
            (hm 6 (by simp)) (hm 7 (by simp)))))))

/-- `betaFormula c i r` is a pure first-order arithmetic formula. -/
@[simp] lemma isArithmeticFormula_betaFormula (c i r : Term) :
    IsArithmeticFormula (betaFormula c i r) := by
  simp [betaFormula]

/-- Free variables of `betaFormula c i r` are contained in those of `c`, `i`, and `r`. -/
lemma freeVars_betaFormula_subset (c i r : Term) :
    freeVars (betaFormula c i r) ⊆ freeVarsTerm c ∪ freeVarsTerm i ∪ freeVarsTerm r := by
  intro x hx
  dsimp only [betaFormula] at hx
  have h1 := freeVars_delta0ExistsLe_subset _ _ _ _ hx
  simp only [Finset.mem_erase, Finset.mem_union] at h1
  rcases h1 with ⟨hx0, hxc | h2⟩
  · simp [hxc]
  · have h3 := freeVars_delta0ExistsLe_subset _ _ _ _ h2
    simp only [freeVars_and, Finset.mem_erase, Finset.mem_union] at h3
    rcases h3 with ⟨hx1, hxc | hp | h4⟩
    · simp [hxc]
    · have hp' := freeVars_pairFormula_subset _ _ _ hp
      simp only [freeVarsTerm_var, Finset.mem_union, Finset.mem_singleton] at hp' ⊢
      tauto
    · have h5 := freeVars_delta0ExistsLe_subset _ _ _ _ h4
      simp only [freeVars_and, freeVars_eq, freeVarsTerm_add, freeVarsTerm_mul,
        freeVarsTerm_succ, freeVarsTerm_zero, freeVarsTerm_var, Finset.mem_erase,
        Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty] at h5
      rcases h5 with ⟨hx2, hxc | heq | hlt⟩
      · simp [hxc]
      · simp only [Finset.mem_union]; tauto
      · have hlt' := freeVars_delta0Lt_subset _ _ _ _ hlt
        simp only [freeVarsTerm_add, freeVarsTerm_mul, freeVarsTerm_succ, freeVarsTerm_zero,
          freeVarsTerm_var, Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty] at hlt' ⊢
        tauto

/-- Every decoded entry `Nat.beta c i` is at most `c`. -/
lemma nat_beta_le (c i : ℕ) : Nat.beta c i ≤ c := by
  have hmod : c.unpair.1 % ((i + 1) * c.unpair.2 + 1) ≤ c.unpair.1 := Nat.mod_le _ _
  have hu : c.unpair.1 ≤ c := (le_of_nat_pair_eq (Nat.pair_unpair c)).1
  simpa [Nat.beta] using le_trans hmod hu

/-- Semantic characterization of `betaFormula c i r`: it holds (evaluates to `Set.univ`) iff
`Nat.beta (evalTerm ξ c) (evalTerm ξ i) = evalTerm ξ r`, and evaluates to `∅` otherwise. -/
theorem evalFormula_betaFormula (ξ : Env) (c i r : Term) :
    evalFormula ξ (betaFormula c i r) =
      if Nat.beta (evalTerm ξ c) (evalTerm ξ i) = evalTerm ξ r then Set.univ else ∅ := by
  refine evalFormula_eq_ite_of_isArithmetic (isArithmeticFormula_betaFormula c i r) ξ ?_
  dsimp only [betaFormula]
  generalize hv : max (maxTermVar c) (max (maxTermVar i) (maxTermVar r)) + 1 = v
  have hfc : ∀ k : ℕ, v + k ∉ freeVarsTerm c := fun k hx ↦ by
    have := lt_succ_maxTermVar c hx; omega
  have hfi : ∀ k : ℕ, v + k ∉ freeVarsTerm i := fun k hx ↦ by
    have := lt_succ_maxTermVar i hx; omega
  have hfr : ∀ k : ℕ, v + k ∉ freeVarsTerm r := fun k hx ↦ by
    have := lt_succ_maxTermVar r hx; omega
  have hv_c : v ∉ freeVarsTerm c := by simpa using hfc 0
  rw [evalFormula_delta0ExistsLe_eq_univ_iff (by simp) (by omega) hv_c (hfc 3)]
  have hstep1 : ∀ u ≤ evalTerm ξ c,
      evalFormula (envUpdate ξ v u)
        (delta0ExistsLe (v + 1) (v + 4) c
          (.and (pairFormula (.var v) (.var (v + 1)) c)
            (delta0ExistsLe (v + 2) (v + 5) c
              (.and (.eq (.var v)
                (.add (.mul (.add (.mul (.succ i) (.var (v + 1))) (.succ .zero)) (.var (v + 2))) r))
                (delta0Lt r (.add (.mul (.succ i) (.var (v + 1))) (.succ .zero))
                  (v + 6) (v + 7)))))) = Set.univ ↔
      ∃ d ≤ evalTerm ξ c, Nat.pair u d = evalTerm ξ c ∧
        u % ((evalTerm ξ i + 1) * d + 1) = evalTerm ξ r := by
    intro u hu_le
    let ξ₁ := envUpdate ξ v u
    have hc1 : evalTerm ξ₁ c = evalTerm ξ c := evalTerm_congr_env fun z hz ↦ by
      have := lt_succ_maxTermVar c hz; simp [ξ₁, show z ≠ v by omega]
    rw [evalFormula_delta0ExistsLe_eq_univ_iff (by simp) (by omega) (hfc 1) (hfc 4), hc1]
    refine exists_congr fun d ↦ and_congr_right fun _ ↦ ?_
    let ξ₂ := envUpdate ξ₁ (v + 1) d
    have hc2 : evalTerm ξ₂ c = evalTerm ξ c := evalTerm_congr_env fun z hz ↦ by
      have := lt_succ_maxTermVar c hz
      simp [ξ₂, ξ₁, show z ≠ v + 1 by omega, show z ≠ v by omega]
    have hi2 : evalTerm ξ₂ i = evalTerm ξ i := evalTerm_congr_env fun z hz ↦ by
      have := lt_succ_maxTermVar i hz
      simp [ξ₂, ξ₁, show z ≠ v + 1 by omega, show z ≠ v by omega]
    have hr2 : evalTerm ξ₂ r = evalTerm ξ r := evalTerm_congr_env fun z hz ↦ by
      have := lt_succ_maxTermVar r hz
      simp [ξ₂, ξ₁, show z ≠ v + 1 by omega, show z ≠ v by omega]
    have hu2 : ξ₂ v = u := by
      dsimp only [ξ₂, ξ₁]
      rw [envUpdate_of_ne _ _ (by omega), envUpdate_same]
    have hd2 : ξ₂ (v + 1) = d := envUpdate_same _ _ _
    rw [evalFormula_and_eq_univ_iff, evalFormula_pairFormula_eq_univ_iff]
    dsimp only [ξ₂, ξ₁] at hu2 hd2 hc2
    simp only [evalTerm_var, hu2, hd2, hc2]
    refine and_congr_right fun _ ↦ ?_
    rw [evalFormula_delta0ExistsLe_eq_univ_iff (by simp) (by omega) (hfc 2) (hfc 5), hc2]
    have hq_iff : ∀ q : ℕ,
        evalFormula (envUpdate ξ₂ (v + 2) q)
          (.and (.eq (.var v)
            (.add (.mul (.add (.mul (.succ i) (.var (v + 1))) (.succ .zero)) (.var (v + 2))) r))
            (delta0Lt r (.add (.mul (.succ i) (.var (v + 1))) (.succ .zero))
              (v + 6) (v + 7))) = Set.univ ↔
        u = ((evalTerm ξ i + 1) * d + 1) * q + evalTerm ξ r ∧
          evalTerm ξ r < (evalTerm ξ i + 1) * d + 1 := by
      intro q
      let ξ₃ := envUpdate ξ₂ (v + 2) q
      have hm6 : v + 6 ∉ freeVarsTerm (.add (.mul (.succ i) (.var (v + 1))) (.succ .zero)) := by
        simp only [freeVarsTerm_add, freeVarsTerm_mul, freeVarsTerm_succ, freeVarsTerm_var,
          freeVarsTerm_zero, Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty]
        rintro ((hi | h1) | h0)
        · exact hfi 6 hi
        · omega
        · exact h0
      have hm7 : v + 7 ∉ freeVarsTerm (.add (.mul (.succ i) (.var (v + 1))) (.succ .zero)) := by
        simp only [freeVarsTerm_add, freeVarsTerm_mul, freeVarsTerm_succ, freeVarsTerm_var,
          freeVarsTerm_zero, Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty]
        rintro ((hi | h1) | h0)
        · exact hfi 7 hi
        · omega
        · exact h0
      rw [evalFormula_and_eq_univ_iff, evalFormula_eq_eq_univ_iff,
        evalFormula_delta0Lt_eq_univ_iff (by omega) (hfr 6) hm6 hm7]
      have hu3 : ξ₃ v = u := by
        dsimp only [ξ₃]; rw [envUpdate_of_ne _ _ (by omega)]; exact hu2
      have hd3 : ξ₃ (v + 1) = d := by
        dsimp only [ξ₃]; rw [envUpdate_of_ne _ _ (by omega)]; exact hd2
      have hq3 : ξ₃ (v + 2) = q := envUpdate_same _ _ _
      have hi3 : evalTerm ξ₃ i = evalTerm ξ i := by
        rw [← hi2]; exact evalTerm_congr_env fun z hz ↦ by
          have := lt_succ_maxTermVar i hz; exact envUpdate_of_ne _ _ (by omega)
      have hr3 : evalTerm ξ₃ r = evalTerm ξ r := by
        rw [← hr2]; exact evalTerm_congr_env fun z hz ↦ by
          have := lt_succ_maxTermVar r hz; exact envUpdate_of_ne _ _ (by omega)
      dsimp only [ξ₃, ξ₂, ξ₁] at hu3 hd3 hq3 hi3 hr3 ⊢
      simp only [evalTerm_var, evalTerm_add, evalTerm_mul, evalTerm_succ, evalTerm_zero, zero_add,
        hu3, hd3, hq3, hi3, hr3]
    dsimp only [ξ₂, ξ₁] at hq_iff
    simp_rw [hq_iff]
    refine ⟨fun ⟨q, _, hq, hlt⟩ ↦ ?_, fun hmod ↦ ?_⟩
    · rw [hq, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    · let m := (evalTerm ξ i + 1) * d + 1
      have hdiv : u = m * (u / m) + evalTerm ξ r :=
        (Nat.div_add_mod u m).symm.trans (by rw [hmod])
      have hq_le : u / m ≤ evalTerm ξ c := by
        have h1 : 1 * (u / m) ≤ m * (u / m) := Nat.mul_le_mul_right _ (Nat.succ_pos _)
        nlinarith
      exact ⟨u / m, hq_le, hdiv, hmod ▸ Nat.mod_lt u (Nat.succ_pos _)⟩
  refine ⟨fun ⟨u, hu, hrest⟩ ↦ ?_, fun hbeta ↦ ?_⟩
  · obtain ⟨d, _, hpair, hmod⟩ := (hstep1 u hu).mp hrest
    have hunp : (evalTerm ξ c).unpair = (u, d) := hpair ▸ Nat.unpair_pair u d
    simpa [Nat.beta, hunp] using hmod
  · obtain ⟨hu, hd⟩ := le_of_nat_pair_eq (Nat.pair_unpair (evalTerm ξ c))
    exact ⟨(evalTerm ξ c).unpair.1, hu, (hstep1 _ hu).mpr
      ⟨(evalTerm ξ c).unpair.2, hd, Nat.pair_unpair _, by simpa [Nat.beta] using hbeta⟩⟩

/-- Pure first-order arithmetic formula `pow2Formula x z` expressing `z = 2 ^ x`. -/
def pow2Formula (x z : Term) : Formula :=
  let v := max (maxTermVar x) (maxTermVar z) + 1
  let c := Term.var v
  let j := Term.var (v + 1)
  let bj := Term.var (v + 2)
  Formula.exists v
    (Formula.and
      (betaFormula c (numeral 0) (numeral 1))
      (Formula.and
        (Formula.forall (v + 1)
          (Formula.imp
            (Formula.ltTerm j x (v + 3))
            (Formula.forall (v + 2)
              (Formula.imp (betaFormula c j bj)
                (betaFormula c (Term.succ j) (Term.mul (numeral 2) bj))))))
        (betaFormula c x z)))

/-- `pow2Formula x z` is a pure first-order arithmetic formula. -/
@[simp] lemma isArithmeticFormula_pow2Formula (x z : Term) :
    IsArithmeticFormula (pow2Formula x z) := by
  simp [pow2Formula]

/-- Free variables of `pow2Formula x z` are contained in those of `x` and `z`. -/
lemma freeVars_pow2Formula_subset (x z : Term) :
    freeVars (pow2Formula x z) ⊆ freeVarsTerm x ∪ freeVarsTerm z := by
  intro y hy
  dsimp only [pow2Formula] at hy
  generalize hv : max (maxTermVar x) (maxTermVar z) + 1 = v at hy
  simp only [freeVars_exists, freeVars_and, freeVars_forall, freeVars_imp, freeVars_ltTerm,
    freeVarsTerm_var, Finset.mem_erase, Finset.mem_union, Finset.mem_singleton] at hy
  rcases hy with ⟨hy1, h1 | ⟨hy2, ⟨_, hlt⟩ | ⟨hy3, h4 | h5⟩⟩ | h3⟩
  · have hb := freeVars_betaFormula_subset _ _ _ h1
    simp only [freeVarsTerm_var, freeVarsTerm_numeral, Finset.mem_union, Finset.mem_singleton,
      Finset.notMem_empty, or_false] at hb
    tauto
  · simp only [Finset.mem_union]; tauto
  · have hb := freeVars_betaFormula_subset _ _ _ h4
    simp only [freeVarsTerm_var, Finset.mem_union, Finset.mem_singleton] at hb
    tauto
  · have hb := freeVars_betaFormula_subset _ _ _ h5
    simp only [freeVarsTerm_var, freeVarsTerm_succ, freeVarsTerm_mul, freeVarsTerm_numeral,
      Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty, false_or] at hb
    tauto
  · have hb := freeVars_betaFormula_subset _ _ _ h3
    simp only [freeVarsTerm_var, Finset.mem_union, Finset.mem_singleton] at hb ⊢
    tauto

/-- Semantic characterization of `pow2Formula x z`: it holds (evaluates to `Set.univ`) iff
`evalTerm ξ z = 2 ^ evalTerm ξ x`, and evaluates to `∅` otherwise. -/
theorem evalFormula_pow2Formula (ξ : Env) (x z : Term) :
    evalFormula ξ (pow2Formula x z) =
      if evalTerm ξ z = 2 ^ evalTerm ξ x then Set.univ else ∅ := by
  refine evalFormula_eq_ite_of_isArithmetic (isArithmeticFormula_pow2Formula x z) ξ ?_
  dsimp only [pow2Formula]
  generalize hv : max (maxTermVar x) (maxTermVar z) + 1 = v
  have haLt : IsArithmeticFormula (Formula.ltTerm (Term.var (v + 1)) x (v + 3)) := by simp
  have haB1 : IsArithmeticFormula
      (betaFormula (Term.var v) (Term.var (v + 1)) (Term.var (v + 2))) := by simp
  have haB2 : IsArithmeticFormula (betaFormula (Term.var v) (Term.succ (Term.var (v + 1)))
      (Term.mul (numeral 2) (Term.var (v + 2)))) := by simp
  have haImp2 : IsArithmeticFormula (.forall (v + 2) (Formula.imp
      (betaFormula (Term.var v) (Term.var (v + 1)) (Term.var (v + 2)))
      (betaFormula (Term.var v) (Term.succ (Term.var (v + 1)))
        (Term.mul (numeral 2) (Term.var (v + 2)))))) := by simp
  have haBody : IsArithmeticFormula (Formula.and (betaFormula (Term.var v) (numeral 0) (numeral 1))
      (Formula.and (.forall (v + 1) (Formula.imp (Formula.ltTerm (Term.var (v + 1)) x (v + 3))
        (.forall (v + 2) (Formula.imp
          (betaFormula (Term.var v) (Term.var (v + 1)) (Term.var (v + 2)))
          (betaFormula (Term.var v) (Term.succ (Term.var (v + 1)))
            (Term.mul (numeral 2) (Term.var (v + 2))))))))
        (betaFormula (Term.var v) x z))) := by simp
  rw [evalFormula_exists_eq_univ_iff haBody]
  simp only [evalFormula_and_eq_univ_iff, evalFormula_forall_eq_univ_iff,
    evalFormula_imp_eq_univ_iff haLt haImp2, evalFormula_imp_eq_univ_iff haB1 haB2]
  have hinner : ∀ c : ℕ,
      (evalFormula (envUpdate ξ v c) (betaFormula (Term.var v) (numeral 0) (numeral 1)) = Set.univ ∧
        (∀ j : ℕ,
          evalFormula (envUpdate (envUpdate ξ v c) (v + 1) j)
            (Formula.ltTerm (Term.var (v + 1)) x (v + 3)) = Set.univ →
          ∀ bj : ℕ,
            evalFormula (envUpdate (envUpdate (envUpdate ξ v c) (v + 1) j) (v + 2) bj)
              (betaFormula (Term.var v) (Term.var (v + 1)) (Term.var (v + 2))) = Set.univ →
            evalFormula (envUpdate (envUpdate (envUpdate ξ v c) (v + 1) j) (v + 2) bj)
              (betaFormula (Term.var v) (Term.succ (Term.var (v + 1)))
                (Term.mul (numeral 2) (Term.var (v + 2)))) = Set.univ) ∧
        evalFormula (envUpdate ξ v c) (betaFormula (Term.var v) x z) = Set.univ) ↔
      Nat.beta c 0 = 1 ∧ (∀ j < evalTerm ξ x, Nat.beta c (j + 1) = 2 * Nat.beta c j) ∧
        Nat.beta c (evalTerm ξ x) = evalTerm ξ z := by
    intro c
    let ξc := envUpdate ξ v c
    have hcv : ξc v = c := by simp [ξc]
    have hcx : evalTerm ξc x = evalTerm ξ x := evalTerm_congr_env fun y hy ↦ by
      have := lt_succ_maxTermVar x hy; simp [ξc, show y ≠ v by omega]
    have hcz : evalTerm ξc z = evalTerm ξ z := evalTerm_congr_env fun y hy ↦ by
      have := lt_succ_maxTermVar z hy; simp [ξc, show y ≠ v by omega]
    have hb0 : evalFormula ξc (betaFormula (Term.var v) (numeral 0) (numeral 1)) = Set.univ ↔
        Nat.beta c 0 = 1 := by
      rw [evalFormula_betaFormula, evalTerm_var, hcv, evalTerm_numeral, evalTerm_numeral]
      split_ifs with h <;> simp [h, Set.empty_ne_univ]
    have hbxz : evalFormula ξc (betaFormula (Term.var v) x z) = Set.univ ↔
        Nat.beta c (evalTerm ξ x) = evalTerm ξ z := by
      rw [evalFormula_betaFormula, evalTerm_var, hcv, hcx, hcz]
      split_ifs with h <;> simp [h, Set.empty_ne_univ]
    have hstep :
        (∀ j : ℕ,
          evalFormula (envUpdate ξc (v + 1) j)
            (Formula.ltTerm (Term.var (v + 1)) x (v + 3)) = Set.univ →
          ∀ bj : ℕ,
            evalFormula (envUpdate (envUpdate ξc (v + 1) j) (v + 2) bj)
              (betaFormula (Term.var v) (Term.var (v + 1)) (Term.var (v + 2))) = Set.univ →
            evalFormula (envUpdate (envUpdate ξc (v + 1) j) (v + 2) bj)
              (betaFormula (Term.var v) (Term.succ (Term.var (v + 1)))
                (Term.mul (numeral 2) (Term.var (v + 2)))) = Set.univ) ↔
        ∀ j < evalTerm ξ x, Nat.beta c (j + 1) = 2 * Nat.beta c j := by
      refine forall_congr' fun j ↦ ?_
      have hfrx : v + 3 ∉ freeVarsTerm x := fun hx ↦ by
        have hlt := lt_succ_maxTermVar x hx; omega
      rw [evalFormula_ltTerm_eq_univ_iff _ (by simp) hfrx]
      have hjv1 : evalTerm (envUpdate ξc (v + 1) j) (Term.var (v + 1)) = j := by simp
      have hjx : evalTerm (envUpdate ξc (v + 1) j) x = evalTerm ξ x := by
        rw [← hcx]; exact evalTerm_congr_env fun y hy ↦ by
          have hlt := lt_succ_maxTermVar x hy; simp [show y ≠ v + 1 by omega]
      rw [hjv1, hjx]
      refine imp_congr_right fun _ ↦ ?_
      have hbj_iff : ∀ bj : ℕ,
          (evalFormula (envUpdate (envUpdate ξc (v + 1) j) (v + 2) bj)
              (betaFormula (Term.var v) (Term.var (v + 1)) (Term.var (v + 2))) = Set.univ →
            evalFormula (envUpdate (envUpdate ξc (v + 1) j) (v + 2) bj)
              (betaFormula (Term.var v) (Term.succ (Term.var (v + 1)))
                (Term.mul (numeral 2) (Term.var (v + 2)))) = Set.univ) ↔
          (Nat.beta c j = bj → Nat.beta c (j + 1) = 2 * bj) := by
        intro bj
        have h1 : envUpdate (envUpdate ξc (v + 1) j) (v + 2) bj v = c := by
          rw [envUpdate_of_ne _ _ (by omega), envUpdate_of_ne _ _ (by omega), hcv]
        have h2 : envUpdate (envUpdate ξc (v + 1) j) (v + 2) bj (v + 1) = j := by
          rw [envUpdate_of_ne _ _ (by omega), envUpdate_same]
        have h3 : envUpdate (envUpdate ξc (v + 1) j) (v + 2) bj (v + 2) = bj := by simp
        have hb1 : evalFormula (envUpdate (envUpdate ξc (v + 1) j) (v + 2) bj)
            (betaFormula (Term.var v) (Term.var (v + 1)) (Term.var (v + 2))) = Set.univ ↔
            Nat.beta c j = bj := by
          rw [evalFormula_betaFormula, evalTerm_var, evalTerm_var, evalTerm_var, h1, h2, h3]
          split_ifs with h <;> simp [h, Set.empty_ne_univ]
        have hb2 : evalFormula (envUpdate (envUpdate ξc (v + 1) j) (v + 2) bj)
            (betaFormula (Term.var v) (Term.succ (Term.var (v + 1)))
              (Term.mul (numeral 2) (Term.var (v + 2)))) = Set.univ ↔
            Nat.beta c (j + 1) = 2 * bj := by
          rw [evalFormula_betaFormula, evalTerm_var, evalTerm_succ, evalTerm_var, evalTerm_mul,
            evalTerm_numeral, evalTerm_var, h1, h2, h3]
          split_ifs with h <;> simp [h, Set.empty_ne_univ]
        rw [hb1, hb2]
      simp_rw [hbj_iff]
      exact ⟨fun h ↦ h (Nat.beta c j) rfl, fun h bj hbj ↦ hbj ▸ h⟩
    rw [hb0, hstep, hbxz]
  simp_rw [hinner]
  refine ⟨fun ⟨c, h0, hstep, hvx⟩ ↦ ?_, fun hp ↦ ?_⟩
  · have hind : ∀ k ≤ evalTerm ξ x, Nat.beta c k = 2 ^ k := by
      intro k hk
      induction k with
      | zero => exact h0
      | succ k ih =>
        rw [hstep k (Nat.lt_of_succ_le hk), ih (Nat.le_of_succ_le hk), pow_succ']
    exact hvx.symm.trans (hind (evalTerm ξ x) le_rfl)
  · let l : List ℕ := (List.range (evalTerm ξ x + 1)).map (fun k ↦ 2 ^ k)
    refine ⟨Nat.unbeta l, ?_, ?_, ?_⟩
    · simpa [l] using Nat.beta_unbeta_coe l ⟨0, by simp [l]⟩
    · intro j hj
      have h1 : (Nat.unbeta l).beta (j + 1) = 2 ^ (j + 1) := by
        simpa [l] using Nat.beta_unbeta_coe l ⟨j + 1, by simp [l]; omega⟩
      have h2 : (Nat.unbeta l).beta j = 2 ^ j := by
        simpa [l] using Nat.beta_unbeta_coe l ⟨j, by simp [l]; omega⟩
      rw [h1, h2, pow_succ']
    · have hcoe : (Nat.unbeta l).beta (evalTerm ξ x) = 2 ^ evalTerm ξ x := by
        simpa [l] using Nat.beta_unbeta_coe l ⟨evalTerm ξ x, by simp [l]⟩
      exact hcoe.trans hp.symm

end BetaAndPow2

section Example2

/-- Literal formalization of Footnote 2 (`Semantics.tex`, lines 217–218) with free variable `z`:
`∀ x. C^{1/z} (EXP(z, x) ∧ ∀ y. (∃ w. (y + w = x) → FLIP(y)))`. -/
def example2FootnoteFormula : Formula :=
  .forall 0 (.box (numeral 1) (.var 1)
    (.and (pow2Formula (.var 0) (.var 1))
      (.forall 2 (.imp (Formula.leTerm (.var 2) (.var 0) 3) (.flip (.var 2))))))

/-- Counterexample showing `example2FootnoteFormula` is not valid: in any environment assigning
`0` to the free variable `z`, the denominator `z = 0` makes `C^{1/z} (...)` evaluate to `∅`. -/
theorem not_valid_example2_footnote : ¬ Valid example2FootnoteFormula := by
  rw [valid_def]
  intro hval
  have h0 : (fun _ : ℕ ↦ false) ∈ evalFormula (fun _ ↦ 0) example2FootnoteFormula := by
    rw [hval (fun _ ↦ 0)]; exact Set.mem_univ _
  simp only [example2FootnoteFormula, evalFormula_forall, Set.mem_iInter] at h0
  have h00 := h0 0
  simp at h00

/-- Literal formalization of Example 2 (`Semantics.tex`, line 220) with inclusive bound `y ≤ x`:
`∀ x. ∀ z. EXP(z, x) → C^{1/z} ∀ y. (y ≤ x → FLIP(y))`. -/
def example2LiteralFormula : Formula :=
  .forall 0 (.forall 1 (.imp (pow2Formula (.var 0) (.var 1))
    (.box (numeral 1) (.var 1)
      (.forall 2 (.imp (Formula.leTerm (.var 2) (.var 0) 3) (.flip (.var 2)))))))

/-- Counterexample showing `example2LiteralFormula` is not valid (`Semantics.tex`, Example 2):
for `x = 0`, `z = 2^0 = 1`, the event `{ω | ω 0 = true}` has measure `1 / 2 < 1 / 2^0`. -/
theorem not_valid_example2_literal : ¬ Valid example2LiteralFormula := by
  rw [valid_def]
  intro hval
  have h0 : (fun _ : ℕ ↦ false) ∈ evalFormula (fun _ ↦ 0) example2LiteralFormula := by
    rw [hval (fun _ ↦ 0)]; exact Set.mem_univ _
  simp only [example2LiteralFormula, evalFormula_forall, Set.mem_iInter] at h0
  have h01 := h0 0 1
  rw [evalFormula_imp, evalFormula_pow2Formula] at h01
  have hexp : evalTerm (envUpdate (envUpdate (fun _ ↦ 0) 0 0) 1 1) (.var 1) =
      2 ^ evalTerm (envUpdate (envUpdate (fun _ ↦ 0) 0 0) 1 1) (.var 0) := by
    simp
  simp only [hexp, ↓reduceIte, Set.compl_univ, Set.empty_union, evalFormula_box] at h01
  split_ifs at h01 with hbox
  · have hinner :
        evalFormula (envUpdate (envUpdate (fun _ ↦ 0) 0 0) 1 1)
          (.forall 2 (.imp (Formula.leTerm (.var 2) (.var 0) 3) (.flip (.var 2)))) =
        flipSet 0 := by
      ext ω
      simp only [evalFormula_forall, evalFormula_imp, Formula.leTerm_def, evalFormula_exists,
        evalFormula_eq, evalTerm_add, evalTerm_var, evalFormula_flip, mem_flipSet_iff,
        Set.mem_iInter, Set.mem_union, Set.mem_compl_iff, Set.mem_iUnion]
      refine ⟨fun h ↦ ?_, fun h y ↦ ?_⟩
      · rcases h 0 with hnot | htrue
        · exact False.elim (hnot ⟨0, by simp⟩)
        · simpa using htrue
      · by_cases hy : y = 0
        · subst hy; right; simpa using h
        · left; rintro ⟨w, hw⟩; simp [hy] at hw
    obtain ⟨_, hle⟩ := hbox
    rw [hinner, fairCoinMeasure_real_flipSet] at hle
    simp only [evalTerm_numeral, evalTerm_var] at hle
    norm_num at hle
  · exact False.elim h01

/-- Sharp repaired Example 2 (`Semantics.tex`, lines 216–222) using strict inequality `y < x`
(constraining the first `x` bits `0, …, x - 1` of probability `1 / 2^x`):
`∀ x. ∀ z. EXP(z, x) → C^{1/z} ∀ y. (y < x → FLIP(y))`. -/
def example2Formula : Formula :=
  .forall 0 (.forall 1 (.imp (pow2Formula (.var 0) (.var 1))
    (.box (numeral 1) (.var 1)
      (.forall 2 (.imp (Formula.ltTerm (.var 2) (.var 0) 3) (.flip (.var 2)))))))

/-- Validity of `example2Formula` in `MQPA`: for every `x`, the first `x` random bits are all
`true` with probability `1 / 2^x`. -/
theorem valid_example2 : Valid example2Formula := by
  rw [valid_def]
  intro ξ
  ext ω
  simp only [example2Formula, evalFormula_forall, evalFormula_imp, evalFormula_pow2Formula,
    Set.mem_univ, iff_true, Set.mem_iInter, Set.mem_union, Set.mem_compl_iff]
  intro vx vz
  by_cases hexp :
      evalTerm (envUpdate (envUpdate ξ 0 vx) 1 vz) (.var 1) =
        2 ^ evalTerm (envUpdate (envUpdate ξ 0 vx) 1 vz) (.var 0)
  · right
    have hvz : vz = 2 ^ vx := by simpa using hexp
    have hinner :
        evalFormula (envUpdate (envUpdate ξ 0 vx) 1 vz)
          (.forall 2 (.imp (Formula.ltTerm (.var 2) (.var 0) 3) (.flip (.var 2)))) =
        ⋂ i : ℕ, ⋂ (_ : i < vx), flipSet i := by
      ext ω'
      simp only [evalFormula_forall, evalFormula_imp, Formula.ltTerm_def, evalFormula_exists,
        evalFormula_eq, evalTerm_add, evalTerm_succ, evalTerm_var, evalFormula_flip,
        mem_flipSet_iff, Set.mem_iInter, Set.mem_union, Set.mem_compl_iff, Set.mem_iUnion]
      refine ⟨fun h i hi ↦ ?_, fun h i ↦ ?_⟩
      · rcases h i with hnot | htrue
        · exact False.elim (hnot ⟨vx - i - 1, by simp; omega⟩)
        · simpa using htrue
      · by_cases hi : i < vx
        · right; simpa using h i hi
        · left; rintro ⟨w, hw⟩; simp at hw; omega
    have hbox :
        evalFormula (envUpdate (envUpdate ξ 0 vx) 1 vz)
          (.box (numeral 1) (.var 1)
            (.forall 2 (.imp (Formula.ltTerm (.var 2) (.var 0) 3) (.flip (.var 2))))) =
        Set.univ := by
      rw [evalFormula_box_eq_univ_iff]
      refine ⟨by simp [hvz], ?_⟩
      rw [hinner, fairCoinMeasure_real_iInter_lt_flipSet]
      simp [hvz, one_div, inv_pow]
    rw [hbox]
    exact Set.mem_univ ω
  · left
    have hne : vz ≠ 2 ^ vx := by simpa using hexp
    simp [hne]

end Example2

end Papers.arxiv_2104_12124
