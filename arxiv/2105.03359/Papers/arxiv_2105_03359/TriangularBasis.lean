module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Ismael Quispe Urure, Tatiana
   Aparecida Gouveia, "Superidentities for the algebras $UT_2$ and $UT_3$ on a finite field",
   arXiv:2105.03359 (v1), https://arxiv.org/abs/2105.03359. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_03359.Defs
public import Papers.arxiv_2105_03359.FieldIdentities
public import Papers.arxiv_2105_03359.Straightening

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Coeff

/-!
# Siderov's Ordinary Basis Theorem and Repaired Lie Basis for $UT_2(F)$

This module formalizes Siderov's basis theorem for the ordinary polynomial identities of $UT_2(F)$
over a finite field $F$ of cardinality $q = |F|$, proved completely from first principles under
standard Lean axioms, together with counterexamples and sharp repaired Lie basis theorems for the
free Lie algebra $L(Y)$ modulo $\langle [w_1, w_2] \mid w_i \in \Omega_i \rangle_{L_T}$:

1. **Generators and canonical parameters for ordered $q$-commutators**: `ut2OrdinaryGen`,
   `ut2OrdinaryGen_subset_ordinaryTIdeal`, `QCommTypeIParam`, `QCommTypeIIParam`, `QCommParam`,
   `ProperQCommParam`, `range_qCommOfParam`, and `range_properQCommOfParam`.
2. **Evaluation on `UT 2 F` and linear independence**: `ut2TestMat`,
   `ut2TestMat_pow_card_sub_self`, `eval_qCommTypeI_ut2`, `eval_qCommTypeII_ut2`,
   `eval_qCommOfParam_ut2`, `eq_zero_of_sum_qCommCoeff_eq_zero`,
   `eq_zero_of_sum_prod_qCommCoeff_eq_zero`, and linear independence of `ut2OrdinaryBasisSet`
   modulo `NonUnitalAlgebra.ordinaryTIdeal F (UT 2 F) ℕ`.
3. **Lie $T$-ideal straightening, associative spanning, and repaired Lie bases**:
   `freeLieSubalgebra`, `derivedFreeLieSubmodule`, `lieTIdealOmega`, `isOrdinaryTBasis_ut2`,
   `ut2OrdinaryQuotBasis`, counterexamples `frobDiff_of_notMem_freeLieSubalgebra` and
   `of_notMem_span_orderedQCommutator_sup_ordinaryTIdeal`, and the sharp repaired quotient bases
   `derivedFreeLieQuotBasis` and `freeLieQuotBasis`.

## Main declarations

- `Papers.arxiv_2105_03359.ut2OrdinaryGen`, `Papers.arxiv_2105_03359.QCommParam`,
  `Papers.arxiv_2105_03359.ProperQCommParam`, `Papers.arxiv_2105_03359.qCommOfParam`
- `Papers.arxiv_2105_03359.ut2TestMat`, `Papers.arxiv_2105_03359.qCommCoeff`,
  `Papers.arxiv_2105_03359.eq_zero_of_sum_qCommCoeff_eq_zero`,
  `Papers.arxiv_2105_03359.eq_zero_of_sum_prod_qCommCoeff_eq_zero`
- `Papers.arxiv_2105_03359.ut2OrdinaryBasisSet`, `Papers.arxiv_2105_03359.isOrdinaryTBasis_ut2`,
  `Papers.arxiv_2105_03359.ut2OrdinaryQuotBasis`
- `Papers.arxiv_2105_03359.freeLieSubalgebra`,
  `Papers.arxiv_2105_03359.derivedFreeLieSubmodule`,
  `Papers.arxiv_2105_03359.lieTIdealOmega`,
  `Papers.arxiv_2105_03359.derivedFreeLieQuotBasis`,
  `Papers.arxiv_2105_03359.freeLieQuotBasis`

## Source correspondence

- Ordered $q$-commutators and `\label{triangular basis}` (lines 223–267 of
  `artigoversaofinalarkiv.tex`), graded inclusion on lines 564–565, and $2 \times 2$ block
  evaluation on lines 628–681.

## Formalization Notes

- In `arXiv:2105.03359v1`, second paragraph of `\label{triangular basis}` (lines 266–267),
  claiming all ordered $q$-commutators form a basis of $L(Y) / \langle [w_1, w_2] \rangle_{L_T}$
  overlooks that $y_i^q - y_i \notin L(Y)$ and that no generator $y_i \in L(Y)$ lies in the span
  of ordered $q$-commutators modulo $\mathrm{Id}(UT_2(F))$. Proper ordered $q$-commutators form a
  basis of $[L(Y), L(Y)] / \langle [w_1, w_2] \rangle_{L_T}$, and adjoining $Y$ yields a basis of
  $L(Y) / \langle [w_1, w_2] \rangle_{L_T}$.
-/

@[expose] public section

namespace Papers.arxiv_2105_03359

/-! ### 1. Generator set and canonical parameters for ordered $q$-commutators -/

section GeneratorsAndParams

/-- The four-element generator set $\{w_1 w_2 \mid w_1 \in \Omega_1, w_2 \in \Omega_2\}$ of the
ordinary $T$-ideal of $UT_2(F)$ in `NonUnitalFreeAlgebra F ℕ`. -/
noncomputable def ut2OrdinaryGen (F : Type*) [Field F] [Fintype F] :
    Set (NonUnitalFreeAlgebra F ℕ) :=
  {f | ∃ w₁ ∈ omegaSet F 0, ∃ w₂ ∈ omegaSet F 1, f = w₁ * w₂}

/-- Definitional formula for `ut2OrdinaryGen`. -/
theorem ut2OrdinaryGen_def (F : Type*) [Field F] [Fintype F] :
    ut2OrdinaryGen F = {f | ∃ w₁ ∈ omegaSet F 0, ∃ w₂ ∈ omegaSet F 1, f = w₁ * w₂} := rfl

@[simp, grind =]
theorem mem_ut2OrdinaryGen_iff {F : Type*} [Field F] [Fintype F] {f : NonUnitalFreeAlgebra F ℕ} :
    f ∈ ut2OrdinaryGen F ↔ ∃ w₁ ∈ omegaSet F 0, ∃ w₂ ∈ omegaSet F 1, f = w₁ * w₂ := Iff.rfl

/-- Canonical $2 \times 2$ upper-triangular matrix
$a(e_{00} + e_{11}) + c e_{11} + d e_{01} \in UT_2(F)$. -/
def ut2TestMat (F : Type*) [CommRing F] (a c d : F) : UT 2 F :=
  a • (elemMat F 0 0 le_rfl + elemMat F 1 1 le_rfl) +
    c • elemMat F 1 1 le_rfl + d • elemMat F 0 1 (by decide)

/-- Definitional formula for `ut2TestMat`. -/
theorem ut2TestMat_def (F : Type*) [CommRing F] (a c d : F) :
    ut2TestMat F a c d = a • (elemMat F 0 0 le_rfl + elemMat F 1 1 le_rfl) +
      c • elemMat F 1 1 le_rfl + d • elemMat F 0 1 (by decide) := rfl

/-- `e₀₀ + e₁₁ = 1` in `UT 2 F`. -/
theorem elemMat_zero_add_one_eq_one (F : Type*) [CommRing F] :
    elemMat F (0 : Fin 2) 0 le_rfl + elemMat F 1 1 le_rfl = (1 : UT 2 F) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.single]

/-- Every matrix `M : UT 2 F` decomposes into `ut2TestMat` form via its entries. -/
theorem eq_ut2TestMat (F : Type*) [CommRing F] (M : UT 2 F) :
    M = ut2TestMat F (M.1 0 0) (M.1 1 1 - M.1 0 0) (M.1 0 1) := by
  have h10 : M.1 1 0 = 0 := (mem_UT_iff.mp M.2) (by decide : (0 : Fin 2) < 1)
  ext i j; fin_cases i <;> fin_cases j <;> simp [ut2TestMat_def, Matrix.single, h10]

private theorem ut2UpperPart_mul {F : Type*} [CommRing F] (c₁ d₁ c₂ d₂ : F) :
    (c₁ • elemMat F (1 : Fin 2) 1 le_rfl + d₁ • elemMat F 0 1 (by decide)) *
      (c₂ • elemMat F 1 1 le_rfl + d₂ • elemMat F 0 1 (by decide)) =
    (c₁ * c₂) • elemMat F 1 1 le_rfl + (d₁ * c₂) • elemMat F 0 1 (by decide) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.single]

private theorem ut2UpperPart_pow {F : Type*} [CommRing F] (c d : F) :
    ∀ {k : ℕ}, 1 ≤ k →
      (c • elemMat F (1 : Fin 2) 1 le_rfl + d • elemMat F 0 1 (by decide)) ^ k =
        (c ^ k) • elemMat F 1 1 le_rfl + (d * c ^ (k - 1)) • elemMat F 0 1 (by decide) := by
  intro k hk; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih (by omega), ut2UpperPart_mul, ← pow_succ]
    have hexp : d * c ^ m * c = d * c ^ (m + 1) := by rw [mul_assoc, ← pow_succ]
    simp [hexp]

private theorem choose_card_nsmul_ut2 {F : Type*} [Field F] [Fintype F]
    {M : Type*} [AddCommGroup M] [Module F M] {i : ℕ}
    (hi0 : 0 < i) (hiq : i < Fintype.card F) (m : M) :
    (Fintype.card F).choose i • m = 0 := by
  obtain ⟨p, _, n, hp, hcard⟩ := FiniteField.card' F
  have hdvd : p ∣ (Fintype.card F).choose i := hcard ▸ hp.dvd_choose_pow hi0.ne' (hcard ▸ hiq).ne
  rw [← Nat.cast_smul_eq_nsmul F, (CharP.cast_eq_zero_iff F p _).mpr hdvd, zero_smul]

/-- Exact $2 \times 2$ Frobenius formula on `UT 2 F` over a finite field `F` of cardinality $q$:
$B^q - B = d (c^{q-1} - 1) e_{01}$ for $B = \mathrm{ut2TestMat}\, F\, a\, c\, d$. -/
theorem ut2TestMat_pow_card_sub_self {F : Type*} [Field F] [Fintype F] (a c d : F) :
    ut2TestMat F a c d ^ Fintype.card F - ut2TestMat F a c d =
      (d * (c ^ (Fintype.card F - 1) - 1)) • elemMat F 0 1 (by decide) := by
  have hq1 : 1 < Fintype.card F := Fintype.one_lt_card
  let x : UT 2 F := a • (1 : UT 2 F)
  let y : UT 2 F := c • elemMat F 1 1 le_rfl + d • elemMat F 0 1 (by decide)
  have hB : ut2TestMat F a c d = x + y := by
    rw [ut2TestMat_def, elemMat_zero_add_one_eq_one, add_assoc]
  have hcomm : Commute x y := by
    change a • (1 : UT 2 F) * y = y * (a • (1 : UT 2 F))
    rw [smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
  have hpow : (x + y) ^ Fintype.card F = x ^ Fintype.card F + y ^ Fintype.card F := by
    rw [hcomm.add_pow]
    have hq_eq : Fintype.card F = Fintype.card F - 1 + 1 := (Nat.sub_add_cancel hq1.le).symm
    rw [Finset.sum_range_succ, hq_eq, Finset.sum_range_succ' _ (Fintype.card F - 1), ← hq_eq]
    have hmid : ∑ k ∈ Finset.range (Fintype.card F - 1), x ^ (k + 1) *
        y ^ (Fintype.card F - (k + 1)) * ((Fintype.card F).choose (k + 1) : UT 2 F) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [← nsmul_eq_mul']
        exact choose_card_nsmul_ut2 (Nat.succ_pos k) (by have := Finset.mem_range.mp hk; omega) _
    rw [hmid, zero_add]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.sub_zero, Nat.sub_self, pow_zero,
      one_mul, mul_one, Nat.cast_one]
    exact add_comm _ _
  have hxq : x ^ Fintype.card F = x := by
    change (a • (1 : UT 2 F)) ^ Fintype.card F = a • 1; rw [smul_pow, one_pow, FiniteField.pow_card]
  have hyq : y ^ Fintype.card F =
      c • elemMat F 1 1 le_rfl + (d * c ^ (Fintype.card F - 1)) • elemMat F 0 1 (by decide) := by
    rw [ut2UpperPart_pow c d hq1.le, FiniteField.pow_card]
  rw [hB, hpow, hxq, hyq]; simp only [y, add_sub_add_left_eq_sub, ← sub_smul]; congr 1; ring

/-- Commutator of two `ut2TestMat` matrices in `UT 2 F`: $[B_1, B_2] = (d_1 c_2 - d_2 c_1) e_{01}$.
-/
theorem lieBracket_ut2TestMat {F : Type*} [CommRing F] (a₁ c₁ d₁ a₂ c₂ d₂ : F) :
    lieBracket (ut2TestMat F a₁ c₁ d₁) (ut2TestMat F a₂ c₂ d₂) =
      (d₁ * c₂ - d₂ * c₁) • elemMat F 0 1 (by decide) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [lieBracket_def, ut2TestMat_def, Matrix.mul_apply, Matrix.single] <;> ring

private theorem eval_omegaSet_mem_e01 {F : Type*} [Field F] [Fintype F] (i : Fin 2)
    {w : NonUnitalFreeAlgebra F ℕ} (hw : w ∈ omegaSet F i) (v : ℕ → UT 2 F) :
    ∃ α : F, NonUnitalFreeAlgebra.eval v w = α • elemMat F 0 1 (by decide) := by
  rw [omegaSet_def] at hw; rcases hw with rfl | rfl
  · rw [map_lieBracket, NonUnitalFreeAlgebra.eval_of, NonUnitalFreeAlgebra.eval_of,
      eq_ut2TestMat F (v (2 * i.1)), eq_ut2TestMat F (v (2 * i.1 + 1)), lieBracket_ut2TestMat]
    exact ⟨_, rfl⟩
  · rw [map_frobDiff, NonUnitalFreeAlgebra.eval_of, frobDiff_eq_pow_sub,
      eq_ut2TestMat F (v (2 * i.1 + 1)), ut2TestMat_pow_card_sub_self]
    exact ⟨_, rfl⟩

/-- Every generator $w_1 w_2$ (`w₁ ∈ Ω₁`, `w₂ ∈ Ω₂`) in `ut2OrdinaryGen F` is an ordinary
polynomial identity of `UT 2 F`. -/
theorem ut2OrdinaryGen_subset_ordinaryTIdeal (F : Type*) [Field F] [Fintype F] :
    ut2OrdinaryGen F ⊆ NonUnitalAlgebra.ordinaryTIdeal F (UT 2 F) ℕ := by
  rintro f ⟨w₁, hw₁, w₂, hw₂, rfl⟩
  rw [SetLike.mem_coe, NonUnitalAlgebra.mem_ordinaryTIdeal_iff, NonUnitalAlgebra.satisfiesPoly_iff]
  intro v; obtain ⟨α₁, h₁⟩ := eval_omegaSet_mem_e01 0 hw₁ v
  obtain ⟨α₂, h₂⟩ := eval_omegaSet_mem_e01 1 hw₂ v
  rw [map_mul, h₁, h₂, smul_mul_assoc, mul_smul_comm, elemMat_mul_elemMat]; simp

/-- Canonical duplicate-free parameter structure for Type I ordered $q$-commutators
$[y_{j_1}, y_{j_2}^{(s_2)}, y_{j_1}^{(s_1 - 1)}, y_{j_3}^{(s_3)}, \ldots, y_{j_n}^{(s_n)}]$. -/
@[ext]
structure QCommTypeIParam (F : Type*) [Field F] [Fintype F] where
  /-- Leading variable index $j_1$. -/
  j₁ : ℕ
  /-- Second variable index $j_2 < j_1$. -/
  j₂ : ℕ
  /-- Remaining variable indices $j_3 < \cdots < j_n$. -/
  js : List ℕ
  /-- Multiplicity $s_1$ of $y_{j_1}$. -/
  s₁ : ℕ
  /-- Multiplicity $s_2$ of $y_{j_2}$. -/
  s₂ : ℕ
  /-- Multiplicities $s_3, \ldots, s_n$. -/
  ss : List ℕ
  /-- Equal lengths of `js` and `ss`. -/
  len_eq : js.length = ss.length
  /-- Distinctness of all variable indices. -/
  nodup : (j₁ :: j₂ :: js).Nodup
  /-- Ordering $j_2 < j_1$. -/
  j₂_lt_j₁ : j₂ < j₁
  /-- Strict ascending order $j_2 < j_3 < \cdots < j_n$. -/
  sorted : (j₂ :: js).SortedLT
  /-- Positivity $1 \le s_1$. -/
  s₁_pos : 1 ≤ s₁
  /-- Upper bound $s_1 < |F|$. -/
  s₁_lt : s₁ < Fintype.card F
  /-- Positivity $1 \le s_2$. -/
  s₂_pos : 1 ≤ s₂
  /-- Upper bound $s_2 < |F|$. -/
  s₂_lt : s₂ < Fintype.card F
  /-- Bounds $1 \le s < |F|$ on all entries of `ss`. -/
  ss_bounds : ∀ s ∈ ss, 1 ≤ s ∧ s < Fintype.card F

/-- Canonical duplicate-free parameter structure for Type II ordered $q$-commutators
$[y_{l_1}^q - y_{l_1}, y_{l_2}^{(t_2)}, \ldots, y_{l_k}^{(t_k)}]$ with $1 \le t_i < q$. -/
@[ext]
structure QCommTypeIIParam (F : Type*) [Field F] [Fintype F] where
  /-- Frobenius variable index $l_1$. -/
  l₁ : ℕ
  /-- Strictly sorted list of `(variable, multiplicity)` pairs `(l_i, t_i)`. -/
  lt : List (ℕ × ℕ)
  /-- Distinctness of $l_1$ and all variable indices in `lt`. -/
  nodup : (l₁ :: lt.map Prod.fst).Nodup
  /-- Strict ascending order of the variable indices in `lt`. -/
  sorted : (lt.map Prod.fst).SortedLT
  /-- Strict bounds $1 \le t_i < |F|$ on all multiplicities in `lt`. -/
  bounds : ∀ p ∈ lt, 1 ≤ p.2 ∧ p.2 < Fintype.card F

/-- Combined canonical parameter type for all ordered $q$-commutators over `F`. -/
abbrev QCommParam (F : Type*) [Field F] [Fintype F] : Type :=
  QCommTypeIParam F ⊕ QCommTypeIIParam F

/-- Combined canonical parameter type for proper ordered $q$-commutators over `F`. -/
abbrev ProperQCommParam (F : Type*) [Field F] [Fintype F] : Type :=
  QCommTypeIParam F ⊕ {p : QCommTypeIIParam F // p.lt ≠ []}

/-- Polynomial in `NonUnitalFreeAlgebra F ℕ` associated to `p : QCommParam F`. -/
noncomputable def qCommOfParam (F : Type*) [Field F] [Fintype F] :
    QCommParam F → NonUnitalFreeAlgebra F ℕ
  | .inl p => qCommTypeI F p.j₁ p.j₂ p.js p.s₁ p.s₂ p.ss
  | .inr p => qCommTypeII F p.l₁ p.lt

/-- Definitional formula for `qCommOfParam`. -/
theorem qCommOfParam_def (F : Type*) [Field F] [Fintype F] (p : QCommParam F) :
    qCommOfParam F p = match p with
      | .inl p => qCommTypeI F p.j₁ p.j₂ p.js p.s₁ p.s₂ p.ss
      | .inr p => qCommTypeII F p.l₁ p.lt := rfl

@[simp, grind =]
theorem qCommOfParam_inl {F : Type*} [Field F] [Fintype F] (p : QCommTypeIParam F) :
    qCommOfParam F (.inl p) = qCommTypeI F p.j₁ p.j₂ p.js p.s₁ p.s₂ p.ss := rfl

@[simp, grind =]
theorem qCommOfParam_inr {F : Type*} [Field F] [Fintype F] (p : QCommTypeIIParam F) :
    qCommOfParam F (.inr p) = qCommTypeII F p.l₁ p.lt := rfl

/-- Inclusion of `ProperQCommParam F` into `QCommParam F`. -/
def ProperQCommParam.toQCommParam {F : Type*} [Field F] [Fintype F] :
    ProperQCommParam F → QCommParam F
  | .inl p => .inl p
  | .inr p => .inr p.1

@[simp, grind =]
theorem ProperQCommParam.toQCommParam_inl {F : Type*} [Field F] [Fintype F]
    (p : QCommTypeIParam F) :
    ProperQCommParam.toQCommParam (.inl p) = .inl p := rfl

@[simp, grind =]
theorem ProperQCommParam.toQCommParam_inr {F : Type*} [Field F] [Fintype F]
    (p : {p : QCommTypeIIParam F // p.lt ≠ []}) :
    ProperQCommParam.toQCommParam (.inr p) = .inr p.1 := rfl

/-- `ProperQCommParam.toQCommParam` is injective. -/
theorem ProperQCommParam.toQCommParam_injective (F : Type*) [Field F] [Fintype F] :
    Function.Injective (ProperQCommParam.toQCommParam (F := F)) := by
  rintro (a | a) (b | b) h
  · exact congrArg Sum.inl (Sum.inl.inj h)
  · cases h
  · cases h
  · exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj h))

/-- Polynomial in `NonUnitalFreeAlgebra F ℕ` associated to `p : ProperQCommParam F`. -/
noncomputable def properQCommOfParam (F : Type*) [Field F] [Fintype F]
    (p : ProperQCommParam F) : NonUnitalFreeAlgebra F ℕ :=
  qCommOfParam F p.toQCommParam

/-- Definitional formula for `properQCommOfParam`. -/
theorem properQCommOfParam_def (F : Type*) [Field F] [Fintype F] (p : ProperQCommParam F) :
    properQCommOfParam F p = qCommOfParam F p.toQCommParam := rfl

private def mkTypeIIFiltered {F : Type*} [Field F] [Fintype F] (l₁ : ℕ) (lt : List (ℕ × ℕ))
    (hnd : (l₁ :: lt.map Prod.fst).Nodup) (hsort : (lt.map Prod.fst).SortedLT)
    (hlt : ∀ t ∈ lt.map Prod.snd, t < Fintype.card F) : QCommTypeIIParam F :=
  let lt' := lt.filter fun x ↦ decide (1 ≤ x.2)
  have hsub : (lt'.map Prod.fst).Sublist (lt.map Prod.fst) := List.filter_sublist.map Prod.fst
  ⟨l₁, lt', (List.Sublist.cons_cons l₁ hsub).nodup hnd, (hsort.pairwise.sublist hsub).sortedLT,
    fun x hx ↦ ⟨of_decide_eq_true (List.mem_filter.mp hx).2,
      hlt x.2 (List.mem_map_of_mem (List.mem_filter.mp hx).1)⟩⟩

private theorem qCommTypeII_filter_pos {F : Type*} [CommRing F] [Fintype F] (l₁ : ℕ)
    (lt : List (ℕ × ℕ)) :
    qCommTypeII F l₁ (lt.filter fun p ↦ decide (1 ≤ p.2)) = qCommTypeII F l₁ lt := by
  rw [qCommTypeII_def, qCommTypeII_def]
  have hgen : ∀ (u : NonUnitalFreeAlgebra F ℕ) (xs : List (ℕ × ℕ)),
      iterCommutatorSeq u ((xs.filter fun p ↦ decide (1 ≤ p.2)).map
        fun p ↦ (NonUnitalFreeAlgebra.of p.1, p.2)) =
      iterCommutatorSeq u (xs.map fun p ↦ (NonUnitalFreeAlgebra.of p.1, p.2)) := by
    intro u xs; induction xs generalizing u with
    | nil => rfl
    | cons hd tl ih =>
      simp only [List.filter_cons, List.map_cons, iterCommutatorSeq_cons]
      by_cases h1 : 1 ≤ hd.2
      · simp [h1, ih]
      · have h0 : hd.2 = 0 := by omega
        simp [h0, ih]
  exact hgen _ lt

/-- The range of `qCommOfParam F` is `{p | IsOrderedQCommutator F p}`. -/
@[simp]
theorem range_qCommOfParam (F : Type*) [Field F] [Fintype F] :
    Set.range (qCommOfParam F) = {p | IsOrderedQCommutator F p} := by
  ext p; change p ∈ Set.range (qCommOfParam F) ↔ IsOrderedQCommutator F p
  rw [isOrderedQCommutator_def]; refine ⟨?_, ?_⟩
  · rintro ⟨pI | pII, rfl⟩
    · exact Or.inl ⟨pI.j₁, pI.j₂, pI.js, pI.s₁, pI.s₂, pI.ss, pI.len_eq, pI.nodup, pI.j₂_lt_j₁,
        pI.sorted, pI.s₁_pos, pI.s₁_lt, pI.s₂_pos, pI.s₂_lt, pI.ss_bounds, rfl⟩
    · refine Or.inr ⟨pII.l₁, pII.lt, pII.nodup, pII.sorted, ?_, rfl⟩
      intro t ht; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht; exact (pII.bounds x hx).2
  · rintro (⟨j₁, j₂, js, s₁, s₂, ss, hlen, hnd, hj₂, hsort, hs₁, hs₁q, hs₂, hs₂q, hss, rfl⟩ |
      ⟨l₁, lt, hnd, hsort, hlt, rfl⟩)
    · exact ⟨.inl ⟨j₁, j₂, js, s₁, s₂, ss, hlen, hnd, hj₂, hsort, hs₁, hs₁q, hs₂, hs₂q, hss⟩, rfl⟩
    · exact ⟨.inr (mkTypeIIFiltered l₁ lt hnd hsort hlt), qCommTypeII_filter_pos l₁ lt⟩

/-- The range of `properQCommOfParam F` is `{p | IsProperOrderedQCommutator F p}`. -/
@[simp]
theorem range_properQCommOfParam (F : Type*) [Field F] [Fintype F] :
    Set.range (properQCommOfParam F) = {p | IsProperOrderedQCommutator F p} := by
  ext p; refine ⟨?_, ?_⟩
  · rintro ⟨pI | ⟨pII, hne⟩, rfl⟩
    · exact Or.inl ⟨pI.j₁, pI.j₂, pI.js, pI.s₁, pI.s₂, pI.ss, pI.len_eq, pI.nodup, pI.j₂_lt_j₁,
        pI.sorted, pI.s₁_pos, pI.s₁_lt, pI.s₂_pos, pI.s₂_lt, pI.ss_bounds, rfl⟩
    · refine Or.inr ⟨pII.l₁, pII.lt, pII.nodup, pII.sorted, ?_, ?_, rfl⟩
      · intro t ht; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht; exact (pII.bounds x hx).2
      · rcases hlt_eq : pII.lt with _ | ⟨x, xs⟩
        · exact absurd hlt_eq hne
        · have hx1 := (pII.bounds x (hlt_eq ▸ List.mem_cons_self)).1
          simp only [List.map_cons, List.sum_cons]; omega
  · rintro (⟨j₁, j₂, js, s₁, s₂, ss, hlen, hnd, hj₂, hsort, hs₁, hs₁q, hs₂, hs₂q, hss, rfl⟩ |
      ⟨l₁, lt, hnd, hsort, hlt, hsum, rfl⟩)
    · exact ⟨.inl ⟨j₁, j₂, js, s₁, s₂, ss, hlen, hnd, hj₂, hsort, hs₁, hs₁q, hs₂, hs₂q, hss⟩, rfl⟩
    · refine ⟨.inr ⟨mkTypeIIFiltered l₁ lt hnd hsort hlt, ?_⟩, qCommTypeII_filter_pos l₁ lt⟩
      intro hemp
      have hsum0 : (lt.map Prod.snd).sum = 0 := List.sum_eq_zero fun t ht ↦ by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht; by_contra hnz
        have hmem : x ∈ (mkTypeIIFiltered l₁ lt hnd hsort hlt).lt :=
          List.mem_filter.mpr ⟨hx, decide_eq_true (by omega)⟩
        rw [hemp] at hmem; cases hmem
      omega

end GeneratorsAndParams

/-! ### 2. Evaluation on `UT 2 F` and linear independence modulo `ordinaryTIdeal F (UT 2 F) ℕ` -/

section EvaluationAndLinearIndependence

private theorem iterCommutator_e01_ut2TestMat {F : Type*} [CommRing F] (γ a c d : F) (r : ℕ) :
    iterCommutator (γ • elemMat F (0 : Fin 2) 1 (by decide)) (ut2TestMat F a c d) r =
      (γ * c ^ r) • elemMat F 0 1 (by decide) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [iterCommutator_succ, ih, show (γ * c ^ r) • elemMat F (0 : Fin 2) 1 (by decide) =
      ut2TestMat F 0 0 (γ * c ^ r) by simp [ut2TestMat_def], lieBracket_ut2TestMat]
    simp [mul_assoc, ← pow_succ]

private theorem iterCommutatorSeq_e01_ut2TestMat {F : Type*} [CommRing F]
    (a c d : ℕ → F) (γ : F) (lt : List (ℕ × ℕ)) :
    iterCommutatorSeq (γ • elemMat F (0 : Fin 2) 1 (by decide))
      (lt.map fun p ↦ (ut2TestMat F (a p.1) (c p.1) (d p.1), p.2)) =
      (γ * (lt.map fun p ↦ c p.1 ^ p.2).prod) • elemMat F 0 1 (by decide) := by
  induction lt generalizing γ with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, iterCommutatorSeq_cons, iterCommutator_e01_ut2TestMat, ih,
      List.prod_cons, mul_assoc]

/-- Closed-form evaluation of `qCommTypeI` on `i ↦ ut2TestMat F (a i) (c i) (d i)` (`1 ≤ s₂`). -/
theorem eval_qCommTypeI_ut2 {F : Type*} [CommRing F] (a c d : ℕ → F)
    (j₁ j₂ : ℕ) (js : List ℕ) (s₁ s₂ : ℕ) (ss : List ℕ) (hs₂ : 1 ≤ s₂) :
    NonUnitalFreeAlgebra.eval (fun i ↦ ut2TestMat F (a i) (c i) (d i))
      (qCommTypeI F j₁ j₂ js s₁ s₂ ss) =
      ((d j₁ * c j₂ - d j₂ * c j₁) * c j₁ ^ (s₁ - 1) * c j₂ ^ (s₂ - 1) *
        ((js.zip ss).map fun p ↦ c p.1 ^ p.2).prod) • elemMat F 0 1 (by decide) := by
  let v := fun i ↦ ut2TestMat F (a i) (c i) (d i)
  have hs₂_eq : s₂ = 1 + (s₂ - 1) := (Nat.add_sub_of_le hs₂).symm
  rw [qCommTypeI_def, map_iterCommutatorSeq]
  simp only [List.map_cons, List.map_map, NonUnitalFreeAlgebra.eval_of, Function.comp_def,
    iterCommutatorSeq_cons]
  nth_rw 1 [hs₂_eq]; rw [iterCommutator_add, iterCommutator_one]
  change iterCommutatorSeq
    (iterCommutator (iterCommutator (lieBracket (v j₁) (v j₂)) (v j₂) (s₂ - 1)) (v j₁) (s₁ - 1))
    ((js.zip ss).map fun p ↦ (v p.1, p.2)) = _
  rw [lieBracket_ut2TestMat, iterCommutator_e01_ut2TestMat, iterCommutator_e01_ut2TestMat,
    iterCommutatorSeq_e01_ut2TestMat]
  congr 1; ring

/-- Closed-form evaluation of `qCommTypeII` on `i ↦ ut2TestMat F (a i) (c i) (d i)`. -/
theorem eval_qCommTypeII_ut2 {F : Type*} [Field F] [Fintype F] (a c d : ℕ → F)
    (l₁ : ℕ) (lt : List (ℕ × ℕ)) :
    NonUnitalFreeAlgebra.eval (fun i ↦ ut2TestMat F (a i) (c i) (d i)) (qCommTypeII F l₁ lt) =
      (d l₁ * (c l₁ ^ (Fintype.card F - 1) - 1) *
        (lt.map fun p ↦ c p.1 ^ p.2).prod) • elemMat F 0 1 (by decide) := by
  rw [qCommTypeII_def, map_iterCommutatorSeq]
  simp only [List.map_map, map_frobDiff, NonUnitalFreeAlgebra.eval_of, frobDiff_eq_pow_sub,
    Function.comp_def, ut2TestMat_pow_card_sub_self]
  exact iterCommutatorSeq_e01_ut2TestMat a c d _ lt

/-- Scalar `(0, 1)`-entry coefficient produced by evaluating `qCommOfParam F p` at
`i ↦ ut2TestMat F (a i) (c i) (d i)`. -/
def qCommCoeff (F : Type*) [Field F] [Fintype F] (c d : ℕ → F) : QCommParam F → F
  | .inl p =>
      (d p.j₁ * c p.j₂ - d p.j₂ * c p.j₁) * c p.j₁ ^ (p.s₁ - 1) * c p.j₂ ^ (p.s₂ - 1) *
        ((p.js.zip p.ss).map fun x ↦ c x.1 ^ x.2).prod
  | .inr p =>
      d p.l₁ * (c p.l₁ ^ (Fintype.card F - 1) - 1) * (p.lt.map fun x ↦ c x.1 ^ x.2).prod

/-- Definitional formula for `qCommCoeff`. -/
theorem qCommCoeff_def (F : Type*) [Field F] [Fintype F] (c d : ℕ → F) (p : QCommParam F) :
    qCommCoeff F c d p = match p with
      | .inl p =>
          (d p.j₁ * c p.j₂ - d p.j₂ * c p.j₁) * c p.j₁ ^ (p.s₁ - 1) * c p.j₂ ^ (p.s₂ - 1) *
            ((p.js.zip p.ss).map fun x ↦ c x.1 ^ x.2).prod
      | .inr p =>
          d p.l₁ * (c p.l₁ ^ (Fintype.card F - 1) - 1) *
            (p.lt.map fun x ↦ c x.1 ^ x.2).prod := rfl

/-- Evaluation of `qCommOfParam F p` on `ut2TestMat` matrices in `UT 2 F`. -/
theorem eval_qCommOfParam_ut2 {F : Type*} [Field F] [Fintype F] (a c d : ℕ → F)
    (p : QCommParam F) :
    NonUnitalFreeAlgebra.eval (fun i ↦ ut2TestMat F (a i) (c i) (d i)) (qCommOfParam F p) =
      qCommCoeff F c d p • elemMat F 0 1 (by decide) := by
  rcases p with pI | pII
  · exact eval_qCommTypeI_ut2 a c d pI.j₁ pI.j₂ pI.js pI.s₁ pI.s₂ pI.ss pI.s₂_pos
  · exact eval_qCommTypeII_ut2 a c d pII.l₁ pII.lt

private noncomputable def finsuppOfPairs : List (ℕ × ℕ) → (ℕ →₀ ℕ)
  | [] => 0
  | p :: ps => Finsupp.single p.1 p.2 + finsuppOfPairs ps

private theorem finsuppOfPairs_apply_of_notMem {i : ℕ} :
    ∀ {ps : List (ℕ × ℕ)}, i ∉ ps.map Prod.fst → finsuppOfPairs ps i = 0
  | [], _ => rfl
  | p :: ps, hi => by
    have hne : i ≠ p.1 := fun h ↦ hi (h ▸ List.mem_cons_self)
    have htl : i ∉ ps.map Prod.fst := fun h ↦ hi (List.mem_cons_of_mem _ h)
    simp [finsuppOfPairs, Finsupp.single_eq_of_ne hne, finsuppOfPairs_apply_of_notMem htl]

private theorem finsuppOfPairs_apply_of_mem :
    ∀ {ps : List (ℕ × ℕ)}, (ps.map Prod.fst).Nodup → ∀ p ∈ ps, finsuppOfPairs ps p.1 = p.2
  | [], _, _, hp => by cases hp
  | q :: ps, hnd, p, hp => by
    obtain ⟨hq_not, hnd_tl⟩ := List.nodup_cons.mp hnd
    rcases List.mem_cons.mp hp with rfl | hmem
    · simp [finsuppOfPairs, finsuppOfPairs_apply_of_notMem hq_not]
    · have hne : p.1 ≠ q.1 := fun h ↦ hq_not (h ▸ List.mem_map_of_mem hmem)
      simp [finsuppOfPairs, Finsupp.single_eq_of_ne hne, finsuppOfPairs_apply_of_mem hnd_tl p hmem]

private theorem finsuppOfPairs_support {ps : List (ℕ × ℕ)} (hnd : (ps.map Prod.fst).Nodup)
    (hpos : ∀ p ∈ ps, 1 ≤ p.2) :
    (finsuppOfPairs ps).support = (ps.map Prod.fst).toFinset := by
  ext i; simp only [Finsupp.mem_support_iff, List.mem_toFinset]
  refine ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩
  · by_contra hnot; exact hi (finsuppOfPairs_apply_of_notMem hnot)
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hi
    rw [finsuppOfPairs_apply_of_mem hnd p hp]; exact Nat.ne_of_gt (hpos p hp)

private theorem finsuppOfPairs_prod {F : Type*} [CommSemiring F] (c : ℕ → F) :
    ∀ {ps : List (ℕ × ℕ)},
      (finsuppOfPairs ps).prod (fun i k ↦ c i ^ k) = (ps.map fun p ↦ c p.1 ^ p.2).prod
  | [] => by simp [finsuppOfPairs]
  | p :: ps => by
    rw [finsuppOfPairs, Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
      Finsupp.prod_single_index (h := fun i k ↦ c i ^ k) (pow_zero _),
      List.map_cons, List.prod_cons, finsuppOfPairs_prod c]

private theorem zip_map_fst_eq {α β : Type*} {xs : List α} {ys : List β}
    (h : xs.length = ys.length) : (xs.zip ys).map Prod.fst = xs := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih => cases ys with | nil => simp at h | cons y ys => simp [ih (Nat.succ.inj h)]

private def typeIPairs {F : Type*} [Field F] [Fintype F] (p : QCommTypeIParam F) : List (ℕ × ℕ) :=
  (p.j₁, p.s₁) :: (p.j₂, p.s₂) :: p.js.zip p.ss

private theorem typeIPairs_map_fst {F : Type*} [Field F] [Fintype F] (p : QCommTypeIParam F) :
    (typeIPairs p).map Prod.fst = p.j₁ :: p.j₂ :: p.js := by
  simp [typeIPairs, zip_map_fst_eq p.len_eq]

private theorem typeIPairs_nodup {F : Type*} [Field F] [Fintype F] (p : QCommTypeIParam F) :
    ((typeIPairs p).map Prod.fst).Nodup := typeIPairs_map_fst p ▸ p.nodup

private theorem typeIPairs_bounds {F : Type*} [Field F] [Fintype F] (p : QCommTypeIParam F) :
    ∀ x ∈ typeIPairs p, 1 ≤ x.2 ∧ x.2 < Fintype.card F := by
  intro x hx; rcases List.mem_cons.mp hx with rfl | hx1
  · exact ⟨p.s₁_pos, p.s₁_lt⟩
  · rcases List.mem_cons.mp hx1 with rfl | hx2
    · exact ⟨p.s₂_pos, p.s₂_lt⟩
    · exact p.ss_bounds x.2 (List.of_mem_zip hx2).2

private noncomputable def typeIExp {F : Type*} [Field F] [Fintype F]
    (p : QCommTypeIParam F) : ℕ →₀ ℕ := finsuppOfPairs (typeIPairs p)

private theorem typeIExp_apply_lt {F : Type*} [Field F] [Fintype F]
    (p : QCommTypeIParam F) (i : ℕ) : typeIExp p i < Fintype.card F := by
  by_cases hi : i ∈ (typeIPairs p).map Prod.fst
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hi
    rw [typeIExp, finsuppOfPairs_apply_of_mem (typeIPairs_nodup p) x hx]
    exact (typeIPairs_bounds p x hx).2
  · rw [typeIExp, finsuppOfPairs_apply_of_notMem hi]; exact Fintype.card_pos

private theorem typeIExp_inj_of_j₁_eq {F : Type*} [Field F] [Fintype F]
    {p₁ p₂ : QCommTypeIParam F} (hj₁ : p₁.j₁ = p₂.j₁) (hexp : typeIExp p₁ = typeIExp p₂) :
    p₁ = p₂ := by
  have hsupp : ∀ q : QCommTypeIParam F,
      (typeIExp q).support = insert q.j₁ (q.j₂ :: q.js).toFinset := fun q ↦ by
    rw [typeIExp, finsuppOfPairs_support (typeIPairs_nodup q)
      (fun x hx ↦ (typeIPairs_bounds q x hx).1), typeIPairs_map_fst, List.toFinset_cons]
  have htail_mem : ∀ i : ℕ, i ∈ p₁.j₂ :: p₁.js ↔ i ∈ p₂.j₂ :: p₂.js := fun i ↦ by
    have h1_tf : p₁.j₁ ∉ (p₁.j₂ :: p₁.js).toFinset :=
      List.mem_toFinset.not.mpr (List.nodup_cons.mp p₁.nodup).1
    have h2_tf : p₂.j₁ ∉ (p₂.j₂ :: p₂.js).toFinset :=
      List.mem_toFinset.not.mpr (List.nodup_cons.mp p₂.nodup).1
    have hmem : i ∈ (typeIExp p₁).support.erase p₁.j₁ ↔
        i ∈ (typeIExp p₂).support.erase p₂.j₁ := by rw [hexp, hj₁]
    rw [hsupp p₁, Finset.erase_insert h1_tf, hsupp p₂, Finset.erase_insert h2_tf,
      List.mem_toFinset, List.mem_toFinset] at hmem; exact hmem
  have htail_eq : p₁.j₂ :: p₁.js = p₂.j₂ :: p₂.js := p₁.sorted.eq_of_mem_iff p₂.sorted htail_mem
  have hj₂ : p₁.j₂ = p₂.j₂ := (List.cons.inj htail_eq).1
  have hjs : p₁.js = p₂.js := (List.cons.inj htail_eq).2
  have hs₁ : p₁.s₁ = p₂.s₁ := by
    have h1 := finsuppOfPairs_apply_of_mem (typeIPairs_nodup p₁) (p₁.j₁, p₁.s₁) List.mem_cons_self
    have h2 := finsuppOfPairs_apply_of_mem (typeIPairs_nodup p₂) (p₂.j₁, p₂.s₁) List.mem_cons_self
    have hev : typeIExp p₁ p₁.j₁ = typeIExp p₂ p₂.j₁ := by rw [hexp, hj₁]
    exact h1.symm.trans (hev.trans h2)
  have hs₂ : p₁.s₂ = p₂.s₂ := by
    have h1 := finsuppOfPairs_apply_of_mem (typeIPairs_nodup p₁) (p₁.j₂, p₁.s₂)
      (List.mem_cons_of_mem _ List.mem_cons_self)
    have h2 := finsuppOfPairs_apply_of_mem (typeIPairs_nodup p₂) (p₁.j₂, p₂.s₂)
      (hj₂ ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    have hev : typeIExp p₁ p₁.j₂ = typeIExp p₂ p₁.j₂ := by rw [hexp]
    exact h1.symm.trans (hev.trans h2)
  have hmap_js : ∀ q : QCommTypeIParam F, q.js.map (typeIExp q) = q.ss := fun q ↦ by
    apply List.ext_getElem (by simp [q.len_eq]); intro k hk₁ hk₂; simp only [List.getElem_map]
    have hmem : (q.js[k]'(by simpa using hk₁), q.ss[k]'hk₂) ∈ typeIPairs q :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_iff_getElem.mpr ⟨k, by simp [q.len_eq, hk₂], by simp⟩))
    exact finsuppOfPairs_apply_of_mem (typeIPairs_nodup q) _ hmem
  have hss : p₁.ss = p₂.ss := by rw [← hmap_js p₁, ← hmap_js p₂, hexp, hjs]
  exact QCommTypeIParam.ext hj₁ hj₂ hjs hs₁ hs₂ hss

private theorem eq_zero_of_injOn_prod_pow {F α ι : Type*} [Field F] [Fintype F]
    {T : Finset α} {exp : α → (ι →₀ ℕ)} {γ : α → F}
    (hinj : Set.InjOn exp ↑T) (hdeg : ∀ a ∈ T, ∀ i : ι, exp a i < Fintype.card F)
    (heval : ∀ v : ι → F, ∑ a ∈ T, γ a * (exp a).prod (fun i k ↦ v i ^ k) = 0) :
    ∀ a ∈ T, γ a = 0 := by
  classical
  let β : (ι →₀ ℕ) → F := fun e ↦ if h : ∃ a ∈ T, exp a = e then γ h.choose else 0
  have hbeta : ∀ a ∈ T, β (exp a) = γ a := fun a ha ↦ by
    have hex : ∃ b ∈ T, exp b = exp a := ⟨a, ha, rfl⟩
    simp only [β, dite_eq_left hex]; rw [hinj hex.choose_spec.1 ha hex.choose_spec.2]
  have hdeg' : ∀ e ∈ T.image exp, ∀ i : ι, e i < Fintype.card F := by
    intro e he i; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he; exact hdeg a ha i
  have heval' : ∀ v : ι → F, ∑ e ∈ T.image exp, β e * e.prod (fun i k ↦ v i ^ k) = 0 := fun v ↦ by
    rw [Finset.sum_image hinj, Finset.sum_congr rfl fun a ha ↦ by rw [hbeta a ha], heval v]
  intro a ha; rw [← hbeta a ha]
  exact coeff_eq_zero_of_sum_prod_pow_eq_zero β hdeg' heval' (exp a) (Finset.mem_image_of_mem _ ha)

/-- **Universal scalar vanishing for `QCommParam F`**: if a linear combination of `qCommCoeff`
functions vanishes for all `c, d : ℕ → F`, then every coefficient vanishes. -/
theorem eq_zero_of_sum_qCommCoeff_eq_zero {F : Type*} [Field F] [Fintype F]
    {S : Finset (QCommParam F)} {γ : QCommParam F → F}
    (heval : ∀ c d : ℕ → F, ∑ p ∈ S, γ p * qCommCoeff F c d p = 0) :
    ∀ p ∈ S, γ p = 0 := by
  classical
  have htypeI : ∀ pI : QCommTypeIParam F, .inl pI ∈ S → γ (.inl pI) = 0 := by
    by_contra hnot; push Not at hnot; obtain ⟨p₀, hp₀S, hp₀_nz⟩ := hnot
    let SI := S.filter fun q ↦ match q with | .inl _ => γ q ≠ 0 | .inr _ => False
    have hp₀_SI : .inl p₀ ∈ SI := Finset.mem_filter.mpr ⟨hp₀S, hp₀_nz⟩
    let jOf : QCommParam F → ℕ | .inl p => p.j₁ | .inr _ => 0
    let jstar := (SI.image jOf).max' (Finset.Nonempty.image ⟨.inl p₀, hp₀_SI⟩ jOf)
    obtain ⟨q_max, hq_max_SI, hjstar_eq⟩ := Finset.mem_image.mp
      (Finset.max'_mem (SI.image jOf) (Finset.Nonempty.image ⟨.inl p₀, hp₀_SI⟩ jOf))
    let Top := SI.filter fun q ↦ jOf q = jstar
    let expQ : QCommParam F → (ℕ →₀ ℕ) | .inl p => typeIExp p | .inr _ => 0
    have hinj : Set.InjOn expQ ↑Top := by
      rintro (p₁ | _) hq₁ (p₂ | _) hq₂ h12
      · exact congrArg Sum.inl (typeIExp_inj_of_j₁_eq
          ((Finset.mem_filter.mp hq₁).2.trans (Finset.mem_filter.mp hq₂).2.symm) h12)
      · exact False.elim (Finset.mem_filter.mp (Finset.mem_filter.mp hq₂).1).2
      · exact False.elim (Finset.mem_filter.mp (Finset.mem_filter.mp hq₁).1).2
      · exact False.elim (Finset.mem_filter.mp (Finset.mem_filter.mp hq₁).1).2
    have hdeg : ∀ q ∈ Top, ∀ i : ℕ, expQ q i < Fintype.card F := by
      rintro (p | _) hq i
      · exact typeIExp_apply_lt p i
      · exact False.elim (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
    have hTop_eval : ∀ c : ℕ → F, ∑ q ∈ Top, γ q * (expQ q).prod (fun i k ↦ c i ^ k) = 0 :=
      fun c ↦ by
        let d : ℕ → F := fun i ↦ if i = jstar then c jstar else 0
        have hsub : Top ⊆ S := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
        have hcongr : (∑ q ∈ Top, γ q * (expQ q).prod (fun i k ↦ c i ^ k)) =
            ∑ q ∈ Top, γ q * qCommCoeff F c d q := by
          refine Finset.sum_congr rfl fun q hq ↦ ?_
          rcases q with p | _
          · have hj1 : p.j₁ = jstar := (Finset.mem_filter.mp hq).2
            have hj2_ne : p.j₂ ≠ jstar := (hj1 ▸ p.j₂_lt_j₁).ne
            change γ (.inl p) * (finsuppOfPairs (typeIPairs p)).prod (fun i k ↦ c i ^ k) = _
            rw [finsuppOfPairs_prod, typeIPairs, List.map_cons, List.map_cons, List.prod_cons,
              List.prod_cons, qCommCoeff_def]
            simp only [d, hj1, ↓reduceIte, hj2_ne, zero_mul, sub_zero]
            have hs₁_pow : c jstar ^ p.s₁ = c jstar * c jstar ^ (p.s₁ - 1) := by
              conv_lhs => rw [← Nat.sub_add_cancel p.s₁_pos, pow_succ']
            have hs₂_pow : c p.j₂ ^ p.s₂ = c p.j₂ * c p.j₂ ^ (p.s₂ - 1) := by
              conv_lhs => rw [← Nat.sub_add_cancel p.s₂_pos, pow_succ']
            rw [hs₁_pow, hs₂_pow]; ring
          · exact False.elim (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
        rw [hcongr, Finset.sum_subset hsub]
        · exact heval c d
        · rintro (pI | pII) hqS hqnot
          · by_cases hγ : γ (.inl pI) = 0
            · simp [hγ]
            · have hpSI : .inl pI ∈ SI := Finset.mem_filter.mpr ⟨hqS, hγ⟩
              have hle : pI.j₁ ≤ jstar := Finset.le_max' _ _ (Finset.mem_image_of_mem jOf hpSI)
              have hne : pI.j₁ ≠ jstar := fun heq ↦ hqnot (Finset.mem_filter.mpr ⟨hpSI, heq⟩)
              have hj2_ne : pI.j₂ ≠ jstar := (pI.j₂_lt_j₁.trans (lt_of_le_of_ne hle hne)).ne
              simp [qCommCoeff_def, d, hne, hj2_ne]
          · simp only [qCommCoeff_def, d]
            by_cases hl : pII.l₁ = jstar
            · have hfrob : c jstar * (c jstar ^ (Fintype.card F - 1) - 1) = 0 := by
                have hq1 : 1 ≤ Fintype.card F := Nat.one_le_of_lt Fintype.one_lt_card
                calc c jstar * (c jstar ^ (Fintype.card F - 1) - 1)
                    = c jstar * c jstar ^ (Fintype.card F - 1) - c jstar := by ring
                  _ = c jstar ^ Fintype.card F - c jstar := by
                      rw [← pow_succ', Nat.sub_add_cancel hq1]
                  _ = 0 := by rw [FiniteField.pow_card, sub_self]
              simp [hl, hfrob]
            · simp [hl]
    have hz := eq_zero_of_injOn_prod_pow hinj hdeg hTop_eval q_max
      (Finset.mem_filter.mpr ⟨hq_max_SI, hjstar_eq⟩)
    rcases q_max with _ | _
    · exact (Finset.mem_filter.mp hq_max_SI).2 hz
    · exact (Finset.mem_filter.mp hq_max_SI).2
  rintro (pI | p₀) hqS
  · exact htypeI pI hqS
  · let lstar := p₀.l₁
    let SII := S.filter fun q ↦ match q with | .inl _ => False | .inr p => p.l₁ = lstar
    let expII : QCommParam F → (ℕ →₀ ℕ) | .inl _ => 0 | .inr p => finsuppOfPairs p.lt
    have hinj : Set.InjOn expII ↑SII := by
      rintro (_ | p₁) hq₁ (_ | p₂) hq₂ hf_eq
      · exact False.elim (Finset.mem_filter.mp hq₁).2
      · exact False.elim (Finset.mem_filter.mp hq₁).2
      · exact False.elim (Finset.mem_filter.mp hq₂).2
      · change finsuppOfPairs p₁.lt = finsuppOfPairs p₂.lt at hf_eq
        have hl1 : p₁.l₁ = lstar := (Finset.mem_filter.mp hq₁).2
        have hl2 : p₂.l₁ = lstar := (Finset.mem_filter.mp hq₂).2
        have hnd1 := (List.nodup_cons.mp p₁.nodup).2
        have hnd2 := (List.nodup_cons.mp p₂.nodup).2
        have hsupp1 := finsuppOfPairs_support hnd1 fun x hx ↦ (p₁.bounds x hx).1
        have hsupp2 := finsuppOfPairs_support hnd2 fun x hx ↦ (p₂.bounds x hx).1
        have hfst_eq : p₁.lt.map Prod.fst = p₂.lt.map Prod.fst :=
          p₁.sorted.eq_of_mem_iff p₂.sorted fun i ↦ by
            have htf : i ∈ (p₁.lt.map Prod.fst).toFinset ↔ i ∈ (p₂.lt.map Prod.fst).toFinset := by
              rw [← hsupp1, ← hsupp2, hf_eq]
            simpa only [List.mem_toFinset] using htf
        have hpair : ∀ q : QCommTypeIIParam F,
            q.lt = (q.lt.map Prod.fst).map (fun i ↦ (i, finsuppOfPairs q.lt i)) := fun q ↦ by
          have hndq := (List.nodup_cons.mp q.nodup).2
          rw [List.map_map]; conv_lhs => rw [← List.map_id q.lt]
          exact List.map_congr_left fun x hx ↦ by simp [finsuppOfPairs_apply_of_mem hndq x hx]
        have hlt_eq : p₁.lt = p₂.lt := by rw [hpair p₁, hpair p₂, hfst_eq, hf_eq]
        exact congrArg Sum.inr (QCommTypeIIParam.ext (hl1.trans hl2.symm) hlt_eq)
    have hdeg : ∀ q ∈ SII, ∀ i : ℕ, expII q i < Fintype.card F := by
      rintro (_ | p) hq i
      · exact False.elim (Finset.mem_filter.mp hq).2
      · by_cases hi : i ∈ p.lt.map Prod.fst
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hi
          rw [finsuppOfPairs_apply_of_mem (List.nodup_cons.mp p.nodup).2 x hx]
          exact (p.bounds x hx).2
        · rw [finsuppOfPairs_apply_of_notMem hi]; exact Fintype.card_pos
    have hSII_eval : ∀ v : ℕ → F, ∑ q ∈ SII, γ q * (expII q).prod (fun i k ↦ v i ^ k) = 0 :=
      fun v ↦ by
        let c : ℕ → F := fun i ↦ if i = lstar then 0 else v i
        let d : ℕ → F := fun i ↦ if i = lstar then -1 else 0
        have hcongr : (∑ q ∈ SII, γ q * (expII q).prod (fun i k ↦ v i ^ k)) =
            ∑ q ∈ SII, γ q * qCommCoeff F c d q := by
          refine Finset.sum_congr rfl fun q hq ↦ ?_
          rcases q with _ | p
          · exact False.elim (Finset.mem_filter.mp hq).2
          · have hl1 : p.l₁ = lstar := (Finset.mem_filter.mp hq).2
            obtain ⟨hl_not, _⟩ := List.nodup_cons.mp p.nodup
            have hqm1 : Fintype.card F - 1 ≠ 0 := by have := Fintype.one_lt_card (α := F); omega
            have hd1 : d p.l₁ * (c p.l₁ ^ (Fintype.card F - 1) - 1) = 1 := by
              simp [d, c, hl1, zero_pow hqm1]
            have hmap_eq : p.lt.map (fun x ↦ v x.1 ^ x.2) = p.lt.map (fun x ↦ c x.1 ^ x.2) :=
              List.map_congr_left fun x hx ↦ by
                have hne : x.1 ≠ lstar := fun h ↦ hl_not (hl1 ▸ h ▸ List.mem_map_of_mem hx)
                simp [c, hne]
            change γ (.inr p) * (finsuppOfPairs p.lt).prod (fun i k ↦ v i ^ k) =
              γ (.inr p) * (d p.l₁ * (c p.l₁ ^ (Fintype.card F - 1) - 1) *
                (p.lt.map fun x ↦ c x.1 ^ x.2).prod)
            rw [finsuppOfPairs_prod, hmap_eq, hd1, one_mul]
        rw [hcongr, Finset.sum_subset (Finset.filter_subset _ S)]
        · exact heval c d
        · rintro (pI | pII) hqS hqnot
          · simp [htypeI pI hqS]
          · have hne : pII.l₁ ≠ lstar := fun heq ↦ hqnot (Finset.mem_filter.mpr ⟨hqS, heq⟩)
            simp [qCommCoeff_def, d, hne]
    exact eq_zero_of_injOn_prod_pow hinj hdeg hSII_eval (.inr p₀)
      (Finset.mem_filter.mpr ⟨hqS, rfl⟩)

/-- **Product-times-`qCommCoeff` vanishing theorem**: over a finite field `F`, if a finite sum
$\sum_{(e, p) \in S} \alpha(e, p) (\prod_i v_i^{e_i}) \mathrm{qCommCoeff}(c, d, p)$ with all
exponents $e_i < |F|$ vanishes for all $v : \iota \to F$ and $c, d : \mathbb{N} \to F$, then every
coefficient $\alpha(e, p)$ vanishes. -/
theorem eq_zero_of_sum_prod_qCommCoeff_eq_zero {F ι : Type*} [Field F] [Fintype F]
    {S : Finset ((ι →₀ ℕ) × QCommParam F)} (α : ((ι →₀ ℕ) × QCommParam F) → F)
    (hdeg : ∀ x ∈ S, ∀ i : ι, x.1 i < Fintype.card F)
    (heval : ∀ (v : ι → F) (c d : ℕ → F),
      ∑ x ∈ S, α x * x.1.prod (fun i k ↦ v i ^ k) * qCommCoeff F c d x.2 = 0) :
    ∀ x ∈ S, α x = 0 := by
  classical
  let P : Finset (QCommParam F) := S.image Prod.snd
  have hfiber_zero : ∀ p ∈ P, ∀ v : ι → F,
      ∑ e ∈ (S.filter fun x ↦ x.2 = p).image Prod.fst,
        α (e, p) * e.prod (fun i k ↦ v i ^ k) = 0 := by
    intro p hp v
    let γ : QCommParam F → F := fun q ↦
      ∑ e ∈ (S.filter fun x ↦ x.2 = q).image Prod.fst, α (e, q) * e.prod (fun i k ↦ v i ^ k)
    have hγ_eval : ∀ c d : ℕ → F, ∑ q ∈ P, γ q * qCommCoeff F c d q = 0 := fun c d ↦ by
      have hpart : (∑ q ∈ P, γ q * qCommCoeff F c d q) =
          ∑ x ∈ S, α x * x.1.prod (fun i k ↦ v i ^ k) * qCommCoeff F c d x.2 := by
        rw [← Finset.sum_fiberwise_of_maps_to (fun _ hx ↦ Finset.mem_image_of_mem Prod.snd hx)]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        simp only [γ, Finset.sum_mul]
        refine Finset.sum_nbij (fun e ↦ (e, q)) ?_ ?_ ?_ ?_
        · intro e he; obtain ⟨⟨e', q'⟩, hmem, rfl⟩ := Finset.mem_image.mp he
          obtain ⟨hxS, rfl⟩ := Finset.mem_filter.mp hmem; exact Finset.mem_filter.mpr ⟨hxS, rfl⟩
        · intro _ _ _ _ h; exact (Prod.mk.inj h).1
        · intro ⟨e, q'⟩ hx; obtain ⟨hxS, rfl⟩ := Finset.mem_filter.mp hx
          exact ⟨e, Finset.mem_image.mpr ⟨(e, q'), Finset.mem_filter.mpr ⟨hxS, rfl⟩, rfl⟩, rfl⟩
        · intro _ _; rfl
      rw [hpart, heval v c d]
    exact eq_zero_of_sum_qCommCoeff_eq_zero hγ_eval p hp
  intro ⟨e₀, p₀⟩ hx₀
  let Ef : Finset (ι →₀ ℕ) := (S.filter fun x ↦ x.2 = p₀).image Prod.fst
  have hdeg_f : ∀ e ∈ Ef, ∀ i : ι, e i < Fintype.card F := by
    intro e he i; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he
    exact hdeg x (Finset.mem_filter.mp hx).1 i
  exact coeff_eq_zero_of_sum_prod_pow_eq_zero (fun e ↦ α (e, p₀)) hdeg_f
    (hfiber_zero p₀ (Finset.mem_image_of_mem Prod.snd hx₀)) e₀
    (Finset.mem_image.mpr ⟨(e₀, p₀), Finset.mem_filter.mpr ⟨hx₀, rfl⟩, rfl⟩)

private theorem ut2_sum_apply {α F : Type*} [CommRing F] (s : Finset α) (f : α → UT 2 F)
    (i j : Fin 2) : (∑ x ∈ s, f x).1 i j = ∑ x ∈ s, (f x).1 i j := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Subalgebra.coe_add, Matrix.add_apply, ih]

/-- Linear independence of `qCommOfParam F` modulo `NonUnitalAlgebra.ordinaryTIdeal F (UT 2 F) ℕ`.
-/
theorem linearIndependent_qCommOfParam_mod_ordinaryTIdeal (F : Type*) [Field F] [Fintype F] :
    LinearIndependent F
      ((NonUnitalAlgebra.ordinaryTIdeal F (UT 2 F) ℕ).mkQ ∘ qCommOfParam F) := by
  classical
  rw [linearIndependent_iff']; intro s g hg
  have hmk : (NonUnitalAlgebra.ordinaryTIdeal F (UT 2 F) ℕ).mkQ
      (∑ p ∈ s, g p • qCommOfParam F p) = 0 := by simpa [map_sum, map_smul] using hg
  have hsat : NonUnitalAlgebra.SatisfiesPoly F (UT 2 F) (∑ p ∈ s, g p • qCommOfParam F p) := by
    rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      NonUnitalAlgebra.mem_ordinaryTIdeal_iff] at hmk
  refine eq_zero_of_sum_qCommCoeff_eq_zero fun c d ↦ ?_
  have hmat := hsat (fun i ↦ ut2TestMat F 0 (c i) (d i)); rw [map_sum] at hmat
  have h01 := congrArg (fun M : UT 2 F ↦ M.1 0 1) hmat
  rw [ut2_sum_apply] at h01; simpa [eval_qCommOfParam_ut2, Matrix.single] using h01

/-- `qCommOfParam F` is injective on `QCommParam F`. -/
theorem qCommOfParam_injective (F : Type*) [Field F] [Fintype F] :
    Function.Injective (qCommOfParam F) :=
  Function.Injective.of_comp (linearIndependent_qCommOfParam_mod_ordinaryTIdeal F).injective

/-- The candidate quotient-basis set in `NonUnitalFreeAlgebra F ℕ` of all polynomials
$y_0^{r_0} \cdots y_{m-1}^{r_{m-1}} p^\theta$ with $0 \le r_i < |F|$, `IsOrderedQCommutator F p`,
$\theta \in \{0, 1\}$, and $\sum_i r_i + \theta \ge 1$. -/
def ut2OrdinaryBasisSet (F : Type*) [Field F] [Fintype F] : Set (NonUnitalFreeAlgebra F ℕ) :=
  {f | ∃ (r : List ℕ) (p : NonUnitalFreeAlgebra F ℕ) (θ : ℕ),
    (∀ e ∈ r, e < Fintype.card F) ∧ IsOrderedQCommutator F p ∧ (θ = 0 ∨ θ = 1) ∧
    1 ≤ r.sum + θ ∧ f = fromFreeAlgebra (yPrefixPoly F id r * optFactor p θ)}

/-- Definitional formula for `ut2OrdinaryBasisSet`. -/
theorem ut2OrdinaryBasisSet_def (F : Type*) [Field F] [Fintype F] :
    ut2OrdinaryBasisSet F =
      {f | ∃ (r : List ℕ) (p : NonUnitalFreeAlgebra F ℕ) (θ : ℕ),
        (∀ e ∈ r, e < Fintype.card F) ∧ IsOrderedQCommutator F p ∧ (θ = 0 ∨ θ = 1) ∧
        1 ≤ r.sum + θ ∧ f = fromFreeAlgebra (yPrefixPoly F id r * optFactor p θ)} := rfl

/-- Canonical duplicate-free parameter type indexing `ut2OrdinaryBasisSet F`. -/
abbrev UT2OrdinaryParam (F : Type*) [Field F] [Fintype F] : Type :=
  BoundedNonemptyExp (Fintype.card F) ⊕
    ({e : ℕ →₀ ℕ // ∀ i : ℕ, e i < Fintype.card F} × QCommParam F)

/-- Unital prefix monomial $\prod_{i \in \mathrm{sort}(\mathrm{supp}(e))} y_i^{e(i)}$ in
`FreeAlgebra F ℕ` attached to `e : ℕ →₀ ℕ`. -/
noncomputable def sortedExpFreePoly (F : Type*) [CommRing F] (e : ℕ →₀ ℕ) : FreeAlgebra F ℕ :=
  ((e.support.sort (· ≤ ·)).map fun i ↦ FreeAlgebra.ι F i ^ e i).prod

/-- Definitional formula for `sortedExpFreePoly`. -/
theorem sortedExpFreePoly_def (F : Type*) [CommRing F] (e : ℕ →₀ ℕ) :
    sortedExpFreePoly F e =
      ((e.support.sort (· ≤ ·)).map fun i ↦ FreeAlgebra.ι F i ^ e i).prod := rfl

@[simp, grind =]
theorem sortedExpFreePoly_zero (F : Type*) [CommRing F] :
    sortedExpFreePoly F 0 = 1 := by
  simp [sortedExpFreePoly_def]

private noncomputable def prefixListOfFinsupp (e : ℕ →₀ ℕ) : List ℕ :=
  (List.range (e.support.sup id + 1)).map e

private theorem prefixListOfFinsupp_bounds {q : ℕ} {e : ℕ →₀ ℕ} (he : ∀ i, e i < q) :
    ∀ x ∈ prefixListOfFinsupp e, x < q := by
  intro x hx; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; exact he i

private theorem prefixListOfFinsupp_sum_pos {e : ℕ →₀ ℕ} (hne : e ≠ 0) :
    1 ≤ (prefixListOfFinsupp e).sum := by
  obtain ⟨i₀, hi₀⟩ := Finsupp.support_nonempty_iff.mpr hne
  have hi₀_mem : i₀ ∈ List.range (e.support.sup id + 1) :=
    List.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi₀))
  exact le_trans (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi₀))
    (List.le_sum_of_mem (List.mem_map_of_mem hi₀_mem))

private noncomputable def finsuppOfPrefixList (r : List ℕ) : ℕ →₀ ℕ :=
  finsuppOfPairs ((List.range r.length).zip r)

private theorem finsuppOfPrefixList_apply (r : List ℕ) (i : ℕ) :
    finsuppOfPrefixList r i = if hi : i < r.length then r[i] else 0 := by
  have hfst : ((List.range r.length).zip r).map Prod.fst = List.range r.length :=
    zip_map_fst_eq (by simp)
  have hnd : (((List.range r.length).zip r).map Prod.fst).Nodup := by
    rw [hfst]; exact List.nodup_range
  split_ifs with hi
  · exact finsuppOfPairs_apply_of_mem hnd (i, r[i])
      (List.mem_iff_getElem.mpr ⟨i, by simp [hi], by simp⟩)
  · refine finsuppOfPairs_apply_of_notMem ?_; rw [hfst]; exact List.mem_range.not.mpr hi

private theorem finsuppOfPrefixList_prefixListOfFinsupp (e : ℕ →₀ ℕ) :
    finsuppOfPrefixList (prefixListOfFinsupp e) = e := by
  ext i; rw [finsuppOfPrefixList_apply]
  split_ifs with hi
  · simp [prefixListOfFinsupp]
  · simp only [prefixListOfFinsupp, List.length_map, List.length_range, not_lt] at hi
    have hnot : i ∉ e.support := fun hmem ↦
      not_lt_of_ge hi (Nat.lt_succ_of_le (Finset.le_sup (f := id) hmem))
    exact (Finsupp.notMem_support_iff.mp hnot).symm

private theorem list_prod_map_eq_filter {α M : Type*} [Monoid M] (l : List α) (p : α → Bool)
    (f : α → M) (h1 : ∀ a ∈ l, p a = false → f a = 1) :
    (l.map f).prod = ((l.filter p).map f).prod := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.map_cons, List.prod_cons, List.filter_cons]
    cases hpa : p a
    · rw [h1 a List.mem_cons_self hpa, one_mul]
      exact ih fun b hb ↦ h1 b (List.mem_cons_of_mem _ hb)
    · simp only [↓reduceIte, List.map_cons, List.prod_cons]
      rw [ih fun b hb ↦ h1 b (List.mem_cons_of_mem _ hb)]

private theorem yPrefixPoly_eq_sortedExpFreePoly (F : Type*) [CommRing F] (r : List ℕ) :
    yPrefixPoly F id r = sortedExpFreePoly F (finsuppOfPrefixList r) := by
  let e := finsuppOfPrefixList r
  have hzip : ((r.zipIdx).map fun ⟨k, i⟩ ↦ FreeAlgebra.ι F (id i) ^ k) =
      (List.range r.length).map fun i ↦ FreeAlgebra.ι F i ^ e i := by
    apply List.ext_getElem (by simp); intro i _ hi₂
    have hir : i < r.length := by simpa using hi₂
    simp [e, finsuppOfPrefixList_apply, hir]
  rw [yPrefixPoly_def, hzip,
    list_prod_map_eq_filter (List.range r.length) (fun i ↦ decide (i ∈ e.support))
      (fun i ↦ FreeAlgebra.ι F i ^ e i) fun i _ hfalse ↦ by
        simp [Finsupp.notMem_support_iff.mp (of_decide_eq_false hfalse)]]
  have hfilt_eq : (List.range r.length).filter (fun i ↦ decide (i ∈ e.support)) =
      e.support.sort (· ≤ ·) := by
    have hsort1 : ((List.range r.length).filter (fun i ↦ decide (i ∈ e.support))).SortedLT :=
      ((List.sortedLT_range r.length).pairwise.sublist List.filter_sublist).sortedLT
    refine hsort1.eq_of_mem_iff (Finset.sortedLT_sort e.support) fun i ↦ ?_
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, Finset.mem_sort,
      and_iff_right_iff_imp]
    intro hi_supp; by_contra hge
    exact Finsupp.mem_support_iff.mp hi_supp (by simp [e, finsuppOfPrefixList_apply, hge])
  rw [hfilt_eq]; rfl

/-- `toFreeAlgebra` sends `boundedExpMonomial F e` to `sortedExpFreePoly F e.1`. -/
theorem toFreeAlgebra_boundedExpMonomial (F : Type*) [CommRing F] {q : ℕ}
    (e : BoundedNonemptyExp q) :
    toFreeAlgebra (boundedExpMonomial F e) = sortedExpFreePoly F e.1 := by
  let is := e.1.support.sort (· ≤ ·)
  have hne : is ≠ [] := fun hemp ↦ e.ne_zero <| Finsupp.support_eq_empty.mp <|
    Finset.card_eq_zero.mp (by simpa [is, Finset.length_sort] using congrArg List.length hemp)
  have hpos : ∀ r ∈ is.map e.1, 1 ≤ r := fun r hr ↦ by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
    exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp ((Finset.mem_sort _).mp hi))
  rw [toFreeAlgebra_def, boundedExpMonomial_def,
    eval_orderedCommMonomial (FreeAlgebra.ι F) hne (List.length_map _).symm hpos]
  have hzip : List.zipWith (fun i r ↦ FreeAlgebra.ι F i ^ r) is (is.map e.1) =
      is.map (fun i ↦ FreeAlgebra.ι F i ^ e.1 i) := by
    clear hne hpos; induction is with | nil => rfl | cons a as ih => simp [ih]
  rw [hzip]; rfl

/-- Polynomial in `NonUnitalFreeAlgebra F ℕ` attached to `param : UT2OrdinaryParam F`. -/
noncomputable def ut2OrdinaryOfParam (F : Type*) [Field F] [Fintype F] :
    UT2OrdinaryParam F → NonUnitalFreeAlgebra F ℕ
  | .inl e => boundedExpMonomial F e
  | .inr (e, p) => fromFreeAlgebra (sortedExpFreePoly F e.1 * toFreeAlgebra (qCommOfParam F p))

/-- Definitional formula for `ut2OrdinaryOfParam`. -/
theorem ut2OrdinaryOfParam_def (F : Type*) [Field F] [Fintype F] (x : UT2OrdinaryParam F) :
    ut2OrdinaryOfParam F x = match x with
      | .inl e => boundedExpMonomial F e
      | .inr (e, p) =>
          fromFreeAlgebra (sortedExpFreePoly F e.1 * toFreeAlgebra (qCommOfParam F p)) := rfl

/-- The range of `ut2OrdinaryOfParam F` equals `ut2OrdinaryBasisSet F`. -/
@[simp]
theorem range_ut2OrdinaryOfParam (F : Type*) [Field F] [Fintype F] :
    Set.range (ut2OrdinaryOfParam F) = ut2OrdinaryBasisSet F := by
  ext f; rw [ut2OrdinaryBasisSet_def, Set.mem_ofPred_eq]; refine ⟨?_, ?_⟩
  · rintro ⟨e | ⟨e, p⟩, rfl⟩
    · refine ⟨prefixListOfFinsupp e.1, frobDiff F (NonUnitalFreeAlgebra.of 0), 0,
        prefixListOfFinsupp_bounds e.2.2, isOrderedQCommutator_frobDiff_of F 0, Or.inl rfl,
        by simpa using prefixListOfFinsupp_sum_pos e.2.1, ?_⟩
      rw [ut2OrdinaryOfParam_def, optFactor_zero, mul_one, yPrefixPoly_eq_sortedExpFreePoly,
        finsuppOfPrefixList_prefixListOfFinsupp, ← toFreeAlgebra_boundedExpMonomial,
        fromFreeAlgebra_toFreeAlgebra]
    · refine ⟨prefixListOfFinsupp e.1, qCommOfParam F p, 1,
        prefixListOfFinsupp_bounds e.2, ?_, Or.inr rfl, by omega, ?_⟩
      · change qCommOfParam F p ∈ {q | IsOrderedQCommutator F q}
        rw [← range_qCommOfParam]; exact ⟨p, rfl⟩
      · rw [ut2OrdinaryOfParam_def, optFactor_one, yPrefixPoly_eq_sortedExpFreePoly,
          finsuppOfPrefixList_prefixListOfFinsupp]
  · rintro ⟨r, p, θ, hr_lt, hp, rfl | rfl, hpos, rfl⟩
    · let e₀ := finsuppOfPrefixList r
      have he₀_lt : ∀ i : ℕ, e₀ i < Fintype.card F := fun i ↦ by
        simp only [e₀, finsuppOfPrefixList_apply]
        split_ifs with hi
        · exact hr_lt _ (List.getElem_mem hi)
        · exact Fintype.card_pos
      have he₀_ne : e₀ ≠ 0 := fun hz ↦ by
        have hzero : ∀ x ∈ r, x = 0 := fun x hx ↦ by
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
          have hval : e₀ k = r[k] := by simp [e₀, finsuppOfPrefixList_apply, hk]
          rw [hz] at hval; exact hval.symm
        have := List.sum_eq_zero hzero; omega
      refine ⟨.inl ⟨e₀, he₀_ne, he₀_lt⟩, ?_⟩
      rw [ut2OrdinaryOfParam_def, optFactor_zero, mul_one, yPrefixPoly_eq_sortedExpFreePoly,
        ← toFreeAlgebra_boundedExpMonomial F ⟨e₀, he₀_ne, he₀_lt⟩, fromFreeAlgebra_toFreeAlgebra]
    · obtain ⟨qparam, rfl⟩ : p ∈ Set.range (qCommOfParam F) := by rwa [range_qCommOfParam]
      refine ⟨.inr (⟨finsuppOfPrefixList r, fun i ↦ by
        simp only [finsuppOfPrefixList_apply]
        split_ifs with hi
        · exact hr_lt _ (List.getElem_mem hi)
        · exact Fintype.card_pos⟩, qparam), ?_⟩
      rw [ut2OrdinaryOfParam_def, optFactor_one, yPrefixPoly_eq_sortedExpFreePoly]

private theorem ut2TestMat_pow_mul_e01 {F : Type*} [CommRing F] (a c d : F) (k : ℕ) (γ : F) :
    ut2TestMat F a c d ^ k * (γ • elemMat F 0 1 (by decide)) =
      (a ^ k * γ) • elemMat F 0 1 (by decide) := by
  have h1 : ∀ β : F, ut2TestMat F a c d * (β • elemMat F 0 1 (by decide)) =
      (a * β) • elemMat F 0 1 (by decide) := fun β ↦ by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [ut2TestMat_def, Matrix.mul_apply, Matrix.single]; ring
  induction k generalizing γ with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, ih, h1, pow_succ', mul_assoc]

private theorem lift_sortedExpFreePoly_mul_e01 {F : Type*} [CommRing F] (a c d : ℕ → F)
    (e : ℕ →₀ ℕ) (γ : F) :
    FreeAlgebra.lift F (fun i ↦ ut2TestMat F (a i) (c i) (d i)) (sortedExpFreePoly F e) *
      (γ • elemMat F 0 1 (by decide)) =
      (e.prod (fun i k ↦ a i ^ k) * γ) • elemMat F 0 1 (by decide) := by
  rw [sortedExpFreePoly, map_list_prod, List.map_map]
  have hlist : ∀ (is : List ℕ) (γ₀ : F),
      (is.map (FreeAlgebra.lift F (fun i ↦ ut2TestMat F (a i) (c i) (d i)) ∘
        fun i ↦ FreeAlgebra.ι F i ^ e i)).prod * (γ₀ • elemMat F 0 1 (by decide)) =
      ((is.map fun i ↦ a i ^ e i).prod * γ₀) • elemMat F 0 1 (by decide) := by
    intro is; induction is with
    | nil => intro γ₀; simp
    | cons i tl ih =>
      intro γ₀; simp only [List.map_cons, List.prod_cons, Function.comp_apply, map_pow,
        FreeAlgebra.lift_ι_apply, mul_assoc, ih, ut2TestMat_pow_mul_e01]
  rw [hlist]
  have hprod : ((e.support.sort (· ≤ ·)).map fun i ↦ a i ^ e i).prod =
      e.prod (fun i k ↦ a i ^ k) := by
    rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.sort_eq]; rfl
  rw [hprod]

private theorem eval_ut2OrdinaryOfParam_inr {F : Type*} [Field F] [Fintype F]
    (a c d : ℕ → F) (e : {e : ℕ →₀ ℕ // ∀ i : ℕ, e i < Fintype.card F}) (p : QCommParam F) :
    NonUnitalFreeAlgebra.eval (fun i ↦ ut2TestMat F (a i) (c i) (d i))
      (ut2OrdinaryOfParam F (.inr (e, p))) =
      (e.1.prod (fun i k ↦ a i ^ k) * qCommCoeff F c d p) • elemMat F 0 1 (by decide) := by
  let v := fun i ↦ ut2TestMat F (a i) (c i) (d i)
  have hw0 : FreeAlgebra.wordCoeff (sortedExpFreePoly F e.1 * toFreeAlgebra (qCommOfParam F p)) 1 =
      0 := by rw [wordCoeff_mul_one, wordCoeff_toFreeAlgebra_one, mul_zero]
  rw [ut2OrdinaryOfParam_def, ← lift_toFreeAlgebra v, toFreeAlgebra_fromFreeAlgebra hw0, map_mul,
    lift_toFreeAlgebra, eval_qCommOfParam_ut2, lift_sortedExpFreePoly_mul_e01]

private theorem eq_zero_of_injOn_prod_qCommCoeff {F α ι : Type*} [Field F] [Fintype F]
    {T : Finset α} {key : α → (ι →₀ ℕ) × QCommParam F} {γ : α → F}
    (hinj : Set.InjOn key ↑T) (hdeg : ∀ a ∈ T, ∀ i : ι, (key a).1 i < Fintype.card F)
    (heval : ∀ (v : ι → F) (c d : ℕ → F),
      ∑ a ∈ T, γ a * (key a).1.prod (fun i k ↦ v i ^ k) * qCommCoeff F c d (key a).2 = 0) :
    ∀ a ∈ T, γ a = 0 := by
  classical
  let β : ((ι →₀ ℕ) × QCommParam F) → F :=
    fun z ↦ if h : ∃ a ∈ T, key a = z then γ h.choose else 0
  have hbeta : ∀ a ∈ T, β (key a) = γ a := fun a ha ↦ by
    have hex : ∃ b ∈ T, key b = key a := ⟨a, ha, rfl⟩
    simp only [β, dite_eq_left hex]; rw [hinj hex.choose_spec.1 ha hex.choose_spec.2]
  have hdeg' : ∀ z ∈ T.image key, ∀ i : ι, z.1 i < Fintype.card F := by
    intro z hz i; obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hz; exact hdeg b hb i
  have heval' : ∀ (v : ι → F) (c d : ℕ → F),
      ∑ z ∈ T.image key, β z * z.1.prod (fun i k ↦ v i ^ k) * qCommCoeff F c d z.2 = 0 :=
    fun v c d ↦ by
      rw [Finset.sum_image hinj, Finset.sum_congr rfl fun b hb ↦ by rw [hbeta b hb], heval v c d]
  intro a ha; rw [← hbeta a ha]
  exact eq_zero_of_sum_prod_qCommCoeff_eq_zero β hdeg' heval' (key a) (Finset.mem_image_of_mem _ ha)

/-- **Linear independence of `ut2OrdinaryOfParam F` modulo `ordinaryTIdeal F (UT 2 F) ℕ`**:
proved completely from first principles via diagonal and $2 \times 2$ `ut2TestMat` evaluations. -/
theorem linearIndependent_ut2OrdinaryOfParam_mod_ordinaryTIdeal
    (F : Type*) [Field F] [Fintype F] :
    LinearIndependent F
      ((NonUnitalAlgebra.ordinaryTIdeal F (UT 2 F) ℕ).mkQ ∘ ut2OrdinaryOfParam F) := by
  classical
  rw [linearIndependent_iff']; intro s g hg
  have hmk : (NonUnitalAlgebra.ordinaryTIdeal F (UT 2 F) ℕ).mkQ
      (∑ x ∈ s, g x • ut2OrdinaryOfParam F x) = 0 := by simpa [map_sum, map_smul] using hg
  have hsat : NonUnitalAlgebra.SatisfiesPoly F (UT 2 F)
      (∑ x ∈ s, g x • ut2OrdinaryOfParam F x) := by
    rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      NonUnitalAlgebra.mem_ordinaryTIdeal_iff] at hmk
  let s₀ := s.filter fun x ↦ match x with | .inl _ => True | .inr _ => False
  have hs₀_zero : ∀ x ∈ s₀, g x = 0 := by
    let exp₀ : UT2OrdinaryParam F → (ℕ →₀ ℕ) | .inl e => e.1 | .inr _ => 0
    have hinj : Set.InjOn exp₀ ↑s₀ := by
      rintro (e₁ | _) hx₁ (e₂ | _) hx₂ h12
      · exact congrArg Sum.inl (Subtype.ext h12)
      · exact False.elim (Finset.mem_filter.mp hx₂).2
      · exact False.elim (Finset.mem_filter.mp hx₁).2
      · exact False.elim (Finset.mem_filter.mp hx₁).2
    have hdeg : ∀ x ∈ s₀, ∀ i : ℕ, exp₀ x i < Fintype.card F := by
      rintro (e | _) hx i
      · exact e.apply_lt i
      · exact False.elim (Finset.mem_filter.mp hx).2
    have heval₀ : ∀ a : ℕ → F, ∑ x ∈ s₀, g x * (exp₀ x).prod (fun i k ↦ a i ^ k) = 0 := fun a ↦ by
      have hmat := hsat (fun i ↦ ut2TestMat F (a i) 0 0); rw [map_sum] at hmat
      have h00 := congrArg (fun M : UT 2 F ↦ M.1 0 0) hmat
      rw [ut2_sum_apply, Subalgebra.coe_zero, Matrix.zero_apply] at h00
      have hv_eq : (fun i ↦ ut2TestMat F (a i) 0 0) =
          (Algebra.ofId F (UT 2 F)).toNonUnitalAlgHom ∘ a := by
        ext i r t; change (ut2TestMat F (a i) 0 0).1 r t = (Algebra.ofId F (UT 2 F) (a i)).1 r t
        rw [Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one]
        simp [ut2TestMat_def, elemMat_zero_add_one_eq_one]
      have hcongr : (∑ x ∈ s₀, g x * (exp₀ x).prod (fun i k ↦ a i ^ k)) =
          ∑ x ∈ s₀, (NonUnitalFreeAlgebra.eval (fun i ↦ ut2TestMat F (a i) 0 0)
            (g x • ut2OrdinaryOfParam F x)).1 0 0 := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_; rcases x with e | _
        · rw [map_smul, ut2OrdinaryOfParam_def, hv_eq, ← NonUnitalFreeAlgebra.comp_eval,
            NonUnitalAlgHom.comp_apply, eval_boundedExpMonomial]
          change g (.inl e) * _ = (g (.inl e) • Algebra.ofId F (UT 2 F) _).1 0 0
          rw [Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one]; simp [exp₀]
        · exact False.elim (Finset.mem_filter.mp hx).2
      rw [hcongr, Finset.sum_subset (Finset.filter_subset _ s)]
      · exact h00
      · rintro (e | ⟨e, p⟩) hxs hxnot
        · exact absurd (Finset.mem_filter.mpr ⟨hxs, trivial⟩) hxnot
        · rw [map_smul, eval_ut2OrdinaryOfParam_inr]; simp [Matrix.single]
    exact eq_zero_of_injOn_prod_pow hinj hdeg heval₀
  let s₁ := s.filter fun x ↦ match x with | .inl _ => False | .inr _ => True
  have hs₁_zero : ∀ x ∈ s₁, g x = 0 := by
    let key₁ : UT2OrdinaryParam F → (ℕ →₀ ℕ) × QCommParam F
      | .inl _ => (0, .inr ⟨0, [], by simp, List.sortedLT_nil, by simp⟩)
      | .inr (e, p) => (e.1, p)
    have hinj : Set.InjOn key₁ ↑s₁ := by
      rintro (_ | ⟨e₁, p₁⟩) hx₁ (_ | ⟨e₂, p₂⟩) hx₂ h12
      · exact False.elim (Finset.mem_filter.mp hx₁).2
      · exact False.elim (Finset.mem_filter.mp hx₁).2
      · exact False.elim (Finset.mem_filter.mp hx₂).2
      · exact congrArg Sum.inr (Prod.ext (Subtype.ext (Prod.mk.inj h12).1) (Prod.mk.inj h12).2)
    have hdeg : ∀ x ∈ s₁, ∀ i : ℕ, (key₁ x).1 i < Fintype.card F := by
      rintro (_ | ⟨e, _⟩) hx i
      · exact False.elim (Finset.mem_filter.mp hx).2
      · exact e.2 i
    have heval₁ : ∀ (a c d : ℕ → F),
        ∑ x ∈ s₁, g x * (key₁ x).1.prod (fun i k ↦ a i ^ k) * qCommCoeff F c d (key₁ x).2 = 0 :=
      fun a c d ↦ by
        have hmat := hsat (fun i ↦ ut2TestMat F (a i) (c i) (d i)); rw [map_sum] at hmat
        have h01 := congrArg (fun M : UT 2 F ↦ M.1 0 1) hmat
        rw [ut2_sum_apply, Subalgebra.coe_zero, Matrix.zero_apply] at h01
        have hcongr : (∑ x ∈ s₁, g x * (key₁ x).1.prod (fun i k ↦ a i ^ k) *
              qCommCoeff F c d (key₁ x).2) =
            ∑ x ∈ s₁, (NonUnitalFreeAlgebra.eval (fun i ↦ ut2TestMat F (a i) (c i) (d i))
              (g x • ut2OrdinaryOfParam F x)).1 0 1 := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_; rcases x with _ | ⟨e, p⟩
          · exact False.elim (Finset.mem_filter.mp hx).2
          · rw [map_smul, eval_ut2OrdinaryOfParam_inr]; simp [key₁, Matrix.single, mul_assoc]
        rw [hcongr, Finset.sum_subset (Finset.filter_subset _ s)]
        · exact h01
        · rintro (e | y) hxs hxnot
          · simp [hs₀_zero (.inl e) (Finset.mem_filter.mpr ⟨hxs, trivial⟩)]
          · exact absurd (Finset.mem_filter.mpr ⟨hxs, trivial⟩) hxnot
    exact eq_zero_of_injOn_prod_qCommCoeff hinj hdeg heval₁
  rintro (e | y) hxs
  · exact hs₀_zero (.inl e) (Finset.mem_filter.mpr ⟨hxs, trivial⟩)
  · exact hs₁_zero (.inr y) (Finset.mem_filter.mpr ⟨hxs, trivial⟩)

/-- `ut2OrdinaryOfParam F` is injective on `UT2OrdinaryParam F`. -/
theorem ut2OrdinaryOfParam_injective (F : Type*) [Field F] [Fintype F] :
    Function.Injective (ut2OrdinaryOfParam F) :=
  Function.Injective.of_comp (linearIndependent_ut2OrdinaryOfParam_mod_ordinaryTIdeal F).injective

/-- Canonical bijection between `UT2OrdinaryParam F` and `ut2OrdinaryBasisSet F`. -/
noncomputable def ut2OrdinaryParamEquivBasisSet (F : Type*) [Field F] [Fintype F] :
    UT2OrdinaryParam F ≃ ut2OrdinaryBasisSet F :=
  (Equiv.ofInjective _ (ut2OrdinaryOfParam_injective F)).trans
    (Set.equivOfEq (range_ut2OrdinaryOfParam F))

/-- `ut2OrdinaryBasisSet F` is `F`-linearly independent modulo
`NonUnitalAlgebra.ordinaryTIdeal F (UT 2 F) ℕ`. -/
theorem linearIndependent_ut2OrdinaryBasisSet_mod_ordinaryTIdeal
    (F : Type*) [Field F] [Fintype F] :
    LinearIndependent F
      ((NonUnitalAlgebra.ordinaryTIdeal F (UT 2 F) ℕ).mkQ ∘ Subtype.val :
        ut2OrdinaryBasisSet F → _) := by
  refine (linearIndependent_equiv' (ut2OrdinaryParamEquivBasisSet F) ?_).mp
    (linearIndependent_ut2OrdinaryOfParam_mod_ordinaryTIdeal F)
  ext x; simp [ut2OrdinaryParamEquivBasisSet]

end EvaluationAndLinearIndependence

end Papers.arxiv_2105_03359
