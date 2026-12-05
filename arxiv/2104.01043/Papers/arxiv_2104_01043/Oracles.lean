module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Titouan Carette, Yohann D'Anello, Simon
   Perdrix, "Quantum Algorithms and Oracles with the Scalable ZX-calculus", arXiv:2104.01043,
   https://arxiv.org/abs/2104.01043, DOI: https://doi.org/10.4204/EPTCS.343.10. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2104_01043.Gates
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Calculus of Oracles (§2, Lemma 4)

This module formalizes Section 2 of T. Carette, Y. D'Anello, and S. Perdrix, *Quantum Algorithms
and Oracles with the Scalable ZX-calculus* (`arXiv:2104.01043`,
`main.tex` lines 372–476 and 704–730):

- §2.1 Function arrows `V_f : |x⟩ ↦ 2^{(m-n)/4} |f(x)⟩` and **Lemma 4** (diagrammatic
  characterization of balancedness and injectivity).
- §2.2 Red matrix arrows (`𝔽₂`-linear maps `A ∈ M_{m×n}(ZMod 2)`), block laws (`rowred`,
  `colred`), the **span/cospan meta-rule** (`main.tex:420–431`), and the Hadamard rule (`ihad`,
  `main.tex:433`).
- §2.3 Yellow matrix arrows (`𝔹`-semimodule homomorphisms `A ∈ M_{m×n}(Bool)`), semimodule
  characterization, and block laws (`rowyel`, `colyel`, `main.tex:453`).
- §2.4 Quantum oracles `U_f : |x, y⟩ ↦ |x, y ⊕ f(x)⟩` and diagonal phase oracles
  `D_f : |x⟩ ↦ (-1)^{f(x)} |x⟩` (`finv`, `fc`, `fd`, `Toffoli = U_AND`, `main.tex:456–475`).

## Main definitions

- `Papers.arxiv_2104_01043.funcArrow`, `IsBalancedFn`
- `Papers.arxiv_2104_01043.toZMod2`, `linFun`, `redArrow`
- `Papers.arxiv_2104_01043.boolAndFun`, `yellowArrow`
- `Papers.arxiv_2104_01043.quantumOracle`, `diagOracle`, `diagOracleMulti`

## Main results

- `Papers.arxiv_2104_01043.isBalancedFn_iff_zState`,
  `Papers.arxiv_2104_01043.injective_iff_zMerge` (Lemma 4, `main.tex:393–403, 704–730`)
- `Papers.arxiv_2104_01043.span_eq_cospan_iff` (span/cospan meta-rule, `main.tex:420–431`)
- `Papers.arxiv_2104_01043.hadamardPow_mul_redArrow_mul_hadamardPow` (`ihad`, `main.tex:433`)
- `Papers.arxiv_2104_01043.isBoolSemiModHom_iff_existsUnique_matrix` (`main.tex:453`)
- `Papers.arxiv_2104_01043.quantumOracle_involution`,
  `Papers.arxiv_2104_01043.quantumOracle_recover_funcArrow`,
  `Papers.arxiv_2104_01043.diagOracle_from_quantumOracle` (`main.tex:458–475`)
-/

public section

namespace Papers.arxiv_2104_01043

open Matrix Finset Cslib Cslib.Quantum

/-! ### §2.1 Function arrows and Lemma 4 (`main.tex:376-405, 704-730`) -/

/-- Function arrow `V_f : |x⟩ ↦ 2^{(m - n)/4} |f(x)⟩` in `FHilb₂` (`main.tex:381`). -/
noncomputable def funcArrow {n m : ℕ} (f : BitString n → BitString m) :
    Matrix (BitString m) (BitString n) ℂ :=
  Matrix.of fun y x ↦ if y = f x then twoRpow (((m : ℝ) - n) / 4) else 0

/-- `CPM₂` interpretation of a function arrow (`main.tex:381`). -/
noncomputable def funcArrowCPM {n m : ℕ} (f : BitString n → BitString m) : CPMMap n m :=
  CPMMap.ofMatrix (funcArrow f)

theorem funcArrow_apply {n m : ℕ} (f : BitString n → BitString m)
    (y : BitString m) (x : BitString n) :
    funcArrow f y x = if y = f x then twoRpow (((m : ℝ) - n) / 4) else 0 := by
  rfl

theorem funcArrow_comp {n m p : ℕ} (g : BitString m → BitString p)
    (f : BitString n → BitString m) :
    funcArrow g * funcArrow f = funcArrow (g ∘ f) := by
  ext y x
  simp only [Matrix.mul_apply, funcArrow_apply, Function.comp_apply]
  rw [Finset.sum_eq_single (f x)]
  · simp only [↓reduceIte]
    by_cases h : y = g (f x)
    · simp only [h, ↓reduceIte, twoRpow_add]
      congr 1; ring
    · simp only [h, ↓reduceIte, zero_mul]
  · intro z _ hz; simp [hz]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem funcArrow_id (n : ℕ) : funcArrow (id : BitString n → BitString n) = 1 := by
  ext y x; simp [funcArrow_apply, Matrix.one_apply]

theorem funcArrow_tensor {n₁ m₁ n₂ m₂ : ℕ}
    (f : BitString n₁ → BitString m₁) (g : BitString n₂ → BitString m₂) :
    fhilbTensor (funcArrow f) (funcArrow g) =
      funcArrow (fun z ↦ joinBits (f (splitBits n₁ n₂ z).1) (g (splitBits n₁ n₂ z).2)) := by
  ext y x
  simp only [fhilbTensor_apply, funcArrow_apply]
  have hiff : y = joinBits (f (splitBits n₁ n₂ x).1) (g (splitBits n₁ n₂ x).2) ↔
      (splitBits m₁ m₂ y).1 = f (splitBits n₁ n₂ x).1 ∧
      (splitBits m₁ m₂ y).2 = g (splitBits n₁ n₂ x).2 := by
    constructor
    · intro hy; rw [hy]; simp only [splitBits_joinBits, and_self]
    · rintro ⟨h1, h2⟩; rw [← joinBits_splitBits y, h1, h2]
  simp only [hiff]
  by_cases h1 : (splitBits m₁ m₂ y).1 = f (splitBits n₁ n₂ x).1
  · by_cases h2 : (splitBits m₁ m₂ y).2 = g (splitBits n₁ n₂ x).2
    · simp only [h1, h2, and_self, ↓reduceIte, twoRpow_add]
      congr 1; push_cast; ring
    · simp [h1, h2]
  · simp [h1]

/-- Evaluation rule `fapply` (`main.tex:388`): `V_f * X_n(π·x) = X_m(π·f(x))` with scalar `1`. -/
theorem funcArrow_apply_xBasisState {n m : ℕ} (f : BitString n → BitString m) (x : BitString n) :
    funcArrow f * xBasisState n x = xBasisState m (f x) := by
  ext y u
  simp only [Matrix.mul_apply, funcArrow_apply, xBasisState_apply]
  rw [Finset.sum_eq_single x]
  · simp only [↓reduceIte]
    by_cases h : y = f x
    · simp only [h, ↓reduceIte, twoRpow_add]; congr 1; ring
    · simp only [h, ↓reduceIte, zero_mul]
  · intro z _ hz; simp [hz]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Erasure rule `fgerase` (`main.tex:388`): `Z_{1→0}(0)_{[m]} * V_f = Z_{1→0}(0)_{[n]}` with
scalar `1`. -/
theorem zEffect_mul_funcArrow {n m : ℕ} (f : BitString n → BitString m) :
    zEffect m 0 * funcArrow f = zEffect n 0 := by
  ext u x
  simp only [Matrix.mul_apply, zEffect_apply, funcArrow_apply, Pi.zero_apply,
    ite_self, Finset.sum_const_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
  rw [Finset.sum_eq_single (f x)]
  · simp only [↓reduceIte, twoRpow_add]; congr 1; ring
  · intro y _ hy; simp [hy]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Copy rule `fgcopy` (`main.tex:388`): `Z_{1→2}(0)_{[m]} * V_f = (V_f ⊗ V_f) * Z_{1→2}(0)_{[n]}`
with scalar `1`. -/
theorem zCopy_mul_funcArrow {n m : ℕ} (f : BitString n → BitString m) :
    zCopy m * funcArrow f = fhilbTensor (funcArrow f) (funcArrow f) * zCopy n := by
  ext y x
  simp only [Matrix.mul_apply, zCopy_apply, fhilbTensor_apply, funcArrow_apply]
  rw [Finset.sum_eq_single (f x), Finset.sum_eq_single (joinBits x x)]
  · simp only [splitBits_joinBits, and_self, ↓reduceIte]
    by_cases h : (splitBits m m y).1 = f x ∧ (splitBits m m y).2 = f x
    · rcases h with ⟨h1, h2⟩
      simp only [h1, h2, and_self, ↓reduceIte, twoRpow_add]
      congr 1; ring
    · simp only [h, ↓reduceIte, zero_mul]
      by_cases h1 : (splitBits m m y).1 = f x
      · have h2 : (splitBits m m y).2 ≠ f x := fun h2 ↦ h ⟨h1, h2⟩
        simp [h1, h2]
      · simp [h1]
  · intro z _ hz
    have hne : ¬((splitBits n n z).1 = x ∧ (splitBits n n z).2 = x) := by
      rintro ⟨h1, h2⟩; exact hz (by rw [← joinBits_splitBits z, h1, h2])
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro z _ hz; simp [hz]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- A function `f : BitString n → BitString m` is **balanced** if all fibers have the same
cardinality (`main.tex:398, 709`). -/
@[expose] def IsBalancedFn {n m : ℕ} (f : BitString n → BitString m) : Prop :=
  ∀ y₁ y₂ : BitString m,
    (Finset.univ.filter fun x ↦ f x = y₁).card = (Finset.univ.filter fun x ↦ f x = y₂).card

theorem isBalancedFn_iff_card_fiber {n m : ℕ} (f : BitString n → BitString m) :
    IsBalancedFn f ↔
      ∀ y : BitString m, ((Finset.univ.filter fun x ↦ f x = y).card : ℂ) =
        twoRpow ((n : ℝ) - m) := by
  have hsum_card : ∑ y : BitString m, (Finset.univ.filter fun x ↦ f x = y).card = 2 ^ n := by
    have h1 := Finset.card_eq_sum_card_fiberwise
      (f := f) (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
    simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using h1.symm
  constructor
  · intro hbal y
    have hconst : ∑ y' : BitString m, (Finset.univ.filter fun x ↦ f x = y').card =
        2 ^ m * (Finset.univ.filter fun x ↦ f x = y).card := by
      rw [Finset.sum_congr rfl fun y' _ ↦ hbal y' y, Finset.sum_const, Finset.card_univ]
      simp [Fintype.card_bool, Fintype.card_fin]
    have hmul : (2 : ℂ) ^ m * ((Finset.univ.filter fun x ↦ f x = y).card : ℂ) = (2 : ℂ) ^ n := by
      exact_mod_cast hconst.symm.trans hsum_card
    have h2m : (2 : ℂ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
    rw [← twoRpow_natCast m, ← twoRpow_natCast n] at hmul
    have hmul' := congrArg (twoRpow (-(m : ℝ)) * ·) hmul
    simp only [← mul_assoc, twoRpow_add, neg_add_cancel, twoRpow_zero, one_mul] at hmul'
    rw [hmul']
    congr 1; ring
  · intro h y₁ y₂
    have h12 : ((Finset.univ.filter fun x ↦ f x = y₁).card : ℂ) =
        ((Finset.univ.filter fun x ↦ f x = y₂).card : ℂ) := (h y₁).trans (h y₂).symm
    exact_mod_cast h12

/-- **Lemma 4, part 1 (`main.tex:398, 709–722`, `FHilb₂`)**: `f` is balanced if and only if
`V_f * Z_{0→1}(0)_{[n]} = 2^{(n-m)/2} Z_{0→1}(0)_{[m]}`. -/
theorem isBalancedFn_iff_zState {n m : ℕ} (f : BitString n → BitString m) :
    IsBalancedFn f ↔
      funcArrow f * zState n 0 = twoRpow (((n : ℝ) - m) / 2) • zState m 0 := by
  rw [isBalancedFn_iff_card_fiber]
  constructor
  · intro hbal
    ext y u
    simp only [Matrix.mul_apply, funcArrow_apply, zState_apply, Matrix.smul_apply,
      smul_eq_mul, Pi.zero_apply, ite_self, Finset.sum_const_zero, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero, mul_one]
    have hsum : ∑ x : BitString n,
        (if y = f x then twoRpow (((m : ℝ) - n) / 4) else 0) * twoRpow (-(n : ℝ) / 4) =
        ((Finset.univ.filter fun x ↦ f x = y).card : ℂ) *
          (twoRpow (((m : ℝ) - n) / 4) * twoRpow (-(n : ℝ) / 4)) := by
      rw [← Finset.sum_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
        nsmul_eq_mul]
      have hfil : (Finset.univ.filter fun x : BitString n ↦ y = f x) =
          (Finset.univ.filter fun x : BitString n ↦ f x = y) := by
        ext x; simp [eq_comm]
      rw [hfil, mul_assoc]
    rw [hsum, hbal y, twoRpow_add, twoRpow_add, twoRpow_add]
    congr 1; ring
  · intro heq y
    have h := congrFun (congrFun heq y) Fin.elim0
    simp only [Matrix.mul_apply, funcArrow_apply, zState_apply, Matrix.smul_apply,
      smul_eq_mul, Pi.zero_apply, ite_self, Finset.sum_const_zero, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero, mul_one] at h
    have hsum : ∑ x : BitString n,
        (if y = f x then twoRpow (((m : ℝ) - n) / 4) else 0) * twoRpow (-(n : ℝ) / 4) =
        ((Finset.univ.filter fun x ↦ f x = y).card : ℂ) *
          twoRpow (((m : ℝ) - 2 * n) / 4) := by
      rw [← Finset.sum_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
        nsmul_eq_mul, mul_assoc, twoRpow_add]
      have hfil : (Finset.univ.filter fun x : BitString n ↦ y = f x) =
          (Finset.univ.filter fun x : BitString n ↦ f x = y) := by
        ext x; simp [eq_comm]
      rw [hfil]
      congr 2; ring
    rw [hsum, twoRpow_add] at h
    have hmul := congrArg (· * twoRpow (-(((m : ℝ) - 2 * n) / 4))) h
    simp only [mul_assoc, twoRpow_add, add_neg_cancel, twoRpow_zero, mul_one] at hmul
    rw [hmul]
    congr 1; ring

/-- **Lemma 4, part 1 in `CPM₂`** (`main.tex:398, 709`): balancedness via `funcArrowCPM` and
`zState`. -/
theorem isBalancedFn_iff_zState_cpm {n m : ℕ} (f : BitString n → BitString m) :
    IsBalancedFn f ↔
      (CPMMap.ofMatrix (zState n 0)).comp (funcArrowCPM f) =
        CPMMap.ofMatrix (twoRpow (((n : ℝ) - m) / 2) • zState m 0) := by
  rw [funcArrowCPM, CPMMap.ofMatrix_comp, isBalancedFn_iff_zState]
  constructor
  · intro h; rw [h]
  · intro h
    apply CPMMap.ofMatrix_eq_ofMatrix_of_nonneg _ _ h
    · intro y u
      simp only [Matrix.mul_apply, funcArrow_apply, zState_apply, Pi.zero_apply,
        ite_self, Finset.sum_const_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
      have hterm : ∀ x : BitString n,
          ((if y = f x then twoRpow (((m : ℝ) - n) / 4) else 0) *
            twoRpow (-(n : ℝ) / 4)).im = 0 ∧
          0 ≤ ((if y = f x then twoRpow (((m : ℝ) - n) / 4) else 0) *
            twoRpow (-(n : ℝ) / 4)).re := by
        intro x
        split_ifs
        · rw [twoRpow_add]; exact twoRpow_nonneg _
        · simp
      refine ⟨by rw [Complex.im_sum]; exact Finset.sum_eq_zero fun x _ ↦ (hterm x).1,
        by rw [Complex.re_sum]; exact Finset.sum_nonneg fun x _ ↦ (hterm x).2⟩
    · intro y u
      simp only [Matrix.smul_apply, smul_eq_mul, zState_apply, Pi.zero_apply,
        ite_self, Finset.sum_const_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one,
        twoRpow_add]
      exact twoRpow_nonneg _

private theorem zMerge_funcArrow_entries {n m : ℕ} (f : BitString n → BitString m)
    (y : BitString m) (x : BitString (n + n)) :
    (zMerge m * fhilbTensor (funcArrow f) (funcArrow f)) y x =
      (if y = f (splitBits n n x).1 ∧ y = f (splitBits n n x).2
        then twoRpow ((3 * (m : ℝ) - 2 * n) / 4) else 0) ∧
    (twoRpow (((m : ℝ) - n) / 2) • (funcArrow f * zMerge n)) y x =
      (if y = f (splitBits n n x).1 ∧ (splitBits n n x).1 = (splitBits n n x).2
        then twoRpow ((3 * (m : ℝ) - 2 * n) / 4) else 0) := by
  rcases hx_s : splitBits n n x with ⟨x1, x2⟩
  constructor
  · simp only [Matrix.mul_apply, zMerge_apply, fhilbTensor_apply, funcArrow_apply, hx_s]
    rw [Finset.sum_eq_single (joinBits y y)]
    · simp only [splitBits_joinBits, and_self, ↓reduceIte]
      by_cases h1 : y = f x1
      · subst h1
        by_cases h2 : f x1 = f x2
        · simp only [h2, and_self, ↓reduceIte, twoRpow_add]
          congr 1; ring
        · simp only [h2, and_false, ↓reduceIte, mul_zero]
      · simp only [h1, false_and, ↓reduceIte, zero_mul, mul_zero]
    · intro z _ hz
      have hne : ¬((splitBits m m z).1 = y ∧ (splitBits m m z).2 = y) := by
        rintro ⟨h1, h2⟩; exact hz (by rw [← joinBits_splitBits z, h1, h2])
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, funcArrow_apply, zMerge_apply,
      hx_s]
    rw [Finset.sum_eq_single x1]
    · by_cases h1 : y = f x1
      · subst h1
        by_cases h2 : x1 = x2
        · subst h2
          simp only [and_self, ↓reduceIte, twoRpow_add]
          congr 1; ring
        · have h2' : x2 ≠ x1 := Ne.symm h2
          simp only [h2, h2', and_false, ↓reduceIte, mul_zero]
      · simp only [h1, false_and, ↓reduceIte, zero_mul, mul_zero]
    · intro z _ hz; simp [Ne.symm hz]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- **Lemma 4, part 2 (`main.tex:399, 710, 725–728`, `FHilb₂`)**: `f` is injective if and only if
`Z_{2→1}(0)_{[m]} * (V_f ⊗ V_f) = 2^{(m-n)/2} (V_f * Z_{2→1}(0)_{[n]})`. -/
theorem injective_iff_zMerge {n m : ℕ} (f : BitString n → BitString m) :
    Function.Injective f ↔
      zMerge m * fhilbTensor (funcArrow f) (funcArrow f) =
        twoRpow (((m : ℝ) - n) / 2) • (funcArrow f * zMerge n) := by
  constructor
  · intro hinj
    ext y x
    rw [(zMerge_funcArrow_entries f y x).1, (zMerge_funcArrow_entries f y x).2]
    have hiff : (y = f (splitBits n n x).1 ∧ y = f (splitBits n n x).2) ↔
        (y = f (splitBits n n x).1 ∧ (splitBits n n x).1 = (splitBits n n x).2) := by
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, hinj (h1.symm.trans h2)⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [← h2]; exact h1⟩
    simp only [hiff]
  · intro heq x1 x2 hfx
    have h := congrFun (congrFun heq (f x1)) (joinBits x1 x2)
    rw [(zMerge_funcArrow_entries f (f x1) (joinBits x1 x2)).1,
      (zMerge_funcArrow_entries f (f x1) (joinBits x1 x2)).2] at h
    simp only [splitBits_joinBits, hfx, true_and, ↓reduceIte] at h
    by_contra hne
    simp only [hne, ↓reduceIte] at h
    exact twoRpow_ne_zero _ h

/-- **Lemma 4, part 2 in `CPM₂`** (`main.tex:399, 710`): injectivity via `CPMMap`. -/
theorem injective_iff_zMerge_cpm {n m : ℕ} (f : BitString n → BitString m) :
    Function.Injective f ↔
      ((funcArrowCPM f).tensor (funcArrowCPM f)).comp (CPMMap.ofMatrix (zMerge m)) =
        (CPMMap.ofMatrix (zMerge n)).comp
          (CPMMap.ofMatrix (twoRpow (((m : ℝ) - n) / 2) • funcArrow f)) := by
  rw [funcArrowCPM, CPMMap.ofMatrix_tensor, CPMMap.ofMatrix_comp, CPMMap.ofMatrix_comp,
    Matrix.smul_mul, injective_iff_zMerge]
  constructor
  · intro h; rw [h]
  · intro h
    apply CPMMap.ofMatrix_eq_ofMatrix_of_nonneg _ _ h
    · intro y x
      rw [(zMerge_funcArrow_entries f y x).1]
      split_ifs
      · exact twoRpow_nonneg _
      · simp
    · intro y x
      rw [(zMerge_funcArrow_entries f y x).2]
      split_ifs
      · exact twoRpow_nonneg _
      · simp

/-- Balanced implies surjective (`main.tex:405`). -/
theorem IsBalancedFn.surjective {n m : ℕ} {f : BitString n → BitString m}
    (h : IsBalancedFn f) : Function.Surjective f := by
  intro y
  have hc := (isBalancedFn_iff_card_fiber f).mp h y
  have hpos : 0 < (Finset.univ.filter fun x ↦ f x = y).card := by
    by_contra h0
    have hzero : (Finset.univ.filter fun x ↦ f x = y).card = 0 := by omega
    rw [hzero, Nat.cast_zero] at hc
    exact twoRpow_ne_zero _ hc.symm
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
  exact ⟨x, (Finset.mem_filter.mp hx).2⟩

/-- Converse counterexample (`main.tex:405`): `AND : 2² → 2¹` is surjective but not balanced. -/
theorem exists_surjective_not_isBalanced :
    ∃ f : BitString 2 → BitString 1, Function.Surjective f ∧ ¬IsBalancedFn f := by
  let f : BitString 2 → BitString 1 := fun x _ ↦ x 0 && x 1
  refine ⟨f, ?_, ?_⟩
  · intro y
    cases hy : y 0
    · refine ⟨fun _ ↦ false, funext fun i ↦ by rw [Fin.eq_zero i, hy]; rfl⟩
    · refine ⟨fun _ ↦ true, funext fun i ↦ by rw [Fin.eq_zero i, hy]; rfl⟩
  · intro hbal
    have h := hbal (fun _ ↦ false) (fun _ ↦ true)
    have h1 : (Finset.univ.filter fun x : BitString 2 ↦ f x = fun _ ↦ true).card = 1 := by
      have : (Finset.univ.filter fun x : BitString 2 ↦ f x = fun _ ↦ true) = {fun _ ↦ true} := by
        ext x
        simp only [f, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          funext_iff, Fin.forall_fin_one, Fin.forall_fin_two, Bool.and_eq_true]
      rw [this, Finset.card_singleton]
    have h0 : 2 ≤ (Finset.univ.filter fun x : BitString 2 ↦ f x = fun _ ↦ false).card := by
      have hsub : ({(fun _ ↦ false), (fun i : Fin 2 ↦ decide (i = 0))} : Finset (BitString 2)) ⊆
          (Finset.univ.filter fun x : BitString 2 ↦ f x = fun _ ↦ false) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;>
          simp [f, Finset.mem_filter, funext_iff]
      have hne : (fun _ : Fin 2 ↦ false) ≠ (fun i : Fin 2 ↦ decide (i = 0)) := by
        intro heq; have := congrFun heq 0; simp at this
      calc 2 = ({(fun _ : Fin 2 ↦ false), (fun i : Fin 2 ↦ decide (i = 0))} : Finset _).card := by
            rw [Finset.card_pair hne]
        _ ≤ _ := Finset.card_le_card hsub
    omega

/-! ### §2.2 Red matrix arrows, Span/Cospan meta-rule, and Hadamard rule (`main.tex:407-434`) -/

/-- Canonical equivalence `Bool ≃ ZMod 2` sending `false ↦ 0` and `true ↦ 1`. -/
@[expose] def boolEquivZMod2 : Bool ≃ ZMod 2 where
  toFun b := if b then 1 else 0
  invFun z := decide (z = 1)
  left_inv b := by cases b <;> rfl
  right_inv z := by fin_cases z <;> rfl

theorem boolEquivZMod2_apply (b : Bool) : boolEquivZMod2 b = if b then 1 else 0 := by rfl

theorem boolEquivZMod2_symm_apply (z : ZMod 2) :
    boolEquivZMod2.symm z = decide (z = 1) := by rfl

theorem boolEquivZMod2_xor (a b : Bool) :
    boolEquivZMod2 (a ^^ b) = boolEquivZMod2 a + boolEquivZMod2 b := by
  cases a <;> cases b <;> decide

theorem boolEquivZMod2_and (a b : Bool) :
    boolEquivZMod2 (a && b) = boolEquivZMod2 a * boolEquivZMod2 b := by
  cases a <;> cases b <;> decide

/-- Canonical equivalence `BitString n ≃ (Fin n → ZMod 2)`. -/
@[expose] def toZMod2 (n : ℕ) : BitString n ≃ (Fin n → ZMod 2) :=
  Equiv.arrowCongr (Equiv.refl (Fin n)) boolEquivZMod2

theorem toZMod2_apply {n : ℕ} (x : BitString n) (i : Fin n) :
    toZMod2 n x i = boolEquivZMod2 (x i) := by rfl

theorem toZMod2_xor {n : ℕ} (x y : BitString n) :
    toZMod2 n (fun j ↦ x j ^^ y j) = toZMod2 n x + toZMod2 n y := by
  funext j; exact boolEquivZMod2_xor (x j) (y j)

theorem toZMod2_zero (n : ℕ) : toZMod2 n (fun _ ↦ false) = 0 := by
  funext j; rfl

theorem bitInnerSign_eq_zmod2_dotProduct {k : ℕ} (y x : BitString k) :
    bitInnerSign y x = if (toZMod2 k y ⬝ᵥ toZMod2 k x : ZMod 2) = 1 then (-1 : ℂ) else 1 := by
  rw [bitInnerSign_apply]
  have hstep : ∀ (a b : Bool) (r : ZMod 2),
      (if a && b then (-1 : ℂ) else 1) * (if r = 1 then (-1 : ℂ) else 1) =
        if boolEquivZMod2 a * boolEquivZMod2 b + r = 1 then (-1 : ℂ) else 1 := by
    have h01 : (0 : ZMod 2) ≠ 1 := by decide
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    have hz : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    intro a b r
    cases a <;> cases b <;> rcases hz r with rfl | rfl <;>
      simp [boolEquivZMod2, h01, h11]
  have h : ∀ (s : Finset (Fin k)),
      (∏ j ∈ s, if y j && x j then (-1 : ℂ) else 1) =
        if (∑ j ∈ s, boolEquivZMod2 (y j) * boolEquivZMod2 (x j) : ZMod 2) = 1
          then (-1 : ℂ) else 1 := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih]
      exact hstep (y a) (x a) _
  exact h Finset.univ

/-- The `𝔽₂`-linear map `BitString n → BitString m` induced by
`A : Matrix (Fin m) (Fin n) (ZMod 2)`. -/
def linFun {n m : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2)) (x : BitString n) : BitString m :=
  (toZMod2 m).symm (A *ᵥ toZMod2 n x)

theorem toZMod2_linFun {n m : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2)) (x : BitString n) :
    toZMod2 m (linFun A x) = A *ᵥ toZMod2 n x :=
  (toZMod2 m).apply_symm_apply _

theorem linFun_zero {n m : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2)) :
    linFun A (fun _ ↦ false) = fun _ ↦ false := by
  apply (toZMod2 m).injective
  rw [toZMod2_linFun, toZMod2_zero, toZMod2_zero, Matrix.mulVec_zero]

theorem linFun_xor {n m : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2)) (x y : BitString n) :
    linFun A (fun j ↦ x j ^^ y j) = fun i ↦ linFun A x i ^^ linFun A y i := by
  apply (toZMod2 m).injective
  rw [toZMod2_linFun, toZMod2_xor, Matrix.mulVec_add, toZMod2_xor, toZMod2_linFun, toZMod2_linFun]

/-- Red matrix arrow `V_A` for `A ∈ M_{m×n}(𝔽₂)` (`main.tex:409`). -/
noncomputable def redArrow {n m : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2)) :
    Matrix (BitString m) (BitString n) ℂ :=
  funcArrow (linFun A)

/-- Characterization of `redArrow A` as the function arrow of `linFun A`. -/
theorem redArrow_eq {n m : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2)) :
    redArrow A = funcArrow (linFun A) := by
  rfl

/-- `CPM₂` interpretation of a red matrix arrow (`main.tex:409`). -/
noncomputable def redArrowCPM {n m : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2)) : CPMMap n m :=
  funcArrowCPM (linFun A)

theorem redArrow_mul {n m p : ℕ} (B : Matrix (Fin p) (Fin m) (ZMod 2))
    (A : Matrix (Fin m) (Fin n) (ZMod 2)) :
    redArrow B * redArrow A = redArrow (B * A) := by
  rw [redArrow, redArrow, funcArrow_comp]
  congr 1; funext x
  apply (toZMod2 p).injective
  simp [toZMod2_linFun, Matrix.mulVec_mulVec]

/-- Linearity rule `Arcoerase` (`main.tex:409`): `V_A * X_n(0) = X_m(0)`. -/
theorem redArrow_apply_zero {n m : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2)) :
    redArrow A * xBasisState n (fun _ ↦ false) = xBasisState m (fun _ ↦ false) := by
  rw [redArrow, funcArrow_apply_xBasisState, linFun_zero]

/-- Linearity rule `Arcocopy` (`main.tex:409`): `V_A * X_{2→1}(0) = X_{2→1}(0) * (V_A ⊗ V_A)`. -/
theorem redArrow_mul_xXor {n m : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2)) :
    redArrow A * xXor n = xXor m * fhilbTensor (redArrow A) (redArrow A) := by
  ext y x
  simp only [Matrix.mul_apply, redArrow, funcArrow_apply, xXor_apply, fhilbTensor_apply]
  rcases hx_s : splitBits n n x with ⟨x1, x2⟩
  rw [Finset.sum_eq_single (fun j ↦ x1 j ^^ x2 j),
    Finset.sum_eq_single (joinBits (linFun A x1) (linFun A x2))]
  · simp only [splitBits_joinBits, ↓reduceIte, linFun_xor]
    by_cases h : y = fun j ↦ linFun A x1 j ^^ linFun A x2 j
    · simp only [h, ↓reduceIte, twoRpow_add]
      congr 1; ring
    · simp only [h, ↓reduceIte, zero_mul]
  · intro z _ hz
    have hne : ¬((splitBits m m z).1 = linFun A x1 ∧ (splitBits m m z).2 = linFun A x2) := by
      rintro ⟨h1, h2⟩; exact hz (by rw [← joinBits_splitBits z, h1, h2])
    by_cases h1 : (splitBits m m z).1 = linFun A x1
    · have h2 : (splitBits m m z).2 ≠ linFun A x2 := fun h2 ↦ hne ⟨h1, h2⟩
      simp [h1, h2]
    · simp [h1]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro u _ hu; simp [hu]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Vertical block concatenation of matrices on `Fin` indices (`[A₁; A₂]`). -/
def stackRows {m₁ m₂ n : ℕ} {R : Type*}
    (A₁ : Matrix (Fin m₁) (Fin n) R) (A₂ : Matrix (Fin m₂) (Fin n) R) :
    Matrix (Fin (m₁ + m₂)) (Fin n) R :=
  Matrix.of fun i j ↦ Fin.addCases (fun i₁ ↦ A₁ i₁ j) (fun i₂ ↦ A₂ i₂ j) i

/-- Horizontal block concatenation of matrices on `Fin` indices (`[A₁ A₂]`). -/
def stackCols {m n₁ n₂ : ℕ} {R : Type*}
    (A₁ : Matrix (Fin m) (Fin n₁) R) (A₂ : Matrix (Fin m) (Fin n₂) R) :
    Matrix (Fin m) (Fin (n₁ + n₂)) R :=
  Matrix.of fun i j ↦ Fin.addCases (fun j₁ ↦ A₁ i j₁) (fun j₂ ↦ A₂ i j₂) j

/-- Row block rule `rowred` (`main.tex:414`): stacking rows `[A₁; A₂]` splits via `zCopy`. -/
theorem redArrow_stackRows {m₁ m₂ n : ℕ}
    (A₁ : Matrix (Fin m₁) (Fin n) (ZMod 2)) (A₂ : Matrix (Fin m₂) (Fin n) (ZMod 2)) :
    redArrow (stackRows A₁ A₂) = fhilbTensor (redArrow A₁) (redArrow A₂) * zCopy n := by
  have hlin : ∀ x : BitString n,
      linFun (stackRows A₁ A₂) x = joinBits (linFun A₁ x) (linFun A₂ x) := by
    intro x
    apply (toZMod2 (m₁ + m₂)).injective
    funext i
    rw [toZMod2_linFun]
    simp only [toZMod2, Equiv.arrowCongr_apply, Equiv.refl_symm, Equiv.refl_apply,
      Function.comp_apply, mulVec, dotProduct, stackRows, Matrix.of_apply]
    by_cases h : i.val < m₁
    · have hi : i = Fin.castAdd m₂ ⟨i.val, h⟩ := by ext; rfl
      rw [hi]
      simp only [Fin.addCases_left, joinBits_castAdd]
      have h1 := congrFun (toZMod2_linFun A₁ x) ⟨i.val, h⟩
      simpa [toZMod2, mulVec, dotProduct] using h1.symm
    · have hm : i.val - m₁ < m₂ := by omega
      have hi : i = Fin.natAdd m₁ ⟨i.val - m₁, hm⟩ := by ext; simp; omega
      rw [hi]
      simp only [Fin.addCases_right, joinBits_natAdd]
      have h2 := congrFun (toZMod2_linFun A₂ x) ⟨i.val - m₁, hm⟩
      simpa [toZMod2, mulVec, dotProduct] using h2.symm
  ext y x
  simp only [Matrix.mul_apply, redArrow, funcArrow_apply, fhilbTensor_apply, zCopy_apply, hlin]
  rw [Finset.sum_eq_single (joinBits x x)]
  · simp only [splitBits_joinBits, and_self, ↓reduceIte]
    have hiff : y = joinBits (linFun A₁ x) (linFun A₂ x) ↔
        (splitBits m₁ m₂ y).1 = linFun A₁ x ∧ (splitBits m₁ m₂ y).2 = linFun A₂ x := by
      constructor
      · intro hy; rw [hy]; simp only [splitBits_joinBits, and_self]
      · rintro ⟨h1, h2⟩; rw [← joinBits_splitBits y, h1, h2]
    simp only [hiff]
    by_cases h1 : (splitBits m₁ m₂ y).1 = linFun A₁ x
    · by_cases h2 : (splitBits m₁ m₂ y).2 = linFun A₂ x
      · simp only [h1, h2, and_self, ↓reduceIte, twoRpow_add]
        congr 1; push_cast; ring
      · simp only [h1, h2, and_false, ↓reduceIte, mul_zero, zero_mul]
    · simp only [h1, false_and, ↓reduceIte, zero_mul]
  · intro z _ hz
    have hne : ¬((splitBits n n z).1 = x ∧ (splitBits n n z).2 = x) := by
      rintro ⟨h1, h2⟩; exact hz (by rw [← joinBits_splitBits z, h1, h2])
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Column block rule `colred` (`main.tex:414`): stacking columns `[A₁ A₂]` splits via `xXor`. -/
theorem redArrow_stackCols {m n₁ n₂ : ℕ}
    (A₁ : Matrix (Fin m) (Fin n₁) (ZMod 2)) (A₂ : Matrix (Fin m) (Fin n₂) (ZMod 2)) :
    redArrow (stackCols A₁ A₂) = xXor m * fhilbTensor (redArrow A₁) (redArrow A₂) := by
  have hlin : ∀ z : BitString (n₁ + n₂),
      linFun (stackCols A₁ A₂) z =
        fun i ↦ linFun A₁ (splitBits n₁ n₂ z).1 i ^^ linFun A₂ (splitBits n₁ n₂ z).2 i := by
    intro z
    apply (toZMod2 m).injective
    funext i
    rw [toZMod2_linFun, toZMod2_xor, Pi.add_apply, toZMod2_linFun, toZMod2_linFun]
    simp only [mulVec, dotProduct, Fin.sum_univ_add, stackCols, Matrix.of_apply,
      Fin.addCases_left, Fin.addCases_right]
    rfl
  ext y x
  simp only [Matrix.mul_apply, redArrow, funcArrow_apply, fhilbTensor_apply, xXor_apply, hlin]
  rcases hx_s : splitBits n₁ n₂ x with ⟨x1, x2⟩
  rw [Finset.sum_eq_single (joinBits (linFun A₁ x1) (linFun A₂ x2))]
  · simp only [splitBits_joinBits, ↓reduceIte]
    by_cases h : y = fun i ↦ linFun A₁ x1 i ^^ linFun A₂ x2 i
    · simp only [h, ↓reduceIte, twoRpow_add]; congr 1; push_cast; ring
    · simp only [h, ↓reduceIte, zero_mul]
  · intro z _ hz
    have hne : ¬((splitBits m m z).1 = linFun A₁ x1 ∧ (splitBits m m z).2 = linFun A₂ x2) := by
      rintro ⟨h1, h2⟩; exact hz (by rw [← joinBits_splitBits z, h1, h2])
    by_cases h1 : (splitBits m m z).1 = linFun A₁ x1
    · have h2 : (splitBits m m z).2 ≠ linFun A₂ x2 := fun h2 ↦ hne ⟨h1, h2⟩
      simp [h1, h2]
    · simp [h1]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem zmod2_add_eq_zero (a b : ZMod 2) (h : a + b = 0) : a = b := by
  revert a b h; decide

private theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  revert a; decide

/-- **Span/Cospan meta-rule for red matrix arrows (`main.tex:420–431`)**:
`2^{-h/2} V_Bᴴ V_A = 2^{-k/2} V_D V_Cᴴ ↔ Im [C; D] = Ker [A B]`, where
`k = dim Ker [C; D]` and `h = dim Coker [A B] = p - dim Im [A B]`. -/
theorem span_eq_cospan_iff {p m n q : ℕ}
    (A : Matrix (Fin p) (Fin m) (ZMod 2)) (B : Matrix (Fin p) (Fin n) (ZMod 2))
    (C : Matrix (Fin m) (Fin q) (ZMod 2)) (D : Matrix (Fin n) (Fin q) (ZMod 2)) :
    let AB := stackCols A B
    let CD := stackRows C D
    let k := Module.finrank (ZMod 2) (LinearMap.ker CD.mulVecLin)
    let h := p - Module.finrank (ZMod 2) (LinearMap.range AB.mulVecLin)
    twoRpow (-(h : ℝ) / 2) • ((redArrow B)ᴴ * redArrow A) =
      twoRpow (-(k : ℝ) / 2) • (redArrow D * (redArrow C)ᴴ) ↔
    LinearMap.range CD.mulVecLin = LinearMap.ker AB.mulVecLin := by
  intro AB CD k h
  classical
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  -- Compute exact entry `(y, x)` of LHS and RHS!
  have hAB_mem : ∀ (x : BitString m) (y : BitString n),
      toZMod2 (m + n) (joinBits x y) ∈ LinearMap.ker AB.mulVecLin ↔
        linFun A x = linFun B y := by
    intro x y
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    have hmul : AB *ᵥ toZMod2 (m + n) (joinBits x y) =
        A *ᵥ toZMod2 m x + B *ᵥ toZMod2 n y := by
      funext i
      simp only [AB, stackCols, mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_add,
        Fin.addCases_left, Fin.addCases_right, Pi.add_apply]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [toZMod2, joinBits_castAdd]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [toZMod2, joinBits_natAdd]
    rw [hmul, ← toZMod2_linFun A x, ← toZMod2_linFun B y]
    constructor
    · intro h0
      apply (toZMod2 p).injective
      funext i
      have hi := congrFun h0 i
      simp only [Pi.add_apply, Pi.zero_apply] at hi
      exact zmod2_add_eq_zero _ _ hi
    · intro heq
      rw [heq]; funext i; simp only [Pi.add_apply, Pi.zero_apply]
      exact zmod2_add_self _
  have hCD_eq : ∀ (u : BitString q) (x : BitString m) (y : BitString n),
      CD *ᵥ toZMod2 q u = toZMod2 (m + n) (joinBits x y) ↔
        linFun C u = x ∧ linFun D u = y := by
    intro u x y
    have heq : CD *ᵥ toZMod2 q u = toZMod2 (m + n) (joinBits (linFun C u) (linFun D u)) := by
      funext i
      by_cases hi : i.val < m
      · have hi' : i = Fin.castAdd n ⟨i.val, hi⟩ := by ext; rfl
        rw [hi']
        simp only [CD, stackRows, mulVec, dotProduct, Matrix.of_apply, Fin.addCases_left,
          toZMod2, Equiv.arrowCongr_apply, Equiv.refl_symm, Equiv.refl_apply,
          Function.comp_apply, joinBits_castAdd]
        have hC := congrFun (toZMod2_linFun C u) ⟨i.val, hi⟩
        simpa [toZMod2, mulVec, dotProduct] using hC.symm
      · have hn : i.val - m < n := by omega
        have hi' : i = Fin.natAdd m ⟨i.val - m, hn⟩ := by ext; simp; omega
        rw [hi']
        simp only [CD, stackRows, mulVec, dotProduct, Matrix.of_apply, Fin.addCases_right,
          toZMod2, Equiv.arrowCongr_apply, Equiv.refl_symm, Equiv.refl_apply,
          Function.comp_apply, joinBits_natAdd]
        have hD := congrFun (toZMod2_linFun D u) ⟨i.val - m, hn⟩
        simpa [toZMod2, mulVec, dotProduct] using hD.symm
    rw [heq, (toZMod2 (m + n)).injective.eq_iff, joinBits_inj]
  have hL : ∀ (y : BitString n) (x : BitString m),
      (twoRpow (-(h : ℝ) / 2) • ((redArrow B)ᴴ * redArrow A)) y x =
        if toZMod2 (m + n) (joinBits x y) ∈ LinearMap.ker AB.mulVecLin
          then twoRpow (-(h : ℝ) / 2 + (2 * (p : ℝ) - m - n) / 4) else 0 := by
    intro y x
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, conjTranspose_apply, redArrow,
      funcArrow_apply]
    rw [Finset.sum_eq_single (linFun A x)]
    · simp only [hAB_mem, ↓reduceIte]
      by_cases heq : linFun A x = linFun B y
      · simp only [heq, ↓reduceIte, twoRpow_star, twoRpow_add]
        congr 1; ring
      · simp only [heq, ↓reduceIte, star_zero, zero_mul, mul_zero]
    · intro z _ hz; simp [hz]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  have hcard_ker : Fintype.card (LinearMap.ker CD.mulVecLin) = 2 ^ k := by
    have hcard := Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker CD.mulVecLin)
    simpa [Nat.card_eq_fintype_card, ZMod.card, k] using hcard
  have hR : ∀ (y : BitString n) (x : BitString m),
      (twoRpow (-(k : ℝ) / 2) • (redArrow D * (redArrow C)ᴴ)) y x =
        if toZMod2 (m + n) (joinBits x y) ∈ LinearMap.range CD.mulVecLin
          then twoRpow ((k : ℝ) / 2 + ((m : ℝ) + n - 2 * q) / 4) else 0 := by
    intro y x
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, conjTranspose_apply, redArrow,
      funcArrow_apply]
    have hsum : ∑ u : BitString q,
        (if y = linFun D u then twoRpow (((n : ℝ) - q) / 4) else 0) *
          star (if x = linFun C u then twoRpow (((m : ℝ) - q) / 4) else 0) =
        ((Finset.univ.filter fun u : BitString q ↦
            CD *ᵥ toZMod2 q u = toZMod2 (m + n) (joinBits x y)).card : ℂ) *
          twoRpow (((m : ℝ) + n - 2 * q) / 4) := by
      have hterm : ∀ u : BitString q,
          (if y = linFun D u then twoRpow (((n : ℝ) - q) / 4) else 0) *
            star (if x = linFun C u then twoRpow (((m : ℝ) - q) / 4) else 0) =
          if CD *ᵥ toZMod2 q u = toZMod2 (m + n) (joinBits x y)
            then twoRpow (((m : ℝ) + n - 2 * q) / 4) else 0 := by
        intro u
        simp only [hCD_eq]
        by_cases h1 : linFun C u = x
        · by_cases h2 : linFun D u = y
          · simp only [h1, h2, and_self, ↓reduceIte, twoRpow_star, twoRpow_add]
            congr 1; ring
          · simp only [h1, h2, Ne.symm h2, and_false, ↓reduceIte, zero_mul]
        · simp only [h1, Ne.symm h1, false_and, ↓reduceIte, star_zero, mul_zero]
      simp_rw [hterm]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    rw [hsum]
    by_cases hmem : toZMod2 (m + n) (joinBits x y) ∈ LinearMap.range CD.mulVecLin
    · simp only [hmem, ↓reduceIte]
      obtain ⟨v₀, hv₀⟩ := hmem
      have hfiber_card : (Finset.univ.filter fun u : BitString q ↦
          CD *ᵥ toZMod2 q u = toZMod2 (m + n) (joinBits x y)).card = 2 ^ k := by
        let e : ↥(Finset.univ.filter fun u : BitString q ↦
            CD *ᵥ toZMod2 q u = toZMod2 (m + n) (joinBits x y)) ≃
            LinearMap.ker CD.mulVecLin :=
          { toFun := fun ⟨u, hu⟩ ↦ ⟨toZMod2 q u - v₀, by
              have hu' : CD *ᵥ toZMod2 q u = toZMod2 (m + n) (joinBits x y) :=
                (Finset.mem_filter.mp hu).2
              rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub, hu',
                show CD *ᵥ v₀ = toZMod2 (m + n) (joinBits x y) from hv₀, sub_self]⟩
            invFun := fun ⟨w, hw⟩ ↦ ⟨(toZMod2 q).symm (w + v₀),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                rw [(toZMod2 q).apply_symm_apply, Matrix.mulVec_add,
                  show CD *ᵥ w = 0 from hw, zero_add]
                exact hv₀⟩⟩
            left_inv := fun ⟨u, _⟩ ↦ by ext; simp
            right_inv := fun ⟨w, _⟩ ↦ by ext; simp }
        rw [← Fintype.card_coe]
        exact (Fintype.card_congr e).trans hcard_ker
      rw [hfiber_card, Nat.cast_pow, Nat.cast_ofNat, ← twoRpow_natCast k, ← mul_assoc,
        twoRpow_add, twoRpow_add]
      congr 1; ring
    · simp only [hmem, ↓reduceIte]
      have hempty : (Finset.univ.filter fun u : BitString q ↦
          CD *ᵥ toZMod2 q u = toZMod2 (m + n) (joinBits x y)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro u _ hu
        exact hmem ⟨toZMod2 q u, hu⟩
      rw [hempty, Finset.card_empty, Nat.cast_zero, zero_mul, mul_zero]
  constructor
  · intro heq
    ext v
    set x := (splitBits m n ((toZMod2 (m + n)).symm v)).1
    set y := (splitBits m n ((toZMod2 (m + n)).symm v)).2
    have hv : toZMod2 (m + n) (joinBits x y) = v := by
      simp [x, y]
    have hxy := congrFun (congrFun heq y) x
    rw [hL, hR, hv] at hxy
    by_cases h1 : v ∈ LinearMap.range CD.mulVecLin <;>
      by_cases h2 : v ∈ LinearMap.ker AB.mulVecLin
    · exact iff_of_true h1 h2
    · simp only [h1, h2, ↓reduceIte] at hxy
      exact absurd hxy.symm (twoRpow_ne_zero _)
    · simp only [h1, h2, ↓reduceIte] at hxy
      exact absurd hxy (twoRpow_ne_zero _)
    · exact iff_of_false h1 h2
  · intro hsub
    -- Rank-nullity gives `p - h = m + n - q + k`, so the two powers of `2` coincide!
    have hrn_CD := LinearMap.finrank_range_add_finrank_ker CD.mulVecLin
    have hrn_AB := LinearMap.finrank_range_add_finrank_ker AB.mulVecLin
    have hdim_q : Module.finrank (ZMod 2) (Fin q → ZMod 2) = q := Module.finrank_fin_fun (ZMod 2)
    have hdim_mn : Module.finrank (ZMod 2) (Fin (m + n) → ZMod 2) = m + n :=
      Module.finrank_fin_fun (ZMod 2)
    have hdim_p : Module.finrank (ZMod 2) (Fin p → ZMod 2) = p := Module.finrank_fin_fun (ZMod 2)
    have hle_p : Module.finrank (ZMod 2) (LinearMap.range AB.mulVecLin) ≤ p := by
      simpa [hdim_p] using Submodule.finrank_le (LinearMap.range AB.mulVecLin)
    have hrn_eq : (p : ℝ) - h = (m : ℝ) + n - q + k := by
      have h1 : Module.finrank (ZMod 2) (LinearMap.range CD.mulVecLin) + k = q := by
        simpa [hdim_q, k] using hrn_CD
      have h2 : Module.finrank (ZMod 2) (LinearMap.range AB.mulVecLin) +
          Module.finrank (ZMod 2) (LinearMap.ker AB.mulVecLin) = m + n := by
        simpa [hdim_mn] using hrn_AB
      have h3 : Module.finrank (ZMod 2) (LinearMap.range CD.mulVecLin) =
          Module.finrank (ZMod 2) (LinearMap.ker AB.mulVecLin) := by
        rw [hsub]
      have hh : h + Module.finrank (ZMod 2) (LinearMap.range AB.mulVecLin) = p :=
        Nat.sub_add_cancel hle_p
      have hle_h : h ≤ p := Nat.sub_le _ _
      have hnat : (p - h) + q = m + n + k := by omega
      have hreal : ((p - h : ℕ) : ℝ) + q = m + n + k := by exact_mod_cast hnat
      rw [Nat.cast_sub hle_h] at hreal
      linarith
    ext y x
    rw [hL, hR, hsub]
    split_ifs
    · congr 1; linarith
    · rfl

/-- **Hadamard rule `ihad` (`main.tex:433`)**: `H^{⊗m} * V_A * H^{⊗n} = (V_{Aᵀ})ᴴ`. -/
theorem hadamardPow_mul_redArrow_mul_hadamardPow {n m : ℕ}
    (A : Matrix (Fin m) (Fin n) (ZMod 2)) :
    hadamardPow m * redArrow A * hadamardPow n = (redArrow Aᵀ)ᴴ := by
  ext y x
  simp only [Matrix.mul_apply, hadamardPow_apply, redArrow, funcArrow_apply, conjTranspose_apply]
  have hinner : ∀ u : BitString n,
      (∑ z : BitString m,
        (twoRpow (-(m : ℝ) / 2) * bitInnerSign y z) *
          (if z = linFun A u then twoRpow (((m : ℝ) - n) / 4) else 0)) *
        (twoRpow (-(n : ℝ) / 2) * bitInnerSign u x) =
      twoRpow ((-(m : ℝ) - 3 * n) / 4) * bitInnerSign (linFun Aᵀ y) u * bitInnerSign u x := by
    intro u
    rw [Finset.sum_eq_single (linFun A u)]
    · simp only [ite_true]
      have hdot : bitInnerSign y (linFun A u) = bitInnerSign (linFun Aᵀ y) u := by
        rw [bitInnerSign_eq_zmod2_dotProduct, bitInnerSign_eq_zmod2_dotProduct,
          toZMod2_linFun, toZMod2_linFun, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
      rw [hdot]
      have hsc : twoRpow (-(m : ℝ) / 2) * twoRpow (((m : ℝ) - n) / 4) * twoRpow (-(n : ℝ) / 2) =
          twoRpow ((-(m : ℝ) - 3 * n) / 4) := by
        rw [twoRpow_add, twoRpow_add]; congr 1; ring
      rw [← hsc]; ring
    · intro z _ hz; simp [hz]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hinner, mul_assoc]
  rw [← Finset.mul_sum, sum_bitInnerSign_mul]
  by_cases h : linFun Aᵀ y = x
  · simp only [h, ↓reduceIte, ← twoRpow_natCast n, twoRpow_add, twoRpow_star]
    congr 1; ring
  · simp only [h, Ne.symm h, ↓reduceIte, mul_zero, star_zero]

/-! ### §2.3 Yellow matrix arrows (`main.tex:451-455`) -/

/-- The `𝔹`-semimodule map `f_A(x)_i = ⋀_{A_{i,j} = 1} x_j` induced by
`A : Matrix (Fin m) (Fin n) Bool`. -/
def boolAndFun {n m : ℕ} (A : Matrix (Fin m) (Fin n) Bool) (x : BitString n) : BitString m :=
  fun i ↦ decide (∀ j : Fin n, A i j = true → x j = true)

theorem boolAndFun_ones {n m : ℕ} (A : Matrix (Fin m) (Fin n) Bool) :
    boolAndFun A (fun _ ↦ true) = fun _ ↦ true := by
  funext i; simp [boolAndFun]

theorem boolAndFun_and {n m : ℕ} (A : Matrix (Fin m) (Fin n) Bool) (a b : BitString n) :
    boolAndFun A (fun j ↦ a j && b j) = fun i ↦ boolAndFun A a i && boolAndFun A b i := by
  funext i
  simp only [boolAndFun, Bool.and_eq_true]
  by_cases h : ∀ j : Fin n, A i j = true → a j = true ∧ b j = true
  · have h1 : ∀ j : Fin n, A i j = true → a j = true := fun j hj ↦ (h j hj).1
    have h2 : ∀ j : Fin n, A i j = true → b j = true := fun j hj ↦ (h j hj).2
    rw [decide_eq_true h, decide_eq_true h1, decide_eq_true h2]; rfl
  · rw [decide_eq_false h]
    by_cases h1 : ∀ j : Fin n, A i j = true → a j = true
    · have h2 : ¬∀ j : Fin n, A i j = true → b j = true := fun h2 ↦ h fun j hj ↦ ⟨h1 j hj, h2 j hj⟩
      rw [decide_eq_true h1, decide_eq_false h2]; rfl
    · rw [decide_eq_false h1]; rfl

/-- **Characterization of `𝔹`-semimodule homomorphisms (`main.tex:453`)**: a map
`f : BitString n → BitString m` preserves `∧` and `1` if and only if it is uniquely of the form
`boolAndFun A` for a Boolean matrix `A : Matrix (Fin m) (Fin n) Bool`. -/
theorem isBoolSemiModHom_iff_existsUnique_matrix {n m : ℕ} (f : BitString n → BitString m) :
    ((∀ a b : BitString n, f (fun j ↦ a j && b j) = fun i ↦ f a i && f b i) ∧
      f (fun _ ↦ true) = fun _ ↦ true) ↔
    ∃! A : Matrix (Fin m) (Fin n) Bool, f = boolAndFun A := by
  constructor
  · rintro ⟨hand, hone⟩
    let e : Fin n → BitString n := fun j k ↦ decide (k ≠ j)
    let A : Matrix (Fin m) (Fin n) Bool := Matrix.of fun i j ↦ !(f (e j) i)
    have hfold : ∀ (s : Finset (Fin n)),
        f (fun k ↦ decide (k ∉ s)) = fun i ↦ decide (∀ j ∈ s, f (e j) i = true) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp [hone]
      | insert a s ha ih =>
        have harg : (fun k : Fin n ↦ decide (k ∉ insert a s)) =
            fun k ↦ e a k && decide (k ∉ s) := by
          funext k; simp [e, not_or]
        rw [harg, hand, ih]
        funext i
        simp only [Finset.mem_insert, forall_eq_or_imp]
        cases f (e a) i <;> by_cases hs : ∀ j ∈ s, f (e j) i = true <;> simp [hs]
    refine ⟨A, ?_, ?_⟩
    · funext x
      have hx : x = fun k ↦ decide (k ∉ Finset.univ.filter fun j : Fin n ↦ x j = false) := by
        funext k; cases hk : x k <;> simp [hk]
      conv_lhs => rw [hx]
      rw [hfold]
      funext i
      simp only [boolAndFun, A, Matrix.of_apply, Finset.mem_filter, Finset.mem_univ, true_and]
      congr 1; apply propext
      constructor
      · intro h j hj
        by_contra hxf
        have hfalse : x j = false := Bool.eq_false_iff.mpr hxf
        have htrue := h j hfalse
        rw [htrue] at hj; simp at hj
      · intro h j hxf
        by_contra hfne
        have hff : f (e j) i = false := Bool.eq_false_iff.mpr hfne
        have hxt := h j (by simp [hff])
        rw [hxf] at hxt; simp at hxt
    · intro B hB
      ext i j
      have hej := congrFun (congrFun hB (e j)) i
      simp only [boolAndFun, e, A, Matrix.of_apply] at hej ⊢
      cases hBij : B i j
      · have htrue : decide (∀ k : Fin n, B i k = true → decide (k ≠ j) = true) = true := by
          rw [decide_eq_true_iff]
          intro k hk
          rw [decide_eq_true_iff]
          rintro rfl
          rw [hBij] at hk; simp at hk
        rw [hej, htrue]; rfl
      · have hfalse : decide (∀ k : Fin n, B i k = true → decide (k ≠ j) = true) = false := by
          rw [decide_eq_false_iff_not]
          intro hall
          have := hall j hBij
          simp at this
        rw [hej, hfalse]; rfl
  · rintro ⟨A, rfl, _⟩
    exact ⟨boolAndFun_and A, boolAndFun_ones A⟩

/-- Yellow matrix arrow `V_A` for `A ∈ M_{m×n}(𝔹)` (`main.tex:453`). -/
noncomputable def yellowArrow {n m : ℕ} (A : Matrix (Fin m) (Fin n) Bool) :
    Matrix (BitString m) (BitString n) ℂ :=
  funcArrow (boolAndFun A)

/-- `CPM₂` interpretation of a yellow matrix arrow (`main.tex:453`). -/
noncomputable def yellowArrowCPM {n m : ℕ} (A : Matrix (Fin m) (Fin n) Bool) : CPMMap n m :=
  funcArrowCPM (boolAndFun A)

/-- Componentwise Boolean AND function arrow `hadamardPow k * hBox21 k = funcArrow (∧)`. -/
theorem hadamardPow_mul_hBox21_eq_funcArrow_and (k : ℕ) :
    hadamardPow k * hBox21 k =
      funcArrow (fun z : BitString (k + k) ↦
        fun j : Fin k ↦ (splitBits k k z).1 j && (splitBits k k z).2 j) := by
  ext y x
  simp only [Matrix.mul_apply, hadamardPow_apply, hBox21_apply, funcArrow_apply]
  have hsum : ∑ u : BitString k,
      (twoRpow (-(k : ℝ) / 2) * bitInnerSign y u) *
        (twoRpow (-3 * (k : ℝ) / 4) *
          ∏ j : Fin k,
            if (splitBits k k x).1 j && (splitBits k k x).2 j && u j then (-1 : ℂ) else 1) =
      twoRpow (-5 * (k : ℝ) / 4) *
        ∑ u : BitString k,
          bitInnerSign y u *
            bitInnerSign u (fun j ↦ (splitBits k k x).1 j && (splitBits k k x).2 j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hsc : twoRpow (-(k : ℝ) / 2) * twoRpow (-3 * (k : ℝ) / 4) =
        twoRpow (-5 * (k : ℝ) / 4) := by
      rw [twoRpow_add]; congr 1; ring
    have hsign : (∏ j : Fin k, if (splitBits k k x).1 j && (splitBits k k x).2 j && u j
        then (-1 : ℂ) else 1) =
        bitInnerSign u (fun j ↦ (splitBits k k x).1 j && (splitBits k k x).2 j) := by
      rw [bitInnerSign_apply]
      refine Finset.prod_congr rfl fun j _ ↦ by rw [Bool.and_comm]
    rw [hsign, ← hsc]; ring
  rw [hsum, sum_bitInnerSign_mul]
  split_ifs
  · rw [← twoRpow_natCast k, twoRpow_add]; congr 1; push_cast; ring
  · simp

/-- `yArcoerase` (`main.tex:453`): `yellowArrow A * X_n(π·1) = X_m(π·1)`. -/
theorem yellowArrow_apply_ones {n m : ℕ} (A : Matrix (Fin m) (Fin n) Bool) :
    yellowArrow A * xBasisState n (fun _ ↦ true) = xBasisState m (fun _ ↦ true) := by
  rw [yellowArrow, funcArrow_apply_xBasisState, boolAndFun_ones]

/-- `yArcocopy` (`main.tex:453`): `yellowArrow A` commutes with componentwise `∧` (`H * hBox21`). -/
theorem yellowArrow_mul_and {n m : ℕ} (A : Matrix (Fin m) (Fin n) Bool) :
    yellowArrow A * (hadamardPow n * hBox21 n) =
      (hadamardPow m * hBox21 m) * fhilbTensor (yellowArrow A) (yellowArrow A) := by
  rw [hadamardPow_mul_hBox21_eq_funcArrow_and, hadamardPow_mul_hBox21_eq_funcArrow_and,
    yellowArrow, funcArrow_comp, funcArrow_tensor, funcArrow_comp]
  congr 1; funext z
  simp only [Function.comp_apply, splitBits_joinBits, boolAndFun_and]

/-- `rowyel` (`main.tex:453`): stacking rows of a yellow matrix arrow splits via `zCopy`. -/
theorem yellowArrow_stackRows {m₁ m₂ n : ℕ}
    (A₁ : Matrix (Fin m₁) (Fin n) Bool) (A₂ : Matrix (Fin m₂) (Fin n) Bool) :
    yellowArrow (stackRows A₁ A₂) = fhilbTensor (yellowArrow A₁) (yellowArrow A₂) * zCopy n := by
  have hfun : ∀ x : BitString n,
      boolAndFun (stackRows A₁ A₂) x = joinBits (boolAndFun A₁ x) (boolAndFun A₂ x) := by
    intro x; funext i
    by_cases h : i.val < m₁
    · have hi : i = Fin.castAdd m₂ ⟨i.val, h⟩ := by ext; rfl
      rw [hi, joinBits_castAdd]
      simp only [boolAndFun, stackRows, Matrix.of_apply, Fin.addCases_left]
    · have hm : i.val - m₁ < m₂ := by omega
      have hi : i = Fin.natAdd m₁ ⟨i.val - m₁, hm⟩ := by ext; simp; omega
      rw [hi, joinBits_natAdd]
      simp only [boolAndFun, stackRows, Matrix.of_apply, Fin.addCases_right]
  ext y x
  simp only [Matrix.mul_apply, yellowArrow, funcArrow_apply, fhilbTensor_apply, zCopy_apply, hfun]
  rw [Finset.sum_eq_single_of_mem (joinBits x x) (Finset.mem_univ _)]
  · simp only [splitBits_joinBits, and_self, ↓reduceIte]
    have hiff : y = joinBits (boolAndFun A₁ x) (boolAndFun A₂ x) ↔
        (splitBits m₁ m₂ y).1 = boolAndFun A₁ x ∧ (splitBits m₁ m₂ y).2 = boolAndFun A₂ x :=
      ⟨fun hy ↦ by rw [hy]; simp only [splitBits_joinBits, and_self],
        fun ⟨h1, h2⟩ ↦ by rw [← joinBits_splitBits y, h1, h2]⟩
    simp only [hiff]
    by_cases h1 : (splitBits m₁ m₂ y).1 = boolAndFun A₁ x <;>
      by_cases h2 : (splitBits m₁ m₂ y).2 = boolAndFun A₂ x <;>
      simp [h1, h2, twoRpow_add]
    congr 1; ring
  · intro z _ hz
    have hne : ¬((splitBits n n z).1 = x ∧ (splitBits n n z).2 = x) :=
      fun ⟨h1, h2⟩ ↦ hz (by rw [← joinBits_splitBits z, h1, h2])
    simp [hne]

/-- `colyel` (`main.tex:453`): stacking columns of a yellow matrix arrow splits via componentwise
AND (`H * hBox21`). -/
theorem yellowArrow_stackCols {m n₁ n₂ : ℕ}
    (A₁ : Matrix (Fin m) (Fin n₁) Bool) (A₂ : Matrix (Fin m) (Fin n₂) Bool) :
    yellowArrow (stackCols A₁ A₂) =
      (hadamardPow m * hBox21 m) * fhilbTensor (yellowArrow A₁) (yellowArrow A₂) := by
  rw [hadamardPow_mul_hBox21_eq_funcArrow_and, yellowArrow, yellowArrow, yellowArrow,
    funcArrow_tensor, funcArrow_comp]
  congr 1; funext z i
  simp only [Function.comp_apply, splitBits_joinBits, boolAndFun, stackCols, Matrix.of_apply]
  have hiff : (∀ j : Fin (n₁ + n₂),
      Fin.addCases (fun j₁ ↦ A₁ i j₁) (fun j₂ ↦ A₂ i j₂) j = true → z j = true) ↔
      (∀ j₁ : Fin n₁, A₁ i j₁ = true → z (Fin.castAdd n₂ j₁) = true) ∧
      (∀ j₂ : Fin n₂, A₂ i j₂ = true → z (Fin.natAdd n₁ j₂) = true) := by
    constructor
    · intro h
      refine ⟨fun j₁ hj₁ ↦ h (Fin.castAdd n₂ j₁) (by simpa using hj₁),
        fun j₂ hj₂ ↦ h (Fin.natAdd n₁ j₂) (by simpa using hj₂)⟩
    · rintro ⟨h1, h2⟩ j hj
      by_cases hlt : j.val < n₁
      · have hj' : j = Fin.castAdd n₂ ⟨j.val, hlt⟩ := by ext; rfl
        rw [hj'] at hj ⊢
        rw [Fin.addCases_left] at hj
        exact h1 ⟨j.val, hlt⟩ hj
      · have hn : j.val - n₁ < n₂ := by omega
        have hj' : j = Fin.natAdd n₁ ⟨j.val - n₁, hn⟩ := by ext; simp; omega
        rw [hj'] at hj ⊢
        rw [Fin.addCases_right] at hj
        exact h2 ⟨j.val - n₁, hn⟩ hj
  simp only [splitBits_fst, splitBits_snd]
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true]
  exact ⟨fun h ↦ ⟨decide_eq_true (hiff.mp (of_decide_eq_true h)).1,
      decide_eq_true (hiff.mp (of_decide_eq_true h)).2⟩,
    fun ⟨h1, h2⟩ ↦ decide_eq_true (hiff.mpr ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩)⟩

/-! ### §2.4 Quantum oracles and diagonal oracles (`main.tex:456-475`) -/

/-- A function arrow `V_f : n → n` is unitary if and only if `f` is bijective (`main.tex:458`). -/
theorem funcArrow_unitary_iff_bijective {n : ℕ} (f : BitString n → BitString n) :
    funcArrow f ∈ unitaryGroup (BitString n) ℂ ↔ Function.Bijective f := by
  have hmul : ∀ x y : BitString n,
      ((funcArrow f)ᴴ * funcArrow f) x y = if f x = f y then 1 else 0 := by
    intro x y
    simp only [Matrix.mul_apply, conjTranspose_apply, funcArrow_apply, sub_self, zero_div,
      twoRpow_zero]
    rw [Finset.sum_eq_single (f y)]
    · by_cases h : f x = f y <;> simp [h, eq_comm]
    · intro z _ hz; simp [hz]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  constructor
  · intro hU
    have hinj : Function.Injective f := by
      intro x y hxy
      have h := congrFun (congrFun hU x) y
      rw [hmul, Matrix.one_apply] at h
      simp only [hxy, ↓reduceIte] at h
      by_contra hne
      simp only [hne, ↓reduceIte] at h
      exact one_ne_zero h
    exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
  · intro hbij
    ext x y
    rw [hmul, Matrix.one_apply]
    by_cases h : x = y
    · subst h; simp
    · have hne : f x ≠ f y := fun hfx ↦ h (hbij.1 hfx)
      simp [h, hne]

/-- Diagrammatic **quantum oracle** `U_f : |x, y⟩ ↦ |x, f(x) ⊕ y⟩` constructed from `zCopy`,
`funcArrow f`, and `xXor` (`main.tex:458`, `foracle`). -/
noncomputable def quantumOracle {n m : ℕ} (f : BitString n → BitString m) :
    Matrix (BitString (n + m)) (BitString (n + m)) ℂ :=
  fhilbTensor (1 : Matrix (BitString n) (BitString n) ℂ) (xXor m) *
    fhilbTensor (1 : Matrix (BitString n) (BitString n) ℂ)
      (fhilbTensor (funcArrow f) (1 : Matrix (BitString m) (BitString m) ℂ)) *
    ((fhilbTensor (zCopy n) (1 : Matrix (BitString m) (BitString m) ℂ)).submatrix
      (castBits (Nat.add_assoc n n m).symm) id)

/-- `CPM₂` interpretation of the quantum oracle `U_f`. -/
noncomputable def quantumOracleCPM {n m : ℕ} (f : BitString n → BitString m) :
    CPMMap (n + m) (n + m) :=
  CPMMap.ofMatrix (quantumOracle f)

/-- Unfolding lemma for `quantumOracleCPM`. -/
theorem quantumOracleCPM_eq {n m : ℕ} (f : BitString n → BitString m) :
    quantumOracleCPM f = CPMMap.ofMatrix (quantumOracle f) := by
  rfl

/-- Entrywise action of the diagrammatic quantum oracle: `U_f |x, y⟩ = |x, f(x) ⊕ y⟩`
(`main.tex:458`). -/
theorem quantumOracle_apply {n m : ℕ} (f : BitString n → BitString m)
    (out inp : BitString (n + m)) :
    quantumOracle f out inp =
      if (splitBits n m out).1 = (splitBits n m inp).1 ∧
          (splitBits n m out).2 =
            (fun j ↦ f (splitBits n m inp).1 j ^^ (splitBits n m inp).2 j)
        then 1 else 0 := by
  rcases hinp_s : splitBits n m inp with ⟨x, y⟩
  rcases hout_s : splitBits n m out with ⟨x', y'⟩
  have hinp : inp = joinBits x y := eq_joinBits_of_split hinp_s
  have hout : out = joinBits x' y' := eq_joinBits_of_split hout_s
  simp only [quantumOracle, Matrix.mul_apply, fhilbTensor_apply, Matrix.submatrix_apply, id_eq,
    zCopy_apply, funcArrow_apply, xXor_apply, Matrix.one_apply]
  let z0 : BitString (n + (n + m)) := joinBits x (joinBits x y)
  let w0 : BitString (n + (m + m)) := joinBits x (joinBits (f x) y)
  have hcast_in : ∀ (a b : BitString n) (c : BitString m),
      castBits (Nat.add_assoc n n m).symm (joinBits a (joinBits b c)) =
        joinBits (joinBits a b) c := by
    intro a b c
    have h := congrArg (castBits (Nat.add_assoc n n m).symm) (castBits_joinBits_assoc a b c)
    rw [castBits_trans, castBits_rfl] at h
    exact h.symm
  rw [Finset.sum_eq_single_of_mem z0 (Finset.mem_univ _)]
  · rw [Finset.sum_eq_single_of_mem w0 (Finset.mem_univ _)]
    · simp only [z0, w0, hcast_in, hinp, hout, splitBits_joinBits, and_self, ↓reduceIte,
        one_mul, mul_one]
      have hsc : twoRpow (-(m : ℝ) / 4) * twoRpow (((m : ℝ) - n) / 4) * twoRpow ((n : ℝ) / 4) =
          1 := by
        rw [twoRpow_add, twoRpow_add,
          show -(m : ℝ) / 4 + ((m : ℝ) - n) / 4 + (n : ℝ) / 4 = 0 by ring, twoRpow_zero]
      by_cases hx : x' = x <;> by_cases hy : y' = fun j ↦ f x j ^^ y j <;> simp [hx, hy, hsc]
    · intro w _ hw
      rcases hw_s : splitBits n (m + m) w with ⟨w1, w23⟩
      rcases hw23_s : splitBits m m w23 with ⟨w2, w3⟩
      have hweq : w = joinBits w1 (joinBits w2 w3) := by
        rw [eq_joinBits_of_split hw_s, eq_joinBits_of_split hw23_s]
      simp only [z0, splitBits_joinBits]
      by_cases h1 : w1 = x
      · by_cases h2 : w2 = f x
        · by_cases h3 : w3 = y
          · exact absurd (by rw [hweq, h1, h2, h3]) hw
          · simp [h3]
        · simp [h2]
      · simp [h1]
  · intro z _ hz
    rcases hz_s : splitBits n (n + m) z with ⟨z1, z23⟩
    rcases hz23_s : splitBits n m z23 with ⟨z2, z3⟩
    have hzeq : z = joinBits z1 (joinBits z2 z3) := by
      rw [eq_joinBits_of_split hz_s, eq_joinBits_of_split hz23_s]
    rw [hzeq, hcast_in, hinp]
    simp only [splitBits_joinBits]
    by_cases h1 : z1 = x ∧ z2 = x
    · by_cases h2 : z3 = y
      · exact absurd (by rw [hzeq, h1.1, h1.2, h2]) hz
      · simp [h2]
    · simp [h1]

/-- Quantum oracles are involutions: `U_f * U_f = 1` (`finv`, `main.tex:461`). -/
theorem quantumOracle_involution {n m : ℕ} (f : BitString n → BitString m) :
    quantumOracle f * quantumOracle f = 1 := by
  ext out inp
  simp only [Matrix.mul_apply, quantumOracle_apply, Matrix.one_apply]
  let mid : BitString (n + m) :=
    joinBits (splitBits n m inp).1 (fun j ↦ f (splitBits n m inp).1 j ^^ (splitBits n m inp).2 j)
  rw [Finset.sum_eq_single mid]
  · simp only [mid, splitBits_joinBits, and_self, ↓reduceIte, mul_one]
    have hxor : (fun j ↦ f (splitBits n m inp).1 j ^^
        (f (splitBits n m inp).1 j ^^ (splitBits n m inp).2 j)) = (splitBits n m inp).2 := by
      funext j; cases f (splitBits n m inp).1 j <;> cases (splitBits n m inp).2 j <;> rfl
    rw [hxor]
    have hiff : ((splitBits n m out).1 = (splitBits n m inp).1 ∧
        (splitBits n m out).2 = (splitBits n m inp).2) ↔ out = inp := by
      constructor
      · rintro ⟨h1, h2⟩; rw [← joinBits_splitBits out, ← joinBits_splitBits inp, h1, h2]
      · intro h; rw [h]; exact ⟨rfl, rfl⟩
    simp only [hiff]
  · intro z _ hz
    have hne : ¬((splitBits n m z).1 = (splitBits n m inp).1 ∧
        (splitBits n m z).2 = fun j ↦ f (splitBits n m inp).1 j ^^ (splitBits n m inp).2 j) := by
      rintro ⟨h1, h2⟩; exact hz (by rw [← joinBits_splitBits z, h1, h2])
    simp only [hne, ↓reduceIte, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem quantumOracle_conjTranspose {n m : ℕ} (f : BitString n → BitString m) :
    (quantumOracle f)ᴴ = quantumOracle f := by
  ext out inp
  simp only [conjTranspose_apply, quantumOracle_apply]
  have hiff : ((splitBits n m inp).1 = (splitBits n m out).1 ∧
      (splitBits n m inp).2 = fun j ↦ f (splitBits n m out).1 j ^^ (splitBits n m out).2 j) ↔
      ((splitBits n m out).1 = (splitBits n m inp).1 ∧
      (splitBits n m out).2 = fun j ↦ f (splitBits n m inp).1 j ^^ (splitBits n m inp).2 j) := by
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1.symm, funext fun j ↦ ?_⟩
      have hj := congrFun h2 j
      rw [h1, hj]
      cases f (splitBits n m out).1 j <;> cases (splitBits n m out).2 j <;> rfl
    · rintro ⟨h1, h2⟩
      refine ⟨h1.symm, funext fun j ↦ ?_⟩
      have hj := congrFun h2 j
      rw [h1, hj]
      cases f (splitBits n m inp).1 j <;> cases (splitBits n m inp).2 j <;> rfl
  simp only [hiff]
  split_ifs <;> simp

/-- Quantum oracles are unitary (`main.tex:458`). -/
theorem quantumOracle_unitary {n m : ℕ} (f : BitString n → BitString m) :
    quantumOracle f ∈ unitaryGroup (BitString (n + m)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    quantumOracle_conjTranspose, quantumOracle_involution]

/-- Recovering `funcArrow f` from `quantumOracle f` via ancillas `|0^m⟩` and `Z_{1→0}(0)_{[n]}`
(`fc`, `main.tex:467`). -/
theorem quantumOracle_recover_funcArrow {n m : ℕ} (f : BitString n → BitString m) :
    ((fhilbTensor (zEffect n 0) (1 : Matrix (BitString m) (BitString m) ℂ)).submatrix
        (castBits (Nat.zero_add m).symm) id) *
    quantumOracle f *
    ((fhilbTensor (1 : Matrix (BitString n) (BitString n) ℂ)
        (xBasisState m (fun _ ↦ false))).submatrix id (castBits (Nat.add_zero n).symm)) =
    funcArrow f := by
  ext y x
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, fhilbTensor_apply, zEffect_apply,
    xBasisState_apply, quantumOracle_apply, funcArrow_apply, Matrix.one_apply, Pi.zero_apply,
    ite_self, Finset.sum_const_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
  let inp0 : BitString (n + m) := joinBits x (fun _ ↦ false)
  let out0 : BitString (n + m) := joinBits x (f x)
  rw [Finset.sum_eq_single_of_mem inp0 (Finset.mem_univ _)]
  · rw [Finset.sum_eq_single_of_mem out0 (Finset.mem_univ _)]
    · have hy0 : (splitBits 0 m (castBits (Nat.zero_add m).symm y)).2 = y := by
        funext i; rw [splitBits_snd, castBits_apply]; congr 1; ext; simp
      have hx0 : (splitBits n 0 (castBits (Nat.add_zero n).symm x)).1 = x := by
        funext i; rw [splitBits_fst]; rfl
      simp only [inp0, out0, splitBits_joinBits, hy0, hx0, Bool.xor_false, and_self, ↓reduceIte,
        one_mul, mul_one]
      by_cases hy : y = f x
      · simp only [hy, ↓reduceIte, mul_one, twoRpow_add]; congr 1; ring
      · simp only [hy, ↓reduceIte, mul_zero, zero_mul]
    · intro u _ hu
      have hne : ¬((splitBits n m u).1 = x ∧ (splitBits n m u).2 = f x) :=
        fun ⟨h1, h2⟩ ↦ hu (by rw [← joinBits_splitBits u, h1, h2])
      simp only [inp0, splitBits_joinBits, Bool.xor_false, hne, ↓reduceIte, mul_zero]
  · intro v _ hv
    have hx0 : (splitBits n 0 (castBits (Nat.add_zero n).symm x)).1 = x := by
      funext i; rw [splitBits_fst]; rfl
    rw [hx0]
    have hne : ¬((splitBits n m v).1 = x ∧ (splitBits n m v).2 = fun _ ↦ false) :=
      fun ⟨h1, h2⟩ ↦ hv (by rw [← joinBits_splitBits v, h1, h2])
    by_cases h1 : (splitBits n m v).1 = x
    · simp [h1, show (splitBits n m v).2 ≠ fun _ ↦ false from fun h2 ↦ hne ⟨h1, h2⟩]
    · simp [h1]

/-- **Toffoli = quantum oracle of AND** (`main.tex:470`). -/
theorem quantumOracle_and_eq_toffoli :
    quantumOracle (fun x : BitString 2 ↦ fun _ : Fin 1 ↦ x 0 && x 1) =
      (Gate.toffoli : Matrix (BitString 3) (BitString 3) ℂ) := by
  ext y x
  rw [quantumOracle_apply]
  have htof : (Gate.toffoli : Matrix (BitString 3) (BitString 3) ℂ) y x =
      if y = Function.update x 2 (x 2 ^^ (x 0 && x 1)) then 1 else 0 := by
    simp only [Gate.toffoli, Gate.ofInvolutive, Gate.ofPerm_apply]
    rfl
  rw [htof]
  have hiff : ((splitBits 2 1 y).1 = (splitBits 2 1 x).1 ∧
      (splitBits 2 1 y).2 = fun j ↦ ((splitBits 2 1 x).1 0 && (splitBits 2 1 x).1 1) ^^
        (splitBits 2 1 x).2 j) ↔
      y = Function.update x 2 (x 2 ^^ (x 0 && x 1)) := by
    have hy0 : (splitBits 2 1 y).1 0 = y 0 := rfl
    have hy1 : (splitBits 2 1 y).1 1 = y 1 := rfl
    have hy2 : (splitBits 2 1 y).2 0 = y 2 := rfl
    have hx0 : (splitBits 2 1 x).1 0 = x 0 := rfl
    have hx1 : (splitBits 2 1 x).1 1 = x 1 := rfl
    have hx2 : (splitBits 2 1 x).2 0 = x 2 := rfl
    constructor
    · rintro ⟨h1, h2⟩
      funext i; fin_cases i
      · have := congrFun h1 0; rw [hy0, hx0] at this; simpa [Function.update_apply] using this
      · have := congrFun h1 1; rw [hy1, hx1] at this; simpa [Function.update_apply] using this
      · have := congrFun h2 0; rw [hy2, hx0, hx1, hx2] at this
        simpa [Function.update_apply, Bool.xor_comm] using this
    · intro h
      refine ⟨funext fun i ↦ ?_, funext fun j ↦ ?_⟩
      · fin_cases i
        · dsimp; rw [hy0, hx0]; simpa [Function.update_apply] using congrFun h 0
        · dsimp; rw [hy1, hx1]; simpa [Function.update_apply] using congrFun h 1
      · rw [Fin.eq_zero j, hy2, hx0, hx1, hx2]
        simpa [Function.update_apply, Bool.xor_comm] using congrFun h 2
  simp only [hiff]

/-- Diagonal phase oracle `D_f : |x⟩ ↦ (-1)^{f(x)} |x⟩` for a Boolean function
`f : BitString n → BitString 1` (`main.tex:470`). -/
noncomputable def diagOracle {n : ℕ} (f : BitString n → BitString 1) :
    Matrix (BitString n) (BitString n) ℂ :=
  Matrix.diagonal fun x ↦ if f x 0 then (-1 : ℂ) else 1

/-- Multi-bit diagonal phase oracle `D_f : |x⟩ ↦ (-1)^{∑_j f(x)_j} |x⟩` for
`f : BitString n → BitString m` (used in multi-bit Deutsch–Jozsa, §3.2). -/
noncomputable def diagOracleMulti {n m : ℕ} (f : BitString n → BitString m) :
    Matrix (BitString n) (BitString n) ℂ :=
  Matrix.diagonal fun x ↦ ∏ j : Fin m, if f x j then (-1 : ℂ) else 1

private theorem exp_pi_sum_eq_prod {m : ℕ} (w : BitString m) :
    Complex.exp ((∑ j : Fin m, if w j then Real.pi else 0) * Complex.I) =
      ∏ j : Fin m, if w j then (-1 : ℂ) else 1 := by
  rw [Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  exact Finset.prod_congr rfl fun j _ ↦ by cases w j <;> simp [Complex.exp_pi_mul_I]

/-- Entry formula for `diagOracle`. -/
theorem diagOracle_apply {n : ℕ} (f : BitString n → BitString 1) (y x : BitString n) :
    diagOracle f y x = if y = x then (if f x 0 then (-1 : ℂ) else 1) else 0 := by
  by_cases h : y = x <;> simp [diagOracle, h]

/-- Entry formula for `diagOracleMulti`. -/
theorem diagOracleMulti_apply {n m : ℕ} (f : BitString n → BitString m) (y x : BitString n) :
    diagOracleMulti f y x =
      if y = x then ∏ j : Fin m, (if f x j then (-1 : ℂ) else 1) else 0 := by
  by_cases h : y = x <;> simp [diagOracleMulti, h]

theorem diagOracleMulti_one {n : ℕ} (f : BitString n → BitString 1) :
    diagOracleMulti f = diagOracle f := by
  ext y x; simp [diagOracleMulti_apply, diagOracle_apply]

/-- Diagrammatic construction of `diagOracleMulti f` from `zCopy`, `funcArrow f`, and
`zEffect m (fun _ ↦ π)` (`fd`, `main.tex:470`). -/
theorem diagOracleMulti_eq_diagram {n m : ℕ} (f : BitString n → BitString m) :
    ((fhilbTensor (1 : Matrix (BitString n) (BitString n) ℂ)
        (zEffect m (fun _ ↦ Real.pi))).submatrix (castBits (Nat.add_zero n).symm) id) *
    fhilbTensor (1 : Matrix (BitString n) (BitString n) ℂ) (funcArrow f) *
    zCopy n =
    diagOracleMulti f := by
  ext y x
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, fhilbTensor_apply, zEffect_apply,
    funcArrow_apply, zCopy_apply, diagOracleMulti_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (joinBits x x)]
  · rw [Finset.sum_eq_single (joinBits x (f x))]
    · have hy0 : (splitBits n 0 (castBits (Nat.add_zero n).symm y)).1 = y := by
        funext i; rw [splitBits_fst]; rfl
      simp only [splitBits_joinBits, hy0, and_self, ↓reduceIte, one_mul, exp_pi_sum_eq_prod]
      have hsc : twoRpow (-(m : ℝ) / 4) * twoRpow (((m : ℝ) - n) / 4) * twoRpow ((n : ℝ) / 4) =
          1 := by
        rw [twoRpow_add, twoRpow_add,
          show -(m : ℝ) / 4 + ((m : ℝ) - n) / 4 + (n : ℝ) / 4 = 0 by ring, twoRpow_zero]
      by_cases h : y = x
      · simp only [h, ↓reduceIte]
        linear_combination (∏ j : Fin m, if f x j then (-1 : ℂ) else 1) * hsc
      · simp only [h, ↓reduceIte]; ring
    · intro u _ hu
      simp only [splitBits_joinBits]
      have hne : ¬((splitBits n m u).1 = x ∧ (splitBits n m u).2 = f x) :=
        fun ⟨h1, h2⟩ ↦ hu (by rw [← joinBits_splitBits u, h1, h2])
      by_cases h1 : (splitBits n m u).1 = x
      · simp [h1, show (splitBits n m u).2 ≠ f x from fun h2 ↦ hne ⟨h1, h2⟩]
      · simp [h1]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro z _ hz
    have hne : ¬((splitBits n n z).1 = x ∧ (splitBits n n z).2 = x) :=
      fun ⟨h1, h2⟩ ↦ hz (by rw [← joinBits_splitBits z, h1, h2])
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `m`-qubit `|-⟩^{⊗m}` state matrix `2^{-m/4} Z_{0→1}(π)_{[m]}` (`main.tex:473, 522`). -/
noncomputable def ketMinusPow (m : ℕ) : Matrix (BitString m) (BitString 0) ℂ :=
  twoRpow (-(m : ℝ) / 4) • zState m (fun _ ↦ Real.pi)

/-- Entry formula for `ketMinusPow`. -/
theorem ketMinusPow_apply (m : ℕ) (w : BitString m) (u : BitString 0) :
    ketMinusPow m w u = twoRpow (-(m : ℝ) / 2) * ∏ j : Fin m, if w j then (-1 : ℂ) else 1 := by
  simp only [ketMinusPow, Matrix.smul_apply, smul_eq_mul, zState_apply, exp_pi_sum_eq_prod]
  rw [← mul_assoc, twoRpow_add, show -(m : ℝ) / 4 + -(m : ℝ) / 4 = -(m : ℝ) / 2 by ring]

theorem ketMinusPow_isometry (m : ℕ) : (ketMinusPow m)ᴴ * ketMinusPow m = 1 := by
  ext u v
  simp only [Matrix.mul_apply, conjTranspose_apply, ketMinusPow_apply, Matrix.one_apply,
    eq_bitString_zero u v, ↓reduceIte]
  have hterm : ∀ w : BitString m,
      star (twoRpow (-(m : ℝ) / 2) * ∏ j : Fin m, if w j then (-1 : ℂ) else 1) *
        (twoRpow (-(m : ℝ) / 2) * ∏ j : Fin m, if w j then (-1 : ℂ) else 1) =
      twoRpow (-(m : ℝ)) := by
    intro w
    have hsq : star (∏ j : Fin m, if w j then (-1 : ℂ) else 1) *
        (∏ j : Fin m, if w j then (-1 : ℂ) else 1) = 1 := by
      rw [star_prod, ← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun j _ ↦ by cases w j <;> simp
    rw [star_mul', twoRpow_star]
    calc _ = (twoRpow (-(m : ℝ) / 2) * twoRpow (-(m : ℝ) / 2)) *
          (star (∏ j : Fin m, if w j then (-1 : ℂ) else 1) *
            ∏ j : Fin m, if w j then (-1 : ℂ) else 1) := by ring
      _ = twoRpow (-(m : ℝ)) := by rw [hsq, mul_one, twoRpow_add]; congr 1; ring
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← twoRpow_natCast m, twoRpow_add]
  simp

/-- **Phase kickback (`fd`, `main.tex:473`)**: applying `U_f` with ancilla `|-⟩^{⊗m}` implements
`D_f ⊗ |-⟩^{⊗m}` in `FHilb₂`. -/
theorem diagOracleMulti_from_quantumOracle {n m : ℕ} (f : BitString n → BitString m) :
    quantumOracle f *
      fhilbTensor (1 : Matrix (BitString n) (BitString n) ℂ) (ketMinusPow m) =
    fhilbTensor (diagOracleMulti f) (ketMinusPow m) := by
  ext y x
  simp only [Matrix.mul_apply, quantumOracle_apply, fhilbTensor_apply, ketMinusPow_apply,
    diagOracleMulti_apply, Matrix.one_apply]
  rcases hy_s : splitBits n m y with ⟨y1, y2⟩
  rcases hx_s : splitBits n 0 x with ⟨x1, x0⟩
  let z0 : BitString (n + m) := joinBits y1 (fun j ↦ f y1 j ^^ y2 j)
  rw [Finset.sum_eq_single z0]
  · simp only [z0, splitBits_joinBits]
    have hxor : (fun j ↦ f y1 j ^^ (f y1 j ^^ y2 j)) = y2 := by
      funext j; cases f y1 j <;> cases y2 j <;> rfl
    simp only [hxor, and_self, ↓reduceIte, one_mul]
    by_cases h1 : y1 = x1
    · simp only [h1, ↓reduceIte, one_mul]
      have hprod : (∏ j : Fin m, if f x1 j ^^ y2 j then (-1 : ℂ) else 1) =
          (∏ j : Fin m, if f x1 j then (-1 : ℂ) else 1) *
            (∏ j : Fin m, if y2 j then (-1 : ℂ) else 1) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun j _ ↦ by cases f x1 j <;> cases y2 j <;> simp
      rw [hprod]; ring
    · simp only [h1, ↓reduceIte, zero_mul]
  · intro z _ hz
    have hne : ¬(y1 = (splitBits n m z).1 ∧
        y2 = fun j ↦ f (splitBits n m z).1 j ^^ (splitBits n m z).2 j) := by
      rintro ⟨h1, h2⟩; apply hz; rw [← joinBits_splitBits z, ← h1]; congr 1; funext j
      rw [h2, ← h1]; dsimp only; cases f y1 j <;> cases (splitBits n m z).2 j <;> rfl
    simp only [hne, ↓reduceIte, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Phase kickback in `CPM₂` (`fd`, `main.tex:473`)**: preparing `|-⟩^{⊗m}`, applying `U_f`,
and discarding the ancilla equals `CPMMap.ofMatrix (diagOracleMulti f)`. -/
theorem diagOracleMulti_from_quantumOracle_cpm {n m : ℕ} (f : BitString n → BitString m) :
    ((cpmProp.id n).tensor (CPMMap.ofMatrix (ketMinusPow m))).comp
      ((quantumOracleCPM f).comp ((cpmProp.id n).tensor (CPMMap.discard m))) =
    (CPMMap.ofMatrix (diagOracleMulti f)).tensor (cpmProp.id 0) := by
  let I : Matrix (BitString n) (BitString n) ℂ := 1
  change ((CPMMap.ofMatrix I).tensor (CPMMap.ofMatrix (ketMinusPow m))).comp
      ((quantumOracleCPM f).comp ((CPMMap.ofMatrix I).tensor (CPMMap.discard m))) =
    (CPMMap.ofMatrix (diagOracleMulti f)).tensor
      (CPMMap.ofMatrix (1 : Matrix (BitString 0) (BitString 0) ℂ))
  rw [quantumOracleCPM, CPMMap.ofMatrix_tensor]
  have hassoc : (CPMMap.ofMatrix (fhilbTensor I (ketMinusPow m))).comp
      ((CPMMap.ofMatrix (quantumOracle f)).comp ((CPMMap.ofMatrix I).tensor (CPMMap.discard m))) =
      ((CPMMap.ofMatrix (fhilbTensor I (ketMinusPow m))).comp
        (CPMMap.ofMatrix (quantumOracle f))).comp
        ((CPMMap.ofMatrix I).tensor (CPMMap.discard m)) := (cpmProp.comp_assoc _ _ _).symm
  have htensor :
      ((CPMMap.ofMatrix (diagOracleMulti f)).tensor (CPMMap.ofMatrix (ketMinusPow m))).comp
        ((CPMMap.ofMatrix I).tensor (CPMMap.discard m)) =
      ((CPMMap.ofMatrix (diagOracleMulti f)).comp (CPMMap.ofMatrix I)).tensor
        ((CPMMap.ofMatrix (ketMinusPow m)).comp (CPMMap.discard m)) :=
    cpmProp.tensor_comp _ _ _ _
  rw [hassoc, CPMMap.ofMatrix_comp, diagOracleMulti_from_quantumOracle, ← CPMMap.ofMatrix_tensor,
    htensor, CPMMap.ofMatrix_comp, Matrix.one_mul,
    CPMMap.ofMatrix_comp_discard_of_isometry (ketMinusPow_isometry m)]
  have hdisc0 : CPMMap.discard 0 = CPMMap.ofMatrix (1 : Matrix (BitString 0) (BitString 0) ℂ) := by
    apply CPMMap.ext_apply; intro ρ; ext u v
    rw [CPMMap.discard_apply, CPMMap.ofMatrix_apply, Matrix.one_mul, Matrix.conjTranspose_one,
      Matrix.mul_one, Matrix.trace, Finset.sum_eq_single u]
    · simp [eq_bitString_zero u v]
    · intro w _ hw; exact absurd (eq_bitString_zero w u) hw
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hdisc0]

end Papers.arxiv_2104_01043
