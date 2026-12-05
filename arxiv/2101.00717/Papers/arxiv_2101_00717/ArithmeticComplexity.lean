module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ozgur Ceyhan, "Algorithmic Complexities in
   Backpropagation and Tropical Neural Networks", arXiv:2101.00717,
   https://arxiv.org/abs/2101.00717. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Tropical.MaslovDequantization
public import CslibFrontier.Algorithms.Lean.Query.Arith.MatMul
public import CslibFrontier.Computability.Circuit.Boolean.Karatsuba
public import CslibFrontier.Computability.Circuit.Boolean.Word

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Backpropagation Chains, Bit-Level Arithmetic Complexity, and Tropical Linear Algebra

This module formalizes Section 2 (`§2.1`–`§2.3`) and the algebraic/complexity results of Section
`4.2` (`\eqref{eqn_iteration}`, Corollary 4.2.3, Remark 4.2.4, and Remark 4.2.5) of
`arXiv:2101.00717` under standard Lean axioms:

* **Section 2.1 (`\eqref{eqn_error}`, `main.tex:158-160`)**: Iterated backpropagation matrix chain
  `D^{(k)} W^{(k+1)} ⋯ D^{(l)} W^{(l+1)} E` over any semiring `R`.
* **Section 2.2 (`main.tex:178-180`)**: Rectangular schoolbook matrix multiplication of `n × m`
  and `m × p` matrices in the `Cslib.Query` arithmetic query model with exact `n * m * p`
  multiplications and `n * (m - 1) * p` additions (`O(n m p)`).
* **Section 2.3 (`main.tex:216-229`)**: Boolean circuit gate complexities of `w`-bit addition
  (`≤ 12 w + 1 = O(w)`), `w`-bit unsigned `max` and `min` (`≤ 9 w + 2 = O(w)`), exact worst-case
  (`≤ w`) and average-case (`2 - 2^{1 - w} < 2 = O(1)`) MSB-to-LSB bit comparisons for `max`, and
  Karatsuba `w`-bit multiplication (`≤ 1257 w^{log_2 3} + 1` with `log_2 3 > 1`).
* **Section 4.2 (`\eqref{eqn_iteration}`, Corollary 4.2.3, Remarks 4.2.4–4.2.5,
  `main.tex:510-563`)**: Tropical matrix sum and product over `MaxTropical (WithBot ℝ)`, tropical
  backpropagation update, strict lower arithmetic/bit-operation complexity relative to vanilla
  backpropagation, the `128`-bit (`2^7` vs `2^14`) constant-factor comparison, and non-invertibility
  of finite-entry tropical matrices for `n ≥ 2`.
-/

public section

namespace Papers.arxiv_2101_00717

open PaperLib
open scoped PaperLib.Tropical

/-! ### Section 2.2: Rectangular matrix multiplication in the arithmetic query model -/

section RectangularMatMul

/-- Tabulate an `n × p` matrix of `Cslib.FreeM` query programs in row-major order. -/
def tabulateRectMatrix {Q : Type → Type} {α : Type} (n p : ℕ)
    (f : Fin n → Fin p → Cslib.FreeM Q α) : Cslib.FreeM Q (Matrix (Fin n) (Fin p) α) :=
  Matrix.of <$> Cslib.FreeM.tabulate n fun i ↦ Cslib.FreeM.tabulate p (f i)

theorem eval_tabulateRectMatrix {Q : Type → Type} {α : Type}
    (oracle : {ι : Type} → Q ι → ι) (n p : ℕ) (f : Fin n → Fin p → Cslib.FreeM Q α) :
    (tabulateRectMatrix n p f).eval oracle = Matrix.of fun i j ↦ (f i j).eval oracle := by
  simp only [tabulateRectMatrix, Cslib.FreeM.eval_map, Cslib.FreeM.eval_tabulate]

theorem cost_tabulateRectMatrix {Q : Type → Type} {α T : Type} [AddCommMonoid T]
    (oracle : {ι : Type} → Q ι → ι) (weight : {ι : Type} → Q ι → T) (n p : ℕ)
    (f : Fin n → Fin p → Cslib.FreeM Q α) :
    (tabulateRectMatrix n p f).cost oracle weight =
      ∑ i : Fin n, ∑ j : Fin p, (f i j).cost oracle weight := by
  simp only [tabulateRectMatrix, Cslib.FreeM.cost_map, Cslib.FreeM.cost_tabulate]

/-- Schoolbook multiplication of an `n × m` matrix and an `m × p` matrix in the `Cslib.Query`
arithmetic query model (`main.tex:178-180`). -/
def rectSchoolbookMatMul {S : Type} [Zero S] (n m p : ℕ)
    (A : Matrix (Fin n) (Fin m) S) (B : Matrix (Fin m) (Fin p) S) :
    Cslib.FreeM (Cslib.Query.ArithQuery S) (Matrix (Fin n) (Fin p) S) :=
  tabulateRectMatrix n p fun i j ↦ Cslib.Query.schoolbookDot m (A i) (fun k ↦ B k j)

/-- Honest evaluation of `rectSchoolbookMatMul` computes the exact matrix product `A * B`. -/
theorem eval_rectSchoolbookMatMul {S : Type} [NonUnitalNonAssocSemiring S]
    (oracle : {ι : Type} → Cslib.Query.ArithQuery S ι → ι)
    (hadd : ∀ a b, oracle (.add a b) = a + b)
    (hmul : ∀ a b, oracle (.mul a b) = a * b)
    (n m p : ℕ) (A : Matrix (Fin n) (Fin m) S) (B : Matrix (Fin m) (Fin p) S) :
    (rectSchoolbookMatMul n m p A B).eval oracle = A * B := by
  rw [rectSchoolbookMatMul, eval_tabulateRectMatrix]
  ext i j
  rw [Matrix.of_apply, Cslib.Query.eval_schoolbookDot oracle hadd hmul, Matrix.mul_apply]

/-- Exact weighted query cost of `rectSchoolbookMatMul`: `n * p * (m * cMul + (m - 1) * cAdd)`. -/
theorem cost_rectSchoolbookMatMul {S : Type} [Zero S]
    (oracle : {ι : Type} → Cslib.Query.ArithQuery S ι → ι)
    (cAdd cMul n m p : ℕ) (A : Matrix (Fin n) (Fin m) S) (B : Matrix (Fin m) (Fin p) S) :
    (rectSchoolbookMatMul n m p A B).cost oracle (Cslib.Query.ArithQuery.weight cAdd cMul) =
      n * p * (m * cMul + (m - 1) * cAdd) := by
  simp only [rectSchoolbookMatMul, cost_tabulateRectMatrix, Cslib.Query.cost_schoolbookDot,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-- Rectangular schoolbook matrix multiplication of `n × m` and `m × p` matrices performs at most
`2 * (n * m * p)` total scalar arithmetic queries (`O(n m p)`, `main.tex:178-180`). -/
theorem totalQueries_rectSchoolbookMatMul_le {S : Type} [Zero S]
    (oracle : {ι : Type} → Cslib.Query.ArithQuery S ι → ι)
    (n m p : ℕ) (A : Matrix (Fin n) (Fin m) S) (B : Matrix (Fin m) (Fin p) S) :
    (rectSchoolbookMatMul n m p A B).cost oracle (Cslib.Query.ArithQuery.weight 1 1) ≤
      2 * (n * m * p) := by
  rw [cost_rectSchoolbookMatMul]
  have hm : m * 1 + (m - 1) * 1 ≤ 2 * m := by omega
  calc
    n * p * (m * 1 + (m - 1) * 1) ≤ n * p * (2 * m) := Nat.mul_le_mul_left (n * p) hm
    _ = 2 * (n * m * p) := by ring

end RectangularMatMul

/-! ### Section 2.1: Iterated backpropagation matrix chain (`\eqref{eqn_error}`) -/

section BackpropChain

/-- Row-wise diagonal scaling `(D * M)_{i, j} = d_i * M_{i, j}` representing multiplication on the
left by the diagonal activation-derivative matrix `D^{(k)}` (`main.tex:158-163`). -/
def diagLeftMul {R : Type*} [Mul R] {m n : ℕ} (d : Fin m → R) (M : Matrix (Fin m) (Fin n) R) :
    Matrix (Fin m) (Fin n) R :=
  Matrix.of fun i j ↦ d i * M i j

/-- `diagLeftMul d M` agrees with multiplication by `Matrix.diagonal d`. -/
theorem diagLeftMul_eq_diagonal_mul {R : Type*} [NonUnitalNonAssocSemiring R] {m n : ℕ}
    (d : Fin m → R) (M : Matrix (Fin m) (Fin n) R) :
    diagLeftMul d M = Matrix.diagonal d * M := by
  ext i j
  simp [diagLeftMul, Matrix.mul_apply, Matrix.diagonal_apply]

/-- Query-model computation of `diagLeftMul d M`, performing `m * n` scalar multiplications and
`0` additions. -/
def queryDiagLeftMul {S : Type} (m n : ℕ) (d : Fin m → S) (M : Matrix (Fin m) (Fin n) S) :
    Cslib.FreeM (Cslib.Query.ArithQuery S) (Matrix (Fin m) (Fin n) S) :=
  tabulateRectMatrix m n fun i j ↦ Cslib.Query.ArithQuery.doMul (d i) (M i j)

theorem eval_queryDiagLeftMul {S : Type} [Mul S]
    (oracle : {ι : Type} → Cslib.Query.ArithQuery S ι → ι)
    (hmul : ∀ a b, oracle (.mul a b) = a * b)
    (m n : ℕ) (d : Fin m → S) (M : Matrix (Fin m) (Fin n) S) :
    (queryDiagLeftMul m n d M).eval oracle = diagLeftMul d M := by
  rw [queryDiagLeftMul, eval_tabulateRectMatrix]
  ext i j
  simp [diagLeftMul, Cslib.Query.ArithQuery.doMul, hmul]

theorem cost_queryDiagLeftMul {S : Type}
    (oracle : {ι : Type} → Cslib.Query.ArithQuery S ι → ι)
    (cAdd cMul m n : ℕ) (d : Fin m → S) (M : Matrix (Fin m) (Fin n) S) :
    (queryDiagLeftMul m n d M).cost oracle (Cslib.Query.ArithQuery.weight cAdd cMul) =
      m * n * cMul := by
  simp only [queryDiagLeftMul, cost_tabulateRectMatrix, Cslib.Query.ArithQuery.doMul,
    Cslib.FreeM.cost_lift, Cslib.Query.ArithQuery.weight, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  ring

/-- Multi-layer backpropagation chain `(D^{(k)}, W^{(k+1)}), …, (D^{(l)}, W^{(l+1)})` from layer
dimension `inDim` to last-layer dimension `outDim` over a scalar type `R` (`main.tex:158-163`). -/
inductive BackpropChain (R : Type*) : ℕ → ℕ → Type _
  | single {m p : ℕ} (d : Fin m → R) (W : Matrix (Fin m) (Fin p) R) : BackpropChain R m p
  | cons {m n p : ℕ} (d : Fin m → R) (W : Matrix (Fin m) (Fin n) R)
      (rest : BackpropChain R n p) : BackpropChain R m p

/-- Evaluates the backpropagated error product
`D^{(k)} W^{(k+1)} ⋯ D^{(l)} W^{(l+1)} E` (`\eqref{eqn_error}`, `main.tex:158-160`). -/
def evalBackpropChain {R : Type*} [NonUnitalNonAssocSemiring R] {m p q : ℕ} :
    BackpropChain R m p → Matrix (Fin p) (Fin q) R → Matrix (Fin m) (Fin q) R
  | .single d W, E => diagLeftMul d (W * E)
  | .cons d W rest, E => diagLeftMul d (W * evalBackpropChain rest E)

/-- Evaluates the backpropagation chain as an explicit `Cslib.Query` arithmetic query program. -/
def queryBackpropChain {S : Type} [Zero S] {m p q : ℕ} :
    BackpropChain S m p → Matrix (Fin p) (Fin q) S →
      Cslib.FreeM (Cslib.Query.ArithQuery S) (Matrix (Fin m) (Fin q) S)
  | @BackpropChain.single _ m p d W, E => do
    let WE ← rectSchoolbookMatMul m p q W E
    queryDiagLeftMul m q d WE
  | @BackpropChain.cons _ m n _ d W rest, E => do
    let tail ← queryBackpropChain rest E
    let Wtail ← rectSchoolbookMatMul m n q W tail
    queryDiagLeftMul m q d Wtail

/-- Total number of semiring multiplications performed by `queryBackpropChain`. -/
def chainMulCount {R : Type*} {m p : ℕ} : BackpropChain R m p → ℕ → ℕ
  | @BackpropChain.single _ m p _ _, q => m * q * p + m * q
  | @BackpropChain.cons _ m n _ _ _ rest, q => chainMulCount rest q + (m * q * n + m * q)

/-- Total number of semiring additions performed by `queryBackpropChain`. -/
def chainAddCount {R : Type*} {m p : ℕ} : BackpropChain R m p → ℕ → ℕ
  | @BackpropChain.single _ m p _ _, q => m * q * (p - 1)
  | @BackpropChain.cons _ m n _ _ _ rest, q => chainAddCount rest q + m * q * (n - 1)

/-- Predicate that all layer widths in a `BackpropChain` are strictly positive. -/
def AllLayerDimsPos {R : Type*} {m p : ℕ} : BackpropChain R m p → Prop
  | @BackpropChain.single _ m p _ _ => 0 < m ∧ 0 < p
  | @BackpropChain.cons _ m n _ _ _ rest => 0 < m ∧ 0 < n ∧ AllLayerDimsPos rest

theorem chainMulCount_pos {R : Type*} {m p q : ℕ} (chain : BackpropChain R m p)
    (hdims : AllLayerDimsPos chain) (hq : 0 < q) :
    0 < chainMulCount chain q := by
  induction chain with
  | @single m p _ _ =>
    rcases hdims with ⟨hm, _⟩
    have hmq : 0 < m * q := Nat.mul_pos hm hq
    dsimp only [chainMulCount]
    omega
  | @cons m n p _ _ rest ih =>
    rcases hdims with ⟨hm, _, hrest⟩
    have hmq : 0 < m * q := Nat.mul_pos hm hq
    dsimp only [chainMulCount]
    omega

/-- Honest evaluation of `queryBackpropChain` computes `evalBackpropChain` over any semiring `S`
(including both `ℝ` and `MaxTropical (WithBot ℝ)`). -/
theorem eval_queryBackpropChain {S : Type} [NonUnitalNonAssocSemiring S]
    (oracle : {ι : Type} → Cslib.Query.ArithQuery S ι → ι)
    (hadd : ∀ a b, oracle (.add a b) = a + b)
    (hmul : ∀ a b, oracle (.mul a b) = a * b)
    {m p q : ℕ} (chain : BackpropChain S m p) (E : Matrix (Fin p) (Fin q) S) :
    (queryBackpropChain chain E).eval oracle = evalBackpropChain chain E := by
  induction chain with
  | single d W =>
    simp [queryBackpropChain, evalBackpropChain,
      eval_rectSchoolbookMatMul oracle hadd hmul, eval_queryDiagLeftMul oracle hmul]
  | cons d W rest ih =>
    simp [queryBackpropChain, evalBackpropChain, ih,
      eval_rectSchoolbookMatMul oracle hadd hmul, eval_queryDiagLeftMul oracle hmul]

/-- Exact weighted query cost of `queryBackpropChain`:
`chainMulCount chain q * cMul + chainAddCount chain q * cAdd`. -/
theorem cost_queryBackpropChain {S : Type} [Zero S]
    (oracle : {ι : Type} → Cslib.Query.ArithQuery S ι → ι)
    (cAdd cMul : ℕ) {m p q : ℕ} (chain : BackpropChain S m p) (E : Matrix (Fin p) (Fin q) S) :
    (queryBackpropChain chain E).cost oracle (Cslib.Query.ArithQuery.weight cAdd cMul) =
      chainMulCount chain q * cMul + chainAddCount chain q * cAdd := by
  induction chain with
  | single d W =>
    simp only [queryBackpropChain, Cslib.FreeM.cost_bind, cost_rectSchoolbookMatMul,
      cost_queryDiagLeftMul, chainMulCount, chainAddCount]
    ring
  | cons d W rest ih =>
    simp only [queryBackpropChain, Cslib.FreeM.cost_bind, ih, cost_rectSchoolbookMatMul,
      cost_queryDiagLeftMul, chainMulCount, chainAddCount]
    ring

end BackpropChain

/-! ### Section 2.3: Bit-level complexities of `add`, `max`/`min`, and multiplication -/

section BitOperations

/-- Unsigned `w`-bit addition `a + b mod 2^w` on concatenated `w + w`-bit strings
(`main.tex:216-218`). -/
def addBits (w : ℕ) (x : Cslib.BitString (w + w)) : Cslib.BitString w :=
  fun i ↦ ((Cslib.BitString.equivBitVec (Cslib.BitString.fstBits x) +
    Cslib.BitString.equivBitVec (Cslib.BitString.sndBits x)) : BitVec w).getLsbD i.val

/-- Unsigned `w`-bit maximum `max a b` on concatenated `w + w`-bit strings (`main.tex:218-220`). -/
def maxBits (w : ℕ) (x : Cslib.BitString (w + w)) : Cslib.BitString w :=
  let a : BitVec w := Cslib.BitString.equivBitVec (Cslib.BitString.fstBits x)
  let b : BitVec w := Cslib.BitString.equivBitVec (Cslib.BitString.sndBits x)
  fun i ↦ (if a.ult b then b else a).getLsbD i.val

/-- Unsigned `w`-bit minimum `min a b` on concatenated `w + w`-bit strings (`main.tex:218-220`). -/
def minBits (w : ℕ) (x : Cslib.BitString (w + w)) : Cslib.BitString w :=
  let a : BitVec w := Cslib.BitString.equivBitVec (Cslib.BitString.fstBits x)
  let b : BitVec w := Cslib.BitString.equivBitVec (Cslib.BitString.sndBits x)
  fun i ↦ (if a.ult b then a else b).getLsbD i.val

/-- `addBits w` computes exact `w`-bit unsigned modular addition. -/
theorem val_equivFin_addBits (w : ℕ) (x : Cslib.BitString (w + w)) :
    (Cslib.BitString.equivFin w (addBits w x) : ℕ) =
      ((Cslib.BitString.equivFin w (Cslib.BitString.fstBits x) : ℕ) +
        (Cslib.BitString.equivFin w (Cslib.BitString.sndBits x) : ℕ)) % 2 ^ w := by
  unfold addBits
  rw [← Cslib.BitString.toNat_equivBitVec_eq_equivFin,
    Cslib.BitString.equivBitVec_getLsbD, BitVec.toNat_add,
    Cslib.BitString.toNat_equivBitVec_eq_equivFin,
    Cslib.BitString.toNat_equivBitVec_eq_equivFin]

/-- `maxBits w` computes the exact unsigned maximum of two `w`-bit numbers. -/
theorem val_equivFin_maxBits (w : ℕ) (x : Cslib.BitString (w + w)) :
    (Cslib.BitString.equivFin w (maxBits w x) : ℕ) =
      max (Cslib.BitString.equivFin w (Cslib.BitString.fstBits x) : ℕ)
        (Cslib.BitString.equivFin w (Cslib.BitString.sndBits x) : ℕ) := by
  unfold maxBits
  dsimp only
  set a : BitVec w := Cslib.BitString.equivBitVec (Cslib.BitString.fstBits x)
  set b : BitVec w := Cslib.BitString.equivBitVec (Cslib.BitString.sndBits x)
  rw [← Cslib.BitString.toNat_equivBitVec_eq_equivFin,
    Cslib.BitString.equivBitVec_getLsbD,
    ← Cslib.BitString.toNat_equivBitVec_eq_equivFin,
    ← Cslib.BitString.toNat_equivBitVec_eq_equivFin]
  by_cases h : a.ult b
  · simp only [h]
    have hlt : a.toNat < b.toNat := BitVec.ult_iff_lt.mp h
    exact (Nat.max_eq_right (le_of_lt hlt)).symm
  · simp only [h]
    have hge : b.toNat ≤ a.toNat := not_lt.mp fun hlt ↦ h (BitVec.ult_iff_lt.mpr hlt)
    exact (Nat.max_eq_left hge).symm

/-- `minBits w` computes the exact unsigned minimum of two `w`-bit numbers. -/
theorem val_equivFin_minBits (w : ℕ) (x : Cslib.BitString (w + w)) :
    (Cslib.BitString.equivFin w (minBits w x) : ℕ) =
      min (Cslib.BitString.equivFin w (Cslib.BitString.fstBits x) : ℕ)
        (Cslib.BitString.equivFin w (Cslib.BitString.sndBits x) : ℕ) := by
  unfold minBits
  dsimp only
  set a : BitVec w := Cslib.BitString.equivBitVec (Cslib.BitString.fstBits x)
  set b : BitVec w := Cslib.BitString.equivBitVec (Cslib.BitString.sndBits x)
  rw [← Cslib.BitString.toNat_equivBitVec_eq_equivFin,
    Cslib.BitString.equivBitVec_getLsbD,
    ← Cslib.BitString.toNat_equivBitVec_eq_equivFin,
    ← Cslib.BitString.toNat_equivBitVec_eq_equivFin]
  by_cases h : a.ult b
  · simp only [h]
    have hlt : a.toNat < b.toNat := BitVec.ult_iff_lt.mp h
    exact (Nat.min_eq_left (le_of_lt hlt)).symm
  · simp only [h]
    have hge : b.toNat ≤ a.toNat := not_lt.mp fun hlt ↦ h (BitVec.ult_iff_lt.mpr hlt)
    exact (Nat.min_eq_right hge).symm

private def fstBitVec (w : ℕ) (x : Cslib.BitString (w + w)) : BitVec w :=
  Cslib.BitString.equivBitVec (Cslib.BitString.fstBits x)

private def sndBitVec (w : ℕ) (x : Cslib.BitString (w + w)) : BitVec w :=
  Cslib.BitString.equivBitVec (Cslib.BitString.sndBits x)

private lemma fstBitVec_getLsbD_mem_inputs (w : ℕ) (i : Fin w) :
    (fun x ↦ (fstBitVec w x).getLsbD i.val) ∈ Cslib.Circuits.inputs (w + w) := by
  refine ⟨Fin.castAdd w i, funext fun x ↦ ?_⟩
  simp only [fstBitVec, Cslib.BitString.getLsbD_equivBitVec, Cslib.BitString.fstBits_apply]

private lemma sndBitVec_getLsbD_mem_inputs (w : ℕ) (i : Fin w) :
    (fun x ↦ (sndBitVec w x).getLsbD i.val) ∈ Cslib.Circuits.inputs (w + w) := by
  refine ⟨Fin.natAdd w i, funext fun x ↦ ?_⟩
  simp only [sndBitVec, Cslib.BitString.getLsbD_equivBitVec, Cslib.BitString.sndBits_apply]

/-- Schoolbook ripple-carry addition of two `w`-bit numbers has Boolean circuit complexity
at most `12 * w + 1` (`O(w)`, `main.tex:216-218`). -/
theorem complexity_addBits_le (w : ℕ) :
    Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation (addBits w) ≤ 12 * w + 1 := by
  have hsyn := Cslib.Circuits.Synthesis.word_add (fstBitVec w) (sndBitVec w)
    (fstBitVec_getLsbD_mem_inputs w) (sndBitVec_getLsbD_mem_inputs w)
  have hsub : Set.range (fun i : Fin w ↦ fun x ↦ addBits w x i) ⊆
      Cslib.Circuits.Boolean.wordWires (fun x ↦ fstBitVec w x + sndBitVec w x) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨i, rfl⟩
  obtain ⟨c, hc, hsize⟩ := Cslib.Circuits.Synthesis.exists_circuit_outputs
    (hsyn.mono Set.Subset.rfl hsub le_rfl)
  exact (Cslib.Circuits.complexity_le_of_computes c hc).trans hsize

/-- Deciding the maximum of two `w`-bit numbers has Boolean circuit complexity at most
`9 * w + 2` (`O(w)` worst-case bound, `main.tex:218-220`). -/
theorem complexity_maxBits_le (w : ℕ) :
    Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation (maxBits w) ≤ 9 * w + 2 := by
  let flag : Cslib.BooleanFunction (w + w) := fun x ↦ (fstBitVec w x).ult (sndBitVec w x)
  have hult := Cslib.Circuits.Synthesis.word_ult (fstBitVec w) (sndBitVec w)
    (fstBitVec_getLsbD_mem_inputs w) (sndBitVec_getLsbD_mem_inputs w)
  have hmux := Cslib.Circuits.Synthesis.word_mux
    (s := Cslib.Circuits.inputs (w + w) ∪ {flag})
    (sndBitVec w) (fstBitVec w) flag (Or.inr rfl)
    (fun i ↦ Or.inl (sndBitVec_getLsbD_mem_inputs w i))
    (fun i ↦ Or.inl (fstBitVec_getLsbD_mem_inputs w i))
  have hsub : Set.range (fun i : Fin w ↦ fun x ↦ maxBits w x i) ⊆
      Cslib.Circuits.Boolean.wordWires (fun x ↦ if flag x then sndBitVec w x else fstBitVec w x)
        := by
    rintro _ ⟨i, rfl⟩
    exact ⟨i, rfl⟩
  obtain ⟨c, hc, hsize⟩ := Cslib.Circuits.Synthesis.exists_circuit_outputs
    ((hult.trans hmux).mono Set.Subset.rfl hsub (by omega : (5 * w + 2) + 4 * w ≤ 9 * w + 2))
  exact (Cslib.Circuits.complexity_le_of_computes c hc).trans hsize

/-- Deciding the minimum of two `w`-bit numbers has Boolean circuit complexity at most
`9 * w + 2` (`O(w)` worst-case bound, `main.tex:218-220`). -/
theorem complexity_minBits_le (w : ℕ) :
    Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation (minBits w) ≤ 9 * w + 2 := by
  let flag : Cslib.BooleanFunction (w + w) := fun x ↦ (fstBitVec w x).ult (sndBitVec w x)
  have hult := Cslib.Circuits.Synthesis.word_ult (fstBitVec w) (sndBitVec w)
    (fstBitVec_getLsbD_mem_inputs w) (sndBitVec_getLsbD_mem_inputs w)
  have hmux := Cslib.Circuits.Synthesis.word_mux
    (s := Cslib.Circuits.inputs (w + w) ∪ {flag})
    (fstBitVec w) (sndBitVec w) flag (Or.inr rfl)
    (fun i ↦ Or.inl (fstBitVec_getLsbD_mem_inputs w i))
    (fun i ↦ Or.inl (sndBitVec_getLsbD_mem_inputs w i))
  have hsub : Set.range (fun i : Fin w ↦ fun x ↦ minBits w x i) ⊆
      Cslib.Circuits.Boolean.wordWires (fun x ↦ if flag x then fstBitVec w x else sndBitVec w x)
        := by
    rintro _ ⟨i, rfl⟩
    exact ⟨i, rfl⟩
  obtain ⟨c, hc, hsize⟩ := Cslib.Circuits.Synthesis.exists_circuit_outputs
    ((hult.trans hmux).mono Set.Subset.rfl hsub (by omega : (5 * w + 2) + 4 * w ≤ 9 * w + 2))
  exact (Cslib.Circuits.complexity_le_of_computes c hc).trans hsize

/-- Most-significant-bit-first comparison algorithm returning the lexicographically larger of two
`w`-bit words `Fin w → Bool` (`main.tex:218-220`). -/
def msbMaxSelect : ∀ (w : ℕ), (Fin w → Bool) → (Fin w → Bool) → (Fin w → Bool)
  | 0, x, _ => x
  | w + 1, x, y =>
    if x 0 != y 0 then
      if x 0 then x else y
    else
      Fin.cons (x 0) (msbMaxSelect w (fun i ↦ x i.succ) (fun i ↦ y i.succ))

/-- Number of bit comparisons performed by `msbMaxSelect` before terminating on the first
differing bit from MSB to LSB (`main.tex:219-220`). -/
def msbMaxSteps : ∀ (w : ℕ), (Fin w → Bool) → (Fin w → Bool) → ℕ
  | 0, _, _ => 0
  | w + 1, x, y =>
    if x 0 != y 0 then 1
    else 1 + msbMaxSteps w (fun i ↦ x i.succ) (fun i ↦ y i.succ)

/-- Big-endian unsigned integer value of a `w`-bit MSB-first word `Fin w → Bool`. -/
def msbToNat : ∀ (w : ℕ), (Fin w → Bool) → ℕ
  | 0, _ => 0
  | w + 1, x => (if x 0 then 2 ^ w else 0) + msbToNat w (fun i ↦ x i.succ)

private lemma msbToNat_lt_two_pow : ∀ (w : ℕ) (x : Fin w → Bool), msbToNat w x < 2 ^ w
  | 0, _ => by simp [msbToNat]
  | w + 1, x => by
    have ih := msbToNat_lt_two_pow w (fun i ↦ x i.succ)
    simp only [msbToNat, Nat.pow_succ]
    cases x 0 <;> simp <;> omega

/-- `msbMaxSelect` computes the exact unsigned maximum with respect to `msbToNat`. -/
theorem msbToNat_msbMaxSelect : ∀ (w : ℕ) (x y : Fin w → Bool),
    msbToNat w (msbMaxSelect w x y) = max (msbToNat w x) (msbToNat w y)
  | 0, x, y => by simp [msbToNat]
  | w + 1, x, y => by
    have hx_lt := msbToNat_lt_two_pow w (fun i ↦ x i.succ)
    have hy_lt := msbToNat_lt_two_pow w (fun i ↦ y i.succ)
    have ih := msbToNat_msbMaxSelect w (fun i ↦ x i.succ) (fun i ↦ y i.succ)
    cases hx0 : x 0 <;> cases hy0 : y 0
    · simp [msbMaxSelect, msbToNat, hx0, hy0, ih]
    · simp only [msbMaxSelect, hx0, hy0]
      change msbToNat (w + 1) y = max (msbToNat (w + 1) x) (msbToNat (w + 1) y)
      have hle : msbToNat (w + 1) x ≤ msbToNat (w + 1) y := by
        simp [msbToNat, hx0, hy0]
        omega
      exact (Nat.max_eq_right hle).symm
    · simp only [msbMaxSelect, hx0, hy0]
      change msbToNat (w + 1) x = max (msbToNat (w + 1) x) (msbToNat (w + 1) y)
      have hle : msbToNat (w + 1) y ≤ msbToNat (w + 1) x := by
        simp [msbToNat, hx0, hy0]
        omega
      exact (Nat.max_eq_left hle).symm
    · simp [msbMaxSelect, msbToNat, hx0, hy0, ih, Nat.add_max_add_left]

/-- Worst-case upper bound on MSB-to-LSB `max` bit comparisons: `msbMaxSteps w x y ≤ w` (`O(w)`,
`main.tex:218-219`). -/
theorem msbMaxSteps_le : ∀ (w : ℕ) (x y : Fin w → Bool), msbMaxSteps w x y ≤ w
  | 0, _, _ => le_rfl
  | w + 1, x, y => by
    simp only [msbMaxSteps]
    split_ifs
    · omega
    · have ih := msbMaxSteps_le w (fun i ↦ x i.succ) (fun i ↦ y i.succ)
      omega

/-- Exact closed-form sum of MSB-to-LSB bit comparisons across all `4^w` pairs of `w`-bit words:
`(∑ x, ∑ y, msbMaxSteps w x y) + 2 * 2^w = 2 * 4^w`. -/
theorem sum_msbMaxSteps_add_eq : ∀ (w : ℕ),
    (∑ x : Fin w → Bool, ∑ y : Fin w → Bool, msbMaxSteps w x y) + 2 * 2 ^ w = 2 * 4 ^ w
  | 0 => by
    simp [msbMaxSteps]
  | w + 1 => by
    have ih := sum_msbMaxSteps_add_eq w
    let e' : (Bool × (Fin w → Bool)) ≃ (Fin (w + 1) → Bool) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun f ↦ (f 0, fun i ↦ f i.succ)
        left_inv := fun ⟨b, g⟩ ↦ by simp
        right_inv := fun f ↦ by
          ext i
          refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp }
    have hsum : (∑ x : Fin (w + 1) → Bool, ∑ y : Fin (w + 1) → Bool, msbMaxSteps (w + 1) x y) =
        4 ^ (w + 1) + 2 * (∑ x : Fin w → Bool, ∑ y : Fin w → Bool, msbMaxSteps w x y) := by
      rw [← Equiv.sum_comp e']
      simp_rw [← Equiv.sum_comp e']
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      have hcard : Fintype.card (Fin w → Bool) = 2 ^ w := by simp
      have h4 : (2 ^ w) * (2 ^ w) = 4 ^ w := by
        calc
          2 ^ w * 2 ^ w = (2 * 2) ^ w := (Nat.mul_pow 2 2 w).symm
          _ = 4 ^ w := rfl
      have hpow4 : 4 ^ (w + 1) = 4 * 4 ^ w := by ring
      have hbf : (false != true) = true := rfl
      have hbt : (true != false) = true := rfl
      have hff : (false != false) = false := rfl
      have htt : (true != true) = false := rfl
      simp only [e', Equiv.coe_fn_mk, Fintype.sum_bool, msbMaxSteps, Fin.cons_zero, Fin.cons_succ,
        hbf, hbt, hff, htt, Bool.false_eq_true, ↓reduceIte, Finset.sum_const, Finset.card_univ,
        hcard, smul_eq_mul, Finset.sum_add_distrib]
      linarith [h4, hpow4]
    rw [hsum]
    have hpow2 : 2 ^ (w + 1) = 2 * 2 ^ w := by ring
    have hpow4 : 4 ^ (w + 1) = 4 * 4 ^ w := by ring
    omega

/-- Average-case complexity of `max` over uniformly random `w`-bit inputs is strictly less than
`2` bit comparisons (`2 - 2^{1 - w} < 2`, hence `O(1)` independent of `w`, `main.tex:220`). -/
theorem average_msbMaxSteps_lt_two (w : ℕ) :
    ((∑ x : Fin w → Bool, ∑ y : Fin w → Bool, msbMaxSteps w x y : ℕ) : ℝ) / (4 ^ w : ℝ) < 2 := by
  have h4pos : (0 : ℝ) < (4 ^ w : ℝ) := by positivity
  have h2pos : (0 : ℝ) < (2 * 2 ^ w : ℝ) := by positivity
  have hid : ((∑ x : Fin w → Bool, ∑ y : Fin w → Bool, msbMaxSteps w x y : ℕ) : ℝ) +
      (2 * 2 ^ w : ℝ) = 2 * (4 ^ w : ℝ) := by
    exact_mod_cast sum_msbMaxSteps_add_eq w
  rw [div_lt_iff₀ h4pos]
  linarith

/-- Recall of Karatsuba Boolean circuit complexity bound `O(w^{log_2 3})` (`main.tex:224-225`)
from `CslibFrontier.Computability.Circuit.Boolean.Karatsuba`, paired with `1 < log_2 3`. -/
theorem karatsuba_mulBits_complexity_bound (w : ℕ) :
    (Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
        (Cslib.Circuits.Boolean.mulBits w) : ℝ) ≤
      1257 * (w : ℝ) ^ Real.logb 2 3 + 1 ∧
    (1 : ℝ) < Real.logb 2 3 := by
  refine ⟨Cslib.Circuits.Boolean.complexity_mulBits_le_rpow w, ?_⟩
  rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  exact Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)

end BitOperations

/-! ### Section 4.2: Tropical matrices, tropical backpropagation `(9)`, Corollary 4.2.3,
and Remarks 4.2.4–4.2.5 -/

section TropicalBackpropagation

/-- Tropical matrix sum `A ⊕_∞ B` on `m × n` matrices over `MaxTropical (WithBot ℝ)`
(`main.tex:511-515`). -/
noncomputable abbrev tropicalMatrixSum {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) (MaxTropical (WithBot ℝ))) :
    Matrix (Fin m) (Fin n) (MaxTropical (WithBot ℝ)) :=
  A + B

/-- Entrywise evaluation of `tropicalMatrixSum`: `(A ⊕_∞ B)_{i, j} = max(A_{i, j}, B_{i, j})`. -/
theorem untrop_tropicalMatrixSum_apply {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) (MaxTropical (WithBot ℝ))) (i : Fin m) (j : Fin n) :
    MaxTropical.untrop (tropicalMatrixSum A B i j) =
      max (MaxTropical.untrop (A i j)) (MaxTropical.untrop (B i j)) := by
  rfl

/-- Tropical matrix product `A ⊗_∞ B` of `m × n` and `n × p` matrices over
`MaxTropical (WithBot ℝ)` (`main.tex:516-521`). -/
noncomputable abbrev tropicalMatrixProd {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) (MaxTropical (WithBot ℝ)))
    (B : Matrix (Fin n) (Fin p) (MaxTropical (WithBot ℝ))) :
    Matrix (Fin m) (Fin p) (MaxTropical (WithBot ℝ)) :=
  A * B

/-- Entrywise evaluation of `tropicalMatrixProd` on finite real matrices:
`(A ⊗_∞ B)_{i, j} = sup_k (A_{i, k} + B_{k, j})` (`main.tex:519-521`). -/
theorem untrop_tropicalMatrixProd_real_apply {m n p : ℕ} (hn : 0 < n)
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (i : Fin m) (j : Fin p) :
    MaxTropical.untrop
      (tropicalMatrixProd
        (A.map fun r ↦ MaxTropical.trop (r : WithBot ℝ))
        (B.map fun r ↦ MaxTropical.trop (r : WithBot ℝ)) i j) =
      ((Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun k : Fin n ↦ A i k + B k j) : ℝ) : WithBot ℝ) := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  rw [tropicalMatrixProd, Matrix.mul_apply]
  have huntrop : ∀ s : Finset (Fin n),
      MaxTropical.untrop (∑ k ∈ s,
        MaxTropical.trop (A i k : WithBot ℝ) * MaxTropical.trop (B k j : WithBot ℝ)) =
      s.sup (fun k ↦ ((A i k + B k j : ℝ) : WithBot ℝ)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => rfl
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sup_insert, MaxTropical.untrop_add, ih,
        MaxTropical.untrop_mul, MaxTropical.untrop_trop, MaxTropical.untrop_trop,
        WithBot.coe_add]
  simp only [Matrix.map_apply]
  rw [huntrop, ← Finset.sup'_eq_sup hne]
  have hcoe : Finset.univ.sup' hne (fun k : Fin n ↦ ((A i k + B k j : ℝ) : WithBot ℝ)) =
      ((Finset.univ.sup' hne (fun k : Fin n ↦ A i k + B k j) : ℝ) : WithBot ℝ) := by
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro k hk
      exact WithBot.coe_le_coe.mpr (Finset.le_sup' (fun k : Fin n ↦ A i k + B k j) hk)
    · obtain ⟨k₀, hk₀, hmax⟩ := Finset.exists_mem_eq_sup' hne (fun k : Fin n ↦ A i k + B k j)
      rw [hmax]
      exact Finset.le_sup' (fun k : Fin n ↦ ((A i k + B k j : ℝ) : WithBot ℝ)) hk₀
  exact hcoe

/-- Tropical gradient-descent / backpropagation update (`\eqref{eqn_iteration}`,
`main.tex:526-531`):
`W^{(k)}_{new} =
  W^{(k)} ⊕_∞ ((-ε) ⊗_∞ (D^{(k)} ⊗_∞ W^{(k+1)} ⊗_∞ ⋯ ⊗_∞ D^{(l)} ⊗_∞ W^{(l+1)} ⊗_∞ E))`. -/
noncomputable def tropicalBackpropUpdate {m p q : ℕ}
    (W : Matrix (Fin m) (Fin q) (MaxTropical (WithBot ℝ)))
    (ε : ℝ)
    (chain : BackpropChain (MaxTropical (WithBot ℝ)) m p)
    (E : Matrix (Fin p) (Fin q) (MaxTropical (WithBot ℝ))) :
    Matrix (Fin m) (Fin q) (MaxTropical (WithBot ℝ)) :=
  W + (evalBackpropChain chain E).map (fun x ↦ MaxTropical.trop ((-ε : ℝ) : WithBot ℝ) * x)

/-- Map a real-valued `BackpropChain` entrywise into `MaxTropical (WithBot ℝ)`. -/
def tropicalizeChain {m p : ℕ} :
    BackpropChain ℝ m p → BackpropChain (MaxTropical (WithBot ℝ)) m p
  | .single d W =>
    .single (fun i ↦ MaxTropical.trop (d i : WithBot ℝ))
      (W.map fun r ↦ MaxTropical.trop (r : WithBot ℝ))
  | .cons d W rest =>
    .cons (fun i ↦ MaxTropical.trop (d i : WithBot ℝ))
      (W.map fun r ↦ MaxTropical.trop (r : WithBot ℝ))
      (tropicalizeChain rest)

@[simp]
theorem chainMulCount_tropicalizeChain {m p : ℕ} (chain : BackpropChain ℝ m p) (q : ℕ) :
    chainMulCount (tropicalizeChain chain) q = chainMulCount chain q := by
  induction chain <;> simp [tropicalizeChain, chainMulCount, *]

@[simp]
theorem chainAddCount_tropicalizeChain {m p : ℕ} (chain : BackpropChain ℝ m p) (q : ℕ) :
    chainAddCount (tropicalizeChain chain) q = chainAddCount chain q := by
  induction chain <;> simp [tropicalizeChain, chainAddCount, *]

/-- **Corollary 4.2.3 (`main.tex:537-540`)**: Evaluating the tropical backpropagation chain in
`\eqref{eqn_iteration}` eliminates all classical scalar multiplications (`0` scalar multiplications,
charging scalar addition cost `cAdd` for each tropical product `⊗_∞` and scalar maximum cost `cMax`
for each tropical sum `⊕_∞`), yielding strictly lower total arithmetic complexity than vanilla
backpropagation `\eqref{eqn_error}` whenever all layer dimensions are positive, `cAdd < cMul`, and
`cMax ≤ cAdd` (for example on `w`-bit schoolbook arithmetic for every `w ≥ 2`, where `cMax = w`,
`cAdd = w`, and `cMul = w ^ 2`). -/
theorem corollary_4_2_3_tropical_backprop_lower_complexity {m p q : ℕ}
    (chain : BackpropChain ℝ m p) (hdims : AllLayerDimsPos chain) (hq : 0 < q)
    (E : Matrix (Fin p) (Fin q) ℝ)
    (oracleReal : {ι : Type} → Cslib.Query.ArithQuery ℝ ι → ι)
    (oracleTrop : {ι : Type} → Cslib.Query.ArithQuery (MaxTropical (WithBot ℝ)) ι → ι)
    {cMax cAdd cMul : ℕ} (hMaxAdd : cMax ≤ cAdd) (hAddMul : cAdd < cMul) :
    (queryBackpropChain (tropicalizeChain chain)
        (E.map fun r ↦ MaxTropical.trop (r : WithBot ℝ))).cost
      oracleTrop (Cslib.Query.ArithQuery.weight cMax cAdd) <
    (queryBackpropChain chain E).cost
      oracleReal (Cslib.Query.ArithQuery.weight cAdd cMul) := by
  rw [cost_queryBackpropChain, cost_queryBackpropChain,
    chainMulCount_tropicalizeChain, chainAddCount_tropicalizeChain]
  have hmul_pos : 0 < chainMulCount chain q := chainMulCount_pos chain hdims hq
  have h₁ : chainMulCount chain q * cAdd < chainMulCount chain q * cMul :=
    Nat.mul_lt_mul_of_pos_left hAddMul hmul_pos
  have h₂ : chainAddCount chain q * cMax ≤ chainAddCount chain q * cAdd :=
    Nat.mul_le_mul_left (chainAddCount chain q) hMaxAdd
  omega

/-- Concrete `w`-bit specialization of Corollary 4.2.3 using the proven De Morgan Boolean circuit
gate upper bounds `12 w + 1` for addition and `9 w + 2` for `max` versus schoolbook `w^2`
multiplication (`w ≥ 13`). -/
theorem corollary_4_2_3_bit_gate_specialization {m p q w : ℕ}
    (chain : BackpropChain ℝ m p) (hdims : AllLayerDimsPos chain) (hq : 0 < q) (hw : 13 ≤ w)
    (E : Matrix (Fin p) (Fin q) ℝ)
    (oracleReal : {ι : Type} → Cslib.Query.ArithQuery ℝ ι → ι)
    (oracleTrop : {ι : Type} → Cslib.Query.ArithQuery (MaxTropical (WithBot ℝ)) ι → ι) :
    (queryBackpropChain (tropicalizeChain chain)
        (E.map fun r ↦ MaxTropical.trop (r : WithBot ℝ))).cost
      oracleTrop (Cslib.Query.ArithQuery.weight (9 * w + 2) (12 * w + 1)) <
    (queryBackpropChain chain E).cost
      oracleReal (Cslib.Query.ArithQuery.weight (12 * w + 1) (w ^ 2)) :=
  corollary_4_2_3_tropical_backprop_lower_complexity chain hdims hq E oracleReal oracleTrop
    (by omega) (by nlinarith)

/-- **Remark 4.2.4 (`main.tex:548-556`)**: On a machine with fixed `128`-bit (`2^7`-bit) registers,
both classical and tropical `n × n` schoolbook matrix multiplications perform `n^3` scalar
semiring multiplications (`O(n^3)`), with scalar-product bit-cost constant factor `(2^7)^2 = 2^14`
under schoolbook `w^2` multiplication versus `2^7` under tropical `w`-bit addition. -/
theorem remark_4_2_4_register_128_constant_factor (n : ℕ) (hn : 0 < n)
    (A B : Matrix (Fin n) (Fin n) ℝ)
    (oracleReal : {ι : Type} → Cslib.Query.ArithQuery ℝ ι → ι)
    (oracleTrop : {ι : Type} → Cslib.Query.ArithQuery (MaxTropical (WithBot ℝ)) ι → ι) :
    let w : ℕ := 128
    (Cslib.Query.schoolbookMatMul n
        (A.map fun r ↦ MaxTropical.trop (r : WithBot ℝ))
        (B.map fun r ↦ MaxTropical.trop (r : WithBot ℝ))).cost
      oracleTrop (Cslib.Query.ArithQuery.weight 0 w) = 2 ^ 7 * n ^ 3 ∧
    (Cslib.Query.schoolbookMatMul n A B).cost
      oracleReal (Cslib.Query.ArithQuery.weight 0 (w ^ 2)) = 2 ^ 14 * n ^ 3 ∧
    2 ^ 7 * n ^ 3 < 2 ^ 14 * n ^ 3 := by
  dsimp only
  rw [Cslib.Query.cost_schoolbookMatMul, Cslib.Query.cost_schoolbookMatMul]
  refine ⟨by ring, by ring, ?_⟩
  have hn3 : 0 < n ^ 3 := Nat.pow_pos hn
  nlinarith

/-- **Remark 4.2.5 (`main.tex:558-563`)**: For `n ≥ 2`, no `n × n` matrix with finite real entries
admits an inverse in the tropical matrix semiring `Matrix (Fin n) (Fin n) (MaxTropical (WithBot ℝ))`
(and general invertible matrices over `MaxTropical (WithBot ℝ)` are restricted to tropical monomial
matrices by `PaperLib.Tropical.isUnit_matrix_maxTropical_iff`). -/
theorem remark_4_2_5_tropical_matrix_not_invertible {n : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    ¬ IsUnit (A.map fun r ↦ MaxTropical.trop (r : WithBot ℝ)) := by
  have _instNontriv : Nontrivial (Fin n) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
  refine PaperLib.Tropical.not_isUnit_matrix_maxTropical_of_forall_ne_zero fun i j ↦ ?_
  simp

/-- Non-vacuity witness for `BackpropChain` and Corollary 4.2.3 on a 2-layer `2 × 3 × 2` network. -/
theorem nonvacuous_backpropChain_two_layer :
    ∃ (chain : BackpropChain ℝ 2 2), AllLayerDimsPos chain ∧ 0 < chainMulCount chain 1 := by
  let W₁ : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of fun i j ↦ (i.val + j.val + 1 : ℝ)
  let W₂ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦ (i.val * 2 + j.val : ℝ)
  let c : BackpropChain ℝ 2 2 := .cons (fun _ ↦ 1) W₁ (.single (fun _ ↦ 1) W₂)
  have hd : AllLayerDimsPos c := ⟨by decide, by decide, by decide, by decide⟩
  exact ⟨c, hd, chainMulCount_pos c hd (by decide)⟩

end TropicalBackpropagation

end Papers.arxiv_2101_00717
