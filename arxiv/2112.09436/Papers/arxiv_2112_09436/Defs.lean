module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian van Daalen, Inigo Bermejo, Lianne
   Ippel, Andre Dekker, "Privacy preserving n-party scalar product protocol", arXiv:2112.09436,
   https://arxiv.org/abs/2112.09436, DOI: https://doi.org/10.1109/TPDS.2023.3238768. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Core Definitions for the $n$-Party Scalar Product Protocol

Formalizes the algebraic definitions from van Daalen, Ippel, Dekker, and Bermejo,
*Privacy Preserving $n$-Party Scalar Product Protocol* (`arXiv:2112.09436`, `main.tex`),
including:

* Diagonal-matrix representation `Matrix.diagonal` and diagonal-sum operator $\varphi$
  (`Matrix.trace`), together with the multilinear $n$-party scalar product `multiScalarProduct`
  (Section 2.2, `main.tex:206`; Section 2.5, `main.tex:253–254`).
* The original $2$-party scalar product protocol of Du and Zhan (2002) (Section 2.1,
  `main.tex:191–200`).
* The naïve and corrected $3$-party protocols (Sections 2.2–2.4, `main.tex:203–245`).
* The general $n$-party sequential party accumulation `partyAccumFinal`, leftover subset
  terms `leftoverMatrixTerm`, reduced $(n - |S| + 1)$-party subprotocol inputs
  `subprotocolVectors`, and the full recursive $n$-party protocol `nPartyEval` parameterized by
  a valid recursive randomness tree `ProtocolRandomness` (Section 2.5, `main.tex:247–268`).
* Literal-pseudocode variants capturing the sign, weighting, and subset-selection
  discrepancies in Algorithm 1 (`main.tex:270–313`) for formal comparison.

## Main definitions

* `Papers.arxiv_2112_09436.multiScalarProduct`: $n$-party scalar product
  $\sum_{k \in \iota} \prod_{i : \mathrm{Fin}\,n} D_{i,k}$.
* `Papers.arxiv_2112_09436.orderedMatrixProd`, `Papers.arxiv_2112_09436.diagProduct`:
  ordered matrix products over finite index sets and diagonal matrix product
  $\prod_{i : \mathrm{Fin}\,n} \mathbf{D}_i$, bridged to coordinate sums via
  `trace_mul_diagonal_eq_dotProduct` and `trace_mul_three_diagonal`.
* `Papers.arxiv_2112_09436.duZhanOutput`: output of the $2$-party Du–Zhan protocol.
* `Papers.arxiv_2112_09436.threePartyNaiveOutput`, `Papers.arxiv_2112_09436.threePartyOutput`:
  naïve and corrected $3$-party protocol outputs.
* `Papers.arxiv_2112_09436.partyAccumFinal`: result $u_n$ of the sequential $n$-party
  pass (Steps 9–10 of Section 2.5).
* `Papers.arxiv_2112_09436.subprotocolVectors`: reduced $(n - |S| + 1)$-party vector family
  with Merlin's merged random mask $\prod_{j \in S} \mathbf{R}_j$.
* `Papers.arxiv_2112_09436.ProtocolRandomness`, `Papers.arxiv_2112_09436.nPartyEval`:
  recursive randomness tree and complete $n$-party recursive scalar product protocol.
-/

public section

namespace Papers.arxiv_2112_09436

/-! ### Diagonal-matrix formulation and multilinear scalar product -/

/-- The $n$-party scalar product of vectors `D : Fin n → ι → R`, defined as
`∑ k : ι, ∏ i : Fin n, D i k` (Section 2.2, `main.tex:206`; Section 2.5, `main.tex:253`). -/
def multiScalarProduct {ι R : Type*} [Fintype ι] [CommSemiring R] {n : ℕ}
    (D : Fin n → ι → R) : R :=
  ∑ k : ι, ∏ i : Fin n, D i k

/-- Coordinatewise sum-of-products formula for `multiScalarProduct`. -/
theorem multiScalarProduct_eq_sum_prod {ι R : Type*} [Fintype ι] [CommSemiring R] {n : ℕ}
    (D : Fin n → ι → R) :
    multiScalarProduct D = ∑ k : ι, ∏ i : Fin n, D i k := by
  rw [multiScalarProduct]

/-- Ordered product of matrices `M i` over a finite set `s : Finset (Fin n)`, multiplied in
increasing index order via `Finset.sort (· ≤ ·)`. -/
def orderedMatrixProd {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R] {n : ℕ}
    (s : Finset (Fin n)) (M : Fin n → Matrix ι ι R) : Matrix ι ι R :=
  ((s.sort (· ≤ ·)).map M).prod

/-- Product of the $n$ diagonal matrices `Matrix.diagonal (D i)` associated to the parties'
private vectors `D : Fin n → ι → R` (Section 2.5, `main.tex:253`). -/
def diagProduct {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R] {n : ℕ}
    (D : Fin n → ι → R) : Matrix ι ι R :=
  orderedMatrixProd Finset.univ (fun i ↦ Matrix.diagonal (D i))

private theorem list_prod_diagonal {α ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (l : List α) (f : α → ι → R) :
    (l.map (fun i ↦ Matrix.diagonal (f i))).prod =
      Matrix.diagonal (fun k ↦ (l.map (fun i ↦ f i k)).prod) := by
  induction l with
  | nil =>
    ext a b
    by_cases h : a = b <;> simp [Matrix.diagonal, h]
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons, ih, Matrix.diagonal_mul_diagonal]

/-- The ordered product of diagonal matrices over any `s : Finset (Fin n)` equals the diagonal
matrix of coordinatewise products over `s`. -/
theorem orderedMatrixProd_diagonal {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    {n : ℕ} (s : Finset (Fin n)) (f : Fin n → ι → R) :
    orderedMatrixProd s (fun i ↦ Matrix.diagonal (f i)) =
      Matrix.diagonal (fun k ↦ ∏ i ∈ s, f i k) := by
  rw [orderedMatrixProd, list_prod_diagonal]
  congr 1
  funext k
  have hnd : (s.sort (· ≤ ·)).Nodup := s.sort_nodup (· ≤ ·)
  have htf : (s.sort (· ≤ ·)).toFinset = s := by
    ext x
    simp
  rw [← List.prod_toFinset _ hnd, htf]

/-- `diagProduct D` is the diagonal matrix whose `k`-th diagonal entry is `∏ i, D i k`. -/
theorem diagProduct_eq_diagonal {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R] {n : ℕ}
    (D : Fin n → ι → R) :
    diagProduct D = Matrix.diagonal (fun k ↦ ∏ i : Fin n, D i k) :=
  orderedMatrixProd_diagonal Finset.univ D

/-- The diagonal-sum operator $\varphi$ (`Matrix.trace`) applied to a product of diagonal
matrices equals the multilinear scalar product `multiScalarProduct D`
(Section 2.2, `main.tex:206`; Section 2.5, `main.tex:254`). -/
theorem trace_diagProduct {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R] {n : ℕ}
    (D : Fin n → ι → R) :
    Matrix.trace (diagProduct D) = multiScalarProduct D := by
  rw [diagProduct_eq_diagonal, Matrix.trace_diagonal, multiScalarProduct]

/-- For any `s : Finset (Fin n)`, the trace of `orderedMatrixProd s (Matrix.diagonal ∘ f)`
equals the sum of coordinatewise products over `s`. -/
theorem trace_orderedMatrixProd_diagonal {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    {n : ℕ} (s : Finset (Fin n)) (f : Fin n → ι → R) :
    Matrix.trace (orderedMatrixProd s (fun i ↦ Matrix.diagonal (f i))) =
      ∑ k : ι, ∏ i ∈ s, f i k := by
  rw [orderedMatrixProd_diagonal, Matrix.trace_diagonal]

/-- For two vectors, $\varphi(\mathbf{A} \cdot \mathbf{B}) = A \cdot B$ (`dotProduct A B`)
(Section 2.2, `main.tex:206`). -/
theorem trace_mul_diagonal_eq_dotProduct {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommSemiring R] (A B : ι → R) :
    Matrix.trace (Matrix.diagonal A * Matrix.diagonal B) = dotProduct A B := by
  rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, dotProduct]

/-- For $n = 2$, `multiScalarProduct ![A, B]` coincides with `dotProduct A B`. -/
theorem multiScalarProduct_fin2 {ι R : Type*} [Fintype ι] [CommSemiring R] (A B : ι → R) :
    multiScalarProduct ![A, B] = dotProduct A B := by
  simp [multiScalarProduct, Fin.prod_univ_two, dotProduct]

/-- For three vectors, $\varphi(\mathbf{A} \cdot \mathbf{B} \cdot \mathbf{C}) =
\sum_k A_k B_k C_k$ (Section 2.2, `main.tex:206`). -/
theorem trace_mul_three_diagonal {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (A B C : ι → R) :
    Matrix.trace (Matrix.diagonal A * Matrix.diagonal B * Matrix.diagonal C) =
      ∑ k : ι, A k * B k * C k := by
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]

/-- For $n = 3$, `multiScalarProduct ![A, B, C]` equals `∑ k, A k * B k * C k`. -/
theorem multiScalarProduct_fin3 {ι R : Type*} [Fintype ι] [CommSemiring R] (A B C : ι → R) :
    multiScalarProduct ![A, B, C] = ∑ k : ι, A k * B k * C k := by
  simp [multiScalarProduct, Fin.prod_univ_three, mul_assoc]

/-- The $2$-party scalar product of `D : Fin 2 → ι → R` equals `dotProduct (D 0) (D 1)`. -/
theorem multiScalarProduct_two {ι R : Type*} [Fintype ι] [CommSemiring R]
    (D : Fin 2 → ι → R) :
    multiScalarProduct D = dotProduct (D 0) (D 1) := by
  simp [multiScalarProduct, Fin.prod_univ_two, dotProduct]

/-! ### Section 2.1: Original $2$-party protocol (Du & Zhan 2002) -/

/-- Step 3 of the $2$-party Du–Zhan protocol (`main.tex:196`):
Bob computes $u = \hat{A} \cdot B + r_b - v_2$ with $\hat{A} = A + R_a$. -/
def duZhanStep3 {ι R : Type*} [Fintype ι] [CommRing R]
    (A B Ra : ι → R) (rb v₂ : R) : R :=
  dotProduct (A + Ra) B + rb - v₂

/-- Step 4 of the $2$-party Du–Zhan protocol (`main.tex:197`):
Alice computes $v_1 = u - (R_a \cdot \hat{B}) + r_a$ with $\hat{B} = B + R_b$. -/
def duZhanStep4 {ι R : Type*} [Fintype ι] [CommRing R]
    (A B Ra Rb : ι → R) (ra rb v₂ : R) : R :=
  duZhanStep3 A B Ra rb v₂ - dotProduct Ra (B + Rb) + ra

/-- Step 5 of the $2$-party Du–Zhan protocol (`main.tex:198`):
Bob computes the final output $v_1 + v_2$. -/
def duZhanOutput {ι R : Type*} [Fintype ι] [CommRing R]
    (A B Ra Rb : ι → R) (ra rb v₂ : R) : R :=
  duZhanStep4 A B Ra Rb ra rb v₂ + v₂

/-- Characterization of `duZhanStep3`. -/
theorem duZhanStep3_eq {ι R : Type*} [Fintype ι] [CommRing R]
    (A B Ra : ι → R) (rb v₂ : R) :
    duZhanStep3 A B Ra rb v₂ = dotProduct (A + Ra) B + rb - v₂ := by
  rw [duZhanStep3]

/-- Characterization of `duZhanStep4`. -/
theorem duZhanStep4_eq_step3 {ι R : Type*} [Fintype ι] [CommRing R]
    (A B Ra Rb : ι → R) (ra rb v₂ : R) :
    duZhanStep4 A B Ra Rb ra rb v₂ =
      duZhanStep3 A B Ra rb v₂ - dotProduct Ra (B + Rb) + ra := by
  rw [duZhanStep4]

/-- Characterization of `duZhanOutput`. -/
theorem duZhanOutput_eq_step4 {ι R : Type*} [Fintype ι] [CommRing R]
    (A B Ra Rb : ι → R) (ra rb v₂ : R) :
    duZhanOutput A B Ra Rb ra rb v₂ = duZhanStep4 A B Ra Rb ra rb v₂ + v₂ := by
  rw [duZhanOutput]

/-! ### Sections 2.2–2.4: Naïve and corrected $3$-party protocols -/

/-- Step 3 of the naïve $3$-party translation (`main.tex:215`):
Bob computes $u_1 = \varphi(\hat{\mathbf{A}} \cdot \hat{\mathbf{C}} \cdot \mathbf{B}) + r_b - v_2$.
-/
def threePartyNaiveU1 {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (A B C Ra Rc : ι → R) (rb v₂ : R) : R :=
  Matrix.trace
      ((Matrix.diagonal A + Matrix.diagonal Ra) *
        (Matrix.diagonal C + Matrix.diagonal Rc) * Matrix.diagonal B) +
    rb - v₂

/-- Step 4 of the naïve $3$-party translation (`main.tex:216`):
Alice computes $u_2 = u_1 - \varphi(\mathbf{R}_a \cdot \hat{\mathbf{B}} \cdot \hat{\mathbf{C}})
+ r_a$. -/
def threePartyNaiveU2 {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (A B C Ra Rb Rc : ι → R) (ra rb v₂ : R) : R :=
  threePartyNaiveU1 A B C Ra Rc rb v₂ -
    Matrix.trace
      (Matrix.diagonal Ra * (Matrix.diagonal B + Matrix.diagonal Rb) *
        (Matrix.diagonal C + Matrix.diagonal Rc)) +
    ra

/-- Step 5 of the naïve $3$-party translation (`main.tex:217`):
Claire computes $u_3 = u_2 - \varphi(\mathbf{R}_c \cdot \hat{\mathbf{A}} \cdot \hat{\mathbf{B}})
+ r_c$. -/
def threePartyNaiveU3 {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (A B C Ra Rb Rc : ι → R) (ra rb rc v₂ : R) : R :=
  threePartyNaiveU2 A B C Ra Rb Rc ra rb v₂ -
    Matrix.trace
      (Matrix.diagonal Rc * (Matrix.diagonal A + Matrix.diagonal Ra) *
        (Matrix.diagonal B + Matrix.diagonal Rb)) +
    rc

/-- Step 6 of the naïve $3$-party translation (`main.tex:218`): Bob computes $u_3 + v_2$. -/
def threePartyNaiveOutput {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (A B C Ra Rb Rc : ι → R) (ra rb rc v₂ : R) : R :=
  threePartyNaiveU3 A B C Ra Rb Rc ra rb rc v₂ + v₂

/-- Step 3 of the corrected $3$-party protocol (`main.tex:238`):
Bob computes
$u_1 = \varphi(\hat{\mathbf{A}} \cdot \hat{\mathbf{C}} \cdot \mathbf{B}) + 2 r_b - v_2$. -/
def threePartyU1 {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (A B C Ra Rc : ι → R) (rb v₂ : R) : R :=
  Matrix.trace
      ((Matrix.diagonal A + Matrix.diagonal Ra) *
        (Matrix.diagonal C + Matrix.diagonal Rc) * Matrix.diagonal B) +
    2 * rb - v₂

/-- Step 4 of the corrected $3$-party protocol (`main.tex:239`):
Alice computes $u_2 = u_1 - \varphi(\mathbf{R}_a \cdot \hat{\mathbf{B}} \cdot \hat{\mathbf{C}})
+ 2 r_a$. -/
def threePartyU2 {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (A B C Ra Rb Rc : ι → R) (ra rb v₂ : R) : R :=
  threePartyU1 A B C Ra Rc rb v₂ -
    Matrix.trace
      (Matrix.diagonal Ra * (Matrix.diagonal B + Matrix.diagonal Rb) *
        (Matrix.diagonal C + Matrix.diagonal Rc)) +
    2 * ra

/-- Step 5 of the corrected $3$-party protocol (`main.tex:240`):
Claire computes $u_3 = u_2 - \varphi(\mathbf{R}_c \cdot \hat{\mathbf{A}} \cdot \hat{\mathbf{B}})
+ 2 r_c$. -/
def threePartyU3 {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (A B C Ra Rb Rc : ι → R) (ra rb rc v₂ : R) : R :=
  threePartyU2 A B C Ra Rb Rc ra rb v₂ -
    Matrix.trace
      (Matrix.diagonal Rc * (Matrix.diagonal A + Matrix.diagonal Ra) *
        (Matrix.diagonal B + Matrix.diagonal Rb)) +
    2 * rc

/-- Sum of the three $2$-party leftover terms in the $3$-party protocol (`main.tex:241`):
$\varphi(\mathbf{A}\mathbf{R}_b\mathbf{R}_c) + \varphi(\mathbf{B}\mathbf{R}_a\mathbf{R}_c)
+ \varphi(\mathbf{C}\mathbf{R}_a\mathbf{R}_b)$. -/
def threePartyLeftovers {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (A B C Ra Rb Rc : ι → R) : R :=
  Matrix.trace (Matrix.diagonal A * Matrix.diagonal Rb * Matrix.diagonal Rc) +
    Matrix.trace (Matrix.diagonal B * Matrix.diagonal Ra * Matrix.diagonal Rc) +
    Matrix.trace (Matrix.diagonal C * Matrix.diagonal Ra * Matrix.diagonal Rb)

/-- Final output of the corrected $3$-party protocol (`main.tex:241–242`):
Claire adds the three leftover terms to $u_3$ and Bob adds $v_2$. -/
def threePartyOutput {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (A B C Ra Rb Rc : ι → R) (ra rb rc v₂ : R) : R :=
  threePartyU3 A B C Ra Rb Rc ra rb rc v₂ + threePartyLeftovers A B C Ra Rb Rc + v₂

/-- Unfolding identity for `threePartyNaiveOutput`. -/
theorem threePartyNaiveOutput_eq {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (A B C Ra Rb Rc : ι → R) (ra rb rc v₂ : R) :
    threePartyNaiveOutput A B C Ra Rb Rc ra rb rc v₂ =
      Matrix.trace
          ((Matrix.diagonal A + Matrix.diagonal Ra) *
            (Matrix.diagonal C + Matrix.diagonal Rc) * Matrix.diagonal B) -
        Matrix.trace
          (Matrix.diagonal Ra * (Matrix.diagonal B + Matrix.diagonal Rb) *
            (Matrix.diagonal C + Matrix.diagonal Rc)) -
        Matrix.trace
          (Matrix.diagonal Rc * (Matrix.diagonal A + Matrix.diagonal Ra) *
            (Matrix.diagonal B + Matrix.diagonal Rb)) +
        (ra + rb + rc) := by
  dsimp only [threePartyNaiveOutput, threePartyNaiveU3, threePartyNaiveU2, threePartyNaiveU1]
  ring

/-- Unfolding identity for `threePartyU3`. -/
theorem threePartyU3_eq {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (A B C Ra Rb Rc : ι → R) (ra rb rc v₂ : R) :
    threePartyU3 A B C Ra Rb Rc ra rb rc v₂ =
      Matrix.trace
          ((Matrix.diagonal A + Matrix.diagonal Ra) *
            (Matrix.diagonal C + Matrix.diagonal Rc) * Matrix.diagonal B) -
        Matrix.trace
          (Matrix.diagonal Ra * (Matrix.diagonal B + Matrix.diagonal Rb) *
            (Matrix.diagonal C + Matrix.diagonal Rc)) -
        Matrix.trace
          (Matrix.diagonal Rc * (Matrix.diagonal A + Matrix.diagonal Ra) *
            (Matrix.diagonal B + Matrix.diagonal Rb)) +
        2 * (ra + rb + rc) - v₂ := by
  dsimp only [threePartyU3, threePartyU2, threePartyU1]
  ring

/-- Characterization of `threePartyOutput` in terms of `threePartyU3` and `threePartyLeftovers`. -/
theorem threePartyOutput_eq {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (A B C Ra Rb Rc : ι → R) (ra rb rc v₂ : R) :
    threePartyOutput A B C Ra Rb Rc ra rb rc v₂ =
      threePartyU3 A B C Ra Rb Rc ra rb rc v₂ + threePartyLeftovers A B C Ra Rb Rc + v₂ := by
  rw [threePartyOutput]

/-- Characterization of `threePartyLeftovers`. -/
theorem threePartyLeftovers_eq {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (A B C Ra Rb Rc : ι → R) :
    threePartyLeftovers A B C Ra Rb Rc =
      Matrix.trace (Matrix.diagonal A * Matrix.diagonal Rb * Matrix.diagonal Rc) +
        Matrix.trace (Matrix.diagonal B * Matrix.diagonal Ra * Matrix.diagonal Rc) +
        Matrix.trace (Matrix.diagonal C * Matrix.diagonal Ra * Matrix.diagonal Rb) := by
  rw [threePartyLeftovers]

/-! ### Section 2.5: General $n$-party algebraic pass and recursive protocol -/

/-- The masked diagonal matrix $\hat{\mathbf{D}}_i = \mathbf{D}_i + \mathbf{R}_i$ shared by
party `i` in Step 7 of Section 2.5 (`main.tex:258`). -/
def maskedDiag {ι R : Type*} [DecidableEq ι] [CommRing R] {n : ℕ}
    (D Rvec : Fin n → ι → R) (i : Fin n) : Matrix ι ι R :=
  Matrix.diagonal (D i) + Matrix.diagonal (Rvec i)

/-- `maskedDiag D Rvec i` equals the diagonal matrix of `D i + Rvec i`. -/
theorem maskedDiag_eq_diagonal {ι R : Type*} [DecidableEq ι] [CommRing R] {n : ℕ}
    (D Rvec : Fin n → ι → R) (i : Fin n) :
    maskedDiag D Rvec i = Matrix.diagonal (D i + Rvec i) := by
  simp [maskedDiag, Matrix.diagonal_add]

/-- The ordered product of `maskedDiag D Rvec` over `s` equals the diagonal matrix of
coordinatewise products `∏ i ∈ s, (D i k + Rvec i k)`. -/
theorem orderedMatrixProd_maskedDiag {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    {n : ℕ} (D Rvec : Fin n → ι → R) (s : Finset (Fin n)) :
    orderedMatrixProd s (maskedDiag D Rvec) =
      Matrix.diagonal (fun k ↦ ∏ i ∈ s, (D i k + Rvec i k)) := by
  have hfun : maskedDiag D Rvec = fun i ↦ Matrix.diagonal (D i + Rvec i) :=
    funext (maskedDiag_eq_diagonal D Rvec)
  rw [hfun, orderedMatrixProd_diagonal]
  rfl

/-- Sequential party accumulator $u_{k+1}$ after parties `0, ..., k` have acted in Steps 9–10
of Section 2.5 (`main.tex:260–261`), with configurable share multiplier `c` (`c = n - 1` for
the corrected protocol; `c = 1` for the naïve translation of Section 2.3, `main.tex:226`). -/
def partyAccumStepWith {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] {n : ℕ}
    (D Rvec : Fin n → ι → R) (r : Fin n → R) (c v₂ : R) : (k : ℕ) → k < n → R
  | 0, hk =>
      Matrix.trace
          (orderedMatrixProd (Finset.univ.erase ⟨0, hk⟩) (maskedDiag D Rvec) *
            Matrix.diagonal (D ⟨0, hk⟩)) +
        c * r ⟨0, hk⟩ - v₂
  | k + 1, hk =>
      partyAccumStepWith D Rvec r c v₂ k (Nat.lt_of_succ_lt hk) -
        Matrix.trace
          (orderedMatrixProd (Finset.univ.erase ⟨k + 1, hk⟩) (maskedDiag D Rvec) *
            Matrix.diagonal (Rvec ⟨k + 1, hk⟩)) +
        c * r ⟨k + 1, hk⟩

/-- Base step ($k = 0$) of `partyAccumStepWith`. -/
theorem partyAccumStepWith_zero {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] {n : ℕ}
    (D Rvec : Fin n → ι → R) (r : Fin n → R) (c v₂ : R) (hk : 0 < n) :
    partyAccumStepWith D Rvec r c v₂ 0 hk =
      Matrix.trace
          (orderedMatrixProd (Finset.univ.erase ⟨0, hk⟩) (maskedDiag D Rvec) *
            Matrix.diagonal (D ⟨0, hk⟩)) +
        c * r ⟨0, hk⟩ - v₂ := by
  rw [partyAccumStepWith]

/-- Recursive step ($k + 1$) of `partyAccumStepWith`. -/
theorem partyAccumStepWith_succ {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] {n : ℕ}
    (D Rvec : Fin n → ι → R) (r : Fin n → R) (c v₂ : R) (k : ℕ) (hk : k + 1 < n) :
    partyAccumStepWith D Rvec r c v₂ (k + 1) hk =
      partyAccumStepWith D Rvec r c v₂ k (Nat.lt_of_succ_lt hk) -
        Matrix.trace
          (orderedMatrixProd (Finset.univ.erase ⟨k + 1, hk⟩) (maskedDiag D Rvec) *
            Matrix.diagonal (Rvec ⟨k + 1, hk⟩)) +
        c * r ⟨k + 1, hk⟩ := by
  rw [partyAccumStepWith]

/-- Final sequential accumulator $u_n$ after all $n \ge 1$ parties complete Steps 9–10 of
Section 2.5 (`main.tex:260–261`) with share multiplier `n - 1`. -/
def partyAccumFinal {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] {n : ℕ}
    (D Rvec : Fin n → ι → R) (r : Fin n → R) (v₂ : R) (hn : 0 < n) : R :=
  partyAccumStepWith D Rvec r ((n - 1 : ℕ) : R) v₂ (n - 1) (Nat.sub_lt hn Nat.one_pos)

/-- Expression of `partyAccumFinal` via `partyAccumStepWith` at step `n - 1`. -/
theorem partyAccumFinal_eq_step {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] {n : ℕ}
    (D Rvec : Fin n → ι → R) (r : Fin n → R) (v₂ : R) (hn : 0 < n) :
    partyAccumFinal D Rvec r v₂ hn =
      partyAccumStepWith D Rvec r ((n - 1 : ℕ) : R) v₂ (n - 1) (Nat.sub_lt hn Nat.one_pos) := by
  rw [partyAccumFinal]

/-- Naïve $n$-party sequential accumulator using share multiplier `1` instead of `n - 1`
(Section 2.3, `main.tex:226`). -/
def naivePartyAccumFinal {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] {n : ℕ}
    (D Rvec : Fin n → ι → R) (r : Fin n → R) (v₂ : R) (hn : 0 < n) : R :=
  partyAccumStepWith D Rvec r 1 v₂ (n - 1) (Nat.sub_lt hn Nat.one_pos)

private theorem partyAccumStepWith_eq_sum {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    {n : ℕ} (D Rvec : Fin n → ι → R) (r : Fin n → R) (c v₂ : R) :
    ∀ (k : ℕ) (hk : k < n),
      partyAccumStepWith D Rvec r c v₂ k hk =
        Matrix.trace
            (orderedMatrixProd
                (Finset.univ.erase ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le k) hk⟩)
                (maskedDiag D Rvec) *
              Matrix.diagonal (D ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le k) hk⟩)) -
          (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < i.val ∧ i.val ≤ k),
            Matrix.trace
              (orderedMatrixProd (Finset.univ.erase i) (maskedDiag D Rvec) *
                Matrix.diagonal (Rvec i))) +
          c * (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val ≤ k), r i) - v₂
  | 0, hk => by
      have hfilt0 :
          Finset.univ.filter (fun i : Fin n ↦ 0 < i.val ∧ i.val ≤ 0) = ∅ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        omega
      have hfilt1 :
          Finset.univ.filter (fun i : Fin n ↦ i.val ≤ 0) = {⟨0, hk⟩} := by
        ext i
        simp [Fin.ext_iff]
      rw [partyAccumStepWith, hfilt0, hfilt1, Finset.sum_empty, sub_zero, Finset.sum_singleton]
  | k + 1, hk => by
      have ih := partyAccumStepWith_eq_sum D Rvec r c v₂ k (Nat.lt_of_succ_lt hk)
      have hmem1 :
          (⟨k + 1, hk⟩ : Fin n) ∉
            Finset.univ.filter (fun i : Fin n ↦ 0 < i.val ∧ i.val ≤ k) := by
        simp
      have hmem2 :
          (⟨k + 1, hk⟩ : Fin n) ∉
            Finset.univ.filter (fun i : Fin n ↦ i.val ≤ k) := by
        simp
      have hset1 :
          Finset.univ.filter (fun i : Fin n ↦ 0 < i.val ∧ i.val ≤ k + 1) =
            insert ⟨k + 1, hk⟩ (Finset.univ.filter (fun i : Fin n ↦ 0 < i.val ∧ i.val ≤ k)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hset2 :
          Finset.univ.filter (fun i : Fin n ↦ i.val ≤ k + 1) =
            insert ⟨k + 1, hk⟩ (Finset.univ.filter (fun i : Fin n ↦ i.val ≤ k)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      rw [partyAccumStepWith, ih, hset1, hset2, Finset.sum_insert hmem1, Finset.sum_insert hmem2]
      ring

/-- Closed-form telescoping identity for `partyAccumStepWith` at `k = n - 1`. -/
theorem partyAccumStepWith_last {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] {n : ℕ}
    (D Rvec : Fin n → ι → R) (r : Fin n → R) (c v₂ : R) (hn : 0 < n) :
    partyAccumStepWith D Rvec r c v₂ (n - 1) (Nat.sub_lt hn Nat.one_pos) =
      Matrix.trace
          (orderedMatrixProd (Finset.univ.erase ⟨0, hn⟩) (maskedDiag D Rvec) *
            Matrix.diagonal (D ⟨0, hn⟩)) -
        (∑ i ∈ Finset.univ.erase ⟨0, hn⟩,
          Matrix.trace
            (orderedMatrixProd (Finset.univ.erase i) (maskedDiag D Rvec) *
              Matrix.diagonal (Rvec i))) +
        c * (∑ i : Fin n, r i) - v₂ := by
  rw [partyAccumStepWith_eq_sum]
  have h1 :
      Finset.univ.filter (fun i : Fin n ↦ 0 < i.val ∧ i.val ≤ n - 1) =
        Finset.univ.erase ⟨0, hn⟩ := by
    ext i
    have hi : i.val < n := i.isLt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true, ne_eq,
      Fin.ext_iff]
    omega
  have h2 : Finset.univ.filter (fun i : Fin n ↦ i.val ≤ n - 1) = Finset.univ := by
    ext i
    have hi : i.val < n := i.isLt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  rw [h1, h2]

/-- Closed-form telescoping identity for `partyAccumFinal`. -/
theorem partyAccumFinal_eq {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] {n : ℕ}
    (D Rvec : Fin n → ι → R) (r : Fin n → R) (v₂ : R) (hn : 0 < n) :
    partyAccumFinal D Rvec r v₂ hn =
      Matrix.trace
          (orderedMatrixProd (Finset.univ.erase ⟨0, hn⟩) (maskedDiag D Rvec) *
            Matrix.diagonal (D ⟨0, hn⟩)) -
        (∑ i ∈ Finset.univ.erase ⟨0, hn⟩,
          Matrix.trace
            (orderedMatrixProd (Finset.univ.erase i) (maskedDiag D Rvec) *
              Matrix.diagonal (Rvec i))) +
        ((n - 1 : ℕ) : R) * (∑ i : Fin n, r i) - v₂ :=
  partyAccumStepWith_last D Rvec r ((n - 1 : ℕ) : R) v₂ hn

/-- Closed-form telescoping identity for `naivePartyAccumFinal`. -/
theorem naivePartyAccumFinal_eq {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] {n : ℕ}
    (D Rvec : Fin n → ι → R) (r : Fin n → R) (v₂ : R) (hn : 0 < n) :
    naivePartyAccumFinal D Rvec r v₂ hn =
      Matrix.trace
          (orderedMatrixProd (Finset.univ.erase ⟨0, hn⟩) (maskedDiag D Rvec) *
            Matrix.diagonal (D ⟨0, hn⟩)) -
        (∑ i ∈ Finset.univ.erase ⟨0, hn⟩,
          Matrix.trace
            (orderedMatrixProd (Finset.univ.erase i) (maskedDiag D Rvec) *
              Matrix.diagonal (Rvec i))) +
        (∑ i : Fin n, r i) - v₂ := by
  rw [naivePartyAccumFinal, partyAccumStepWith_last, one_mul]

/-- The family of leftover index subsets $S \subseteq \mathrm{Fin}\,n$ selecting $2 \le |S| < n$
random matrices $\mathbf{R}_j$ and $n - |S|$ private matrices $\mathbf{D}_i$
(Section 2.5, `main.tex:262`; Section 3.2, `main.tex:341`). -/
def leftoverSubsets (n : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter (fun S : Finset (Fin n) ↦ 2 ≤ S.card ∧ S.card < n)

/-- Membership characterization for `leftoverSubsets`. -/
theorem mem_leftoverSubsets_iff {n : ℕ} {S : Finset (Fin n)} :
    S ∈ leftoverSubsets n ↔ 2 ≤ S.card ∧ S.card < n := by
  simp [leftoverSubsets]

/-- Filter characterization of `leftoverSubsets`. -/
theorem leftoverSubsets_eq_filter (n : ℕ) :
    leftoverSubsets n = Finset.univ.filter (fun S : Finset (Fin n) ↦ 2 ≤ S.card ∧ S.card < n) := by
  rw [leftoverSubsets]

/-- The leftover scalar product term
$\varphi\left(\prod_{i \notin S} \mathbf{D}_i \cdot \prod_{j \in S} \mathbf{R}_j\right)$
associated to the subset `S` of random-mask indices (`main.tex:262`). -/
def leftoverMatrixTerm {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R] {n : ℕ}
    (D Rvec : Fin n → ι → R) (S : Finset (Fin n)) : R :=
  Matrix.trace
    (orderedMatrixProd Sᶜ (fun i ↦ Matrix.diagonal (D i)) *
      orderedMatrixProd S (fun j ↦ Matrix.diagonal (Rvec j)))

/-- Coordinatewise expansion of `leftoverMatrixTerm`. -/
theorem leftoverMatrixTerm_eq_sum {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    {n : ℕ} (D Rvec : Fin n → ι → R) (S : Finset (Fin n)) :
    leftoverMatrixTerm D Rvec S =
      ∑ k : ι, (∏ i ∈ Sᶜ, D i k) * (∏ j ∈ S, Rvec j k) := by
  rw [leftoverMatrixTerm, orderedMatrixProd_diagonal, orderedMatrixProd_diagonal,
    Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]

/-- The reduced $(n - |S| + 1)$-party subprotocol vector family corresponding to leftover
subset `S`: the first $n - |S|$ entries are the remaining data owners' vectors `D i`
(`i ∈ Sᶜ` in increasing index order), and the last entry is Merlin's merged random mask
`fun k ↦ ∏ j ∈ S, Rvec j k` (Section 2.3, `main.tex:228`; Section 2.5, `main.tex:263`). -/
noncomputable def subprotocolVectors {ι R : Type*} [CommSemiring R] {n : ℕ}
    (D Rvec : Fin n → ι → R) (S : Finset (Fin n)) : Fin (n - S.card + 1) → ι → R :=
  Fin.snoc
    (fun j : Fin (n - S.card) ↦
      D (Sᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin]) j))
    (fun k ↦ ∏ j ∈ S, Rvec j k)

/-- The multilinear scalar product of `subprotocolVectors D Rvec S` equals
`leftoverMatrixTerm D Rvec S`. -/
theorem multiScalarProduct_subprotocolVectors {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommSemiring R] {n : ℕ} (D Rvec : Fin n → ι → R) (S : Finset (Fin n)) :
    multiScalarProduct (subprotocolVectors D Rvec S) = leftoverMatrixTerm D Rvec S := by
  rw [multiScalarProduct, leftoverMatrixTerm_eq_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Fin.prod_univ_castSucc]
  simp only [subprotocolVectors, Fin.snoc_castSucc, Fin.snoc_last]
  congr 1
  have hcard : Sᶜ.card = n - S.card := by rw [Finset.card_compl, Fintype.card_fin]
  let e := Sᶜ.orderEmbOfFin hcard
  have hbij : (∏ j : Fin (n - S.card), D (e j) k) = ∏ i ∈ Sᶜ, D i k := by
    refine Finset.prod_bij (fun j _ ↦ e j) (fun j _ ↦ Finset.orderEmbOfFin_mem Sᶜ hcard j)
      (fun j₁ _ j₂ _ h ↦ e.injective h) (fun i hi ↦ ?_) (fun _ _ ↦ rfl)
    have hmem : i ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin]
      exact hi
    obtain ⟨j, rfl⟩ := hmem
    exact ⟨j, Finset.mem_univ j, rfl⟩
  exact hbij

/-! ### Recursive $n$-party protocol and randomness trees -/

/-- A valid recursive randomness tree for executing the $n$-party scalar product protocol
($n \ge 2$):
* `base`: $2$-party Du–Zhan commodity-server masks `(Ra, Rb)` and additive shares
  `ra + rb = Ra · Rb` together with Bob's blinding scalar `v₂`.
* `step`: for $n \ge 3$, Merlin's masks `Rvec`, additive shares
  `∑ i, r i = φ(∏ i, R_i)`, Party 1's blinding scalar `v₂`, and an independent valid
  randomness tree for every strictly smaller $(n - |S| + 1)$-party subprotocol
  (`2 ≤ |S| < n`). -/
inductive ProtocolRandomness (ι R : Type*) [Fintype ι] [DecidableEq ι] [CommRing R] :
    ℕ → Type _ where
  | base (Ra Rb : ι → R) (ra rb v₂ : R) (hshare : ra + rb = dotProduct Ra Rb) :
      ProtocolRandomness ι R 2
  | step {n : ℕ} (hn : 3 ≤ n) (Rvec : Fin n → ι → R) (r : Fin n → R) (v₂ : R)
      (hshare : (∑ i : Fin n, r i) = Matrix.trace (diagProduct Rvec))
      (sub : (S : Finset (Fin n)) → 2 ≤ S.card → S.card < n →
        ProtocolRandomness ι R (n - S.card + 1)) :
      ProtocolRandomness ι R n

/-- Full recursive execution of the $n$-party scalar product protocol (Section 2.5,
`main.tex:251–266`, incorporating the exact leftover multiplicities `(|S| - 1)` from
Section 3.2, `main.tex:343`, and additive leftover combination). -/
noncomputable def nPartyEval {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] :
    {n : ℕ} → (Fin n → ι → R) → ProtocolRandomness ι R n → R
  | 2, D, .base Ra Rb ra rb v₂ _ =>
      duZhanOutput (D 0) (D 1) Ra Rb ra rb v₂
  | n, D, .step hn Rvec r v₂ _ sub =>
      let u := partyAccumFinal D Rvec r v₂ (by omega)
      let corr :=
        ∑ S ∈ (leftoverSubsets n).attach,
          ((S.1.card - 1 : ℕ) : R) *
            nPartyEval (subprotocolVectors D Rvec S.1)
              (sub S.1 (mem_leftoverSubsets_iff.mp S.2).1 (mem_leftoverSubsets_iff.mp S.2).2)
      u + corr + v₂

/-- Evaluation of `nPartyEval` in the $2$-party base case. -/
theorem nPartyEval_base {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (D : Fin 2 → ι → R) (Ra Rb : ι → R) (ra rb v₂ : R)
    (hshare : ra + rb = dotProduct Ra Rb) :
    nPartyEval D (ProtocolRandomness.base Ra Rb ra rb v₂ hshare) =
      duZhanOutput (D 0) (D 1) Ra Rb ra rb v₂ := by
  rw [nPartyEval]

/-- Evaluation of `nPartyEval` in the recursive step ($n \ge 3$). -/
theorem nPartyEval_step {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] {n : ℕ}
    (D : Fin n → ι → R) (hn : 3 ≤ n) (Rvec : Fin n → ι → R) (r : Fin n → R) (v₂ : R)
    (hshare : (∑ i : Fin n, r i) = Matrix.trace (diagProduct Rvec))
    (sub : (S : Finset (Fin n)) → 2 ≤ S.card → S.card < n →
      ProtocolRandomness ι R (n - S.card + 1)) :
    nPartyEval D (ProtocolRandomness.step hn Rvec r v₂ hshare sub) =
      partyAccumFinal D Rvec r v₂ (by omega) +
        (∑ S ∈ (leftoverSubsets n).attach,
          ((S.1.card - 1 : ℕ) : R) *
            nPartyEval (subprotocolVectors D Rvec S.1)
              (sub S.1 (mem_leftoverSubsets_iff.mp S.2).1 (mem_leftoverSubsets_iff.mp S.2).2)) +
        v₂ := by
  rw [nPartyEval]

/-- Total number of protocol invocations (including the root and all recursive subprotocols)
executed by a randomness tree `rand : ProtocolRandomness ι R n`. -/
def ProtocolRandomness.nodeCount {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] :
    {n : ℕ} → ProtocolRandomness ι R n → ℕ
  | 2, .base _ _ _ _ _ _ => 1
  | n, .step _ _ _ _ _ sub =>
      1 + ∑ S ∈ (leftoverSubsets n).attach,
        (sub S.1 (mem_leftoverSubsets_iff.mp S.2).1 (mem_leftoverSubsets_iff.mp S.2).2).nodeCount

/-- Total number of messages (`n^2 + n` per $n$-party invocation, Section 3.2.1, `main.tex:348`)
sent across the entire recursion tree of `rand : ProtocolRandomness ι R n`. -/
def ProtocolRandomness.totalMessages {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] :
    {n : ℕ} → ProtocolRandomness ι R n → ℕ
  | 2, .base _ _ _ _ _ _ => 6
  | n, .step _ _ _ _ _ sub =>
      (n ^ 2 + n) + ∑ S ∈ (leftoverSubsets n).attach,
        (sub S.1 (mem_leftoverSubsets_iff.mp S.2).1
          (mem_leftoverSubsets_iff.mp S.2).2).totalMessages

/-- Evaluation of `ProtocolRandomness.nodeCount` in the $2$-party base case. -/
theorem ProtocolRandomness.nodeCount_base {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (Ra Rb : ι → R) (ra rb v₂ : R) (hshare : ra + rb = dotProduct Ra Rb) :
    (ProtocolRandomness.base Ra Rb ra rb v₂ hshare).nodeCount = 1 := by
  rw [ProtocolRandomness.nodeCount]

/-- Evaluation of `ProtocolRandomness.nodeCount` in the recursive step ($n \ge 3$). -/
theorem ProtocolRandomness.nodeCount_step {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    {n : ℕ} (hn : 3 ≤ n) (Rvec : Fin n → ι → R) (r : Fin n → R) (v₂ : R)
    (hshare : (∑ i : Fin n, r i) = Matrix.trace (diagProduct Rvec))
    (sub : (S : Finset (Fin n)) → 2 ≤ S.card → S.card < n →
      ProtocolRandomness ι R (n - S.card + 1)) :
    (ProtocolRandomness.step hn Rvec r v₂ hshare sub).nodeCount =
      1 + ∑ S ∈ (leftoverSubsets n).attach,
        (sub S.1 (mem_leftoverSubsets_iff.mp S.2).1 (mem_leftoverSubsets_iff.mp S.2).2).nodeCount :=
  by rw [ProtocolRandomness.nodeCount]

/-- Evaluation of `ProtocolRandomness.totalMessages` in the $2$-party base case. -/
theorem ProtocolRandomness.totalMessages_base {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] (Ra Rb : ι → R) (ra rb v₂ : R) (hshare : ra + rb = dotProduct Ra Rb) :
    (ProtocolRandomness.base Ra Rb ra rb v₂ hshare).totalMessages = 6 := by
  rw [ProtocolRandomness.totalMessages]

/-- Evaluation of `ProtocolRandomness.totalMessages` in the recursive step ($n \ge 3$). -/
theorem ProtocolRandomness.totalMessages_step {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] {n : ℕ} (hn : 3 ≤ n) (Rvec : Fin n → ι → R) (r : Fin n → R) (v₂ : R)
    (hshare : (∑ i : Fin n, r i) = Matrix.trace (diagProduct Rvec))
    (sub : (S : Finset (Fin n)) → 2 ≤ S.card → S.card < n →
      ProtocolRandomness ι R (n - S.card + 1)) :
    (ProtocolRandomness.step hn Rvec r v₂ hshare sub).totalMessages =
      (n ^ 2 + n) + ∑ S ∈ (leftoverSubsets n).attach,
        (sub S.1 (mem_leftoverSubsets_iff.mp S.2).1
          (mem_leftoverSubsets_iff.mp S.2).2).totalMessages := by
  rw [ProtocolRandomness.totalMessages]

/-- Canonical construction of a valid `ProtocolRandomness ι R n` for every $n \ge 2$ from a
mask value `a` and blinding scalar `v₂` (setting every mask entry to `a` and assigning the
entire trace sum to party `0`, ensuring non-vacuous inhabitation for arbitrary $n \ge 2$). -/
def ProtocolRandomness.uniformConst {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (a v₂ : R) : (n : ℕ) → 2 ≤ n → ProtocolRandomness ι R n
  | 0, hn => absurd hn (by omega)
  | 1, hn => absurd hn (by omega)
  | 2, _ =>
      ProtocolRandomness.base (fun _ ↦ a) (fun _ ↦ a)
        (dotProduct (fun _ : ι ↦ a) (fun _ : ι ↦ a)) 0 v₂ (by simp)
  | n + 3, _ =>
      let Rvec : Fin (n + 3) → ι → R := fun _ _ ↦ a
      let r : Fin (n + 3) → R := fun i ↦ if i.val = 0 then Matrix.trace (diagProduct Rvec) else 0
      ProtocolRandomness.step (by omega) Rvec r v₂
        (by
          rw [Finset.sum_eq_single (0 : Fin (n + 3))]
          · exact ite_eq_left rfl
          · intro b _ hb
            exact ite_eq_right (fun h ↦ hb (Fin.ext h))
          · intro h
            exact absurd (Finset.mem_univ _) h)
        (fun S hS1 hS2 ↦
          ProtocolRandomness.uniformConst a v₂ (n + 3 - S.card + 1) (by omega))
termination_by n _ => n
decreasing_by omega

/-! ### Literal pseudocode variants for Algorithm 1 comparison (`main.tex:270–313`) -/

/-- Literal sign variant of Algorithm 1 line 295 (`main.tex:295`), which subtracts the
subprotocol results (`y ← y - nPartyScalarProduct(subprotocol)`) instead of adding them. -/
def algorithm1SubtractedOutput {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] {n : ℕ}
    (D Rvec : Fin n → ι → R) (r : Fin n → R) (v₂ : R) (hn : 0 < n) : R :=
  partyAccumFinal D Rvec r v₂ hn -
    (∑ S ∈ leftoverSubsets n, ((S.card - 1 : ℕ) : R) * leftoverMatrixTerm D Rvec S) + v₂

/-- Formula for `algorithm1SubtractedOutput`. -/
theorem algorithm1SubtractedOutput_eq {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    {n : ℕ} (D Rvec : Fin n → ι → R) (r : Fin n → R) (v₂ : R) (hn : 0 < n) :
    algorithm1SubtractedOutput D Rvec r v₂ hn =
      partyAccumFinal D Rvec r v₂ hn -
        (∑ S ∈ leftoverSubsets n, ((S.card - 1 : ℕ) : R) * leftoverMatrixTerm D Rvec S) + v₂ := by
  rw [algorithm1SubtractedOutput]

/-- Unweighted additive variant of Algorithm 1 line 295 (`main.tex:295`), which adds each
distinct leftover subprotocol with coefficient `1` instead of `(|S| - 1)`. -/
def algorithm1UnweightedOutput {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] {n : ℕ}
    (D Rvec : Fin n → ι → R) (r : Fin n → R) (v₂ : R) (hn : 0 < n) : R :=
  partyAccumFinal D Rvec r v₂ hn +
    (∑ S ∈ leftoverSubsets n, leftoverMatrixTerm D Rvec S) + v₂

/-- Formula for `algorithm1UnweightedOutput`. -/
theorem algorithm1UnweightedOutput_eq {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    {n : ℕ} (D Rvec : Fin n → ι → R) (r : Fin n → R) (v₂ : R) (hn : 0 < n) :
    algorithm1UnweightedOutput D Rvec r v₂ hn =
      partyAccumFinal D Rvec r v₂ hn +
        (∑ S ∈ leftoverSubsets n, leftoverMatrixTerm D Rvec S) + v₂ := by
  rw [algorithm1UnweightedOutput]

/-- Literal subset family produced by `determineSubprotocols` in Algorithm 1 lines 303–309
(`main.tex:303–309`), which selects `k`-sized combinations of `D` for `2 ≤ k ≤ n - 1`
(corresponding to `n - k` random matrices `R_j`, with `1 ≤ n - k ≤ n - 2`). -/
def algorithm1SelectedDSubsets (n : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter (fun T : Finset (Fin n) ↦ 2 ≤ T.card ∧ T.card < n)

/-- Membership characterization for `algorithm1SelectedDSubsets`. -/
theorem mem_algorithm1SelectedDSubsets_iff {n : ℕ} {T : Finset (Fin n)} :
    T ∈ algorithm1SelectedDSubsets n ↔ 2 ≤ T.card ∧ T.card < n := by
  simp [algorithm1SelectedDSubsets]

end Papers.arxiv_2112_09436
