module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adel Alahmadi, Krishna Gopal Benerjee,
   Sourav Deb, Manish K Gupta, "DNA Codes over the Ring $\mathbb{Z}_4 + w\mathbb{Z}_4$",
   arXiv:2110.09089 (v1), https://arxiv.org/abs/2110.09089. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.CirculantSpectral
public import Papers.arxiv_2110_09089.GauMap

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Tactic
import TauCeti.LinearAlgebra.FiniteBilinearModule.CoordinatePower
import TauCeti.LinearAlgebra.FiniteBilinearModule.Orthogonal.Complement
import TauCeti.LinearAlgebra.FiniteBilinearModule.ZMod.Standard

/-!
# Dual and Self-Dual Codes over the Rings $\mathcal{R}_\theta$

Formalization of dual codes, parity-check generator matrices $G_\theta^\perp$, self-dual type
relations, constant 2-torsion codewords in self-dual codes, and pure double-circulant codes
over $\mathcal{R}_\theta = \mathbb{Z}_4 + w\mathbb{Z}_4$ (`arXiv:2110.09089v1`, under standard
Lean axioms).

## Main declarations

* `Papers.arxiv_2110_09089.natCard_mul_natCard_euclideanDual`,
  `Papers.arxiv_2110_09089.euclideanDual_euclideanDual_ringTheta`,
  `Papers.arxiv_2110_09089.isSelfDual_iff_isSelfOrthogonal_and_natCard`: Frobenius cardinality
  duality $|C| \cdot |C^\perp| = 16^{|\iota|}$ and double-dual involution $(C^\perp)^\perp = C$
  for every linear code over any of the 16 rings `RingTheta θ`.
* `Papers.arxiv_2110_09089.dualStdGenMatrixA`, `Papers.arxiv_2110_09089.dualStdGenMatrix4`,
  `Papers.arxiv_2110_09089.dualStdGenMatrixB`, `Papers.arxiv_2110_09089.dualStdGenMatrixC`:
  dual standard-form generator matrices $G_\theta^\perp$ across the three chain-ring families,
  orthogonality $G_\theta (G_\theta^\perp)^T = 0$, equality with `euclideanDual`, and self-dual
  type relations $2k_0 + k_1 = n$ (`selfDual_stdCodeA_dim_eq`) and
  $k_1 = k_3$, $2k_0 + 2k_1 + k_2 = n$ (`selfDual_stdCodeB_type_eq`, `selfDual_stdCodeC_type_eq`).
* `Papers.arxiv_2110_09089.twoTorsionIdeal`, `Papers.arxiv_2110_09089.twoTorsionCode`,
  `Papers.arxiv_2110_09089.isSelfDual_twoTorsionCode`,
  `Papers.arxiv_2110_09089.exists_selfDual_linearCode`: existence of self-dual linear codes of
  every length $n$ over every ring `RingTheta θ`.
* `Papers.arxiv_2110_09089.constVec_twoTorsion_mem_of_isSelfDual`,
  `Papers.arxiv_2110_09089.isComplementDnaCode_of_isSelfDual`: presence of
  $\mathbf{2}/\mathbf{2w}/\mathbf{2+2w}$ in every self-dual code over the three chain families
  and induced Watson–Crick complement closure under the Generalized Gau Map.
* `Papers.arxiv_2110_09089.doubleCirculantGenMatrix`,
  `Papers.arxiv_2110_09089.mem_unitSet_of_doubleCirculant_n_eq_one`,
  `Papers.arxiv_2110_09089.exists_mem_unitSet_of_doubleCirculant`,
  `Papers.arxiv_2110_09089.doubleCirculant_selfDual_zeroDivisor_n_eq_two`,
  `Papers.arxiv_2110_09089.not_isReversibleDnaCode_doubleCirculant`,
  `Papers.arxiv_2110_09089.not_isReversibleComplementDnaCode_doubleCirculant`: pure
  double-circulant generator matrices $(u I_n \mid B_n)$ via `Matrix.rowCirculant`, unit criteria,
  and reversal obstructions.

## Source correspondence

* `main.tex` (Section 4, Remarks 8–11, Eqs. (6)–(8), Theorems 6–9, lines 583–910).

## Formalization notes

* In the 4-tier dual generator matrices $G_\theta^\perp$ (Section 4(b, c), lines 661 and 677),
  orthogonality of row tier 0 of $G_\theta$ with row tier 1 of $G_\theta^\perp$ requires
  $C_{1,1} = A_{0,1}(A_{1,2}A_{2,3} - A_{1,3}) - A_{0,2}A_{2,3} + A_{0,3}$ (rather than
  $+ A_{0,2}A_{2,3} - A_{0,3}$).
* A constant-vector code $\{(x, \dots, x) : x \in A\}$ (lines 687–696) has cardinality at most $16$
  and cannot be self-dual for $n \ge 2$ (`not_isSelfDual_of_subset_range_constVec`); Remark 10
  holds via `twoTorsionCode θ n`.
* For pure double-circulant codes $G_\theta = (u I_n \mid B_n)$ with $u \in \mathcal{U}_\theta$:
  every $a_i$ is a unit when $n = 1$ (`mem_unitSet_of_doubleCirculant_n_eq_one`), and at least one
  $a_i$ is a unit over every chain ring for $n \ge 1$ (`exists_mem_unitSet_of_doubleCirculant`),
  whereas nonzero zero-divisor entries occur for $n = 2$
  (`doubleCirculant_selfDual_zeroDivisor_n_eq_two`); moreover, no self-dual pure double-circulant
  code with $u \in \mathcal{U}_\theta$ is reversible or reverse-complement
  (`not_isReversibleDnaCode_doubleCirculant`,
  `not_isReversibleComplementDnaCode_doubleCirculant`). Counterexamples are formalized in
  `Errata.lean`.
-/

public section

namespace Papers.arxiv_2110_09089

open Matrix TauCeti
open scoped QuadraticAlgebra Pointwise

private lemma mulTable_eq (θ x y : ZMod 4 × ZMod 4) :
    mulTable θ x y =
      (x.1 * y.1 + θ.1 * x.2 * y.2, x.1 * y.2 + x.2 * y.1 + θ.2 * x.2 * y.2) := rfl

private lemma constVec_apply {R : Type*} {n : ℕ} (c : R) (i : Fin n) : constVec c i = c := rfl

private lemma ringTheta_four_eq_zero (θ : ZMod 4 × ZMod 4) : (4 : RingTheta θ) = 0 := by
  have h4 : (4 : ZMod 4) = 0 := rfl
  ext <;> simp [h4]

private lemma ringTheta_two_mul_two (θ : ZMod 4 × ZMod 4) : (2 : RingTheta θ) * 2 = 0 := by
  have h4 : (2 : ZMod 4) * 2 = 0 := rfl
  ext <;> simp [h4]

private lemma zmod4_cases : ∀ c : ZMod 4, c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by decide

/-! ### Section 4.1: Frobenius Cardinality Duality over `RingTheta θ` -/

private def ringThetaPairingHom (θ : ZMod 4 × ZMod 4) :
    RingTheta θ →+ CharacterModule (RingTheta θ) where
  toFun x :=
    ({ toFun := fun y ↦ ZMod.toRatAddCircle 4 (x * y).im
       map_zero' := by simp
       map_add' := fun y z ↦ by rw [mul_add]; exact map_add (ZMod.toRatAddCircle 4) _ _ } :
      CharacterModule (RingTheta θ))
  map_zero' := CharacterModule.ext _ fun z ↦ by
    change ZMod.toRatAddCircle 4 (0 * z).im = 0; simp
  map_add' x y := CharacterModule.ext _ fun z ↦ by
    change ZMod.toRatAddCircle 4 ((x + y) * z).im = _
    rw [add_mul]; exact map_add (ZMod.toRatAddCircle 4) _ _

private abbrev ringThetaBilinear (θ : ZMod 4 × ZMod 4) : FiniteBilinearModule where
  carrier := RingTheta θ
  pairing := ringThetaPairingHom θ
  pairing_comm x y :=
    congrArg (ZMod.toRatAddCircle 4) (congrArg QuadraticAlgebra.im (mul_comm x y))

private lemma ringThetaBilinear_pairing (θ : ZMod 4 × ZMod 4) (x y : RingTheta θ) :
    (ringThetaBilinear θ).pairing x y = ZMod.toRatAddCircle 4 (x * y).im := (rfl)

private lemma isNondegenerate_ringThetaBilinear (θ : ZMod 4 × ZMod 4) :
    (ringThetaBilinear θ).IsNondegenerate := by
  refine (ringThetaBilinear θ).isNondegenerate_of_injective fun c₁ c₂ h ↦ ?_
  have hinj := ZMod.toRatAddCircle_injective 4
  have h1 : c₁.im = c₂.im := hinj <| by
    have h0 := DFunLike.congr_fun h (1 : RingTheta θ)
    rwa [ringThetaBilinear_pairing, ringThetaBilinear_pairing, mul_one, mul_one] at h0
  have hw : c₁.re + θ.2 * c₁.im = c₂.re + θ.2 * c₂.im := hinj <| by
    have h0 := DFunLike.congr_fun h (wElem θ)
    rw [ringThetaBilinear_pairing, ringThetaBilinear_pairing, mul_comm c₁, mul_comm c₂] at h0
    simpa [wElem_def] using h0
  rw [h1] at hw; exact QuadraticAlgebra.ext (add_right_cancel hw) h1

private lemma ringTheta_im_sum {θ : ZMod 4 × ZMod 4} {α : Type*} (s : Finset α)
    (f : α → RingTheta θ) : (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im :=
  map_sum ({ toFun := QuadraticAlgebra.im, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
    RingTheta θ →+ ZMod 4) f s

/-- Frobenius cardinality duality: for any finite coordinate index `ι`, any of the 16 parameter
pairs `θ : ZMod 4 × ZMod 4`, and any linear code `C : LinearCode (RingTheta θ) ι`, the
cardinalities of `C` and its Euclidean dual multiply to `16 ^ Fintype.card ι`. -/
theorem natCard_mul_natCard_euclideanDual.{u} (θ : ZMod 4 × ZMod 4) {ι : Type u} [Fintype ι]
    (C : LinearCode (RingTheta θ) ι) :
    Nat.card C * Nat.card C.euclideanDual = 16 ^ Fintype.card ι := by
  have hB : ((ringThetaBilinear θ).coordinatePower ι).IsNondegenerate :=
    (isNondegenerate_ringThetaBilinear θ).coordinatePower ι
  have hpair : ∀ u v : ι → RingTheta θ,
      ((ringThetaBilinear θ).coordinatePower ι).pairing u v =
        ZMod.toRatAddCircle 4 (v ⬝ᵥ u).im := fun u v ↦ by
    rw [(ringThetaBilinear θ).coordinatePower_pairing, dotProduct, ringTheta_im_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [ringThetaBilinear_pairing, mul_comm]
  have horth :
      ((ringThetaBilinear θ).coordinatePower ι).orthogonalComplement C.toAddSubgroup =
        C.euclideanDual.toAddSubgroup := by
    ext y
    rw [((ringThetaBilinear θ).coordinatePower ι).mem_orthogonalComplement_iff,
      Submodule.mem_toAddSubgroup, Submodule.mem_euclideanDual]
    refine ⟨fun hy x hx ↦ ?_, fun hy x hx ↦ ?_⟩
    · have him_zero : ∀ z ∈ C, (z ⬝ᵥ y).im = 0 := fun z hz ↦ by
        have h0 := hy z hz
        rwa [hpair, ZMod.toRatAddCircle_eq_zero 4] at h0
      have h1 := him_zero x hx
      have hw := him_zero (wElem θ • x) (C.smul_mem (wElem θ) hx)
      rw [smul_dotProduct, smul_eq_mul] at hw
      have hre : (x ⬝ᵥ y).re + θ.2 * (x ⬝ᵥ y).im = 0 := by simpa [wElem_def] using hw
      rw [h1, mul_zero, add_zero] at hre
      exact QuadraticAlgebra.ext hre h1
    · rw [hpair, hy x hx, QuadraticAlgebra.im_zero, map_zero]
  have hcard := FiniteBilinearModule.IsNondegenerate.card_mul_card_orthogonalComplement
    ((ringThetaBilinear θ).coordinatePower ι) hB C.toAddSubgroup
  rw [horth] at hcard
  change Nat.card C * Nat.card C.euclideanDual = Nat.card (ι → RingTheta θ) at hcard
  rwa [Nat.card_fun, natCard_ringTheta, Nat.card_eq_fintype_card (α := ι)] at hcard

/-- Length-`n` specialization of `natCard_mul_natCard_euclideanDual`:
`Nat.card C * Nat.card C.euclideanDual = 16 ^ n`. -/
theorem natCard_mul_natCard_euclideanDual_fin (θ : ZMod 4 × ZMod 4) {n : ℕ}
    (C : LinearCode (RingTheta θ) (Fin n)) :
    Nat.card C * Nat.card C.euclideanDual = 16 ^ n := by
  simpa using natCard_mul_natCard_euclideanDual θ C

/-- If `D ≤ C.euclideanDual` and `Nat.card C * Nat.card D = 16 ^ Fintype.card ι`, then
`D = C.euclideanDual`. -/
theorem eq_euclideanDual_of_le_of_natCard_mul {θ : ZMod 4 × ZMod 4} {ι : Type*} [Fintype ι]
    {C D : LinearCode (RingTheta θ) ι} (hle : D ≤ C.euclideanDual)
    (hcard : Nat.card C * Nat.card D = 16 ^ Fintype.card ι) :
    D = C.euclideanDual := by
  classical
  have heq_card : Nat.card D = Nat.card C.euclideanDual :=
    Nat.eq_of_mul_eq_mul_left Nat.card_pos
      (hcard.trans (natCard_mul_natCard_euclideanDual θ C).symm)
  have hSDE : Finset.univ.filter (· ∈ D) = Finset.univ.filter (· ∈ C.euclideanDual) :=
    Finset.eq_of_subset_of_card_le
      (fun _ hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle (Finset.mem_filter.mp hx).2⟩)
      (by rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← Fintype.card_subtype,
            ← Nat.card_eq_fintype_card]; omega)
  exact Submodule.ext fun x ↦ by
    simpa using (show x ∈ Finset.univ.filter (· ∈ D) ↔
      x ∈ Finset.univ.filter (· ∈ C.euclideanDual) by rw [hSDE])

/-- Double Euclidean dual involution `(C.euclideanDual).euclideanDual = C` over any of the
16 rings `RingTheta θ`. -/
@[simp]
theorem euclideanDual_euclideanDual_ringTheta (θ : ZMod 4 × ZMod 4) {ι : Type*} [Fintype ι]
    (C : LinearCode (RingTheta θ) ι) :
    C.euclideanDual.euclideanDual = C :=
  (eq_euclideanDual_of_le_of_natCard_mul (Submodule.le_euclideanDual_comm.mp le_rfl)
    (by rw [mul_comm, natCard_mul_natCard_euclideanDual])).symm

/-- A self-dual code over `RingTheta θ` has cardinality `4 ^ Fintype.card ι`. -/
theorem natCard_eq_of_isSelfDual {θ : ZMod 4 × ZMod 4} {ι : Type*} [Fintype ι]
    {C : LinearCode (RingTheta θ) ι} (hC : C.IsSelfDual) :
    Nat.card C = 4 ^ Fintype.card ι := by
  refine Nat.pow_left_injective two_ne_zero ?_
  calc Nat.card C ^ 2 = Nat.card C * Nat.card C.euclideanDual := by rw [sq, hC.euclideanDual_eq]
    _ = 16 ^ Fintype.card ι := natCard_mul_natCard_euclideanDual θ C
    _ = (4 ^ Fintype.card ι) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num

/-- A linear code over `RingTheta θ` is self-dual if and only if it is self-orthogonal and has
cardinality `4 ^ Fintype.card ι`. -/
theorem isSelfDual_iff_isSelfOrthogonal_and_natCard {θ : ZMod 4 × ZMod 4} {ι : Type*} [Fintype ι]
    (C : LinearCode (RingTheta θ) ι) :
    C.IsSelfDual ↔ C.IsSelfOrthogonal ∧ Nat.card C = 4 ^ Fintype.card ι :=
  ⟨fun hC ↦ ⟨hC.isSelfOrthogonal, natCard_eq_of_isSelfDual hC⟩, fun ⟨horth, hcard⟩ ↦
    Submodule.isSelfDual_iff.mpr (eq_euclideanDual_of_le_of_natCard_mul horth.le_euclideanDual
      (by rw [hcard, ← pow_add, ← two_mul, pow_mul]; norm_num))⟩

/-! ### Dual Generator Matrices $G_\theta^\perp$ and Self-Dual Type Relations -/

/-- Dual standard-form generator matrix $G_\theta^\perp$ for Family (a)
$\theta \in \{1+w, 3+w, 1+3w, 3+3w\}$. -/
@[expose] def dualStdGenMatrixA {θ : ZMod 4 × ZMod 4} {k₀ k₁ g₁ : ℕ}
    (A₀₁ : Matrix (Fin k₀) (Fin k₁) (RingTheta θ))
    (A₀₂ : Matrix (Fin k₀) (Fin g₁) (RingTheta θ))
    (A₁₂ : Matrix (Fin k₁) (Fin g₁) (RingTheta θ)) :
    Matrix (Fin g₁ ⊕ Fin k₁) (Fin k₀ ⊕ Fin k₁ ⊕ Fin g₁) (RingTheta θ) :=
  Matrix.of fun r c ↦ match r, c with
    | Sum.inl i, Sum.inl j => (A₀₁ * A₁₂ - A₀₂) j i
    | Sum.inl i, Sum.inr (Sum.inl j) => (-A₁₂) j i
    | Sum.inl i, Sum.inr (Sum.inr j) => (1 : Matrix (Fin g₁) (Fin g₁) (RingTheta θ)) i j
    | Sum.inr i, Sum.inl j => (-(2 : RingTheta θ) * A₀₁ j i)
    | Sum.inr i, Sum.inr (Sum.inl j) =>
        (2 : RingTheta θ) * (1 : Matrix (Fin k₁) (Fin k₁) (RingTheta θ)) i j
    | Sum.inr _, Sum.inr (Sum.inr _) => 0

/-- Upper-left dual block matrix $C_{0,1}$ in the 4-tier dual standard-form generator matrix. -/
@[expose] def dualC01 {θ : ZMod 4 × ZMod 4} {k₀ k₁ k₂ k₃ g : ℕ}
    (A₀₁ : Matrix (Fin k₀) (Fin k₁) (RingTheta θ)) (A₀₂ : Matrix (Fin k₀) (Fin k₂) (RingTheta θ))
    (A₀₃ : Matrix (Fin k₀) (Fin k₃) (RingTheta θ)) (A₀₄ : Matrix (Fin k₀) (Fin g) (RingTheta θ))
    (A₁₂ : Matrix (Fin k₁) (Fin k₂) (RingTheta θ)) (A₁₃ : Matrix (Fin k₁) (Fin k₃) (RingTheta θ))
    (A₁₄ : Matrix (Fin k₁) (Fin g) (RingTheta θ)) (A₂₃ : Matrix (Fin k₂) (Fin k₃) (RingTheta θ))
    (A₂₄ : Matrix (Fin k₂) (Fin g) (RingTheta θ)) (A₃₄ : Matrix (Fin k₃) (Fin g) (RingTheta θ)) :
    Matrix (Fin k₀) (Fin g) (RingTheta θ) :=
  A₀₁ * (-(-A₁₂ * (A₂₃ * A₃₄ - A₂₄) + A₁₃ * A₃₄ - A₁₄)) -
    A₀₂ * (A₂₃ * A₃₄ - A₂₄) + A₀₃ * A₃₄ - A₀₄

/-- Dual block matrix $C_{0,2}$ in the 4-tier dual standard-form generator matrix. -/
@[expose] def dualC02 {θ : ZMod 4 × ZMod 4} {k₁ k₂ k₃ g : ℕ}
    (A₁₂ : Matrix (Fin k₁) (Fin k₂) (RingTheta θ)) (A₁₃ : Matrix (Fin k₁) (Fin k₃) (RingTheta θ))
    (A₁₄ : Matrix (Fin k₁) (Fin g) (RingTheta θ)) (A₂₃ : Matrix (Fin k₂) (Fin k₃) (RingTheta θ))
    (A₂₄ : Matrix (Fin k₂) (Fin g) (RingTheta θ)) (A₃₄ : Matrix (Fin k₃) (Fin g) (RingTheta θ)) :
    Matrix (Fin k₁) (Fin g) (RingTheta θ) :=
  -A₁₂ * (A₂₃ * A₃₄ - A₂₄) + A₁₃ * A₃₄ - A₁₄

/-- Dual block matrix $C_{0,3} = A_{2,3} A_{3,4} - A_{2,4}$ in the 4-tier dual standard-form
generator matrix. -/
@[expose] def dualC03 {θ : ZMod 4 × ZMod 4} {k₂ k₃ g : ℕ}
    (A₂₃ : Matrix (Fin k₂) (Fin k₃) (RingTheta θ)) (A₂₄ : Matrix (Fin k₂) (Fin g) (RingTheta θ))
    (A₃₄ : Matrix (Fin k₃) (Fin g) (RingTheta θ)) :
    Matrix (Fin k₂) (Fin g) (RingTheta θ) :=
  A₂₃ * A₃₄ - A₂₄

/-- Dual block matrix $C_{1,1} = A_{0,1}(A_{1,2}A_{2,3} - A_{1,3}) - A_{0,2}A_{2,3} + A_{0,3}$ in
the 4-tier dual standard-form generator matrix. -/
@[expose] def dualC11 {θ : ZMod 4 × ZMod 4} {k₀ k₁ k₂ k₃ : ℕ}
    (A₀₁ : Matrix (Fin k₀) (Fin k₁) (RingTheta θ)) (A₀₂ : Matrix (Fin k₀) (Fin k₂) (RingTheta θ))
    (A₀₃ : Matrix (Fin k₀) (Fin k₃) (RingTheta θ)) (A₁₂ : Matrix (Fin k₁) (Fin k₂) (RingTheta θ))
    (A₁₃ : Matrix (Fin k₁) (Fin k₃) (RingTheta θ)) (A₂₃ : Matrix (Fin k₂) (Fin k₃) (RingTheta θ)) :
    Matrix (Fin k₀) (Fin k₃) (RingTheta θ) :=
  A₀₁ * (A₁₂ * A₂₃ - A₁₃) - A₀₂ * A₂₃ + A₀₃

/-- Generic 4-tier dual standard-form generator matrix $G_\theta^\perp$ with repaired
`C₁₁ = A₀₁ * (A₁₂ * A₂₃ - A₁₃) - A₀₂ * A₂₃ + A₀₃`. -/
@[expose] def dualStdGenMatrix4 {θ : ZMod 4 × ZMod 4} (s₁ s₂ s₃ : RingTheta θ)
    {k₀ k₁ k₂ k₃ g : ℕ}
    (A₀₁ : Matrix (Fin k₀) (Fin k₁) (RingTheta θ)) (A₀₂ : Matrix (Fin k₀) (Fin k₂) (RingTheta θ))
    (A₀₃ : Matrix (Fin k₀) (Fin k₃) (RingTheta θ)) (A₀₄ : Matrix (Fin k₀) (Fin g) (RingTheta θ))
    (A₁₂ : Matrix (Fin k₁) (Fin k₂) (RingTheta θ)) (A₁₃ : Matrix (Fin k₁) (Fin k₃) (RingTheta θ))
    (A₁₄ : Matrix (Fin k₁) (Fin g) (RingTheta θ)) (A₂₃ : Matrix (Fin k₂) (Fin k₃) (RingTheta θ))
    (A₂₄ : Matrix (Fin k₂) (Fin g) (RingTheta θ)) (A₃₄ : Matrix (Fin k₃) (Fin g) (RingTheta θ)) :
    Matrix (Fin g ⊕ Fin k₃ ⊕ Fin k₂ ⊕ Fin k₁)
      (Fin k₀ ⊕ Fin k₁ ⊕ Fin k₂ ⊕ Fin k₃ ⊕ Fin g) (RingTheta θ) :=
  Matrix.of fun r c ↦ match r, c with
    | Sum.inl i, Sum.inl j =>
        (dualC01 A₀₁ A₀₂ A₀₃ A₀₄ A₁₂ A₁₃ A₁₄ A₂₃ A₂₄ A₃₄)ᵀ i j
    | Sum.inl i, Sum.inr (Sum.inl j) => (dualC02 A₁₂ A₁₃ A₁₄ A₂₃ A₂₄ A₃₄)ᵀ i j
    | Sum.inl i, Sum.inr (Sum.inr (Sum.inl j)) => (dualC03 A₂₃ A₂₄ A₃₄)ᵀ i j
    | Sum.inl i, Sum.inr (Sum.inr (Sum.inr (Sum.inl j))) => (-A₃₄)ᵀ i j
    | Sum.inl i, Sum.inr (Sum.inr (Sum.inr (Sum.inr j))) =>
        (1 : Matrix (Fin g) (Fin g) (RingTheta θ)) i j
    | Sum.inr (Sum.inl i), Sum.inl j =>
        s₁ * (-(dualC11 A₀₁ A₀₂ A₀₃ A₁₂ A₁₃ A₂₃))ᵀ i j
    | Sum.inr (Sum.inl i), Sum.inr (Sum.inl j) => s₁ * (A₁₂ * A₂₃ - A₁₃)ᵀ i j
    | Sum.inr (Sum.inl i), Sum.inr (Sum.inr (Sum.inl j)) => s₁ * (-A₂₃)ᵀ i j
    | Sum.inr (Sum.inl i), Sum.inr (Sum.inr (Sum.inr (Sum.inl j))) =>
        s₁ * (1 : Matrix (Fin k₃) (Fin k₃) (RingTheta θ)) i j
    | Sum.inr (Sum.inr (Sum.inl i)), Sum.inl j => s₂ * (A₀₁ * A₁₂ - A₀₂)ᵀ i j
    | Sum.inr (Sum.inr (Sum.inl i)), Sum.inr (Sum.inl j) => s₂ * (-A₁₂)ᵀ i j
    | Sum.inr (Sum.inr (Sum.inl i)), Sum.inr (Sum.inr (Sum.inl j)) =>
        s₂ * (1 : Matrix (Fin k₂) (Fin k₂) (RingTheta θ)) i j
    | Sum.inr (Sum.inr (Sum.inr i)), Sum.inl j => s₃ * (-A₀₁)ᵀ i j
    | Sum.inr (Sum.inr (Sum.inr i)), Sum.inr (Sum.inl j) =>
        s₃ * (1 : Matrix (Fin k₁) (Fin k₁) (RingTheta θ)) i j
    | _, _ => 0

/-- Dual standard-form generator matrix $G_\theta^\perp$ for Family (b) `{2, 2+2w}`. -/
@[expose] def dualStdGenMatrixB {θ : ZMod 4 × ZMod 4} {k₀ k₁ k₂ k₃ g : ℕ}
    (A₀₁ : Matrix (Fin k₀) (Fin k₁) (RingTheta θ)) (A₀₂ : Matrix (Fin k₀) (Fin k₂) (RingTheta θ))
    (A₀₃ : Matrix (Fin k₀) (Fin k₃) (RingTheta θ)) (A₀₄ : Matrix (Fin k₀) (Fin g) (RingTheta θ))
    (A₁₂ : Matrix (Fin k₁) (Fin k₂) (RingTheta θ)) (A₁₃ : Matrix (Fin k₁) (Fin k₃) (RingTheta θ))
    (A₁₄ : Matrix (Fin k₁) (Fin g) (RingTheta θ)) (A₂₃ : Matrix (Fin k₂) (Fin k₃) (RingTheta θ))
    (A₂₄ : Matrix (Fin k₂) (Fin g) (RingTheta θ)) (A₃₄ : Matrix (Fin k₃) (Fin g) (RingTheta θ)) :
    Matrix (Fin g ⊕ Fin k₃ ⊕ Fin k₂ ⊕ Fin k₁)
      (Fin k₀ ⊕ Fin k₁ ⊕ Fin k₂ ⊕ Fin k₃ ⊕ Fin g) (RingTheta θ) :=
  dualStdGenMatrix4 (wElem θ) 2 (2 * wElem θ) A₀₁ A₀₂ A₀₃ A₀₄ A₁₂ A₁₃ A₁₄ A₂₃ A₂₄ A₃₄

/-- Dual standard-form generator matrix $G_\theta^\perp$ for Family (c) `{3, 1+2w}`. -/
@[expose] def dualStdGenMatrixC {θ : ZMod 4 × ZMod 4} {k₀ k₁ k₂ k₃ g : ℕ}
    (A₀₁ : Matrix (Fin k₀) (Fin k₁) (RingTheta θ)) (A₀₂ : Matrix (Fin k₀) (Fin k₂) (RingTheta θ))
    (A₀₃ : Matrix (Fin k₀) (Fin k₃) (RingTheta θ)) (A₀₄ : Matrix (Fin k₀) (Fin g) (RingTheta θ))
    (A₁₂ : Matrix (Fin k₁) (Fin k₂) (RingTheta θ)) (A₁₃ : Matrix (Fin k₁) (Fin k₃) (RingTheta θ))
    (A₁₄ : Matrix (Fin k₁) (Fin g) (RingTheta θ)) (A₂₃ : Matrix (Fin k₂) (Fin k₃) (RingTheta θ))
    (A₂₄ : Matrix (Fin k₂) (Fin g) (RingTheta θ)) (A₃₄ : Matrix (Fin k₃) (Fin g) (RingTheta θ)) :
    Matrix (Fin g ⊕ Fin k₃ ⊕ Fin k₂ ⊕ Fin k₁)
      (Fin k₀ ⊕ Fin k₁ ⊕ Fin k₂ ⊕ Fin k₃ ⊕ Fin g) (RingTheta θ) :=
  dualStdGenMatrix4 (1 + wElem θ) 2 (2 + 2 * wElem θ)
    A₀₁ A₀₂ A₀₃ A₀₄ A₁₂ A₁₃ A₁₄ A₂₃ A₂₄ A₃₄

private lemma natCard_submatrix_col.{u} {R ρ ι κ : Type u} [CommRing R]
    [Fintype ρ] (G : Matrix ρ ι R) (e : κ ≃ ι) (s : R) :
    Nat.card ↥(s • rowSpanCode (G.submatrix id e)) = Nat.card ↥(s • rowSpanCode G) := by
  let f : (ι → R) ≃ (κ → R) := ⟨fun v k ↦ v (e k), fun w i ↦ w (e.symm i),
    fun _ ↦ funext fun _ ↦ by simp, fun _ ↦ funext fun _ ↦ by simp⟩
  have hmem : ∀ v : ι → R,
      v ∈ s • rowSpanCode G ↔ f v ∈ s • rowSpanCode (G.submatrix id e) := fun v ↦ by
    simp only [Submodule.mem_smul_pointwise_iff_exists, mem_rowSpanCode_iff]
    exact ⟨fun ⟨_, ⟨a, rfl⟩, h⟩ ↦ ⟨a ᵥ* G.submatrix id e, ⟨a, rfl⟩,
        h ▸ funext fun k ↦ by simp [f, Matrix.vecMul_apply, dotProduct]⟩,
      fun ⟨_, ⟨a, rfl⟩, ha⟩ ↦ ⟨a ᵥ* G, ⟨a, rfl⟩, funext fun i ↦ by
        simpa [f, Matrix.vecMul_apply, dotProduct] using congrFun ha (e.symm i)⟩⟩
  exact (Nat.card_congr (⟨fun x ↦ ⟨f x.1, (hmem x.1).mp x.2⟩,
    fun y ↦ ⟨f.symm y.1, (hmem (f.symm y.1)).mpr (by simp)⟩,
    fun x ↦ Subtype.ext (f.symm_apply_apply x.1), fun y ↦ Subtype.ext (f.apply_symm_apply y.1)⟩ :
    ↥(s • rowSpanCode G) ≃ ↥(s • rowSpanCode (G.submatrix id e)))).symm

private lemma natCard_submatrix_col_one.{u} {R ρ ι κ : Type u} [CommRing R]
    [Fintype ρ] (G : Matrix ρ ι R) (e : κ ≃ ι) :
    Nat.card (rowSpanCode (G.submatrix id e)) = Nat.card (rowSpanCode G) := by
  simpa only [one_smul] using natCard_submatrix_col G e (1 : R)

private def colRevEquivA (k₀ k₁ g₁ : ℕ) :
    (Fin g₁ ⊕ Fin k₁ ⊕ Fin k₀) ≃ (Fin k₀ ⊕ Fin k₁ ⊕ Fin g₁) where
  toFun | Sum.inl i => Sum.inr (Sum.inr i) | Sum.inr (Sum.inl i) => Sum.inr (Sum.inl i)
        | Sum.inr (Sum.inr i) => Sum.inl i
  invFun | Sum.inl i => Sum.inr (Sum.inr i) | Sum.inr (Sum.inl i) => Sum.inr (Sum.inl i)
         | Sum.inr (Sum.inr i) => Sum.inl i
  left_inv x := by rcases x with i | i | i <;> rfl
  right_inv x := by rcases x with i | i | i <;> rfl

private def colRevEquiv4 (k₀ k₁ k₂ k₃ g : ℕ) :
    (Fin g ⊕ Fin k₃ ⊕ Fin k₂ ⊕ Fin k₁ ⊕ Fin k₀) ≃
      (Fin k₀ ⊕ Fin k₁ ⊕ Fin k₂ ⊕ Fin k₃ ⊕ Fin g) where
  toFun | Sum.inl i => Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))
        | Sum.inr (Sum.inl i) => Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))
        | Sum.inr (Sum.inr (Sum.inl i)) => Sum.inr (Sum.inr (Sum.inl i))
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl i))) => Sum.inr (Sum.inl i)
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr i))) => Sum.inl i
  invFun | Sum.inl i => Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))
         | Sum.inr (Sum.inl i) => Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))
         | Sum.inr (Sum.inr (Sum.inl i)) => Sum.inr (Sum.inr (Sum.inl i))
         | Sum.inr (Sum.inr (Sum.inr (Sum.inl i))) => Sum.inr (Sum.inl i)
         | Sum.inr (Sum.inr (Sum.inr (Sum.inr i))) => Sum.inl i
  left_inv x := by rcases x with i | i | i | i | i <;> rfl
  right_inv x := by rcases x with i | i | i | i | i <;> rfl

/-- Orthogonality `stdGenMatrixA * (dualStdGenMatrixA)ᵀ = 0` for Family (a). -/
theorem stdGenMatrixA_mul_transpose_dualStdGenMatrixA {θ : ZMod 4 × ZMod 4} {k₀ k₁ g₁ : ℕ}
    (A₀₁ : Matrix (Fin k₀) (Fin k₁) (RingTheta θ))
    (A₀₂ : Matrix (Fin k₀) (Fin g₁) (RingTheta θ))
    (A₁₂ : Matrix (Fin k₁) (Fin g₁) (RingTheta θ)) :
    stdGenMatrixA A₀₁ A₀₂ A₁₂ * (dualStdGenMatrixA A₀₁ A₀₂ A₁₂)ᵀ = 0 := by
  apply Matrix.ext; intro r c; rcases r with a | a <;> rcases c with b | b <;>
    simp only [Matrix.zero_apply, Matrix.mul_apply, Matrix.transpose_apply, stdGenMatrixA_def,
      dualStdGenMatrixA, Fintype.sum_sum_type, Matrix.of_apply, Matrix.one_apply,
      Matrix.sub_apply, Matrix.neg_apply, mul_ite, ite_mul, mul_zero,
      zero_mul, neg_zero, neg_ite, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Finset.sum_const_zero, Finset.sum_neg_distrib, add_zero, zero_add, one_mul, mul_one,
      mul_neg, neg_mul]
  · abel
  · ring
  · ring
  · split_ifs
    · exact ringTheta_two_mul_two θ
    · rfl

private lemma rowSpanCode_le_euclideanDual_of_mul_transpose_eq_zero {θ : ZMod 4 × ZMod 4}
    {ρ₁ ρ₂ ι : Type*} [Fintype ρ₁] [Fintype ρ₂] [Fintype ι]
    {G : Matrix ρ₁ ι (RingTheta θ)} {H : Matrix ρ₂ ι (RingTheta θ)} (hGH : G * Hᵀ = 0) :
    rowSpanCode H ≤ (rowSpanCode G).euclideanDual := by
  rw [rowSpanCode_eq_span_rows H, Submodule.span_le]
  rintro _ ⟨r, rfl⟩; rw [SetLike.mem_coe, Submodule.mem_euclideanDual]
  intro v hv; obtain ⟨q, rfl⟩ := mem_rowSpanCode_iff.mp hv
  have h1 : (q ᵥ* G) ⬝ᵥ H.row r = ∑ i : ρ₁, q i * (G * Hᵀ) i r := by
    simp only [Matrix.vecMul_apply, dotProduct, Matrix.col_apply, Matrix.row_apply,
      Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  rw [h1, hGH]; simp

/-- For $\theta \in \mathrm{chainFamilyA}$, `dualStdGenMatrixA` generates the exact Euclidean dual
of `stdCodeA A₀₁ A₀₂ A₁₂` and has cardinality `16 ^ g₁ * 4 ^ k₁`. -/
theorem rowSpanCode_dualStdGenMatrixA {θ : ZMod 4 × ZMod 4} (hθ : θ ∈ chainFamilyA)
    {k₀ k₁ g₁ : ℕ} (A₀₁ : Matrix (Fin k₀) (Fin k₁) (RingTheta θ))
    (A₀₂ : Matrix (Fin k₀) (Fin g₁) (RingTheta θ))
    (A₁₂ : Matrix (Fin k₁) (Fin g₁) (RingTheta θ)) :
    rowSpanCode (dualStdGenMatrixA A₀₁ A₀₂ A₁₂) = (stdCodeA A₀₁ A₀₂ A₁₂).euclideanDual ∧
      Nat.card (rowSpanCode (dualStdGenMatrixA A₀₁ A₀₂ A₁₂)) = 16 ^ g₁ * 4 ^ k₁ := by
  have hsub : (dualStdGenMatrixA A₀₁ A₀₂ A₁₂).submatrix id (colRevEquivA k₀ k₁ g₁) =
      stdGenMatrixA (-A₁₂ᵀ) (A₀₁ * A₁₂ - A₀₂)ᵀ (-A₀₁ᵀ) := by
    apply Matrix.ext; intro r c; rcases r with i | i <;> rcases c with j | j | j <;>
      simp only [Matrix.submatrix_apply, id_eq, dualStdGenMatrixA, stdGenMatrixA_def, colRevEquivA,
        Equiv.coe_fn_mk, Matrix.of_apply, Matrix.transpose_apply, Matrix.neg_apply,
        Matrix.sub_apply, Matrix.transpose_sub, Matrix.transpose_mul]
    · congr 1
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    · ring
  have hcardD : Nat.card (rowSpanCode (dualStdGenMatrixA A₀₁ A₀₂ A₁₂)) = 16 ^ g₁ * 4 ^ k₁ := by
    rw [← natCard_submatrix_col_one _ (colRevEquivA k₀ k₁ g₁), hsub]
    exact natCard_stdCodeA hθ _ _ _
  have hprod : Nat.card (stdCodeA A₀₁ A₀₂ A₁₂) *
      Nat.card (rowSpanCode (dualStdGenMatrixA A₀₁ A₀₂ A₁₂)) =
      16 ^ Fintype.card (Fin k₀ ⊕ Fin k₁ ⊕ Fin g₁) := by
    rw [natCard_stdCodeA hθ, hcardD]
    simp only [Fintype.card_sum, Fintype.card_fin]
    calc (16 ^ k₀ * 4 ^ k₁) * (16 ^ g₁ * 4 ^ k₁) = 16 ^ k₀ * 16 ^ g₁ * (4 ^ 2) ^ k₁ := by
          rw [← pow_mul 4 2 k₁]; ring
      _ = 16 ^ (k₀ + (k₁ + g₁)) := by norm_num; rw [← pow_add, ← pow_add]; congr 1; omega
  exact ⟨eq_euclideanDual_of_le_of_natCard_mul
    (rowSpanCode_le_euclideanDual_of_mul_transpose_eq_zero
      (stdGenMatrixA_mul_transpose_dualStdGenMatrixA A₀₁ A₀₂ A₁₂)) hprod, hcardD⟩

/-- If a standard-form code `stdCodeA` of type `{k₀, k₁}` over `RingTheta θ`
($\theta \in \mathrm{chainFamilyA}$) of length `n = k₀ + k₁ + g₁` is self-dual, then
`2 * k₀ + k₁ = n`. -/
theorem selfDual_stdCodeA_dim_eq {θ : ZMod 4 × ZMod 4} (hθ : θ ∈ chainFamilyA) {k₀ k₁ g₁ : ℕ}
    (A₀₁ : Matrix (Fin k₀) (Fin k₁) (RingTheta θ))
    (A₀₂ : Matrix (Fin k₀) (Fin g₁) (RingTheta θ))
    (A₁₂ : Matrix (Fin k₁) (Fin g₁) (RingTheta θ))
    (hsd : (stdCodeA A₀₁ A₀₂ A₁₂).IsSelfDual) :
    2 * k₀ + k₁ = k₀ + k₁ + g₁ := by
  have hcard := natCard_eq_of_isSelfDual hsd
  rw [natCard_stdCodeA hθ] at hcard; simp only [Fintype.card_sum, Fintype.card_fin] at hcard
  have hexp := Nat.pow_right_injective (by norm_num : 1 < 4) <|
    calc 4 ^ (2 * k₀ + k₁) = (4 ^ 2) ^ k₀ * 4 ^ k₁ := by rw [pow_add, pow_mul]
      _ = 4 ^ (k₀ + (k₁ + g₁)) := by norm_num; exact hcard
  omega

/-- Orthogonality `stdGenMatrix4 * (dualStdGenMatrix4)ᵀ = 0` whenever `s₁ * s₃ = 0` and
`s₂ * s₂ = 0`. -/
theorem stdGenMatrix4_mul_transpose_dualStdGenMatrix4 {θ : ZMod 4 × ZMod 4}
    (s₁ s₂ s₃ : RingTheta θ) (hs13 : s₁ * s₃ = 0) (hs22 : s₂ * s₂ = 0) {k₀ k₁ k₂ k₃ g : ℕ}
    (A₀₁ : Matrix (Fin k₀) (Fin k₁) (RingTheta θ)) (A₀₂ : Matrix (Fin k₀) (Fin k₂) (RingTheta θ))
    (A₀₃ : Matrix (Fin k₀) (Fin k₃) (RingTheta θ)) (A₀₄ : Matrix (Fin k₀) (Fin g) (RingTheta θ))
    (A₁₂ : Matrix (Fin k₁) (Fin k₂) (RingTheta θ)) (A₁₃ : Matrix (Fin k₁) (Fin k₃) (RingTheta θ))
    (A₁₄ : Matrix (Fin k₁) (Fin g) (RingTheta θ)) (A₂₃ : Matrix (Fin k₂) (Fin k₃) (RingTheta θ))
    (A₂₄ : Matrix (Fin k₂) (Fin g) (RingTheta θ)) (A₃₄ : Matrix (Fin k₃) (Fin g) (RingTheta θ)) :
    stdGenMatrix4 s₁ s₂ s₃ A₀₁ A₀₂ A₀₃ A₀₄ A₁₂ A₁₃ A₁₄ A₂₃ A₂₄ A₃₄ *
      (dualStdGenMatrix4 s₁ s₂ s₃ A₀₁ A₀₂ A₀₃ A₀₄ A₁₂ A₁₃ A₁₄ A₂₃ A₂₄ A₃₄)ᵀ = 0 := by
  have hs31 : s₃ * s₁ = 0 := by rw [mul_comm, hs13]
  let G₀ : Matrix (Fin k₀) _ (RingTheta θ) :=
    fromCols (1 : Matrix (Fin k₀) (Fin k₀) _) (fromCols A₀₁ (fromCols A₀₂ (fromCols A₀₃ A₀₄)))
  let G₁ : Matrix (Fin k₁) _ (RingTheta θ) :=
    s₁ • fromCols (0 : Matrix (Fin k₁) (Fin k₀) _)
      (fromCols (1 : Matrix (Fin k₁) (Fin k₁) _) (fromCols A₁₂ (fromCols A₁₃ A₁₄)))
  let G₂ : Matrix (Fin k₂) _ (RingTheta θ) :=
    s₂ • fromCols (0 : Matrix (Fin k₂) (Fin k₀) _) (fromCols (0 : Matrix (Fin k₂) (Fin k₁) _)
      (fromCols (1 : Matrix (Fin k₂) (Fin k₂) _) (fromCols A₂₃ A₂₄)))
  let G₃ : Matrix (Fin k₃) _ (RingTheta θ) :=
    s₃ • fromCols (0 : Matrix (Fin k₃) (Fin k₀) _) (fromCols (0 : Matrix (Fin k₃) (Fin k₁) _)
      (fromCols (0 : Matrix (Fin k₃) (Fin k₂) _)
        (fromCols (1 : Matrix (Fin k₃) (Fin k₃) _) A₃₄)))
  let H₀ : Matrix (Fin g) _ (RingTheta θ) :=
    fromCols (dualC01 A₀₁ A₀₂ A₀₃ A₀₄ A₁₂ A₁₃ A₁₄ A₂₃ A₂₄ A₃₄)ᵀ
      (fromCols (dualC02 A₁₂ A₁₃ A₁₄ A₂₃ A₂₄ A₃₄)ᵀ (fromCols (dualC03 A₂₃ A₂₄ A₃₄)ᵀ
        (fromCols (-A₃₄)ᵀ (1 : Matrix (Fin g) (Fin g) _))))
  let H₁ : Matrix (Fin k₃) _ (RingTheta θ) :=
    s₁ • fromCols (-(dualC11 A₀₁ A₀₂ A₀₃ A₁₂ A₁₃ A₂₃))ᵀ
      (fromCols (A₁₂ * A₂₃ - A₁₃)ᵀ (fromCols (-A₂₃)ᵀ
        (fromCols (1 : Matrix (Fin k₃) (Fin k₃) _) (0 : Matrix (Fin k₃) (Fin g) _))))
  let H₂ : Matrix (Fin k₂) _ (RingTheta θ) :=
    s₂ • fromCols (A₀₁ * A₁₂ - A₀₂)ᵀ (fromCols (-A₁₂)ᵀ (fromCols (1 : Matrix (Fin k₂) (Fin k₂) _)
      (fromCols (0 : Matrix (Fin k₂) (Fin k₃) _) (0 : Matrix (Fin k₂) (Fin g) _))))
  let H₃ : Matrix (Fin k₁) _ (RingTheta θ) :=
    s₃ • fromCols (-A₀₁)ᵀ (fromCols (1 : Matrix (Fin k₁) (Fin k₁) _)
      (fromCols (0 : Matrix (Fin k₁) (Fin k₂) _)
        (fromCols (0 : Matrix (Fin k₁) (Fin k₃) _) (0 : Matrix (Fin k₁) (Fin g) _))))
  have hG : stdGenMatrix4 s₁ s₂ s₃ A₀₁ A₀₂ A₀₃ A₀₄ A₁₂ A₁₃ A₁₄ A₂₃ A₂₄ A₃₄ =
      fromRows G₀ (fromRows G₁ (fromRows G₂ G₃)) := by
    apply Matrix.ext; intro r c; rcases r with i | i | i | i <;>
      rcases c with j | j | j | j | j <;> simp [stdGenMatrix4_def, G₀, G₁, G₂, G₃]
  have hH : dualStdGenMatrix4 s₁ s₂ s₃ A₀₁ A₀₂ A₀₃ A₀₄ A₁₂ A₁₃ A₁₄ A₂₃ A₂₄ A₃₄ =
      fromRows H₀ (fromRows H₁ (fromRows H₂ H₃)) := by
    apply Matrix.ext; intro r c; rcases r with i | i | i | i <;>
      rcases c with j | j | j | j | j <;>
      simp only [dualStdGenMatrix4, Matrix.of_apply, H₀, H₁, H₂, H₃,
        fromRows_apply_inl, fromRows_apply_inr, fromCols_apply_inl, fromCols_apply_inr,
        Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply, mul_zero]
  rw [hG, hH]
  simp only [transpose_fromRows, fromRows_mul, mul_fromCols]
  simp only [G₀, G₁, G₂, G₃, H₀, H₁, H₂, H₃, dualC01, dualC02, dualC03, dualC11,
    transpose_smul, transpose_fromCols, transpose_transpose, transpose_one, transpose_zero,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs13, hs22, hs31, zero_smul,
    fromCols_mul_fromRows, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero,
    add_zero, zero_add]
  simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_neg, Matrix.neg_mul,
    ← Matrix.mul_assoc, neg_add_rev, neg_sub]
  apply Matrix.ext; intro r c; rcases r with a | a | a | a <;> rcases c with b | b | b | b <;>
    simp only [fromRows_apply_inl, fromRows_apply_inr, fromCols_apply_inl, fromCols_apply_inr,
      Matrix.zero_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
      smul_eq_mul] <;> ring

private lemma dualStdGenMatrix4_submatrix_eq {θ : ZMod 4 × ZMod 4} (s₁ s₂ s₃ : RingTheta θ)
    {k₀ k₁ k₂ k₃ g : ℕ}
    (A₀₁ : Matrix (Fin k₀) (Fin k₁) (RingTheta θ)) (A₀₂ : Matrix (Fin k₀) (Fin k₂) (RingTheta θ))
    (A₀₃ : Matrix (Fin k₀) (Fin k₃) (RingTheta θ)) (A₀₄ : Matrix (Fin k₀) (Fin g) (RingTheta θ))
    (A₁₂ : Matrix (Fin k₁) (Fin k₂) (RingTheta θ)) (A₁₃ : Matrix (Fin k₁) (Fin k₃) (RingTheta θ))
    (A₁₄ : Matrix (Fin k₁) (Fin g) (RingTheta θ)) (A₂₃ : Matrix (Fin k₂) (Fin k₃) (RingTheta θ))
    (A₂₄ : Matrix (Fin k₂) (Fin g) (RingTheta θ)) (A₃₄ : Matrix (Fin k₃) (Fin g) (RingTheta θ)) :
    (dualStdGenMatrix4 s₁ s₂ s₃ A₀₁ A₀₂ A₀₃ A₀₄ A₁₂ A₁₃ A₁₄ A₂₃ A₂₄ A₃₄).submatrix id
        (colRevEquiv4 k₀ k₁ k₂ k₃ g) =
      stdGenMatrix4 s₁ s₂ s₃ (-A₃₄)ᵀ (dualC03 A₂₃ A₂₄ A₃₄)ᵀ
        (dualC02 A₁₂ A₁₃ A₁₄ A₂₃ A₂₄ A₃₄)ᵀ (dualC01 A₀₁ A₀₂ A₀₃ A₀₄ A₁₂ A₁₃ A₁₄ A₂₃ A₂₄ A₃₄)ᵀ
        (-A₂₃)ᵀ (A₁₂ * A₂₃ - A₁₃)ᵀ (-(dualC11 A₀₁ A₀₂ A₀₃ A₁₂ A₁₃ A₂₃))ᵀ (-A₁₂)ᵀ
        (A₀₁ * A₁₂ - A₀₂)ᵀ (-A₀₁)ᵀ := by
  apply Matrix.ext; intro r c; rcases r with i | i | i | i <;>
    rcases c with j | j | j | j | j <;>
    simp only [Matrix.submatrix_apply, id_eq, dualStdGenMatrix4, stdGenMatrix4_def,
      Matrix.of_apply, colRevEquiv4, Equiv.coe_fn_mk]

private lemma rowSpanCode_dualStdGenMatrix4 {θ : ZMod 4 × ZMod 4} (s₁ s₂ s₃ : RingTheta θ)
    (hs13 : s₁ * s₃ = 0) (hs22 : s₂ * s₂ = 0)
    (hc1 : Nat.card (Ideal.span ({s₁} : Set (RingTheta θ))) = 8)
    (hc2 : Nat.card (Ideal.span ({s₂} : Set (RingTheta θ))) = 4)
    (hc3 : Nat.card (Ideal.span ({s₃} : Set (RingTheta θ))) = 2)
    {k₀ k₁ k₂ k₃ g : ℕ}
    (A₀₁ : Matrix (Fin k₀) (Fin k₁) (RingTheta θ)) (A₀₂ : Matrix (Fin k₀) (Fin k₂) (RingTheta θ))
    (A₀₃ : Matrix (Fin k₀) (Fin k₃) (RingTheta θ)) (A₀₄ : Matrix (Fin k₀) (Fin g) (RingTheta θ))
    (A₁₂ : Matrix (Fin k₁) (Fin k₂) (RingTheta θ)) (A₁₃ : Matrix (Fin k₁) (Fin k₃) (RingTheta θ))
    (A₁₄ : Matrix (Fin k₁) (Fin g) (RingTheta θ)) (A₂₃ : Matrix (Fin k₂) (Fin k₃) (RingTheta θ))
    (A₂₄ : Matrix (Fin k₂) (Fin g) (RingTheta θ)) (A₃₄ : Matrix (Fin k₃) (Fin g) (RingTheta θ)) :
    rowSpanCode (dualStdGenMatrix4 s₁ s₂ s₃
        A₀₁ A₀₂ A₀₃ A₀₄ A₁₂ A₁₃ A₁₄ A₂₃ A₂₄ A₃₄) =
        (rowSpanCode (stdGenMatrix4 s₁ s₂ s₃
          A₀₁ A₀₂ A₀₃ A₀₄ A₁₂ A₁₃ A₁₄ A₂₃ A₂₄ A₃₄)).euclideanDual ∧
      Nat.card (rowSpanCode (dualStdGenMatrix4 s₁ s₂ s₃
        A₀₁ A₀₂ A₀₃ A₀₄ A₁₂ A₁₃ A₁₄ A₂₃ A₂₄ A₃₄)) = 16 ^ g * 8 ^ k₃ * 4 ^ k₂ * 2 ^ k₁ := by
  have hcardD : Nat.card (rowSpanCode (dualStdGenMatrix4 s₁ s₂ s₃
        A₀₁ A₀₂ A₀₃ A₀₄ A₁₂ A₁₃ A₁₄ A₂₃ A₂₄ A₃₄)) = 16 ^ g * 8 ^ k₃ * 4 ^ k₂ * 2 ^ k₁ := by
    rw [← natCard_submatrix_col_one _ (colRevEquiv4 k₀ k₁ k₂ k₃ g),
      dualStdGenMatrix4_submatrix_eq, natCard_rowSpanCode_stdGenMatrix4, hc1, hc2, hc3]
  have hprod : Nat.card (rowSpanCode (stdGenMatrix4 s₁ s₂ s₃
        A₀₁ A₀₂ A₀₃ A₀₄ A₁₂ A₁₃ A₁₄ A₂₃ A₂₄ A₃₄)) *
      Nat.card (rowSpanCode (dualStdGenMatrix4 s₁ s₂ s₃
        A₀₁ A₀₂ A₀₃ A₀₄ A₁₂ A₁₃ A₁₄ A₂₃ A₂₄ A₃₄)) =
      16 ^ Fintype.card (Fin k₀ ⊕ Fin k₁ ⊕ Fin k₂ ⊕ Fin k₃ ⊕ Fin g) := by
    rw [natCard_rowSpanCode_stdGenMatrix4, hc1, hc2, hc3, hcardD]
    simp only [Fintype.card_sum, Fintype.card_fin]
    have h1 : (16 ^ k₀ * 8 ^ k₁ * 4 ^ k₂ * 2 ^ k₃) * (16 ^ g * 8 ^ k₃ * 4 ^ k₂ * 2 ^ k₁) =
        16 ^ k₀ * 16 ^ g * (8 * 2) ^ k₁ * (4 * 4) ^ k₂ * (2 * 8) ^ k₃ := by
      rw [mul_pow, mul_pow, mul_pow]; ring
    rw [h1]; norm_num; rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]; congr 1; omega
  exact ⟨eq_euclideanDual_of_le_of_natCard_mul
    (rowSpanCode_le_euclideanDual_of_mul_transpose_eq_zero
      (stdGenMatrix4_mul_transpose_dualStdGenMatrix4 s₁ s₂ s₃ hs13 hs22
        A₀₁ A₀₂ A₀₃ A₀₄ A₁₂ A₁₃ A₁₄ A₂₃ A₂₄ A₃₄)) hprod, hcardD⟩

/-- For $\theta \in \mathrm{chainFamilyB}$, `dualStdGenMatrixB` generates the exact Euclidean dual
of the 4-tier standard-form code `rowSpanCode (stdGenMatrixB ...)` and has cardinality
`16 ^ g * 8 ^ k₃ * 4 ^ k₂ * 2 ^ k₁`. -/
theorem rowSpanCode_dualStdGenMatrixB {θ : ZMod 4 × ZMod 4} (hθ : θ ∈ chainFamilyB)
    {k₀ k₁ k₂ k₃ g : ℕ}
    (A₀₁ : Matrix (Fin k₀) (Fin k₁) (RingTheta θ)) (A₀₂ : Matrix (Fin k₀) (Fin k₂) (RingTheta θ))
    (A₀₃ : Matrix (Fin k₀) (Fin k₃) (RingTheta θ)) (A₀₄ : Matrix (Fin k₀) (Fin g) (RingTheta θ))
    (A₁₂ : Matrix (Fin k₁) (Fin k₂) (RingTheta θ)) (A₁₃ : Matrix (Fin k₁) (Fin k₃) (RingTheta θ))
    (A₁₄ : Matrix (Fin k₁) (Fin g) (RingTheta θ)) (A₂₃ : Matrix (Fin k₂) (Fin k₃) (RingTheta θ))
    (A₂₄ : Matrix (Fin k₂) (Fin g) (RingTheta θ)) (A₃₄ : Matrix (Fin k₃) (Fin g) (RingTheta θ)) :
    rowSpanCode (dualStdGenMatrixB A₀₁ A₀₂ A₀₃ A₀₄ A₁₂ A₁₃ A₁₄ A₂₃ A₂₄ A₃₄) =
        (rowSpanCode (stdGenMatrixB A₀₁ A₀₂ A₀₃ A₀₄ A₁₂ A₁₃ A₁₄ A₂₃ A₂₄ A₃₄)).euclideanDual ∧
      Nat.card (rowSpanCode (dualStdGenMatrixB A₀₁ A₀₂ A₀₃ A₀₄ A₁₂ A₁₃ A₁₄ A₂₃ A₂₄ A₃₄)) =
        16 ^ g * 8 ^ k₃ * 4 ^ k₂ * 2 ^ k₁ :=
  have hc := idealChain_chainFamilyB hθ
  rowSpanCode_dualStdGenMatrix4 (wElem θ) 2 (2 * wElem θ) (by fin_cases hθ <;> decide)
    (ringTheta_two_mul_two θ) hc.2.2.2.2.2.2.2.2 hc.2.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.1
    A₀₁ A₀₂ A₀₃ A₀₄ A₁₂ A₁₃ A₁₄ A₂₃ A₂₄ A₃₄

/-- For $\theta \in \mathrm{chainFamilyC}$, `dualStdGenMatrixC` generates the exact Euclidean dual
of the 4-tier standard-form code `rowSpanCode (stdGenMatrixC ...)` and has cardinality
`16 ^ g * 8 ^ k₃ * 4 ^ k₂ * 2 ^ k₁`. -/
theorem rowSpanCode_dualStdGenMatrixC {θ : ZMod 4 × ZMod 4} (hθ : θ ∈ chainFamilyC)
    {k₀ k₁ k₂ k₃ g : ℕ}
    (A₀₁ : Matrix (Fin k₀) (Fin k₁) (RingTheta θ)) (A₀₂ : Matrix (Fin k₀) (Fin k₂) (RingTheta θ))
    (A₀₃ : Matrix (Fin k₀) (Fin k₃) (RingTheta θ)) (A₀₄ : Matrix (Fin k₀) (Fin g) (RingTheta θ))
    (A₁₂ : Matrix (Fin k₁) (Fin k₂) (RingTheta θ)) (A₁₃ : Matrix (Fin k₁) (Fin k₃) (RingTheta θ))
    (A₁₄ : Matrix (Fin k₁) (Fin g) (RingTheta θ)) (A₂₃ : Matrix (Fin k₂) (Fin k₃) (RingTheta θ))
    (A₂₄ : Matrix (Fin k₂) (Fin g) (RingTheta θ)) (A₃₄ : Matrix (Fin k₃) (Fin g) (RingTheta θ)) :
    rowSpanCode (dualStdGenMatrixC A₀₁ A₀₂ A₀₃ A₀₄ A₁₂ A₁₃ A₁₄ A₂₃ A₂₄ A₃₄) =
        (rowSpanCode (stdGenMatrixC A₀₁ A₀₂ A₀₃ A₀₄ A₁₂ A₁₃ A₁₄ A₂₃ A₂₄ A₃₄)).euclideanDual ∧
      Nat.card (rowSpanCode (dualStdGenMatrixC A₀₁ A₀₂ A₀₃ A₀₄ A₁₂ A₁₃ A₁₄ A₂₃ A₂₄ A₃₄)) =
        16 ^ g * 8 ^ k₃ * 4 ^ k₂ * 2 ^ k₁ :=
  have hc := idealChain_chainFamilyC hθ
  rowSpanCode_dualStdGenMatrix4 (1 + wElem θ) 2 (2 + 2 * wElem θ) (by fin_cases hθ <;> decide)
    (ringTheta_two_mul_two θ) hc.2.2.2.2.2.2.2.2 hc.2.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.1
    A₀₁ A₀₂ A₀₃ A₀₄ A₁₂ A₁₃ A₁₄ A₂₃ A₂₄ A₃₄

private lemma natCard_smul_s3_stdGenMatrix4 {θ : ZMod 4 × ZMod 4} (s₁ s₂ s₃ : RingTheta θ)
    (h31 : s₃ * s₁ = 0) (h32 : s₃ * s₂ = 0) (h33 : s₃ * s₃ = 0)
    (hcard3 : Nat.card (Ideal.span ({s₃} : Set (RingTheta θ))) = 2)
    {k₀ k₁ k₂ k₃ g : ℕ}
    (A₀₁ : Matrix (Fin k₀) (Fin k₁) (RingTheta θ)) (A₀₂ : Matrix (Fin k₀) (Fin k₂) (RingTheta θ))
    (A₀₃ : Matrix (Fin k₀) (Fin k₃) (RingTheta θ)) (A₀₄ : Matrix (Fin k₀) (Fin g) (RingTheta θ))
    (A₁₂ : Matrix (Fin k₁) (Fin k₂) (RingTheta θ)) (A₁₃ : Matrix (Fin k₁) (Fin k₃) (RingTheta θ))
    (A₁₄ : Matrix (Fin k₁) (Fin g) (RingTheta θ)) (A₂₃ : Matrix (Fin k₂) (Fin k₃) (RingTheta θ))
    (A₂₄ : Matrix (Fin k₂) (Fin g) (RingTheta θ)) (A₃₄ : Matrix (Fin k₃) (Fin g) (RingTheta θ)) :
    Nat.card ↥(s₃ • rowSpanCode (stdGenMatrix4 s₁ s₂ s₃
        A₀₁ A₀₂ A₀₃ A₀₄ A₁₂ A₁₃ A₁₄ A₂₃ A₂₄ A₃₄)) = 2 ^ k₀ := by
  classical
  let G := stdGenMatrix4 s₁ s₂ s₃ A₀₁ A₀₂ A₀₃ A₀₄ A₁₂ A₁₃ A₁₄ A₂₃ A₂₄ A₃₄
  let I₃ := Ideal.span ({s₃} : Set (RingTheta θ))
  let pack : (Fin k₀ → I₃) → Fin k₀ ⊕ Fin k₁ ⊕ Fin k₂ ⊕ Fin k₃ ⊕ Fin g → RingTheta θ := fun v ↦
    let u := fun i ↦ (v i).1
    Sum.elim u (Sum.elim (u ᵥ* A₀₁)
      (Sum.elim (u ᵥ* A₀₂) (Sum.elim (u ᵥ* A₀₃) (u ᵥ* A₀₄))))
  have hmem_pack : ∀ v, pack v ∈ s₃ • rowSpanCode G := fun v ↦ by
    choose c hc using fun i ↦ Ideal.mem_span_singleton.mp (v i).2
    rw [Submodule.mem_smul_pointwise_iff_exists]
    refine ⟨Sum.elim c (Sum.elim 0 (Sum.elim 0 0)) ᵥ* G, mem_rowSpanCode_iff.mpr ⟨_, rfl⟩,
      funext fun x ↦ ?_⟩
    dsimp only [G]; rw [vecMul_stdGenMatrix4_eq]
    rcases x with j | j | j | j | j <;>
      simp [pack, hc, Matrix.vecMul_apply, dotProduct, Finset.mul_sum, mul_assoc]
  have hsurj : ∀ y ∈ s₃ • rowSpanCode G, ∃ v, pack v = y := by
    rintro _ ⟨x, hx, rfl⟩; obtain ⟨w, rfl⟩ := mem_rowSpanCode_iff.mp hx
    refine ⟨fun i ↦ ⟨s₃ * w (Sum.inl i), Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)⟩,
      funext fun x ↦ ?_⟩
    rcases x with j | j | j | j | j <;>
      simp [pack, G, stdGenMatrix4_def, Matrix.vecMul_apply, dotProduct, Matrix.one_apply,
        Finset.mul_sum, mul_add, mul_comm _ s₃, mul_left_comm s₃, ← mul_assoc, h31, h32, h33]
  let e : (Fin k₀ → I₃) ≃ ↥(s₃ • rowSpanCode G) :=
    Equiv.ofBijective (fun v ↦ ⟨pack v, hmem_pack v⟩)
      ⟨fun _ _ h ↦ funext fun i ↦ Subtype.ext (congrFun (congrArg Subtype.val h) (Sum.inl i)),
        fun ⟨y, hy⟩ ↦ let ⟨v, hv⟩ := hsurj y hy; ⟨v, Subtype.ext hv⟩⟩
  rw [← Nat.card_congr e, Nat.card_fun, hcard3, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma selfDual_stdCode4_type_eq {θ : ZMod 4 × ZMod 4} (s₁ s₂ s₃ : RingTheta θ)
    (hs13 : s₁ * s₃ = 0) (hs22 : s₂ * s₂ = 0)
    (h31 : s₃ * s₁ = 0) (h32 : s₃ * s₂ = 0) (h33 : s₃ * s₃ = 0)
    (hc1 : Nat.card (Ideal.span ({s₁} : Set (RingTheta θ))) = 8)
    (hc2 : Nat.card (Ideal.span ({s₂} : Set (RingTheta θ))) = 4)
    (hc3 : Nat.card (Ideal.span ({s₃} : Set (RingTheta θ))) = 2)
    {k₀ k₁ k₂ k₃ g : ℕ}
    (A₀₁ : Matrix (Fin k₀) (Fin k₁) (RingTheta θ)) (A₀₂ : Matrix (Fin k₀) (Fin k₂) (RingTheta θ))
    (A₀₃ : Matrix (Fin k₀) (Fin k₃) (RingTheta θ)) (A₀₄ : Matrix (Fin k₀) (Fin g) (RingTheta θ))
    (A₁₂ : Matrix (Fin k₁) (Fin k₂) (RingTheta θ)) (A₁₃ : Matrix (Fin k₁) (Fin k₃) (RingTheta θ))
    (A₁₄ : Matrix (Fin k₁) (Fin g) (RingTheta θ)) (A₂₃ : Matrix (Fin k₂) (Fin k₃) (RingTheta θ))
    (A₂₄ : Matrix (Fin k₂) (Fin g) (RingTheta θ)) (A₃₄ : Matrix (Fin k₃) (Fin g) (RingTheta θ))
    (hsd : (rowSpanCode (stdGenMatrix4 s₁ s₂ s₃
        A₀₁ A₀₂ A₀₃ A₀₄ A₁₂ A₁₃ A₁₄ A₂₃ A₂₄ A₃₄)).IsSelfDual) :
    k₁ = k₃ ∧ 2 * k₀ + 2 * k₁ + k₂ = k₀ + k₁ + k₂ + k₃ + g := by
  have hk0g : k₀ = g := Nat.pow_right_injective (by norm_num : 1 < 2) <| by
    dsimp only
    rw [← natCard_smul_s3_stdGenMatrix4 s₁ s₂ s₃ h31 h32 h33 hc3
        A₀₁ A₀₂ A₀₃ A₀₄ A₁₂ A₁₃ A₁₄ A₂₃ A₂₄ A₃₄,
      ← natCard_smul_s3_stdGenMatrix4 s₁ s₂ s₃ h31 h32 h33 hc3
        (-A₃₄)ᵀ (dualC03 A₂₃ A₂₄ A₃₄)ᵀ
        (dualC02 A₁₂ A₁₃ A₁₄ A₂₃ A₂₄ A₃₄)ᵀ (dualC01 A₀₁ A₀₂ A₀₃ A₀₄ A₁₂ A₁₃ A₁₄ A₂₃ A₂₄ A₃₄)ᵀ
        (-A₂₃)ᵀ (A₁₂ * A₂₃ - A₁₃)ᵀ (-(dualC11 A₀₁ A₀₂ A₀₃ A₁₂ A₁₃ A₂₃))ᵀ (-A₁₂)ᵀ
        (A₀₁ * A₁₂ - A₀₂)ᵀ (-A₀₁)ᵀ,
      ← dualStdGenMatrix4_submatrix_eq, natCard_submatrix_col _ (colRevEquiv4 k₀ k₁ k₂ k₃ g) s₃,
      (rowSpanCode_dualStdGenMatrix4 s₁ s₂ s₃ hs13 hs22 hc1 hc2 hc3
        A₀₁ A₀₂ A₀₃ A₀₄ A₁₂ A₁₃ A₁₄ A₂₃ A₂₄ A₃₄).1,
      hsd.euclideanDual_eq]
  have hcardC := natCard_eq_of_isSelfDual hsd
  rw [natCard_rowSpanCode_stdGenMatrix4, hc1, hc2, hc3] at hcardC
  simp only [Fintype.card_sum, Fintype.card_fin] at hcardC
  have hexp := Nat.pow_right_injective (by norm_num : 1 < 2) <|
    calc 2 ^ (4 * k₀ + 3 * k₁ + 2 * k₂ + k₃) =
          (2 ^ 4) ^ k₀ * (2 ^ 3) ^ k₁ * (2 ^ 2) ^ k₂ * 2 ^ k₃ := by simp only [pow_add, pow_mul]
      _ = (2 ^ 2) ^ (k₀ + (k₁ + (k₂ + (k₃ + g)))) := by norm_num; exact hcardC
      _ = 2 ^ (2 * (k₀ + (k₁ + (k₂ + (k₃ + g))))) := by rw [← pow_mul]
  omega

/-- If a 4-tier standard-form code of type `{k₀, k₁, k₂, k₃}` over `RingTheta θ`
($\theta \in \mathrm{chainFamilyB}$) of length `n = k₀ + k₁ + k₂ + k₃ + g` is self-dual, then
`k₁ = k₃` and `2 * k₀ + 2 * k₁ + k₂ = n`. -/
theorem selfDual_stdCodeB_type_eq {θ : ZMod 4 × ZMod 4} (hθ : θ ∈ chainFamilyB)
    {k₀ k₁ k₂ k₃ g : ℕ}
    (A₀₁ : Matrix (Fin k₀) (Fin k₁) (RingTheta θ)) (A₀₂ : Matrix (Fin k₀) (Fin k₂) (RingTheta θ))
    (A₀₃ : Matrix (Fin k₀) (Fin k₃) (RingTheta θ)) (A₀₄ : Matrix (Fin k₀) (Fin g) (RingTheta θ))
    (A₁₂ : Matrix (Fin k₁) (Fin k₂) (RingTheta θ)) (A₁₃ : Matrix (Fin k₁) (Fin k₃) (RingTheta θ))
    (A₁₄ : Matrix (Fin k₁) (Fin g) (RingTheta θ)) (A₂₃ : Matrix (Fin k₂) (Fin k₃) (RingTheta θ))
    (A₂₄ : Matrix (Fin k₂) (Fin g) (RingTheta θ)) (A₃₄ : Matrix (Fin k₃) (Fin g) (RingTheta θ))
    (hsd : (rowSpanCode (stdGenMatrixB
        A₀₁ A₀₂ A₀₃ A₀₄ A₁₂ A₁₃ A₁₄ A₂₃ A₂₄ A₃₄)).IsSelfDual) :
    k₁ = k₃ ∧ 2 * k₀ + 2 * k₁ + k₂ = k₀ + k₁ + k₂ + k₃ + g :=
  have hc := idealChain_chainFamilyB hθ
  selfDual_stdCode4_type_eq (wElem θ) 2 (2 * wElem θ)
    (by fin_cases hθ <;> decide) (ringTheta_two_mul_two θ)
    (by fin_cases hθ <;> decide) (by fin_cases hθ <;> decide) (by fin_cases hθ <;> decide)
    hc.2.2.2.2.2.2.2.2 hc.2.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.1
    A₀₁ A₀₂ A₀₃ A₀₄ A₁₂ A₁₃ A₁₄ A₂₃ A₂₄ A₃₄ hsd

/-- If a 4-tier standard-form code of type `{k₀, k₁, k₂, k₃}` over `RingTheta θ`
($\theta \in \mathrm{chainFamilyC}$) of length `n = k₀ + k₁ + k₂ + k₃ + g` is self-dual, then
`k₁ = k₃` and `2 * k₀ + 2 * k₁ + k₂ = n`. -/
theorem selfDual_stdCodeC_type_eq {θ : ZMod 4 × ZMod 4} (hθ : θ ∈ chainFamilyC)
    {k₀ k₁ k₂ k₃ g : ℕ}
    (A₀₁ : Matrix (Fin k₀) (Fin k₁) (RingTheta θ)) (A₀₂ : Matrix (Fin k₀) (Fin k₂) (RingTheta θ))
    (A₀₃ : Matrix (Fin k₀) (Fin k₃) (RingTheta θ)) (A₀₄ : Matrix (Fin k₀) (Fin g) (RingTheta θ))
    (A₁₂ : Matrix (Fin k₁) (Fin k₂) (RingTheta θ)) (A₁₃ : Matrix (Fin k₁) (Fin k₃) (RingTheta θ))
    (A₁₄ : Matrix (Fin k₁) (Fin g) (RingTheta θ)) (A₂₃ : Matrix (Fin k₂) (Fin k₃) (RingTheta θ))
    (A₂₄ : Matrix (Fin k₂) (Fin g) (RingTheta θ)) (A₃₄ : Matrix (Fin k₃) (Fin g) (RingTheta θ))
    (hsd : (rowSpanCode (stdGenMatrixC
        A₀₁ A₀₂ A₀₃ A₀₄ A₁₂ A₁₃ A₁₄ A₂₃ A₂₄ A₃₄)).IsSelfDual) :
    k₁ = k₃ ∧ 2 * k₀ + 2 * k₁ + k₂ = k₀ + k₁ + k₂ + k₃ + g :=
  have hc := idealChain_chainFamilyC hθ
  selfDual_stdCode4_type_eq (1 + wElem θ) 2 (2 + 2 * wElem θ)
    (by fin_cases hθ <;> decide) (ringTheta_two_mul_two θ)
    (by fin_cases hθ <;> decide) (by fin_cases hθ <;> decide) (by fin_cases hθ <;> decide)
    hc.2.2.2.2.2.2.2.2 hc.2.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.1
    A₀₁ A₀₂ A₀₃ A₀₄ A₁₂ A₁₃ A₁₄ A₂₃ A₂₄ A₃₄ hsd

/-! ### Section 4.3: Existence of Self-Dual Codes of Every Length $n$ -/

/-- The 2-torsion ideal `{0, 2, 2w, 2+2w}` of `RingTheta θ`, which is an ideal of cardinality 4
with `x * y = 0` for all `x, y` in the ideal across all 16 parameter pairs `θ`. -/
@[expose] def twoTorsionIdeal (θ : ZMod 4 × ZMod 4) : Ideal (RingTheta θ) where
  carrier := {x | (x.re = 0 ∨ x.re = 2) ∧ (x.im = 0 ∨ x.im = 2)}
  add_mem' {x y} hx hy := ⟨by
      rcases hx.1 with h | h <;> rcases hy.1 with h' | h' <;>
        (change x.re + y.re = 0 ∨ x.re + y.re = 2; rw [h, h']; decide),
    by
      rcases hx.2 with h | h <;> rcases hy.2 with h' | h' <;>
        (change x.im + y.im = 0 ∨ x.im + y.im = 2; rw [h, h']; decide)⟩
  zero_mem' := ⟨Or.inl rfl, Or.inl rfl⟩
  smul_mem' r {x} hx := by
    have hdec : ∀ (θ : ZMod 4 × ZMod 4) (r₁ r₂ x₁ x₂ : ZMod 4),
        (x₁ = 0 ∨ x₁ = 2) → (x₂ = 0 ∨ x₂ = 2) →
        ((mulTable θ (r₁, r₂) (x₁, x₂)).1 = 0 ∨ (mulTable θ (r₁, r₂) (x₁, x₂)).1 = 2) ∧
        ((mulTable θ (r₁, r₂) (x₁, x₂)).2 = 0 ∨ (mulTable θ (r₁, r₂) (x₁, x₂)).2 = 2) := by decide
    simpa [mulTable_eq] using hdec θ r.re r.im x.re x.im hx.1 hx.2

theorem mem_twoTorsionIdeal_iff (θ : ZMod 4 × ZMod 4) (x : RingTheta θ) :
    x ∈ twoTorsionIdeal θ ↔ (x.re = 0 ∨ x.re = 2) ∧ (x.im = 0 ∨ x.im = 2) := Iff.rfl

theorem twoTorsionIdeal_mul_eq_zero (θ : ZMod 4 × ZMod 4) {x y : RingTheta θ}
    (hx : x ∈ twoTorsionIdeal θ) (hy : y ∈ twoTorsionIdeal θ) : x * y = 0 := by
  have h4 : (2 : ZMod 4) * 2 = 0 := rfl
  rcases hx.1 with h1 | h1 <;> rcases hx.2 with h2 | h2 <;>
    rcases hy.1 with h3 | h3 <;> rcases hy.2 with h4' | h4' <;>
    ext <;> simp [h1, h2, h3, h4', h4, mul_assoc]

theorem natCard_twoTorsionIdeal (θ : ZMod 4 × ZMod 4) : Nat.card (twoTorsionIdeal θ) = 4 := by
  let e : twoTorsionIdeal θ ≃
      {p : ZMod 4 × ZMod 4 // (p.1 = 0 ∨ p.1 = 2) ∧ (p.2 = 0 ∨ p.2 = 2)} :=
    ⟨fun x ↦ ⟨(x.1.re, x.1.im), x.2⟩, fun p ↦ ⟨⟨p.1.1, p.1.2⟩, p.2⟩,
      fun _ ↦ Subtype.ext (QuadraticAlgebra.ext rfl rfl), fun _ ↦ Subtype.ext (Prod.ext rfl rfl)⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]; decide

/-- The `n`-fold direct power `(twoTorsionIdeal θ) ^ n`, a self-dual linear code of length `n`
over `RingTheta θ` for every `θ` and every `n : ℕ`. -/
@[expose] def twoTorsionCode (θ : ZMod 4 × ZMod 4) (n : ℕ) :
    LinearCode (RingTheta θ) (Fin n) where
  carrier := {x | ∀ i, x i ∈ twoTorsionIdeal θ}
  add_mem' hx hy i := (twoTorsionIdeal θ).add_mem (hx i) (hy i)
  zero_mem' _ := (twoTorsionIdeal θ).zero_mem
  smul_mem' r _ hx i := (twoTorsionIdeal θ).smul_mem r (hx i)

/-- `twoTorsionCode θ n` is self-dual of length `n` for every `θ : ZMod 4 × ZMod 4` and every
`n : ℕ`. -/
theorem isSelfDual_twoTorsionCode (θ : ZMod 4 × ZMod 4) (n : ℕ) :
    (twoTorsionCode θ n).IsSelfDual := by
  rw [isSelfDual_iff_isSelfOrthogonal_and_natCard]
  refine ⟨Submodule.isSelfOrthogonal_iff.mpr fun _ hx _ hy ↦
    by simp [dotProduct, twoTorsionIdeal_mul_eq_zero θ (hx _) (hy _)], ?_⟩
  let e : twoTorsionCode θ n ≃ (Fin n → twoTorsionIdeal θ) :=
    ⟨fun x i ↦ ⟨x.1 i, x.2 i⟩, fun f ↦ ⟨fun i ↦ (f i).1, fun i ↦ (f i).2⟩,
      fun _ ↦ Subtype.ext rfl, fun _ ↦ rfl⟩
  rw [Nat.card_congr e, Nat.card_fun, natCard_twoTorsionIdeal,
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- For every `θ : ZMod 4 × ZMod 4` and every `n : ℕ`, there exists a self-dual linear code of
length `n` over `RingTheta θ`. -/
theorem exists_selfDual_linearCode (θ : ZMod 4 × ZMod 4) (n : ℕ) :
    ∃ C : LinearCode (RingTheta θ) (Fin n), C.IsSelfDual :=
  ⟨twoTorsionCode θ n, isSelfDual_twoTorsionCode θ n⟩

/-- For `n = 1`, the constant-vector code `twoTorsionCode θ 1 = {(x) | x ∈ {0, 2, 2w, 2+2w}}` is
self-dual (`isSelfDual_twoTorsionCode θ 1`), whereas for `n ≥ 2` no subcode of the constant-vector
code `Set.range constVec` can be self-dual. -/
theorem not_isSelfDual_of_subset_range_constVec (θ : ZMod 4 × ZMod 4) {n : ℕ} (hn : 2 ≤ n)
    (C : LinearCode (RingTheta θ) (Fin n))
    (hsub : (C : Set (Fin n → RingTheta θ)) ⊆ Set.range constVec) : ¬ C.IsSelfDual := by
  classical
  intro hsd
  have hcard : Nat.card C = 4 ^ n := by simpa using natCard_eq_of_isSelfDual hsd
  let f : C → RingTheta θ := fun x ↦ x.1 ⟨0, by omega⟩
  have hf_inj : Function.Injective f := fun x y hxy ↦ Subtype.ext <| by
    obtain ⟨cx, hcx⟩ := hsub x.2; obtain ⟨cy, hcy⟩ := hsub y.2
    have hcx0 : cx = f x := congrFun hcx ⟨0, by omega⟩
    have hcy0 : cy = f y := congrFun hcy ⟨0, by omega⟩
    rw [← hcx, ← hcy, hcx0, hcy0, hxy]
  have hle16 : Nat.card C ≤ 16 :=
    (Nat.card_le_card_of_injective f hf_inj).trans (by rw [natCard_ringTheta])
  by_cases hn3 : 3 ≤ n
  · have : 64 ≤ 4 ^ n := Nat.pow_le_pow_right (by norm_num : 1 ≤ 4) hn3; omega
  · have hn2 : n = 2 := by omega
    subst hn2
    have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hf_inj, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard,
        natCard_ringTheta]; norm_num⟩
    obtain ⟨x, hx1⟩ := hbij.2 1; obtain ⟨c, hc⟩ := hsub x.2
    have hc1 : c = 1 := (congrFun hc ⟨0, by omega⟩).trans hx1
    have h1mem : constVec (1 : RingTheta θ) ∈ C := by rw [← hc1, hc]; exact x.2
    have hre := congrArg QuadraticAlgebra.re (Submodule.isSelfOrthogonal_iff.mp
      hsd.isSelfOrthogonal (constVec 1) h1mem (constVec 1) h1mem)
    simp only [dotProduct, constVec_apply, Fin.sum_univ_two, mul_one,
      QuadraticAlgebra.re_add, QuadraticAlgebra.re_one, QuadraticAlgebra.re_zero] at hre
    revert hre; decide

/-! ### Section 4.4: Theorem 6 — Constant Codewords in Self-Dual Codes -/

private def z4Cast (θ : ZMod 4 × ZMod 4) (m : ZMod 4) : RingTheta θ := ⟨m, 0⟩

private lemma natCast_eq_z4Cast (θ : ZMod 4 × ZMod 4) (m : ℕ) :
    (m : RingTheta θ) = z4Cast θ m := by ext <;> simp [z4Cast]

private lemma sum_ite_const {α R : Type*} [Fintype α] [NonAssocSemiring R]
    (P : α → Prop) [DecidablePred P] (a : R) :
    (∑ i : α, if P i then a else 0) = ((Finset.univ.filter P).card : ℕ) * a := by
  rw [← Finset.sum_boole, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp

private lemma chainFamilyA_zmod4_solve :
    ∀ θ ∈ chainFamilyA, ∀ x1 x2 x3 : ZMod 4,
      x1 + x2 * θ.1 + x3 * (1 + θ.1) = 0 → x2 * θ.2 + x3 * (2 + θ.2) = 0 →
      x1 = x2 ∧ x3 = x2 := by decide

private lemma chainFamilyA_sq_counts_eq {θ : ZMod 4 × ZMod 4} (hθ : θ ∈ chainFamilyA)
    {n : ℕ} (c : Fin n → RingTheta θ) (hc : c ⬝ᵥ c = 0) :
    let n1 : ZMod 4 := ((Finset.univ.filter fun i ↦ (c i) ^ 2 = 1).card : ℕ)
    let nw2 : ZMod 4 := ((Finset.univ.filter fun i ↦ (c i) ^ 2 = wElem θ ^ 2).card : ℕ)
    let n1w2 : ZMod 4 := ((Finset.univ.filter fun i ↦ (c i) ^ 2 = (1 + wElem θ) ^ 2).card : ℕ)
    n1 = nw2 ∧ n1w2 = nw2 := by
  dsimp only
  have hterm : ∀ x : RingTheta θ, x ^ 2 = (if x ^ 2 = 1 then (1 : RingTheta θ) else 0) +
      (if x ^ 2 = wElem θ ^ 2 then wElem θ ^ 2 else 0) +
      (if x ^ 2 = (1 + wElem θ) ^ 2 then (1 + wElem θ) ^ 2 else 0) := fun x ↦ by
    fin_cases hθ <;> rcases x with ⟨a, b⟩ <;> rcases zmod4_cases a with rfl | rfl | rfl | rfl <;>
      rcases zmod4_cases b with rfl | rfl | rfl | rfl <;> decide
  have hsum : (0 : RingTheta θ) =
      (((Finset.univ.filter fun i ↦ (c i) ^ 2 = 1).card : ℕ) : RingTheta θ) * 1 +
      (((Finset.univ.filter fun i ↦ (c i) ^ 2 = wElem θ ^ 2).card : ℕ) : RingTheta θ) *
        wElem θ ^ 2 +
      (((Finset.univ.filter fun i ↦ (c i) ^ 2 = (1 + wElem θ) ^ 2).card : ℕ) : RingTheta θ) *
        (1 + wElem θ) ^ 2 := by
    rw [← show ∑ i : Fin n, (c i) ^ 2 = 0 by simpa [dotProduct, sq] using hc]
    conv_lhs => arg 2; ext i; rw [hterm (c i)]
    simp only [Finset.sum_add_distrib, sum_ite_const]
  have hw2 : (wElem θ ^ 2).re = θ.1 ∧ (wElem θ ^ 2).im = θ.2 := by simp [sq, wElem_def]
  have h1w2 : ((1 + wElem θ) ^ 2).re = 1 + θ.1 ∧ ((1 + wElem θ) ^ 2).im = 2 + θ.2 :=
    ⟨by simp [sq, wElem_def], by simp [sq, wElem_def]; ring⟩
  have hre0 := congrArg QuadraticAlgebra.re hsum.symm
  have him0 := congrArg QuadraticAlgebra.im hsum.symm
  simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_mul, QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast,
    QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero, hw2.1, hw2.2, h1w2.1, h1w2.2,
    mul_one, mul_zero, zero_mul, add_zero, zero_add] at hre0 him0
  exact chainFamilyA_zmod4_solve θ hθ _ _ _ hre0 him0

private lemma constVec_mem_of_mul_eq_mul_sq {θ : ZMod 4 × ZMod 4} {n : ℕ}
    {C : LinearCode (RingTheta θ) (Fin n)} (hsd : C.IsSelfDual)
    (s : RingTheta θ) (hrel : ∀ x : RingTheta θ, s * x = s * x ^ 2) : constVec s ∈ C := by
  rw [Submodule.isSelfDual_iff.mp hsd, Submodule.mem_euclideanDual]; intro c hc
  calc c ⬝ᵥ constVec s = ∑ i : Fin n, s * c i := by simp [dotProduct, constVec_apply, mul_comm]
    _ = ∑ i : Fin n, s * (c i) ^ 2 := Finset.sum_congr rfl fun i _ ↦ hrel (c i)
    _ = s * (c ⬝ᵥ c) := by simp [dotProduct, sq, Finset.mul_sum]
    _ = 0 := by rw [(Submodule.isSelfOrthogonal_iff.mp hsd.isSelfOrthogonal) c hc c hc, mul_zero]

/-- Constant 2-torsion codewords in any self-dual linear code `C` of length `n` over `RingTheta θ`:
- (i) if $\theta \in \{1+w, 3+w, 1+3w, 3+3w\}$, then $\mathbf{2} \in C$ (and in fact all three of
  $\mathbf{2}, \mathbf{2w}, \mathbf{2+2w}$ lie in $C$);
- (ii) if $\theta \in \{2, 2+2w\}$, then $\mathbf{2w} \in C$;
- (iii) if $\theta \in \{3, 1+2w\}$, then $\mathbf{2+2w} \in C$. -/
theorem constVec_twoTorsion_mem_of_isSelfDual {θ : ZMod 4 × ZMod 4} {n : ℕ}
    (C : LinearCode (RingTheta θ) (Fin n)) (hsd : C.IsSelfDual) :
    (θ ∈ chainFamilyA →
      constVec (2 : RingTheta θ) ∈ C ∧ constVec (2 * wElem θ) ∈ C ∧
        constVec (2 + 2 * wElem θ) ∈ C) ∧
    (θ ∈ chainFamilyB → constVec (2 * wElem θ) ∈ C) ∧
    (θ ∈ chainFamilyC → constVec (2 + 2 * wElem θ) ∈ C) := by
  have horth := Submodule.isSelfOrthogonal_iff.mp hsd.isSelfOrthogonal
  refine ⟨fun hθ ↦ ?_, fun hθ ↦ constVec_mem_of_mul_eq_mul_sq hsd _ fun x ↦ ?_,
    fun hθ ↦ constVec_mem_of_mul_eq_mul_sq hsd _ fun x ↦ ?_⟩
  · have h2mem : constVec (2 : RingTheta θ) ∈ C := by
      rw [Submodule.isSelfDual_iff.mp hsd, Submodule.mem_euclideanDual]; intro c hc
      obtain ⟨heq1, heq2⟩ := chainFamilyA_sq_counts_eq hθ c (horth c hc c hc)
      have h2x : ∀ x : RingTheta θ, (2 : RingTheta θ) * x =
          (if x ^ 2 = 1 then (2 : RingTheta θ) else 0) +
          (if x ^ 2 = wElem θ ^ 2 then 2 * wElem θ else 0) +
          (if x ^ 2 = (1 + wElem θ) ^ 2 then 2 + 2 * wElem θ else 0) := fun x ↦ by
        fin_cases hθ <;> rcases x with ⟨a, b⟩ <;>
          rcases zmod4_cases a with rfl | rfl | rfl | rfl <;>
          rcases zmod4_cases b with rfl | rfl | rfl | rfl <;> decide
      have hsum : c ⬝ᵥ constVec (2 : RingTheta θ) =
          z4Cast θ ((Finset.univ.filter fun i ↦ (c i) ^ 2 = 1).card : ℕ) * 2 +
          z4Cast θ ((Finset.univ.filter fun i ↦ (c i) ^ 2 = wElem θ ^ 2).card : ℕ) *
            (2 * wElem θ) +
          z4Cast θ ((Finset.univ.filter fun i ↦ (c i) ^ 2 = (1 + wElem θ) ^ 2).card : ℕ) *
            (2 + 2 * wElem θ) := by
        rw [show c ⬝ᵥ constVec (2 : RingTheta θ) = ∑ i : Fin n, (2 : RingTheta θ) * c i by
          simp [dotProduct, constVec_apply, mul_comm]]
        conv_lhs => arg 2; ext i; rw [h2x (c i)]
        simp only [Finset.sum_add_distrib, sum_ite_const, natCast_eq_z4Cast]
      rw [hsum, heq1, heq2]
      calc z4Cast θ _ * 2 + z4Cast θ _ * (2 * wElem θ) + z4Cast θ _ * (2 + 2 * wElem θ) =
            z4Cast θ _ * ((4 : RingTheta θ) + (4 : RingTheta θ) * wElem θ) := by ring
        _ = 0 := by rw [ringTheta_four_eq_zero]; ring
    refine ⟨h2mem, ?_, ?_⟩
    · rw [show constVec (2 * wElem θ) = wElem θ • constVec (2 : RingTheta θ) by
        funext _; simp [constVec_apply, mul_comm]]
      exact C.smul_mem (wElem θ) h2mem
    · rw [show constVec (2 + 2 * wElem θ) = (1 + wElem θ) • constVec (2 : RingTheta θ) by
        funext _; simp [constVec_apply]; ring]
      exact C.smul_mem (1 + wElem θ) h2mem
  · fin_cases hθ <;> rcases x with ⟨a, b⟩ <;> rcases zmod4_cases a with rfl | rfl | rfl | rfl <;>
      rcases zmod4_cases b with rfl | rfl | rfl | rfl <;> decide
  · fin_cases hθ <;> rcases x with ⟨a, b⟩ <;> rcases zmod4_cases a with rfl | rfl | rfl | rfl <;>
      rcases zmod4_cases b with rfl | rfl | rfl | rfl <;> decide

/-- If `C` is a self-dual linear code over `RingTheta θ` with `θ ∈ chainFamilyA ∪ chainFamilyC`,
then `constVec (2 + 2 * wElem θ) ∈ C` and `gauVec θ '' C` is a complement DNA code. -/
theorem isComplementDnaCode_of_isSelfDual {θ : ZMod 4 × ZMod 4}
    (hθ : θ ∈ chainFamilyA ∪ chainFamilyC) {n : ℕ}
    (C : LinearCode (RingTheta θ) (Fin n)) (hsd : C.IsSelfDual) :
    IsComplementDnaCode (gauVec θ '' (C : Set (Fin n → RingTheta θ))) := by
  rw [isComplementDnaCode_linearCode_iff]
  rcases Finset.mem_union.mp hθ with hA | hC
  · exact ((constVec_twoTorsion_mem_of_isSelfDual C hsd).1 hA).2.2
  · exact (constVec_twoTorsion_mem_of_isSelfDual C hsd).2.2 hC

/-! ### Pure Double-Circulant Self-Dual Codes (Theorems 7–9 and Remark 11) -/

private lemma rowCirculant_last_col {R : Type*} {n : ℕ} (a : Fin n → R) (i j : Fin n)
    (hj : j.1 = n - 1) : Matrix.rowCirculant a i j = a (Fin.rev i) := by
  rw [Matrix.rowCirculant_apply]
  congr 1
  apply Fin.ext
  have hi := i.isLt
  rw [Fin.val_sub]
  change (n - i.1 + j.1) % n = n - (i.1 + 1)
  rw [hj, show n - i.1 + (n - 1) = (n - (i.1 + 1)) + n by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]

/-- Pure double-circulant generator matrix $G_\theta = (u I_n \mid B_n)$ of size `n × (2 * n)`
over `RingTheta θ`, where `B_n = Matrix.rowCirculant a`. -/
@[expose] def doubleCirculantGenMatrix {θ : ZMod 4 × ZMod 4} {n : ℕ}
    (u : RingTheta θ) (a : Fin n → RingTheta θ) :
    Matrix (Fin n) (Fin (2 * n)) (RingTheta θ) :=
  Matrix.of fun r c ↦
    if h : c.1 < n then if r = ⟨c.1, h⟩ then u else 0
    else Matrix.rowCirculant a r ⟨c.1 - n, by omega⟩

theorem doubleCirculantGenMatrix_apply_left {θ : ZMod 4 × ZMod 4} {n : ℕ}
    (u : RingTheta θ) (a : Fin n → RingTheta θ) (r i : Fin n) :
    doubleCirculantGenMatrix u a r ⟨i.1, by omega⟩ = if r = i then u else 0 := by
  simp [doubleCirculantGenMatrix, i.isLt]

theorem doubleCirculantGenMatrix_apply_right {θ : ZMod 4 × ZMod 4} {n : ℕ}
    (u : RingTheta θ) (a : Fin n → RingTheta θ) (r j : Fin n) :
    doubleCirculantGenMatrix u a r ⟨n + j.1, by omega⟩ = Matrix.rowCirculant a r j := by
  simp [doubleCirculantGenMatrix, show ¬ n + j.1 < n by omega]

private def twoMulEquiv (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
  finSumFinEquiv.trans (finCongr (two_mul n).symm)

theorem doubleCirculant_sum_sq_eq_zero {θ : ZMod 4 × ZMod 4} {n : ℕ} (hn : 0 < n)
    (u : RingTheta θ) (a : Fin n → RingTheta θ)
    (horth : (rowSpanCode (doubleCirculantGenMatrix u a)).IsSelfOrthogonal) :
    u ^ 2 + ∑ i : Fin n, (a i) ^ 2 = 0 := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let r₀ : Fin n := 0
  have hrow := Submodule.isSelfOrthogonal_iff.mp horth
    ((doubleCirculantGenMatrix u a).row r₀) (row_mem_rowSpanCode _ r₀)
    ((doubleCirculantGenMatrix u a).row r₀) (row_mem_rowSpanCode _ r₀)
  rw [dotProduct, ← Fintype.sum_equiv (twoMulEquiv n)
    (fun x ↦ (doubleCirculantGenMatrix u a).row r₀ (twoMulEquiv n x) *
      (doubleCirculantGenMatrix u a).row r₀ (twoMulEquiv n x))
    (fun y ↦ (doubleCirculantGenMatrix u a).row r₀ y *
      (doubleCirculantGenMatrix u a).row r₀ y) (fun _ ↦ rfl), Fintype.sum_sum_type] at hrow
  have hleft_i : ∀ i : Fin n,
      (doubleCirculantGenMatrix u a).row r₀ (twoMulEquiv n (Sum.inl i)) =
        if r₀ = i then u else 0 := fun i ↦ by
    rw [Matrix.row_apply, show twoMulEquiv n (Sum.inl i) = ⟨i.1, by omega⟩ from
      Fin.ext (by simp [twoMulEquiv]), doubleCirculantGenMatrix_apply_left]
  have hleft : ∑ i : Fin n, (doubleCirculantGenMatrix u a).row r₀ (twoMulEquiv n (Sum.inl i)) *
      (doubleCirculantGenMatrix u a).row r₀ (twoMulEquiv n (Sum.inl i)) = u ^ 2 := by
    simp only [hleft_i, ite_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, sq]
  have hright : ∑ j : Fin n, (doubleCirculantGenMatrix u a).row r₀ (twoMulEquiv n (Sum.inr j)) *
      (doubleCirculantGenMatrix u a).row r₀ (twoMulEquiv n (Sum.inr j)) =
      ∑ j : Fin n, (a j) ^ 2 := Finset.sum_congr rfl fun j _ ↦ by
    rw [Matrix.row_apply, show twoMulEquiv n (Sum.inr j) = ⟨n + j.1, by omega⟩ from
      Fin.ext (by simp [twoMulEquiv, Nat.add_comm]), doubleCirculantGenMatrix_apply_right,
      Matrix.rowCirculant_row_zero a j, sq]
  rw [hleft, hright] at hrow; exact hrow

/-- For `n = 1`, if `(u | a₀)` generates a self-dual linear code over `RingTheta θ` with
`u ∈ unitSet θ`, then `a₀ ∈ unitSet θ` for all 16 rings `RingTheta θ`. -/
theorem mem_unitSet_of_doubleCirculant_n_eq_one (θ : ZMod 4 × ZMod 4)
    (u : RingTheta θ) (hu : u ∈ unitSet θ) (a : Fin 1 → RingTheta θ)
    (hsd : (rowSpanCode (doubleCirculantGenMatrix u a)).IsSelfDual) :
    ∀ i : Fin 1, a i ∈ unitSet θ := fun i ↦ by
  fin_cases i
  have hsq := doubleCirculant_sum_sq_eq_zero Nat.one_pos u a hsd.isSelfOrthogonal
  simp only [Fin.sum_univ_one] at hsq
  have hu2 : IsUnit (a 0 * a 0) := by
    rw [← sq, eq_neg_of_add_eq_zero_right hsq]; exact ((mem_unitSet_iff.mp hu).pow 2).neg
  exact mem_unitSet_iff.mpr (isUnit_of_mul_isUnit_left hu2)

private def zmod4Pairs : List (ZMod 4 × ZMod 4) :=
  ([0, 1, 2, 3] : List (ZMod 4)).flatMap fun a ↦ ([0, 1, 2, 3] : List (ZMod 4)).map (a, ·)

private lemma mem_zmod4Pairs (p : ZMod 4 × ZMod 4) : p ∈ zmod4Pairs := by
  rcases p with ⟨a, b⟩; rcases zmod4_cases a with rfl | rfl | rfl | rfl <;>
    rcases zmod4_cases b with rfl | rfl | rfl | rfl <;> decide

private lemma chainRing_zd_sq_even :
    ∀ θ ∈ chainRingParams, ∀ p ∈ zmod4Pairs, ∀ y ∈ zmod4Pairs,
      y ≠ (0, 0) → mulTable θ p y = (0, 0) →
      ((mulTable θ p p).1 = 0 ∨ (mulTable θ p p).1 = 2) ∧
        ((mulTable θ p p).2 = 0 ∨ (mulTable θ p p).2 = 2) := by decide

/-- If `G_θ = (u I_n | B_n)` generates a self-dual code over a chain ring (`θ ∈ chainRingParams`)
with `u ∈ unitSet θ`, then at least one entry `a i` of `B_n` is a unit in `RingTheta θ`. -/
theorem exists_mem_unitSet_of_doubleCirculant {θ : ZMod 4 × ZMod 4} (hθ : θ ∈ chainRingParams)
    {n : ℕ} (hn : 0 < n) (u : RingTheta θ) (hu : u ∈ unitSet θ) (a : Fin n → RingTheta θ)
    (hsd : (rowSpanCode (doubleCirculantGenMatrix u a)).IsSelfDual) :
    ∃ i : Fin n, a i ∈ unitSet θ := by
  by_contra hall; push Not at hall
  have hzd : ∀ i : Fin n, a i ∈ zeroDivisorSet θ := fun i ↦
    (unitSet_union_zeroDivisorSet θ).1.ge (Set.mem_univ (a i)) |>.resolve_left (hall i)
  have hsq_in : ∀ x : RingTheta θ, x ∈ zeroDivisorSet θ → x ^ 2 ∈ twoTorsionIdeal θ := by
    intro x hx; obtain ⟨y, hy0, hxy⟩ := mem_zeroDivisorSet_iff.mp hx
    obtain ⟨h1, h2⟩ := chainRing_zd_sq_even θ hθ (x.re, x.im) (mem_zmod4Pairs _)
      (y.re, y.im) (mem_zmod4Pairs _)
      (fun h ↦ hy0 (QuadraticAlgebra.ext (congrArg Prod.fst h) (congrArg Prod.snd h)))
      (Prod.ext (congrArg QuadraticAlgebra.re hxy) (congrArg QuadraticAlgebra.im hxy))
    rw [mem_twoTorsionIdeal_iff, show (x ^ 2).re = (mulTable θ (x.re, x.im) (x.re, x.im)).1 by
      simp [sq, mulTable_eq], show (x ^ 2).im = (mulTable θ (x.re, x.im) (x.re, x.im)).2 by
      simp [sq, mulTable_eq]]
    exact ⟨h1, h2⟩
  have hu2_mem : u ^ 2 ∈ twoTorsionIdeal θ := by
    rw [eq_neg_of_add_eq_zero_left (doubleCirculant_sum_sq_eq_zero hn u a hsd.isSelfOrthogonal)]
    exact Submodule.neg_mem _ (Submodule.sum_mem _ fun i _ ↦ hsq_in (a i) (hzd i))
  obtain ⟨v, hv⟩ := (mem_unitSet_iff.mp hu).pow 2
  have htop : (1 : RingTheta θ) ∈ twoTorsionIdeal θ := by
    have h1 := (twoTorsionIdeal θ).mul_mem_right (v⁻¹ : (RingTheta θ)ˣ).val hu2_mem
    rwa [← hv, Units.mul_inv] at h1
  have h1re : (1 : ZMod 4) = 0 ∨ (1 : ZMod 4) = 2 := by simpa using htop.1
  revert h1re; decide

/-- Over `θ = (2, 2)` and `n = 2`, `u = 1 ∈ unitSet θ` and `a = ![2 * wElem θ, 1 + wElem θ]`
generate a self-dual pure double-circulant code whose entry `a 0 = 2 * wElem θ` is a nonzero
zero divisor. -/
theorem doubleCirculant_selfDual_zeroDivisor_n_eq_two :
    let θ : ZMod 4 × ZMod 4 := (2, 2)
    let a : Fin 2 → RingTheta θ := ![2 * wElem θ, 1 + wElem θ]
    θ ∈ chainFamilyB ∧ (1 : RingTheta θ) ∈ unitSet θ ∧
      (rowSpanCode (doubleCirculantGenMatrix (1 : RingTheta θ) a)).IsSelfDual ∧
      a 0 ≠ 0 ∧ a 0 ∈ zeroDivisorSet θ := by
  dsimp only
  let θ : ZMod 4 × ZMod 4 := (2, 2); let a : Fin 2 → RingTheta θ := ![2 * wElem θ, 1 + wElem θ]
  let G := doubleCirculantGenMatrix (1 : RingTheta θ) a
  have hrow_orth : ∀ i j : Fin 2, G.row i ⬝ᵥ G.row j = 0 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> apply QuadraticAlgebra.ext <;>
      simp only [G, a, dotProduct, Matrix.row_apply, doubleCirculantGenMatrix,
        Matrix.rowCirculant_apply, Matrix.of_apply, wElem_def] <;> decide
  have horth : (rowSpanCode G).IsSelfOrthogonal :=
    Submodule.isSelfOrthogonal_iff.mpr fun x hx y hy ↦ by
      obtain ⟨cx, rfl⟩ := mem_rowSpanCode_iff.mp hx; obtain ⟨cy, rfl⟩ := mem_rowSpanCode_iff.mp hy
      have hvec : ∀ c : Fin 2 → RingTheta θ, c ᵥ* G = ∑ i : Fin 2, c i • G.row i := fun c ↦ by
        ext k <;> simp [Matrix.vecMul_apply, dotProduct, Finset.sum_apply, Matrix.row_apply]
      rw [hvec cx, hvec cy, sum_dotProduct]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [dotProduct_sum]; exact Finset.sum_eq_zero fun j _ ↦ by
        rw [smul_dotProduct, dotProduct_smul, hrow_orth i j, smul_zero, smul_zero]
  have hcard : Nat.card (rowSpanCode G) = 4 ^ Fintype.card (Fin (2 * 2)) := by
    have hinjG : Function.Injective (fun v : Fin 2 → RingTheta θ ↦ v ᵥ* G) := fun v₁ v₂ h ↦
      funext fun i ↦ by
        simpa [G, Matrix.vecMul_apply, dotProduct, doubleCirculantGenMatrix_apply_left] using
          congrFun h ⟨i.1, by omega⟩
    let e : (Fin 2 → RingTheta θ) ≃ rowSpanCode G :=
      Equiv.ofBijective (fun v ↦ ⟨v ᵥ* G, ⟨v, rfl⟩⟩)
        ⟨fun _ _ h ↦ hinjG (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦
          let ⟨v, hv⟩ := mem_rowSpanCode_iff.mp hy; ⟨v, Subtype.ext hv⟩⟩
    rw [← Nat.card_congr e, Nat.card_fun, natCard_ringTheta,
      Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fin]; norm_num
  refine ⟨by decide, mem_unitSet_iff.mpr isUnit_one,
    (isSelfDual_iff_isSelfOrthogonal_and_natCard _).mpr ⟨horth, hcard⟩, ?_,
    mem_zeroDivisorSet_iff.mpr ⟨2, ?_, ?_⟩⟩
  · intro h0
    have him : (2 : ZMod 4) = 0 := by simpa [a, wElem_def] using congrArg QuadraticAlgebra.im h0
    revert him; decide
  · intro h
    have hre : (2 : ZMod 4) = 0 := by simpa using congrArg QuadraticAlgebra.re h
    revert hre; decide
  · apply QuadraticAlgebra.ext <;> simp only [wElem_def] <;> decide

/-- Obstruction to reverse closure: for any `θ : ZMod 4 × ZMod 4`, any `n ≥ 1`, and any unit
`u ∈ unitSet θ`, if `G_θ = (u I_n | B_n)` generates a self-orthogonal (in particular, self-dual)
code, then `gauVec θ '' (rowSpanCode G_θ)` is **not** reversible. -/
theorem not_isReversibleDnaCode_doubleCirculant (θ : ZMod 4 × ZMod 4) {n : ℕ} (hn : 0 < n)
    (u : RingTheta θ) (hu : u ∈ unitSet θ) (a : Fin n → RingTheta θ)
    (horth : (rowSpanCode (doubleCirculantGenMatrix u a)).IsSelfOrthogonal) :
    ¬ IsReversibleDnaCode
      (gauVec θ ''
        (rowSpanCode (doubleCirculantGenMatrix u a) : Set (Fin (2 * n) → RingTheta θ))) := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  intro hrev
  let G := doubleCirculantGenMatrix u a; let r₀ : Fin n := 0
  have hrow0 := (isReversibleDnaCode_rowSpanCode_iff G).mp hrev r₀
  simp only [revWord_gauVec, gauVecInv_gauVec, mem_rowSpanCode_iff] at hrow0
  obtain ⟨w, hw⟩ := hrow0
  have hleft : ∀ i : Fin n, u * w i = (3 : RingTheta θ) * a (Fin.rev i) := fun i ↦ by
    have hi := congrFun hw ⟨i.1, by omega⟩
    have hrev_idx : Fin.rev (⟨i.1, by omega⟩ : Fin (2 * n)) = ⟨n + (Fin.rev i).1, by omega⟩ :=
      Fin.ext (by simp only [Fin.val_rev]; omega)
    simp only [G, Matrix.vecMul_apply, dotProduct, Matrix.col_apply,
      doubleCirculantGenMatrix_apply_left, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Pi.smul_apply, smul_eq_mul, revWord_apply,
      Matrix.row_apply, hrev_idx, doubleCirculantGenMatrix_apply_right,
      r₀, Matrix.rowCirculant_row_zero a (Fin.rev i)] at hi
    rw [mul_comm, hi]
  let jLast : Fin n := ⟨n - 1, by omega⟩
  have hright := congrFun hw ⟨n + jLast.1, by omega⟩
  have hrev_last : Fin.rev (⟨n + jLast.1, by omega⟩ : Fin (2 * n)) = ⟨0, by omega⟩ :=
    Fin.ext (by simp only [Fin.val_rev, jLast]; omega)
  simp only [G, r₀, Matrix.vecMul_apply, dotProduct, Matrix.col_apply,
    doubleCirculantGenMatrix_apply_right, rowCirculant_last_col a _ jLast rfl,
    Pi.smul_apply, smul_eq_mul, revWord_apply, Matrix.row_apply, hrev_last,
    doubleCirculantGenMatrix_apply_left u a 0 ⟨0, hn⟩] at hright
  simp only [show (0 : Fin n) = ⟨0, hn⟩ from Fin.ext rfl, ↓reduceIte] at hright
  have hu_mul := congrArg (u * ·) hright; rw [Finset.mul_sum] at hu_mul
  have hterm : ∀ i : Fin n, u * (w i * a (Fin.rev i)) = (3 : RingTheta θ) * (a (Fin.rev i)) ^ 2 :=
    fun i ↦ by calc u * (w i * a (Fin.rev i)) = (u * w i) * a (Fin.rev i) := by ring
      _ = (3 : RingTheta θ) * (a (Fin.rev i)) ^ 2 := by rw [hleft i]; ring
  have hsum_rev : ∑ i : Fin n, (a (Fin.rev i)) ^ 2 = ∑ i : Fin n, (a i) ^ 2 :=
    Fintype.sum_equiv ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
      (fun i ↦ (a (Fin.rev i)) ^ 2) (fun i ↦ (a i) ^ 2) (fun _ ↦ rfl)
  simp_rw [hterm, ← Finset.mul_sum, hsum_rev,
    eq_neg_of_add_eq_zero_right (doubleCirculant_sum_sq_eq_zero hn u a horth)] at hu_mul
  have h2u2 : (2 : RingTheta θ) * u ^ 2 = 0 := by
    have hlin : (2 : RingTheta θ) * u ^ 2 = (2 : RingTheta θ) * (4 : RingTheta θ) * u ^ 2 +
        ((3 : RingTheta θ) * -(u ^ 2) - u * ((3 : RingTheta θ) * u)) := by ring
    rw [hlin, ringTheta_four_eq_zero, mul_zero, zero_mul, zero_add, hu_mul, sub_self]
  obtain ⟨v, hv⟩ := (mem_unitSet_iff.mp hu).pow 2
  have h2_eq_zero : (2 : RingTheta θ) = 0 := by
    calc (2 : RingTheta θ) = ((2 : RingTheta θ) * v.val) * (v⁻¹ : (RingTheta θ)ˣ).val := by
          rw [mul_assoc, Units.mul_inv, mul_one]
      _ = 0 := by rw [hv, h2u2, zero_mul]
  have hre : (2 : ZMod 4) = 0 := by simpa using congrArg QuadraticAlgebra.re h2_eq_zero
  revert hre; decide

/-- Obstruction to reverse-complement closure: under the same hypotheses as
`not_isReversibleDnaCode_doubleCirculant`, `gauVec θ '' (rowSpanCode G_θ)` is also **not**
reverse-complement. -/
theorem not_isReversibleComplementDnaCode_doubleCirculant (θ : ZMod 4 × ZMod 4) {n : ℕ}
    (hn : 0 < n) (u : RingTheta θ) (hu : u ∈ unitSet θ) (a : Fin n → RingTheta θ)
    (horth : (rowSpanCode (doubleCirculantGenMatrix u a)).IsSelfOrthogonal) :
    ¬ IsReversibleComplementDnaCode
      (gauVec θ ''
        (rowSpanCode (doubleCirculantGenMatrix u a) : Set (Fin (2 * n) → RingTheta θ))) := by
  intro hrc; let C := rowSpanCode (doubleCirculantGenMatrix u a)
  refine not_isReversibleDnaCode_doubleCirculant θ hn u hu a horth ?_
  rintro y ⟨x, hx, rfl⟩
  obtain ⟨z, hzC, hz⟩ := hrc (gauVec θ x) ⟨x, hx, rfl⟩
  obtain ⟨w, hwC, hw⟩ := hrc (gauVec θ 0) ⟨0, C.zero_mem, rfl⟩
  have hcomp : constVec (2 + 2 * wElem θ) ∈ C :=
    (gauVec_injective θ (2 * n) (by
      rw [hw, rcWord_gauVec]
      exact congrArg (gauVec θ) (funext fun i ↦ by simp [constVec_apply])) :
      w = constVec (2 + 2 * wElem θ)) ▸ hwC
  have hz_eq : z = (3 : RingTheta θ) • revWord x + constVec (2 + 2 * wElem θ) :=
    gauVec_injective θ (2 * n) (hz.trans (rcWord_gauVec θ x))
  have hmem_rev : (3 : RingTheta θ) • revWord x ∈ C := by
    have hsub := C.sub_mem (hz_eq ▸ hzC) hcomp; rwa [add_sub_cancel_right] at hsub
  exact ⟨(3 : RingTheta θ) • revWord x, hmem_rev, (revWord_gauVec θ x).symm⟩

end Papers.arxiv_2110_09089
