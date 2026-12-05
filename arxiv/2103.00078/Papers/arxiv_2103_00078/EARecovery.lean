module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anne Canteaut, Alain Couvreur, Léo Perrin,
   "Recovering or Testing Extended-Affine Equivalence", arXiv:2103.00078,
   https://arxiv.org/abs/2103.00078. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_00078.Jacobian

import PaperLib.LinearAlgebra.Matrix.BlockCompletion.RankNormal
import Mathlib.FieldTheory.Finite.Basic

/-!
# Quadratic EA-Equivalence Recovery, Rank Tables, and Gold APN Functions

Formalizes Section 3.3 (`sec:jacobian-solving`, lines 1159–2069) of `arXiv:2103.00078`
(`ArXiv_final_2.tex`): linear inner/outer reduction for
quadratic EA-equivalence, recovery of $(C_0, a)$ from $(A_0, B_0)$, rank tables and rank
distributions with the DDT relation and APN characterization, guess linear systems and rank upper
bounds, the EA-recovery algorithm (`eaRecoverFromGuess`, `eaRecover`) with soundness, refutation,
and completeness, and the Gold quadratic APN family.

## Main declarations

* `Papers.arxiv_2103_00078.isExtendedAffineEquiv_iff_linear_inner_outer_of_vecBoolDeg_le_two`,
  `Papers.arxiv_2103_00078.linJacobian_eq_of_linear_inner_outer`,
  `Papers.arxiv_2103_00078.deduceTranslation`, `Papers.arxiv_2103_00078.deduceLinearMat`,
  `Papers.arxiv_2103_00078.deduceTranslation_eq_of_eq`,
  `Papers.arxiv_2103_00078.deduceLinearMat_eq_of_eq`,
  `Papers.arxiv_2103_00078.deduceLinearMat_mulVec_of_eq`,
  `Papers.arxiv_2103_00078.deduceLinearMat_mulVec_of_vecBoolDeg_le_one`,
  `Papers.arxiv_2103_00078.isExtendedAffineEquiv_of_deduce`,
  `Papers.arxiv_2103_00078.isExtendedAffineEquiv_of_vecBoolDeg_add_le_one`
* `Papers.arxiv_2103_00078.rankTable`, `Papers.arxiv_2103_00078.rankDist`,
  `Papers.arxiv_2103_00078.sum_rankDist`, `Papers.arxiv_2103_00078.linJacobian_rank_ea_eq`,
  `Papers.arxiv_2103_00078.linJacobian_rank_ea_equiv_eq`,
  `Papers.arxiv_2103_00078.IsExtendedAffineEquiv.rankDist_eq`,
  `Papers.arxiv_2103_00078.rankDist_mul_two_pow_eq_fullDdtMult`,
  `Papers.arxiv_2103_00078.rankDist_eq_fullDdtMult_div_rat`,
  `Papers.arxiv_2103_00078.rankDist_eq_fullDdtMult_div_real`,
  `Papers.arxiv_2103_00078.rank_linJacobian_lt_of_vecBoolDeg_le_two`,
  `Papers.arxiv_2103_00078.rankDist_self_eq_zero`,
  `Papers.arxiv_2103_00078.isAlmostPerfectNonlinear_iff_forall_ne_zero_rank_linJacobian_eq`,
  `Papers.arxiv_2103_00078.isAlmostPerfectNonlinear_iff_rankDist_sub_one_eq`
* `Papers.arxiv_2103_00078.jacobianIntertwiningMap`,
  `Papers.arxiv_2103_00078.eaGuessLinearMap`, `Papers.arxiv_2103_00078.eaGuessSolutionSet`,
  `Papers.arxiv_2103_00078.eaMultiGuessLinearMap`,
  `Papers.arxiv_2103_00078.eaMultiGuessSolutionSet`,
  `Papers.arxiv_2103_00078.mem_eaGuessSolutionSet_of_ea`,
  `Papers.arxiv_2103_00078.mem_eaMultiGuessSolutionSet_of_ea`,
  `Papers.arxiv_2103_00078.finrank_matrix_prod_matrix`,
  `Papers.arxiv_2103_00078.finrank_matrix_rect`,
  `Papers.arxiv_2103_00078.finrank_matrix_prod_vec`,
  `Papers.arxiv_2103_00078.finrank_range_jacobianIntertwiningMap_le`,
  `Papers.arxiv_2103_00078.finrank_range_eaGuessLinearMap_le`,
  `Papers.arxiv_2103_00078.finrank_range_eaGuessAugmentedMap_le`,
  `Papers.arxiv_2103_00078.finrank_range_eaMultiGuessLinearMap_le`,
  `Papers.arxiv_2103_00078.mem_eaGuessSolutionSet_of_linearComb`
* `Papers.arxiv_2103_00078.eaRecoverFromGuess`, `Papers.arxiv_2103_00078.eaRecover`,
  `Papers.arxiv_2103_00078.eaRecoverFromGuess_sound`, `Papers.arxiv_2103_00078.eaRecover_sound`,
  `Papers.arxiv_2103_00078.not_isExtendedAffineEquiv_of_rankDist_ne`,
  `Papers.arxiv_2103_00078.eaRecover_complete`,
  `Papers.arxiv_2103_00078.eaRecover_complete_full_threshold`,
  `Papers.arxiv_2103_00078.card_matching_rank_guesses`
* `Papers.arxiv_2103_00078.goldVecFun`,
  `Papers.arxiv_2103_00078.vecBoolDeg_goldVecFun_le_two`,
  `Papers.arxiv_2103_00078.isAlmostPerfectNonlinear_goldVecFun`,
  `Papers.arxiv_2103_00078.rank_linJacobian_goldVecFun_eq`

## Source correspondence

* Section 3.3 (``, lines 1159–2069) of
  `ArXiv_final_2.tex`: lines 1183–1213 (linear reduction),
  ``, ``, ``,
  ``, Section 3.3.2 (``,
  ``, ``, ``), Section 3.3.3
  (``, ``,
  ``, ``), Section 3.3.4
  (``), Section 3.3.5 (``, ``,
  lines 1971–1977, ``, ``). Line 1401 in
  `` writes $(a, b) \in (\mathbb{F}_2^n)^2$ in prose for
  $\mathbb{F}_2^n \times \mathbb{F}_2^m$ and uses `Papers.arxiv_2103_00078.fullDdtMult`
  (including $a = 0$).

## Formalization notes

In Section 3.3, line 1401 in `` writes $(a, b) \in (\mathbb{F}_2^n)^2$ in prose
for $\mathbb{F}_2^n \times \mathbb{F}_2^m$ (handled via
`Papers.arxiv_2103_00078.fullDdtMult`); see `Papers.arxiv_2103_00078.linJacobian_ea_eq` for
Section 3.2.
-/

@[expose] public section

namespace Papers.arxiv_2103_00078

open Finset Matrix BooleanFunction
open scoped BigOperators

section LinearInnerOuterAndFinishing

private lemma add_self_zmod2 {α : Type*} [AddCommGroup α] [Module (ZMod 2) α] (x : α) :
    x + x = 0 := by
  have h : ((1 : ZMod 2) + 1) • x = 0 := by
    rw [show (1 : ZMod 2) + 1 = 0 by decide, zero_smul]
  simpa [add_smul] using h

private lemma neg_eq_self_zmod2 {α : Type*} [AddCommGroup α] [Module (ZMod 2) α] (x : α) :
    -x = x :=
  neg_eq_of_add_eq_zero_left (add_self_zmod2 x)

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- For a quadratic function $F : \mathbb{F}_2^n \to \mathbb{F}_2^m$, EA-equivalence holds if
and only if $G(x) = A_0 F(B_0 x) + C_0 x + a$ for invertible $A_0, B_0$, $C_0$, and $a$. -/
theorem isExtendedAffineEquiv_iff_linear_inner_outer_of_vecBoolDeg_le_two {n m : ℕ}
    {F G : (Fin n → ZMod 2) → (Fin m → ZMod 2)} (hF : vecBoolDeg F ≤ 2) :
    IsExtendedAffineEquiv F G ↔
      ∃ (A₀ : Matrix (Fin m) (Fin m) (ZMod 2)) (B₀ : Matrix (Fin n) (Fin n) (ZMod 2))
        (C₀ : Matrix (Fin m) (Fin n) (ZMod 2)) (a : Fin m → ZMod 2),
        IsUnit A₀.det ∧ IsUnit B₀.det ∧
          ∀ x, G x = A₀.mulVec (F (B₀.mulVec x)) + C₀.mulVec x + a := by
  rw [isExtendedAffineEquiv_iff_matrices]
  constructor
  · rintro ⟨A₀, B₀, C₀, a₀, c₀, b, hA, hB, hG⟩
    refine ⟨A₀, B₀, C₀ + A₀ * (linJacobian F b * B₀),
      a₀ + c₀ + A₀.mulVec (derivVec F b 0), hA, hB, fun x ↦ ?_⟩
    have hshift : F (B₀.mulVec x + b) =
        F (B₀.mulVec x) + ((linJacobian F b).mulVec (B₀.mulVec x) + derivVec F b 0) := by
      rw [linJacobian_mulVec_of_vecBoolDeg_le_two hF b (B₀.mulVec x), polarizedDeriv_comm,
        polarizedDeriv_eq_derivVec_add, derivVec_apply]
      abel_nf; simp [two_smul, add_self_zmod2]
    calc G x = A₀.mulVec (F (B₀.mulVec x + b)) + a₀ + C₀.mulVec x + c₀ := hG x
      _ = A₀.mulVec (F (B₀.mulVec x)) +
            A₀.mulVec ((linJacobian F b).mulVec (B₀.mulVec x) + derivVec F b 0) +
            a₀ + C₀.mulVec x + c₀ := by rw [hshift, Matrix.mulVec_add]
      _ = A₀.mulVec (F (B₀.mulVec x)) + (C₀ + A₀ * (linJacobian F b * B₀)).mulVec x +
            (a₀ + c₀ + A₀.mulVec (derivVec F b 0)) := by
          rw [Matrix.mulVec_add, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
          abel
  · rintro ⟨A₀, B₀, C₀, a, hA, hB, hG⟩
    exact ⟨A₀, B₀, C₀, a, 0, 0, hA, hB, fun x ↦ by rw [hG x, add_zero, add_zero]; abel⟩

/-- Quadratic EA chain rule in linear inner/outer matrix form:
$J_{\mathrm{lin}} G(x) = A_0 J_{\mathrm{lin}} F(B_0 x) B_0$. -/
theorem linJacobian_eq_of_linear_inner_outer {n m : ℕ}
    {F G : (Fin n → ZMod 2) → (Fin m → ZMod 2)} (hF : vecBoolDeg F ≤ 2)
    {A₀ : Matrix (Fin m) (Fin m) (ZMod 2)} {B₀ : Matrix (Fin n) (Fin n) (ZMod 2)}
    {C₀ : Matrix (Fin m) (Fin n) (ZMod 2)} {a : Fin m → ZMod 2}
    (hA : IsUnit A₀.det) (hB : IsUnit B₀.det)
    (hG : ∀ x, G x = A₀.mulVec (F (B₀.mulVec x)) + C₀.mulVec x + a) (x : Fin n → ZMod 2) :
    linJacobian G x = A₀ * linJacobian F (B₀.mulVec x) * B₀ := by
  let A := affineEquivOfMatrix A₀ hA a
  let B := affineEquivOfMatrix B₀ hB 0
  let C := affineMapOfMatrix C₀ 0
  have hcomp : G = fun y ↦ A (F (B y)) + C y := by
    ext y i
    simp only [A, B, C, affineEquivOfMatrix_apply, affineMapOfMatrix_apply, add_zero, hG y,
      Pi.add_apply]; abel_nf
  simpa [A, B, affineLinearMat_affineEquivOfMatrix] using linJacobian_ea_eq hF A B C hcomp x

/-- Recovers the translation vector $a = G(0) + A_0 F(0)$ given $A_0 \in \mathbb{F}_2^{m \times
m}$. -/
def deduceTranslation {n m : ℕ} (F G : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (A₀ : Matrix (Fin m) (Fin m) (ZMod 2)) : Fin m → ZMod 2 := G 0 + A₀.mulVec (F 0)

lemma deduceTranslation_def {n m : ℕ} (F G : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (A₀ : Matrix (Fin m) (Fin m) (ZMod 2)) :
    deduceTranslation F G A₀ = G 0 + A₀.mulVec (F 0) := rfl

@[simp, grind =]
lemma deduceTranslation_apply {n m : ℕ} (F G : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (A₀ : Matrix (Fin m) (Fin m) (ZMod 2)) (i : Fin m) :
    deduceTranslation F G A₀ i = G 0 i + A₀.mulVec (F 0) i := rfl

/-- Recovers the linear matrix $C_0 \in \mathbb{F}_2^{m \times n}$ from $(A_0, B_0)$ by
evaluating $G(e_j) + A_0 F(B_0 e_j) + a$ on canonical basis vectors $e_j$. -/
def deduceLinearMat {n m : ℕ} (F G : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (A₀ : Matrix (Fin m) (Fin m) (ZMod 2)) (B₀ : Matrix (Fin n) (Fin n) (ZMod 2)) :
    Matrix (Fin m) (Fin n) (ZMod 2) :=
  Matrix.of fun i j ↦
    (G (Pi.single j 1) + A₀.mulVec (F (B₀.mulVec (Pi.single j 1))) + deduceTranslation F G A₀) i

lemma deduceLinearMat_def {n m : ℕ} (F G : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (A₀ : Matrix (Fin m) (Fin m) (ZMod 2)) (B₀ : Matrix (Fin n) (Fin n) (ZMod 2)) :
    deduceLinearMat F G A₀ B₀ = Matrix.of fun i j ↦ (G (Pi.single j 1) +
      A₀.mulVec (F (B₀.mulVec (Pi.single j 1))) + deduceTranslation F G A₀) i := rfl

@[simp, grind =]
lemma deduceLinearMat_apply {n m : ℕ} (F G : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (A₀ : Matrix (Fin m) (Fin m) (ZMod 2)) (B₀ : Matrix (Fin n) (Fin n) (ZMod 2))
    (i : Fin m) (j : Fin n) : deduceLinearMat F G A₀ B₀ i j = (G (Pi.single j 1) +
      A₀.mulVec (F (B₀.mulVec (Pi.single j 1))) + deduceTranslation F G A₀) i := rfl

/-- Uniqueness of the deduced translation vector $a$ given $(A_0, B_0)$. -/
theorem deduceTranslation_eq_of_eq {n m : ℕ} {F G : (Fin n → ZMod 2) → (Fin m → ZMod 2)}
    {A₀ : Matrix (Fin m) (Fin m) (ZMod 2)} {B₀ : Matrix (Fin n) (Fin n) (ZMod 2)}
    {C₀ : Matrix (Fin m) (Fin n) (ZMod 2)} {a : Fin m → ZMod 2}
    (hG : ∀ x, G x = A₀.mulVec (F (B₀.mulVec x)) + C₀.mulVec x + a) :
    deduceTranslation F G A₀ = a := by
  rw [deduceTranslation_def, hG 0, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero]
  abel_nf; simp [two_smul, add_self_zmod2]

/-- Uniqueness of the deduced matrix $C_0$ given $(A_0, B_0)$. -/
theorem deduceLinearMat_eq_of_eq {n m : ℕ} {F G : (Fin n → ZMod 2) → (Fin m → ZMod 2)}
    {A₀ : Matrix (Fin m) (Fin m) (ZMod 2)} {B₀ : Matrix (Fin n) (Fin n) (ZMod 2)}
    {C₀ : Matrix (Fin m) (Fin n) (ZMod 2)} {a : Fin m → ZMod 2}
    (hG : ∀ x, G x = A₀.mulVec (F (B₀.mulVec x)) + C₀.mulVec x + a) :
    deduceLinearMat F G A₀ B₀ = C₀ := by
  have ha := deduceTranslation_eq_of_eq hG
  ext i j; rw [deduceLinearMat_apply, ha, hG (Pi.single j 1)]
  simp only [Pi.add_apply, Matrix.mulVec_single]; abel_nf; simp [two_smul, add_self_zmod2]

/-- Pointwise uniqueness: whenever $G(x) = A_0 F(B_0 x) + C_0 x + a$,
`(deduceLinearMat F G A₀ B₀).mulVec x = C₀.mulVec x`. -/
theorem deduceLinearMat_mulVec_of_eq {n m : ℕ} {F G : (Fin n → ZMod 2) → (Fin m → ZMod 2)}
    {A₀ : Matrix (Fin m) (Fin m) (ZMod 2)} {B₀ : Matrix (Fin n) (Fin n) (ZMod 2)}
    {C₀ : Matrix (Fin m) (Fin n) (ZMod 2)} {a : Fin m → ZMod 2}
    (hG : ∀ x, G x = A₀.mulVec (F (B₀.mulVec x)) + C₀.mulVec x + a) (x : Fin n → ZMod 2) :
    (deduceLinearMat F G A₀ B₀).mulVec x = C₀.mulVec x := by
  rw [deduceLinearMat_eq_of_eq hG]

/-- When $x \mapsto G(x) + A_0 F(B_0 x)$ has degree at most $1$, it equals
`(deduceLinearMat F G A₀ B₀).mulVec x + deduceTranslation F G A₀`. -/
theorem deduceLinearMat_mulVec_of_vecBoolDeg_le_one {n m : ℕ}
    {F G : (Fin n → ZMod 2) → (Fin m → ZMod 2)}
    {A₀ : Matrix (Fin m) (Fin m) (ZMod 2)} {B₀ : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hdeg : vecBoolDeg (fun x ↦ G x + A₀.mulVec (F (B₀.mulVec x))) ≤ 1) (x : Fin n → ZMod 2) :
    (deduceLinearMat F G A₀ B₀).mulVec x =
      G x + A₀.mulVec (F (B₀.mulVec x)) + deduceTranslation F G A₀ := by
  obtain ⟨C, hC⟩ := (isAffineMap_iff_vecBoolDeg_le_one _).mpr hdeg
  have hC_eval : ∀ y, C y = G y + A₀.mulVec (F (B₀.mulVec y)) := fun y ↦ congrFun hC y
  have hC0 : C 0 = deduceTranslation F G A₀ := by
    rw [hC_eval 0, Matrix.mulVec_zero, deduceTranslation_def]
  have hmat : affineMapLinearMat C = deduceLinearMat F G A₀ B₀ := by
    ext i j
    have hj := congrFun (affineMap_apply_eq_mulVec C (Pi.single j 1)) i
    have hcol : (affineMapLinearMat C *ᵥ Pi.single j 1) i = affineMapLinearMat C i j := by
      simp [Matrix.mulVec_single]
    rw [hC_eval, hC0, Pi.add_apply, Pi.add_apply, hcol] at hj
    rw [deduceLinearMat_apply, Pi.add_apply, Pi.add_apply, hj]
    abel_nf; simp [two_smul, add_self_zmod2]
  have hx := affineMap_apply_eq_mulVec C x
  rw [hmat, hC_eval, hC0] at hx
  simpa only [add_assoc, add_self_zmod2, add_zero] using
    (congrArg (· + deduceTranslation F G A₀) hx).symm

/-- Sufficiency of exact-match deduction for EA-equivalence. -/
theorem isExtendedAffineEquiv_of_deduce {n m : ℕ} {F G : (Fin n → ZMod 2) → (Fin m → ZMod 2)}
    {A₀ : Matrix (Fin m) (Fin m) (ZMod 2)} {B₀ : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hA : IsUnit A₀.det) (hB : IsUnit B₀.det)
    (hmatch : ∀ x, G x = A₀.mulVec (F (B₀.mulVec x)) +
      (deduceLinearMat F G A₀ B₀).mulVec x + deduceTranslation F G A₀) :
    IsExtendedAffineEquiv F G :=
  (isExtendedAffineEquiv_iff_matrices F G).mpr
    ⟨A₀, B₀, deduceLinearMat F G A₀ B₀, deduceTranslation F G A₀, 0, 0, hA, hB, fun x ↦ by
      rw [hmatch x, add_zero]; ext i; simp only [Pi.add_apply]; abel_nf⟩

/-- Sufficiency of degree-$\le 1$ difference for EA-equivalence. -/
theorem isExtendedAffineEquiv_of_vecBoolDeg_add_le_one {n m : ℕ}
    {F G : (Fin n → ZMod 2) → (Fin m → ZMod 2)}
    {A₀ : Matrix (Fin m) (Fin m) (ZMod 2)} {B₀ : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hA : IsUnit A₀.det) (hB : IsUnit B₀.det)
    (hdeg : vecBoolDeg (fun x ↦ G x + A₀.mulVec (F (B₀.mulVec x))) ≤ 1) :
    IsExtendedAffineEquiv F G := by
  refine isExtendedAffineEquiv_of_deduce hA hB fun x ↦ ?_
  rw [deduceLinearMat_mulVec_of_vecBoolDeg_le_one hdeg x]; abel_nf; simp [two_smul, add_self_zmod2]

end LinearInnerOuterAndFinishing

section RankTableAndDifferentialSpectrum

/-- The rank table entry $\mathcal{R}(F)[j] = \{x \in \mathbb{F}_2^n \mid
\mathrm{rank}(J_{\mathrm{lin}} F(x)) = j\}$ of $F : \mathbb{F}_2^n \to \mathbb{F}_2^m$. -/
noncomputable def rankTable {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) (j : ℕ) :
    Finset (Fin n → ZMod 2) :=
  Finset.univ.filter fun x ↦ (linJacobian F x).rank = j

lemma rankTable_def {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) (j : ℕ) :
    rankTable F j = Finset.univ.filter fun x ↦ (linJacobian F x).rank = j := rfl

@[simp, grind =]
lemma mem_rankTable_iff {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (j : ℕ) (x : Fin n → ZMod 2) : x ∈ rankTable F j ↔ (linJacobian F x).rank = j := by
  simp only [rankTable_def, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The rank distribution $\mathcal{R}_{\mathrm{dist}}(F)[j] = \#\mathcal{R}(F)[j]$. -/
noncomputable def rankDist {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) (j : ℕ) : ℕ :=
  #(rankTable F j)

lemma rankDist_def {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) (j : ℕ) :
    rankDist F j = #(rankTable F j) := rfl

lemma rankDist_eq_zero_of_lt_min {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    {j : ℕ} (hj : min m n < j) : rankDist F j = 0 := by
  rw [rankDist_def, rankTable_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x _
  have hle : (linJacobian F x).rank ≤ min m n :=
    le_min (Matrix.rank_le_height _) (Matrix.rank_le_width _)
  omega

/-- The rank distribution entries over $0 \le j \le \min(m, n)$ sum to $2^n$. -/
theorem sum_rankDist {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) :
    ∑ j ∈ Finset.range (min m n + 1), rankDist F j = 2 ^ n := by
  have hmaps : Set.MapsTo (fun x : Fin n → ZMod 2 ↦ (linJacobian F x).rank)
      (Finset.univ : Finset (Fin n → ZMod 2)) (Finset.range (min m n + 1)) := fun x _ ↦ by
    rw [Finset.coe_range, Set.mem_Iio]
    exact Nat.lt_succ_of_le (le_min (Matrix.rank_le_height _) (Matrix.rank_le_width _))
  have hfib := Finset.card_eq_sum_card_fiberwise hmaps
  rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin] at hfib
  rw [hfib]; exact Finset.sum_congr rfl fun j _ ↦ by rw [rankDist_def, rankTable_def]

/-- Under a quadratic EA-equivalence $G(x) = A_0 F(B_0 x) + C_0 x + a$,
$\mathrm{rank}(J_{\mathrm{lin}} G(x)) = \mathrm{rank}(J_{\mathrm{lin}} F(B_0 x))$. -/
theorem linJacobian_rank_ea_eq {n m : ℕ} {F G : (Fin n → ZMod 2) → (Fin m → ZMod 2)}
    (hF : vecBoolDeg F ≤ 2) {A₀ : Matrix (Fin m) (Fin m) (ZMod 2)}
    {B₀ : Matrix (Fin n) (Fin n) (ZMod 2)} {C₀ : Matrix (Fin m) (Fin n) (ZMod 2)}
    {a : Fin m → ZMod 2} (hA : IsUnit A₀.det) (hB : IsUnit B₀.det)
    (hG : ∀ x, G x = A₀.mulVec (F (B₀.mulVec x)) + C₀.mulVec x + a) (x : Fin n → ZMod 2) :
    (linJacobian G x).rank = (linJacobian F (B₀.mulVec x)).rank := by
  rw [linJacobian_eq_of_linear_inner_outer hF hA hB hG x,
    Matrix.rank_mul_right_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det B₀).mpr hB),
    Matrix.rank_mul_left_of_isUnit ((Matrix.isUnit_iff_isUnit_det A₀).mpr hA)]

/-- Affine-equivalence form of `linJacobian_rank_ea_eq`. -/
theorem linJacobian_rank_ea_equiv_eq {n m : ℕ} {F G : (Fin n → ZMod 2) → (Fin m → ZMod 2)}
    (hF : vecBoolDeg F ≤ 2) (A : (Fin m → ZMod 2) ≃ᵃ[ZMod 2] (Fin m → ZMod 2))
    (B : (Fin n → ZMod 2) ≃ᵃ[ZMod 2] (Fin n → ZMod 2))
    (C : (Fin n → ZMod 2) →ᵃ[ZMod 2] (Fin m → ZMod 2))
    (hG : G = fun x ↦ A (F (B x)) + C x) (x : Fin n → ZMod 2) :
    (linJacobian G x).rank = (linJacobian F ((affineLinearMat B).mulVec x)).rank := by
  rw [linJacobian_ea_eq hF A B C hG x,
    Matrix.rank_mul_right_of_isUnit _
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_det_affineLinearMat B)),
    Matrix.rank_mul_left_of_isUnit
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_det_affineLinearMat A))]

/-- Extended-affine equivalence preserves the rank distribution of quadratic functions. -/
theorem IsExtendedAffineEquiv.rankDist_eq {n m : ℕ} {F G : (Fin n → ZMod 2) → (Fin m → ZMod 2)}
    (hF : vecBoolDeg F ≤ 2) (h : IsExtendedAffineEquiv F G) (j : ℕ) :
    rankDist F j = rankDist G j := by
  obtain ⟨A₀, B₀, C₀, a, hA, hB, hG⟩ :=
    (isExtendedAffineEquiv_iff_linear_inner_outer_of_vecBoolDeg_le_two hF).mp h
  let e : (Fin n → ZMod 2) ≃ (Fin n → ZMod 2) :=
    { toFun := B₀.mulVec, invFun := B₀⁻¹.mulVec,
      left_inv := fun x ↦ by rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B₀ hB, one_mulVec],
      right_inv := fun x ↦ by rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B₀ hB, one_mulVec] }
  have he : ∀ x, e x = B₀.mulVec x := fun _ ↦ rfl
  rw [rankDist_def, rankDist_def]; symm
  refine Finset.card_bij (fun x _ ↦ e x)
    (fun x hx ↦ by
      rw [mem_rankTable_iff] at hx ⊢; rw [he, ← linJacobian_rank_ea_eq hF hA hB hG x, hx])
    (fun _ _ _ _ heq ↦ e.injective heq)
    (fun y hy ↦ ⟨e.symm y, by
      rw [mem_rankTable_iff] at hy ⊢
      rwa [linJacobian_rank_ea_eq hF hA hB hG (e.symm y), ← he, e.apply_symm_apply],
      e.apply_symm_apply y⟩)

private lemma card_filter_add_mem_submodule {k : ℕ}
    (W : Submodule (ZMod 2) (Fin k → ZMod 2)) (c : Fin k → ZMod 2)
    [DecidablePred fun x ↦ x + c ∈ W] :
    #(Finset.univ.filter fun x : Fin k → ZMod 2 ↦ x + c ∈ W) = 2 ^ Module.finrank (ZMod 2) W := by
  classical
  have hcard : Fintype.card W = Fintype.card (Fin (Module.finrank (ZMod 2) W) → ZMod 2) :=
    Fintype.card_congr (Module.finBasis (ZMod 2) W).equivFun.toEquiv
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin] at hcard
  have hbij : #(Finset.univ.filter fun x : Fin k → ZMod 2 ↦ x + c ∈ W) =
      #(Finset.univ.filter fun y : Fin k → ZMod 2 ↦ y ∈ W) :=
    Finset.card_bij (fun x _ ↦ x + c)
      (fun _ hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
      (fun _ _ _ _ hxy ↦ by
        simpa only [add_assoc, add_self_zmod2, add_zero] using congrArg (· + c) hxy)
      (fun y hy ↦ ⟨y + c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa only [add_assoc, add_self_zmod2, add_zero] using (Finset.mem_filter.mp hy).2⟩,
        by rw [add_assoc, add_self_zmod2, add_zero]⟩)
  rw [hbij, ← hcard, Fintype.card_subtype]

private lemma ddtEntry_eq_pow_of_mem_range {n m : ℕ} {F : (Fin n → ZMod 2) → (Fin m → ZMod 2)}
    (hF : vecBoolDeg F ≤ 2) {a : Fin n → ZMod 2} {b : Fin m → ZMod 2}
    (hb : b + derivVec F a 0 ∈ LinearMap.range (linJacobian F a).mulVecLin) :
    ddtEntry F a b = 2 ^ (n - (linJacobian F a).rank) := by
  classical
  let L := (linJacobian F a).mulVecLin
  rcases hb with ⟨x₀, hx₀⟩
  have hL : ∀ x : Fin n → ZMod 2, L x = derivVec F a x + derivVec F a 0 := fun x ↦ by
    change (linJacobian F a).mulVec x = _
    rw [linJacobian_mulVec_of_vecBoolDeg_le_two hF, polarizedDeriv_comm,
      polarizedDeriv_eq_derivVec_add]
  have hiff : ∀ x : Fin n → ZMod 2, derivVec F a x = b ↔ x + x₀ ∈ LinearMap.ker L := fun x ↦ by
    rw [LinearMap.mem_ker, map_add, hL x, hx₀]
    refine ⟨fun h ↦ by rw [h, add_self_zmod2], fun h ↦ ?_⟩
    have hneg := add_eq_zero_iff_eq_neg.mp h; rw [neg_eq_self_zmod2] at hneg
    exact add_right_cancel hneg
  rw [ddtEntry_def, show (Finset.univ.filter fun x : Fin n → ZMod 2 ↦ derivVec F a x = b) =
      Finset.univ.filter fun x : Fin n → ZMod 2 ↦ x + x₀ ∈ LinearMap.ker L by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hiff x,
    card_filter_add_mem_submodule]
  have hrk := L.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrk
  have hrank : Module.finrank (ZMod 2) (LinearMap.range L) = (linJacobian F a).rank := rfl
  rw [show Module.finrank (ZMod 2) (LinearMap.ker L) = n - (linJacobian F a).rank by omega]

private lemma ddtEntry_eq_zero_of_notMem_range {n m : ℕ} {F : (Fin n → ZMod 2) → (Fin m → ZMod 2)}
    (hF : vecBoolDeg F ≤ 2) {a : Fin n → ZMod 2} {b : Fin m → ZMod 2}
    (hb : b + derivVec F a 0 ∉ LinearMap.range (linJacobian F a).mulVecLin) :
    ddtEntry F a b = 0 := by
  rw [ddtEntry_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x _ hfx; apply hb; refine ⟨x, ?_⟩
  change (linJacobian F a).mulVec x = b + derivVec F a 0
  rw [linJacobian_mulVec_of_vecBoolDeg_le_two hF, polarizedDeriv_comm,
    polarizedDeriv_eq_derivVec_add, hfx]

/-- Exact relation between the rank distribution of a quadratic function $F$ and the full DDT
multiplicities (`Papers.arxiv_2103_00078.fullDdtMult`):
$2^r \mathcal{R}_{\mathrm{dist}}(F)[r] = \mathcal{D}_{\mathrm{dist}}(F)[2^{n-r}]$. -/
theorem rankDist_mul_two_pow_eq_fullDdtMult {n m r : ℕ}
    {F : (Fin n → ZMod 2) → (Fin m → ZMod 2)} (hF : vecBoolDeg F ≤ 2) (hr : r ≤ min m n) :
    2 ^ r * rankDist F r = fullDdtMult F (2 ^ (n - r)) := by
  classical
  have hrn : r ≤ n := le_trans hr (min_le_right m n)
  have hpow_ne : 2 ^ (n - r) ≠ 0 := pow_ne_zero _ (by decide)
  have hmem_iff : ∀ a : Fin n → ZMod 2, ∀ b : Fin m → ZMod 2,
      ddtEntry F a b = 2 ^ (n - r) ↔ (linJacobian F a).rank = r ∧
        b + derivVec F a 0 ∈ LinearMap.range (linJacobian F a).mulVecLin := fun a b ↦ by
    by_cases hb : b + derivVec F a 0 ∈ LinearMap.range (linJacobian F a).mulVecLin
    · rw [ddtEntry_eq_pow_of_mem_range hF hb, and_iff_left hb]
      have har : (linJacobian F a).rank ≤ n := Matrix.rank_le_width _
      exact ⟨fun hpow ↦ by have := Nat.pow_right_injective (by decide : 1 < 2) hpow; omega,
        fun hrank ↦ by rw [hrank]⟩
    · rw [ddtEntry_eq_zero_of_notMem_range hF hb]
      exact ⟨fun h ↦ absurd h hpow_ne.symm, fun h ↦ absurd h.2 hb⟩
  let S := (rankTable F r).sigma fun a ↦
    Finset.univ.filter fun b : Fin m → ZMod 2 ↦
      b + derivVec F a 0 ∈ LinearMap.range (linJacobian F a).mulVecLin
  have hbij : #S = #((Finset.univ ×ˢ Finset.univ :
      Finset ((Fin n → ZMod 2) × (Fin m → ZMod 2))).filter
        fun p ↦ ddtEntry F p.1 p.2 = 2 ^ (n - r)) :=
    Finset.card_bij (fun p _ ↦ (p.1, p.2))
      (fun p hp ↦ by
        rw [Finset.mem_sigma, mem_rankTable_iff, Finset.mem_filter] at hp
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
            (hmem_iff p.1 p.2).mpr ⟨hp.1, hp.2.2⟩⟩)
      (fun _ _ _ _ heq ↦ Sigma.ext (congrArg Prod.fst heq) (heq_of_eq (congrArg Prod.snd heq)))
      (fun q hq ↦ by
        rcases (hmem_iff q.1 q.2).mp (Finset.mem_filter.mp hq).2 with ⟨h1, h2⟩
        exact ⟨⟨q.1, q.2⟩, Finset.mem_sigma.mpr
          ⟨(mem_rankTable_iff _ _ _).mpr h1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩, rfl⟩)
  rw [fullDdtMult_def, ← hbij, Finset.card_sigma]
  have hsum : ∑ a ∈ rankTable F r,
      #(Finset.univ.filter fun b : Fin m → ZMod 2 ↦
          b + derivVec F a 0 ∈ LinearMap.range (linJacobian F a).mulVecLin) =
      ∑ _a ∈ rankTable F r, 2 ^ r := Finset.sum_congr rfl fun a ha ↦ by
    rw [card_filter_add_mem_submodule]
    change 2 ^ (linJacobian F a).rank = 2 ^ r; rw [(mem_rankTable_iff F r a).mp ha]
  rw [hsum, Finset.sum_const, smul_eq_mul, mul_comm, rankDist_def]

/-- Rational division form of `rankDist_mul_two_pow_eq_fullDdtMult`. -/
theorem rankDist_eq_fullDdtMult_div_rat {n m r : ℕ}
    {F : (Fin n → ZMod 2) → (Fin m → ZMod 2)} (hF : vecBoolDeg F ≤ 2) (hr : r ≤ min m n) :
    (rankDist F r : ℚ) = (fullDdtMult F (2 ^ (n - r)) : ℚ) / (2 : ℚ) ^ r := by
  have h := congrArg (Nat.cast : ℕ → ℚ) (rankDist_mul_two_pow_eq_fullDdtMult hF hr)
  push_cast at h; rw [← h, mul_div_cancel_left₀ _ (pow_ne_zero r (by norm_num))]

/-- Real division form of `rankDist_mul_two_pow_eq_fullDdtMult`. -/
theorem rankDist_eq_fullDdtMult_div_real {n m r : ℕ}
    {F : (Fin n → ZMod 2) → (Fin m → ZMod 2)} (hF : vecBoolDeg F ≤ 2) (hr : r ≤ min m n) :
    (rankDist F r : ℝ) = (fullDdtMult F (2 ^ (n - r)) : ℝ) / (2 : ℝ) ^ r := by
  have h := congrArg (Nat.cast : ℕ → ℝ) (rankDist_mul_two_pow_eq_fullDdtMult hF hr)
  push_cast at h; rw [← h, mul_div_cancel_left₀ _ (pow_ne_zero r (by norm_num))]

/-- For every quadratic function $F : \mathbb{F}_2^n \to \mathbb{F}_2^m$ with $1 \le n$,
$\mathrm{rank}(J_{\mathrm{lin}} F(x)) < n$ for all $x \in \mathbb{F}_2^n$. -/
theorem rank_linJacobian_lt_of_vecBoolDeg_le_two {n m : ℕ} (hn : 1 ≤ n)
    {F : (Fin n → ZMod 2) → (Fin m → ZMod 2)} (hF : vecBoolDeg F ≤ 2)
    (x : Fin n → ZMod 2) : (linJacobian F x).rank < n := by
  classical
  by_cases hx : x = 0
  · subst hx; rw [linJacobian_zero, Matrix.rank_zero]; exact hn
  · let L := (linJacobian F x).mulVecLin
    have hsub : ({0, x} : Finset (Fin n → ZMod 2)) ⊆
        Finset.univ.filter fun y : Fin n → ZMod 2 ↦ y + 0 ∈ LinearMap.ker L := fun y hy ↦ by
      rw [Finset.mem_filter, add_zero]; refine ⟨Finset.mem_univ y, ?_⟩
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact Submodule.zero_mem _
      · rw [Finset.mem_singleton.mp hy']; exact linJacobian_mulVec_self_of_vecBoolDeg_le_two hF x
    have hcard2 : 2 ≤ 2 ^ Module.finrank (ZMod 2) (LinearMap.ker L) := by
      rw [← card_filter_add_mem_submodule]
      exact (Finset.card_pair (Ne.symm hx)) ▸ Finset.card_le_card hsub
    have hker_pos : 1 ≤ Module.finrank (ZMod 2) (LinearMap.ker L) := by
      by_contra h0
      rw [show Module.finrank (ZMod 2) (LinearMap.ker L) = 0 by omega, pow_zero] at hcard2; omega
    have hrk := L.finrank_range_add_finrank_ker
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrk
    change (linJacobian F x).rank + Module.finrank (ZMod 2) (LinearMap.ker L) = n at hrk; omega

/-- For any quadratic function $F : \mathbb{F}_2^n \to \mathbb{F}_2^m$ with $1 \le n$,
$\mathcal{R}_{\mathrm{dist}}(F)[n] = 0$. -/
theorem rankDist_self_eq_zero {n m : ℕ} (hn : 1 ≤ n)
    {F : (Fin n → ZMod 2) → (Fin m → ZMod 2)} (hF : vecBoolDeg F ≤ 2) : rankDist F n = 0 := by
  rw [rankDist_def, rankTable_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun x _ ↦ (rank_linJacobian_lt_of_vecBoolDeg_le_two hn hF x).ne

/-- Rank characterization of quadratic APN functions: for $1 \le n$ and $\deg(F) \le 2$, $F$ is
APN if and only if $\mathrm{rank}(J_{\mathrm{lin}} F(x)) = n - 1$ for every nonzero $x$. -/
theorem isAlmostPerfectNonlinear_iff_forall_ne_zero_rank_linJacobian_eq {n m : ℕ} (hn : 1 ≤ n)
    {F : (Fin n → ZMod 2) → (Fin m → ZMod 2)} (hF : vecBoolDeg F ≤ 2) :
    IsAlmostPerfectNonlinear F ↔ ∀ x ≠ 0, (linJacobian F x).rank = n - 1 := by
  classical
  rw [isAlmostPerfectNonlinear_iff_polarizedDeriv_eq_zero_of_vecBoolDeg_le_two hn hF]
  refine forall₂_congr fun a ha ↦ ?_
  let L := (linJacobian F a).mulVecLin
  have hL : ∀ x : Fin n → ZMod 2, polarizedDeriv F x a = 0 ↔ x + 0 ∈ LinearMap.ker L := fun x ↦ by
    rw [add_zero, LinearMap.mem_ker]; change _ ↔ (linJacobian F a).mulVec x = 0
    rw [linJacobian_mulVec_of_vecBoolDeg_le_two hF a x, polarizedDeriv_comm]
  have hsub : ({0, a} : Finset (Fin n → ZMod 2)) ⊆
      Finset.univ.filter (fun x : Fin n → ZMod 2 ↦ x + 0 ∈ LinearMap.ker L) := fun x hx ↦ by
    rw [Finset.mem_filter, add_zero]; refine ⟨Finset.mem_univ x, ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact Submodule.zero_mem _
    · rw [Finset.mem_singleton.mp hx']; exact linJacobian_mulVec_self_of_vecBoolDeg_le_two hF a
  have hset : (∀ x : Fin n → ZMod 2, polarizedDeriv F x a = 0 → x = 0 ∨ x = a) ↔
      Finset.univ.filter (fun x : Fin n → ZMod 2 ↦ x + 0 ∈ LinearMap.ker L) = {0, a} := by
    refine ⟨fun h ↦ Finset.Subset.antisymm (fun x hx ↦ ?_) hsub, fun h x hx ↦ ?_⟩
    · simpa using h x ((hL x).mpr (Finset.mem_filter.mp hx).2)
    · have hmem : x ∈ Finset.univ.filter (fun y : Fin n → ZMod 2 ↦ y + 0 ∈ LinearMap.ker L) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ x, (hL x).mp hx⟩
      rwa [h, Finset.mem_insert, Finset.mem_singleton] at hmem
  have hpair : #({0, a} : Finset (Fin n → ZMod 2)) = 2 := Finset.card_pair ha.symm
  have hcard_eq : (Finset.univ.filter (fun x : Fin n → ZMod 2 ↦ x + 0 ∈ LinearMap.ker L) =
      {0, a}) ↔ 2 ^ Module.finrank (ZMod 2) (LinearMap.ker L) = 2 := by
    refine ⟨fun h ↦ by rw [← card_filter_add_mem_submodule, h, hpair], fun hcard ↦ ?_⟩
    rw [← card_filter_add_mem_submodule] at hcard
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hpair])).symm
  have hrk := L.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrk
  have hpow : 2 ^ Module.finrank (ZMod 2) (LinearMap.ker L) = 2 ↔
      Module.finrank (ZMod 2) (LinearMap.ker L) = 1 :=
    ⟨fun h ↦ Nat.pow_right_injective (by decide : 1 < 2) (h.trans (pow_one 2).symm),
      fun h ↦ by rw [h, pow_one]⟩
  have hrank : Module.finrank (ZMod 2) (LinearMap.ker L) = 1 ↔ (linJacobian F a).rank = n - 1 := by
    change (linJacobian F a).rank + Module.finrank (ZMod 2) (LinearMap.ker L) = n at hrk; omega
  exact hset.trans (hcard_eq.trans (hpow.trans hrank))

/-- Rank-distribution characterization of quadratic APN functions for $n \ge 2$:
$F$ is APN if and only if $\mathcal{R}_{\mathrm{dist}}(F)[n - 1] = 2^n - 1$. -/
theorem isAlmostPerfectNonlinear_iff_rankDist_sub_one_eq {n m : ℕ} (hn : 2 ≤ n)
    {F : (Fin n → ZMod 2) → (Fin m → ZMod 2)} (hF : vecBoolDeg F ≤ 2) :
    IsAlmostPerfectNonlinear F ↔ rankDist F (n - 1) = 2 ^ n - 1 := by
  rw [isAlmostPerfectNonlinear_iff_forall_ne_zero_rank_linJacobian_eq (by omega) hF]
  have hsub : rankTable F (n - 1) ⊆ Finset.univ.erase (0 : Fin n → ZMod 2) := fun x hx ↦
    Finset.mem_erase.mpr ⟨fun h0 ↦ by
      subst h0; rw [mem_rankTable_iff, linJacobian_zero, Matrix.rank_zero] at hx; omega,
      Finset.mem_univ x⟩
  have herase_card : #(Finset.univ.erase (0 : Fin n → ZMod 2)) = 2 ^ n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
      ZMod.card, Fintype.card_fin]
  rw [rankDist_def]
  constructor
  · intro h
    have heq : rankTable F (n - 1) = Finset.univ.erase (0 : Fin n → ZMod 2) := by
      ext x; simp only [Finset.mem_erase, mem_rankTable_iff, Finset.mem_univ, and_true]
      exact ⟨fun hx h0 ↦ by subst h0; rw [linJacobian_zero, Matrix.rank_zero] at hx; omega,
        fun hx ↦ h x hx⟩
    rw [heq, herase_card]
  · intro hcard x hx
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard, herase_card])
    exact (mem_rankTable_iff F (n - 1) x).mp (heq ▸ Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩)

end RankTableAndDifferentialSpectrum

section GuessLinearSystemsAndRankBounds

/-- Linear intertwining map $(X, Y) \mapsto X J_G - J_F Y$ on
$M_m(\mathbb{F}_2) \times M_n(\mathbb{F}_2)$. -/
def jacobianIntertwiningMap {n m : ℕ} (J_G J_F : Matrix (Fin m) (Fin n) (ZMod 2)) :
    (Matrix (Fin m) (Fin m) (ZMod 2) × Matrix (Fin n) (Fin n) (ZMod 2)) →ₗ[ZMod 2]
      Matrix (Fin m) (Fin n) (ZMod 2) where
  toFun P := P.1 * J_G - J_F * P.2
  map_add' P Q := by dsimp; rw [Matrix.add_mul, Matrix.mul_add]; abel
  map_smul' c P := by dsimp; rw [Matrix.smul_mul, Matrix.mul_smul, smul_sub]

lemma jacobianIntertwiningMap_def {n m : ℕ} (J_G J_F : Matrix (Fin m) (Fin n) (ZMod 2)) :
    (jacobianIntertwiningMap J_G J_F : _ → _) = fun P ↦ P.1 * J_G - J_F * P.2 := rfl

@[simp, grind =]
lemma jacobianIntertwiningMap_apply {n m : ℕ} (J_G J_F : Matrix (Fin m) (Fin n) (ZMod 2))
    (P : Matrix (Fin m) (Fin m) (ZMod 2) × Matrix (Fin n) (Fin n) (ZMod 2)) :
    jacobianIntertwiningMap J_G J_F P = P.1 * J_G - J_F * P.2 := rfl

/-- Linear part $(X, Y) \mapsto (X J_{\mathrm{lin}} G(v) - J_{\mathrm{lin}} F(w) Y, Y v)$ of the
single-guess affine system for pair $(v, w)$. -/
def eaGuessLinearMap {n m : ℕ}
    (F G : (Fin n → ZMod 2) → (Fin m → ZMod 2)) (v w : Fin n → ZMod 2) :
    (Matrix (Fin m) (Fin m) (ZMod 2) × Matrix (Fin n) (Fin n) (ZMod 2)) →ₗ[ZMod 2]
      (Matrix (Fin m) (Fin n) (ZMod 2) × (Fin n → ZMod 2)) where
  toFun P := (P.1 * linJacobian G v - linJacobian F w * P.2, P.2.mulVec v)
  map_add' P Q := Prod.ext (by dsimp; rw [Matrix.add_mul, Matrix.mul_add]; abel)
    (by dsimp; rw [Matrix.add_mulVec])
  map_smul' c P := Prod.ext (by dsimp; rw [Matrix.smul_mul, Matrix.mul_smul, smul_sub])
    (by dsimp; rw [Matrix.smul_mulVec])

lemma eaGuessLinearMap_def {n m : ℕ}
    (F G : (Fin n → ZMod 2) → (Fin m → ZMod 2)) (v w : Fin n → ZMod 2) :
    (eaGuessLinearMap F G v w : _ → _) =
      fun P ↦ (P.1 * linJacobian G v - linJacobian F w * P.2, P.2.mulVec v) := rfl

@[simp, grind =]
lemma eaGuessLinearMap_apply {n m : ℕ}
    (F G : (Fin n → ZMod 2) → (Fin m → ZMod 2)) (v w : Fin n → ZMod 2)
    (P : Matrix (Fin m) (Fin m) (ZMod 2) × Matrix (Fin n) (Fin n) (ZMod 2)) :
    eaGuessLinearMap F G v w P =
      (P.1 * linJacobian G v - linJacobian F w * P.2, P.2.mulVec v) := rfl

/-- Solution set of the single-guess affine system
$X J_{\mathrm{lin}} G(v) - J_{\mathrm{lin}} F(w) Y = 0$, $Y v = w$. -/
def eaGuessSolutionSet {n m : ℕ}
    (F G : (Fin n → ZMod 2) → (Fin m → ZMod 2)) (v w : Fin n → ZMod 2) :
    Set (Matrix (Fin m) (Fin m) (ZMod 2) × Matrix (Fin n) (Fin n) (ZMod 2)) :=
  {P | eaGuessLinearMap F G v w P = (0, w)}

lemma eaGuessSolutionSet_def {n m : ℕ}
    (F G : (Fin n → ZMod 2) → (Fin m → ZMod 2)) (v w : Fin n → ZMod 2) :
    eaGuessSolutionSet F G v w = {P | eaGuessLinearMap F G v w P = (0, w)} := rfl

@[simp, grind =]
lemma mem_eaGuessSolutionSet_iff {n m : ℕ}
    (F G : (Fin n → ZMod 2) → (Fin m → ZMod 2)) (v w : Fin n → ZMod 2)
    (P : Matrix (Fin m) (Fin m) (ZMod 2) × Matrix (Fin n) (Fin n) (ZMod 2)) :
    P ∈ eaGuessSolutionSet F G v w ↔
      P.1 * linJacobian G v - linJacobian F w * P.2 = 0 ∧ P.2.mulVec v = w := by
  rw [eaGuessSolutionSet_def, Set.mem_ofPred_eq, eaGuessLinearMap_apply, Prod.mk.injEq]

/-- Linear part of the $s$-guess concatenated affine system for $(v_i, w_i)$. -/
def eaMultiGuessLinearMap {n m s : ℕ}
    (F G : (Fin n → ZMod 2) → (Fin m → ZMod 2)) (v w : Fin s → Fin n → ZMod 2) :
    (Matrix (Fin m) (Fin m) (ZMod 2) × Matrix (Fin n) (Fin n) (ZMod 2)) →ₗ[ZMod 2]
      (Fin s → Matrix (Fin m) (Fin n) (ZMod 2) × (Fin n → ZMod 2)) :=
  LinearMap.pi fun i ↦ eaGuessLinearMap F G (v i) (w i)

lemma eaMultiGuessLinearMap_def {n m s : ℕ}
    (F G : (Fin n → ZMod 2) → (Fin m → ZMod 2)) (v w : Fin s → Fin n → ZMod 2) :
    eaMultiGuessLinearMap F G v w = LinearMap.pi fun i ↦ eaGuessLinearMap F G (v i) (w i) := rfl

@[simp, grind =]
lemma eaMultiGuessLinearMap_apply {n m s : ℕ}
    (F G : (Fin n → ZMod 2) → (Fin m → ZMod 2)) (v w : Fin s → Fin n → ZMod 2)
    (P : Matrix (Fin m) (Fin m) (ZMod 2) × Matrix (Fin n) (Fin n) (ZMod 2)) (i : Fin s) :
    eaMultiGuessLinearMap F G v w P i = eaGuessLinearMap F G (v i) (w i) P := rfl

/-- Solution set of the $s$-guess concatenated affine system. -/
def eaMultiGuessSolutionSet {n m s : ℕ}
    (F G : (Fin n → ZMod 2) → (Fin m → ZMod 2)) (v w : Fin s → Fin n → ZMod 2) :
    Set (Matrix (Fin m) (Fin m) (ZMod 2) × Matrix (Fin n) (Fin n) (ZMod 2)) :=
  {P | eaMultiGuessLinearMap F G v w P = fun i ↦ (0, w i)}

lemma eaMultiGuessSolutionSet_def {n m s : ℕ}
    (F G : (Fin n → ZMod 2) → (Fin m → ZMod 2)) (v w : Fin s → Fin n → ZMod 2) :
    eaMultiGuessSolutionSet F G v w =
      {P | eaMultiGuessLinearMap F G v w P = fun i ↦ (0, w i)} := rfl

@[simp, grind =]
lemma mem_eaMultiGuessSolutionSet_iff {n m s : ℕ}
    (F G : (Fin n → ZMod 2) → (Fin m → ZMod 2)) (v w : Fin s → Fin n → ZMod 2)
    (P : Matrix (Fin m) (Fin m) (ZMod 2) × Matrix (Fin n) (Fin n) (ZMod 2)) :
    P ∈ eaMultiGuessSolutionSet F G v w ↔ ∀ i : Fin s, P ∈ eaGuessSolutionSet F G (v i) (w i) := by
  rw [eaMultiGuessSolutionSet_def, Set.mem_ofPred_eq, funext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [eaMultiGuessLinearMap_apply, eaGuessSolutionSet_def, Set.mem_ofPred_eq]

/-- Soundness for a single correct guess: $(A_0^{-1}, B_0)$ solves `eaGuessSolutionSet`
whenever $B_0 v = w$. -/
theorem mem_eaGuessSolutionSet_of_ea {n m : ℕ} {F G : (Fin n → ZMod 2) → (Fin m → ZMod 2)}
    (hF : vecBoolDeg F ≤ 2) {A₀ : Matrix (Fin m) (Fin m) (ZMod 2)}
    {B₀ : Matrix (Fin n) (Fin n) (ZMod 2)} {C₀ : Matrix (Fin m) (Fin n) (ZMod 2)}
    {a : Fin m → ZMod 2} (hA : IsUnit A₀.det) (hB : IsUnit B₀.det)
    (hG : ∀ x, G x = A₀.mulVec (F (B₀.mulVec x)) + C₀.mulVec x + a)
    {v w : Fin n → ZMod 2} (hvw : B₀.mulVec v = w) : (A₀⁻¹, B₀) ∈ eaGuessSolutionSet F G v w := by
  rw [mem_eaGuessSolutionSet_iff]
  refine ⟨?_, hvw⟩
  rw [linJacobian_eq_of_linear_inner_outer hF hA hB hG v, hvw, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, Matrix.nonsing_inv_mul A₀ hA, Matrix.one_mul, sub_self]

/-- Soundness for $s$ simultaneous guesses: $(A_0^{-1}, B_0)$ solves
`eaMultiGuessSolutionSet` whenever $B_0 v_i = w_i$ for all $i$. -/
theorem mem_eaMultiGuessSolutionSet_of_ea {n m s : ℕ} {F G : (Fin n → ZMod 2) → (Fin m → ZMod 2)}
    (hF : vecBoolDeg F ≤ 2) {A₀ : Matrix (Fin m) (Fin m) (ZMod 2)}
    {B₀ : Matrix (Fin n) (Fin n) (ZMod 2)} {C₀ : Matrix (Fin m) (Fin n) (ZMod 2)}
    {a : Fin m → ZMod 2} (hA : IsUnit A₀.det) (hB : IsUnit B₀.det)
    (hG : ∀ x, G x = A₀.mulVec (F (B₀.mulVec x)) + C₀.mulVec x + a)
    {v w : Fin s → Fin n → ZMod 2} (hvw : ∀ i, B₀.mulVec (v i) = w i) :
    (A₀⁻¹, B₀) ∈ eaMultiGuessSolutionSet F G v w := by
  rw [mem_eaMultiGuessSolutionSet_iff]
  exact fun i ↦ mem_eaGuessSolutionSet_of_ea hF hA hB hG (hvw i)

/-- The matrix equation space $\mathbb{F}_2^{m \times n}$ has $\mathbb{F}_2$-dimension $m n$. -/
theorem finrank_matrix_rect (m n : ℕ) :
    Module.finrank (ZMod 2) (Matrix (Fin m) (Fin n) (ZMod 2)) = m * n := by
  rw [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_fin, Fintype.card_fin]

/-- The unknown space $\mathbb{F}_2^{m \times m} \times \mathbb{F}_2^{n \times n}$ has
$\mathbb{F}_2$-dimension $m^2 + n^2$. -/
theorem finrank_matrix_prod_matrix (m n : ℕ) :
    Module.finrank (ZMod 2)
      (Matrix (Fin m) (Fin m) (ZMod 2) × Matrix (Fin n) (Fin n) (ZMod 2)) = m ^ 2 + n ^ 2 := by
  rw [Module.finrank_prod, finrank_matrix_rect, finrank_matrix_rect, sq, sq]

/-- The single-guess equation space $\mathbb{F}_2^{m \times n} \times \mathbb{F}_2^n$ has
$\mathbb{F}_2$-dimension $(m + 1) n$. -/
theorem finrank_matrix_prod_vec (m n : ℕ) :
    Module.finrank (ZMod 2) (Matrix (Fin m) (Fin n) (ZMod 2) × (Fin n → ZMod 2)) =
      (m + 1) * n := by
  rw [Module.finrank_prod, finrank_matrix_rect, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin, add_mul, one_mul]

/-- Rank upper bound for the intertwining system $X J_G - J_F Y = 0$: if $\mathrm{rank}(J_G) = r$
and $\mathrm{rank}(J_F) = r$, then the image has dimension at most $r (m + n - r)$. -/
theorem finrank_range_jacobianIntertwiningMap_le {n m r : ℕ}
    {J_G J_F : Matrix (Fin m) (Fin n) (ZMod 2)} (hJG : J_G.rank = r) (hJF : J_F.rank = r) :
    Module.finrank (ZMod 2) (LinearMap.range (jacobianIntertwiningMap J_G J_F)) ≤
      r * (m + n - r) := by
  classical
  have hrm : r ≤ m := hJG ▸ Matrix.rank_le_height J_G
  have hrn : r ≤ n := hJG ▸ Matrix.rank_le_width J_G
  obtain ⟨_, _, ⟨uVG, hVG⟩, ⟨uU, hU⟩, hJG_nf⟩ := Matrix.exists_isUnit_mul_mul_eq_rankNormalForm J_G
  obtain ⟨_, _, ⟨uV, hV⟩, ⟨uUF, hUF⟩, hJF_nf⟩ := Matrix.exists_isUnit_mul_mul_eq_rankNormalForm J_F
  subst hVG hU hV hUF
  have hmul_id : ∀ {k : ℕ} (u : (Matrix (Fin k) (Fin k) (ZMod 2))ˣ),
      u⁻¹.val * u.val = 1 ∧ u.val * u⁻¹.val = 1 := fun u ↦
    ⟨by rw [← Units.val_mul, inv_mul_cancel, Units.val_one],
      by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]⟩
  have hJG_col : ∀ (k : Fin m) (j : Fin n), r ≤ j.1 → (J_G * uU.val) k j = 0 := fun k j hj ↦ by
    have hmul : J_G * uU.val = uVG⁻¹.val * Matrix.rankNormalForm (ZMod 2) m n r := by
      rw [← Matrix.one_mul (J_G * uU.val), ← (hmul_id uVG).1, Matrix.mul_assoc,
        ← Matrix.mul_assoc uVG.val, hJG_nf, hJG]
    rw [hmul, Matrix.mul_apply]; exact Finset.sum_eq_zero fun l _ ↦ by
      rw [Matrix.rankNormalForm_apply]; simp [show ¬ (l.1 = j.1 ∧ l.1 < r) by omega]
  have hJF_row : ∀ (i : Fin m) (k : Fin n), r ≤ i.1 → (uV.val * J_F) i k = 0 := fun i k hi ↦ by
    have hmul : uV.val * J_F = Matrix.rankNormalForm (ZMod 2) m n r * uUF⁻¹.val := by
      rw [← Matrix.mul_one (uV.val * J_F), ← (hmul_id uUF).2]
      simp only [← Matrix.mul_assoc]; rw [hJF_nf, hJF]
    rw [hmul, Matrix.mul_apply]; exact Finset.sum_eq_zero fun l _ ↦ by
      rw [Matrix.rankNormalForm_apply]; simp [show ¬ (i.1 = l.1 ∧ i.1 < r) by omega]
  let S : Finset (Fin m × Fin n) := Finset.univ.filter fun p : Fin m × Fin n ↦ p.1.1 < r ∨ p.2.1 < r
  let ψ : LinearMap.range (jacobianIntertwiningMap J_G J_F) →ₗ[ZMod 2] (S → ZMod 2) :=
    { toFun := fun M p ↦ (uV.val * M.1 * uU.val) p.1.1 p.1.2
      map_add' := fun M₁ M₂ ↦ by ext p; simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c M ↦ by ext p; simp [Matrix.mul_smul, Matrix.smul_mul] }
  have hψ_inj : Function.Injective ψ := fun M₁ M₂ heq ↦ by
    rcases Submodule.sub_mem _ M₁.2 M₂.2 with ⟨⟨X, Y⟩, hXY⟩
    have hzero : uV.val * (M₁.1 - M₂.1) * uU.val = 0 := by
      ext i j
      by_cases hij : i.1 < r ∨ j.1 < r
      · have hp := congrFun heq ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩
        change (uV.val * M₁.1 * uU.val) i j = (uV.val * M₂.1 * uU.val) i j at hp
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply, hp, sub_self, Matrix.zero_apply]
      · have hi : r ≤ i.1 := by omega
        have hj : r ≤ j.1 := by omega
        rw [← hXY]; change (uV.val * (X * J_G - J_F * Y) * uU.val) i j = 0
        rw [show uV.val * (X * J_G - J_F * Y) * uU.val =
            (uV.val * X) * (J_G * uU.val) - (uV.val * J_F) * (Y * uU.val) by
          rw [Matrix.mul_sub, Matrix.sub_mul]; simp only [Matrix.mul_assoc],
          Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
          Finset.sum_eq_zero (fun k _ ↦ by rw [hJG_col k j hj, mul_zero]),
          Finset.sum_eq_zero (fun k _ ↦ by rw [hJF_row i k hi, zero_mul]), sub_zero]
    have hM0 : M₁.1 - M₂.1 = 0 := by
      rw [← Matrix.one_mul (M₁.1 - M₂.1), ← Matrix.mul_one (_ * _), ← (hmul_id uV).1,
        ← (hmul_id uU).2]; simp only [← Matrix.mul_assoc]
      rw [Matrix.mul_assoc uV⁻¹.val uV.val, Matrix.mul_assoc uV⁻¹.val (uV.val * _), hzero,
        Matrix.mul_zero, Matrix.zero_mul]
    exact Subtype.ext (sub_eq_zero.mp hM0)
  have hS_card : #S = r * (m + n - r) := by
    let Sc := (Finset.univ.filter fun i : Fin m ↦ r ≤ i.1) ×ˢ
      (Finset.univ.filter fun j : Fin n ↦ r ≤ j.1)
    have hSc_eq : Sᶜ = Sc := by
      ext ⟨i, j⟩; simp only [S, Sc, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_product, not_or, not_lt]
    have htail : ∀ {k : ℕ}, r ≤ k → #(Finset.univ.filter fun i : Fin k ↦ r ≤ i.1) = k - r := by
      intro k hrk
      have hhead : Finset.univ.filter (fun i : Fin k ↦ i.1 < r) =
          Finset.univ.image (Fin.castLE hrk) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩
      have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
        (p := fun i : Fin k ↦ i.1 < r)
      rw [hhead, Finset.card_image_of_injective _ (Fin.castLE_injective hrk)] at hsum
      simp only [Finset.card_univ, Fintype.card_fin] at hsum
      rw [show (Finset.univ.filter fun i : Fin k ↦ ¬ i.1 < r) =
          Finset.univ.filter fun i : Fin k ↦ r ≤ i.1 by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]] at hsum; omega
    have hsum_card := Finset.card_add_card_compl S
    rw [hSc_eq, Finset.card_product, htail hrm, htail hrn, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin] at hsum_card
    have hmul : r * (m + n - r) + (m - r) * (n - r) = m * n := by
      rw [show r * (m + n - r) + (m - r) * (n - r) =
          r * (r + (m - r) + (n - r)) + (m - r) * (n - r) by
        rw [show m + n - r = r + (m - r) + (n - r) by omega]]
      calc r * (r + (m - r) + (n - r)) + (m - r) * (n - r)
          = (r + (m - r)) * (r + (n - r)) := by ring
        _ = m * n := by rw [Nat.add_sub_cancel' hrm, Nat.add_sub_cancel' hrn]
    omega
  refine (LinearMap.finrank_le_finrank_of_injective hψ_inj).trans ?_
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hS_card]

private lemma finrank_range_prod_le_of_fst_ker {n m r : ℕ} {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] (T : V →ₗ[ZMod 2] (Matrix (Fin m) (Fin n) (ZMod 2) × (Fin n → ZMod 2)))
    (J_G J_F : Matrix (Fin m) (Fin n) (ZMod 2)) (hJG : J_G.rank = r) (hJF : J_F.rank = r)
    (hrange : LinearMap.range
        ((LinearMap.fst (ZMod 2) (Matrix (Fin m) (Fin n) (ZMod 2)) (Fin n → ZMod 2)).comp T) =
      LinearMap.range (jacobianIntertwiningMap J_G J_F))
    (hker : ∀ z : V, (T z).1 = 0 → J_F.mulVec (T z).2 = 0) :
    Module.finrank (ZMod 2) (LinearMap.range T) ≤ r * (m + n - r) + (n - r) := by
  let ψ : LinearMap.range T →ₗ[ZMod 2] Matrix (Fin m) (Fin n) (ZMod 2) :=
    (LinearMap.fst (ZMod 2) (Matrix (Fin m) (Fin n) (ZMod 2)) (Fin n → ZMod 2)).comp
      (LinearMap.range T).subtype
  have hrk := ψ.finrank_range_add_finrank_ker
  have hrange_le : Module.finrank (ZMod 2) (LinearMap.range ψ) ≤ r * (m + n - r) := by
    rw [show LinearMap.range ψ = LinearMap.range (jacobianIntertwiningMap J_G J_F) by
      rw [← hrange]; ext M; simp only [ψ, LinearMap.mem_range, LinearMap.coe_comp,
        Function.comp_apply, Submodule.coe_subtype, Subtype.exists, LinearMap.fst_apply]
      exact ⟨fun ⟨_, ⟨x, hx⟩, hy⟩ ↦ ⟨x, by rw [hx, hy]⟩, fun ⟨x, hx⟩ ↦ ⟨T x, ⟨x, rfl⟩, hx⟩⟩]
    exact finrank_range_jacobianIntertwiningMap_le hJG hJF
  let ι : LinearMap.ker ψ →ₗ[ZMod 2] LinearMap.ker J_F.mulVecLin :=
    { toFun := fun u ↦ ⟨u.1.1.2, by
        rcases u.1.2 with ⟨z, hz⟩; have hk : u.1.1.1 = 0 := u.2
        rw [← hz] at hk ⊢; exact hker z hk⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hι_inj : Function.Injective ι := fun u₁ u₂ heq ↦
    Subtype.ext (Subtype.ext (Prod.ext (u₁.2.trans u₂.2.symm) (congrArg Subtype.val heq)))
  have hker_le : Module.finrank (ZMod 2) (LinearMap.ker ψ) ≤ n - r := by
    have hle := LinearMap.finrank_le_finrank_of_injective hι_inj
    have hker_dim := J_F.mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hker_dim
    have hrank : Module.finrank (ZMod 2) (LinearMap.range J_F.mulVecLin) = r := hJF
    omega
  omega

/-- Rank upper bound for `eaGuessLinearMap`: if $\deg(G) \le 2$ and
$\mathrm{rank}(J_{\mathrm{lin}} G(v)) = \mathrm{rank}(J_{\mathrm{lin}} F(w)) = r$, then the image
has dimension at most $r(m + n - r) + (n - r)$. -/
theorem finrank_range_eaGuessLinearMap_le {n m r : ℕ}
    {F G : (Fin n → ZMod 2) → (Fin m → ZMod 2)} (hG : vecBoolDeg G ≤ 2) {v w : Fin n → ZMod 2}
    (hGv : (linJacobian G v).rank = r) (hFw : (linJacobian F w).rank = r) :
    Module.finrank (ZMod 2) (LinearMap.range (eaGuessLinearMap F G v w)) ≤
      r * (m + n - r) + (n - r) := by
  refine finrank_range_prod_le_of_fst_ker (eaGuessLinearMap F G v w)
    (linJacobian G v) (linJacobian F w) hGv hFw (by ext M; rfl) fun P hP ↦ ?_
  have heq : linJacobian F w * P.2 = P.1 * linJacobian G v := (sub_eq_zero.mp hP).symm
  rw [eaGuessLinearMap_apply, Matrix.mulVec_mulVec, heq, ← Matrix.mulVec_mulVec,
    linJacobian_mulVec_self_of_vecBoolDeg_le_two hG v, Matrix.mulVec_zero]

/-- Augmented affine-system rank upper bound: for quadratic $F$ and $G$ with
$\mathrm{rank}(J_{\mathrm{lin}} G(v)) = \mathrm{rank}(J_{\mathrm{lin}} F(w)) = r$, the
augmented system $(X, Y, t) \mapsto (X J_{\mathrm{lin}} G(v) - J_{\mathrm{lin}} F(w) Y,
Y v - t w)$ has rank at most $r(m + n - r) + (n - r)$. -/
theorem finrank_range_eaGuessAugmentedMap_le {n m r : ℕ}
    {F G : (Fin n → ZMod 2) → (Fin m → ZMod 2)} (hF : vecBoolDeg F ≤ 2)
    (hG : vecBoolDeg G ≤ 2) {v w : Fin n → ZMod 2}
    (hGv : (linJacobian G v).rank = r) (hFw : (linJacobian F w).rank = r) :
    let Aug :
        ((Matrix (Fin m) (Fin m) (ZMod 2) × Matrix (Fin n) (Fin n) (ZMod 2)) × ZMod 2) →ₗ[ZMod 2]
          (Matrix (Fin m) (Fin n) (ZMod 2) × (Fin n → ZMod 2)) :=
      { toFun := fun q ↦ (q.1.1 * linJacobian G v - linJacobian F w * q.1.2,
          q.1.2.mulVec v - q.2 • w)
        map_add' := fun q₁ q₂ ↦ Prod.ext (by dsimp; rw [Matrix.add_mul, Matrix.mul_add]; abel)
          (by dsimp; rw [Matrix.add_mulVec, add_smul]; abel)
        map_smul' := fun c q ↦ Prod.ext (by dsimp; rw [Matrix.smul_mul, Matrix.mul_smul, smul_sub])
          (by dsimp; rw [Matrix.smul_mulVec, mul_smul, smul_sub]) }
    Module.finrank (ZMod 2) (LinearMap.range Aug) ≤ r * (m + n - r) + (n - r) := by
  intro Aug
  refine finrank_range_prod_le_of_fst_ker Aug (linJacobian G v) (linJacobian F w) hGv hFw (by
      ext M; simp only [LinearMap.mem_range, LinearMap.coe_comp, Function.comp_apply,
        LinearMap.fst_apply]
      exact ⟨fun ⟨⟨P, _⟩, hP⟩ ↦ ⟨P, hP⟩, fun ⟨P, hP⟩ ↦ ⟨(P, 0), hP⟩⟩) fun q hq ↦ ?_
  have heq : linJacobian F w * q.1.2 = q.1.1 * linJacobian G v := (sub_eq_zero.mp hq).symm
  change (linJacobian F w).mulVec (q.1.2.mulVec v - q.2 • w) = 0
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul, linJacobian_mulVec_self_of_vecBoolDeg_le_two hF w,
    smul_zero, sub_zero, Matrix.mulVec_mulVec, heq, ← Matrix.mulVec_mulVec,
    linJacobian_mulVec_self_of_vecBoolDeg_le_two hG v, Matrix.mulVec_zero]

/-- Rank upper bound for the $s$-guess concatenated system `eaMultiGuessLinearMap`:
$\mathrm{rank} \le \sum_{i=0}^{s-1} \bigl(r_i (m + n - r_i) + (n - r_i)\bigr)$. -/
theorem finrank_range_eaMultiGuessLinearMap_le {n m s : ℕ}
    {F G : (Fin n → ZMod 2) → (Fin m → ZMod 2)} (hG : vecBoolDeg G ≤ 2)
    {v w : Fin s → Fin n → ZMod 2} {r : Fin s → ℕ}
    (hGv : ∀ i, (linJacobian G (v i)).rank = r i) (hFw : ∀ i, (linJacobian F (w i)).rank = r i) :
    Module.finrank (ZMod 2) (LinearMap.range (eaMultiGuessLinearMap F G v w)) ≤
      ∑ i : Fin s, (r i * (m + n - r i) + (n - r i)) := by
  let W : Submodule (ZMod 2) (Fin s → Matrix (Fin m) (Fin n) (ZMod 2) × (Fin n → ZMod 2)) :=
    Submodule.pi Set.univ fun i ↦ LinearMap.range (eaGuessLinearMap F G (v i) (w i))
  have hsub : LinearMap.range (eaMultiGuessLinearMap F G v w) ≤ W := fun _ ⟨P, hP⟩ i _ ↦
    ⟨P, congrFun hP i⟩
  let e : W ≃ₗ[ZMod 2] ((i : Fin s) → LinearMap.range (eaGuessLinearMap F G (v i) (w i))) :=
    { toFun := fun z i ↦ ⟨z.1 i, z.2 i trivial⟩, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl, invFun := fun f ↦ ⟨fun i ↦ (f i).1, fun i _ ↦ (f i).2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hW : Module.finrank (ZMod 2) W = ∑ i : Fin s,
      Module.finrank (ZMod 2) (LinearMap.range (eaGuessLinearMap F G (v i) (w i))) := by
    rw [LinearEquiv.finrank_eq e, Module.finrank_pi_fintype]
  calc Module.finrank (ZMod 2) (LinearMap.range (eaMultiGuessLinearMap F G v w))
      ≤ Module.finrank (ZMod 2) W := Submodule.finrank_mono hsub
    _ = ∑ i : Fin s,
          Module.finrank (ZMod 2) (LinearMap.range (eaGuessLinearMap F G (v i) (w i))) := hW
    _ ≤ ∑ i : Fin s, (r i * (m + n - r i) + (n - r i)) :=
        Finset.sum_le_sum fun i _ ↦ finrank_range_eaGuessLinearMap_le hG (hGv i) (hFw i)

private lemma linJacobian_sum_smul_of_vecBoolDeg_le_two {n m s : ℕ}
    {F : (Fin n → ZMod 2) → (Fin m → ZMod 2)} (hF : vecBoolDeg F ≤ 2)
    (c : Fin s → ZMod 2) (u : Fin s → Fin n → ZMod 2) :
    linJacobian F (∑ i : Fin s, c i • u i) = ∑ i : Fin s, c i • linJacobian F (u i) := by
  classical
  let t : Finset (Fin s) := Finset.univ
  change linJacobian F (∑ i ∈ t, c i • u i) = ∑ i ∈ t, c i • linJacobian F (u i)
  induction t using Finset.induction_on with
  | empty => simp [linJacobian_zero]
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, linJacobian_add_of_vecBoolDeg_le_two hF,
      linJacobian_smul, ih]

/-- Redundancy of linearly dependent guesses: any solution to `eaMultiGuessSolutionSet`
automatically satisfies the guess equation for every common linear combination. -/
theorem mem_eaGuessSolutionSet_of_linearComb {n m s : ℕ}
    {F G : (Fin n → ZMod 2) → (Fin m → ZMod 2)} (hF : vecBoolDeg F ≤ 2)
    (hG : vecBoolDeg G ≤ 2) {v w : Fin s → Fin n → ZMod 2} (c : Fin s → ZMod 2)
    {v₀ w₀ : Fin n → ZMod 2} (hv₀ : v₀ = ∑ i : Fin s, c i • v i)
    (hw₀ : w₀ = ∑ i : Fin s, c i • w i)
    {P : Matrix (Fin m) (Fin m) (ZMod 2) × Matrix (Fin n) (Fin n) (ZMod 2)}
    (hP : P ∈ eaMultiGuessSolutionSet F G v w) : P ∈ eaGuessSolutionSet F G v₀ w₀ := by
  rw [mem_eaMultiGuessSolutionSet_iff] at hP; rw [mem_eaGuessSolutionSet_iff]
  constructor
  · rw [hv₀, hw₀, linJacobian_sum_smul_of_vecBoolDeg_le_two hG,
      linJacobian_sum_smul_of_vecBoolDeg_le_two hF, Matrix.mul_sum, Matrix.sum_mul,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub,
        ((mem_eaGuessSolutionSet_iff F G (v i) (w i) P).mp (hP i)).1, smul_zero]
  · rw [hv₀, hw₀, Matrix.mulVec_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Matrix.mulVec_smul, ((mem_eaGuessSolutionSet_iff F G (v i) (w i) P).mp (hP i)).2]

end GuessLinearSystemsAndRankBounds

section EARecoveryAlgorithm

/-- Single-guess recovery step: if `finrank (ker (eaMultiGuessLinearMap F G v w)) ≤ T`,
filters `eaMultiGuessSolutionSet F G v w` for invertible pairs $(X, Y)$ whose deduced
$(X^{-1}, Y, C_0, a)$ satisfies $G(x) = X^{-1} F(Y x) + C_0 x + a$ for all $x$. -/
noncomputable def eaRecoverFromGuess {n m s : ℕ} (F G : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (v w : Fin s → Fin n → ZMod 2) (T : ℕ) :
    Option (Matrix (Fin m) (Fin m) (ZMod 2) × Matrix (Fin n) (Fin n) (ZMod 2) ×
      Matrix (Fin m) (Fin n) (ZMod 2) × (Fin m → ZMod 2)) := by
  classical
  exact if Module.finrank (ZMod 2) (LinearMap.ker (eaMultiGuessLinearMap F G v w)) ≤ T then
      let cands : Finset (Matrix (Fin m) (Fin m) (ZMod 2) × Matrix (Fin n) (Fin n) (ZMod 2)) :=
        Finset.univ.filter fun P ↦ P ∈ eaMultiGuessSolutionSet F G v w ∧ IsUnit P.1.det ∧
          IsUnit P.2.det ∧ ∀ x, G x = P.1⁻¹.mulVec (F (P.2.mulVec x)) +
            (deduceLinearMat F G P.1⁻¹ P.2).mulVec x + deduceTranslation F G P.1⁻¹
      if h : cands.Nonempty then
        let P := h.choose
        some (P.1⁻¹, P.2, deduceLinearMat F G P.1⁻¹ P.2, deduceTranslation F G P.1⁻¹)
      else none
    else none

/-- Full EA-recovery algorithm for quadratic functions: checks `rankDist F = rankDist G`, then
searches over guess tuples $v$ matching
$\mathrm{rank}(J_{\mathrm{lin}} G(v_i)) = \mathrm{rank}(J_{\mathrm{lin}} F(w_i))$ via
`eaRecoverFromGuess`. -/
noncomputable def eaRecover {n m s : ℕ} (F G : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (w : Fin s → Fin n → ZMod 2) (T : ℕ) :
    Option (Matrix (Fin m) (Fin m) (ZMod 2) × Matrix (Fin n) (Fin n) (ZMod 2) ×
      Matrix (Fin m) (Fin n) (ZMod 2) × (Fin m → ZMod 2)) := by
  classical
  exact if rankDist F = rankDist G then
      let guesses : Finset (Fin s → Fin n → ZMod 2) := Finset.univ.filter fun v ↦
        (∀ i, (linJacobian G (v i)).rank = (linJacobian F (w i)).rank) ∧
          (eaRecoverFromGuess F G v w T).isSome
      if h : guesses.Nonempty then eaRecoverFromGuess F G h.choose w T else none
    else none

private lemma isUnit_det_inv_of_isUnit_det {m : ℕ} {A : Matrix (Fin m) (Fin m) (ZMod 2)}
    (hA : IsUnit A.det) : IsUnit A⁻¹.det := by
  have h := congrArg Matrix.det (Matrix.mul_nonsing_inv A hA)
  rw [Matrix.det_mul, Matrix.det_one, mul_comm] at h; exact IsUnit.of_mul_eq_one _ h

/-- Soundness of `eaRecoverFromGuess`. -/
theorem eaRecoverFromGuess_sound {n m s : ℕ} {F G : (Fin n → ZMod 2) → (Fin m → ZMod 2)}
    {v w : Fin s → Fin n → ZMod 2} {T : ℕ}
    {res : Matrix (Fin m) (Fin m) (ZMod 2) × Matrix (Fin n) (Fin n) (ZMod 2) ×
      Matrix (Fin m) (Fin n) (ZMod 2) × (Fin m → ZMod 2)}
    (h : eaRecoverFromGuess F G v w T = some res) :
    IsUnit res.1.det ∧ IsUnit res.2.1.det ∧
      (∀ x, G x = res.1.mulVec (F (res.2.1.mulVec x)) + res.2.2.1.mulVec x + res.2.2.2) ∧
      IsExtendedAffineEquiv F G := by
  classical
  dsimp only [eaRecoverFromGuess] at h; split_ifs at h with hdim hne
  have hspec := hne.choose_spec; rw [Finset.mem_filter] at hspec
  rcases hspec.2 with ⟨_, hX, hY, hG⟩; rw [← Option.some.inj h]
  have hXinv := isUnit_det_inv_of_isUnit_det hX
  exact ⟨hXinv, hY, hG, isExtendedAffineEquiv_of_deduce hXinv hY hG⟩

private lemma eaRecoverFromGuess_isSome_of_mem {n m s : ℕ}
    {F G : (Fin n → ZMod 2) → (Fin m → ZMod 2)} {v w : Fin s → Fin n → ZMod 2} {T : ℕ}
    {P : Matrix (Fin m) (Fin m) (ZMod 2) × Matrix (Fin n) (Fin n) (ZMod 2)}
    (hdim : Module.finrank (ZMod 2) (LinearMap.ker (eaMultiGuessLinearMap F G v w)) ≤ T)
    (hsol : P ∈ eaMultiGuessSolutionSet F G v w) (hP1 : IsUnit P.1.det) (hP2 : IsUnit P.2.det)
    (hG : ∀ x, G x = P.1⁻¹.mulVec (F (P.2.mulVec x)) +
      (deduceLinearMat F G P.1⁻¹ P.2).mulVec x + deduceTranslation F G P.1⁻¹) :
    (eaRecoverFromGuess F G v w T).isSome = true := by
  classical
  dsimp only [eaRecoverFromGuess]; simp only [hdim, ↓reduceIte]
  split_ifs with hne
  · rfl
  · exact absurd ⟨P, Finset.mem_filter.mpr ⟨Finset.mem_univ P, hsol, hP1, hP2, hG⟩⟩ hne

/-- Soundness of `eaRecover`: any returned 4-tuple $(A_0, B_0, C_0, a)$ witnesses an exact
linear inner/outer EA-equivalence between $F$ and $G$. -/
theorem eaRecover_sound {n m s : ℕ} {F G : (Fin n → ZMod 2) → (Fin m → ZMod 2)}
    {w : Fin s → Fin n → ZMod 2} {T : ℕ}
    {res : Matrix (Fin m) (Fin m) (ZMod 2) × Matrix (Fin n) (Fin n) (ZMod 2) ×
      Matrix (Fin m) (Fin n) (ZMod 2) × (Fin m → ZMod 2)}
    (h : eaRecover F G w T = some res) :
    IsUnit res.1.det ∧ IsUnit res.2.1.det ∧
      (∀ x, G x = res.1.mulVec (F (res.2.1.mulVec x)) + res.2.2.1.mulVec x + res.2.2.2) ∧
      IsExtendedAffineEquiv F G := by
  classical
  dsimp only [eaRecover] at h; split_ifs at h with hrk hne; exact eaRecoverFromGuess_sound h

/-- Refutation by rank distribution: if $\deg(F) \le 2$ and $\mathcal{R}_{\mathrm{dist}}(F)$
and $\mathcal{R}_{\mathrm{dist}}(G)$ differ at some rank $j$, then $F$ and $G$ are not
EA-equivalent. -/
theorem not_isExtendedAffineEquiv_of_rankDist_ne {n m : ℕ}
    {F G : (Fin n → ZMod 2) → (Fin m → ZMod 2)} (hF : vecBoolDeg F ≤ 2)
    (hne : ∃ j, rankDist F j ≠ rankDist G j) : ¬ IsExtendedAffineEquiv F G := fun hEA ↦ by
  rcases hne with ⟨j, hj⟩; exact hj (hEA.rankDist_eq hF j)

/-- Completeness of `eaRecover` under dimension threshold $T$. -/
theorem eaRecover_complete {n m s : ℕ} {F G : (Fin n → ZMod 2) → (Fin m → ZMod 2)}
    (hF : vecBoolDeg F ≤ 2) {A₀ : Matrix (Fin m) (Fin m) (ZMod 2)}
    {B₀ : Matrix (Fin n) (Fin n) (ZMod 2)} {C₀ : Matrix (Fin m) (Fin n) (ZMod 2)}
    {a : Fin m → ZMod 2} (hA : IsUnit A₀.det) (hB : IsUnit B₀.det)
    (hG : ∀ x, G x = A₀.mulVec (F (B₀.mulVec x)) + C₀.mulVec x + a)
    (w : Fin s → Fin n → ZMod 2) {T : ℕ} (hT : Module.finrank (ZMod 2)
      (LinearMap.ker (eaMultiGuessLinearMap F G (fun i ↦ B₀⁻¹.mulVec (w i)) w)) ≤ T) :
    ∃ res, eaRecover F G w T = some res := by
  classical
  have hEA := (isExtendedAffineEquiv_iff_linear_inner_outer_of_vecBoolDeg_le_two hF).mpr
    ⟨A₀, B₀, C₀, a, hA, hB, hG⟩
  have hdist : rankDist F = rankDist G := funext (hEA.rankDist_eq hF)
  let v : Fin s → Fin n → ZMod 2 := fun i ↦ B₀⁻¹.mulVec (w i)
  have hvw : ∀ i, B₀.mulVec (v i) = w i := fun i ↦ by
    change B₀.mulVec (B₀⁻¹.mulVec (w i)) = w i
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B₀ hB, Matrix.one_mulVec]
  have hrank : ∀ i, (linJacobian G (v i)).rank = (linJacobian F (w i)).rank := fun i ↦ by
    rw [linJacobian_rank_ea_eq hF hA hB hG (v i), hvw i]
  have hmatch : ∀ x, G x = (A₀⁻¹)⁻¹.mulVec (F (B₀.mulVec x)) +
      (deduceLinearMat F G (A₀⁻¹)⁻¹ B₀).mulVec x + deduceTranslation F G (A₀⁻¹)⁻¹ := fun x ↦ by
    rw [Matrix.nonsing_inv_nonsing_inv A₀ hA, deduceTranslation_eq_of_eq hG,
      deduceLinearMat_eq_of_eq hG]; exact hG x
  have hsome := eaRecoverFromGuess_isSome_of_mem hT
    (mem_eaMultiGuessSolutionSet_of_ea hF hA hB hG hvw) (isUnit_det_inv_of_isUnit_det hA) hB hmatch
  dsimp only [eaRecover]; simp only [hdist, ↓reduceIte]
  split_ifs with hne
  · exact Option.isSome_iff_exists.mp (Finset.mem_filter.mp hne.choose_spec).2.2
  · exact absurd ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hrank, hsome⟩⟩ hne

/-- Unconditional completeness at the full-space threshold $T \ge m^2 + n^2$. -/
theorem eaRecover_complete_full_threshold {n m s : ℕ} {F G : (Fin n → ZMod 2) → (Fin m → ZMod 2)}
    (hF : vecBoolDeg F ≤ 2) (hEA : IsExtendedAffineEquiv F G) (w : Fin s → Fin n → ZMod 2)
    {T : ℕ} (hT : m ^ 2 + n ^ 2 ≤ T) : ∃ res, eaRecover F G w T = some res := by
  obtain ⟨A₀, B₀, C₀, a, hA, hB, hG⟩ :=
    (isExtendedAffineEquiv_iff_linear_inner_outer_of_vecBoolDeg_le_two hF).mp hEA
  refine eaRecover_complete hF hA hB hG w ((Submodule.finrank_le _).trans ?_)
  rw [finrank_matrix_prod_matrix]; exact hT

/-- Exact cardinality of the rank-matched guess search space. -/
theorem card_matching_rank_guesses {n m s : ℕ}
    (F G : (Fin n → ZMod 2) → (Fin m → ZMod 2)) (w : Fin s → Fin n → ZMod 2) :
    #(Finset.univ.filter fun v : Fin s → Fin n → ZMod 2 ↦
        ∀ i, (linJacobian G (v i)).rank = (linJacobian F (w i)).rank) =
      ∏ i : Fin s, rankDist G (linJacobian F (w i)).rank := by
  classical
  let e : {v : Fin s → Fin n → ZMod 2 //
        ∀ i, (linJacobian G (v i)).rank = (linJacobian F (w i)).rank} ≃
      ((i : Fin s) → rankTable G (linJacobian F (w i)).rank) :=
    { toFun := fun v i ↦ ⟨v.1 i, (mem_rankTable_iff _ _ _).mpr (v.2 i)⟩
      invFun := fun f ↦ ⟨fun i ↦ (f i).1, fun i ↦ (mem_rankTable_iff _ _ _).mp (f i).2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_pi]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [Fintype.card_coe, rankDist_def]

end EARecoveryAlgorithm

section GoldQuadraticAPN

/-- Vectorial Boolean function $\mathbb{F}_2^n \to \mathbb{F}_2^n$ induced by the Gold power
map $x \mapsto x^{2^i + 1}$ on a finite field $K$ with $\mathbb{F}_2$-basis `𝒷`. -/
noncomputable def goldVecFun {n : ℕ} {K : Type*} [CommRing K] [Algebra (ZMod 2) K]
    (𝒷 : Module.Basis (Fin n) (ZMod 2) K) (i : ℕ) : (Fin n → ZMod 2) → (Fin n → ZMod 2) :=
  fun x ↦ 𝒷.equivFun ((𝒷.equivFun.symm x) ^ (2 ^ i + 1))

lemma goldVecFun_def {n : ℕ} {K : Type*} [CommRing K] [Algebra (ZMod 2) K]
    (𝒷 : Module.Basis (Fin n) (ZMod 2) K) (i : ℕ) (x : Fin n → ZMod 2) :
    goldVecFun 𝒷 i x = 𝒷.equivFun ((𝒷.equivFun.symm x) ^ (2 ^ i + 1)) := rfl

lemma equivFun_symm_goldVecFun {n : ℕ} {K : Type*} [CommRing K] [Algebra (ZMod 2) K]
    (𝒷 : Module.Basis (Fin n) (ZMod 2) K) (i : ℕ) (x : Fin n → ZMod 2) :
    𝒷.equivFun.symm (goldVecFun 𝒷 i x) = (𝒷.equivFun.symm x) ^ (2 ^ i + 1) :=
  𝒷.equivFun.symm_apply_apply _

@[simp]
lemma goldVecFun_zero {n : ℕ} {K : Type*} [CommRing K] [Algebra (ZMod 2) K]
    (𝒷 : Module.Basis (Fin n) (ZMod 2) K) (i : ℕ) : goldVecFun 𝒷 i 0 = 0 := by
  rw [goldVecFun_def, map_zero, zero_pow (Nat.succ_ne_zero _), map_zero]

private lemma basis_equivFun_symm_pow_two_pow {n : ℕ} {K : Type*} [CommRing K]
    [Algebra (ZMod 2) K] (𝒷 : Module.Basis (Fin n) (ZMod 2) K) (x : Fin n → ZMod 2) (k : ℕ) :
    (𝒷.equivFun.symm x) ^ (2 ^ k) = ∑ r : Fin n, algebraMap (ZMod 2) K (x r) * 𝒷 r ^ (2 ^ k) := by
  have hsum : 𝒷.equivFun.symm x = ∑ r : Fin n, algebraMap (ZMod 2) K (x r) * 𝒷 r := by
    rw [Module.Basis.equivFun_symm_apply]
    exact Finset.sum_congr rfl fun r _ ↦ Algebra.smul_def (x r) (𝒷 r)
  have hhom : (frobPowRingHom K k) (∑ r : Fin n, algebraMap (ZMod 2) K (x r) * 𝒷 r) =
      ∑ r : Fin n, algebraMap (ZMod 2) K (x r) * 𝒷 r ^ (2 ^ k) := by
    rw [map_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_mul, frobPowRingHom_apply, frobPowRingHom_apply]
    rcases zmod2_cases (x r) with hr0 | hr1
    · rw [hr0, map_zero, zero_pow (pow_ne_zero k (by decide))]
    · rw [hr1, map_one, one_pow]
  rw [hsum, ← frobPowRingHom_apply k _, hhom]

/-- Every Gold power function `goldVecFun 𝒷 i` has vectorial algebraic degree at most $2$. -/
theorem vecBoolDeg_goldVecFun_le_two {n : ℕ} {K : Type*} [CommRing K] [Algebra (ZMod 2) K]
    (𝒷 : Module.Basis (Fin n) (ZMod 2) K) (i : ℕ) : vecBoolDeg (goldVecFun 𝒷 i) ≤ 2 := by
  rw [vecBoolDeg_le_iff]; intro j
  let c : Fin n → Fin n → ZMod 2 := fun r t ↦ 𝒷.equivFun (𝒷 r ^ (2 ^ i) * 𝒷 t) j
  let Qpoly : MvPolynomial (Fin n) (ZMod 2) :=
    ∑ r : Fin n, ∑ t : Fin n, MvPolynomial.C (c r t) * (MvPolynomial.X r * MvPolynomial.X t)
  have hQ_eval : ∀ x : Fin n → ZMod 2, MvPolynomial.eval x Qpoly = goldVecFun 𝒷 i x j := fun x ↦ by
    have hpow : (𝒷.equivFun.symm x) ^ (2 ^ i + 1) =
        ∑ r : Fin n, ∑ t : Fin n, (x r * x t) • (𝒷 r ^ (2 ^ i) * 𝒷 t) := by
      rw [pow_add, pow_one, basis_equivFun_symm_pow_two_pow 𝒷 x i,
        show 𝒷.equivFun.symm x = ∑ t : Fin n, algebraMap (ZMod 2) K (x t) * 𝒷 t by
          rw [Module.Basis.equivFun_symm_apply]
          exact Finset.sum_congr rfl fun t _ ↦ Algebra.smul_def (x t) (𝒷 t), Finset.sum_mul]
      exact Finset.sum_congr rfl fun r _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by
          rw [Algebra.smul_def, map_mul]; ring
    have hcoord : goldVecFun 𝒷 i x j = ∑ r : Fin n, ∑ t : Fin n, c r t * (x r * x t) := by
      rw [goldVecFun_def, hpow, map_sum, Finset.sum_apply]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [map_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun t _ ↦ by rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [hcoord]; simp only [Qpoly, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
  rw [← (funext hQ_eval)]
  refine (boolDeg_eval_le Qpoly).trans (MvPolynomial.totalDegree_finsetSum_le fun r _ ↦
    MvPolynomial.totalDegree_finsetSum_le fun t _ ↦ (MvPolynomial.totalDegree_mul _ _).trans ?_)
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact (MvPolynomial.totalDegree_mul _ _).trans (by
    rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X])

private lemma pow_two_pow_gcd_eq_self {K : Type*} [CommMonoid K] (w : K) :
    ∀ s a b : ℕ, a + b ≤ s → w ^ (2 ^ a) = w → w ^ (2 ^ b) = w → w ^ (2 ^ Nat.gcd a b) = w
  | 0, a, b, hab, _, _ => by
    have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    subst ha0 hb0; simp
  | s + 1, a, b, hab, ha, hb => by
    by_cases ha0 : a = 0
    · subst ha0; simpa using hb
    · by_cases hb0 : b = 0
      · subst hb0; simpa using ha
      · rcases le_or_gt a b with hle | hlt
        · have hb' : w ^ (2 ^ (b - a)) = w := by
            conv_lhs => rw [← ha, ← pow_mul, ← pow_add, Nat.add_sub_of_le hle]
            exact hb
          rw [← Nat.gcd_sub_self_right hle]
          exact pow_two_pow_gcd_eq_self w s a (b - a) (by omega) ha hb'
        · have hle : b ≤ a := Nat.le_of_lt hlt
          have ha' : w ^ (2 ^ (a - b)) = w := by
            conv_lhs => rw [← hb, ← pow_mul, ← pow_add, Nat.add_sub_of_le hle]
            exact ha
          rw [← Nat.gcd_sub_self_left hle]
          exact pow_two_pow_gcd_eq_self w s (a - b) b (by omega) ha' hb

/-- Gold's theorem: over any finite field $K$ of cardinality $2^n$ ($n \ge 1$) with
$\mathbb{F}_2$-basis `𝒷`, if $\gcd(i, n) = 1$, then $x \mapsto x^{2^i + 1}$ is Almost Perfect
Nonlinear (APN). -/
theorem isAlmostPerfectNonlinear_goldVecFun {n : ℕ} {K : Type*} [Field K]
    [Algebra (ZMod 2) K] (𝒷 : Module.Basis (Fin n) (ZMod 2) K)
    {i : ℕ} (hn : 1 ≤ n) (hi : Nat.Coprime i n) :
    IsAlmostPerfectNonlinear (goldVecFun 𝒷 i) := by
  rw [isAlmostPerfectNonlinear_iff_polarizedDeriv_eq_zero_of_vecBoolDeg_le_two hn
    (vecBoolDeg_goldVecFun_le_two 𝒷 i)]
  let _ : Fintype K := Fintype.ofEquiv (Fin n → ZMod 2) 𝒷.equivFun.symm.toEquiv
  have hcardK : Fintype.card K = 2 ^ n := by
    rw [Fintype.card_congr 𝒷.equivFun.toEquiv, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hchar2 : ∀ z : K, z + z = 0 := fun z ↦ by
    have h2 : (2 : K) = 0 := by
      rw [← one_add_one_eq_two, ← map_one (algebraMap (ZMod 2) K), ← map_add,
        show (1 + 1 : ZMod 2) = 0 by decide, map_zero]
    rw [show z + z = (2 : K) * z by ring, h2, zero_mul]
  intro a ha x hx
  let u : K := 𝒷.equivFun.symm x
  let v : K := 𝒷.equivFun.symm a
  have hv0 : v ≠ 0 := fun hv ↦ ha (𝒷.equivFun.symm.injective (by rwa [map_zero]))
  have hpd_K : (u + v) ^ (2 ^ i + 1) + u ^ (2 ^ i + 1) + v ^ (2 ^ i + 1) = 0 := by
    have h1 := congrArg 𝒷.equivFun.symm hx
    rwa [polarizedDeriv_def, goldVecFun_zero, add_zero, map_add, map_add, map_zero,
      equivFun_symm_goldVecFun, equivFun_symm_goldVecFun, equivFun_symm_goldVecFun,
      map_add] at h1
  have hfrobenius : (u + v) ^ (2 ^ i) = u ^ (2 ^ i) + v ^ (2 ^ i) := by
    rw [← frobPowRingHom_apply i (u + v), map_add, frobPowRingHom_apply, frobPowRingHom_apply]
  have hcross : u ^ (2 ^ i) * v + v ^ (2 ^ i) * u = 0 := by
    have hsplit : (u + v) ^ (2 ^ i + 1) + u ^ (2 ^ i + 1) + v ^ (2 ^ i + 1) =
        (u ^ (2 ^ i) * u + u ^ (2 ^ i) * u) + (v ^ (2 ^ i) * v + v ^ (2 ^ i) * v) +
          (u ^ (2 ^ i) * v + v ^ (2 ^ i) * u) := by
      rw [pow_add, pow_one, pow_add u, pow_one, pow_add v, pow_one, hfrobenius]; ring
    rwa [hsplit, hchar2, hchar2, zero_add, zero_add] at hpd_K
  have hcross_eq : u ^ (2 ^ i) * v = v ^ (2 ^ i) * u := by
    have hadd := congrArg (· + v ^ (2 ^ i) * u) hcross
    rwa [zero_add, add_assoc, hchar2, add_zero] at hadd
  let w : K := u / v
  have hwi : w ^ (2 ^ i) = w := by
    have hvp : v ^ (2 ^ i) ≠ 0 := pow_ne_zero _ hv0
    dsimp only [w]; rw [div_pow, ← mul_div_mul_right _ _ hv0, hcross_eq, mul_div_mul_left _ _ hvp]
  have hwn : w ^ (2 ^ n) = w := by rw [← hcardK]; exact FiniteField.pow_card w
  have hw2 : w ^ 2 = w := by
    have hg := pow_two_pow_gcd_eq_self w (i + n) i n le_rfl hwi hwn
    rwa [hi.gcd_eq_one, pow_one] at hg
  have hw01 : w = 0 ∨ w = 1 := by
    have hmul : w * (w - 1) = 0 := by rw [mul_sub, mul_one, ← sq, hw2, sub_self]
    exact (mul_eq_zero.mp hmul).imp id sub_eq_zero.mp
  rcases hw01 with hw0 | hw1
  · exact Or.inl (𝒷.equivFun.symm.injective (by
      rw [map_zero]; exact (div_eq_zero_iff.mp hw0).resolve_right hv0))
  · exact Or.inr (𝒷.equivFun.symm.injective ((div_eq_one_iff_eq hv0).mp hw1))

/-- Nonzero Jacobian ranks of Gold quadratic APN functions: for $1 \le n$ and $\gcd(i, n) = 1$,
every nonzero $x \in \mathbb{F}_2^n$ satisfies $\mathrm{rank}(J_{\mathrm{lin}} F(x)) = n - 1$. -/
theorem rank_linJacobian_goldVecFun_eq {n : ℕ} {K : Type*} [Field K] [Algebra (ZMod 2) K]
    (𝒷 : Module.Basis (Fin n) (ZMod 2) K) {i : ℕ} (hn : 1 ≤ n) (hi : Nat.Coprime i n)
    {x : Fin n → ZMod 2} (hx : x ≠ 0) :
    (linJacobian (goldVecFun 𝒷 i) x).rank = n - 1 :=
  (isAlmostPerfectNonlinear_iff_forall_ne_zero_rank_linJacobian_eq hn
    (vecBoolDeg_goldVecFun_le_two 𝒷 i)).mp (isAlmostPerfectNonlinear_goldVecFun 𝒷 hn hi) x hx

end GoldQuadraticAPN

end Papers.arxiv_2103_00078
