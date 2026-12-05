module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mustapha Raïs, "Discriminants et sommes de
   carr\'es", arXiv:2107.08081, https://arxiv.org/abs/2107.08081. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_08081.JacobianDiscriminant
public import Papers.arxiv_2107_08081.OrthogonalPair
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Vandermonde
import Papers.arxiv_2107_08081.CommutingOperators

/-!
# Split Orthogonal Pair $(\mathfrak{so}(p, p), \mathfrak{so}(p) \times \mathfrak{so}(p))$

This file formalizes the split orthogonal specialization $q = p$,
$(\mathfrak{so}(p, p), \mathfrak{so}(p) \times \mathfrak{so}(p))$, across §2.3.3 (lines 1007–1041),
§2.4, §2.6.3 (lines 1255–1323), and §2.9.3 (lines 1520–1553) of Mustapha Raïs,
*Discriminants et sommes de carrés* (`arXiv:2107.08081v1`), including the localized root-vector
counterexample and sharp repair for `main.tex:1284-1294`. All proofs use only standard Lean axioms.

## Main declarations

* `splitOrthCartan`, `splitOrthDiagMap`, `splitOrthCentralizerK_eq_bot`: maximal-rank Cartan
  subspace $\mathfrak{a} \simeq \mathbb{R}^p$ ($\mathfrak{m} = 0$).
* `splitRootMinus`, `splitRootPlus`, `so22_claimed_rootVectors_not_mem_rootSpace`,
  `splitRootVecMinusPos`, `splitRootVecMinusNeg`, `splitRootVecPlusPos`, `splitRootVecPlusNeg`,
  `splitOrth_rootSpaces_and_multiplicity`, `splitOrth_roots_eq`, `splitOrth_pRootSpaces_eq`:
  restricted roots, localized counterexample and sharp repair for `main.tex:1284-1294`, $\mu = 1$.
* `splitOrth_charpoly_opF`, `splitOrth_charpoly_opG`, `splitOrth_charpoly_ad`,
  `splitOrth_discriminant_diag_and_det_opG`, `lieCharCoeff`, `splitOrth_discriminant_eq_lieDiscr`:
  characteristic polynomials, $D(x) = \det g(x)$, and Lie algebra discriminant $a_{m - p}$.
* `exists_orthogonal_svd`, `splitOrthInvariantFun`, `eval_jacPoly_splitOrthCartanPoly_sq`,
  `splitOrth_gradWedgeNormSq_eq_discriminant`: real SVD, §2.9.3 invariants $P_1, \ldots, P_p$,
  squared Jacobian, and $\|\nabla P_1(X) \wedge \cdots \wedge \nabla P_p(X)\|^2 = D(X)$.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_08081

open Module
open scoped InnerProductSpace Matrix RealInnerProductSpace

/-! ### §2.3.3 & §2.4 Diagonal Cartan subspace and maximal-rank property -/

/-- Diagonal Cartan subspace `𝔞 ⊆ p` of `(soPQPair p p)` (`main.tex:1012-1018, 1256-1258`). -/
abbrev splitOrthCartan (p : ℕ) : Submodule ℝ (soPQPair p p).p := soPQCartan (le_rfl : p ≤ p)

/-- Diagonal embedding `(Fin p → ℝ) →ₗ[ℝ] (soPQPair p p).p`. -/
abbrev splitOrthDiagMap (p : ℕ) : (Fin p → ℝ) →ₗ[ℝ] (soPQPair p p).p :=
  soPQDiagMap (le_rfl : p ≤ p)

@[simp] theorem soPQDiagB_self_eq_diagonal {p : ℕ} (x : Fin p → ℝ) :
    soPQDiagB (le_rfl : p ≤ p) x = Matrix.diagonal x := by
  ext i j; by_cases h : i = j
  · subst h; simp [soPQDiagB_apply]
  · simp [soPQDiagB_apply, h, Fin.val_ne_of_ne h]

theorem splitOrthDiagMap_mat {p : ℕ} (x : Fin p → ℝ) :
    (splitOrthDiagMap p x).1.mat =
      Matrix.fromBlocks 0 (Matrix.diagonal x) (Matrix.diagonal x) 0 := by
  simp [splitOrthDiagMap, soPQDiagMap_mat, Matrix.diagonal_transpose]

theorem isCartanSubspace_splitOrthCartan (p : ℕ) :
    (soPQPair p p).IsCartanSubspace (splitOrthCartan p) := isCartanSubspace_soPQCartan le_rfl
theorem finrank_splitOrthCartan (p : ℕ) : Module.finrank ℝ (splitOrthCartan p) = p :=
  finrank_soPQCartan le_rfl

/-- §2.4 (`main.tex:1074-1076`): `(so(p, p), so(p) × so(p))` has maximal rank (`𝔪 = 0`). -/
theorem splitOrthCentralizerK_eq_bot (p : ℕ) :
    (soPQPair p p).centralizerK (splitOrthCartan p) = ⊥ :=
  (soPQCentralizerK_eq_bot_iff le_rfl).mpr (by omega)
theorem finrank_splitOrthRootSpace_zero (p : ℕ) :
    Module.finrank ℝ ((soPQPair p p).rootSpace (splitOrthCartan p) 0) = p := by
  rw [(soPQPair p p).finrank_rootSpace_zero (isCartanSubspace_splitOrthCartan p),
    splitOrthCentralizerK_eq_bot, finrank_bot, zero_add, finrank_splitOrthCartan]

private lemma fromBlocks_sub {m n α : Type*} [AddCommGroup α] (A₁ A₂ : Matrix m m α)
    (B₁ B₂ : Matrix m n α) (C₁ C₂ : Matrix n m α) (D₁ D₂ : Matrix n n α) :
    Matrix.fromBlocks A₁ B₁ C₁ D₁ - Matrix.fromBlocks A₂ B₂ C₂ D₂ =
      Matrix.fromBlocks (A₁ - A₂) (B₁ - B₂) (C₁ - C₂) (D₁ - D₂) := by
  simp [sub_eq_add_neg, Matrix.fromBlocks_neg, Matrix.fromBlocks_add]

/-! ### §2.6.3 Root linear forms, localized counterexample, repaired root spaces,
and multiplicities -/

/-- Symmetric matrix half-unit `E'_{ij} = (1 / 2) (E_{ij} + E_{ji})` (`main.tex:1269`). -/
def symmHalfUnit {p : ℕ} (i j : Fin p) : Matrix (Fin p) (Fin p) ℝ :=
  (1 / 2 : ℝ) • (Matrix.single i j 1 + Matrix.single j i 1)
/-- Skew-symmetric matrix half-unit `E''_{ij} = (1 / 2) (E_{ij} - E_{ji})` (`main.tex:1269`). -/
def skewHalfUnit {p : ℕ} (i j : Fin p) : Matrix (Fin p) (Fin p) ℝ :=
  (1 / 2 : ℝ) • (Matrix.single i j 1 - Matrix.single j i 1)

@[simp] theorem symmHalfUnit_transpose {p : ℕ} (i j : Fin p) :
    (symmHalfUnit i j)ᵀ = symmHalfUnit i j := by
  ext r s; simp only [symmHalfUnit, Matrix.transpose_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.single, Matrix.of_apply, smul_eq_mul, and_comm]; split_ifs <;> ring

@[simp]
theorem skewHalfUnit_transpose {p : ℕ} (i j : Fin p) :
    (skewHalfUnit i j)ᵀ = -skewHalfUnit i j := by
  ext r s; simp only [skewHalfUnit, Matrix.transpose_apply, Matrix.neg_apply, Matrix.smul_apply,
    Matrix.sub_apply, Matrix.single, Matrix.of_apply, smul_eq_mul, and_comm]; split_ifs <;> ring

private lemma diagonal_comm_symmHalfUnit {p : ℕ} (x : Fin p → ℝ) (i j : Fin p) :
    Matrix.diagonal x * symmHalfUnit i j - symmHalfUnit i j * Matrix.diagonal x =
      (x i - x j) • skewHalfUnit i j := by
  ext r s; simp only [symmHalfUnit, skewHalfUnit, Matrix.sub_apply, Matrix.diagonal_mul,
    Matrix.mul_diagonal, Matrix.smul_apply, Matrix.add_apply, Matrix.single, Matrix.of_apply,
    smul_eq_mul]
  by_cases h1 : i = r ∧ j = s <;> by_cases h2 : j = r ∧ i = s
  · rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨rfl, _⟩; ring
  · rcases h1 with ⟨rfl, rfl⟩; simp [h2]; ring
  · rcases h2 with ⟨rfl, rfl⟩; simp [h1]; ring
  · simp [h1, h2]

private lemma diagonal_comm_skewHalfUnit {p : ℕ} (x : Fin p → ℝ) (i j : Fin p) :
    Matrix.diagonal x * skewHalfUnit i j - skewHalfUnit i j * Matrix.diagonal x =
      (x i - x j) • symmHalfUnit i j := by
  ext r s; simp only [symmHalfUnit, skewHalfUnit, Matrix.sub_apply, Matrix.diagonal_mul,
    Matrix.mul_diagonal, Matrix.smul_apply, Matrix.add_apply, Matrix.single, Matrix.of_apply,
    smul_eq_mul]
  by_cases h1 : i = r ∧ j = s <;> by_cases h2 : j = r ∧ i = s
  · rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨rfl, _⟩; ring
  · rcases h1 with ⟨rfl, rfl⟩; simp [h2]; ring
  · rcases h2 with ⟨rfl, rfl⟩; simp [h1]; ring
  · simp [h1, h2]

private lemma diagonal_anticomm_skewHalfUnit {p : ℕ} (x : Fin p → ℝ) (i j : Fin p) :
    Matrix.diagonal x * skewHalfUnit i j + skewHalfUnit i j * Matrix.diagonal x =
      (x i + x j) • skewHalfUnit i j := by
  ext r s; simp only [skewHalfUnit, Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_mul,
    Matrix.mul_diagonal, Matrix.smul_apply, Matrix.single, Matrix.of_apply, smul_eq_mul]
  by_cases h1 : i = r ∧ j = s <;> by_cases h2 : j = r ∧ i = s
  · rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨rfl, _⟩; ring
  · rcases h1 with ⟨rfl, rfl⟩; simp [h2]; ring
  · rcases h2 with ⟨rfl, rfl⟩; simp [h1]; ring
  · simp [h1, h2]

/-- Root linear form `λ_{ij}(diag x) = x_i - x_j` on `splitOrthCartan p` (`main.tex:1264`). -/
def splitRootMinus {p : ℕ} (i j : Fin p) : Module.Dual ℝ (splitOrthCartan p) where
  toFun u := u.1.1.mat (Sum.inl i) (Sum.inr i) - u.1.1.mat (Sum.inl j) (Sum.inr j)
  map_add' _ _ := by simp [sub_add_sub_comm]
  map_smul' _ _ := by simp [mul_sub]

/-- Root linear form `λ'_{ij}(diag x) = x_i + x_j` on `splitOrthCartan p` (`main.tex:1265`). -/
def splitRootPlus {p : ℕ} (i j : Fin p) : Module.Dual ℝ (splitOrthCartan p) where
  toFun u := u.1.1.mat (Sum.inl i) (Sum.inr i) + u.1.1.mat (Sum.inl j) (Sum.inr j)
  map_add' _ _ := by simp [add_add_add_comm]
  map_smul' _ _ := by simp [mul_add]

theorem exists_mkSplitCartan {p : ℕ} (u : splitOrthCartan p) :
    ∃ x : Fin p → ℝ, u = ⟨splitOrthDiagMap p x, ⟨x, rfl⟩⟩ := by
  obtain ⟨_, ⟨x, rfl⟩⟩ := u
  exact ⟨x, rfl⟩

@[simp]
theorem splitRootMinus_diag {p : ℕ} (i j : Fin p) (x : Fin p → ℝ) :
    splitRootMinus i j ⟨splitOrthDiagMap p x, ⟨x, rfl⟩⟩ = x i - x j := by
  simp [splitRootMinus]

@[simp]
theorem splitRootPlus_diag {p : ℕ} (i j : Fin p) (x : Fin p → ℝ) :
    splitRootPlus i j ⟨splitOrthDiagMap p x, ⟨x, rfl⟩⟩ = x i + x j := by
  simp [splitRootPlus]

/-- Root vector spanning `g_{λ_{ij}}` (`main.tex:1274-1278`). -/
def splitRootVecMinusPos {p : ℕ} (i j : Fin p) : SoPQ p p :=
  ⟨Matrix.fromBlocks (skewHalfUnit i j) (symmHalfUnit i j) (symmHalfUnit i j) (skewHalfUnit i j),
    (mem_soPQ_fromBlocks_iff _ _ _ _).mpr
      ⟨skewHalfUnit_transpose i j, (symmHalfUnit_transpose i j).symm, skewHalfUnit_transpose i j⟩⟩

/-- Root vector spanning `g_{-λ_{ij}}` (`main.tex:1279-1283`). -/
def splitRootVecMinusNeg {p : ℕ} (i j : Fin p) : SoPQ p p :=
  ⟨Matrix.fromBlocks (skewHalfUnit i j) (-symmHalfUnit i j) (-symmHalfUnit i j) (skewHalfUnit i j),
    (mem_soPQ_fromBlocks_iff _ _ _ _).mpr ⟨skewHalfUnit_transpose i j,
      by rw [Matrix.transpose_neg, symmHalfUnit_transpose], skewHalfUnit_transpose i j⟩⟩

/-- Literal matrix printed in `main.tex:1284-1288` for `g_{λ'_{01}}` at `p = 2`. -/
def so22ClaimedPlusVec : SoPQ 2 2 :=
  ⟨Matrix.fromBlocks (skewHalfUnit 0 1) (symmHalfUnit 0 1) (symmHalfUnit 0 1) (-skewHalfUnit 0 1),
    (mem_soPQ_fromBlocks_iff _ _ _ _).mpr ⟨skewHalfUnit_transpose 0 1,
      (symmHalfUnit_transpose 0 1).symm,
      by rw [Matrix.transpose_neg, skewHalfUnit_transpose, neg_neg]⟩⟩

/-- Literal matrix printed in `main.tex:1289-1293` for `g_{-λ'_{01}}` at `p = 2`. -/
def so22ClaimedMinusVec : SoPQ 2 2 :=
  ⟨Matrix.fromBlocks (skewHalfUnit 0 1) (-symmHalfUnit 0 1) (-symmHalfUnit 0 1) (-skewHalfUnit 0 1),
    (mem_soPQ_fromBlocks_iff _ _ _ _).mpr ⟨skewHalfUnit_transpose 0 1,
      by rw [Matrix.transpose_neg, symmHalfUnit_transpose],
      by rw [Matrix.transpose_neg, skewHalfUnit_transpose, neg_neg]⟩⟩

/-- **Localized Counterexample (`main.tex:1284-1294`)**: the literal matrices
`fromBlocks E''_{01} (±E'_{01}) (±E'_{01}) (-E''_{01})` in `so(2, 2)` do NOT lie in the root
spaces `g_{±λ'_{01}}` (`λ'_{01}(diag(1, 2)) = 3`), because `[diag(1, 2), ·]` multiplies their
top-left block by `1 - 2 = -1` instead of `±(1 + 2) = ±3`. -/
theorem so22_claimed_rootVectors_not_mem_rootSpace :
    so22ClaimedPlusVec ∉ (soPQPair 2 2).rootSpace (splitOrthCartan 2) (splitRootPlus 0 1) ∧
    so22ClaimedMinusVec ∉ (soPQPair 2 2).rootSpace (splitOrthCartan 2) (-splitRootPlus 0 1) := by
  let x : Fin 2 → ℝ := ![1, 2]
  let u : splitOrthCartan 2 := ⟨splitOrthDiagMap 2 x, ⟨x, rfl⟩⟩
  refine ⟨fun hmem ↦ ?_, fun hmem ↦ ?_⟩
  · have h := congrFun (congrFun (congrArg SoPQ.mat
      (((soPQPair 2 2).mem_rootSpace_iff _ _).mp hmem u)) (Sum.inl 0)) (Sum.inl 1)
    rw [SoPQ.mat_lie, SoPQ.mat_smul] at h
    simp only [u, splitRootPlus_diag, splitOrthDiagMap_mat,
      so22ClaimedPlusVec, SoPQ.mat_subtype_mk, Matrix.fromBlocks_multiply, fromBlocks_sub,
      Matrix.fromBlocks_smul] at h
    simp [x, symmHalfUnit, skewHalfUnit, Matrix.single] at h; norm_num at h
  · have h := congrFun (congrFun (congrArg SoPQ.mat
      (((soPQPair 2 2).mem_rootSpace_iff _ _).mp hmem u)) (Sum.inl 0)) (Sum.inl 1)
    rw [SoPQ.mat_lie, SoPQ.mat_smul] at h
    simp only [u, LinearMap.neg_apply, splitRootPlus_diag,
      splitOrthDiagMap_mat, so22ClaimedMinusVec, SoPQ.mat_subtype_mk, Matrix.fromBlocks_multiply,
      fromBlocks_sub, Matrix.fromBlocks_smul] at h
    simp [x, symmHalfUnit, skewHalfUnit, Matrix.single] at h; norm_num at h

/-- **Sharp Repaired Root Vector** spanning `g_{λ'_{ij}}` (`main.tex:1284-1288` repaired):
`fromBlocks E''_{ij} (-E''_{ij}) E''_{ij} (-E''_{ij})`. -/
def splitRootVecPlusPos {p : ℕ} (i j : Fin p) : SoPQ p p :=
  ⟨Matrix.fromBlocks (skewHalfUnit i j) (-skewHalfUnit i j) (skewHalfUnit i j) (-skewHalfUnit i j),
    (mem_soPQ_fromBlocks_iff _ _ _ _).mpr ⟨skewHalfUnit_transpose i j,
      by rw [Matrix.transpose_neg, skewHalfUnit_transpose, neg_neg],
      by rw [Matrix.transpose_neg, skewHalfUnit_transpose, neg_neg]⟩⟩

/-- **Sharp Repaired Root Vector** spanning `g_{-λ'_{ij}}` (`main.tex:1289-1293` repaired):
`fromBlocks E''_{ij} E''_{ij} (-E''_{ij}) (-E''_{ij})`. -/
def splitRootVecPlusNeg {p : ℕ} (i j : Fin p) : SoPQ p p :=
  ⟨Matrix.fromBlocks (skewHalfUnit i j) (skewHalfUnit i j) (-skewHalfUnit i j) (-skewHalfUnit i j),
    (mem_soPQ_fromBlocks_iff _ _ _ _).mpr ⟨skewHalfUnit_transpose i j,
      (skewHalfUnit_transpose i j).symm,
      by rw [Matrix.transpose_neg, skewHalfUnit_transpose, neg_neg]⟩⟩

private lemma splitRoot_diag_anticomm_blocks {p : ℕ} {D K : Matrix (Fin p) (Fin p) ℝ} {c : ℝ}
    (h : D * K + K * D = c • K) :
    (D * K - -(K * D) = c • K ∧ -(D * K) - K * D = c • -K) ∧
    (-(D * K) - K * D = (-c) • K ∧ D * K - -(K * D) = (-c) • -K) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    (apply Matrix.ext; intro r s; have e := congrFun (congrFun h r) s
     simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
       smul_eq_mul] at e ⊢; linarith)

theorem splitRootVec_mem_rootSpaces {p : ℕ} (i j : Fin p) :
    splitRootVecMinusPos i j ∈
      (soPQPair p p).rootSpace (splitOrthCartan p) (splitRootMinus i j) ∧
    splitRootVecMinusNeg i j ∈
      (soPQPair p p).rootSpace (splitOrthCartan p) (-splitRootMinus i j) ∧
    splitRootVecPlusPos i j ∈
      (soPQPair p p).rootSpace (splitOrthCartan p) (splitRootPlus i j) ∧
    splitRootVecPlusNeg i j ∈
      (soPQPair p p).rootSpace (splitOrthCartan p) (-splitRootPlus i j) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [(soPQPair p p).mem_rootSpace_iff]; intro u; obtain ⟨x, rfl⟩ := exists_mkSplitCartan u
    apply SoPQ.ext; rw [splitRootMinus_diag, SoPQ.mat_lie, SoPQ.mat_smul]
    simp only [splitOrthDiagMap_mat, splitRootVecMinusPos, SoPQ.mat_subtype_mk,
      Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
      fromBlocks_sub, Matrix.fromBlocks_smul, Matrix.fromBlocks_inj]
    exact ⟨diagonal_comm_symmHalfUnit x i j, diagonal_comm_skewHalfUnit x i j,
      diagonal_comm_skewHalfUnit x i j, diagonal_comm_symmHalfUnit x i j⟩
  · rw [(soPQPair p p).mem_rootSpace_iff]; intro u; obtain ⟨x, rfl⟩ := exists_mkSplitCartan u
    apply SoPQ.ext; rw [LinearMap.neg_apply, splitRootMinus_diag, SoPQ.mat_lie, SoPQ.mat_smul]
    simp only [splitOrthDiagMap_mat, splitRootVecMinusNeg, SoPQ.mat_subtype_mk,
      Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
      Matrix.mul_neg, Matrix.neg_mul, neg_zero, fromBlocks_sub, Matrix.fromBlocks_smul,
      Matrix.fromBlocks_inj]
    have h1 := diagonal_comm_symmHalfUnit x i j; have h2 := diagonal_comm_skewHalfUnit x i j
    refine ⟨?_, ?_, ?_, ?_⟩ <;> {
      apply Matrix.ext; intro r s
      have e1 := congrFun (congrFun h1 r) s; have e2 := congrFun (congrFun h2 r) s
      simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
        smul_eq_mul] at e1 e2 ⊢; linarith }
  · rw [(soPQPair p p).mem_rootSpace_iff]; intro u; obtain ⟨x, rfl⟩ := exists_mkSplitCartan u
    apply SoPQ.ext; rw [splitRootPlus_diag, SoPQ.mat_lie, SoPQ.mat_smul]
    simp only [splitOrthDiagMap_mat, splitRootVecPlusPos, SoPQ.mat_subtype_mk,
      Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
      Matrix.mul_neg, Matrix.neg_mul, neg_zero, fromBlocks_sub, Matrix.fromBlocks_smul,
      Matrix.fromBlocks_inj]
    have ha := (splitRoot_diag_anticomm_blocks (diagonal_anticomm_skewHalfUnit x i j)).1
    exact ⟨ha.1, ha.2, ha.1, ha.2⟩
  · rw [(soPQPair p p).mem_rootSpace_iff]; intro u; obtain ⟨x, rfl⟩ := exists_mkSplitCartan u
    apply SoPQ.ext; rw [LinearMap.neg_apply, splitRootPlus_diag, SoPQ.mat_lie, SoPQ.mat_smul]
    simp only [splitOrthDiagMap_mat, splitRootVecPlusNeg, SoPQ.mat_subtype_mk,
      Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
      Matrix.mul_neg, Matrix.neg_mul, neg_zero, fromBlocks_sub, Matrix.fromBlocks_smul,
      Matrix.fromBlocks_inj]
    have ha := (splitRoot_diag_anticomm_blocks (diagonal_anticomm_skewHalfUnit x i j)).2
    exact ⟨ha.1, ha.1, ha.2, ha.2⟩

private lemma skewHalfUnit_ne_zero {p : ℕ} {i j : Fin p} (hij : i ≠ j) :
    skewHalfUnit i j ≠ 0 := fun h0 ↦ by
  have h := congrFun (congrFun h0 i) j; simp [skewHalfUnit, Matrix.single, hij] at h

private lemma symmHalfUnit_ne_zero {p : ℕ} {i j : Fin p} (hij : i ≠ j) :
    symmHalfUnit i j ≠ 0 := fun h0 ↦ by
  have h := congrFun (congrFun h0 i) j; simp [symmHalfUnit, Matrix.single, hij] at h

private lemma toBlocks₁₁_eq_zero_of_soPQ_eq_zero {p : ℕ} {A B C D : Matrix (Fin p) (Fin p) ℝ}
    {X : SoPQ p p} (hX : X.mat = Matrix.fromBlocks A B C D) (h0 : X = 0) : A = 0 := by
  have hm := congrArg (fun Y : SoPQ p p ↦ Y.mat.toBlocks₁₁) h0
  rw [hX, SoPQ.mat_zero, Matrix.toBlocks_fromBlocks₁₁] at hm
  exact hm.trans (Matrix.ext fun _ _ ↦ rfl)

theorem splitRootVec_ne_zero {p : ℕ} {i j : Fin p} (hij : i ≠ j) :
    splitRootVecMinusPos i j ≠ 0 ∧ splitRootVecMinusNeg i j ≠ 0 ∧
      splitRootVecPlusPos i j ≠ 0 ∧ splitRootVecPlusNeg i j ≠ 0 :=
  have hk := skewHalfUnit_ne_zero hij
  ⟨fun h ↦ hk (toBlocks₁₁_eq_zero_of_soPQ_eq_zero (SoPQ.mat_subtype_mk _ _) h),
   fun h ↦ hk (toBlocks₁₁_eq_zero_of_soPQ_eq_zero (SoPQ.mat_subtype_mk _ _) h),
   fun h ↦ hk (toBlocks₁₁_eq_zero_of_soPQ_eq_zero (SoPQ.mat_subtype_mk _ _) h),
   fun h ↦ hk (toBlocks₁₁_eq_zero_of_soPQ_eq_zero (SoPQ.mat_subtype_mk _ _) h)⟩

/-- Index set of the `4 * C(p, 2)` restricted roots of `so(p, p)`: `(kind, (i, j))` with
`kind : Fin 4` (`0 => λ_{ij}`, `1 => -λ_{ij}`, `2 => λ'_{ij}`, `3 => -λ'_{ij}`) and `i < j`. -/
def splitRootParamFinset (p : ℕ) : Finset (Fin 4 × (Fin p × Fin p)) :=
  (Finset.univ : Finset (Fin 4)) ×ˢ
    (((Finset.univ ×ˢ Finset.univ) : Finset (Fin p × Fin p)).filter fun q ↦ q.1 < q.2)

/-- Parameterized family of the `4 * C(p, 2)` restricted root forms of `so(p, p)`. -/
def splitRootFormOfParam {p : ℕ} :
    Fin 4 × (Fin p × Fin p) → Module.Dual ℝ (splitOrthCartan p)
  | (0, (i, j)) => splitRootMinus i j
  | (1, (i, j)) => -splitRootMinus i j
  | (2, (i, j)) => splitRootPlus i j
  | (3, (i, j)) => -splitRootPlus i j

/-- Parameterized family of nonzero root vectors corresponding to `splitRootFormOfParam`. -/
def splitRootVecOfParam {p : ℕ} : Fin 4 × (Fin p × Fin p) → SoPQ p p
  | (0, (i, j)) => splitRootVecMinusPos i j
  | (1, (i, j)) => splitRootVecMinusNeg i j
  | (2, (i, j)) => splitRootVecPlusPos i j
  | (3, (i, j)) => splitRootVecPlusNeg i j

private lemma splitRootFormOfParam_Signs {p : ℕ} (k : Fin 4) (i j : Fin p) :
    ∃ s₁ s₂ : ℝ, (s₁ = 1 ∨ s₁ = -1) ∧ (s₂ = 1 ∨ s₂ = -1) ∧
      (∀ x : Fin p → ℝ,
        splitRootFormOfParam (k, (i, j)) ⟨splitOrthDiagMap p x, ⟨x, rfl⟩⟩ =
          s₁ * x i + s₂ * x j) ∧
      ((k = 0 ∧ s₁ = 1 ∧ s₂ = -1) ∨ (k = 1 ∧ s₁ = -1 ∧ s₂ = 1) ∨
       (k = 2 ∧ s₁ = 1 ∧ s₂ = 1) ∨ (k = 3 ∧ s₁ = -1 ∧ s₂ = -1)) := by
  fin_cases k
  · exact ⟨1, -1, Or.inl rfl, Or.inr rfl, fun x ↦ by simp [splitRootFormOfParam]; ring,
      Or.inl ⟨rfl, rfl, rfl⟩⟩
  · exact ⟨-1, 1, Or.inr rfl, Or.inl rfl, fun x ↦ by simp [splitRootFormOfParam]; ring,
      Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
  · exact ⟨1, 1, Or.inl rfl, Or.inl rfl, fun x ↦ by simp [splitRootFormOfParam],
      Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))⟩
  · exact ⟨-1, -1, Or.inr rfl, Or.inr rfl, fun x ↦ by simp [splitRootFormOfParam]; ring,
      Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))⟩

theorem splitRootFormOfParam_ne_zero {p : ℕ} {idx : Fin 4 × (Fin p × Fin p)}
    (hmem : idx ∈ splitRootParamFinset p) :
    splitRootFormOfParam idx ≠ 0 := by
  rcases idx with ⟨k, ⟨i, j⟩⟩
  have hij : i < j := (Finset.mem_filter.mp (Finset.mem_product.mp hmem).2).2
  obtain ⟨s₁, s₂, hs₁, _, heval, _⟩ := splitRootFormOfParam_Signs k i j
  intro h0
  have h1 := LinearMap.congr_fun h0 ⟨splitOrthDiagMap p (Pi.single i (1 : ℝ)), ⟨_, rfl⟩⟩
  rw [heval, LinearMap.zero_apply] at h1
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne hij.ne.symm, mul_one, mul_zero, add_zero] at h1
  rcases hs₁ with rfl | rfl <;> norm_num at h1

theorem splitRootFormOfParam_injOn (p : ℕ) :
    Set.InjOn (splitRootFormOfParam (p := p)) (splitRootParamFinset p) := by
  rintro ⟨k₁, ⟨i₁, j₁⟩⟩ h₁ ⟨k₂, ⟨i₂, j₂⟩⟩ h₂ heq
  have hij₁ : i₁ < j₁ := (Finset.mem_filter.mp (Finset.mem_product.mp h₁).2).2
  have hij₂ : i₂ < j₂ := (Finset.mem_filter.mp (Finset.mem_product.mp h₂).2).2
  obtain ⟨a₁, b₁, ha₁, hb₁, hev₁, hk₁⟩ := splitRootFormOfParam_Signs k₁ i₁ j₁
  obtain ⟨a₂, b₂, ha₂, hb₂, hev₂, hk₂⟩ := splitRootFormOfParam_Signs k₂ i₂ j₂
  have hval (x : Fin p → ℝ) : a₁ * x i₁ + b₁ * x j₁ = a₂ * x i₂ + b₂ * x j₂ := by
    have := LinearMap.congr_fun heq ⟨splitOrthDiagMap p x, ⟨x, rfl⟩⟩; rwa [hev₁, hev₂] at this
  have hnz_aux {a b : ℝ} {u v : Fin p} (huv : u < v) (ha : a = 1 ∨ a = -1)
      (hb : b = 1 ∨ b = -1) (r : Fin p) :
      a * (Pi.single r (1 : ℝ) : Fin p → ℝ) u + b * (Pi.single r (1 : ℝ) : Fin p → ℝ) v ≠ 0 ↔
        r = u ∨ r = v := by
    by_cases hr1 : r = u
    · subst hr1; simp only [Pi.single_eq_same, Pi.single_eq_of_ne huv.ne.symm, true_or, iff_true]
      rcases ha with rfl | rfl <;> norm_num
    · by_cases hr2 : r = v
      · subst hr2; simp only [Pi.single_eq_of_ne huv.ne, Pi.single_eq_same, or_true, iff_true]
        rcases hb with rfl | rfl <;> norm_num
      · simp [hr1, hr2]
  have hsupp (r : Fin p) : r = i₁ ∨ r = j₁ ↔ r = i₂ ∨ r = j₂ := by
    rw [← hnz_aux hij₁ ha₁ hb₁ r, hval (Pi.single r (1 : ℝ)), hnz_aux hij₂ ha₂ hb₂ r]
  have hi_eq : i₁ = i₂ := by
    rcases (hsupp i₁).mp (Or.inl rfl) with h | h
    · exact h
    · rcases (hsupp j₁).mp (Or.inr rfl) with h' | h'
      · omega
      · exfalso; exact hij₁.ne (h.trans h'.symm)
  subst hi_eq
  have hj_eq : j₁ = j₂ :=
    ((hsupp j₁).mp (Or.inr rfl)).resolve_left fun h ↦ hij₁.ne h.symm
  subst hj_eq
  have ha_eq : a₁ = a₂ := by
    simpa [Pi.single_eq_same, Pi.single_eq_of_ne hij₁.ne.symm] using hval (Pi.single i₁ (1 : ℝ))
  have hb_eq : b₁ = b₂ := by
    simpa [Pi.single_eq_same, Pi.single_eq_of_ne hij₁.ne] using hval (Pi.single j₁ (1 : ℝ))
  subst ha_eq; subst hb_eq
  have hk_eq : k₁ = k₂ := by
    rcases hk₁ with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ <;>
      rcases hk₂ with ⟨rfl, g1, g2⟩ | ⟨rfl, g1, g2⟩ | ⟨rfl, g1, g2⟩ | ⟨rfl, g1, g2⟩ <;>
      first | rfl | linarith
  rw [hk_eq]

private lemma splitOrth_dim_identity (p : ℕ) :
    p + 4 * (p * (p - 1) / 2) = Module.finrank ℝ (SoPQ p p) := by
  rw [(soPQPair p p).finrank_eq_add, (finrank_soPQ_kSub_and_p p p).1,
    (finrank_soPQ_kSub_and_p p p).2]
  have h2 : 2 * (p * (p - 1) / 2) = p * (p - 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_pred_self p).two_dvd
  have hmul : p * (p - 1) = p * p - p := by rw [Nat.mul_sub_left_distrib, mul_one]
  have hle : p ≤ p * p := Nat.le_mul_self p
  omega

/-- **§2.6.3 Explicit Root Spaces and Multiplicities (`main.tex:1273-1296`, with localized sharp
repair on `g_{±λ'_{ij}}`)**: for all `i < j`, each of `g_{±λ_{ij}}` and `g_{±λ'_{ij}}` is
1-dimensional (`μ = 1`) and spanned by its explicit root vector. -/
theorem splitOrth_rootSpaces_and_multiplicity {p : ℕ} {i j : Fin p} (hij : i < j) :
    (soPQPair p p).rootSpace (splitOrthCartan p) (splitRootMinus i j) =
      ℝ ∙ splitRootVecMinusPos i j ∧
    (soPQPair p p).rootSpace (splitOrthCartan p) (-splitRootMinus i j) =
      ℝ ∙ splitRootVecMinusNeg i j ∧
    (soPQPair p p).rootSpace (splitOrthCartan p) (splitRootPlus i j) =
      ℝ ∙ splitRootVecPlusPos i j ∧
    (soPQPair p p).rootSpace (splitOrthCartan p) (-splitRootPlus i j) =
      ℝ ∙ splitRootVecPlusNeg i j ∧
    (soPQPair p p).multiplicity (splitOrthCartan p) (splitRootMinus i j) = 1 ∧
    (soPQPair p p).multiplicity (splitOrthCartan p) (splitRootPlus i j) = 1 := by
  classical
  let Pset := splitRootParamFinset p
  let idxSet : Finset (Option (Fin 4 × (Fin p × Fin p))) :=
    insert none (Pset.image some)
  let W : Option (Fin 4 × (Fin p × Fin p)) → Submodule ℝ (SoPQ p p)
    | none => (soPQPair p p).rootSpace (splitOrthCartan p) 0
    | some idx => (soPQPair p p).rootSpace (splitOrthCartan p) (splitRootFormOfParam idx)
  have horth : (idxSet : Set (Option (Fin 4 × (Fin p × Fin p)))).Pairwise
      fun a b ↦ ∀ u ∈ W a, ∀ v ∈ W b, ⟪u, v⟫_ℝ = 0 := by
    intro a ha b hb hab u hu v hv
    have hform_ne : (match a with | none => 0 | some idx => splitRootFormOfParam idx) ≠
        (match b with | none => 0 | some idx => splitRootFormOfParam idx) := by
      rcases a with _ | idx₁ <;> rcases b with _ | idx₂
      · exact absurd rfl hab
      · have hm₂ : idx₂ ∈ Pset := by simpa [idxSet] using hb
        exact (splitRootFormOfParam_ne_zero hm₂).symm
      · have hm₁ : idx₁ ∈ Pset := by simpa [idxSet] using ha
        exact splitRootFormOfParam_ne_zero hm₁
      · have hm₁ : idx₁ ∈ Pset := by simpa [idxSet] using ha
        have hm₂ : idx₂ ∈ Pset := by simpa [idxSet] using hb
        exact fun heq ↦ hab (congrArg some (splitRootFormOfParam_injOn p hm₁ hm₂ heq))
    rcases a with _ | idx₁ <;> rcases b with _ | idx₂
    all_goals
      exact (soPQPair p p).inner_eq_zero_of_mem_rootSpace hform_ne hu hv
  have hmem_vec : ∀ idx ∈ Pset,
      splitRootVecOfParam idx ∈ W (some idx) ∧ splitRootVecOfParam idx ≠ 0 := by
    rintro ⟨k, ⟨r, s⟩⟩ hmem
    have hrs : r < s := (Finset.mem_filter.mp (Finset.mem_product.mp hmem).2).2
    have hmem4 := splitRootVec_mem_rootSpaces r s
    have hne4 := splitRootVec_ne_zero hrs.ne
    fin_cases k
    · exact ⟨hmem4.1, hne4.1⟩
    · exact ⟨hmem4.2.1, hne4.2.1⟩
    · exact ⟨hmem4.2.2.1, hne4.2.2.1⟩
    · exact ⟨hmem4.2.2.2, hne4.2.2.2⟩
  have hge1 : ∀ idx ∈ Pset, 1 ≤ Module.finrank ℝ (W (some idx)) := fun idx hidx ↦ by
    have hspan_le : (ℝ ∙ splitRootVecOfParam idx) ≤ W (some idx) :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (hmem_vec idx hidx).1)
    have h1 := finrank_span_singleton (K := ℝ) (hmem_vec idx hidx).2
    exact h1 ▸ Submodule.finrank_mono hspan_le
  have hsum_le : ∑ a ∈ idxSet, Module.finrank ℝ (W a) ≤ Module.finrank ℝ (SoPQ p p) := by
    rw [← finrank_biSup_eq_sum_of_pairwise_orthogonal idxSet W horth]
    exact Submodule.finrank_le _
  have hnone_not_mem : none ∉ Pset.image some := by simp
  rw [Finset.sum_insert hnone_not_mem, Finset.sum_image (fun _ _ _ _ h ↦ Option.some.inj h)]
    at hsum_le
  have hW0 : Module.finrank ℝ (W none) = p := finrank_splitOrthRootSpace_zero p
  have hcard_Pset : Pset.card = 4 * (p * (p - 1) / 2) := by
    simp only [Pset, splitRootParamFinset, Finset.card_product, Finset.card_univ, Fintype.card_fin,
      card_lt_pairs]
  have hsum_ge : 4 * (p * (p - 1) / 2) ≤ ∑ idx ∈ Pset, Module.finrank ℝ (W (some idx)) := by
    calc 4 * (p * (p - 1) / 2) = ∑ _ ∈ Pset, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one,
          hcard_Pset]
      _ ≤ ∑ idx ∈ Pset, Module.finrank ℝ (W (some idx)) := Finset.sum_le_sum hge1
  have hdim_tot := splitOrth_dim_identity p
  rw [hW0] at hsum_le
  have hsum_eq : ∑ idx ∈ Pset, Module.finrank ℝ (W (some idx)) = ∑ _ ∈ Pset, 1 := by
    rw [Finset.sum_const, smul_eq_mul, mul_one, hcard_Pset]; omega
  have hall_one : ∀ idx ∈ Pset, Module.finrank ℝ (W (some idx)) = 1 := fun idx hidx ↦
    ((Finset.sum_eq_sum_iff_of_le hge1).mp hsum_eq.symm idx hidx).symm
  have heq_span : ∀ idx ∈ Pset, W (some idx) = ℝ ∙ splitRootVecOfParam idx := fun idx hidx ↦ by
    refine (Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (hmem_vec idx hidx).1)) ?_).symm
    rw [finrank_span_singleton (hmem_vec idx hidx).2, hall_one idx hidx]
  have hp_mem (k : Fin 4) : (k, (i, j)) ∈ Pset :=
    Finset.mem_product.mpr ⟨Finset.mem_univ k, Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩, hij⟩⟩
  exact ⟨heq_span (0, (i, j)) (hp_mem 0), heq_span (1, (i, j)) (hp_mem 1),
    heq_span (2, (i, j)) (hp_mem 2), heq_span (3, (i, j)) (hp_mem 3),
    hall_one (0, (i, j)) (hp_mem 0), hall_one (2, (i, j)) (hp_mem 2)⟩

/-- §2.6.3 (`main.tex:1260-1261`): `Δ(𝔞) = {±λ_{ij}, ±λ'_{ij} | i < j}`. -/
theorem splitOrth_roots_eq (p : ℕ) [DecidableEq (Module.Dual ℝ (splitOrthCartan p))] :
    (soPQPair p p).roots (splitOrthCartan p) (isCartanSubspace_splitOrthCartan p).isAbelian =
      (splitRootParamFinset p).image splitRootFormOfParam := by
  have hdim_param : ∀ idx ∈ splitRootParamFinset p,
      Module.finrank ℝ ((soPQPair p p).rootSpace (splitOrthCartan p)
        (splitRootFormOfParam idx)) = 1 := by
    rintro ⟨k, ⟨i, j⟩⟩ hmem
    have hm := splitOrth_rootSpaces_and_multiplicity
      ((Finset.mem_filter.mp (Finset.mem_product.mp hmem).2).2)
    fin_cases k
    · exact hm.2.2.2.2.1
    · exact ((soPQPair p p).multiplicity_neg (splitOrthCartan p) (splitRootMinus i j)).trans
        hm.2.2.2.2.1
    · exact hm.2.2.2.2.2
    · exact ((soPQPair p p).multiplicity_neg (splitOrthCartan p) (splitRootPlus i j)).trans
        hm.2.2.2.2.2
  have hsub : (splitRootParamFinset p).image splitRootFormOfParam ⊆
      (soPQPair p p).roots (splitOrthCartan p) (isCartanSubspace_splitOrthCartan p).isAbelian := by
    intro lam hlam
    obtain ⟨idx, hmem, rfl⟩ := Finset.mem_image.mp hlam
    rw [(soPQPair p p).mem_roots_iff]
    refine ⟨splitRootFormOfParam_ne_zero hmem, fun hbot ↦ ?_⟩
    have hd := hdim_param idx hmem; rw [hbot, finrank_bot] at hd; omega
  refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
  by_contra hlt; push Not at hlt
  obtain ⟨lam₀, hlam₀_roots, hlam₀_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hlam₀_ne : lam₀ ≠ 0 := ((soPQPair p p).mem_roots_iff _ _ _).mp hlam₀_roots |>.1
  have hlam₀_pos : 1 ≤ Module.finrank ℝ ((soPQPair p p).rootSpace (splitOrthCartan p) lam₀) :=
    Nat.one_le_iff_ne_zero.mpr fun h0 ↦
      (((soPQPair p p).mem_roots_iff _ _ _).mp hlam₀_roots).2 (Submodule.finrank_eq_zero.mp h0)
  let Rset : Finset (Module.Dual ℝ (splitOrthCartan p)) :=
    insert 0 (insert lam₀ ((splitRootParamFinset p).image splitRootFormOfParam))
  have horthR : (Rset : Set (Module.Dual ℝ (splitOrthCartan p))).Pairwise
      fun a b ↦ ∀ u ∈ (soPQPair p p).rootSpace (splitOrthCartan p) a,
        ∀ v ∈ (soPQPair p p).rootSpace (splitOrthCartan p) b, ⟪u, v⟫_ℝ = 0 :=
    fun a _ b _ hab _ hu _ hv ↦ (soPQPair p p).inner_eq_zero_of_mem_rootSpace hab hu hv
  have hsumR : ∑ a ∈ Rset,
      Module.finrank ℝ ((soPQPair p p).rootSpace (splitOrthCartan p) a) ≤
      Module.finrank ℝ (SoPQ p p) := by
    rw [← finrank_biSup_eq_sum_of_pairwise_orthogonal Rset _ horthR]
    exact Submodule.finrank_le _
  have h0_not : (0 : Module.Dual ℝ (splitOrthCartan p)) ∉
      insert lam₀ ((splitRootParamFinset p).image splitRootFormOfParam) := by
    simp only [Finset.mem_insert, Finset.mem_image, not_or, not_exists, not_and]
    exact ⟨hlam₀_ne.symm, fun idx hidx h0 ↦ splitRootFormOfParam_ne_zero hidx h0⟩
  rw [Finset.sum_insert h0_not, Finset.sum_insert hlam₀_not,
    Finset.sum_image (splitRootFormOfParam_injOn p), finrank_splitOrthRootSpace_zero] at hsumR
  have hsum_img : ∑ idx ∈ splitRootParamFinset p,
      Module.finrank ℝ ((soPQPair p p).rootSpace (splitOrthCartan p)
        (splitRootFormOfParam idx)) = 4 * (p * (p - 1) / 2) := by
    rw [Finset.sum_congr rfl hdim_param, Finset.sum_const, smul_eq_mul, mul_one]
    simp only [splitRootParamFinset, Finset.card_product, Finset.card_univ, Fintype.card_fin,
      card_lt_pairs]
  have hdim_tot := splitOrth_dim_identity p
  omega

/-- §2.6.3 (`main.tex:1303-1312`): `p_{λ_{ij}} = ℝ (fromBlocks 0 E'_{ij} E'_{ij} 0)` and
`p_{λ'_{ij}} = ℝ (fromBlocks 0 E''_{ij} (-E''_{ij}) 0)` for `i < j`. -/
theorem splitOrth_pRootSpaces_eq {p : ℕ} {i j : Fin p} (hij : i < j) :
    (soPQPair p p).pRootSpace (splitOrthCartan p) (splitRootMinus i j) =
      ℝ ∙ soPQPEquiv p p (symmHalfUnit i j) ∧
    (soPQPair p p).pRootSpace (splitOrthCartan p) (splitRootPlus i j) =
      ℝ ∙ soPQPEquiv p p (skewHalfUnit i j) := by
  have hm := splitOrth_rootSpaces_and_multiplicity hij
  have hmem := splitRootVec_mem_rootSpaces i j
  constructor
  · have hp := ((soPQPair p p).projP_and_projK_mem_of_mem_rootSpace (splitOrthCartan p)
      (splitRootMinus i j) hmem.1).1
    have hproj : (soPQPair p p).projP (splitRootVecMinusPos i j) =
        soPQPEquiv p p (symmHalfUnit i j) := by
      apply Subtype.ext; apply SoPQ.ext
      rw [(soPQPair p p).coe_projP_apply, soPQPair_theta, SoPQ.mat_smul, SoPQ.mat_sub,
        soPQTheta_mat, soPQPEquiv_mat]
      simp only [splitRootVecMinusPos, SoPQ.mat_subtype_mk, Matrix.fromBlocks_transpose,
        symmHalfUnit_transpose, skewHalfUnit_transpose, Matrix.fromBlocks_neg, neg_neg,
        fromBlocks_sub, sub_self, sub_neg_eq_add, Matrix.fromBlocks_smul, Matrix.fromBlocks_inj,
        smul_zero, true_and, and_true]
      constructor <;> (ext r s; simp; ring)
    rw [hproj] at hp
    have hne : soPQPEquiv p p (symmHalfUnit i j) ≠ 0 :=
      fun h0 ↦ symmHalfUnit_ne_zero hij.ne ((soPQPEquiv p p).injective (h0.trans (map_zero _).symm))
    have hnz0 : splitRootMinus i j ≠ 0 := splitRootFormOfParam_ne_zero (idx := (0, (i, j)))
      (Finset.mem_product.mpr ⟨Finset.mem_univ 0, Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩, hij⟩⟩)
    have hdim : Module.finrank ℝ
        ((soPQPair p p).pRootSpace (splitOrthCartan p) (splitRootMinus i j)) = 1 := by
      rw [(soPQPair p p).finrank_pRootSpace_eq_multiplicity
        (isCartanSubspace_splitOrthCartan p).isAbelian hnz0, hm.2.2.2.2.1]
    exact (Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hp))
      ((finrank_span_singleton hne).trans hdim.symm)).symm
  · have hp := ((soPQPair p p).projP_and_projK_mem_of_mem_rootSpace (splitOrthCartan p)
      (-splitRootPlus i j) hmem.2.2.2).1
    have hp_eq : (soPQPair p p).pRootSpace (splitOrthCartan p) (-splitRootPlus i j) =
        (soPQPair p p).pRootSpace (splitOrthCartan p) (splitRootPlus i j) :=
      (soPQPair p p).pRootSpace_neg (splitOrthCartan p) (splitRootPlus i j)
    rw [hp_eq] at hp
    have hproj : (soPQPair p p).projP (splitRootVecPlusNeg i j) =
        soPQPEquiv p p (skewHalfUnit i j) := by
      apply Subtype.ext; apply SoPQ.ext
      rw [(soPQPair p p).coe_projP_apply, soPQPair_theta, SoPQ.mat_smul, SoPQ.mat_sub,
        soPQTheta_mat, soPQPEquiv_mat]
      simp only [splitRootVecPlusNeg, SoPQ.mat_subtype_mk, Matrix.fromBlocks_transpose,
        skewHalfUnit_transpose, Matrix.transpose_neg, neg_neg, Matrix.fromBlocks_neg,
        fromBlocks_sub, sub_self, sub_neg_eq_add, Matrix.fromBlocks_smul, Matrix.fromBlocks_inj,
        smul_zero, true_and, and_true]
      constructor <;> (ext r s; simp; ring)
    rw [hproj] at hp
    have hne : soPQPEquiv p p (skewHalfUnit i j) ≠ 0 :=
      fun h0 ↦ skewHalfUnit_ne_zero hij.ne ((soPQPEquiv p p).injective (h0.trans (map_zero _).symm))
    have hnz2 : splitRootPlus i j ≠ 0 := splitRootFormOfParam_ne_zero (idx := (2, (i, j)))
      (Finset.mem_product.mpr ⟨Finset.mem_univ 2, Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩, hij⟩⟩)
    have hdim : Module.finrank ℝ
        ((soPQPair p p).pRootSpace (splitOrthCartan p) (splitRootPlus i j)) = 1 := by
      rw [(soPQPair p p).finrank_pRootSpace_eq_multiplicity
        (isCartanSubspace_splitOrthCartan p).isAbelian hnz2, hm.2.2.2.2.2]
    exact (Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hp))
      ((finrank_span_singleton hne).trans hdim.symm)).symm

/-! ### §2.3.3 & §2.6.3 Positive roots, characteristic polynomials, and Lie algebra discriminant -/

/-- Positive root parameter set `{(0, (i, j)), (2, (i, j)) | i < j}` (`λ_{ij}` and `λ'_{ij}`). -/
def splitPosParamFinset (p : ℕ) : Finset (Fin 4 × (Fin p × Fin p)) :=
  ({0, 2} : Finset (Fin 4)) ×ˢ
    (((Finset.univ ×ˢ Finset.univ) : Finset (Fin p × Fin p)).filter fun q ↦ q.1 < q.2)

/-- Positive root system `Δ₊ = {λ_{ij}, λ'_{ij} | i < j}` (`main.tex:1318-1319`). -/
noncomputable def splitPositiveRoots (p : ℕ) : Finset (Module.Dual ℝ (splitOrthCartan p)) :=
  let _ : DecidableEq (Module.Dual ℝ (splitOrthCartan p)) := Classical.decEq _
  (splitPosParamFinset p).image splitRootFormOfParam

theorem isPositiveSystem_splitPositiveRoots (p : ℕ) :
    (soPQPair p p).IsPositiveSystem (splitOrthCartan p)
      (isCartanSubspace_splitOrthCartan p).isAbelian (splitPositiveRoots p) := by
  let _ : DecidableEq (Module.Dual ℝ (splitOrthCartan p)) := Classical.decEq _
  have hpos_def : splitPositiveRoots p = (splitPosParamFinset p).image splitRootFormOfParam := rfl
  have hsub_param : splitPosParamFinset p ⊆ splitRootParamFinset p := fun x hx ↦
    Finset.mem_product.mpr ⟨Finset.mem_univ x.1, (Finset.mem_product.mp hx).2⟩
  refine ⟨?_, ?_, ?_⟩
  · intro lam hlam
    rw [hpos_def] at hlam
    rw [splitOrth_roots_eq p]
    exact Finset.image_subset_image hsub_param hlam
  · intro lam hlam hneg
    rw [hpos_def, Finset.mem_image] at hlam hneg
    obtain ⟨⟨k₁, ⟨i₁, j₁⟩⟩, hp₁, rfl⟩ := hlam
    obtain ⟨⟨k₂, ⟨i₂, j₂⟩⟩, hp₂, hneg_eq⟩ := hneg
    have hlt₂ : (i₂, j₂) ∈
        ((Finset.univ ×ˢ Finset.univ : Finset (Fin p × Fin p)).filter fun q ↦ q.1 < q.2) :=
      (Finset.mem_product.mp hp₂).2
    have hk₂_mem : k₂ = 0 ∨ k₂ = 2 := by
      simpa [splitPosParamFinset] using (Finset.mem_product.mp hp₂).1
    have flip_neg : ∃ k₂' : Fin 4, (k₂' = 1 ∨ k₂' = 3) ∧
        splitRootFormOfParam (k₂', (i₂, j₂)) = -splitRootFormOfParam (k₂, (i₂, j₂)) := by
      rcases hk₂_mem with rfl | rfl
      · exact ⟨1, Or.inl rfl, rfl⟩
      · exact ⟨3, Or.inr rfl, rfl⟩
    obtain ⟨k₂', hk₂'_odd, hflip⟩ := flip_neg
    have heq_pos : splitRootFormOfParam (k₂', (i₂, j₂)) = splitRootFormOfParam (k₁, (i₁, j₁)) :=
      hflip.trans ((congrArg Neg.neg hneg_eq).trans (neg_neg _))
    have hmem₂' : (k₂', (i₂, j₂)) ∈ splitRootParamFinset p :=
      Finset.mem_product.mpr ⟨Finset.mem_univ k₂', hlt₂⟩
    have hinj := splitRootFormOfParam_injOn p hmem₂' (hsub_param hp₁) heq_pos
    have hk_eq : k₂' = k₁ := (Prod.mk.inj hinj).1
    have hk₁_even := (Finset.mem_product.mp hp₁).1
    subst hk_eq
    rcases hk₂'_odd with rfl | rfl <;> simp at hk₁_even
  · intro lam hlam
    have hlam' : lam ∈ (splitRootParamFinset p).image splitRootFormOfParam := by
      rw [← splitOrth_roots_eq p]
      exact ((soPQPair p p).mem_roots_iff _ _ lam).mpr
        (((soPQPair p p).mem_roots_iff _ _ lam).mp hlam)
    obtain ⟨⟨k, ⟨i, j⟩⟩, hp_mem, rfl⟩ := Finset.mem_image.mp hlam'
    have hlt_mem := (Finset.mem_product.mp hp_mem).2
    fin_cases k
    · left; rw [hpos_def, Finset.mem_image]
      exact ⟨(0, (i, j)), Finset.mem_product.mpr ⟨by simp, hlt_mem⟩, rfl⟩
    · right; rw [hpos_def, Finset.mem_image]
      exact ⟨(0, (i, j)), Finset.mem_product.mpr ⟨by simp, hlt_mem⟩, by simp [splitRootFormOfParam]⟩
    · left; rw [hpos_def, Finset.mem_image]
      exact ⟨(2, (i, j)), Finset.mem_product.mpr ⟨by simp, hlt_mem⟩, rfl⟩
    · right; rw [hpos_def, Finset.mem_image]
      exact ⟨(2, (i, j)), Finset.mem_product.mpr ⟨by simp, hlt_mem⟩, by simp [splitRootFormOfParam]⟩

private lemma prod_splitPositiveRoots {p : ℕ} {M : Type*} [CommMonoid M]
    (F : Module.Dual ℝ (splitOrthCartan p) → M) :
    (∏ lam ∈ splitPositiveRoots p, F lam) =
      ∏ q ∈ ((Finset.univ ×ˢ Finset.univ : Finset (Fin p × Fin p)).filter fun q ↦ q.1 < q.2),
        F (splitRootMinus q.1 q.2) * F (splitRootPlus q.1 q.2) := by
  let _ : DecidableEq (Module.Dual ℝ (splitOrthCartan p)) := Classical.decEq _
  have hsub : (splitPosParamFinset p : Set (Fin 4 × (Fin p × Fin p))) ⊆ splitRootParamFinset p :=
    fun x hx ↦ Finset.mem_product.mpr ⟨Finset.mem_univ x.1, (Finset.mem_product.mp hx).2⟩
  change (∏ lam ∈ (splitPosParamFinset p).image splitRootFormOfParam, F lam) = _
  rw [Finset.prod_image (fun a ha b hb heq ↦ splitRootFormOfParam_injOn p (hsub ha) (hsub hb) heq)]
  dsimp only [splitPosParamFinset]
  rw [Finset.prod_product_right]
  refine Finset.prod_congr rfl fun ⟨i, j⟩ _ ↦ ?_
  rw [Finset.prod_pair (by decide : (0 : Fin 4) ≠ 2)]
  rfl

/-- §2.3.3 & §2.6.3 (`main.tex:1021-1022, 1315-1316`):
`det(t I_p - f(diag x)) = t^p ∏_{i < j} (t - (x_i - x_j)^2) (t - (x_i + x_j)^2)`. -/
theorem splitOrth_charpoly_opF {p : ℕ} (x : Fin p → ℝ) :
    ((soPQPair p p).opF (splitOrthDiagMap p x)).charpoly =
      Polynomial.X ^ p *
        ∏ q ∈ ((Finset.univ ×ˢ Finset.univ : Finset (Fin p × Fin p)).filter fun q ↦ q.1 < q.2),
          (Polynomial.X - Polynomial.C ((x q.1 - x q.2) ^ 2)) *
            (Polynomial.X - Polynomial.C ((x q.1 + x q.2) ^ 2)) := by
  let u : splitOrthCartan p := ⟨splitOrthDiagMap p x, ⟨x, rfl⟩⟩
  have hF := (soPQPair p p).charpoly_opF_eq (isCartanSubspace_splitOrthCartan p)
    (isPositiveSystem_splitPositiveRoots p) u
  rw [finrank_splitOrthCartan, prod_splitPositiveRoots] at hF
  refine hF.trans (congrArg (Polynomial.X ^ p * ·) (Finset.prod_congr rfl fun ⟨i, j⟩ hq ↦ ?_))
  have hij : i < j := (Finset.mem_filter.mp hq).2
  have hm := splitOrth_rootSpaces_and_multiplicity hij
  rw [hm.2.2.2.2.1, hm.2.2.2.2.2, pow_one, pow_one]
  simp [u, splitRootMinus_diag, splitRootPlus_diag]

/-- §2.3.3 & §2.6.3 (`main.tex:1023-1024, 1321-1322`):
`det(t I_k - g(diag x)) = ∏_{i < j} (t - (x_i - x_j)^2) (t - (x_i + x_j)^2)`. -/
theorem splitOrth_charpoly_opG {p : ℕ} (x : Fin p → ℝ) :
    ((soPQPair p p).opG (splitOrthDiagMap p x)).charpoly =
      ∏ q ∈ ((Finset.univ ×ˢ Finset.univ : Finset (Fin p × Fin p)).filter fun q ↦ q.1 < q.2),
        (Polynomial.X - Polynomial.C ((x q.1 - x q.2) ^ 2)) *
          (Polynomial.X - Polynomial.C ((x q.1 + x q.2) ^ 2)) := by
  let u : splitOrthCartan p := ⟨splitOrthDiagMap p x, ⟨x, rfl⟩⟩
  have hG := (soPQPair p p).charpoly_opG_eq (isCartanSubspace_splitOrthCartan p).isAbelian
    (isPositiveSystem_splitPositiveRoots p) u
  rw [splitOrthCentralizerK_eq_bot, finrank_bot, pow_zero, one_mul, prod_splitPositiveRoots] at hG
  refine hG.trans (Finset.prod_congr rfl fun ⟨i, j⟩ hq ↦ ?_)
  have hij : i < j := (Finset.mem_filter.mp hq).2
  have hm := splitOrth_rootSpaces_and_multiplicity hij
  rw [hm.2.2.2.2.1, hm.2.2.2.2.2, pow_one, pow_one]
  simp [u, splitRootMinus_diag, splitRootPlus_diag]

/-- §2.3.3 & §2.6.3 (`main.tex:1025-1027, 1298-1299`):
`det(t I_g - ad(diag x)) = t^p ∏_{i < j} (t^2 - (x_i - x_j)^2) (t^2 - (x_i + x_j)^2)`. -/
theorem splitOrth_charpoly_ad {p : ℕ} (x : Fin p → ℝ) :
    (LieAlgebra.ad ℝ (SoPQ p p) (splitOrthDiagMap p x : SoPQ p p)).charpoly =
      Polynomial.X ^ p *
        ∏ q ∈ ((Finset.univ ×ˢ Finset.univ : Finset (Fin p × Fin p)).filter fun q ↦ q.1 < q.2),
          (Polynomial.X ^ 2 - Polynomial.C ((x q.1 - x q.2) ^ 2)) *
            (Polynomial.X ^ 2 - Polynomial.C ((x q.1 + x q.2) ^ 2)) := by
  classical
  let u : splitOrthCartan p := ⟨splitOrthDiagMap p x, ⟨x, rfl⟩⟩
  have had := (soPQPair p p).charpoly_ad_eq (isCartanSubspace_splitOrthCartan p) u
  rw [splitOrthCentralizerK_eq_bot, finrank_bot, zero_add, finrank_splitOrthCartan,
    splitOrth_roots_eq p, Finset.prod_image (splitRootFormOfParam_injOn p)] at had
  dsimp only [splitRootParamFinset] at had
  rw [Finset.prod_product_right] at had
  refine had.trans (congrArg (Polynomial.X ^ p * ·) (Finset.prod_congr rfl fun ⟨i, j⟩ hq ↦ ?_))
  have hij : i < j := (Finset.mem_filter.mp hq).2
  have hm := splitOrth_rootSpaces_and_multiplicity hij
  rw [Fin.prod_univ_four]
  have hm1 : (soPQPair p p).multiplicity (splitOrthCartan p) (-splitRootMinus i j) = 1 :=
    ((soPQPair p p).multiplicity_neg _ _).trans hm.2.2.2.2.1
  have hm3 : (soPQPair p p).multiplicity (splitOrthCartan p) (-splitRootPlus i j) = 1 :=
    ((soPQPair p p).multiplicity_neg _ _).trans hm.2.2.2.2.2
  simp only [splitRootFormOfParam, hm.2.2.2.2.1, hm1, hm.2.2.2.2.2, hm3, pow_one,
    LinearMap.neg_apply, u, splitRootMinus_diag, splitRootPlus_diag, map_neg, sub_neg_eq_add]
  have hfac (a : ℝ) : (Polynomial.X - Polynomial.C a) * (Polynomial.X + Polynomial.C a) =
      Polynomial.X ^ 2 - Polynomial.C (a ^ 2) := by rw [mul_comm, ← sq_sub_sq, map_pow]
  rw [hfac, mul_assoc _ (Polynomial.X - _), hfac]

/-- §2.3.3 (`main.tex:1028-1029`): `D(diag x) = ∏_{i < j} (x_i^2 - x_j^2)^2 = det g(diag x)`. -/
theorem splitOrth_discriminant_diag_and_det_opG {p : ℕ} (x : Fin p → ℝ) :
    (soPQPair p p).discriminant (splitOrthCartan p) (splitOrthDiagMap p x) =
      (∏ q ∈ ((Finset.univ ×ˢ Finset.univ : Finset (Fin p × Fin p)).filter fun q ↦ q.1 < q.2),
        (x q.1 ^ 2 - x q.2 ^ 2) ^ 2) ∧
    (soPQPair p p).discriminant (splitOrthCartan p) (splitOrthDiagMap p x) =
      LinearMap.det ((soPQPair p p).opG (splitOrthDiagMap p x)) := by
  let u : splitOrthCartan p := ⟨splitOrthDiagMap p x, ⟨x, rfl⟩⟩
  have hD := (soPQPair p p).discriminant_eq_prod_roots (isCartanSubspace_splitOrthCartan p)
    (isPositiveSystem_splitPositiveRoots p) u
  rw [prod_splitPositiveRoots] at hD
  have hD_prod : (soPQPair p p).discriminant (splitOrthCartan p) (splitOrthDiagMap p x) =
      ∏ q ∈ ((Finset.univ ×ˢ Finset.univ : Finset (Fin p × Fin p)).filter fun q ↦ q.1 < q.2),
        (x q.1 ^ 2 - x q.2 ^ 2) ^ 2 := by
    refine hD.trans (Finset.prod_congr rfl fun ⟨i, j⟩ hq ↦ ?_)
    have hij : i < j := (Finset.mem_filter.mp hq).2
    have hm := splitOrth_rootSpaces_and_multiplicity hij
    rw [hm.2.2.2.2.1, hm.2.2.2.2.2, mul_one, splitRootMinus_diag, splitRootPlus_diag]
    ring
  refine ⟨hD_prod, ?_⟩
  rw [hD_prod, linearMap_det_eq_sign_charpoly_coeff_zero, splitOrth_charpoly_opG,
    (finrank_soPQ_kSub_and_p p p).1, ← two_mul, even_two_mul _ |>.neg_one_pow, one_mul,
    Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun ⟨i, j⟩ _ ↦ ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  ring

/-! ### Orthogonal SVD and `O(p) × O(p)` symmetry of `so(p, p)` -/

/-- **Real Singular Value Decomposition**: every `p × p` real matrix factors as
`B = U * Matrix.diagonal d * Vᵀ` with orthogonal `U, V` (`Uᵀ * U = 1`, `Vᵀ * V = 1`). -/
theorem exists_orthogonal_svd {p : ℕ} (B : Matrix (Fin p) (Fin p) ℝ) :
    ∃ (U V : Matrix (Fin p) (Fin p) ℝ) (d : Fin p → ℝ),
      Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧ B = U * Matrix.diagonal d * Vᵀ := by
  classical
  let S : Matrix (Fin p) (Fin p) ℝ := Bᵀ * B
  have hS : S.IsHermitian := by change Sᵀ = S; simp [S, Matrix.transpose_mul]
  let v : OrthonormalBasis (Fin p) ℝ (EuclideanSpace ℝ (Fin p)) := hS.eigenvectorBasis
  let μ : Fin p → ℝ := hS.eigenvalues
  let V : Matrix (Fin p) (Fin p) ℝ := Matrix.of fun i j ↦ (v j).ofLp i
  have hV_unit : Vᵀ * V = 1 := by
    ext j k; rw [Matrix.mul_apply, Matrix.one_apply]
    have hv := orthonormal_iff_ite.mp v.orthonormal j k
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct] at hv
    exact (Finset.sum_congr rfl fun i _ ↦ by dsimp [V]; ring).trans hv
  have hVVt : V * Vᵀ = 1 := mul_eq_one_comm.mp hV_unit
  let c : Fin p → EuclideanSpace ℝ (Fin p) := fun j ↦ WithLp.toLp 2 (B *ᵥ (v j).ofLp)
  have hc_inner (j k : Fin p) : ⟪c j, c k⟫_ℝ = if j = k then μ j else 0 := by
    have heig := hS.mulVec_eigenvectorBasis j
    have hdot : dotProduct (B *ᵥ (v k).ofLp) (B *ᵥ (v j).ofLp) =
        dotProduct (v k).ofLp ((Bᵀ * B) *ᵥ (v j).ofLp) := by
      calc dotProduct (B *ᵥ (v k).ofLp) (B *ᵥ (v j).ofLp)
          = dotProduct (B *ᵥ (v j).ofLp) (B *ᵥ (v k).ofLp) := dotProduct_comm _ _
        _ = dotProduct ((B *ᵥ (v j).ofLp) ᵥ* B) (v k).ofLp := Matrix.dotProduct_mulVec _ _ _
        _ = dotProduct ((Bᵀ * B) *ᵥ (v j).ofLp) (v k).ofLp := by
            rw [← Matrix.mulVec_transpose, Matrix.mulVec_mulVec]
        _ = dotProduct (v k).ofLp ((Bᵀ * B) *ᵥ (v j).ofLp) := dotProduct_comm _ _
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    change dotProduct (B *ᵥ (v k).ofLp) (B *ᵥ (v j).ofLp) = _
    rw [hdot, heig, dotProduct_smul, smul_eq_mul]
    have hv_orth := orthonormal_iff_ite.mp v.orthonormal j k
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hv_orth
    change dotProduct (v k).ofLp (v j).ofLp = _ at hv_orth
    rw [hv_orth]; split_ifs <;> ring
  have hμ_nonneg (j : Fin p) : 0 ≤ μ j := by
    have := hc_inner j j; simp only [↓reduceIte, real_inner_self_eq_norm_sq] at this
    linarith [sq_nonneg ‖c j‖]
  let d : Fin p → ℝ := fun j ↦ Real.sqrt (μ j)
  have hd_sq (j : Fin p) : d j ^ 2 = μ j := Real.sq_sqrt (hμ_nonneg j)
  have hc_norm (j : Fin p) : ‖c j‖ = d j := by
    have h1 : ‖c j‖ ^ 2 = d j ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, hc_inner j j]; simp [hd_sq]
    nlinarith [Real.sqrt_nonneg (μ j), norm_nonneg (c j)]
  let Ipos := {j : Fin p // d j ≠ 0}
  let Izero := {j : Fin p // d j = 0}
  let w : Ipos → EuclideanSpace ℝ (Fin p) := fun j ↦ (d j.1)⁻¹ • c j.1
  have hw_on : Orthonormal ℝ w := by
    rw [orthonormal_iff_ite]; intro j k; dsimp only [w]
    rw [real_inner_smul_left, real_inner_smul_right, hc_inner j.1 k.1]
    by_cases hjk : j = k
    · subst hjk; simp only [↓reduceIte, ← hd_sq]; have hne := j.2; field_simp [hne]
    · have hval : j.1 ≠ k.1 := fun hv ↦ hjk (Subtype.ext hv); simp [hjk, hval]
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin p)) := Submodule.span ℝ (Set.range w)
  have hcard_orth : Fintype.card Izero = Module.finrank ℝ Wᗮ := by
    have hadd := Submodule.finrank_add_finrank_orthogonal W
    rw [finrank_span_eq_card hw_on.linearIndependent, finrank_euclideanSpace,
      Fintype.card_fin] at hadd
    have hcompl := Fintype.card_subtype_compl (fun j : Fin p ↦ d j = 0)
    change Fintype.card Ipos = Fintype.card (Fin p) - Fintype.card Izero at hcompl
    rw [Fintype.card_fin] at hcompl
    have hle : Fintype.card Izero ≤ p := (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin p)
    omega
  let bOrth : OrthonormalBasis (Fin (Module.finrank ℝ Wᗮ)) ℝ Wᗮ := stdOrthonormalBasis ℝ Wᗮ
  let eZero : Izero ≃ Fin (Module.finrank ℝ Wᗮ) :=
    Fintype.equivOfCardEq (by rw [hcard_orth, Fintype.card_fin])
  let uVec (j : Fin p) : EuclideanSpace ℝ (Fin p) :=
    if hj : d j ≠ 0 then w ⟨j, hj⟩
    else (bOrth (eZero ⟨j, not_not.mp hj⟩) : EuclideanSpace ℝ (Fin p))
  have uVec_pos (j : Fin p) (hj : d j ≠ 0) : uVec j = w ⟨j, hj⟩ := by simp [uVec, hj]
  have uVec_neg (j : Fin p) (hj : ¬ d j ≠ 0) :
      uVec j = (bOrth (eZero ⟨j, not_not.mp hj⟩) : EuclideanSpace ℝ (Fin p)) := by
    have hj0 : d j = 0 := not_not.mp hj; simp [uVec, hj0]
  have hu_on : Orthonormal ℝ uVec := by
    rw [orthonormal_iff_ite]; intro j k
    by_cases hj : d j ≠ 0 <;> by_cases hk : d k ≠ 0
    · rw [uVec_pos j hj, uVec_pos k hk]
      refine (orthonormal_iff_ite.mp hw_on ⟨j, hj⟩ ⟨k, hk⟩).trans ?_
      by_cases hjk : j = k
      · subst hjk; simp
      · have hne : (⟨j, hj⟩ : Ipos) ≠ ⟨k, hk⟩ := fun h ↦ hjk (congrArg Subtype.val h)
        simp [hjk, hne]
    · rw [uVec_pos j hj, uVec_neg k hk]
      have hjk : j ≠ k := fun h ↦ hk (h ▸ hj)
      simp only [hjk, ↓reduceIte]
      exact Submodule.inner_right_of_mem_orthogonal
        (Submodule.subset_span (Set.mem_range_self (⟨j, hj⟩ : Ipos))) (bOrth _).2
    · rw [uVec_neg j hj, uVec_pos k hk, real_inner_comm]
      have hjk : j ≠ k := fun h ↦ hj (h.symm ▸ hk)
      simp only [hjk, ↓reduceIte]
      exact Submodule.inner_right_of_mem_orthogonal
        (Submodule.subset_span (Set.mem_range_self (⟨k, hk⟩ : Ipos))) (bOrth _).2
    · rw [uVec_neg j hj, uVec_neg k hk]
      change ⟪bOrth (eZero ⟨j, not_not.mp hj⟩), bOrth (eZero ⟨k, not_not.mp hk⟩)⟫_ℝ = _
      refine (orthonormal_iff_ite.mp bOrth.orthonormal _ _).trans ?_
      by_cases hjk : j = k
      · subst hjk; simp
      · have hne : (⟨j, not_not.mp hj⟩ : Izero) ≠ ⟨k, not_not.mp hk⟩ :=
          fun h ↦ hjk (congrArg Subtype.val h)
        simp [hjk, eZero.injective.eq_iff, hne]
  let U : Matrix (Fin p) (Fin p) ℝ := Matrix.of fun i j ↦ (uVec j).ofLp i
  have hU_orth : Uᵀ * U = 1 := by
    ext j k; rw [Matrix.mul_apply, Matrix.one_apply]
    have hon := orthonormal_iff_ite.mp hu_on j k
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct] at hon
    exact (Finset.sum_congr rfl fun i _ ↦ by dsimp [U]; ring).trans hon
  have hU_diag : U * Matrix.diagonal d = B * V := by
    ext i j; rw [Matrix.mul_diagonal]
    have hBV : (B * V) i j = (c j).ofLp i := by
      simp only [c, V, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [hBV]; dsimp only [U, Matrix.of_apply]
    by_cases hj : d j ≠ 0
    · rw [uVec_pos j hj]; dsimp only [w, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      field_simp [hj]
    · rw [uVec_neg j hj]; push Not at hj
      have hc0 : c j = 0 := norm_eq_zero.mp (hc_norm j |>.trans hj)
      simp [hj, hc0]
  refine ⟨U, V, d, hU_orth, hV_unit, ?_⟩
  calc B = B * (V * Vᵀ) := by rw [hVVt, Matrix.mul_one]
    _ = (B * V) * Vᵀ := (Matrix.mul_assoc B V Vᵀ).symm
    _ = U * Matrix.diagonal d * Vᵀ := by rw [hU_diag]

/-- Block-diagonal `O(p) × O(p)` conjugation Lie automorphism of `SoPQ p p`. -/
def conjSoPP {p : ℕ} {U V : Matrix (Fin p) (Fin p) ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) :
    SoPQ p p ≃ₗ⁅ℝ⁆ SoPQ p p :=
  let hU' : U * Uᵀ = 1 := mul_eq_one_comm.mp hU
  let hV' : V * Vᵀ = 1 := mul_eq_one_comm.mp hV
  let M := Matrix.fromBlocks U 0 0 V
  let J := LieAlgebra.Orthogonal.indefiniteDiagonal (Fin p) (Fin p) ℝ
  have hMMt : M * Mᵀ = 1 := by
    simp [M, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, hU', hV',
      Matrix.fromBlocks_one]
  have hMtM : Mᵀ * M = 1 := by
    simp [M, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, hU, hV, Matrix.fromBlocks_one]
  have hmem_gen {N : Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) ℝ} (hNNt : N * Nᵀ = 1)
      (hNJ : Nᵀ * J * N = J) (X : SoPQ p p) :
      N * X.mat * Nᵀ ∈ LieAlgebra.Orthogonal.so' (Fin p) (Fin p) ℝ := by
    rw [mem_soPQ_iff]
    calc (N * X.mat * Nᵀ)ᵀ * J + J * (N * X.mat * Nᵀ)
        = N * X.matᵀ * (Nᵀ * J * N) * Nᵀ + N * (Nᵀ * J * N) * X.mat * Nᵀ := by
          rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
          simp only [Matrix.mul_assoc, hNNt, Matrix.mul_one]
          simp only [← Matrix.mul_assoc, hNNt, Matrix.one_mul]
      _ = N * (X.matᵀ * J + J * X.mat) * Nᵀ := by rw [hNJ]; noncomm_ring
      _ = 0 := by rw [X.mem_soPQ, Matrix.mul_zero, Matrix.zero_mul]
  have hMJ : Mᵀ * J * M = J ∧ M * J * Mᵀ = J := by
    simp [M, J, indefiniteDiagonal_eq_fromBlocks, Matrix.fromBlocks_transpose,
      Matrix.fromBlocks_multiply, hU, hV, hU', hV']
  have hinv_mem (X : SoPQ p p) :
      Mᵀ * X.mat * M ∈ LieAlgebra.Orthogonal.so' (Fin p) (Fin p) ℝ := by
    have hm := hmem_gen (N := Mᵀ) (by rw [Matrix.transpose_transpose]; exact hMtM)
      (by rw [Matrix.transpose_transpose]; exact hMJ.2) X
    rwa [Matrix.transpose_transpose] at hm
  { toFun := fun X ↦ SoPQ.mk (M * X.mat * Mᵀ) (hmem_gen hMMt hMJ.1 X)
    invFun := fun X ↦ SoPQ.mk (Mᵀ * X.mat * M) (hinv_mem X)
    left_inv := fun X ↦ SoPQ.ext <| by
      rw [SoPQ.mat_mk, SoPQ.mat_mk]
      calc Mᵀ * (M * X.mat * Mᵀ) * M = (Mᵀ * M) * X.mat * (Mᵀ * M) := by noncomm_ring
        _ = X.mat := by rw [hMtM, Matrix.one_mul, Matrix.mul_one]
    right_inv := fun X ↦ SoPQ.ext <| by
      rw [SoPQ.mat_mk, SoPQ.mat_mk]
      calc M * (Mᵀ * X.mat * M) * Mᵀ = (M * Mᵀ) * X.mat * (M * Mᵀ) := by noncomm_ring
        _ = X.mat := by rw [hMMt, Matrix.one_mul, Matrix.mul_one]
    map_add' := fun X Y ↦ SoPQ.ext <| by
      rw [SoPQ.mat_mk, SoPQ.mat_add, SoPQ.mat_add, SoPQ.mat_mk, SoPQ.mat_mk]; noncomm_ring
    map_smul' := fun c X ↦ SoPQ.ext <| by
      rw [SoPQ.mat_mk, SoPQ.mat_smul, SoPQ.mat_smul, SoPQ.mat_mk, RingHom.id_apply,
        Matrix.mul_smul, Matrix.smul_mul]
    map_lie' := fun {X Y} ↦ SoPQ.ext <| by
      rw [SoPQ.mat_mk, SoPQ.mat_lie, SoPQ.mat_lie, SoPQ.mat_mk, SoPQ.mat_mk]
      calc M * (X.mat * Y.mat - Y.mat * X.mat) * Mᵀ
          = M * X.mat * (Mᵀ * M) * Y.mat * Mᵀ - M * Y.mat * (Mᵀ * M) * X.mat * Mᵀ := by
            rw [hMtM, Matrix.mul_one, Matrix.mul_one]; noncomm_ring
        _ = (M * X.mat * Mᵀ) * (M * Y.mat * Mᵀ) - (M * Y.mat * Mᵀ) * (M * X.mat * Mᵀ) := by
            noncomm_ring }

/-- Induced linear isometry `soPQPEquiv p p B ↦ soPQPEquiv p p (U * B * Vᵀ)` on
`(soPQPair p p).p`. -/
def conjSoPP_p {p : ℕ} {U V : Matrix (Fin p) (Fin p) ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) :
    (soPQPair p p).p ≃ₗᵢ[ℝ] (soPQPair p p).p :=
  let hU' : U * Uᵀ = 1 := mul_eq_one_comm.mp hU
  let hV' : V * Vᵀ = 1 := mul_eq_one_comm.mp hV
  let linB : Matrix (Fin p) (Fin p) ℝ ≃ₗ[ℝ] Matrix (Fin p) (Fin p) ℝ :=
    { toFun := fun B ↦ U * B * Vᵀ
      invFun := fun B ↦ Uᵀ * B * V
      left_inv := fun B ↦ by
        calc Uᵀ * (U * B * Vᵀ) * V = (Uᵀ * U) * B * (Vᵀ * V) := by noncomm_ring
          _ = B := by rw [hU, hV, Matrix.one_mul, Matrix.mul_one]
      right_inv := fun B ↦ by
        calc U * (Uᵀ * B * V) * Vᵀ = (U * Uᵀ) * B * (V * Vᵀ) := by noncomm_ring
          _ = B := by rw [hU', hV', Matrix.one_mul, Matrix.mul_one]
      map_add' := fun _ _ ↦ by noncomm_ring
      map_smul' := fun _ _ ↦ by simp }
  LinearEquiv.isometryOfInner (((soPQPEquiv p p).symm.trans linB).trans (soPQPEquiv p p))
    fun X Y ↦ by
      obtain ⟨B, rfl⟩ := (soPQPEquiv p p).surjective X
      obtain ⟨C, rfl⟩ := (soPQPEquiv p p).surjective Y
      simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
      have hlin (D : Matrix (Fin p) (Fin p) ℝ) : linB D = U * D * Vᵀ := rfl
      rw [hlin, hlin, inner_soPQPEquiv, inner_soPQPEquiv]
      have heq : (U * B * Vᵀ)ᵀ * (U * C * Vᵀ) = V * (Bᵀ * C) * Vᵀ := by
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
        calc V * (Bᵀ * Uᵀ) * (U * C * Vᵀ) = V * Bᵀ * (Uᵀ * U) * C * Vᵀ := by noncomm_ring
          _ = V * (Bᵀ * C) * Vᵀ := by rw [hU, Matrix.mul_one]; noncomm_ring
      rw [heq, Matrix.trace_mul_comm (V * (Bᵀ * C)) Vᵀ, ← Matrix.mul_assoc Vᵀ V, hV, Matrix.one_mul]

@[simp]
theorem conjSoPP_coe_p {p : ℕ} {U V : Matrix (Fin p) (Fin p) ℝ} (hU : Uᵀ * U = 1)
    (hV : Vᵀ * V = 1) (B : Matrix (Fin p) (Fin p) ℝ) :
    conjSoPP hU hV (soPQPEquiv p p B : SoPQ p p) =
      (soPQPEquiv p p (U * B * Vᵀ) : SoPQ p p) := by
  apply SoPQ.ext
  have hconj : (conjSoPP hU hV (soPQPEquiv p p B : SoPQ p p)).mat =
      Matrix.fromBlocks U 0 0 V * (soPQPEquiv p p B).1.mat * (Matrix.fromBlocks U 0 0 V)ᵀ := by
    dsimp [conjSoPP]; rw [SoPQ.mat_mk]
  rw [hconj]
  simp [soPQPEquiv_mat, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.transpose_mul, Matrix.mul_assoc]

theorem splitOrth_charpoly_opF_conj {p : ℕ} {U V : Matrix (Fin p) (Fin p) ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (B : Matrix (Fin p) (Fin p) ℝ) :
    ((soPQPair p p).opF (soPQPEquiv p p (U * B * Vᵀ))).charpoly =
      ((soPQPair p p).opF (soPQPEquiv p p B)).charpoly ∧
    (soPQPair p p).discriminant (splitOrthCartan p) (soPQPEquiv p p (U * B * Vᵀ)) =
      (soPQPair p p).discriminant (splitOrthCartan p) (soPQPEquiv p p B) := by
  let e := (conjSoPP_p hU hV).toLinearEquiv
  have he_apply (C : Matrix (Fin p) (Fin p) ℝ) :
      e (soPQPEquiv p p C) = soPQPEquiv p p (U * C * Vᵀ) := by simp [e, conjSoPP_p]
  have hop : (soPQPair p p).opF (soPQPEquiv p p (U * B * Vᵀ)) =
      e.conj ((soPQPair p p).opF (soPQPEquiv p p B)) := by
    apply LinearMap.ext; intro Y
    obtain ⟨C, hYC⟩ := (soPQPEquiv p p).surjective (e.symm Y)
    have hY : Y = e (soPQPEquiv p p C) := by rw [hYC, e.apply_symm_apply]
    rw [hY, LinearEquiv.conj_apply_apply, e.symm_apply_apply]
    apply Subtype.ext
    rw [he_apply C, SymmetricLiePair.coe_opF_apply, ← conjSoPP_coe_p hU hV B,
      ← conjSoPP_coe_p hU hV C, ← (conjSoPP hU hV).map_lie, ← (conjSoPP hU hV).map_lie,
      ← SymmetricLiePair.coe_opF_apply]
    obtain ⟨D, hD⟩ := (soPQPEquiv p p).surjective
      ((soPQPair p p).opF (soPQPEquiv p p B) (soPQPEquiv p p C))
    rw [← hD, conjSoPP_coe_p hU hV D, ← he_apply D]
  have hcp : ((soPQPair p p).opF (soPQPEquiv p p (U * B * Vᵀ))).charpoly =
      ((soPQPair p p).opF (soPQPEquiv p p B)).charpoly := by rw [hop, LinearEquiv.charpoly_conj]
  exact ⟨hcp, by simp only [SymmetricLiePair.discriminant_def, SymmetricLiePair.polyP_def, hcp]⟩

/-- Signed characteristic polynomial coefficient `a_k(X)` of `ad X` on a Lie algebra `g`
(`main.tex:1036-1041`). -/
noncomputable def lieCharCoeff (g : Type*) [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g]
    (k : ℕ) (X : g) : ℝ :=
  (-1 : ℝ) ^ k * (LieAlgebra.ad ℝ g X).charpoly.coeff (Module.finrank ℝ g - k)

/-- **§2.3.3 Lie Algebra Discriminant Identity (`main.tex:1032-1041`)**: for every `X ∈ p` in
`so(p, p)`, the symmetric-pair discriminant `D(X)` equals the Lie-algebra discriminant
`a_{m - p}(X)` (`m = dim so(p, p)`, `l' = p`). -/
theorem splitOrth_discriminant_eq_lieDiscr {p : ℕ} (X : (soPQPair p p).p) :
    (soPQPair p p).discriminant (splitOrthCartan p) X =
      lieCharCoeff (SoPQ p p) (Module.finrank ℝ (SoPQ p p) - p) (X : SoPQ p p) := by
  obtain ⟨B, rfl⟩ := (soPQPEquiv p p).surjective X
  obtain ⟨U, V, d, hU, hV, rfl⟩ := exists_orthogonal_svd B
  have hD_inv := (splitOrth_charpoly_opF_conj hU hV (Matrix.diagonal d)).2
  have had_conj : (LieAlgebra.ad ℝ (SoPQ p p)
      (soPQPEquiv p p (U * Matrix.diagonal d * Vᵀ) : SoPQ p p)).charpoly =
      (LieAlgebra.ad ℝ (SoPQ p p) (splitOrthDiagMap p d : SoPQ p p)).charpoly := by
    let e := (conjSoPP hU hV).toLinearEquiv
    have heq : LieAlgebra.ad ℝ (SoPQ p p)
        (soPQPEquiv p p (U * Matrix.diagonal d * Vᵀ) : SoPQ p p) =
        e.conj (LieAlgebra.ad ℝ (SoPQ p p) (splitOrthDiagMap p d : SoPQ p p)) := by
      apply LinearMap.ext; intro Y; obtain ⟨Z, rfl⟩ := e.surjective Y
      have hdiag : (soPQPEquiv p p (Matrix.diagonal d) : SoPQ p p) =
          (splitOrthDiagMap p d : SoPQ p p) := by simp [splitOrthDiagMap, soPQDiagMap_apply]
      rw [LinearEquiv.conj_apply_apply, e.symm_apply_apply, LieAlgebra.ad_apply,
        LieAlgebra.ad_apply, ← conjSoPP_coe_p hU hV (Matrix.diagonal d), hdiag]
      exact ((conjSoPP hU hV).map_lie _ Z).symm
    rw [heq, LinearEquiv.charpoly_conj]
  have hdiag_eq : soPQPEquiv p p (Matrix.diagonal d) = splitOrthDiagMap p d := by
    simp [splitOrthDiagMap, soPQDiagMap_apply]
  rw [hD_inv, hdiag_eq, (splitOrth_discriminant_diag_and_det_opG d).1]
  dsimp only [lieCharCoeff]
  have hm_ge : p ≤ Module.finrank ℝ (SoPQ p p) := by have := splitOrth_dim_identity p; omega
  have hsub : Module.finrank ℝ (SoPQ p p) - (Module.finrank ℝ (SoPQ p p) - p) = p := by omega
  have heven : Even (Module.finrank ℝ (SoPQ p p) - p) := by
    have := splitOrth_dim_identity p; refine ⟨2 * (p * (p - 1) / 2), ?_⟩; omega
  have hcoeff0 (Q : Polynomial ℝ) : (Polynomial.X ^ p * Q).coeff p = Q.eval 0 := by
    rw [mul_comm, ← Polynomial.coeff_zero_eq_eval_zero]
    have h := Polynomial.coeff_mul_X_pow Q p 0; rwa [zero_add] at h
  rw [had_conj, hsub, heven.neg_one_pow, one_mul, splitOrth_charpoly_ad, hcoeff0,
    Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun ⟨i, j⟩ _ ↦ ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C]
  ring

/-! ### §2.9.3 Basic invariants, polynomial Jacobian, and `‖∇P₁ ∧ ⋯ ∧ ∇Pₚ‖² = D` on all of `p` -/

/-- Matrix of coordinate variables `X_{(r, s)}` over `MvPolynomial (Fin p × Fin p) ℝ`. -/
def splitVarMat (p : ℕ) : Matrix (Fin p) (Fin p) (MvPolynomial (Fin p × Fin p) ℝ) :=
  Matrix.of fun r s ↦ MvPolynomial.X (r, s)

/-- Fundamental `SO(p) × SO(p)`-invariant polynomials `P_j(B)` (`main.tex:1524-1525`):
`Tr((B Bᵀ)^{j+1}) / (2(j+1))` for `j + 1 < p`, and `det B` for `j + 1 = p`. -/
noncomputable def splitOrthInvariantMvPoly (p : ℕ) (j : Fin p) :
    MvPolynomial (Fin p × Fin p) ℝ :=
  if (j : ℕ) + 1 < p then
    MvPolynomial.C (1 / (2 * ((j : ℝ) + 1))) *
      Matrix.trace ((splitVarMat p * (splitVarMat p)ᵀ) ^ ((j : ℕ) + 1))
  else (splitVarMat p).det

/-- Orthonormal basis of `(soPQPair p p).p` indexed by `Fin p × Fin p` via standard matrix units. -/
noncomputable def splitOrthPBasis (p : ℕ) :
    OrthonormalBasis (Fin p × Fin p) ℝ (soPQPair p p).p :=
  let matCoord : Matrix (Fin p) (Fin p) ℝ ≃ₗ[ℝ] (Fin p × Fin p → ℝ) :=
    { toFun := fun B q ↦ B q.1 q.2, invFun := fun f ↦ Matrix.of fun r s ↦ f (r, s),
      left_inv := fun _ ↦ Matrix.ext fun _ _ ↦ rfl, right_inv := fun _ ↦ funext fun ⟨_, _⟩ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  OrthonormalBasis.ofRepr <| LinearEquiv.isometryOfInner
    (((soPQPEquiv p p).symm.trans matCoord).trans
      (EuclideanSpace.equiv (Fin p × Fin p) ℝ).symm.toLinearEquiv)
    fun X Y ↦ by
      obtain ⟨B, rfl⟩ := (soPQPEquiv p p).surjective X
      obtain ⟨C, rfl⟩ := (soPQPEquiv p p).surjective Y
      symm
      rw [inner_soPQPEquiv, Matrix.trace, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        dotProduct, Fintype.sum_prod_type]
      simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, Matrix.diag_apply,
        Matrix.mul_apply, Matrix.transpose_apply]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by
        change B r s * C r s = C r s * B r s; ring

@[simp]
theorem splitOrthPBasis_repr_apply {p : ℕ} (B : Matrix (Fin p) (Fin p) ℝ) (q : Fin p × Fin p) :
    (splitOrthPBasis p).repr (soPQPEquiv p p B) q = B q.1 q.2 := by
  change ((soPQPEquiv p p).symm (soPQPEquiv p p B)) q.1 q.2 = B q.1 q.2
  rw [LinearEquiv.symm_apply_apply]

/-- Fundamental invariants `P_j : (soPQPair p p).p → ℝ` (`main.tex:1524-1525`). -/
noncomputable def splitOrthInvariantFun (p : ℕ) (j : Fin p) (X : (soPQPair p p).p) : ℝ :=
  MvPolynomial.eval ((splitOrthPBasis p).repr X) (splitOrthInvariantMvPoly p j)

theorem splitOrthInvariantFun_apply {p : ℕ} (j : Fin p) (B : Matrix (Fin p) (Fin p) ℝ) :
    splitOrthInvariantFun p j (soPQPEquiv p p B) =
      if (j : ℕ) + 1 < p then (1 / (2 * ((j : ℝ) + 1))) * Matrix.trace ((B * Bᵀ) ^ ((j : ℕ) + 1))
      else B.det := by
  dsimp only [splitOrthInvariantFun, splitOrthInvariantMvPoly]
  let ev := MvPolynomial.eval ((splitOrthPBasis p).repr (soPQPEquiv p p B))
  have hmap : ev.mapMatrix (splitVarMat p) = B := by ext r s; simp [ev, splitVarMat]
  have hmapT : ev.mapMatrix (splitVarMat p)ᵀ = Bᵀ := by ext r s; simp [ev, splitVarMat]
  split_ifs with hj
  · rw [map_mul, MvPolynomial.eval_C]; congr 1
    have hpow : ev.mapMatrix ((splitVarMat p * (splitVarMat p)ᵀ) ^ ((j : ℕ) + 1)) =
        (B * Bᵀ) ^ ((j : ℕ) + 1) := by rw [map_pow, map_mul, hmap, hmapT]
    simp only [Matrix.trace, Matrix.diag_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ congrFun (congrFun hpow i) i
  · exact (RingHom.map_det ev (splitVarMat p)).trans (congrArg Matrix.det hmap)

/-- Restricted Cartan polynomials `Q_j` on `ℝᵖ` (`main.tex:1528-1530`). -/
noncomputable def splitOrthCartanPoly (p : ℕ) (j : Fin p) : MvPolynomial (Fin p) ℝ :=
  if (j : ℕ) + 1 < p then
    MvPolynomial.C (1 / (2 * ((j : ℝ) + 1))) * ∑ i : Fin p, MvPolynomial.X i ^ (2 * ((j : ℕ) + 1))
  else ∏ i : Fin p, MvPolynomial.X i

theorem splitOrthInvariantFun_diag {p : ℕ} (j : Fin p) (x : Fin p → ℝ) :
    splitOrthInvariantFun p j (splitOrthDiagMap p x) =
      MvPolynomial.eval x (splitOrthCartanPoly p j) := by
  have hmap : splitOrthDiagMap p x = soPQPEquiv p p (Matrix.diagonal x) := by
    simp [splitOrthDiagMap, soPQDiagMap_apply]
  rw [hmap, splitOrthInvariantFun_apply, splitOrthCartanPoly]
  split_ifs with hj
  · rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, map_mul, MvPolynomial.eval_C,
      map_sum]; congr 1
    rw [Matrix.diagonal_pow, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.diag_apply, Matrix.diagonal_apply_eq, Pi.pow_apply, map_pow,
      MvPolynomial.eval_X]
    rw [← sq, ← pow_mul]
  · rw [Matrix.det_diagonal, map_prod]
    exact Finset.prod_congr rfl fun i _ ↦ (MvPolynomial.eval_X i).symm

private lemma pderiv_prod_X {p : ℕ} (i : Fin p) :
    ∀ s : Finset (Fin p), i ∈ s →
      MvPolynomial.pderiv i (∏ k ∈ s, MvPolynomial.X k : MvPolynomial (Fin p) ℝ) =
        ∏ k ∈ s.erase i, MvPolynomial.X k := by
  have h0 : ∀ u : Finset (Fin p), i ∉ u →
      MvPolynomial.pderiv i (∏ k ∈ u, MvPolynomial.X k : MvPolynomial (Fin p) ℝ) = 0 := by
    intro u; refine Finset.induction_on u (by simp) fun b w hb ihw hni ↦ ?_
    have hbi : b ≠ i := fun h ↦ hni (Finset.mem_insert.mpr (Or.inl h.symm))
    have hni_w : i ∉ w := fun h ↦ hni (Finset.mem_insert_of_mem h)
    rw [Finset.prod_insert hb, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_of_ne hbi,
      ihw hni_w]; simp
  intro s; refine Finset.induction_on s (by simp) fun a t ha iht his ↦ ?_
  rw [Finset.prod_insert ha, MvPolynomial.pderiv_mul]
  rcases Finset.mem_insert.mp his with rfl | hit
  · rw [h0 t ha, MvPolynomial.pderiv_X_self, Finset.erase_insert ha]; ring
  · have hia : a ≠ i := fun h ↦ ha (h ▸ hit)
    have hna : a ∉ t.erase i := fun h ↦ ha (Finset.mem_of_mem_erase h)
    rw [MvPolynomial.pderiv_X_of_ne hia, iht hit, Finset.erase_insert_of_ne hia,
      Finset.prod_insert hna]; ring

private lemma pderiv_splitOrthCartanPoly {p : ℕ} (i j : Fin p) :
    MvPolynomial.pderiv i (splitOrthCartanPoly p j) =
      if (j : ℕ) + 1 < p then MvPolynomial.X i ^ (2 * (j : ℕ) + 1)
      else ∏ k ∈ Finset.univ.erase i, MvPolynomial.X k := by
  dsimp only [splitOrthCartanPoly]; split_ifs with hj
  · simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul, zero_add, map_sum]
    rw [Finset.sum_eq_single i]
    · rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self, mul_one]
      have hexp : 2 * ((j : ℕ) + 1) - 1 = 2 * (j : ℕ) + 1 := by omega
      rw [hexp]
      have hne : (2 * ((j : ℝ) + 1)) ≠ 0 := by positivity
      have hcast : ((2 * ((j : ℕ) + 1) : ℕ) : MvPolynomial (Fin p) ℝ) =
          MvPolynomial.C (2 * ((j : ℝ) + 1)) := by
        rw [← map_natCast MvPolynomial.C]; congr 1; push_cast; ring
      have hmul : MvPolynomial.C (1 / (2 * ((j : ℝ) + 1))) *
          ((2 * ((j : ℕ) + 1) : ℕ) : MvPolynomial (Fin p) ℝ) = 1 := by
        rw [hcast, ← map_mul, one_div_mul_cancel hne, map_one]
      linear_combination MvPolynomial.X i ^ (2 * (j : ℕ) + 1) * hmul
    · intro r _ hri; rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_of_ne hri, mul_zero]
    · exact fun h ↦ absurd (Finset.mem_univ i) h
  · exact pderiv_prod_X i Finset.univ (Finset.mem_univ i)

/-- **§2.9.3 Squared Polynomial Jacobian Identity (`main.tex:1535-1547`)**:
`J(x_1, ..., x_p)^2 = ∏_{i < j} (x_i^2 - x_j^2)^2`. -/
theorem eval_jacPoly_splitOrthCartanPoly_sq {p : ℕ} (x : Fin p → ℝ) :
    (MvPolynomial.eval x (jacPoly (splitOrthCartanPoly p))) ^ 2 =
      ∏ q ∈ ((Finset.univ ×ˢ Finset.univ : Finset (Fin p × Fin p)).filter fun q ↦ q.1 < q.2),
        (x q.1 ^ 2 - x q.2 ^ 2) ^ 2 := by
  by_cases hp0 : p = 0
  · subst hp0
    have hS : ((Finset.univ ×ˢ Finset.univ : Finset (Fin 0 × Fin 0)).filter fun q ↦ q.1 < q.2) =
        ∅ := Finset.eq_empty_of_isEmpty _
    rw [hS, Finset.prod_empty, jacPoly_def, Matrix.det_isEmpty, map_one, one_pow]
  have hp : 1 ≤ p := Nat.pos_of_ne_zero hp0
  let σ : Equiv.Perm (Fin p) :=
    { toFun := fun j ↦ if h : (j : ℕ) + 1 < p then ⟨(j : ℕ) + 1, h⟩ else ⟨0, hp⟩
      invFun := fun k ↦ if (k : ℕ) = 0 then ⟨p - 1, by omega⟩ else ⟨(k : ℕ) - 1, by omega⟩
      left_inv := fun j ↦ by
        by_cases h : (j : ℕ) + 1 < p
        · simp [h]
        · have hj_eq : (j : ℕ) = p - 1 := by omega
          simp only [h, ↓reduceDIte, ↓reduceIte]; exact Fin.ext hj_eq.symm
      right_inv := fun k ↦ by
        by_cases hk : (k : ℕ) = 0
        · have hnot : ¬ (p - 1 + 1 < p) := by omega
          simp only [hk, ↓reduceIte, hnot, ↓reduceDIte]; exact Fin.ext hk.symm
        · have hlt : (k : ℕ) - 1 + 1 < p := by omega
          simp only [hk, ↓reduceIte, hlt, ↓reduceDIte]; apply Fin.ext; dsimp; omega }
  let Pprod : MvPolynomial (Fin p) ℝ := ∏ k : Fin p, MvPolynomial.X k
  have hPprod_ne : Pprod ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦ MvPolynomial.X_ne_zero k
  let Jmat : Matrix (Fin p) (Fin p) (MvPolynomial (Fin p) ℝ) :=
    Matrix.of fun i j ↦ MvPolynomial.pderiv i (splitOrthCartanPoly p j)
  let Vmat : Matrix (Fin p) (Fin p) (MvPolynomial (Fin p) ℝ) :=
    Matrix.vandermonde fun i : Fin p ↦ MvPolynomial.X i ^ 2
  let Pσ : Matrix (Fin p) (Fin p) (MvPolynomial (Fin p) ℝ) :=
    Matrix.of fun a b ↦ if a = σ b then 1 else 0
  have hPσ_orth : Pσᵀ * Pσ = 1 := by
    apply Matrix.ext; intro a b; rw [Matrix.mul_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ a)]
    · dsimp [Pσ]; simp [σ.injective.eq_iff]
    · intro k _ hka; dsimp [Pσ]; simp [hka]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  let Dcol : Fin p → MvPolynomial (Fin p) ℝ := fun j ↦ if (j : ℕ) + 1 < p then 1 else Pprod
  have hmat_eq : Matrix.diagonal MvPolynomial.X * Jmat =
      Vmat * Pσ * Matrix.diagonal Dcol := by
    apply Matrix.ext; intro i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.mul_apply, Finset.sum_eq_single (σ j)]
    · dsimp only [Jmat, Vmat, Pσ, Dcol, Matrix.of_apply]
      simp only [↓reduceIte, mul_one, pderiv_splitOrthCartanPoly]
      by_cases hj : (j : ℕ) + 1 < p
      · have hσ : (σ j : ℕ) = (j : ℕ) + 1 := by simp [σ, hj]
        simp only [hj, ↓reduceIte, Matrix.vandermonde_apply, hσ, mul_one]
        calc (MvPolynomial.X i : MvPolynomial (Fin p) ℝ) * MvPolynomial.X i ^ (2 * (j : ℕ) + 1)
            = MvPolynomial.X i ^ (2 * ((j : ℕ) + 1)) := by
              rw [← pow_succ']; exact congrArg _ (by omega)
          _ = (MvPolynomial.X i ^ 2) ^ ((j : ℕ) + 1) := by rw [← pow_mul]
      · have hσ : (σ j : ℕ) = 0 := by simp [σ, hj]
        simp only [hj, ↓reduceIte, Matrix.vandermonde_apply, hσ, pow_zero, one_mul, Pprod]
        exact Finset.mul_prod_erase Finset.univ MvPolynomial.X (Finset.mem_univ i)
    · intro k _ hkj; dsimp [Pσ]; simp [hkj]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  have hdet_eq := congrArg Matrix.det hmat_eq
  rw [Matrix.det_mul, Matrix.det_diagonal, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_diagonal] at hdet_eq
  have hprod_Dcol : (∏ j : Fin p, Dcol j) = Pprod := by
    rw [Finset.prod_eq_single ⟨p - 1, by omega⟩]
    · have hnot : ¬ (p - 1 + 1 < p) := by omega
      simp [Dcol, hnot]
    · intro j _ hne
      have hj : (j : ℕ) + 1 < p := by
        have hval : (j : ℕ) ≠ p - 1 := fun hv ↦ hne (Fin.ext hv); omega
      simp [Dcol, hj]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  rw [hprod_Dcol] at hdet_eq
  have hjac_eq : jacPoly (splitOrthCartanPoly p) = Vmat.det * Pσ.det := by
    rw [jacPoly_def]
    exact mul_left_cancel₀ hPprod_ne (hdet_eq.trans (mul_comm _ Pprod))
  have hPσ_sq : (MvPolynomial.eval x Pσ.det) ^ 2 = 1 := by
    have h1 := congrArg (fun M ↦ MvPolynomial.eval x M.det) hPσ_orth
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, map_mul, map_one] at h1; nlinarith
  rw [hjac_eq, map_mul, mul_pow, hPσ_sq, mul_one, RingHom.map_det (MvPolynomial.eval x) Vmat]
  have hV_eval : (MvPolynomial.eval x).mapMatrix Vmat = Matrix.vandermonde (fun i ↦ x i ^ 2) := by
    ext i j; simp [Vmat, Matrix.vandermonde_apply]
  rw [hV_eval, Matrix.det_vandermonde]
  set S := ((Finset.univ ×ˢ Finset.univ : Finset (Fin p × Fin p)).filter fun q ↦ q.1 < q.2)
  have hprod_S : (∏ i : Fin p, ∏ j ∈ Finset.Ioi i, (x j ^ 2 - x i ^ 2)) =
      ∏ q ∈ S, (x q.2 ^ 2 - x q.1 ^ 2) := by
    symm; dsimp only [S]; rw [Finset.prod_filter, Finset.prod_product]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Finset.prod_filter]; refine Finset.prod_congr ?_ fun _ _ ↦ rfl; ext j; simp
  rw [hprod_S, ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun q _ ↦ by ring

/-- Orthonormal basis of `splitOrthCartan p` induced by the standard coordinate vectors. -/
noncomputable def splitOrthCartanBasis (p : ℕ) :
    OrthonormalBasis (Fin p) ℝ (splitOrthCartan p) :=
  let e : (Fin p → ℝ) ≃ₗ[ℝ] splitOrthCartan p :=
    LinearEquiv.ofInjective (soPQDiagMap le_rfl) (soPQDiagMap_injective le_rfl)
  let eIso : splitOrthCartan p ≃ₗ[ℝ] EuclideanSpace ℝ (Fin p) :=
    e.symm.trans (EuclideanSpace.equiv (Fin p) ℝ).symm.toLinearEquiv
  OrthonormalBasis.ofRepr <| LinearEquiv.isometryOfInner eIso fun a b ↦ by
    obtain ⟨x, rfl⟩ := exists_mkSplitCartan a; obtain ⟨y, rfl⟩ := exists_mkSplitCartan b
    have he (z : Fin p → ℝ) : (eIso ⟨splitOrthDiagMap p z, ⟨z, rfl⟩⟩).ofLp = z :=
      e.symm_apply_apply z
    symm
    change ⟪splitOrthDiagMap p x, splitOrthDiagMap p y⟫_ℝ = _
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, he x, he y, dotProduct]
    simp only [splitOrthDiagMap, soPQDiagMap_apply, inner_soPQPEquiv,
      soPQDiagB_self_eq_diagonal, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
      Matrix.trace, Matrix.diag_apply, Matrix.diagonal_apply_eq]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm (x i) (y i)

@[simp]
theorem splitOrthCartanBasis_repr_diag {p : ℕ} (x : Fin p → ℝ) :
    ((splitOrthCartanBasis p).repr ⟨splitOrthDiagMap p x, ⟨x, rfl⟩⟩).ofLp = x := by
  change ((LinearEquiv.ofInjective (soPQDiagMap le_rfl) (soPQDiagMap_injective le_rfl)).symm
    ⟨soPQDiagMap le_rfl x, ⟨x, rfl⟩⟩) = x
  exact (LinearEquiv.ofInjective (soPQDiagMap le_rfl)
    (soPQDiagMap_injective le_rfl)).symm_apply_apply x

private lemma conj_trace_pow_eq {p : ℕ} {U V : Matrix (Fin p) (Fin p) ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (B : Matrix (Fin p) (Fin p) ℝ) (k : ℕ) :
    Matrix.trace (((U * B * Vᵀ) * (U * B * Vᵀ)ᵀ) ^ k) = Matrix.trace ((B * Bᵀ) ^ k) := by
  have hBB : (U * B * Vᵀ) * (U * B * Vᵀ)ᵀ = U * (B * Bᵀ) * Uᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
    calc U * B * Vᵀ * (V * (Bᵀ * Uᵀ)) = U * B * (Vᵀ * V) * Bᵀ * Uᵀ := by noncomm_ring
      _ = U * (B * Bᵀ) * Uᵀ := by rw [hV, Matrix.mul_one]; noncomm_ring
  have hpow : ∀ m : ℕ, (U * (B * Bᵀ) * Uᵀ) ^ m = U * (B * Bᵀ) ^ m * Uᵀ := by
    intro m; induction m with
    | zero => simp [mul_eq_one_comm.mp hU]
    | succ m ih =>
      rw [pow_succ, ih, pow_succ]
      calc U * (B * Bᵀ) ^ m * Uᵀ * (U * (B * Bᵀ) * Uᵀ)
          = U * (B * Bᵀ) ^ m * (Uᵀ * U) * (B * Bᵀ) * Uᵀ := by noncomm_ring
        _ = U * ((B * Bᵀ) ^ m * (B * Bᵀ)) * Uᵀ := by rw [hU, Matrix.mul_one]; noncomm_ring
  rw [hBB, hpow k, Matrix.trace_mul_comm (U * (B * Bᵀ) ^ k) Uᵀ, ← Matrix.mul_assoc Uᵀ U, hU,
    Matrix.one_mul]

private lemma splitOrth_gradWedgeNormSq_conj {p : ℕ} {U V : Matrix (Fin p) (Fin p) ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (X : (soPQPair p p).p) :
    gradWedgeNormSq (splitOrthInvariantFun p) (conjSoPP_p hU hV X) =
      gradWedgeNormSq (splitOrthInvariantFun p) X := by
  let g := conjSoPP_p hU hV
  let f' : Fin p → (soPQPair p p).p → ℝ := fun j Y ↦ splitOrthInvariantFun p j (g Y)
  have hdiff (j : Fin p) : Differentiable ℝ (splitOrthInvariantFun p j) :=
    differentiable_mvPolynomial_eval (splitOrthPBasis p) (splitOrthInvariantMvPoly p j)
  have hgram_g : gradGramMatrix f' X = gradGramMatrix (splitOrthInvariantFun p) (g X) := by
    ext i j; simp only [gradGramMatrix_apply]
    have hi := (hasGradientAt_comp_linearIsometryEquiv g (hdiff i (g X)).hasGradientAt).gradient
    have hj := (hasGradientAt_comp_linearIsometryEquiv g (hdiff j (g X)).hasGradientAt).gradient
    change gradient (f' i) X = _ at hi; change gradient (f' j) X = _ at hj
    rw [hi, hj, g.symm.inner_map_map]
  let c : Fin p → ℝ := fun j ↦ if (j : ℕ) + 1 < p then 1 else U.det * V.det
  have hc_sq (j : Fin p) : c j ^ 2 = 1 := by
    have hU2 : U.det ^ 2 = 1 := by
      have := congrArg Matrix.det hU; rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one]
        at this; nlinarith
    have hV2 : V.det ^ 2 = 1 := by
      have := congrArg Matrix.det hV; rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one]
        at this; nlinarith
    dsimp only [c]; split_ifs
    · norm_num
    · rw [mul_pow, hU2, hV2, mul_one]
  have hf'_eq (j : Fin p) : f' j = fun Y ↦ c j * splitOrthInvariantFun p j Y := by
    ext Y; obtain ⟨B, rfl⟩ := (soPQPEquiv p p).surjective Y
    have hgB : g (soPQPEquiv p p B) = soPQPEquiv p p (U * B * Vᵀ) := by simp [g, conjSoPP_p]
    dsimp only [f', c]; rw [hgB, splitOrthInvariantFun_apply, splitOrthInvariantFun_apply]
    split_ifs with hj
    · rw [one_mul, conj_trace_pow_eq hU hV B ((j : ℕ) + 1)]
    · rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]; ring
  have hgrad_scale (j : Fin p) :
      gradient (f' j) X = c j • gradient (splitOrthInvariantFun p j) X := by
    rw [hf'_eq j]
    refine (hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient
    refine ((hasGradientAt_iff_hasFDerivAt.mp (hdiff j X).hasGradientAt).const_smul
      (c j)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp
  have hgram_scale : gradGramMatrix f' X =
      Matrix.diagonal c * gradGramMatrix (splitOrthInvariantFun p) X * Matrix.diagonal c := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, gradGramMatrix_apply, gradGramMatrix_apply,
      hgrad_scale i, hgrad_scale j, real_inner_smul_left, real_inner_smul_right]
    ring
  rw [gradWedgeNormSq_eq_det_gradGramMatrix, gradWedgeNormSq_eq_det_gradGramMatrix, ← hgram_g,
    hgram_scale, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
  have hprod_sq : (∏ j : Fin p, c j) * (∏ j : Fin p, c j) = 1 := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun j _ ↦ by rw [← sq, hc_sq j]
  linear_combination (gradGramMatrix (splitOrthInvariantFun p) X).det * hprod_sq

private lemma splitOrth_gradient_mem_cartan {p : ℕ} (j : Fin p) (x : Fin p → ℝ) :
    gradient (splitOrthInvariantFun p j) (splitOrthDiagMap p x) ∈ splitOrthCartan p := by
  have hdiff : Differentiable ℝ (splitOrthInvariantFun p j) :=
    differentiable_mvPolynomial_eval (splitOrthPBasis p) (splitOrthInvariantMvPoly p j)
  let G := gradient (splitOrthInvariantFun p j) (splitOrthDiagMap p x)
  obtain ⟨M, hGM⟩ := (soPQPEquiv p p).surjective G
  have hM_off : ∀ r s : Fin p, r ≠ s → M r s = 0 := fun r s hrs ↦ by
    let D : Matrix (Fin p) (Fin p) ℝ := Matrix.diagonal fun k ↦ if k = r then -1 else 1
    have hD_orth : Dᵀ * D = 1 := by
      rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]; ext a b
      by_cases hab : a = b <;> [ (subst hab; simp; split_ifs <;> norm_num); simp [hab] ]
    let g := conjSoPP_p hD_orth hD_orth
    have hg_apply (B : Matrix (Fin p) (Fin p) ℝ) :
        g (soPQPEquiv p p B) = soPQPEquiv p p (D * B * Dᵀ) := by simp [g, conjSoPP_p]
    have hg_inv : ∀ Y, splitOrthInvariantFun p j (g Y) = splitOrthInvariantFun p j Y := fun Y ↦ by
      obtain ⟨B, rfl⟩ := (soPQPEquiv p p).surjective Y
      rw [hg_apply, splitOrthInvariantFun_apply, splitOrthInvariantFun_apply]
      split_ifs with hj
      · rw [conj_trace_pow_eq hD_orth hD_orth B ((j : ℕ) + 1)]
      · rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
        have hD2 := congrArg Matrix.det hD_orth
        rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hD2
        linear_combination B.det * hD2
    have hg_fix : g (splitOrthDiagMap p x) = splitOrthDiagMap p x := by
      have hdx : splitOrthDiagMap p x = soPQPEquiv p p (Matrix.diagonal x) := by
        simp [splitOrthDiagMap, soPQDiagMap_apply]
      rw [hdx, hg_apply]
      congr 1; rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_mul_diagonal]; ext k m
      by_cases hkm : k = m <;> [ (subst hkm; simp; split_ifs <;> ring); simp [hkm] ]
    have hgrad_eq := gradient_comp_linearIsometryEquiv g
      (hg_fix.symm ▸ hdiff (splitOrthDiagMap p x)) hg_inv
    rw [hg_fix] at hgrad_eq; change G = g G at hgrad_eq; rw [← hGM, hg_apply] at hgrad_eq
    have hmat := congrFun (congrFun ((soPQPEquiv p p).injective hgrad_eq) r) s
    dsimp only [D] at hmat
    rw [Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul] at hmat
    simp only [↓reduceIte, hrs.symm] at hmat; linarith
  refine ⟨fun i ↦ M i i, ?_⟩
  change splitOrthDiagMap p (fun i ↦ M i i) = G; rw [← hGM]
  have hdiag : splitOrthDiagMap p (fun i ↦ M i i) =
      soPQPEquiv p p (Matrix.diagonal fun i ↦ M i i) := by
    simp [splitOrthDiagMap, soPQDiagMap_apply]
  rw [hdiag]; congr 1; ext r s
  by_cases hrs : r = s <;> [ (subst hrs; simp); simp [hrs, hM_off r s hrs] ]

/-- **§2.9.3 Main Global Sum-of-Squares / Gradient-Wedge Identity (`main.tex:1549-1553`)**:
for every `X ∈ p` in `(so(p, p), so(p) × so(p))`,
`‖∇P₁(X) ∧ ⋯ ∧ ∇Pₚ(X)‖² = D(X)` (with exact constant `1`). -/
theorem splitOrth_gradWedgeNormSq_eq_discriminant (p : ℕ) (X : (soPQPair p p).p) :
    gradWedgeNormSq (splitOrthInvariantFun p) X =
      (soPQPair p p).discriminant (splitOrthCartan p) X := by
  obtain ⟨B, rfl⟩ := (soPQPEquiv p p).surjective X
  obtain ⟨U, V, d, hU, hV, rfl⟩ := exists_orthogonal_svd B
  have hgB : conjSoPP_p hU hV (splitOrthDiagMap p d) =
      soPQPEquiv p p (U * Matrix.diagonal d * Vᵀ) := by
    have hdx : splitOrthDiagMap p d = soPQPEquiv p p (Matrix.diagonal d) := by
      simp [splitOrthDiagMap, soPQDiagMap_apply]
    rw [hdx]; simp [conjSoPP_p]
  rw [← hgB, splitOrth_gradWedgeNormSq_conj hU hV, hgB,
    (splitOrth_charpoly_opF_conj hU hV (Matrix.diagonal d)).2]
  have hdx : soPQPEquiv p p (Matrix.diagonal d) = splitOrthDiagMap p d := by
    simp [splitOrthDiagMap, soPQDiagMap_apply]
  rw [hdx]
  let u : splitOrthCartan p := ⟨splitOrthDiagMap p d, ⟨d, rfl⟩⟩
  have hdiff (j : Fin p) :
      DifferentiableAt ℝ (splitOrthInvariantFun p j) (u : (soPQPair p p).p) :=
    differentiable_mvPolynomial_eval (splitOrthPBasis p) (splitOrthInvariantMvPoly p j) _
  rw [gradWedgeNormSq_restrict_eq_of_mem (splitOrthCartan p) (splitOrthInvariantFun p) u hdiff
    (fun j ↦ splitOrth_gradient_mem_cartan j d),
    gradWedgeNormSq_eq_jacDet_sq (splitOrthCartanBasis p)]
  have hfun_eq : (fun (j : Fin p) (a : splitOrthCartan p) ↦ splitOrthInvariantFun p j a) =
      fun j a ↦ MvPolynomial.eval ((splitOrthCartanBasis p).repr a) (splitOrthCartanPoly p j) := by
    ext j a; obtain ⟨y, rfl⟩ := exists_mkSplitCartan a
    rw [splitOrthCartanBasis_repr_diag, splitOrthInvariantFun_diag]
  rw [hfun_eq, ← eval_jacPoly (splitOrthCartanBasis p) (splitOrthCartanPoly p) u,
    splitOrthCartanBasis_repr_diag, eval_jacPoly_splitOrthCartanPoly_sq,
    (splitOrth_discriminant_diag_and_det_opG d).1]

end Papers.arxiv_2107_08081

end
