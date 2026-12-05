module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruth Nascimento Ferreira, Bruno Leonardo
   Macedo Ferreira, Henrique Guzzo Junior, Bruno Tadeu Costa, "$*$-Lie-type maps on
   $C^*$-algebras", arXiv:2108.00025, https://arxiv.org/abs/2108.00025. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_00025.Defs
public import Papers.arxiv_2108_00025.VonNeumannPrelim
public import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# Intended-Domain Witnesses, Sharpness Counterexamples, and Remark 2.1 Analysis

This module provides non-degenerate operator-algebraic witnesses, hypothesis-sharpness
counterexamples, and a concrete analysis of the real-part identity in Remark 2.1 on the unital
$C^*$-algebra `CStarMatrix (Fin 2) (Fin 2) ℂ` ($M_2(\mathbb{C})$ equipped with its $C^*$ operator
norm) and the full concrete von Neumann factor
`(⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)))` ($\mathcal{B}(\mathbb{C}^2)$), supporting
Sections 2 and 3 of Ruth Nascimento Ferreira, Bruno Leonardo Macedo Ferreira, Henrique Guzzo
Junior, and Bruno Tadeu Costa, *$*$-Lie-type maps on $C^*$-algebras* (`arXiv:2108.00025`,
`main.tex`).

All declarations in this module are proved under standard Lean axioms:

1. **Non-identity $C^*$-algebra witness (`CStarAlgebra.cstarMatrixSwap_joint_witness`)**:
   the elementary projection $E_{00}$ (`CStarAlgebra.cstarMatrixProj0`) in
   `CStarMatrix (Fin 2) (Fin 2) ℂ` is a nontrivial $*$-projection in a prime unital $C^*$-algebra
   satisfying $(\spadesuit)$, and coordinate-swap conjugation
   (`CStarAlgebra.cstarMatrixSwapStarAlgEquiv`) is a non-identity $\mathbb{C}$-linear $*$-algebra
   isomorphism sending $E_{00}$ to $1 - E_{00} \ne E_{00}$ while satisfying $(\clubsuit)$,
   $(\bullet)$, and `StarRing.IsMulStarLieMap n` for every $n \in \mathbb{N}$.
2. **Hypothesis sharpness (`CStarAlgebra.not_isMulStarLieMap_cstarMatrixTranspose`)**:
   entrywise matrix transposition (`CStarAlgebra.cstarMatrixTranspose`) on
   `CStarMatrix (Fin 2) (Fin 2) ℂ` is bijective, unital, complex-linear, $*$-additive, and
   satisfies $(\clubsuit)$ for $E_{00}$, yet fails $(\bullet)$ and `StarRing.IsMulStarLieMap n`
   for every $n \ge 2$, and is not a $*$-algebra isomorphism.
3. **Remark 2.1 (`main.tex`, line 429) real-part discrepancy for $n \ge 3$**:
   `CStarAlgebra.starLiePoly_starLieTuple_I_smul_neg_I_one_eq_zero_of_three_le` shows that
   $p_{n_*}(i a, -i 1, 1, \dots, 1) = 0$ in every unital complex $*$-algebra whenever $n \ge 3$
   (contrasting with $p_{2_*}(i a, -i 1) = a + a^*$ at $n = 2$), and
   `CStarAlgebra.cstarMatrix_remark_realPart_discrepancy` exhibits the resulting concrete
   inequality at $n = 3$, $a = 1$, $\varphi = \mathrm{id}$ on `CStarMatrix (Fin 2) (Fin 2) ℂ`
   under all standing and local hypotheses of Theorem 2.2.
4. **Non-identity von Neumann factor witness (`VonNeumannAlgebra.topSwap_joint_witness`)**:
   spatial swap unitary conjugation (`VonNeumannAlgebra.topSwapStarAlgEquiv`) on
   `(⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)))` witnesses simultaneous inhabitation of
   `VonNeumannAlgebra.IsFactor`, `VonNeumannAlgebra.HasNoTypeI1CentralSummand`, `Nontrivial`, and
   a non-identity unital complex-linear multiplicative $*$-Lie $n$-map / $*$-algebra isomorphism
   for Corollaries 3.3 and 3.4.

## Main declarations

* `CStarAlgebra.cstarMatrixProj0`, `CStarAlgebra.isNontrivialStarProjection_cstarMatrixProj0`,
  `CStarAlgebra.isPrimeRing_cstarMatrix_fin_two`, `CStarAlgebra.cstarMatrixProj0_mul_eq_zero_imp`.
* `CStarAlgebra.cstarMatrixSwapStarAlgEquiv`, `CStarAlgebra.cstarMatrixSwap_joint_witness`.
* `CStarAlgebra.cstarMatrixTranspose`, `CStarAlgebra.bijective_cstarMatrixTranspose`,
  `CStarAlgebra.isStarAdditive_cstarMatrixTranspose`,
  `CStarAlgebra.cstarMatrixTranspose_peirceProj_mul_eq_zero_imp`,
  `CStarAlgebra.not_isMulStarLieMap_cstarMatrixTranspose`,
  `CStarAlgebra.not_isStarAlgIso_cstarMatrixTranspose`.
* `CStarAlgebra.starLiePoly_starLieTuple_I_smul_neg_I_one_two`,
  `CStarAlgebra.starLiePoly_starLieTuple_I_smul_neg_I_one_eq_zero_of_three_le`,
  `CStarAlgebra.cstarMatrix_remark_realPart_discrepancy`.
* `VonNeumannAlgebra.topSwapStarAlgEquiv`, `VonNeumannAlgebra.topSwap_joint_witness`.

## Source correspondence

* `main.tex`, Section 2 (`lines 103–116`, `408–442`):
  - Theorem 2.1 (`\label{mainthm1}`) and Theorem 2.2 (`\label{mainthm2}`) intended-domain
    inhabitation and hypothesis sharpness: `CStarAlgebra.cstarMatrixSwap_joint_witness`,
    `CStarAlgebra.not_isMulStarLieMap_cstarMatrixTranspose`,
    `CStarAlgebra.not_isStarAlgIso_cstarMatrixTranspose`.
  - Remark 2.1 (`lines 425–433`):
    `CStarAlgebra.starLiePoly_starLieTuple_I_smul_neg_I_one_two`,
    `CStarAlgebra.starLiePoly_starLieTuple_I_smul_neg_I_one_eq_zero_of_three_le`,
    `CStarAlgebra.cstarMatrix_remark_realPart_discrepancy`.
* `main.tex`, Section 3 (`lines 544–580`):
  - Corollaries 3.1 and 3.2 intended-domain inhabitation on prime $C^*$-algebras:
    `CStarAlgebra.isPrimeRing_cstarMatrix_fin_two`, `CStarAlgebra.cstarMatrixSwap_joint_witness`.
  - Corollaries 3.3 and 3.4 intended-domain inhabitation on concrete von Neumann algebras:
    `VonNeumannAlgebra.topSwap_joint_witness`.

## Source notes

* `main.tex`, Remark 2.1 (`line 429`, `arXiv:2108.00025`): the
  displayed chain writes $\varphi(2^{n-2}(A + A^*)) = \varphi(p_{n_*}(i A, -i I_{\mathfrak{A}},
  I_{\mathfrak{A}}, \dots, I_{\mathfrak{A}}))$. Because $p_{2_*}(i A, -i I_{\mathfrak{A}}) =
  A + A^*$ is self-adjoint rather than skew-adjoint, the next $*$-Lie bracket with
  $I_{\mathfrak{A}}$ vanishes, giving $p_{n_*}(i A, -i I_{\mathfrak{A}}, I_{\mathfrak{A}}, \dots,
  I_{\mathfrak{A}}) = 0$ for every $n \ge 3$
  (`CStarAlgebra.starLiePoly_starLieTuple_I_smul_neg_I_one_eq_zero_of_three_le` and
  `CStarAlgebra.cstarMatrix_remark_realPart_discrepancy`). Downstream proofs in Section 2 remain
  unaffected, as $\mathcal{R}(\varphi(A)) = \varphi(\mathcal{R}(A))$ follows directly from
  $*$-additivity and complex scalar preservation (or via $p_{n_*}(i A, I_{\mathfrak{A}}, \dots,
  I_{\mathfrak{A}}) = 2^{n-2} i (A + A^*)$ from `StarRing.starLiePoly_starLieTuple_I_smul_one`).
-/

public section

namespace Papers.arxiv_2108_00025

namespace CStarAlgebra

/-! ### 1. Nontrivial projection, primality, and swap $*$-isomorphism on $M_2(\mathbb{C})$ -/

/-- The elementary matrix projection $E_{00}$ in the unital $C^*$-algebra
`CStarMatrix (Fin 2) (Fin 2) ℂ`. -/
noncomputable def cstarMatrixProj0 : CStarMatrix (Fin 2) (Fin 2) ℂ :=
  CStarMatrix.ofMatrix (Matrix.single 0 0 1)

theorem cstarMatrixProj0_def :
    cstarMatrixProj0 = CStarMatrix.ofMatrix (Matrix.single 0 0 1) := by rfl

@[simp, grind =]
theorem cstarMatrixProj0_apply (i j : Fin 2) :
    cstarMatrixProj0 i j = if i = 0 ∧ j = 0 then 1 else 0 := by
  simp only [cstarMatrixProj0_def, CStarMatrix.ofMatrix_apply, Matrix.single_apply, eq_comm]

/-- The elementary matrix $E_{00}$ is a nontrivial $*$-projection in
`CStarMatrix (Fin 2) (Fin 2) ℂ`. -/
theorem isNontrivialStarProjection_cstarMatrixProj0 :
    StarRing.IsNontrivialStarProjection cstarMatrixProj0 := by
  rw [StarRing.isNontrivialStarProjection_iff]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [CStarMatrix.mul_apply]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [CStarMatrix.star_apply]
  · intro h0
    have h00 : cstarMatrixProj0 0 0 = (0 : CStarMatrix (Fin 2) (Fin 2) ℂ) 0 0 := by rw [h0]
    simp at h00
  · intro h1
    have h11 : (1 - cstarMatrixProj0) 1 1 = (0 : CStarMatrix (Fin 2) (Fin 2) ℂ) 1 1 := by rw [h1]
    simp at h11

/-- The $2 \times 2$ complex matrix $C^*$-algebra `CStarMatrix (Fin 2) (Fin 2) ℂ` is a prime
ring. -/
theorem isPrimeRing_cstarMatrix_fin_two :
    IsPrimeRing (CStarMatrix (Fin 2) (Fin 2) ℂ) := by
  have hmat : IsPrimeRing (Matrix (Fin 2) (Fin 2) ℂ) :=
    matrix_isPrimeRing_iff.mpr inferInstance
  let e : Matrix (Fin 2) (Fin 2) ℂ ≃+* CStarMatrix (Fin 2) (Fin 2) ℂ :=
    CStarMatrix.ofMatrixRingEquiv
  rw [isPrimeRing_iff_forall_mul_mul_eq_zero]
  refine ⟨inferInstance, fun a b hab ↦ ?_⟩
  have h0 : ∀ m : Matrix (Fin 2) (Fin 2) ℂ, e.symm a * m * e.symm b = 0 := fun m ↦ by
    calc
      e.symm a * m * e.symm b = e.symm (a * e m * b) := by
        rw [map_mul, map_mul, e.symm_apply_apply]
      _ = 0 := by rw [hab (e m), map_zero]
  rcases (isPrimeRing_iff_forall_mul_mul_eq_zero.mp hmat).2 _ _ h0 with ha | hb
  · left; exact e.symm.injective (ha.trans (map_zero e.symm).symm)
  · right; exact e.symm.injective (hb.trans (map_zero e.symm).symm)

/-- Both Peirce projections associated with `cstarMatrixProj0` in
`CStarMatrix (Fin 2) (Fin 2) ℂ` have trivial right sandwich annihilators:
$(\forall r,\, P_j r x = 0) \implies x = 0$. -/
theorem cstarMatrixProj0_mul_eq_zero_imp (j : Fin 2) (x : CStarMatrix (Fin 2) (Fin 2) ℂ)
    (hx : ∀ r : CStarMatrix (Fin 2) (Fin 2) ℂ,
      StarRing.peirceProj cstarMatrixProj0 j * r * x = 0) :
    x = 0 :=
  ((isPrimeRing_iff_forall_mul_mul_eq_zero.mp isPrimeRing_cstarMatrix_fin_two).2 _ _
    hx).resolve_left (StarRing.peirceProj_ne_zero isNontrivialStarProjection_cstarMatrixProj0 j)

/-- The non-identity $\mathbb{C}$-linear $*$-algebra automorphism of
`CStarMatrix (Fin 2) (Fin 2) ℂ` given by swapping the two standard coordinates `(0, 1) ↦ (1, 0)`. -/
noncomputable def cstarMatrixSwapStarAlgEquiv :
    CStarMatrix (Fin 2) (Fin 2) ℂ ≃⋆ₐ[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ :=
  CStarMatrix.reindexₐ ℂ ℂ (Equiv.swap (0 : Fin 2) (1 : Fin 2))

theorem cstarMatrixSwapStarAlgEquiv_def :
    cstarMatrixSwapStarAlgEquiv =
      CStarMatrix.reindexₐ ℂ ℂ (Equiv.swap (0 : Fin 2) (1 : Fin 2)) := by rfl

@[simp, grind =]
theorem cstarMatrixSwapStarAlgEquiv_apply (M : CStarMatrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    cstarMatrixSwapStarAlgEquiv M i j = M (Equiv.swap 0 1 i) (Equiv.swap 0 1 j) := by
  rw [cstarMatrixSwapStarAlgEquiv_def, CStarMatrix.reindexₐ_apply]
  change (CStarMatrix.ofMatrix.symm M).submatrix (Equiv.swap 0 1).symm (Equiv.swap 0 1).symm i j =
    M (Equiv.swap 0 1 i) (Equiv.swap 0 1 j)
  simp

@[simp]
theorem cstarMatrixSwapStarAlgEquiv_symm :
    cstarMatrixSwapStarAlgEquiv.symm = cstarMatrixSwapStarAlgEquiv := by
  rw [cstarMatrixSwapStarAlgEquiv_def, ← CStarMatrix.reindexₐ_symm, Equiv.symm_swap]

/-- Coordinate-swap conjugation sends the elementary projection $E_{00}$ to its complementary
projection $1 - E_{00} = E_{11}$. -/
@[simp]
theorem cstarMatrixSwapStarAlgEquiv_cstarMatrixProj0 :
    cstarMatrixSwapStarAlgEquiv cstarMatrixProj0 = 1 - cstarMatrixProj0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Coordinate-swap conjugation moves `cstarMatrixProj0`. -/
theorem cstarMatrixSwapStarAlgEquiv_cstarMatrixProj0_ne :
    cstarMatrixSwapStarAlgEquiv cstarMatrixProj0 ≠ cstarMatrixProj0 := by
  intro h
  have h00 : cstarMatrixSwapStarAlgEquiv cstarMatrixProj0 0 0 = cstarMatrixProj0 0 0 := by rw [h]
  simp at h00

/-- The underlying map of `cstarMatrixSwapStarAlgEquiv` is distinct from the identity map. -/
theorem coe_cstarMatrixSwapStarAlgEquiv_ne_id :
    (cstarMatrixSwapStarAlgEquiv :
      CStarMatrix (Fin 2) (Fin 2) ℂ → CStarMatrix (Fin 2) (Fin 2) ℂ) ≠ id := by
  intro h
  exact cstarMatrixSwapStarAlgEquiv_cstarMatrixProj0_ne (congrFun h cstarMatrixProj0)

/-- The Peirce projections mapped under `cstarMatrixSwapStarAlgEquiv` have trivial right sandwich
annihilators in `CStarMatrix (Fin 2) (Fin 2) ℂ`. -/
theorem cstarMatrixSwap_peirceProj_mul_eq_zero_imp (j : Fin 2)
    (y : CStarMatrix (Fin 2) (Fin 2) ℂ)
    (hy : ∀ r : CStarMatrix (Fin 2) (Fin 2) ℂ,
      cstarMatrixSwapStarAlgEquiv (StarRing.peirceProj cstarMatrixProj0 j) * r * y = 0) :
    y = 0 := by
  have hq : cstarMatrixSwapStarAlgEquiv (StarRing.peirceProj cstarMatrixProj0 j) ≠ 0 := by
    intro h0
    exact StarRing.peirceProj_ne_zero isNontrivialStarProjection_cstarMatrixProj0 j
      (cstarMatrixSwapStarAlgEquiv.injective (h0.trans (map_zero _).symm))
  exact ((isPrimeRing_iff_forall_mul_mul_eq_zero.mp isPrimeRing_cstarMatrix_fin_two).2 _ _
    hy).resolve_left hq

/-- Joint non-identity witness on the prime unital $C^*$-algebra `CStarMatrix (Fin 2) (Fin 2) ℂ`:
`cstarMatrixProj0` and `cstarMatrixSwapStarAlgEquiv` simultaneously inhabit a nontrivial
$*$-projection with trivial right sandwich annihilators, a non-identity unital complex-linear
bijection moving `cstarMatrixProj0` to `1 - cstarMatrixProj0`, image Peirce sandwich annihilation,
preservation of all $*$-Lie polynomials and repeated-tail $*$-Lie tuples, $*$-additivity, and
`StarRing.IsStarAlgIso ℂ`. -/
theorem cstarMatrixSwap_joint_witness :
    (cstarMatrixSwapStarAlgEquiv :
        CStarMatrix (Fin 2) (Fin 2) ℂ → CStarMatrix (Fin 2) (Fin 2) ℂ) ≠ id ∧
      cstarMatrixSwapStarAlgEquiv cstarMatrixProj0 = 1 - cstarMatrixProj0 ∧
      StarRing.IsNontrivialStarProjection cstarMatrixProj0 ∧
      IsPrimeRing (CStarMatrix (Fin 2) (Fin 2) ℂ) ∧
      (∀ (j : Fin 2) (x : CStarMatrix (Fin 2) (Fin 2) ℂ),
        (∀ r : CStarMatrix (Fin 2) (Fin 2) ℂ,
          StarRing.peirceProj cstarMatrixProj0 j * r * x = 0) → x = 0) ∧
      Function.Bijective (cstarMatrixSwapStarAlgEquiv :
        CStarMatrix (Fin 2) (Fin 2) ℂ → CStarMatrix (Fin 2) (Fin 2) ℂ) ∧
      cstarMatrixSwapStarAlgEquiv 1 = 1 ∧
      (∀ (c : ℂ) (a : CStarMatrix (Fin 2) (Fin 2) ℂ),
        cstarMatrixSwapStarAlgEquiv (c • a) = c • cstarMatrixSwapStarAlgEquiv a) ∧
      (∀ (j : Fin 2) (y : CStarMatrix (Fin 2) (Fin 2) ℂ),
        (∀ r : CStarMatrix (Fin 2) (Fin 2) ℂ,
          cstarMatrixSwapStarAlgEquiv (StarRing.peirceProj cstarMatrixProj0 j) * r * y = 0) →
          y = 0) ∧
      (∀ (n : ℕ) (a b ξ : CStarMatrix (Fin 2) (Fin 2) ℂ),
        ξ ∈ ({cstarMatrixProj0, 1 - cstarMatrixProj0, 1} :
          Set (CStarMatrix (Fin 2) (Fin 2) ℂ)) →
        cstarMatrixSwapStarAlgEquiv (StarRing.starLiePoly n (StarRing.starLieTuple n a b ξ)) =
          StarRing.starLiePoly n (StarRing.starLieTuple n
            (cstarMatrixSwapStarAlgEquiv a) (cstarMatrixSwapStarAlgEquiv b)
            (cstarMatrixSwapStarAlgEquiv ξ))) ∧
      (∀ n : ℕ, StarRing.IsMulStarLieMap n (cstarMatrixSwapStarAlgEquiv :
        CStarMatrix (Fin 2) (Fin 2) ℂ → CStarMatrix (Fin 2) (Fin 2) ℂ)) ∧
      StarRing.IsStarAdditive (cstarMatrixSwapStarAlgEquiv :
        CStarMatrix (Fin 2) (Fin 2) ℂ → CStarMatrix (Fin 2) (Fin 2) ℂ) ∧
      StarRing.IsStarAlgIso ℂ (cstarMatrixSwapStarAlgEquiv :
        CStarMatrix (Fin 2) (Fin 2) ℂ → CStarMatrix (Fin 2) (Fin 2) ℂ) := by
  have hiso := StarRing.starAlgEquiv_isStarAlgIso cstarMatrixSwapStarAlgEquiv
  refine ⟨coe_cstarMatrixSwapStarAlgEquiv_ne_id,
    cstarMatrixSwapStarAlgEquiv_cstarMatrixProj0,
    isNontrivialStarProjection_cstarMatrixProj0,
    isPrimeRing_cstarMatrix_fin_two,
    cstarMatrixProj0_mul_eq_zero_imp,
    hiso.bijective,
    map_one cstarMatrixSwapStarAlgEquiv,
    map_smul cstarMatrixSwapStarAlgEquiv,
    cstarMatrixSwap_peirceProj_mul_eq_zero_imp,
    fun n a b ξ _ ↦ (hiso.isMulStarLieMap n).apply_starLieTuple a b ξ,
    hiso.isMulStarLieMap,
    hiso.isStarAdditive,
    hiso⟩

/-! ### 2. Hypothesis sharpness: matrix transpose on $M_2(\mathbb{C})$ -/

/-- Entrywise matrix transposition $M \mapsto M^{\mathsf{T}}$ on the unital $C^*$-algebra
`CStarMatrix (Fin 2) (Fin 2) ℂ`. -/
noncomputable def cstarMatrixTranspose (M : CStarMatrix (Fin 2) (Fin 2) ℂ) :
    CStarMatrix (Fin 2) (Fin 2) ℂ :=
  CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm M).transpose

theorem cstarMatrixTranspose_def (M : CStarMatrix (Fin 2) (Fin 2) ℂ) :
    cstarMatrixTranspose M = CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm M).transpose := by rfl

@[simp, grind =]
theorem cstarMatrixTranspose_apply (M : CStarMatrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    cstarMatrixTranspose M i j = M j i := by rfl

@[simp]
theorem cstarMatrixTranspose_cstarMatrixTranspose (M : CStarMatrix (Fin 2) (Fin 2) ℂ) :
    cstarMatrixTranspose (cstarMatrixTranspose M) = M := by
  ext i j; rfl

/-- Entrywise matrix transposition on `CStarMatrix (Fin 2) (Fin 2) ℂ` is involutive. -/
theorem involutive_cstarMatrixTranspose :
    Function.Involutive cstarMatrixTranspose :=
  cstarMatrixTranspose_cstarMatrixTranspose

/-- Entrywise matrix transposition on `CStarMatrix (Fin 2) (Fin 2) ℂ` is bijective. -/
theorem bijective_cstarMatrixTranspose :
    Function.Bijective cstarMatrixTranspose :=
  involutive_cstarMatrixTranspose.bijective

@[simp]
theorem cstarMatrixTranspose_one :
    cstarMatrixTranspose 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

@[simp]
theorem cstarMatrixTranspose_smul (c : ℂ) (M : CStarMatrix (Fin 2) (Fin 2) ℂ) :
    cstarMatrixTranspose (c • M) = c • cstarMatrixTranspose M := by
  ext i j; rfl

/-- Entrywise matrix transposition on `CStarMatrix (Fin 2) (Fin 2) ℂ` is $*$-additive
(both additive and commuting with the conjugate-transpose involution). -/
theorem isStarAdditive_cstarMatrixTranspose :
    StarRing.IsStarAdditive cstarMatrixTranspose := by
  rw [StarRing.isStarAdditive_iff]
  refine ⟨fun a b ↦ by ext i j; rfl, fun a ↦ ?_⟩
  ext i j
  simp [CStarMatrix.star_apply]

@[simp]
theorem cstarMatrixTranspose_cstarMatrixProj0 :
    cstarMatrixTranspose cstarMatrixProj0 = cstarMatrixProj0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

@[simp]
theorem cstarMatrixTranspose_peirceProj_cstarMatrixProj0 (j : Fin 2) :
    cstarMatrixTranspose (StarRing.peirceProj cstarMatrixProj0 j) =
      StarRing.peirceProj cstarMatrixProj0 j := by
  fin_cases j
  · simp
  · ext r s
    fin_cases r <;> fin_cases s <;> simp

/-- Entrywise matrix transposition preserves right sandwich nondegeneracy of the Peirce
projections of `cstarMatrixProj0`. -/
theorem cstarMatrixTranspose_peirceProj_mul_eq_zero_imp (j : Fin 2)
    (y : CStarMatrix (Fin 2) (Fin 2) ℂ)
    (hy : ∀ r : CStarMatrix (Fin 2) (Fin 2) ℂ,
      cstarMatrixTranspose (StarRing.peirceProj cstarMatrixProj0 j) * r * y = 0) :
    y = 0 := by
  rw [cstarMatrixTranspose_peirceProj_cstarMatrixProj0] at hy
  exact cstarMatrixProj0_mul_eq_zero_imp j y hy

private lemma starLiePoly_tail_one_of_star_eq_neg {R : Type*} [Ring R] [StarRing R]
    {n : ℕ} (hn : 2 ≤ n) {a b : R} (hskew : star (StarRing.starLie a b) = -StarRing.starLie a b) :
    StarRing.starLiePoly n (StarRing.starLieTuple n a b 1) =
      (2 ^ (n - 2)) • StarRing.starLie a b := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [StarRing.starLiePoly_starLieTuple_two, Nat.sub_self, pow_zero, one_nsmul]
  | succ k hk ih =>
    have hskew_k : star ((2 ^ (k - 2)) • StarRing.starLie a b) =
        -((2 ^ (k - 2)) • StarRing.starLie a b) := by
      rw [star_nsmul, hskew, smul_neg]
    have hsub : k + 1 - 2 = (k - 2) + 1 := by omega
    rw [StarRing.starLiePoly_starLieTuple_succ hk, ih,
      StarRing.starLie_one_right_of_star_eq_neg hskew_k, ← mul_nsmul', hsub, pow_succ, mul_comm]

/-- For every $n \ge 2$, entrywise matrix transposition on `CStarMatrix (Fin 2) (Fin 2) ℂ` fails
to preserve the repeated-tail $*$-Lie polynomial on generating tuples with tail entry $1$. -/
theorem not_forall_starLieTuple_cstarMatrixTranspose {n : ℕ} (hn : 2 ≤ n) :
    ¬ ∀ a b ξ : CStarMatrix (Fin 2) (Fin 2) ℂ,
        ξ ∈ ({cstarMatrixProj0, 1 - cstarMatrixProj0, 1} :
          Set (CStarMatrix (Fin 2) (Fin 2) ℂ)) →
        cstarMatrixTranspose (StarRing.starLiePoly n (StarRing.starLieTuple n a b ξ)) =
          StarRing.starLiePoly n (StarRing.starLieTuple n
            (cstarMatrixTranspose a) (cstarMatrixTranspose b) (cstarMatrixTranspose ξ)) := by
  intro h
  let E₀₁ : CStarMatrix (Fin 2) (Fin 2) ℂ := CStarMatrix.ofMatrix (Matrix.single 0 1 1)
  let E₁₀ : CStarMatrix (Fin 2) (Fin 2) ℂ := CStarMatrix.ofMatrix (Matrix.single 1 0 1)
  let E₁₁ : CStarMatrix (Fin 2) (Fin 2) ℂ := CStarMatrix.ofMatrix (Matrix.single 1 1 1)
  have hlie₁ : StarRing.starLie (Complex.I • E₀₁) E₁₀ = Complex.I • cstarMatrixProj0 := by
    rw [StarRing.starLie_def]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [E₀₁, E₁₀, CStarMatrix.mul_apply, CStarMatrix.star_apply, Matrix.single_apply]
  have hskew₁ : star (StarRing.starLie (Complex.I • E₀₁) E₁₀) =
      -StarRing.starLie (Complex.I • E₀₁) E₁₀ := by
    rw [hlie₁]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [CStarMatrix.star_apply]
  have ht₁ : cstarMatrixTranspose (Complex.I • E₀₁) = Complex.I • E₁₀ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [E₀₁, E₁₀]
  have ht₂ : cstarMatrixTranspose E₁₀ = E₀₁ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [E₀₁, E₁₀]
  have hlie₂ : StarRing.starLie (Complex.I • E₁₀) E₀₁ = Complex.I • E₁₁ := by
    rw [StarRing.starLie_def]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [E₀₁, E₁₀, E₁₁, CStarMatrix.mul_apply, CStarMatrix.star_apply, Matrix.single_apply]
  have hskew₂ : star (StarRing.starLie (Complex.I • E₁₀) E₀₁) =
      -StarRing.starLie (Complex.I • E₁₀) E₀₁ := by
    rw [hlie₂]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [E₁₁, CStarMatrix.star_apply]
  have heval := h (Complex.I • E₀₁) E₁₀ 1 (StarRing.one_mem_triple cstarMatrixProj0)
  rw [starLiePoly_tail_one_of_star_eq_neg hn hskew₁, hlie₁,
    isStarAdditive_cstarMatrixTranspose.map_nsmul, cstarMatrixTranspose_smul,
    cstarMatrixTranspose_cstarMatrixProj0, ht₁, ht₂, cstarMatrixTranspose_one,
    starLiePoly_tail_one_of_star_eq_neg hn hskew₂, hlie₂] at heval
  have hE11 : E₁₁ 0 0 = 0 := by simp [E₁₁]
  have h00 : ((2 ^ (n - 2)) • (Complex.I • cstarMatrixProj0)) 0 0 =
      ((2 ^ (n - 2)) • (Complex.I • E₁₁)) 0 0 := by rw [heval]
  simp only [CStarMatrix.smul_apply, cstarMatrixProj0_apply, and_self, ↓reduceIte, smul_eq_mul,
    mul_one, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, hE11, mul_zero] at h00
  exact mul_ne_zero (pow_ne_zero (n - 2) two_ne_zero) Complex.I_ne_zero h00

/-- For every $n \ge 2$, entrywise matrix transposition on `CStarMatrix (Fin 2) (Fin 2) ℂ` is not
a multiplicative $*$-Lie $n$-map, even though it is bijective, unital, complex-linear,
$*$-additive, and preserves Peirce sandwich nondegeneracy. -/
theorem not_isMulStarLieMap_cstarMatrixTranspose {n : ℕ} (hn : 2 ≤ n) :
    ¬ StarRing.IsMulStarLieMap n cstarMatrixTranspose := fun hlie ↦
  not_forall_starLieTuple_cstarMatrixTranspose hn fun a b ξ _ ↦ hlie.apply_starLieTuple a b ξ

/-- Entrywise matrix transposition on `CStarMatrix (Fin 2) (Fin 2) ℂ` is not a $\mathbb{C}$-linear
$*$-algebra isomorphism. -/
theorem not_isStarAlgIso_cstarMatrixTranspose :
    ¬ StarRing.IsStarAlgIso ℂ cstarMatrixTranspose := fun hiso ↦
  not_isMulStarLieMap_cstarMatrixTranspose (le_refl 2) (hiso.isMulStarLieMap 2)

/-! ### 3. Evaluation of $p_{n_*}(i a, -i 1, 1, \dots, 1)$ for $n = 2$ versus $n \ge 3$ -/

section ComplexStarAlgebra

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

/-- At $n = 2$, evaluating $p_{2_*}(i a, -i 1)$ in any unital complex $*$-algebra yields the
self-adjoint sum $a + a^*$. -/
theorem starLiePoly_starLieTuple_I_smul_neg_I_one_two (a : A) :
    StarRing.starLiePoly 2 (StarRing.starLieTuple 2 (Complex.I • a) (-Complex.I • (1 : A)) 1) =
      a + star a := by
  rw [StarRing.starLiePoly_starLieTuple_two, StarRing.starLie_def, smul_mul_assoc,
    mul_smul_comm, mul_one, smul_smul, star_smul, Complex.star_def, Complex.conj_I,
    smul_mul_assoc, one_mul, smul_smul]
  have h1 : Complex.I * -Complex.I = (1 : ℂ) := by
    rw [mul_neg, Complex.I_mul_I, neg_neg]
  have h2 : -Complex.I * -Complex.I = (-1 : ℂ) := by
    rw [neg_mul_neg, Complex.I_mul_I]
  rw [h1, h2, one_smul, neg_one_smul, sub_neg_eq_add]

/-- For every $n \ge 3$ and every element $a$ of a unital complex $*$-algebra, the iterated
$*$-Lie polynomial $p_{n_*}(i a, -i 1, 1, \dots, 1)$ vanishes identically because
$p_{2_*}(i a, -i 1) = a + a^*$ is self-adjoint. -/
theorem starLiePoly_starLieTuple_I_smul_neg_I_one_eq_zero_of_three_le
    {n : ℕ} (hn : 3 ≤ n) (a : A) :
    StarRing.starLiePoly n (StarRing.starLieTuple n (Complex.I • a) (-Complex.I • (1 : A)) 1) =
      0 := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h2 : 2 ≤ 2 := le_rfl
    rw [StarRing.starLiePoly_starLieTuple_succ h2, starLiePoly_starLieTuple_I_smul_neg_I_one_two,
      StarRing.starLie_one_right, star_add, star_star, add_comm (star a) a, sub_self]
  | succ k hk ih =>
    have hk2 : 2 ≤ k := by omega
    rw [StarRing.starLiePoly_starLieTuple_succ hk2, ih, StarRing.starLie_zero_left]

end ComplexStarAlgebra

/-- Concrete genuine-carrier witness on $A = A' = M_2(\mathbb{C})$
(`CStarMatrix (Fin 2) (Fin 2) ℂ`) with $P_1 = E_{00}$, $\varphi = \mathrm{id}$, $n = 3$, and
$a = 1$: every standing and local hypothesis on $(A, A', P_1, \varphi)$ holds, yet
$\varphi(2^{3-2}(1 + 1^*)) \ne \varphi(p_{3_*}(i \cdot 1, -i \cdot 1, 1))$. -/
theorem cstarMatrix_remark_realPart_discrepancy :
    StarRing.IsNontrivialStarProjection cstarMatrixProj0 ∧
      (∀ (j : Fin 2) (x : CStarMatrix (Fin 2) (Fin 2) ℂ),
        (∀ r : CStarMatrix (Fin 2) (Fin 2) ℂ,
          StarRing.peirceProj cstarMatrixProj0 j * r * x = 0) → x = 0) ∧
      (∀ (c : ℂ) (x : CStarMatrix (Fin 2) (Fin 2) ℂ),
        (id : CStarMatrix (Fin 2) (Fin 2) ℂ → CStarMatrix (Fin 2) (Fin 2) ℂ) (c • x) =
          c • id x) ∧
      Function.Bijective (id : CStarMatrix (Fin 2) (Fin 2) ℂ → CStarMatrix (Fin 2) (Fin 2) ℂ) ∧
      (id : CStarMatrix (Fin 2) (Fin 2) ℂ → CStarMatrix (Fin 2) (Fin 2) ℂ) 1 = 1 ∧
      (∀ (j : Fin 2) (y : CStarMatrix (Fin 2) (Fin 2) ℂ),
        (∀ r : CStarMatrix (Fin 2) (Fin 2) ℂ,
          (id : CStarMatrix (Fin 2) (Fin 2) ℂ → CStarMatrix (Fin 2) (Fin 2) ℂ)
            (StarRing.peirceProj cstarMatrixProj0 j) * r * y = 0) → y = 0) ∧
      StarRing.IsMulStarLieMap 3
        (id : CStarMatrix (Fin 2) (Fin 2) ℂ → CStarMatrix (Fin 2) (Fin 2) ℂ) ∧
      (∀ a b ξ : CStarMatrix (Fin 2) (Fin 2) ℂ,
        ξ ∈ ({cstarMatrixProj0, 1 - cstarMatrixProj0, 1} :
          Set (CStarMatrix (Fin 2) (Fin 2) ℂ)) →
        (id : CStarMatrix (Fin 2) (Fin 2) ℂ → CStarMatrix (Fin 2) (Fin 2) ℂ)
          (StarRing.starLiePoly 3 (StarRing.starLieTuple 3 a b ξ)) =
          StarRing.starLiePoly 3 (StarRing.starLieTuple 3 (id a) (id b) (id ξ))) ∧
      (id : CStarMatrix (Fin 2) (Fin 2) ℂ → CStarMatrix (Fin 2) (Fin 2) ℂ)
          ((2 ^ (3 - 2) : ℕ) • ((1 : CStarMatrix (Fin 2) (Fin 2) ℂ) + star 1)) ≠
        (id : CStarMatrix (Fin 2) (Fin 2) ℂ → CStarMatrix (Fin 2) (Fin 2) ℂ)
          (StarRing.starLiePoly 3 (StarRing.starLieTuple 3
            (Complex.I • (1 : CStarMatrix (Fin 2) (Fin 2) ℂ)) (-Complex.I • 1) 1)) := by
  have hid_iso :
      StarRing.IsStarAlgIso ℂ
        (id : CStarMatrix (Fin 2) (Fin 2) ℂ → CStarMatrix (Fin 2) (Fin 2) ℂ) :=
    StarRing.starAlgEquiv_isStarAlgIso (StarAlgEquiv.refl ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ))
  refine ⟨isNontrivialStarProjection_cstarMatrixProj0,
    cstarMatrixProj0_mul_eq_zero_imp,
    fun _ _ ↦ rfl,
    Function.bijective_id,
    rfl,
    cstarMatrixProj0_mul_eq_zero_imp,
    hid_iso.isMulStarLieMap 3,
    fun a b ξ _ ↦ (hid_iso.isMulStarLieMap 3).apply_starLieTuple a b ξ,
    ?_⟩
  rw [starLiePoly_starLieTuple_I_smul_neg_I_one_eq_zero_of_three_le (le_refl 3) 1]
  intro h
  have h00 : (((2 ^ (3 - 2) : ℕ) • ((1 : CStarMatrix (Fin 2) (Fin 2) ℂ) + star 1)) 0 0) =
      (0 : CStarMatrix (Fin 2) (Fin 2) ℂ) 0 0 := by
    simpa only [id_eq] using congrArg (fun M : CStarMatrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h
  simp only [star_one, CStarMatrix.smul_apply, CStarMatrix.add_apply, CStarMatrix.one_apply_eq,
    CStarMatrix.zero_apply, nsmul_eq_mul] at h00
  norm_num at h00

end CStarAlgebra

namespace VonNeumannAlgebra

open _root_.VonNeumannAlgebra

/-! ### 4. Non-identity concrete von Neumann factor witness on $\mathcal{B}(\mathbb{C}^2)$ -/

/-- The coordinate-swap linear isometry equivalence on `EuclideanSpace ℂ (Fin 2)` interchanging
the standard basis indices `0` and `1`. -/
noncomputable def topSwapLinearIsometryEquiv :
    EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.swap (0 : Fin 2) (1 : Fin 2))

theorem topSwapLinearIsometryEquiv_def :
    topSwapLinearIsometryEquiv =
      LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.swap (0 : Fin 2) (1 : Fin 2)) := by rfl

@[simp, grind =]
theorem topSwapLinearIsometryEquiv_apply (v : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    topSwapLinearIsometryEquiv v i = v (Equiv.swap 0 1 i) := by
  simp [topSwapLinearIsometryEquiv_def]

@[simp]
theorem topSwapLinearIsometryEquiv_symm :
    topSwapLinearIsometryEquiv.symm = topSwapLinearIsometryEquiv := by
  ext v i
  simp [topSwapLinearIsometryEquiv_def]

/-- Spatial unitary conjugation on the full concrete von Neumann factor
`(⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)))` induced by swapping the two standard
coordinates of $\mathbb{C}^2$. -/
noncomputable def topSwapStarAlgEquiv :
    (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) ≃⋆ₐ[ℂ]
      (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) where
  toFun x := ⟨topSwapLinearIsometryEquiv.conjStarAlgEquiv x.1, mem_top⟩
  invFun x := ⟨topSwapLinearIsometryEquiv.symm.conjStarAlgEquiv x.1, mem_top⟩
  left_inv x := Subtype.ext (topSwapLinearIsometryEquiv.conjStarAlgEquiv.symm_apply_apply x.1)
  right_inv x := Subtype.ext (topSwapLinearIsometryEquiv.conjStarAlgEquiv.apply_symm_apply x.1)
  map_mul' x y := Subtype.ext (map_mul topSwapLinearIsometryEquiv.conjStarAlgEquiv x.1 y.1)
  map_add' x y := Subtype.ext (map_add topSwapLinearIsometryEquiv.conjStarAlgEquiv x.1 y.1)
  map_star' x := Subtype.ext (map_star topSwapLinearIsometryEquiv.conjStarAlgEquiv x.1)
  map_smul' c x := Subtype.ext (map_smul topSwapLinearIsometryEquiv.conjStarAlgEquiv c x.1)

@[simp]
theorem coe_topSwapStarAlgEquiv_apply
    (x : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)))) :
    (topSwapStarAlgEquiv x : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
      topSwapLinearIsometryEquiv.conjStarAlgEquiv x.1 := by rfl

@[simp]
theorem topSwapStarAlgEquiv_symm :
    topSwapStarAlgEquiv.symm = topSwapStarAlgEquiv := by
  ext x v i
  change (topSwapLinearIsometryEquiv.symm.conjStarAlgEquiv x.1) v i =
    (topSwapLinearIsometryEquiv.conjStarAlgEquiv x.1) v i
  rw [topSwapLinearIsometryEquiv_symm]

/-- The full concrete von Neumann algebra `(⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)))` is
nontrivial. -/
theorem nontrivial_top_fin_two :
    Nontrivial (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) := by
  refine ⟨⟨0, 1, fun h ↦ ?_⟩⟩
  have h0 := congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 0)
    (DFunLike.congr_fun (congrArg Subtype.val h) (PiLp.single 2 (0 : Fin 2) (1 : ℂ)))
  simp at h0

/-- The full concrete von Neumann algebra `(⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)))` is
strictly larger than the scalar subalgebra `⊥`. -/
theorem top_fin_two_ne_bot :
    (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) ≠ ⊥ := by
  intro hEq
  exact not_hasNoTypeI1CentralSummand_bot (H := EuclideanSpace ℂ (Fin 2))
    (hEq ▸ hasNoTypeI1CentralSummand_top_fin_two)

/-- Spatial swap conjugation on `(⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)))` is distinct
from the identity map. -/
theorem coe_topSwapStarAlgEquiv_ne_id :
    (topSwapStarAlgEquiv :
      (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) →
        (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)))) ≠ id := by
  intro h
  let p₀ : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) :=
    ⟨diagTwoStarAlgHom (Pi.single 0 1), mem_top⟩
  have hp : topSwapStarAlgEquiv p₀ = p₀ := congrFun h p₀
  have hval := congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 0)
    (DFunLike.congr_fun (congrArg Subtype.val hp) (PiLp.single 2 (0 : Fin 2) (1 : ℂ)))
  simp only [coe_topSwapStarAlgEquiv_apply, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    topSwapLinearIsometryEquiv_symm, topSwapLinearIsometryEquiv_apply, Equiv.swap_apply_left,
    p₀, diagTwoStarAlgHom_apply, Pi.single_eq_of_ne one_ne_zero, zero_mul, Pi.single_eq_same,
    PiLp.single_eq_same, mul_one] at hval
  exact zero_ne_one hval

/-- Joint concrete von Neumann factor witness on
`(⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)))`: the algebra is a nontrivial non-scalar
factor without central summands of type $\mathrm{I}_1$, and `topSwapStarAlgEquiv` is a
non-identity unital complex-linear bijection preserving all $*$-Lie polynomials and realizing a
$\mathbb{C}$-linear $*$-algebra isomorphism. -/
theorem topSwap_joint_witness :
    (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))).IsFactor ∧
      HasNoTypeI1CentralSummand (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) ∧
      Nontrivial (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) ∧
      (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) ≠ ⊥ ∧
      (topSwapStarAlgEquiv :
        (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) →
          (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)))) ≠ id ∧
      Function.Bijective (topSwapStarAlgEquiv :
        (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) →
          (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)))) ∧
      topSwapStarAlgEquiv 1 = 1 ∧
      (∀ (c : ℂ) (a : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)))),
        topSwapStarAlgEquiv (c • a) = c • topSwapStarAlgEquiv a) ∧
      (∀ n : ℕ, StarRing.IsMulStarLieMap n (topSwapStarAlgEquiv :
        (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) →
          (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))))) ∧
      StarRing.IsStarAlgIso ℂ (topSwapStarAlgEquiv :
        (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) →
          (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)))) := by
  have hiso := StarRing.starAlgEquiv_isStarAlgIso topSwapStarAlgEquiv
  exact ⟨isFactor_top,
    hasNoTypeI1CentralSummand_top_fin_two,
    nontrivial_top_fin_two,
    top_fin_two_ne_bot,
    coe_topSwapStarAlgEquiv_ne_id,
    hiso.bijective,
    map_one topSwapStarAlgEquiv,
    map_smul topSwapStarAlgEquiv,
    hiso.isMulStarLieMap,
    hiso⟩

end VonNeumannAlgebra

end Papers.arxiv_2108_00025
