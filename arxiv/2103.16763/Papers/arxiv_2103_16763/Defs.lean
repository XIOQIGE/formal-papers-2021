module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tori Braun, James Carzon, Jenna Gorham,
   Kelly Jabbusch, "Classifying toric 3-fold codes of dimensions 4 and 5", arXiv:2103.16763,
   https://arxiv.org/abs/2103.16763. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LatticePolytope.SimplicialEhrhart
public import PaperLib.Combinatorics.LatticePolytope.Unimodular
public import TauCeti.InformationTheory.Coding.Equivalence
public import TauCeti.InformationTheory.Coding.Matrix

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Toric Codes, Monomial Equivalence, and Lattice Polytopes in $\mathbb{R}^3$

This module sets up the core definitions and structural lemmas for toric codes over finite fields
following Braun, Carzon, Gorham, and Jabbusch (*Classifying toric 3-fold codes of dimensions 4
and 5*, `arXiv:2103.16763`):

* Monomial evaluation on the algebraic torus $(\mathbb{F}_q^*)^m$, the generator matrix $G_S$, and
  the toric linear code $C_S \subseteq (\mathbb{F}_q)^{(\mathbb{F}_q^*)^m}$ on canonical
  `TauCeti.LinearCode` and `Matrix.generatedBy` carriers.
* Equivalence between generator-matrix monomial equivalence $G_2 = G_1 \Delta \Pi$ (`def:moneq`) and
  `TauCeti.IsMonomialEquivalent`, together with monomial equivalence induced by affine unimodular
  transformations $z \mapsto A z + v$ with $A \in \mathrm{GL}(m, \mathbb{Z})$.
* Exact characterization of the minimum Hamming distance
  $d(C_S) = (q - 1)^m - \max_{c \neq 0} Z(c)$ (`eq:mindist`) when the evaluation map is
  injective, and the unit-pyramid bound.
* Concrete lattice polytopes on `LatticePolytope.latticePolytope`: White's tetrahedra $T(s, t)$
  (together with the proof that $T(s, t)$ has only its $4$ vertices as lattice points when
  $\gcd(s, t) = 1$), the four planar $4$-point lattice polygons $P^{(1)}_4, \dots, P^{(4)}_4$ and
  their embeddings $P'^{(i)}_4$ in $\mathbb{R}^3$, and the five-point polytopes of width $1$ and
  width $2$ with their affine dependence signatures.

## Main declarations

* `Papers.arxiv_2103_16763.toricMonomialUnit`, `Papers.arxiv_2103_16763.toricMonomial`,
  `Papers.arxiv_2103_16763.toricGeneratorMatrix`, `Papers.arxiv_2103_16763.toricCode`,
  `Papers.arxiv_2103_16763.toricPolyEval`, `Papers.arxiv_2103_16763.toricZeroCount`.
* `Papers.arxiv_2103_16763.isMonomialEquivalent_generatedBy_of_mul_diag_perm`,
  `Papers.arxiv_2103_16763.isMonomialEquivalent_toricCode_of_affine_gl`,
  `Papers.arxiv_2103_16763.hammingMinDist_toricCode_eq_sub_sup_zeroCount`.
* `Papers.arxiv_2103_16763.emptyTetrahedronVertices`,
  `Papers.arxiv_2103_16763.emptyTetrahedron`,
  `Papers.arxiv_2103_16763.latticeSet_emptyTetrahedron_eq`.
* `Papers.arxiv_2103_16763.polytope21Vertices`, `Papers.arxiv_2103_16763.polytope22Vertices`,
  `Papers.arxiv_2103_16763.polytope31Vertices`, `Papers.arxiv_2103_16763.polytope32Vertices`,
  `Papers.arxiv_2103_16763.affineDependenceCoeffs`,
  `Papers.arxiv_2103_16763.HasPolytopeSignature`.

## Source correspondence

* `manuscript.tex`:
  * Section 1 (``, lines 89–124): `toricMonomialUnit`, `toricMonomial`,
    `toricGeneratorMatrix`, `toricCode`, `def:moneq`
    (`isMonomialEquivalent_generatedBy_of_mul_diag_perm`), affine unimodular invariance
    (`isMonomialEquivalent_toricCode_of_affine_gl`), White's empty tetrahedron $T(s, t)$
    (`emptyTetrahedronVertices`, `emptyTetrahedron`, `latticeSet_emptyTetrahedron_eq`).
  * Section 2 (lines 170–270): `eq:mindist` (`hammingMinDist_toricCode_eq_sub_sup_zeroCount`),
    planar $4$-point polygons $P^{(i)}_4$ and $\mathbb{R}^3$ embeddings $P'^{(i)}_4$
    (`planarFourVertices`, `embeddedFourVertices`).
  * Section 4 (lines 540–596, Tables `tab:1width` and `tab:2width`, `eq:affdep`):
    `polytope21Vertices`, `polytope22Vertices`, `polytope31Vertices`, `polytope32Vertices`,
    `width2Vertices`, `affineDependenceCoeffs`, `HasPolytopeSignature`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2103_16763

open Matrix TauCeti LatticePolytope
open scoped Pointwise

/-! ### 1. Monomial evaluation, generator matrices, and toric codes -/

section ToricCodeDefs

variable (F : Type*) [Field F] {m : ℕ}

/-- Monomial evaluation $\mathbf{x}^p = \prod_{i=0}^{m-1} x_i^{p_i} \in \mathbb{F}_q^*$ of an
integer exponent vector $p \in \mathbb{Z}^m$ at a torus point $\mathbf{x} \in (\mathbb{F}_q^*)^m$.
-/
def toricMonomialUnit (p : Fin m → ℤ) (x : Fin m → Fˣ) : Fˣ :=
  ∏ i : Fin m, x i ^ p i

theorem toricMonomialUnit_def (p : Fin m → ℤ) (x : Fin m → Fˣ) :
    toricMonomialUnit F p x = ∏ i : Fin m, x i ^ p i := rfl

/-- Monomial evaluation in the ambient field `F`. -/
def toricMonomial (p : Fin m → ℤ) (x : Fin m → Fˣ) : F :=
  (toricMonomialUnit F p x : F)

theorem toricMonomial_def (p : Fin m → ℤ) (x : Fin m → Fˣ) :
    toricMonomial F p x = (toricMonomialUnit F p x : F) := rfl

@[simp]
theorem toricMonomial_eq_coe_unit (p : Fin m → ℤ) (x : Fin m → Fˣ) :
    toricMonomial F p x = (toricMonomialUnit F p x : F) := rfl

@[simp]
theorem toricMonomialUnit_zero (x : Fin m → Fˣ) :
    toricMonomialUnit F (0 : Fin m → ℤ) x = 1 := by
  simp [toricMonomialUnit]

theorem toricMonomial_zero (x : Fin m → Fˣ) :
    toricMonomial F (0 : Fin m → ℤ) x = 1 := by
  simp [toricMonomial]

@[simp]
theorem toricMonomialUnit_add (p q : Fin m → ℤ) (x : Fin m → Fˣ) :
    toricMonomialUnit F (p + q) x = toricMonomialUnit F p x * toricMonomialUnit F q x := by
  simp [toricMonomialUnit, _root_.zpow_add, Finset.prod_mul_distrib]

@[simp]
theorem toricMonomialUnit_neg (p : Fin m → ℤ) (x : Fin m → Fˣ) :
    toricMonomialUnit F (-p) x = (toricMonomialUnit F p x)⁻¹ := by
  simp [toricMonomialUnit, _root_.zpow_neg, Finset.prod_inv_distrib]

theorem toricMonomial_ne_zero (p : Fin m → ℤ) (x : Fin m → Fˣ) :
    toricMonomial F p x ≠ 0 :=
  Units.ne_zero _

/-- The generator matrix $G_S$ of a toric code associated with a finite set of lattice points
$S \subseteq \mathbb{Z}^m$, with rows indexed by $S$ and columns indexed by $(\mathbb{F}_q^*)^m$.
-/
def toricGeneratorMatrix (S : Finset (Fin m → ℤ)) : Matrix S (Fin m → Fˣ) F :=
  Matrix.of fun p x ↦ toricMonomial F p.1 x

@[simp]
theorem toricGeneratorMatrix_apply (S : Finset (Fin m → ℤ)) (p : S) (x : Fin m → Fˣ) :
    toricGeneratorMatrix F S p x = toricMonomial F p.1 x := rfl

/-- The toric code $C_S \subseteq (\mathbb{F}_q)^{(\mathbb{F}_q^*)^m}$ generated by the rows of
$G_S$. -/
noncomputable def toricCode (S : Finset (Fin m → ℤ)) : LinearCode F (Fin m → Fˣ) :=
  (toricGeneratorMatrix F S).generatedBy

theorem toricCode_def (S : Finset (Fin m → ℤ)) :
    toricCode F S = (toricGeneratorMatrix F S).generatedBy := rfl

/-- `toricGeneratorMatrix F S` is a generator matrix for `toricCode F S`. -/
theorem isGeneratorMatrix_toricGeneratorMatrix (S : Finset (Fin m → ℤ)) :
    (toricCode F S).IsGeneratorMatrix (toricGeneratorMatrix F S) := by
  rw [LinearCode.isGeneratorMatrix_def]
  rfl

/-- Linear combination of lattice monomials $\sum_{p \in S} c_p \mathbf{x}^p$ evaluated at
$\mathbf{x} \in (\mathbb{F}_q^*)^m$. -/
def toricPolyEval {S : Finset (Fin m → ℤ)} (c : S → F) (x : Fin m → Fˣ) : F :=
  ∑ p : S, c p * toricMonomial F p.1 x

@[simp]
theorem toricPolyEval_apply {S : Finset (Fin m → ℤ)} (c : S → F) (x : Fin m → Fˣ) :
    toricPolyEval F c x = ∑ p : S, c p * toricMonomial F p.1 x := rfl

theorem vecMul_toricGeneratorMatrix_eq_toricPolyEval {S : Finset (Fin m → ℤ)} (c : S → F) :
    c ᵥ* toricGeneratorMatrix F S = toricPolyEval F c := by
  funext x
  simp [Matrix.vecMul, dotProduct, toricPolyEval]

/-- Every codeword in `toricCode F S` is the evaluation `toricPolyEval F c` for some coefficient
vector `c : S → F`. -/
theorem mem_toricCode_iff {S : Finset (Fin m → ℤ)} {w : (Fin m → Fˣ) → F} :
    w ∈ toricCode F S ↔ ∃ c : S → F, toricPolyEval F c = w := by
  rw [toricCode_def, Matrix.mem_generatedBy_iff]
  simp_rw [vecMul_toricGeneratorMatrix_eq_toricPolyEval]

end ToricCodeDefs

/-! ### 2. Generator-matrix monomial equivalence and affine unimodular invariance -/

section MonomialEquivalenceBridge

variable {F : Type*} [Field F]

/-- Matrix presentation of `def:moneq`: if $G_2 = G_1 \Delta \Pi$ where $\Delta = \mathrm{diag}(u)$
is an invertible diagonal matrix ($u : \iota \to F^*$) and $\Pi$ is the permutation matrix of
$e : \iota \simeq \kappa$ (sending column $j$ to column $e^{-1}(j)$), then the codes generated by
$G_1$ and $G_2$ are monomially equivalent in `TauCeti.IsMonomialEquivalent`. -/
theorem isMonomialEquivalent_generatedBy_of_mul_diag_perm
    {ρ ι κ : Type*} [Fintype ρ] [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (G₁ : Matrix ρ ι F) (G₂ : Matrix ρ κ F)
    (u : ι → Fˣ) (e : ι ≃ κ)
    (hG : G₂ = (G₁ * Matrix.diagonal fun i ↦ (u i : F)) *
      Matrix.of (fun i j ↦ if e i = j then (1 : F) else 0)) :
    IsMonomialEquivalent G₁.generatedBy G₂.generatedBy := by
  rw [isMonomialEquivalent_iff]
  refine ⟨u, e, ?_⟩
  ext w
  rw [Submodule.mem_map, Matrix.mem_generatedBy_iff]
  have hcol : ∀ (r : ρ) (j : κ),
      ((G₁ * Matrix.diagonal fun i ↦ (u i : F)) *
        Matrix.of (fun i j ↦ if e i = j then (1 : F) else 0)) r j =
        G₁ r (e.symm j) * (u (e.symm j) : F) := fun r j ↦ by
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.of_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_eq_single (e.symm j)]
    · simp
    · intro i _ hi
      have hne : e i ≠ j := fun h ↦ hi (e.eq_symm_apply.mpr h)
      simp [hne]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [Matrix.mem_generatedBy_iff] at hv
    obtain ⟨c, rfl⟩ := hv
    refine ⟨c, ?_⟩
    funext j
    simp only [LinearEquiv.coe_coe, monomialEquiv_apply, hG, Matrix.vecMul, dotProduct, hcol]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  · rintro ⟨c, rfl⟩
    refine ⟨c ᵥ* G₁, Matrix.mem_generatedBy_iff.mpr ⟨c, rfl⟩, ?_⟩
    funext j
    simp only [LinearEquiv.coe_coe, monomialEquiv_apply, hG, Matrix.vecMul, dotProduct, hcol]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ by ring

/-- Pointwise criterion for monomial equivalence of two toric codes: if there exist a unit vector
`u : (Fin m → Fˣ) → Fˣ`, a torus bijection `e : (Fin m → Fˣ) ≃ (Fin m → Fˣ)`, and a row bijection
`σ : S₁ ≃ S₂` such that `u (e.symm x) * toricMonomial F p.1 (e.symm x) = toricMonomial F (σ p).1 x`
for all `p : S₁` and `x`, then `toricCode F S₁` and `toricCode F S₂` are monomially equivalent. -/
theorem isMonomialEquivalent_toricCode_of_row_equiv {m : ℕ}
    {S₁ S₂ : Finset (Fin m → ℤ)}
    (u : (Fin m → Fˣ) → Fˣ) (e : (Fin m → Fˣ) ≃ (Fin m → Fˣ)) (σ : S₁ ≃ S₂)
    (hrow : ∀ (p : S₁) (x : Fin m → Fˣ),
      (u (e.symm x) : F) * toricMonomial F p.1 (e.symm x) = toricMonomial F (σ p).1 x) :
    IsMonomialEquivalent (toricCode F S₁) (toricCode F S₂) := by
  rw [isMonomialEquivalent_iff]
  refine ⟨u, e, ?_⟩
  ext w
  rw [Submodule.mem_map]
  simp only [mem_toricCode_iff]
  constructor
  · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
    refine ⟨fun q ↦ c (σ.symm q), ?_⟩
    funext x
    simp only [LinearEquiv.coe_coe, monomialEquiv_apply, toricPolyEval_apply]
    rw [Finset.mul_sum, ← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [Equiv.symm_apply_apply]
    calc
      c p * toricMonomial F (σ p).1 x
          = c p * ((u (e.symm x) : F) * toricMonomial F p.1 (e.symm x)) := by rw [← hrow p x]
      _ = (u (e.symm x) : F) * (c p * toricMonomial F p.1 (e.symm x)) := by ring
  · rintro ⟨c, rfl⟩
    refine ⟨toricPolyEval F (fun p ↦ c (σ p)), ⟨fun p ↦ c (σ p), rfl⟩, ?_⟩
    funext x
    simp only [LinearEquiv.coe_coe, monomialEquiv_apply, toricPolyEval_apply]
    rw [Finset.mul_sum, ← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    calc
      (u (e.symm x) : F) * (c (σ p) * toricMonomial F p.1 (e.symm x))
          = c (σ p) * ((u (e.symm x) : F) * toricMonomial F p.1 (e.symm x)) := by ring
      _ = c (σ p) * toricMonomial F (σ p).1 x := by rw [hrow p x]

private lemma zpow_finset_sum {G : Type*} [CommGroup G] {ι : Type*} (s : Finset ι)
    (a : G) (f : ι → ℤ) :
    a ^ (∑ i ∈ s, f i) = ∏ i ∈ s, a ^ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi, _root_.zpow_add, Finset.prod_insert hi, ih]

private lemma prod_zpow_comm {G : Type*} [CommGroup G] {ι : Type*} (s : Finset ι)
    (f : ι → G) (n : ℤ) :
    (∏ i ∈ s, f i) ^ n = ∏ i ∈ s, (f i) ^ n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.prod_insert hi, mul_zpow, Finset.prod_insert hi, ih]

/-- The torus automorphism induced by an integer matrix $A \in \mathrm{GL}(m, \mathbb{Z})$, sending
$\mathbf{x} \in (\mathbb{F}_q^*)^m$ to $j \mapsto \prod_i x_i^{A_{i, j}}$. -/
def torusGLMap {m : ℕ} (A : Matrix.GeneralLinearGroup (Fin m) ℤ) (x : Fin m → Fˣ) :
    Fin m → Fˣ :=
  fun j ↦ ∏ i : Fin m, x i ^ (A : Matrix (Fin m) (Fin m) ℤ) i j

theorem torusGLMap_def {m : ℕ} (A : Matrix.GeneralLinearGroup (Fin m) ℤ) (x : Fin m → Fˣ) :
    torusGLMap A x = fun j ↦ ∏ i : Fin m, x i ^ (A : Matrix (Fin m) (Fin m) ℤ) i j := rfl

theorem torusGLMap_mul {m : ℕ} (A B : Matrix.GeneralLinearGroup (Fin m) ℤ) (x : Fin m → Fˣ) :
    torusGLMap B (torusGLMap A x) = torusGLMap (A * B) x := by
  funext k
  simp only [torusGLMap, Units.val_mul, Matrix.mul_apply, prod_zpow_comm, zpow_finset_sum]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← _root_.zpow_mul]

@[simp]
theorem torusGLMap_one {m : ℕ} (x : Fin m → Fˣ) :
    torusGLMap (1 : Matrix.GeneralLinearGroup (Fin m) ℤ) x = x := by
  funext j
  simp only [torusGLMap, Units.val_one, Matrix.one_apply]
  rw [Finset.prod_eq_single j]
  · simp
  · intro i _ hij
    simp [hij]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

/-- Torus equivalence induced by $A \in \mathrm{GL}(m, \mathbb{Z})$. -/
def torusGLEquiv {m : ℕ} (A : Matrix.GeneralLinearGroup (Fin m) ℤ) :
    (Fin m → Fˣ) ≃ (Fin m → Fˣ) where
  toFun := torusGLMap A
  invFun := torusGLMap A⁻¹
  left_inv x := by rw [torusGLMap_mul, mul_inv_cancel, torusGLMap_one]
  right_inv x := by rw [torusGLMap_mul, inv_mul_cancel, torusGLMap_one]

@[simp]
theorem torusGLEquiv_apply {m : ℕ} (A : Matrix.GeneralLinearGroup (Fin m) ℤ) (x : Fin m → Fˣ) :
    torusGLEquiv A x = torusGLMap A x := rfl

@[simp]
theorem torusGLEquiv_symm_apply {m : ℕ} (A : Matrix.GeneralLinearGroup (Fin m) ℤ)
    (x : Fin m → Fˣ) :
    (torusGLEquiv A).symm x = torusGLMap A⁻¹ x := rfl

theorem toricMonomialUnit_mulVec_gl {m : ℕ} (A : Matrix.GeneralLinearGroup (Fin m) ℤ)
    (p : Fin m → ℤ) (x : Fin m → Fˣ) :
    toricMonomialUnit F ((A : Matrix (Fin m) (Fin m) ℤ) *ᵥ p) x =
      toricMonomialUnit F p (torusGLMap A x) := by
  simp only [toricMonomialUnit, torusGLMap, Matrix.mulVec, dotProduct,
    zpow_finset_sum, prod_zpow_comm]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← _root_.zpow_mul, mul_comm]

/-- **Affine unimodular invariance (`[LSchwarz, Theorem 4]`)**: if
$S_2 = \{A p + v \mid p \in S_1\}$ for $A \in \mathrm{GL}(m, \mathbb{Z})$ and $v \in \mathbb{Z}^m$,
then $C_{S_1}$ and $C_{S_2}$ are monomially equivalent. -/
theorem isMonomialEquivalent_toricCode_of_affine_gl {m : ℕ}
    (A : Matrix.GeneralLinearGroup (Fin m) ℤ) (v : Fin m → ℤ)
    (S₁ S₂ : Finset (Fin m → ℤ))
    (hS : S₂ = S₁.image fun p ↦ (A : Matrix (Fin m) (Fin m) ℤ) *ᵥ p + v) :
    IsMonomialEquivalent (toricCode F S₁) (toricCode F S₂) := by
  classical
  have hinj : Function.Injective (fun p : Fin m → ℤ ↦
      (A : Matrix (Fin m) (Fin m) ℤ) *ᵥ p + v) := by
    intro p q hpq
    have h1 : (A : Matrix (Fin m) (Fin m) ℤ) *ᵥ p = (A : Matrix (Fin m) (Fin m) ℤ) *ᵥ q :=
      add_right_cancel hpq
    have h2 := congrArg
      (fun w ↦ ((A⁻¹ : Matrix.GeneralLinearGroup (Fin m) ℤ) : Matrix (Fin m) (Fin m) ℤ) *ᵥ w)
      h1
    simpa [Matrix.mulVec_mulVec] using h2
  let e : (Fin m → Fˣ) ≃ (Fin m → Fˣ) := (torusGLEquiv A).symm
  let u : (Fin m → Fˣ) → Fˣ := fun y ↦ toricMonomialUnit F v (torusGLMap A⁻¹ y)
  let σ : S₁ ≃ S₂ :=
    { toFun := fun p ↦ ⟨(A : Matrix (Fin m) (Fin m) ℤ) *ᵥ p.1 + v, by
        rw [hS]
        exact Finset.mem_image_of_mem _ p.2⟩
      invFun := fun q ↦
        have hq : q.1 ∈ S₁.image (fun p ↦ (A : Matrix (Fin m) (Fin m) ℤ) *ᵥ p + v) := hS ▸ q.2
        ⟨(Finset.mem_image.mp hq).choose, (Finset.mem_image.mp hq).choose_spec.1⟩
      left_inv := fun p ↦ by
        apply Subtype.ext
        have hp : (A : Matrix (Fin m) (Fin m) ℤ) *ᵥ p.1 + v ∈
            S₁.image (fun p ↦ (A : Matrix (Fin m) (Fin m) ℤ) *ᵥ p + v) :=
          Finset.mem_image_of_mem _ p.2
        exact hinj (Finset.mem_image.mp hp).choose_spec.2
      right_inv := fun q ↦ by
        apply Subtype.ext
        have hq : q.1 ∈ S₁.image (fun p ↦ (A : Matrix (Fin m) (Fin m) ℤ) *ᵥ p + v) := hS ▸ q.2
        exact (Finset.mem_image.mp hq).choose_spec.2 }
  refine isMonomialEquivalent_toricCode_of_row_equiv u e σ fun p x ↦ ?_
  have he : e.symm x = torusGLMap A x := rfl
  have hu : u (e.symm x) = toricMonomialUnit F v x := by
    simp only [u, he, torusGLMap_mul, mul_inv_cancel, torusGLMap_one]
  have hσ : (σ p).1 = (A : Matrix (Fin m) (Fin m) ℤ) *ᵥ p.1 + v := rfl
  rw [toricMonomial_eq_coe_unit, toricMonomial_eq_coe_unit, hu, he, hσ]
  simp only [toricMonomialUnit_add, Units.val_mul, toricMonomialUnit_mulVec_gl]
  exact mul_comm (toricMonomialUnit F v x : F)
    (toricMonomialUnit F p.1 (torusGLMap A x) : F)

end MonomialEquivalenceBridge

/-! ### 3. Minimum distance via zero counts (`eq:mindist`) and unit pyramids -/

section MinDistanceFormula

variable (F : Type*) [Field F] [Fintype F] [DecidableEq F] {m : ℕ}

/-- Number of zeros $Z(c)$ in $(\mathbb{F}_q^*)^m$ of the linear combination
$\sum_{p \in S} c_p \mathbf{x}^p$. -/
def toricZeroCount (S : Finset (Fin m → ℤ)) (c : S → F) : ℕ :=
  (Finset.univ.filter fun x : Fin m → Fˣ ↦ toricPolyEval F c x = 0).card

theorem toricZeroCount_def (S : Finset (Fin m → ℤ)) (c : S → F) :
    toricZeroCount F S c =
      (Finset.univ.filter fun x : Fin m → Fˣ ↦ toricPolyEval F c x = 0).card := rfl

theorem toricZeroCount_le_card (S : Finset (Fin m → ℤ)) (c : S → F) :
    toricZeroCount F S c ≤ (Fintype.card F - 1) ^ m := by
  calc
    toricZeroCount F S c ≤ Fintype.card (Fin m → Fˣ) := Finset.card_le_univ _
    _ = (Fintype.card Fˣ) ^ m := by simp
    _ = (Fintype.card F - 1) ^ m := by rw [Fintype.card_units]

/-- Complement relation between Hamming weight and zero count on $(\mathbb{F}_q^*)^m$:
$\mathrm{wt}(\epsilon(c)) + Z(c) = (q - 1)^m$. -/
theorem hammingNorm_toricPolyEval_add_toricZeroCount (S : Finset (Fin m → ℤ)) (c : S → F) :
    hammingNorm (toricPolyEval F c) + toricZeroCount F S c = (Fintype.card F - 1) ^ m := by
  simp only [hammingNorm, toricZeroCount, ne_eq]
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin m → Fˣ))) (p := fun x ↦ toricPolyEval F c x = 0)
  have hcard : (Finset.univ : Finset (Fin m → Fˣ)).card = (Fintype.card F - 1) ^ m := by
    simp [Fintype.card_units]
  omega

theorem hammingNorm_toricPolyEval_eq_sub (S : Finset (Fin m → ℤ)) (c : S → F) :
    hammingNorm (toricPolyEval F c) = (Fintype.card F - 1) ^ m - toricZeroCount F S c := by
  have h := hammingNorm_toricPolyEval_add_toricZeroCount F S c
  omega

/-- **Equation (`eq:mindist`)**: when the monomial evaluation map $c \mapsto \epsilon(c)$ is
injective on `S → F` and `S` is nonempty, the minimum Hamming distance of `toricCode F S` equals
$(q - 1)^m - \max_{c \neq 0} Z(c)$. -/
theorem hammingMinDist_toricCode_eq_sub_sup_zeroCount
    (S : Finset (Fin m → ℤ)) (hS : S.Nonempty)
    (hinj : Function.Injective (toricPolyEval F (S := S))) :
    Set.hammingMinDist (toricCode F S : Set ((Fin m → Fˣ) → F)) =
      (Fintype.card F - 1) ^ m -
        (Finset.univ.filter fun c : S → F ↦ c ≠ 0).sup (toricZeroCount F S) := by
  classical
  have hNontriv_coeff : (Finset.univ.filter fun c : S → F ↦ c ≠ 0).Nonempty := by
    obtain ⟨p0, hp0⟩ := hS
    refine ⟨Pi.single ⟨p0, hp0⟩ 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    intro h0
    have h1 := congrFun h0 ⟨p0, hp0⟩
    simp at h1
  have hcode_ne_bot : (toricCode F S).toAddSubgroup ≠ ⊥ := by
    obtain ⟨c0, hc0⟩ := hNontriv_coeff
    have hc0_ne : c0 ≠ 0 := (Finset.mem_filter.mp hc0).2
    intro hbot
    have hmem : toricPolyEval F c0 ∈ (toricCode F S).toAddSubgroup :=
      (mem_toricCode_iff F).mpr ⟨c0, rfl⟩
    rw [hbot, AddSubgroup.mem_bot] at hmem
    exact hc0_ne (hinj (hmem.trans (by ext x; simp [toricPolyEval])))
  have hset_eq : (toricCode F S : Set ((Fin m → Fˣ) → F)) =
      ((toricCode F S).toAddSubgroup : Set ((Fin m → Fˣ) → F)) := rfl
  rw [hset_eq, Set.hammingMinDist_eq_sInf_hammingNorm]
  apply le_antisymm
  · obtain ⟨cmax, hcmax_mem, hcmax_eq⟩ :=
      Finset.exists_mem_eq_sup _ hNontriv_coeff (toricZeroCount F S)
    have hcmax_ne : cmax ≠ 0 := (Finset.mem_filter.mp hcmax_mem).2
    have hev_ne : toricPolyEval F cmax ≠ 0 := by
      intro h0
      exact hcmax_ne (hinj (h0.trans (by ext x; simp [toricPolyEval])))
    refine Nat.sInf_le ⟨toricPolyEval F cmax, (mem_toricCode_iff F).mpr ⟨cmax, rfl⟩, hev_ne, ?_⟩
    rw [hammingNorm_toricPolyEval_eq_sub, hcmax_eq]
  · refine le_csInf ?_ ?_
    · obtain ⟨w, hw, hw0⟩ :=
        (toricCode F S).toAddSubgroup.bot_or_exists_ne_zero.resolve_left hcode_ne_bot
      exact ⟨hammingNorm w, w, hw, hw0, rfl⟩
    · rintro d ⟨w, hw, hw0, rfl⟩
      obtain ⟨c, rfl⟩ := (mem_toricCode_iff F).mp hw
      have hc_ne : c ≠ 0 := by
        rintro rfl
        exact hw0 (by ext x; simp [toricPolyEval])
      rw [hammingNorm_toricPolyEval_eq_sub]
      exact Nat.sub_le_sub_left
        (Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc_ne⟩)) _

/-- If every nonzero coefficient vector on $S$ has strictly fewer than $(q - 1)^m$ zeros on
$(\mathbb{F}_q^*)^m$, then the evaluation map $c \mapsto \epsilon(c)$ is injective. -/
theorem injective_toricPolyEval_of_zeroCount_lt
    (S : Finset (Fin m → ℤ))
    (hlt : ∀ c : S → F, c ≠ 0 → toricZeroCount F S c < (Fintype.card F - 1) ^ m) :
    Function.Injective (toricPolyEval F (S := S)) := by
  intro c₁ c₂ h12
  by_contra hne
  have hdiff_ne : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr hne
  have hzero_all : ∀ x : Fin m → Fˣ, toricPolyEval F (c₁ - c₂) x = 0 := fun x ↦ by
    simp only [toricPolyEval_apply, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    have hx := congrFun h12 x
    simp only [toricPolyEval_apply] at hx
    exact sub_eq_zero.mpr hx
  have hcount : toricZeroCount F S (c₁ - c₂) = (Fintype.card F - 1) ^ m := by
    simp only [toricZeroCount, Finset.filter_true_of_mem (fun x _ ↦ hzero_all x),
      Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_units]
  exact Nat.lt_irrefl _ (hcount ▸ hlt (c₁ - c₂) hdiff_ne)

/-- Exact minimum distance formula when $\max_{c \neq 0} Z(c) = M < (q - 1)^m$. -/
theorem hammingMinDist_toricCode_eq_sub_of_bound
    (S : Finset (Fin m → ℤ)) (hS : S.Nonempty) (M : ℕ)
    (hM_lt : M < (Fintype.card F - 1) ^ m)
    (hbound : ∀ c : S → F, c ≠ 0 → toricZeroCount F S c ≤ M)
    (hattain : ∃ c : S → F, c ≠ 0 ∧ toricZeroCount F S c = M) :
    Set.hammingMinDist (toricCode F S : Set ((Fin m → Fˣ) → F)) =
      (Fintype.card F - 1) ^ m - M := by
  classical
  have hinj : Function.Injective (toricPolyEval F (S := S)) :=
    injective_toricPolyEval_of_zeroCount_lt F S fun c hc ↦
      Nat.lt_of_le_of_lt (hbound c hc) hM_lt
  rw [hammingMinDist_toricCode_eq_sub_sup_zeroCount F S hS hinj]
  congr 1
  apply le_antisymm
  · refine Finset.sup_le fun c hc ↦ ?_
    exact hbound c (Finset.mem_filter.mp hc).2
  · obtain ⟨cmax, hcmax_ne, hcmax_eq⟩ := hattain
    calc
      M = toricZeroCount F S cmax := hcmax_eq.symm
      _ ≤ (Finset.univ.filter fun c : S → F ↦ c ≠ 0).sup (toricZeroCount F S) :=
          Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ cmax, hcmax_ne⟩)

/-- Lower bound on minimum distance when $Z(c) \le M < (q - 1)^m$ for all $c \neq 0$. -/
theorem hammingMinDist_toricCode_ge_sub_of_bound
    (S : Finset (Fin m → ℤ)) (hS : S.Nonempty) (M : ℕ)
    (hM_lt : M < (Fintype.card F - 1) ^ m)
    (hbound : ∀ c : S → F, c ≠ 0 → toricZeroCount F S c ≤ M) :
    (Fintype.card F - 1) ^ m - M ≤
      Set.hammingMinDist (toricCode F S : Set ((Fin m → Fˣ) → F)) := by
  classical
  have hinj : Function.Injective (toricPolyEval F (S := S)) :=
    injective_toricPolyEval_of_zeroCount_lt F S fun c hc ↦
      Nat.lt_of_le_of_lt (hbound c hc) hM_lt
  rw [hammingMinDist_toricCode_eq_sub_sup_zeroCount F S hS hinj]
  refine Nat.sub_le_sub_left ?_ _
  exact Finset.sup_le fun c hc ↦ hbound c (Finset.mem_filter.mp hc).2

/-- **Unit pyramid minimum-distance bound (`[SS2, Theorem 2.3]`)**: if every nonzero linear
combination on $S_0 \subseteq \mathbb{Z}^2$ has at most $M$ zeros in $(\mathbb{F}_q^*)^2$ with
$q - 1 \le M$, then every nonzero linear combination on the unit pyramid
$S_1 = \{(a, b, 0) \mid (a, b) \in S_0\} \cup \{(0, 0, 1)\} \subseteq \mathbb{Z}^3$ has at most
$(q - 1) M$ zeros in $(\mathbb{F}_q^*)^3$. -/
theorem unitPyramid_zeroCount_le
    (S₀ : Finset (Fin 2 → ℤ)) (M : ℕ) (hM : Fintype.card F - 1 ≤ M)
    (hbound : ∀ c : S₀ → F, c ≠ 0 → toricZeroCount F S₀ c ≤ M) :
    let S₁ : Finset (Fin 3 → ℤ) :=
      insert ![0, 0, 1] (S₀.image fun p ↦ ![p 0, p 1, 0])
    ∀ c : S₁ → F, c ≠ 0 → toricZeroCount F S₁ c ≤ (Fintype.card F - 1) * M := by
  classical
  intro S₁ c hc
  let pTop : Fin 3 → ℤ := ![0, 0, 1]
  have hpTop_mem : pTop ∈ S₁ := Finset.mem_insert_self _ _
  have hpTop_notMem : pTop ∉ S₀.image (fun p : Fin 2 → ℤ ↦ ![p 0, p 1, 0]) := by
    simp only [Finset.mem_image, not_exists, not_and]
    intro p _ h
    have h2 := congrFun h 2
    simp [pTop] at h2
  let c₀ : S₀ → F := fun p ↦
    c ⟨![p.1 0, p.1 1, 0], Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ p.2)⟩
  have heval_split : ∀ (x y z : Fˣ),
      toricPolyEval F c ![x, y, z] =
        toricPolyEval F c₀ ![x, y] + c ⟨pTop, hpTop_mem⟩ * (z : F) := by
    intro x y z
    simp only [toricPolyEval_apply]
    have hattach1 : (∑ p : S₁, c p * toricMonomial F p.1 ![x, y, z]) =
        ∑ q ∈ S₁, if hq : q ∈ S₁ then c ⟨q, hq⟩ * toricMonomial F q ![x, y, z] else 0 := by
      rw [← Finset.sum_attach S₁]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp [q.2]
    have hattach0 : (∑ p : S₀, c₀ p * toricMonomial F p.1 ![x, y]) =
        ∑ q ∈ S₀, if hq : q ∈ S₀ then c₀ ⟨q, hq⟩ * toricMonomial F q ![x, y] else 0 := by
      rw [← Finset.sum_attach S₀]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp [q.2]
    rw [hattach1, hattach0, Finset.sum_insert hpTop_notMem]
    simp only [hpTop_mem, ↓reduceDIte]
    have hinj_emb : Function.Injective (fun p : Fin 2 → ℤ ↦ (![p 0, p 1, 0] : Fin 3 → ℤ)) := by
      intro p q hpq
      ext i
      fin_cases i
      · exact congrFun hpq 0
      · exact congrFun hpq 1
    rw [Finset.sum_image (fun a _ b _ hab ↦ hinj_emb hab)]
    have htop_mon : toricMonomial F pTop ![x, y, z] = (z : F) := by
      simp [toricMonomial, toricMonomialUnit, Fin.prod_univ_three, pTop]
    rw [htop_mon, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hmem1 : (![p 0, p 1, 0] : Fin 3 → ℤ) ∈ S₁ :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hp)
    simp only [hmem1, hp, ↓reduceDIte]
    have hmon : toricMonomial F ![p 0, p 1, 0] ![x, y, z] = toricMonomial F p ![x, y] := by
      simp [toricMonomial, toricMonomialUnit, Fin.prod_univ_three, Fin.prod_univ_two]
    rw [hmon]
  let e3 : (Fin 3 → Fˣ) ≃ (Fˣ × Fˣ) × Fˣ :=
    { toFun := fun v ↦ ((v 0, v 1), v 2)
      invFun := fun t ↦ ![t.1.1, t.1.2, t.2]
      left_inv := fun v ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun t ↦ by cases t with | mk a b => cases a; rfl }
  have hcard_eq : toricZeroCount F S₁ c =
      ∑ xy : Fˣ × Fˣ,
        (Finset.univ.filter fun z : Fˣ ↦
          toricPolyEval F c₀ ![xy.1, xy.2] + c ⟨pTop, hpTop_mem⟩ * (z : F) = 0).card := by
    simp only [toricZeroCount]
    rw [← Finset.card_map e3.toEmbedding, Finset.map_filter]
    have hmap_univ : Finset.univ.map e3.toEmbedding =
        (Finset.univ : Finset (Fˣ × Fˣ)) ×ˢ (Finset.univ : Finset Fˣ) := by
      ext t; simp
    rw [hmap_univ, Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun xy _ ↦ ?_
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    change (if toricPolyEval F c ![xy.1, xy.2, z] = 0 then 1 else 0) = _
    rw [heval_split]
  rw [hcard_eq]
  by_cases hE : c ⟨pTop, hpTop_mem⟩ = 0
  · have hc₀_ne : c₀ ≠ 0 := by
      intro h0
      apply hc
      ext ⟨q, hq⟩
      rcases Finset.mem_insert.mp hq with rfl | hq'
      · exact hE
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq'
        exact congrFun h0 ⟨p, hp⟩
    have hterm : ∀ xy : Fˣ × Fˣ,
        (Finset.univ.filter fun z : Fˣ ↦
          toricPolyEval F c₀ ![xy.1, xy.2] + c ⟨pTop, hpTop_mem⟩ * (z : F) = 0).card =
          if toricPolyEval F c₀ ![xy.1, xy.2] = 0 then Fintype.card F - 1 else 0 := fun xy ↦ by
      simp only [hE, zero_mul, add_zero]
      by_cases h0 : toricPolyEval F c₀ ![xy.1, xy.2] = 0
      · simp only [h0, ↓reduceIte, Finset.filter_true, Finset.card_univ, Fintype.card_units]
      · simp only [h0, ↓reduceIte, Finset.filter_false, Finset.card_empty]
    simp_rw [hterm]
    let e2 : (Fin 2 → Fˣ) ≃ Fˣ × Fˣ :=
      { toFun := fun v ↦ (v 0, v 1)
        invFun := fun t ↦ ![t.1, t.2]
        left_inv := fun v ↦ by ext i; fin_cases i <;> rfl
        right_inv := fun t ↦ by cases t; rfl }
    have hcount2 : (Finset.univ.filter fun xy : Fˣ × Fˣ ↦
        toricPolyEval F c₀ ![xy.1, xy.2] = 0).card = toricZeroCount F S₀ c₀ := by
      simp only [toricZeroCount]
      rw [← Finset.card_map e2.toEmbedding, Finset.map_filter]
      have hu : Finset.univ.map e2.toEmbedding = Finset.univ := by ext t; simp
      rw [hu]
      rfl
    have hsum_ite : (∑ xy : Fˣ × Fˣ,
        if toricPolyEval F c₀ ![xy.1, xy.2] = 0 then Fintype.card F - 1 else 0) =
        (Finset.univ.filter fun xy : Fˣ × Fˣ ↦
          toricPolyEval F c₀ ![xy.1, xy.2] = 0).card * (Fintype.card F - 1) := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    rw [hsum_ite, hcount2, mul_comm]
    exact Nat.mul_le_mul_left _ (hbound c₀ hc₀_ne)
  · have hterm_le : ∀ xy : Fˣ × Fˣ,
        (Finset.univ.filter fun z : Fˣ ↦
          toricPolyEval F c₀ ![xy.1, xy.2] +
            c ⟨pTop, hpTop_mem⟩ * (z : F) = 0).card ≤ 1 := fun xy ↦ by
      rw [Finset.card_le_one]
      intro z₁ hz₁ z₂ hz₂
      have h1 := (Finset.mem_filter.mp hz₁).2
      have h2 := (Finset.mem_filter.mp hz₂).2
      have heq : c ⟨pTop, hpTop_mem⟩ * (z₁ : F) = c ⟨pTop, hpTop_mem⟩ * (z₂ : F) := by
        linear_combination h1 - h2
      exact Units.ext (mul_left_cancel₀ hE heq)
    calc
      ∑ xy : Fˣ × Fˣ,
          (Finset.univ.filter fun z : Fˣ ↦
            toricPolyEval F c₀ ![xy.1, xy.2] + c ⟨pTop, hpTop_mem⟩ * (z : F) = 0).card
          ≤ ∑ _xy : Fˣ × Fˣ, 1 := Finset.sum_le_sum fun xy _ ↦ hterm_le xy
      _ = (Fintype.card F - 1) * (Fintype.card F - 1) := by
          simp [Fintype.card_units]
      _ ≤ (Fintype.card F - 1) * M := Nat.mul_le_mul_left _ hM

end MinDistanceFormula

/-! ### 4. Lattice polytope families in $\mathbb{R}^2$ and $\mathbb{R}^3$ -/

section PolytopeFamilies

/-- The four vertex set of White's empty tetrahedron $T(s, t)$:
$\{(0,0,0), (1,0,0), (0,0,1), (s,t,1)\}$. -/
def emptyTetrahedronVertices (s t : ℤ) : Finset (Fin 3 → ℤ) :=
  {![0, 0, 0], ![1, 0, 0], ![0, 0, 1], ![s, t, 1]}

theorem emptyTetrahedronVertices_def (s t : ℤ) :
    emptyTetrahedronVertices s t = {![0, 0, 0], ![1, 0, 0], ![0, 0, 1], ![s, t, 1]} := rfl

/-- White's empty tetrahedron $T(s, t) = \mathrm{Conv}\{(0,0,0), (1,0,0), (0,0,1), (s,t,1)\}$
in $\mathbb{R}^3$. -/
def emptyTetrahedron (s t : ℤ) : Set (Fin 3 → ℝ) :=
  latticePolytope (emptyTetrahedronVertices s t)

theorem emptyTetrahedron_def (s t : ℤ) :
    emptyTetrahedron s t = latticePolytope (emptyTetrahedronVertices s t) := rfl

theorem card_emptyTetrahedronVertices {s t : ℤ} (ht : t ≠ 0) :
    (emptyTetrahedronVertices s t).card = 4 := by
  classical
  have h01 : (![0, 0, 0] : Fin 3 → ℤ) ∉ ({![1, 0, 0], ![0, 0, 1], ![s, t, 1]} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨?_, ?_, ?_⟩
    · intro h; exact absurd (congrFun h 0) (by decide)
    · intro h; exact absurd (congrFun h 2) (by decide)
    · intro h; have h2 := congrFun h 2; simp at h2
  have h12 : (![1, 0, 0] : Fin 3 → ℤ) ∉ ({![0, 0, 1], ![s, t, 1]} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨?_, ?_⟩
    · intro h; exact absurd (congrFun h 0) (by decide)
    · intro h; have h2 := congrFun h 2; simp at h2
  have h23 : (![0, 0, 1] : Fin 3 → ℤ) ≠ ![s, t, 1] := by
    intro h
    have h1 := congrFun h 1
    simp at h1
    exact ht h1.symm
  rw [emptyTetrahedronVertices, Finset.card_insert_of_notMem h01,
    Finset.card_insert_of_notMem h12, Finset.card_pair h23]

/-- **White's empty-tetrahedron lattice point property**: when $1 \le t$ and $\gcd(s, t) = 1$,
the only integer lattice points in $T(s, t) \subset \mathbb{R}^3$ are its four vertices. -/
theorem latticeSet_emptyTetrahedron_eq {s : ℤ} {t : ℕ} (ht : 1 ≤ t) (hcop : Int.gcd s t = 1) :
    latticeSet (emptyTetrahedron s (t : ℤ)) 1 = (emptyTetrahedronVertices s (t : ℤ) : Set _) := by
  classical
  ext z
  rw [mem_latticeSet, Nat.cast_one, emptyTetrahedron_def]
  have h1smul : (1 : ℝ) • latticePolytope (emptyTetrahedronVertices s (t : ℤ)) =
      latticePolytope (emptyTetrahedronVertices s (t : ℤ)) := one_smul _ _
  rw [h1smul, mem_latticePolytope_iff_exists_weights, Finset.mem_coe]
  constructor
  · rintro ⟨w, hw0, hwsum, hwz⟩
    let v₀ : emptyTetrahedronVertices s t := ⟨![0, 0, 0], by simp [emptyTetrahedronVertices]⟩
    let v₁ : emptyTetrahedronVertices s t := ⟨![1, 0, 0], by simp [emptyTetrahedronVertices]⟩
    let v₂ : emptyTetrahedronVertices s t := ⟨![0, 0, 1], by simp [emptyTetrahedronVertices]⟩
    let v₃ : emptyTetrahedronVertices s t := ⟨![s, t, 1], by simp [emptyTetrahedronVertices]⟩
    have ht_ne : (t : ℤ) ≠ 0 := by omega
    have hcard : (emptyTetrahedronVertices s t).card = 4 := card_emptyTetrahedronVertices ht_ne
    have h01 : v₀ ≠ v₁ := by
      intro h
      have hv : (![0, 0, 0] : Fin 3 → ℤ) 0 = (![1, 0, 0] : Fin 3 → ℤ) 0 :=
        congrFun (Subtype.ext_iff.mp h) 0
      exact absurd hv (by decide)
    have h02 : v₀ ≠ v₂ := by
      intro h
      have hv : (![0, 0, 0] : Fin 3 → ℤ) 2 = (![0, 0, 1] : Fin 3 → ℤ) 2 :=
        congrFun (Subtype.ext_iff.mp h) 2
      exact absurd hv (by decide)
    have h03 : v₀ ≠ v₃ := by
      intro h
      have hv : (![0, 0, 0] : Fin 3 → ℤ) 2 = (![s, (t : ℤ), 1] : Fin 3 → ℤ) 2 :=
        congrFun (Subtype.ext_iff.mp h) 2
      simp at hv
    have h12 : v₁ ≠ v₂ := by
      intro h
      have hv : (![1, 0, 0] : Fin 3 → ℤ) 0 = (![0, 0, 1] : Fin 3 → ℤ) 0 :=
        congrFun (Subtype.ext_iff.mp h) 0
      exact absurd hv (by decide)
    have h13 : v₁ ≠ v₃ := by
      intro h
      have hv : (![1, 0, 0] : Fin 3 → ℤ) 2 = (![s, (t : ℤ), 1] : Fin 3 → ℤ) 2 :=
        congrFun (Subtype.ext_iff.mp h) 2
      simp at hv
    have h23 : v₂ ≠ v₃ := by
      intro h
      have h1 : (![0, 0, 1] : Fin 3 → ℤ) 1 = (![s, (t : ℤ), 1] : Fin 3 → ℤ) 1 :=
        congrFun (Subtype.ext_iff.mp h) 1
      simp at h1
      exact ht_ne h1.symm
    have huniv : (Finset.univ : Finset (emptyTetrahedronVertices s t)) = {v₀, v₁, v₂, v₃} := by
      symm
      refine Finset.eq_univ_of_card {v₀, v₁, v₂, v₃} ?_
      rw [Fintype.card_coe, hcard,
        Finset.card_insert_of_notMem (by simp [h01, h02, h03]),
        Finset.card_insert_of_notMem (by simp [h12, h13]),
        Finset.card_pair h23]
    have hsum_w : w v₀ + w v₁ + w v₂ + w v₃ = 1 := by
      have hs := hwsum
      rw [huniv, Finset.sum_insert (by simp [h01, h02, h03]),
        Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23] at hs
      linarith
    have hz0 : (z 0 : ℝ) = w v₁ + w v₃ * (s : ℝ) := by
      have h := congrFun hwz 0
      rw [huniv, Finset.sum_insert (by simp [h01, h02, h03]),
        Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23] at h
      simp [v₀, v₁, v₂, v₃, intCast_apply] at h
      linarith
    have hz1 : (z 1 : ℝ) = w v₃ * (t : ℝ) := by
      have h := congrFun hwz 1
      rw [huniv, Finset.sum_insert (by simp [h01, h02, h03]),
        Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23] at h
      simp [v₀, v₁, v₂, v₃, intCast_apply] at h
      linarith
    have hz2 : (z 2 : ℝ) = w v₂ + w v₃ := by
      have h := congrFun hwz 2
      rw [huniv, Finset.sum_insert (by simp [h01, h02, h03]),
        Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23] at h
      simp [v₀, v₁, v₂, v₃, intCast_apply] at h
      linarith
    have hw_v0 := hw0 v₀; have hw_v1 := hw0 v₁; have hw_v2 := hw0 v₂; have hw_v3 := hw0 v₃
    have hz2_bounds : 0 ≤ (z 2 : ℝ) ∧ (z 2 : ℝ) ≤ 1 := ⟨by linarith, by linarith⟩
    have hz2_int : z 2 = 0 ∨ z 2 = 1 := by
      have hlo : (0 : ℤ) ≤ z 2 := by exact_mod_cast hz2_bounds.1
      have hhi : z 2 ≤ (1 : ℤ) := by exact_mod_cast hz2_bounds.2
      omega
    rcases hz2_int with hz2_0 | hz2_1
    · have hw2_0 : w v₂ = 0 := by rw [hz2_0, Int.cast_zero] at hz2; linarith
      have hw3_0 : w v₃ = 0 := by rw [hz2_0, Int.cast_zero] at hz2; linarith
      have hz1_0 : z 1 = 0 := by
        apply Int.cast_injective (α := ℝ)
        rw [hz1, hw3_0, zero_mul, Int.cast_zero]
      have hz0_bounds : 0 ≤ (z 0 : ℝ) ∧ (z 0 : ℝ) ≤ 1 := by
        rw [hz0, hw3_0, zero_mul, add_zero]
        exact ⟨hw_v1, by linarith⟩
      have hz0_int : z 0 = 0 ∨ z 0 = 1 := by
        have hlo : (0 : ℤ) ≤ z 0 := by exact_mod_cast hz0_bounds.1
        have hhi : z 0 ≤ (1 : ℤ) := by exact_mod_cast hz0_bounds.2
        omega
      rcases hz0_int with hz0_0 | hz0_1
      · have hzeq : z = ![0, 0, 0] := by ext i; fin_cases i <;> simp [hz0_0, hz1_0, hz2_0]
        rw [hzeq]; simp [emptyTetrahedronVertices]
      · have hzeq : z = ![1, 0, 0] := by ext i; fin_cases i <;> simp [hz0_1, hz1_0, hz2_0]
        rw [hzeq]; simp [emptyTetrahedronVertices]
    · have hw0_0 : w v₀ = 0 := by rw [hz2_1, Int.cast_one] at hz2; linarith
      have hw1_0 : w v₁ = 0 := by rw [hz2_1, Int.cast_one] at hz2; linarith
      have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
      have hz1_bounds : 0 ≤ (z 1 : ℝ) ∧ (z 1 : ℝ) ≤ (t : ℝ) := by
        rw [hz1]
        refine ⟨mul_nonneg hw_v3 ht_pos.le, ?_⟩
        have hw3_le1 : w v₃ ≤ 1 := by linarith
        exact mul_le_of_le_one_left ht_pos.le hw3_le1
      have hz1_int_bounds : (0 : ℤ) ≤ z 1 ∧ z 1 ≤ (t : ℤ) :=
        ⟨by exact_mod_cast hz1_bounds.1, by exact_mod_cast hz1_bounds.2⟩
      have hw3_eq : w v₃ = (z 1 : ℝ) / (t : ℝ) := by
        rw [hz1, mul_div_cancel_right₀ _ ht_pos.ne']
      have hz0_rel : (z 0 : ℤ) * (t : ℤ) = (z 1 : ℤ) * s := by
        apply Int.cast_injective (α := ℝ)
        push_cast
        rw [hz0, hw1_0, zero_add, hw3_eq]
        field_simp [ht_pos.ne']
      have hdvd_prod : (t : ℤ) ∣ (z 1 : ℤ) * s := ⟨z 0, by linarith⟩
      have hcop_nat : Nat.Coprime t s.natAbs := by
        change Nat.gcd t s.natAbs = 1
        rw [Nat.gcd_comm]
        simpa [Int.gcd] using hcop
      have hcop_abs : IsCoprime (t : ℤ) (s.natAbs : ℤ) :=
        Nat.isCoprime_iff_coprime.mpr hcop_nat
      have hcop' : IsCoprime (t : ℤ) s := by
        rcases Int.natAbs_eq s with hs | hs
        · conv_rhs => rw [hs]
          exact hcop_abs
        · conv_rhs => rw [hs]
          exact hcop_abs.neg_right
      have hdvd_z1 : (t : ℤ) ∣ z 1 := hcop'.dvd_of_dvd_mul_right hdvd_prod
      obtain ⟨k, hk⟩ := hdvd_z1
      have hk_bounds : k = 0 ∨ k = 1 := by
        have ht_posZ : (0 : ℤ) < (t : ℤ) := by omega
        have hk_nonneg : 0 ≤ k := nonneg_of_mul_nonneg_right (hk ▸ hz1_int_bounds.1) ht_posZ
        have hk_le_one : k ≤ 1 := by
          have htk : (t : ℤ) * k ≤ (t : ℤ) * 1 := by
            rw [mul_one, ← hk]
            exact hz1_int_bounds.2
          exact le_of_mul_le_mul_left htk ht_posZ
        omega
      rcases hk_bounds with h0 | h1
      · have hz1_0 : z 1 = 0 := by simp [hk, h0]
        have hmul0 : (z 0 : ℤ) * (t : ℤ) = 0 := by rw [hz0_rel, hz1_0, zero_mul]
        have hz0_0 : z 0 = 0 := (mul_eq_zero.mp hmul0).resolve_right ht_ne
        have hzeq : z = ![0, 0, 1] := by ext i; fin_cases i <;> simp [hz0_0, hz1_0, hz2_1]
        rw [hzeq]; simp [emptyTetrahedronVertices]
      · have hz1_t : z 1 = (t : ℤ) := by simp [hk, h1]
        have hmul_s : (z 0 : ℤ) * (t : ℤ) = s * (t : ℤ) := by rw [hz0_rel, hz1_t, mul_comm]
        have hz0_s : z 0 = s := mul_right_cancel₀ ht_ne hmul_s
        have hzeq : z = ![s, (t : ℤ), 1] := by ext i; fin_cases i <;> simp [hz0_s, hz1_t, hz2_1]
        rw [hzeq]; simp [emptyTetrahedronVertices]
  · intro hz
    rw [← mem_latticePolytope_iff_exists_weights]
    exact intCast_mem_latticePolytope hz

/-- The four lattice-equivalence class representatives of planar $4$-point polygons
$P^{(1)}_4, P^{(2)}_4, P^{(3)}_4, P^{(4)}_4$ (`fig:fourpoints`). -/
def planarFourVertices : Fin 4 → Finset (Fin 2 → ℤ)
  | 0 => {![0, 0], ![1, 0], ![2, 0], ![3, 0]}
  | 1 => {![0, 0], ![1, 0], ![2, 0], ![0, 1]}
  | 2 => {![0, 0], ![1, 0], ![0, 1], ![1, 1]}
  | 3 => {![0, 0], ![1, 0], ![0, 1], ![-1, -1]}

theorem planarFourVertices_def (i : Fin 4) :
    planarFourVertices i =
      match i with
      | 0 => {![0, 0], ![1, 0], ![2, 0], ![3, 0]}
      | 1 => {![0, 0], ![1, 0], ![2, 0], ![0, 1]}
      | 2 => {![0, 0], ![1, 0], ![0, 1], ![1, 1]}
      | 3 => {![0, 0], ![1, 0], ![0, 1], ![-1, -1]} := by
  fin_cases i <;> rfl

/-- Embedding $P'^{(i)}_4 = P^{(i)}_4 \times \{0\} \subseteq \mathbb{R}^3$ (`sec. 2`). -/
def embeddedFourVertices (i : Fin 4) : Finset (Fin 3 → ℤ) :=
  (planarFourVertices i).image fun p ↦ ![p 0, p 1, 0]

theorem embeddedFourVertices_def (i : Fin 4) :
    embeddedFourVertices i = (planarFourVertices i).image fun p ↦ ![p 0, p 1, 0] := rfl

/-- Table 1 (`tab:1width`) signature $(2, 1)$ five-point polytope vertices:
$\{(0,0,0), (1,0,0), (0,0,1), (-1,0,0), (s,t,1)\}$. -/
def polytope21Vertices (s t : ℤ) : Finset (Fin 3 → ℤ) :=
  {![0, 0, 0], ![1, 0, 0], ![0, 0, 1], ![-1, 0, 0], ![s, t, 1]}

theorem polytope21Vertices_def (s t : ℤ) :
    polytope21Vertices s t = {![0, 0, 0], ![1, 0, 0], ![0, 0, 1], ![-1, 0, 0], ![s, t, 1]} := rfl

/-- Table 1 (`tab:1width`) signature $(2, 2)$ five-point polytope vertices:
$\{(0,0,0), (1,0,0), (0,1,0), (1,1,0), (0,0,1)\}$. -/
def polytope22Vertices : Finset (Fin 3 → ℤ) :=
  {![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![1, 1, 0], ![0, 0, 1]}

theorem polytope22Vertices_def :
    polytope22Vertices = {![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![1, 1, 0], ![0, 0, 1]} := rfl

/-- Table 1 (`tab:1width`) signature $(3, 1)$ five-point polytope vertices:
$\{(0,0,0), (1,0,0), (0,1,0), (-1,-1,0), (0,0,1)\}$. -/
def polytope31Vertices : Finset (Fin 3 → ℤ) :=
  {![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![-1, -1, 0], ![0, 0, 1]}

theorem polytope31Vertices_def :
    polytope31Vertices = {![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![-1, -1, 0], ![0, 0, 1]} := rfl

/-- Table 1 (`tab:1width`) signature $(3, 2)$ five-point polytope vertices:
$\{(0,0,0), (1,0,0), (0,1,0), (0,0,1), (s,t,1)\}$. -/
def polytope32Vertices (s t : ℤ) : Finset (Fin 3 → ℤ) :=
  {![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![s, t, 1]}

theorem polytope32Vertices_def (s t : ℤ) :
    polytope32Vertices s t = {![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![s, t, 1]} := rfl

/-- The nine width-$2$ five-point polytope representatives in $\mathbb{R}^3$ from Table 2
(`tab:2width`). -/
def width2Vertices : Fin 9 → Finset (Fin 3 → ℤ)
  | 0 => {![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![-1, -1, 0], ![1, 2, 3]}
  | 1 => {![0, 0, 0], ![1, 0, 0], ![0, 0, 1], ![1, 1, 1], ![-2, -1, -2]}
  | 2 => {![0, 0, 0], ![1, 0, 0], ![0, 0, 1], ![1, 2, 1], ![-1, -1, -1]}
  | 3 => {![0, 0, 0], ![1, 0, 0], ![0, 0, 1], ![1, 3, 1], ![-1, -2, -1]}
  | 4 => {![0, 0, 0], ![1, 0, 0], ![0, 0, 1], ![2, 5, 1], ![-1, -2, -1]}
  | 5 => {![0, 0, 0], ![1, 0, 0], ![0, 0, 1], ![2, 5, 1], ![-1, -1, -1]}
  | 6 => {![0, 0, 0], ![1, 0, 0], ![0, 0, 1], ![2, 7, 1], ![-1, -2, -1]}
  | 7 => {![0, 0, 0], ![1, 0, 0], ![0, 0, 1], ![3, 7, 1], ![-2, -3, -1]}
  | 8 => {![0, 0, 0], ![1, 0, 0], ![0, 0, 1], ![2, 5, 1], ![-3, -5, -2]}

theorem width2Vertices_def (i : Fin 9) :
    width2Vertices i =
      match i with
      | 0 => {![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![-1, -1, 0], ![1, 2, 3]}
      | 1 => {![0, 0, 0], ![1, 0, 0], ![0, 0, 1], ![1, 1, 1], ![-2, -1, -2]}
      | 2 => {![0, 0, 0], ![1, 0, 0], ![0, 0, 1], ![1, 2, 1], ![-1, -1, -1]}
      | 3 => {![0, 0, 0], ![1, 0, 0], ![0, 0, 1], ![1, 3, 1], ![-1, -2, -1]}
      | 4 => {![0, 0, 0], ![1, 0, 0], ![0, 0, 1], ![2, 5, 1], ![-1, -2, -1]}
      | 5 => {![0, 0, 0], ![1, 0, 0], ![0, 0, 1], ![2, 5, 1], ![-1, -1, -1]}
      | 6 => {![0, 0, 0], ![1, 0, 0], ![0, 0, 1], ![2, 7, 1], ![-1, -2, -1]}
      | 7 => {![0, 0, 0], ![1, 0, 0], ![0, 0, 1], ![3, 7, 1], ![-2, -3, -1]}
      | 8 => {![0, 0, 0], ![1, 0, 0], ![0, 0, 1], ![2, 5, 1], ![-3, -5, -2]} := by
  fin_cases i <;> rfl

/-- Signed determinant volume $w_k$ of the four points $\{p_j\}_{j \neq k}$ for an ordered
$5$-tuple $p : \mathrm{Fin}\, 5 \to \mathbb{Z}^3$, and alternating affine dependence coefficients
$c_k = (-1)^k w_k$ (`eq:affdep`). -/
def affineDependenceCoeffs (p : Fin 5 → (Fin 3 → ℤ)) (k : Fin 5) : ℤ :=
  let others : Fin 4 → (Fin 3 → ℤ) := fun j ↦ p (k.succAbove j)
  let M : Matrix (Fin 3) (Fin 3) ℤ :=
    Matrix.of fun r c ↦ others (Fin.succ r) c - others 0 c
  ((-1 : ℤ) ^ (k : ℕ)) * M.det

theorem affineDependenceCoeffs_def (p : Fin 5 → (Fin 3 → ℤ)) (k : Fin 5) :
    affineDependenceCoeffs p k =
      let others : Fin 4 → (Fin 3 → ℤ) := fun j ↦ p (k.succAbove j)
      let M : Matrix (Fin 3) (Fin 3) ℤ :=
        Matrix.of fun r c ↦ others (Fin.succ r) c - others 0 c
      ((-1 : ℤ) ^ (k : ℕ)) * M.det := rfl

/-- An ordered $5$-tuple of lattice points in $\mathbb{Z}^3$ has unordered signature $(i, j)$ if
its alternating affine dependence coefficients `affineDependenceCoeffs p` vanish in sum and have
$(i, j)$ (or $(j, i)$) positive and negative entries (`eq:affdep`). -/
def HasPolytopeSignature (p : Fin 5 → (Fin 3 → ℤ)) (i j : ℕ) : Prop :=
  (∑ k : Fin 5, affineDependenceCoeffs p k) = 0 ∧
  (∀ r : Fin 3, (∑ k : Fin 5, affineDependenceCoeffs p k * p k r) = 0) ∧
  let pos := (Finset.univ.filter fun k : Fin 5 ↦ 0 < affineDependenceCoeffs p k).card
  let neg := (Finset.univ.filter fun k : Fin 5 ↦ affineDependenceCoeffs p k < 0).card
  (pos = i ∧ neg = j) ∨ (pos = j ∧ neg = i)

theorem hasPolytopeSignature_iff (p : Fin 5 → (Fin 3 → ℤ)) (i j : ℕ) :
    HasPolytopeSignature p i j ↔
      (∑ k : Fin 5, affineDependenceCoeffs p k) = 0 ∧
      (∀ r : Fin 3, (∑ k : Fin 5, affineDependenceCoeffs p k * p k r) = 0) ∧
      let pos := (Finset.univ.filter fun k : Fin 5 ↦ 0 < affineDependenceCoeffs p k).card
      let neg := (Finset.univ.filter fun k : Fin 5 ↦ affineDependenceCoeffs p k < 0).card
      (pos = i ∧ neg = j) ∨ (pos = j ∧ neg = i) := Iff.rfl

end PolytopeFamilies

end Papers.arxiv_2103_16763
