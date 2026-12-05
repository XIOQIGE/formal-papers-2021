module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Battarbee, Delaram Kahrobaei,
   Siamak F. Shahandashti, "Cryptanalysis of Semidirect Product Key Exchange Using Matrices Over
   Non-Commutative Rings", arXiv:2105.07692, https://arxiv.org/abs/2105.07692. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2105_07692.CayleyHamiltonAttack
public import Papers.arxiv_2105_07692.MAKE
public import Papers.arxiv_2105_07692.NonCommutativeAttack

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Group Ring Representations and Inverting the Block Embedding

This module formalizes Section 5 (*Group Ring Representations*), Subsection 5.1 (*Mapping to
Matrices over a Commutative Ring*), and Subsection 5.2 (*Inverting $\psi$*) of Christopher
Battarbee, Delaram Kahrobaei, and Siamak F. Shahandashti, *Cryptanalysis of Semidirect Product
Key Exchange Using Matrices Over Non-Commutative Rings* (`arXiv:2105.07692`,
`main.tex`), together with non-degenerate intended-domain
non-vacuity witnesses over $\mathbb{Z}_7[S_3]$.

## Main definitions

* `Papers.arxiv_2105_07692.leftRegMatrix`: the left-regular permutation matrix
  $T_g \in M_m(R)$ with $(T_{g_i})_{k,j} = 1$ iff $g_i g_j = g_k$ (`main.tex:196`).
* `Papers.arxiv_2105_07692.leftRegRep` and `Papers.arxiv_2105_07692.leftRegGLRep`: the
  left-regular representation as group homomorphisms $G \to^* M_m(R)$ and
  $T : G \to^* GL(m, R)$ (`main.tex:194-196`).
* `Papers.arxiv_2105_07692.groupRingMatrixAlgHom` and
  `Papers.arxiv_2105_07692.groupRingMatrixHom`: the linear extension
  $\phi : R[G] \to M_m(R)$, $\sum_{g \in G} a_g \cdot g \mapsto \sum_{g \in G} a_g \cdot T_g$
  (`main.tex:200-202`).
* `Papers.arxiv_2105_07692.groupRingMatrixInv` and
  `Papers.arxiv_2105_07692.blockGroupRingInv`: explicit $R$-linear left inverses of $\phi$
  and $\psi$ (`main.tex:221-223`).

## Main results

* `Papers.arxiv_2105_07692.linearIndependent_leftRegMatrix`: the matrices
  $\{T_g : g \in G\}$ are linearly independent over $R$ (`main.tex:215-216`).
* `Papers.arxiv_2105_07692.prop_phi_exists`: **Proposition 3** (``,
  `main.tex:206-217`), proving $\phi : R[G] \to M_m(R)$ is an injective ring homomorphism.
* `Papers.arxiv_2105_07692.existsUnique_decomp_in_leftRegMatrix_basis` and
  `Papers.arxiv_2105_07692.blockGroupRingInv_leftInverse`: unique basis decomposition and
  blockwise inversion of $\psi$ (`main.tex:221-223`).
* `Papers.arxiv_2105_07692.group_ring_make_attack_recovery`: end-to-end cryptanalysis of
  MAKE over $M_n(R[G])$ recovering the exact shared key $K = K_A = K_B$.
* `Papers.arxiv_2105_07692.monoidAlgebra_perm_fin3_noncomm` and
  `Papers.arxiv_2105_07692.make_noncomm_attack_witness`: non-degenerate intended-domain
  witnesses on $M_2(\mathbb{Z}_7[S_3])$ with non-invertible, non-commuting $H_1, H_2$.
-/

public section

namespace Papers.arxiv_2105_07692

open scoped Matrix

section LeftRegularRepresentation

variable (R : Type*) [Semiring R] {G : Type*} [Group G] {m : ℕ}

/-- The left-regular representation matrix $T_g \in M_m(R)$ of $g \in G$ with respect to an
enumeration $e : \mathrm{Fin}\,m \simeq G$ (`main.tex:196`): $(T_g)_{k,j} = 1$ if
$g \cdot e(j) = e(k)$ and $0$ otherwise. -/
def leftRegMatrix (e : Fin m ≃ G) (g : G) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun k j ↦ if e.symm (g * e j) = k then 1 else 0

theorem leftRegMatrix_apply_eq_one_of_mul (e : Fin m ≃ G) (g : G) (k j : Fin m)
    (h : g * e j = e k) : leftRegMatrix R e g k j = 1 := by
  have hk : e.symm (g * e j) = k := by rw [h, Equiv.symm_apply_apply]
  simp [leftRegMatrix, hk]

theorem leftRegMatrix_apply_eq_zero_of_mul_ne (e : Fin m ≃ G) (g : G) (k j : Fin m)
    (h : g * e j ≠ e k) : leftRegMatrix R e g k j = 0 := by
  have hk : e.symm (g * e j) ≠ k := fun heq ↦ h (by rw [← heq, Equiv.apply_symm_apply])
  simp [leftRegMatrix, hk]

theorem leftRegMatrix_apply_one_col (e : Fin m ≃ G) (g : G) (k : Fin m) :
    leftRegMatrix R e g k (e.symm 1) = if e.symm g = k then 1 else 0 := by
  simp [leftRegMatrix]

/-- The identity element $1 \in G$ maps to the identity matrix $I_m$ (`main.tex:194, 215`). -/
@[simp]
theorem leftRegMatrix_one (e : Fin m ≃ G) : leftRegMatrix R e 1 = 1 := by
  ext k j
  by_cases hkj : k = j
  · subst hkj
    rw [Matrix.one_apply_eq]
    exact leftRegMatrix_apply_eq_one_of_mul R e 1 k k (one_mul _)
  · rw [Matrix.one_apply_ne hkj]
    refine leftRegMatrix_apply_eq_zero_of_mul_ne R e 1 k j ?_
    rw [one_mul]
    exact fun h ↦ hkj (e.injective h).symm

/-- Left-regular matrices satisfy $T_{g_1 g_2} = T_{g_1} T_{g_2}$ (`main.tex:194, 213`). -/
@[simp]
theorem leftRegMatrix_mul (e : Fin m ≃ G) (g₁ g₂ : G) :
    leftRegMatrix R e (g₁ * g₂) = leftRegMatrix R e g₁ * leftRegMatrix R e g₂ := by
  ext k j
  rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm (g₂ * e j))]
  · simp only [leftRegMatrix, Matrix.of_apply, Equiv.apply_symm_apply, ↓reduceIte, mul_one,
      mul_assoc]
  · intro l _ hl
    have hne : e.symm (g₂ * e j) ≠ l := fun h ↦ hl h.symm
    simp [leftRegMatrix, hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The left-regular representation as a monoid homomorphism $G \to^* M_m(R)$
(`main.tex:194-196`). -/
def leftRegRep (e : Fin m ≃ G) : G →* Matrix (Fin m) (Fin m) R where
  toFun := leftRegMatrix R e
  map_one' := leftRegMatrix_one R e
  map_mul' := leftRegMatrix_mul R e

@[simp]
theorem leftRegRep_apply (e : Fin m ≃ G) (g : G) : leftRegRep R e g = leftRegMatrix R e g := by
  rfl

/-- The left-regular representation into the general linear group $T : G \to^* GL(m, R)$
(`main.tex:194`). -/
def leftRegGLRep (e : Fin m ≃ G) : G →* Matrix.GeneralLinearGroup (Fin m) R :=
  MonoidHom.toHomUnits (leftRegRep R e)

@[simp]
theorem coe_leftRegGLRep (e : Fin m ≃ G) (g : G) :
    ((leftRegGLRep R e g : Matrix.GeneralLinearGroup (Fin m) R) : Matrix (Fin m) (Fin m) R) =
      leftRegMatrix R e g := by
  rfl

/-- Disjointness of supports (`main.tex:216`): distinct group elements $g_1 \neq g_2$ never
satisfy $g_1 e(j) = e(k)$ and $g_2 e(j) = e(k)$ simultaneously (faithfulness of the left
regular action). -/
theorem leftRegMatrix_disjoint_support (e : Fin m ≃ G) {g₁ g₂ : G} (hne : g₁ ≠ g₂)
    (k j : Fin m) : ¬ (g₁ * e j = e k ∧ g₂ * e j = e k) := by
  rintro ⟨h₁, h₂⟩
  exact hne (mul_right_cancel (h₁.trans h₂.symm))

end LeftRegularRepresentation

section GroupRingEmbedding

noncomputable section

variable (R : Type*) [CommRing R] {G : Type*} [Group G] {m : ℕ}

/-- Linear independence of the left-regular matrices $\{T_g : g \in G\}$ over any commutative
ring $R$ (`main.tex:215-216, 222`). -/
theorem linearIndependent_leftRegMatrix (e : Fin m ≃ G) :
    LinearIndependent R (leftRegMatrix R e) := by
  rw [linearIndependent_iff']
  intro s c hc g₀ hg₀
  have hentry := congrFun (congrFun hc (e.symm g₀)) (e.symm 1)
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at hentry
  rw [Finset.sum_eq_single g₀] at hentry
  · rw [leftRegMatrix_apply_eq_one_of_mul R e g₀ (e.symm g₀) (e.symm 1)
      (by simp), mul_one] at hentry
    exact hentry
  · intro g _ hne
    rw [leftRegMatrix_apply_eq_zero_of_mul_ne R e g (e.symm g₀) (e.symm 1)
      (by simpa using hne), mul_zero]
  · intro hnotmem
    exact absurd hg₀ hnotmem

/-- The $R$-algebra extension $\phi : R[G] \to_R M_m(R)$ of the left-regular representation,
mapping $\sum_{g \in G} a_g \cdot g \mapsto \sum_{g \in G} a_g \cdot T_g$ (`main.tex:200-202`). -/
def groupRingMatrixAlgHom (e : Fin m ≃ G) :
    MonoidAlgebra R G →ₐ[R] Matrix (Fin m) (Fin m) R :=
  MonoidAlgebra.lift R (Matrix (Fin m) (Fin m) R) G (leftRegRep R e)

/-- The ring homomorphism $\phi : R[G] \to M_m(R)$ of Subsection 5.1 (`main.tex:200-208`). -/
def groupRingMatrixHom (e : Fin m ≃ G) :
    MonoidAlgebra R G →+* Matrix (Fin m) (Fin m) R :=
  (groupRingMatrixAlgHom R e).toRingHom

@[simp]
theorem groupRingMatrixHom_single (e : Fin m ≃ G) (g : G) (a : R) :
    groupRingMatrixHom R e (MonoidAlgebra.single g a) = a • leftRegMatrix R e g := by
  change MonoidAlgebra.lift R (Matrix (Fin m) (Fin m) R) G (leftRegRep R e)
    (MonoidAlgebra.single g a) = a • leftRegMatrix R e g
  rw [MonoidAlgebra.lift_single, leftRegRep_apply]

/-- Sum formula for $\phi$ matching `main.tex:202`:
$\phi\bigl(\sum_{g \in G} a_g \cdot g\bigr) = \sum_{g \in G} a_g \cdot T_g$. -/
theorem groupRingMatrixHom_apply_sum (e : Fin m ≃ G) (x : MonoidAlgebra R G) :
    groupRingMatrixHom R e x = ∑ k : Fin m, x.coeff (e k) • leftRegMatrix R e (e k) := by
  have hx : x = ∑ k : Fin m, MonoidAlgebra.single (e k) (x.coeff (e k)) := by
    apply MonoidAlgebra.ext
    ext g
    rw [MonoidAlgebra.coeff_sum]
    symm
    rw [← Finsupp.applyAddHom_apply, map_sum, Finset.sum_eq_single (e.symm g)]
    · simp
    · intro k _ hk
      have hne : e k ≠ g := fun h ↦ hk (e.symm_apply_eq.mpr h.symm).symm
      simp [MonoidAlgebra.coeff_single, hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  conv_lhs => rw [hx]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [groupRingMatrixHom_single]

/-- Sum formula for $\phi$ indexed directly over `[Fintype G]` (`main.tex:202`). -/
theorem groupRingMatrixHom_apply_sum_fintype [Fintype G] (e : Fin m ≃ G)
    (x : MonoidAlgebra R G) :
    groupRingMatrixHom R e x = ∑ g : G, x.coeff g • leftRegMatrix R e g := by
  rw [groupRingMatrixHom_apply_sum]
  exact Equiv.sum_comp e (fun g ↦ x.coeff g • leftRegMatrix R e g)

/-- Closed-form entry formula for $\phi(x)$: $(\phi(x))_{k,j} = x_{e(k) e(j)^{-1}}$. -/
theorem groupRingMatrixHom_apply_entry (e : Fin m ≃ G) (x : MonoidAlgebra R G) (k j : Fin m) :
    groupRingMatrixHom R e x k j = x.coeff (e k * (e j)⁻¹) := by
  rw [groupRingMatrixHom_apply_sum, Matrix.sum_apply, Finset.sum_eq_single (e.symm (e k * (e j)⁻¹))]
  · simp only [Matrix.smul_apply, smul_eq_mul, Equiv.apply_symm_apply]
    rw [leftRegMatrix_apply_eq_one_of_mul R e (e k * (e j)⁻¹) k j (inv_mul_cancel_right _ _),
      mul_one]
  · intro l _ hl
    simp only [Matrix.smul_apply, smul_eq_mul]
    have hne : e l * e j ≠ e k := by
      intro h
      apply hl
      apply e.injective
      rw [Equiv.apply_symm_apply]
      exact eq_mul_inv_of_mul_eq h
    rw [leftRegMatrix_apply_eq_zero_of_mul_ne R e (e l) k j hne, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **Proposition 3** (``, `main.tex:206-217`): for any commutative ring
$R$ and finite group $G$ enumerated by $e : \mathrm{Fin}\,m \simeq G$, the left-regular ring
homomorphism $\phi : R[G] \to M_m(R)$ is injective. -/
theorem prop_phi_exists (e : Fin m ≃ G) :
    Function.Injective (groupRingMatrixHom R e) := by
  intro x y hxy
  apply MonoidAlgebra.ext
  ext g
  have h := congrFun (congrFun hxy (e.symm g)) (e.symm 1)
  simpa [groupRingMatrixHom_apply_entry] using h

/-- Coordinate-free form of **Proposition 3** (``, `main.tex:206-208`):
for any commutative ring $R$ and finite group $G$ of cardinality $m = |G|$, there exists an
injective ring homomorphism $\phi : R[G] \to M_m(R)$. -/
theorem prop_phi_exists_fintype [Fintype G] :
    ∃ φ : MonoidAlgebra R G →+* Matrix (Fin (Fintype.card G)) (Fin (Fintype.card G)) R,
      Function.Injective φ := by
  classical
  let e : Fin (Fintype.card G) ≃ G := (Fintype.equivFin G).symm
  exact ⟨groupRingMatrixHom R e, prop_phi_exists R e⟩

end

end GroupRingEmbedding

section InvertingPsi

noncomputable section

variable (R : Type*) [CommRing R] {G : Type*} [Group G] {m : ℕ}

/-- Explicit $R$-linear left inverse of $\phi : R[G] \to M_m(R)$ (`main.tex:222`), reading the
group-ring coefficients directly from the identity column $e^{-1}(1)$. -/
def groupRingMatrixInv (e : Fin m ≃ G) :
    Matrix (Fin m) (Fin m) R →ₗ[R] MonoidAlgebra R G where
  toFun M := ∑ k : Fin m, MonoidAlgebra.single (e k) (M k (e.symm 1))
  map_add' M₁ M₂ := by
    simp only [Matrix.add_apply, MonoidAlgebra.single_add, Finset.sum_add_distrib]
  map_smul' r M := by
    simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [MonoidAlgebra.smul_single, smul_eq_mul]

/-- `groupRingMatrixInv R e` is a left inverse to `groupRingMatrixHom R e` (`main.tex:222`). -/
@[simp]
theorem groupRingMatrixInv_leftInverse (e : Fin m ≃ G) (x : MonoidAlgebra R G) :
    groupRingMatrixInv R e (groupRingMatrixHom R e x) = x := by
  apply MonoidAlgebra.ext
  ext g
  change (∑ k : Fin m, MonoidAlgebra.single (e k)
    (groupRingMatrixHom R e x k (e.symm 1))).coeff g = x.coeff g
  rw [MonoidAlgebra.coeff_sum, ← Finsupp.applyAddHom_apply, map_sum,
    Finset.sum_eq_single (e.symm g)]
  · simp [groupRingMatrixHom_apply_entry]
  · intro k _ hk
    have hne : e k ≠ g := fun h ↦ hk (e.symm_apply_eq.mpr h.symm).symm
    simp [MonoidAlgebra.coeff_single, hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Unique decomposition in the basis $\{T_g : g \in G\}$ of $\mathrm{im}(\phi)$
(`main.tex:222`): every matrix $Y$ in the image of $\phi$ admits unique coefficients
$c : G \to R$ such that $Y = \sum_{g \in G} c(g) \cdot T_g$. -/
theorem existsUnique_decomp_in_leftRegMatrix_basis (e : Fin m ≃ G)
    {Y : Matrix (Fin m) (Fin m) R}
    (hY : Y ∈ Set.range (groupRingMatrixHom R e)) :
    ∃! c : G → R, Y = ∑ k : Fin m, c (e k) • leftRegMatrix R e (e k) := by
  rcases hY with ⟨x, rfl⟩
  refine ⟨fun g ↦ x.coeff g, groupRingMatrixHom_apply_sum R e x, fun c hc ↦ ?_⟩
  funext g
  have h1 := congrFun (congrFun hc (e.symm g)) (e.symm 1)
  rw [groupRingMatrixHom_apply_entry, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    inv_one, mul_one, Matrix.sum_apply, Finset.sum_eq_single (e.symm g)] at h1
  · simp only [Matrix.smul_apply, smul_eq_mul, Equiv.apply_symm_apply] at h1
    rw [leftRegMatrix_apply_eq_one_of_mul R e g (e.symm g) (e.symm 1) (by simp), mul_one] at h1
    exact h1.symm
  · intro k _ hk
    simp only [Matrix.smul_apply, smul_eq_mul]
    have hne : e k * e (e.symm 1) ≠ e (e.symm g) := by
      simp only [Equiv.apply_symm_apply, mul_one]
      exact fun h ↦ hk (e.symm_apply_eq.mpr h.symm).symm
    rw [leftRegMatrix_apply_eq_zero_of_mul_ne R e (e k) (e.symm g) (e.symm 1) hne, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Blockwise explicit $R$-linear left inverse of
$\psi : M_n(R[G]) \to M_{mn}(R)$ (`main.tex:221-223`), recovering each entry $K_{i,j} \in R[G]$
by applying `groupRingMatrixInv` to the $(i, j)$-th $m \times m$ block. -/
def blockGroupRingInv (n : ℕ) (e : Fin m ≃ G) :
    Matrix (Fin (m * n)) (Fin (m * n)) R →ₗ[R] Matrix (Fin n) (Fin n) (MonoidAlgebra R G) where
  toFun B := Matrix.of fun i j ↦ groupRingMatrixInv R e (extractBlock n m B i j)
  map_add' B₁ B₂ := by
    apply Matrix.ext
    intro i j
    change groupRingMatrixInv R e (extractBlock n m (B₁ + B₂) i j) =
      groupRingMatrixInv R e (extractBlock n m B₁ i j) +
        groupRingMatrixInv R e (extractBlock n m B₂ i j)
    rw [← map_add]
    congr 1
    ext g h
    simp [extractBlock_apply]
  map_smul' r B := by
    apply Matrix.ext
    intro i j
    change groupRingMatrixInv R e (extractBlock n m (r • B) i j) =
      r • groupRingMatrixInv R e (extractBlock n m B i j)
    rw [← map_smul]
    congr 1
    ext g h
    simp [extractBlock_apply]

/-- `blockGroupRingInv n R e` is an exact left inverse to
$\psi = \mathrm{blockMatrixRingHom}\,n\,(\mathrm{groupRingMatrixHom}\,R\,e)$
(`main.tex:221-223`). -/
@[simp]
theorem blockGroupRingInv_leftInverse (n : ℕ) (e : Fin m ≃ G)
    (A : Matrix (Fin n) (Fin n) (MonoidAlgebra R G)) :
    blockGroupRingInv R n e (blockMatrixRingHom n (groupRingMatrixHom R e) A) = A := by
  apply Matrix.ext
  intro i j
  change groupRingMatrixInv R e
    (extractBlock n m (blockMatrixRingHom n (groupRingMatrixHom R e) A) i j) = A i j
  rw [extractBlock_blockMatrixRingHom, groupRingMatrixInv_leftInverse]

/-- End-to-end cryptanalysis of MAKE over a group ring $R[G]$ (`main.tex:155-223`):
given a commutative ring $R$, a finite group $G$ enumerated by $e : \mathrm{Fin}\,m \simeq G$,
matrix dimension $n$, public matrices $H_1, H_2, M \in M_n(R[G])$, and secret exponents
$x, y \in \mathbb{N}$:
1. The public linear system $L(\psi(M)) t = \mathrm{vec}(\psi(M + H_1 A H_2 - A))$ over $R$
   has at least one solution $t \in R^{(mn)^2}$;
2. For every such solution $t$, applying `blockGroupRingInv` to
   $\psi(A) + \mathrm{vec}^{-1}(L(\psi(B)) t)$ recovers the exact shared secret key
   $K_A = K_B \in M_n(R[G])$. -/
theorem group_ring_make_attack_recovery (n : ℕ) (e : Fin m ≃ G)
    (H₁ H₂ M : Matrix (Fin n) (Fin n) (MonoidAlgebra R G)) (x y : ℕ) :
    (∃ t : Fin ((m * n) * (m * n)) → R,
      attackMatrix (blockMatrixRingHom n (groupRingMatrixHom R e) H₁)
          (blockMatrixRingHom n (groupRingMatrixHom R e) H₂)
          (blockMatrixRingHom n (groupRingMatrixHom R e) M) *ᵥ t =
        vecFin (blockMatrixRingHom n (groupRingMatrixHom R e)
          (M + H₁ * makeSum H₁ H₂ M x * H₂ - makeSum H₁ H₂ M x))) ∧
    (∀ t : Fin ((m * n) * (m * n)) → R,
      attackMatrix (blockMatrixRingHom n (groupRingMatrixHom R e) H₁)
          (blockMatrixRingHom n (groupRingMatrixHom R e) H₂)
          (blockMatrixRingHom n (groupRingMatrixHom R e) M) *ᵥ t =
        vecFin (blockMatrixRingHom n (groupRingMatrixHom R e)
          (M + H₁ * makeSum H₁ H₂ M x * H₂ - makeSum H₁ H₂ M x)) →
      blockGroupRingInv R n e
        (blockMatrixRingHom n (groupRingMatrixHom R e) (makeSum H₁ H₂ M x) +
          unvecFin (attackMatrix (blockMatrixRingHom n (groupRingMatrixHom R e) H₁)
            (blockMatrixRingHom n (groupRingMatrixHom R e) H₂)
            (blockMatrixRingHom n (groupRingMatrixHom R e) (makeSum H₁ H₂ M y)) *ᵥ t)) =
        makeKeyAlice H₁ H₂ M x y) := by
  refine ⟨noncomm_attack_exists_solution (groupRingMatrixHom R e) H₁ H₂ M x, fun t ht ↦ ?_⟩
  rw [(noncomm_attack_recover_psi_key (groupRingMatrixHom R e) H₁ H₂ M x y t ht).2,
    blockGroupRingInv_leftInverse]

end

end InvertingPsi

section NonVacuityWitnesses

/-- The group ring $\mathbb{Z}_7[S_3]$ is genuinely non-commutative: transpositions
$(0\,1)$ and $(1\,2)$ yield non-commuting basis elements. -/
theorem monoidAlgebra_perm_fin3_noncomm :
    ∃ a b : MonoidAlgebra (ZMod 7) (Equiv.Perm (Fin 3)), a * b ≠ b * a := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have hστ : σ * τ ≠ τ * σ := by
    intro h
    have h0 := congrArg (fun p : Equiv.Perm (Fin 3) ↦ p 0) h
    have h1 : (σ * τ) 0 = (1 : Fin 3) := by decide
    have h2 : (τ * σ) 0 = (2 : Fin 3) := by decide
    rw [h1, h2] at h0
    exact absurd h0 (by decide)
  refine ⟨MonoidAlgebra.single σ 1, MonoidAlgebra.single τ 1, ?_⟩
  intro hab
  have hc := congrArg (fun x : MonoidAlgebra (ZMod 7) (Equiv.Perm (Fin 3)) ↦ x.coeff (σ * τ)) hab
  rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul] at hc
  simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply, ↓reduceIte, hστ.symm] at hc
  exact absurd hc (by decide)

/-- Non-degenerate intended-domain joint witness for the entire paper's framework over the
non-commutative group ring $R = \mathbb{Z}_7[S_3]$ ($m = 6$, $n = 2$, $k = 12$):
there exist non-invertible, non-commuting matrices $H_1, H_2 \in M_2(\mathbb{Z}_7[S_3])$, a
nonzero public matrix $M \in M_2(\mathbb{Z}_7[S_3])$, and secret exponents $x = 2, y = 3$ such
that $\phi : R \to M_6(\mathbb{Z}_7)$ and $\psi : M_2(R) \to M_{12}(\mathbb{Z}_7)$ are
injective ring homomorphisms, the exchanged transcripts $A \neq B$ are distinct, the shared key
$K_A = K_B$ is nonzero, and the linear-algebraic attack recovers $K_A = K_B$ explicitly. -/
theorem make_noncomm_attack_witness :
    ∃ (e : Fin 6 ≃ Equiv.Perm (Fin 3))
      (H₁ H₂ M : Matrix (Fin 2) (Fin 2) (MonoidAlgebra (ZMod 7) (Equiv.Perm (Fin 3)))),
      Function.Injective (groupRingMatrixHom (ZMod 7) e) ∧
      Function.Injective (blockMatrixRingHom 2 (groupRingMatrixHom (ZMod 7) e)) ∧
      ¬ IsUnit H₁ ∧ ¬ IsUnit H₂ ∧ H₁ * H₂ ≠ H₂ * H₁ ∧
      makeSum H₁ H₂ M 2 ≠ makeSum H₁ H₂ M 3 ∧
      makeKeyAlice H₁ H₂ M 2 3 = makeKeyBob H₁ H₂ M 2 3 ∧
      makeKeyAlice H₁ H₂ M 2 3 ≠ 0 ∧
      ∃ t : Fin ((6 * 2) * (6 * 2)) → ZMod 7,
        attackMatrix (blockMatrixRingHom 2 (groupRingMatrixHom (ZMod 7) e) H₁)
            (blockMatrixRingHom 2 (groupRingMatrixHom (ZMod 7) e) H₂)
            (blockMatrixRingHom 2 (groupRingMatrixHom (ZMod 7) e) M) *ᵥ t =
          vecFin (blockMatrixRingHom 2 (groupRingMatrixHom (ZMod 7) e)
            (M + H₁ * makeSum H₁ H₂ M 2 * H₂ - makeSum H₁ H₂ M 2)) ∧
        blockGroupRingInv (ZMod 7) 2 e
          (blockMatrixRingHom 2 (groupRingMatrixHom (ZMod 7) e) (makeSum H₁ H₂ M 2) +
            unvecFin (attackMatrix (blockMatrixRingHom 2 (groupRingMatrixHom (ZMod 7) e) H₁)
              (blockMatrixRingHom 2 (groupRingMatrixHom (ZMod 7) e) H₂)
              (blockMatrixRingHom 2 (groupRingMatrixHom (ZMod 7) e) (makeSum H₁ H₂ M 3)) *ᵥ t)) =
          makeKeyAlice H₁ H₂ M 2 3 := by
  classical
  have hcard : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by decide
  let e : Fin 6 ≃ Equiv.Perm (Fin 3) := (finCongr hcard.symm).trans (Fintype.equivFin _).symm
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have hσ2 : σ * σ = 1 := Equiv.swap_mul_self 0 1
  have hτ2 : τ * τ = 1 := Equiv.swap_mul_self 1 2
  have hστ_ne_one : σ * τ ≠ 1 := by
    intro h
    have h0 := congrArg (fun p : Equiv.Perm (Fin 3) ↦ p 0) h
    have h1 : (σ * τ) 0 = (1 : Fin 3) := by decide
    rw [h1, Equiv.Perm.one_apply] at h0
    exact absurd h0 (by decide)
  have hστ_ne_τσ : σ * τ ≠ τ * σ := by
    intro h
    have h0 := congrArg (fun p : Equiv.Perm (Fin 3) ↦ p 0) h
    have h1 : (σ * τ) 0 = (1 : Fin 3) := by decide
    have h2 : (τ * σ) 0 = (2 : Fin 3) := by decide
    rw [h1, h2] at h0
    exact absurd h0 (by decide)
  let a : MonoidAlgebra (ZMod 7) (Equiv.Perm (Fin 3)) := MonoidAlgebra.single σ 1
  let b : MonoidAlgebra (ZMod 7) (Equiv.Perm (Fin 3)) := MonoidAlgebra.single τ 1
  let H₁ : Matrix (Fin 2) (Fin 2) (MonoidAlgebra (ZMod 7) (Equiv.Perm (Fin 3))) :=
    Matrix.single 0 0 a
  let H₂ : Matrix (Fin 2) (Fin 2) (MonoidAlgebra (ZMod 7) (Equiv.Perm (Fin 3))) :=
    Matrix.single 0 0 b
  let M : Matrix (Fin 2) (Fin 2) (MonoidAlgebra (ZMod 7) (Equiv.Perm (Fin 3))) :=
    Matrix.single 0 0 1
  have ha2 : a * a = 1 := by
    simp only [a, MonoidAlgebra.single_mul_single, hσ2, mul_one, MonoidAlgebra.one_def]
  have hb2 : b * b = 1 := by
    simp only [b, MonoidAlgebra.single_mul_single, hτ2, mul_one, MonoidAlgebra.one_def]
  have hnot_unit_row1 : ∀ (X : Matrix (Fin 2) (Fin 2)
      (MonoidAlgebra (ZMod 7) (Equiv.Perm (Fin 3)))),
      (∀ j, X 1 j = 0) → ¬ IsUnit X := by
    intro X hX ⟨u, hu⟩
    have hmul : X * u.inv = 1 := by rw [← hu]; exact u.val_inv
    have h11 := congrFun (congrFun hmul 1) 1
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h11
    have hzero : (∑ j : Fin 2, X 1 j * u.inv j 1) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [hX j, zero_mul]
    rw [hzero] at h11
    have hcoeff := congrArg (fun z : MonoidAlgebra (ZMod 7) (Equiv.Perm (Fin 3)) ↦ z.coeff 1) h11
    simp only [MonoidAlgebra.coeff_zero, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single,
      Finsupp.zero_apply, Finsupp.single_apply, ↓reduceIte] at hcoeff
    exact absurd hcoeff (by decide)
  have hH₁_nu : ¬ IsUnit H₁ := hnot_unit_row1 H₁ fun j ↦ by simp [H₁]
  have hH₂_nu : ¬ IsUnit H₂ := hnot_unit_row1 H₂ fun j ↦ by simp [H₂]
  have hH_nc : H₁ * H₂ ≠ H₂ * H₁ := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp only [H₁, H₂, Matrix.single_mul_single_same, Matrix.single_apply_same] at h00
    have hc := congrArg (fun z : MonoidAlgebra (ZMod 7) (Equiv.Perm (Fin 3)) ↦ z.coeff (σ * τ)) h00
    simp only [a, b, MonoidAlgebra.single_mul_single, one_mul, MonoidAlgebra.coeff_single,
      Finsupp.single_apply, ↓reduceIte, hστ_ne_τσ.symm] at hc
    exact absurd hc (by decide)
  have hH₁_pow2 : H₁ ^ 2 = M := by
    rw [pow_two]
    simp only [H₁, M, Matrix.single_mul_single_same, ha2]
  have hH₂_pow2 : H₂ ^ 2 = M := by
    rw [pow_two]
    simp only [H₂, M, Matrix.single_mul_single_same, hb2]
  have hH₁_pow3 : H₁ ^ 3 = H₁ := by
    rw [pow_succ, hH₁_pow2]
    simp [H₁, M]
  have hH₂_pow3 : H₂ ^ 3 = H₂ := by
    rw [pow_succ, hH₂_pow2]
    simp [H₂, M]
  have hH₁_pow4 : H₁ ^ 4 = M := by
    rw [pow_succ, hH₁_pow3, ← pow_two, hH₁_pow2]
  have hH₂_pow4 : H₂ ^ 4 = M := by
    rw [pow_succ, hH₂_pow3, ← pow_two, hH₂_pow2]
  have hM_mul : M * M = M := by simp [M]
  have hterm1 : H₁ * M * H₂ = Matrix.single 0 0 (a * b) := by
    simp [H₁, H₂, M]
  have hAB : makeSum H₁ H₂ M 2 ≠ makeSum H₁ H₂ M 3 := by
    intro h
    have hdiff : H₁ ^ 2 * M * H₂ ^ 2 = 0 := by
      have h3 := makeSum_succ H₁ H₂ M 2
      rw [← h] at h3
      exact add_left_cancel (h3.symm.trans (add_zero _).symm)
    rw [hH₁_pow2, hH₂_pow2, hM_mul, hM_mul] at hdiff
    have h00 := congrFun (congrFun hdiff 0) 0
    simp only [M, Matrix.single_apply_same, Matrix.zero_apply] at h00
    have hc := congrArg (fun z : MonoidAlgebra (ZMod 7) (Equiv.Perm (Fin 3)) ↦ z.coeff 1) h00
    simp only [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_zero,
      Finsupp.single_apply, Finsupp.zero_apply, ↓reduceIte] at hc
    exact absurd hc (by decide)
  have hK_ne : makeKeyAlice H₁ H₂ M 2 3 ≠ 0 := by
    intro hK0
    rw [makeKeyAlice_eq_makeSum_add] at hK0
    have h5 : makeSum H₁ H₂ M 5 =
        M + Matrix.single 0 0 (a * b) + M + Matrix.single 0 0 (a * b) + M := by
      rw [makeSum_succ, makeSum_succ, makeSum_succ, makeSum_succ, makeSum_one,
        pow_one, pow_one, hterm1, hH₁_pow2, hH₂_pow2, hH₁_pow3, hH₂_pow3,
        hH₁_pow4, hH₂_pow4, hterm1, hM_mul, hM_mul]
    rw [show (2 : ℕ) + 3 = 5 from rfl, h5] at hK0
    have h00 := congrFun (congrFun hK0 0) 0
    simp only [Matrix.add_apply, Matrix.zero_apply, M, Matrix.single_apply_same] at h00
    have hc := congrArg (fun z : MonoidAlgebra (ZMod 7) (Equiv.Perm (Fin 3)) ↦ z.coeff (σ * τ)) h00
    simp only [MonoidAlgebra.coeff_add, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single,
      MonoidAlgebra.coeff_zero, a, b, MonoidAlgebra.single_mul_single, one_mul,
      Finsupp.add_apply, Finsupp.single_apply, Finsupp.zero_apply, hστ_ne_one.symm,
      ↓reduceIte] at hc
    exact absurd hc (by decide)
  obtain ⟨⟨t, ht⟩, hrec⟩ := group_ring_make_attack_recovery (ZMod 7) 2 e H₁ H₂ M 2 3
  refine ⟨e, H₁, H₂, M, prop_phi_exists (ZMod 7) e,
    thm_inj_ring_hom 2 (groupRingMatrixHom (ZMod 7) e) (prop_phi_exists (ZMod 7) e),
    hH₁_nu, hH₂_nu, hH_nc, hAB, make_key_agreement H₁ H₂ M 2 3, hK_ne,
    ⟨t, ht, hrec t ht⟩⟩

end NonVacuityWitnesses

end Papers.arxiv_2105_07692
