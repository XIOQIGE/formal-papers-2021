module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Van The, Le Anh Vinh, "A point-plane
   incidence theorem in matrix rings", arXiv:2106.03319, https://arxiv.org/abs/2106.03319.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Star.SelfAdjoint
public import Papers.arxiv_2106_03319.Defs

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Spectral Digraph Theory, Expander Mixing, and Sum-Product Non-Normality

Formalization of Section 2 and the regularity/normality portion of Section 3 of
`arXiv:2106.03319` ("A point-plane incidence theorem in matrix rings" by Nguyen Van The and
Le Anh Vinh) under standard Lean axioms:

1. **Common-neighbor normality criterion** (Section 2): a finite digraph `D` has normal real
   adjacency matrix `IsStarNormal (D.adjMatrix ℝ)` if and only if
   `#(commonOutNeighbors D x y) = #(commonInNeighbors D x y)` for all `x, y : V`.
2. **Repaired eigenvalue-based Expander Mixing Lemma** (Section 2,
   ``): if `D` is `d`-regular, `IsStarNormal (D.adjMatrix ℝ)`, and
   every eigenvector `z : V → ℂ` orthogonal to the all-ones vector (`∑ u, z u = 0`) has
   eigenvalue norm `‖lam‖ ≤ μ`, then `D.IsSpectralExpander d μ` and the directed expander mixing
   bound holds.
3. **Counterexamples to the literal Section 2 statement**:
   - `deBruijn_literal_expander_mixing_counterexample` and `not_isStarNormal_deBruijnDigraphTwo`:
     `Digraph.deBruijnDigraphTwo` is strongly connected, `2`-regular, and every eigenvalue
     `‖μ‖ ≠ 2` is `0`, yet it fails expander mixing at `μ = 0` because it is not normal.
   - `directedCycleTwo_literal_lambda_counterexample`: `Digraph.directedCycleTwo` is normal and
     `1`-regular, and every eigenvalue satisfies `‖lam‖ = 1` (so the set `{lam | ‖lam‖ ≠ 1}` is
     empty), yet `B = {0}`, `C = {1}` violates a `μ = 0` mixing bound.
4. **Regularity and non-normality of `sumProductDigraph`** (Section 3,
   ``): `sumProductDigraph d n F` is `|F| ^ (d * n ^ 2)`-regular for
   every finite ring `F`, yet is **not** normal whenever `1 ≤ d`, `2 ≤ n`, and `F` is a
   nontrivial finite ring (including every finite field `𝔽_q`).

## Main declarations

- `Papers.arxiv_2106_03319.isStarNormal_adjMatrix_iff_card_commonOutNeighbors_eq`
- `Papers.arxiv_2106_03319.isStarNormal_adjMatrix_complex_iff_real`
- `Papers.arxiv_2106_03319.norm_eigenvalue_le_of_isRegularOfDegree`
- `Papers.arxiv_2106_03319.isSpectralExpander_of_isStarNormal_of_eigenvalue_le`
- `Papers.arxiv_2106_03319.expander_mixing_of_isStarNormal`
- `Papers.arxiv_2106_03319.intended_domain_nonvacuity_normal_expander`
- `Papers.arxiv_2106_03319.deBruijn_literal_expander_mixing_counterexample`
- `Papers.arxiv_2106_03319.directedCycleTwo_literal_lambda_counterexample`
- `Papers.arxiv_2106_03319.sumProductDigraph_isRegularOfDegree`
- `Papers.arxiv_2106_03319.exists_commonOutNeighbors_ne_commonInNeighbors_sumProductDigraph`
- `Papers.arxiv_2106_03319.sumProductDigraph_not_isStarNormal`

## Source correspondence

- `main.tex` (`arXiv:2106.03319`):
  - Section 2 (`main.tex:81`, ``):
    `norm_eigenvalue_le_of_isRegularOfDegree`,
    `isStarNormal_adjMatrix_iff_card_commonOutNeighbors_eq`,
    `isSpectralExpander_of_isStarNormal_of_eigenvalue_le`, `expander_mixing_of_isStarNormal`,
    `intended_domain_nonvacuity_normal_expander`,
    `deBruijn_literal_expander_mixing_counterexample`,
    `directedCycleTwo_literal_lambda_counterexample`.
  - Section 3 (``):
    `sumProductDigraph_isRegularOfDegree`,
    `exists_commonOutNeighbors_ne_commonInNeighbors_sumProductDigraph`,
    `sumProductDigraph_not_isStarNormal`.

## Formalization Notes

See `README.md#formalization-notes` for details on the literal Section 2 Expander Mixing
Lemma and the Section 3 normality claim for `sumProductDigraph`.
-/

public section

namespace Papers.arxiv_2106_03319

open Finset
open scoped Matrix InnerProductSpace

/-! ### Common-Neighbor Criterion for Digraph Normality -/

section Normality

private lemma card_commonOutNeighbors_eq_ncard {V : Type*} [Fintype V] (D : Digraph V) (x y : V) :
    #(commonOutNeighbors D x y) = (D.outNeighborSet x ∩ D.outNeighborSet y).ncard := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext z
  simp

private lemma card_commonInNeighbors_eq_ncard {V : Type*} [Fintype V] (D : Digraph V) (x y : V) :
    #(commonInNeighbors D x y) = (D.inNeighborSet x ∩ D.inNeighborSet y).ncard := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext z
  simp

/-- A finite digraph `D` has normal real adjacency matrix if and only if every pair of vertices
`x, y` has the same number of common out-neighbors and common in-neighbors. -/
theorem isStarNormal_adjMatrix_iff_card_commonOutNeighbors_eq
    {V : Type*} [Fintype V] (D : Digraph V) :
    IsStarNormal (D.adjMatrix ℝ) ↔
      ∀ x y : V, #(commonOutNeighbors D x y) = #(commonInNeighbors D x y) := by
  rw [isStarNormal_iff, commute_iff_eq, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  constructor
  · intro hcomm x y
    have hpt := congrFun (congrFun hcomm x) y
    rw [D.transpose_mul_adjMatrix_apply ℝ x y, D.adjMatrix_mul_transpose_apply ℝ x y] at hpt
    have hncard := Nat.cast_inj.mp hpt
    rw [card_commonOutNeighbors_eq_ncard, card_commonInNeighbors_eq_ncard]
    exact hncard.symm
  · intro hcard
    ext x y
    rw [D.transpose_mul_adjMatrix_apply ℝ x y, D.adjMatrix_mul_transpose_apply ℝ x y,
      ← card_commonInNeighbors_eq_ncard, ← card_commonOutNeighbors_eq_ncard, hcard x y]

/-- Complex normality of `D.adjMatrix ℂ` is equivalent to real normality of `D.adjMatrix ℝ`. -/
theorem isStarNormal_adjMatrix_complex_iff_real {V : Type*} [Fintype V] (D : Digraph V) :
    IsStarNormal (D.adjMatrix ℂ) ↔ IsStarNormal (D.adjMatrix ℝ) := by
  rw [isStarNormal_iff, commute_iff_eq, Matrix.star_eq_conjTranspose, D.adjMatrix_conjTranspose,
    ← D.adjMatrix_transpose ℂ]
  rw [isStarNormal_iff, commute_iff_eq, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  constructor
  · intro hcomm
    ext x y
    have hpt := congrFun (congrFun hcomm x) y
    rw [D.transpose_mul_adjMatrix_apply ℂ x y, D.adjMatrix_mul_transpose_apply ℂ x y] at hpt
    rw [D.transpose_mul_adjMatrix_apply ℝ x y, D.adjMatrix_mul_transpose_apply ℝ x y]
    exact congrArg (Nat.cast : ℕ → ℝ) (Nat.cast_inj.mp hpt)
  · intro hcomm
    ext x y
    have hpt := congrFun (congrFun hcomm x) y
    rw [D.transpose_mul_adjMatrix_apply ℝ x y, D.adjMatrix_mul_transpose_apply ℝ x y] at hpt
    rw [D.transpose_mul_adjMatrix_apply ℂ x y, D.adjMatrix_mul_transpose_apply ℂ x y]
    exact congrArg (Nat.cast : ℕ → ℂ) (Nat.cast_inj.mp hpt)

end Normality

/-! ### Repaired Eigenvalue-Based Expander Mixing Lemma for Normal Regular Digraphs -/

section NormalExpanderMixing

private lemma mulVec_zero_sum_of_regular {V : Type*} [Fintype V] {D : Digraph V} {d : ℕ}
    (hreg : D.IsRegularOfDegree d) {R : Type*} [CommSemiring R]
    {g : V → R} (hg : ∑ v : V, g v = 0) :
    ∑ u : V, (D.adjMatrix R *ᵥ g) u = 0 := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, hreg.sum_adjMatrix_col R, ← Finset.mul_sum, hg, mul_zero]

private lemma transpose_mulVec_zero_sum_of_regular {V : Type*} [Fintype V] {D : Digraph V}
    {d : ℕ} (hreg : D.IsRegularOfDegree d) {R : Type*} [CommSemiring R]
    {g : V → R} (hg : ∑ v : V, g v = 0) :
    ∑ u : V, ((D.adjMatrix R)ᵀ *ᵥ g) u = 0 := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, hreg.sum_adjMatrix_row R, ← Finset.mul_sum, hg, mul_zero]

private lemma star_dotProduct_self_ne_zero {V : Type*} [Fintype V] {z : V → ℂ} (hz : z ≠ 0) :
    star z ⬝ᵥ z ≠ 0 := by
  obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hz
  have hnorm_pos : 0 < ∑ v : V, ‖z v‖ ^ 2 := by
    refine Finset.sum_pos' (fun v _ ↦ sq_nonneg _) ⟨v₀, Finset.mem_univ _, ?_⟩
    exact sq_pos_of_pos (norm_pos_iff.mpr hv₀)
  have hcast : star z ⬝ᵥ z = ((∑ v : V, ‖z v‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [RCLike.star_def, Complex.conj_mul']
  rw [hcast]
  exact Complex.ofReal_ne_zero.mpr hnorm_pos.ne'

private lemma ofReal_conjTranspose_mul_self_mulVec {V : Type*} [Fintype V] (D : Digraph V)
    (e : V → ℝ) (u : V) :
    (((D.adjMatrix ℂ)ᴴ * D.adjMatrix ℂ) *ᵥ fun v ↦ (e v : ℂ)) u =
      ((((D.adjMatrix ℝ)ᵀ * D.adjMatrix ℝ) *ᵥ e) u : ℂ) := by
  have hconj : ∀ a b : V, (D.adjMatrix ℂ)ᴴ a b = (((D.adjMatrix ℝ)ᵀ a b : ℝ) : ℂ) := by
    intro a b
    rw [Matrix.conjTranspose_apply, Matrix.transpose_apply, ← D.ofReal_adjMatrix_apply b a]
    exact Complex.conj_ofReal _
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, hconj, ← D.ofReal_adjMatrix_apply,
    Complex.ofReal_sum, Complex.ofReal_mul]

/-- **Repaired eigenvalue-based Expander Mixing criterion**: if `D` is `d`-regular, has normal
adjacency matrix `IsStarNormal (D.adjMatrix ℝ)`, `0 ≤ μ`, and every eigenvalue `lam : ℂ` on an
eigenvector `z : V → ℂ` with `∑ u, z u = 0` satisfies `‖lam‖ ≤ μ`, then `D` is a
`(d, μ)`-spectral expander. -/
theorem isSpectralExpander_of_isStarNormal_of_eigenvalue_le
    {V : Type*} [Fintype V] {D : Digraph V} {d : ℕ} {μ : ℝ}
    (hreg : D.IsRegularOfDegree d) (hnorm : IsStarNormal (D.adjMatrix ℝ)) (hμ : 0 ≤ μ)
    (heig : ∀ (lam : ℂ) (z : V → ℂ),
      z ≠ 0 → (∑ u : V, z u = 0) → D.adjMatrix ℂ *ᵥ z = lam • z → ‖lam‖ ≤ μ) :
    D.IsSpectralExpander d μ := by
  classical
  rw [Digraph.isSpectralExpander_iff_mulVec]
  refine ⟨hμ, hreg, fun g hg ↦ ?_⟩
  let A : Matrix V V ℝ := D.adjMatrix ℝ
  let H : Matrix V V ℝ := Aᵀ * A
  have hH_herm : H.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_transpose]
  have hH_symm : H.toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hH_herm
  let S : Submodule ℝ (EuclideanSpace ℝ V) :=
    { carrier := {x | ∑ v : V, x v = 0}
      zero_mem' := by simp
      add_mem' := fun {x y} hx hy ↦ by
        change ∑ v : V, (x + y) v = 0
        simp only [PiLp.add_apply, Finset.sum_add_distrib]
        rw [show ∑ v : V, x v = 0 from hx, show ∑ v : V, y v = 0 from hy, add_zero]
      smul_mem' := fun c {x} hx ↦ by
        change ∑ v : V, (c • x) v = 0
        simp only [PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum]
        rw [show ∑ v : V, x v = 0 from hx, mul_zero] }
  have hS_inv : ∀ x ∈ S, H.toEuclideanLin x ∈ S := by
    intro x hx
    change ∑ u : V, (H.toEuclideanLin x) u = 0
    have hmul : H.toEuclideanLin x = WithLp.toLp 2 (H *ᵥ WithLp.ofLp x) :=
      Matrix.toLpLin_apply 2 2 H x
    rw [hmul]
    change ∑ u : V, (H *ᵥ WithLp.ofLp x) u = 0
    rw [show H *ᵥ WithLp.ofLp x = Aᵀ *ᵥ (A *ᵥ WithLp.ofLp x) from
      (Matrix.mulVec_mulVec (WithLp.ofLp x) Aᵀ A).symm]
    exact transpose_mulVec_zero_sum_of_regular hreg (mulVec_zero_sum_of_regular hreg hx)
  let T_S : S →ₗ[ℝ] S := H.toEuclideanLin.restrict hS_inv
  have hTS_symm : T_S.IsSymmetric := hH_symm.restrict_invariant hS_inv
  let m : ℕ := Module.finrank ℝ S
  let b : OrthonormalBasis (Fin m) ℝ S := hTS_symm.eigenvectorBasis rfl
  let B : Matrix V V ℂ := D.adjMatrix ℂ
  have hB_norm : Bᴴ * B = B * Bᴴ := by
    have hcomm := (isStarNormal_adjMatrix_complex_iff_real D).mpr hnorm
    rw [isStarNormal_iff, commute_iff_eq, Matrix.star_eq_conjTranspose] at hcomm
    exact hcomm
  have heig_le : ∀ i : Fin m, hTS_symm.eigenvalues rfl i ≤ μ ^ 2 := by
    intro i
    let r : ℝ := hTS_symm.eigenvalues rfl i
    let e : S := b i
    have he_eig : T_S e = r • e := hTS_symm.apply_eigenvectorBasis rfl i
    have he_ne : e ≠ 0 := b.toBasis.ne_zero i
    have hHe : H *ᵥ WithLp.ofLp e.1 = r • WithLp.ofLp e.1 := by
      have h1 := congrArg Subtype.val he_eig
      rw [LinearMap.coe_restrict_apply, Matrix.toLpLin_apply 2 2] at h1
      have h2 := congrArg WithLp.ofLp h1
      exact h2
    let E : Submodule ℂ (V → ℂ) :=
      { carrier := {z | (∑ v : V, z v = 0) ∧ (Bᴴ * B) *ᵥ z = (r : ℂ) • z}
        zero_mem' := by simp
        add_mem' := fun {x y} hx hy ↦ ⟨by
          change ∑ v : V, (x v + y v) = 0
          rw [Finset.sum_add_distrib, show ∑ v : V, x v = 0 from hx.1,
            show ∑ v : V, y v = 0 from hy.1, add_zero], by
          rw [Matrix.mulVec_add, hx.2, hy.2, smul_add]⟩
        smul_mem' := fun c {x} hx ↦ ⟨by
          simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hx.1, mul_zero], by
          rw [Matrix.mulVec_smul, hx.2, smul_comm]⟩ }
    let v₀ : V → ℂ := fun v ↦ (e.1 v : ℂ)
    have hv₀_mem : v₀ ∈ E := by
      refine ⟨?_, ?_⟩
      · change ∑ v : V, (e.1 v : ℂ) = 0
        rw [← Complex.ofReal_sum]
        have he_sum : ∑ v : V, e.1 v = 0 := e.2
        rw [he_sum, Complex.ofReal_zero]
      · ext u
        change ((Bᴴ * B) *ᵥ fun v ↦ (e.1 v : ℂ)) u = ((r : ℂ) • v₀) u
        rw [ofReal_conjTranspose_mul_self_mulVec D (WithLp.ofLp e.1) u, hHe]
        simp [v₀]
    have hv₀_ne : v₀ ≠ 0 := by
      intro h0
      apply he_ne
      apply Subtype.ext
      apply WithLp.ofLp_injective 2
      ext v
      have hpt := congrFun h0 v
      exact Complex.ofReal_eq_zero.mp hpt
    have hE_nontriv : Nontrivial E :=
      nontrivial_iff.mpr ⟨⟨v₀, hv₀_mem⟩, 0, ne_of_apply_ne Subtype.val hv₀_ne⟩
    have hE_inv : ∀ z ∈ E, Matrix.mulVecLin B z ∈ E := by
      intro z hz
      refine ⟨mulVec_zero_sum_of_regular hreg hz.1, ?_⟩
      change (Bᴴ * B) *ᵥ (B *ᵥ z) = (r : ℂ) • (B *ᵥ z)
      calc
        (Bᴴ * B) *ᵥ (B *ᵥ z) = ((Bᴴ * B) * B) *ᵥ z := by rw [Matrix.mulVec_mulVec]
        _ = ((B * Bᴴ) * B) *ᵥ z := by rw [hB_norm]
        _ = (B * (Bᴴ * B)) *ᵥ z := by rw [Matrix.mul_assoc]
        _ = B *ᵥ ((Bᴴ * B) *ᵥ z) := by rw [Matrix.mulVec_mulVec]
        _ = B *ᵥ ((r : ℂ) • z) := by rw [hz.2]
        _ = (r : ℂ) • (B *ᵥ z) := Matrix.mulVec_smul B (r : ℂ) z
    let T_E : E →ₗ[ℂ] E := (Matrix.mulVecLin B).restrict hE_inv
    obtain ⟨lam, hlam⟩ := Module.End.exists_eigenvalue T_E
    obtain ⟨⟨z, hz_mem⟩, hzeig, hz_ne⟩ := hlam.exists_hasEigenvector
    have hz_val_ne : z ≠ 0 := Subtype.coe_ne_coe.mpr hz_ne
    have hzeig_eq : T_E ⟨z, hz_mem⟩ = lam • ⟨z, hz_mem⟩ :=
      Module.End.mem_eigenspace_iff.mp hzeig
    have hz_mulVec : B *ᵥ z = lam • z := by
      have h1 := congrArg Subtype.val hzeig_eq
      simpa [T_E, LinearMap.coe_restrict_apply, Matrix.mulVecLin_apply] using h1
    have hlam_le : ‖lam‖ ≤ μ := heig lam z hz_val_ne hz_mem.1 hz_mulVec
    have hquad_lhs : star z ⬝ᵥ ((Bᴴ * B) *ᵥ z) = (r : ℂ) * (star z ⬝ᵥ z) := by
      rw [hz_mem.2, dotProduct_smul, smul_eq_mul]
    have hquad_rhs : star z ⬝ᵥ ((Bᴴ * B) *ᵥ z) = ((‖lam‖ ^ 2 : ℝ) : ℂ) * (star z ⬝ᵥ z) := by
      calc
        star z ⬝ᵥ ((Bᴴ * B) *ᵥ z)
            = star z ⬝ᵥ (Bᴴ *ᵥ (B *ᵥ z)) := by rw [Matrix.mulVec_mulVec]
        _ = (star z ᵥ* Bᴴ) ⬝ᵥ (B *ᵥ z) := Matrix.dotProduct_mulVec (star z) Bᴴ (B *ᵥ z)
        _ = star (B *ᵥ z) ⬝ᵥ (B *ᵥ z) := by rw [Matrix.star_mulVec]
        _ = star (lam • z) ⬝ᵥ (lam • z) := by rw [hz_mulVec]
        _ = (star lam * lam) * (star z ⬝ᵥ z) := by
          rw [star_smul, smul_dotProduct, dotProduct_smul, smul_smul]
          simp [smul_eq_mul, mul_comm]
        _ = ((‖lam‖ ^ 2 : ℝ) : ℂ) * (star z ⬝ᵥ z) := by
          congr 1
          rw [RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]
    have hr_eq : (r : ℂ) = ((‖lam‖ ^ 2 : ℝ) : ℂ) :=
      mul_right_cancel₀ (star_dotProduct_self_ne_zero hz_val_ne) (hquad_lhs.symm.trans hquad_rhs)
    have hr_real : r = ‖lam‖ ^ 2 := Complex.ofReal_inj.mp hr_eq
    change r ≤ μ ^ 2
    rw [hr_real]
    exact pow_le_pow_left₀ (norm_nonneg lam) hlam_le 2
  let x : S := ⟨WithLp.toLp 2 g, hg⟩
  have hinner_lhs : (A *ᵥ g) ⬝ᵥ (A *ᵥ g) = ⟪x, T_S x⟫_ℝ := by
    have h1 : (A *ᵥ g) ⬝ᵥ (A *ᵥ g) = (H *ᵥ g) ⬝ᵥ g := by
      calc
        (A *ᵥ g) ⬝ᵥ (A *ᵥ g)
            = (g ᵥ* Aᵀ) ⬝ᵥ (A *ᵥ g) := by rw [Matrix.vecMul_transpose]
        _ = g ⬝ᵥ (Aᵀ *ᵥ (A *ᵥ g)) := (Matrix.dotProduct_mulVec g Aᵀ (A *ᵥ g)).symm
        _ = g ⬝ᵥ (H *ᵥ g) := by rw [Matrix.mulVec_mulVec]
        _ = (H *ᵥ g) ⬝ᵥ g := dotProduct_comm _ _
    rw [h1, Submodule.coe_inner, LinearMap.coe_restrict_apply, Matrix.toLpLin_apply 2 2,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp [x]
  have hinner_rhs : g ⬝ᵥ g = ⟪x, x⟫_ℝ := by
    rw [Submodule.coe_inner, EuclideanSpace.inner_eq_star_dotProduct]
    simp [x]
  have hspectral : ⟪x, T_S x⟫_ℝ = ∑ i : Fin m, hTS_symm.eigenvalues rfl i * (b.repr x i) ^ 2 := by
    rw [← b.repr.inner_map_map x (T_S x), EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change b.repr (T_S x) i * star (b.repr x i) = hTS_symm.eigenvalues rfl i * (b.repr x i) ^ 2
    dsimp only [b]
    rw [star_trivial, hTS_symm.eigenvectorBasis_apply_self_apply rfl x i]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    ring
  have hnorm_sq : ⟪x, x⟫_ℝ = ∑ i : Fin m, (b.repr x i) ^ 2 := by
    rw [← b.repr.inner_map_map x x, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [sq]
  rw [hinner_lhs, hinner_rhs, hspectral, hnorm_sq, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (heig_le i) (sq_nonneg _)

/-- **Repaired directed Expander Mixing Lemma** for normal regular digraphs: under the hypotheses
of `isSpectralExpander_of_isStarNormal_of_eigenvalue_le`, every pair of vertex subsets `B, C`
satisfies `|#(D.interedges B C) - (d / |V|) * #B * #C| ≤ μ * √(#B * #C)`. -/
theorem expander_mixing_of_isStarNormal
    {V : Type*} [Fintype V] {D : Digraph V} {d : ℕ} {μ : ℝ}
    (hreg : D.IsRegularOfDegree d) (hnorm : IsStarNormal (D.adjMatrix ℝ)) (hμ : 0 ≤ μ)
    (heig : ∀ (lam : ℂ) (z : V → ℂ),
      z ≠ 0 → (∑ u : V, z u = 0) → D.adjMatrix ℂ *ᵥ z = lam • z → ‖lam‖ ≤ μ)
    (B C : Finset V) :
    |(#(D.interedges B C) : ℝ) -
        (d : ℝ) / (Fintype.card V : ℝ) * ((#B : ℝ) * (#C : ℝ))| ≤
      μ * Real.sqrt ((#B : ℝ) * (#C : ℝ)) :=
  (isSpectralExpander_of_isStarNormal_of_eigenvalue_le
    hreg hnorm hμ heig).abs_card_interedges_sub_div_le_mul_sqrt_card B C

/-- For any `d`-regular finite digraph `D`, every complex eigenvalue `lam` of `D.adjMatrix ℂ`
satisfies `‖lam‖ ≤ d`. -/
theorem norm_eigenvalue_le_of_isRegularOfDegree
    {V : Type*} [Fintype V] {D : Digraph V} {d : ℕ} (hreg : D.IsRegularOfDegree d)
    {lam : ℂ} {z : V → ℂ} (hz : z ≠ 0) (heig : D.adjMatrix ℂ *ᵥ z = lam • z) :
    ‖lam‖ ≤ (d : ℝ) := by
  obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hz
  obtain ⟨u₀, _, hu₀_max⟩ :=
    Finset.exists_max_image Finset.univ (fun v : V ↦ ‖z v‖) ⟨v₀, Finset.mem_univ v₀⟩
  have hz_pos : 0 < ‖z u₀‖ :=
    lt_of_lt_of_le (norm_pos_iff.mpr hv₀) (hu₀_max v₀ (Finset.mem_univ v₀))
  have hadj_nonneg : ∀ v : V, 0 ≤ D.adjMatrix ℝ u₀ v := fun v ↦ by
    classical
    simp only [Digraph.adjMatrix_apply]
    split_ifs <;> norm_num
  have hmul : ‖lam‖ * ‖z u₀‖ ≤ (d : ℝ) * ‖z u₀‖ := by
    calc
      ‖lam‖ * ‖z u₀‖ = ‖(lam • z) u₀‖ := by
        rw [Pi.smul_apply, smul_eq_mul, norm_mul]
      _ = ‖(D.adjMatrix ℂ *ᵥ z) u₀‖ := by rw [heig]
      _ = ‖∑ v : V, D.adjMatrix ℂ u₀ v * z v‖ := by
        simp only [Matrix.mulVec, dotProduct]
      _ ≤ ∑ v : V, ‖D.adjMatrix ℂ u₀ v * z v‖ := norm_sum_le Finset.univ _
      _ = ∑ v : V, D.adjMatrix ℝ u₀ v * ‖z v‖ := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [norm_mul, ← D.ofReal_adjMatrix_apply u₀ v, Complex.norm_real,
          Real.norm_of_nonneg (hadj_nonneg v)]
      _ ≤ ∑ v : V, D.adjMatrix ℝ u₀ v * ‖z u₀‖ := by
        refine Finset.sum_le_sum fun v _ ↦
          mul_le_mul_of_nonneg_left (hu₀_max v (Finset.mem_univ v)) (hadj_nonneg v)
      _ = (∑ v : V, D.adjMatrix ℝ u₀ v) * ‖z u₀‖ := (Finset.sum_mul Finset.univ _ _).symm
      _ = (d : ℝ) * ‖z u₀‖ := by rw [hreg.sum_adjMatrix_row ℝ u₀]
  exact le_of_mul_le_mul_right hmul hz_pos

/-- Unconditional non-degenerate joint-hypothesis witness for
`isSpectralExpander_of_isStarNormal_of_eigenvalue_le` and `expander_mixing_of_isStarNormal`: the
loopless complete digraph `D` on `Fin 3` (`D.Adj u v ↔ u ≠ v`) is `2`-regular and normal, every
eigenvalue on a zero-sum complex eigenvector satisfies `‖lam‖ ≤ 1`, `D` is a `(2, 1)`-spectral
expander, and `B = {0, 1}`, `C = {1, 2}` satisfy the directed expander mixing inequality. -/
theorem intended_domain_nonvacuity_normal_expander :
    let D : Digraph (Fin 3) := ⟨fun u v ↦ u ≠ v⟩
    let B : Finset (Fin 3) := {0, 1}
    let C : Finset (Fin 3) := {1, 2}
    D.IsRegularOfDegree 2 ∧
    IsStarNormal (D.adjMatrix ℝ) ∧
    (∀ (lam : ℂ) (z : Fin 3 → ℂ),
      z ≠ 0 → (∑ u : Fin 3, z u = 0) → D.adjMatrix ℂ *ᵥ z = lam • z → ‖lam‖ ≤ 1) ∧
    D.IsSpectralExpander 2 1 ∧
    |(#(D.interedges B C) : ℝ) -
      (2 : ℝ) / (Fintype.card (Fin 3) : ℝ) * ((#B : ℝ) * (#C : ℝ))| ≤
      1 * Real.sqrt ((#B : ℝ) * (#C : ℝ)) := by
  intro D B C
  have hreg : D.IsRegularOfDegree 2 := by
    intro v
    rw [Digraph.outDegree_eq_card_filter, Digraph.inDegree_eq_card_filter]
    fin_cases v <;> constructor <;> decide
  have hnorm : IsStarNormal (D.adjMatrix ℝ) := by
    rw [isStarNormal_adjMatrix_iff_card_commonOutNeighbors_eq]
    intro x y
    rw [commonOutNeighbors_def, commonInNeighbors_def]
    fin_cases x <;> fin_cases y <;> decide
  have heig : ∀ (lam : ℂ) (z : Fin 3 → ℂ),
      z ≠ 0 → (∑ u : Fin 3, z u = 0) → D.adjMatrix ℂ *ᵥ z = lam • z → ‖lam‖ ≤ 1 := by
    intro lam z hz hsum hmulVec
    obtain ⟨u₀, hu₀⟩ := Function.ne_iff.mp hz
    have hadj_mul : (D.adjMatrix ℂ *ᵥ z) u₀ = -z u₀ := by
      have hu : (D.adjMatrix ℂ *ᵥ z) u₀ + z u₀ = ∑ v : Fin 3, z v := by
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Digraph.adjMatrix_apply]
        fin_cases u₀ <;> simp [D] <;> ring
      rw [hsum] at hu
      exact eq_neg_of_add_eq_zero_left hu
    have hlam_mul : (lam + 1) * z u₀ = 0 := by
      have hpt := congrFun hmulVec u₀
      rw [Pi.smul_apply, smul_eq_mul, hadj_mul] at hpt
      linear_combination -hpt
    have hlam_eq : lam = -1 :=
      eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hlam_mul).resolve_right hu₀)
    rw [hlam_eq, norm_neg, norm_one]
  have hexp : D.IsSpectralExpander 2 1 :=
    isSpectralExpander_of_isStarNormal_of_eigenvalue_le hreg hnorm zero_le_one heig
  exact ⟨hreg, hnorm, heig, hexp,
    expander_mixing_of_isStarNormal hreg hnorm zero_le_one heig B C⟩

end NormalExpanderMixing

/-! ### Counterexamples to the Literal Section 2 Formulation -/

section Counterexamples

/-- The $4$-vertex binary de Bruijn digraph is not normal. -/
theorem not_isStarNormal_deBruijnDigraphTwo :
    ¬ IsStarNormal (Digraph.deBruijnDigraphTwo.adjMatrix ℝ) := by
  rw [isStarNormal_iff, commute_iff_eq, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  intro hcomm
  exact Digraph.adjMatrix_mul_transpose_ne_transpose_mul_deBruijnDigraphTwo hcomm.symm

/-- Non-normal counterexample to a purely eigenvalue-based directed expander mixing bound:
`Digraph.deBruijnDigraphTwo` is strongly connected, `2`-regular, and has simple eigenvalue `2`
(constant eigenvectors) with all other complex eigenvalues `0`, yet it fails
`IsSpectralExpander 2 0` and violates the `μ = 0` expander mixing bound. -/
theorem deBruijn_literal_expander_mixing_counterexample :
    ∃ D : Digraph (Fin 2 × Fin 2),
      D.IsRegularOfDegree 2 ∧
      (∀ u v : Fin 2 × Fin 2, ∃ w : Fin 2 × Fin 2, D.Adj u w ∧ D.Adj w v) ∧
      (∀ (μ : ℂ) (v : (Fin 2 × Fin 2) → ℂ),
        v ≠ 0 → D.adjMatrix ℂ *ᵥ v = μ • v → ‖μ‖ ≠ 2 → ‖μ‖ ≤ 0) ∧
      (∀ v : (Fin 2 × Fin 2) → ℂ,
        D.adjMatrix ℂ *ᵥ v = (2 : ℂ) • v ↔ ∃ c : ℂ, v = Function.const (Fin 2 × Fin 2) c) ∧
      ¬ D.IsSpectralExpander 2 0 ∧
      ∃ B C : Finset (Fin 2 × Fin 2),
        ¬ (|(#(D.interedges B C) : ℝ) -
            (2 : ℝ) / (Fintype.card (Fin 2 × Fin 2) : ℝ) * ((#B : ℝ) * (#C : ℝ))| ≤
          (0 : ℝ) * Real.sqrt ((#B : ℝ) * (#C : ℝ))) :=
  Digraph.exists_regular_digraph_eigenvalue_zero_not_expanderMixing

/-- The directed $2$-cycle `Digraph.directedCycleTwo` has normal real adjacency matrix. -/
theorem isStarNormal_directedCycleTwo :
    IsStarNormal (Digraph.directedCycleTwo.adjMatrix ℝ) := by
  rw [isStarNormal_adjMatrix_iff_card_commonOutNeighbors_eq]
  intro x y
  classical
  rw [commonOutNeighbors_def, commonInNeighbors_def]
  simp only [Digraph.directedCycleTwo_adj]
  fin_cases x <;> fin_cases y <;> decide

/-- Every complex eigenvalue `lam` of `Digraph.directedCycleTwo.adjMatrix ℂ` satisfies
`‖lam‖ = 1` (in fact `lam = 1` or `lam = -1`). -/
theorem norm_eq_one_of_mulVec_directedCycleTwo {lam : ℂ} {z : Fin 2 → ℂ}
    (hz : z ≠ 0) (heig : Digraph.directedCycleTwo.adjMatrix ℂ *ᵥ z = lam • z) :
    ‖lam‖ = 1 := by
  have h0 : z 1 = lam * z 0 := by
    have hp := congrFun heig 0
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Digraph.adjMatrix_apply,
      Digraph.directedCycleTwo_adj] using hp
  have h1 : z 0 = lam * z 1 := by
    have hp := congrFun heig 1
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Digraph.adjMatrix_apply,
      Digraph.directedCycleTwo_adj] using hp
  have hsq : lam ^ 2 = 1 := by
    rcases Function.ne_iff.mp hz with ⟨i, hi⟩
    fin_cases i
    · have hz0 : (lam ^ 2 - 1) * z 0 = 0 := by linear_combination -h1 - lam * h0
      exact sub_eq_zero.mp ((mul_eq_zero.mp hz0).resolve_right hi)
    · have hz1 : (lam ^ 2 - 1) * z 1 = 0 := by linear_combination -h0 - lam * h1
      exact sub_eq_zero.mp ((mul_eq_zero.mp hz1).resolve_right hi)
  have hnorm_sq : ‖lam‖ ^ 2 = 1 := by
    rw [← norm_pow, hsq, norm_one]
  nlinarith [norm_nonneg lam]

/-- Counterexample to defining the spectral parameter via `max_{|\lambda_i| \ne d} |\lambda_i|`:
`Digraph.directedCycleTwo` is `1`-regular and normal, and every complex eigenvalue satisfies
`‖lam‖ = 1` (so the set of eigenvalues with `‖lam‖ ≠ 1` is empty), yet `B = {0}` and `C = {1}`
violate the `μ = 0` expander mixing inequality. -/
theorem directedCycleTwo_literal_lambda_counterexample :
    let D := Digraph.directedCycleTwo
    let B : Finset (Fin 2) := {0}
    let C : Finset (Fin 2) := {1}
    D.IsRegularOfDegree 1 ∧
    IsStarNormal (D.adjMatrix ℝ) ∧
    (∀ (lam : ℂ) (z : Fin 2 → ℂ),
      z ≠ 0 → D.adjMatrix ℂ *ᵥ z = lam • z → ‖lam‖ = 1) ∧
    0 < |(#(D.interedges B C) : ℝ) -
      (1 : ℝ) / (Fintype.card (Fin 2) : ℝ) * ((#B : ℝ) * (#C : ℝ))| := by
  refine ⟨Digraph.isRegularOfDegree_directedCycleTwo, isStarNormal_directedCycleTwo,
    fun lam z hz heig ↦ norm_eq_one_of_mulVec_directedCycleTwo hz heig, ?_⟩
  let B : Finset (Fin 2) := {0}
  let C : Finset (Fin 2) := {1}
  have hinter : #(Digraph.directedCycleTwo.interedges B C) = 1 := by
    classical
    rw [Digraph.interedges_def, Rel.interedges, Finset.card_eq_one]
    refine ⟨(0, 1), ?_⟩
    ext ⟨u, v⟩
    fin_cases u <;> fin_cases v <;> simp [B, C, Digraph.directedCycleTwo_adj]
  have hB : #B = 1 := Finset.card_singleton 0
  have hC : #C = 1 := Finset.card_singleton 1
  have hcard : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
  rw [hinter, hB, hC, hcard]
  norm_num

end Counterexamples

/-! ### Regularity and Non-Normality of the Sum-Product Digraph -/

section SumProductDigraphProperties

/-- For every `d, n : ℕ` and every finite ring `F`, `sumProductDigraph d n F` is regular of
in-degree and out-degree `|F| ^ (d * n ^ 2)`. -/
theorem sumProductDigraph_isRegularOfDegree (d n : ℕ) (F : Type*) [Ring F] [Fintype F] :
    (sumProductDigraph d n F).IsRegularOfDegree (Fintype.card F ^ (d * n ^ 2)) := by
  classical
  have hcard_tuple :
      Fintype.card (Fin d → Matrix (Fin n) (Fin n) F) = Fintype.card F ^ (d * n ^ 2) := by
    rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, card_fin_matrix,
      ← pow_mul, sq]
    congr 1
    ring
  intro ⟨A, E⟩
  refine ⟨?_, ?_⟩
  · rw [Digraph.outDegree_eq_card_filter, ← hcard_tuple, ← Finset.card_univ]
    symm
    refine Finset.card_bij
      (fun B _ ↦ (B, (∑ i : Fin d, A i * B i) - E))
      (fun B _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [sumProductDigraph_adj]
        exact (add_sub_cancel E (∑ i : Fin d, A i * B i)).symm⟩)
      (fun B₁ _ B₂ _ h ↦ (Prod.ext_iff.mp h).1)
      (fun ⟨B, F'⟩ hmem ↦ ?_)
    rw [Finset.mem_filter, sumProductDigraph_adj] at hmem
    refine ⟨B, Finset.mem_univ _, Prod.ext rfl ?_⟩
    rw [hmem.2, add_sub_cancel_left]
  · rw [Digraph.inDegree_eq_card_filter, ← hcard_tuple, ← Finset.card_univ]
    symm
    refine Finset.card_bij
      (fun B _ ↦ (B, (∑ i : Fin d, B i * A i) - E))
      (fun B _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [sumProductDigraph_adj]
        exact (sub_add_cancel (∑ i : Fin d, B i * A i) E).symm⟩)
      (fun B₁ _ B₂ _ h ↦ (Prod.ext_iff.mp h).1)
      (fun ⟨B, F'⟩ hmem ↦ ?_)
    rw [Finset.mem_filter, sumProductDigraph_adj] at hmem
    refine ⟨B, Finset.mem_univ _, Prod.ext rfl ?_⟩
    rw [hmem.2, add_sub_cancel_right]

/-- Whenever `1 ≤ d`, `2 ≤ n`, and `F` is any nontrivial finite ring (including every finite field
`𝔽_q`), there exist vertices `u, v` of `sumProductDigraph d n F` with strictly unequal numbers of
common out-neighbors and common in-neighbors (`#(commonInNeighbors) = 0 < #(commonOutNeighbors)`).
-/
theorem exists_commonOutNeighbors_ne_commonInNeighbors_sumProductDigraph
    {d n : ℕ} (hd : 1 ≤ d) (hn : 2 ≤ n) (F : Type*) [Ring F] [Nontrivial F] [Fintype F] :
    ∃ u v : SumProductVertex d n F,
      #(commonOutNeighbors (sumProductDigraph d n F) u v) ≠
        #(commonInNeighbors (sumProductDigraph d n F) u v) := by
  classical
  let i₀ : Fin d := ⟨0, hd⟩
  let j₀ : Fin n := ⟨0, by omega⟩
  let j₁ : Fin n := ⟨1, hn⟩
  have hjne : j₀ ≠ j₁ := fun h ↦ by
    have := congrArg Fin.val h
    simp [j₀, j₁] at this
  let u : SumProductVertex d n F :=
    (fun i ↦ if i = i₀ then Matrix.single j₀ j₀ 1 else 0, Matrix.single j₀ j₁ 1)
  let v : SumProductVertex d n F := (0, 0)
  let w : SumProductVertex d n F :=
    (fun i ↦ if i = i₀ then Matrix.single j₀ j₁ 1 else 0, 0)
  have hw_out : w ∈ commonOutNeighbors (sumProductDigraph d n F) u v := by
    rw [mem_commonOutNeighbors, sumProductDigraph_adj, sumProductDigraph_adj]
    refine ⟨?_, ?_⟩
    · rw [Finset.sum_eq_single i₀]
      · simp [u, w]
      · intro i _ hi
        simp [u, w, hi]
      · intro hi
        exact absurd (Finset.mem_univ i₀) hi
    · simp [v, w]
  have hout_pos : 0 < #(commonOutNeighbors (sumProductDigraph d n F) u v) :=
    Finset.card_pos.mpr ⟨w, hw_out⟩
  have hin_empty : commonInNeighbors (sumProductDigraph d n F) u v = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    rintro ⟨C, G⟩ hmem
    rw [mem_commonInNeighbors, sumProductDigraph_adj, sumProductDigraph_adj] at hmem
    have hG : G = 0 := by
      simpa [v] using hmem.2.symm
    have hCu : C i₀ * Matrix.single j₀ j₀ (1 : F) = Matrix.single j₀ j₁ (1 : F) := by
      have hsum : (∑ i : Fin d, C i * u.1 i) = C i₀ * Matrix.single j₀ j₀ (1 : F) := by
        rw [Finset.sum_eq_single i₀]
        · simp [u]
        · intro i _ hi
          simp [u, hi]
        · intro hi
          exact absurd (Finset.mem_univ i₀) hi
      simpa [u, hG, hsum] using hmem.1
    have hentry := congrArg (fun M : Matrix (Fin n) (Fin n) F ↦ M j₀ j₁) hCu
    rw [Matrix.mul_single_apply_of_ne (1 : F) j₀ j₀ j₀ j₁ hjne.symm (C i₀),
      Matrix.single_apply_same] at hentry
    exact zero_ne_one hentry
  refine ⟨u, v, ?_⟩
  rw [hin_empty, Finset.card_empty]
  exact hout_pos.ne'

/-- For all `d ≥ 1`, `n ≥ 2`, and every nontrivial finite ring `F` (in particular every finite
field `𝔽_q`), the sum-product digraph `sumProductDigraph d n F` is **not** normal. -/
theorem sumProductDigraph_not_isStarNormal
    {d n : ℕ} (hd : 1 ≤ d) (hn : 2 ≤ n) (F : Type*) [Ring F] [Nontrivial F] [Fintype F] :
    ¬ IsStarNormal ((sumProductDigraph d n F).adjMatrix ℝ) := by
  rw [isStarNormal_adjMatrix_iff_card_commonOutNeighbors_eq]
  push Not
  exact exists_commonOutNeighbors_ne_commonInNeighbors_sumProductDigraph hd hn F

end SumProductDigraphProperties

end Papers.arxiv_2106_03319
