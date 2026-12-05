module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Manuel Casas, Xabier García-Martínez,
   Natalia Pacheco-Rego, "On some properties of $\mathsf{Lie}$-centroids of Leibniz algebras",
   arXiv:2107.08210, https://arxiv.org/abs/2107.08210. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_08210.Preliminaries
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Lie-Central Derivations and Lie-Centroids of Right Leibniz Algebras

Formalization of Section 3 of Casas–García-Martínez–Pacheco-Rego, *On some properties of
$\mathsf{Lie}$-centroids of Leibniz algebras* (`arXiv:2107.08210`), building on
`Papers/arxiv_2107_08210/Preliminaries.lean`.

## Main declarations

- `Papers.arxiv_2107_08210.rightLeibnizDerivation_mem_lieDerivSubmodule`,
  `Papers.arxiv_2107_08210.mem_lieDerivSubmodule_of_lieAlgebra`,
  `Papers.arxiv_2107_08210.affineLeibniz2D_mat_mem_lieDerivSubmodule`,
  `Papers.arxiv_2107_08210.sqLeibniz2D_mat_mem_lieDerivSubmodule`,
  `Papers.arxiv_2107_08210.sqLeibniz2D_mat_rightLeibnizDerivation`:
  examples of $\mathsf{Lie}$-derivations on Leibniz algebras, Lie algebras, and 2-dimensional
  concrete non-Lie right Leibniz algebras.
- `Papers.arxiv_2107_08210.lieCentralDeriv_eq_centralizer_lieAd`,
  `Papers.arxiv_2107_08210.affineLeibniz2D_mat_mem_lieCentralDerivSubmodule_iff`,
  `Papers.arxiv_2107_08210.sqLeibniz2D_mat_mem_lieCentralDerivSubmodule`:
  centralizer characterization $\mathrm{Der}_z^{\mathsf{Lie}}(\mathfrak{g}) =
  C_{\mathrm{Der}^{\mathsf{Lie}}(\mathfrak{g})}((\mathsf{RR}+\mathsf{LL})(\mathfrak{g}))$ and
  2-dimensional examples.
- `Papers.arxiv_2107_08210.mem_lieCentroidSubalgebra_of_lieAlgebra`,
  `Papers.arxiv_2107_08210.mem_lieCentroidSubalgebra_affineLeibniz2D_iff`,
  `Papers.arxiv_2107_08210.sqLeibniz2D_mat_mem_lieCentroidSubalgebra`,
  `Papers.arxiv_2107_08210.mem_lieCentroidSubalgebra_sqLeibniz2D_iff`:
  examples and full matrix characterizations of $\mathsf{Lie}$-centroids.
- `Papers.arxiv_2107_08210.lieCentralDerivSubmodule_eq_lieDeriv_inf_lieCentroid`,
  `Papers.arxiv_2107_08210.lieCentroid_isCompl_of_restrict_basis`,
  `Papers.arxiv_2107_08210.lieCentroidBasis`,
  `Papers.arxiv_2107_08210.exists_lieCentroid_basis_and_compl`:
  intersection and direct sum decomposition $\Gamma^{\mathsf{Lie}}(\mathfrak{g}) =
  \mathrm{Der}_z^{\mathsf{Lie}}(\mathfrak{g}) \oplus \Psi$ with combined basis in arbitrary
  dimension over a field.
- `Papers.arxiv_2107_08210.invariantEnd`, `Papers.arxiv_2107_08210.piStar`,
  `Papers.arxiv_2107_08210.piCentroidHom`,
  `Papers.arxiv_2107_08210.piStar_map_lieAdRange`,
  `Papers.arxiv_2107_08210.lieCentroidSubalgebra_le_invariantEnd`,
  `Papers.arxiv_2107_08210.lowerLieCentralSeries_two_le_ker_of_piStar_eq_zero`:
  descent along surjective Leibniz algebra homomorphisms.
- `Papers.arxiv_2107_08210.lieCentroid_comm_on_lowerLieCentralSeries_two`,
  `Papers.arxiv_2107_08210.IsIndecomposable`,
  `Papers.arxiv_2107_08210.isIndecomposable_lowerLieCentralSeriesIdeal_two_iff`,
  `Papers.arxiv_2107_08210.IsLieInvariantBilinear`,
  `Papers.arxiv_2107_08210.isLieInvariantBilinear_lieCentroid_left`:
  commutativity on $\gamma_2^{\mathsf{Lie}}(\mathfrak{g})$, idempotent characterization of
  indecomposability of $\gamma_2^{\mathsf{Lie}}(\mathfrak{g})$, and symmetry of
  $\mathsf{Lie}$-centroid elements with respect to $\mathsf{Lie}$-invariant bilinear forms on
  $\gamma_2^{\mathsf{Lie}}(\mathfrak{g})$.

## Source correspondence

- `main.tex`, Section 3 (`\label{centroids}`, lines 169–344):
  - Example 3.2 (`\label{derivation1}`, lines 184–195):
    `isLieDerivation_of_rightLeibnizDerivation`, `mem_lieDerivSubmodule_of_lieAlgebra`,
    `affineLeibniz2D_mat_mem_lieDerivSubmodule`, `sqLeibniz2D_mat_mem_lieDerivSubmodule`,
    `sqLeibniz2D_mat_rightLeibnizDerivation`.
  - Centralizer characterization and Example 3.4 (lines 201–205):
    `lieCentralDeriv_eq_centralizer_lieAd`,
    `affineLeibniz2D_mat_mem_lieCentralDerivSubmodule_iff`,
    `sqLeibniz2D_mat_mem_lieCentralDerivSubmodule`.
  - Example 3.6 (`\label{derivation}`, lines 215–223):
    `mem_lieCentroidSubalgebra_of_lieAlgebra`, `mem_lieCentroidSubalgebra_affineLeibniz2D_iff`,
    `sqLeibniz2D_mat_mem_lieCentroidSubalgebra`, `mem_lieCentroidSubalgebra_sqLeibniz2D_iff`.
  - Proposition 3.7 (`\label{intersection}`, lines 225–227):
    `lieCentralDerivSubmodule_eq_lieDeriv_inf_lieCentroid`,
    `mem_lieCentralDeriv_iff_mem_lieDeriv_and_lieCentroid`.
  - Theorem 3.8 (lines 229–239):
    `lieCentroid_disjoint_and_sup_eq`, `lieCentroid_isCompl`,
    `lieCentroid_isCompl_of_restrict_basis`, `lieCentroidBasis`,
    `lieCentroid_isCompl_of_maximal`, `lieCentroidBasis_of_maximal`,
    `exists_lieCentroid_basis_and_compl`.
  - Theorem 3.9 (lines 241–285):
    `invariantEnd`, `existsUnique_descend_of_mem_invariantEnd`, `piStar`,
    `piStar_map_lieAdRange`, `piStar_mem_lieCentroidSubalgebra`, `piCentroidHom`,
    `lieCentroidSubalgebra_le_invariantEnd`,
    `lowerLieCentralSeries_two_le_ker_of_piStar_eq_zero`.
  - Proposition 3.10 (`\label{3.6}`, lines 288–297):
    `lieCentroid_comm_on_lowerLieCentralSeries_two`.
  - Proposition 3.11 (lines 299–343):
    `IsIndecomposable`, `isIndecomposable_lowerLieCentralSeriesIdeal_two_iff`,
    `IsLieInvariantBilinear`, `isLieInvariantBilinear_lieCentroid_left`.

## Formalization notes

- `main.tex` (arXiv:2107.08210v1), line 193 (Example 3.2(d)):
  the paper asserts that on the 2-dimensional Leibniz algebra with basis $\{e, f\}$ and bracket
  $[f, f] = \lambda e$ ($\lambda \in \mathbb{K}/\mathbb{K}^2$, zero elsewhere), a linear map
  represented by the matrix $\begin{pmatrix} 2a & b \\ 0 & a \end{pmatrix}$ is a
  $\mathsf{Lie}$-derivation "but it is not an absolute derivation". In fact, every such linear map
  satisfies $d([x, y]) = 2a\lambda x_2 y_2 e = [d(x), y] + [x, d(y)]$ for all $x, y$, and
  therefore is an absolute `RightLeibnizDerivation` (formalized in
  `sqLeibniz2D_mat_rightLeibnizDerivation` and witnessed unconditionally for all $a, b, \lambda$,
  including over any field with $2 \ne 0$ and $\lambda \ne 0$).
-/

@[expose] public section

open scoped Papers.arxiv_2107_08210

namespace Papers.arxiv_2107_08210

universe u v w

/-! ### 1. Examples of Lie-derivations and centralizer characterization -/

section LieDerivExamples

variable {R : Type u} {L : Type v} [CommRing R] [RightLeibnizRing L] [RightLeibnizAlgebra R L]

/-- Every absolute derivation of a right Leibniz algebra is a $\mathsf{Lie}$-derivation. -/
theorem isLieDerivation_of_rightLeibnizDerivation (D : RightLeibnizDerivation R L) :
    IsLieDerivation (D : L →ₗ[R] L) := by
  intro x y
  simp only [RightLeibnizDerivation.coe_toLinearMap, lieBracket_def, map_add,
    RightLeibnizDerivation.map_lie]
  abel

/-- Every absolute derivation belongs to the submodule of $\mathsf{Lie}$-derivations. -/
theorem rightLeibnizDerivation_mem_lieDerivSubmodule (D : RightLeibnizDerivation R L) :
    (D : L →ₗ[R] L) ∈ lieDerivSubmodule R L :=
  isLieDerivation_of_rightLeibnizDerivation D

/-- Every absolute derivation belongs to the Lie subalgebra of $\mathsf{Lie}$-derivations. -/
theorem rightLeibnizDerivation_mem_lieDerivLieSubalgebra (D : RightLeibnizDerivation R L) :
    (D : L →ₗ[R] L) ∈ lieDerivLieSubalgebra R L :=
  isLieDerivation_of_rightLeibnizDerivation D

/-- Every linear endomorphism of a Lie algebra is a $\mathsf{Lie}$-derivation. -/
theorem isLieDerivation_of_lieAlgebra {L' : Type v} [LieRing L'] [LieAlgebra R L']
    (d : L' →ₗ[R] L') : IsLieDerivation d := by
  intro x y
  simp [lieBracket_eq_zero_of_lieRing]

/-- Every linear endomorphism of a Lie algebra belongs to `lieDerivSubmodule R L'`. -/
theorem mem_lieDerivSubmodule_of_lieAlgebra {L' : Type v} [LieRing L'] [LieAlgebra R L']
    (d : L' →ₗ[R] L') : d ∈ lieDerivSubmodule R L' :=
  isLieDerivation_of_lieAlgebra d

/-- On `AffineLeibniz2D R`, every matrix `[[a, 0], [0, 0]]` defines a
$\mathsf{Lie}$-derivation. -/
theorem affineLeibniz2D_mat_mem_lieDerivSubmodule (a : R) :
    AffineLeibniz2D.mat a 0 0 0 ∈ lieDerivSubmodule R (AffineLeibniz2D R) := by
  intro x y
  ext <;> simp [AffineLeibniz2D.mat_fst, AffineLeibniz2D.mat_snd]; ring

/-- On `SqLeibniz2D R lam`, every matrix `[[2 * a, b], [0, a]]` defines an absolute right Leibniz
derivation. -/
def sqLeibniz2D_mat_rightLeibnizDerivation (lam a b : R) :
    RightLeibnizDerivation R (SqLeibniz2D R lam) where
  toLinearMap := SqLeibniz2D.mat (2 * a) b 0 a
  leibniz' x y := by
    ext <;> simp [SqLeibniz2D.mat_fst, SqLeibniz2D.mat_snd]; ring

@[simp] theorem sqLeibniz2D_mat_rightLeibnizDerivation_toLinearMap (lam a b : R) :
    (sqLeibniz2D_mat_rightLeibnizDerivation lam a b : Module.End R (SqLeibniz2D R lam)) =
      SqLeibniz2D.mat (2 * a) b 0 a := rfl

/-- Every matrix `[[2 * a, b], [0, a]]` on `SqLeibniz2D R lam` is an absolute derivation. -/
theorem sqLeibniz2D_mat_is_rightLeibnizDerivation (lam a b : R) :
    ∃ D : RightLeibnizDerivation R (SqLeibniz2D R lam),
      (D : Module.End R (SqLeibniz2D R lam)) = SqLeibniz2D.mat (2 * a) b 0 a :=
  ⟨sqLeibniz2D_mat_rightLeibnizDerivation lam a b, rfl⟩

/-- Over any field with `2 ≠ 0` and any `lam ≠ 0`, `SqLeibniz2D.mat (2 * a) b 0 a` is still an
absolute derivation (counterexample to the paper's remark that it is not an absolute
derivation). -/
theorem sqLeibniz2D_mat_absolute_derivation_witness {K : Type u} [Field K] (_h2 : (2 : K) ≠ 0)
    {lam : K} (_hlam : lam ≠ 0) (a b : K) :
    ∃ D : RightLeibnizDerivation K (SqLeibniz2D K lam),
      (D : Module.End K (SqLeibniz2D K lam)) = SqLeibniz2D.mat (2 * a) b 0 a :=
  sqLeibniz2D_mat_is_rightLeibnizDerivation lam a b

/-- On `SqLeibniz2D R lam`, every matrix `[[2 * a, b], [0, a]]` defines a
$\mathsf{Lie}$-derivation. -/
theorem sqLeibniz2D_mat_mem_lieDerivSubmodule (lam a b : R) :
    SqLeibniz2D.mat (2 * a) b 0 a ∈ lieDerivSubmodule R (SqLeibniz2D R lam) :=
  rightLeibnizDerivation_mem_lieDerivSubmodule (sqLeibniz2D_mat_rightLeibnizDerivation lam a b)

end LieDerivExamples

section Centralizer

variable {R : Type u} {L : Type v} [CommRing R] [RightLeibnizRing L] [RightLeibnizAlgebra R L]

/-- For a $\mathsf{Lie}$-derivation `d`, the commutator `⁅d, lieAd R L x⁆` equals
`lieAd R L (d x)`. -/
theorem lie_lieAd_of_isLieDerivation {d : Module.End R L} (hd : IsLieDerivation d) (x : L) :
    ⁅d, lieAd R L x⁆ = lieAd R L (d x) := by
  ext y
  change (d * lieAd R L x - lieAd R L x * d) y = lieBracket (d x) y
  rw [LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, lieAd_apply, lieAd_apply,
    hd x y, add_sub_cancel_right]

/-- Characterization of $\mathsf{Lie}$-central derivations as the centralizer of
`lieAdRange R L` inside `lieDerivLieSubalgebra R L`. -/
theorem lieCentralDeriv_eq_centralizer_lieAd (d : Module.End R L) :
    d ∈ lieCentralDerivLieSubalgebra R L ↔
      d ∈ lieDerivLieSubalgebra R L ∧ ∀ f ∈ lieAdRange R L, ⁅d, f⁆ = 0 := by
  simp only [mem_lieCentralDerivLieSubalgebra_iff, isLieCentralDerivation_iff,
    mem_lieDerivLieSubalgebra_iff, mem_lieAdRange_iff]
  refine ⟨fun ⟨hd, hrange⟩ ↦ ⟨hd, ?_⟩, fun ⟨hd, hcomm⟩ ↦ ⟨hd, ?_⟩⟩
  · rintro _ ⟨x, rfl⟩
    rw [lie_lieAd_of_isLieDerivation hd x]
    ext y
    exact mem_lieCenter_iff_left.mp (hrange ⟨x, rfl⟩) y
  · rintro _ ⟨x, rfl⟩
    rw [RightLeibnizIdeal.mem_toSubmodule, mem_lieCenter_iff_left]
    intro y
    have h0 := DFunLike.congr_fun (hcomm (lieAd R L x) ⟨x, rfl⟩) y
    simpa [lie_lieAd_of_isLieDerivation hd x] using h0

/-- On `AffineLeibniz2D R`, `mat a 0 0 0` is a $\mathsf{Lie}$-central derivation iff `a = 0`. -/
theorem affineLeibniz2D_mat_mem_lieCentralDerivSubmodule_iff (a : R) :
    AffineLeibniz2D.mat a 0 0 0 ∈ lieCentralDerivSubmodule R (AffineLeibniz2D R) ↔ a = 0 := by
  refine ⟨fun h ↦ ?_, fun ha ↦ ?_⟩
  · have hmem := h.2 ⟨(⟨1, 0⟩ : AffineLeibniz2D R), rfl⟩
    have h0 := congrArg AffineLeibniz2D.fst
      ((mem_lieCenter_iff_left.mp hmem) ⟨0, 1⟩)
    simpa [AffineLeibniz2D.mat_fst, AffineLeibniz2D.mat_snd] using h0
  · subst ha
    have hzero : AffineLeibniz2D.mat (0 : R) 0 0 0 = 0 := by
      ext x <;> simp [AffineLeibniz2D.mat_fst, AffineLeibniz2D.mat_snd]
    rw [hzero]
    exact (lieCentralDerivSubmodule R (AffineLeibniz2D R)).zero_mem

/-- On `SqLeibniz2D R lam`, `mat 0 b 0 0` is a $\mathsf{Lie}$-central derivation. -/
theorem sqLeibniz2D_mat_mem_lieCentralDerivSubmodule (lam b : R) :
    SqLeibniz2D.mat 0 b 0 0 ∈ lieCentralDerivSubmodule R (SqLeibniz2D R lam) := by
  refine ⟨?_, ?_⟩
  · simpa using sqLeibniz2D_mat_mem_lieDerivSubmodule (R := R) lam 0 b
  · rintro _ ⟨x, rfl⟩ y
    ext <;> simp [SqLeibniz2D.mat_snd]

/-- On `SqLeibniz2D K lam` over a field with `2 ≠ 0` and `lam ≠ 0`, `mat (2 * a) b 0 a` is a
$\mathsf{Lie}$-central derivation iff `a = 0`. -/
theorem sqLeibniz2D_mat_mem_lieCentralDerivSubmodule_iff {K : Type u} [Field K]
    (h2 : (2 : K) ≠ 0) {lam : K} (hlam : lam ≠ 0) (a b : K) :
    SqLeibniz2D.mat (2 * a) b 0 a ∈ lieCentralDerivSubmodule K (SqLeibniz2D K lam) ↔ a = 0 := by
  refine ⟨fun h ↦ ?_, fun ha ↦ ?_⟩
  · have hmem := h.2 ⟨(⟨0, 1⟩ : SqLeibniz2D K lam), rfl⟩
    have h0 := congrArg SqLeibniz2D.fst ((mem_lieCenter_iff_left.mp hmem) ⟨0, 1⟩)
    simp only [SqLeibniz2D.lieBracket_fst, SqLeibniz2D.mat_snd, mul_zero, zero_add, mul_one,
      SqLeibniz2D.zero_fst] at h0
    have h2lam : (2 : K) * lam ≠ 0 := mul_ne_zero h2 hlam
    exact (mul_eq_zero.mp (by simpa [mul_assoc] using h0)).resolve_left h2lam
  · subst ha
    simpa using sqLeibniz2D_mat_mem_lieCentralDerivSubmodule (R := K) lam b

end Centralizer

/-! ### 2. Lie-centroids, intersection, and direct sum decomposition -/

section LieCentroidExamples

variable {R : Type u} {L : Type v} [CommRing R] [RightLeibnizRing L] [RightLeibnizAlgebra R L]

/-- Every linear endomorphism of a Lie algebra belongs to its $\mathsf{Lie}$-centroid. -/
theorem isLieCentroid_of_lieAlgebra {L' : Type v} [LieRing L'] [LieAlgebra R L']
    (d : L' →ₗ[R] L') : IsLieCentroid d := by
  intro x y
  simp [lieBracket_eq_zero_of_lieRing]

/-- Every linear endomorphism of a Lie algebra belongs to `lieCentroidSubalgebra R L'`. -/
theorem mem_lieCentroidSubalgebra_of_lieAlgebra {L' : Type v} [LieRing L'] [LieAlgebra R L']
    (d : L' →ₗ[R] L') : d ∈ lieCentroidSubalgebra R L' :=
  isLieCentroid_of_lieAlgebra d

/-- On `AffineLeibniz2D R`, every scalar matrix `[[a, 0], [0, a]]` belongs to the
$\mathsf{Lie}$-centroid. -/
theorem affineLeibniz2D_mat_mem_lieCentroidSubalgebra (a : R) :
    AffineLeibniz2D.mat a 0 0 a ∈ lieCentroidSubalgebra R (AffineLeibniz2D R) := by
  intro x y
  refine ⟨?_, ?_⟩ <;> ext <;> simp [AffineLeibniz2D.mat_fst, AffineLeibniz2D.mat_snd] <;> ring

/-- On `AffineLeibniz2D R`, the $\mathsf{Lie}$-centroid consists precisely of scalar matrices
`[[a, 0], [0, a]]`. -/
theorem mem_lieCentroidSubalgebra_affineLeibniz2D_iff
    (d : Module.End R (AffineLeibniz2D R)) :
    d ∈ lieCentroidSubalgebra R (AffineLeibniz2D R) ↔ ∃ a : R, d = AffineLeibniz2D.mat a 0 0 a := by
  refine ⟨fun hd ↦ ?_, ?_⟩
  · let e : AffineLeibniz2D R := ⟨1, 0⟩
    let f : AffineLeibniz2D R := ⟨0, 1⟩
    have hef : lieBracket e f = e := by ext <;> simp [e, f]
    have hff : lieBracket f f = 0 := by ext <;> simp [f]
    have h1 := (hd e f).2
    rw [hef] at h1
    have h1fst : (d e).fst = (d f).snd := by
      have := congrArg AffineLeibniz2D.fst h1
      simpa [e] using this
    have h1snd : (d e).snd = 0 := by
      have := congrArg AffineLeibniz2D.snd h1
      simpa using this
    have h2 := (hd f f).2
    rw [hff, map_zero] at h2
    have h2fst : (d f).fst = 0 := by
      have := congrArg AffineLeibniz2D.fst h2
      simpa [f] using this.symm
    have hdecomp : ∀ x : AffineLeibniz2D R, x = x.fst • e + x.snd • f := fun x ↦ by
      ext <;> simp [e, f]
    refine ⟨(d e).fst, ?_⟩
    ext x
    · rw [hdecomp x, map_add, map_smul, map_smul]
      simp [AffineLeibniz2D.mat_fst, h2fst, e, f, mul_comm]
    · rw [hdecomp x, map_add, map_smul, map_smul]
      simp [AffineLeibniz2D.mat_snd, h1snd, h1fst, e, f, mul_comm]
  · rintro ⟨a, rfl⟩
    exact affineLeibniz2D_mat_mem_lieCentroidSubalgebra a

/-- On `SqLeibniz2D R lam`, every matrix `[[a, b], [0, a]]` belongs to the
$\mathsf{Lie}$-centroid. -/
theorem sqLeibniz2D_mat_mem_lieCentroidSubalgebra (lam a b : R) :
    SqLeibniz2D.mat a b 0 a ∈ lieCentroidSubalgebra R (SqLeibniz2D R lam) := by
  intro x y
  refine ⟨?_, ?_⟩ <;> ext <;> simp [SqLeibniz2D.mat_fst, SqLeibniz2D.mat_snd] <;> ring

/-- On `SqLeibniz2D R lam`, when `2 * lam` is left-regular, the $\mathsf{Lie}$-centroid
consists precisely of matrices `[[a, b], [0, a]]`. -/
theorem mem_lieCentroidSubalgebra_sqLeibniz2D_iff_of_regular {lam : R}
    (hreg : ∀ r : R, (2 * lam) * r = 0 → r = 0)
    (d : Module.End R (SqLeibniz2D R lam)) :
    d ∈ lieCentroidSubalgebra R (SqLeibniz2D R lam) ↔ ∃ a b : R, d = SqLeibniz2D.mat a b 0 a := by
  refine ⟨fun hd ↦ ?_, ?_⟩
  · let e : SqLeibniz2D R lam := ⟨1, 0⟩
    let f : SqLeibniz2D R lam := ⟨0, 1⟩
    have hef : lieBracket e f = 0 := by ext <;> simp [e, f]
    have hff : lieBracket f f = (2 * lam) • e := by ext <;> simp [e, f]
    have h1 := (hd e f).1
    rw [hef, map_zero] at h1
    have h1fst : (2 * lam) * (d e).snd = 0 := by
      have := congrArg SqLeibniz2D.fst h1
      simpa [f] using this.symm
    have hdesnd : (d e).snd = 0 := hreg _ h1fst
    have h2 := (hd f f).1
    rw [hff, map_smul] at h2
    have h2fst : (2 * lam) * ((d e).fst - (d f).snd) = 0 := by
      have := congrArg SqLeibniz2D.fst h2
      simp only [SqLeibniz2D.smul_fst, SqLeibniz2D.lieBracket_fst, f] at this
      rw [mul_one] at this
      rw [mul_sub, this, sub_self]
    have hdiag : (d e).fst = (d f).snd := sub_eq_zero.mp (hreg _ h2fst)
    have hdecomp : ∀ x : SqLeibniz2D R lam, x = x.fst • e + x.snd • f := fun x ↦ by
      ext <;> simp [e, f]
    refine ⟨(d f).snd, (d f).fst, ?_⟩
    ext x
    · rw [hdecomp x, map_add, map_smul, map_smul]
      simp [SqLeibniz2D.mat_fst, hdiag, e, f, mul_comm]
    · rw [hdecomp x, map_add, map_smul, map_smul]
      simp [SqLeibniz2D.mat_snd, hdesnd, e, f, mul_comm]
  · rintro ⟨a, b, rfl⟩
    exact sqLeibniz2D_mat_mem_lieCentroidSubalgebra lam a b

/-- Over a field with `2 ≠ 0` and `lam ≠ 0`, the $\mathsf{Lie}$-centroid of `SqLeibniz2D K lam`
consists precisely of matrices `[[a, b], [0, a]]`. -/
theorem mem_lieCentroidSubalgebra_sqLeibniz2D_iff {K : Type u} [Field K]
    (h2 : (2 : K) ≠ 0) {lam : K} (hlam : lam ≠ 0) (d : Module.End K (SqLeibniz2D K lam)) :
    d ∈ lieCentroidSubalgebra K (SqLeibniz2D K lam) ↔ ∃ a b : K, d = SqLeibniz2D.mat a b 0 a :=
  mem_lieCentroidSubalgebra_sqLeibniz2D_iff_of_regular
    (fun _ hr ↦ (mul_eq_zero.mp hr).resolve_left (mul_ne_zero h2 hlam)) d

end LieCentroidExamples

section IntersectionAndDecomposition

variable {R : Type u} {L : Type v} [CommRing R] [RightLeibnizRing L] [RightLeibnizAlgebra R L]

/-- Every $\mathsf{Lie}$-central derivation belongs to the $\mathsf{Lie}$-centroid. -/
theorem lieCentralDerivSubmodule_le_lieCentroid :
    lieCentralDerivSubmodule R L ≤ lieCentroidSubmodule R L := by
  rw [lieCentralDerivSubmodule_eq_inf]
  exact inf_le_right

/-- The submodule of $\mathsf{Lie}$-central derivations equals the intersection of
`lieDerivSubmodule R L` and `(lieCentroidSubalgebra R L).toSubmodule`. -/
theorem lieCentralDerivSubmodule_eq_lieDeriv_inf_lieCentroid :
    lieCentralDerivSubmodule R L =
      lieDerivSubmodule R L ⊓ (lieCentroidSubalgebra R L).toSubmodule :=
  lieCentralDerivSubmodule_eq_inf

/-- Membership characterization: `d ∈ Der_z^Lie(L)` iff `d ∈ Der^Lie(L)` and `d ∈ Γ^Lie(L)`. -/
theorem mem_lieCentralDeriv_iff_mem_lieDeriv_and_lieCentroid (d : Module.End R L) :
    d ∈ lieCentralDerivLieSubalgebra R L ↔
      d ∈ lieDerivLieSubalgebra R L ∧ d ∈ lieCentroidSubalgebra R L := by
  change d ∈ lieCentralDerivSubmodule R L ↔
    d ∈ lieDerivSubmodule R L ∧ d ∈ (lieCentroidSubalgebra R L).toSubmodule
  rw [lieCentralDerivSubmodule_eq_inf, Submodule.mem_inf]

variable (R L)

/-- Restriction of a $\mathsf{Lie}$-centroid endomorphism to
$\gamma_2^{\mathsf{Lie}}(\mathfrak{g})$. -/
def lieCentroidRestrict :
    lieCentroidSubmodule R L →ₗ[R] (lowerLieCentralSeries R L ⊤ 2 →ₗ[R] L) where
  toFun φ := φ.1.comp (lowerLieCentralSeries R L ⊤ 2).subtype
  map_add' _ _ := LinearMap.ext fun _ ↦ rfl
  map_smul' _ _ := LinearMap.ext fun _ ↦ rfl

variable {R L}

@[simp] theorem lieCentroidRestrict_apply (φ : lieCentroidSubmodule R L)
    (x : lowerLieCentralSeries R L ⊤ 2) :
    lieCentroidRestrict R L φ x = φ.1 x.1 := rfl

/-- An element of $\Gamma^{\mathsf{Lie}}(\mathfrak{g})$ vanishes on
$\gamma_2^{\mathsf{Lie}}(\mathfrak{g})$ iff it is a $\mathsf{Lie}$-central derivation. -/
theorem mem_ker_lieCentroidRestrict_iff (φ : lieCentroidSubmodule R L) :
    φ ∈ LinearMap.ker (lieCentroidRestrict R L) ↔ φ.1 ∈ lieCentralDerivSubmodule R L := by
  rw [LinearMap.mem_ker]
  refine ⟨fun hker ↦ ?_, fun hcd ↦ ?_⟩
  · have hzero : ∀ x y : L, φ.1 (lieBracket x y) = 0 := fun x y ↦
      LinearMap.congr_fun hker ⟨lieBracket x y, lieBracket_mem_lowerLieCentralSeries_two R L x y⟩
    rw [mem_lieCentralDerivSubmodule_iff, isLieCentralDerivation_iff]
    refine ⟨fun x y ↦ ?_, ?_⟩
    · have hc := φ.2 x y
      rw [hzero x y] at hc
      rw [hzero x y, ← hc.1, ← hc.2, add_zero]
    · rintro _ ⟨x, rfl⟩ y
      have hc := (φ.2 x y).1
      rw [lieBracket_comm, ← hc, hzero x y]
  · ext ⟨x, hx⟩
    exact LinearMap.mem_ker.mp (lowerLieCentralSeries_two_le_ker_of_mem_lieCentralDeriv hcd hx)

/-- Over a field `K`, any subspace `Ψ ≤ Γ^Lie(L)` whose elements restrict injectively to
`γ_2^Lie(L)` and cover all restrictions of `Γ^Lie(L)` to `γ_2^Lie(L)` is a complement of
`Der_z^Lie(L)` inside `Γ^Lie(L)`. -/
theorem lieCentroid_disjoint_and_sup_eq {K : Type u} [Field K]
    [RightLeibnizAlgebra K L] (Ψ : Submodule K (Module.End K L))
    (hΨ_le : Ψ ≤ lieCentroidSubmodule K L)
    (hΨ_inj : ∀ ψ ∈ Ψ, lowerLieCentralSeries K L ⊤ 2 ≤ LinearMap.ker ψ → ψ = 0)
    (hΨ_surj : ∀ f ∈ lieCentroidSubmodule K L,
      ∃ g ∈ Ψ, ∀ x ∈ lowerLieCentralSeries K L ⊤ 2, f x = g x) :
    Disjoint (lieCentralDerivSubmodule K L) Ψ ∧
      lieCentralDerivSubmodule K L ⊔ Ψ = lieCentroidSubmodule K L := by
  refine ⟨?_, ?_⟩
  · rw [Submodule.disjoint_def]
    intro f hf₁ hf₂
    exact hΨ_inj f hf₂ (lowerLieCentralSeries_two_le_ker_of_mem_lieCentralDeriv hf₁)
  · refine le_antisymm (sup_le lieCentralDerivSubmodule_le_lieCentroid hΨ_le) ?_
    intro f hf
    obtain ⟨g, hgΨ, hfg⟩ := hΨ_surj f hf
    have hfg_mem : f - g ∈ lieCentroidSubmodule K L :=
      (lieCentroidSubmodule K L).sub_mem hf (hΨ_le hgΨ)
    have hfg_cd : f - g ∈ lieCentralDerivSubmodule K L := by
      rw [← mem_ker_lieCentroidRestrict_iff ⟨f - g, hfg_mem⟩, LinearMap.mem_ker]
      ext ⟨x, hx⟩
      exact sub_eq_zero.mpr (hfg x hx)
    have hsum : f = (f - g) + g := (sub_add_cancel f g).symm
    rw [hsum]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hfg_cd) (Submodule.mem_sup_right hgΨ)

/-- Submodule-complement version inside `lieCentroidSubmodule K L`. -/
theorem lieCentroid_isCompl {K : Type u} [Field K]
    [RightLeibnizAlgebra K L] (Ψ : Submodule K (Module.End K L))
    (hΨ_le : Ψ ≤ lieCentroidSubmodule K L)
    (hΨ_inj : ∀ ψ ∈ Ψ, lowerLieCentralSeries K L ⊤ 2 ≤ LinearMap.ker ψ → ψ = 0)
    (hΨ_surj : ∀ f ∈ lieCentroidSubmodule K L,
      ∃ g ∈ Ψ, ∀ x ∈ lowerLieCentralSeries K L ⊤ 2, f x = g x) :
    IsCompl ((lieCentralDerivSubmodule K L).comap (lieCentroidSubmodule K L).subtype)
      (Ψ.comap (lieCentroidSubmodule K L).subtype) := by
  have ⟨hdisj, hsup⟩ := lieCentroid_disjoint_and_sup_eq Ψ hΨ_le hΨ_inj hΨ_surj
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]
  refine ⟨?_, ?_⟩
  · rw [eq_bot_iff]
    intro x ⟨hx₁, hx₂⟩
    exact Subtype.ext (Submodule.disjoint_def.mp hdisj x.1 hx₁ hx₂)
  · rw [eq_top_iff]
    intro x _
    have hx : x.1 ∈ lieCentralDerivSubmodule K L ⊔ Ψ := by rw [hsup]; exact x.2
    obtain ⟨d, hd, g, hg, hdg⟩ := Submodule.mem_sup.mp hx
    have hd_mem : d ∈ lieCentroidSubmodule K L := lieCentralDerivSubmodule_le_lieCentroid hd
    have hg_mem : g ∈ lieCentroidSubmodule K L := hΨ_le hg
    have hsum : x = ⟨d, hd_mem⟩ + ⟨g, hg_mem⟩ := Subtype.ext hdg.symm
    rw [hsum]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hd) (Submodule.mem_sup_right hg)

/-- If `{φ_j}` in `Γ^Lie(L)` has linearly independent restrictions to `γ_2^Lie(L)` and its
restrictions span the restriction image of `Γ^Lie(L)`, then `Γ^Lie(L) = Der_z^Lie(L) ⊕ Ψ` where
`Ψ` is the span of `{φ_j}`. -/
theorem lieCentroid_isCompl_of_restrict_basis {K : Type u} [Field K]
    [RightLeibnizAlgebra K L] {ι : Type*} (φ : ι → lieCentroidSubmodule K L)
    (hli : LinearIndependent K (fun j ↦ lieCentroidRestrict K L (φ j)))
    (hmax : ∀ ψ : lieCentroidSubmodule K L,
      lieCentroidRestrict K L ψ ∈
        Submodule.span K (Set.range fun j ↦ lieCentroidRestrict K L (φ j))) :
    let Ψ : Submodule K (Module.End K L) := Submodule.span K (Set.range fun j ↦ (φ j).1)
    Disjoint (lieCentralDerivSubmodule K L) Ψ ∧
      lieCentralDerivSubmodule K L ⊔ Ψ = lieCentroidSubmodule K L ∧
      IsCompl ((lieCentralDerivSubmodule K L).comap (lieCentroidSubmodule K L).subtype)
        (Ψ.comap (lieCentroidSubmodule K L).subtype) := by
  intro Ψ
  have hΨ_le : Ψ ≤ lieCentroidSubmodule K L :=
    Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact (φ j).2)
  have hmap : (Submodule.span K (Set.range φ)).map (lieCentroidSubmodule K L).subtype =
      Submodule.span K (Set.range fun j ↦ (φ j).1) := by
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  have hΨ_inj : ∀ ψ ∈ Ψ, lowerLieCentralSeries K L ⊤ 2 ≤ LinearMap.ker ψ → ψ = 0 := by
    intro ψ hψ hker
    have hψ_mem : ψ ∈ lieCentroidSubmodule K L := hΨ_le hψ
    have hspan_mem : ⟨ψ, hψ_mem⟩ ∈ Submodule.span K (Set.range φ) := by
      change ψ ∈ Submodule.span K (Set.range fun j ↦ (φ j).1) at hψ
      rw [← hmap] at hψ
      obtain ⟨y, hy, hy_eq⟩ := hψ
      have : y = ⟨ψ, hψ_mem⟩ := Subtype.ext hy_eq
      exact this ▸ hy
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hspan_mem
    have hzero_res : lieCentroidRestrict K L ⟨ψ, hψ_mem⟩ = 0 := by
      ext ⟨x, hx⟩
      exact LinearMap.mem_ker.mp (hker hx)
    have hlin : (c.sum fun j r ↦ r • lieCentroidRestrict K L (φ j)) = 0 := by
      rw [← hzero_res, ← hc]
      simp only [Finsupp.sum, map_sum, map_smul]
    have hc0 : c = 0 := (linearIndependent_iff.mp hli) c hlin
    have hzero : ⟨ψ, hψ_mem⟩ = (0 : lieCentroidSubmodule K L) := by
      rw [← hc, hc0, Finsupp.sum_zero_index]
    exact congrArg Subtype.val hzero
  have hΨ_surj : ∀ f ∈ lieCentroidSubmodule K L,
      ∃ g ∈ Ψ, ∀ x ∈ lowerLieCentralSeries K L ⊤ 2, f x = g x := by
    intro f hf
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (hmax ⟨f, hf⟩)
    let g_sub : lieCentroidSubmodule K L := c.sum fun j r ↦ r • φ j
    have hgΨ : g_sub.1 ∈ Ψ := by
      change g_sub.1 ∈ Submodule.span K (Set.range fun j ↦ (φ j).1)
      have hmem : g_sub ∈ Submodule.span K (Set.range φ) :=
        Finsupp.mem_span_range_iff_exists_finsupp.mpr ⟨c, rfl⟩
      rw [← hmap]
      exact ⟨g_sub, hmem, rfl⟩
    refine ⟨g_sub.1, hgΨ, fun x hx ↦ ?_⟩
    have hres : lieCentroidRestrict K L g_sub = lieCentroidRestrict K L ⟨f, hf⟩ := by
      change lieCentroidRestrict K L (c.sum fun j r ↦ r • φ j) = lieCentroidRestrict K L ⟨f, hf⟩
      simp only [Finsupp.sum, map_sum, map_smul]
      exact hc
    exact (LinearMap.congr_fun hres ⟨x, hx⟩).symm
  exact ⟨(lieCentroid_disjoint_and_sup_eq Ψ hΨ_le hΨ_inj hΨ_surj).1,
    (lieCentroid_disjoint_and_sup_eq Ψ hΨ_le hΨ_inj hΨ_surj).2,
    lieCentroid_isCompl Ψ hΨ_le hΨ_inj hΨ_surj⟩

/-- Linear independence of `φ` inside `Γ^Lie(L)` when its restrictions to `γ_2^Lie(L)` are
linearly independent. -/
theorem lieCentroid_linearIndependent_of_restrict {K : Type u} [Field K]
    [RightLeibnizAlgebra K L] {ι : Type*} (φ : ι → lieCentroidSubmodule K L)
    (hli : LinearIndependent K (fun j ↦ lieCentroidRestrict K L (φ j))) :
    LinearIndependent K φ :=
  LinearIndependent.of_comp (lieCentroidRestrict K L) hli

/-- Given a basis `e` of `Der_z^Lie(L)` and a family `φ` whose restrictions to `γ_2^Lie(L)` form
a basis of the restriction image of `Γ^Lie(L)`, the combined family `(e_k, φ_j)` is linearly
independent in `Γ^Lie(L)`. -/
theorem lieCentroid_linearIndependent_sum {K : Type u} [Field K]
    [RightLeibnizAlgebra K L] {κ ι : Type*}
    (e : Module.Basis κ K (lieCentralDerivSubmodule K L))
    (φ : ι → lieCentroidSubmodule K L)
    (hli : LinearIndependent K (fun j ↦ lieCentroidRestrict K L (φ j)))
    (hmax : ∀ ψ : lieCentroidSubmodule K L,
      lieCentroidRestrict K L ψ ∈
        Submodule.span K (Set.range fun j ↦ lieCentroidRestrict K L (φ j))) :
    LinearIndependent K
      (Sum.elim (fun k ↦ (⟨(e k).1, lieCentralDerivSubmodule_le_lieCentroid (e k).2⟩ :
        lieCentroidSubmodule K L)) φ) := by
  let inc : lieCentralDerivSubmodule K L →ₗ[K] lieCentroidSubmodule K L :=
    Submodule.inclusion lieCentralDerivSubmodule_le_lieCentroid
  have he_li : LinearIndependent K (fun k ↦ inc (e k)) :=
    e.linearIndependent.map' inc (LinearMap.ker_eq_bot.mpr (Submodule.inclusion_injective _))
  have hφ_li : LinearIndependent K φ := lieCentroid_linearIndependent_of_restrict φ hli
  have he_span : Submodule.span K (Set.range (fun k ↦ inc (e k))) ≤
      (lieCentralDerivSubmodule K L).comap (lieCentroidSubmodule K L).subtype := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact (e k).2
  have hφ_span : Submodule.span K (Set.range φ) =
      (Submodule.span K (Set.range fun j ↦ (φ j).1)).comap
        (lieCentroidSubmodule K L).subtype := by
    rw [← Submodule.comap_map_eq_of_injective (lieCentroidSubmodule K L).injective_subtype
      (Submodule.span K (Set.range φ)), Submodule.map_span, ← Set.range_comp]
    rfl
  have hcomp := (lieCentroid_isCompl_of_restrict_basis φ hli hmax).2.2
  have hdisj : Disjoint (Submodule.span K (Set.range (fun k ↦ inc (e k))))
      (Submodule.span K (Set.range φ)) := by
    rw [hφ_span]
    exact hcomp.disjoint.mono_left he_span
  exact linearIndependent_sum.2 ⟨he_li, hφ_li, hdisj⟩

/-- The combined family `(e_k, φ_j)` spans `Γ^Lie(L)`. -/
theorem lieCentroid_span_sum {K : Type u} [Field K]
    [RightLeibnizAlgebra K L] {κ ι : Type*}
    (e : Module.Basis κ K (lieCentralDerivSubmodule K L))
    (φ : ι → lieCentroidSubmodule K L)
    (hli : LinearIndependent K (fun j ↦ lieCentroidRestrict K L (φ j)))
    (hmax : ∀ ψ : lieCentroidSubmodule K L,
      lieCentroidRestrict K L ψ ∈
        Submodule.span K (Set.range fun j ↦ lieCentroidRestrict K L (φ j))) :
    Submodule.span K (Set.range (Sum.elim
      (fun k ↦ (⟨(e k).1, lieCentralDerivSubmodule_le_lieCentroid (e k).2⟩ :
        lieCentroidSubmodule K L)) φ)) = ⊤ := by
  let inc : lieCentralDerivSubmodule K L →ₗ[K] lieCentroidSubmodule K L :=
    Submodule.inclusion lieCentralDerivSubmodule_le_lieCentroid
  have he_span : (lieCentralDerivSubmodule K L).comap (lieCentroidSubmodule K L).subtype ≤
      Submodule.span K (Set.range (fun k ↦ inc (e k))) := by
    intro x hx
    have hx_e : (⟨x.1, hx⟩ : lieCentralDerivSubmodule K L) ∈
        Submodule.span K (Set.range (e : κ → lieCentralDerivSubmodule K L)) := by
      rw [e.span_eq]; trivial
    have him : inc ⟨x.1, hx⟩ ∈ (Submodule.span K (Set.range e)).map inc :=
      Submodule.mem_map_of_mem hx_e
    rw [Submodule.map_span, ← Set.range_comp] at him
    exact him
  have hφ_span : (Submodule.span K (Set.range fun j ↦ (φ j).1)).comap
      (lieCentroidSubmodule K L).subtype ≤ Submodule.span K (Set.range φ) := by
    have hmap : Submodule.span K (Set.range φ) =
        (Submodule.span K (Set.range fun j ↦ (φ j).1)).comap
          (lieCentroidSubmodule K L).subtype := by
      rw [← Submodule.comap_map_eq_of_injective (lieCentroidSubmodule K L).injective_subtype
        (Submodule.span K (Set.range φ)), Submodule.map_span, ← Set.range_comp]
      rfl
    exact hmap.ge
  have hcomp := (lieCentroid_isCompl_of_restrict_basis φ hli hmax).2.2
  rw [eq_top_iff, ← hcomp.codisjoint.eq_top, sup_le_iff]
  constructor
  · exact he_span.trans
      (Submodule.span_mono (Set.range_subset_iff.mpr fun k ↦ ⟨Sum.inl k, rfl⟩))
  · exact hφ_span.trans
      (Submodule.span_mono (Set.range_subset_iff.mpr fun j ↦ ⟨Sum.inr j, rfl⟩))

/-- The combined basis `(e_k, φ_j)` of `Γ^Lie(L)`. -/
noncomputable def lieCentroidBasis {K : Type u} [Field K]
    [RightLeibnizAlgebra K L] {κ ι : Type*}
    (e : Module.Basis κ K (lieCentralDerivSubmodule K L))
    (φ : ι → lieCentroidSubmodule K L)
    (hli : LinearIndependent K (fun j ↦ lieCentroidRestrict K L (φ j)))
    (hmax : ∀ ψ : lieCentroidSubmodule K L,
      lieCentroidRestrict K L ψ ∈
        Submodule.span K (Set.range fun j ↦ lieCentroidRestrict K L (φ j))) :
    Module.Basis (κ ⊕ ι) K (lieCentroidSubmodule K L) :=
  Module.Basis.mk
    (lieCentroid_linearIndependent_sum e φ hli hmax)
    (lieCentroid_span_sum e φ hli hmax).ge

@[simp] theorem lieCentroidBasis_coe {K : Type u} [Field K]
    [RightLeibnizAlgebra K L] {κ ι : Type*}
    (e : Module.Basis κ K (lieCentralDerivSubmodule K L))
    (φ : ι → lieCentroidSubmodule K L)
    (hli : LinearIndependent K (fun j ↦ lieCentroidRestrict K L (φ j)))
    (hmax : ∀ ψ : lieCentroidSubmodule K L,
      lieCentroidRestrict K L ψ ∈
        Submodule.span K (Set.range fun j ↦ lieCentroidRestrict K L (φ j))) :
    ⇑(lieCentroidBasis e φ hli hmax) =
      Sum.elim (fun k ↦ (⟨(e k).1, lieCentralDerivSubmodule_le_lieCentroid (e k).2⟩ :
        lieCentroidSubmodule K L)) φ :=
  Module.Basis.coe_mk _ _

/-- Equivalence between set-theoretic maximality of a subset `S ⊆ Γ^Lie(L)` with linearly
independent restrictions to `γ_2^Lie(L)` and spanning the restriction image of `Γ^Lie(L)`. -/
theorem maximal_restrict_linearIndependent_iff {K : Type u} [Field K]
    [RightLeibnizAlgebra K L] (S : Set (lieCentroidSubmodule K L))
    (hli : LinearIndependent K (fun s : S ↦ lieCentroidRestrict K L s.1)) :
    (∀ S' : Set (lieCentroidSubmodule K L), S ⊆ S' →
      LinearIndependent K (fun s : S' ↦ lieCentroidRestrict K L s.1) → S' = S) ↔
      ∀ ψ : lieCentroidSubmodule K L,
        lieCentroidRestrict K L ψ ∈
          Submodule.span K (Set.range fun s : S ↦ lieCentroidRestrict K L s.1) := by
  classical
  refine ⟨fun hmax ψ ↦ ?_, fun hspan S' hsub hli' ↦ ?_⟩
  · by_contra hnot
    have hψS : ψ ∉ S := fun h ↦ hnot (Submodule.subset_span ⟨⟨ψ, h⟩, rfl⟩)
    have hli_ins : LinearIndependent K
        (fun s : (insert ψ S : Set (lieCentroidSubmodule K L)) ↦
          lieCentroidRestrict K L s.1) := by
      let eOpt : Option S ≃ (insert ψ S : Set (lieCentroidSubmodule K L)) :=
        { toFun := fun o ↦ match o with
            | none => ⟨ψ, Set.mem_insert ψ S⟩
            | some s => ⟨s.1, Set.mem_insert_of_mem ψ s.2⟩
          invFun := fun s ↦ if hs : s.1 = ψ then none else
            some ⟨s.1, (Set.mem_insert_iff.mp s.2).resolve_left hs⟩
          left_inv := fun o ↦ match o with
            | none => by simp
            | some s => by
              have hne : s.1 ≠ ψ := fun h ↦ hψS (h ▸ s.2)
              dsimp only
              split_ifs with h
              · exact absurd h hne
              · rfl
          right_inv := fun s ↦ by
            dsimp only
            split_ifs with hs
            · exact Subtype.ext hs.symm
            · rfl }
      have hcomp_eq : ((fun s : (insert ψ S : Set (lieCentroidSubmodule K L)) ↦
          lieCentroidRestrict K L s.1) ∘ eOpt) =
          Option.elim' (lieCentroidRestrict K L ψ) (fun s : S ↦ lieCentroidRestrict K L s.1) := by
        ext o; cases o <;> rfl
      rw [← linearIndependent_equiv eOpt, hcomp_eq]
      exact linearIndependent_option.mpr ⟨hli, hnot⟩
    have heq := hmax (insert ψ S) (Set.subset_insert ψ S) hli_ins
    exact hψS (heq ▸ Set.mem_insert ψ S)
  · refine Set.Subset.antisymm ?_ hsub
    intro ψ hψ
    by_contra hnot
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (hspan ψ)
    let inc : S → S' := fun s ↦ ⟨s.1, hsub s.2⟩
    let d : S' →₀ K := Finsupp.mapDomain inc c - Finsupp.single (⟨ψ, hψ⟩ : S') 1
    have hnot_range : (⟨ψ, hψ⟩ : S') ∉ Set.range inc := by
      rintro ⟨s, hs⟩
      have heq : s.1 = ψ := congrArg Subtype.val hs
      exact hnot (heq ▸ s.2)
    have hd_ne : d ≠ 0 := by
      intro hd0
      have hval := DFunLike.congr_fun hd0 (⟨ψ, hψ⟩ : S')
      simp only [d, Finsupp.sub_apply, Finsupp.single_eq_same, Finsupp.coe_zero,
        Pi.zero_apply] at hval
      have hmap0 : Finsupp.mapDomain inc c (⟨ψ, hψ⟩ : S') = 0 :=
        Finsupp.mapDomain_of_notMem_range c (⟨ψ, hψ⟩ : S') hnot_range
      rw [hmap0, zero_sub, neg_eq_zero] at hval
      exact one_ne_zero hval
    have hsum_zero : (d.sum fun (s' : S') (r : K) ↦ r • lieCentroidRestrict K L s'.1) = 0 := by
      let Lc := Finsupp.linearCombination K (fun (s' : S') ↦ lieCentroidRestrict K L s'.1)
      change Lc d = 0
      rw [show d = Finsupp.mapDomain inc c - Finsupp.single (⟨ψ, hψ⟩ : S') 1 from rfl,
        map_sub]
      have hmap_lc : Lc (Finsupp.mapDomain inc c) =
          Finsupp.linearCombination K (fun (s : S) ↦ lieCentroidRestrict K L (inc s).1) c :=
        Finsupp.linearCombination_mapDomain (R := K)
          (v' := fun (s' : S') ↦ lieCentroidRestrict K L s'.1) inc c
      rw [hmap_lc, Finsupp.linearCombination_single, one_smul]
      change (c.sum fun (s : S) (r : K) ↦ r • lieCentroidRestrict K L (inc s).1) -
        lieCentroidRestrict K L ψ = 0
      rw [show (fun (s : S) (r : K) ↦ r • lieCentroidRestrict K L (inc s).1) =
          (fun (s : S) (r : K) ↦ r • lieCentroidRestrict K L s.1) from rfl, hc, sub_self]
    exact hd_ne ((linearIndependent_iff.mp hli') d hsum_zero)

/-- Direct sum decomposition for any maximal subset `S ⊆ Γ^Lie(L)` whose restrictions to
`γ_2^Lie(L)` are linearly independent. -/
theorem lieCentroid_isCompl_of_maximal {K : Type u} [Field K]
    [RightLeibnizAlgebra K L] (S : Set (lieCentroidSubmodule K L))
    (hli : LinearIndependent K (fun s : S ↦ lieCentroidRestrict K L s.1))
    (hmax : ∀ S' : Set (lieCentroidSubmodule K L), S ⊆ S' →
      LinearIndependent K (fun s : S' ↦ lieCentroidRestrict K L s.1) → S' = S) :
    let Ψ : Submodule K (Module.End K L) := Submodule.span K (Subtype.val '' S)
    Disjoint (lieCentralDerivSubmodule K L) Ψ ∧
      lieCentralDerivSubmodule K L ⊔ Ψ = lieCentroidSubmodule K L ∧
      IsCompl ((lieCentralDerivSubmodule K L).comap (lieCentroidSubmodule K L).subtype)
        (Ψ.comap (lieCentroidSubmodule K L).subtype) := by
  have hspan := (maximal_restrict_linearIndependent_iff S hli).mp hmax
  have him : Subtype.val '' S = Set.range (fun s : S ↦ s.1.1) := by
    ext x; simp [Set.mem_image]
  simpa [him] using lieCentroid_isCompl_of_restrict_basis (fun s : S ↦ s.1) hli hspan

/-- Combined basis for any basis `e` of `Der_z^Lie(L)` and maximal subset `S ⊆ Γ^Lie(L)` whose
restrictions to `γ_2^Lie(L)` are linearly independent. -/
noncomputable def lieCentroidBasis_of_maximal {K : Type u} [Field K]
    [RightLeibnizAlgebra K L] {κ : Type*}
    (e : Module.Basis κ K (lieCentralDerivSubmodule K L))
    (S : Set (lieCentroidSubmodule K L))
    (hli : LinearIndependent K (fun s : S ↦ lieCentroidRestrict K L s.1))
    (hmax : ∀ S' : Set (lieCentroidSubmodule K L), S ⊆ S' →
      LinearIndependent K (fun s : S' ↦ lieCentroidRestrict K L s.1) → S' = S) :
    Module.Basis (κ ⊕ S) K (lieCentroidSubmodule K L) :=
  lieCentroidBasis e (fun s : S ↦ s.1) hli
    ((maximal_restrict_linearIndependent_iff S hli).mp hmax)

end IntersectionAndDecomposition

/-- Existence of a direct sum complement `Ψ` and a combined basis `(e_k, φ_j)` of `Γ^Lie(L)` in
arbitrary dimension over any field `K`. -/
theorem exists_lieCentroid_basis_and_compl (K : Type u) (L : Type v) [Field K]
    [RightLeibnizRing L] [RightLeibnizAlgebra K L] :
    ∃ (ι : Type v) (φ : ι → lieCentroidSubmodule K L) (Ψ : Submodule K (Module.End K L)),
      Ψ = Submodule.span K (Set.range fun j ↦ (φ j).1) ∧
      LinearIndependent K (fun j ↦ lieCentroidRestrict K L (φ j)) ∧
      (∀ ψ : lieCentroidSubmodule K L,
        lieCentroidRestrict K L ψ ∈
          Submodule.span K (Set.range fun j ↦ lieCentroidRestrict K L (φ j))) ∧
      Disjoint (lieCentralDerivSubmodule K L) Ψ ∧
      lieCentralDerivSubmodule K L ⊔ Ψ = lieCentroidSubmodule K L ∧
      IsCompl ((lieCentralDerivSubmodule K L).comap (lieCentroidSubmodule K L).subtype)
        (Ψ.comap (lieCentroidSubmodule K L).subtype) ∧
      ∃ (κ : Type v) (e : Module.Basis κ K (lieCentralDerivSubmodule K L))
        (b : Module.Basis (κ ⊕ ι) K (lieCentroidSubmodule K L)),
        ⇑b = Sum.elim
          (fun k ↦ (⟨(e k).1, lieCentralDerivSubmodule_le_lieCentroid (e k).2⟩ :
            lieCentroidSubmodule K L)) φ := by
  classical
  let b_res := Module.Basis.ofVectorSpace K (LinearMap.range (lieCentroidRestrict K L))
  let ι : Type v := Module.Basis.ofVectorSpaceIndex K (LinearMap.range (lieCentroidRestrict K L))
  let φ : ι → lieCentroidSubmodule K L := fun j ↦ Classical.choose (b_res j).2
  have hφ_res : ∀ j : ι, lieCentroidRestrict K L (φ j) = (b_res j).1 :=
    fun j ↦ Classical.choose_spec (b_res j).2
  have hli : LinearIndependent K (fun j ↦ lieCentroidRestrict K L (φ j)) := by
    simp_rw [hφ_res]
    exact b_res.linearIndependent.map' (LinearMap.range (lieCentroidRestrict K L)).subtype
      (Submodule.ker_subtype _)
  have hmax : ∀ ψ : lieCentroidSubmodule K L,
      lieCentroidRestrict K L ψ ∈
        Submodule.span K (Set.range fun j ↦ lieCentroidRestrict K L (φ j)) := by
    intro ψ
    have hmem : (⟨lieCentroidRestrict K L ψ, ⟨ψ, rfl⟩⟩ :
        LinearMap.range (lieCentroidRestrict K L)) ∈
        Submodule.span K (Set.range (b_res : ι → LinearMap.range (lieCentroidRestrict K L))) := by
      rw [b_res.span_eq]; trivial
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hmem
    refine Finsupp.mem_span_range_iff_exists_finsupp.mpr ⟨c, ?_⟩
    have hc' := congrArg (LinearMap.range (lieCentroidRestrict K L)).subtype hc
    rw [Finsupp.sum, map_sum] at hc'
    simpa only [Finsupp.sum, Submodule.coe_subtype, Submodule.coe_smul, hφ_res] using hc'
  obtain ⟨hdisj, hsup, hcomp⟩ := lieCentroid_isCompl_of_restrict_basis φ hli hmax
  let κ : Type v := Module.Basis.ofVectorSpaceIndex K (lieCentralDerivSubmodule K L)
  let e : Module.Basis κ K (lieCentralDerivSubmodule K L) :=
    Module.Basis.ofVectorSpace K (lieCentralDerivSubmodule K L)
  refine ⟨ι, φ, Submodule.span K (Set.range fun j ↦ (φ j).1), rfl, hli, hmax,
    hdisj, hsup, hcomp, κ, e, lieCentroidBasis e φ hli hmax, lieCentroidBasis_coe e φ hli hmax⟩

/-! ### 3. Quotients, commutativity on γ₂^Lie, indecomposability, and bilinear forms -/

section SurjectiveDescent

variable (R : Type u) {L : Type v} {H : Type w} [CommRing R]
  [RightLeibnizRing L] [RightLeibnizAlgebra R L]
  [RightLeibnizRing H] [RightLeibnizAlgebra R H]

/-- The subalgebra `End_(π)(L)` of endomorphisms leaving `homKer π` invariant. -/
def invariantEnd (π : RightLeibnizHom R L H) : Subalgebra R (Module.End R L) where
  carrier := {g | ∀ x ∈ homKer π, g x ∈ homKer π}
  zero_mem' x _ := by simp
  add_mem' {g₁ g₂} hg₁ hg₂ x hx := (homKer π).add_mem (hg₁ x hx) (hg₂ x hx)
  one_mem' _ hx := hx
  mul_mem' {g₁ g₂} hg₁ hg₂ x hx := hg₁ _ (hg₂ x hx)
  algebraMap_mem' r x hx := by
    simpa [Algebra.algebraMap_eq_smul_one] using (homKer π).smul_mem r hx

variable {R}

@[simp] theorem mem_invariantEnd_iff (π : RightLeibnizHom R L H) {g : Module.End R L} :
    g ∈ invariantEnd R π ↔ ∀ x ∈ homKer π, g x ∈ homKer π := Iff.rfl

/-- Descent existence and uniqueness: for a surjective `π` and `f ∈ invariantEnd R π`, there
exists a unique `fbar : Module.End R H` satisfying `π ∘ f = fbar ∘ π`. -/
theorem existsUnique_descend_of_mem_invariantEnd (π : RightLeibnizHom R L H)
    (hπ : Function.Surjective π) {f : Module.End R L} (hf : f ∈ invariantEnd R π) :
    ∃! fbar : Module.End R H, π.toLinearMap.comp f = fbar.comp π.toLinearMap := by
  classical
  have hwd : ∀ x₁ x₂ : L, π x₁ = π x₂ → π (f x₁) = π (f x₂) := by
    intro x₁ x₂ hx
    have hdiff : x₁ - x₂ ∈ homKer π := by
      rw [mem_homKer, map_sub, hx, sub_self]
    have hfdiff : f (x₁ - x₂) ∈ homKer π := hf (x₁ - x₂) hdiff
    rw [mem_homKer, map_sub, map_sub, sub_eq_zero] at hfdiff
    exact hfdiff
  let fbar : Module.End R H :=
    { toFun := fun y ↦ π (f (hπ y).choose)
      map_add' := fun y₁ y₂ ↦ by
        have hsum : π ((hπ (y₁ + y₂)).choose) = π ((hπ y₁).choose + (hπ y₂).choose) := by
          rw [map_add, (hπ (y₁ + y₂)).choose_spec, (hπ y₁).choose_spec, (hπ y₂).choose_spec]
        rw [hwd _ _ hsum, map_add, map_add]
      map_smul' := fun r y ↦ by
        have hsm : π ((hπ (r • y)).choose) = π (r • (hπ y).choose) := by
          rw [map_smul, (hπ (r • y)).choose_spec, (hπ y).choose_spec]
        rw [hwd _ _ hsm, map_smul, map_smul]; rfl }
  refine ⟨fbar, ?_, ?_⟩
  · ext x
    exact (hwd (hπ (π x)).choose x (hπ (π x)).choose_spec).symm
  · intro g hg
    ext y
    obtain ⟨x, rfl⟩ := hπ y
    have h1 := LinearMap.congr_fun hg x
    have h2 : fbar (π x) = π (f x) := hwd (hπ (π x)).choose x (hπ (π x)).choose_spec
    exact h1.symm.trans h2.symm

/-- The canonical algebra homomorphism `π^* : invariantEnd R π →ₐ[R] Module.End R H`. -/
noncomputable def piStar (π : RightLeibnizHom R L H) (hπ : Function.Surjective π) :
    invariantEnd R π →ₐ[R] Module.End R H where
  toFun f := (existsUnique_descend_of_mem_invariantEnd π hπ f.2).choose
  map_one' := ((existsUnique_descend_of_mem_invariantEnd π hπ
    (1 : invariantEnd R π).2).choose_spec.2 1 rfl).symm
  map_mul' f₁ f₂ := by
    have h1 := (existsUnique_descend_of_mem_invariantEnd π hπ f₁.2).choose_spec.1
    have h2 := (existsUnique_descend_of_mem_invariantEnd π hπ f₂.2).choose_spec.1
    have h12 := (existsUnique_descend_of_mem_invariantEnd π hπ (f₁ * f₂).2).choose_spec.2
    refine (h12 (_ * _) ?_).symm
    ext x
    have h1x := LinearMap.congr_fun h1 (f₂.1 x)
    have h2x := LinearMap.congr_fun h2 x
    dsimp only [LinearMap.comp_apply, RightLeibnizHom.coe_toLinearMap] at h1x h2x
    change π (f₁.1 (f₂.1 x)) =
      (existsUnique_descend_of_mem_invariantEnd π hπ f₁.2).choose
        ((existsUnique_descend_of_mem_invariantEnd π hπ f₂.2).choose (π x))
    rw [h1x, h2x]
  map_zero' := ((existsUnique_descend_of_mem_invariantEnd π hπ
    (0 : invariantEnd R π).2).choose_spec.2 0 (by simp)).symm
  map_add' f₁ f₂ := by
    have h1 := (existsUnique_descend_of_mem_invariantEnd π hπ f₁.2).choose_spec.1
    have h2 := (existsUnique_descend_of_mem_invariantEnd π hπ f₂.2).choose_spec.1
    have h12 := (existsUnique_descend_of_mem_invariantEnd π hπ (f₁ + f₂).2).choose_spec.2
    refine (h12 (_ + _) ?_).symm
    ext x
    have h1x := LinearMap.congr_fun h1 x
    have h2x := LinearMap.congr_fun h2 x
    dsimp only [LinearMap.comp_apply, RightLeibnizHom.coe_toLinearMap] at h1x h2x
    change π (f₁.1 x + f₂.1 x) =
      (existsUnique_descend_of_mem_invariantEnd π hπ f₁.2).choose (π x) +
        (existsUnique_descend_of_mem_invariantEnd π hπ f₂.2).choose (π x)
    rw [map_add, h1x, h2x]
  commutes' r := by
    have hr := (existsUnique_descend_of_mem_invariantEnd π hπ
      (algebraMap R (invariantEnd R π) r).2).choose_spec.2 (algebraMap R (Module.End R H) r)
    refine (hr ?_).symm
    ext x
    simp [Algebra.algebraMap_eq_smul_one]

theorem piStar_comp (π : RightLeibnizHom R L H) (hπ : Function.Surjective π)
    (f : invariantEnd R π) :
    (piStar π hπ f).comp π.toLinearMap = π.toLinearMap.comp f.1 :=
  (existsUnique_descend_of_mem_invariantEnd π hπ f.2).choose_spec.1.symm

@[simp] theorem piStar_apply (π : RightLeibnizHom R L H) (hπ : Function.Surjective π)
    (f : invariantEnd R π) (x : L) :
    piStar π hπ f (π x) = π (f.1 x) :=
  LinearMap.congr_fun (piStar_comp π hπ f) x

/-- Every operator in `(RR + LL)(L)` preserves `homKer π`. -/
theorem lieAdRange_le_invariantEnd (π : RightLeibnizHom R L H) :
    lieAdRange R L ≤ (invariantEnd R π).toSubmodule := by
  rintro _ ⟨x, rfl⟩ z hz
  rw [mem_homKer, lieAd_apply, map_lieBracket, (mem_homKer π).mp hz, lieBracket_zero]

/-- `piStar π hπ` sends `lieAd R L x` to `lieAd R H (π x)`. -/
@[simp] theorem piStar_lieAd (π : RightLeibnizHom R L H) (hπ : Function.Surjective π) (x : L) :
    piStar π hπ ⟨lieAd R L x, lieAdRange_le_invariantEnd π ⟨x, rfl⟩⟩ = lieAd R H (π x) := by
  ext y
  obtain ⟨z, rfl⟩ := hπ y
  simp [lieAd_apply]

/-- `piStar π hπ` maps `(RR + LL)(L)` onto `(RR + LL)(H)`. -/
theorem piStar_map_lieAdRange (π : RightLeibnizHom R L H) (hπ : Function.Surjective π) :
    ((lieAdRange R L).comap (invariantEnd R π).toSubmodule.subtype).map
      (piStar π hπ).toLinearMap = lieAdRange R H := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.map_le_iff_le_comap]
    rintro f ⟨x, hx⟩
    have hf : f = ⟨lieAd R L x, lieAdRange_le_invariantEnd π ⟨x, rfl⟩⟩ := Subtype.ext hx.symm
    change piStar π hπ f ∈ lieAdRange R H
    rw [hf, piStar_lieAd]
    exact ⟨π x, rfl⟩
  · rintro _ ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := hπ y
    refine ⟨⟨lieAd R L x, lieAdRange_le_invariantEnd π ⟨x, rfl⟩⟩, ⟨x, rfl⟩, ?_⟩
    exact piStar_lieAd π hπ x

/-- `piStar π hπ` maps
$\Gamma^{\mathsf{Lie}}(\mathfrak{g}) \cap \underline{\mathrm{End}}(\mathfrak{g})$ into
$\Gamma^{\mathsf{Lie}}(\mathfrak{h})$. -/
theorem piStar_mem_lieCentroidSubalgebra (π : RightLeibnizHom R L H)
    (hπ : Function.Surjective π) {f : invariantEnd R π} (hf : f.1 ∈ lieCentroidSubalgebra R L) :
    piStar π hπ f ∈ lieCentroidSubalgebra R H := by
  intro y₁ y₂
  obtain ⟨x₁, rfl⟩ := hπ y₁
  obtain ⟨x₂, rfl⟩ := hπ y₂
  refine ⟨?_, ?_⟩
  · rw [← map_lieBracket, piStar_apply, (hf x₁ x₂).1, map_lieBracket, piStar_apply]
  · rw [← map_lieBracket, piStar_apply, (hf x₁ x₂).2, map_lieBracket, piStar_apply]

/-- The induced algebra homomorphism on $\Gamma^{\mathsf{Lie}}(\mathfrak{g}) \cap
\underline{\mathrm{End}}(\mathfrak{g}) \to \Gamma^{\mathsf{Lie}}(\mathfrak{h})$. -/
noncomputable def piCentroidHom (π : RightLeibnizHom R L H) (hπ : Function.Surjective π) :
    ↥(lieCentroidSubalgebra R L ⊓ invariantEnd R π) →ₐ[R] ↥(lieCentroidSubalgebra R H) where
  toFun φ := ⟨piStar π hπ ⟨φ.1, φ.2.2⟩, piStar_mem_lieCentroidSubalgebra π hπ φ.2.1⟩
  map_one' := Subtype.ext (piStar π hπ).map_one
  map_mul' φ₁ φ₂ := Subtype.ext ((piStar π hπ).map_mul ⟨φ₁.1, φ₁.2.2⟩ ⟨φ₂.1, φ₂.2.2⟩)
  map_zero' := Subtype.ext (piStar π hπ).map_zero
  map_add' φ₁ φ₂ := Subtype.ext ((piStar π hπ).map_add ⟨φ₁.1, φ₁.2.2⟩ ⟨φ₂.1, φ₂.2.2⟩)
  commutes' r := Subtype.ext ((piStar π hπ).commutes r)

@[simp] theorem piCentroidHom_coe_apply (π : RightLeibnizHom R L H)
    (hπ : Function.Surjective π) (φ : ↥(lieCentroidSubalgebra R L ⊓ invariantEnd R π))
    (x : L) :
    ((piCentroidHom π hπ φ : lieCentroidSubalgebra R H) : Module.End R H) (π x) = π (φ.1 x) :=
  piStar_apply π hπ ⟨φ.1, φ.2.2⟩ x

/-- When `homKer π = lieCenter R L`, every element of `lieCentroidSubalgebra R L` leaves
`homKer π` invariant. -/
theorem lieCentroidSubalgebra_le_invariantEnd (π : RightLeibnizHom R L H)
    (hker : homKer π = lieCenter R L) :
    lieCentroidSubalgebra R L ≤ invariantEnd R π := by
  intro φ hφ x hx
  rw [hker] at hx ⊢
  rw [mem_lieCenter_iff]
  intro y
  rw [← (hφ y x).2, mem_lieCenter_iff.mp hx y, map_zero]

theorem lieCentroidSubalgebra_inf_invariantEnd_eq (π : RightLeibnizHom R L H)
    (hker : homKer π = lieCenter R L) :
    lieCentroidSubalgebra R L ⊓ invariantEnd R π = lieCentroidSubalgebra R L :=
  inf_of_le_left (lieCentroidSubalgebra_le_invariantEnd π hker)

/-- If `homKer π ≤ lieCenter R L`, then any `φ ∈ Γ^Lie(L) ∩ invariantEnd R π` in the kernel of
`piStar π hπ` annihilates `γ_2^Lie(L)`. -/
theorem lowerLieCentralSeries_two_le_ker_of_piStar_eq_zero (π : RightLeibnizHom R L H)
    (hπ : Function.Surjective π) (hker : homKer π ≤ lieCenter R L)
    {φ : Module.End R L} (hφ_cent : φ ∈ lieCentroidSubalgebra R L)
    (hφ_inv : φ ∈ invariantEnd R π) (hzero : piStar π hπ ⟨φ, hφ_inv⟩ = 0) :
    ∀ x ∈ lowerLieCentralSeries R L ⊤ 2, φ x = 0 := by
  have hker_mem : lowerLieCentralSeries R L ⊤ 2 ≤ LinearMap.ker φ := by
    rw [lowerLieCentralSeries_two_le_iff]
    intro a b
    have hφa_ker : φ a ∈ homKer π := by
      rw [mem_homKer, ← piStar_apply π hπ ⟨φ, hφ_inv⟩ a, hzero, LinearMap.zero_apply]
    have hφa_center : φ a ∈ lieCenter R L := hker hφa_ker
    rw [LinearMap.mem_ker, (hφ_cent a b).1, mem_lieCenter_iff_left.mp hφa_center b]
  exact fun x hx ↦ LinearMap.mem_ker.mp (hker_mem hx)

/-- Corollary for `piCentroidHom`: elements in its kernel annihilate `γ_2^Lie(L)` when
`homKer π ≤ lieCenter R L`. -/
theorem lowerLieCentralSeries_two_le_ker_of_piCentroidHom_eq_zero (π : RightLeibnizHom R L H)
    (hπ : Function.Surjective π) (hker : homKer π ≤ lieCenter R L)
    (φ : ↥(lieCentroidSubalgebra R L ⊓ invariantEnd R π)) (hzero : piCentroidHom π hπ φ = 0) :
    ∀ x ∈ lowerLieCentralSeries R L ⊤ 2, φ.1 x = 0 :=
  lowerLieCentralSeries_two_le_ker_of_piStar_eq_zero π hπ hker φ.2.1 φ.2.2
    (congrArg Subtype.val hzero)

end SurjectiveDescent

section CommutativityIndecomposabilityAndForms

variable {R : Type u} {L : Type v} [CommRing R] [RightLeibnizRing L] [RightLeibnizAlgebra R L]

/-- Elements of the $\mathsf{Lie}$-centroid commute when applied to elements of
$\gamma_2^{\mathsf{Lie}}(\mathfrak{g})$. -/
theorem lieCentroid_comm_on_lowerLieCentralSeries_two {φ ψ : Module.End R L}
    (hφ : φ ∈ lieCentroidSubalgebra R L) (hψ : ψ ∈ lieCentroidSubalgebra R L)
    {x : L} (hx : x ∈ lowerLieCentralSeries R L ⊤ 2) :
    φ (ψ x) = ψ (φ x) := by
  have hle : lowerLieCentralSeries R L ⊤ 2 ≤ LinearMap.ker (φ.comp ψ - ψ.comp φ) := by
    rw [lowerLieCentralSeries_two_le_iff]
    intro a b
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      (hψ a b).2, (hφ a (ψ b)).1, (hφ a b).1, (hψ (φ a) b).2, sub_self]
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hle hx))

variable (R L)

/-- A right Leibniz algebra is indecomposable if it admits no nontrivial direct sum decomposition
into two-sided ideals. -/
def IsIndecomposable : Prop :=
  ∀ I J : RightLeibnizIdeal R L, IsCompl I.toSubmodule J.toSubmodule → I = ⊥ ∨ J = ⊥

variable {R L}

/-- Every bracket inside the two-sided ideal `γ_2^Lie(L)` vanishes. -/
theorem lowerLieCentralSeriesIdeal_two_bracket_eq_zero
    (x y : lowerLieCentralSeriesIdeal R L ⊤ 2) :
    ⁅x, y⁆ = 0 := by
  apply Subtype.ext
  have hy : (y : L) ∈ lowerLieCentralSeries R L ⊤ 2 := by
    rw [← RightLeibnizIdeal.top_toSubmodule (R := R) (L := L),
      ← lowerLieCentralSeriesIdeal_toSubmodule R L ⊤ 2]
    exact y.2
  exact lowerLieCentralSeries_two_le_rightAnnihilator R L ⊤ hy x.1

/-- The ideal $\gamma_2^{\mathsf{Lie}}(\mathfrak{g})$ is indecomposable if and only if the only
idempotent elements of $\Gamma^{\mathsf{Lie}}(\gamma_2^{\mathsf{Lie}}(\mathfrak{g}))$ are `0` and
`1`. -/
theorem isIndecomposable_lowerLieCentralSeriesIdeal_two_iff :
    IsIndecomposable R (lowerLieCentralSeriesIdeal R L ⊤ 2) ↔
      ∀ φ ∈ lieCentroidSubalgebra R (lowerLieCentralSeriesIdeal R L ⊤ 2),
        IsIdempotentElem φ → φ = 0 ∨ φ = 1 := by
  let A := lowerLieCentralSeriesIdeal R L ⊤ 2
  have hA_zero : ∀ x y : A, ⁅x, y⁆ = 0 := lowerLieCentralSeriesIdeal_two_bracket_eq_zero
  refine ⟨fun hind φ hφ hIdemp ↦ ?_, fun hidemp I J hcomp ↦ ?_⟩
  · let hker_ideal : RightLeibnizIdeal R A :=
      { toSubmodule := LinearMap.ker φ
        lie_mem_left' := fun {h g} _ ↦ by
          change φ ⁅h, g⁆ = 0; rw [hA_zero, map_zero]
        lie_mem_right' := fun {h g} _ ↦ by
          change φ ⁅g, h⁆ = 0; rw [hA_zero, map_zero] }
    let hrange_ideal : RightLeibnizIdeal R A :=
      { toSubmodule := LinearMap.range φ
        lie_mem_left' := fun {h g} _ ↦ by
          change ⁅h, g⁆ ∈ LinearMap.range φ; rw [hA_zero]; exact Submodule.zero_mem _
        lie_mem_right' := fun {h g} _ ↦ by
          change ⁅g, h⁆ ∈ LinearMap.range φ; rw [hA_zero]; exact Submodule.zero_mem _ }
    have hcomp : IsCompl hker_ideal.toSubmodule hrange_ideal.toSubmodule := by
      rw [isCompl_iff, disjoint_iff, codisjoint_iff]
      refine ⟨?_, ?_⟩
      · rw [eq_bot_iff]
        rintro x ⟨hx_ker, hx_rng⟩
        change x ∈ LinearMap.ker φ at hx_ker
        change x ∈ LinearMap.range φ at hx_rng
        obtain ⟨y, hy⟩ := hx_rng
        have h2 : φ (φ y) = φ y := by
          rw [← mul_apply_eq_comp φ φ y, LinearMap.congr_fun hIdemp y]
        rw [Submodule.mem_bot, ← hy, ← h2, hy, LinearMap.mem_ker.mp hx_ker]
      · rw [eq_top_iff]
        intro x _
        have hsub : x - φ x ∈ hker_ideal.toSubmodule := by
          change φ (x - φ x) = 0
          rw [map_sub, ← mul_apply_eq_comp φ φ x, LinearMap.congr_fun hIdemp x, sub_self]
        have hrng : φ x ∈ hrange_ideal.toSubmodule := ⟨x, rfl⟩
        rw [← sub_add_cancel x (φ x)]
        exact Submodule.add_mem _ (Submodule.mem_sup_left hsub) (Submodule.mem_sup_right hrng)
    rcases hind hker_ideal hrange_ideal hcomp with hbot | hbot
    · right
      refine LinearMap.ext fun x ↦ ?_
      have hx : x - φ x ∈ hker_ideal := by
        change φ (x - φ x) = 0
        rw [map_sub, ← mul_apply_eq_comp φ φ x, LinearMap.congr_fun hIdemp x, sub_self]
      rw [hbot, RightLeibnizIdeal.mem_bot, sub_eq_zero] at hx
      exact hx.symm
    · left
      refine LinearMap.ext fun x ↦ ?_
      have hx : φ x ∈ hrange_ideal := ⟨x, rfl⟩
      rw [hbot, RightLeibnizIdeal.mem_bot] at hx
      exact hx
  · let φ : Module.End R A := I.toSubmodule.projection J.toSubmodule hcomp
    have hφ_cent : φ ∈ lieCentroidSubalgebra R A := by
      intro x y
      have hlxy : lieBracket x y = 0 := by simp [lieBracket_def, hA_zero]
      have hlfx : lieBracket (φ x) y = 0 := by simp [lieBracket_def, hA_zero]
      have hlfy : lieBracket x (φ y) = 0 := by simp [lieBracket_def, hA_zero]
      rw [hlxy, map_zero, hlfx, hlfy]; exact ⟨rfl, rfl⟩
    have hφ_idemp : IsIdempotentElem φ := Submodule.isIdempotentElem_projection hcomp
    rcases hidemp φ hφ_cent hφ_idemp with h0 | h1
    · left
      ext x
      refine ⟨fun hx ↦ ?_, fun hx ↦ by rw [RightLeibnizIdeal.mem_bot.mp hx]; exact zero_mem _⟩
      have hproj : φ x = x := Submodule.projection_apply_of_mem_left hcomp hx
      rw [h0, LinearMap.zero_apply] at hproj
      exact RightLeibnizIdeal.mem_bot.mpr hproj.symm
    · right
      ext x
      refine ⟨fun hx ↦ ?_, fun hx ↦ by rw [RightLeibnizIdeal.mem_bot.mp hx]; exact zero_mem _⟩
      have hproj : φ x = 0 := Submodule.projection_apply_of_mem_right hcomp hx
      rw [h1, one_apply_eq_self] at hproj
      exact RightLeibnizIdeal.mem_bot.mpr hproj

/-- A bilinear form `B : L →ₗ[R] L →ₗ[R] R` is $\mathsf{Lie}$-invariant if
`B (lieBracket a c) b + B a (lieBracket b c) = 0` for all `a, b, c : L`. -/
def IsLieInvariantBilinear (B : L →ₗ[R] L →ₗ[R] R) : Prop :=
  ∀ a b c : L, B (lieBracket a c) b + B a (lieBracket b c) = 0

@[simp] theorem isLieInvariantBilinear_iff (B : L →ₗ[R] L →ₗ[R] R) :
    IsLieInvariantBilinear B ↔ ∀ a b c : L, B (lieBracket a c) b + B a (lieBracket b c) = 0 :=
  Iff.rfl

/-- Every $\mathsf{Lie}$-centroid element is symmetric with respect to every
$\mathsf{Lie}$-invariant bilinear form when one argument lies in
$\gamma_2^{\mathsf{Lie}}(\mathfrak{g})$. -/
theorem isLieInvariantBilinear_lieCentroid_left {φ : Module.End R L}
    (hφ : φ ∈ lieCentroidSubalgebra R L) {B : L →ₗ[R] L →ₗ[R] R}
    (hB : IsLieInvariantBilinear B) {x : L} (hx : x ∈ lowerLieCentralSeries R L ⊤ 2) (b : L) :
    B (φ x) b = B x (φ b) := by
  change x ∈ Submodule.span R {w : L | ∃ a ∈ (⊤ : Submodule R L),
    ∃ c ∈ (⊤ : Submodule R L), lieBracket a c = w} at hx
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨a, -, c, -, rfl⟩ := h
    have h1 : B (lieBracket a (φ c)) b = -B a (lieBracket b (φ c)) :=
      eq_neg_of_add_eq_zero_left (hB a b (φ c))
    have h2 : B (lieBracket a c) (φ b) = -B a (lieBracket (φ b) c) :=
      eq_neg_of_add_eq_zero_left (hB a (φ b) c)
    rw [(hφ a c).2, h1, ← (hφ b c).2, (hφ b c).1, h2]
  | zero => simp
  | add _ _ _ _ ha hb => simp [map_add, ha, hb]
  | smul r _ _ ha => simp [map_smul, ha]

end CommutativityIndecomposabilityAndForms

end Papers.arxiv_2107_08210
