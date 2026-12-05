module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ismail Laraiedh and Sergei Silvestrov,
   "Transposed Hom-Poisson and Hom-pre-Lie Poisson algebras and bialgebras", arXiv:2106.03277
   (v1), https://arxiv.org/abs/2106.03277. Original paper copyright © 2021 Ismail Laraiedh
   and Sergei Silvestrov, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.HomAlgebra.Duality
public import Papers.arxiv_2106_03277.MatchedPairs

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Manin Triples and Transposed Hom-Poisson Bialgebras (arXiv:2106.03277 Section 3)

Lean 4 formalization of Section 3 (``, `main.tex`,
lines 973–1122) of Ismail Laraiedh and Sergei Silvestrov, *Transposed Hom-Poisson and Hom-pre-Lie
Poisson algebras and bialgebras* (`arXiv:2106.03277v1`), built over
`PaperLib.Algebra.HomAlgebra.{Coalgebra,Bialgebra,Duality}`.

## Main declarations

- **Invariant bilinear forms, Manin triples, and standard Manin triples (Def 3.1–3.3, Rmk 3.4)**:
  `isInvariantHomBilinForm_iff_apply`, `subalgMul`, `subalgBr`, `subalgAlpha`,
  `subalg_isHomPairHom`, `isTransposedHomPoisson_subalgebra`,
  `stdManinBilinForm_apply_eq`, `stdHomManinTriple_factors`,
  `isHomManinTriple_of_stdHomManinTriple`.
- **Standard Manin triples vs. matched pairs (Thm 3.5 & errata)**:
  `coadjMulFromDual`, `apply_coadjMulFromDual`, `coadjLieFromDual`, `apply_coadjLieFromDual`,
  `isStdHomManinTriple_of_matchedPair_repaired`,
  `IsStdHomManinTriple.eq_coadjBicrossed_from_dual`,
  `isStdHomManinTriple_iff_matchedPair_repaired`,
  `stdHomManinTriple_three_nsmul_zero`,
  `printedAdDual`, `ex35Mul`, `ex35Alpha`,
  `thm35_centroid_counterexample`, `thm35_printed_sign_counterexample`,
  `thm35_nonbijective_counterexample`, `thm35_cond2_counterexample`.
- **Hom-Lie, infinitesimal, and transposed Hom-Poisson bialgebras (Def 3.6–3.8 & errata)**:
  `cobLieWitnessR`, `cobLieWitnessBr`, `cobLieWitnessDelta`,
  `isCoboundaryHomLieBialgebra_witness`, `cobLieWitness_printed_L1076_fails`,
  `cobInfWitnessR`, `cobInfWitnessDelta`, `isCoboundaryInfinitesimalHomBialgebra_witness`,
  `IsPrintedCoalgebraTransposedLeibniz`, `dualNumCoMul`, `dualNumCoBr`,
  `isTransposedHomPoissonCoalgebra_dualNum`, `dualNumCoalgebra_fails_printed_L1098`,
  `IsPrintedTransposedHomPoissonBialgebra`, `sqZeroExtMul`, `sqZeroExtCoBr`,
  `sqZeroExt_zeroBr_fails_repaired_bialg_and_manin`,
  `alphaZero_satisfies_bialg_not_infinitesimal`, `transposedHomPoissonBialgebra_id_implies`.
- **Bialgebra--matched-pair--Manin-triple equivalence (Thm 3.9 & errata)**:
  `thm39_equiv_repaired`, `thm39_charZero_torsion_equiv`,
  `thm39_dualNum_missing_torsion_counterexample`,
  `thm39_witness_charZero`, `thm39_witness_zmod3`.

## Source correspondence

- `main.tex` (`arXiv:2106.03277v1`, lines 973–1122):
  - Def 3.1 (lines 978–985): `LinearMap.IsInvariantHomBilinForm`,
    `isInvariantHomBilinForm_iff_apply`.
  - Def 3.2 (lines 986–1000): `LinearMap.IsHomManinTriple`,
    `isTransposedHomPoisson_subalgebra`.
  - Def 3.3 & Rmk 3.4 (lines 1001–1017): `LinearMap.stdManinBilinForm`,
    `LinearMap.IsStdHomManinTriple`, `stdHomManinTriple_factors`,
    `isHomManinTriple_of_stdHomManinTriple`.
  - Thm 3.5 (lines 1018–1065): `isStdHomManinTriple_of_matchedPair_repaired`,
    `isStdHomManinTriple_iff_matchedPair_repaired`,
    `thm35_centroid_counterexample`, `thm35_printed_sign_counterexample`,
    `thm35_nonbijective_counterexample`, `thm35_cond2_counterexample`.
  - Def 3.6 (lines 1066–1078): `LinearMap.IsHomLieBialgebra`,
    `LinearMap.IsCoboundaryHomLieBialgebra`, `isCoboundaryHomLieBialgebra_witness`,
    `cobLieWitness_printed_L1076_fails`.
  - Def 3.7 (lines 1079–1092): `LinearMap.IsInfinitesimalHomBialgebra`,
    `LinearMap.IsCoboundaryInfinitesimalHomBialgebra`,
    `isCoboundaryInfinitesimalHomBialgebra_witness`.
  - Def 3.8 (lines 1093–1109): `LinearMap.IsTransposedHomPoissonCoalgebra`,
    `LinearMap.IsTransposedHomPoissonBialgebra`,
    `dualNumCoalgebra_fails_printed_L1098`,
    `sqZeroExt_zeroBr_fails_repaired_bialg_and_manin`,
    `alphaZero_satisfies_bialg_not_infinitesimal`,
    `transposedHomPoissonBialgebra_id_implies`.
  - Thm 3.9 (lines 1110–1122): `thm39_equiv_repaired`, `thm39_charZero_torsion_equiv`,
    `thm39_dualNum_missing_torsion_counterexample`,
    `thm39_witness_charZero`, `thm39_witness_zmod3`.

## Formalization Notes

1. **Thm 3.5 (lines 1018–1065)**:
   - The printed proof evaluates `B_d` without `\alpha + \alpha^*` on the third argument; actual
     Hom-invariance requires the centroid identities `\alpha(x \cdot y) = \alpha(x) \cdot y` and
     `\alpha(\{x, y\}) = \{\alpha(x), y\}` on both `A` and `A^*`
     (`thm35_centroid_counterexample`).
   - Line 1026 defines `\langle ad^*(x) u^*, v \rangle = +\langle u^*, \{x, v\} \rangle`, whose
     positive sign gives an anti-representation rather than a Hom-Lie representation; the
     coadjoint action in `IsTransposedHomPoissonMatchedPair` is `-ad^* =
     dualNegTrans (leftAction br)` (`thm35_printed_sign_counterexample`).
   - The `(⇒)` converse claiming the double equals the coadjoint bicrossed product requires
     bijectivity of `\alpha` (`thm35_nonbijective_counterexample`), and equivariance
     (`\eqref{Cond2}`) of the coadjoint actions requires `\alpha^2`-stability
     `(\alpha^2 x) \cdot y = (\alpha x) \cdot y` and `\{\alpha^2 x, y\} = \{\alpha x, y\}` on `A`
     and `A^*` (`thm35_cond2_counterexample`).
2. **Def 3.6 (line 1076)**: Line 1076 prints
   `\delta(\{x,y\}) = (ad_x \otimes \alpha + \alpha \otimes ad_x)\delta(y))r` where
   `\delta(x) = (ad_x \otimes \alpha + \alpha \otimes ad_x)r` is meant
   (`cobLieWitness_printed_L1076_fails`).
3. **Def 3.8 (lines 1098–1107)**: Line 1098 swaps `\Delta` and `\delta` and omits the factor `2`
   (`dualNumCoalgebra_fails_printed_L1098`). Lines 1100–1107 replace `\cdot` by `\circ`, omit
   eight of the ten matched-pair dual equations and all factors of `2`, and assert Hom-Lie /
   infinitesimal Hom-bialgebra laws that only hold for `\alpha = \mathrm{id}`
   (`sqZeroExt_zeroBr_fails_repaired_bialg_and_manin`,
   `alphaZero_satisfies_bialg_not_infinitesimal`).
4. **Thm 3.9 (lines 1110–1122)**: Missing coadjoint representation (`3`-torsion) conditions,
   centroid identities, `ad^*` sign correction, and matched-pair slot order
   (`thm39_dualNum_missing_torsion_counterexample`, `thm39_equiv_repaired`).
-/

@[expose] public section

open LinearMap
open scoped TensorProduct

namespace Papers.arxiv_2106_03277

/-! ### 1. Invariant Bilinear Forms, Manin Triples, and Standard Manin Triples (Def 3.1–3.4) -/

section ManinTripleDefs
variable {K A : Type*} [Field K] [AddCommGroup A] [Module K A]

/-- Pointwise characterization of an invariant bilinear form on `(μ, br, α)`. -/
theorem isInvariantHomBilinForm_iff_apply {μ br : A →ₗ[K] A →ₗ[K] A} {α : Module.End K A}
    {B : LinearMap.BilinForm K A} :
    IsInvariantHomBilinForm μ br α B ↔
      (∀ x y z : A, B (μ x y) (α z) = B (α x) (μ y z)) ∧
        (∀ x y z : A, B (br x y) (α z) = B (α x) (br y z)) := Iff.rfl

/-- Restricted twisting endomorphism on a Hom-subalgebra `H`. -/
def subalgAlpha {μ br : A →ₗ[K] A →ₗ[K] A} {α : Module.End K A} {H : Submodule K A}
    (hH : Submodule.IsHomSubalgebra μ br α H) : Module.End K H :=
  α.restrict hH.1

@[simp, grind =] theorem subalgAlpha_coe {μ br : A →ₗ[K] A →ₗ[K] A} {α : Module.End K A}
    {H : Submodule K A} (hH : Submodule.IsHomSubalgebra μ br α H) (x : H) :
    (subalgAlpha hH x : A) = α x.1 := rfl

/-- Restricted commutative multiplication on a Hom-subalgebra `H`. -/
def subalgMul {μ br : A →ₗ[K] A →ₗ[K] A} {α : Module.End K A} {H : Submodule K A}
    (hH : Submodule.IsHomSubalgebra μ br α H) : H →ₗ[K] H →ₗ[K] H :=
  LinearMap.mk₂ K (fun x y ↦ ⟨μ x.1 y.1, hH.2.1 x.1 x.2 y.1 y.2⟩)
    (fun _ _ _ ↦ by ext; simp)
    (fun _ _ _ ↦ by ext; simp)
    (fun _ _ _ ↦ by ext; simp)
    (fun _ _ _ ↦ by ext; simp)

@[simp, grind =] theorem subalgMul_coe {μ br : A →ₗ[K] A →ₗ[K] A} {α : Module.End K A}
    {H : Submodule K A} (hH : Submodule.IsHomSubalgebra μ br α H) (x y : H) :
    (subalgMul hH x y : A) = μ x.1 y.1 := rfl

/-- Restricted Hom-Lie bracket on a Hom-subalgebra `H`. -/
def subalgBr {μ br : A →ₗ[K] A →ₗ[K] A} {α : Module.End K A} {H : Submodule K A}
    (hH : Submodule.IsHomSubalgebra μ br α H) : H →ₗ[K] H →ₗ[K] H :=
  LinearMap.mk₂ K (fun x y ↦ ⟨br x.1 y.1, hH.2.2 x.1 x.2 y.1 y.2⟩)
    (fun _ _ _ ↦ by ext; simp)
    (fun _ _ _ ↦ by ext; simp)
    (fun _ _ _ ↦ by ext; simp)
    (fun _ _ _ ↦ by ext; simp)

@[simp, grind =] theorem subalgBr_coe {μ br : A →ₗ[K] A →ₗ[K] A} {α : Module.End K A}
    {H : Submodule K A} (hH : Submodule.IsHomSubalgebra μ br α H) (x y : H) :
    (subalgBr hH x y : A) = br x.1 y.1 := rfl

/-- The submodule inclusion `H.subtype` is a Hom-pair morphism from the restricted operations on
`H` into `(μ, br, α)`. -/
theorem subalg_isHomPairHom {μ br : A →ₗ[K] A →ₗ[K] A} {α : Module.End K A}
    {H : Submodule K A} (hH : Submodule.IsHomSubalgebra μ br α H) :
    IsHomPairHom (subalgMul hH) (subalgBr hH) (subalgAlpha hH) μ br α H.subtype :=
  ⟨by ext x; rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Any Hom-subalgebra of a transposed Hom-Poisson algebra inherits a transposed Hom-Poisson
structure (`Def 3.2`). -/
theorem isTransposedHomPoisson_subalgebra {μ br : A →ₗ[K] A →ₗ[K] A} {α : Module.End K A}
    (h : IsTransposedHomPoisson μ br α) {H : Submodule K A}
    (hH : Submodule.IsHomSubalgebra μ br α H) :
    IsTransposedHomPoisson (subalgMul hH) (subalgBr hH) (subalgAlpha hH) := by
  refine ⟨⟨fun x y ↦ Subtype.ext (h.1.comm x.1 y.1),
      fun x y z ↦ Subtype.ext (h.1.assoc x.1 y.1 z.1)⟩,
    ⟨fun x y ↦ Subtype.ext (h.2.1.skew x.1 y.1), fun x y z ↦ Subtype.ext ?_⟩,
    fun x y z ↦ Subtype.ext ?_⟩
  · simpa only [cyclicSum_apply, subalgBr_coe, subalgAlpha_coe, Submodule.coe_add,
      Submodule.coe_zero] using h.2.1.jacobi x.1 y.1 z.1
  · change (2 : ℕ) • μ (α z.1) (br x.1 y.1) = br (μ z.1 x.1) (α y.1) + br (α x.1) (μ z.1 y.1)
    exact h.transposedHomLeibniz x.1 y.1 z.1

/-- Canonical bilinear form `B_d(x + a*, y + b*) = a*(y) + b*(x)` on `A × Module.Dual K A`. -/
theorem stdManinBilinForm_apply_eq (x y : A) (a b : Module.Dual K A) :
    stdManinBilinForm K A (x, a) (y, b) = a y + b x := rfl

/-- Every standard Manin triple induces transposed Hom-Poisson structures on `A` and `A*` and
Hom-subalgebra embeddings of `A` and `A*` into `A × Module.Dual K A` (`Def 3.3`). -/
theorem stdHomManinTriple_factors {μA brA : A →ₗ[K] A →ₗ[K] A}
    {μB brB : Module.Dual K A →ₗ[K] Module.Dual K A →ₗ[K] Module.Dual K A} {α : Module.End K A}
    {μD brD : (A × Module.Dual K A) →ₗ[K] (A × Module.Dual K A) →ₗ[K] (A × Module.Dual K A)}
    (h : IsStdHomManinTriple μA brA μB brB α μD brD) :
    IsTransposedHomPoisson μA brA α ∧
      IsTransposedHomPoisson μB brB (Module.Dual.transpose α) ∧
      Submodule.IsHomSubalgebra μD brD (homSemidirectAlpha α (Module.Dual.transpose α))
        (LinearMap.range (LinearMap.inl K A (Module.Dual K A))) ∧
      Submodule.IsHomSubalgebra μD brD (homSemidirectAlpha α (Module.Dual.transpose α))
        (LinearMap.range (LinearMap.inr K A (Module.Dual K A))) := by
  refine ⟨h.isTransposedHomPoisson_left, h.isTransposedHomPoisson_right, ?_, ?_⟩
  · exact ⟨by rintro _ ⟨x, rfl⟩; exact ⟨α x, h.2.1.map_alpha x⟩,
      by rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩; exact ⟨μA x y, h.2.1.map_mul x y⟩,
      by rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩; exact ⟨brA x y, h.2.1.map_br x y⟩⟩
  · exact ⟨by rintro _ ⟨a, rfl⟩; exact ⟨Module.Dual.transpose α a, h.2.2.1.map_alpha a⟩,
      by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨μB a b, h.2.2.1.map_mul a b⟩,
      by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨brB a b, h.2.2.1.map_br a b⟩⟩

/-- **Remark 3.4**: over any field `K` (arbitrary dimension), every standard Manin triple of
transposed Hom-Poisson algebras is a Manin triple of transposed Hom-Poisson algebras. -/
theorem isHomManinTriple_of_stdHomManinTriple {μA brA : A →ₗ[K] A →ₗ[K] A}
    {μB brB : Module.Dual K A →ₗ[K] Module.Dual K A →ₗ[K] Module.Dual K A} {α : Module.End K A}
    {μD brD : (A × Module.Dual K A) →ₗ[K] (A × Module.Dual K A) →ₗ[K] (A × Module.Dual K A)}
    (h : IsStdHomManinTriple μA brA μB brB α μD brD) :
    IsHomManinTriple μD brD (homSemidirectAlpha α (Module.Dual.transpose α))
      (LinearMap.range (LinearMap.inl K A (Module.Dual K A)))
      (LinearMap.range (LinearMap.inr K A (Module.Dual K A))) (stdManinBilinForm K A) :=
  h.isHomManinTriple_of_injective_eval fun x₁ x₂ hx ↦ by
    rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff K (x₁ - x₂)]
    intro φ; rw [map_sub, sub_eq_zero]; exact LinearMap.congr_fun hx φ

end ManinTripleDefs

/-! ### 2. Theorem 3.5: Standard Manin Triples vs. Matched Pairs and Errata -/

section Theorem35
section ArbitraryDim
variable {K A : Type*} [Field K] [AddCommGroup A] [Module K A]

/-- Printed dual adjoint map `ad^*(x) u^* v = u^* (br x v)` from `main.tex` line 1026 (with
positive sign, giving an anti-representation rather than a Hom-Lie representation). -/
def printedAdDual (br : A →ₗ[K] A →ₗ[K] A) : A →ₗ[K] Module.End K (Module.Dual K A) :=
  Module.Dual.transpose ∘ₗ leftAction br

@[simp, grind =] theorem printedAdDual_apply_apply (br : A →ₗ[K] A →ₗ[K] A) (x : A)
    (u : Module.Dual K A) (v : A) : printedAdDual br x u v = u (br x v) := rfl

private lemma symm_centroid_right {V : Type*} [AddCommGroup V] [Module K V]
    {μ : V →ₗ[K] V →ₗ[K] V} {α : Module.End K V}
    (hcomm : IsSymmMul μ) (hα : ∀ x y : V, α (μ x y) = μ (α x) y) (x y : V) :
    α (μ x y) = μ x (α y) := by
  rw [hcomm.comm x y, hα y x, hcomm.comm (α y) x]

private lemma skew_centroid_right {V : Type*} [AddCommGroup V] [Module K V]
    {br : V →ₗ[K] V →ₗ[K] V} {α : Module.End K V}
    (hskew : IsSkewMul br) (hα : ∀ x y : V, α (br x y) = br (α x) y) (x y : V) :
    α (br x y) = br x (α y) := by
  rw [hskew.skew x y, map_neg, hα y x, hskew.skew (α y) x, neg_neg]

/-- **Repaired Theorem 3.5 (`⇐`, arbitrary dimension)**: if `(A, A*, -dualNegTrans (leftAction μA),
dualNegTrans (leftAction brA), α*, sB, ρB, α)` is a matched pair of transposed Hom-Poisson algebras
with `sB, ρB` dual to `μB, -brB` and `\alpha, \alpha^*` satisfying the centroid identities, then the
bicrossed product makes `A × Module.Dual K A` a standard Manin triple. -/
theorem isStdHomManinTriple_of_matchedPair_repaired
    {μA brA : A →ₗ[K] A →ₗ[K] A}
    {μB brB : Module.Dual K A →ₗ[K] Module.Dual K A →ₗ[K] Module.Dual K A}
    {α : Module.End K A} {sB ρB : Module.Dual K A →ₗ[K] Module.End K A}
    (hA : IsTransposedHomPoisson μA brA α)
    (hB : IsTransposedHomPoisson μB brB (Module.Dual.transpose α))
    (hm : IsTransposedHomPoissonMatchedPair μA brA μB brB α (Module.Dual.transpose α)
      (-dualNegTrans (leftAction μA)) (dualNegTrans (leftAction brA)) sB ρB)
    (hsB : ∀ a b x, b (sB a x) = μB a b x)
    (hρB : ∀ a b x, b (ρB a x) = -brB a b x)
    (hαμA : ∀ x y : A, α (μA x y) = μA (α x) y)
    (hαbrA : ∀ x y : A, α (brA x y) = brA (α x) y)
    (hαμB : ∀ a b : Module.Dual K A,
      Module.Dual.transpose α (μB a b) = μB (Module.Dual.transpose α a) b)
    (hαbrB : ∀ a b : Module.Dual K A,
      Module.Dual.transpose α (brB a b) = brB (Module.Dual.transpose α a) b) :
    IsStdHomManinTriple μA brA μB brB α
      (homBicrossedCommMul μA μB (-dualNegTrans (leftAction μA)) sB)
      (homBicrossedLieBr brA brB (dualNegTrans (leftAction brA)) ρB) := by
  have hαμAR := symm_centroid_right hA.1.isSymmMul hαμA
  have hαbrAR := skew_centroid_right hA.2.1.1 hαbrA
  have hαμBR := symm_centroid_right hB.1.isSymmMul hαμB
  have hαbrBR := skew_centroid_right hB.2.1.1 hαbrB
  refine ⟨hm.isTransposedHomPoisson_bicrossed hA hB,
      ⟨by ext x <;> simp, fun _ _ ↦ by ext <;> simp, fun _ _ ↦ by ext <;> simp⟩,
      ⟨by ext a <;> simp, fun _ _ ↦ by ext <;> simp, fun _ _ ↦ by ext <;> simp⟩,
      ⟨fun ⟨x, a⟩ ⟨y, b⟩ ⟨z, c⟩ ↦ ?_, fun ⟨x, a⟩ ⟨y, b⟩ ⟨z, c⟩ ↦ ?_⟩⟩
  · simp only [stdManinBilinForm_apply, homBicrossedCommMul_apply, homSemidirectAlpha_apply,
      map_add, LinearMap.add_apply, LinearMap.neg_apply, dualNegTrans_apply_apply, neg_neg,
      leftAction_apply]
    rw [hsB, hsB, hsB, hsB]
    have hm_c : (Module.Dual.transpose α c) (μA x y) = c (μA y (α x)) := by
      change c (α (μA x y)) = _; rw [hαμA x y, hA.1.comm (α x) y]
    have hm_a : (Module.Dual.transpose α a) (μA y z) = a (μA y (α z)) := by
      change a (α (μA y z)) = _; rw [hαμAR y z]
    have hm_b : b (μA x (α z)) = b (μA z (α x)) := by
      rw [← hαμAR x z, hA.1.comm x z, hαμAR z x]
    have hm_ab : μB a b (α z) = μB b (Module.Dual.transpose α a) z := by
      change (Module.Dual.transpose α (μB a b)) z = _; rw [hαμB a b, hB.1.comm]
    have hm_bc : μB b (Module.Dual.transpose α c) x = μB b c (α x) := by
      change _ = (Module.Dual.transpose α (μB b c)) x; rw [hαμBR b c]
    have hm_ca : μB a (Module.Dual.transpose α c) y = μB c (Module.Dual.transpose α a) y := by
      rw [hB.1.comm a (Module.Dual.transpose α c), ← hαμBR c a, hαμB c a]
    rw [hm_c, hm_a, hm_b, hm_ab, hm_bc, hm_ca]
    abel
  · simp only [stdManinBilinForm_apply, homBicrossedLieBr_apply, homSemidirectAlpha_apply,
      map_sub, map_add, LinearMap.add_apply, LinearMap.sub_apply, dualNegTrans_apply_apply,
      leftAction_apply]
    rw [hρB, hρB, hρB, hρB]
    have hb_c : (Module.Dual.transpose α c) (brA x y) = -c (brA y (α x)) := by
      change c (α (brA x y)) = _; rw [hαbrA x y, hA.2.1.skew (α x) y, map_neg]
    have hb_a : (Module.Dual.transpose α a) (brA y z) = a (brA y (α z)) := by
      change a (α (brA y z)) = _; rw [hαbrAR y z]
    have hb_b : b (brA x (α z)) = -b (brA z (α x)) := by
      rw [← hαbrAR x z, hA.2.1.skew x z, map_neg, map_neg, hαbrAR z x]
    have hb_ab : brB a b (α z) = -brB b (Module.Dual.transpose α a) z := by
      change (Module.Dual.transpose α (brB a b)) z = _; rw [hαbrB a b, hB.2.1.skew]; rfl
    have hb_bc : brB b (Module.Dual.transpose α c) x = brB b c (α x) := by
      change _ = (Module.Dual.transpose α (brB b c)) x; rw [hαbrBR b c]
    have hb_ca : brB a (Module.Dual.transpose α c) y = -brB c (Module.Dual.transpose α a) y := by
      rw [← hαbrBR a c, hB.2.1.skew a c, map_neg, LinearMap.neg_apply]
      change -(Module.Dual.transpose α (brB c a)) y = _
      rw [hαbrBR c a]
    rw [hb_c, hb_a, hb_b, hb_ab, hb_bc, hb_ca]
    abel

end ArbitraryDim

section FiniteDimThm35
variable {K A : Type*} [Field K] [AddCommGroup A] [Module K A] [FiniteDimensional K A]

/-- Coadjoint multiplication action `-S^*_∘` from `μB : Dual K A →ₗ Dual K A →ₗ Dual K A` to `A`
characterized by `b (coadjMulFromDual μB a x) = μB a b x`. -/
noncomputable def coadjMulFromDual
    (μB : Module.Dual K A →ₗ[K] Module.Dual K A →ₗ[K] Module.Dual K A) :
    Module.Dual K A →ₗ[K] Module.End K A :=
  (Module.evalEquiv K A).symm.conj.toLinearMap ∘ₗ (-dualNegTrans (leftAction μB))

@[simp, grind =] theorem apply_coadjMulFromDual
    (μB : Module.Dual K A →ₗ[K] Module.Dual K A →ₗ[K] Module.Dual K A)
    (a b : Module.Dual K A) (x : A) :
    b (coadjMulFromDual μB a x) = μB a b x := by
  have hev : ∀ Ψ : Module.Dual K (Module.Dual K A),
      b ((Module.evalEquiv K A).symm Ψ) = Ψ b := fun Ψ ↦ by
    have := LinearMap.congr_fun ((Module.evalEquiv K A).apply_symm_apply Ψ) b
    simpa only [Module.evalEquiv_apply, Module.Dual.eval_apply] using this
  simp only [coadjMulFromDual, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.conj_apply, LinearMap.neg_apply, hev, dualNegTrans_apply_apply, neg_neg,
    leftAction_apply]
  rfl

/-- Coadjoint Lie action `-ad^*_{[,]}` from `brB : Dual K A →ₗ Dual K A →ₗ Dual K A` to `A`
characterized by `b (coadjLieFromDual brB a x) = -brB a b x`. -/
noncomputable def coadjLieFromDual
    (brB : Module.Dual K A →ₗ[K] Module.Dual K A →ₗ[K] Module.Dual K A) :
    Module.Dual K A →ₗ[K] Module.End K A :=
  (Module.evalEquiv K A).symm.conj.toLinearMap ∘ₗ dualNegTrans (leftAction brB)

@[simp, grind =] theorem apply_coadjLieFromDual
    (brB : Module.Dual K A →ₗ[K] Module.Dual K A →ₗ[K] Module.Dual K A)
    (a b : Module.Dual K A) (x : A) :
    b (coadjLieFromDual brB a x) = -brB a b x := by
  have hev : ∀ Ψ : Module.Dual K (Module.Dual K A),
      b ((Module.evalEquiv K A).symm Ψ) = Ψ b := fun Ψ ↦ by
    have := LinearMap.congr_fun ((Module.evalEquiv K A).apply_symm_apply Ψ) b
    simpa only [Module.evalEquiv_apply, Module.Dual.eval_apply] using this
  simp only [coadjLieFromDual, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.conj_apply, hev, dualNegTrans_apply_apply, leftAction_apply]
  rfl

/-- Relating `coadjMulFromDual (dualComulMul Δ)` to `coadjDualMulAction Δ`. -/
theorem coadjMulFromDual_dualComulMul (Δ : A →ₗ[K] A ⊗[K] A) :
    coadjMulFromDual (dualComulMul Δ) = coadjDualMulAction Δ := by
  ext a x; apply (Module.evalEquiv K A).injective; ext b
  simp only [Module.evalEquiv_apply, Module.Dual.eval_apply, apply_coadjMulFromDual,
    apply_coadjDualMulAction]

/-- Relating `coadjLieFromDual (dualComulMul δ)` to `coadjDualLieAction δ`. -/
theorem coadjLieFromDual_dualComulMul (δ : A →ₗ[K] A ⊗[K] A) :
    coadjLieFromDual (dualComulMul δ) = coadjDualLieAction δ := by
  ext a x; apply (Module.evalEquiv K A).injective; ext b
  simp only [Module.evalEquiv_apply, Module.Dual.eval_apply, apply_coadjLieFromDual,
    apply_coadjDualLieAction]

/-- **Uniqueness in Theorem 3.5**: when `α` is bijective and satisfies the centroid identities on
`A` and `A*`, any standard Manin triple `(μD, brD)` coincides with the coadjoint bicrossed
product. -/
theorem IsStdHomManinTriple.eq_coadjBicrossed_from_dual
    {μA brA : A →ₗ[K] A →ₗ[K] A}
    {μB brB : Module.Dual K A →ₗ[K] Module.Dual K A →ₗ[K] Module.Dual K A}
    {α : Module.End K A}
    {μD brD : (A × Module.Dual K A) →ₗ[K] (A × Module.Dual K A) →ₗ[K] (A × Module.Dual K A)}
    (h : IsStdHomManinTriple μA brA μB brB α μD brD)
    (hbij : Function.Bijective α)
    (hαμA : ∀ x y : A, α (μA x y) = μA (α x) y)
    (hαbrA : ∀ x y : A, α (brA x y) = brA (α x) y)
    (hαμB : ∀ a b : Module.Dual K A,
      Module.Dual.transpose α (μB a b) = μB (Module.Dual.transpose α a) b)
    (hαbrB : ∀ a b : Module.Dual K A,
      Module.Dual.transpose α (brB a b) = brB (Module.Dual.transpose α a) b) :
    μD = homBicrossedCommMul μA μB (-dualNegTrans (leftAction μA)) (coadjMulFromDual μB) ∧
      brD = homBicrossedLieBr brA brB (dualNegTrans (leftAction brA)) (coadjLieFromDual brB) := by
  have hA := h.isTransposedHomPoisson_left
  have hB := h.isTransposedHomPoisson_right
  have hαμAR := symm_centroid_right hA.1.isSymmMul hαμA
  have hαbrAR := skew_centroid_right hA.2.1.1 hαbrA
  have hαμBR := symm_centroid_right hB.1.isSymmMul hαμB
  have hαbrBR := skew_centroid_right hB.2.1.1 hαbrB
  have hinjEval : Function.Injective (Module.Dual.eval K A) := (Module.evalEquiv K A).injective
  have hmul_xr : ∀ (x : A) (b : Module.Dual K A),
      μD (x, 0) (0, b) = (coadjMulFromDual μB b x, (-dualNegTrans (leftAction μA)) x b) := by
    intro x b; apply Prod.ext
    · apply hbij.1; apply hinjEval; ext c
      have heq := h.2.2.2.mul_apply (x, 0) (0, b) (0, c)
      have hinr := h.2.2.1.map_mul b c; simp only [LinearMap.inr_apply] at hinr
      simp only [stdManinBilinForm_apply, homSemidirectAlpha_apply, Module.Dual.transpose_apply,
        ← hinr, zero_add, map_zero] at heq
      change c (α (μD (x, 0) (0, b)).1) = c (α (coadjMulFromDual μB b x))
      calc c (α (μD (x, 0) (0, b)).1) = (c ∘ₗ α) (μD (x, 0) (0, b)).1 := rfl
        _ = (μB b c) (α x) := heq
        _ = (Module.Dual.transpose α (μB b c)) x := rfl
        _ = (μB b (Module.Dual.transpose α c)) x := by rw [hαμBR b c]
        _ = (Module.Dual.transpose α c) (coadjMulFromDual μB b x) :=
            (apply_coadjMulFromDual _ _ _ _).symm
        _ = c (α (coadjMulFromDual μB b x)) := rfl
    · ext z; obtain ⟨y, rfl⟩ := hbij.2 z
      have heq := h.2.2.2.mul_apply (0, b) (x, 0) (y, 0)
      have hinl := h.2.1.map_mul x y; simp only [LinearMap.inl_apply] at hinl
      rw [h.1.1.comm (0, b) (x, 0)] at heq
      simp only [stdManinBilinForm_apply, homSemidirectAlpha_apply, Module.Dual.transpose_apply,
        ← hinl, map_zero, LinearMap.zero_apply, add_zero] at heq
      rw [heq]; simp only [LinearMap.comp_apply, LinearMap.neg_apply, dualNegTrans_apply_apply,
        neg_neg, leftAction_apply, hαμAR x y]
  have hbr_xr : ∀ (x : A) (b : Module.Dual K A),
      brD (x, 0) (0, b) = (-coadjLieFromDual brB b x, dualNegTrans (leftAction brA) x b) := by
    intro x b; apply Prod.ext
    · apply hbij.1; apply hinjEval; ext c
      have heq := h.2.2.2.br_apply (x, 0) (0, b) (0, c)
      have hinr := h.2.2.1.map_br b c; simp only [LinearMap.inr_apply] at hinr
      simp only [stdManinBilinForm_apply, homSemidirectAlpha_apply, Module.Dual.transpose_apply,
        ← hinr, zero_add, map_zero] at heq
      change c (α (brD (x, 0) (0, b)).1) = c (α (-coadjLieFromDual brB b x))
      calc c (α (brD (x, 0) (0, b)).1) = (c ∘ₗ α) (brD (x, 0) (0, b)).1 := rfl
        _ = (brB b c) (α x) := heq
        _ = (Module.Dual.transpose α (brB b c)) x := rfl
        _ = (brB b (Module.Dual.transpose α c)) x := by rw [hαbrBR b c]
        _ = -((Module.Dual.transpose α c) (coadjLieFromDual brB b x)) := by
            rw [apply_coadjLieFromDual, neg_neg]
        _ = c (α (-coadjLieFromDual brB b x)) := by
            simp only [Module.Dual.transpose_apply, LinearMap.comp_apply, map_neg]
    · ext z; obtain ⟨y, rfl⟩ := hbij.2 z
      have heq := h.2.2.2.br_apply (0, b) (x, 0) (y, 0)
      have hinl := h.2.1.map_br x y; simp only [LinearMap.inl_apply] at hinl
      rw [h.1.2.1.skew (0, b) (x, 0), map_neg, LinearMap.neg_apply] at heq
      simp only [stdManinBilinForm_apply, homSemidirectAlpha_apply, Module.Dual.transpose_apply,
        ← hinl, map_zero, LinearMap.zero_apply, add_zero] at heq
      rw [neg_eq_iff_eq_neg.mp heq]
      simp only [LinearMap.comp_apply, dualNegTrans_apply_apply, leftAction_apply, hαbrAR x y]
  have hsplit : ∀ (u : A) (c : Module.Dual K A), (u, c) = (u, 0) + (0, c) := fun u c ↦ by
    ext <;> simp
  refine ⟨LinearMap.ext fun p₁ ↦ LinearMap.ext fun p₂ ↦ ?_,
      LinearMap.ext fun p₁ ↦ LinearMap.ext fun p₂ ↦ ?_⟩
  · rcases p₁ with ⟨x₁, a₁⟩; rcases p₂ with ⟨x₂, a₂⟩
    rw [hsplit x₁ a₁, hsplit x₂ a₂]; simp only [map_add, LinearMap.add_apply]
    have hl := h.2.1.map_mul x₁ x₂; have hr := h.2.2.1.map_mul a₁ a₂
    simp only [LinearMap.inl_apply, LinearMap.inr_apply] at hl hr
    rw [← hl, ← hr, hmul_xr x₁ a₂, h.1.1.comm (0, a₁) (x₂, 0), hmul_xr x₂ a₁]
    ext <;> simp
  · rcases p₁ with ⟨x₁, a₁⟩; rcases p₂ with ⟨x₂, a₂⟩
    rw [hsplit x₁ a₁, hsplit x₂ a₂]; simp only [map_add, LinearMap.add_apply]
    have hl := h.2.1.map_br x₁ x₂; have hr := h.2.2.1.map_br a₁ a₂
    simp only [LinearMap.inl_apply, LinearMap.inr_apply] at hl hr
    rw [← hl, ← hr, hbr_xr x₁ a₂, h.1.2.1.skew (0, a₁) (x₂, 0), hbr_xr x₂ a₁]
    ext <;> simp

/-- **Repaired Theorem 3.5 (finite-dimensional equivalence)**: for transposed Hom-Poisson algebras
`(A, μA, brA, α)` and `(A*, μB, brB, α*)` with `α` bijective and satisfying the centroid and
`\eqref{Cond2}` (`α²`-stability) identities, `(A × A*, A, A*)` carries a standard Manin triple
structure iff `(A, A*, -dualNegTrans (leftAction μA), dualNegTrans (leftAction brA), α*,
coadjMulFromDual μB, coadjLieFromDual brB, α)` is a matched pair of transposed Hom-Poisson
algebras. -/
theorem isStdHomManinTriple_iff_matchedPair_repaired
    {μA brA : A →ₗ[K] A →ₗ[K] A}
    {μB brB : Module.Dual K A →ₗ[K] Module.Dual K A →ₗ[K] Module.Dual K A}
    {α : Module.End K A} (hA : IsTransposedHomPoisson μA brA α)
    (hB : IsTransposedHomPoisson μB brB (Module.Dual.transpose α))
    (hbij : Function.Bijective α)
    (hαμA : ∀ x y : A, α (μA x y) = μA (α x) y)
    (hαbrA : ∀ x y : A, α (brA x y) = brA (α x) y)
    (hα2μA : ∀ x y : A, μA (α (α x)) y = μA (α x) y)
    (hα2brA : ∀ x y : A, brA (α (α x)) y = brA (α x) y)
    (hαμB : ∀ a b : Module.Dual K A,
      Module.Dual.transpose α (μB a b) = μB (Module.Dual.transpose α a) b)
    (hαbrB : ∀ a b : Module.Dual K A,
      Module.Dual.transpose α (brB a b) = brB (Module.Dual.transpose α a) b)
    (hα2μB : ∀ a b : Module.Dual K A,
      μB (Module.Dual.transpose α (Module.Dual.transpose α a)) b =
        μB (Module.Dual.transpose α a) b)
    (hα2brB : ∀ a b : Module.Dual K A,
      brB (Module.Dual.transpose α (Module.Dual.transpose α a)) b =
        brB (Module.Dual.transpose α a) b) :
    (∃ μD brD, IsStdHomManinTriple μA brA μB brB α μD brD) ↔
      IsTransposedHomPoissonMatchedPair μA brA μB brB α (Module.Dual.transpose α)
        (-dualNegTrans (leftAction μA)) (dualNegTrans (leftAction brA))
        (coadjMulFromDual μB) (coadjLieFromDual brB) := by
  refine ⟨fun ⟨μD, brD, h⟩ ↦ ?_, fun hm ↦
      ⟨_, _, isStdHomManinTriple_of_matchedPair_repaired hA hB hm (apply_coadjMulFromDual μB)
        (apply_coadjLieFromDual brB) hαμA hαbrA hαμB hαbrB⟩⟩
  obtain ⟨hμD, hbrD⟩ :=
    IsStdHomManinTriple.eq_coadjBicrossed_from_dual h hbij hαμA hαbrA hαμB hαbrB
  have h1 := h.1
  rw [hμD, hbrD] at h1
  have hαμAR := symm_centroid_right hA.1.isSymmMul hαμA
  have hαbrAR := skew_centroid_right hA.2.1.1 hαbrA
  have hαμBR := symm_centroid_right hB.1.isSymmMul hαμB
  have hαbrBR := skew_centroid_right hB.2.1.1 hαbrB
  have heqA₁ : ∀ x : A,
      Module.Dual.transpose α ∘ₗ (-dualNegTrans (leftAction μA)) x =
        (-dualNegTrans (leftAction μA)) (α x) ∘ₗ Module.Dual.transpose α := fun x ↦ by
    ext a y
    simp only [LinearMap.comp_apply, Module.Dual.transpose_apply, LinearMap.neg_apply,
      dualNegTrans_apply_apply, neg_neg, leftAction_apply]
    calc a (μA x (α y)) = a (α (μA x y)) := by rw [← hαμAR x y]
      _ = a (μA (α x) y) := by rw [hαμA x y]
      _ = a (μA (α (α x)) y) := by rw [hα2μA x y]
      _ = a (α (μA (α x) y)) := by rw [← hαμA (α x) y]
  have heqA₂ : ∀ x : A,
      Module.Dual.transpose α ∘ₗ dualNegTrans (leftAction brA) x =
        dualNegTrans (leftAction brA) (α x) ∘ₗ Module.Dual.transpose α := fun x ↦ by
    ext a y
    simp only [LinearMap.comp_apply, Module.Dual.transpose_apply,
      dualNegTrans_apply_apply, leftAction_apply]
    calc -a (brA x (α y)) = -a (α (brA x y)) := by rw [← hαbrAR x y]
      _ = -a (brA (α x) y) := by rw [hαbrA x y]
      _ = -a (brA (α (α x)) y) := by rw [hα2brA x y]
      _ = -a (α (brA (α x) y)) := by rw [← hαbrA (α x) y]
  have heqB₁ : ∀ a : Module.Dual K A,
      α ∘ₗ coadjMulFromDual μB a = coadjMulFromDual μB (Module.Dual.transpose α a) ∘ₗ α :=
    fun a ↦ by
      ext x; apply (Module.evalEquiv K A).injective; ext b
      simp only [Module.evalEquiv_apply, Module.Dual.eval_apply, LinearMap.comp_apply]
      calc b (α (coadjMulFromDual μB a x))
          = (Module.Dual.transpose α b) (coadjMulFromDual μB a x) := rfl
        _ = μB a (Module.Dual.transpose α b) x := apply_coadjMulFromDual μB _ _ _
        _ = (Module.Dual.transpose α (μB a b)) x := by rw [← hαμBR a b]
        _ = μB (Module.Dual.transpose α a) b x := by rw [hαμB a b]
        _ = μB (Module.Dual.transpose α (Module.Dual.transpose α a)) b x := by rw [← hα2μB a b]
        _ = (Module.Dual.transpose α (μB (Module.Dual.transpose α a) b)) x := by
            rw [← hαμB (Module.Dual.transpose α a) b]
        _ = μB (Module.Dual.transpose α a) b (α x) := rfl
        _ = b (coadjMulFromDual μB (Module.Dual.transpose α a) (α x)) :=
            (apply_coadjMulFromDual μB _ _ _).symm
  have heqB₂ : ∀ a : Module.Dual K A,
      α ∘ₗ coadjLieFromDual brB a = coadjLieFromDual brB (Module.Dual.transpose α a) ∘ₗ α :=
    fun a ↦ by
      ext x; apply (Module.evalEquiv K A).injective; ext b
      simp only [Module.evalEquiv_apply, Module.Dual.eval_apply, LinearMap.comp_apply]
      calc b (α (coadjLieFromDual brB a x))
          = (Module.Dual.transpose α b) (coadjLieFromDual brB a x) := rfl
        _ = -brB a (Module.Dual.transpose α b) x := apply_coadjLieFromDual brB _ _ _
        _ = -(Module.Dual.transpose α (brB a b)) x := by rw [← hαbrBR a b]
        _ = -brB (Module.Dual.transpose α a) b x := by rw [hαbrB a b]
        _ = -brB (Module.Dual.transpose α (Module.Dual.transpose α a)) b x := by
            rw [← hα2brB a b]
        _ = -(Module.Dual.transpose α (brB (Module.Dual.transpose α a) b)) x := by
            rw [← hαbrB (Module.Dual.transpose α a) b]
        _ = -brB (Module.Dual.transpose α a) b (α x) := rfl
        _ = b (coadjLieFromDual brB (Module.Dual.transpose α a) (α x)) :=
            (apply_coadjLieFromDual brB _ _ _).symm
  exact (isTransposedHomPoisson_homBicrossed_iff hA hB heqA₁ heqA₂ heqB₁ heqB₂).mp h1

/-- Over a characteristic-zero field, any standard Manin triple with surjective `α` and centroidal
`α ⊕ α*` forces `μ (α z) (br x y) = 0` and `br (μ (α x) v) y = 0`. -/
theorem stdHomManinTriple_three_nsmul_zero [CharZero K]
    {μA brA : A →ₗ[K] A →ₗ[K] A}
    {μB brB : Module.Dual K A →ₗ[K] Module.Dual K A →ₗ[K] Module.Dual K A}
    {α : Module.End K A}
    {μD brD : (A × Module.Dual K A) →ₗ[K] (A × Module.Dual K A) →ₗ[K] (A × Module.Dual K A)}
    (h : IsStdHomManinTriple μA brA μB brB α μD brD) (hsurj : Function.Surjective α)
    (hαDμ : ∀ u v : A × Module.Dual K A,
      homSemidirectAlpha α (Module.Dual.transpose α) (μD u v) =
        μD (homSemidirectAlpha α (Module.Dual.transpose α) u) v)
    (hαDbr : ∀ u v : A × Module.Dual K A,
      homSemidirectAlpha α (Module.Dual.transpose α) (brD u v) =
        brD (homSemidirectAlpha α (Module.Dual.transpose α) u) v) :
    (∀ x y z : A, μA (α z) (brA x y) = 0) ∧ (∀ x v y : A, brA (μA (α x) v) y = 0) := by
  let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  have hinj : Function.Injective (Module.Dual.eval K A) := (Module.evalEquiv K A).injective
  have h3 := h.three_nsmul_mul_br_eq_zero hinj hsurj hαDμ hαDbr
  have cancel3 : ∀ w : A, (3 : ℕ) • w = 0 → w = 0 := fun w hw ↦ by
    have hs : (3 : K) • w = 0 := by
      rw [← Nat.cast_ofNat (n := 3) (R := K), Nat.cast_smul_eq_nsmul]; exact hw
    exact (smul_eq_zero.mp hs).resolve_left (by norm_num)
  exact ⟨fun x y z ↦ cancel3 _ (h3.2.1 x y z), fun x v y ↦ cancel3 _ (h3.2.2 x v y)⟩

end FiniteDimThm35

section Thm35Errata

/-- Swap-twisted product `(x, y) ↦ (x₁ y₁, x₀ y₀)` on `Fin 2 → K`. -/
def ex35Mul {R : Type*} [CommRing R] : (Fin 2 → R) →ₗ[R] (Fin 2 → R) →ₗ[R] (Fin 2 → R) :=
  LinearMap.mk₂ R (fun x y i ↦ match i with | 0 => x 1 * y 1 | 1 => x 0 * y 0)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)

@[simp, grind =] theorem ex35Mul_apply {R : Type*} [CommRing R] (x y : Fin 2 → R) (i : Fin 2) :
    ex35Mul (R := R) x y i = match i with | 0 => x 1 * y 1 | 1 => x 0 * y 0 := rfl

/-- Coordinate swap involution `α(x₀, x₁) = (x₁, x₀)` on `Fin 2 → K`. -/
def ex35Alpha {R : Type*} [CommRing R] : Module.End R (Fin 2 → R) :=
  { toFun := fun x i ↦ match i with | 0 => x 1 | 1 => x 0
    map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
    map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }

@[simp, grind =] theorem ex35Alpha_apply {R : Type*} [CommRing R] (x : Fin 2 → R) (i : Fin 2) :
    ex35Alpha (R := R) x i = match i with | 0 => x 1 | 1 => x 0 := rfl

/-- **Erratum 3.5(a) (omitted centroid hypothesis)**: over any field `K`, `(ex35Mul, 0, ex35Alpha)`
is transposed Hom-Poisson with bijective `ex35Alpha`, and `(Fin 2 → K, Dual K (Fin 2 → K),
-dualNegTrans (leftAction ex35Mul), 0, α*, 0, 0, α)` is a genuine transposed Hom-Poisson matched
pair, yet the bicrossed product fails `stdManinBilinForm` invariance (and `IsStdHomManinTriple`).
-/
theorem thm35_centroid_counterexample {K : Type*} [Field K] :
    IsTransposedHomPoisson (ex35Mul (R := K)) 0 ex35Alpha ∧
      Function.Bijective (ex35Alpha (R := K)) ∧
      IsTransposedHomPoissonMatchedPair (ex35Mul (R := K)) 0
        (0 : Module.Dual K (Fin 2 → K) →ₗ[K] Module.Dual K (Fin 2 → K) →ₗ[K]
          Module.Dual K (Fin 2 → K)) 0
        ex35Alpha (Module.Dual.transpose ex35Alpha)
        (-dualNegTrans (leftAction (ex35Mul (R := K)))) 0 0 0 ∧
      ¬ IsStdHomManinTriple (ex35Mul (R := K)) 0
          (0 : Module.Dual K (Fin 2 → K) →ₗ[K] Module.Dual K (Fin 2 → K) →ₗ[K]
            Module.Dual K (Fin 2 → K)) 0 ex35Alpha
          (homBicrossedCommMul (ex35Mul (R := K)) 0 (-dualNegTrans (leftAction (ex35Mul (R := K))))
            0) 0 := by
  have hA : IsTransposedHomPoisson (ex35Mul (R := K)) 0 ex35Alpha := by
    refine ⟨⟨fun x y ↦ ?_, fun x y z ↦ ?_⟩, ⟨fun _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩,
        fun _ _ _ ↦ by simp⟩ <;> ext i <;> fin_cases i <;> simp <;> ring
  have hbij : Function.Bijective (ex35Alpha (R := K)) := by
    refine ⟨fun x y h ↦ ?_, fun y ↦ ?_⟩
    · ext i; fin_cases i
      · exact congrFun h 1
      · exact congrFun h 0
    · refine ⟨fun i ↦ match i with | 0 => y 1 | 1 => y 0, ?_⟩
      ext i; fin_cases i <;> simp
  have hsA : IsHomAssocBimodule (ex35Mul (R := K)) ex35Alpha
      (-dualNegTrans (leftAction (ex35Mul (R := K)))) (Module.Dual.transpose ex35Alpha) := by
    refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩ <;> ext a z <;>
      simp only [LinearMap.comp_apply, LinearMap.neg_apply, dualNegTrans_apply_apply, neg_neg,
        leftAction_apply, Module.Dual.transpose_apply] <;>
      apply congrArg a <;> ext i <;> fin_cases i <;> simp <;> ring
  have hm : IsTransposedHomPoissonMatchedPair (ex35Mul (R := K)) 0 0 0 ex35Alpha
      (Module.Dual.transpose ex35Alpha) (-dualNegTrans (leftAction (ex35Mul (R := K)))) 0 0 0 := by
    refine ⟨⟨hsA, isHomLieRep_zero _ _ _, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩,
      isTransposedHomPoissonRep_zero _ _ _ _,
      ⟨hsA, isHomAssocBimodule_zero _ _ _, fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp,
        fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩,
      isHomLieMatchedPair_zero _ _ _ _,
      fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩
  refine ⟨hA, hbij, hm, fun hstd ↦ ?_⟩
  let e₀ : Fin 2 → K := Pi.single 0 1
  let f₀ : Module.Dual K (Fin 2 → K) := LinearMap.proj 0
  have hinv := hstd.2.2.2.mul_apply (e₀, 0) (e₀, 0) (0, f₀)
  simp only [stdManinBilinForm_apply, homBicrossedCommMul_apply, homSemidirectAlpha_apply,
    Module.Dual.transpose_apply, LinearMap.zero_apply, LinearMap.neg_apply,
    dualNegTrans_apply_apply, neg_neg, leftAction_apply, map_zero, add_zero, zero_add] at hinv
  simp [e₀, f₀] at hinv

/-- Over any characteristic-zero field `K`, the `3`-dimensional untwisted witness on `Fin 3 → K`
forms a standard Manin triple, yet the positive-sign dual adjoint map `printedAdDual` fails
`IsHomLieRep` (and hence fails `IsTransposedHomPoissonMatchedPair`). -/
theorem thm35_printed_sign_counterexample {K : Type*} [Field K] [CharZero K] :
    IsStdHomManinTriple (bialgWitness0Mul K) (bialgWitness0Br K)
        (dualComulMul (bialgWitness0Delta K)) (dualComulMul (bialgWitness0DeltaLie K))
        LinearMap.id
        (homBicrossedCommMul (bialgWitness0Mul K) (dualComulMul (bialgWitness0Delta K))
          (-dualNegTrans (leftAction (bialgWitness0Mul K)))
          (coadjDualMulAction (bialgWitness0Delta K)))
        (homBicrossedLieBr (bialgWitness0Br K) (dualComulMul (bialgWitness0DeltaLie K))
          (dualNegTrans (leftAction (bialgWitness0Br K)))
          (coadjDualLieAction (bialgWitness0DeltaLie K))) ∧
      ¬ IsHomLieRep (bialgWitness0Br K) LinearMap.id (printedAdDual (bialgWitness0Br K))
        (Module.Dual.transpose (LinearMap.id : Module.End K (Fin 3 → K))) := by
  refine ⟨isStdHomManinTriple_bialgWitness0 K, fun hrep ↦ ?_⟩
  have hc := LinearMap.congr_fun
    (hrep.map_br (Pi.single 0 1) (Pi.single 2 1) (LinearMap.proj 2)) (Pi.single 0 1)
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, Module.Dual.transpose_apply,
    LinearMap.id_apply, printedAdDual_apply_apply, bialgWitness0Br_apply, LinearMap.proj_apply,
    Fin.isValue, Pi.single_eq_same, Pi.single_eq_of_ne', ne_eq, Fin.reduceEq,
    not_false_eq_true, mul_one, mul_zero, sub_zero, zero_sub, mul_neg] at hc
  norm_num at hc

/-- **Erratum 3.5(c) (non-bijective `α` uniqueness failure)**: for `α = 0` on `Fin 2 → K` with zero
structures on `A` and `A*`, there exists a standard Manin triple `(μD, 0)` distinct from the
coadjoint bicrossed product `0`. -/
theorem thm35_nonbijective_counterexample {K : Type*} [Field K] :
    ∃ μD : ((Fin 2 → K) × Module.Dual K (Fin 2 → K)) →ₗ[K]
        ((Fin 2 → K) × Module.Dual K (Fin 2 → K)) →ₗ[K]
        ((Fin 2 → K) × Module.Dual K (Fin 2 → K)),
      IsStdHomManinTriple
        (0 : (Fin 2 → K) →ₗ[K] (Fin 2 → K) →ₗ[K] (Fin 2 → K)) 0
        (0 : Module.Dual K (Fin 2 → K) →ₗ[K] Module.Dual K (Fin 2 → K) →ₗ[K]
          Module.Dual K (Fin 2 → K)) 0 0 μD 0 ∧
      μD ≠ homBicrossedCommMul 0 0 (-dualNegTrans (leftAction (0 : (Fin 2 → K) →ₗ[K] _)))
        (coadjMulFromDual 0) := by
  let e₀ : Fin 2 → K := Pi.single 0 1
  let p₀ : Module.Dual K (Fin 2 → K) := LinearMap.proj 0
  let sOff : (Fin 2 → K) →ₗ[K] Module.Dual K (Fin 2 → K) →ₗ[K] Module.Dual K (Fin 2 → K) :=
    LinearMap.mk₂ K (fun x a ↦ (x 0 * a e₀) • p₀)
      (fun x y a ↦ by ext z; simp [add_mul])
      (fun c x a ↦ by ext z; simp [mul_assoc])
      (fun x a b ↦ by ext z; simp; ring)
      (fun c x a ↦ by ext z; simp; ring)
  let μD : ((Fin 2 → K) × Module.Dual K (Fin 2 → K)) →ₗ[K]
      ((Fin 2 → K) × Module.Dual K (Fin 2 → K)) →ₗ[K]
      ((Fin 2 → K) × Module.Dual K (Fin 2 → K)) :=
    homBicrossedCommMul 0 0 sOff 0
  have hα0 : homSemidirectAlpha (0 : Module.End K (Fin 2 → K))
      (Module.Dual.transpose (0 : Module.End K (Fin 2 → K))) = 0 := by
    ext ⟨x, a⟩ <;> simp
  have hTP : IsTransposedHomPoisson μD 0 (homSemidirectAlpha (0 : Module.End K (Fin 2 → K))
      (Module.Dual.transpose 0)) := by
    rw [hα0]
    refine ⟨⟨fun p q ↦ ?_, fun p q r ↦ ?_⟩, ⟨fun _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩,
        fun _ _ _ ↦ by simp⟩
    · apply Prod.ext
      · simp [μD]
      · ext z; simp [μD, sOff, add_comm]
    · ext i <;> simp
  have hinl : IsHomPairHom 0 0 (0 : Module.End K (Fin 2 → K)) μD 0
      (homSemidirectAlpha 0 (Module.Dual.transpose 0)) (LinearMap.inl K _ _) :=
    ⟨by ext <;> simp, fun _ _ ↦ by ext <;> simp [μD], fun _ _ ↦ by ext <;> simp⟩
  have hinr : IsHomPairHom 0 0 (Module.Dual.transpose (0 : Module.End K (Fin 2 → K))) μD 0
      (homSemidirectAlpha 0 (Module.Dual.transpose 0)) (LinearMap.inr K _ _) :=
    ⟨by ext <;> simp, fun _ _ ↦ by ext <;> simp [μD], fun _ _ ↦ by ext <;> simp⟩
  have hinv : IsInvariantHomBilinForm μD 0
      (homSemidirectAlpha (0 : Module.End K (Fin 2 → K)) (Module.Dual.transpose 0))
      (stdManinBilinForm K (Fin 2 → K)) :=
    ⟨fun _ _ _ ↦ by rw [hα0]; simp, fun _ _ _ ↦ by rw [hα0]; simp⟩
  refine ⟨μD, ⟨hTP, hinl, hinr, hinv⟩, fun h ↦ ?_⟩
  have hv := LinearMap.congr_fun (congrArg Prod.snd (LinearMap.congr_fun (LinearMap.congr_fun h
    (e₀, 0)) (0, p₀))) e₀
  simp [μD, sOff, e₀, p₀] at hv

/-- **Erratum 3.5(d) (omitted `\eqref{Cond2}` equivariance in `(⇒)`)**: on `(K, mul, 0, 2 • id)`
and `(K*, 0, 0, (2 • id)*)` over `[CharZero K]`, `α` is bijective and satisfies all centroid
identities, and the coadjoint bicrossed product forms a standard Manin triple, yet
`IsTransposedHomPoissonMatchedPair` fails because `\eqref{Cond2}` fails (`2 ≠ 4`). -/
theorem thm35_cond2_counterexample {K : Type*} [Field K] [CharZero K] :
    let α : Module.End K K := (2 : K) • LinearMap.id
    IsTransposedHomPoisson (LinearMap.mul K K) 0 α ∧
      Function.Bijective α ∧
      (∀ x y : K, α (LinearMap.mul K K x y) = LinearMap.mul K K (α x) y) ∧
      IsStdHomManinTriple (LinearMap.mul K K) 0
        (0 : Module.Dual K K →ₗ[K] Module.Dual K K →ₗ[K] Module.Dual K K) 0 α
        (homBicrossedCommMul (LinearMap.mul K K) 0 (-dualNegTrans (leftAction (LinearMap.mul K K)))
          0) 0 ∧
      ¬ IsTransposedHomPoissonMatchedPair (LinearMap.mul K K) 0 0 0 α (Module.Dual.transpose α)
        (-dualNegTrans (leftAction (LinearMap.mul K K))) 0 0 0 := by
  intro α
  let μD := homBicrossedCommMul (LinearMap.mul K K) 0
    (-dualNegTrans (leftAction (LinearMap.mul K K))) 0
  have hA : IsTransposedHomPoisson (LinearMap.mul K K) 0 α :=
    ⟨⟨fun x y ↦ mul_comm x y, fun x y z ↦ by
        simp [α, LinearMap.smul_apply, LinearMap.id_apply]; ring⟩,
      ⟨fun _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩, fun _ _ _ ↦ by simp⟩
  have hbij : Function.Bijective α :=
    ⟨fun x y h ↦ mul_left_cancel₀ (two_ne_zero (α := K)) (by simpa [α] using h),
      fun y ↦ ⟨(2 : K)⁻¹ * y, by simp [α]⟩⟩
  have hcent : ∀ x y : K, α (LinearMap.mul K K x y) = LinearMap.mul K K (α x) y := fun x y ↦ by
    simp [α]; ring
  have hdualEq (φ : Module.Dual K K) : ∃ k : K, φ = k • LinearMap.id :=
    ⟨φ 1, by apply LinearMap.ext_ring; simp [smul_eq_mul]⟩
  have hid : Module.Dual.transpose (LinearMap.id : Module.End K K) = LinearMap.id := by ext; rfl
  have hTPD : IsTransposedHomPoisson μD 0 (homSemidirectAlpha α (Module.Dual.transpose α)) := by
    refine ⟨⟨fun p q ↦ ?_, fun p q r ↦ ?_⟩, ⟨fun _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩,
        fun _ _ _ ↦ by simp⟩
    · ext
      · simp [μD, mul_comm]
      · simp [μD, add_comm]
    · rcases p with ⟨x, a⟩; rcases q with ⟨y, b⟩; rcases r with ⟨z, c⟩
      obtain ⟨ka, rfl⟩ := hdualEq a; obtain ⟨kb, rfl⟩ := hdualEq b; obtain ⟨kc, rfl⟩ := hdualEq c
      apply Prod.ext
      · simp [μD, α]; ring
      · apply LinearMap.ext_ring; simp [μD, α, hid]; ring
  have hinv : IsInvariantHomBilinForm μD 0 (homSemidirectAlpha α (Module.Dual.transpose α))
      (stdManinBilinForm K K) :=
    ⟨fun ⟨x, a⟩ ⟨y, b⟩ ⟨z, c⟩ ↦ by
        obtain ⟨ka, rfl⟩ := hdualEq a
        obtain ⟨kb, rfl⟩ := hdualEq b
        obtain ⟨kc, rfl⟩ := hdualEq c
        simp [μD, α, stdManinBilinForm_apply, hid]; ring,
      fun _ _ _ ↦ by simp⟩
  have hstd : IsStdHomManinTriple (LinearMap.mul K K) 0 0 0 α μD 0 :=
    ⟨hTPD, ⟨by ext <;> simp, fun _ _ ↦ by ext <;> simp [μD], fun _ _ ↦ by ext <;> simp⟩,
      ⟨by ext <;> simp, fun _ _ ↦ by ext <;> simp [μD], fun _ _ ↦ by ext <;> simp⟩, hinv⟩
  refine ⟨hA, hbij, hcent, hstd, fun hm ↦ ?_⟩
  have hc := LinearMap.congr_fun (LinearMap.congr_fun (hm.1.isHomAssocBimodule.equivariant 1)
    (LinearMap.id : Module.Dual K K)) 1
  simp only [LinearMap.comp_apply, Module.Dual.transpose_apply, LinearMap.neg_apply,
    dualNegTrans_apply_apply, neg_neg, leftAction_apply, LinearMap.mul_apply', LinearMap.id_apply,
    α, LinearMap.smul_apply, smul_eq_mul, mul_one, one_mul] at hc
  norm_num at hc

end Thm35Errata

end Theorem35

/-! ### 3. Hom-Lie, Infinitesimal, and Transposed Hom-Poisson Bialgebras (Def 3.6–3.8) -/

section BialgebrasAndErrata
variable {K : Type*} [Field K]

/-- Coboundary `r = e₁ ⊗ e₂ - e₂ ⊗ e₁` on `Fin 3 → K` for `bialgWitness0Br K`. -/
noncomputable def cobLieWitnessR : (Fin 3 → K) ⊗[K] (Fin 3 → K) :=
  (Pi.single (1 : Fin 3) (1 : K)) ⊗ₜ[K] (Pi.single (2 : Fin 3) (1 : K)) -
    (Pi.single (2 : Fin 3) (1 : K)) ⊗ₜ[K] (Pi.single (1 : Fin 3) (1 : K))

/-- Bracket `{e₀, e₂} = e₂` on `Fin 3 → K`. -/
def cobLieWitnessBr : (Fin 3 → K) →ₗ[K] (Fin 3 → K) →ₗ[K] (Fin 3 → K) :=
  LinearMap.mk₂ K (fun x y i ↦ match i with | 0 => 0 | 1 => 0 | 2 => x 0 * y 2 - x 2 * y 0)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> first | (simp; done) | (simp; ring))
    (fun _ _ _ ↦ by ext i; fin_cases i <;> first | (simp; done) | (simp; ring))
    (fun _ _ _ ↦ by ext i; fin_cases i <;> first | (simp; done) | (simp; ring))
    (fun _ _ _ ↦ by ext i; fin_cases i <;> first | (simp; done) | (simp; ring))

@[simp, grind =] theorem cobLieWitnessBr_apply (x y : Fin 3 → K) (i : Fin 3) :
    cobLieWitnessBr x y i = match i with | 0 => 0 | 1 => 0 | 2 => x 0 * y 2 - x 2 * y 0 := rfl

/-- Coboundary cobracket `δ(x) = (ad_x ⊗ id + id ⊗ ad_x)(r)` on `Fin 3 → K`, which evaluates to
`x 0 • (e₁ ⊗ e₂ - e₂ ⊗ e₁)`. -/
noncomputable def cobLieWitnessDelta : (Fin 3 → K) →ₗ[K] (Fin 3 → K) ⊗[K] (Fin 3 → K) :=
  (LinearMap.proj 0 : (Fin 3 → K) →ₗ[K] K).smulRight cobLieWitnessR

@[simp, grind =] theorem cobLieWitnessDelta_apply (x : Fin 3 → K) :
    cobLieWitnessDelta x = x 0 • (cobLieWitnessR : (Fin 3 → K) ⊗[K] (Fin 3 → K)) := rfl

/-- Positive coboundary Hom-Lie bialgebra witness (`Def 3.6`, repaired formula). -/
theorem isCoboundaryHomLieBialgebra_witness :
    IsCoboundaryHomLieBialgebra (cobLieWitnessBr (K := K)) cobLieWitnessDelta LinearMap.id ∧
      cobLieWitnessDelta (K := K) ≠ 0 := by
  have hbr : IsHomLieBracket (cobLieWitnessBr (K := K)) LinearMap.id := by
    refine ⟨fun x y ↦ ?_, fun x y z ↦ ?_⟩ <;> ext i <;> fin_cases i <;>
      first | (simp; done) | (simp; ring)
  have hco : IsHomCoLie (cobLieWitnessDelta (K := K)) LinearMap.id := by
    rw [← isHomLieBracket_dualComulMul_iff]
    refine ⟨fun a b ↦ LinearMap.ext fun x ↦ ?_, fun a b c ↦ LinearMap.ext fun x ↦ ?_⟩
    · simp [dualComulMul_apply, cobLieWitnessDelta_apply, cobLieWitnessR]; ring
    · simp [dualComulMul_apply, cobLieWitnessDelta_apply, cobLieWitnessR]
  have eval_ad (a b : Module.Dual K (Fin 3 → K)) (u : Fin 3 → K) :
      TensorProduct.dualDistrib K (Fin 3 → K) (Fin 3 → K) (a ⊗ₜ[K] b)
          ((TensorProduct.map (cobLieWitnessBr u) (LinearMap.id (R := K) (M := Fin 3 → K)) +
            TensorProduct.map (LinearMap.id (R := K) (M := Fin 3 → K)) (cobLieWitnessBr u))
              cobLieWitnessR) =
        u 0 * (a (Pi.single 1 1) * b (Pi.single 2 1) -
          a (Pi.single 2 1) * b (Pi.single 1 1)) := by
    have hx : cobLieWitnessBr u (Pi.single 1 1) = 0 ∧
        cobLieWitnessBr u (Pi.single 2 1) = u 0 • Pi.single 2 1 :=
      ⟨by ext i; fin_cases i <;> simp, by ext i; fin_cases i <;> simp⟩
    simp only [LinearMap.add_apply, map_add, map_sub, cobLieWitnessR, TensorProduct.map_tmul,
      LinearMap.id_apply, hx.1, hx.2, TensorProduct.zero_tmul, TensorProduct.tmul_zero,
      TensorProduct.smul_tmul, TensorProduct.tmul_smul, map_smul, TensorProduct.dualDistrib_apply,
      smul_eq_mul]
    ring
  have hcoc : ∀ x y : Fin 3 → K,
      cobLieWitnessDelta (cobLieWitnessBr x y) =
        (TensorProduct.map (cobLieWitnessBr x) (LinearMap.id (R := K) (M := Fin 3 → K)) +
            TensorProduct.map (LinearMap.id (R := K) (M := Fin 3 → K)) (cobLieWitnessBr x))
              (cobLieWitnessDelta y) -
          (TensorProduct.map (cobLieWitnessBr y) (LinearMap.id (R := K) (M := Fin 3 → K)) +
            TensorProduct.map (LinearMap.id (R := K) (M := Fin 3 → K)) (cobLieWitnessBr y))
              (cobLieWitnessDelta x) := by
    intro x y; apply eq_of_dualDistrib_tmul_eq; intro a b
    simp only [cobLieWitnessDelta_apply, map_sub, map_smul,
      smul_eq_mul, eval_ad, cobLieWitnessBr_apply]
    ring
  have hcob : ∀ x : Fin 3 → K, cobLieWitnessDelta x =
      (TensorProduct.map (cobLieWitnessBr x) (LinearMap.id (R := K) (M := Fin 3 → K)) +
        TensorProduct.map (LinearMap.id (R := K) (M := Fin 3 → K)) (cobLieWitnessBr x))
          cobLieWitnessR := by
    intro x; apply eq_of_dualDistrib_tmul_eq; intro a b
    rw [cobLieWitnessDelta_apply, map_smul, smul_eq_mul, eval_ad]
    suffices hR :
        TensorProduct.dualDistrib K (Fin 3 → K) (Fin 3 → K) (a ⊗ₜ[K] b) cobLieWitnessR =
          a (Pi.single 1 1) * b (Pi.single 2 1) - a (Pi.single 2 1) * b (Pi.single 1 1) by
      rw [hR]
    simp [cobLieWitnessR]
  refine ⟨⟨⟨hbr, hco, hcoc⟩, cobLieWitnessR, by simp, hcob⟩, fun h0 ↦ ?_⟩
  have hv := congrArg (TensorProduct.dualDistrib K (Fin 3 → K) (Fin 3 → K)
    ((LinearMap.proj 1 : Module.Dual K (Fin 3 → K)) ⊗ₜ[K] LinearMap.proj 2))
    (LinearMap.congr_fun h0 (Pi.single 0 1))
  simp [cobLieWitnessDelta_apply, cobLieWitnessR] at hv

/-- **Erratum 3.6 (`main.tex` line 1076)**: on the genuine coboundary Hom-Lie bialgebra above,
`δ({e₀, e₂})` is `0`, whereas `(ad_{e₀} ⊗ id + id ⊗ ad_{e₀}) r ≠ 0`, disproving the printed
`δ({x, y})` formula of line 1076. -/
theorem cobLieWitness_printed_L1076_fails :
    cobLieWitnessDelta (cobLieWitnessBr (Pi.single (0 : Fin 3) (1 : K))
        (Pi.single (2 : Fin 3) (1 : K))) ≠
      (TensorProduct.map (cobLieWitnessBr (Pi.single (0 : Fin 3) (1 : K)))
          (LinearMap.id (R := K) (M := Fin 3 → K)) +
        TensorProduct.map (LinearMap.id (R := K) (M := Fin 3 → K))
          (cobLieWitnessBr (Pi.single (0 : Fin 3) (1 : K)))) cobLieWitnessR := by
  intro h
  have hv := congrArg (TensorProduct.dualDistrib K (Fin 3 → K) (Fin 3 → K)
    ((LinearMap.proj 1 : Module.Dual K (Fin 3 → K)) ⊗ₜ[K] LinearMap.proj 2)) h
  simp [cobLieWitnessDelta_apply, cobLieWitnessR] at hv

/-- Coboundary `r = e₀ ⊗ e₁` on `Fin 2 → K` for `dualNumMul K`. -/
noncomputable def cobInfWitnessR : (Fin 2 → K) ⊗[K] (Fin 2 → K) :=
  (Pi.single (0 : Fin 2) (1 : K)) ⊗ₜ[K] (Pi.single (1 : Fin 2) (1 : K))

/-- Coboundary infinitesimal coproduct `Δ(x) = x₁ (e₁ ⊗ e₁)` on `Fin 2 → K`. -/
noncomputable def cobInfWitnessDelta : (Fin 2 → K) →ₗ[K] (Fin 2 → K) ⊗[K] (Fin 2 → K) :=
  (LinearMap.proj 1 : (Fin 2 → K) →ₗ[K] K).smulRight
    ((Pi.single (1 : Fin 2) (1 : K)) ⊗ₜ[K] (Pi.single (1 : Fin 2) (1 : K)))

@[simp, grind =] theorem cobInfWitnessDelta_apply (x : Fin 2 → K) :
    cobInfWitnessDelta x =
      x 1 • ((Pi.single (1 : Fin 2) (1 : K)) ⊗ₜ[K] (Pi.single (1 : Fin 2) (1 : K))) := rfl

/-- Positive coboundary infinitesimal Hom-bialgebra witness (`Def 3.7`, on `dualNumMul K`). -/
theorem isCoboundaryInfinitesimalHomBialgebra_witness :
    IsCoboundaryInfinitesimalHomBialgebra (dualNumMul K) cobInfWitnessDelta LinearMap.id ∧
      cobInfWitnessDelta (K := K) ≠ 0 := by
  have hμ : IsCommHomAssociative (dualNumMul K) LinearMap.id := by
    refine ⟨fun x y ↦ ?_, fun x y z ↦ ?_⟩ <;> ext i <;> fin_cases i <;>
      first | (simp; done) | (simp; ring)
  refine ⟨⟨⟨hμ, ?_, fun x y ↦ ?_⟩, cobInfWitnessR, by simp, fun x ↦ ?_⟩, fun h0 ↦ ?_⟩
  · apply LinearMap.ext; intro x
    simp [cobInfWitnessDelta_apply]
  · apply eq_of_dualDistrib_tmul_eq; intro a b
    have hx : dualNumMul K x (Pi.single 1 1) = x 0 • Pi.single 1 1 := by
      ext i; fin_cases i <;> simp
    have hy : dualNumMul K y (Pi.single 1 1) = y 0 • Pi.single 1 1 := by
      ext i; fin_cases i <;> simp
    simp only [cobInfWitnessDelta_apply, dualNumMul_apply, LinearMap.id_apply, map_add, map_smul,
      TensorProduct.map_tmul, hx, hy, TensorProduct.smul_tmul, TensorProduct.tmul_smul,
      TensorProduct.dualDistrib_apply, smul_eq_mul]
    ring
  · apply eq_of_dualDistrib_tmul_eq; intro a b
    have hx0 : dualNumMul K x (Pi.single 0 1) = x 0 • Pi.single 0 1 + x 1 • Pi.single 1 1 := by
      ext i; fin_cases i <;> simp
    have hx1 : dualNumMul K x (Pi.single 1 1) = x 0 • Pi.single 1 1 := by
      ext i; fin_cases i <;> simp
    simp only [cobInfWitnessDelta_apply, LinearMap.sub_apply, map_sub, map_smul, cobInfWitnessR,
      TensorProduct.map_tmul, LinearMap.id_apply, hx0, hx1, TensorProduct.add_tmul,
      TensorProduct.smul_tmul, TensorProduct.tmul_smul, map_add, TensorProduct.dualDistrib_apply,
      smul_eq_mul]
    ring
  · have hv := congrArg (TensorProduct.dualDistrib K (Fin 2 → K) (Fin 2 → K)
      ((LinearMap.proj 1 : Module.Dual K (Fin 2 → K)) ⊗ₜ[K] LinearMap.proj 1))
      (LinearMap.congr_fun h0 (Pi.single 1 1))
    simp [cobInfWitnessDelta_apply] at hv

/-- Dual-number coalgebra multiplication `Δ(e₀) = e₀ ⊗ e₀`, `Δ(e₁) = e₀ ⊗ e₁ + e₁ ⊗ e₀` on
`Fin 2 → K`, dual to `dualNumMul K`. -/
noncomputable def dualNumCoMul : (Fin 2 → K) →ₗ[K] (Fin 2 → K) ⊗[K] (Fin 2 → K) :=
  (LinearMap.proj 0 : (Fin 2 → K) →ₗ[K] K).smulRight
      ((Pi.single (0 : Fin 2) (1 : K)) ⊗ₜ[K] (Pi.single (0 : Fin 2) (1 : K))) +
    (LinearMap.proj 1 : (Fin 2 → K) →ₗ[K] K).smulRight
      ((Pi.single (0 : Fin 2) (1 : K)) ⊗ₜ[K] (Pi.single (1 : Fin 2) (1 : K)) +
        (Pi.single (1 : Fin 2) (1 : K)) ⊗ₜ[K] (Pi.single (0 : Fin 2) (1 : K)))

@[simp, grind =] theorem dualNumCoMul_apply (x : Fin 2 → K) :
    dualNumCoMul x = x 0 • ((Pi.single (0 : Fin 2) (1 : K)) ⊗ₜ[K]
        (Pi.single (0 : Fin 2) (1 : K))) +
      x 1 • ((Pi.single (0 : Fin 2) (1 : K)) ⊗ₜ[K] (Pi.single (1 : Fin 2) (1 : K)) +
        (Pi.single (1 : Fin 2) (1 : K)) ⊗ₜ[K] (Pi.single (0 : Fin 2) (1 : K))) := rfl

/-- Dual-number cobracket `δ(e₁) = e₀ ⊗ e₁ - e₁ ⊗ e₀` on `Fin 2 → K`, dual to
`dualNumBracket K`. -/
noncomputable def dualNumCoBr : (Fin 2 → K) →ₗ[K] (Fin 2 → K) ⊗[K] (Fin 2 → K) :=
  (LinearMap.proj 1 : (Fin 2 → K) →ₗ[K] K).smulRight
    ((Pi.single (0 : Fin 2) (1 : K)) ⊗ₜ[K] (Pi.single (1 : Fin 2) (1 : K)) -
      (Pi.single (1 : Fin 2) (1 : K)) ⊗ₜ[K] (Pi.single (0 : Fin 2) (1 : K)))

@[simp, grind =] theorem dualNumCoBr_apply (x : Fin 2 → K) :
    dualNumCoBr x = x 1 • ((Pi.single (0 : Fin 2) (1 : K)) ⊗ₜ[K]
      (Pi.single (1 : Fin 2) (1 : K)) - (Pi.single (1 : Fin 2) (1 : K)) ⊗ₜ[K]
      (Pi.single (0 : Fin 2) (1 : K))) := rfl

/-- The dual-number coalgebra `(dualNumCoMul, dualNumCoBr, LinearMap.id)` is a genuine
transposed Hom-Poisson coalgebra on `Fin 2 → K`. -/
theorem isTransposedHomPoissonCoalgebra_dualNum :
    IsTransposedHomPoissonCoalgebra (dualNumCoMul (K := K)) (dualNumCoBr (K := K))
      LinearMap.id := by
  rw [← isTransposedHomPoisson_dualComulMul_iff]
  have hd1 (a b : Module.Dual K (Fin 2 → K)) (x : Fin 2 → K) :
      dualComulMul (dualNumCoMul (K := K)) a b x =
        x 0 * (a (Pi.single 0 1) * b (Pi.single 0 1)) +
          x 1 * (a (Pi.single 0 1) * b (Pi.single 1 1) +
            a (Pi.single 1 1) * b (Pi.single 0 1)) := by
    simp [dualComulMul_apply]; ring
  have hd2 (a b : Module.Dual K (Fin 2 → K)) (x : Fin 2 → K) :
      dualComulMul (dualNumCoBr (K := K)) a b x =
        x 1 * (a (Pi.single 0 1) * b (Pi.single 1 1) -
          a (Pi.single 1 1) * b (Pi.single 0 1)) := by
    simp [dualComulMul_apply]
  have hid : Module.Dual.transpose (LinearMap.id : Module.End K (Fin 2 → K)) = LinearMap.id := by
    ext; rfl
  refine ⟨⟨fun a b ↦ LinearMap.ext fun x ↦ ?_, fun a b c ↦ LinearMap.ext fun x ↦ ?_⟩,
      ⟨fun a b ↦ LinearMap.ext fun x ↦ ?_, fun a b c ↦ LinearMap.ext fun x ↦ ?_⟩,
      fun a b c ↦ LinearMap.ext fun x ↦ ?_⟩
  · simp only [hd1]; ring
  · simp only [hid, LinearMap.id_apply]
    rw [hd1 (dualComulMul dualNumCoMul a b) c x, hd1 a (dualComulMul dualNumCoMul b c) x,
      hd1 a b (Pi.single 0 1), hd1 a b (Pi.single 1 1), hd1 b c (Pi.single 0 1),
      hd1 b c (Pi.single 1 1)]
    simp only [Fin.isValue, Pi.single_eq_same, Pi.single_eq_of_ne', ne_eq, zero_ne_one,
      one_ne_zero, not_false_eq_true, zero_mul, add_zero, zero_add]
    ring
  · simp only [LinearMap.neg_apply, hd2]; ring
  · simp only [cyclicSum_apply, LinearMap.add_apply, LinearMap.zero_apply, hid, LinearMap.id_apply]
    rw [hd2 a (dualComulMul dualNumCoBr b c) x, hd2 b (dualComulMul dualNumCoBr c a) x,
      hd2 c (dualComulMul dualNumCoBr a b) x, hd2 b c (Pi.single 0 1), hd2 b c (Pi.single 1 1),
      hd2 c a (Pi.single 0 1), hd2 c a (Pi.single 1 1), hd2 a b (Pi.single 0 1),
      hd2 a b (Pi.single 1 1)]
    simp only [Fin.isValue, Pi.single_eq_same, Pi.single_eq_of_ne', ne_eq, zero_ne_one,
      not_false_eq_true, mul_zero, zero_mul, sub_zero]
    ring
  · rw [hid]
    simp only [LinearMap.add_apply, LinearMap.id_apply, two_nsmul]
    rw [hd1 c (dualComulMul dualNumCoBr a b) x, hd2 (dualComulMul dualNumCoMul c a) b x,
      hd2 a (dualComulMul dualNumCoMul c b) x, hd2 a b (Pi.single 0 1), hd2 a b (Pi.single 1 1),
      hd1 c a (Pi.single 0 1), hd1 c a (Pi.single 1 1), hd1 c b (Pi.single 0 1),
      hd1 c b (Pi.single 1 1)]
    simp only [Fin.isValue, Pi.single_eq_same, Pi.single_eq_of_ne', ne_eq, zero_ne_one,
      one_ne_zero, not_false_eq_true, mul_zero, zero_mul, add_zero, zero_add]
    ring

/-- Printed coalgebra transposed Leibniz identity from `main.tex` line 1098 (with `Δ` and `δ`
swapped and the factor of `2` omitted). -/
def IsPrintedCoalgebraTransposedLeibniz {A : Type*} [AddCommGroup A] [Module K A]
    (Δ δ : A →ₗ[K] A ⊗[K] A) (α : Module.End K A) : Prop :=
  TensorProduct.map α Δ ∘ₗ δ =
    (TensorProduct.assoc K A A A).toLinearMap ∘ₗ TensorProduct.map δ α ∘ₗ Δ +
      swapLeft12.toLinearMap ∘ₗ TensorProduct.map α δ ∘ₗ Δ

/-- **Erratum 3.8(a) (`main.tex` line 1098)**: `(dualNumCoMul, dualNumCoBr, LinearMap.id)` is a
genuine `IsTransposedHomPoissonCoalgebra` yet fails the printed L1098 identity (`-1 ≠ -2` on
`e₁ ⊗ e₀ ⊗ e₀` at `e₁`) over any field `K` of characteristic `≠ 2`. -/
theorem dualNumCoalgebra_fails_printed_L1098 [CharZero K] :
    IsTransposedHomPoissonCoalgebra (dualNumCoMul (K := K)) (dualNumCoBr (K := K)) LinearMap.id ∧
      ¬ IsPrintedCoalgebraTransposedLeibniz (dualNumCoMul (K := K)) (dualNumCoBr (K := K))
        LinearMap.id := by
  refine ⟨isTransposedHomPoissonCoalgebra_dualNum, fun h ↦ ?_⟩
  let f₀ : Module.Dual K (Fin 2 → K) := LinearMap.proj 0
  let f₁ : Module.Dual K (Fin 2 → K) := LinearMap.proj 1
  let pair : Module.Dual K ((Fin 2 → K) ⊗[K] ((Fin 2 → K) ⊗[K] (Fin 2 → K))) :=
    TensorProduct.dualDistrib K (Fin 2 → K) ((Fin 2 → K) ⊗[K] (Fin 2 → K))
      (f₁ ⊗ₜ[K] TensorProduct.dualDistrib K (Fin 2 → K) (Fin 2 → K) (f₀ ⊗ₜ[K] f₀))
  have hx := congrArg pair (LinearMap.congr_fun h (Pi.single 1 1))
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearEquiv.coe_coe, map_add, pair,
    f₀, f₁, dualNumCoBr_apply, dualNumCoMul_apply, Fin.isValue, Pi.single_eq_same,
    Pi.single_eq_of_ne', ne_eq, one_ne_zero, zero_ne_one, not_false_eq_true, one_smul, zero_smul,
    zero_add, TensorProduct.sub_tmul, TensorProduct.tmul_sub, TensorProduct.map_tmul,
    LinearMap.id_apply, map_sub, TensorProduct.assoc_tmul, swapLeft12_tmul,
    TensorProduct.dualDistrib_apply, LinearMap.proj_apply, add_zero] at hx
  norm_num at hx

/-- Printed bialgebra compatibility predicate from `main.tex` lines 1100–1107 (with `\circ → ·`
and `ad_{α(x)}` parenthesized around the operator sum). -/
def IsPrintedTransposedHomPoissonBialgebra {A : Type*} [AddCommGroup A] [Module K A]
    (μ br : A →ₗ[K] A →ₗ[K] A) (Δ δ : A →ₗ[K] A ⊗[K] A) (α : Module.End K A) : Prop :=
  IsTransposedHomPoisson μ br α ∧ IsTransposedHomPoissonCoalgebra Δ δ α ∧
    IsHomLieBialgebra br δ α ∧ IsInfinitesimalHomBialgebra μ Δ α ∧
    (∀ x y : A, δ (μ x y) =
      TensorProduct.map (μ (α y)) α (δ x) + TensorProduct.map (μ (α x)) α (δ y) -
        TensorProduct.map α (br x) (Δ y) - TensorProduct.map α (br y) (Δ x)) ∧
    (∀ x y : A, Δ (br x y) =
      (TensorProduct.map (br (α x)) α + TensorProduct.map α (br (α x))) (Δ y) +
        (TensorProduct.map (μ (α y)) α - TensorProduct.map α (μ (α y))) (δ x))

/-- Commutative associative square-zero extension `K ⊕ K²` on `Fin 3 → K`: `e₀` is the unit
and `e₁, e₂` multiply to `0`. -/
def sqZeroExtMul : (Fin 3 → K) →ₗ[K] (Fin 3 → K) →ₗ[K] (Fin 3 → K) :=
  LinearMap.mk₂ K
    (fun x y i ↦ match i with
      | 0 => x 0 * y 0
      | 1 => x 0 * y 1 + x 1 * y 0
      | 2 => x 0 * y 2 + x 2 * y 0)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)

@[simp, grind =] theorem sqZeroExtMul_apply (x y : Fin 3 → K) (i : Fin 3) :
    sqZeroExtMul x y i = match i with
      | 0 => x 0 * y 0
      | 1 => x 0 * y 1 + x 1 * y 0
      | 2 => x 0 * y 2 + x 2 * y 0 := rfl

/-- Lie cobracket `δ(x) = x₁ (e₁ ⊗ e₂ - e₂ ⊗ e₁)` on `Fin 3 → K` (dual to `K ⊕ aff(K)`). -/
noncomputable def sqZeroExtCoBr : (Fin 3 → K) →ₗ[K] (Fin 3 → K) ⊗[K] (Fin 3 → K) :=
  (LinearMap.proj 1 : (Fin 3 → K) →ₗ[K] K).smulRight cobLieWitnessR

@[simp, grind =] theorem sqZeroExtCoBr_apply (x : Fin 3 → K) :
    sqZeroExtCoBr x = x 1 • (cobLieWitnessR : (Fin 3 → K) ⊗[K] (Fin 3 → K)) := rfl

/-- **Erratum 3.8(b) (`main.tex` lines 1100–1107)**: `(sqZeroExtMul, 0, 0, sqZeroExtCoBr, id)`
satisfies all printed compatibility laws of Def 3.8, `IsHomLieBialgebra`,
`IsInfinitesimalHomBialgebra`, and both coadjoint representations (`hrepA`, `hrepB`), yet fails
`IsTransposedHomPoissonBialgebra` and fails to form a standard Manin triple. -/
theorem sqZeroExt_zeroBr_fails_repaired_bialg_and_manin [CharZero K] :
    IsPrintedTransposedHomPoissonBialgebra (sqZeroExtMul (K := K)) 0 0
        (sqZeroExtCoBr (K := K)) LinearMap.id ∧
      IsTransposedHomPoissonRep (sqZeroExtMul (K := K)) 0 LinearMap.id
        (-dualNegTrans (leftAction (sqZeroExtMul (K := K)))) (dualNegTrans (leftAction 0))
        (Module.Dual.transpose (LinearMap.id : Module.End K (Fin 3 → K))) ∧
      IsTransposedHomPoissonRep
        (dualComulMul (0 : (Fin 3 → K) →ₗ[K] (Fin 3 → K) ⊗[K] (Fin 3 → K)))
        (dualComulMul (sqZeroExtCoBr (K := K)))
        (Module.Dual.transpose (LinearMap.id : Module.End K (Fin 3 → K)))
        (coadjDualMulAction 0) (coadjDualLieAction (sqZeroExtCoBr (K := K))) LinearMap.id ∧
      ¬ IsTransposedHomPoissonBialgebra (sqZeroExtMul (K := K)) 0 0
        (sqZeroExtCoBr (K := K)) LinearMap.id ∧
      ¬ ∃ μD brD, IsStdHomManinTriple (sqZeroExtMul (K := K)) 0 (dualComulMul 0)
        (dualComulMul (sqZeroExtCoBr (K := K))) LinearMap.id μD brD := by
  let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  have hA : IsTransposedHomPoisson (sqZeroExtMul (K := K)) 0 LinearMap.id := by
    refine ⟨⟨fun x y ↦ ?_, fun x y z ↦ ?_⟩, ⟨fun _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩,
        fun _ _ _ ↦ by simp⟩ <;> ext i <;> fin_cases i <;> simp <;> ring
  have hC : IsTransposedHomPoissonCoalgebra (0 : (Fin 3 → K) →ₗ[K] _)
      (sqZeroExtCoBr (K := K)) LinearMap.id := by
    rw [← isTransposedHomPoisson_dualComulMul_iff]
    have h0 : dualComulMul (0 : (Fin 3 → K) →ₗ[K] (Fin 3 → K) ⊗[K] (Fin 3 → K)) = 0 := by
      ext; simp
    have hd : ∀ (a b : Module.Dual K (Fin 3 → K)) (x : Fin 3 → K),
        dualComulMul (sqZeroExtCoBr (K := K)) a b x =
          x 1 * (a (Pi.single 1 1) * b (Pi.single 2 1) -
            a (Pi.single 2 1) * b (Pi.single 1 1)) := fun a b x ↦ by
      simp [dualComulMul_apply, cobLieWitnessR]
    have hid : Module.Dual.transpose (LinearMap.id : Module.End K (Fin 3 → K)) = LinearMap.id := by
      ext; rfl
    refine ⟨⟨fun _ _ ↦ by rw [h0]; simp, fun _ _ _ ↦ by rw [h0]; simp⟩,
        ⟨fun a b ↦ LinearMap.ext fun x ↦ ?_, fun a b c ↦ LinearMap.ext fun x ↦ ?_⟩,
        fun _ _ _ ↦ by rw [h0]; simp⟩
    · simp only [LinearMap.neg_apply, hd]; ring
    · simp only [cyclicSum_apply, LinearMap.add_apply, LinearMap.zero_apply, hid,
        LinearMap.id_apply]
      rw [hd a (dualComulMul sqZeroExtCoBr b c) x, hd b c (Pi.single 1 1), hd b c (Pi.single 2 1),
        hd b (dualComulMul sqZeroExtCoBr c a) x, hd c a (Pi.single 1 1), hd c a (Pi.single 2 1),
        hd c (dualComulMul sqZeroExtCoBr a b) x, hd a b (Pi.single 1 1), hd a b (Pi.single 2 1)]
      simp only [Fin.isValue, Pi.single_eq_same, Pi.single_eq_of_ne', ne_eq,
        Fin.reduceEq, not_false_eq_true, mul_zero, zero_mul]
      ring
  have hprinted : IsPrintedTransposedHomPoissonBialgebra (sqZeroExtMul (K := K)) 0 0
      (sqZeroExtCoBr (K := K)) LinearMap.id := by
    refine ⟨hA, hC, ⟨hA.2.1, hC.2.2.1, fun _ _ ↦ by simp⟩,
        isInfinitesimalHomBialgebra_zero hA.1, fun x y ↦ ?_, fun x y ↦ ?_⟩
    · apply eq_of_dualDistrib_tmul_eq; intro a b
      have hm1 (u : Fin 3 → K) : sqZeroExtMul u (Pi.single 1 1) = u 0 • Pi.single 1 1 := by
        ext i; fin_cases i <;> simp
      have hm2 (u : Fin 3 → K) : sqZeroExtMul u (Pi.single 2 1) = u 0 • Pi.single 2 1 := by
        ext i; fin_cases i <;> simp
      simp only [sqZeroExtCoBr_apply, sqZeroExtMul_apply, LinearMap.id_apply, map_add, map_sub,
        map_smul, cobLieWitnessR, TensorProduct.map_tmul, hm1, hm2, TensorProduct.smul_tmul,
        TensorProduct.tmul_smul, TensorProduct.dualDistrib_apply, smul_eq_mul,
        LinearMap.zero_apply, map_zero, sub_zero]
      ring
    · apply eq_of_dualDistrib_tmul_eq; intro a b
      have hm1 : sqZeroExtMul y (Pi.single 1 1) = y 0 • Pi.single 1 1 := by
        ext i; fin_cases i <;> simp
      have hm2 : sqZeroExtMul y (Pi.single 2 1) = y 0 • Pi.single 2 1 := by
        ext i; fin_cases i <;> simp
      simp only [LinearMap.zero_apply, map_zero, LinearMap.sub_apply, zero_add, LinearMap.id_apply,
        sqZeroExtCoBr_apply, cobLieWitnessR, map_smul, map_sub, TensorProduct.map_tmul, hm1, hm2,
        TensorProduct.smul_tmul, TensorProduct.tmul_smul, TensorProduct.dualDistrib_apply,
        smul_eq_mul]
      ring
  have hrepA : IsTransposedHomPoissonRep (sqZeroExtMul (K := K)) 0 LinearMap.id
      (-dualNegTrans (leftAction (sqZeroExtMul (K := K)))) (dualNegTrans (leftAction 0))
      (Module.Dual.transpose (LinearMap.id : Module.End K (Fin 3 → K))) := by
    rw [isTransposedHomPoissonRep_coadj_id_iff hA (Module.evalEquiv K (Fin 3 → K)).injective]
    exact ⟨fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩
  have hrepB : IsTransposedHomPoissonRep (dualComulMul (0 : (Fin 3 → K) →ₗ[K] _))
      (dualComulMul (sqZeroExtCoBr (K := K)))
      (Module.Dual.transpose (LinearMap.id : Module.End K (Fin 3 → K)))
      (coadjDualMulAction 0) (coadjDualLieAction (sqZeroExtCoBr (K := K))) LinearMap.id := by
    rw [isTransposedHomPoissonRep_coadjDual_id_iff hC]
    have h0 : dualComulMul (0 : (Fin 3 → K) →ₗ[K] (Fin 3 → K) ⊗[K] (Fin 3 → K)) = 0 := by
      ext; simp
    exact ⟨fun _ _ _ ↦ by simp [h0], fun _ _ _ ↦ by simp [h0]⟩
  have hnB : ¬ IsTransposedHomPoissonBialgebra (sqZeroExtMul (K := K)) 0 0
      (sqZeroExtCoBr (K := K)) LinearMap.id := by
    intro hb
    have h7 := hb.2.2.2.2.2.2.2.2.1 (Pi.single 1 1) (Pi.single 0 1)
    have hv := congrArg (TensorProduct.dualDistrib K (Fin 3 → K) (Fin 3 → K)
      ((LinearMap.proj 1 : Module.Dual K (Fin 3 → K)) ⊗ₜ[K] LinearMap.proj 2)) h7
    simp only [two_nsmul, LinearMap.id_apply, sqZeroExtMul_apply, Fin.isValue,
      Pi.single_eq_of_ne', ne_eq, one_ne_zero, zero_ne_one, not_false_eq_true, mul_zero,
      Pi.single_eq_same, mul_one, zero_add, sqZeroExtCoBr_apply, cobLieWitnessR, map_smul,
      map_sub, map_add, TensorProduct.dualDistrib_apply, LinearMap.proj_apply, mul_sub, one_mul,
      zero_smul, smul_eq_mul, add_zero, LinearMap.zero_apply, map_zero] at hv
    norm_num at hv
  refine ⟨hprinted, hrepA, hrepB, hnB, fun ⟨μD, brD, hstd⟩ ↦ hnB ?_⟩
  rw [← isStdHomManinTriple_coadjBicrossed_iff hA hC hrepA hrepB (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (by ext; simp) (by ext; simp)]
  have hbij : Function.Bijective (LinearMap.id : Module.End K (Fin 3 → K)) := Function.bijective_id
  obtain ⟨hμD, hbrD⟩ := hstd.eq_coadjBicrossed hbij hC.1 hC.2.2.1.1 (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (by ext; simp) (by ext; simp)
  rwa [← hμD, ← hbrD]

/-- **Erratum 3.8(b) (`α ≠ id` separation)**: when `α = 0`, `IsTransposedHomPoissonBialgebra` holds
for `(dualNumMul K, 0, Δ_e1, 0, 0)` where `Δ_e1(x) = x₀ (e₁ ⊗ e₁)`, whereas
`IsInfinitesimalHomBialgebra` fails because `Δ_e1(e₀ · e₀) = e₁ ⊗ e₁ ≠ 0`. -/
theorem alphaZero_satisfies_bialg_not_infinitesimal :
    let Δ : (Fin 2 → K) →ₗ[K] (Fin 2 → K) ⊗[K] (Fin 2 → K) :=
      (LinearMap.proj 0 : (Fin 2 → K) →ₗ[K] K).smulRight
        ((Pi.single (1 : Fin 2) (1 : K)) ⊗ₜ[K] (Pi.single (1 : Fin 2) (1 : K)))
    IsTransposedHomPoissonBialgebra (dualNumMul K) 0 Δ 0 0 ∧
      ¬ IsInfinitesimalHomBialgebra (dualNumMul K) Δ 0 := by
  intro Δ
  have hA : IsTransposedHomPoisson (dualNumMul K) 0 0 :=
    ⟨⟨fun x y ↦ by ext i; fin_cases i <;> first | (simp; done) | (simp; ring),
        fun _ _ _ ↦ by simp⟩,
      ⟨fun _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩, fun _ _ _ ↦ by simp⟩
  have hco : IsTransposedHomPoissonCoalgebra Δ 0 0 :=
    ⟨LinearMap.ext fun x ↦ by simp [Δ], LinearMap.ext fun x ↦ by simp [Δ],
      isHomCoLie_zero 0, LinearMap.ext fun x ↦ by simp [Δ]⟩
  refine ⟨⟨hA, hco, fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp,
      fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp,
      fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩, fun hi ↦ ?_⟩
  have h0 := hi.2.2 (Pi.single 0 1) (Pi.single 0 1)
  have hv := congrArg (TensorProduct.dualDistrib K (Fin 2 → K) (Fin 2 → K)
    ((LinearMap.proj 1 : Module.Dual K (Fin 2 → K)) ⊗ₜ[K] LinearMap.proj 1)) h0
  simp [Δ] at hv

/-- At `α = LinearMap.id`, every transposed Hom-Poisson bialgebra yields both a Hom-Lie bialgebra
and an infinitesimal Hom-bialgebra. -/
theorem transposedHomPoissonBialgebra_id_implies {A : Type*} [AddCommGroup A] [Module K A]
    {μ br : A →ₗ[K] A →ₗ[K] A} {Δ δ : A →ₗ[K] A ⊗[K] A}
    (h : IsTransposedHomPoissonBialgebra μ br Δ δ LinearMap.id) :
    IsHomLieBialgebra br δ LinearMap.id ∧ IsInfinitesimalHomBialgebra μ Δ LinearMap.id :=
  ⟨h.isHomLieBialgebra_id, h.isInfinitesimalHomBialgebra_id⟩

end BialgebrasAndErrata

/-! ### 4. Theorem 3.9: Equivalence of Bialgebras, Matched Pairs, and Standard Manin Triples -/

section Theorem39
section Equivalence
variable {K A : Type*} [Field K] [AddCommGroup A] [Module K A] [FiniteDimensional K A]

/-- **Repaired Theorem 3.9 (equivalence of `(1)`, `(2)`, `(3)`)**: over `[FiniteDimensional K A]`,
given a transposed Hom-Poisson algebra `(μ, br, α)` and dual algebra `(dualComulMul Δ,
dualComulMul δ, α*)`, under the coadjoint representation hypotheses `(hrepA, hrepB)` and centroid
identities `(hαμ, hαbr, hαΔ, hαδ)` (plus `Function.Bijective α` for the `(3) ⇒ (1)/(2)`
uniqueness converse), the following are equivalent:
1. `(μ, br, Δ, δ, α)` is a transposed Hom-Poisson bialgebra;
2. `(A, A*, -dualNegTrans (leftAction μ), dualNegTrans (leftAction br), α*, coadjDualMulAction Δ,
   coadjDualLieAction δ, α)` is a matched pair of transposed Hom-Poisson algebras;
3. the coadjoint bicrossed product makes `(A × A*, A, A*, α ⊕ α*)` a standard Manin triple (and
   when `α` is bijective, any standard Manin triple `(μD, brD)` coincides with it). -/
theorem thm39_equiv_repaired {μ br : A →ₗ[K] A →ₗ[K] A} {Δ δ : A →ₗ[K] A ⊗[K] A}
    {α : Module.End K A}
    (hA : IsTransposedHomPoisson μ br α)
    (hB : IsTransposedHomPoisson (dualComulMul Δ) (dualComulMul δ) (Module.Dual.transpose α))
    (hbij : Function.Bijective α)
    (hrepA : IsTransposedHomPoissonRep μ br α (-dualNegTrans (leftAction μ))
      (dualNegTrans (leftAction br)) (Module.Dual.transpose α))
    (hrepB : IsTransposedHomPoissonRep (dualComulMul Δ) (dualComulMul δ)
      (Module.Dual.transpose α) (coadjDualMulAction Δ) (coadjDualLieAction δ) α)
    (hαμ : ∀ x y : A, α (μ x y) = μ (α x) y)
    (hαbr : ∀ x y : A, α (br x y) = br (α x) y)
    (hαΔ : TensorProduct.map α LinearMap.id ∘ₗ Δ = Δ ∘ₗ α)
    (hαδ : TensorProduct.map α LinearMap.id ∘ₗ δ = δ ∘ₗ α) :
    (IsTransposedHomPoissonBialgebra μ br Δ δ α ↔
        IsTransposedHomPoissonMatchedPair μ br (dualComulMul Δ) (dualComulMul δ) α
          (Module.Dual.transpose α) (-dualNegTrans (leftAction μ)) (dualNegTrans (leftAction br))
          (coadjDualMulAction Δ) (coadjDualLieAction δ)) ∧
      (IsTransposedHomPoissonMatchedPair μ br (dualComulMul Δ) (dualComulMul δ) α
          (Module.Dual.transpose α) (-dualNegTrans (leftAction μ)) (dualNegTrans (leftAction br))
          (coadjDualMulAction Δ) (coadjDualLieAction δ) ↔
        ∃ μD brD, IsStdHomManinTriple μ br (dualComulMul Δ) (dualComulMul δ) α μD brD) := by
  have hC := (isTransposedHomPoisson_dualComulMul_iff Δ δ α).mp hB
  have h12 := isTransposedHomPoissonBialgebra_iff_isTransposedHomPoissonMatchedPair_coadj
    hA hC hrepA hrepB
  have h13 := isStdHomManinTriple_coadjBicrossed_iff hA hC hrepA hrepB hαμ hαbr hαΔ hαδ
  refine ⟨h12, ⟨fun hm ↦ ⟨_, _, h13.mpr (h12.mpr hm)⟩, fun ⟨μD, brD, hstd⟩ ↦ ?_⟩⟩
  obtain ⟨hμD, hbrD⟩ := hstd.eq_coadjBicrossed hbij hC.1 hC.2.2.1.1 hαμ hαbr hαΔ hαδ
  rw [hμD, hbrD] at hstd
  exact h12.mp (h13.mp hstd)

/-- **Characteristic-zero 3-torsion criterion for `hrepA` and `hrepB`**: under centroid and
`α²`-stability conditions in characteristic `0`, the coadjoint representation hypotheses of Theorem
3.9 hold if and only if the four `3`-torsion equations hold on `A` and `A*`. -/
theorem thm39_charZero_torsion_equiv [CharZero K] {μ br : A →ₗ[K] A →ₗ[K] A}
    {Δ δ : A →ₗ[K] A ⊗[K] A} {α : Module.End K A}
    (hA : IsTransposedHomPoisson μ br α) (hC : IsTransposedHomPoissonCoalgebra Δ δ α)
    (hαμ : ∀ x y : A, α (μ x y) = μ (α x) y)
    (hαbr : ∀ x y : A, α (br x y) = br (α x) y)
    (hα2μ : ∀ x y : A, μ (α (α x)) y = μ (α x) y)
    (hα2br : ∀ x y : A, br (α (α x)) y = br (α x) y)
    (hαΔ : TensorProduct.map α LinearMap.id ∘ₗ Δ = Δ ∘ₗ α)
    (hαδ : TensorProduct.map α LinearMap.id ∘ₗ δ = δ ∘ₗ α)
    (hα2Δ : TensorProduct.map (α ∘ₗ α) LinearMap.id ∘ₗ Δ = TensorProduct.map α LinearMap.id ∘ₗ Δ)
    (hα2δ : TensorProduct.map (α ∘ₗ α) LinearMap.id ∘ₗ δ = TensorProduct.map α LinearMap.id ∘ₗ δ) :
    (IsTransposedHomPoissonRep μ br α (-dualNegTrans (leftAction μ))
          (dualNegTrans (leftAction br)) (Module.Dual.transpose α) ∧
        IsTransposedHomPoissonRep (dualComulMul Δ) (dualComulMul δ) (Module.Dual.transpose α)
          (coadjDualMulAction Δ) (coadjDualLieAction δ) α) ↔
      ((∀ x y z : A, μ (α z) (br x y) = 0) ∧ (∀ x y z : A, br (μ (α x) y) z = 0) ∧
        (∀ a b c : Module.Dual K A,
          dualComulMul Δ (Module.Dual.transpose α c) (dualComulMul δ a b) = 0) ∧
        (∀ a b c : Module.Dual K A,
          dualComulMul δ (dualComulMul Δ (Module.Dual.transpose α a) b) c = 0)) := by
  let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  have hinj : Function.Injective (Module.Dual.eval K A) := (Module.evalEquiv K A).injective
  have hcA := isTransposedHomPoissonRep_coadj_iff hA hinj hαμ hαbr hα2μ hα2br
  have hcB := isTransposedHomPoissonRep_coadjDual_iff hC hαΔ hαδ hα2Δ hα2δ
  have cancel3A : ∀ w : A, (3 : ℕ) • w = 0 ↔ w = 0 := fun w ↦
    ⟨fun hw ↦ by
      have hs : (3 : K) • w = 0 := by
        rw [← Nat.cast_ofNat (n := 3) (R := K), Nat.cast_smul_eq_nsmul]; exact hw
      exact (smul_eq_zero.mp hs).resolve_left (by norm_num), fun hw ↦ by rw [hw, smul_zero]⟩
  have cancel3B : ∀ φ : Module.Dual K A, (3 : ℕ) • φ = 0 ↔ φ = 0 := fun φ ↦
    ⟨fun hw ↦ by
      have hs : (3 : K) • φ = 0 := by
        rw [← Nat.cast_ofNat (n := 3) (R := K), Nat.cast_smul_eq_nsmul]; exact hw
      exact (smul_eq_zero.mp hs).resolve_left (by norm_num), fun hw ↦ by rw [hw, smul_zero]⟩
  rw [hcA, hcB]
  simp only [cancel3A, cancel3B, and_assoc]

end Equivalence

section Thm39WitnessesAndErrata

/-- **Erratum 3.9 (`3`-torsion counterexample)**: over any characteristic-0 field `K`,
`(dualNumMul K, dualNumBracket K, 0, 0, LinearMap.id)` is a genuine transposed Hom-Poisson
bialgebra inducing `(0, 0, id)` on `(Fin 2 → K)*`, yet BOTH `(2)` (coadjoint matched pair) and
`(3)` (existence of any standard Manin triple) FAIL because `3 • μ e₀ {e₀, e₁} = 3 e₁ ≠ 0`. -/
theorem thm39_dualNum_missing_torsion_counterexample {K : Type*} [Field K] [CharZero K] :
    IsTransposedHomPoissonBialgebra (dualNumMul K) (dualNumBracket K) 0 0 LinearMap.id ∧
      IsTransposedHomPoisson (dualComulMul (0 : (Fin 2 → K) →ₗ[K] _))
        (dualComulMul (0 : (Fin 2 → K) →ₗ[K] _)) (Module.Dual.transpose LinearMap.id) ∧
      ¬ IsTransposedHomPoissonMatchedPair (dualNumMul K) (dualNumBracket K)
        (dualComulMul 0) (dualComulMul 0) LinearMap.id (Module.Dual.transpose LinearMap.id)
        (-dualNegTrans (leftAction (dualNumMul K))) (dualNegTrans (leftAction (dualNumBracket K)))
        (coadjDualMulAction 0) (coadjDualLieAction 0) ∧
      ¬ ∃ μD brD, IsStdHomManinTriple (dualNumMul K) (dualNumBracket K)
        (dualComulMul 0) (dualComulMul 0) LinearMap.id μD brD := by
  let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  have hμ : IsCommHomAssociative (dualNumMul K) LinearMap.id := by
    refine ⟨fun x y ↦ ?_, fun x y z ↦ ?_⟩ <;> ext i <;> fin_cases i <;>
      first | (simp; done) | (simp; ring)
  have hD : IsHomDerivation (dualNumMul K) LinearMap.id (dualNumDeriv K) :=
    ⟨rfl, fun x y ↦ by ext i; fin_cases i <;> first | (simp; done) | (simp; ring)⟩
  have hA : IsTransposedHomPoisson (dualNumMul K) (dualNumBracket K) LinearMap.id :=
    hμ.isTransposedHomPoisson_homWronskianBracket hD
  have h0B : IsTransposedHomPoisson (dualComulMul (0 : (Fin 2 → K) →ₗ[K] _))
      (dualComulMul (0 : (Fin 2 → K) →ₗ[K] _)) (Module.Dual.transpose LinearMap.id) :=
    (isTransposedHomPoisson_dualComulMul_iff 0 0 LinearMap.id).mpr
      (isTransposedHomPoissonCoalgebra_zero LinearMap.id)
  have hne : (3 : ℕ) • dualNumMul K (Pi.single 0 1)
      (dualNumBracket K (Pi.single 0 1) (Pi.single 1 1)) ≠ 0 := by
    intro h0
    have hv := congrFun h0 1
    simp only [Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat, dualNumMul_apply,
      dualNumBracket_apply, Fin.isValue, Pi.single_eq_same, Pi.single_eq_of_ne', ne_eq,
      zero_ne_one, one_ne_zero, not_false_eq_true, mul_zero, mul_one, sub_zero, add_zero,
      Pi.zero_apply] at hv
    norm_num at hv
  refine ⟨isTransposedHomPoissonBialgebra_zero hA, h0B, fun hm ↦ hne ?_,
      fun ⟨μD, brD, hstd⟩ ↦ hne ?_⟩
  · have h3 := (isTransposedHomPoissonRep_coadj_id_iff hA
      (Module.evalEquiv K (Fin 2 → K)).injective).mp hm.1
    exact h3.1 (Pi.single 0 1) (Pi.single 1 1) (Pi.single 0 1)
  · have h3 := hstd.three_nsmul_mul_br_eq_zero_id (Module.evalEquiv K (Fin 2 → K)).injective
    exact h3.2.1 (Pi.single 0 1) (Pi.single 1 1) (Pi.single 0 1)

/-- Over any characteristic-zero field `K`, the `4`-dimensional involutive-twist witness on
`Fin 4 → K` jointly realizes a bijective non-identity twist `α ≠ id`, four nonvanishing operations
`(μ, br, Δ, δ)`, the algebra, coalgebra, and dual centroid and `α²`-stability identities, and all
three equivalent structures (bialgebra, coadjoint matched pair, and standard Manin triple). -/
theorem thm39_witness_charZero {K : Type*} [Field K] [CharZero K] :
    Function.Bijective (bialgWitnessTwistedAlpha K) ∧ bialgWitnessTwistedAlpha K ≠ LinearMap.id ∧
      (bialgWitnessTwistedMul K ≠ 0 ∧ bialgWitnessTwistedBr K ≠ 0 ∧
        bialgWitnessTwistedDelta K ≠ 0 ∧ bialgWitnessTwistedDeltaLie K ≠ 0) ∧
      (∀ x y : Fin 4 → K, bialgWitnessTwistedAlpha K (bialgWitnessTwistedMul K x y) =
        bialgWitnessTwistedMul K (bialgWitnessTwistedAlpha K x) y) ∧
      (∀ x y : Fin 4 → K, bialgWitnessTwistedAlpha K (bialgWitnessTwistedBr K x y) =
        bialgWitnessTwistedBr K (bialgWitnessTwistedAlpha K x) y) ∧
      (∀ x y : Fin 4 → K, bialgWitnessTwistedMul K ((bialgWitnessTwistedAlpha K ^ 2) x) y =
        bialgWitnessTwistedMul K (bialgWitnessTwistedAlpha K x) y) ∧
      (∀ x y : Fin 4 → K, bialgWitnessTwistedBr K ((bialgWitnessTwistedAlpha K ^ 2) x) y =
        bialgWitnessTwistedBr K (bialgWitnessTwistedAlpha K x) y) ∧
      TensorProduct.map (bialgWitnessTwistedAlpha K) LinearMap.id ∘ₗ bialgWitnessTwistedDelta K =
        bialgWitnessTwistedDelta K ∘ₗ bialgWitnessTwistedAlpha K ∧
      TensorProduct.map (bialgWitnessTwistedAlpha K) LinearMap.id ∘ₗ
          bialgWitnessTwistedDeltaLie K =
        bialgWitnessTwistedDeltaLie K ∘ₗ bialgWitnessTwistedAlpha K ∧
      (∀ a b : Module.Dual K (Fin 4 → K), Module.Dual.transpose (bialgWitnessTwistedAlpha K)
          (dualComulMul (bialgWitnessTwistedDelta K) a b) =
        dualComulMul (bialgWitnessTwistedDelta K)
          (Module.Dual.transpose (bialgWitnessTwistedAlpha K) a) b) ∧
      (∀ a b : Module.Dual K (Fin 4 → K), Module.Dual.transpose (bialgWitnessTwistedAlpha K)
          (dualComulMul (bialgWitnessTwistedDeltaLie K) a b) =
        dualComulMul (bialgWitnessTwistedDeltaLie K)
          (Module.Dual.transpose (bialgWitnessTwistedAlpha K) a) b) ∧
      (∀ a b : Module.Dual K (Fin 4 → K), dualComulMul (bialgWitnessTwistedDelta K)
          ((Module.Dual.transpose (bialgWitnessTwistedAlpha K) ^ 2) a) b =
        dualComulMul (bialgWitnessTwistedDelta K)
          (Module.Dual.transpose (bialgWitnessTwistedAlpha K) a) b) ∧
      (∀ a b : Module.Dual K (Fin 4 → K), dualComulMul (bialgWitnessTwistedDeltaLie K)
          ((Module.Dual.transpose (bialgWitnessTwistedAlpha K) ^ 2) a) b =
        dualComulMul (bialgWitnessTwistedDeltaLie K)
          (Module.Dual.transpose (bialgWitnessTwistedAlpha K) a) b) ∧
      IsTransposedHomPoissonBialgebra (bialgWitnessTwistedMul K) (bialgWitnessTwistedBr K)
        (bialgWitnessTwistedDelta K) (bialgWitnessTwistedDeltaLie K)
        (bialgWitnessTwistedAlpha K) ∧
      IsTransposedHomPoissonMatchedPair (bialgWitnessTwistedMul K) (bialgWitnessTwistedBr K)
        (dualComulMul (bialgWitnessTwistedDelta K)) (dualComulMul (bialgWitnessTwistedDeltaLie K))
        (bialgWitnessTwistedAlpha K) (Module.Dual.transpose (bialgWitnessTwistedAlpha K))
        (-dualNegTrans (leftAction (bialgWitnessTwistedMul K)))
        (dualNegTrans (leftAction (bialgWitnessTwistedBr K)))
        (coadjDualMulAction (bialgWitnessTwistedDelta K))
        (coadjDualLieAction (bialgWitnessTwistedDeltaLie K)) ∧
      IsStdHomManinTriple (bialgWitnessTwistedMul K) (bialgWitnessTwistedBr K)
        (dualComulMul (bialgWitnessTwistedDelta K)) (dualComulMul (bialgWitnessTwistedDeltaLie K))
        (bialgWitnessTwistedAlpha K)
        (homBicrossedCommMul (bialgWitnessTwistedMul K) (dualComulMul (bialgWitnessTwistedDelta K))
          (-dualNegTrans (leftAction (bialgWitnessTwistedMul K)))
          (coadjDualMulAction (bialgWitnessTwistedDelta K)))
        (homBicrossedLieBr (bialgWitnessTwistedBr K)
          (dualComulMul (bialgWitnessTwistedDeltaLie K))
          (dualNegTrans (leftAction (bialgWitnessTwistedBr K)))
          (coadjDualLieAction (bialgWitnessTwistedDeltaLie K))) := by
  let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  have hαe : bialgWitnessTwistedAlpha K (Pi.single 1 1) = Pi.single 1 1 ∧
      bialgWitnessTwistedAlpha K (Pi.single 2 1) = Pi.single 2 1 :=
    ⟨by ext i; fin_cases i <;> simp, by ext i; fin_cases i <;> simp⟩
  refine ⟨bijective_bialgWitnessTwistedAlpha K, bialgWitnessTwistedAlpha_ne_id K,
    bialgWitnessTwisted_nontrivial K, fun _ _ ↦ by ext i; fin_cases i <;> simp,
    fun _ _ ↦ by ext i; fin_cases i <;> simp, fun _ _ ↦ by ext i; fin_cases i <;> simp [sq],
    fun _ _ ↦ by ext i; fin_cases i <;> simp [sq],
    by ext x; simp [hαe.1], by ext x; simp [hαe.1, hαe.2],
    fun _ _ ↦ by ext x; simp [dualComulMul_apply, Module.Dual.transpose_apply, hαe.1],
    fun _ _ ↦ by ext x; simp [dualComulMul_apply, Module.Dual.transpose_apply, hαe.1, hαe.2],
    fun _ _ ↦ by ext x; simp [sq, dualComulMul_apply, Module.Dual.transpose_apply, hαe.1],
    fun _ _ ↦ by ext x; simp [sq, dualComulMul_apply, Module.Dual.transpose_apply, hαe.1, hαe.2],
    isTransposedHomPoissonBialgebra_bialgWitnessTwisted K,
    isTransposedHomPoissonMatchedPair_bialgWitnessTwisted K,
    isStdHomManinTriple_bialgWitnessTwisted K⟩

/-- Characteristic-3 realization (`Fin 3 → ZMod 3`): nontrivial bialgebra, matched pair, and
standard Manin triple where `z · [[x, y]] ≠ 0` (`3`-torsion is sharp). -/
theorem thm39_witness_zmod3 :
    IsTransposedHomPoissonBialgebra bialgWitness3Mul bialgWitness3Br
        bialgWitness3Delta bialgWitness3DeltaLie LinearMap.id ∧
      IsStdHomManinTriple bialgWitness3Mul bialgWitness3Br
        (dualComulMul bialgWitness3Delta) (dualComulMul bialgWitness3DeltaLie) LinearMap.id
        (homBicrossedCommMul bialgWitness3Mul (dualComulMul bialgWitness3Delta)
          (-dualNegTrans (leftAction bialgWitness3Mul)) (coadjDualMulAction bialgWitness3Delta))
        (homBicrossedLieBr bialgWitness3Br (dualComulMul bialgWitness3DeltaLie)
          (dualNegTrans (leftAction bialgWitness3Br))
          (coadjDualLieAction bialgWitness3DeltaLie)) ∧
      homBicrossedCommMul bialgWitness3Mul (dualComulMul bialgWitness3Delta)
          (-dualNegTrans (leftAction bialgWitness3Mul)) (coadjDualMulAction bialgWitness3Delta)
          (Pi.single 0 1, 0)
          (homBicrossedLieBr bialgWitness3Br (dualComulMul bialgWitness3DeltaLie)
            (dualNegTrans (leftAction bialgWitness3Br))
            (coadjDualLieAction bialgWitness3DeltaLie) (Pi.single 0 1, 0)
            (0, LinearMap.proj 2)) ≠ 0 :=
  ⟨isTransposedHomPoissonBialgebra_bialgWitness3, isStdHomManinTriple_bialgWitness3,
    bialgWitness3_mul_br_ne_zero⟩

end Thm39WitnessesAndErrata

end Theorem39

end Papers.arxiv_2106_03277
