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

public import Papers.arxiv_2107_08210.TensorProduct
public import Mathlib.Algebra.Algebra.NonUnitalSubalgebra
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Non-Unital Polynomial Ideals, Finite Lie-Image, and Multivariate Polynomial Tensor Products

Formalization of the second half of Section 6 of Casas–García-Martínez–Pacheco-Rego,
*On some properties of $\mathsf{Lie}$-centroids of Leibniz algebras* (`arXiv:2107.08210`): the
5-dimensional Omirov algebra over non-unital polynomial ideals $X^m \mathbb{K}[X]$, finite
$\mathfrak{g}$-image endomorphisms, $\gamma_2^{\mathsf{Lie}}(A \otimes \mathfrak{g})$, finite-image
criteria, and multivariate polynomial tensor products $\mathbb{K}[x_1,\dots,x_n] \otimes
\mathfrak{g}$.

## Main declarations

- `Papers.arxiv_2107_08210.Omirov5D`,
  `Papers.arxiv_2107_08210.polyIdealSubalgebra`,
  `Papers.arxiv_2107_08210.polyIdealOmirovLieCentroidEquiv`,
  `Papers.arxiv_2107_08210.not_exists_surjective_polyIdealOmirov_nonUnitalAlgHom`:
  5-dimensional Omirov right Leibniz algebra and $\Gamma^{\mathsf{Lie}}(X^m \mathbb{K}[X]
  \otimes \mathfrak{g}) \simeq \mathbb{K}[X]$.
- `Papers.arxiv_2107_08210.HasFiniteImage`,
  `Papers.arxiv_2107_08210.HasFiniteSubmoduleImage`,
  `Papers.arxiv_2107_08210.lowerLieCentralSeries_two_tensor_eq_span`,
  `Papers.arxiv_2107_08210.PolyWitness`,
  `Papers.arxiv_2107_08210.polyWitnessCounterexampleMap_not_hasFiniteImage`,
  `Papers.arxiv_2107_08210.lieCentroid_hasFiniteLowerLieCentralSeriesImage`,
  `Papers.arxiv_2107_08210.hasFiniteImage_of_lieCentroidSubalgebra_eq_bot`:
  finite image properties of $\mathsf{Lie}$-centroids on tensor products.
- `Papers.arxiv_2107_08210.mvPolynomial_lieCentroidSubmodule_eq`,
  `Papers.arxiv_2107_08210.mvPolynomial_lieCentroidTensorAlgEquiv`:
  tensor product $\mathsf{Lie}$-centroid over multivariate polynomial rings
  $\mathbb{K}[x_1, \dots, x_n]$.

## Source correspondence

- `main.tex` (Section 6, lines 759–862).

## Formalization notes

- `main.tex` (`arXiv:2107.08210`), line 803 (Proposition 6.10(ii)): quantifies over
  $\Gamma^{\mathsf{Lie}}(A \otimes \gamma_2^{\mathsf{Lie}}(\mathfrak{g}))$, where
  $[\gamma_2^{\mathsf{Lie}}, \gamma_2^{\mathsf{Lie}}]_{\mathsf{Lie}} = 0$ makes every endomorphism a
  $\mathsf{Lie}$-centroid; `polyWitnessCounterexampleMap` refutes finite image. Under
  $\varphi \in \Gamma^{\mathsf{Lie}}(A \otimes \mathfrak{g})$ and finite generation over
  $\Gamma^{\mathsf{Lie}}(\mathfrak{g})$, `lieCentroid_hasFiniteLowerLieCentralSeriesImage` holds.
-/

@[expose] public section

namespace Papers.arxiv_2107_08210

open scoped Papers.arxiv_2107_08210 TensorProduct

universe u v w

/-! ### 1. Remark 6.7: 5D Omirov algebra and non-unital polynomial ideals -/

section Omirov5DSection

/-- The 5-dimensional right Leibniz `R`-algebra with basis `{a₁, a₂, a₃, a₄, a₅}` from
`Omirov [Example 3.2]` (`main.tex:763-766`). -/
@[ext]
structure Omirov5D (R : Type u) where
  /-- Coefficient of `a₁`. -/
  c1 : R
  /-- Coefficient of `a₂`. -/
  c2 : R
  /-- Coefficient of `a₃`. -/
  c3 : R
  /-- Coefficient of `a₄`. -/
  c4 : R
  /-- Coefficient of `a₅`. -/
  c5 : R

namespace Omirov5D
variable {R : Type u} [CommRing R]
instance instZero : Zero (Omirov5D R) := ⟨⟨0, 0, 0, 0, 0⟩⟩
instance instAdd : Add (Omirov5D R) :=
  ⟨fun x y ↦ ⟨x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3, x.c4 + y.c4, x.c5 + y.c5⟩⟩
instance instNeg : Neg (Omirov5D R) := ⟨fun x ↦ ⟨-x.c1, -x.c2, -x.c3, -x.c4, -x.c5⟩⟩
instance instSub : Sub (Omirov5D R) :=
  ⟨fun x y ↦ ⟨x.c1 - y.c1, x.c2 - y.c2, x.c3 - y.c3, x.c4 - y.c4, x.c5 - y.c5⟩⟩
instance instSMul : SMul R (Omirov5D R) :=
  ⟨fun r x ↦ ⟨r * x.c1, r * x.c2, r * x.c3, r * x.c4, r * x.c5⟩⟩
instance instBracket : Bracket (Omirov5D R) (Omirov5D R) :=
  ⟨fun x y ↦
    ⟨2 * x.c3 * y.c1 - 2 * x.c1 * y.c3, 2 * x.c2 * y.c3 - 2 * x.c3 * y.c2,
     x.c1 * y.c2 - x.c2 * y.c1, x.c5 * y.c1 - x.c4 * y.c3, x.c4 * y.c2 + x.c5 * y.c3⟩⟩

@[simp] theorem zero_c1 : (0 : Omirov5D R).c1 = 0 := rfl
@[simp] theorem zero_c2 : (0 : Omirov5D R).c2 = 0 := rfl
@[simp] theorem zero_c3 : (0 : Omirov5D R).c3 = 0 := rfl
@[simp] theorem zero_c4 : (0 : Omirov5D R).c4 = 0 := rfl
@[simp] theorem zero_c5 : (0 : Omirov5D R).c5 = 0 := rfl
@[simp] theorem add_c1 (x y : Omirov5D R) : (x + y).c1 = x.c1 + y.c1 := rfl
@[simp] theorem add_c2 (x y : Omirov5D R) : (x + y).c2 = x.c2 + y.c2 := rfl
@[simp] theorem add_c3 (x y : Omirov5D R) : (x + y).c3 = x.c3 + y.c3 := rfl
@[simp] theorem add_c4 (x y : Omirov5D R) : (x + y).c4 = x.c4 + y.c4 := rfl
@[simp] theorem add_c5 (x y : Omirov5D R) : (x + y).c5 = x.c5 + y.c5 := rfl
@[simp] theorem neg_c4 (x : Omirov5D R) : (-x).c4 = -x.c4 := rfl
@[simp] theorem neg_c5 (x : Omirov5D R) : (-x).c5 = -x.c5 := rfl
@[simp] theorem sub_c1 (x y : Omirov5D R) : (x - y).c1 = x.c1 - y.c1 := rfl
@[simp] theorem sub_c2 (x y : Omirov5D R) : (x - y).c2 = x.c2 - y.c2 := rfl
@[simp] theorem sub_c3 (x y : Omirov5D R) : (x - y).c3 = x.c3 - y.c3 := rfl
@[simp] theorem sub_c4 (x y : Omirov5D R) : (x - y).c4 = x.c4 - y.c4 := rfl
@[simp] theorem sub_c5 (x y : Omirov5D R) : (x - y).c5 = x.c5 - y.c5 := rfl
@[simp] theorem smul_c1 (r : R) (x : Omirov5D R) : (r • x).c1 = r * x.c1 := rfl
@[simp] theorem smul_c2 (r : R) (x : Omirov5D R) : (r • x).c2 = r * x.c2 := rfl
@[simp] theorem smul_c3 (r : R) (x : Omirov5D R) : (r • x).c3 = r * x.c3 := rfl
@[simp] theorem smul_c4 (r : R) (x : Omirov5D R) : (r • x).c4 = r * x.c4 := rfl
@[simp] theorem smul_c5 (r : R) (x : Omirov5D R) : (r • x).c5 = r * x.c5 := rfl
@[simp] theorem bracket_c1 (x y : Omirov5D R) :
    ⁅x, y⁆.c1 = 2 * x.c3 * y.c1 - 2 * x.c1 * y.c3 := rfl
@[simp] theorem bracket_c2 (x y : Omirov5D R) :
    ⁅x, y⁆.c2 = 2 * x.c2 * y.c3 - 2 * x.c3 * y.c2 := rfl
@[simp] theorem bracket_c3 (x y : Omirov5D R) : ⁅x, y⁆.c3 = x.c1 * y.c2 - x.c2 * y.c1 := rfl
@[simp] theorem bracket_c4 (x y : Omirov5D R) : ⁅x, y⁆.c4 = x.c5 * y.c1 - x.c4 * y.c3 := rfl
@[simp] theorem bracket_c5 (x y : Omirov5D R) : ⁅x, y⁆.c5 = x.c4 * y.c2 + x.c5 * y.c3 := rfl

instance instAddCommGroup : AddCommGroup (Omirov5D R) where
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  add_comm _ _ := by ext <;> exact add_comm _ _
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _
  nsmul := nsmulRec
  zsmul := zsmulRec

instance instRightLeibnizRing : RightLeibnizRing (Omirov5D R) where
  add_lie _ _ _ := by ext <;> simp <;> ring
  lie_add _ _ _ := by ext <;> simp <;> ring
  lie_leibniz _ _ _ := by ext <;> simp <;> ring

instance instRightLeibnizAlgebra : RightLeibnizAlgebra R (Omirov5D R) where
  one_smul _ := by ext <;> exact one_mul _
  mul_smul _ _ _ := by ext <;> exact mul_assoc _ _ _
  smul_zero _ := by ext <;> exact mul_zero _
  smul_add _ _ _ := by ext <;> exact mul_add _ _ _
  add_smul _ _ _ := by ext <;> exact add_mul _ _ _
  zero_smul _ := by ext <;> exact zero_mul _
  smul_lie _ _ _ := by ext <;> simp <;> ring
  lie_smul _ _ _ := by ext <;> simp <;> ring

instance instNontrivial [Nontrivial R] : Nontrivial (Omirov5D R) :=
  ⟨⟨⟨1, 0, 0, 0, 0⟩, 0, fun h ↦ one_ne_zero (congrArg c1 h)⟩⟩

theorem finset_sum_c1 {ι : Type*} (s : Finset ι) (f : ι → Omirov5D R) :
    (∑ i ∈ s, f i).c1 = ∑ i ∈ s, (f i).c1 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

@[simp] theorem lieBracket_c1 (x y : Omirov5D R) : (lieBracket x y).c1 = 0 := by
  change (2 * x.c3 * y.c1 - 2 * x.c1 * y.c3) + (2 * y.c3 * x.c1 - 2 * y.c1 * x.c3) = 0; ring
@[simp] theorem lieBracket_c2 (x y : Omirov5D R) : (lieBracket x y).c2 = 0 := by
  change (2 * x.c2 * y.c3 - 2 * x.c3 * y.c2) + (2 * y.c2 * x.c3 - 2 * y.c3 * x.c2) = 0; ring
@[simp] theorem lieBracket_c3 (x y : Omirov5D R) : (lieBracket x y).c3 = 0 := by
  change (x.c1 * y.c2 - x.c2 * y.c1) + (y.c1 * x.c2 - y.c2 * x.c1) = 0; ring
@[simp] theorem lieBracket_c4 (x y : Omirov5D R) :
    (lieBracket x y).c4 = x.c5 * y.c1 - x.c4 * y.c3 + y.c5 * x.c1 - y.c4 * x.c3 := by
  change (x.c5 * y.c1 - x.c4 * y.c3) + (y.c5 * x.c1 - y.c4 * x.c3) = _; ring
@[simp] theorem lieBracket_c5 (x y : Omirov5D R) :
    (lieBracket x y).c5 = x.c4 * y.c2 + x.c5 * y.c3 + y.c4 * x.c2 + y.c5 * x.c3 := by
  change (x.c4 * y.c2 + x.c5 * y.c3) + (y.c4 * x.c2 + y.c5 * x.c3) = _; ring

/-- The $\mathsf{Lie}$-centre of `Omirov5D R` is `⊥`. -/
theorem lieCenter_eq_bot : lieCenter R (Omirov5D R) = ⊥ := by
  ext z; rw [RightLeibnizIdeal.mem_bot]
  refine ⟨fun hz ↦ ?_, fun h ↦ by subst h; exact zero_mem _⟩
  rw [mem_lieCenter_iff_left] at hz
  have h5 := congrArg c4 (hz ⟨1, 0, 0, 0, 0⟩); have h4 := congrArg c5 (hz ⟨0, 1, 0, 0, 0⟩)
  have h1 := congrArg c4 (hz ⟨0, 0, 0, 0, 1⟩); have h2 := congrArg c5 (hz ⟨0, 0, 0, 1, 0⟩)
  have h3 := congrArg c5 (hz ⟨0, 0, 0, 0, 1⟩)
  simp only [lieBracket_c4, lieBracket_c5, zero_c4, zero_c5, mul_zero, zero_mul,
    one_mul, mul_one, add_zero, zero_add, sub_zero] at h5 h4 h1 h2 h3
  ext <;> simp [h1, h2, h3, h4, h5]

/-- `γ_2^Lie(Omirov5D R)` equals the span of `a₄, a₅`. -/
theorem lowerLieCentralSeries_two_eq :
    lowerLieCentralSeries R (Omirov5D R) ⊤ 2 =
      Submodule.span R {⟨0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 1⟩} := by
  refine le_antisymm ?_ ?_
  · rw [lowerLieCentralSeries_two_le_iff]; intro x y
    rw [show lieBracket x y = (lieBracket x y).c4 • (⟨0, 0, 0, 1, 0⟩ : Omirov5D R) +
        (lieBracket x y).c5 • (⟨0, 0, 0, 0, 1⟩ : Omirov5D R) by ext <;> simp]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
  · rw [Submodule.span_le]; rintro _ (rfl | rfl)
    · rw [show (⟨0, 0, 0, 1, 0⟩ : Omirov5D R) =
          lieBracket ⟨0, 0, 0, 0, 1⟩ ⟨1, 0, 0, 0, 0⟩ by ext <;> simp]
      exact lieBracket_mem_lowerLieCentralSeries_two R (Omirov5D R) _ _
    · rw [show (⟨0, 0, 0, 0, 1⟩ : Omirov5D R) =
          lieBracket ⟨0, 0, 0, 1, 0⟩ ⟨0, 1, 0, 0, 0⟩ by ext <;> simp]
      exact lieBracket_mem_lowerLieCentralSeries_two R (Omirov5D R) _ _

theorem lowerLieCentralSeries_two_ne_bot [Nontrivial R] :
    lowerLieCentralSeries R (Omirov5D R) ⊤ 2 ≠ ⊥ := by
  intro hbot
  have hmem : (⟨0, 0, 0, 1, 0⟩ : Omirov5D R) ∈ lowerLieCentralSeries R (Omirov5D R) ⊤ 2 := by
    rw [lowerLieCentralSeries_two_eq]; exact Submodule.subset_span (Set.mem_insert _ _)
  rw [hbot, Submodule.mem_bot] at hmem; exact one_ne_zero (congrArg c4 hmem)

/-- Over any commutative ring `R`, every $\mathsf{Lie}$-centroid element of `Omirov5D R` is a
scalar multiple of the identity. -/
theorem mem_lieCentroidSubalgebra_iff (ψ : Module.End R (Omirov5D R)) :
    ψ ∈ lieCentroidSubalgebra R (Omirov5D R) ↔ ∃ c : R, ψ = c • LinearMap.id := by
  refine ⟨fun hψ ↦ ?_, fun ⟨c, hc⟩ ↦ hc ▸ (lieCentroidSubalgebra R (Omirov5D R)).smul_mem
      (lieCentroidSubalgebra R (Omirov5D R)).one_mem c⟩
  let a₁ : Omirov5D R := ⟨1, 0, 0, 0, 0⟩; let a₂ : Omirov5D R := ⟨0, 1, 0, 0, 0⟩
  let a₃ : Omirov5D R := ⟨0, 0, 1, 0, 0⟩; let a₄ : Omirov5D R := ⟨0, 0, 0, 1, 0⟩
  let a₅ : Omirov5D R := ⟨0, 0, 0, 0, 1⟩; let c : R := (ψ a₄).c4
  have h51 := hψ a₅ a₁; have h42 := hψ a₄ a₂
  have h43R := (hψ a₄ a₃).2; have h53R := (hψ a₅ a₃).2
  have h41R := (hψ a₄ a₁).2; have h52R := (hψ a₅ a₂).2
  have h11L := (hψ a₁ a₁).1; have h12 := hψ a₁ a₂
  have h22L := (hψ a₂ a₂).1; have h31L := (hψ a₃ a₁).1; have h32L := (hψ a₃ a₂).1
  rw [show lieBracket a₅ a₁ = a₄ by ext <;> simp [a₅, a₁, a₄]] at h51
  rw [show lieBracket a₄ a₂ = a₅ by ext <;> simp [a₄, a₂, a₅]] at h42
  rw [show lieBracket a₄ a₃ = -a₄ by ext <;> (change _ = -_; simp [a₄, a₃]), map_neg] at h43R
  rw [show lieBracket a₅ a₃ = a₅ by ext <;> simp [a₅, a₃]] at h53R
  rw [show lieBracket a₄ a₁ = 0 by ext <;> simp [a₄, a₁], map_zero] at h41R
  rw [show lieBracket a₅ a₂ = 0 by ext <;> simp [a₅, a₂], map_zero] at h52R
  rw [show lieBracket a₁ a₁ = 0 by ext <;> simp [a₁], map_zero] at h11L
  rw [show lieBracket a₁ a₂ = 0 by ext <;> simp [a₁, a₂], map_zero] at h12
  rw [show lieBracket a₂ a₂ = 0 by ext <;> simp [a₂], map_zero] at h22L
  rw [show lieBracket a₃ a₁ = 0 by ext <;> simp [a₃, a₁], map_zero] at h31L
  rw [show lieBracket a₃ a₂ = 0 by ext <;> simp [a₃, a₂], map_zero] at h32L
  obtain ⟨hc4_1, hc4_2, hc4_3, hc4_c5, hc4_5⟩ := by simpa [c, a₁] using Omirov5D.ext_iff.mp h51.1
  obtain ⟨hc5_1, hc5_2, hc5_3, hc5_4, -⟩ := by simpa [a₂] using Omirov5D.ext_iff.mp h42.1
  have ha1_1 : (ψ a₁).c1 = c := by simpa [c, a₅] using (congrArg c4 h51.2).symm
  have ha1_3 : (ψ a₁).c3 = 0 := by simpa [a₅, hc4_5] using (congrArg c5 h51.2).symm
  have ha2_2 : (ψ a₂).c2 = c := by simpa [← hc4_c5, a₄] using (congrArg c5 h42.2).symm
  have ha2_3 : (ψ a₂).c3 = 0 := by simpa [hc5_4, a₄] using (congrArg c4 h42.2).symm
  have ha3_2 : (ψ a₃).c2 = 0 := by simpa [hc4_5, a₄] using (congrArg c5 h43R).symm
  have ha3_3 : (ψ a₃).c3 = c := by simpa [c, a₄] using (congrArg Neg.neg (congrArg c4 h43R)).symm
  have ha3_1 : (ψ a₃).c1 = 0 := by simpa [hc5_4, a₅] using (congrArg c4 h53R).symm
  have ha1_2 : (ψ a₁).c2 = 0 := by simpa [a₄] using (congrArg c5 h41R).symm
  have ha2_1 : (ψ a₂).c1 = 0 := by simpa [a₅] using (congrArg c4 h52R).symm
  have ha1_5 : (ψ a₁).c5 = 0 := by simpa [a₁] using (congrArg c4 h11L).symm
  have ha1_4 : (ψ a₁).c4 = 0 := by simpa [a₂] using (congrArg c5 h12.1).symm
  have ha2_5 : (ψ a₂).c5 = 0 := by simpa [a₁] using (congrArg c4 h12.2).symm
  have ha2_4 : (ψ a₂).c4 = 0 := by simpa [a₂] using (congrArg c5 h22L).symm
  have ha3_5 : (ψ a₃).c5 = 0 := by simpa [a₁] using (congrArg c4 h31L).symm
  have ha3_4 : (ψ a₃).c4 = 0 := by simpa [a₂] using (congrArg c5 h32L).symm
  refine ⟨c, LinearMap.ext fun x ↦ ?_⟩
  nth_rw 1 [show x = x.c1 • a₁ + x.c2 • a₂ + x.c3 • a₃ + x.c4 • a₄ + x.c5 • a₅ by
    ext <;> simp [a₁, a₂, a₃, a₄, a₅]]
  simp only [map_add, map_smul]
  ext <;> simp [c, a₁, a₂, a₃, a₄, a₅, ha1_1, ha1_2, ha1_3, ha1_4, ha1_5,
    ha2_1, ha2_2, ha2_3, ha2_4, ha2_5, ha3_1, ha3_2, ha3_3, ha3_4, ha3_5,
    hc4_1, hc4_2, hc4_3, hc4_5, hc5_1, hc5_2, hc5_3, hc5_4, hc4_c5, mul_comm]
end Omirov5D

theorem Omirov5D_lieCentroid_eq_bot (K : Type u) [Field K] :
    lieCentroidSubalgebra K (Omirov5D K) = ⊥ := by
  rw [lieCentroidSubalgebra_eq_bot_iff]
  exact fun ψ hψ ↦ (Omirov5D.mem_lieCentroidSubalgebra_iff ψ).mp hψ

noncomputable section PolyIdealSection

/-- The non-unital subalgebra `X^m R[X] ⊆ R[X]` for Remark 6.7. -/
def polyIdealSubalgebra (R : Type u) [CommRing R] (m : ℕ) :
    NonUnitalSubalgebra R (Polynomial R) where
  carrier := {p : Polynomial R | Polynomial.X ^ m ∣ p}
  zero_mem' := dvd_zero _; add_mem' ha hb := dvd_add ha hb
  mul_mem' ha _ := dvd_mul_of_dvd_left ha _
  smul_mem' r p hp := by rw [Polynomial.smul_eq_C_mul]; exact dvd_mul_of_dvd_right hp _

/-- For `m > 0` over a nontrivial ring `R`, `polyIdealSubalgebra R m` has no identity element. -/
theorem polyIdealSubalgebra_no_one (R : Type u) [CommRing R] [Nontrivial R] {m : ℕ}
    (hm : 0 < m) :
    ¬ ∃ u : polyIdealSubalgebra R m, ∀ x : polyIdealSubalgebra R m, u * x = x := by
  rintro ⟨⟨u, q, hu⟩, hx⟩
  have hval : u * Polynomial.X ^ m = Polynomial.X ^ m :=
    congrArg Subtype.val (hx ⟨Polynomial.X ^ m, dvd_refl _⟩)
  have h2 : Polynomial.X ^ (m + m) * q = Polynomial.X ^ m := by
    calc Polynomial.X ^ (m + m) * q = Polynomial.X ^ m * q * Polynomial.X ^ m := by
          rw [pow_add]; ring
      _ = u * Polynomial.X ^ m := by rw [← hu]
      _ = Polynomial.X ^ m := hval
  have hq0 : q ≠ 0 := by
    rintro rfl; simp only [mul_zero] at h2; exact (Polynomial.monic_X_pow m).ne_zero h2.symm
  have hdeg := congrArg Polynomial.natDegree h2
  rw [(Polynomial.monic_X_pow (m + m)).natDegree_mul' hq0, Polynomial.natDegree_X_pow,
    Polynomial.natDegree_X_pow] at hdeg
  omega

/-- Multiplication by any `f : R[X]` as an `R`-linear endomorphism of `X^m R[X]`. -/
def polyIdealMulBy (R : Type u) [CommRing R] (m : ℕ) (f : Polynomial R) :
    Module.End R (polyIdealSubalgebra R m) where
  toFun x := ⟨f * x.1, dvd_mul_of_dvd_right x.2 f⟩
  map_add' x y := Subtype.ext (mul_add f x.1 y.1)
  map_smul' r x := Subtype.ext (by simp [Polynomial.smul_eq_C_mul]; ring)

@[simp] theorem polyIdealMulBy_coe (R : Type u) [CommRing R] (m : ℕ) (f : Polynomial R)
    (x : polyIdealSubalgebra R m) : (polyIdealMulBy R m f x).1 = f * x.1 := rfl

theorem polyIdealMulBy_mem_assocCentroid (R : Type u) [CommRing R] (m : ℕ) (f : Polynomial R) :
    polyIdealMulBy R m f ∈ assocCentroidSubalgebra R (polyIdealSubalgebra R m) :=
  isCentroidMap_of_map_mul_right fun x y ↦ Subtype.ext (mul_assoc f x.1 y.1).symm

/-- **Remark 6.7**: `(polyIdealMulBy R m f) ⊗̃ id ∈ Γ^Lie(X^m R[X] ⊗ Omirov5D R)`. -/
theorem tensorEndMap_polyIdealMulBy_mem_lieCentroid (R : Type u) [CommRing R] (m : ℕ)
    (f : Polynomial R) :
    TensorProduct.map (polyIdealMulBy R m f) LinearMap.id ∈
      lieCentroidSubalgebra R (polyIdealSubalgebra R m ⊗[R] Omirov5D R) :=
  tensorEndMap_mem_lieCentroid_of_mem (polyIdealMulBy_mem_assocCentroid R m f)
    (lieCentroidSubalgebra R (Omirov5D R)).one_mem

/-- Canonical `R`-linear equivalence `R[X] ≃ₗ[R] X^m R[X]` sending `q ↦ X^m * q`. -/
def polyIdealLinearEquiv (R : Type u) [CommRing R] (m : ℕ) :
    Polynomial R ≃ₗ[R] polyIdealSubalgebra R m := by
  let f : Polynomial R →ₗ[R] polyIdealSubalgebra R m :=
    { toFun := fun q ↦ ⟨Polynomial.X ^ m * q, dvd_mul_right _ _⟩
      map_add' := fun _ _ ↦ Subtype.ext (mul_add _ _ _)
      map_smul' := fun r q ↦ Subtype.ext (by simp [Polynomial.smul_eq_C_mul]; ring) }
  refine LinearEquiv.ofBijective f ⟨fun q₁ q₂ h ↦ ?_, fun ⟨p, q, hp⟩ ↦ ⟨q, Subtype.ext hp.symm⟩⟩
  ext k; simpa [f, Polynomial.coeff_X_pow_mul'] using
    congrArg (fun x : polyIdealSubalgebra R m ↦ x.1.coeff (m + k)) h

/-- Monomial `R`-basis `{X^(m + n) | n : ℕ}` of `X^m R[X]`. -/
def polyIdealBasis (R : Type u) [CommRing R] (m : ℕ) : Module.Basis ℕ R (polyIdealSubalgebra R m) :=
  (Polynomial.basisMonomials R).map (polyIdealLinearEquiv R m)

theorem polyIdealBasis_apply (R : Type u) [CommRing R] (m n : ℕ) :
    (polyIdealBasis R m n).1 = Polynomial.X ^ (m + n) := by
  simp only [polyIdealBasis, Module.Basis.map_apply, Polynomial.coe_basisMonomials,
    ← Polynomial.X_pow_eq_monomial, pow_add]; rfl

theorem polyIdealBasis_mul (R : Type u) [CommRing R] (m n k : ℕ) :
    polyIdealBasis R m n * polyIdealBasis R m k = polyIdealBasis R m (m + n + k) := by
  apply Subtype.ext
  change (polyIdealBasis R m n).1 * (polyIdealBasis R m k).1 = (polyIdealBasis R m (m + n + k)).1
  rw [polyIdealBasis_apply, polyIdealBasis_apply, polyIdealBasis_apply, ← pow_add]; congr 1; omega

theorem polyIdeal_coe_sum {R : Type u} [CommRing R] {m : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → polyIdealSubalgebra R m) : (∑ i ∈ s, f i).1 = ∑ i ∈ s, (f i).1 := by
  classical
  induction s using Finset.induction with
  | empty => rfl
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

/-- Canonical `R`-algebra homomorphism `R[X] →ₐ[R] Γ^Lie(X^m R[X] ⊗ Omirov5D R)` sending
`f ↦ (polyIdealMulBy R m f) ⊗̃ id`. -/
def polyIdealOmirovInvAlgHom (R : Type u) [CommRing R] (m : ℕ) :
    Polynomial R →ₐ[R] lieCentroidSubalgebra R (polyIdealSubalgebra R m ⊗[R] Omirov5D R) where
  toFun f := ⟨TensorProduct.map (polyIdealMulBy R m f) LinearMap.id,
    tensorEndMap_polyIdealMulBy_mem_lieCentroid R m f⟩
  map_one' := Subtype.ext (TensorProduct.ext' fun _ g ↦
    congrArg (· ⊗ₜ[R] g) (Subtype.ext (one_mul _)))
  map_mul' f g := Subtype.ext (TensorProduct.ext' fun _ g' ↦
    congrArg (· ⊗ₜ[R] g') (Subtype.ext (mul_assoc f g _)))
  map_zero' := Subtype.ext (TensorProduct.ext' fun x g ↦ by
    change (polyIdealMulBy R m 0 x) ⊗ₜ[R] g = 0
    rw [show polyIdealMulBy R m 0 x = 0 from Subtype.ext (zero_mul _), TensorProduct.zero_tmul])
  map_add' f g := Subtype.ext (TensorProduct.ext' fun x g' ↦ by
    change (polyIdealMulBy R m (f + g) x) ⊗ₜ[R] g' =
      (polyIdealMulBy R m f x) ⊗ₜ[R] g' + (polyIdealMulBy R m g x) ⊗ₜ[R] g'
    rw [← TensorProduct.add_tmul]; exact congrArg (· ⊗ₜ[R] g') (Subtype.ext (add_mul f g _)))
  commutes' r := Subtype.ext (TensorProduct.ext' fun x g ↦ by
    change (polyIdealMulBy R m (algebraMap R (Polynomial R) r) x) ⊗ₜ[R] g =
      (algebraMap R (Module.End R (polyIdealSubalgebra R m ⊗[R] Omirov5D R)) r) (x ⊗ₜ[R] g)
    simp only [Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self,
      TensorProduct.smul_tmul']
    exact congrArg (· ⊗ₜ[R] g) (Subtype.ext (by simp [Polynomial.smul_eq_C_mul])))

theorem coord_lieBracket_basis_mul_sum (R : Type u) [CommRing R] (m r k : ℕ)
    (c : ℕ →₀ Omirov5D R) (h : Omirov5D R) :
    TensorProduct.lid R (Omirov5D R) (((polyIdealBasis R m).coord (r + m)).rTensor (Omirov5D R)
      (∑ i ∈ c.support, (polyIdealBasis R m i * polyIdealBasis R m k) ⊗ₜ[R]
        lieBracket (c i) h)) = if k ≤ r then lieBracket (c (r - k)) h else 0 := by
  simp only [polyIdealBasis_mul, map_sum, LinearMap.rTensor_tmul, Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_apply, TensorProduct.lid_tmul, ite_smul, one_smul,
    zero_smul]
  split_ifs with hk
  · rw [Finset.sum_eq_single (r - k)]
    · split_ifs <;> first | rfl | omega
    · intro i _ hi; split_ifs <;> first | rfl | omega
    · intro hnot; rw [Finsupp.notMem_support_iff.mp hnot, zero_lieBracket]; split_ifs <;> simp
  · exact Finset.sum_eq_zero fun i _ ↦ by split_ifs <;> first | rfl | omega

/-- Coordinate endomorphism on `Omirov5D R` extracting the `r`-th basis coefficient of
`φ (b_n ⊗ g)`. -/
def omirovCoordEnd {R : Type u} [CommRing R] (m : ℕ)
    (φ : lieCentroidSubalgebra R (polyIdealSubalgebra R m ⊗[R] Omirov5D R)) (n r : ℕ) :
    Module.End R (Omirov5D R) :=
  (TensorProduct.lid R (Omirov5D R)).toLinearMap.comp
    ((((polyIdealBasis R m).coord r).rTensor (Omirov5D R)).comp
      (φ.1.comp (TensorProduct.mk R (polyIdealSubalgebra R m) (Omirov5D R)
        (polyIdealBasis R m n))))

theorem omirovCoordEnd_exp {R : Type u} [CommRing R] (m : ℕ)
    (φ : lieCentroidSubalgebra R (polyIdealSubalgebra R m ⊗[R] Omirov5D R))
    (n : ℕ) (g : Omirov5D R) :
    φ.1 (polyIdealBasis R m n ⊗ₜ[R] g) =
      (TensorProduct.equivFinsuppOfBasisLeft (polyIdealBasis R m)
        (φ.1 (polyIdealBasis R m n ⊗ₜ[R] g))).sum fun r v ↦ polyIdealBasis R m r ⊗ₜ[R] v := by
  have hs := (TensorProduct.equivFinsuppOfBasisLeft (polyIdealBasis R m)).symm_apply_apply
    (φ.1 (polyIdealBasis R m n ⊗ₜ[R] g))
  rw [TensorProduct.equivFinsuppOfBasisLeft_symm_apply] at hs; exact hs.symm

theorem polyIdealOmirov_coord_shift_and_lt {R : Type u} [CommRing R] (m : ℕ)
    (φ : lieCentroidSubalgebra R (polyIdealSubalgebra R m ⊗[R] Omirov5D R)) :
    (∀ n j g, omirovCoordEnd m φ n (n + j) g = omirovCoordEnd m φ 0 j g) ∧
      (∀ n r g, r < n → omirovCoordEnd m φ n r g = 0) := by
  have hη_eq : ∀ n g r, (TensorProduct.equivFinsuppOfBasisLeft (polyIdealBasis R m)
      (φ.1 (polyIdealBasis R m n ⊗ₜ[R] g))) r = omirovCoordEnd m φ n r g :=
    fun n g r ↦ TensorProduct.equivFinsuppOfBasisLeft_apply (polyIdealBasis R m) _ r
  have hcomm_at : ∀ n s g h, lieBracket (omirovCoordEnd m φ n s g) h =
      if n ≤ s then lieBracket (omirovCoordEnd m φ 0 (s - n) g) h else 0 := fun n s g h ↦ by
    have hcomm : lieBracket (φ.1 (polyIdealBasis R m n ⊗ₜ[R] g)) (polyIdealBasis R m 0 ⊗ₜ[R] h) =
        lieBracket (φ.1 (polyIdealBasis R m 0 ⊗ₜ[R] g)) (polyIdealBasis R m n ⊗ₜ[R] h) := by
      rw [← (φ.2 _ _).1, ← (φ.2 _ _).1, tmul_lieBracket_tmul, tmul_lieBracket_tmul,
        mul_comm (polyIdealBasis R m n)]
    conv_lhs at hcomm => rw [omirovCoordEnd_exp m φ n g, Finsupp.sum, sum_lieBracket]
    conv_rhs at hcomm => rw [omirovCoordEnd_exp m φ 0 g, Finsupp.sum, sum_lieBracket]
    simp only [tmul_lieBracket_tmul] at hcomm
    have hcomm' := congrArg (fun z : polyIdealSubalgebra R m ⊗[R] Omirov5D R ↦
      TensorProduct.lid R (Omirov5D R)
        ((((polyIdealBasis R m).coord (s + m)).rTensor (Omirov5D R)) z)) hcomm
    rw [coord_lieBracket_basis_mul_sum R m s 0, coord_lieBracket_basis_mul_sum R m s n] at hcomm'
    simpa [hη_eq] using hcomm'
  refine ⟨fun n j g ↦ ?_, fun n r g hr ↦ ?_⟩
  · have hz : omirovCoordEnd m φ n (n + j) g - omirovCoordEnd m φ 0 j g ∈
        lieCenter R (Omirov5D R) := by
      rw [mem_lieCenter_iff_left]; intro h
      have hc := hcomm_at n (n + j) g h
      simp only [Nat.le_add_right, ↓reduceIte, add_tsub_cancel_left] at hc
      rw [sub_lieBracket, hc, sub_self]
    rw [Omirov5D.lieCenter_eq_bot, RightLeibnizIdeal.mem_bot, sub_eq_zero] at hz; exact hz
  · have hz : omirovCoordEnd m φ n r g ∈ lieCenter R (Omirov5D R) := by
      rw [mem_lieCenter_iff_left]; intro h; simpa [Nat.not_le.mpr hr] using hcomm_at n r g h
    rw [Omirov5D.lieCenter_eq_bot, RightLeibnizIdeal.mem_bot] at hz; exact hz

/-- **Remark 6.7**: for every `m : ℕ` (in particular `m > 0`) over any commutative ring `R`,
`Γ^Lie(X^m R[X] ⊗ Omirov5D R) ≃ₐ[R] R[X]`. -/
def polyIdealOmirovLieCentroidEquiv (R : Type u) [CommRing R] (m : ℕ) :
    lieCentroidSubalgebra R (polyIdealSubalgebra R m ⊗[R] Omirov5D R) ≃ₐ[R] Polynomial R := by
  let b := polyIdealBasis R m
  refine (AlgEquiv.ofBijective (polyIdealOmirovInvAlgHom R m) ⟨?_, ?_⟩).symm
  · intro f g hfg
    let a₁ : Omirov5D R := ⟨1, 0, 0, 0, 0⟩
    have eval_p : ∀ (p : Polynomial R) (i : ℕ), (TensorProduct.lid R (Omirov5D R)
        (((b.coord i).rTensor (Omirov5D R))
          ((polyIdealOmirovInvAlgHom R m p).1 (b 0 ⊗ₜ[R] a₁)))).c1 = p.coeff i := fun p i ↦ by
      have hmul : polyIdealMulBy R m p (b 0) = ∑ k ∈ p.support, p.coeff k • b k := by
        apply Subtype.ext; change p * (b 0).1 = (∑ k ∈ p.support, p.coeff k • b k).1
        rw [polyIdeal_coe_sum, polyIdealBasis_apply, add_zero]
        conv_lhs => rw [p.as_sum_support_C_mul_X_pow, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        change Polynomial.C (p.coeff k) * Polynomial.X ^ k * Polynomial.X ^ m = p.coeff k • (b k).1
        rw [polyIdealBasis_apply, Polynomial.smul_eq_C_mul, pow_add, mul_assoc,
          mul_comm (Polynomial.X ^ m)]
      change (TensorProduct.lid R (Omirov5D R)
        (((b.coord i).rTensor (Omirov5D R)) (polyIdealMulBy R m p (b 0) ⊗ₜ[R] a₁))).c1 = _
      rw [hmul, TensorProduct.sum_tmul, map_sum, map_sum, Omirov5D.finset_sum_c1]
      simp only [LinearMap.rTensor_tmul, map_smul, Module.Basis.coord_apply,
        Module.Basis.repr_self, Finsupp.single_apply, TensorProduct.lid_tmul, Omirov5D.smul_c1,
        a₁, mul_one, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
        Polynomial.mem_support_iff]
      by_cases hp : p.coeff i = 0 <;> simp [hp]
    ext i
    simpa only [eval_p] using congrArg (fun φ : lieCentroidSubalgebra R _ ↦
      (TensorProduct.lid R (Omirov5D R)
        (((b.coord i).rTensor (Omirov5D R)) (φ.1 (b 0 ⊗ₜ[R] a₁)))).c1) hfg
  · intro φ
    have hη_eq : ∀ n g r, (TensorProduct.equivFinsuppOfBasisLeft b (φ.1 (b n ⊗ₜ[R] g))) r =
        omirovCoordEnd m φ n r g := fun n g r ↦ TensorProduct.equivFinsuppOfBasisLeft_apply b _ r
    obtain ⟨hshift, hlt⟩ := polyIdealOmirov_coord_shift_and_lt m φ
    have hη_cent : ∀ j : ℕ, omirovCoordEnd m φ 0 j ∈ lieCentroidSubalgebra R (Omirov5D R) := by
      intro j g h
      have eval_lhs : TensorProduct.lid R (Omirov5D R) (((b.coord (j + m)).rTensor (Omirov5D R))
          (φ.1 (lieBracket (b 0 ⊗ₜ[R] g) (b 0 ⊗ₜ[R] h)))) =
          omirovCoordEnd m φ 0 j (lieBracket g h) := by
        rw [tmul_lieBracket_tmul, polyIdealBasis_mul, add_zero, add_zero]
        have heq := hshift m j (lieBracket g h); rwa [add_comm m j] at heq
      have eval_mid : TensorProduct.lid R (Omirov5D R) (((b.coord (j + m)).rTensor (Omirov5D R))
          (lieBracket (φ.1 (b 0 ⊗ₜ[R] g)) (b 0 ⊗ₜ[R] h))) =
          lieBracket (omirovCoordEnd m φ 0 j g) h := by
        rw [omirovCoordEnd_exp m φ 0 g, Finsupp.sum, sum_lieBracket]
        simp only [tmul_lieBracket_tmul]
        simpa [b, hη_eq] using coord_lieBracket_basis_mul_sum R m j 0
          (TensorProduct.equivFinsuppOfBasisLeft b (φ.1 (b 0 ⊗ₜ[R] g))) h
      have eval_rhs : TensorProduct.lid R (Omirov5D R) (((b.coord (j + m)).rTensor (Omirov5D R))
          (lieBracket (b 0 ⊗ₜ[R] g) (φ.1 (b 0 ⊗ₜ[R] h)))) =
          lieBracket g (omirovCoordEnd m φ 0 j h) := by
        rw [omirovCoordEnd_exp m φ 0 h, Finsupp.sum, lieBracket_sum]
        simp only [tmul_lieBracket_tmul, mul_comm (b 0), lieBracket_comm g]
        simpa [b, hη_eq, lieBracket_comm] using coord_lieBracket_basis_mul_sum R m j 0
          (TensorProduct.equivFinsuppOfBasisLeft b (φ.1 (b 0 ⊗ₜ[R] h))) g
      exact ⟨by rw [← eval_lhs, (φ.2 _ _).1, eval_mid], by rw [← eval_lhs, (φ.2 _ _).2, eval_rhs]⟩
    let a₁ : Omirov5D R := ⟨1, 0, 0, 0, 0⟩
    let supp := (TensorProduct.equivFinsuppOfBasisLeft b (φ.1 (b 0 ⊗ₜ[R] a₁))).support
    let c : ℕ → R := fun j ↦ (omirovCoordEnd m φ 0 j a₁).c1
    let f : Polynomial R := ∑ j ∈ supp, c j • Polynomial.X ^ j
    have hcoeff_j : ∀ j, omirovCoordEnd m φ 0 j = c j • LinearMap.id := fun j ↦ by
      obtain ⟨lam, hlam⟩ := (Omirov5D.mem_lieCentroidSubalgebra_iff _).mp (hη_cent j)
      have hval : c j = lam := by simp [c, hlam, a₁]
      rwa [hval]
    have hsupp_zero : ∀ j, j ∉ supp → c j = 0 := fun j hj ↦ by
      have h0 := Finsupp.notMem_support_iff.mp hj; rw [hη_eq 0 a₁ j, hcoeff_j j] at h0
      simpa [c, a₁] using congrArg Omirov5D.c1 h0
    refine ⟨f, Subtype.ext (TensorProduct.ext' fun x g ↦ ?_)⟩
    rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum,
      TensorProduct.sum_tmul]
    conv_lhs => rw [map_sum]
    conv_rhs => rw [map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← TensorProduct.smul_tmul', map_smul, map_smul]; congr 1
    have hmuln : polyIdealMulBy R m f (b n) = ∑ j ∈ supp, c j • b (n + j) := by
      apply Subtype.ext; change f * (b n).1 = (∑ j ∈ supp, c j • b (n + j)).1
      rw [polyIdeal_coe_sum]; simp only [f, Finset.sum_mul, smul_mul_assoc]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change c j • (Polynomial.X ^ j * (b n).1) = c j • (b (n + j)).1
      rw [polyIdealBasis_apply, polyIdealBasis_apply, ← pow_add]; congr 2; omega
    refine (TensorProduct.equivFinsuppOfBasisLeft b).injective (Finsupp.ext fun r ↦ ?_)
    rw [hη_eq n g r, TensorProduct.equivFinsuppOfBasisLeft_apply]
    change TensorProduct.lid R (Omirov5D R) (((b.coord r).rTensor (Omirov5D R))
      (polyIdealMulBy R m f (b n) ⊗ₜ[R] g)) = omirovCoordEnd m φ n r g
    rw [hmuln, TensorProduct.sum_tmul, map_sum, map_sum]
    simp only [LinearMap.rTensor_tmul, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply, TensorProduct.lid_tmul, ite_smul, zero_smul, smul_ite,
      smul_zero]
    by_cases hrn : r < n
    · rw [hlt n r g hrn]
      exact Finset.sum_eq_zero fun j _ ↦ by split_ifs with h <;> first | rfl | omega
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.not_lt.mp hrn)
      rw [add_comm j n, hshift n j g, hcoeff_j j]
      simp only [LinearMap.smul_apply, LinearMap.id_apply]
      by_cases hj : j ∈ supp
      · rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hk; split_ifs with h <;> first | rfl | exact absurd (Nat.add_left_cancel h) hk
        · exact fun hnot ↦ absurd hj hnot
      · rw [hsupp_zero j hj, zero_smul]
        exact Finset.sum_eq_zero fun k hk ↦ by
          split_ifs with h <;> first | rfl | exact absurd (Nat.add_left_cancel h ▸ hk) hj
end PolyIdealSection

/-- For `m > 0`, `Γ^Lie(X^m K[X] ⊗ Omirov5D K)` is unital whereas `X^m K[X]` is non-unital, so
there is no surjective `NonUnitalAlgHom` onto `X^m K[X]`. -/
theorem not_exists_surjective_polyIdealOmirov_nonUnitalAlgHom (K : Type u) [Field K] {m : ℕ}
    (hm : 0 < m) :
    ¬ ∃ e : lieCentroidSubalgebra K (polyIdealSubalgebra K m ⊗[K] Omirov5D K) →ₙₐ[K]
      polyIdealSubalgebra K m, Function.Surjective e := by
  rintro ⟨e, he⟩; refine polyIdealSubalgebra_no_one K hm ⟨e 1, fun x ↦ ?_⟩
  obtain ⟨y, rfl⟩ := he x; rw [← map_mul, one_mul]
end Omirov5DSection

/-! ### 2. Finite Lie-image, Proposition 6.10, and Theorem 6.11 -/
section FiniteImageAndProp68
section FiniteImageDef
variable {R : Type u} {A : Type v} {L : Type w} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup L] [Module R L]

/-- An endomorphism `φ` of `A ⊗[R] L` has *finite `L`-image* if for every `a : A`, `φ (R a ⊗ L)`
is contained in `∑ a' ∈ s, R a' ⊗ L` for some finite subset `s : Finset A`. -/
def HasFiniteImage (φ : Module.End R (A ⊗[R] L)) : Prop :=
  ∀ a : A, ∃ s : Finset A, ∀ g : L,
    φ (a ⊗ₜ[R] g) ∈ Submodule.span R {x : A ⊗[R] L | ∃ a' ∈ s, ∃ g' : L, a' ⊗ₜ[R] g' = x}

/-- An endomorphism `φ` of `A ⊗[R] L` has *finite `W`-image* inside `A ⊗[R] W`. -/
def HasFiniteSubmoduleImage (W : Submodule R L) (φ : Module.End R (A ⊗[R] L)) : Prop :=
  ∀ a : A, ∃ s : Finset A, ∀ g ∈ W,
    φ (a ⊗ₜ[R] g) ∈ Submodule.span R {x : A ⊗[R] L | ∃ a' ∈ s, ∃ g' ∈ W, a' ⊗ₜ[R] g' = x}

theorem hasFiniteImage_of_mem_tensorEndSpan {S : Submodule R (Module.End R A)}
    {T : Submodule R (Module.End R L)} {φ : Module.End R (A ⊗[R] L)}
    (hφ : φ ∈ tensorEndSpan R A L S T) : HasFiniteImage φ := by
  classical
  rw [tensorEndSpan_def] at hφ
  induction hφ using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨f, -, ψ, -, rfl⟩ := hm; intro a
    exact ⟨{f a}, fun g ↦ Submodule.subset_span ⟨f a, Finset.mem_singleton_self _, ψ g, rfl⟩⟩
  | zero => intro _; exact ⟨∅, fun _ ↦ by simp⟩
  | add _ _ _ _ h₁ h₂ =>
    intro a; obtain ⟨s₁, hs₁⟩ := h₁ a; obtain ⟨s₂, hs₂⟩ := h₂ a
    refine ⟨s₁ ∪ s₂, fun g ↦ Submodule.add_mem _ (Submodule.span_mono ?_ (hs₁ g))
      (Submodule.span_mono ?_ (hs₂ g))⟩
    · rintro _ ⟨a', ha', g', rfl⟩; exact ⟨a', Finset.mem_union_left s₂ ha', g', rfl⟩
    · rintro _ ⟨a', ha', g', rfl⟩; exact ⟨a', Finset.mem_union_right s₁ ha', g', rfl⟩
  | smul r _ _ h => intro a; obtain ⟨s, hs⟩ := h a; exact ⟨s, fun g ↦ Submodule.smul_mem _ r (hs g)⟩
end FiniteImageDef
section FiniteImageCentroid
variable {R : Type u} {A : Type v} {L : Type w} [CommRing R] [NonUnitalCommRing A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A] [RightLeibnizRing L] [RightLeibnizAlgebra R L]

/-- Every element of `Γ(A) ⊗̃ Γ^Lie(L)` has finite `L`-image. -/
theorem mem_tensorEndSpan_hasFiniteImage {φ : Module.End R (A ⊗[R] L)}
    (hφ : φ ∈ tensorEndSpan R A L (assocCentroidSubalgebra R A).toSubmodule
      (lieCentroidSubmodule R L)) : HasFiniteImage φ :=
  hasFiniteImage_of_mem_tensorEndSpan hφ
end FiniteImageCentroid
section Prop68I
variable {R : Type u} {A : Type v} {L : Type w} [CommRing R] [CommRing A] [Algebra R A]
  [RightLeibnizRing L] [RightLeibnizAlgebra R L]

/-- **Proposition 6.10(i)**: when `A` is unital, `γ_2^Lie(A ⊗ L) = A ⊗ γ_2^Lie(L)`. -/
theorem lowerLieCentralSeries_two_tensor_eq_span :
    lowerLieCentralSeries R (A ⊗[R] L) ⊤ 2 =
      Submodule.span R {x : A ⊗[R] L |
        ∃ a : A, ∃ g ∈ lowerLieCentralSeries R L ⊤ 2, a ⊗ₜ[R] g = x} := by
  refine le_antisymm ?_ ?_
  · rw [lowerLieCentralSeries_two_le_iff]; intro x y
    refine x.inductionOn (fun a₁ g₁ ↦ ?_) fun _ _ hx₁ hx₂ ↦ by
      simp only [add_lieBracket]; exact Submodule.add_mem _ hx₁ hx₂
    refine y.inductionOn (fun a₂ g₂ ↦ ?_) fun _ _ hy₁ hy₂ ↦ by
      simp only [lieBracket_add]; exact Submodule.add_mem _ hy₁ hy₂
    rw [tmul_lieBracket_tmul]
    exact Submodule.subset_span ⟨a₁ * a₂, lieBracket g₁ g₂,
      lieBracket_mem_lowerLieCentralSeries_two R L g₁ g₂, rfl⟩
  · rw [Submodule.span_le]; rintro _ ⟨a, g, hg, rfl⟩
    change g ∈ lieCommutator R L ⊤ ⊤ at hg; rw [lieCommutator_def] at hg
    induction hg using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨g₁, -, g₂, -, rfl⟩ := h
      rw [show a ⊗ₜ[R] lieBracket g₁ g₂ = lieBracket (a ⊗ₜ[R] g₁) ((1 : A) ⊗ₜ[R] g₂) by simp]
      exact lieBracket_mem_lowerLieCentralSeries_two R (A ⊗[R] L) _ _
    | zero => simp
    | add _ _ _ _ ha hb => rw [TensorProduct.tmul_add]; exact Submodule.add_mem _ ha hb
    | smul r _ _ ha => rw [TensorProduct.tmul_smul]; exact Submodule.smul_mem _ r ha
end Prop68I
section Prop68IICounterexample
noncomputable section

/-- Witness right Leibniz algebra `R[X] × R[X]` with bracket `⁅(p₁, v₁), (p₂, v₂)⁆ =
(0, p₁ * p₂)` used to refute the unamended statement of Proposition 6.10(ii). -/
@[ext] structure PolyWitness (R : Type u) [CommRing R] where
  /-- First coordinate in `R[X]`. -/
  fst : Polynomial R
  /-- Second coordinate in `R[X]`. -/
  snd : Polynomial R

namespace PolyWitness
variable {R : Type u} [CommRing R]
instance instZero : Zero (PolyWitness R) := ⟨⟨0, 0⟩⟩
instance instAdd : Add (PolyWitness R) := ⟨fun x y ↦ ⟨x.fst + y.fst, x.snd + y.snd⟩⟩
instance instNeg : Neg (PolyWitness R) := ⟨fun x ↦ ⟨-x.fst, -x.snd⟩⟩
instance instSub : Sub (PolyWitness R) := ⟨fun x y ↦ ⟨x.fst - y.fst, x.snd - y.snd⟩⟩
instance instSMul : SMul R (PolyWitness R) := ⟨fun r x ↦ ⟨r • x.fst, r • x.snd⟩⟩
instance instBracket : Bracket (PolyWitness R) (PolyWitness R) := ⟨fun x y ↦ ⟨0, x.fst * y.fst⟩⟩
@[simp] theorem zero_fst : (0 : PolyWitness R).fst = 0 := rfl
@[simp] theorem zero_snd : (0 : PolyWitness R).snd = 0 := rfl
@[simp] theorem add_fst (x y : PolyWitness R) : (x + y).fst = x.fst + y.fst := rfl
@[simp] theorem add_snd (x y : PolyWitness R) : (x + y).snd = x.snd + y.snd := rfl
@[simp] theorem sub_fst (x y : PolyWitness R) : (x - y).fst = x.fst - y.fst := rfl
@[simp] theorem sub_snd (x y : PolyWitness R) : (x - y).snd = x.snd - y.snd := rfl
@[simp] theorem smul_fst (r : R) (x : PolyWitness R) : (r • x).fst = r • x.fst := rfl
@[simp] theorem smul_snd (r : R) (x : PolyWitness R) : (r • x).snd = r • x.snd := rfl
@[simp] theorem bracket_fst (x y : PolyWitness R) : ⁅x, y⁆.fst = 0 := rfl
@[simp] theorem bracket_snd (x y : PolyWitness R) : ⁅x, y⁆.snd = x.fst * y.fst := rfl

instance instAddCommGroup : AddCommGroup (PolyWitness R) where
  add_assoc _ _ _ := PolyWitness.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := PolyWitness.ext (zero_add _) (zero_add _)
  add_zero _ := PolyWitness.ext (add_zero _) (add_zero _)
  add_comm _ _ := PolyWitness.ext (add_comm _ _) (add_comm _ _)
  neg_add_cancel _ := PolyWitness.ext (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg _ _ := PolyWitness.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  nsmul := nsmulRec; zsmul := zsmulRec
instance instRightLeibnizRing : RightLeibnizRing (PolyWitness R) where
  add_lie _ _ _ := PolyWitness.ext (by simp) (by simp [add_mul])
  lie_add _ _ _ := PolyWitness.ext (by simp) (by simp [mul_add])
  lie_leibniz _ _ _ := PolyWitness.ext (by simp) (by simp)
instance instRightLeibnizAlgebra : RightLeibnizAlgebra R (PolyWitness R) where
  one_smul _ := PolyWitness.ext (one_smul _ _) (one_smul _ _)
  mul_smul _ _ _ := PolyWitness.ext (mul_smul _ _ _) (mul_smul _ _ _)
  smul_zero _ := PolyWitness.ext (smul_zero _) (smul_zero _)
  smul_add _ _ _ := PolyWitness.ext (smul_add _ _ _) (smul_add _ _ _)
  add_smul _ _ _ := PolyWitness.ext (add_smul _ _ _) (add_smul _ _ _)
  zero_smul _ := PolyWitness.ext (zero_smul _ _) (zero_smul _ _)
  smul_lie _ _ _ := PolyWitness.ext (by simp) (by simp [Polynomial.smul_eq_C_mul, mul_assoc])
  lie_smul _ _ _ := PolyWitness.ext (by simp) (by simp [Polynomial.smul_eq_C_mul, mul_left_comm])

@[simp] theorem lieBracket_fst (x y : PolyWitness R) : (lieBracket x y).fst = 0 := by
  rw [lieBracket_def]; simp
@[simp] theorem lieBracket_snd (x y : PolyWitness R) :
    (lieBracket x y).snd = 2 * (x.fst * y.fst) := by
  change x.fst * y.fst + y.fst * x.fst = 2 * (x.fst * y.fst); ring

/-- Multiplication by `f : R[X]` on both coordinates of `PolyWitness R` lies in `Γ^Lie`. -/
def mulBy (f : Polynomial R) : Module.End R (PolyWitness R) where
  toFun x := ⟨f * x.fst, f * x.snd⟩
  map_add' _ _ := PolyWitness.ext (mul_add _ _ _) (mul_add _ _ _)
  map_smul' _ _ := PolyWitness.ext (by simp [Polynomial.smul_eq_C_mul, mul_left_comm])
    (by simp [Polynomial.smul_eq_C_mul, mul_left_comm])
@[simp] theorem mulBy_fst (f : Polynomial R) (x : PolyWitness R) :
    (mulBy f x).fst = f * x.fst := rfl
@[simp] theorem mulBy_snd (f : Polynomial R) (x : PolyWitness R) :
    (mulBy f x).snd = f * x.snd := rfl
theorem mulBy_mem_lieCentroid (f : Polynomial R) :
    mulBy f ∈ lieCentroidSubalgebra R (PolyWitness R) := fun _ _ ↦
  ⟨PolyWitness.ext (by simp) (by simp only [lieBracket_snd, mulBy_fst, mulBy_snd]; ring),
   PolyWitness.ext (by simp) (by simp only [lieBracket_snd, mulBy_fst, mulBy_snd]; ring)⟩
end PolyWitness
section WitnessProofs
variable (K : Type u) [Field K]
theorem polyWitness_mem_lowerLieCentralSeries_two_iff (h2 : (2 : K) ≠ 0) (w : PolyWitness K) :
    w ∈ lowerLieCentralSeries K (PolyWitness K) ⊤ 2 ↔ w.fst = 0 := by
  refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
  · change w ∈ lieCommutator K (PolyWitness K) ⊤ ⊤ at hw; rw [lieCommutator_def] at hw
    induction hw using Submodule.span_induction with
    | mem _ h => obtain ⟨_, -, _, -, rfl⟩ := h; simp
    | zero => rfl
    | add _ _ _ _ ha hb => simp [ha, hb]
    | smul _ _ _ ha => simp [ha]
  · have hbr : lieBracket (⟨w.snd, 0⟩ : PolyWitness K) ⟨Polynomial.C (2 : K)⁻¹, 0⟩ = w := by
      refine PolyWitness.ext (by simp [hw]) ?_; simp only [PolyWitness.lieBracket_snd]
      rw [← Polynomial.C_ofNat 2, mul_left_comm, ← map_mul, mul_inv_cancel₀ h2, map_one, mul_one]
    rw [← hbr]; exact lieBracket_mem_lowerLieCentralSeries_two K (PolyWitness K) _ _

/-- `γ_2^Lie(PolyWitness K)` is cyclically generated as a `Γ^Lie(PolyWitness K)`-module
by `(0, 1)`. -/
theorem polyWitness_lowerLieCentralSeries_two_cyclic (h2 : (2 : K) ≠ 0) :
    ∃ s : Finset (lowerLieCentralSeries K (PolyWitness K) ⊤ 2),
      ∀ g ∈ lowerLieCentralSeries K (PolyWitness K) ⊤ 2,
        g ∈ Submodule.span K {w : PolyWitness K |
          ∃ ψ ∈ lieCentroidSubalgebra K (PolyWitness K), ∃ x ∈ s, ψ x.1 = w} := by
  have h01 : (⟨0, 1⟩ : PolyWitness K) ∈ lowerLieCentralSeries K (PolyWitness K) ⊤ 2 :=
    (polyWitness_mem_lowerLieCentralSeries_two_iff K h2 _).mpr rfl
  refine ⟨{⟨⟨0, 1⟩, h01⟩}, fun g hg ↦ Submodule.subset_span ⟨PolyWitness.mulBy g.snd,
    PolyWitness.mulBy_mem_lieCentroid g.snd, ⟨⟨0, 1⟩, h01⟩, Finset.mem_singleton_self _,
    PolyWitness.ext (by simp [(polyWitness_mem_lowerLieCentralSeries_two_iff K h2 g).mp hg])
      (by simp)⟩⟩

/-- Linear equivalence `K[X] ≃ₗ[K] γ_2^Lie(PolyWitness K)` sending `q ↦ (0, q)`. -/
def polyWitnessIdealEquiv (h2 : (2 : K) ≠ 0) :
    Polynomial K ≃ₗ[K] lowerLieCentralSeriesIdeal K (PolyWitness K) ⊤ 2 where
  toFun q := ⟨⟨0, q⟩, by
    have htop := lowerLieCentralSeriesIdeal_toSubmodule K (PolyWitness K) ⊤ 2
    rw [RightLeibnizIdeal.top_toSubmodule] at htop; rw [← RightLeibnizIdeal.mem_toSubmodule, htop]
    exact (polyWitness_mem_lowerLieCentralSeries_two_iff K h2 _).mpr rfl⟩
  map_add' _ _ := Subtype.ext (PolyWitness.ext (by simp) rfl)
  map_smul' _ _ := Subtype.ext (PolyWitness.ext (by simp) rfl)
  invFun w := w.1.snd
  left_inv _ := rfl
  right_inv w := Subtype.ext <| by
    have htop := lowerLieCentralSeriesIdeal_toSubmodule K (PolyWitness K) ⊤ 2
    rw [RightLeibnizIdeal.top_toSubmodule] at htop
    exact PolyWitness.ext ((polyWitness_mem_lowerLieCentralSeries_two_iff K h2 _).mp
      (htop ▸ w.2)).symm rfl

/-- Endomorphism on `K[X] ⊗ γ_2^Lie(PolyWitness K)` mapping `X^0 ⊗ (0, X^n) ↦ X^n ⊗ (0, X^n)`
and `X^(k+1) ⊗ w ↦ 0`, refuting the unamended statement of Proposition 6.10(ii). -/
def polyWitnessCounterexampleMap (h2 : (2 : K) ≠ 0) :
    Module.End K (Polynomial K ⊗[K] lowerLieCentralSeriesIdeal K (PolyWitness K) ⊤ 2) :=
  let W := lowerLieCentralSeriesIdeal K (PolyWitness K) ⊤ 2
  let bW : Module.Basis ℕ K W := (Polynomial.basisMonomials K).map (polyWitnessIdealEquiv K h2)
  TensorProduct.lift
    { toFun := fun p ↦ (Polynomial.lcoeff K 0 p) • bW.constr K fun n ↦ (Polynomial.X ^ n) ⊗ₜ[K] bW n
      map_add' := fun _ _ ↦ by simp [add_smul]
      map_smul' := fun _ _ ↦ by simp [smul_smul] }

theorem polyWitnessCounterexampleMap_mem_lieCentroid (h2 : (2 : K) ≠ 0) :
    polyWitnessCounterexampleMap K h2 ∈
      lieCentroidSubalgebra K
        (Polynomial K ⊗[K] lowerLieCentralSeriesIdeal K (PolyWitness K) ⊤ 2) := by
  refine mem_lieCentroidSubalgebra_tensor_of_tmul fun a₁ a₂ g₁ g₂ ↦ ?_
  have hbr0 : ∀ u v : Polynomial K ⊗[K]
      lowerLieCentralSeriesIdeal K (PolyWitness K) ⊤ 2, lieBracket u v = 0 := fun u v ↦ by
    refine u.inductionOn (fun _ _ ↦ ?_) fun _ _ h₁ h₂ ↦ by simp [add_lieBracket, h₁, h₂]
    refine v.inductionOn (fun _ _ ↦ ?_) fun _ _ h₁ h₂ ↦ by simp [lieBracket_add, h₁, h₂]
    simp [lieBracket_def, lowerLieCentralSeriesIdeal_two_bracket_eq_zero]
  simp [hbr0]

theorem polyWitnessCounterexampleMap_not_hasFiniteImage (h2 : (2 : K) ≠ 0) :
    ¬ HasFiniteImage (polyWitnessCounterexampleMap K h2) := by
  let W := lowerLieCentralSeriesIdeal K (PolyWitness K) ⊤ 2
  let bW : Module.Basis ℕ K W := (Polynomial.basisMonomials K).map (polyWitnessIdealEquiv K h2)
  intro hfin; obtain ⟨s, hs⟩ := hfin (1 : Polynomial K)
  let N : ℕ := s.sup Polynomial.natDegree + 1
  let proj : Polynomial K ⊗[K] W →ₗ[K] Polynomial K :=
    (TensorProduct.rid K (Polynomial K)).toLinearMap.comp ((bW.coord N).lTensor (Polynomial K))
  have hzero : (proj (polyWitnessCounterexampleMap K h2 ((1 : Polynomial K) ⊗ₜ[K] bW N))).coeff N =
      0 := by
    have hmem := hs (bW N)
    generalize polyWitnessCounterexampleMap K h2 ((1 : Polynomial K) ⊗ₜ[K] bW N) = z at hmem ⊢
    induction hmem using Submodule.span_induction with
    | mem _ hm =>
      obtain ⟨a', ha', w', rfl⟩ := hm
      have hdeg : a'.natDegree < N :=
        Nat.lt_succ_of_le (Finset.le_sup (f := Polynomial.natDegree) ha')
      simp [proj, Polynomial.coeff_eq_zero_of_natDegree_lt hdeg]
    | zero => simp
    | add _ _ _ _ ha hb => simp [map_add, ha, hb]
    | smul r _ _ ha => simp [map_smul, ha]
  have heval : polyWitnessCounterexampleMap K h2 ((1 : Polynomial K) ⊗ₜ[K] bW N) =
      (Polynomial.X ^ N) ⊗ₜ[K] bW N := by
    change ((Polynomial.lcoeff K 0 (1 : Polynomial K)) •
      (bW.constr K fun n ↦ ((Polynomial.X : Polynomial K) ^ n) ⊗ₜ[K] bW n)) (bW N) = _
    simp only [Polynomial.lcoeff_apply, AddMonoidAlgebra.coeff_one_zero, one_smul]
    rw [bW.constr_basis K]
  rw [heval] at hzero
  have hproj : proj ((Polynomial.X ^ N) ⊗ₜ[K] bW N) = Polynomial.X ^ N := by
    simp [proj, bW.coord_apply]
  rw [hproj, Polynomial.coeff_X_pow_self] at hzero; exact one_ne_zero hzero
end WitnessProofs
end
end Prop68IICounterexample
section Prop68IIAndIII
variable {R : Type u} {K : Type u} {A : Type v} {L : Type w}

/-- Every `Lie`-centroid map preserves `γ_2^Lie`. -/
theorem lieCentroid_maps_lowerLieCentralSeries_two [CommRing R] [RightLeibnizRing L]
    [RightLeibnizAlgebra R L] {φ : Module.End R L} (hφ : φ ∈ lieCentroidSubalgebra R L)
    {x : L} (hx : x ∈ lowerLieCentralSeries R L ⊤ 2) : φ x ∈ lowerLieCentralSeries R L ⊤ 2 := by
  change x ∈ lieCommutator R L ⊤ ⊤ at hx; rw [lieCommutator_def] at hx
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨g₁, -, g₂, -, rfl⟩ := h; rw [(hφ g₁ g₂).1]
    exact lieBracket_mem_lowerLieCentralSeries_two R L _ _
  | zero => simp
  | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul r _ _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha

private lemma exists_finset_of_mem_span_tensor {R A L : Type*} [CommRing R] [AddCommGroup A]
    [Module R A] [AddCommGroup L] [Module R L] {W : Submodule R L} {z : A ⊗[R] L}
    (hz : z ∈ Submodule.span R {u : A ⊗[R] L | ∃ a' : A, ∃ g' ∈ W, a' ⊗ₜ[R] g' = u}) :
    ∃ s : Finset A,
      z ∈ Submodule.span R {u : A ⊗[R] L | ∃ a' ∈ s, ∃ g' ∈ W, a' ⊗ₜ[R] g' = u} := by
  classical
  induction hz using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨a', g', hg', rfl⟩ := hm
    exact ⟨{a'}, Submodule.subset_span ⟨a', Finset.mem_singleton_self _, g', hg', rfl⟩⟩
  | zero => exact ⟨∅, by simp⟩
  | add _ _ _ _ ha hb =>
    obtain ⟨s₁, hs₁⟩ := ha; obtain ⟨s₂, hs₂⟩ := hb
    refine ⟨s₁ ∪ s₂, Submodule.add_mem _ (Submodule.span_mono ?_ hs₁) (Submodule.span_mono ?_ hs₂)⟩
    · rintro _ ⟨a', ha', g', hg', rfl⟩; exact ⟨a', Finset.mem_union_left s₂ ha', g', hg', rfl⟩
    · rintro _ ⟨a', ha', g', hg', rfl⟩; exact ⟨a', Finset.mem_union_right s₁ ha', g', hg', rfl⟩
  | smul r _ _ ha => obtain ⟨s₁, hs₁⟩ := ha; exact ⟨s₁, Submodule.smul_mem _ r hs₁⟩

private lemma map_id_mem_span_tensor {R A L : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    [AddCommGroup L] [Module R L] {W : Submodule R L} (s : Finset A) {ψ : Module.End R L}
    (hψ : ∀ w ∈ W, ψ w ∈ W) {z : A ⊗[R] L}
    (hz : z ∈ Submodule.span R {u : A ⊗[R] L | ∃ a' ∈ s, ∃ g' ∈ W, a' ⊗ₜ[R] g' = u}) :
    TensorProduct.map LinearMap.id ψ z ∈
      Submodule.span R {u : A ⊗[R] L | ∃ a' ∈ s, ∃ g' ∈ W, a' ⊗ₜ[R] g' = u} := by
  induction hz using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨a', ha', g', hg', rfl⟩ := hm
    exact Submodule.subset_span ⟨a', ha', ψ g', hψ g' hg', rfl⟩
  | zero => simp
  | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul r _ _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha

/-- **Proposition 6.10(ii) (repaired statement)**: if `γ_2^Lie(L)` is finitely generated as a
`Γ^Lie(L)`-module, then every `φ ∈ Γ^Lie(A ⊗ L)` has finite `γ_2^Lie(L)`-image inside
`A ⊗ γ_2^Lie(L)`. -/
theorem lieCentroid_hasFiniteLowerLieCentralSeriesImage [CommRing R] [CommRing A] [Algebra R A]
    [RightLeibnizRing L] [RightLeibnizAlgebra R L]
    (hfg : ∃ s : Finset (lowerLieCentralSeries R L ⊤ 2), ∀ g ∈ lowerLieCentralSeries R L ⊤ 2,
      g ∈ Submodule.span R {w : L | ∃ ψ ∈ lieCentroidSubalgebra R L, ∃ x ∈ s, ψ x.1 = w})
    {φ : Module.End R (A ⊗[R] L)} (hφ : φ ∈ lieCentroidSubalgebra R (A ⊗[R] L)) :
    HasFiniteSubmoduleImage (lowerLieCentralSeries R L ⊤ 2) φ := by
  classical
  obtain ⟨s, hs⟩ := hfg; intro a
  have him : ∀ x ∈ s, ∃ sx : Finset A, φ (a ⊗ₜ[R] x.1) ∈ Submodule.span R
      {z : A ⊗[R] L | ∃ a' ∈ sx, ∃ g' ∈ lowerLieCentralSeries R L ⊤ 2, a' ⊗ₜ[R] g' = z} := by
    intro x _; refine exists_finset_of_mem_span_tensor ?_
    rw [← lowerLieCentralSeries_two_tensor_eq_span]
    refine lieCentroid_maps_lowerLieCentralSeries_two hφ ?_
    rw [lowerLieCentralSeries_two_tensor_eq_span]; exact Submodule.subset_span ⟨a, x.1, x.2, rfl⟩
  choose sx hsx using him
  let s' : Finset A := s.attach.biUnion fun x ↦ sx x.1 x.2
  refine ⟨s', fun g hg ↦ ?_⟩
  have hgen := hs g hg; clear hg
  induction hgen using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨ψ, hψ, x, hx, rfl⟩ := hm
    have hcomm : φ (a ⊗ₜ[R] ψ x.1) = TensorProduct.map LinearMap.id ψ (φ (a ⊗ₜ[R] x.1)) := by
      change φ (TensorProduct.map LinearMap.id ψ (a ⊗ₜ[R] x.1)) = _
      refine lieCentroid_comm_on_lowerLieCentralSeries_two hφ
        (tensorEndMap_mem_lieCentroid_of_mem (assocCentroidSubalgebra R A).one_mem hψ) ?_
      rw [lowerLieCentralSeries_two_tensor_eq_span]; exact Submodule.subset_span ⟨a, x.1, x.2, rfl⟩
    rw [hcomm]
    refine map_id_mem_span_tensor s' (fun _ hw ↦ lieCentroid_maps_lowerLieCentralSeries_two hψ hw)
      (Submodule.span_mono ?_ (hsx x hx))
    rintro _ ⟨a', ha', g', hg', rfl⟩
    exact ⟨a', Finset.mem_biUnion.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, ha'⟩, g', hg', rfl⟩
  | zero => simp
  | add _ _ _ _ ha hb => rw [TensorProduct.tmul_add, map_add]; exact Submodule.add_mem _ ha hb
  | smul r _ _ ha => rw [TensorProduct.tmul_smul, map_smul]; exact Submodule.smul_mem _ r ha

/-- **Proposition 6.10(iii)**: if `γ_2^Lie(L) ≠ ⊥` and `Γ^Lie(L) = ⊥` (`K • Id`), then every
`φ ∈ Γ^Lie(A ⊗ L)` has finite `L`-image. -/
theorem hasFiniteImage_of_lieCentroidSubalgebra_eq_bot [Field K] [CommRing A] [Algebra K A]
    [RightLeibnizRing L] [RightLeibnizAlgebra K L]
    (hne : lowerLieCentralSeries K L ⊤ 2 ≠ ⊥) (hcent : lieCentroidSubalgebra K L = ⊥)
    {φ : Module.End K (A ⊗[K] L)} (hφ : φ ∈ lieCentroidSubalgebra K (A ⊗[K] L)) :
    HasFiniteImage φ := by
  refine mem_tensorEndSpan_hasFiniteImage ?_
  rw [← lieCentroidSubmodule_tensor_eq_tensorEndSpan hne hcent]; exact hφ
end Prop68IIAndIII
section Theorem69
variable {K : Type u} {L : Type w} [Field K] [RightLeibnizRing L] [RightLeibnizAlgebra K L]

/-- **Theorem 6.11**: for `R = K[x₁, ..., xₙ]`, `Γ^Lie(R ⊗ L) = Γ(R) ⊗̃ Γ^Lie(L)`. -/
theorem mvPolynomial_lieCentroidSubmodule_eq (n : ℕ)
    (hne : lowerLieCentralSeries K L ⊤ 2 ≠ ⊥) (hcent : lieCentroidSubalgebra K L = ⊥) :
    lieCentroidSubmodule K (MvPolynomial (Fin n) K ⊗[K] L) =
      tensorEndSpan K (MvPolynomial (Fin n) K) L
        (assocCentroidSubalgebra K (MvPolynomial (Fin n) K)).toSubmodule
        (lieCentroidSubmodule K L) :=
  lieCentroidSubmodule_tensor_eq_tensorEndSpan hne hcent

/-- **Theorem 6.11**: for `R = K[x₁, ..., xₙ]`, `Γ^Lie(R ⊗ L) ≃ₐ[K] R`. -/
noncomputable def mvPolynomial_lieCentroidTensorAlgEquiv (n : ℕ)
    (hne : lowerLieCentralSeries K L ⊤ 2 ≠ ⊥) (hcent : lieCentroidSubalgebra K L = ⊥) :
    lieCentroidSubalgebra K (MvPolynomial (Fin n) K ⊗[K] L) ≃ₐ[K] MvPolynomial (Fin n) K :=
  lieCentroidTensorAlgEquiv hne hcent
end Theorem69
end FiniteImageAndProp68
end Papers.arxiv_2107_08210
