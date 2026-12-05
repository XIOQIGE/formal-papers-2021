/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soon-Mo Jung, "Extension of isometries in
   real Hilbert spaces", arXiv:2112.13563 (v1), https://arxiv.org/abs/2112.13563. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_13563.CylindersAndIntervals

/-!
# Second-Order Extension of $d_a$-Isometries on Weighted Hilbert Spaces

This module formalizes Section 7 of Soon-Mo Jung, *"Extension of isometries in real Hilbert
spaces"* (`arXiv:2112.13563v1`).

We establish the linearity of the shifted iterated and second-order extensions on their closed
Hilbert subspaces, construct the bundled linear isometry `extTwoLinearIsometry`, prove the
second-order linear extension theorem, formalize the stabilization
`extIter E p r f n = extTwo E p f` for all $n \ge 2$, derive the orthonormal series representation
of $u - p$ and of the shifted extensions $(T_{-f(p)} \circ F_n \circ T_p)(u - p)$ on translated
basic cylinders and basic intervals, and prove the span-image equality
$\mathrm{GS}^n(E_2, f(p)) = F_n(\mathrm{GS}^n(E_1, p))$ for surjective $d_a$-isometries
$f : E_1 \to E_2$.

## Main declarations

* `Papers.arxiv_2112_13563.extIter_translated_isLinearMap`,
  `Papers.arxiv_2112_13563.extTwo_translated_isLinearMap`,
  `Papers.arxiv_2112_13563.extTwoLinearIsometry`,
  `Papers.arxiv_2112_13563.extTwo_linear_extension_thm`:
  linearity of shifted extensions, bundled `LinearIsometry` on `genSpanTwoSubmodule`, and the
  second-order extension theorem.
* `Papers.arxiv_2112_13563.extIter_eq_extTwo_of_two_le`:
  stabilization of $F_n$ to $F_2$ for all $n \ge 2$.
* `Papers.arxiv_2112_13563.genSpanIter_eq_genSpan_of_isTranslatedBasic`,
  `Papers.arxiv_2112_13563.hasSum_orthonormalBasisVec_of_isTranslatedBasic`,
  `Papers.arxiv_2112_13563.sub_eq_tsum_orthonormalBasisVec_of_isTranslatedBasic`,
  `Papers.arxiv_2112_13563.hasSum_translated_extIter_of_isTranslatedBasic`,
  `Papers.arxiv_2112_13563.translated_extIter_eq_tsum_of_isTranslatedBasic`,
  `Papers.arxiv_2112_13563.hasSum_translated_extTwo_of_isTranslatedBasic`,
  `Papers.arxiv_2112_13563.translated_extTwo_eq_tsum_of_isTranslatedBasic`:
  orthonormal basis expansions for $u - p$ and $(T_{-f(p)} \circ F_n \circ T_p)(u - p)$ on
  translated basic cylinders and intervals.
* `Papers.arxiv_2112_13563.genSpan_image_eq`,
  `Papers.arxiv_2112_13563.genSpanIter_image_eq`,
  `Papers.arxiv_2112_13563.genSpanTwo_image_eq`,
  `Papers.arxiv_2112_13563.isDaIsometry_extTwo`,
  `Papers.arxiv_2112_13563.surjOn_extTwo`,
  `Papers.arxiv_2112_13563.genSpanTwoSubmodule_image_eq`:
  image identities $\mathrm{GS}^n(E_2, f(p)) = F_n(\mathrm{GS}^n(E_1, p))$, surjectivity, and
  subspace-image identity for $F_2$.

## Source correspondence

* `main.tex` (`arXiv:2112.13563v1`, Section 7):
  - `thm:setahob`: `extIter_translated_isLinearMap`, `extTwo_translated_isLinearMap`,
    `extTwoLinearIsometry`, `extTwo_linear_extension_thm`
  - `thm:setyol`: `extIter_eq_extTwo_of_two_le`
  - `eq:2021-10-21-2`: `hasSum_orthonormalBasisVec_of_isTranslatedBasic`,
    `sub_eq_tsum_orthonormalBasisVec_of_isTranslatedBasic`
  - `thm:new4`: `hasSum_translated_extIter_of_isTranslatedBasic`,
    `translated_extIter_eq_tsum_of_isTranslatedBasic`,
    `hasSum_translated_extTwo_of_isTranslatedBasic`,
    `translated_extTwo_eq_tsum_of_isTranslatedBasic`
  - `thm:2018-11-7`: `genSpan_image_eq`, `genSpanIter_image_eq`, `genSpanTwo_image_eq`,
    `isDaIsometry_extTwo`, `surjOn_extTwo`, `genSpanTwoSubmodule_image_eq`

## Formalization Notes

None.
-/

@[expose] public noncomputable section

open Filter Set SequenceSpace
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2112_13563

variable {a : ℕ → ℝ} {ha : ∀ i, 0 < a i}

/-! ### Section 1: Linearity and linear-isometry API for `extIter` and `extTwo` -/

section SecondOrderLinearity

private lemma translated_sub_apply (g : MaSpace a ha → MaSpace a ha) (p q x : MaSpace a ha) :
    (translation (-q) ∘ g ∘ translation p) (x - p) = g x - q := by
  simp only [Function.comp_apply, translation_apply, sub_add_cancel]
  exact (sub_eq_add_neg (g x) q).symm

private lemma translated_extIter_apply (E : Set (MaSpace a ha)) (p : MaSpace a ha) (r : ℝ)
    (f : MaSpace a ha → MaSpace a ha) (n : ℕ) (x : MaSpace a ha) :
    (translation (-f p) ∘ extIter E p r f n ∘ translation p) x =
      extIter E p r f n (p + x) - f p := by
  simp only [Function.comp_apply, translation_apply]
  rw [add_comm x p, sub_eq_add_neg]

private lemma translated_extTwo_apply (E : Set (MaSpace a ha)) (p : MaSpace a ha)
    (f : MaSpace a ha → MaSpace a ha) (x : MaSpace a ha) :
    (translation (-f p) ∘ extTwo E p f ∘ translation p) x = extTwo E p f (p + x) - f p := by
  simp only [Function.comp_apply, translation_apply]
  rw [add_comm x p, sub_eq_add_neg]

/-- Bundled `IsLinearMap ℝ` predicate for `T_{-f(p)} ∘ F_n ∘ T_p` on `genSpanIterSubmodule` for
all `1 ≤ n`. -/
theorem extIter_translated_isLinearMap {E : Set (MaSpace a ha)} {p : MaSpace a ha} (hp : p ∈ E)
    {f : MaSpace a ha → MaSpace a ha} (hf : IsDaIsometryOn E f) {r : ℝ} (hr : 0 < r)
    {n : ℕ} (hn : 1 ≤ n) :
    IsLinearMap ℝ
      (fun x : genSpanIterSubmodule E p r hp hr hn ↦
        (translation (-f p) ∘ extIter E p r f n ∘ translation p) x.1) where
  map_add x y := extIter_translated_add hp hf hr hn x.2 y.2
  map_smul c x := extIter_translated_smul hp hf hr hn c x.2

/-- Additivity of `T_{-f(p)} ∘ F_2 ∘ T_p` on `genSpanTwoSubmodule E p hp`. -/
theorem extTwo_translated_add {E : Set (MaSpace a ha)} {p : MaSpace a ha} (hp : p ∈ E)
    {f : MaSpace a ha → MaSpace a ha} (hf : IsDaIsometryOn E f) {x y : MaSpace a ha}
    (hx : x ∈ genSpanTwoSubmodule E p hp) (hy : y ∈ genSpanTwoSubmodule E p hp) :
    (translation (-f p) ∘ extTwo E p f ∘ translation p) (x + y) =
      (translation (-f p) ∘ extTwo E p f ∘ translation p) x +
        (translation (-f p) ∘ extTwo E p f ∘ translation p) y := by
  have hx' : p + x ∈ genSpanTwo E p := (mem_genSpanTwoSubmodule_iff E p hp x).mp hx
  have hy' : p + y ∈ genSpanTwo E p := (mem_genSpanTwoSubmodule_iff E p hp y).mp hy
  have h := extTwo_translated_linear hp hf 1 1 hx' hy'
  simpa [add_sub_cancel_left] using h

/-- Scalar homogeneity of `T_{-f(p)} ∘ F_2 ∘ T_p` on `genSpanTwoSubmodule E p hp`. -/
theorem extTwo_translated_smul {E : Set (MaSpace a ha)} {p : MaSpace a ha} (hp : p ∈ E)
    {f : MaSpace a ha → MaSpace a ha} (hf : IsDaIsometryOn E f) (c : ℝ) {x : MaSpace a ha}
    (hx : x ∈ genSpanTwoSubmodule E p hp) :
    (translation (-f p) ∘ extTwo E p f ∘ translation p) (c • x) =
      c • (translation (-f p) ∘ extTwo E p f ∘ translation p) x := by
  have hx' : p + x ∈ genSpanTwo E p := (mem_genSpanTwoSubmodule_iff E p hp x).mp hx
  have h := extTwo_translated_linear hp hf c 0 hx' (mem_genSpanTwo_self hp)
  simpa [add_sub_cancel_left] using h

/-- `T_{-f(p)} ∘ F_2 ∘ T_p` preserves `0`. -/
theorem extTwo_translated_zero {E : Set (MaSpace a ha)} {p : MaSpace a ha} (hp : p ∈ E)
    {f : MaSpace a ha → MaSpace a ha} (hf : IsDaIsometryOn E f) :
    (translation (-f p) ∘ extTwo E p f ∘ translation p) 0 = 0 := by
  simp [Function.comp_apply, translation_apply, extTwo_self hp hf]

/-- Bundled `IsLinearMap ℝ` predicate for `T_{-f(p)} ∘ F_2 ∘ T_p` on `genSpanTwoSubmodule`. -/
theorem extTwo_translated_isLinearMap {E : Set (MaSpace a ha)} {p : MaSpace a ha} (hp : p ∈ E)
    {f : MaSpace a ha → MaSpace a ha} (hf : IsDaIsometryOn E f) :
    IsLinearMap ℝ
      (fun x : genSpanTwoSubmodule E p hp ↦
        (translation (-f p) ∘ extTwo E p f ∘ translation p) x.1) where
  map_add x y := extTwo_translated_add hp hf x.2 y.2
  map_smul c x := extTwo_translated_smul hp hf c x.2

/-- The shifted second-order extension `T_{-f(p)} ∘ F_2 ∘ T_p` as a bundled `LinearIsometry`
from `genSpanTwoSubmodule E p hp` into `MaSpace a ha`. -/
def extTwoLinearIsometry (E : Set (MaSpace a ha)) (p : MaSpace a ha) (hp : p ∈ E)
    (f : MaSpace a ha → MaSpace a ha) (hf : IsDaIsometryOn E f) :
    genSpanTwoSubmodule E p hp →ₗᵢ[ℝ] MaSpace a ha where
  toFun x := extTwo E p f (p + x.1) - f p
  map_add' x y := by
    rw [Submodule.coe_add, ← translated_extTwo_apply, ← translated_extTwo_apply,
      ← translated_extTwo_apply]
    exact extTwo_translated_add hp hf x.2 y.2
  map_smul' c x := by
    rw [Submodule.coe_smul, RingHom.id_apply, ← translated_extTwo_apply,
      ← translated_extTwo_apply]
    exact extTwo_translated_smul hp hf c x.2
  norm_map' x := by
    have hx : p + x.1 ∈ genSpanTwo E p := (mem_genSpanTwoSubmodule_iff E p hp x.1).mp x.2
    have hdist := (isDaIsometryOn_iff _ _).mp (isDaIsometryOn_extTwo hp hf)
      (p + x.1) hx p (mem_genSpanTwo_self hp)
    rw [extTwo_self hp hf, dist_eq_norm, dist_eq_norm, add_sub_cancel_left] at hdist
    exact hdist

/-- Evaluation of `extTwoLinearIsometry`. -/
theorem extTwoLinearIsometry_apply (E : Set (MaSpace a ha)) (p : MaSpace a ha) (hp : p ∈ E)
    (f : MaSpace a ha → MaSpace a ha) (hf : IsDaIsometryOn E f)
    (x : genSpanTwoSubmodule E p hp) :
    extTwoLinearIsometry E p hp f hf x = extTwo E p f (p + x.1) - f p :=
  rfl

/-- Relating `extTwoLinearIsometry` to `T_{-f(p)} ∘ F_2 ∘ T_p`. -/
theorem extTwoLinearIsometry_eq_translated (E : Set (MaSpace a ha)) (p : MaSpace a ha)
    (hp : p ∈ E) (f : MaSpace a ha → MaSpace a ha) (hf : IsDaIsometryOn E f)
    (x : genSpanTwoSubmodule E p hp) :
    extTwoLinearIsometry E p hp f hf x =
      (translation (-f p) ∘ extTwo E p f ∘ translation p) x.1 :=
  (translated_extTwo_apply E p f x.1).symm

/-- Evaluating `extTwoLinearIsometry` on `u - p` for `u ∈ genSpanTwo E p`. -/
theorem extTwoLinearIsometry_apply_sub (E : Set (MaSpace a ha)) (p : MaSpace a ha) (hp : p ∈ E)
    (f : MaSpace a ha → MaSpace a ha) (hf : IsDaIsometryOn E f) {u : MaSpace a ha}
    (hu : u ∈ genSpanTwo E p) :
    extTwoLinearIsometry E p hp f hf ⟨u - p, (mem_genSpanTwo_iff_sub_mem E p hp u).mp hu⟩ =
      extTwo E p f u - f p := by
  have hsub : p + (u - p) = u := by abel
  rw [extTwoLinearIsometry_apply, hsub]

/-- Evaluating `extTwoLinearIsometry` on `y - p` for `y ∈ E`. -/
theorem extTwoLinearIsometry_apply_of_mem (E : Set (MaSpace a ha)) (p : MaSpace a ha)
    (hp : p ∈ E) (f : MaSpace a ha → MaSpace a ha) (hf : IsDaIsometryOn E f) {y : MaSpace a ha}
    (hy : y ∈ E) :
    extTwoLinearIsometry E p hp f hf
        ⟨y - p, (mem_genSpanTwo_iff_sub_mem E p hp y).mp (subset_genSpanTwo hp hy)⟩ =
      f y - f p := by
  rw [extTwoLinearIsometry_apply_sub E p hp f hf (subset_genSpanTwo hp hy),
    extTwo_apply_of_mem hp hf hy]

/-- Expressing `extTwo E p f u` via `extTwoLinearIsometry`. -/
theorem extTwo_eq_add_linearIsometry (E : Set (MaSpace a ha)) (p : MaSpace a ha) (hp : p ∈ E)
    (f : MaSpace a ha → MaSpace a ha) (hf : IsDaIsometryOn E f) {u : MaSpace a ha}
    (hu : u ∈ genSpanTwo E p) :
    extTwo E p f u =
      f p + extTwoLinearIsometry E p hp f hf
        ⟨u - p, (mem_genSpanTwo_iff_sub_mem E p hp u).mp hu⟩ := by
  rw [extTwoLinearIsometry_apply_sub E p hp f hf hu]
  abel

/-- Bundled second-order extension theorem: `extTwo E p f` is a $d_a$-isometry on
$\mathrm{GS}^2(E, p)$ whose shift `T_{-f(p)} ∘ F_2 ∘ T_p` is linear on `genSpanTwoSubmodule E p hp`,
extending both `firstOrderExt E p f` on $\mathrm{GS}(E, p)$ and `f` on `E`. -/
theorem extTwo_linear_extension_thm {E : Set (MaSpace a ha)} {p : MaSpace a ha} (hp : p ∈ E)
    {f : MaSpace a ha → MaSpace a ha} (hf : IsDaIsometryOn E f) :
    IsDaIsometryOn (genSpanTwo E p) (extTwo E p f) ∧
      IsLinearMap ℝ
        (fun x : genSpanTwoSubmodule E p hp ↦
          (translation (-f p) ∘ extTwo E p f ∘ translation p) x.1) ∧
      Set.EqOn (extTwo E p f) (firstOrderExt E p f) (genSpan E p) ∧
      Set.EqOn (extTwo E p f) f E :=
  ⟨isDaIsometryOn_extTwo hp hf,
   extTwo_translated_isLinearMap hp hf,
   extTwo_eq_firstOrderExt_of_mem hp hf,
   extTwo_eq_of_mem hp hf⟩

end SecondOrderLinearity

/-! ### Section 2: Stabilization of higher-order extensions -/

section Stabilization

/-- Radius-independent stabilization of `genSpanIter E p r n` to `genSpanTwo E p` for all
`2 ≤ n`. -/
theorem genSpanIter_eq_genSpanTwo_of_two_le {E : Set (MaSpace a ha)} {p : MaSpace a ha}
    (hp : p ∈ E) {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 2 ≤ n) :
    genSpanIter E p r n = genSpanTwo E p :=
  (genSpanIter_eq_two_of_two_le hp hr hn).trans (genSpanTwo_eq_genSpanIter hp hr).symm

/-- Stabilization of the iterated extension $F_n$ to $F_2$ for all `2 ≤ n`. -/
theorem extIter_eq_extTwo_of_two_le {E : Set (MaSpace a ha)} {p : MaSpace a ha} (hp : p ∈ E)
    {f : MaSpace a ha → MaSpace a ha} (hf : IsDaIsometryOn E f) {r : ℝ} (hr : 0 < r)
    {n : ℕ} (hn : 2 ≤ n) : extIter E p r f n = extTwo E p f :=
  (extIter_eq_two_of_two_le hp hf hr hn).trans (extTwo_eq_extIter hp hf hr).symm

end Stabilization

/-! ### Section 3: Orthonormal series expansions on translated basic sets -/

section TranslatedBasicSeries

/-- For a translated basic cylinder or basic interval $J$ with $p \in J$,
$\mathrm{GS}^n(J, p) = \mathrm{GS}(J, p)$ for all `1 ≤ n`. -/
theorem genSpanIter_eq_genSpan_of_isTranslatedBasic {J : Set (MaSpace a ha)}
    (hJ : IsTranslatedBasic J) {p : MaSpace a ha} (hp : p ∈ J) {r : ℝ} (hr : 0 < r)
    {n : ℕ} (hn : 1 ≤ n) : genSpanIter J p r n = genSpan J p := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · exact genSpanIter_one J p r
  · rw [genSpanIter_eq_two_of_two_le hp hr hgt, ← genSpanTwo_eq_genSpanIter hp hr,
      genSpanTwo_eq_genSpan_of_isTranslatedBasic hJ hp]

/-- Orthonormal basis series expansion of `u - p` supported on `indexSet J` for `u ∈ genSpan J p`
when `J` is a translated basic cylinder or interval with `p ∈ J`. -/
theorem hasSum_orthonormalBasisVec_genSpan_of_isTranslatedBasic {J : Set (MaSpace a ha)}
    (hJ : IsTranslatedBasic J) {p : MaSpace a ha} (hp : p ∈ J) {u : MaSpace a ha}
    (hu : u ∈ genSpan J p) :
    HasSum (fun i : ℕ ↦ @ite _ (i ∈ indexSet J) (Classical.propDecidable _)
        (⟪u - p, orthonormalBasisVec a ha i⟫_ℝ • orthonormalBasisVec a ha i) 0)
      (u - p) := by
  classical
  have hcoord : ∀ i, i ∉ indexSet J → u i = p i := by
    rw [genSpan_eq_setOf_forall_coord_eq_of_isTranslatedBasic hJ hp] at hu
    exact hu
  refine (hasSum_orthonormalBasisVec (u - p)).congr_fun fun i ↦ ?_
  split_ifs with hi
  · rfl
  · rw [inner_orthonormalBasisVec_right, WeightedLp.sub_apply, hcoord i hi, sub_self, mul_zero,
      zero_smul]

/-- Orthonormal basis series expansion of `u - p` supported on `indexSet J` for
`u ∈ genSpanIter J p r n` (`1 ≤ n`) when `J` is a translated basic cylinder or interval. -/
theorem hasSum_orthonormalBasisVec_of_isTranslatedBasic {J : Set (MaSpace a ha)}
    (hJ : IsTranslatedBasic J) {p : MaSpace a ha} (hp : p ∈ J) {r : ℝ} (hr : 0 < r)
    {n : ℕ} (hn : 1 ≤ n) {u : MaSpace a ha} (hu : u ∈ genSpanIter J p r n) :
    HasSum (fun i : ℕ ↦ @ite _ (i ∈ indexSet J) (Classical.propDecidable _)
        (⟪u - p, orthonormalBasisVec a ha i⟫_ℝ • orthonormalBasisVec a ha i) 0)
      (u - p) := by
  rw [genSpanIter_eq_genSpan_of_isTranslatedBasic hJ hp hr hn] at hu
  exact hasSum_orthonormalBasisVec_genSpan_of_isTranslatedBasic hJ hp hu

/-- `tsum` form of `hasSum_orthonormalBasisVec_of_isTranslatedBasic`. -/
theorem sub_eq_tsum_orthonormalBasisVec_of_isTranslatedBasic {J : Set (MaSpace a ha)}
    (hJ : IsTranslatedBasic J) {p : MaSpace a ha} (hp : p ∈ J) {r : ℝ} (hr : 0 < r)
    {n : ℕ} (hn : 1 ≤ n) {u : MaSpace a ha} (hu : u ∈ genSpanIter J p r n) :
    u - p = ∑' i : ℕ, @ite _ (i ∈ indexSet J) (Classical.propDecidable _)
      (⟪u - p, orthonormalBasisVec a ha i⟫_ℝ • orthonormalBasisVec a ha i) 0 :=
  (hasSum_orthonormalBasisVec_of_isTranslatedBasic hJ hp hr hn hu).tsum_eq.symm

/-- Orthonormal basis series expansion of `u - p` supported on `indexSet J` for
`u ∈ genSpanTwo J p` when `J` is a translated basic cylinder or interval. -/
theorem hasSum_orthonormalBasisVec_genSpanTwo_of_isTranslatedBasic {J : Set (MaSpace a ha)}
    (hJ : IsTranslatedBasic J) {p : MaSpace a ha} (hp : p ∈ J) {u : MaSpace a ha}
    (hu : u ∈ genSpanTwo J p) :
    HasSum (fun i : ℕ ↦ @ite _ (i ∈ indexSet J) (Classical.propDecidable _)
        (⟪u - p, orthonormalBasisVec a ha i⟫_ℝ • orthonormalBasisVec a ha i) 0)
      (u - p) := by
  rw [genSpanTwo_eq_genSpan_of_isTranslatedBasic hJ hp] at hu
  exact hasSum_orthonormalBasisVec_genSpan_of_isTranslatedBasic hJ hp hu

/-- `tsum` form of `hasSum_orthonormalBasisVec_genSpanTwo_of_isTranslatedBasic`. -/
theorem sub_eq_tsum_orthonormalBasisVec_genSpanTwo_of_isTranslatedBasic {J : Set (MaSpace a ha)}
    (hJ : IsTranslatedBasic J) {p : MaSpace a ha} (hp : p ∈ J) {u : MaSpace a ha}
    (hu : u ∈ genSpanTwo J p) :
    u - p = ∑' i : ℕ, @ite _ (i ∈ indexSet J) (Classical.propDecidable _)
      (⟪u - p, orthonormalBasisVec a ha i⟫_ℝ • orthonormalBasisVec a ha i) 0 :=
  (hasSum_orthonormalBasisVec_genSpanTwo_of_isTranslatedBasic hJ hp hu).tsum_eq.symm

/-- Series representation of `(T_{-f(p)} ∘ F_n ∘ T_p)(u - p)` along the orthonormal basis for any
translated basic cylinder or basic interval $J$, $1 \le n$, and $u \in \mathrm{GS}^n(J, p)$. -/
theorem hasSum_translated_extIter_of_isTranslatedBasic {J : Set (MaSpace a ha)}
    (hJ : IsTranslatedBasic J) {p : MaSpace a ha} (hp : p ∈ J)
    {f : MaSpace a ha → MaSpace a ha} (hf : IsDaIsometryOn J f) {r : ℝ} (hr : 0 < r)
    {n : ℕ} (hn : 1 ≤ n) {u : MaSpace a ha} (hu : u ∈ genSpanIter J p r n) :
    HasSum (fun i : ℕ ↦ @ite _ (i ∈ indexSet J) (Classical.propDecidable _)
        (⟪u - p, orthonormalBasisVec a ha i⟫_ℝ •
          ((a i)⁻¹ • (translation (-f p) ∘ extIter J p r f n ∘ translation p)
            (basisVec a ha i))) 0)
      ((translation (-f p) ∘ extIter J p r f n ∘ translation p) (u - p)) := by
  classical
  let S := genSpanIterSubmodule J p r hp hr hn
  have hbasis : ∀ i : ℕ, i ∈ indexSet J → basisVec a ha i ∈ S := by
    intro i hi
    have hmem : p + (1 : ℝ) • basisVec a ha i ∈ genSpan J p :=
      add_smul_basisVec_mem_genSpan hp hi 1
    rw [one_smul, ← genSpanIter_eq_genSpan_of_isTranslatedBasic hJ hp hr hn] at hmem
    exact (mem_genSpanIterSubmodule_iff J p r hp hr hn _).mpr hmem
  have huS : u - p ∈ S := (mem_genSpanIter_iff_sub_mem J p r hp hr hn u).mp hu
  let g : ℕ → S := fun i ↦
    if hi : i ∈ indexSet J then
      ⟪u - p, orthonormalBasisVec a ha i⟫_ℝ • ((a i)⁻¹ • ⟨basisVec a ha i, hbasis i hi⟩)
    else 0
  have hhas_base := hasSum_orthonormalBasisVec_of_isTranslatedBasic hJ hp hr hn hu
  have hg_coe : (fun i : ℕ ↦ (g i : MaSpace a ha)) =
      fun i : ℕ ↦ @ite _ (i ∈ indexSet J) (Classical.propDecidable _)
        (⟪u - p, orthonormalBasisVec a ha i⟫_ℝ • orthonormalBasisVec a ha i) 0 := by
    funext i
    dsimp only [g]
    split_ifs with hi
    · rw [Submodule.coe_smul, Submodule.coe_smul, orthonormalBasisVec_eq_smul]
    · rfl
  have hg_sum : HasSum g ⟨u - p, huS⟩ := by
    change Tendsto (fun s : Finset ℕ ↦ ∑ i ∈ s, g i) atTop (nhds ⟨u - p, huS⟩)
    rw [tendsto_subtype_rng]
    have hcoe_sum : (fun s : Finset ℕ ↦ ((∑ i ∈ s, g i : S) : MaSpace a ha)) =
        fun s : Finset ℕ ↦ ∑ i ∈ s, @ite _ (i ∈ indexSet J) (Classical.propDecidable _)
          (⟪u - p, orthonormalBasisVec a ha i⟫_ℝ • orthonormalBasisVec a ha i) 0 := by
      funext s
      rw [Submodule.coe_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact congrFun hg_coe i
    rw [hcoe_sum]
    exact hhas_base
  let L := extIterLinearIsometry J p r hp hr hn f hf
  have hmap : HasSum (fun i : ℕ ↦ L (g i)) (L ⟨u - p, huS⟩) :=
    hg_sum.map L.toLinearMap.toAddMonoidHom L.continuous
  have hL_target : L ⟨u - p, huS⟩ =
      (translation (-f p) ∘ extIter J p r f n ∘ translation p) (u - p) := by
    rw [extIterLinearIsometry_apply, translated_extIter_apply]
  have hL_term : (fun i : ℕ ↦ L (g i)) =
      fun i : ℕ ↦ @ite _ (i ∈ indexSet J) (Classical.propDecidable _)
        (⟪u - p, orthonormalBasisVec a ha i⟫_ℝ •
          ((a i)⁻¹ • (translation (-f p) ∘ extIter J p r f n ∘ translation p)
            (basisVec a ha i))) 0 := by
    funext i
    dsimp only [g]
    split_ifs with hi
    · rw [L.map_smul, L.map_smul]
      dsimp only [L]
      rw [extIterLinearIsometry_apply, translated_extIter_apply]
    · exact L.map_zero
  rwa [hL_target, hL_term] at hmap

/-- `tsum` form of `hasSum_translated_extIter_of_isTranslatedBasic`. -/
theorem translated_extIter_eq_tsum_of_isTranslatedBasic {J : Set (MaSpace a ha)}
    (hJ : IsTranslatedBasic J) {p : MaSpace a ha} (hp : p ∈ J)
    {f : MaSpace a ha → MaSpace a ha} (hf : IsDaIsometryOn J f) {r : ℝ} (hr : 0 < r)
    {n : ℕ} (hn : 1 ≤ n) {u : MaSpace a ha} (hu : u ∈ genSpanIter J p r n) :
    (translation (-f p) ∘ extIter J p r f n ∘ translation p) (u - p) =
      ∑' i : ℕ, @ite _ (i ∈ indexSet J) (Classical.propDecidable _)
        (⟪u - p, orthonormalBasisVec a ha i⟫_ℝ •
          ((a i)⁻¹ • (translation (-f p) ∘ extIter J p r f n ∘ translation p)
            (basisVec a ha i))) 0 :=
  (hasSum_translated_extIter_of_isTranslatedBasic hJ hp hf hr hn hu).tsum_eq.symm

/-- Series representation of `(T_{-f(p)} ∘ F_2 ∘ T_p)(u - p)` along the orthonormal basis for any
translated basic cylinder or basic interval $J$ and $u \in \mathrm{GS}^2(J, p)$. -/
theorem hasSum_translated_extTwo_of_isTranslatedBasic {J : Set (MaSpace a ha)}
    (hJ : IsTranslatedBasic J) {p : MaSpace a ha} (hp : p ∈ J)
    {f : MaSpace a ha → MaSpace a ha} (hf : IsDaIsometryOn J f) {u : MaSpace a ha}
    (hu : u ∈ genSpanTwo J p) :
    HasSum (fun i : ℕ ↦ @ite _ (i ∈ indexSet J) (Classical.propDecidable _)
        (⟪u - p, orthonormalBasisVec a ha i⟫_ℝ •
          ((a i)⁻¹ • (translation (-f p) ∘ extTwo J p f ∘ translation p)
            (basisVec a ha i))) 0)
      ((translation (-f p) ∘ extTwo J p f ∘ translation p) (u - p)) := by
  rw [genSpanTwo_def] at hu
  rw [extTwo_def]
  exact hasSum_translated_extIter_of_isTranslatedBasic hJ hp hf zero_lt_one (by decide) hu

/-- `tsum` form of `hasSum_translated_extTwo_of_isTranslatedBasic`. -/
theorem translated_extTwo_eq_tsum_of_isTranslatedBasic {J : Set (MaSpace a ha)}
    (hJ : IsTranslatedBasic J) {p : MaSpace a ha} (hp : p ∈ J)
    {f : MaSpace a ha → MaSpace a ha} (hf : IsDaIsometryOn J f) {u : MaSpace a ha}
    (hu : u ∈ genSpanTwo J p) :
    (translation (-f p) ∘ extTwo J p f ∘ translation p) (u - p) =
      ∑' i : ℕ, @ite _ (i ∈ indexSet J) (Classical.propDecidable _)
        (⟪u - p, orthonormalBasisVec a ha i⟫_ℝ •
          ((a i)⁻¹ • (translation (-f p) ∘ extTwo J p f ∘ translation p)
            (basisVec a ha i))) 0 :=
  (hasSum_translated_extTwo_of_isTranslatedBasic hJ hp hf hu).tsum_eq.symm

end TranslatedBasicSeries

/-! ### Section 4: Image of generalized linear spans under extensions -/

section SpanImage

private lemma isDaIsometryOn_inter_ball {S : Set (MaSpace a ha)} {p : MaSpace a ha} {r : ℝ}
    {g : MaSpace a ha → MaSpace a ha} (hg : IsDaIsometryOn S g) :
    IsDaIsometryOn (S ∩ Metric.ball p r) g :=
  (isDaIsometryOn_iff _ _).mpr fun x hx y hy ↦ (isDaIsometryOn_iff _ _).mp hg x hx.1 y hy.1

/-- For any surjective $d_a$-isometry $f : E_1 \to E_2$ and $p \in E_1$,
$\mathrm{GS}(E_2, f(p)) = F(\mathrm{GS}(E_1, p))$. -/
theorem genSpan_image_eq {E₁ E₂ : Set (MaSpace a ha)} {p : MaSpace a ha} (hp : p ∈ E₁)
    {f : MaSpace a ha → MaSpace a ha} (hf : IsDaIsometry E₁ E₂ f)
    (hsurj : Set.SurjOn f E₁ E₂) :
    genSpan E₂ (f p) = (firstOrderExt E₁ p f) '' genSpan E₁ p := by
  ext y
  constructor
  · intro hy
    rw [mem_genSpan_iff] at hy
    obtain ⟨m, yRep, α, hyRep, hlim_y⟩ := hy
    choose xRep hxRep_mem hxRep_eq using fun i j ↦ hsurj (hyRep i j)
    have himg_eq :
        (fun N : ℕ ↦ genSpanPartialSumImage p f xRep α N) =
          fun N : ℕ ↦ genSpanPartialSum (f p) yRep α N := by
      funext N
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [translated_sub_apply, hxRep_eq i j]
    have hcauchy_img : CauchySeq (fun N : ℕ ↦ genSpanPartialSumImage p f xRep α N) := by
      rw [himg_eq]
      exact hlim_y.cauchySeq
    have hcauchy_src : CauchySeq (fun N : ℕ ↦ genSpanPartialSum p xRep α N) := by
      rw [Metric.cauchySeq_iff] at hcauchy_img ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hcauchy_img ε hε
      refine ⟨N, fun n₁ hn₁ n₂ hn₂ ↦ ?_⟩
      have hsq := norm_sq_sub_genSpanPartialSum_image hf.2 hp n₁ n₂ hxRep_mem α hxRep_mem α
      have hnorm :
          ‖genSpanPartialSum p xRep α n₁ - genSpanPartialSum p xRep α n₂‖ =
            ‖genSpanPartialSumImage p f xRep α n₁ - genSpanPartialSumImage p f xRep α n₂‖ :=
        (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq.symm
      rw [dist_eq_norm, hnorm, ← dist_eq_norm]
      exact hN n₁ hn₁ n₂ hn₂
    obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hcauchy_src
    have hrep_x : IsGenSpanRep E₁ p m xRep α ((p + v) - p) := by
      refine ⟨hxRep_mem, ?_⟩
      rwa [add_sub_cancel_left]
    have hx_mem : p + v ∈ genSpan E₁ p :=
      (mem_genSpan_iff E₁ p (p + v)).mpr ⟨m, xRep, α, hrep_x⟩
    have hlim_img :
        Tendsto (fun N : ℕ ↦ genSpanPartialSumImage p f xRep α N) atTop (nhds (y - f p)) := by
      rwa [himg_eq]
    have heq : firstOrderExt E₁ p f (p + v) = y := by
      rw [firstOrderExt_eq_of_tendsto hp hf.2 hrep_x hlim_img]
      abel
    exact ⟨p + v, hx_mem, heq⟩
  · rintro ⟨x, hx, rfl⟩
    rw [mem_genSpan_iff] at hx ⊢
    obtain ⟨m, xRep, α, hrep⟩ := hx
    have hlim := tendsto_firstOrderExt_of_isGenSpanRep hp hf.2 hrep
    refine ⟨m, fun i j ↦ f (xRep i j), α, fun i j ↦ hf.1 (hrep.1 i j), ?_⟩
    have hterm :
        (fun N : ℕ ↦ ∑ i : Fin (m + 1), ∑ j ∈ Finset.range N,
          α i j • (f (xRep i j) - f p)) =
          fun N : ℕ ↦ ∑ i : Fin (m + 1), ∑ j ∈ Finset.range N,
            α i j • (translation (-f p) ∘ f ∘ translation p) (xRep i j - p) := by
      funext N
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [translated_sub_apply]
    rw [hterm]
    rwa [translated_sub_apply] at hlim

/-- `firstOrderExt E₁ p f` is a `d_a`-isometry from `genSpan E₁ p` to `genSpan E₂ (f p)`. -/
theorem isDaIsometry_firstOrderExt {E₁ E₂ : Set (MaSpace a ha)} {p : MaSpace a ha} (hp : p ∈ E₁)
    {f : MaSpace a ha → MaSpace a ha} (hf : IsDaIsometry E₁ E₂ f)
    (hsurj : Set.SurjOn f E₁ E₂) :
    IsDaIsometry (genSpan E₁ p) (genSpan E₂ (f p)) (firstOrderExt E₁ p f) := by
  rw [isDaIsometry_iff]
  refine ⟨fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
  · rw [genSpan_image_eq hp hf hsurj]
    exact ⟨x, hx, rfl⟩
  · exact (isDaIsometryOn_iff _ _).mp (isDaIsometryOn_firstOrderExt hp hf.2) x hx y hy

/-- `firstOrderExt E₁ p f` maps `genSpan E₁ p` surjectively onto `genSpan E₂ (f p)`. -/
theorem surjOn_firstOrderExt {E₁ E₂ : Set (MaSpace a ha)} {p : MaSpace a ha} (hp : p ∈ E₁)
    {f : MaSpace a ha → MaSpace a ha} (hf : IsDaIsometry E₁ E₂ f)
    (hsurj : Set.SurjOn f E₁ E₂) :
    Set.SurjOn (firstOrderExt E₁ p f) (genSpan E₁ p) (genSpan E₂ (f p)) :=
  (genSpan_image_eq hp hf hsurj).subset

/-- For any surjective $d_a$-isometry $f : E_1 \to E_2$, $p \in E_1$, $r > 0$, and
$n \in \mathbb{N}$, $\mathrm{GS}^n(E_2, f(p)) = F_n(\mathrm{GS}^n(E_1, p))$. -/
theorem genSpanIter_image_eq {E₁ E₂ : Set (MaSpace a ha)} {p : MaSpace a ha} (hp : p ∈ E₁)
    {f : MaSpace a ha → MaSpace a ha} (hf : IsDaIsometry E₁ E₂ f) (hsurj : Set.SurjOn f E₁ E₂)
    {r : ℝ} (hr : 0 < r) (n : ℕ) :
    genSpanIter E₂ (f p) r n = (extIter E₁ p r f n) '' genSpanIter E₁ p r n := by
  induction n with
  | zero =>
    rw [genSpanIter_zero, genSpanIter_zero, extIter_zero]
    exact Set.Subset.antisymm hsurj hf.1.image_subset
  | succ n ih =>
    cases n with
    | zero =>
      rw [genSpanIter_one, genSpanIter_one, extIter_one]
      exact genSpan_image_eq hp hf hsurj
    | succ m =>
      let S₁ := genSpanIter E₁ p r (m + 1) ∩ Metric.ball p r
      let S₂ := genSpanIter E₂ (f p) r (m + 1) ∩ Metric.ball (f p) r
      let g := extIter E₁ p r f (m + 1)
      have hpS₁ : p ∈ S₁ := ⟨mem_genSpanIter_self hp hr (m + 1), Metric.mem_ball_self hr⟩
      have hgp : g p = f p := extIter_self hp hf.2 hr (m + 1)
      have hg_on : IsDaIsometryOn S₁ g :=
        isDaIsometryOn_inter_ball (isDaIsometryOn_extIter hp hf.2 hr (m + 1))
      have hg_maps : Set.MapsTo g S₁ S₂ := by
        intro x hx
        refine ⟨?_, ?_⟩
        · rw [ih]
          exact ⟨x, hx.1, rfl⟩
        · rw [Metric.mem_ball, ← hgp, (isDaIsometryOn_iff _ _).mp hg_on x hx p hpS₁]
          exact hx.2
      have hg_surj : Set.SurjOn g S₁ S₂ := by
        intro y hy
        have hy₁ : y ∈ g '' genSpanIter E₁ p r (m + 1) := by
          rw [← ih]
          exact hy.1
        obtain ⟨x, hx, rfl⟩ := hy₁
        have hx_ball : x ∈ Metric.ball p r := by
          rw [Metric.mem_ball, ← (isDaIsometryOn_iff _ _).mp
            (isDaIsometryOn_extIter hp hf.2 hr (m + 1)) x hx p
            (mem_genSpanIter_self hp hr (m + 1))]
          change dist (g x) (g p) < r
          rw [hgp]
          exact hy.2
        exact ⟨x, ⟨hx, hx_ball⟩, rfl⟩
      have hg_iso : IsDaIsometry S₁ S₂ g :=
        (isDaIsometry_iff _ _ _).mpr
          ⟨hg_maps, fun x hx y hy ↦ (isDaIsometryOn_iff _ _).mp hg_on x hx y hy⟩
      have hstep := genSpan_image_eq hpS₁ hg_iso hg_surj
      rw [hgp] at hstep
      simpa only [genSpanIter_add_two, extIter_add_two] using hstep

/-- For any surjective $d_a$-isometry $f : E_1 \to E_2$ and $p \in E_1$,
$\mathrm{GS}^2(E_2, f(p)) = F_2(\mathrm{GS}^2(E_1, p))$. -/
theorem genSpanTwo_image_eq {E₁ E₂ : Set (MaSpace a ha)} {p : MaSpace a ha} (hp : p ∈ E₁)
    {f : MaSpace a ha → MaSpace a ha} (hf : IsDaIsometry E₁ E₂ f)
    (hsurj : Set.SurjOn f E₁ E₂) :
    genSpanTwo E₂ (f p) = (extTwo E₁ p f) '' genSpanTwo E₁ p := by
  rw [genSpanTwo_def, genSpanTwo_def, extTwo_def]
  exact genSpanIter_image_eq hp hf hsurj zero_lt_one 2

/-- `extTwo E₁ p f` is a $d_a$-isometry from `genSpanTwo E₁ p` to `genSpanTwo E₂ (f p)`. -/
theorem isDaIsometry_extTwo {E₁ E₂ : Set (MaSpace a ha)} {p : MaSpace a ha} (hp : p ∈ E₁)
    {f : MaSpace a ha → MaSpace a ha} (hf : IsDaIsometry E₁ E₂ f)
    (hsurj : Set.SurjOn f E₁ E₂) :
    IsDaIsometry (genSpanTwo E₁ p) (genSpanTwo E₂ (f p)) (extTwo E₁ p f) := by
  rw [isDaIsometry_iff]
  refine ⟨fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
  · rw [genSpanTwo_image_eq hp hf hsurj]
    exact ⟨x, hx, rfl⟩
  · exact (isDaIsometryOn_iff _ _).mp (isDaIsometryOn_extTwo hp hf.2) x hx y hy

/-- `extTwo E₁ p f` maps `genSpanTwo E₁ p` surjectively onto `genSpanTwo E₂ (f p)`. -/
theorem surjOn_extTwo {E₁ E₂ : Set (MaSpace a ha)} {p : MaSpace a ha} (hp : p ∈ E₁)
    {f : MaSpace a ha → MaSpace a ha} (hf : IsDaIsometry E₁ E₂ f)
    (hsurj : Set.SurjOn f E₁ E₂) :
    Set.SurjOn (extTwo E₁ p f) (genSpanTwo E₁ p) (genSpanTwo E₂ (f p)) :=
  (genSpanTwo_image_eq hp hf hsurj).subset

/-- The shifted second-order subspace `genSpanTwoSubmodule E₂ (f p) (hf.1 hp)` is the range of
`extTwoLinearIsometry E₁ p hp f hf.2`. -/
theorem genSpanTwoSubmodule_image_eq {E₁ E₂ : Set (MaSpace a ha)} {p : MaSpace a ha}
    (hp : p ∈ E₁) {f : MaSpace a ha → MaSpace a ha} (hf : IsDaIsometry E₁ E₂ f)
    (hsurj : Set.SurjOn f E₁ E₂) :
    (genSpanTwoSubmodule E₂ (f p) (hf.1 hp) : Set (MaSpace a ha)) =
      (extTwoLinearIsometry E₁ p hp f hf.2) '' Set.univ := by
  ext y
  rw [SetLike.mem_coe, mem_genSpanTwoSubmodule_iff, genSpanTwo_image_eq hp hf hsurj]
  constructor
  · rintro ⟨u, hu, hu_eq⟩
    refine ⟨⟨u - p, (mem_genSpanTwo_iff_sub_mem E₁ p hp u).mp hu⟩, Set.mem_univ _, ?_⟩
    rw [extTwoLinearIsometry_apply_sub E₁ p hp f hf.2 hu, hu_eq]
    abel
  · rintro ⟨x, -, rfl⟩
    refine ⟨p + x.1, (mem_genSpanTwoSubmodule_iff E₁ p hp x.1).mp x.2, ?_⟩
    rw [extTwoLinearIsometry_apply]
    abel

end SpanImage

end Papers.arxiv_2112_13563
