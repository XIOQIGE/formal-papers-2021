module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingzhai Fan, Xiaochun Fang, "Comparison
   properties of asymptotically tracially approximation C*-algebras", arXiv:2101.09881,
   https://arxiv.org/abs/2101.09881. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CStarAlgebra.Hereditary
public import Papers.arxiv_2101_09881.CutDownCalculus

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Matrix and Hereditary Corner Permanence of Comparison Properties

Ordered additive monoid isomorphisms $\mathrm{W}(\mathrm{M}_m(A)) \simeq_{+o} \mathrm{W}(A)$
($m \ge 1$) and $\mathrm{W}(p A p) \simeq_{+o} \mathrm{W}(A)$ (for any nonzero projection $p$ in a
simple unital $C^*$-algebra $A$), order-embeddings $\mathrm{W}(E) \hookrightarrow \mathrm{W}(A)$
for unital hereditary $C^*$-subalgebras $E \hookrightarrow A$, and permanence of $n$-comparison,
$\beta$-comparison, and almost unperforation (Lemma 2.5 of `arXiv:2101.09881v1`), formalized in
Lean with standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2101.09881».cuntzSemigroupMatrixOrderIso`,
  `Papers.«arxiv-2101.09881».hasWinterComparison_cstarMatrix_iff`,
  `Papers.«arxiv-2101.09881».hasBetaComparison_cstarMatrix_iff`,
  `Papers.«arxiv-2101.09881».HasWinterComparison.cstarMatrix`,
  `Papers.«arxiv-2101.09881».HasBetaComparison.cstarMatrix`,
  `Papers.«arxiv-2101.09881».IsAlmostUnperforated.cstarMatrix`: matrix order-monoid isomorphism and
  permanence of comparison properties under $\mathrm{M}_m(-)$.
- `Papers.«arxiv-2101.09881».cuntzSemigroup_map_le_iff_of_isHereditary`,
  `Papers.«arxiv-2101.09881».HasWinterComparison.of_isHereditary_embedding`,
  `Papers.«arxiv-2101.09881».HasBetaComparison.of_isHereditary_embedding`,
  `Papers.«arxiv-2101.09881».cuntzSemigroup_map_corner_le_iff`,
  `Papers.«arxiv-2101.09881».HasWinterComparison.corner`,
  `Papers.«arxiv-2101.09881».HasBetaComparison.corner`,
  `Papers.«arxiv-2101.09881».IsAlmostUnperforated.corner`,
  `Papers.«arxiv-2101.09881».cuntzSemigroupCornerOrderIso`: hereditary order-embedding, corner
  comparison permanence, and full-corner isomorphism $\mathrm{W}(p A p) \simeq_{+o} \mathrm{W}(A)$.

## Source correspondence

Source: Qingzhai Fan and Xiaochun Fang, `arXiv:2101.09881v1`.
- Section 2, Lemma 2.5 (`\label{lem:2.7}`, lines 180--182).

## Formalization notes

None.
-/

public section
noncomputable section

open scoped CStarAlgebra ComplexOrder Matrix WithCStarModule

namespace Papers.arxiv_2101_09881

section MatrixAndCornerPermanence
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private def cstarMatrixMapEquiv {E B : Type*} [NonUnitalCStarAlgebra E] [NonUnitalCStarAlgebra B]
    (k : ℕ) (e : E ≃⋆ₐ[ℂ] B) :
    CStarMatrix (Fin k) (Fin k) E ≃⋆ₐ[ℂ] CStarMatrix (Fin k) (Fin k) B :=
  StarAlgEquiv.ofNonUnitalStarAlgHom
    (CStarMatrix.mapₙₐ (n := Fin k) e.toNonUnitalStarAlgHom)
    (CStarMatrix.mapₙₐ (n := Fin k) e.symm.toNonUnitalStarAlgHom)
    (by ext M i j; simp)
    (by ext M i j; simp)

private lemma cstarMatrixMapEquiv_apply {E B : Type*} [NonUnitalCStarAlgebra E]
    [NonUnitalCStarAlgebra B] (k : ℕ) (e : E ≃⋆ₐ[ℂ] B)
    (M : CStarMatrix (Fin k) (Fin k) E) (i j : Fin k) :
    cstarMatrixMapEquiv k e M i j = e (M i j) := rfl

private lemma cstarMatrix_mapₙₐ_apply {E B : Type*} [NonUnitalCStarAlgebra E]
    [NonUnitalCStarAlgebra B] {k : ℕ} (f : E →⋆ₙₐ[ℂ] B)
    (M : CStarMatrix (Fin k) (Fin k) E) (i j : Fin k) :
    CStarMatrix.mapₙₐ f M i j = f (M i j) := rfl

private def flattenEquivOfEquiv {E : Type*} [CStarAlgebra E] {m : ℕ}
    (e : E ≃⋆ₐ[ℂ] CStarMatrix (Fin m) (Fin m) A) (k : ℕ) :
    CStarMatrix (Fin k) (Fin k) E ≃⋆ₐ[ℂ] CStarMatrix (Fin (k * m)) (Fin (k * m)) A :=
  (cstarMatrixMapEquiv k e).trans
    (CStarMatrix.blockNonUnitalStarAlgEquiv.trans (CStarMatrix.reindexₐ ℂ A finProdFinEquiv))

private lemma flattenEquivOfEquiv_apply {E : Type*} [CStarAlgebra E] {m : ℕ}
    (e : E ≃⋆ₐ[ℂ] CStarMatrix (Fin m) (Fin m) A) {k : ℕ} (M : CStarMatrix (Fin k) (Fin k) E)
    (p q : Fin (k * m)) :
    flattenEquivOfEquiv e k M p q =
      e (M (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm q).1)
        (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm q).2 := rfl

private def flattenPosOfEquiv {E : Type*} [CStarAlgebra E] [PartialOrder E] [StarOrderedRing E]
    {m : ℕ} (e : E ≃⋆ₐ[ℂ] CStarMatrix (Fin m) (Fin m) A) (Y : MatrixPositive E) :
    MatrixPositive A :=
  MatrixPositive.mk (flattenEquivOfEquiv e Y.size Y.mat)
    (map_nonneg (flattenEquivOfEquiv e Y.size).toNonUnitalStarAlgHom Y.nonneg)

private lemma stablyCuntzSubequiv_flattenPosOfEquiv {E : Type*} [CStarAlgebra E] [PartialOrder E]
    [StarOrderedRing E] {m : ℕ} (e : E ≃⋆ₐ[ℂ] CStarMatrix (Fin m) (Fin m) A)
    {X Y : MatrixPositive E} (h : StablyCuntzSubequiv X Y) :
    StablyCuntzSubequiv (flattenPosOfEquiv e X) (flattenPosOfEquiv e Y) := by
  intro ε hε; obtain ⟨V, hV⟩ := h ε hε
  let Vf : CStarMatrix (Fin (X.size * m)) (Fin (Y.size * m)) A :=
    CStarMatrix.ofMatrix (Matrix.of fun p q ↦
      e (V (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm q).1)
        (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm q).2)
  have hentry : Vf * flattenEquivOfEquiv e Y.size Y.mat * Vf.conjTranspose -
      flattenEquivOfEquiv e X.size X.mat =
      flattenEquivOfEquiv e X.size (V * Y.mat * V.conjTranspose - X.mat) := by
    ext p q
    simp only [Vf, flattenEquivOfEquiv_apply, CStarMatrix.sub_apply, CStarMatrix.mul_apply,
      CStarMatrix.conjTranspose_apply, CStarMatrix.ofMatrix_apply, Matrix.of_apply, map_sub,
      map_sum, map_mul, map_star, CStarMatrix.sum_apply, CStarMatrix.star_apply]
    congr 1; rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp_rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, finProdFinEquiv.symm_apply_apply]
  let Vf' :
      CStarMatrix (Fin (flattenPosOfEquiv e X).size) (Fin (flattenPosOfEquiv e Y).size) A := Vf
  refine ⟨Vf', ?_⟩
  change ‖Vf * flattenEquivOfEquiv e Y.size Y.mat * Vf.conjTranspose -
    flattenEquivOfEquiv e X.size X.mat‖ < ε
  rw [hentry]
  exact (NonUnitalStarAlgHom.norm_apply_le
    (flattenEquivOfEquiv e X.size).toNonUnitalStarAlgHom _).trans_lt hV

private def flattenCuntzOfEquiv {E : Type*} [CStarAlgebra E] [PartialOrder E] [StarOrderedRing E]
    {m : ℕ} (e : E ≃⋆ₐ[ℂ] CStarMatrix (Fin m) (Fin m) A) :
    CuntzSemigroup E → CuntzSemigroup A :=
  Quotient.map (flattenPosOfEquiv e) fun _ _ ⟨h1, h2⟩ ↦
    ⟨stablyCuntzSubequiv_flattenPosOfEquiv e h1, stablyCuntzSubequiv_flattenPosOfEquiv e h2⟩

private lemma flattenCuntzOfEquiv_rightInv {E : Type*} [CStarAlgebra E] [PartialOrder E]
    [StarOrderedRing E] {m : ℕ} (hm : 1 ≤ m) (e : E ≃⋆ₐ[ℂ] CStarMatrix (Fin m) (Fin m) A) :
    Function.RightInverse
      (CuntzSemigroup.map (e.symm.toNonUnitalStarAlgHom.comp (singleDiagHom (A := A) ⟨0, hm⟩)))
      (flattenCuntzOfEquiv e) := fun x ↦ by
  let z0 : Fin m := ⟨0, hm⟩
  let ι : A →⋆ₙₐ[ℂ] E := e.symm.toNonUnitalStarAlgHom.comp (singleDiagHom z0)
  have heι (a : A) : e (ι a) = singleDiagHom z0 a := e.apply_symm_apply _
  obtain ⟨X, rfl⟩ := CuntzSemigroup.mk_surjective x
  refine CuntzSemigroup.mk_eq_mk_iff.mpr ⟨fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩
  · obtain ⟨D, hD⟩ := CStarAlgebra.CuntzSubequiv.refl X.nonneg ε hε
    let W : CStarMatrix (Fin (X.size * m)) (Fin X.size) A := CStarMatrix.ofMatrix (Matrix.of
      fun p j ↦ if (finProdFinEquiv.symm p).2 = z0 then
        D.conjTranspose (finProdFinEquiv.symm p).1 j else 0)
    have heq :
        W * X.mat * W.conjTranspose - flattenEquivOfEquiv e X.size (CStarMatrix.mapₙₐ ι X.mat) =
        flattenEquivOfEquiv e X.size (CStarMatrix.mapₙₐ ι (star D * X.mat * D - X.mat)) := by
      ext p q
      let p1 := (finProdFinEquiv.symm p).1; let p2 := (finProdFinEquiv.symm p).2
      let q1 := (finProdFinEquiv.symm q).1; let q2 := (finProdFinEquiv.symm q).2
      simp only [flattenEquivOfEquiv_apply, CStarMatrix.sub_apply, CStarMatrix.mul_apply,
        CStarMatrix.conjTranspose_apply, cstarMatrix_mapₙₐ_apply]
      change (∑ k : Fin X.size, (∑ l : Fin X.size,
          (if p2 = z0 then star (D l p1) else 0) * X.mat l k) *
          star (if q2 = z0 then star (D k q1) else 0)) - e (ι (X.mat p1 q1)) p2 q2 =
        e (ι ((star D * X.mat * D - X.mat) p1 q1)) p2 q2
      rw [heι, heι]
      simp only [singleDiagHom_apply, CStarMatrix.sub_apply, CStarMatrix.mul_apply,
        CStarMatrix.star_apply, Matrix.single_apply]
      by_cases hp : p2 = z0 <;> by_cases hq : q2 = z0
      · rw [hp, hq]; simp [Finset.sum_mul, star_star]
      · rw [hp]; simp [hq, Ne.symm hq]
      · rw [hq]; simp [hp, Ne.symm hp]
      · simp [hp, Ne.symm hp]
    let W' : CStarMatrix (Fin (flattenPosOfEquiv e (X.map ι)).size) (Fin X.size) A := W
    refine ⟨W', ?_⟩
    change ‖W * X.mat * W.conjTranspose -
      flattenEquivOfEquiv e X.size (CStarMatrix.mapₙₐ ι X.mat)‖ < ε
    rw [heq]
    exact ((NonUnitalStarAlgHom.norm_apply_le
      (flattenEquivOfEquiv e X.size).toNonUnitalStarAlgHom _).trans
        (NonUnitalStarAlgHom.norm_apply_le (CStarMatrix.mapₙₐ ι) _)).trans_lt hD
  · obtain ⟨D, hD⟩ := CStarAlgebra.CuntzSubequiv.refl X.nonneg ε hε
    let V : CStarMatrix (Fin X.size) (Fin (X.size * m)) A := CStarMatrix.ofMatrix (Matrix.of
      fun i q ↦ if (finProdFinEquiv.symm q).2 = z0 then
        D.conjTranspose i (finProdFinEquiv.symm q).1 else 0)
    have heq : V * flattenEquivOfEquiv e X.size (CStarMatrix.mapₙₐ ι X.mat) * V.conjTranspose -
        X.mat = star D * X.mat * D - X.mat := by
      ext i j
      have hV_app (r : Fin X.size) (q : Fin (X.size * m)) :
          V r q = if (finProdFinEquiv.symm q).2 = z0 then
            star (D (finProdFinEquiv.symm q).1 r) else 0 := rfl
      simp only [flattenEquivOfEquiv_apply, CStarMatrix.sub_apply, CStarMatrix.mul_apply,
        CStarMatrix.conjTranspose_apply, cstarMatrix_mapₙₐ_apply, CStarMatrix.star_apply, hV_app]
      simp_rw [heι, singleDiagHom_apply, Matrix.single_apply]
      congr 1
      rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
      simp_rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, finProdFinEquiv.symm_apply_apply]
      refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
      rw [Finset.sum_eq_single z0 (fun r _ hr ↦ by simp [hr]) (by simp)]
      simp only [↓reduceIte, star_star]; congr 1; refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
      rw [Finset.sum_eq_single z0 (fun s _ hs ↦ by simp [hs]) (by simp)]; simp
    let V' : CStarMatrix (Fin X.size) (Fin (flattenPosOfEquiv e (X.map ι)).size) A := V
    refine ⟨V', ?_⟩
    change ‖V * flattenEquivOfEquiv e X.size (CStarMatrix.mapₙₐ ι X.mat) * V.conjTranspose -
      X.mat‖ < ε
    rwa [heq]

private lemma flattenCuntzOfEquiv_leftInv {E : Type*} [CStarAlgebra E] [PartialOrder E]
    [StarOrderedRing E] {m : ℕ} (hm : 1 ≤ m) (e : E ≃⋆ₐ[ℂ] CStarMatrix (Fin m) (Fin m) A) :
    Function.LeftInverse
      (CuntzSemigroup.map (e.symm.toNonUnitalStarAlgHom.comp (singleDiagHom (A := A) ⟨0, hm⟩)))
      (flattenCuntzOfEquiv e) := fun y ↦ by
  let z0 : Fin m := ⟨0, hm⟩
  let ι : A →⋆ₙₐ[ℂ] E := e.symm.toNonUnitalStarAlgHom.comp (singleDiagHom z0)
  have heι (a : A) : e (ι a) = singleDiagHom z0 a := e.apply_symm_apply _
  obtain ⟨Y, rfl⟩ := CuntzSemigroup.mk_surjective y
  refine CuntzSemigroup.mk_eq_mk_iff.mpr ⟨fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩
  · have hF_nn : 0 ≤ flattenEquivOfEquiv e Y.size Y.mat := (flattenPosOfEquiv e Y).nonneg
    obtain ⟨D, hD⟩ := CStarAlgebra.CuntzSubequiv.refl hF_nn ε hε
    let V : CStarMatrix (Fin (Y.size * m)) (Fin Y.size) E :=
      CStarMatrix.ofMatrix (Matrix.of fun p i ↦ e.symm (CStarMatrix.ofMatrix (Matrix.of fun r s ↦
        if r = z0 then D.conjTranspose p (finProdFinEquiv (i, s)) else 0)))
    have hV_app (p : Fin (Y.size * m)) (i : Fin Y.size) (r s : Fin m) :
        e (V p i) r s = if r = z0 then star (D (finProdFinEquiv (i, s)) p) else 0 := by
      change e (e.symm _) r s = _; rw [e.apply_symm_apply]; rfl
    have heq : cstarMatrixMapEquiv (Y.size * m) e
        (V * Y.mat * V.conjTranspose - CStarMatrix.mapₙₐ ι (flattenEquivOfEquiv e Y.size Y.mat)) =
        CStarMatrix.mapₙₐ (singleDiagHom (A := A) z0)
          (star D * flattenEquivOfEquiv e Y.size Y.mat * D -
            flattenEquivOfEquiv e Y.size Y.mat) := by
      ext p q r s
      simp only [cstarMatrixMapEquiv_apply, map_sub, map_sum, map_mul, map_star,
        CStarMatrix.sub_apply, CStarMatrix.sum_apply, CStarMatrix.mul_apply,
        CStarMatrix.star_apply, CStarMatrix.conjTranspose_apply, cstarMatrix_mapₙₐ_apply,
        hV_app, heι, singleDiagHom_apply, Matrix.single_apply]
      by_cases hr : r = z0 <;> by_cases hs : s = z0
      · subst hr; subst hs; simp only [↓reduceIte, true_and]; congr 1
        rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
        simp_rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
        simp only [flattenEquivOfEquiv_apply, finProdFinEquiv.symm_apply_apply, star_star,
          Finset.sum_mul]
      · subst hr; simp [hs, Ne.symm hs]
      · subst hs; simp [hr, Ne.symm hr]
      · simp [hr, Ne.symm hr]
    let V' : CStarMatrix (Fin ((flattenPosOfEquiv e Y).map ι).size) (Fin Y.size) E := V
    refine ⟨V', ?_⟩
    change ‖V * Y.mat * V.conjTranspose -
      CStarMatrix.mapₙₐ ι (flattenEquivOfEquiv e Y.size Y.mat)‖ < ε
    rw [← StarAlgEquiv.norm_map (cstarMatrixMapEquiv (Y.size * m) e), heq]
    exact (NonUnitalStarAlgHom.norm_apply_le
      (CStarMatrix.mapₙₐ (n := Fin (Y.size * m)) (singleDiagHom (A := A) z0)) _).trans_lt hD
  · have hF_nn : 0 ≤ flattenEquivOfEquiv e Y.size Y.mat := (flattenPosOfEquiv e Y).nonneg
    obtain ⟨D, hD⟩ := CStarAlgebra.CuntzSubequiv.refl hF_nn ε hε
    let W : CStarMatrix (Fin Y.size) (Fin (Y.size * m)) E :=
      CStarMatrix.ofMatrix (Matrix.of fun i p ↦ e.symm (CStarMatrix.ofMatrix (Matrix.of fun r s ↦
        if s = z0 then D.conjTranspose (finProdFinEquiv (i, r)) p else 0)))
    have hW_app (i : Fin Y.size) (p : Fin (Y.size * m)) (r s : Fin m) :
        e (W i p) r s = if s = z0 then star (D p (finProdFinEquiv (i, r))) else 0 := by
      change e (e.symm _) r s = _; rw [e.apply_symm_apply]; rfl
    have heq : W * CStarMatrix.mapₙₐ ι (flattenEquivOfEquiv e Y.size Y.mat) * W.conjTranspose -
        Y.mat = (flattenEquivOfEquiv e Y.size).symm
          (star D * flattenEquivOfEquiv e Y.size Y.mat * D -
            flattenEquivOfEquiv e Y.size Y.mat) := by
      ext i j; refine e.injective (CStarMatrix.ext fun r s ↦ ?_)
      let Z := star D * flattenEquivOfEquiv e Y.size Y.mat * D - flattenEquivOfEquiv e Y.size Y.mat
      change e ((W * CStarMatrix.mapₙₐ ι (flattenEquivOfEquiv e Y.size Y.mat) * W.conjTranspose -
        Y.mat) i j) r s = e ((flattenEquivOfEquiv e Y.size).symm Z i j) r s
      have hsymm : e ((flattenEquivOfEquiv e Y.size).symm Z i j) r s =
          Z (finProdFinEquiv (i, r)) (finProdFinEquiv (j, s)) := by
        have happ : flattenEquivOfEquiv e Y.size ((flattenEquivOfEquiv e Y.size).symm Z)
            (finProdFinEquiv (i, r)) (finProdFinEquiv (j, s)) = Z (finProdFinEquiv (i, r))
              (finProdFinEquiv (j, s)) := by rw [StarAlgEquiv.apply_symm_apply]
        simp only [flattenEquivOfEquiv_apply, Equiv.symm_apply_apply] at happ
        exact happ
      rw [hsymm, CStarMatrix.sub_apply, map_sub]
      simp only [Z, map_mul, map_sum, map_star, CStarMatrix.sub_apply, CStarMatrix.sum_apply,
        CStarMatrix.mul_apply, CStarMatrix.star_apply, CStarMatrix.conjTranspose_apply,
        cstarMatrix_mapₙₐ_apply, hW_app, heι, singleDiagHom_apply, Matrix.single_apply]
      congr 1
      · refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [Finset.sum_eq_single z0 (fun t _ ht ↦ by simp [ht.symm]) (by simp)]
        simp only [↓reduceIte, star_star]; congr 1; refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.sum_eq_single z0 (fun t _ ht ↦ by simp [ht]) (by simp)]
        simp
      · have hfl := (flattenEquivOfEquiv_apply e Y.mat (finProdFinEquiv (i, r))
          (finProdFinEquiv (j, s))).symm
        simp only [Equiv.symm_apply_apply] at hfl
        exact hfl
    let W' : CStarMatrix (Fin Y.size) (Fin ((flattenPosOfEquiv e Y).map ι).size) E := W
    refine ⟨W', ?_⟩
    change ‖W * CStarMatrix.mapₙₐ ι (flattenEquivOfEquiv e Y.size Y.mat) * W.conjTranspose -
      Y.mat‖ < ε
    rw [heq]
    exact (NonUnitalStarAlgHom.norm_apply_le
      (flattenEquivOfEquiv e Y.size).symm.toNonUnitalStarAlgHom _).trans_lt hD

private def cuntzSemigroupOrderIsoOfEquivMatrix {E : Type*} [CStarAlgebra E] [PartialOrder E]
    [StarOrderedRing E] {m : ℕ} (hm : 1 ≤ m) (e : E ≃⋆ₐ[ℂ] CStarMatrix (Fin m) (Fin m) A) :
    CuntzSemigroup E ≃+o CuntzSemigroup A :=
  let bwd := CuntzSemigroup.map
    (e.symm.toNonUnitalStarAlgHom.comp (singleDiagHom (A := A) ⟨0, hm⟩))
  let ae : CuntzSemigroup A ≃+ CuntzSemigroup E :=
    { toFun := bwd, invFun := flattenCuntzOfEquiv e, left_inv := flattenCuntzOfEquiv_rightInv hm e,
      right_inv := flattenCuntzOfEquiv_leftInv hm e, map_add' := bwd.map_add' }
  { ae.symm with
    map_le_map_iff' := fun {y₁ y₂} ↦
      ⟨fun h ↦ flattenCuntzOfEquiv_leftInv hm e y₁ ▸ flattenCuntzOfEquiv_leftInv hm e y₂ ▸
        OrderHomClass.mono bwd h,
      fun h ↦ Quotient.inductionOn₂ y₁ y₂
        (fun _ _ hxy ↦ stablyCuntzSubequiv_flattenPosOfEquiv e hxy) h⟩ }

/-- Ordered additive monoid isomorphism $\mathrm{W}(\mathrm{M}_m(A)) \simeq_{+o} \mathrm{W}(A)$ for
every $m \ge 1$ and every unital $C^*$-algebra $A$. -/
def cuntzSemigroupMatrixOrderIso {m : ℕ} (hm : 1 ≤ m) :
    CuntzSemigroup (CStarMatrix (Fin m) (Fin m) A) ≃+o CuntzSemigroup A :=
  cuntzSemigroupOrderIsoOfEquivMatrix hm (StarAlgEquiv.refl ℂ (CStarMatrix (Fin m) (Fin m) A))

/-- The inverse of `cuntzSemigroupMatrixOrderIso hm` embeds $\mathrm{W}(A)$ into the $(0, 0)$
diagonal entry of $\mathrm{W}(\mathrm{M}_m(A))$. -/
@[simp] theorem cuntzSemigroupMatrixOrderIso_symm_apply {m : ℕ} (hm : 1 ≤ m)
    (x : CuntzSemigroup A) :
    (cuntzSemigroupMatrixOrderIso (A := A) hm).symm x =
      CuntzSemigroup.map (singleDiagHom (A := A) ⟨0, hm⟩) x := by
  change CuntzSemigroup.map ((StarAlgEquiv.refl ℂ _).symm.toNonUnitalStarAlgHom.comp
    (singleDiagHom (A := A) ⟨0, hm⟩)) x = _
  congr 1

private lemma subsingleton_cuntzSemigroup_finZero {E : Type*} [CStarAlgebra E] [PartialOrder E]
    [StarOrderedRing E] (h0 : Subsingleton E) :
    Subsingleton (CuntzSemigroup E) :=
  ⟨fun x y ↦ by
    obtain ⟨X, rfl⟩ := CuntzSemigroup.mk_surjective x
    obtain ⟨Y, rfl⟩ := CuntzSemigroup.mk_surjective y
    exact CuntzSemigroup.mk_eq_mk_iff.mpr
      ⟨fun ε hε ↦ ⟨0, by
        have h : (0 : CStarMatrix (Fin X.size) (Fin Y.size) E) * Y.mat *
            (0 : CStarMatrix (Fin X.size) (Fin Y.size) E).conjTranspose - X.mat = 0 := by
          ext i j; exact h0.elim _ _
        rwa [h, norm_zero]⟩,
      fun ε hε ↦ ⟨0, by
        have h : (0 : CStarMatrix (Fin Y.size) (Fin X.size) E) * X.mat *
            (0 : CStarMatrix (Fin Y.size) (Fin X.size) E).conjTranspose - Y.mat = 0 := by
          ext i j; exact h0.elim _ _
        rwa [h, norm_zero]⟩⟩⟩

/-- Equivalence of $n$-comparison between $\mathrm{M}_m(A)$ and $A$ for $m \ge 1$. -/
theorem hasWinterComparison_cstarMatrix_iff {m n : ℕ} (hm : 1 ≤ m) :
    HasWinterComparison (CStarMatrix (Fin m) (Fin m) A) n ↔ HasWinterComparison A n := by
  let e := cuntzSemigroupMatrixOrderIso (A := A) hm
  refine ⟨fun hM x y hy ↦ ?_, fun hA x y hy ↦ ?_⟩
  · have hpre : e.symm x ≤ ∑ j : Fin (n + 1), e.symm (y j) :=
      hM (e.symm x) (fun j ↦ e.symm (y j)) fun j ↦
        (CuntzSemigroup.strictSubequiv_map_orderAddMonoidIso_iff e.symm).mpr (hy j)
    simpa [map_sum] using (OrderIsoClass.map_le_map_iff e).mpr hpre
  · have hpre : e x ≤ ∑ j : Fin (n + 1), e (y j) :=
      hA (e x) (fun j ↦ e (y j)) fun j ↦
        (CuntzSemigroup.strictSubequiv_map_orderAddMonoidIso_iff e).mpr (hy j)
    rw [← map_sum] at hpre
    exact (OrderIsoClass.map_le_map_iff e).mp hpre

/-- Equivalence of $\beta$-comparison between $\mathrm{M}_m(A)$ and $A$ for $m \ge 1$. -/
theorem hasBetaComparison_cstarMatrix_iff {m : ℕ} (hm : 1 ≤ m) {β : ℝ} :
    HasBetaComparison (CStarMatrix (Fin m) (Fin m) A) β ↔ HasBetaComparison A β := by
  let e := cuntzSemigroupMatrixOrderIso (A := A) hm
  refine ⟨fun hM x y k l hk hl hkl hle ↦ ?_, fun hA x y k l hk hl hkl hle ↦ ?_⟩
  · have hpre : k • e.symm x ≤ l • e.symm y := by
      simpa [map_nsmul] using (OrderIsoClass.map_le_map_iff e.symm).mpr hle
    simpa using (OrderIsoClass.map_le_map_iff e).mpr (hM (e.symm x) (e.symm y) k l hk hl hkl hpre)
  · have hpre : k • e x ≤ l • e y := by
      simpa [map_nsmul] using (OrderIsoClass.map_le_map_iff e).mpr hle
    simpa using (OrderIsoClass.map_le_map_iff e).mp (hA (e x) (e y) k l hk hl hkl hpre)

/-- Permanence of $n$-comparison under matrix amplifications $\mathrm{M}_m(A)$ for all $m \in
\mathbb{N}$. -/
theorem HasWinterComparison.cstarMatrix {n : ℕ} (h : HasWinterComparison A n) (m : ℕ) :
    HasWinterComparison (CStarMatrix (Fin m) (Fin m) A) n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hsub : Subsingleton (CStarMatrix (Fin 0) (Fin 0) A) := ⟨fun _ _ ↦ by ext r; exact r.elim0⟩
    have := subsingleton_cuntzSemigroup_finZero hsub
    rw [hasWinterComparison_def]; intro _ _ _; exact le_of_eq (Subsingleton.elim _ _)
  · exact (hasWinterComparison_cstarMatrix_iff hm).mpr h

/-- Permanence of $\beta$-comparison under matrix amplifications $\mathrm{M}_m(A)$ for all $m \in
\mathbb{N}$. -/
theorem HasBetaComparison.cstarMatrix {β : ℝ} (h : HasBetaComparison A β) (m : ℕ) :
    HasBetaComparison (CStarMatrix (Fin m) (Fin m) A) β := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hsub : Subsingleton (CStarMatrix (Fin 0) (Fin 0) A) := ⟨fun _ _ ↦ by ext r; exact r.elim0⟩
    have := subsingleton_cuntzSemigroup_finZero hsub
    rw [hasBetaComparison_def]; intro _ _ _ _ _ _ _ _; exact le_of_eq (Subsingleton.elim _ _)
  · exact (hasBetaComparison_cstarMatrix_iff hm).mpr h

/-- Permanence of almost unperforation under matrix amplifications $\mathrm{M}_m(A)$ for all $m \in
\mathbb{N}$. -/
theorem IsAlmostUnperforated.cstarMatrix (h : IsAlmostUnperforated A) (m : ℕ) :
    IsAlmostUnperforated (CStarMatrix (Fin m) (Fin m) A) :=
  (isAlmostUnperforated_iff_hasBetaComparison_one (A := CStarMatrix (Fin m) (Fin m) A)).mpr
    (((isAlmostUnperforated_iff_hasBetaComparison_one (A := A)).mp h).cstarMatrix m)

/-- Any injective non-unital $*$-algebra homomorphism $\iota : E \hookrightarrow A$ from a unital
$C^*$-algebra $E$ onto a hereditary $C^*$-subalgebra of $A$ induces an order-embedding
$\mathrm{W}(E) \hookrightarrow \mathrm{W}(A)$. -/
theorem cuntzSemigroup_map_le_iff_of_isHereditary {E : Type*} [CStarAlgebra E]
    [PartialOrder E] [StarOrderedRing E] (ι : E →⋆ₙₐ[ℂ] A) (hinj : Function.Injective ι)
    (hher : ι.range.IsHereditary) {x y : CuntzSemigroup E} :
    CuntzSemigroup.map ι x ≤ CuntzSemigroup.map ι y ↔ x ≤ y := by
  refine ⟨?_, fun h ↦ OrderHomClass.mono (CuntzSemigroup.map ι) h⟩
  obtain ⟨X, rfl⟩ := CuntzSemigroup.mk_surjective x
  obtain ⟨Y, rfl⟩ := CuntzSemigroup.mk_surjective y
  intro hXY
  rw [CuntzSemigroup.map_mk, CuntzSemigroup.map_mk, CuntzSemigroup.mk_le_mk_iff] at hXY
  rw [CuntzSemigroup.mk_le_mk_iff]; intro ε hε
  obtain ⟨V, hV⟩ := hXY ε hε
  let V' : CStarMatrix (Fin X.size) (Fin Y.size) A := V
  have hV' : ‖V' * CStarMatrix.mapₙₐ ι Y.mat * V'.conjTranspose - CStarMatrix.mapₙₐ ι X.mat‖ < ε :=
    hV
  let p : A := ι 1
  have hp : IsStarProjection p := (IsStarProjection.one E).map ι
  choose w hw using fun (i : Fin X.size) (j : Fin Y.size) ↦
    (hher.mul_mem_sandwich ⟨1, rfl⟩ ⟨1, rfl⟩ (V' i j) : ∃ e : E, ι e = p * V' i j * p)
  have hw' (i : Fin X.size) (j : Fin Y.size) : ι (w i j) = p * V' i j * p := hw i j
  let W : CStarMatrix (Fin X.size) (Fin Y.size) E := CStarMatrix.ofMatrix (Matrix.of w)
  let Pk : CStarMatrix (Fin X.size) (Fin X.size) A :=
    CStarMatrix.ofMatrix (Matrix.of fun i j ↦ if i = j then p else 0)
  have hPk_norm : ‖Pk‖ ≤ 1 := (CStarMatrix.norm_ofMatrix_diag_const_le X.size p).trans hp.norm_le
  have hinj_m : Function.Injective (CStarMatrix.mapₙₐ ι :
      CStarMatrix (Fin X.size) (Fin X.size) E →⋆ₙₐ[ℂ]
        CStarMatrix (Fin X.size) (Fin X.size) A) := fun M₁ M₂ h ↦ by
    ext i j; exact hinj (congrFun (congrFun h i) j)
  have hmap_eq : CStarMatrix.mapₙₐ ι (W * Y.mat * W.conjTranspose - X.mat) =
      Pk * (V' * CStarMatrix.mapₙₐ ι Y.mat * V'.conjTranspose -
        CStarMatrix.mapₙₐ ι X.mat) * Pk := by
    have hp_l (z : E) : p * ι z = ι z := by dsimp [p]; rw [← map_mul, one_mul]
    have hp_r (z : E) : ι z * p = ι z := by dsimp [p]; rw [← map_mul, mul_one]
    have hmap_app {k : ℕ} (M : CStarMatrix (Fin k) (Fin k) E) (a b : Fin k) :
        CStarMatrix.mapₙₐ ι M a b = ι (M a b) := rfl
    ext i j
    change ι ((W * Y.mat * W.conjTranspose) i j - X.mat i j) =
      (Pk * (V' * CStarMatrix.mapₙₐ ι Y.mat * V'.conjTranspose -
        CStarMatrix.mapₙₐ ι X.mat) * Pk) i j
    rw [map_sub, CStarMatrix.mul_apply, map_sum]
    simp only [W, Pk, hmap_app, CStarMatrix.sub_apply, CStarMatrix.mul_apply,
      CStarMatrix.conjTranspose_apply, CStarMatrix.ofMatrix_apply, Matrix.of_apply, map_mul,
      map_sum, map_star]
    simp_rw [hw']
    have hrhs : (∑ k : Fin X.size, (∑ l : Fin X.size, (if i = l then p else 0) *
          ((∑ r : Fin Y.size, (∑ s : Fin Y.size, V' l s * ι (Y.mat s r)) * star (V' k r)) -
            ι (X.mat l k))) * (if k = j then p else 0)) =
        p * ((∑ r : Fin Y.size, (∑ s : Fin Y.size, V' i s * ι (Y.mat s r)) * star (V' j r)) -
          ι (X.mat i j)) * p := by
      rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj]) (by simp)]; simp only [↓reduceIte]
      congr 2; rw [Finset.sum_eq_single i (fun l _ hil ↦ by simp [hil.symm]) (by simp)]; simp
    rw [hrhs, mul_sub, sub_mul, hp_l (X.mat i j), hp_r (X.mat i j)]
    congr 1; rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_mul]
    conv_rhs => rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [star_mul, star_mul, hp.isSelfAdjoint.star_eq]
    calc p * V' i s * p * ι (Y.mat s r) * (p * (star (V' j r) * p))
        = p * V' i s * (p * ι (Y.mat s r) * p) * star (V' j r) * p := by noncomm_ring
      _ = p * (V' i s * ι (Y.mat s r) * star (V' j r)) * p := by
          rw [hp_l (Y.mat s r), hp_r (Y.mat s r)]; noncomm_ring
  refine ⟨W, ?_⟩; rw [← NonUnitalStarAlgHom.norm_map _ hinj_m, hmap_eq]
  calc ‖Pk * (V' * CStarMatrix.mapₙₐ ι Y.mat * V'.conjTranspose - CStarMatrix.mapₙₐ ι X.mat) * Pk‖
      ≤ ‖Pk‖ * ‖V' * CStarMatrix.mapₙₐ ι Y.mat * V'.conjTranspose -
          CStarMatrix.mapₙₐ ι X.mat‖ * ‖Pk‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ 1 * ‖V' * CStarMatrix.mapₙₐ ι Y.mat * V'.conjTranspose -
          CStarMatrix.mapₙₐ ι X.mat‖ * 1 := by gcongr
    _ < ε := by simpa using hV'

/-- Permanence of $n$-comparison under passing to any unital hereditary $C^*$-subalgebra embedding
$\iota : E \hookrightarrow A$. -/
theorem HasWinterComparison.of_isHereditary_embedding {E : Type*} [CStarAlgebra E]
    [PartialOrder E] [StarOrderedRing E] {n : ℕ} (h : HasWinterComparison A n)
    (ι : E →⋆ₙₐ[ℂ] A) (hinj : Function.Injective ι) (hher : ι.range.IsHereditary) :
    HasWinterComparison E n := by
  let Φ := CuntzSemigroup.map ι
  rw [hasWinterComparison_def]; intro x y hstrict
  refine (cuntzSemigroup_map_le_iff_of_isHereditary ι hinj hher).mp ?_; rw [map_sum]
  refine h (Φ x) (fun j ↦ Φ (y j)) fun j ↦ ?_
  obtain ⟨k, hk⟩ := hstrict j; exact ⟨k, by simpa only [map_nsmul] using OrderHomClass.mono Φ hk⟩

/-- Permanence of $\beta$-comparison under passing to any unital hereditary $C^*$-subalgebra
embedding $\iota : E \hookrightarrow A$. -/
theorem HasBetaComparison.of_isHereditary_embedding {E : Type*} [CStarAlgebra E]
    [PartialOrder E] [StarOrderedRing E] {β : ℝ} (h : HasBetaComparison A β)
    (ι : E →⋆ₙₐ[ℂ] A) (hinj : Function.Injective ι) (hher : ι.range.IsHereditary) :
    HasBetaComparison E β := by
  let Φ := CuntzSemigroup.map ι
  rw [hasBetaComparison_def]; intro x y k l hk hl hkl hle
  exact (cuntzSemigroup_map_le_iff_of_isHereditary ι hinj hher).mp
    (h (Φ x) (Φ y) k l hk hl hkl (by simpa only [map_nsmul] using OrderHomClass.mono Φ hle))

/-- The inclusion $p A p \hookrightarrow A$ of any projection corner induces an order-embedding
$\mathrm{W}(p A p) \hookrightarrow \mathrm{W}(A)$. -/
theorem cuntzSemigroup_map_corner_le_iff {p : A} (hp : IsStarProjection p)
    {x y : CuntzSemigroup hp.corner} :
    CuntzSemigroup.map (NonUnitalStarSubalgebraClass.subtype hp.corner) x ≤
      CuntzSemigroup.map (NonUnitalStarSubalgebraClass.subtype hp.corner) y ↔ x ≤ y := by
  have hrange : (NonUnitalStarSubalgebraClass.subtype hp.corner).range = hp.corner :=
    NonUnitalStarSubalgebra.range_val hp.corner
  exact cuntzSemigroup_map_le_iff_of_isHereditary (NonUnitalStarSubalgebraClass.subtype hp.corner)
    Subtype.coe_injective (hrange.symm ▸ hp.isHereditary_corner)

/-- Permanence of $n$-comparison under passing to any projection corner $p A p$. -/
theorem HasWinterComparison.corner {n : ℕ} (h : HasWinterComparison A n)
    {p : A} (hp : IsStarProjection p) : HasWinterComparison hp.corner n := by
  have hrange : (NonUnitalStarSubalgebraClass.subtype hp.corner).range = hp.corner :=
    NonUnitalStarSubalgebra.range_val hp.corner
  exact h.of_isHereditary_embedding (NonUnitalStarSubalgebraClass.subtype hp.corner)
    Subtype.coe_injective (hrange.symm ▸ hp.isHereditary_corner)

/-- Permanence of $\beta$-comparison under passing to any projection corner $p A p$. -/
theorem HasBetaComparison.corner {β : ℝ} (h : HasBetaComparison A β)
    {p : A} (hp : IsStarProjection p) : HasBetaComparison hp.corner β := by
  have hrange : (NonUnitalStarSubalgebraClass.subtype hp.corner).range = hp.corner :=
    NonUnitalStarSubalgebra.range_val hp.corner
  exact h.of_isHereditary_embedding (NonUnitalStarSubalgebraClass.subtype hp.corner)
    Subtype.coe_injective (hrange.symm ▸ hp.isHereditary_corner)

/-- Permanence of almost unperforation under passing to any projection corner $p A p$. -/
theorem IsAlmostUnperforated.corner (h : IsAlmostUnperforated A)
    {p : A} (hp : IsStarProjection p) : IsAlmostUnperforated hp.corner :=
  (isAlmostUnperforated_iff_hasBetaComparison_one (A := hp.corner)).mpr
    (((isAlmostUnperforated_iff_hasBetaComparison_one (A := A)).mp h).corner hp)

omit [PartialOrder A] [StarOrderedRing A] in
private lemma exists_sum_mul_proj_mul_eq_one (hS : CStarAlgebra.IsSimpleCStarAlgebra A)
    {p : A} (hp0 : p ≠ 0) :
    ∃ (r : ℕ) (fx fy : Fin r → A), ∑ t : Fin r, fx t * p * fy t = 1 := by
  classical
  have _ : Nontrivial A := hS.1
  let M : Submodule ℂ A := Submodule.span ℂ {z : A | ∃ x y : A, x * p * y = z}
  have hmul_l : ∀ (a : A) {u : A}, u ∈ M → a * u ∈ M := fun a {u} hu ↦
    Submodule.span_induction
      (fun z ⟨x, y, hxy⟩ ↦ hxy ▸ Submodule.subset_span ⟨a * x, y, by noncomm_ring⟩)
      (by simp) (fun u v _ _ hu hv ↦ by rw [mul_add]; exact M.add_mem hu hv)
      (fun c u _ hu ↦ by rw [mul_smul_comm]; exact M.smul_mem c hu) hu
  have hmul_r : ∀ {u : A}, u ∈ M → ∀ a : A, u * a ∈ M := fun {u} hu a ↦
    Submodule.span_induction
      (fun z ⟨x, y, hxy⟩ ↦ hxy ▸ Submodule.subset_span ⟨x, y * a, by noncomm_ring⟩)
      (by simp) (fun u v _ _ hu hv ↦ by rw [add_mul]; exact M.add_mem hu hv)
      (fun c u _ hu ↦ by rw [smul_mul_assoc]; exact M.smul_mem c hu) hu
  have h0 : (0 : A) ∈ closure (M : Set A) := subset_closure M.zero_mem
  have hadd : ∀ {u v : A}, u ∈ closure (M : Set A) → v ∈ closure (M : Set A) →
      u + v ∈ closure (M : Set A) :=
    fun hu hv ↦ map_mem_closure₂ continuous_add hu hv fun _ hx _ hy ↦ M.add_mem hx hy
  have hneg : ∀ {u : A}, u ∈ closure (M : Set A) → -u ∈ closure (M : Set A) :=
    fun hu ↦ map_mem_closure continuous_neg hu fun _ hx ↦ M.neg_mem hx
  have hml : ∀ {a u : A}, u ∈ closure (M : Set A) → a * u ∈ closure (M : Set A) :=
    fun {a _} hu ↦ map_mem_closure (f := fun x ↦ a * x) (continuous_const_mul a) hu
      fun _ hx ↦ hmul_l a hx
  have hmr : ∀ {u a : A}, u ∈ closure (M : Set A) → u * a ∈ closure (M : Set A) :=
    fun {_ a} hu ↦ map_mem_closure (f := fun x ↦ x * a) (continuous_mul_const a) hu
      fun _ hx ↦ hmul_r hx a
  let I : TwoSidedIdeal A := TwoSidedIdeal.mk' (closure (M : Set A)) h0 hadd hneg hml hmr
  have hI_coe : (I : Set A) = closure (M : Set A) :=
    TwoSidedIdeal.coe_mk' (closure (M : Set A)) h0 hadd hneg hml hmr
  have hpI : p ∈ I := SetLike.mem_coe.mp (hI_coe ▸ subset_closure
    (Submodule.subset_span ⟨1, 1, by simp⟩))
  have hItop : I = ⊤ := ((CStarAlgebra.isSimpleCStarAlgebra_iff A).mp hS |>.2 I
    (hI_coe ▸ isClosed_closure)).resolve_left fun hbot ↦
      hp0 (by rwa [hbot, TwoSidedIdeal.mem_bot] at hpI)
  have h1_clos : (1 : A) ∈ closure (M : Set A) := by
    rw [← hI_coe]; change (1 : A) ∈ I; rw [hItop]; trivial
  obtain ⟨u, huM, hdist⟩ := Metric.mem_closure_iff.mp h1_clos 1 zero_lt_one
  rw [dist_eq_norm] at hdist
  obtain ⟨v, hv⟩ := isUnit_one_sub_of_norm_lt_one hdist
  have huv : u * (↑v⁻¹ : A) = 1 := by
    have hv_eq : (v : A) = u := by rw [hv, sub_sub_cancel]
    calc u * (↑v⁻¹ : A) = (v : A) * (↑v⁻¹ : A) := by rw [hv_eq]
      _ = 1 := v.mul_inv
  have h1M : (1 : A) ∈ M := by rw [← huv]; exact hmul_r huM (↑v⁻¹ : A)
  dsimp [M] at h1M
  obtain ⟨cf, hcf_supp, hsum1⟩ := Submodule.mem_span_set.mp h1M
  let S : Finset A := cf.support
  choose gx gy hgxy using fun z : S ↦ hcf_supp z.2
  let eS : Fin S.card ≃ S := S.equivFin.symm
  refine ⟨S.card, fun t ↦ cf (eS t).1 • gx (eS t), fun t ↦ gy (eS t), ?_⟩
  dsimp only
  rw [eS.sum_comp (fun z : S ↦ (cf z.1 • gx z) * p * gy z)]
  refine (Finset.sum_congr rfl fun z _ ↦ by
    rw [smul_mul_assoc, smul_mul_assoc, hgxy z]).trans ?_
  rw [Finset.sum_coe_sort S (fun w ↦ cf w • w)]
  exact hsum1

private lemma exists_full_corner_isometry (hS : CStarAlgebra.IsSimpleCStarAlgebra A)
    {p : A} (hp : IsStarProjection p) (hp0 : p ≠ 0) :
    ∃ (r : ℕ) (w : Fin r → A), (∀ t, p * w t = w t) ∧ ∑ t : Fin r, star (w t) * w t = 1 := by
  have _ : Nontrivial A := hS.1
  obtain ⟨r, fx, fy, hdecomp⟩ := exists_sum_mul_proj_mul_eq_one hS hp0
  let ξ : C⋆ᵐᵒᵈ(Aᵐᵒᵖ, Fin r → A) :=
    (WithCStarModule.equiv Aᵐᵒᵖ (Fin r → A)).symm fun t ↦ p * star (fx t)
  let η : C⋆ᵐᵒᵈ(Aᵐᵒᵖ, Fin r → A) :=
    (WithCStarModule.equiv Aᵐᵒᵖ (Fin r → A)).symm fun t ↦ p * fy t
  have hinner : ∑ t : Fin r, star (ξ t) * η t = 1 := by
    rw [← hdecomp]; refine Finset.sum_congr rfl fun t _ ↦ ?_
    change star (p * star (fx t)) * (p * fy t) = fx t * p * fy t
    rw [star_mul, star_star, hp.isSelfAdjoint.star_eq]
    calc fx t * p * (p * fy t) = fx t * (p * p) * fy t := by noncomm_ring
      _ = fx t * p * fy t := by rw [hp.isIdempotentElem.eq]
  have hcs := WithCStarModule.star_sum_mul_sum_le ξ η
  rw [hinner, star_one, one_mul] at hcs
  let c : Fin r → A := fun t ↦ ‖ξ‖ • (p * fy t)
  let s : A := ∑ t : Fin r, star (c t) * c t
  have h1s : (1 : A) ≤ s := by
    have hs_eq : s = ‖ξ‖ ^ 2 • ∑ t : Fin r, star (η t) * η t := by
      dsimp [s, c, η]; rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [star_smul, star_trivial, smul_mul_smul_comm, ← sq]
    exact hs_eq ▸ hcs
  have hs_nn : 0 ≤ s := zero_le_one.trans h1s
  have hs_pos : IsStrictlyPositive s :=
    (IsStrictlyPositive.iff_of_unital.mpr ⟨zero_le_one, isUnit_one⟩).of_le h1s
  let h : A := s ^ (-(1 / 2 : ℝ))
  have hh_sa : IsSelfAdjoint h := (CFC.rpow_nonneg (a := s) (y := -(1 / 2 : ℝ))).isSelfAdjoint
  have hsh : h * s * h = 1 := by
    calc h * s * h = s ^ (-(1 / 2 : ℝ)) * s ^ (1 : ℝ) * s ^ (-(1 / 2 : ℝ)) := by
          nth_rw 1 [(CFC.rpow_one s hs_nn).symm]
      _ = s ^ (-(1 / 2 : ℝ) + 1 + -(1 / 2 : ℝ)) := by
          rw [← CFC.rpow_add hs_pos.isUnit, ← CFC.rpow_add hs_pos.isUnit]
      _ = s ^ (0 : ℝ) := by norm_num
      _ = 1 := CFC.rpow_zero s hs_nn
  refine ⟨r, fun t ↦ c t * h, fun t ↦ ?_, ?_⟩
  · calc p * (c t * h) = ‖ξ‖ • ((p * (p * fy t)) * h) := by
          dsimp [c]; rw [smul_mul_assoc, mul_smul_comm, ← mul_assoc]
      _ = c t * h := by rw [← mul_assoc p p, hp.isIdempotentElem.eq, ← smul_mul_assoc]
  · calc (∑ t : Fin r, star (c t * h) * (c t * h))
        = h * (∑ t : Fin r, star (c t) * c t) * h := by
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun t _ ↦ by rw [star_mul, hh_sa.star_eq]; noncomm_ring
      _ = 1 := hsh

private lemma cuntzSemigroup_map_corner_bijective (hS : CStarAlgebra.IsSimpleCStarAlgebra A)
    {p : A} (hp : IsStarProjection p) (hp0 : p ≠ 0) :
    Function.Bijective (CuntzSemigroup.map (NonUnitalStarSubalgebraClass.subtype hp.corner)) := by
  let ι : hp.corner →⋆ₙₐ[ℂ] A := NonUnitalStarSubalgebraClass.subtype hp.corner
  refine ⟨fun x y hxy ↦ le_antisymm ((cuntzSemigroup_map_corner_le_iff hp).mp hxy.le)
    ((cuntzSemigroup_map_corner_le_iff hp).mp hxy.ge), fun x ↦ ?_⟩
  obtain ⟨X, rfl⟩ := CuntzSemigroup.mk_surjective x
  obtain ⟨r, w, hpw, hw1⟩ := exists_full_corner_isometry hS hp hp0
  let Wk : CStarMatrix (Fin (X.size * r)) (Fin X.size) A :=
    CStarMatrix.ofMatrix (Matrix.of fun q j ↦
      if (finProdFinEquiv.symm q).1 = j then w (finProdFinEquiv.symm q).2 else 0)
  have hWk_iso : Wk.conjTranspose * Wk = 1 := by
    ext i j
    simp only [Wk, CStarMatrix.mul_apply, CStarMatrix.conjTranspose_apply,
      CStarMatrix.ofMatrix_apply, Matrix.of_apply, CStarMatrix.one_apply]
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp only [finProdFinEquiv.symm_apply_apply]
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single i (fun l _ hli ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hli])
        (by simp)]; simpa using hw1
    · simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun t _ ↦ ?_
      by_cases hli : l = i
      · subst hli; simp [hij]
      · simp [hli]
  have hpWk (q : Fin (X.size * r)) (j : Fin X.size) : p * Wk q j = Wk q j := by
    dsimp [Wk]; split_ifs
    · exact hpw _
    · exact mul_zero p
  let B : CStarMatrix (Fin (X.size * r)) (Fin (X.size * r)) A := Wk * X.mat * Wk.conjTranspose
  have hB_nn : 0 ≤ B := cstarMatrix_conjugate_nonneg X.nonneg Wk
  have hB_mem (q₁ q₂ : Fin (X.size * r)) : B q₁ q₂ ∈ hp.corner := by
    rw [hp.mem_corner_iff]; dsimp [B]
    simp only [CStarMatrix.mul_apply, CStarMatrix.conjTranspose_apply, Finset.mul_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
    have hstar : star (Wk q₂ j₁) * p = star (Wk q₂ j₁) := by
      simpa only [star_mul, hp.isSelfAdjoint.star_eq] using congrArg star (hpWk q₂ j₁)
    calc p * (Wk q₁ j₂ * X.mat j₂ j₁ * star (Wk q₂ j₁)) * p
        = (p * Wk q₁ j₂) * X.mat j₂ j₁ * (star (Wk q₂ j₁) * p) := by noncomm_ring
      _ = Wk q₁ j₂ * X.mat j₂ j₁ * star (Wk q₂ j₁) := by rw [hpWk, hstar]
  let Zmat : CStarMatrix (Fin (X.size * r)) (Fin (X.size * r)) hp.corner :=
    CStarMatrix.ofMatrix (Matrix.of fun q₁ q₂ ↦ ⟨B q₁ q₂, hB_mem q₁ q₂⟩)
  have hZ_nn : 0 ≤ Zmat := by
    rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]; intro u
    change 0 ≤ ι (∑ q₁, ∑ q₂, star (u q₁) * Zmat q₁ q₂ * u q₂)
    simpa only [ι, Zmat, map_sum, map_mul, map_star, NonUnitalStarSubalgebraClass.subtype_apply,
      CStarMatrix.ofMatrix_apply, Matrix.of_apply] using
      CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hB_nn (fun q ↦ (u q : A))
  let Z : MatrixPositive hp.corner := MatrixPositive.mk Zmat hZ_nn
  have hZM_eq : Z.map ι = MatrixPositive.mk B hB_nn :=
    MatrixPositive.eq_of_size_eq rfl fun _ _ ↦ rfl
  refine ⟨CuntzSemigroup.mk Z, ?_⟩
  rw [CuntzSemigroup.map_mk, hZM_eq, CuntzSemigroup.mk_eq_mk_iff]
  refine ⟨fun ε hε ↦ ⟨Wk, ?_⟩, fun ε hε ↦ ⟨Wk.conjTranspose, ?_⟩⟩
  · change ‖Wk * X.mat * Wk.conjTranspose - B‖ < ε; rw [sub_self, norm_zero]; exact hε
  · change ‖Wk.conjTranspose * B * Wk.conjTranspose.conjTranspose - X.mat‖ < ε
    have hback : Wk.conjTranspose * B * Wk.conjTranspose.conjTranspose = X.mat := by
      dsimp [B]; rw [CStarMatrix.conjTranspose_conjTranspose]
      have hassoc : Wk.conjTranspose * (Wk * X.mat * Wk.conjTranspose) * Wk =
          (Wk.conjTranspose * Wk) * X.mat * (Wk.conjTranspose * Wk) :=
        CStarMatrix.ofMatrix.symm.injective <| by
          change ((CStarMatrix.ofMatrix.symm Wk.conjTranspose *
              ((CStarMatrix.ofMatrix.symm Wk * CStarMatrix.ofMatrix.symm X.mat) *
                CStarMatrix.ofMatrix.symm Wk.conjTranspose)) *
              CStarMatrix.ofMatrix.symm Wk) =
            ((CStarMatrix.ofMatrix.symm Wk.conjTranspose * CStarMatrix.ofMatrix.symm Wk) *
              CStarMatrix.ofMatrix.symm X.mat) *
              (CStarMatrix.ofMatrix.symm Wk.conjTranspose * CStarMatrix.ofMatrix.symm Wk)
          simp only [Matrix.mul_assoc]
      rw [hassoc, hWk_iso, one_mul, mul_one]
    rw [hback, sub_self, norm_zero]; exact hε

/-- For any nonzero $*$-projection $p$ in a simple unital $C^*$-algebra $A$, the inclusion
$p A p \hookrightarrow A$ induces an ordered additive monoid isomorphism
$\mathrm{W}(p A p) \simeq_{+o} \mathrm{W}(A)$. -/
def cuntzSemigroupCornerOrderIso (hS : CStarAlgebra.IsSimpleCStarAlgebra A)
    {p : A} (hp : IsStarProjection p) (hp0 : p ≠ 0) :
    CuntzSemigroup hp.corner ≃+o CuntzSemigroup A :=
  { AddEquiv.ofBijective
      (CuntzSemigroup.map (NonUnitalStarSubalgebraClass.subtype hp.corner)).toAddMonoidHom
      (cuntzSemigroup_map_corner_bijective hS hp hp0) with
    map_le_map_iff' := cuntzSemigroup_map_corner_le_iff hp }

end MatrixAndCornerPermanence

end Papers.arxiv_2101_09881
