module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarjick Bakshi, "Smooth torus quotients of
   Richardson varieties in the Grassmannian", arXiv:2112.08036,
   https://arxiv.org/abs/2112.08036, DOI: https://doi.org/10.1142/s0219498825501245. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_08036.Combinatorics
public import Papers.arxiv_2112_08036.ChartMatrices
public import Papers.arxiv_2112_08036.Transversality
public import Papers.arxiv_2112_08036.RichardsonIdeals
public import Papers.arxiv_2112_08036.ChartIdeals
public import PaperLib.AlgebraicGeometry.RegularLocus.Basic
public import PaperLib.AlgebraicGeometry.RegularLocus.Morphism

import TauCeti.RingTheory.GradedAlgebra.Quotient

/-!
# Global Billey–Coskun Theorem for Grassmannian Richardson Varieties

Global scheme-theoretic Billey–Coskun theorem on the regular and singular loci of Richardson
varieties `X_v^w = X(w) ∩ X^v` inside the Grassmannian `Gr(k, n)` over a perfect field `K`.

## Main declarations

- `pluckerIdealFactorGradedHom`, `projMapOfIdealLE`, `mem_projMapOfIdealLE_iff`: graded quotient
  homomorphisms and induced `Proj` morphisms for inclusions `J₁ ≤ J₂` of torus-weight-homogeneous
  Plücker ideals.
- `richardsonToSchubert`, `richardsonToOppSchubert`, `mem_richardsonToSchubert_iff`,
  `mem_richardsonToOppSchubert_iff`, `X_notMem_richardsonToSchubert_iff`,
  `X_notMem_richardsonToOppSchubert_iff`: canonical closed immersions `X_v^w ⟶ X(w)` and
  `X_v^w ⟶ X^v` and their pointwise ideal membership characterizations.
- `exists_X_notMem_proj`, `chartQuotToProj`, `isOpenImmersion_chartQuotToProj`,
  `opensRange_chartQuotToProj`, `exists_chartQuot_eq_of_X_notMem`,
  `mem_proj_regularLocus_iff_chartQuot`, `chartQuotToProj_comp_projMapOfIdealLE`: standard
  Plücker chart covering, open immersion `Spec(ChartQuot (chartIdealOfSet K I₀ S)) ⟶ Proj 𝒜`,
  compatibility with `Scheme.regularLocus`, and naturality under set inclusion `S₁ ⊆ S₂`.
- `mem_richardson_regularLocus_iff`, `not_mem_richardson_regularLocus_iff`: global Billey–Coskun
  characterization of the regular and singular loci of `X_v^w` (`Sing(X_v^w) = (Sing(X(w)) ∩ X_v^w)
  ∪ (Sing(X^v) ∩ X_v^w)`).

## Source correspondence

- Sarjick Bakshi, *Smooth torus quotients of Richardson varieties in the Grassmannian*
  (`arXiv:2112.08036`), Section 3 (Theorem 3.4): global Billey–Coskun
  regularity/singularity decomposition `Sing(X_v^w) = (Sing(X(w)) ∩ X_v^w) ∪ (Sing(X^v) ∩ X_v^w)`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_08036

open AlgebraicGeometry CategoryTheory HomogeneousLocalization MvPolynomial Module.Grassmannian

universe u

/-! ### 1. Graded Quotient Morphisms and `richardsonToSchubert` / `richardsonToOppSchubert` -/

section ClosedImmersions

/-- Graded ring homomorphism `pluckerTotalGrading K k n J₁ →+*ᵍ pluckerTotalGrading K k n J₂`
induced by an ideal inclusion `J₁ ≤ J₂`. -/
noncomputable def pluckerIdealFactorGradedHom {K : Type u} [CommRing K] {k n : ℕ}
    {J₁ J₂ : Ideal (MvPolynomial (Set.powersetCard (Fin n) k) K)} (hle : J₁ ≤ J₂) :
    pluckerTotalGrading K k n J₁ →+*ᵍ pluckerTotalGrading K k n J₂ where
  toRingHom := Ideal.Quotient.factor hle
  map_mem {_ _} hx := by
    obtain ⟨f, hf, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ J₁).mp hx
    exact TauCeti.GradedAlgebra.mk_mem_quotientPiece _ J₂ hf

@[simp]
theorem pluckerIdealFactorGradedHom_mk {K : Type u} [CommRing K] {k n : ℕ}
    {J₁ J₂ : Ideal (MvPolynomial (Set.powersetCard (Fin n) k) K)} (hle : J₁ ≤ J₂)
    (p : MvPolynomial (Set.powersetCard (Fin n) k) K) :
    pluckerIdealFactorGradedHom hle (Ideal.Quotient.mk J₁ p) = Ideal.Quotient.mk J₂ p := by
  rw [pluckerIdealFactorGradedHom]
  rfl

private theorem pluckerIdealFactorGradedHom_surjective {K : Type u} [CommRing K] {k n : ℕ}
    {J₁ J₂ : Ideal (MvPolynomial (Set.powersetCard (Fin n) k) K)} (hle : J₁ ≤ J₂) :
    Function.Surjective (pluckerIdealFactorGradedHom hle) := by
  intro y
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨Ideal.Quotient.mk J₁ p, pluckerIdealFactorGradedHom_mk hle p⟩

/-- Scheme morphism `Proj(K[p_I] / J₂) ⟶ Proj(K[p_I] / J₁)` induced by an inclusion `J₁ ≤ J₂` of
torus-weight-homogeneous Plücker ideals. -/
noncomputable def projMapOfIdealLE {K : Type u} [CommRing K] {k n : ℕ} (hk : 0 < k)
    {J₁ J₂ : Ideal (MvPolynomial (Set.powersetCard (Fin n) k) K)}
    (hJ₁ : let _ := gradedAlgebraTorusWeightSubmodule K k n
      J₁.IsHomogeneous (torusWeightSubmodule K k n))
    (hJ₂ : let _ := gradedAlgebraTorusWeightSubmodule K k n
      J₂.IsHomogeneous (torusWeightSubmodule K k n))
    (hle : J₁ ≤ J₂) :
    let _ := gradedAlgebraPluckerTotalGrading hk hJ₁
    let _ := gradedAlgebraPluckerTotalGrading hk hJ₂
    Proj (pluckerTotalGrading K k n J₂) ⟶ Proj (pluckerTotalGrading K k n J₁) :=
  let _ := gradedAlgebraPluckerTotalGrading hk hJ₁
  let _ := gradedAlgebraPluckerTotalGrading hk hJ₂
  Proj.map (pluckerIdealFactorGradedHom hle)
    (HomogeneousIdeal.irrelevant_le_map_of_surjective _
      (pluckerIdealFactorGradedHom_surjective hle))

/-- Pointwise homogeneous-ideal membership under `projMapOfIdealLE`. -/
theorem mem_projMapOfIdealLE_iff {K : Type u} [CommRing K] {k n : ℕ} (hk : 0 < k)
    {J₁ J₂ : Ideal (MvPolynomial (Set.powersetCard (Fin n) k) K)}
    (hJ₁ : let _ := gradedAlgebraTorusWeightSubmodule K k n
      J₁.IsHomogeneous (torusWeightSubmodule K k n))
    (hJ₂ : let _ := gradedAlgebraTorusWeightSubmodule K k n
      J₂.IsHomogeneous (torusWeightSubmodule K k n))
    (hle : J₁ ≤ J₂)
    (x : let _ := gradedAlgebraPluckerTotalGrading hk hJ₂
      Proj (pluckerTotalGrading K k n J₂))
    (p : MvPolynomial (Set.powersetCard (Fin n) k) K) :
    let _ := gradedAlgebraPluckerTotalGrading hk hJ₁
    let _ := gradedAlgebraPluckerTotalGrading hk hJ₂
    Ideal.Quotient.mk J₁ p ∈ (projMapOfIdealLE hk hJ₁ hJ₂ hle x).asHomogeneousIdeal ↔
      Ideal.Quotient.mk J₂ p ∈ x.asHomogeneousIdeal := by
  dsimp only
  let _ := gradedAlgebraPluckerTotalGrading hk hJ₁
  let _ := gradedAlgebraPluckerTotalGrading hk hJ₂
  rw [projMapOfIdealLE]
  change pluckerIdealFactorGradedHom hle (Ideal.Quotient.mk J₁ p) ∈ x.asHomogeneousIdeal ↔ _
  rw [pluckerIdealFactorGradedHom_mk]

/-- The Schubert ideal `schubertIdeal K w` is contained in `richardsonIdeal K v w`. -/
theorem schubertIdeal_le_richardsonIdeal (K : Type u) [CommRing K] {k n : ℕ}
    (v w : Set.powersetCard (Fin n) k) :
    schubertIdeal K w ≤ richardsonIdeal K v w := by
  rw [richardsonIdeal_eq_sup]
  exact le_sup_left

/-- The opposite Schubert ideal `oppSchubertIdeal K v` is contained in `richardsonIdeal K v w`. -/
theorem oppSchubertIdeal_le_richardsonIdeal (K : Type u) [CommRing K] {k n : ℕ}
    (v w : Set.powersetCard (Fin n) k) :
    oppSchubertIdeal K v ≤ richardsonIdeal K v w := by
  rw [richardsonIdeal_eq_sup]
  exact le_sup_right

/-- Canonical closed immersion `X_v^w ⟶ X(w)` from a Richardson variety into its ambient Schubert
variety. -/
noncomputable def richardsonToSchubert (K : Type u) [CommRing K] {k n : ℕ} (hk : 0 < k)
    (v w : Set.powersetCard (Fin n) k) :
    let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_richardsonIdeal K v w)
    let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_schubertIdeal K w)
    Proj (pluckerTotalGrading K k n (richardsonIdeal K v w)) ⟶
      Proj (pluckerTotalGrading K k n (schubertIdeal K w)) :=
  projMapOfIdealLE hk (isHomogeneous_schubertIdeal K w)
    (isHomogeneous_richardsonIdeal K v w) (schubertIdeal_le_richardsonIdeal K v w)

/-- Canonical closed immersion `X_v^w ⟶ X^v` from a Richardson variety into its ambient opposite
Schubert variety. -/
noncomputable def richardsonToOppSchubert (K : Type u) [CommRing K] {k n : ℕ} (hk : 0 < k)
    (v w : Set.powersetCard (Fin n) k) :
    let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_richardsonIdeal K v w)
    let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_oppSchubertIdeal K v)
    Proj (pluckerTotalGrading K k n (richardsonIdeal K v w)) ⟶
      Proj (pluckerTotalGrading K k n (oppSchubertIdeal K v)) :=
  projMapOfIdealLE hk (isHomogeneous_oppSchubertIdeal K v)
    (isHomogeneous_richardsonIdeal K v w) (oppSchubertIdeal_le_richardsonIdeal K v w)

/-- Pointwise homogeneous-ideal membership under `richardsonToSchubert`. -/
theorem mem_richardsonToSchubert_iff (K : Type u) [CommRing K] {k n : ℕ} (hk : 0 < k)
    (v w : Set.powersetCard (Fin n) k)
    (x : let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_richardsonIdeal K v w)
      Proj (pluckerTotalGrading K k n (richardsonIdeal K v w)))
    (p : MvPolynomial (Set.powersetCard (Fin n) k) K) :
    let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_richardsonIdeal K v w)
    let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_schubertIdeal K w)
    Ideal.Quotient.mk (schubertIdeal K w) p ∈
        ((richardsonToSchubert K hk v w) x).asHomogeneousIdeal ↔
      Ideal.Quotient.mk (richardsonIdeal K v w) p ∈ x.asHomogeneousIdeal :=
  mem_projMapOfIdealLE_iff hk (isHomogeneous_schubertIdeal K w)
    (isHomogeneous_richardsonIdeal K v w) (schubertIdeal_le_richardsonIdeal K v w) x p

/-- Pointwise homogeneous-ideal membership under `richardsonToOppSchubert`. -/
theorem mem_richardsonToOppSchubert_iff (K : Type u) [CommRing K] {k n : ℕ} (hk : 0 < k)
    (v w : Set.powersetCard (Fin n) k)
    (x : let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_richardsonIdeal K v w)
      Proj (pluckerTotalGrading K k n (richardsonIdeal K v w)))
    (p : MvPolynomial (Set.powersetCard (Fin n) k) K) :
    let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_richardsonIdeal K v w)
    let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_oppSchubertIdeal K v)
    Ideal.Quotient.mk (oppSchubertIdeal K v) p ∈
        ((richardsonToOppSchubert K hk v w) x).asHomogeneousIdeal ↔
      Ideal.Quotient.mk (richardsonIdeal K v w) p ∈ x.asHomogeneousIdeal :=
  mem_projMapOfIdealLE_iff hk (isHomogeneous_oppSchubertIdeal K v)
    (isHomogeneous_richardsonIdeal K v w) (oppSchubertIdeal_le_richardsonIdeal K v w) x p

/-- Non-vanishing of a Plücker coordinate `X I₀` is preserved and reflected by
`richardsonToSchubert`. -/
theorem X_notMem_richardsonToSchubert_iff (K : Type u) [CommRing K] {k n : ℕ} (hk : 0 < k)
    (v w I₀ : Set.powersetCard (Fin n) k)
    (x : let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_richardsonIdeal K v w)
      Proj (pluckerTotalGrading K k n (richardsonIdeal K v w))) :
    let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_richardsonIdeal K v w)
    let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_schubertIdeal K w)
    Ideal.Quotient.mk (schubertIdeal K w) (MvPolynomial.X I₀) ∉
        ((richardsonToSchubert K hk v w) x).asHomogeneousIdeal ↔
      Ideal.Quotient.mk (richardsonIdeal K v w) (MvPolynomial.X I₀) ∉ x.asHomogeneousIdeal :=
  not_congr (mem_richardsonToSchubert_iff K hk v w x (MvPolynomial.X I₀))

/-- Non-vanishing of a Plücker coordinate `X I₀` is preserved and reflected by
`richardsonToOppSchubert`. -/
theorem X_notMem_richardsonToOppSchubert_iff (K : Type u) [CommRing K] {k n : ℕ} (hk : 0 < k)
    (v w I₀ : Set.powersetCard (Fin n) k)
    (x : let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_richardsonIdeal K v w)
      Proj (pluckerTotalGrading K k n (richardsonIdeal K v w))) :
    let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_richardsonIdeal K v w)
    let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_oppSchubertIdeal K v)
    Ideal.Quotient.mk (oppSchubertIdeal K v) (MvPolynomial.X I₀) ∉
        ((richardsonToOppSchubert K hk v w) x).asHomogeneousIdeal ↔
      Ideal.Quotient.mk (richardsonIdeal K v w) (MvPolynomial.X I₀) ∉ x.asHomogeneousIdeal :=
  not_congr (mem_richardsonToOppSchubert_iff K hk v w x (MvPolynomial.X I₀))

end ClosedImmersions

/-! ### 2. Plücker Chart Covering and Compatibility with `awayPluckerEquivChartQuot` -/

section ChartCompatibility

/-- Every point of `Proj (pluckerTotalGrading K k n J)` lies in at least one standard affine
Plücker chart `D_+(X I₀)`. -/
theorem exists_X_notMem_proj {K : Type u} [CommRing K] {k n : ℕ} (hk : 0 < k)
    {J : Ideal (MvPolynomial (Set.powersetCard (Fin n) k) K)}
    (hJ : let _ := gradedAlgebraTorusWeightSubmodule K k n
      J.IsHomogeneous (torusWeightSubmodule K k n))
    (x : let _ := gradedAlgebraPluckerTotalGrading hk hJ
      Proj (pluckerTotalGrading K k n J)) :
    let _ := gradedAlgebraPluckerTotalGrading hk hJ
    ∃ I₀ : Set.powersetCard (Fin n) k,
      Ideal.Quotient.mk J (MvPolynomial.X I₀) ∉ x.asHomogeneousIdeal := by
  classical
  dsimp only
  let _ := MvPolynomial.gradedAlgebra (σ := Set.powersetCard (Fin n) k) (R := K)
  let _ := gradedAlgebraPluckerTotalGrading hk hJ
  let R := MvPolynomial (Set.powersetCard (Fin n) k) K
  let 𝒜 := pluckerTotalGrading K k n J
  by_contra hall
  push Not at hall
  refine x.not_irrelevant_le fun a ha ↦ ?_
  rw [← DirectSum.sum_support_decompose 𝒜 a]
  refine Ideal.sum_mem x.asHomogeneousIdeal.toIdeal fun m _ ↦ ?_
  by_cases hm : m = 0
  · subst hm
    have h0 : (DirectSum.decompose 𝒜 a 0 : R ⧸ J) = 0 := by
      simpa [GradedRing.proj_apply] using (HomogeneousIdeal.mem_irrelevant_iff 𝒜 a).mp ha
    rw [h0]
    exact x.asHomogeneousIdeal.toIdeal.zero_mem
  · obtain ⟨y, hy, hy_eq⟩ :=
      (TauCeti.GradedAlgebra.mem_quotientPiece_iff
        (MvPolynomial.homogeneousSubmodule _ K) J).mp
        (SetLike.coe_mem (DirectSum.decompose 𝒜 a m))
    rw [← hy_eq, y.as_sum, map_sum]
    refine Ideal.sum_mem x.asHomogeneousIdeal.toIdeal fun d hd ↦ ?_
    have hdeg : Finsupp.weight 1 d = m := hy (MvPolynomial.mem_support_iff.mp hd)
    have hsupp : d.support.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at hemp
      rw [hemp, map_zero] at hdeg
      exact hm hdeg.symm
    obtain ⟨I, hI⟩ := hsupp
    obtain ⟨e, he⟩ := Nat.exists_eq_succ_of_ne_zero (Finsupp.mem_support_iff.mp hI)
    rw [MvPolynomial.monomial_eq, Finsupp.prod, ← Finset.mul_prod_erase d.support _ hI, he,
      pow_succ, map_mul, map_mul, map_mul]
    exact x.asHomogeneousIdeal.toIdeal.mul_mem_left _
      (x.asHomogeneousIdeal.toIdeal.mul_mem_right _
        (x.asHomogeneousIdeal.toIdeal.mul_mem_left _ (hall I)))

/-- Open immersion from `Spec(ChartQuot (chartIdealOfSet K I₀ S))` onto the standard Plücker
chart `D_+(X I₀)` inside `Proj (pluckerTotalGrading K k n (pluckerIdealNat K n k ⊔ ⟨X_I : I ∈ S⟩))`.
-/
noncomputable def chartQuotToProj {K : Type u} [CommRing K] {k n : ℕ} (hk : 0 < k)
    (I₀ : Set.powersetCard (Fin n) k) (S : Set (Set.powersetCard (Fin n) k)) :
    let J := pluckerIdealNat K n k ⊔ Ideal.span (MvPolynomial.X '' S)
    let _ := gradedAlgebraPluckerTotalGrading hk
      (isHomogeneous_pluckerIdealNat_sup_span_X K n k S).2
    Spec (CommRingCat.of (ChartQuot (chartIdealOfSet K I₀ S))) ⟶
      Proj (pluckerTotalGrading K k n J) :=
  let J := pluckerIdealNat K n k ⊔ Ideal.span (MvPolynomial.X '' S)
  let _ := gradedAlgebraPluckerTotalGrading hk
    (isHomogeneous_pluckerIdealNat_sup_span_X K n k S).2
  Spec.map (CommRingCat.ofHom (awayPluckerEquivChartQuot hk I₀ S).toRingHom) ≫
    Proj.awayι (pluckerTotalGrading K k n J) (Ideal.Quotient.mk J (MvPolynomial.X I₀))
      (mk_X_mem_pluckerTotalGrading J I₀) Nat.zero_lt_one

private theorem isIso_specMap_awayPluckerEquivChartQuot {K : Type u} [CommRing K] {k n : ℕ}
    (hk : 0 < k) (I₀ : Set.powersetCard (Fin n) k) (S : Set (Set.powersetCard (Fin n) k)) :
    let _ := gradedAlgebraPluckerTotalGrading hk
      (isHomogeneous_pluckerIdealNat_sup_span_X K n k S).2
    IsIso (Spec.map (CommRingCat.ofHom
      (awayPluckerEquivChartQuot (K := K) hk I₀ S).toRingHom)) := by
  dsimp only
  let _ := gradedAlgebraPluckerTotalGrading hk
    (isHomogeneous_pluckerIdealNat_sup_span_X K n k S).2
  let e := (awayPluckerEquivChartQuot (K := K) hk I₀ S).toRingEquiv
  have : IsIso (CommRingCat.ofHom e.toRingHom) :=
    ⟨CommRingCat.ofHom e.symm.toRingHom,
      CommRingCat.hom_ext (RingHom.ext e.symm_apply_apply),
      CommRingCat.hom_ext (RingHom.ext e.apply_symm_apply)⟩
  exact Functor.map_isIso Scheme.Spec (CommRingCat.ofHom e.toRingHom).op

/-- `chartQuotToProj` is an open immersion. -/
theorem isOpenImmersion_chartQuotToProj {K : Type u} [CommRing K] {k n : ℕ} (hk : 0 < k)
    (I₀ : Set.powersetCard (Fin n) k) (S : Set (Set.powersetCard (Fin n) k)) :
    let _ := gradedAlgebraPluckerTotalGrading hk
      (isHomogeneous_pluckerIdealNat_sup_span_X K n k S).2
    IsOpenImmersion (chartQuotToProj (K := K) hk I₀ S) := by
  dsimp only
  let _ := gradedAlgebraPluckerTotalGrading hk
    (isHomogeneous_pluckerIdealNat_sup_span_X K n k S).2
  have := isIso_specMap_awayPluckerEquivChartQuot (K := K) hk I₀ S
  dsimp only at this
  rw [chartQuotToProj]
  infer_instance

/-- The open range of `chartQuotToProj hk I₀ S` is the basic open `D_+(X I₀)`. -/
theorem opensRange_chartQuotToProj {K : Type u} [CommRing K] {k n : ℕ} (hk : 0 < k)
    (I₀ : Set.powersetCard (Fin n) k) (S : Set (Set.powersetCard (Fin n) k)) :
    let J := pluckerIdealNat K n k ⊔ Ideal.span (MvPolynomial.X '' S)
    let _ := gradedAlgebraPluckerTotalGrading hk
      (isHomogeneous_pluckerIdealNat_sup_span_X K n k S).2
    let _ := isOpenImmersion_chartQuotToProj (K := K) hk I₀ S
    (chartQuotToProj (K := K) hk I₀ S).opensRange =
      Proj.basicOpen (pluckerTotalGrading K k n J) (Ideal.Quotient.mk J (MvPolynomial.X I₀)) := by
  dsimp only
  let J := pluckerIdealNat K n k ⊔ Ideal.span (MvPolynomial.X '' S)
  let _ := gradedAlgebraPluckerTotalGrading hk
    (isHomogeneous_pluckerIdealNat_sup_span_X K n k S).2
  have : IsOpenImmersion (chartQuotToProj (K := K) hk I₀ S) :=
    isOpenImmersion_chartQuotToProj hk I₀ S
  have := isIso_specMap_awayPluckerEquivChartQuot (K := K) hk I₀ S
  dsimp only at this
  ext x
  change x ∈ Set.range (chartQuotToProj (K := K) hk I₀ S) ↔ _
  rw [chartQuotToProj, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
  have hsurj : Function.Surjective
      (Spec.map (CommRingCat.ofHom
        (awayPluckerEquivChartQuot (K := K) hk I₀ S).toRingEquiv.toRingHom)).base := by
    intro q
    refine ⟨PrimeSpectrum.comap
      (awayPluckerEquivChartQuot (K := K) hk I₀ S).symm.toRingEquiv.toRingHom q, ?_⟩
    apply PrimeSpectrum.ext; ext a
    change (awayPluckerEquivChartQuot (K := K) hk I₀ S).symm
      ((awayPluckerEquivChartQuot (K := K) hk I₀ S) a) ∈ q.asIdeal ↔ a ∈ q.asIdeal
    rw [AlgEquiv.symm_apply_apply]
  rw [Set.range_eq_univ.mpr hsurj, Set.image_univ]
  exact Set.ext_iff.mp (congrArg SetLike.coe (Proj.opensRange_awayι
    (pluckerTotalGrading K k n J) (Ideal.Quotient.mk J (MvPolynomial.X I₀))
    (mk_X_mem_pluckerTotalGrading J I₀) Nat.zero_lt_one)) x

/-- Every point of `Proj` lying in `D_+(X I₀)` lifts to a prime in `ChartQuot (chartIdealOfSet K I₀
S)` along `chartQuotToProj`. -/
theorem exists_chartQuot_eq_of_X_notMem {K : Type u} [CommRing K] {k n : ℕ} (hk : 0 < k)
    (I₀ : Set.powersetCard (Fin n) k) (S : Set (Set.powersetCard (Fin n) k))
    (x : let J := pluckerIdealNat K n k ⊔ Ideal.span (MvPolynomial.X '' S)
      let _ := gradedAlgebraPluckerTotalGrading hk
        (isHomogeneous_pluckerIdealNat_sup_span_X K n k S).2
      Proj (pluckerTotalGrading K k n J))
    (hx :
      let _ := gradedAlgebraPluckerTotalGrading hk
        (isHomogeneous_pluckerIdealNat_sup_span_X K n k S).2
      Ideal.Quotient.mk (pluckerIdealNat K n k ⊔ Ideal.span (MvPolynomial.X '' S))
        (MvPolynomial.X I₀) ∉ x.asHomogeneousIdeal) :
    let _ := gradedAlgebraPluckerTotalGrading hk
      (isHomogeneous_pluckerIdealNat_sup_span_X K n k S).2
    ∃ q : PrimeSpectrum (ChartQuot (chartIdealOfSet K I₀ S)),
      chartQuotToProj (K := K) hk I₀ S q = x := by
  dsimp only
  let _ := gradedAlgebraPluckerTotalGrading hk
    (isHomogeneous_pluckerIdealNat_sup_span_X K n k S).2
  have : IsOpenImmersion (chartQuotToProj (K := K) hk I₀ S) :=
    isOpenImmersion_chartQuotToProj hk I₀ S
  have hopen := opensRange_chartQuotToProj (K := K) hk I₀ S
  dsimp only at hopen
  have hmem : x ∈ (chartQuotToProj (K := K) hk I₀ S).opensRange := by
    rw [hopen, Proj.mem_basicOpen]; exact hx
  exact hmem

/-- Membership of `chartQuotToProj hk I₀ S q` in `Scheme.regularLocus` of `Proj` is equivalent to
membership of `q` in `TauCeti.Excellence.regularLocus (ChartQuot (chartIdealOfSet K I₀ S))`. -/
theorem mem_proj_regularLocus_iff_chartQuot {K : Type u} [CommRing K] {k n : ℕ} (hk : 0 < k)
    (I₀ : Set.powersetCard (Fin n) k) (S : Set (Set.powersetCard (Fin n) k))
    (q : PrimeSpectrum (ChartQuot (chartIdealOfSet K I₀ S))) :
    let J := pluckerIdealNat K n k ⊔ Ideal.span (MvPolynomial.X '' S)
    let _ := gradedAlgebraPluckerTotalGrading hk
      (isHomogeneous_pluckerIdealNat_sup_span_X K n k S).2
    chartQuotToProj (K := K) hk I₀ S q ∈ (Proj (pluckerTotalGrading K k n J)).regularLocus ↔
      q ∈ TauCeti.Excellence.regularLocus (ChartQuot (chartIdealOfSet K I₀ S)) := by
  let _ := gradedAlgebraPluckerTotalGrading hk
    (isHomogeneous_pluckerIdealNat_sup_span_X K n k S).2
  have _ : IsOpenImmersion (chartQuotToProj (K := K) hk I₀ S) :=
    isOpenImmersion_chartQuotToProj hk I₀ S
  exact (Set.ext_iff.mp
    (Scheme.Hom.preimage_regularLocus_of_isOpenImmersion (chartQuotToProj (K := K) hk I₀ S))
    q).trans (Set.ext_iff.mp
      (Scheme.regularLocus_Spec (CommRingCat.of (ChartQuot (chartIdealOfSet K I₀ S)))) q)

/-- Vanishing of a Plücker coordinate `X_I` at `chartQuotToProj hk I₀ S q` is equivalent to
membership of the `I`-th chart minor in `q.asIdeal`. -/
theorem chartQuotToProj_X_mem_iff {K : Type u} [CommRing K] {k n : ℕ} (hk : 0 < k)
    (I₀ : Set.powersetCard (Fin n) k) (S : Set (Set.powersetCard (Fin n) k))
    (q : PrimeSpectrum (ChartQuot (chartIdealOfSet K I₀ S)))
    (I : Set.powersetCard (Fin n) k) :
    let J := pluckerIdealNat K n k ⊔ Ideal.span (MvPolynomial.X '' S)
    let _ := gradedAlgebraPluckerTotalGrading hk
      (isHomogeneous_pluckerIdealNat_sup_span_X K n k S).2
    Ideal.Quotient.mk J (MvPolynomial.X I) ∈
        (chartQuotToProj (K := K) hk I₀ S q).asHomogeneousIdeal ↔
      Ideal.Quotient.mk (chartIdealOfSet K I₀ S)
          (TauCeti.plucker (Module.Grassmannian.pluckerChartMatrix K I₀) I) ∈ q.asIdeal := by
  dsimp only
  let J := pluckerIdealNat K n k ⊔ Ideal.span (MvPolynomial.X '' S)
  let _ := gradedAlgebraPluckerTotalGrading hk
    (isHomogeneous_pluckerIdealNat_sup_span_X K n k S).2
  let 𝒜 := pluckerTotalGrading K k n J
  let e := awayPluckerEquivChartQuot (K := K) hk I₀ S
  have hpre := Proj.awayι_preimage_basicOpen 𝒜
    (mk_X_mem_pluckerTotalGrading J I₀) Nat.zero_lt_one
    (mk_X_mem_pluckerTotalGrading J I) Nat.zero_lt_one
  have hmem := Set.ext_iff.mp (congrArg SetLike.coe hpre)
    (PrimeSpectrum.comap e.toRingHom q)
  have hnot : Ideal.Quotient.mk J (MvPolynomial.X I) ∉
        (chartQuotToProj (K := K) hk I₀ S q).asHomogeneousIdeal ↔
      Ideal.Quotient.mk (chartIdealOfSet K I₀ S)
          (TauCeti.plucker (Module.Grassmannian.pluckerChartMatrix K I₀) I) ∉ q.asIdeal := by
    have hpt : chartQuotToProj (K := K) hk I₀ S q =
        Proj.awayι 𝒜 (Ideal.Quotient.mk J (MvPolynomial.X I₀))
          (mk_X_mem_pluckerTotalGrading J I₀) Nat.zero_lt_one
          (PrimeSpectrum.comap e.toRingHom q) := by
      rw [chartQuotToProj]; rfl
    rw [hpt]
    have h1 : Proj.awayι 𝒜 (Ideal.Quotient.mk J (MvPolynomial.X I₀))
          (mk_X_mem_pluckerTotalGrading J I₀) Nat.zero_lt_one
          (PrimeSpectrum.comap e.toRingHom q) ∈
        Proj.basicOpen 𝒜 (Ideal.Quotient.mk J (MvPolynomial.X I)) ↔
      PrimeSpectrum.comap e.toRingHom q ∈
        PrimeSpectrum.basicOpen (Away.isLocalizationElem
          (mk_X_mem_pluckerTotalGrading J I₀) (mk_X_mem_pluckerTotalGrading J I)) := hmem
    have h2 : Ideal.Quotient.mk J (MvPolynomial.X I) ∉
        (Proj.awayι 𝒜 (Ideal.Quotient.mk J (MvPolynomial.X I₀))
          (mk_X_mem_pluckerTotalGrading J I₀) Nat.zero_lt_one
          (PrimeSpectrum.comap e.toRingHom q)).asHomogeneousIdeal ↔
      PrimeSpectrum.comap e.toRingHom q ∈
        PrimeSpectrum.basicOpen (Away.isLocalizationElem
          (mk_X_mem_pluckerTotalGrading J I₀) (mk_X_mem_pluckerTotalGrading J I)) :=
      (Proj.mem_basicOpen 𝒜 _ _).symm.trans h1
    refine h2.trans ?_
    change Away.isLocalizationElem (mk_X_mem_pluckerTotalGrading J I₀)
        (mk_X_mem_pluckerTotalGrading J I) ∉ (PrimeSpectrum.comap e.toRingHom q).asIdeal ↔ _
    have helem : Away.isLocalizationElem (mk_X_mem_pluckerTotalGrading J I₀)
          (mk_X_mem_pluckerTotalGrading J I) =
        Away.mk 𝒜 (mk_X_mem_pluckerTotalGrading J I₀) 1
          (Ideal.Quotient.mk J (MvPolynomial.X I)) (mk_X_mem_pluckerTotalGrading J I) := by
      simp [Away.isLocalizationElem, pow_one]; rfl
    rw [helem]
    change e (Away.mk 𝒜 (mk_X_mem_pluckerTotalGrading J I₀) 1
        (Ideal.Quotient.mk J (MvPolynomial.X I)) (mk_X_mem_pluckerTotalGrading J I)) ∉
        q.asIdeal ↔ _
    rw [awayPluckerEquivChartQuot_ratio]
  exact not_iff_not.mp hnot

/-- Naturality of `awayPluckerEquivChartQuot` with respect to `Away.map` for
`pluckerIdealFactorGradedHom`. -/
private theorem awayPluckerEquivChartQuot_comp_awayMap {K : Type u} [CommRing K] {k n : ℕ}
    (hk : 0 < k) (I₀ : Set.powersetCard (Fin n) k)
    {S₁ S₂ : Set (Set.powersetCard (Fin n) k)} (hS : S₁ ⊆ S₂) :
    let J₁ := pluckerIdealNat K n k ⊔ Ideal.span (MvPolynomial.X '' S₁)
    let J₂ := pluckerIdealNat K n k ⊔ Ideal.span (MvPolynomial.X '' S₂)
    let _ := gradedAlgebraPluckerTotalGrading hk
      (isHomogeneous_pluckerIdealNat_sup_span_X K n k S₁).2
    let _ := gradedAlgebraPluckerTotalGrading hk
      (isHomogeneous_pluckerIdealNat_sup_span_X K n k S₂).2
    let hle : J₁ ≤ J₂ := sup_le_sup_left (Ideal.span_mono (Set.image_mono hS)) _
    (awayPluckerEquivChartQuot hk I₀ S₂).toRingHom.comp
        (Away.map (pluckerIdealFactorGradedHom hle) (Ideal.Quotient.mk J₁ (MvPolynomial.X I₀))) =
      (Ideal.Quotient.factor (chartIdealOfSet_mono K I₀ hS)).comp
        (awayPluckerEquivChartQuot hk I₀ S₁).toRingHom := by
  dsimp only
  let J₁ := pluckerIdealNat K n k ⊔ Ideal.span (MvPolynomial.X '' S₁)
  let J₂ := pluckerIdealNat K n k ⊔ Ideal.span (MvPolynomial.X '' S₂)
  let _ := gradedAlgebraPluckerTotalGrading hk
    (isHomogeneous_pluckerIdealNat_sup_span_X K n k S₁).2
  let _ := gradedAlgebraPluckerTotalGrading hk
    (isHomogeneous_pluckerIdealNat_sup_span_X K n k S₂).2
  let hle : J₁ ≤ J₂ := sup_le_sup_left (Ideal.span_mono (Set.image_mono hS)) _
  ext z
  obtain ⟨d, a, ha, rfl⟩ := Away.mk_surjective (pluckerTotalGrading K k n J₁)
    (mk_X_mem_pluckerTotalGrading J₁ I₀) z
  obtain ⟨f, hf, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ J₁).mp ha
  change awayPluckerEquivChartQuot hk I₀ S₂
      (Away.map (pluckerIdealFactorGradedHom hle) (Ideal.Quotient.mk J₁ (MvPolynomial.X I₀))
        (Away.mk (pluckerTotalGrading K k n J₁) (mk_X_mem_pluckerTotalGrading J₁ I₀) d
          (Ideal.Quotient.mk J₁ f) ha)) =
    Ideal.Quotient.factor (chartIdealOfSet_mono K I₀ hS)
      (awayPluckerEquivChartQuot hk I₀ S₁
        (Away.mk (pluckerTotalGrading K k n J₁) (mk_X_mem_pluckerTotalGrading J₁ I₀) d
          (Ideal.Quotient.mk J₁ f) ha))
  rw [Away.map_mk]
  have hf₂ : Ideal.Quotient.mk J₂ f ∈ pluckerTotalGrading K k n J₂ (d • 1) :=
    TauCeti.GradedAlgebra.mk_mem_quotientPiece _ J₂ hf
  change awayPluckerEquivChartQuot hk I₀ S₂
      (Away.mk (pluckerTotalGrading K k n J₂) (mk_X_mem_pluckerTotalGrading J₂ I₀) d
        (Ideal.Quotient.mk J₂ f) hf₂) = _
  rw [awayPluckerEquivChartQuot_mk, awayPluckerEquivChartQuot_mk]
  rfl

/-- Naturality square relating `chartQuotToProj` and `projMapOfIdealLE` under `S₁ ⊆ S₂`. -/
theorem chartQuotToProj_comp_projMapOfIdealLE {K : Type u} [CommRing K] {k n : ℕ} (hk : 0 < k)
    (I₀ : Set.powersetCard (Fin n) k) {S₁ S₂ : Set (Set.powersetCard (Fin n) k)} (hS : S₁ ⊆ S₂) :
    let J₁ := pluckerIdealNat K n k ⊔ Ideal.span (MvPolynomial.X '' S₁)
    let J₂ := pluckerIdealNat K n k ⊔ Ideal.span (MvPolynomial.X '' S₂)
    let _ := gradedAlgebraPluckerTotalGrading hk
      (isHomogeneous_pluckerIdealNat_sup_span_X K n k S₁).2
    let _ := gradedAlgebraPluckerTotalGrading hk
      (isHomogeneous_pluckerIdealNat_sup_span_X K n k S₂).2
    let hle : J₁ ≤ J₂ := sup_le_sup_left (Ideal.span_mono (Set.image_mono hS)) _
    chartQuotToProj (K := K) hk I₀ S₂ ≫
        projMapOfIdealLE hk (isHomogeneous_pluckerIdealNat_sup_span_X K n k S₁).2
          (isHomogeneous_pluckerIdealNat_sup_span_X K n k S₂).2 hle =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor (chartIdealOfSet_mono K I₀ hS))) ≫
        chartQuotToProj (K := K) hk I₀ S₁ := by
  dsimp only
  let J₁ := pluckerIdealNat K n k ⊔ Ideal.span (MvPolynomial.X '' S₁)
  let J₂ := pluckerIdealNat K n k ⊔ Ideal.span (MvPolynomial.X '' S₂)
  let _ := gradedAlgebraPluckerTotalGrading hk
    (isHomogeneous_pluckerIdealNat_sup_span_X K n k S₁).2
  let _ := gradedAlgebraPluckerTotalGrading hk
    (isHomogeneous_pluckerIdealNat_sup_span_X K n k S₂).2
  let hle : J₁ ≤ J₂ := sup_le_sup_left (Ideal.span_mono (Set.image_mono hS)) _
  have hcomm := Proj.awayι_comp_map (pluckerIdealFactorGradedHom hle)
    (HomogeneousIdeal.irrelevant_le_map_of_surjective _
      (pluckerIdealFactorGradedHom_surjective hle))
    Nat.zero_lt_one (Ideal.Quotient.mk J₁ (MvPolynomial.X I₀))
    (mk_X_mem_pluckerTotalGrading J₁ I₀)
  change Proj.awayι (pluckerTotalGrading K k n J₂) (Ideal.Quotient.mk J₂ (MvPolynomial.X I₀))
      (mk_X_mem_pluckerTotalGrading J₂ I₀) Nat.zero_lt_one ≫
      Proj.map (pluckerIdealFactorGradedHom hle) _ =
    Spec.map (CommRingCat.ofHom (Away.map (pluckerIdealFactorGradedHom hle)
      (Ideal.Quotient.mk J₁ (MvPolynomial.X I₀)))) ≫
      Proj.awayι (pluckerTotalGrading K k n J₁) (Ideal.Quotient.mk J₁ (MvPolynomial.X I₀))
        (mk_X_mem_pluckerTotalGrading J₁ I₀) Nat.zero_lt_one at hcomm
  have hring : (awayPluckerEquivChartQuot (K := K) hk I₀ S₂).toRingHom.comp
        (Away.map (pluckerIdealFactorGradedHom hle) (Ideal.Quotient.mk J₁ (MvPolynomial.X I₀))) =
      (Ideal.Quotient.factor (chartIdealOfSet_mono K I₀ hS)).comp
        (awayPluckerEquivChartQuot (K := K) hk I₀ S₁).toRingHom :=
    awayPluckerEquivChartQuot_comp_awayMap hk I₀ hS
  have hspec :
      Spec.map (CommRingCat.ofHom
        (awayPluckerEquivChartQuot (K := K) hk I₀ S₂).toRingEquiv.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (Away.map (pluckerIdealFactorGradedHom hle)
          (Ideal.Quotient.mk J₁ (MvPolynomial.X I₀)))) =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor (chartIdealOfSet_mono K I₀ hS))) ≫
        Spec.map (CommRingCat.ofHom
          (awayPluckerEquivChartQuot (K := K) hk I₀ S₁).toRingEquiv.toRingHom) := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg (fun φ ↦ Spec.map (CommRingCat.ofHom φ)) hring
  calc chartQuotToProj (K := K) hk I₀ S₂ ≫
        projMapOfIdealLE hk (isHomogeneous_pluckerIdealNat_sup_span_X K n k S₁).2
          (isHomogeneous_pluckerIdealNat_sup_span_X K n k S₂).2 hle
      = Spec.map (CommRingCat.ofHom
          (awayPluckerEquivChartQuot (K := K) hk I₀ S₂).toRingEquiv.toRingHom) ≫
        (Proj.awayι (pluckerTotalGrading K k n J₂) (Ideal.Quotient.mk J₂ (MvPolynomial.X I₀))
          (mk_X_mem_pluckerTotalGrading J₂ I₀) Nat.zero_lt_one ≫
          Proj.map (pluckerIdealFactorGradedHom hle) _) := by
        rw [chartQuotToProj, projMapOfIdealLE, Category.assoc]
    _ = Spec.map (CommRingCat.ofHom
          (awayPluckerEquivChartQuot (K := K) hk I₀ S₂).toRingEquiv.toRingHom) ≫
        (Spec.map (CommRingCat.ofHom (Away.map (pluckerIdealFactorGradedHom hle)
          (Ideal.Quotient.mk J₁ (MvPolynomial.X I₀)))) ≫
          Proj.awayι (pluckerTotalGrading K k n J₁) (Ideal.Quotient.mk J₁ (MvPolynomial.X I₀))
            (mk_X_mem_pluckerTotalGrading J₁ I₀) Nat.zero_lt_one) := by
        rw [hcomm]; rfl
    _ = (Spec.map (CommRingCat.ofHom
          (awayPluckerEquivChartQuot (K := K) hk I₀ S₂).toRingEquiv.toRingHom) ≫
          Spec.map (CommRingCat.ofHom (Away.map (pluckerIdealFactorGradedHom hle)
            (Ideal.Quotient.mk J₁ (MvPolynomial.X I₀))))) ≫
        Proj.awayι (pluckerTotalGrading K k n J₁) (Ideal.Quotient.mk J₁ (MvPolynomial.X I₀))
          (mk_X_mem_pluckerTotalGrading J₁ I₀) Nat.zero_lt_one :=
        (Category.assoc _ _ _).symm
    _ = (Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor (chartIdealOfSet_mono K I₀ hS))) ≫
          Spec.map (CommRingCat.ofHom
            (awayPluckerEquivChartQuot (K := K) hk I₀ S₁).toRingEquiv.toRingHom)) ≫
        Proj.awayι (pluckerTotalGrading K k n J₁) (Ideal.Quotient.mk J₁ (MvPolynomial.X I₀))
          (mk_X_mem_pluckerTotalGrading J₁ I₀) Nat.zero_lt_one := by
        rw [hspec]
    _ = Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor (chartIdealOfSet_mono K I₀ hS))) ≫
        chartQuotToProj (K := K) hk I₀ S₁ := by
        rw [chartQuotToProj, Category.assoc]

end ChartCompatibility

/-! ### 3. Global Billey–Coskun Theorem -/

section BilleyCoskunTheorem

private theorem mem_regularLocus_chartQuot_congr {K : Type u} [CommRing K] {k n : ℕ}
    {I₀ : Set.powersetCard (Fin n) k}
    {J₁ J₂ : Ideal (MvPolynomial (Module.Grassmannian.PluckerChartIdx I₀) K)}
    (hJ : J₁ = J₂)
    (p : PrimeSpectrum (MvPolynomial (Module.Grassmannian.PluckerChartIdx I₀) K))
    (hp₁ : J₁ ≤ p.asIdeal) (hp₂ : J₂ ≤ p.asIdeal) :
    (⟨Ideal.map (Ideal.Quotient.mk J₁) p.asIdeal,
        Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])⟩ :
      PrimeSpectrum (ChartQuot J₁)) ∈ TauCeti.Excellence.regularLocus (ChartQuot J₁) ↔
    (⟨Ideal.map (Ideal.Quotient.mk J₂) p.asIdeal,
        Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])⟩ :
      PrimeSpectrum (ChartQuot J₂)) ∈ TauCeti.Excellence.regularLocus (ChartQuot J₂) := by
  subst hJ
  rfl

private theorem mem_proj_regularLocus_iff_sup_of_borel {K : Type u} [Field K] [PerfectField K]
    {k n : ℕ} (hk : 0 < k)
    {Sw Sv Svw : Set (Set.powersetCard (Fin n) k)}
    (hSw : Sw ⊆ Svw) (hSv : Sv ⊆ Svw)
    (hchart : ∀ I₀ : Set.powersetCard (Fin n) k,
      chartIdealOfSet K I₀ Svw = chartIdealOfSet K I₀ Sw ⊔ chartIdealOfSet K I₀ Sv)
    (hBw : ∀ I₀ : Set.powersetCard (Fin n) k, IsUpperTriInvariant (chartIdealOfSet K I₀ Sw))
    (hBv : ∀ I₀ : Set.powersetCard (Fin n) k, IsLowerTriInvariant (chartIdealOfSet K I₀ Sv))
    {Jw Jv Jvw : Ideal (MvPolynomial (Set.powersetCard (Fin n) k) K)}
    (hJw_eq : Jw = pluckerIdealNat K n k ⊔ Ideal.span (MvPolynomial.X '' Sw))
    (hJv_eq : Jv = pluckerIdealNat K n k ⊔ Ideal.span (MvPolynomial.X '' Sv))
    (hJvw_eq : Jvw = pluckerIdealNat K n k ⊔ Ideal.span (MvPolynomial.X '' Svw))
    (hJw : let _ := gradedAlgebraTorusWeightSubmodule K k n
      Jw.IsHomogeneous (torusWeightSubmodule K k n))
    (hJv : let _ := gradedAlgebraTorusWeightSubmodule K k n
      Jv.IsHomogeneous (torusWeightSubmodule K k n))
    (hJvw : let _ := gradedAlgebraTorusWeightSubmodule K k n
      Jvw.IsHomogeneous (torusWeightSubmodule K k n))
    (hle_w : Jw ≤ Jvw) (hle_v : Jv ≤ Jvw)
    (x : let _ := gradedAlgebraPluckerTotalGrading hk hJvw
      Proj (pluckerTotalGrading K k n Jvw)) :
    let _ := gradedAlgebraPluckerTotalGrading hk hJvw
    let _ := gradedAlgebraPluckerTotalGrading hk hJw
    let _ := gradedAlgebraPluckerTotalGrading hk hJv
    x ∈ (Proj (pluckerTotalGrading K k n Jvw)).regularLocus ↔
      projMapOfIdealLE hk hJw hJvw hle_w x ∈
        (Proj (pluckerTotalGrading K k n Jw)).regularLocus ∧
      projMapOfIdealLE hk hJv hJvw hle_v x ∈
        (Proj (pluckerTotalGrading K k n Jv)).regularLocus := by
  subst hJw_eq hJv_eq hJvw_eq
  dsimp only
  let _ := gradedAlgebraPluckerTotalGrading hk hJvw
  let _ := gradedAlgebraPluckerTotalGrading hk hJw
  let _ := gradedAlgebraPluckerTotalGrading hk hJv
  obtain ⟨I₀, hxI₀⟩ := exists_X_notMem_proj hk hJvw x
  obtain ⟨q_vw, hq_vw⟩ := exists_chartQuot_eq_of_X_notMem hk I₀ Svw x hxI₀
  let p : PrimeSpectrum (MvPolynomial (Module.Grassmannian.PluckerChartIdx I₀) K) :=
    PrimeSpectrum.comap (Ideal.Quotient.mk (chartIdealOfSet K I₀ Svw)) q_vw
  have hp_vw : chartIdealOfSet K I₀ Svw ≤ p.asIdeal := by
    intro f hf
    change Ideal.Quotient.mk (chartIdealOfSet K I₀ Svw) f ∈ q_vw.asIdeal
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hf]
    exact q_vw.asIdeal.zero_mem
  have hp_sup : chartIdealOfSet K I₀ Sw ⊔ chartIdealOfSet K I₀ Sv ≤ p.asIdeal := by
    rwa [← hchart I₀]
  let p_vw : PrimeSpectrum (ChartQuot (chartIdealOfSet K I₀ Svw)) :=
    ⟨Ideal.map (Ideal.Quotient.mk (chartIdealOfSet K I₀ Svw)) p.asIdeal,
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])⟩
  let p_w : PrimeSpectrum (ChartQuot (chartIdealOfSet K I₀ Sw)) :=
    ⟨Ideal.map (Ideal.Quotient.mk (chartIdealOfSet K I₀ Sw)) p.asIdeal,
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
        rw [Ideal.mk_ker]; exact (chartIdealOfSet_mono K I₀ hSw).trans hp_vw)⟩
  let p_v : PrimeSpectrum (ChartQuot (chartIdealOfSet K I₀ Sv)) :=
    ⟨Ideal.map (Ideal.Quotient.mk (chartIdealOfSet K I₀ Sv)) p.asIdeal,
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
        rw [Ideal.mk_ker]; exact (chartIdealOfSet_mono K I₀ hSv).trans hp_vw)⟩
  have hq_vw_eq : q_vw = p_vw := by
    apply PrimeSpectrum.ext
    change q_vw.asIdeal =
      Ideal.map (Ideal.Quotient.mk (chartIdealOfSet K I₀ Svw))
        (Ideal.comap (Ideal.Quotient.mk (chartIdealOfSet K I₀ Svw)) q_vw.asIdeal)
    exact (Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective q_vw.asIdeal).symm
  have hcomap_factor : ∀ (S' : Set (Set.powersetCard (Fin n) k)) (hS' : S' ⊆ Svw),
      PrimeSpectrum.comap (Ideal.Quotient.factor (chartIdealOfSet_mono K I₀ hS')) q_vw =
        ⟨Ideal.map (Ideal.Quotient.mk (chartIdealOfSet K I₀ S')) p.asIdeal,
          Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
            rw [Ideal.mk_ker]; exact (chartIdealOfSet_mono K I₀ hS').trans hp_vw)⟩ := by
    intro S' hS'
    apply PrimeSpectrum.ext
    have hcomp : Ideal.comap (Ideal.Quotient.mk (chartIdealOfSet K I₀ S'))
        (Ideal.comap (Ideal.Quotient.factor (chartIdealOfSet_mono K I₀ hS')) q_vw.asIdeal) =
        p.asIdeal := by
      ext f
      rfl
    change Ideal.comap (Ideal.Quotient.factor (chartIdealOfSet_mono K I₀ hS')) q_vw.asIdeal =
      Ideal.map (Ideal.Quotient.mk (chartIdealOfSet K I₀ S')) p.asIdeal
    rw [← hcomp, Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]
  have hreg_vw : x ∈ (Proj (pluckerTotalGrading K k n _)).regularLocus ↔
      p_vw ∈ TauCeti.Excellence.regularLocus (ChartQuot (chartIdealOfSet K I₀ Svw)) := by
    rw [← hq_vw, hq_vw_eq]
    exact mem_proj_regularLocus_iff_chartQuot hk I₀ Svw p_vw
  have hreg_w : projMapOfIdealLE hk hJw hJvw hle_w x ∈
      (Proj (pluckerTotalGrading K k n _)).regularLocus ↔
      p_w ∈ TauCeti.Excellence.regularLocus (ChartQuot (chartIdealOfSet K I₀ Sw)) := by
    have hnat := chartQuotToProj_comp_projMapOfIdealLE (K := K) hk I₀ hSw
    have hpt : projMapOfIdealLE hk hJw hJvw hle_w x =
        chartQuotToProj (K := K) hk I₀ Sw p_w := by
      rw [← hq_vw]
      have h1 := congrArg (fun f ↦ f q_vw) hnat
      change projMapOfIdealLE hk hJw hJvw hle_w (chartQuotToProj (K := K) hk I₀ Svw q_vw) =
        chartQuotToProj (K := K) hk I₀ Sw
          (PrimeSpectrum.comap (Ideal.Quotient.factor (chartIdealOfSet_mono K I₀ hSw)) q_vw) at h1
      rw [h1, hcomap_factor Sw hSw]
    rw [hpt]
    exact mem_proj_regularLocus_iff_chartQuot hk I₀ Sw p_w
  have hreg_v : projMapOfIdealLE hk hJv hJvw hle_v x ∈
      (Proj (pluckerTotalGrading K k n _)).regularLocus ↔
      p_v ∈ TauCeti.Excellence.regularLocus (ChartQuot (chartIdealOfSet K I₀ Sv)) := by
    have hnat := chartQuotToProj_comp_projMapOfIdealLE (K := K) hk I₀ hSv
    have hpt : projMapOfIdealLE hk hJv hJvw hle_v x =
        chartQuotToProj (K := K) hk I₀ Sv p_v := by
      rw [← hq_vw]
      have h1 := congrArg (fun f ↦ f q_vw) hnat
      change projMapOfIdealLE hk hJv hJvw hle_v (chartQuotToProj (K := K) hk I₀ Svw q_vw) =
        chartQuotToProj (K := K) hk I₀ Sv
          (PrimeSpectrum.comap (Ideal.Quotient.factor (chartIdealOfSet_mono K I₀ hSv)) q_vw) at h1
      rw [h1, hcomap_factor Sv hSv]
    rw [hpt]
    exact mem_proj_regularLocus_iff_chartQuot hk I₀ Sv p_v
  have htrans := mem_regularLocus_sup_iff_of_borel_invariance (hBw I₀) (hBv I₀) p hp_sup
  rw [hreg_vw, hreg_w, hreg_v, mem_regularLocus_chartQuot_congr (hchart I₀) p hp_vw hp_sup]
  exact htrans

/-- **Global Billey–Coskun theorem**: over a perfect field `K`, a point `x` of the Richardson
variety `X_v^w` lies in its regular locus if and only if its images in the Schubert variety `X(w)`
and the opposite Schubert variety `X^v` both lie in their respective regular loci. -/
theorem mem_richardson_regularLocus_iff {K : Type u} [Field K] [PerfectField K]
    {k n : ℕ} (hk : 0 < k) (v w : Set.powersetCard (Fin n) k)
    (x : let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_richardsonIdeal K v w)
      Proj (pluckerTotalGrading K k n (richardsonIdeal K v w))) :
    let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_richardsonIdeal K v w)
    let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_schubertIdeal K w)
    let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_oppSchubertIdeal K v)
    x ∈ (Proj (pluckerTotalGrading K k n (richardsonIdeal K v w))).regularLocus ↔
      (richardsonToSchubert K hk v w) x ∈
        (Proj (pluckerTotalGrading K k n (schubertIdeal K w))).regularLocus ∧
      (richardsonToOppSchubert K hk v w) x ∈
        (Proj (pluckerTotalGrading K k n (oppSchubertIdeal K v))).regularLocus := by
  exact mem_proj_regularLocus_iff_sup_of_borel hk
    (Sw := {I | ¬ bruhatLE I w}) (Sv := {I | ¬ bruhatLE v I})
    (Svw := {I | ¬ (bruhatLE v I ∧ bruhatLE I w)})
    (fun _ hIw ⟨_, h2⟩ ↦ hIw h2) (fun _ hvI ⟨h1, _⟩ ↦ hvI h1)
    (fun I₀ ↦ by
      rw [← richardsonChartIdeal_def, ← schubertChartIdeal_def, ← oppSchubertChartIdeal_def]
      exact richardsonChartIdeal_eq_sup K I₀ v w)
    (fun I₀ ↦ by
      rw [← schubertChartIdeal_def]
      exact isUpperTriInvariant_schubertChartIdeal K I₀ w)
    (fun I₀ ↦ by
      rw [← oppSchubertChartIdeal_def]
      exact isLowerTriInvariant_oppSchubertChartIdeal K I₀ v)
    (schubertIdeal_def K w) (oppSchubertIdeal_def K v) (richardsonIdeal_def K v w)
    (isHomogeneous_schubertIdeal K w) (isHomogeneous_oppSchubertIdeal K v)
    (isHomogeneous_richardsonIdeal K v w)
    (schubertIdeal_le_richardsonIdeal K v w) (oppSchubertIdeal_le_richardsonIdeal K v w) x

/-- Singular-locus form of the global Billey–Coskun theorem: a point `x ∈ X_v^w` is singular in
`X_v^w` if and only if its image in `X(w)` is singular in `X(w)` or its image in `X^v` is singular
in `X^v`. -/
theorem not_mem_richardson_regularLocus_iff {K : Type u} [Field K] [PerfectField K]
    {k n : ℕ} (hk : 0 < k) (v w : Set.powersetCard (Fin n) k)
    (x : let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_richardsonIdeal K v w)
      Proj (pluckerTotalGrading K k n (richardsonIdeal K v w))) :
    let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_richardsonIdeal K v w)
    let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_schubertIdeal K w)
    let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_oppSchubertIdeal K v)
    x ∉ (Proj (pluckerTotalGrading K k n (richardsonIdeal K v w))).regularLocus ↔
      (richardsonToSchubert K hk v w) x ∉
        (Proj (pluckerTotalGrading K k n (schubertIdeal K w))).regularLocus ∨
      (richardsonToOppSchubert K hk v w) x ∉
        (Proj (pluckerTotalGrading K k n (oppSchubertIdeal K v))).regularLocus := by
  dsimp only
  let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_richardsonIdeal K v w)
  let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_schubertIdeal K w)
  let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_oppSchubertIdeal K v)
  have h := mem_richardson_regularLocus_iff hk v w x
  dsimp only at h
  rw [h, not_and_or]

end BilleyCoskunTheorem

end Papers.arxiv_2112_08036
