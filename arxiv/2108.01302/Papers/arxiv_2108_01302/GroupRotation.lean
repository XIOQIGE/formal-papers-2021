module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John T. Griesmer, "Bohr Neighborhoods in
   Generalized Difference Sets", arXiv:2108.01302, https://arxiv.org/abs/2108.01302, DOI:
   https://doi.org/10.37236/10622. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Papers.arxiv_2108_01302.BohrNeighborhood
public import Papers.arxiv_2108_01302.FolnerDensity

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.RepresentationTheory.Compact.PeterWeyl

/-!
# Compact Abelian Group Rotation Equidistribution

Formalization of compact abelian group harmonic analysis, Følner equidistribution for characters
and continuous functions along dense-image group homomorphisms, and bounded trigonometric
polynomial approximation for finite families of `L^∞` functions, supporting John T. Griesmer,
*Bohr neighborhoods in generalized difference sets*
(`BohrNhoodsGeneralDiffs.tex`, lines 463–470).

## Main declarations

* **Group rotation equidistribution**:
  `tendsto_folnerAverage_character_groupRotation`,
  `tendsto_uniform_folnerAverage_continuous_groupRotation`,
  `tendsto_folnerAverage_continuous_groupRotation`.
* **Trigonometric polynomial approximation helpers**:
  `norm_fin_prod_sub_prod_le`,
  `char_zpow_apply`,
  `coe_finset_prod_char`,
  `exists_trigPoly_approx_finFamily`.

## Source correspondence

In `BohrNhoodsGeneralDiffs.tex`:

* `\label{eqn:KroneckerBirkhoff}` (lines 465–470):
  `tendsto_folnerAverage_character_groupRotation`,
  `tendsto_uniform_folnerAverage_continuous_groupRotation`,
  `tendsto_folnerAverage_continuous_groupRotation`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set Topology
open scoped BigOperators ENNReal Pointwise symmDiff

namespace Papers.arxiv_2108_01302

/-! ### 1. Internal Haar Measure and Harmonic Analysis Bridges -/

section HarmonicHelpers

private def evalCharHom {H : Type*} [CommGroup H] [TopologicalSpace H] (x : H) :
    (H →ₜ* Circle) →* Circle where
  toFun χ := χ x
  map_one' := rfl
  map_mul' _ _ := rfl

variable {K : Type*} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
  [MeasurableSpace K] [BorelSpace K]

private lemma isRegular_of_isAddHaarMeasure [CompactSpace K] (m : Measure K) [m.IsAddHaarMeasure]
    [IsProbabilityMeasure m] : m.Regular := by
  let μ₀ : Measure K := ((Measure.addHaar : Measure K) Set.univ)⁻¹ • Measure.addHaar
  have hne0 : ((Measure.addHaar : Measure K) Set.univ)⁻¹ ≠ 0 :=
    ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)
  have hnetop : ((Measure.addHaar : Measure K) Set.univ)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (NeZero.ne _)
  have hhaar : μ₀.IsAddHaarMeasure :=
    Measure.IsAddHaarMeasure.smul Measure.addHaar hne0 hnetop
  have hprob : IsProbabilityMeasure μ₀ := by
    refine ⟨?_⟩
    simp only [μ₀, smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (NeZero.ne _) (measure_ne_top _ _)
  have hEq : m = μ₀ :=
    Measure.isAddLeftInvariant_eq_of_measure_univ_eq m μ₀ (by rw [measure_univ, measure_univ])
  rw [hEq]
  exact Measure.Regular.smul hnetop

private lemma isWeaklyRegular_of_isAddHaarMeasure [CompactSpace K] (m : Measure K)
    [m.IsAddHaarMeasure] [IsProbabilityMeasure m] : m.WeaklyRegular := by
  have _ : m.Regular := isRegular_of_isAddHaarMeasure m
  infer_instance

private lemma integral_character_add_eq_ite (m : Measure K) [m.IsAddHaarMeasure]
    [IsProbabilityMeasure m] (χ : Multiplicative K →ₜ* Circle) :
    ∫ s : K, (χ (Multiplicative.ofAdd s) : ℂ) ∂m =
      by classical exact if χ = 1 then 1 else 0 := by
  classical
  split_ifs with hχ
  · subst hχ
    simp
  · have hex : ∃ k₀ : K, (χ (Multiplicative.ofAdd k₀) : ℂ) ≠ 1 := by
      by_contra hall
      push Not at hall
      apply hχ
      ext x
      have hx := hall (Multiplicative.toAdd x)
      rw [ofAdd_toAdd] at hx
      exact hx
    rcases hex with ⟨k₀, hk₀⟩
    have hshift :
        ∫ s : K, (χ (Multiplicative.ofAdd s) : ℂ) ∂m =
          (χ (Multiplicative.ofAdd k₀) : ℂ) *
            ∫ s : K, (χ (Multiplicative.ofAdd s) : ℂ) ∂m := by
      rw [← integral_const_mul, ← integral_add_left_eq_self _ k₀]
      congr 1; ext s
      rw [ofAdd_add, map_mul, Circle.coe_mul]
    have hmul : ((χ (Multiplicative.ofAdd k₀) : ℂ) - 1) *
        ∫ s : K, (χ (Multiplicative.ofAdd s) : ℂ) ∂m = 0 := by
      linear_combination -hshift
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hk₀)

private def irrepModelOfChar {H : Type*} [CommGroup H] [TopologicalSpace H]
    (χ : H →ₜ* Circle) : TauCeti.IrrepModel ℂ H where
  dim := 1
  rep := .ofMonoidHom
    { toFun g := (χ g : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 1))
      map_one' := ContinuousLinearMap.ext fun v ↦ by simp [ContinuousLinearMap.one_def]
      map_mul' g h := ContinuousLinearMap.ext fun v ↦ by
        change ((χ (g * h) : Circle) : ℂ) • v = (χ g : ℂ) • ((χ h : ℂ) • v)
        rw [map_mul, Circle.coe_mul, mul_smul] }
  continuous_rep :=
    Continuous.smul (continuous_subtype_val.comp (map_continuous χ)) continuous_const
  isUnitary := (ContRepresentation.isUnitary_iff_norm_map _).mpr fun g v ↦ by
    change ‖(χ g : ℂ) • v‖ = ‖v‖; rw [norm_smul, Circle.norm_coe, one_mul]
  isIrreducible := Representation.isIrreducible_of_finrank_eq_one _ finrank_euclideanSpace_fin

private lemma isIrrepSkeleton_irrepModelOfChar {H : Type*} [CommGroup H] [TopologicalSpace H] :
    TauCeti.IsIrrepSkeleton (irrepModelOfChar (H := H)) where
  pairwise_isEmpty_equiv χ₁ χ₂ hne := ⟨fun φ ↦ hne <| by
    ext g
    let e₀ : EuclideanSpace ℂ (Fin 1) := EuclideanSpace.single 0 (1 : ℂ)
    have he₀ : e₀ ≠ 0 := by
      intro h0
      have h1 := congrFun (congrArg WithLp.ofLp h0) 0
      simp [e₀] at h1
    have hφe₀ : φ e₀ ≠ 0 :=
      (map_ne_zero_iff φ.toContinuousLinearEquiv φ.toContinuousLinearEquiv.injective).mpr he₀
    have hinter := DFunLike.congr_fun (φ.toContIntertwiningMap.isIntertwining' g) e₀
    change φ ((χ₁ g : ℂ) • e₀) = (χ₂ g : ℂ) • φ e₀ at hinter
    exact smul_left_injective ℂ hφe₀
      ((map_smul φ.toContinuousLinearMap (χ₁ g : ℂ) e₀).symm.trans hinter)⟩
  exists_congr_eq n π hπ hu hirr := by
    have hfin : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = 1 :=
      Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative (k := ℂ) π.toRepresentation
    have hn : n = 1 := by rwa [finrank_euclideanSpace_fin] at hfin
    subst hn
    let b := EuclideanSpace.basisFun (Fin 1) ℂ
    let u₀ : EuclideanSpace ℂ (Fin 1) := b 0
    have hu₀ : ‖u₀‖ = 1 := b.orthonormal.1 0
    have huu : inner ℂ u₀ u₀ = 1 := by
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hu₀]; norm_num
    have hspan : ∀ w : EuclideanSpace ℂ (Fin 1), w = inner ℂ u₀ w • u₀ := fun w ↦ by
      conv_lhs => rw [← b.sum_repr' w]
      rw [Fin.sum_univ_one]
    have hact : ∀ (g : H) (v : EuclideanSpace ℂ (Fin 1)),
        π g v = inner ℂ u₀ (π g u₀) • v := fun g v ↦ by
      have hv := hspan v
      have hu1 := hspan (π g u₀)
      calc π g v = π g (inner ℂ u₀ v • u₀) := congrArg (π g) hv
        _ = inner ℂ u₀ v • π g u₀ := map_smul _ _ _
        _ = inner ℂ u₀ v • (inner ℂ u₀ (π g u₀) • u₀) := congrArg (inner ℂ u₀ v • ·) hu1
        _ = inner ℂ u₀ (π g u₀) • (inner ℂ u₀ v • u₀) := smul_comm _ _ _
        _ = inner ℂ u₀ (π g u₀) • v := congrArg (inner ℂ u₀ (π g u₀) • ·) hv.symm
    have hmem : ∀ g : H, inner ℂ u₀ (π g u₀) ∈ Submonoid.unitSphere ℂ := fun g ↦ by
      change inner ℂ u₀ (π g u₀) ∈ Metric.sphere (0 : ℂ) 1
      rw [mem_sphere_zero_iff_norm]
      have hnorm : ‖π g u₀‖ = 1 := (hu.norm_map g u₀).trans hu₀
      rwa [hact g u₀, norm_smul, hu₀, mul_one] at hnorm
    let χ : H →ₜ* Circle :=
      { toFun g := ⟨inner ℂ u₀ (π g u₀), hmem g⟩
        map_one' := Circle.ext <| by change inner ℂ u₀ (π 1 u₀) = 1; rw [map_one]; exact huu
        map_mul' g h := Circle.ext <| by
          change inner ℂ u₀ (π (g * h) u₀) = inner ℂ u₀ (π g u₀) * inner ℂ u₀ (π h u₀)
          have h1 := hact h u₀
          have h2 := hact g u₀
          calc inner ℂ u₀ (π (g * h) u₀)
              = inner ℂ u₀ (π g (π h u₀)) := by
                  rw [map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
            _ = inner ℂ u₀ (inner ℂ u₀ (π h u₀) • π g u₀) := by rw [congrArg (π g) h1, map_smul]
            _ = inner ℂ u₀ ((inner ℂ u₀ (π h u₀) * inner ℂ u₀ (π g u₀)) • u₀) := by
                  rw [congrArg (inner ℂ u₀ (π h u₀) • ·) h2, smul_smul]
            _ = inner ℂ u₀ (π g u₀) * inner ℂ u₀ (π h u₀) := by
                  rw [inner_smul_right, huu, mul_one, mul_comm]
        continuous_toFun := Continuous.subtype_mk
          (continuous_const.inner (hπ.clm_apply continuous_const)) hmem }
    refine ⟨χ, LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ (Fin 1)),
      DFunLike.ext _ _ fun g ↦ ContinuousLinearMap.ext fun v ↦ ?_⟩
    rw [ContinuousLinearEquiv.congr_apply]
    exact hact g v

private def peterWeylCharIndexEquiv (H : Type*) [CommGroup H] [TopologicalSpace H] :
    (H →ₜ* Circle) ≃
      (Σ χ : H →ₜ* Circle,
        Fin (irrepModelOfChar χ).dim × Fin (irrepModelOfChar χ).dim) where
  toFun χ := ⟨χ, (⟨0, Nat.one_pos⟩, ⟨0, Nat.one_pos⟩)⟩
  invFun idx := idx.1
  left_inv _ := rfl
  right_inv := fun ⟨χ, a, b⟩ ↦ by
    have ha : a = ⟨0, Nat.one_pos⟩ := Fin.ext (Nat.lt_one_iff.mp a.isLt)
    have hb : b = ⟨0, Nat.one_pos⟩ := Fin.ext (Nat.lt_one_iff.mp b.isLt)
    subst ha; subst hb; rfl

private lemma peterWeylCoeff_irrepModelOfChar_continuous {H : Type*} [CommGroup H]
    [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [MeasurableSpace H]
    [BorelSpace H] (w : C(H, ℂ)) (χ : H →ₜ* Circle) :
    TauCeti.peterWeylCoeff (irrepModelOfChar (H := H))
        (ContinuousMap.toLp 2 (TauCeti.haarProb H) ℂ w)
        (peterWeylCharIndexEquiv H χ) =
      ∫ z : H, (χ z : ℂ) * w z ∂(TauCeti.haarProb H) := by
  rw [TauCeti.peterWeylCoeff_def]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (TauCeti.haarProb H) w] with z hz
  rw [hz]
  congr 1
  rw [ContRepresentation.matrixCoeff_apply]
  let e₀ : EuclideanSpace ℂ (Fin 1) := EuclideanSpace.basisFun (Fin 1) ℂ ⟨0, Nat.one_pos⟩
  have he₀ : ‖e₀‖ = 1 := (EuclideanSpace.basisFun (Fin 1) ℂ).orthonormal.1 ⟨0, Nat.one_pos⟩
  dsimp only [peterWeylCharIndexEquiv, irrepModelOfChar]
  rw [TauCeti.IrrepModel.basis_def]
  change (starRingEnd ℂ) (↑√(1 : ℕ) * inner ℂ ((χ z : ℂ) • e₀) e₀) = (χ z : ℂ)
  simp only [Nat.cast_one, Real.sqrt_one, Complex.ofReal_one, one_mul, inner_smul_left,
    inner_self_eq_norm_sq_to_K (𝕜 := ℂ), he₀]
  norm_num

omit [MeasurableSpace K] [BorelSpace K] in
private lemma exists_character_ne_of_ne [CompactSpace K] [T2Space K] {x y : K} (hxy : x ≠ y) :
    ∃ χ : Multiplicative K →ₜ* Circle,
      (χ (Multiplicative.ofAdd x) : ℂ) ≠ (χ (Multiplicative.ofAdd y) : ℂ) := by
  let _ : MeasurableSpace (Multiplicative K) := borel (Multiplicative K)
  have _ : BorelSpace (Multiplicative K) := ⟨rfl⟩
  obtain ⟨uR, huRx, huRy, -⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_singleton (x := x)) (isClosed_singleton (x := y))
    (Set.disjoint_singleton.mpr hxy)
  let u : C(Multiplicative K, ℂ) :=
    ⟨fun z ↦ (uR (Multiplicative.toAdd z) : ℂ),
      Complex.continuous_ofReal.comp (uR.continuous.comp continuous_toAdd)⟩
  let g₀ : Multiplicative K := Multiplicative.ofAdd (x - y)
  let w : C(Multiplicative K, ℂ) :=
    ⟨fun z ↦ u z - u (g₀ * z),
      u.continuous.sub (u.continuous.comp (continuous_const_mul g₀))⟩
  have hw_ne : w ≠ 0 := by
    intro hw0
    have hy := ContinuousMap.congr_fun hw0 (Multiplicative.ofAdd y)
    have hmul : g₀ * Multiplicative.ofAdd y = Multiplicative.ofAdd x := by
      change Multiplicative.ofAdd (x - y) * Multiplicative.ofAdd y = Multiplicative.ofAdd x
      rw [← ofAdd_add, sub_add_cancel]
    have h1 : w (Multiplicative.ofAdd y) = 1 := by
      change (uR (Multiplicative.toAdd (Multiplicative.ofAdd y)) : ℂ) -
        (uR (Multiplicative.toAdd (g₀ * Multiplicative.ofAdd y)) : ℂ) = 1
      rw [hmul, toAdd_ofAdd, toAdd_ofAdd, huRy rfl, huRx rfl]; norm_num
    rw [h1] at hy; exact one_ne_zero hy
  let wLp : Lp ℂ 2 (TauCeti.haarProb (Multiplicative K)) :=
    ContinuousMap.toLp 2 (TauCeti.haarProb (Multiplicative K)) ℂ w
  have hwLp_ne : wLp ≠ 0 := fun h0 ↦ hw_ne <|
    ContinuousMap.toLp_injective (E := ℂ) (𝕜 := ℂ) (p := 2)
      (TauCeti.haarProb (Multiplicative K)) (h0.trans (map_zero _).symm)
  have hsum := TauCeti.tsum_norm_sq_peterWeylCoeff
    (isIrrepSkeleton_irrepModelOfChar (H := Multiplicative K)) wLp
  have hpos : 0 < ‖wLp‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hwLp_ne)
  have hex : ∃ χ : Multiplicative K →ₜ* Circle,
      TauCeti.peterWeylCoeff (irrepModelOfChar (H := Multiplicative K)) wLp
        (peterWeylCharIndexEquiv (Multiplicative K) χ) ≠ 0 := by
    by_contra hall
    push Not at hall
    rw [← (peterWeylCharIndexEquiv (Multiplicative K)).tsum_eq] at hsum
    have hzero : (∑' χ, ‖TauCeti.peterWeylCoeff (irrepModelOfChar (H := Multiplicative K)) wLp
        (peterWeylCharIndexEquiv (Multiplicative K) χ)‖ ^ 2) = 0 := by simp [hall]
    linarith
  rcases hex with ⟨χ, hcoeff⟩
  rw [peterWeylCoeff_irrepModelOfChar_continuous w χ] at hcoeff
  refine ⟨χ, ?_⟩
  have hint_u : Integrable (fun z : Multiplicative K ↦ (χ z : ℂ) * u z)
      (TauCeti.haarProb (Multiplicative K)) :=
    ((continuous_subtype_val.comp (map_continuous χ)).mul
      u.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_shift : Integrable (fun z : Multiplicative K ↦ (χ z : ℂ) * u (g₀ * z))
      (TauCeti.haarProb (Multiplicative K)) :=
    ((continuous_subtype_val.comp (map_continuous χ)).mul
      (u.continuous.comp (continuous_const_mul g₀))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hshift_eq :
      ∫ z : Multiplicative K, (χ z : ℂ) * u (g₀ * z) ∂(TauCeti.haarProb (Multiplicative K)) =
        (χ g₀⁻¹ : ℂ) *
          ∫ z : Multiplicative K, (χ z : ℂ) * u z ∂(TauCeti.haarProb (Multiplicative K)) := by
    rw [← integral_const_mul, ← integral_mul_left_eq_self
      (fun z : Multiplicative K ↦ (χ z : ℂ) * u (g₀ * z)) g₀⁻¹]
    congr 1; ext z
    have hmul_cancel : g₀ * (g₀⁻¹ * z) = z := mul_inv_cancel_left g₀ z
    rw [hmul_cancel, map_mul, Circle.coe_mul, mul_assoc]
  have hdiff_eq :
      ∫ z : Multiplicative K, (χ z : ℂ) * w z ∂(TauCeti.haarProb (Multiplicative K)) =
        (1 - (χ g₀⁻¹ : ℂ)) *
          ∫ z : Multiplicative K, (χ z : ℂ) * u z ∂(TauCeti.haarProb (Multiplicative K)) := by
    have hfun : (fun z : Multiplicative K ↦ (χ z : ℂ) * w z) =
        (fun z ↦ (χ z : ℂ) * u z - (χ z : ℂ) * u (g₀ * z)) := by
      ext z; change (χ z : ℂ) * (u z - u (g₀ * z)) = _; ring
    rw [hfun, integral_sub hint_u hint_shift, hshift_eq]; ring
  rw [hdiff_eq] at hcoeff
  intro hxy_eq
  apply hcoeff
  have hinv : g₀⁻¹ = Multiplicative.ofAdd y * (Multiplicative.ofAdd x)⁻¹ := by
    change (Multiplicative.ofAdd (x - y))⁻¹ = Multiplicative.ofAdd y * (Multiplicative.ofAdd x)⁻¹
    rw [← ofAdd_neg, ← ofAdd_neg, ← ofAdd_add]; congr 1; abel
  have h1 : (χ g₀⁻¹ : ℂ) = 1 := by
    rw [hinv, map_mul, map_inv, Circle.coe_mul, Circle.coe_inv, hxy_eq,
      mul_inv_cancel₀ (Circle.coe_ne_zero _)]
  rw [h1, sub_self, zero_mul]

omit [MeasurableSpace K] [BorelSpace K] in
private lemma exists_trigPoly_dist_lt [CompactSpace K] [T2Space K] (φ : C(K, ℂ)) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (N : ℕ) (a : Fin N → ℂ) (χ : Fin N → (Multiplicative K →ₜ* Circle)),
      ∀ k : K, ‖φ k - ∑ j : Fin N, a j * (χ j (Multiplicative.ofAdd k) : ℂ)‖ < ε := by
  let gen : Set C(K, ℂ) :=
    {ψ : C(K, ℂ) | ∃ χ : Multiplicative K →ₜ* Circle,
      ψ = ⟨fun k ↦ (χ (Multiplicative.ofAdd k) : ℂ),
        continuous_subtype_val.comp ((map_continuous χ).comp continuous_ofAdd)⟩}
  let A : StarSubalgebra ℂ C(K, ℂ) := StarAlgebra.adjoin ℂ gen
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    obtain ⟨χ, hχ⟩ := exists_character_ne_of_ne hxy
    let ψ : C(K, ℂ) := ⟨fun k ↦ (χ (Multiplicative.ofAdd k) : ℂ),
      continuous_subtype_val.comp ((map_continuous χ).comp continuous_ofAdd)⟩
    exact ⟨ψ, ⟨ψ, StarAlgebra.subset_adjoin ℂ gen ⟨χ, rfl⟩, rfl⟩, hχ⟩
  have htop : A.topologicalClosure = ⊤ :=
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  have hmem : φ ∈ closure (A : Set C(K, ℂ)) := by
    change φ ∈ A.topologicalClosure
    rw [htop]
    trivial
  obtain ⟨p, hp, hdist⟩ := Metric.mem_closure_iff.mp hmem ε hε
  have htrig : ∀ q ∈ A,
      ∃ (N : ℕ) (a : Fin N → ℂ) (χ : Fin N → (Multiplicative K →ₜ* Circle)),
        ∀ k : K, q k = ∑ j : Fin N, a j * (χ j (Multiplicative.ofAdd k) : ℂ) := by
    intro q hq
    induction hq using StarAlgebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨χ, rfl⟩
      exact ⟨1, fun _ ↦ 1, fun _ ↦ χ, fun k ↦ by simp⟩
    | algebraMap c =>
      exact ⟨1, fun _ ↦ c, fun _ ↦ 1, fun k ↦ by simp⟩
    | add x y _ _ hx hy =>
      rcases hx with ⟨N₁, a₁, χ₁, h₁⟩
      rcases hy with ⟨N₂, a₂, χ₂, h₂⟩
      refine ⟨N₁ + N₂, Fin.addCases a₁ a₂, Fin.addCases χ₁ χ₂, fun k ↦ ?_⟩
      rw [ContinuousMap.add_apply, h₁ k, h₂ k, Fin.sum_univ_add]
      simp only [Fin.addCases_left, Fin.addCases_right]
    | mul x y _ _ hx hy =>
      rcases hx with ⟨N₁, a₁, χ₁, h₁⟩
      rcases hy with ⟨N₂, a₂, χ₂, h₂⟩
      let e : Fin N₁ × Fin N₂ ≃ Fin (N₁ * N₂) := finProdFinEquiv
      refine ⟨N₁ * N₂, fun idx ↦ a₁ (e.symm idx).1 * a₂ (e.symm idx).2,
        fun idx ↦ χ₁ (e.symm idx).1 * χ₂ (e.symm idx).2, fun k ↦ ?_⟩
      rw [ContinuousMap.mul_apply, h₁ k, h₂ k, ← e.sum_comp, Fintype.sum_prod_type,
        Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Equiv.symm_apply_apply]
      have hm : ((χ₁ i * χ₂ j) (Multiplicative.ofAdd k) : ℂ) =
          (χ₁ i (Multiplicative.ofAdd k) : ℂ) * (χ₂ j (Multiplicative.ofAdd k) : ℂ) :=
        (congrArg Subtype.val (map_mul (evalCharHom (Multiplicative.ofAdd k)) (χ₁ i) (χ₂ j))).trans
          (Circle.coe_mul _ _)
      rw [hm]; ring
    | star x _ hx =>
      rcases hx with ⟨N, a, χ, h⟩
      refine ⟨N, fun j ↦ (starRingEnd ℂ) (a j), fun j ↦ (χ j)⁻¹, fun k ↦ ?_⟩
      change (starRingEnd ℂ) (x k) = _
      rw [h k, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hi : (((χ j)⁻¹) (Multiplicative.ofAdd k) : ℂ) =
          (starRingEnd ℂ) (χ j (Multiplicative.ofAdd k) : ℂ) :=
        (congrArg Subtype.val (map_inv (evalCharHom (Multiplicative.ofAdd k)) (χ j))).trans
          (Circle.coe_inv_eq_conj _)
      rw [map_mul, hi]
  obtain ⟨N, a, χ, hp_eq⟩ := htrig p hp
  refine ⟨N, a, χ, fun k ↦ ?_⟩
  rw [← hp_eq k]
  exact (ContinuousMap.norm_coe_le_norm (φ - p) k).trans_lt ((dist_eq_norm φ p).symm ▸ hdist)

private lemma norm_sub_clamp_le {a b lo hi : ℝ} (hlo : lo ≤ a) (hhi : a ≤ hi) :
    |a - max lo (min hi b)| ≤ |a - b| := by
  rw [abs_le]
  rcases le_total b hi with hbh | hhb
  · rw [min_eq_right hbh]
    rcases le_total lo b with hlb | hbl
    · rw [max_eq_right hlb]; exact ⟨neg_abs_le _, le_abs_self _⟩
    · rw [max_eq_left hbl]
      constructor <;> linarith [le_abs_self (a - b), neg_abs_le (a - b)]
  · rw [min_eq_left hhb, max_eq_right (hlo.trans hhi)]
    constructor <;> linarith [le_abs_self (a - b), neg_abs_le (a - b)]

private lemma exists_continuous_norm_le_l2_lt [CompactSpace K] (m : Measure K) [m.IsAddHaarMeasure]
    [IsProbabilityMeasure m] {f : K → ℂ} (hf : MemLp f ⊤ m) {M : ℝ} (hM : 0 ≤ M)
    (hfM : ∀ᵐ k ∂m, ‖f k‖ ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : C(K, ℂ), (∀ k, ‖g k‖ ≤ 2 * M) ∧
      eLpNorm (fun k ↦ f k - g k) 2 m < ENNReal.ofReal ε := by
  have _ : m.WeaklyRegular := isWeaklyRegular_of_isAddHaarMeasure m
  have hf2 : MemLp f 2 m := hf.mono_exponent (by simp)
  have hdense : DenseRange (ContinuousMap.toLp (E := ℂ) 2 m ℂ) :=
    ContinuousMap.toLp_denseRange (E := ℂ) (p := 2) m ℂ (by simp)
  obtain ⟨_, ⟨h, rfl⟩, hh⟩ := Metric.mem_closure_iff.mp (hdense (hf2.toLp f)) ε hε
  let clampR : ℝ → ℝ := fun x ↦ max (-M) (min M x)
  have hclamp_cont : Continuous clampR :=
    continuous_const.max (continuous_const.min continuous_id)
  let g : C(K, ℂ) :=
    ⟨fun k ↦ (clampR (h k).re : ℂ) + Complex.I * (clampR (h k).im : ℂ),
      (Complex.continuous_ofReal.comp
        (hclamp_cont.comp (Complex.continuous_re.comp h.continuous))).add
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (hclamp_cont.comp (Complex.continuous_im.comp h.continuous))))⟩
  have hg_re : ∀ k, (g k).re = clampR (h k).re := fun k ↦ by simp [g]
  have hg_im : ∀ k, (g k).im = clampR (h k).im := fun k ↦ by simp [g]
  have hgM : ∀ k, ‖g k‖ ≤ 2 * M := fun k ↦ by
    have hre : |(g k).re| ≤ M := by
      rw [hg_re]; dsimp only [clampR]
      rw [abs_le]; exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    have him : |(g k).im| ≤ M := by
      rw [hg_im]; dsimp only [clampR]
      rw [abs_le]; exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    calc ‖g k‖ ≤ |(g k).re| + |(g k).im| := Complex.norm_le_abs_re_add_abs_im (g k)
      _ ≤ M + M := add_le_add hre him
      _ = 2 * M := by ring
  have hpt_ae : ∀ᵐ k ∂m, ‖f k - g k‖ ≤ ‖f k - h k‖ := by
    filter_upwards [hfM] with k hk
    have hre_bd : |(f k).re| ≤ M := (Complex.abs_re_le_norm (f k)).trans hk
    have him_bd : |(f k).im| ≤ M := (Complex.abs_im_le_norm (f k)).trans hk
    have hre_le : |(f k - g k).re| ≤ |(f k - h k).re| := by
      simpa only [Complex.sub_re, hg_re, clampR] using
        norm_sub_clamp_le (abs_le.mp hre_bd).1 (abs_le.mp hre_bd).2 (b := (h k).re)
    have him_le : |(f k - g k).im| ≤ |(f k - h k).im| := by
      simpa only [Complex.sub_im, hg_im, clampR] using
        norm_sub_clamp_le (abs_le.mp him_bd).1 (abs_le.mp him_bd).2 (b := (h k).im)
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply]
    nlinarith [sq_abs (f k - g k).re, sq_abs (f k - h k).re,
      sq_abs (f k - g k).im, sq_abs (f k - h k).im, abs_nonneg (f k - g k).re,
      abs_nonneg (f k - h k).re, abs_nonneg (f k - g k).im, abs_nonneg (f k - h k).im]
  have heLp_h : eLpNorm (fun k ↦ f k - h k) 2 m < ENNReal.ofReal ε := by
    have hdist : dist (hf2.toLp f) (ContinuousMap.toLp (E := ℂ) 2 m ℂ h) =
        (eLpNorm (fun k ↦ f k - h k) 2 m).toReal := by
      rw [dist_eq_norm, Lp.norm_def]
      congr 1
      refine eLpNorm_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (hf2.toLp f) (ContinuousMap.toLp (E := ℂ) 2 m ℂ h),
        hf2.coeFn_toLp, ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) m h]
        with k hk1 hk2 hk3
      rw [hk1, Pi.sub_apply, hk2, hk3]
    have hlt_toReal : (eLpNorm (fun k ↦ f k - h k) 2 m).toReal < ε := hdist ▸ hh
    have hne_top : eLpNorm (fun k ↦ f k - h k) 2 m ≠ ⊤ :=
      (hf2.sub (ContinuousMap.memLp (μ := m) ℂ h)).eLpNorm_ne_top
    rw [← ENNReal.ofReal_toReal hne_top]
    exact (ENNReal.ofReal_lt_ofReal_iff hε).mpr hlt_toReal
  exact ⟨g, hgM,
    (eLpNorm_mono_ae (hf.aestronglyMeasurable.sub g.continuous.aestronglyMeasurable)
      hpt_ae).trans_lt heLp_h⟩

private lemma tendsto_finsetSum_zero {ι : Type*} (s : Finset ι) {u : ι → ℕ → ℝ}
    (hu : ∀ i ∈ s, Tendsto (u i) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑ i ∈ s, u i n) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    simpa using (hu a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi))

end HarmonicHelpers

/-! ### 2. Compact Abelian Group Rotation Equidistribution -/

section GroupRotationEquidistribution

variable {G K : Type*} [AddCommGroup G] [AddCommGroup K] [TopologicalSpace K]
  [IsTopologicalAddGroup K] [MeasurableSpace K] [BorelSpace K]

private lemma norm_folnerAverage_sub_shift_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F : Finset G) (g₀ : G) (u : G → E) {C : ℝ} (hu : ∀ g, ‖u g‖ ≤ C) :
    ‖(((F.card : ℂ)⁻¹) • ∑ g ∈ F, u (g₀ + g)) - (((F.card : ℂ)⁻¹) • ∑ g ∈ F, u g)‖ ≤
      C * ((((F : Set G) ∆ (g₀ +ᵥ (F : Set G))).ncard : ℝ) / (F.card : ℝ)) := by
  classical
  by_cases hF : F.card = 0
  · simp [hF]
  have hcard_pos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hF)
  have hshift : ∑ g ∈ F, u (g₀ + g) = ∑ x ∈ g₀ +ᵥ F, u x := by
    have hvadd : g₀ +ᵥ F = F.image (g₀ + ·) := by
      ext x
      simp only [Finset.mem_vadd_finset, Finset.mem_image, vadd_eq_add]
    rw [hvadd, Finset.sum_image (fun a _ b _ h ↦ add_left_cancel h)]
  rw [← smul_sub, hshift, norm_smul, norm_inv, Complex.norm_natCast]
  have hsub_sum :
      (∑ x ∈ g₀ +ᵥ F, u x) - (∑ x ∈ F, u x) =
        (∑ x ∈ (g₀ +ᵥ F) \ F, u x) - (∑ x ∈ F \ (g₀ +ᵥ F), u x) := by
    have h1 := Finset.sum_sdiff (s₁ := (g₀ +ᵥ F) ∩ F) (s₂ := g₀ +ᵥ F) Finset.inter_subset_left
      (f := u)
    have h2 := Finset.sum_sdiff (s₁ := (g₀ +ᵥ F) ∩ F) (s₂ := F) Finset.inter_subset_right
      (f := u)
    rw [Finset.sdiff_inter_self_left] at h1
    rw [Finset.sdiff_inter_self_right] at h2
    calc (∑ x ∈ g₀ +ᵥ F, u x) - (∑ x ∈ F, u x)
        = ((∑ x ∈ (g₀ +ᵥ F) \ F, u x) + ∑ x ∈ (g₀ +ᵥ F) ∩ F, u x) -
          ((∑ x ∈ F \ (g₀ +ᵥ F), u x) + ∑ x ∈ (g₀ +ᵥ F) ∩ F, u x) := by rw [h1, h2]
      _ = (∑ x ∈ (g₀ +ᵥ F) \ F, u x) - (∑ x ∈ F \ (g₀ +ᵥ F), u x) := add_sub_add_right_eq_sub _ _ _
  rw [hsub_sum]
  have hnorm_le :
      ‖(∑ x ∈ (g₀ +ᵥ F) \ F, u x) - (∑ x ∈ F \ (g₀ +ᵥ F), u x)‖ ≤
        C * ((F ∆ (g₀ +ᵥ F)).card : ℝ) := by
    calc ‖(∑ x ∈ (g₀ +ᵥ F) \ F, u x) - (∑ x ∈ F \ (g₀ +ᵥ F), u x)‖
        ≤ ‖∑ x ∈ (g₀ +ᵥ F) \ F, u x‖ + ‖∑ x ∈ F \ (g₀ +ᵥ F), u x‖ := norm_sub_le _ _
      _ ≤ (∑ x ∈ (g₀ +ᵥ F) \ F, ‖u x‖) + (∑ x ∈ F \ (g₀ +ᵥ F), ‖u x‖) :=
          add_le_add (norm_sum_le _ _) (norm_sum_le _ _)
      _ ≤ (∑ _x ∈ (g₀ +ᵥ F) \ F, C) + (∑ _x ∈ F \ (g₀ +ᵥ F), C) :=
          add_le_add (Finset.sum_le_sum fun g _ ↦ hu g) (Finset.sum_le_sum fun g _ ↦ hu g)
      _ = C * ((((g₀ +ᵥ F) \ F).card : ℝ) + ((F \ (g₀ +ᵥ F)).card : ℝ)) := by
          simp only [Finset.sum_const, nsmul_eq_mul]; ring
      _ = C * ((F ∆ (g₀ +ᵥ F)).card : ℝ) := by
          congr 1
          rw [symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff,
            Nat.cast_add, add_comm]
  have hcoe : ((F ∆ (g₀ +ᵥ F)).card : ℝ) = (((F : Set G) ∆ (g₀ +ᵥ (F : Set G))).ncard : ℝ) := by
    rw [← Finset.coe_vadd_finset, ← Finset.coe_symmDiff, Set.ncard_coe_finset]
  rw [hcoe] at hnorm_le
  calc ((F.card : ℝ)⁻¹) * ‖(∑ x ∈ (g₀ +ᵥ F) \ F, u x) - (∑ x ∈ F \ (g₀ +ᵥ F), u x)‖
      ≤ ((F.card : ℝ)⁻¹) * (C * (((F : Set G) ∆ (g₀ +ᵥ (F : Set G))).ncard : ℝ)) :=
        mul_le_mul_of_nonneg_left hnorm_le (inv_nonneg.mpr hcard_pos.le)
    _ = C * ((((F : Set G) ∆ (g₀ +ᵥ (F : Set G))).ncard : ℝ) / (F.card : ℝ)) := by ring

/-- **Character equidistribution along Følner sequences**: for a dense-image homomorphism
`ρ : G →+ K` into a topological abelian group `K` with Haar probability measure `m`, the Følner
averages of every continuous character `χ` along `ρ` converge to its Haar integral. -/
theorem tendsto_folnerAverage_character_groupRotation
    (m : Measure K) [m.IsAddHaarMeasure] [IsProbabilityMeasure m]
    {ρ : G →+ K} (hρ : DenseRange ρ) {F : ℕ → Finset G} (hF : IsFolnerSeq F)
    (χ : Multiplicative K →ₜ* Circle) :
    Tendsto (fun n ↦ (((F n).card : ℂ)⁻¹) * ∑ g ∈ F n, (χ (Multiplicative.ofAdd (ρ g)) : ℂ))
      atTop (𝓝 (∫ s : K, (χ (Multiplicative.ofAdd s) : ℂ) ∂m)) := by
  classical
  rw [integral_character_add_eq_ite m χ]
  split_ifs with hχ
  · subst hχ
    refine tendsto_const_nhds.congr fun n ↦ ?_
    have hpos : ((F n).card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hF.card_pos n).ne'
    simp [inv_mul_cancel₀ hpos]
  · have hex : ∃ g₀ : G, (χ (Multiplicative.ofAdd (ρ g₀)) : ℂ) ≠ 1 := by
      by_contra hall
      push Not at hall
      apply hχ
      ext x
      have hcont : Continuous (fun k : K ↦ (χ (Multiplicative.ofAdd k) : ℂ)) :=
        continuous_subtype_val.comp ((map_continuous χ).comp continuous_ofAdd)
      have hEq := hρ.equalizer hcont continuous_const (funext hall)
      have hx := congrFun hEq (Multiplicative.toAdd x)
      rw [ofAdd_toAdd] at hx
      exact hx
    rcases hex with ⟨g₀, hg₀⟩
    have hsub_ne : (χ (Multiplicative.ofAdd (ρ g₀)) : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr hg₀
    have hnorm_pos : 0 < ‖(χ (Multiplicative.ofAdd (ρ g₀)) : ℂ) - 1‖ := norm_pos_iff.mpr hsub_ne
    have hbound : ∀ n,
        ‖(((F n).card : ℂ)⁻¹) * ∑ g ∈ F n, (χ (Multiplicative.ofAdd (ρ g)) : ℂ)‖ ≤
          ‖(χ (Multiplicative.ofAdd (ρ g₀)) : ℂ) - 1‖⁻¹ *
            ((((F n : Set G) ∆ (g₀ +ᵥ (F n : Set G))).ncard : ℝ) / ((F n).card : ℝ)) := by
      intro n
      let avg : ℂ := (((F n).card : ℂ)⁻¹) * ∑ g ∈ F n, (χ (Multiplicative.ofAdd (ρ g)) : ℂ)
      have hshift_eq :
          (((F n).card : ℂ)⁻¹) • (∑ g ∈ F n, (χ (Multiplicative.ofAdd (ρ (g₀ + g))) : ℂ)) -
            (((F n).card : ℂ)⁻¹) • (∑ g ∈ F n, (χ (Multiplicative.ofAdd (ρ g)) : ℂ)) =
          ((χ (Multiplicative.ofAdd (ρ g₀)) : ℂ) - 1) * avg := by
        have hsum_mul :
            ∑ g ∈ F n, (χ (Multiplicative.ofAdd (ρ (g₀ + g))) : ℂ) =
              (χ (Multiplicative.ofAdd (ρ g₀)) : ℂ) *
                ∑ g ∈ F n, (χ (Multiplicative.ofAdd (ρ g)) : ℂ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun g _ ↦ ?_
          rw [map_add, ofAdd_add, map_mul, Circle.coe_mul]
        dsimp only [avg]
        rw [smul_eq_mul, smul_eq_mul, hsum_mul]
        ring
      have hstep := norm_folnerAverage_sub_shift_le (F n) g₀
        (fun g ↦ (χ (Multiplicative.ofAdd (ρ g)) : ℂ))
        (fun g ↦ by rw [Circle.norm_coe])
      rw [hshift_eq, norm_mul, one_mul] at hstep
      have hdiv := (le_div_iff₀' hnorm_pos).mpr hstep
      rwa [div_eq_inv_mul] at hdiv
    refine squeeze_zero_norm hbound ?_
    simpa using ((isFolnerSeq_iff.mp hF).2 g₀).const_mul
      ‖(χ (Multiplicative.ofAdd (ρ g₀)) : ℂ) - 1‖⁻¹

/-- **Uniform Følner equidistribution for `C(K, ℂ)`**: for a dense-image homomorphism `ρ : G →+ K`
into a compact Hausdorff abelian group `K` with Haar probability measure `m`, the supremum over
`k : K` of the shifted Følner average discrepancy of any `φ : C(K, ℂ)` converges to `0`. -/
theorem tendsto_uniform_folnerAverage_continuous_groupRotation [CompactSpace K] [T2Space K]
    (m : Measure K) [m.IsAddHaarMeasure] [IsProbabilityMeasure m]
    {ρ : G →+ K} (hρ : DenseRange ρ) {F : ℕ → Finset G} (hF : IsFolnerSeq F)
    (φ : C(K, ℂ)) :
    Tendsto
      (fun n ↦ ⨆ k : K,
        ‖(((F n).card : ℂ)⁻¹) * ∑ g ∈ F n, φ (k + ρ g) - ∫ s : K, φ s ∂m‖)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, a, χ, happrox⟩ := exists_trigPoly_dist_lt φ (by positivity : 0 < ε / 4)
  let p : K → ℂ := fun k ↦ ∑ j : Fin N, a j * (χ j (Multiplicative.ofAdd k) : ℂ)
  have hp_int : ∫ s : K, p s ∂m =
      ∑ j : Fin N, a j * ∫ s : K, (χ j (Multiplicative.ofAdd s) : ℂ) ∂m := by
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
    · intro j _
      exact (continuous_const.mul (continuous_subtype_val.comp
        ((map_continuous (χ j)).comp continuous_ofAdd))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hint_diff : ‖∫ s : K, φ s ∂m - ∫ s : K, p s ∂m‖ ≤ ε / 4 := by
    have hφ_int : Integrable φ m :=
      φ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hp_int' : Integrable p m :=
      (continuous_finsetSum Finset.univ fun j _ ↦ continuous_const.mul
        (continuous_subtype_val.comp
          ((map_continuous (χ j)).comp continuous_ofAdd))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [← integral_sub hφ_int hp_int']
    calc ‖∫ s : K, (φ s - p s) ∂m‖
        ≤ ∫ s : K, ‖φ s - p s‖ ∂m := norm_integral_le_integral_norm _
      _ ≤ ∫ _s : K, (ε / 4) ∂m :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (integrable_const _) (Eventually.of_forall fun s ↦ (happrox s).le)
      _ = ε / 4 := by simp
  have hchar_lim :
      Tendsto (fun n ↦ ∑ j : Fin N, ‖a j‖ *
        ‖(((F n).card : ℂ)⁻¹) * ∑ g ∈ F n, (χ j (Multiplicative.ofAdd (ρ g)) : ℂ) -
          ∫ s : K, (χ j (Multiplicative.ofAdd s) : ℂ) ∂m‖) atTop (𝓝 0) := by
    refine tendsto_finsetSum_zero Finset.univ fun j _ ↦ ?_
    have h1 := tendsto_iff_norm_sub_tendsto_zero.mp
      (tendsto_folnerAverage_character_groupRotation m hρ hF (χ j))
    simpa only [mul_zero] using h1.const_mul ‖a j‖
  obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.mp hchar_lim) (ε / 4) (by positivity)
  refine ⟨M₀, fun n hn ↦ ?_⟩
  have hsum_lt : ∑ j : Fin N, ‖a j‖ *
      ‖(((F n).card : ℂ)⁻¹) * ∑ g ∈ F n, (χ j (Multiplicative.ofAdd (ρ g)) : ℂ) -
        ∫ s : K, (χ j (Multiplicative.ofAdd s) : ℂ) ∂m‖ < ε / 4 := by
    have hbd := hM₀ n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))] at hbd
    exact hbd
  have hpt : ∀ k : K,
      ‖(((F n).card : ℂ)⁻¹) * ∑ g ∈ F n, φ (k + ρ g) - ∫ s : K, φ s ∂m‖ ≤ 3 * ε / 4 := by
    intro k
    have hcard_pos : (0 : ℝ) < ((F n).card : ℝ) := Nat.cast_pos.mpr (hF.card_pos n)
    have h1 :
        ‖(((F n).card : ℂ)⁻¹) * ∑ g ∈ F n, φ (k + ρ g) -
          (((F n).card : ℂ)⁻¹) * ∑ g ∈ F n, p (k + ρ g)‖ ≤ ε / 4 := by
      rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
      calc (((F n).card : ℝ)⁻¹) * ‖∑ g ∈ F n, (φ (k + ρ g) - p (k + ρ g))‖
          ≤ (((F n).card : ℝ)⁻¹) * ∑ g ∈ F n, ‖φ (k + ρ g) - p (k + ρ g)‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hcard_pos.le)
        _ ≤ (((F n).card : ℝ)⁻¹) * ∑ _g ∈ F n, (ε / 4) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun g _ ↦ (happrox (k + ρ g)).le) (inv_nonneg.mpr hcard_pos.le)
        _ = ε / 4 := by
            rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hcard_pos.ne', one_mul]
    have h2 :
        ‖(((F n).card : ℂ)⁻¹) * ∑ g ∈ F n, p (k + ρ g) - ∫ s : K, p s ∂m‖ ≤ ε / 4 := by
      have hp_eq :
          (((F n).card : ℂ)⁻¹) * ∑ g ∈ F n, p (k + ρ g) - ∫ s : K, p s ∂m =
            ∑ j : Fin N, a j * (χ j (Multiplicative.ofAdd k) : ℂ) *
              ((((F n).card : ℂ)⁻¹) * ∑ g ∈ F n, (χ j (Multiplicative.ofAdd (ρ g)) : ℂ) -
                ∫ s : K, (χ j (Multiplicative.ofAdd s) : ℂ) ∂m) := by
        rw [hp_int]
        have hswap :
            ∑ g ∈ F n, p (k + ρ g) =
              ∑ j : Fin N, a j * (χ j (Multiplicative.ofAdd k) : ℂ) *
                ∑ g ∈ F n, (χ j (Multiplicative.ofAdd (ρ g)) : ℂ) := by
          simp only [p]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun g _ ↦ ?_
          rw [ofAdd_add, map_mul, Circle.coe_mul]; ring
        rw [hswap, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hshift_int :
            (χ j (Multiplicative.ofAdd k) : ℂ) *
              ∫ s : K, (χ j (Multiplicative.ofAdd s) : ℂ) ∂m =
            ∫ s : K, (χ j (Multiplicative.ofAdd s) : ℂ) ∂m := by
          rw [← integral_const_mul, ← integral_add_left_eq_self
            (fun s : K ↦ (χ j (Multiplicative.ofAdd s) : ℂ)) k]
          congr 1; ext s; rw [ofAdd_add, map_mul, Circle.coe_mul]
        calc (((F n).card : ℂ)⁻¹) *
              (a j * (χ j (Multiplicative.ofAdd k) : ℂ) *
                ∑ g ∈ F n, (χ j (Multiplicative.ofAdd (ρ g)) : ℂ)) -
              a j * ∫ s : K, (χ j (Multiplicative.ofAdd s) : ℂ) ∂m
            = a j * (χ j (Multiplicative.ofAdd k) : ℂ) *
                ((((F n).card : ℂ)⁻¹) * ∑ g ∈ F n, (χ j (Multiplicative.ofAdd (ρ g)) : ℂ)) -
              a j * ((χ j (Multiplicative.ofAdd k) : ℂ) *
                ∫ s : K, (χ j (Multiplicative.ofAdd s) : ℂ) ∂m) := by rw [hshift_int]; ring
          _ = a j * (χ j (Multiplicative.ofAdd k) : ℂ) *
                ((((F n).card : ℂ)⁻¹) * ∑ g ∈ F n, (χ j (Multiplicative.ofAdd (ρ g)) : ℂ) -
                  ∫ s : K, (χ j (Multiplicative.ofAdd s) : ℂ) ∂m) := by ring
      rw [hp_eq]
      calc ‖∑ j : Fin N, a j * (χ j (Multiplicative.ofAdd k) : ℂ) *
              ((((F n).card : ℂ)⁻¹) * ∑ g ∈ F n, (χ j (Multiplicative.ofAdd (ρ g)) : ℂ) -
                ∫ s : K, (χ j (Multiplicative.ofAdd s) : ℂ) ∂m)‖
          ≤ ∑ j : Fin N, ‖a j * (χ j (Multiplicative.ofAdd k) : ℂ) *
              ((((F n).card : ℂ)⁻¹) * ∑ g ∈ F n, (χ j (Multiplicative.ofAdd (ρ g)) : ℂ) -
                ∫ s : K, (χ j (Multiplicative.ofAdd s) : ℂ) ∂m)‖ := norm_sum_le _ _
        _ = ∑ j : Fin N, ‖a j‖ *
              ‖(((F n).card : ℂ)⁻¹) * ∑ g ∈ F n, (χ j (Multiplicative.ofAdd (ρ g)) : ℂ) -
                ∫ s : K, (χ j (Multiplicative.ofAdd s) : ℂ) ∂m‖ := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [norm_mul, norm_mul, Circle.norm_coe, mul_one]
        _ ≤ ε / 4 := hsum_lt.le
    let t1 : ℂ := (((F n).card : ℂ)⁻¹) * ∑ g ∈ F n, φ (k + ρ g) -
      (((F n).card : ℂ)⁻¹) * ∑ g ∈ F n, p (k + ρ g)
    let t2 : ℂ := (((F n).card : ℂ)⁻¹) * ∑ g ∈ F n, p (k + ρ g) - ∫ s : K, p s ∂m
    let t3 : ℂ := ∫ s : K, φ s ∂m - ∫ s : K, p s ∂m
    have hsplit : (((F n).card : ℂ)⁻¹) * ∑ g ∈ F n, φ (k + ρ g) - ∫ s : K, φ s ∂m =
        (t1 + t2) - t3 := by dsimp only [t1, t2, t3]; ring
    rw [hsplit]
    calc ‖(t1 + t2) - t3‖ ≤ ‖t1 + t2‖ + ‖t3‖ := norm_sub_le _ _
      _ ≤ ‖t1‖ + ‖t2‖ + ‖t3‖ := by linarith [norm_add_le t1 t2]
      _ ≤ ε / 4 + ε / 4 + ε / 4 := by linarith
      _ = 3 * ε / 4 := by ring
  have hsup_nonneg : 0 ≤ ⨆ k : K,
      ‖(((F n).card : ℂ)⁻¹) * ∑ g ∈ F n, φ (k + ρ g) - ∫ s : K, φ s ∂m‖ := by
    refine le_ciSup_of_le ⟨3 * ε / 4, ?_⟩ (0 : K) (norm_nonneg _)
    rintro _ ⟨k, rfl⟩; exact hpt k
  have hsup_le : (⨆ k : K,
      ‖(((F n).card : ℂ)⁻¹) * ∑ g ∈ F n, φ (k + ρ g) - ∫ s : K, φ s ∂m‖) ≤ 3 * ε / 4 :=
    ciSup_le hpt
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hsup_nonneg]
  linarith

/-- **Følner equidistribution for `C(K, ℂ)`**: for a dense-image homomorphism `ρ : G →+ K` into a
compact Hausdorff abelian group `K` with Haar probability measure `m`, the Følner averages of any
continuous function `φ : C(K, ℂ)` along `ρ` converge to its Haar integral `∫ s, φ s ∂m`. -/
theorem tendsto_folnerAverage_continuous_groupRotation [CompactSpace K] [T2Space K]
    (m : Measure K) [m.IsAddHaarMeasure] [IsProbabilityMeasure m]
    {ρ : G →+ K} (hρ : DenseRange ρ) {F : ℕ → Finset G} (hF : IsFolnerSeq F)
    (φ : C(K, ℂ)) :
    Tendsto (fun n ↦ (((F n).card : ℂ)⁻¹) * ∑ g ∈ F n, φ (ρ g))
      atTop (𝓝 (∫ s : K, φ s ∂m)) := by
  have hunif := tendsto_uniform_folnerAverage_continuous_groupRotation m hρ hF φ
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hunif
  have hbdd : BddAbove (Set.range fun k : K ↦
      ‖(((F n).card : ℂ)⁻¹) * ∑ g ∈ F n, φ (k + ρ g) - ∫ s : K, φ s ∂m‖) := by
    have hcont : Continuous (fun k : K ↦
        ‖(((F n).card : ℂ)⁻¹) * ∑ g ∈ F n, φ (k + ρ g) - ∫ s : K, φ s ∂m‖) :=
      ((continuous_const.mul (continuous_finsetSum (F n) fun g _ ↦
        φ.continuous.comp (continuous_id.add continuous_const))).sub continuous_const).norm
    exact (isCompact_range hcont).bddAbove
  simpa only [zero_add] using le_ciSup hbdd (0 : K)

end GroupRotationEquidistribution

/-! ### 3. Trigonometric Polynomial Approximation Helpers -/

section TrigPolyApproximation

variable {K : Type*} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
  [MeasurableSpace K] [BorelSpace K]

/-- Telescoping norm bound for the difference of two `d`-fold complex products whose factors are
uniformly bounded by `M`. -/
theorem norm_fin_prod_sub_prod_le {d : ℕ} {α β : Fin d → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hα : ∀ i, ‖α i‖ ≤ M) (hβ : ∀ i, ‖β i‖ ≤ M) :
    ‖(∏ i : Fin d, α i) - (∏ i : Fin d, β i)‖ ≤
      M ^ (d - 1) * ∑ i : Fin d, ‖α i - β i‖ := by
  induction d with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
    have hsplit :
        (∏ i : Fin n, α i.castSucc) * α (Fin.last n) -
          (∏ i : Fin n, β i.castSucc) * β (Fin.last n) =
        ((∏ i : Fin n, α i.castSucc) - (∏ i : Fin n, β i.castSucc)) * α (Fin.last n) +
          (∏ i : Fin n, β i.castSucc) * (α (Fin.last n) - β (Fin.last n)) := by ring
    rw [hsplit]
    have hih := ih (fun i ↦ hα i.castSucc) (fun i ↦ hβ i.castSucc)
    have hprodβ : ‖∏ i : Fin n, β i.castSucc‖ ≤ M ^ n := by
      rw [norm_prod]
      calc ∏ i : Fin n, ‖β i.castSucc‖ ≤ ∏ _i : Fin n, M := by
            gcongr with i
            exact hβ i.castSucc
        _ = M ^ n := by simp
    have h1 : ‖((∏ i : Fin n, α i.castSucc) - (∏ i : Fin n, β i.castSucc)) * α (Fin.last n)‖ ≤
        M ^ n * ∑ i : Fin n, ‖α i.castSucc - β i.castSucc‖ := by
      rw [norm_mul]
      cases n with
      | zero => simp
      | succ k =>
        calc ‖(∏ i : Fin (k + 1), α i.castSucc) - (∏ i : Fin (k + 1), β i.castSucc)‖ *
              ‖α (Fin.last (k + 1))‖
            ≤ (M ^ k * ∑ i : Fin (k + 1), ‖α i.castSucc - β i.castSucc‖) * M :=
              mul_le_mul hih (hα _) (norm_nonneg _)
                (mul_nonneg (pow_nonneg hM _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
          _ = M ^ (k + 1) * ∑ i : Fin (k + 1), ‖α i.castSucc - β i.castSucc‖ := by
              rw [pow_succ]; ring
    have h2 : ‖(∏ i : Fin n, β i.castSucc) * (α (Fin.last n) - β (Fin.last n))‖ ≤
        M ^ n * ‖α (Fin.last n) - β (Fin.last n)‖ := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right hprodβ (norm_nonneg _)
    calc ‖((∏ i : Fin n, α i.castSucc) - (∏ i : Fin n, β i.castSucc)) * α (Fin.last n) +
            (∏ i : Fin n, β i.castSucc) * (α (Fin.last n) - β (Fin.last n))‖
        ≤ ‖((∏ i : Fin n, α i.castSucc) - (∏ i : Fin n, β i.castSucc)) * α (Fin.last n)‖ +
          ‖(∏ i : Fin n, β i.castSucc) * (α (Fin.last n) - β (Fin.last n))‖ := norm_add_le _ _
      _ ≤ M ^ n * ∑ i : Fin n, ‖α i.castSucc - β i.castSucc‖ +
            M ^ n * ‖α (Fin.last n) - β (Fin.last n)‖ := add_le_add h1 h2
      _ = M ^ n * ((∑ i : Fin n, ‖α i.castSucc - β i.castSucc‖) +
            ‖α (Fin.last n) - β (Fin.last n)‖) := by ring

/-- Pointwise evaluation of an integer power of a continuous circle-valued character. -/
theorem char_zpow_apply {H : Type*} [CommGroup H] [TopologicalSpace H]
    (χ : H →ₜ* Circle) (c : ℤ) (x : H) :
    (χ ^ c) x = (χ x) ^ c :=
  map_zpow (evalCharHom x) χ c

/-- Pointwise evaluation in `ℂ` of a finite product of continuous circle-valued characters. -/
theorem coe_finset_prod_char {H : Type*} [CommGroup H] [TopologicalSpace H]
    {ι : Type*} (s : Finset ι) (χ : ι → (H →ₜ* Circle)) (x : H) :
    (((∏ i ∈ s, χ i) x : Circle) : ℂ) = ∏ i ∈ s, (χ i x : ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ContinuousMonoidHom.mul_apply, Circle.coe_mul,
      ih]

/-- Simultaneous bounded trigonometric polynomial approximation in `L²(m)` and `L¹(m)` for a finite
family of `L^∞` functions on a compact Hausdorff abelian group `K`. -/
theorem exists_trigPoly_approx_finFamily [CompactSpace K] [T2Space K]
    (m : Measure K) [m.IsAddHaarMeasure] [IsProbabilityMeasure m]
    {d : ℕ} {f : Fin d → K → ℂ} (hf : ∀ i, MemLp (f i) ⊤ m)
    {M₀ : ℝ} (hM₀ : 0 < M₀) (hfM₀ : ∀ i : Fin d, ∀ᵐ k ∂m, ‖f i k‖ ≤ M₀)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (N : Fin d → ℕ) (a : ∀ i, Fin (N i) → ℂ)
      (χ : ∀ i, Fin (N i) → (Multiplicative K →ₜ* Circle)),
      let p : Fin d → K → ℂ := fun i k ↦
        ∑ j : Fin (N i), a i j * (χ i j (Multiplicative.ofAdd k) : ℂ)
      (∀ i, Continuous (p i)) ∧
      (∀ i k, ‖p i k‖ ≤ 2 * M₀ + 1) ∧
      (∀ i, MemLp (p i) ⊤ m) ∧
      (∀ i, eLpNorm (fun k ↦ f i k - p i k) 2 m < ENNReal.ofReal (2 * δ)) ∧
      (∀ i, ∫ k : K, ‖f i k - p i k‖ ∂m ≤ 2 * δ) := by
  have hcont : ∀ i : Fin d, ∃ g : C(K, ℂ), (∀ k, ‖g k‖ ≤ 2 * M₀) ∧
      eLpNorm (fun k ↦ f i k - g k) 2 m < ENNReal.ofReal δ := fun i ↦
    exists_continuous_norm_le_l2_lt m (hf i) hM₀.le (hfM₀ i) hδ
  choose g hgM hgL2 using hcont
  have htrig : ∀ i : Fin d,
      ∃ (N : ℕ) (a : Fin N → ℂ) (χ : Fin N → (Multiplicative K →ₜ* Circle)),
        ∀ k : K, ‖g i k - ∑ j : Fin N, a j * (χ j (Multiplicative.ofAdd k) : ℂ)‖ <
          min 1 δ := fun i ↦
    exists_trigPoly_dist_lt (g i) (lt_min zero_lt_one hδ)
  choose N a χ hp_dist using htrig
  let p : Fin d → K → ℂ := fun i k ↦ ∑ j : Fin (N i), a i j * (χ i j (Multiplicative.ofAdd k) : ℂ)
  have hp_cont : ∀ i : Fin d, Continuous (p i) := fun i ↦
    continuous_finsetSum Finset.univ fun j _ ↦
      continuous_const.mul (continuous_subtype_val.comp
        ((map_continuous (χ i j)).comp continuous_ofAdd))
  have hpM : ∀ i k, ‖p i k‖ ≤ 2 * M₀ + 1 := fun i k ↦ by
    have h1 := (hp_dist i k).le.trans (min_le_left 1 δ)
    have h2 : ‖p i k‖ ≤ ‖g i k‖ + ‖g i k - p i k‖ := by
      have := norm_sub_le (g i k) (g i k - p i k); simpa using this
    linarith [hgM i k]
  have hp_memLp : ∀ i : Fin d, MemLp (p i) ⊤ m := fun i ↦
    memLp_top_of_bound (hp_cont i).aestronglyMeasurable (2 * M₀ + 1) (Eventually.of_forall (hpM i))
  have hf_sub_p : ∀ i : Fin d, eLpNorm (fun k ↦ f i k - p i k) 2 m < ENNReal.ofReal (2 * δ) := by
    intro i
    have hgp : eLpNorm (fun k ↦ g i k - p i k) 2 m ≤ ENNReal.ofReal δ := by
      have hle : ∀ k : K, ‖g i k - p i k‖ ≤ δ := fun k ↦ (hp_dist i k).le.trans (min_le_right 1 δ)
      calc eLpNorm (fun k ↦ g i k - p i k) 2 m
          ≤ eLpNorm (fun _ : K ↦ δ) 2 m :=
            eLpNorm_mono_real ((g i).continuous.sub (hp_cont i)).aestronglyMeasurable hle
        _ = ENNReal.ofReal δ := by
            rw [eLpNorm_const' δ (by norm_num) (by simp), measure_univ, ENNReal.one_rpow, mul_one]
            exact Real.eNorm_eq_ofReal hδ.le
    have hfun : (fun k : K ↦ f i k - p i k) =
        (fun k ↦ f i k - g i k) + (fun k ↦ g i k - p i k) := by ext k; simp
    rw [hfun]
    calc eLpNorm ((fun k ↦ f i k - g i k) + (fun k ↦ g i k - p i k)) 2 m
        ≤ eLpNorm (fun k ↦ f i k - g i k) 2 m + eLpNorm (fun k ↦ g i k - p i k) 2 m :=
          eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      _ < ENNReal.ofReal δ + ENNReal.ofReal δ :=
          ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hgp)
            (hgL2 i) hgp
      _ = ENNReal.ofReal (2 * δ) := by rw [← ENNReal.ofReal_add hδ.le hδ.le, two_mul]
  have hL1_le : ∀ i : Fin d, ∫ k : K, ‖f i k - p i k‖ ∂m ≤ 2 * δ := fun i ↦ by
    have h1 : eLpNorm (fun k ↦ f i k - p i k) 1 m ≤ eLpNorm (fun k ↦ f i k - p i k) 2 m :=
      eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have hint1 : Integrable (fun k ↦ ‖f i k - p i k‖) m := by
      have hmeas := ((hf i).aestronglyMeasurable.sub (hp_cont i).aestronglyMeasurable).norm
      refine Integrable.of_bound hmeas (M₀ + (2 * M₀ + 1)) ?_
      filter_upwards [hfM₀ i] with k hk
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      exact (norm_sub_le _ _).trans (add_le_add hk (hpM i k))
    have hofReal : ENNReal.ofReal (∫ k : K, ‖f i k - p i k‖ ∂m) =
        eLpNorm (fun k ↦ f i k - p i k) 1 m := by
      change _ = eLpNorm (f i - p i) 1 m
      rw [eLpNorm_one_eq_lintegral_eNorm
          ((hf i).aestronglyMeasurable.sub (hp_cont i).aestronglyMeasurable),
        ofReal_integral_eq_lintegral_ofReal hint1 (Eventually.of_forall fun _ ↦ norm_nonneg _)]
      refine lintegral_congr fun k ↦ ?_
      exact ofReal_norm (f i k - p i k)
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
      ((hofReal.trans_le h1).trans (hf_sub_p i).le)
  exact ⟨N, a, χ, hp_cont, hpM, hp_memLp, hf_sub_p, hL1_le⟩

end TrigPolyApproximation

end Papers.arxiv_2108_01302

end
