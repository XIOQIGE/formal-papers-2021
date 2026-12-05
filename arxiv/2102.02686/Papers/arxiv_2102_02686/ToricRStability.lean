module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chi-yu Cheng, "Variation of Stratifications
   From Toric GIT", arXiv:2102.02686, https://arxiv.org/abs/2102.02686. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_02686.AmplyEquivalentCones
public import Papers.arxiv_2102_02686.PrimitiveRelations
public import Papers.arxiv_2102_02686.StratumStructure
public import Papers.arxiv_2102_02686.ToricBadLocus

import TauCeti.Topology.Algebra.Module.ModuleTopology

/-!
# Theorem B and Extensions of Stability and Hesselink Stratifications to the Ample Cone

This module formalizes under standard Lean axioms Theorem B (`\label{thmB}`) and Section 5.2
(`Extensions to the ample cone`, Proposition 5.2 through Corollary 5.7) of Chi-yu Cheng,
*Variation of Stratifications From Toric GIT* (`arXiv:2102.02686v1`).

## Main declarations

- **Theorem B (`\label{thmB}`)**: `neg_oneParamToRayDivisor_primDestabCochar`,
  `oneParamToRayRat_neg_primDestabCochar`, `theorem_B`.
- **$\mathbb{R}$-ample stability and constant bad locus (§5.2, Prop. 5.2)**:
  `pointCone_coxRayWeight_eq_toricStateCone`, `toricPointCandidateFinset_eq_coneMinCandidates`,
  `IsRampleSemistable`, `rAmpleSemistableLocus`, `rAmpleUnstableLocus`,
  `unstable_locus_ample_cone_extension`, `rAmpleSemistableLocus_eq_compl_coxIrrelevantLocus`,
  `rAmpleUnstableLocus_eq_coxIrrelevantLocus`.
- **$\mathbb{R}$-ample Kempf uniqueness & finiteness (§5.2, Def. 5.3 & Thm. 5.4)**:
  `rAmpleSlope`, `rAmpleMinSlope`, `IsRampleAdapted`, `IsRampleAdaptedSet`, `rAmpleWorstCochar`,
  `rAmpleStateWorstCochar`, `rAmpleWorstCochar_eq_rAmpleStateWorstCochar`,
  `kempf_ext_to_R_ample`.
- **$\mathbb{R}$-ample Hesselink stratification & SIT equivalence (§5.2, Def. 5.5)**:
  `rAmpleFinset`, `rAmpleStratum`, `rAmpleStratum_eq_realFunctionalStratum`,
  `hesselink_r_ample`, `rAmpleStrataLt`, `rAmpleHesselinkStratification`,
  `rAmpleHesselinkStratification_equivalent_diag`, `AreRampleSITEquivalent`.
- **Continuity in the ample cone (§5.2, Prop. 5.6 & Cor. 5.7)**:
  `rAmpleWorstCocharMap`, `rAmpleStateWorstCocharMap`, `decision_making`,
  `decision_making_state`, `order_is_continuous`.

## Source correspondence

Source: `main.tex` (`arXiv:2102.02686v1`).
- Section 1.1: Theorem B (`\label{thmB}`, lines 162–164).
- Section 5.2 (`\label{Extensions_to_the_ample_cone}`, lines 950–1017):
  Proposition 5.2 (`\label{Unstable_locus_ample_cone_extension}`),
  Definition 5.3 (`\label{one_PS_adapted_to_extended}`),
  Theorem 5.4 (`\label{Kempf_ext_to_R_ample}`),
  Definition 5.5 (`\label{R_ample_SIT_equivalence}`),
  Proposition 5.6 (`\label{decision_making}`),
  Corollary 5.7 (`\label{order_is_continuous}`).

## Formalization notes

None.
-/

public section

open AlgebraicGeometry Set Topology TauCeti TauCeti.Toric
open scoped Pointwise RealInnerProductSpace TensorProduct

namespace Papers.arxiv_2102_02686

/-! ### 1. Theorem B: Destabilizing Cocharacters and Primitive Relations -/

section TheoremB

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

private theorem sum_toricRay_eq_sum_ray_local (Φ : Fan i) {σ : Φ.cones}
    [Fintype (ToricRay σ.1)] {M : Type*} [AddCommMonoid M] (f : Φ.Ray → M)
    (hf : ∀ ρ : Φ.Ray, ¬ ρ.toCone ≤ σ → f ρ = 0) :
    ∑ r : ToricRay σ.1, f (Fan.Ray.ofToricRay Φ σ r) = ∑ ρ : Φ.Ray, f ρ := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun ρ : Φ.Ray ↦ ρ.toCone ≤ σ)]
  have h2 : (∑ ρ ∈ Finset.univ.filter (fun ρ : Φ.Ray ↦ ¬ ρ.toCone ≤ σ), f ρ) = 0 :=
    Finset.sum_eq_zero fun ρ hρ ↦ hf ρ (Finset.mem_filter.mp hρ).2
  rw [h2, add_zero, Finset.sum_subtype (Finset.univ.filter (fun ρ : Φ.Ray ↦ ρ.toCone ≤ σ))
    (p := fun ρ : Φ.Ray ↦ ρ.toCone ≤ σ) (fun ρ ↦ by simp)]
  refine Fintype.sum_equiv (Φ.rayEquiv σ).symm _ _ fun r ↦ ?_
  simp [Φ.rayEquiv_symm_apply]

/-- For a complete simplicial fan `Φ` and primitive collection `C`, the negative of the
canonical destabilizing one-parameter subgroup `primDestabCochar Φ hΦ C hC` equals
`primDestabScale Φ hΦ C hC * primitiveRelation Φ hΦ hsim C` in ray coordinates (`\label{thmB}`).
-/
theorem neg_oneParamToRayDivisor_primDestabCochar {Φ : Fan i} (hΦ : Φ.IsComplete)
    (hsim : Φ.IsSimplicial) {C : Finset Φ.Ray} (hC : Φ.IsPrimitiveCollection C) (ρ : Φ.Ray) :
    -(oneParamToRayDivisor Φ (primDestabCochar Φ hΦ C hC) ρ : ℚ) =
      (primDestabScale Φ hΦ C hC : ℚ) * primitiveRelation Φ hΦ hsim C ρ := by
  classical
  let K : ℕ := primDestabScale Φ hΦ C hC
  have hK_pos : 0 < K := primDestabScale_pos Φ hΦ C hC
  have hK_ne : (K : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hK_pos.ne'
  let c : Φ.Ray → ℤ := primDestabRayCoeff Φ hΦ C hC
  let σ₀ : Φ.cones := ⟨primDestabCone Φ hΦ C hC, primDestabCone_mem Φ hΦ C hC⟩
  let u : N := sumRayGenerators Φ C
  let b' : Φ.Ray → ℚ := fun ν ↦ (if ν ∈ C then (1 : ℚ) else 0) + (c ν : ℚ) / (K : ℚ)
  let b : Φ.Ray → ℚ := simplicialConeRatCoeff Φ hΦ hsim u
  have hb'_supp : ∀ ν : Φ.Ray, ¬ ν.toCone ≤ σ₀ → b' ν = 0 := fun ν hν ↦ by
    have hν' : ¬ ν.toCone.1 ≤ primDestabCone Φ hΦ C hC := fun hle ↦ hν hle
    dsimp only [b']
    by_cases hνC : ν ∈ C
    · have hc_eq : c ν = -(K : ℤ) :=
        primDestabRayCoeff_eq_neg_scale_of_mem_not_le Φ hΦ C hC hνC hν'
      simp [hνC, hc_eq, neg_div, div_self hK_ne]
    · have hc_eq : c ν = 0 := primDestabRayCoeff_eq_zero_of_notMem_not_le Φ hΦ C hC hνC hν'
      simp [hνC, hc_eq]
  have hleast_le : leastConeOfPoint Φ hΦ (i u) ≤ σ₀ :=
    (leastConeOfPoint_le_iff Φ hΦ (i u) σ₀).mpr (by
      simpa [u, sumRayGenerators_def, σ₀] using sum_rayGenerator_mem_primDestabCone Φ hΦ C hC)
  have hb_supp : ∀ ν : Φ.Ray, ¬ ν.toCone ≤ σ₀ → b ν = 0 := fun ν hν ↦
    simplicialConeRatCoeff_eq_zero_of_not_le Φ hΦ hsim u fun hle ↦ hν (hle.trans hleast_le)
  have hc_sum_tmul :
      ∑ ν : Φ.Ray, (c ν : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] Φ.rayGenerator ν) = 0 := by
    have hrel := rayRelationMap_primDestabRayCoeff Φ hΦ C hC
    rw [rayRelationMap_apply_fintype] at hrel
    have hsumZ : (∑ ν : Φ.Ray, c ν • Φ.rayGenerator ν) = 0 := by
      simpa [c] using hrel
    have htmul := congrArg (fun n : N ↦ (1 : ℚ) ⊗ₜ[ℤ] n) hsumZ
    rw [TensorProduct.tmul_zero, TensorProduct.tmul_sum] at htmul
    refine (Finset.sum_congr rfl fun ν _ ↦ ?_).trans htmul
    rw [TensorProduct.tmul_smul, ← Int.cast_smul_eq_zsmul ℚ]
  have hb'_sum_tmul :
      (1 : ℚ) ⊗ₜ[ℤ] u = ∑ ν : Φ.Ray, b' ν • ((1 : ℚ) ⊗ₜ[ℤ] Φ.rayGenerator ν) := by
    have h1 : (∑ ν : Φ.Ray,
        (if ν ∈ C then (1 : ℚ) else 0) • ((1 : ℚ) ⊗ₜ[ℤ] Φ.rayGenerator ν)) =
        (1 : ℚ) ⊗ₜ[ℤ] u := by
      rw [show u = ∑ ν ∈ C, Φ.rayGenerator ν from sumRayGenerators_def Φ C,
        TensorProduct.tmul_sum]
      have hite (ν : Φ.Ray) :
          (if ν ∈ C then (1 : ℚ) else 0) • ((1 : ℚ) ⊗ₜ[ℤ] Φ.rayGenerator ν) =
            if ν ∈ C then (1 : ℚ) ⊗ₜ[ℤ] Φ.rayGenerator ν else 0 := by
        split_ifs <;> simp
      simp_rw [hite, ← Finset.sum_filter]
      rw [show Finset.univ.filter (fun ν : Φ.Ray ↦ ν ∈ C) = C by ext ν; simp]
    have h2 : (∑ ν : Φ.Ray,
        ((c ν : ℚ) / (K : ℚ)) • ((1 : ℚ) ⊗ₜ[ℤ] Φ.rayGenerator ν)) = 0 := by
      have hdiv : ∀ ν : Φ.Ray,
          ((c ν : ℚ) / (K : ℚ)) • ((1 : ℚ) ⊗ₜ[ℤ] Φ.rayGenerator ν) =
            (K : ℚ)⁻¹ • ((c ν : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] Φ.rayGenerator ν)) := fun ν ↦ by
        rw [smul_smul, div_eq_inv_mul]
      simp_rw [hdiv, ← Finset.smul_sum, hc_sum_tmul, smul_zero]
    have hsplit : (∑ ν : Φ.Ray, b' ν • ((1 : ℚ) ⊗ₜ[ℤ] Φ.rayGenerator ν)) =
        (∑ ν : Φ.Ray, (if ν ∈ C then (1 : ℚ) else 0) • ((1 : ℚ) ⊗ₜ[ℤ] Φ.rayGenerator ν)) +
          ∑ ν : Φ.Ray, ((c ν : ℚ) / (K : ℚ)) • ((1 : ℚ) ⊗ₜ[ℤ] Φ.rayGenerator ν) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun ν _ ↦ add_smul _ _ _
    rw [hsplit, h1, h2, add_zero]
  let hσ₀ : IsSimplicialCone i σ₀.1 := Fan.isSimplicial_iff.mp hsim σ₀.1 σ₀.2
  have _ : Finite (ToricRay σ₀.1) := ToricRay.finite_of_fg hσ₀.toIsToricCone.fg
  let _ : Fintype (ToricRay σ₀.1) := Fintype.ofFinite _
  let evalV : (ℚ ⊗[ℤ] N) →ₗ[ℤ] V :=
    TensorProduct.lift (LinearMap.mk₂ ℤ (fun (q : ℚ) (n : N) ↦ (q : ℝ) • i n)
      (fun _ _ _ ↦ by simp [add_smul])
      (fun _ _ _ ↦ by
        simp only [zsmul_eq_mul, Rat.cast_mul, Rat.cast_intCast, mul_smul, Int.cast_smul_eq_zsmul])
      (fun _ _ _ ↦ by rw [map_add, smul_add]) (fun _ _ _ ↦ by rw [map_zsmul, smul_comm]))
  have heval (q : ℚ) (n : N) : evalV (q ⊗ₜ[ℤ] n) = (q : ℝ) • i n := TensorProduct.lift.tmul q n
  have hb'_sum_V : i u = ∑ ν : Φ.Ray, (b' ν : ℝ) • i (Φ.rayGenerator ν) := by
    have h := congrArg evalV hb'_sum_tmul
    rw [map_sum, heval, Rat.cast_one, one_smul] at h
    exact h.trans (Finset.sum_congr rfl fun ν _ ↦ by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, heval])
  have hcol (f : Φ.Ray → ℚ) (hf : ∀ ν : Φ.Ray, ¬ ν.toCone ≤ σ₀ → f ν = 0) :
      ∑ r : ToricRay σ₀.1, (f (Fan.Ray.ofToricRay Φ σ₀ r) : ℝ) •
        i (primitiveGenerator Φ.lattice hσ₀.toIsToricCone r) =
      ∑ ν : Φ.Ray, (f ν : ℝ) • i (Φ.rayGenerator ν) := by
    rw [← sum_toricRay_eq_sum_ray_local Φ (σ := σ₀)
      (fun ν ↦ (f ν : ℝ) • i (Φ.rayGenerator ν)) fun ν hν ↦ by rw [hf ν hν]; simp]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [Φ.rayGenerator_ofToricRay σ₀ r]
  have hdiff : ∑ r : ToricRay σ₀.1,
      ((b' (Fan.Ray.ofToricRay Φ σ₀ r) : ℝ) -
        (b (Fan.Ray.ofToricRay Φ σ₀ r) : ℝ)) •
        i (primitiveGenerator Φ.lattice hσ₀.toIsToricCone r) = 0 := by
    simp_rw [sub_smul, Finset.sum_sub_distrib, hcol b' hb'_supp, hcol b hb_supp, ← hb'_sum_V]
    dsimp only [b]
    rw [← simplicialConeRatCoeff_sum_real Φ hΦ hsim u, sub_self]
  have hb'_eq_b : b' ρ = b ρ := by
    by_cases hρ : ρ.toCone ≤ σ₀
    · let r₀ := Φ.rayEquiv σ₀ ⟨ρ, hρ⟩
      have hr₀ : Fan.Ray.ofToricRay Φ σ₀ r₀ = ρ := by
        have h := congrArg Subtype.val ((Φ.rayEquiv σ₀).symm_apply_apply ⟨ρ, hρ⟩)
        rwa [Φ.rayEquiv_symm_apply] at h
      have h0 := Fintype.linearIndependent_iff.mp
        (hσ₀.linearIndependent_primitiveGenerator Φ.lattice) _ hdiff r₀
      rw [hr₀, sub_eq_zero] at h0
      exact Rat.cast_injective h0
    · rw [hb'_supp ρ hρ, hb_supp ρ hρ]
  have hb'_apply : (if ρ ∈ C then (1 : ℚ) else 0) + (c ρ : ℚ) / (K : ℚ) = b ρ := hb'_eq_b
  rw [oneParamToRayDivisor_primDestabCochar]
  change -(c ρ : ℚ) = (K : ℚ) * primitiveRelation Φ hΦ hsim C ρ
  rw [primitiveRelation_eq_indicator_sub]
  have hdiv_eq : (c ρ : ℚ) / (K : ℚ) =
      -(if ρ ∈ C then (1 : ℚ) else 0) + b ρ := by linarith
  have hmul := congrArg ((K : ℚ) * ·) hdiv_eq
  rw [mul_div_cancel₀ _ hK_ne] at hmul
  linarith

/-- Rational ray-coordinate form of `neg_oneParamToRayDivisor_primDestabCochar`: under
`oneParamToRayRat`, `-primDestabCochar Φ hΦ C hC` equals `K * primitiveRelation Φ hΦ hsim C`. -/
theorem oneParamToRayRat_neg_primDestabCochar {Φ : Fan i} (hΦ : Φ.IsComplete)
    (hsim : Φ.IsSimplicial) {C : Finset Φ.Ray} (hC : Φ.IsPrimitiveCollection C) (ρ : Φ.Ray) :
    oneParamToRayRat Φ ((1 : ℚ) ⊗ₜ[ℤ] (-primDestabCochar Φ hΦ C hC)) ρ =
      (primDestabScale Φ hΦ C hC : ℚ) * primitiveRelation Φ hΦ hsim C ρ := by
  rw [oneParamToRayRat_tmul_apply, one_mul, map_neg, Finsupp.neg_apply, Int.cast_neg]
  exact neg_oneParamToRayDivisor_primDestabCochar hΦ hsim hC ρ

/-- **Theorem B (`\label{thmB}`)**: Let `Φ` be a projective toric fan and `C` a primitive
collection of `Φ`. Then `lam := primDestabCochar Φ hproj.isComplete C hC` depends only on `C`,
is nonzero, fails the Hilbert–Mumford criterion for every point `x ∈ primitiveCollectionLocus Φ C`
and every ample Picard class `p` (as well as every `ℝ`-ample class `D ∈ ampleCone Φ`), and when
`Φ` is simplicial `-lam` is a positive integral multiple (`primDestabScale Φ hproj.isComplete C hC
> 0`) of `primitiveRelation` of `C`. -/
theorem theorem_B {Φ : Fan i} (hproj : IsProjectiveToricFan Φ)
    {C : Finset Φ.Ray} (hC : Φ.IsPrimitiveCollection C) :
    ∃ (lam : OneParamSubgroup Φ),
      lam = primDestabCochar Φ hproj.isComplete C hC ∧
      lam ≠ 0 ∧
      (∀ x ∈ primitiveCollectionLocus Φ C, lam ∈ limitCocharSet Φ.coxRayWeight x) ∧
      (∀ p : Φ.ToricPicardGroup, IsAmplePicardClass Φ p →
        coxPairing Φ (Φ.picardToClassGroupHom p) lam < 0) ∧
      (∀ D ∈ ampleCone Φ,
        picardRealFunctional Φ D (oneParamToEuclidean Φ lam) < 0) ∧
      (∀ (hsim : Φ.IsSimplicial), ∃ K : ℕ, 0 < K ∧
        ∀ ρ : Φ.Ray,
          -(oneParamToRayDivisor Φ lam ρ : ℚ) =
            (K : ℚ) * primitiveRelation Φ hproj.isComplete hsim C ρ) :=
  ⟨primDestabCochar Φ hproj.isComplete C hC, rfl,
    primDestabCochar_ne_zero Φ hproj.isComplete C hC,
    fun _ hx ↦ primDestabCochar_mem_limitCocharSet hproj.isComplete hC hx,
    fun _ hp ↦ coxPairing_primDestabCochar_neg hproj.isComplete hC hp,
    fun _ hD ↦ picardRealFunctional_primDestabCochar_neg hproj hC hD,
    fun hsim ↦ ⟨primDestabScale Φ hproj.isComplete C hC,
      primDestabScale_pos Φ hproj.isComplete C hC,
      neg_oneParamToRayDivisor_primDestabCochar hproj.isComplete hsim hC⟩⟩

end TheoremB

/-! ### 2. Extensions to the Ample Cone: Stability and Bad Locus (Prop. 5.2) -/

section RAmpleStability

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- The point cone `pointCone (isIntegralLattice_oneParamToEuclidean Φ) Φ.coxRayWeight x` agrees
definitionally with `toricStateCone Φ (pointState x)`. -/
@[simp]
theorem pointCone_coxRayWeight_eq_toricStateCone (Φ : Fan i) (x : Φ.Ray → ℂ) :
    pointCone (isIntegralLattice_oneParamToEuclidean Φ) Φ.coxRayWeight x =
      toricStateCone Φ (pointState x) := by
  ext v
  simp only [mem_pointCone_iff, mem_toricStateCone_iff, realCharacter_coxRayWeight_apply,
    mem_pointState_iff]

/-- The point candidate finset `toricPointCandidateFinset Φ D x` coincides with
`coneMinCandidates (picardRealFunctional Φ D) (toricStateCone Φ (pointState x))`. -/
theorem toricPointCandidateFinset_eq_coneMinCandidates (Φ : Fan i) (D : PicardReal Φ)
    (x : Φ.Ray → ℂ) :
    toricPointCandidateFinset Φ D x =
      coneMinCandidates (picardRealFunctional Φ D) (toricStateCone Φ (pointState x))
        (fg_toricStateCone Φ (pointState x)) := by
  rw [toricPointCandidateFinset_def]
  exact toricCandidateFinset_eq_coneMinCandidates Φ D (pointState x)

/-- The state indicator `stateIndicator S` belongs to `coxIrrelevantLocus Φ` if and only if
`S ∈ unstableStateFinset Φ`. -/
@[simp, grind =]
theorem stateIndicator_mem_coxIrrelevantLocus_iff {Φ : Fan i} {S : Finset Φ.Ray} :
    stateIndicator S ∈ coxIrrelevantLocus Φ ↔ S ∈ unstableStateFinset Φ := by
  rw [coxIrrelevantLocus_eq_iUnion_primitiveCollection]
  simp only [Set.mem_iUnion, mem_primitiveCollectionLocus_iff, exists_prop]
  rw [← pointState_stateIndicator S, pointState_mem_unstableStateFinset_iff]
  simp [pointState_stateIndicator]

/-- A point `x : Φ.Ray → ℂ` lies in `coxIrrelevantLocus Φ` if and only if its coordinate state
`pointState x` lies in `unstableStateFinset Φ`. -/
theorem mem_coxIrrelevantLocus_iff_pointState_mem {Φ : Fan i} {x : Φ.Ray → ℂ} :
    x ∈ coxIrrelevantLocus Φ ↔ pointState x ∈ unstableStateFinset Φ := by
  rw [coxIrrelevantLocus_eq_iUnion_primitiveCollection, pointState_mem_unstableStateFinset_iff]
  simp [mem_primitiveCollectionLocus_iff]

/-- The Cox irrelevant locus `coxIrrelevantLocus Φ` is invariant under `diagSmul Φ.coxRayWeight`. -/
theorem diagSmul_mem_coxIrrelevantLocus_iff (Φ : Fan i) (g : DiagGroupPoints Φ.ToricClassGroup)
    {x : Φ.Ray → ℂ} :
    diagSmul Φ.coxRayWeight g x ∈ coxIrrelevantLocus Φ ↔ x ∈ coxIrrelevantLocus Φ := by
  rw [mem_coxIrrelevantLocus_iff_pointState_mem, mem_coxIrrelevantLocus_iff_pointState_mem,
    pointState_diagSmul]

/-- `coxIrrelevantLocus Φ` is Zariski closed in `Φ.Ray → ℂ`. -/
theorem isClosed_affineZariski_coxIrrelevantLocus (Φ : Fan i) :
    @IsClosed (Φ.Ray → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ Φ.Ray)
      (coxIrrelevantLocus Φ) := by
  rw [coxIrrelevantLocus_def]
  exact AlgebraicGeometry.isClosed_affineZariski_zeroLocus _

/-- `(coxIrrelevantLocus Φ)ᶜ` is Zariski open in `Φ.Ray → ℂ`. -/
theorem isOpen_affineZariski_compl_coxIrrelevantLocus (Φ : Fan i) :
    @IsOpen (Φ.Ray → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ Φ.Ray)
      ((coxIrrelevantLocus Φ)ᶜ) :=
  @IsClosed.isOpen_compl _ (AlgebraicGeometry.affineZariskiTopology ℂ Φ.Ray) _
    (isClosed_affineZariski_coxIrrelevantLocus Φ)

/-- A point `x : Φ.Ray → ℂ` is `χ_D`-semistable with respect to `D : PicardReal Φ` when
`picardRealFunctional Φ D v ≥ 0` for all `v ∈ toricStateCone Φ (pointState x)`. -/
def IsRampleSemistable (Φ : Fan i) (D : PicardReal Φ) (x : Φ.Ray → ℂ) : Prop :=
  ∀ v ∈ toricStateCone Φ (pointState x), 0 ≤ picardRealFunctional Φ D v

theorem isRampleSemistable_def (Φ : Fan i) (D : PicardReal Φ) (x : Φ.Ray → ℂ) :
    IsRampleSemistable Φ D x =
      (∀ v ∈ toricStateCone Φ (pointState x), 0 ≤ picardRealFunctional Φ D v) := by
  delta IsRampleSemistable; rfl

@[simp, grind =]
theorem isRampleSemistable_iff {Φ : Fan i} {D : PicardReal Φ} {x : Φ.Ray → ℂ} :
    IsRampleSemistable Φ D x ↔
      ∀ v ∈ toricStateCone Φ (pointState x), 0 ≤ picardRealFunctional Φ D v := by
  delta IsRampleSemistable; rfl

theorem isRampleSemistable_congr_pointState {Φ : Fan i} {D : PicardReal Φ} {x y : Φ.Ray → ℂ}
    (hxy : pointState x = pointState y) :
    IsRampleSemistable Φ D x ↔ IsRampleSemistable Φ D y := by
  simp only [isRampleSemistable_iff, hxy]

theorem isRampleSemistable_diagSmul (Φ : Fan i) (D : PicardReal Φ)
    (g : DiagGroupPoints Φ.ToricClassGroup) (x : Φ.Ray → ℂ) :
    IsRampleSemistable Φ D (diagSmul Φ.coxRayWeight g x) ↔ IsRampleSemistable Φ D x :=
  isRampleSemistable_congr_pointState (pointState_diagSmul Φ.coxRayWeight g x)

/-- The `χ_D`-semistable locus `(ℂ^{Φ(1)})^{ss}(χ_D)` for `D : PicardReal Φ`. -/
def rAmpleSemistableLocus (Φ : Fan i) (D : PicardReal Φ) : Set (Φ.Ray → ℂ) :=
  {x : Φ.Ray → ℂ | IsRampleSemistable Φ D x}

theorem rAmpleSemistableLocus_def (Φ : Fan i) (D : PicardReal Φ) :
    rAmpleSemistableLocus Φ D = {x : Φ.Ray → ℂ | IsRampleSemistable Φ D x} := by
  delta rAmpleSemistableLocus; rfl

@[simp, grind =]
theorem mem_rAmpleSemistableLocus_iff {Φ : Fan i} {D : PicardReal Φ} {x : Φ.Ray → ℂ} :
    x ∈ rAmpleSemistableLocus Φ D ↔ IsRampleSemistable Φ D x := by
  delta rAmpleSemistableLocus; rfl

theorem rAmpleSemistableLocus_smul_invariant (Φ : Fan i) (D : PicardReal Φ)
    (g : DiagGroupPoints Φ.ToricClassGroup) {x : Φ.Ray → ℂ} :
    diagSmul Φ.coxRayWeight g x ∈ rAmpleSemistableLocus Φ D ↔
      x ∈ rAmpleSemistableLocus Φ D :=
  isRampleSemistable_diagSmul Φ D g x

/-- The `χ_D`-unstable locus `(ℂ^{Φ(1)})^{us}(χ_D) = (rAmpleSemistableLocus Φ D)ᶜ`. -/
def rAmpleUnstableLocus (Φ : Fan i) (D : PicardReal Φ) : Set (Φ.Ray → ℂ) :=
  (rAmpleSemistableLocus Φ D)ᶜ

theorem rAmpleUnstableLocus_def (Φ : Fan i) (D : PicardReal Φ) :
    rAmpleUnstableLocus Φ D = (rAmpleSemistableLocus Φ D)ᶜ := by
  delta rAmpleUnstableLocus; rfl

@[simp, grind =]
theorem mem_rAmpleUnstableLocus_iff {Φ : Fan i} {D : PicardReal Φ} {x : Φ.Ray → ℂ} :
    x ∈ rAmpleUnstableLocus Φ D ↔
      ∃ v ∈ toricStateCone Φ (pointState x), picardRealFunctional Φ D v < 0 := by
  rw [rAmpleUnstableLocus_def, Set.mem_compl_iff, mem_rAmpleSemistableLocus_iff,
    isRampleSemistable_iff]
  push Not
  rfl

theorem rAmpleUnstableLocus_smul_invariant (Φ : Fan i) (D : PicardReal Φ)
    (g : DiagGroupPoints Φ.ToricClassGroup) {x : Φ.Ray → ℂ} :
    diagSmul Φ.coxRayWeight g x ∈ rAmpleUnstableLocus Φ D ↔
      x ∈ rAmpleUnstableLocus Φ D := by
  simp only [rAmpleUnstableLocus_def, Set.mem_compl_iff, rAmpleSemistableLocus_smul_invariant]

/-- **Proposition 5.2 (`\label{Unstable_locus_ample_cone_extension}`)**: For a projective toric
fan `Φ`, `D ∈ ampleCone Φ`, and `x : Φ.Ray → ℂ`, `picardRealFunctional Φ D` assumes a negative
value on `toricStateCone Φ (pointState x)` if and only if `x ∈ coxIrrelevantLocus Φ`. -/
theorem unstable_locus_ample_cone_extension {Φ : Fan i} (hproj : IsProjectiveToricFan Φ)
    {D : PicardReal Φ} (hD : D ∈ ampleCone Φ) (x : Φ.Ray → ℂ) :
    (∃ v ∈ toricStateCone Φ (pointState x), picardRealFunctional Φ D v < 0) ↔
      x ∈ coxIrrelevantLocus Φ := by
  constructor
  · rintro ⟨v, hv, hneg⟩
    by_contra hx
    have hlam_nn : ∀ lam ∈ limitCocharSet Φ.coxRayWeight x,
        0 ≤ picardRealFunctional Φ D (oneParamToEuclidean Φ lam) := by
      intro lam hlam
      let K : ConvexCone ℝ (PicardReal Φ) :=
        { carrier := {y : PicardReal Φ |
            0 ≤ picardRealFunctional Φ y (oneParamToEuclidean Φ lam)}
          smul_mem' := fun c hc y hy ↦ by
            change 0 ≤ picardRealFunctional Φ (c • y) _
            rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
            exact mul_nonneg hc.le hy
          add_mem' := fun y hy z hz ↦ by
            change 0 ≤ picardRealFunctional Φ (y + z) _
            rw [map_add, LinearMap.add_apply]
            exact add_nonneg hy hz }
      rw [ampleCone_eq_convexConeHull_ample hproj] at hD
      refine ConvexCone.hull_min ?_ (C := K) hD
      rintro _ ⟨p, hp, rfl⟩
      change 0 ≤ picardRealFunctional Φ (picardToReal Φ p) (oneParamToEuclidean Φ lam)
      rw [picardRealFunctional_apply, picardToReal_apply, picardToClassReal_tmul,
        classRealFunctional_tmul_oneParamToEuclidean, one_mul]
      exact_mod_cast mem_limitCocharSet_pairing_nonneg_of_notMem_coxIrrelevantLocus
        hproj.isComplete hp hx hlam
    have hcone_hull : toricStateCone Φ (pointState x) =
        PointedCone.hull ℝ (oneParamToEuclidean Φ '' limitCocharSet Φ.coxRayWeight x) := by
      rw [← pointCone_coxRayWeight_eq_toricStateCone,
        hull_image_limitCocharSet_eq_pointCone (isIntegralLattice_oneParamToEuclidean Φ)]
    rw [hcone_hull] at hv
    have hv_nn : 0 ≤ picardRealFunctional Φ D v := by
      refine Submodule.span_induction (R := Nonneg ℝ)
        (p := fun w _ ↦ 0 ≤ picardRealFunctional Φ D w) ?_ (by simp)
        (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact add_nonneg ha hb)
        (fun r _ _ ha ↦ by
          rw [LinearMap.map_smul_of_tower]
          exact mul_nonneg r.2 ha) hv
      rintro _ ⟨lam, hlam, rfl⟩
      exact hlam_nn lam hlam
    exact hneg.not_ge hv_nn
  · intro hx
    rw [coxIrrelevantLocus_eq_iUnion_primitiveCollection] at hx
    obtain ⟨C, hC, hxC⟩ := by simpa only [Set.mem_iUnion, exists_prop] using hx
    refine ⟨oneParamToEuclidean Φ (primDestabCochar Φ hproj.isComplete C hC), ?_,
      picardRealFunctional_primDestabCochar_neg hproj hC hD⟩
    rw [← pointCone_coxRayWeight_eq_toricStateCone,
      mem_pointCone_iΓ_iff (isIntegralLattice_oneParamToEuclidean Φ)]
    exact primDestabCochar_mem_limitCocharSet hproj.isComplete hC hxC

/-- For every `D ∈ ampleCone Φ`, the `χ_D`-semistable locus equals `(coxIrrelevantLocus Φ)ᶜ`. -/
theorem rAmpleSemistableLocus_eq_compl_coxIrrelevantLocus {Φ : Fan i}
    (hproj : IsProjectiveToricFan Φ) {D : PicardReal Φ} (hD : D ∈ ampleCone Φ) :
    rAmpleSemistableLocus Φ D = (coxIrrelevantLocus Φ)ᶜ := by
  ext x
  have h := (unstable_locus_ample_cone_extension hproj hD x).not
  push Not at h
  simpa [rAmpleSemistableLocus_def] using h

/-- For every `D ∈ ampleCone Φ`, the `χ_D`-unstable locus equals `coxIrrelevantLocus Φ`. -/
theorem rAmpleUnstableLocus_eq_coxIrrelevantLocus {Φ : Fan i}
    (hproj : IsProjectiveToricFan Φ) {D : PicardReal Φ} (hD : D ∈ ampleCone Φ) :
    rAmpleUnstableLocus Φ D = coxIrrelevantLocus Φ := by
  rw [rAmpleUnstableLocus_def, rAmpleSemistableLocus_eq_compl_coxIrrelevantLocus hproj hD,
    compl_compl]

/-- For an integral ample Picard class `p`, `rAmpleSemistableLocus Φ (picardToReal Φ p)` agrees
with `diagSemistableLocus Φ.coxRayWeight (Φ.picardToClassGroupHom p)`. -/
theorem rAmpleSemistableLocus_picardToReal_eq_diag {Φ : Fan i} (hproj : IsProjectiveToricFan Φ)
    {p : Φ.ToricPicardGroup} (hp : IsAmplePicardClass Φ p) :
    rAmpleSemistableLocus Φ (picardToReal Φ p) =
      diagSemistableLocus Φ.coxRayWeight (Φ.picardToClassGroupHom p) := by
  rw [rAmpleSemistableLocus_eq_compl_coxIrrelevantLocus hproj
      ((isAmplePicardClass_iff_mem_ampleCone hproj p).mp hp),
    diagSemistableLocus_toric_eq hproj hp]

/-- For an integral ample Picard class `p`, `rAmpleUnstableLocus Φ (picardToReal Φ p)` agrees
with `diagUnstableLocus Φ.coxRayWeight (Φ.picardToClassGroupHom p)`. -/
theorem rAmpleUnstableLocus_picardToReal_eq_diag {Φ : Fan i} (hproj : IsProjectiveToricFan Φ)
    {p : Φ.ToricPicardGroup} (hp : IsAmplePicardClass Φ p) :
    rAmpleUnstableLocus Φ (picardToReal Φ p) =
      diagUnstableLocus Φ.coxRayWeight (Φ.picardToClassGroupHom p) := by
  rw [rAmpleUnstableLocus_eq_coxIrrelevantLocus hproj
      ((isAmplePicardClass_iff_mem_ampleCone hproj p).mp hp),
    bad_locus_ample hproj hp]

/-- Every unstable state `S ∈ unstableStateFinset Φ` admits a vector `v ∈ toricStateCone Φ S`
with `picardRealFunctional Φ D v < 0` for any `D ∈ ampleCone Φ`. -/
theorem exists_neg_toricStateCone_of_mem_unstableStateFinset {Φ : Fan i}
    (hproj : IsProjectiveToricFan Φ) {D : PicardReal Φ} (hD : D ∈ ampleCone Φ)
    {S : Finset Φ.Ray} (hS : S ∈ unstableStateFinset Φ) :
    ∃ v ∈ toricStateCone Φ S, picardRealFunctional Φ D v < 0 := by
  simpa [pointState_stateIndicator] using
    (unstable_locus_ample_cone_extension hproj hD (stateIndicator S)).mpr
      (stateIndicator_mem_coxIrrelevantLocus_iff.mpr hS)

end RAmpleStability

/-! ### 3. Normalized Slopes, Adapted Vectors, and Kempf's Theorem (Def. 5.3 & Thm. 5.4) -/

section RAmpleKempf

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- Normalized real instability slope `⟨χ_D, v⟩ / ‖v‖` for `v : OneParamEuclidean Φ`. -/
noncomputable def rAmpleSlope (Φ : Fan i) (D : PicardReal Φ) (v : OneParamEuclidean Φ) : ℝ :=
  picardRealFunctional Φ D v / ‖v‖

theorem rAmpleSlope_def (Φ : Fan i) (D : PicardReal Φ) (v : OneParamEuclidean Φ) :
    rAmpleSlope Φ D v = picardRealFunctional Φ D v / ‖v‖ := by
  delta rAmpleSlope; rfl

@[simp, grind =]
theorem rAmpleSlope_apply (Φ : Fan i) (D : PicardReal Φ) (v : OneParamEuclidean Φ) :
    rAmpleSlope Φ D v = picardRealFunctional Φ D v / ‖v‖ := by
  delta rAmpleSlope; rfl

theorem rAmpleSlope_smul_of_pos (Φ : Fan i) (D : PicardReal Φ) {c : ℝ} (hc : 0 < c)
    (v : OneParamEuclidean Φ) :
    rAmpleSlope Φ D (c • v) = rAmpleSlope Φ D v := by
  rw [rAmpleSlope_def, rAmpleSlope_def, map_smul, smul_eq_mul, norm_smul, Real.norm_eq_abs,
    abs_of_pos hc]
  by_cases h0 : ‖v‖ = 0
  · simp [h0]
  · field_simp [hc.ne', h0]

/-- Minimal real instability slope `M^D(x) = inf_{v ∈ σ_x \ {0}} ⟨χ_D, v⟩ / ‖v‖`
(`\label{one_PS_adapted_to_extended}`). -/
noncomputable def rAmpleMinSlope (Φ : Fan i) (D : PicardReal Φ) (x : Φ.Ray → ℂ) : ℝ :=
  sInf (rAmpleSlope Φ D '' ((toricStateCone Φ (pointState x) : Set (OneParamEuclidean Φ)) \ {0}))

theorem rAmpleMinSlope_def (Φ : Fan i) (D : PicardReal Φ) (x : Φ.Ray → ℂ) :
    rAmpleMinSlope Φ D x =
      sInf (rAmpleSlope Φ D ''
        ((toricStateCone Φ (pointState x) : Set (OneParamEuclidean Φ)) \ {0})) := by
  delta rAmpleMinSlope; rfl

theorem rAmpleMinSlope_eq_of_pointState_eq (Φ : Fan i) (D : PicardReal Φ) {x y : Φ.Ray → ℂ}
    (hxy : pointState x = pointState y) :
    rAmpleMinSlope Φ D x = rAmpleMinSlope Φ D y := by
  simp only [rAmpleMinSlope_def, hxy]

@[simp]
theorem rAmpleMinSlope_diagSmul (Φ : Fan i) (D : PicardReal Φ)
    (g : DiagGroupPoints Φ.ToricClassGroup) (x : Φ.Ray → ℂ) :
    rAmpleMinSlope Φ D (diagSmul Φ.coxRayWeight g x) = rAmpleMinSlope Φ D x :=
  rAmpleMinSlope_eq_of_pointState_eq Φ D (pointState_diagSmul Φ.coxRayWeight g x)

/-- A vector `v : OneParamEuclidean Φ` is `χ_D`-adapted to `x` if `v ∈ σ_x \ {0}` and
`rAmpleSlope Φ D v = rAmpleMinSlope Φ D x` (Definition 5.3, `\label{one_PS_adapted_to_extended}`).
-/
def IsRampleAdapted (Φ : Fan i) (D : PicardReal Φ) (x : Φ.Ray → ℂ)
    (v : OneParamEuclidean Φ) : Prop :=
  v ∈ (toricStateCone Φ (pointState x) : Set (OneParamEuclidean Φ)) \ {0} ∧
    rAmpleSlope Φ D v = rAmpleMinSlope Φ D x

theorem isRampleAdapted_def (Φ : Fan i) (D : PicardReal Φ) (x : Φ.Ray → ℂ)
    (v : OneParamEuclidean Φ) :
    IsRampleAdapted Φ D x v =
      (v ∈ (toricStateCone Φ (pointState x) : Set (OneParamEuclidean Φ)) \ {0} ∧
        rAmpleSlope Φ D v = rAmpleMinSlope Φ D x) := by
  delta IsRampleAdapted; rfl

@[simp, grind =]
theorem isRampleAdapted_iff {Φ : Fan i} {D : PicardReal Φ} {x : Φ.Ray → ℂ}
    {v : OneParamEuclidean Φ} :
    IsRampleAdapted Φ D x v ↔
      v ∈ (toricStateCone Φ (pointState x) : Set (OneParamEuclidean Φ)) \ {0} ∧
        rAmpleSlope Φ D v = rAmpleMinSlope Φ D x := by
  delta IsRampleAdapted; rfl

/-- A vector `v : OneParamEuclidean Φ` is `χ_D`-adapted to a subset `Y ⊆ Φ.Ray → ℂ` if it is
`χ_D`-adapted to every point `x ∈ Y` (Definition 5.3). -/
def IsRampleAdaptedSet (Φ : Fan i) (D : PicardReal Φ) (Y : Set (Φ.Ray → ℂ))
    (v : OneParamEuclidean Φ) : Prop :=
  ∀ x ∈ Y, IsRampleAdapted Φ D x v

theorem isRampleAdaptedSet_def (Φ : Fan i) (D : PicardReal Φ) (Y : Set (Φ.Ray → ℂ))
    (v : OneParamEuclidean Φ) :
    IsRampleAdaptedSet Φ D Y v = ∀ x ∈ Y, IsRampleAdapted Φ D x v := by
  delta IsRampleAdaptedSet; rfl

@[simp, grind =]
theorem isRampleAdaptedSet_iff {Φ : Fan i} {D : PicardReal Φ} {Y : Set (Φ.Ray → ℂ)}
    {v : OneParamEuclidean Φ} :
    IsRampleAdaptedSet Φ D Y v ↔ ∀ x ∈ Y, IsRampleAdapted Φ D x v := by
  delta IsRampleAdaptedSet; rfl

/-- The canonical `χ_D`-adapted vector `λ^D_x ∈ Γ(G)_ℝ` for an unstable point
`x ∈ coxIrrelevantLocus Φ` and `D ∈ ampleCone Φ`. -/
noncomputable def rAmpleWorstCochar (Φ : Fan i) (hproj : IsProjectiveToricFan Φ)
    (D : PicardReal Φ) (hD : D ∈ ampleCone Φ) {x : Φ.Ray → ℂ}
    (hx : x ∈ coxIrrelevantLocus Φ) : OneParamEuclidean Φ :=
  coneMinimizer (picardRealFunctional Φ D) (toricStateCone Φ (pointState x))
    (fg_toricStateCone Φ (pointState x))
    ((unstable_locus_ample_cone_extension hproj hD x).mpr hx)

/-- The canonical `χ_D`-adapted vector `λ^D_S ∈ Γ(G)_ℝ` attached to an unstable state
`S ∈ unstableStateFinset Φ` and `D ∈ ampleCone Φ`. -/
noncomputable def rAmpleStateWorstCochar (Φ : Fan i) (hproj : IsProjectiveToricFan Φ)
    (D : PicardReal Φ) (hD : D ∈ ampleCone Φ) {S : Finset Φ.Ray}
    (hS : S ∈ unstableStateFinset Φ) : OneParamEuclidean Φ :=
  coneMinimizer (picardRealFunctional Φ D) (toricStateCone Φ S) (fg_toricStateCone Φ S)
    (exists_neg_toricStateCone_of_mem_unstableStateFinset hproj hD hS)

theorem rAmpleWorstCochar_eq_rAmpleStateWorstCochar {Φ : Fan i}
    (hproj : IsProjectiveToricFan Φ) {D : PicardReal Φ} (hD : D ∈ ampleCone Φ)
    {x : Φ.Ray → ℂ} (hx : x ∈ coxIrrelevantLocus Φ) {S : Finset Φ.Ray}
    (hS : S ∈ unstableStateFinset Φ) (hSx : pointState x = S) :
    rAmpleWorstCochar Φ hproj D hD hx = rAmpleStateWorstCochar Φ hproj D hD hS := by
  dsimp only [rAmpleWorstCochar, rAmpleStateWorstCochar]
  subst hSx; rfl

theorem rAmpleWorstCochar_eq_of_pointState_eq {Φ : Fan i} (hproj : IsProjectiveToricFan Φ)
    (D : PicardReal Φ) (hD : D ∈ ampleCone Φ) {x y : Φ.Ray → ℂ}
    (hx : x ∈ coxIrrelevantLocus Φ) (hy : y ∈ coxIrrelevantLocus Φ)
    (hxy : pointState x = pointState y) :
    rAmpleWorstCochar Φ hproj D hD hx = rAmpleWorstCochar Φ hproj D hD hy := by
  have hS : pointState x ∈ unstableStateFinset Φ :=
    mem_coxIrrelevantLocus_iff_pointState_mem.mp hx
  exact (rAmpleWorstCochar_eq_rAmpleStateWorstCochar hproj hD hx hS rfl).trans
    (rAmpleWorstCochar_eq_rAmpleStateWorstCochar hproj hD hy hS hxy.symm).symm

theorem rAmpleWorstCochar_mem_toricPointCandidateFinset {Φ : Fan i}
    (hproj : IsProjectiveToricFan Φ) {D : PicardReal Φ} (hD : D ∈ ampleCone Φ)
    {x : Φ.Ray → ℂ} (hx : x ∈ coxIrrelevantLocus Φ) :
    rAmpleWorstCochar Φ hproj D hD hx ∈ toricPointCandidateFinset Φ D x := by
  rw [toricPointCandidateFinset_eq_coneMinCandidates]
  exact coneMinimizer_mem_candidates _ _ _ _

theorem rAmpleWorstCochar_ne_zero {Φ : Fan i} (hproj : IsProjectiveToricFan Φ)
    {D : PicardReal Φ} (hD : D ∈ ampleCone Φ) {x : Φ.Ray → ℂ}
    (hx : x ∈ coxIrrelevantLocus Φ) :
    rAmpleWorstCochar Φ hproj D hD hx ≠ 0 :=
  coneMinimizer_ne_zero _ _ _ _

theorem rAmpleWorstCochar_mem_toricStateCone {Φ : Fan i} (hproj : IsProjectiveToricFan Φ)
    {D : PicardReal Φ} (hD : D ∈ ampleCone Φ) {x : Φ.Ray → ℂ}
    (hx : x ∈ coxIrrelevantLocus Φ) :
    rAmpleWorstCochar Φ hproj D hD hx ∈ toricStateCone Φ (pointState x) :=
  coneMinimizer_mem_cone _ _ _ _

theorem rAmpleStateWorstCochar_mem_toricCandidateFinset {Φ : Fan i}
    (hproj : IsProjectiveToricFan Φ) {D : PicardReal Φ} (hD : D ∈ ampleCone Φ)
    {S : Finset Φ.Ray} (hS : S ∈ unstableStateFinset Φ) :
    rAmpleStateWorstCochar Φ hproj D hD hS ∈ toricCandidateFinset Φ D S := by
  rw [toricCandidateFinset_eq_coneMinCandidates]
  exact coneMinimizer_mem_candidates _ _ _ _

theorem rAmpleStateWorstCochar_ne_zero {Φ : Fan i} (hproj : IsProjectiveToricFan Φ)
    {D : PicardReal Φ} (hD : D ∈ ampleCone Φ) {S : Finset Φ.Ray}
    (hS : S ∈ unstableStateFinset Φ) :
    rAmpleStateWorstCochar Φ hproj D hD hS ≠ 0 :=
  coneMinimizer_ne_zero _ _ _ _

theorem rAmpleMinSlope_eq_neg_norm_rAmpleWorstCochar {Φ : Fan i}
    (hproj : IsProjectiveToricFan Φ) {D : PicardReal Φ} (hD : D ∈ ampleCone Φ)
    {x : Φ.Ray → ℂ} (hx : x ∈ coxIrrelevantLocus Φ) :
    rAmpleMinSlope Φ D x = -‖rAmpleWorstCochar Φ hproj D hD hx‖ := by
  let f := picardRealFunctional Φ D
  let σ := toricStateCone Φ (pointState x)
  let hσ := fg_toricStateCone Φ (pointState x)
  let hf := (unstable_locus_ample_cone_extension hproj hD x).mpr hx
  let v₀ := rAmpleWorstCochar Φ hproj D hD hx
  have hv₀_mem : v₀ ∈ (σ : Set (OneParamEuclidean Φ)) \ {0} :=
    ⟨coneMinimizer_mem_cone f σ hσ hf, coneMinimizer_ne_zero f σ hσ hf⟩
  have hbound : ∀ u ∈ (σ : Set (OneParamEuclidean Φ)) \ {0},
      -‖v₀‖ ≤ rAmpleSlope Φ D u := fun u hu ↦
    (neg_norm_coneMinimizer_le_div_norm hσ hf hu.1 hu.2).1
  have hv₀_slope : rAmpleSlope Φ D v₀ = -‖v₀‖ := by
    have hsq : f v₀ = -‖v₀‖ ^ 2 := (mem_cone_and_apply_eq_neg_norm_sq_of_mem_coneMinCandidates
      (coneMinimizer_mem_candidates f σ hσ hf)).2
    have hpos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀_mem.2
    rw [rAmpleSlope_def]
    change f v₀ / ‖v₀‖ = -‖v₀‖
    rw [hsq, sq]
    field_simp [hpos.ne']
  rw [rAmpleMinSlope_def]
  exact le_antisymm
    (csInf_le ⟨-‖v₀‖, by rintro _ ⟨u, hu, rfl⟩; exact hbound u hu⟩ ⟨v₀, hv₀_mem, hv₀_slope⟩)
    (le_csInf ⟨rAmpleSlope Φ D v₀, ⟨v₀, hv₀_mem, rfl⟩⟩ fun _ ⟨u, hu, heq⟩ ↦
      heq ▸ hbound u hu)

theorem rAmpleMinSlope_lt_zero {Φ : Fan i} (hproj : IsProjectiveToricFan Φ)
    {D : PicardReal Φ} (hD : D ∈ ampleCone Φ) {x : Φ.Ray → ℂ}
    (hx : x ∈ coxIrrelevantLocus Φ) :
    rAmpleMinSlope Φ D x < 0 := by
  rw [rAmpleMinSlope_eq_neg_norm_rAmpleWorstCochar hproj hD hx]
  exact neg_lt_zero.mpr (norm_pos_iff.mpr (rAmpleWorstCochar_ne_zero hproj hD hx))

theorem rAmpleWorstCochar_adapted {Φ : Fan i} (hproj : IsProjectiveToricFan Φ)
    {D : PicardReal Φ} (hD : D ∈ ampleCone Φ) {x : Φ.Ray → ℂ}
    (hx : x ∈ coxIrrelevantLocus Φ) :
    IsRampleAdapted Φ D x (rAmpleWorstCochar Φ hproj D hD hx) := by
  refine ⟨⟨rAmpleWorstCochar_mem_toricStateCone hproj hD hx,
      rAmpleWorstCochar_ne_zero hproj hD hx⟩, ?_⟩
  have hsq : picardRealFunctional Φ D (rAmpleWorstCochar Φ hproj D hD hx) =
      -‖rAmpleWorstCochar Φ hproj D hD hx‖ ^ 2 := by
    unfold rAmpleWorstCochar
    exact (mem_cone_and_apply_eq_neg_norm_sq_of_mem_coneMinCandidates
      (coneMinimizer_mem_candidates (picardRealFunctional Φ D)
        (toricStateCone Φ (pointState x)) (fg_toricStateCone Φ (pointState x))
        ((unstable_locus_ample_cone_extension hproj hD x).mpr hx))).2
  have hpos : 0 < ‖rAmpleWorstCochar Φ hproj D hD hx‖ :=
    norm_pos_iff.mpr (rAmpleWorstCochar_ne_zero hproj hD hx)
  rw [rAmpleMinSlope_eq_neg_norm_rAmpleWorstCochar hproj hD hx, rAmpleSlope_def, hsq, sq]
  field_simp [hpos.ne']

theorem rAmpleStateWorstCochar_adapted_stateStratum {Φ : Fan i}
    (hproj : IsProjectiveToricFan Φ) {D : PicardReal Φ} (hD : D ∈ ampleCone Φ)
    {S : Finset Φ.Ray} (hS : S ∈ unstableStateFinset Φ) :
    IsRampleAdaptedSet Φ D (stateStratum S) (rAmpleStateWorstCochar Φ hproj D hD hS) := by
  intro x hx
  have hSx : pointState x = S := mem_stateStratum_iff.mp hx
  have hxZ : x ∈ coxIrrelevantLocus Φ :=
    mem_coxIrrelevantLocus_iff_pointState_mem.mpr (hSx ▸ hS)
  rw [← rAmpleWorstCochar_eq_rAmpleStateWorstCochar hproj hD hxZ hS hSx]
  exact rAmpleWorstCochar_adapted hproj hD hxZ

/-- **Theorem 5.4 (`\label{Kempf_ext_to_R_ample}`)**: For a projective toric fan `Φ`,
`D ∈ ampleCone Φ`, and `x ∈ coxIrrelevantLocus Φ`, `v₀ := rAmpleWorstCochar Φ hproj D hD hx` is
the unique vector in `toricPointCandidateFinset Φ D x` that is `χ_D`-adapted to `x`; moreover
`rAmpleMinSlope Φ D x = -‖v₀‖`, `v₀` is the unique longest vector in
`toricPointCandidateFinset Φ D x`, and both `rAmpleWorstCochar` and `rAmpleMinSlope` are
`G`-invariant under `diagSmul`. -/
theorem kempf_ext_to_R_ample {Φ : Fan i} (hproj : IsProjectiveToricFan Φ)
    {D : PicardReal Φ} (hD : D ∈ ampleCone Φ) {x : Φ.Ray → ℂ}
    (hx : x ∈ coxIrrelevantLocus Φ) :
    (∃! v : OneParamEuclidean Φ,
      v ∈ toricPointCandidateFinset Φ D x ∧ IsRampleAdapted Φ D x v) ∧
    rAmpleWorstCochar Φ hproj D hD hx ∈ toricPointCandidateFinset Φ D x ∧
    IsRampleAdapted Φ D x (rAmpleWorstCochar Φ hproj D hD hx) ∧
    rAmpleMinSlope Φ D x = -‖rAmpleWorstCochar Φ hproj D hD hx‖ ∧
    (∀ v' ∈ toricPointCandidateFinset Φ D x,
      ‖v'‖ ≤ ‖rAmpleWorstCochar Φ hproj D hD hx‖) ∧
    (∀ v' ∈ toricPointCandidateFinset Φ D x,
      v' ≠ rAmpleWorstCochar Φ hproj D hD hx →
      ‖v'‖ < ‖rAmpleWorstCochar Φ hproj D hD hx‖) ∧
    (∀ g : DiagGroupPoints Φ.ToricClassGroup,
      rAmpleWorstCochar Φ hproj D hD
          ((diagSmul_mem_coxIrrelevantLocus_iff Φ g).mpr hx) =
        rAmpleWorstCochar Φ hproj D hD hx ∧
      rAmpleMinSlope Φ D (diagSmul Φ.coxRayWeight g x) = rAmpleMinSlope Φ D x) := by
  let f := picardRealFunctional Φ D
  let σ := toricStateCone Φ (pointState x)
  let hσ := fg_toricStateCone Φ (pointState x)
  let hf := (unstable_locus_ample_cone_extension hproj hD x).mpr hx
  let v₀ := rAmpleWorstCochar Φ hproj D hD hx
  have hv₀_mem : v₀ ∈ toricPointCandidateFinset Φ D x :=
    rAmpleWorstCochar_mem_toricPointCandidateFinset hproj hD hx
  have hv₀_adapt : IsRampleAdapted Φ D x v₀ := rAmpleWorstCochar_adapted hproj hD hx
  have hv₀_slope : rAmpleMinSlope Φ D x = -‖v₀‖ :=
    rAmpleMinSlope_eq_neg_norm_rAmpleWorstCochar hproj hD hx
  have hspec := coneMinimizer_spec f σ hσ hf
  have hmax : ∀ v' ∈ toricPointCandidateFinset Φ D x, ‖v'‖ ≤ ‖v₀‖ := fun v' hv' ↦
    hspec.2.2.2.1 v' (by rwa [← toricPointCandidateFinset_eq_coneMinCandidates])
  have hstrict : ∀ v' ∈ toricPointCandidateFinset Φ D x, v' ≠ v₀ → ‖v'‖ < ‖v₀‖ :=
    fun v' hv' hne ↦
      hspec.2.2.2.2.1 v' (by rwa [← toricPointCandidateFinset_eq_coneMinCandidates]) hne
  refine ⟨⟨v₀, ⟨hv₀_mem, hv₀_adapt⟩, fun v ⟨hv_cand, hv_adapt⟩ ↦ ?_⟩, hv₀_mem, hv₀_adapt,
    hv₀_slope, hmax, hstrict, fun g ↦ ⟨?_, rAmpleMinSlope_diagSmul Φ D g x⟩⟩
  · by_contra hne
    have hsq := (mem_cone_and_apply_eq_neg_norm_sq_of_mem_coneMinCandidates
      (by rwa [← toricPointCandidateFinset_eq_coneMinCandidates] :
        v ∈ coneMinCandidates f σ hσ)).2
    have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv_adapt.1.2
    have hv_slope : rAmpleSlope Φ D v = -‖v‖ := by
      rw [rAmpleSlope_def, hsq, sq]; field_simp [hpos.ne']
    have hnorm_eq : ‖v‖ = ‖v₀‖ := by
      linarith [hv_adapt.2, hv₀_slope, hv_slope]
    exact (hstrict v hv_cand hne).ne hnorm_eq
  · exact rAmpleWorstCochar_eq_of_pointState_eq hproj D hD
      ((diagSmul_mem_coxIrrelevantLocus_iff Φ g).mpr hx) hx
      (pointState_diagSmul Φ.coxRayWeight g x)

end RAmpleKempf

/-! ### 4. The $\mathbb{R}$-Ample Hesselink Stratification and SIT Equivalence (§5.2) -/

section RAmpleStratification

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- The finite set `Λ^D = {λ^D_S | S ∈ L} = {λ^D_x | x ∈ Z(Φ)}` of `χ_D`-worst vectors for
`D ∈ ampleCone Φ`. -/
noncomputable def rAmpleFinset (Φ : Fan i) (hproj : IsProjectiveToricFan Φ)
    (D : PicardReal Φ) (hD : D ∈ ampleCone Φ) : Finset (OneParamEuclidean Φ) :=
  (unstableStateFinset Φ).attach.image fun S ↦ rAmpleStateWorstCochar Φ hproj D hD S.2

@[simp, grind =]
theorem mem_rAmpleFinset_iff {Φ : Fan i} {hproj : IsProjectiveToricFan Φ}
    {D : PicardReal Φ} {hD : D ∈ ampleCone Φ} {v : OneParamEuclidean Φ} :
    v ∈ rAmpleFinset Φ hproj D hD ↔
      ∃ (S : Finset Φ.Ray) (hS : S ∈ unstableStateFinset Φ),
        rAmpleStateWorstCochar Φ hproj D hD hS = v := by
  simp [rAmpleFinset]

theorem mem_rAmpleFinset_iff_exists_point {Φ : Fan i} {hproj : IsProjectiveToricFan Φ}
    {D : PicardReal Φ} {hD : D ∈ ampleCone Φ} {v : OneParamEuclidean Φ} :
    v ∈ rAmpleFinset Φ hproj D hD ↔
      ∃ (x : Φ.Ray → ℂ) (hx : x ∈ coxIrrelevantLocus Φ),
        rAmpleWorstCochar Φ hproj D hD hx = v := by
  rw [mem_rAmpleFinset_iff]
  constructor
  · rintro ⟨S, hS, rfl⟩
    have hxS : stateIndicator S ∈ coxIrrelevantLocus Φ :=
      stateIndicator_mem_coxIrrelevantLocus_iff.mpr hS
    exact ⟨stateIndicator S, hxS,
      rAmpleWorstCochar_eq_rAmpleStateWorstCochar hproj hD hxS hS (pointState_stateIndicator S)⟩
  · rintro ⟨x, hx, rfl⟩
    have hS : pointState x ∈ unstableStateFinset Φ :=
      mem_coxIrrelevantLocus_iff_pointState_mem.mp hx
    exact ⟨pointState x, hS,
      (rAmpleWorstCochar_eq_rAmpleStateWorstCochar hproj hD hx hS rfl).symm⟩

/-- The `ℝ`-ample Hesselink stratum `S^{χ_D}_v = {x ∈ Z(Φ) | λ^D_x = v}` attached to
`D ∈ ampleCone Φ` and `v : OneParamEuclidean Φ`. -/
def rAmpleStratum (Φ : Fan i) (hproj : IsProjectiveToricFan Φ) (D : PicardReal Φ)
    (hD : D ∈ ampleCone Φ) (v : OneParamEuclidean Φ) : Set (Φ.Ray → ℂ) :=
  {x : Φ.Ray → ℂ | ∃ hx : x ∈ coxIrrelevantLocus Φ, rAmpleWorstCochar Φ hproj D hD hx = v}

theorem rAmpleStratum_def (Φ : Fan i) (hproj : IsProjectiveToricFan Φ) (D : PicardReal Φ)
    (hD : D ∈ ampleCone Φ) (v : OneParamEuclidean Φ) :
    rAmpleStratum Φ hproj D hD v =
      {x : Φ.Ray → ℂ | ∃ hx : x ∈ coxIrrelevantLocus Φ, rAmpleWorstCochar Φ hproj D hD hx = v} := by
  rfl

@[simp, grind =]
theorem mem_rAmpleStratum_iff {Φ : Fan i} {hproj : IsProjectiveToricFan Φ}
    {D : PicardReal Φ} {hD : D ∈ ampleCone Φ} {v : OneParamEuclidean Φ} {x : Φ.Ray → ℂ} :
    x ∈ rAmpleStratum Φ hproj D hD v ↔
      ∃ hx : x ∈ coxIrrelevantLocus Φ, rAmpleWorstCochar Φ hproj D hD hx = v := by rfl

theorem rAmpleStratum_subset_coxIrrelevantLocus (Φ : Fan i) (hproj : IsProjectiveToricFan Φ)
    (D : PicardReal Φ) (hD : D ∈ ampleCone Φ) (v : OneParamEuclidean Φ) :
    rAmpleStratum Φ hproj D hD v ⊆ coxIrrelevantLocus Φ := fun _ ⟨hx, _⟩ ↦ hx

theorem rAmpleStratum_nonempty_iff_mem_rAmpleFinset {Φ : Fan i}
    {hproj : IsProjectiveToricFan Φ} {D : PicardReal Φ} {hD : D ∈ ampleCone Φ}
    {v : OneParamEuclidean Φ} :
    (rAmpleStratum Φ hproj D hD v).Nonempty ↔ v ∈ rAmpleFinset Φ hproj D hD := by
  rw [mem_rAmpleFinset_iff_exists_point]; rfl

theorem rAmpleStratum_smul_invariant (Φ : Fan i) (hproj : IsProjectiveToricFan Φ)
    (D : PicardReal Φ) (hD : D ∈ ampleCone Φ) (v : OneParamEuclidean Φ)
    (g : DiagGroupPoints Φ.ToricClassGroup) {x : Φ.Ray → ℂ} :
    diagSmul Φ.coxRayWeight g x ∈ rAmpleStratum Φ hproj D hD v ↔
      x ∈ rAmpleStratum Φ hproj D hD v := by
  simp only [mem_rAmpleStratum_iff]
  constructor
  · rintro ⟨hgx, rfl⟩
    have hx : x ∈ coxIrrelevantLocus Φ :=
      (diagSmul_mem_coxIrrelevantLocus_iff Φ g).mp hgx
    exact ⟨hx, ((kempf_ext_to_R_ample hproj hD hx).2.2.2.2.2.2 g).1.symm⟩
  · rintro ⟨hx, rfl⟩
    exact ⟨(diagSmul_mem_coxIrrelevantLocus_iff Φ g).mpr hx,
      ((kempf_ext_to_R_ample hproj hD hx).2.2.2.2.2.2 g).1⟩

private theorem coneMinimizer_congr_cone {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {f : Module.Dual ℝ W}
    {σ₁ σ₂ : PointedCone ℝ W} (h : σ₁ = σ₂) (hσ₁ : σ₁.FG) (hσ₂ : σ₂.FG)
    (hf₁ : ∃ v ∈ σ₁, f v < 0) (hf₂ : ∃ v ∈ σ₂, f v < 0) :
    coneMinimizer f σ₁ hσ₁ hf₁ = coneMinimizer f σ₂ hσ₂ hf₂ := by
  subst h; rfl

/-- Bridge identifying every `ℝ`-ample Hesselink stratum `rAmpleStratum Φ hproj D hD v` with
`realFunctionalStratum (isIntegralLattice_oneParamToEuclidean Φ) Φ.coxRayWeight
(picardRealFunctional Φ D) v`. -/
theorem rAmpleStratum_eq_realFunctionalStratum (Φ : Fan i) (hproj : IsProjectiveToricFan Φ)
    {D : PicardReal Φ} (hD : D ∈ ampleCone Φ) (v : OneParamEuclidean Φ) :
    rAmpleStratum Φ hproj D hD v =
      realFunctionalStratum (isIntegralLattice_oneParamToEuclidean Φ) Φ.coxRayWeight
        (picardRealFunctional Φ D) v := by
  ext x
  rw [mem_rAmpleStratum_iff, mem_realFunctionalStratum_iff]
  have hcone : pointCone (isIntegralLattice_oneParamToEuclidean Φ) Φ.coxRayWeight x =
      toricStateCone Φ (pointState x) := pointCone_coxRayWeight_eq_toricStateCone Φ x
  constructor
  · rintro ⟨hx, hv⟩
    have hf : ∃ u ∈ pointCone (isIntegralLattice_oneParamToEuclidean Φ) Φ.coxRayWeight x,
        picardRealFunctional Φ D u < 0 :=
      hcone ▸ (unstable_locus_ample_cone_extension hproj hD x).mpr hx
    refine ⟨hf, ?_⟩
    rw [← hv]
    dsimp only [rAmpleWorstCochar]
    exact coneMinimizer_congr_cone hcone _ (fg_toricStateCone Φ (pointState x)) hf _
  · rintro ⟨hf, hv⟩
    have hx : x ∈ coxIrrelevantLocus Φ :=
      (unstable_locus_ample_cone_extension hproj hD x).mp (hcone ▸ hf)
    refine ⟨hx, ?_⟩
    rw [← hv]
    dsimp only [rAmpleWorstCochar]
    exact coneMinimizer_congr_cone hcone.symm (fg_toricStateCone Φ (pointState x)) _ _ hf

/-- Every `ℝ`-ample Hesselink stratum is Zariski locally closed in `Φ.Ray → ℂ`. -/
theorem isLocallyClosed_affineZariski_rAmpleStratum (Φ : Fan i) (hproj : IsProjectiveToricFan Φ)
    {D : PicardReal Φ} (hD : D ∈ ampleCone Φ) (v : OneParamEuclidean Φ) :
    @IsLocallyClosed (Φ.Ray → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ Φ.Ray)
      (rAmpleStratum Φ hproj D hD v) := by
  classical
  rcases (rAmpleStratum Φ hproj D hD v).eq_empty_or_nonempty with hemp | hne
  · rw [hemp]
    exact @IsOpen.isLocallyClosed (Φ.Ray → ℂ) ∅
      (AlgebraicGeometry.affineZariskiTopology ℂ Φ.Ray)
      (@isOpen_empty (Φ.Ray → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ Φ.Ray))
  · rw [rAmpleStratum_eq_realFunctionalStratum Φ hproj hD v] at hne ⊢
    exact (realFunctionalStratum_structure hne).2.2.2.2.2.2.2.2.1

/-- Boundary-order incidence for `ℝ`-ample Hesselink strata: if
`z ∈ rAmpleStratum Φ hproj D hD v₁ ∩ closure_Z (rAmpleStratum Φ hproj D hD v₂)` with
`v₁ ≠ v₂`, then `‖v₂‖ < ‖v₁‖`. -/
theorem rAmpleStratum_closure_inter_imp_norm_lt {Φ : Fan i} (hproj : IsProjectiveToricFan Φ)
    {D : PicardReal Φ} (hD : D ∈ ampleCone Φ) {v₁ v₂ : OneParamEuclidean Φ} (hne : v₁ ≠ v₂)
    {z : Φ.Ray → ℂ} (hz₁ : z ∈ rAmpleStratum Φ hproj D hD v₁)
    (hz₂_cl : z ∈ @closure (Φ.Ray → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ Φ.Ray)
      (rAmpleStratum Φ hproj D hD v₂)) :
    ‖v₂‖ < ‖v₁‖ := by
  classical
  let _ : TopologicalSpace (Φ.Ray → ℂ) := AlgebraicGeometry.affineZariskiTopology ℂ Φ.Ray
  have hne₂ : (rAmpleStratum Φ hproj D hD v₂).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hcl0 : @closure (Φ.Ray → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ Φ.Ray)
        (rAmpleStratum Φ hproj D hD v₂) = ∅ := by
      rw [hemp]; exact @closure_empty _ (AlgebraicGeometry.affineZariskiTopology ℂ Φ.Ray)
    rw [hcl0] at hz₂_cl; exact hz₂_cl
  have hne₂' : (realFunctionalStratum (isIntegralLattice_oneParamToEuclidean Φ)
      Φ.coxRayWeight (picardRealFunctional Φ D) v₂).Nonempty :=
    rAmpleStratum_eq_realFunctionalStratum Φ hproj hD v₂ ▸ hne₂
  have hcl_eq : @closure (Φ.Ray → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ Φ.Ray)
      (rAmpleStratum Φ hproj D hD v₂) =
      realLimitSubspace (isIntegralLattice_oneParamToEuclidean Φ) Φ.coxRayWeight v₂ := by
    rw [rAmpleStratum_eq_realFunctionalStratum Φ hproj hD v₂]
    exact (realFunctionalStratum_structure hne₂').2.2.2.2.2.2.2.2.2.1
  have hz_lim : v₂ ∈ toricStateCone Φ (pointState z) := by
    rw [hcl_eq, mem_realLimitSubspace_iff, pointCone_coxRayWeight_eq_toricStateCone] at hz₂_cl
    exact hz₂_cl
  obtain ⟨y₂, hy₂, rfl⟩ := hne₂
  have hy₂_cand := rAmpleWorstCochar_mem_toricPointCandidateFinset hproj hD hy₂
  rw [toricPointCandidateFinset_eq_coneMinCandidates] at hy₂_cand
  have hv₂_ne : rAmpleWorstCochar Φ hproj D hD hy₂ ≠ 0 :=
    rAmpleWorstCochar_ne_zero hproj hD hy₂
  have hv₂_sq : picardRealFunctional Φ D (rAmpleWorstCochar Φ hproj D hD hy₂) =
      -‖rAmpleWorstCochar Φ hproj D hD hy₂‖ ^ 2 :=
    (mem_cone_and_apply_eq_neg_norm_sq_of_mem_coneMinCandidates hy₂_cand).2
  have hv₂_pos : 0 < ‖rAmpleWorstCochar Φ hproj D hD hy₂‖ := norm_pos_iff.mpr hv₂_ne
  have hv₂_div : picardRealFunctional Φ D (rAmpleWorstCochar Φ hproj D hD hy₂) /
      ‖rAmpleWorstCochar Φ hproj D hD hy₂‖ = -‖rAmpleWorstCochar Φ hproj D hD hy₂‖ := by
    rw [hv₂_sq, sq]; field_simp [hv₂_pos.ne']
  obtain ⟨hzZ, rfl⟩ := hz₁
  have hmin := neg_norm_coneMinimizer_le_div_norm (fg_toricStateCone Φ (pointState z))
    ((unstable_locus_ample_cone_extension hproj hD z).mpr hzZ) hz_lim hv₂_ne
  have hmin1 : -‖rAmpleWorstCochar Φ hproj D hD hzZ‖ ≤
      picardRealFunctional Φ D (rAmpleWorstCochar Φ hproj D hD hy₂) /
        ‖rAmpleWorstCochar Φ hproj D hD hy₂‖ := hmin.1
  have hle : ‖rAmpleWorstCochar Φ hproj D hD hy₂‖ ≤ ‖rAmpleWorstCochar Φ hproj D hD hzZ‖ := by
    linarith [hmin1, hv₂_div]
  refine lt_of_le_of_ne hle fun heq ↦ hne ?_
  have heq_div : picardRealFunctional Φ D (rAmpleWorstCochar Φ hproj D hD hy₂) /
      ‖rAmpleWorstCochar Φ hproj D hD hy₂‖ = -‖rAmpleWorstCochar Φ hproj D hD hzZ‖ := by
    rw [hv₂_div, heq]
  obtain ⟨c, hc_pos, hc_eq⟩ := hmin.2.mp heq_div
  have hnorm_c : ‖rAmpleWorstCochar Φ hproj D hD hy₂‖ =
      c * ‖rAmpleWorstCochar Φ hproj D hD hzZ‖ := by
    rw [hc_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos]; rfl
  have hz_pos : 0 < ‖rAmpleWorstCochar Φ hproj D hD hzZ‖ :=
    norm_pos_iff.mpr (rAmpleWorstCochar_ne_zero hproj hD hzZ)
  have hc1 : c = 1 := by nlinarith [heq, hnorm_c, hz_pos]
  rw [hc_eq, hc1, one_smul]; rfl

/-- Hesselink decomposition and Zariski structure theorem for `ℝ`-ample classes `D ∈ ampleCone Φ`.
-/
theorem hesselink_r_ample {Φ : Fan i} (hproj : IsProjectiveToricFan Φ) {D : PicardReal Φ}
    (hD : D ∈ ampleCone Φ) :
    ((coxIrrelevantLocus Φ)ᶜ ∪
        ⋃ v ∈ rAmpleFinset Φ hproj D hD, rAmpleStratum Φ hproj D hD v = Set.univ) ∧
    (∀ v ∈ rAmpleFinset Φ hproj D hD,
        Disjoint ((coxIrrelevantLocus Φ)ᶜ) (rAmpleStratum Φ hproj D hD v)) ∧
    (Pairwise (Function.onFun Disjoint (rAmpleStratum Φ hproj D hD))) ∧
    (∀ v ∈ rAmpleFinset Φ hproj D hD, ∀ g : DiagGroupPoints Φ.ToricClassGroup, ∀ x : Φ.Ray → ℂ,
        diagSmul Φ.coxRayWeight g x ∈ rAmpleStratum Φ hproj D hD v ↔
          x ∈ rAmpleStratum Φ hproj D hD v) ∧
    (∀ v ∈ rAmpleFinset Φ hproj D hD,
        @IsLocallyClosed (Φ.Ray → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ Φ.Ray)
          (rAmpleStratum Φ hproj D hD v)) ∧
    (∀ v₁ v₂ : OneParamEuclidean Φ,
        (((@closure (Φ.Ray → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ Φ.Ray)
          (rAmpleStratum Φ hproj D hD v₂) \ rAmpleStratum Φ hproj D hD v₂) ∩
          rAmpleStratum Φ hproj D hD v₁).Nonempty →
        ‖v₂‖ < ‖v₁‖)) := by
  refine ⟨?_, fun v _ ↦ ?_, fun v₁ v₂ hne ↦ ?_,
      fun v _ g x ↦ rAmpleStratum_smul_invariant Φ hproj D hD v g,
      fun v _ ↦ isLocallyClosed_affineZariski_rAmpleStratum Φ hproj hD v, ?_⟩
  · ext x; simp only [Set.mem_univ, iff_true, Set.mem_union, Set.mem_compl_iff, Set.mem_iUnion]
    by_cases hx : x ∈ coxIrrelevantLocus Φ
    · right; exact ⟨rAmpleWorstCochar Φ hproj D hD hx,
        mem_rAmpleFinset_iff_exists_point.mpr ⟨x, hx, rfl⟩, hx, rfl⟩
    · exact Or.inl hx
  · rw [Set.disjoint_left]; rintro x hx ⟨hxZ, -⟩; exact hx hxZ
  · change Disjoint (rAmpleStratum Φ hproj D hD v₁) (rAmpleStratum Φ hproj D hD v₂)
    rw [Set.disjoint_left]; rintro x ⟨hx₁, rfl⟩ ⟨hx₂, heq₂⟩; exact hne heq₂
  · rintro v₁ v₂ ⟨z, ⟨hz_cl, hz_nmem⟩, hz₁⟩
    exact rAmpleStratum_closure_inter_imp_norm_lt hproj hD (fun h ↦ hz_nmem (h ▸ hz₁)) hz₁ hz_cl

/-- Strict partial order on `Option (rAmpleFinset Φ hproj D hD)` ordering `none` (semistable) below
every unstable stratum and ordering unstable strata by `‖v'.1‖ < ‖v.1‖`. -/
def rAmpleStrataLt (Φ : Fan i) (hproj : IsProjectiveToricFan Φ) (D : PicardReal Φ)
    (hD : D ∈ ampleCone Φ) :
    Option (rAmpleFinset Φ hproj D hD) → Option (rAmpleFinset Φ hproj D hD) → Prop
  | none, some _ => True
  | some v', some v => ‖v'.1‖ < ‖v.1‖
  | _, none => False

@[simp]
theorem rAmpleStrataLt_none_some (Φ : Fan i) (hproj : IsProjectiveToricFan Φ) (D : PicardReal Φ)
    (hD : D ∈ ampleCone Φ) (v : rAmpleFinset Φ hproj D hD) :
    rAmpleStrataLt Φ hproj D hD none (some v) ↔ True := Iff.rfl

@[simp]
theorem rAmpleStrataLt_some_some (Φ : Fan i) (hproj : IsProjectiveToricFan Φ) (D : PicardReal Φ)
    (hD : D ∈ ampleCone Φ) (v' v : rAmpleFinset Φ hproj D hD) :
    rAmpleStrataLt Φ hproj D hD (some v') (some v) ↔ ‖v'.1‖ < ‖v.1‖ := Iff.rfl

@[simp]
theorem rAmpleStrataLt_none (Φ : Fan i) (hproj : IsProjectiveToricFan Φ) (D : PicardReal Φ)
    (hD : D ∈ ampleCone Φ) (a : Option (rAmpleFinset Φ hproj D hD)) :
    rAmpleStrataLt Φ hproj D hD a none ↔ False := by
  cases a <;> rfl

theorem isStrictOrder_rAmpleStrataLt (Φ : Fan i) (hproj : IsProjectiveToricFan Φ)
    (D : PicardReal Φ) (hD : D ∈ ampleCone Φ) :
    IsStrictOrder (Option (rAmpleFinset Φ hproj D hD))
      (rAmpleStrataLt Φ hproj D hD) where
  irrefl a := by cases a <;> simp
  trans a b c hab hbc := by
    cases a <;> cases b <;> cases c <;> simp only [rAmpleStrataLt_none_some,
      rAmpleStrataLt_some_some, rAmpleStrataLt_none] at hab hbc ⊢
    · exact hab.trans hbc

/-- The `ℝ`-ample Hesselink stratification of `ℂ^{Φ(1)}` induced by `D ∈ ampleCone Φ`, bundled as
a `ZariskiStratification`. -/
noncomputable def rAmpleHesselinkStratification (Φ : Fan i) (hproj : IsProjectiveToricFan Φ)
    (D : PicardReal Φ) (hD : D ∈ ampleCone Φ) :
    ZariskiStratification Φ.Ray (Option (rAmpleFinset Φ hproj D hD)) :=
  @Stratification.mk (Φ.Ray → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ Φ.Ray)
    (Option (rAmpleFinset Φ hproj D hD))
    inferInstance
    (fun o ↦ o.elim ((coxIrrelevantLocus Φ)ᶜ) fun v ↦ rAmpleStratum Φ hproj D hD v.1)
    (partialOrderOfStrictOrder (rAmpleStrataLt Φ hproj D hD)
      (isStrictOrder_rAmpleStrataLt Φ hproj D hD))
    (fun a ↦ by
      rcases a with _ | v
      · exact @IsOpen.isLocallyClosed _ _ (AlgebraicGeometry.affineZariskiTopology ℂ Φ.Ray)
          (isOpen_affineZariski_compl_coxIrrelevantLocus Φ)
      · exact isLocallyClosed_affineZariski_rAmpleStratum Φ hproj hD v.1)
    (fun a b hab ↦ by
      have hH := hesselink_r_ample hproj hD
      rcases a with _ | v₁ <;> rcases b with _ | v₂
      · exact absurd rfl hab
      · exact hH.2.1 v₂.1 v₂.2
      · exact (hH.2.1 v₁.1 v₁.2).symm
      · exact hH.2.2.1 fun heq ↦ hab (congrArg some (Subtype.ext heq)))
    (by
      have hcov := (hesselink_r_ample hproj hD).1
      rw [← hcov]
      ext x
      simp only [Set.mem_iUnion, Option.exists, Option.elim_none, Option.elim_some,
        Set.mem_union, Subtype.exists])
    (fun a a' hne ↦ by
      have hH := hesselink_r_ample hproj hD
      rcases a with _ | v <;> rcases a' with _ | v'
      · obtain ⟨x, ⟨-, hx_not⟩, hx_ss⟩ := hne
        exact False.elim (hx_not hx_ss)
      · obtain ⟨x, ⟨hx_cl', -⟩, hx_ss⟩ := hne
        have hsub_cl : @closure (Φ.Ray → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ Φ.Ray)
            (rAmpleStratum Φ hproj D hD v'.1) ⊆ coxIrrelevantLocus Φ :=
          @closure_minimal _ (AlgebraicGeometry.affineZariskiTopology ℂ Φ.Ray) _ _
            (rAmpleStratum_subset_coxIrrelevantLocus Φ hproj D hD v'.1)
            (isClosed_affineZariski_coxIrrelevantLocus Φ)
        exact False.elim (hx_ss (hsub_cl hx_cl'))
      · trivial
      · exact hH.2.2.2.2.2 v.1 v'.1 hne)

@[simp]
theorem rAmpleHesselinkStratification_stratum_none (Φ : Fan i) (hproj : IsProjectiveToricFan Φ)
    (D : PicardReal Φ) (hD : D ∈ ampleCone Φ) :
    @Stratification.stratum (Φ.Ray → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ Φ.Ray) _
      (rAmpleHesselinkStratification Φ hproj D hD) none = (coxIrrelevantLocus Φ)ᶜ := by rfl

@[simp]
theorem rAmpleHesselinkStratification_stratum_some (Φ : Fan i) (hproj : IsProjectiveToricFan Φ)
    (D : PicardReal Φ) (hD : D ∈ ampleCone Φ) (v : rAmpleFinset Φ hproj D hD) :
    @Stratification.stratum (Φ.Ray → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ Φ.Ray) _
      (rAmpleHesselinkStratification Φ hproj D hD) (some v) =
      rAmpleStratum Φ hproj D hD v.1 := by rfl

@[simp]
theorem rAmpleHesselinkStratification_lt_apply (Φ : Fan i) (hproj : IsProjectiveToricFan Φ)
    (D : PicardReal Φ) (hD : D ∈ ampleCone Φ)
    (a b : Option (rAmpleFinset Φ hproj D hD)) :
    @Stratification.lt (Φ.Ray → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ Φ.Ray) _
      (rAmpleHesselinkStratification Φ hproj D hD) a b ↔
      rAmpleStrataLt Φ hproj D hD a b := by rfl

/-- Agreement of `picardRealFunctional Φ (picardToReal Φ p)` with `diagCharDual` of
`Φ.picardToClassGroupHom p`. -/
theorem picardRealFunctional_picardToReal (Φ : Fan i) (p : Φ.ToricPicardGroup) :
    picardRealFunctional Φ (picardToReal Φ p) =
      diagCharDual (isIntegralLattice_oneParamToEuclidean Φ) (Φ.picardToClassGroupHom p) := by
  let hΓ := isIntegralLattice_oneParamToEuclidean Φ
  let g := evalWeightHom (Φ.picardToClassGroupHom p)
  have h1 : picardRealFunctional Φ (picardToReal Φ p) = hΓ.realCharacter g :=
    hΓ.eq_realCharacter fun lam ↦ by
      rw [picardRealFunctional_apply, picardToReal_apply, picardToClassReal_tmul,
        classRealFunctional_tmul_oneParamToEuclidean, one_mul]; rfl
  have h2 : diagCharDual hΓ (Φ.picardToClassGroupHom p) = hΓ.realCharacter g :=
    hΓ.eq_realCharacter fun lam ↦ diagCharDual_apply hΓ (Φ.picardToClassGroupHom p) lam
  exact h1.trans h2.symm

/-- For an integral ample Picard class `p`, `rAmpleHesselinkStratification` is equivalent to
`diagHesselinkStratification` (`main.tex` line 988). -/
theorem rAmpleHesselinkStratification_equivalent_diag {Φ : Fan i}
    (hproj : IsProjectiveToricFan Φ) {p : Φ.ToricPicardGroup} (hp : IsAmplePicardClass Φ p) :
    @Stratification.Equivalent (Φ.Ray → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ Φ.Ray) _ _
      (rAmpleHesselinkStratification Φ hproj (picardToReal Φ p)
        ((isAmplePicardClass_iff_mem_ampleCone hproj p).mp hp))
      (diagHesselinkStratification (isIntegralLattice_oneParamToEuclidean Φ)
        (oneParamToEuclidean_inner_int Φ) Φ.coxRayWeight (Φ.picardToClassGroupHom p)) := by
  let iΓ := oneParamToEuclidean Φ
  let hΓ := isIntegralLattice_oneParamToEuclidean Φ
  let h_inner := oneParamToEuclidean_inner_int Φ
  let χ := Φ.picardToClassGroupHom p
  let D := picardToReal Φ p
  let hD : D ∈ ampleCone Φ := (isAmplePicardClass_iff_mem_ampleCone hproj p).mp hp
  have hf_eq : picardRealFunctional Φ D = diagCharDual hΓ χ :=
    picardRealFunctional_picardToReal Φ p
  have hbad : diagUnstableLocus Φ.coxRayWeight χ = coxIrrelevantLocus Φ :=
    bad_locus_ample hproj hp
  have hss : diagSemistableLocus Φ.coxRayWeight χ = (coxIrrelevantLocus Φ)ᶜ :=
    diagSemistableLocus_toric_eq hproj hp
  have hstr_eq (lam : diagStrataFinset hΓ h_inner Φ.coxRayWeight χ) :
      diagStratum hΓ h_inner Φ.coxRayWeight χ lam.1 =
        rAmpleStratum Φ hproj D hD (cocharMinimizerVec hΓ χ lam.1) := by
    rw [rAmpleStratum_eq_realFunctionalStratum Φ hproj hD, hf_eq,
      diagStratum_eq_realFunctionalStratum hΓ h_inner lam.2]
  have hmem_fin (lam : diagStrataFinset hΓ h_inner Φ.coxRayWeight χ) :
      cocharMinimizerVec hΓ χ lam.1 ∈ rAmpleFinset Φ hproj D hD := by
    rw [← rAmpleStratum_nonempty_iff_mem_rAmpleFinset, ← hstr_eq lam,
      diagStratum_nonempty_iff_mem_diagStrataFinset]
    exact lam.2
  let toR : diagStrataFinset hΓ h_inner Φ.coxRayWeight χ → rAmpleFinset Φ hproj D hD :=
    fun lam ↦ ⟨cocharMinimizerVec hΓ χ lam.1, hmem_fin lam⟩
  have htoR_inj : Function.Injective toR := by
    intro l₁ l₂ heq
    have hv_eq : cocharMinimizerVec hΓ χ l₁.1 = cocharMinimizerVec hΓ χ l₂.1 :=
      congrArg Subtype.val heq
    obtain ⟨x, hx⟩ := (diagStratum_nonempty_iff_mem_diagStrataFinset hΓ h_inner).mpr l₁.2
    have hx₂ : x ∈ diagStratum hΓ h_inner Φ.coxRayWeight χ l₂.1 := by
      rw [hstr_eq l₂, ← hv_eq, ← hstr_eq l₁]; exact hx
    rw [mem_diagStratum_iff] at hx hx₂
    exact Subtype.ext (hx.2.symm.trans hx₂.2)
  have htoR_surj : Function.Surjective toR := by
    intro v
    obtain ⟨x, hx⟩ := rAmpleStratum_nonempty_iff_mem_rAmpleFinset.mpr v.2
    have hx_us : x ∈ diagUnstableLocus Φ.coxRayWeight χ := hbad.symm ▸ hx.1
    let lam := diagWorstCochar hΓ h_inner Φ.coxRayWeight χ hx_us
    have hlam_mem : lam ∈ diagStrataFinset hΓ h_inner Φ.coxRayWeight χ :=
      (mem_diagStrataFinset_iff hΓ h_inner).mpr ⟨x, hx_us, rfl⟩
    have hx_diag : x ∈ diagStratum hΓ h_inner Φ.coxRayWeight χ lam :=
      (mem_diagStratum_iff hΓ h_inner).mpr ⟨hx_us, rfl⟩
    rw [hstr_eq ⟨lam, hlam_mem⟩, mem_rAmpleStratum_iff] at hx_diag
    refine ⟨⟨lam, hlam_mem⟩, Subtype.ext ?_⟩
    exact hx_diag.2.symm.trans hx.2
  let eFin : rAmpleFinset Φ hproj D hD ≃ diagStrataFinset hΓ h_inner Φ.coxRayWeight χ :=
    (Equiv.ofBijective toR ⟨htoR_inj, htoR_surj⟩).symm
  have heFin_val (v : rAmpleFinset Φ hproj D hD) :
      cocharMinimizerVec hΓ χ (eFin v).1 = v.1 :=
    congrArg Subtype.val ((Equiv.ofBijective toR ⟨htoR_inj, htoR_surj⟩).apply_symm_apply v)
  have hnorm_slope (lam : diagStrataFinset hΓ h_inner Φ.coxRayWeight χ) :
      ‖cocharMinimizerVec hΓ χ lam.1‖ = -diagSlope iΓ χ lam.1 := by
    obtain ⟨x₀, hx₀, hlam_eq⟩ := (mem_diagStrataFinset_iff hΓ h_inner).mp lam.2
    have hindiv : IsIndivisible lam.1 := hlam_eq ▸ diagWorstCochar_indivisible hΓ h_inner _ _ hx₀
    have hiΓ_ne : iΓ lam.1 ≠ 0 := by simpa using hΓ.injective.ne hindiv.1
    have hiΓ_pos : 0 < ‖iΓ lam.1‖ := norm_pos_iff.mpr hiΓ_ne
    have hslope_lt : diagSlope iΓ χ lam.1 < 0 := by
      rw [← hlam_eq, diagSlope_diagWorstCochar hΓ h_inner Φ.coxRayWeight χ hx₀]
      exact diagMinSlope_lt_zero hΓ Φ.coxRayWeight χ hx₀
    have hf_lt : diagCharDual hΓ χ (iΓ lam.1) < 0 := by
      have hdiv : diagCharDual hΓ χ (iΓ lam.1) / ‖iΓ lam.1‖ < 0 := by
        rwa [diagCharDual_div_norm_eq_diagSlope]
      exact (div_lt_iff₀ hiΓ_pos).mp hdiv |>.trans_eq (zero_mul _)
    have hc_pos : 0 < -diagCharDual hΓ χ (iΓ lam.1) / ‖iΓ lam.1‖ ^ 2 :=
      div_pos (neg_pos.mpr hf_lt) (sq_pos_of_pos hiΓ_pos)
    rw [cocharMinimizerVec_def, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos,
      ← diagCharDual_div_norm_eq_diagSlope hΓ χ lam.1]
    change -(diagCharDual hΓ χ (iΓ lam.1)) / ‖iΓ lam.1‖ ^ 2 * ‖iΓ lam.1‖ =
      -(diagCharDual hΓ χ (iΓ lam.1) / ‖iΓ lam.1‖)
    field_simp [hiΓ_pos.ne']
  refine ⟨eFin.optionCongr, fun o ↦ ?_, fun a a' ↦ ?_⟩
  · rcases o with _ | v
    · simp only [Equiv.optionCongr_apply, Option.map_none,
        diagHesselinkStratification_stratum_none, rAmpleHesselinkStratification_stratum_none]
      exact hss
    · simp only [Equiv.optionCongr_apply, Option.map_some,
        diagHesselinkStratification_stratum_some, rAmpleHesselinkStratification_stratum_some]
      exact (hstr_eq (eFin v)).trans (by rw [heFin_val v])
  · rcases a with _ | v <;> rcases a' with _ | v'
    · simp
    · simp
    · simp
    · simp only [Equiv.optionCongr_apply, Option.map_some,
        diagHesselinkStratification_lt_apply, rAmpleHesselinkStratification_lt_apply,
        diagStrataLt_some_some, rAmpleStrataLt_some_some]
      have h1 := hnorm_slope (eFin v)
      have h2 := hnorm_slope (eFin v')
      rw [heFin_val v] at h1
      rw [heFin_val v'] at h2
      constructor <;> intro h <;> linarith [h1, h2]

/-- **Definition 5.5 (`\label{R_ample_SIT_equivalence}`)**: Two `ℝ`-ample classes
`D₁, D₂ ∈ ampleCone Φ` are *SIT-equivalent* if they induce equivalent Zariski Hesselink
stratifications of `ℂ^{Φ(1)}`. -/
def AreRampleSITEquivalent (Φ : Fan i) (hproj : IsProjectiveToricFan Φ)
    {D₁ D₂ : PicardReal Φ} (hD₁ : D₁ ∈ ampleCone Φ) (hD₂ : D₂ ∈ ampleCone Φ) : Prop :=
  @Stratification.Equivalent (Φ.Ray → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ Φ.Ray) _ _
    (rAmpleHesselinkStratification Φ hproj D₁ hD₁)
    (rAmpleHesselinkStratification Φ hproj D₂ hD₂)

theorem areRampleSITEquivalent_def (Φ : Fan i) (hproj : IsProjectiveToricFan Φ)
    {D₁ D₂ : PicardReal Φ} (hD₁ : D₁ ∈ ampleCone Φ) (hD₂ : D₂ ∈ ampleCone Φ) :
    AreRampleSITEquivalent Φ hproj hD₁ hD₂ =
      @Stratification.Equivalent (Φ.Ray → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ Φ.Ray) _ _
        (rAmpleHesselinkStratification Φ hproj D₁ hD₁)
        (rAmpleHesselinkStratification Φ hproj D₂ hD₂) := by rfl

@[grind =]
theorem areRampleSITEquivalent_iff {Φ : Fan i} {hproj : IsProjectiveToricFan Φ}
    {D₁ D₂ : PicardReal Φ} {hD₁ : D₁ ∈ ampleCone Φ} {hD₂ : D₂ ∈ ampleCone Φ} :
    AreRampleSITEquivalent Φ hproj hD₁ hD₂ ↔
      @Stratification.Equivalent (Φ.Ray → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ Φ.Ray) _ _
        (rAmpleHesselinkStratification Φ hproj D₁ hD₁)
        (rAmpleHesselinkStratification Φ hproj D₂ hD₂) := by rfl

theorem areRampleSITEquivalent_refl (Φ : Fan i) (hproj : IsProjectiveToricFan Φ)
    {D : PicardReal Φ} (hD : D ∈ ampleCone Φ) :
    AreRampleSITEquivalent Φ hproj hD hD :=
  @Stratification.Equivalent.refl (Φ.Ray → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ Φ.Ray) _ _

theorem areRampleSITEquivalent_symm {Φ : Fan i} {hproj : IsProjectiveToricFan Φ}
    {D₁ D₂ : PicardReal Φ} {hD₁ : D₁ ∈ ampleCone Φ} {hD₂ : D₂ ∈ ampleCone Φ}
    (h : AreRampleSITEquivalent Φ hproj hD₁ hD₂) :
    AreRampleSITEquivalent Φ hproj hD₂ hD₁ :=
  @Stratification.Equivalent.symm (Φ.Ray → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ Φ.Ray)
    _ _ _ _ h

theorem areRampleSITEquivalent_trans {Φ : Fan i} {hproj : IsProjectiveToricFan Φ}
    {D₁ D₂ D₃ : PicardReal Φ} {hD₁ : D₁ ∈ ampleCone Φ} {hD₂ : D₂ ∈ ampleCone Φ}
    {hD₃ : D₃ ∈ ampleCone Φ} (h₁₂ : AreRampleSITEquivalent Φ hproj hD₁ hD₂)
    (h₂₃ : AreRampleSITEquivalent Φ hproj hD₂ hD₃) :
    AreRampleSITEquivalent Φ hproj hD₁ hD₃ :=
  @Stratification.Equivalent.trans (Φ.Ray → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ Φ.Ray)
    _ _ _ _ _ _ h₁₂ h₂₃

theorem areRampleSITEquivalent_picardToReal_iff_areSITEquivalent {Φ : Fan i}
    (hproj : IsProjectiveToricFan Φ) {p₁ p₂ : Φ.ToricPicardGroup}
    (hp₁ : IsAmplePicardClass Φ p₁) (hp₂ : IsAmplePicardClass Φ p₂) :
    AreRampleSITEquivalent Φ hproj
        ((isAmplePicardClass_iff_mem_ampleCone hproj p₁).mp hp₁)
        ((isAmplePicardClass_iff_mem_ampleCone hproj p₂).mp hp₂) ↔
      AreSITEquivalent (isIntegralLattice_oneParamToEuclidean Φ)
        (oneParamToEuclidean_inner_int Φ) Φ.coxRayWeight
        (Φ.picardToClassGroupHom p₁) (Φ.picardToClassGroupHom p₂) := by
  let _ : TopologicalSpace (Φ.Ray → ℂ) := AlgebraicGeometry.affineZariskiTopology ℂ Φ.Ray
  rw [areRampleSITEquivalent_iff, areSITEquivalent_def]
  have he₁ := rAmpleHesselinkStratification_equivalent_diag hproj hp₁
  have he₂ := rAmpleHesselinkStratification_equivalent_diag hproj hp₂
  exact ⟨fun h ↦ he₁.symm.trans (h.trans he₂), fun h ↦ he₁.trans (h.trans he₂.symm)⟩

end RAmpleStratification

/-! ### 5. Continuity of Worst Cocharacters and Instability Slopes (Prop. 5.6 & Cor. 5.7) -/

section ContinuityInAmpleCone

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- Totalized map `ξ_x : PicardReal Φ → OneParamEuclidean Φ` extending `D ↦ λ^D_x` on
`ampleCone Φ` (Proposition 5.6, `\label{decision_making}`). -/
noncomputable def rAmpleWorstCocharMap (Φ : Fan i) (hproj : IsProjectiveToricFan Φ)
    {x : Φ.Ray → ℂ} (hx : x ∈ coxIrrelevantLocus Φ) (D : PicardReal Φ) :
    OneParamEuclidean Φ := by
  classical
  exact if hD : D ∈ ampleCone Φ then rAmpleWorstCochar Φ hproj D hD hx else 0

theorem rAmpleWorstCocharMap_apply_of_mem {Φ : Fan i} (hproj : IsProjectiveToricFan Φ)
    {x : Φ.Ray → ℂ} (hx : x ∈ coxIrrelevantLocus Φ) {D : PicardReal Φ} (hD : D ∈ ampleCone Φ) :
    rAmpleWorstCocharMap Φ hproj hx D = rAmpleWorstCochar Φ hproj D hD hx := by
  classical simp [rAmpleWorstCocharMap, hD]

/-- Totalized map `ξ_S : PicardReal Φ → OneParamEuclidean Φ` extending `D ↦ λ^D_S` on
`ampleCone Φ`. -/
noncomputable def rAmpleStateWorstCocharMap (Φ : Fan i) (hproj : IsProjectiveToricFan Φ)
    {S : Finset Φ.Ray} (hS : S ∈ unstableStateFinset Φ) (D : PicardReal Φ) :
    OneParamEuclidean Φ := by
  classical
  exact if hD : D ∈ ampleCone Φ then rAmpleStateWorstCochar Φ hproj D hD hS else 0

theorem rAmpleStateWorstCocharMap_apply_of_mem {Φ : Fan i} (hproj : IsProjectiveToricFan Φ)
    {S : Finset Φ.Ray} (hS : S ∈ unstableStateFinset Φ) {D : PicardReal Φ}
    (hD : D ∈ ampleCone Φ) :
    rAmpleStateWorstCocharMap Φ hproj hS D = rAmpleStateWorstCochar Φ hproj D hD hS := by
  classical simp [rAmpleStateWorstCocharMap, hD]

theorem rAmpleWorstCocharMap_eq_rAmpleStateWorstCocharMap {Φ : Fan i}
    (hproj : IsProjectiveToricFan Φ) {x : Φ.Ray → ℂ} (hx : x ∈ coxIrrelevantLocus Φ)
    {S : Finset Φ.Ray} (hS : S ∈ unstableStateFinset Φ) (hSx : pointState x = S) :
    rAmpleWorstCocharMap Φ hproj hx = rAmpleStateWorstCocharMap Φ hproj hS := by
  classical
  ext D; dsimp only [rAmpleWorstCocharMap, rAmpleStateWorstCocharMap]
  split_ifs with hD
  · exact congrArg (fun v : OneParamEuclidean Φ ↦ v.1.ofLp _)
      (rAmpleWorstCochar_eq_rAmpleStateWorstCochar hproj hD hx hS hSx)
  · rfl

private theorem continuous_rAmpleProj (Φ : Fan i) (Z : Finset Φ.Ray) :
    Continuous (fun D : PicardReal Φ ↦
      -orthProj (toricStateSubspace Φ Z) (picardRieszDual Φ D)) := by
  let _ := IsModuleTopology.isTopologicalAddGroup ℝ (PicardReal Φ)
  have h1 : Continuous (picardRieszDual Φ) :=
    IsModuleTopology.continuous_of_linearMap (picardRieszDual Φ)
  exact ((orthProj (toricStateSubspace Φ Z)).continuous.comp h1).neg

private theorem continuous_picardRealFunctional_eval (Φ : Fan i) (u : OneParamEuclidean Φ) :
    Continuous (fun D : PicardReal Φ ↦ picardRealFunctional Φ D u) := by
  let _ := IsModuleTopology.isTopologicalAddGroup ℝ (PicardReal Φ)
  let L : PicardReal Φ →ₗ[ℝ] ℝ :=
    { toFun := fun D ↦ picardRealFunctional Φ D u
      map_add' := fun D₁ D₂ ↦ by simp
      map_smul' := fun r D ↦ by simp }
  exact IsModuleTopology.continuous_of_linearMap L

private theorem isClosed_rAmpleProjOptimalitySet (Φ : Fan i) (S Z : Finset Φ.Ray) :
    IsClosed {D : PicardReal Φ |
      let v := -orthProj (toricStateSubspace Φ Z) (picardRieszDual Φ D)
      v ∈ toricStateCone Φ S ∧
        ∀ u ∈ toricStateCone Φ S, -‖v‖ * ‖u‖ ≤ picardRealFunctional Φ D u} := by
  let v : PicardReal Φ → OneParamEuclidean Φ :=
    fun D ↦ -orthProj (toricStateSubspace Φ Z) (picardRieszDual Φ D)
  have hv_cont : Continuous v := continuous_rAmpleProj Φ Z
  have h1 : IsClosed {D : PicardReal Φ | v D ∈ toricStateCone Φ S} :=
    (PointedCone.FG.isClosed (fg_toricStateCone Φ S)).preimage hv_cont
  have h2 : IsClosed {D : PicardReal Φ |
      ∀ u ∈ toricStateCone Φ S, -‖v D‖ * ‖u‖ ≤ picardRealFunctional Φ D u} := by
    rw [show {D : PicardReal Φ |
        ∀ u ∈ toricStateCone Φ S, -‖v D‖ * ‖u‖ ≤ picardRealFunctional Φ D u} =
        ⋂ (u : toricStateCone Φ S), {D : PicardReal Φ |
          -‖v D‖ * ‖u.1‖ ≤ picardRealFunctional Φ D u.1} by ext D; simp]
    refine isClosed_iInter fun u ↦ isClosed_le ?_ (continuous_picardRealFunctional_eval Φ u.1)
    exact ((hv_cont.norm.neg).mul continuous_const)
  exact h1.inter h2

private theorem mem_rAmpleProjOptimalitySet_iff {Φ : Fan i} (hproj : IsProjectiveToricFan Φ)
    {S : Finset Φ.Ray} (hS : S ∈ unstableStateFinset Φ) (Z : Finset Φ.Ray)
    {D : PicardReal Φ} (hD : D ∈ ampleCone Φ) :
    (-orthProj (toricStateSubspace Φ Z) (picardRieszDual Φ D) ∈ toricStateCone Φ S ∧
        ∀ u ∈ toricStateCone Φ S,
          -‖-orthProj (toricStateSubspace Φ Z) (picardRieszDual Φ D)‖ * ‖u‖ ≤
            picardRealFunctional Φ D u) ↔
      -orthProj (toricStateSubspace Φ Z) (picardRieszDual Φ D) =
        rAmpleStateWorstCochar Φ hproj D hD hS := by
  let f := picardRealFunctional Φ D
  let σ := toricStateCone Φ S
  let hσ := fg_toricStateCone Φ S
  let hf := exists_neg_toricStateCone_of_mem_unstableStateFinset hproj hD hS
  let v := -orthProj (toricStateSubspace Φ Z) (picardRieszDual Φ D)
  have hfv : f v = -‖v‖ ^ 2 := by
    change picardRealFunctional Φ D (-orthProj (toricStateSubspace Φ Z) (picardRieszDual Φ D)) = _
    rw [map_neg, ← inner_picardRieszDual_right, real_inner_comm, inner_orthProj_self_right,
      norm_neg]
  constructor
  · rintro ⟨hvσ, hmin⟩
    have hv_ne : v ≠ 0 := by
      intro hv0
      obtain ⟨u, huσ, hfu⟩ := hf
      have h0 : -‖v‖ * ‖u‖ ≤ f u := hmin u huσ
      rw [hv0, norm_zero, neg_zero, zero_mul] at h0
      linarith
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    have hfv_div : f v / ‖v‖ = -‖v‖ := by rw [hfv, sq]; field_simp [hv_pos.ne']
    have hnorm_le : ∀ u ∈ (σ : Set (OneParamEuclidean Φ)) \ {0}, f v / ‖v‖ ≤ f u / ‖u‖ :=
      fun u hu ↦ by
        rw [hfv_div]
        have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu.2
        exact (le_div_iff₀ hu_pos).mpr (hmin u hu.1)
    have hcm := neg_norm_coneMinimizer_le_div_norm hσ hf hvσ hv_ne
    have hcm_mem := coneMinimizer_mem_cone f σ hσ hf
    have hcm_ne := coneMinimizer_ne_zero f σ hσ hf
    have hcm_sq : f (coneMinimizer f σ hσ hf) = -‖coneMinimizer f σ hσ hf‖ ^ 2 :=
      (mem_cone_and_apply_eq_neg_norm_sq_of_mem_coneMinCandidates
        (coneMinimizer_mem_candidates f σ hσ hf)).2
    have hcm_pos : 0 < ‖coneMinimizer f σ hσ hf‖ := norm_pos_iff.mpr hcm_ne
    have hcm_div : f (coneMinimizer f σ hσ hf) / ‖coneMinimizer f σ hσ hf‖ =
        -‖coneMinimizer f σ hσ hf‖ := by
      rw [hcm_sq, sq]; field_simp [hcm_pos.ne']
    have hle1 : -‖coneMinimizer f σ hσ hf‖ ≤ -‖v‖ := by
      rw [← hfv_div]; exact hcm.1
    have hle2 : -‖v‖ ≤ -‖coneMinimizer f σ hσ hf‖ := by
      rw [← hfv_div, ← hcm_div]; exact hnorm_le _ ⟨hcm_mem, hcm_ne⟩
    have hdiv_eq : f v / ‖v‖ = -‖coneMinimizer f σ hσ hf‖ := by linarith [hfv_div]
    obtain ⟨c, hc_pos, hc_eq⟩ := hcm.2.mp hdiv_eq
    have hc_eq' : v = c • coneMinimizer f σ hσ hf := hc_eq
    have hnorm_c : ‖v‖ = c * ‖coneMinimizer f σ hσ hf‖ := by
      rw [hc_eq', norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos]
    have hc1 : c = 1 := by nlinarith [hle1, hle2, hnorm_c, hcm_pos]
    change v = coneMinimizer f σ hσ hf
    rw [hc_eq', hc1, one_smul]
  · intro hv_eq
    refine ⟨hv_eq.symm ▸ coneMinimizer_mem_cone f σ hσ hf, fun u hu ↦ ?_⟩
    rw [hv_eq]
    by_cases hu0 : u = 0
    · subst hu0; simp
    · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      exact (le_div_iff₀ hu_pos).mp (neg_norm_coneMinimizer_le_div_norm hσ hf hu hu0).1

/-- **Proposition 5.6 (`\label{decision_making}`) — state version**: for any projective toric fan
`Φ` and any unstable state `S ∈ unstableStateFinset Φ`, the assignment `D ↦ λ^D_S` is
continuous on `ampleCone Φ`. -/
theorem decision_making_state {Φ : Fan i} (hproj : IsProjectiveToricFan Φ)
    {S : Finset Φ.Ray} (hS : S ∈ unstableStateFinset Φ) :
    ContinuousOn (rAmpleStateWorstCocharMap Φ hproj hS) (ampleCone Φ) := by
  classical
  rw [continuousOn_iff_continuous_domRestrict]
  let g : (ampleCone Φ) → OneParamEuclidean Φ :=
    (ampleCone Φ).domRestrict (rAmpleStateWorstCocharMap Φ hproj hS)
  let C : S.powerset → Set (ampleCone Φ) := fun Z ↦ Subtype.val ⁻¹'
    {D : PicardReal Φ |
      let v := -orthProj (toricStateSubspace Φ Z.1) (picardRieszDual Φ D)
      v ∈ toricStateCone Φ S ∧
        ∀ u ∈ toricStateCone Φ S, -‖v‖ * ‖u‖ ≤ picardRealFunctional Φ D u}
  have hC_closed : ∀ Z : S.powerset, IsClosed (C Z) := fun Z ↦
    (isClosed_rAmpleProjOptimalitySet Φ S Z.1).preimage continuous_subtype_val
  have hC_cov : (⋃ Z : S.powerset, C Z) = Set.univ := by
    ext ⟨D, hD⟩
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hcand := rAmpleStateWorstCochar_mem_toricCandidateFinset hproj hD hS
    obtain ⟨Z, hZS, hZ_eq, -⟩ := mem_toricCandidateFinset_iff.mp hcand
    refine ⟨⟨Z, Finset.mem_powerset.mpr hZS⟩, ?_⟩
    exact (mem_rAmpleProjOptimalitySet_iff hproj hS Z hD).mpr hZ_eq
  have hC_cont : ∀ Z : S.powerset, ContinuousOn g (C Z) := fun Z ↦ by
    have hcont_proj : Continuous (fun d : ampleCone Φ ↦
        -orthProj (toricStateSubspace Φ Z.1) (picardRieszDual Φ d.1)) :=
      (continuous_rAmpleProj Φ Z.1).comp continuous_subtype_val
    refine hcont_proj.continuousOn.congr fun d hd ↦ ?_
    change rAmpleStateWorstCocharMap Φ hproj hS d.1 = _
    rw [rAmpleStateWorstCocharMap_apply_of_mem hproj hS d.2]
    exact ((mem_rAmpleProjOptimalitySet_iff hproj hS Z.1 d.2).mp hd).symm
  change Continuous g
  rw [continuous_iff_isClosed]
  intro s hs
  have hpre : g ⁻¹' s = ⋃ Z : S.powerset, (C Z ∩ g ⁻¹' s) := by
    ext d; constructor
    · intro hd
      have hd' : d ∈ ⋃ Z : S.powerset, C Z := hC_cov ▸ Set.mem_univ d
      obtain ⟨Z, hZ⟩ := Set.mem_iUnion.mp hd'
      exact Set.mem_iUnion.mpr ⟨Z, hZ, hd⟩
    · rintro h; obtain ⟨Z, -, hd⟩ := Set.mem_iUnion.mp h; exact hd
  rw [hpre]
  refine isClosed_iUnion_of_finite fun Z ↦ ?_
  have hrel : IsClosed ((C Z).domRestrict g ⁻¹' s) :=
    hs.preimage ((continuousOn_iff_continuous_domRestrict).mp (hC_cont Z))
  have himg : Subtype.val '' ((C Z).domRestrict g ⁻¹' s) = C Z ∩ g ⁻¹' s := by
    ext d
    refine ⟨?_, fun ⟨hdC, hds⟩ ↦ ⟨⟨d, hdC⟩, hds, rfl⟩⟩
    rintro ⟨⟨d', hdC⟩, hds, rfl⟩
    exact ⟨hdC, hds⟩
  rw [← himg]
  exact (hC_closed Z).isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.mp hrel

/-- **Proposition 5.6 (`\label{decision_making}`)**: for any projective toric fan `Φ` and any
`x ∈ coxIrrelevantLocus Φ`, the assignment `ξ_x : D ↦ λ^D_x` (`rAmpleWorstCocharMap Φ hproj hx`)
is continuous on `ampleCone Φ`. -/
theorem decision_making {Φ : Fan i} (hproj : IsProjectiveToricFan Φ) {x : Φ.Ray → ℂ}
    (hx : x ∈ coxIrrelevantLocus Φ) :
    ContinuousOn (rAmpleWorstCocharMap Φ hproj hx) (ampleCone Φ) := by
  have hS : pointState x ∈ unstableStateFinset Φ :=
    mem_coxIrrelevantLocus_iff_pointState_mem.mp hx
  rw [rAmpleWorstCocharMap_eq_rAmpleStateWorstCocharMap hproj hx hS rfl]
  exact decision_making_state hproj hS

/-- **Corollary 5.7 (`\label{order_is_continuous}`)**: for any projective toric fan `Φ` and any
`x ∈ coxIrrelevantLocus Φ`, the minimal instability slope `D ↦ rAmpleMinSlope Φ D x` is
strictly negative on `ampleCone Φ` and continuous on `ampleCone Φ`. -/
theorem order_is_continuous {Φ : Fan i} (hproj : IsProjectiveToricFan Φ) {x : Φ.Ray → ℂ}
    (hx : x ∈ coxIrrelevantLocus Φ) :
    (∀ D ∈ ampleCone Φ, rAmpleMinSlope Φ D x < 0) ∧
      ContinuousOn (fun D : PicardReal Φ ↦ rAmpleMinSlope Φ D x) (ampleCone Φ) := by
  refine ⟨fun D hD ↦ rAmpleMinSlope_lt_zero hproj hD hx, ?_⟩
  have hcont : ContinuousOn (fun D : PicardReal Φ ↦ -‖rAmpleWorstCocharMap Φ hproj hx D‖)
      (ampleCone Φ) :=
    (decision_making hproj hx).norm.neg
  refine hcont.congr fun D hD ↦ ?_
  dsimp only
  rw [rAmpleMinSlope_eq_neg_norm_rAmpleWorstCochar hproj hD hx,
    rAmpleWorstCocharMap_apply_of_mem hproj hx hD]

end ContinuityInAmpleCone

end Papers.arxiv_2102_02686
