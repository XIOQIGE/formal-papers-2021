module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Leonardo Solanilla, Erick S. Barreto, and
Viviana Morales, "A Brief Account of Klein's Icosahedral Extensions", arXiv:2102.01019 (v1),
https://arxiv.org/abs/2102.01019. Original paper copyright (c) 2021 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Papers.arxiv_2102_01019.IcosahedralInvariants
public import Papers.arxiv_2102_01019.TschirnhausReduction

import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.FieldTheory.GaloisGroups.Certificate.Alternating

/-!
# Klein's Icosahedral Theorem for Alternating-Five Quintic Extensions

This module formalizes **Klein's Theorem** (Theorem 1, `main.tex`, lines 60–62) and its algebraic
proof via Tschirnhaus transformations, Heymann's resolvents, and Klein's icosahedral invariants
(Section 3, `main.tex`, lines 336–342) from Leonardo Solanilla, Erick S. Barreto, and Viviana
Morales, *"A Brief Account of Klein's Icosahedral Extensions"*, `arXiv:2102.01019v1`
(`https://arxiv.org/abs/2102.01019`).

## Main declarations

* `icosahedralH₁_ne_zero_of_icosahedralF₁_eq_zero` and `exists_icosahedralQ_eq`:
  coprimality of the inhomogeneous icosahedral forms $f_1, H_1$ in characteristic zero and
  existence of solutions $Y \in \Omega$ to $q(Y) = J$ for every nonzero $J$ in an algebraically
  closed field $\Omega$ of characteristic zero.
* `isIntegral_of_icosahedralQ_eq` and `adjoin_icosahedral_finrank_le_sixty`:
  integrality and the degree bound $[K(Y) : K] \le 60$ for any solution $Y$ of $q(Y) = J$ over a
  characteristic-zero base field $K$ when $J \in K^\times$.
* `klein_icosahedral_theorem_of_principalQuintic`,
  `klein_icosahedral_theorem_of_depressedQuintic`, and
  `klein_icosahedral_theorem_of_generalQuintic`: Klein's theorem for splitting fields of principal,
  depressed, and general quintics with Galois group $A_5$.
* `klein_icosahedral_theorem_algClosed` and
  `klein_icosahedral_theorem_quadratic_extension_algClosed`: Klein's theorem for an arbitrary Galois
  extension $L / K$ inside an algebraically closed field $\Omega$ of characteristic zero with
  $\mathrm{Gal}(L / K) \simeq A_5$, both under the single quadratic Tschirnhaus radicand hypothesis
  on $K$ and unconditionally after adjoining at most one square root $\delta$.
* `klein_icosahedral_theorem_subfield_complex` and
  `klein_icosahedral_theorem_subfield_complex_quadratic_extension`: statements of Theorem 1
  (`main.tex`, lines 60–62) for subfields $K \le L \le \mathbb{C}$, both with the single radicand
  hypothesis and unconditionally after adjoining a quadratic element $\delta$.
* `klein_icosahedral_theorem_subfield_complex_nonvacuous`: explicit non-vacuity witness inside
  $\mathbb{C}$ built from $\mathbb{Q}(\zeta_5)$ and the $A_5$-quintic $X^5 + 20 X - 16$.

## Source correspondence

* Section 1, Theorem 1 (`main.tex`, lines 60–62): `klein_icosahedral_theorem_algClosed`,
  `klein_icosahedral_theorem_quadratic_extension_algClosed`,
  `klein_icosahedral_theorem_subfield_complex`, and
  `klein_icosahedral_theorem_subfield_complex_quadratic_extension`.
* Section 2, *The isomorphism $\mathbb{P}^1 \simeq \mathbb{P}^1/\mathcal{I}$* (`main.tex`, lines
  94–99): `exists_icosahedralQ_eq` and `adjoin_icosahedral_finrank_le_sixty`.
* Section 3, *The second form of the solution* (`main.tex`, lines 336–342):
  `klein_icosahedral_theorem_of_principalQuintic`,
  `klein_icosahedral_theorem_of_depressedQuintic`, and
  `klein_icosahedral_theorem_of_generalQuintic`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_01019

open Polynomial IntermediateField

/-! ### 1. Solvability and Degree Bound of the Icosahedral Equation -/

section IcosahedralEquationBounds

/-- Over a field `F` of characteristic zero, the inhomogeneous icosahedral forms $f_1(Y)$ and
$H_1(Y)$ have no common roots: if $f_1(Y) = 0$, then $H_1(Y) \neq 0$. -/
theorem icosahedralH₁_ne_zero_of_icosahedralF₁_eq_zero {F : Type*} [Field F] [CharZero F] {Y : F}
    (hf : icosahedralF₁ Y = 0) : icosahedralH₁ Y ≠ 0 := by
  rw [icosahedralF₁_eq, mul_eq_zero] at hf
  rcases hf with rfl | h10
  · rw [icosahedralH₁_zero]
    exact neg_ne_zero.mpr one_ne_zero
  · have hY0 : Y ≠ 0 := fun h0 ↦ by
      rw [h0, zero_pow (by decide : 10 ≠ 0), zero_pow (by decide : 5 ≠ 0)] at h10
      norm_num at h10
    have hH_eq : icosahedralH₁ Y = -3125 * Y ^ 10 := by
      rw [icosahedralH₁_eq]
      linear_combination (-Y ^ 10 + 239 * Y ^ 5 + 1) * h10
    rw [hH_eq]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 10 hY0)

/-- **Solvability of the icosahedral equation.** Over any algebraically closed field `Ω` of
characteristic zero, for every nonzero `J : Ω`, there exists `Y : Ω` satisfying
`icosahedralQ Y = J`. -/
theorem exists_icosahedralQ_eq {Ω : Type*} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] {J : Ω}
    (hJ : J ≠ 0) : ∃ Y : Ω, icosahedralQ Y = J := by
  have hdeg : (icosahedralPoly J).degree ≠ 0 := by
    rw [degree_eq_natDegree (icosahedralPoly_ne_zero J), natDegree_icosahedralPoly]
    decide
  obtain ⟨Y, hY⟩ := IsAlgClosed.exists_root (icosahedralPoly J) hdeg
  rw [IsRoot.def] at hY
  have hf_ne : icosahedralF₁ Y ≠ 0 := fun hf0 ↦ by
    have hH0 : icosahedralH₁ Y = 0 := by
      rw [eval_icosahedralPoly, hf0, zero_pow (by decide : 5 ≠ 0), mul_zero, sub_zero] at hY
      exact eq_zero_of_pow_eq_zero hY
    exact icosahedralH₁_ne_zero_of_icosahedralF₁_eq_zero hf0 hH0
  exact ⟨Y, (icosahedralQ_eq_iff_of_ne_zero hJ).mpr ⟨hf_ne, hY⟩⟩

private lemma icosahedralPoly_eq {R : Type*} [CommRing R] [IsDomain R] [CharZero R] (J : R) :
    icosahedralPoly J =
      (icosahedralH₁ (X : R[X])) ^ 3 - C (1728 * J) * (icosahedralF₁ (X : R[X])) ^ 5 := by
  apply Polynomial.funext
  intro z
  rw [eval_icosahedralPoly]
  simp [icosahedralH₁_def, icosahedralF₁_def, icosahedralH_def, icosahedralF_def]

@[simp] theorem map_icosahedralPoly {R S : Type*} [CommRing R] [IsDomain R] [CharZero R]
    [CommRing S] [IsDomain S] [CharZero S] (φ : R →+* S) (J : R) :
    (icosahedralPoly J).map φ = icosahedralPoly (φ J) := by
  rw [icosahedralPoly_eq J, icosahedralPoly_eq (φ J)]
  simp [icosahedralH₁_def, icosahedralF₁_def, icosahedralH_def, icosahedralF_def, map_ofNat]

/-- Any solution `Y : Ω` of `icosahedralQ Y = algebraMap K Ω J` with `J : K` nonzero over a
characteristic-zero field `K` is integral over `K`. -/
theorem isIntegral_of_icosahedralQ_eq {K Ω : Type*} [Field K] [CharZero K] [Field Ω] [Algebra K Ω]
    {J : K} (hJ : J ≠ 0) {Y : Ω} (hY : icosahedralQ Y = algebraMap K Ω J) :
    IsIntegral K Y := by
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have hJΩ : algebraMap K Ω J ≠ 0 := (map_ne_zero (algebraMap K Ω)).mpr hJ
  have hev : (icosahedralPoly (algebraMap K Ω J)).eval Y = 0 :=
    ((icosahedralQ_eq_iff_of_ne_zero hJΩ).mp hY).2
  have haev : aeval Y (icosahedralPoly J) = 0 := by
    rw [← eval_map_algebraMap, map_icosahedralPoly]
    exact hev
  exact isAlgebraic_iff_isIntegral.mp ⟨icosahedralPoly J, icosahedralPoly_ne_zero J, haev⟩

/-- **Upper degree bound for icosahedral extensions.** If `K` has characteristic zero, `J : K` is
nonzero, and `Y : Ω` satisfies `icosahedralQ Y = algebraMap K Ω J`, then `[K⟮Y⟯ : K] ≤ 60`. -/
theorem adjoin_icosahedral_finrank_le_sixty {K Ω : Type*} [Field K] [CharZero K] [Field Ω]
    [Algebra K Ω] {J : K} (hJ : J ≠ 0) {Y : Ω} (hY : icosahedralQ Y = algebraMap K Ω J) :
    Module.finrank K K⟮Y⟯ ≤ 60 := by
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have hJΩ : algebraMap K Ω J ≠ 0 := (map_ne_zero (algebraMap K Ω)).mpr hJ
  have hev : (icosahedralPoly (algebraMap K Ω J)).eval Y = 0 :=
    ((icosahedralQ_eq_iff_of_ne_zero hJΩ).mp hY).2
  have haev : aeval Y (icosahedralPoly J) = 0 := by
    rw [← eval_map_algebraMap, map_icosahedralPoly]
    exact hev
  have hint : IsIntegral K Y := isIntegral_of_icosahedralQ_eq hJ hY
  rw [IntermediateField.adjoin.finrank hint]
  exact (natDegree_le_of_dvd (minpoly.dvd K Y haev) (icosahedralPoly_ne_zero J)).trans
    (natDegree_icosahedralPoly_le J)

end IcosahedralEquationBounds

/-! ### 2. Klein's Theorem for Principal, Depressed, and General Quintics -/

section KleinTheoremQuintics

private lemma cyclotomic_five_of_isPrimitiveRoot {K : Type*} [Field K] {ζ : K}
    (hζ : IsPrimitiveRoot ζ 5) : ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0 := by
  have hsum : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0 := by
    simpa [Finset.sum_range_succ, add_assoc] using hζ.geom_sum_eq_zero (by decide : 1 < 5)
  linear_combination hsum

private theorem exists_heymann_param_of_principalQuintic_beta_ne_zero {K Ω : Type*} [Field K]
    [CharZero K] [Field Ω] [IsAlgClosed Ω] [Algebra K Ω]
    (hζ : ∃ ζ : K, IsPrimitiveRoot ζ 5) (L : IntermediateField K Ω) [IsGalois K L]
    (hgal : Nonempty (Gal(L/K) ≃* alternatingGroup (Fin 5)))
    {α β γ : K} (hβ : β ≠ 0) (hirr : Irreducible (principalQuintic α β γ))
    [IsSplittingField K L (principalQuintic α β γ)] :
    ∃ J : K, J ≠ 0 ∧ J ≠ 1 ∧
      (∃ Y : Ω, icosahedralQ Y = algebraMap K Ω J) ∧
      ∀ Y : Ω, icosahedralQ Y = algebraMap K Ω J → K⟮Y⟯ = L := by
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  obtain ⟨ζ, hζ5⟩ := hζ
  have hζ_cyc : ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0 := cyclotomic_five_of_isPrimitiveRoot hζ5
  have hsp_raw : IsSplittingField K L (X ^ 5 + C (5 * α) * X ^ 2 + C (5 * β) * X + C γ) := by
    rw [← principalQuintic_def]
    infer_instance
  have hA : α ^ 4 + α * β * γ - β ^ 3 ≠ 0 :=
    euler_exclusion_of_isSplittingField_alternatingFive (L := L) hζ5 hgal
  have hdiscr_sq : IsSquare (principalQuintic α β γ).discr :=
    isSquare_discr_of_isSplittingField_alternatingFive (natDegree_principalQuintic α β γ) hgal
  rw [discr_principalQuintic, principalQuinticDiscr_def] at hdiscr_sq
  have hcore_sq : IsSquare (principalQuinticDiscrCore α β γ) :=
    (isSquare_3125_mul_iff_of_isPrimitiveRoot_five hζ5 _).mp hdiscr_sq
  obtain ⟨r, hqua, hr_ne, hD_ne, hsr_ne, hJ_ne0, hJ_ne1, _⟩ :=
    exists_heymann_valid_root hirr hβ hA hcore_sq
  have hsr_sub : ((γ - 12 * α * r) / (6 * β)) ^ 2 - r ≠ 0 := sub_ne_zero.mpr hsr_ne
  have hJ1_sub : heymannJ α β γ r ((γ - 12 * α * r) / (6 * β)) - 1 ≠ 0 := sub_ne_zero.mpr hJ_ne1
  set s : K := (γ - 12 * α * r) / (6 * β)
  set J : K := heymannJ α β γ r s
  refine ⟨J, hJ_ne0, hJ_ne1,
    exists_icosahedralQ_eq ((map_ne_zero (algebraMap K Ω)).mpr hJ_ne0), fun Y hY ↦ ?_⟩
  set M : IntermediateField K Ω := K⟮Y⟯
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap K M).injective
  let φ : K →+* M := algebraMap K M
  let Y_M : M := ⟨Y, IntermediateField.mem_adjoin_simple_self K Y⟩
  have hY_val : (algebraMap M Ω) Y_M = Y := rfl
  have hY_M : icosahedralQ Y_M =
      heymannJ (φ α) (φ β) (φ γ) (φ r) ((φ γ - 12 * φ α * φ r) / (6 * φ β)) := by
    apply (algebraMap M Ω).injective
    have hcomp : ∀ x : K, (algebraMap M Ω) (φ x) = algebraMap K Ω x := fun x ↦ by
      rw [← RingHom.comp_apply, IsScalarTower.algebraMap_eq K M Ω]
    rw [map_icosahedralQ, hY_val, hY]
    dsimp only [J, s]
    rw [heymannJ_def, heymannJ_def]
    simp only [map_div₀, map_sub, map_mul, map_pow, map_ofNat, hcomp]
  have hζ_M : φ ζ ^ 4 + φ ζ ^ 3 + φ ζ ^ 2 + φ ζ + 1 = 0 := by
    simpa [map_ofNat] using congr_arg φ hζ_cyc
  have hqua_M : (φ α ^ 4 + φ α * φ β * φ γ - φ β ^ 3) * (12 * φ r) ^ 2 -
      (2 * φ α ^ 3 * φ γ + 11 * φ α ^ 2 * φ β ^ 2 + φ β * φ γ ^ 2) * (12 * φ r) +
      (φ α * φ γ - 8 * φ β ^ 2) ^ 2 = 0 := by
    simpa [map_ofNat] using congr_arg φ hqua
  have hβ_M : φ β ≠ 0 := (map_ne_zero φ).mpr hβ
  have hr_M : φ r ≠ 0 := (map_ne_zero φ).mpr hr_ne
  have hD_M : 12 * (φ α * φ γ - φ β ^ 2) * φ r - φ γ ^ 2 ≠ 0 := by
    simpa [map_ofNat] using (map_ne_zero φ).mpr hD_ne
  have hφs : φ s = (φ γ - 12 * φ α * φ r) / (6 * φ β) := by
    simp only [s, map_div₀, map_sub, map_mul, map_ofNat]
  have hsr_M : ((φ γ - 12 * φ α * φ r) / (6 * φ β)) ^ 2 ≠ φ r := by
    have h : φ (s ^ 2 - r) ≠ 0 := (map_ne_zero φ).mpr hsr_sub
    rwa [map_sub, map_pow, hφs, sub_ne_zero] at h
  have hJ1_M : heymannJ (φ α) (φ β) (φ γ) (φ r) ((φ γ - 12 * φ α * φ r) / (6 * φ β)) ≠ 1 := by
    have h : φ (J - 1) ≠ 0 := (map_ne_zero φ).mpr hJ1_sub
    rw [map_sub, map_one, sub_ne_zero] at h
    dsimp only [J] at h
    rw [heymannJ_def] at h ⊢
    simpa only [map_div₀, map_sub, map_mul, map_pow, map_ofNat, hφs] using h
  obtain ⟨_, _, _, hprod_M⟩ :=
    prod_X_sub_C_icosahedralRootFormula hζ_M hqua_M hβ_M hr_M hD_M hsr_M hJ1_M hY_M
  set s_M : M := (φ γ - 12 * φ α * φ r) / (6 * φ β)
  set κ_M : M := heymannKappa (φ α) (φ β) (φ r) s_M
  set wrwf_M : M := -icosahedralT₁ Y_M / (24 * κ_M * icosahedralF₁ Y_M ^ 2)
  let y_Ω : Fin 5 → Ω := fun ν ↦ (algebraMap M Ω) (icosahedralRootFormula s_M wrwf_M Y_M (φ ζ) ν)
  have hprod_Ω : ∏ ν : Fin 5, (X - C (y_Ω ν)) =
      (principalQuintic α β γ).map (algebraMap K Ω) := by
    have hmap := congr_arg (Polynomial.map (algebraMap M Ω)) hprod_M
    rw [Polynomial.map_prod, map_principalQuintic] at hmap
    have hcomp : ∀ x : K, (algebraMap M Ω) (φ x) = algebraMap K Ω x := fun x ↦ by
      rw [← RingHom.comp_apply, IsScalarTower.algebraMap_eq K M Ω]
    simp only [Polynomial.map_sub, map_X, map_C, hcomp] at hmap
    simpa [y_Ω, map_principalQuintic] using hmap
  have hroots_mem : (principalQuintic α β γ).rootSet Ω ⊆ (M : Set Ω) := by
    intro x hx
    have hev : ((principalQuintic α β γ).map (algebraMap K Ω)).eval x = 0 := by
      rw [eval_map_algebraMap]
      exact (mem_rootSet.mp hx).2
    rw [← hprod_Ω, eval_prod, Finset.prod_eq_zero_iff] at hev
    obtain ⟨ν, -, hν⟩ := hev
    rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hν
    rw [hν]
    exact (icosahedralRootFormula s_M wrwf_M Y_M (φ ζ) ν).2
  have hLM : L ≤ M := by
    have htop : IntermediateField.adjoin K ((principalQuintic α β γ).rootSet L) = ⊤ :=
      IntermediateField.adjoin_eq_top_iff.mpr
        (IsSplittingField.adjoin_rootSet L (principalQuintic α β γ))
    have hmapL : IntermediateField.map L.val
        (IntermediateField.adjoin K ((principalQuintic α β γ).rootSet L)) = L := by
      rw [htop, ← AlgHom.fieldRange_eq_map, IntermediateField.fieldRange_val]
    rw [← hmapL, IntermediateField.adjoin_map]
    refine IntermediateField.adjoin_le_iff.mpr (Set.image_subset_iff.mpr fun x hx ↦ ?_)
    exact hroots_mem (rootSet_mapsTo L.val hx)
  have hintY : IsIntegral K Y := isIntegral_of_icosahedralQ_eq hJ_ne0 hY
  have : FiniteDimensional K M := IntermediateField.adjoin.finiteDimensional hintY
  have : FiniteDimensional K L := IsSplittingField.finiteDimensional L (principalQuintic α β γ)
  have hfinL : Module.finrank K L = 60 := by
    obtain ⟨e⟩ := hgal
    rw [← IsGalois.card_aut_eq_finrank, Nat.card_congr e.toEquiv, nat_card_alternatingGroup]
    norm_num
  have hfinM : Module.finrank K M ≤ 60 := adjoin_icosahedral_finrank_le_sixty hJ_ne0 hY
  exact (IntermediateField.eq_of_le_of_finrank_le hLM (by omega)).symm

/-- **Klein's theorem for principal quintics.** Let `K` be a characteristic-zero field containing
a primitive fifth root of unity, and let `L / K` inside an algebraically closed field `Ω` be a
Galois splitting field of `principalQuintic α β γ` with `Gal(L / K) ≃* A₅`. Then there exists
`J : K` (`J ≠ 0`, `J ≠ 1`) such that the icosahedral equation `q(Y) = J` is solvable in `Ω` and
every solution `Y : Ω` generates `L` over `K`. -/
theorem klein_icosahedral_theorem_of_principalQuintic {K Ω : Type*} [Field K] [CharZero K]
    [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] (hζ : ∃ ζ : K, IsPrimitiveRoot ζ 5)
    (L : IntermediateField K Ω) [IsGalois K L]
    (hgal : Nonempty (Gal(L/K) ≃* alternatingGroup (Fin 5)))
    {α β γ : K} [IsSplittingField K L (principalQuintic α β γ)] :
    ∃ J : K, J ≠ 0 ∧ J ≠ 1 ∧
      (∃ Y : Ω, icosahedralQ Y = algebraMap K Ω J) ∧
      ∀ Y : Ω, icosahedralQ Y = algebraMap K Ω J → K⟮Y⟯ = L := by
  have hsp_dep : IsSplittingField K L
      (X ^ 5 + C (0 : K) * X ^ 3 + C (5 * α) * X ^ 2 + C (5 * β) * X + C γ) := by
    have heq : (X ^ 5 + C (0 : K) * X ^ 3 + C (5 * α) * X ^ 2 + C (5 * β) * X + C γ : K[X]) =
        principalQuintic α β γ := by
      rw [principalQuintic_def]
      simp
    rw [heq]
    infer_instance
  obtain ⟨α', β', γ', hβ', hirr', hsp'⟩ :=
    exists_principalQuintic_with_beta_ne_zero_of_depressedQuintic (K := K) (L := L)
      (p := 0) (q := 5 * α) (r := 5 * β) (s := γ) hgal hζ (δ := 0) (fun hp ↦ absurd rfl hp)
  have hirr_pq : Irreducible (principalQuintic α' β' γ') := by
    rwa [principalQuintic_def]
  have hsp_pq : IsSplittingField K L (principalQuintic α' β' γ') := by
    rwa [principalQuintic_def]
  exact exists_heymann_param_of_principalQuintic_beta_ne_zero hζ L hgal hβ' hirr_pq

/-- **Klein's theorem for depressed quintics.** Given a depressed quintic
`depressedQuintic p q r₀ s₀` over a characteristic-zero field `K` containing a primitive fifth root
of unity and a square root `δ` of `tschirnhausDeltaSq p q r₀` when `p ≠ 0`, if `L / K` inside an
algebraically closed field `Ω` is a Galois splitting field with `Gal(L / K) ≃* A₅`, then there
exists `J : K` (`J ≠ 0`, `J ≠ 1`) such that every solution `Y : Ω` of `q(Y) = J` satisfies
`K⟮Y⟯ = L`. -/
theorem klein_icosahedral_theorem_of_depressedQuintic {K Ω : Type*} [Field K] [CharZero K]
    [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] (hζ : ∃ ζ : K, IsPrimitiveRoot ζ 5)
    (L : IntermediateField K Ω) [IsGalois K L]
    (hgal : Nonempty (Gal(L/K) ≃* alternatingGroup (Fin 5)))
    {p q r₀ s₀ : K} [IsSplittingField K L (depressedQuintic p q r₀ s₀)]
    {δ : K} (hδ : p ≠ 0 → δ ^ 2 = tschirnhausDeltaSq p q r₀) :
    ∃ J : K, J ≠ 0 ∧ J ≠ 1 ∧
      (∃ Y : Ω, icosahedralQ Y = algebraMap K Ω J) ∧
      ∀ Y : Ω, icosahedralQ Y = algebraMap K Ω J → K⟮Y⟯ = L := by
  have hsp_raw : IsSplittingField K L
      (X ^ 5 + C p * X ^ 3 + C q * X ^ 2 + C r₀ * X + C s₀) := by
    rw [← depressedQuintic_def]
    infer_instance
  obtain ⟨α, β, γ, hβ, hirr, hsp⟩ :=
    exists_principalQuintic_with_beta_ne_zero_of_depressedQuintic (K := K) (L := L)
      (p := p) (q := q) (r := r₀) (s := s₀) hgal hζ hδ
  have hirr_pq : Irreducible (principalQuintic α β γ) := by rwa [principalQuintic_def]
  have hsp_pq : IsSplittingField K L (principalQuintic α β γ) := by rwa [principalQuintic_def]
  exact exists_heymann_param_of_principalQuintic_beta_ne_zero hζ L hgal hβ hirr_pq

/-- **Klein's theorem for general quintics.** Given a general monic quintic
`generalQuintic c₄ c₃ c₂ c₁ c₀` over a characteristic-zero field `K` containing a primitive fifth
root of unity and the quadratic Tschirnhaus radicand `δ`, if `L / K` inside an algebraically
closed field `Ω` is a Galois splitting field with `Gal(L / K) ≃* A₅`, then there exists `J : K`
(`J ≠ 0`, `J ≠ 1`) such that every solution `Y : Ω` of `q(Y) = J` satisfies `K⟮Y⟯ = L`. -/
theorem klein_icosahedral_theorem_of_generalQuintic {K Ω : Type*} [Field K] [CharZero K]
    [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] (hζ : ∃ ζ : K, IsPrimitiveRoot ζ 5)
    (L : IntermediateField K Ω) [IsGalois K L]
    (hgal : Nonempty (Gal(L/K) ≃* alternatingGroup (Fin 5)))
    {c₄ c₃ c₂ c₁ c₀ : K} [IsSplittingField K L (generalQuintic c₄ c₃ c₂ c₁ c₀)]
    {δ : K} (hδ : depressedP c₄ c₃ ≠ 0 →
      δ ^ 2 = tschirnhausDeltaSq (depressedP c₄ c₃) (depressedQ c₄ c₃ c₂)
        (depressedR c₄ c₃ c₂ c₁)) :
    ∃ J : K, J ≠ 0 ∧ J ≠ 1 ∧
      (∃ Y : Ω, icosahedralQ Y = algebraMap K Ω J) ∧
      ∀ Y : Ω, icosahedralQ Y = algebraMap K Ω J → K⟮Y⟯ = L := by
  obtain ⟨α, β, γ, hβ, hirr, hsp⟩ :=
    exists_principalQuintic_with_beta_ne_zero_isSplittingField (K := K) (L := L)
      (c₄ := c₄) (c₃ := c₃) (c₂ := c₂) (c₁ := c₁) (c₀ := c₀) hgal hζ hδ
  have hirr_pq : Irreducible (principalQuintic α β γ) := by rwa [principalQuintic_def]
  have hsp_pq : IsSplittingField K L (principalQuintic α β γ) := by rwa [principalQuintic_def]
  exact exists_heymann_param_of_principalQuintic_beta_ne_zero hζ L hgal hβ hirr_pq

end KleinTheoremQuintics

/-! ### 3. Klein's Icosahedral Theorem for Abstract Extensions and Subfields of `ℂ` -/

section KleinTheoremMain

private lemma map_tschirnhausDeltaSq {K K' : Type*} [Field K] [Field K'] (φ : K →+* K')
    (p q r₀ : K) :
    φ (tschirnhausDeltaSq p q r₀) = tschirnhausDeltaSq (φ p) (φ q) (φ r₀) := by
  rw [tschirnhausDeltaSq_def, tschirnhausDeltaSq_def]
  simp [map_sub, map_add, map_div₀, map_mul, map_pow, map_ofNat]

private lemma isSplittingField_of_ringEquiv {K₁ L₁ K₂ L₂ : Type*} [Field K₁] [Field L₁]
    [Field K₂] [Field L₂] [Algebra K₁ L₁] [Algebra K₂ L₂] (eK : K₁ ≃+* K₂) (eL : L₁ ≃+* L₂)
    (hcomm : ∀ c : K₁, eL (algebraMap K₁ L₁ c) = algebraMap K₂ L₂ (eK c))
    {f : K₁[X]} (hsp : IsSplittingField K₁ L₁ f) :
    IsSplittingField K₂ L₂ (f.map eK.toRingHom) := by
  refine ⟨?_, ?_⟩
  · have hmap : (f.map eK.toRingHom).map (algebraMap K₂ L₂) =
        (f.map (algebraMap K₁ L₁)).map eL.toRingHom := by
      rw [Polynomial.map_map, Polynomial.map_map]; congr 1; ext c; exact (hcomm c).symm
    exact hmap ▸ hsp.splits.map eL.toRingHom
  · set S := Algebra.adjoin K₂ ((f.map eK.toRingHom).rootSet L₂)
    let T : Subalgebra K₁ L₁ :=
      { carrier := {x : L₁ | eL x ∈ S}
        mul_mem' := fun ha hb ↦ by change eL (_ * _) ∈ S; rw [map_mul]; exact S.mul_mem ha hb
        one_mem' := by change eL 1 ∈ S; rw [map_one]; exact S.one_mem
        add_mem' := fun ha hb ↦ by change eL (_ + _) ∈ S; rw [map_add]; exact S.add_mem ha hb
        zero_mem' := by change eL 0 ∈ S; rw [map_zero]; exact S.zero_mem
        algebraMap_mem' := fun c ↦ by change eL _ ∈ S; rw [hcomm c]; exact S.algebraMap_mem _ }
    have hTtop : (⊤ : Subalgebra K₁ L₁) ≤ T := hsp.adjoin_rootSet ▸ Algebra.adjoin_le fun r hr ↦ by
      refine Algebra.subset_adjoin (mem_rootSet.mpr ⟨fun h0 ↦ (mem_rootSet.mp hr).1
        ((Polynomial.map_eq_zero_iff eK.injective).mp h0), ?_⟩)
      have h1 : aeval (eL r) (f.map eK.toRingHom) = eL (aeval r f) := by
        rw [aeval_def, aeval_def, eval₂_map]
        change _ = eL.toRingHom (eval₂ (algebraMap K₁ L₁) r f)
        rw [Polynomial.hom_eval₂]; congr 1; ext c; exact (hcomm c).symm
      rw [h1, (mem_rootSet.mp hr).2, map_zero]
    ext y; refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    have hy : eL (eL.symm y) ∈ S := hTtop (show eL.symm y ∈ (⊤ : Subalgebra K₁ L₁) from trivial)
    rwa [eL.apply_symm_apply] at hy

private lemma isSplittingField_of_algEquiv {K L₁ L₂ : Type*} [Field K] [Field L₁] [Field L₂]
    [Algebra K L₁] [Algebra K L₂] {f : K[X]} (hsp : IsSplittingField K L₁ f) (e : L₁ ≃ₐ[K] L₂) :
    IsSplittingField K L₂ f := by
  simpa [Polynomial.map_id] using
    isSplittingField_of_ringEquiv (RingEquiv.refl K) e.toRingEquiv e.commutes hsp

private lemma inf_eq_bot_of_galois_alternatingFive_of_finrank_le_four {K Ω : Type*} [Field K]
    [Field Ω] [Algebra K Ω] (L K' : IntermediateField K Ω) [FiniteDimensional K L] [IsGalois K L]
    (hgal : Nonempty (Gal(L/K) ≃* alternatingGroup (Fin 5)))
    [FiniteDimensional K K'] (hfin : Module.finrank K K' ≤ 4) : L ⊓ K' = ⊥ := by
  let M : IntermediateField K L :=
    { carrier := {x : L | (x : Ω) ∈ K'}, mul_mem' := K'.mul_mem, one_mem' := K'.one_mem,
      add_mem' := K'.add_mem, zero_mem' := K'.zero_mem, algebraMap_mem' := K'.algebraMap_mem,
      inv_mem' := fun _ ↦ K'.inv_mem }
  let eM : M ≃ₗ[K] (L ⊓ K' : IntermediateField K Ω) :=
    { toFun := fun x ↦ ⟨x.1.1, x.1.2, x.2⟩, invFun := fun x ↦ ⟨⟨x.1, x.2.1⟩, x.2.2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hM_fin : Module.finrank K M = Module.finrank K (L ⊓ K' : IntermediateField K Ω) :=
    eM.finrank_eq
  have hinf_le : Module.finrank K (L ⊓ K' : IntermediateField K Ω) ≤ Module.finrank K K' :=
    Submodule.finrank_mono (show (L ⊓ K').toSubmodule ≤ K'.toSubmodule from fun _ hx ↦ hx.2)
  let H : Subgroup Gal(L/K) := M.fixingSubgroup
  have hcard_H : Nat.card H = Module.finrank M L :=
    (IsGalois.fixedField_fixingSubgroup M ▸ IntermediateField.finrank_fixedField_eq_card H).symm
  have hidx_mul : H.index * Nat.card H = Nat.card Gal(L/K) := Subgroup.index_mul_card H
  have hcard_H_pos : 0 < Nat.card H := hcard_H ▸ Module.finrank_pos
  have hH_idx : H.index = Module.finrank K M := Nat.eq_of_mul_eq_mul_right hcard_H_pos <| by
    rw [hidx_mul, IsGalois.card_aut_eq_finrank K L, hcard_H, Module.finrank_mul_finrank K M L]
  obtain ⟨e⟩ := hgal
  let H' : Subgroup (alternatingGroup (Fin 5)) := H.map e.toMonoidHom
  have hH'_idx : H'.index = H.index := by
    have h1 := Subgroup.index_mul_card H'
    have hcard_H' : Nat.card H' = Nat.card H :=
      (Nat.card_congr (Subgroup.equivMapOfInjective H e.toMonoidHom e.injective).toEquiv).symm
    rw [hcard_H', Nat.card_congr e.symm.toEquiv, ← hidx_mul] at h1
    exact Nat.eq_of_mul_eq_mul_right hcard_H_pos h1
  have hH'_top : H' = ⊤ := by
    rcases (alternatingGroup.isSimpleGroup (by simp)).eq_bot_or_eq_top_of_normal H'.normalCore with
      hbot | htop
    · have h60 : H'.normalCore.index = 60 := by
        rw [hbot, Subgroup.index_bot, nat_card_alternatingGroup]; norm_num
      have hle24 : H'.normalCore.index ≤ 24 :=
        (Subgroup.index_normalCore_le_factorial_index H').trans
          ((Nat.factorial_le (by omega : H'.index ≤ 4)).trans (by decide))
      omega
    · exact top_le_iff.mp (htop ▸ Subgroup.normalCore_le H')
  have : FiniteDimensional K (L ⊓ K' : IntermediateField K Ω) := Module.Finite.equiv eM
  have h1 : H'.index = 1 := hH'_top ▸ Subgroup.index_top
  exact (IntermediateField.eq_of_le_of_finrank_le bot_le
    (by rw [IntermediateField.finrank_bot]; omega)).symm

private lemma isSplittingField_and_galois_sup_of_finrank_le_four {K Ω : Type*} [Field K]
    [CharZero K] [Field Ω] [Algebra K Ω] (L K' : IntermediateField K Ω)
    {f : K[X]} [IsSplittingField K L f] [IsGalois K L]
    (hgal : Nonempty (Gal(L/K) ≃* alternatingGroup (Fin 5)))
    [FiniteDimensional K K'] (hfin : Module.finrank K K' ≤ 4) :
    let L' : IntermediateField K' Ω := IntermediateField.extendScalars (le_sup_right : K' ≤ L ⊔ K')
    IsSplittingField K' L' (f.map (algebraMap K K')) ∧
      IsGalois K' L' ∧ Nonempty (Gal(L'/K') ≃* alternatingGroup (Fin 5)) := by
  have : FiniteDimensional K L := IsSplittingField.finiteDimensional L f
  have hinf : L ⊓ K' = ⊥ :=
    inf_eq_bot_of_galois_alternatingFive_of_finrank_le_four L K' hgal hfin
  have : CharZero K' := charZero_of_injective_algebraMap (algebraMap K K').injective
  let L' : IntermediateField K' Ω := IntermediateField.extendScalars (le_sup_right : K' ≤ L ⊔ K')
  let incl : L →ₐ[K] L' :=
    { toFun := fun x ↦ ⟨x.1, (le_sup_left : L ≤ L ⊔ K') x.2⟩, map_one' := rfl,
      map_mul' := fun _ _ ↦ rfl, map_zero' := rfl, map_add' := fun _ _ ↦ rfl,
      commutes' := fun _ ↦ rfl }
  let g : Polynomial K' := f.map (algebraMap K K')
  have hg_map : g.map (algebraMap K' Ω) = (f.map (algebraMap K L)).map (algebraMap L Ω) := by
    rw [Polynomial.map_map, Polynomial.map_map]; congr 1
  have hg_splits : (g.map (algebraMap K' Ω)).Splits :=
    hg_map ▸ (IsSplittingField.splits L f).map (algebraMap L Ω)
  have hL'_eq : IntermediateField.adjoin K' (g.rootSet Ω) = L' := by
    apply le_antisymm
    · refine IntermediateField.adjoin_le_iff.mpr fun r hr ↦ ?_
      obtain ⟨m, hm⟩ := Polynomial.splits_iff_exists_multiset.mp (IsSplittingField.splits L f)
      have hev : (g.map (algebraMap K' Ω)).eval r = 0 := by
        rw [eval_map_algebraMap]; exact (mem_rootSet.mp hr).2
      rw [hg_map, hm, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod,
        Multiset.map_map, eval_mul, eval_C, eval_multiset_prod, mul_eq_zero] at hev
      rcases hev with hlc | hprod
      · exfalso; exact Polynomial.leadingCoeff_ne_zero.mpr (fun h0 ↦ (mem_rootSet.mp hr).1
          (by simp [g, (Polynomial.map_eq_zero_iff (algebraMap K L).injective).mp h0]))
          ((map_eq_zero_iff (algebraMap L Ω) (algebraMap L Ω).injective).mp hlc)
      · rw [Multiset.prod_eq_zero_iff, Multiset.mem_map] at hprod
        obtain ⟨_, hqm, hqr⟩ := hprod; rw [Multiset.mem_map] at hqm
        obtain ⟨a, -, rfl⟩ := hqm
        exact (le_sup_left : L ≤ L ⊔ K') ((sub_eq_zero.mp (by simpa using hqr)) ▸ a.2)
    · let T : IntermediateField K Ω := (IntermediateField.adjoin K' (g.rootSet Ω)).restrictScalars K
      have hLT : L ≤ T := by
        have hmapL : IntermediateField.map L.val (IntermediateField.adjoin K (f.rootSet L)) =
            L := by
          rw [IntermediateField.adjoin_eq_top_iff.mpr (IsSplittingField.adjoin_rootSet L f),
            ← AlgHom.fieldRange_eq_map, IntermediateField.fieldRange_val]
        rw [← hmapL, IntermediateField.adjoin_map, IntermediateField.adjoin_le_iff]
        rintro _ ⟨r, hr, rfl⟩
        exact IntermediateField.subset_adjoin K' (g.rootSet Ω) <| mem_rootSet.mpr
          ⟨fun h0 ↦ (mem_rootSet.mp hr).1 ((Polynomial.map_eq_zero_iff
            (algebraMap K K').injective).mp h0),
            by rw [aeval_map_algebraMap]; exact (mem_rootSet.mp (rootSet_mapsTo L.val hr)).2⟩
      exact fun x hx ↦ sup_le hLT (fun c hc ↦
        IntermediateField.algebraMap_mem (IntermediateField.adjoin K' (g.rootSet Ω)) ⟨c, hc⟩) hx
  have hsp' : IsSplittingField K' L' g :=
    isSplittingField_of_algEquiv (IntermediateField.adjoin_rootSet_isSplittingField hg_splits)
      (IntermediateField.equivOfEq hL'_eq)
  have : Normal K' L' := Normal.of_isSplittingField g
  have : FiniteDimensional K' L' := IsSplittingField.finiteDimensional L' g
  have hgal' : IsGalois K' L' := ⟨⟩
  let _ : Algebra L L' := RingHom.toAlgebra incl.toRingHom
  have : IsScalarTower K L L' := IsScalarTower.of_algebraMap_eq' rfl
  let res : Gal(L'/K') →* Gal(L/K) :=
    { toFun := fun σ ↦ (σ.restrictScalars K).restrictNormal L
      map_one' := AlgEquiv.ext fun x ↦ incl.injective <|
        AlgEquiv.restrictNormal_commutes ((1 : Gal(L'/K')).restrictScalars K) L x
      map_mul' := fun σ τ ↦ AlgEquiv.ext fun x ↦ incl.injective <| by
        change algebraMap L L' (((σ * τ).restrictScalars K).restrictNormal L x) =
          algebraMap L L' (((σ.restrictScalars K).restrictNormal L)
            (((τ.restrictScalars K).restrictNormal L) x))
        rw [AlgEquiv.restrictNormal_commutes, AlgEquiv.restrictNormal_commutes,
          AlgEquiv.restrictNormal_commutes]; rfl }
  have hres_comm : ∀ (σ : Gal(L'/K')) (x : L), incl (res σ x) = σ (incl x) := fun σ x ↦
    AlgEquiv.restrictNormal_commutes (σ.restrictScalars K) L x
  have hinj : Function.Injective res := (injective_iff_map_eq_one res).mpr fun σ hσ ↦ by
    let E : IntermediateField K Ω :=
      { carrier := {z : Ω | ∃ hz : z ∈ L', σ ⟨z, hz⟩ = ⟨z, hz⟩},
        one_mem' := ⟨L'.one_mem, map_one σ⟩, zero_mem' := ⟨L'.zero_mem, map_zero σ⟩,
        mul_mem' := fun ⟨ha1, ha2⟩ ⟨hb1, hb2⟩ ↦ ⟨L'.mul_mem ha1 hb1, by
          change σ (⟨_, ha1⟩ * ⟨_, hb1⟩) = ⟨_, ha1⟩ * ⟨_, hb1⟩; rw [map_mul, ha2, hb2]⟩,
        add_mem' := fun ⟨ha1, ha2⟩ ⟨hb1, hb2⟩ ↦ ⟨L'.add_mem ha1 hb1, by
          change σ (⟨_, ha1⟩ + ⟨_, hb1⟩) = ⟨_, ha1⟩ + ⟨_, hb1⟩; rw [map_add, ha2, hb2]⟩,
        algebraMap_mem' := fun c ↦
          ⟨L'.algebraMap_mem (algebraMap K K' c), σ.commutes (algebraMap K K' c)⟩,
        inv_mem' := fun z ⟨hz1, hz2⟩ ↦ ⟨L'.inv_mem hz1, by
          change σ (⟨z, hz1⟩ : L')⁻¹ = (⟨z, hz1⟩ : L')⁻¹; rw [map_inv₀, hz2]⟩ }
    have hK'E : K' ≤ E := fun c hc ↦ ⟨(le_sup_right : K' ≤ L ⊔ K') hc, σ.commutes ⟨c, hc⟩⟩
    have hLE : L ≤ E := fun z hz ↦
      ⟨(le_sup_left : L ≤ L ⊔ K') hz, by have h := hres_comm σ ⟨z, hz⟩; rw [hσ] at h; exact h.symm⟩
    exact AlgEquiv.ext fun x ↦ (sup_le hLE hK'E x.2).2
  have hsurj : Function.Surjective res := fun τ ↦ by
    set H : Subgroup Gal(L/K) := res.range
    have hfix_bot : IntermediateField.fixedField H = ⊥ := eq_bot_iff.mpr fun x hx ↦ by
      have hfix_top : incl x ∈ IntermediateField.fixedField (⊤ : Subgroup Gal(L'/K')) :=
        fun ⟨σ, _⟩ ↦ (hres_comm σ x).symm.trans (congr_arg incl (hx ⟨res σ, ⟨σ, rfl⟩⟩))
      have hbot' : IntermediateField.fixedField (⊤ : Subgroup Gal(L'/K')) = ⊥ :=
        (IntermediateField.fixingSubgroup_bot (F := K') (E := L')) ▸
          IsGalois.fixedField_fixingSubgroup (⊥ : IntermediateField K' L')
      obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp (hbot' ▸ hfix_top)
      have hx_inf : (x : Ω) ∈ L ⊓ K' :=
        ⟨x.2, (congr_arg Subtype.val hc : (c : Ω) = (x : Ω)) ▸ c.2⟩
      obtain ⟨a, ha⟩ := IntermediateField.mem_bot.mp (hinf ▸ hx_inf)
      exact IntermediateField.mem_bot.mpr ⟨a, Subtype.ext ha⟩
    have hH_top : H = ⊤ :=
      (IntermediateField.fixingSubgroup_fixedField H).symm.trans
        (hfix_bot ▸ IntermediateField.fixingSubgroup_bot)
    exact (hH_top ▸ trivial : τ ∈ H)
  obtain ⟨e⟩ := hgal
  exact ⟨hsp', hgal', ⟨(MulEquiv.ofBijective res ⟨hinj, hsurj⟩).trans e⟩⟩

private lemma toSubfield_adjoin_eq_closure (K : Subfield ℂ) (s : Set ℂ) :
    (IntermediateField.adjoin K s).toSubfield = Subfield.closure ((K : Set ℂ) ∪ s) := by
  refine le_antisymm ?_ (Subfield.closure_le.mpr ?_)
  · let S : IntermediateField K ℂ := (Subfield.closure ((K : Set ℂ) ∪ s)).toIntermediateField
      fun c ↦ Subfield.subset_closure (Or.inl c.2)
    exact (IntermediateField.adjoin_le_iff.mpr fun x hx ↦ Subfield.subset_closure (Or.inr hx) :
      IntermediateField.adjoin K s ≤ S)
  · rintro x (hxK | hxs)
    · exact IntermediateField.algebraMap_mem (IntermediateField.adjoin K s) ⟨x, hxK⟩
    · exact IntermediateField.subset_adjoin K s hxs

private noncomputable def subfieldToIntermediateFieldEquiv (K L : Subfield ℂ) (hKL : K ≤ L) :
    let _ : Algebra K L := RingHom.toAlgebra (Subfield.inclusion hKL)
    L ≃ₐ[K] L.toIntermediateField (fun x : K ↦ hKL x.2) :=
  let _ : Algebra K L := RingHom.toAlgebra (Subfield.inclusion hKL)
  { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩, left_inv := fun _ ↦ rfl,
    right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl,
    commutes' := fun _ ↦ rfl }

/-- **Klein's Icosahedral Theorem over an algebraically closed field `Ω` of characteristic zero.**
Let `K` be a subfield of `Ω` containing a primitive fifth root of unity, and let
`L : IntermediateField K Ω` be a Galois extension with `Gal(L / K) ≃* alternatingGroup (Fin 5)`.
If `L` is the splitting field of a depressed quintic `depressedQuintic p q r₀ s₀` over `K` whose
quadratic Tschirnhaus radicand `tschirnhausDeltaSq p q r₀` is a square in `K` whenever `p ≠ 0`,
then there exists `J : K` (`J ≠ 0`, `J ≠ 1`) such that the icosahedral equation `q(Y) = J` has a
solution in `Ω` and every solution `Y : Ω` satisfies `K⟮Y⟯ = L`. -/
theorem klein_icosahedral_theorem_algClosed {K Ω : Type*} [Field K] [CharZero K]
    [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] (hζ : ∃ ζ : K, IsPrimitiveRoot ζ 5)
    (L : IntermediateField K Ω) [IsGalois K L]
    (hgal : Nonempty (Gal(L/K) ≃* alternatingGroup (Fin 5)))
    (hδ : ∃ p q r₀ s₀ : K,
      IsSplittingField K L (depressedQuintic p q r₀ s₀) ∧
      (p ≠ 0 → IsSquare (tschirnhausDeltaSq p q r₀))) :
    ∃ J : K, J ≠ 0 ∧ J ≠ 1 ∧
      (∃ Y : Ω, icosahedralQ Y = algebraMap K Ω J) ∧
      ∀ Y : Ω, icosahedralQ Y = algebraMap K Ω J → K⟮Y⟯ = L := by
  obtain ⟨p, q, r₀, s₀, hsp, hsq⟩ := hδ
  have : IsSplittingField K L (depressedQuintic p q r₀ s₀) := hsp
  by_cases hp : p = 0
  · exact klein_icosahedral_theorem_of_depressedQuintic (p := p) (q := q) (r₀ := r₀) (s₀ := s₀)
      hζ L hgal (δ := 0) (fun hp' ↦ absurd hp hp')
  · obtain ⟨δ, hδsq⟩ := hsq hp
    exact klein_icosahedral_theorem_of_depressedQuintic (p := p) (q := q) (r₀ := r₀) (s₀ := s₀)
      hζ L hgal (δ := δ) (fun _ ↦ by rw [sq, hδsq])

/-- **Unconditional quadratic-extension form of Klein's Icosahedral Theorem over an algebraically
closed field `Ω` of characteristic zero.** Given any Galois extension `L / K` inside `Ω` with
`Gal(L / K) ≃* alternatingGroup (Fin 5)` over a base field `K` containing a primitive fifth root of
unity, there exists an element `δ : Ω` with `δ ^ 2 ∈ K` (hence `[K⟮δ⟯ : K] ≤ 2`) and a parameter
`J : K⟮δ⟯` (`J ≠ 0`, `J ≠ 1`) such that the icosahedral equation `q(Y) = J` has a solution in `Ω`
and every solution `Y : Ω` generates `L ⊔ K⟮δ⟯ = IntermediateField.adjoin K {δ, Y}`. -/
theorem klein_icosahedral_theorem_quadratic_extension_algClosed {K Ω : Type*} [Field K]
    [CharZero K] [Field Ω] [IsAlgClosed Ω] [Algebra K Ω]
    (hζ : ∃ ζ : K, IsPrimitiveRoot ζ 5)
    (L : IntermediateField K Ω) [IsGalois K L]
    (hgal : Nonempty (Gal(L/K) ≃* alternatingGroup (Fin 5))) :
    ∃ δ : Ω, (∃ d : K, δ ^ 2 = algebraMap K Ω d) ∧
      Module.finrank K K⟮δ⟯ ≤ 2 ∧
      ∃ J : K⟮δ⟯, J ≠ 0 ∧ J ≠ 1 ∧
        (∃ Y : Ω, icosahedralQ Y = (J : Ω)) ∧
        ∀ Y : Ω, icosahedralQ Y = (J : Ω) →
          IntermediateField.adjoin K ({δ, Y} : Set Ω) = L ⊔ K⟮δ⟯ := by
  obtain ⟨p, q, r₀, s₀, _, hsp_raw⟩ :=
    exists_depressedQuintic_isSplittingField_of_galois_alternatingFive (K := K) (L := L) hgal
  have hsp_dep : IsSplittingField K L (depressedQuintic p q r₀ s₀) := by rwa [depressedQuintic_def]
  by_cases hp : p = 0
  · obtain ⟨J, hJ0, hJ1, hexY, hgenY⟩ :=
      klein_icosahedral_theorem_of_depressedQuintic (p := p) (q := q) (r₀ := r₀) (s₀ := s₀)
        hζ L hgal (δ := 0) (fun hp' ↦ absurd hp hp')
    have hbot0 : K⟮(0 : Ω)⟯ = ⊥ := IntermediateField.adjoin_simple_eq_bot_iff.mpr (zero_mem ⊥)
    refine ⟨0, ⟨0, by simp⟩, by rw [hbot0, IntermediateField.finrank_bot]; decide,
      algebraMap K K⟮(0 : Ω)⟯ J, (_root_.map_ne_zero (algebraMap K K⟮(0 : Ω)⟯)).mpr hJ0,
      fun h1 ↦ hJ1 ((algebraMap K K⟮(0 : Ω)⟯).injective (by simpa using h1)), hexY, fun Y hY ↦ ?_⟩
    rw [hbot0, sup_bot_eq, ← hgenY Y hY]
    refine le_antisymm (IntermediateField.adjoin_le_iff.mpr ?_)
      (IntermediateField.adjoin_simple_le_iff.mpr
        (IntermediateField.subset_adjoin K {0, Y} (Set.mem_insert_of_mem 0 rfl)))
    rintro x (hx0 | hxY)
    · rw [hx0]; exact zero_mem K⟮Y⟯
    · rw [hxY]; exact IntermediateField.mem_adjoin_simple_self K Y
  · set d : K := tschirnhausDeltaSq p q r₀
    obtain ⟨δ, hδ_root⟩ := IsAlgClosed.exists_root (X ^ 2 - C (algebraMap K Ω d))
      (by rw [Polynomial.degree_X_pow_sub_C (by decide : 0 < 2)]; decide)
    have hδsq : δ ^ 2 = algebraMap K Ω d := by simpa [IsRoot.def, sub_eq_zero] using hδ_root
    have hδ_aev : aeval δ (X ^ 2 - C d : Polynomial K) = 0 := by simp [hδsq]
    have hpolyK_ne : (X ^ 2 - C d : Polynomial K) ≠ 0 :=
      Polynomial.X_pow_sub_C_ne_zero (by decide : 0 < 2) d
    have hintδ : IsIntegral K δ := isAlgebraic_iff_isIntegral.mp ⟨X ^ 2 - C d, hpolyK_ne, hδ_aev⟩
    set K' : IntermediateField K Ω := K⟮δ⟯
    have : FiniteDimensional K K' := IntermediateField.adjoin.finiteDimensional hintδ
    have hfinK' : Module.finrank K K' ≤ 2 :=
      (IntermediateField.adjoin.finrank hintδ).symm ▸
        (natDegree_le_of_dvd (minpoly.dvd K δ hδ_aev) hpolyK_ne).trans
          (Polynomial.natDegree_X_pow_sub_C (n := 2) (a := d)).le
    obtain ⟨hsp', hgal_inst', hgal'⟩ :=
      isSplittingField_and_galois_sup_of_finrank_le_four (f := depressedQuintic p q r₀ s₀) L K'
        hgal (by omega : Module.finrank K K' ≤ 4)
    set L' : IntermediateField K' Ω := IntermediateField.extendScalars (le_sup_right : K' ≤ L ⊔ K')
    have : IsGalois K' L' := hgal_inst'
    have : CharZero K' := charZero_of_injective_algebraMap (algebraMap K K').injective
    have hsp_dep' : IsSplittingField K' L'
        (depressedQuintic (algebraMap K K' p) (algebraMap K K' q) (algebraMap K K' r₀)
          (algebraMap K K' s₀)) := by rwa [← map_depressedQuintic]
    obtain ⟨ζ, hζ5⟩ := hζ
    let δ' : K' := ⟨δ, IntermediateField.mem_adjoin_simple_self K δ⟩
    have hδ'sq : δ' ^ 2 = tschirnhausDeltaSq (algebraMap K K' p) (algebraMap K K' q)
        (algebraMap K K' r₀) :=
      Subtype.ext ((map_tschirnhausDeltaSq (algebraMap K K') p q r₀).symm ▸ hδsq)
    obtain ⟨J, hJ0, hJ1, hexY, hgenY⟩ :=
      klein_icosahedral_theorem_of_depressedQuintic (K := K') (Ω := Ω)
        (p := algebraMap K K' p) (q := algebraMap K K' q) (r₀ := algebraMap K K' r₀)
        (s₀ := algebraMap K K' s₀)
        ⟨algebraMap K K' ζ, hζ5.map_of_injective (algebraMap K K').injective⟩ L' hgal' (δ := δ')
        (fun _ ↦ hδ'sq)
    refine ⟨δ, ⟨d, hδsq⟩, hfinK', J, hJ0, hJ1, hexY, fun Y hY ↦ le_antisymm ?_ ?_⟩
    · refine IntermediateField.adjoin_le_iff.mpr ?_
      rintro x (hxδ | hxY)
      · rw [hxδ]; exact (le_sup_right : K' ≤ L ⊔ K') (IntermediateField.mem_adjoin_simple_self K δ)
      · rw [hxY]; exact show Y ∈ L' from hgenY Y hY ▸ IntermediateField.mem_adjoin_simple_self K' Y
    · let S : IntermediateField K' Ω := IntermediateField.extendScalars
        (IntermediateField.adjoin_simple_le_iff.mpr (IntermediateField.subset_adjoin K {δ, Y}
          (Set.mem_insert δ {Y})))
      have hK'YS : K'⟮Y⟯ ≤ S := IntermediateField.adjoin_simple_le_iff.mpr
        (IntermediateField.subset_adjoin K {δ, Y} (Set.mem_insert_of_mem δ rfl))
      exact fun x hx ↦ hK'YS (hgenY Y hY ▸ hx)

/-- **Klein's Icosahedral Theorem for subfields of `ℂ`.** Let `K ≤ L` be subfields of `ℂ` such that
`K` contains a primitive fifth root of unity, `L / K` is a Galois extension with
`Gal(L / K) ≃* alternatingGroup (Fin 5)`, and `L` is the splitting field of a depressed quintic
`depressedQuintic p q r₀ s₀` over `K` whose quadratic Tschirnhaus radicand
`tschirnhausDeltaSq p q r₀` is a square in `K` whenever `p ≠ 0`. Then there exists `J : K`
(`J ≠ 0`, `J ≠ 1`) such that `q(Y) = J` has a complex solution `Y : ℂ` and every solution `Y : ℂ`
of `q(Y) = J` generates `L = Subfield.closure (K ∪ {Y})`. -/
theorem klein_icosahedral_theorem_subfield_complex (K L : Subfield ℂ) (hKL : K ≤ L) :
    let _ : Algebra K L := RingHom.toAlgebra (Subfield.inclusion hKL)
    (∃ ζ : K, IsPrimitiveRoot ζ 5) →
    [IsGalois K L] →
    Nonempty (Gal(L/K) ≃* alternatingGroup (Fin 5)) →
    (∃ p q r₀ s₀ : K,
      IsSplittingField K L (depressedQuintic p q r₀ s₀) ∧
      (p ≠ 0 → IsSquare (tschirnhausDeltaSq p q r₀))) →
    ∃ J : K, J ≠ 0 ∧ J ≠ 1 ∧
      (∃ Y : ℂ, icosahedralQ Y = (J : ℂ)) ∧
      ∀ Y : ℂ, icosahedralQ Y = (J : ℂ) → Subfield.closure ((K : Set ℂ) ∪ {Y}) = L := by
  intro _ hζ _ hgal hδ
  let L' : IntermediateField K ℂ := L.toIntermediateField fun x ↦ hKL x.2
  let eL : L ≃ₐ[K] L' := subfieldToIntermediateFieldEquiv K L hKL
  obtain ⟨e⟩ := hgal; obtain ⟨p, q, r₀, s₀, hsp, hsq⟩ := hδ
  obtain ⟨J, hJ0, hJ1, hexY, hgenY⟩ := @klein_icosahedral_theorem_algClosed K ℂ _ _ _ _ _ hζ L'
    (IsGalois.of_algEquiv eL) ⟨eL.autCongr.symm.trans e⟩
    ⟨p, q, r₀, s₀, isSplittingField_of_algEquiv hsp eL, hsq⟩
  refine ⟨J, hJ0, hJ1, hexY, fun Y hY ↦ ?_⟩
  rw [← toSubfield_adjoin_eq_closure K {Y}, hgenY Y hY]; rfl

/-- **Unconditional quadratic-extension form of Klein's Icosahedral Theorem for subfields of `ℂ`.**
Let `K ≤ L` be subfields of `ℂ` such that `K` contains a primitive fifth root of unity and `L / K`
is a Galois extension with `Gal(L / K) ≃* alternatingGroup (Fin 5)`. Then there exists `δ : ℂ`
with `δ ^ 2 ∈ K` and `J` in `K' = Subfield.closure (K ∪ {δ})` (`J ≠ 0`, `J ≠ 1`) such that
`q(Y) = J` has a complex solution `Y : ℂ` and every solution `Y : ℂ` generates
`Subfield.closure (K' ∪ {Y}) = Subfield.closure (L ∪ {δ})`. -/
theorem klein_icosahedral_theorem_subfield_complex_quadratic_extension
    (K L : Subfield ℂ) (hKL : K ≤ L) :
    let _ : Algebra K L := RingHom.toAlgebra (Subfield.inclusion hKL)
    (∃ ζ : K, IsPrimitiveRoot ζ 5) →
    [IsGalois K L] →
    Nonempty (Gal(L/K) ≃* alternatingGroup (Fin 5)) →
    ∃ δ : ℂ, δ ^ 2 ∈ K ∧
      let K' : Subfield ℂ := Subfield.closure ((K : Set ℂ) ∪ {δ})
      ∃ J : K', J ≠ 0 ∧ J ≠ 1 ∧
        (∃ Y : ℂ, icosahedralQ Y = (J : ℂ)) ∧
        ∀ Y : ℂ, icosahedralQ Y = (J : ℂ) →
          Subfield.closure ((K' : Set ℂ) ∪ {Y}) = Subfield.closure ((L : Set ℂ) ∪ {δ}) := by
  intro _ hζ _ hgal
  let L' : IntermediateField K ℂ := L.toIntermediateField fun x ↦ hKL x.2
  let eL : L ≃ₐ[K] L' := subfieldToIntermediateFieldEquiv K L hKL
  obtain ⟨e⟩ := hgal
  obtain ⟨δ, ⟨d, hδsq⟩, _, J, hJ0, hJ1, hexY, hgenY⟩ :=
    @klein_icosahedral_theorem_quadratic_extension_algClosed K ℂ _ _ _ _ _ hζ L'
      (IsGalois.of_algEquiv eL) ⟨eL.autCongr.symm.trans e⟩
  let K' : Subfield ℂ := Subfield.closure ((K : Set ℂ) ∪ {δ})
  let J' : K' := ⟨(J : ℂ), by
    change (J : ℂ) ∈ Subfield.closure ((K : Set ℂ) ∪ {δ})
    rw [← toSubfield_adjoin_eq_closure K {δ}]; exact J.2⟩
  refine ⟨δ, hδsq ▸ d.2, J',
    fun h0 ↦ hJ0 (Subtype.ext (by simpa [J'] using congr_arg Subtype.val h0)),
    fun h1 ↦ hJ1 (Subtype.ext (by simpa [J'] using congr_arg Subtype.val h1)), hexY, fun Y hY ↦ ?_⟩
  have hleft : Subfield.closure ((K' : Set ℂ) ∪ {Y}) =
      (IntermediateField.adjoin K ({δ, Y} : Set ℂ)).toSubfield := by
    rw [toSubfield_adjoin_eq_closure K {δ, Y}]
    refine le_antisymm (Subfield.closure_le.mpr ?_) (Subfield.closure_le.mpr ?_)
    · rintro x (hxK' | rfl)
      · exact Subfield.closure_mono
          (Set.union_subset_union_right _ (Set.singleton_subset_iff.mpr (Set.mem_insert δ {Y})))
          hxK'
      · exact Subfield.subset_closure (Or.inr (Set.mem_insert_of_mem δ rfl))
    · rintro x (hxK | hxδ | hxY)
      · exact Subfield.subset_closure (Or.inl (Subfield.subset_closure (Or.inl hxK)))
      · rw [hxδ]; exact Subfield.subset_closure (Or.inl (Subfield.subset_closure (Or.inr rfl)))
      · rw [hxY]; exact Subfield.subset_closure (Or.inr rfl)
  have hright : (L' ⊔ K⟮δ⟯).toSubfield = Subfield.closure ((L : Set ℂ) ∪ {δ}) := by
    refine le_antisymm ?_ (Subfield.closure_le.mpr ?_)
    · let S : IntermediateField K ℂ := (Subfield.closure ((L : Set ℂ) ∪ {δ})).toIntermediateField
        fun c ↦ Subfield.subset_closure (Or.inl (hKL c.2))
      exact (sup_le (fun x hx ↦ Subfield.subset_closure (Or.inl hx))
        (IntermediateField.adjoin_simple_le_iff.mpr (Subfield.subset_closure (Or.inr rfl))) :
        L' ⊔ K⟮δ⟯ ≤ S)
    · rintro x (hxL | hxδ)
      · exact (le_sup_left : L' ≤ L' ⊔ K⟮δ⟯) hxL
      · rw [hxδ]; exact (le_sup_right : K⟮δ⟯ ≤ L' ⊔ K⟮δ⟯)
          (IntermediateField.mem_adjoin_simple_self K δ)
  rw [hleft, hgenY Y hY, hright]

/-! ### 4. Explicit Non-Vacuity Witness inside `ℂ` -/

private lemma gal_equiv_alternatingFive_of_hasGaloisLabel {fQ : ℚ[X]}
    (hlabel : TauCeti.HasGaloisLabel fQ (⟨3, by simp⟩ : TauCeti.TransitiveGroupIndex 5)) :
    Nonempty (fQ.Gal ≃* alternatingGroup (Fin 5)) := by
  have hcard : Fintype.card (fQ.rootSet fQ.SplittingField) = 5 := by
    rw [Polynomial.card_rootSet_eq_natDegree hlabel.separable
      (IsSplittingField.splits fQ.SplittingField fQ), hlabel.natDegree_eq]
  let eRoot : fQ.rootSet fQ.SplittingField ≃ Fin 5 := Fintype.equivFinOfCardEq hcard
  have htl := hlabel.transitiveGroupLabel eRoot
  rw [TauCeti.transitiveGroupLabel_iff] at htl; obtain ⟨τ, hτ⟩ := htl
  rw [TauCeti.referenceSubgroup_five_three] at hτ
  have : Fact ((fQ.map (algebraMap ℚ fQ.SplittingField)).Splits) :=
    ⟨IsSplittingField.splits fQ.SplittingField fQ⟩
  let actHom := Polynomial.Gal.galActionHom fQ fQ.SplittingField
  let e1 : fQ.Gal ≃* actHom.range := MulEquiv.ofBijective actHom.rangeRestrict
    ⟨fun _ _ h ↦ Polynomial.Gal.galActionHom_injective fQ fQ.SplittingField
      (congr_arg Subtype.val h), actHom.rangeRestrict_surjective⟩
  let e2 := Subgroup.equivMapOfInjective actHom.range
    eRoot.permCongrHom.toMonoidHom eRoot.permCongrHom.injective
  let e3 := Subgroup.equivMapOfInjective (actHom.range.map eRoot.permCongrHom.toMonoidHom)
    (MulAut.conj τ).toMonoidHom (MulAut.conj τ).injective
  exact ⟨((e1.trans e2).trans e3).trans (MulEquiv.subgroupCongr hτ)⟩

private lemma subfield_witness_of_intermediateFields {K₀ L₀ : IntermediateField ℚ ℂ}
    (hKL₀ : K₀ ≤ L₀ ⊔ K₀) {q₀ r₀ s₀ : ℚ}
    (hspL' : IsSplittingField K₀ (IntermediateField.extendScalars hKL₀)
      ((depressedQuintic (0 : ℚ) q₀ r₀ s₀).map (algebraMap ℚ K₀)))
    (hgalL' : Nonempty (Gal(IntermediateField.extendScalars hKL₀/K₀) ≃* alternatingGroup (Fin 5)))
    (hζ : ∃ ζ' : K₀.toSubfield, IsPrimitiveRoot ζ' 5) :
    ∃ (K L : Subfield ℂ) (hKL : K ≤ L),
      let _ : Algebra K L := RingHom.toAlgebra (Subfield.inclusion hKL)
      (∃ ζ' : K, IsPrimitiveRoot ζ' 5) ∧ IsGalois K L ∧
      Nonempty (Gal(L/K) ≃* alternatingGroup (Fin 5)) ∧
      (∃ p q r s : K, IsSplittingField K L (depressedQuintic p q r s) ∧
        (p ≠ 0 → IsSquare (tschirnhausDeltaSq p q r))) := by
  let L' : IntermediateField K₀ ℂ := IntermediateField.extendScalars hKL₀
  let K : Subfield ℂ := K₀.toSubfield; let L : Subfield ℂ := (L₀ ⊔ K₀).toSubfield
  let _ : Algebra K L := RingHom.toAlgebra (Subfield.inclusion (hKL₀ : K ≤ L))
  let eK : K₀ ≃+* K :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩, left_inv := fun _ ↦ rfl,
      right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  let eL : L' ≃+* L :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩, left_inv := fun _ ↦ rfl,
      right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  have hcomm : ∀ c : K₀, eL (algebraMap K₀ L' c) = algebraMap K L (eK c) :=
    fun c ↦ Subtype.ext (show (c : ℂ) = (c : ℂ) from rfl)
  have heK_rat : ∀ q : ℚ, eK.toRingHom (algebraMap ℚ K₀ q) = algebraMap ℚ K q := fun q ↦
    Subtype.ext (by change (algebraMap ℚ K₀ q : ℂ) = (algebraMap ℚ K q : ℂ); simp)
  let gK := depressedQuintic (0 : K) (algebraMap ℚ K q₀) (algebraMap ℚ K r₀) (algebraMap ℚ K s₀)
  have hfK_eq : ((depressedQuintic (0 : ℚ) q₀ r₀ s₀).map (algebraMap ℚ K₀)).map eK.toRingHom =
      gK := by
    rw [map_depressedQuintic, map_depressedQuintic, map_zero, map_zero, heK_rat, heK_rat, heK_rat]
  have hspKL : IsSplittingField K L gK := hfK_eq ▸ isSplittingField_of_ringEquiv eK eL hcomm hspL'
  have : Normal K L := Normal.of_isSplittingField gK
  have : FiniteDimensional K L := IsSplittingField.finiteDimensional L gK
  obtain ⟨e⟩ := hgalL'
  have hcomm_symm : ∀ c : K, eL.symm (algebraMap K L c) = algebraMap K₀ L' (eK.symm c) :=
    fun c ↦ eL.injective (by rw [eL.apply_symm_apply, hcomm, eK.apply_symm_apply])
  let eAut : Gal(L/K) ≃* Gal(L'/K₀) :=
    { toFun := fun σ ↦
        { toFun := fun x ↦ eL.symm (σ (eL x)), invFun := fun x ↦ eL.symm (σ.symm (eL x)),
          left_inv := fun _ ↦ by simp, right_inv := fun _ ↦ by simp,
          map_mul' := fun _ _ ↦ by simp, map_add' := fun _ _ ↦ by simp,
          commutes' := fun c ↦ eL.injective (by rw [eL.apply_symm_apply, hcomm c, σ.commutes]) }
      invFun := fun σ ↦
        { toFun := fun x ↦ eL (σ (eL.symm x)), invFun := fun x ↦ eL (σ.symm (eL.symm x)),
          left_inv := fun _ ↦ by simp, right_inv := fun _ ↦ by simp,
          map_mul' := fun _ _ ↦ by simp, map_add' := fun _ _ ↦ by simp,
          commutes' := fun c ↦ eL.symm.injective <| by
            rw [eL.symm_apply_apply, hcomm_symm c, σ.commutes] }
      left_inv := fun _ ↦ AlgEquiv.ext fun _ ↦ by simp
      right_inv := fun _ ↦ AlgEquiv.ext fun _ ↦ by simp
      map_mul' := fun _ _ ↦ AlgEquiv.ext fun _ ↦ by simp }
  exact ⟨K, L, hKL₀, hζ, ⟨⟩, ⟨eAut.trans e⟩, 0, algebraMap ℚ K q₀, algebraMap ℚ K r₀,
    algebraMap ℚ K s₀, hspKL, fun h0 ↦ absurd rfl h0⟩

/-- **Non-vacuity witness for Klein's Icosahedral Theorem in `ℂ`.** There exist explicit subfields
`K ≤ L` of `ℂ` (namely `K = ℚ(ζ₅)` and `L = K(roots of X⁵ + 20 X - 16)`) satisfying all hypotheses
of `klein_icosahedral_theorem_subfield_complex`: `K` contains a primitive fifth root of unity,
`L / K` is Galois with `Gal(L / K) ≃* alternatingGroup (Fin 5)`, and `L` is the splitting field of
a depressed quintic over `K` with `p = 0` (so the quadratic Tschirnhaus radicand condition holds
automatically). -/
theorem klein_icosahedral_theorem_subfield_complex_nonvacuous :
    ∃ (K L : Subfield ℂ) (hKL : K ≤ L),
      let _ : Algebra K L := RingHom.toAlgebra (Subfield.inclusion hKL)
      (∃ ζ : K, IsPrimitiveRoot ζ 5) ∧ IsGalois K L ∧
      Nonempty (Gal(L/K) ≃* alternatingGroup (Fin 5)) ∧
      (∃ p q r₀ s₀ : K, IsSplittingField K L (depressedQuintic p q r₀ s₀) ∧
        (p ≠ 0 → IsSquare (tschirnhausDeltaSq p q r₀))) := by
  let fQ : ℚ[X] := depressedQuintic (0 : ℚ) 0 20 (-16)
  have hfQ : ((X ^ 5 + 20 * X - 16 : ℤ[X]).map (Int.castRingHom ℚ)) = fQ := by
    dsimp only [fQ]; rw [depressedQuintic_def]
    simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_ofNat, sub_eq_add_neg]
  obtain ⟨eGalQ⟩ := gal_equiv_alternatingFive_of_hasGaloisLabel
    (hfQ ▸ TauCeti.hasGaloisLabel_X_pow_five_add_twenty_mul_X_sub_sixteen)
  let L₀ : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (fQ.rootSet ℂ)
  have : IsSplittingField ℚ L₀ fQ :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have : Normal ℚ L₀ := Normal.of_isSplittingField fQ
  have : FiniteDimensional ℚ L₀ := IsSplittingField.finiteDimensional L₀ fQ
  have : IsGalois ℚ L₀ := ⟨⟩
  have hgalL₀ : Nonempty (Gal(L₀/ℚ) ≃* alternatingGroup (Fin 5)) :=
    ⟨(IsSplittingField.algEquiv L₀ fQ).autCongr.trans eGalQ⟩
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 5)
  have hζ5 : IsPrimitiveRoot ζ 5 := Complex.isPrimitiveRoot_exp 5 (by decide)
  let Φ₅ : ℚ[X] := X ^ 4 + X ^ 3 + X ^ 2 + X + 1
  have hΦ₅_aev : aeval ζ Φ₅ = 0 := by simpa [Φ₅] using cyclotomic_five_of_isPrimitiveRoot hζ5
  have hΦ₅_deg : Φ₅.natDegree = 4 := by dsimp only [Φ₅]; compute_degree!
  have hΦ₅_ne : Φ₅ ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hΦ₅_deg; omega
  have hintζ : IsIntegral ℚ ζ := isAlgebraic_iff_isIntegral.mp ⟨Φ₅, hΦ₅_ne, hΦ₅_aev⟩
  let K₀ : IntermediateField ℚ ℂ := ℚ⟮ζ⟯
  have : FiniteDimensional ℚ K₀ := IntermediateField.adjoin.finiteDimensional hintζ
  have hfinK₀ : Module.finrank ℚ K₀ ≤ 4 :=
    (IntermediateField.adjoin.finrank hintζ).symm ▸
      (natDegree_le_of_dvd (minpoly.dvd ℚ ζ hΦ₅_aev) hΦ₅_ne).trans hΦ₅_deg.le
  obtain ⟨hspL', _, hgalL'⟩ :=
    isSplittingField_and_galois_sup_of_finrank_le_four (f := fQ) L₀ K₀ hgalL₀ hfinK₀
  exact subfield_witness_of_intermediateFields (le_sup_right : K₀ ≤ L₀ ⊔ K₀) hspL' hgalL'
    ⟨⟨ζ, IntermediateField.mem_adjoin_simple_self ℚ ζ⟩,
      hζ5.of_map_of_injective (f := K₀.toSubfield.subtype) K₀.toSubfield.subtype_injective⟩

end KleinTheoremMain

end Papers.arxiv_2102_01019
