module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arash Ghaani Farashahi, "Banach Convolution
   Modules of Group Algebras on Covariant Functions of Characters of Normal Subgroups",
   arXiv:2103.04929, https://arxiv.org/abs/2103.04929. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Group.SemidirectHaar
public import Papers.arxiv_2103_04929.CovariantSpaces

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Semidirect Product Convolution Modules on Covariant Functions (`arXiv:2103.04929`, Section 5)

This module formalizes the general semidirect product theory in Section 5 (`main.tex` lines
473–546) of Arash Ghaani Farashahi, *"Banach Convolution Modules of Group Algebras on Covariant
Functions of Characters of Normal Subgroups"* (`arXiv:2103.04929v1`), proved under standard Lean
axioms.

## Semidirect product coordinate convention

In `main.tex` (lines 476–481), for locally compact groups `H` and `K` and a continuous twisting
homomorphism `θ : H → Aut(K)`, the semidirect product `G_θ = H ⋉_θ K` has underlying Cartesian
product `H × K` equipped with the product topology and group operations
`(h, k) ⋉_θ (h', k') = (h * h', k * θ_h(k'))` and `(h, k)⁻¹ = (h⁻¹, θ_{h⁻¹}(k⁻¹))`.

In `PaperLib.Topology.Algebra.SemidirectProduct` (`K ⋊[θ] H`), the element `⟨k, h⟩ : K ⋊[θ] H`
has multiplication `⟨k, h⟩ * ⟨k', h'⟩ = ⟨k * θ h k', h * h'⟩` and inverse
`⟨k, h⟩⁻¹ = ⟨θ h⁻¹ k⁻¹, h⁻¹⟩`. Under the coordinate swap `(h, k) ↔ ⟨k, h⟩`, the two topological
groups have identical group operations and product topology:
- `(e_H, s) ∈ {e_H} × N` corresponds to `⟨s, 1⟩ ∈ semidirectNormalSubgroup θ N`,
- `(h, e_K)` corresponds to `⟨1, h⟩`,
- `(h, s)` corresponds to `⟨s, h⟩`, and
- `(a, b) ∈ G_θ` corresponds to `⟨b, a⟩ ∈ K ⋊[θ] H`.

## Main declarations

- `Papers.arxiv_2103_04929.semidirectSubgroupChar`: transport of a continuous character
  `ξ : PontryaginDual N` along `semidirectNormalSubgroupEquiv θ N` to
  `PontryaginDual (semidirectNormalSubgroup θ N)`.
- `Papers.arxiv_2103_04929.semidirectNormalSubgroupTopEquiv`,
  `Papers.arxiv_2103_04929.semidirectTopSubgroupChar`: topological group identification
  `K ≃ₜ* semidirectNormalSubgroup θ ⊤` and transported character for the full normal factor
  `N = ⊤`.
- `Papers.arxiv_2103_04929.prop_semidirect_modulus_factorization`: action modulus factorization
  `δ_{H,K}(h) = δ_{H,N}(h) * δ_{H,K/N}(h)` for a closed `θ`-invariant normal subgroup `N ≤ K`.
- `Papers.arxiv_2103_04929.prop_semidirect_quotient_haar_eq`: identification of the Weil
  quotient Haar measure on `(K ⋊[θ] H) ⧸ semidirectNormalSubgroup θ N` with `semidirectHaar` on
  `(K ⧸ N) ⋊[semidirectQuotientAction θ N hθN] H` along `semidirectQuotientEquiv θ N hθN`.
- `Papers.arxiv_2103_04929.eq_main_cov_prop`, `Papers.arxiv_2103_04929.eq_main_cov_prop_mul`:
  the semidirect covariance reduction `ψ ⟨s, h⟩ = ξ (θ_{h⁻¹}(s)) * ψ ⟨1, h⟩` and its coset
  form `ψ ⟨k * s, h⟩ = ξ (θ_{h⁻¹}(s)) * ψ ⟨k, h⟩`.
- `Papers.arxiv_2103_04929.semidirect_covariantLpNorm_rpow`: explicit iterated integral formula
  for `‖ψ‖_{(p)}^p` over `H` and `K ⧸ N` weighted by `δ_{H,K/N}(h)`.
- `Papers.arxiv_2103_04929.semidirectCovConvFun`,
  `Papers.arxiv_2103_04929.eq_semidirect_conv`: explicit iterated integral formula for the
  convolution `(f * ψ)(a, b)` on `K ⋊[θ] H`.
- `Papers.arxiv_2103_04929.prop_Jxi_K`, `Papers.arxiv_2103_04929.covariantOfSectionTop`,
  `Papers.arxiv_2103_04929.witness_semidirect_covariant_affine_real`: explicit factored
  convolution formula in the case `N = K` (`semidirectNormalSubgroup θ ⊤`), explicit covariant
  extension of `g ∈ C_c(H, ℂ)` along `K`, and concrete non-unimodular `ax + b` witness.

## Source correspondence

- `main.tex` (`arXiv:2103.04929v1`, Section 5, lines 473–546):
  - `main.tex:482–491` (``): `semidirect_image_eq_iff_mapsTo`,
    `semidirectActionModulus`, `semidirectHaar`, `semidirectQuotientEquiv`.
  - `main.tex:492–512` (Proposition, parts 1–2): `prop_semidirect_modulus_factorization`,
    `prop_semidirect_quotient_haar_eq`.
  - `main.tex:514–517` (``): `eq_main_cov_prop_mul`, `eq_main_cov_prop`,
    `eq_main_cov_prop_top`, `covariantOfSectionTop`.
  - `main.tex:518–521` (quotient `L^p` norm formula): `semidirect_covariantLpNorm_rpow`.
  - `main.tex:522–525` (``): `semidirectCovConvFun`, `eq_semidirect_conv`.
  - `main.tex:529–545` (Proposition ``): `prop_Jxi_K`,
    `witness_semidirect_covariant_affine_real`.

## Formalization Notes

None.
-/

open Set Filter Function TopologicalSpace MeasureTheory CompactlySupportedContinuousMap
open scoped Topology Pointwise ENNReal NNReal CompactlySupported

namespace Papers.arxiv_2103_04929

public section

/-! ### Invariant subgroups and character transport on `K ⋊[θ] H` -/

section CharacterTransport

variable {K H : Type*} [Group K] [Group H]

/-- Equivalence between `θ`-invariance in membership form `∀ h s, θ h s ∈ N` and set-equality
form `∀ h, θ h '' N = N` for a group action `θ : H →* MulAut K`. -/
theorem semidirect_image_eq_iff_mapsTo (θ : H →* MulAut K) (N : Subgroup K) :
    (∀ h : H, (θ h) '' (N : Set K) = (N : Set K)) ↔
      ∀ (h : H) (s : N), θ h (s : K) ∈ N := by
  refine ⟨fun heq h s ↦ ?_, fun hmem h ↦ ?_⟩
  · have himg : θ h (s : K) ∈ (θ h) '' (N : Set K) := ⟨(s : K), s.2, rfl⟩
    rwa [heq h] at himg
  · refine Set.Subset.antisymm ?_ fun k hk ↦ ?_
    · rintro _ ⟨k, hk, rfl⟩
      exact hmem h ⟨k, hk⟩
    · refine ⟨θ h⁻¹ k, hmem h⁻¹ ⟨k, hk⟩, ?_⟩
      change (θ h * θ h⁻¹) k = k
      rw [← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]

variable [TopologicalSpace K] [TopologicalSpace H]

/-- Continuous character on `semidirectNormalSubgroup θ N` transported from `ξ : PontryaginDual N`
along the canonical topological group isomorphism `semidirectNormalSubgroupEquiv θ N`. -/
noncomputable def semidirectSubgroupChar (θ : H →* MulAut K) (N : Subgroup K)
    (ξ : PontryaginDual N) : PontryaginDual (semidirectNormalSubgroup θ N) :=
  PontryaginDual.map
    { toMonoidHom := (semidirectNormalSubgroupEquiv θ N).symm.toMonoidHom
      continuous_toFun := (semidirectNormalSubgroupEquiv θ N).continuous_invFun }
    ξ

theorem semidirectSubgroupChar_def (θ : H →* MulAut K) (N : Subgroup K) (ξ : PontryaginDual N) :
    semidirectSubgroupChar θ N ξ =
      PontryaginDual.map
        { toMonoidHom := (semidirectNormalSubgroupEquiv θ N).symm.toMonoidHom
          continuous_toFun := (semidirectNormalSubgroupEquiv θ N).continuous_invFun }
        ξ := by rfl

@[simp]
theorem semidirectSubgroupChar_apply (θ : H →* MulAut K) (N : Subgroup K) (ξ : PontryaginDual N)
    (x : semidirectNormalSubgroup θ N) :
    semidirectSubgroupChar θ N ξ x = ξ ⟨(x : K ⋊[θ] H).left, x.2.1⟩ := by rfl

theorem semidirectSubgroupChar_equiv_apply (θ : H →* MulAut K) (N : Subgroup K)
    (ξ : PontryaginDual N) (s : N) :
    semidirectSubgroupChar θ N ξ (semidirectNormalSubgroupEquiv θ N s) = ξ s := by rfl

@[simp]
theorem semidirectSubgroupChar_one (θ : H →* MulAut K) (N : Subgroup K) :
    semidirectSubgroupChar θ N 1 = 1 := by
  ext x
  simp

/-- Canonical topological group isomorphism `K ≃ₜ* semidirectNormalSubgroup θ ⊤` sending
`k ↦ ⟨k, 1⟩` onto the full normal factor of `K ⋊[θ] H`. -/
def semidirectNormalSubgroupTopEquiv (θ : H →* MulAut K) :
    K ≃ₜ* semidirectNormalSubgroup θ ⊤ where
  toFun k := ⟨⟨k, 1⟩, Subgroup.mem_top k, rfl⟩
  invFun x := (x : K ⋊[θ] H).left
  left_inv _ := rfl
  right_inv x := Subtype.ext (SemidirectProduct.ext rfl x.2.2.symm)
  map_mul' _ _ := Subtype.ext (SemidirectProduct.ext (by simp) (by simp))
  continuous_toFun :=
    (SemidirectProduct.continuous_mk continuous_id continuous_const).subtype_mk _
  continuous_invFun := SemidirectProduct.continuous_left.comp continuous_subtype_val

theorem semidirectNormalSubgroupTopEquiv_def (θ : H →* MulAut K) (k : K) :
    semidirectNormalSubgroupTopEquiv θ k = ⟨⟨k, 1⟩, Subgroup.mem_top k, rfl⟩ := by rfl

@[simp]
theorem semidirectNormalSubgroupTopEquiv_apply (θ : H →* MulAut K) (k : K) :
    ((semidirectNormalSubgroupTopEquiv θ k : semidirectNormalSubgroup θ ⊤) : K ⋊[θ] H) =
      ⟨k, 1⟩ := by rfl

@[simp]
theorem semidirectNormalSubgroupTopEquiv_symm_apply (θ : H →* MulAut K)
    (x : semidirectNormalSubgroup θ ⊤) :
    (semidirectNormalSubgroupTopEquiv θ).symm x = (x : K ⋊[θ] H).left := by rfl

/-- Continuous character on `semidirectNormalSubgroup θ ⊤` transported from `ξ : PontryaginDual K`
along `semidirectNormalSubgroupTopEquiv θ`. -/
noncomputable def semidirectTopSubgroupChar (θ : H →* MulAut K) (ξ : PontryaginDual K) :
    PontryaginDual (semidirectNormalSubgroup θ ⊤) :=
  PontryaginDual.map
    { toMonoidHom := (semidirectNormalSubgroupTopEquiv θ).symm.toMonoidHom
      continuous_toFun := (semidirectNormalSubgroupTopEquiv θ).continuous_invFun }
    ξ

theorem semidirectTopSubgroupChar_def (θ : H →* MulAut K) (ξ : PontryaginDual K) :
    semidirectTopSubgroupChar θ ξ =
      PontryaginDual.map
        { toMonoidHom := (semidirectNormalSubgroupTopEquiv θ).symm.toMonoidHom
          continuous_toFun := (semidirectNormalSubgroupTopEquiv θ).continuous_invFun }
        ξ := by rfl

@[simp]
theorem semidirectTopSubgroupChar_apply (θ : H →* MulAut K) (ξ : PontryaginDual K)
    (x : semidirectNormalSubgroup θ ⊤) :
    semidirectTopSubgroupChar θ ξ x = ξ (x : K ⋊[θ] H).left := by rfl

theorem semidirectTopSubgroupChar_equiv_apply (θ : H →* MulAut K) (ξ : PontryaginDual K)
    (k : K) :
    semidirectTopSubgroupChar θ ξ (semidirectNormalSubgroupTopEquiv θ k) = ξ k := by rfl

@[simp]
theorem semidirectTopSubgroupChar_one (θ : H →* MulAut K) :
    semidirectTopSubgroupChar θ 1 = 1 := by
  ext x
  simp

end CharacterTransport

/-! ### Action modulus factorization and quotient Haar measure (`main.tex:492–512`) -/

section ModulusAndQuotientHaar

variable {K H : Type*} [Group K] [Group H] [TopologicalSpace K] [TopologicalSpace H]
  [IsTopologicalGroup K] [LocallyCompactSpace K] [T2Space K]
  [MeasurableSpace K] [BorelSpace K]
  (θ : H →* MulAut K) [SemidirectProduct.ContinuousAction θ]
  (N : Subgroup K) [N.Normal] [MeasurableSpace (K ⧸ N)] [BorelSpace (K ⧸ N)]

/-- Action modulus factorization across a closed `θ`-invariant normal subgroup `N ≤ K`:
`semidirectActionModulus θ h` factors as the product of the restricted action modulus on `N` and
the induced quotient action modulus on `K ⧸ N`. -/
theorem prop_semidirect_modulus_factorization
    (hθN : ∀ (h : H) (s : N), θ h (s : K) ∈ N) (hN : IsClosed (N : Set K)) (h : H) :
    have : SemidirectProduct.ContinuousAction (semidirectRestrictAction θ N hθN) :=
      semidirectRestrictAction_continuousAction θ N hθN
    have : SemidirectProduct.ContinuousAction (semidirectQuotientAction θ N hθN) :=
      semidirectQuotientAction_continuousAction θ N hθN
    have : LocallyCompactSpace N := hN.locallyCompactSpace
    semidirectActionModulus θ h =
      semidirectActionModulus (semidirectRestrictAction θ N hθN) h *
        semidirectActionModulus (semidirectQuotientAction θ N hθN) h :=
  semidirectActionModulus_restrict_mul_quotient θ N hθN hN h

variable [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
  [MeasurableSpace H] [BorelSpace H]
  [MeasurableSpace (K ⋊[θ] H)] [BorelSpace (K ⋊[θ] H)]
  [MeasurableSpace ((K ⋊[θ] H) ⧸ semidirectNormalSubgroup θ N)]
  [BorelSpace ((K ⋊[θ] H) ⧸ semidirectNormalSubgroup θ N)]

/-- Under `semidirectQuotientEquiv θ N hθN`, the pushforward of the Weil quotient Haar measure
`normalQuotientHaar` on `(K ⋊[θ] H) ⧸ semidirectNormalSubgroup θ N` equals the semidirect left
Haar measure `semidirectHaar` on `(K ⧸ N) ⋊[semidirectQuotientAction θ N hθN] H` built from
`normalQuotientHaar hN μK μN` and `μH`. -/
theorem prop_semidirect_quotient_haar_eq
    (hθN : ∀ (h : H) (s : N), θ h (s : K) ∈ N)
    [MeasurableSpace ((K ⧸ N) ⋊[semidirectQuotientAction θ N hθN] H)]
    [BorelSpace ((K ⧸ N) ⋊[semidirectQuotientAction θ N hθN] H)]
    (hN : IsClosed (N : Set K))
    (μK : Measure K) [μK.IsHaarMeasure] [μK.Regular]
    (μH : Measure H) [μH.IsHaarMeasure]
    (μN : Measure N) [μN.IsHaarMeasure] [μN.Regular] :
    have : SemidirectProduct.ContinuousAction (semidirectQuotientAction θ N hθN) :=
      semidirectQuotientAction_continuousAction θ N hθN
    have : (semidirectNormalSubgroup θ N).Normal :=
      normal_semidirectNormalSubgroup θ N hθN
    let hN' : IsClosed (semidirectNormalSubgroup θ N : Set (K ⋊[θ] H)) :=
      semidirectNormalSubgroup_isClosed θ N hN
    let μN' : Measure (semidirectNormalSubgroup θ N) :=
      Measure.map (semidirectNormalSubgroupEquiv θ N) μN
    have : μN'.IsHaarMeasure :=
      ContinuousMulEquiv.isHaarMeasure_map μN (semidirectNormalSubgroupEquiv θ N)
    have : (semidirectHaar θ μK μH).IsHaarMeasure := semidirectHaar_isHaarMeasure θ μK μH
    have : (semidirectHaar θ μK μH).Regular := semidirectHaar_regular θ μK μH
    have : (normalQuotientHaar hN μK μN).IsHaarMeasure :=
      normalQuotientHaar_isHaarMeasure hN μK μN
    have : (normalQuotientHaar hN μK μN).Regular :=
      normalQuotientHaar_regular hN μK μN
    Measure.map (semidirectQuotientEquiv θ N hθN)
      (normalQuotientHaar hN' (semidirectHaar θ μK μH) μN') =
        semidirectHaar (semidirectQuotientAction θ N hθN) (normalQuotientHaar hN μK μN) μH :=
  normalQuotientHaar_semidirectQuotientEquiv θ N hθN hN μK μH μN

end ModulusAndQuotientHaar

/-! ### Semidirect covariance identity and quotient `L^p` norm (`main.tex:514–521`) -/

section CovarianceAndLpNorm

variable {K H : Type*} [Group K] [Group H] [TopologicalSpace K] [TopologicalSpace H]

private lemma mk_mul_sub_eq (θ : H →* MulAut K) (N : Subgroup K)
    (hθN : ∀ (h : H) (s : N), θ h (s : K) ∈ N) (h : H) (k : K) (s : N) :
    (⟨k * (s : K), h⟩ : K ⋊[θ] H) =
      ⟨k, h⟩ * (semidirectNormalSubgroupEquiv θ N
        (semidirectRestrictAction θ N hθN h⁻¹ s) : K ⋊[θ] H) := by
  ext
  · change k * (s : K) = k * θ h (θ h⁻¹ (s : K))
    rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
  · simp

/-- General coset covariance identity on `K ⋊[θ] H`: for a `θ`-invariant subgroup `N ≤ K` and
`ψ ∈ CovariantSpace (K ⋊[θ] H) (semidirectNormalSubgroup θ N) (semidirectSubgroupChar θ N ξ)`,
multiplying the `K`-coordinate on the right by `s ∈ N` multiplies `ψ ⟨k, h⟩` by
`ξ (semidirectRestrictAction θ N hθN h⁻¹ s)`. -/
theorem eq_main_cov_prop_mul (θ : H →* MulAut K) (N : Subgroup K)
    (hθN : ∀ (h : H) (s : N), θ h (s : K) ∈ N) (ξ : PontryaginDual N)
    (ψ : CovariantSpace (K ⋊[θ] H) (semidirectNormalSubgroup θ N) (semidirectSubgroupChar θ N ξ))
    (h : H) (k : K) (s : N) :
    ψ ⟨k * (s : K), h⟩ = (ξ (semidirectRestrictAction θ N hθN h⁻¹ s) : ℂ) * ψ ⟨k, h⟩ := by
  rw [mk_mul_sub_eq θ N hθN h k s, ψ.isCovariant, semidirectSubgroupChar_equiv_apply]

/-- Semidirect covariance reduction on `H × N`: for a `θ`-invariant subgroup `N ≤ K`, character
`ξ : PontryaginDual N`, and covariant function `ψ`, evaluating at `⟨s, h⟩` yields
`ξ (semidirectRestrictAction θ N hθN h⁻¹ s) * ψ ⟨1, h⟩`. -/
theorem eq_main_cov_prop (θ : H →* MulAut K) (N : Subgroup K)
    (hθN : ∀ (h : H) (s : N), θ h (s : K) ∈ N) (ξ : PontryaginDual N)
    (ψ : CovariantSpace (K ⋊[θ] H) (semidirectNormalSubgroup θ N) (semidirectSubgroupChar θ N ξ))
    (h : H) (s : N) :
    ψ ⟨(s : K), h⟩ = (ξ (semidirectRestrictAction θ N hθN h⁻¹ s) : ℂ) * ψ ⟨1, h⟩ := by
  simpa using eq_main_cov_prop_mul θ N hθN ξ ψ h 1 s

/-- Covariance reduction in the full-subgroup case `N = ⊤`: every `ψ` covariant along
`semidirectNormalSubgroup θ ⊤` with respect to `semidirectTopSubgroupChar θ ξ` satisfies
`ψ ⟨k, h⟩ = ξ (θ h⁻¹ k) * ψ ⟨1, h⟩`. -/
theorem eq_main_cov_prop_top (θ : H →* MulAut K) (ξ : PontryaginDual K)
    (ψ : CovariantSpace (K ⋊[θ] H) (semidirectNormalSubgroup θ ⊤) (semidirectTopSubgroupChar θ ξ))
    (h : H) (k : K) :
    ψ ⟨k, h⟩ = (ξ (θ h⁻¹ k) : ℂ) * ψ ⟨1, h⟩ := by
  have hmul : (⟨k, h⟩ : K ⋊[θ] H) =
      ⟨1, h⟩ * (semidirectNormalSubgroupTopEquiv θ (θ h⁻¹ k) : K ⋊[θ] H) := by
    ext
    · change k = 1 * θ h (θ h⁻¹ k)
      rw [one_mul, ← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
    · simp
  rw [hmul, ψ.isCovariant ⟨1, h⟩ (semidirectNormalSubgroupTopEquiv θ (θ h⁻¹ k)),
    semidirectTopSubgroupChar_equiv_apply]

/-- Right `N`-invariance of the norm `k ↦ ‖ψ ⟨k, h⟩‖` for any function `ψ` covariant along
`semidirectNormalSubgroup θ N` when `N ≤ K` is `θ`-invariant. -/
theorem norm_semidirect_mul_subgroup (θ : H →* MulAut K) (N : Subgroup K)
    (hθN : ∀ (h : H) (s : N), θ h (s : K) ∈ N) {ξ : PontryaginDual (semidirectNormalSubgroup θ N)}
    (ψ : CovariantSpace (K ⋊[θ] H) (semidirectNormalSubgroup θ N) ξ) (h : H) (k : K) (s : N) :
    ‖ψ ⟨k * (s : K), h⟩‖ = ‖ψ ⟨k, h⟩‖ := by
  rw [mk_mul_sub_eq θ N hθN h k s, ψ.norm_mul_subgroup]

/-- Right `N`-invariance of `k ↦ ‖ψ ⟨k, h⟩‖ ^ p` along `K` for `ψ` covariant with respect to
`semidirectNormalSubgroup θ N`. -/
theorem norm_semidirect_mul_subgroup_rpow (θ : H →* MulAut K) (N : Subgroup K)
    (hθN : ∀ (h : H) (s : N), θ h (s : K) ∈ N) (p : ℝ)
    {ξ : PontryaginDual (semidirectNormalSubgroup θ N)}
    (ψ : CovariantSpace (K ⋊[θ] H) (semidirectNormalSubgroup θ N) ξ) (h : H) (k : K) (s : N) :
    ‖ψ ⟨k * (s : K), h⟩‖ ^ p = ‖ψ ⟨k, h⟩‖ ^ p := by
  rw [norm_semidirect_mul_subgroup θ N hθN ψ h k s]

/-- Explicit iterated integral formula for the `p`-th power of the quotient `L^p` norm
`covariantLpNorm` on `K ⋊[θ] H` modulo a closed normal `θ`-invariant subgroup `N ≤ K`. -/
theorem semidirect_covariantLpNorm_rpow
    [IsTopologicalGroup K] [IsTopologicalGroup H]
    [LocallyCompactSpace K] [LocallyCompactSpace H] [T2Space K] [T2Space H]
    [MeasurableSpace K] [MeasurableSpace H] [BorelSpace K] [BorelSpace H]
    (θ : H →* MulAut K) [SemidirectProduct.ContinuousAction θ]
    (N : Subgroup K) [N.Normal] [MeasurableSpace (K ⧸ N)] [BorelSpace (K ⧸ N)]
    [MeasurableSpace (K ⋊[θ] H)] [BorelSpace (K ⋊[θ] H)]
    [MeasurableSpace ((K ⋊[θ] H) ⧸ semidirectNormalSubgroup θ N)]
    [BorelSpace ((K ⋊[θ] H) ⧸ semidirectNormalSubgroup θ N)]
    (hθN : ∀ (h : H) (s : N), θ h (s : K) ∈ N)
    [MeasurableSpace ((K ⧸ N) ⋊[semidirectQuotientAction θ N hθN] H)]
    [BorelSpace ((K ⧸ N) ⋊[semidirectQuotientAction θ N hθN] H)]
    (hN : IsClosed (N : Set K))
    (μK : Measure K) [μK.IsHaarMeasure] [μK.Regular]
    (μH : Measure H) [μH.IsHaarMeasure]
    (μN : Measure N) [μN.IsHaarMeasure] [μN.Regular]
    {ξ : PontryaginDual (semidirectNormalSubgroup θ N)} {p : ℝ} (hp : 0 < p)
    (ψ : CovariantSpace (K ⋊[θ] H) (semidirectNormalSubgroup θ N) ξ) :
    have : SemidirectProduct.ContinuousAction (semidirectQuotientAction θ N hθN) :=
      semidirectQuotientAction_continuousAction θ N hθN
    have : (semidirectNormalSubgroup θ N).Normal := normal_semidirectNormalSubgroup θ N hθN
    let hN' : IsClosed (semidirectNormalSubgroup θ N : Set (K ⋊[θ] H)) :=
      semidirectNormalSubgroup_isClosed θ N hN
    let μN' : Measure (semidirectNormalSubgroup θ N) :=
      Measure.map (semidirectNormalSubgroupEquiv θ N) μN
    have : μN'.IsHaarMeasure :=
      ContinuousMulEquiv.isHaarMeasure_map μN (semidirectNormalSubgroupEquiv θ N)
    have : (semidirectHaar θ μK μH).IsHaarMeasure := semidirectHaar_isHaarMeasure θ μK μH
    (covariantLpNorm hN' (semidirectHaar θ μK μH) μN' p ψ) ^ p =
      ∫ h : H, (semidirectActionModulus (semidirectQuotientAction θ N hθN) h : ℝ) *
        ∫ q : K ⧸ N, descendCoset (fun k : K ↦ ‖ψ ⟨k, h⟩‖ ^ p)
          (norm_semidirect_mul_subgroup_rpow θ N hθN p ψ h) q
            ∂(normalQuotientHaar hN μK μN) ∂μH := by
  intro hactQ hnormN' hN' μN' hμN' hG_haar
  have : T2Space (K ⧸ N) := by
    rw [t2_iff_isClosed_diagonal, ← ((QuotientGroup.isOpenQuotientMap_mk (N := N)).prodMap
      (QuotientGroup.isOpenQuotientMap_mk (N := N))).isQuotientMap.isClosed_preimage]
    have hpre : (Prod.map (QuotientGroup.mk : K → K ⧸ N) QuotientGroup.mk) ⁻¹'
        Set.diagonal (K ⧸ N) = (fun p : K × K ↦ p.1⁻¹ * p.2) ⁻¹' (N : Set K) := by
      ext ⟨a, b⟩; simp [Set.mem_diagonal_iff, QuotientGroup.eq]
    rw [hpre]; exact hN.preimage (continuous_fst.inv.mul continuous_snd)
  have hνK_haar : (normalQuotientHaar hN μK μN).IsHaarMeasure :=
    normalQuotientHaar_isHaarMeasure hN μK μN
  let e := semidirectQuotientEquiv θ N hθN
  let Ψ : (K ⧸ N) ⋊[semidirectQuotientAction θ N hθN] H → ℝ :=
    fun y ↦ covariantAbsPow hN' p hp ψ (e.symm y)
  have hΨc : Continuous Ψ := (covariantAbsPow hN' p hp ψ).continuous.comp e.symm.continuous
  have hΨs : HasCompactSupport Ψ :=
    (covariantAbsPow hN' p hp ψ).hasCompactSupport.comp_homeomorph e.symm.toHomeomorph
  have hchg : ∫ x, covariantAbsPow hN' p hp ψ x
        ∂(normalQuotientHaar hN' (semidirectHaar θ μK μH) μN') =
      ∫ y, Ψ y ∂(Measure.map e (normalQuotientHaar hN' (semidirectHaar θ μK μH) μN')) := by
    rw [integral_map (φ := ⇑e) (ContinuousMapClass.map_continuous e).measurable.aemeasurable
      hΨc.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [Ψ])
  rw [covariantLpNorm_rpow_eq hN' (semidirectHaar θ μK μH) μN' hp ψ, hchg]
  dsimp only [μN']
  rw [prop_semidirect_quotient_haar_eq θ N hθN hN μK μH μN,
    integral_semidirectHaar_of_hasCompactSupport (semidirectQuotientAction θ N hθN)
      (normalQuotientHaar hN μK μN) μH hΨc hΨs]
  refine integral_congr_ae (ae_of_all _ fun h ↦ ?_)
  dsimp only [Ψ, e]; congr 1
  refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
  dsimp only
  induction q using QuotientGroup.induction_on with
  | H k => rw [semidirectQuotientEquiv_symm_apply, covariantAbsPow_mk, descendCoset_mk]

end CovarianceAndLpNorm

/-! ### Semidirect convolution formula and the full-subgroup case `N = K` (`main.tex:522–545`) -/

section ConvolutionDef

variable {K H : Type*} [Group K] [Group H] [TopologicalSpace K] [TopologicalSpace H]
  [IsTopologicalGroup K] [LocallyCompactSpace K] [MeasurableSpace K] [MeasurableSpace H]
  [BorelSpace K] (θ : H →* MulAut K) [SemidirectProduct.ContinuousAction θ]

/-- Iterated integral expression for the semidirect convolution `(f * ψ)(a, b)` on `K ⋊[θ] H` at
the pair `(a, b) ∈ H × K` corresponding to `⟨b, a⟩ ∈ K ⋊[θ] H`. -/
noncomputable def semidirectCovConvFun (μK : Measure K) (μH : Measure H)
    (f ψ : K ⋊[θ] H → ℂ) (a : H) (b : K) : ℂ :=
  ∫ h : H, (semidirectActionModulus θ h : ℝ) •
    ∫ k : K, f ⟨k, h⟩ * ψ ⟨θ h⁻¹ (k⁻¹ * b), h⁻¹ * a⟩ ∂μK ∂μH

theorem semidirectCovConvFun_def (μK : Measure K) (μH : Measure H) (f ψ : K ⋊[θ] H → ℂ) :
    semidirectCovConvFun θ μK μH f ψ = fun a b ↦
      ∫ h : H, (semidirectActionModulus θ h : ℝ) •
        ∫ k : K, f ⟨k, h⟩ * ψ ⟨θ h⁻¹ (k⁻¹ * b), h⁻¹ * a⟩ ∂μK ∂μH := by rfl

@[simp]
theorem semidirectCovConvFun_apply (μK : Measure K) (μH : Measure H)
    (f ψ : K ⋊[θ] H → ℂ) (a : H) (b : K) :
    semidirectCovConvFun θ μK μH f ψ a b =
      ∫ h : H, (semidirectActionModulus θ h : ℝ) •
        ∫ k : K, f ⟨k, h⟩ * ψ ⟨θ h⁻¹ (k⁻¹ * b), h⁻¹ * a⟩ ∂μK ∂μH := by rfl

end ConvolutionDef

section SectionExtensionTop

variable {K H : Type*} [Group K] [Group H] [TopologicalSpace K] [TopologicalSpace H]
  [ContinuousInv H] (θ : H →* MulAut K) [SemidirectProduct.ContinuousAction θ]

/-- Canonical extension of a compactly supported continuous function `g ∈ C_c(H, ℂ)` to an element
of `CovariantSpace (K ⋊[θ] H) (semidirectNormalSubgroup θ ⊤) (semidirectTopSubgroupChar θ ξ)`
defined by `⟨k, h⟩ ↦ ξ (θ h⁻¹ k) * g h`. -/
noncomputable def covariantOfSectionTop (ξ : PontryaginDual K) (g : C_c(H, ℂ)) :
    CovariantSpace (K ⋊[θ] H) (semidirectNormalSubgroup θ ⊤) (semidirectTopSubgroupChar θ ξ) where
  toContinuousMap :=
    { toFun := fun x ↦ (ξ (θ x.right⁻¹ x.left) : ℂ) * g x.right
      continuous_toFun :=
        (continuous_subtype_val.comp (ξ.continuous.comp
          (SemidirectProduct.continuous_right.inv.semidirectAction
            SemidirectProduct.continuous_left))).mul
          (g.continuous.comp SemidirectProduct.continuous_right) }
  hasCompactQuotientSupport' := by
    let ι : H → (K ⋊[θ] H) ⧸ semidirectNormalSubgroup θ ⊤ :=
      fun h ↦ ((⟨1, h⟩ : K ⋊[θ] H) : (K ⋊[θ] H) ⧸ semidirectNormalSubgroup θ ⊤)
    have hι : Continuous ι :=
      QuotientGroup.continuous_mk.comp (SemidirectProduct.continuous_mk continuous_const
        continuous_id)
    refine ⟨ι '' tsupport g, g.hasCompactSupport.image hι, fun x hx ↦ ?_⟩
    have hmk : (x : (K ⋊[θ] H) ⧸ semidirectNormalSubgroup θ ⊤) = ι x.right := by
      rw [QuotientGroup.eq, semidirectNormalSubgroup_mem]
      exact ⟨Subgroup.mem_top _, by simp⟩
    have hg0 : g x.right = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hmk ▸ ⟨x.right, hm, rfl⟩)
    change (ξ (θ x.right⁻¹ x.left) : ℂ) * g x.right = 0
    rw [hg0, mul_zero]
  isCovariant' x s := by
    change (ξ (θ (x * (s : K ⋊[θ] H)).right⁻¹ (x * (s : K ⋊[θ] H)).left) : ℂ) *
        g (x * (s : K ⋊[θ] H)).right =
      (semidirectTopSubgroupChar θ ξ s : ℂ) * ((ξ (θ x.right⁻¹ x.left) : ℂ) * g x.right)
    have hr : (x * (s : K ⋊[θ] H)).right = x.right := by
      change x.right * (s : K ⋊[θ] H).right = x.right; rw [s.2.2, mul_one]
    have hl : θ x.right⁻¹ (x * (s : K ⋊[θ] H)).left =
        θ x.right⁻¹ x.left * (s : K ⋊[θ] H).left := by
      change θ x.right⁻¹ (x.left * θ x.right (s : K ⋊[θ] H).left) = _
      rw [map_mul, ← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply]
    rw [hr, hl, map_mul, Circle.coe_mul, semidirectTopSubgroupChar_apply]; ring

theorem covariantOfSectionTop_def (ξ : PontryaginDual K) (g : C_c(H, ℂ)) :
    (covariantOfSectionTop θ ξ g : K ⋊[θ] H → ℂ) =
      fun x ↦ (ξ (θ x.right⁻¹ x.left) : ℂ) * g x.right := by rfl

@[simp]
theorem covariantOfSectionTop_apply (ξ : PontryaginDual K) (g : C_c(H, ℂ)) (x : K ⋊[θ] H) :
    covariantOfSectionTop θ ξ g x = (ξ (θ x.right⁻¹ x.left) : ℂ) * g x.right := by rfl

theorem covariantOfSectionTop_mk (ξ : PontryaginDual K) (g : C_c(H, ℂ)) (k : K) (h : H) :
    covariantOfSectionTop θ ξ g ⟨k, h⟩ = (ξ (θ h⁻¹ k) : ℂ) * g h := by rfl

theorem covariantOfSectionTop_ne_zero (ξ : PontryaginDual K) {g : C_c(H, ℂ)} (hg : g ≠ 0) :
    covariantOfSectionTop θ ξ g ≠ 0 := by
  intro h0; apply hg; ext h
  have hev := congrArg (fun ψ : CovariantSpace (K ⋊[θ] H) (semidirectNormalSubgroup θ ⊤)
      (semidirectTopSubgroupChar θ ξ) ↦ ψ ⟨1, h⟩) h0
  simpa using hev

end SectionExtensionTop

section ConvolutionAndFullSubgroup

variable {K H : Type*} [Group K] [Group H] [TopologicalSpace K] [TopologicalSpace H]
  [T2Space K] [T2Space H] [IsTopologicalGroup K] [IsTopologicalGroup H]
  [LocallyCompactSpace K] [LocallyCompactSpace H]
  [MeasurableSpace K] [MeasurableSpace H] [BorelSpace K] [BorelSpace H]
  (θ : H →* MulAut K) [SemidirectProduct.ContinuousAction θ]

/-- Iterated integral formula for the convolution of `f ∈ C_c(K ⋊[θ] H, ℂ)` with any continuous
function `ψ : K ⋊[θ] H → ℂ` with respect to `semidirectHaar θ μK μH`. -/
theorem eq_semidirect_conv_of_continuous [MeasurableSpace (K ⋊[θ] H)] [BorelSpace (K ⋊[θ] H)]
    (μK : Measure K) [μK.IsHaarMeasure] [μK.Regular] (μH : Measure H) [μH.IsHaarMeasure]
    (f : C_c(K ⋊[θ] H, ℂ)) {ψ : K ⋊[θ] H → ℂ} (hψ : Continuous ψ) (a : H) (b : K) :
    ∫ x : K ⋊[θ] H, f x * ψ (x⁻¹ * ⟨b, a⟩) ∂(semidirectHaar θ μK μH) =
      semidirectCovConvFun θ μK μH f ψ a b := by
  let g : K ⋊[θ] H → ℂ := fun x ↦ f x * ψ (x⁻¹ * ⟨b, a⟩)
  have hgc : Continuous g := f.continuous.mul (hψ.comp (continuous_inv.mul continuous_const))
  have hgs : HasCompactSupport g := f.hasCompactSupport.mul_right
  rw [integral_semidirectHaar_of_hasCompactSupport_complex θ μK μH hgc hgs,
    semidirectCovConvFun_apply]
  refine integral_congr_ae (ae_of_all _ fun h ↦ ?_)
  dsimp only [g]; congr 1
  refine integral_congr_ae (ae_of_all _ fun k ↦ ?_)
  dsimp only
  have hinv_mul : ((⟨k, h⟩ : K ⋊[θ] H)⁻¹ * ⟨b, a⟩) = ⟨θ h⁻¹ (k⁻¹ * b), h⁻¹ * a⟩ := by
    ext
    · simp [SemidirectProduct.mul_left, SemidirectProduct.inv_left,
        SemidirectProduct.inv_right, map_mul]
    · simp
  rw [hinv_mul]

/-- Explicit iterated integral formula for the convolution `f * ψ` at `⟨b, a⟩ ∈ K ⋊[θ] H` when
`f ∈ C_c(K ⋊[θ] H, ℂ)` and `ψ ∈ CovariantSpace (K ⋊[θ] H) (semidirectNormalSubgroup θ N) ξ`. -/
theorem eq_semidirect_conv [MeasurableSpace (K ⋊[θ] H)] [BorelSpace (K ⋊[θ] H)]
    (μK : Measure K) [μK.IsHaarMeasure] [μK.Regular] (μH : Measure H) [μH.IsHaarMeasure]
    {N : Subgroup K} {ξ : PontryaginDual (semidirectNormalSubgroup θ N)} (f : C_c(K ⋊[θ] H, ℂ))
    (ψ : CovariantSpace (K ⋊[θ] H) (semidirectNormalSubgroup θ N) ξ) (a : H) (b : K) :
    ∫ x : K ⋊[θ] H, f x * ψ (x⁻¹ * ⟨b, a⟩) ∂(semidirectHaar θ μK μH) =
      semidirectCovConvFun θ μK μH f ψ a b :=
  eq_semidirect_conv_of_continuous θ μK μH f ψ.continuous a b

/-- Explicit convolution formula in the case `N = K` (`semidirectNormalSubgroup θ ⊤`): for
`ξ : PontryaginDual K`, `f ∈ C_c(K ⋊[θ] H, ℂ)`, and
`ψ ∈ CovariantSpace (K ⋊[θ] H) (semidirectNormalSubgroup θ ⊤) (semidirectTopSubgroupChar θ ξ)`,
the character factor `ξ (θ a⁻¹ b)` pulls out of the iterated integral over `H` and `K`. -/
theorem prop_Jxi_K [MeasurableSpace (K ⋊[θ] H)] [BorelSpace (K ⋊[θ] H)]
    (μK : Measure K) [μK.IsHaarMeasure] [μK.Regular] (μH : Measure H) [μH.IsHaarMeasure]
    (ξ : PontryaginDual K) (f : C_c(K ⋊[θ] H, ℂ))
    (ψ : CovariantSpace (K ⋊[θ] H) (semidirectNormalSubgroup θ ⊤) (semidirectTopSubgroupChar θ ξ))
    (a : H) (b : K) :
    ∫ x : K ⋊[θ] H, f x * ψ (x⁻¹ * ⟨b, a⟩) ∂(semidirectHaar θ μK μH) =
      (ξ (θ a⁻¹ b) : ℂ) * ∫ h : H, (semidirectActionModulus θ h : ℝ) •
        ∫ k : K, f ⟨k, h⟩ * ψ ⟨1, h⁻¹ * a⟩ * starRingEnd ℂ (ξ (θ a⁻¹ k) : ℂ) ∂μK ∂μH := by
  rw [eq_semidirect_conv θ μK μH f ψ a b, semidirectCovConvFun_apply]
  have hstep : ∀ (h : H) (k : K),
      f ⟨k, h⟩ * ψ ⟨θ h⁻¹ (k⁻¹ * b), h⁻¹ * a⟩ =
        (ξ (θ a⁻¹ b) : ℂ) *
          (f ⟨k, h⟩ * ψ ⟨1, h⁻¹ * a⟩ * starRingEnd ℂ (ξ (θ a⁻¹ k) : ℂ)) := fun h k ↦ by
    rw [eq_main_cov_prop_top θ ξ ψ (h⁻¹ * a) (θ h⁻¹ (k⁻¹ * b))]
    have hact : θ (h⁻¹ * a)⁻¹ (θ h⁻¹ (k⁻¹ * b)) = θ a⁻¹ k⁻¹ * θ a⁻¹ b := by
      rw [mul_inv_rev, inv_inv]
      change (θ (a⁻¹ * h) * θ h⁻¹) (k⁻¹ * b) = θ a⁻¹ k⁻¹ * θ a⁻¹ b
      rw [← map_mul, mul_assoc, mul_inv_cancel, mul_one, map_mul]
    have hconj : ((ξ (θ a⁻¹ k⁻¹) : Circle) : ℂ) = starRingEnd ℂ (ξ (θ a⁻¹ k) : ℂ) := by
      rw [map_inv, map_inv, Circle.coe_inv_eq_conj]
    rw [hact, map_mul, Circle.coe_mul, hconj]; ring
  have houter : ∀ h : H,
      (semidirectActionModulus θ h : ℝ) •
          ∫ k : K, f ⟨k, h⟩ * ψ ⟨θ h⁻¹ (k⁻¹ * b), h⁻¹ * a⟩ ∂μK =
        (ξ (θ a⁻¹ b) : ℂ) * ((semidirectActionModulus θ h : ℝ) •
          ∫ k : K, f ⟨k, h⟩ * ψ ⟨1, h⁻¹ * a⟩ * starRingEnd ℂ (ξ (θ a⁻¹ k) : ℂ) ∂μK) := fun h ↦ by
    simp_rw [hstep h]; rw [integral_const_mul, mul_smul_comm]
  simp_rw [houter]
  exact integral_const_mul (ξ (θ a⁻¹ b) : ℂ) _

end ConvolutionAndFullSubgroup

/-! ### Non-unimodular concrete witness (`ax + b` group) -/

section ConcreteWitness

/-- Non-unimodular semidirect product witness on `Multiplicative ℝ ⋊[affineRealAction]
Multiplicative ℝ`: exhibits a nontrivial character `ξ : PontryaginDual (Multiplicative ℝ)` and a
nonzero covariant function `ψ` satisfying `eq_main_cov_prop_top` while the action modulus is
non-trivial. -/
theorem witness_semidirect_covariant_affine_real :
    have : SemidirectProduct.ContinuousAction affineRealAction := continuousAction_affineRealAction
    ∃ (ξ : PontryaginDual (Multiplicative ℝ))
      (ψ : CovariantSpace (Multiplicative ℝ ⋊[affineRealAction] Multiplicative ℝ)
        (semidirectNormalSubgroup affineRealAction ⊤)
        (semidirectTopSubgroupChar affineRealAction ξ)),
      ξ ≠ 1 ∧ ψ ≠ 0 ∧ semidirectActionModulus affineRealAction (Multiplicative.ofAdd 1) ≠ 1 ∧
        ∀ (a b : ℝ), ψ ⟨Multiplicative.ofAdd b, Multiplicative.ofAdd a⟩ =
          (ξ (Multiplicative.ofAdd (Real.exp (-a) * b)) : ℂ) * ψ ⟨1, Multiplicative.ofAdd a⟩ := by
  have _ : SemidirectProduct.ContinuousAction affineRealAction := continuousAction_affineRealAction
  let ξ : PontryaginDual (Multiplicative ℝ) :=
    { toFun := fun x ↦ Circle.exp (Multiplicative.toAdd x)
      map_one' := by simp
      map_mul' := fun x y ↦ by simp [Circle.exp_add]
      continuous_toFun := Circle.exp.continuous.comp continuous_toAdd }
  have hξ_ne : ξ ≠ 1 := fun h1 ↦ by
    have hpi : (ξ (Multiplicative.ofAdd Real.pi) : ℂ) = 1 := by rw [h1]; simp
    have hexp : (ξ (Multiplicative.ofAdd Real.pi) : ℂ) = -1 := by
      change (Circle.exp Real.pi : ℂ) = -1; simp [Circle.coe_exp, Complex.exp_pi_mul_I]
    rw [hexp] at hpi; norm_num at hpi
  let tent : Multiplicative ℝ → ℂ := fun x ↦ ((max (1 - |Multiplicative.toAdd x|) 0 : ℝ) : ℂ)
  have htent_cont : Continuous tent :=
    Complex.continuous_ofReal.comp
      ((continuous_const.sub (continuous_abs.comp continuous_toAdd)).max continuous_const)
  have htent_supp : HasCompactSupport tent := by
    refine HasCompactSupport.intro' (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
      (isClosed_Icc (α := ℝ)) fun x hx ↦ ?_
    have habs : 1 ≤ |Multiplicative.toAdd x| := by
      by_contra hlt; push Not at hlt
      exact hx (abs_lt.mp hlt |>.imp le_of_lt le_of_lt)
    simp [tent, sub_nonpos.mpr habs]
  let g : C_c(Multiplicative ℝ, ℂ) := ⟨⟨tent, htent_cont⟩, htent_supp⟩
  have hg_ne : g ≠ 0 := fun hg0 ↦ by
    have h1 := congrArg (fun φ : C_c(Multiplicative ℝ, ℂ) ↦ φ 1) hg0; simp [g, tent] at h1
  refine ⟨ξ, covariantOfSectionTop affineRealAction ξ g, hξ_ne,
    covariantOfSectionTop_ne_zero affineRealAction ξ hg_ne,
    witness_semidirectHaar_affine_real.2, fun a b ↦ ?_⟩
  have hcov := eq_main_cov_prop_top affineRealAction ξ
    (covariantOfSectionTop affineRealAction ξ g) (Multiplicative.ofAdd a) (Multiplicative.ofAdd b)
  rwa [← ofAdd_neg, affineRealAction_apply] at hcov

end ConcreteWitness

end

end Papers.arxiv_2103_04929
