module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Lassak, "A note on some
   generalizations of Monge's theorem", arXiv:2104.06343, https://arxiv.org/abs/2104.06343.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.Basis
public import Mathlib.LinearAlgebra.AffineSpace.Dimension
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import PaperLib.Combinatorics.Polytope.CubeCover.AffineHyperplane
public import PaperLib.Geometry.Hyperbolic.KleinBall
public import PaperLib.Geometry.Sphere.GreatSubsphere

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Shared Definitions and Geometric Primitives for Generalizations of Monge's Theorem

This module provides shared definitions and canonical carrier bridges for the formalization of
Marek Lassak's note *A note on some generalizations of Monge's theorem* (`arXiv:2104.06343v2`):

* Cocycle ratio splitting (`exists_real_ratio_div_eq_iff`) for pairwise ratios
  $\lambda_{ij} = c_i / c_j$ ($i < j$).
* Euclidean zero-locus hyperplanes (`zeroLocus`) bridging to `AffineSubspace.IsHyperplane`, and
  Euclidean homotheties (`IsHomothetyWith`, `IsHomothety`, `IsGtOneHomothety`).
* Spherical geodesic primitives (`sphericalGreatCircle`, `IsSphericalBetween`, `sphericalRatio`,
  `IsSphericalHomothetyWith`) built on `Metric.sphericalDist 1` and `Metric.IsGreatSubsphere`.
* Hyperbolic geodesic primitives (`IsHyperbolicHyperplane`, `hyperbolicGeodesic`,
  `IsHyperbolicBetween`, `hyperbolicRatio`, `IsHyperbolicHomothetyWith`) built on
  `TauCeti.HyperboloidSpace`.

## Main declarations

* `Papers.arxiv_2104_06343.exists_real_ratio_div_eq_iff`
* `Papers.arxiv_2104_06343.zeroLocus`
* `Papers.arxiv_2104_06343.IsHomothetyWith`, `Papers.arxiv_2104_06343.IsHomothety`,
  `Papers.arxiv_2104_06343.IsGtOneHomothety`
* `Papers.arxiv_2104_06343.sphericalGreatCircle`, `Papers.arxiv_2104_06343.IsSphericalBetween`,
  `Papers.arxiv_2104_06343.sphericalRatio`, `Papers.arxiv_2104_06343.IsSphericalHomothetyWith`
* `Papers.arxiv_2104_06343.IsHyperbolicHyperplane`,
  `Papers.arxiv_2104_06343.hyperbolicGeodesic`,
  `Papers.arxiv_2104_06343.IsHyperbolicBetween`, `Papers.arxiv_2104_06343.hyperbolicRatio`,
  `Papers.arxiv_2104_06343.IsHyperbolicHomothetyWith`

## Source correspondence

* `MongeV2.TEX`, Sections 2–3 (see
  `Papers/arxiv_2104_06343/README.md` for formalization notes).
-/

public section

noncomputable section

open Metric Set
open scoped Affine RealInnerProductSpace

namespace AffineSubspace
export PaperLib.AffineSubspace (IsHyperplane)
end AffineSubspace

namespace Papers.arxiv_2104_06343

/-! ### Cocycle Ratio Characterization -/

/-- A family of nonzero real ratios `lam i j hij` for `i < j` in `Fin (n + 1)` splits as
`lam i j hij = c i / c j` for nonzero weights `c : Fin (n + 1) → ℝ` if and only if
`lam i j hij⁻¹ * lam i k _ * lam j k hjk⁻¹ = 1` for all `i < j < k`. -/
theorem exists_real_ratio_div_eq_iff {n : ℕ}
    (lam : ∀ (i j : Fin (n + 1)), i < j → ℝ)
    (hlam : ∀ (i j : Fin (n + 1)) (hij : i < j), lam i j hij ≠ 0) :
    (∃ c : Fin (n + 1) → ℝ, (∀ i, c i ≠ 0) ∧
      ∀ (i j : Fin (n + 1)) (hij : i < j), lam i j hij = c i / c j) ↔
      ∀ (i j k : Fin (n + 1)) (hij : i < j) (hjk : j < k),
        (lam i j hij)⁻¹ * lam i k (hij.trans hjk) * (lam j k hjk)⁻¹ = 1 := by
  constructor
  · rintro ⟨c, hc, hdiv⟩ i j k hij hjk
    rw [hdiv i j hij, hdiv i k (hij.trans hjk), hdiv j k hjk]
    have hi : c i ≠ 0 := hc i
    have hj : c j ≠ 0 := hc j
    have hk : c k ≠ 0 := hc k
    field_simp
  · intro hcoc
    let c : Fin (n + 1) → ℝ := fun i ↦
      if h0 : (0 : Fin (n + 1)) < i then (lam 0 i h0)⁻¹ else 1
    have hc : ∀ i, c i ≠ 0 := by
      intro i
      dsimp only [c]
      split_ifs with h0
      · exact inv_ne_zero (hlam 0 i h0)
      · exact one_ne_zero
    refine ⟨c, hc, fun i j hij ↦ ?_⟩
    have hj0 : (0 : Fin (n + 1)) < j := lt_of_le_of_lt (Fin.zero_le i) hij
    by_cases hi0 : (0 : Fin (n + 1)) < i
    · have hc_i : c i = (lam 0 i hi0)⁻¹ := by simp only [c, hi0, ↓reduceDIte]
      have hc_j : c j = (lam 0 j hj0)⁻¹ := by simp only [c, hj0, ↓reduceDIte]
      have hrel := hcoc 0 i j hi0 hij
      have h0i : lam 0 i hi0 ≠ 0 := hlam 0 i hi0
      have h0j : lam 0 j hj0 ≠ 0 := hlam 0 j hj0
      have hij' : lam i j hij ≠ 0 := hlam i j hij
      rw [hc_i, hc_j]
      calc lam i j hij
          = lam i j hij * ((lam 0 i hi0)⁻¹ * lam 0 j hj0 * (lam i j hij)⁻¹) := by
            rw [hrel, mul_one]
        _ = (lam 0 i hi0)⁻¹ / (lam 0 j hj0)⁻¹ := by
            field_simp
    · have hi_eq : i = 0 := le_antisymm (not_lt.mp hi0) (Fin.zero_le i)
      subst hi_eq
      have hc_0 : c 0 = 1 := by simp only [c, lt_irrefl, ↓reduceDIte]
      have hc_j : c j = (lam 0 j hj0)⁻¹ := by simp only [c, hj0, ↓reduceDIte]
      rw [hc_0, hc_j, one_div, inv_inv]

/-! ### Affine Hyperplanes and Homotheties -/

section Affine

variable {V P : Type*} [AddCommGroup V] [Module ℝ V] [AffineSpace V P]

private lemma coe_nonempty_of_ne_bot {s : AffineSubspace ℝ P} (hne : s ≠ ⊥) :
    (s : Set P).Nonempty := by
  rw [← AffineSubspace.finDim_ne_bot_iff, ne_eq, AffineSubspace.finDim_eq_bot_iff]
  exact hne

/-- The zero locus `{x : P | f x = 0}` of an affine functional `f : P →ᵃ[ℝ] ℝ` as an
`AffineSubspace ℝ P`. -/
@[expose]
def zeroLocus (f : P →ᵃ[ℝ] ℝ) : AffineSubspace ℝ P where
  carrier := {x : P | f x = 0}
  smul_vsub_vadd_mem' := by
    intro c p₁ p₂ p₃ hp₁ hp₂ hp₃
    change f (c • (p₁ -ᵥ p₂) +ᵥ p₃) = 0
    rw [f.map_vadd, map_smul, f.linear_apply_vsub]
    simp only [Set.mem_ofPred_eq] at hp₁ hp₂ hp₃
    simp [hp₁, hp₂, hp₃]

@[simp]
theorem mem_zeroLocus {f : P →ᵃ[ℝ] ℝ} {x : P} : x ∈ zeroLocus f ↔ f x = 0 :=
  Iff.rfl

/-- If `zeroLocus f` is nonempty, then its direction is `LinearMap.ker f.linear`. -/
theorem direction_zeroLocus {f : P →ᵃ[ℝ] ℝ} (hne : (zeroLocus f : Set P).Nonempty) :
    (zeroLocus f).direction = LinearMap.ker f.linear := by
  obtain ⟨p₀, hp₀⟩ := hne
  ext v
  rw [LinearMap.mem_ker]
  constructor
  · intro hv
    have hmem : v +ᵥ p₀ ∈ zeroLocus f := AffineSubspace.vadd_mem_of_mem_direction hv hp₀
    have heq : f (v +ᵥ p₀) = 0 := hmem
    rw [f.map_vadd, mem_zeroLocus.mp hp₀, vadd_eq_add, add_zero] at heq
    exact heq
  · intro hv
    have hmem : v +ᵥ p₀ ∈ zeroLocus f := by
      change f (v +ᵥ p₀) = 0
      rw [f.map_vadd, hv, mem_zeroLocus.mp hp₀, vadd_eq_add, add_zero]
    simpa using AffineSubspace.vsub_mem_direction hmem hp₀

/-- If `f : P →ᵃ[ℝ] ℝ` has `f.linear ≠ 0` in a finite-dimensional affine space, then
`zeroLocus f` is a hyperplane (`AffineSubspace.IsHyperplane`). -/
theorem isHyperplane_zeroLocus [FiniteDimensional ℝ V]
    {f : P →ᵃ[ℝ] ℝ} (hf : f.linear ≠ 0) :
    (zeroLocus f).IsHyperplane := by
  have hneP : Nonempty P := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hf (LinearMap.ext fun v ↦ False.elim (h.false (Classical.arbitrary _)))
  obtain ⟨p₀⟩ := hneP
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : V, f.linear v₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hf (LinearMap.ext h)
  have hne : (zeroLocus f : Set P).Nonempty := by
    refine ⟨((-f p₀) / f.linear v₀) • v₀ +ᵥ p₀, ?_⟩
    change f (((-f p₀) / f.linear v₀) • v₀ +ᵥ p₀) = 0
    rw [f.map_vadd, map_smul, smul_eq_mul, div_mul_cancel₀ _ hv₀, vadd_eq_add, neg_add_cancel]
  rw [PaperLib.AffineSubspace.isHyperplane_iff_finrank_direction_add_one_eq,
    direction_zeroLocus hne]
  refine ⟨hne, ?_⟩
  have hrk := LinearMap.finrank_range_add_finrank_ker f.linear
  have hrng : Module.finrank ℝ (LinearMap.range f.linear) = 1 := by
    have hle : Module.finrank ℝ (LinearMap.range f.linear) ≤ 1 :=
      (Submodule.finrank_le _).trans_eq (Module.finrank_self ℝ)
    have hpos : 0 < Module.finrank ℝ (LinearMap.range f.linear) := by
      rw [Module.finrank_pos_iff]
      refine ⟨⟨⟨f.linear v₀, ⟨v₀, rfl⟩⟩, 0, fun h0 ↦ hv₀ ?_⟩⟩
      exact congrArg Subtype.val h0
    omega
  omega

/-- Every hyperplane in a finite-dimensional affine space is the zero locus of an affine
functional with nonzero linear part. -/
theorem exists_affineMap_zeroLocus_eq_of_isHyperplane [FiniteDimensional ℝ V]
    {H : AffineSubspace ℝ P} (hH : H.IsHyperplane) :
    ∃ f : P →ᵃ[ℝ] ℝ, f.linear ≠ 0 ∧ ∀ x : P, x ∈ H ↔ f x = 0 := by
  obtain ⟨p₀, hp₀⟩ := hH.nonempty
  have hdir_add :=
    (PaperLib.AffineSubspace.isHyperplane_iff_finrank_direction_add_one_eq H).mp hH |>.2
  have hcodim : Module.finrank ℝ (V ⧸ H.direction) = 1 := by
    have hsum := Submodule.finrank_quotient_add_finrank H.direction
    omega
  let e : (V ⧸ H.direction) ≃ₗ[ℝ] ℝ :=
    LinearEquiv.ofFinrankEq (V ⧸ H.direction) ℝ (by rw [hcodim, Module.finrank_self])
  let φ : V →ₗ[ℝ] ℝ := e.toLinearMap.comp (Submodule.mkQ H.direction)
  have hker : LinearMap.ker φ = H.direction := by
    ext v
    simp [φ]
  have hφ : φ ≠ 0 := by
    intro h0
    have htop : H.direction = ⊤ := by
      rw [← hker, h0, LinearMap.ker_zero]
    exact hH.isCoatom_direction.1 htop
  let f : P →ᵃ[ℝ] ℝ := AffineMap.mk' (fun x ↦ φ (x -ᵥ p₀)) φ p₀ fun x ↦ by
    simp
  refine ⟨f, by simpa [f] using hφ, fun x ↦ ?_⟩
  simp only [f, AffineMap.coe_mk']
  rw [← LinearMap.mem_ker, hker, AffineSubspace.vsub_right_mem_direction_iff_mem hp₀]

/-- Any affine subspace of finite dimension at most `n - 1` in an `n`-dimensional affine space
(`1 ≤ n`) is contained in a hyperplane. -/
theorem exists_isHyperplane_superset_of_finDim_le [FiniteDimensional ℝ V] {n : ℕ}
    (hn : 1 ≤ n) (hdim : Module.finrank ℝ V = n) {s : AffineSubspace ℝ P}
    (hs : s.finDim ≤ (n - 1 : ℕ)) :
    ∃ H : AffineSubspace ℝ P, H.IsHyperplane ∧ s ≤ H := by
  have hneP : Nonempty P := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h0 : Subsingleton V := ⟨fun _ _ ↦ False.elim (h.false (Classical.arbitrary _))⟩
    have : Module.finrank ℝ V = 0 := Module.finrank_zero_of_subsingleton
    omega
  rcases eq_or_ne s ⊥ with rfl | hne_bot
  · obtain ⟨p₀⟩ := hneP
    let b := Module.finBasis ℝ V
    let idx0 : Fin (Module.finrank ℝ V) := ⟨0, by omega⟩
    let W : Submodule ℝ V := LinearMap.ker (b.coord idx0)
    have hWdim : Module.finrank ℝ W = n - 1 := by
      have hrk := LinearMap.finrank_range_add_finrank_ker (b.coord idx0)
      have hrng : Module.finrank ℝ (LinearMap.range (b.coord idx0)) = 1 := by
        have hle : Module.finrank ℝ (LinearMap.range (b.coord idx0)) ≤ 1 :=
          (Submodule.finrank_le _).trans_eq (Module.finrank_self ℝ)
        have hpos : 0 < Module.finrank ℝ (LinearMap.range (b.coord idx0)) := by
          rw [Module.finrank_pos_iff]
          refine ⟨⟨⟨(b.coord idx0) (b idx0), ⟨b idx0, rfl⟩⟩, 0, fun h0 ↦ ?_⟩⟩
          have h1 : (1 : ℝ) = 0 := by
            simpa [b.repr_self] using congrArg Subtype.val h0
          exact one_ne_zero h1
        omega
      change Module.finrank ℝ (b.coord idx0).ker = n - 1
      omega
    refine ⟨AffineSubspace.mk' p₀ W, ?_, bot_le⟩
    rw [PaperLib.AffineSubspace.isHyperplane_iff_finrank_direction_add_one_eq]
    refine ⟨⟨p₀, AffineSubspace.self_mem_mk' p₀ W⟩, ?_⟩
    rw [AffineSubspace.direction_mk', hWdim, hdim]
    omega
  · have hne : (s : Set P).Nonempty := coe_nonempty_of_ne_bot hne_bot
    obtain ⟨p₀, hp₀⟩ := hne
    have hfd : Module.finrank ℝ s.direction ≤ n - 1 := by
      rw [AffineSubspace.finDim_eq_finrank hne_bot] at hs
      exact WithBot.coe_le_coe.mp hs
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl s.direction
    have hCdim : Module.finrank ℝ C = n - Module.finrank ℝ s.direction := by
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq s.direction C
      rw [hC.codisjoint.eq_top, hC.disjoint.eq_bot, finrank_top, finrank_bot,
        add_zero, hdim] at hsum
      omega
    let bC := Module.finBasis ℝ C
    let m : ℕ := n - 1 - Module.finrank ℝ s.direction
    let emb : Fin m ↪ Fin (Module.finrank ℝ C) :=
      ⟨fun i ↦ ⟨i.1, by omega⟩, fun i j hij ↦ Fin.ext (Fin.mk.inj hij)⟩
    let vfam : Fin m → V := fun i ↦ (bC (emb i) : V)
    have hvind : LinearIndependent ℝ vfam :=
      (bC.linearIndependent.map' C.subtype (Submodule.ker_subtype C)).comp emb emb.injective
    let C₀ : Submodule ℝ V := Submodule.span ℝ (Set.range vfam)
    have hC₀_le : C₀ ≤ C := Submodule.span_le.mpr (by
      rintro _ ⟨i, rfl⟩
      exact (bC (emb i)).2)
    have hC₀_dim : Module.finrank ℝ C₀ = m := by
      rw [finrank_span_eq_card hvind, Fintype.card_fin]
    have hdisj : Disjoint s.direction C₀ := hC.disjoint.mono_right hC₀_le
    let W : Submodule ℝ V := s.direction ⊔ C₀
    have hWdim : Module.finrank ℝ W = n - 1 := by
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq s.direction C₀
      rw [hdisj.eq_bot, finrank_bot, add_zero, hC₀_dim] at hsup
      dsimp only [W] at hsup ⊢
      omega
    refine ⟨AffineSubspace.mk' p₀ W, ?_, ?_⟩
    · rw [PaperLib.AffineSubspace.isHyperplane_iff_finrank_direction_add_one_eq]
      refine ⟨⟨p₀, AffineSubspace.self_mem_mk' p₀ W⟩, ?_⟩
      rw [AffineSubspace.direction_mk', hWdim, hdim]
      omega
    · intro x hx
      rw [AffineSubspace.mem_mk']
      exact Submodule.mem_sup_left ((AffineSubspace.vsub_right_mem_direction_iff_mem hp₀ x).mpr hx)

/-- `h` is a homothety with center `c` and ratio `r` (`r ≠ 0`, `r ≠ 1`). -/
@[expose]
def IsHomothetyWith (h : P →ᵃ[ℝ] P) (c : P) (r : ℝ) : Prop :=
  r ≠ 0 ∧ r ≠ 1 ∧ h = AffineMap.homothety c r

theorem isHomothetyWith_def (h : P →ᵃ[ℝ] P) (c : P) (r : ℝ) :
    IsHomothetyWith h c r ↔ r ≠ 0 ∧ r ≠ 1 ∧ h = AffineMap.homothety c r :=
  Iff.rfl

/-- `h` is a non-identity, non-degenerate homothety of `P`. -/
@[expose]
def IsHomothety (h : P →ᵃ[ℝ] P) : Prop :=
  ∃ c r, IsHomothetyWith h c r

theorem isHomothety_def (h : P →ᵃ[ℝ] P) :
    IsHomothety h ↔ ∃ c r, IsHomothetyWith h c r :=
  Iff.rfl

/-- `h` is a homothety of `P` with ratio strictly greater than `1`. -/
@[expose]
def IsGtOneHomothety (h : P →ᵃ[ℝ] P) : Prop :=
  ∃ c r, 1 < r ∧ h = AffineMap.homothety c r

theorem isGtOneHomothety_def (h : P →ᵃ[ℝ] P) :
    IsGtOneHomothety h ↔ ∃ c r, 1 < r ∧ h = AffineMap.homothety c r :=
  Iff.rfl

theorem IsGtOneHomothety.isHomothety {h : P →ᵃ[ℝ] P} (hh : IsGtOneHomothety h) :
    IsHomothety h := by
  obtain ⟨c, r, hr, rfl⟩ := hh
  exact ⟨c, r, (zero_lt_one.trans hr).ne', hr.ne', rfl⟩

/-- When `r ≠ 1`, the unique fixed point of `AffineMap.homothety c r` is its center `c`. -/
theorem homothety_fixed_iff {c x : P} {r : ℝ} (hr : r ≠ 1) :
    AffineMap.homothety c r x = x ↔ x = c := by
  constructor
  · intro hx
    rw [AffineMap.homothety_apply] at hx
    have h0 : r • (x -ᵥ c) = x -ᵥ c := vadd_right_cancel c (hx.trans (vsub_vadd x c).symm)
    have h1 : (r - 1) • (x -ᵥ c) = 0 := by
      rw [sub_smul, one_smul, h0, sub_self]
    rcases smul_eq_zero.mp h1 with hr0 | hxc
    · exact False.elim (hr (sub_eq_zero.mp hr0))
    · exact vsub_eq_zero_iff_eq.mp hxc
  · intro hxc
    rw [hxc]
    exact AffineMap.homothety_apply_same c r

/-- Uniqueness of the ratio of a homothety on a nontrivial space. -/
theorem homothety_ratio_eq_of_eq [Nontrivial V] {c₁ c₂ : P} {r₁ r₂ : ℝ}
    (h : AffineMap.homothety c₁ r₁ = AffineMap.homothety c₂ r₂) : r₁ = r₂ := by
  have hlin := congrArg AffineMap.linear h
  simp only [AffineMap.homothety_linear] at hlin
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hlv := LinearMap.congr_fun hlin v
  simp only [LinearMap.smul_apply, LinearMap.id_apply] at hlv
  exact smul_left_injective ℝ hv hlv

/-- Uniqueness of the center of a homothety with ratio `r₁ ≠ 1` on a nontrivial space. -/
theorem homothety_center_eq_of_eq [Nontrivial V] {c₁ c₂ : P} {r₁ r₂ : ℝ} (hr₁ : r₁ ≠ 1)
    (h : AffineMap.homothety c₁ r₁ = AffineMap.homothety c₂ r₂) : c₁ = c₂ := by
  have hr : r₁ = r₂ := homothety_ratio_eq_of_eq h
  rw [← hr] at h
  have hc := AffineMap.congr_fun h c₁
  rw [AffineMap.homothety_apply_same c₁] at hc
  exact (homothety_fixed_iff hr₁).mp hc.symm

/-- Inverting the ratio of a homothety preserves its center and swaps endpoints. -/
theorem homothety_inv_apply {c x y : P} {r : ℝ} (hr : r ≠ 0)
    (h : AffineMap.homothety c r y = x) : AffineMap.homothety c r⁻¹ x = y := by
  rw [← h, ← AffineMap.homothety_mul_apply, inv_mul_cancel₀ hr, AffineMap.homothety_one,
    AffineMap.id_apply]

/-- Composition of two homotheties whose ratios have product `≠ 1` is again a homothety. -/
theorem homothety_comp_homothety (c₁ c₂ : P) {r₁ r₂ : ℝ} (hprod : r₁ * r₂ ≠ 1) :
    ∃ c₃ : P, (AffineMap.homothety c₁ r₁).comp (AffineMap.homothety c₂ r₂) =
      AffineMap.homothety c₃ (r₁ * r₂) := by
  let k : ℝ := (1 - r₁ * r₂)⁻¹ * (1 - r₁)
  refine ⟨k • (c₁ -ᵥ c₂) +ᵥ c₂, AffineMap.ext fun x ↦ ?_⟩
  simp only [AffineMap.comp_apply, AffineMap.homothety_apply, vadd_vsub_assoc, vadd_vadd]
  have h1 : 1 - r₁ * r₂ ≠ 0 := sub_ne_zero.mpr hprod.symm
  have hsplit : c₂ -ᵥ c₁ = -(c₁ -ᵥ c₂) := (neg_vsub_eq_vsub_rev c₁ c₂).symm
  have hk : (1 - r₁ * r₂) * k = 1 - r₁ := by
    dsimp only [k]
    rw [← mul_assoc, mul_inv_cancel₀ h1, one_mul]
  have hvec : r₁ • (r₂ • (x -ᵥ c₂) + (c₂ -ᵥ c₁)) + (c₁ -ᵥ c₂) =
      (r₁ * r₂) • (x -ᵥ (k • (c₁ -ᵥ c₂) +ᵥ c₂)) + k • (c₁ -ᵥ c₂) := by
    rw [hsplit, vsub_vadd_eq_vsub_sub]
    calc r₁ • (r₂ • (x -ᵥ c₂) + -(c₁ -ᵥ c₂)) + (c₁ -ᵥ c₂)
        = (r₁ * r₂) • (x -ᵥ c₂) + (1 - r₁) • (c₁ -ᵥ c₂) := by module
      _ = (r₁ * r₂) • (x -ᵥ c₂) + ((1 - r₁ * r₂) * k) • (c₁ -ᵥ c₂) := by rw [hk]
      _ = (r₁ * r₂) • (x -ᵥ c₂ - k • (c₁ -ᵥ c₂)) + k • (c₁ -ᵥ c₂) := by module
  calc r₁ • (r₂ • (x -ᵥ c₂) + (c₂ -ᵥ c₁)) +ᵥ c₁
      = (r₁ • (r₂ • (x -ᵥ c₂) + (c₂ -ᵥ c₁)) + (c₁ -ᵥ c₂)) +ᵥ c₂ := by rw [← vadd_vadd, vsub_vadd]
    _ = ((r₁ * r₂) • (x -ᵥ (k • (c₁ -ᵥ c₂) +ᵥ c₂)) + k • (c₁ -ᵥ c₂)) +ᵥ c₂ := by rw [hvec]

/-- If `AffineMap.homothety c r x = y` with `r ≠ 1`, then `c ∈ line[ℝ, x, y]`. -/
theorem homothety_center_mem_line {c x y : P} {r : ℝ} (hr : r ≠ 1)
    (h : AffineMap.homothety c r x = y) : c ∈ line[ℝ, x, y] := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  refine ⟨1 / (1 - r), ?_⟩
  rw [AffineMap.lineMap_apply, ← h, AffineMap.homothety_apply, vadd_vsub_assoc]
  have hvec : r • (x -ᵥ c) + (c -ᵥ x) = -(1 - r) • (x -ᵥ c) := by
    rw [← neg_vsub_eq_vsub_rev x c]
    module
  have hsc : (1 / (1 - r)) * -(1 - r) = -1 := by
    field_simp [sub_ne_zero.mpr hr.symm]
  rw [hvec, smul_smul, hsc, neg_one_smul, neg_vsub_eq_vsub_rev, vsub_vadd]

/-- Conversely, any point `c ∈ line[ℝ, x, y]` distinct from `x` and `y` is the center
of a unique homothety sending `y` to `x`. -/
theorem exists_unique_homothety_of_mem_line {x y c : P}
    (hc : c ∈ line[ℝ, x, y]) (hcx : c ≠ x) (hcy : c ≠ y) :
    ∃! r : ℝ, r ≠ 0 ∧ r ≠ 1 ∧ AffineMap.homothety c r y = x := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hc
  obtain ⟨t, ht⟩ := hc
  rw [AffineMap.lineMap_apply] at ht
  have ht0 : t ≠ 0 := by
    rintro rfl
    simp at ht
    exact hcx ht.symm
  have ht1 : t ≠ 1 := by
    rintro rfl
    simp at ht
    exact hcy ht.symm
  let r : ℝ := t / (t - 1)
  have ht1' : t - 1 ≠ 0 := sub_ne_zero.mpr ht1
  have hr0 : r ≠ 0 := div_ne_zero ht0 ht1'
  have hr1 : r ≠ 1 := by
    intro h1
    rw [div_eq_one_iff_eq ht1'] at h1
    linarith
  have hmap : AffineMap.homothety c r y = x := by
    rw [AffineMap.homothety_apply, ← ht, vsub_vadd_eq_vsub_sub, smul_sub, smul_smul]
    have hcoeff : r * t = r + t := by
      dsimp only [r]
      field_simp
      ring
    rw [vadd_vadd]
    have hvec : r • (y -ᵥ x) - (r * t) • (y -ᵥ x) + t • (y -ᵥ x) = 0 := by
      rw [hcoeff]
      module
    rw [hvec, zero_vadd]
  refine ⟨r, ⟨hr0, hr1, hmap⟩, fun r' ⟨_, _, hr'⟩ ↦ ?_⟩
  rw [← hmap, AffineMap.homothety_apply, AffineMap.homothety_apply] at hr'
  have hsub : r' • (y -ᵥ c) = r • (y -ᵥ c) := vadd_right_cancel c hr'
  exact smul_left_injective ℝ (vsub_ne_zero.mpr (Ne.symm hcy)) hsub

end Affine

/-! ### Spherical and Hyperbolic Geometry Primitives -/

section NonEuclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Cosine of the canonical unit-sphere distance `Metric.sphericalDist 1 x y` equals `⟪x, y⟫`. -/
theorem cos_sphericalDist_one (x y : Metric.sphere (0 : E) 1) :
    Real.cos (Metric.sphericalDist 1 x y) = ⟪(x : E), (y : E)⟫ := by
  rw [Metric.sphericalDist_one, InnerProductGeometry.cos_angle,
    norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere y, mul_one, div_one]

/-- On the unit sphere, two points have spherical distance strictly less than `π` if and only if
they are not opposite (`y ≠ -x`). -/
theorem sphericalDist_one_lt_pi_iff (x y : Metric.sphere (0 : E) 1) :
    Metric.sphericalDist 1 x y < Real.pi ↔ y ≠ -x := by
  rw [lt_iff_le_and_ne, and_iff_right (Metric.sphericalDist_le_mul_pi zero_le_one x y |>.trans_eq
    (one_mul Real.pi)), Metric.sphericalDist_one]
  have hx0 : (x : E) ≠ 0 := by
    intro h0
    have hn := norm_eq_of_mem_sphere x
    rw [h0, norm_zero] at hn
    exact zero_ne_one hn
  rw [ne_eq, InnerProductGeometry.angle_eq_pi_iff]
  constructor
  · rintro h rfl
    exact h ⟨hx0, -1, by norm_num, by simp⟩
  · rintro h ⟨_, r, hr, hxy⟩
    apply h
    have hn : ‖(y : E)‖ = 1 := norm_eq_of_mem_sphere y
    rw [hxy, norm_smul, norm_eq_of_mem_sphere x, mul_one, Real.norm_eq_abs, abs_of_neg hr] at hn
    have hr1 : r = -1 := by linarith
    ext
    simp [hxy, hr1]

/-- The great circle (spherical line) through two points `x, y` of the unit sphere. -/
@[expose]
def sphericalGreatCircle (x y : Metric.sphere (0 : E) 1) : Set (Metric.sphere (0 : E) 1) :=
  {z : Metric.sphere (0 : E) 1 | (z : E) ∈ Submodule.span ℝ ({(x : E), (y : E)} : Set E)}

@[simp]
theorem mem_sphericalGreatCircle {x y z : Metric.sphere (0 : E) 1} :
    z ∈ sphericalGreatCircle x y ↔ (z : E) ∈ Submodule.span ℝ ({(x : E), (y : E)} : Set E) :=
  Iff.rfl

/-- `y` lies on the shortest spherical arc `xz` when
`Metric.sphericalDist 1 x y + Metric.sphericalDist 1 y z = Metric.sphericalDist 1 x z`. -/
@[expose]
def IsSphericalBetween (x y z : Metric.sphere (0 : E) 1) : Prop :=
  Metric.sphericalDist 1 x y + Metric.sphericalDist 1 y z = Metric.sphericalDist 1 x z

theorem isSphericalBetween_def (x y z : Metric.sphere (0 : E) 1) :
    IsSphericalBetween x y z ↔
      Metric.sphericalDist 1 x y + Metric.sphericalDist 1 y z = Metric.sphericalDist 1 x z :=
  Iff.rfl

/-- The spherical Menelaus ratio `sin |ab| / sin |bc|` for center `b` sending `c` to `a`. -/
@[expose]
def sphericalRatio (a b c : Metric.sphere (0 : E) 1) : ℝ :=
  Real.sin (Metric.sphericalDist 1 a b) / Real.sin (Metric.sphericalDist 1 b c)

theorem sphericalRatio_def (a b c : Metric.sphere (0 : E) 1) :
    sphericalRatio a b c =
      Real.sin (Metric.sphericalDist 1 a b) / Real.sin (Metric.sphericalDist 1 b c) :=
  rfl

/-- `r` is the image of `p` under the spherical homothety with center `c` and ratio `lam`
(`|cr| = lam * |cp|`). -/
@[expose]
def IsSphericalHomothetyWith (c p r : Metric.sphere (0 : E) 1) (lam : ℝ) : Prop :=
  ((IsSphericalBetween c p r ∧ c ≠ p) ∨ (IsSphericalBetween c r p ∧ c ≠ r)) ∧
    Metric.sphericalDist 1 c r = lam * Metric.sphericalDist 1 c p

theorem isSphericalHomothetyWith_def (c p r : Metric.sphere (0 : E) 1) (lam : ℝ) :
    IsSphericalHomothetyWith c p r lam ↔
      ((IsSphericalBetween c p r ∧ c ≠ p) ∨ (IsSphericalBetween c r p ∧ c ≠ r)) ∧
        Metric.sphericalDist 1 c r = lam * Metric.sphericalDist 1 c p :=
  Iff.rfl

/-- Any spherical homothety ratio is strictly positive. -/
theorem isSphericalHomothetyWith_pos {c p r : Metric.sphere (0 : E) 1} {lam : ℝ}
    (h : IsSphericalHomothetyWith c p r lam) : 0 < lam := by
  have hpos : 0 < Metric.sphericalDist 1 c p ∧ 0 < Metric.sphericalDist 1 c r := by
    rcases h.1 with ⟨hbet, hcp⟩ | ⟨hbet, hcr⟩
    · have hdcp : 0 < Metric.sphericalDist 1 c p :=
        lt_of_le_of_ne (Metric.sphericalDist_nonneg zero_le_one c p)
          (fun h0 ↦ hcp ((Metric.sphericalDist_eq_zero_iff zero_lt_one c p).mp h0.symm))
      have hb : Metric.sphericalDist 1 c p + Metric.sphericalDist 1 p r =
          Metric.sphericalDist 1 c r := hbet
      have hdpr := Metric.sphericalDist_nonneg zero_le_one p r
      exact ⟨hdcp, by linarith⟩
    · have hdcr : 0 < Metric.sphericalDist 1 c r :=
        lt_of_le_of_ne (Metric.sphericalDist_nonneg zero_le_one c r)
          (fun h0 ↦ hcr ((Metric.sphericalDist_eq_zero_iff zero_lt_one c r).mp h0.symm))
      have hb : Metric.sphericalDist 1 c r + Metric.sphericalDist 1 r p =
          Metric.sphericalDist 1 c p := hbet
      have hdrp := Metric.sphericalDist_nonneg zero_le_one r p
      exact ⟨by linarith, hdcr⟩
  have heq : lam * Metric.sphericalDist 1 c p = Metric.sphericalDist 1 c r := h.2.symm
  nlinarith

/-- A subset of `TauCeti.HyperboloidSpace E` is a **hyperbolic hyperplane** when it is nonempty
and is the intersection with an `n`-dimensional linear subspace of `ℝ × E` (`dim E = n`). -/
@[expose]
def IsHyperbolicHyperplane (n : ℕ)
    (S : Set (TauCeti.HyperboloidSpace E)) : Prop :=
  S.Nonempty ∧ ∃ W : Submodule ℝ (ℝ × E), Module.finrank ℝ W = n ∧
    S = {x : TauCeti.HyperboloidSpace E | (x.toHyperboloid : ℝ × E) ∈ W}

theorem isHyperbolicHyperplane_def (n : ℕ) (S : Set (TauCeti.HyperboloidSpace E)) :
    IsHyperbolicHyperplane n S ↔
      S.Nonempty ∧ ∃ W : Submodule ℝ (ℝ × E), Module.finrank ℝ W = n ∧
        S = {x : TauCeti.HyperboloidSpace E | (x.toHyperboloid : ℝ × E) ∈ W} :=
  Iff.rfl

/-- The hyperbolic geodesic line through two points `x, y` of `TauCeti.HyperboloidSpace E`. -/
@[expose]
def hyperbolicGeodesic (x y : TauCeti.HyperboloidSpace E) : Set (TauCeti.HyperboloidSpace E) :=
  {z : TauCeti.HyperboloidSpace E |
    (z.toHyperboloid : ℝ × E) ∈
      Submodule.span ℝ ({(x.toHyperboloid : ℝ × E), (y.toHyperboloid : ℝ × E)} : Set (ℝ × E))}

@[simp]
theorem mem_hyperbolicGeodesic {x y z : TauCeti.HyperboloidSpace E} :
    z ∈ hyperbolicGeodesic x y ↔
      (z.toHyperboloid : ℝ × E) ∈
        Submodule.span ℝ ({(x.toHyperboloid : ℝ × E), (y.toHyperboloid : ℝ × E)} : Set (ℝ × E)) :=
  Iff.rfl

/-- `y` lies on the hyperbolic geodesic arc `xz` when `dist x y + dist y z = dist x z` in
`TauCeti.HyperboloidSpace E`. -/
@[expose]
def IsHyperbolicBetween (x y z : TauCeti.HyperboloidSpace E) : Prop :=
  dist x y + dist y z = dist x z

theorem isHyperbolicBetween_def (x y z : TauCeti.HyperboloidSpace E) :
    IsHyperbolicBetween x y z ↔ dist x y + dist y z = dist x z :=
  Iff.rfl

/-- The hyperbolic Menelaus ratio `sinh |ab| / sinh |bc|` for center `b` sending `c` to `a`. -/
@[expose]
def hyperbolicRatio (a b c : TauCeti.HyperboloidSpace E) : ℝ :=
  Real.sinh (dist a b) / Real.sinh (dist b c)

theorem hyperbolicRatio_def (a b c : TauCeti.HyperboloidSpace E) :
    hyperbolicRatio a b c = Real.sinh (dist a b) / Real.sinh (dist b c) :=
  rfl

/-- `r` is the image of `p` under the hyperbolic homothety with center `c` and ratio `lam`
(`|cr| = lam * |cp|`). -/
@[expose]
def IsHyperbolicHomothetyWith (c p r : TauCeti.HyperboloidSpace E) (lam : ℝ) : Prop :=
  ((IsHyperbolicBetween c p r ∧ c ≠ p) ∨ (IsHyperbolicBetween c r p ∧ c ≠ r)) ∧
    dist c r = lam * dist c p

theorem isHyperbolicHomothetyWith_def (c p r : TauCeti.HyperboloidSpace E) (lam : ℝ) :
    IsHyperbolicHomothetyWith c p r lam ↔
      ((IsHyperbolicBetween c p r ∧ c ≠ p) ∨ (IsHyperbolicBetween c r p ∧ c ≠ r)) ∧
        dist c r = lam * dist c p :=
  Iff.rfl

/-- Any hyperbolic homothety ratio is strictly positive. -/
theorem isHyperbolicHomothetyWith_pos {c p r : TauCeti.HyperboloidSpace E} {lam : ℝ}
    (h : IsHyperbolicHomothetyWith c p r lam) : 0 < lam := by
  have hdcp : 0 < dist c p := by
    rcases h.1 with ⟨_, hcp⟩ | ⟨hbet, hcr⟩
    · exact dist_pos.mpr hcp
    · have hb : dist c r + dist r p = dist c p := hbet
      have hcr_pos : 0 < dist c r := dist_pos.mpr hcr
      linarith [dist_nonneg (x := r) (y := p)]
  have hdcr : 0 < dist c r := by
    rcases h.1 with ⟨hbet, hcp⟩ | ⟨_, hcr⟩
    · have hb : dist c p + dist p r = dist c r := hbet
      linarith [dist_nonneg (x := p) (y := r)]
    · exact dist_pos.mpr hcr
  have heq : lam * dist c p = dist c r := h.2.symm
  nlinarith

end NonEuclidean

end Papers.arxiv_2104_06343
