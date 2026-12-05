/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ra-Zakee Muhammad, Javier Santiago, Eyob
   Tsegaye, "Explicit Constructions of Finite Groups as Monodromy Groups", arXiv:2103.10407,
   https://arxiv.org/abs/2103.10407. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_10407.Defs
public import TauCeti.Analysis.Complex.Fuchsian.Covolume
public import TauCeti.Analysis.Complex.Fuchsian.TriangleOrder.Basic

import PaperLib.Analysis.Complex.Fuchsian.NonElementary
import PaperLib.Analysis.Complex.Fuchsian.Sanov
import PaperLib.GroupTheory.TriangleGroup.Symmetry
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import TauCeti.Analysis.Complex.Fuchsian.TriangleOrder.Group
import TauCeti.Analysis.SpecialFunctions.Trigonometric.MatrixFinTwo.Basic
import TauCeti.GroupTheory.TriangleGroup.Cyclic
import TauCeti.GroupTheory.TriangleGroup.Dihedral
import TauCeti.GroupTheory.TriangleGroup.Euclidean
import TauCeti.GroupTheory.TriangleGroup.Polyhedral

/-!
# Finite subgroups of `PSL(2, ℝ)` and sharp repairs of `triangleFuchsian`

Formalizes `main.tex:134-155`:

* `finite_subgroup_psl2R_isCyclic`, `finite_subgroup_psl2R_isMulCommutative`,
  `no_injHom_to_psl2R_of_finite_not_isCyclic`, `no_injHom_to_psl2R_of_finite_not_isMulCommutative`,
  `not_exists_fuchsian_equiv_of_finite_not_isCyclic`: cyclic obstruction for finite subgroups of
  `PSL(2, ℝ)` via `Fuchsian.isCyclic_of_finite`.
* `not_exists_fuchsian_triangleGroup_two_two`, `not_exists_fuchsian_triangleGroup_two_three_two`,
  `not_exists_fuchsian_triangleGroup_two_four_three`,
  `not_exists_fuchsian_triangleGroup_two_three_three`,
  `not_exists_fuchsian_triangleGroup_two_three_four`,
  `not_exists_fuchsian_triangleGroup_two_three_five`,
  `not_exists_fuchsian_triangleGroup_three_three_three`,
  `not_exists_fuchsian_triangleGroup_two_four_four`,
  `not_exists_fuchsian_triangleGroup_two_three_six`, `triangleFuchsian_literal_false`:
  Case-1 refutations of literal `triangleFuchsian` (`main.tex:148-150`).
* `triangleFuchsian_of_isHyperbolic`, `triangleFuchsian_of_hyperbolic_params`,
  `exists_fuchsian_triangleGroup_of_hyperbolic_params`, `exists_fuchsian_equiv_zmod`,
  `triangleFuchsian_of_eq_one`: sharp repairs for hyperbolic and order-1 cyclic parameters.
-/

public section

namespace Papers.arxiv_2103_10407

open Matrix.SpecialLinearGroup
open scoped MatrixGroups

/-! ### Finite subgroup obstruction in `PSL(2, ℝ)` -/

/-- Every finite subgroup of `PSL(2, ℝ)` is cyclic. -/
theorem finite_subgroup_psl2R_isCyclic (Γ : Subgroup PSL(2, ℝ)) [Finite Γ] :
    IsCyclic Γ :=
  Fuchsian.isCyclic_of_finite Γ

/-- Every finite subgroup of `PSL(2, ℝ)` is commutative. -/
theorem finite_subgroup_psl2R_isMulCommutative (Γ : Subgroup PSL(2, ℝ)) [Finite Γ] :
    IsMulCommutative Γ := by
  have : IsCyclic Γ := finite_subgroup_psl2R_isCyclic Γ
  infer_instance

/-- A finite non-cyclic group admits no injective homomorphism into `PSL(2, ℝ)`. -/
theorem no_injHom_to_psl2R_of_finite_not_isCyclic {G : Type*} [Group G] [Finite G]
    (hnc : ¬ IsCyclic G) (f : G →* PSL(2, ℝ)) : ¬ Function.Injective f := by
  intro hf
  let e : G ≃* f.range := MonoidHom.ofInjective hf
  have : Finite f.range := Finite.of_equiv G e.toEquiv
  have : IsCyclic f.range := finite_subgroup_psl2R_isCyclic f.range
  exact hnc (isCyclic_of_surjective _ e.symm.surjective)

/-- A finite non-abelian group admits no injective homomorphism into `PSL(2, ℝ)`. -/
theorem no_injHom_to_psl2R_of_finite_not_isMulCommutative {G : Type*} [Group G] [Finite G]
    (hna : ¬ IsMulCommutative G) (f : G →* PSL(2, ℝ)) : ¬ Function.Injective f :=
  no_injHom_to_psl2R_of_finite_not_isCyclic (fun _ ↦ hna inferInstance) f

/-- No finite non-cyclic group is isomorphic to a Fuchsian subgroup of `PSL(2, ℝ)`. -/
theorem not_exists_fuchsian_equiv_of_finite_not_isCyclic {G : Type*} [Group G] [Finite G]
    (hnc : ¬ IsCyclic G) :
    ¬ ∃ Γ : Subgroup PSL(2, ℝ), IsFuchsian Γ ∧ Nonempty (G ≃* Γ) := by
  rintro ⟨Γ, _, ⟨e⟩⟩
  exact no_injHom_to_psl2R_of_finite_not_isCyclic hnc (Γ.subtype.comp e.toMonoidHom)
    (Γ.subtype_injective.comp e.injective)

/-! ### Case-1 refutations of literal `triangleFuchsian` (`main.tex:148-150`) -/

private lemma not_exists_fuchsian_of_mulEquiv_not_isCyclic {G H : Type*} [Group G] [Group H]
    [Finite H] (e : G ≃* H) (hnc : ¬ IsCyclic H) :
    ¬ ∃ Γ : Subgroup PSL(2, ℝ), IsFuchsian Γ ∧ Nonempty (G ≃* Γ) := by
  rintro ⟨Γ, hΓ, ⟨f⟩⟩
  exact not_exists_fuchsian_equiv_of_finite_not_isCyclic hnc ⟨Γ, hΓ, ⟨e.symm.trans f⟩⟩

/-- For `m ≥ 2`, the dihedral triangle group `Δ(2, 2, m) ≃* DihedralGroup m` is finite and
non-cyclic, hence cannot be realized as a Fuchsian subgroup of `PSL(2, ℝ)`. -/
theorem not_exists_fuchsian_triangleGroup_two_two (m : ℕ) (hm : 2 ≤ m) :
    ¬ ∃ Γ : Subgroup PSL(2, ℝ), IsFuchsian Γ ∧ Nonempty (TauCeti.TriangleGroup 2 2 m ≃* Γ) := by
  have : Finite (DihedralGroup m) := by
    have : NeZero m := ⟨by omega⟩
    infer_instance
  exact not_exists_fuchsian_of_mulEquiv_not_isCyclic (TauCeti.TriangleGroup.equivDihedral m)
    (DihedralGroup.not_isCyclic (by omega))

/-- `Δ(2, 3, 2) ≃* D_3` (order `6`, non-abelian) cannot be realized as a Fuchsian subgroup of
`PSL(2, ℝ)`, refuting literal `triangleFuchsian` (`main.tex:148-150`). -/
theorem not_exists_fuchsian_triangleGroup_two_three_two :
    ¬ ∃ Γ : Subgroup PSL(2, ℝ), IsFuchsian Γ ∧ Nonempty (TauCeti.TriangleGroup 2 3 2 ≃* Γ) := by
  rintro ⟨Γ, hΓ, ⟨f⟩⟩
  exact not_exists_fuchsian_triangleGroup_two_two 3 (by decide)
    ⟨Γ, hΓ, ⟨(TauCeti.TriangleGroup.swapYZ 2 2 3).trans f⟩⟩

/-- `Δ(2, 4, 3) ≃* S_4` (order `24`, non-abelian) cannot be realized as a Fuchsian subgroup of
`PSL(2, ℝ)`, refuting literal `triangleFuchsian` (`main.tex:148-150`). -/
theorem not_exists_fuchsian_triangleGroup_two_four_three :
    ¬ ∃ Γ : Subgroup PSL(2, ℝ), IsFuchsian Γ ∧ Nonempty (TauCeti.TriangleGroup 2 4 3 ≃* Γ) := by
  have hfin : Finite (Equiv.Perm (Fin 4)) := inferInstance
  have hnc : ¬ IsCyclic (Equiv.Perm (Fin 4)) := by
    intro hcyc
    have hcomm : IsMulCommutative (Equiv.Perm (Fin 4)) := inferInstance
    have h := hcomm.is_comm.comm (Equiv.swap (0 : Fin 4) 1) (Equiv.swap 1 2)
    have h0 := congrArg (fun p : Equiv.Perm (Fin 4) ↦ p 0) h
    revert h0; decide
  exact not_exists_fuchsian_of_mulEquiv_not_isCyclic
    ((TauCeti.TriangleGroup.swapYZ 2 4 3).trans TauCeti.TriangleGroup.equivOctahedral) hnc

/-- `Δ(2, 3, 3) ≃* A_4` (order `12`, non-abelian) cannot be realized as a Fuchsian subgroup of
`PSL(2, ℝ)`. -/
theorem not_exists_fuchsian_triangleGroup_two_three_three :
    ¬ ∃ Γ : Subgroup PSL(2, ℝ), IsFuchsian Γ ∧ Nonempty (TauCeti.TriangleGroup 2 3 3 ≃* Γ) := by
  have hfin : Finite (TauCeti.TriangleGroup 2 3 3) :=
    TauCeti.TriangleGroup.finite_two_three_three
  have hnc : ¬ IsCyclic (TauCeti.TriangleGroup 2 3 3) := by
    intro hcyc
    have hcomm : IsMulCommutative (TauCeti.TriangleGroup 2 3 3) := inferInstance
    have h := congrArg (fun g ↦ (TauCeti.TriangleGroup.equivTetrahedral g : Equiv.Perm (Fin 4)) 0)
      (hcomm.is_comm.comm (TauCeti.TriangleGroup.x 2 3 3) (TauCeti.TriangleGroup.y 2 3 3))
    simp only [map_mul, Subgroup.coe_mul, Equiv.Perm.mul_apply,
      TauCeti.TriangleGroup.coe_equivTetrahedral_apply,
      TauCeti.TriangleGroup.tetrahedralRep_x, TauCeti.TriangleGroup.tetrahedralRep_y] at h
    revert h; decide
  exact not_exists_fuchsian_equiv_of_finite_not_isCyclic hnc

/-- `Δ(2, 3, 4) ≃* S_4` (order `24`, non-abelian) cannot be realized as a Fuchsian subgroup of
`PSL(2, ℝ)`. -/
theorem not_exists_fuchsian_triangleGroup_two_three_four :
    ¬ ∃ Γ : Subgroup PSL(2, ℝ), IsFuchsian Γ ∧ Nonempty (TauCeti.TriangleGroup 2 3 4 ≃* Γ) := by
  rintro ⟨Γ, hΓ, ⟨f⟩⟩
  exact not_exists_fuchsian_triangleGroup_two_four_three
    ⟨Γ, hΓ, ⟨(TauCeti.TriangleGroup.swapYZ 2 4 3).trans f⟩⟩

/-- `Δ(2, 3, 5) ≃* A_5` (order `60`, non-abelian) cannot be realized as a Fuchsian subgroup of
`PSL(2, ℝ)`. -/
theorem not_exists_fuchsian_triangleGroup_two_three_five :
    ¬ ∃ Γ : Subgroup PSL(2, ℝ), IsFuchsian Γ ∧ Nonempty (TauCeti.TriangleGroup 2 3 5 ≃* Γ) := by
  have hfin : Finite (TauCeti.TriangleGroup 2 3 5) :=
    TauCeti.TriangleGroup.finite_two_three_five
  have hnc : ¬ IsCyclic (TauCeti.TriangleGroup 2 3 5) := by
    intro hcyc
    have hcomm : IsMulCommutative (TauCeti.TriangleGroup 2 3 5) := inferInstance
    have h := congrArg (fun g ↦ (TauCeti.TriangleGroup.equivIcosahedral g : Equiv.Perm (Fin 5)) 0)
      (hcomm.is_comm.comm (TauCeti.TriangleGroup.x 2 3 5) (TauCeti.TriangleGroup.y 2 3 5))
    simp only [map_mul, Subgroup.coe_mul, Equiv.Perm.mul_apply,
      TauCeti.TriangleGroup.coe_equivIcosahedral_apply,
      TauCeti.TriangleGroup.icosahedralRep_x, TauCeti.TriangleGroup.icosahedralRep_y] at h
    revert h; decide
  exact not_exists_fuchsian_equiv_of_finite_not_isCyclic hnc

private lemma constVAdd_zpow (v : ℂ) (k : ℤ) :
    (AffineEquiv.constVAdd ℂ ℂ v) ^ k = AffineEquiv.constVAdd ℂ ℂ ((k : ℂ) * v) := by
  let φ : Multiplicative ℂ →* (ℂ ≃ᵃ[ℂ] ℂ) :=
    { toFun := fun u ↦ AffineEquiv.constVAdd ℂ ℂ (Multiplicative.toAdd u)
      map_one' := by ext z; simp
      map_mul' := fun a b ↦ by ext z; simp }
  change φ (Multiplicative.ofAdd v) ^ k = _
  rw [← map_zpow]
  change AffineEquiv.constVAdd ℂ ℂ (k • v) = AffineEquiv.constVAdd ℂ ℂ ((k : ℂ) * v)
  rw [zsmul_eq_mul]

private lemma not_exists_fuchsian_of_comm_translations {G : Type*} [Group G]
    (φ : G →* ℂ ≃ᵃ[ℂ] ℂ) {t₁ t₂ : G} {v₁ v₂ : ℂ}
    (hcomm : t₁ * t₂ = t₂ * t₁)
    (hφ₁ : φ t₁ = AffineEquiv.constVAdd ℂ ℂ v₁)
    (hφ₂ : φ t₂ = AffineEquiv.constVAdd ℂ ℂ v₂)
    (hdet : v₁.re * v₂.im - v₁.im * v₂.re ≠ 0) :
    ¬ ∃ Γ : Subgroup PSL(2, ℝ), IsFuchsian Γ ∧ Nonempty (G ≃* Γ) := by
  rintro ⟨Γ, hΓ, ⟨e⟩⟩
  have hdiscΓ : DiscreteTopology Γ := (isFuchsian_iff Γ).mp hΓ
  let H : Subgroup G := Subgroup.closure {t₁, t₂}
  have hHcomm : IsMulCommutative H := by
    refine Subgroup.isMulCommutative_closure ?_
    rintro a (rfl | rfl) b (rfl | rfl) -
    · exact Commute.refl _
    · exact hcomm
    · exact hcomm.symm
    · exact Commute.refl _
  let f : G →* PSL(2, ℝ) := Γ.subtype.comp e.toMonoidHom
  have hf_inj : Function.Injective f := Γ.subtype_injective.comp e.injective
  let H' : Subgroup PSL(2, ℝ) := H.map f
  have hH'_le : H' ≤ Γ := by
    rintro _ ⟨x, _, rfl⟩
    exact (e x).2
  have hdiscH' : DiscreteTopology H' := DiscreteTopology.of_subset hdiscΓ hH'_le
  let eH : H ≃* H' := H.equivMapOfInjective f hf_inj
  have hH'comm : IsMulCommutative H' := ⟨⟨fun a b ↦ by
    simpa [map_mul] using congrArg eH (hHcomm.is_comm.comm (eH.symm a) (eH.symm b))⟩⟩
  have hH'cyc : IsCyclic H' := Fuchsian.isCyclic_of_discrete_isMulCommutative H'
  have hHcyc : IsCyclic H := isCyclic_of_surjective _ eH.symm.surjective
  obtain ⟨g, hg⟩ := hHcyc.exists_generator
  obtain ⟨a, ha⟩ := hg ⟨t₁, Subgroup.subset_closure (by simp)⟩
  obtain ⟨b, hb⟩ := hg ⟨t₂, Subgroup.subset_closure (by simp)⟩
  have hpowH : (⟨t₁, Subgroup.subset_closure (by simp)⟩ : H) ^ b =
      (⟨t₂, Subgroup.subset_closure (by simp)⟩ : H) ^ a := by
    rw [← ha, ← hb, ← zpow_mul, ← zpow_mul, mul_comm a b]
  have hpowG : t₁ ^ b = t₂ ^ a := congrArg Subtype.val hpowH
  have h0 : (b : ℂ) * v₁ = (a : ℂ) * v₂ := by
    have hz := congrArg (fun ψ : ℂ ≃ᵃ[ℂ] ℂ ↦ ψ 0) (congrArg φ hpowG)
    simpa [map_zpow, hφ₁, hφ₂, constVAdd_zpow] using hz
  have hre : (b : ℝ) * v₁.re - (a : ℝ) * v₂.re = 0 := by
    have h := congrArg Complex.re h0
    simp only [Complex.mul_re, Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero] at h
    linarith
  have him : (b : ℝ) * v₁.im - (a : ℝ) * v₂.im = 0 := by
    have h := congrArg Complex.im h0
    simp only [Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul, add_zero] at h
    linarith
  have ha0R : (a : ℝ) = 0 := by
    have hlin : (v₁.re * v₂.im - v₁.im * v₂.re) * (a : ℝ) = 0 := by
      linear_combination v₁.im * hre - v₁.re * him
    exact (mul_eq_zero.mp hlin).resolve_left hdet
  have ha0 : a = 0 := Int.cast_eq_zero.mp ha0R
  have ht1 : t₁ = 1 := by
    have := congrArg Subtype.val ha
    simpa [ha0] using this.symm
  have hv1 : v₁ = 0 := by
    have h1 : φ t₁ = 1 := by rw [ht1, map_one]
    have h := congrArg (fun ψ : ℂ ≃ᵃ[ℂ] ℂ ↦ ψ 0) (hφ₁.symm.trans h1)
    simpa using h
  apply hdet
  simp [hv1]

private noncomputable def omegaThree : ℂˣ :=
  Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / 3)) (Complex.exp_ne_zero _)

private lemma omegaThree_pow_three : omegaThree ^ 3 = 1 := by
  ext
  change Complex.exp (2 * Real.pi * Complex.I / 3) ^ 3 = 1
  rw [← Complex.exp_nat_mul,
    show (3 : ℕ) * (2 * Real.pi * Complex.I / 3) = 2 * Real.pi * Complex.I by ring,
    Complex.exp_two_pi_mul_I]

private lemma omegaThree_im_pos : 0 < (omegaThree : ℂ).im := by
  change 0 < (Complex.exp (2 * Real.pi * Complex.I / 3)).im
  rw [Complex.exp_im]
  have hre : (2 * Real.pi * Complex.I / 3).re = 0 := by simp
  have him : (2 * Real.pi * Complex.I / 3).im = 2 * Real.pi / 3 := by simp
  rw [hre, him, Real.exp_zero, one_mul]
  exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])

private lemma omegaThree_ne_one : omegaThree ≠ 1 := by
  intro h
  have him := congrArg (fun u : ℂˣ ↦ (u : ℂ).im) h
  simp only [Units.val_one, Complex.one_im] at him
  exact omegaThree_im_pos.ne' him

private lemma omegaThree_sq_ne_one : omegaThree * omegaThree ≠ 1 := by
  intro h
  have h3 : omegaThree ^ 3 = omegaThree * (omegaThree * omegaThree) := by
    rw [pow_succ, pow_two, mul_assoc]
  rw [omegaThree_pow_three, h, mul_one] at h3
  exact omegaThree_ne_one h3.symm

/-- The Euclidean triangle group `Δ(3, 3, 3)` contains a `ℤ²` subgroup of commuting
translations, hence cannot be isomorphic to a Fuchsian subgroup of `PSL(2, ℝ)`. -/
theorem not_exists_fuchsian_triangleGroup_three_three_three :
    ¬ ∃ Γ : Subgroup PSL(2, ℝ), IsFuchsian Γ ∧ Nonempty (TauCeti.TriangleGroup 3 3 3 ≃* Γ) := by
  let ω := omegaThree
  let φ : TauCeti.TriangleGroup 3 3 3 →* (ℂ ≃ᵃ[ℂ] ℂ) :=
    TauCeti.TriangleGroup.affineRep ω ω omegaThree_pow_three omegaThree_pow_three
      (by rw [mul_pow, omegaThree_pow_three, one_mul]) omegaThree_sq_ne_one
  let x := TauCeti.TriangleGroup.x 3 3 3
  let y := TauCeti.TriangleGroup.y 3 3 3
  have hx : x ^ 3 = 1 := TauCeti.TriangleGroup.x_pow 3 3 3
  have hy : y ^ 3 = 1 := TauCeti.TriangleGroup.y_pow 3 3 3
  have hyx : (y * x) ^ 3 = 1 := TauCeti.TriangleGroup.y_mul_x_pow 3 3 3
  have hx_inv : x⁻¹ * x⁻¹ = x := by
    have h1 : x⁻¹ * x⁻¹ * x⁻¹ = 1 := by
      calc x⁻¹ * x⁻¹ * x⁻¹ = x⁻¹ ^ 3 := by simp only [pow_succ, pow_zero, one_mul]
        _ = (x ^ 3)⁻¹ := by rw [inv_pow]
        _ = 1 := by rw [hx, inv_one]
    simpa [mul_assoc] using congrArg (fun g ↦ g * x) h1
  have hy_sq : y * y = y⁻¹ := eq_inv_of_mul_eq_one_left (by simpa [pow_succ] using hy)
  have hprod : y * x * y = x⁻¹ * y⁻¹ * x⁻¹ := by
    have h1 : (y * x * y) * (x * y * x) = 1 := by
      simpa [pow_succ, mul_assoc] using hyx
    have h2 := eq_inv_of_mul_eq_one_left h1
    simpa [_root_.mul_inv_rev, mul_assoc] using h2
  have hcomm : (x⁻¹ * y) * (y * x⁻¹) = (y * x⁻¹) * (x⁻¹ * y) := by
    calc (x⁻¹ * y) * (y * x⁻¹)
        = x⁻¹ * (y * y) * x⁻¹ := by simp [mul_assoc]
      _ = x⁻¹ * y⁻¹ * x⁻¹ := by rw [hy_sq]
      _ = y * x * y := hprod.symm
      _ = y * (x⁻¹ * x⁻¹) * y := by rw [hx_inv]
      _ = (y * x⁻¹) * (x⁻¹ * y) := by simp [mul_assoc]
  let v₁ : ℂ := ((ω⁻¹ : ℂˣ) : ℂ) - 1
  let v₂ : ℂ := 1 - (ω : ℂ)
  have hφ₁ : φ (x⁻¹ * y) = AffineEquiv.constVAdd ℂ ℂ v₁ := by
    simp only [φ, x, y, map_mul, map_inv, TauCeti.TriangleGroup.affineRep_x,
      TauCeti.TriangleGroup.affineRep_y]
    rw [← _root_.map_inv]
    ext z
    simp only [AffineEquiv.coe_mul, Function.comp_apply,
      AffineEquiv.coe_homothetyUnitsMulHom_apply, AffineMap.homothety_apply, vsub_eq_sub,
      vadd_eq_add, smul_eq_mul, AffineEquiv.constVAdd_apply, v₁, Units.val_inv_eq_inv_val]
    have hmul : (ω : ℂ)⁻¹ * (ω : ℂ) = 1 := inv_mul_cancel₀ (Units.ne_zero ω)
    linear_combination (z - 1) * hmul
  have hφ₂ : φ (y * x⁻¹) = AffineEquiv.constVAdd ℂ ℂ v₂ := by
    simp only [φ, x, y, map_mul, map_inv, TauCeti.TriangleGroup.affineRep_x,
      TauCeti.TriangleGroup.affineRep_y]
    rw [← _root_.map_inv]
    ext z
    simp only [AffineEquiv.coe_mul, Function.comp_apply,
      AffineEquiv.coe_homothetyUnitsMulHom_apply, AffineMap.homothety_apply, vsub_eq_sub,
      vadd_eq_add, smul_eq_mul, AffineEquiv.constVAdd_apply, v₂, Units.val_inv_eq_inv_val]
    have hmul : (ω : ℂ) * (ω : ℂ)⁻¹ = 1 := mul_inv_cancel₀ (Units.ne_zero ω)
    linear_combination z * hmul
  have hv1_eq : v₁ = ((ω⁻¹ : ℂˣ) : ℂ) * v₂ := by
    simp only [v₁, v₂, mul_sub, mul_one, Units.val_inv_eq_inv_val]
    rw [inv_mul_cancel₀ (Units.ne_zero ω)]
  have hv2_ne : v₂ ≠ 0 := sub_ne_zero.mpr fun h ↦
    omegaThree_ne_one (Units.ext h.symm)
  have hwinv_im : (((ω⁻¹ : ℂˣ) : ℂ)).im ≠ 0 := by
    rw [Units.val_inv_eq_inv_val, Complex.inv_im]
    have hω_im : 0 < (ω : ℂ).im := omegaThree_im_pos
    exact div_ne_zero (neg_ne_zero.mpr hω_im.ne')
      (Complex.normSq_pos.mpr (Units.ne_zero ω)).ne'
  have hdet : v₁.re * v₂.im - v₁.im * v₂.re ≠ 0 := by
    rw [hv1_eq]
    have hid : (((ω⁻¹ : ℂˣ) : ℂ) * v₂).re * v₂.im - (((ω⁻¹ : ℂˣ) : ℂ) * v₂).im * v₂.re =
        -((((ω⁻¹ : ℂˣ) : ℂ)).im * (v₂.re ^ 2 + v₂.im ^ 2)) := by
      simp only [Complex.mul_re, Complex.mul_im]
      ring
    rw [hid]
    have hnorm : v₂.re ^ 2 + v₂.im ^ 2 ≠ 0 := by
      intro h0
      have hsq := Complex.normSq_eq_zero.mp (by simpa [Complex.normSq_apply, sq] using h0)
      exact hv2_ne hsq
    exact neg_ne_zero.mpr (mul_ne_zero hwinv_im hnorm)
  exact not_exists_fuchsian_of_comm_translations φ hcomm hφ₁ hφ₂ hdet

/-- The Euclidean triangle group `Δ(2, 4, 4)` contains a `ℤ²` subgroup of commuting
translations, hence cannot be isomorphic to a Fuchsian subgroup of `PSL(2, ℝ)`. -/
theorem not_exists_fuchsian_triangleGroup_two_four_four :
    ¬ ∃ Γ : Subgroup PSL(2, ℝ), IsFuchsian Γ ∧ Nonempty (TauCeti.TriangleGroup 2 4 4 ≃* Γ) := by
  let ω : ℂˣ := -1
  let η : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero
  have hω : ω ^ 2 = 1 := by ext; simp [ω]
  have hη : η ^ 4 = 1 := by ext; simp [η]
  have hωη : (ω * η) ^ 4 = 1 := by
    ext
    simp only [ω, η, Units.val_pow_eq_pow_val, Units.val_mul, Units.val_neg, Units.val_one,
      Units.val_mk0]
    calc ((-1 : ℂ) * Complex.I) ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = 1 := by simp [Complex.I_sq]
  have hωη1 : ω * η ≠ 1 := by
    intro h
    have him := congrArg (fun u : ℂˣ ↦ (u : ℂ).im) h
    simp [ω, η] at him
  let φ : TauCeti.TriangleGroup 2 4 4 →* (ℂ ≃ᵃ[ℂ] ℂ) :=
    TauCeti.TriangleGroup.affineRep ω η hω hη hωη hωη1
  let x := TauCeti.TriangleGroup.x 2 4 4
  let y := TauCeti.TriangleGroup.y 2 4 4
  have hx : x * x = 1 := by simpa [sq] using TauCeti.TriangleGroup.x_pow 2 4 4
  have hx_inv : x⁻¹ = x := inv_eq_of_mul_eq_one_right hx
  have hy4 : y ^ 4 = 1 := TauCeti.TriangleGroup.y_pow 2 4 4
  have hy3 : y ^ 3 = y⁻¹ := eq_inv_of_mul_eq_one_left (by simpa [pow_succ, mul_assoc] using hy4)
  have hyx4 : (y * x) ^ 4 = 1 := TauCeti.TriangleGroup.y_mul_x_pow 2 4 4
  have hsq_inv : ((y * x) ^ 2)⁻¹ = (y * x) ^ 2 :=
    inv_eq_of_mul_eq_one_left (by simpa [← pow_add] using hyx4)
  have hquad : x * y⁻¹ * x * y⁻¹ = y * x * y * x := by
    have h := hsq_inv
    rw [sq, _root_.mul_inv_rev, _root_.mul_inv_rev, hx_inv] at h
    simpa [mul_assoc] using h
  have hcomm : (x * y ^ 2) * (y * x * y) = (y * x * y) * (x * y ^ 2) := by
    calc (x * y ^ 2) * (y * x * y)
        = x * y ^ 3 * x * y := by simp [pow_succ, mul_assoc]
      _ = x * y⁻¹ * x * y := by rw [hy3]
      _ = (x * y⁻¹ * x * y⁻¹) * y ^ 2 := by simp [sq, mul_assoc]
      _ = (y * x * y * x) * y ^ 2 := by rw [hquad]
      _ = (y * x * y) * (x * y ^ 2) := by simp [mul_assoc]
  have hφ₁ : φ (x * y ^ 2) = AffineEquiv.constVAdd ℂ ℂ (-2) := by
    ext z
    simp only [φ, x, y, map_mul, pow_two, TauCeti.TriangleGroup.affineRep_x,
      TauCeti.TriangleGroup.affineRep_y, AffineEquiv.coe_mul, Function.comp_apply,
      AffineEquiv.coe_homothetyUnitsMulHom_apply, AffineMap.homothety_apply, vsub_eq_sub,
      vadd_eq_add, smul_eq_mul, AffineEquiv.constVAdd_apply, ω, η]
    simp only [Units.val_neg, Units.val_one, Units.val_mk0]
    linear_combination (1 - z) * Complex.I_sq
  have hφ₂ : φ (y * x * y) = AffineEquiv.constVAdd ℂ ℂ (-2 * Complex.I) := by
    ext z
    simp only [φ, x, y, map_mul, TauCeti.TriangleGroup.affineRep_x,
      TauCeti.TriangleGroup.affineRep_y, AffineEquiv.coe_mul, Function.comp_apply,
      AffineEquiv.coe_homothetyUnitsMulHom_apply, AffineMap.homothety_apply, vsub_eq_sub,
      vadd_eq_add, smul_eq_mul, AffineEquiv.constVAdd_apply, ω, η]
    simp only [Units.val_neg, Units.val_one, Units.val_mk0]
    linear_combination (1 - z) * Complex.I_sq
  have hdet : (-2 : ℂ).re * (-2 * Complex.I).im - (-2 : ℂ).im * (-2 * Complex.I).re ≠ 0 := by
    norm_num
  exact not_exists_fuchsian_of_comm_translations φ hcomm hφ₁ hφ₂ hdet

/-- The Euclidean triangle group `Δ(2, 3, 6)` contains a `ℤ²` subgroup of commuting
translations, hence cannot be isomorphic to a Fuchsian subgroup of `PSL(2, ℝ)`. -/
theorem not_exists_fuchsian_triangleGroup_two_three_six :
    ¬ ∃ Γ : Subgroup PSL(2, ℝ), IsFuchsian Γ ∧ Nonempty (TauCeti.TriangleGroup 2 3 6 ≃* Γ) := by
  let ω : ℂˣ := -1
  let η : ℂˣ := omegaThree
  have hω : ω ^ 2 = 1 := by ext; simp [ω]
  have hωη : (ω * η) ^ 6 = 1 := by
    ext
    have h6 : ((ω * η : ℂˣ) : ℂ) ^ 6 = ((omegaThree : ℂ) ^ 3) ^ 2 := by
      simp only [ω, η, Units.val_mul, Units.val_neg, Units.val_one]
      ring
    have h3 : (omegaThree : ℂ) ^ 3 = 1 := by
      simpa using congrArg Units.val omegaThree_pow_three
    rw [Units.val_pow_eq_pow_val, h6, h3, one_pow, Units.val_one]
  have hωη1 : ω * η ≠ 1 := by
    intro h
    have him : -(omegaThree : ℂ).im = 0 := by
      simpa [ω, η] using congrArg (fun u : ℂˣ ↦ (u : ℂ).im) h
    exact omegaThree_im_pos.ne' (neg_eq_zero.mp him)
  let φ : TauCeti.TriangleGroup 2 3 6 →* (ℂ ≃ᵃ[ℂ] ℂ) :=
    TauCeti.TriangleGroup.affineRep ω η hω omegaThree_pow_three hωη hωη1
  let x := TauCeti.TriangleGroup.x 2 3 6
  let y := TauCeti.TriangleGroup.y 2 3 6
  have hx : x * x = 1 := by simpa [sq] using TauCeti.TriangleGroup.x_pow 2 3 6
  have hx_inv : x⁻¹ = x := inv_eq_of_mul_eq_one_right hx
  have hy3 : y ^ 3 = 1 := TauCeti.TriangleGroup.y_pow 2 3 6
  have hy_sq : y * y = y⁻¹ := eq_inv_of_mul_eq_one_left (by simpa [pow_succ] using hy3)
  have hy_inv_sq : y⁻¹ * y⁻¹ = y := by
    have h1 : y⁻¹ * y⁻¹ * y⁻¹ = 1 := by
      calc y⁻¹ * y⁻¹ * y⁻¹ = y⁻¹ ^ 3 := by simp only [pow_succ, pow_zero, one_mul]
        _ = (y ^ 3)⁻¹ := by rw [inv_pow]
        _ = 1 := by rw [hy3, inv_one]
    simpa [mul_assoc] using congrArg (fun g ↦ g * y) h1
  have hyx6 : (y * x) ^ 6 = 1 := TauCeti.TriangleGroup.y_mul_x_pow 2 3 6
  have hcub_inv : ((y * x) ^ 3)⁻¹ = (y * x) ^ 3 :=
    inv_eq_of_mul_eq_one_left (by simpa [← pow_add] using hyx6)
  have hsix : x * y⁻¹ * x * y⁻¹ * x * y⁻¹ = y * x * y * x * y * x := by
    have h := hcub_inv
    rw [pow_succ, pow_two, _root_.mul_inv_rev, _root_.mul_inv_rev, _root_.mul_inv_rev,
      _root_.mul_inv_rev, hx_inv] at h
    simpa only [mul_assoc] using h
  have hcomm : (x * y * x * y⁻¹) * (y * x * y * x * y) =
      (y * x * y * x * y) * (x * y * x * y⁻¹) := by
    have hlhs : (x * y * x * y⁻¹) * (y * x * y * x * y) = x * y⁻¹ * x * y := by
      calc (x * y * x * y⁻¹) * (y * x * y * x * y)
          = x * y * (x * (y⁻¹ * y) * x) * y * x * y := by simp [mul_assoc]
        _ = x * (y * y) * x * y := by simp [mul_assoc, hx]
        _ = x * y⁻¹ * x * y := by rw [hy_sq]
    have hrhs : (y * x * y * x * y) * (x * y * x * y⁻¹) = x * y⁻¹ * x * y := by
      have hm := congrArg (fun g ↦ g * (y * x * y⁻¹)) hsix
      calc (y * x * y * x * y) * (x * y * x * y⁻¹)
          = (y * x * y * x * y * x) * (y * x * y⁻¹) := by simp [mul_assoc]
        _ = (x * y⁻¹ * x * y⁻¹ * x * y⁻¹) * (y * x * y⁻¹) := by rw [← hm]
        _ = x * y⁻¹ * x * y⁻¹ * (x * (y⁻¹ * y) * x) * y⁻¹ := by simp [mul_assoc]
        _ = x * y⁻¹ * x * (y⁻¹ * y⁻¹) := by simp [mul_assoc, hx]
        _ = x * y⁻¹ * x * y := by rw [hy_inv_sq]
    exact hlhs.trans hrhs.symm
  let v₁ : ℂ := 2 * (η : ℂ) - 2
  let v₂ : ℂ := (η : ℂ) * v₁
  have hφ₁ : φ (x * y * x * y⁻¹) = AffineEquiv.constVAdd ℂ ℂ v₁ := by
    simp only [φ, x, y, map_mul, map_inv, TauCeti.TriangleGroup.affineRep_x,
      TauCeti.TriangleGroup.affineRep_y]
    rw [← _root_.map_inv]
    ext z
    simp only [AffineEquiv.coe_mul, Function.comp_apply,
      AffineEquiv.coe_homothetyUnitsMulHom_apply, AffineMap.homothety_apply, vsub_eq_sub,
      vadd_eq_add, smul_eq_mul, AffineEquiv.constVAdd_apply, v₁, ω, η, Units.val_neg,
      Units.val_one, Units.val_inv_eq_inv_val]
    have hmul : (omegaThree : ℂ) * (omegaThree : ℂ)⁻¹ = 1 :=
      mul_inv_cancel₀ (Units.ne_zero omegaThree)
    linear_combination (z - 1) * hmul
  have hφ₂ : φ (y * x * y * x * y) = AffineEquiv.constVAdd ℂ ℂ v₂ := by
    ext z
    simp only [φ, x, y, map_mul, TauCeti.TriangleGroup.affineRep_x,
      TauCeti.TriangleGroup.affineRep_y, AffineEquiv.coe_mul, Function.comp_apply,
      AffineEquiv.coe_homothetyUnitsMulHom_apply, AffineMap.homothety_apply, vsub_eq_sub,
      vadd_eq_add, smul_eq_mul, AffineEquiv.constVAdd_apply, v₂, v₁, ω, η]
    simp only [Units.val_neg, Units.val_one]
    have hη3 : (omegaThree : ℂ) ^ 3 = 1 := by
      simpa using congrArg Units.val omegaThree_pow_three
    linear_combination (z - 1) * hη3
  have hv1_ne : v₁ ≠ 0 := by
    intro h
    have him : 2 * (omegaThree : ℂ).im = 0 := by
      simpa [v₁, η] using congrArg Complex.im h
    exact omegaThree_im_pos.ne' (by linarith)
  have hdet : v₁.re * v₂.im - v₁.im * v₂.re ≠ 0 := by
    have hid : v₁.re * ((η : ℂ) * v₁).im - v₁.im * ((η : ℂ) * v₁).re =
        (η : ℂ).im * (v₁.re ^ 2 + v₁.im ^ 2) := by
      simp only [Complex.mul_re, Complex.mul_im]
      ring
    rw [show v₂ = (η : ℂ) * v₁ from rfl, hid]
    have hnorm : v₁.re ^ 2 + v₁.im ^ 2 ≠ 0 := by
      intro h0
      have hsq := Complex.normSq_eq_zero.mp (by simpa [Complex.normSq_apply, sq] using h0)
      exact hv1_ne hsq
    have hη_im : 0 < (η : ℂ).im := omegaThree_im_pos
    exact mul_ne_zero hη_im.ne' hnorm
  exact not_exists_fuchsian_of_comm_translations φ hcomm hφ₁ hφ₂ hdet

/-- Literal refutation of `triangleFuchsian` (`main.tex:148-150`): it is false that every
triangle group `Δ(m, n, k)` (`m, n, k ∈ ℕ`) is isomorphic to a Fuchsian subgroup of `PSL(2, ℝ)`.
-/
theorem triangleFuchsian_literal_false :
    ¬ (∀ m n k : ℕ, ∃ Γ : Subgroup PSL(2, ℝ),
      IsFuchsian Γ ∧ Nonempty (TauCeti.TriangleGroup m n k ≃* Γ)) :=
  fun h ↦ not_exists_fuchsian_triangleGroup_two_three_two (h 2 3 2)

/-! ### Sharp repairs of `triangleFuchsian`: hyperbolic case -/

/-- Sharp hyperbolic repair of `triangleFuchsian` (`TauCeti.TriangleOrder` version): every
hyperbolic triple `(p, q, r)` is realized by a cofinite Fuchsian triangle group in `PSL(2, ℝ)`. -/
theorem triangleFuchsian_of_isHyperbolic {p q r : TauCeti.TriangleOrder}
    (h : p.IsHyperbolic q r) :
    ∃ Γ : Subgroup PSL(2, ℝ), IsFuchsian Γ ∧ Γ.IsCofinite ∧
      Nonempty (TauCeti.TriangleGroup p.order q.order r.order ≃* Γ) := by
  obtain ⟨P, _, _, _, hcof, heq⟩ := h.exists_isCofinite_triangleGroup
  exact ⟨P.triangleGroup, (isFuchsian_iff _).mpr hcof.discreteTopology, hcof, heq⟩

private def toTriangleOrder (m : ℕ) (hm : m = 0 ∨ 2 ≤ m) : TauCeti.TriangleOrder :=
  if h : m = 0 then .cusp else .elliptic m (hm.resolve_left h)

private lemma order_toTriangleOrder (m : ℕ) (hm : m = 0 ∨ 2 ≤ m) :
    (toTriangleOrder m hm).order = m := by
  by_cases h : m = 0
  · subst h; simp [toTriangleOrder]
  · simp [toTriangleOrder, h]

private lemma reciprocal_toTriangleOrder (m : ℕ) (hm : m = 0 ∨ 2 ≤ m) :
    (toTriangleOrder m hm).reciprocal = if m = 0 then (0 : ℝ) else (m : ℝ)⁻¹ := by
  by_cases h : m = 0
  · subst h; simp [toTriangleOrder]
  · simp [toTriangleOrder, h]

/-- Sharp hyperbolic repair of `triangleFuchsian` (`ℕ`-parameterized version, allowing cusps
`m = 0` and elliptic orders `≥ 2` with reciprocal sum `< 1`). -/
theorem triangleFuchsian_of_hyperbolic_params {m n k : ℕ}
    (hm : m = 0 ∨ 2 ≤ m) (hn : n = 0 ∨ 2 ≤ n) (hk : k = 0 ∨ 2 ≤ k)
    (hhyp : (if m = 0 then (0 : ℝ) else (m : ℝ)⁻¹) +
      (if n = 0 then (0 : ℝ) else (n : ℝ)⁻¹) +
      (if k = 0 then (0 : ℝ) else (k : ℝ)⁻¹) < 1) :
    ∃ Γ : Subgroup PSL(2, ℝ), IsFuchsian Γ ∧ Γ.IsCofinite ∧
      Nonempty (TauCeti.TriangleGroup m n k ≃* Γ) := by
  let p := toTriangleOrder m hm
  let q := toTriangleOrder n hn
  let r := toTriangleOrder k hk
  have hpqr : p.IsHyperbolic q r := by
    rw [TauCeti.TriangleOrder.isHyperbolic_iff]
    simpa only [p, q, r, reciprocal_toTriangleOrder] using hhyp
  obtain ⟨Γ, hΓ, hcof, ⟨e⟩⟩ := triangleFuchsian_of_isHyperbolic hpqr
  rw [order_toTriangleOrder, order_toTriangleOrder, order_toTriangleOrder] at e
  exact ⟨Γ, hΓ, hcof, ⟨e⟩⟩

/-- Convenient hyperbolic realization of `Δ(m, n, k)` for positive parameters `m, n, k ≥ 2` with
`m⁻¹ + n⁻¹ + k⁻¹ < 1`. -/
theorem exists_fuchsian_triangleGroup_of_hyperbolic_params {m n k : ℕ}
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hk : 2 ≤ k)
    (hhyp : (m : ℝ)⁻¹ + (n : ℝ)⁻¹ + (k : ℝ)⁻¹ < 1) :
    ∃ (Γ : Subgroup PSL(2, ℝ)) (_ : TauCeti.TriangleGroup m n k ≃* Γ), IsFuchsian Γ := by
  have hm0 : m ≠ 0 := by omega
  have hn0 : n ≠ 0 := by omega
  have hk0 : k ≠ 0 := by omega
  obtain ⟨Γ, hΓ, _, ⟨e⟩⟩ := triangleFuchsian_of_hyperbolic_params
    (Or.inr hm) (Or.inr hn) (Or.inr hk) (by simpa [hm0, hn0, hk0] using hhyp)
  exact ⟨Γ, e, hΓ⟩

/-! ### Sharp repairs of `triangleFuchsian`: order-1 cyclic case -/

private lemma sl2r_rotation_pow (θ : ℝ) (n : ℕ) :
    rotation θ ^ n = rotation (n * θ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, ← rotation_add, Nat.cast_succ, add_mul, one_mul]

private lemma sl2r_rotation_pi : rotation Real.pi = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coe_rotation]

private lemma orderOf_psl_rotation_pi_div {d : ℕ} (hd : 0 < d) :
    orderOf ((rotation (Real.pi / d) : SL(2, ℝ)) : PSL(2, ℝ)) = d := by
  refine (orderOf_eq_iff hd).mpr ⟨?_, fun k hkd hk0 ↦ ?_⟩
  · have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    rw [← QuotientGroup.mk_pow, sl2r_rotation_pow, mul_div_cancel₀ _ hdR, sl2r_rotation_pi,
      Matrix.ProjectiveSpecialLinearGroup.mk_neg, QuotientGroup.mk_one]
  · intro hpow
    rw [← QuotientGroup.mk_pow, sl2r_rotation_pow, QuotientGroup.eq_one_iff,
      Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one] at hpow
    have hsin : Real.sin ((k : ℝ) * (Real.pi / d)) = 0 := by
      rcases hpow with h | h <;> have h01 := congrArg (fun A : SL(2, ℝ) ↦ A 0 1) h <;>
        simpa [coe_rotation] using h01
    have hk_pos : 0 < (k : ℝ) * (Real.pi / d) := by
      have : (0 : ℝ) < k := Nat.cast_pos.mpr hk0
      have : (0 : ℝ) < d := Nat.cast_pos.mpr hd
      positivity
    have hk_lt : (k : ℝ) * (Real.pi / d) < Real.pi := by
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
      have hk_lt_d : (k : ℝ) < d := Nat.cast_lt.mpr hkd
      rw [mul_div_assoc', div_lt_iff₀ hd_pos]
      nlinarith [Real.pi_pos]
    exact (Real.sin_pos_of_pos_of_lt_pi hk_pos hk_lt).ne' hsin

private lemma genA_eq_sanovA : genA = Fuchsian.sanovA := by
  rw [genA_def, Fuchsian.sanovA_def]
  congr 1
  have hT : ModularGroup.T ^ (2 : ℤ) = ModularGroup.T * ModularGroup.T := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, sq]
  rw [hT]
  apply Matrix.SpecialLinearGroup.ext
  intro a b
  rw [Matrix.SpecialLinearGroup.coe_mul, Fuchsian.sanovMatA_coe, ModularGroup.coe_T]
  fin_cases a <;> fin_cases b <;> decide

private lemma orderOf_genA : orderOf genA = 0 := by
  rw [genA_eq_sanovA, orderOf_eq_zero_iff']
  intro n hn hpow
  have h1 : Fuchsian.sanovA = 1 :=
    Fuchsian.sanovSubgroup_torsionFree _ Fuchsian.sanovA_mem_sanovSubgroup n hn hpow
  have hof : FreeGroup.lift Fuchsian.sanovGens (FreeGroup.of (0 : Fin 2)) =
      FreeGroup.lift Fuchsian.sanovGens 1 := by
    simpa [Fuchsian.sanovGens_zero] using h1
  have hne := congrArg (FreeGroup.lift fun _ : Fin 2 ↦ (-1 : ℤˣ)) (Fuchsian.sanov_free hof)
  simp at hne

/-- Every cyclic group `Multiplicative (ZMod d)` (`d : ℕ`, including `d = 0` for `ℤ`) is
isomorphic to a Fuchsian subgroup of `PSL(2, ℝ)`: `⟨genA⟩ ≤ Γ(2)` for `d = 0`, and
`⟨rotation (π / d)⟩` for `d > 0`. -/
theorem exists_fuchsian_equiv_zmod (d : ℕ) :
    ∃ Γ : Subgroup PSL(2, ℝ), IsFuchsian Γ ∧ Nonempty (Multiplicative (ZMod d) ≃* Γ) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨Subgroup.zpowers genA, ?_, ⟨?_⟩⟩
    · have hle : Subgroup.zpowers genA ≤ Fuchsian.sanovSubgroup :=
        Subgroup.zpowers_le.mpr (genA_eq_sanovA ▸ Fuchsian.sanovA_mem_sanovSubgroup)
      exact (isFuchsian_iff _).mpr
        (DiscreteTopology.of_subset Fuchsian.sanovSubgroup_discreteTopology hle)
    · let g : Subgroup.zpowers genA := ⟨genA, Subgroup.mem_zpowers genA⟩
      have hcard : Nat.card (Subgroup.zpowers genA) = 0 := by
        rw [Nat.card_zpowers, orderOf_genA]
      exact zmodMulEquivOfGenerator (g := g) (fun x ↦ by
        obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp x.2
        exact Subgroup.mem_zpowers_iff.mpr ⟨k, Subtype.ext hk⟩) hcard
  · let r : PSL(2, ℝ) := (rotation (Real.pi / d) : SL(2, ℝ))
    let Γ : Subgroup PSL(2, ℝ) := Subgroup.zpowers r
    have hcard : Nat.card Γ = d := by
      rw [Nat.card_zpowers, orderOf_psl_rotation_pi_div hd]
    have hfin : Finite Γ := (Nat.card_pos_iff.mp (hcard ▸ hd)).2
    have hdisc : IsFuchsian Γ := (isFuchsian_iff _).mpr
      (DiscreteTopology.of_finite_of_isClosed_singleton fun _ ↦ isClosed_singleton)
    let g : Γ := ⟨r, Subgroup.mem_zpowers r⟩
    refine ⟨Γ, hdisc, ⟨zmodMulEquivOfGenerator (g := g) (fun x ↦ by
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp x.2
      exact Subgroup.mem_zpowers_iff.mpr ⟨k, Subtype.ext hk⟩) hcard⟩⟩

/-- Sharp cyclic repair of `triangleFuchsian`: whenever at least one parameter `m`, `n`, or `k`
equals `1`, `Δ(m, n, k)` is cyclic and isomorphic to a Fuchsian subgroup of `PSL(2, ℝ)`. -/
theorem triangleFuchsian_of_eq_one {m n k : ℕ} (h : m = 1 ∨ n = 1 ∨ k = 1) :
    ∃ Γ : Subgroup PSL(2, ℝ), IsFuchsian Γ ∧ Nonempty (TauCeti.TriangleGroup m n k ≃* Γ) := by
  rcases h with rfl | rfl | rfl
  · obtain ⟨Γ, hΓ, ⟨e⟩⟩ := exists_fuchsian_equiv_zmod (Nat.gcd n k)
    exact ⟨Γ, hΓ, ⟨(TauCeti.TriangleGroup.equivCyclic n k).trans e⟩⟩
  · obtain ⟨Γ, hΓ, ⟨e⟩⟩ := exists_fuchsian_equiv_zmod (Nat.gcd m k)
    exact ⟨Γ, hΓ, ⟨(TauCeti.TriangleGroup.swapXY m 1 k).trans
      ((TauCeti.TriangleGroup.equivCyclic m k).trans e)⟩⟩
  · obtain ⟨Γ, hΓ, ⟨e⟩⟩ := exists_fuchsian_equiv_zmod (Nat.gcd n m)
    exact ⟨Γ, hΓ, ⟨(TauCeti.TriangleGroup.swapXZ m n 1).trans
      ((TauCeti.TriangleGroup.equivCyclic n m).trans e)⟩⟩

end Papers.arxiv_2103_10407
