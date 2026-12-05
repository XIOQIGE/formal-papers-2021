module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenyuan Li, Anatoly Alikhanov, Yalchin
   Efendiev, Wing Tat Leung, "Partially Explicit Time Discretization for Nonlinear Time
   Fractional Diffusion Equations", arXiv:2110.13248, https://arxiv.org/abs/2110.13248, DOI:
   https://doi.org/10.1016/j.cnsns.2022.106440. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_13248.PermeabilityForms
public import TauCeti.Analysis.Sobolev.W1p.Extension

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Weighted Energy Hilbert Space `WeightedH10` and Subdomain Embeddings

This module constructs the contrast-weighted energy Hilbert space $V = (H^1_0(\Omega),
\|\kappa^{1/2}\nabla\cdot\|_{L^2})$, its continuous linear equivalence with `TauCeti.W1p0`, its
injective dense-range Gelfand pivot inclusion into $L^2(\Omega)$, the $C^2$ Fréchet derivatives
of the quadratic Dirichlet energy $F(u) = \frac{1}{2}\int_\Omega \kappa |\nabla u|^2$, and the
isometric zero-extension subdomain embeddings $H^1_0(S) \hookrightarrow H^1_0(\Omega)$
(`arXiv:2110.13248v1`).

## Main declarations

- `WeightedH10`, `toW1p0CLE`, `weightedValueL`, `weightedDirichletEnergy`: weighted energy Hilbert
  space $V$, topological equivalence with $H^1_0(\Omega)$, dense injective pivot map into
  $L^2(\Omega)$, and first/second Fréchet derivatives of
  $F(u) = \frac{1}{2}\int_\Omega \kappa |\nabla u|^2$.
- `l2SubdomainEmbed`, `subdomainEmbed`, `weightedDirichletForm_subdomainEmbed`,
  `weightedDirichletForm_subdomainEmbed_eq_zero_of_disjoint`: isometric zero-extension embeddings
  $L^2(S) \hookrightarrow L^2(\Omega)$ and $H^1_0(S) \hookrightarrow H^1_0(\Omega)$ preserving
  weighted Dirichlet and $L^2$ pairings.

## Source correspondence

- Section 2, Example 1 (`paper1.tex`, lines 244–252):
  weighted energy norm $\|v\|_V = \|\kappa^{1/2}\nabla v\|$, first/second variational derivatives of
  $F(u) = \frac{1}{2}\int_\Omega \kappa |\nabla u|^2$ with $c(u) = C(u) = 1$.
- Section 4.1 (`paper1.tex`, lines 576–620, 662–677): local
  zero-trace spaces $V(S) = H^1_0(S) \hookrightarrow H^1_0(\Omega)$ and preservation of
  $a(\cdot,\cdot)$ and $s(\cdot,\cdot)$ under zero extension.
-/

public section

noncomputable section

namespace Papers.arxiv_2110_13248

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace

/-! ### 1. Weighted energy Hilbert space `WeightedH10` and `C²` Fréchet calculus -/

/-- The contrast-weighted Sobolev energy space `V = (H¹₀(Ω), ‖κ^{1/2} ∇·‖_{L²})`. -/
@[ext]
structure WeightedH10 {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin (d + 1))))
    (κ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) where
  /-- Construct an element of `WeightedH10 Ω κ` from `u ∈ H¹₀(Ω)`. -/
  ofW1p0 ::
  /-- Underlying zero-trace Sobolev function in `H¹₀(Ω)`. -/
  toW1p0 : TauCeti.W1p0 volume Ω 2

namespace WeightedH10

section Algebraic

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
  {κ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}

@[simp, grind =]
theorem ofW1p0_toW1p0 (u : WeightedH10 Ω κ) : ofW1p0 u.toW1p0 = u :=
  rfl

/-- Additive commutative group structure on `WeightedH10 Ω κ`. -/
instance instAddCommGroup : AddCommGroup (WeightedH10 Ω κ) where
  zero := ⟨0⟩
  add u v := ⟨u.toW1p0 + v.toW1p0⟩
  neg u := ⟨-u.toW1p0⟩
  sub u v := ⟨u.toW1p0 - v.toW1p0⟩
  nsmul n u := ⟨n • u.toW1p0⟩
  zsmul n u := ⟨n • u.toW1p0⟩
  add_assoc _ _ _ := WeightedH10.ext (add_assoc _ _ _)
  zero_add _ := WeightedH10.ext (zero_add _)
  add_zero _ := WeightedH10.ext (add_zero _)
  nsmul_zero _ := WeightedH10.ext (zero_smul ℕ _)
  nsmul_succ n u := WeightedH10.ext (succ_nsmul u.toW1p0 n)
  sub_eq_add_neg _ _ := WeightedH10.ext (sub_eq_add_neg _ _)
  zsmul_zero' _ := WeightedH10.ext (zero_smul ℤ _)
  zsmul_succ' n u := WeightedH10.ext (SubNegMonoid.zsmul_succ' n u.toW1p0)
  zsmul_neg' n u := WeightedH10.ext (SubNegMonoid.zsmul_neg' n u.toW1p0)
  neg_add_cancel _ := WeightedH10.ext (neg_add_cancel _)
  add_comm _ _ := WeightedH10.ext (add_comm _ _)

/-- Real vector space structure on `WeightedH10 Ω κ`. -/
instance instModule : Module ℝ (WeightedH10 Ω κ) where
  smul r u := ⟨r • u.toW1p0⟩
  one_smul _ := WeightedH10.ext (one_smul ℝ _)
  mul_smul _ _ _ := WeightedH10.ext (mul_smul _ _ _)
  smul_zero _ := WeightedH10.ext (smul_zero _)
  smul_add _ _ _ := WeightedH10.ext (smul_add _ _ _)
  add_smul _ _ _ := WeightedH10.ext (add_smul _ _ _)
  zero_smul _ := WeightedH10.ext (zero_smul ℝ _)

@[simp, grind =] theorem toW1p0_zero : (0 : WeightedH10 Ω κ).toW1p0 = 0 := rfl
@[simp, grind =] theorem toW1p0_add (u v : WeightedH10 Ω κ) :
    (u + v).toW1p0 = u.toW1p0 + v.toW1p0 := rfl
@[simp, grind =] theorem toW1p0_neg (u : WeightedH10 Ω κ) : (-u).toW1p0 = -u.toW1p0 := rfl
@[simp, grind =] theorem toW1p0_sub (u v : WeightedH10 Ω κ) :
    (u - v).toW1p0 = u.toW1p0 - v.toW1p0 := rfl
@[simp, grind =] theorem toW1p0_smul (r : ℝ) (u : WeightedH10 Ω κ) :
    (r • u).toW1p0 = r • u.toW1p0 := rfl

@[simp, grind =] theorem ofW1p0_zero :
    ofW1p0 (0 : TauCeti.W1p0 volume Ω 2) = (0 : WeightedH10 Ω κ) := rfl
@[simp, grind =] theorem ofW1p0_add (u v : TauCeti.W1p0 volume Ω 2) :
    (ofW1p0 (u + v) : WeightedH10 Ω κ) = ofW1p0 u + ofW1p0 v := rfl
@[simp, grind =] theorem ofW1p0_neg (u : TauCeti.W1p0 volume Ω 2) :
    (ofW1p0 (-u) : WeightedH10 Ω κ) = -ofW1p0 u := rfl
@[simp, grind =] theorem ofW1p0_sub (u v : TauCeti.W1p0 volume Ω 2) :
    (ofW1p0 (u - v) : WeightedH10 Ω κ) = ofW1p0 u - ofW1p0 v := rfl
@[simp, grind =] theorem ofW1p0_smul (r : ℝ) (u : TauCeti.W1p0 volume Ω 2) :
    (ofW1p0 (r • u) : WeightedH10 Ω κ) = r • ofW1p0 u := rfl

/-- Underlying linear isomorphism `WeightedH10 Ω κ ≃ₗ[ℝ] H¹₀(Ω)`. -/
@[expose]
def toW1p0LinearEquiv (Ω : Opens (EuclideanSpace ℝ (Fin (d + 1))))
    (κ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) :
    WeightedH10 Ω κ ≃ₗ[ℝ] TauCeti.W1p0 volume Ω 2 where
  toFun := toW1p0
  invFun := ofW1p0
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem toW1p0LinearEquiv_apply (u : WeightedH10 Ω κ) :
    toW1p0LinearEquiv Ω κ u = u.toW1p0 :=
  rfl

@[simp, grind =]
theorem toW1p0LinearEquiv_symm_apply (u : TauCeti.W1p0 volume Ω 2) :
    (toW1p0LinearEquiv Ω κ).symm u = ofW1p0 u :=
  rfl

end Algebraic

section Hilbert

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
  {κ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
  [IsSlabBoundedDomain Ω] [IsUniformlyEllipticOn Ω κ]

/-- Zero-definiteness of the weighted Dirichlet form on a slab-bounded domain. -/
theorem eq_zero_of_weightedDirichletForm_self_eq_zero
    {w : TauCeti.W1p0 volume Ω 2} (hw : weightedDirichletForm Ω κ w w = 0) : w = 0 :=
  (isCoercive_weightedDirichletForm Ω κ).elim fun C hCspec ↦ by
    have hle : C * ‖(w.1 : TauCeti.Sobolev1JetLp volume Ω 2)‖ *
        ‖(w.1 : TauCeti.Sobolev1JetLp volume Ω 2)‖ ≤ 0 := (hCspec.2 w).trans_eq hw
    have hnorm0 : ‖(w.1 : TauCeti.Sobolev1JetLp volume Ω 2)‖ = 0 := by
      by_contra hne
      have hpos : 0 < ‖(w.1 : TauCeti.Sobolev1JetLp volume Ω 2)‖ := (norm_nonneg _).lt_of_ne' hne
      linarith [mul_pos (mul_pos hCspec.1 hpos) hpos]
    exact Subtype.ext (Subtype.ext (norm_eq_zero.mp hnorm0))

/-- Auxiliary `InnerProductSpace.Core` for the weighted Dirichlet inner product on `WeightedH10`. -/
@[expose, instance_reducible]
def innerCore : InnerProductSpace.Core ℝ (WeightedH10 Ω κ) where
  inner u v := weightedDirichletForm Ω κ u.toW1p0 v.toW1p0
  conj_inner_symm u v := by
    simpa only [RCLike.conj_to_real] using weightedDirichletForm_symm Ω κ v.toW1p0 u.toW1p0
  re_inner_nonneg u := weightedDirichletForm_self_nonneg Ω κ u.toW1p0
  add_left u v w :=
    congrFun (congrArg DFunLike.coe ((weightedDirichletForm Ω κ).map_add u.toW1p0 v.toW1p0))
      w.toW1p0
  smul_left u v r :=
    (congrFun (congrArg DFunLike.coe ((weightedDirichletForm Ω κ).map_smul r u.toW1p0))
      v.toW1p0).trans (by simp)
  definite u hu := WeightedH10.ext (eq_zero_of_weightedDirichletForm_self_eq_zero hu)

/-- Energy-norm `NormedAddCommGroup` structure on `WeightedH10 Ω κ`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (WeightedH10 Ω κ) :=
  fast_instance% (innerCore (Ω := Ω) (κ := κ)).toNormedAddCommGroup

/-- Energy `InnerProductSpace ℝ` structure on `WeightedH10 Ω κ` with
`⟪u, v⟫_ℝ = weightedDirichletForm Ω κ u.toW1p0 v.toW1p0`. -/
instance instInnerProductSpace : InnerProductSpace ℝ (WeightedH10 Ω κ) :=
  fast_instance% InnerProductSpace.ofCore (innerCore (Ω := Ω) (κ := κ)).toCore

/-- Defining equation for the inner product on `WeightedH10 Ω κ`. -/
theorem inner_def (u v : WeightedH10 Ω κ) :
    ⟪u, v⟫_ℝ = weightedDirichletForm Ω κ u.toW1p0 v.toW1p0 :=
  rfl

@[simp, grind =]
theorem inner_apply (u v : WeightedH10 Ω κ) :
    ⟪u, v⟫_ℝ = weightedDirichletForm Ω κ u.toW1p0 v.toW1p0 :=
  rfl

/-- The squared norm on `WeightedH10 Ω κ` equals `weightedDirichletForm Ω κ v.toW1p0 v.toW1p0`. -/
theorem norm_sq_eq (v : WeightedH10 Ω κ) :
    ‖v‖ ^ 2 = weightedDirichletForm Ω κ v.toW1p0 v.toW1p0 :=
  (real_inner_self_eq_norm_sq v).symm

/-- The norm on `WeightedH10 Ω κ` equals `√(weightedDirichletForm Ω κ v.toW1p0 v.toW1p0)`. -/
theorem norm_eq_sqrt (v : WeightedH10 Ω κ) :
    ‖v‖ = √(weightedDirichletForm Ω κ v.toW1p0 v.toW1p0) :=
  rfl

end Hilbert

end WeightedH10

section EquivalencesAndCalculus

variable {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin (d + 1))))
  (κ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
  [IsSlabBoundedDomain Ω] [IsUniformlyEllipticOn Ω κ]

private theorem real_le_sqrt_inv_mul_of_mul_sq_le {C a b : ℝ} (hC : 0 < C) (hb : 0 ≤ b)
    (h : C * a ^ 2 ≤ b ^ 2) : a ≤ √(1 / C) * b := by
  have h2 : a ^ 2 ≤ (√(1 / C) * b) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), one_div, inv_mul_eq_div, le_div_iff₀ hC, mul_comm]
    exact h
  exact (abs_le_of_sq_le_sq' h2 (by positivity)).2

private theorem norm_toW1p0_le_sqrt_inv {C : ℝ} (hC : 0 < C)
    (hcoercive : ∀ w : TauCeti.W1p0 volume Ω 2, C * ‖w‖ * ‖w‖ ≤ weightedDirichletForm Ω κ w w)
    (u : WeightedH10 Ω κ) :
    ‖(WeightedH10.toW1p0LinearEquiv Ω κ).toLinearMap u‖ ≤ √(1 / C) * ‖u‖ :=
  real_le_sqrt_inv_mul_of_mul_sq_le hC (norm_nonneg u) <|
    ((show C * ‖u.toW1p0‖ ^ 2 = C * ‖u.toW1p0‖ * ‖u.toW1p0‖ by ring).trans_le
      (hcoercive u.toW1p0)).trans_eq (WeightedH10.norm_sq_eq u).symm

private def toW1p0CLM : WeightedH10 Ω κ →L[ℝ] TauCeti.W1p0 volume Ω 2 :=
  let h := isCoercive_weightedDirichletForm Ω κ
  LinearMap.mkContinuous (WeightedH10.toW1p0LinearEquiv Ω κ).toLinearMap (√(1 / h.choose))
    (norm_toW1p0_le_sqrt_inv Ω κ h.choose_spec.1 h.choose_spec.2)

private theorem norm_ofW1p0_le_sqrt_max {κ_min κ_max : ℝ}
    (hfield : IsPermeabilityField Ω κ κ_min κ_max) (w : TauCeti.W1p0 volume Ω 2) :
    ‖(WeightedH10.toW1p0LinearEquiv Ω κ).symm.toLinearMap w‖ ≤ √κ_max * ‖w‖ := by
  have h1 : ‖(WeightedH10.ofW1p0 w : WeightedH10 Ω κ)‖ ^ 2 ≤ (√κ_max * ‖w‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hfield.max_nonneg]
    refine (WeightedH10.norm_sq_eq (WeightedH10.ofW1p0 w)).trans_le ?_
    have habs := abs_weightedDirichletForm_le hfield w w
    linarith [le_abs_self (weightedDirichletForm Ω κ w w),
      show κ_max * ‖w‖ * ‖w‖ = κ_max * ‖w‖ ^ 2 by ring]
  exact (abs_le_of_sq_le_sq' h1 (by positivity)).2

private def ofW1p0CLM : TauCeti.W1p0 volume Ω 2 →L[ℝ] WeightedH10 Ω κ :=
  let hEx := (inferInstance : IsUniformlyEllipticOn Ω κ).exists_permeability_bounds
  LinearMap.mkContinuous (WeightedH10.toW1p0LinearEquiv Ω κ).symm.toLinearMap
    (√hEx.choose_spec.choose) (norm_ofW1p0_le_sqrt_max Ω κ hEx.choose_spec.choose_spec)

/-- Topological linear equivalence `WeightedH10 Ω κ ≃L[ℝ] TauCeti.W1p0 volume Ω 2`. -/
def toW1p0CLE : WeightedH10 Ω κ ≃L[ℝ] TauCeti.W1p0 volume Ω 2 :=
  ContinuousLinearEquiv.equivOfInverse
    (toW1p0CLM Ω κ) (ofW1p0CLM Ω κ) (fun _ ↦ rfl) (fun _ ↦ rfl)

@[simp, grind =]
theorem toW1p0CLE_apply (u : WeightedH10 Ω κ) : toW1p0CLE Ω κ u = u.toW1p0 := by
  unfold toW1p0CLE toW1p0CLM
  rfl

@[simp, grind =]
theorem toW1p0CLE_symm_apply (u : TauCeti.W1p0 volume Ω 2) :
    (toW1p0CLE Ω κ).symm u = WeightedH10.ofW1p0 u := by
  unfold toW1p0CLE ofW1p0CLM
  rfl

/-- `WeightedH10 Ω κ` is a complete Hilbert space on any slab-bounded domain with uniformly
elliptic permeability `κ`. -/
instance WeightedH10.instCompleteSpace : CompleteSpace (WeightedH10 Ω κ) where
  complete {f} hf := by
    let ue : WeightedH10 Ω κ ≃ᵤ TauCeti.W1p0 volume Ω 2 :=
      ⟨(toW1p0CLE Ω κ).toEquiv, (toW1p0CLE Ω κ).toContinuousLinearMap.uniformContinuous,
        (toW1p0CLE Ω κ).symm.toContinuousLinearMap.uniformContinuous⟩
    exact (ue.completeSpace_iff.mpr inferInstance).complete hf

/-- Canonical Gelfand pivot inclusion `WeightedH10 Ω κ →L[ℝ] L²(Ω)` reading the value component. -/
def weightedValueL :
    WeightedH10 Ω κ →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))) :=
  TauCeti.W1p0.valueL.comp (toW1p0CLE Ω κ).toContinuousLinearMap

/-- Defining formula for `weightedValueL`. -/
theorem weightedValueL_def :
    weightedValueL Ω κ = TauCeti.W1p0.valueL.comp (toW1p0CLE Ω κ).toContinuousLinearMap := by
  unfold weightedValueL
  rfl

@[simp, grind =]
theorem weightedValueL_apply (u : WeightedH10 Ω κ) :
    weightedValueL Ω κ u = TauCeti.W1p.value u.toW1p0.1 := by
  unfold weightedValueL toW1p0CLE toW1p0CLM
  exact TauCeti.W1p0.valueL_apply u.toW1p0

/-- The Gelfand pivot embedding `weightedValueL : WeightedH10 Ω κ →L[ℝ] L²(Ω)` is injective. -/
theorem weightedValueL_injective : Function.Injective (weightedValueL Ω κ) := by
  intro u v huv
  have huv' : TauCeti.W1p.value u.toW1p0.1 = TauCeti.W1p.value v.toW1p0.1 :=
    (weightedValueL_apply Ω κ u).symm.trans (huv.trans (weightedValueL_apply Ω κ v))
  exact WeightedH10.ext (Subtype.ext (TauCeti.W1p.ext_value huv'))

/-- The Gelfand pivot embedding `weightedValueL : WeightedH10 Ω κ →L[ℝ] L²(Ω)` has dense range. -/
theorem denseRange_weightedValueL : DenseRange (weightedValueL Ω κ) :=
  (TauCeti.W1p0.denseRange_valueL_two (mu := volume) (Omega := Ω)).comp
    (toW1p0CLE Ω κ).surjective.denseRange (TauCeti.W1p0.valueL).continuous

/-- Quadratic Dirichlet energy functional `F(u) = (1 / 2) * ‖u‖_V ^ 2 = (1 / 2) ∫_Ω κ |∇u|²`. -/
def weightedDirichletEnergy (u : WeightedH10 Ω κ) : ℝ :=
  (1 / 2 : ℝ) * ‖u‖ ^ 2

/-- Defining formula for `weightedDirichletEnergy`. -/
theorem weightedDirichletEnergy_def (u : WeightedH10 Ω κ) :
    weightedDirichletEnergy Ω κ u = (1 / 2 : ℝ) * ‖u‖ ^ 2 := by
  unfold weightedDirichletEnergy
  rfl

@[simp, grind =]
theorem weightedDirichletEnergy_zero : weightedDirichletEnergy Ω κ 0 = 0 := by
  rw [weightedDirichletEnergy_def]
  simp

/-- Representation of `weightedDirichletEnergy Ω κ u` as `(1 / 2) * a(u, u)`. -/
theorem weightedDirichletEnergy_eq_half_form (u : WeightedH10 Ω κ) :
    weightedDirichletEnergy Ω κ u =
      (1 / 2 : ℝ) * weightedDirichletForm Ω κ u.toW1p0 u.toW1p0 :=
  (weightedDirichletEnergy_def Ω κ u).trans
    (congrArg ((1 / 2 : ℝ) * ·) (WeightedH10.norm_sq_eq u))

/-- The quadratic Dirichlet energy functional `weightedDirichletEnergy Ω κ` is of class `C²`. -/
theorem contDiff_weightedDirichletEnergy : ContDiff ℝ 2 (weightedDirichletEnergy Ω κ) := by
  unfold weightedDirichletEnergy
  exact contDiff_const.mul (contDiff_norm_sq ℝ)

/-- Exact Fréchet derivative `HasFDerivAt` of `weightedDirichletEnergy Ω κ` at `u`. -/
theorem hasFDerivAt_weightedDirichletEnergy (u : WeightedH10 Ω κ) :
    HasFDerivAt (weightedDirichletEnergy Ω κ)
      ((InnerProductSpace.toDual ℝ (WeightedH10 Ω κ)).toContinuousLinearEquiv.toContinuousLinearMap
        u) u := by
  unfold weightedDirichletEnergy
  have h := ((hasStrictFDerivAt_norm_sq u).hasFDerivAt).const_mul (1 / 2 : ℝ)
  convert h using 1
  ext v
  simp only [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    InnerProductSpace.toDual_apply_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
  ring

/-- The first Fréchet derivative map of `weightedDirichletEnergy Ω κ` is the Riesz map `toDual`. -/
theorem fderiv_weightedDirichletEnergy_eq :
    fderiv ℝ (weightedDirichletEnergy Ω κ) =
      ⇑(InnerProductSpace.toDual ℝ
        (WeightedH10 Ω κ)).toContinuousLinearEquiv.toContinuousLinearMap := by
  ext u v
  rw [(hasFDerivAt_weightedDirichletEnergy Ω κ u).fderiv]

/-- First variational derivative of `F(u) = (1 / 2) ∫_Ω κ |∇u|²`:
`(fderiv ℝ (weightedDirichletEnergy Ω κ) u) v = ∫_Ω κ ∇u · ∇v`. -/
@[simp]
theorem fderiv_weightedDirichletEnergy_apply (u v : WeightedH10 Ω κ) :
    (fderiv ℝ (weightedDirichletEnergy Ω κ) u) v =
      weightedDirichletForm Ω κ u.toW1p0 v.toW1p0 :=
  DFunLike.congr_fun (hasFDerivAt_weightedDirichletEnergy Ω κ u).fderiv v

/-- Second variational derivative of `F(u) = (1 / 2) ∫_Ω κ |∇u|²`:
`(fderiv ℝ (fderiv ℝ (weightedDirichletEnergy Ω κ)) u) w v = ∫_Ω κ ∇w · ∇v`. -/
@[simp]
theorem fderiv_fderiv_weightedDirichletEnergy_apply (u w v : WeightedH10 Ω κ) :
    (fderiv ℝ (fderiv ℝ (weightedDirichletEnergy Ω κ)) u) w v =
      weightedDirichletForm Ω κ w.toW1p0 v.toW1p0 := by
  let L :=
    (InnerProductSpace.toDual ℝ (WeightedH10 Ω κ)).toContinuousLinearEquiv.toContinuousLinearMap
  have h1 : fderiv ℝ (fderiv ℝ (weightedDirichletEnergy Ω κ)) u = L :=
    (congrArg (fun g ↦ fderiv ℝ g u) (fderiv_weightedDirichletEnergy_eq Ω κ)).trans L.fderiv
  exact DFunLike.congr_fun (DFunLike.congr_fun h1 w) v

/-- Coercivity with unit constant `c(u) = 1` of the second variational derivative of
`weightedDirichletEnergy Ω κ` in the weighted energy norm. -/
theorem fderiv_fderiv_weightedDirichletEnergy_self (u v : WeightedH10 Ω κ) :
    (fderiv ℝ (fderiv ℝ (weightedDirichletEnergy Ω κ)) u) v v = 1 * ‖v‖ ^ 2 :=
  (fderiv_fderiv_weightedDirichletEnergy_apply Ω κ u v v).trans
    ((WeightedH10.norm_sq_eq v).symm.trans (one_mul (‖v‖ ^ 2)).symm)

/-- Boundedness with unit constant `C(u) = 1` of the second variational derivative of
`weightedDirichletEnergy Ω κ` in the weighted energy norm. -/
theorem abs_fderiv_fderiv_weightedDirichletEnergy_le (u w v : WeightedH10 Ω κ) :
    |(fderiv ℝ (fderiv ℝ (weightedDirichletEnergy Ω κ)) u) w v| ≤ 1 * ‖v‖ * ‖w‖ :=
  (congrArg abs (fderiv_fderiv_weightedDirichletEnergy_apply Ω κ u w v)).le.trans
    ((abs_real_inner_le_norm w v).trans_eq (by ring))

end EquivalencesAndCalculus

/-! ### 2. Zero-extension subdomain embeddings `V(S) = H¹₀(S) ↪ H¹₀(Ω)` -/

section SubdomainEmbedding

variable {d : ℕ}

/-- Continuous linear isometric zero-extension `L²(S) →L[ℝ] L²(Ω)` for open sets `S ⊆ Ω`. -/
def l2SubdomainEmbed {S Ω : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hS : (S : Set (EuclideanSpace ℝ (Fin (d + 1)))) ⊆
      (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))) :
    Lp ℝ 2 (volume.restrict (S : Set (EuclideanSpace ℝ (Fin (d + 1))))) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))) :=
  (TauCeti.extendByZeroLpₗᵢ ℝ volume
    S.isOpen.measurableSet.nullMeasurableSet hS).toContinuousLinearMap

@[simp]
theorem norm_l2SubdomainEmbed {S Ω : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hS : (S : Set (EuclideanSpace ℝ (Fin (d + 1)))) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (f : Lp ℝ 2 (volume.restrict (S : Set (EuclideanSpace ℝ (Fin (d + 1)))))) :
    ‖l2SubdomainEmbed hS f‖ = ‖f‖ := by
  unfold l2SubdomainEmbed
  exact (TauCeti.extendByZeroLpₗᵢ ℝ volume S.isOpen.measurableSet.nullMeasurableSet hS).norm_map f

/-- `l2SubdomainEmbed hS` is an isometry. -/
theorem isometry_l2SubdomainEmbed {S Ω : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hS : (S : Set (EuclideanSpace ℝ (Fin (d + 1)))) ⊆
      (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))) : Isometry (l2SubdomainEmbed hS) :=
  AddMonoidHomClass.isometry_of_norm (l2SubdomainEmbed hS) (norm_l2SubdomainEmbed hS)

/-- `l2SubdomainEmbed hS` is injective. -/
theorem l2SubdomainEmbed_injective {S Ω : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hS : (S : Set (EuclideanSpace ℝ (Fin (d + 1)))) ⊆
      (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))) : Function.Injective (l2SubdomainEmbed hS) :=
  (isometry_l2SubdomainEmbed hS).injective

/-- Almost everywhere on `Ω`, `l2SubdomainEmbed hS f` equals `(S : Set _).indicator f`. -/
theorem coeFn_l2SubdomainEmbed {S Ω : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hS : (S : Set (EuclideanSpace ℝ (Fin (d + 1)))) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (f : Lp ℝ 2 (volume.restrict (S : Set (EuclideanSpace ℝ (Fin (d + 1)))))) :
    (l2SubdomainEmbed hS f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))]
      (S : Set (EuclideanSpace ℝ (Fin (d + 1)))).indicator (f : _ → ℝ) := by
  unfold l2SubdomainEmbed
  exact TauCeti.coeFn_extendByZeroLpₗᵢ ℝ S.isOpen.measurableSet.nullMeasurableSet hS f

/-- Compatibility of `weightedL2Form` with `l2SubdomainEmbed`. -/
theorem weightedL2Form_l2SubdomainEmbed {S Ω : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hS : (S : Set (EuclideanSpace ℝ (Fin (d + 1)))) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (κ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    [IsUniformlyEllipticOn Ω κ] [IsUniformlyEllipticOn S κ]
    (f g : Lp ℝ 2 (volume.restrict (S : Set (EuclideanSpace ℝ (Fin (d + 1)))))) :
    weightedL2Form Ω κ (l2SubdomainEmbed hS f) (l2SubdomainEmbed hS g) =
      weightedL2Form S κ f g := by
  rw [weightedL2Form_apply Ω κ, weightedL2Form_apply S κ]
  have hae : (fun x ↦ κ x * l2SubdomainEmbed hS f x * l2SubdomainEmbed hS g x)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))]
      (S : Set (EuclideanSpace ℝ (Fin (d + 1)))).indicator (fun x ↦ κ x * f x * g x) := by
    filter_upwards [coeFn_l2SubdomainEmbed hS f, coeFn_l2SubdomainEmbed hS g] with x hf hg
    rw [hf, hg]
    by_cases hx : x ∈ (S : Set (EuclideanSpace ℝ (Fin (d + 1)))) <;> simp [hx]
  rw [integral_congr_ae hae, integral_indicator S.isOpen.measurableSet,
    Measure.restrict_restrict_of_subset hS]

/-- Isometric continuous linear zero-extension operator `V(S) = H¹₀(S) →L[ℝ] H¹₀(Ω)` for `S ⊆ Ω`. -/
def subdomainEmbed {S Ω : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hS : (S : Set (EuclideanSpace ℝ (Fin (d + 1)))) ⊆
      (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))) :
    TauCeti.W1p0 volume S 2 →L[ℝ] TauCeti.W1p0 volume Ω 2 :=
  TauCeti.W1p0.extendByZeroL (SetLike.coe_subset_coe.mp hS)

/-- Defining formula for `subdomainEmbed`. -/
theorem subdomainEmbed_def {S Ω : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hS : (S : Set (EuclideanSpace ℝ (Fin (d + 1)))) ⊆
      (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))) :
    subdomainEmbed hS = TauCeti.W1p0.extendByZeroL (SetLike.coe_subset_coe.mp hS) := by
  unfold subdomainEmbed; rfl

private theorem subdomainEmbed_apply_eq {S Ω : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hS : (S : Set (EuclideanSpace ℝ (Fin (d + 1)))) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (u : TauCeti.W1p0 volume S 2) :
    subdomainEmbed hS u = TauCeti.W1p0.extendByZeroL (SetLike.coe_subset_coe.mp hS) u := by
  unfold subdomainEmbed; rfl

/-- Zero-extension `subdomainEmbed hS` preserves the `H¹₀` graph norm. -/
theorem norm_subdomainEmbed {S Ω : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hS : (S : Set (EuclideanSpace ℝ (Fin (d + 1)))) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (u : TauCeti.W1p0 volume S 2) : ‖subdomainEmbed hS u‖ = ‖u‖ := by
  rw [subdomainEmbed_apply_eq hS u]
  exact TauCeti.W1p0.norm_extendByZeroL (SetLike.coe_subset_coe.mp hS) u

/-- `subdomainEmbed hS` is an isometry from `H¹₀(S)` into `H¹₀(Ω)`. -/
theorem isometry_subdomainEmbed {S Ω : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hS : (S : Set (EuclideanSpace ℝ (Fin (d + 1)))) ⊆
      (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))) : Isometry (subdomainEmbed hS) :=
  AddMonoidHomClass.isometry_of_norm (subdomainEmbed hS) (norm_subdomainEmbed hS)

/-- `subdomainEmbed hS` is injective. -/
theorem subdomainEmbed_injective {S Ω : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hS : (S : Set (EuclideanSpace ℝ (Fin (d + 1)))) ⊆
      (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))) : Function.Injective (subdomainEmbed hS) :=
  (isometry_subdomainEmbed hS).injective

@[simp]
theorem subdomainEmbed_self {Ω : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (u : TauCeti.W1p0 volume Ω 2) : subdomainEmbed (S := Ω) (Ω := Ω) Subset.rfl u = u := by
  rw [subdomainEmbed_apply_eq]
  exact TauCeti.W1p0.extendByZeroL_self u

@[simp]
theorem subdomainEmbed_subdomainEmbed {S₁ S₂ Ω : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hS₁₂ : (S₁ : Set (EuclideanSpace ℝ (Fin (d + 1)))) ⊆
      (S₂ : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (hS₂Ω : (S₂ : Set (EuclideanSpace ℝ (Fin (d + 1)))) ⊆
      (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (u : TauCeti.W1p0 volume S₁ 2) :
    subdomainEmbed hS₂Ω (subdomainEmbed hS₁₂ u) = subdomainEmbed (hS₁₂.trans hS₂Ω) u := by
  unfold subdomainEmbed
  exact TauCeti.W1p0.extendByZeroL_extendByZeroL
    (SetLike.coe_subset_coe.mp hS₁₂) (SetLike.coe_subset_coe.mp hS₂Ω) u

/-- The value map `W1p0.valueL` intertwines `subdomainEmbed` and `l2SubdomainEmbed`. -/
theorem valueL_subdomainEmbed {S Ω : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hS : (S : Set (EuclideanSpace ℝ (Fin (d + 1)))) ⊆
      (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (u : TauCeti.W1p0 volume S 2) :
    TauCeti.W1p0.valueL (subdomainEmbed hS u) = l2SubdomainEmbed hS (TauCeti.W1p0.valueL u) := by
  refine (TauCeti.W1p0.valueL_apply (subdomainEmbed hS u)).trans ?_
  refine (congrArg (fun w : TauCeti.W1p0 volume Ω 2 ↦ TauCeti.W1p.value w.1)
    (subdomainEmbed_apply_eq hS u)).trans ?_
  refine (TauCeti.W1p0.value_extendByZeroL (SetLike.coe_subset_coe.mp hS) u).trans ?_
  unfold l2SubdomainEmbed
  exact congrArg _ (TauCeti.W1p0.valueL_apply u).symm

/-- Almost everywhere on `Ω`, the weak gradient of `subdomainEmbed hS u` is the indicator of `∇u`
on `S`. -/
theorem gradient_subdomainEmbed_ae_eq_indicator {S Ω : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hS : (S : Set (EuclideanSpace ℝ (Fin (d + 1)))) ⊆
      (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (u : TauCeti.W1p0 volume S 2) :
    (TauCeti.W1p.gradient (subdomainEmbed hS u).1 :
        EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1)))
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))]
      (S : Set (EuclideanSpace ℝ (Fin (d + 1)))).indicator (TauCeti.W1p.gradient u.1 : _ → _) := by
  have h1 : TauCeti.W1p.gradient (subdomainEmbed hS u).1 =
      TauCeti.extendByZeroLpₗᵢ ℝ volume S.isOpen.measurableSet.nullMeasurableSet hS
        (TauCeti.W1p.gradient u.1) :=
    (congrArg (fun w : TauCeti.W1p0 volume Ω 2 ↦ TauCeti.W1p.gradient w.1)
      (subdomainEmbed_apply_eq hS u)).trans
      (TauCeti.W1p0.gradient_extendByZeroL (SetLike.coe_subset_coe.mp hS) u)
  rw [h1]
  exact TauCeti.coeFn_extendByZeroLpₗᵢ ℝ S.isOpen.measurableSet.nullMeasurableSet hS
    (TauCeti.W1p.gradient u.1)

/-- Compatibility of `weightedDirichletForm` with `subdomainEmbed`: zero-extending `u, v ∈ H¹₀(S)`
to `H¹₀(Ω)` preserves their weighted Dirichlet pairing `∫_S κ ⟪∇u, ∇v⟫`. -/
theorem weightedDirichletForm_subdomainEmbed {S Ω : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hS : (S : Set (EuclideanSpace ℝ (Fin (d + 1)))) ⊆
      (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (κ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    [IsUniformlyEllipticOn Ω κ] [IsUniformlyEllipticOn S κ]
    (u v : TauCeti.W1p0 volume S 2) :
    weightedDirichletForm Ω κ (subdomainEmbed hS u) (subdomainEmbed hS v) =
      weightedDirichletForm S κ u v := by
  refine (weightedDirichletForm_apply Ω κ (subdomainEmbed hS u) (subdomainEmbed hS v)).trans ?_
  refine Eq.trans ?_ (weightedDirichletForm_apply S κ u v).symm
  have hae :
      (fun x ↦ κ x * ⟪TauCeti.W1p.gradient (subdomainEmbed hS u).1 x,
        TauCeti.W1p.gradient (subdomainEmbed hS v).1 x⟫_ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))]
      (S : Set (EuclideanSpace ℝ (Fin (d + 1)))).indicator
        (fun x ↦ κ x * ⟪TauCeti.W1p.gradient u.1 x, TauCeti.W1p.gradient v.1 x⟫_ℝ) := by
    filter_upwards [gradient_subdomainEmbed_ae_eq_indicator hS u,
      gradient_subdomainEmbed_ae_eq_indicator hS v] with x hu hv
    refine (congrArg (κ x * ·) (congrArg₂ (inner ℝ) hu hv)).trans ?_
    by_cases hx : x ∈ (S : Set (EuclideanSpace ℝ (Fin (d + 1)))) <;> simp [hx]
  rw [integral_congr_ae hae, integral_indicator S.isOpen.measurableSet,
    Measure.restrict_restrict_of_subset hS]

/-- Compatibility of `weightedL2Form` with `subdomainEmbed` along `W1p0.valueL`. -/
theorem weightedL2Form_valueL_subdomainEmbed {S Ω : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hS : (S : Set (EuclideanSpace ℝ (Fin (d + 1)))) ⊆
      (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (κ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    [IsUniformlyEllipticOn Ω κ] [IsUniformlyEllipticOn S κ]
    (u v : TauCeti.W1p0 volume S 2) :
    weightedL2Form Ω κ (TauCeti.W1p0.valueL (subdomainEmbed hS u))
        (TauCeti.W1p0.valueL (subdomainEmbed hS v)) =
      weightedL2Form S κ (TauCeti.W1p0.valueL u) (TauCeti.W1p0.valueL v) :=
  (congrArg₂ (fun a b ↦ weightedL2Form Ω κ a b)
    (valueL_subdomainEmbed hS u) (valueL_subdomainEmbed hS v)).trans
    (weightedL2Form_l2SubdomainEmbed hS κ (TauCeti.W1p0.valueL u) (TauCeti.W1p0.valueL v))

/-- Zero-extensions of `H¹₀` functions from disjoint open subdomains `S₁, S₂ ⊆ Ω` are orthogonal
with respect to `weightedDirichletForm Ω κ`. -/
theorem weightedDirichletForm_subdomainEmbed_eq_zero_of_disjoint
    {S₁ S₂ Ω : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hS₁ : (S₁ : Set (EuclideanSpace ℝ (Fin (d + 1)))) ⊆
      (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (hS₂ : (S₂ : Set (EuclideanSpace ℝ (Fin (d + 1)))) ⊆
      (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (hdisj : Disjoint (S₁ : Set (EuclideanSpace ℝ (Fin (d + 1))))
      (S₂ : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (κ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) [IsUniformlyEllipticOn Ω κ]
    (u : TauCeti.W1p0 volume S₁ 2) (v : TauCeti.W1p0 volume S₂ 2) :
    weightedDirichletForm Ω κ (subdomainEmbed hS₁ u) (subdomainEmbed hS₂ v) = 0 := by
  refine (weightedDirichletForm_apply Ω κ (subdomainEmbed hS₁ u) (subdomainEmbed hS₂ v)).trans ?_
  refine integral_eq_zero_of_ae ?_
  filter_upwards [gradient_subdomainEmbed_ae_eq_indicator hS₁ u,
    gradient_subdomainEmbed_ae_eq_indicator hS₂ v] with x hu hv
  refine (congrArg (κ x * ·) (congrArg₂ (inner ℝ) hu hv)).trans ?_
  by_cases hx₁ : x ∈ (S₁ : Set (EuclideanSpace ℝ (Fin (d + 1))))
  · simp [hx₁, Disjoint.notMem_of_mem_left hdisj hx₁]
  · simp [hx₁]

end SubdomainEmbedding

end Papers.arxiv_2110_13248
