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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2103_04929.SemidirectCovariant

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.UrysohnsLemma

/-!
# Convolution Modules on Covariant Functions of the Heisenberg Groups (`arXiv:2103.04929`, §5.2)

This module formalizes Section 5.2 ("The Heisenberg Groups", `main.tex` lines 640–685) of Arash
Ghaani Farashahi, *"Banach Convolution Modules of Group Algebras on Covariant Functions of
Characters of Normal Subgroups"* (`arXiv:2103.04929v1`), proved under standard Lean axioms.

## Semidirect product coordinate convention

In `main.tex` (lines 640–646), for `H = ℝ^d` and `K = ℝ^d × ℝ` with twisting action
`θ_x(y, s) = (y, s + ⟨x, y⟩)`, elements of `ℍ^d = H ⋉_θ K` are written `(x, y, t)` with product
`(x, y, t) * (x', y', t') = (x + x', y + y', t + t' + ⟨x, y'⟩)`. Under `(h, k) ↔ ⟨k, h⟩` with
`K ⋊[θ] H`, `(x, y, t)` corresponds to
`⟨⟨Multiplicative.ofAdd y, Multiplicative.ofAdd t⟩, Multiplicative.ofAdd x⟩ : HeisenbergGroup d`.

## Main declarations

- `Papers.arxiv_2103_04929.HeisenbergBase`, `Papers.arxiv_2103_04929.HeisenbergNormal`,
  `Papers.arxiv_2103_04929.heisenbergAction`, `Papers.arxiv_2103_04929.HeisenbergGroup`,
  `Papers.arxiv_2103_04929.heisenbergAction_modulus_eq_one`,
  `Papers.arxiv_2103_04929.heisenbergHaar`, `Papers.arxiv_2103_04929.heisenbergChar`,
  `Papers.arxiv_2103_04929.surjective_heisenbergChar`: Heisenberg group, unimodular action,
  Haar measure, and character family `e_{z,ν}` on `K = ℝ^d × ℝ`.
- `Papers.arxiv_2103_04929.heisenbergRealSubgroup`,
  `Papers.arxiv_2103_04929.heisenbergRealSubgroup_le_center`,
  `Papers.arxiv_2103_04929.heisenbergRealChar`,
  `Papers.arxiv_2103_04929.eq_heisenberg_real_cov`,
  `Papers.arxiv_2103_04929.eq_heisenberg_real_lp_norm`,
  `Papers.arxiv_2103_04929.eq_heisenberg_real_conv`,
  `Papers.arxiv_2103_04929.eq_heisenberg_real_conv_factored`: central subgroup case `N = ℝ`.
- `Papers.arxiv_2103_04929.heisenbergTopSubgroup`,
  `Papers.arxiv_2103_04929.eq_heisenberg_top_cov`,
  `Papers.arxiv_2103_04929.eq_heisenberg_top_lp_norm`,
  `Papers.arxiv_2103_04929.counterexample_heisenberg_top_lp_norm_missing_exp`,
  `Papers.arxiv_2103_04929.eq_heisenberg_top_conv`,
  `Papers.arxiv_2103_04929.eq_heisenberg_top_conv_factored`,
  `Papers.arxiv_2103_04929.witness_heisenberg_covariant`: polarized normal subgroup case
  `N = ℝ^{d+1}` and non-degenerate witnesses on `ℍ^1`.

## Source correspondence

- `main.tex` (`arXiv:2103.04929v1`, Section 5.2, lines 640–685):
  - `main.tex:640–646`: `HeisenbergBase`, `HeisenbergNormal`, `heisenbergAction`,
    `HeisenbergGroup`, `continuousAction_heisenbergAction`, `heisenbergAction_modulus_eq_one`,
    `heisenbergChar`, `surjective_heisenbergChar`, `range_heisenbergChar`.
  - `main.tex:647–657` (``): `heisenbergRealSubgroup`,
    `heisenbergRealSubgroup_le_center`, `heisenbergAction_realSubgroup_eq`, `heisenbergRealChar`,
    `surjective_heisenbergRealChar`, `eq_heisenberg_real_cov`, `eq_heisenberg_real_lp_norm`.
  - `main.tex:658–665`: `eq_heisenberg_real_conv`, `eq_heisenberg_real_conv_factored`.
  - `main.tex:666–676` (``): `heisenbergTopSubgroup`,
    `eq_heisenberg_top_cov`, `eq_heisenberg_top_lp_norm`,
    `counterexample_heisenberg_top_lp_norm_missing_exp`.
  - `main.tex:677–685`: `eq_heisenberg_top_conv`, `eq_heisenberg_top_conv_factored`,
    `witness_heisenberg_covariant`, `witness_heisenberg_real_covariant`.

## Formalization Notes

- In `arXiv:2103.04929v1`, Section 5.2 (`main.tex` line 675), the displayed formula for the `p`-th
  power of the quotient `L^p` norm in the case `N = ℝ^{d+1}` writes
  `‖ψ‖_{(p)}^p = ∫_{ℝ^d} |ψ(x, 0, 0)| dx`, omitting the exponent `p` on `|ψ(x, 0, 0)|^p`.
  `eq_heisenberg_top_lp_norm` proves the repaired identity with `‖ψ(...)‖ ^ p`, and
  `counterexample_heisenberg_top_lp_norm_missing_exp` disproves the unexponentiated display on
  `HeisenbergGroup 1` (`d = 1`, `p = 2`, `z = 0`, `ν = 1`).
-/

open Set Filter Function TopologicalSpace MeasureTheory CompactlySupportedContinuousMap
open scoped Topology Pointwise ENNReal NNReal CompactlySupported RealInnerProductSpace

namespace Papers.arxiv_2103_04929

local instance instSecondCountableTopologyMultiplicative {α : Type*} [TopologicalSpace α]
    [h : SecondCountableTopology α] : SecondCountableTopology (Multiplicative α) := h

private lemma integral_multiplicative {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (μ : Measure α) (φ : Multiplicative α → E) :
    ∫ x : Multiplicative α, φ x ∂(μ : Measure (Multiplicative α)) =
      ∫ x : α, φ (Multiplicative.ofAdd x) ∂μ := rfl

public section

/-! ### The Heisenberg group `HeisenbergGroup d`, action modulus, Haar measure, and characters -/

/-- Multiplicative Euclidean group `ℝ^d`, serving as the acting factor `H` of
`HeisenbergGroup d`. -/
abbrev HeisenbergBase (d : ℕ) : Type := Multiplicative (EuclideanSpace ℝ (Fin d))

/-- Multiplicative normal factor `K = ℝ^d × ℝ` of `HeisenbergGroup d`. -/
abbrev HeisenbergNormal (d : ℕ) : Type :=
  Multiplicative (EuclideanSpace ℝ (Fin d)) × Multiplicative ℝ

/-- Twisting homomorphism `θ : H →* MulAut K` defining the Heisenberg semidirect product via
`θ_x(y, s) = (y, s + ⟨x, y⟩)`. -/
noncomputable def heisenbergAction (d : ℕ) :
    HeisenbergBase d →* MulAut (HeisenbergNormal d) where
  toFun x :=
    { toFun := fun p ↦ ⟨p.1, Multiplicative.ofAdd
        (Multiplicative.toAdd p.2 + inner ℝ (Multiplicative.toAdd x) (Multiplicative.toAdd p.1))⟩
      invFun := fun p ↦ ⟨p.1, Multiplicative.ofAdd
        (Multiplicative.toAdd p.2 - inner ℝ (Multiplicative.toAdd x) (Multiplicative.toAdd p.1))⟩
      left_inv := fun _ ↦ Prod.ext rfl (by simp)
      right_inv := fun _ ↦ Prod.ext rfl (by simp)
      map_mul' := fun p₁ p₂ ↦ Prod.ext rfl <| by
        change Multiplicative.ofAdd ((Multiplicative.toAdd p₁.2 + Multiplicative.toAdd p₂.2) +
            inner ℝ (Multiplicative.toAdd x) (Multiplicative.toAdd p₁.1 +
              Multiplicative.toAdd p₂.1)) =
          Multiplicative.ofAdd ((Multiplicative.toAdd p₁.2 +
            inner ℝ (Multiplicative.toAdd x) (Multiplicative.toAdd p₁.1)) +
            (Multiplicative.toAdd p₂.2 +
              inner ℝ (Multiplicative.toAdd x) (Multiplicative.toAdd p₂.1)))
        rw [inner_add_right]; congr 1; ring }
  map_one' := by ext p : 1; exact Prod.ext rfl (by simp [toAdd_one])
  map_mul' x₁ x₂ := by
    ext p : 1; refine Prod.ext rfl ?_
    change Multiplicative.ofAdd (Multiplicative.toAdd p.2 +
        inner ℝ (Multiplicative.toAdd x₁ + Multiplicative.toAdd x₂) (Multiplicative.toAdd p.1)) =
      Multiplicative.ofAdd ((Multiplicative.toAdd p.2 +
        inner ℝ (Multiplicative.toAdd x₂) (Multiplicative.toAdd p.1)) +
        inner ℝ (Multiplicative.toAdd x₁) (Multiplicative.toAdd p.1))
    rw [inner_add_left]; congr 1; ring

theorem heisenbergAction_def (d : ℕ) (x : HeisenbergBase d) (p : HeisenbergNormal d) :
    heisenbergAction d x p = ⟨p.1, Multiplicative.ofAdd (Multiplicative.toAdd p.2 +
      inner ℝ (Multiplicative.toAdd x) (Multiplicative.toAdd p.1))⟩ := by rfl

@[simp]
theorem heisenbergAction_apply (d : ℕ) (x y : HeisenbergBase d) (s : Multiplicative ℝ) :
    heisenbergAction d x ⟨y, s⟩ = ⟨y, Multiplicative.ofAdd (Multiplicative.toAdd s +
      inner ℝ (Multiplicative.toAdd x) (Multiplicative.toAdd y))⟩ := by rfl

theorem heisenbergAction_ofAdd (d : ℕ) (x y : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    heisenbergAction d (Multiplicative.ofAdd x) ⟨Multiplicative.ofAdd y, Multiplicative.ofAdd s⟩ =
      ⟨Multiplicative.ofAdd y, Multiplicative.ofAdd (s + inner ℝ x y)⟩ := by rfl

/-- Joint continuity of the Heisenberg twisting action `heisenbergAction d`. -/
instance instContinuousActionHeisenbergAction (d : ℕ) :
    SemidirectProduct.ContinuousAction (heisenbergAction d) where
  continuous_apply :=
    (continuous_fst.comp continuous_snd).prodMk <| continuous_ofAdd.comp <|
      (continuous_toAdd.comp (continuous_snd.comp continuous_snd)).add
        ((continuous_toAdd.comp continuous_fst).inner
          (continuous_toAdd.comp (continuous_fst.comp continuous_snd)))

/-- Theorem form of `SemidirectProduct.ContinuousAction (heisenbergAction d)`. -/
theorem continuousAction_heisenbergAction (d : ℕ) :
    SemidirectProduct.ContinuousAction (heisenbergAction d) := inferInstance

/-- The `(2d + 1)`-dimensional Heisenberg group `ℍ^d = K ⋊[heisenbergAction d] H` realized as the
topological semidirect product `(ℝ^d × ℝ) ⋊ ℝ^d`. -/
abbrev HeisenbergGroup (d : ℕ) : Type :=
  HeisenbergNormal d ⋊[heisenbergAction d] HeisenbergBase d

/-- Borel measurable space on `HeisenbergGroup d`. -/
noncomputable scoped instance instMeasurableSpaceHeisenbergGroup (d : ℕ) :
    MeasurableSpace (HeisenbergGroup d) := borel (HeisenbergGroup d)

/-- `HeisenbergGroup d` is a Borel measurable space with respect to its product topology. -/
scoped instance instBorelSpaceHeisenbergGroup (d : ℕ) : BorelSpace (HeisenbergGroup d) := ⟨rfl⟩

/-- Borel measurable space on any quotient of `HeisenbergGroup d`. -/
noncomputable scoped instance instMeasurableSpaceHeisenbergQuotient (d : ℕ)
    (N : Subgroup (HeisenbergGroup d)) : MeasurableSpace (HeisenbergGroup d ⧸ N) :=
  borel (HeisenbergGroup d ⧸ N)

/-- Every quotient of `HeisenbergGroup d` carries its Borel `σ`-algebra. -/
scoped instance instBorelSpaceHeisenbergQuotient (d : ℕ) (N : Subgroup (HeisenbergGroup d)) :
    BorelSpace (HeisenbergGroup d ⧸ N) := ⟨rfl⟩

/-- Canonical Lebesgue Haar measure on `HeisenbergBase d`. -/
noncomputable def heisenbergBaseHaar (d : ℕ) : Measure (HeisenbergBase d) :=
  ((volume : Measure (EuclideanSpace ℝ (Fin d))) : Measure (HeisenbergBase d))

theorem heisenbergBaseHaar_def (d : ℕ) :
    heisenbergBaseHaar d =
      ((volume : Measure (EuclideanSpace ℝ (Fin d))) : Measure (HeisenbergBase d)) := by rfl

/-- `heisenbergBaseHaar d` is a left Haar measure on `HeisenbergBase d`. -/
instance instIsHaarMeasureHeisenbergBaseHaar (d : ℕ) : (heisenbergBaseHaar d).IsHaarMeasure :=
  TauCeti.instIsHaarMeasureMultiplicative (volume : Measure (EuclideanSpace ℝ (Fin d)))

/-- `heisenbergBaseHaar d` is a regular Borel measure on `HeisenbergBase d`. -/
instance instRegularHeisenbergBaseHaar (d : ℕ) : (heisenbergBaseHaar d).Regular := inferInstance

/-- Canonical Lebesgue Haar measure on `Multiplicative ℝ`. -/
noncomputable def heisenbergRealHaar : Measure (Multiplicative ℝ) :=
  ((volume : Measure ℝ) : Measure (Multiplicative ℝ))

theorem heisenbergRealHaar_def :
    heisenbergRealHaar = ((volume : Measure ℝ) : Measure (Multiplicative ℝ)) := by rfl

/-- `heisenbergRealHaar` is a left Haar measure on `Multiplicative ℝ`. -/
instance instIsHaarMeasureHeisenbergRealHaar : heisenbergRealHaar.IsHaarMeasure :=
  TauCeti.instIsHaarMeasureMultiplicative (volume : Measure ℝ)

/-- `heisenbergRealHaar` is a regular Borel measure on `Multiplicative ℝ`. -/
instance instRegularHeisenbergRealHaar : heisenbergRealHaar.Regular := inferInstance

private lemma integral_heisenbergBaseHaar {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (φ : HeisenbergBase d → E) :
    ∫ x : HeisenbergBase d, φ x ∂(heisenbergBaseHaar d) =
      ∫ x : EuclideanSpace ℝ (Fin d), φ (Multiplicative.ofAdd x) ∂volume :=
  integral_multiplicative (volume : Measure (EuclideanSpace ℝ (Fin d))) φ

private lemma integral_heisenbergRealHaar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : Multiplicative ℝ → E) :
    ∫ s : Multiplicative ℝ, φ s ∂heisenbergRealHaar =
      ∫ s : ℝ, φ (Multiplicative.ofAdd s) ∂volume :=
  integral_multiplicative (volume : Measure ℝ) φ

/-- Product Lebesgue Haar measure `μEd.prod μR` on `HeisenbergNormal d = ℝ^d × ℝ`. -/
noncomputable def heisenbergNormalHaar (d : ℕ) : Measure (HeisenbergNormal d) :=
  (heisenbergBaseHaar d).prod heisenbergRealHaar

theorem heisenbergNormalHaar_def (d : ℕ) :
    heisenbergNormalHaar d = (heisenbergBaseHaar d).prod heisenbergRealHaar := by rfl

/-- `heisenbergNormalHaar d` is a left Haar measure on `HeisenbergNormal d`. -/
instance instIsHaarMeasureHeisenbergNormalHaar (d : ℕ) : (heisenbergNormalHaar d).IsHaarMeasure :=
  by rw [heisenbergNormalHaar_def]; infer_instance

/-- `heisenbergNormalHaar d` is a regular Borel measure on `HeisenbergNormal d`. -/
instance instRegularHeisenbergNormalHaar (d : ℕ) : (heisenbergNormalHaar d).Regular := inferInstance

/-- The Heisenberg twisting action preserves the product Haar measure on `K = ℝ^d × ℝ`, so its
action modulus `δ_{H,K}(x)` is identically `1`. -/
@[simp]
theorem heisenbergAction_modulus_eq_one (d : ℕ) (x : HeisenbergBase d) :
    semidirectActionModulus (heisenbergAction d) x = 1 := by
  obtain ⟨g, hg_supp, hg_nn, hg_one⟩ := exists_continuous_nonneg_pos (1 : HeisenbergNormal d)
  have hpos : 0 < ∫ k : HeisenbergNormal d, g k ∂(heisenbergNormalHaar d) :=
    g.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hg_supp hg_nn hg_one
  have hcomp :=
    integral_comp_semidirectAction (heisenbergAction d) (heisenbergNormalHaar d) x (⇑g)
  rw [smul_eq_mul] at hcomp
  let gθ : HeisenbergNormal d → ℝ := fun k ↦ g (heisenbergAction d x k)
  have hg_int : Integrable (⇑g) ((heisenbergBaseHaar d).prod heisenbergRealHaar) := by
    rw [← heisenbergNormalHaar_def]; exact g.continuous.integrable_of_hasCompactSupport hg_supp
  have hgθ_int : Integrable gθ ((heisenbergBaseHaar d).prod heisenbergRealHaar) := by
    rw [← heisenbergNormalHaar_def]
    exact (g.continuous.comp
      (SemidirectProduct.ContinuousAction.continuous_mulAut x)).integrable_of_hasCompactSupport
      (hg_supp.comp_homeomorph (actionMulEquiv (heisenbergAction d) x).toHomeomorph)
  have hpres : ∫ k : HeisenbergNormal d, g (heisenbergAction d x k) ∂(heisenbergNormalHaar d) =
      ∫ k : HeisenbergNormal d, g k ∂(heisenbergNormalHaar d) := by
    change ∫ k, gθ k ∂(heisenbergNormalHaar d) = ∫ k, g k ∂(heisenbergNormalHaar d)
    rw [heisenbergNormalHaar_def, integral_prod gθ hgθ_int, integral_prod (⇑g) hg_int]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); dsimp only
    let c := Multiplicative.ofAdd (inner ℝ (Multiplicative.toAdd x) (Multiplicative.toAdd y))
    have hshift : (fun s : Multiplicative ℝ ↦ gθ (y, s)) = fun s ↦ g (y, c * s) := by
      ext s
      change g (y, Multiplicative.ofAdd (Multiplicative.toAdd s +
        inner ℝ (Multiplicative.toAdd x) (Multiplicative.toAdd y))) =
        g (y, Multiplicative.ofAdd (inner ℝ (Multiplicative.toAdd x) (Multiplicative.toAdd y) +
          Multiplicative.toAdd s))
      rw [add_comm]
    rw [hshift]
    exact integral_mul_left_eq_self (μ := heisenbergRealHaar) (fun s ↦ g (y, s)) c
  have h1 : (semidirectActionModulus (heisenbergAction d) x : ℝ) *
      ∫ k : HeisenbergNormal d, g k ∂(heisenbergNormalHaar d) =
      1 * ∫ k : HeisenbergNormal d, g k ∂(heisenbergNormalHaar d) := by
    rw [← hcomp, hpres, one_mul]
  exact NNReal.coe_injective (mul_right_cancel₀ hpos.ne' h1)

/-- Canonical regular left Haar measure on `HeisenbergGroup d`. -/
noncomputable def heisenbergHaar (d : ℕ) : Measure (HeisenbergGroup d) :=
  semidirectHaar (heisenbergAction d) (heisenbergNormalHaar d) (heisenbergBaseHaar d)

theorem heisenbergHaar_def (d : ℕ) :
    heisenbergHaar d =
      semidirectHaar (heisenbergAction d) (heisenbergNormalHaar d) (heisenbergBaseHaar d) := by rfl

/-- `heisenbergHaar d` is a left Haar measure on `HeisenbergGroup d`. -/
instance instIsHaarMeasureHeisenbergHaar (d : ℕ) : (heisenbergHaar d).IsHaarMeasure :=
  semidirectHaar_isHaarMeasure (heisenbergAction d) (heisenbergNormalHaar d) (heisenbergBaseHaar d)

/-- `heisenbergHaar d` is a regular Borel measure on `HeisenbergGroup d`. -/
instance instRegularHeisenbergHaar (d : ℕ) : (heisenbergHaar d).Regular :=
  semidirectHaar_regular (heisenbergAction d) (heisenbergNormalHaar d) (heisenbergBaseHaar d)

private lemma integrable_heisenbergNormal_slice {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {F : HeisenbergGroup d → E} (hFc : Continuous F) (hFs : HasCompactSupport F)
    (h : HeisenbergBase d) :
    Integrable (fun k : HeisenbergNormal d ↦ F ⟨k, h⟩)
      ((heisenbergBaseHaar d).prod heisenbergRealHaar) := by
  rw [← heisenbergNormalHaar_def]
  refine (hFc.comp (SemidirectProduct.continuous_mk continuous_id
    continuous_const)).integrable_of_hasCompactSupport ?_
  have hK : IsCompact (SemidirectProduct.left '' tsupport F) :=
    hFs.image SemidirectProduct.continuous_left
  exact hK.of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal (fun k hk ↦ ⟨⟨k, h⟩, subset_tsupport F (Function.mem_support.mp hk), rfl⟩)
      hK.isClosed)

/-- Triple Euclidean-real integral representation of `heisenbergHaar d` on compactly supported
continuous complex-valued functions. -/
theorem integral_heisenbergHaar_of_hasCompactSupport_complex (d : ℕ)
    {F : HeisenbergGroup d → ℂ} (hFc : Continuous F) (hFs : HasCompactSupport F) :
    ∫ g : HeisenbergGroup d, F g ∂(heisenbergHaar d) =
      ∫ x : EuclideanSpace ℝ (Fin d), ∫ y : EuclideanSpace ℝ (Fin d), ∫ t : ℝ,
        F ⟨⟨Multiplicative.ofAdd y, Multiplicative.ofAdd t⟩, Multiplicative.ofAdd x⟩
          ∂volume ∂volume ∂volume := by
  rw [heisenbergHaar_def, integral_semidirectHaar_of_hasCompactSupport_complex
    (heisenbergAction d) (heisenbergNormalHaar d) (heisenbergBaseHaar d) hFc hFs]
  have hslice : ∀ h : HeisenbergBase d,
      (semidirectActionModulus (heisenbergAction d) h : ℝ) •
        ∫ k : HeisenbergNormal d, F ⟨k, h⟩ ∂(heisenbergNormalHaar d) =
      ∫ y : EuclideanSpace ℝ (Fin d), ∫ t : ℝ,
        F ⟨⟨Multiplicative.ofAdd y, Multiplicative.ofAdd t⟩, h⟩ ∂volume ∂volume := fun h ↦ by
    rw [heisenbergAction_modulus_eq_one, NNReal.coe_one, one_smul, heisenbergNormalHaar_def,
      integral_prod (fun k : HeisenbergNormal d ↦ F ⟨k, h⟩)
        (integrable_heisenbergNormal_slice hFc hFs h), integral_heisenbergBaseHaar]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ integral_heisenbergRealHaar _)
  simp_rw [hslice]; exact integral_heisenbergBaseHaar _

/-- Continuous character `e_{z,ν}(y, s) = Circle.exp (⟨z, y⟩ + ν s)` on `K = ℝ^d × ℝ`. -/
noncomputable def heisenbergChar (d : ℕ) (z : EuclideanSpace ℝ (Fin d)) (ν : ℝ) :
    PontryaginDual (HeisenbergNormal d) where
  toFun p := Circle.exp (inner ℝ z (Multiplicative.toAdd p.1) + ν * Multiplicative.toAdd p.2)
  map_one' := by simp [toAdd_one]
  map_mul' p₁ p₂ := by
    change Circle.exp (inner ℝ z (Multiplicative.toAdd p₁.1 + Multiplicative.toAdd p₂.1) +
      ν * (Multiplicative.toAdd p₁.2 + Multiplicative.toAdd p₂.2)) = _
    rw [inner_add_right, mul_add, ← Circle.exp_add]; congr 1; ring
  continuous_toFun := Circle.exp.continuous.comp
    ((continuous_const.inner (continuous_toAdd.comp continuous_fst)).add
      (continuous_const.mul (continuous_toAdd.comp continuous_snd)))

theorem heisenbergChar_def (d : ℕ) (z : EuclideanSpace ℝ (Fin d)) (ν : ℝ) (p : HeisenbergNormal d) :
    heisenbergChar d z ν p =
      Circle.exp (inner ℝ z (Multiplicative.toAdd p.1) + ν * Multiplicative.toAdd p.2) := by rfl

@[simp]
theorem heisenbergChar_apply (d : ℕ) (z : EuclideanSpace ℝ (Fin d)) (ν : ℝ)
    (y : HeisenbergBase d) (s : Multiplicative ℝ) :
    heisenbergChar d z ν ⟨y, s⟩ =
      Circle.exp (inner ℝ z (Multiplicative.toAdd y) + ν * Multiplicative.toAdd s) := by rfl

theorem coe_heisenbergChar_ofAdd (d : ℕ) (z y : EuclideanSpace ℝ (Fin d)) (ν s : ℝ) :
    (heisenbergChar d z ν ⟨Multiplicative.ofAdd y, Multiplicative.ofAdd s⟩ : ℂ) =
      Complex.exp (Complex.I * inner ℝ z y) * Complex.exp (Complex.I * ν * s) := by
  rw [heisenbergChar_apply, toAdd_ofAdd, toAdd_ofAdd, Circle.exp_add, Circle.coe_mul,
    Circle.coe_exp, Circle.coe_exp]
  congr 1 <;> · congr 1; push_cast; ring

private lemma exists_clm_of_pontryaginDual {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (χ : PontryaginDual (Multiplicative E)) :
    ∃ L : E →L[ℝ] ℝ, ∀ v : E, χ (Multiplicative.ofAdd v) = Circle.exp (L v) := by
  let φ : E → Circle := fun v ↦ χ (Multiplicative.ofAdd v)
  have hφ_zero : φ 0 = 1 := map_one χ
  have hφ_add : ∀ u v : E, φ (u + v) = φ u * φ v := fun u v ↦ by
    change χ (Multiplicative.ofAdd (u + v)) = _; rw [ofAdd_add, map_mul]
  have hφ_nsmul : ∀ (k : ℕ) (u : E), φ (k • u) = (φ u) ^ k := fun k u ↦ by
    induction k with
    | zero => simp [hφ_zero]
    | succ k ih => rw [succ_nsmul, hφ_add, ih, pow_succ]
  let f₀ : E → ℝ := fun v ↦ Complex.arg (φ v : ℂ)
  have hf₀_zero : f₀ 0 = 0 := by simp [f₀, hφ_zero]
  have hf₀_exp : ∀ v : E, Circle.exp (f₀ v) = φ v := fun v ↦ Circle.exp_arg (φ v)
  have hf₀_cont : ContinuousAt f₀ 0 := by
    have h1 : ((φ 0 : Circle) : ℂ) ∈ Complex.slitPlane := by
      rw [hφ_zero, Circle.coe_one]; exact Complex.one_mem_slitPlane
    exact Filter.Tendsto.comp (Complex.continuousAt_arg h1)
      (continuous_subtype_val.comp (χ.continuous.comp continuous_ofAdd)).continuousAt
  have hIoo_nhds : f₀ ⁻¹' Set.Ioo (-Real.pi / 2) (Real.pi / 2) ∈ 𝓝 (0 : E) :=
    hf₀_cont.preimage_mem_nhds (by
      rw [hf₀_zero]; exact Ioo_mem_nhds (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]))
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hIoo_nhds
  have hf₀_bd : ∀ {v : E}, ‖v‖ < δ → -Real.pi / 2 < f₀ v ∧ f₀ v < Real.pi / 2 := fun hv ↦
    Set.mem_Ioo.mp (hδ_sub (by simpa [Metric.mem_ball, dist_zero_right] using hv))
  have hf₀_add : ∀ {u v : E}, ‖u‖ < δ → ‖v‖ < δ → ‖u + v‖ < δ → f₀ (u + v) = f₀ u + f₀ v := by
    intro u v hu hv huv
    have hexp : Circle.exp (f₀ (u + v)) = Circle.exp (f₀ u + f₀ v) := by
      rw [Circle.exp_add, hf₀_exp, hf₀_exp, hf₀_exp, hφ_add]
    rw [← Circle.arg_exp (x := f₀ (u + v)) (by linarith [(hf₀_bd huv).1, Real.pi_pos])
        (by linarith [(hf₀_bd huv).2, Real.pi_pos]),
      ← Circle.arg_exp (x := f₀ u + f₀ v) (by linarith [(hf₀_bd hu).1, (hf₀_bd hv).1, Real.pi_pos])
        (by linarith [(hf₀_bd hu).2, (hf₀_bd hv).2, Real.pi_pos]), hexp]
  have hf₀_nat : ∀ (k : ℕ) {u : E}, ‖u‖ < δ → (k : ℝ) * ‖u‖ < δ → f₀ (k • u) = (k : ℝ) * f₀ u := by
    intro k; induction k with
    | zero => intro _ _ _; simp [hf₀_zero]
    | succ k ih =>
      intro u hu hku
      have hk_lt : (k : ℝ) * ‖u‖ < δ := lt_of_le_of_lt
        (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (norm_nonneg u)) hku
      have hku_n : ‖k • u‖ < δ := by rwa [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast]
      have hsum_n : ‖k • u + u‖ < δ := by
        rwa [← succ_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast]
      rw [succ_nsmul, hf₀_add hku_n hu hsum_n, ih hu hk_lt]; push_cast; ring
  have hscale : ∀ {m n : ℕ} {v : E}, m ≠ 0 → n ≠ 0 → ‖v‖ < (m : ℝ) * δ → ‖v‖ < (n : ℝ) * δ →
      (m : ℝ) * f₀ ((m : ℝ)⁻¹ • v) = (n : ℝ) * f₀ ((n : ℝ)⁻¹ • v) := by
    intro m n v hm hn hvm hvn
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    let u : E := ((m : ℝ) * (n : ℝ))⁻¹ • v
    have hu_n : ‖u‖ = ‖v‖ / ((m : ℝ) * (n : ℝ)) := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (mul_pos hm_pos hn_pos).le),
        inv_mul_eq_div]
    have hmu : (m : ℝ) * ‖u‖ < δ := (show (m : ℝ) * ‖u‖ = ‖v‖ / (n : ℝ) by
      rw [hu_n]; field_simp [hm_pos.ne', hn_pos.ne']) ▸ (div_lt_iff₀ hn_pos).mpr (by linarith)
    have hnu : (n : ℝ) * ‖u‖ < δ := (show (n : ℝ) * ‖u‖ = ‖v‖ / (m : ℝ) by
      rw [hu_n]; field_simp [hm_pos.ne', hn_pos.ne']) ▸ (div_lt_iff₀ hm_pos).mpr (by linarith)
    have hu : ‖u‖ < δ := by
      linarith [mul_le_mul_of_nonneg_right
        (show (1 : ℝ) ≤ m by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm) (norm_nonneg u)]
    have hvm_eq : (m : ℝ)⁻¹ • v = n • u := by
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]; congr 1; field_simp [hm_pos.ne', hn_pos.ne']
    have hvn_eq : (n : ℝ)⁻¹ • v = m • u := by
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]; congr 1; field_simp [hm_pos.ne', hn_pos.ne']
    rw [hvm_eq, hvn_eq, hf₀_nat n hu hnu, hf₀_nat m hu hmu]; ring
  let N : E → ℕ := fun v ↦ Nat.floor (‖v‖ / (δ / 2)) + 1
  have hN_ne : ∀ v : E, N v ≠ 0 := fun _ ↦ Nat.succ_ne_zero _
  have hN_lt : ∀ v : E, ‖v‖ < (N v : ℝ) * δ := fun v ↦ by
    have h1 : ‖v‖ < (N v : ℝ) * (δ / 2) := (div_lt_iff₀ (half_pos hδ_pos)).mp
      (by simpa [N] using Nat.lt_floor_add_one (‖v‖ / (δ / 2)))
    have hN_pos : (0 : ℝ) < N v := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (hN_ne v))
    nlinarith
  let f : E → ℝ := fun v ↦ (N v : ℝ) * f₀ ((N v : ℝ)⁻¹ • v)
  have hf_eq : ∀ {n : ℕ} {v : E}, n ≠ 0 → ‖v‖ < (n : ℝ) * δ → f v = (n : ℝ) * f₀ ((n : ℝ)⁻¹ • v) :=
    fun hn hvn ↦ hscale (hN_ne _) hn (hN_lt _) hvn
  let F : E →+ ℝ :=
    { toFun := f
      map_zero' := by rw [hf_eq one_ne_zero (by simpa using hδ_pos)]; simp [hf₀_zero]
      map_add' := fun u v ↦ by
        let n : ℕ := Nat.floor ((‖u‖ + ‖v‖) / (δ / 2)) + 1
        have hn : n ≠ 0 := Nat.succ_ne_zero _
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        have h1 : ‖u‖ + ‖v‖ < (n : ℝ) * (δ / 2) := (div_lt_iff₀ (half_pos hδ_pos)).mp
          (by simpa [n] using Nat.lt_floor_add_one ((‖u‖ + ‖v‖) / (δ / 2)))
        have hsum_lt : ‖u‖ + ‖v‖ < (n : ℝ) * δ := by nlinarith
        have hu : ‖u‖ < (n : ℝ) * δ := by linarith [norm_nonneg v]
        have hv : ‖v‖ < (n : ℝ) * δ := by linarith [norm_nonneg u]
        have huv : ‖u + v‖ < (n : ℝ) * δ := lt_of_le_of_lt (norm_add_le u v) hsum_lt
        have hinv : ∀ {w : E}, ‖w‖ < (n : ℝ) * δ → ‖(n : ℝ)⁻¹ • w‖ < δ := fun hw ↦ by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le), inv_mul_eq_div]
          exact (div_lt_iff₀ hn_pos).mpr (by linarith)
        rw [hf_eq hn huv, hf_eq hn hu, hf_eq hn hv, smul_add,
          hf₀_add (hinv hu) (hinv hv) (smul_add (n : ℝ)⁻¹ u v ▸ hinv huv), mul_add] }
  have hF_cont0 : ContinuousAt F 0 := hf₀_cont.congr <|
    Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hδ_pos) fun v hv ↦ by
      have hlt : ‖v‖ < ((1 : ℕ) : ℝ) * δ := by simpa [Metric.mem_ball, dist_zero_right] using hv
      change f₀ v = f v; rw [hf_eq one_ne_zero hlt]; simp
  refine ⟨F.toRealLinearMap (continuous_of_continuousAt_zero F hF_cont0), fun v ↦ ?_⟩
  have hN_pos : (0 : ℝ) < N v := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (hN_ne v))
  change _ = Circle.exp ((N v : ℝ) * f₀ ((N v : ℝ)⁻¹ • v))
  rw [Circle.exp_natCast_mul, hf₀_exp, ← hφ_nsmul, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, mul_inv_cancel₀ hN_pos.ne', one_smul]

/-- Exhaustion of `PontryaginDual (HeisenbergNormal d)` by `heisenbergChar d`: every continuous
character on `K = ℝ^d × ℝ` has the form `e_{z,ν}` for some `z ∈ ℝ^d` and `ν ∈ ℝ`. -/
theorem surjective_heisenbergChar (d : ℕ) :
    Function.Surjective (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ heisenbergChar d p.1 p.2) := by
  intro χ
  let χ₁ : PontryaginDual (HeisenbergBase d) :=
    { toFun := fun y ↦ χ ⟨y, 1⟩, map_one' := map_one χ
      map_mul' := fun _ _ ↦ by rw [← map_mul χ]; exact congrArg χ (Prod.ext rfl (mul_one 1).symm)
      continuous_toFun := χ.continuous.comp (continuous_id.prodMk continuous_const) }
  let χ₂ : PontryaginDual (Multiplicative ℝ) :=
    { toFun := fun s ↦ χ ⟨1, s⟩, map_one' := map_one χ
      map_mul' := fun _ _ ↦ by rw [← map_mul χ]; exact congrArg χ (Prod.ext (mul_one 1).symm rfl)
      continuous_toFun := χ.continuous.comp (continuous_const.prodMk continuous_id) }
  obtain ⟨L₁, hL₁⟩ := exists_clm_of_pontryaginDual χ₁
  obtain ⟨L₂, hL₂⟩ := exists_clm_of_pontryaginDual χ₂
  let z : EuclideanSpace ℝ (Fin d) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm L₁
  refine ⟨(z, L₂ 1), PontryaginDual.ext fun ⟨y, s⟩ ↦ ?_⟩
  rw [show (⟨y, s⟩ : HeisenbergNormal d) = ⟨y, 1⟩ * ⟨1, s⟩ from
      Prod.ext (mul_one y).symm (one_mul s).symm,
    map_mul χ, map_mul (heisenbergChar d z (L₂ 1))]
  have hy := hL₁ (Multiplicative.toAdd y); have hs := hL₂ (Multiplicative.toAdd s)
  rw [ofAdd_toAdd] at hy hs
  have hz : inner ℝ z (Multiplicative.toAdd y) = L₁ (Multiplicative.toAdd y) :=
    InnerProductSpace.toDual_symm_apply
  have hL₂s : L₂ 1 * Multiplicative.toAdd s = L₂ (Multiplicative.toAdd s) := by
    simpa [smul_eq_mul, mul_comm] using (L₂.map_smul (Multiplicative.toAdd s) (1 : ℝ)).symm
  change heisenbergChar d z (L₂ 1) ⟨y, 1⟩ * heisenbergChar d z (L₂ 1) ⟨1, s⟩ = χ₁ y * χ₂ s
  rw [hy, hs, heisenbergChar_apply, heisenbergChar_apply, toAdd_one, toAdd_one, mul_zero,
    add_zero, inner_zero_right, zero_add, hz, hL₂s]

/-- Set-equality form `χ(K) = {e_{z,ν} : z ∈ ℝ^d, ν ∈ ℝ}` of `surjective_heisenbergChar`. -/
theorem range_heisenbergChar (d : ℕ) :
    Set.range (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ heisenbergChar d p.1 p.2) = Set.univ :=
  Set.range_eq_univ.mpr (surjective_heisenbergChar d)

/-! ### The central subgroup case `N = ℝ` -/

/-- The central normal factor `{0} × ℝ` inside `K = ℝ^d × ℝ`, represented as
`Subgroup.prod ⊥ ⊤`. -/
abbrev heisenbergCenterFactor (d : ℕ) : Subgroup (HeisenbergNormal d) :=
  (⊥ : Subgroup (HeisenbergBase d)).prod (⊤ : Subgroup (Multiplicative ℝ))

/-- Continuous character `e_ν` on `{0} × ℝ ≤ K` sending `(0, s) ↦ Circle.exp (ν * s)`. -/
noncomputable def heisenbergRealChar (d : ℕ) (ν : ℝ) :
    PontryaginDual (heisenbergCenterFactor d) where
  toFun s := Circle.exp (ν * Multiplicative.toAdd (s : HeisenbergNormal d).2)
  map_one' := by simp [toAdd_one]
  map_mul' s₁ s₂ := by
    change Circle.exp (ν * (Multiplicative.toAdd (s₁ : HeisenbergNormal d).2 +
      Multiplicative.toAdd (s₂ : HeisenbergNormal d).2)) = _; rw [mul_add, Circle.exp_add]
  continuous_toFun := Circle.exp.continuous.comp
    (continuous_const.mul (continuous_toAdd.comp (continuous_snd.comp continuous_subtype_val)))

@[simp]
theorem heisenbergRealChar_apply (d : ℕ) (ν : ℝ) (s : heisenbergCenterFactor d) :
    heisenbergRealChar d ν s =
      Circle.exp (ν * Multiplicative.toAdd (s : HeisenbergNormal d).2) := by rfl

/-- Compatibility `e_ν = e_{0,ν}|_N` between `heisenbergRealChar` and `heisenbergChar d 0 ν`. -/
theorem heisenbergRealChar_eq_restrict (d : ℕ) (ν : ℝ) (s : heisenbergCenterFactor d) :
    heisenbergRealChar d ν s = heisenbergChar d 0 ν (s : HeisenbergNormal d) := by
  simp [heisenbergChar_def]

/-- Exhaustion of `PontryaginDual (heisenbergCenterFactor d)` by `heisenbergRealChar d`. -/
theorem surjective_heisenbergRealChar (d : ℕ) : Function.Surjective (heisenbergRealChar d) := by
  intro χ
  let χR : PontryaginDual (Multiplicative ℝ) :=
    { toFun := fun s ↦ χ ⟨⟨1, s⟩, Subgroup.mem_bot.mpr rfl, Subgroup.mem_top s⟩
      map_one' := map_one χ
      map_mul' := fun _ _ ↦ by
        rw [← map_mul χ]; exact congrArg χ (Subtype.ext (Prod.ext (mul_one 1).symm rfl))
      continuous_toFun :=
        χ.continuous.comp ((continuous_const.prodMk continuous_id).subtype_mk _) }
  obtain ⟨L, hL⟩ := exists_clm_of_pontryaginDual χR
  refine ⟨L 1, PontryaginDual.ext fun s ↦ ?_⟩
  have hs : s = ⟨⟨1, (s : HeisenbergNormal d).2⟩, Subgroup.mem_bot.mpr rfl, Subgroup.mem_top _⟩ :=
    Subtype.ext (Prod.ext (Subgroup.mem_bot.mp s.2.1) rfl)
  have hLs : L 1 * Multiplicative.toAdd (s : HeisenbergNormal d).2 =
      L (Multiplicative.toAdd (s : HeisenbergNormal d).2) := by
    simpa [smul_eq_mul, mul_comm] using
      (L.map_smul (Multiplicative.toAdd (s : HeisenbergNormal d).2) (1 : ℝ)).symm
  have hexp := hL (Multiplicative.toAdd (s : HeisenbergNormal d).2)
  rw [ofAdd_toAdd] at hexp
  have hval : χ s = χR (s : HeisenbergNormal d).2 := by
    conv_lhs => rw [hs]
    rfl
  rw [heisenbergRealChar_apply, hLs, hval, hexp]

/-- Set-equality form `χ(N) = {e_ν : ν ∈ ℝ}` of `surjective_heisenbergRealChar`. -/
theorem range_heisenbergRealChar (d : ℕ) : Set.range (heisenbergRealChar d) = Set.univ :=
  Set.range_eq_univ.mpr (surjective_heisenbergRealChar d)

/-- The Heisenberg twisting action fixes every element `(0, s)` of `heisenbergCenterFactor d`
pointwise (`θ_x(0, s) = (0, s)`). -/
@[simp]
theorem heisenbergAction_realSubgroup_eq (d : ℕ) (x : HeisenbergBase d)
    (s : heisenbergCenterFactor d) :
    heisenbergAction d x (s : HeisenbergNormal d) = (s : HeisenbergNormal d) := by
  refine Prod.ext rfl ?_
  change Multiplicative.ofAdd (Multiplicative.toAdd (s : HeisenbergNormal d).2 +
    inner ℝ (Multiplicative.toAdd x) (Multiplicative.toAdd (s : HeisenbergNormal d).1)) = _
  rw [Subgroup.mem_bot.mp s.2.1, toAdd_one, inner_zero_right, add_zero, ofAdd_toAdd]

/-- `heisenbergCenterFactor d` is invariant under `heisenbergAction d`. -/
theorem heisenbergAction_mapsTo_realSubgroup (d : ℕ) (x : HeisenbergBase d)
    (s : heisenbergCenterFactor d) :
    heisenbergAction d x (s : HeisenbergNormal d) ∈ heisenbergCenterFactor d := by
  rw [heisenbergAction_realSubgroup_eq]; exact s.2

/-- Closedness of `{0} × ℝ` inside `K = ℝ^d × ℝ`. -/
theorem isClosed_heisenbergCenterFactor (d : ℕ) :
    IsClosed (heisenbergCenterFactor d : Set (HeisenbergNormal d)) := by
  have heq : (heisenbergCenterFactor d : Set (HeisenbergNormal d)) =
      ({1} : Set (HeisenbergBase d)) ×ˢ (Set.univ : Set (Multiplicative ℝ)) := by
    ext ⟨y, s⟩; simp [Subgroup.mem_prod]
  rw [heq]; exact isClosed_singleton.prod isClosed_univ

/-- The embedded central subgroup `N = {(0, 0, s) : s ∈ ℝ}` of `HeisenbergGroup d`. -/
noncomputable abbrev heisenbergRealSubgroup (d : ℕ) : Subgroup (HeisenbergGroup d) :=
  semidirectNormalSubgroup (heisenbergAction d) (heisenbergCenterFactor d)

/-- Closedness of `heisenbergRealSubgroup d` in `HeisenbergGroup d`. -/
theorem isClosed_heisenbergRealSubgroup (d : ℕ) :
    IsClosed (heisenbergRealSubgroup d : Set (HeisenbergGroup d)) :=
  semidirectNormalSubgroup_isClosed (heisenbergAction d) (heisenbergCenterFactor d)
    (isClosed_heisenbergCenterFactor d)

/-- `heisenbergRealSubgroup d` lies in the center of `HeisenbergGroup d`. -/
theorem heisenbergRealSubgroup_le_center (d : ℕ) :
    heisenbergRealSubgroup d ≤ Subgroup.center (HeisenbergGroup d) := by
  intro n ⟨⟨hn1, _⟩, hnr⟩; rw [Subgroup.mem_center_iff]; intro g
  have hn1' : n.left.1 = 1 := Subgroup.mem_bot.mp hn1
  refine SemidirectProduct.ext (Prod.ext ?_ ?_) ?_
  · change g.left.1 * n.left.1 = n.left.1 * (heisenbergAction d n.right g.left).1
    rw [hnr, map_one, MulAut.one_apply, hn1', mul_one, one_mul]
  · change g.left.2 * Multiplicative.ofAdd (Multiplicative.toAdd n.left.2 +
        inner ℝ (Multiplicative.toAdd g.right) (Multiplicative.toAdd n.left.1)) =
      n.left.2 * (heisenbergAction d n.right g.left).2
    rw [hnr, map_one, MulAut.one_apply, hn1', toAdd_one, inner_zero_right, add_zero,
      ofAdd_toAdd, mul_comm]
  · change g.right * n.right = n.right * g.right; rw [hnr, mul_one, one_mul]

/-- Normality of `heisenbergRealSubgroup d` in `HeisenbergGroup d`. -/
scoped instance instNormalHeisenbergRealSubgroup (d : ℕ) : (heisenbergRealSubgroup d).Normal :=
  normal_semidirectNormalSubgroup (heisenbergAction d) (heisenbergCenterFactor d)
    (heisenbergAction_mapsTo_realSubgroup d)

/-- Canonical topological group isomorphism `Multiplicative ℝ ≃ₜ* heisenbergCenterFactor d`
sending `s ↦ (0, s)`. -/
def heisenbergCenterFactorEquiv (d : ℕ) : Multiplicative ℝ ≃ₜ* heisenbergCenterFactor d where
  toFun s := ⟨⟨1, s⟩, Subgroup.mem_bot.mpr rfl, Subgroup.mem_top s⟩
  invFun x := (x : HeisenbergNormal d).2
  left_inv _ := rfl
  right_inv x := Subtype.ext (Prod.ext (Subgroup.mem_bot.mp x.2.1).symm rfl)
  map_mul' _ _ := Subtype.ext (Prod.ext (mul_one 1).symm rfl)
  continuous_toFun := (continuous_const.prodMk continuous_id).subtype_mk _
  continuous_invFun := continuous_snd.comp continuous_subtype_val

@[simp]
theorem heisenbergCenterFactorEquiv_apply (d : ℕ) (s : Multiplicative ℝ) :
    ((heisenbergCenterFactorEquiv d s : heisenbergCenterFactor d) : HeisenbergNormal d) =
      ⟨1, s⟩ := by rfl

/-- Canonical Haar measure on `heisenbergCenterFactor d` pushed forward from Lebesgue measure on
`ℝ`. -/
noncomputable def heisenbergCenterFactorHaar (d : ℕ) : Measure (heisenbergCenterFactor d) :=
  Measure.map (heisenbergCenterFactorEquiv d) heisenbergRealHaar

/-- `heisenbergCenterFactorHaar d` is a left Haar measure on `heisenbergCenterFactor d`. -/
instance instIsHaarMeasureHeisenbergCenterFactorHaar (d : ℕ) :
    (heisenbergCenterFactorHaar d).IsHaarMeasure :=
  ContinuousMulEquiv.isHaarMeasure_map heisenbergRealHaar (heisenbergCenterFactorEquiv d)

/-- `heisenbergCenterFactorHaar d` is a regular Borel measure on `heisenbergCenterFactor d`. -/
instance instRegularHeisenbergCenterFactorHaar (d : ℕ) : (heisenbergCenterFactorHaar d).Regular :=
  Measure.Regular.map (heisenbergCenterFactorEquiv d).toHomeomorph

/-- Canonical Haar measure on `heisenbergRealSubgroup d` pushed forward from Lebesgue measure on
`ℝ` along `semidirectNormalSubgroupEquiv`. -/
noncomputable def heisenbergRealSubgroupHaar (d : ℕ) : Measure (heisenbergRealSubgroup d) :=
  Measure.map (semidirectNormalSubgroupEquiv (heisenbergAction d) (heisenbergCenterFactor d))
    (heisenbergCenterFactorHaar d)

theorem heisenbergRealSubgroupHaar_def (d : ℕ) :
    heisenbergRealSubgroupHaar d =
      Measure.map (semidirectNormalSubgroupEquiv (heisenbergAction d) (heisenbergCenterFactor d))
        (heisenbergCenterFactorHaar d) := by rfl

/-- `heisenbergRealSubgroupHaar d` is a left Haar measure on `heisenbergRealSubgroup d`. -/
instance instIsHaarMeasureHeisenbergRealSubgroupHaar (d : ℕ) :
    (heisenbergRealSubgroupHaar d).IsHaarMeasure :=
  ContinuousMulEquiv.isHaarMeasure_map (heisenbergCenterFactorHaar d)
    (semidirectNormalSubgroupEquiv (heisenbergAction d) (heisenbergCenterFactor d))

/-- Covariance identity on `HeisenbergGroup d` along the central subgroup `N = ℝ`: every
`e_ν`-covariant function `ψ` satisfies `ψ(x, y, t) = e^{iνt} ψ(x, y, 0)`. -/
theorem eq_heisenberg_real_cov (d : ℕ) (ν : ℝ)
    (ψ : CovariantSpace (HeisenbergGroup d) (heisenbergRealSubgroup d)
      (semidirectSubgroupChar (heisenbergAction d) (heisenbergCenterFactor d)
        (heisenbergRealChar d ν)))
    (x y : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    ψ ⟨⟨Multiplicative.ofAdd y, Multiplicative.ofAdd t⟩, Multiplicative.ofAdd x⟩ =
      Complex.exp (Complex.I * ν * t) *
        ψ ⟨⟨Multiplicative.ofAdd y, 1⟩, Multiplicative.ofAdd x⟩ := by
  let s : heisenbergCenterFactor d := heisenbergCenterFactorEquiv d (Multiplicative.ofAdd t)
  have hmul : (⟨Multiplicative.ofAdd y, Multiplicative.ofAdd t⟩ : HeisenbergNormal d) =
      ⟨Multiplicative.ofAdd y, 1⟩ * (s : HeisenbergNormal d) :=
    Prod.ext (mul_one _).symm (one_mul _).symm
  rw [hmul, eq_main_cov_prop_mul (heisenbergAction d) (heisenbergCenterFactor d)
    (heisenbergAction_mapsTo_realSubgroup d) (heisenbergRealChar d ν) ψ
    (Multiplicative.ofAdd x) ⟨Multiplicative.ofAdd y, 1⟩ s]
  congr 1
  have hact : semidirectRestrictAction (heisenbergAction d) (heisenbergCenterFactor d)
      (heisenbergAction_mapsTo_realSubgroup d) (Multiplicative.ofAdd x)⁻¹ s = s :=
    Subtype.ext (heisenbergAction_realSubgroup_eq d _ s)
  rw [hact, heisenbergRealChar_apply]
  change (Circle.exp (ν * t) : ℂ) = Complex.exp (Complex.I * ν * t)
  rw [Circle.coe_exp]; congr 1; push_cast; ring

private def heisenbergCenterQuotientEquiv (d : ℕ) :
    (HeisenbergNormal d ⧸ heisenbergCenterFactor d) ≃ₜ* HeisenbergBase d where
  toFun := Quotient.lift Prod.fst fun _ _ hab ↦
    inv_mul_eq_one.mp (Subgroup.mem_bot.mp (QuotientGroup.leftRel_apply.mp hab).1)
  invFun y := ((⟨y, 1⟩ : HeisenbergNormal d) : HeisenbergNormal d ⧸ heisenbergCenterFactor d)
  left_inv q := by
    induction q using QuotientGroup.induction_on with
    | H k =>
      rw [Quotient.lift_mk, QuotientGroup.eq]
      exact ⟨Subgroup.mem_bot.mpr (inv_mul_cancel k.1), Subgroup.mem_top _⟩
  right_inv _ := rfl
  map_mul' q₁ q₂ := by
    induction q₁ using QuotientGroup.induction_on with
    | H _ => induction q₂ using QuotientGroup.induction_on with | H _ => rfl
  continuous_toFun := Continuous.quotient_lift continuous_fst _
  continuous_invFun := QuotientGroup.continuous_mk.comp (continuous_id.prodMk continuous_const)

/-- Quotient `L^p` norm formula on `HeisenbergGroup d` in the central case `N = ℝ`:
`‖ψ‖_{(p)}^p = ∫_{ℝ^d} ∫_{ℝ^d} |ψ(x, y, 0)|^p dx dy`. -/
theorem eq_heisenberg_real_lp_norm (d : ℕ) {ν : ℝ} {p : ℝ} (hp : 0 < p)
    (ψ : CovariantSpace (HeisenbergGroup d) (heisenbergRealSubgroup d)
      (semidirectSubgroupChar (heisenbergAction d) (heisenbergCenterFactor d)
        (heisenbergRealChar d ν))) :
    (covariantLpNorm (isClosed_heisenbergRealSubgroup d) (heisenbergHaar d)
      (heisenbergRealSubgroupHaar d) p ψ) ^ p =
      ∫ x : EuclideanSpace ℝ (Fin d), ∫ y : EuclideanSpace ℝ (Fin d),
        ‖ψ ⟨⟨Multiplicative.ofAdd y, 1⟩, Multiplicative.ofAdd x⟩‖ ^ p ∂volume ∂volume := by
  let Q := HeisenbergNormal d ⧸ heisenbergCenterFactor d
  let mQ : MeasurableSpace Q := borel Q
  have hmQ : BorelSpace Q := ⟨rfl⟩
  let actQ := semidirectQuotientAction (heisenbergAction d) (heisenbergCenterFactor d)
    (heisenbergAction_mapsTo_realSubgroup d)
  have hactQ : SemidirectProduct.ContinuousAction actQ :=
    semidirectQuotientAction_continuousAction (heisenbergAction d) (heisenbergCenterFactor d)
      (heisenbergAction_mapsTo_realSubgroup d)
  let mQH : MeasurableSpace (Q ⋊[actQ] HeisenbergBase d) := borel _
  have hmQH : BorelSpace (Q ⋊[actQ] HeisenbergBase d) := ⟨rfl⟩
  have hlocQ : LocallyCompactSpace Q :=
    (heisenbergCenterQuotientEquiv d).toHomeomorph.isClosedEmbedding.locallyCompactSpace
  have hmodQ : ∀ h : HeisenbergBase d, semidirectActionModulus actQ h = 1 := fun h ↦ by
    rw [semidirectActionModulus_def]
    have hrefl : actionMulEquiv actQ h⁻¹ = ContinuousMulEquiv.refl Q := by
      ext q; induction q using QuotientGroup.induction_on with
      | H k =>
        change semidirectQuotientAction (heisenbergAction d) (heisenbergCenterFactor d)
          (heisenbergAction_mapsTo_realSubgroup d) h⁻¹ (k : Q) = (k : Q)
        rw [semidirectQuotientAction_apply, QuotientGroup.eq]
        exact ⟨Subgroup.mem_bot.mpr (inv_mul_cancel k.1), Subgroup.mem_top _⟩
    rw [hrefl, mulEquivHaarChar_refl]
  let eQ := (heisenbergCenterQuotientEquiv d).symm
  let emQ : HeisenbergBase d ≃ᵐ Q := eQ.toHomeomorph.toMeasurableEquiv
  let fmC : Multiplicative ℝ ≃ᵐ heisenbergCenterFactor d :=
    (heisenbergCenterFactorEquiv d).toHomeomorph.toMeasurableEquiv
  have hreg_map : (Measure.map emQ (heisenbergBaseHaar d)).Regular :=
    Measure.Regular.map eQ.toHomeomorph
  have hquot_haar : normalQuotientHaar (isClosed_heisenbergCenterFactor d)
      (heisenbergNormalHaar d) (heisenbergCenterFactorHaar d) =
      Measure.map emQ (heisenbergBaseHaar d) := by
    refine (normalQuotientHaar_unique (isClosed_heisenbergCenterFactor d)
      (heisenbergNormalHaar d) (heisenbergCenterFactorHaar d)
      (Measure.map emQ (heisenbergBaseHaar d)) fun φ hφc hφs ↦ ?_).symm
    rw [integral_map_equiv emQ]
    have hinner : ∀ y : HeisenbergBase d,
        normalQuotientIntegral (heisenbergCenterFactorHaar d) φ (emQ y) =
          ∫ s : Multiplicative ℝ, φ ⟨y, s⟩ ∂heisenbergRealHaar := fun y ↦ by
      change normalQuotientIntegral (heisenbergCenterFactorHaar d) φ
        ((⟨y, 1⟩ : HeisenbergNormal d) : Q) = _
      have hmapC : heisenbergCenterFactorHaar d = Measure.map fmC heisenbergRealHaar := rfl
      rw [normalQuotientIntegral_mk, hmapC, integral_map_equiv fmC]
      exact integral_congr_ae (ae_of_all _ fun s ↦ congrArg φ (Prod.ext (mul_one y) (one_mul s)))
    simp_rw [hinner]
    have hφ_int : Integrable φ ((heisenbergBaseHaar d).prod heisenbergRealHaar) := by
      rw [← heisenbergNormalHaar_def]; exact hφc.integrable_of_hasCompactSupport hφs
    rw [heisenbergNormalHaar_def, integral_prod φ hφ_int]
  have hmain := semidirect_covariantLpNorm_rpow (heisenbergAction d) (heisenbergCenterFactor d)
    (heisenbergAction_mapsTo_realSubgroup d) (isClosed_heisenbergCenterFactor d)
    (heisenbergNormalHaar d) (heisenbergBaseHaar d) (heisenbergCenterFactorHaar d) hp ψ
  change (covariantLpNorm (isClosed_heisenbergRealSubgroup d) (heisenbergHaar d)
    (heisenbergRealSubgroupHaar d) p ψ) ^ p = _ at hmain
  dsimp only [actQ] at hmodQ
  rw [hmain, hquot_haar]; simp_rw [hmodQ, NNReal.coe_one, one_mul]; rw [integral_heisenbergBaseHaar]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only
  rw [integral_map_equiv emQ, integral_heisenbergBaseHaar]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  change descendCoset (fun k : HeisenbergNormal d ↦ ‖ψ ⟨k, Multiplicative.ofAdd x⟩‖ ^ p) _
    ((⟨Multiplicative.ofAdd y, 1⟩ : HeisenbergNormal d) : Q) = _
  rw [descendCoset_mk]

/-- General triple-integral convolution formula on `HeisenbergGroup d` for `f ∈ C_c(ℍ^d, ℂ)` and
any continuous function `ψ : ℍ^d → ℂ`. -/
theorem eq_heisenberg_conv_of_continuous (d : ℕ) (f : C_c(HeisenbergGroup d, ℂ))
    {ψ : HeisenbergGroup d → ℂ} (hψ : Continuous ψ)
    (x y : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    ∫ g : HeisenbergGroup d,
        f g * ψ (g⁻¹ * ⟨⟨Multiplicative.ofAdd y, Multiplicative.ofAdd t⟩, Multiplicative.ofAdd x⟩)
          ∂(heisenbergHaar d) =
      ∫ x' : EuclideanSpace ℝ (Fin d), ∫ y' : EuclideanSpace ℝ (Fin d), ∫ t' : ℝ,
        f ⟨⟨Multiplicative.ofAdd y', Multiplicative.ofAdd t'⟩, Multiplicative.ofAdd x'⟩ *
          ψ ⟨⟨Multiplicative.ofAdd (y - y'),
              Multiplicative.ofAdd (t - t' + inner ℝ x' (y' - y))⟩,
            Multiplicative.ofAdd (x - x')⟩ ∂volume ∂volume ∂volume := by
  let F : HeisenbergGroup d → ℂ := fun g ↦
    f g * ψ (g⁻¹ * ⟨⟨Multiplicative.ofAdd y, Multiplicative.ofAdd t⟩, Multiplicative.ofAdd x⟩)
  have hFc : Continuous F := f.continuous.mul (hψ.comp (continuous_inv.mul continuous_const))
  have hFs : HasCompactSupport F := f.hasCompactSupport.mul_right
  rw [integral_heisenbergHaar_of_hasCompactSupport_complex d hFc hFs]
  refine integral_congr_ae (ae_of_all _ fun x' ↦ integral_congr_ae (ae_of_all _ fun y' ↦
    integral_congr_ae (ae_of_all _ fun t' ↦ ?_)))
  dsimp only [F]; congr 2
  have hmulK : (⟨Multiplicative.ofAdd y', Multiplicative.ofAdd t'⟩⁻¹ *
      ⟨Multiplicative.ofAdd y, Multiplicative.ofAdd t⟩ : HeisenbergNormal d) =
      ⟨Multiplicative.ofAdd (y - y'), Multiplicative.ofAdd (t - t')⟩ :=
    Prod.ext (by rw [Prod.fst_mul, Prod.fst_inv, ← ofAdd_neg, ← ofAdd_add, neg_add_eq_sub])
      (by rw [Prod.snd_mul, Prod.snd_inv, ← ofAdd_neg, ← ofAdd_add, neg_add_eq_sub])
  refine SemidirectProduct.ext ?_ ?_
  · rw [SemidirectProduct.mul_left, SemidirectProduct.inv_left, SemidirectProduct.inv_right,
      ← map_mul, hmulK, ← ofAdd_neg, heisenbergAction_ofAdd]
    refine Prod.ext rfl ?_; congr 1; rw [inner_neg_left, ← inner_neg_right, neg_sub]
  · rw [SemidirectProduct.mul_right, SemidirectProduct.inv_right, ← ofAdd_neg, ← ofAdd_add,
      neg_add_eq_sub]

/-- Triple-integral convolution formula on `HeisenbergGroup d` for `f ∈ C_c(ℍ^d, ℂ)` and a
function `ψ` covariant along the central subgroup `heisenbergRealSubgroup d`. -/
theorem eq_heisenberg_real_conv (d : ℕ) (ν : ℝ) (f : C_c(HeisenbergGroup d, ℂ))
    (ψ : CovariantSpace (HeisenbergGroup d) (heisenbergRealSubgroup d)
      (semidirectSubgroupChar (heisenbergAction d) (heisenbergCenterFactor d)
        (heisenbergRealChar d ν)))
    (x y : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    ∫ g : HeisenbergGroup d,
        f g * ψ (g⁻¹ * ⟨⟨Multiplicative.ofAdd y, Multiplicative.ofAdd t⟩, Multiplicative.ofAdd x⟩)
          ∂(heisenbergHaar d) =
      ∫ x' : EuclideanSpace ℝ (Fin d), ∫ y' : EuclideanSpace ℝ (Fin d), ∫ t' : ℝ,
        f ⟨⟨Multiplicative.ofAdd y', Multiplicative.ofAdd t'⟩, Multiplicative.ofAdd x'⟩ *
          ψ ⟨⟨Multiplicative.ofAdd (y - y'),
              Multiplicative.ofAdd (t - t' + inner ℝ x' (y' - y))⟩,
            Multiplicative.ofAdd (x - x')⟩ ∂volume ∂volume ∂volume :=
  eq_heisenberg_conv_of_continuous d f ψ.continuous x y t

/-- Factored triple-integral convolution formula on `HeisenbergGroup d` in the central subgroup
case `N = ℝ`, pulling out the central phase `e^{iνt}`. -/
theorem eq_heisenberg_real_conv_factored (d : ℕ) (ν : ℝ) (f : C_c(HeisenbergGroup d, ℂ))
    (ψ : CovariantSpace (HeisenbergGroup d) (heisenbergRealSubgroup d)
      (semidirectSubgroupChar (heisenbergAction d) (heisenbergCenterFactor d)
        (heisenbergRealChar d ν)))
    (x y : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    ∫ g : HeisenbergGroup d,
        f g * ψ (g⁻¹ * ⟨⟨Multiplicative.ofAdd y, Multiplicative.ofAdd t⟩, Multiplicative.ofAdd x⟩)
          ∂(heisenbergHaar d) =
      Complex.exp (Complex.I * ν * t) *
        ∫ x' : EuclideanSpace ℝ (Fin d), ∫ y' : EuclideanSpace ℝ (Fin d), ∫ t' : ℝ,
          f ⟨⟨Multiplicative.ofAdd y', Multiplicative.ofAdd t'⟩, Multiplicative.ofAdd x'⟩ *
            ψ ⟨⟨Multiplicative.ofAdd (y - y'), 1⟩, Multiplicative.ofAdd (x - x')⟩ *
            Complex.exp (-Complex.I * ν * (t' + inner ℝ x' (y - y')))
              ∂volume ∂volume ∂volume := by
  rw [eq_heisenberg_real_conv d ν f ψ x y t]
  have hpt : ∀ (x' y' : EuclideanSpace ℝ (Fin d)) (t' : ℝ),
      f ⟨⟨Multiplicative.ofAdd y', Multiplicative.ofAdd t'⟩, Multiplicative.ofAdd x'⟩ *
        ψ ⟨⟨Multiplicative.ofAdd (y - y'),
            Multiplicative.ofAdd (t - t' + inner ℝ x' (y' - y))⟩,
          Multiplicative.ofAdd (x - x')⟩ =
      Complex.exp (Complex.I * ν * t) *
        (f ⟨⟨Multiplicative.ofAdd y', Multiplicative.ofAdd t'⟩, Multiplicative.ofAdd x'⟩ *
          ψ ⟨⟨Multiplicative.ofAdd (y - y'), 1⟩, Multiplicative.ofAdd (x - x')⟩ *
          Complex.exp (-Complex.I * ν * (t' + inner ℝ x' (y - y')))) := fun x' y' t' ↦ by
    rw [eq_heisenberg_real_cov d ν ψ (x - x') (y - y') (t - t' + inner ℝ x' (y' - y))]
    have hexp : Complex.exp (Complex.I * ν * ↑(t - t' + inner ℝ x' (y' - y))) =
        Complex.exp (Complex.I * ν * t) *
          Complex.exp (-Complex.I * ν * ↑(t' + inner ℝ x' (y - y'))) := by
      rw [← Complex.exp_add]; congr 1
      rw [show inner ℝ x' (y' - y) = -inner ℝ x' (y - y') by rw [← inner_neg_right, neg_sub]]
      push_cast; ring
    rw [hexp]; push_cast; ring
  simp_rw [hpt, integral_const_mul]

/-! ### The polarized normal subgroup case `N = ℝ^{d+1}` -/

/-- The full normal factor `N = ℝ^d × ℝ ≅ ℝ^{d+1}` embedded in `HeisenbergGroup d` as
`semidirectNormalSubgroup (heisenbergAction d) ⊤`. -/
noncomputable abbrev heisenbergTopSubgroup (d : ℕ) : Subgroup (HeisenbergGroup d) :=
  semidirectNormalSubgroup (heisenbergAction d) ⊤

/-- Closedness of `heisenbergTopSubgroup d` in `HeisenbergGroup d`. -/
theorem isClosed_heisenbergTopSubgroup (d : ℕ) :
    IsClosed (heisenbergTopSubgroup d : Set (HeisenbergGroup d)) :=
  semidirectNormalSubgroup_isClosed (heisenbergAction d) ⊤ isClosed_univ

/-- Normality of `heisenbergTopSubgroup d` in `HeisenbergGroup d`. -/
scoped instance instNormalHeisenbergTopSubgroup (d : ℕ) : (heisenbergTopSubgroup d).Normal :=
  normal_semidirectNormalSubgroup (heisenbergAction d) ⊤ fun _ _ ↦ Subgroup.mem_top _

/-- Canonical Haar measure on `heisenbergTopSubgroup d` transported from `heisenbergNormalHaar d`
along `semidirectNormalSubgroupTopEquiv (heisenbergAction d)`. -/
noncomputable def heisenbergTopSubgroupHaar (d : ℕ) : Measure (heisenbergTopSubgroup d) :=
  Measure.map (semidirectNormalSubgroupTopEquiv (heisenbergAction d)) (heisenbergNormalHaar d)

theorem heisenbergTopSubgroupHaar_def (d : ℕ) :
    heisenbergTopSubgroupHaar d =
      Measure.map (semidirectNormalSubgroupTopEquiv (heisenbergAction d))
        (heisenbergNormalHaar d) := by rfl

/-- `heisenbergTopSubgroupHaar d` is a left Haar measure on `heisenbergTopSubgroup d`. -/
instance instIsHaarMeasureHeisenbergTopSubgroupHaar (d : ℕ) :
    (heisenbergTopSubgroupHaar d).IsHaarMeasure :=
  ContinuousMulEquiv.isHaarMeasure_map (heisenbergNormalHaar d)
    (semidirectNormalSubgroupTopEquiv (heisenbergAction d))

/-- Covariance identity on `HeisenbergGroup d` along the full normal subgroup `N = ℝ^{d+1}`:
every `e_{z,ν}`-covariant function `ψ` satisfies
`ψ(x, y, t) = e^{iν(t - ⟨x, y⟩)} e^{i⟨z, y⟩} ψ(x, 0, 0)`. -/
theorem eq_heisenberg_top_cov (d : ℕ) (z : EuclideanSpace ℝ (Fin d)) (ν : ℝ)
    (ψ : CovariantSpace (HeisenbergGroup d) (heisenbergTopSubgroup d)
      (semidirectTopSubgroupChar (heisenbergAction d) (heisenbergChar d z ν)))
    (x y : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    ψ ⟨⟨Multiplicative.ofAdd y, Multiplicative.ofAdd t⟩, Multiplicative.ofAdd x⟩ =
      Complex.exp (Complex.I * ν * (t - inner ℝ x y)) *
        Complex.exp (Complex.I * inner ℝ z y) *
        ψ ⟨⟨1, 1⟩, Multiplicative.ofAdd x⟩ := by
  have hcov := eq_main_cov_prop_top (heisenbergAction d) (heisenbergChar d z ν) ψ
    (Multiplicative.ofAdd x) ⟨Multiplicative.ofAdd y, Multiplicative.ofAdd t⟩
  rw [← ofAdd_neg, heisenbergAction_ofAdd, inner_neg_left, ← sub_eq_add_neg,
    coe_heisenbergChar_ofAdd] at hcov
  have h1 : (1 : HeisenbergNormal d) = ⟨1, 1⟩ := rfl
  rw [h1] at hcov; rw [hcov]; push_cast; ring

private noncomputable def heisenbergTopQuotientEquiv (d : ℕ) :
    (HeisenbergGroup d ⧸ heisenbergTopSubgroup d) ≃ₜ* HeisenbergBase d where
  toFun := Quotient.lift SemidirectProduct.right fun _ _ hab ↦ inv_mul_eq_one.mp
    ((semidirectNormalSubgroup_mem (heisenbergAction d) ⊤ _).mp
      (QuotientGroup.leftRel_apply.mp hab)).2
  invFun x := ((⟨1, x⟩ : HeisenbergGroup d) : HeisenbergGroup d ⧸ heisenbergTopSubgroup d)
  left_inv q := by
    induction q using QuotientGroup.induction_on with
    | H g =>
      rw [Quotient.lift_mk, QuotientGroup.eq, semidirectNormalSubgroup_mem]
      exact ⟨Subgroup.mem_top _, inv_mul_cancel g.right⟩
  right_inv _ := rfl
  map_mul' q₁ q₂ := by
    induction q₁ using QuotientGroup.induction_on with
    | H _ => induction q₂ using QuotientGroup.induction_on with | H _ => rfl
  continuous_toFun := Continuous.quotient_lift SemidirectProduct.continuous_right _
  continuous_invFun := QuotientGroup.continuous_mk.comp
    (SemidirectProduct.continuous_mk continuous_const continuous_id)

/-- Repaired quotient `L^p` norm formula on `HeisenbergGroup d` in the case `N = ℝ^{d+1}`:
`‖ψ‖_{(p)}^p = ∫_{ℝ^d} |ψ(x, 0, 0)|^p dx`. -/
theorem eq_heisenberg_top_lp_norm (d : ℕ) {z : EuclideanSpace ℝ (Fin d)} {ν : ℝ}
    {p : ℝ} (hp : 0 < p)
    (ψ : CovariantSpace (HeisenbergGroup d) (heisenbergTopSubgroup d)
      (semidirectTopSubgroupChar (heisenbergAction d) (heisenbergChar d z ν))) :
    (covariantLpNorm (isClosed_heisenbergTopSubgroup d) (heisenbergHaar d)
      (heisenbergTopSubgroupHaar d) p ψ) ^ p =
      ∫ x : EuclideanSpace ℝ (Fin d), ‖ψ ⟨⟨1, 1⟩, Multiplicative.ofAdd x⟩‖ ^ p ∂volume := by
  let eQ := (heisenbergTopQuotientEquiv d).symm
  let emQ : HeisenbergBase d ≃ᵐ HeisenbergGroup d ⧸ heisenbergTopSubgroup d :=
    eQ.toHomeomorph.toMeasurableEquiv
  let fmTop : HeisenbergNormal d ≃ᵐ heisenbergTopSubgroup d :=
    (semidirectNormalSubgroupTopEquiv (heisenbergAction d)).toHomeomorph.toMeasurableEquiv
  have hreg_map : (Measure.map emQ (heisenbergBaseHaar d)).Regular :=
    Measure.Regular.map eQ.toHomeomorph
  have hquot_haar : normalQuotientHaar (isClosed_heisenbergTopSubgroup d)
      (heisenbergHaar d) (heisenbergTopSubgroupHaar d) =
      Measure.map emQ (heisenbergBaseHaar d) := by
    refine (normalQuotientHaar_unique (isClosed_heisenbergTopSubgroup d)
      (heisenbergHaar d) (heisenbergTopSubgroupHaar d)
      (Measure.map emQ (heisenbergBaseHaar d)) fun φ hφc hφs ↦ ?_).symm
    rw [integral_map_equiv emQ]
    have hslice : ∀ h : HeisenbergBase d,
        normalQuotientIntegral (heisenbergTopSubgroupHaar d) φ (emQ h) =
          (semidirectActionModulus (heisenbergAction d) h : ℝ) *
            ∫ k : HeisenbergNormal d, φ ⟨k, h⟩ ∂(heisenbergNormalHaar d) := fun h ↦ by
      change normalQuotientIntegral (heisenbergTopSubgroupHaar d) φ
        ((⟨1, h⟩ : HeisenbergGroup d) : HeisenbergGroup d ⧸ heisenbergTopSubgroup d) = _
      have hmapT : heisenbergTopSubgroupHaar d = Measure.map fmTop (heisenbergNormalHaar d) := rfl
      rw [normalQuotientIntegral_mk, hmapT, integral_map_equiv fmTop]
      have hmul : ∀ k : HeisenbergNormal d,
          ((⟨1, h⟩ : HeisenbergGroup d) * (fmTop k : HeisenbergGroup d)) =
            ⟨heisenbergAction d h k, h⟩ := fun k ↦ by
        change (⟨1, h⟩ : HeisenbergGroup d) *
          ((semidirectNormalSubgroupTopEquiv (heisenbergAction d) k : heisenbergTopSubgroup d) :
            HeisenbergGroup d) = _
        rw [semidirectNormalSubgroupTopEquiv_apply]
        exact SemidirectProduct.ext (one_mul _) (mul_one h)
      simp_rw [hmul]
      simpa [smul_eq_mul] using integral_comp_semidirectAction (heisenbergAction d)
        (heisenbergNormalHaar d) h (fun k : HeisenbergNormal d ↦ φ ⟨k, h⟩)
    simp_rw [hslice]
    exact (integral_semidirectHaar_of_hasCompactSupport (heisenbergAction d)
      (heisenbergNormalHaar d) (heisenbergBaseHaar d) hφc hφs).symm
  rw [covariantLpNorm_rpow_eq (isClosed_heisenbergTopSubgroup d) (heisenbergHaar d)
    (heisenbergTopSubgroupHaar d) hp ψ, hquot_haar, integral_map_equiv emQ,
    integral_heisenbergBaseHaar]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  change covariantAbsPow (isClosed_heisenbergTopSubgroup d) p hp ψ
    ((⟨1, Multiplicative.ofAdd x⟩ : HeisenbergGroup d) :
      HeisenbergGroup d ⧸ heisenbergTopSubgroup d) = _
  rw [covariantAbsPow_mk]; rfl

/-- Triple-integral convolution formula on `HeisenbergGroup d` for `f ∈ C_c(ℍ^d, ℂ)` and a
function `ψ` covariant along the full normal subgroup `heisenbergTopSubgroup d`. -/
theorem eq_heisenberg_top_conv (d : ℕ) (z : EuclideanSpace ℝ (Fin d)) (ν : ℝ)
    (f : C_c(HeisenbergGroup d, ℂ))
    (ψ : CovariantSpace (HeisenbergGroup d) (heisenbergTopSubgroup d)
      (semidirectTopSubgroupChar (heisenbergAction d) (heisenbergChar d z ν)))
    (x y : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    ∫ g : HeisenbergGroup d,
        f g * ψ (g⁻¹ * ⟨⟨Multiplicative.ofAdd y, Multiplicative.ofAdd t⟩, Multiplicative.ofAdd x⟩)
          ∂(heisenbergHaar d) =
      ∫ x' : EuclideanSpace ℝ (Fin d), ∫ y' : EuclideanSpace ℝ (Fin d), ∫ t' : ℝ,
        f ⟨⟨Multiplicative.ofAdd y', Multiplicative.ofAdd t'⟩, Multiplicative.ofAdd x'⟩ *
          ψ ⟨⟨Multiplicative.ofAdd (y - y'),
              Multiplicative.ofAdd (t - t' + inner ℝ x' (y' - y))⟩,
            Multiplicative.ofAdd (x - x')⟩ ∂volume ∂volume ∂volume :=
  eq_heisenberg_conv_of_continuous d f ψ.continuous x y t

/-- Factored triple-integral convolution formula on `HeisenbergGroup d` in the polarized case
`N = ℝ^{d+1}`. -/
theorem eq_heisenberg_top_conv_factored (d : ℕ) (z : EuclideanSpace ℝ (Fin d)) (ν : ℝ)
    (f : C_c(HeisenbergGroup d, ℂ))
    (ψ : CovariantSpace (HeisenbergGroup d) (heisenbergTopSubgroup d)
      (semidirectTopSubgroupChar (heisenbergAction d) (heisenbergChar d z ν)))
    (x y : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    ∫ g : HeisenbergGroup d,
        f g * ψ (g⁻¹ * ⟨⟨Multiplicative.ofAdd y, Multiplicative.ofAdd t⟩, Multiplicative.ofAdd x⟩)
          ∂(heisenbergHaar d) =
      Complex.exp (Complex.I * ν * (t - inner ℝ x y)) *
        Complex.exp (Complex.I * inner ℝ z y) *
        ∫ x' : EuclideanSpace ℝ (Fin d), ∫ y' : EuclideanSpace ℝ (Fin d), ∫ t' : ℝ,
          f ⟨⟨Multiplicative.ofAdd y', Multiplicative.ofAdd t'⟩, Multiplicative.ofAdd x'⟩ *
            ψ ⟨⟨1, 1⟩, Multiplicative.ofAdd (x - x')⟩ *
            Complex.exp (Complex.I * ν * (inner ℝ x y' - t')) *
            Complex.exp (-Complex.I * inner ℝ z y') ∂volume ∂volume ∂volume := by
  rw [eq_heisenberg_top_conv d z ν f ψ x y t]
  have hpt : ∀ (x' y' : EuclideanSpace ℝ (Fin d)) (t' : ℝ),
      f ⟨⟨Multiplicative.ofAdd y', Multiplicative.ofAdd t'⟩, Multiplicative.ofAdd x'⟩ *
        ψ ⟨⟨Multiplicative.ofAdd (y - y'),
            Multiplicative.ofAdd (t - t' + inner ℝ x' (y' - y))⟩,
          Multiplicative.ofAdd (x - x')⟩ =
      (Complex.exp (Complex.I * ν * (t - inner ℝ x y)) *
        Complex.exp (Complex.I * inner ℝ z y)) *
        (f ⟨⟨Multiplicative.ofAdd y', Multiplicative.ofAdd t'⟩, Multiplicative.ofAdd x'⟩ *
          ψ ⟨⟨1, 1⟩, Multiplicative.ofAdd (x - x')⟩ *
          Complex.exp (Complex.I * ν * (inner ℝ x y' - t')) *
          Complex.exp (-Complex.I * inner ℝ z y')) := fun x' y' t' ↦ by
    rw [eq_heisenberg_top_cov d z ν ψ (x - x') (y - y') (t - t' + inner ℝ x' (y' - y))]
    have hexp1 : Complex.exp (Complex.I * ↑ν *
          (↑(t - t' + inner ℝ x' (y' - y)) - ↑(inner ℝ (x - x') (y - y')))) =
        Complex.exp (Complex.I * ↑ν * (↑t - ↑(inner ℝ x y))) *
          Complex.exp (Complex.I * ↑ν * (↑(inner ℝ x y') - ↑t')) := by
      rw [← Complex.exp_add]; congr 1; simp only [inner_sub_left, inner_sub_right]; push_cast; ring
    have hexp2 : Complex.exp (Complex.I * ↑(inner ℝ z (y - y'))) =
        Complex.exp (Complex.I * ↑(inner ℝ z y)) *
          Complex.exp (-Complex.I * ↑(inner ℝ z y')) := by
      rw [← Complex.exp_add]; congr 1; rw [inner_sub_right]; push_cast; ring
    rw [hexp1, hexp2]; ring
  simp_rw [hpt, integral_const_mul]

/-! ### Concrete non-degenerate witnesses and source-errata counterexample -/

/-- Compactly supported radial tent bump function `x ↦ max(1 - ‖x‖, 0)` in
`C_c(HeisenbergBase d, ℂ)`. -/
noncomputable def heisenbergTentSection (d : ℕ) : C_c(HeisenbergBase d, ℂ) where
  toFun x := ((max (1 - ‖Multiplicative.toAdd x‖) 0 : ℝ) : ℂ)
  continuous_toFun := Complex.continuous_ofReal.comp
    ((continuous_const.sub (continuous_norm.comp continuous_toAdd)).max continuous_const)
  hasCompactSupport' := by
    let B : Set (HeisenbergBase d) :=
      Multiplicative.ofAdd '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1
    have hBc : IsCompact B :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).image continuous_ofAdd
    refine HasCompactSupport.intro' hBc hBc.isClosed fun x hx ↦ ?_
    have hgt : 1 < ‖Multiplicative.toAdd x‖ := by
      by_contra hle; push Not at hle
      exact hx ⟨Multiplicative.toAdd x, by simpa [Metric.mem_closedBall] using hle, ofAdd_toAdd x⟩
    change ((max (1 - ‖Multiplicative.toAdd x‖) 0 : ℝ) : ℂ) = 0
    rw [max_eq_right (sub_nonpos.mpr hgt.le), Complex.ofReal_zero]

theorem heisenbergTentSection_def (d : ℕ) (x : HeisenbergBase d) :
    heisenbergTentSection d x = ((max (1 - ‖Multiplicative.toAdd x‖) 0 : ℝ) : ℂ) := by rfl

@[simp]
theorem heisenbergTentSection_one (d : ℕ) : heisenbergTentSection d 1 = 1 := by
  simp [heisenbergTentSection_def, toAdd_one]

/-- Nonvanishing of the radial tent bump section `heisenbergTentSection d`. -/
theorem heisenbergTentSection_ne_zero (d : ℕ) : heisenbergTentSection d ≠ 0 := fun h0 ↦ by
  have h1 := congrArg (fun g : C_c(HeisenbergBase d, ℂ) ↦ g 1) h0; simp at h1

/-- Canonical extension of two compactly supported Euclidean sections `g₁, g₂ ∈ C_c(ℝ^d, ℂ)` to a
central `e_ν`-covariant function `(x, y, t) ↦ e^{iνt} g₁(x) g₂(y)` on `HeisenbergGroup d`. -/
noncomputable def heisenbergRealSectionCovariant (d : ℕ) (ν : ℝ)
    (g₁ g₂ : C_c(HeisenbergBase d, ℂ)) :
    CovariantSpace (HeisenbergGroup d) (heisenbergRealSubgroup d)
      (semidirectSubgroupChar (heisenbergAction d) (heisenbergCenterFactor d)
        (heisenbergRealChar d ν)) where
  toContinuousMap :=
    { toFun := fun w ↦
        (Circle.exp (ν * Multiplicative.toAdd w.left.2) : ℂ) * (g₁ w.right * g₂ w.left.1)
      continuous_toFun :=
        (continuous_subtype_val.comp (Circle.exp.continuous.comp
          (continuous_const.mul (continuous_toAdd.comp
            (continuous_snd.comp SemidirectProduct.continuous_left))))).mul
          ((g₁.continuous.comp SemidirectProduct.continuous_right).mul
            (g₂.continuous.comp (continuous_fst.comp SemidirectProduct.continuous_left))) }
  hasCompactQuotientSupport' := by
    let ι : HeisenbergBase d × HeisenbergBase d → HeisenbergGroup d ⧸ heisenbergRealSubgroup d :=
      fun p ↦ ((⟨⟨p.2, 1⟩, p.1⟩ : HeisenbergGroup d) :
        HeisenbergGroup d ⧸ heisenbergRealSubgroup d)
    have hι : Continuous ι := QuotientGroup.continuous_mk.comp
      (SemidirectProduct.continuous_mk (continuous_snd.prodMk continuous_const) continuous_fst)
    refine ⟨ι '' (tsupport g₁ ×ˢ tsupport g₂),
      (g₁.hasCompactSupport.prod g₂.hasCompactSupport).image hι, fun w hw ↦ ?_⟩
    have hmk : (w : HeisenbergGroup d ⧸ heisenbergRealSubgroup d) = ι (w.right, w.left.1) := by
      rw [QuotientGroup.eq, semidirectNormalSubgroup_mem]
      refine ⟨⟨Subgroup.mem_bot.mpr ?_, Subgroup.mem_top _⟩, inv_mul_cancel w.right⟩
      simp only [SemidirectProduct.mul_left, SemidirectProduct.inv_left,
        SemidirectProduct.inv_right, ← map_mul]
      exact inv_mul_cancel w.left.1
    have hnot : (w.right, w.left.1) ∉ tsupport g₁ ×ˢ tsupport g₂ :=
      fun hm ↦ hw (hmk ▸ ⟨(w.right, w.left.1), hm, rfl⟩)
    change (Circle.exp (ν * Multiplicative.toAdd w.left.2) : ℂ) * (g₁ w.right * g₂ w.left.1) = 0
    by_cases hx : w.right ∈ tsupport g₁
    · rw [image_eq_zero_of_notMem_tsupport (fun hy ↦ hnot ⟨hx, hy⟩)]; ring
    · rw [image_eq_zero_of_notMem_tsupport hx]; ring
  isCovariant' w s := by
    rw [semidirectSubgroupChar_apply, heisenbergRealChar_apply]
    rcases s with ⟨s, hsN, hsr⟩
    have hs1 : s.left.1 = 1 := Subgroup.mem_bot.mp hsN.1
    change (Circle.exp (ν * Multiplicative.toAdd (w * s).left.2) : ℂ) *
        (g₁ (w * s).right * g₂ (w * s).left.1) =
      (Circle.exp (ν * Multiplicative.toAdd s.left.2) : ℂ) *
        ((Circle.exp (ν * Multiplicative.toAdd w.left.2) : ℂ) * (g₁ w.right * g₂ w.left.1))
    have hr : (w * s).right = w.right := by change w.right * s.right = w.right; rw [hsr, mul_one]
    have hl1 : (w * s).left.1 = w.left.1 := by change w.left.1 * s.left.1 = _; rw [hs1, mul_one]
    have hl2 : Multiplicative.toAdd (w * s).left.2 =
        Multiplicative.toAdd w.left.2 + Multiplicative.toAdd s.left.2 := by
      change Multiplicative.toAdd w.left.2 + (Multiplicative.toAdd s.left.2 +
        inner ℝ (Multiplicative.toAdd w.right) (Multiplicative.toAdd s.left.1)) = _
      rw [hs1, toAdd_one, inner_zero_right, add_zero]
    rw [hr, hl1, hl2, mul_add, Circle.exp_add, Circle.coe_mul]; ring

theorem heisenbergRealSectionCovariant_def (d : ℕ) (ν : ℝ)
    (g₁ g₂ : C_c(HeisenbergBase d, ℂ)) (w : HeisenbergGroup d) :
    heisenbergRealSectionCovariant d ν g₁ g₂ w =
      (Circle.exp (ν * Multiplicative.toAdd w.left.2) : ℂ) * (g₁ w.right * g₂ w.left.1) := by rfl

/-- Concrete non-degenerate witness on `HeisenbergGroup 1` (`d = 1`, `ν = 1`, `z = 0`) for the
polarized subgroup case `N = ℝ^2`: `HeisenbergGroup 1` is non-abelian, `heisenbergChar 1 0 1` is
nontrivial, and `heisenbergTentSection 1 ∈ C_c(H, ℂ)` induces a nonzero covariant function `ψ`
with strictly positive quotient `L^2` norm satisfying the twisted phase law. -/
theorem witness_heisenberg_covariant :
    (∃ g₁ g₂ : HeisenbergGroup 1, g₁ * g₂ ≠ g₂ * g₁) ∧
      heisenbergChar 1 0 1 ≠ 1 ∧
      ∃ ψ : CovariantSpace (HeisenbergGroup 1) (heisenbergTopSubgroup 1)
          (semidirectTopSubgroupChar (heisenbergAction 1) (heisenbergChar 1 0 1)),
        ψ ≠ 0 ∧
        0 < covariantLpNorm (isClosed_heisenbergTopSubgroup 1) (heisenbergHaar 1)
          (heisenbergTopSubgroupHaar 1) 2 ψ ∧
        ∀ (x y : EuclideanSpace ℝ (Fin 1)) (t : ℝ),
          ψ ⟨⟨Multiplicative.ofAdd y, Multiplicative.ofAdd t⟩, Multiplicative.ofAdd x⟩ =
            Complex.exp (Complex.I * (t - inner ℝ x y)) *
              ψ ⟨⟨1, 1⟩, Multiplicative.ofAdd x⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let g₁ : HeisenbergGroup 1 := ⟨⟨1, 1⟩, Multiplicative.ofAdd e₀⟩
    let g₂ : HeisenbergGroup 1 := ⟨⟨Multiplicative.ofAdd e₀, 1⟩, 1⟩
    refine ⟨g₁, g₂, fun hcomm ↦ ?_⟩
    have hsnd := congrArg (fun g : HeisenbergGroup 1 ↦ Multiplicative.toAdd g.left.2) hcomm
    have hlhs : Multiplicative.toAdd (g₁ * g₂).left.2 = 1 := by
      change (0 : ℝ) + (0 + inner ℝ e₀ e₀) = 1; simp [e₀]
    have hrhs : Multiplicative.toAdd (g₂ * g₁).left.2 = 0 := by
      change Multiplicative.toAdd ((1 : Multiplicative ℝ) * (heisenbergAction 1 1 ⟨1, 1⟩).2) = 0
      rw [map_one, MulAut.one_apply, mul_one, toAdd_one]
    rw [hlhs, hrhs] at hsnd; norm_num at hsnd
  · intro h1
    have hpi : (heisenbergChar 1 0 1 ⟨1, Multiplicative.ofAdd Real.pi⟩ : ℂ) = 1 := by rw [h1]; simp
    have hexp : (heisenbergChar 1 0 1 ⟨1, Multiplicative.ofAdd Real.pi⟩ : ℂ) = -1 := by
      rw [show (1 : HeisenbergBase 1) = Multiplicative.ofAdd 0 from rfl, coe_heisenbergChar_ofAdd]
      simp [mul_comm Complex.I, Complex.exp_pi_mul_I]
    rw [hexp] at hpi; norm_num at hpi
  · let ψ := covariantOfSectionTop (heisenbergAction 1) (heisenbergChar 1 0 1)
      (heisenbergTentSection 1)
    have hψ_ne : ψ ≠ 0 := covariantOfSectionTop_ne_zero (heisenbergAction 1)
      (heisenbergChar 1 0 1) (heisenbergTentSection_ne_zero 1)
    have hnorm_pos : 0 < covariantLpNorm (isClosed_heisenbergTopSubgroup 1) (heisenbergHaar 1)
        (heisenbergTopSubgroupHaar 1) 2 ψ :=
      lt_of_le_of_ne (covariantLpNorm_nonneg (isClosed_heisenbergTopSubgroup 1) (heisenbergHaar 1)
        (heisenbergTopSubgroupHaar 1) 2 ψ) fun h0 ↦
        hψ_ne (covariantLpNorm_eq_zero (isClosed_heisenbergTopSubgroup 1) (heisenbergHaar 1)
          (heisenbergTopSubgroupHaar 1) two_pos h0.symm)
    exact ⟨ψ, hψ_ne, hnorm_pos, fun x y t ↦ by simpa using eq_heisenberg_top_cov 1 0 1 ψ x y t⟩

/-- Concrete non-degenerate witness on `HeisenbergGroup 1` (`d = 1`, `ν = 1`) for the central
subgroup case `N = ℝ`. -/
theorem witness_heisenberg_real_covariant :
    ∃ ψ : CovariantSpace (HeisenbergGroup 1) (heisenbergRealSubgroup 1)
        (semidirectSubgroupChar (heisenbergAction 1) (heisenbergCenterFactor 1)
          (heisenbergRealChar 1 1)),
      ψ ≠ 0 ∧
      0 < covariantLpNorm (isClosed_heisenbergRealSubgroup 1) (heisenbergHaar 1)
        (heisenbergRealSubgroupHaar 1) 2 ψ ∧
      ∀ (x y : EuclideanSpace ℝ (Fin 1)) (t : ℝ),
        ψ ⟨⟨Multiplicative.ofAdd y, Multiplicative.ofAdd t⟩, Multiplicative.ofAdd x⟩ =
          Complex.exp (Complex.I * t) *
            ψ ⟨⟨Multiplicative.ofAdd y, 1⟩, Multiplicative.ofAdd x⟩ := by
  let ψ := heisenbergRealSectionCovariant 1 1 (heisenbergTentSection 1) (heisenbergTentSection 1)
  have hψ_ne : ψ ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun φ : CovariantSpace (HeisenbergGroup 1) (heisenbergRealSubgroup 1)
      (semidirectSubgroupChar (heisenbergAction 1) (heisenbergCenterFactor 1)
        (heisenbergRealChar 1 1)) ↦ φ 1) h0
    change heisenbergRealSectionCovariant 1 1 (heisenbergTentSection 1)
      (heisenbergTentSection 1) 1 = 0 at h1
    simp [heisenbergRealSectionCovariant_def, toAdd_one] at h1
  have hnorm_pos : 0 < covariantLpNorm (isClosed_heisenbergRealSubgroup 1) (heisenbergHaar 1)
      (heisenbergRealSubgroupHaar 1) 2 ψ :=
    lt_of_le_of_ne (covariantLpNorm_nonneg (isClosed_heisenbergRealSubgroup 1) (heisenbergHaar 1)
      (heisenbergRealSubgroupHaar 1) 2 ψ) fun h0 ↦
      hψ_ne (covariantLpNorm_eq_zero (isClosed_heisenbergRealSubgroup 1) (heisenbergHaar 1)
        (heisenbergRealSubgroupHaar 1) two_pos h0.symm)
  exact ⟨ψ, hψ_ne, hnorm_pos, fun x y t ↦ by simpa using eq_heisenberg_real_cov 1 1 ψ x y t⟩

/-- Compiling counterexample on `HeisenbergGroup 1` (`d = 1`, `p = 2`, `z = 0`, `ν = 1`) showing
that the unexponentiated integral `∫_{ℝ^d} |ψ(x, 0, 0)| dx` does not equal `‖ψ‖_{(p)}^p`. -/
theorem counterexample_heisenberg_top_lp_norm_missing_exp :
    ∃ ψ : CovariantSpace (HeisenbergGroup 1) (heisenbergTopSubgroup 1)
        (semidirectTopSubgroupChar (heisenbergAction 1) (heisenbergChar 1 0 1)),
      (covariantLpNorm (isClosed_heisenbergTopSubgroup 1) (heisenbergHaar 1)
        (heisenbergTopSubgroupHaar 1) 2 ψ) ^ (2 : ℝ) ≠
        ∫ x : EuclideanSpace ℝ (Fin 1), ‖ψ ⟨⟨1, 1⟩, Multiplicative.ofAdd x⟩‖ ∂volume := by
  obtain ⟨-, -, ψ₀, -, hnorm_pos, -⟩ := witness_heisenberg_covariant
  let I₁ : ℝ := ∫ x : EuclideanSpace ℝ (Fin 1), ‖ψ₀ ⟨⟨1, 1⟩, Multiplicative.ofAdd x⟩‖ ∂volume
  let I₂ : ℝ := (covariantLpNorm (isClosed_heisenbergTopSubgroup 1) (heisenbergHaar 1)
    (heisenbergTopSubgroupHaar 1) 2 ψ₀) ^ (2 : ℝ)
  have hI₂_pos : 0 < I₂ := Real.rpow_pos_of_pos hnorm_pos 2
  by_cases hne : I₂ ≠ I₁
  · exact ⟨ψ₀, hne⟩
  · push Not at hne
    refine ⟨(2 : ℂ) • ψ₀, ?_⟩
    rw [covariantLpNorm_smul (isClosed_heisenbergTopSubgroup 1) (heisenbergHaar 1)
      (heisenbergTopSubgroupHaar 1) two_pos (2 : ℂ) ψ₀,
      show ‖(2 : ℂ)‖ = 2 by norm_num, Real.mul_rpow (by positivity) hnorm_pos.le,
      show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]
    have hsmul_int : (∫ x : EuclideanSpace ℝ (Fin 1),
        ‖((2 : ℂ) • ψ₀) ⟨⟨1, 1⟩, Multiplicative.ofAdd x⟩‖ ∂volume) = 2 * I₁ := by
      have hpt : (fun x : EuclideanSpace ℝ (Fin 1) ↦
          ‖((2 : ℂ) • ψ₀) ⟨⟨1, 1⟩, Multiplicative.ofAdd x⟩‖) =
          fun x ↦ 2 * ‖ψ₀ ⟨⟨1, 1⟩, Multiplicative.ofAdd x⟩‖ := by ext x; simp
      rw [hpt, integral_const_mul]
    rw [hsmul_int]; change 4 * I₂ ≠ 2 * I₁; linarith

end

end Papers.arxiv_2103_04929
