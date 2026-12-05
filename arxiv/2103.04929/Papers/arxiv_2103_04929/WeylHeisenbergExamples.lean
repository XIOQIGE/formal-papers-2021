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
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2103_04929.WeylHeisenberg
public import TauCeti.MeasureTheory.Group.TypeTags
public import TauCeti.MeasureTheory.Measure.Count.Topology

import PaperLib.Analysis.Fourier.CyclicPlancherel
import PaperLib.Analysis.Fourier.PontryaginTopology
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Algebra.Group.Neighborhood
import TauCeti.Topology.Algebra.PontryaginDual

/-!
# Concrete Weyl–Heisenberg Group Examples (`arXiv:2103.04929`, Section 5.1)

Formalizes the concrete Pontryagin duals (`ℝ^d`, `ℤ^d`, `ℤ_M`) and Examples 1–6
(`main.tex:574–596, 620–638`) of Arash Ghaani Farashahi, *"Banach Convolution Modules of Group
Algebras on Covariant Functions of Characters of Normal Subgroups"* (`arXiv:2103.04929v1`), under
standard Lean axioms:
- `EuclideanMult`, `euclideanDualChar`, `euclideanPontryaginEquiv`, `euclideanHaar`,
  `euclideanDualHaar`, `example_weylHeisenberg_T_euclidean`, `example_weylHeisenberg_LT_euclidean`;
- `IntLatticeMult`, `torusDualChar`, `torusPontryaginEquiv`, `intPowHaar`, `torusHaar`,
  `torusDualHaar`, `example_weylHeisenberg_T_intPow`, `example_weylHeisenberg_LT_intPow`;
- `ZModMult`, `zmodDualChar`, `zmodPontryaginEquiv`, `zmodHaar`, `zmodDualHaar`,
  `example_weylHeisenberg_T_zmod`, `example_weylHeisenberg_LT_zmod`,
  `example_weylHeisenberg_LT_zmod_shifted`, and errata witness
  `counterexample_weylHeisenberg_LT_zmod_literal` for `main.tex:636`.

## Formalization Notes

- In `arXiv:2103.04929v1`, Section 5.1.2 (Example 6, `main.tex` line 636), the printed formula for
  `L = ℤ_M` and `N = ℤ_M × 𝕋` contains two slips: the prefactor denominator writes
  `e^{2πi n m k / M}` instead of `e^{2πi n m ℓ / M}`, and the summand writes `ψ(m - m', ℓ - ℓ', 1)`
  together with the already-factored character phase instead of `ψ(m - m', 0, 1)`. Both slips are
  repaired in `example_weylHeisenberg_LT_zmod` (with the unreduced `N = 𝕋` form proved in
  `example_weylHeisenberg_LT_zmod_shifted`), and `counterexample_weylHeisenberg_LT_zmod_literal`
  disproves the literal formula at `M = 2`.
-/

open Set Filter Function TopologicalSpace MeasureTheory CompactlySupportedContinuousMap
open scoped Topology Pointwise ENNReal NNReal CompactlySupported BigOperators

namespace Papers.arxiv_2103_04929

public section

private lemma integral_map_mulEquiv' {G H E : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] [Group H] [TopologicalSpace H] [MeasurableSpace H]
    [BorelSpace H] [NormedAddCommGroup E] [NormedSpace ℝ E] (e : G ≃ₜ* H) (μ : Measure G)
    (g : H → E) : ∫ y : H, g y ∂(Measure.map e μ) = ∫ x : G, g (e x) ∂μ :=
  (show MeasurableEmbedding (e : G → H) from e.toHomeomorph.measurableEmbedding).integral_map g

section ConcretePontryaginDuals
/-- Multiplicative group tag on `EuclideanSpace ℝ (Fin d)` for `WeylHeisenberg` specialization. -/
abbrev EuclideanMult (d : ℕ) : Type := Multiplicative (EuclideanSpace ℝ (Fin d))
/-- Multiplicative group tag on `Fin d → ℤ` for `WeylHeisenberg` specialization. -/
abbrev IntLatticeMult (d : ℕ) : Type := Multiplicative (Fin d → ℤ)
/-- Multiplicative group tag on `ZMod M` for `WeylHeisenberg` specialization. -/
abbrev ZModMult (M : ℕ) : Type := Multiplicative (ZMod M)
private lemma mul5_mid (a b c d e : ℂ) : a * b * c * d * e = a * b * (c * d) * e := by ring
private lemma integral_count_tsum {G : Type*} [Countable G] [TopologicalSpace G]
    [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G] (g : G → ℂ) :
    ∫ x : G, g x ∂Measure.count = ∑' x : G, g x := by
  have _ : MeasurableSingletonClass G := ⟨fun x ↦ (isOpen_discrete ({x} : Set G)).measurableSet⟩
  have hcount : (Measure.count : Measure G) =
      Measure.sum (fun x : G ↦ (1 : ℝ≥0∞) • Measure.dirac x) := by
    rw [← Measure.sum_smul_dirac (μ := (Measure.count : Measure G))]; congr 1; ext x; simp
  rw [hcount, integral_sum_dirac (fun _ ↦ ENNReal.one_ne_top)]; simp
private lemma sum_zmod_eq_sum_range (M : ℕ) [hM : NeZero M] {E : Type*} [AddCommMonoid E]
    (g : ZMod M → E) : ∑ m : ZMod M, g m = ∑ m ∈ Finset.range M, g (m : ZMod M) := by
  rcases M with _ | k; · exact absurd rfl hM.out
  conv_lhs => enter [2, m]; rw [← ZMod.natCast_zmod_val m]
  exact Fin.sum_univ_eq_sum_range (fun m : ℕ ↦ g (m : ZMod (k + 1))) (k + 1)
private lemma circle_exp_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    Circle.exp (∑ i ∈ s, g i) = ∏ i ∈ s, Circle.exp (g i) := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Circle.exp_add, ih, Finset.prod_insert ha]
private lemma continuous_finset_prod_loc {X ι : Type*} [TopologicalSpace X] {M : Type*}
    [CommMonoid M] [TopologicalSpace M] [ContinuousMul M] (s : Finset ι) {g : ι → X → M}
    (hg : ∀ i ∈ s, Continuous (g i)) : Continuous (fun x ↦ ∏ i ∈ s, g i x) := by
  classical induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    exact ((hg a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))).congr fun x ↦ by
      change g a x * ∏ i ∈ s, g i x = ∏ i ∈ insert a s, g i x
      exact (Finset.prod_insert (f := fun i ↦ g i x) ha).symm
private lemma existsUnique_realExpChar (χ : PontryaginDual (Multiplicative ℝ)) :
    ∃! ω : ℝ, χ = PontryaginDual.realExpChar ω := by
  let g : C(ℝ, Circle) := χ.toContinuousMap.comp ⟨Multiplicative.ofAdd, continuous_ofAdd⟩
  obtain ⟨F, ⟨hF0, hFexp⟩, -⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts g 0 0 (by simp [g])
  have hFlift (t : ℝ) : Circle.exp (F t) = χ (Multiplicative.ofAdd t) := congrFun hFexp t
  have hFadd (s t : ℝ) : F (s + t) = F s + F t := by
    have hexp (u : ℝ) : Circle.exp (F (s + u)) = Circle.exp (F s + F u) := by
      rw [hFlift, ofAdd_add, map_mul, ← hFlift, ← hFlift, Circle.exp_add]
    obtain ⟨m, hm⟩ := Circle.exists_int_forall_eq_add_of_exp_eq
      (show Continuous fun u ↦ F (s + u) from
        F.continuous.comp (continuous_const.add continuous_id))
      (show Continuous fun u ↦ F s + F u from continuous_const.add F.continuous) hexp
    have hm0 : (m : ℝ) * (2 * Real.pi) = 0 := by
      have h0 := hm 0; rw [add_zero, hF0, add_zero] at h0; linarith
    linarith [hm t]
  let Lmap : ℝ →L[ℝ] ℝ := ({ toFun := F, map_zero' := hF0, map_add' := hFadd } : ℝ →+ ℝ)
    |>.toRealLinearMap F.continuous
  have hFmul (t : ℝ) : F t = F 1 * t := by
    have ht := Lmap.map_smul t 1; change F (t • (1 : ℝ)) = t • F 1 at ht
    simpa [smul_eq_mul, mul_comm] using ht
  refine ⟨F 1, PontryaginDual.ext fun x ↦ by
    rw [PontryaginDual.realExpChar_apply, ← hFmul, hFlift, ofAdd_toAdd], fun ω hω ↦ ?_⟩
  have hexp (t : ℝ) : Circle.exp (ω * t) = Circle.exp (F 1 * t) := by
    rw [← hFmul, hFlift, hω, PontryaginDual.realExpChar_apply, toAdd_ofAdd]
  obtain ⟨m, hm⟩ := Circle.exists_int_forall_eq_add_of_exp_eq
    (show Continuous fun t ↦ ω * t from continuous_const.mul continuous_id)
    (show Continuous fun t ↦ F 1 * t from continuous_const.mul continuous_id) hexp
  have hm0 : (m : ℝ) * (2 * Real.pi) = 0 := by
    have h0 := hm 0; rw [mul_zero, mul_zero, zero_add] at h0; exact h0.symm
  linarith [hm 1]
private noncomputable def realPontryaginEquiv :
    Multiplicative ℝ ≃ₜ* PontryaginDual (Multiplicative ℝ) := by
  let fwd : Multiplicative ℝ →* PontryaginDual (Multiplicative ℝ) :=
    { toFun := fun ω ↦ PontryaginDual.realExpChar (Multiplicative.toAdd ω)
      map_one' := PontryaginDual.ext fun x ↦ by simp
      map_mul' := fun ω₁ ω₂ ↦ PontryaginDual.ext fun x ↦ by
        simp [toAdd_mul, add_mul, Circle.exp_add] }
  let e : Multiplicative ℝ ≃* PontryaginDual (Multiplicative ℝ) := { fwd with
    invFun := fun χ ↦ Multiplicative.ofAdd (existsUnique_realExpChar χ).choose
    left_inv := fun ω ↦ congrArg Multiplicative.ofAdd
      ((existsUnique_realExpChar (fwd ω)).choose_spec.2 _ rfl).symm
    right_inv := fun χ ↦ ((existsUnique_realExpChar χ).choose_spec.1).symm }
  refine { e with continuous_toFun := ?_, continuous_invFun := ?_ }
  · exact ContinuousMonoidHom.continuous_of_continuous_uncurry _ (Circle.exp.continuous.comp
      ((continuous_toAdd.comp continuous_fst).mul (continuous_toAdd.comp continuous_snd)))
  · refine continuous_of_continuousAt_one e.symm.toMonoidHom ?_
    let K : Set (Multiplicative ℝ) := Multiplicative.ofAdd '' Set.Icc (0 : ℝ) 1
    have hU : PontryaginDual.compactBall 1 K 1 ∈ 𝓝 (1 : PontryaginDual (Multiplicative ℝ)) :=
      (PontryaginDual.isOpen_compactBall 1 (isCompact_Icc.image continuous_ofAdd) 1).mem_nhds
        (PontryaginDual.self_mem_compactBall 1 K one_pos)
    let ev : PontryaginDual (Multiplicative ℝ) → ℂ := fun χ ↦ (χ (Multiplicative.ofAdd 1) : ℂ)
    have heq : (⇑e.symm : PontryaginDual (Multiplicative ℝ) → Multiplicative ℝ) =ᶠ[𝓝 1]
        fun χ ↦ Multiplicative.ofAdd (Complex.arg (ev χ)) := by
      filter_upwards [hU] with χ hχ
      set ω : ℝ := (existsUnique_realExpChar χ).choose
      have hω := (existsUnique_realExpChar χ).choose_spec.1
      have habs : |ω| < Real.pi := by
        by_contra! hge; have hpos : 0 < |ω| := Real.pi_pos.trans_le hge
        let s : ℝ := Real.pi / |ω|
        have hlt := hχ (Multiplicative.ofAdd s)
          ⟨s, ⟨div_nonneg Real.pi_pos.le hpos.le, (div_le_one hpos).mpr hge⟩, rfl⟩
        rw [hω, PontryaginDual.realExpChar_apply, toAdd_ofAdd] at hlt
        have hexp_neg : (Circle.exp (ω * s) : ℂ) = -1 := by
          rcases le_or_gt 0 ω with hnonneg | hneg
          · have hmul : ω * s = Real.pi := by
              dsimp [s]; rw [abs_of_nonneg hnonneg] at hpos ⊢; exact mul_div_cancel₀ _ hpos.ne'
            rw [hmul, Circle.coe_exp, Complex.exp_pi_mul_I]
          · have hmul : ω * s = -Real.pi := by
              dsimp [s]; rw [abs_of_neg hneg]; field_simp [ne_of_lt hneg]
            rw [hmul, Circle.exp_neg, Circle.coe_inv, Circle.coe_exp, Complex.exp_pi_mul_I]
            norm_num
        rw [hexp_neg] at hlt; norm_num at hlt
      change Multiplicative.ofAdd ω = _; congr 1; dsimp [ev]
      rw [hω, PontryaginDual.realExpChar_apply, toAdd_ofAdd, mul_one, Circle.coe_exp,
        Complex.exp_mul_I,
        Complex.arg_cos_add_sin_mul_I ⟨(abs_lt.mp habs).1, (abs_lt.mp habs).2.le⟩]
    have hev : ContinuousAt ev 1 := (continuous_subtype_val.comp
      (continuous_eval_const (F := Multiplicative ℝ →ₜ* Circle)
        (Multiplicative.ofAdd 1))).continuousAt
    have h1 : ev 1 ∈ Complex.slitPlane := by simp [ev, Complex.one_mem_slitPlane]
    exact (continuous_ofAdd.continuousAt.comp ((Complex.continuousAt_arg h1).comp hev)).congr
      heq.symm
/-- Continuous character `x ↦ exp(i ⟪x, ω⟫)` on `EuclideanMult d`. -/
noncomputable def euclideanDualChar (d : ℕ) (ω : EuclideanMult d) :
    PontryaginDual (EuclideanMult d) where
  toFun x := Circle.exp (inner ℝ (Multiplicative.toAdd x) (Multiplicative.toAdd ω))
  map_one' := by simp
  map_mul' x y := by simp [toAdd_mul, inner_add_left, Circle.exp_add]
  continuous_toFun := Circle.exp.continuous.comp (continuous_toAdd.inner continuous_const)
/-- Pointwise evaluation of `euclideanDualChar`. -/
@[simp] theorem euclideanDualChar_apply (d : ℕ) (ω x : EuclideanMult d) :
    euclideanDualChar d ω x =
      Circle.exp (inner ℝ (Multiplicative.toAdd x) (Multiplicative.toAdd ω)) := by rfl
private lemma euclideanDualChar_zpow_coe (d : ℕ) (ω x : EuclideanSpace ℝ (Fin d)) (r : ℤ) :
    (euclideanDualChar d (Multiplicative.ofAdd ω) (Multiplicative.ofAdd x) : ℂ) ^ r =
      Complex.exp (Complex.I * r * inner ℝ x ω) := by
  simp only [euclideanDualChar_apply, toAdd_ofAdd]
  rw [← Circle.coe_zpow, ← Circle.exp_intCast_mul, Circle.coe_exp]; congr 1; push_cast; ring
/-- Topological group isomorphism `EuclideanMult d ≃ₜ* PontryaginDual (EuclideanMult d)`. -/
noncomputable def euclideanPontryaginEquiv (d : ℕ) :
    EuclideanMult d ≃ₜ* PontryaginDual (EuclideanMult d) := by
  let ι : Fin d → (Multiplicative ℝ →ₜ* EuclideanMult d) := fun j ↦
    { toFun := fun s ↦ Multiplicative.ofAdd (Multiplicative.toAdd s • EuclideanSpace.single j 1)
      map_one' := by simp, map_mul' := fun a b ↦ by simp [toAdd_mul, add_smul, ofAdd_add]
      continuous_toFun := continuous_ofAdd.comp (continuous_toAdd.smul continuous_const) }
  let invMap : PontryaginDual (EuclideanMult d) → EuclideanMult d := fun χ ↦
    Multiplicative.ofAdd ((EuclideanSpace.equiv (Fin d) ℝ).symm fun j ↦
      Multiplicative.toAdd (realPontryaginEquiv.symm (PontryaginDual.map (ι j) χ)))
  refine
    { toFun := euclideanDualChar d, invFun := invMap
      left_inv := fun ω ↦ ?_, right_inv := fun χ ↦ PontryaginDual.ext fun x ↦ ?_
      map_mul' := fun ω₁ ω₂ ↦ PontryaginDual.ext fun x ↦ by
        simp [euclideanDualChar_apply, toAdd_mul, inner_add_right, Circle.exp_add]
      continuous_toFun := ContinuousMonoidHom.continuous_of_continuous_uncurry _
        (Circle.exp.continuous.comp
          ((continuous_toAdd.comp continuous_snd).inner (continuous_toAdd.comp continuous_fst)))
      continuous_invFun := continuous_ofAdd.comp ((EuclideanSpace.equiv (Fin d) ℝ).symm.continuous
        |>.comp (continuous_pi fun j ↦ continuous_toAdd.comp
          (realPontryaginEquiv.symm.continuous.comp (PontryaginDual.map (ι j)).continuous))) }
  · have hcoord : ∀ j : Fin d, PontryaginDual.map (ι j) (euclideanDualChar d ω) =
        realPontryaginEquiv (Multiplicative.ofAdd (Multiplicative.toAdd ω j)) := fun j ↦
      PontryaginDual.ext fun s ↦ by
        change Circle.exp (inner ℝ (Multiplicative.toAdd s • EuclideanSpace.single j 1)
          (Multiplicative.toAdd ω)) = Circle.exp (Multiplicative.toAdd ω j * Multiplicative.toAdd s)
        rw [inner_smul_left, EuclideanSpace.inner_single_left]; simp [mul_comm]
    dsimp [invMap]; simp_rw [hcoord, ContinuousMulEquiv.symm_apply_apply, toAdd_ofAdd]
    exact congrArg Multiplicative.ofAdd
      ((EuclideanSpace.equiv (Fin d) ℝ).symm_apply_apply (Multiplicative.toAdd ω))
  · have hxsum : x = ∏ j : Fin d, ι j (Multiplicative.ofAdd (Multiplicative.toAdd x j)) := by
      apply Multiplicative.toAdd.injective; apply ext_inner_right ℝ; intro w; rw [toAdd_prod]
      have hsum : (∑ j : Fin d, Multiplicative.toAdd
          (ι j (Multiplicative.ofAdd (Multiplicative.toAdd x j)))) =
          ∑ j : Fin d, Multiplicative.toAdd x j • EuclideanSpace.single j (1 : ℝ) :=
        Finset.sum_congr rfl fun j _ ↦ by
          change Multiplicative.toAdd (Multiplicative.ofAdd _) = _; simp
      rw [hsum, sum_inner, PiLp.inner_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_smul_left, EuclideanSpace.inner_single_left]; simp [mul_comm]
    have hval : ∀ j : Fin d, χ (ι j (Multiplicative.ofAdd (Multiplicative.toAdd x j))) =
        Circle.exp (Multiplicative.toAdd (realPontryaginEquiv.symm (PontryaginDual.map (ι j) χ)) *
          Multiplicative.toAdd x j) := fun j ↦
      (DFunLike.congr_fun (realPontryaginEquiv.apply_symm_apply (PontryaginDual.map (ι j) χ))
        (Multiplicative.ofAdd (Multiplicative.toAdd x j))).symm
    conv_rhs => rw [hxsum]
    rw [map_prod]; simp_rw [hval, ← circle_exp_sum]; rw [euclideanDualChar_apply]; congr 1
/-- Evaluation of `euclideanPontryaginEquiv`. -/
@[simp] theorem euclideanPontryaginEquiv_apply (d : ℕ) (ω : EuclideanMult d) :
    euclideanPontryaginEquiv d ω = euclideanDualChar d ω := by rfl
/-- Standard Lebesgue Haar measure on `EuclideanMult d`. -/
noncomputable def euclideanHaar (d : ℕ) : Measure (EuclideanMult d) :=
  (volume : Measure (EuclideanSpace ℝ (Fin d)))
/-- `euclideanHaar d` is a left Haar measure on `EuclideanMult d`. -/
instance instIsHaarMeasureEuclideanHaar (d : ℕ) : (euclideanHaar d).IsHaarMeasure :=
  TauCeti.instIsHaarMeasureMultiplicative (volume : Measure (EuclideanSpace ℝ (Fin d)))
private lemma integral_euclideanHaar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : ℕ) (g : EuclideanMult d → E) :
    ∫ x, g x ∂(euclideanHaar d) = ∫ x : EuclideanSpace ℝ (Fin d), g (Multiplicative.ofAdd x) := rfl
/-- Plancherel-dual Lebesgue Haar measure on `PontryaginDual (EuclideanMult d)`. -/
noncomputable def euclideanDualHaar (d : ℕ) [MeasurableSpace (PontryaginDual (EuclideanMult d))] :
    Measure (PontryaginDual (EuclideanMult d)) :=
  Measure.map (euclideanPontryaginEquiv d) (euclideanHaar d)
/-- `euclideanDualHaar d` is a left Haar measure on `PontryaginDual (EuclideanMult d)`. -/
instance instIsHaarMeasureEuclideanDualHaar (d : ℕ)
    [MeasurableSpace (PontryaginDual (EuclideanMult d))]
    [BorelSpace (PontryaginDual (EuclideanMult d))] : (euclideanDualHaar d).IsHaarMeasure :=
  ContinuousMulEquiv.isHaarMeasure_map (euclideanHaar d) (euclideanPontryaginEquiv d)
private lemma integral_euclideanDualHaar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : ℕ) [MeasurableSpace (PontryaginDual (EuclideanMult d))]
    [BorelSpace (PontryaginDual (EuclideanMult d))] (g : PontryaginDual (EuclideanMult d) → E) :
    ∫ ω, g ω ∂(euclideanDualHaar d) =
      ∫ ω : EuclideanSpace ℝ (Fin d), g (euclideanDualChar d (Multiplicative.ofAdd ω)) :=
  integral_map_mulEquiv' (euclideanPontryaginEquiv d) (euclideanHaar d) g
/-- Continuous character `k ↦ ∏ j, w j ^ (k j)` on `IntLatticeMult d` for `w : Fin d → Circle`. -/
noncomputable def torusDualChar (d : ℕ) (w : Fin d → Circle) :
    PontryaginDual (IntLatticeMult d) where
  toFun k := ∏ j : Fin d, w j ^ (Multiplicative.toAdd k j)
  map_one' := by simp
  map_mul' k₁ k₂ := by simp [toAdd_mul, zpow_add, Finset.prod_mul_distrib]
  continuous_toFun := continuous_of_discreteTopology
/-- Pointwise evaluation of `torusDualChar`. -/
@[simp] theorem torusDualChar_apply (d : ℕ) (w : Fin d → Circle) (k : IntLatticeMult d) :
    torusDualChar d w k = ∏ j : Fin d, w j ^ (Multiplicative.toAdd k j) := by rfl
/-- Topological group isomorphism `(Fin d → Circle) ≃ₜ* PontryaginDual (IntLatticeMult d)`. -/
noncomputable def torusPontryaginEquiv (d : ℕ) :
    (Fin d → Circle) ≃ₜ* PontryaginDual (IntLatticeMult d) where
  toFun := torusDualChar d
  invFun χ j := χ (Multiplicative.ofAdd (Pi.single j 1))
  left_inv w := funext fun j ↦ by
    dsimp only; rw [torusDualChar_apply, toAdd_ofAdd, Finset.prod_eq_single j]
    · simp
    · intro i _ hij; simp [Pi.single_eq_of_ne hij]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  right_inv χ := PontryaginDual.ext fun k ↦ by
    have hk : k = ∏ j : Fin d,
        (Multiplicative.ofAdd (Pi.single j (1 : ℤ))) ^ (Multiplicative.toAdd k j) := by
      apply Multiplicative.toAdd.injective; rw [toAdd_prod]; ext i; simp [Pi.single_apply]
    conv_rhs => rw [hk]
    rw [map_prod, torusDualChar_apply]; exact Finset.prod_congr rfl fun j _ ↦ (map_zpow χ _ _).symm
  map_mul' w₁ w₂ := PontryaginDual.ext fun k ↦ by
    simp [torusDualChar_apply, mul_zpow, Finset.prod_mul_distrib]
  continuous_toFun := ContinuousMonoidHom.continuous_of_continuous_uncurry _ <|
    continuous_prod_of_discrete_right.mpr fun k ↦ continuous_finset_prod_loc Finset.univ fun j _ ↦
      (continuous_zpow (Multiplicative.toAdd k j)).comp (continuous_apply j)
  continuous_invFun := continuous_pi fun j ↦
    continuous_eval_const (F := IntLatticeMult d →ₜ* Circle) (Multiplicative.ofAdd (Pi.single j 1))
/-- Evaluation of `torusPontryaginEquiv`. -/
@[simp] theorem torusPontryaginEquiv_apply (d : ℕ) (w : Fin d → Circle) :
    torusPontryaginEquiv d w = torusDualChar d w := by rfl
/-- Counting Haar measure on `IntLatticeMult d`. -/
noncomputable def intPowHaar (d : ℕ) : Measure (IntLatticeMult d) := Measure.count
/-- `intPowHaar d` is a left Haar measure on `IntLatticeMult d`. -/
instance instIsHaarMeasureIntPowHaar (d : ℕ) : (intPowHaar d).IsHaarMeasure :=
  Measure.count_isHaarMeasure
/-- Normalized product Haar measure on the `d`-torus `Fin d → Circle`. -/
noncomputable def torusHaar (d : ℕ) : Measure (Fin d → Circle) := Measure.pi fun _ ↦ circleHaar
/-- `torusHaar d` is a left Haar measure on `Fin d → Circle`. -/
instance instIsHaarMeasureTorusHaar (d : ℕ) : (torusHaar d).IsHaarMeasure :=
  Measure.pi.isHaarMeasure _
/-- Normalized Haar measure on `PontryaginDual (IntLatticeMult d)` from `torusHaar d`. -/
noncomputable def torusDualHaar (d : ℕ) [MeasurableSpace (PontryaginDual (IntLatticeMult d))] :
    Measure (PontryaginDual (IntLatticeMult d)) :=
  Measure.map (torusPontryaginEquiv d) (torusHaar d)
/-- `torusDualHaar d` is a left Haar measure on `PontryaginDual (IntLatticeMult d)`. -/
instance instIsHaarMeasureTorusDualHaar (d : ℕ)
    [MeasurableSpace (PontryaginDual (IntLatticeMult d))]
    [BorelSpace (PontryaginDual (IntLatticeMult d))] : (torusDualHaar d).IsHaarMeasure :=
  ContinuousMulEquiv.isHaarMeasure_map (torusHaar d) (torusPontryaginEquiv d)
private lemma integral_torusDualHaar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : ℕ) [MeasurableSpace (PontryaginDual (IntLatticeMult d))]
    [BorelSpace (PontryaginDual (IntLatticeMult d))] (g : PontryaginDual (IntLatticeMult d) → E) :
    ∫ ω, g ω ∂(torusDualHaar d) = ∫ w : Fin d → Circle, g (torusDualChar d w) ∂(torusHaar d) :=
  integral_map_mulEquiv' (torusPontryaginEquiv d) (torusHaar d) g
/-- Continuous character `m ↦ exp(2πi m ℓ / M)` on `ZModMult M` for `ℓ : ZModMult M`. -/
noncomputable def zmodDualChar (M : ℕ) [NeZero M] (ℓ : ZModMult M) :
    PontryaginDual (ZModMult M) where
  toFun m := ZMod.toCircle (Multiplicative.toAdd m * Multiplicative.toAdd ℓ)
  map_one' := by simp
  map_mul' m₁ m₂ := by simp [toAdd_mul, add_mul, AddChar.map_add_eq_mul]
  continuous_toFun := continuous_of_discreteTopology
/-- Pointwise evaluation of `zmodDualChar`. -/
@[simp] theorem zmodDualChar_apply (M : ℕ) [NeZero M] (ℓ m : ZModMult M) :
    zmodDualChar M ℓ m = ZMod.toCircle (Multiplicative.toAdd m * Multiplicative.toAdd ℓ) := by rfl
private lemma zmodDualChar_zpow_coe (M : ℕ) [NeZero M] (ℓ m : ZMod M) (r : ℤ) :
    (zmodDualChar M (Multiplicative.ofAdd ℓ) (Multiplicative.ofAdd m) : ℂ) ^ r =
      Complex.exp (2 * Real.pi * Complex.I * r * (m.val : ℂ) * (ℓ.val : ℂ) / M) := by
  simp only [zmodDualChar_apply, toAdd_ofAdd, ← Circle.coe_zpow, ← AddChar.map_zsmul_eq_zpow]
  have hcast : r • (m * ℓ) = ((r * (m.val : ℤ) * (ℓ.val : ℤ) : ℤ) : ZMod M) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val m, ← ZMod.natCast_zmod_val ℓ]
    push_cast; ring
  rw [hcast, ZMod.toCircle_intCast]; congr 1; push_cast; ring
private lemma zmodDualChar_nat_zpow_coe (M : ℕ) [NeZero M] (ℓ' : ℕ) (x : ZMod M) (r : ℤ) :
    (zmodDualChar M (Multiplicative.ofAdd (ℓ' : ZMod M)) (Multiplicative.ofAdd x) : ℂ) ^ r =
      Complex.exp (2 * Real.pi * Complex.I * r * (x.val : ℂ) * (ℓ' : ℂ) / M) := by
  simp only [zmodDualChar_apply, toAdd_ofAdd, ← Circle.coe_zpow, ← AddChar.map_zsmul_eq_zpow]
  have hc : r • (x * (ℓ' : ZMod M)) = ((r * (x.val : ℤ) * (ℓ' : ℤ) : ℤ) : ZMod M) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    push_cast; ring
  rw [hc, ZMod.toCircle_intCast]; congr 1; push_cast; ring
private lemma t1Space_pontryaginDual_zmod (M : ℕ) : T1Space (PontryaginDual (ZModMult M)) :=
  ⟨fun χ₀ ↦ by
    have heq : ({χ₀} : Set (PontryaginDual (ZModMult M))) =
        ⋂ m : ZModMult M, (fun χ ↦ χ m) ⁻¹' {χ₀ m} := by ext χ; simp [DFunLike.ext_iff]
    exact heq ▸ isClosed_iInter fun m ↦ isClosed_singleton.preimage
      (continuous_eval_const (F := ZModMult M →ₜ* Circle) m)⟩
/-- Topological group isomorphism `ZModMult M ≃ₜ* PontryaginDual (ZModMult M)`. -/
noncomputable def zmodPontryaginEquiv (M : ℕ) [NeZero M] :
    ZModMult M ≃ₜ* PontryaginDual (ZModMult M) := by
  let toAddChar : PontryaginDual (ZModMult M) → AddChar (ZMod M) ℂ := fun χ ↦
    { toFun := fun m ↦ (χ (Multiplicative.ofAdd m) : ℂ), map_zero_eq_one' := by simp
      map_add_eq_mul' := fun a b ↦ by rw [ofAdd_add, map_mul, Circle.coe_mul] }
  let invMap : PontryaginDual (ZModMult M) → ZModMult M := fun χ ↦
    Multiplicative.ofAdd ((ZMod.stdAddCharEquiv M).symm (toAddChar χ))
  have hleft : LeftInverse invMap (zmodDualChar M) := fun ℓ ↦ by
    have hψ : toAddChar (zmodDualChar M ℓ) = ZMod.stdAddCharEquiv M (Multiplicative.toAdd ℓ) := by
      ext m; change ((ZMod.toCircle (m * Multiplicative.toAdd ℓ) : Circle) : ℂ) = _
      rw [← ZMod.stdAddChar_apply, ← ZMod.stdAddCharHom_apply, ← ZMod.stdAddCharEquiv_apply]
    dsimp [invMap]; rw [hψ, AddEquiv.symm_apply_apply, ofAdd_toAdd]
  have hright : RightInverse invMap (zmodDualChar M) := fun χ ↦
    PontryaginDual.ext fun m ↦ Subtype.ext <| by
      rw [zmodDualChar_apply, ← ZMod.stdAddChar_apply, ← ZMod.stdAddCharHom_apply,
        ← ZMod.stdAddCharEquiv_apply]
      dsimp only [invMap]; rw [toAdd_ofAdd, AddEquiv.apply_symm_apply]
      change (χ (Multiplicative.ofAdd (Multiplicative.toAdd m)) : ℂ) = (χ m : ℂ); rw [ofAdd_toAdd]
  have _ : T1Space (PontryaginDual (ZModMult M)) := t1Space_pontryaginDual_zmod M
  have _ : Finite (PontryaginDual (ZModMult M)) :=
    Finite.of_surjective (zmodDualChar M) hright.surjective
  have _ : DiscreteTopology (PontryaginDual (ZModMult M)) := inferInstance
  exact
    { toFun := zmodDualChar M, invFun := invMap, left_inv := hleft, right_inv := hright
      map_mul' := fun ℓ₁ ℓ₂ ↦ PontryaginDual.ext fun m ↦ by
        simp [zmodDualChar_apply, toAdd_mul, mul_add, AddChar.map_add_eq_mul]
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
/-- Evaluation of `zmodPontryaginEquiv`. -/
@[simp] theorem zmodPontryaginEquiv_apply (M : ℕ) [NeZero M] (ℓ : ZModMult M) :
    zmodPontryaginEquiv M ℓ = zmodDualChar M ℓ := by rfl
/-- Counting Haar measure on `ZModMult M`. -/
noncomputable def zmodHaar (M : ℕ) : Measure (ZModMult M) := Measure.count
/-- `zmodHaar M` is a left Haar measure on `ZModMult M`. -/
instance instIsHaarMeasureZModHaar (M : ℕ) : (zmodHaar M).IsHaarMeasure :=
  Measure.count_isHaarMeasure
/-- Counting Haar measure on `PontryaginDual (ZModMult M)` transported from `zmodHaar M`. -/
noncomputable def zmodDualHaar (M : ℕ) [NeZero M]
    [MeasurableSpace (PontryaginDual (ZModMult M))] : Measure (PontryaginDual (ZModMult M)) :=
  Measure.map (zmodPontryaginEquiv M) (zmodHaar M)
/-- `zmodDualHaar M` is a left Haar measure on `PontryaginDual (ZModMult M)`. -/
instance instIsHaarMeasureZModDualHaar (M : ℕ) [NeZero M]
    [MeasurableSpace (PontryaginDual (ZModMult M))] [BorelSpace (PontryaginDual (ZModMult M))] :
    (zmodDualHaar M).IsHaarMeasure :=
  ContinuousMulEquiv.isHaarMeasure_map (zmodHaar M) (zmodPontryaginEquiv M)
private lemma integral_zmodHaar (M : ℕ) [NeZero M] (g : ZModMult M → ℂ) :
    ∫ m, g m ∂(zmodHaar M) = ∑ m ∈ Finset.range M, g (Multiplicative.ofAdd (m : ZMod M)) := by
  have _ : MeasurableSingletonClass (ZModMult M) :=
    ⟨fun x ↦ (isOpen_discrete ({x} : Set (ZModMult M))).measurableSet⟩
  change ∫ m, g m ∂Measure.count = _
  rw [MeasureTheory.integral_count, ← Multiplicative.ofAdd.sum_comp, sum_zmod_eq_sum_range M]
private lemma integral_zmodDualHaar (M : ℕ) [NeZero M]
    [MeasurableSpace (PontryaginDual (ZModMult M))] [BorelSpace (PontryaginDual (ZModMult M))]
    (g : PontryaginDual (ZModMult M) → ℂ) :
    ∫ ω, g ω ∂(zmodDualHaar M) =
      ∑ ℓ ∈ Finset.range M, g (zmodDualChar M (Multiplicative.ofAdd (ℓ : ZMod M))) := by
  rw [zmodDualHaar, integral_map_mulEquiv']; exact integral_zmodHaar M _
private lemma compactSpace_weylHeisenberg_zmod (M : ℕ) [NeZero M] :
    CompactSpace (WeylHeisenberg (ZModMult M)) := by
  have _ : Finite (PontryaginDual (ZModMult M)) :=
    Finite.of_surjective (zmodPontryaginEquiv M) (zmodPontryaginEquiv M).surjective
  have _ : CompactSpace (PontryaginDual (ZModMult M)) := Finite.compactSpace
  have hrange : Set.range (fun p : (PontryaginDual (ZModMult M) × Circle) × ZModMult M ↦
      (⟨p.1, p.2⟩ : WeylHeisenberg (ZModMult M))) = Set.univ := by
    ext ⟨k, x⟩; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨(k, x), rfl⟩⟩
  exact isCompact_univ_iff.mp (hrange ▸ isCompact_range
    (SemidirectProduct.continuous_mk continuous_fst continuous_snd))
end ConcretePontryaginDuals

section EuclideanExamples
variable (d : ℕ) [MeasurableSpace (PontryaginDual (EuclideanMult d))]
  [BorelSpace (PontryaginDual (EuclideanMult d))]
  [MeasurableSpace (WeylHeisenberg (EuclideanMult d))]
  [BorelSpace (WeylHeisenberg (EuclideanMult d))]
/-- Covariant convolution on `WeylHeisenberg (EuclideanMult d)` for `N = 𝕋` (Example 1). -/
theorem example_weylHeisenberg_T_euclidean (n : ℤ) (f : C_c(WeylHeisenberg (EuclideanMult d), ℂ))
    (ψ : CovariantSpace (WeylHeisenberg (EuclideanMult d)) (weylHeisenbergCenter (EuclideanMult d))
      (weylHeisenbergCenterChar (EuclideanMult d) n))
    (x ω : EuclideanSpace ℝ (Fin d)) (z : Circle) :
    ∫ g : WeylHeisenberg (EuclideanMult d),
        f g * ψ (g⁻¹ * ⟨⟨euclideanDualChar d (Multiplicative.ofAdd ω), z⟩, Multiplicative.ofAdd x⟩)
          ∂(semidirectHaar (weylHeisenbergAction _) (dualCircleHaar _ (euclideanDualHaar d))
            (euclideanHaar d)) = ((z : ℂ) ^ n / (2 * Real.pi)) * ∫ x' : EuclideanSpace ℝ (Fin d),
        ∫ ω' : EuclideanSpace ℝ (Fin d), (∫ α in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (Complex.I * n * inner ℝ (ω' - ω) x') * Complex.exp (-Complex.I * n * α) *
            f ⟨⟨euclideanDualChar d (Multiplicative.ofAdd ω'), Circle.exp α⟩,
              Multiplicative.ofAdd x'⟩ *
            ψ ⟨⟨euclideanDualChar d (Multiplicative.ofAdd (ω - ω')), 1⟩,
              Multiplicative.ofAdd (x - x')⟩) := by
  rw [eq_f_conv_psi_T _ (euclideanDualHaar d) (euclideanHaar d) n f ψ
    (Multiplicative.ofAdd x) (euclideanDualChar d (Multiplicative.ofAdd ω)) z,
    integral_euclideanHaar]
  congr 1; refine integral_congr_ae (ae_of_all _ fun x' ↦ ?_); beta_reduce
  rw [integral_euclideanDualHaar]
  refine integral_congr_ae (ae_of_all _ fun ω' ↦ intervalIntegral.integral_congr fun α _ ↦ ?_)
  have hchar : (euclideanDualChar d (Multiplicative.ofAdd ω) (Multiplicative.ofAdd x') : ℂ) ^ (-n) *
      (euclideanDualChar d (Multiplicative.ofAdd ω') (Multiplicative.ofAdd x') : ℂ) ^ n =
      Complex.exp (Complex.I * n * inner ℝ (ω' - ω) x') := by
    rw [euclideanDualChar_zpow_coe, euclideanDualChar_zpow_coe, ← Complex.exp_add]
    congr 1; rw [inner_sub_left, real_inner_comm ω' x', real_inner_comm ω x']; push_cast; ring
  have hmul : euclideanDualChar d (Multiplicative.ofAdd ω) *
      (euclideanDualChar d (Multiplicative.ofAdd ω'))⁻¹ =
      euclideanDualChar d (Multiplicative.ofAdd (ω - ω')) := by
    rw [← euclideanPontryaginEquiv_apply, ← euclideanPontryaginEquiv_apply, ← map_inv, ← map_mul,
      euclideanPontryaginEquiv_apply, ← ofAdd_neg, ← ofAdd_add, ← sub_eq_add_neg]
  have hdiv : (Multiplicative.ofAdd x : EuclideanMult d) / Multiplicative.ofAdd x' =
      Multiplicative.ofAdd (x - x') := rfl
  rw [hchar, hmul, hdiv]
/-- Covariant convolution on `WeylHeisenberg (EuclideanMult d)` for `N = L̂ × 𝕋` (Example 4). -/
theorem example_weylHeisenberg_LT_euclidean (y : EuclideanSpace ℝ (Fin d)) (n : ℤ)
    (f : C_c(WeylHeisenberg (EuclideanMult d), ℂ))
    (ψ : CovariantSpace (WeylHeisenberg (EuclideanMult d))
      (semidirectNormalSubgroup (weylHeisenbergAction (EuclideanMult d)) ⊤)
      (weylHeisenbergFullChar (EuclideanMult d) (Multiplicative.ofAdd y) n))
    (x ω : EuclideanSpace ℝ (Fin d)) (z : Circle) :
    ∫ g : WeylHeisenberg (EuclideanMult d),
        f g * ψ (g⁻¹ * ⟨⟨euclideanDualChar d (Multiplicative.ofAdd ω), z⟩, Multiplicative.ofAdd x⟩)
          ∂(semidirectHaar (weylHeisenbergAction _) (dualCircleHaar _ (euclideanDualHaar d))
            (euclideanHaar d)) = ((z : ℂ) ^ n * Complex.exp (Complex.I * inner ℝ y ω) /
          (2 * Real.pi * Complex.exp (Complex.I * n * inner ℝ x ω))) *
        ∫ x' : EuclideanSpace ℝ (Fin d), ∫ ω' : EuclideanSpace ℝ (Fin d),
          (∫ α in (0 : ℝ)..(2 * Real.pi),
            f ⟨⟨euclideanDualChar d (Multiplicative.ofAdd ω'), Circle.exp α⟩,
              Multiplicative.ofAdd x'⟩ * ψ ⟨⟨euclideanDualChar d (Multiplicative.ofAdd 0), 1⟩,
              Multiplicative.ofAdd (x - x')⟩ *
              Complex.exp (-Complex.I * inner ℝ ω' (y - (n : ℝ) • x)) *
              Complex.exp (-Complex.I * n * α)) := by
  rw [eq_f_conv_psi_LT _ (euclideanDualHaar d) (euclideanHaar d) (Multiplicative.ofAdd y) n f ψ
    (Multiplicative.ofAdd x) (euclideanDualChar d (Multiplicative.ofAdd ω)) z,
    integral_euclideanHaar]
  have hpre1 : (euclideanDualChar d (Multiplicative.ofAdd ω) (Multiplicative.ofAdd y) : ℂ) =
      Complex.exp (Complex.I * inner ℝ y ω) := by simpa using euclideanDualChar_zpow_coe d ω y 1
  rw [hpre1, euclideanDualChar_zpow_coe d ω x n]; congr 1
  refine integral_congr_ae (ae_of_all _ fun x' ↦ ?_); beta_reduce; rw [integral_euclideanDualHaar]
  refine integral_congr_ae (ae_of_all _ fun ω' ↦ intervalIntegral.integral_congr fun α _ ↦ ?_)
  have hzero : (1 : PontryaginDual (EuclideanMult d)) =
      euclideanDualChar d (Multiplicative.ofAdd 0) := (map_one (euclideanPontryaginEquiv d)).symm
  have hchar : starRingEnd ℂ (euclideanDualChar d (Multiplicative.ofAdd ω')
        (Multiplicative.ofAdd y) : ℂ) *
      (euclideanDualChar d (Multiplicative.ofAdd ω') (Multiplicative.ofAdd x) : ℂ) ^ n =
      Complex.exp (-Complex.I * inner ℝ ω' (y - (n : ℝ) • x)) := by
    rw [← Circle.coe_inv_eq_conj, Circle.coe_inv, ← zpow_neg_one, euclideanDualChar_zpow_coe,
      euclideanDualChar_zpow_coe, ← Complex.exp_add]
    congr 1; rw [inner_sub_right, inner_smul_right, real_inner_comm ω' y, real_inner_comm ω' x]
    push_cast; ring
  have hdiv : (Multiplicative.ofAdd x : EuclideanMult d) / Multiplicative.ofAdd x' =
      Multiplicative.ofAdd (x - x') := rfl
  rw [← hzero, hdiv, mul5_mid, hchar]
end EuclideanExamples

section IntPowExamples
variable (d : ℕ) [MeasurableSpace (PontryaginDual (IntLatticeMult d))]
  [BorelSpace (PontryaginDual (IntLatticeMult d))]
  [MeasurableSpace (WeylHeisenberg (IntLatticeMult d))]
  [BorelSpace (WeylHeisenberg (IntLatticeMult d))]
/-- Covariant convolution on `WeylHeisenberg (IntLatticeMult d)` for `N = 𝕋` (Example 2). -/
theorem example_weylHeisenberg_T_intPow (n : ℤ) (f : C_c(WeylHeisenberg (IntLatticeMult d), ℂ))
    (ψ : CovariantSpace (WeylHeisenberg (IntLatticeMult d))
      (weylHeisenbergCenter (IntLatticeMult d)) (weylHeisenbergCenterChar (IntLatticeMult d) n))
    (k : Fin d → ℤ) (w : Fin d → Circle) (z : Circle) :
    ∫ g : WeylHeisenberg (IntLatticeMult d),
        f g * ψ (g⁻¹ * ⟨⟨torusDualChar d w, z⟩, Multiplicative.ofAdd k⟩)
          ∂(semidirectHaar (weylHeisenbergAction _) (dualCircleHaar _ (torusDualHaar d))
            (intPowHaar d)) =
      ((z : ℂ) ^ n / (2 * Real.pi)) * ∑' k' : Fin d → ℤ, ∫ w' : Fin d → Circle,
        (∫ α in (0 : ℝ)..(2 * Real.pi), (torusDualChar d w (Multiplicative.ofAdd k') : ℂ) ^ (-n) *
          (torusDualChar d w' (Multiplicative.ofAdd k') : ℂ) ^ n *
          Complex.exp (-Complex.I * n * α) *
          f ⟨⟨torusDualChar d w', Circle.exp α⟩, Multiplicative.ofAdd k'⟩ *
          ψ ⟨⟨torusDualChar d (w * w'⁻¹), 1⟩, Multiplicative.ofAdd (k - k')⟩) ∂(torusHaar d) := by
  have _ : Countable (IntLatticeMult d) := Multiplicative.ofAdd.surjective.countable
  rw [eq_f_conv_psi_T _ (torusDualHaar d) (intPowHaar d) n f ψ
    (Multiplicative.ofAdd k) (torusDualChar d w) z]
  congr 1; change ∫ x', _ ∂Measure.count = _
  rw [integral_count_tsum, ← Multiplicative.ofAdd.tsum_eq]; refine tsum_congr fun k' ↦ ?_
  rw [integral_torusDualHaar]
  refine integral_congr_ae (ae_of_all _ fun w' ↦ intervalIntegral.integral_congr fun α _ ↦ ?_)
  have hmul : torusDualChar d w * (torusDualChar d w')⁻¹ = torusDualChar d (w * w'⁻¹) := by
    rw [← torusPontryaginEquiv_apply, ← torusPontryaginEquiv_apply, ← map_inv, ← map_mul,
      torusPontryaginEquiv_apply]
  have hdiv : (Multiplicative.ofAdd k : IntLatticeMult d) / Multiplicative.ofAdd k' =
      Multiplicative.ofAdd (k - k') := rfl
  rw [hmul, hdiv]
/-- Covariant convolution on `WeylHeisenberg (IntLatticeMult d)` for `N = L̂ × 𝕋` (Example 5). -/
theorem example_weylHeisenberg_LT_intPow (m : Fin d → ℤ) (n : ℤ)
    (f : C_c(WeylHeisenberg (IntLatticeMult d), ℂ))
    (ψ : CovariantSpace (WeylHeisenberg (IntLatticeMult d))
      (semidirectNormalSubgroup (weylHeisenbergAction (IntLatticeMult d)) ⊤)
      (weylHeisenbergFullChar (IntLatticeMult d) (Multiplicative.ofAdd m) n))
    (k : Fin d → ℤ) (w : Fin d → Circle) (z : Circle) :
    ∫ g : WeylHeisenberg (IntLatticeMult d),
        f g * ψ (g⁻¹ * ⟨⟨torusDualChar d w, z⟩, Multiplicative.ofAdd k⟩)
          ∂(semidirectHaar (weylHeisenbergAction _) (dualCircleHaar _ (torusDualHaar d))
            (intPowHaar d)) = ((z : ℂ) ^ n * (torusDualChar d w (Multiplicative.ofAdd m) : ℂ) /
          (2 * Real.pi * (torusDualChar d w (Multiplicative.ofAdd k) : ℂ) ^ n)) *
        ∑' k' : Fin d → ℤ, ∫ w' : Fin d → Circle, (∫ α in (0 : ℝ)..(2 * Real.pi),
          f ⟨⟨torusDualChar d w', Circle.exp α⟩, Multiplicative.ofAdd k'⟩ *
            ψ ⟨⟨torusDualChar d 1, 1⟩, Multiplicative.ofAdd (k - k')⟩ *
            starRingEnd ℂ (torusDualChar d w' (Multiplicative.ofAdd m) : ℂ) *
            (torusDualChar d w' (Multiplicative.ofAdd k) : ℂ) ^ n *
            Complex.exp (-Complex.I * n * α)) ∂(torusHaar d) := by
  have _ : Countable (IntLatticeMult d) := Multiplicative.ofAdd.surjective.countable
  rw [eq_f_conv_psi_LT _ (torusDualHaar d) (intPowHaar d) (Multiplicative.ofAdd m) n f ψ
    (Multiplicative.ofAdd k) (torusDualChar d w) z]
  congr 1; change ∫ x', _ ∂Measure.count = _
  rw [integral_count_tsum, ← Multiplicative.ofAdd.tsum_eq]; refine tsum_congr fun k' ↦ ?_
  rw [integral_torusDualHaar]
  refine integral_congr_ae (ae_of_all _ fun w' ↦ intervalIntegral.integral_congr fun α _ ↦ ?_)
  have hone : (1 : PontryaginDual (IntLatticeMult d)) = torusDualChar d 1 :=
    (map_one (torusPontryaginEquiv d)).symm
  have hdiv : (Multiplicative.ofAdd k : IntLatticeMult d) / Multiplicative.ofAdd k' =
      Multiplicative.ofAdd (k - k') := rfl
  rw [← hone, hdiv]
end IntPowExamples

section ZModExamples
variable (M : ℕ) [NeZero M] [MeasurableSpace (PontryaginDual (ZModMult M))]
  [BorelSpace (PontryaginDual (ZModMult M))]
  [MeasurableSpace (WeylHeisenberg (ZModMult M))] [BorelSpace (WeylHeisenberg (ZModMult M))]
/-- Covariant convolution on `WeylHeisenberg (ZModMult M)` for `N = 𝕋` (Example 3). -/
theorem example_weylHeisenberg_T_zmod (n : ℤ) (f : C_c(WeylHeisenberg (ZModMult M), ℂ))
    (ψ : CovariantSpace (WeylHeisenberg (ZModMult M)) (weylHeisenbergCenter (ZModMult M))
      (weylHeisenbergCenterChar (ZModMult M) n)) (m ℓ : ZMod M) (z : Circle) :
    ∫ g : WeylHeisenberg (ZModMult M),
        f g * ψ (g⁻¹ * ⟨⟨zmodDualChar M (Multiplicative.ofAdd ℓ), z⟩, Multiplicative.ofAdd m⟩)
          ∂(semidirectHaar (weylHeisenbergAction _) (dualCircleHaar _ (zmodDualHaar M))
            (zmodHaar M)) =
      ((z : ℂ) ^ n / (2 * Real.pi)) * ∑ m' ∈ Finset.range M, ∑ ℓ' ∈ Finset.range M,
        ∫ α in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (2 * Real.pi * Complex.I * n * ((ℓ' : ℂ) - (ℓ.val : ℂ)) * (m' : ℂ) / M) *
            Complex.exp (-Complex.I * n * α) *
            f ⟨⟨zmodDualChar M (Multiplicative.ofAdd (ℓ' : ZMod M)), Circle.exp α⟩,
              Multiplicative.ofAdd (m' : ZMod M)⟩ *
            ψ ⟨⟨zmodDualChar M (Multiplicative.ofAdd (ℓ - (ℓ' : ZMod M))), 1⟩,
              Multiplicative.ofAdd (m - (m' : ZMod M))⟩ := by
  rw [eq_f_conv_psi_T _ (zmodDualHaar M) (zmodHaar M) n f ψ
    (Multiplicative.ofAdd m) (zmodDualChar M (Multiplicative.ofAdd ℓ)) z, integral_zmodHaar]
  congr 1; refine Finset.sum_congr rfl fun m' _ ↦ ?_; rw [integral_zmodDualHaar]
  refine Finset.sum_congr rfl fun ℓ' _ ↦ intervalIntegral.integral_congr fun α _ ↦ ?_
  have hchar : (zmodDualChar M (Multiplicative.ofAdd ℓ) (Multiplicative.ofAdd (m' : ZMod M)) : ℂ) ^
        (-n) * (zmodDualChar M (Multiplicative.ofAdd (ℓ' : ZMod M))
          (Multiplicative.ofAdd (m' : ZMod M)) : ℂ) ^ n =
      Complex.exp (2 * Real.pi * Complex.I * n * ((ℓ' : ℂ) - (ℓ.val : ℂ)) * (m' : ℂ) / M) := by
    simp only [zmodDualChar_apply, toAdd_ofAdd, ← Circle.coe_zpow, ← Circle.coe_mul,
      ← AddChar.map_zsmul_eq_zpow, ← AddChar.map_add_eq_mul]
    have hcast : (-n) • ((m' : ZMod M) * ℓ) + n • ((m' : ZMod M) * (ℓ' : ZMod M)) =
        ((n * ((ℓ' : ℤ) - (ℓ.val : ℤ)) * (m' : ℤ) : ℤ) : ZMod M) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val ℓ]
      push_cast; ring
    rw [hcast, ZMod.toCircle_intCast]; congr 1; push_cast; ring
  have hmul : zmodDualChar M (Multiplicative.ofAdd ℓ) *
      (zmodDualChar M (Multiplicative.ofAdd (ℓ' : ZMod M)))⁻¹ =
      zmodDualChar M (Multiplicative.ofAdd (ℓ - (ℓ' : ZMod M))) := by
    rw [← zmodPontryaginEquiv_apply, ← zmodPontryaginEquiv_apply, ← map_inv, ← map_mul,
      zmodPontryaginEquiv_apply, ← ofAdd_neg, ← ofAdd_add, ← sub_eq_add_neg]
  have hdiv : (Multiplicative.ofAdd m : ZModMult M) / Multiplicative.ofAdd (m' : ZMod M) =
      Multiplicative.ofAdd (m - (m' : ZMod M)) := rfl
  rw [hchar, hmul, hdiv]
/-- Section-reduced convolution on `WeylHeisenberg (ZModMult M)` for `N = L̂ × 𝕋` (Example 6). -/
theorem example_weylHeisenberg_LT_zmod (k : ZMod M) (n : ℤ)
    (f : C_c(WeylHeisenberg (ZModMult M), ℂ))
    (ψ : CovariantSpace (WeylHeisenberg (ZModMult M))
      (semidirectNormalSubgroup (weylHeisenbergAction (ZModMult M)) ⊤)
      (weylHeisenbergFullChar (ZModMult M) (Multiplicative.ofAdd k) n))
    (m ℓ : ZMod M) (z : Circle) :
    ∫ g : WeylHeisenberg (ZModMult M),
        f g * ψ (g⁻¹ * ⟨⟨zmodDualChar M (Multiplicative.ofAdd ℓ), z⟩, Multiplicative.ofAdd m⟩)
          ∂(semidirectHaar (weylHeisenbergAction _) (dualCircleHaar _ (zmodDualHaar M))
            (zmodHaar M)) =
      ((z : ℂ) ^ n * Complex.exp (2 * Real.pi * Complex.I * (ℓ.val : ℂ) * (k.val : ℂ) / M) /
          (2 * Real.pi *
            Complex.exp (2 * Real.pi * Complex.I * n * (m.val : ℂ) * (ℓ.val : ℂ) / M))) *
        ∑ m' ∈ Finset.range M, ∑ ℓ' ∈ Finset.range M, ∫ α in (0 : ℝ)..(2 * Real.pi),
          f ⟨⟨zmodDualChar M (Multiplicative.ofAdd (ℓ' : ZMod M)), Circle.exp α⟩,
            Multiplicative.ofAdd (m' : ZMod M)⟩ *
            ψ ⟨⟨zmodDualChar M (Multiplicative.ofAdd 0), 1⟩,
              Multiplicative.ofAdd (m - (m' : ZMod M))⟩ *
            Complex.exp (-2 * Real.pi * Complex.I * (ℓ' : ℂ) *
              ((k.val : ℂ) - n * (m.val : ℂ)) / M) * Complex.exp (-Complex.I * n * α) := by
  rw [eq_f_conv_psi_LT _ (zmodDualHaar M) (zmodHaar M) (Multiplicative.ofAdd k) n f ψ
    (Multiplicative.ofAdd m) (zmodDualChar M (Multiplicative.ofAdd ℓ)) z, integral_zmodHaar]
  have hpre1 : (zmodDualChar M (Multiplicative.ofAdd ℓ) (Multiplicative.ofAdd k) : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * (ℓ.val : ℂ) * (k.val : ℂ) / M) := by
    have h1 := zmodDualChar_zpow_coe M ℓ k 1
    rw [zpow_one] at h1; rw [h1]; congr 1; push_cast; ring
  rw [hpre1, zmodDualChar_zpow_coe M ℓ m n]; congr 1
  refine Finset.sum_congr rfl fun m' _ ↦ ?_; rw [integral_zmodDualHaar]
  refine Finset.sum_congr rfl fun ℓ' _ ↦ intervalIntegral.integral_congr fun α _ ↦ ?_
  have hzero : (1 : PontryaginDual (ZModMult M)) = zmodDualChar M (Multiplicative.ofAdd 0) :=
    (map_one (zmodPontryaginEquiv M)).symm
  have hchar : starRingEnd ℂ (zmodDualChar M (Multiplicative.ofAdd (ℓ' : ZMod M))
        (Multiplicative.ofAdd k) : ℂ) *
      (zmodDualChar M (Multiplicative.ofAdd (ℓ' : ZMod M)) (Multiplicative.ofAdd m) : ℂ) ^ n =
      Complex.exp (-2 * Real.pi * Complex.I * (ℓ' : ℂ) * ((k.val : ℂ) - n * (m.val : ℂ)) / M) := by
    rw [← Circle.coe_inv_eq_conj, Circle.coe_inv, ← zpow_neg_one, zmodDualChar_nat_zpow_coe,
      zmodDualChar_nat_zpow_coe, ← Complex.exp_add]; congr 1; push_cast; ring
  have hdiv : (Multiplicative.ofAdd m : ZModMult M) / Multiplicative.ofAdd (m' : ZMod M) =
      Multiplicative.ofAdd (m - (m' : ZMod M)) := rfl
  rw [← hzero, hdiv, mul5_mid, hchar]
/-- Shifted-frequency convolution on `WeylHeisenberg (ZModMult M)` retaining `ψ(m-m', ℓ-ℓ', 1)`. -/
theorem example_weylHeisenberg_LT_zmod_shifted (k : ZMod M) (n : ℤ)
    (f : C_c(WeylHeisenberg (ZModMult M), ℂ))
    (ψ : CovariantSpace (WeylHeisenberg (ZModMult M))
      (semidirectNormalSubgroup (weylHeisenbergAction (ZModMult M)) ⊤)
      (weylHeisenbergFullChar (ZModMult M) (Multiplicative.ofAdd k) n))
    (m ℓ : ZMod M) (z : Circle) :
    ∫ g : WeylHeisenberg (ZModMult M),
        f g * ψ (g⁻¹ * ⟨⟨zmodDualChar M (Multiplicative.ofAdd ℓ), z⟩, Multiplicative.ofAdd m⟩)
          ∂(semidirectHaar (weylHeisenbergAction _) (dualCircleHaar _ (zmodDualHaar M))
            (zmodHaar M)) =
      ((z : ℂ) ^ n / (2 * Real.pi)) * ∑ m' ∈ Finset.range M, ∑ ℓ' ∈ Finset.range M,
        ∫ α in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (2 * Real.pi * Complex.I * n * ((ℓ' : ℂ) - (ℓ.val : ℂ)) * (m' : ℂ) / M) *
            Complex.exp (-Complex.I * n * α) *
            f ⟨⟨zmodDualChar M (Multiplicative.ofAdd (ℓ' : ZMod M)), Circle.exp α⟩,
              Multiplicative.ofAdd (m' : ZMod M)⟩ *
            ψ ⟨⟨zmodDualChar M (Multiplicative.ofAdd (ℓ - (ℓ' : ZMod M))), 1⟩,
              Multiplicative.ofAdd (m - (m' : ZMod M))⟩ := by
  have _ : CompactSpace (WeylHeisenberg (ZModMult M)) := compactSpace_weylHeisenberg_zmod M
  let ψT : CovariantSpace (WeylHeisenberg (ZModMult M)) (weylHeisenbergCenter (ZModMult M))
      (weylHeisenbergCenterChar (ZModMult M) n) :=
    ⟨ψ.toContinuousMap, ⟨Set.univ, isCompact_univ, fun _ hx ↦ False.elim (hx (Set.mem_univ _))⟩,
      fun g s ↦ by
        let sTop : semidirectNormalSubgroup (weylHeisenbergAction (ZModMult M)) ⊤ :=
          ⟨s.1, Subgroup.mem_top _, s.2.2⟩
        have hcov := ψ.isCovariant g sTop
        have hs1 : (s.1 : WeylHeisenberg (ZModMult M)).left.1 = 1 :=
          Subgroup.mem_bot.mp (Subgroup.mem_prod.mp s.2.1).1
        simpa [sTop, weylHeisenbergFullChar_apply, weylHeisenbergCenterChar_apply, hs1] using hcov⟩
  exact example_weylHeisenberg_T_zmod M n f ψT m ℓ z
end ZModExamples

/-- Non-vacuity and errata witness on `WeylHeisenberg (ZModMult 2)`: exhibits `f ∈ C_c` and a
nonzero `ψ ∈ C_{χ_{1, 0}}` with `(f * ψ)(0, 0, 1) = -1` while the literal printed RHS of
`main.tex:636` evaluates to `+1`. -/
theorem counterexample_weylHeisenberg_LT_zmod_literal :
    let _ : MeasurableSpace (PontryaginDual (ZModMult 2)) := borel _
    have _ : BorelSpace (PontryaginDual (ZModMult 2)) := ⟨rfl⟩
    let _ : MeasurableSpace (WeylHeisenberg (ZModMult 2)) := borel _
    have _ : BorelSpace (WeylHeisenberg (ZModMult 2)) := ⟨rfl⟩
    ∃ (f : C_c(WeylHeisenberg (ZModMult 2), ℂ))
      (ψ : CovariantSpace (WeylHeisenberg (ZModMult 2))
        (semidirectNormalSubgroup (weylHeisenbergAction (ZModMult 2)) ⊤)
        (weylHeisenbergFullChar (ZModMult 2) (Multiplicative.ofAdd (1 : ZMod 2)) 0)), ψ ≠ 0 ∧
      ∫ g : WeylHeisenberg (ZModMult 2),
          f g * ψ (g⁻¹ * ⟨⟨zmodDualChar 2 (Multiplicative.ofAdd (0 : ZMod 2)), 1⟩,
            Multiplicative.ofAdd (0 : ZMod 2)⟩)
            ∂(semidirectHaar (weylHeisenbergAction _) (dualCircleHaar _ (zmodDualHaar 2))
              (zmodHaar 2)) = -1 ∧
      (((1 : Circle) : ℂ) ^ (0 : ℤ) *
          Complex.exp (2 * Real.pi * Complex.I * ((0 : ZMod 2).val : ℂ) *
            ((1 : ZMod 2).val : ℂ) / 2) /
          (2 * Real.pi * Complex.exp (2 * Real.pi * Complex.I * (0 : ℤ) *
            ((0 : ZMod 2).val : ℂ) * ((1 : ZMod 2).val : ℂ) / 2))) *
        ∑ m' ∈ Finset.range 2, ∑ ℓ' ∈ Finset.range 2, ∫ α in (0 : ℝ)..(2 * Real.pi),
          f ⟨⟨zmodDualChar 2 (Multiplicative.ofAdd (ℓ' : ZMod 2)), Circle.exp α⟩,
            Multiplicative.ofAdd (m' : ZMod 2)⟩ *
            ψ ⟨⟨zmodDualChar 2 (Multiplicative.ofAdd ((0 : ZMod 2) - (ℓ' : ZMod 2))), 1⟩,
              Multiplicative.ofAdd ((0 : ZMod 2) - (m' : ZMod 2))⟩ *
            Complex.exp (-2 * Real.pi * Complex.I * (ℓ' : ℂ) *
              (((1 : ZMod 2).val : ℂ) - (0 : ℤ) * ((0 : ZMod 2).val : ℂ)) / 2) *
            Complex.exp (-Complex.I * (0 : ℤ) * α) = 1 := by
  classical
  let _ : MeasurableSpace (PontryaginDual (ZModMult 2)) := borel _
  have _ : BorelSpace (PontryaginDual (ZModMult 2)) := ⟨rfl⟩
  let _ : MeasurableSpace (WeylHeisenberg (ZModMult 2)) := borel _
  have _ : BorelSpace (WeylHeisenberg (ZModMult 2)) := ⟨rfl⟩
  have _ : T1Space (PontryaginDual (ZModMult 2)) := t1Space_pontryaginDual_zmod 2
  have _ : Finite (PontryaginDual (ZModMult 2)) :=
    Finite.of_surjective (zmodPontryaginEquiv 2) (zmodPontryaginEquiv 2).surjective
  have _ : DiscreteTopology (PontryaginDual (ZModMult 2)) := inferInstance
  have _ : CompactSpace (WeylHeisenberg (ZModMult 2)) := compactSpace_weylHeisenberg_zmod 2
  let fFun : WeylHeisenberg (ZModMult 2) → ℂ := fun g ↦ if g.right = Multiplicative.ofAdd 0 ∧
    g.left.1 = zmodDualChar 2 (Multiplicative.ofAdd 1) then 1 else 0
  have hfCont : Continuous fFun :=
    (continuous_of_discreteTopology (f := fun p : ZModMult 2 × PontryaginDual (ZModMult 2) ↦
      if p.1 = Multiplicative.ofAdd 0 ∧
        p.2 = zmodDualChar 2 (Multiplicative.ofAdd 1) then (1 : ℂ) else 0)).comp
      (SemidirectProduct.continuous_right.prodMk
        (continuous_fst.comp SemidirectProduct.continuous_left))
  let f : C_c(WeylHeisenberg (ZModMult 2), ℂ) :=
    ⟨⟨fFun, hfCont⟩, HasCompactSupport.of_compactSpace fFun⟩
  let gSec : C_c(ZModMult 2, ℂ) :=
    ⟨⟨fun _ ↦ 1, continuous_const⟩, HasCompactSupport.of_compactSpace _⟩
  let ψ₀ := covariantOfSectionTop (weylHeisenbergAction (ZModMult 2))
    (weylHeisenbergFullFactorChar (ZModMult 2) (Multiplicative.ofAdd 1) 0) gSec
  let ψ : CovariantSpace (WeylHeisenberg (ZModMult 2))
      (semidirectNormalSubgroup (weylHeisenbergAction (ZModMult 2)) ⊤)
      (weylHeisenbergFullChar (ZModMult 2) (Multiplicative.ofAdd 1) 0) :=
    ⟨ψ₀.toContinuousMap, ψ₀.hasCompactQuotientSupport', fun x s ↦ by
      have h := ψ₀.isCovariant x s
      rw [semidirectTopSubgroupChar_apply] at h
      have hfac := weylHeisenbergFullFactorChar_apply (L := ZModMult 2)
        (Multiplicative.ofAdd 1) 0 (s : WeylHeisenberg (ZModMult 2)).left.1
        (s : WeylHeisenberg (ZModMult 2)).left.2
      rw [Prod.mk.eta] at hfac
      rwa [weylHeisenbergFullChar_apply, ← hfac]⟩
  have hψ_ne : ψ ≠ 0 := fun h0 ↦ by
    have hψ₀ : ψ₀ ≠ 0 := covariantOfSectionTop_ne_zero _ _ (by
      intro hg0; have h1 := congrArg (fun φ : C_c(ZModMult 2, ℂ) ↦ φ 1) hg0; simp [gSec] at h1)
    apply hψ₀; ext x
    have hx := congrArg (fun φ : CovariantSpace (WeylHeisenberg (ZModMult 2))
        (semidirectNormalSubgroup (weylHeisenbergAction (ZModMult 2)) ⊤)
        (weylHeisenbergFullChar (ZModMult 2) (Multiplicative.ofAdd 1) 0) ↦ φ x) h0
    simpa [ψ] using hx
  have hchar01 : zmodDualChar 2 1 ≠ zmodDualChar 2 (Multiplicative.ofAdd 1) := fun heq ↦ by
    have h' : (0 : ZMod 2) = 1 :=
      congrArg Multiplicative.toAdd ((zmodPontryaginEquiv 2).injective heq)
    revert h'; decide
  have hf00 (w : Circle) : f ⟨⟨zmodDualChar 2 (Multiplicative.ofAdd ((0 : ℕ) : ZMod 2)), w⟩,
      Multiplicative.ofAdd ((0 : ℕ) : ZMod 2)⟩ = 0 := by simpa [f, fFun] using hchar01
  have hf01 (w : Circle) : f ⟨⟨zmodDualChar 2 (Multiplicative.ofAdd ((1 : ℕ) : ZMod 2)), w⟩,
      Multiplicative.ofAdd ((0 : ℕ) : ZMod 2)⟩ = 1 := by simp [f, fFun]
  have hf1 (ℓ' : ℕ) (w : Circle) : f ⟨⟨zmodDualChar 2 (Multiplicative.ofAdd (ℓ' : ZMod 2)), w⟩,
      Multiplicative.ofAdd ((1 : ℕ) : ZMod 2)⟩ = 0 := by simp [f, fFun]
  have hψ_val1 : ψ ⟨⟨zmodDualChar 2 (Multiplicative.ofAdd ((0 : ZMod 2) - ((1 : ℕ) : ZMod 2))), 1⟩,
      Multiplicative.ofAdd ((0 : ZMod 2) - ((0 : ℕ) : ZMod 2))⟩ = -1 := by
    have hsub : (0 : ZMod 2) - ((1 : ℕ) : ZMod 2) = 1 ∧ (0 : ZMod 2) - ((0 : ℕ) : ZMod 2) = 0 := by
      decide
    rw [hsub.1, hsub.2]
    change ψ₀ ⟨⟨zmodDualChar 2 (Multiplicative.ofAdd 1), 1⟩, Multiplicative.ofAdd 0⟩ = -1
    rw [covariantOfSectionTop_apply]
    dsimp only [SemidirectProduct.left, SemidirectProduct.right]
    rw [weylHeisenbergAction_apply, weylHeisenbergFullFactorChar_apply, zpow_zero, mul_one,
      zmodDualChar_apply, toAdd_ofAdd]
    have h1 : (1 : ZMod 2) * 1 = ((1 : ℤ) : ZMod 2) := by decide
    have hg1 : gSec (Multiplicative.ofAdd 0) = 1 := rfl
    rw [h1, hg1, mul_one, ZMod.toCircle_intCast]
    have hpi : (2 * Real.pi * Complex.I * (1 : ℤ) / (2 : ℕ) : ℂ) = Real.pi * Complex.I := by
      push_cast; ring
    rw [hpi, Complex.exp_pi_mul_I]
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  refine ⟨f, ψ, hψ_ne, ?_, ?_⟩
  · rw [example_weylHeisenberg_LT_zmod_shifted 2 1 0 f ψ 0 0 1,
      Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one,
      Finset.sum_range_succ, Finset.sum_range_one]; simp_rw [hf00, hf01, hf1, hψ_val1]
    simp only [zpow_zero, Int.cast_zero, mul_zero, zero_mul, zero_div, Complex.exp_zero,
      one_mul, intervalIntegral.integral_zero, intervalIntegral.integral_const,
      Complex.real_smul, add_zero, zero_add]; push_cast; field_simp [hpi_ne]; ring
  · rw [Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one,
      Finset.sum_range_succ, Finset.sum_range_one]; simp_rw [hf00, hf01, hf1, hψ_val1]
    have hexp_pi : Complex.exp (-2 * Real.pi * Complex.I * ((1 : ℕ) : ℂ) *
        (((1 : ZMod 2).val : ℂ) - (0 : ℤ) * ((0 : ZMod 2).val : ℂ)) / 2) = -1 := by
      rw [ZMod.val_one, ZMod.val_zero]
      have h2 : (-2 * Real.pi * Complex.I * ((1 : ℕ) : ℂ) *
          (((1 : ℕ) : ℂ) - (0 : ℤ) * ((0 : ℕ) : ℂ)) / 2 : ℂ) = -(Real.pi * Complex.I) := by
        push_cast; ring
      rw [h2, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
    rw [hexp_pi]
    simp only [zpow_zero, Int.cast_zero, ZMod.val_zero, Nat.cast_zero, mul_zero, zero_mul,
      zero_div, Complex.exp_zero, one_mul, mul_one, intervalIntegral.integral_zero,
      intervalIntegral.integral_const, Complex.real_smul, add_zero, zero_add]
    push_cast; field_simp [hpi_ne]; ring

end

end Papers.arxiv_2103_04929
