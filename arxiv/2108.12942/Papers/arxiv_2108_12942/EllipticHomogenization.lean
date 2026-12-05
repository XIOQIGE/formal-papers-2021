module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wing Tat Leung, Guang Lin, Zecheng Zhang,
   "NH-PINN: Neural homogenization based physics-informed neural network for multiscale
   problems", arXiv:2108.12942, https://arxiv.org/abs/2108.12942. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wing Tat Leung, Guang Lin, and Zecheng Zhang,
"NH-PINN: Neural homogenization based physics-informed neural network for multiscale problems"
("Neural homogenization and the physics-informed neural network for the multiscale problems"),
arXiv:2108.12942 (v1), https://arxiv.org/abs/2108.12942.
Original paper copyright (c) 2021 Wing Tat Leung, Guang Lin, and Zecheng Zhang, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
formulations, derivations, and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md.
-/

public import TauCeti.Analysis.Calculus.CoordinateDeriv
public import TauCeti.Analysis.PDE.DirichletProblem
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# Periodic Elliptic Homogenization via Two-Scale Asymptotic Expansion

This module formalizes the homogenization theory of multiscale divergence-form elliptic PDEs in
Sections 1 and 3 of Wing Tat Leung, Guang Lin, and Zecheng Zhang, *NH-PINN: Neural homogenization
based physics-informed neural network for multiscale problems* (`arXiv:2108.12942v1`), proved in
standard Lean axioms on `TauCeti.CoordinateSpace d` (`EuclideanSpace ℝ (Fin d)`).

## Main declarations

* `unitCube`, `volume_unitCube`, `IsUnitPeriodic`,
  `integral_unitCube_coordinateDeriv_eq_zero`: unit cell `[0, 1]^d`, `ℤ^d`-periodicity,
  and vanishing of unit-cell integrals of periodic partial derivatives.
* `divEllipticOp`, `rescaledTensor`, `slowFastTensor`,
  `existsUnique_isWeakSolutionDirichlet_rescaledTensor_of_subset_ball`,
  `norm_le_of_isWeakSolutionDirichlet_rescaledTensor_of_subset_ball`: multiscale
  divergence-form operator, weak Dirichlet solvability, and `ε`-independent `H¹` bounds.
* `twoScaleEval`, `twoScaleAnsatz`, `twoScaleOpA1`,
  `twoScaleOpA2`, `twoScaleOpA3`,
  `divEllipticOp_rescaledTensor_twoScaleEval`: two-scale chain-rule expansion.
* `integral_unitCube_mul_cellOp`, `eq_const_of_cellOp_eq_zero`,
  `IsCellCorrector`, `IsCellCorrector.unique`,
  `twoScaleOpA1_corrector_add_twoScaleOpA2_eq_zero`,
  `integral_unitCube_eq_zero_of_cellOp_eq`, `homogenizedMatrix`,
  `integral_unitCube_twoScaleOrderZero_eq_zero_iff`,
  `isSymm_homogenizedMatrix`, `quadForm_homogenizedMatrix_eq_energy`,
  `quadForm_homogenizedMatrix_ge`, `posDef_homogenizedMatrix`,
  `quadForm_homogenizedMatrix_le_voigt`,
  `quadForm_homogenizedMatrix_lt_voigt`: cascade equations, cell corrector uniqueness,
  homogenized PDE `-∇ · (a* ∇ u₀) = f`, symmetry, coercivity, positive definiteness, Voigt bounds.
* `IsSlowCellCorrector`, `slowHomogenizedMatrix`,
  `integral_unitCube_slowTwoScaleOrderZero_eq_zero_iff`: slow-variable extension.
* `harmonicTensor`, `harmonicCorrector`,
  `isCellCorrector_harmonicCorrector`,
  `homogenizedMatrix_harmonicTensor_zero_zero_lt_voigt`,
  `sec3_line325_sign_discrepancy_counterexample`: multidimensional periodic witness
  and Section 3 line 325 sign-discrepancy counterexample.

## Source correspondence

* Section 1, Eqs. (1)–(2) (`main9.tex`, lines 112–119) & Section 3 (`\label{homog_sec}`, lines
  254–351), Eq. (11), and slow-variable Remark (lines 337–351).

## Formalization Notes

* On line 325 of `main9.tex` (`arXiv:2108.12942v1`), rearranging `A₁ u₂ + A₂ u₁ + A₃ u₀ = f`
  (`\label{homog_u2}`, line 294) is printed with flipped RHS sign `A₂ u₁ + A₃ u₀ - f` instead of
  `f - A₂ u₁ - A₃ u₀` (`twoScaleOpA1_eq_of_orderZero`,
  `sec3_line325_sign_discrepancy_counterexample`). Line 329 equates the integral to `0`, so
  Eq. (11) is unaffected. Minor notation slips on lines 290 and 336 are formalized in standard form.
-/

public section

noncomputable section

namespace Papers.arxiv_2108_12942

open MeasureTheory Set Filter TopologicalSpace TauCeti TauCeti.PDE
open scoped ContDiff Matrix Matrix.Norms.Elementwise

/-! ### 1. Unit cell and `ℤ^d`-periodicity on `CoordinateSpace d` -/

section UnitCell

/-- The `d`-dimensional unit cell `Y = [0, 1]^d` inside `CoordinateSpace d`. -/
def unitCube (d : ℕ) : Set (CoordinateSpace d) := {y | ∀ i : Fin d, y i ∈ Set.Icc (0 : ℝ) 1}

theorem unitCube_def (d : ℕ) : unitCube d = {y | ∀ i : Fin d, y i ∈ Set.Icc (0 : ℝ) 1} := by rfl

@[simp, grind =] theorem mem_unitCube_iff {d : ℕ} {y : CoordinateSpace d} :
    y ∈ unitCube d ↔ ∀ i : Fin d, y i ∈ Set.Icc (0 : ℝ) 1 := Iff.rfl

/-- The unit cell `[0, 1]^d` is compact in `CoordinateSpace d`. -/
theorem isCompact_unitCube (d : ℕ) : IsCompact (unitCube d) := by
  have himg : (@WithLp.toLp 2 (Fin d → ℝ)) '' (Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1) =
      unitCube d := by
    ext y; exact ⟨by rintro ⟨x, hx, rfl⟩ i; exact hx i (Set.mem_univ i),
      fun hy ↦ ⟨y.ofLp, fun i _ ↦ hy i, rfl⟩⟩
  exact himg ▸ (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
    (PiLp.continuous_toLp 2 fun _ : Fin d ↦ ℝ)

/-- The unit cell `[0, 1]^d` is Borel measurable in `CoordinateSpace d`. -/
theorem measurableSet_unitCube (d : ℕ) : MeasurableSet (unitCube d) :=
  (isCompact_unitCube d).isClosed.measurableSet

/-- The Lebesgue volume of `[0, 1]^d` in `CoordinateSpace d` equals `1`. -/
@[simp] theorem volume_unitCube (d : ℕ) : volume (unitCube d) = 1 := by
  have hpre : unitCube d = (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹'
      (Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) := by
    ext y; simp only [mem_unitCube_iff, mem_preimage, mem_univ_pi]
  rw [hpre, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet,
    MeasureTheory.volume_pi, Measure.pi_pi]; simp [Real.volume_Icc]

/-- The real Lebesgue volume of `[0, 1]^d` in `CoordinateSpace d` equals `1`. -/
@[simp] theorem measureReal_unitCube (d : ℕ) : volume.real (unitCube d) = 1 := by
  simp [Measure.real]

/-- Integrating a constant over `[0, 1]^d` returns the constant. -/
theorem integral_unitCube_const (d : ℕ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (c : E) : ∫ _y in unitCube d, c = c := by
  rw [setIntegral_const, measureReal_unitCube, one_smul]

private theorem unitCube_integrable {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {f : CoordinateSpace d → E} (hf : Continuous f) : IntegrableOn f (unitCube d) volume :=
  hf.continuousOn.integrableOn_compact (isCompact_unitCube d)

/-- A map `g : CoordinateSpace d → α` is `ℤ^d`-periodic if `g(y + k) = g(y)` for all `k ∈ ℤ^d`. -/
def IsUnitPeriodic {d : ℕ} {α : Type*} (g : CoordinateSpace d → α) : Prop :=
  ∀ (y : CoordinateSpace d) (k : Fin d → ℤ), g (y + WithLp.toLp 2 fun i ↦ (k i : ℝ)) = g y

@[simp, grind =] theorem isUnitPeriodic_iff {d : ℕ} {α : Type*} {g : CoordinateSpace d → α} :
    IsUnitPeriodic g ↔ ∀ (y : CoordinateSpace d) (k : Fin d → ℤ),
      g (y + WithLp.toLp 2 fun i ↦ (k i : ℝ)) = g y := Iff.rfl

private theorem IsUnitPeriodic.periodic {d : ℕ} {α : Type*} {g : CoordinateSpace d → α}
    (hg : IsUnitPeriodic g) (k : Fin d → ℤ) :
    Function.Periodic g (WithLp.toLp 2 fun i ↦ (k i : ℝ)) := fun y ↦ hg y k

private theorem IsUnitPeriodic.add_int_smul_single {d : ℕ} {α : Type*} {g : CoordinateSpace d → α}
    (hg : IsUnitPeriodic g) (y : CoordinateSpace d) (i : Fin d) (m : ℤ) :
    g (y + (m : ℝ) • EuclideanSpace.single i 1) = g y := by
  have heq : ((m : ℝ) • EuclideanSpace.single i (1 : ℝ)) =
      WithLp.toLp 2 fun j ↦ ((Pi.single (M := fun _ : Fin d ↦ ℤ) i m j : ℤ) : ℝ) := by
    ext j; by_cases hji : j = i <;> simp [hji]
  rw [heq]; exact hg y (Pi.single i m)

/-- Every constant map on `CoordinateSpace d` is `ℤ^d`-periodic. -/
theorem isUnitPeriodic_const {d : ℕ} {α : Type*} (c : α) :
    IsUnitPeriodic (fun _ : CoordinateSpace d ↦ c) := fun _ _ ↦ rfl

theorem IsUnitPeriodic.comp {d : ℕ} {α β : Type*} {g : CoordinateSpace d → α}
    (hg : IsUnitPeriodic g) (h : α → β) : IsUnitPeriodic (fun y ↦ h (g y)) :=
  fun y k ↦ congrArg h (hg y k)

theorem IsUnitPeriodic.add {d : ℕ} {α : Type*} [Add α] {f g : CoordinateSpace d → α}
    (hf : IsUnitPeriodic f) (hg : IsUnitPeriodic g) : IsUnitPeriodic (fun y ↦ f y + g y) :=
  fun y k ↦ congrArg₂ (· + ·) (hf y k) (hg y k)

theorem IsUnitPeriodic.sub {d : ℕ} {α : Type*} [Sub α] {f g : CoordinateSpace d → α}
    (hf : IsUnitPeriodic f) (hg : IsUnitPeriodic g) : IsUnitPeriodic (fun y ↦ f y - g y) :=
  fun y k ↦ congrArg₂ (· - ·) (hf y k) (hg y k)

theorem IsUnitPeriodic.neg {d : ℕ} {α : Type*} [Neg α] {f : CoordinateSpace d → α}
    (hf : IsUnitPeriodic f) : IsUnitPeriodic (fun y ↦ -f y) := fun y k ↦ congrArg Neg.neg (hf y k)

theorem IsUnitPeriodic.mul {d : ℕ} {α : Type*} [Mul α] {f g : CoordinateSpace d → α}
    (hf : IsUnitPeriodic f) (hg : IsUnitPeriodic g) : IsUnitPeriodic (fun y ↦ f y * g y) :=
  fun y k ↦ congrArg₂ (· * ·) (hf y k) (hg y k)

theorem IsUnitPeriodic.smul {d : ℕ} {R α : Type*} [SMul R α] {c : CoordinateSpace d → R}
    {f : CoordinateSpace d → α} (hc : IsUnitPeriodic c) (hf : IsUnitPeriodic f) :
    IsUnitPeriodic (fun y ↦ c y • f y) := fun y k ↦ congrArg₂ (· • ·) (hc y k) (hf y k)

theorem IsUnitPeriodic.sum {d : ℕ} {ι α : Type*} [AddCommMonoid α] {s : Finset ι}
    {f : ι → CoordinateSpace d → α} (hf : ∀ i ∈ s, IsUnitPeriodic (f i)) :
    IsUnitPeriodic (fun y ↦ ∑ i ∈ s, f i y) :=
  fun y k ↦ Finset.sum_congr rfl fun i hi ↦ hf i hi y k

/-- In dimension `1`, `ℤ¹`-periodicity of `y ↦ φ (y 0)` is equivalent to `1`-periodicity of `φ`. -/
theorem isUnitPeriodic_comp_eval_zero_iff {α : Type*} {φ : ℝ → α} :
    IsUnitPeriodic (fun y : CoordinateSpace 1 ↦ φ (y 0)) ↔ Function.Periodic φ 1 :=
  ⟨fun h t ↦ by simpa using h (WithLp.toLp 2 fun _ ↦ t) (fun _ ↦ 1),
    fun h y k ↦ by simpa using h.int_mul (k 0) (y 0)⟩

/-- Iterated coordinate differentiation preserves `ℤ^d`-periodicity. -/
theorem IsUnitPeriodic.coordinateDeriv {d : ℕ} {A : Type*} [NormedAddCommGroup A]
    [NormedSpace ℝ A] {g : CoordinateSpace d → A} (hg : IsUnitPeriodic g)
    (α : List (Fin d)) : IsUnitPeriodic (TauCeti.coordinateDeriv α g) := by
  induction α with
  | nil => simpa using hg
  | cons j js ih =>
    intro y k; rw [coordinateDeriv_cons, coordinateDeriv_cons, (ih.periodic k).fderiv y]

/-- **Periodic Partial-Derivative Vanishing Theorem** over `unitCube d`. -/
theorem integral_unitCube_coordinateDeriv_eq_zero {d : ℕ} {g : CoordinateSpace d → ℝ}
    (hg : ContDiff ℝ 1 g) (hper : IsUnitPeriodic g) (i : Fin d) :
    ∫ y in unitCube d, coordinateDeriv [i] g y = 0 := by
  cases d with
  | zero => exact i.elim0
  | succ n =>
    let S : Set (Fin n → ℝ) := Set.univ.pi fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1
    let e₁ := MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)
    have mp₁ : MeasurePreserving e₁ volume volume := PiLp.volume_preserving_toLp (Fin (n + 1))
    let e₂ := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i).symm
    have mp₂ : MeasurePreserving e₂ (volume.prod volume) volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i).symm
    have hpre₁ : e₁ ⁻¹' unitCube (n + 1) = Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1 := by
      ext x; simp only [e₁, MeasurableEquiv.coe_toLp, mem_preimage, mem_unitCube_iff, mem_univ_pi]
    have hpre₂ : e₂ ⁻¹' (Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1) = Set.Icc (0 : ℝ) 1 ×ˢ S := by
      ext ⟨t, z⟩; simp only [e₂, S, mem_preimage, mem_univ_pi, mem_prod,
        MeasurableEquiv.piFinSuccAbove_symm_apply]; rw [i.forall_iff_succAbove]; simp
    have hcont := (hg.coordinateDeriv_of_le (m := 0) [i] (by simp)).continuous
    have hint : IntegrableOn (fun q : (Fin n → ℝ) × ℝ ↦ coordinateDeriv [i] g (e₁ (e₂ q.swap)))
        (S ×ˢ Set.Icc (0 : ℝ) 1) (volume.prod volume) :=
      (hcont.comp ((PiLp.continuous_toLp 2 fun _ : Fin (n + 1) ↦ ℝ).comp
        (Continuous.finInsertNth i continuous_snd continuous_fst))).continuousOn
        |>.integrableOn_compact ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod isCompact_Icc)
    rw [← mp₁.setIntegral_preimage_emb e₁.measurableEmbedding, hpre₁,
      ← mp₂.setIntegral_preimage_emb e₂.measurableEmbedding, hpre₂,
      ← setIntegral_prod_swap (Set.Icc (0 : ℝ) 1) S, setIntegral_prod _ hint]
    refine setIntegral_eq_zero_of_forall_eq_zero fun z _ ↦ ?_
    set y₀ : CoordinateSpace (n + 1) := WithLp.toLp 2 (i.insertNth 0 z)
    have hline (t : ℝ) : e₁ (e₂ (z, t).swap) = y₀ + t • EuclideanSpace.single i 1 := by
      ext k; refine i.succAboveCases ?_ (fun j ↦ ?_) k <;> simp [e₁, e₂, y₀, Fin.succAbove_ne]
    have hderiv (t : ℝ) : HasDerivAt (fun s : ℝ ↦ g (y₀ + s • EuclideanSpace.single i 1))
        (coordinateDeriv [i] g (y₀ + t • EuclideanSpace.single i 1)) t := by
      have hd₁ := (hg.differentiable one_ne_zero (y₀ + t • EuclideanSpace.single i 1)).hasFDerivAt
      have hd₂ : HasDerivAt (fun s : ℝ ↦ y₀ + s • EuclideanSpace.single i 1)
          (EuclideanSpace.single i 1) t := by
        simpa using ((hasDerivAt_id t).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add y₀
      have hcomp : HasDerivAt (fun s : ℝ ↦ g (y₀ + s • EuclideanSpace.single i 1)) _ t :=
        hd₁.comp_hasDerivAt t hd₂
      simpa [coordinateDeriv_cons, coordinateDeriv_nil] using hcomp
    simp_rw [hline, ← Measure.restrict_congr_set Ioc_ae_eq_Icc,
      ← intervalIntegral.integral_of_le zero_le_one]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
      ((hcont.comp (by fun_prop)).intervalIntegrable 0 1), one_smul]
    have hper1 : g (y₀ + EuclideanSpace.single i 1) = g y₀ := by
      simpa using hper.add_int_smul_single y₀ i 1
    rw [hper1, zero_smul, add_zero, sub_self]

/-- Periodic vector fields have zero divergence integral over `[0, 1]^d`. -/
theorem integral_unitCube_sum_coordinateDeriv_eq_zero {d : ℕ}
    {F : Fin d → CoordinateSpace d → ℝ} (hF : ∀ i, ContDiff ℝ 1 (F i))
    (hper : ∀ i, IsUnitPeriodic (F i)) :
    ∫ y in unitCube d, ∑ i : Fin d, coordinateDeriv [i] (F i) y = 0 := by
  rw [integral_finsetSum _ fun i _ ↦
    unitCube_integrable ((hF i).coordinateDeriv_of_le (m := 0) [i] (by simp)).continuous]
  exact Finset.sum_eq_zero fun i _ ↦ integral_unitCube_coordinateDeriv_eq_zero (hF i) (hper i) i

private theorem eq_zero_of_isUnitPeriodic_of_integral_unitCube_eq_zero {d : ℕ}
    {E : CoordinateSpace d → ℝ} (hE_cont : Continuous E) (hE_per : IsUnitPeriodic E)
    (hE_nonneg : ∀ y, 0 ≤ E y) (hE_int : ∫ y in unitCube d, E y = 0) : ∀ y, E y = 0 := by
  have hae : ∀ᵐ z ∂volume, z ∈ unitCube d → E z = 0 :=
    (ae_restrict_iff' (measurableSet_unitCube d)).1 <|
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hE_nonneg)
        (unitCube_integrable hE_cont)).1 hE_int
  intro y₀; by_contra hy₀
  let y₁ : CoordinateSpace d := y₀ + WithLp.toLp 2 fun i ↦ ((-⌊y₀ i⌋ : ℤ) : ℝ)
  have hy₁_ne : (E ∘ @WithLp.toLp 2 (Fin d → ℝ)) y₁.ofLp ≠ 0 := by
    change E y₁ ≠ 0; rwa [hE_per y₀ (fun i ↦ -⌊y₀ i⌋)]
  have hy₁_Ico (i : Fin d) : 0 ≤ y₁ i ∧ y₁ i < 1 := by
    rw [show y₁ i = Int.fract (y₀ i) by simp [y₁, Int.fract, sub_eq_add_neg]]
    exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 <|
    (isOpen_ne.preimage (hE_cont.comp (PiLp.continuous_toLp 2 fun _ : Fin d ↦ ℝ))).mem_nhds hy₁_ne
  let b (i : Fin d) := min 1 (y₁ i + δ / 2)
  have hab (i : Fin d) : y₁ i < b i := lt_min (hy₁_Ico i).2 (by linarith)
  let U : Set (CoordinateSpace d) :=
    (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹' (Set.univ.pi fun i : Fin d ↦ Set.Ioo (y₁ i) (b i))
  have hU_open : IsOpen U := (isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo).preimage
    (PiLp.continuous_ofLp 2 fun _ : Fin d ↦ ℝ)
  have hU_ne : U.Nonempty := ⟨WithLp.toLp 2 fun i ↦ (y₁ i + b i) / 2, fun i _ ↦ by
    constructor <;> linarith [hab i]⟩
  have hU_sub : U ⊆ {z | ¬(z ∈ unitCube d → E z = 0)} := fun z hz h ↦ by
    have hz_cube : z ∈ unitCube d := fun i ↦ ⟨(hy₁_Ico i).1.trans (hz i (mem_univ i)).1.le,
      (hz i (mem_univ i)).2.le.trans (min_le_left _ _)⟩
    have hz_ball : z.ofLp ∈ Metric.ball y₁.ofLp δ := by
      rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hδ]; intro i
      rw [Pi.sub_apply, Real.norm_eq_abs, abs_of_pos (sub_pos.2 (hz i (mem_univ i)).1)]
      linarith [(hz i (mem_univ i)).2, min_le_right 1 (y₁ i + δ / 2)]
    exact hball hz_ball (h hz_cube)
  exact hU_open.measure_ne_zero volume hU_ne (measure_mono_null hU_sub (ae_iff.1 hae))

end UnitCell

/-! ### 2. Divergence-form multiscale operator, weak solvability, and two-scale expansion -/

section TwoScaleOperator

variable {d : ℕ}

private theorem contDiff_matrix_entry {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {k : WithTop ℕ∞} {M : P → Matrix (Fin d) (Fin d) ℝ} (hM : ContDiff ℝ k M) (i j : Fin d) :
    ContDiff ℝ k (fun p ↦ M p i j) := contDiff_pi.1 (contDiff_pi.1 hM i) j
private theorem cd1_of_c2 {f : CoordinateSpace d → ℝ} (hf : ContDiff ℝ 2 f) (j : Fin d) :
    ContDiff ℝ 1 (coordinateDeriv [j] f) := hf.coordinateDeriv_of_le (m := 1) [j] (by norm_num)
private theorem cont_cd1 {f : CoordinateSpace d → ℝ} (hf : ContDiff ℝ 1 f) (j : Fin d) :
    Continuous (coordinateDeriv [j] f) :=
  (hf.coordinateDeriv_of_le (m := 0) [j] (by simp)).continuous
private theorem coordinateDeriv_singleton_mul {f g : CoordinateSpace d → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (i : Fin d) (y : CoordinateSpace d) :
    coordinateDeriv [i] (fun z ↦ f z * g z) y =
      f y * coordinateDeriv [i] g y + coordinateDeriv [i] f y * g y := by
  simpa [List.sublists', List.revzip] using
    (ContinuousLinearMap.mul ℝ ℝ).coordinateDeriv_of_bilinear (α := [i]) hf hg y
private theorem coordinateDeriv_finsetSum {ι : Type*} (s : Finset ι) (α : List (Fin d))
    {f : ι → CoordinateSpace d → ℝ} (hf : ∀ k ∈ s, ContDiff ℝ α.length (f k))
    (x : CoordinateSpace d) :
    coordinateDeriv α (fun z ↦ ∑ k ∈ s, f k z) x = ∑ k ∈ s, coordinateDeriv α (f k) x := by
  rw [(Finset.sum_fn s f).symm, coordinateDeriv_sum α hf, Finset.sum_apply]
private theorem coordinateDeriv_mul_const_apply (α : List (Fin d))
    (f : CoordinateSpace d → ℝ) (c : ℝ) (x : CoordinateSpace d) :
    coordinateDeriv α (fun z ↦ f z * c) x = coordinateDeriv α f x * c := by
  rw [show (fun z ↦ f z * c) = c • f from funext fun z ↦ mul_comm (f z) c,
    coordinateDeriv_const_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
private theorem coordinateDeriv_const_mul_apply (α : List (Fin d)) (c : ℝ)
    (f : CoordinateSpace d → ℝ) (x : CoordinateSpace d) :
    coordinateDeriv α (fun z ↦ c * f z) x = c * coordinateDeriv α f x := by
  change coordinateDeriv α (c • f) x = c • coordinateDeriv α f x
  rw [coordinateDeriv_const_smul]; rfl

/-- Classical divergence-form elliptic operator `L_A u(x) = -∑ᵢ ∂_{xᵢ}(∑ⱼ Aᵢⱼ(x) ∂_{xⱼ} u(x))`. -/
def divEllipticOp (A : CoordinateSpace d → Matrix (Fin d) (Fin d) ℝ)
    (u : CoordinateSpace d → ℝ) (x : CoordinateSpace d) : ℝ :=
  -∑ i : Fin d, coordinateDeriv [i] (fun z ↦ ∑ j : Fin d, A z i j * coordinateDeriv [j] u z) x

theorem divEllipticOp_def (A : CoordinateSpace d → Matrix (Fin d) (Fin d) ℝ)
    (u : CoordinateSpace d → ℝ) (x : CoordinateSpace d) :
    divEllipticOp A u x = -∑ i : Fin d, coordinateDeriv [i]
      (fun z ↦ ∑ j : Fin d, A z i j * coordinateDeriv [j] u z) x := by rfl

private theorem divEllipticOp_linear_comb {ι : Type*} (s : Finset ι)
    {A : CoordinateSpace d → Matrix (Fin d) (Fin d) ℝ} (hA : ContDiff ℝ 1 A) (c : ι → ℝ)
    {u : ι → CoordinateSpace d → ℝ} (hu : ∀ k ∈ s, ContDiff ℝ 2 (u k)) (x : CoordinateSpace d) :
    divEllipticOp A (fun z ↦ ∑ k ∈ s, c k * u k z) x = ∑ k ∈ s, c k * divEllipticOp A (u k) x := by
  simp only [divEllipticOp_def, mul_neg, Finset.sum_neg_distrib]; congr 1
  have hflux (i : Fin d) : (fun z ↦ ∑ m : Fin d, A z i m *
      coordinateDeriv [m] (fun w ↦ ∑ k ∈ s, c k * u k w) z) =
      fun z ↦ ∑ k ∈ s, c k * ∑ m : Fin d, A z i m * coordinateDeriv [m] (u k) z := by
    funext z; have hcd (m : Fin d) := coordinateDeriv_finsetSum s [m]
      (f := fun k w ↦ c k * u k w) (fun k hk ↦ contDiff_const.mul ((hu k hk).of_le one_le_two)) z
    simp_rw [hcd, coordinateDeriv_const_mul_apply, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hflux]
  calc _ = ∑ i : Fin d, ∑ k ∈ s, c k * coordinateDeriv [i]
          (fun z ↦ ∑ m : Fin d, A z i m * coordinateDeriv [m] (u k) z) x := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [coordinateDeriv_finsetSum s [i] (fun k hk ↦ contDiff_const.mul
          (ContDiff.sum fun m _ ↦ (contDiff_matrix_entry hA i m).mul (cd1_of_c2 (hu k hk) m))) x]
        exact Finset.sum_congr rfl fun _ _ ↦ coordinateDeriv_const_mul_apply [i] _ _ x
    _ = _ := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm

/-- Constant-tensor divergence-form operator: `-∑ᵢ ∑ⱼ (A₀)ᵢⱼ ∂_{xᵢ} ∂_{xⱼ} u(x)` for `C²` `u`. -/
theorem divEllipticOp_const (A₀ : Matrix (Fin d) (Fin d) ℝ)
    {u : CoordinateSpace d → ℝ} (hu : ContDiff ℝ 2 u) (x : CoordinateSpace d) :
    divEllipticOp (fun _ ↦ A₀) u x =
      -∑ i : Fin d, ∑ j : Fin d, A₀ i j * coordinateDeriv [i, j] u x := by
  rw [divEllipticOp_def]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coordinateDeriv_finsetSum Finset.univ [i] (fun j _ ↦ contDiff_const.mul (cd1_of_c2 hu j)) x]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [coordinateDeriv_const_mul_apply, ← coordinateDeriv_append [i] [j] u]; rfl

/-- Fast-oscillating rescaled tensor `a^ε(x) = a(ε⁻¹ • x)`. -/
def rescaledTensor (a : CoordinateSpace d → Matrix (Fin d) (Fin d) ℝ)
    (ε : ℝ) (x : CoordinateSpace d) : Matrix (Fin d) (Fin d) ℝ := a (ε⁻¹ • x)

@[simp, grind =] theorem rescaledTensor_apply (a : CoordinateSpace d → Matrix (Fin d) (Fin d) ℝ)
    (ε : ℝ) (x : CoordinateSpace d) : rescaledTensor a ε x = a (ε⁻¹ • x) := by rfl

/-- Slowly varying multiscale tensor `a^ε(x) = a(x, ε⁻¹ • x)`. -/
def slowFastTensor (a : CoordinateSpace d → CoordinateSpace d → Matrix (Fin d) (Fin d) ℝ)
    (ε : ℝ) (x : CoordinateSpace d) : Matrix (Fin d) (Fin d) ℝ := a x (ε⁻¹ • x)

@[simp, grind =] theorem slowFastTensor_apply
    (a : CoordinateSpace d → CoordinateSpace d → Matrix (Fin d) (Fin d) ℝ)
    (ε : ℝ) (x : CoordinateSpace d) : slowFastTensor a ε x = a x (ε⁻¹ • x) := by rfl

/-- Rescaling a globally uniformly elliptic tensor `a` preserves the exact constants `λ, Λ`. -/
theorem uniformlyEllipticOn_rescaledTensor (S : Set (CoordinateSpace d))
    {a : CoordinateSpace d → Matrix (Fin d) (Fin d) ℝ} {lam Lam : ℝ}
    (ha : UniformlyEllipticOn Set.univ a lam Lam) (ε : ℝ) :
    UniformlyEllipticOn S (rescaledTensor a ε) lam Lam :=
  UniformlyEllipticOn.of_bounds ha.pos ha.le
    (fun {_} _ ξ ↦ ha.lower_bound (Set.mem_univ _) ξ)
    (fun {_} _ η ξ ↦ ha.upper_bound (Set.mem_univ _) η ξ)

/-- **Multiscale Weak Dirichlet Solvability** on `Ω ⊆ B(x₀, R)` for `ε ≠ 0`. -/
theorem existsUnique_isWeakSolutionDirichlet_rescaledTensor_of_subset_ball
    {Omega : Opens (CoordinateSpace (d + 1))}
    {a : CoordinateSpace (d + 1) → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} {lam Lam : ℝ}
    (ha_ell : UniformlyEllipticOn Set.univ a lam Lam) (ha_meas : AEStronglyMeasurable a volume)
    {ε : ℝ} (hε : ε ≠ 0) {x₀ : CoordinateSpace (d + 1)} {R : ℝ}
    (hball : (Omega : Set (CoordinateSpace (d + 1))) ⊆ Metric.ball x₀ R)
    (f : Lp ℝ 2 (volume.restrict (Omega : Set (CoordinateSpace (d + 1))))) :
    ∃! u : W1p0 volume Omega 2, IsWeakSolutionDirichlet (rescaledTensor a ε) 0 0 f u :=
  (uniformlyEllipticOn_rescaledTensor (Omega : Set (CoordinateSpace (d + 1))) ha_ell ε)
    |>.existsUnique_isWeakSolutionDirichlet_of_subset_ball
      ((ha_meas.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hε))).restrict)
      aestronglyMeasurable_const aestronglyMeasurable_const (beta := 0) (fun _ _ ↦ by simp)
      (gamma := 0) (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl) hball (by simp [ha_ell.pos]) f

/-- **Uniform `ε`-Independent `H¹` Energy Bound** for `-∇ · (a(x / ε) ∇ u_ε) = f`. -/
theorem norm_le_of_isWeakSolutionDirichlet_rescaledTensor_of_subset_ball
    {Omega : Opens (CoordinateSpace (d + 1))}
    {a : CoordinateSpace (d + 1) → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} {lam Lam : ℝ}
    (ha_ell : UniformlyEllipticOn Set.univ a lam Lam) (ha_meas : AEStronglyMeasurable a volume)
    {ε : ℝ} (hε : ε ≠ 0) {x₀ : CoordinateSpace (d + 1)} {R : ℝ}
    (hball : (Omega : Set (CoordinateSpace (d + 1))) ⊆ Metric.ball x₀ R)
    {f : Lp ℝ 2 (volume.restrict (Omega : Set (CoordinateSpace (d + 1))))}
    {u : W1p0 volume Omega 2} (hu : IsWeakSolutionDirichlet (rescaledTensor a ε) 0 0 f u) :
    ‖u‖ ≤ ‖f‖ / (lam / ((2 * R) ^ 2 + 1)) :=
  norm_le_of_isWeakSolutionDirichlet (div_pos ha_ell.pos (by positivity))
    (fun w ↦ (uniformlyEllipticOn_rescaledTensor (Omega : Set (CoordinateSpace (d + 1))) ha_ell ε)
      |>.div_mul_norm_sq_le_energyFormH1_self_of_zero_drift
        ((ha_meas.comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hε))).restrict)
        aestronglyMeasurable_const (fun _ _ ↦ rfl) (gamma := 0) (fun _ _ ↦ by simp)
        (fun _ _ ↦ le_rfl) (W1p.norm_value_le_mul_norm_gradient_of_subset_ball hball w.2)) hu

/-- Two-scale diagonal evaluation `(twoScaleEval v ε) x = v x (ε⁻¹ • x)`. -/
def twoScaleEval (v : CoordinateSpace d → CoordinateSpace d → ℝ) (ε : ℝ) (x : CoordinateSpace d) :
    ℝ := v x (ε⁻¹ • x)

@[simp, grind =] theorem twoScaleEval_apply (v : CoordinateSpace d → CoordinateSpace d → ℝ) (ε : ℝ)
    (x : CoordinateSpace d) : twoScaleEval v ε x = v x (ε⁻¹ • x) := by rfl

/-- Second-order two-scale asymptotic ansatz `u_ε(x) = u₀(x) + ε u₁(x, x/ε) + ε² u₂(x, x/ε)`. -/
def twoScaleAnsatz (u₀ : CoordinateSpace d → ℝ)
    (u₁ u₂ : CoordinateSpace d → CoordinateSpace d → ℝ) (ε : ℝ) (x : CoordinateSpace d) : ℝ :=
  u₀ x + ε * u₁ x (ε⁻¹ • x) + ε ^ 2 * u₂ x (ε⁻¹ • x)

@[simp, grind =] theorem twoScaleAnsatz_apply (u₀ : CoordinateSpace d → ℝ)
    (u₁ u₂ : CoordinateSpace d → CoordinateSpace d → ℝ) (ε : ℝ) (x : CoordinateSpace d) :
    twoScaleAnsatz u₀ u₁ u₂ ε x = u₀ x + ε * u₁ x (ε⁻¹ • x) + ε ^ 2 * u₂ x (ε⁻¹ • x) := by rfl

/-- Leading `O(ε⁻²)` fast-variable operator `A₁ v(x, y) = -∑ᵢ ∂_{yᵢ}(∑ⱼ aᵢⱼ(y) ∂_{yⱼ} v(x, y))`. -/
def twoScaleOpA1 (a : CoordinateSpace d → Matrix (Fin d) (Fin d) ℝ)
    (v : CoordinateSpace d → CoordinateSpace d → ℝ) (x y : CoordinateSpace d) : ℝ :=
  -∑ i : Fin d, coordinateDeriv [i] (fun z ↦ ∑ j : Fin d, a z i j * coordinateDeriv [j] (v x) z) y

theorem twoScaleOpA1_def (a : CoordinateSpace d → Matrix (Fin d) (Fin d) ℝ)
    (v : CoordinateSpace d → CoordinateSpace d → ℝ) (x y : CoordinateSpace d) :
    twoScaleOpA1 a v x y = -∑ i : Fin d, coordinateDeriv [i]
      (fun z ↦ ∑ j : Fin d, a z i j * coordinateDeriv [j] (v x) z) y := by rfl

/-- Mixed `O(ε⁻¹)` slow-fast operator `A₂`. -/
def twoScaleOpA2 (a : CoordinateSpace d → Matrix (Fin d) (Fin d) ℝ)
    (v : CoordinateSpace d → CoordinateSpace d → ℝ) (x y : CoordinateSpace d) : ℝ :=
  -∑ i : Fin d, coordinateDeriv [i] (fun z ↦ ∑ j : Fin d, a y i j * coordinateDeriv [j] (v z) y) x -
    ∑ i : Fin d, coordinateDeriv [i]
      (fun z ↦ ∑ j : Fin d, a z i j * coordinateDeriv [j] (fun w ↦ v w z) x) y

theorem twoScaleOpA2_def (a : CoordinateSpace d → Matrix (Fin d) (Fin d) ℝ)
    (v : CoordinateSpace d → CoordinateSpace d → ℝ) (x y : CoordinateSpace d) :
    twoScaleOpA2 a v x y = -∑ i : Fin d, coordinateDeriv [i]
        (fun z ↦ ∑ j : Fin d, a y i j * coordinateDeriv [j] (v z) y) x -
      ∑ i : Fin d, coordinateDeriv [i]
        (fun z ↦ ∑ j : Fin d, a z i j * coordinateDeriv [j] (fun w ↦ v w z) x) y := by rfl

/-- Macroscopic `O(ε⁰)` slow-variable operator `A₃`. -/
def twoScaleOpA3 (a : CoordinateSpace d → Matrix (Fin d) (Fin d) ℝ)
    (v : CoordinateSpace d → CoordinateSpace d → ℝ) (x y : CoordinateSpace d) : ℝ :=
  -∑ i : Fin d, coordinateDeriv [i]
    (fun z ↦ ∑ j : Fin d, a y i j * coordinateDeriv [j] (fun w ↦ v w y) z) x

theorem twoScaleOpA3_def (a : CoordinateSpace d → Matrix (Fin d) (Fin d) ℝ)
    (v : CoordinateSpace d → CoordinateSpace d → ℝ) (x y : CoordinateSpace d) :
    twoScaleOpA3 a v x y = -∑ i : Fin d, coordinateDeriv [i]
      (fun z ↦ ∑ j : Fin d, a y i j * coordinateDeriv [j] (fun w ↦ v w y) z) x := by rfl

/-- Slow-fast `O(ε⁻¹)` operator for a position-dependent periodic medium `a(x, y)`. -/
def slowTwoScaleOpA2 (a : CoordinateSpace d → CoordinateSpace d → Matrix (Fin d) (Fin d) ℝ)
    (v : CoordinateSpace d → CoordinateSpace d → ℝ) (x y : CoordinateSpace d) : ℝ :=
  -∑ i : Fin d, coordinateDeriv [i]
      (fun z ↦ ∑ j : Fin d, a z y i j * coordinateDeriv [j] (v z) y) x -
    ∑ i : Fin d, coordinateDeriv [i]
      (fun z ↦ ∑ j : Fin d, a x z i j * coordinateDeriv [j] (fun w ↦ v w z) x) y

/-- Slow-fast `O(ε⁰)` operator for a position-dependent periodic medium `a(x, y)`. -/
def slowTwoScaleOpA3 (a : CoordinateSpace d → CoordinateSpace d → Matrix (Fin d) (Fin d) ℝ)
    (v : CoordinateSpace d → CoordinateSpace d → ℝ) (x y : CoordinateSpace d) : ℝ :=
  -∑ i : Fin d, coordinateDeriv [i]
    (fun z ↦ ∑ j : Fin d, a z y i j * coordinateDeriv [j] (fun w ↦ v w y) z) x

private theorem coordinateDeriv_twoScaleEval {G : CoordinateSpace d → CoordinateSpace d → ℝ}
    (hG : ContDiff ℝ 1 (Function.uncurry G)) (ε : ℝ) (j : Fin d) (x : CoordinateSpace d) :
    coordinateDeriv [j] (twoScaleEval G ε) x =
      coordinateDeriv [j] (fun w ↦ G w (ε⁻¹ • x)) x +
        ε⁻¹ * coordinateDeriv [j] (G x) (ε⁻¹ • x) := by
  let L := (ContinuousLinearMap.id ℝ (CoordinateSpace d)).prod
    (ε⁻¹ • ContinuousLinearMap.id ℝ (CoordinateSpace d))
  have hdG := hG.differentiable one_ne_zero (x, ε⁻¹ • x)
  have hcomp : HasFDerivAt (twoScaleEval G ε)
      ((fderiv ℝ (Function.uncurry G) (x, ε⁻¹ • x)).comp L) x := by
    change HasFDerivAt (Function.uncurry G ∘ L) _ x; exact hdG.hasFDerivAt.comp x L.hasFDerivAt
  rw [coordinateDeriv_cons, coordinateDeriv_nil, hcomp.fderiv, ContinuousLinearMap.comp_apply]
  have hsplit : L (EuclideanSpace.single j 1) =
      (EuclideanSpace.single j 1, 0) + ε⁻¹ • (0, EuclideanSpace.single j 1) := by ext <;> simp [L]
  rw [hsplit, map_add, map_smul, smul_eq_mul,
    ← coordinateDeriv_fst_eq_fderiv (f := Function.uncurry G) hdG j,
    ← coordinateDeriv_snd_eq_fderiv (f := Function.uncurry G) hdG j]; rfl

/-- **Exact Two-Scale Chain-Rule Expansion (`A^ε = ε⁻² A₁ + ε⁻¹ A₂ + A₃`).** -/
theorem divEllipticOp_rescaledTensor_twoScaleEval
    {a : CoordinateSpace d → Matrix (Fin d) (Fin d) ℝ}
    {v : CoordinateSpace d → CoordinateSpace d → ℝ} {ε : ℝ} (hε : ε ≠ 0)
    (ha : ContDiff ℝ 1 a) (hv : ContDiff ℝ 2 (Function.uncurry v)) (x : CoordinateSpace d) :
    divEllipticOp (rescaledTensor a ε) (twoScaleEval v ε) x =
      (ε ^ 2)⁻¹ * twoScaleOpA1 a v x (ε⁻¹ • x) +
        ε⁻¹ * twoScaleOpA2 a v x (ε⁻¹ • x) + twoScaleOpA3 a v x (ε⁻¹ • x) := by
  have hv1 : ContDiff ℝ 1 (Function.uncurry v) := hv.of_le one_le_two
  have hdv_snd (j : Fin d) := hv.coordinateDeriv_snd_of_le (m := 1) [j] (by norm_num)
  have hdv_fst (j : Fin d) : ContDiff ℝ 1 (fun p : CoordinateSpace d × CoordinateSpace d ↦
      coordinateDeriv [j] (fun w ↦ v w p.2) p.1) :=
    ((hv.comp (contDiff_snd.prodMk contDiff_fst)).coordinateDeriv_snd_of_le (m := 1) [j]
      (by norm_num)).comp (contDiff_snd.prodMk contDiff_fst)
  let Q₁ (i : Fin d) (z y : CoordinateSpace d) :=
    ∑ j : Fin d, a y i j * coordinateDeriv [j] (fun w ↦ v w y) z
  let Q₂ (i : Fin d) (z y : CoordinateSpace d) :=
    ∑ j : Fin d, a y i j * coordinateDeriv [j] (v z) y
  have ha_snd : ContDiff ℝ 1 (fun p : CoordinateSpace d × CoordinateSpace d ↦ a p.2) :=
    ha.comp contDiff_snd
  have hQ₁ (i : Fin d) : ContDiff ℝ 1 (Function.uncurry (Q₁ i)) :=
    ContDiff.sum fun j _ ↦ (contDiff_matrix_entry ha_snd i j).mul (hdv_fst j)
  have hQ₂ (i : Fin d) : ContDiff ℝ 1 (Function.uncurry (Q₂ i)) :=
    ContDiff.sum fun j _ ↦ (contDiff_matrix_entry ha_snd i j).mul (hdv_snd j)
  have hdiag1 {w : CoordinateSpace d → CoordinateSpace d → ℝ}
      (hw : ContDiff ℝ 1 (Function.uncurry w)) : ContDiff ℝ 1 (twoScaleEval w ε) := by
    change ContDiff ℝ 1 (Function.uncurry _ ∘ fun z ↦ (z, ε⁻¹ • z)); exact hw.comp (by fun_prop)
  rw [divEllipticOp_def]
  have hflux (i : Fin d) :
      (fun z ↦ ∑ j : Fin d, rescaledTensor a ε z i j * coordinateDeriv [j] (twoScaleEval v ε) z) =
        twoScaleEval (Q₁ i) ε + ε⁻¹ • twoScaleEval (Q₂ i) ε := by
    funext z; simp only [rescaledTensor_apply, coordinateDeriv_twoScaleEval hv1 ε _ z,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, twoScaleEval_apply, Q₁, Q₂, mul_add,
      Finset.sum_add_distrib, Finset.mul_sum]; congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsum : (∑ i : Fin d, coordinateDeriv [i] (fun z ↦ ∑ j : Fin d, rescaledTensor a ε z i j *
      coordinateDeriv [j] (twoScaleEval v ε) z) x) =
      ∑ i : Fin d, (coordinateDeriv [i] (fun w ↦ Q₁ i w (ε⁻¹ • x)) x +
        ε⁻¹ * coordinateDeriv [i] (Q₁ i x) (ε⁻¹ • x) +
        ε⁻¹ * (coordinateDeriv [i] (fun w ↦ Q₂ i w (ε⁻¹ • x)) x +
          ε⁻¹ * coordinateDeriv [i] (Q₂ i x) (ε⁻¹ • x))) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hs₂ : ContDiff ℝ 1 (ε⁻¹ • twoScaleEval (Q₂ i) ε) := (hdiag1 (hQ₂ i)).const_smul ε⁻¹
    rw [hflux i, coordinateDeriv_add [i] (hdiag1 (hQ₁ i)) hs₂, Pi.add_apply,
      coordinateDeriv_const_smul, Pi.smul_apply, smul_eq_mul,
      coordinateDeriv_twoScaleEval (hQ₁ i) ε i x, coordinateDeriv_twoScaleEval (hQ₂ i) ε i x]
  rw [hsum, twoScaleOpA1_def, twoScaleOpA2_def, twoScaleOpA3_def]
  simp only [Q₁, Q₂, Finset.sum_add_distrib, ← Finset.mul_sum]; field_simp [hε]; ring

end TwoScaleOperator

/-! ### 3. Cascade equations, cell correctors, slow-fast remark, and effective tensor -/

section HomogenizationCascade

variable {d : ℕ} {a : CoordinateSpace d → Matrix (Fin d) (Fin d) ℝ}
  {χ : Fin d → CoordinateSpace d → ℝ} {lam : ℝ}

/-- **Periodic Energy Integration by Parts** over `unitCube d`. -/
theorem integral_unitCube_mul_cellOp {w φ : CoordinateSpace d → ℝ}
    (ha : ContDiff ℝ 1 a) (ha_per : IsUnitPeriodic a) (hw : ContDiff ℝ 2 w)
    (hw_per : IsUnitPeriodic w) (hφ : ContDiff ℝ 1 φ) (hφ_per : IsUnitPeriodic φ) :
    ∫ y in unitCube d, φ y * (-∑ i : Fin d, coordinateDeriv [i]
        (fun z ↦ ∑ j : Fin d, a z i j * coordinateDeriv [j] w z) y) =
      ∫ y in unitCube d, ∑ i : Fin d, ∑ j : Fin d,
        a y i j * coordinateDeriv [j] w y * coordinateDeriv [i] φ y := by
  let q (i : Fin d) (z : CoordinateSpace d) := ∑ j : Fin d, a z i j * coordinateDeriv [j] w z
  have hq_c1 (i : Fin d) : ContDiff ℝ 1 (q i) :=
    ContDiff.sum fun j _ ↦ (contDiff_matrix_entry ha i j).mul (cd1_of_c2 hw j)
  have hq_per (i : Fin d) : IsUnitPeriodic (q i) :=
    IsUnitPeriodic.sum fun j _ ↦ (ha_per.comp fun M ↦ M i j).mul (hw_per.coordinateDeriv [j])
  have hzero := integral_unitCube_sum_coordinateDeriv_eq_zero (F := fun i z ↦ φ z * q i z)
    (fun i ↦ hφ.mul (hq_c1 i)) (fun i ↦ hφ_per.mul (hq_per i))
  have hleib (y : CoordinateSpace d) : (∑ i : Fin d, coordinateDeriv [i] (fun z ↦ φ z * q i z) y) =
      (∑ i : Fin d, ∑ j : Fin d, a y i j * coordinateDeriv [j] w y * coordinateDeriv [i] φ y) -
        φ y * (-∑ i : Fin d, coordinateDeriv [i] (q i) y) := by
    simp only [coordinateDeriv_singleton_mul hφ (hq_c1 _) _ y, q, Finset.sum_add_distrib,
      ← Finset.mul_sum, mul_neg]
    have hmul : (∑ i : Fin d, coordinateDeriv [i] φ y *
        ∑ j : Fin d, a y i j * coordinateDeriv [j] w y) =
        ∑ i : Fin d, ∑ j : Fin d, a y i j * coordinateDeriv [j] w y * coordinateDeriv [i] φ y :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hmul]; ring
  have hca (i j : Fin d) := (contDiff_matrix_entry ha i j).continuous
  have hcdw (j : Fin d) := (cd1_of_c2 hw j).continuous
  have hcdφ (i : Fin d) := cont_cd1 hφ i
  have hcdq (i : Fin d) := cont_cd1 (hq_c1 i) i
  have hcφ := hφ.continuous
  simp_rw [hleib] at hzero
  rw [integral_sub (unitCube_integrable (by fun_prop)) (unitCube_integrable (by fun_prop)),
    sub_eq_zero] at hzero; exact hzero.symm

/-- **Cascade Step 1: Independence from the Fast Variable.** -/
theorem eq_const_of_cellOp_eq_zero {w : CoordinateSpace d → ℝ}
    (ha : ContDiff ℝ 1 a) (ha_per : IsUnitPeriodic a) (hlam : 0 < lam)
    (ha_ell : ∀ y (ξ : Fin d → ℝ),
      lam * ∑ i : Fin d, (ξ i) ^ 2 ≤ ∑ i : Fin d, ∑ j : Fin d, a y i j * ξ i * ξ j)
    (hw : ContDiff ℝ 2 w) (hw_per : IsUnitPeriodic w)
    (hcell : ∀ y, -∑ i : Fin d, coordinateDeriv [i]
      (fun z ↦ ∑ j : Fin d, a z i j * coordinateDeriv [j] w z) y = 0) :
    (∀ (i : Fin d) (y : CoordinateSpace d), coordinateDeriv [i] w y = 0) ∧
      ∀ y : CoordinateSpace d, w y = w 0 := by
  have hibp := integral_unitCube_mul_cellOp ha ha_per hw hw_per (hw.of_le one_le_two) hw_per
  simp_rw [hcell, mul_zero, integral_zero] at hibp
  have hca (i j : Fin d) := (contDiff_matrix_entry ha i j).continuous
  have hcdw (i : Fin d) := (cd1_of_c2 hw i).continuous
  let E (y : CoordinateSpace d) := ∑ i : Fin d, (coordinateDeriv [i] w y) ^ 2
  have hE_cont : Continuous E := by fun_prop
  have hE_per : IsUnitPeriodic E :=
    IsUnitPeriodic.sum fun i _ ↦ (hw_per.coordinateDeriv [i]).comp (· ^ 2)
  have hE_nonneg (y : CoordinateSpace d) : 0 ≤ E y := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hle0 : lam * ∫ y in unitCube d, E y ≤ 0 := by
    rw [← integral_const_mul, hibp]
    refine setIntegral_mono ((unitCube_integrable hE_cont).const_mul lam)
      (unitCube_integrable (by fun_prop)) fun y ↦
        (ha_ell y fun k ↦ coordinateDeriv [k] w y).trans_eq <|
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hge0 : 0 ≤ ∫ y in unitCube d, E y :=
    setIntegral_nonneg (measurableSet_unitCube d) fun y _ ↦ hE_nonneg y
  have hE_zero := eq_zero_of_isUnitPeriodic_of_integral_unitCube_eq_zero
    hE_cont hE_per hE_nonneg (by nlinarith)
  have hgrad_zero (i : Fin d) (y : CoordinateSpace d) : coordinateDeriv [i] w y = 0 :=
    sq_eq_zero_iff.1 <| (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      sq_nonneg (coordinateDeriv [k] w y)).1 (hE_zero y) i (Finset.mem_univ i)
  refine ⟨hgrad_zero, fun y ↦ ?_⟩
  have hderiv_seg (t : ℝ) : HasDerivAt (fun s : ℝ ↦ w (s • y)) 0 t := by
    have hd₁ := ((hw.of_le one_le_two).differentiable one_ne_zero (t • y)).hasFDerivAt
    have hd₂ : HasDerivAt (fun s : ℝ ↦ s • y) y t := by simpa using (hasDerivAt_id t).smul_const y
    have hcomp := hd₁.comp_hasDerivAt t hd₂
    have hf0 : fderiv ℝ w (t • y) y = 0 := by
      rw [(fderiv ℝ w (t • y)).apply_eq_sum_single y]; refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [show fderiv ℝ w (t • y) (EuclideanSpace.single j 1) = coordinateDeriv [j] w (t • y) by
        rw [coordinateDeriv_cons, coordinateDeriv_nil], hgrad_zero j (t • y), smul_zero]
    rwa [hf0] at hcomp
  simpa using is_const_of_deriv_eq_zero (fun t ↦ (hderiv_seg t).differentiableAt)
    (fun t ↦ (hderiv_seg t).deriv) 1 0

/-- Periodic mean-zero cell corrector `χ` in direction `j` for the periodic elliptic tensor `a`. -/
def IsCellCorrector (a : CoordinateSpace d → Matrix (Fin d) (Fin d) ℝ)
    (j : Fin d) (χ : CoordinateSpace d → ℝ) : Prop :=
  ContDiff ℝ 2 χ ∧ IsUnitPeriodic χ ∧ (∫ y in unitCube d, χ y = 0) ∧
    ∀ y, -∑ i : Fin d, coordinateDeriv [i]
      (fun z ↦ ∑ m : Fin d, a z i m * coordinateDeriv [m] χ z) y =
        ∑ i : Fin d, coordinateDeriv [i] (fun z ↦ a z i j) y

@[simp, grind =] theorem isCellCorrector_iff {j : Fin d} {χ₀ : CoordinateSpace d → ℝ} :
    IsCellCorrector a j χ₀ ↔ ContDiff ℝ 2 χ₀ ∧ IsUnitPeriodic χ₀ ∧ (∫ y in unitCube d, χ₀ y = 0) ∧
      ∀ y, -∑ i : Fin d, coordinateDeriv [i]
        (fun z ↦ ∑ m : Fin d, a z i m * coordinateDeriv [m] χ₀ z) y =
          ∑ i : Fin d, coordinateDeriv [i] (fun z ↦ a z i j) y := Iff.rfl

/-- **Uniqueness of Periodic Mean-Zero Cell Correctors.** -/
theorem IsCellCorrector.unique {j : Fin d} {χ₁ χ₂ : CoordinateSpace d → ℝ}
    (ha : ContDiff ℝ 1 a) (ha_per : IsUnitPeriodic a) (hlam : 0 < lam)
    (ha_ell : ∀ y (ξ : Fin d → ℝ),
      lam * ∑ i : Fin d, (ξ i) ^ 2 ≤ ∑ i : Fin d, ∑ k : Fin d, a y i k * ξ i * ξ k)
    (h₁ : IsCellCorrector a j χ₁) (h₂ : IsCellCorrector a j χ₂) : χ₁ = χ₂ := by
  have hdiff (y : CoordinateSpace d) : divEllipticOp a (χ₁ - χ₂) y = 0 := by
    have hsub : χ₁ - χ₂ = fun z ↦ ∑ k : Fin 2, ![1, -1] k * ![χ₁, χ₂] k z := by
      funext z; simp [Fin.sum_univ_two, sub_eq_add_neg]
    rw [hsub, divEllipticOp_linear_comb Finset.univ ha _ (fun k _ ↦ by fin_cases k <;>
      [exact h₁.1; exact h₂.1]) y, Fin.sum_univ_two]
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith [show divEllipticOp a χ₁ y = _ from h₁.2.2.2 y,
      show divEllipticOp a χ₂ y = _ from h₂.2.2.2 y]
  have hconst := (eq_const_of_cellOp_eq_zero ha ha_per hlam ha_ell
    (h₁.1.sub h₂.1) (h₁.2.1.sub h₂.2.1) hdiff).2
  have hint : ∫ y in unitCube d, (χ₁ y - χ₂ y) = 0 := by
    rw [integral_sub (unitCube_integrable h₁.1.continuous) (unitCube_integrable h₂.1.continuous),
      h₁.2.2.1, h₂.2.2.1, sub_zero]
  have hc0 : (χ₁ - χ₂) 0 = 0 := by
    rwa [show (fun y ↦ χ₁ y - χ₂ y) = fun _ ↦ (χ₁ - χ₂) 0 from funext hconst,
      integral_unitCube_const] at hint
  funext y; have hy := hconst y; simp only [Pi.sub_apply] at hy hc0; linarith

/-- **Cascade Step 2: Cell-Corrector Cancellation of `O(ε⁻¹)` Terms.** -/
theorem twoScaleOpA1_corrector_add_twoScaleOpA2_eq_zero
    (ha : ContDiff ℝ 1 a) (hχ : ∀ j : Fin d, IsCellCorrector a j (χ j))
    (u₀ : CoordinateSpace d → ℝ) (x y : CoordinateSpace d) :
    twoScaleOpA1 a (fun z w ↦ ∑ j : Fin d, χ j w * coordinateDeriv [j] u₀ z) x y +
      twoScaleOpA2 a (fun z _ ↦ u₀ z) x y = 0 := by
  have hA1 : twoScaleOpA1 a (fun z w ↦ ∑ j : Fin d, χ j w * coordinateDeriv [j] u₀ z) x y =
      ∑ j : Fin d, coordinateDeriv [j] u₀ x *
        ∑ i : Fin d, coordinateDeriv [i] (fun z ↦ a z i j) y := by
    change divEllipticOp a (fun w ↦ ∑ j : Fin d, χ j w * coordinateDeriv [j] u₀ x) y = _
    rw [show (fun w ↦ ∑ j : Fin d, χ j w * coordinateDeriv [j] u₀ x) =
      fun w ↦ ∑ j : Fin d, coordinateDeriv [j] u₀ x * χ j w from
        funext fun _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _,
      divEllipticOp_linear_comb Finset.univ ha _ (fun j _ ↦ (hχ j).1) y]
    exact Finset.sum_congr rfl fun j _ ↦ congrArg (_ * ·) ((hχ j).2.2.2 y)
  have hA2 : twoScaleOpA2 a (fun z _ ↦ u₀ z) x y =
      -∑ j : Fin d, coordinateDeriv [j] u₀ x *
        ∑ i : Fin d, coordinateDeriv [i] (fun z ↦ a z i j) y := by
    rw [twoScaleOpA2_def]
    have hfirst : (∑ i : Fin d, coordinateDeriv [i]
        (fun z ↦ ∑ j : Fin d, a y i j * coordinateDeriv [j] (fun _ ↦ u₀ z) y) x) = 0 := by
      simp [coordinateDeriv_const _ (List.cons_ne_nil _ _), ← Pi.zero_def]
    rw [hfirst, neg_zero, zero_sub]; congr 1
    calc _ = ∑ i : Fin d, ∑ j : Fin d, coordinateDeriv [i] (fun z ↦ a z i j) y *
            coordinateDeriv [j] u₀ x := Finset.sum_congr rfl fun i _ ↦ by
          rw [coordinateDeriv_finsetSum Finset.univ [i]
            (fun j _ ↦ (contDiff_matrix_entry ha i j).mul contDiff_const) y]
          exact Finset.sum_congr rfl fun _ _ ↦ coordinateDeriv_mul_const_apply [i] _ _ y
      _ = _ := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hA1, hA2, add_neg_cancel]

/-- **Periodic Fredholm Solvability Necessity.** -/
theorem integral_unitCube_eq_zero_of_cellOp_eq {u₂ g : CoordinateSpace d → ℝ}
    (ha : ContDiff ℝ 1 a) (ha_per : IsUnitPeriodic a)
    (hu₂ : ContDiff ℝ 2 u₂) (hu₂_per : IsUnitPeriodic u₂)
    (heq : ∀ y, -∑ i : Fin d, coordinateDeriv [i]
      (fun z ↦ ∑ j : Fin d, a z i j * coordinateDeriv [j] u₂ z) y = g y) :
    ∫ y in unitCube d, g y = 0 := by
  simp_rw [← heq, integral_neg]; rw [neg_eq_zero]
  exact integral_unitCube_sum_coordinateDeriv_eq_zero
    (fun i ↦ ContDiff.sum fun j _ ↦ (contDiff_matrix_entry ha i j).mul (cd1_of_c2 hu₂ j))
    (fun i ↦ IsUnitPeriodic.sum fun j _ ↦
      (ha_per.comp fun M ↦ M i j).mul (hu₂_per.coordinateDeriv [j]))

/-- Exact rearrangement of the `O(ε⁰)` cascade equation `A₁ u₂ + A₂ u₁ + A₃ u₀ = f`. -/
theorem twoScaleOpA1_eq_of_orderZero {u₀ u₁ u₂ : CoordinateSpace d → CoordinateSpace d → ℝ}
    {f : CoordinateSpace d → ℝ} {x y : CoordinateSpace d} :
    twoScaleOpA1 a u₂ x y + twoScaleOpA2 a u₁ x y + twoScaleOpA3 a u₀ x y = f x ↔
      twoScaleOpA1 a u₂ x y = f x - twoScaleOpA2 a u₁ x y - twoScaleOpA3 a u₀ x y :=
  ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- **Effective (Homogenized) Constant Coefficient Matrix `a*`.** -/
def homogenizedMatrix (a : CoordinateSpace d → Matrix (Fin d) (Fin d) ℝ)
    (χ : Fin d → CoordinateSpace d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    ∫ y in unitCube d, (a y i j + ∑ k : Fin d, a y i k * coordinateDeriv [k] (χ j) y)

@[simp, grind =] theorem homogenizedMatrix_apply (a : CoordinateSpace d → Matrix (Fin d) (Fin d) ℝ)
    (χ : Fin d → CoordinateSpace d → ℝ) (i j : Fin d) :
    homogenizedMatrix a χ i j =
      ∫ y in unitCube d, (a y i j + ∑ k : Fin d, a y i k * coordinateDeriv [k] (χ j) y) := by rfl

/-- Parametric periodic mean-zero cell corrector `χx` at slow position `x` for `a(x, y)`. -/
def IsSlowCellCorrector (a : CoordinateSpace d → CoordinateSpace d → Matrix (Fin d) (Fin d) ℝ)
    (x : CoordinateSpace d) (j : Fin d) (χx : CoordinateSpace d → ℝ) : Prop :=
  IsCellCorrector (a x) j χx

@[simp, grind =] theorem isSlowCellCorrector_iff
    {a : CoordinateSpace d → CoordinateSpace d → Matrix (Fin d) (Fin d) ℝ}
    {x : CoordinateSpace d} {j : Fin d} {χx : CoordinateSpace d → ℝ} :
    IsSlowCellCorrector a x j χx ↔
      ContDiff ℝ 2 χx ∧ IsUnitPeriodic χx ∧ (∫ y in unitCube d, χx y = 0) ∧
        ∀ y, -∑ i : Fin d, coordinateDeriv [i]
          (fun z ↦ ∑ m : Fin d, a x z i m * coordinateDeriv [m] χx z) y =
            ∑ i : Fin d, coordinateDeriv [i] (fun z ↦ a x z i j) y := Iff.rfl

/-- Position-dependent homogenized matrix `a*(x)` for a slowly varying multiscale tensor. -/
def slowHomogenizedMatrix (a : CoordinateSpace d → CoordinateSpace d → Matrix (Fin d) (Fin d) ℝ)
    (χ : CoordinateSpace d → Fin d → CoordinateSpace d → ℝ)
    (x : CoordinateSpace d) : Matrix (Fin d) (Fin d) ℝ := homogenizedMatrix (a x) (χ x)

@[simp, grind =] theorem slowHomogenizedMatrix_apply
    (a : CoordinateSpace d → CoordinateSpace d → Matrix (Fin d) (Fin d) ℝ)
    (χ : CoordinateSpace d → Fin d → CoordinateSpace d → ℝ)
    (x : CoordinateSpace d) (i j : Fin d) :
    slowHomogenizedMatrix a χ x i j =
      ∫ y in unitCube d, (a x y i j + ∑ k : Fin d, a x y i k * coordinateDeriv [k] (χ x j) y) := by
  rfl

private theorem coordinateDeriv_setIntegral_unitCube
    {F : CoordinateSpace d → CoordinateSpace d → ℝ}
    (hF : ContDiff ℝ 1 (Function.uncurry F)) (i : Fin d) (x₀ : CoordinateSpace d) :
    coordinateDeriv [i] (fun x ↦ ∫ y in unitCube d, F x y) x₀ =
      ∫ y in unitCube d, coordinateDeriv [i] (fun x ↦ F x y) x₀ := by
  let D (x y : CoordinateSpace d) : CoordinateSpace d →L[ℝ] ℝ := fderiv ℝ (fun z ↦ F z y) x
  have hD_cont : Continuous (Function.uncurry D) :=
    (ContDiff.fderiv (𝕜 := ℝ) (f := fun (p : CoordinateSpace d × CoordinateSpace d) z ↦ F z p.2)
      (hF.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))) contDiff_fst
      (m := 1) (n := 0) le_rfl).continuous
  obtain ⟨C, hC⟩ := ((isCompact_closedBall x₀ 1).prod (isCompact_unitCube d))
    |>.exists_bound_of_continuousOn hD_cont.continuousOn
  have hfin : IsFiniteMeasure (volume.restrict (unitCube d)) :=
    ⟨by rw [Measure.restrict_apply_univ, volume_unitCube]; exact ENNReal.one_lt_top⟩
  have hD_int : Integrable (D x₀) (volume.restrict (unitCube d)) :=
    unitCube_integrable (hD_cont.comp (continuous_const.prodMk continuous_id))
  have hfderiv : HasFDerivAt (fun x ↦ ∫ y in unitCube d, F x y) (∫ y in unitCube d, D x₀ y) x₀ :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F' := D) (bound := fun _ ↦ C) (Metric.closedBall_mem_nhds x₀ zero_lt_one)
      (Eventually.of_forall fun _ ↦
        (hF.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (unitCube_integrable (hF.continuous.comp (continuous_const.prodMk continuous_id)))
      hD_int.aestronglyMeasurable
      ((ae_restrict_mem (measurableSet_unitCube d)).mono fun y hy x hx ↦ hC (x, y) ⟨hx, hy⟩)
      (integrable_const C) (ae_of_all _ fun y x _ ↦ by
        have hd : HasFDerivAt (Function.uncurry F ∘ fun z ↦ (z, y)) _ x :=
          (hF.differentiable one_ne_zero (x, y)).hasFDerivAt.comp x
            ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (𝕜 := ℝ) y x))
        change HasFDerivAt (fun z ↦ F z y) _ x at hd; exact hd.differentiableAt.hasFDerivAt)
  rw [coordinateDeriv_cons, coordinateDeriv_nil, hfderiv.fderiv,
    ContinuousLinearMap.integral_apply hD_int]
  simp only [D, coordinateDeriv_cons, coordinateDeriv_nil]

/-- **Slow-Variable Homogenized Equation Theorem (Section 3 Remark).** -/
theorem integral_unitCube_slowTwoScaleOrderZero_eq_zero_iff
    {a : CoordinateSpace d → CoordinateSpace d → Matrix (Fin d) (Fin d) ℝ}
    {χ : CoordinateSpace d → Fin d → CoordinateSpace d → ℝ} {u₀ f : CoordinateSpace d → ℝ}
    (ha : ContDiff ℝ 1 (Function.uncurry a)) (ha_per : ∀ x, IsUnitPeriodic (a x))
    (hχ : ∀ x j, IsSlowCellCorrector a x j (χ x j))
    (hχ_reg : ∀ j, ContDiff ℝ 2 (Function.uncurry fun x y ↦ χ x j y))
    (hu₀ : ContDiff ℝ 2 u₀) (x : CoordinateSpace d) :
    ∫ y in unitCube d,
        (slowTwoScaleOpA2 a (fun z w ↦ ∑ j : Fin d, χ z j w * coordinateDeriv [j] u₀ z) x y +
          slowTwoScaleOpA3 a (fun z _ ↦ u₀ z) x y - f x) = 0 ↔
      divEllipticOp (slowHomogenizedMatrix a χ) u₀ x = f x := by
  let u₁ (z w : CoordinateSpace d) := ∑ j : Fin d, χ z j w * coordinateDeriv [j] u₀ z
  suffices hval : ∫ y in unitCube d,
      (slowTwoScaleOpA2 a u₁ x y + slowTwoScaleOpA3 a (fun z _ ↦ u₀ z) x y - f x) =
      divEllipticOp (slowHomogenizedMatrix a χ) u₀ x - f x by rw [hval, sub_eq_zero]
  have hdχ_snd (j k : Fin d) := (hχ_reg j).coordinateDeriv_snd_of_le (m := 1) [k] (by norm_num)
  have hdχ_fst (j k : Fin d) : ContDiff ℝ 1
      (fun y : CoordinateSpace d ↦ coordinateDeriv [k] (fun w ↦ χ w j y) x) :=
    (((hχ_reg j).comp (contDiff_snd.prodMk contDiff_fst)).coordinateDeriv_snd_of_le (m := 1) [k]
      (by norm_num)).comp (contDiff_id.prodMk contDiff_const)
  let Φ₁ (i : Fin d) (z y : CoordinateSpace d) :=
    ∑ j : Fin d, (∑ k : Fin d, a z y i k * coordinateDeriv [k] (χ z j) y) * coordinateDeriv [j] u₀ z
  let Φ₂ (i : Fin d) (z y : CoordinateSpace d) := ∑ j : Fin d, a z y i j * coordinateDeriv [j] u₀ z
  have hΦ₁ (i : Fin d) : ContDiff ℝ 1 (Function.uncurry (Φ₁ i)) :=
    ContDiff.sum fun j _ ↦ (ContDiff.sum fun k _ ↦
      (contDiff_matrix_entry ha i k).mul (hdχ_snd j k)).mul ((cd1_of_c2 hu₀ j).comp contDiff_fst)
  have hΦ₂ (i : Fin d) : ContDiff ℝ 1 (Function.uncurry (Φ₂ i)) :=
    ContDiff.sum fun j _ ↦ (contDiff_matrix_entry ha i j).mul ((cd1_of_c2 hu₀ j).comp contDiff_fst)
  have hp1_eq (i : Fin d) (y : CoordinateSpace d) :
      (fun z ↦ ∑ k : Fin d, a z y i k * coordinateDeriv [k] (u₁ z) y) = fun z ↦ Φ₁ i z y := by
    funext z; have hu₁_d (k : Fin d) : coordinateDeriv [k] (u₁ z) y =
        ∑ j : Fin d, coordinateDeriv [k] (χ z j) y * coordinateDeriv [j] u₀ z := by
      rw [coordinateDeriv_finsetSum Finset.univ [k]
        (fun j _ ↦ ((hχ z j).1.of_le one_le_two).mul contDiff_const) y]
      exact Finset.sum_congr rfl fun j _ ↦ coordinateDeriv_mul_const_apply [k] (χ z j) _ y
    simp_rw [hu₁_d, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_mul]; simp_rw [mul_assoc]
  let G (i : Fin d) (z : CoordinateSpace d) :=
    ∑ k : Fin d, a x z i k * coordinateDeriv [k] (fun w ↦ u₁ w z) x
  have hG_c1 (i : Fin d) : ContDiff ℝ 1 (G i) := by
    have hG_eq : G i = fun z ↦ ∑ k : Fin d, a x z i k * ∑ j : Fin d,
        (χ x j z * coordinateDeriv [k] (coordinateDeriv [j] u₀) x +
          coordinateDeriv [k] (fun w ↦ χ w j z) x * coordinateDeriv [j] u₀ x) := by
      funext z; refine Finset.sum_congr rfl fun k _ ↦ congrArg (a x z i k * ·) ?_
      have hχw (j : Fin d) : ContDiff ℝ 1 (fun w ↦ χ w j z) :=
        ((hχ_reg j).of_le one_le_two).comp (contDiff_id.prodMk contDiff_const)
      rw [coordinateDeriv_finsetSum Finset.univ [k] (fun j _ ↦ (hχw j).mul (cd1_of_c2 hu₀ j)) x]
      exact Finset.sum_congr rfl fun j _ ↦
        coordinateDeriv_singleton_mul (hχw j) (cd1_of_c2 hu₀ j) k x
    rw [hG_eq]
    exact ContDiff.sum fun k _ ↦ ((contDiff_matrix_entry ha i k).comp
      (contDiff_const.prodMk contDiff_id)).mul (ContDiff.sum fun j _ ↦
        (((hχ x j).1.of_le one_le_two).mul contDiff_const).add ((hdχ_fst j k).mul contDiff_const))
  have hG_per (i : Fin d) : IsUnitPeriodic (G i) := fun z m ↦ Finset.sum_congr rfl fun k _ ↦ by
    rw [show a x (z + WithLp.toLp 2 fun l ↦ (m l : ℝ)) i k = a x z i k from
      congrArg (fun M ↦ M i k) (ha_per x z m),
      show (fun w ↦ u₁ w (z + WithLp.toLp 2 fun l ↦ (m l : ℝ))) = fun w ↦ u₁ w z from
        funext fun w ↦ Finset.sum_congr rfl fun j _ ↦
          congrArg (· * coordinateDeriv [j] u₀ w) ((hχ w j).2.1 z m)]
  let Φ (i : Fin d) (z y : CoordinateSpace d) := Φ₁ i z y + Φ₂ i z y
  have hΦ (i : Fin d) : ContDiff ℝ 1 (Function.uncurry (Φ i)) := (hΦ₁ i).add (hΦ₂ i)
  have hdecomp (y : CoordinateSpace d) :
      slowTwoScaleOpA2 a u₁ x y + slowTwoScaleOpA3 a (fun z _ ↦ u₀ z) x y - f x =
        (-∑ i : Fin d, coordinateDeriv [i] (fun z ↦ Φ i z y) x - f x) -
          ∑ i : Fin d, coordinateDeriv [i] (G i) y := by
    dsimp only [slowTwoScaleOpA2, slowTwoScaleOpA3]; simp_rw [hp1_eq]
    have hsum_eq (i : Fin d) :
        coordinateDeriv [i] (fun z ↦ Φ₁ i z y) x + coordinateDeriv [i] (fun z ↦ Φ₂ i z y) x =
          coordinateDeriv [i] (fun z ↦ Φ i z y) x :=
      (congrFun (coordinateDeriv_add [i] ((hΦ₁ i).comp (contDiff_id.prodMk contDiff_const))
        ((hΦ₂ i).comp (contDiff_id.prodMk contDiff_const))) x).symm
    have hcomb : (-∑ i : Fin d, coordinateDeriv [i] (fun z ↦ Φ₁ i z y) x -
          ∑ i : Fin d, coordinateDeriv [i] (G i) y) +
        (-∑ i : Fin d, coordinateDeriv [i] (fun z ↦ Φ₂ i z y) x) - f x =
        (-∑ i : Fin d, (coordinateDeriv [i] (fun z ↦ Φ₁ i z y) x +
          coordinateDeriv [i] (fun z ↦ Φ₂ i z y) x) - f x) -
          ∑ i : Fin d, coordinateDeriv [i] (G i) y := by rw [Finset.sum_add_distrib]; ring
    simpa only [Φ₂, hsum_eq] using hcomb
  have hc_dG (i : Fin d) := cont_cd1 (hG_c1 i) i
  have hc_dΦ (i : Fin d) : Continuous (fun y ↦ coordinateDeriv [i] (fun z ↦ Φ i z y) x) := by
    have hle01 : (0 : WithTop ℕ∞) + ([i] : List (Fin d)).length ≤ 1 := by
      rw [List.length_singleton, zero_add]; exact le_rfl
    exact (((hΦ i).comp (contDiff_snd.prodMk contDiff_fst)).coordinateDeriv_snd_of_le (m := 0) [i]
      hle01).continuous.comp (continuous_id.prodMk continuous_const)
  simp_rw [hdecomp]
  rw [integral_sub (unitCube_integrable (by fun_prop)) (unitCube_integrable (by fun_prop)),
    integral_unitCube_sum_coordinateDeriv_eq_zero hG_c1 hG_per, sub_zero,
    integral_sub (unitCube_integrable (by fun_prop)) (unitCube_integrable continuous_const),
    integral_unitCube_const, integral_neg, divEllipticOp_def]; congr 2
  rw [integral_finsetSum _ fun i _ ↦ unitCube_integrable (hc_dΦ i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← coordinateDeriv_setIntegral_unitCube (hΦ i) i x]; congr 1; funext z
  have hca_z (k : Fin d) : Continuous (fun y ↦ a z y i k) :=
    (contDiff_matrix_entry ha i k).continuous.comp (continuous_const.prodMk continuous_id)
  have hcdχ_z (j k : Fin d) := (cd1_of_c2 (hχ z j).1 k).continuous
  have hΦ_z (y : CoordinateSpace d) : Φ i z y = ∑ j : Fin d,
      (a z y i j + ∑ k : Fin d, a z y i k * coordinateDeriv [k] (χ z j) y) *
        coordinateDeriv [j] u₀ z := by
    simp only [Φ, Φ₁, Φ₂, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hΦ_z]; rw [integral_finsetSum _ fun _ _ ↦ unitCube_integrable (by fun_prop)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [integral_mul_const, slowHomogenizedMatrix_apply]

/-- **Cascade Step 3 (`\label{homog_u2}`, Eq. (11)): Homogenized Equation Theorem.** -/
theorem integral_unitCube_twoScaleOrderZero_eq_zero_iff {u₀ f : CoordinateSpace d → ℝ}
    (ha : ContDiff ℝ 1 a) (ha_per : IsUnitPeriodic a)
    (hχ : ∀ j : Fin d, IsCellCorrector a j (χ j)) (hu₀ : ContDiff ℝ 2 u₀)
    (x : CoordinateSpace d) :
    ∫ y in unitCube d,
        (twoScaleOpA2 a (fun z w ↦ ∑ j : Fin d, χ j w * coordinateDeriv [j] u₀ z) x y +
          twoScaleOpA3 a (fun z _ ↦ u₀ z) x y - f x) = 0 ↔
      divEllipticOp (fun _ ↦ homogenizedMatrix a χ) u₀ x = f x :=
  integral_unitCube_slowTwoScaleOrderZero_eq_zero_iff
    (a := fun _ y ↦ a y) (χ := fun _ j y ↦ χ j y)
    (ha.comp contDiff_snd) (fun _ ↦ ha_per) (fun _ j ↦ hχ j)
    (fun j ↦ (hχ j).1.comp contDiff_snd) hu₀ x

private theorem integral_unitCube_corrector_orthogonality {φ : CoordinateSpace d → ℝ}
    (ha : ContDiff ℝ 1 a) (ha_per : IsUnitPeriodic a)
    (hχ : ∀ j : Fin d, IsCellCorrector a j (χ j))
    (hφ : ContDiff ℝ 1 φ) (hφ_per : IsUnitPeriodic φ) (j : Fin d) :
    ∫ y in unitCube d, ∑ m : Fin d,
      (a y m j + ∑ k : Fin d, a y m k * coordinateDeriv [k] (χ j) y) *
        coordinateDeriv [m] φ y = 0 := by
  have hibp := integral_unitCube_mul_cellOp ha ha_per (hχ j).1 (hχ j).2.1 hφ hφ_per
  have hpde : ∀ y, (-∑ m : Fin d, coordinateDeriv [m]
      (fun z ↦ ∑ k : Fin d, a z m k * coordinateDeriv [k] (χ j) z) y) =
      ∑ m : Fin d, coordinateDeriv [m] (fun z ↦ a z m j) y := (hχ j).2.2.2
  simp_rw [hpde] at hibp
  have hrhs : ∫ y in unitCube d,
      (φ y * ∑ m : Fin d, coordinateDeriv [m] (fun z ↦ a z m j) y +
        ∑ m : Fin d, a y m j * coordinateDeriv [m] φ y) = 0 := by
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun y ↦ ?_))
      (integral_unitCube_sum_coordinateDeriv_eq_zero (F := fun m z ↦ φ z * a z m j)
        (fun m ↦ hφ.mul (contDiff_matrix_entry ha m j))
        (fun m ↦ hφ_per.mul (ha_per.comp fun M ↦ M m j)))
    simp only [coordinateDeriv_singleton_mul hφ (contDiff_matrix_entry ha _ j) _ y,
      Finset.mul_sum, Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
  have hca (m k : Fin d) := (contDiff_matrix_entry ha m k).continuous
  have hcda (m : Fin d) := cont_cd1 (contDiff_matrix_entry ha m j) m
  have hcdχ (k : Fin d) := (cd1_of_c2 (hχ j).1 k).continuous
  have hcdφ (m : Fin d) := cont_cd1 hφ m
  have hcφ := hφ.continuous
  rw [integral_add (unitCube_integrable (by fun_prop)) (unitCube_integrable (by fun_prop)), hibp,
    ← integral_add (unitCube_integrable (by fun_prop)) (unitCube_integrable (by fun_prop))] at hrhs
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun y ↦ ?_)) hrhs
  simp only [add_mul, Finset.sum_mul, Finset.sum_add_distrib]; ring

private theorem homogenizedMatrix_apply_eq_energy
    (ha : ContDiff ℝ 1 a) (ha_per : IsUnitPeriodic a)
    (hχ : ∀ j : Fin d, IsCellCorrector a j (χ j)) (i j : Fin d) :
    homogenizedMatrix a χ i j =
      ∫ y in unitCube d, ∑ m : Fin d, ∑ k : Fin d,
        a y m k * ((if m = i then 1 else 0) + coordinateDeriv [m] (χ i) y) *
          ((if k = j then 1 else 0) + coordinateDeriv [k] (χ j) y) := by
  have horth := integral_unitCube_corrector_orthogonality ha ha_per hχ
    ((hχ i).1.of_le one_le_two) (hχ i).2.1 j
  have hca (m k : Fin d) := (contDiff_matrix_entry ha m k).continuous
  have hcdχ (m l : Fin d) := (cd1_of_c2 (hχ l).1 m).continuous
  have hadd := (integral_add
    (f := fun y ↦ a y i j + ∑ k : Fin d, a y i k * coordinateDeriv [k] (χ j) y)
    (g := fun y ↦ ∑ m : Fin d, (a y m j + ∑ k : Fin d, a y m k * coordinateDeriv [k] (χ j) y) *
      coordinateDeriv [m] (χ i) y)
    (unitCube_integrable (by fun_prop)) (unitCube_integrable (by fun_prop))).symm
  rw [homogenizedMatrix_apply]
  refine ((add_zero _).symm.trans (congrArg (_ + ·) horth.symm)).trans
    (hadd.trans (integral_congr_ae (ae_of_all _ fun y ↦ ?_)))
  have hk_eq (m : Fin d) : (∑ k : Fin d, a y m k *
      ((if k = j then (1 : ℝ) else 0) + coordinateDeriv [k] (χ j) y)) =
      a y m j + ∑ k : Fin d, a y m k * coordinateDeriv [k] (χ j) y := by
    simp [mul_add, Finset.sum_add_distrib]
  have hrhs : (∑ m : Fin d, ∑ k : Fin d,
      a y m k * ((if m = i then (1 : ℝ) else 0) + coordinateDeriv [m] (χ i) y) *
        ((if k = j then (1 : ℝ) else 0) + coordinateDeriv [k] (χ j) y)) =
      ∑ m : Fin d, ((if m = i then (1 : ℝ) else 0) + coordinateDeriv [m] (χ i) y) *
        (a y m j + ∑ k : Fin d, a y m k * coordinateDeriv [k] (χ j) y) :=
    Finset.sum_congr rfl fun m _ ↦ by
      rw [← hk_eq m, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  dsimp only [Pi.add_apply]; rw [hrhs]; simp [add_mul, Finset.sum_add_distrib, mul_comm]

/-- **Symmetry of `homogenizedMatrix`.** If `a(y)` is symmetric for all `y`, so is `a*`. -/
theorem isSymm_homogenizedMatrix (ha : ContDiff ℝ 1 a) (ha_per : IsUnitPeriodic a)
    (hχ : ∀ j : Fin d, IsCellCorrector a j (χ j)) (hsymm : ∀ y, (a y).IsSymm) :
    (homogenizedMatrix a χ).IsSymm := by
  ext i j; change homogenizedMatrix a χ j i = homogenizedMatrix a χ i j
  rw [homogenizedMatrix_apply_eq_energy ha ha_per hχ j i,
    homogenizedMatrix_apply_eq_energy ha ha_per hχ i j]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); dsimp only; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [(hsymm y).apply k m]; ring

private theorem quadForm_homogenizedMatrix_eq_raw
    (ha : ContDiff ℝ 1 a) (hχ : ∀ j : Fin d, IsCellCorrector a j (χ j)) (ξ : Fin d → ℝ) :
    ∑ i : Fin d, ∑ j : Fin d, homogenizedMatrix a χ i j * ξ i * ξ j =
      ∫ y in unitCube d, ∑ m : Fin d, ∑ k : Fin d,
        a y m k * ξ m * (ξ k + ∑ j : Fin d, ξ j * coordinateDeriv [k] (χ j) y) := by
  have hca (m k : Fin d) := (contDiff_matrix_entry ha m k).continuous
  have hcdχ (m l : Fin d) := (cd1_of_c2 (hχ l).1 m).continuous
  have hp (i : Fin d) : (∑ j : Fin d, homogenizedMatrix a χ i j * ξ i * ξ j) =
      ∫ y in unitCube d, ∑ j : Fin d, (a y i j +
        ∑ k : Fin d, a y i k * coordinateDeriv [k] (χ j) y) * (ξ i * ξ j) := by
    simp_rw [homogenizedMatrix_apply, mul_assoc, ← integral_mul_const]
    exact (integral_finsetSum _ fun _ _ ↦ unitCube_integrable (by fun_prop)).symm
  simp_rw [hp]; rw [← integral_finsetSum _ fun _ _ ↦ unitCube_integrable (by fun_prop)]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); dsimp only
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp_rw [mul_add, add_mul, Finset.sum_add_distrib]; congr 1
  · exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · simp only [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Homogenized Quadratic-Form Energy Identity.** -/
theorem quadForm_homogenizedMatrix_eq_energy
    (ha : ContDiff ℝ 1 a) (ha_per : IsUnitPeriodic a)
    (hχ : ∀ j : Fin d, IsCellCorrector a j (χ j)) (ξ : Fin d → ℝ) :
    ∑ i : Fin d, ∑ j : Fin d, homogenizedMatrix a χ i j * ξ i * ξ j =
      ∫ y in unitCube d, ∑ m : Fin d, ∑ k : Fin d,
        a y m k * (ξ m + ∑ i : Fin d, ξ i * coordinateDeriv [m] (χ i) y) *
          (ξ k + ∑ j : Fin d, ξ j * coordinateDeriv [k] (χ j) y) := by
  have hca (m k : Fin d) := (contDiff_matrix_entry ha m k).continuous
  have hcdχ (m l : Fin d) := (cd1_of_c2 (hχ l).1 m).continuous
  have hp (i : Fin d) : (∑ j : Fin d, homogenizedMatrix a χ i j * ξ i * ξ j) =
      ∫ y in unitCube d, ∑ j : Fin d, (∑ m : Fin d, ∑ k : Fin d,
        a y m k * ((if m = i then (1 : ℝ) else 0) + coordinateDeriv [m] (χ i) y) *
          ((if k = j then (1 : ℝ) else 0) + coordinateDeriv [k] (χ j) y)) * (ξ i * ξ j) := by
    simp_rw [homogenizedMatrix_apply_eq_energy ha ha_per hχ i, mul_assoc, ← integral_mul_const]
    exact (integral_finsetSum _ fun _ _ ↦ unitCube_integrable (by fun_prop)).symm
  simp_rw [hp]; rw [← integral_finsetSum _ fun _ _ ↦ unitCube_integrable (by fun_prop)]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); dsimp only
  have hm_sum (m : Fin d) : (∑ i : Fin d, ξ i *
      ((if m = i then (1 : ℝ) else 0) + coordinateDeriv [m] (χ i) y)) =
      ξ m + ∑ i : Fin d, ξ i * coordinateDeriv [m] (χ i) y := by
    simp [mul_add, Finset.sum_add_distrib]
  simp_rw [← hm_sum]
  calc ∑ i : Fin d, ∑ j : Fin d, (∑ m : Fin d, ∑ k : Fin d,
          a y m k * ((if m = i then (1 : ℝ) else 0) + coordinateDeriv [m] (χ i) y) *
            ((if k = j then (1 : ℝ) else 0) + coordinateDeriv [k] (χ j) y)) * (ξ i * ξ j)
      = ∑ i : Fin d, ∑ m : Fin d, ∑ k : Fin d, ∑ j : Fin d,
          a y m k * (ξ i * ((if m = i then (1 : ℝ) else 0) + coordinateDeriv [m] (χ i) y)) *
            (ξ j * ((if k = j then (1 : ℝ) else 0) + coordinateDeriv [k] (χ j) y)) := by
        refine Finset.sum_congr rfl fun _ _ ↦ ?_; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = _ := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
        simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]

/-- **Coercivity of `homogenizedMatrix`.** -/
theorem quadForm_homogenizedMatrix_ge
    (ha : ContDiff ℝ 1 a) (ha_per : IsUnitPeriodic a)
    (hχ : ∀ j : Fin d, IsCellCorrector a j (χ j)) (hlam : 0 < lam)
    (ha_ell : ∀ y (η : Fin d → ℝ),
      lam * ∑ m : Fin d, (η m) ^ 2 ≤ ∑ m : Fin d, ∑ k : Fin d, a y m k * η m * η k)
    (ξ : Fin d → ℝ) :
    lam * ∑ m : Fin d, (ξ m) ^ 2 ≤
      ∑ i : Fin d, ∑ j : Fin d, homogenizedMatrix a χ i j * ξ i * ξ j := by
  have hca (m k : Fin d) := (contDiff_matrix_entry ha m k).continuous
  have hcdχ (m l : Fin d) := (cd1_of_c2 (hχ l).1 m).continuous
  rw [quadForm_homogenizedMatrix_eq_energy ha ha_per hχ ξ]
  let g (m : Fin d) (y : CoordinateSpace d) := ∑ i : Fin d, ξ i * coordinateDeriv [m] (χ i) y
  have hg_int0 (m : Fin d) : ∫ y in unitCube d, g m y = 0 := by
    simp only [g]; rw [integral_finsetSum _ fun _ _ ↦ unitCube_integrable (by fun_prop)]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_const_mul,
      integral_unitCube_coordinateDeriv_eq_zero ((hχ i).1.of_le one_le_two) (hχ i).2.1 m, mul_zero]
  have hsq_ge (m : Fin d) : (ξ m) ^ 2 ≤ ∫ y in unitCube d, (ξ m + g m y) ^ 2 := by
    have hexp : (fun y ↦ (ξ m + g m y) ^ 2) =
        fun y ↦ ((ξ m) ^ 2 + 2 * ξ m * g m y) + (g m y) ^ 2 := by funext y; ring
    have hg_cont : Continuous (g m) := by fun_prop
    rw [hexp, integral_add (unitCube_integrable (by fun_prop)) (unitCube_integrable (by fun_prop)),
      integral_add (unitCube_integrable continuous_const) (unitCube_integrable (by fun_prop)),
      integral_unitCube_const, integral_const_mul, hg_int0 m, mul_zero, add_zero]
    exact le_add_of_nonneg_right <|
      setIntegral_nonneg (measurableSet_unitCube d) fun y _ ↦ sq_nonneg (g m y)
  calc lam * ∑ m : Fin d, (ξ m) ^ 2
      ≤ lam * ∑ m : Fin d, ∫ y in unitCube d, (ξ m + g m y) ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ hsq_ge m) hlam.le
    _ = ∫ y in unitCube d, lam * ∑ m : Fin d, (ξ m + g m y) ^ 2 := by
        rw [← integral_finsetSum _ fun _ _ ↦ unitCube_integrable (by fun_prop), integral_const_mul]
    _ ≤ ∫ y in unitCube d, ∑ m : Fin d, ∑ k : Fin d, a y m k * (ξ m + g m y) * (ξ k + g k y) :=
        setIntegral_mono (unitCube_integrable (by fun_prop)) (unitCube_integrable (by fun_prop))
          fun y ↦ ha_ell y fun m ↦ ξ m + g m y

/-- **Positive Definiteness of `homogenizedMatrix`.** -/
theorem posDef_homogenizedMatrix
    (ha : ContDiff ℝ 1 a) (ha_per : IsUnitPeriodic a)
    (hχ : ∀ j : Fin d, IsCellCorrector a j (χ j))
    (hsymm : ∀ y, (a y).IsSymm) (hlam : 0 < lam)
    (ha_ell : ∀ y (η : Fin d → ℝ),
      lam * ∑ m : Fin d, (η m) ^ 2 ≤ ∑ m : Fin d, ∑ k : Fin d, a y m k * η m * η k) :
    (homogenizedMatrix a χ).PosDef := by
  refine Matrix.PosDef.of_toQuadraticForm' (isSymm_homogenizedMatrix ha ha_per hχ hsymm)
    fun ξ hξ ↦ ?_
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hξ
  have hpos : 0 < ∑ m : Fin d, (ξ m) ^ 2 := lt_of_lt_of_le (sq_pos_of_ne_zero hi₀)
    (Finset.single_le_sum (fun m _ ↦ sq_nonneg (ξ m)) (Finset.mem_univ i₀))
  refine lt_of_lt_of_le (mul_pos hlam hpos)
    ((quadForm_homogenizedMatrix_ge ha ha_per hχ hlam ha_ell ξ).trans_eq ?_)
  simp only [Matrix.toQuadraticForm'_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem quadForm_voigt_sub_homogenizedMatrix_eq_energy
    (ha : ContDiff ℝ 1 a) (ha_per : IsUnitPeriodic a)
    (hχ : ∀ j : Fin d, IsCellCorrector a j (χ j))
    (hsymm : ∀ y, (a y).IsSymm) (ξ : Fin d → ℝ) :
    (∫ y in unitCube d, ∑ i : Fin d, ∑ j : Fin d, a y i j * ξ i * ξ j) -
        (∑ i : Fin d, ∑ j : Fin d, homogenizedMatrix a χ i j * ξ i * ξ j) =
      ∫ y in unitCube d, ∑ m : Fin d, ∑ k : Fin d,
        a y m k * (∑ i : Fin d, ξ i * coordinateDeriv [m] (χ i) y) *
          (∑ j : Fin d, ξ j * coordinateDeriv [k] (χ j) y) := by
  have hca (m k : Fin d) := (contDiff_matrix_entry ha m k).continuous
  have hcdχ (m l : Fin d) := (cd1_of_c2 (hχ l).1 m).continuous
  have hq_eq : ∑ i : Fin d, ∑ j : Fin d, homogenizedMatrix a χ i j * ξ i * ξ j =
      2 * (∫ y in unitCube d, ∑ m : Fin d, ∑ k : Fin d,
        a y m k * ξ m * (ξ k + ∑ j : Fin d, ξ j * coordinateDeriv [k] (χ j) y)) -
      (∫ y in unitCube d, ∑ m : Fin d, ∑ k : Fin d,
        a y m k * (ξ m + ∑ i : Fin d, ξ i * coordinateDeriv [m] (χ i) y) *
          (ξ k + ∑ j : Fin d, ξ j * coordinateDeriv [k] (χ j) y)) := by
    linarith [quadForm_homogenizedMatrix_eq_raw ha hχ ξ,
      quadForm_homogenizedMatrix_eq_energy ha ha_per hχ ξ]
  rw [hq_eq, ← integral_const_mul,
    ← integral_sub (unitCube_integrable (by fun_prop)) (unitCube_integrable (by fun_prop)),
    ← integral_sub (unitCube_integrable (by fun_prop)) (unitCube_integrable (by fun_prop))]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); dsimp only [Pi.sub_apply]
  set g : Fin d → ℝ := fun m ↦ ∑ i : Fin d, ξ i * coordinateDeriv [m] (χ i) y
  have hcross : (∑ m : Fin d, ∑ k : Fin d, a y m k * g m * ξ k) =
      ∑ m : Fin d, ∑ k : Fin d, a y m k * ξ m * g k := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [(hsymm y).apply k m]; ring
  simp only [add_mul, mul_add, Finset.sum_add_distrib]; rw [hcross]; ring

/-- **Voigt Arithmetic-Mean Upper Bound.** -/
theorem quadForm_homogenizedMatrix_le_voigt
    (ha : ContDiff ℝ 1 a) (ha_per : IsUnitPeriodic a)
    (hχ : ∀ j : Fin d, IsCellCorrector a j (χ j))
    (hsymm : ∀ y, (a y).IsSymm) (hlam : 0 < lam)
    (ha_ell : ∀ y (η : Fin d → ℝ),
      lam * ∑ m : Fin d, (η m) ^ 2 ≤ ∑ m : Fin d, ∑ k : Fin d, a y m k * η m * η k)
    (ξ : Fin d → ℝ) :
    ∑ i : Fin d, ∑ j : Fin d, homogenizedMatrix a χ i j * ξ i * ξ j ≤
      ∫ y in unitCube d, ∑ i : Fin d, ∑ j : Fin d, a y i j * ξ i * ξ j := by
  rw [← sub_nonneg, quadForm_voigt_sub_homogenizedMatrix_eq_energy ha ha_per hχ hsymm ξ]
  refine setIntegral_nonneg (measurableSet_unitCube d) fun y _ ↦ le_trans
    (mul_nonneg hlam.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (ha_ell y fun m ↦ ∑ i : Fin d, ξ i * coordinateDeriv [m] (χ i) y)

/-- **Strict Voigt Inequality.** -/
theorem quadForm_homogenizedMatrix_lt_voigt
    (ha : ContDiff ℝ 1 a) (ha_per : IsUnitPeriodic a)
    (hχ : ∀ j : Fin d, IsCellCorrector a j (χ j))
    (hsymm : ∀ y, (a y).IsSymm) (hlam : 0 < lam)
    (ha_ell : ∀ y (η : Fin d → ℝ),
      lam * ∑ m : Fin d, (η m) ^ 2 ≤ ∑ m : Fin d, ∑ k : Fin d, a y m k * η m * η k)
    {ξ : Fin d → ℝ}
    (hfluct : ∃ (m : Fin d) (y : CoordinateSpace d),
      ∑ j : Fin d, ξ j * coordinateDeriv [m] (χ j) y ≠ 0) :
    ∑ i : Fin d, ∑ j : Fin d, homogenizedMatrix a χ i j * ξ i * ξ j <
      ∫ y in unitCube d, ∑ i : Fin d, ∑ j : Fin d, a y i j * ξ i * ξ j := by
  rw [← sub_pos, quadForm_voigt_sub_homogenizedMatrix_eq_energy ha ha_per hχ hsymm ξ]
  have hca (m k : Fin d) := (contDiff_matrix_entry ha m k).continuous
  have hcdχ (m l : Fin d) := (cd1_of_c2 (hχ l).1 m).continuous
  let F (y : CoordinateSpace d) := ∑ m : Fin d, (∑ j : Fin d, ξ j * coordinateDeriv [m] (χ j) y) ^ 2
  have hF_cont : Continuous F := by fun_prop
  have hF_per : IsUnitPeriodic F := IsUnitPeriodic.sum fun m _ ↦
    (IsUnitPeriodic.sum fun j _ ↦ ((hχ j).2.1.coordinateDeriv [m]).comp (ξ j * ·)).comp (· ^ 2)
  have hF_nonneg (y : CoordinateSpace d) : 0 ≤ F y := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  obtain ⟨m₀, y₀, hm₀⟩ := hfluct
  have hF_ne0 : F y₀ ≠ 0 := ne_of_gt <| lt_of_lt_of_le (sq_pos_of_ne_zero hm₀) <|
    Finset.single_le_sum (f := fun m ↦ (∑ j : Fin d, ξ j * coordinateDeriv [m] (χ j) y₀) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ m₀)
  have hF_int_ne : ∫ y in unitCube d, F y ≠ 0 := fun h0 ↦
    hF_ne0 (eq_zero_of_isUnitPeriodic_of_integral_unitCube_eq_zero hF_cont hF_per hF_nonneg h0 y₀)
  have hF_int_pos : 0 < ∫ y in unitCube d, F y := lt_of_le_of_ne
    (setIntegral_nonneg (measurableSet_unitCube d) fun y _ ↦ hF_nonneg y) hF_int_ne.symm
  refine lt_of_lt_of_le (mul_pos hlam hF_int_pos) ?_; rw [← integral_const_mul]
  exact setIntegral_mono ((unitCube_integrable hF_cont).const_mul lam)
    (unitCube_integrable (by fun_prop))
    fun y ↦ ha_ell y fun m ↦ ∑ j : Fin d, ξ j * coordinateDeriv [m] (χ j) y

end HomogenizationCascade

/-! ### 4. Multidimensional periodic witness and Section 3 sign-discrepancy counterexample -/

section ConcreteWitness

private abbrev proj0 (d : ℕ) : CoordinateSpace (d + 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0

private theorem coordinateDeriv_comp_proj0 (d : ℕ) {g : ℝ → ℝ} {g' : ℝ}
    {y : CoordinateSpace (d + 1)} (hg : HasDerivAt g g' (y 0)) (m : Fin (d + 1)) :
    coordinateDeriv [m] (fun z : CoordinateSpace (d + 1) ↦ g (z 0)) y =
      if m = 0 then g' else 0 := by
  have hd : HasFDerivAt (fun z : CoordinateSpace (d + 1) ↦ g (z 0)) (g' • proj0 d) y := by
    change HasFDerivAt (g ∘ proj0 d) _ y; exact hg.comp_hasFDerivAt y (proj0 d).hasFDerivAt
  rw [coordinateDeriv_cons, coordinateDeriv_nil, hd.fderiv]
  by_cases hm : m = 0 <;> simp [proj0, hm]

/-- Smooth `ℤ^{d+1}`-periodic isotropic elliptic tensor `a(y) = (1 + (1/2) cos(2π y₀))⁻¹ I`. -/
def harmonicTensor (d : ℕ) (y : CoordinateSpace (d + 1)) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  (1 + 2⁻¹ * Real.cos (2 * Real.pi * y 0))⁻¹ • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)

/-- Exact closed-form cell corrector family `χⱼ(y)` for `harmonicTensor d`. -/
def harmonicCorrector (d : ℕ) (j : Fin (d + 1)) (y : CoordinateSpace (d + 1)) : ℝ :=
  if j = 0 then Real.sin (2 * Real.pi * y 0) / (4 * Real.pi) else 0

private theorem harmonicDenom_bounds (d : ℕ) (y : CoordinateSpace (d + 1)) :
    (1 / 2 : ℝ) ≤ 1 + 2⁻¹ * Real.cos (2 * Real.pi * y 0) ∧
      1 + 2⁻¹ * Real.cos (2 * Real.pi * y 0) ≤ 3 / 2 :=
  ⟨by linarith [Real.neg_one_le_cos (2 * Real.pi * y 0)],
    by linarith [Real.cos_le_one (2 * Real.pi * y 0)]⟩

private theorem two_pi_shift_zero (d : ℕ) (y : CoordinateSpace (d + 1)) (k : Fin (d + 1) → ℤ) :
    2 * Real.pi * (y + WithLp.toLp 2 fun i ↦ (k i : ℝ)) 0 =
      2 * Real.pi * y 0 + (k 0 : ℝ) * (2 * Real.pi) := by simp [mul_add, mul_comm]

/-- `harmonicTensor d` is `C^k` at every smoothness order `k`. -/
theorem contDiff_harmonicTensor (d : ℕ) {k : WithTop ℕ∞} : ContDiff ℝ k (harmonicTensor d) := by
  refine contDiff_pi.2 fun _ ↦ contDiff_pi.2 fun _ ↦ ?_
  have hc : ContDiff ℝ k (fun y : CoordinateSpace (d + 1) ↦
      1 + 2⁻¹ * Real.cos (2 * Real.pi * y 0)) :=
    contDiff_const.add (contDiff_const.mul ((Real.contDiff_cos (n := k)).comp
      (contDiff_const.mul (proj0 d).contDiff)))
  exact (hc.inv fun y ↦ by linarith [(harmonicDenom_bounds d y).1]).mul contDiff_const

/-- `harmonicTensor d` is symmetric at every point. -/
theorem isSymm_harmonicTensor (d : ℕ) (y : CoordinateSpace (d + 1)) :
    (harmonicTensor d y).IsSymm := Matrix.isSymm_one.smul _

/-- `harmonicTensor d` is `ℤ^{d+1}`-periodic. -/
theorem isUnitPeriodic_harmonicTensor (d : ℕ) : IsUnitPeriodic (harmonicTensor d) := fun y k ↦ by
  dsimp only [harmonicTensor]; congr 3; rw [two_pi_shift_zero, Real.cos_add_int_mul_two_pi]

/-- `harmonicTensor d` is uniformly elliptic on `CoordinateSpace (d + 1)` with `λ = 2/3, Λ = 2`. -/
theorem uniformlyEllipticOn_harmonicTensor (d : ℕ) :
    UniformlyEllipticOn Set.univ (harmonicTensor d) (2 / 3) 2 := by
  refine uniformlyEllipticOn_smul_one Set.univ _ (by norm_num) (by norm_num) fun y _ ↦ ?_
  obtain ⟨hlo, hhi⟩ := harmonicDenom_bounds d y
  have hpos : 0 < 1 + 2⁻¹ * Real.cos (2 * Real.pi * y 0) := by linarith
  exact ⟨by rw [le_inv_comm₀ (by norm_num) hpos]; linarith,
    by rw [inv_le_comm₀ hpos (by norm_num)]; linarith⟩

private theorem coordinateDeriv_harmonicCorrector_zero (d : ℕ) (m : Fin (d + 1))
    (y : CoordinateSpace (d + 1)) :
    coordinateDeriv [m] (harmonicCorrector d 0) y =
      if m = 0 then 2⁻¹ * Real.cos (2 * Real.pi * y 0) else 0 := by
  have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (2 * Real.pi * t) / (4 * Real.pi))
      (2⁻¹ * Real.cos (2 * Real.pi * y 0)) (y 0) := by
    refine (((Real.hasDerivAt_sin (2 * Real.pi * y 0)).comp (y 0)
      ((hasDerivAt_id (y 0)).const_mul (2 * Real.pi))).div_const (4 * Real.pi)).congr_deriv ?_
    have := Real.pi_ne_zero; field_simp; ring
  rw [show harmonicCorrector d 0 = fun z ↦ Real.sin (2 * Real.pi * z 0) / (4 * Real.pi) from
    funext fun _ ↦ by simp [harmonicCorrector], coordinateDeriv_comp_proj0 d hsin m]

private theorem harmonicFlux_zero_add_entry (d : ℕ) (y : CoordinateSpace (d + 1)) :
    harmonicTensor d y 0 0 +
      harmonicTensor d y 0 0 * coordinateDeriv [0] (harmonicCorrector d 0) y = 1 := by
  rw [coordinateDeriv_harmonicCorrector_zero]
  simp only [↓reduceIte, harmonicTensor, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
    mul_one]
  have h1 : 2 + Real.cos (2 * Real.pi * y 0) ≠ 0 := by
    linarith [Real.neg_one_le_cos (2 * Real.pi * y 0)]
  have h2 : 1 + 2⁻¹ * Real.cos (2 * Real.pi * y 0) ≠ 0 := by linarith [(harmonicDenom_bounds d y).1]
  field_simp

/-- **Non-Vacuity of `IsCellCorrector`.** `harmonicCorrector d j` solves the periodic mean-zero
cell problem for `harmonicTensor d` in every coordinate direction `j : Fin (d + 1)`. -/
theorem isCellCorrector_harmonicCorrector (d : ℕ) (j : Fin (d + 1)) :
    IsCellCorrector (harmonicTensor d) j (harmonicCorrector d j) := by
  by_cases hj : j = 0
  · subst hj; refine ⟨?_, ?_, ?_, fun y ↦ ?_⟩
    · rw [show harmonicCorrector d 0 = fun z ↦ Real.sin (2 * Real.pi * z 0) / (4 * Real.pi) from
        funext fun _ ↦ by simp [harmonicCorrector]]
      exact ((Real.contDiff_sin (n := 2)).comp (contDiff_const.mul (proj0 d).contDiff)).div_const _
    · intro y k; simp only [harmonicCorrector, ↓reduceIte]
      rw [two_pi_shift_zero, Real.sin_add_int_mul_two_pi]
    · let Φ (z : CoordinateSpace (d + 1)) := -Real.cos (2 * Real.pi * z 0) / (8 * Real.pi ^ 2)
      have hΦ_c1 : ContDiff ℝ 1 Φ := (((Real.contDiff_cos (n := 1)).comp
        (contDiff_const.mul (proj0 d).contDiff)).neg).div_const _
      have hΦ_per : IsUnitPeriodic Φ := fun y k ↦ by
        simp only [Φ, two_pi_shift_zero, Real.cos_add_int_mul_two_pi]
      have hdΦ : coordinateDeriv [0] Φ = harmonicCorrector d 0 := funext fun z ↦ by
        have hcos : HasDerivAt (fun t : ℝ ↦ -Real.cos (2 * Real.pi * t) / (8 * Real.pi ^ 2))
            (Real.sin (2 * Real.pi * z 0) / (4 * Real.pi)) (z 0) := by
          refine ((((Real.hasDerivAt_cos (2 * Real.pi * z 0)).comp (z 0)
            ((hasDerivAt_id (z 0)).const_mul (2 * Real.pi))).neg).div_const
              (8 * Real.pi ^ 2)).congr_deriv ?_; have := Real.pi_ne_zero; field_simp; ring
        simpa [harmonicCorrector] using coordinateDeriv_comp_proj0 d hcos 0
      rw [← hdΦ]; exact integral_unitCube_coordinateDeriv_eq_zero hΦ_c1 hΦ_per 0
    · have hterm (i : Fin (d + 1)) :
          coordinateDeriv [i] (fun z ↦ ∑ m : Fin (d + 1),
            harmonicTensor d z i m * coordinateDeriv [m] (harmonicCorrector d 0) z) y =
            -coordinateDeriv [i] (fun z ↦ harmonicTensor d z i 0) y := by
        by_cases hi : i = 0
        · subst hi
          let negA : CoordinateSpace (d + 1) → ℝ := -(fun z ↦ harmonicTensor d z 0 0)
          have hnegA : ContDiff ℝ 1 negA :=
            (contDiff_matrix_entry (contDiff_harmonicTensor d) 0 0).neg
          have hflux0 : (fun z ↦ ∑ m : Fin (d + 1),
              harmonicTensor d z 0 m * coordinateDeriv [m] (harmonicCorrector d 0) z) =
              (fun _ ↦ (1 : ℝ)) + negA := by
            funext z; rw [Finset.sum_eq_single 0
              (fun m _ hm ↦ by simp [coordinateDeriv_harmonicCorrector_zero, hm]) (by simp)]
            simp only [negA, Pi.add_apply, Pi.neg_apply]; linarith [harmonicFlux_zero_add_entry d z]
          rw [hflux0, coordinateDeriv_add [0] contDiff_const hnegA, Pi.add_apply,
            coordinateDeriv_const _ (List.cons_ne_nil _ _), Pi.zero_apply, zero_add,
            coordinateDeriv_neg, Pi.neg_apply]
        · rw [show (fun z ↦ ∑ m : Fin (d + 1), harmonicTensor d z i m *
              coordinateDeriv [m] (harmonicCorrector d 0) z) = 0 from funext fun z ↦ by
                simp_rw [coordinateDeriv_harmonicCorrector_zero]; simp [harmonicTensor, hi],
            show (fun z ↦ harmonicTensor d z i 0) = 0 from funext fun z ↦ by
              simp [harmonicTensor, hi], coordinateDeriv_zero]; simp
      simp_rw [hterm, Finset.sum_neg_distrib, neg_neg]
  · rw [show harmonicCorrector d j = 0 from funext fun _ ↦ by simp [harmonicCorrector, hj]]
    refine ⟨contDiff_const, isUnitPeriodic_const 0, by simp, fun y ↦ ?_⟩
    simp only [coordinateDeriv_zero, Pi.zero_apply, mul_zero, Finset.sum_const_zero, ← Pi.zero_def,
      neg_zero]
    symm; refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hij : i = j
    · subst hij
      let φ (t : ℝ) := (1 + 2⁻¹ * Real.cos (2 * Real.pi * t))⁻¹
      have hφ : ContDiff ℝ 1 φ := (contDiff_const.add (contDiff_const.mul
        ((Real.contDiff_cos (n := 1)).comp (contDiff_const.mul contDiff_id)))).inv fun t ↦ by
          dsimp only [Function.comp_apply, id_eq]; linarith [Real.neg_one_le_cos (2 * Real.pi * t)]
      rw [show (fun z : CoordinateSpace (d + 1) ↦ harmonicTensor d z i i) = fun z ↦ φ (z 0) from
        funext fun z ↦ by simp [harmonicTensor, φ],
        coordinateDeriv_comp_proj0 d (hφ.differentiable one_ne_zero (y 0)).hasDerivAt i]; simp [hj]
    · rw [show (fun z : CoordinateSpace (d + 1) ↦ harmonicTensor d z i j) = 0 from
        funext fun z ↦ by simp [harmonicTensor, hij], coordinateDeriv_zero, Pi.zero_apply]

/-- The `(0, 0)` homogenized entry of `harmonicTensor d` equals the exact harmonic average `1`. -/
theorem homogenizedMatrix_harmonicTensor_zero_zero (d : ℕ) :
    homogenizedMatrix (harmonicTensor d) (harmonicCorrector d) 0 0 = 1 := by
  rw [homogenizedMatrix_apply, show (fun y : CoordinateSpace (d + 1) ↦ harmonicTensor d y 0 0 +
      ∑ k : Fin (d + 1), harmonicTensor d y 0 k * coordinateDeriv [k] (harmonicCorrector d 0) y) =
      fun _ ↦ (1 : ℝ) from funext fun y ↦ by
        rw [Finset.sum_eq_single 0 (fun k _ hk ↦ by
          simp [coordinateDeriv_harmonicCorrector_zero, hk]) (by simp)]
        exact harmonicFlux_zero_add_entry d y, integral_unitCube_const]

/-- **Strict Voigt Gap Witness in Dimension `d + 1`.** -/
theorem homogenizedMatrix_harmonicTensor_zero_zero_lt_voigt (d : ℕ) :
    homogenizedMatrix (harmonicTensor d) (harmonicCorrector d) 0 0 <
      ∫ y in unitCube (d + 1), harmonicTensor d y 0 0 := by
  have hq (y : CoordinateSpace (d + 1)) (η : Fin (d + 1) → ℝ) :
      (2 / 3 : ℝ) * ∑ m : Fin (d + 1), (η m) ^ 2 ≤
        ∑ m : Fin (d + 1), ∑ k : Fin (d + 1), harmonicTensor d y m k * η m * η k := by
    have hb := (uniformlyEllipticOn_harmonicTensor d).lower_bound (Set.mem_univ y) (WithLp.toLp 2 η)
    rw [Matrix.toQuadraticForm'_apply, EuclideanSpace.norm_sq_eq] at hb
    refine (le_of_eq (by simp [Real.norm_eq_abs, sq_abs])).trans (hb.trans_eq ?_)
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  let e0 : Fin (d + 1) → ℝ := Pi.single 0 1
  have hfluct : ∃ (m : Fin (d + 1)) (y : CoordinateSpace (d + 1)),
      ∑ j : Fin (d + 1), e0 j * coordinateDeriv [m] (harmonicCorrector d j) y ≠ 0 := by
    refine ⟨0, 0, ?_⟩
    rw [Finset.sum_eq_single 0 (fun j _ hj ↦ by simp [e0, hj]) (by simp)]
    simp [e0, coordinateDeriv_harmonicCorrector_zero]
  have hlt := quadForm_homogenizedMatrix_lt_voigt (contDiff_harmonicTensor d)
    (isUnitPeriodic_harmonicTensor d) (isCellCorrector_harmonicCorrector d)
    (isSymm_harmonicTensor d) (by norm_num) hq hfluct
  have hlhs : (∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
      homogenizedMatrix (harmonicTensor d) (harmonicCorrector d) i j * e0 i * e0 j) =
      homogenizedMatrix (harmonicTensor d) (harmonicCorrector d) 0 0 := by
    rw [Finset.sum_eq_single 0 (fun i _ hi ↦ by simp [e0, hi]) (by simp),
      Finset.sum_eq_single 0 (fun j _ hj ↦ by simp [e0, hj]) (by simp)]; simp [e0]
  have hrhs : (∫ y in unitCube (d + 1), ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
      harmonicTensor d y i j * e0 i * e0 j) = ∫ y in unitCube (d + 1), harmonicTensor d y 0 0 := by
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); dsimp only
    rw [Finset.sum_eq_single 0 (fun i _ hi ↦ by simp [e0, hi]) (by simp),
      Finset.sum_eq_single 0 (fun j _ hj ↦ by simp [e0, hj]) (by simp)]; simp [e0]
  rwa [hlhs, hrhs] at hlt

/-- **Section 3 Line 325 Sign-Discrepancy Counterexample.** On smooth `1`-periodic uniformly
elliptic 1D data satisfying `IsCellCorrector` and `-∂_x (a* ∂_x u₀) = f`, the flipped expression
`A₂ u₁ + A₃ u₀ - f` printed on line 325 of `main9.tex` disagrees with `f - A₂ u₁ - A₃ u₀`. -/
theorem sec3_line325_sign_discrepancy_counterexample :
    ∃ (a : CoordinateSpace 1 → Matrix (Fin 1) (Fin 1) ℝ)
      (χ : Fin 1 → CoordinateSpace 1 → ℝ) (u₀ f : CoordinateSpace 1 → ℝ),
      ContDiff ℝ ∞ a ∧ IsUnitPeriodic a ∧ UniformlyEllipticOn Set.univ a (2 / 3) 2 ∧
      (∀ j : Fin 1, IsCellCorrector a j (χ j)) ∧ ContDiff ℝ ∞ u₀ ∧ ContDiff ℝ ∞ f ∧
      (∀ x, divEllipticOp (fun _ ↦ homogenizedMatrix a χ) u₀ x = f x) ∧
      let u₁ := fun x y ↦ ∑ j : Fin 1, χ j y * coordinateDeriv [j] u₀ x
      f 0 - twoScaleOpA2 a u₁ 0 0 - twoScaleOpA3 a (fun z _ ↦ u₀ z) 0 0 ≠
        twoScaleOpA2 a u₁ 0 0 + twoScaleOpA3 a (fun z _ ↦ u₀ z) 0 0 - f 0 := by
  let a := harmonicTensor 0; let χ := harmonicCorrector 0
  let u₀ (x : CoordinateSpace 1) := (-2⁻¹ : ℝ) * (x 0) ^ 2
  let f (_ : CoordinateSpace 1) := (1 : ℝ)
  let u₁ (x y : CoordinateSpace 1) := ∑ j : Fin 1, χ j y * coordinateDeriv [j] u₀ x
  have hu₀_c {k : WithTop ℕ∞} : ContDiff ℝ k u₀ := contDiff_const.mul ((proj0 0).contDiff.pow 2)
  have hdu₀ : coordinateDeriv [0] u₀ = fun x ↦ -x 0 := funext fun x ↦ by
    have hd : HasDerivAt (fun t : ℝ ↦ (-2⁻¹ : ℝ) * t ^ 2) (-x 0) (x 0) :=
      (((hasDerivAt_id (x 0)).pow 2).const_mul (-2⁻¹ : ℝ)).congr_deriv (by simp)
    exact (coordinateDeriv_comp_proj0 0 hd 0).trans (by simp)
  have hd2u₀ (x : CoordinateSpace 1) : coordinateDeriv [0, 0] u₀ x = -1 := by
    change coordinateDeriv ([0] ++ [0]) u₀ x = -1; rw [coordinateDeriv_append, hdu₀]
    exact (coordinateDeriv_comp_proj0 0 (hasDerivAt_id (x 0)).neg 0).trans (by simp)
  refine ⟨a, χ, u₀, f, contDiff_harmonicTensor 0, isUnitPeriodic_harmonicTensor 0,
    uniformlyEllipticOn_harmonicTensor 0, isCellCorrector_harmonicCorrector 0, hu₀_c,
    contDiff_const, fun x ↦ ?_, ?_⟩
  · rw [divEllipticOp_const _ hu₀_c x, Fin.sum_univ_one, Fin.sum_univ_one,
      homogenizedMatrix_harmonicTensor_zero_zero 0, hd2u₀ x]; simp [f]
  · dsimp only
    have hA3 : twoScaleOpA3 a (fun z _ ↦ u₀ z) 0 0 = 2 / 3 := by
      change divEllipticOp (fun _ ↦ a 0) u₀ 0 = 2 / 3
      rw [divEllipticOp_const (a 0) hu₀_c 0, Fin.sum_univ_one, Fin.sum_univ_one, hd2u₀ 0]
      simp [a, harmonicTensor]; norm_num
    have hp1 : coordinateDeriv [0] (fun z ↦ ∑ j : Fin 1, a 0 0 j * coordinateDeriv [j] (u₁ z) 0) 0 =
        -1 / 3 := by
      have hfn : (fun z ↦ ∑ j : Fin 1, a 0 0 j * coordinateDeriv [j] (u₁ z) 0) =
          fun z ↦ (a 0 0 0 * coordinateDeriv [0] (χ 0) 0) * coordinateDeriv [0] u₀ z := by
        funext z; rw [Fin.sum_univ_one, show u₁ z = fun w ↦ χ 0 w * coordinateDeriv [0] u₀ z from
          funext fun _ ↦ by simp [u₁], coordinateDeriv_mul_const_apply, mul_assoc]
      rw [hfn, coordinateDeriv_const_mul_apply, ← coordinateDeriv_append [0] [0] u₀]
      change _ * coordinateDeriv [0, 0] u₀ 0 = _; rw [hd2u₀ 0]
      simp [a, χ, harmonicTensor, coordinateDeriv_harmonicCorrector_zero]; norm_num
    have hp2 : coordinateDeriv [0]
        (fun z ↦ ∑ j : Fin 1, a z 0 j * coordinateDeriv [j] (fun w ↦ u₁ w z) 0) 0 = -1 / 3 := by
      have hfn : (fun z ↦ ∑ j : Fin 1, a z 0 j * coordinateDeriv [j] (fun w ↦ u₁ w z) 0) =
          fun z ↦ (-1 : ℝ) * (a z 0 0 * χ 0 z) := by
        funext z; rw [Fin.sum_univ_one, show (fun w ↦ u₁ w z) =
          fun w ↦ χ 0 z * coordinateDeriv [0] u₀ w from funext fun _ ↦ by simp [u₁],
          coordinateDeriv_const_mul_apply, ← coordinateDeriv_append [0] [0] u₀]
        change a z 0 0 * (χ 0 z * coordinateDeriv [0, 0] u₀ 0) = _; rw [hd2u₀ 0]; ring
      rw [hfn, coordinateDeriv_const_mul_apply,
        coordinateDeriv_singleton_mul (contDiff_matrix_entry (contDiff_harmonicTensor 0) 0 0)
          ((isCellCorrector_harmonicCorrector 0 0).1.of_le one_le_two) 0 0]
      simp [harmonicTensor, harmonicCorrector, coordinateDeriv_harmonicCorrector_zero]; norm_num
    rw [twoScaleOpA2_def, Fin.sum_univ_one, Fin.sum_univ_one, hp1, hp2, hA3]; simp [f]; norm_num

end ConcreteWitness

end Papers.arxiv_2108_12942
