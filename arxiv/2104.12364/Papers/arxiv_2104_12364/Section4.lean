module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Birgit Jacob, Hans Zwart, "Observability
   for port-Hamiltonian systems", arXiv:2104.12364, https://arxiv.org/abs/2104.12364. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Semigroups.Observability.Basic
public import Papers.arxiv_2104_12364.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.Analysis.Semigroups.Generator.IteratedDomain
import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative
import TauCeti.Analysis.Semigroups.GrowthBound
import TauCeti.Analysis.Semigroups.Resolvent.Basic
import TauCeti.Analysis.Semigroups.Resolvent.Identity
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.LinearAlgebra.LinearPMap.DomainPow
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.DomainPow

/-!
# Observability of Port-Hamiltonian Systems (`Re G₀ = 0` and Lyapunov Inequalities)

Formalizes Section 4 (and Proposition 3.1 / Theorem 3.1) of Jacob–Zwart
("Observability for port-Hamiltonian systems"):

1. `PortHamiltonianSemigroup.output` and `PortHamiltonianSystem.phOutputOnPerturbed`: transport of
   `phOutput` to the semigroup complex generator domain and to `phPerturbedOperator.domain`, with
   graph-norm boundedness.
2. `PortHamiltonianSystem.R₀`, `J_swap`, `PortHamiltonianSystem.P_mat`: boundary effort/flow
   transformation and the quadratic boundary identity.
3. `PortHamiltonianSystem.energy_pair_eq_of_mem_phDomain` and
   `PortHamiltonianSemigroup.lemma_L4_1`: the port-Hamiltonian energy identity (Lemma 4.1).
4. `PortHamiltonianSystem.prop_lya` and `PortHamiltonianSystem.prop_lya_perturbed`: Lyapunov
   inequalities for `phOperator` and `phPerturbedOperator` (Proposition 4.1).
5. `PortHamiltonianSemigroup.thm_main_infinite_time`, `PortHamiltonianSemigroup.toPhDom`,
   `PortHamiltonianSemigroup.phRep_orbit_continuousOn`, and
   `PortHamiltonianSemigroup.phRep_orbit_hasDerivWithinAt`: infinite-time exact observability
   via `isExactObservableInfiniteTime_of_lyapunovIneq` and classical orbit `H S(t) x₀`
   continuity/time-differentiability foundations for finite-time observability (`Section4Main`).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate ComplexOrder ContDiff ENNReal InnerProductSpace Matrix
open scoped Matrix.Norms.Elementwise NNReal Topology

namespace Papers.arxiv_2104_12364

open SemigroupObservability SemigroupTheory TauCeti TauCeti.Semigroups

private lemma linearPMap_congr_fun {E : Type*} [AddCommGroup E] [Module ℂ E]
    {f g : E →ₗ.[ℂ] E} (h : f = g) {x : E} (hx : x ∈ f.domain) (hy : x ∈ g.domain) :
    f ⟨x, hx⟩ = g ⟨x, hy⟩ := by
  subst h; rfl

/-! ### 1. Semigroup and perturbed boundary output operators -/

namespace PortHamiltonianSemigroup

variable {n : ℕ} {sys : PortHamiltonianSystem n} (sem : PortHamiltonianSemigroup sys)

private def domCast :
    (sem.S.complexGenerator sem.hS_lin).domain →ₗ[ℂ] sys.phOperator.domain where
  toFun x := ⟨x.1, (congrArg LinearPMap.domain sem.hgen) ▸ x.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Value of `sem.S.complexGenerator sem.hS_lin` via `sys.phOperator`. -/
theorem complexGenerator_eq_phOperator
    (x : (sem.S.complexGenerator sem.hS_lin).domain) :
    sem.S.complexGenerator sem.hS_lin x =
      sys.phOperator ⟨x.1, (congrArg LinearPMap.domain sem.hgen) ▸ x.2⟩ :=
  linearPMap_congr_fun sem.hgen x.2 ((congrArg LinearPMap.domain sem.hgen) ▸ x.2)

/-- Boundary observation operator `C` transported from `sys.phOperator.domain` to the semigroup
complex generator domain `(sem.S.complexGenerator sem.hS_lin).domain`. -/
def output :
    (sem.S.complexGenerator sem.hS_lin).domain →ₗ[ℂ] EuclideanSpace ℂ (Fin n) :=
  sys.phOutput.comp sem.domCast

theorem output_eq_phOutput (x : (sem.S.complexGenerator sem.hS_lin).domain) :
    sem.output x =
      sys.phOutput ⟨x.1, (congrArg LinearPMap.domain sem.hgen) ▸ x.2⟩ := by
  rw [output, LinearMap.comp_apply, domCast]; rfl

@[simp, grind =]
theorem output_apply (x : (sem.S.complexGenerator sem.hS_lin).domain) :
    sem.output x = WithLp.toLp 2
      (sys.WC₁ *ᵥ (sys.phRep ⟨x.1, sys.phOperator_domain ▸
          ((congrArg LinearPMap.domain sem.hgen) ▸ x.2)⟩ 1).ofLp +
        sys.WC₀ *ᵥ (sys.phRep ⟨x.1, sys.phOperator_domain ▸
          ((congrArg LinearPMap.domain sem.hgen) ▸ x.2)⟩ 0).ofLp) := by
  rw [output_eq_phOutput, sys.phOutput_apply]

theorem output_graphBounded :
    IsGraphBounded (sem.S.complexGenerator sem.hS_lin) sem.output := by
  rw [isGraphBounded_iff]
  obtain ⟨K, hK, hbd⟩ := sys.phOutput_graphBounded
  refine ⟨K, hK, fun x ↦ ?_⟩
  rw [sem.output_eq_phOutput, sem.complexGenerator_eq_phOperator]
  exact hbd ⟨x.1, (congrArg LinearPMap.domain sem.hgen) ▸ x.2⟩

end PortHamiltonianSemigroup

namespace PortHamiltonianSystem

variable {n : ℕ} (sys : PortHamiltonianSystem n)

private def perturbedDomCast :
    sys.phPerturbedOperator.domain →ₗ[ℂ] sys.phOperator.domain where
  toFun x := ⟨x.1, sys.phPerturbedOperator_domain ▸ x.2⟩
  map_add' _ _ := rfl
  map_smul' c x := Subtype.ext (by simp only [RingHom.id_apply, Submodule.coe_smul])

/-- Boundary observation operator `C` restricted to `sys.phPerturbedOperator.domain`. -/
def phOutputOnPerturbed :
    sys.phPerturbedOperator.domain →ₗ[ℂ] EuclideanSpace ℂ (Fin n) :=
  sys.phOutput.comp sys.perturbedDomCast

theorem phOutputOnPerturbed_eq_phOutput (x : sys.phPerturbedOperator.domain) :
    sys.phOutputOnPerturbed x =
      sys.phOutput ⟨x.1, sys.phPerturbedOperator_domain ▸ x.2⟩ := by
  rw [phOutputOnPerturbed, LinearMap.comp_apply, perturbedDomCast]; rfl

@[simp, grind =]
theorem phOutputOnPerturbed_apply (x : sys.phPerturbedOperator.domain) :
    sys.phOutputOnPerturbed x = WithLp.toLp 2
      (sys.WC₁ *ᵥ (sys.phRep ⟨x.1, sys.phOperator_domain ▸
          (sys.phPerturbedOperator_domain ▸ x.2)⟩ 1).ofLp +
        sys.WC₀ *ᵥ (sys.phRep ⟨x.1, sys.phOperator_domain ▸
          (sys.phPerturbedOperator_domain ▸ x.2)⟩ 0).ofLp) := by
  rw [phOutputOnPerturbed_eq_phOutput, sys.phOutput_apply]

theorem phOutputOnPerturbed_graphBounded :
    IsGraphBounded sys.phPerturbedOperator sys.phOutputOnPerturbed := by
  rw [isGraphBounded_iff]
  obtain ⟨K, hK, hbd⟩ := sys.phOutput_graphBounded
  refine ⟨K * (1 + ‖sys.reG₀H‖), mul_nonneg hK (by positivity), fun x ↦ ?_⟩
  let x' : sys.phOperator.domain := ⟨x.1, sys.phPerturbedOperator_domain ▸ x.2⟩
  have hAx :
      ‖sys.phOperator x'‖ ≤ ‖sys.phPerturbedOperator x‖ + ‖sys.reG₀H‖ * ‖(x : EnergyVec sys)‖ := by
    have heq : sys.phOperator x' = sys.phPerturbedOperator x + sys.reG₀H x.1 := by
      rw [sys.phPerturbedOperator_apply x, sub_add_cancel]
    rw [heq]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (ContinuousLinearMap.le_opNorm _ _))
  calc ‖sys.phOutputOnPerturbed x‖ = ‖sys.phOutput x'‖ := by rw [phOutputOnPerturbed_eq_phOutput]
    _ ≤ K * (‖(x : EnergyVec sys)‖ + ‖sys.phOperator x'‖) := hbd x'
    _ ≤ K * ((1 + ‖sys.reG₀H‖) * (‖(x : EnergyVec sys)‖ + ‖sys.phPerturbedOperator x‖)) := by
        gcongr
        nlinarith [norm_nonneg (sys.phPerturbedOperator x), norm_nonneg sys.reG₀H,
          norm_nonneg (x : EnergyVec sys)]
    _ = K * (1 + ‖sys.reG₀H‖) * (‖(x : EnergyVec sys)‖ + ‖sys.phPerturbedOperator x‖) := by ring

end PortHamiltonianSystem

/-! ### 2. Boundary matrices `R₀`, `J_swap`, `P_mat` and quadratic boundary identity -/

/-- `2n × 2n` block swap matrix `[0 I; I 0]`. -/
def J_swap (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  Matrix.fromBlocks 0 1 1 0

theorem J_swap_def (n : ℕ) : J_swap n = Matrix.fromBlocks 0 1 1 0 := by rw [J_swap]

@[simp, grind =]
theorem J_swap_mulVec (n : ℕ) (a b : Fin n → ℂ) :
    J_swap n *ᵥ Sum.elim a b = Sum.elim b a := by
  ext i
  cases i <;> simp [J_swap, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]

namespace PortHamiltonianSystem

variable {n : ℕ} (sys : PortHamiltonianSystem n)

/-- Boundary effort/flow transformation `R₀ = (1/√2) [P₁ -P₁; I I]`. -/
def R₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • Matrix.fromBlocks sys.P₁ (-sys.P₁) 1 1

theorem R₀_def :
    sys.R₀ = ((1 / Real.sqrt 2 : ℝ) : ℂ) • Matrix.fromBlocks sys.P₁ (-sys.P₁) 1 1 := by
  rw [R₀]

@[simp, grind =]
theorem R₀_mulVec (v₁ v₀ : Fin n → ℂ) :
    sys.R₀ *ᵥ Sum.elim v₁ v₀ =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) • Sum.elim (sys.P₁ *ᵥ v₁ - sys.P₁ *ᵥ v₀) (v₁ + v₀) := by
  ext i
  cases i <;> simp [R₀, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply,
    mul_assoc, ← Finset.mul_sum, sub_eq_add_neg]

private lemma isUnit_det_P₁ : IsUnit sys.P₁.det :=
  (Matrix.isUnit_iff_isUnit_det _).mp sys.hP₁_unit

private lemma sqrt2_inv_sq :
    ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
  norm_cast
  rw [div_mul_div_comm, one_mul, ← sq, Real.sq_sqrt (by norm_num)]
  norm_num

theorem isUnit_R₀ : IsUnit sys.R₀ := by
  let R₀inv : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
    ((1 / Real.sqrt 2 : ℝ) : ℂ) • Matrix.fromBlocks sys.P₁⁻¹ 1 (-sys.P₁⁻¹) 1
  have hP₁r : sys.P₁ * sys.P₁⁻¹ = 1 := Matrix.mul_nonsing_inv _ sys.isUnit_det_P₁
  have hP₁l : sys.P₁⁻¹ * sys.P₁ = 1 := Matrix.nonsing_inv_mul _ sys.isUnit_det_P₁
  have hmul : sys.R₀ * R₀inv = 1 := by
    rw [R₀, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sqrt2_inv_sq,
      Matrix.fromBlocks_multiply]
    ext i j
    cases i <;> cases j <;>
      simp [Matrix.fromBlocks, Matrix.one_apply, hP₁r] <;> split_ifs <;> norm_num
  have hmul' : R₀inv * sys.R₀ = 1 := by
    rw [R₀, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sqrt2_inv_sq,
      Matrix.fromBlocks_multiply]
    ext i j
    cases i <;> cases j <;>
      simp [Matrix.fromBlocks, Matrix.one_apply, hP₁l] <;> split_ifs <;> norm_num
  exact ⟨⟨sys.R₀, R₀inv, hmul, hmul'⟩, rfl⟩

/-- Boundary quadratic form matrix `P = W_{BC}⁻ᴴ R₀ᴴ J_swap R₀ W_{BC}⁻¹`. -/
def P_mat : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  (sys.W_BC⁻¹)ᴴ * sys.R₀ᴴ * J_swap n * sys.R₀ * sys.W_BC⁻¹

theorem P_mat_def :
    sys.P_mat = (sys.W_BC⁻¹)ᴴ * sys.R₀ᴴ * J_swap n * sys.R₀ * sys.W_BC⁻¹ := by
  rw [P_mat]

private lemma dotProduct_conjTranspose_mulVec {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix κ ι ℂ) (v : ι → ℂ) (w : κ → ℂ) :
    star (A *ᵥ v) ⬝ᵥ w = star v ⬝ᵥ (Aᴴ *ᵥ w) := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.conjTranspose_apply,
    star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma star_P₁_mulVec_dotProduct (v w : Fin n → ℂ) :
    star (sys.P₁ *ᵥ v) ⬝ᵥ w = star v ⬝ᵥ (sys.P₁ *ᵥ w) := by
  rw [dotProduct_conjTranspose_mulVec, sys.hP₁_herm.eq]

theorem R₀_quadratic_eq (u₁ u₀ : Fin n → ℂ) :
    star (sys.R₀ *ᵥ Sum.elim u₁ u₀) ⬝ᵥ (J_swap n *ᵥ (sys.R₀ *ᵥ Sum.elim u₁ u₀)) =
      star u₁ ⬝ᵥ (sys.P₁ *ᵥ u₁) - star u₀ ⬝ᵥ (sys.P₁ *ᵥ u₀) := by
  let c : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
  let f : Fin n → ℂ := sys.P₁ *ᵥ u₁ - sys.P₁ *ᵥ u₀
  let e : Fin n → ℂ := u₁ + u₀
  have hcstar : star c = c := Complex.conj_ofReal _
  have h1 : star (sys.R₀ *ᵥ Sum.elim u₁ u₀) ⬝ᵥ (J_swap n *ᵥ (sys.R₀ *ᵥ Sum.elim u₁ u₀)) =
      (1 / 2 : ℂ) * (star f ⬝ᵥ e + star e ⬝ᵥ f) := by
    rw [R₀_mulVec, Matrix.mulVec_smul, J_swap_mulVec]
    change star (c • Sum.elim f e) ⬝ᵥ (c • Sum.elim e f) = _
    rw [star_smul, hcstar, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, sqrt2_inv_sq]
    congr 1
    simp [dotProduct, Fintype.sum_sum_type]
  have hfe : star f ⬝ᵥ e =
      star u₁ ⬝ᵥ (sys.P₁ *ᵥ u₁) + star u₁ ⬝ᵥ (sys.P₁ *ᵥ u₀) -
        star u₀ ⬝ᵥ (sys.P₁ *ᵥ u₁) - star u₀ ⬝ᵥ (sys.P₁ *ᵥ u₀) := by
    simp only [f, e, star_sub, sub_dotProduct, dotProduct_add, star_P₁_mulVec_dotProduct]
    ring
  have hef : star e ⬝ᵥ f =
      star u₁ ⬝ᵥ (sys.P₁ *ᵥ u₁) - star u₁ ⬝ᵥ (sys.P₁ *ᵥ u₀) +
        star u₀ ⬝ᵥ (sys.P₁ *ᵥ u₁) - star u₀ ⬝ᵥ (sys.P₁ *ᵥ u₀) := by
    simp only [f, e, star_add, add_dotProduct, dotProduct_sub]
    ring
  rw [h1, hfe, hef]
  ring

theorem boundary_quadratic_eq_P_mat (hWBC : IsUnit sys.W_BC) {u₁ u₀ : Fin n → ℂ}
    (hb : sys.WB₁ *ᵥ u₁ + sys.WB₀ *ᵥ u₀ = 0) :
    star u₁ ⬝ᵥ (sys.P₁ *ᵥ u₁) - star u₀ ⬝ᵥ (sys.P₁ *ᵥ u₀) =
      star (Sum.elim (0 : Fin n → ℂ) (sys.WC₁ *ᵥ u₁ + sys.WC₀ *ᵥ u₀)) ⬝ᵥ
        (sys.P_mat *ᵥ Sum.elim (0 : Fin n → ℂ) (sys.WC₁ *ᵥ u₁ + sys.WC₀ *ᵥ u₀)) := by
  let y : Fin n → ℂ := sys.WC₁ *ᵥ u₁ + sys.WC₀ *ᵥ u₀
  have hdet : IsUnit sys.W_BC.det := (Matrix.isUnit_iff_isUnit_det _).mp hWBC
  have hW : sys.W_BC *ᵥ Sum.elim u₁ u₀ = Sum.elim (0 : Fin n → ℂ) y := by
    rw [sys.W_BC_mulVec, hb]
  have hu : Sum.elim u₁ u₀ = sys.W_BC⁻¹ *ᵥ Sum.elim (0 : Fin n → ℂ) y := by
    rw [← hW, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  change _ = star (Sum.elim (0 : Fin n → ℂ) y) ⬝ᵥ (sys.P_mat *ᵥ Sum.elim (0 : Fin n → ℂ) y)
  rw [← sys.R₀_quadratic_eq u₁ u₀, hu, Matrix.mulVec_mulVec,
    dotProduct_conjTranspose_mulVec (sys.R₀ * sys.W_BC⁻¹),
    Matrix.conjTranspose_mul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  simp only [P_mat, Matrix.mul_assoc]

/-! ### 3. Energy identity `Lemma L4.1` -/

private lemma inner_toLp_toEuclideanCLM {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (x y : EuclideanSpace ℂ ι) :
    ⟪x, Matrix.toEuclideanCLM (𝕜 := ℂ) M y⟫_ℂ = star x.ofLp ⬝ᵥ (M *ᵥ y.ofLp) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, Matrix.toEuclideanCLM_apply,
    Matrix.toLpLin_apply, dotProduct, Matrix.mulVec, Pi.star_apply, starRingEnd_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma integrable_inner_W1p_clm (x : sys.phDomain)
    (M : Matrix (Fin n) (Fin n) ℂ) :
    Integrable
      (fun ζ ↦ ⟪sys.phRep x ζ, Matrix.toEuclideanCLM (𝕜 := ℂ) M (sys.phRep x ζ)⟫_ℂ)
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have hu := sys.phRep_isW1pInterval x
  have hMu := hu.memLp.continuousLinearMap_comp
    ((Matrix.toEuclideanCLM (𝕜 := ℂ) M).restrictScalars ℝ)
  refine (L2.integrable_inner (hu.memLp.toLp (sys.phRep x)) (hMu.toLp _)).congr ?_
  filter_upwards [hu.memLp.coeFn_toLp, hMu.coeFn_toLp] with ζ h1 h2
  rw [h1, h2]
  rfl

private lemma integrable_inner_W1p_clm_left (x : sys.phDomain)
    (M : Matrix (Fin n) (Fin n) ℂ) :
    Integrable
      (fun ζ ↦ ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) M (sys.phRep x ζ), sys.phRep x ζ⟫_ℂ)
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
  (Complex.conjCLE.toContinuousLinearMap.integrable_comp
      (integrable_inner_W1p_clm sys x M)).congr
    (Eventually.of_forall fun ζ ↦ by simp)

private lemma integrable_inner_W1p_P₁ (x : sys.phDomain) :
    Integrable
      (fun ζ ↦ ⟪sys.phRep x ζ, Matrix.toEuclideanCLM (𝕜 := ℂ) sys.P₁ (sys.phRepDeriv x ζ)⟫_ℂ)
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have hu := sys.phRep_isW1pInterval x
  have hPu' := hu.memLp_deriv.continuousLinearMap_comp
    ((Matrix.toEuclideanCLM (𝕜 := ℂ) sys.P₁).restrictScalars ℝ)
  refine (L2.integrable_inner (hu.memLp.toLp (sys.phRep x)) (hPu'.toLp _)).congr ?_
  filter_upwards [hu.memLp.coeFn_toLp, hPu'.coeFn_toLp] with ζ h1 h2
  rw [h1, h2]
  rfl

private lemma integrable_inner_W1p_P₁_left (x : sys.phDomain) :
    Integrable
      (fun ζ ↦ ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) sys.P₁ (sys.phRepDeriv x ζ), sys.phRep x ζ⟫_ℂ)
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
  (Complex.conjCLE.toContinuousLinearMap.integrable_comp (integrable_inner_W1p_P₁ sys x)).congr
    (Eventually.of_forall fun ζ ↦ by simp)

private lemma integral_P₁_deriv_pair (x : sys.phDomain) :
    ∫ ζ in Ioo (0 : ℝ) 1,
      (⟪Matrix.toEuclideanCLM (𝕜 := ℂ) sys.P₁ (sys.phRepDeriv x ζ), sys.phRep x ζ⟫_ℂ +
        ⟪sys.phRep x ζ, Matrix.toEuclideanCLM (𝕜 := ℂ) sys.P₁ (sys.phRepDeriv x ζ)⟫_ℂ) =
      star (sys.phRep x 1).ofLp ⬝ᵥ (sys.P₁ *ᵥ (sys.phRep x 1).ofLp) -
        star (sys.phRep x 0).ofLp ⬝ᵥ (sys.P₁ *ᵥ (sys.phRep x 0).ofLp) := by
  let u := sys.phRep x
  let u' := sys.phRepDeriv x
  have hu := sys.phRep_isW1pInterval x
  let projCLM (i : Fin n) : EuclideanSpace ℂ (Fin n) →L[ℝ] ℂ :=
    (EuclideanSpace.proj i).restrictScalars ℝ
  let conjProjCLM (i : Fin n) : EuclideanSpace ℂ (Fin n) →L[ℝ] ℂ :=
    Complex.conjCLE.toContinuousLinearMap.comp (projCLM i)
  have hu_coord : ∀ i : Fin n, IsW1pInterval 2 1 (fun ζ ↦ u ζ i) (fun ζ ↦ u' ζ i) :=
    fun i ↦ hu.clm_comp (projCLM i)
  have huc_coord : ∀ i : Fin n,
      IsW1pInterval 2 1 (fun ζ ↦ star (u ζ i)) (fun ζ ↦ star (u' ζ i)) :=
    fun i ↦ hu.clm_comp (conjProjCLM i)
  have hcoord_ibp : ∀ i j : Fin n,
      ∫ ζ in (0 : ℝ)..1, (star (u' ζ i) * u ζ j + star (u ζ i) * u' ζ j) =
        star (u 1 i) * u 1 j - star (u 0 i) * u 0 j := fun i j ↦ by
    have hgi := (hu_coord j).hasWeakLineDerivOn
    have hfi := (huc_coord i).hasWeakLineDerivOn
    have hg_ac : AbsolutelyContinuousOnInterval (fun ζ ↦ u ζ j) 0 1 :=
      hgi.absolutelyContinuousOnInterval ((hu_coord j).integrableOn_deriv one_le_two)
        (hu_coord j).continuousOn EventuallyEq.rfl zero_le_one
    have hf_ac : AbsolutelyContinuousOnInterval (fun ζ ↦ star (u ζ i)) 0 1 :=
      hfi.absolutelyContinuousOnInterval ((huc_coord i).integrableOn_deriv one_le_two)
        (huc_coord i).continuousOn EventuallyEq.rfl zero_le_one
    have hg_d : ∀ᵐ ζ, ζ ∈ uIoc (0 : ℝ) 1 → HasDerivAt (fun t ↦ u t j) (u' ζ j) ζ :=
      hgi.ae_hasDerivAt ((hu_coord j).continuousOn.mono Ioo_subset_Icc_self)
        EventuallyEq.rfl zero_le_one
    have hf_d : ∀ᵐ ζ, ζ ∈ uIoc (0 : ℝ) 1 →
        HasDerivAt (fun t ↦ star (u t i)) (star (u' ζ i)) ζ :=
      hfi.ae_hasDerivAt ((huc_coord i).continuousOn.mono Ioo_subset_Icc_self)
        EventuallyEq.rfl zero_le_one
    have hibp := hf_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hg_ac hf_d hg_d
    have hint₁ : IntervalIntegrable (fun ζ ↦ star (u' ζ i) * u ζ j) volume 0 1 :=
      (hf_ac.intervalIntegrable_of_ae_hasDerivAt hf_d).mul_continuousOn
        (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ (hu_coord j).continuousOn)
    have hint₂ : IntervalIntegrable (fun ζ ↦ star (u ζ i) * u' ζ j) volume 0 1 :=
      (hg_ac.intervalIntegrable_of_ae_hasDerivAt hg_d).continuousOn_mul
        (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ (huc_coord i).continuousOn)
    rw [intervalIntegral.integral_add hint₁ hint₂, hibp]
    ring
  have hpoint : ∀ ζ : ℝ,
      ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) sys.P₁ (sys.phRepDeriv x ζ), sys.phRep x ζ⟫_ℂ +
          ⟪sys.phRep x ζ, Matrix.toEuclideanCLM (𝕜 := ℂ) sys.P₁ (sys.phRepDeriv x ζ)⟫_ℂ =
        ∑ i : Fin n, ∑ j : Fin n,
          sys.P₁ i j * (star (u' ζ i) * u ζ j + star (u ζ i) * u' ζ j) := fun ζ ↦ by
    change ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) sys.P₁ (u' ζ), u ζ⟫_ℂ +
        ⟪u ζ, Matrix.toEuclideanCLM (𝕜 := ℂ) sys.P₁ (u' ζ)⟫_ℂ = _
    have hsym : ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) sys.P₁ (u' ζ), u ζ⟫_ℂ =
        ⟪u' ζ, Matrix.toEuclideanCLM (𝕜 := ℂ) sys.P₁ (u ζ)⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, Matrix.adjoint_toEuclideanCLM,
        sys.hP₁_herm.eq]
    rw [hsym, PiLp.inner_apply, PiLp.inner_apply]
    simp only [RCLike.inner_apply, Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, starRingEnd_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hint_ij : ∀ i j : Fin n,
      IntervalIntegrable
        (fun ζ ↦ sys.P₁ i j * (star (u' ζ i) * u ζ j + star (u ζ i) * u' ζ j)) volume 0 1 :=
    fun i j ↦ by
      have hint₁ : IntervalIntegrable (fun ζ ↦ star (u' ζ i) * u ζ j) volume 0 1 := by
        have hfi := (huc_coord i).hasWeakLineDerivOn
        have hfac := hfi.absolutelyContinuousOnInterval
          ((huc_coord i).integrableOn_deriv one_le_two)
          (huc_coord i).continuousOn EventuallyEq.rfl zero_le_one
        exact (hfac.intervalIntegrable_of_ae_hasDerivAt (hfi.ae_hasDerivAt
          ((huc_coord i).continuousOn.mono Ioo_subset_Icc_self)
          EventuallyEq.rfl zero_le_one)).mul_continuousOn
          (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ (hu_coord j).continuousOn)
      have hint₂ : IntervalIntegrable (fun ζ ↦ star (u ζ i) * u' ζ j) volume 0 1 := by
        have hgi := (hu_coord j).hasWeakLineDerivOn
        have hgac := hgi.absolutelyContinuousOnInterval
          ((hu_coord j).integrableOn_deriv one_le_two)
          (hu_coord j).continuousOn EventuallyEq.rfl zero_le_one
        exact (hgac.intervalIntegrable_of_ae_hasDerivAt (hgi.ae_hasDerivAt
          ((hu_coord j).continuousOn.mono Ioo_subset_Icc_self)
          EventuallyEq.rfl zero_le_one)).continuousOn_mul
          (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ (huc_coord i).continuousOn)
      exact (hint₁.add hint₂).const_mul _
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_congr fun ζ _ ↦ hpoint ζ]
  have hint_i : ∀ i ∈ (Finset.univ : Finset (Fin n)), IntervalIntegrable
      (fun ζ ↦ ∑ j : Fin n, sys.P₁ i j * (star (u' ζ i) * u ζ j + star (u ζ i) * u' ζ j))
      volume 0 1 := fun i _ ↦ by
    have heq : (∑ j : Fin n, fun ζ : ℝ ↦
        sys.P₁ i j * (star (u' ζ i) * u ζ j + star (u ζ i) * u' ζ j)) =
        fun ζ ↦ ∑ j : Fin n, sys.P₁ i j * (star (u' ζ i) * u ζ j + star (u ζ i) * u' ζ j) :=
      funext fun ζ ↦ Finset.sum_apply ζ Finset.univ _
    rw [← heq]
    exact IntervalIntegrable.sum Finset.univ fun j _ ↦ hint_ij i j
  rw [intervalIntegral.integral_finsetSum hint_i]
  have hsum : ∀ i : Fin n,
      ∫ ζ in (0 : ℝ)..1, ∑ j : Fin n,
        sys.P₁ i j * (star (u' ζ i) * u ζ j + star (u ζ i) * u' ζ j) =
        ∑ j : Fin n, sys.P₁ i j * (star (u 1 i) * u 1 j - star (u 0 i) * u 0 j) := fun i ↦ by
    rw [intervalIntegral.integral_finsetSum fun j _ ↦ hint_ij i j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, hcoord_ibp i j]
  simp_rw [hsum]
  dsimp only [u]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, mul_sub]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Energy identity for `sys.phOperator` on `D(A)` (Lemma 4.1, `JaZw20.tex:420-428`). -/
theorem energy_pair_eq_of_mem_phDomain (hWBC : IsUnit sys.W_BC)
    (x : sys.phOperator.domain) :
    ⟪sys.phOperator x, (x : EnergyVec sys)⟫_ℂ + ⟪(x : EnergyVec sys), sys.phOperator x⟫_ℂ =
      (1 / 2 : ℂ) *
        (star (Sum.elim (0 : Fin n → ℂ) (sys.phOutput x).ofLp) ⬝ᵥ
          (sys.P_mat *ᵥ Sum.elim (0 : Fin n → ℂ) (sys.phOutput x).ofLp)) +
      (((∫ ζ in Ioo (0 : ℝ) 1,
        ⟪sys.phRep ⟨x.1, sys.phOperator_domain ▸ x.2⟩ ζ,
          Matrix.toEuclideanCLM (𝕜 := ℂ) sys.G₀
            (sys.phRep ⟨x.1, sys.phOperator_domain ▸ x.2⟩ ζ)⟫_ℂ).re : ℝ) : ℂ) := by
  let xD : sys.phDomain := ⟨x.1, sys.phOperator_domain ▸ x.2⟩
  let u := sys.phRep xD
  let u' := sys.phRepDeriv xD
  have hL : ⟪sys.phOperator x, (x : EnergyVec sys)⟫_ℂ =
      (1 / 2 : ℂ) * ∫ ζ in Ioo (0 : ℝ) 1,
        (⟪Matrix.toEuclideanCLM (𝕜 := ℂ) sys.P₁ (u' ζ), u ζ⟫_ℂ +
          ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) sys.G₀ (u ζ), u ζ⟫_ℂ) := by
    rw [EnergyVec.inner_def]; congr 1; refine integral_congr_ae ?_
    filter_upwards [sys.phOperator_apply_toLp x, sys.phRep_ae_eq xD] with ζ hAx hu
    rw [hAx, ← hu, inner_add_left]
  have hR : ⟪(x : EnergyVec sys), sys.phOperator x⟫_ℂ =
      (1 / 2 : ℂ) * ∫ ζ in Ioo (0 : ℝ) 1,
        (⟪u ζ, Matrix.toEuclideanCLM (𝕜 := ℂ) sys.P₁ (u' ζ)⟫_ℂ +
          ⟪u ζ, Matrix.toEuclideanCLM (𝕜 := ℂ) sys.G₀ (u ζ)⟫_ℂ) := by
    rw [EnergyVec.inner_def]; congr 1; refine integral_congr_ae ?_
    filter_upwards [sys.phOperator_apply_toLp x, sys.phRep_ae_eq xD,
      ae_restrict_mem measurableSet_Ioo] with ζ hAx hu hζ
    rw [← ContinuousLinearMap.adjoint_inner_left, Matrix.adjoint_toEuclideanCLM,
      (sys.Hsmooth_isHermitian ζ (Ioo_subset_Icc_self hζ)).eq, ← hu, hAx, inner_add_right]
  have hsum_int :
      (∫ ζ in Ioo (0 : ℝ) 1,
        (⟪Matrix.toEuclideanCLM (𝕜 := ℂ) sys.P₁ (u' ζ), u ζ⟫_ℂ +
          ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) sys.G₀ (u ζ), u ζ⟫_ℂ)) +
      (∫ ζ in Ioo (0 : ℝ) 1,
        (⟪u ζ, Matrix.toEuclideanCLM (𝕜 := ℂ) sys.P₁ (u' ζ)⟫_ℂ +
          ⟪u ζ, Matrix.toEuclideanCLM (𝕜 := ℂ) sys.G₀ (u ζ)⟫_ℂ)) =
      (∫ ζ in Ioo (0 : ℝ) 1,
        (⟪Matrix.toEuclideanCLM (𝕜 := ℂ) sys.P₁ (u' ζ), u ζ⟫_ℂ +
          ⟪u ζ, Matrix.toEuclideanCLM (𝕜 := ℂ) sys.P₁ (u' ζ)⟫_ℂ)) +
      ∫ ζ in Ioo (0 : ℝ) 1,
        (⟪Matrix.toEuclideanCLM (𝕜 := ℂ) sys.G₀ (u ζ), u ζ⟫_ℂ +
          ⟪u ζ, Matrix.toEuclideanCLM (𝕜 := ℂ) sys.G₀ (u ζ)⟫_ℂ) := by
    have h1 := integrable_inner_W1p_P₁_left sys xD
    have h2 := integrable_inner_W1p_P₁ sys xD
    have h3 := integrable_inner_W1p_clm sys xD sys.G₀
    have h3' := integrable_inner_W1p_clm_left sys xD sys.G₀
    have h13 : Integrable (fun ζ ↦
        ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) sys.P₁ (u' ζ), u ζ⟫_ℂ +
          ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) sys.G₀ (u ζ), u ζ⟫_ℂ)
        (volume.restrict (Ioo (0 : ℝ) 1)) := h1.add h3'
    have h23 : Integrable (fun ζ ↦
        ⟪u ζ, Matrix.toEuclideanCLM (𝕜 := ℂ) sys.P₁ (u' ζ)⟫_ℂ +
          ⟪u ζ, Matrix.toEuclideanCLM (𝕜 := ℂ) sys.G₀ (u ζ)⟫_ℂ)
        (volume.restrict (Ioo (0 : ℝ) 1)) := h2.add h3
    have h12 : Integrable (fun ζ ↦
        ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) sys.P₁ (u' ζ), u ζ⟫_ℂ +
          ⟪u ζ, Matrix.toEuclideanCLM (𝕜 := ℂ) sys.P₁ (u' ζ)⟫_ℂ)
        (volume.restrict (Ioo (0 : ℝ) 1)) := h1.add h2
    have h33 : Integrable (fun ζ ↦
        ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) sys.G₀ (u ζ), u ζ⟫_ℂ +
          ⟪u ζ, Matrix.toEuclideanCLM (𝕜 := ℂ) sys.G₀ (u ζ)⟫_ℂ)
        (volume.restrict (Ioo (0 : ℝ) 1)) := h3'.add h3
    rw [← integral_add h13 h23, ← integral_add h12 h33]
    refine integral_congr_ae (Eventually.of_forall fun ζ ↦ by ring)
  have hG_re :
      (1 / 2 : ℂ) * ∫ ζ in Ioo (0 : ℝ) 1,
        (⟪Matrix.toEuclideanCLM (𝕜 := ℂ) sys.G₀ (u ζ), u ζ⟫_ℂ +
          ⟪u ζ, Matrix.toEuclideanCLM (𝕜 := ℂ) sys.G₀ (u ζ)⟫_ℂ) =
        (((∫ ζ in Ioo (0 : ℝ) 1,
          ⟪u ζ, Matrix.toEuclideanCLM (𝕜 := ℂ) sys.G₀ (u ζ)⟫_ℂ).re : ℝ) : ℂ) := by
    have hcongr : (fun ζ ↦ ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) sys.G₀ (u ζ), u ζ⟫_ℂ +
        ⟪u ζ, Matrix.toEuclideanCLM (𝕜 := ℂ) sys.G₀ (u ζ)⟫_ℂ) =
        fun ζ ↦ algebraMap ℝ ℂ
          (2 * (⟪u ζ, Matrix.toEuclideanCLM (𝕜 := ℂ) sys.G₀ (u ζ)⟫_ℂ).re) := by
      ext ζ
      rw [← inner_conj_symm (u ζ) (Matrix.toEuclideanCLM (𝕜 := ℂ) sys.G₀ (u ζ))]
      apply Complex.ext
      · rw [Complex.add_re, Complex.conj_re, Complex.coe_algebraMap, Complex.ofReal_re]; ring
      · rw [Complex.add_im, Complex.conj_im, Complex.coe_algebraMap, Complex.ofReal_im,
          add_neg_cancel]
    rw [hcongr, integral_ofReal]
    have hint := integrable_inner_W1p_clm sys xD sys.G₀
    have hre_comm := Complex.reCLM.integral_comp_comm hint
    simp_rw [Complex.reCLM_apply] at hre_comm
    have h2 : ∫ ζ in Ioo (0 : ℝ) 1,
        (2 * (⟪u ζ, Matrix.toEuclideanCLM (𝕜 := ℂ) sys.G₀ (u ζ)⟫_ℂ).re) =
        2 * ∫ ζ in Ioo (0 : ℝ) 1,
          (⟪u ζ, Matrix.toEuclideanCLM (𝕜 := ℂ) sys.G₀ (u ζ)⟫_ℂ).re :=
      integral_const_mul _ _
    dsimp only [u] at h2 hre_comm ⊢
    rw [h2, hre_comm]
    change (1 / 2 : ℂ) * ((2 * _ : ℝ) : ℂ) = _
    push_cast
    ring
  have hbd := sys.boundary_quadratic_eq_P_mat hWBC (sys.phRep_boundary_zero xD)
  have hout : sys.WC₁ *ᵥ (u 1).ofLp + sys.WC₀ *ᵥ (u 0).ofLp = (sys.phOutput x).ofLp := by
    rw [sys.phOutput_apply]
  rw [hL, hR, ← mul_add, hsum_int, mul_add, integral_P₁_deriv_pair, hbd, hout, hG_re]

end PortHamiltonianSystem

namespace PortHamiltonianSemigroup

variable {n : ℕ} {sys : PortHamiltonianSystem n}

/-- Energy identity along classical orbits `S(t) x₀` for `x₀ ∈ D(A)` (Lemma 4.1,
`JaZw20.tex:420-428`). -/
theorem lemma_L4_1 (sem : PortHamiltonianSemigroup sys) (hWBC : IsUnit sys.W_BC)
    (x₀ : (sem.S.complexGenerator sem.hS_lin).domain) (t : ℝ) :
    let xt := orbitInDomain sem.S sem.hS_lin x₀ t
    ⟪sem.S.complexGenerator sem.hS_lin xt, (xt : EnergyVec sys)⟫_ℂ +
        ⟪(xt : EnergyVec sys), sem.S.complexGenerator sem.hS_lin xt⟫_ℂ =
      (1 / 2 : ℂ) *
        (star (Sum.elim (0 : Fin n → ℂ) (sem.output xt).ofLp) ⬝ᵥ
          (sys.P_mat *ᵥ Sum.elim (0 : Fin n → ℂ) (sem.output xt).ofLp)) +
      (((∫ ζ in Ioo (0 : ℝ) 1,
        ⟪sys.phRep ⟨(xt : EnergyVec sys), sys.phOperator_domain ▸
            ((congrArg LinearPMap.domain sem.hgen) ▸ xt.2)⟩ ζ,
          Matrix.toEuclideanCLM (𝕜 := ℂ) sys.G₀
            (sys.phRep ⟨(xt : EnergyVec sys), sys.phOperator_domain ▸
              ((congrArg LinearPMap.domain sem.hgen) ▸ xt.2)⟩ ζ)⟫_ℂ).re : ℝ) : ℂ) := by
  intro xt
  let x' : sys.phOperator.domain :=
    ⟨(xt : EnergyVec sys), (congrArg LinearPMap.domain sem.hgen) ▸ xt.2⟩
  rw [sem.complexGenerator_eq_phOperator xt, sem.output_eq_phOutput xt]
  exact sys.energy_pair_eq_of_mem_phDomain hWBC x'

end PortHamiltonianSemigroup

/-! ### 4. Lyapunov inequalities (Proposition 4.1) -/

namespace PortHamiltonianSystem

variable {n : ℕ} (sys : PortHamiltonianSystem n)

/-- Lower bound on `Re (⟪A x₀, x₀⟫ + ⟪x₀, A x₀⟫)` in terms of `‖C x₀‖²` and `G₀`
(Proposition 4.1, `JaZw20.tex:460-469`). -/
theorem prop_lya (hWBC : IsUnit sys.W_BC) (x₀ : sys.phOperator.domain) :
    -(‖Matrix.toEuclideanCLM (𝕜 := ℂ) sys.P_mat‖ * ‖sys.phOutput x₀‖ ^ 2) +
        (∫ ζ in Ioo (0 : ℝ) 1,
          ⟪sys.phRep ⟨x₀.1, sys.phOperator_domain ▸ x₀.2⟩ ζ,
            Matrix.toEuclideanCLM (𝕜 := ℂ) sys.G₀
              (sys.phRep ⟨x₀.1, sys.phOperator_domain ▸ x₀.2⟩ ζ)⟫_ℂ).re ≤
      (⟪sys.phOperator x₀, (x₀ : EnergyVec sys)⟫_ℂ +
        ⟪(x₀ : EnergyVec sys), sys.phOperator x₀⟫_ℂ).re := by
  have hid := sys.energy_pair_eq_of_mem_phDomain hWBC x₀
  have hre := congrArg Complex.re hid
  rw [Complex.add_re, Complex.add_re, Complex.ofReal_re,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul] at hre
  let v : EuclideanSpace ℂ (Fin n ⊕ Fin n) :=
    WithLp.toLp 2 (Sum.elim (0 : Fin n → ℂ) (sys.phOutput x₀).ofLp)
  have hv_norm_sq : ‖v‖ ^ 2 = ‖sys.phOutput x₀‖ ^ 2 := by
    simp [v, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
  have hv_quad : star (Sum.elim (0 : Fin n → ℂ) (sys.phOutput x₀).ofLp) ⬝ᵥ
      (sys.P_mat *ᵥ Sum.elim (0 : Fin n → ℂ) (sys.phOutput x₀).ofLp) =
      ⟪v, Matrix.toEuclideanCLM (𝕜 := ℂ) sys.P_mat v⟫_ℂ :=
    (inner_toLp_toEuclideanCLM sys.P_mat v v).symm
  have hbd : |((⟪v, Matrix.toEuclideanCLM (𝕜 := ℂ) sys.P_mat v⟫_ℂ).re)| ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) sys.P_mat‖ * ‖sys.phOutput x₀‖ ^ 2 := by
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    rw [← hv_norm_sq, sq]
    calc ‖v‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) sys.P_mat v‖
        ≤ ‖v‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℂ) sys.P_mat‖ * ‖v‖) := by
          gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) sys.P_mat‖ * (‖v‖ * ‖v‖) := by ring
  have hhalf : -(‖Matrix.toEuclideanCLM (𝕜 := ℂ) sys.P_mat‖ * ‖sys.phOutput x₀‖ ^ 2) ≤
      (1 / 2 : ℝ) * (⟪v, Matrix.toEuclideanCLM (𝕜 := ℂ) sys.P_mat v⟫_ℂ).re := by
    have h1 := (neg_le_abs _).trans hbd
    have h2 : -(‖Matrix.toEuclideanCLM (𝕜 := ℂ) sys.P_mat‖ * ‖sys.phOutput x₀‖ ^ 2) ≤
        (⟪v, Matrix.toEuclideanCLM (𝕜 := ℂ) sys.P_mat v⟫_ℂ).re := by
      linarith [neg_abs_le (⟪v, Matrix.toEuclideanCLM (𝕜 := ℂ) sys.P_mat v⟫_ℂ).re]
    nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) sys.P_mat), sq_nonneg ‖sys.phOutput x₀‖]
  rw [Complex.add_re, hre, hv_quad]
  linarith

private lemma reG₀H_pair_eq (x : sys.phOperator.domain) :
    ⟪sys.reG₀H (x : EnergyVec sys), (x : EnergyVec sys)⟫_ℂ +
        ⟪(x : EnergyVec sys), sys.reG₀H (x : EnergyVec sys)⟫_ℂ =
      (((∫ ζ in Ioo (0 : ℝ) 1,
        ⟪sys.phRep ⟨x.1, sys.phOperator_domain ▸ x.2⟩ ζ,
          Matrix.toEuclideanCLM (𝕜 := ℂ) sys.G₀
            (sys.phRep ⟨x.1, sys.phOperator_domain ▸ x.2⟩ ζ)⟫_ℂ).re : ℝ) : ℂ) := by
  let xD : sys.phDomain := ⟨x.1, sys.phOperator_domain ▸ x.2⟩
  let u := sys.phRep xD
  have hL : ⟪sys.reG₀H (x : EnergyVec sys), (x : EnergyVec sys)⟫_ℂ =
      (1 / 2 : ℂ) * ∫ ζ in Ioo (0 : ℝ) 1,
        ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) sys.reG₀ (u ζ), u ζ⟫_ℂ := by
    rw [EnergyVec.inner_def]; congr 1; refine integral_congr_ae ?_
    filter_upwards [sys.reG₀H_toLp_ae' x.1, sys.phRep_ae_eq xD] with ζ hre hu
    dsimp only [u, xD] at hu ⊢
    rw [hre, ← hu]
  have hR : ⟪(x : EnergyVec sys), sys.reG₀H (x : EnergyVec sys)⟫_ℂ =
      (1 / 2 : ℂ) * ∫ ζ in Ioo (0 : ℝ) 1,
        ⟪u ζ, Matrix.toEuclideanCLM (𝕜 := ℂ) sys.reG₀ (u ζ)⟫_ℂ := by
    rw [EnergyVec.inner_def]; congr 1; refine integral_congr_ae ?_
    filter_upwards [sys.reG₀H_toLp_ae' x.1, sys.phRep_ae_eq xD,
      ae_restrict_mem measurableSet_Ioo] with ζ hre hu hζ
    dsimp only [u, xD] at hu ⊢
    rw [← ContinuousLinearMap.adjoint_inner_left, Matrix.adjoint_toEuclideanCLM,
      (sys.Hsmooth_isHermitian ζ (Ioo_subset_Icc_self hζ)).eq, hre, ← hu]
  have hpt : ∀ ζ : ℝ,
      ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) sys.reG₀ (u ζ), u ζ⟫_ℂ +
          ⟪u ζ, Matrix.toEuclideanCLM (𝕜 := ℂ) sys.reG₀ (u ζ)⟫_ℂ =
        algebraMap ℝ ℂ
          (2 * (⟪u ζ, Matrix.toEuclideanCLM (𝕜 := ℂ) sys.G₀ (u ζ)⟫_ℂ).re) := fun ζ ↦ by
    have hre_mat : Matrix.toEuclideanCLM (𝕜 := ℂ) sys.reG₀ =
        ((1 / 2 : ℝ) : ℂ) • (Matrix.toEuclideanCLM (𝕜 := ℂ) sys.G₀ +
          (Matrix.toEuclideanCLM (𝕜 := ℂ) sys.G₀).adjoint) := by
      rw [sys.reG₀_def, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
        map_smul, map_add, Matrix.adjoint_toEuclideanCLM]
    rw [hre_mat, smul_apply, add_apply, inner_smul_left, inner_smul_right,
      inner_add_left, inner_add_right, ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.adjoint_inner_right, Complex.conj_ofReal,
      ← inner_conj_symm (u ζ) (Matrix.toEuclideanCLM (𝕜 := ℂ) sys.G₀ (u ζ))]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.conj_re, Complex.coe_algebraMap]
      ring
    · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.conj_im, Complex.coe_algebraMap]
      ring
  have hint_re := integrable_inner_W1p_clm sys xD sys.reG₀
  have hint_re' := integrable_inner_W1p_clm_left sys xD sys.reG₀
  rw [hL, hR, ← mul_add, ← integral_add hint_re' hint_re,
    integral_congr_ae (Eventually.of_forall hpt), integral_ofReal]
  have hint_G := integrable_inner_W1p_clm sys xD sys.G₀
  have hre_comm := Complex.reCLM.integral_comp_comm hint_G
  simp_rw [Complex.reCLM_apply] at hre_comm
  have h2 : ∫ ζ in Ioo (0 : ℝ) 1,
      (2 * (⟪u ζ, Matrix.toEuclideanCLM (𝕜 := ℂ) sys.G₀ (u ζ)⟫_ℂ).re) =
      2 * ∫ ζ in Ioo (0 : ℝ) 1,
        (⟪u ζ, Matrix.toEuclideanCLM (𝕜 := ℂ) sys.G₀ (u ζ)⟫_ℂ).re :=
    integral_const_mul _ _
  dsimp only [u, xD] at h2 hre_comm ⊢
  rw [h2, hre_comm]
  change (1 / 2 : ℂ) * ((2 * _ : ℝ) : ℂ) = _
  push_cast
  ring

/-- Perturbed operator `A - (Re G₀) H` satisfies `SatisfiesLyapunovIneq` with scalar operator
`L = (‖P_mat‖ + 1)⁻¹ • I` and `δ = (‖P_mat‖ + 1)⁻¹ > 0`. -/
theorem prop_lya_perturbed (hWBC : IsUnit sys.W_BC) :
    SatisfiesLyapunovIneq sys.phPerturbedOperator sys.phOutputOnPerturbed
      ((((‖Matrix.toEuclideanCLM (𝕜 := ℂ) sys.P_mat‖ + 1)⁻¹ : ℝ) : ℂ) •
        ContinuousLinearMap.id ℂ (EnergyVec sys))
      (‖Matrix.toEuclideanCLM (𝕜 := ℂ) sys.P_mat‖ + 1)⁻¹ := by
  let C_P : ℝ := ‖Matrix.toEuclideanCLM (𝕜 := ℂ) sys.P_mat‖
  let δ : ℝ := (C_P + 1)⁻¹
  let L : EnergyVec sys →L[ℂ] EnergyVec sys := (δ : ℂ) • ContinuousLinearMap.id ℂ (EnergyVec sys)
  have hC_P : 0 ≤ C_P := norm_nonneg _
  have hδ_pos : 0 < δ := inv_pos.mpr (by linarith)
  refine (satisfiesLyapunovIneq_iff _ _ _ _).mpr ⟨?_, hδ_pos, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro u v
    change ⟪L u, v⟫_ℂ = ⟪u, L v⟫_ℂ
    rw [show L u = (δ : ℂ) • u from rfl, show L v = (δ : ℂ) • v from rfl,
      inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  · change δ * ‖x‖ ^ 2 ≤ (⟪x, L x⟫_ℂ).re
    simp only [L, smul_apply, ContinuousLinearMap.id_apply, inner_smul_right,
      Complex.re_ofReal_mul, inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap,
      ← Complex.ofReal_pow, Complex.ofReal_re]
    exact le_rfl
  · let x' : sys.phOperator.domain := ⟨x.1, sys.phPerturbedOperator_domain ▸ x.2⟩
    have hL_eval : L (x : EnergyVec sys) = (δ : ℂ) • (x : EnergyVec sys) := rfl
    have hpair :
        ⟪sys.phPerturbedOperator x, L (x : EnergyVec sys)⟫_ℂ +
            ⟪L (x : EnergyVec sys), sys.phPerturbedOperator x⟫_ℂ =
          (δ : ℂ) * ((⟪sys.phOperator x', (x' : EnergyVec sys)⟫_ℂ +
              ⟪(x' : EnergyVec sys), sys.phOperator x'⟫_ℂ) -
            (⟪sys.reG₀H (x' : EnergyVec sys), (x' : EnergyVec sys)⟫_ℂ +
              ⟪(x' : EnergyVec sys), sys.reG₀H (x' : EnergyVec sys)⟫_ℂ)) := by
      rw [hL_eval, sys.phPerturbedOperator_apply x, inner_smul_right, inner_smul_left,
        Complex.conj_ofReal, inner_sub_left, inner_sub_right]
      change (δ : ℂ) * _ + (δ : ℂ) * _ = _
      rw [← mul_add]
      congr 1
      ring
    have hre_pair :
        (⟪sys.phPerturbedOperator x, L (x : EnergyVec sys)⟫_ℂ +
            ⟪L (x : EnergyVec sys), sys.phPerturbedOperator x⟫_ℂ).re =
          δ * ((⟪sys.phOperator x', (x' : EnergyVec sys)⟫_ℂ +
              ⟪(x' : EnergyVec sys), sys.phOperator x'⟫_ℂ).re -
            (∫ ζ in Ioo (0 : ℝ) 1,
              ⟪sys.phRep ⟨x'.1, sys.phOperator_domain ▸ x'.2⟩ ζ,
                Matrix.toEuclideanCLM (𝕜 := ℂ) sys.G₀
                  (sys.phRep ⟨x'.1, sys.phOperator_domain ▸ x'.2⟩ ζ)⟫_ℂ).re) := by
      rw [hpair, Complex.re_ofReal_mul, Complex.sub_re, reG₀H_pair_eq sys x', Complex.ofReal_re]
    have hlya := sys.prop_lya hWBC x'
    have hδCP : δ * C_P ≤ 1 := by
      rw [show δ = (C_P + 1)⁻¹ from rfl, inv_mul_le_iff₀ (by linarith)]
      linarith
    have hout : sys.phOutputOnPerturbed x = sys.phOutput x' := sys.phOutputOnPerturbed_eq_phOutput x
    rw [hre_pair, hout]
    nlinarith [sq_nonneg ‖sys.phOutput x'‖]

end PortHamiltonianSystem

/-! ### 5. Infinite-time and finite-time main theorems (Theorem 3.1, Proposition 3.1) -/

namespace PortHamiltonianSystem

variable {n : ℕ} (sys : PortHamiltonianSystem n)

private lemma re_inner_G₀_eq_zero_of_reG₀_eq_zero (hre : sys.reG₀ = 0)
    (v : EuclideanSpace ℂ (Fin n)) :
    (⟪v, Matrix.toEuclideanCLM (𝕜 := ℂ) sys.G₀ v⟫_ℂ).re = 0 := by
  have hskew : sys.G₀ᴴ = -sys.G₀ := by
    have h := congrArg ((2 : ℂ) • ·) hre
    rw [sys.reG₀_def, smul_smul, show (2 : ℂ) * (1 / 2 : ℂ) = 1 by norm_num, one_smul,
      smul_zero] at h
    exact eq_neg_of_add_eq_zero_right h
  have hsum : ⟪v, Matrix.toEuclideanCLM (𝕜 := ℂ) sys.G₀ v⟫_ℂ +
      (starRingEnd ℂ) ⟪v, Matrix.toEuclideanCLM (𝕜 := ℂ) sys.G₀ v⟫_ℂ = 0 := by
    rw [inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right,
      Matrix.adjoint_toEuclideanCLM, hskew, map_neg, neg_apply,
      inner_neg_right, add_neg_cancel]
  have hsum_re := congrArg Complex.re hsum
  rw [Complex.add_re, Complex.conj_re, Complex.zero_re] at hsum_re
  linarith

/-- When `Re G₀ = 0`, the real part of `∫₀¹ ⟪(H x)(ζ), G₀ (H x)(ζ)⟫ dζ` vanishes. -/
theorem integral_re_inner_G₀_eq_zero (hre : sys.reG₀ = 0) (x : sys.phDomain) :
    (∫ ζ in Ioo (0 : ℝ) 1,
      ⟪sys.phRep x ζ, Matrix.toEuclideanCLM (𝕜 := ℂ) sys.G₀ (sys.phRep x ζ)⟫_ℂ).re = 0 := by
  have hcomm := Complex.reCLM.integral_comp_comm (integrable_inner_W1p_clm sys x sys.G₀)
  simp_rw [Complex.reCLM_apply] at hcomm
  rw [← hcomm]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun ζ ↦ ?_)
  exact sys.re_inner_G₀_eq_zero_of_reG₀_eq_zero hre (sys.phRep x ζ)

/-- Uniform sup-norm bound on `sys.phRep x` over `[0, 1]` by the graph norm of `sys.phOperator`. -/
theorem norm_phRep_le_graphNorm :
    ∃ C_rep : ℝ, 0 ≤ C_rep ∧ ∀ (x : sys.phOperator.domain) (ζ : ℝ), ζ ∈ Icc (0 : ℝ) 1 →
      ‖sys.phRep ⟨x.1, sys.phOperator_domain ▸ x.2⟩ ζ‖ ≤
        C_rep * (‖(x : EnergyVec sys)‖ + ‖sys.phOperator x‖) := by
  obtain ⟨c₁, _, hc₁_pos, _, hbd⟩ := EnergyVec.exists_norm_equiv sys
  let clm (M : Matrix (Fin n) (Fin n) ℂ) := Matrix.toEuclideanCLM (𝕜 := ℂ) M
  let CH_op := (n : ℝ) * sys.CH_bound
  let CP₁_op := ‖clm sys.P₁⁻¹‖
  let CG₀_op := ‖clm sys.G₀‖
  let C_x := CH_op * c₁⁻¹ + CP₁_op * (CG₀_op * CH_op * c₁⁻¹)
  let C_Ax := CP₁_op * c₁⁻¹
  have hL1 : ∀ z : EnergyVec sys, ∫ ζ in Ioo (0 : ℝ) 1, ‖z.toLp ζ‖ ≤ c₁⁻¹ * ‖z‖ := fun z ↦ by
    have _ := Real.isFiniteMeasure_restrict_Ioo 0 1
    have hLp : ∫ ζ in Ioo (0 : ℝ) 1, ‖z.toLp ζ‖ ≤ ‖z.toLp‖ := by
      simpa [Measure.restrict_apply_univ, Real.volume_Ioo] using Lp.integral_norm_le_mul_norm z.toLp
    exact hLp.trans (by rw [inv_mul_eq_div, le_div_iff₀' hc₁_pos]; exact (hbd z).1)
  refine ⟨max C_x C_Ax, le_max_of_le_right (mul_nonneg (norm_nonneg _) (inv_nonneg.mpr hc₁_pos.le)),
    fun x ζ hζ ↦ ?_⟩
  let xD : sys.phDomain := ⟨x.1, sys.phOperator_domain ▸ x.2⟩
  have hu := sys.phRep_isW1pInterval xD
  have hu_int : IntegrableOn (fun ξ ↦ ‖sys.phRep xD ξ‖) (Ioo (0 : ℝ) 1) volume :=
    (hu.continuousOn.norm.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hu_le : ∫ ξ in Ioo (0 : ℝ) 1, ‖sys.phRep xD ξ‖ ≤ CH_op * c₁⁻¹ * ‖(x : EnergyVec sys)‖ := by
    have hmono : ∫ ξ in Ioo (0 : ℝ) 1, ‖sys.phRep xD ξ‖ ≤
        ∫ ξ in Ioo (0 : ℝ) 1, CH_op * ‖x.1.toLp ξ‖ := by
      refine integral_mono_ae hu_int (((Lp.memLp x.1.toLp).integrable one_le_two).norm.const_mul
        CH_op) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo, sys.phRep_ae_eq xD] with ξ hξ heq
      rw [heq]
      exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
        (sys.toEuclideanCLM_Hsmooth_norm_le ξ (Ioo_subset_Icc_self hξ)) (norm_nonneg _))
    rw [integral_const_mul] at hmono
    exact hmono.trans ((mul_le_mul_of_nonneg_left (hL1 x.1)
      (mul_nonneg (Nat.cast_nonneg n) sys.hCH_bound_nonneg)).trans_eq (by ring))
  have hu'_le : ∫ ξ in Ioo (0 : ℝ) 1, ‖sys.phRepDeriv xD ξ‖ ≤
      CP₁_op * (CG₀_op * CH_op * c₁⁻¹) * ‖(x : EnergyVec sys)‖ + C_Ax * ‖sys.phOperator x‖ := by
    have hae : (fun ξ ↦ ‖sys.phRepDeriv xD ξ‖) ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        fun ξ ↦ CP₁_op * (‖(sys.phOperator x).toLp ξ‖ + CG₀_op * ‖sys.phRep xD ξ‖) := by
      filter_upwards [sys.phOperator_apply_toLp x] with ξ hAx
      rw [show sys.phRepDeriv xD ξ = clm sys.P₁⁻¹
          ((sys.phOperator x).toLp ξ - clm sys.G₀ (sys.phRep xD ξ)) from by
        rw [hAx, add_sub_cancel_right, ← mul_apply_eq_comp, ← map_mul,
          Matrix.nonsing_inv_mul _ sys.isUnit_det_P₁, map_one, one_apply_eq_self]]
      exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans (add_le_add le_rfl (ContinuousLinearMap.le_opNorm _ _)))
        (norm_nonneg _))
    have hint_Ax := ((Lp.memLp (sys.phOperator x).toLp).integrable one_le_two).norm
    calc ∫ ξ in Ioo (0 : ℝ) 1, ‖sys.phRepDeriv xD ξ‖
        ≤ ∫ ξ in Ioo (0 : ℝ) 1,
            CP₁_op * (‖(sys.phOperator x).toLp ξ‖ + CG₀_op * ‖sys.phRep xD ξ‖) :=
          integral_mono_ae (hu.integrableOn_deriv one_le_two).norm
            ((hint_Ax.add (hu_int.const_mul CG₀_op)).const_mul CP₁_op) hae
      _ ≤ CP₁_op * (c₁⁻¹ * ‖sys.phOperator x‖ +
            CG₀_op * (CH_op * c₁⁻¹ * ‖(x : EnergyVec sys)‖)) := by
          rw [integral_const_mul, integral_add hint_Ax (hu_int.const_mul CG₀_op),
            integral_const_mul]
          gcongr
          exact hL1 (sys.phOperator x)
      _ = CP₁_op * (CG₀_op * CH_op * c₁⁻¹) * ‖(x : EnergyVec sys)‖ +
            C_Ax * ‖sys.phOperator x‖ := by ring
  have hsob := hu.hasWeakLineDerivOn.norm_le_setAverage_add_integral zero_lt_one
    (hu.integrableOn_deriv one_le_two) hu.continuousOn EventuallyEq.rfl hζ
  rw [setAverage_eq, Measure.real, Real.volume_Ioo] at hsob
  norm_num at hsob
  have h2 := add_le_add
    (mul_le_mul_of_nonneg_right (le_max_left C_x C_Ax) (norm_nonneg x.1))
    (mul_le_mul_of_nonneg_right (le_max_right C_x C_Ax) (norm_nonneg (sys.phOperator x)))
  linarith

/-- Pointwise subtraction compatibility for continuous representatives `sys.phRep` on `[0, 1]`. -/
theorem phRep_sub_eqOn (x y : sys.phDomain) :
    EqOn (fun ζ ↦ sys.phRep x ζ - sys.phRep y ζ) (sys.phRep (x - y)) (Icc (0 : ℝ) 1) := by
  intro ζ hζ
  have h1 := sys.phRep_add_eqOn x (-y) hζ
  have h2 := sys.phRep_smul_eqOn (-1 : ℂ) y hζ
  simp only [Pi.add_apply, neg_one_smul] at h1 h2
  dsimp only
  rw [show x - y = x + -y from sub_eq_add_neg x y, ← h1, ← h2, sub_eq_add_neg]

end PortHamiltonianSystem

namespace PortHamiltonianSemigroup

variable {n : ℕ} {sys : PortHamiltonianSystem n}

/-- Infinite-time exact observability for strongly stable port-Hamiltonian systems with
invertible `W_BC` and `Re G₀ = 0` (Theorem 3.1 infinite-time consequence via Proposition 4.1,
`JaZw20.tex:345-357, 472`). -/
theorem thm_main_infinite_time (sem : PortHamiltonianSemigroup sys)
    (hWBC : IsUnit sys.W_BC) (hstab : sem.S.IsStronglyStable) (hre : sys.reG₀ = 0) :
    IsExactObservableInfiniteTime sem.S sem.hS_lin sem.output := by
  let C_P : ℝ := ‖Matrix.toEuclideanCLM (𝕜 := ℂ) sys.P_mat‖
  let δ : ℝ := (C_P + 1)⁻¹
  let L : EnergyVec sys →L[ℂ] EnergyVec sys :=
    (δ : ℂ) • ContinuousLinearMap.id ℂ (EnergyVec sys)
  have hC_P : 0 ≤ C_P := norm_nonneg _
  have hδ_pos : 0 < δ := inv_pos.mpr (by linarith)
  have hlyap : SatisfiesLyapunovIneq (sem.S.complexGenerator sem.hS_lin) sem.output L δ := by
    refine (satisfiesLyapunovIneq_iff _ _ _ _).mpr ⟨?_, hδ_pos, fun x ↦ ?_, fun x ↦ ?_⟩
    · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
      intro u v
      change ⟪L u, v⟫_ℂ = ⟪u, L v⟫_ℂ
      rw [show L u = (δ : ℂ) • u from rfl, show L v = (δ : ℂ) • v from rfl,
        inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    · change δ * ‖x‖ ^ 2 ≤ (⟪x, L x⟫_ℂ).re
      simp only [L, smul_apply, ContinuousLinearMap.id_apply, inner_smul_right,
        Complex.re_ofReal_mul, inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap,
        ← Complex.ofReal_pow, Complex.ofReal_re]
      exact le_rfl
    · let x' : sys.phOperator.domain := ⟨x.1, (congrArg LinearPMap.domain sem.hgen) ▸ x.2⟩
      have hL_eval : L (x : EnergyVec sys) = (δ : ℂ) • (x : EnergyVec sys) := rfl
      have hpair :
          (⟪sem.S.complexGenerator sem.hS_lin x, L (x : EnergyVec sys)⟫_ℂ +
            ⟪L (x : EnergyVec sys), sem.S.complexGenerator sem.hS_lin x⟫_ℂ).re =
            δ * (⟪sys.phOperator x', (x' : EnergyVec sys)⟫_ℂ +
              ⟪(x' : EnergyVec sys), sys.phOperator x'⟫_ℂ).re := by
        rw [hL_eval, sem.complexGenerator_eq_phOperator x, inner_smul_right, inner_smul_left,
          Complex.conj_ofReal]
        change ((δ : ℂ) * _ + (δ : ℂ) * _).re = _
        rw [← mul_add, Complex.re_ofReal_mul]
      have hlya := sys.prop_lya hWBC x'
      have hG0 := sys.integral_re_inner_G₀_eq_zero hre ⟨x'.1, sys.phOperator_domain ▸ x'.2⟩
      rw [hG0, add_zero] at hlya
      have hδCP : δ * C_P ≤ 1 := by
        rw [show δ = (C_P + 1)⁻¹ from rfl, inv_mul_le_iff₀ (by linarith)]
        linarith
      rw [hpair, sem.output_eq_phOutput x]
      nlinarith [sq_nonneg ‖sys.phOutput x'‖]
  exact isExactObservableInfiniteTime_of_lyapunovIneq sem.hS_lin hstab sem.output_graphBounded
    hlyap

/-- Transport an element of `(sem.S.complexGenerator sem.hS_lin).domain` into
`sys.phDomain`. -/
def toPhDom (sem : PortHamiltonianSemigroup sys)
    (x : (sem.S.complexGenerator sem.hS_lin).domain) : sys.phDomain :=
  ⟨(x : EnergyVec sys),
    sys.phOperator_domain ▸ ((congrArg LinearPMap.domain sem.hgen) ▸ x.2)⟩

@[simp, grind =]
theorem coe_toPhDom (sem : PortHamiltonianSemigroup sys)
    (x : (sem.S.complexGenerator sem.hS_lin).domain) :
    ((sem.toPhDom x : sys.phDomain) : EnergyVec sys) = (x : EnergyVec sys) := by
  rw [toPhDom]

/-- Transport an element of `(sem.S.complexGenerator sem.hS_lin).domain` into
`sys.phOperator.domain`. -/
def toPhOpDom (sem : PortHamiltonianSemigroup sys)
    (x : (sem.S.complexGenerator sem.hS_lin).domain) : sys.phOperator.domain :=
  ⟨(x : EnergyVec sys), (congrArg LinearPMap.domain sem.hgen) ▸ x.2⟩

@[simp, grind =]
theorem coe_toPhOpDom (sem : PortHamiltonianSemigroup sys)
    (x : (sem.S.complexGenerator sem.hS_lin).domain) :
    ((sem.toPhOpDom x : sys.phOperator.domain) : EnergyVec sys) = (x : EnergyVec sys) := by
  rw [toPhOpDom]

theorem phOperator_toPhOpDom (sem : PortHamiltonianSemigroup sys)
    (x : (sem.S.complexGenerator sem.hS_lin).domain) :
    sys.phOperator (sem.toPhOpDom x) = sem.S.complexGenerator sem.hS_lin x :=
  (sem.complexGenerator_eq_phOperator x).symm

/-- Joint continuity of `(t, ζ) ↦ (H S(t) x₀)(ζ)` on `ℝ × [0, 1]` for `x₀ ∈ D(A)`. -/
theorem phRep_orbit_continuousOn (sem : PortHamiltonianSemigroup sys)
    (x₀ : (sem.S.complexGenerator sem.hS_lin).domain) :
    ContinuousOn
      (fun p : ℝ × ℝ ↦
        sys.phRep (sem.toPhDom (orbitInDomain sem.S sem.hS_lin x₀ p.1)) p.2)
      (univ ×ˢ Icc (0 : ℝ) 1) := by
  obtain ⟨C_rep, hC_rep, hbd⟩ := sys.norm_phRep_le_graphNorm
  let A := sem.S.complexGenerator sem.hS_lin
  let ox := orbitInDomain sem.S sem.hS_lin x₀
  intro p₀ hp₀
  have hζ₀ : p₀.2 ∈ Icc (0 : ℝ) 1 := hp₀.2
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hcont₁⟩ := Metric.continuousWithinAt_iff.mp
    (sys.phRep_continuousOn (sem.toPhDom (ox p₀.1)) p₀.2 hζ₀) (ε / 2) (half_pos hε)
  have htend_x : Tendsto (fun t ↦ ‖sem.S.realOperator t (x₀ : EnergyVec sys) -
      sem.S.realOperator p₀.1 (x₀ : EnergyVec sys)‖) (𝓝 p₀.1) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp
      ((sem.S.continuous_realOperator_apply (x₀ : EnergyVec sys)).continuousAt (x := p₀.1))
  have htend_Ax : Tendsto (fun t ↦ ‖sem.S.realOperator t (A x₀) -
      sem.S.realOperator p₀.1 (A x₀)‖) (𝓝 p₀.1) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp
      ((sem.S.continuous_realOperator_apply (A x₀)).continuousAt (x := p₀.1))
  have htend_sum : Tendsto (fun t ↦ C_rep * (‖sem.S.realOperator t (x₀ : EnergyVec sys) -
      sem.S.realOperator p₀.1 (x₀ : EnergyVec sys)‖ +
      ‖sem.S.realOperator t (A x₀) - sem.S.realOperator p₀.1 (A x₀)‖)) (𝓝 p₀.1) (𝓝 0) := by
    simpa only [add_zero, mul_zero] using (htend_x.add htend_Ax).const_mul C_rep
  obtain ⟨δ₂, hδ₂, hcont₂⟩ := Metric.mem_nhds_iff.mp
    (Metric.tendsto_nhds.mp htend_sum (ε / 2) (half_pos hε))
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun p hp hdist ↦ ?_⟩
  have hζ : p.2 ∈ Icc (0 : ℝ) 1 := hp.2
  have hdist₁ : dist p.2 p₀.2 < δ₁ :=
    (le_max_right (dist p.1 p₀.1) (dist p.2 p₀.2)).trans_lt (hdist.trans_le (min_le_left _ _))
  have hdist₂ : dist p.1 p₀.1 < δ₂ :=
    (le_max_left (dist p.1 p₀.1) (dist p.2 p₀.2)).trans_lt (hdist.trans_le (min_le_right _ _))
  have h1 : ‖sys.phRep (sem.toPhDom (ox p.1)) p.2 - sys.phRep (sem.toPhDom (ox p₀.1)) p.2‖ <
      ε / 2 := by
    have hdiff_eq : sys.phRep (sem.toPhDom (ox p.1)) p.2 -
        sys.phRep (sem.toPhDom (ox p₀.1)) p.2 =
        sys.phRep (sem.toPhDom (ox p.1 - ox p₀.1)) p.2 :=
      sys.phRep_sub_eqOn _ _ hζ
    have hle := hbd (sem.toPhOpDom (ox p.1 - ox p₀.1)) p.2 hζ
    have hnorm_sum : ‖(sem.toPhOpDom (ox p.1 - ox p₀.1) : EnergyVec sys)‖ +
        ‖sys.phOperator (sem.toPhOpDom (ox p.1 - ox p₀.1))‖ =
        ‖sem.S.realOperator p.1 (x₀ : EnergyVec sys) -
          sem.S.realOperator p₀.1 (x₀ : EnergyVec sys)‖ +
        ‖sem.S.realOperator p.1 (A x₀) - sem.S.realOperator p₀.1 (A x₀)‖ := by
      congr 1
      · dsimp only [toPhOpDom, ox]
        rw [Submodule.coe_sub, coe_orbitInDomain, coe_orbitInDomain]
      · dsimp only [toPhOpDom]
        rw [← sem.complexGenerator_eq_phOperator (ox p.1 - ox p₀.1), LinearPMap.map_sub,
          complexGenerator_orbitInDomain, complexGenerator_orbitInDomain]
    rw [hdiff_eq]
    refine hle.trans_lt ?_
    rw [hnorm_sum]
    have h2 : dist (C_rep * (‖sem.S.realOperator p.1 (x₀ : EnergyVec sys) -
        sem.S.realOperator p₀.1 (x₀ : EnergyVec sys)‖ +
        ‖sem.S.realOperator p.1 (A x₀) - sem.S.realOperator p₀.1 (A x₀)‖)) 0 < ε / 2 :=
      hcont₂ hdist₂
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hC_rep
      (add_nonneg (norm_nonneg _) (norm_nonneg _)))] at h2
  have h2 : dist (sys.phRep (sem.toPhDom (ox p₀.1)) p.2)
      (sys.phRep (sem.toPhDom (ox p₀.1)) p₀.2) < ε / 2 := hcont₁ hζ hdist₁
  calc dist (sys.phRep (sem.toPhDom (ox p.1)) p.2) (sys.phRep (sem.toPhDom (ox p₀.1)) p₀.2)
      ≤ dist (sys.phRep (sem.toPhDom (ox p.1)) p.2) (sys.phRep (sem.toPhDom (ox p₀.1)) p.2) +
          dist (sys.phRep (sem.toPhDom (ox p₀.1)) p.2) (sys.phRep (sem.toPhDom (ox p₀.1)) p₀.2) :=
        dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := by rw [dist_eq_norm]; exact add_lt_add h1 h2
    _ = ε := add_halves ε

/-- Time differentiability of `t ↦ (H S(t) x₀)(ζ)` on `[0, ∞)` for `x₀ ∈ D(A²)`
and `ζ ∈ [0, 1]`. -/
theorem phRep_orbit_hasDerivWithinAt (sem : PortHamiltonianSemigroup sys)
    (x₀ : (sem.S.complexGenerator sem.hS_lin).domain)
    (hx₀ : sem.S.complexGenerator sem.hS_lin x₀ ∈ (sem.S.complexGenerator sem.hS_lin).domain)
    {t ζ : ℝ} (ht : 0 ≤ t) (hζ : ζ ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt
      (fun s ↦ sys.phRep (sem.toPhDom (orbitInDomain sem.S sem.hS_lin x₀ s)) ζ)
      (sys.phRep (sem.toPhDom (orbitInDomain sem.S sem.hS_lin
        ⟨sem.S.complexGenerator sem.hS_lin x₀, hx₀⟩ t)) ζ)
      (Ici 0) t := by
  obtain ⟨C_rep, hC_rep, hbd⟩ := sys.norm_phRep_le_graphNorm
  let A := sem.S.complexGenerator sem.hS_lin
  let v₀ : A.domain := ⟨A x₀, hx₀⟩
  let ox := orbitInDomain sem.S sem.hS_lin x₀
  let ov := orbitInDomain sem.S sem.hS_lin v₀
  rw [hasDerivWithinAt_iff_tendsto_slope, tendsto_iff_norm_sub_tendsto_zero]
  have hx_mem : (x₀ : EnergyVec sys) ∈ sem.S.domain :=
    (sem.S.mem_complexDomain_iff sem.hS_lin _).mp (sem.S.complexGenerator_domain sem.hS_lin ▸ x₀.2)
  have hv_mem : (v₀ : EnergyVec sys) ∈ sem.S.domain :=
    (sem.S.mem_complexDomain_iff sem.hS_lin _).mp (sem.S.complexGenerator_domain sem.hS_lin ▸ v₀.2)
  have hx_deriv : HasDerivWithinAt (fun r ↦ sem.S.realOperator r (x₀ : EnergyVec sys))
      (ov t : EnergyVec sys) (Ici 0) t := by
    have h := sem.S.realOperator_hasDerivWithinAt_Ici ⟨x₀.1, hx_mem⟩ ht
    have hsub : (⟨sem.S.realOperator t x₀.1, by
        rw [sem.S.generator_domain]; exact sem.S.realOperator_mem_domain hx_mem⟩ :
        sem.S.generator.domain) = ⟨(ox t : EnergyVec sys), by
          rw [sem.S.generator_domain]
          exact (sem.S.mem_complexDomain_iff sem.hS_lin _).mp
            (sem.S.complexGenerator_domain sem.hS_lin ▸ (ox t).2)⟩ :=
      Subtype.ext (coe_orbitInDomain sem.S sem.hS_lin x₀ t).symm
    have hgen_eq : sem.S.generator ⟨sem.S.realOperator t x₀.1, by
        rw [sem.S.generator_domain]; exact sem.S.realOperator_mem_domain hx_mem⟩ =
        (ov t : EnergyVec sys) := by
      rw [congrArg sem.S.generator hsub, ← sem.S.complexGenerator_apply sem.hS_lin (ox t),
        complexGenerator_orbitInDomain, ← coe_orbitInDomain sem.S sem.hS_lin v₀ t]
    rwa [hgen_eq] at h
  have hv_deriv : HasDerivWithinAt (fun r ↦ sem.S.realOperator r (v₀ : EnergyVec sys))
      (A (ov t)) (Ici 0) t := by
    have h := sem.S.realOperator_hasDerivWithinAt_Ici ⟨v₀.1, hv_mem⟩ ht
    have hsub : (⟨sem.S.realOperator t v₀.1, by
        rw [sem.S.generator_domain]; exact sem.S.realOperator_mem_domain hv_mem⟩ :
        sem.S.generator.domain) = ⟨(ov t : EnergyVec sys), by
          rw [sem.S.generator_domain]
          exact (sem.S.mem_complexDomain_iff sem.hS_lin _).mp
            (sem.S.complexGenerator_domain sem.hS_lin ▸ (ov t).2)⟩ :=
      Subtype.ext (coe_orbitInDomain sem.S sem.hS_lin v₀ t).symm
    have hgen_eq : sem.S.generator ⟨sem.S.realOperator t v₀.1, by
        rw [sem.S.generator_domain]; exact sem.S.realOperator_mem_domain hv_mem⟩ =
        A (ov t) := by
      rw [congrArg sem.S.generator hsub, ← sem.S.complexGenerator_apply sem.hS_lin (ov t)]
    rwa [hgen_eq] at h
  have hx_slope : Tendsto (fun s ↦ ‖slope (fun r ↦ sem.S.realOperator r x₀.1) t s -
      (ov t : EnergyVec sys)‖) (𝓝[Ici 0 \ {t}] t) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (hasDerivWithinAt_iff_tendsto_slope.mp hx_deriv)
  have hv_slope : Tendsto (fun s ↦ ‖slope (fun r ↦ sem.S.realOperator r v₀.1) t s -
      A (ov t)‖) (𝓝[Ici 0 \ {t}] t) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (hasDerivWithinAt_iff_tendsto_slope.mp hv_deriv)
  have hzero : Tendsto (fun s ↦ C_rep * (‖slope (fun r ↦ sem.S.realOperator r x₀.1) t s -
      (ov t : EnergyVec sys)‖ + ‖slope (fun r ↦ sem.S.realOperator r v₀.1) t s - A (ov t)‖))
      (𝓝[Ici 0 \ {t}] t) (𝓝 0) := by
    simpa only [add_zero, mul_zero] using (hx_slope.add hv_slope).const_mul C_rep
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hzero
  filter_upwards [self_mem_nhdsWithin] with s hs
  let w : A.domain := (((s - t)⁻¹ : ℝ) : ℂ) • (ox s - ox t) - ov t
  have hto_sub : ∀ a b : A.domain, sem.toPhDom (a - b) = sem.toPhDom a - sem.toPhDom b :=
    fun _ _ ↦ Subtype.ext rfl
  have hto_smul : ∀ (c : ℂ) (a : A.domain), sem.toPhDom (c • a) = c • sem.toPhDom a :=
    fun _ _ ↦ Subtype.ext rfl
  have hdiff : slope (fun r ↦ sys.phRep (sem.toPhDom (ox r)) ζ) t s -
      sys.phRep (sem.toPhDom (ov t)) ζ = sys.phRep (sem.toPhDom w) ζ := by
    rw [slope_def_module, ← IsScalarTower.algebraMap_smul ℂ ((s - t)⁻¹), Complex.coe_algebraMap]
    have h1 := sys.phRep_sub_eqOn (sem.toPhDom (ox s)) (sem.toPhDom (ox t)) hζ
    have h2 := sys.phRep_smul_eqOn (((s - t)⁻¹ : ℝ) : ℂ) (sem.toPhDom (ox s - ox t)) hζ
    have h3 := sys.phRep_sub_eqOn (sem.toPhDom ((((s - t)⁻¹ : ℝ) : ℂ) • (ox s - ox t)))
      (sem.toPhDom (ov t)) hζ
    dsimp only at h1 h2 h3
    rw [h1, ← hto_sub, h2, ← hto_smul, h3, ← hto_sub]
  have hle := hbd (sem.toPhOpDom w) ζ hζ
  have hw_x : (sem.toPhOpDom w : EnergyVec sys) =
      slope (fun r ↦ sem.S.realOperator r x₀.1) t s - (ov t : EnergyVec sys) := by
    dsimp only [toPhOpDom, w]
    rw [Submodule.coe_sub, Submodule.coe_smul, Submodule.coe_sub, coe_orbitInDomain,
      coe_orbitInDomain, slope_def_module, ← IsScalarTower.algebraMap_smul ℂ ((s - t)⁻¹),
      Complex.coe_algebraMap]
  have hw_Ax : sys.phOperator (sem.toPhOpDom w) =
      slope (fun r ↦ sem.S.realOperator r v₀.1) t s - A (ov t) := by
    dsimp only [toPhOpDom]
    rw [← sem.complexGenerator_eq_phOperator w]
    change A w = _
    dsimp only [w]
    rw [LinearPMap.map_sub, LinearPMap.map_smul, LinearPMap.map_sub]
    dsimp only [A, ox]
    rw [complexGenerator_orbitInDomain, complexGenerator_orbitInDomain, slope_def_module,
      ← IsScalarTower.algebraMap_smul ℂ ((s - t)⁻¹), Complex.coe_algebraMap]
  change ‖slope (fun r ↦ sys.phRep (sem.toPhDom (ox r)) ζ) t s -
      sys.phRep (sem.toPhDom (ov t)) ζ‖ ≤ _
  rw [hdiff]
  change ‖sys.phRep ⟨(sem.toPhOpDom w : EnergyVec sys), _⟩ ζ‖ ≤ _
  rw [← hw_x, ← hw_Ax]
  exact hle

end PortHamiltonianSemigroup

end Papers.arxiv_2104_12364

end
