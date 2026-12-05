module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denis Nikitin, Carlos Canudas-de-Wit, Paolo
   Frasca, "A Continuation Method for Large-Scale Modeling and Control: from ODEs to PDE, a
   Round Trip", arXiv:2101.10060 (v1), https://arxiv.org/abs/2101.10060. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2101_10060.EulerKinematics
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Isotropic Reduction, Virial Pressure Convergence, and Compressible Euler Equations

This module formalizes Section V-C of Denis Nikitin, Carlos Canudas-de-Wit, and Paolo Frasca,
*"A Continuation Method for Large-Scale Modeling and Control: from ODEs to PDE, a Round Trip"*
(`arXiv:2101.10060v1`, `ODE_to_PDE_paper.tex`, lines 1133–1182),
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2101.10060».isotropic_stencil_force_eq_grad`,
  `Papers.«arxiv-2101.10060».isotropic_shell_force_eq_grad`: shell-wise reduction of
  `modeForceTerm` under local isotropy to `(ρ(x))⁻¹ ∇_x (shellBeta n r * ρ * φ(l r) * l²)`.
* `Papers.«arxiv-2101.10060».isotropicPressurePhi`,
  `Papers.«arxiv-2101.10060».isotropicPressure`,
  `Papers.«arxiv-2101.10060».isotropicPressurePhi_eq_isotropicPressure`: isotropic virial pressure
  state law $P(l) = \sum_{m \in \mathbb{N}} (\beta(\sqrt{m}) / \sqrt{m}) l^{1-n} f(l \sqrt{m})$.
* `Papers.«arxiv-2101.10060».summable_isotropicPressure_of_virial_decay`,
  `Papers.«arxiv-2101.10060».not_summable_isotropicPressure_of_forceDecay_1d`,
  `Papers.«arxiv-2101.10060».hasDerivAt_isotropicPressure`,
  `Papers.«arxiv-2101.10060».gradX_isotropicPressure_eq_tsum`: sharp virial convergence and
  termwise spatial differentiation of `isotropicPressure` from $C^1$ envelope decay of $f$ and
  $f'$.
* `Papers.«arxiv-2101.10060».IsCompressibleEulerSolution`,
  `Papers.«arxiv-2101.10060».theorem3_euler_from_isotropic_continuation`,
  `Papers.«arxiv-2101.10060».theorem3_lagrangian_to_euler`: reduction of the continued Newtonian
  particle system to the compressible Euler equations (Theorem 3) and end-to-end derivation from
  inverse-coordinate Lagrangian trajectories.

## Source correspondence

* Section V-C (`ODE_to_PDE_paper.tex`, lines 1133–1165): `\label{Isotropy_tensor}`,
  `\label{Euler_P}`, `\label{Euler_PDE}`, and Theorem 3 (`L1161–1165`). Remark 2 and the 2D/3D
  non-vacuity witnesses are formalized in `Papers.«arxiv-2101.10060».EulerGridAndWitnesses`.

## Formalization notes

* In `\label{Euler_P}` (lines 1150–1152), each lattice point $q \neq 0$ contributes a virial term
  proportional to $\|q\| f(l \|q\|)$, so convergence of the all-to-all pressure series requires
  $\int_\varepsilon^\infty s^n f(s)\,ds < \infty$ (`summable_isotropicPressure_of_virial_decay`)
  rather than $\int_\varepsilon^\infty s^{n-1} f(s)\,ds < \infty$
  (`not_summable_isotropicPressure_of_forceDecay_1d`, even for a 1D uniform lattice whose discrete
  force sum converges).
-/

public section

namespace Papers.arxiv_2101_10060

open scoped Matrix ContDiff

variable {n : ℕ}

/-! ### Isotropic Shell Reduction, Virial Pressure State Law, and Convergence -/

private theorem matDivX_sum {ι : Type*} (s : Finset ι)
    {B : ι → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hB : ∀ a ∈ s, ∀ i j, DifferentiableAt ℝ (fun y ↦ B a y i j) x) :
    matDivX (fun y ↦ ∑ a ∈ s, B a y) x = ∑ a ∈ s, matDivX (B a) x := by
  ext j
  have hrhs : (∑ a ∈ s, matDivX (B a) x).ofLp j =
      ∑ a ∈ s, ∑ i : Fin n, partialDerivX i (fun y ↦ B a y i j) x := by simp [Finset.sum_apply]
  rw [hrhs, matDivX_apply, ← Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.sum_apply]; exact partialDerivX_sum i s fun a ha ↦ hB a ha i j

private theorem gradX_mul {f g : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    gradX (fun y ↦ f y * g y) x = g x • gradX f x + f x • gradX g x := by
  ext k; simp only [gradX_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [partialDerivX_mul k hf hg]; ring

/-- General isotropic stencil reduction: for any finite stencil `(q_a)_{a ∈ S}` of common norm `r`
whose outer products sum to `β • I`, the sum of `modeForceTerm` under a $C^2$ isotropic mapping `M`
reduces to `(ρ(x))⁻¹ ∇_x (β ρ φ(l r) l²)`. -/
theorem isotropic_stencil_force_eq_grad {ι : Type*} (S : Finset ι) (q : ι → Fin n → ℤ)
    {r β : ℝ} (hnorm : ∀ a ∈ S, ‖intVecToEuclid (q a)‖ = r)
    (hsum : (∑ a ∈ S, outerProd (intVecToEuclid (q a)) (intVecToEuclid (q a))) =
      β • (1 : Matrix (Fin n) (Fin n) ℝ))
    {M : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {lam : EuclideanSpace ℝ (Fin n) → ℝ}
    {R : EuclideanSpace ℝ (Fin n) → Matrix.specialOrthogonalGroup (Fin n) ℝ}
    (hM : ContDiff ℝ 2 M) (hlam_pos : ∀ y, 0 < lam y)
    (hiso : ∀ y, jacobianX M y = lam y • (R y : Matrix (Fin n) (Fin n) ℝ))
    {φ : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hφ : DifferentiableAt ℝ (fun y ↦ φ ((lam y)⁻¹ * r)) x) :
    let ρ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ (jacobianX M y).det
    let A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ := fun y ↦ (jacobianX M y)⁻¹
    let l : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ (lam y)⁻¹
    (∑ a ∈ S, modeForceTerm φ A (q a) x) =
      (ρ x)⁻¹ • gradX (fun y ↦ β * ρ y * φ (l y * r) * l y ^ 2) x := by
  intro ρ A l
  cases n with
  | zero => ext j; exact Fin.elim0 j
  | succ d =>
    have hlam_diff := differentiable_lam_of_isotropic_jacobian (Nat.succ_pos d) hM hlam_pos hiso
    have hl_diff : Differentiable ℝ l := fun y ↦ (hlam_diff y).inv (hlam_pos y).ne'
    have hρ_diff : DifferentiableAt ℝ ρ x := by
      rw [show ρ = fun y ↦ lam y ^ (d + 1) from funext fun y ↦ by
        dsimp only [ρ]; rw [hiso y, isotropic_det]]
      exact (hlam_diff x).pow (d + 1)
    have hρ_ne : ρ x ≠ 0 := by
      dsimp only [ρ]; rw [hiso x]; exact (isotropic_det_pos (hlam_pos x) (R x)).ne'
    have hA_diff : ∀ i j, DifferentiableAt ℝ (fun y ↦ A y i j) x := fun i j ↦ by
      rw [show A = fun y ↦ (lam y ^ 2)⁻¹ • (jacobianX M y)ᵀ from funext fun y ↦
        isotropic_inv_eq_sq_inv_smul_transpose (hlam_pos y) (hiso y)]
      have hJT : DifferentiableAt ℝ (fun y ↦ (jacobianX M y)ᵀ i j) x := by
        simp only [Matrix.transpose_apply, jacobianX_apply]
        exact differentiable_partialDerivX i ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hM) x
      exact (((hlam_diff x).pow 2).inv (pow_ne_zero 2 (hlam_pos x).ne')).mul hJT
    let α : EuclideanSpace ℝ (Fin (d + 1)) → ℝ := fun y ↦ φ (l y * r)
    have hnorm_Ay : ∀ a ∈ S, ∀ y, ‖matVecApply (A y) (intVecToEuclid (q a))‖ = l y * r :=
      fun a ha y ↦ by rw [norm_matVecApply_isotropic_inv (hlam_pos y) (hiso y), hnorm a ha]
    have hterm_eq : ∀ a ∈ S, modeForceTerm φ A (q a) x =
        matDivX (fun y ↦ α y •
            (A y * outerProd (intVecToEuclid (q a)) (intVecToEuclid (q a)) * (A y)ᵀ)) x -
          α x • matVecApply (A x * outerProd (intVecToEuclid (q a)) (intVecToEuclid (q a)))
            (matDivX A x) := fun a ha ↦ by
      rw [modeForceTerm_def]; dsimp only; congr 1
      · congr 1; funext y; rw [hnorm_Ay a ha y]
      · rw [hnorm_Ay a ha x]
    have hB_diff : ∀ a ∈ S, ∀ i j, DifferentiableAt ℝ
        (fun y ↦ (α y • (A y * outerProd (intVecToEuclid (q a)) (intVecToEuclid (q a)) *
          (A y)ᵀ)) i j) x := fun a _ i j ↦ by
      let qv := intVecToEuclid (q a)
      have hh := differentiableAt_matVecApply hA_diff (differentiableAt_const qv)
      have hout : DifferentiableAt ℝ (fun y ↦
          outerProd (matVecApply (A y) qv) (matVecApply (A y) qv) i j) x := by
        simp only [outerProd_apply]
        exact ((differentiableAt_piLp 2).mp hh i).mul ((differentiableAt_piLp 2).mp hh j)
      rw [show (fun y ↦ (α y • (A y * outerProd qv qv * (A y)ᵀ)) i j) =
        fun y ↦ α y * outerProd (matVecApply (A y) qv) (matVecApply (A y) qv) i j from
        funext fun y ↦ by rw [mul_outerProd_mul_transpose, Matrix.smul_apply, smul_eq_mul]]
      exact hφ.mul hout
    have hsum1 : (fun y ↦ ∑ a ∈ S, α y •
        (A y * outerProd (intVecToEuclid (q a)) (intVecToEuclid (q a)) * (A y)ᵀ)) =
        fun y ↦ (β * α y * l y ^ 2) • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :=
      funext fun y ↦ by
        rw [← Finset.smul_sum, ← Finset.sum_mul, ← Matrix.mul_sum, hsum, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.mul_one, isotropic_inv_mul_inv_transpose (hlam_pos y) (hiso y),
          smul_smul, smul_smul]
        congr 1; dsimp only [l]; ring
    have hsum2 : (∑ a ∈ S, α x • matVecApply
        (A x * outerProd (intVecToEuclid (q a)) (intVecToEuclid (q a))) (matDivX A x)) =
        (β * α x) • matVecApply (A x) (matDivX A x) := by
      rw [← Finset.smul_sum]
      have hv_sum : (∑ a ∈ S, matVecApply
          (A x * outerProd (intVecToEuclid (q a)) (intVecToEuclid (q a))) (matDivX A x)) =
          matVecApply (A x * ∑ a ∈ S, outerProd (intVecToEuclid (q a)) (intVecToEuclid (q a)))
            (matDivX A x) := by
        rw [Matrix.mul_sum]; ext j
        have hlhs : (∑ a ∈ S, matVecApply
            (A x * outerProd (intVecToEuclid (q a)) (intVecToEuclid (q a))) (matDivX A x)).ofLp j =
            ∑ a ∈ S, ∑ k : Fin (d + 1),
              (A x * outerProd (intVecToEuclid (q a)) (intVecToEuclid (q a))) j k *
                (matDivX A x).ofLp k := by
          simp only [WithLp.ofLp_sum, Finset.sum_apply, matVecApply_apply]
        rw [hlhs, matVecApply_apply]; simp only [Matrix.sum_apply, Finset.sum_mul]
        exact Finset.sum_comm
      rw [hv_sum, hsum, Matrix.mul_smul, Matrix.mul_one, matVecApply_smul_left, smul_smul, mul_comm]
    have hlem2 := (lemma2_isotropic_divergence_zero hM hlam_pos hiso x).1
    rw [matDivX_smul hρ_diff hA_diff] at hlem2
    have hA_div : matVecApply (A x) (matDivX A x) = -((ρ x)⁻¹ * l x ^ 2) • gradX ρ x := by
      have h0 := congrArg (matVecApply (A x)) hlem2
      rw [matVecApply_add, ← matVecApply_mul, isotropic_inv_mul_inv_transpose (hlam_pos x) (hiso x),
        matVecApply_smul_left, matVecApply_one, matVecApply_smul, matVecApply_zero_right] at h0
      have h2 := congrArg ((ρ x)⁻¹ • ·) (eq_neg_of_add_eq_zero_right h0)
      rw [smul_smul, inv_mul_cancel₀ hρ_ne, one_smul, smul_neg, smul_smul] at h2
      simpa only [neg_smul] using h2
    have hαl_diff : DifferentiableAt ℝ (fun y ↦ β * α y * l y ^ 2) x :=
      ((hφ.const_mul β).mul ((hl_diff x).pow 2))
    rw [Finset.sum_congr rfl hterm_eq, Finset.sum_sub_distrib, ← matDivX_sum S hB_diff, hsum1,
      matDivX_scalar_one, hsum2, hA_div,
      show (fun y ↦ β * ρ y * α y * l y ^ 2) = fun y ↦ ρ y * (β * α y * l y ^ 2) from
        funext fun y ↦ by ring,
      gradX_mul hρ_diff hαl_diff]
    ext j; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hρ_ne]; ring

/-- Single-shell isotropic reduction: summing `modeForceTerm` over `lexSphereFinset n r` yields
`(ρ(x))⁻¹ ∇_x (shellBeta n r * ρ * φ(l r) * l²)`. -/
theorem isotropic_shell_force_eq_grad (r : ℝ)
    {M : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {lam : EuclideanSpace ℝ (Fin n) → ℝ}
    {R : EuclideanSpace ℝ (Fin n) → Matrix.specialOrthogonalGroup (Fin n) ℝ}
    (hM : ContDiff ℝ 2 M) (hlam_pos : ∀ y, 0 < lam y)
    (hiso : ∀ y, jacobianX M y = lam y • (R y : Matrix (Fin n) (Fin n) ℝ))
    {φ : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hφ : DifferentiableAt ℝ (fun y ↦ φ ((lam y)⁻¹ * r)) x) :
    let ρ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ (jacobianX M y).det
    let A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ := fun y ↦ (jacobianX M y)⁻¹
    let l : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ (lam y)⁻¹
    (∑ q ∈ lexSphereFinset n r, modeForceTerm φ A q x) =
      (ρ x)⁻¹ • gradX (fun y ↦ shellBeta n r * ρ y * φ (l y * r) * l y ^ 2) x :=
  isotropic_stencil_force_eq_grad (lexSphereFinset n r) id
    (fun _ hq ↦ (mem_lexSphereFinset.mp hq).2) (prop2_outerProd_lexSphere_sum n r)
    hM hlam_pos hiso hφ

/-- Isotropic pressure series `P = ∑_{m ∈ ℕ} β(√m) ρ φ(l √m) l²` in terms of `φ`, `ρ`, and `l`. -/
noncomputable def isotropicPressurePhi (n : ℕ) (φ : ℝ → ℝ) (ρ l : ℝ) : ℝ :=
  ∑' m : ℕ, shellBeta n (Real.sqrt m) * ρ * φ (l * Real.sqrt m) * l ^ 2

theorem isotropicPressurePhi_def (n : ℕ) (φ : ℝ → ℝ) : isotropicPressurePhi n φ =
    fun ρ l ↦ ∑' m : ℕ, shellBeta n (Real.sqrt m) * ρ * φ (l * Real.sqrt m) * l ^ 2 := by rfl
@[simp] theorem isotropicPressurePhi_apply (n : ℕ) (φ : ℝ → ℝ) (ρ l : ℝ) :
    isotropicPressurePhi n φ ρ l =
      ∑' m : ℕ, shellBeta n (Real.sqrt m) * ρ * φ (l * Real.sqrt m) * l ^ 2 := by rfl

/-- Isotropic virial pressure state law `P(l) = ∑_{m ∈ ℕ} (β(√m) / √m) l^{1 - n} f(l √m)`. -/
noncomputable def isotropicPressure (n : ℕ) (f : ℝ → ℝ) (l : ℝ) : ℝ :=
  ∑' m : ℕ, (shellBeta n (Real.sqrt m) / Real.sqrt m) * l ^ (1 - (n : ℤ)) * f (l * Real.sqrt m)

theorem isotropicPressure_def (n : ℕ) (f : ℝ → ℝ) : isotropicPressure n f = fun l ↦
    ∑' m : ℕ, (shellBeta n (Real.sqrt m) / Real.sqrt m) * l ^ (1 - (n : ℤ)) *
      f (l * Real.sqrt m) := by rfl
@[simp] theorem isotropicPressure_apply (n : ℕ) (f : ℝ → ℝ) (l : ℝ) :
    isotropicPressure n f l = ∑' m : ℕ,
      (shellBeta n (Real.sqrt m) / Real.sqrt m) * l ^ (1 - (n : ℤ)) * f (l * Real.sqrt m) := by rfl

/-- Term-by-term and series equality between `isotropicPressurePhi n (scaledForceMag f) ρ l` and
`isotropicPressure n f l` when `0 < l` and `ρ = l^{-n}`. -/
theorem isotropicPressurePhi_eq_isotropicPressure (n : ℕ) (f : ℝ → ℝ) {ρ l : ℝ} (hl : 0 < l)
    (hρ : ρ = l ^ (-(n : ℤ))) :
    (∀ m : ℕ, shellBeta n (Real.sqrt m) * ρ * scaledForceMag f (l * Real.sqrt m) * l ^ 2 =
        (shellBeta n (Real.sqrt m) / Real.sqrt m) * l ^ (1 - (n : ℤ)) * f (l * Real.sqrt m)) ∧
      isotropicPressurePhi n (scaledForceMag f) ρ l = isotropicPressure n f l := by
  have hterm : ∀ m : ℕ, shellBeta n (Real.sqrt m) * ρ * scaledForceMag f (l * Real.sqrt m) * l ^ 2 =
      (shellBeta n (Real.sqrt m) / Real.sqrt m) * l ^ (1 - (n : ℤ)) * f (l * Real.sqrt m) := by
    intro m; by_cases hm : m = 0
    · subst hm; simp [shellBeta_eq_zero_of_nonpos le_rfl]
    · have hsqrt : 0 < Real.sqrt m := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm))
      have hl_pow : l ^ (-(n : ℤ)) * l ^ 2 / l = l ^ (1 - (n : ℤ)) := by
        rw [div_eq_mul_inv, sq l, ← zpow_two l, ← zpow_neg_one l, ← zpow_add₀ hl.ne',
          ← zpow_add₀ hl.ne']
        congr 1; omega
      rw [hρ, scaledForceMag_apply, ← hl_pow]; field_simp [hl.ne', hsqrt.ne']
  exact ⟨hterm, tsum_congr hterm⟩

private theorem pow_sub_pow_le_mul {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) :
    ∀ d : ℕ, a ^ (d + 1) - b ^ (d + 1) ≤ ((d + 1 : ℕ) : ℝ) * (a - b) * a ^ d
  | 0 => by simp
  | d + 1 => by
    have ih := pow_sub_pow_le_mul hb hab d
    have h1 := mul_le_mul_of_nonneg_left ih hb
    have h2 : b * (((d + 1 : ℕ) : ℝ) * (a - b) * a ^ d) ≤
        a * (((d + 1 : ℕ) : ℝ) * (a - b) * a ^ d) :=
      mul_le_mul_of_nonneg_right hab (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (sub_nonneg.mpr hab)) (pow_nonneg (hb.trans hab) d))
    calc
      a ^ (d + 2) - b ^ (d + 2) = (a - b) * a ^ (d + 1) + b * (a ^ (d + 1) - b ^ (d + 1)) := by ring
      _ ≤ (a - b) * a ^ (d + 1) + a * (((d + 1 : ℕ) : ℝ) * (a - b) * a ^ d) := by linarith
      _ = ((d + 2 : ℕ) : ℝ) * (a - b) * a ^ (d + 1) := by push_cast; ring

/-- Lattice-shell summability criterion: for `n ≥ 1`, `l > 0`, and any nonnegative antitone
envelope `B` on `(0, ∞)` satisfying `∀ ε > 0, ∫_{(ε, ∞)} s^n B(s) ds < ∞`, the shell-weighted
series `∑' m, (β(√m)/√m) l^{1-n} B(l √m)` converges. -/
private theorem summable_shellWeight_of_virial_envelope {n : ℕ} (hn : 1 ≤ n) {l : ℝ} (hl : 0 < l)
    {B : ℝ → ℝ} (hB_nonneg : ∀ s, 0 < s → 0 ≤ B s) (hB_anti : AntitoneOn B (Set.Ioi 0))
    (hvirial : ∀ ε : ℝ, 0 < ε →
      MeasureTheory.IntegrableOn (fun s : ℝ ↦ s ^ n * B s) (Set.Ioi ε) MeasureTheory.volume) :
    Summable fun m : ℕ ↦
      (shellBeta n (Real.sqrt m) / Real.sqrt m) * l ^ (1 - (n : ℤ)) * B (l * Real.sqrt m) := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  let a : ℕ → ℝ := fun m ↦
    (shellBeta (d + 1) (Real.sqrt m) / Real.sqrt m) * l ^ (1 - ((d + 1 : ℕ) : ℤ)) *
      B (l * Real.sqrt m)
  have ha_nonneg : ∀ m, 0 ≤ a m := fun m ↦ by
    by_cases hm : m = 0
    · subst hm; simp [a, shellBeta_eq_zero_of_nonpos le_rfl]
    · have hsqrt : 0 < Real.sqrt m := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm))
      exact mul_nonneg (mul_nonneg (div_nonneg (shellBeta_nonneg _ _) hsqrt.le)
        (zpow_pos hl _).le) (hB_nonneg _ (mul_pos hl hsqrt))
  let c₀ : ℝ := l ^ (1 - ((d + 1 : ℕ) : ℤ)) / ((d + 1 : ℕ) : ℝ)
  have hc₀_nonneg : 0 ≤ c₀ := div_nonneg (zpow_pos hl _).le (Nat.cast_nonneg _)
  let g : (Fin (d + 1) → ℤ) → ℝ := fun q ↦ ‖intVecToEuclid q‖ * B (l * ‖intVecToEuclid q‖)
  have hg_nonneg : ∀ q : Fin (d + 1) → ℤ, q ≠ 0 → 0 ≤ g q := fun q hq ↦ by
    have hqv : 0 < ‖intVecToEuclid q‖ := norm_pos_iff.mpr fun h0 ↦ hq <| funext fun j ↦ by
      simpa using congrArg (fun v ↦ v.ofLp j) h0
    exact mul_nonneg hqv.le (hB_nonneg _ (mul_pos hl hqv))
  have ha_shell : ∀ m : ℕ, a m = c₀ * ∑ q ∈ lexSphereFinset (d + 1) (Real.sqrt m), g q := fun m ↦ by
    by_cases hm : m = 0
    · subst hm
      simp [a, shellBeta_eq_zero_of_nonpos le_rfl, lexSphereFinset_eq_empty_of_nonpos le_rfl]
    · have hsqrt : 0 < Real.sqrt m := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm))
      rw [Finset.sum_congr (g := fun _ ↦ Real.sqrt m * B (l * Real.sqrt m)) rfl fun q hq ↦ by
        simp only [g, (mem_lexSphereFinset.mp hq).2],
        Finset.sum_const, nsmul_eq_mul]
      dsimp only [a, c₀]; rw [shellBeta_of_pos (Nat.succ_pos d), sq]
      field_simp [hsqrt.ne', (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d) : ((d + 1 : ℕ) : ℝ) ≠ 0)]
  let box : ℕ → Finset (Fin (d + 1) → ℤ) := fun k ↦
    Fintype.piFinset fun _ : Fin (d + 1) ↦ Finset.Icc (-(k : ℤ)) (k : ℤ)
  have hbox_card : ∀ k : ℕ, (box k).card = (2 * k + 1) ^ (d + 1) := fun k ↦ by
    simp only [box, Fintype.card_piFinset, Finset.prod_const, Finset.card_fin, Int.card_Icc]
    congr 1; omega
  have hbox_mono : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → box k₁ ⊆ box k₂ := fun hk q hq ↦ by
    rw [Fintype.mem_piFinset] at hq ⊢; intro j
    rcases Finset.mem_Icc.mp (hq j) with ⟨hl1, hl2⟩; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  let cubeShell : ℕ → Finset (Fin (d + 1) → ℤ) := fun k ↦ box k \ box (k - 1)
  let Cshell : ℝ := 2 * ((d + 1 : ℕ) : ℝ) * (3 : ℝ) ^ d * Real.sqrt (d + 1 : ℕ)
  have hCshell_nonneg : 0 ≤ Cshell := by positivity
  have hcubeShell_sum : ∀ k : ℕ, 1 ≤ k →
      (∑ q ∈ cubeShell k, g q) ≤ Cshell * ((k : ℝ) ^ (d + 1) * B (l * (k : ℝ))) := fun k hk ↦ by
    have hq_bound : ∀ q ∈ cubeShell k,
        g q ≤ Real.sqrt (d + 1 : ℕ) * (k : ℝ) * B (l * (k : ℝ)) := fun q hq ↦ by
      rcases Finset.mem_sdiff.mp hq with ⟨hq_in, hq_out⟩
      rw [Fintype.mem_piFinset] at hq_in hq_out; push Not at hq_out
      rcases hq_out with ⟨j₀, hj₀⟩; rw [Finset.mem_Icc] at hj₀
      have hj₀_in := Finset.mem_Icc.mp (hq_in j₀)
      have hk_abs : (k : ℤ) ≤ |q j₀| :=
        (not_and_or.mp hj₀).elim (fun _ ↦ le_abs.mpr (Or.inr (by omega)))
          (fun _ ↦ le_abs.mpr (Or.inl (by omega)))
      have hk_real : (k : ℝ) ≤ |(q j₀ : ℝ)| := by exact_mod_cast hk_abs
      have hj₀_abs : (k : ℝ) ^ 2 ≤ (q j₀ : ℝ) ^ 2 := by
        nlinarith [sq_abs (q j₀ : ℝ), (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      have hnorm_low_sq : (k : ℝ) ^ 2 ≤ ‖intVecToEuclid q‖ ^ 2 := by
        rw [norm_sq_intVecToEuclid]
        exact hj₀_abs.trans (Finset.single_le_sum (fun j _ ↦ sq_nonneg (q j : ℝ))
          (Finset.mem_univ j₀))
      have hnorm_low : (k : ℝ) ≤ ‖intVecToEuclid q‖ := by
        nlinarith [norm_nonneg (intVecToEuclid q), (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      have hnorm_up_sq : ‖intVecToEuclid q‖ ^ 2 ≤ (Real.sqrt (d + 1 : ℕ) * (k : ℝ)) ^ 2 := by
        rw [norm_sq_intVecToEuclid, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
          show ((d + 1 : ℕ) : ℝ) * (k : ℝ) ^ 2 = ∑ _j : Fin (d + 1), (k : ℝ) ^ 2 by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rcases Finset.mem_Icc.mp (hq_in j) with ⟨h1, h2⟩
        have h1r : -(k : ℝ) ≤ (q j : ℝ) := by exact_mod_cast h1
        have h2r : (q j : ℝ) ≤ (k : ℝ) := by exact_mod_cast h2
        nlinarith
      have hnorm_up : ‖intVecToEuclid q‖ ≤ Real.sqrt (d + 1 : ℕ) * (k : ℝ) := by
        nlinarith [norm_nonneg (intVecToEuclid q),
          mul_nonneg (Real.sqrt_nonneg (d + 1 : ℕ)) (Nat.cast_nonneg k)]
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      have hB_le : B (l * ‖intVecToEuclid q‖) ≤ B (l * (k : ℝ)) :=
        hB_anti (mul_pos hl hk_pos) (mul_pos hl (hk_pos.trans_le hnorm_low))
          (mul_le_mul_of_nonneg_left hnorm_low hl.le)
      exact (mul_le_mul_of_nonneg_right hnorm_up
        (hB_nonneg _ (mul_pos hl (hk_pos.trans_le hnorm_low)))).trans
        (mul_le_mul_of_nonneg_left hB_le (mul_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg k)))
    have hcard_le : ((cubeShell k).card : ℝ) ≤ 2 * ((d + 1 : ℕ) : ℝ) * (3 * (k : ℝ)) ^ d := by
      have hsub_le : (2 * (k - 1) + 1) ^ (d + 1) ≤ (2 * k + 1) ^ (d + 1) :=
        Nat.pow_le_pow_left (by omega) (d + 1)
      rw [Finset.card_sdiff_of_subset (hbox_mono (Nat.sub_le k 1)), hbox_card k, hbox_card (k - 1),
        Nat.cast_sub hsub_le, Nat.cast_pow, Nat.cast_pow,
        show ((2 * (k - 1) + 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 by
          rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hk]; push_cast; ring,
        show ((2 * k + 1 : ℕ) : ℝ) = 2 * (k : ℝ) + 1 by push_cast; ring]
      have hk_real : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
      exact (pow_sub_pow_le_mul (a := 2 * (k : ℝ) + 1) (b := 2 * (k : ℝ) - 1)
        (by linarith) (by linarith) d).trans <| by
        rw [show ((d + 1 : ℕ) : ℝ) * ((2 * (k : ℝ) + 1) - (2 * (k : ℝ) - 1)) *
          (2 * (k : ℝ) + 1) ^ d = 2 * ((d + 1 : ℕ) : ℝ) * (2 * (k : ℝ) + 1) ^ d by ring]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) d)
          (by positivity)
    calc
      (∑ q ∈ cubeShell k, g q)
          ≤ ((cubeShell k).card : ℝ) * (Real.sqrt (d + 1 : ℕ) * (k : ℝ) * B (l * (k : ℝ))) := by
        simpa [nsmul_eq_mul] using Finset.sum_le_sum hq_bound
      _ ≤ (2 * ((d + 1 : ℕ) : ℝ) * (3 * (k : ℝ)) ^ d) *
            (Real.sqrt (d + 1 : ℕ) * (k : ℝ) * B (l * (k : ℝ))) :=
        mul_le_mul_of_nonneg_right hcard_le (mul_nonneg
          (mul_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg k))
          (hB_nonneg _ (mul_pos hl (Nat.cast_pos.mpr hk))))
      _ = Cshell * ((k : ℝ) ^ (d + 1) * B (l * (k : ℝ))) := by
        dsimp only [Cshell]; rw [mul_pow, pow_succ]; ring
  have hint_l := hvirial l hl
  let Cint : ℝ := l⁻¹ * (2 / l) ^ (d + 1)
  have hterm_int : ∀ k : ℕ, 2 ≤ k → (k : ℝ) ^ (d + 1) * B (l * (k : ℝ)) ≤
      Cint * ∫ s in Set.Ioc (((k : ℝ) - 1) * l) ((k : ℝ) * l), s ^ (d + 1) * B s := fun k hk ↦ by
    let Ik := Set.Ioc (((k : ℝ) - 1) * l) ((k : ℝ) * l)
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hIk_sub : Ik ⊆ Set.Ioi l := fun s hs ↦ lt_of_le_of_lt (by nlinarith) hs.1
    have hpt : ∀ s ∈ Ik, (k : ℝ) ^ (d + 1) * B (l * (k : ℝ)) ≤
        (2 / l) ^ (d + 1) * (s ^ (d + 1) * B s) := fun s hs ↦ by
      have hs_pos : 0 < s := hl.trans (hIk_sub hs)
      have hk_le : (k : ℝ) ≤ (2 / l) * s := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hl]; nlinarith [hs.1]
      have hB_le : B (l * (k : ℝ)) ≤ B s := by
        rw [mul_comm l (k : ℝ)]; exact hB_anti hs_pos (mul_pos (by positivity) hl) hs.2
      calc
        (k : ℝ) ^ (d + 1) * B (l * (k : ℝ))
            ≤ ((2 / l) * s) ^ (d + 1) * B (l * (k : ℝ)) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg k) hk_le (d + 1))
            (hB_nonneg _ (mul_pos hl (by positivity)))
        _ ≤ ((2 / l) * s) ^ (d + 1) * B s := mul_le_mul_of_nonneg_left hB_le (by positivity)
        _ = (2 / l) ^ (d + 1) * (s ^ (d + 1) * B s) := by rw [mul_pow, mul_assoc]
    have hconst_int : MeasureTheory.IntegrableOn
        (fun _ : ℝ ↦ (k : ℝ) ^ (d + 1) * B (l * (k : ℝ))) Ik :=
      MeasureTheory.integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)
    have hle_int := MeasureTheory.setIntegral_mono_on hconst_int
      ((hint_l.mono_set hIk_sub).const_mul ((2 / l) ^ (d + 1))) measurableSet_Ioc hpt
    dsimp only [Ik] at hle_int
    rw [MeasureTheory.setIntegral_const, Real.volume_real_Ioc,
      show (k : ℝ) * l - ((k : ℝ) - 1) * l = l by ring, max_eq_left hl.le, smul_eq_mul,
      MeasureTheory.integral_const_mul] at hle_int
    calc
      (k : ℝ) ^ (d + 1) * B (l * (k : ℝ))
          = l⁻¹ * (l * ((k : ℝ) ^ (d + 1) * B (l * (k : ℝ)))) := by field_simp [hl.ne']
      _ ≤ l⁻¹ * ((2 / l) ^ (d + 1) * ∫ s in Ik, s ^ (d + 1) * B s) :=
        mul_le_mul_of_nonneg_left hle_int (inv_nonneg.mpr hl.le)
      _ = Cint * ∫ s in Ik, s ^ (d + 1) * B s := by dsimp only [Cint]; ring
  let I_tot : ℝ := ∫ s in Set.Ioi l, s ^ (d + 1) * B s
  refine summable_of_sum_range_le (c := c₀ * Cshell * (B l + Cint * I_tot)) ha_nonneg fun M ↦ ?_
  have hdisj_shells : Set.PairwiseDisjoint (↑(Finset.range M) : Set ℕ)
      fun m ↦ lexSphereFinset (d + 1) (Real.sqrt m) := fun m₁ _ m₂ _ hne ↦ by
    simp only [Function.onFun, Finset.disjoint_left]; intro q hq₁ hq₂
    refine hne (Nat.cast_injective (R := ℝ) ?_)
    rw [← Real.sq_sqrt (Nat.cast_nonneg m₁), ← Real.sq_sqrt (Nat.cast_nonneg m₂),
      ← (mem_lexSphereFinset.mp hq₁).2, ← (mem_lexSphereFinset.mp hq₂).2]
  have hunion_sub : (Finset.range M).biUnion (fun m ↦ lexSphereFinset (d + 1) (Real.sqrt m)) ⊆
      (Finset.Icc 1 (M + 1)).biUnion cubeShell := fun q hq ↦ by
    rcases Finset.mem_biUnion.mp hq with ⟨m, hm_mem, hq_mem⟩
    rcases mem_lexSphereFinset.mp hq_mem with ⟨hlex, hnorm⟩
    have hq_ne : q ≠ 0 := ne_zero_of_toLex_pos hlex
    let k : ℕ := Finset.univ.sup fun j : Fin (d + 1) ↦ (q j).natAbs
    have hk_pos : 1 ≤ k := by
      by_contra hk0; apply hq_ne; ext j
      have hj := Finset.le_sup (f := fun i ↦ (q i).natAbs) (Finset.mem_univ j)
      simp only [Pi.zero_apply]; omega
    have hk_le : k ≤ M + 1 := Finset.sup_le fun j _ ↦ by
      have hm_le : (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast (Finset.mem_range.mp hm_mem).le
      have hj_sq : ((q j).natAbs : ℝ) ^ 2 ≤ ((M + 1 : ℕ) : ℝ) ^ 2 := calc
        ((q j).natAbs : ℝ) ^ 2 = (q j : ℝ) ^ 2 := by simp [sq_abs]
        _ ≤ ‖intVecToEuclid q‖ ^ 2 := by
          rw [norm_sq_intVecToEuclid]
          exact Finset.single_le_sum (fun i _ ↦ sq_nonneg (q i : ℝ)) (Finset.mem_univ j)
        _ = (m : ℝ) := by rw [hnorm, Real.sq_sqrt (Nat.cast_nonneg m)]
        _ ≤ ((M + 1 : ℕ) : ℝ) ^ 2 := by push_cast; nlinarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
      have hj_real : ((q j).natAbs : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by
        nlinarith [(Nat.cast_nonneg (q j).natAbs : (0 : ℝ) ≤ (q j).natAbs),
          (Nat.cast_nonneg (M + 1) : (0 : ℝ) ≤ (M + 1 : ℕ))]
      exact_mod_cast hj_real
    refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk_pos, hk_le⟩,
      Finset.mem_sdiff.mpr ⟨?_, ?_⟩⟩
    · rw [Fintype.mem_piFinset]; intro j
      have hj := Finset.le_sup (f := fun i ↦ (q i).natAbs) (Finset.mem_univ j)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro hprev; rw [Fintype.mem_piFinset] at hprev
      have hk_le_prev : k ≤ k - 1 := Finset.sup_le fun j _ ↦ by
        rcases Finset.mem_Icc.mp (hprev j) with ⟨_, _⟩; omega
      omega
  have hsum_biUnion : (∑ m ∈ Finset.range M, ∑ q ∈ lexSphereFinset (d + 1) (Real.sqrt m), g q) ≤
      ∑ k ∈ Finset.Icc 1 (M + 1), ∑ q ∈ cubeShell k, g q := by
    rw [← Finset.sum_biUnion hdisj_shells]
    have hdisj_cube : Set.PairwiseDisjoint (↑(Finset.Icc 1 (M + 1)) : Set ℕ) cubeShell :=
      fun k₁ _ k₂ _ hne ↦ by
        simp only [Function.onFun, Finset.disjoint_left]; intro q hq₁ hq₂
        rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
        · exact (Finset.mem_sdiff.mp hq₂).2 (hbox_mono (by omega) (Finset.mem_sdiff.mp hq₁).1)
        · exact hne rfl
        · exact (Finset.mem_sdiff.mp hq₁).2 (hbox_mono (by omega) (Finset.mem_sdiff.mp hq₂).1)
    rw [← Finset.sum_biUnion hdisj_cube]
    refine Finset.sum_le_sum_of_subset_of_nonneg hunion_sub fun q hq _ ↦ ?_
    rcases Finset.mem_biUnion.mp hq with ⟨k, hk_mem, hq_k⟩
    have hk1 := (Finset.mem_Icc.mp hk_mem).1
    refine hg_nonneg q fun h0 ↦ (Finset.mem_sdiff.mp hq_k).2 ?_
    rw [h0, Fintype.mem_piFinset]; intro _; simp only [Pi.zero_apply, Finset.mem_Icc]; omega
  have hsum_Icc2 : (∑ k ∈ Finset.Icc 2 (M + 1), (k : ℝ) ^ (d + 1) * B (l * (k : ℝ))) ≤
      Cint * I_tot := by
    have h1 : (∑ k ∈ Finset.Icc 2 (M + 1), (k : ℝ) ^ (d + 1) * B (l * (k : ℝ))) ≤
        Cint * ∑ k ∈ Finset.Icc 2 (M + 1),
          ∫ s in Set.Ioc (((k : ℝ) - 1) * l) ((k : ℝ) * l), s ^ (d + 1) * B s := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k hk ↦ hterm_int k (Finset.mem_Icc.mp hk).1
    have hdisj_Ioc : Set.PairwiseDisjoint (↑(Finset.Icc 2 (M + 1)) : Set ℕ)
        fun k ↦ Set.Ioc (((k : ℝ) - 1) * l) ((k : ℝ) * l) := fun k₁ _ k₂ _ hne ↦ by
      simp only [Function.onFun, Set.disjoint_left]; intro s hs₁ hs₂
      rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
      · have hr : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast (hlt : k₁ + 1 ≤ k₂)
        nlinarith [hs₁.2, hs₂.1]
      · exact hne rfl
      · have hr : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast (hgt : k₂ + 1 ≤ k₁)
        nlinarith [hs₂.2, hs₁.1]
    have hbiUnion_sub : (⋃ k ∈ Finset.Icc 2 (M + 1),
        Set.Ioc (((k : ℝ) - 1) * l) ((k : ℝ) * l)) ⊆ Set.Ioi l := fun s hs ↦ by
      rcases Set.mem_iUnion₂.mp hs with ⟨k, hk, hsk⟩
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      exact lt_of_le_of_lt (by nlinarith) hsk.1
    have h2 : (∑ k ∈ Finset.Icc 2 (M + 1),
        ∫ s in Set.Ioc (((k : ℝ) - 1) * l) ((k : ℝ) * l), s ^ (d + 1) * B s) ≤ I_tot := by
      rw [← MeasureTheory.integral_biUnion_finset (Finset.Icc 2 (M + 1))
        (fun _ _ ↦ measurableSet_Ioc) hdisj_Ioc
        (fun k hk ↦ hint_l.mono_set fun s hs ↦ hbiUnion_sub (Set.mem_biUnion hk hs))]
      exact MeasureTheory.setIntegral_mono_set hint_l
        ((MeasureTheory.ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦
          mul_nonneg (pow_nonneg (hl.trans hs).le _) (hB_nonneg s (hl.trans hs)))
        hbiUnion_sub.eventuallySubset
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hsplit_Icc : Finset.Icc 1 (M + 1) = insert 1 (Finset.Icc 2 (M + 1)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have h1_notMem : (1 : ℕ) ∉ Finset.Icc 2 (M + 1) := by simp
  have hcube_bound : (∑ k ∈ Finset.Icc 1 (M + 1), ∑ q ∈ cubeShell k, g q) ≤
      Cshell * (B l + Cint * I_tot) := calc
    (∑ k ∈ Finset.Icc 1 (M + 1), ∑ q ∈ cubeShell k, g q)
        ≤ Cshell * ∑ k ∈ Finset.Icc 1 (M + 1), (k : ℝ) ^ (d + 1) * B (l * (k : ℝ)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k hk ↦ hcubeShell_sum k (Finset.mem_Icc.mp hk).1
    _ = Cshell * (B l + ∑ k ∈ Finset.Icc 2 (M + 1), (k : ℝ) ^ (d + 1) * B (l * (k : ℝ))) := by
      rw [hsplit_Icc, Finset.sum_insert h1_notMem]; simp
    _ ≤ Cshell * (B l + Cint * I_tot) :=
      mul_le_mul_of_nonneg_left (add_le_add_right hsum_Icc2 (B l)) hCshell_nonneg
  rw [Finset.sum_congr rfl fun m _ ↦ ha_shell m, ← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left hsum_biUnion hc₀_nonneg).trans <| by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hcube_bound hc₀_nonneg

/-- Repaired convergence theorem for the isotropic virial pressure series: for `n ≥ 1`, `l > 0`,
and any nonnegative decreasing force magnitude `f` on `(0, ∞)` satisfying the virial decay
condition `∀ ε > 0, ∫_{(ε, ∞)} s^n f(s) ds < ∞`, `isotropicPressure n f l` is summable. -/
theorem summable_isotropicPressure_of_virial_decay {n : ℕ} (hn : 1 ≤ n) {l : ℝ} (hl : 0 < l)
    {f : ℝ → ℝ} (hf_nonneg : ∀ s, 0 < s → 0 ≤ f s) (hf_anti : AntitoneOn f (Set.Ioi 0))
    (hvirial : ∀ ε : ℝ, 0 < ε →
      MeasureTheory.IntegrableOn (fun s : ℝ ↦ s ^ n * f s) (Set.Ioi ε) MeasureTheory.volume) :
    Summable fun m : ℕ ↦
      (shellBeta n (Real.sqrt m) / Real.sqrt m) * l ^ (1 - (n : ℤ)) * f (l * Real.sqrt m) :=
  summable_shellWeight_of_virial_envelope hn hl hf_nonneg hf_anti hvirial

/-- Termwise `HasDerivAt` and summability for the isotropic pressure series on `(0, ∞)` under a
$C^1$ decreasing virial decay envelope `B` dominating `|f(s)| + s * |f'(s)|` on `(0, ∞)`. -/
theorem hasDerivAt_isotropicPressure {n : ℕ} (hn : 1 ≤ n) {f f' B : ℝ → ℝ}
    (hf_deriv : ∀ s : ℝ, 0 < s → HasDerivAt f (f' s) s)
    (hB_nonneg : ∀ s : ℝ, 0 < s → 0 ≤ B s) (hB_anti : AntitoneOn B (Set.Ioi 0))
    (hf_dom : ∀ s : ℝ, 0 < s → |f s| + s * |f' s| ≤ B s)
    (hvirial : ∀ ε : ℝ, 0 < ε →
      MeasureTheory.IntegrableOn (fun s : ℝ ↦ s ^ n * B s) (Set.Ioi ε) MeasureTheory.volume)
    {l : ℝ} (hl : 0 < l) :
    let g : ℕ → ℝ → ℝ := fun m r ↦
      (shellBeta n (Real.sqrt m) / Real.sqrt m) * r ^ (1 - (n : ℤ)) * f (r * Real.sqrt m)
    let g' : ℕ → ℝ → ℝ := fun m r ↦
      (shellBeta n (Real.sqrt m) / Real.sqrt m) *
        (((1 - (n : ℤ)) : ℝ) * r ^ (-(n : ℤ)) * f (r * Real.sqrt m) +
          r ^ (1 - (n : ℤ)) * (f' (r * Real.sqrt m) * Real.sqrt m))
    Summable (fun m ↦ g m l) ∧ Summable (fun m ↦ g' m l) ∧
      HasDerivAt (isotropicPressure n f) (∑' m : ℕ, g' m l) l := by
  intro g g'
  let a : ℝ := l / 2
  let b : ℝ := 2 * l
  have ha : 0 < a := by dsimp [a]; positivity
  have hal : a < l := by dsimp [a]; linarith
  have hlb : l < b := by dsimp [b]; linarith
  have hopen : IsOpen (Set.Ioo a b) := isOpen_Ioo
  have hconn : IsPreconnected (Set.Ioo a b) := (convex_Ioo a b).isPreconnected
  have hg_deriv : ∀ (m : ℕ) (r : ℝ), r ∈ Set.Ioo a b → HasDerivAt (g m) (g' m r) r := by
    intro m r hr
    have hr_pos : 0 < r := ha.trans hr.1
    by_cases hm : m = 0
    · subst hm
      have h0 : g 0 = fun _ : ℝ ↦ (0 : ℝ) := funext fun y ↦ by
        simp [g, shellBeta_eq_zero_of_nonpos le_rfl]
      have h0' : g' 0 r = 0 := by simp [g', shellBeta_eq_zero_of_nonpos le_rfl]
      rw [h0, h0']; exact hasDerivAt_const r (0 : ℝ)
    · have hsqrt : 0 < Real.sqrt m := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm))
      have hpow : HasDerivAt (fun y : ℝ ↦ y ^ (1 - (n : ℤ)))
          (((1 - (n : ℤ)) : ℝ) * r ^ (-(n : ℤ))) r := by
        have hz := hasDerivAt_zpow (1 - (n : ℤ)) r (Or.inl hr_pos.ne')
        simpa [Int.cast_sub, show (1 - (n : ℤ)) - 1 = -(n : ℤ) by omega] using hz
      have harg : HasDerivAt (fun y : ℝ ↦ y * Real.sqrt m) (Real.sqrt m) r := by
        simpa using (hasDerivAt_id r).mul_const (Real.sqrt m)
      have hf_comp : HasDerivAt (fun y : ℝ ↦ f (y * Real.sqrt m))
          (f' (r * Real.sqrt m) * Real.sqrt m) r :=
        (hf_deriv (r * Real.sqrt m) (mul_pos hr_pos hsqrt)).comp r harg
      have hmul := (hpow.mul hf_comp).const_mul (shellBeta n (Real.sqrt m) / Real.sqrt m)
      convert hmul using 1
      ext y; simp only [g, Pi.mul_apply, mul_assoc]
  have hu_base : Summable fun m : ℕ ↦
      (shellBeta n (Real.sqrt m) / Real.sqrt m) * a ^ (1 - (n : ℤ)) * B (a * Real.sqrt m) :=
    summable_shellWeight_of_virial_envelope hn ha hB_nonneg hB_anti hvirial
  let K : ℝ := max (((n : ℝ) - 1) * a⁻¹) (b / a ^ 2)
  let u : ℕ → ℝ := fun m ↦
    K * ((shellBeta n (Real.sqrt m) / Real.sqrt m) * a ^ (1 - (n : ℤ)) * B (a * Real.sqrt m))
  have hu : Summable u := hu_base.mul_left K
  have hg_bnd : ∀ (m : ℕ) (r : ℝ), r ∈ Set.Ioo a b → ‖g' m r‖ ≤ u m := fun m r hr ↦ by
    by_cases hm : m = 0
    · subst hm; simp [g', u, shellBeta_eq_zero_of_nonpos le_rfl]
    · have hr_pos : 0 < r := ha.trans hr.1
      have hsqrt : 0 < Real.sqrt m := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm))
      have hc_nonneg : 0 ≤ shellBeta n (Real.sqrt m) / Real.sqrt m :=
        div_nonneg (shellBeta_nonneg _ _) hsqrt.le
      have hB_le : B (r * Real.sqrt m) ≤ B (a * Real.sqrt m) := hB_anti (mul_pos ha hsqrt)
        (mul_pos hr_pos hsqrt) (mul_le_mul_of_nonneg_right hr.1.le hsqrt.le)
      have hpow1 : r ^ (-(n : ℤ)) ≤ a ^ (-(n : ℤ)) := by
        rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
        exact inv_anti₀ (pow_pos ha n) (pow_le_pow_left₀ ha.le hr.1.le n)
      have hpow_a : a ^ (-(n : ℤ)) = a⁻¹ * a ^ (1 - (n : ℤ)) := by
        rw [← zpow_neg_one a, ← zpow_add₀ ha.ne']; congr 1; omega
      have hpow_r : r ^ (1 - (n : ℤ)) = r * r ^ (-(n : ℤ)) := by
        rw [← zpow_one_add₀ hr_pos.ne']; congr 1
      have hdom := hf_dom (r * Real.sqrt m) (mul_pos hr_pos hsqrt)
      have h1_abs : |(1 - (n : ℤ) : ℝ)| = (n : ℝ) - 1 := by
        have hn_r : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
        rw [abs_of_nonpos (by push_cast; linarith)]; push_cast; ring
      have hnorm_g' : ‖g' m r‖ ≤ (shellBeta n (Real.sqrt m) / Real.sqrt m) *
          (r ^ (-(n : ℤ)) * (((n : ℝ) - 1) * |f (r * Real.sqrt m)| +
            r * Real.sqrt m * |f' (r * Real.sqrt m)|)) := by
        dsimp only [g']; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hc_nonneg]
        refine mul_le_mul_of_nonneg_left ?_ hc_nonneg
        calc
          |((1 - (n : ℤ) : ℝ) * r ^ (-(n : ℤ)) * f (r * Real.sqrt m) +
              r ^ (1 - (n : ℤ)) * (f' (r * Real.sqrt m) * Real.sqrt m))|
              ≤ |(1 - (n : ℤ) : ℝ) * r ^ (-(n : ℤ)) * f (r * Real.sqrt m)| +
                  |r ^ (1 - (n : ℤ)) * (f' (r * Real.sqrt m) * Real.sqrt m)| := abs_add_le _ _
          _ = r ^ (-(n : ℤ)) * (((n : ℝ) - 1) * |f (r * Real.sqrt m)| +
                r * Real.sqrt m * |f' (r * Real.sqrt m)|) := by
            rw [abs_mul, abs_mul, abs_mul, abs_mul, h1_abs,
              abs_of_nonneg (zpow_pos hr_pos _).le, abs_of_nonneg (zpow_pos hr_pos _).le,
              abs_of_nonneg hsqrt.le, hpow_r]; ring
      have hcomb : ((n : ℝ) - 1) * |f (r * Real.sqrt m)| +
          r * Real.sqrt m * |f' (r * Real.sqrt m)| ≤
          max ((n : ℝ) - 1) 1 * B (r * Real.sqrt m) := by
        have hM1 : ((n : ℝ) - 1) ≤ max ((n : ℝ) - 1) 1 := le_max_left _ _
        have hM2 : (1 : ℝ) ≤ max ((n : ℝ) - 1) 1 := le_max_right _ _
        calc
          ((n : ℝ) - 1) * |f (r * Real.sqrt m)| + r * Real.sqrt m * |f' (r * Real.sqrt m)|
              ≤ max ((n : ℝ) - 1) 1 * |f (r * Real.sqrt m)| +
                  max ((n : ℝ) - 1) 1 * (r * Real.sqrt m * |f' (r * Real.sqrt m)|) :=
            add_le_add (mul_le_mul_of_nonneg_right hM1 (abs_nonneg _))
              (by simpa [one_mul] using mul_le_mul_of_nonneg_right hM2 (by positivity))
          _ = max ((n : ℝ) - 1) 1 *
                (|f (r * Real.sqrt m)| + r * Real.sqrt m * |f' (r * Real.sqrt m)|) := by ring
          _ ≤ max ((n : ℝ) - 1) 1 * B (r * Real.sqrt m) :=
            mul_le_mul_of_nonneg_left hdom (le_trans zero_le_one hM2)
      have hM_le : max ((n : ℝ) - 1) 1 * a⁻¹ ≤ K := by
        have hba : (1 : ℝ) ≤ b / a := by
          dsimp [a, b]; rw [one_le_div ha]; linarith
        have h1_le : (1 : ℝ) * a⁻¹ ≤ K := by
          calc
            (1 : ℝ) * a⁻¹ = a⁻¹ := one_mul _
            _ ≤ (b / a) * a⁻¹ := by
              simpa using mul_le_mul_of_nonneg_right hba (inv_nonneg.mpr ha.le)
            _ = b / a ^ 2 := by rw [sq, div_eq_mul_inv, div_eq_mul_inv]; ring
            _ ≤ K := le_max_right _ _
        rw [max_mul_of_nonneg _ _ (inv_nonneg.mpr ha.le)]
        exact max_le (le_max_left _ _) h1_le
      calc
        ‖g' m r‖ ≤ (shellBeta n (Real.sqrt m) / Real.sqrt m) *
            (r ^ (-(n : ℤ)) * (max ((n : ℝ) - 1) 1 * B (r * Real.sqrt m))) :=
          hnorm_g'.trans (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hcomb (zpow_pos hr_pos _).le) hc_nonneg)
        _ ≤ (shellBeta n (Real.sqrt m) / Real.sqrt m) *
            (a ^ (-(n : ℤ)) * (max ((n : ℝ) - 1) 1 * B (a * Real.sqrt m))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul hpow1
            (mul_le_mul_of_nonneg_left hB_le (le_trans zero_le_one (le_max_right _ _)))
            (mul_nonneg (le_trans zero_le_one (le_max_right _ _))
              (hB_nonneg _ (mul_pos hr_pos hsqrt))) (zpow_pos ha _).le) hc_nonneg
        _ = (max ((n : ℝ) - 1) 1 * a⁻¹) *
            ((shellBeta n (Real.sqrt m) / Real.sqrt m) * a ^ (1 - (n : ℤ)) *
              B (a * Real.sqrt m)) := by rw [hpow_a]; ring
        _ ≤ u m := by
          dsimp only [u]
          exact mul_le_mul_of_nonneg_right hM_le (mul_nonneg (mul_nonneg hc_nonneg
            (zpow_pos ha _).le) (hB_nonneg _ (mul_pos ha hsqrt)))
  have hg_sum_base : Summable fun m ↦ g m l := by
    let C0 : ℝ := max ((l / a) ^ (1 - (n : ℤ))) 1
    refine Summable.of_norm_bounded (hu_base.mul_left C0) ?_
    intro m; by_cases hm : m = 0
    · subst hm; simp [g, shellBeta_eq_zero_of_nonpos le_rfl]
    · have hsqrt : 0 < Real.sqrt m := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm))
      have hc_nonneg : 0 ≤ shellBeta n (Real.sqrt m) / Real.sqrt m :=
        div_nonneg (shellBeta_nonneg _ _) hsqrt.le
      have hB_le : B (l * Real.sqrt m) ≤ B (a * Real.sqrt m) :=
        hB_anti (mul_pos ha hsqrt) (mul_pos hl hsqrt) (mul_le_mul_of_nonneg_right hal.le hsqrt.le)
      have hf_le_B : |f (l * Real.sqrt m)| ≤ B (a * Real.sqrt m) :=
        (le_add_of_nonneg_right (mul_nonneg (mul_pos hl hsqrt).le (abs_nonneg _))).trans
          ((hf_dom (l * Real.sqrt m) (mul_pos hl hsqrt)).trans hB_le)
      have hpow_le : l ^ (1 - (n : ℤ)) ≤ a ^ (1 - (n : ℤ)) := by
        have hexp : (-((n - 1 : ℕ) : ℤ)) = 1 - (n : ℤ) := by omega
        rw [← hexp, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
        exact inv_anti₀ (pow_pos ha _) (pow_le_pow_left₀ ha.le hal.le _)
      have hpow_le' : l ^ (1 - (n : ℤ)) ≤ C0 * a ^ (1 - (n : ℤ)) :=
        hpow_le.trans (le_mul_of_one_le_left (zpow_pos ha _).le (le_max_right _ _))
      dsimp only [g]; rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hc_nonneg,
        abs_of_nonneg (zpow_pos hl _).le]
      calc
        (shellBeta n (Real.sqrt m) / Real.sqrt m) * l ^ (1 - (n : ℤ)) * |f (l * Real.sqrt m)|
            ≤ (shellBeta n (Real.sqrt m) / Real.sqrt m) *
                (C0 * a ^ (1 - (n : ℤ))) * B (a * Real.sqrt m) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow_le' hc_nonneg) hf_le_B (abs_nonneg _)
            (mul_nonneg hc_nonneg (mul_nonneg (le_trans zero_le_one (le_max_right _ _))
              (zpow_pos ha _).le))
        _ = C0 *
            ((shellBeta n (Real.sqrt m) / Real.sqrt m) * a ^ (1 - (n : ℤ)) *
              B (a * Real.sqrt m)) := by ring
  have hg'_sum : Summable fun m ↦ g' m l :=
    Summable.of_norm_bounded hu fun m ↦ hg_bnd m l ⟨hal, hlb⟩
  have hd_tsum := hasDerivAt_tsum_of_isPreconnected hu hopen hconn hg_deriv hg_bnd
    ⟨hal, hlb⟩ hg_sum_base ⟨hal, hlb⟩
  exact ⟨hg_sum_base, hg'_sum, by simpa only [isotropicPressure_def] using hd_tsum⟩

/-- Spatial gradient `∇_x (isotropicPressure n f (l(x)))` equals the termwise series of shell
pressure gradients `∇_x (shellBeta n √m * ρ * scaledForceMag f (l √m) * l²)` whenever `f` satisfies
the $C^1$ virial decay envelope hypothesis on `(0, ∞)`. -/
theorem gradX_isotropicPressure_eq_tsum {n : ℕ} (hn : 1 ≤ n) {f f' B : ℝ → ℝ}
    (hf_deriv : ∀ s : ℝ, 0 < s → HasDerivAt f (f' s) s)
    (hB_nonneg : ∀ s : ℝ, 0 < s → 0 ≤ B s) (hB_anti : AntitoneOn B (Set.Ioi 0))
    (hf_dom : ∀ s : ℝ, 0 < s → |f s| + s * |f' s| ≤ B s)
    (hvirial : ∀ ε : ℝ, 0 < ε →
      MeasureTheory.IntegrableOn (fun s : ℝ ↦ s ^ n * B s) (Set.Ioi ε) MeasureTheory.volume)
    {M : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {lam : EuclideanSpace ℝ (Fin n) → ℝ}
    {R : EuclideanSpace ℝ (Fin n) → Matrix.specialOrthogonalGroup (Fin n) ℝ}
    (hM : ContDiff ℝ 2 M) (hlam_pos : ∀ y, 0 < lam y)
    (hiso : ∀ y, jacobianX M y = lam y • (R y : Matrix (Fin n) (Fin n) ℝ))
    (x : EuclideanSpace ℝ (Fin n)) :
    let ρ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ (jacobianX M y).det
    let l : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ (lam y)⁻¹
    gradX (fun y ↦ isotropicPressure n f (l y)) x =
      ∑' m : ℕ, gradX (fun y ↦ shellBeta n (Real.sqrt m) * ρ y *
        scaledForceMag f (l y * Real.sqrt m) * l y ^ 2) x := by
  intro ρ l
  have hlam_diff := differentiable_lam_of_isotropic_jacobian hn hM hlam_pos hiso
  have hl_diff : DifferentiableAt ℝ l x := (hlam_diff x).inv (hlam_pos x).ne'
  have hl_pos : 0 < l x := inv_pos.mpr (hlam_pos x)
  obtain ⟨_, hg'_sum, hd_P⟩ :=
    hasDerivAt_isotropicPressure hn hf_deriv hB_nonneg hB_anti hf_dom hvirial hl_pos
  have hg_term_deriv : ∀ m : ℕ, HasDerivAt (fun r : ℝ ↦
      (shellBeta n (Real.sqrt m) / Real.sqrt m) * r ^ (1 - (n : ℤ)) * f (r * Real.sqrt m))
      ((shellBeta n (Real.sqrt m) / Real.sqrt m) *
        (((1 - (n : ℤ)) : ℝ) * (l x) ^ (-(n : ℤ)) * f (l x * Real.sqrt m) +
          (l x) ^ (1 - (n : ℤ)) * (f' (l x * Real.sqrt m) * Real.sqrt m))) (l x) := by
    intro m; by_cases hm : m = 0
    · subst hm
      have h0 : (fun r : ℝ ↦ (shellBeta n (Real.sqrt (0 : ℕ)) / Real.sqrt (0 : ℕ)) *
          r ^ (1 - (n : ℤ)) * f (r * Real.sqrt (0 : ℕ))) = fun _ ↦ (0 : ℝ) := funext fun r ↦ by
        simp [shellBeta_eq_zero_of_nonpos le_rfl]
      rw [h0, show (shellBeta n (Real.sqrt (0 : ℕ)) / Real.sqrt (0 : ℕ)) *
        (((1 - (n : ℤ)) : ℝ) * (l x) ^ (-(n : ℤ)) * f (l x * Real.sqrt (0 : ℕ)) +
          (l x) ^ (1 - (n : ℤ)) * (f' (l x * Real.sqrt (0 : ℕ)) * Real.sqrt (0 : ℕ))) = 0 by
        simp [shellBeta_eq_zero_of_nonpos le_rfl]]
      exact hasDerivAt_const (l x) (0 : ℝ)
    · have hsqrt : 0 < Real.sqrt m := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm))
      have hpow : HasDerivAt (fun y : ℝ ↦ y ^ (1 - (n : ℤ)))
          (((1 - (n : ℤ)) : ℝ) * (l x) ^ (-(n : ℤ))) (l x) := by
        have hz := hasDerivAt_zpow (1 - (n : ℤ)) (l x) (Or.inl hl_pos.ne')
        simpa [Int.cast_sub, show (1 - (n : ℤ)) - 1 = -(n : ℤ) by omega] using hz
      have hf_comp : HasDerivAt (fun y : ℝ ↦ f (y * Real.sqrt m))
          (f' (l x * Real.sqrt m) * Real.sqrt m) (l x) :=
        (hf_deriv (l x * Real.sqrt m) (mul_pos hl_pos hsqrt)).comp (l x)
          (by simpa using (hasDerivAt_id (l x)).mul_const (Real.sqrt m))
      convert (hpow.mul hf_comp).const_mul (shellBeta n (Real.sqrt m) / Real.sqrt m) using 2
      simp [mul_assoc]
  let cP : ℝ := ∑' m : ℕ,
    (shellBeta n (Real.sqrt m) / Real.sqrt m) *
      (((1 - (n : ℤ)) : ℝ) * (l x) ^ (-(n : ℤ)) * f (l x * Real.sqrt m) +
        (l x) ^ (1 - (n : ℤ)) * (f' (l x * Real.sqrt m) * Real.sqrt m))
  change HasDerivAt (isotropicPressure n f) cP (l x) at hd_P
  have hterm_eq : ∀ m : ℕ, gradX (fun y ↦ shellBeta n (Real.sqrt m) * ρ y *
      scaledForceMag f (l y * Real.sqrt m) * l y ^ 2) x =
      ((shellBeta n (Real.sqrt m) / Real.sqrt m) *
        (((1 - (n : ℤ)) : ℝ) * (l x) ^ (-(n : ℤ)) * f (l x * Real.sqrt m) +
          (l x) ^ (1 - (n : ℤ)) * (f' (l x * Real.sqrt m) * Real.sqrt m))) • gradX l x := by
    intro m
    rw [show (fun y ↦ shellBeta n (Real.sqrt m) * ρ y * scaledForceMag f (l y * Real.sqrt m) *
        l y ^ 2) = fun y ↦ (shellBeta n (Real.sqrt m) / Real.sqrt m) *
          (l y) ^ (1 - (n : ℤ)) * f (l y * Real.sqrt m) from
      funext fun y ↦ (isotropicPressurePhi_eq_isotropicPressure n f
        (inv_pos.mpr (hlam_pos y)) (isotropic_det_eq_specificDist_zpow (hiso y))).1 m]
    ext j; rw [gradX_apply, PiLp.smul_apply, smul_eq_mul, gradX_apply]
    exact (partialDerivX_comp_real j (hg_term_deriv m).differentiableAt hl_diff).trans <| by
      rw [(hg_term_deriv m).deriv, smul_eq_mul, mul_comm]
  rw [tsum_congr hterm_eq, hg'_sum.tsum_smul_const (gradX l x)]
  ext j; rw [gradX_apply, PiLp.smul_apply, smul_eq_mul, gradX_apply]
  rw [partialDerivX_comp_real j hd_P.differentiableAt hl_diff, hd_P.deriv, smul_eq_mul, mul_comm]

/-- Counterexample showing `SatisfiesForceDecay` alone is insufficient for convergence of the
isotropic virial pressure series: `f(s) = s⁻²` in dimension `n = 1` satisfies `SatisfiesForceDecay`,
is positive and antitone on `(0, ∞)`, and has a summable discrete lattice force sum on `x_i = i`,
yet the pressure series `isotropicPressure 1 f 1` diverges. -/
theorem not_summable_isotropicPressure_of_forceDecay_1d :
    let f : ℝ → ℝ := fun s ↦ s ^ (-2 : ℤ)
    SatisfiesForceDecay 1 f ∧ (∀ s, 0 < s → 0 < f s) ∧ AntitoneOn f (Set.Ioi 0) ∧
      Summable (fun q : {q : Fin 1 → ℤ // q ≠ 0} ↦
        interactionForce f (intVecToEuclid 0 - intVecToEuclid (0 + q.1))) ∧
      ¬ Summable fun m : ℕ ↦
        (shellBeta 1 (Real.sqrt m) / Real.sqrt m) * (1 : ℝ) ^ (1 - (1 : ℤ)) *
          f (1 * Real.sqrt m) := by
  intro f
  refine ⟨satisfiesForceDecay_iff.mpr fun ε hε ↦ ?_, fun s hs ↦ zpow_pos hs (-2),
    fun a ha _ _ hab ↦ ?_, ?_, fun hsum ↦ ?_⟩
  · refine (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hε).congr_fun
      (fun s hs ↦ ?_) measurableSet_Ioi
    have hs_pos : 0 < s := hε.trans hs
    dsimp only [f]
    rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, ← zpow_add₀ hs_pos.ne']
    norm_num
  · have ha_pos : 0 < a := ha
    dsimp only [f]; rw [zpow_neg, zpow_neg, zpow_ofNat, zpow_ofNat]
    exact inv_anti₀ (pow_pos ha_pos 2) (pow_le_pow_left₀ ha_pos.le hab 2)
  · have hz_sum : Summable fun q : ℤ ↦ 1 / (q : ℝ) ^ 2 :=
      Real.summable_one_div_int_pow.mpr (by decide : 1 < 2)
    have hq_inj : Function.Injective (fun q : {q : Fin 1 → ℤ // q ≠ 0} ↦ q.1 0) :=
      fun a b hab ↦ Subtype.ext (funext fun i ↦ by fin_cases i; exact hab)
    have hnorm_sum : Summable fun q : {q : Fin 1 → ℤ // q ≠ 0} ↦
        ‖interactionForce f (intVecToEuclid 0 - intVecToEuclid (0 + q.1))‖ := by
      refine (hz_sum.comp_injective hq_inj).congr fun q ↦ ?_
      have hq0_ne : (q.1 0 : ℝ) ≠ 0 := by
        intro h0; apply q.2; ext i; fin_cases i; exact Int.cast_eq_zero.mp h0
      have hz_ne : intVecToEuclid 0 - intVecToEuclid (0 + q.1) ≠ 0 :=
        fun h0 ↦ q.2 <| funext fun i ↦ by fin_cases i; simpa using congrArg (fun v ↦ v.ofLp 0) h0
      have hnorm : ‖intVecToEuclid 0 - intVecToEuclid (0 + q.1)‖ = |(q.1 0 : ℝ)| := by
        have hsq : ‖intVecToEuclid 0 - intVecToEuclid (0 + q.1)‖ ^ 2 = |(q.1 0 : ℝ)| ^ 2 := by
          rw [zero_add, intVecToEuclid_zero, zero_sub, norm_neg, norm_sq_intVecToEuclid,
            Fin.sum_univ_one, sq_abs]
        exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hsq
      rw [Function.comp_apply, (interactionForce_of_ne_zero f hz_ne).1, norm_smul,
        (interactionForce_of_ne_zero f hz_ne).2, mul_one, Real.norm_eq_abs, hnorm]
      dsimp only [f]
      rw [abs_of_nonneg (zpow_nonneg (abs_nonneg _) _), zpow_neg, zpow_ofNat, sq_abs, one_div]
    exact hnorm_sum.of_norm
  · have hinj : Function.Injective (fun k : ℕ ↦ (k + 1) ^ 2) := fun a b h ↦ by nlinarith
    have hsub := hsum.comp_injective hinj
    have hge : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ)⁻¹ ≤
        (shellBeta 1 (Real.sqrt (((k + 1) ^ 2 : ℕ))) / Real.sqrt (((k + 1) ^ 2 : ℕ))) *
          (1 : ℝ) ^ (1 - (1 : ℤ)) * f (1 * Real.sqrt (((k + 1) ^ 2 : ℕ))) := fun k ↦ by
      let qk : Fin 1 → ℤ := fun _ ↦ (k + 1 : ℕ)
      have hsqrt : Real.sqrt (((k + 1) ^ 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg _)]
      have hqk_mem : qk ∈ lexSphereFinset 1 (((k + 1 : ℕ) : ℝ)) := by
        rw [mem_lexSphereFinset]
        refine ⟨(toLex_pos_iff qk).mpr ⟨0, fun j hj ↦ absurd hj (Fin.not_lt_zero j),
          by simp [qk]⟩, ?_⟩
        have hsq : ‖intVecToEuclid qk‖ ^ 2 = ((k + 1 : ℕ) : ℝ) ^ 2 := by
          rw [norm_sq_intVecToEuclid, Fin.sum_univ_one]; simp [qk]
        exact (sq_eq_sq₀ (norm_nonneg _) (Nat.cast_nonneg _)).mp hsq
      have hcard' : (1 : ℝ) ≤ ((lexSphereFinset 1 (((k + 1 : ℕ) : ℝ))).card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr ⟨qk, hqk_mem⟩
      have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
      rw [hsqrt, shellBeta_of_pos Nat.one_pos]
      dsimp only [f]
      rw [one_mul, Nat.cast_one, div_one, one_zpow, mul_one, zpow_neg, zpow_ofNat]
      calc
        ((k + 1 : ℕ) : ℝ)⁻¹ = (((k + 1 : ℕ) : ℝ) ^ 2 * 1 / ((k + 1 : ℕ) : ℝ)) *
            (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by field_simp [hk_pos.ne']
        _ ≤ (((k + 1 : ℕ) : ℝ) ^ 2 * ((lexSphereFinset 1 (((k + 1 : ℕ) : ℝ))).card : ℝ) /
              ((k + 1 : ℕ) : ℝ)) * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by gcongr
    have hharm : Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)⁻¹ :=
      Summable.of_nonneg_of_le (fun k ↦ by positivity) hge hsub
    exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp hharm)

/-! ### Compressible Euler Equations, Main Derivation, and Grid Interaction Topology -/

/-- Classical solution predicate for the compressible Euler equations
`∂_t ρ = -∇ · (ρ u)` and `∂_t u = -(∂_x u) u - ρ⁻¹ ∇P` on `EuclideanSpace ℝ (Fin n)`. -/
def IsCompressibleEulerSolution (ρ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (P : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : Prop :=
  (∀ x t, deriv (fun s ↦ ρ x s) t = -divX (fun y ↦ ρ y t • u y t) x) ∧
    (∀ x t i, deriv (fun s ↦ (u x s).ofLp i) t =
      -(matVecApply (jacobianX (fun y ↦ u y t) x) (u x t)).ofLp i -
        ((ρ x t)⁻¹ • gradX (fun y ↦ P y t) x).ofLp i)

theorem isCompressibleEulerSolution_def (ρ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)) :
    IsCompressibleEulerSolution ρ u = fun P ↦
      (∀ x t, deriv (fun s ↦ ρ x s) t = -divX (fun y ↦ ρ y t • u y t) x) ∧
        (∀ x t i, deriv (fun s ↦ (u x s).ofLp i) t =
          -(matVecApply (jacobianX (fun y ↦ u y t) x) (u x t)).ofLp i -
            ((ρ x t)⁻¹ • gradX (fun y ↦ P y t) x).ofLp i) := by rfl

@[simp] theorem isCompressibleEulerSolution_iff {ρ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    {P : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} :
    IsCompressibleEulerSolution ρ u P ↔
      (∀ x t, deriv (fun s ↦ ρ x s) t = -divX (fun y ↦ ρ y t • u y t) x) ∧
        (∀ x t i, deriv (fun s ↦ (u x s).ofLp i) t =
          -(matVecApply (jacobianX (fun y ↦ u y t) x) (u x t)).ofLp i -
            ((ρ x t)⁻¹ • gradX (fun y ↦ P y t) x).ofLp i) := Iff.rfl

private theorem continuity_pde_of_indexMap_pde
    {M u : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hM : ContDiff ℝ 2 (Function.uncurry M))
    (hu_x : ∀ x t, DifferentiableAt ℝ (fun y ↦ u y t) x)
    (hM_pde : ∀ x t, deriv (fun s ↦ M x s) t =
      -matVecApply (jacobianX (fun y ↦ M y t) x) (u x t)) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    deriv (fun s ↦ (jacobianX (fun y ↦ M y s) x).det) t =
      -divX (fun y ↦ (jacobianX (fun z ↦ M z t) y).det • u y t) x :=
  lemma1_det_jacobian_transport x t (hM.comp (contDiff_id.prodMk contDiff_const)) (hu_x x t)
    (fun j k ↦ by
      simp only [jacobianX_apply]
      exact (deriv_time_partialDerivX_comm
        ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hM) x t k).1)
    (fun j k ↦ compressionTensor_transport_pde x t hM (fun y ↦ hM_pde y t) j k)

/-- Reduction of the continued Newtonian particle system to the compressible Euler equations under
local isotropy (Theorem 3): for `1 ≤ n`, a $C^1$ pairwise force `f` satisfying the virial decay
envelope bound `|f(s)| + s |f'(s)| ≤ B(s)` with `∫_ε^∞ s^n B(s) ds < ∞`, and any $C^2$ index field
`M(x, t)` with isotropic compression Jacobian `∂_x M = λ R` (`λ > 0`, `R ∈ SO(n)`) satisfying
`∂_t M = -(∂_x M) u` and the radial-shell continued momentum equation, `(ρ, u, P)` solves
`IsCompressibleEulerSolution`. -/
theorem theorem3_euler_from_isotropic_continuation (hn : 1 ≤ n) {f f' B : ℝ → ℝ}
    (hf_deriv : ∀ s : ℝ, 0 < s → HasDerivAt f (f' s) s)
    (hB_nonneg : ∀ s : ℝ, 0 < s → 0 ≤ B s) (hB_anti : AntitoneOn B (Set.Ioi 0))
    (hf_dom : ∀ s : ℝ, 0 < s → |f s| + s * |f' s| ≤ B s)
    (hvirial : ∀ ε : ℝ, 0 < ε →
      MeasureTheory.IntegrableOn (fun s : ℝ ↦ s ^ n * B s) (Set.Ioi ε) MeasureTheory.volume)
    {M u : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    {lam : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {R : EuclideanSpace ℝ (Fin n) → ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ}
    (hM : ContDiff ℝ 2 (Function.uncurry M))
    (hu_x : ∀ x t, DifferentiableAt ℝ (fun y ↦ u y t) x)
    (hu_t : ∀ x t, DifferentiableAt ℝ (fun s ↦ u x s) t)
    (hlam_pos : ∀ x t, 0 < lam x t)
    (hiso : ∀ x t, jacobianX (fun y ↦ M y t) x = lam x t • (R x t : Matrix (Fin n) (Fin n) ℝ))
    (hM_pde : ∀ x t, deriv (fun s ↦ M x s) t =
      -matVecApply (jacobianX (fun y ↦ M y t) x) (u x t))
    (hu_pde : ∀ x t, deriv (fun s ↦ u x s) t =
      -matVecApply (jacobianX (fun y ↦ u y t) x) (u x t) -
        ∑' m : ℕ, ∑ q ∈ lexSphereFinset n (Real.sqrt m),
          modeForceTerm (scaledForceMag f) (fun y ↦ (jacobianX (fun z ↦ M z t) y)⁻¹) q x) :
    IsCompressibleEulerSolution (fun x t ↦ (jacobianX (fun y ↦ M y t) x).det) u
      (fun x t ↦ isotropicPressure n f ((lam x t)⁻¹)) := by
  refine ⟨continuity_pde_of_indexMap_pde hM hu_x hM_pde, fun x t i ↦ ?_⟩
  have hM_xt : ContDiff ℝ 2 (fun y ↦ M y t) := hM.comp (contDiff_id.prodMk contDiff_const)
  let ρ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ (jacobianX (fun z ↦ M z t) y).det
  have hlam_diff : ∀ y, DifferentiableAt ℝ (fun z ↦ lam z t) y :=
    differentiable_lam_of_isotropic_jacobian hn hM_xt (fun y ↦ hlam_pos y t) (fun y ↦ hiso y t)
  have hφ_diff : ∀ m : ℕ, m ≠ 0 →
      DifferentiableAt ℝ (fun y ↦ scaledForceMag f ((lam y t)⁻¹ * Real.sqrt m)) x := fun m hm ↦ by
    have hsqrt : 0 < Real.sqrt m := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm))
    have hl_diff : DifferentiableAt ℝ (fun y ↦ (lam y t)⁻¹ * Real.sqrt m) x :=
      ((hlam_diff x).inv (hlam_pos x t).ne').mul_const (Real.sqrt m)
    have hr_pos : 0 < (lam x t)⁻¹ * Real.sqrt m := mul_pos (inv_pos.mpr (hlam_pos x t)) hsqrt
    have hφ_s : DifferentiableAt ℝ (scaledForceMag f) ((lam x t)⁻¹ * Real.sqrt m) := by
      rw [scaledForceMag_def]
      exact (hf_deriv _ hr_pos).differentiableAt.div differentiableAt_id hr_pos.ne'
    exact hφ_s.comp x hl_diff
  have hshell : ∀ m : ℕ, (∑ q ∈ lexSphereFinset n (Real.sqrt m),
      modeForceTerm (scaledForceMag f) (fun y ↦ (jacobianX (fun z ↦ M z t) y)⁻¹) q x) =
      (ρ x)⁻¹ • gradX (fun y ↦ shellBeta n (Real.sqrt m) * ρ y *
        scaledForceMag f ((lam y t)⁻¹ * Real.sqrt m) * ((lam y t)⁻¹) ^ 2) x := fun m ↦ by
    by_cases hm : m = 0
    · subst hm
      simp [lexSphereFinset_eq_empty_of_nonpos le_rfl, shellBeta_eq_zero_of_nonpos le_rfl]
    · exact isotropic_shell_force_eq_grad (Real.sqrt m) hM_xt (fun y ↦ hlam_pos y t)
        (fun y ↦ hiso y t) (hφ_diff m hm)
  have hgrad_tsum := gradX_isotropicPressure_eq_tsum hn hf_deriv hB_nonneg hB_anti hf_dom hvirial
    hM_xt (fun y ↦ hlam_pos y t) (fun y ↦ hiso y t) x
  have hsum_eq : (∑' m : ℕ, ∑ q ∈ lexSphereFinset n (Real.sqrt m),
      modeForceTerm (scaledForceMag f) (fun y ↦ (jacobianX (fun z ↦ M z t) y)⁻¹) q x) =
      (ρ x)⁻¹ • gradX (fun y ↦ isotropicPressure n f ((lam y t)⁻¹)) x := by
    rw [tsum_congr hshell, tsum_const_smul'', ← hgrad_tsum]
  have hproj := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t
    (hu_t x t).hasDerivAt).deriv
  change deriv (fun s ↦ (u x s).ofLp i) t = (deriv (fun s ↦ u x s) t).ofLp i at hproj
  rw [hproj, hu_pde x t, hsum_eq, PiLp.sub_apply, PiLp.neg_apply]

/-- End-to-end derivation of the compressible Euler equations directly from the Lagrangian particle
kinematics (`posMap`, `indexMap`, `velMap`), showing how `∂_t x = v`, `u(x, t) = v(M(x, t), t)`,
continued pairwise forces, and local isotropy produce `IsCompressibleEulerSolution`. -/
theorem theorem3_lagrangian_to_euler (hn : 1 ≤ n) {f f' B : ℝ → ℝ}
    (hf_deriv : ∀ s : ℝ, 0 < s → HasDerivAt f (f' s) s)
    (hB_nonneg : ∀ s : ℝ, 0 < s → 0 ≤ B s) (hB_anti : AntitoneOn B (Set.Ioi 0))
    (hf_dom : ∀ s : ℝ, 0 < s → |f s| + s * |f' s| ≤ B s)
    (hvirial : ∀ ε : ℝ, 0 < ε →
      MeasureTheory.IntegrableOn (fun s : ℝ ↦ s ^ n * B s) (Set.Ioi ε) MeasureTheory.volume)
    {posMap indexMap velMap u : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    {lam : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {R : EuclideanSpace ℝ (Fin n) → ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ}
    (hM : ContDiff ℝ 2 (Function.uncurry indexMap))
    (hx_x : ∀ m t, DifferentiableAt ℝ (fun y ↦ posMap y t) m)
    (hx_t : ∀ m t, DifferentiableAt ℝ (fun s ↦ posMap m s) t)
    (hv_diff : ∀ m t, DifferentiableAt ℝ (Function.uncurry velMap) (m, t))
    (hu_x : ∀ x t, DifferentiableAt ℝ (fun y ↦ u y t) x)
    (hu_t : ∀ x t, DifferentiableAt ℝ (fun s ↦ u x s) t)
    (hinv_x : ∀ x t, posMap (indexMap x t) t = x)
    (hinv_m : ∀ m t, indexMap (posMap m t) t = m)
    (hvel : ∀ m t, deriv (fun s ↦ posMap m s) t = velMap m t)
    (hu_def : ∀ x t, u x t = velMap (indexMap x t) t)
    (hlam_pos : ∀ x t, 0 < lam x t)
    (hiso : ∀ x t, jacobianX (fun y ↦ indexMap y t) x =
      lam x t • (R x t : Matrix (Fin n) (Fin n) ℝ))
    (hv_pde : ∀ x t, deriv (fun s ↦ velMap (indexMap x t) s) t =
      -∑' m : ℕ, ∑ q ∈ lexSphereFinset n (Real.sqrt m),
        matVecApply (jacobianX (fun z ↦ interactionForce f (matVecApply
          (jacobianX (fun p ↦ posMap p t) z) (intVecToEuclid q))) (indexMap x t))
          (intVecToEuclid q)) :
    IsCompressibleEulerSolution (fun x t ↦ (jacobianX (fun y ↦ indexMap y t) x).det) u
      (fun x t ↦ isotropicPressure n f ((lam x t)⁻¹)) := by
  have hM_xt : ∀ t, ContDiff ℝ 2 (fun y ↦ indexMap y t) := fun t ↦
    hM.comp (contDiff_id.prodMk contDiff_const)
  have hM_x : ∀ x t, DifferentiableAt ℝ (fun y ↦ indexMap y t) x := fun x t ↦
    ((hM_xt t).differentiable (by norm_num) x)
  have hM_t : ∀ x t, DifferentiableAt ℝ (fun s ↦ indexMap x s) t := fun x t ↦
    (hM.comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num) t
  have hM_pde : ∀ x t, deriv (fun s ↦ indexMap x s) t =
      -matVecApply (jacobianX (fun y ↦ indexMap y t) x) (u x t) := fun x t ↦
    indexMap_transport_pde x t (hM.differentiable (by norm_num) (x, t))
      (hx_t (indexMap x t) t) (hinv_x x t) (fun s ↦ hinv_m (indexMap x t) s)
      (hvel (indexMap x t) t) (hu_def x t)
  have hx_jac : ∀ y t, jacobianX (fun p ↦ posMap p t) (indexMap y t) =
      (jacobianX (fun z ↦ indexMap z t) y)⁻¹ := fun y t ↦
    jacobianX_posMap_eq_inv_indexMap y t (hM_x y t) (hx_x (indexMap y t) t)
      (fun z ↦ hinv_x z t) (fun m ↦ hinv_m m t)
  have hlam_diff : ∀ t y, DifferentiableAt ℝ (fun z ↦ lam z t) y := fun t ↦
    differentiable_lam_of_isotropic_jacobian hn (hM_xt t) (fun y ↦ hlam_pos y t)
      (fun y ↦ hiso y t)
  have hA_diff : ∀ t x i j, DifferentiableAt ℝ
      (fun y ↦ jacobianX (fun p ↦ posMap p t) (indexMap y t) i j) x := fun t x i j ↦ by
    have hA_ij : (fun y ↦ jacobianX (fun p ↦ posMap p t) (indexMap y t) i j) =
        fun y ↦ (lam y t ^ 2)⁻¹ * (jacobianX (fun z ↦ indexMap z t) y) j i := funext fun y ↦ by
      rw [hx_jac y t, isotropic_inv_eq_sq_inv_smul_transpose (hlam_pos y t) (hiso y t)]
      simp [Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply]
    rw [hA_ij]; simp only [jacobianX_apply]
    exact (((hlam_diff t x).pow 2).inv (pow_ne_zero 2 (hlam_pos x t).ne')).mul
      (differentiable_partialDerivX i ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp (hM_xt t)) x)
  have hu_pde : ∀ x t, deriv (fun s ↦ u x s) t =
      -matVecApply (jacobianX (fun y ↦ u y t) x) (u x t) -
        ∑' m : ℕ, ∑ q ∈ lexSphereFinset n (Real.sqrt m),
          modeForceTerm (scaledForceMag f)
            (fun y ↦ (jacobianX (fun z ↦ indexMap z t) y)⁻¹) q x := fun x t ↦ by
    have heul := eulerian_velocity_timeDeriv x t (hv_diff (indexMap x t) t) (hM_x x t)
      (hM_t x t) (hM_pde x t) hu_def
    rw [heul, hv_pde x t, sub_eq_add_neg]; congr 1; rw [neg_inj]
    refine tsum_congr fun m ↦ ?_
    by_cases hm : m = 0
    · subst hm; simp [lexSphereFinset_eq_empty_of_nonpos le_rfl]
    · refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hq_norm : ‖intVecToEuclid q‖ = Real.sqrt m := (mem_lexSphereFinset.mp hq).2
      have hsqrt : 0 < Real.sqrt m := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm))
      have hnorm_Ay : ∀ y, ‖matVecApply (jacobianX (fun p ↦ posMap p t) (indexMap y t))
          (intVecToEuclid q)‖ = (lam y t)⁻¹ * Real.sqrt m := fun y ↦ by
        rw [hx_jac y t, norm_matVecApply_isotropic_inv (hlam_pos y t) (hiso y t), hq_norm]
      have hφ_x : DifferentiableAt ℝ (fun y ↦ scaledForceMag f
          ‖matVecApply (jacobianX (fun p ↦ posMap p t) (indexMap y t)) (intVecToEuclid q)‖) x := by
        rw [show (fun y ↦ scaledForceMag f
            ‖matVecApply (jacobianX (fun p ↦ posMap p t) (indexMap y t)) (intVecToEuclid q)‖) =
            fun y ↦ scaledForceMag f ((lam y t)⁻¹ * Real.sqrt m) from
              funext fun y ↦ congrArg (scaledForceMag f) (hnorm_Ay y),
          scaledForceMag_def]
        have hr_pos : 0 < (lam x t)⁻¹ * Real.sqrt m := mul_pos (inv_pos.mpr (hlam_pos x t)) hsqrt
        exact ((hf_deriv _ hr_pos).differentiableAt.div differentiableAt_id hr_pos.ne').comp x
          (((hlam_diff t x).inv (hlam_pos x t).ne').mul_const (Real.sqrt m))
      have hid := indexDirectionalDeriv_eq_modeForceTerm f q (hx_x (indexMap x t) t)
        (hinv_x x t) (fun m' ↦ hinv_m m' t) hφ_x (hA_diff t x)
      rw [hid, show (fun y ↦ jacobianX (fun p ↦ posMap p t) (indexMap y t)) =
        fun y ↦ (jacobianX (fun z ↦ indexMap z t) y)⁻¹ from funext fun y ↦ hx_jac y t]
  exact theorem3_euler_from_isotropic_continuation hn hf_deriv hB_nonneg hB_anti hf_dom hvirial
    hM hu_x hu_t hlam_pos hiso hM_pde hu_pde

end Papers.arxiv_2101_10060
