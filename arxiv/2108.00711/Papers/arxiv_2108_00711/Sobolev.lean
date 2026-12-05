module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bobo Hua, Wendi Xu, "Existence of ground
   state solutions to some Nonlinear Schr\"{o}dinger equations on lattice graphs",
   arXiv:2108.00711, https://arxiv.org/abs/2108.00711. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.SetTheory.Descriptive.Defs
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Discrete Calculus and Unweighted Sobolev Spaces on Locally Finite Graphs

Discrete functional-analytic foundation for semilinear Schrödinger equations
$-\Delta u + P(x) u = f(x, u)$ on locally finite simple graphs: discrete symmetric Dirichlet
gradient form, gradient seminorm, combinatorial graph Laplacian, discrete Green's identity against
finitely supported test functions, equivalence of weak $C_c(V)$-solutions and pointwise solutions,
the unweighted Hilbert Sobolev space `SobolevH1 G` constructed as the closure of $C_c(V)$ inside
$\ell^2(V) \times_2 \ell^2(\mathrm{Dart}(G))$, bounded-degree topological isomorphism with
$\ell^2(V)$, contractive embeddings into $\ell^p(V)$ ($2 \le p \le \infty$), and discrete
$\ell^2$–$\ell^\infty$ interpolation and point-concentration bounds.

## Main declarations

* `GraphSchrodinger.dirichletForm`, `GraphSchrodinger.gradNorm`, `GraphSchrodinger.combLaplacian`,
  `GraphSchrodinger.finite_support_dirichletForm_finsupp`,
  `GraphSchrodinger.summable_dirichletForm_finsupp`,
  `GraphSchrodinger.tsum_dirichletForm_finsupp`,
  `GraphSchrodinger.tsum_dirichletForm_finsupp_eq_tsum`,
  `GraphSchrodinger.IsPointwiseSolution`, `GraphSchrodinger.IsWeakCcSolution`,
  `GraphSchrodinger.isWeakCcSolution_iff_isPointwiseSolution`.
* `GraphSchrodinger.memℓp_finsupp_two`, `GraphSchrodinger.memℓp_finsupp_dart_two`,
  `GraphSchrodinger.embedFinsuppAmbient`, `GraphSchrodinger.sobolevSubmodule`,
  `GraphSchrodinger.snd_eq_of_mem_sobolevSubmodule`, `GraphSchrodinger.SobolevH1`,
  `GraphSchrodinger.ofFinsupp`, `GraphSchrodinger.denseRange_ofFinsupp`,
  `GraphSchrodinger.summable_dirichletForm`, `GraphSchrodinger.tsum_snd_inner_eq_dirichletForm`,
  `GraphSchrodinger.inner_sobolevH1_eq`, `GraphSchrodinger.norm_sq_sobolevH1_eq`,
  `GraphSchrodinger.toLp2CLM`, `GraphSchrodinger.sobolevEvalCLM`.
* `GraphSchrodinger.summable_dirichletForm_lp2_of_hasBoundedDegree`,
  `GraphSchrodinger.tsum_dirichletForm_lp2_le_of_hasBoundedDegree`,
  `GraphSchrodinger.lp2ToAmbientCLM`, `GraphSchrodinger.lp2ToSobolevCLM`,
  `GraphSchrodinger.sobolevEquivLp2`, `GraphSchrodinger.norm_sobolevEquivLp2_le`,
  `GraphSchrodinger.norm_le_sqrt_mul_sobolevEquivLp2`,
  `GraphSchrodinger.norm_linearMapOfLE_le_of_two_le`, `GraphSchrodinger.sobolevToLp`,
  `GraphSchrodinger.norm_sobolevToLp_le`.
* `GraphSchrodinger.summable_abs_rpow_of_lp2`,
  `GraphSchrodinger.tsum_abs_rpow_le_of_forall_abs_le`,
  `GraphSchrodinger.exists_le_abs_of_le_tsum_rpow`.
* `GraphSchrodinger.isWeakCcSolution_const_completeGraph_fin2`,
  `GraphSchrodinger.not_isWeakCcSolution_completeGraph_fin2`.

## Source correspondence

Read against `NLS.tex` (B. Hua and W. Xu):
* Section 1 (`\label{maineq}`, lines 103–125) and Section 2 (lines 169–205, 232–245):
  `GraphSchrodinger.combLaplacian`, `GraphSchrodinger.dirichletForm`, `GraphSchrodinger.gradNorm`,
  `GraphSchrodinger.tsum_dirichletForm_finsupp`, `GraphSchrodinger.IsPointwiseSolution`,
  `GraphSchrodinger.IsWeakCcSolution`, `GraphSchrodinger.isWeakCcSolution_iff_isPointwiseSolution`,
  `GraphSchrodinger.SobolevH1`, `GraphSchrodinger.ofFinsupp`,
  `GraphSchrodinger.denseRange_ofFinsupp`, `GraphSchrodinger.inner_sobolevH1_eq`,
  `GraphSchrodinger.norm_sq_sobolevH1_eq`.
* Section 2 (`\label{bdd geo}`, `\label{equiv}`, lines 166–168, 194–219):
  `GraphSchrodinger.tsum_dirichletForm_lp2_le_of_hasBoundedDegree`,
  `GraphSchrodinger.sobolevEquivLp2`, `GraphSchrodinger.norm_sobolevEquivLp2_le`,
  `GraphSchrodinger.norm_le_sqrt_mul_sobolevEquivLp2`, `GraphSchrodinger.sobolevToLp`,
  `GraphSchrodinger.norm_sobolevToLp_le`.
* Section 4 (`\label{thm1}`, lines 351–361):
  `GraphSchrodinger.summable_abs_rpow_of_lp2`,
  `GraphSchrodinger.tsum_abs_rpow_le_of_forall_abs_le`,
  `GraphSchrodinger.exists_le_abs_of_le_tsum_rpow`.

## Formalization notes

Section 2 line 198 omits the $1/p$ exponent in $\|u\|_p$; lines 339 and 352 use standard
$\ell^p$ norms.
-/

@[expose] public section
noncomputable section

open Filter Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2108_00711

/-! ### 1. Discrete Calculus and Weak vs Pointwise Solutions -/

section DiscreteCalculus

variable {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]

/-- Discrete symmetric Dirichlet gradient form $\Gamma(u, v)(x)$. -/
def dirichletForm (u v : V → ℝ) (x : V) : ℝ :=
  (1 / 2 : ℝ) * ∑ y ∈ G.neighborFinset x, (u y - u x) * (v y - v x)
lemma dirichletForm_def (u v : V → ℝ) (x : V) : dirichletForm G u v x =
    (1 / 2 : ℝ) * ∑ y ∈ G.neighborFinset x, (u y - u x) * (v y - v x) := rfl
/-- Symmetry $\Gamma(u, v)(x) = \Gamma(v, u)(x)$ of the discrete Dirichlet form. -/
theorem dirichletForm_comm (u v : V → ℝ) (x : V) : dirichletForm G u v x = dirichletForm G v u x :=
  congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
@[simp, grind =] lemma dirichletForm_zero_left (v : V → ℝ) (x : V) :
    dirichletForm G 0 v x = 0 := by simp [dirichletForm_def]
@[simp, grind =] lemma dirichletForm_zero_right (u : V → ℝ) (x : V) :
    dirichletForm G u 0 x = 0 := by simp [dirichletForm_def]
@[simp] lemma dirichletForm_const_left (c : ℝ) (v : V → ℝ) (x : V) :
    dirichletForm G (fun _ ↦ c) v x = 0 := by simp [dirichletForm_def]
@[simp] lemma dirichletForm_const_right (u : V → ℝ) (c : ℝ) (x : V) :
    dirichletForm G u (fun _ ↦ c) x = 0 := by simp [dirichletForm_def]
/-- Additivity of `dirichletForm` in the first argument. -/
theorem dirichletForm_add_left (u₁ u₂ v : V → ℝ) (x : V) :
    dirichletForm G (u₁ + u₂) v x = dirichletForm G u₁ v x + dirichletForm G u₂ v x := by
  simp only [dirichletForm_def, Pi.add_apply, ← mul_add, ← Finset.sum_add_distrib]
  exact congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
/-- Additivity of `dirichletForm` in the second argument. -/
theorem dirichletForm_add_right (u v₁ v₂ : V → ℝ) (x : V) :
    dirichletForm G u (v₁ + v₂) x = dirichletForm G u v₁ x + dirichletForm G u v₂ x := by
  rw [dirichletForm_comm, dirichletForm_add_left, dirichletForm_comm G v₁, dirichletForm_comm G v₂]
@[simp, grind =] lemma dirichletForm_neg_left (u v : V → ℝ) (x : V) :
    dirichletForm G (-u) v x = -dirichletForm G u v x := by
  simp only [dirichletForm_def, Pi.neg_apply, ← mul_neg, ← Finset.sum_neg_distrib]
  exact congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
@[simp, grind =] lemma dirichletForm_neg_right (u v : V → ℝ) (x : V) :
    dirichletForm G u (-v) x = -dirichletForm G u v x := by
  rw [dirichletForm_comm, dirichletForm_neg_left, dirichletForm_comm]
/-- Subtraction law for `dirichletForm` in the first argument. -/
theorem dirichletForm_sub_left (u₁ u₂ v : V → ℝ) (x : V) :
    dirichletForm G (u₁ - u₂) v x = dirichletForm G u₁ v x - dirichletForm G u₂ v x := by
  rw [sub_eq_add_neg, dirichletForm_add_left, dirichletForm_neg_left, sub_eq_add_neg]
/-- Subtraction law for `dirichletForm` in the second argument. -/
theorem dirichletForm_sub_right (u v₁ v₂ : V → ℝ) (x : V) :
    dirichletForm G u (v₁ - v₂) x = dirichletForm G u v₁ x - dirichletForm G u v₂ x := by
  rw [sub_eq_add_neg, dirichletForm_add_right, dirichletForm_neg_right, sub_eq_add_neg]
@[simp, grind =] lemma dirichletForm_smul_left (c : ℝ) (u v : V → ℝ) (x : V) :
    dirichletForm G (c • u) v x = c * dirichletForm G u v x := by
  simp only [dirichletForm_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
@[simp, grind =] lemma dirichletForm_smul_right (c : ℝ) (u v : V → ℝ) (x : V) :
    dirichletForm G u (c • v) x = c * dirichletForm G u v x := by
  rw [dirichletForm_comm, dirichletForm_smul_left, dirichletForm_comm]
/-- Pointwise nonnegativity $\Gamma(u, u)(x) \ge 0$. -/
theorem dirichletForm_self_nonneg (u : V → ℝ) (x : V) : 0 ≤ dirichletForm G u u x :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun y _ ↦ mul_self_nonneg (u y - u x))

/-- Discrete gradient seminorm $|\nabla u|(x) = \sqrt{\Gamma(u, u)(x)}$. -/
def gradNorm (u : V → ℝ) (x : V) : ℝ := Real.sqrt (dirichletForm G u u x)
lemma gradNorm_def (u : V → ℝ) (x : V) : gradNorm G u x = Real.sqrt (dirichletForm G u u x) := rfl
/-- Nonnegativity of `gradNorm`. -/
theorem gradNorm_nonneg (u : V → ℝ) (x : V) : 0 ≤ gradNorm G u x := Real.sqrt_nonneg _
@[simp, grind =] theorem sq_gradNorm (u : V → ℝ) (x : V) :
    gradNorm G u x ^ 2 = dirichletForm G u u x := Real.sq_sqrt (dirichletForm_self_nonneg G u x)
@[simp, grind =] lemma gradNorm_zero (x : V) : gradNorm G 0 x = 0 := by simp [gradNorm_def]
@[simp] lemma gradNorm_const (c : ℝ) (x : V) : gradNorm G (fun _ ↦ c) x = 0 := by
  simp [gradNorm_def]
@[simp, grind =] lemma gradNorm_neg (u : V → ℝ) (x : V) : gradNorm G (-u) x = gradNorm G u x := by
  simp [gradNorm_def]

/-- Combinatorial graph Laplacian $\Delta u(x) = \sum_{y \sim x} (u(y) - u(x))$. -/
def combLaplacian (u : V → ℝ) (x : V) : ℝ := ∑ y ∈ G.neighborFinset x, (u y - u x)
lemma combLaplacian_def (u : V → ℝ) (x : V) :
    combLaplacian G u x = ∑ y ∈ G.neighborFinset x, (u y - u x) := rfl
@[simp, grind =] lemma combLaplacian_zero (x : V) : combLaplacian G 0 x = 0 := by
  simp [combLaplacian_def]
@[simp] theorem combLaplacian_const (c : ℝ) (x : V) : combLaplacian G (fun _ ↦ c) x = 0 := by
  simp [combLaplacian_def]
/-- Additivity of `combLaplacian`. -/
theorem combLaplacian_add (u v : V → ℝ) (x : V) :
    combLaplacian G (u + v) x = combLaplacian G u x + combLaplacian G v x := by
  simp only [combLaplacian_def, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
@[simp, grind =] lemma combLaplacian_neg (u : V → ℝ) (x : V) :
    combLaplacian G (-u) x = -combLaplacian G u x := by
  simp only [combLaplacian_def, Pi.neg_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Subtraction law for `combLaplacian`. -/
theorem combLaplacian_sub (u v : V → ℝ) (x : V) :
    combLaplacian G (u - v) x = combLaplacian G u x - combLaplacian G v x := by
  rw [sub_eq_add_neg, combLaplacian_add, combLaplacian_neg, sub_eq_add_neg]
@[simp, grind =] lemma combLaplacian_smul (c : ℝ) (u : V → ℝ) (x : V) :
    combLaplacian G (c • u) x = c * combLaplacian G u x := by
  simp only [combLaplacian_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma dirichletForm_finsupp_eq_zero_of_notMem [DecidableEq V] (u : V → ℝ) (φ : V →₀ ℝ)
    {x : V} (hx : x ∉ φ.support ∪ φ.support.biUnion fun z ↦ G.neighborFinset z) :
    dirichletForm G u φ x = 0 := by
  simp only [Finset.mem_union, Finset.mem_biUnion, Finsupp.mem_support_iff, not_or, not_exists,
    not_and, Classical.not_not] at hx
  rw [dirichletForm_def]
  suffices hsum : (∑ y ∈ G.neighborFinset x, (u y - u x) * (φ y - φ x)) = 0 by rw [hsum, mul_zero]
  refine Finset.sum_eq_zero fun y hy ↦ ?_
  have hy0 : φ y = 0 := by
    by_contra hy_ne
    exact hx.2 y hy_ne ((G.mem_neighborFinset y x).mpr ((G.mem_neighborFinset x y).mp hy).symm)
  rw [hy0, hx.1, sub_self, mul_zero]

/-- Finite support of $x \mapsto \Gamma(u, \varphi)(x)$ for $\varphi : V \to_0 \mathbb{R}$. -/
theorem finite_support_dirichletForm_finsupp (u : V → ℝ) (φ : V →₀ ℝ) :
    (Function.support fun x : V ↦ dirichletForm G u φ x).Finite := by
  classical
  exact (φ.support ∪ φ.support.biUnion fun z ↦ G.neighborFinset z).finite_toSet.subset fun _ hx ↦
    by by_contra hnot; exact hx (dirichletForm_finsupp_eq_zero_of_notMem G u φ hnot)

/-- Summability of $x \mapsto \Gamma(u, \varphi)(x)$ for $\varphi : V \to_0 \mathbb{R}$. -/
theorem summable_dirichletForm_finsupp (u : V → ℝ) (φ : V →₀ ℝ) :
    Summable fun x : V ↦ dirichletForm G u φ x := by
  classical
  exact summable_of_ne_finset_zero fun _ hx ↦ dirichletForm_finsupp_eq_zero_of_notMem G u φ hx

/-- Discrete Green's identity against $\varphi : V \to_0 \mathbb{R}$. -/
theorem tsum_dirichletForm_finsupp (u : V → ℝ) (φ : V →₀ ℝ) :
    (∑' x : V, dirichletForm G u φ x) = ∑ x ∈ φ.support, (-combLaplacian G u x) * φ x := by
  classical
  let S : Finset V := φ.support ∪ φ.support.biUnion fun z ↦ G.neighborFinset z
  rw [tsum_eq_sum fun _ hx ↦ dirichletForm_finsupp_eq_zero_of_notMem G u φ hx]
  have hinner (x : V) : (∑ y ∈ G.neighborFinset x, (u y - u x) * (φ y - φ x)) =
      ∑ y ∈ S, if G.Adj x y then (u y - u x) * (φ y - φ x) else 0 := by
    rw [← Finset.sum_filter]; by_cases hxφ : x ∈ φ.support
    · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext y; simp only [G.mem_neighborFinset, Finset.mem_filter, iff_and_self]
      exact fun hadj ↦ Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨x, hxφ, (G.mem_neighborFinset x y).mpr hadj⟩)
    · have hx0 : φ x = 0 := Finsupp.notMem_support_iff.mp hxφ
      symm; refine Finset.sum_subset_zero_on_sdiff
        (fun y hy ↦ (G.mem_neighborFinset x y).mpr (Finset.mem_filter.mp hy).2)
        (fun y hy ↦ ?_) (fun _ _ ↦ rfl)
      have hyS : y ∉ S := fun h ↦ (Finset.mem_sdiff.mp hy).2
        (Finset.mem_filter.mpr ⟨h, (G.mem_neighborFinset x y).mp (Finset.mem_sdiff.mp hy).1⟩)
      have hy0 : φ y = 0 := Finsupp.notMem_support_iff.mp fun h ↦ hyS (Finset.mem_union_left _ h)
      rw [hy0, hx0, sub_self, mul_zero]
  have hS : (∑ x ∈ S, dirichletForm G u φ x) =
      (1 / 2 : ℝ) * ∑ x ∈ S, ∑ y ∈ S, if G.Adj x y then (u y - u x) * (φ y - φ x) else 0 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by rw [dirichletForm_def, hinner x]
  let A : ℝ := ∑ x ∈ S, ∑ y ∈ S, if G.Adj x y then (u y - u x) * φ x else 0
  have hsplit : (∑ x ∈ S, ∑ y ∈ S, if G.Adj x y then (u y - u x) * (φ y - φ x) else 0) =
      (∑ x ∈ S, ∑ y ∈ S, if G.Adj x y then (u y - u x) * φ y else 0) - A := by
    dsimp only [A]; simp_rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  have hswap : (∑ x ∈ S, ∑ y ∈ S, if G.Adj x y then (u y - u x) * φ y else 0) = -A := by
    rw [Finset.sum_comm]; dsimp only [A]; simp_rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
    rw [G.adj_comm x y]; split_ifs <;> ring
  have hA : A = ∑ x ∈ φ.support, combLaplacian G u x * φ x := by
    dsimp only [A]
    refine (Finset.sum_subset Finset.subset_union_left fun x _ hxnot ↦ ?_).symm.trans ?_
    · rw [Finsupp.notMem_support_iff.mp hxnot]; simp
    · refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [combLaplacian_def, Finset.sum_mul, ← Finset.sum_filter]; congr 1; ext y
      simp only [G.mem_neighborFinset, Finset.mem_filter]
      exact ⟨fun h ↦ h.2, fun hadj ↦ ⟨Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨x, hx, (G.mem_neighborFinset x y).mpr hadj⟩), hadj⟩⟩
  rw [hS, hsplit, hswap, hA]
  have hneg : ∑ x ∈ φ.support, (-combLaplacian G u x) * φ x =
      -(∑ x ∈ φ.support, combLaplacian G u x * φ x) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ neg_mul _ _
  linarith

/-- Infinite-series form of discrete Green's identity against $\varphi : V \to_0 \mathbb{R}$. -/
theorem tsum_dirichletForm_finsupp_eq_tsum (u : V → ℝ) (φ : V →₀ ℝ) :
    (∑' x : V, dirichletForm G u φ x) = ∑' x : V, (-combLaplacian G u x) * φ x := by
  rw [tsum_dirichletForm_finsupp, tsum_eq_sum]
  intro x hx; rw [Finsupp.notMem_support_iff.mp hx, mul_zero]

/-- Pointwise solution predicate $-\Delta u(x) + P(x) u(x) = f(x, u(x))$ for all $x \in V$. -/
def IsPointwiseSolution (P : V → ℝ) (f : V → ℝ → ℝ) (u : V → ℝ) : Prop :=
  ∀ x : V, -combLaplacian G u x + P x * u x = f x (u x)
lemma isPointwiseSolution_def (P : V → ℝ) (f : V → ℝ → ℝ) (u : V → ℝ) :
    IsPointwiseSolution G P f u = ∀ x : V, -combLaplacian G u x + P x * u x = f x (u x) := rfl
variable {G} in
@[simp, grind =] lemma isPointwiseSolution_iff {P : V → ℝ} {f : V → ℝ → ℝ} {u : V → ℝ} :
    IsPointwiseSolution G P f u ↔ ∀ x : V, -combLaplacian G u x + P x * u x = f x (u x) := Iff.rfl

/-- Weak $C_c(V)$-solution predicate tested against all $\varphi : V \to_0 \mathbb{R}$. -/
def IsWeakCcSolution (P : V → ℝ) (f : V → ℝ → ℝ) (u : V → ℝ) : Prop :=
  ∀ φ : V →₀ ℝ,
    (∑' x : V, (dirichletForm G u φ x + P x * (u x * φ x))) = ∑' x : V, f x (u x) * φ x
lemma isWeakCcSolution_def (P : V → ℝ) (f : V → ℝ → ℝ) (u : V → ℝ) :
    IsWeakCcSolution G P f u = ∀ φ : V →₀ ℝ,
      (∑' x : V, (dirichletForm G u φ x + P x * (u x * φ x))) = ∑' x : V, f x (u x) * φ x := rfl
variable {G} in
@[simp, grind =] lemma isWeakCcSolution_iff {P : V → ℝ} {f : V → ℝ → ℝ} {u : V → ℝ} :
    IsWeakCcSolution G P f u ↔ ∀ φ : V →₀ ℝ,
      (∑' x : V, (dirichletForm G u φ x + P x * (u x * φ x))) = ∑' x : V, f x (u x) * φ x := Iff.rfl

variable {G} in
/-- Equivalence of weak $C_c(V)$-solutions and pointwise solutions on locally finite graphs. -/
theorem isWeakCcSolution_iff_isPointwiseSolution
    {P : V → ℝ} {f : V → ℝ → ℝ} {u : V → ℝ} :
    IsWeakCcSolution G P f u ↔ IsPointwiseSolution G P f u := by
  classical
  have hsumP (φ : V →₀ ℝ) : Summable fun x : V ↦ P x * (u x * φ x) :=
    summable_of_ne_finset_zero (s := φ.support) fun x hx ↦ by
      rw [Finsupp.notMem_support_iff.mp hx, mul_zero, mul_zero]
  have hlhs (φ : V →₀ ℝ) : (∑' x : V, (dirichletForm G u φ x + P x * (u x * φ x))) =
      ∑ x ∈ φ.support, (-combLaplacian G u x + P x * u x) * φ x := by
    rw [(summable_dirichletForm_finsupp G u φ).tsum_add (hsumP φ), tsum_dirichletForm_finsupp,
      tsum_eq_sum (s := φ.support) fun x hx ↦ by
        rw [Finsupp.notMem_support_iff.mp hx, mul_zero, mul_zero], ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hrhs (φ : V →₀ ℝ) : (∑' x : V, f x (u x) * φ x) = ∑ x ∈ φ.support, f x (u x) * φ x :=
    tsum_eq_sum (s := φ.support) fun x hx ↦ by rw [Finsupp.notMem_support_iff.mp hx, mul_zero]
  have hsingle (g : V → ℝ) (x : V) :
      (∑ y ∈ (Finsupp.single x (1 : ℝ)).support, g y * Finsupp.single x 1 y) = g x := by
    rw [Finset.sum_eq_single x
      (fun y _ hy ↦ by rw [Finsupp.single_eq_of_ne hy, mul_zero])
      (fun hxnot ↦ by rw [Finsupp.notMem_support_iff.mp hxnot, mul_zero]),
      Finsupp.single_eq_same, mul_one]
  refine ⟨fun hw x ↦ ?_, fun hp φ ↦ ?_⟩
  · have hx := hw (Finsupp.single x 1); rwa [hlhs, hrhs, hsingle, hsingle] at hx
  · rw [hlhs, hrhs]; exact Finset.sum_congr rfl fun x _ ↦ by rw [hp x]

end DiscreteCalculus

/-! ### 2. Unweighted Discrete Sobolev Space `SobolevH1 G` and Embeddings -/

section SobolevH1

variable {V : Type*}

private def dartEquivSigmaNeighborSet (G : SimpleGraph V) : G.Dart ≃ Σ x : V, G.neighborSet x where
  toFun e := ⟨e.fst, ⟨e.snd, e.adj⟩⟩
  invFun s := ⟨(s.1, s.2.1), s.2.2⟩
  left_inv e := by ext <;> rfl
  right_inv s := by ext <;> rfl

private lemma sum_neighborSet_eq_neighborFinset (G : SimpleGraph V) [G.LocallyFinite]
    (x : V) (g : V → ℝ) : (∑' y : G.neighborSet x, g y.1) = ∑ y ∈ G.neighborFinset x, g y := by
  rw [tsum_fintype]; exact Finset.sum_bij (fun (y : G.neighborSet x) _ ↦ y.1)
    (fun y _ ↦ (G.mem_neighborFinset x y.1).mpr y.2) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun y hy ↦ ⟨⟨y, (G.mem_neighborFinset x y).mp hy⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)

private lemma summable_dart_pair_of_nonneg (G : SimpleGraph V) [G.LocallyFinite]
    {g : V → V → ℝ} (hg : ∀ e : G.Dart, 0 ≤ g e.fst e.snd) :
    Summable (fun e : G.Dart ↦ g e.fst e.snd) ↔
      Summable (fun x : V ↦ ∑ y ∈ G.neighborFinset x, g x y) := by
  rw [← (dartEquivSigmaNeighborSet G).symm.summable_iff]
  change Summable (fun s : Σ x : V, G.neighborSet x ↦ g s.1 s.2.1) ↔ _
  rw [summable_sigma_of_nonneg (f := fun s : Σ x : V, G.neighborSet x ↦ g s.1 s.2.1)
    fun s ↦ hg ⟨(s.1, s.2.1), s.2.2⟩]
  exact ⟨fun h ↦ h.2.congr fun x ↦ sum_neighborSet_eq_neighborFinset G x (g x),
    fun h ↦ ⟨fun _ ↦ (hasSum_fintype _).summable,
      h.congr fun x ↦ (sum_neighborSet_eq_neighborFinset G x (g x)).symm⟩⟩

private lemma summable_vertex_of_summable_dart_abs (G : SimpleGraph V) [G.LocallyFinite]
    {g : V → V → ℝ} (hg : Summable (fun e : G.Dart ↦ |g e.fst e.snd|)) :
    Summable (fun x : V ↦ ∑ y ∈ G.neighborFinset x, g x y) :=
  ((summable_dart_pair_of_nonneg G (g := fun a b ↦ |g a b|) fun _ ↦ abs_nonneg _).mp hg
    ).of_norm_bounded fun _ ↦ by rw [Real.norm_eq_abs]; exact Finset.abs_sum_le_sum_abs _ _

private lemma tsum_dart_pair_eq (G : SimpleGraph V) [G.LocallyFinite]
    {g : V → V → ℝ} (hg : Summable (fun e : G.Dart ↦ |g e.fst e.snd|)) :
    (∑' e : G.Dart, g e.fst e.snd) = ∑' x : V, ∑ y ∈ G.neighborFinset x, g x y := by
  rw [← (dartEquivSigmaNeighborSet G).symm.tsum_eq]
  have hsig : Summable (fun s : Σ x : V, G.neighborSet x ↦ g s.1 s.2.1) :=
    (dartEquivSigmaNeighborSet G).symm.summable_iff.mpr hg.of_abs
  change (∑' s : Σ x : V, G.neighborSet x, g s.1 s.2.1) = _
  rw [hsig.tsum_sigma' fun _ ↦ (hasSum_fintype _).summable]
  exact tsum_congr fun x ↦ sum_neighborSet_eq_neighborFinset G x (g x)

private lemma dart_mul_eq_half_diff {G : SimpleGraph V} (a b : V → ℝ) (e : G.Dart) :
    (a e.snd - a e.fst) / Real.sqrt 2 * ((b e.snd - b e.fst) / Real.sqrt 2) =
      (1 / 2 : ℝ) * ((a e.snd - a e.fst) * (b e.snd - b e.fst)) := by
  rw [div_mul_div_comm, Real.mul_self_sqrt (by positivity)]; ring

/-- Every finitely supported function $\varphi : V \to_0 \mathbb{R}$ belongs to $\ell^2(V)$. -/
theorem memℓp_finsupp_two (φ : V →₀ ℝ) : Memℓp (φ : V → ℝ) 2 :=
  (memℓp_zero (φ.support.finite_toSet.subset fun _ hx ↦ Finsupp.mem_support_iff.mpr hx)
    ).of_exponent_ge (by positivity)

/-- Dart difference of $\varphi : V \to_0 \mathbb{R}$ belongs to $\ell^2(\mathrm{Dart}(G))$. -/
theorem memℓp_finsupp_dart_two (G : SimpleGraph V) [G.LocallyFinite] (φ : V →₀ ℝ) :
    Memℓp (fun e : G.Dart ↦ (φ e.snd - φ e.fst) / Real.sqrt 2) 2 := by
  refine (memℓp_zero ?_).of_exponent_ge (by positivity)
  let S : Set G.Dart := (dartEquivSigmaNeighborSet G).symm ''
    ((φ.support : Set V).sigma fun _ ↦ Set.univ)
  have hS : S.Finite := (φ.support.finite_toSet.sigma fun _ _ ↦ Set.finite_univ).image _
  refine (hS.union (hS.image SimpleGraph.Dart.symm)).subset fun e he ↦ ?_
  by_cases h1 : φ e.fst ≠ 0
  · exact Or.inl ⟨⟨e.fst, ⟨e.snd, e.adj⟩⟩,
      ⟨Finsupp.mem_support_iff.mpr h1, trivial⟩, by ext <;> rfl⟩
  · by_cases h2 : φ e.snd ≠ 0
    · exact Or.inr ⟨e.symm, ⟨⟨e.snd, ⟨e.fst, e.adj.symm⟩⟩,
        ⟨Finsupp.mem_support_iff.mpr h2, trivial⟩, by ext <;> rfl⟩, e.symm_symm⟩
    · rw [not_ne_iff] at h1 h2; exfalso; apply he; simp [h1, h2]

/-- Linear embedding of $V \to_0 \mathbb{R}$ into $\ell^2(V) \times_2 \ell^2(\mathrm{Dart}(G))$. -/
def embedFinsuppAmbient (G : SimpleGraph V) [G.LocallyFinite] :
    (V →₀ ℝ) →ₗ[ℝ] WithLp 2 (lp (fun _ : V ↦ ℝ) 2 × lp (fun _ : G.Dart ↦ ℝ) 2) where
  toFun φ := WithLp.toLp 2 (⟨(φ : V → ℝ), memℓp_finsupp_two φ⟩,
    ⟨fun e : G.Dart ↦ (φ e.snd - φ e.fst) / Real.sqrt 2, memℓp_finsupp_dart_two G φ⟩)
  map_add' φ ψ := by
    apply (WithLp.equiv 2 _).injective; apply Prod.ext
    · ext x; change (φ + ψ) x = φ x + ψ x; simp
    · ext e
      change ((φ + ψ) e.snd - (φ + ψ) e.fst) / Real.sqrt 2 =
        (φ e.snd - φ e.fst) / Real.sqrt 2 + (ψ e.snd - ψ e.fst) / Real.sqrt 2
      simp; ring
  map_smul' c φ := by
    apply (WithLp.equiv 2 _).injective; apply Prod.ext
    · ext x; change (c • φ) x = c * φ x; simp [smul_eq_mul]
    · ext e
      change ((c • φ) e.snd - (c • φ) e.fst) / Real.sqrt 2 =
        c * ((φ e.snd - φ e.fst) / Real.sqrt 2)
      simp [smul_eq_mul]; ring

/-- Submodule of $\ell^2(V) \times_2 \ell^2(\mathrm{Dart}(G))$ generated by $V \to_0 \mathbb{R}$. -/
def sobolevSubmodule (G : SimpleGraph V) [G.LocallyFinite] :
    Submodule ℝ (WithLp 2 (lp (fun _ : V ↦ ℝ) 2 × lp (fun _ : G.Dart ↦ ℝ) 2)) :=
  (LinearMap.range (embedFinsuppAmbient G)).topologicalClosure
lemma sobolevSubmodule_def (G : SimpleGraph V) [G.LocallyFinite] :
    sobolevSubmodule G = (LinearMap.range (embedFinsuppAmbient G)).topologicalClosure := rfl

/-- Discrete gradient coherence $b(e) = (a(e.\mathrm{snd}) - a(e.\mathrm{fst})) / \sqrt{2}$. -/
theorem snd_eq_of_mem_sobolevSubmodule (G : SimpleGraph V) [G.LocallyFinite]
    {z : WithLp 2 (lp (fun _ : V ↦ ℝ) 2 × lp (fun _ : G.Dart ↦ ℝ) 2)}
    (hz : z ∈ sobolevSubmodule G) (e : G.Dart) :
    z.snd e = (z.fst e.snd - z.fst e.fst) / Real.sqrt 2 := by
  let fstL := WithLp.fstL 2 ℝ (lp (fun _ : V ↦ ℝ) 2) (lp (fun _ : G.Dart ↦ ℝ) 2)
  let sndL := WithLp.sndL 2 ℝ (lp (fun _ : V ↦ ℝ) 2) (lp (fun _ : G.Dart ↦ ℝ) 2)
  let L : WithLp 2 (lp (fun _ : V ↦ ℝ) 2 × lp (fun _ : G.Dart ↦ ℝ) 2) →L[ℝ] ℝ :=
    (lp.evalCLM ℝ (fun _ : G.Dart ↦ ℝ) 2 e).comp sndL -
      (1 / Real.sqrt 2 : ℝ) • (((lp.evalCLM ℝ (fun _ : V ↦ ℝ) 2 e.snd).comp fstL) -
        ((lp.evalCLM ℝ (fun _ : V ↦ ℝ) 2 e.fst).comp fstL))
  have hsub : sobolevSubmodule G ≤ LinearMap.ker L.toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ ?_ L.isClosed_ker
    rintro _ ⟨φ, rfl⟩; rw [LinearMap.mem_ker]
    change (φ e.snd - φ e.fst) / Real.sqrt 2 - 1 / Real.sqrt 2 * (φ e.snd - φ e.fst) = 0; ring
  have hker : z.snd e - 1 / Real.sqrt 2 * (z.fst e.snd - z.fst e.fst) = 0 := hsub hz
  have hdiv : 1 / Real.sqrt 2 * (z.fst e.snd - z.fst e.fst) =
      (z.fst e.snd - z.fst e.fst) / Real.sqrt 2 := by ring
  linarith

/-- Unweighted discrete first-order Sobolev space $H^1(G)$ on a locally finite simple graph $G$. -/
structure SobolevH1 (G : SimpleGraph V) [G.LocallyFinite] where
  /-- Underlying element of `sobolevSubmodule G`. -/
  raw : ↥(sobolevSubmodule G)

section SobolevH1Instances

variable {G : SimpleGraph V} [G.LocallyFinite]

/-- Injectivity of `SobolevH1.raw`. -/
lemma SobolevH1.raw_injective : Function.Injective (SobolevH1.raw (G := G)) :=
  fun ⟨_⟩ ⟨_⟩ h ↦ congrArg SobolevH1.mk h
/-- Zero element of `SobolevH1 G`. -/
instance : Zero (SobolevH1 G) := ⟨⟨0⟩⟩
/-- Addition on `SobolevH1 G`. -/
instance : Add (SobolevH1 G) := ⟨fun u v ↦ ⟨u.raw + v.raw⟩⟩
/-- Negation on `SobolevH1 G`. -/
instance : Neg (SobolevH1 G) := ⟨fun u ↦ ⟨-u.raw⟩⟩
/-- Subtraction on `SobolevH1 G`. -/
instance : Sub (SobolevH1 G) := ⟨fun u v ↦ ⟨u.raw - v.raw⟩⟩
/-- Natural-number scalar action on `SobolevH1 G`. -/
instance : SMul ℕ (SobolevH1 G) := ⟨fun n u ↦ ⟨n • u.raw⟩⟩
/-- Integer scalar action on `SobolevH1 G`. -/
instance : SMul ℤ (SobolevH1 G) := ⟨fun z u ↦ ⟨z • u.raw⟩⟩
/-- Real scalar action on `SobolevH1 G`. -/
instance : SMul ℝ (SobolevH1 G) := ⟨fun c u ↦ ⟨c • u.raw⟩⟩
/-- Sobolev norm on `SobolevH1 G` inherited from `sobolevSubmodule G`. -/
instance : Norm (SobolevH1 G) := ⟨fun u ↦ ‖u.raw‖⟩

/-- Additive commutative group structure on `SobolevH1 G`. -/
instance instAddCommGroupSobolevH1 : AddCommGroup (SobolevH1 G) :=
  SobolevH1.raw_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
/-- Real module structure on `SobolevH1 G`. -/
instance instModuleSobolevH1 : Module ℝ (SobolevH1 G) :=
  SobolevH1.raw_injective.module ℝ ⟨⟨SobolevH1.raw, rfl⟩, fun _ _ ↦ rfl⟩ fun _ _ ↦ rfl
/-- Normed additive commutative group structure on `SobolevH1 G`. -/
instance instNormedAddCommGroupSobolevH1 : NormedAddCommGroup (SobolevH1 G) :=
  NormedAddCommGroup.ofCore (𝕜 := ℝ)
    { norm_nonneg u := norm_nonneg u.raw
      norm_smul c u := norm_smul c u.raw
      norm_triangle u v := norm_add_le u.raw v.raw
      norm_eq_zero_iff _ := norm_eq_zero.trans ⟨congrArg SobolevH1.mk, congrArg SobolevH1.raw⟩ }
/-- Real inner product space structure on `SobolevH1 G`. -/
instance instInnerProductSpaceSobolevH1 : InnerProductSpace ℝ (SobolevH1 G) where
  inner u v := ⟪u.raw, v.raw⟫_ℝ
  norm_smul_le c u := norm_smul_le c u.raw
  norm_sq_eq_re_inner u := InnerProductSpace.norm_sq_eq_re_inner u.raw
  conj_inner_symm u v := inner_conj_symm u.raw v.raw
  add_left u v w := inner_add_left u.raw v.raw w.raw
  smul_left u v c := inner_smul_left u.raw v.raw c
/-- Completeness of `SobolevH1 G` as a real Hilbert space. -/
instance instCompleteSpaceSobolevH1 : CompleteSpace (SobolevH1 G) := by
  have : CompleteSpace ↥(sobolevSubmodule G) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  exact ({ toFun := SobolevH1.raw, invFun := SobolevH1.mk, left_inv := fun _ ↦ rfl,
           right_inv := fun _ ↦ rfl,
           uniformContinuous_toFun := (Isometry.of_dist_eq (f := SobolevH1.raw) fun _ _ ↦ by
             simp only [dist_eq_norm]; rfl).uniformContinuous,
           uniformContinuous_invFun := (Isometry.of_dist_eq (f := SobolevH1.mk) fun _ _ ↦ by
             simp only [dist_eq_norm]; rfl).uniformContinuous } :
    SobolevH1 G ≃ᵤ ↥(sobolevSubmodule G)).completeSpace_iff.mpr inferInstance
/-- Coercion of `SobolevH1 G` to vertex functions `V → ℝ`. -/
instance instFunLikeSobolevH1 : FunLike (SobolevH1 G) V ℝ where
  coe u x := u.raw.val.fst x
  coe_injective u v h := by
    apply congrArg SobolevH1.mk; apply Subtype.ext
    have hx (a : V) : u.raw.val.fst a = v.raw.val.fst a := congrFun h a
    apply (WithLp.equiv 2 _).injective; apply Prod.ext
    · ext x; exact hx x
    · ext e
      change u.raw.val.snd e = v.raw.val.snd e
      rw [snd_eq_of_mem_sobolevSubmodule G u.raw.property e,
        snd_eq_of_mem_sobolevSubmodule G v.raw.property e, hx e.snd, hx e.fst]

/-- Extensionality of elements in `SobolevH1 G` by vertex evaluation. -/
@[ext] theorem SobolevH1.ext {u v : SobolevH1 G} (h : ∀ x : V, u x = v x) : u = v :=
  DFunLike.ext u v h
@[simp] lemma coe_zero : ⇑(0 : SobolevH1 G) = 0 := rfl
@[simp, grind =] lemma coe_add (u v : SobolevH1 G) : ⇑(u + v) = ⇑u + ⇑v := rfl
@[simp, grind =] lemma coe_sub (u v : SobolevH1 G) : ⇑(u - v) = ⇑u - ⇑v := rfl
@[simp, grind =] lemma coe_neg (u : SobolevH1 G) : ⇑(-u) = -⇑u := rfl
@[simp, grind =] lemma coe_smul (c : ℝ) (u : SobolevH1 G) : ⇑(c • u) = c • ⇑u := rfl
/-- Dart-component evaluation formula for `u : SobolevH1 G`. -/
lemma SobolevH1.dart_snd_eq (u : SobolevH1 G) (e : G.Dart) :
    u.raw.val.snd e = (u e.snd - u e.fst) / Real.sqrt 2 :=
  snd_eq_of_mem_sobolevSubmodule G u.raw.property e

/-- Canonical linear inclusion of $V \to_0 \mathbb{R}$ into `SobolevH1 G`. -/
def ofFinsupp (G : SimpleGraph V) [G.LocallyFinite] : (V →₀ ℝ) →ₗ[ℝ] SobolevH1 G where
  toFun φ := ⟨⟨embedFinsuppAmbient G φ, Submodule.le_topologicalClosure _ ⟨φ, rfl⟩⟩⟩
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
@[simp, grind =] theorem ofFinsupp_apply (φ : V →₀ ℝ) (x : V) : ofFinsupp G φ x = φ x := rfl
/-- Finitely supported functions are dense in `SobolevH1 G`. -/
theorem denseRange_ofFinsupp : DenseRange (ofFinsupp G) := fun u ↦
  Metric.mem_closure_iff.mpr fun ε hε ↦ by
    obtain ⟨_, ⟨φ, rfl⟩, hy⟩ := Metric.mem_closure_iff.mp u.raw.property ε hε
    refine ⟨ofFinsupp G φ, Set.mem_range_self φ, ?_⟩
    rw [dist_eq_norm] at hy ⊢; exact hy
/-- Nontriviality of `SobolevH1 G` on any nonempty vertex type. -/
instance instNontrivialSobolevH1 [Nonempty V] : Nontrivial (SobolevH1 G) := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty V›
  refine ⟨ofFinsupp G (Finsupp.single x₀ 1), 0, fun h ↦ ?_⟩
  have hx : ofFinsupp G (Finsupp.single x₀ 1) x₀ = (0 : SobolevH1 G) x₀ :=
    DFunLike.congr_fun h x₀
  simp at hx

/-- Summability of $x \mapsto \Gamma(u, v)(x)$ for $u, v \in H^1(G)$. -/
theorem summable_dirichletForm (u v : SobolevH1 G) :
    Summable fun x : V ↦ dirichletForm G u v x := by
  let g : V → V → ℝ := fun x y ↦ (1 / 2 : ℝ) * ((u y - u x) * (v y - v x))
  have habs : Summable fun e : G.Dart ↦ |g e.fst e.snd| :=
    (lp.summable_mul (by rw [Real.holderConjugate_iff]; norm_num)
      u.raw.val.snd v.raw.val.snd).congr fun e ↦ by
      rw [SobolevH1.dart_snd_eq u e, SobolevH1.dart_snd_eq v e, Real.norm_eq_abs, Real.norm_eq_abs,
        ← abs_mul, dart_mul_eq_half_diff]
  exact (summable_vertex_of_summable_dart_abs G (g := g) habs).congr fun x ↦ by
    rw [dirichletForm_def, Finset.mul_sum]

/-- Dart-component $\ell^2$ inner product equals the global Dirichlet form sum
$\sum_x \Gamma(u, v)(x)$ for $u, v \in H^1(G)$. -/
theorem tsum_snd_inner_eq_dirichletForm (u v : SobolevH1 G) :
    ⟪u.raw.val.snd, v.raw.val.snd⟫_ℝ = ∑' x : V, dirichletForm G u v x := by
  rw [lp.inner_eq_tsum]
  let g : V → V → ℝ := fun x y ↦ (1 / 2 : ℝ) * ((u y - u x) * (v y - v x))
  have hpt (e : G.Dart) : ⟪u.raw.val.snd e, v.raw.val.snd e⟫_ℝ = g e.fst e.snd := by
    change v.raw.val.snd e * u.raw.val.snd e = g e.fst e.snd
    rw [SobolevH1.dart_snd_eq u e, SobolevH1.dart_snd_eq v e, mul_comm, dart_mul_eq_half_diff]
  have habs : Summable fun e : G.Dart ↦ |g e.fst e.snd| :=
    (lp.summable_mul (by rw [Real.holderConjugate_iff]; norm_num)
      u.raw.val.snd v.raw.val.snd).congr fun e ↦ by
      simpa [Real.norm_eq_abs, abs_mul, mul_comm] using congrArg abs (hpt e)
  rw [tsum_congr hpt, tsum_dart_pair_eq G (g := g) habs]
  exact tsum_congr fun x ↦ by rw [dirichletForm_def, Finset.mul_sum]

/-- Summability of $x \mapsto u(x) v(x)$ for $u, v \in H^1(G)$. -/
theorem summable_mul_sobolevH1 (u v : SobolevH1 G) : Summable fun x : V ↦ u x * v x :=
  (lp.summable_inner (𝕜 := ℝ) u.raw.val.fst v.raw.val.fst).congr fun _ ↦ mul_comm _ _

/-- Inner product formula $\langle u, v \rangle_{H^1} = \sum_x (\Gamma(u, v)(x) + u(x) v(x))$. -/
theorem inner_sobolevH1_eq (u v : SobolevH1 G) :
    ⟪u, v⟫_ℝ = ∑' x : V, (dirichletForm G u v x + u x * v x) := by
  change ⟪u.raw.val, v.raw.val⟫_ℝ = _; rw [WithLp.prod_inner_apply, add_comm]
  change ⟪u.raw.val.snd, v.raw.val.snd⟫_ℝ + ⟪u.raw.val.fst, v.raw.val.fst⟫_ℝ = _
  rw [tsum_snd_inner_eq_dirichletForm]
  have hfst : ⟪u.raw.val.fst, v.raw.val.fst⟫_ℝ = ∑' x : V, u x * v x := by
    rw [lp.inner_eq_tsum]; exact tsum_congr fun _ ↦ mul_comm _ _
  rw [hfst, ← (summable_dirichletForm u v).tsum_add (summable_mul_sobolevH1 u v)]

/-- Squared norm formula $\|u\|_{H^1}^2 = \sum_x (|\nabla u|(x)^2 + u(x)^2)$. -/
theorem norm_sq_sobolevH1_eq (u : SobolevH1 G) :
    ‖u‖ ^ 2 = ∑' x : V, (gradNorm G u x ^ 2 + (u x) ^ 2) := by
  rw [← real_inner_self_eq_norm_sq, inner_sobolevH1_eq]
  exact tsum_congr fun _ ↦ by rw [sq_gradNorm, sq]

private lemma norm_fst_le_raw (u : SobolevH1 G) : ‖u.raw.val.fst‖ ≤ ‖u‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]; change ‖u.raw.val.fst‖ ^ 2 ≤ ‖u.raw.val‖ ^ 2
  rw [WithLp.prod_norm_sq_eq_of_L2]; linarith [sq_nonneg ‖u.raw.val.snd‖]
/-- Contractive continuous linear embedding of `SobolevH1 G` into $\ell^2(V)$. -/
def toLp2CLM (G : SimpleGraph V) [G.LocallyFinite] : SobolevH1 G →L[ℝ] lp (fun _ : V ↦ ℝ) 2 :=
  LinearMap.mkContinuous { toFun u := u.raw.val.fst, map_add' _ _ := rfl, map_smul' _ _ := rfl }
    1 fun u ↦ by rw [one_mul]; exact norm_fst_le_raw u
@[simp, grind =] theorem coe_toLp2CLM (u : SobolevH1 G) : (toLp2CLM G u : V → ℝ) = u := rfl
@[simp, grind =] lemma toLp2CLM_apply (u : SobolevH1 G) (x : V) : toLp2CLM G u x = u x := rfl
/-- Contractive bound $\|u\|_{\ell^2} \le \|u\|_{H^1}$ for $u \in H^1(G)$. -/
theorem norm_toLp2CLM_le (u : SobolevH1 G) : ‖toLp2CLM G u‖ ≤ ‖u‖ := norm_fst_le_raw u
/-- Continuous point-evaluation functional $u \mapsto u(x)$ on `SobolevH1 G`. -/
def sobolevEvalCLM (G : SimpleGraph V) [G.LocallyFinite] (x : V) : SobolevH1 G →L[ℝ] ℝ :=
  (lp.evalCLM ℝ (fun _ : V ↦ ℝ) 2 x).comp (toLp2CLM G)
@[simp, grind =] lemma sobolevEvalCLM_apply (x : V) (u : SobolevH1 G) :
    sobolevEvalCLM G x u = u x := rfl
/-- Pointwise bound $|u(x)| \le \|u\|_{\ell^2}$ for $u \in H^1(G)$. -/
theorem abs_apply_le_toLp2CLM (u : SobolevH1 G) (x : V) : |u x| ≤ ‖toLp2CLM G u‖ := by
  simpa only [Real.norm_eq_abs, toLp2CLM_apply] using
    lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (toLp2CLM G u) x

end SobolevH1Instances

section BoundedDegreeAndEmbeddings

variable (G : SimpleGraph V) [G.LocallyFinite]

private lemma sum_dirichletForm_le_of_hasBoundedDegree {d : ℕ} (hd : G.HasBoundedDegree d)
    (u : lp (fun _ : V ↦ ℝ) 2) (s : Finset V) :
    ∑ x ∈ s, dirichletForm G u u x ≤ 2 * (d : ℝ) * ‖u‖ ^ 2 := by
  classical
  have hdeg (x : V) : ((G.neighborFinset x).card : ℝ) ≤ (d : ℝ) := by
    have henc := hd.encard_neighborSet_le x
    rw [G.encard_neighborSet, Nat.cast_le, ← G.card_neighborFinset_eq_degree] at henc
    exact Nat.cast_le.mpr henc
  have hpt (x : V) : dirichletForm G u u x ≤
      (∑ y ∈ G.neighborFinset x, (u y) ^ 2) + (d : ℝ) * (u x) ^ 2 := by
    rw [dirichletForm_def]
    have hc : ((G.neighborFinset x).card : ℝ) * (u x) ^ 2 ≤ (d : ℝ) * (u x) ^ 2 :=
      mul_le_mul_of_nonneg_right (hdeg x) (sq_nonneg _)
    calc (1 / 2 : ℝ) * ∑ y ∈ G.neighborFinset x, (u y - u x) * (u y - u x)
        ≤ (1 / 2 : ℝ) * ∑ y ∈ G.neighborFinset x, (2 * (u y) ^ 2 + 2 * (u x) ^ 2) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun y _ ↦ by linarith [sq_nonneg (u y + u x)]) (by positivity)
      _ = (∑ y ∈ G.neighborFinset x, (u y) ^ 2) + ((G.neighborFinset x).card : ℝ) * (u x) ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const,
            nsmul_eq_mul]; ring
      _ ≤ (∑ y ∈ G.neighborFinset x, (u y) ^ 2) + (d : ℝ) * (u x) ^ 2 := by linarith
  have hnorm_sum (t : Finset V) : ∑ x ∈ t, (u x) ^ 2 ≤ ‖u‖ ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs] using lp.sum_rpow_le_norm_rpow (p := 2) (by simp) u t
  let T : Finset V := s.biUnion fun x ↦ G.neighborFinset x
  have hswap : (∑ x ∈ s, ∑ y ∈ G.neighborFinset x, (u y) ^ 2) ≤ (d : ℝ) * ‖u‖ ^ 2 := by
    have h1 : (∑ x ∈ s, ∑ y ∈ G.neighborFinset x, (u y) ^ 2) =
        ∑ x ∈ s, ∑ y ∈ T, if G.Adj x y then (u y) ^ 2 else 0 :=
      Finset.sum_congr rfl fun x hx ↦ by
        rw [← Finset.sum_filter]; congr 1; ext y
        simp only [G.mem_neighborFinset, Finset.mem_filter, iff_and_self]
        exact fun hadj ↦ Finset.mem_biUnion.mpr ⟨x, hx, (G.mem_neighborFinset x y).mpr hadj⟩
    rw [h1, Finset.sum_comm]
    calc (∑ y ∈ T, ∑ x ∈ s, if G.Adj x y then (u y) ^ 2 else 0)
        ≤ ∑ y ∈ T, ∑ x ∈ G.neighborFinset y, (u y) ^ 2 :=
          Finset.sum_le_sum fun y _ ↦ by
            rw [← Finset.sum_filter]
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx ↦ ?_) fun _ _ _ ↦ sq_nonneg _
            simp only [Finset.mem_filter, G.mem_neighborFinset] at hx ⊢; exact hx.2.symm
      _ = ∑ y ∈ T, ((G.neighborFinset y).card : ℝ) * (u y) ^ 2 :=
          Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (d : ℝ) * ∑ y ∈ T, (u y) ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_right (hdeg y) (sq_nonneg _)
      _ ≤ (d : ℝ) * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_left (hnorm_sum T) (Nat.cast_nonneg d)
  calc ∑ x ∈ s, dirichletForm G u u x
      ≤ ∑ x ∈ s, ((∑ y ∈ G.neighborFinset x, (u y) ^ 2) + (d : ℝ) * (u x) ^ 2) :=
        Finset.sum_le_sum fun x _ ↦ hpt x
    _ = (∑ x ∈ s, ∑ y ∈ G.neighborFinset x, (u y) ^ 2) + (d : ℝ) * ∑ x ∈ s, (u x) ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ (d : ℝ) * ‖u‖ ^ 2 + (d : ℝ) * ‖u‖ ^ 2 :=
        add_le_add hswap (mul_le_mul_of_nonneg_left (hnorm_sum s) (Nat.cast_nonneg d))
    _ = 2 * (d : ℝ) * ‖u‖ ^ 2 := by ring

/-- Summability of $x \mapsto \Gamma(u, u)(x)$ for $u \in \ell^2(V)$ under bounded degree `d`. -/
theorem summable_dirichletForm_lp2_of_hasBoundedDegree {d : ℕ} (hd : G.HasBoundedDegree d)
    (u : lp (fun _ : V ↦ ℝ) 2) : Summable fun x : V ↦ dirichletForm G u u x :=
  summable_of_sum_le (fun x ↦ dirichletForm_self_nonneg G u x)
    (sum_dirichletForm_le_of_hasBoundedDegree G hd u)
/-- Bound $\sum_x \Gamma(u, u)(x) \le 2 d \|u\|_{\ell^2}^2$ under bounded degree `d`. -/
theorem tsum_dirichletForm_lp2_le_of_hasBoundedDegree {d : ℕ} (hd : G.HasBoundedDegree d)
    (u : lp (fun _ : V ↦ ℝ) 2) : (∑' x : V, dirichletForm G u u x) ≤ 2 * (d : ℝ) * ‖u‖ ^ 2 :=
  Real.tsum_le_of_sum_le (fun x ↦ dirichletForm_self_nonneg G u x)
    (sum_dirichletForm_le_of_hasBoundedDegree G hd u)

/-- Dart differences of $u \in \ell^2(V)$ lie in $\ell^2(\mathrm{Dart}(G))$ under bounded degree
`d`. -/
theorem memℓp_dart_of_hasBoundedDegree {d : ℕ} (hd : G.HasBoundedDegree d)
    (u : lp (fun _ : V ↦ ℝ) 2) : Memℓp (fun e : G.Dart ↦ (u e.snd - u e.fst) / Real.sqrt 2) 2 := by
  rw [memℓp_gen_iff (by simp : 0 < (2 : ℝ≥0∞).toReal)]
  let g : V → V → ℝ := fun x y ↦ (1 / 2 : ℝ) * ((u y - u x) * (u y - u x))
  have hpt (e : G.Dart) :
      ‖(u e.snd - u e.fst) / Real.sqrt 2‖ ^ (2 : ℝ≥0∞).toReal = g e.fst e.snd := by
    have h2 : (2 : ℝ≥0∞).toReal = (2 : ℕ) := by norm_num
    rw [h2, Real.rpow_natCast, Real.norm_eq_abs, sq_abs, sq, dart_mul_eq_half_diff]
  rw [summable_congr hpt,
    summable_dart_pair_of_nonneg G (g := g) fun _ ↦ mul_nonneg (by positivity) (mul_self_nonneg _)]
  exact (summable_dirichletForm_lp2_of_hasBoundedDegree G hd u).congr fun x ↦ by
    rw [dirichletForm_def, Finset.mul_sum]

/-- Ambient product norm bound for the discrete gradient lift of `u : lp (fun _ : V ↦ ℝ) 2` under
bounded degree `d`. -/
lemma norm_lp2ToAmbient_le {d : ℕ} (hd : G.HasBoundedDegree d) (u : lp (fun _ : V ↦ ℝ) 2) :
    ‖WithLp.toLp 2 (u, (⟨fun e : G.Dart ↦ (u e.snd - u e.fst) / Real.sqrt 2,
      memℓp_dart_of_hasBoundedDegree G hd u⟩ : lp (fun _ : G.Dart ↦ ℝ) 2))‖ ≤
      Real.sqrt (1 + 2 * (d : ℝ)) * ‖u‖ := by
  let b : lp (fun _ : G.Dart ↦ ℝ) 2 := ⟨fun e : G.Dart ↦ (u e.snd - u e.fst) / Real.sqrt 2,
    memℓp_dart_of_hasBoundedDegree G hd u⟩
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, Real.sq_sqrt (by positivity),
    WithLp.prod_norm_sq_eq_of_L2]
  change ‖u‖ ^ 2 + ‖b‖ ^ 2 ≤ (1 + 2 * (d : ℝ)) * ‖u‖ ^ 2
  let g : V → V → ℝ := fun x y ↦ (1 / 2 : ℝ) * ((u y - u x) * (u y - u x))
  have h2 : (2 : ℝ≥0∞).toReal = (2 : ℕ) := by norm_num
  have hpt (e : G.Dart) : ‖b e‖ ^ (2 : ℝ≥0∞).toReal = g e.fst e.snd := by
    change ‖(u e.snd - u e.fst) / Real.sqrt 2‖ ^ (2 : ℝ≥0∞).toReal = g e.fst e.snd
    rw [h2, Real.rpow_natCast, Real.norm_eq_abs, sq_abs, sq, dart_mul_eq_half_diff]
  have habs : Summable fun e : G.Dart ↦ |g e.fst e.snd| :=
    ((lp.memℓp b).summable (by simp)).congr fun e ↦ by
      rw [hpt e, abs_of_nonneg (mul_nonneg (by positivity) (mul_self_nonneg _))]
  have hsnd : ‖b‖ ^ 2 ≤ 2 * (d : ℝ) * ‖u‖ ^ 2 := by
    have hnorm' : ‖b‖ ^ 2 = ∑' e : G.Dart, g e.fst e.snd := by
      calc ‖b‖ ^ 2 = ‖b‖ ^ (2 : ℝ≥0∞).toReal := by rw [h2, Real.rpow_natCast]
        _ = _ := (lp.norm_rpow_eq_tsum (p := 2) (by simp) b).trans (tsum_congr hpt)
    rw [hnorm', tsum_dart_pair_eq G (g := g) habs]
    exact (tsum_congr fun x ↦ (Finset.mul_sum _ _ _).symm).trans_le
      (tsum_dirichletForm_lp2_le_of_hasBoundedDegree G hd u)
  linarith

/-- Continuous linear lift $\ell^2(V) \toL \ell^2(V) \times_2 \ell^2(\mathrm{Dart}(G))$ under
bounded degree. -/
def lp2ToAmbientCLM {d : ℕ} (hd : G.HasBoundedDegree d) :
    lp (fun _ : V ↦ ℝ) 2 →L[ℝ]
      WithLp 2 (lp (fun _ : V ↦ ℝ) 2 × lp (fun _ : G.Dart ↦ ℝ) 2) := LinearMap.mkContinuous
    { toFun u := WithLp.toLp 2 (u, ⟨fun e : G.Dart ↦ (u e.snd - u e.fst) / Real.sqrt 2,
        memℓp_dart_of_hasBoundedDegree G hd u⟩)
      map_add' u v := by
        apply (WithLp.equiv 2 _).injective; apply Prod.ext; · rfl
        · ext e
          change ((u + v) e.snd - (u + v) e.fst) / Real.sqrt 2 =
            (u e.snd - u e.fst) / Real.sqrt 2 + (v e.snd - v e.fst) / Real.sqrt 2
          simp; ring
      map_smul' c u := by
        apply (WithLp.equiv 2 _).injective; apply Prod.ext; · rfl
        · ext e
          change ((c • u) e.snd - (c • u) e.fst) / Real.sqrt 2 =
            c * ((u e.snd - u e.fst) / Real.sqrt 2)
          simp [smul_eq_mul]; ring }
    (Real.sqrt (1 + 2 * (d : ℝ))) (norm_lp2ToAmbient_le G hd)

/-- Under bounded degree `d`, `lp2ToAmbientCLM G hd u` lies in `sobolevSubmodule G`. -/
theorem lp2ToAmbientCLM_mem_sobolevSubmodule {d : ℕ} (hd : G.HasBoundedDegree d)
    (u : lp (fun _ : V ↦ ℝ) 2) : lp2ToAmbientCLM G hd u ∈ sobolevSubmodule G := by
  classical
  have htend : Tendsto (fun s : Finset V ↦ lp2ToAmbientCLM G hd (∑ x ∈ s, lp.single 2 x (u x)))
      atTop (𝓝 (lp2ToAmbientCLM G hd u)) :=
    ((lp2ToAmbientCLM G hd).continuous.tendsto u).comp
      (lp.hasSum_single (by simp : (2 : ℝ≥0∞) ≠ ⊤) u)
  refine (Submodule.isClosed_topologicalClosure _).mem_of_tendsto htend
    (Eventually.of_forall fun s ↦ ?_)
  let φ : V →₀ ℝ := ∑ x ∈ s, Finsupp.single x (u x)
  have hval (x : V) : (∑ y ∈ s, lp.single (E := fun _ : V ↦ ℝ) 2 y (u y)) x = φ x := by
    change (∑ y ∈ s, lp.single (E := fun _ : V ↦ ℝ) 2 y (u y)) x =
      (∑ y ∈ s, Finsupp.single y (u y)) x
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t hat ih =>
      rw [Finset.sum_insert hat, Finset.sum_insert hat, lp.coeFn_add, Pi.add_apply,
        Finsupp.coe_add, Pi.add_apply, ih]
      have hs : (lp.single (E := fun _ : V ↦ ℝ) 2 a (u a) : V → ℝ) x =
          Finsupp.single a (u a) x := by simp [Finsupp.single_apply, Pi.single_apply, eq_comm]
      rw [hs]
  have heq : lp2ToAmbientCLM G hd (∑ x ∈ s, lp.single 2 x (u x)) = embedFinsuppAmbient G φ := by
    apply (WithLp.equiv 2 _).injective; apply Prod.ext
    · ext x; exact hval x
    · ext e
      change ((∑ y ∈ s, lp.single 2 y (u y)) e.snd - (∑ y ∈ s, lp.single 2 y (u y)) e.fst) /
        Real.sqrt 2 = (φ e.snd - φ e.fst) / Real.sqrt 2
      rw [hval e.snd, hval e.fst]
  rw [heq]; exact Submodule.le_topologicalClosure _ ⟨φ, rfl⟩

/-- Continuous linear lift $\ell^2(V) \toL H^1(G)$ under bounded degree `d`. -/
def lp2ToSobolevCLM {d : ℕ} (hd : G.HasBoundedDegree d) :
    lp (fun _ : V ↦ ℝ) 2 →L[ℝ] SobolevH1 G :=
  LinearMap.mkContinuous
    { toFun u := ⟨⟨lp2ToAmbientCLM G hd u, lp2ToAmbientCLM_mem_sobolevSubmodule G hd u⟩⟩
      map_add' u v := congrArg SobolevH1.mk (Subtype.ext (map_add (lp2ToAmbientCLM G hd) u v))
      map_smul' c u := congrArg SobolevH1.mk (Subtype.ext (map_smul (lp2ToAmbientCLM G hd) c u)) }
    (Real.sqrt (1 + 2 * (d : ℝ))) (norm_lp2ToAmbient_le G hd)
/-- Topological linear isomorphism `SobolevH1 G ≃L[ℝ] lp (fun _ : V ↦ ℝ) 2` under bounded degree. -/
def sobolevEquivLp2 {d : ℕ} (hd : G.HasBoundedDegree d) :
    SobolevH1 G ≃L[ℝ] lp (fun _ : V ↦ ℝ) 2 :=
  ContinuousLinearEquiv.equivOfInverse (toLp2CLM G) (lp2ToSobolevCLM G hd)
    (fun _ ↦ by ext; rfl) (fun _ ↦ by ext; rfl)
@[simp, grind =] theorem coe_sobolevEquivLp2 {d : ℕ} (hd : G.HasBoundedDegree d) (u : SobolevH1 G) :
    (sobolevEquivLp2 G hd u : V → ℝ) = u := rfl
@[simp, grind =] lemma sobolevEquivLp2_apply {d : ℕ} (hd : G.HasBoundedDegree d)
    (u : SobolevH1 G) (x : V) : sobolevEquivLp2 G hd u x = u x := rfl
@[simp, grind =] lemma sobolevEquivLp2_symm_apply {d : ℕ} (hd : G.HasBoundedDegree d)
    (v : lp (fun _ : V ↦ ℝ) 2) (x : V) : (sobolevEquivLp2 G hd).symm v x = v x := rfl
/-- Lower norm bound $\|u\|_{\ell^2} \le \|u\|_{H^1}$ for `sobolevEquivLp2`. -/
theorem norm_sobolevEquivLp2_le {d : ℕ} (hd : G.HasBoundedDegree d) (u : SobolevH1 G) :
    ‖sobolevEquivLp2 G hd u‖ ≤ ‖u‖ := norm_toLp2CLM_le u
/-- Upper norm bound $\|u\|_{H^1} \le \sqrt{1 + 2 d} \, \|u\|_{\ell^2}$ under bounded degree `d`. -/
theorem norm_le_sqrt_mul_sobolevEquivLp2 {d : ℕ} (hd : G.HasBoundedDegree d) (u : SobolevH1 G) :
    ‖u‖ ≤ Real.sqrt (1 + 2 * (d : ℝ)) * ‖sobolevEquivLp2 G hd u‖ := by
  have heq : u = lp2ToSobolevCLM G hd (sobolevEquivLp2 G hd u) := by ext; rfl
  conv_lhs => rw [heq]
  exact norm_lp2ToAmbient_le G hd (sobolevEquivLp2 G hd u)

end BoundedDegreeAndEmbeddings

section LpEmbeddingsAndInterpolation

private lemma rpow_le_sq_mul_rpow {t q M : ℝ} (hq : 2 ≤ q) (ht0 : 0 ≤ t) (ht : t ≤ M) :
    t ^ q ≤ t ^ (2 : ℝ) * M ^ (q - 2) := by
  by_cases h0 : t = 0
  · rw [h0, Real.zero_rpow (by linarith), Real.zero_rpow (by norm_num), zero_mul]
  · have hpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm h0)
    calc t ^ q = t ^ (2 + (q - 2)) := by congr 1; ring
      _ = t ^ (2 : ℝ) * t ^ (q - 2) := Real.rpow_add hpos 2 (q - 2)
      _ ≤ t ^ (2 : ℝ) * M ^ (q - 2) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht0 ht (by linarith)) (by positivity)

/-- Contractive norm bound $\|u\|_{\ell^p} \le \|u\|_{\ell^2}$ for $2 \le p \le \infty$. -/
theorem norm_linearMapOfLE_le_of_two_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 2 ≤ p)
    (u : lp (fun _ : V ↦ ℝ) 2) : ‖lp.linearMapOfLE ℝ (fun _ : V ↦ ℝ) hp u‖ ≤ ‖u‖ := by
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · exact lp.norm_le_of_forall_le (norm_nonneg u) fun x ↦
      by simpa using lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) u x
  · have hp2 : 2 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
    have hp_pos : 0 < p.toReal := by linarith
    refine lp.norm_le_of_forall_sum_le hp_pos (norm_nonneg u) fun s ↦ ?_
    by_cases hu0 : ‖u‖ = 0
    · rw [norm_eq_zero.mp hu0]; simp [Real.zero_rpow hp_pos.ne']
    · have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0)
      have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
      calc ∑ x ∈ s, ‖(lp.linearMapOfLE ℝ (fun _ : V ↦ ℝ) hp u) x‖ ^ p.toReal
          ≤ ∑ x ∈ s, ‖u x‖ ^ (2 : ℝ) * ‖u‖ ^ (p.toReal - 2) :=
            Finset.sum_le_sum fun x _ ↦ rpow_le_sq_mul_rpow hp2 (norm_nonneg _)
              (lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) u x)
        _ = (∑ x ∈ s, ‖u x‖ ^ (2 : ℝ≥0∞).toReal) * ‖u‖ ^ (p.toReal - 2) := by
            rw [h2, ← Finset.sum_mul]
        _ ≤ ‖u‖ ^ (2 : ℝ≥0∞).toReal * ‖u‖ ^ (p.toReal - 2) :=
            mul_le_mul_of_nonneg_right (lp.sum_rpow_le_norm_rpow (by simp) u s) (by positivity)
        _ = ‖u‖ ^ p.toReal := by rw [h2, ← Real.rpow_add hu_pos]; congr 1; ring

/-- Contractive embedding `SobolevH1 G →L[ℝ] lp (fun _ : V ↦ ℝ) p` ($2 \le p \le \infty$). -/
def sobolevToLp (G : SimpleGraph V) [G.LocallyFinite] (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 2 ≤ p) :
    SobolevH1 G →L[ℝ] lp (fun _ : V ↦ ℝ) p :=
  ((lp.linearMapOfLE ℝ (fun _ : V ↦ ℝ) hp).mkContinuous 1 fun u ↦ by
    simpa using norm_linearMapOfLE_le_of_two_le p hp u).comp (toLp2CLM G)
@[simp, grind =] lemma sobolevToLp_apply {G : SimpleGraph V} [G.LocallyFinite]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 2 ≤ p) (u : SobolevH1 G) (x : V) :
    sobolevToLp G p hp u x = u x := rfl
/-- Norm bound $\|u\|_{\ell^p} \le \|u\|_{\ell^2}$ for $u \in H^1(G)$ and $2 \le p \le \infty$. -/
theorem norm_sobolevToLp_le_toLp2CLM {G : SimpleGraph V} [G.LocallyFinite]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 2 ≤ p) (u : SobolevH1 G) :
    ‖sobolevToLp G p hp u‖ ≤ ‖toLp2CLM G u‖ := norm_linearMapOfLE_le_of_two_le p hp (toLp2CLM G u)
/-- Bound $\|u\|_{\ell^p} \le \|u\|_{H^1}$ for $u \in H^1(G)$ and $2 \le p \le \infty$. -/
theorem norm_sobolevToLp_le {G : SimpleGraph V} [G.LocallyFinite]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 2 ≤ p) (u : SobolevH1 G) : ‖sobolevToLp G p hp u‖ ≤ ‖u‖ :=
  (norm_sobolevToLp_le_toLp2CLM p hp u).trans (norm_toLp2CLM_le u)

private lemma summable_sq_lp2 (u : lp (fun _ : V ↦ ℝ) 2) : Summable fun x : V ↦ |u x| ^ 2 := by
  refine ((lp.memℓp u).summable (by simp)).congr fun x ↦ ?_
  have h2 : (2 : ℝ≥0∞).toReal = (2 : ℕ) := by norm_num
  rw [h2, Real.rpow_natCast, Real.norm_eq_abs]
/-- Summability of $x \mapsto |u(x)|^q$ for $u \in \ell^2(V)$ and $q > 2$. -/
theorem summable_abs_rpow_of_lp2 (u : lp (fun _ : V ↦ ℝ) 2) {q : ℝ} (hq : 2 < q) :
    Summable fun x : V ↦ |u x| ^ q :=
  ((summable_sq_lp2 u).mul_right (‖u‖ ^ (q - 2))).of_nonneg_of_le
    (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) q) fun x ↦ by
      simpa only [Real.rpow_two] using rpow_le_sq_mul_rpow hq.le (abs_nonneg _)
        (by simpa only [Real.norm_eq_abs] using
          lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) u x)

/-- Interpolation: $\sum_x |u(x)|^q \le \|u\|_{\ell^2}^2 M^{q-2}$ for $q > 2$. -/
theorem tsum_abs_rpow_le_of_forall_abs_le (u : lp (fun _ : V ↦ ℝ) 2) {q M : ℝ}
    (hq : 2 < q) (hM : ∀ x : V, |u x| ≤ M) : (∑' x : V, |u x| ^ q) ≤ ‖u‖ ^ 2 * M ^ (q - 2) := by
  have htsum_sq : (∑' x : V, |u x| ^ 2) = ‖u‖ ^ 2 := by
    have h := lp.norm_rpow_eq_tsum (p := 2) (by simp) u
    have h2 : (2 : ℝ≥0∞).toReal = (2 : ℕ) := by norm_num
    have hlhs : ‖u‖ ^ 2 = ‖u‖ ^ (2 : ℝ≥0∞).toReal := by rw [h2, Real.rpow_natCast]
    rw [hlhs, h]; exact tsum_congr fun _ ↦ by rw [h2, Real.rpow_natCast, Real.norm_eq_abs]
  calc (∑' x : V, |u x| ^ q)
      ≤ ∑' x : V, |u x| ^ 2 * M ^ (q - 2) :=
        (summable_abs_rpow_of_lp2 u hq).tsum_le_tsum
          (fun x ↦ by simpa only [Real.rpow_two] using
            rpow_le_sq_mul_rpow hq.le (abs_nonneg _) (hM x))
          ((summable_sq_lp2 u).mul_right (M ^ (q - 2)))
    _ = ‖u‖ ^ 2 * M ^ (q - 2) := by rw [tsum_mul_right, htsum_sq]

/-- Contrapositive point-concentration lower bound for $u \in \ell^2(V)$ and $q > 2$. -/
theorem exists_le_abs_of_le_tsum_rpow {u : lp (fun _ : V ↦ ℝ) 2} {q c B : ℝ}
    (hq : 2 < q) (hc : 0 < c) (hB : 0 < B) (hsum : c ≤ ∑' x : V, |u x| ^ q) (hnorm : ‖u‖ ≤ B) :
    ∃ y : V, (c / (2 * B ^ 2)) ^ (1 / (q - 2)) ≤ |u y| := by
  by_contra! hlt
  let M : ℝ := (c / (2 * B ^ 2)) ^ (1 / (q - 2))
  have hbase_pos : 0 < c / (2 * B ^ 2) := by positivity
  have hle := tsum_abs_rpow_le_of_forall_abs_le u hq fun x ↦ (hlt x).le
  have hMq : M ^ (q - 2) = c / (2 * B ^ 2) := by
    dsimp only [M]
    rw [← Real.rpow_mul hbase_pos.le, one_div_mul_cancel (by linarith), Real.rpow_one]
  have hprod : ‖u‖ ^ 2 * M ^ (q - 2) ≤ c / 2 := calc
    ‖u‖ ^ 2 * M ^ (q - 2) ≤ B ^ 2 * (c / (2 * B ^ 2)) := by
      rw [← hMq]; exact mul_le_mul_of_nonneg_right
        (sq_le_sq' (by linarith [norm_nonneg u]) hnorm) (by rw [hMq]; exact hbase_pos.le)
    _ = c / 2 := by field_simp [hB.ne']
  linarith

end LpEmbeddingsAndInterpolation

end SobolevH1

/-! ### 3. Witnesses on $K_2$ -/

section Witnesses

/-- Positive `[Nontrivial]` witness on $K_2$: constant $1$ solves $-\Delta u + 2 u = 2 u$. -/
theorem isWeakCcSolution_const_completeGraph_fin2 :
    IsWeakCcSolution (SimpleGraph.completeGraph (Fin 2))
      (fun _ ↦ (2 : ℝ)) (fun _ s ↦ 2 * s) (fun _ ↦ 1) := by
  rw [isWeakCcSolution_iff_isPointwiseSolution, isPointwiseSolution_iff]; intro x; simp

/-- Negative `[Nontrivial]` witness on $K_2$: constant $1$ fails $-\Delta u + 2 u = 0$. -/
theorem not_isWeakCcSolution_completeGraph_fin2 :
    ¬ IsWeakCcSolution (SimpleGraph.completeGraph (Fin 2))
      (fun _ ↦ (2 : ℝ)) (fun _ _ ↦ 0) (fun _ ↦ 1) := by
  rw [isWeakCcSolution_iff_isPointwiseSolution, isPointwiseSolution_iff]
  intro h; have h0 := h 0; simp at h0

end Witnesses

end Papers.arxiv_2108_00711
