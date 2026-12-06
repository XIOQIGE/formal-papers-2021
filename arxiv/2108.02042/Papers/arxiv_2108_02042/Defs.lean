module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamas Dozsa, Ferenc Schipp, "A
   generalization of the root function", arXiv:2108.02042, https://arxiv.org/abs/2108.02042.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.BlaschkeBranch
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Definitions and Basic Algebra for Blaschke Root Branches

This module defines the fundamental mathematical objects, domains, operators, and auxiliary
polynomials used to study inverse branches of finite Blaschke products as generalizations of the
complex $n$-th root function.

## Main declarations

- `Papers.arxiv_2108_02042.unitIntervalI`, `Papers.arxiv_2108_02042.nthRootBranch`,
  `Papers.arxiv_2108_02042.posNthRootBranch`, `Papers.arxiv_2108_02042.nthRootNewtonStep`:
  the principal angle interval $[-\pi, \pi)$, complex and positive-base $n$-th root branches, and
  the Newton iteration step for $v^n = w$.
- `Papers.arxiv_2108_02042.blaschkeFn`, `Papers.arxiv_2108_02042.blaschkeProd`,
  `Papers.arxiv_2108_02042.criticalPoints`, `Papers.arxiv_2108_02042.criticalValues`,
  `Papers.arxiv_2108_02042.radialSegment`, `Papers.arxiv_2108_02042.criticalParams`:
  Blaschke factors, finite Blaschke products, critical points, critical values, radial segments, and
  critical angular parameters.
- `Papers.arxiv_2108_02042.poleFreeDisc`, `Papers.arxiv_2108_02042.regularDomain`,
  `Papers.arxiv_2108_02042.blaschkeRatio`, `Papers.arxiv_2108_02042.nestedCircle`:
  the pole-free disc $\mathbb{D}_R$, the regular domain
  $\Omega = \mathbb{D}_R \setminus (A \cup A')$, the logarithmic-derivative reciprocal
  $B(z) / B'(z)$, and nested circles $C_r$.
- `Papers.arxiv_2108_02042.blaschkeNewtonStep`,
  `Papers.arxiv_2108_02042.blaschkeNewtonStepPaperTypo`,
  `Papers.arxiv_2108_02042.preimagePoly`, `Papers.arxiv_2108_02042.preimagePolyPaperTypo`,
  `Papers.arxiv_2108_02042.sampleBlaschkeZeros`: Newton maps, fiber polynomials, and an
  intended-domain degree-$2$ Blaschke zero multiset witness.

## Source correspondence

Corresponds to Sections 1–3 of Tamás Dózsa and Ferenc Schipp, *A generalization of the root
function* (`arXiv:2108.02042`):
- Section 1 (Introduction): `unitIntervalI`, `nthRootBranch`, `posNthRootBranch`,
  `nthRootNewtonStep`, `blaschkeFn`, `blaschkeProd`, `criticalPoints`, `criticalValues`,
  `radialSegment`, `criticalParams`.
- Section 2 (Differential equation form of the problem): `poleFreeDisc`, `regularDomain`,
  `blaschkeRatio`, `nestedCircle`.
- Section 3 (Inverse algorithm): `blaschkeNewtonStep`, `blaschkeNewtonStepPaperTypo`,
  `preimagePoly`, `preimagePolyPaperTypo`.
-/

public section

namespace Papers.arxiv_2108_02042

open Complex Filter Metric Real Set
open scoped ComplexConjugate Topology

/-! ### Principal angle interval and classical $n$-th root branches -/

section RootBranches

/-- The half-open angle interval $\mathbb{I} := [-\pi, \pi)$ parametrizing principal polar
angles. -/
@[expose, nolint defsWithUnderscore]
noncomputable def unitIntervalI : Set ℝ :=
  Ico (-Real.pi) Real.pi

/-- Definitional unfolding of `unitIntervalI`. -/
theorem unitIntervalI_def : unitIntervalI = Ico (-Real.pi) Real.pi := rfl

/-- Membership characterization for `unitIntervalI`. -/
@[simp, grind =]
theorem mem_unitIntervalI_iff {t : ℝ} : t ∈ unitIntervalI ↔ -Real.pi ≤ t ∧ t < Real.pi :=
  Iff.rfl

/-- Every real angle $\theta$ admits a representative $t \in [-\pi, \pi)$ differing from $\theta$ by
an integer multiple of $2\pi$. -/
theorem exists_mem_unitIntervalI_exp_eq (θ : ℝ) :
    ∃ t ∈ unitIntervalI, Complex.exp ((t : ℂ) * Complex.I) = Complex.exp ((θ : ℂ) * Complex.I) ∧
      ∃ m : ℤ, θ = t + 2 * (m : ℝ) * Real.pi := by
  set w : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hw_norm : ‖w‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw_norm]; exact one_ne_zero)
  have harg := Complex.arg_mem_Ioc w
  set t : ℝ := if Complex.arg w = Real.pi then -Real.pi else Complex.arg w
  have ht_mem : t ∈ unitIntervalI := by
    dsimp only [t]
    split_ifs with hpi
    · exact ⟨le_rfl, neg_lt_self Real.pi_pos⟩
    · exact ⟨harg.1.le, lt_of_le_of_ne harg.2 hpi⟩
  have harg_exp : Complex.exp ((t : ℂ) * Complex.I) = w := by
    dsimp only [t]
    split_ifs with hpi
    · have hw_polar := Complex.norm_mul_exp_arg_mul_I w
      rw [hw_norm, Complex.ofReal_one, one_mul, hpi] at hw_polar
      rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg_pi_mul_I, ← hw_polar,
        Complex.exp_pi_mul_I]
    · have hw_polar := Complex.norm_mul_exp_arg_mul_I w
      rw [hw_norm, Complex.ofReal_one, one_mul] at hw_polar
      exact hw_polar
  have hexp_eq : Complex.exp ((θ : ℂ) * Complex.I) = Complex.exp ((t : ℂ) * Complex.I) :=
    harg_exp.symm
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
  refine ⟨t, ht_mem, harg_exp, m, ?_⟩
  have hm_div : (θ : ℂ) = (t : ℂ) + (m : ℂ) * (2 * (Real.pi : ℂ)) := by
    apply mul_right_cancel₀ Complex.I_ne_zero
    calc (θ : ℂ) * Complex.I
        = (t : ℂ) * Complex.I + (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hm
      _ = ((t : ℂ) + (m : ℂ) * (2 * (Real.pi : ℂ))) * Complex.I := by ring
  have hm_re := congrArg Complex.re hm_div
  simp only [Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.intCast_re,
    Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_im] at hm_re
  linarith

/-- The $k$-th complex branch $\varphi_k(r, t) := r^{1/n} e^{i(t/n + 2k\pi/n)}$ of the $n$-th
root function in polar coordinates. -/
@[expose, nolint defsWithUnderscore]
noncomputable def nthRootBranch (n k : ℕ) (r t : ℝ) : ℂ :=
  ((r : ℂ) ^ ((1 : ℂ) / (n : ℂ))) *
    Complex.exp (((t : ℂ) / (n : ℂ) + 2 * (k : ℂ) * Real.pi / (n : ℂ)) * Complex.I)

/-- Definitional unfolding of `nthRootBranch`. -/
theorem nthRootBranch_def (n k : ℕ) (r t : ℝ) :
    nthRootBranch n k r t =
      ((r : ℂ) ^ ((1 : ℂ) / (n : ℂ))) *
        Complex.exp (((t : ℂ) / (n : ℂ) + 2 * (k : ℂ) * Real.pi / (n : ℂ)) * Complex.I) := rfl

/-- Real-valued positive-base helper for the $k$-th branch of the $n$-th root function. -/
@[expose, nolint defsWithUnderscore]
noncomputable def posNthRootBranch (n k : ℕ) (r t : ℝ) : ℂ :=
  ((r ^ ((1 : ℝ) / (n : ℝ)) : ℝ) : ℂ) *
    Complex.exp (((t / (n : ℝ) + 2 * (k : ℝ) * Real.pi / (n : ℝ)) : ℝ) * Complex.I)

/-- Definitional unfolding of `posNthRootBranch`. -/
theorem posNthRootBranch_def (n k : ℕ) (r t : ℝ) :
    posNthRootBranch n k r t =
      ((r ^ ((1 : ℝ) / (n : ℝ)) : ℝ) : ℂ) *
        Complex.exp (((t / (n : ℝ) + 2 * (k : ℝ) * Real.pi / (n : ℝ)) : ℝ) * Complex.I) := rfl

/-- For nonnegative radii $r \ge 0$, `posNthRootBranch` agrees with `nthRootBranch`. -/
theorem posNthRootBranch_eq_nthRootBranch {n k : ℕ} {r t : ℝ} (hr : 0 ≤ r) :
    posNthRootBranch n k r t = nthRootBranch n k r t := by
  rw [posNthRootBranch_def, nthRootBranch_def, Complex.ofReal_cpow hr]
  push_cast
  rfl

/-- For $r \ge 0$, the modulus of `posNthRootBranch n k r t` is $r^{1/n}$. -/
theorem norm_posNthRootBranch {n k : ℕ} {r t : ℝ} (hr : 0 ≤ r) :
    ‖posNthRootBranch n k r t‖ = r ^ ((1 : ℝ) / (n : ℝ)) := by
  rw [posNthRootBranch_def, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg hr _), Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Advancing the branch index $k \mapsto k + 1$ rotates `posNthRootBranch n k r t` by
$e^{2\pi i / n}$. -/
theorem posNthRootBranch_succ (n k : ℕ) (r t : ℝ) :
    posNthRootBranch n (k + 1) r t =
      posNthRootBranch n k r t * Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (n : ℂ)) := by
  rw [posNthRootBranch_def, posNthRootBranch_def, mul_assoc _ (Complex.exp _) (Complex.exp _),
    ← Complex.exp_add]
  refine congrArg (((r ^ ((1 : ℝ) / (n : ℝ)) : ℝ) : ℂ) * ·) (congrArg Complex.exp ?_)
  push_cast
  ring

/-- For $n \ne 0$ and $r \ge 0$, raising `posNthRootBranch n k r t` to the $n$-th power recovers
$r e^{it}$. -/
theorem posNthRootBranch_pow_eq {n k : ℕ} (hn : n ≠ 0) {r t : ℝ} (hr : 0 ≤ r) :
    posNthRootBranch n k r t ^ n = (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) := by
  have hn_real : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hn_complex : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [posNthRootBranch_def, mul_pow, ← Complex.ofReal_pow, ← Real.rpow_natCast,
    ← Real.rpow_mul hr, one_div_mul_cancel hn_real, Real.rpow_one, ← Complex.exp_nat_mul]
  congr 1
  have hexp :
      (n : ℂ) * (((t / (n : ℝ) + 2 * (k : ℝ) * Real.pi / (n : ℝ)) : ℝ) * Complex.I) =
        (t : ℂ) * Complex.I + (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    field_simp [hn_complex]
  rw [hexp, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]

/-- One step of Newton's iteration $v \mapsto v - (v^n - w) / (n v^{n-1})$ for solving
$v^n = w$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def nthRootNewtonStep (n : ℕ) (w v : ℂ) : ℂ :=
  v - (v ^ n - w) / ((n : ℂ) * v ^ (n - 1))

/-- Definitional unfolding of `nthRootNewtonStep`. -/
theorem nthRootNewtonStep_def (n : ℕ) (w v : ℂ) :
    nthRootNewtonStep n w v = v - (v ^ n - w) / ((n : ℂ) * v ^ (n - 1)) := rfl

/-- Any $n$-th root $v$ of $w$ is a fixed point of `nthRootNewtonStep n w`. -/
theorem nthRootNewtonStep_eq_self_of_pow_eq {n : ℕ} {w v : ℂ} (hv : v ^ n = w) :
    nthRootNewtonStep n w v = v := by
  simp [nthRootNewtonStep, hv]

end RootBranches

/-! ### Blaschke factors, Blaschke products, critical loci, and radial segments -/

section BlaschkeObjects

/-- The elementary Blaschke factor $B_a(z) := (z - a) / (1 - \overline{a} z)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def blaschkeFn (a z : ℂ) : ℂ :=
  Complex.blaschkeFactor a z

/-- Definitional unfolding of `blaschkeFn`. -/
theorem blaschkeFn_def (a z : ℂ) :
    blaschkeFn a z = (z - a) / (1 - starRingEnd ℂ a * z) := rfl

/-- Identification of `blaschkeFn` with `Complex.blaschkeFactor`. -/
@[simp, grind =]
theorem blaschkeFn_eq_blaschkeFactor (a z : ℂ) :
    blaschkeFn a z = Complex.blaschkeFactor a z := rfl

/-- The Blaschke factor centered at $0$ is the identity map. -/
theorem blaschkeFn_zero (z : ℂ) : blaschkeFn 0 z = z :=
  Complex.blaschkeFactor_zero z

/-- Every Blaschke factor vanishes at its center. -/
theorem blaschkeFn_self (a : ℂ) : blaschkeFn a a = 0 :=
  Complex.blaschkeFactor_self a

/-- The finite Blaschke product $\mathrm{B}(z) := \epsilon \prod_{a \in A} B_a(z)$ with
unimodular factor $\epsilon \in S^1$ and zero multiset $A$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def blaschkeProd (u : Circle) (A : Multiset ℂ) (z : ℂ) : ℂ :=
  Complex.blaschkeProduct u A z

/-- Definitional unfolding of `blaschkeProd`. -/
theorem blaschkeProd_def (u : Circle) (A : Multiset ℂ) (z : ℂ) :
    blaschkeProd u A z = (u : ℂ) * (A.map fun a ↦ blaschkeFn a z).prod := rfl

/-- Identification of `blaschkeProd` with `Complex.blaschkeProduct`. -/
@[simp, grind =]
theorem blaschkeProd_eq_blaschkeProduct (u : Circle) (A : Multiset ℂ) (z : ℂ) :
    blaschkeProd u A z = Complex.blaschkeProduct u A z := rfl

/-- The empty Blaschke product is constant with value $(u : \mathbb{C})$. -/
theorem blaschkeProd_zero (u : Circle) (z : ℂ) : blaschkeProd u 0 z = (u : ℂ) :=
  Complex.blaschkeProduct_zero u z

/-- Inserting a zero $a$ multiplies `blaschkeProd u A z` by `blaschkeFn a z`. -/
theorem blaschkeProd_cons (u : Circle) (a : ℂ) (A : Multiset ℂ) (z : ℂ) :
    blaschkeProd u (a ::ₘ A) z = blaschkeFn a z * blaschkeProd u A z :=
  Complex.blaschkeProduct_cons u a A z

/-- When $A$ consists of $n$ copies of $0$ and $u = 1$, `blaschkeProd` specializes to $z^n$. -/
theorem blaschkeProd_one_replicate_zero (n : ℕ) (z : ℂ) :
    blaschkeProd 1 (Multiset.replicate n 0) z = z ^ n :=
  Complex.blaschkeProduct_one_replicate_zero n z

/-- The set $A' := \{b \in \mathbb{C} \mid (\forall a \in A,\; \overline{a} b \ne 1) \wedge
\mathrm{B}'(b) = 0\}$ of critical points of `blaschkeProd u A` away from its poles. -/
@[expose, nolint defsWithUnderscore]
noncomputable def criticalPoints (u : Circle) (A : Multiset ℂ) : Set ℂ :=
  {b : ℂ | (∀ a ∈ A, starRingEnd ℂ a * b ≠ 1) ∧ deriv (blaschkeProd u A) b = 0}

/-- Definitional unfolding of `criticalPoints`. -/
theorem criticalPoints_def (u : Circle) (A : Multiset ℂ) :
    criticalPoints u A =
      {b : ℂ | (∀ a ∈ A, starRingEnd ℂ a * b ≠ 1) ∧ deriv (blaschkeProd u A) b = 0} := rfl

/-- Membership characterization for `criticalPoints`. -/
@[simp, grind =]
theorem mem_criticalPoints_iff {u : Circle} {A : Multiset ℂ} {b : ℂ} :
    b ∈ criticalPoints u A ↔
      (∀ a ∈ A, starRingEnd ℂ a * b ≠ 1) ∧ deriv (blaschkeProd u A) b = 0 :=
  Iff.rfl

/-- The set $K := \mathrm{B}(A')$ of critical values of `blaschkeProd u A`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def criticalValues (u : Circle) (A : Multiset ℂ) : Set ℂ :=
  blaschkeProd u A '' criticalPoints u A

/-- Definitional unfolding of `criticalValues`. -/
theorem criticalValues_def (u : Circle) (A : Multiset ℂ) :
    criticalValues u A = blaschkeProd u A '' criticalPoints u A := rfl

/-- Membership characterization for `criticalValues`. -/
@[simp, grind =]
theorem mem_criticalValues_iff {u : Circle} {A : Multiset ℂ} {w : ℂ} :
    w ∈ criticalValues u A ↔ ∃ b ∈ criticalPoints u A, blaschkeProd u A b = w :=
  Iff.rfl

/-- The closed radial line segment $S_t := \{r e^{it} : 0 \le r \le 1\}$ at angle
$t \in \mathbb{R}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def radialSegment (t : ℝ) : Set ℂ :=
  {w : ℂ | ∃ r ∈ Icc (0 : ℝ) 1, w = (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)}

/-- Definitional unfolding of `radialSegment`. -/
theorem radialSegment_def (t : ℝ) :
    radialSegment t =
      {w : ℂ | ∃ r ∈ Icc (0 : ℝ) 1, w = (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)} := rfl

/-- Membership characterization for `radialSegment`. -/
@[simp, grind =]
theorem mem_radialSegment_iff {t : ℝ} {w : ℂ} :
    w ∈ radialSegment t ↔ ∃ r ∈ Icc (0 : ℝ) 1, w = (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) :=
  Iff.rfl

/-- Every radial segment contains the origin $0$. -/
theorem zero_mem_radialSegment (t : ℝ) : (0 : ℂ) ∈ radialSegment t :=
  ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩

/-- Every radial segment contains its unit-circle endpoint $e^{it}$. -/
theorem exp_mem_radialSegment (t : ℝ) : Complex.exp ((t : ℂ) * Complex.I) ∈ radialSegment t :=
  ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩

/-- Every radial segment lies inside the closed unit disc $\overline{B}(0, 1)$. -/
theorem radialSegment_subset_closedBall (t : ℝ) : radialSegment t ⊆ closedBall (0 : ℂ) 1 := by
  rintro w ⟨r, ⟨hr0, hr1⟩, rfl⟩
  rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
    Complex.norm_exp_ofReal_mul_I, mul_one]
  exact hr1

/-- Shifting the angle parameter by $2\pi$ leaves `radialSegment` invariant. -/
theorem radialSegment_add_two_pi (t : ℝ) : radialSegment (t + 2 * Real.pi) = radialSegment t := by
  ext w
  simp only [mem_radialSegment_iff]
  have hexp : Complex.exp (((t + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((t : ℂ) * Complex.I) := by
    rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat, add_mul, Complex.exp_add,
      Complex.exp_two_pi_mul_I, mul_one]
  simp only [hexp]

/-- The set $T_0 := \{t \in \mathbb{R} \mid S_t \cap K \ne \emptyset\}$ of critical angular
parameters whose radial segments intersect the critical value set. -/
@[expose, nolint defsWithUnderscore]
noncomputable def criticalParams (u : Circle) (A : Multiset ℂ) : Set ℝ :=
  {t : ℝ | (radialSegment t ∩ criticalValues u A).Nonempty}

/-- Definitional unfolding of `criticalParams`. -/
theorem criticalParams_def (u : Circle) (A : Multiset ℂ) :
    criticalParams u A = {t : ℝ | (radialSegment t ∩ criticalValues u A).Nonempty} := rfl

/-- Membership characterization for `criticalParams`. -/
@[simp, grind =]
theorem mem_criticalParams_iff {u : Circle} {A : Multiset ℂ} {t : ℝ} :
    t ∈ criticalParams u A ↔ (radialSegment t ∩ criticalValues u A).Nonempty :=
  Iff.rfl

end BlaschkeObjects

/-! ### Pole-free disc, regular domain, logarithmic-derivative ratio, and nested circles -/

section DomainsAndCircles

/-- The pole-free disc $\mathbb{D}_R := \{z \in \mathbb{C} \mid \forall a \in A,\;
\lVert a \rVert \lVert z \rVert < 1\}$ of radius $R = \min \{1 / \lvert a \rvert : a \in A\}$. -/
@[expose, nolint defsWithUnderscore]
def poleFreeDisc (A : Multiset ℂ) : Set ℂ :=
  {z : ℂ | ∀ a ∈ A, ‖a‖ * ‖z‖ < 1}

/-- Definitional unfolding of `poleFreeDisc`. -/
theorem poleFreeDisc_def (A : Multiset ℂ) :
    poleFreeDisc A = {z : ℂ | ∀ a ∈ A, ‖a‖ * ‖z‖ < 1} := rfl

/-- Membership characterization for `poleFreeDisc`. -/
@[simp, grind =]
theorem mem_poleFreeDisc_iff {A : Multiset ℂ} {z : ℂ} :
    z ∈ poleFreeDisc A ↔ ∀ a ∈ A, ‖a‖ * ‖z‖ < 1 :=
  Iff.rfl

/-- When $A$ consists of unit-disc zeros, the closed unit disc $\overline{B}(0, 1)$ is contained in
`poleFreeDisc A`. -/
theorem closedBall_subset_poleFreeDisc {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) :
    closedBall (0 : ℂ) 1 ⊆ poleFreeDisc A := by
  intro z hz a ha
  rw [mem_closedBall_zero_iff] at hz
  calc ‖a‖ * ‖z‖ ≤ ‖a‖ * 1 := mul_le_mul_of_nonneg_left hz (norm_nonneg a)
    _ = ‖a‖ := mul_one _
    _ < 1 := hA a ha

/-- Every point of `poleFreeDisc A` lies in the pole complement
$\{z \in \mathbb{C} \mid \forall a \in A,\; \overline{a} z \ne 1\}$. -/
theorem poleFreeDisc_subset_setOf_conj_mul_ne_one (A : Multiset ℂ) :
    poleFreeDisc A ⊆ {z : ℂ | ∀ a ∈ A, starRingEnd ℂ a * z ≠ 1} := by
  intro z hz a ha hmul
  have hlt := hz a ha
  have hnorm : ‖starRingEnd ℂ a * z‖ = 1 := by rw [hmul, norm_one]
  rw [norm_mul, Complex.norm_conj] at hnorm
  linarith

/-- Every finite Blaschke product is analytic on neighborhoods of every point of
`poleFreeDisc A`. -/
theorem analyticOnNhd_blaschkeProd_poleFreeDisc (u : Circle) (A : Multiset ℂ) :
    AnalyticOnNhd ℂ (blaschkeProd u A) (poleFreeDisc A) :=
  (Complex.analyticOnNhd_blaschkeProduct u A).mono (poleFreeDisc_subset_setOf_conj_mul_ne_one A)

/-- The regular domain $\Omega := \mathbb{D}_R \setminus (A \cup A')$ obtained by removing the
zeros and critical points of $\mathrm{B}$ from the pole-free disc $\mathbb{D}_R$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def regularDomain (u : Circle) (A : Multiset ℂ) : Set ℂ :=
  poleFreeDisc A \ ({a : ℂ | a ∈ A} ∪ criticalPoints u A)

/-- Definitional unfolding of `regularDomain`. -/
theorem regularDomain_def (u : Circle) (A : Multiset ℂ) :
    regularDomain u A = poleFreeDisc A \ ({a : ℂ | a ∈ A} ∪ criticalPoints u A) := rfl

/-- Membership characterization for `regularDomain`. -/
@[simp, grind =]
theorem mem_regularDomain_iff {u : Circle} {A : Multiset ℂ} {z : ℂ} :
    z ∈ regularDomain u A ↔ z ∈ poleFreeDisc A ∧ z ∉ A ∧ z ∉ criticalPoints u A := by
  simp [regularDomain, not_or]

/-- At every point of `regularDomain u A`, the derivative of `blaschkeProd u A` is nonzero. -/
theorem deriv_blaschkeProd_ne_zero_of_mem_regularDomain {u : Circle} {A : Multiset ℂ} {z : ℂ}
    (hz : z ∈ regularDomain u A) :
    deriv (blaschkeProd u A) z ≠ 0 := by
  rw [mem_regularDomain_iff] at hz
  intro hderiv
  exact hz.2.2 ⟨poleFreeDisc_subset_setOf_conj_mul_ne_one A hz.1, hderiv⟩

/-- The vector-field ratio $f(z) := \mathrm{B}(z) / \mathrm{B}'(z)$ governing the radial
inverse-branch differential equation on $\Omega$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def blaschkeRatio (u : Circle) (A : Multiset ℂ) (z : ℂ) : ℂ :=
  blaschkeProd u A z / deriv (blaschkeProd u A) z

/-- Definitional unfolding of `blaschkeRatio`. -/
theorem blaschkeRatio_def (u : Circle) (A : Multiset ℂ) (z : ℂ) :
    blaschkeRatio u A z = blaschkeProd u A z / deriv (blaschkeProd u A) z := rfl

/-- The nested circle $C_r := \{r e^{it} : t \in \mathbb{I}\}$ of radius $r \in \mathbb{R}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def nestedCircle (r : ℝ) : Set ℂ :=
  {w : ℂ | ∃ t ∈ unitIntervalI, w = (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)}

/-- Definitional unfolding of `nestedCircle`. -/
theorem nestedCircle_def (r : ℝ) :
    nestedCircle r =
      {w : ℂ | ∃ t ∈ unitIntervalI, w = (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)} := rfl

/-- Membership characterization for `nestedCircle`. -/
@[simp, grind =]
theorem mem_nestedCircle_iff {r : ℝ} {w : ℂ} :
    w ∈ nestedCircle r ↔ ∃ t ∈ unitIntervalI, w = (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) :=
  Iff.rfl

/-- For every positive radius $r > 0$, `nestedCircle r` coincides with `Metric.sphere (0 : ℂ) r`. -/
theorem nestedCircle_eq_sphere {r : ℝ} (hr : 0 < r) :
    nestedCircle r = sphere (0 : ℂ) r := by
  ext w
  simp only [mem_nestedCircle_iff, mem_sphere_zero_iff_norm]
  constructor
  · rintro ⟨t, _, rfl⟩
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, Complex.norm_exp_ofReal_mul_I,
      mul_one]
  · intro hw
    have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw]; exact hr.ne')
    obtain ⟨t, ht_mem, ht_exp, _⟩ := exists_mem_unitIntervalI_exp_eq (Complex.arg w)
    refine ⟨t, ht_mem, ?_⟩
    have hpolar := Complex.norm_mul_exp_arg_mul_I w
    rw [hw, ← ht_exp] at hpolar
    exact hpolar.symm

end DomainsAndCircles

/-! ### Newton maps, fiber polynomials, and intended-domain witnesses -/

section NewtonAndPolynomials

/-- The repaired complex Newton step $z \mapsto z - (\mathrm{B}(z) - w) / \mathrm{B}'(z)$ for
solving $\mathrm{B}(z) = w$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def blaschkeNewtonStep (u : Circle) (A : Multiset ℂ) (w z : ℂ) : ℂ :=
  z - (blaschkeProd u A z - w) / deriv (blaschkeProd u A) z

/-- Definitional unfolding of `blaschkeNewtonStep`. -/
theorem blaschkeNewtonStep_def (u : Circle) (A : Multiset ℂ) (w z : ℂ) :
    blaschkeNewtonStep u A w z = z - (blaschkeProd u A z - w) / deriv (blaschkeProd u A) z := rfl

/-- Where $\mathrm{B}'(z) \ne 0$, fixed points of `blaschkeNewtonStep u A w` coincide with
solutions of $\mathrm{B}(z) = w$. -/
theorem blaschkeNewtonStep_eq_self_iff {u : Circle} {A : Multiset ℂ} {w z : ℂ}
    (hderiv : deriv (blaschkeProd u A) z ≠ 0) :
    blaschkeNewtonStep u A w z = z ↔ blaschkeProd u A z = w := by
  rw [blaschkeNewtonStep_def, sub_eq_self, div_eq_zero_iff, or_iff_left hderiv, sub_eq_zero]

/-- The verbatim Section 3 Newton step formula $z \mapsto (z - z_0) - (\mathrm{B}(z) - w) /
\mathrm{B}'(z)$ containing the extra $-z_0$ offset. -/
@[expose, nolint defsWithUnderscore]
noncomputable def blaschkeNewtonStepPaperTypo
    (u : Circle) (A : Multiset ℂ) (w z₀ z : ℂ) : ℂ :=
  (z - z₀) - (blaschkeProd u A z - w) / deriv (blaschkeProd u A) z

/-- Definitional unfolding of `blaschkeNewtonStepPaperTypo`. -/
theorem blaschkeNewtonStepPaperTypo_def (u : Circle) (A : Multiset ℂ) (w z₀ z : ℂ) :
    blaschkeNewtonStepPaperTypo u A w z₀ z =
      (z - z₀) - (blaschkeProd u A z - w) / deriv (blaschkeProd u A) z := rfl

/-- `blaschkeNewtonStepPaperTypo` differs from `blaschkeNewtonStep` by the constant shift $-z_0$. -/
theorem blaschkeNewtonStepPaperTypo_eq_blaschkeNewtonStep_sub
    (u : Circle) (A : Multiset ℂ) (w z₀ z : ℂ) :
    blaschkeNewtonStepPaperTypo u A w z₀ z = blaschkeNewtonStep u A w z - z₀ := by
  simp only [blaschkeNewtonStepPaperTypo, blaschkeNewtonStep]
  ring

/-- The preimage polynomial $P_{u, A, w}(X) := u \prod_{a \in A} (X - a) - w \prod_{a \in A}
(1 - \overline{a} X)$ whose roots away from poles are the solutions of $\mathrm{B}(z) = w$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def preimagePoly (u : Circle) (A : Multiset ℂ) (w : ℂ) : Polynomial ℂ :=
  Polynomial.C (u : ℂ) * (A.map fun a ↦ Polynomial.X - Polynomial.C a).prod -
    Polynomial.C w * (A.map fun a ↦ 1 - Polynomial.C (starRingEnd ℂ a) * Polynomial.X).prod

/-- Definitional unfolding of `preimagePoly`. -/
theorem preimagePoly_def (u : Circle) (A : Multiset ℂ) (w : ℂ) :
    preimagePoly u A w =
      Polynomial.C (u : ℂ) * (A.map fun a ↦ Polynomial.X - Polynomial.C a).prod -
        Polynomial.C w * (A.map fun a ↦ 1 - Polynomial.C (starRingEnd ℂ a) * Polynomial.X).prod :=
  rfl

/-- Evaluating `preimagePoly u A w` at $z \in \mathbb{C}$. -/
theorem eval_preimagePoly (u : Circle) (A : Multiset ℂ) (w z : ℂ) :
    (preimagePoly u A w).eval z =
      (u : ℂ) * (A.map fun a ↦ z - a).prod -
        w * (A.map fun a ↦ 1 - starRingEnd ℂ a * z).prod := by
  simp only [preimagePoly, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_multiset_prod, Multiset.map_map, Function.comp_def, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_mul]

private lemma blaschkeProd_mul_prod_one_sub_conj_mul (u : Circle) (A : Multiset ℂ) (z : ℂ)
    (hden : ∀ a ∈ A, starRingEnd ℂ a * z ≠ 1) :
    blaschkeProd u A z * (A.map fun a ↦ 1 - starRingEnd ℂ a * z).prod =
      (u : ℂ) * (A.map fun a ↦ z - a).prod := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : 1 - starRingEnd ℂ a * z ≠ 0 :=
      sub_ne_zero.mpr (Ne.symm (hden a (Multiset.mem_cons_self a s)))
    have hs : ∀ b ∈ s, starRingEnd ℂ b * z ≠ 1 :=
      fun b hb ↦ hden b (Multiset.mem_cons_of_mem hb)
    simp only [blaschkeProd_cons, blaschkeFn_def, Multiset.map_cons, Multiset.prod_cons]
    calc ((z - a) / (1 - starRingEnd ℂ a * z) * blaschkeProd u s z) *
          ((1 - starRingEnd ℂ a * z) * (s.map fun b ↦ 1 - starRingEnd ℂ b * z).prod)
        = ((z - a) / (1 - starRingEnd ℂ a * z) * (1 - starRingEnd ℂ a * z)) *
            (blaschkeProd u s z * (s.map fun b ↦ 1 - starRingEnd ℂ b * z).prod) := by ring
      _ = (z - a) * (blaschkeProd u s z * (s.map fun b ↦ 1 - starRingEnd ℂ b * z).prod) := by
          rw [div_mul_cancel₀ _ ha]
      _ = (z - a) * ((u : ℂ) * (s.map fun b ↦ z - b).prod) := by rw [ih hs]
      _ = (u : ℂ) * ((z - a) * (s.map fun b ↦ z - b).prod) := by ring

/-- Away from the poles of $\mathrm{B}$, $\mathrm{B}(z) = w$ holds if and only if $z$ is a root of
`preimagePoly u A w`. -/
theorem blaschkeProd_eq_iff_eval_preimagePoly_eq_zero (u : Circle) {A : Multiset ℂ} {w z : ℂ}
    (hden : ∀ a ∈ A, starRingEnd ℂ a * z ≠ 1) :
    blaschkeProd u A z = w ↔ (preimagePoly u A w).eval z = 0 := by
  have hprod_ne : (A.map fun a ↦ 1 - starRingEnd ℂ a * z).prod ≠ 0 := by
    apply Multiset.prod_ne_zero
    rw [Multiset.mem_map]
    rintro ⟨a, ha, hzero⟩
    exact sub_ne_zero.mpr (Ne.symm (hden a ha)) hzero
  rw [eval_preimagePoly, ← blaschkeProd_mul_prod_one_sub_conj_mul u A z hden, sub_eq_zero,
    mul_eq_mul_right_iff, or_iff_left hprod_ne]

/-- The verbatim Section 3 preimage polynomial $\prod_{a \in A} (X - a) - w \prod_{a \in A}
(1 - \overline{a} X)$ omitting the unimodular prefactor $\epsilon$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def preimagePolyPaperTypo (A : Multiset ℂ) (w : ℂ) : Polynomial ℂ :=
  (A.map fun a ↦ Polynomial.X - Polynomial.C a).prod -
    Polynomial.C w * (A.map fun a ↦ 1 - Polynomial.C (starRingEnd ℂ a) * Polynomial.X).prod

/-- Definitional unfolding of `preimagePolyPaperTypo`. -/
theorem preimagePolyPaperTypo_def (A : Multiset ℂ) (w : ℂ) :
    preimagePolyPaperTypo A w =
      (A.map fun a ↦ Polynomial.X - Polynomial.C a).prod -
        Polynomial.C w * (A.map fun a ↦ 1 - Polynomial.C (starRingEnd ℂ a) * Polynomial.X).prod :=
  rfl

/-- For unit phase $u = 1$, `preimagePoly 1 A w` coincides with `preimagePolyPaperTypo A w`. -/
theorem preimagePoly_one_eq_paperTypo (A : Multiset ℂ) (w : ℂ) :
    preimagePoly 1 A w = preimagePolyPaperTypo A w := by
  simp [preimagePoly, preimagePolyPaperTypo]

/-- Concrete intended-domain degree-$2$ Blaschke zero multiset
$\{1/2, -1/2\} \subset \mathbb{D}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def sampleBlaschkeZeros : Multiset ℂ :=
  {(1 / 2 : ℂ), (-1 / 2 : ℂ)}

/-- Definitional unfolding of `sampleBlaschkeZeros`. -/
theorem sampleBlaschkeZeros_def :
    sampleBlaschkeZeros = {(1 / 2 : ℂ), (-1 / 2 : ℂ)} := rfl

/-- `sampleBlaschkeZeros` consists of unit-disc Blaschke zeros. -/
theorem isUnitDiscBlaschkeZeros_sampleBlaschkeZeros :
    Complex.IsUnitDiscBlaschkeZeros sampleBlaschkeZeros := by
  rw [sampleBlaschkeZeros, Multiset.insert_eq_cons, Complex.isUnitDiscBlaschkeZeros_cons,
    Complex.isUnitDiscBlaschkeZeros_singleton]
  norm_num

/-- `sampleBlaschkeZeros` has degree $2$. -/
theorem card_sampleBlaschkeZeros : sampleBlaschkeZeros.card = 2 := by
  simp [sampleBlaschkeZeros]

/-- The closed unit disc lies inside the pole-free disc of `sampleBlaschkeZeros`. -/
theorem closedBall_subset_poleFreeDisc_sampleBlaschkeZeros :
    closedBall (0 : ℂ) 1 ⊆ poleFreeDisc sampleBlaschkeZeros :=
  closedBall_subset_poleFreeDisc isUnitDiscBlaschkeZeros_sampleBlaschkeZeros

end NewtonAndPolynomials

end Papers.arxiv_2108_02042

end
