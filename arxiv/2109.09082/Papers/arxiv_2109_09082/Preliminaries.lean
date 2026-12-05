module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Tang, Shiqing Zhang, "On the
   convergence and applications of the inertial-like method for null-point problems",
   arXiv:2109.09082, https://arxiv.org/abs/2109.09082. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FormalizedPaper.XuRecurrence
public import PaperLib.Optimization.MonotoneOperator.ReflectedSplitting
public import PaperLib.Optimization.MonotoneOperator.PairMonotonicity.WeakConvergence

import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Preliminaries for Inertial-Like Proximal Point Methods

Preliminary definitions, Hilbert-space norm identities, resolvent and metric-projection
characterizations, weak sequential cluster sets, and scalar sequence convergence lemmas (Xu's lemma,
Opial's lemma, and Maingé's nondecreasing-index lemma) for `arXiv:2109.09082`.

## Main declarations

- `Papers.«arxiv-2109.09082».nullPointSet`: solution set
  $\Omega = \{x^* \in H : 0 \in (A + B)x^*\}$.
- `Papers.«arxiv-2109.09082».mem_nullPointSet_iff_resolvent_eq`: fixed-point characterization
  $x^* = J_\lambda^A(x^* - \lambda B x^*)$ for $\lambda > 0$.
- `Papers.«arxiv-2109.09082».isClosed_nullPointSet`,
  `Papers.«arxiv-2109.09082».convex_nullPointSet`: closedness and convexity of $\Omega$.
- `Papers.«arxiv-2109.09082».norm_sq_three_combo`: three-point affine norm-square identity.
- `Papers.«arxiv-2109.09082».weakClusterSet`: sequential weak $\omega$-limit set $\omega_w(x_n)$.
- `Papers.«arxiv-2109.09082».xu_seq_tendsto_zero`: Xu's recurrence lemma.
- `Papers.«arxiv-2109.09082».opial_weak_convergence`: Opial's weak convergence lemma.
- `Papers.«arxiv-2109.09082».maingeIndex`: Maingé's nondecreasing index sequence and bounds.

## Source correspondence

- `the_inertial_like_method_for_null_point_problems.tex`
  (`arXiv:2109.09082`):
  - Section 1 (`\label{Eq:inclusion}`, `\label{(2.3)}`, Fact 1, Fact 2): `nullPointSet`,
    `inner_resolvent_sub_nonneg`, `resolvent_firmlyNonexpansive`,
    `mem_nullPointSet_iff_resolvent_eq`.
  - Section 2 (`\label{(2.1)}`, `\label{Def:2.1}`, `\label{re:2.1}`, `\label{(2.6)}`,
    `\label{Lemma2.4}`, `\label{Lemma2.5}`, `\label{Lemma2.6}`): `norm_sq_three_combo`,
    `norm_sub_le_inv_mul_of_isCocoercive`, `resolvent_lipschitzWith_one`,
    `eq_nearestPointProj_iff`, `weakClusterSet`, `xu_seq_tendsto_zero`,
    `opial_weak_convergence`, `maingeIndex`, `maingeIndex_bounds`.

-/

@[expose] public section

open Bornology Filter Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2109_09082

/-! ### Null-Point Set and Resolvent Properties -/

section NullPointDef

variable {H : Type*} [AddCommGroup H]

/-- The solution set $\Omega = \{x^* \in H : 0 \in (A + B)x^*\}$ of the monotone inclusion
problem `0 ∈ (A + B) x^*` for set-valued `A : H → Set H` and single-valued `B : H → H`. -/
def nullPointSet (A : H → Set H) (B : H → H) : Set H :=
  MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B))

/-- Definitional unfolding of `nullPointSet`. -/
theorem nullPointSet_def (A : H → Set H) (B : H → H) :
    nullPointSet A B =
      MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B)) := rfl

/-- Membership characterization for `nullPointSet`: $x^* \in \Omega \iff -B(x^*) \in A(x^*)$. -/
@[simp, grind =]
theorem mem_nullPointSet_iff {A : H → Set H} {B : H → H} {x : H} :
    x ∈ nullPointSet A B ↔ -B x ∈ A x :=
  MonotoneOperator.mem_zeroSet_opAdd_ofFun_iff

end NullPointDef

section NullPointAndResolvent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Resolvent inequality `(1.3)` (`\label{(2.3)}`): for maximally monotone `A` on a real Hilbert
space, `r > 0`, and `y ∈ zeroSet A`, `0 ≤ ⟪resolvent A r x - y, x - resolvent A r x⟫_ℝ`. -/
theorem inner_resolvent_sub_nonneg [CompleteSpace H] {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) {r : ℝ} (hr : 0 < r)
    {y : H} (hy : y ∈ MonotoneOperator.zeroSet A) (x : H) :
    0 ≤ ⟪MonotoneOperator.resolvent A r x - y, x - MonotoneOperator.resolvent A r x⟫_ℝ := by
  have hy0 : (0 : H) ∈ A y := MonotoneOperator.mem_zeroSet_iff.mp hy
  have hmem := hA.sub_resolvent_mem hr x
  have hmono := hA.isSetMonotone hmem hy0
  rw [sub_zero, real_inner_smul_right] at hmono
  exact nonneg_of_mul_nonneg_right hmono (inv_pos.mpr hr)

/-- Fact 1 (`\label{(2.3)}`): for maximally monotone `A` on a real Hilbert space and `r > 0`, the
resolvent `J_r^A` is firmly nonexpansive:
`‖J_r^A x - J_r^A y‖ ^ 2 ≤ ‖x - y‖ ^ 2 - ‖(x - J_r^A x) - (y - J_r^A y)‖ ^ 2`. -/
theorem resolvent_firmlyNonexpansive [CompleteSpace H] {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) {r : ℝ} (hr : 0 < r) (x y : H) :
    ‖MonotoneOperator.resolvent A r x - MonotoneOperator.resolvent A r y‖ ^ 2 ≤
      ‖x - y‖ ^ 2 -
        ‖(x - MonotoneOperator.resolvent A r x) - (y - MonotoneOperator.resolvent A r y)‖ ^ 2 := by
  have hfirm := hA.isFirmlyNonexpansive_resolvent hr x y
  linarith

/-- Remark 2.1(2): for maximally monotone `A` on a real Hilbert space and `r > 0`, `J_r^A` is
nonexpansive (`1`-Lipschitz). -/
theorem resolvent_lipschitzWith_one [CompleteSpace H] {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) {r : ℝ} (hr : 0 < r) :
    LipschitzWith 1 (MonotoneOperator.resolvent A r) :=
  (hA.isFirmlyNonexpansive_resolvent hr).lipschitzWith_one

/-- Fact 2: for maximally monotone `A` on a real Hilbert space and `lam > 0`,
`x^* ∈ nullPointSet A B ↔ MonotoneOperator.resolvent A lam (x^* - lam • B x^*) = x^*`. -/
theorem mem_nullPointSet_iff_resolvent_eq [CompleteSpace H] {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) (B : H → H) {lam : ℝ} (hlam : 0 < lam) (x : H) :
    x ∈ nullPointSet A B ↔ MonotoneOperator.resolvent A lam (x - lam • B x) = x := by
  rw [mem_nullPointSet_iff, eq_comm, hA.eq_resolvent_iff_mem hlam]
  have hsub : (x - lam • B x) - x = -(lam • B x) := by abel
  rw [hsub, ← smul_neg, inv_smul_smul₀ hlam.ne']

/-- Forward-backward operator `x ↦ J_lam^A (x - lam • B x)` is `1`-Lipschitz when `A` is
maximally monotone, `B` is `γ`-cocoercive with `0 < γ`, and `0 < lam ≤ 2 * γ`. -/
theorem lipschitzWith_one_resolvent_sub_smul [CompleteSpace H] {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) {γ : ℝ} (hγ : 0 < γ) {B : H → H}
    (hB : IsCocoercive γ B) {lam : ℝ} (hlam_pos : 0 < lam) (hlam_le : lam ≤ 2 * γ) :
    LipschitzWith 1 (fun x : H ↦ MonotoneOperator.resolvent A lam (x - lam • B x)) := by
  have h2γ : LipschitzWith 1 (fun x : H ↦ x - (2 * γ) • B x) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simp only [NNReal.coe_one, one_mul, dist_eq_norm]
    have hsq : ‖(x - (2 * γ) • B x) - (y - (2 * γ) • B y)‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
      rw [show (x - (2 * γ) • B x) - (y - (2 * γ) • B y) =
        (x - y) - (2 * γ) • (B x - B y) by rw [smul_sub]; abel,
        norm_sub_sq_real (x - y) ((2 * γ) • (B x - B y)),
        real_inner_smul_right, real_inner_comm (B x - B y) (x - y),
        norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
      nlinarith [hB x y]
    nlinarith [norm_nonneg ((x - (2 * γ) • B x) - (y - (2 * γ) • B y)), norm_nonneg (x - y)]
  let t : ℝ := lam / (2 * γ)
  have ht0 : 0 ≤ t := div_nonneg hlam_pos.le (by positivity)
  have ht1 : t ≤ 1 := (div_le_one (by positivity)).mpr hlam_le
  have hfwd : LipschitzWith 1 (fun x : H ↦ x - lam • B x) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simp only [NNReal.coe_one, one_mul, dist_eq_norm]
    have hsplit : ∀ z : H, z - lam • B z = (1 - t) • z + t • (z - (2 * γ) • B z) := fun z ↦ by
      have ht_mul : t * (2 * γ) = lam := div_mul_cancel₀ lam (by positivity)
      calc z - lam • B z = z - (t * (2 * γ)) • B z := by rw [ht_mul]
        _ = (1 - t) • z + t • (z - (2 * γ) • B z) := by
            rw [sub_smul, one_smul, smul_sub, mul_smul]; abel
    have hdiff : (x - lam • B x) - (y - lam • B y) =
        (1 - t) • (x - y) + t • ((x - (2 * γ) • B x) - (y - (2 * γ) • B y)) := by
      rw [hsplit x, hsplit y]; module
    have h2γ_xy : ‖(x - (2 * γ) • B x) - (y - (2 * γ) • B y)‖ ≤ ‖x - y‖ := by
      simpa [dist_eq_norm] using h2γ.dist_le_mul x y
    calc ‖(x - lam • B x) - (y - lam • B y)‖
        = ‖(1 - t) • (x - y) + t • ((x - (2 * γ) • B x) - (y - (2 * γ) • B y))‖ := by
          rw [hdiff]
      _ ≤ ‖(1 - t) • (x - y)‖ + ‖t • ((x - (2 * γ) • B x) - (y - (2 * γ) • B y))‖ :=
          norm_add_le _ _
      _ = (1 - t) * ‖x - y‖ + t * ‖(x - (2 * γ) • B x) - (y - (2 * γ) • B y)‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht1),
            Real.norm_of_nonneg ht0]
      _ ≤ (1 - t) * ‖x - y‖ + t * ‖x - y‖ :=
          add_le_add_right (mul_le_mul_of_nonneg_left h2γ_xy ht0) _
      _ = ‖x - y‖ := by ring
  simpa only [mul_one, Function.comp_def] using
    (resolvent_lipschitzWith_one hA hlam_pos).comp hfwd

/-- The solution set `nullPointSet A B` is closed when `A` is maximally monotone and `B` is
`γ`-cocoercive (`0 < γ`). -/
theorem isClosed_nullPointSet [CompleteSpace H] {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) {γ : ℝ} (hγ : 0 < γ) {B : H → H}
    (hB : IsCocoercive γ B) : IsClosed (nullPointSet A B) := by
  have heq : nullPointSet A B =
      Function.fixedPoints (fun x : H ↦ MonotoneOperator.resolvent A γ (x - γ • B x)) := by
    ext x; exact mem_nullPointSet_iff_resolvent_eq hA B hγ x
  rw [heq]
  exact MonotoneOperator.isClosed_fixedPoints_of_lipschitzWith_one
    (lipschitzWith_one_resolvent_sub_smul hA hγ hB hγ (by linarith))

/-- The solution set `nullPointSet A B` is convex when `A` is maximally monotone and `B` is
`γ`-cocoercive (`0 < γ`). -/
theorem convex_nullPointSet [CompleteSpace H] {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) {γ : ℝ} (hγ : 0 < γ) {B : H → H}
    (hB : IsCocoercive γ B) : Convex ℝ (nullPointSet A B) := by
  have heq : nullPointSet A B =
      Function.fixedPoints (fun x : H ↦ MonotoneOperator.resolvent A γ (x - γ • B x)) := by
    ext x; exact mem_nullPointSet_iff_resolvent_eq hA B hγ x
  rw [heq]
  exact MonotoneOperator.convex_fixedPoints_of_lipschitzWith_one
    (lipschitzWith_one_resolvent_sub_smul hA hγ hB hγ (by linarith))

end NullPointAndResolvent

/-! ### Hilbert-Space Norm Identities, Cocoercivity, and Metric Projection -/

section IdentitiesAndProjection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Three-point affine norm-square identity `(2.1)` (`\label{(2.1)}`): whenever `α + β + γ = 1`,
`‖α • x + β • y + γ • z‖ ^ 2 = α * ‖x‖ ^ 2 + β * ‖y‖ ^ 2 + γ * ‖z‖ ^ 2 -
α * β * ‖x - y‖ ^ 2 - β * γ * ‖y - z‖ ^ 2 - γ * α * ‖x - z‖ ^ 2`. -/
theorem norm_sq_three_combo {α β γ : ℝ} (hsum : α + β + γ = 1) (x y z : H) :
    ‖α • x + β • y + γ • z‖ ^ 2 =
      α * ‖x‖ ^ 2 + β * ‖y‖ ^ 2 + γ * ‖z‖ ^ 2 -
        α * β * ‖x - y‖ ^ 2 - β * γ * ‖y - z‖ ^ 2 - γ * α * ‖x - z‖ ^ 2 := by
  have h1 : ‖α • x + β • y + γ • z‖ ^ 2 =
      α ^ 2 * ‖x‖ ^ 2 + β ^ 2 * ‖y‖ ^ 2 + γ ^ 2 * ‖z‖ ^ 2 +
        2 * α * β * ⟪x, y⟫_ℝ + 2 * β * γ * ⟪y, z⟫_ℝ + 2 * γ * α * ⟪x, z⟫_ℝ := by
    rw [norm_add_sq_real, norm_add_sq_real, inner_add_left,
      norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, mul_pow, sq_abs, sq_abs, sq_abs,
      real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right,
      real_inner_comm z x]
    ring
  rw [h1, norm_sub_sq_real x y, norm_sub_sq_real y z, norm_sub_sq_real x z]
  have hγ_eq : γ = 1 - α - β := by linarith
  subst hγ_eq
  ring

/-- Two-point affine norm-square identity (`γ = 0` specialization of `(2.1)`):
`‖(1 - θ) • x + θ • y‖ ^ 2 = (1 - θ) * ‖x‖ ^ 2 + θ * ‖y‖ ^ 2 - θ * (1 - θ) * ‖x - y‖ ^ 2`. -/
theorem norm_sq_two_combo (θ : ℝ) (x y : H) :
    ‖(1 - θ) • x + θ • y‖ ^ 2 =
      (1 - θ) * ‖x‖ ^ 2 + θ * ‖y‖ ^ 2 - θ * (1 - θ) * ‖x - y‖ ^ 2 := by
  have h3 := norm_sq_three_combo (α := 1 - θ) (β := θ) (γ := 0) (by ring) x y 0
  simp only [zero_smul, add_zero, norm_zero] at h3
  linarith

/-- Remark 2.1(1): every `γ`-cocoercive operator with `γ > 0` is `(1 / γ)`-Lipschitz. -/
theorem norm_sub_le_inv_mul_of_isCocoercive {γ : ℝ} (hγ : 0 < γ) {T : H → H}
    (hT : IsCocoercive γ T) (x y : H) :
    ‖T x - T y‖ ≤ γ⁻¹ * ‖x - y‖ :=
  hT.norm_sub_le hγ x y

/-- Metric projection `Metric.nearestPointProj C x` belongs to `C` when `C` is nonempty, closed,
and convex in a real Hilbert space. -/
theorem nearestPointProj_mem_of_closed_convex [CompleteSpace H] {C : Set H}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (x : H) :
    Metric.nearestPointProj C x ∈ C :=
  (VariationalAnalysis.sub_mem_convexNormalCone_of_nearestPointProj hC_ne hC_closed hC_conv x).1

/-- Obtuse-angle inequality `(2.6)` (`\label{(2.6)}`): for nonempty closed convex `C` and `y ∈ C`,
`⟪x - Metric.nearestPointProj C x, y - Metric.nearestPointProj C x⟫_ℝ ≤ 0`. -/
theorem inner_sub_nearestPointProj_nonpos [CompleteSpace H] {C : Set H}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (x : H)
    {y : H} (hy : y ∈ C) :
    ⟪x - Metric.nearestPointProj C x, y - Metric.nearestPointProj C x⟫_ℝ ≤ 0 :=
  (VariationalAnalysis.sub_mem_convexNormalCone_of_nearestPointProj
    hC_ne hC_closed hC_conv x).2 y hy

/-- Variational characterization `(2.6)` (`\label{(2.6)}`) of `Metric.nearestPointProj C x`. -/
theorem eq_nearestPointProj_iff [CompleteSpace H] {C : Set H}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {x z : H} :
    Metric.nearestPointProj C x = z ↔ z ∈ C ∧ ∀ y ∈ C, ⟪x - z, y - z⟫_ℝ ≤ 0 := by
  refine ⟨?_, fun ⟨hzC, hle⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨nearestPointProj_mem_of_closed_convex hC_ne hC_closed hC_conv x,
      fun y hy ↦ inner_sub_nearestPointProj_nonpos hC_ne hC_closed hC_conv x hy⟩
  · set p := Metric.nearestPointProj C x
    have hpC : p ∈ C := nearestPointProj_mem_of_closed_convex hC_ne hC_closed hC_conv x
    have h1 : ⟪x - p, z - p⟫_ℝ ≤ 0 :=
      inner_sub_nearestPointProj_nonpos hC_ne hC_closed hC_conv x hzC
    have h2 : ⟪x - z, p - z⟫_ℝ ≤ 0 := hle p hpC
    have hsq : ‖p - z‖ ^ 2 ≤ 0 := by
      calc ‖p - z‖ ^ 2 = ⟪p - z, p - z⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
        _ = ⟪x - z, p - z⟫_ℝ + ⟪x - p, z - p⟫_ℝ := by
            have hsub : p - z = (x - z) - (x - p) := by abel
            have hneg : z - p = -(p - z) := by abel
            rw [hneg, inner_neg_right, hsub, inner_sub_left]
            ring
        _ ≤ 0 := add_nonpos h2 h1
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (p - z)]))

end IdentitiesAndProjection

/-! ### Weak Cluster Set, Xu's Lemma, Opial's Lemma, and Maingé's Lemma -/

section SequenceLemmas

private lemma surjective_inclusionInDoubleDual_hilbert {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) := by
  intro Φ
  let e : H ≃L[ℝ] StrongDual ℝ H := (InnerProductSpace.toDual ℝ H).toContinuousLinearEquiv
  let x : H := e.symm (Φ.comp e.toContinuousLinearMap)
  refine ⟨x, ContinuousLinearMap.ext fun f ↦ ?_⟩
  have hfe : f = e (e.symm f) := (e.apply_symm_apply f).symm
  conv_lhs => rw [hfe]
  conv_rhs => rw [hfe]
  change (InnerProductSpace.toDual ℝ H (e.symm f)) x =
    (Φ.comp e.toContinuousLinearMap) (e.symm f)
  simp only [InnerProductSpace.toDual_apply_apply]
  rw [real_inner_comm]
  exact DFunLike.congr_fun (e.apply_symm_apply (Φ.comp e.toContinuousLinearMap)) (e.symm f)

/-- The sequential weak $\omega$-limit set
$\omega_w(x_n) := \{x \in H : x_{n_j} \rightharpoonup x \text{ for some subsequence } \{x_{n_j}\}\}$
of a sequence `x : ℕ → H` in a real inner product space. -/
def weakClusterSet {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x : ℕ → H) : Set H :=
  {z : H | ∃ φ : ℕ → ℕ, StrictMono φ ∧
    Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k))) atTop (𝓝 (toWeakSpace ℝ H z))}

/-- Definitional unfolding of `weakClusterSet`. -/
theorem weakClusterSet_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x : ℕ → H) :
    weakClusterSet x = {z : H | ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k))) atTop (𝓝 (toWeakSpace ℝ H z))} := rfl

/-- Membership characterization for `weakClusterSet`. -/
@[simp, grind =]
theorem mem_weakClusterSet_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {x : ℕ → H} {z : H} :
    z ∈ weakClusterSet x ↔ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k))) atTop (𝓝 (toWeakSpace ℝ H z)) := Iff.rfl

/-- If `x : ℕ → H` is bounded in a real Hilbert space, `C ⊆ H`, `weakClusterSet x ⊆ C`, and
`∀ q ∈ C, ⟪u, q - z⟫_ℝ ≤ 0`, then `limsup (fun n ↦ ⟪u, x (n + 1) - z⟫_ℝ) atTop ≤ 0`. -/
theorem limsup_inner_le_zero_of_weakClusterSet_subset {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {x : ℕ → H} (hbdd : IsBounded (range x))
    {C : Set H} (hclust : weakClusterSet x ⊆ C) {u z : H}
    (hvi : ∀ q ∈ C, ⟪u, q - z⟫_ℝ ≤ 0) :
    limsup (fun n ↦ ⟪u, x (n + 1) - z⟫_ℝ) atTop ≤ 0 := by
  let s : ℕ → ℝ := fun n ↦ ⟪u, x (n + 1) - z⟫_ℝ
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hbdd
  have hs_bdd : ∀ n : ℕ, |s n| ≤ ‖u‖ * (max 0 M + ‖z‖) := fun n ↦ by
    have hxn : ‖x (n + 1)‖ ≤ max 0 M :=
      (hM (x (n + 1)) (mem_range_self _)).trans (le_max_right 0 M)
    have hsub : ‖x (n + 1) - z‖ ≤ max 0 M + ‖z‖ := (norm_sub_le _ _).trans (by linarith)
    exact (abs_real_inner_le_norm u (x (n + 1) - z)).trans
      (mul_le_mul_of_nonneg_left hsub (norm_nonneg u))
  have hcomp : IsCompact (closure (toWeakSpace ℝ H '' range x)) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded surjective_inclusionInDoubleDual_hilbert hbdd
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  have hfreq : ∃ᶠ k in atTop, limsup s atTop - ε < s k :=
    frequently_lt_of_lt_limsup
      (isCoboundedUnder_le_of_eventually_le atTop
        (Eventually.of_forall fun k ↦ neg_le_of_abs_le (hs_bdd k)))
      (by linarith)
  obtain ⟨φ, hφ_mono, hφ_lt⟩ := extraction_of_frequently_atTop hfreq
  obtain ⟨q, ψ, hψ_mono, hq_weak⟩ :=
    TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp
      (u := fun n ↦ x (φ n + 1)) fun n ↦ mem_range_self _
  have hcomp_mono : StrictMono (fun n ↦ φ (ψ n) + 1) :=
    (hφ_mono.comp hψ_mono).add_const 1
  have hqC : q ∈ C := hclust ⟨fun n ↦ φ (ψ n) + 1, hcomp_mono, hq_weak⟩
  have hs_sub : Tendsto (fun n ↦ s (φ (ψ n))) atTop (𝓝 ⟪u, q - z⟫_ℝ) := by
    have heval := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hq_weak) (innerSL ℝ u)
    simpa only [s, innerSL_apply_apply, inner_sub_right] using heval.sub_const ⟪u, z⟫_ℝ
  have hle_q : limsup s atTop - ε ≤ ⟪u, q - z⟫_ℝ :=
    ge_of_tendsto hs_sub (Eventually.of_forall fun n ↦ (hφ_lt (ψ n)).le)
  linarith [hvi q hqC]

/-- **Lemma 2.4** (`\label{Lemma2.4}`, Xu 2002): if eventually `0 ≤ a n`, `0 ≤ β n ≤ 1`,
`0 ≤ c n`, and `a (n + 1) ≤ (1 - β n) * a n + β n * b n + c n`, with `∑ n, β n` diverging to `+∞`,
`limsup b atTop ≤ 0` (with `b` bounded above), and `Summable c`, then `Tendsto a atTop (𝓝 0)`. -/
theorem xu_seq_tendsto_zero {a β b c : ℕ → ℝ}
    (ha : ∀ᶠ n in atTop, 0 ≤ a n)
    (hβ₀ : ∀ᶠ n in atTop, 0 ≤ β n) (hβ₁ : ∀ᶠ n in atTop, β n ≤ 1)
    (hc₀ : ∀ᶠ n in atTop, 0 ≤ c n)
    (hrec : ∀ᶠ n in atTop, a (n + 1) ≤ (1 - β n) * a n + β n * b n + c n)
    (hβ_nsum : ¬ Summable β)
    (hb_bdd : IsBoundedUnder (· ≤ ·) atTop b) (hb_ls : limsup b atTop ≤ 0)
    (hc_sum : Summable c) :
    Tendsto a atTop (𝓝 0) := by
  have hβ_div : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, β k) atTop atTop := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp hβ₀
    have hns : ¬ Summable (fun k ↦ β (k + N)) := by rwa [summable_nat_add_iff N]
    have hdiv := (not_summable_iff_tendsto_nat_atTop_of_nonneg
      fun k ↦ hN (k + N) (Nat.le_add_left N k)).mp hns
    have hcomp : Tendsto (fun n ↦ ∑ k ∈ Finset.range N, β k +
        ∑ i ∈ Finset.range (n - N), β (i + N)) atTop atTop :=
      tendsto_atTop_add_const_left atTop (∑ k ∈ Finset.range N, β k)
        (hdiv.comp (tendsto_sub_atTop_nat N))
    refine hcomp.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have hsplit := Finset.sum_range_add β N (n - N)
    rw [Nat.add_sub_of_le hn] at hsplit
    rw [hsplit]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Nat.add_comm]
  exact xu_tendsto_zero_of_summable_add ha hβ₀ hβ₁ hrec hβ_div
    (fun _ hδ ↦ (eventually_lt_of_limsup_lt (hb_ls.trans_lt hδ) hb_bdd).mono fun _ h ↦ h.le)
    hc₀ hc_sum

/-- **Lemma 2.5** (`\label{Lemma2.5}`, Opial 1967): in a real Hilbert space `H`, if `S ⊆ H` is
nonempty, `lim_{n → ∞} ‖x n - z‖` exists for every `z ∈ S`, and `weakClusterSet x ⊆ S`, then `x`
converges weakly to a unique point `xBar ∈ S`. -/
theorem opial_weak_convergence {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {S : Set H} (hS : S.Nonempty) {x : ℕ → H}
    (hlim : ∀ z ∈ S, ∃ l : ℝ, Tendsto (fun n ↦ ‖x n - z‖) atTop (𝓝 l))
    (hclust : weakClusterSet x ⊆ S) :
    ∃! xBar : H, xBar ∈ S ∧
      Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H xBar)) := by
  obtain ⟨z₀, hz₀⟩ := hS
  obtain ⟨l₀, hl₀⟩ := hlim z₀ hz₀
  have hbdd : IsBounded (range x) := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hl₀).2 (l₀ + 1) (by linarith))
    let M : ℝ := max (l₀ + 1 + ‖z₀‖)
      ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ (fun n ↦ ‖x n‖))
    refine isBounded_iff_forall_norm_le.mpr ⟨M, ?_⟩
    rintro _ ⟨n, rfl⟩
    by_cases hn : N ≤ n
    · have h1 : ‖x n - z₀‖ < l₀ + 1 := hN n hn
      have h2 : ‖x n‖ ≤ ‖x n - z₀‖ + ‖z₀‖ := by
        simpa using norm_add_le (x n - z₀) z₀
      exact (by linarith : ‖x n‖ ≤ l₀ + 1 + ‖z₀‖).trans (le_max_left _ _)
    · have hlt : n < N + 1 := by omega
      exact (Finset.le_sup' (fun k ↦ ‖x k‖) (Finset.mem_range.mpr hlt)).trans (le_max_right _ _)
  have hcomp : IsCompact (closure (toWeakSpace ℝ H '' range x)) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded surjective_inclusionInDoubleDual_hilbert hbdd
  obtain ⟨xBar, φ, hφ_mono, hφ_weak⟩ :=
    TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp (u := x) fun n ↦ mem_range_self n
  have hxBar_S : xBar ∈ S := hclust ⟨φ, hφ_mono, hφ_weak⟩
  have hclust_unique : ∀ y ∈ weakClusterSet x, y = xBar := by
    rintro y ⟨ψ, hψ_mono, hψ_weak⟩
    have hy_S : y ∈ S := hclust ⟨ψ, hψ_mono, hψ_weak⟩
    obtain ⟨l₁, hl₁⟩ := hlim xBar hxBar_S
    obtain ⟨l₂, hl₂⟩ := hlim y hy_S
    have hlim_sub : ∀ (z₁ z₂ : H) (l₁ l₂ : ℝ) (ρ : ℕ → ℕ), StrictMono ρ →
        Tendsto (fun n ↦ ‖x n - z₁‖) atTop (𝓝 l₁) →
        Tendsto (fun n ↦ ‖x n - z₂‖) atTop (𝓝 l₂) →
        Tendsto (fun k ↦ toWeakSpace ℝ H (x (ρ k))) atTop (𝓝 (toWeakSpace ℝ H z₁)) →
        l₂ ^ 2 = l₁ ^ 2 + ‖z₁ - z₂‖ ^ 2 := by
      intro z₁ z₂ m₁ m₂ ρ hρ hm₁ hm₂ hρ_w
      have hsq1 : Tendsto (fun k ↦ ‖x (ρ k) - z₁‖ ^ 2) atTop (𝓝 (m₁ ^ 2)) :=
        (hm₁.comp hρ.tendsto_atTop).pow 2
      have hsq2 : Tendsto (fun k ↦ ‖x (ρ k) - z₂‖ ^ 2) atTop (𝓝 (m₂ ^ 2)) :=
        (hm₂.comp hρ.tendsto_atTop).pow 2
      have hinner : Tendsto (fun k ↦ ⟪x (ρ k) - z₁, z₁ - z₂⟫_ℝ) atTop (𝓝 0) := by
        have heval := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hρ_w)
          (innerSL ℝ (z₁ - z₂))
        have heval' : Tendsto (fun k ↦ ⟪x (ρ k), z₁ - z₂⟫_ℝ) atTop (𝓝 ⟪z₁, z₁ - z₂⟫_ℝ) := by
          simpa only [innerSL_apply_apply, real_inner_comm] using heval
        simpa only [inner_sub_left, sub_self] using heval'.sub_const ⟪z₁, z₁ - z₂⟫_ℝ
      have hcomb : Tendsto (fun k ↦ ‖x (ρ k) - z₁‖ ^ 2 + 2 * ⟪x (ρ k) - z₁, z₁ - z₂⟫_ℝ +
          ‖z₁ - z₂‖ ^ 2) atTop (𝓝 (m₁ ^ 2 + 2 * 0 + ‖z₁ - z₂‖ ^ 2)) :=
        (hsq1.add (hinner.const_mul 2)).add tendsto_const_nhds
      have heq : (fun k ↦ ‖x (ρ k) - z₁‖ ^ 2 + 2 * ⟪x (ρ k) - z₁, z₁ - z₂⟫_ℝ + ‖z₁ - z₂‖ ^ 2) =
          (fun k ↦ ‖x (ρ k) - z₂‖ ^ 2) := by
        ext k
        rw [show x (ρ k) - z₂ = (x (ρ k) - z₁) + (z₁ - z₂) by abel, norm_add_sq_real]
      rw [heq] at hcomb
      have huniq := tendsto_nhds_unique hsq2 hcomb
      linarith
    have heq1 := hlim_sub xBar y l₁ l₂ φ hφ_mono hl₁ hl₂ hφ_weak
    have heq2 := hlim_sub y xBar l₂ l₁ ψ hψ_mono hl₂ hl₁ hψ_weak
    rw [norm_sub_rev] at heq2
    have hnorm0 : ‖xBar - y‖ ^ 2 = 0 := by linarith
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))).symm
  have hfull : Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H xBar)) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
    intro f
    by_contra hnot
    rw [Metric.tendsto_atTop] at hnot
    push Not at hnot
    obtain ⟨ε, hε, hfreq⟩ := hnot
    have hfreq' : ∃ᶠ n in atTop, ε ≤ dist (f (x n)) (f xBar) :=
      Filter.frequently_atTop.mpr hfreq
    obtain ⟨φ₁, hφ₁_mono, hφ₁_ge⟩ := extraction_of_frequently_atTop hfreq'
    obtain ⟨y, ψ, hψ_mono, hψ_weak⟩ :=
      TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp
        (u := fun k ↦ x (φ₁ k)) fun k ↦ mem_range_self _
    have hy_eq : y = xBar := hclust_unique y ⟨fun k ↦ φ₁ (ψ k), hφ₁_mono.comp hψ_mono, hψ_weak⟩
    rw [hy_eq] at hψ_weak
    have heval_sub : Tendsto (fun k ↦ f (x (φ₁ (ψ k)))) atTop (𝓝 (f xBar)) :=
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hψ_weak) f
    obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp heval_sub ε hε
    have h1 := hk k le_rfl
    have h2 := hφ₁_ge (ψ k)
    linarith
  refine ⟨xBar, ⟨hxBar_S, hfull⟩, fun y ⟨_, hy_lim⟩ ↦ ?_⟩
  exact hclust_unique y ⟨id, strictMono_id, hy_lim⟩

/-- **Lemma 2.6** (`\label{Lemma2.6}`, Maingé 2008): given a real sequence `Γ : ℕ → ℝ` that does
not decrease at infinity (`∀ N : ℕ, ∃ m ≥ N, Γ m < Γ (m + 1)`), `maingeIndex Γ n` is the largest
index `k ≤ n` with `Γ k < Γ (k + 1)` (defaulting to `0` below the first ascent index). -/
noncomputable def maingeIndex (Γ : ℕ → ℝ) (n : ℕ) : ℕ := by
  classical
  exact if h : (Finset.filter (fun k ↦ Γ k < Γ (k + 1)) (Finset.Iic n)).Nonempty
    then (Finset.filter (fun k ↦ Γ k < Γ (k + 1)) (Finset.Iic n)).max' h else 0

/-- Definitional unfolding of `maingeIndex`. -/
theorem maingeIndex_def (Γ : ℕ → ℝ) (n : ℕ) :
    maingeIndex Γ n = by
      classical
      exact if h : (Finset.filter (fun k ↦ Γ k < Γ (k + 1)) (Finset.Iic n)).Nonempty
        then (Finset.filter (fun k ↦ Γ k < Γ (k + 1)) (Finset.Iic n)).max' h else 0 := rfl

private lemma exists_mainge_filter_nonempty {Γ : ℕ → ℝ}
    (hnd : ∀ N : ℕ, ∃ m ≥ N, Γ m < Γ (m + 1)) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      (Finset.filter (fun k ↦ Γ k < Γ (k + 1)) (Finset.Iic n)).Nonempty := by
  classical
  obtain ⟨n₀, -, hn₀⟩ := hnd 0
  refine ⟨n₀, fun n hn ↦ ⟨n₀, Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hn, hn₀⟩⟩⟩

/-- For `n` beyond the first ascent index of `Γ`, `maingeIndex Γ n ≤ n` and
`Γ (maingeIndex Γ n) < Γ (maingeIndex Γ n + 1)`. -/
theorem maingeIndex_spec {Γ : ℕ → ℝ} (hnd : ∀ N : ℕ, ∃ m ≥ N, Γ m < Γ (m + 1)) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      maingeIndex Γ n ≤ n ∧ Γ (maingeIndex Γ n) < Γ (maingeIndex Γ n + 1) := by
  classical
  obtain ⟨n₀, hne⟩ := exists_mainge_filter_nonempty hnd
  refine ⟨n₀, fun n hn ↦ ?_⟩
  have hmem := Finset.max'_mem _ (hne n hn)
  simp only [maingeIndex_def, hne n hn, ↓reduceDIte]
  have hf := Finset.mem_filter.mp hmem
  exact ⟨Finset.mem_Iic.mp hf.1, hf.2⟩

/-- `maingeIndex Γ` is nondecreasing on `[n₀, ∞)`. -/
theorem maingeIndex_monotone {Γ : ℕ → ℝ} (hnd : ∀ N : ℕ, ∃ m ≥ N, Γ m < Γ (m + 1)) :
    ∃ n₀ : ℕ, MonotoneOn (maingeIndex Γ) (Set.Ici n₀) := by
  classical
  obtain ⟨n₀, hne⟩ := exists_mainge_filter_nonempty hnd
  refine ⟨n₀, fun a ha b hb hab ↦ ?_⟩
  simp only [maingeIndex_def, hne a ha, hne b hb, ↓reduceDIte]
  refine Finset.max'_le _ _ _ fun k hk ↦ Finset.le_max' _ k ?_
  have hf := Finset.mem_filter.mp hk
  exact Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr ((Finset.mem_Iic.mp hf.1).trans hab), hf.2⟩

/-- `maingeIndex Γ n → ∞` as `n → ∞`. -/
theorem maingeIndex_tendsto_atTop {Γ : ℕ → ℝ} (hnd : ∀ N : ℕ, ∃ m ≥ N, Γ m < Γ (m + 1)) :
    Tendsto (maingeIndex Γ) atTop atTop := by
  classical
  obtain ⟨n₀, hne⟩ := exists_mainge_filter_nonempty hnd
  rw [tendsto_atTop_atTop]
  intro M
  obtain ⟨m, hmM, hm_lt⟩ := hnd (max M n₀)
  have hm_ge : n₀ ≤ m := (le_max_right M n₀).trans hmM
  refine ⟨m, fun n hn ↦ ?_⟩
  simp only [maingeIndex_def, hne n (hm_ge.trans hn), ↓reduceDIte]
  have hm_mem : m ∈ Finset.filter (fun k ↦ Γ k < Γ (k + 1)) (Finset.Iic n) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hn, hm_lt⟩
  exact (le_max_left M n₀).trans (hmM.trans (Finset.le_max' _ m hm_mem))

/-- Core inequality of Lemma 2.6 (`\label{Lemma2.6}`): for all sufficiently large `n`,
`Γ (maingeIndex Γ n) < Γ (maingeIndex Γ n + 1)` and `Γ n ≤ Γ (maingeIndex Γ n + 1)`. -/
theorem maingeIndex_bounds {Γ : ℕ → ℝ} (hnd : ∀ N : ℕ, ∃ m ≥ N, Γ m < Γ (m + 1)) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      Γ (maingeIndex Γ n) < Γ (maingeIndex Γ n + 1) ∧ Γ n ≤ Γ (maingeIndex Γ n + 1) := by
  classical
  obtain ⟨n₀, hne⟩ := exists_mainge_filter_nonempty hnd
  refine ⟨n₀, fun n hn ↦ ?_⟩
  have hmem := Finset.max'_mem _ (hne n hn)
  have hσ_eq : maingeIndex Γ n =
      (Finset.filter (fun k ↦ Γ k < Γ (k + 1)) (Finset.Iic n)).max' (hne n hn) := by
    simp only [maingeIndex_def, hne n hn, ↓reduceDIte]
  have hf := Finset.mem_filter.mp hmem
  have hσ_le : maingeIndex Γ n ≤ n := hσ_eq ▸ Finset.mem_Iic.mp hf.1
  have hσ_lt : Γ (maingeIndex Γ n) < Γ (maingeIndex Γ n + 1) := hσ_eq ▸ hf.2
  refine ⟨hσ_lt, ?_⟩
  have hdown : ∀ d : ℕ, maingeIndex Γ n + 1 + d ≤ n →
      Γ (maingeIndex Γ n + 1 + d) ≤ Γ (maingeIndex Γ n + 1) := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      have hk_gt : maingeIndex Γ n < maingeIndex Γ n + 1 + d := by omega
      have hk_not_lt : ¬ Γ (maingeIndex Γ n + 1 + d) < Γ (maingeIndex Γ n + 1 + d + 1) := by
        intro hlt
        have hmem_k : maingeIndex Γ n + 1 + d ∈
            Finset.filter (fun k ↦ Γ k < Γ (k + 1)) (Finset.Iic n) :=
          Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (by omega), hlt⟩
        have hle_max := Finset.le_max' _ _ hmem_k
        rw [← hσ_eq] at hle_max
        omega
      exact (not_lt.mp hk_not_lt).trans (ih (by omega))
  by_cases heq : maingeIndex Γ n = n
  · conv_lhs => rw [← heq]
    exact hσ_lt.le
  · have hlt : maingeIndex Γ n + 1 ≤ n := by omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hlt
    have h1 := hdown d (by omega)
    conv_lhs => rw [hd]
    exact h1

end SequenceLemmas

end Papers.arxiv_2109_09082
