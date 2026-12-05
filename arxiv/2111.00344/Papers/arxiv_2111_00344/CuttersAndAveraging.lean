module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdi Mirzapour, Andrzej Cegielski, Tommy
   Elfving, "Convergence and Semi-convergence of a class of constrained block iterative
   methods", arXiv:2111.00344, https://arxiv.org/abs/2111.00344. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.PositivePerturbation
public import PaperLib.Analysis.InnerProductSpace.SmallestSingularValue
public import PaperLib.Optimization.Convex.PolyhedralErrorBound
public import Papers.arxiv_2111_00344.Defs
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Cutters, Averaged Operators, Landweber Operators, and Polyhedral Regularity

Section 2 foundations for `arXiv:2111.00344` ("Convergence and Semi-convergence of a Class of
Constrained Block Iterative Methods", Mahdi Mirzapour, Andrzej Cegielski, Tommy Elfving), proved
under standard Lean axioms:

- Cutter, strongly quasi-nonexpansive (SQNE), weak-regularity, and linear-regularity calculus,
  including metric projections onto nonempty closed convex sets and Krasnosel'skii relaxations.
- General characterization and composition of averaged operators, yielding the `2 / (4 - λ)`
  averaging constant and weak convergence for `P_C ∘ T̂_λ`.
- SQNE fixed-point and modulus composition rules (`[C2013, Thm 2.1.26(ii), Cor 2.1.47]`).
- Landweber, linear Landweber, and preconditioned Landweber operators (`T_{A,b}`, `T̂`), including
  fixed-point characterizations and firm nonexpansiveness.
- Infinite-dimensional Hilbert Hoffman error bound via orthogonal projection onto the
  finite-dimensional subspace spanned by constraint normals and `ran(A_i^*)`, and uniform linear
  regularity of block-SFP operators in the polyhedral setting.

## Source correspondence

- `Final-black.tex:568-595`: `IsFirmlyNonexpansive.isCutter`,
  `IsCutter.isStronglyQuasiNonexpansive_one`, `IsCutter.isQuasiNonexpansive`,
  `IsWeaklyDemiclosedAtZero.krasnoselskiiAvg`, `IsLinearlyRegularOp.krasnoselskiiAvg`.
- `Final-black.tex:691-706`: `fixedPoints_landweberOp`, `isCutter_landweberOp`,
  `isWeaklyDemiclosedAtZero_landweberOp`.
- `Final-black.tex:741-752`: `IsCutter.isStronglyQuasiNonexpansive_krasnoselskiiAvg`,
  `fixedPoints_comp_of_isStronglyQuasiNonexpansive`, `isStronglyQuasiNonexpansive_comp`,
  `fixedPoints_blockSFPOp`, `isStronglyQuasiNonexpansive_blockSFPOp_of_mem_Icc`.
- `Final-black.tex:799-837`: `exists_isLinearlyRegularOp_linLandweberOp`,
  `exists_linearlyRegularFamily_hilbert_polyhedral`,
  `exists_linearlyRegularFamily_hilbert_polyhedral_inter`,
  `isLinearlyRegularOp_comp_krasnoselskiiAvg`,
  `exists_uniform_isLinearlyRegularOp_blockSFPOp`.
- `Final-black.tex:843-897`: `isFirmlyNonexpansive_linLandweberOp`,
  `fixedPoints_linLandweberOp`, `fixedPoints_linLandweberOp_eq_preimage`,
  `isFirmlyNonexpansive_precondLandweberOp`, `precondLandweberOp_apply_of_nonneg`,
  `fixedPoints_precondLandweberOp`, `IsFirmlyNonexpansive.isAveraged_comp_krasnoselskiiAvg`,
  `isAveraged_nearestPointProj_comp_krasnoselskiiAvg_precond`,
  `tendsto_toWeakSpace_iterate_proj_comp_precond`.
-/

public section

open Filter Set Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2111_00344

open MonotoneOperator

private theorem harmonic_sq_add_sq_le {p q A B : ℝ} (hp : 0 < p) (hq : 0 < q) :
    (p⁻¹ + q⁻¹)⁻¹ * (A + B) ^ 2 ≤ p * A ^ 2 + q * B ^ 2 := by
  have hpq : 0 < p + q := add_pos hp hq
  have hid : (p⁻¹ + q⁻¹)⁻¹ = p * q / (p + q) := by
    field_simp [hp.ne', hq.ne']
    ring
  rw [hid, div_mul_eq_mul_div, div_le_iff₀ hpq]
  have hsq : 0 ≤ (p * A - q * B) ^ 2 := sq_nonneg _
  nlinarith

/-- The metric projection onto a singleton `{b}` returns `b` at every point. -/
@[simp]
theorem nearestPointProj_singleton {H : Type*} [NormedAddCommGroup H] (b x : H) :
    Metric.nearestPointProj {b} x = b := by
  have hne : (Metric.metricProjSet ({b} : Set H) x).Nonempty := by
    rw [Metric.metricProjSet_singleton]
    exact ⟨b, rfl⟩
  exact Metric.nearestPointProj_mem hne

/-! ### Cutter, SQNE, Averaged, and Projection Calculus -/

section CutterAndProjectionCalculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Every cutter has a nonempty fixed-point set. -/
theorem IsCutter.nonempty_fixedPoints {T : H → H} (hT : IsCutter T) :
    (Function.fixedPoints T).Nonempty :=
  (isCutter_iff.mp hT).1

/-- Obtuse-angle inequality defining a cutter: `⟪x - T x, z - T x⟫_ℝ ≤ 0` for any
`z ∈ Function.fixedPoints T`. -/
theorem IsCutter.inner_sub_le_zero {T : H → H} (hT : IsCutter T) (x : H) {z : H}
    (hz : z ∈ Function.fixedPoints T) : ⟪x - T x, z - T x⟫_ℝ ≤ 0 :=
  (isCutter_iff.mp hT).2 x z hz

/-- Characterization of cutters as operators with a nonempty fixed-point set that are
`1`-strongly quasi-nonexpansive. -/
theorem isCutter_iff_isStronglyQuasiNonexpansive_one {T : H → H} :
    IsCutter T ↔ (Function.fixedPoints T).Nonempty ∧ IsStronglyQuasiNonexpansive 1 T := by
  rw [isCutter_iff, isStronglyQuasiNonexpansive_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun x z ↦ forall_congr' fun _ ↦ ?_
  have hsub : x - z = (x - T x) - (z - T x) := by abel
  have hexp : ‖x - z‖ ^ 2 = ‖x - T x‖ ^ 2 - 2 * ⟪x - T x, z - T x⟫_ℝ + ‖T x - z‖ ^ 2 := by
    rw [hsub, norm_sub_sq_real (x - T x) (z - T x), norm_sub_rev z (T x)]
  rw [hexp, one_mul]
  constructor <;> intro h <;> linarith

/-- Every cutter is `1`-strongly quasi-nonexpansive. -/
theorem IsCutter.isStronglyQuasiNonexpansive_one {T : H → H} (hT : IsCutter T) :
    IsStronglyQuasiNonexpansive 1 T :=
  (isCutter_iff_isStronglyQuasiNonexpansive_one.mp hT).2

/-- Every cutter is quasi-nonexpansive. -/
theorem IsCutter.isQuasiNonexpansive {T : H → H} (hT : IsCutter T) :
    IsQuasiNonexpansive T :=
  hT.isStronglyQuasiNonexpansive_one.isQuasiNonexpansive zero_le_one

/-- Every firmly nonexpansive operator with a fixed point is a cutter. -/
theorem IsFirmlyNonexpansive.isCutter {T : H → H} (hT : IsFirmlyNonexpansive T)
    (hfix : (Function.fixedPoints T).Nonempty) : IsCutter T :=
  isCutter_iff_isStronglyQuasiNonexpansive_one.mpr
    ⟨hfix, _root_.IsFirmlyNonexpansive.isStronglyQuasiNonexpansive_one hT⟩

/-- The `λ`-relaxation `krasnoselskiiAvg lam T` of a cutter `T` is `(2 - lam) / lam`-strongly
quasi-nonexpansive for `lam > 0`. -/
theorem IsCutter.isStronglyQuasiNonexpansive_krasnoselskiiAvg {T : H → H} (hT : IsCutter T)
    {lam : ℝ} (hlam : 0 < lam) :
    IsStronglyQuasiNonexpansive ((2 - lam) / lam) (krasnoselskiiAvg lam T) := by
  rw [isStronglyQuasiNonexpansive_iff]
  intro x z hz
  rw [fixedPoints_krasnoselskiiAvg hlam.ne' T] at hz
  have hzpt : Function.IsFixedPt T z := Function.mem_fixedPoints_iff.mp hz
  have hsq := norm_krasnoselskiiAvg_sub_fixedPt_sq lam x hzpt
  have h1 : ‖T x - z‖ ^ 2 + ‖x - T x‖ ^ 2 ≤ ‖x - z‖ ^ 2 := by
    have hsqne := hT.isStronglyQuasiNonexpansive_one
    rw [isStronglyQuasiNonexpansive_iff] at hsqne
    simpa only [one_mul] using hsqne x z hz
  have hres : x - krasnoselskiiAvg lam T x = lam • (x - T x) := by
    rw [← neg_sub (krasnoselskiiAvg lam T x) x, krasnoselskiiAvg_sub_self, ← smul_neg, neg_sub]
  have hres_sq :
      (2 - lam) / lam * ‖x - krasnoselskiiAvg lam T x‖ ^ 2 = lam * (2 - lam) * ‖x - T x‖ ^ 2 := by
    rw [hres, norm_smul, Real.norm_of_nonneg hlam.le, mul_pow]
    field_simp [hlam.ne']
  rw [hsq, hres_sq]
  have hmul : lam * ‖T x - z‖ ^ 2 ≤ lam * (‖x - z‖ ^ 2 - ‖x - T x‖ ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hlam.le
  nlinarith

/-- For `lam ∈ (0, 1]`, the `λ`-relaxation of a cutter is again a cutter. -/
theorem IsCutter.krasnoselskiiAvg {T : H → H} (hT : IsCutter T) {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam ≤ 1) : IsCutter (_root_.krasnoselskiiAvg lam T) := by
  refine isCutter_iff_isStronglyQuasiNonexpansive_one.mpr ⟨?_, ?_⟩
  · rw [_root_.fixedPoints_krasnoselskiiAvg hlam0.ne' T]
    exact hT.nonempty_fixedPoints
  · refine (hT.isStronglyQuasiNonexpansive_krasnoselskiiAvg hlam0).mono ?_
    rw [le_div_iff₀ hlam0]
    linarith

/-- For nonzero `lam`, the fixed-point set of `krasnoselskiiAvg lam T` equals that of `T`. -/
theorem IsCutter.fixedPoints_krasnoselskiiAvg {T : H → H} (_hT : IsCutter T) {lam : ℝ}
    (hlam : lam ≠ 0) :
    Function.fixedPoints (_root_.krasnoselskiiAvg lam T) = Function.fixedPoints T :=
  _root_.fixedPoints_krasnoselskiiAvg hlam T

/-- Weak demiclosedness at zero is preserved under nonzero Krasnosel'skii relaxation. -/
theorem IsWeaklyDemiclosedAtZero.krasnoselskiiAvg {T : H → H} (hT : IsWeaklyDemiclosedAtZero T)
    {lam : ℝ} (hlam : lam ≠ 0) : IsWeaklyDemiclosedAtZero (_root_.krasnoselskiiAvg lam T) := by
  rw [isWeaklyDemiclosedAtZero_iff] at hT ⊢
  intro x xStar hx hres
  rw [_root_.fixedPoints_krasnoselskiiAvg hlam T]
  have hscaled : Tendsto (fun k ↦ x k - T (x k)) atTop (𝓝 0) := by
    have hcongr :
        (fun k ↦ x k - T (x k)) =
          fun k ↦ lam⁻¹ • (x k - _root_.krasnoselskiiAvg lam T (x k)) := by
      ext k
      have hk : x k - _root_.krasnoselskiiAvg lam T (x k) = lam • (x k - T (x k)) := by
        rw [← neg_sub (_root_.krasnoselskiiAvg lam T (x k)) (x k), krasnoselskiiAvg_sub_self,
          ← smul_neg, neg_sub]
      rw [hk, smul_smul, inv_mul_cancel₀ hlam, one_smul]
    rw [hcongr]
    simpa using hres.const_smul lam⁻¹
  exact hT x xStar hx hscaled

/-- Linear regularity scales as `δ / lam` under `λ`-relaxation for `lam > 0`. -/
theorem IsLinearlyRegularOp.krasnoselskiiAvg {δ lam : ℝ} {T : H → H}
    (hT : IsLinearlyRegularOp δ T) (hlam : 0 < lam) :
    IsLinearlyRegularOp (δ / lam) (_root_.krasnoselskiiAvg lam T) := by
  obtain ⟨hδ, hne, hreg⟩ := isLinearlyRegularOp_iff.mp hT
  refine isLinearlyRegularOp_iff.mpr
    ⟨div_pos hδ hlam, _root_.fixedPoints_krasnoselskiiAvg hlam.ne' T ▸ hne, fun x ↦ ?_⟩
  rw [_root_.fixedPoints_krasnoselskiiAvg hlam.ne' T, krasnoselskiiAvg_sub_self, norm_smul,
    Real.norm_of_nonneg hlam.le, ← mul_assoc, div_mul_cancel₀ _ hlam.ne']
  exact hreg x

section HilbertProjectionProperties

variable [CompleteSpace H]

/-- The fixed-point set of `Metric.nearestPointProj S` for a nonempty closed convex set `S` is
`S`. -/
theorem fixedPoints_nearestPointProj {S : Set H} (hS_ne : S.Nonempty) (hS_closed : IsClosed S)
    (hS_conv : Convex ℝ S) :
    Function.fixedPoints (Metric.nearestPointProj S) = S := by
  ext x
  rw [Function.mem_fixedPoints_iff]
  constructor
  · intro hx
    rw [← hx]
    exact Metric.nearestPointProj_mem_of_isClosed_convex hS_ne hS_closed hS_conv x
  · intro hx
    have hle : dist x (Metric.nearestPointProj S x) ≤ dist x x :=
      Metric.dist_nearestPointProj_le ⟨x, Metric.self_mem_metricProjSet hx⟩ hx
    rw [dist_self] at hle
    exact (dist_eq_zero.mp (le_antisymm hle dist_nonneg)).symm

/-- Metric projection onto a nonempty closed convex set is a cutter. -/
theorem isCutter_nearestPointProj {S : Set H} (hS_ne : S.Nonempty) (hS_closed : IsClosed S)
    (hS_conv : Convex ℝ S) : IsCutter (Metric.nearestPointProj S) := by
  refine IsFirmlyNonexpansive.isCutter
    (Metric.isFirmlyNonexpansive_nearestPointProj hS_ne hS_closed hS_conv) ?_
  rw [fixedPoints_nearestPointProj hS_ne hS_closed hS_conv]
  exact hS_ne

/-- Metric projection onto a nonempty closed convex set is weakly demiclosed at zero. -/
theorem isWeaklyDemiclosedAtZero_nearestPointProj {S : Set H} (hS_ne : S.Nonempty)
    (hS_closed : IsClosed S) (hS_conv : Convex ℝ S) :
    IsWeaklyDemiclosedAtZero (Metric.nearestPointProj S) :=
  _root_.IsFirmlyNonexpansive.isWeaklyDemiclosedAtZero
    (Metric.isFirmlyNonexpansive_nearestPointProj hS_ne hS_closed hS_conv)

/-- Metric projection onto a nonempty closed convex set is `1`-linearly regular. -/
theorem isLinearlyRegularOp_one_nearestPointProj {S : Set H} (hS_ne : S.Nonempty)
    (hS_closed : IsClosed S) (hS_conv : Convex ℝ S) :
    IsLinearlyRegularOp 1 (Metric.nearestPointProj S) := by
  refine isLinearlyRegularOp_iff.mpr ⟨zero_lt_one, ?_, fun x ↦ ?_⟩
  · rw [fixedPoints_nearestPointProj hS_ne hS_closed hS_conv]
    exact hS_ne
  · rw [fixedPoints_nearestPointProj hS_ne hS_closed hS_conv, one_mul, norm_sub_rev,
      Metric.norm_sub_nearestPointProj_eq_infDist hS_ne hS_closed hS_conv x]

end HilbertProjectionProperties

/-! ### Averaged Operator Characterization and Composition -/

/-- An operator on a real inner product space is `α`-averaged if and only if `α ∈ (0, 1)` and
`‖T x - T y‖ ^ 2 + ((1 - α) / α) * ‖(x - T x) - (y - T y)‖ ^ 2 ≤ ‖x - y‖ ^ 2` for all
`x, y`. -/
theorem isAveraged_iff_norm_sub_sq_add_div_le {α : ℝ} {T : H → H} :
    IsAveraged α T ↔
      α ∈ Set.Ioo (0 : ℝ) 1 ∧
        ∀ x y : H,
          ‖T x - T y‖ ^ 2 + (1 - α) / α * ‖(x - T x) - (y - T y)‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
  constructor
  · intro hT
    exact ⟨hT.1, fun x y ↦ _root_.IsAveraged.norm_sub_sq_add_div_le hT x y⟩
  · rintro ⟨⟨hα0, hα1⟩, hle⟩
    rw [isAveraged_iff]
    refine ⟨⟨hα0, hα1⟩, fun x ↦ α⁻¹ • (T x - (1 - α) • x), ?_, fun x ↦ ?_⟩
    · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
      set N : H → H := fun z ↦ α⁻¹ • (T z - (1 - α) • z)
      have hdiff : N x - N y = α⁻¹ • ((T x - T y) - (1 - α) • (x - y)) := by
        dsimp only [N]
        module
      have hid : (T x - T y) - (1 - α) • (x - y) =
          (1 - (1 - α)) • (T x - T y) + (1 - α) • (-((x - T x) - (y - T y))) := by
        module
      have hsq : ‖(T x - T y) - (1 - α) • (x - y)‖ ^ 2 =
          α * ‖T x - T y‖ ^ 2 + (1 - α) * ‖(x - T x) - (y - T y)‖ ^ 2 -
            α * (1 - α) * ‖x - y‖ ^ 2 := by
        rw [hid, norm_one_sub_smul_add_smul_sq, sub_sub_cancel, norm_neg, sub_neg_eq_add]
        have hsum : (T x - T y) + ((x - T x) - (y - T y)) = x - y := by abel
        rw [hsum]
        ring
      have hmul : α * (‖T x - T y‖ ^ 2 + (1 - α) / α * ‖(x - T x) - (y - T y)‖ ^ 2) ≤
          α * ‖x - y‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (hle x y) hα0.le
      have hcoef : α * ((1 - α) / α) = 1 - α := mul_div_cancel₀ _ hα0.ne'
      rw [mul_add, ← mul_assoc, hcoef] at hmul
      have hnorm_sq : ‖(T x - T y) - (1 - α) • (x - y)‖ ^ 2 ≤ α ^ 2 * ‖x - y‖ ^ 2 := by
        nlinarith [hα0, hα1]
      rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hα0.le)]
      refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp ?_
      rw [mul_pow]
      calc α⁻¹ ^ 2 * ‖(T x - T y) - (1 - α) • (x - y)‖ ^ 2
          ≤ α⁻¹ ^ 2 * (α ^ 2 * ‖x - y‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hnorm_sq (sq_nonneg _)
        _ = ‖x - y‖ ^ 2 := by field_simp [hα0.ne']
    · rw [smul_smul, mul_inv_cancel₀ hα0.ne', one_smul]
      abel

/-- A `λ`-relaxation of a firmly nonexpansive operator is `(λ / 2)`-averaged for `λ ∈ (0, 2)`. -/
theorem IsFirmlyNonexpansive.isAveraged_krasnoselskiiAvg {T : H → H} (hT : IsFirmlyNonexpansive T)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam2 : lam < 2) :
    IsAveraged (lam / 2) (krasnoselskiiAvg lam T) := by
  rw [isAveraged_iff]
  refine ⟨⟨by linarith, by linarith⟩, fun x ↦ (2 : ℝ) • T x - x,
    isFirmlyNonexpansive_iff_lipschitzWith_two_smul_sub_id.mp hT, fun x ↦ ?_⟩
  rw [krasnoselskiiAvg_apply, smul_sub, smul_smul]
  have h1 : lam / 2 * 2 = lam := by ring
  rw [h1]
  module

/-- Composition of an `α`-averaged operator and a `β`-averaged operator is
`(α + β - 2 α β) / (1 - α β)`-averaged. -/
theorem IsAveraged.comp {α β : ℝ} {U T : H → H} (hU : IsAveraged α U) (hT : IsAveraged β T) :
    IsAveraged ((α + β - 2 * α * β) / (1 - α * β)) (U ∘ T) := by
  obtain ⟨⟨hα0, hα1⟩, hU_ineq⟩ := isAveraged_iff_norm_sub_sq_add_div_le.mp hU
  obtain ⟨⟨hβ0, hβ1⟩, hT_ineq⟩ := isAveraged_iff_norm_sub_sq_add_div_le.mp hT
  have h1mα : 0 < 1 - α := sub_pos.mpr hα1
  have h1mβ : 0 < 1 - β := sub_pos.mpr hβ1
  have hden : 0 < 1 - α * β := by nlinarith
  have hnum : 0 < α + β - 2 * α * β := by
    have : α + β - 2 * α * β = α * (1 - β) + β * (1 - α) := by ring
    rw [this]
    positivity
  have hdiff : 1 - (α + β - 2 * α * β) / (1 - α * β) = (1 - α) * (1 - β) / (1 - α * β) := by
    field_simp [hden.ne']
    ring
  have hγ_mem : (α + β - 2 * α * β) / (1 - α * β) ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨div_pos hnum hden, ?_⟩
    rw [div_lt_one hden]
    nlinarith
  refine isAveraged_iff_norm_sub_sq_add_div_le.mpr ⟨hγ_mem, fun x y ↦ ?_⟩
  have hcoef :
      (1 - (α + β - 2 * α * β) / (1 - α * β)) / ((α + β - 2 * α * β) / (1 - α * β)) =
        (((1 - α) / α)⁻¹ + ((1 - β) / β)⁻¹)⁻¹ := by
    rw [hdiff, div_div_div_cancel_right₀ hden.ne', inv_div, inv_div,
      div_add_div _ _ h1mα.ne' h1mβ.ne', inv_div, div_eq_div_iff hnum.ne' (by linarith)]
    ring
  rw [hcoef]
  set a : ℝ := ‖(x - T x) - (y - T y)‖
  set b : ℝ := ‖(T x - U (T x)) - (T y - U (T y))‖
  have htri : ‖(x - (U ∘ T) x) - (y - (U ∘ T) y)‖ ≤ b + a := by
    have hsplit : (x - (U ∘ T) x) - (y - (U ∘ T) y) =
        ((T x - U (T x)) - (T y - U (T y))) + ((x - T x) - (y - T y)) := by
      simp only [Function.comp_apply]
      abel
    rw [hsplit]
    exact norm_add_le _ _
  have hsq_tri : ‖(x - (U ∘ T) x) - (y - (U ∘ T) y)‖ ^ 2 ≤ (b + a) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hharm := harmonic_sq_add_sq_le (A := b) (B := a) (div_pos h1mα hα0) (div_pos h1mβ hβ0)
  have hstep1 := hU_ineq (T x) (T y)
  have hstep2 := hT_ineq x y
  have hpos_coef : 0 ≤ (((1 - α) / α)⁻¹ + ((1 - β) / β)⁻¹)⁻¹ := by positivity
  calc ‖(U ∘ T) x - (U ∘ T) y‖ ^ 2 +
        (((1 - α) / α)⁻¹ + ((1 - β) / β)⁻¹)⁻¹ * ‖(x - (U ∘ T) x) - (y - (U ∘ T) y)‖ ^ 2
      ≤ ‖U (T x) - U (T y)‖ ^ 2 +
          (((1 - α) / α)⁻¹ + ((1 - β) / β)⁻¹)⁻¹ * (b + a) ^ 2 :=
        add_le_add_right (mul_le_mul_of_nonneg_left hsq_tri hpos_coef) _
    _ ≤ ‖U (T x) - U (T y)‖ ^ 2 + ((1 - α) / α * b ^ 2 + (1 - β) / β * a ^ 2) :=
        add_le_add_right hharm _
    _ = (‖U (T x) - U (T y)‖ ^ 2 + (1 - α) / α * b ^ 2) + (1 - β) / β * a ^ 2 := by ring
    _ ≤ ‖T x - T y‖ ^ 2 + (1 - β) / β * a ^ 2 := add_le_add_left hstep1 _
    _ ≤ ‖x - y‖ ^ 2 := hstep2

/-- Composition of a firmly nonexpansive operator `P` with the `λ`-relaxation of a firmly
nonexpansive operator `T` is `2 / (4 - λ)`-averaged for `λ ∈ (0, 2)`. -/
theorem IsFirmlyNonexpansive.isAveraged_comp_krasnoselskiiAvg {P T : H → H}
    (hP : IsFirmlyNonexpansive P) (hT : IsFirmlyNonexpansive T) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam2 : lam < 2) :
    IsAveraged (2 / (4 - lam)) (P ∘ krasnoselskiiAvg lam T) := by
  have hP' : IsAveraged (1 / 2 : ℝ) P := isFirmlyNonexpansive_iff_isAveraged_one_half.mp hP
  have hT' : IsAveraged (lam / 2) (krasnoselskiiAvg lam T) :=
    IsFirmlyNonexpansive.isAveraged_krasnoselskiiAvg hT hlam0 hlam2
  have hcomp := IsAveraged.comp hP' hT'
  have heq : ((1 / 2 : ℝ) + lam / 2 - 2 * (1 / 2) * (lam / 2)) / (1 - 1 / 2 * (lam / 2)) =
      2 / (4 - lam) := by
    have h1 : 1 - 1 / 2 * (lam / 2) ≠ 0 := by linarith
    have h4 : (4 - lam : ℝ) ≠ 0 := by linarith
    rw [div_eq_div_iff h1 h4]
    ring
  rwa [heq] at hcomp

/-- Picard iterates of an `α`-averaged operator in a Hilbert space converge weakly to a unique
fixed point whenever the fixed-point set is nonempty. -/
theorem IsAveraged.existsUnique_tendsto_toWeakSpace_iterate [CompleteSpace H] {α : ℝ}
    {V : H → H} (hV : IsAveraged α V) (hfix : (Function.fixedPoints V).Nonempty) (x₀ : H) :
    ∃! xStar : H, xStar ∈ Function.fixedPoints V ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (V^[k] x₀)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  have hβ_pos : 0 < (1 - α) / α := div_pos (sub_pos.mpr hV.1.2) hV.1.1
  have hγ : ∀ _ : ℕ, 0 ≤ (1 : ℝ) ∧ (1 : ℝ) ≤ 1 + (1 - α) / α := fun _ ↦
    ⟨zero_le_one, le_add_of_nonneg_right hβ_pos.le⟩
  have hc : ∃ c > 0, ∀ _ : ℕ, c ≤ (1 : ℝ) * (1 - 1 + (1 - α) / α) :=
    ⟨(1 - α) / α, hβ_pos, fun _ ↦ by ring_nf; exact le_rfl⟩
  have hres :=
    existsUnique_tendsto_toWeakSpace_krasnoselskiiMann_of_isStronglyQuasiNonexpansive
      (_root_.IsAveraged.isStronglyQuasiNonexpansive hV) hfix
      (_root_.IsAveraged.isWeaklyDemiclosedAtZero hV) hγ hc x₀
  have hiter : (fun k ↦ krasnoselskiiMann V (fun _ ↦ 1) x₀ k) = fun k ↦ V^[k] x₀ := by
    ext k
    induction k with
    | zero => simp [krasnoselskiiMann_zero]
    | succ k ih =>
      rw [krasnoselskiiMann_succ, Function.iterate_succ_apply', ih, sub_self, zero_smul,
        one_smul, zero_add]
  simpa only [hiter] using hres

end CutterAndProjectionCalculus

/-! ### SQNE Composition -/

section SQNEComposition

variable {H : Type*} [NormedAddCommGroup H]

/-- The fixed-point set of a composition of two `α`/`β`-strongly quasi-nonexpansive operators
(`α, β > 0`) with a common fixed point equals the intersection of their fixed-point sets. -/
theorem fixedPoints_comp_of_isStronglyQuasiNonexpansive {α β : ℝ} {U T : H → H}
    (hα : 0 < α) (hβ : 0 < β) (hU : IsStronglyQuasiNonexpansive β U)
    (hT : IsStronglyQuasiNonexpansive α T)
    (hne : (Function.fixedPoints U ∩ Function.fixedPoints T).Nonempty) :
    Function.fixedPoints (U ∘ T) = Function.fixedPoints U ∩ Function.fixedPoints T := by
  rw [isStronglyQuasiNonexpansive_iff] at hU hT
  ext x
  simp only [Function.mem_fixedPoints_iff, Function.comp_apply, Set.mem_inter_iff]
  constructor
  · intro hx
    obtain ⟨z, hzU, hzT⟩ := hne
    have h1 := hT x z hzT
    have h2 := hU (T x) z hzU
    rw [hx, norm_sub_rev (T x) x] at h2
    have hsum : (α + β) * ‖x - T x‖ ^ 2 ≤ 0 := by linarith
    have hle0 : ‖x - T x‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hsum (add_pos hα hβ)
    have h0 : ‖x - T x‖ = 0 := by nlinarith [norm_nonneg (x - T x)]
    have hTx : T x = x := (sub_eq_zero.mp (norm_eq_zero.mp h0)).symm
    exact ⟨by simpa only [hTx] using hx, hTx⟩
  · rintro ⟨hUx, hTx⟩
    rw [hTx, hUx]

/-- The composition `U ∘ T` of a `β`-SQNE operator `U` and an `α`-SQNE operator `T` (`α, β > 0`)
with a common fixed point is `(α⁻¹ + β⁻¹)⁻¹`-strongly quasi-nonexpansive. -/
theorem isStronglyQuasiNonexpansive_comp {α β : ℝ} {U T : H → H}
    (hα : 0 < α) (hβ : 0 < β) (hU : IsStronglyQuasiNonexpansive β U)
    (hT : IsStronglyQuasiNonexpansive α T)
    (hne : (Function.fixedPoints U ∩ Function.fixedPoints T).Nonempty) :
    IsStronglyQuasiNonexpansive (α⁻¹ + β⁻¹)⁻¹ (U ∘ T) := by
  rw [isStronglyQuasiNonexpansive_iff]
  intro x z hz
  rw [fixedPoints_comp_of_isStronglyQuasiNonexpansive hα hβ hU hT hne] at hz
  rw [isStronglyQuasiNonexpansive_iff] at hU hT
  have h1 := hT x z hz.2
  have h2 := hU (T x) z hz.1
  have htri : ‖x - (U ∘ T) x‖ ≤ ‖x - T x‖ + ‖T x - U (T x)‖ := by
    have hsplit : x - (U ∘ T) x = (x - T x) + (T x - U (T x)) := by
      simp only [Function.comp_apply]
      abel
    rw [hsplit]
    exact norm_add_le _ _
  have hsq : ‖x - (U ∘ T) x‖ ^ 2 ≤ (‖x - T x‖ + ‖T x - U (T x)‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hharm := harmonic_sq_add_sq_le (A := ‖x - T x‖) (B := ‖T x - U (T x)‖) hα hβ
  have hle : (α⁻¹ + β⁻¹)⁻¹ * ‖x - (U ∘ T) x‖ ^ 2 ≤ α * ‖x - T x‖ ^ 2 + β * ‖T x - U (T x)‖ ^ 2 :=
    (mul_le_mul_of_nonneg_left hsq (by positivity)).trans hharm
  simp only [Function.comp_apply] at hle ⊢
  linarith

end SQNEComposition

/-! ### Landweber, Linear Landweber, and Preconditioned Landweber Operators -/

section LandweberOperators

variable {H H₀ H₁ H₂ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- The fixed-point set of `landweberOp S A` equals `A ⁻¹' Function.fixedPoints S` whenever
`S` is a cutter, `A ≠ 0`, and `A ⁻¹' Function.fixedPoints S` is nonempty. -/
theorem fixedPoints_landweberOp {S : H₀ → H₀} {A : H →L[ℝ] H₀} (hS : IsCutter S)
    (hA : A ≠ 0) (hne : (A ⁻¹' Function.fixedPoints S).Nonempty) :
    Function.fixedPoints (landweberOp S A) = A ⁻¹' Function.fixedPoints S := by
  ext x
  rw [Function.mem_fixedPoints_iff, Set.mem_preimage, Function.mem_fixedPoints_iff]
  rw [landweberOp_apply, add_eq_left]
  have hc_ne : (‖A‖ ^ 2)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr hA))
  rw [smul_eq_zero, or_iff_right hc_ne]
  constructor
  · intro hadj
    obtain ⟨z, hz⟩ := hne
    have hinner : ⟪A.adjoint (S (A x) - A x), x - z⟫_ℝ = 0 := by rw [hadj, inner_zero_left]
    rw [ContinuousLinearMap.adjoint_inner_left, map_sub] at hinner
    have hsplit : A x - A z = (A x - S (A x)) - (A z - S (A x)) := by abel
    have hexp : ⟪S (A x) - A x, A x - A z⟫_ℝ =
        -‖A x - S (A x)‖ ^ 2 + ⟪A x - S (A x), A z - S (A x)⟫_ℝ := by
      rw [hsplit, show S (A x) - A x = -(A x - S (A x)) by abel, inner_neg_left, inner_sub_right,
        real_inner_self_eq_norm_sq]
      ring
    have hcut : ⟪A x - S (A x), A z - S (A x)⟫_ℝ ≤ 0 := hS.inner_sub_le_zero (A x) hz
    have hnorm0 : ‖A x - S (A x)‖ = 0 := by nlinarith [norm_nonneg (A x - S (A x))]
    exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm0)).symm
  · intro hS_eq
    rw [hS_eq, sub_self, map_zero]

/-- The Landweber operator `landweberOp S A` is a cutter whenever `S` is a cutter, `A ≠ 0`, and
`A ⁻¹' Function.fixedPoints S` is nonempty. -/
theorem isCutter_landweberOp {S : H₀ → H₀} {A : H →L[ℝ] H₀} (hS : IsCutter S)
    (hA : A ≠ 0) (hne : (A ⁻¹' Function.fixedPoints S).Nonempty) :
    IsCutter (landweberOp S A) := by
  have hfix : Function.fixedPoints (landweberOp S A) = A ⁻¹' Function.fixedPoints S :=
    fixedPoints_landweberOp hS hA hne
  refine isCutter_iff.mpr ⟨hfix ▸ hne, fun x z hz ↦ ?_⟩
  rw [hfix] at hz
  have hres : x - landweberOp S A x = (‖A‖ ^ 2)⁻¹ • A.adjoint (A x - S (A x)) := by
    rw [landweberOp_apply, show S (A x) - A x = -(A x - S (A x)) by abel, map_neg, smul_neg]
    abel
  have hstep1 : ‖x - landweberOp S A x‖ ^ 2 ≤ (‖A‖ ^ 2)⁻¹ * ‖A x - S (A x)‖ ^ 2 := by
    rw [hres, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _)), mul_pow]
    have hadj : ‖A.adjoint (A x - S (A x))‖ ≤ ‖A‖ * ‖A x - S (A x)‖ := by
      simpa only [ContinuousLinearMap.adjoint.norm_map] using A.adjoint.le_opNorm (A x - S (A x))
    have hadj_sq : ‖A.adjoint (A x - S (A x))‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖A x - S (A x)‖ ^ 2 := by
      calc ‖A.adjoint (A x - S (A x))‖ ^ 2
          ≤ (‖A‖ * ‖A x - S (A x)‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hadj 2
        _ = ‖A‖ ^ 2 * ‖A x - S (A x)‖ ^ 2 := mul_pow _ _ 2
    have hnormA : ‖A‖ ≠ 0 := norm_ne_zero_iff.mpr hA
    calc ((‖A‖ ^ 2)⁻¹) ^ 2 * ‖A.adjoint (A x - S (A x))‖ ^ 2
        ≤ ((‖A‖ ^ 2)⁻¹) ^ 2 * (‖A‖ ^ 2 * ‖A x - S (A x)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hadj_sq (sq_nonneg _)
      _ = (‖A‖ ^ 2)⁻¹ * ‖A x - S (A x)‖ ^ 2 := by field_simp [hnormA]
  have hcut : ⟪A x - S (A x), A z - S (A x)⟫_ℝ ≤ 0 := hS.inner_sub_le_zero (A x) hz
  have hinner_xz : (‖A‖ ^ 2)⁻¹ * ‖A x - S (A x)‖ ^ 2 ≤ ⟪x - landweberOp S A x, x - z⟫_ℝ := by
    rw [hres, real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left, map_sub]
    have hsplit : A x - A z = (A x - S (A x)) - (A z - S (A x)) := by abel
    rw [hsplit, inner_sub_right, real_inner_self_eq_norm_sq]
    exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr (sq_nonneg _))
  have hz_split : z - landweberOp S A x = (x - landweberOp S A x) - (x - z) := by abel
  rw [hz_split, inner_sub_right, real_inner_self_eq_norm_sq]
  linarith

/-- Weak demiclosedness at zero transfers from a cutter `S` to `landweberOp S A` whenever `A ≠ 0`
and `A ⁻¹' Function.fixedPoints S` is nonempty. -/
theorem isWeaklyDemiclosedAtZero_landweberOp {S : H₀ → H₀} {A : H →L[ℝ] H₀}
    (hS : IsCutter S) (hS_demi : IsWeaklyDemiclosedAtZero S)
    (hA : A ≠ 0) (hne : (A ⁻¹' Function.fixedPoints S).Nonempty) :
    IsWeaklyDemiclosedAtZero (landweberOp S A) := by
  rw [isWeaklyDemiclosedAtZero_iff] at hS_demi ⊢
  intro x xStar hx hres
  rw [fixedPoints_landweberOp hS hA hne]
  obtain ⟨z, hz⟩ := hne
  obtain ⟨C, hC⟩ :=
    isBounded_iff_forall_norm_le.mp (Filter.Tendsto.isBounded_range_of_toWeakSpace hx)
  let M : ℝ := max 0 C + ‖z‖
  have hbound : ∀ k : ℕ, ‖x k - z‖ ≤ M := fun k ↦ by
    calc ‖x k - z‖ ≤ ‖x k‖ + ‖z‖ := norm_sub_le (x k) z
      _ ≤ C + ‖z‖ := add_le_add_left (hC (x k) (Set.mem_range_self k)) _
      _ ≤ M := add_le_add_left (le_max_right 0 C) _
  have hc_pos : 0 < (‖A‖ ^ 2)⁻¹ := inv_pos.mpr (pow_pos (norm_pos_iff.mpr hA) 2)
  have hineq : ∀ k : ℕ,
      (‖A‖ ^ 2)⁻¹ * ‖A (x k) - S (A (x k))‖ ^ 2 ≤ ‖x k - landweberOp S A (x k)‖ * M := by
    intro k
    have hdiff :
        x k - landweberOp S A (x k) = (‖A‖ ^ 2)⁻¹ • A.adjoint (A (x k) - S (A (x k))) := by
      rw [landweberOp_apply, show S (A (x k)) - A (x k) = -(A (x k) - S (A (x k))) by abel,
        map_neg, smul_neg]
      abel
    have hcut : ⟪A (x k) - S (A (x k)), A z - S (A (x k))⟫_ℝ ≤ 0 :=
      hS.inner_sub_le_zero (A (x k)) hz
    have h1 : (‖A‖ ^ 2)⁻¹ * ‖A (x k) - S (A (x k))‖ ^ 2 ≤
        ⟪x k - landweberOp S A (x k), x k - z⟫_ℝ := by
      rw [hdiff, real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left, map_sub]
      have hsplit : A (x k) - A z = (A (x k) - S (A (x k))) - (A z - S (A (x k))) := by abel
      rw [hsplit, inner_sub_right, real_inner_self_eq_norm_sq]
      exact mul_le_mul_of_nonneg_left (by linarith) hc_pos.le
    exact h1.trans ((real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hbound k) (norm_nonneg _)))
  have hnorm_res : Tendsto (fun k ↦ ‖x k - landweberOp S A (x k)‖ * M) atTop (𝓝 0) := by
    simpa using hres.norm.mul_const M
  have hsq_lim : Tendsto (fun k ↦ (‖A‖ ^ 2)⁻¹ * ‖A (x k) - S (A (x k))‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ by positivity) hineq hnorm_res
  have hnorm_lim : Tendsto (fun k ↦ ‖A (x k) - S (A (x k))‖) atTop (𝓝 0) := by
    have hA2 : ‖A‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hA)
    have hsq0 : Tendsto (fun k ↦ ‖A (x k) - S (A (x k))‖ ^ 2) atTop (𝓝 0) := by
      have hcongr :
          (fun k ↦ ‖A (x k) - S (A (x k))‖ ^ 2) =
            fun k ↦ ‖A‖ ^ 2 * ((‖A‖ ^ 2)⁻¹ * ‖A (x k) - S (A (x k))‖ ^ 2) := by
        ext k
        rw [← mul_assoc, mul_inv_cancel₀ hA2, one_mul]
      rw [hcongr]
      simpa only [mul_zero] using hsq_lim.const_mul (‖A‖ ^ 2)
    simpa using hsq0.sqrt
  have hAx_weak :
      Tendsto (fun k ↦ toWeakSpace ℝ H₀ (A (x k))) atTop (𝓝 (toWeakSpace ℝ H₀ (A xStar))) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hx ⊢
    intro f
    simpa only [ContinuousLinearMap.comp_apply] using hx (f.comp A)
  exact hS_demi (fun k ↦ A (x k)) (A xStar) hAx_weak
    (tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_lim)

/-- `landweberOp` instantiated with singleton projection `Metric.nearestPointProj {b}` equals
`linLandweberOp A b`. -/
theorem landweberOp_nearestPointProj_singleton (A : H₁ →L[ℝ] H₂) (b : H₂) :
    landweberOp (Metric.nearestPointProj {b}) A = linLandweberOp A b := by
  ext x
  simp [landweberOp_apply, linLandweberOp_apply]

/-- The linear Landweber operator `linLandweberOp A b` is firmly nonexpansive for every bounded
linear operator `A` and right-hand side `b`. -/
theorem isFirmlyNonexpansive_linLandweberOp (A : H₁ →L[ℝ] H₂) (b : H₂) :
    IsFirmlyNonexpansive (linLandweberOp A b) := by
  rw [isFirmlyNonexpansive_iff]
  intro x y
  by_cases hA : A = 0
  · simp [hA]
  · set w : H₁ := (‖A‖ ^ 2)⁻¹ • A.adjoint (A (x - y))
    have h1 : linLandweberOp A b x - linLandweberOp A b y = (x - y) - w := by
      simp only [linLandweberOp_apply, w, map_sub, smul_sub]
      abel
    have h2 : (x - linLandweberOp A b x) - (y - linLandweberOp A b y) = w := by
      simp only [linLandweberOp_apply, w, map_sub, smul_sub]
      abel
    have hinner : ⟪x - y, w⟫_ℝ = (‖A‖ ^ 2)⁻¹ * ‖A (x - y)‖ ^ 2 := by
      rw [real_inner_smul_right, ContinuousLinearMap.adjoint_inner_right,
        real_inner_self_eq_norm_sq]
    have hw_sq : ‖w‖ ^ 2 ≤ (‖A‖ ^ 2)⁻¹ * ‖A (x - y)‖ ^ 2 := by
      have hadj : ‖A.adjoint (A (x - y))‖ ≤ ‖A‖ * ‖A (x - y)‖ := by
        simpa only [ContinuousLinearMap.adjoint.norm_map] using A.adjoint.le_opNorm (A (x - y))
      have hnormA : ‖A‖ ≠ 0 := norm_ne_zero_iff.mpr hA
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _)), mul_pow]
      calc ((‖A‖ ^ 2)⁻¹) ^ 2 * ‖A.adjoint (A (x - y))‖ ^ 2
          ≤ ((‖A‖ ^ 2)⁻¹) ^ 2 * (‖A‖ * ‖A (x - y)‖) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hadj 2) (sq_nonneg _)
        _ = (‖A‖ ^ 2)⁻¹ * ‖A (x - y)‖ ^ 2 := by field_simp [hnormA]
    rw [h1, h2, norm_sub_sq_real]
    linarith

/-- Fixed points of `linLandweberOp A b` are the least-squares normal-equation solutions
`A^* (b - A x) = 0` when `A ≠ 0`. -/
theorem fixedPoints_linLandweberOp {A : H₁ →L[ℝ] H₂} (hA : A ≠ 0) (b : H₂) :
    Function.fixedPoints (linLandweberOp A b) = {x : H₁ | A.adjoint (b - A x) = 0} := by
  ext x
  have hc_ne : (‖A‖ ^ 2)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr hA))
  rw [Function.mem_fixedPoints_iff]
  rw [linLandweberOp_apply, add_eq_left, smul_eq_zero, or_iff_right hc_ne]
  rfl

/-- When `A ⁻¹' {b}` is nonempty and `A ≠ 0`, the fixed-point set of `linLandweberOp A b` equals
`A ⁻¹' {b}`. -/
theorem fixedPoints_linLandweberOp_eq_preimage {A : H₁ →L[ℝ] H₂} (hA : A ≠ 0) {b : H₂}
    (hne : (A ⁻¹' {b}).Nonempty) :
    Function.fixedPoints (linLandweberOp A b) = A ⁻¹' {b} := by
  have hfix : Function.fixedPoints (Metric.nearestPointProj ({b} : Set H₂)) = {b} :=
    fixedPoints_nearestPointProj (Set.singleton_nonempty b) isClosed_singleton
      (convex_singleton b)
  have hS : IsCutter (Metric.nearestPointProj ({b} : Set H₂)) :=
    isCutter_nearestPointProj (Set.singleton_nonempty b) isClosed_singleton (convex_singleton b)
  rw [← landweberOp_nearestPointProj_singleton A b,
    fixedPoints_landweberOp hS hA (by simpa only [hfix] using hne), hfix]

/-- The preconditioned Landweber operator `precondLandweberOp M N A b` is firmly nonexpansive. -/
theorem isFirmlyNonexpansive_precondLandweberOp (M : H₂ →L[ℝ] H₂) (N : H₁ →L[ℝ] H₁)
    (A : H₁ →L[ℝ] H₂) (b : H₂) :
    IsFirmlyNonexpansive (precondLandweberOp M N A b) := by
  rw [show precondLandweberOp M N A b =
      linLandweberOp ((CFC.sqrt M).comp (A.comp (CFC.sqrt N))) (CFC.sqrt M b) from
      funext (precondLandweberOp_apply M N A b)]
  exact isFirmlyNonexpansive_linLandweberOp _ _

/-- Explicit evaluation formula for `precondLandweberOp M N A b` when `0 ≤ M`. -/
theorem precondLandweberOp_apply_of_nonneg {M : H₂ →L[ℝ] H₂} (hM : 0 ≤ M)
    (N : H₁ →L[ℝ] H₁) (A : H₁ →L[ℝ] H₂) (b : H₂) (x : H₁) :
    precondLandweberOp M N A b x =
      x + (‖(CFC.sqrt M).comp (A.comp (CFC.sqrt N))‖ ^ 2)⁻¹ •
        CFC.sqrt N (A.adjoint (M (b - A (CFC.sqrt N x)))) := by
  rw [precondLandweberOp_apply, linLandweberOp_apply, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_cfcSqrt,
    ContinuousLinearMap.adjoint_cfcSqrt, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ← map_sub (CFC.sqrt M),
    ← ContinuousLinearMap.comp_apply (CFC.sqrt M) (CFC.sqrt M),
    ContinuousLinearMap.cfcSqrt_comp_cfcSqrt hM]

/-- Fixed-point characterization for the preconditioned Landweber operator with strictly positive
preconditioners `M` and `N` and `A ≠ 0`. -/
theorem fixedPoints_precondLandweberOp {M : H₂ →L[ℝ] H₂} {N : H₁ →L[ℝ] H₁} {A : H₁ →L[ℝ] H₂}
    (hM : IsStrictlyPositive M) (hN : IsStrictlyPositive N) (hA : A ≠ 0) (b : H₂) :
    Function.fixedPoints (precondLandweberOp M N A b) =
      {x : H₁ | CFC.sqrt N (A.adjoint (M (b - A (CFC.sqrt N x)))) = 0} := by
  have hAtilde : (CFC.sqrt M).comp (A.comp (CFC.sqrt N)) ≠ 0 := by
    intro h0
    apply hA
    ext x
    have h1 := DFunLike.congr_fun h0 (ContinuousLinearMap.invSqrt N x)
    simp only [ContinuousLinearMap.comp_apply, zero_apply,
      ContinuousLinearMap.cfcSqrt_apply_invSqrt hN] at h1
    have h2 := congrArg (ContinuousLinearMap.invSqrt M) h1
    simpa only [ContinuousLinearMap.invSqrt_apply_cfcSqrt hM, map_zero, zero_apply] using h2
  ext x
  rw [Function.mem_fixedPoints_iff]
  have hc_ne : (‖(CFC.sqrt M).comp (A.comp (CFC.sqrt N))‖ ^ 2)⁻¹ ≠ 0 :=
    inv_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr hAtilde))
  rw [precondLandweberOp_apply_of_nonneg hM.nonneg, add_eq_left, smul_eq_zero, or_iff_right hc_ne]
  rfl

/-- The projected relaxed preconditioned Landweber operator
`P_C ∘ krasnoselskiiAvg lam (precondLandweberOp M N A b)` is `(2 / (4 - lam))`-averaged for
`lam ∈ (0, 2)`. -/
theorem isAveraged_nearestPointProj_comp_krasnoselskiiAvg_precond {C : Set H₁}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    (M : H₂ →L[ℝ] H₂) (N : H₁ →L[ℝ] H₁) (A : H₁ →L[ℝ] H₂) (b : H₂)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam2 : lam < 2) :
    IsAveraged (2 / (4 - lam))
      (Metric.nearestPointProj C ∘ krasnoselskiiAvg lam (precondLandweberOp M N A b)) :=
  IsFirmlyNonexpansive.isAveraged_comp_krasnoselskiiAvg
    (Metric.isFirmlyNonexpansive_nearestPointProj hC_ne hC_closed hC_conv)
    (isFirmlyNonexpansive_precondLandweberOp M N A b) hlam0 hlam2

/-- Weak convergence of the Picard iterates generated by
`P_C ∘ krasnoselskiiAvg lam (precondLandweberOp M N A b)` when its fixed-point set is nonempty. -/
theorem tendsto_toWeakSpace_iterate_proj_comp_precond {C : Set H₁}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    (M : H₂ →L[ℝ] H₂) (N : H₁ →L[ℝ] H₁) (A : H₁ →L[ℝ] H₂) (b : H₂)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam2 : lam < 2)
    (hfix : (Function.fixedPoints
      (Metric.nearestPointProj C ∘ krasnoselskiiAvg lam (precondLandweberOp M N A b))).Nonempty)
    (x₀ : H₁) :
    ∃! xStar : H₁,
      xStar ∈ Function.fixedPoints
        (Metric.nearestPointProj C ∘ krasnoselskiiAvg lam (precondLandweberOp M N A b)) ∧
        Tendsto (fun k ↦ toWeakSpace ℝ H₁
          ((Metric.nearestPointProj C ∘ krasnoselskiiAvg lam (precondLandweberOp M N A b))^[k]
            x₀))
          atTop (𝓝 (toWeakSpace ℝ H₁ xStar)) :=
  IsAveraged.existsUnique_tendsto_toWeakSpace_iterate
    (isAveraged_nearestPointProj_comp_krasnoselskiiAvg_precond hC_ne hC_closed hC_conv M N A b
      hlam0 hlam2) hfix x₀

end LandweberOperators

/-! ### Block-SFP SQNE Properties -/

section BlockSFPProperties

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Fixed-point set of a single block-SFP operator `blockSFPOp S U A lam mu i` for
`lam, mu ∈ (0, 2)`. -/
theorem fixedPoints_blockSFPOp {ι : Type*} {H₀ : ι → Type*}
    [∀ i, NormedAddCommGroup (H₀ i)] [∀ i, InnerProductSpace ℝ (H₀ i)]
    [∀ i, CompleteSpace (H₀ i)]
    {S : ∀ i, H₀ i → H₀ i} {U : ι → H → H} {A : ∀ i, H →L[ℝ] H₀ i}
    (hS : ∀ i, IsCutter (S i)) (hU : ∀ i, IsCutter (U i)) (hA : ∀ i, A i ≠ 0)
    (hne : ∀ i, (Function.fixedPoints (U i) ∩ A i ⁻¹' Function.fixedPoints (S i)).Nonempty)
    {lam mu : ℝ} (hlam0 : 0 < lam) (hlam2 : lam < 2) (hmu0 : 0 < mu) (hmu2 : mu < 2) (i : ι) :
    Function.fixedPoints (blockSFPOp S U A lam mu i) =
      Function.fixedPoints (U i) ∩ A i ⁻¹' Function.fixedPoints (S i) := by
  have hTi_cutter : IsCutter (landweberOp (S i) (A i)) :=
    isCutter_landweberOp (hS i) (hA i) ⟨(hne i).some, (hne i).some_mem.2⟩
  have hTi_lam_fix :
      Function.fixedPoints (krasnoselskiiAvg lam (landweberOp (S i) (A i))) =
        A i ⁻¹' Function.fixedPoints (S i) := by
    rw [fixedPoints_krasnoselskiiAvg hlam0.ne',
      fixedPoints_landweberOp (hS i) (hA i) ⟨(hne i).some, (hne i).some_mem.2⟩]
  have hUi_mu_fix :
      Function.fixedPoints (krasnoselskiiAvg mu (U i)) = Function.fixedPoints (U i) :=
    fixedPoints_krasnoselskiiAvg hmu0.ne' (U i)
  have hne_rel :
      (Function.fixedPoints (krasnoselskiiAvg mu (U i)) ∩
        Function.fixedPoints (krasnoselskiiAvg lam (landweberOp (S i) (A i)))).Nonempty := by
    simpa only [hUi_mu_fix, hTi_lam_fix] using hne i
  rw [blockSFPOp_def,
    fixedPoints_comp_of_isStronglyQuasiNonexpansive
      (div_pos (sub_pos.mpr hlam2) hlam0) (div_pos (sub_pos.mpr hmu2) hmu0)
      ((hU i).isStronglyQuasiNonexpansive_krasnoselskiiAvg hmu0)
      (hTi_cutter.isStronglyQuasiNonexpansive_krasnoselskiiAvg hlam0) hne_rel,
    hUi_mu_fix, hTi_lam_fix]

/-- Strong quasi-nonexpansiveness of a single block-SFP operator `blockSFPOp S U A lam mu i` for
`lam, mu ∈ (0, 2)`. -/
theorem isStronglyQuasiNonexpansive_blockSFPOp {ι : Type*} {H₀ : ι → Type*}
    [∀ i, NormedAddCommGroup (H₀ i)] [∀ i, InnerProductSpace ℝ (H₀ i)]
    [∀ i, CompleteSpace (H₀ i)]
    {S : ∀ i, H₀ i → H₀ i} {U : ι → H → H} {A : ∀ i, H →L[ℝ] H₀ i}
    (hS : ∀ i, IsCutter (S i)) (hU : ∀ i, IsCutter (U i)) (hA : ∀ i, A i ≠ 0)
    (hne : ∀ i, (Function.fixedPoints (U i) ∩ A i ⁻¹' Function.fixedPoints (S i)).Nonempty)
    {lam mu : ℝ} (hlam0 : 0 < lam) (hlam2 : lam < 2) (hmu0 : 0 < mu) (hmu2 : mu < 2) (i : ι) :
    IsStronglyQuasiNonexpansive
      ((((2 - lam) / lam)⁻¹ + ((2 - mu) / mu)⁻¹)⁻¹) (blockSFPOp S U A lam mu i) := by
  have hTi_cutter : IsCutter (landweberOp (S i) (A i)) :=
    isCutter_landweberOp (hS i) (hA i) ⟨(hne i).some, (hne i).some_mem.2⟩
  have hTi_lam_fix :
      Function.fixedPoints (krasnoselskiiAvg lam (landweberOp (S i) (A i))) =
        A i ⁻¹' Function.fixedPoints (S i) := by
    rw [fixedPoints_krasnoselskiiAvg hlam0.ne',
      fixedPoints_landweberOp (hS i) (hA i) ⟨(hne i).some, (hne i).some_mem.2⟩]
  have hUi_mu_fix :
      Function.fixedPoints (krasnoselskiiAvg mu (U i)) = Function.fixedPoints (U i) :=
    fixedPoints_krasnoselskiiAvg hmu0.ne' (U i)
  have hne_rel :
      (Function.fixedPoints (krasnoselskiiAvg mu (U i)) ∩
        Function.fixedPoints (krasnoselskiiAvg lam (landweberOp (S i) (A i)))).Nonempty := by
    simpa only [hUi_mu_fix, hTi_lam_fix] using hne i
  rw [blockSFPOp_def]
  exact isStronglyQuasiNonexpansive_comp
    (div_pos (sub_pos.mpr hlam2) hlam0) (div_pos (sub_pos.mpr hmu2) hmu0)
    ((hU i).isStronglyQuasiNonexpansive_krasnoselskiiAvg hmu0)
    (hTi_cutter.isStronglyQuasiNonexpansive_krasnoselskiiAvg hlam0) hne_rel

/-- Uniform strong quasi-nonexpansiveness constant `ε / (4 - 2 * ε)` for `blockSFPOp` whenever
`lam, mu ∈ [ε, 2 - ε]` with `0 < ε < 1`. -/
theorem isStronglyQuasiNonexpansive_blockSFPOp_of_mem_Icc {ι : Type*} {H₀ : ι → Type*}
    [∀ i, NormedAddCommGroup (H₀ i)] [∀ i, InnerProductSpace ℝ (H₀ i)]
    [∀ i, CompleteSpace (H₀ i)]
    {S : ∀ i, H₀ i → H₀ i} {U : ι → H → H} {A : ∀ i, H →L[ℝ] H₀ i}
    (hS : ∀ i, IsCutter (S i)) (hU : ∀ i, IsCutter (U i)) (hA : ∀ i, A i ≠ 0)
    (hne : ∀ i, (Function.fixedPoints (U i) ∩ A i ⁻¹' Function.fixedPoints (S i)).Nonempty)
    {ε lam mu : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hlam : lam ∈ Set.Icc ε (2 - ε)) (hmu : mu ∈ Set.Icc ε (2 - ε)) (i : ι) :
    IsStronglyQuasiNonexpansive (ε / (4 - 2 * ε)) (blockSFPOp S U A lam mu i) := by
  have hlam0 : 0 < lam := lt_of_lt_of_le hε0 hlam.1
  have hlam2 : lam < 2 := lt_of_le_of_lt hlam.2 (by linarith)
  have hmu0 : 0 < mu := lt_of_lt_of_le hε0 hmu.1
  have hmu2 : mu < 2 := lt_of_le_of_lt hmu.2 (by linarith)
  refine (isStronglyQuasiNonexpansive_blockSFPOp hS hU hA hne hlam0 hlam2 hmu0 hmu2 i).mono ?_
  have h1 : lam / (2 - lam) ≤ (2 - ε) / ε :=
    div_le_div₀ (by linarith) hlam.2 hε0 (by linarith [hlam.2])
  have h2 : mu / (2 - mu) ≤ (2 - ε) / ε :=
    div_le_div₀ (by linarith) hmu.2 hε0 (by linarith [hmu.2])
  have hsum_pos : 0 < ((2 - lam) / lam)⁻¹ + ((2 - mu) / mu)⁻¹ := by
    rw [inv_div, inv_div]
    positivity
  have hsum_le : ((2 - lam) / lam)⁻¹ + ((2 - mu) / mu)⁻¹ ≤ 2 * ((2 - ε) / ε) := by
    rw [inv_div, inv_div]
    linarith
  have heq : ε / (4 - 2 * ε) = (2 * ((2 - ε) / ε))⁻¹ := by
    rw [← mul_div_assoc, inv_div, div_eq_div_iff (by linarith) (by linarith)]
    ring
  rw [heq]
  exact inv_anti₀ hsum_pos hsum_le

end BlockSFPProperties

/-! ### Infinite-Dimensional Hilbert Hoffman Reduction and Linear Regularity -/

section HilbertPolyhedralRegularity

private theorem infDist_eq_infDist_orthogonalProjection {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (W : Submodule ℝ H) [W.HasOrthogonalProjection]
    {S : Set H} {SW : Set W} (hSW_ne : SW.Nonempty)
    (hiff : ∀ x : H, x ∈ S ↔ W.orthogonalProjectionOnto x ∈ SW) (x : H) :
    Metric.infDist x S = Metric.infDist (W.orthogonalProjectionOnto x) SW := by
  have hS_ne : S.Nonempty := by
    obtain ⟨w, hw⟩ := hSW_ne
    refine ⟨(w : H), (hiff (w : H)).mpr ?_⟩
    simpa only [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self] using hw
  refine le_antisymm ?_ ?_
  · refine (Metric.le_infDist hSW_ne).mpr fun w hw ↦ ?_
    let y : H := (w : H) + (x - W.starProjection x)
    have hy_proj : W.orthogonalProjectionOnto y = w := by
      apply Subtype.ext
      rw [Submodule.coe_orthogonalProjectionOnto_apply, map_add, map_sub]
      have h1 : W.starProjection (w : H) = w := Submodule.starProjection_eq_self_iff.mpr w.2
      have h2 : W.starProjection (W.starProjection x) = W.starProjection x :=
        Submodule.starProjection_eq_self_iff.mpr (W.starProjection_apply_mem x)
      rw [h1, h2, sub_self, add_zero]
    have hdist : dist x y = dist (W.orthogonalProjectionOnto x) w := by
      rw [dist_eq_norm, dist_eq_norm, show ‖W.orthogonalProjectionOnto x - w‖ =
          ‖((W.orthogonalProjectionOnto x - w : W) : H)‖ from rfl,
        Submodule.coe_sub, Submodule.coe_orthogonalProjectionOnto_apply]
      congr 1
      dsimp only [y]
      abel
    rw [← hdist]
    exact Metric.infDist_le_dist_of_mem ((hiff y).mpr (hy_proj ▸ hw))
  · refine (Metric.le_infDist hS_ne).mpr fun y hy ↦ ?_
    have hdist :
        dist (W.orthogonalProjectionOnto x) (W.orthogonalProjectionOnto y) ≤ dist x y := by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub,
        show ‖W.orthogonalProjectionOnto (x - y)‖ =
          ‖(W.orthogonalProjectionOnto (x - y) : H)‖ from rfl,
        Submodule.coe_orthogonalProjectionOnto_apply]
      exact W.norm_starProjection_apply_le (x - y)
    exact (Metric.infDist_le_dist_of_mem ((hiff y).mp hy)).trans hdist

/-- Every linear Landweber operator `linLandweberOp A b` with finite-dimensional codomain `H₀`,
`A ≠ 0`, and nonempty fiber `A ⁻¹' {b}` is linearly regular even when `H` is
infinite-dimensional. -/
theorem exists_isLinearlyRegularOp_linLandweberOp {H H₀ : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [FiniteDimensional ℝ H₀]
    {A : H →L[ℝ] H₀} (hA : A ≠ 0) {b : H₀} (hne : (A ⁻¹' {b}).Nonempty) :
    ∃ δ > 0, IsLinearlyRegularOp δ (linLandweberOp A b) := by
  let W : Submodule ℝ H := LinearMap.range A.adjoint.toLinearMap
  have hW_fin : FiniteDimensional ℝ W := LinearMap.finiteDimensional_range A.adjoint.toLinearMap
  have hW_orth : ∀ x : H, x ∈ Wᗮ ↔ A x = 0 := fun x ↦ by
    rw [Submodule.mem_orthogonal]
    constructor
    · intro h
      have h0 : ⟪A.adjoint (A x), x⟫_ℝ = 0 := h (A.adjoint (A x)) ⟨A x, rfl⟩
      rw [ContinuousLinearMap.adjoint_inner_left, inner_self_eq_zero] at h0
      exact h0
    · rintro hx _ ⟨y, rfl⟩
      change ⟪A.adjoint y, x⟫_ℝ = 0
      rw [ContinuousLinearMap.adjoint_inner_left, hx, inner_zero_right]
  let A_W : W →L[ℝ] H₀ := A.comp W.subtypeL
  have hAW_ne : A_W ≠ 0 := by
    intro h0
    apply hA
    ext x
    have hproj : A_W (W.orthogonalProjectionOnto x) = 0 := by rw [h0, zero_apply]
    have h1 : A (W.starProjection x) = 0 := by
      simpa only [A_W, ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL,
        Submodule.subtype_apply, Submodule.coe_orthogonalProjectionOnto_apply] using hproj
    have h2 : A (x - W.starProjection x) = 0 :=
      (hW_orth (x - W.starProjection x)).mp (W.sub_starProjection_mem_orthogonal x)
    rw [map_sub, h1, sub_zero] at h2
    exact h2
  have hAW_ker : LinearMap.ker A_W.toLinearMap = ⊥ := by
    ext w
    rw [LinearMap.mem_ker, Submodule.mem_bot, ContinuousLinearMap.coe_coe]
    constructor
    · intro hw
      have hinner : ⟪(w : H), (w : H)⟫_ℝ = 0 :=
        Submodule.inner_right_of_mem_orthogonal w.2 ((hW_orth (w : H)).mpr hw)
      exact Subtype.ext (inner_self_eq_zero.mp hinner)
    · rintro rfl
      exact map_zero A_W
  have hAW_adj_norm (y : H₀) : ‖A_W.adjoint y‖ = ‖A.adjoint y‖ := by
    let u : W := ⟨A.adjoint y, ⟨y, rfl⟩⟩
    have hu : A_W.adjoint y = u := by
      refine ext_inner_right ℝ fun w ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_left, Submodule.coe_inner]
      exact (ContinuousLinearMap.adjoint_inner_left A (w : H) y).symm
    rw [hu]
    rfl
  let σ : ℝ := A_W.smallestNonzeroSingularValue
  have hσ_pos : 0 < σ := (ContinuousLinearMap.smallestNonzeroSingularValue_pos_iff A_W).mpr hAW_ne
  refine ⟨‖A‖ ^ 2 / σ ^ 2,
    div_pos (pow_pos (norm_pos_iff.mpr hA) 2) (pow_pos hσ_pos 2),
    isLinearlyRegularOp_iff.mpr
      ⟨div_pos (pow_pos (norm_pos_iff.mpr hA) 2) (pow_pos hσ_pos 2),
        (fixedPoints_linLandweberOp_eq_preimage hA hne).symm ▸ hne, fun x ↦ ?_⟩⟩
  obtain ⟨z, hz⟩ := id hne
  have hAz : A z = b := hz
  let w : W := W.orthogonalProjectionOnto (x - z)
  let p : H := x - (w : H)
  have hp_mem : p ∈ A ⁻¹' {b} := by
    have hp_sub : p - z = (x - z) - W.starProjection (x - z) := by
      simp only [p, w, Submodule.coe_orthogonalProjectionOnto_apply]
      abel
    have hA_sub : A (p - z) = 0 :=
      (hW_orth (p - z)).mp (hp_sub ▸ W.sub_starProjection_mem_orthogonal (x - z))
    rw [map_sub, hAz, sub_eq_zero] at hA_sub
    exact hA_sub
  have hinf : Metric.infDist x (Function.fixedPoints (linLandweberOp A b)) ≤ ‖w‖ := by
    rw [fixedPoints_linLandweberOp_eq_preimage hA hne]
    calc Metric.infDist x (A ⁻¹' {b}) ≤ dist x p := Metric.infDist_le_dist_of_mem hp_mem
      _ = ‖w‖ := by simp only [dist_eq_norm, p, sub_sub_cancel]; rfl
  have hAW_w : A_W w = -(b - A x) := by
    have horth : A ((x - z) - W.starProjection (x - z)) = 0 :=
      (hW_orth _).mp (W.sub_starProjection_mem_orthogonal (x - z))
    rw [map_sub, ← Submodule.coe_orthogonalProjectionOnto_apply W (x - z)] at horth
    change A (x - z) - A_W w = 0 at horth
    rw [sub_eq_zero, map_sub, hAz] at horth
    rw [← horth]
    abel
  have hw_orth : w ∈ (LinearMap.ker A_W.toLinearMap)ᗮ := by
    rw [hAW_ker, Submodule.bot_orthogonal_eq_top]
    exact Submodule.mem_top
  have hAW_w_orth : A_W w ∈ (LinearMap.ker A_W.adjoint.toLinearMap)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro y hy
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hy
    rw [← ContinuousLinearMap.adjoint_inner_left, hy, inner_zero_left]
  have hsv_sq : σ ^ 2 * ‖w‖ ≤ ‖A.adjoint (b - A x)‖ := by
    have hsv1 := A_W.smallestNonzeroSingularValue_mul_norm_le_of_mem_ker_orthogonal hw_orth
    have hsv2 : σ * ‖A_W w‖ ≤ ‖A_W.adjoint (A_W w)‖ := by
      simpa only [ContinuousLinearMap.smallestNonzeroSingularValue_adjoint] using
        A_W.adjoint.smallestNonzeroSingularValue_mul_norm_le_of_mem_ker_orthogonal hAW_w_orth
    rw [← show ‖A_W.adjoint (A_W w)‖ = ‖A.adjoint (b - A x)‖ by
      rw [hAW_adj_norm, hAW_w, map_neg, norm_neg]]
    calc σ ^ 2 * ‖w‖ = σ * (σ * ‖w‖) := by ring
      _ ≤ σ * ‖A_W w‖ := mul_le_mul_of_nonneg_left hsv1 hσ_pos.le
      _ ≤ ‖A_W.adjoint (A_W w)‖ := hsv2
  have hres : ‖linLandweberOp A b x - x‖ = (‖A‖ ^ 2)⁻¹ * ‖A.adjoint (b - A x)‖ := by
    rw [linLandweberOp_apply, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
  have hnormA : ‖A‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hA)
  have hbound : ‖w‖ ≤ (‖A‖ ^ 2 / σ ^ 2) * ‖linLandweberOp A b x - x‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hσ_pos), mul_comm ‖w‖]
    calc σ ^ 2 * ‖w‖ ≤ ‖A.adjoint (b - A x)‖ := hsv_sq
      _ = ‖A‖ ^ 2 * ((‖A‖ ^ 2)⁻¹ * ‖A.adjoint (b - A x)‖) := by field_simp [hnormA]
      _ = ‖A‖ ^ 2 * ‖linLandweberOp A b x - x‖ := by rw [hres]
  exact hinf.trans hbound

/-- Infinite-dimensional Hilbert Hoffman error bound: every finite nonempty family of convex
polyhedra in a complete real inner product space with nonempty intersection is linearly
regular. -/
theorem exists_linearlyRegularFamily_hilbert_polyhedral {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ι : Type*} [Fintype ι] [Nonempty ι] {P : ι → Set H}
    (hP : ∀ i, TauCeti.IsConvexPolyhedron (P i)) (hne : (⋂ i, P i).Nonempty) :
    ∃ δ > 0, IsLinearlyRegularFamily δ P := by
  choose n g hg using fun i ↦ TauCeti.isConvexPolyhedron_iff.mp (hP i)
  let K := Σ i : ι, Fin (n i)
  let a : K → H := fun k ↦ (InnerProductSpace.toDual ℝ H).symm (g k.1 k.2).contLinear
  let β : K → ℝ := fun k ↦ -g k.1 k.2 0
  have hinner_eq (i : ι) (j : Fin (n i)) (x : H) :
      ⟪a ⟨i, j⟩, x⟫_ℝ - β ⟨i, j⟩ = g i j x := by
    have hlin : ⟪a ⟨i, j⟩, x⟫_ℝ = (g i j).contLinear x := by
      simpa only [a] using InnerProductSpace.toDual_symm_apply
    have hval : ⟪a ⟨i, j⟩, x⟫_ℝ = g i j x - g i j 0 := by
      simpa only [hlin, vsub_eq_sub, sub_zero] using (g i j).contLinear_apply_vsub x 0
    dsimp only [β]
    linarith
  let W : Submodule ℝ H := Submodule.span ℝ (Set.range a)
  have hW_fin : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range a)
  let π : H →L[ℝ] W := W.orthogonalProjectionOnto
  let aW : K → W := fun k ↦ ⟨a k, Submodule.subset_span (Set.mem_range_self k)⟩
  have haW_inner (k : K) (x : H) : ⟪aW k, π x⟫_ℝ = ⟪a k, x⟫_ℝ := by
    rw [Submodule.coe_inner, Submodule.coe_orthogonalProjectionOnto_apply]
    have horth :=
      Submodule.inner_right_of_mem_orthogonal (aW k).2 (W.sub_starProjection_mem_orthogonal x)
    rw [inner_sub_right, sub_eq_zero] at horth
    exact horth.symm
  let PW : ι → Set W := fun i ↦ {w : W | ∀ j : Fin (n i), ⟪aW ⟨i, j⟩, w⟫_ℝ ≤ β ⟨i, j⟩}
  let SW : Set W := {w : W | ∀ k : K, ⟪aW k, w⟫_ℝ ≤ β k}
  have hP_iff (i : ι) (x : H) : x ∈ P i ↔ π x ∈ PW i := by
    rw [hg i]
    simp only [Set.mem_ofPred_eq, PW]
    refine forall_congr' fun j ↦ ?_
    rw [haW_inner ⟨i, j⟩ x]
    have heq := hinner_eq i j x
    constructor <;> intro h <;> linarith
  have hS_iff (x : H) : x ∈ ⋂ i, P i ↔ π x ∈ SW := by
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, SW]
    exact ⟨fun hx ⟨i, j⟩ ↦ (hP_iff i x).mp (hx i) j,
      fun hx i ↦ (hP_iff i x).mpr fun j ↦ hx ⟨i, j⟩⟩
  obtain ⟨x₀, hx₀⟩ := hne
  have hSW_ne : SW.Nonempty := ⟨π x₀, (hS_iff x₀).mp hx₀⟩
  have hPW_ne (i : ι) : (PW i).Nonempty := ⟨π x₀, (hP_iff i x₀).mp (Set.mem_iInter.mp hx₀ i)⟩
  obtain ⟨c, hc_pos, hhoff⟩ := TauCeti.exists_hoffman_bound aW β hSW_ne
  let M : W → ℝ := fun w ↦
    Finset.univ.sup' Finset.univ_nonempty fun i : ι ↦ Metric.infDist w (PW i)
  have hM_nonneg (w : W) : 0 ≤ M w :=
    (Metric.infDist_nonneg).trans (Finset.le_sup' (fun i : ι ↦ Metric.infDist w (PW i))
      (Finset.mem_univ (Classical.arbitrary ι)))
  have hviol (w : W) (k : K) :
      max 0 (⟪aW k, w⟫_ℝ - β k) ≤ ‖aW k‖ * Metric.infDist w (PW k.1) := by
    by_cases hak : ‖aW k‖ = 0
    · have ha0 : aW k = 0 := norm_eq_zero.mp hak
      obtain ⟨u, hu⟩ := hPW_ne k.1
      have hku : ⟪aW k, u⟫_ℝ ≤ β k := hu k.2
      rw [ha0, inner_zero_left] at hku ⊢
      rw [norm_zero, zero_mul, zero_sub, max_eq_left (neg_nonpos.mpr hku)]
    · have hak_pos : 0 < ‖aW k‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hak)
      rw [mul_comm, ← div_le_iff₀ hak_pos]
      refine (Metric.le_infDist (hPW_ne k.1)).mpr fun u hu ↦ ?_
      rw [div_le_iff₀ hak_pos, mul_comm]
      have hku : ⟪aW k, u⟫_ℝ ≤ β k := hu k.2
      have hcs : ⟪aW k, w⟫_ℝ - β k ≤ ‖aW k‖ * dist w u := by
        calc ⟪aW k, w⟫_ℝ - β k ≤ ⟪aW k, w⟫_ℝ - ⟪aW k, u⟫_ℝ := sub_le_sub_left hku _
          _ = ⟪aW k, w - u⟫_ℝ := (inner_sub_right _ _ _).symm
          _ ≤ ‖aW k‖ * ‖w - u‖ := real_inner_le_norm _ _
          _ = ‖aW k‖ * dist w u := by rw [dist_eq_norm]
      exact max_le (mul_nonneg hak_pos.le dist_nonneg) hcs
  let S_norm : ℝ := Real.sqrt (∑ k : K, ‖aW k‖ ^ 2)
  let δ : ℝ := max 1 (c * S_norm)
  have hδ_pos : 0 < δ := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  refine ⟨δ, hδ_pos, isLinearlyRegularFamily_iff.mpr ⟨hδ_pos, ⟨x₀, hx₀⟩, fun x ↦ ?_⟩⟩
  rw [infDist_eq_infDist_orthogonalProjection W hSW_ne hS_iff x]
  have hP_dist (i : ι) : Metric.infDist x (P i) = Metric.infDist (π x) (PW i) :=
    infDist_eq_infDist_orthogonalProjection W (hPW_ne i) (hP_iff i) x
  simp_rw [hP_dist]
  set w : W := π x
  have hSW_le : Metric.infDist w SW ≤
      c * Real.sqrt (∑ k : K, (max 0 (⟪aW k, w⟫_ℝ - β k)) ^ 2) := by
    have hmem := GameTheory.hilbertProjection_mem SW hSW_ne
      (TauCeti.isConvexPolyhedron_halfspaceInter aW β).isClosed.isComplete
      (TauCeti.isConvexPolyhedron_halfspaceInter aW β).convex w
    calc Metric.infDist w SW
        ≤ dist w (GameTheory.hilbertProjection SW hSW_ne
            (TauCeti.isConvexPolyhedron_halfspaceInter aW β).isClosed.isComplete
            (TauCeti.isConvexPolyhedron_halfspaceInter aW β).convex w) :=
          Metric.infDist_le_dist_of_mem hmem
      _ = ‖w - GameTheory.hilbertProjection SW hSW_ne
            (TauCeti.isConvexPolyhedron_halfspaceInter aW β).isClosed.isComplete
            (TauCeti.isConvexPolyhedron_halfspaceInter aW β).convex w‖ := dist_eq_norm _ _
      _ ≤ c * Real.sqrt (∑ k : K, (max 0 (⟪aW k, w⟫_ℝ - β k)) ^ 2) := hhoff w
  have hsum_sq : ∑ k : K, (max 0 (⟪aW k, w⟫_ℝ - β k)) ^ 2 ≤ (∑ k : K, ‖aW k‖ ^ 2) * M w ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hk1 : max 0 (⟪aW k, w⟫_ℝ - β k) ≤ ‖aW k‖ * M w :=
      (hviol w k).trans (mul_le_mul_of_nonneg_left
        (Finset.le_sup' (fun i : ι ↦ Metric.infDist w (PW i)) (Finset.mem_univ k.1))
        (norm_nonneg _))
    calc (max 0 (⟪aW k, w⟫_ℝ - β k)) ^ 2
        ≤ (‖aW k‖ * M w) ^ 2 := pow_le_pow_left₀ (le_max_left 0 _) hk1 2
      _ = ‖aW k‖ ^ 2 * M w ^ 2 := mul_pow _ _ 2
  have hsqrt : Real.sqrt (∑ k : K, (max 0 (⟪aW k, w⟫_ℝ - β k)) ^ 2) ≤ S_norm * M w := by
    calc Real.sqrt (∑ k : K, (max 0 (⟪aW k, w⟫_ℝ - β k)) ^ 2)
        ≤ Real.sqrt ((∑ k : K, ‖aW k‖ ^ 2) * M w ^ 2) := Real.sqrt_le_sqrt hsum_sq
      _ = S_norm * M w := by
          rw [Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Real.sqrt_sq (hM_nonneg w)]
  calc Metric.infDist w SW ≤ c * (S_norm * M w) :=
        hSW_le.trans (mul_le_mul_of_nonneg_left hsqrt hc_pos.le)
    _ = (c * S_norm) * M w := by ring
    _ ≤ δ * M w := mul_le_mul_of_nonneg_right (le_max_right 1 _) (hM_nonneg w)

/-- Linear regularity of a pair `{P₁, P₂}` of convex polyhedra with nonempty intersection in a
complete real inner product space. -/
theorem exists_linearlyRegularPair_hilbert_polyhedral {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {P₁ P₂ : Set H} (hP₁ : TauCeti.IsConvexPolyhedron P₁) (hP₂ : TauCeti.IsConvexPolyhedron P₂)
    (hne : (P₁ ∩ P₂).Nonempty) :
    ∃ δ > 0, ∀ x : H,
      Metric.infDist x (P₁ ∩ P₂) ≤ δ * max (Metric.infDist x P₁) (Metric.infDist x P₂) := by
  let P : Bool → Set H := fun b ↦ if b then P₁ else P₂
  have hP : ∀ b : Bool, TauCeti.IsConvexPolyhedron (P b) := fun b ↦ by
    cases b <;> simpa [P]
  have hInter : ⋂ b : Bool, P b = P₁ ∩ P₂ := by
    ext x
    simp [P, Bool.forall_bool, and_comm]
  obtain ⟨δ, hδ, hreg⟩ := exists_linearlyRegularFamily_hilbert_polyhedral hP (hInter ▸ hne)
  refine ⟨δ, hδ, fun x ↦ ?_⟩
  have hle := (isLinearlyRegularFamily_iff.mp hreg).2.2 x
  have hsup : Finset.univ.sup' Finset.univ_nonempty (fun b : Bool ↦ Metric.infDist x (P b)) =
      max (Metric.infDist x P₁) (Metric.infDist x P₂) := by
    refine le_antisymm (Finset.sup'_le _ _ fun b _ ↦ by cases b <;> simp [P]) (max_le ?_ ?_)
    · exact Finset.le_sup' (fun b : Bool ↦ Metric.infDist x (P b)) (Finset.mem_univ true)
    · exact Finset.le_sup' (fun b : Bool ↦ Metric.infDist x (P b)) (Finset.mem_univ false)
  rwa [hInter, hsup] at hle

/-- Infinite-dimensional Hilbert Hoffman error bound for block-SFP solution families
`F_i = C_i ∩ A_i⁻¹({b_i})` with polyhedral `C_i` and finite-dimensional targets `H₀ i`. -/
theorem exists_linearlyRegularFamily_hilbert_polyhedral_inter {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ι : Type*} [Fintype ι] [Nonempty ι] {H₀ : ι → Type*}
    [∀ i, NormedAddCommGroup (H₀ i)] [∀ i, InnerProductSpace ℝ (H₀ i)]
    [∀ i, FiniteDimensional ℝ (H₀ i)]
    {C : ι → Set H} (hC : ∀ i, TauCeti.IsConvexPolyhedron (C i))
    (A : ∀ i, H →L[ℝ] H₀ i) (b : ∀ i, H₀ i)
    (hne : (⋂ i, C i ∩ A i ⁻¹' {b i}).Nonempty) :
    ∃ δ > 0, IsLinearlyRegularFamily δ (fun i ↦ C i ∩ A i ⁻¹' {b i}) := by
  refine exists_linearlyRegularFamily_hilbert_polyhedral (fun i ↦ ?_) hne
  convert TauCeti.isConvexPolyhedron_inter_affine (hC i) (A i) (b i) using 1
  ext x
  simp

/-- Uniform linear regularity of a relaxed composition
`krasnoselskiiAvg mu U ∘ krasnoselskiiAvg lam T` of linearly regular cutters over
`lam, mu ∈ [ε, 2 - ε]`. -/
theorem isLinearlyRegularOp_comp_krasnoselskiiAvg {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {U T : H → H} {δ₁ δ₂ κ ε : ℝ}
    (hU : IsCutter U) (hT : IsCutter T)
    (hT_reg : IsLinearlyRegularOp δ₁ T) (hU_reg : IsLinearlyRegularOp δ₂ U)
    (hne : (Function.fixedPoints U ∩ Function.fixedPoints T).Nonempty) (hκ : 0 < κ)
    (hfam : ∀ x : H,
      Metric.infDist x (Function.fixedPoints U ∩ Function.fixedPoints T) ≤
        κ * max (Metric.infDist x (Function.fixedPoints U))
          (Metric.infDist x (Function.fixedPoints T)))
    (hε0 : 0 < ε) (hε1 : ε < 1)
    {lam mu : ℝ} (hlam : lam ∈ Set.Icc ε (2 - ε)) (hmu : mu ∈ Set.Icc ε (2 - ε)) :
    IsLinearlyRegularOp (8 * (κ * (1 + δ₁ / ε + δ₂ / ε)) ^ 2 * ((2 - ε) / ε))
      (krasnoselskiiAvg mu U ∘ krasnoselskiiAvg lam T) := by
  obtain ⟨hδ₁, -, hT_dist⟩ := isLinearlyRegularOp_iff.mp hT_reg
  obtain ⟨hδ₂, -, hU_dist⟩ := isLinearlyRegularOp_iff.mp hU_reg
  have h2mε : 0 < 2 - ε := by linarith
  have hlam0 : 0 < lam := lt_of_lt_of_le hε0 hlam.1
  have hmu0 : 0 < mu := lt_of_lt_of_le hε0 hmu.1
  let C₁ : ℝ := κ * (1 + δ₁ / ε + δ₂ / ε)
  let δV : ℝ := 8 * C₁ ^ 2 * ((2 - ε) / ε)
  have hδV_pos : 0 < δV := by
    dsimp only [δV, C₁]
    positivity
  have hT_fix : Function.fixedPoints (krasnoselskiiAvg lam T) = Function.fixedPoints T :=
    fixedPoints_krasnoselskiiAvg hlam0.ne' T
  have hU_fix : Function.fixedPoints (krasnoselskiiAvg mu U) = Function.fixedPoints U :=
    fixedPoints_krasnoselskiiAvg hmu0.ne' U
  have hne_rel :
      (Function.fixedPoints (krasnoselskiiAvg mu U) ∩
        Function.fixedPoints (krasnoselskiiAvg lam T)).Nonempty := by
    simpa only [hU_fix, hT_fix] using hne
  have hT_sqne := (hT.isStronglyQuasiNonexpansive_krasnoselskiiAvg hlam0).mono
    (show ε / (2 - ε) ≤ (2 - lam) / lam from
      div_le_div₀ (by linarith [hlam.2]) (by linarith [hlam.2]) hlam0 hlam.2)
  have hU_sqne := (hU.isStronglyQuasiNonexpansive_krasnoselskiiAvg hmu0).mono
    (show ε / (2 - ε) ≤ (2 - mu) / mu from
      div_le_div₀ (by linarith [hmu.2]) (by linarith [hmu.2]) hmu0 hmu.2)
  have hcomp_fix :
      Function.fixedPoints (krasnoselskiiAvg mu U ∘ krasnoselskiiAvg lam T) =
        Function.fixedPoints U ∩ Function.fixedPoints T := by
    rw [fixedPoints_comp_of_isStronglyQuasiNonexpansive
      (div_pos hε0 h2mε) (div_pos hε0 h2mε) hU_sqne hT_sqne hne_rel, hU_fix, hT_fix]
  refine isLinearlyRegularOp_iff.mpr ⟨hδV_pos, hcomp_fix ▸ hne, fun x ↦ ?_⟩
  rw [hcomp_fix]
  set V : H → H := krasnoselskiiAvg mu U ∘ krasnoselskiiAvg lam T
  set a : ℝ := ‖x - krasnoselskiiAvg lam T x‖
  set b : ℝ := ‖krasnoselskiiAvg lam T x - V x‖
  set D : ℝ := Metric.infDist x (Function.fixedPoints U ∩ Function.fixedPoints T)
  have ha_eq : a = lam * ‖T x - x‖ := by
    simp only [a, ← norm_sub_rev (krasnoselskiiAvg lam T x) x, krasnoselskiiAvg_sub_self,
      norm_smul, Real.norm_of_nonneg hlam0.le]
  have hb_eq : b = mu * ‖U (krasnoselskiiAvg lam T x) - krasnoselskiiAvg lam T x‖ := by
    simp only [b, V, Function.comp_apply, ← norm_sub_rev (krasnoselskiiAvg mu U _) _,
      krasnoselskiiAvg_sub_self, norm_smul, Real.norm_of_nonneg hmu0.le]
  have hdT : Metric.infDist x (Function.fixedPoints T) ≤ (δ₁ / ε) * a := by
    calc Metric.infDist x (Function.fixedPoints T) ≤ δ₁ * ‖T x - x‖ := hT_dist x
      _ = (δ₁ / lam) * a := by rw [ha_eq]; field_simp [hlam0.ne']
      _ ≤ (δ₁ / ε) * a :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hδ₁.le hε0 hlam.1) (norm_nonneg _)
  have hdU : Metric.infDist x (Function.fixedPoints U) ≤ a + (δ₂ / ε) * b := by
    have htri : Metric.infDist x (Function.fixedPoints U) ≤
        Metric.infDist (krasnoselskiiAvg lam T x) (Function.fixedPoints U) + a := by
      simpa only [dist_eq_norm, a] using
        Metric.infDist_le_infDist_add_dist (x := x) (y := krasnoselskiiAvg lam T x)
          (s := Function.fixedPoints U)
    have hU2 :
        Metric.infDist (krasnoselskiiAvg lam T x) (Function.fixedPoints U) ≤ (δ₂ / ε) * b := by
      calc Metric.infDist (krasnoselskiiAvg lam T x) (Function.fixedPoints U)
          ≤ δ₂ * ‖U (krasnoselskiiAvg lam T x) - krasnoselskiiAvg lam T x‖ :=
            hU_dist (krasnoselskiiAvg lam T x)
        _ = (δ₂ / mu) * b := by rw [hb_eq]; field_simp [hmu0.ne']
        _ ≤ (δ₂ / ε) * b :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hδ₂.le hε0 hmu.1)
              (norm_nonneg _)
    linarith
  have hmax : max (Metric.infDist x (Function.fixedPoints U))
      (Metric.infDist x (Function.fixedPoints T)) ≤ (1 + δ₁ / ε + δ₂ / ε) * (a + b) := by
    have ha0 : 0 ≤ a := norm_nonneg _
    have hb0 : 0 ≤ b := norm_nonneg _
    have hcoef1 : 0 ≤ δ₁ / ε := div_nonneg hδ₁.le hε0.le
    have hcoef2 : 0 ≤ δ₂ / ε := div_nonneg hδ₂.le hε0.le
    refine max_le ?_ ?_ <;> nlinarith
  have hD_le : D ≤ C₁ * (a + b) := by
    dsimp only [C₁]
    exact (hfam x).trans ((mul_le_mul_of_nonneg_left hmax hκ.le).trans_eq (mul_assoc _ _ _).symm)
  have hD_sq : D ^ 2 ≤ 2 * C₁ ^ 2 * (a ^ 2 + b ^ 2) := by
    calc D ^ 2 ≤ (C₁ * (a + b)) ^ 2 := pow_le_pow_left₀ Metric.infDist_nonneg hD_le 2
      _ = C₁ ^ 2 * (a + b) ^ 2 := mul_pow _ _ 2
      _ ≤ C₁ ^ 2 * (2 * (a ^ 2 + b ^ 2)) :=
          mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (a - b)]) (sq_nonneg _)
      _ = 2 * C₁ ^ 2 * (a ^ 2 + b ^ 2) := by ring
  by_cases hD0 : D = 0
  · rw [hD0]
    exact mul_nonneg hδV_pos.le (norm_nonneg _)
  · have hD_pos : 0 < D := lt_of_le_of_ne Metric.infDist_nonneg (Ne.symm hD0)
    obtain ⟨z, hz, hz_lt⟩ := (Metric.infDist_lt_iff hne).mp (by linarith : D < 2 * D)
    have h1 := (isStronglyQuasiNonexpansive_iff.mp hT_sqne) x z (hT_fix ▸ hz.2)
    have h2 := (isStronglyQuasiNonexpansive_iff.mp hU_sqne)
      (krasnoselskiiAvg lam T x) z (hU_fix ▸ hz.1)
    have hsqne_sum : ε / (2 - ε) * (a ^ 2 + b ^ 2) ≤ ‖x - z‖ ^ 2 - ‖V x - z‖ ^ 2 := by
      dsimp only [a, b, V, Function.comp_apply]
      linarith
    have hdiff_sq : ‖x - z‖ ^ 2 - ‖V x - z‖ ^ 2 ≤ 2 * ‖x - z‖ * ‖V x - x‖ := by
      have hid : V x - z = (x - z) + (V x - x) := by abel
      rw [hid, norm_add_sq_real]
      have hcs : -⟪x - z, V x - x⟫_ℝ ≤ ‖x - z‖ * ‖V x - x‖ := by
        simpa only [inner_neg_right, norm_neg] using real_inner_le_norm (x - z) (-(V x - x))
      nlinarith [sq_nonneg ‖V x - x‖]
    have hxz_lt : ‖x - z‖ < 2 * D := by simpa only [dist_eq_norm] using hz_lt
    have hab_le : a ^ 2 + b ^ 2 ≤ ((2 - ε) / ε) * (4 * D * ‖V x - x‖) := by
      have h1' : ε / (2 - ε) * (a ^ 2 + b ^ 2) ≤ 4 * D * ‖V x - x‖ := by
        calc ε / (2 - ε) * (a ^ 2 + b ^ 2) ≤ ‖x - z‖ ^ 2 - ‖V x - z‖ ^ 2 := hsqne_sum
          _ ≤ 2 * ‖x - z‖ * ‖V x - x‖ := hdiff_sq
          _ ≤ 2 * (2 * D) * ‖V x - x‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxz_lt.le zero_le_two)
                (norm_nonneg _)
          _ = 4 * D * ‖V x - x‖ := by ring
      calc a ^ 2 + b ^ 2 = ((2 - ε) / ε) * (ε / (2 - ε) * (a ^ 2 + b ^ 2)) := by
            field_simp [hε0.ne', h2mε.ne']
        _ ≤ ((2 - ε) / ε) * (4 * D * ‖V x - x‖) :=
            mul_le_mul_of_nonneg_left h1' (div_nonneg h2mε.le hε0.le)
    have hD_mul : D * D ≤ D * (δV * ‖V x - x‖) := by
      calc D * D = D ^ 2 := (sq D).symm
        _ ≤ 2 * C₁ ^ 2 * (a ^ 2 + b ^ 2) := hD_sq
        _ ≤ 2 * C₁ ^ 2 * (((2 - ε) / ε) * (4 * D * ‖V x - x‖)) :=
            mul_le_mul_of_nonneg_left hab_le (by positivity)
        _ = D * (δV * ‖V x - x‖) := by dsimp only [δV]; ring
    exact le_of_mul_le_mul_left hD_mul hD_pos

/-- Uniform linear regularity of `blockSFPOp` over all blocks `i` and relaxation parameters
`lam, mu ∈ [ε, 2 - ε]` when `C_i` are polyhedral, `Q_i = {b_i}`, `H₀ i` are finite-dimensional,
`A_i ≠ 0`, and `⋂ i, C_i ∩ A_i⁻¹({b_i})` is nonempty. -/
theorem exists_uniform_isLinearlyRegularOp_blockSFPOp {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ι : Type*} [Finite ι] [Nonempty ι] {H₀ : ι → Type*}
    [∀ i, NormedAddCommGroup (H₀ i)] [∀ i, InnerProductSpace ℝ (H₀ i)]
    [∀ i, FiniteDimensional ℝ (H₀ i)]
    {C : ι → Set H} (hC : ∀ i, TauCeti.IsConvexPolyhedron (C i))
    (A : ∀ i, H →L[ℝ] H₀ i) (hA : ∀ i, A i ≠ 0) (b : ∀ i, H₀ i)
    (hne : (⋂ i, C i ∩ A i ⁻¹' {b i}).Nonempty)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ δ > 0, ∀ (i : ι) {lam mu : ℝ},
      lam ∈ Set.Icc ε (2 - ε) → mu ∈ Set.Icc ε (2 - ε) →
        IsLinearlyRegularOp δ
          (blockSFPOp (fun i ↦ Metric.nearestPointProj {b i})
            (fun i ↦ Metric.nearestPointProj (C i)) A lam mu i) := by
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨z₀, hz₀⟩ := hne
  have hCi_ne (i : ι) : (C i).Nonempty := ⟨z₀, (Set.mem_iInter.mp hz₀ i).1⟩
  have hAi_ne (i : ι) : (A i ⁻¹' {b i}).Nonempty := ⟨z₀, (Set.mem_iInter.mp hz₀ i).2⟩
  choose δ₁ hδ₁_pos hδ₁_reg using fun i : ι ↦
    exists_isLinearlyRegularOp_linLandweberOp (hA i) (hAi_ne i)
  have hPi_poly (i : ι) : TauCeti.IsConvexPolyhedron (A i ⁻¹' {b i}) := by
    convert TauCeti.isConvexPolyhedron_inter_affine TauCeti.isConvexPolyhedron_univ (A i) (b i)
      using 1
    ext x
    simp
  choose κ hκ_pos hκ_fam using fun i : ι ↦
    exists_linearlyRegularPair_hilbert_polyhedral (hC i) (hPi_poly i)
      ⟨z₀, Set.mem_iInter.mp hz₀ i⟩
  let δBlk : ι → ℝ := fun i ↦ 8 * (κ i * (1 + δ₁ i / ε + 1 / ε)) ^ 2 * ((2 - ε) / ε)
  let δ : ℝ := Finset.univ.sup' Finset.univ_nonempty δBlk
  have h2mε : 0 < 2 - ε := by linarith
  have hδ_pos : 0 < δ := by
    have h0 : 0 < δBlk (Classical.arbitrary ι) := by
      dsimp only [δBlk]
      have hκ0 := hκ_pos (Classical.arbitrary ι)
      have hδ0 := hδ₁_pos (Classical.arbitrary ι)
      positivity
    exact h0.trans_le (Finset.le_sup' δBlk (Finset.mem_univ _))
  refine ⟨δ, hδ_pos, fun i {lam mu} hlam hmu ↦ ?_⟩
  have hUi_cutter : IsCutter (Metric.nearestPointProj (C i)) :=
    isCutter_nearestPointProj (hCi_ne i) (hC i).isClosed (hC i).convex
  have hUi_fix : Function.fixedPoints (Metric.nearestPointProj (C i)) = C i :=
    fixedPoints_nearestPointProj (hCi_ne i) (hC i).isClosed (hC i).convex
  have hUi_reg : IsLinearlyRegularOp 1 (Metric.nearestPointProj (C i)) :=
    isLinearlyRegularOp_one_nearestPointProj (hCi_ne i) (hC i).isClosed (hC i).convex
  have hTi_cutter : IsCutter (linLandweberOp (A i) (b i)) :=
    IsFirmlyNonexpansive.isCutter (isFirmlyNonexpansive_linLandweberOp (A i) (b i))
      (by rw [fixedPoints_linLandweberOp_eq_preimage (hA i) (hAi_ne i)]; exact hAi_ne i)
  have hTi_fix : Function.fixedPoints (linLandweberOp (A i) (b i)) = A i ⁻¹' {b i} :=
    fixedPoints_linLandweberOp_eq_preimage (hA i) (hAi_ne i)
  have hreg_i := isLinearlyRegularOp_comp_krasnoselskiiAvg hUi_cutter hTi_cutter (hδ₁_reg i)
    hUi_reg (by rw [hUi_fix, hTi_fix]; exact ⟨z₀, Set.mem_iInter.mp hz₀ i⟩) (hκ_pos i)
    (by simpa only [hUi_fix, hTi_fix] using hκ_fam i) hε0 hε1 hlam hmu
  have hblock_eq :
      blockSFPOp (fun i ↦ Metric.nearestPointProj {b i})
        (fun i ↦ Metric.nearestPointProj (C i)) A lam mu i =
      krasnoselskiiAvg mu (Metric.nearestPointProj (C i)) ∘
        krasnoselskiiAvg lam (linLandweberOp (A i) (b i)) := by
    rw [blockSFPOp_def, landweberOp_nearestPointProj_singleton]
  rw [hblock_eq]
  have hreg_i' := isLinearlyRegularOp_iff.mp hreg_i
  refine isLinearlyRegularOp_iff.mpr ⟨hδ_pos, hreg_i'.2.1, fun x ↦ ?_⟩
  exact (hreg_i'.2.2 x).trans
    (mul_le_mul_of_nonneg_right (Finset.le_sup' δBlk (Finset.mem_univ i)) (norm_nonneg _))

end HilbertPolyhedralRegularity

end Papers.arxiv_2111_00344
