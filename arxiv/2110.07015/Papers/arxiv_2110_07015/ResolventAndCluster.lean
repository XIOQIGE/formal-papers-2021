/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hui Ouyang, "Weak and Strong Convergence of
   Generalized Proximal Point Algorithms with Relaxed Parameters", arXiv:2110.07015,
   https://arxiv.org/abs/2110.07015. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.ResolventCalculus
public import PaperLib.Optimization.MonotoneOperator.Yosida

import Mathlib.Topology.Algebra.Order.LiminfLimsup
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Maximally Monotone Resolvents, Weak Cluster Points, and Opial Criteria

Formalization of Section 2 (maximally monotone resolvents, reflected resolvent identities, and
Opial/weak-cluster-point convergence criteria) of Hui Ouyang, *Weak and Strong Convergence of
Generalized Proximal Point Algorithms with Relaxed Parameters* (`arXiv:2110.07015`):

- `weakSeqClusterPts`: set of weak sequential cluster points of a sequence in a real inner product
  space, together with nonemptiness for bounded sequences in Hilbert spaces and ball containment;
- `reflectedResolvent`: the reflected resolvent `T_γ := 2 J_{γ A} - I`, with nonexpansiveness and
  fixed-point characterization `Fix(T_γ) = zer(A)`;
- `zeroSet_ofFun_yosidaApprox` (``(iv)), `resolvent_id_relation`
  (``), `reflectedResolvent_eq` and `norm_reflectedResolvent_sub_le`
  (``), `norm_resolvent_sub_le_two_mul` and
  `norm_resolvent_seq_sub_le_two_mul` (``);
- `subsingleton_weakSeqClusterPts` (``);
- `weakSeqClusterPts_subset_zeroSet` (``),
  `tendsto_sub_resolvent_zero` (``),
  `tendsto_toWeakSpace_of_weakSeqClusterPts_subset` (``), and
  `limsup_inner_nearestPointProj_zeroSet_le_zero` (``).
-/

@[expose] public section

open Bornology Filter Metric MonotoneOperator Set Topology VariationalAnalysis
open scoped InnerProductSpace

namespace Papers.arxiv_2110_07015

/-! ### Weak Sequential Cluster Points -/

section WeakClusterPts

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The set `Ω((y_k))` of all weak sequential cluster points of a sequence `y : ℕ → H`. -/
def weakSeqClusterPts (y : ℕ → H) : Set H :=
  {z : H | ∃ φ : ℕ → ℕ, StrictMono φ ∧
    Tendsto (fun i ↦ toWeakSpace ℝ H (y (φ i))) atTop (𝓝 (toWeakSpace ℝ H z))}

/-- Definitional unfolding of `weakSeqClusterPts`. -/
theorem weakSeqClusterPts_def (y : ℕ → H) :
    weakSeqClusterPts y =
      {z : H | ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun i ↦ toWeakSpace ℝ H (y (φ i))) atTop (𝓝 (toWeakSpace ℝ H z))} := rfl

/-- Membership characterization for `weakSeqClusterPts`. -/
@[simp, grind =] theorem mem_weakSeqClusterPts_iff {y : ℕ → H} {z : H} :
    z ∈ weakSeqClusterPts y ↔
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun i ↦ toWeakSpace ℝ H (y (φ i))) atTop (𝓝 (toWeakSpace ℝ H z)) := Iff.rfl

private lemma surjective_inclusionInDoubleDual_hilbert {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) := by
  intro f
  let T : H →L[ℝ] StrongDual ℝ H :=
    (InnerProductSpace.toDual ℝ H).toLinearIsometry.toContinuousLinearMap
  let z : H := (InnerProductSpace.toDual ℝ H).symm (f.comp T)
  refine ⟨z, ?_⟩
  ext g
  change g z = f g
  let y : H := (InnerProductSpace.toDual ℝ H).symm g
  have hy : InnerProductSpace.toDual ℝ H y = g :=
    (InnerProductSpace.toDual ℝ H).apply_symm_apply g
  have h1 : g z = ⟪y, z⟫_ℝ := by
    rw [← hy]
    rfl
  have h2 : ⟪y, z⟫_ℝ = ⟪z, y⟫_ℝ := real_inner_comm z y
  have h3 : ⟪z, y⟫_ℝ = (f.comp T) y := by
    have hz : InnerProductSpace.toDual ℝ H z = f.comp T :=
      (InnerProductSpace.toDual ℝ H).apply_symm_apply (f.comp T)
    rw [← hz]
    rfl
  have h4 : (f.comp T) y = f g := by
    change f (T y) = f g
    have hTy : T y = g := hy
    rw [hTy]
  exact h1.trans (h2.trans (h3.trans h4))

/-- Every norm-bounded sequence in a real Hilbert space has at least one weak sequential cluster
point. -/
theorem nonempty_weakSeqClusterPts_of_isBounded [CompleteSpace H] {y : ℕ → H}
    (hy : IsBounded (range y)) : (weakSeqClusterPts y).Nonempty := by
  have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) :=
    surjective_inclusionInDoubleDual_hilbert
  have hcomp : IsCompact (closure (toWeakSpace ℝ H '' range y)) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded hrefl hy
  obtain ⟨z, φ, hφ, hlim⟩ :=
    TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp fun k ↦ mem_range_self k
  exact ⟨z, φ, hφ, hlim⟩

/-- If `∀ k, ‖y k‖ ≤ r`, then every weak sequential cluster point of `y` lies in `closedBall 0 r`.
-/
theorem weakSeqClusterPts_subset_closedBall {y : ℕ → H} {r : ℝ} (hy : ∀ k, ‖y k‖ ≤ r) :
    weakSeqClusterPts y ⊆ closedBall (0 : H) r := by
  intro z ⟨φ, _, hlim⟩
  rw [mem_closedBall, dist_zero_right]
  rcases eq_or_ne z 0 with rfl | hz
  · simpa only [norm_zero] using (norm_nonneg (y 0)).trans (hy 0)
  · have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hev : Tendsto (fun i ↦ ⟪z, y (φ i)⟫_ℝ) atTop (𝓝 ⟪z, z⟫_ℝ) :=
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim) (innerSL ℝ z)
    have hle : ∀ i, ⟪z, y (φ i)⟫_ℝ ≤ ‖z‖ * r := fun i ↦
      (real_inner_le_norm z (y (φ i))).trans (mul_le_mul_of_nonneg_left (hy (φ i)) hzpos.le)
    have hlim_le : ‖z‖ ^ 2 ≤ ‖z‖ * r := by
      simpa only [real_inner_self_eq_norm_sq] using le_of_tendsto hev (Eventually.of_forall hle)
    rw [sq] at hlim_le
    exact le_of_mul_le_mul_left hlim_le hzpos

end WeakClusterPts

/-! ### Resolvents, Yosida Approximations, and Reflected Operators -/

section ReflectedResolventDef

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- The reflected resolvent `T_γ := 2 J_{γ A} - Id`. -/
noncomputable def reflectedResolvent (A : H → Set H) (γ : ℝ) (x : H) : H :=
  (2 : ℝ) • resolvent A γ x - x

/-- Definitional unfolding of `reflectedResolvent`. -/
theorem reflectedResolvent_def (A : H → Set H) (γ : ℝ) :
    reflectedResolvent A γ = fun x ↦ (2 : ℝ) • resolvent A γ x - x := rfl

/-- Pointwise evaluation formula for `reflectedResolvent`. -/
@[simp, grind =] theorem reflectedResolvent_apply (A : H → Set H) (γ : ℝ) (x : H) :
    reflectedResolvent A γ x = (2 : ℝ) • resolvent A γ x - x := rfl

/-- Residual identity `x - T_γ(x) = 2 (x - J_{γ A}(x))`. -/
theorem sub_reflectedResolvent (A : H → Set H) (γ : ℝ) (x : H) :
    x - reflectedResolvent A γ x = (2 : ℝ) • (x - resolvent A γ x) := by
  rw [reflectedResolvent_apply, smul_sub, two_smul, two_smul]
  abel

end ReflectedResolventDef

section ReflectedResolventNorm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Norm residual identity `‖x - T_γ(x)‖ = 2 * ‖x - J_{γ A}(x)‖`. -/
theorem norm_sub_reflectedResolvent (A : H → Set H) (γ : ℝ) (x : H) :
    ‖x - reflectedResolvent A γ x‖ = 2 * ‖x - resolvent A γ x‖ := by
  rw [sub_reflectedResolvent, norm_smul, Real.norm_ofNat]

end ReflectedResolventNorm

section ResolventFacts

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Nonexpansiveness (`1`-Lipschitz) of `T_γ := 2 J_{γ A} - Id` for maximally monotone `A` and
`γ > 0`. -/
theorem lipschitzWith_one_reflectedResolvent {A : H → Set H} (hA : IsMaximalMonotone A)
    {γ : ℝ} (hγ : 0 < γ) : LipschitzWith 1 (reflectedResolvent A γ) := by
  simpa only [reflectedResolvent_def] using
    isFirmlyNonexpansive_iff_lipschitzWith_two_smul_sub_id.mp
      (hA.isFirmlyNonexpansive_resolvent hγ)

/-- Fixed-point characterization `IsFixedPt T_γ x ↔ x ∈ zer A` for maximally monotone `A` and
`γ > 0`. -/
theorem isFixedPt_reflectedResolvent_iff {A : H → Set H} (hA : IsMaximalMonotone A)
    {γ : ℝ} (hγ : 0 < γ) {x : H} :
    Function.IsFixedPt (reflectedResolvent A γ) x ↔ x ∈ zeroSet A := by
  rw [Function.IsFixedPt, reflectedResolvent_apply, ← hA.isFixedPt_resolvent_iff hγ]
  refine ⟨fun h ↦ smul_right_injective H (by norm_num : (2 : ℝ) ≠ 0) ?_,
    fun h ↦ by rw [h, two_smul, add_sub_cancel_right]⟩
  change (2 : ℝ) • resolvent A γ x = (2 : ℝ) • x
  rw [sub_eq_iff_eq_add.mp h, ← two_smul ℝ x]

/-- Fixed-point set `Fix(T_γ) = zer(A)` for maximally monotone `A` and `γ > 0`. -/
theorem fixedPoints_reflectedResolvent {A : H → Set H} (hA : IsMaximalMonotone A)
    {γ : ℝ} (hγ : 0 < γ) : Function.fixedPoints (reflectedResolvent A γ) = zeroSet A :=
  Set.ext fun _ ↦ isFixedPt_reflectedResolvent_iff hA hγ

/-- Zero-set identity `\mathrm{zer}({}^\gamma A) = \mathrm{zer}(A)` for maximally monotone `A`
and `γ > 0` (``(iv)). -/
theorem zeroSet_ofFun_yosidaApprox {A : H → Set H} (hA : IsMaximalMonotone A)
    {γ : ℝ} (hγ : 0 < γ) : zeroSet (ofFun (yosidaApprox A γ)) = zeroSet A := by
  ext x
  rw [zeroSet_ofFun, mem_ofPred_eq, yosidaApprox_apply, smul_eq_zero, inv_eq_zero,
    or_iff_right hγ.ne', sub_eq_zero, eq_comm]
  exact hA.isFixedPt_resolvent_iff hγ

/-- Resolvent scaling identity ``:
`J_{γ A}(x) = J_{μ A}((μ/γ) x + (1 - μ/γ) J_{γ A}(x))` for `γ, μ > 0`. -/
theorem resolvent_id_relation {A : H → Set H} (hA : IsMaximalMonotone A)
    {γ μ : ℝ} (hγ : 0 < γ) (hμ : 0 < μ) (x : H) :
    resolvent A γ x =
      resolvent A μ ((μ / γ) • x + (1 - μ / γ) • resolvent A γ x) := by
  rw [hA.eq_resolvent_iff_mem hμ]
  set j : H := resolvent A γ x
  have hdiff : ((μ / γ) • x + (1 - μ / γ) • j) - j = (μ / γ) • (x - j) := by module
  rw [hdiff, smul_smul, show μ⁻¹ * (μ / γ) = γ⁻¹ by field_simp [hμ.ne', hγ.ne']]
  exact hA.sub_resolvent_mem hγ x

/-- Reflected resolvent identity ``(i): for `T_γ := 2 J_{γ A} - I`,
`T_γ(x) = T_μ((μ/γ) x + (1 - μ/γ) J_{γ A}(x)) + (1 - μ/γ)(J_{γ A}(x) - x)`. -/
theorem reflectedResolvent_eq {A : H → Set H} (hA : IsMaximalMonotone A)
    {γ μ : ℝ} (hγ : 0 < γ) (hμ : 0 < μ) (x : H) :
    reflectedResolvent A γ x =
      reflectedResolvent A μ ((μ / γ) • x + (1 - μ / γ) • resolvent A γ x) +
        (1 - μ / γ) • (resolvent A γ x - x) := by
  simp only [reflectedResolvent_apply]
  rw [← resolvent_id_relation hA hγ hμ x]
  module

/-- Reflected resolvent perturbation bound ``(ii):
`‖T_γ(x) - T_μ(x)‖ ≤ |1 - μ / γ| * ‖T_γ(x) - x‖`. -/
theorem norm_reflectedResolvent_sub_le {A : H → Set H} (hA : IsMaximalMonotone A)
    {γ μ : ℝ} (hγ : 0 < γ) (hμ : 0 < μ) (x : H) :
    ‖reflectedResolvent A γ x - reflectedResolvent A μ x‖ ≤
      |1 - μ / γ| * ‖reflectedResolvent A γ x - x‖ := by
  set j : H := resolvent A γ x
  set y : H := (μ / γ) • x + (1 - μ / γ) • j
  have hid : reflectedResolvent A γ x - reflectedResolvent A μ x =
      (reflectedResolvent A μ y - reflectedResolvent A μ x) +
        (1 - μ / γ) • (j - x) := by
    rw [reflectedResolvent_eq hA hγ hμ x]
    abel
  have hlip : LipschitzWith 1 (reflectedResolvent A μ) :=
    lipschitzWith_one_reflectedResolvent hA hμ
  have hT_le : ‖reflectedResolvent A μ y - reflectedResolvent A μ x‖ ≤ ‖y - x‖ := by
    simpa [dist_eq_norm, NNReal.coe_one, one_mul] using hlip.dist_le_mul y x
  have hyx : y - x = (1 - μ / γ) • (j - x) := by
    dsimp only [y]
    module
  have hnorm_yx : ‖y - x‖ = |1 - μ / γ| * ‖j - x‖ := by
    rw [hyx, norm_smul, Real.norm_eq_abs]
  have hnorm_T : ‖reflectedResolvent A γ x - x‖ = 2 * ‖j - x‖ := by
    rw [norm_sub_rev, norm_sub_reflectedResolvent, norm_sub_rev x j]
  calc ‖reflectedResolvent A γ x - reflectedResolvent A μ x‖
      ≤ ‖reflectedResolvent A μ y - reflectedResolvent A μ x‖ +
          ‖(1 - μ / γ) • (j - x)‖ := by rw [hid]; exact norm_add_le _ _
    _ ≤ |1 - μ / γ| * ‖j - x‖ + |1 - μ / γ| * ‖j - x‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        linarith [hT_le, hnorm_yx]
    _ = |1 - μ / γ| * (2 * ‖j - x‖) := by ring
    _ = |1 - μ / γ| * ‖reflectedResolvent A γ x - x‖ := by rw [hnorm_T]

private lemma norm_resolvent_sub_resolvent_le {A : H → Set H} (hA : IsMaximalMonotone A)
    {γ μ : ℝ} (hγ : 0 < γ) (hμ : 0 < μ) (y : H) :
    ‖resolvent A γ y - resolvent A μ y‖ ≤ |γ - μ| / γ * ‖y - resolvent A γ y‖ := by
  conv_lhs => rw [resolvent_id_relation hA hγ hμ y]
  have hlip := (hA.isFirmlyNonexpansive_resolvent hμ).lipschitzWith_one.dist_le_mul
    ((μ / γ) • y + (1 - μ / γ) • resolvent A γ y) y
  simp only [dist_eq_norm, NNReal.coe_one, one_mul] at hlip
  have hdiff : (μ / γ) • y + (1 - μ / γ) • resolvent A γ y - y =
      (1 - μ / γ) • (resolvent A γ y - y) := by module
  rw [hdiff, norm_smul, Real.norm_eq_abs, norm_sub_rev (resolvent A γ y) y] at hlip
  have habs : |1 - μ / γ| = |γ - μ| / γ := by
    rw [show (1 : ℝ) - μ / γ = (γ - μ) / γ by field_simp [hγ.ne'], abs_div, abs_of_pos hγ]
  rwa [habs] at hlip

/-- Resolvent monotonicity bound ``: if `0 < c_bar ≤ c`, then
`‖J_{c_bar A}(x) - x‖ ≤ 2 * ‖J_{c A}(x) - x‖`. -/
theorem norm_resolvent_sub_le_two_mul {A : H → Set H} (hA : IsMaximalMonotone A)
    {c c_bar : ℝ} (hc_bar : 0 < c_bar) (hle : c_bar ≤ c) (x : H) :
    ‖resolvent A c_bar x - x‖ ≤ 2 * ‖resolvent A c x - x‖ := by
  have hc : 0 < c := hc_bar.trans_le hle
  have hpert := norm_resolvent_sub_resolvent_le hA hc hc_bar x
  have hfrac : |c - c_bar| / c ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hle), div_le_one hc]
    linarith
  have h1 : ‖resolvent A c_bar x - resolvent A c x‖ ≤ ‖resolvent A c x - x‖ := by
    rw [norm_sub_rev (resolvent A c_bar x), norm_sub_rev (resolvent A c x) x]
    exact hpert.trans (mul_le_of_le_one_left (norm_nonneg _) hfrac)
  calc ‖resolvent A c_bar x - x‖
      ≤ ‖resolvent A c_bar x - resolvent A c x‖ + ‖resolvent A c x - x‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖resolvent A c x - x‖ + ‖resolvent A c x - x‖ := add_le_add_left h1 _
    _ = 2 * ‖resolvent A c x - x‖ := by ring

/-- Sequential form of ``: if `0 < c_bar` and `∀ k, c_bar ≤ c k`, then
`‖J_{c_bar A}(y_k) - y_k‖ ≤ 2 * ‖J_{c_k A}(y_k) - y_k‖`. -/
theorem norm_resolvent_seq_sub_le_two_mul {A : H → Set H} (hA : IsMaximalMonotone A)
    {c_bar : ℝ} (hc_bar : 0 < c_bar) {c : ℕ → ℝ} (hle : ∀ k, c_bar ≤ c k) (y : ℕ → H) (k : ℕ) :
    ‖resolvent A c_bar (y k) - y k‖ ≤ 2 * ‖resolvent A (c k) (y k) - y k‖ :=
  norm_resolvent_sub_le_two_mul hA hc_bar (hle k) (y k)

end ResolventFacts

/-! ### Uniqueness of Weak Sequential Cluster Points (`prop:less1weakcluster`) -/

section UniqueWeakCluster

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- If `lim_{k → ∞} ‖y_k - z‖` exists for every weak sequential cluster point `z` of `(y_k)`,
then `(y_k)` has at most one weak sequential cluster point (``). -/
theorem subsingleton_weakSeqClusterPts {y : ℕ → H}
    (hlim : ∀ z ∈ weakSeqClusterPts y, ∃ q : ℝ, Tendsto (fun k ↦ ‖y k - z‖) atTop (𝓝 q)) :
    (weakSeqClusterPts y).Subsingleton := by
  intro z₁ hz₁ z₂ hz₂
  by_contra hne
  obtain ⟨q₁, hq₁⟩ := hlim z₁ hz₁
  obtain ⟨q₂, hq₂⟩ := hlim z₂ hz₂
  obtain ⟨φ₁, hφ₁_mono, hφ₁⟩ := hz₁
  obtain ⟨φ₂, hφ₂_mono, hφ₂⟩ := hz₂
  have hd₁ : Tendsto (fun k ↦ 2 * ⟪y k - z₁, z₁ - z₂⟫_ℝ) atTop
      (𝓝 (q₂ ^ 2 - q₁ ^ 2 - ‖z₁ - z₂‖ ^ 2)) := by
    have hdiff := ((hq₂.pow 2).sub (hq₁.pow 2)).sub_const (‖z₁ - z₂‖ ^ 2)
    refine hdiff.congr fun k ↦ ?_
    have hsq : ‖y k - z₂‖ ^ 2 =
        ‖y k - z₁‖ ^ 2 + 2 * ⟪y k - z₁, z₁ - z₂⟫_ℝ + ‖z₁ - z₂‖ ^ 2 := by
      have hid : y k - z₂ = (y k - z₁) + (z₁ - z₂) := by abel
      rw [hid, norm_add_sq_real]
    linarith
  have hd₂ : Tendsto (fun k ↦ 2 * ⟪y k - z₂, z₂ - z₁⟫_ℝ) atTop
      (𝓝 (q₁ ^ 2 - q₂ ^ 2 - ‖z₁ - z₂‖ ^ 2)) := by
    have hdiff := ((hq₁.pow 2).sub (hq₂.pow 2)).sub_const (‖z₁ - z₂‖ ^ 2)
    refine hdiff.congr fun k ↦ ?_
    have hsq : ‖y k - z₁‖ ^ 2 =
        ‖y k - z₂‖ ^ 2 + 2 * ⟪y k - z₂, z₂ - z₁⟫_ℝ + ‖z₁ - z₂‖ ^ 2 := by
      have hid : y k - z₁ = (y k - z₂) + (z₂ - z₁) := by abel
      rw [hid, norm_add_sq_real, norm_sub_rev z₁ z₂]
    linarith
  have hzero₁ : Tendsto (fun i ↦ 2 * ⟪y (φ₁ i) - z₁, z₁ - z₂⟫_ℝ) atTop (𝓝 0) := by
    have hev := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hφ₁) (innerSL ℝ (z₁ - z₂))
    have hsub := (hev.sub_const ⟪z₁ - z₂, z₁⟫_ℝ).const_mul 2
    simp only [innerSL_apply_apply, sub_self, mul_zero] at hsub
    refine hsub.congr fun i ↦ ?_
    rw [← inner_sub_right, real_inner_comm]
  have hzero₂ : Tendsto (fun i ↦ 2 * ⟪y (φ₂ i) - z₂, z₂ - z₁⟫_ℝ) atTop (𝓝 0) := by
    have hev := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hφ₂) (innerSL ℝ (z₂ - z₁))
    have hsub := (hev.sub_const ⟪z₂ - z₁, z₂⟫_ℝ).const_mul 2
    simp only [innerSL_apply_apply, sub_self, mul_zero] at hsub
    refine hsub.congr fun i ↦ ?_
    rw [← inner_sub_right, real_inner_comm]
  have heq₁ : q₂ ^ 2 - q₁ ^ 2 - ‖z₁ - z₂‖ ^ 2 = 0 :=
    tendsto_nhds_unique (hd₁.comp hφ₁_mono.tendsto_atTop) hzero₁
  have heq₂ : q₁ ^ 2 - q₂ ^ 2 - ‖z₁ - z₂‖ ^ 2 = 0 :=
    tendsto_nhds_unique (hd₂.comp hφ₂_mono.tendsto_atTop) hzero₂
  have hpos : 0 < ‖z₁ - z₂‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hne)
  linarith

end UniqueWeakCluster

/-! ### Weak Cluster Points in `zer A`, Asymptotic Regularity, and Projection Bounds -/

section ClusterAndConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Weak sequential cluster point inclusion `Ω((y_k)) ⊆ zer A` under either uniformly positive
step sizes with `y_k - J_{c_k A}(y_k) → 0` or `c_k → ∞` with `(y_k)` bounded and
`y_{k+t} - J_{c_k A}(y_k) → 0` (``). -/
theorem weakSeqClusterPts_subset_zeroSet {A : H → Set H} (hA : IsMaximalMonotone A)
    {y : ℕ → H} {c : ℕ → ℝ} (hc : ∀ k, 0 < c k)
    (hcond : (0 < ⨅ k, c k ∧ Tendsto (fun k ↦ y k - resolvent A (c k) (y k)) atTop (𝓝 0)) ∨
      (Tendsto c atTop atTop ∧ IsBounded (range y) ∧
        ∃ t : ℕ, Tendsto (fun k ↦ y (k + t) - resolvent A (c k) (y k)) atTop (𝓝 0))) :
    weakSeqClusterPts y ⊆ zeroSet A := by
  intro y_bar ⟨φ, hφ, hφ_lim⟩
  rcases hcond with ⟨hc_inf, hres_zero⟩ | ⟨hc_top, hy_bdd, t, hres_zero⟩
  · have hbdd_c : BddBelow (range c) := ⟨0, by rintro _ ⟨k, rfl⟩; exact (hc k).le⟩
    have hle : ∀ k, (⨅ i, c i) ≤ c k := fun k ↦ ciInf_le hbdd_c k
    have hnorm_res : Tendsto (fun i ↦ ‖y (φ i) - resolvent A (⨅ k, c k) (y (φ i))‖)
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun i ↦ 2 * ‖y (φ i) - resolvent A (c (φ i)) (y (φ i))‖)
          atTop (𝓝 0) := by
        simpa only [Function.comp_def, mul_zero] using
          ((tendsto_zero_iff_norm_tendsto_zero.mp (hres_zero.comp hφ.tendsto_atTop)).const_mul 2)
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) h0
      rw [norm_sub_rev (y (φ i)), norm_sub_rev (y (φ i))]
      exact norm_resolvent_seq_sub_le_two_mul hA hc_inf hle y (φ i)
    have hfix : Function.IsFixedPt (resolvent A (⨅ k, c k)) y_bar :=
      isFixedPt_of_tendsto_toWeakSpace_of_tendsto_sub_zero
        (hA.isFirmlyNonexpansive_resolvent hc_inf).lipschitzWith_one hφ_lim hnorm_res
    exact (hA.isFixedPt_resolvent_iff hc_inf).mp hfix
  · let k : ℕ → ℕ := fun i ↦ φ (i + t) - t
    have hk_add : ∀ i, k i + t = φ (i + t) := fun i ↦
      Nat.sub_add_cancel ((Nat.le_add_left t i).trans (hφ.id_le (i + t)))
    have hk_top : Tendsto k atTop atTop :=
      tendsto_atTop_mono (fun i ↦ Nat.le_sub_of_add_le (hφ.id_le (i + t))) tendsto_id
    have hj_weak : Tendsto (fun i ↦ toWeakSpace ℝ H (resolvent A (c (k i)) (y (k i))))
        atTop (𝓝 (toWeakSpace ℝ H y_bar)) := by
      have hsub_y : Tendsto (fun i ↦ toWeakSpace ℝ H (y (φ (i + t))))
          atTop (𝓝 (toWeakSpace ℝ H y_bar)) :=
        hφ_lim.comp (tendsto_add_atTop_nat t)
      have hdiff_zero :
          Tendsto (fun i ↦ toWeakSpace ℝ H (y (k i + t) - resolvent A (c (k i)) (y (k i))))
            atTop (𝓝 0) := by
        have h := ((toWeakSpaceCLM ℝ H).continuous.tendsto 0).comp (hres_zero.comp hk_top)
        rw [map_zero] at h
        exact h
      have hlim := hsub_y.sub hdiff_zero
      rw [sub_zero] at hlim
      refine hlim.congr fun i ↦ ?_
      rw [← map_sub, hk_add i, sub_sub_cancel]
    obtain ⟨R₁, hR₁⟩ := isBounded_iff_forall_norm_le.mp hy_bdd
    obtain ⟨R₂, hR₂⟩ := isBounded_iff_forall_norm_le.mp
      ((tendsto_zero_iff_norm_tendsto_zero.mp hres_zero).cauchySeq.isBounded_range)
    have hdiff_bdd : ∀ n, ‖y n - resolvent A (c n) (y n)‖ ≤ max 0 R₁ + max 0 R₁ + max 0 R₂ :=
      fun n ↦ by
        have hyn : ‖y n‖ ≤ max 0 R₁ := (hR₁ (y n) (mem_range_self n)).trans (le_max_right 0 R₁)
        have hynt : ‖y (n + t)‖ ≤ max 0 R₁ :=
          (hR₁ (y (n + t)) (mem_range_self (n + t))).trans (le_max_right 0 R₁)
        have hres_n : ‖y (n + t) - resolvent A (c n) (y n)‖ ≤ max 0 R₂ := by
          have := hR₂ ‖y (n + t) - resolvent A (c n) (y n)‖ (mem_range_self n)
          rw [Real.norm_of_nonneg (norm_nonneg _)] at this
          exact this.trans (le_max_right 0 R₂)
        calc ‖y n - resolvent A (c n) (y n)‖
            ≤ ‖y n - y (n + t)‖ + ‖y (n + t) - resolvent A (c n) (y n)‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ (‖y n‖ + ‖y (n + t)‖) + max 0 R₂ := add_le_add (norm_sub_le _ _) hres_n
          _ ≤ max 0 R₁ + max 0 R₁ + max 0 R₂ := by linarith
    let B : ℝ := max 0 R₁ + max 0 R₁ + max 0 R₂
    have hu_strong : Tendsto (fun i ↦ (c (k i))⁻¹ • (y (k i) - resolvent A (c (k i)) (y (k i))))
        atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun i ↦ (c (k i))⁻¹ * B) (fun i ↦ ?_) ?_
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hc (k i)).le)]
        exact mul_le_mul_of_nonneg_left (hdiff_bdd (k i)) (inv_nonneg.mpr (hc (k i)).le)
      · simpa only [Function.comp_def, zero_mul] using
          (tendsto_inv_atTop_zero.comp (hc_top.comp hk_top)).mul_const B
    exact hA.mem_of_tendsto_toWeakSpace_of_tendsto hj_weak hu_strong
      fun i ↦ hA.sub_resolvent_mem (hc (k i)) (y (k i))

/-- Convergence of `‖y_k - p‖` together with `y_{k+t} - J_{c_k A}(y_k) → 0` for `p ∈ zer A`
implies `y_k - J_{c_k A}(y_k) → 0` and `y_k - y_{k+t} → 0` (``). -/
theorem tendsto_sub_resolvent_zero {A : H → Set H} (hA : IsMaximalMonotone A)
    {c : ℕ → ℝ} (hc : ∀ k, 0 < c k) {p : H} (hp : p ∈ zeroSet A)
    {y : ℕ → H} {q : ℝ} (hlim : Tendsto (fun k ↦ ‖y k - p‖) atTop (𝓝 q))
    {t : ℕ} (ht : Tendsto (fun k ↦ y (k + t) - resolvent A (c k) (y k)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ y k - resolvent A (c k) (y k)) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ y k - y (k + t)) atTop (𝓝 0) := by
  have hp_fix : ∀ k, resolvent A (c k) p = p := fun k ↦
    (hA.isFixedPt_resolvent_iff (hc k)).mpr hp
  have hfirm : ∀ k, ‖resolvent A (c k) (y k) - p‖ ^ 2 + ‖y k - resolvent A (c k) (y k)‖ ^ 2 ≤
      ‖y k - p‖ ^ 2 := fun k ↦ by
    have h := (hA.isFirmlyNonexpansive_resolvent (hc k)) (y k) p
    rwa [hp_fix k, sub_self, sub_zero] at h
  have hsq_le : ∀ k, ‖y k - resolvent A (c k) (y k)‖ ^ 2 ≤
      (‖y k - p‖ ^ 2 - ‖y (k + t) - p‖ ^ 2) +
        ‖y (k + t) - resolvent A (c k) (y k)‖ * (‖y (k + t) - p‖ + ‖y k - p‖) := fun k ↦ by
    have h1 : ‖y k - resolvent A (c k) (y k)‖ ^ 2 - ‖y k - p‖ ^ 2 + ‖y (k + t) - p‖ ^ 2 ≤
        ‖y (k + t) - p‖ ^ 2 - ‖resolvent A (c k) (y k) - p‖ ^ 2 := by
      linarith [hfirm k]
    have h2 : ‖y (k + t) - p‖ ^ 2 - ‖resolvent A (c k) (y k) - p‖ ^ 2 =
        ⟪y (k + t) - resolvent A (c k) (y k),
          (y (k + t) - p) + (resolvent A (c k) (y k) - p)⟫_ℝ := by
      have hid1 : y (k + t) - resolvent A (c k) (y k) =
          (y (k + t) - p) - (resolvent A (c k) (y k) - p) := by abel
      rw [hid1, inner_sub_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq, real_inner_comm (resolvent A (c k) (y k) - p) (y (k + t) - p)]
      ring
    have hlip : ‖resolvent A (c k) (y k) - p‖ ≤ ‖y k - p‖ := by
      have h := (hA.isFirmlyNonexpansive_resolvent (hc k)).lipschitzWith_one.dist_le_mul (y k) p
      simpa [dist_eq_norm, hp_fix k] using h
    have h3 : ⟪y (k + t) - resolvent A (c k) (y k),
        (y (k + t) - p) + (resolvent A (c k) (y k) - p)⟫_ℝ ≤
        ‖y (k + t) - resolvent A (c k) (y k)‖ * (‖y (k + t) - p‖ + ‖y k - p‖) := by
      calc ⟪y (k + t) - resolvent A (c k) (y k),
            (y (k + t) - p) + (resolvent A (c k) (y k) - p)⟫_ℝ
          ≤ ‖y (k + t) - resolvent A (c k) (y k)‖ *
              ‖(y (k + t) - p) + (resolvent A (c k) (y k) - p)‖ := real_inner_le_norm _ _
        _ ≤ ‖y (k + t) - resolvent A (c k) (y k)‖ *
              (‖y (k + t) - p‖ + ‖resolvent A (c k) (y k) - p‖) :=
            mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
        _ ≤ ‖y (k + t) - resolvent A (c k) (y k)‖ * (‖y (k + t) - p‖ + ‖y k - p‖) :=
            mul_le_mul_of_nonneg_left (add_le_add le_rfl hlip) (norm_nonneg _)
    linarith
  have hlim_t : Tendsto (fun k ↦ ‖y (k + t) - p‖) atTop (𝓝 q) :=
    hlim.comp (tendsto_add_atTop_nat t)
  have hrhs : Tendsto (fun k ↦ (‖y k - p‖ ^ 2 - ‖y (k + t) - p‖ ^ 2) +
      ‖y (k + t) - resolvent A (c k) (y k)‖ * (‖y (k + t) - p‖ + ‖y k - p‖)) atTop (𝓝 0) := by
    have hdiff := (hlim.pow 2).sub (hlim_t.pow 2)
    rw [sub_self] at hdiff
    have hprod := (tendsto_zero_iff_norm_tendsto_zero.mp ht).mul (hlim_t.add hlim)
    rw [zero_mul] at hprod
    simpa only [add_zero] using hdiff.add hprod
  have hsq_zero : Tendsto (fun k ↦ ‖y k - resolvent A (c k) (y k)‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ sq_nonneg _) hsq_le hrhs
  have hnorm_zero : Tendsto (fun k ↦ ‖y k - resolvent A (c k) (y k)‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hsq_zero
  have hres : Tendsto (fun k ↦ y k - resolvent A (c k) (y k)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_zero
  have hy_diff : Tendsto (fun k ↦ y k - y (k + t)) atTop (𝓝 0) := by
    simpa only [sub_sub_sub_cancel_right, sub_zero] using hres.sub ht
  exact ⟨hres, hy_diff⟩

/-- Opial–Rockafellar–Eckstein weak convergence criterion (``):
if `C` is nonempty, `Ω((y_k)) ⊆ C`, and `lim_{k → ∞} ‖y_k - z‖` exists for every `z ∈ C`, then
`(y_k)` converges weakly to a point in `C`. -/
theorem tendsto_toWeakSpace_of_weakSeqClusterPts_subset {y : ℕ → H} {C : Set H} (hC : C.Nonempty)
    (hsub : weakSeqClusterPts y ⊆ C)
    (hlim : ∀ z ∈ C, ∃ q : ℝ, Tendsto (fun k ↦ ‖y k - z‖) atTop (𝓝 q)) :
    ∃ x_star ∈ C, Tendsto (fun k ↦ toWeakSpace ℝ H (y k)) atTop (𝓝 (toWeakSpace ℝ H x_star)) := by
  obtain ⟨z₀, hz₀⟩ := hC
  obtain ⟨q₀, hq₀⟩ := hlim z₀ hz₀
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hq₀.cauchySeq.isBounded_range
  have hy_bdd : IsBounded (range y) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨max 0 R + ‖z₀‖, ?_⟩
    rintro _ ⟨k, rfl⟩
    have hk : ‖y k - z₀‖ ≤ max 0 R := by
      have := hR ‖y k - z₀‖ (mem_range_self k)
      rw [Real.norm_of_nonneg (norm_nonneg _)] at this
      exact this.trans (le_max_right 0 R)
    calc ‖y k‖ = ‖(y k - z₀) + z₀‖ := by abel_nf
      _ ≤ ‖y k - z₀‖ + ‖z₀‖ := norm_add_le _ _
      _ ≤ max 0 R + ‖z₀‖ := add_le_add_left hk _
  obtain ⟨x_star, hx_cl⟩ := nonempty_weakSeqClusterPts_of_isBounded hy_bdd
  have hx_C : x_star ∈ C := hsub hx_cl
  have hsubsing : (weakSeqClusterPts y).Subsingleton :=
    subsingleton_weakSeqClusterPts fun z hz ↦ hlim z (hsub hz)
  have hcomp : IsCompact (closure (toWeakSpace ℝ H '' range y)) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded
      surjective_inclusionInDoubleDual_hilbert hy_bdd
  refine ⟨x_star, hx_C, tendsto_of_subseq_tendsto fun ν hν ↦ ?_⟩
  obtain ⟨σ, hσ, hνσ⟩ := strictMono_subseq_of_tendsto_atTop hν
  obtain ⟨z, τ, hτ, hlim_z⟩ := TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp
    (u := fun k ↦ y (ν (σ k))) fun k ↦ mem_range_self _
  have hz_cl : z ∈ weakSeqClusterPts y := ⟨fun k ↦ ν (σ (τ k)), hνσ.comp hτ, hlim_z⟩
  have hz_eq : z = x_star := hsubsing hz_cl hx_cl
  exact ⟨fun k ↦ σ (τ k), hz_eq ▸ hlim_z⟩

/-- Variational `limsup` projection inequality (``): if `(y_k)` is a
bounded sequence with `Ω((y_k)) ⊆ zer A`, then
`limsup_{k → ∞} ⟪u - P_{zer A} u, y_k - P_{zer A} u⟫ ≤ 0`. -/
theorem limsup_inner_nearestPointProj_zeroSet_le_zero {A : H → Set H} (hA : IsMaximalMonotone A)
    {y : ℕ → H} (hy_bdd : IsBounded (range y)) (hsub : weakSeqClusterPts y ⊆ zeroSet A) (u : H) :
    limsup (fun k ↦ ⟪u - nearestPointProj (zeroSet A) u, y k - nearestPointProj (zeroSet A) u⟫_ℝ)
      atTop ≤ 0 := by
  obtain ⟨z₀, hz₀⟩ := nonempty_weakSeqClusterPts_of_isBounded hy_bdd
  have hzer : (zeroSet A).Nonempty := ⟨z₀, hsub hz₀⟩
  set p : H := nearestPointProj (zeroSet A) u
  let f : ℕ → ℝ := fun k ↦ ⟪u - p, y k - p⟫_ℝ
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hy_bdd
  let B : ℝ := ‖u - p‖ * (max 0 R + ‖p‖)
  have hf_bd : ∀ k, -B ≤ f k ∧ f k ≤ B := fun k ↦ by
    have hyk : ‖y k‖ ≤ max 0 R := (hR (y k) (mem_range_self k)).trans (le_max_right 0 R)
    have hnorm : ‖y k - p‖ ≤ max 0 R + ‖p‖ := (norm_sub_le _ _).trans (add_le_add_left hyk _)
    have habs : |f k| ≤ B := (abs_real_inner_le_norm (u - p) (y k - p)).trans
      (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _))
    exact abs_le.mp habs
  have hev_eps : ∀ ε > (0 : ℝ), ∀ᶠ k in atTop, f k ≤ ε := fun ε hε ↦ by
    by_contra hnot
    have hfreq : ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ ε < f k := by
      intro N
      by_contra hnone
      apply hnot
      refine eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
      by_contra hlt
      exact hnone ⟨k, hk, not_le.mp hlt⟩
    let step : ℕ → {k : ℕ // ε < f k} := Nat.rec
      ⟨(hfreq 0).choose, (hfreq 0).choose_spec.2⟩
      fun _ prev ↦ ⟨(hfreq (prev.1 + 1)).choose, (hfreq (prev.1 + 1)).choose_spec.2⟩
    let φ : ℕ → ℕ := fun i ↦ (step i).1
    have hφ_lt : ∀ i, φ i < φ (i + 1) := fun i ↦
      Nat.lt_of_succ_le (hfreq ((step i).1 + 1)).choose_spec.1
    have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ hφ_lt
    have hφ_bdd : IsBounded (range fun i ↦ y (φ i)) :=
      hy_bdd.subset (fun _ ⟨i, hi⟩ ↦ hi ▸ mem_range_self (φ i))
    obtain ⟨y_bar, ψ, hψ, hy_weak⟩ := nonempty_weakSeqClusterPts_of_isBounded hφ_bdd
    have hy_bar_mem : y_bar ∈ zeroSet A := hsub ⟨fun j ↦ φ (ψ j), hφ_mono.comp hψ, hy_weak⟩
    have hf_lim : Tendsto (fun j ↦ f (φ (ψ j))) atTop (𝓝 ⟪u - p, y_bar - p⟫_ℝ) := by
      have hev := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hy_weak)
        (innerSL ℝ (u - p))
      simpa only [f, innerSL_apply_apply, inner_sub_right] using
        hev.sub (tendsto_const_nhds (x := ⟪u - p, p⟫_ℝ))
    have hnormal : ⟪u - p, y_bar - p⟫_ℝ ≤ 0 :=
      (sub_mem_convexNormalCone_of_nearestPointProj hzer hA.isClosed_zeroSet
        hA.convex_zeroSet u).2 y_bar hy_bar_mem
    have hge_eps : ε ≤ ⟪u - p, y_bar - p⟫_ℝ :=
      ge_of_tendsto hf_lim (Eventually.of_forall fun j ↦ ((step (ψ j)).2).le)
    linarith
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop f :=
    isCoboundedUnder_le_of_le atTop fun k ↦ (hf_bd k).1
  by_contra hgt
  rw [not_le] at hgt
  set L : ℝ := limsup f atTop
  have hle : L ≤ L / 2 := limsup_le_of_le hcobdd (hev_eps (L / 2) (half_pos hgt))
  linarith

end ClusterAndConvergence

end Papers.arxiv_2110_07015
