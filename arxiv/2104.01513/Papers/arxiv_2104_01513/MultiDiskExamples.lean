module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haixia Li, "Finite time blow-up for the
   heat flow of H-surface with constant mean curvature", arXiv:2104.01513v1,
   https://arxiv.org/abs/2104.01513v1. Original paper copyright (c) 2021 Haixia Li, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_01513.BlowUpTheorem
public import Papers.arxiv_2104_01513.Defs
public import Papers.arxiv_2104_01513.Examples

import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary

/-!
# Multi-Disk Construction for Remark 2.1

This module constructs disjoint unions `Ω_N = ⋃_{k < N} B₁(3k e₁) ⊆ ℝ²` of `N` unit disks and
superpositions of translated smooth Hopf-type bubbles in `H¹₀(Ω_N; ℝ³)` to prove the remaining
direction of Remark 2.1 (`remark_2_1_initial_not_implies_huang`): the subcritical energy condition
`E(u₀) < (λ₁ / 6) ‖u₀‖₂²` (`\eqref{initial}`) does not imply the blow-up criterion
`E(u₀) < 4π / (3 H₀²)` of Huang–Tan–Wang (2011).

## Main declarations

* `Papers.«arxiv-2104.01513».remark_2_1_initial_not_implies_huang`: Remark 2.1 (subcritical energy
  vs. Huang–Tan–Wang).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2104_01513

open Bornology Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace Topology

/-! ### 1. Disjoint Union of `N` Unit Disks and Translated Bubble Superposition -/

private def diskCenter (k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 0 (3 * (k : ℝ))

private def shiftedDisk (k : ℕ) : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨Metric.ball (diskCenter k) 1, Metric.isOpen_ball⟩

private def multiDisk2D (N : ℕ) : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨⋃ k ∈ Finset.range N, Metric.ball (diskCenter k) 1,
    isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball⟩

private lemma coe_multiDisk2D (N : ℕ) :
    (multiDisk2D N : Set (EuclideanSpace ℝ (Fin 2))) =
      ⋃ k ∈ Finset.range N, Metric.ball (diskCenter k) 1 := rfl

private lemma multiDisk2D_isBounded (N : ℕ) :
    Bornology.IsBounded (multiDisk2D N : Set (EuclideanSpace ℝ (Fin 2))) := by
  refine isBounded_iff_forall_norm_le.2 ⟨3 * (N : ℝ) + 1, fun x hx ↦ ?_⟩
  obtain ⟨k, hk, hxk⟩ := Set.mem_iUnion₂.1 hx
  rw [Metric.mem_ball, dist_eq_norm] at hxk
  have hk_lt : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Finset.mem_range.1 hk).le
  have hdk : ‖diskCenter k‖ ≤ 3 * (N : ℝ) := by
    rw [diskCenter, PiLp.norm_single, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    linarith
  have htri : ‖x‖ ≤ ‖x - diskCenter k‖ + ‖diskCenter k‖ := by
    simpa using norm_add_le (x - diskCenter k) (diskCenter k)
  linarith

private lemma multiDisk2D_nonempty {N : ℕ} (hN : 1 ≤ N) :
    (multiDisk2D N : Set (EuclideanSpace ℝ (Fin 2))).Nonempty :=
  ⟨diskCenter 0, mem_biUnion (Finset.mem_range.2 hN) (Metric.mem_ball_self zero_lt_one)⟩

private lemma dist_diskCenter_ge {j k : ℕ} (hjk : j ≠ k) :
    3 ≤ dist (diskCenter j) (diskCenter k) := by
  have hsub : diskCenter j - diskCenter k =
      EuclideanSpace.single 0 (3 * (j : ℝ) - 3 * (k : ℝ)) := by
    ext i
    fin_cases i <;> simp [diskCenter]
  rw [dist_eq_norm, hsub, PiLp.norm_single, Real.norm_eq_abs]
  have habs : (1 : ℝ) ≤ |(j : ℝ) - (k : ℝ)| := by
    rcases lt_trichotomy j k with hlt | rfl | hgt
    · have h1 : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
      rw [abs_of_neg (by linarith)]
      linarith
    · exact absurd rfl hjk
    · have h1 : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hgt
      rw [abs_of_pos (by linarith)]
      linarith
  have hmul : 3 * ((j : ℝ) - (k : ℝ)) = 3 * (j : ℝ) - 3 * (k : ℝ) := by ring
  rw [← hmul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  linarith

private lemma disjoint_shiftedDisk {j k : ℕ} (hjk : j ≠ k) :
    Disjoint (Metric.ball (diskCenter j) 1) (Metric.ball (diskCenter k) 1) := by
  refine Metric.ball_disjoint_ball ?_
  linarith [dist_diskCenter_ge hjk]

private def shiftIso (k : ℕ) : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  AffineIsometryEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin 2)) (-diskCenter k)

private lemma shift_preimage_unitDisk2D (k : ℕ) :
    (shiftedDisk k : Set (EuclideanSpace ℝ (Fin 2))) =
      (shiftIso k) ⁻¹' (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))) := by
  ext x
  simp [shiftedDisk, unitDisk2D, shiftIso, Metric.mem_ball, dist_eq_norm, vadd_eq_add,
    sub_eq_add_neg, add_comm]

private lemma shift_symm_preimage_shiftedDisk (k : ℕ) :
    (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))) =
      (shiftIso k).symm ⁻¹' (shiftedDisk k : Set (EuclideanSpace ℝ (Fin 2))) := by
  ext x
  have h1 : (shiftIso k) ((shiftIso k).symm x) = x := (shiftIso k).apply_symm_apply x
  have h2 : (shiftIso k) ((shiftIso k).symm x) = -diskCenter k + (shiftIso k).symm x := rfl
  have h3 : -diskCenter k + (shiftIso k).symm x = x := h2.symm.trans h1
  have hsymm : (shiftIso k).symm x - diskCenter k = x := by
    calc (shiftIso k).symm x - diskCenter k
        = -diskCenter k + (shiftIso k).symm x := by abel
      _ = x := h3
  simp [shiftedDisk, unitDisk2D, Metric.mem_ball, dist_eq_norm, hsymm]

private def shiftedBubbleNeg (k : ℕ) : H10Vec3 (shiftedDisk k) :=
  WithLp.toLp 2 fun i : Fin 3 ↦
    ⟨TauCeti.W1p.compAffineIsometryEquivL (shiftIso k)
        (shift_preimage_unitDisk2D k) (bubbleNegSob i : TauCeti.W1p volume unitDisk2D 2),
      TauCeti.W1p.compAffineIsometryEquivL_mem_w1p0Submodule (shiftIso k)
        (shift_preimage_unitDisk2D k) (bubbleNegSob i).property⟩

private lemma shiftedDisk_le_multiDisk2D {N k : ℕ} (hk : k ∈ Finset.range N) :
    shiftedDisk k ≤ multiDisk2D N :=
  fun _ hx ↦ mem_biUnion hk hx

private def multiBubbleNegSob (N : ℕ) : H10Vec3 (multiDisk2D N) :=
  ∑ k ∈ Finset.attach (Finset.range N),
    WithLp.toLp 2 fun i : Fin 3 ↦
      TauCeti.W1p0.extendByZeroL (shiftedDisk_le_multiDisk2D k.2) (shiftedBubbleNeg k.1 i)

private lemma multiBubbleNegSob_coord (N : ℕ) (i : Fin 3) :
    (multiBubbleNegSob N i : TauCeti.W1p volume (multiDisk2D N) 2) =
      ∑ k ∈ Finset.attach (Finset.range N),
        (TauCeti.W1p0.extendByZeroL (shiftedDisk_le_multiDisk2D k.2)
          (shiftedBubbleNeg k.1 i) : TauCeti.W1p volume (multiDisk2D N) 2) := by
  have hsum : ∀ {ι : Type} (s : Finset ι) (f : ι → H10Vec3 (multiDisk2D N)),
      (∑ k ∈ s, f k).ofLp i = ∑ k ∈ s, (f k).ofLp i := by
    intro ι s f
    induction s using Finset.cons_induction_on with
    | empty => rfl
    | @cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      exact congrArg ((f a).ofLp i + ·) ih
  have h1 : (multiBubbleNegSob N).ofLp i =
      ∑ k ∈ Finset.attach (Finset.range N),
        TauCeti.W1p0.extendByZeroL (shiftedDisk_le_multiDisk2D k.2) (shiftedBubbleNeg k.1 i) :=
    hsum (Finset.attach (Finset.range N))
      (fun k : {x // x ∈ Finset.range N} ↦ WithLp.toLp 2 fun j : Fin 3 ↦
        TauCeti.W1p0.extendByZeroL (shiftedDisk_le_multiDisk2D k.2) (shiftedBubbleNeg k.1 j))
  rw [h1]
  exact map_sum (TauCeti.w1p0Submodule volume (multiDisk2D N) 2).subtype
    (fun k : {x // x ∈ Finset.range N} ↦
      TauCeti.W1p0.extendByZeroL (shiftedDisk_le_multiDisk2D k.2) (shiftedBubbleNeg k.1 i))
    (Finset.attach (Finset.range N))

private lemma norm_value_shiftedBubbleNeg (k : ℕ) (i : Fin 3) :
    ‖TauCeti.W1p.value (shiftedBubbleNeg k i : TauCeti.W1p volume (shiftedDisk k) 2)‖ =
      ‖TauCeti.W1p.value (bubbleNegSob i : TauCeti.W1p volume unitDisk2D 2)‖ := by
  let g := shiftIso k
  have hval_ae := TauCeti.W1p.value_compAffineIsometryEquivL_ae g (shift_preimage_unitDisk2D k)
    (bubbleNegSob i : TauCeti.W1p volume unitDisk2D 2)
  have hg_mp : MeasurePreserving g volume volume := by
    simpa [g, shiftIso, vadd_eq_add, add_comm] using
      (measurePreserving_add_right volume (-diskCenter k))
  have hint1 : ∫ x in (shiftedDisk k : Set (EuclideanSpace ℝ (Fin 2))),
      (TauCeti.W1p.value (shiftedBubbleNeg k i : TauCeti.W1p volume (shiftedDisk k) 2) x) ^ 2 =
      ∫ x in (shiftedDisk k : Set (EuclideanSpace ℝ (Fin 2))),
        (TauCeti.W1p.value (bubbleNegSob i : TauCeti.W1p volume unitDisk2D 2) (g x)) ^ 2 :=
    integral_congr_ae (hval_ae.mono fun x hx ↦ by dsimp only [shiftedBubbleNeg]; rw [hx])
  have hint2 : ∫ x in (shiftedDisk k : Set (EuclideanSpace ℝ (Fin 2))),
      (TauCeti.W1p.value (bubbleNegSob i : TauCeti.W1p volume unitDisk2D 2) (g x)) ^ 2 =
      ∫ y in (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))),
        (TauCeti.W1p.value (bubbleNegSob i : TauCeti.W1p volume unitDisk2D 2) y) ^ 2 := by
    rw [shift_preimage_unitDisk2D k]
    exact hg_mp.setIntegral_preimage_emb g.toHomeomorph.measurableEmbedding
      (fun y ↦ (TauCeti.W1p.value (bubbleNegSob i : TauCeti.W1p volume unitDisk2D 2) y) ^ 2)
      (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))
  have hsq_eq :
      ‖TauCeti.W1p.value (shiftedBubbleNeg k i : TauCeti.W1p volume (shiftedDisk k) 2)‖ ^ 2 =
      ‖TauCeti.W1p.value (bubbleNegSob i : TauCeti.W1p volume unitDisk2D 2)‖ ^ 2 := by
    rw [← TauCeti.W1p.integral_value_sq_eq_norm_value_sq,
      ← TauCeti.W1p.integral_value_sq_eq_norm_value_sq, hint1, hint2]
  have hn1 : 0 ≤ ‖TauCeti.W1p.value
      (shiftedBubbleNeg k i : TauCeti.W1p volume (shiftedDisk k) 2)‖ :=
    norm_nonneg _
  have hn2 : 0 ≤ ‖TauCeti.W1p.value
      (bubbleNegSob i : TauCeti.W1p volume unitDisk2D 2)‖ :=
    norm_nonneg _
  nlinarith

private lemma norm_gradient_shiftedBubbleNeg (k : ℕ) (i : Fin 3) :
    ‖TauCeti.W1p.gradient (shiftedBubbleNeg k i : TauCeti.W1p volume (shiftedDisk k) 2)‖ =
      ‖TauCeti.W1p.gradient (bubbleNegSob i : TauCeti.W1p volume unitDisk2D 2)‖ := by
  let g := shiftIso k
  have hgrad_ae := TauCeti.W1p.gradient_compAffineIsometryEquivL_ae g (shift_preimage_unitDisk2D k)
    (bubbleNegSob i : TauCeti.W1p volume unitDisk2D 2)
  have hg_mp : MeasurePreserving g volume volume := by
    simpa [g, shiftIso, vadd_eq_add, add_comm] using
      (measurePreserving_add_right volume (-diskCenter k))
  have hint1 : ∫ x in (shiftedDisk k : Set (EuclideanSpace ℝ (Fin 2))),
      ‖TauCeti.W1p.gradient (shiftedBubbleNeg k i :
        TauCeti.W1p volume (shiftedDisk k) 2) x‖ ^ 2 =
      ∫ x in (shiftedDisk k : Set (EuclideanSpace ℝ (Fin 2))),
        ‖TauCeti.W1p.gradient (bubbleNegSob i :
          TauCeti.W1p volume unitDisk2D 2) (g x)‖ ^ 2 :=
    integral_congr_ae (hgrad_ae.mono fun x hx ↦ by
      dsimp only [shiftedBubbleNeg]; rw [hx, LinearIsometryEquiv.norm_map])
  have hint2 : ∫ x in (shiftedDisk k : Set (EuclideanSpace ℝ (Fin 2))),
      ‖TauCeti.W1p.gradient (bubbleNegSob i :
        TauCeti.W1p volume unitDisk2D 2) (g x)‖ ^ 2 =
      ∫ y in (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))),
        ‖TauCeti.W1p.gradient (bubbleNegSob i :
          TauCeti.W1p volume unitDisk2D 2) y‖ ^ 2 := by
    rw [shift_preimage_unitDisk2D k]
    exact hg_mp.setIntegral_preimage_emb g.toHomeomorph.measurableEmbedding
      (fun y ↦ ‖TauCeti.W1p.gradient (bubbleNegSob i : TauCeti.W1p volume unitDisk2D 2) y‖ ^ 2)
      (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))
  have hsq_eq : ‖TauCeti.W1p.gradient (shiftedBubbleNeg k i :
      TauCeti.W1p volume (shiftedDisk k) 2)‖ ^ 2 =
      ‖TauCeti.W1p.gradient (bubbleNegSob i : TauCeti.W1p volume unitDisk2D 2)‖ ^ 2 := by
    rw [← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq,
      ← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq, hint1, hint2]
  have hn1 : 0 ≤ ‖TauCeti.W1p.gradient
      (shiftedBubbleNeg k i : TauCeti.W1p volume (shiftedDisk k) 2)‖ :=
    norm_nonneg _
  have hn2 : 0 ≤ ‖TauCeti.W1p.gradient
      (bubbleNegSob i : TauCeti.W1p volume unitDisk2D 2)‖ :=
    norm_nonneg _
  nlinarith

private lemma shiftedBubbleNeg_val_ae (k : ℕ) (i : Fin 3) :
    (TauCeti.W1p.value (shiftedBubbleNeg k i : TauCeti.W1p volume (shiftedDisk k) 2) :
      EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict (shiftedDisk k)]
      fun y ↦ bubbleNeg (y - diskCenter k) i := by
  let g := shiftIso k
  have h1 := TauCeti.W1p.value_compAffineIsometryEquivL_ae g (shift_preimage_unitDisk2D k)
    (bubbleNegSob i : TauCeti.W1p volume unitDisk2D 2)
  have hmp : MeasurePreserving g (volume.restrict (shiftedDisk k))
      (volume.restrict unitDisk2D) := by
    have hmp0 : MeasurePreserving g volume volume := by
      simpa [g, shiftIso, vadd_eq_add, add_comm] using
        (measurePreserving_add_right volume (-diskCenter k))
    rw [shift_preimage_unitDisk2D k]
    exact hmp0.restrict_preimage_emb g.toHomeomorph.measurableEmbedding _
  have h2 := hmp.quasiMeasurePreserving.ae_eq_comp (bubbleNegSob_ae i)
  filter_upwards [h1, h2] with y hy1 hy2
  change (TauCeti.W1p.value
    (shiftedBubbleNeg k i : TauCeti.W1p volume (shiftedDisk k) 2)) y = _ at hy1
  dsimp only [Function.comp_apply] at hy2
  rw [hy1, hy2]
  simp [g, shiftIso, vadd_eq_add, sub_eq_add_neg, add_comm]

private lemma lp_sum_coeFn_ae {E : Type*} [NormedAddCommGroup E]
    {μ : Measure (EuclideanSpace ℝ (Fin 2))} {ι : Type*} (s : Finset ι) (f : ι → Lp E 2 μ) :
    ((∑ k ∈ s, f k : Lp E 2 μ) : EuclideanSpace ℝ (Fin 2) → E) =ᵐ[μ]
      fun x ↦ ∑ k ∈ s, f k x := by
  induction s using Finset.cons_induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero E 2 μ] with x hx
    simpa using hx
  | @cons a s ha ih =>
    simp only [Finset.sum_cons]
    filter_upwards [Lp.coeFn_add (f a) (∑ k ∈ s, f k), ih] with x hx1 hx2
    rw [hx1, Pi.add_apply, hx2]

private lemma l2NormSq_multiBubbleNegSob (N : ℕ) :
    l2NormSq (multiBubbleNegSob N) = (N : ℝ) * l2NormSq bubbleNegSob := by
  rw [l2NormSq_def, l2NormSq_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← TauCeti.W1p.integral_value_sq_eq_norm_value_sq]
  let fw := fun k : {x // x ∈ Finset.range N} ↦
    (TauCeti.W1p0.extendByZeroL (shiftedDisk_le_multiDisk2D k.2)
      (shiftedBubbleNeg k.1 i) : TauCeti.W1p volume (multiDisk2D N) 2)
  let fv := fun k : {x // x ∈ Finset.range N} ↦ TauCeti.W1p.value (fw k)
  have hval_sum :
      (TauCeti.W1p.value (multiBubbleNegSob N i : TauCeti.W1p volume (multiDisk2D N) 2) :
        EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict (multiDisk2D N)]
      fun x ↦ ∑ k ∈ Finset.attach (Finset.range N), fv k x := by
    have hlin : (TauCeti.W1p.value (multiBubbleNegSob N i : TauCeti.W1p volume (multiDisk2D N) 2)) =
        ∑ k ∈ Finset.attach (Finset.range N), fv k := by
      rw [multiBubbleNegSob_coord]
      dsimp only [fv, fw]
      simp only [← TauCeti.W1p.valueL_apply]
      exact map_sum (TauCeti.W1p.valueL (mu := volume) (Omega := multiDisk2D N) (p := 2))
        fw (Finset.attach (Finset.range N))
    rw [hlin]
    exact lp_sum_coeFn_ae (E := ℝ) (Finset.attach (Finset.range N)) fv
  have hterm_ae (k : {x // x ∈ Finset.range N}) :
      (fv k : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict (multiDisk2D N)]
      (shiftedDisk k.1 : Set (EuclideanSpace ℝ (Fin 2))).indicator
        (TauCeti.W1p.value (shiftedBubbleNeg k.1 i : TauCeti.W1p volume (shiftedDisk k.1) 2)) := by
    dsimp only [fv, fw]
    rw [TauCeti.W1p0.value_extendByZeroL]
    exact TauCeti.coeFn_extendByZeroLpₗᵢ _ _ _ _
  have hsq_sum : (fun x ↦
      (TauCeti.W1p.value (multiBubbleNegSob N i : TauCeti.W1p volume (multiDisk2D N) 2) x) ^ 2)
      =ᵐ[volume.restrict (multiDisk2D N)]
      fun x ↦ ∑ k ∈ Finset.attach (Finset.range N),
        ((shiftedDisk k.1 : Set (EuclideanSpace ℝ (Fin 2))).indicator
          (TauCeti.W1p.value
            (shiftedBubbleNeg k.1 i : TauCeti.W1p volume (shiftedDisk k.1) 2)) x) ^ 2 := by
    filter_upwards [hval_sum, ae_all_iff.2 hterm_ae] with x h1 h2
    rw [h1]
    have hrew : ∑ k ∈ Finset.attach (Finset.range N), fv k x =
        ∑ k ∈ Finset.attach (Finset.range N),
          (shiftedDisk k.1 : Set (EuclideanSpace ℝ (Fin 2))).indicator
            (TauCeti.W1p.value
              (shiftedBubbleNeg k.1 i : TauCeti.W1p volume (shiftedDisk k.1) 2)) x :=
      Finset.sum_congr rfl fun k _ ↦ h2 k
    rw [hrew]
    by_cases hx_any : ∃ k ∈ Finset.attach (Finset.range N),
        x ∈ (shiftedDisk k.1 : Set (EuclideanSpace ℝ (Fin 2)))
    · obtain ⟨k₀, hk₀, hxk₀⟩ := hx_any
      have hzero_other : ∀ k ∈ Finset.attach (Finset.range N), k ≠ k₀ →
          (shiftedDisk k.1 : Set (EuclideanSpace ℝ (Fin 2))).indicator
            (TauCeti.W1p.value (shiftedBubbleNeg k.1 i :
              TauCeti.W1p volume (shiftedDisk k.1) 2)) x = 0 := by
        intro k _ hne
        have hne_val : k.1 ≠ k₀.1 := fun h ↦ hne (Subtype.ext h)
        have hnot : x ∉ (shiftedDisk k.1 : Set (EuclideanSpace ℝ (Fin 2))) :=
          (disjoint_shiftedDisk hne_val).notMem_of_mem_right hxk₀
        exact Set.indicator_of_notMem hnot _
      rw [Finset.sum_eq_single k₀ hzero_other (fun h ↦ absurd hk₀ h),
        Finset.sum_eq_single k₀ (fun k hk hne ↦ by rw [hzero_other k hk hne, zero_pow two_ne_zero])
          (fun h ↦ absurd hk₀ h)]
    · push Not at hx_any
      have hall0 : ∀ k ∈ Finset.attach (Finset.range N),
          (shiftedDisk k.1 : Set (EuclideanSpace ℝ (Fin 2))).indicator
            (TauCeti.W1p.value (shiftedBubbleNeg k.1 i :
              TauCeti.W1p volume (shiftedDisk k.1) 2)) x = 0 :=
        fun k hk ↦ Set.indicator_of_notMem (hx_any k hk) _
      have hsum2 : ∑ k ∈ Finset.attach (Finset.range N),
          ((shiftedDisk k.1 : Set (EuclideanSpace ℝ (Fin 2))).indicator
            (TauCeti.W1p.value (shiftedBubbleNeg k.1 i :
              TauCeti.W1p volume (shiftedDisk k.1) 2)) x) ^ 2 = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by rw [hall0 k hk, zero_pow two_ne_zero]
      rw [Finset.sum_eq_zero hall0, zero_pow two_ne_zero, hsum2]
  rw [integral_congr_ae hsq_sum]
  let μN : Measure (EuclideanSpace ℝ (Fin 2)) :=
    volume.restrict (multiDisk2D N : Set (EuclideanSpace ℝ (Fin 2)))
  let term_v := fun (k : {x // x ∈ Finset.range N}) (x : EuclideanSpace ℝ (Fin 2)) ↦
    ((shiftedDisk k.1 : Set (EuclideanSpace ℝ (Fin 2))).indicator
      (TauCeti.W1p.value (shiftedBubbleNeg k.1 i :
        TauCeti.W1p volume (shiftedDisk k.1) 2)) x) ^ 2
  have hint_ind (k : {x // x ∈ Finset.range N}) : Integrable (term_v k) μN := by
    have hv_lp : MemLp (fv k : EuclideanSpace ℝ (Fin 2) → ℝ) 2 μN := Lp.memLp _
    have h1 := (memLp_two_iff_integrable_sq (μ := μN) hv_lp.aestronglyMeasurable).1 hv_lp
    exact h1.congr ((hterm_ae k).mono fun x hx ↦ by dsimp only [term_v]; rw [hx])
  have hint_sum : ∀ s : Finset {x // x ∈ Finset.range N},
      Integrable (fun x ↦ ∑ k ∈ s, term_v k x) μN := by
    intro s
    induction s using Finset.cons_induction_on with
    | empty => simp
    | @cons b t hb iht =>
      simp_rw [Finset.sum_cons]
      exact (hint_ind b).add iht
  have heach (k : {x // x ∈ Finset.range N}) :
      ∫ x, term_v k x ∂μN =
      ‖TauCeti.W1p.value (bubbleNegSob i : TauCeti.W1p volume unitDisk2D 2)‖ ^ 2 := by
    have hsq_ind : term_v k =
        (shiftedDisk k.1 : Set (EuclideanSpace ℝ (Fin 2))).indicator
          (fun x ↦ (TauCeti.W1p.value (shiftedBubbleNeg k.1 i :
            TauCeti.W1p volume (shiftedDisk k.1) 2) x) ^ 2) := by
      ext x; dsimp only [term_v]
      by_cases hx : x ∈ (shiftedDisk k.1 : Set (EuclideanSpace ℝ (Fin 2))) <;> simp [hx]
    dsimp only [μN]
    rw [hsq_ind, setIntegral_indicator (shiftedDisk k.1).isOpen.measurableSet,
      Set.inter_eq_right.2 (shiftedDisk_le_multiDisk2D k.2),
      TauCeti.W1p.integral_value_sq_eq_norm_value_sq, norm_value_shiftedBubbleNeg]
  have hsum_int : ∀ s : Finset {x // x ∈ Finset.range N},
      ∫ x, (∑ k ∈ s, term_v k x) ∂μN =
      (s.card : ℝ) *
        ‖TauCeti.W1p.value (bubbleNegSob i : TauCeti.W1p volume unitDisk2D 2)‖ ^ 2 := by
    intro s
    induction s using Finset.cons_induction_on with
    | empty => simp
    | @cons a s' ha ih =>
      simp_rw [Finset.sum_cons]
      rw [integral_add (hint_ind a) (hint_sum s'), heach a, ih, Finset.card_cons, Nat.cast_succ]
      ring
  exact (hsum_int (Finset.attach (Finset.range N))).trans (by simp)

private lemma dirichletNormSq_multiBubbleNegSob_hsq_sum (N : ℕ) (i : Fin 3) :
    (fun x ↦ ‖TauCeti.W1p.gradient
      (multiBubbleNegSob N i : TauCeti.W1p volume (multiDisk2D N) 2) x‖ ^ 2)
      =ᵐ[volume.restrict (multiDisk2D N)]
      fun x ↦ ∑ k ∈ Finset.attach (Finset.range N),
        ‖(shiftedDisk k.1 : Set (EuclideanSpace ℝ (Fin 2))).indicator
          (TauCeti.W1p.gradient (shiftedBubbleNeg k.1 i :
            TauCeti.W1p volume (shiftedDisk k.1) 2)) x‖ ^ 2 := by
  let fw := fun k : {x // x ∈ Finset.range N} ↦
    (TauCeti.W1p0.extendByZeroL (shiftedDisk_le_multiDisk2D k.2)
      (shiftedBubbleNeg k.1 i) : TauCeti.W1p volume (multiDisk2D N) 2)
  let fg := fun k : {x // x ∈ Finset.range N} ↦ TauCeti.W1p.gradient (fw k)
  have hgrad_sum : TauCeti.W1p.gradient
      (multiBubbleNegSob N i : TauCeti.W1p volume (multiDisk2D N) 2) =
      ∑ k ∈ Finset.attach (Finset.range N), fg k := by
    rw [multiBubbleNegSob_coord]
    dsimp only [fg, fw]
    simp only [← TauCeti.W1p.gradientL_apply]
    exact map_sum (TauCeti.W1p.gradientL (mu := volume) (Omega := multiDisk2D N) (p := 2))
      fw (Finset.attach (Finset.range N))
  have hterm (k : {x // x ∈ Finset.range N}) :
      (fg k : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        =ᵐ[volume.restrict (multiDisk2D N)]
      (shiftedDisk k.1 : Set (EuclideanSpace ℝ (Fin 2))).indicator
        (TauCeti.W1p.gradient (shiftedBubbleNeg k.1 i :
          TauCeti.W1p volume (shiftedDisk k.1) 2)) := by
    dsimp only [fg, fw]
    rw [TauCeti.W1p0.gradient_extendByZeroL]
    exact TauCeti.coeFn_extendByZeroLpₗᵢ _ _ _ _
  have hgrad_ae : (TauCeti.W1p.gradient
      (multiBubbleNegSob N i : TauCeti.W1p volume (multiDisk2D N) 2) :
      EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =ᵐ[volume.restrict (multiDisk2D N)]
      fun x ↦ ∑ k ∈ Finset.attach (Finset.range N),
        (shiftedDisk k.1 : Set (EuclideanSpace ℝ (Fin 2))).indicator
          (TauCeti.W1p.gradient (shiftedBubbleNeg k.1 i :
            TauCeti.W1p volume (shiftedDisk k.1) 2)) x := by
    rw [hgrad_sum]
    filter_upwards [lp_sum_coeFn_ae (E := EuclideanSpace ℝ (Fin 2))
        (Finset.attach (Finset.range N)) fg,
      ae_all_iff.2 hterm] with x h1 h2
    rw [h1]
    exact Finset.sum_congr rfl fun k _ ↦ h2 k
  filter_upwards [hgrad_ae] with x hx
  rw [hx]
  by_cases hx_any : ∃ k ∈ Finset.attach (Finset.range N),
      x ∈ (shiftedDisk k.1 : Set (EuclideanSpace ℝ (Fin 2)))
  · obtain ⟨k₀, hk₀, hxk₀⟩ := hx_any
    have hzero_other : ∀ k ∈ Finset.attach (Finset.range N), k ≠ k₀ →
        (shiftedDisk k.1 : Set (EuclideanSpace ℝ (Fin 2))).indicator
          (TauCeti.W1p.gradient (shiftedBubbleNeg k.1 i :
            TauCeti.W1p volume (shiftedDisk k.1) 2)) x = 0 := by
      intro k _ hne
      have hne_val : k.1 ≠ k₀.1 := fun h ↦ hne (Subtype.ext h)
      have hnot : x ∉ (shiftedDisk k.1 : Set (EuclideanSpace ℝ (Fin 2))) :=
        (disjoint_shiftedDisk hne_val).notMem_of_mem_right hxk₀
      exact Set.indicator_of_notMem hnot _
    rw [Finset.sum_eq_single k₀ hzero_other (fun h ↦ absurd hk₀ h),
      Finset.sum_eq_single k₀ (fun k hk hne ↦ by
        rw [hzero_other k hk hne, norm_zero, zero_pow two_ne_zero]) (fun h ↦ absurd hk₀ h)]
  · push Not at hx_any
    have hall0 : ∀ k ∈ Finset.attach (Finset.range N),
        (shiftedDisk k.1 : Set (EuclideanSpace ℝ (Fin 2))).indicator
          (TauCeti.W1p.gradient (shiftedBubbleNeg k.1 i :
            TauCeti.W1p volume (shiftedDisk k.1) 2)) x = 0 :=
      fun k hk ↦ Set.indicator_of_notMem (hx_any k hk) _
    have hsum1 : ∑ k ∈ Finset.attach (Finset.range N),
        (shiftedDisk k.1 : Set (EuclideanSpace ℝ (Fin 2))).indicator
          (TauCeti.W1p.gradient (shiftedBubbleNeg k.1 i :
            TauCeti.W1p volume (shiftedDisk k.1) 2)) x = 0 :=
      Finset.sum_eq_zero hall0
    have hsum2 : ∑ k ∈ Finset.attach (Finset.range N),
        ‖(shiftedDisk k.1 : Set (EuclideanSpace ℝ (Fin 2))).indicator
          (TauCeti.W1p.gradient (shiftedBubbleNeg k.1 i :
            TauCeti.W1p volume (shiftedDisk k.1) 2)) x‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by rw [hall0 k hk, norm_zero, zero_pow two_ne_zero]
    rw [hsum1, norm_zero, zero_pow two_ne_zero, hsum2]

private lemma dirichletNormSq_multiBubbleNegSob_coord (N : ℕ) (i : Fin 3) :
    ‖TauCeti.W1p.gradient (multiBubbleNegSob N i : TauCeti.W1p volume (multiDisk2D N) 2)‖ ^ 2 =
      (N : ℝ) * ‖TauCeti.W1p.gradient (bubbleNegSob i : TauCeti.W1p volume unitDisk2D 2)‖ ^ 2 := by
  rw [← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq,
    integral_congr_ae (dirichletNormSq_multiBubbleNegSob_hsq_sum N i)]
  let μN : Measure (EuclideanSpace ℝ (Fin 2)) :=
    volume.restrict (multiDisk2D N : Set (EuclideanSpace ℝ (Fin 2)))
  let term_g := fun (k : {x // x ∈ Finset.range N}) (x : EuclideanSpace ℝ (Fin 2)) ↦
    ‖(shiftedDisk k.1 : Set (EuclideanSpace ℝ (Fin 2))).indicator
      (TauCeti.W1p.gradient (shiftedBubbleNeg k.1 i :
        TauCeti.W1p volume (shiftedDisk k.1) 2)) x‖ ^ 2
  have hint_ind (k : {x // x ∈ Finset.range N}) : Integrable (term_g k) μN := by
    let fk := TauCeti.W1p.gradient (TauCeti.W1p0.extendByZeroL (shiftedDisk_le_multiDisk2D k.2)
      (shiftedBubbleNeg k.1 i) : TauCeti.W1p volume (multiDisk2D N) 2)
    have hg_lp : MemLp (fk : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 2 μN :=
      Lp.memLp _
    have h1 : Integrable (fun x ↦ ‖fk x‖ ^ 2) μN := by
      simpa [Real.rpow_two] using hg_lp.integrable_norm_rpow (by norm_num) (by norm_num)
    have hterm_g : (fk : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =ᵐ[μN]
        (shiftedDisk k.1 : Set (EuclideanSpace ℝ (Fin 2))).indicator
          (TauCeti.W1p.gradient (shiftedBubbleNeg k.1 i :
            TauCeti.W1p volume (shiftedDisk k.1) 2)) := by
      dsimp only [fk, μN]
      rw [TauCeti.W1p0.gradient_extendByZeroL]
      exact TauCeti.coeFn_extendByZeroLpₗᵢ _ _ _ _
    refine h1.congr (hterm_g.mono fun x hx ↦ ?_)
    dsimp only [term_g]; rw [hx]
  have hint_sum : ∀ s : Finset {x // x ∈ Finset.range N},
      Integrable (fun x ↦ ∑ k ∈ s, term_g k x) μN := by
    intro s
    induction s using Finset.cons_induction_on with
    | empty => simp
    | @cons b t hb iht =>
      simp_rw [Finset.sum_cons]
      exact (hint_ind b).add iht
  have heach (k : {x // x ∈ Finset.range N}) :
      ∫ x, term_g k x ∂μN =
      ‖TauCeti.W1p.gradient (bubbleNegSob i : TauCeti.W1p volume unitDisk2D 2)‖ ^ 2 := by
    have hsq_ind : term_g k =
        (shiftedDisk k.1 : Set (EuclideanSpace ℝ (Fin 2))).indicator
          (fun x ↦ ‖TauCeti.W1p.gradient (shiftedBubbleNeg k.1 i :
            TauCeti.W1p volume (shiftedDisk k.1) 2) x‖ ^ 2) := by
      ext x; dsimp only [term_g]
      by_cases hx : x ∈ (shiftedDisk k.1 : Set (EuclideanSpace ℝ (Fin 2))) <;> simp [hx]
    dsimp only [μN]
    rw [hsq_ind, setIntegral_indicator (shiftedDisk k.1).isOpen.measurableSet,
      Set.inter_eq_right.2 (shiftedDisk_le_multiDisk2D k.2),
      TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq,
      norm_gradient_shiftedBubbleNeg]
  have hsum_int : ∀ s : Finset {x // x ∈ Finset.range N},
      ∫ x, (∑ k ∈ s, term_g k x) ∂μN =
      (s.card : ℝ) *
        ‖TauCeti.W1p.gradient (bubbleNegSob i : TauCeti.W1p volume unitDisk2D 2)‖ ^ 2 := by
    intro s
    induction s using Finset.cons_induction_on with
    | empty => simp
    | @cons a s' ha ih =>
      simp_rw [Finset.sum_cons]
      rw [integral_add (hint_ind a) (hint_sum s'), heach a, ih, Finset.card_cons, Nat.cast_succ]
      ring
  exact (hsum_int (Finset.attach (Finset.range N))).trans (by simp)

private lemma dirichletNormSq_multiBubbleNegSob (N : ℕ) :
    dirichletNormSq (multiBubbleNegSob N) = (N : ℝ) * dirichletNormSq bubbleNegSob := by
  rw [dirichletNormSq_def, dirichletNormSq_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ dirichletNormSq_multiBubbleNegSob_coord N i

private lemma tripleVolumeIntegral_multiBubbleNegSob (N : ℕ) :
    tripleVolumeIntegral (multiBubbleNegSob N) = (N : ℝ) * tripleVolumeIntegral bubbleNegSob := by
  let w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) := fun x ↦
    ∑ k ∈ Finset.range N,
      (shiftedDisk k : Set (EuclideanSpace ℝ (Fin 2))).indicator
        (fun y ↦ bubbleNeg (y - diskCenter k)) x
  have hw_eq_ball : ∀ k ∈ Finset.range N,
      EqOn w (fun y ↦ bubbleNeg (y - diskCenter k))
        (shiftedDisk k : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro k hk x hx
    dsimp only [w]
    rw [Finset.sum_eq_single k]
    · exact Set.indicator_of_mem hx _
    · intro j _ hjk
      exact Set.indicator_of_notMem ((disjoint_shiftedDisk hjk).notMem_of_mem_right hx) _
    · intro hnot
      exact absurd hk hnot
  have hw_cd : ContDiffOn ℝ 1 w (multiDisk2D N : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro x hx
    rw [coe_multiDisk2D] at hx
    obtain ⟨k, hk, hxk⟩ := Set.mem_iUnion₂.1 hx
    have hcd_k : ContDiffOn ℝ 1 (fun y ↦ bubbleNeg (y - diskCenter k))
        (shiftedDisk k : Set (EuclideanSpace ℝ (Fin 2))) :=
      (contDiff_bubbleNeg.comp
        (contDiff_id.sub (contDiff_const (c := diskCenter k)))).contDiffOn.of_le
          one_le_two
    exact ((hcd_k.congr (hw_eq_ball k hk) x hxk).contDiffAt
      ((shiftedDisk k).isOpen.mem_nhds hxk)).contDiffWithinAt
  have hw_ae : ∀ i : Fin 3,
      (TauCeti.W1p.value (multiBubbleNegSob N i : TauCeti.W1p volume (multiDisk2D N) 2) :
        EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict (multiDisk2D N)] fun x ↦ w x i := by
    intro i
    let fw := fun k : {x // x ∈ Finset.range N} ↦
      (TauCeti.W1p0.extendByZeroL (shiftedDisk_le_multiDisk2D k.2)
        (shiftedBubbleNeg k.1 i) : TauCeti.W1p volume (multiDisk2D N) 2)
    let fv := fun k : {x // x ∈ Finset.range N} ↦ TauCeti.W1p.value (fw k)
    have hlin : (TauCeti.W1p.value (multiBubbleNegSob N i : TauCeti.W1p volume (multiDisk2D N) 2)) =
        ∑ k ∈ Finset.attach (Finset.range N), fv k := by
      rw [multiBubbleNegSob_coord]
      dsimp only [fv, fw]
      simp only [← TauCeti.W1p.valueL_apply]
      exact map_sum (TauCeti.W1p.valueL (mu := volume) (Omega := multiDisk2D N) (p := 2))
        fw (Finset.attach (Finset.range N))
    have hterm_ext (k : {x // x ∈ Finset.range N}) :
        (fv k : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict (multiDisk2D N)]
        (shiftedDisk k.1 : Set (EuclideanSpace ℝ (Fin 2))).indicator
          (fun y ↦ bubbleNeg (y - diskCenter k.1) i) := by
      have h1 : (fv k : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict (multiDisk2D N)]
        (shiftedDisk k.1 : Set (EuclideanSpace ℝ (Fin 2))).indicator
          (TauCeti.W1p.value (shiftedBubbleNeg k.1 i :
            TauCeti.W1p volume (shiftedDisk k.1) 2)) := by
        dsimp only [fv, fw]
        rw [TauCeti.W1p0.value_extendByZeroL]
        exact TauCeti.coeFn_extendByZeroLpₗᵢ _ _ _ _
      have h2 := ae_restrict_of_ae (μ := volume)
        (s := (multiDisk2D N : Set (EuclideanSpace ℝ (Fin 2))))
        ((ae_restrict_iff' (shiftedDisk k.1).isOpen.measurableSet).1
          (shiftedBubbleNeg_val_ae k.1 i))
      filter_upwards [h1, h2] with x hx1 hx2
      rw [hx1]
      by_cases hxk : x ∈ (shiftedDisk k.1 : Set (EuclideanSpace ℝ (Fin 2)))
      · simp [hxk, hx2 hxk]
      · simp [hxk]
    have hpi : ∀ (s : Finset ℕ) (f : ℕ → EuclideanSpace ℝ (Fin 3)),
        (∑ k ∈ s, f k) i = ∑ k ∈ s, f k i := by
      intro s f
      induction s using Finset.cons_induction_on with
      | empty => simp
      | @cons a s' ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons]
        exact congrArg₂ (· + ·) rfl ih
    rw [hlin]
    filter_upwards [lp_sum_coeFn_ae (E := ℝ) (Finset.attach (Finset.range N)) fv,
      ae_all_iff.2 hterm_ext] with x h1 h2
    rw [h1]
    dsimp only [w]
    rw [hpi, ← Finset.sum_attach (Finset.range N)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hxk : x ∈ (shiftedDisk k.1 : Set (EuclideanSpace ℝ (Fin 2)))
    · simpa [hxk] using h2 k
    · simpa [hxk] using h2 k
  have hV_unit := tripleVolumeIntegral_eq_setIntegral_of_contDiffOn
    (contDiff_bubbleNeg.contDiffOn.of_le one_le_two) bubbleNegSob_ae
  rw [tripleVolumeIntegral_eq_setIntegral_of_contDiffOn hw_cd hw_ae, hV_unit]
  let g_int : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    ⟪w x, vec3Cross (partialX w x) (partialY w x)⟫_ℝ
  have hint_ball : ∀ k ∈ Finset.range N,
      IntegrableOn g_int (shiftedDisk k : Set (EuclideanSpace ℝ (Fin 2))) volume := by
    intro k hk
    have hcont_g : Continuous (fun y ↦ ⟪bubbleNeg (y - diskCenter k),
        vec3Cross (partialX (fun z ↦ bubbleNeg (z - diskCenter k)) y)
          (partialY (fun z ↦ bubbleNeg (z - diskCenter k)) y)⟫_ℝ) := by
      have hcd1 : ContDiff ℝ 1 (fun z ↦ bubbleNeg (z - diskCenter k)) :=
        (contDiff_bubbleNeg.comp (contDiff_id.sub contDiff_const)).of_le one_le_two
      have hcX : Continuous (partialX (fun z ↦ bubbleNeg (z - diskCenter k))) :=
        (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3))
          (EuclideanSpace.single 0 1)).continuous.comp (hcd1.continuous_fderiv one_ne_zero)
      have hcY : Continuous (partialY (fun z ↦ bubbleNeg (z - diskCenter k))) :=
        (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3))
          (EuclideanSpace.single 1 1)).continuous.comp (hcd1.continuous_fderiv one_ne_zero)
      exact (contDiff_bubbleNeg.continuous.comp (continuous_id.sub continuous_const)).inner
        (vec3CrossBilinL.continuous₂.comp (hcX.prodMk hcY))
    have heq_f : EqOn g_int
        (fun y ↦ ⟪bubbleNeg (y - diskCenter k),
          vec3Cross (partialX (fun z ↦ bubbleNeg (z - diskCenter k)) y)
            (partialY (fun z ↦ bubbleNeg (z - diskCenter k)) y)⟫_ℝ)
        (shiftedDisk k : Set (EuclideanSpace ℝ (Fin 2))) := by
      intro x hx
      have hnbhd : w =ᶠ[𝓝 x] fun y ↦ bubbleNeg (y - diskCenter k) :=
        Filter.eventuallyEq_of_mem ((shiftedDisk k).isOpen.mem_nhds hx) (hw_eq_ball k hk)
      dsimp only [g_int]
      rw [hw_eq_ball k hk hx]
      congr 2
      · rw [partialX_def]; dsimp only; rw [hnbhd.fderiv_eq]; rfl
      · rw [partialY_def]; dsimp only; rw [hnbhd.fderiv_eq]; rfl
    exact ((hcont_g.continuousOn.integrableOn_compact
      Metric.isBounded_ball.isCompact_closure).mono_set subset_closure).congr_fun
      heq_f.symm (shiftedDisk k).isOpen.measurableSet
  have hint_sub : ∀ s : Finset ℕ, s ⊆ Finset.range N →
      IntegrableOn g_int (⋃ k ∈ s, (shiftedDisk k : Set (EuclideanSpace ℝ (Fin 2)))) volume ∧
      ∫ x in (⋃ k ∈ s, (shiftedDisk k : Set (EuclideanSpace ℝ (Fin 2)))), g_int x =
        ∑ k ∈ s, ∫ x in (shiftedDisk k : Set (EuclideanSpace ℝ (Fin 2))), g_int x := by
    intro s
    induction s using Finset.cons_induction_on with
    | empty =>
      intro _
      simp
    | @cons a s' ha ih =>
      intro hsub
      have ha_mem : a ∈ Finset.range N := hsub (Finset.mem_cons_self a s')
      have hs'_sub : s' ⊆ Finset.range N := fun k hk ↦ hsub (Finset.mem_cons_of_mem hk)
      obtain ⟨hint_s', heq_s'⟩ := ih hs'_sub
      have hdisj : Disjoint (shiftedDisk a : Set (EuclideanSpace ℝ (Fin 2)))
          (⋃ k ∈ s', (shiftedDisk k : Set (EuclideanSpace ℝ (Fin 2)))) := by
        rw [Set.disjoint_iUnion_right]
        intro k
        rw [Set.disjoint_iUnion_right]
        intro hk
        exact disjoint_shiftedDisk fun heq ↦ ha (heq ▸ hk)
      have hmeas_s' : MeasurableSet (⋃ k ∈ s', (shiftedDisk k : Set (EuclideanSpace ℝ (Fin 2)))) :=
        MeasurableSet.biUnion (Finset.countable_toSet s') fun _ _ ↦
          (shiftedDisk _).isOpen.measurableSet
      simp only [Finset.mem_cons, Set.iUnion_iUnion_eq_or_left, Finset.sum_cons]
      refine ⟨(hint_ball a ha_mem).union hint_s', ?_⟩
      rw [setIntegral_union hdisj hmeas_s' (hint_ball a ha_mem) hint_s', heq_s']
  have hint_disj : ∫ x in (multiDisk2D N : Set (EuclideanSpace ℝ (Fin 2))), g_int x =
      ∑ k ∈ Finset.range N, ∫ x in (shiftedDisk k : Set (EuclideanSpace ℝ (Fin 2))), g_int x := by
    rw [coe_multiDisk2D]
    exact (hint_sub (Finset.range N) (Finset.Subset.refl _)).2
  rw [hint_disj]
  have heach (k : ℕ) (hk : k ∈ Finset.range N) :
      ∫ x in (shiftedDisk k : Set (EuclideanSpace ℝ (Fin 2))),
        ⟪w x, vec3Cross (partialX w x) (partialY w x)⟫_ℝ =
      ∫ y in (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))),
        ⟪bubbleNeg y, vec3Cross (partialX bubbleNeg y) (partialY bubbleNeg y)⟫_ℝ := by
    let g := shiftIso k
    have hg_mp : MeasurePreserving g volume volume := by
      simpa [g, shiftIso, vadd_eq_add, add_comm] using
        (measurePreserving_add_right volume (-diskCenter k))
    have heq_f : EqOn (fun x ↦ ⟪w x, vec3Cross (partialX w x) (partialY w x)⟫_ℝ)
        (fun x ↦ ⟪bubbleNeg (g x), vec3Cross (partialX bubbleNeg (g x))
          (partialY bubbleNeg (g x))⟫_ℝ)
        (shiftedDisk k : Set (EuclideanSpace ℝ (Fin 2))) := by
      intro x hx
      have hnbhd : w =ᶠ[𝓝 x] fun y ↦ bubbleNeg (g y) := by
        filter_upwards [(shiftedDisk k).isOpen.mem_nhds hx] with y hy
        rw [hw_eq_ball k hk hy]
        simp [g, shiftIso, vadd_eq_add, sub_eq_add_neg, add_comm]
      have hw_val : w x = bubbleNeg (g x) := by
        rw [hw_eq_ball k hk hx]
        simp [g, shiftIso, vadd_eq_add, sub_eq_add_neg, add_comm]
      have hderiv : fderiv ℝ w x = fderiv ℝ bubbleNeg (g x) := by
        rw [hnbhd.fderiv_eq]
        have hd : DifferentiableAt ℝ bubbleNeg (g x) :=
          (contDiff_bubbleNeg.differentiable (by decide)) (g x)
        have hg_deriv : HasFDerivAt g (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) x := by
          simpa [g, shiftIso, vadd_eq_add, add_comm] using
            ((hasFDerivAt_id (𝕜 := ℝ) x).add_const (-diskCenter k))
        exact (hd.hasFDerivAt.comp x hg_deriv).fderiv
      dsimp only
      rw [hw_val]
      congr 2
      · rw [partialX_def]; dsimp only; rw [hderiv]; rfl
      · rw [partialY_def]; dsimp only; rw [hderiv]; rfl
    rw [setIntegral_congr_fun (shiftedDisk k).isOpen.measurableSet heq_f,
      shift_preimage_unitDisk2D k]
    exact hg_mp.setIntegral_preimage_emb g.toHomeomorph.measurableEmbedding
      (fun y ↦ ⟪bubbleNeg y, vec3Cross (partialX bubbleNeg y) (partialY bubbleNeg y)⟫_ℝ)
      (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))
  rw [Finset.sum_congr rfl heach]
  simp

private lemma poincare_multiDisk2D_test (N : ℕ) (φ : 𝓓(multiDisk2D N, ℝ)) :
    firstDirichletEigenvalue2D unitDisk2D *
        ‖TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume (multiDisk2D N) 2 φ)‖ ^ 2 ≤
      ‖TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume (multiDisk2D N) 2 φ)‖ ^ 2 := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
  have hf_cd := φ.contDiff
  have hf_supp : tsupport f ⊆ (multiDisk2D N : Set (EuclideanSpace ℝ (Fin 2))) :=
    φ.tsupport_subset
  have hval_φ :
      (TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume (multiDisk2D N) 2 φ) :
        EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict (multiDisk2D N)] f :=
    TauCeti.W1p.value_ofTestFunctionₗ_ae φ
  have hgrad_φ :
      (TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume (multiDisk2D N) 2 φ) :
        EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        =ᵐ[volume.restrict (multiDisk2D N)] ∇ f := by
    rw [TauCeti.W1p.gradient_ofTestFunctionₗ]
    exact TauCeti.gradientTestFunctionLp_apply_ae 2 φ
  have hint_v : ∫ x in (multiDisk2D N : Set (EuclideanSpace ℝ (Fin 2))),
      (TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume (multiDisk2D N) 2 φ) x) ^ 2 =
      ∫ x in (multiDisk2D N : Set (EuclideanSpace ℝ (Fin 2))), f x ^ 2 :=
    integral_congr_ae (hval_φ.mono fun x hx ↦ by dsimp only; rw [hx])
  have hint_g : ∫ x in (multiDisk2D N : Set (EuclideanSpace ℝ (Fin 2))),
      ‖TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume (multiDisk2D N) 2 φ) x‖ ^ 2 =
      ∫ x in (multiDisk2D N : Set (EuclideanSpace ℝ (Fin 2))), ‖∇ f x‖ ^ 2 :=
    integral_congr_ae (hgrad_φ.mono fun x hx ↦ by dsimp only; rw [hx])
  rw [← TauCeti.W1p.integral_value_sq_eq_norm_value_sq,
    ← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq, hint_v, hint_g]
  have hbiUnion_int : ∀ (g : EuclideanSpace ℝ (Fin 2) → ℝ), Continuous g →
      ∫ x in (multiDisk2D N : Set (EuclideanSpace ℝ (Fin 2))), g x =
      ∑ k ∈ Finset.range N, ∫ x in (shiftedDisk k : Set (EuclideanSpace ℝ (Fin 2))), g x := by
    intro g hg
    rw [coe_multiDisk2D]
    dsimp only [shiftedDisk, Opens.coe_mk]
    induction Finset.range N using Finset.cons_induction_on with
    | empty => simp
    | @cons a s ha ih =>
      simp only [Finset.mem_cons, Set.iUnion_iUnion_eq_or_left, Finset.sum_cons]
      rw [setIntegral_union]
      · rw [ih]
      · rw [Set.disjoint_iUnion_right]
        intro k
        rw [Set.disjoint_iUnion_right]
        intro hk
        exact disjoint_shiftedDisk fun heq ↦ ha (heq ▸ hk)
      · exact MeasurableSet.biUnion (Finset.countable_toSet s) fun _ _ ↦ measurableSet_ball
      · exact (hg.continuousOn.integrableOn_compact
          Metric.isBounded_ball.isCompact_closure).mono_set subset_closure
      · have hbdd_s : Bornology.IsBounded (⋃ k ∈ s, Metric.ball (diskCenter k) 1) := by
          refine isBounded_iff_forall_norm_le.2 ⟨3 * ((s.sup id : ℕ) : ℝ) + 1, fun x hx ↦ ?_⟩
          obtain ⟨k, hk, hxk⟩ := Set.mem_iUnion₂.1 hx
          rw [Metric.mem_ball, dist_eq_norm] at hxk
          have hk_le : (k : ℝ) ≤ ((s.sup id : ℕ) : ℝ) := by
            exact_mod_cast (Finset.le_sup (f := id) hk)
          have hdk : ‖diskCenter k‖ ≤ 3 * ((s.sup id : ℕ) : ℝ) := by
            rw [diskCenter, PiLp.norm_single, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
            linarith
          have htri : ‖x‖ ≤ ‖x - diskCenter k‖ + ‖diskCenter k‖ := by
            simpa using norm_add_le (x - diskCenter k) (diskCenter k)
          linarith
        exact (hg.continuousOn.integrableOn_compact
          hbdd_s.isCompact_closure).mono_set subset_closure
  have hgrad_cont : Continuous (fun x ↦ ‖∇ f x‖ ^ 2) := by
    have h1 : (fun x ↦ ‖∇ f x‖ ^ 2) = fun x ↦ ‖fderiv ℝ f x‖ ^ 2 := by
      ext x; simp [gradient]
    rw [h1]
    exact (hf_cd.continuous_fderiv (by simp)).norm.pow 2
  rw [hbiUnion_int (fun x ↦ f x ^ 2) (hf_cd.continuous.pow 2),
    hbiUnion_int (fun x ↦ ‖∇ f x‖ ^ 2) hgrad_cont, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hf_front : ∀ x ∈ frontier (Metric.ball (diskCenter k) 1), f x = 0 := by
    intro x hx
    rw [frontier_ball (diskCenter k) one_ne_zero, Metric.mem_sphere] at hx
    have hnot_multi : x ∉ (multiDisk2D N : Set (EuclideanSpace ℝ (Fin 2))) := by
      intro hxm
      rw [coe_multiDisk2D] at hxm
      obtain ⟨j, _, hxj⟩ := Set.mem_iUnion₂.1 hxm
      rw [Metric.mem_ball] at hxj
      rcases eq_or_ne j k with rfl | hjk
      · linarith
      · have hd := dist_diskCenter_ge hjk
        have htri := dist_triangle_left (diskCenter j) (diskCenter k) x
        linarith
    exact (notMem_tsupport_iff_eventuallyEq.1 fun hts ↦ hnot_multi (hf_supp hts)).eq_of_nhds
  let μk := volume.restrict (shiftedDisk k : Set (EuclideanSpace ℝ (Fin 2)))
  have : IsFiniteMeasure μk := isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  obtain ⟨Sf, hSf⟩ := Metric.isBounded_ball.isCompact_closure.exists_bound_of_continuousOn
    hf_cd.continuous.continuousOn
  obtain ⟨Sdf, hSdf⟩ := Metric.isBounded_ball.isCompact_closure.exists_bound_of_continuousOn
    (hf_cd.continuous_fderiv (by simp)).continuousOn
  obtain ⟨Uk, hUv, hUg⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn
    (mu := volume) (p := 2)
    (hf_cd.contDiffOn.of_le (WithTop.coe_le_coe.2 le_top))
    (MemLp.of_bound (hf_cd.continuous.aestronglyMeasurable.mono_measure
      Measure.restrict_le_self) (max Sf 0) (by
        filter_upwards [ae_restrict_mem (shiftedDisk k).isOpen.measurableSet] with x hx
        rw [Real.norm_eq_abs]; exact (hSf x (subset_closure hx)).trans (le_max_left _ _)))
    (MemLp.of_bound (TauCeti.measurable_gradient f).aestronglyMeasurable (max Sdf 0) (by
        filter_upwards [ae_restrict_mem (shiftedDisk k).isOpen.measurableSet] with x hx
        have hgn : ‖∇ f x‖ = ‖fderiv ℝ f x‖ := by simp [gradient]
        rw [hgn]; exact (hSdf x (subset_closure hx)).trans (le_max_left _ _)))
  let fk : TauCeti.W1p0 volume (shiftedDisk k) 2 :=
    ⟨Uk, TauCeti.W1p.mem_w1p0Submodule_of_continuousOn_closure
      ENNReal.ofNat_ne_top Metric.isBounded_ball hf_cd.continuous.continuousOn hf_front hUv⟩
  let g := shiftIso k
  let f0 : TauCeti.W1p0 volume unitDisk2D 2 :=
    ⟨TauCeti.W1p.compAffineIsometryEquivL g.symm (shift_symm_preimage_shiftedDisk k) Uk,
      TauCeti.W1p.compAffineIsometryEquivL_mem_w1p0Submodule g.symm
        (shift_symm_preimage_shiftedDisk k) fk.property⟩
  have hpoinc0 := firstDirichletEigenvalue2D_mul_norm_value_sq_le unitDisk2D_isBounded f0
  have hg_symm_eq : (g.symm : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =
      fun x ↦ x + diskCenter k := by
    ext x : 1
    rw [g.symm_apply_eq]
    simp [g, shiftIso, vadd_eq_add, add_comm]
  have hg_mp : MeasurePreserving g.symm volume volume := by
    rw [hg_symm_eq]
    exact measurePreserving_add_right volume (diskCenter k)
  have hnorm_v : ‖TauCeti.W1p.value (f0 : TauCeti.W1p volume unitDisk2D 2)‖ =
      ‖TauCeti.W1p.value (fk : TauCeti.W1p volume (shiftedDisk k) 2)‖ := by
    have hval_ae := TauCeti.W1p.value_compAffineIsometryEquivL_ae g.symm
      (shift_symm_preimage_shiftedDisk k) Uk
    have hsq : ‖TauCeti.W1p.value (f0 : TauCeti.W1p volume unitDisk2D 2)‖ ^ 2 =
        ‖TauCeti.W1p.value (fk : TauCeti.W1p volume (shiftedDisk k) 2)‖ ^ 2 := by
      rw [← TauCeti.W1p.integral_value_sq_eq_norm_value_sq,
        ← TauCeti.W1p.integral_value_sq_eq_norm_value_sq]
      calc ∫ x in (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))),
            (TauCeti.W1p.value (f0 : TauCeti.W1p volume unitDisk2D 2) x) ^ 2
        _ = ∫ x in (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))),
            (TauCeti.W1p.value Uk (g.symm x)) ^ 2 :=
          integral_congr_ae (hval_ae.mono fun x hx ↦ by dsimp only [f0]; rw [hx])
        _ = ∫ x in g.symm ⁻¹' (shiftedDisk k : Set (EuclideanSpace ℝ (Fin 2))),
            (TauCeti.W1p.value Uk (g.symm x)) ^ 2 := by
          rw [shift_symm_preimage_shiftedDisk k]
        _ = ∫ y in (shiftedDisk k : Set (EuclideanSpace ℝ (Fin 2))),
            (TauCeti.W1p.value Uk y) ^ 2 :=
          hg_mp.setIntegral_preimage_emb g.symm.toHomeomorph.measurableEmbedding
            (fun y ↦ (TauCeti.W1p.value Uk y) ^ 2)
            (shiftedDisk k : Set (EuclideanSpace ℝ (Fin 2)))
    nlinarith [norm_nonneg (TauCeti.W1p.value (f0 : TauCeti.W1p volume unitDisk2D 2)),
      norm_nonneg (TauCeti.W1p.value (fk : TauCeti.W1p volume (shiftedDisk k) 2))]
  have hnorm_g : ‖TauCeti.W1p.gradient (f0 : TauCeti.W1p volume unitDisk2D 2)‖ =
      ‖TauCeti.W1p.gradient (fk : TauCeti.W1p volume (shiftedDisk k) 2)‖ := by
    have hgrad_ae := TauCeti.W1p.gradient_compAffineIsometryEquivL_ae g.symm
      (shift_symm_preimage_shiftedDisk k) Uk
    have hsq : ‖TauCeti.W1p.gradient (f0 : TauCeti.W1p volume unitDisk2D 2)‖ ^ 2 =
        ‖TauCeti.W1p.gradient (fk : TauCeti.W1p volume (shiftedDisk k) 2)‖ ^ 2 := by
      rw [← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq,
        ← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
      calc ∫ x in (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))),
            ‖TauCeti.W1p.gradient (f0 : TauCeti.W1p volume unitDisk2D 2) x‖ ^ 2
        _ = ∫ x in (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))),
            ‖TauCeti.W1p.gradient Uk (g.symm x)‖ ^ 2 :=
          integral_congr_ae (hgrad_ae.mono fun x hx ↦ by
            dsimp only [f0]; rw [hx, LinearIsometryEquiv.norm_map])
        _ = ∫ x in g.symm ⁻¹' (shiftedDisk k : Set (EuclideanSpace ℝ (Fin 2))),
            ‖TauCeti.W1p.gradient Uk (g.symm x)‖ ^ 2 := by
          rw [shift_symm_preimage_shiftedDisk k]
        _ = ∫ y in (shiftedDisk k : Set (EuclideanSpace ℝ (Fin 2))),
            ‖TauCeti.W1p.gradient Uk y‖ ^ 2 :=
          hg_mp.setIntegral_preimage_emb g.symm.toHomeomorph.measurableEmbedding
            (fun y ↦ ‖TauCeti.W1p.gradient Uk y‖ ^ 2)
            (shiftedDisk k : Set (EuclideanSpace ℝ (Fin 2)))
    nlinarith [norm_nonneg (TauCeti.W1p.gradient (f0 : TauCeti.W1p volume unitDisk2D 2)),
      norm_nonneg (TauCeti.W1p.gradient (fk : TauCeti.W1p volume (shiftedDisk k) 2))]
  rw [hnorm_v, hnorm_g, ← TauCeti.W1p.integral_value_sq_eq_norm_value_sq,
    ← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq] at hpoinc0
  have hv_eq : ∫ a in (shiftedDisk k : Set (EuclideanSpace ℝ (Fin 2))),
      (TauCeti.W1p.value (fk : TauCeti.W1p volume (shiftedDisk k) 2) a) ^ 2 =
      ∫ x in (shiftedDisk k : Set (EuclideanSpace ℝ (Fin 2))), f x ^ 2 :=
    integral_congr_ae (hUv.mono fun x hx ↦ by dsimp only [fk, f]; rw [hx])
  have hg_eq : ∫ x in (shiftedDisk k : Set (EuclideanSpace ℝ (Fin 2))),
      ‖TauCeti.W1p.gradient (fk : TauCeti.W1p volume (shiftedDisk k) 2) x‖ ^ 2 =
      ∫ x in (shiftedDisk k : Set (EuclideanSpace ℝ (Fin 2))), ‖∇ f x‖ ^ 2 :=
    integral_congr_ae (hUg.mono fun x hx ↦ by dsimp only [fk, f]; rw [hx])
  rw [hv_eq, hg_eq] at hpoinc0
  exact hpoinc0

private lemma firstDirichletEigenvalue2D_unitDisk_le_multiDisk {N : ℕ} (hN : 1 ≤ N) :
    firstDirichletEigenvalue2D unitDisk2D ≤ firstDirichletEigenvalue2D (multiDisk2D N) := by
  let lam0 := firstDirichletEigenvalue2D unitDisk2D
  have hpoinc_all : ∀ w : TauCeti.W1p0 volume (multiDisk2D N) 2,
      lam0 * ‖TauCeti.W1p.value (w : TauCeti.W1p volume (multiDisk2D N) 2)‖ ^ 2 ≤
        ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume (multiDisk2D N) 2)‖ ^ 2 := by
    let s_closed : Set (TauCeti.W1p volume (multiDisk2D N) 2) :=
      {u | lam0 * ‖TauCeti.W1p.value u‖ ^ 2 ≤ ‖TauCeti.W1p.gradient u‖ ^ 2}
    have hs_closed : IsClosed s_closed := by
      have hv_cont : Continuous (fun u : TauCeti.W1p volume (multiDisk2D N) 2 ↦
          ‖TauCeti.W1p.value u‖) := by
        simpa [TauCeti.W1p.valueL_apply] using
          (TauCeti.W1p.valueL (mu := volume) (Omega := multiDisk2D N) (p := 2)).continuous.norm
      have hg_cont : Continuous (fun u : TauCeti.W1p volume (multiDisk2D N) 2 ↦
          ‖TauCeti.W1p.gradient u‖) := by
        simpa [TauCeti.W1p.gradientL_apply] using
          (TauCeti.W1p.gradientL (mu := volume) (Omega := multiDisk2D N) (p := 2)).continuous.norm
      exact isClosed_le (continuous_const.mul (hv_cont.pow 2)) (hg_cont.pow 2)
    have hsub_s := TauCeti.w1p0Submodule_subset_of_isClosed hs_closed fun φ ↦
      poincare_multiDisk2D_test N φ
    exact fun w ↦ hsub_s w.property
  rw [firstDirichletEigenvalue2D_def (multiDisk2D N)]
  refine le_csSup ?_ hpoinc_all
  have hL_pos : 0 < l2NormSq (multiBubbleNegSob N) := by
    rw [l2NormSq_multiBubbleNegSob]
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
    exact mul_pos hN_pos l2NormSq_bubbleNegSob_pos
  rw [l2NormSq_def] at hL_pos
  obtain ⟨i₀, _, hi₀⟩ := Finset.sum_pos_iff_of_nonneg
    (fun i _ ↦ sq_nonneg _) |>.1 hL_pos
  refine ⟨‖TauCeti.W1p.gradient
      (multiBubbleNegSob N i₀ : TauCeti.W1p volume (multiDisk2D N) 2)‖ ^ 2 /
      ‖TauCeti.W1p.value
      (multiBubbleNegSob N i₀ : TauCeti.W1p volume (multiDisk2D N) 2)‖ ^ 2, ?_⟩
  intro C hC
  exact (le_div_iff₀ hi₀).2 (hC (multiBubbleNegSob N i₀))

/-! ### 2. Remark 2.1: Subcritical Energy Does Not Imply [Huang] -/

/-- **Remark 2.1 (subcritical energy vs [Huang])**: there exist `Ω`, `H₀ ≠ 0`, and
`u₀ ∈ H¹₀(Ω; ℝ³)` satisfying `E(u₀) < (λ₁ / 6) ‖u₀‖₂²` (`\eqref{initial}`), yet failing
`E(u₀) < 4π / (3 H₀²)` (and hence failing the joint blow-up condition of Huang–Tan–Wang (2011)). -/
theorem remark_2_1_initial_not_implies_huang :
    ∃ (Omega : Opens (EuclideanSpace ℝ (Fin 2)))
      (_hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
      (_hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
      (H₀ : ℝ) (u₀ : H10Vec3 Omega),
      H₀ ≠ 0 ∧ u₀ ≠ 0 ∧
      potentialEnergy H₀ u₀ < (firstDirichletEigenvalue2D Omega / 6) * l2NormSq u₀ ∧
      ¬ (potentialEnergy H₀ u₀ < 4 * Real.pi / (3 * H₀ ^ 2) ∧
        (0 ≤ potentialEnergy H₀ u₀ → 4 * Real.pi / |H₀| ^ 3 < |tripleVolumeIntegral u₀|)) := by
  let lam0 := firstDirichletEigenvalue2D unitDisk2D
  have hlam0 : 0 < lam0 := firstDirichletEigenvalue2D_pos unitDisk2D_isBounded unitDisk2D_nonempty
  let L₁ := l2NormSq bubbleNegSob
  let D₁ := dirichletNormSq bubbleNegSob
  let V₁ := -tripleVolumeIntegral bubbleNegSob
  have hL₁ : 0 < L₁ := l2NormSq_bubbleNegSob_pos
  have hV₁ : 0 < V₁ := by dsimp only [V₁]; linarith [tripleVolumeIntegral_bubbleNegSob_neg]
  have hpoinc1 : lam0 * L₁ ≤ D₁ :=
    firstDirichletEigenvalue2D_mul_l2NormSq_le unitDisk2D_isBounded bubbleNegSob
  have hnum_pos : 0 < (1 / 2 : ℝ) * D₁ - (lam0 / 12) * L₁ := by
    have : 0 < lam0 * L₁ := mul_pos hlam0 hL₁
    linarith
  let c : ℝ := ((1 / 2 : ℝ) * D₁ - (lam0 / 12) * L₁) / ((2 / 3 : ℝ) * V₁)
  have hc_pos : 0 < c := by positivity
  let unitE : ℝ := c ^ 2 * ((lam0 / 12) * L₁)
  have hunitE_pos : 0 < unitE := by positivity
  let N : ℕ := Nat.ceil ((4 * Real.pi / 3 + 1) / unitE) + 1
  have hN1 : 1 ≤ N := Nat.le_add_left 1 _
  have hN_gt : (4 * Real.pi / 3 + 1) / unitE < (N : ℝ) := by
    have h1 : (4 * Real.pi / 3 + 1) / unitE ≤ (Nat.ceil ((4 * Real.pi / 3 + 1) / unitE) : ℝ) :=
      Nat.le_ceil _
    have h2 : (Nat.ceil ((4 * Real.pi / 3 + 1) / unitE) : ℝ) < (N : ℝ) := by
      dsimp only [N]; push_cast; linarith
    linarith
  let u₀ : H10Vec3 (multiDisk2D N) := c • multiBubbleNegSob N
  have hE_eq : potentialEnergy 1 u₀ = (N : ℝ) * unitE := by
    rw [potentialEnergy_def, dirichletNormSq_smul, tripleVolumeIntegral_smul,
      dirichletNormSq_multiBubbleNegSob, tripleVolumeIntegral_multiBubbleNegSob]
    have hV_eq : tripleVolumeIntegral bubbleNegSob = -V₁ := by dsimp only [V₁]; ring
    rw [hV_eq]
    have hc_mul : (2 / 3 : ℝ) * V₁ * c = (1 / 2 : ℝ) * D₁ - (lam0 / 12) * L₁ := by
      dsimp only [c]
      field_simp [hV₁.ne']
    dsimp only [unitE]
    dsimp only [D₁, L₁] at hc_mul ⊢
    calc (1 / 2 : ℝ) * (c ^ 2 * ((N : ℝ) * dirichletNormSq bubbleNegSob)) +
          2 * 1 / 3 * (c ^ 3 * ((N : ℝ) * -V₁))
        = (N : ℝ) * (c ^ 2 * ((1 / 2 : ℝ) * dirichletNormSq bubbleNegSob -
            (2 / 3 : ℝ) * V₁ * c)) := by ring
      _ = (N : ℝ) * (c ^ 2 * ((lam0 / 12) * l2NormSq bubbleNegSob)) := by rw [hc_mul]; ring
  have hL_eq : l2NormSq u₀ = (N : ℝ) * (c ^ 2 * L₁) := by
    rw [l2NormSq_smul, l2NormSq_multiBubbleNegSob]
    dsimp only [L₁]; ring
  have hlamN : lam0 ≤ firstDirichletEigenvalue2D (multiDisk2D N) :=
    firstDirichletEigenvalue2D_unitDisk_le_multiDisk hN1
  have hinit : potentialEnergy 1 u₀ <
      (firstDirichletEigenvalue2D (multiDisk2D N) / 6) * l2NormSq u₀ := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
    rw [hE_eq, hL_eq]
    have h1 : (N : ℝ) * unitE = (lam0 / 12) * ((N : ℝ) * (c ^ 2 * L₁)) := by
      dsimp only [unitE]; ring
    have h2 : (lam0 / 12) * ((N : ℝ) * (c ^ 2 * L₁)) <
        (lam0 / 6) * ((N : ℝ) * (c ^ 2 * L₁)) := by
      have : 0 < (N : ℝ) * (c ^ 2 * L₁) := by positivity
      nlinarith
    have h3 : (lam0 / 6) * ((N : ℝ) * (c ^ 2 * L₁)) ≤
        (firstDirichletEigenvalue2D (multiDisk2D N) / 6) * ((N : ℝ) * (c ^ 2 * L₁)) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hlamN (by norm_num)) (by positivity)
    linarith
  have hE_ge : 4 * Real.pi / (3 * (1 : ℝ) ^ 2) ≤ potentialEnergy 1 u₀ := by
    rw [hE_eq]
    have hmul : 4 * Real.pi / 3 + 1 < (N : ℝ) * unitE := (div_lt_iff₀ hunitE_pos).1 hN_gt
    linarith
  refine ⟨multiDisk2D N, multiDisk2D_isBounded N, multiDisk2D_nonempty hN1, 1, u₀, one_ne_zero,
    (ne_zero_of_init (multiDisk2D_isBounded N) hinit).2, hinit, ?_⟩
  rintro ⟨hlt, _⟩
  linarith

end Papers.arxiv_2104_01513
