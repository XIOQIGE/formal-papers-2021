module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Amouch, Otmane Benchiheb, "On
   super-recurrent operators", arXiv:2102.12170v1, https://arxiv.org/abs/2102.12170v1. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Operator.Banach
public import Papers.arxiv_2102_12170.Defs

import PaperLib.Analysis.Spectral.HolomorphicCalculus
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Spectral Circle Intersection for Super-Recurrent Operators

This module formalizes Theorem 4.1 of Section 4 of Amouch–Benchiheb (`arXiv:2102.12170v1`):

- **Spectral circle intersection (Theorem 4.1)**: if $T \in \mathcal{B}(X)$ is super-recurrent on a
  complex Banach space with $\sigma(T) \neq \{0\}$, then there exists $R > 0$ such that every
  connected component of $\sigma(T)$ intersects the circle $\{z \in \mathbb{C} : |z| = R\}$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2102.12170v1`), Section 4:
- Theorem 4.1 (L590–613): `IsSuperRecurrent.exists_sphere_inter_connectedComponent_spectrum`.
-/

public section

open Filter Set Topology
open scoped Topology

namespace Papers.arxiv_2102_12170

section SelfContainedHelpers

private lemma isSuperRecurrent_smul {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] [ContinuousConstSMul ℂ X] {T : X →L[ℂ] X}
    (hT : IsSuperRecurrent T) {a : ℂ} (ha : a ≠ 0) :
    IsSuperRecurrent (a • T) := by
  intro U hU hUne
  obtain ⟨n, hn, c, y, ⟨x, hxU, hxy⟩, hyU⟩ := hT U hU hUne
  dsimp only at hxy
  refine ⟨n, hn, c * (a⁻¹) ^ n, y, ⟨x, hxU, ?_⟩, hyU⟩
  dsimp only
  have hpow : ∀ m : ℕ, ((a • T) ^ m) x = (a ^ m) • (T ^ m) x := fun m ↦ by
    induction m with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, smul_apply, ih, map_smul, smul_smul, ← pow_succ']
      congr 1; rw [pow_succ', mul_apply_eq_comp]
  rwa [hpow n, smul_smul, mul_assoc, ← mul_pow, inv_mul_cancel₀ ha, one_pow, mul_one]

private lemma isSuperRecurrent_exists_iterate_ge {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] [ContinuousConstSMul ℂ X] {T : X →L[ℂ] X}
    (hT : IsSuperRecurrent T) {U : Set X} (hU : IsOpen U) (hUne : U.Nonempty) (M : ℕ) :
    ∃ n : ℕ, max 1 M ≤ n ∧ ∃ c : ℂ, ((fun x : X ↦ c • (T ^ n) x) '' U ∩ U).Nonempty := by
  induction M with
  | zero => simpa using hT U hU hUne
  | succ m ih =>
    obtain ⟨n₁, hn₁, c₁, y₁, ⟨x₁, hx₁U, hxy₁⟩, hy₁U⟩ := ih
    dsimp only at hxy₁
    let V : Set X := U ∩ (fun z : X ↦ c₁ • (T ^ n₁) z) ⁻¹' U
    obtain ⟨n₂, hn₂, c₂, y₂, ⟨x₂, hx₂V, hxy₂⟩, hy₂V⟩ := hT V
      (hU.inter (hU.preimage ((T ^ n₁).continuous.const_smul c₁)))
      ⟨x₁, hx₁U, by simp [hxy₁, hy₁U]⟩
    dsimp only at hxy₂
    refine ⟨n₁ + n₂, by omega, c₁ * c₂, c₁ • (T ^ n₁) y₂, ⟨x₂, hx₂V.1, ?_⟩, hy₂V.2⟩
    dsimp only; rw [← hxy₂, pow_add, mul_apply_eq_comp, map_smul, smul_smul]

private lemma isSuperRecurrent_tendsto_subseq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {T : X →L[ℂ] X} (hT : IsSuperRecurrent T) (x : X) :
    ∃ (n : ℕ → ℕ) (c : ℕ → ℂ) (z : ℕ → X),
      StrictMono n ∧ (∀ k : ℕ, 1 ≤ n k) ∧
      Tendsto z atTop (nhds x) ∧ Tendsto (fun k : ℕ ↦ c k • (T ^ n k) (z k)) atTop (nhds x) := by
  have hstep : ∀ (k prev : ℕ), ∃ (m : ℕ) (lam : ℂ) (w : X),
      prev < m ∧ 1 ≤ m ∧ w ∈ Metric.ball x (1 / ((k : ℝ) + 1)) ∧
      lam • (T ^ m) w ∈ Metric.ball x (1 / ((k : ℝ) + 1)) := fun k prev ↦ by
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨m, hm, lam, y, ⟨w, hw, hwy⟩, hy⟩ := isSuperRecurrent_exists_iterate_ge hT
      Metric.isOpen_ball ⟨x, Metric.mem_ball_self hpos⟩ (prev + 1)
    dsimp only at hwy
    exact ⟨m, lam, w, by omega, by omega, hw, hwy ▸ hy⟩
  let seq : ℕ → ℕ × ℂ × X := fun k ↦ Nat.rec
    (let h := hstep 0 0; (Classical.choose h, Classical.choose (Classical.choose_spec h),
      Classical.choose (Classical.choose_spec (Classical.choose_spec h))))
    (fun j ih ↦ let h := hstep (j + 1) ih.1
      (Classical.choose h, Classical.choose (Classical.choose_spec h),
        Classical.choose (Classical.choose_spec (Classical.choose_spec h)))) k
  have hspec0 := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hstep 0 0)))
  have hspecS : ∀ j : ℕ, (seq j).1 < (seq (j + 1)).1 ∧ 1 ≤ (seq (j + 1)).1 ∧
      (seq (j + 1)).2.2 ∈ Metric.ball x (1 / (((j + 1 : ℕ) : ℝ) + 1)) ∧
      (seq (j + 1)).2.1 • (T ^ (seq (j + 1)).1) (seq (j + 1)).2.2 ∈
        Metric.ball x (1 / (((j + 1 : ℕ) : ℝ) + 1)) :=
    fun j ↦ Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (hstep (j + 1) (seq j).1)))
  have hinv_tend : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨fun k ↦ (seq k).1, fun k ↦ (seq k).2.1, fun k ↦ (seq k).2.2,
    strictMono_nat_of_lt_succ fun j ↦ (hspecS j).1, ?_, ?_, ?_⟩
  · intro k; cases k with | zero => exact hspec0.2.1 | succ j => exact (hspecS j).2.1
  · rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_) hinv_tend
    cases k with
    | zero => exact (Metric.mem_ball.mp hspec0.2.2.1).le
    | succ j => exact (Metric.mem_ball.mp (hspecS j).2.2.1).le
  · rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_) hinv_tend
    cases k with
    | zero => exact (Metric.mem_ball.mp hspec0.2.2.2).le
    | succ j => exact (Metric.mem_ball.mp (hspecS j).2.2.2).le

end SelfContainedHelpers

section SpectralCircle

private noncomputable def setIndicatorC (U : Set ℂ) (z : ℂ) : ℂ :=
  @ite _ (z ∈ U) (Classical.propDecidable _) 1 0

private lemma setIndicatorC_of_mem {U : Set ℂ} {z : ℂ} (hz : z ∈ U) : setIndicatorC U z = 1 :=
  (@ite_eq_left_iff _ (z ∈ U) (Classical.propDecidable _) 1 0).mpr fun hnot ↦ False.elim (hnot hz)

private lemma setIndicatorC_of_notMem {U : Set ℂ} {z : ℂ} (hz : z ∉ U) : setIndicatorC U z = 0 :=
  (@ite_eq_right_iff _ (z ∈ U) (Classical.propDecidable _) 1 0).mpr fun hmem ↦ False.elim (hz hmem)

private lemma clopen_subset_of_connectedComponentIn_subset {K : Set ℂ} (hK : IsCompact K)
    {z : ℂ} (hz : z ∈ K) {W : Set ℂ} (hW : IsOpen W) (hsub : connectedComponentIn K z ⊆ W) :
    ∃ V : Set K, IsClopen V ∧ (⟨z, hz⟩ : K) ∈ V ∧ Subtype.val '' V ⊆ W := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have himg : Subtype.val '' connectedComponent (⟨z, hz⟩ : K) ⊆ connectedComponentIn K z :=
    (isConnected_connectedComponent.isPreconnected.image _
      continuous_subtype_val.continuousOn).subset_connectedComponentIn
      ⟨⟨z, hz⟩, mem_connectedComponent, rfl⟩ (by rintro _ ⟨w, _, rfl⟩; exact w.2)
  have hcc : connectedComponent (⟨z, hz⟩ : K) ⊆ Subtype.val ⁻¹' W :=
    fun w hw ↦ hsub (himg ⟨w, hw, rfl⟩)
  rw [connectedComponent_eq_iInter_isClopen (⟨z, hz⟩ : K)] at hcc
  let F : {s : Set K // IsClopen s ∧ (⟨z, hz⟩ : K) ∈ s} → Set K :=
    fun s ↦ (s : Set K) ∩ (Subtype.val ⁻¹' W)ᶜ
  have hF_inter : (⋂ s, F s) = ∅ := by
    ext w
    simp only [F, Set.mem_iInter, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_empty_iff_false,
      iff_false, not_forall]
    by_cases hw : w ∈ Subtype.val ⁻¹' W
    · exact ⟨⟨Set.univ, isClopen_univ, Set.mem_univ _⟩, fun h ↦ h.2 hw⟩
    · have hnot : w ∉ ⋂ s : {s : Set K // IsClopen s ∧ (⟨z, hz⟩ : K) ∈ s}, (s : Set K) :=
        fun hmem ↦ hw (hcc hmem)
      simp only [Set.mem_iInter, not_forall] at hnot
      obtain ⟨s, hs⟩ := hnot; exact ⟨s, fun h ↦ hs h.1⟩
  obtain ⟨I, hI⟩ := IsCompact.elim_finite_subfamily_closed isCompact_univ F
    (fun s ↦ s.2.1.isClosed.inter (hW.preimage continuous_subtype_val).isClosed_compl)
    (by simpa using hF_inter)
  let V : Set K := ⋂ s ∈ I, (s : Set K)
  have hV_clopen : IsClopen V := by
    suffices ∀ (J : Finset {s : Set K // IsClopen s ∧ (⟨z, hz⟩ : K) ∈ s}),
        IsClopen (⋂ s ∈ J, (s : Set K)) from this I
    intro J; induction J using Finset.induction_on with
    | empty => simp [isClopen_univ]
    | insert a s _ ih => rw [Finset.set_biInter_insert]; exact a.2.1.inter ih
  refine ⟨V, hV_clopen, Set.mem_iInter₂.mpr fun s _ ↦ s.2.2, ?_⟩
  rintro _ ⟨w, hwV, rfl⟩; by_contra hwW
  exact Set.disjoint_left.mp hI (Set.mem_univ w)
    (Set.mem_iInter₂.mpr fun s hs ↦ ⟨Set.mem_iInter₂.mp hwV s hs, hwW⟩)

private lemma connectedComponentIn_subset_of_clopen {K : Set ℂ} {z : ℂ} (hz : z ∈ K)
    {V : Set K} (hV : IsClopen V) (hzV : (⟨z, hz⟩ : K) ∈ V) :
    connectedComponentIn K z ⊆ Subtype.val '' V := by
  have hpre : IsPreconnected (Subtype.val ⁻¹' connectedComponentIn K z : Set K) := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
    have himg : Subtype.val '' (Subtype.val ⁻¹' connectedComponentIn K z : Set K) =
        connectedComponentIn K z := by
      ext w
      simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right,
        exists_eq_right]
      exact ⟨fun ⟨_, hw⟩ ↦ hw, fun hw ↦ ⟨connectedComponentIn_subset K z hw, hw⟩⟩
    rw [himg]; exact isPreconnected_connectedComponentIn
  have hsub_cc : (Subtype.val ⁻¹' connectedComponentIn K z : Set K) ⊆
      connectedComponent (⟨z, hz⟩ : K) :=
    hpre.subset_connectedComponent (mem_connectedComponentIn hz)
  intro w hw
  exact ⟨⟨w, connectedComponentIn_subset K z hw⟩,
    hV.connectedComponent_subset hzV (hsub_cc hw), rfl⟩

private lemma spectrum_smul_eq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : X →L[ℂ] X) {a : ℂ} (ha : a ≠ 0) :
    spectrum ℂ (a • T) = (fun z : ℂ ↦ a * z) '' spectrum ℂ T := by
  ext w; simp only [_root_.spectrum.mem_iff, Set.mem_image]
  constructor
  · intro hw
    refine ⟨a⁻¹ * w, fun hinv ↦ hw ?_, mul_inv_cancel_left₀ ha w⟩
    have heq : algebraMap ℂ (X →L[ℂ] X) w - a • T =
        algebraMap ℂ (X →L[ℂ] X) a * (algebraMap ℂ (X →L[ℂ] X) (a⁻¹ * w) - T) := by
      simp only [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_sub, smul_smul,
        mul_inv_cancel_left₀ ha]
    rw [heq]; exact ((Ne.isUnit ha).map (algebraMap ℂ (X →L[ℂ] X))).mul hinv
  · rintro ⟨z, hz, rfl⟩ hinv; apply hz
    have heq : algebraMap ℂ (X →L[ℂ] X) z - T =
        algebraMap ℂ (X →L[ℂ] X) a⁻¹ * (algebraMap ℂ (X →L[ℂ] X) (a * z) - a • T) := by
      simp only [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_sub, smul_smul,
        inv_mul_cancel_left₀ ha, inv_mul_cancel₀ ha, one_smul]
    rw [heq]; exact ((Ne.isUnit (inv_ne_zero ha)).map (algebraMap ℂ (X →L[ℂ] X))).mul hinv

private lemma isOpen_preimage_mul_image_clopen {K : Set ℂ} {V : Set K} (hV : IsClopen V)
    {rInv : ℂ} (hrInv : rInv ≠ 0) {S : Set ℂ} (hS : S = (fun z : ℂ ↦ rInv * z) '' K) :
    IsOpen (Subtype.val ⁻¹' ((fun z : ℂ ↦ rInv * z) '' (Subtype.val '' V)) : Set S) := by
  let f : S → K := fun w ↦ ⟨rInv⁻¹ * w.1, by
    obtain ⟨z, hzK, hzw⟩ : w.1 ∈ (fun z : ℂ ↦ rInv * z) '' K := hS ▸ w.2
    exact (show rInv⁻¹ * w.1 = z by rw [← hzw, ← mul_assoc, inv_mul_cancel₀ hrInv, one_mul]) ▸ hzK⟩
  have heq : (Subtype.val ⁻¹' ((fun z : ℂ ↦ rInv * z) '' (Subtype.val '' V)) : Set S) =
      f ⁻¹' V := by
    ext ⟨w, hw⟩; simp only [Set.mem_preimage, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨⟨z, hzK⟩, hzV, rfl⟩, hzw⟩
      have hEq : rInv⁻¹ * w = z := by rw [← hzw, ← mul_assoc, inv_mul_cancel₀ hrInv, one_mul]
      convert hzV
    · intro hwV
      refine ⟨rInv⁻¹ * w, ⟨⟨rInv⁻¹ * w, ?_⟩, hwV, rfl⟩, mul_inv_cancel_left₀ hrInv w⟩
      obtain ⟨z, hzK, hzw⟩ : w ∈ (fun z : ℂ ↦ rInv * z) '' K := hS ▸ hw
      exact (show rInv⁻¹ * w = z by rw [← hzw, ← mul_assoc, inv_mul_cancel₀ hrInv, one_mul]) ▸ hzK
  rw [heq]; exact hV.isOpen.preimage ((continuous_const.mul continuous_subtype_val).subtype_mk _)

private lemma holoCalc_indicator_ne_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] [Nontrivial X] {S : X →L[ℂ] X} {U : Set ℂ} (hU : IsOpen U)
    (hSU : spectrum ℂ S ⊆ U) {χ : ℂ → ℂ} (hχ : DifferentiableOn ℂ χ U)
    {σ : Set ℂ} (hσ_ne : σ.Nonempty) (hσ_sub : σ ⊆ spectrum ℂ S)
    (hχ_one : ∀ w ∈ σ, χ w = 1) :
    ContinuousLinearMap.holoCalc U χ S ≠ 0 := by
  intro h0; obtain ⟨w, hw⟩ := hσ_ne
  have h1_mem : (1 : ℂ) ∈ spectrum ℂ (ContinuousLinearMap.holoCalc U χ S) := by
    rw [ContinuousLinearMap.spectrum_holoCalc hU hSU hχ]; exact ⟨w, hσ_sub hw, hχ_one w hw⟩
  rw [h0, _root_.spectrum.zero_eq, Set.mem_singleton_iff] at h1_mem
  exact one_ne_zero h1_mem

private lemma isClosed_range_idempotent {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {P : X →L[ℂ] X} (hP : P * P = P) :
    IsClosed (LinearMap.range P.toLinearMap : Set X) := by
  have heq : (LinearMap.range P.toLinearMap : Set X) = {x : X | P x = x} := by
    ext x; simp only [SetLike.mem_coe, LinearMap.mem_range, ContinuousLinearMap.coe_coe,
      Set.mem_ofPred_eq]
    refine ⟨?_, fun hx ↦ ⟨x, hx⟩⟩
    rintro ⟨v, rfl⟩; simpa [mul_apply_eq_comp] using DFunLike.congr_fun hP v
  rw [heq]; exact isClosed_eq P.continuous continuous_id

private lemma spectrum_restrict_holoCalc_indicator_subset {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] {S P : X →L[ℂ] X} {U U_i U_rest : Set ℂ}
    (hU : IsOpen U) (hUi : IsOpen U_i) (hUr : IsOpen U_rest)
    (hU_eq : U = U_i ∪ U_rest) (hdisj : Disjoint U_i U_rest) (hSU : spectrum ℂ S ⊆ U)
    {χ : ℂ → ℂ} (hχ_diff : DifferentiableOn ℂ χ U)
    (hχ_def : χ = setIndicatorC U_i)
    (hP_def : P = ContinuousLinearMap.holoCalc U χ S) (hP_idem : P * P = P)
    (hX_inv : ∀ x ∈ LinearMap.range P.toLinearMap, S x ∈ LinearMap.range P.toLinearMap) :
    spectrum ℂ (S.restrict hX_inv) ⊆ U_i := by
  classical
  intro w hw; by_contra hwUi
  let ψ : ℂ → ℂ := fun z ↦ if z ∈ U_i then (w - z)⁻¹ else 0
  have hψ_diff : DifferentiableOn ℂ ψ U := fun z hz ↦ by
    rw [hU_eq] at hz
    rcases hz with hz1 | hz2
    · have hinv_on : DifferentiableOn ℂ (fun u ↦ (w - u)⁻¹) U_i := fun u hu ↦
        (((differentiableAt_const w).sub differentiableAt_id).inv
          fun h0 ↦ hwUi (by have : w = u := sub_eq_zero.mp h0; rwa [this])).differentiableWithinAt
      exact (hinv_on.congr fun u hu ↦
        ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hu)).differentiableAt
        (hUi.mem_nhds hz1) |>.differentiableWithinAt
    · exact ((differentiableOn_const (0 : ℂ)).congr fun u hu ↦
        ite_eq_right_iff.mpr fun hmem ↦
          False.elim (Set.disjoint_left.mp hdisj hmem hu)).differentiableAt
        (hUr.mem_nhds hz2) |>.differentiableWithinAt
  let Q : X →L[ℂ] X := ContinuousLinearMap.holoCalc U ψ S
  have hPQ : P * Q = Q := by
    rw [hP_def, ← ContinuousLinearMap.holoCalc_mul hU hSU hχ_diff hψ_diff]
    refine ContinuousLinearMap.holoCalc_congr hU hSU fun z _ ↦ ?_
    rw [hχ_def]; by_cases hz1 : z ∈ U_i
    · simp [setIndicatorC_of_mem hz1, ψ, hz1]
    · simp [setIndicatorC_of_notMem hz1, ψ, hz1]
  let X_i : Submodule ℂ X := LinearMap.range P.toLinearMap
  have hQ_inv : ∀ x ∈ X_i, Q x ∈ X_i := fun x _ ↦
    ⟨Q x, by simpa [mul_apply_eq_comp] using DFunLike.congr_fun hPQ x⟩
  let Q_i : X_i →L[ℂ] X_i := Q.restrict hQ_inv
  have hden_diff : DifferentiableOn ℂ (fun z : ℂ ↦ w - z) U :=
    (differentiableOn_const w).fun_sub differentiableOn_id
  have hden_op : ContinuousLinearMap.holoCalc U (fun z : ℂ ↦ w - z) S =
      w • (1 : X →L[ℂ] X) - S := by
    simpa only [id_eq, ContinuousLinearMap.holoCalc_const w hU hSU,
      ContinuousLinearMap.holoCalc_id hU hSU] using
      ContinuousLinearMap.holoCalc_sub hU hSU (differentiableOn_const w) differentiableOn_id
  have hleft_op : (w • (1 : X →L[ℂ] X) - S) * Q = P := by
    rw [← hden_op, hP_def, ← ContinuousLinearMap.holoCalc_mul hU hSU hden_diff hψ_diff]
    refine ContinuousLinearMap.holoCalc_congr hU hSU fun z _ ↦ ?_
    rw [hχ_def]; by_cases hz1 : z ∈ U_i
    · simp only [ψ, ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot hz1)),
        setIndicatorC_of_mem hz1]
      exact mul_inv_cancel₀ fun h0 ↦ hwUi (by have : w = z := sub_eq_zero.mp h0; rwa [this])
    · simp [ψ, hz1, setIndicatorC_of_notMem hz1]
  have hright_op : Q * (w • (1 : X →L[ℂ] X) - S) = P := by
    rw [← hden_op, hP_def, ← ContinuousLinearMap.holoCalc_mul hU hSU hψ_diff hden_diff]
    refine ContinuousLinearMap.holoCalc_congr hU hSU fun z _ ↦ ?_
    rw [hχ_def]; by_cases hz1 : z ∈ U_i
    · simp only [ψ, ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot hz1)),
        setIndicatorC_of_mem hz1]
      exact inv_mul_cancel₀ fun h0 ↦ hwUi (by have : w = z := sub_eq_zero.mp h0; rwa [this])
    · simp [ψ, hz1, setIndicatorC_of_notMem hz1]
  have h_id_range : ∀ {A : X →L[ℂ] X}, A * P = P →
      ∀ y : LinearMap.range P.toLinearMap, A y.1 = y.1 := by
    rintro A hAP ⟨_, ⟨v, rfl⟩⟩
    have hPv : P (P v) = P v := by simpa [mul_apply_eq_comp] using DFunLike.congr_fun hP_idem v
    simpa [mul_apply_eq_comp, hPv] using DFunLike.congr_fun hAP (P v)
  have hleft_P : ((w • (1 : X →L[ℂ] X) - S) * Q) * P = P := by rw [hleft_op, hP_idem]
  have hright_P : (Q * (w • (1 : X →L[ℂ] X) - S)) * P = P := by rw [hright_op, hP_idem]
  apply hw; rw [resolventSet, Set.mem_ofPred_eq, Algebra.algebraMap_eq_smul_one]
  refine ⟨⟨w • 1 - S.restrict hX_inv, Q_i,
    ContinuousLinearMap.ext fun y ↦
      Subtype.ext (by simpa [Q_i, mul_apply_eq_comp] using h_id_range hleft_P y),
    ContinuousLinearMap.ext fun y ↦
      Subtype.ext (by simpa [Q_i, mul_apply_eq_comp] using h_id_range hright_P y)⟩, rfl⟩

private lemma tendsto_pow_zero_of_spectrum_subset_ball {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {S : E →L[ℂ] E}
    (hspec : spectrum ℂ S ⊆ Metric.ball (0 : ℂ) 1) :
    Tendsto (fun n : ℕ ↦ S ^ n) atTop (nhds 0) := by
  have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ (1 - z)⁻¹) (Metric.ball (0 : ℂ) 1) := fun z hz ↦ by
    have hne : 1 - z ≠ 0 := fun h0 ↦ by
      have h1 : z = 1 := (sub_eq_zero.mp h0).symm
      rw [h1, Metric.mem_ball, dist_zero_right, norm_one] at hz; linarith
    exact ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).inv hne
      |>.differentiableWithinAt
  have hsum_op := ContinuousLinearMap.holoCalc_hasSum_pow (c := fun _ ↦ (1 : ℂ))
    Metric.isOpen_ball (Subset.refl _) hspec hdiff fun z hz ↦ by
      rw [Metric.mem_ball, dist_zero_right] at hz
      simpa only [one_mul] using hasSum_geometric_of_norm_lt_one hz
  simpa only [one_smul] using hsum_op.summable.tendsto_atTop_zero

/-- **Theorem 4.1**: if $T \in \mathcal{B}(X)$ is a super-recurrent operator on a complex
Banach space with $\sigma(T) \neq \{0\}$, then there exists $R > 0$ such that every connected
component of $\sigma(T)$ intersects the circle $\{z \in \mathbb{C} : |z| = R\}$. -/
theorem IsSuperRecurrent.exists_sphere_inter_connectedComponent_spectrum
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {T : X →L[ℂ] X} (hT : IsSuperRecurrent T) (hspec : spectrum ℂ T ≠ {0}) :
    ∃ R : ℝ, 0 < R ∧ ∀ z ∈ spectrum ℂ T,
      (connectedComponentIn (spectrum ℂ T) z ∩ Metric.sphere (0 : ℂ) R).Nonempty := by
  by_cases hsub : Subsingleton X
  · refine ⟨1, zero_lt_one, fun z hz ↦ False.elim ?_⟩
    apply hz; rw [resolventSet, Set.mem_ofPred_eq]
    exact ⟨⟨0, 0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩, Subsingleton.elim _ _⟩
  have : Nontrivial X := not_subsingleton_iff_nontrivial.mp hsub
  let K : Set ℂ := spectrum ℂ T
  have hK_comp : IsCompact K := _root_.spectrum.isCompact T
  have hK_ne : K.Nonempty := _root_.spectrum.nonempty T
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  by_contra hcontra; push Not at hcontra
  let A : Set ℝ := {R : ℝ | 0 < R ∧ ∃ z ∈ K, connectedComponentIn K z ⊆ Metric.ball (0 : ℂ) R}
  let B : Set ℝ :=
    {R : ℝ | 0 < R ∧ ∃ z ∈ K, connectedComponentIn K z ⊆ (Metric.closedBall (0 : ℂ) R)ᶜ}
  have hcover : Set.Ioi (0 : ℝ) ⊆ A ∪ B := fun R hR ↦ by
    obtain ⟨z, hzK, hdisj⟩ := hcontra R hR
    have hconn_norm : IsConnected ((fun w : ℂ ↦ ‖w‖) '' connectedComponentIn K z) :=
      ⟨⟨‖z‖, z, mem_connectedComponentIn hzK, rfl⟩,
        isPreconnected_connectedComponentIn.image _ continuous_norm.continuousOn⟩
    have hsub_compl : ((fun w : ℂ ↦ ‖w‖) '' connectedComponentIn K z) ⊆ Set.Iio R ∪ Set.Ioi R := by
      rintro _ ⟨w, hw, rfl⟩
      refine lt_or_gt_of_ne fun heq ↦ ?_
      have : w ∈ connectedComponentIn K z ∩ Metric.sphere (0 : ℂ) R :=
        ⟨hw, by simpa [Metric.mem_sphere, dist_zero_right] using heq⟩
      rw [hdisj] at this; exact this
    rcases hconn_norm.isPreconnected.subset_or_subset isOpen_Iio isOpen_Ioi
        (Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_gt h2 h1) hsub_compl with hlt | hgt
    · exact Or.inl ⟨hR, z, hzK, fun w hw ↦ by
        simpa [Metric.mem_ball, dist_zero_right] using hlt ⟨w, hw, rfl⟩⟩
    · exact Or.inr ⟨hR, z, hzK, fun w hw ↦ by
        simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hgt ⟨w, hw, rfl⟩⟩
  have hA_open : IsOpen A := by
    rw [Metric.isOpen_iff]; rintro R₀ ⟨hR₀, z, hzK, hsub⟩
    obtain ⟨V, hV_clopen, hzV, hVW⟩ :=
      clopen_subset_of_connectedComponentIn_subset hK_comp hzK Metric.isOpen_ball hsub
    obtain ⟨w₀, hw₀V, hw₀_max⟩ := (hV_clopen.isClosed.isCompact.image
      continuous_subtype_val).exists_isMaxOn ⟨z, ⟨⟨z, hzK⟩, hzV, rfl⟩⟩ continuous_norm.continuousOn
    have hw₀_lt : ‖w₀‖ < R₀ := by simpa [Metric.mem_ball, dist_zero_right] using hVW hw₀V
    refine ⟨(R₀ - ‖w₀‖) / 2, by positivity, fun {R} hR_dist ↦ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hR_dist
    have hR_gt : ‖w₀‖ < R := by linarith [hR_dist.1]
    refine ⟨(norm_nonneg w₀).trans_lt hR_gt, z, hzK,
      (connectedComponentIn_subset_of_clopen hzK hV_clopen hzV).trans fun w hw ↦ ?_⟩
    rw [Metric.mem_ball, dist_zero_right]; exact (hw₀_max hw).trans_lt hR_gt
  have hB_open : IsOpen B := by
    rw [Metric.isOpen_iff]; rintro R₀ ⟨hR₀, z, hzK, hsub⟩
    obtain ⟨V, hV_clopen, hzV, hVW⟩ := clopen_subset_of_connectedComponentIn_subset
      hK_comp hzK Metric.isClosed_closedBall.isOpen_compl hsub
    obtain ⟨w₀, hw₀V, hw₀_min⟩ := (hV_clopen.isClosed.isCompact.image
      continuous_subtype_val).exists_isMinOn ⟨z, ⟨⟨z, hzK⟩, hzV, rfl⟩⟩ continuous_norm.continuousOn
    have hw₀_gt : R₀ < ‖w₀‖ := by
      simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hVW hw₀V
    refine ⟨min (R₀ / 2) ((‖w₀‖ - R₀) / 2), lt_min (by positivity) (by positivity),
      fun {R} hR_dist ↦ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hR_dist
    have hR_pos : 0 < R := by linarith [hR_dist.1, min_le_left (R₀ / 2) ((‖w₀‖ - R₀) / 2)]
    have hR_lt : R < ‖w₀‖ := by linarith [hR_dist.2, min_le_right (R₀ / 2) ((‖w₀‖ - R₀) / 2)]
    refine ⟨hR_pos, z, hzK,
      (connectedComponentIn_subset_of_clopen hzK hV_clopen hzV).trans fun w hw ↦ ?_⟩
    rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
    exact hR_lt.trans_le (hw₀_min hw)
  have hA_ne : (Set.Ioi (0 : ℝ) ∩ A).Nonempty := by
    obtain ⟨R₁, hR₁_ball⟩ := hK_comp.isBounded.subset_ball (0 : ℂ)
    obtain ⟨z₀, hz₀K⟩ := hK_ne
    have hR_pos : 0 < max R₁ 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    exact ⟨max R₁ 1, hR_pos, hR_pos, z₀, hz₀K,
      (connectedComponentIn_subset K z₀).trans
        (hR₁_ball.trans (Metric.ball_subset_ball (le_max_left _ _)))⟩
  have hB_ne : (Set.Ioi (0 : ℝ) ∩ B).Nonempty := by
    by_cases h0K : (0 : ℂ) ∈ K
    · obtain ⟨z₁, hz₁K, hz₁0⟩ : ∃ z₁ ∈ K, z₁ ≠ 0 := by
        by_contra hall; push Not at hall; apply hspec; ext w
        exact ⟨fun hw ↦ hall w hw, fun hw ↦ by rw [Set.mem_singleton_iff.mp hw]; exact h0K⟩
      have hex_not_cc : ∃ z' ∈ K, z' ∉ connectedComponentIn K 0 := by
        by_contra hall; push Not at hall
        have hz₁_pos : 0 < ‖z₁‖ := norm_pos_iff.mpr hz₁0
        rcases hcover (show (0 : ℝ) < ‖z₁‖ / 2 by positivity) with
          ⟨_, z', hz'K, hsub'⟩ | ⟨_, z', hz'K, hsub'⟩
        · rw [(connectedComponentIn_eq (hall z' hz'K)).symm] at hsub'
          have hz₁_lt := hsub' (hall z₁ hz₁K)
          rw [Metric.mem_ball, dist_zero_right] at hz₁_lt; linarith
        · rw [(connectedComponentIn_eq (hall z' hz'K)).symm] at hsub'
          have h0_gt := hsub' (mem_connectedComponentIn h0K)
          rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, norm_zero, not_le]
            at h0_gt; linarith
      obtain ⟨z', hz'K, hz'_not⟩ := hex_not_cc
      have hz'_not_sub : (⟨z', hz'K⟩ : K) ∉ connectedComponent (⟨0, h0K⟩ : K) := fun hmem ↦
        hz'_not ((isConnected_connectedComponent.isPreconnected.image _
          continuous_subtype_val.continuousOn).subset_connectedComponentIn
          ⟨⟨0, h0K⟩, mem_connectedComponent, rfl⟩ (by rintro _ ⟨w, _, rfl⟩; exact w.2)
          ⟨⟨z', hz'K⟩, hmem, rfl⟩)
      rw [connectedComponent_eq_iInter_isClopen (⟨0, h0K⟩ : K), Set.mem_iInter, not_forall]
        at hz'_not_sub
      obtain ⟨s, hs_not⟩ := hz'_not_sub
      let V : Set K := (s : Set K)ᶜ
      have hV_clopen : IsClopen V := s.2.1.compl
      have h0_not_V : (0 : ℂ) ∉ Subtype.val '' V := by
        rintro ⟨w, hwV, hw0⟩; exact hwV ((Subtype.ext hw0 : w = ⟨0, h0K⟩) ▸ s.2.2)
      obtain ⟨w₀, hw₀V, hw₀_min⟩ := (hV_clopen.isClosed.isCompact.image
        continuous_subtype_val).exists_isMinOn ⟨z', ⟨⟨z', hz'K⟩, hs_not, rfl⟩⟩
        continuous_norm.continuousOn
      have hw₀_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr fun h0 ↦ h0_not_V (h0 ▸ hw₀V)
      refine ⟨‖w₀‖ / 2, half_pos hw₀_pos, half_pos hw₀_pos, z', hz'K,
        (connectedComponentIn_subset_of_clopen hz'K hV_clopen hs_not).trans fun w hw ↦ ?_⟩
      rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
      have hmin : ‖w₀‖ ≤ ‖w‖ := hw₀_min hw; linarith
    · obtain ⟨r, hr, hr_ball⟩ := Metric.isOpen_iff.mp hK_comp.isClosed.isOpen_compl 0 h0K
      obtain ⟨z₀, hz₀K⟩ := hK_ne
      refine ⟨r / 2, half_pos hr, half_pos hr, z₀, hz₀K, fun w hw ↦ ?_⟩
      rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right]
      intro hle
      exact hr_ball (Metric.mem_ball.mpr (by rw [dist_zero_right]; linarith))
        (connectedComponentIn_subset K z₀ hw)
  obtain ⟨R, hR_pos, ⟨_, z₁, hz₁K, hsub₁⟩, ⟨_, z₂, hz₂K, hsub₂⟩⟩ :=
    isConnected_Ioi.isPreconnected A B hA_open hB_open hcover hA_ne hB_ne
  obtain ⟨V₁, hV₁_clopen, hz₁V₁, hV₁W⟩ :=
    clopen_subset_of_connectedComponentIn_subset hK_comp hz₁K Metric.isOpen_ball hsub₁
  obtain ⟨V₂, hV₂_clopen, hz₂V₂, hV₂W⟩ := clopen_subset_of_connectedComponentIn_subset
    hK_comp hz₂K Metric.isClosed_closedBall.isOpen_compl hsub₂
  let rInv : ℂ := ((R : ℂ)⁻¹)
  have hrInv_ne : rInv ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hR_pos.ne')
  have hrInv_norm : ‖rInv‖ = R⁻¹ := by
    simp [rInv, Complex.norm_real, Real.norm_of_nonneg hR_pos.le]
  let S : X →L[ℂ] X := rInv • T
  have hS : IsSuperRecurrent S := isSuperRecurrent_smul hT hrInv_ne
  have hS_spec : spectrum ℂ S = (fun z : ℂ ↦ rInv * z) '' K := spectrum_smul_eq T hrInv_ne
  let σ₁ : Set ℂ := (fun z : ℂ ↦ rInv * z) '' (Subtype.val '' V₁)
  let σ₂ : Set ℂ := (fun z : ℂ ↦ rInv * z) '' (Subtype.val '' V₂)
  let σ₃ : Set ℂ := spectrum ℂ S \ (σ₁ ∪ σ₂)
  have hσ₁_ne : σ₁.Nonempty := ⟨rInv * z₁, ⟨z₁, ⟨⟨z₁, hz₁K⟩, hz₁V₁, rfl⟩, rfl⟩⟩
  have hσ₂_ne : σ₂.Nonempty := ⟨rInv * z₂, ⟨z₂, ⟨⟨z₂, hz₂K⟩, hz₂V₂, rfl⟩, rfl⟩⟩
  have hσ₁_ball : σ₁ ⊆ Metric.ball (0 : ℂ) 1 := by
    rintro _ ⟨w, hw, rfl⟩
    have hw_lt : ‖w‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hV₁W hw
    rw [Metric.mem_ball, dist_zero_right, norm_mul, hrInv_norm]
    exact (inv_mul_lt_iff₀ hR_pos).mpr (by simpa using hw_lt)
  have hσ₂_compl : σ₂ ⊆ (Metric.closedBall (0 : ℂ) 1)ᶜ := by
    rintro _ ⟨w, hw, rfl⟩
    have hw_gt : R < ‖w‖ := by
      simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hV₂W hw
    rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, norm_mul, hrInv_norm, not_le]
    exact (lt_inv_mul_iff₀ hR_pos).mpr (by simpa using hw_gt)
  have hσ₁_sub : σ₁ ⊆ spectrum ℂ S := by
    rw [hS_spec]; rintro _ ⟨_, ⟨v, _, rfl⟩, rfl⟩; exact ⟨v.1, v.2, rfl⟩
  have hσ₂_sub : σ₂ ⊆ spectrum ℂ S := by
    rw [hS_spec]; rintro _ ⟨_, ⟨v, _, rfl⟩, rfl⟩; exact ⟨v.1, v.2, rfl⟩
  have hσ₁_comp : IsCompact σ₁ :=
    (hV₁_clopen.isClosed.isCompact.image continuous_subtype_val).image
      (continuous_const.mul continuous_id)
  have hσ₂_comp : IsCompact σ₂ :=
    (hV₂_clopen.isClosed.isCompact.image continuous_subtype_val).image
      (continuous_const.mul continuous_id)
  have hσ₃_comp : IsCompact σ₃ := by
    have hclosed_sub : IsClosed (Subtype.val ⁻¹' σ₃ : Set (spectrum ℂ S)) := by
      have heq : (Subtype.val ⁻¹' σ₃ : Set (spectrum ℂ S)) =
          ((Subtype.val ⁻¹' σ₁ : Set (spectrum ℂ S)) ∪
            (Subtype.val ⁻¹' σ₂ : Set (spectrum ℂ S)))ᶜ := by ext w; simp [σ₃]
      rw [heq]
      exact ((isOpen_preimage_mul_image_clopen hV₁_clopen hrInv_ne hS_spec).union
        (isOpen_preimage_mul_image_clopen hV₂_clopen hrInv_ne hS_spec)).isClosed_compl
    have : CompactSpace (spectrum ℂ S) :=
      isCompact_iff_compactSpace.mp (_root_.spectrum.isCompact S)
    have himg : Subtype.val '' (Subtype.val ⁻¹' σ₃ : Set (spectrum ℂ S)) = σ₃ := by
      ext w; simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right,
        exists_eq_right]
      exact ⟨fun ⟨_, hw⟩ ↦ hw, fun hw ↦ ⟨hw.1, hw⟩⟩
    rw [← himg]; exact hclosed_sub.isCompact.image continuous_subtype_val
  have hdisj₁₂ : Disjoint σ₁ σ₂ :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ hσ₂_compl h2 (Metric.ball_subset_closedBall (hσ₁_ball h1))
  obtain ⟨W₁₂, W₃, hW₁₂_open, hW₃_open, hσ₁₂_sub, hσ₃_sub, hdisj_W₁₂_W₃⟩ :=
    SeparatedNhds.of_isCompact_isCompact (hσ₁_comp.union hσ₂_comp) hσ₃_comp
      ((Set.disjoint_left.mpr fun _ h1 (h3 : _ ∈ σ₃) ↦ h3.2 (Or.inl h1)).union_left
        (Set.disjoint_left.mpr fun _ h2 (h3 : _ ∈ σ₃) ↦ h3.2 (Or.inr h2)))
  obtain ⟨W₁, W₂, hW₁_open, hW₂_open, hσ₁_W₁, hσ₂_W₂, hdisj_W₁_W₂⟩ :=
    SeparatedNhds.of_isCompact_isCompact hσ₁_comp hσ₂_comp hdisj₁₂
  let U₁ : Set ℂ := W₁ ∩ W₁₂ ∩ Metric.ball (0 : ℂ) 1
  let U₂ : Set ℂ := W₂ ∩ W₁₂ ∩ (Metric.closedBall (0 : ℂ) 1)ᶜ
  let U₃ : Set ℂ := W₃
  have hU₁_open : IsOpen U₁ := (hW₁_open.inter hW₁₂_open).inter Metric.isOpen_ball
  have hU₂_open : IsOpen U₂ :=
    (hW₂_open.inter hW₁₂_open).inter Metric.isClosed_closedBall.isOpen_compl
  have hσ₁_U₁ : σ₁ ⊆ U₁ := fun z hz ↦ ⟨⟨hσ₁_W₁ hz, hσ₁₂_sub (Or.inl hz)⟩, hσ₁_ball hz⟩
  have hσ₂_U₂ : σ₂ ⊆ U₂ := fun z hz ↦ ⟨⟨hσ₂_W₂ hz, hσ₁₂_sub (Or.inr hz)⟩, hσ₂_compl hz⟩
  have hdisj_U₁₂ : Disjoint U₁ U₂ :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ Set.disjoint_left.mp hdisj_W₁_W₂ h1.1.1 h2.1.1
  have hdisj_U₁₃ : Disjoint U₁ U₃ :=
    Set.disjoint_left.mpr fun _ h1 h3 ↦ Set.disjoint_left.mp hdisj_W₁₂_W₃ h1.1.2 h3
  have hdisj_U₂₃ : Disjoint U₂ U₃ :=
    Set.disjoint_left.mpr fun _ h2 h3 ↦ Set.disjoint_left.mp hdisj_W₁₂_W₃ h2.1.2 h3
  let U : Set ℂ := U₁ ∪ U₂ ∪ U₃
  have hU_open : IsOpen U := (hU₁_open.union hU₂_open).union hW₃_open
  have hSU : spectrum ℂ S ⊆ U := fun z hz ↦ by
    by_cases h1 : z ∈ σ₁
    · exact Or.inl (Or.inl (hσ₁_U₁ h1))
    · by_cases h2 : z ∈ σ₂
      · exact Or.inl (Or.inr (hσ₂_U₂ h2))
      · exact Or.inr (hσ₃_sub ⟨hz, fun h12 ↦ h12.elim h1 h2⟩)
  let χ₁ : ℂ → ℂ := setIndicatorC U₁
  let χ₂ : ℂ → ℂ := setIndicatorC U₂
  have hχ_diff_of : ∀ {V₁ V₂ V₃ : Set ℂ}, IsOpen V₁ → IsOpen V₂ → IsOpen V₃ →
      Disjoint V₁ V₂ → Disjoint V₁ V₃ →
      DifferentiableOn ℂ (setIndicatorC V₁) (V₁ ∪ V₂ ∪ V₃) :=
    fun hV₁ hV₂ hV₃ hd₁₂ hd₁₃ z hz ↦ by
      rcases hz with (hz1 | hz2) | hz3
      · exact ((differentiableOn_const (1 : ℂ)).congr fun w hw ↦
          setIndicatorC_of_mem hw).differentiableAt
          (hV₁.mem_nhds hz1) |>.differentiableWithinAt
      · exact ((differentiableOn_const (0 : ℂ)).congr fun w hw ↦
          setIndicatorC_of_notMem (Set.disjoint_right.mp hd₁₂ hw)).differentiableAt
          (hV₂.mem_nhds hz2) |>.differentiableWithinAt
      · exact ((differentiableOn_const (0 : ℂ)).congr fun w hw ↦
          setIndicatorC_of_notMem (Set.disjoint_right.mp hd₁₃ hw)).differentiableAt
          (hV₃.mem_nhds hz3) |>.differentiableWithinAt
  have hχ₁_diff : DifferentiableOn ℂ χ₁ U :=
    hχ_diff_of hU₁_open hU₂_open hW₃_open hdisj_U₁₂ hdisj_U₁₃
  have hχ₂_diff : DifferentiableOn ℂ χ₂ U := by
    have hU' : U = U₂ ∪ U₁ ∪ U₃ := by ext z; simp only [U, Set.mem_union]; tauto
    rw [hU']; exact hχ_diff_of hU₂_open hU₁_open hW₃_open hdisj_U₁₂.symm hdisj_U₂₃
  let P₁ : X →L[ℂ] X := ContinuousLinearMap.holoCalc U χ₁ S
  let P₂ : X →L[ℂ] X := ContinuousLinearMap.holoCalc U χ₂ S
  have hP_idem_of : ∀ (V : Set ℂ), DifferentiableOn ℂ (setIndicatorC V) U →
      ContinuousLinearMap.holoCalc U (setIndicatorC V) S *
        ContinuousLinearMap.holoCalc U (setIndicatorC V) S =
      ContinuousLinearMap.holoCalc U (setIndicatorC V) S := fun V hV_diff ↦ by
    rw [← ContinuousLinearMap.holoCalc_mul hU_open hSU hV_diff hV_diff]
    refine ContinuousLinearMap.holoCalc_congr hU_open hSU fun z _ ↦ ?_
    by_cases hz : z ∈ V <;> simp [setIndicatorC_of_mem, setIndicatorC_of_notMem, hz]
  have hP_orth_of : ∀ (V₁ V₂ : Set ℂ), DifferentiableOn ℂ (setIndicatorC V₁) U →
      DifferentiableOn ℂ (setIndicatorC V₂) U → Disjoint V₁ V₂ →
      ContinuousLinearMap.holoCalc U (setIndicatorC V₁) S *
        ContinuousLinearMap.holoCalc U (setIndicatorC V₂) S = 0 := fun V₁ V₂ hV₁ hV₂ hd ↦ by
    rw [← ContinuousLinearMap.holoCalc_mul hU_open hSU hV₁ hV₂,
      ContinuousLinearMap.holoCalc_congr hU_open hSU (ψ := fun _ ↦ (0 : ℂ)) fun z _ ↦ ?_,
      ContinuousLinearMap.holoCalc_const 0 hU_open hSU, zero_smul]
    by_cases h1 : z ∈ V₁
    · simp [setIndicatorC_of_mem h1, setIndicatorC_of_notMem (Set.disjoint_left.mp hd h1)]
    · simp [setIndicatorC_of_notMem h1]
  have hP₁_idem : P₁ * P₁ = P₁ := hP_idem_of U₁ hχ₁_diff
  have hP₂_idem : P₂ * P₂ = P₂ := hP_idem_of U₂ hχ₂_diff
  have hP₁₂_zero : P₁ * P₂ = 0 := hP_orth_of U₁ U₂ hχ₁_diff hχ₂_diff hdisj_U₁₂
  have hP₂₁_zero : P₂ * P₁ = 0 := hP_orth_of U₂ U₁ hχ₂_diff hχ₁_diff hdisj_U₁₂.symm
  have hSP₁ : S ∘L P₁ = P₁ ∘L S := ContinuousLinearMap.holoCalc_comm hU_open hSU hχ₁_diff rfl
  have hSP₂ : S ∘L P₂ = P₂ ∘L S := ContinuousLinearMap.holoCalc_comm hU_open hSU hχ₂_diff rfl
  have hP₁_ne : P₁ ≠ 0 := holoCalc_indicator_ne_zero hU_open hSU hχ₁_diff hσ₁_ne hσ₁_sub
    fun w hw ↦ setIndicatorC_of_mem (hσ₁_U₁ hw)
  have hP₂_ne : P₂ ≠ 0 := holoCalc_indicator_ne_zero hU_open hSU hχ₂_diff hσ₂_ne hσ₂_sub
    fun w hw ↦ setIndicatorC_of_mem (hσ₂_U₂ hw)
  let X₁ : Submodule ℂ X := LinearMap.range P₁.toLinearMap
  let X₂ : Submodule ℂ X := LinearMap.range P₂.toLinearMap
  have : CompleteSpace X₁ := (isClosed_range_idempotent hP₁_idem).completeSpace_coe
  have : CompleteSpace X₂ := (isClosed_range_idempotent hP₂_idem).completeSpace_coe
  have hX_inv_of : ∀ (P : X →L[ℂ] X), S ∘L P = P ∘L S →
      ∀ x ∈ LinearMap.range P.toLinearMap, S x ∈ LinearMap.range P.toLinearMap := by
    rintro P hSP _ ⟨v, rfl⟩
    exact ⟨S v, by simpa [ContinuousLinearMap.comp_apply] using (DFunLike.congr_fun hSP v).symm⟩
  let S₁ : X₁ →L[ℂ] X₁ := S.restrict (hX_inv_of P₁ hSP₁)
  let S₂ : X₂ →L[ℂ] X₂ := S.restrict (hX_inv_of P₂ hSP₂)
  have hS₁_spec : spectrum ℂ S₁ ⊆ Metric.ball (0 : ℂ) 1 :=
    (spectrum_restrict_holoCalc_indicator_subset hU_open hU₁_open (hU₂_open.union hW₃_open)
      (by simp [U, U₃, Set.union_assoc]) (hdisj_U₁₂.union_right hdisj_U₁₃) hSU hχ₁_diff rfl rfl
      hP₁_idem (hX_inv_of P₁ hSP₁)).trans fun _ h ↦ h.2
  have hS₂_spec : spectrum ℂ S₂ ⊆ (Metric.closedBall (0 : ℂ) 1)ᶜ := by
    have hU_eq₂ : U = U₂ ∪ (U₁ ∪ U₃) := by ext z; simp only [U, Set.mem_union]; tauto
    exact (spectrum_restrict_holoCalc_indicator_subset hU_open hU₂_open (hU₁_open.union hW₃_open)
      hU_eq₂ (hdisj_U₁₂.symm.union_right hdisj_U₂₃) hSU hχ₂_diff rfl rfl
      hP₂_idem (hX_inv_of P₂ hSP₂)).trans fun _ h ↦ h.2
  have hS₁_pow := tendsto_pow_zero_of_spectrum_subset_ball hS₁_spec
  obtain ⟨hS₂_unit, hS₂_inv_eq⟩ := ContinuousLinearMap.holoCalc_inv
    Metric.isClosed_closedBall.isOpen_compl hS₂_spec (by simp)
  let S₂_inv : X₂ →L[ℂ] X₂ := Ring.inverse S₂
  have hS₂_inv_spec : spectrum ℂ S₂_inv ⊆ Metric.ball (0 : ℂ) 1 := by
    rw [show S₂_inv = ContinuousLinearMap.holoCalc (Metric.closedBall (0 : ℂ) 1)ᶜ (·⁻¹) S₂ from
      hS₂_inv_eq.symm, ContinuousLinearMap.spectrum_holoCalc
        Metric.isClosed_closedBall.isOpen_compl hS₂_spec
        (differentiableOn_inv.mono fun z hz h0 ↦ hz (by simp [h0]))]
    rintro _ ⟨w, hw, rfl⟩
    have hw_gt : 1 < ‖w‖ := by
      simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hS₂_spec hw
    rw [Metric.mem_ball, dist_zero_right, norm_inv]; exact inv_lt_one_of_one_lt₀ hw_gt
  have hS₂_inv_pow := tendsto_pow_zero_of_spectrum_subset_ball hS₂_inv_spec
  obtain ⟨v₁, hv₁⟩ : ∃ v₁ : X, P₁ v₁ ≠ 0 := by
    by_contra hall; push Not at hall; exact hP₁_ne (ContinuousLinearMap.ext hall)
  obtain ⟨v₂, hv₂⟩ : ∃ v₂ : X, P₂ v₂ ≠ 0 := by
    by_contra hall; push Not at hall; exact hP₂_ne (ContinuousLinearMap.ext hall)
  let x₀ : X₁ := ⟨P₁ v₁, ⟨v₁, rfl⟩⟩
  let y₀ : X₂ := ⟨P₂ v₂, ⟨v₂, rfl⟩⟩
  obtain ⟨n, c, z, hmono, _, hz_lim, hcz_lim⟩ :=
    isSuperRecurrent_tendsto_subseq hS ((x₀ : X) + (y₀ : X))
  let x_seq : ℕ → X₁ := fun k ↦ ⟨P₁ (z k), ⟨z k, rfl⟩⟩
  let y_seq : ℕ → X₂ := fun k ↦ ⟨P₂ (z k), ⟨z k, rfl⟩⟩
  have hP₁_x₀ : P₁ (x₀ : X) = (x₀ : X) := by
    simpa [x₀, mul_apply_eq_comp] using DFunLike.congr_fun hP₁_idem v₁
  have hP₁_y₀ : P₁ (y₀ : X) = 0 := by
    simpa [y₀, mul_apply_eq_comp] using DFunLike.congr_fun hP₁₂_zero v₂
  have hP₂_x₀ : P₂ (x₀ : X) = 0 := by
    simpa [x₀, mul_apply_eq_comp] using DFunLike.congr_fun hP₂₁_zero v₁
  have hP₂_y₀ : P₂ (y₀ : X) = (y₀ : X) := by
    simpa [y₀, mul_apply_eq_comp] using DFunLike.congr_fun hP₂_idem v₂
  have hx_lim : Tendsto x_seq atTop (nhds x₀) := by
    rw [tendsto_subtype_rng]; simpa [Function.comp_def, x_seq, map_add, hP₁_x₀, hP₁_y₀] using
      (P₁.continuous.tendsto _).comp hz_lim
  have hy_lim : Tendsto y_seq atTop (nhds y₀) := by
    rw [tendsto_subtype_rng]; simpa [Function.comp_def, y_seq, map_add, hP₂_x₀, hP₂_y₀] using
      (P₂.continuous.tendsto _).comp hz_lim
  have hP_pow : ∀ (P : X →L[ℂ] X), S ∘L P = P ∘L S →
      ∀ (m : ℕ) (w : X), P ((S ^ m) w) = (S ^ m) (P w) := fun P hSP m ↦ by
    induction m with
    | zero => intro _; simp
    | succ j ih =>
      intro w; rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ← ih]
      simpa [ContinuousLinearMap.comp_apply] using (DFunLike.congr_fun hSP ((S ^ j) w)).symm
  have hS_restrict_val : ∀ {Y : Submodule ℂ X} (hY : ∀ x ∈ Y, S x ∈ Y) (m : ℕ) (w : Y),
      (((S.restrict hY) ^ m) w : X) = (S ^ m) (w : X) := fun hY m ↦ by
    induction m with
    | zero => intro _; simp
    | succ j ih =>
      intro w; rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, ← ih]; rfl
  have hcx_lim : Tendsto (fun k : ℕ ↦ c k • (S₁ ^ n k) (x_seq k)) atTop (nhds x₀) := by
    rw [tendsto_subtype_rng]
    have heq : (fun k : ℕ ↦ ((c k • (S₁ ^ n k) (x_seq k) : X₁) : X)) =
        fun k : ℕ ↦ P₁ (c k • (S ^ n k) (z k)) := by
      ext k; simp only [Submodule.coe_smul_of_tower, S₁, hS_restrict_val, x_seq, map_smul,
        hP_pow P₁ hSP₁]
    rw [heq]; simpa [Function.comp_def, map_add, hP₁_x₀, hP₁_y₀] using
      (P₁.continuous.tendsto _).comp hcz_lim
  have hcy_lim : Tendsto (fun k : ℕ ↦ c k • (S₂ ^ n k) (y_seq k)) atTop (nhds y₀) := by
    rw [tendsto_subtype_rng]
    have heq : (fun k : ℕ ↦ ((c k • (S₂ ^ n k) (y_seq k) : X₂) : X)) =
        fun k : ℕ ↦ P₂ (c k • (S ^ n k) (z k)) := by
      ext k; simp only [Submodule.coe_smul_of_tower, S₂, hS_restrict_val, y_seq, map_smul,
        hP_pow P₂ hSP₂]
    rw [heq]; simpa [Function.comp_def, map_add, hP₂_x₀, hP₂_y₀] using
      (P₂.continuous.tendsto _).comp hcz_lim
  have hS₂_inv_pow_cancel : ∀ (m : ℕ) (w : X₂), (S₂_inv ^ m) ((S₂ ^ m) w) = w := fun m ↦ by
    induction m with
    | zero => intro _; simp
    | succ j ih =>
      intro w; rw [pow_succ', pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, ih]
      simpa [mul_apply_eq_comp] using DFunLike.congr_fun (Ring.inverse_mul_cancel S₂ hS₂_unit) w
  obtain ⟨M₂, hM₂⟩ := hS₂_inv_pow.norm.bddAbove_range
  have hy₀_pos : 0 < ‖y₀‖ := norm_pos_iff.mpr fun h0 ↦ hv₂ (congrArg Subtype.val h0)
  have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr fun h0 ↦ hv₁ (congrArg Subtype.val h0)
  have hM₂_nonneg : 0 ≤ M₂ := (norm_nonneg (S₂_inv ^ 0)).trans (hM₂ ⟨0, rfl⟩)
  have hev_c_bound : ∀ᶠ k : ℕ in atTop, ‖c k‖ ≤ 4 * M₂ := by
    filter_upwards [(hy_lim.norm.eventually (lt_mem_nhds (half_lt_self hy₀_pos))),
      (hcy_lim.norm.eventually (gt_mem_nhds (by linarith : ‖y₀‖ < 2 * ‖y₀‖)))] with k hyk hcyk
    have h1 : ‖y_seq k‖ ≤ ‖S₂_inv ^ n k‖ * ‖(S₂ ^ n k) (y_seq k)‖ :=
      (congrArg norm (hS₂_inv_pow_cancel (n k) (y_seq k))).symm.trans_le
        (ContinuousLinearMap.le_opNorm _ _)
    have h2 : ‖c k‖ * (‖y₀‖ / 2) ≤ M₂ * (2 * ‖y₀‖) := by
      calc ‖c k‖ * (‖y₀‖ / 2) ≤ ‖c k‖ * ‖y_seq k‖ :=
            mul_le_mul_of_nonneg_left hyk.le (norm_nonneg _)
        _ ≤ ‖c k‖ * (‖S₂_inv ^ n k‖ * ‖(S₂ ^ n k) (y_seq k)‖) :=
            mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
        _ = ‖S₂_inv ^ n k‖ * ‖c k • (S₂ ^ n k) (y_seq k)‖ := by rw [norm_smul]; ring
        _ ≤ M₂ * (2 * ‖y₀‖) := mul_le_mul (hM₂ ⟨n k, rfl⟩) hcyk.le (norm_nonneg _) hM₂_nonneg
    nlinarith
  have hcx_zero : Tendsto (fun k : ℕ ↦ ‖c k • (S₁ ^ n k) (x_seq k)‖) atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_
      (by simpa using ((hS₁_pow.norm).comp hmono.tendsto_atTop).mul_const (4 * M₂ * (2 * ‖x₀‖)))
    filter_upwards [hev_c_bound,
      (hx_lim.norm.eventually (gt_mem_nhds (by linarith : ‖x₀‖ < 2 * ‖x₀‖)))] with k hck hxk
    rw [Real.norm_of_nonneg (norm_nonneg _), norm_smul]
    calc ‖c k‖ * ‖(S₁ ^ n k) (x_seq k)‖
        ≤ ‖c k‖ * (‖S₁ ^ n k‖ * ‖x_seq k‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ (4 * M₂) * (‖S₁ ^ n k‖ * (2 * ‖x₀‖)) :=
          mul_le_mul hck (mul_le_mul_of_nonneg_left hxk.le (norm_nonneg (S₁ ^ n k))) (by positivity)
            (by positivity)
      _ = ‖S₁ ^ n k‖ * (4 * M₂ * (2 * ‖x₀‖)) := by ring
  have h_absurd : ∀ᶠ k : ℕ in atTop, False := by
    filter_upwards [(hcx_lim.norm.eventually (lt_mem_nhds (half_lt_self hx₀_pos))),
      (hcx_zero.eventually (gt_mem_nhds (half_pos hx₀_pos)))] with k h1 h2; linarith
  exact h_absurd.exists.choose_spec

end SpectralCircle

end Papers.arxiv_2102_12170
