module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Connor Paul Wilson,
"On the Baire class of n-Dimensional Boundary Functions", arXiv:2101.12580 (v1),
https://arxiv.org/abs/2101.12580. Original paper copyright (c) 2021 Connor Paul Wilson,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See README.md. -/

public import PaperLib.SetTheory.Descriptive.TransfiniteBaire
public import Papers.arxiv_2101_12580.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.SetTheory.Ordinal.Family
import Mathlib.Topology.Order.Monotone
import Papers.arxiv_2101_12580.PlanarCrossing

/-!
# Boundary Functions for Discontinuous Functions of Transfinite Baire Class

This module formalizes Section 2 of Connor Paul Wilson, *On the Baire class of $n$-Dimensional
Boundary Functions* (`arXiv:2101.12580v1`, `wilson.tex` lines 93–175), proving that every
boundary function of a Baire-class-$\xi$ map ($\xi \ge 1$) from the upper half-plane into a
separable path-connected metric space belongs to Baire class $\xi + 1$:

1. **Closed-sandwich criterion**
   (`isBaireClass_of_forall_isOpen_exists_borel_subset_preimage_closure`):
   for $\xi \ge 2$, a map $\varphi : E \to Y$ from a metric space into a separable path-connected
   metric space lies in `Descriptive.IsBaireClass ξ` whenever every open set $U \subseteq Y$
   admits a $\boldsymbol{\Sigma}^0_{\xi + 1}(E)$ sandwich
   $\varphi^{-1}(U) \subseteq T \subseteq \varphi^{-1}(\overline{U})$.
2. **Boundary function Baire-class theorem (`isBaireClass_succ_of_isBoundaryFunction`)**:
   for $\xi \ge 1$, if $f : H \to Y$ has `Descriptive.IsBaireClass ξ f` and $\varphi : E \to Y$
   is a `IsBoundaryFunction` on $E \subseteq \partial H$, then
   `Descriptive.IsBaireClass (ξ + 1) φ` holds, proved via Kaczynski's decomposition
   $A = L_a \cup M_a$ into strip-meeting and strip-isolated boundary points and separation by
   $\boldsymbol{\Sigma}^0_{\xi + 2}$ sets on $\mathbb{R}$.

## Main declarations

- `isBaireClass_of_forall_isOpen_exists_borel_subset_preimage_closure`
- `isBaireClass_succ_of_isBoundaryFunction`

## Source correspondence

- `arXiv:2101.12580v1`, Section 2 (`wilson.tex` lines 93–175):
  - Lemma 2.2 (`wilson.tex` lines 148–170):
    `isBaireClass_of_forall_isOpen_exists_borel_subset_preimage_closure`.
  - Theorem 2.1 (`wilson.tex` lines 95–147, 171–175):
    `isBaireClass_succ_of_isBoundaryFunction`.
-/

public section

namespace Papers.arxiv_2101_12580

open Filter Function Metric Set TopologicalSpace Topology

/-! ### 1. Closed-sandwich criterion for transfinite Baire classes (Lemma 2.2) -/

/-- Closed-sandwich criterion for `Descriptive.IsBaireClass ξ` (`2 ≤ ξ`): if `E` and `Y` are
metric spaces with `Y` separable and path-connected, and for every open set `U ⊆ Y` there exists a
set `T : Set E` satisfying `Descriptive.IsSelivanovSigma0 (ξ + 1) T`, `φ ⁻¹' U ⊆ T`, and
`T ⊆ φ ⁻¹' closure U`, then `Descriptive.IsBaireClass ξ φ`. -/
theorem isBaireClass_of_forall_isOpen_exists_borel_subset_preimage_closure
    {E Y : Type*} [MetricSpace E] [MetricSpace Y] [SeparableSpace Y] [PathConnectedSpace Y]
    {ξ : Ordinal} (hξ : 2 ≤ ξ) {φ : E → Y}
    (hφ : ∀ U : Set Y, IsOpen U →
      ∃ T : Set E, Descriptive.IsSelivanovSigma0 (ξ + 1) T ∧
        φ ⁻¹' U ⊆ T ∧ T ⊆ φ ⁻¹' closure U) :
    Descriptive.IsBaireClass ξ φ :=
  Descriptive.isBaireClass_of_forall_isOpen_exists_isSelivanovSigma0_subset_preimage_closure hξ hφ

/-! ### 2. Boundary functions of Baire-class-$\xi$ maps (Theorem 2.1) -/

section Helpers

universe u

private lemma isBaireClass_lift {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {α : Ordinal.{0}} {f : X → Y} (hf : Descriptive.IsBaireClass α f) :
    Descriptive.IsBaireClass (Ordinal.lift.{u, 0} α) f := by
  induction hf with
  | zero hfc => simpa only [Ordinal.lift_zero] using Descriptive.IsBaireClass.zero hfc
  | limit hα η g hη _ hlim ih =>
    exact Descriptive.IsBaireClass.limit (Ordinal.lift_one ▸ Ordinal.lift_le.mpr hα)
      (fun n ↦ Ordinal.lift.{u, 0} (η n)) g (fun n ↦ Ordinal.lift_lt.mpr (hη n)) ih hlim

private lemma exists_ordinal_zero_isBaireClass {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {ξ : Ordinal.{u}} {f : X → Y} (hf : Descriptive.IsBaireClass ξ f) :
    ∃ ξ₀ : Ordinal.{0}, Ordinal.lift.{u, 0} ξ₀ ≤ ξ ∧ Descriptive.IsBaireClass ξ₀ f := by
  induction hf with
  | zero hfc => exact ⟨0, by simp, .zero hfc⟩
  | @limit ξ hξ η g hη _ f' hlim ih =>
    choose ξ₀ hξ₀_le hξ₀_bc using ih
    let ζ : Ordinal.{0} := ⨆ n : ℕ, (ξ₀ n + 1)
    have h1ζ : (1 : Ordinal.{0}) ≤ ζ :=
      (le_add_left (le_rfl : (1 : Ordinal.{0}) ≤ 1)).trans
        (Ordinal.le_iSup (fun n ↦ ξ₀ n + 1) 0)
    have hη₀ (n : ℕ) : ξ₀ n < ζ := Ordinal.lt_iSup_add_one ξ₀ n
    refine ⟨ζ, ?_, .limit h1ζ ξ₀ g hη₀ hξ₀_bc hlim⟩
    by_cases hmem : ξ ∈ Set.range Ordinal.lift.{u, 0}
    · obtain ⟨ξ', rfl⟩ := hmem
      refine Ordinal.lift_le.mpr (Ordinal.iSup_add_one_le fun n ↦ ?_)
      exact Ordinal.lift_lt.mp ((hξ₀_le n).trans_lt (hη n))
    · exact le_of_not_ge fun hge ↦ hmem (Ordinal.mem_range_lift_of_le hge)

private lemma exists_isSelivanovSigma0_sep_L {ξ : Ordinal.{0}} (hξ : 1 ≤ ξ)
    {A B : Set ℝ} (hAB : Disjoint A B) {γ : ℝ → Set ℂ}
    (hγ : ∀ x ∈ A ∪ B, IsUpperHalfPlaneArcAt (x : ℂ) (γ x))
    (hdj_γ : ∀ a ∈ A, ∀ b ∈ B, Disjoint (γ a) (γ b)) :
    let L_a : Set ℝ :=
      {x ∈ A | ∀ n : ℕ, 1 ≤ n → ∃ y ∈ A ∪ B, y ≠ x ∧ ArcsMeetInStrip (γ y) (y : ℂ) (γ x) (x : ℂ) n}
    ∃ T_L : Set ℝ, Descriptive.IsSelivanovSigma0 ((ξ + 1) + 1) T_L ∧
      L_a ⊆ T_L ∧ Disjoint T_L B := by
  classical
  intro L_a
  have hy_ex (n : ℕ) (hn : 1 ≤ n) (x : ℝ) (hx : x ∈ L_a) :
      ∃ y ∈ A ∪ B, y ≠ x ∧ ArcsMeetInStrip (γ y) (y : ℂ) (γ x) (x : ℂ) n :=
    hx.2 n hn
  let y_L : ℕ → ℝ → ℝ := fun n x ↦
    if h : 1 ≤ n ∧ x ∈ L_a then (hy_ex n h.1 x h.2).choose else x + 1
  have hy_spec {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ L_a) :
      y_L n x ∈ A ∪ B ∧ y_L n x ≠ x ∧
        ArcsMeetInStrip (γ (y_L n x)) (y_L n x : ℂ) (γ x) (x : ℂ) n := by
    simpa only [y_L, dite_eq_left (⟨hn, hx⟩ : 1 ≤ n ∧ x ∈ L_a)] using
      (hy_ex n hn x hx).choose_spec
  have hy_A {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ L_a) : y_L n x ∈ A := by
    obtain ⟨hyC, _, hy_meet⟩ := hy_spec hn hx
    refine hyC.resolve_right fun hyB ↦ ?_
    exact not_arcsMeetInStrip_of_disjoint (hdj_γ x hx.1 (y_L n x) hyB).symm hy_meet
  let W : ℕ → Set ℝ := fun n ↦ ⋃ x ∈ L_a, Set.Icc (min x (y_L n x)) (max x (y_L n x))
  have hW_cnt {n : ℕ} (hn : 1 ≤ n) : (W n \ interior (W n)).Countable :=
    countable_sdiff_interior_biUnion_Icc fun x hx ↦
      min_lt_max.mpr (hy_spec hn hx).2.1.symm
  have hW_disj {n : ℕ} (hn : 1 ≤ n) {b : ℝ} (hbB : b ∈ B)
      (hb_line : (γ b ∩ upperHalfPlaneLine n).Nonempty) : b ∉ W n := by
    intro hbW
    obtain ⟨x, hxL, hmin, hmax⟩ := mem_iUnion₂.mp hbW
    have hxA : x ∈ A := hxL.1
    have hyA : y_L n x ∈ A := hy_A hn hxL
    have hbx : b ≠ x := fun h ↦ disjoint_left.mp hAB (h ▸ hxA) hbB
    have hby : b ≠ y_L n x := fun h ↦ disjoint_left.mp hAB (h ▸ hyA) hbB
    have hdj_union : Disjoint (γ b) (γ x ∪ γ (y_L n x)) :=
      disjoint_union_right.mpr ⟨(hdj_γ x hxA b hbB).symm, (hdj_γ (y_L n x) hyA b hbB).symm⟩
    have hdj_union' : Disjoint (γ b) (γ (y_L n x) ∪ γ x) :=
      union_comm (γ x) (γ (y_L n x)) ▸ hdj_union
    have hmeet := (hy_spec hn hxL).2.2
    have hemp : γ b ∩ upperHalfPlaneLine n = ∅ := by
      rcases le_total x (y_L n x) with hxy | hyx
      · rw [min_eq_left hxy] at hmin
        rw [max_eq_right hxy] at hmax
        exact inter_upperHalfPlaneLine_eq_empty_of_arcsMeetInStrip hn
          (lt_of_le_of_ne hmin hbx.symm) (lt_of_le_of_ne hmax hby)
          hmeet.symm (hγ b (Or.inr hbB)) hdj_union
      · rw [min_eq_right hyx] at hmin
        rw [max_eq_left hyx] at hmax
        exact inter_upperHalfPlaneLine_eq_empty_of_arcsMeetInStrip hn
          (lt_of_le_of_ne hmin hby.symm) (lt_of_le_of_ne hmax hbx)
          hmeet (hγ b (Or.inr hbB)) hdj_union'
    exact hb_line.ne_empty hemp
  let E_L : Set ℝ := ⋃ n ∈ Set.Ici (1 : ℕ), ((W n \ interior (W n)) ∩ L_a)
  let G_L : Set ℝ := ⋂ n ∈ Set.Ici (1 : ℕ), interior (W n)
  let T_L : Set ℝ := E_L ∪ G_L
  have h2_le_succ : (2 : Ordinal.{0}) ≤ ξ + 1 := by
    rw [show (2 : Ordinal.{0}) = 1 + 1 by norm_num]; gcongr
  have h2_le : (2 : Ordinal.{0}) ≤ (ξ + 1) + 1 := h2_le_succ.trans le_self_add
  have h2_lt : (2 : Ordinal.{0}) < (ξ + 1) + 1 := Order.lt_add_one_iff.mpr h2_le_succ
  have hEL_cnt : E_L.Countable :=
    (Set.to_countable (Set.Ici (1 : ℕ))).biUnion fun n hn ↦
      (hW_cnt hn).mono inter_subset_left
  have hEL_sig : Descriptive.IsSelivanovSigma0 ((ξ + 1) + 1) E_L :=
    hEL_cnt.isSelivanovSigma0_two.mono h2_le
  have hGL_pi0 : Descriptive.IsSelivanovPi0 2 G_L :=
    Descriptive.IsSelivanovPi0.biInter (Set.to_countable _) (by norm_num) fun _ _ ↦
      isOpen_interior.isSelivanovPi0_two
  have hGL_sig : Descriptive.IsSelivanovSigma0 ((ξ + 1) + 1) G_L :=
    hGL_pi0.isSelivanovSigma0_of_lt h2_lt
  refine ⟨T_L, hEL_sig.union hGL_sig, fun x hxL ↦ ?_, disjoint_left.mpr fun b hbT hbB ↦ ?_⟩
  · by_cases hG : ∀ n ∈ Set.Ici (1 : ℕ), x ∈ interior (W n)
    · exact Or.inr (mem_iInter₂.mpr hG)
    · push Not at hG
      obtain ⟨n, hn, hx_not_int⟩ := hG
      have hxW : x ∈ W n := mem_iUnion₂.mpr ⟨x, hxL, min_le_left x _, le_max_left x _⟩
      exact Or.inl (mem_iUnion₂.mpr ⟨n, hn, ⟨hxW, hx_not_int⟩, hxL⟩)
  · rcases hbT with hbE | hbG
    · obtain ⟨_, _, _, hbL⟩ := mem_iUnion₂.mp hbE
      exact disjoint_left.mp hAB hbL.1 hbB
    · obtain ⟨N, hN1, hN_line⟩ := exists_nat_inter_upperHalfPlaneLine_nonempty (hγ b (Or.inr hbB))
      have hbW : b ∈ W N := interior_subset (mem_iInter₂.mp hbG N hN1)
      exact hW_disj hN1 hbB (hN_line N le_rfl) hbW

private lemma exists_monotone_extension_on {K : Set ℝ} {u : ℝ → ℝ}
    (hu_bound : ∀ x ∈ K, x - 1 ≤ u x ∧ u x ≤ x + 1)
    (hu_mono : StrictMonoOn u K) :
    ∃ g : ℝ → ℝ, Monotone g ∧ ∀ ⦃x : ℝ⦄, x ∈ K → g x = u x := by
  classical
  let g : ℝ → ℝ := fun z ↦
    if ({x ∈ K | x ≤ z}).Nonempty then sSup (u '' {x ∈ K | x ≤ z}) else sInf (u '' K) - 1
  have hbddAbove (z : ℝ) : BddAbove (u '' {x ∈ K | x ≤ z}) := by
    refine ⟨z + 1, ?_⟩
    rintro _ ⟨x, ⟨hxK, hxz⟩, rfl⟩
    exact (hu_bound x hxK).2.trans (by linarith)
  have hbddBelow (z : ℝ) (hnot : ¬ ({x ∈ K | x ≤ z}).Nonempty) : BddBelow (u '' K) := by
    refine ⟨z - 1, ?_⟩
    rintro _ ⟨x, hxK, rfl⟩
    have hzx : z < x := lt_of_not_ge fun hxz ↦ hnot ⟨x, hxK, hxz⟩
    exact (by linarith : z - 1 ≤ x - 1).trans (hu_bound x hxK).1
  refine ⟨g, fun z₁ z₂ hz ↦ ?_, fun x hxK ↦ ?_⟩
  · dsimp only [g]
    by_cases h₁ : ({x ∈ K | x ≤ z₁}).Nonempty
    · have h₂ : ({x ∈ K | x ≤ z₂}).Nonempty :=
        h₁.mono fun x hx ↦ ⟨(Set.mem_ofPred_eq.mp hx).1, (Set.mem_ofPred_eq.mp hx).2.trans hz⟩
      rw [ite_eq_left h₁, ite_eq_left h₂]
      exact csSup_le_csSup (hbddAbove z₂) (h₁.image u)
        (image_mono fun x hx ↦
          ⟨(Set.mem_ofPred_eq.mp hx).1, (Set.mem_ofPred_eq.mp hx).2.trans hz⟩)
    · by_cases h₂ : ({x ∈ K | x ≤ z₂}).Nonempty
      · rw [ite_eq_right h₁, ite_eq_left h₂]
        obtain ⟨x₀, hx₀⟩ := h₂
        have hinf : sInf (u '' K) ≤ u x₀ :=
          csInf_le (hbddBelow z₁ h₁) (mem_image_of_mem u hx₀.1)
        have hsup : u x₀ ≤ sSup (u '' {x ∈ K | x ≤ z₂}) :=
          le_csSup (hbddAbove z₂) (mem_image_of_mem u hx₀)
        linarith
      · rw [ite_eq_right h₁, ite_eq_right h₂]
  · have hne : ({y ∈ K | y ≤ x}).Nonempty := ⟨x, hxK, le_rfl⟩
    dsimp only [g]
    rw [ite_eq_left hne]
    refine le_antisymm (csSup_le (hne.image u) ?_)
      (le_csSup (hbddAbove x) (mem_image_of_mem u ⟨hxK, le_rfl⟩))
    rintro _ ⟨y, ⟨hyK, hyx⟩, rfl⟩
    rcases eq_or_lt_of_le hyx with rfl | hlt
    · exact le_rfl
    · exact (hu_mono hyK hxK hlt).le

private lemma exists_isSelivanovSigma0_sep_M_piece {Y : Type*} [TopologicalSpace Y]
    [PseudoMetrizableSpace Y] {ξ : Ordinal.{0}} (hξ : 1 ≤ ξ)
    {f : ↥UpperHalfPlane.upperHalfPlaneSet → Y} (hf : Descriptive.IsBaireClass ξ f)
    {U V : Set Y} (hV : IsOpen V) (hUV : Disjoint U V)
    {A B : Set ℝ} {γ : ℝ → Set ℂ}
    (hγ : ∀ x ∈ A ∪ B, IsUpperHalfPlaneArcAt (x : ℂ) (γ x))
    (hball : ∀ x ∈ A ∪ B, γ x ⊆ {z : ℂ | ‖z - (x : ℂ)‖ ≤ 1})
    (hfA : ∀ x ∈ A, ∀ z : ↥UpperHalfPlane.upperHalfPlaneSet, (z : ℂ) ∈ γ x → f z ∈ U)
    (hfB : ∀ x ∈ B, ∀ z : ↥UpperHalfPlane.upperHalfPlaneSet, (z : ℂ) ∈ γ x → f z ∈ V)
    {m : ℕ} (hm : 1 ≤ m) {K_m : Set ℝ} (hK_sub : K_m ⊆ A)
    (hK_line : ∀ x ∈ K_m, (γ x ∩ upperHalfPlaneLine m).Nonempty)
    (hK_nomeet : ∀ x ∈ K_m, ∀ y ∈ A ∪ B, y ≠ x → ¬ ArcsMeetInStrip (γ x) (x : ℂ) (γ y) (y : ℂ) m) :
    ∃ (S Exc : Set ℝ), Exc.Countable ∧ Descriptive.IsSelivanovPi0 (ξ + 1) S ∧
      K_m ∩ Excᶜ ⊆ S ∧ ∀ b ∈ B, (γ b ∩ upperHalfPlaneLine m).Nonempty → b ∉ S := by
  classical
  have h1_le_succ : (1 : Ordinal.{0}) ≤ ξ + 1 := hξ.trans le_self_add
  have h2_le_succ : (2 : Ordinal.{0}) ≤ ξ + 1 := by
    rw [show (2 : Ordinal.{0}) = 1 + 1 by norm_num]; gcongr
  let D_m : Set ℝ := {x ∈ A ∪ B | (γ x ∩ upperHalfPlaneLine m).Nonempty}
  let u_m : ℝ → ℝ := fun x ↦
    if hx : x ∈ D_m then (arcFirstHitPoint (hγ x hx.1) hm hx.2).re else 0
  have hu_bound {x : ℝ} (hx : x ∈ D_m) : x - 1 ≤ u_m x ∧ u_m x ≤ x + 1 := by
    have hnorm := norm_arcFirstHitPoint_sub_le_one (hγ x hx.1) hm hx.2 (hball x hx.1)
    have hre : u_m x - x = (arcFirstHitPoint (hγ x hx.1) hm hx.2 - (x : ℂ)).re := by
      simp [u_m, dite_eq_left hx]
    have habs : |u_m x - x| ≤ 1 := hre ▸ (Complex.abs_re_le_norm _).trans hnorm
    exact ⟨by linarith [(abs_le.mp habs).1], by linarith [(abs_le.mp habs).2]⟩
  have hu_lt_of_K {x y : ℝ} (hxK : x ∈ K_m) (hyD : y ∈ D_m) (hxy : x < y) :
      u_m x < u_m y := by
    have hxD : x ∈ D_m := ⟨Or.inl (hK_sub hxK), hK_line x hxK⟩
    simpa only [u_m, dite_eq_left hxD, dite_eq_left hyD] using
      re_arcFirstHitPoint_lt_of_not_arcsMeetInStrip hm hxy (hγ x hxD.1) (hγ y hyD.1)
        hxD.2 hyD.2 (hK_nomeet x hxK y hyD.1 hxy.ne')
  have hu_gt_of_K {x y : ℝ} (hxK : x ∈ K_m) (hyD : y ∈ D_m) (hyx : y < x) :
      u_m y < u_m x := by
    have hxD : x ∈ D_m := ⟨Or.inl (hK_sub hxK), hK_line x hxK⟩
    simpa only [u_m, dite_eq_left hxD, dite_eq_left hyD] using
      re_arcFirstHitPoint_lt_of_not_arcsMeetInStrip hm hyx (hγ y hyD.1) (hγ x hxD.1)
        hyD.2 hxD.2 fun h ↦ hK_nomeet x hxK y hyD.1 hyx.ne h.symm
  obtain ⟨g_m, hg_mono, hg_eq⟩ := exists_monotone_extension_on
    (fun x hxK ↦ hu_bound ⟨Or.inl (hK_sub hxK), hK_line x hxK⟩)
    (fun x hxK y hyK hxy ↦ hu_lt_of_K hxK ⟨Or.inl (hK_sub hyK), hK_line y hyK⟩ hxy)
  have hm_pos : (0 : ℝ) < (m : ℝ)⁻¹ :=
    inv_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero (by omega))
  let lineMap_m : ℝ → ↥UpperHalfPlane.upperHalfPlaneSet := fun u ↦
    ⟨(u : ℂ) + (((m : ℝ)⁻¹ : ℝ) : ℂ) * Complex.I, by simp [hm_pos]⟩
  have hlineMap_cont : Continuous lineMap_m :=
    (Complex.continuous_ofReal.add continuous_const).subtype_mk _
  let V_m : Set ℝ := lineMap_m ⁻¹' (f ⁻¹' V)
  have hVm_pi0 : Descriptive.IsSelivanovPi0 (ξ + 1) V_mᶜ :=
    Descriptive.isSelivanovPi0_compl_iff.mpr
      ((hf.isSelivanovSigma0_preimage hV).preimage hlineMap_cont)
  have hline_mem_gamma {x : ℝ} (hxD : x ∈ D_m) : (lineMap_m (u_m x) : ℂ) ∈ γ x := by
    have hpt_eq : (lineMap_m (u_m x) : ℂ) = arcFirstHitPoint (hγ x hxD.1) hm hxD.2 :=
      Complex.ext (by simp [lineMap_m, u_m, dite_eq_left hxD]) (by simp [lineMap_m])
    exact hpt_eq ▸ arcFirstHitPoint_mem (hγ x hxD.1) hm hxD.2
  let C_cont : Set ℝ := {z : ℝ | ContinuousAt g_m z}
  let Exc : Set ℝ := {z : ℝ | ¬ ContinuousAt g_m z} ∪ (closure K_m \ bilateralAcc K_m)
  have hExc_cnt : Exc.Countable :=
    hg_mono.countable_not_continuousAt.union (countable_closure_sdiff_bilateralAcc K_m)
  have hg_rest_cont : Continuous (C_cont.domRestrict g_m) :=
    continuous_iff_continuousAt.mpr fun z ↦ z.2.comp continuous_subtype_val.continuousAt
  obtain ⟨Q_m, hQm_pi0, hQm_eq⟩ :=
    Topology.IsInducing.subtypeVal.isSelivanovPi0_iff.mp (hVm_pi0.preimage hg_rest_cont)
  have hQ_iff {z : ℝ} (hz : z ∈ C_cont) : z ∈ Q_m ↔ g_m z ∈ V_mᶜ := by
    have hmem : (⟨z, hz⟩ : ↥C_cont) ∈ (Subtype.val : ↥C_cont → ℝ) ⁻¹' Q_m ↔
        (⟨z, hz⟩ : ↥C_cont) ∈ (C_cont.domRestrict g_m) ⁻¹' V_mᶜ := by rw [← hQm_eq]
    simpa only [mem_preimage, domRestrict_apply] using hmem
  let S : Set ℝ := closure K_m ∩ Excᶜ ∩ Q_m
  have hS_pi0 : Descriptive.IsSelivanovPi0 (ξ + 1) S :=
    ((isClosed_closure.isSelivanovPi0_one.mono h1_le_succ).inter
      ((Descriptive.isSelivanovPi0_compl_iff.mpr hExc_cnt.isSelivanovSigma0_two).mono
        h2_le_succ)).inter hQm_pi0
  refine ⟨S, Exc, hExc_cnt, hS_pi0, fun x ⟨hxK, hx_nExc⟩ ↦ ?_, fun b hbB hb_line hbS ↦ ?_⟩
  · have hx_cont : x ∈ C_cont := by
      rw [Set.mem_ofPred_eq]
      by_contra h
      exact hx_nExc (Or.inl h)
    refine ⟨⟨subset_closure hxK, hx_nExc⟩, (hQ_iff hx_cont).mpr ?_⟩
    rw [hg_eq hxK]
    intro hVm
    exact disjoint_left.mp hUV
      (hfA x (hK_sub hxK) (lineMap_m (u_m x))
        (hline_mem_gamma ⟨Or.inl (hK_sub hxK), hK_line x hxK⟩))
      hVm
  · obtain ⟨⟨hb_cl, hb_nExc⟩, hbQ⟩ := hbS
    have hb_cont : ContinuousAt g_m b := by_contra fun h ↦ hb_nExc (Or.inl h)
    have hb_bilat : b ∈ bilateralAcc K_m :=
      by_contra fun h ↦ hb_nExc (Or.inr ⟨hb_cl, h⟩)
    have hbg_notVm : g_m b ∈ V_mᶜ := (hQ_iff hb_cont).mp hbQ
    have hbilat := mem_bilateralAcc_iff.mp hb_bilat
    have hxl_ex (k : ℕ) : ∃ x ∈ Ioo (b - ((k : ℝ) + 1)⁻¹) b ∩ K_m, True := by
      obtain ⟨x, hx⟩ := hbilat.1 ((k : ℝ) + 1)⁻¹ (by positivity)
      exact ⟨x, hx, trivial⟩
    have hxr_ex (k : ℕ) : ∃ x ∈ Ioo b (b + ((k : ℝ) + 1)⁻¹) ∩ K_m, True := by
      obtain ⟨x, hx⟩ := hbilat.2 ((k : ℝ) + 1)⁻¹ (by positivity)
      exact ⟨x, hx, trivial⟩
    let x_l : ℕ → ℝ := fun k ↦ (hxl_ex k).choose
    let x_r : ℕ → ℝ := fun k ↦ (hxr_ex k).choose
    have hxl_spec (k : ℕ) : x_l k ∈ Ioo (b - ((k : ℝ) + 1)⁻¹) b ∩ K_m :=
      (hxl_ex k).choose_spec.1
    have hxr_spec (k : ℕ) : x_r k ∈ Ioo b (b + ((k : ℝ) + 1)⁻¹) ∩ K_m :=
      (hxr_ex k).choose_spec.1
    have hinv_tendsto : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa only [one_div] using
        (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) _ _)
    have hxl_tendsto : Tendsto x_l atTop (𝓝 b) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa using tendsto_const_nhds.sub hinv_tendsto) tendsto_const_nhds
        (fun k ↦ (hxl_spec k).1.1.le) (fun k ↦ (hxl_spec k).1.2.le)
    have hxr_tendsto : Tendsto x_r atTop (𝓝 b) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le
        tendsto_const_nhds (by simpa using tendsto_const_nhds.add hinv_tendsto)
        (fun k ↦ (hxr_spec k).1.1.le) (fun k ↦ (hxr_spec k).1.2.le)
    have hbD : b ∈ D_m := ⟨Or.inr hbB, hb_line⟩
    have hle_ub : g_m b ≤ u_m b := by
      refine le_of_tendsto (hb_cont.tendsto.comp hxl_tendsto) (Eventually.of_forall fun k ↦ ?_)
      dsimp only [Function.comp_apply]
      rw [hg_eq (hxl_spec k).2]
      exact (hu_lt_of_K (hxl_spec k).2 hbD (hxl_spec k).1.2).le
    have hge_ub : u_m b ≤ g_m b := by
      refine ge_of_tendsto (hb_cont.tendsto.comp hxr_tendsto) (Eventually.of_forall fun k ↦ ?_)
      dsimp only [Function.comp_apply]
      rw [hg_eq (hxr_spec k).2]
      exact (hu_gt_of_K (hxr_spec k).2 hbD (hxr_spec k).1.1).le
    have hgb_eq : g_m b = u_m b := le_antisymm hle_ub hge_ub
    exact hbg_notVm (hgb_eq ▸ hfB b hbB (lineMap_m (u_m b)) (hline_mem_gamma hbD))

private lemma exists_isSelivanovSigma0_sep_M {Y : Type*} [TopologicalSpace Y]
    [PseudoMetrizableSpace Y] {ξ : Ordinal.{0}} (hξ : 1 ≤ ξ)
    {f : ↥UpperHalfPlane.upperHalfPlaneSet → Y} (hf : Descriptive.IsBaireClass ξ f)
    {U V : Set Y} (hV : IsOpen V) (hUV : Disjoint U V)
    {A B : Set ℝ} (hAB : Disjoint A B) {γ : ℝ → Set ℂ}
    (hγ : ∀ x ∈ A ∪ B, IsUpperHalfPlaneArcAt (x : ℂ) (γ x))
    (hball : ∀ x ∈ A ∪ B, γ x ⊆ {z : ℂ | ‖z - (x : ℂ)‖ ≤ 1})
    (hfA : ∀ x ∈ A, ∀ z : ↥UpperHalfPlane.upperHalfPlaneSet, (z : ℂ) ∈ γ x → f z ∈ U)
    (hfB : ∀ x ∈ B, ∀ z : ↥UpperHalfPlane.upperHalfPlaneSet, (z : ℂ) ∈ γ x → f z ∈ V) :
    let M_a : Set ℝ :=
      {x ∈ A | ∃ n : ℕ, 1 ≤ n ∧
        ∀ y ∈ A ∪ B, y ≠ x → ¬ ArcsMeetInStrip (γ x) (x : ℂ) (γ y) (y : ℂ) n}
    ∃ T_M : Set ℝ, Descriptive.IsSelivanovSigma0 ((ξ + 1) + 1) T_M ∧
      M_a ⊆ T_M ∧ Disjoint T_M B := by
  classical
  intro M_a
  let n_M : ℝ → ℕ := fun x ↦ if hx : x ∈ M_a then hx.2.choose else 1
  have hn_M_spec {x : ℝ} (hx : x ∈ M_a) :
      1 ≤ n_M x ∧ ∀ y ∈ A ∪ B, y ≠ x → ¬ ArcsMeetInStrip (γ x) (x : ℂ) (γ y) (y : ℂ) (n_M x) := by
    simpa only [n_M, dite_eq_left hx] using hx.2.choose_spec
  let K_Ma : ℕ → Set ℝ := fun m ↦ {x ∈ M_a | (γ x ∩ upperHalfPlaneLine m).Nonempty ∧ n_M x ≤ m}
  have hpiece (m : ℕ) :
      ∃ (S Exc : Set ℝ), 1 ≤ m →
        Exc.Countable ∧ Descriptive.IsSelivanovPi0 (ξ + 1) S ∧
        K_Ma m ∩ Excᶜ ⊆ S ∧ ∀ b ∈ B, (γ b ∩ upperHalfPlaneLine m).Nonempty → b ∉ S := by
    by_cases hm : 1 ≤ m
    · have hK_sub_m : K_Ma m ⊆ A := fun x hx ↦ by
        dsimp only [K_Ma] at hx; rw [Set.mem_ofPred_eq] at hx; exact hx.1.1
      have hK_line_m : ∀ x ∈ K_Ma m, (γ x ∩ upperHalfPlaneLine m).Nonempty := fun x hx ↦ by
        dsimp only [K_Ma] at hx; rw [Set.mem_ofPred_eq] at hx; exact hx.2.1
      have hK_nomeet_m : ∀ x ∈ K_Ma m, ∀ y ∈ A ∪ B, y ≠ x →
          ¬ ArcsMeetInStrip (γ x) (x : ℂ) (γ y) (y : ℂ) m := fun x hx y hy hyx hmeet ↦ by
        dsimp only [K_Ma] at hx; rw [Set.mem_ofPred_eq] at hx
        exact (hn_M_spec hx.1).2 y hy hyx (hmeet.mono_ge (hn_M_spec hx.1).1 hx.2.2)
      obtain ⟨S, Exc, hExc, hS, hK_S, hb_S⟩ :=
        exists_isSelivanovSigma0_sep_M_piece hξ hf hV hUV hγ hball hfA hfB hm
          hK_sub_m hK_line_m hK_nomeet_m
      exact ⟨S, Exc, fun _ ↦ ⟨hExc, hS, hK_S, hb_S⟩⟩
    · exact ⟨∅, ∅, fun h ↦ absurd h hm⟩
  choose S Exc hpiece_spec using hpiece
  let Exc_A : Set ℝ := M_a ∩ ⋃ m ∈ Set.Ici (1 : ℕ), Exc m
  let T_M : Set ℝ := Exc_A ∪ ⋃ N ∈ Set.Ici (1 : ℕ), ⋂ m ∈ Set.Ici N, S m
  have h1_le_succ : (1 : Ordinal.{0}) ≤ ξ + 1 := hξ.trans le_self_add
  have h2_le_succ : (2 : Ordinal.{0}) ≤ ξ + 1 := by
    rw [show (2 : Ordinal.{0}) = 1 + 1 by norm_num]; gcongr
  have h2_le : (2 : Ordinal.{0}) ≤ (ξ + 1) + 1 := h2_le_succ.trans le_self_add
  have h1_le_3 : (1 : Ordinal.{0}) ≤ (ξ + 1) + 1 :=
    (by norm_num : (1 : Ordinal.{0}) ≤ 2).trans h2_le
  have hExcA_cnt : Exc_A.Countable :=
    ((Set.to_countable (Set.Ici (1 : ℕ))).biUnion fun m hm ↦ (hpiece_spec m hm).1).mono
      inter_subset_right
  have hExcA_sig : Descriptive.IsSelivanovSigma0 ((ξ + 1) + 1) Exc_A :=
    hExcA_cnt.isSelivanovSigma0_two.mono h2_le
  have hUnion_sig :
      Descriptive.IsSelivanovSigma0 ((ξ + 1) + 1)
        (⋃ N ∈ Set.Ici (1 : ℕ), ⋂ m ∈ Set.Ici N, S m) := by
    refine Descriptive.IsSelivanovSigma0.biUnion (Set.to_countable _) h1_le_3 fun N hN ↦ ?_
    refine (Descriptive.IsSelivanovPi0.biInter (Set.to_countable _) h1_le_succ fun m hm ↦
      (hpiece_spec m (hN.trans hm)).2.1).isSelivanovSigma0_of_lt (Order.lt_add_one_iff.mpr le_rfl)
  refine ⟨T_M, hExcA_sig.union hUnion_sig, fun x hxM ↦ ?_, disjoint_left.mpr fun b hbT hbB ↦ ?_⟩
  · by_cases hxExc : x ∈ ⋃ m ∈ Set.Ici (1 : ℕ), Exc m
    · exact Or.inl ⟨hxM, hxExc⟩
    · obtain ⟨N₀, _, hN₀_line⟩ := exists_nat_inter_upperHalfPlaneLine_nonempty (hγ x (Or.inl hxM.1))
      refine Or.inr (mem_iUnion₂.mpr ⟨max (max 1 N₀) (n_M x), le_trans (le_max_left 1 N₀)
        (le_max_left _ _), mem_iInter₂.mpr fun m hm ↦ ?_⟩)
      have hm1 : 1 ≤ m := le_trans (le_trans (le_max_left 1 N₀) (le_max_left _ _)) hm
      have hmN₀ : N₀ ≤ m := le_trans (le_trans (le_max_right 1 N₀) (le_max_left _ _)) hm
      have hmnM : n_M x ≤ m := le_trans (le_max_right _ _) hm
      have hxnot : x ∉ Exc m := fun hxm ↦ hxExc (mem_iUnion₂.mpr ⟨m, hm1, hxm⟩)
      exact (hpiece_spec m hm1).2.2.1 ⟨⟨hxM, hN₀_line m hmN₀, hmnM⟩, hxnot⟩
  · rcases hbT with hbE | hbU
    · exact disjoint_left.mp hAB hbE.1.1 hbB
    · obtain ⟨N, hN1, hbN⟩ := mem_iUnion₂.mp hbU
      obtain ⟨N_b, hNb1, hb_line⟩ :=
        exists_nat_inter_upperHalfPlaneLine_nonempty (hγ b (Or.inr hbB))
      let m := max N N_b
      exact (hpiece_spec m (le_trans hN1 (le_max_left N N_b))).2.2.2 b hbB
        (hb_line m (le_max_right N N_b)) (mem_iInter₂.mp hbN m (le_max_left N N_b))

private lemma isBaireClass_succ_of_isBoundaryFunction_zero {Y : Type*} [MetricSpace Y]
    [SeparableSpace Y] [PathConnectedSpace Y] {ξ : Ordinal.{0}} (hξ : 1 ≤ ξ)
    {f : ↥UpperHalfPlane.upperHalfPlaneSet → Y} (hf : Descriptive.IsBaireClass ξ f)
    {E : Set ℂ} (hE : E ⊆ frontier UpperHalfPlane.upperHalfPlaneSet)
    {φ : ↥E → Y} (hφ : IsBoundaryFunction f E φ) :
    Descriptive.IsBaireClass (ξ + 1) φ := by
  classical
  have h2 : (2 : Ordinal.{0}) ≤ ξ + 1 := by
    rw [show (2 : Ordinal.{0}) = 1 + 1 by norm_num]; gcongr
  refine isBaireClass_of_forall_isOpen_exists_borel_subset_preimage_closure h2
    fun U hU ↦ ?_
  let V : Set Y := (closure U)ᶜ
  have hV : IsOpen V := isClosed_closure.isOpen_compl
  have hUV : Disjoint U V := disjoint_compl_right.mono_left subset_closure
  let A : Set ℝ := {x : ℝ | ∃ hx : (x : ℂ) ∈ E, φ ⟨(x : ℂ), hx⟩ ∈ U}
  let B : Set ℝ := {x : ℝ | ∃ hx : (x : ℂ) ∈ E, φ ⟨(x : ℂ), hx⟩ ∈ V}
  have hAB : Disjoint A B := disjoint_left.mpr fun x ⟨hx₁, hxU⟩ ⟨hx₂, hxV⟩ ↦
    disjoint_left.mp hUV hxU (by simpa using hxV)
  have harc_ex (x : ℝ) (hxC : x ∈ A ∪ B) :
      ∃ γx : Set ℂ, IsUpperHalfPlaneArcAt (x : ℂ) γx ∧
        γx ⊆ {z : ℂ | ‖z - (x : ℂ)‖ ≤ 1} ∧
        (x ∈ A → ∀ z : ↥UpperHalfPlane.upperHalfPlaneSet, (z : ℂ) ∈ γx → f z ∈ U) ∧
        (x ∈ B → ∀ z : ↥UpperHalfPlane.upperHalfPlaneSet, (z : ℂ) ∈ γx → f z ∈ V) := by
    rcases hxC with ⟨hxE, hxU⟩ | ⟨hxE, hxV⟩
    · obtain ⟨γ₀, hγ₀, htend⟩ := (isBoundaryFunction_iff.mp hφ) ⟨(x : ℂ), hxE⟩
      obtain ⟨γ', _, hγ', hball, _, hfU⟩ := hγ₀.exists_subarc_subset_closedBall htend hU hxU
      exact ⟨γ', hγ', hball, fun _ ↦ hfU, fun hxB ↦ absurd hxB (disjoint_left.mp hAB ⟨hxE, hxU⟩)⟩
    · obtain ⟨γ₀, hγ₀, htend⟩ := (isBoundaryFunction_iff.mp hφ) ⟨(x : ℂ), hxE⟩
      obtain ⟨γ', _, hγ', hball, _, hfV⟩ := hγ₀.exists_subarc_subset_closedBall htend hV hxV
      exact ⟨γ', hγ', hball, fun hxA ↦ absurd ⟨hxE, hxV⟩ (disjoint_left.mp hAB hxA), fun _ ↦ hfV⟩
  let γ : ℝ → Set ℂ := fun x ↦ if hxC : x ∈ A ∪ B then (harc_ex x hxC).choose else ∅
  have hγ (x : ℝ) (hxC : x ∈ A ∪ B) : IsUpperHalfPlaneArcAt (x : ℂ) (γ x) := by
    dsimp only [γ]; split_ifs; exact (harc_ex x hxC).choose_spec.1
  have hball (x : ℝ) (hxC : x ∈ A ∪ B) : γ x ⊆ {z : ℂ | ‖z - (x : ℂ)‖ ≤ 1} := by
    dsimp only [γ]; split_ifs; exact (harc_ex x hxC).choose_spec.2.1
  have hfA (x : ℝ) (hxA : x ∈ A) :
      ∀ z : ↥UpperHalfPlane.upperHalfPlaneSet, (z : ℂ) ∈ γ x → f z ∈ U := by
    dsimp only [γ]; split_ifs with h
    · exact (harc_ex x (Or.inl hxA)).choose_spec.2.2.1 hxA
    · exact absurd (Or.inl hxA) h
  have hfB (x : ℝ) (hxB : x ∈ B) :
      ∀ z : ↥UpperHalfPlane.upperHalfPlaneSet, (z : ℂ) ∈ γ x → f z ∈ V := by
    dsimp only [γ]; split_ifs with h
    · exact (harc_ex x (Or.inr hxB)).choose_spec.2.2.2 hxB
    · exact absurd (Or.inr hxB) h
  have hdj_γ (a : ℝ) (ha : a ∈ A) (b : ℝ) (hb : b ∈ B) : Disjoint (γ a) (γ b) := by
    rw [disjoint_left]
    intro z hza hzb
    have hzim_nonneg : 0 ≤ z.im := (hγ a (Or.inl ha)).im_nonneg hza
    rcases eq_or_lt_of_le hzim_nonneg with hzim0 | hzim_pos
    · have hzf : z ∈ frontier UpperHalfPlane.upperHalfPlaneSet := by
        rw [frontier_upperHalfPlaneSet]; exact hzim0.symm
      have hza_pt : z = (a : ℂ) := by
        have hmem : z ∈ γ a ∩ frontier UpperHalfPlane.upperHalfPlaneSet := ⟨hza, hzf⟩
        rwa [(hγ a (Or.inl ha)).inter_frontier_eq_singleton, mem_singleton_iff] at hmem
      have hzb_pt : z = (b : ℂ) := by
        have hmem : z ∈ γ b ∩ frontier UpperHalfPlane.upperHalfPlaneSet := ⟨hzb, hzf⟩
        rwa [(hγ b (Or.inr hb)).inter_frontier_eq_singleton, mem_singleton_iff] at hmem
      have hab : a = b := Complex.ofReal_injective (hza_pt.symm.trans hzb_pt)
      exact disjoint_left.mp hAB ha (hab ▸ hb)
    · exact disjoint_left.mp hUV (hfA a ha ⟨z, hzim_pos⟩ hza) (hfB b hb ⟨z, hzim_pos⟩ hzb)
  obtain ⟨T_L, hTL_sig, hL_sub, hTL_disj⟩ :=
    exists_isSelivanovSigma0_sep_L hξ hAB hγ hdj_γ
  obtain ⟨T_M, hTM_sig, hM_sub, hTM_disj⟩ :=
    exists_isSelivanovSigma0_sep_M hξ hf hV hUV hAB hγ hball hfA hfB
  let T_R : Set ℝ := T_L ∪ T_M
  have hA_sub : A ⊆ T_R := fun x hxA ↦ by
    by_cases hL : ∀ n : ℕ, 1 ≤ n →
        ∃ y ∈ A ∪ B, y ≠ x ∧ ArcsMeetInStrip (γ y) (y : ℂ) (γ x) (x : ℂ) n
    · exact Or.inl (hL_sub ⟨hxA, hL⟩)
    · push Not at hL
      obtain ⟨n, hn, hy⟩ := hL
      exact Or.inr (hM_sub ⟨hxA, n, hn, fun y hyC hyx hmeet ↦ hy y hyC hyx hmeet.symm⟩)
  have hTR_disj : Disjoint T_R B := disjoint_union_left.mpr ⟨hTL_disj, hTM_disj⟩
  let π : ↥E → ℝ := fun z ↦ (z : ℂ).re
  have hπ_cont : Continuous π := Complex.continuous_re.comp continuous_subtype_val
  have hcoe_re (z : ↥E) : ((π z : ℝ) : ℂ) = (z : ℂ) := by
    have hzim : (z : ℂ).im = 0 := by
      have hz := hE z.2
      rwa [frontier_upperHalfPlaneSet] at hz
    exact Complex.ext rfl (by simp [hzim])
  refine ⟨π ⁻¹' T_R, (hTL_sig.union hTM_sig).preimage hπ_cont, fun z hzU ↦ ?_, fun z hzT ↦ ?_⟩
  · have hz_sub : (⟨(π z : ℂ), by rw [hcoe_re z]; exact z.2⟩ : ↥E) = z := Subtype.ext (hcoe_re z)
    refine hA_sub ⟨by rw [hcoe_re z]; exact z.2, ?_⟩
    rw [hz_sub]
    exact mem_preimage.mp hzU
  · by_contra hz_not_cl
    have hz_sub : (⟨(π z : ℂ), by rw [hcoe_re z]; exact z.2⟩ : ↥E) = z := Subtype.ext (hcoe_re z)
    have hzB : π z ∈ B := ⟨by rw [hcoe_re z]; exact z.2, by rw [hz_sub]; exact hz_not_cl⟩
    exact disjoint_left.mp hTR_disj hzT hzB

end Helpers

/-- **Theorem on Baire class of boundary functions**: if `Y` is a separable path-connected metric
space, `f : ↥UpperHalfPlane.upperHalfPlaneSet → Y` has `Descriptive.IsBaireClass ξ f` for an
ordinal `ξ ≥ 1`, `E ⊆ frontier UpperHalfPlane.upperHalfPlaneSet`, and `φ : ↥E → Y` is a boundary
function for `f` (`IsBoundaryFunction f E φ`), then `φ` has
`Descriptive.IsBaireClass (ξ + 1) φ`. -/
theorem isBaireClass_succ_of_isBoundaryFunction
    {Y : Type*} [MetricSpace Y] [SeparableSpace Y] [PathConnectedSpace Y]
    {ξ : Ordinal} (hξ : 1 ≤ ξ)
    {f : ↥UpperHalfPlane.upperHalfPlaneSet → Y} (hf : Descriptive.IsBaireClass ξ f)
    {E : Set ℂ} (hE : E ⊆ frontier UpperHalfPlane.upperHalfPlaneSet)
    {φ : ↥E → Y} (hφ : IsBoundaryFunction f E φ) :
    Descriptive.IsBaireClass (ξ + 1) φ := by
  obtain ⟨ξ₀, hξ₀_le, hξ₀_bc⟩ := exists_ordinal_zero_isBaireClass hf
  let ξ₁ : Ordinal.{0} := max 1 ξ₀
  have h1ξ₁ : (1 : Ordinal.{0}) ≤ ξ₁ := le_max_left 1 ξ₀
  have hξ₁_le : Ordinal.lift ξ₁ ≤ ξ := by
    rcases le_total 1 ξ₀ with h | h
    · simpa [ξ₁, max_eq_right h] using hξ₀_le
    · simpa [ξ₁, max_eq_left h] using hξ
  have hφ₁ := isBaireClass_succ_of_isBoundaryFunction_zero h1ξ₁
    (hξ₀_bc.mono (le_max_right 1 ξ₀)) hE hφ
  exact (isBaireClass_lift hφ₁).mono (by rw [Ordinal.lift_add_one]; gcongr)

end Papers.arxiv_2101_12580

end
