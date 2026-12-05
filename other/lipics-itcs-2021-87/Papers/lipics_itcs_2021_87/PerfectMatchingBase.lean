module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neta Dafni, Yuval Filmus, Noam Lifshitz,
   Nathan Lindzey, and Marc Vinyals, "Complexity Measures on the Symmetric Group and Beyond",
   lipics-itcs-2021-87, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2021.87. Original paper copyright
   (c) the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.BitString.Sign
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Span.Basic
public import TauCeti.Combinatorics.Enumerative.PerfectMatching

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Foundations for Degree-1 Functions on Perfect Matchings `M_{2n}`

This file provides the core definitions, edge-weight representations, matching-extension lemmas,
and the sensitivity-`≤ 1` lemma on `TauCeti.PerfectMatching (Fin (2 * n))` used to prove
**Theorem 4** in `Papers.lipics_itcs_2021_87.PerfectMatchingDegreeOne`.
-/

public section

namespace Papers.lipics_itcs_2021_87

open Finset

/-! ## Degree-1 functions and 2-switch sensitivity on perfect matchings `M_{2n}` -/

/-- Edge indicator `1_{M u = v}` on `TauCeti.PerfectMatching (Fin (2 * n))`. -/
@[expose] def matchingEdgeIndicator {n : ℕ} (u v : Fin (2 * n))
    (M : TauCeti.PerfectMatching (Fin (2 * n))) : ℝ :=
  if M.val u = v then 1 else 0

/-- Evaluation formula for `matchingEdgeIndicator`. -/
theorem matchingEdgeIndicator_apply {n : ℕ} (u v : Fin (2 * n))
    (M : TauCeti.PerfectMatching (Fin (2 * n))) :
    matchingEdgeIndicator u v M = if M.val u = v then 1 else 0 := rfl

/-- The real vector space of degree-at-most-1 functions on `M_{2n}`: linear combinations of the
constant function `1` and all edge indicators `matchingEdgeIndicator u v`. -/
@[expose] def matchingDegreeOne (n : ℕ) :
    Submodule ℝ (TauCeti.PerfectMatching (Fin (2 * n)) → ℝ) :=
  Submodule.span ℝ
    ({fun _ ↦ (1 : ℝ)} ∪ {g | ∃ u v : Fin (2 * n), g = matchingEdgeIndicator u v})

/-- A 2-switch on `M` swaps the partners of two edges `{a, M a}` and `{c, M c}` (`c ∉ {a, M a}`),
replacing them with `{a, c}` and `{M a, M c}`. -/
@[expose] def matchingTwoSwitch {n : ℕ} (M : TauCeti.PerfectMatching (Fin (2 * n)))
    (a c : Fin (2 * n)) : TauCeti.PerfectMatching (Fin (2 * n)) :=
  if h : a ≠ c ∧ M.val a ≠ c then
    let b := M.val a
    let d := M.val c
    have hinv : Function.Involutive
        (fun x ↦ if x = a then c else if x = c then a else if x = b then d
          else if x = d then b else M.val x) := by
      have hab : a ≠ b := (M.apply_ne a).symm
      have hcd : c ≠ d := (M.apply_ne c).symm
      have had : a ≠ d := fun heq ↦ h.2 (by rw [heq, M.apply_apply])
      have hbc : b ≠ c := h.2
      have hbd : b ≠ d := fun heq ↦ h.1 (M.val.injective heq)
      intro x
      by_cases h1 : x = a
      · subst h1; simp [h.1.symm]
      · by_cases h2 : x = c
        · subst h2; simp
        · by_cases h3 : x = b
          · subst h3; simp [h1, h2, hbd.symm, had.symm, hcd.symm]
          · by_cases h4 : x = d
            · subst h4; simp [h1, h2, h3, hab.symm, hbc]
            · have hMx1 : M.val x ≠ a := fun heq ↦ h3 (by rw [← M.apply_apply x, heq])
              have hMx2 : M.val x ≠ c := fun heq ↦ h4 (by rw [← M.apply_apply x, heq])
              have hMx3 : M.val x ≠ b := fun heq ↦ h1 (M.val.injective heq)
              have hMx4 : M.val x ≠ d := fun heq ↦ h2 (M.val.injective heq)
              simp [h1, h2, h3, h4, hMx1, hMx2, hMx3, hMx4]
    have hne : ∀ x, (if x = a then c else if x = c then a else if x = b then d
        else if x = d then b else M.val x) ≠ x := by
      have hbd : b ≠ d := fun heq ↦ h.1 (M.val.injective heq)
      intro x
      by_cases h1 : x = a
      · subst h1; simp [h.1.symm]
      · by_cases h2 : x = c
        · subst h2; simp [h1, Ne.symm h1]
        · by_cases h3 : x = b
          · subst h3; simp [h1, h2, hbd.symm]
          · by_cases h4 : x = d
            · subst h4; simp [h1, h2, h3, hbd]
            · simp [h1, h2, h3, h4, M.apply_ne x]
    TauCeti.PerfectMatching.ofInvolutive hinv hne
  else M

/-- Value of `matchingTwoSwitch M a c` at `a`. -/
theorem matchingTwoSwitch_apply_a {n : ℕ} (M : TauCeti.PerfectMatching (Fin (2 * n)))
    {a c : Fin (2 * n)} (hac : a ≠ c) (hMac : M.val a ≠ c) :
    (matchingTwoSwitch M a c).val a = c := by
  simp [matchingTwoSwitch, hac, hMac]

/-- Value of `matchingTwoSwitch M a c` at `c`. -/
theorem matchingTwoSwitch_apply_c {n : ℕ} (M : TauCeti.PerfectMatching (Fin (2 * n)))
    {a c : Fin (2 * n)} (hac : a ≠ c) (hMac : M.val a ≠ c) :
    (matchingTwoSwitch M a c).val c = a := by
  simp [matchingTwoSwitch, hac, hMac, hac.symm]

/-- Value of `matchingTwoSwitch M a c` at `M.val a`. -/
theorem matchingTwoSwitch_apply_b {n : ℕ} (M : TauCeti.PerfectMatching (Fin (2 * n)))
    {a c : Fin (2 * n)} (hac : a ≠ c) (hMac : M.val a ≠ c) :
    (matchingTwoSwitch M a c).val (M.val a) = M.val c := by
  simp [matchingTwoSwitch, hac, hMac, M.apply_ne a]

/-- Value of `matchingTwoSwitch M a c` at `M.val c`. -/
theorem matchingTwoSwitch_apply_d {n : ℕ} (M : TauCeti.PerfectMatching (Fin (2 * n)))
    {a c : Fin (2 * n)} (hac : a ≠ c) (hMac : M.val a ≠ c) :
    (matchingTwoSwitch M a c).val (M.val c) = M.val a := by
  have had : a ≠ M.val c := fun heq ↦ hMac (by rw [heq, M.apply_apply])
  have hbd : M.val a ≠ M.val c := fun heq ↦ hac (M.val.injective heq)
  simp [matchingTwoSwitch, hac, hMac, had.symm, M.apply_ne c, hbd.symm]

/-- Value of `matchingTwoSwitch M a c` outside `{a, M a, c, M c}`. -/
theorem matchingTwoSwitch_apply_other {n : ℕ} (M : TauCeti.PerfectMatching (Fin (2 * n)))
    {a c x : Fin (2 * n)} (hac : a ≠ c) (hMac : M.val a ≠ c)
    (h1 : x ≠ a) (h2 : x ≠ c) (h3 : x ≠ M.val a) (h4 : x ≠ M.val c) :
    (matchingTwoSwitch M a c).val x = M.val x := by
  simp [matchingTwoSwitch, hac, hMac, h1, h2, h3, h4]

/-- A 4-element vertex set `Q` is a sensitive 2-switch for `f` at `M` if `Q = {a, M a, c, M c}`
for two distinct edges of `M` and switching them changes `f M`. -/
@[expose] def IsMatchingSensitiveSwitch {n : ℕ}
    (f : TauCeti.PerfectMatching (Fin (2 * n)) → Bool)
    (M : TauCeti.PerfectMatching (Fin (2 * n))) (Q : Finset (Fin (2 * n))) : Prop :=
  ∃ a c : Fin (2 * n), a ≠ c ∧ M.val a ≠ c ∧ Q = {a, M.val a, c, M.val c} ∧
    f (matchingTwoSwitch M a c) ≠ f M

/-- Families of pairwise vertex-disjoint sensitive 2-switches for `f` at `M`. -/
@[expose] noncomputable def matchingSensitiveSwitchFamilies {n : ℕ}
    (f : TauCeti.PerfectMatching (Fin (2 * n)) → Bool)
    (M : TauCeti.PerfectMatching (Fin (2 * n))) : Finset (Finset (Finset (Fin (2 * n)))) :=
  @Finset.filter _
    (fun F : Finset (Finset (Fin (2 * n))) ↦
      (∀ Q ∈ F, IsMatchingSensitiveSwitch f M Q) ∧
        (F : Set (Finset (Fin (2 * n)))).PairwiseDisjoint id)
    (Classical.decPred _) Finset.univ

/-- Local 2-switch sensitivity of `f` at `M`. -/
@[expose] noncomputable def matchingSensitivityAt {n : ℕ}
    (f : TauCeti.PerfectMatching (Fin (2 * n)) → Bool)
    (M : TauCeti.PerfectMatching (Fin (2 * n))) : ℕ :=
  (matchingSensitiveSwitchFamilies f M).sup Finset.card

/-- Global 2-switch sensitivity of `f` on `M_{2n}`. -/
@[expose] noncomputable def matchingSensitivity {n : ℕ}
    (f : TauCeti.PerfectMatching (Fin (2 * n)) → Bool) : ℕ :=
  Finset.univ.sup (matchingSensitivityAt f)

/-! ## Edge-weight representation and the sensitivity-`≤ 1` lemma -/

/-- Edge-weighted sum `c + (1 / 2) * ∑ u, w u (M u)` on perfect matchings `M_{2n}`. -/
@[expose] noncomputable def matchingEvalWeight {n : ℕ} (c : ℝ)
    (w : Fin (2 * n) → Fin (2 * n) → ℝ)
    (M : TauCeti.PerfectMatching (Fin (2 * n))) : ℝ :=
  c + (1 / 2 : ℝ) * ∑ u : Fin (2 * n), w u (M.val u)

/-- Sum formula for `matchingEvalWeight`. -/
theorem matchingEvalWeight_eq {n : ℕ} (c : ℝ)
    (w : Fin (2 * n) → Fin (2 * n) → ℝ)
    (M : TauCeti.PerfectMatching (Fin (2 * n))) :
    matchingEvalWeight c w M = c + (1 / 2 : ℝ) * ∑ u : Fin (2 * n), w u (M.val u) := rfl

/-- Every degree-1 function on `M_{2n}` is represented by a constant and symmetric zero-diagonal
edge weights. -/
theorem exists_symm_weight_of_mem_matchingDegreeOne {n : ℕ}
    {g : TauCeti.PerfectMatching (Fin (2 * n)) → ℝ} (hg : g ∈ matchingDegreeOne n) :
    ∃ (c : ℝ) (w : Fin (2 * n) → Fin (2 * n) → ℝ),
      (∀ u v, w u v = w v u) ∧ (∀ u, w u u = 0) ∧ ∀ M, g M = matchingEvalWeight c w M := by
  induction hg using Submodule.span_induction with
  | mem h hh =>
    rcases hh with rfl | ⟨u₀, v₀, rfl⟩
    · exact ⟨1, fun _ _ ↦ 0, fun _ _ ↦ rfl, fun _ ↦ rfl, fun M ↦ by simp [matchingEvalWeight]⟩
    · by_cases huv : u₀ = v₀
      · subst huv
        refine ⟨0, fun _ _ ↦ 0, fun _ _ ↦ rfl, fun _ ↦ rfl, fun M ↦ ?_⟩
        simp [matchingEdgeIndicator, matchingEvalWeight, M.apply_ne u₀]
      · let w : Fin (2 * n) → Fin (2 * n) → ℝ := fun u v ↦
          if (u = u₀ ∧ v = v₀) ∨ (u = v₀ ∧ v = u₀) then 1 else 0
        refine ⟨0, w, fun u v ↦ by simp only [w]; refine if_congr ?_ rfl rfl; tauto,
          fun u ↦ by
            simp only [w]
            split_ifs with h
            · rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
              · exact absurd h huv
              · exact absurd h.symm huv
            · rfl,
          fun M ↦ ?_⟩
        simp only [matchingEvalWeight, zero_add, matchingEdgeIndicator]
        have hsum : ∑ u : Fin (2 * n), w u (M.val u) =
            w u₀ (M.val u₀) + w v₀ (M.val v₀) := by
          rw [← Finset.sum_subset (Finset.subset_univ ({u₀, v₀} : Finset (Fin (2 * n))))]
          · rw [Finset.sum_pair huv]
          · intro u _ hu
            simp only [mem_insert, mem_singleton, not_or] at hu
            simp [w, hu.1, hu.2]
        rw [hsum]
        by_cases hM : M.val u₀ = v₀
        · have hM' : M.val v₀ = u₀ := by rw [← hM, M.apply_apply]
          simp [w, hM, hM']
          ring
        · have hM' : M.val v₀ ≠ u₀ := fun h ↦ hM (by rw [← h, M.apply_apply])
          simp [w, hM, hM', huv, Ne.symm huv]
  | zero =>
    exact ⟨0, fun _ _ ↦ 0, fun _ _ ↦ rfl, fun _ ↦ rfl, fun M ↦ by simp [matchingEvalWeight]⟩
  | add g₁ g₂ _ _ ih₁ ih₂ =>
    obtain ⟨c₁, w₁, hs₁, hh₁, he₁⟩ := ih₁
    obtain ⟨c₂, w₂, hs₂, hh₂, he₂⟩ := ih₂
    refine ⟨c₁ + c₂, fun u v ↦ w₁ u v + w₂ u v, fun u v ↦ by dsimp only; rw [hs₁, hs₂],
      fun u ↦ by simp [hh₁, hh₂], fun M ↦ ?_⟩
    simp only [Pi.add_apply, he₁, he₂, matchingEvalWeight, Finset.sum_add_distrib]
    ring
  | smul r g₁ _ ih =>
    obtain ⟨c₁, w₁, hs₁, hh₁, he₁⟩ := ih
    refine ⟨r * c₁, fun u v ↦ r * w₁ u v, fun u v ↦ by dsimp only; rw [hs₁],
      fun u ↦ by simp [hh₁], fun M ↦ ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, he₁, matchingEvalWeight, ← Finset.mul_sum]
    ring

/-- Shifting edge weights by a vertex potential `φ u + φ v` preserves `matchingEvalWeight` up to a
constant `∑ u, φ u`. -/
theorem matchingEvalWeight_sub_potential {n : ℕ} (c : ℝ) (w : Fin (2 * n) → Fin (2 * n) → ℝ)
    (φ : Fin (2 * n) → ℝ) (M : TauCeti.PerfectMatching (Fin (2 * n))) :
    matchingEvalWeight c w M =
      matchingEvalWeight (c + ∑ u : Fin (2 * n), φ u)
        (fun u v ↦ if u = v then 0 else w u v - φ u - φ v) M := by
  simp only [matchingEvalWeight]
  have hsum : (∑ u : Fin (2 * n),
        if u = M.val u then (0 : ℝ) else w u (M.val u) - φ u - φ (M.val u)) =
      (∑ u : Fin (2 * n), w u (M.val u)) - 2 * ∑ u : Fin (2 * n), φ u := by
    have h1 : ∀ u : Fin (2 * n),
        (if u = M.val u then (0 : ℝ) else w u (M.val u) - φ u - φ (M.val u)) =
        w u (M.val u) - φ u - φ (M.val u) := fun u ↦ by
      simp [Ne.symm (M.apply_ne u)]
    simp_rw [h1, Finset.sum_sub_distrib]
    have hperm : ∑ u : Fin (2 * n), φ (M.val u) = ∑ u : Fin (2 * n), φ u :=
      Equiv.sum_comp M.val φ
    rw [hperm]
    ring
  rw [hsum]
  ring

/-- Effect of a 2-switch on `matchingEvalWeight` for symmetric weights `w`. -/
theorem matchingEvalWeight_twoSwitch {n : ℕ} (c : ℝ) {w : Fin (2 * n) → Fin (2 * n) → ℝ}
    (hsym : ∀ u v, w u v = w v u) (M : TauCeti.PerfectMatching (Fin (2 * n)))
    {a c₀ : Fin (2 * n)} (hac : a ≠ c₀) (hMac : M.val a ≠ c₀) :
    matchingEvalWeight c w (matchingTwoSwitch M a c₀) - matchingEvalWeight c w M =
      (w a c₀ + w (M.val a) (M.val c₀)) - (w a (M.val a) + w c₀ (M.val c₀)) := by
  have had₀ : a ≠ M.val c₀ := fun heq ↦ hMac (by rw [heq, M.apply_apply])
  set b := M.val a
  set d := M.val c₀
  have hab : a ≠ b := (M.apply_ne a).symm
  have hcd : c₀ ≠ d := (M.apply_ne c₀).symm
  have had : a ≠ d := had₀
  have hbc : b ≠ c₀ := hMac
  have hbd : b ≠ d := fun heq ↦ hac (M.val.injective heq)
  set M' := matchingTwoSwitch M a c₀
  have hM'_a : M'.val a = c₀ := matchingTwoSwitch_apply_a M hac hMac
  have hM'_c : M'.val c₀ = a := matchingTwoSwitch_apply_c M hac hMac
  have hM'_b : M'.val b = d := matchingTwoSwitch_apply_b M hac hMac
  have hM'_d : M'.val d = b := matchingTwoSwitch_apply_d M hac hMac
  have hM'_other : ∀ x, x ≠ a → x ≠ b → x ≠ c₀ → x ≠ d → M'.val x = M.val x :=
    fun x h1 h2 h3 h4 ↦ matchingTwoSwitch_apply_other M hac hMac h1 h3 h2 h4
  simp only [matchingEvalWeight]
  have hdiff : (∑ u : Fin (2 * n), w u (M'.val u)) - (∑ u : Fin (2 * n), w u (M.val u)) =
      2 * ((w a c₀ + w b d) - (w a b + w c₀ d)) := by
    rw [← Finset.sum_sub_distrib]
    let Q : Finset (Fin (2 * n)) := {a, b, c₀, d}
    rw [← Finset.sum_subset (Finset.subset_univ Q)]
    · rw [Finset.sum_insert (by simp [hab, hac, had]),
        Finset.sum_insert (by simp [hbc, hbd]),
        Finset.sum_pair hcd]
      have hMb : M.val b = a := M.apply_apply a
      have hMd : M.val d = c₀ := M.apply_apply c₀
      rw [hM'_a, hM'_b, hM'_c, hM'_d, hMb, hMd, hsym c₀ a, hsym d b, hsym b a, hsym d c₀]
      ring
    · intro x _ hx
      simp only [Q, mem_insert, mem_singleton, not_or] at hx
      rw [hM'_other x hx.1 hx.2.1 hx.2.2.1 hx.2.2.2, sub_self]
  linarith

/-- **Sensitivity-`≤ 1` lemma for Boolean degree-1 functions on `M_{2n}`**: every Boolean
degree-1 function on `M_{2n}` has 2-switch sensitivity at most `1`. -/
theorem matchingSensitivity_le_one_of_degree_one {n : ℕ}
    (f : TauCeti.PerfectMatching (Fin (2 * n)) → Bool)
    (hdeg : (fun M ↦ Cslib.BitString.bitVal ℝ (f M)) ∈ matchingDegreeOne n) :
    matchingSensitivity f ≤ 1 := by
  classical
  obtain ⟨c, w, hsym, _, heval⟩ := exists_symm_weight_of_mem_matchingDegreeOne hdeg
  refine Finset.sup_le fun M _ ↦ Finset.sup_le fun F hF ↦ ?_
  have ⟨hsens, hdisj⟩ : (∀ Q ∈ F, IsMatchingSensitiveSwitch f M Q) ∧
      (F : Set (Finset (Fin (2 * n)))).PairwiseDisjoint id := by
    simpa only [matchingSensitiveSwitchFamilies, mem_filter, mem_univ, true_and] using hF
  by_contra hgt
  obtain ⟨Q₁, hQ₁, Q₂, hQ₂, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < F.card)
  obtain ⟨a₁, c₁, hac₁, hMac₁, rfl, hflip₁⟩ := hsens Q₁ hQ₁
  obtain ⟨a₂, c₂, hac₂, hMac₂, rfl, hflip₂⟩ := hsens Q₂ hQ₂
  have hQdisj := hdisj hQ₁ hQ₂ hne12
  let M₁ := matchingTwoSwitch M a₁ c₁
  have hM₁_a₂ : M₁.val a₂ = M.val a₂ := by
    have hnot : a₂ ∉ ({a₁, M.val a₁, c₁, M.val c₁} : Finset (Fin (2 * n))) :=
      Finset.disjoint_right.mp hQdisj (mem_insert_self _ _)
    simp only [mem_insert, mem_singleton, not_or] at hnot
    exact matchingTwoSwitch_apply_other M hac₁ hMac₁ hnot.1 hnot.2.2.1 hnot.2.1 hnot.2.2.2
  have hM₁_c₂ : M₁.val c₂ = M.val c₂ := by
    have hnot : c₂ ∉ ({a₁, M.val a₁, c₁, M.val c₁} : Finset (Fin (2 * n))) :=
      Finset.disjoint_right.mp hQdisj (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
    simp only [mem_insert, mem_singleton, not_or] at hnot
    exact matchingTwoSwitch_apply_other M hac₁ hMac₁ hnot.1 hnot.2.2.1 hnot.2.1 hnot.2.2.2
  let M₁₂ := matchingTwoSwitch M₁ a₂ c₂
  have hΔ₂ := matchingEvalWeight_twoSwitch c hsym M hac₂ hMac₂
  have hΔ₁₂ := matchingEvalWeight_twoSwitch c hsym M₁ hac₂ (by rw [hM₁_a₂]; exact hMac₂)
  rw [hM₁_a₂, hM₁_c₂] at hΔ₁₂
  have hbit : ∀ N, matchingEvalWeight c w N = Cslib.BitString.bitVal ℝ (f N) :=
    fun N ↦ (heval N).symm
  rw [hbit, hbit] at hΔ₂ hΔ₁₂
  have heqΔ : Cslib.BitString.bitVal ℝ (f M₁₂) - Cslib.BitString.bitVal ℝ (f M₁) =
      Cslib.BitString.bitVal ℝ (f (matchingTwoSwitch M a₂ c₂)) -
        Cslib.BitString.bitVal ℝ (f M) := hΔ₁₂.trans hΔ₂.symm
  cases hM : f M
  · have h1 : f M₁ = true := by
      cases h : f M₁
      · exact absurd (h.trans hM.symm) hflip₁
      · rfl
    have h2 : f (matchingTwoSwitch M a₂ c₂) = true := by
      cases h : f (matchingTwoSwitch M a₂ c₂)
      · exact absurd (h.trans hM.symm) hflip₂
      · rfl
    rw [hM, h1, h2] at heqΔ
    cases h12 : f M₁₂ <;> rw [h12] at heqΔ <;> simp [Cslib.BitString.bitVal] at heqΔ; linarith
  · have h1 : f M₁ = false := by
      cases h : f M₁
      · rfl
      · exact absurd (h.trans hM.symm) hflip₁
    have h2 : f (matchingTwoSwitch M a₂ c₂) = false := by
      cases h : f (matchingTwoSwitch M a₂ c₂)
      · rfl
      · exact absurd (h.trans hM.symm) hflip₂
    rw [hM, h1, h2] at heqΔ
    cases h12 : f M₁₂ <;> rw [h12] at heqΔ <;> simp [Cslib.BitString.bitVal] at heqΔ; linarith

/-! ## Degree-1 Boolean function classes and structural helpers -/

/-- A Boolean function on `M_{2n}` is a **dictator** if it depends only on the partner of a fixed
vertex `v`. -/
@[expose] def IsMatchingDictator {n : ℕ}
    (f : TauCeti.PerfectMatching (Fin (2 * n)) → Bool) : Prop :=
  ∃ (v : Fin (2 * n)) (S : Finset (Fin (2 * n))),
    ∀ M : TauCeti.PerfectMatching (Fin (2 * n)), f M = decide (M.val v ∈ S)

/-- A Boolean function on `M_{2n}` is a **triangle indicator** (or its negation) if there exist
three distinct vertices `u, v, w` such that `f M` (or `!f M`) tests whether `M` contains an edge
inside `{u, v, w}`. -/
@[expose] def IsMatchingTriangle {n : ℕ}
    (f : TauCeti.PerfectMatching (Fin (2 * n)) → Bool) : Prop :=
  ∃ (u v w : Fin (2 * n)) (neg : Bool), u ≠ v ∧ v ≠ w ∧ u ≠ w ∧
    ∀ M : TauCeti.PerfectMatching (Fin (2 * n)),
      f M = xor neg (decide (M.val u = v ∨ M.val v = w ∨ M.val w = u))

/-- A Boolean function on `M_{2n}` is constant, a dictator, or a triangle indicator (or its
negation). -/
@[expose] def IsMatchingDegreeOneClass {n : ℕ}
    (f : TauCeti.PerfectMatching (Fin (2 * n)) → Bool) : Prop :=
  (∃ b : Bool, ∀ M, f M = b) ∨ IsMatchingDictator f ∨ IsMatchingTriangle f

/-- Negating a function preserves membership in `IsMatchingDegreeOneClass`. -/
theorem isMatchingDegreeOneClass_not {n : ℕ}
    {f : TauCeti.PerfectMatching (Fin (2 * n)) → Bool}
    (hf : IsMatchingDegreeOneClass (fun M ↦ !f M)) :
    IsMatchingDegreeOneClass f := by
  rcases hf with ⟨b, hb⟩ | ⟨v, S, hS⟩ | ⟨u, v, w, neg, h1, h2, h3, htri⟩
  · left; exact ⟨!b, fun M ↦ by have := hb M; cases hfM : f M <;> cases b <;> simp_all⟩
  · right; left
    refine ⟨v, Sᶜ, fun M ↦ ?_⟩
    have := hS M
    cases h : f M <;> simp_all
  · right; right
    refine ⟨u, v, w, !neg, h1, h2, h3, fun M ↦ ?_⟩
    have := htri M
    cases h : f M <;> cases neg <;> simp_all

/-- Every finite type of even cardinality admits a perfect matching. -/
theorem exists_perfectMatching_of_even {α : Type*} [Fintype α]
    {m : ℕ} (hcard : Fintype.card α = 2 * m) : Nonempty (TauCeti.PerfectMatching α) := by
  classical
  have hpos : 0 < Fintype.card (TauCeti.PerfectMatching α) := by
    rw [TauCeti.card_perfectMatching α hcard]
    exact Nat.doubleFactorial_pos (2 * m - 1)
  exact Fintype.card_pos_iff.mp hpos

/-- Extend a list of pairwise vertex-disjoint edges to a perfect matching on `Fin (2 * n)`. -/
theorem exists_matching_with_edges {n : ℕ} (pairs : List (Fin (2 * n) × Fin (2 * n)))
    (hdist : (pairs.flatMap fun p ↦ [p.1, p.2]).Nodup) :
    ∃ M : TauCeti.PerfectMatching (Fin (2 * n)), ∀ p ∈ pairs, M.val p.1 = p.2 := by
  classical
  suffices hgen : ∀ k : ℕ, ∀ (α : Type) [Fintype α] [DecidableEq α] (m : ℕ),
      Fintype.card α = 2 * m → ∀ (L : List (α × α)), L.length = k →
      (L.flatMap fun q ↦ [q.1, q.2]).Nodup →
        ∃ M : TauCeti.PerfectMatching α, ∀ q ∈ L, M.val q.1 = q.2 from
    hgen pairs.length (Fin (2 * n)) n (Fintype.card_fin _) pairs rfl hdist
  intro k
  induction k with
  | zero =>
    intro α _ _ m hcard L hlen _
    cases L with
    | nil =>
      obtain ⟨M⟩ := exists_perfectMatching_of_even hcard
      exact ⟨M, fun _ h ↦ nomatch h⟩
    | cons _ _ => simp at hlen
  | succ k ihk =>
    intro α _ _ m hcard L hlen hnd
    cases L with
    | nil => simp at hlen
    | cons q qs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons,
        List.mem_cons, not_or] at hnd
      obtain ⟨⟨hqne, hq1not⟩, hq2not, hqs_nd⟩ := hnd
      have hm1 : 1 ≤ m := by
        have h2 : 2 ≤ Fintype.card α := by
          have hsub : ({q.1, q.2} : Finset α) ⊆ Finset.univ := Finset.subset_univ _
          have := Finset.card_le_card hsub
          rw [Finset.card_pair hqne, Finset.card_univ] at this
          exact this
        omega
      let α' := {x : α // x ≠ q.1 ∧ x ≠ q.2}
      have hcard' : Fintype.card α' = 2 * (m - 1) := by
        have heq : Fintype.card α' = ((Finset.univ.erase q.1).erase q.2).card := by
          rw [← Fintype.card_coe]
          exact Fintype.card_congr (Equiv.subtypeEquivRight fun x ↦ by simp [and_comm])
        rw [heq, Finset.card_erase_of_mem (mem_erase.mpr ⟨Ne.symm hqne, mem_univ q.2⟩),
          Finset.card_erase_of_mem (mem_univ q.1), Finset.card_univ, hcard]
        omega
      let qs' : List (α' × α') := qs.pmap
        (fun r hr ↦
          (⟨r.1, fun h ↦ hq1not (List.mem_flatMap.mpr ⟨r, hr, by simp [h]⟩),
                 fun h ↦ hq2not (List.mem_flatMap.mpr ⟨r, hr, by simp [h]⟩)⟩,
           ⟨r.2, fun h ↦ hq1not (List.mem_flatMap.mpr ⟨r, hr, by simp [h]⟩),
                 fun h ↦ hq2not (List.mem_flatMap.mpr ⟨r, hr, by simp [h]⟩)⟩))
        (fun _ hr ↦ hr)
      have hqs'_len : qs'.length = k := by simp [qs', hlen]
      have hqs'_nd : (qs'.flatMap fun r ↦ [r.1, r.2]).Nodup := by
        have hmap_gen : ∀ {P : α × α → Prop} (f : ∀ r, P r → α' × α')
            (hf : ∀ r hr, (f r hr).1.val = r.1 ∧ (f r hr).2.val = r.2)
            (l : List (α × α)) (hl : ∀ r ∈ l, P r),
            ((l.pmap f hl).flatMap fun r ↦ [r.1, r.2]).map Subtype.val =
              l.flatMap fun r ↦ [r.1, r.2] := by
          intro P f hf l
          induction l with
          | nil => intro _; rfl
          | cons r rs ihr =>
            intro hl
            simp only [List.pmap, List.flatMap_cons, List.map_append, List.map_cons, List.map_nil,
              (hf r (hl r List.mem_cons_self)).1, (hf r (hl r List.mem_cons_self)).2]
            congr 1
            exact ihr fun x hx ↦ hl x (List.mem_cons_of_mem r hx)
        have hmap := hmap_gen
          (P := fun r ↦ r ∈ qs)
          (fun r hr ↦
            (⟨r.1, fun h ↦ hq1not (List.mem_flatMap.mpr ⟨r, hr, by simp [h]⟩),
                   fun h ↦ hq2not (List.mem_flatMap.mpr ⟨r, hr, by simp [h]⟩)⟩,
             ⟨r.2, fun h ↦ hq1not (List.mem_flatMap.mpr ⟨r, hr, by simp [h]⟩),
                   fun h ↦ hq2not (List.mem_flatMap.mpr ⟨r, hr, by simp [h]⟩)⟩))
          (fun _ _ ↦ ⟨rfl, rfl⟩) qs (fun _ hr ↦ hr)
        exact List.Nodup.of_map Subtype.val (hmap ▸ hqs_nd)
      obtain ⟨M', hM'⟩ := ihk α' (m - 1) hcard' qs' hqs'_len hqs'_nd
      refine ⟨TauCeti.PerfectMatching.extend hqne M', fun r hr ↦ ?_⟩
      rcases List.mem_cons.mp hr with rfl | hrs
      · exact TauCeti.PerfectMatching.extend_apply_left hqne M'
      · have hne1 : r.1 ≠ q.1 ∧ r.1 ≠ q.2 :=
          ⟨fun h ↦ hq1not (List.mem_flatMap.mpr ⟨r, hrs, by simp [h]⟩),
           fun h ↦ hq2not (List.mem_flatMap.mpr ⟨r, hrs, by simp [h]⟩)⟩
        have hne2 : r.2 ≠ q.1 ∧ r.2 ≠ q.2 :=
          ⟨fun h ↦ hq1not (List.mem_flatMap.mpr ⟨r, hrs, by simp [h]⟩),
           fun h ↦ hq2not (List.mem_flatMap.mpr ⟨r, hrs, by simp [h]⟩)⟩
        rw [TauCeti.PerfectMatching.extend_apply_of_mem hqne M' hne1]
        have hmem' : (⟨r.1, hne1⟩, ⟨r.2, hne2⟩) ∈ qs' := List.mem_pmap.mpr ⟨r, hrs, rfl⟩
        exact congrArg Subtype.val (hM' _ hmem')

/-- Any non-constant Boolean function on `M_{2n}` has a sensitive 2-switch from `false` to
`true`. -/
theorem exists_sensitive_twoSwitch_of_nonconst {n : ℕ}
    {f : TauCeti.PerfectMatching (Fin (2 * n)) → Bool}
    (hnonconst : ∃ M₀ M₁, f M₀ ≠ f M₁) :
    ∃ (M : TauCeti.PerfectMatching (Fin (2 * n))) (a c : Fin (2 * n)),
      a ≠ c ∧ M.val a ≠ c ∧ f M = false ∧ f (matchingTwoSwitch M a c) = true := by
  classical
  have hex_any : ∃ (M : TauCeti.PerfectMatching (Fin (2 * n))) (a c : Fin (2 * n)),
      a ≠ c ∧ M.val a ≠ c ∧ f (matchingTwoSwitch M a c) ≠ f M := by
    suffices h : ∀ k : ℕ, ∀ M₀ M₁ : TauCeti.PerfectMatching (Fin (2 * n)),
        (Finset.univ.filter fun x ↦ M₀.val x ≠ M₁.val x).card = k → f M₀ ≠ f M₁ →
        ∃ (M : TauCeti.PerfectMatching (Fin (2 * n))) (a c : Fin (2 * n)),
          a ≠ c ∧ M.val a ≠ c ∧ f (matchingTwoSwitch M a c) ≠ f M by
      obtain ⟨M₀, M₁, hne⟩ := hnonconst
      exact h _ M₀ M₁ rfl hne
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro M₀ M₁ hk hne
      have hdiff_ne : (Finset.univ.filter fun x ↦ M₀.val x ≠ M₁.val x).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have heq : M₀ = M₁ := Subtype.ext (Equiv.ext fun x ↦ by
          by_contra hx
          have : x ∈ Finset.univ.filter fun y ↦ M₀.val y ≠ M₁.val y :=
            mem_filter.mpr ⟨mem_univ x, hx⟩
          rw [hemp] at this
          exact notMem_empty x this)
        exact hne (congrArg f heq)
      obtain ⟨a, ha⟩ := hdiff_ne
      have hMa : M₀.val a ≠ M₁.val a := (mem_filter.mp ha).2
      let c := M₁.val a
      have hac : a ≠ c := (M₁.apply_ne a).symm
      have hMac : M₀.val a ≠ c := hMa
      let M' := matchingTwoSwitch M₀ a c
      by_cases hf' : f M' ≠ f M₀
      · exact ⟨M₀, a, c, hac, hMac, hf'⟩
      · push Not at hf'
        have hlt : (Finset.univ.filter fun x ↦ M'.val x ≠ M₁.val x).card < k := by
          rw [← hk]
          refine Finset.card_lt_card ?_
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨?_, ?_⟩
          · intro x hx
            have hne' : M'.val x ≠ M₁.val x := (mem_filter.mp hx).2
            refine mem_filter.mpr ⟨mem_univ x, ?_⟩
            intro heq
            have h1 : x ≠ a := fun h ↦ by
              subst h
              exact hne' (matchingTwoSwitch_apply_a M₀ hac hMac)
            have h2 : x ≠ c := fun h ↦ by
              subst h
              have hM'c : M'.val c = a := matchingTwoSwitch_apply_c M₀ hac hMac
              have hM1c : M₁.val c = a := M₁.apply_apply a
              exact hne' (hM'c.trans hM1c.symm)
            have h3 : x ≠ M₀.val a := fun h ↦ by
              have hM1x : M₁.val (M₀.val a) = a := by rw [← h, ← heq, h, M₀.apply_apply]
              have : M₀.val a = c := M₁.val.injective (hM1x.trans (M₁.apply_apply a).symm)
              exact hMac this
            have h4 : x ≠ M₀.val c := fun h ↦ by
              have hM1x : M₁.val (M₀.val c) = c := by rw [← h, ← heq, h, M₀.apply_apply]
              have : M₀.val c = a := M₁.val.injective (hM1x.trans (by simp [c]))
              exact hMac (by rw [← this, M₀.apply_apply])
            have hM'x : M'.val x = M₀.val x := matchingTwoSwitch_apply_other M₀ hac hMac h1 h2 h3 h4
            exact hne' (hM'x.trans heq)
          · intro heq_set
            have ha_in : a ∈ Finset.univ.filter fun x ↦ M'.val x ≠ M₁.val x := heq_set ▸ ha
            exact (mem_filter.mp ha_in).2 (matchingTwoSwitch_apply_a M₀ hac hMac)
        exact ih _ hlt M' M₁ rfl (by rw [hf']; exact hne)
  obtain ⟨M, a, c, hac, hMac, hflip⟩ := hex_any
  cases hM : f M
  · refine ⟨M, a, c, hac, hMac, hM, ?_⟩
    cases h' : f (matchingTwoSwitch M a c)
    · exact absurd (h'.trans hM.symm) hflip
    · rfl
  · let M' := matchingTwoSwitch M a c
    have hM'f : f M' = false := by
      cases h' : f M'
      · rfl
      · exact absurd (h'.trans hM.symm) hflip
    have hM'_a : M'.val a = c := matchingTwoSwitch_apply_a M hac hMac
    have hM'_c : M'.val c = a := matchingTwoSwitch_apply_c M hac hMac
    have hab : a ≠ M.val a := (M.apply_ne a).symm
    have hM'_b : M'.val (M.val a) = M.val c := matchingTwoSwitch_apply_b M hac hMac
    have hM'_d : M'.val (M.val c) = M.val a := matchingTwoSwitch_apply_d M hac hMac
    have hM'ab : M'.val a ≠ M.val a := by rw [hM'_a]; exact hMac.symm
    have hback : matchingTwoSwitch M' a (M.val a) = M := by
      refine Subtype.ext (Equiv.ext fun x ↦ ?_)
      by_cases h1 : x = a
      · subst h1; exact matchingTwoSwitch_apply_a M' hab hM'ab
      · by_cases h2 : x = M.val a
        · subst h2; rw [matchingTwoSwitch_apply_c M' hab hM'ab, M.apply_apply]
        · by_cases h3 : x = c
          · calc (matchingTwoSwitch M' a (M.val a)).val x
                = (matchingTwoSwitch M' a (M.val a)).val (M'.val a) := by rw [h3, hM'_a]
              _ = M'.val (M.val a) := matchingTwoSwitch_apply_b M' hab hM'ab
              _ = M.val c := hM'_b
              _ = M.val x := by rw [h3]
          · by_cases h4 : x = M.val c
            · calc (matchingTwoSwitch M' a (M.val a)).val x
                  = (matchingTwoSwitch M' a (M.val a)).val (M'.val (M.val a)) := by
                      rw [h4, hM'_b]
                _ = M'.val a := matchingTwoSwitch_apply_d M' hab hM'ab
                _ = c := hM'_a
                _ = M.val x := by rw [h4, M.apply_apply]
            · rw [matchingTwoSwitch_apply_other M' hab hM'ab h1 h2 (by rw [hM'_a]; exact h3)
                (by rw [hM'_b]; exact h4)]
              exact matchingTwoSwitch_apply_other M hac hMac h1 h3 h2 h4
    refine ⟨M', a, M.val a, hab, hM'ab, hM'f, by rw [hback]; exact hM⟩

/-! ## Star and triangle weight evaluators and normalized matching data -/

/-- Evaluating a star edge-weight supported at `v₀` against `S` (`v₀ ∉ S`). -/
theorem matchingEvalWeight_star {n : ℕ} (v₀ : Fin (2 * n)) (S : Finset (Fin (2 * n)))
    (hv₀ : v₀ ∉ S) (M : TauCeti.PerfectMatching (Fin (2 * n))) :
    matchingEvalWeight 0
      (fun u v ↦ if (u = v₀ ∧ v ∈ S) ∨ (v = v₀ ∧ u ∈ S) then 1 else 0) M =
      if M.val v₀ ∈ S then 1 else 0 := by
  simp only [matchingEvalWeight, zero_add]
  have hsum : ∑ u : Fin (2 * n),
      (if (u = v₀ ∧ M.val u ∈ S) ∨ (M.val u = v₀ ∧ u ∈ S) then (1 : ℝ) else 0) =
      if M.val v₀ ∈ S then 2 else 0 := by
    have hsub : ∑ u : Fin (2 * n),
        (if (u = v₀ ∧ M.val u ∈ S) ∨ (M.val u = v₀ ∧ u ∈ S) then (1 : ℝ) else 0) =
        ∑ u ∈ ({v₀, M.val v₀} : Finset (Fin (2 * n))),
          (if (u = v₀ ∧ M.val u ∈ S) ∨ (M.val u = v₀ ∧ u ∈ S) then (1 : ℝ) else 0) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu ↦ ?_
      simp only [mem_insert, mem_singleton, not_or] at hu
      have hMu : M.val u ≠ v₀ := fun h ↦ hu.2 (by rw [← h, M.apply_apply])
      simp [hu.1, hMu]
    rw [hsub, Finset.sum_pair (M.apply_ne v₀).symm]
    by_cases hM : M.val v₀ ∈ S
    · simp [hM, M.apply_apply]; norm_num
    · simp [hM, M.apply_apply, hv₀]
  rw [hsum]
  split_ifs <;> ring

/-- Evaluating a triangle edge-weight supported on `{u₀, v₀, r₀}`. -/
theorem matchingEvalWeight_tri {n : ℕ} (u₀ v₀ r₀ : Fin (2 * n))
    (h1 : u₀ ≠ v₀) (h2 : v₀ ≠ r₀) (h3 : u₀ ≠ r₀)
    (M : TauCeti.PerfectMatching (Fin (2 * n))) :
    matchingEvalWeight 0 (fun u v ↦
        if (u = u₀ ∧ v = v₀) ∨ (u = v₀ ∧ v = u₀) ∨
           (u = v₀ ∧ v = r₀) ∨ (u = r₀ ∧ v = v₀) ∨
           (u = r₀ ∧ v = u₀) ∨ (u = u₀ ∧ v = r₀) then 1 else 0) M =
      Cslib.BitString.bitVal ℝ (decide (M.val u₀ = v₀ ∨ M.val v₀ = r₀ ∨ M.val r₀ = u₀)) := by
  simp only [matchingEvalWeight, zero_add]
  have hsum : ∑ u : Fin (2 * n),
      (if (u = u₀ ∧ M.val u = v₀) ∨ (u = v₀ ∧ M.val u = u₀) ∨
          (u = v₀ ∧ M.val u = r₀) ∨ (u = r₀ ∧ M.val u = v₀) ∨
          (u = r₀ ∧ M.val u = u₀) ∨ (u = u₀ ∧ M.val u = r₀) then (1 : ℝ) else 0) =
      ∑ u ∈ ({u₀, v₀, r₀} : Finset (Fin (2 * n))),
        (if (u = u₀ ∧ M.val u = v₀) ∨ (u = v₀ ∧ M.val u = u₀) ∨
            (u = v₀ ∧ M.val u = r₀) ∨ (u = r₀ ∧ M.val u = v₀) ∨
            (u = r₀ ∧ M.val u = u₀) ∨ (u = u₀ ∧ M.val u = r₀) then (1 : ℝ) else 0) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu ↦ ?_
    simp only [mem_insert, mem_singleton, not_or] at hu
    simp [hu.1, hu.2.1, hu.2.2]
  rw [hsum, Finset.sum_insert (by simp [h1, h3]), Finset.sum_pair h2]
  by_cases he1 : M.val u₀ = v₀
  · have hv : M.val v₀ = u₀ := by rw [← he1, M.apply_apply]
    have hr1 : M.val r₀ ≠ u₀ := fun h ↦ h2.symm (M.val.injective (h.trans hv.symm))
    have hr2 : M.val r₀ ≠ v₀ := fun h ↦ h3.symm (M.val.injective (h.trans he1.symm))
    simp [he1, hv, hr1, hr2, h1, h2, h3, h1.symm, h2.symm, h3.symm, Cslib.BitString.bitVal]
    ring
  · by_cases he2 : M.val v₀ = r₀
    · have hr : M.val r₀ = v₀ := by rw [← he2, M.apply_apply]
      have hu1 : M.val u₀ ≠ r₀ := fun h ↦ h1 (M.val.injective (h.trans he2.symm))
      simp [he1, he2, hr, hu1, h1, h2, h3, h1.symm, h2.symm, h3.symm, Cslib.BitString.bitVal]
      ring
    · by_cases he3 : M.val r₀ = u₀
      · have hu : M.val u₀ = r₀ := by rw [← he3, M.apply_apply]
        have hv1 : M.val v₀ ≠ u₀ := fun h ↦ h2 (M.val.injective (h.trans he3.symm))
        simp [he2, he3, hu, hv1, h1, h2, h3, h1.symm, h2.symm, h3.symm,
          Cslib.BitString.bitVal]
        ring
      · have hv1 : M.val v₀ ≠ u₀ := fun h ↦ he1 (by rw [← h, M.apply_apply])
        have hr1 : M.val r₀ ≠ v₀ := fun h ↦ he2 (by rw [← h, M.apply_apply])
        have hu1 : M.val u₀ ≠ r₀ := fun h ↦ he3 (by rw [← h, M.apply_apply])
        simp [he1, he2, he3, hv1, hr1, hu1, Cslib.BitString.bitVal]

/-- If `w - φ u - φ v` equals a star weight (`∑ φ = 0`), then `f` is a dictator. -/
theorem isMatchingDegreeOneClass_of_star_pot {n : ℕ}
    {f : TauCeti.PerfectMatching (Fin (2 * n)) → Bool}
    {w : Fin (2 * n) → Fin (2 * n) → ℝ}
    (hbit : ∀ M, Cslib.BitString.bitVal ℝ (f M) = matchingEvalWeight 0 w M)
    (v₀ : Fin (2 * n)) (S : Finset (Fin (2 * n))) (φ : Fin (2 * n) → ℝ)
    (hv₀ : v₀ ∉ S) (hφ0 : ∑ u : Fin (2 * n), φ u = 0)
    (hweq : ∀ u v, u ≠ v →
      w u v - φ u - φ v = if (u = v₀ ∧ v ∈ S) ∨ (v = v₀ ∧ u ∈ S) then 1 else 0) :
    IsMatchingDegreeOneClass f := by
  right; left
  refine ⟨v₀, S, fun M ↦ ?_⟩
  have h1 : Cslib.BitString.bitVal ℝ (f M) = if M.val v₀ ∈ S then 1 else 0 := by
    rw [hbit M, matchingEvalWeight_sub_potential 0 w φ M, zero_add, hφ0,
      ← matchingEvalWeight_star v₀ S hv₀ M]
    simp only [matchingEvalWeight]
    congr 2
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp [Ne.symm (M.apply_ne u), hweq u (M.val u) (Ne.symm (M.apply_ne u))]
  cases hf : f M <;> by_cases hm : M.val v₀ ∈ S <;> simp_all [Cslib.BitString.bitVal]

/-- If `w - φ u - φ v` equals a negated star weight (`∑ φ = 1`), then `f` is a dictator. -/
theorem isMatchingDegreeOneClass_of_star_neg_pot {n : ℕ}
    {f : TauCeti.PerfectMatching (Fin (2 * n)) → Bool}
    {w : Fin (2 * n) → Fin (2 * n) → ℝ}
    (hbit : ∀ M, Cslib.BitString.bitVal ℝ (f M) = matchingEvalWeight 0 w M)
    (v₀ : Fin (2 * n)) (S : Finset (Fin (2 * n))) (φ : Fin (2 * n) → ℝ)
    (hv₀ : v₀ ∉ S) (hφ1 : ∑ u : Fin (2 * n), φ u = 1)
    (hweq : ∀ u v, u ≠ v →
      w u v - φ u - φ v = if (u = v₀ ∧ v ∈ S) ∨ (v = v₀ ∧ u ∈ S) then -1 else 0) :
    IsMatchingDegreeOneClass f := by
  right; left
  refine ⟨v₀, Sᶜ.erase v₀, fun M ↦ ?_⟩
  have h1 : Cslib.BitString.bitVal ℝ (f M) = if M.val v₀ ∈ Sᶜ.erase v₀ then 1 else 0 := by
    rw [hbit M, matchingEvalWeight_sub_potential 0 w φ M, zero_add, hφ1]
    have hstep : matchingEvalWeight 1 (fun u v ↦ if u = v then 0 else w u v - φ u - φ v) M =
        1 - matchingEvalWeight 0
          (fun u v ↦ if (u = v₀ ∧ v ∈ S) ∨ (v = v₀ ∧ u ∈ S) then 1 else 0) M := by
      simp only [matchingEvalWeight, zero_add]
      have hsum : (∑ u : Fin (2 * n),
            if u = M.val u then (0 : ℝ) else w u (M.val u) - φ u - φ (M.val u)) =
          -(∑ u : Fin (2 * n),
            if (u = v₀ ∧ M.val u ∈ S) ∨ (M.val u = v₀ ∧ u ∈ S) then (1 : ℝ) else 0) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        have hne : u ≠ M.val u := (M.apply_ne u).symm
        simp only [hne, ↓reduceIte, hweq u (M.val u) hne]
        split_ifs <;> ring
      rw [hsum]; ring
    rw [hstep, matchingEvalWeight_star v₀ S hv₀ M]
    by_cases hM : M.val v₀ ∈ S <;> simp [hM, M.apply_ne v₀]
  cases hf : f M <;> by_cases hm : M.val v₀ ∈ Sᶜ.erase v₀ <;> simp_all [Cslib.BitString.bitVal]

/-- If `w - φ u - φ v` equals a triangle weight (`∑ φ = 0`), then `f` is a triangle indicator. -/
theorem isMatchingDegreeOneClass_of_tri_pot {n : ℕ}
    {f : TauCeti.PerfectMatching (Fin (2 * n)) → Bool}
    {w : Fin (2 * n) → Fin (2 * n) → ℝ}
    (hbit : ∀ M, Cslib.BitString.bitVal ℝ (f M) = matchingEvalWeight 0 w M)
    (u₀ v₀ r₀ : Fin (2 * n)) (φ : Fin (2 * n) → ℝ)
    (h1 : u₀ ≠ v₀) (h2 : v₀ ≠ r₀) (h3 : u₀ ≠ r₀)
    (hφ0 : ∑ u : Fin (2 * n), φ u = 0)
    (hweq : ∀ u v, u ≠ v →
      w u v - φ u - φ v =
        if (u = u₀ ∧ v = v₀) ∨ (u = v₀ ∧ v = u₀) ∨
           (u = v₀ ∧ v = r₀) ∨ (u = r₀ ∧ v = v₀) ∨
           (u = r₀ ∧ v = u₀) ∨ (u = u₀ ∧ v = r₀) then 1 else 0) :
    IsMatchingDegreeOneClass f := by
  right; right
  refine ⟨u₀, v₀, r₀, false, h1, h2, h3, fun M ↦ ?_⟩
  have hm : Cslib.BitString.bitVal ℝ (f M) =
      Cslib.BitString.bitVal ℝ (decide (M.val u₀ = v₀ ∨ M.val v₀ = r₀ ∨ M.val r₀ = u₀)) := by
    rw [hbit M, matchingEvalWeight_sub_potential 0 w φ M, zero_add, hφ0,
      ← matchingEvalWeight_tri u₀ v₀ r₀ h1 h2 h3 M]
    simp only [matchingEvalWeight]
    congr 2
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp [Ne.symm (M.apply_ne u), hweq u (M.val u) (Ne.symm (M.apply_ne u))]
  cases hf : f M <;>
    cases hd : decide (M.val u₀ = v₀ ∨ M.val v₀ = r₀ ∨ M.val r₀ = u₀) <;>
    simp_all [Cslib.BitString.bitVal]

/-- If `w - φ u - φ v` equals a negated triangle weight (`∑ φ = 1`), then `f` is a negated
triangle indicator. -/
theorem isMatchingDegreeOneClass_of_tri_neg_pot {n : ℕ}
    {f : TauCeti.PerfectMatching (Fin (2 * n)) → Bool}
    {w : Fin (2 * n) → Fin (2 * n) → ℝ}
    (hbit : ∀ M, Cslib.BitString.bitVal ℝ (f M) = matchingEvalWeight 0 w M)
    (u₀ v₀ r₀ : Fin (2 * n)) (φ : Fin (2 * n) → ℝ)
    (h1 : u₀ ≠ v₀) (h2 : v₀ ≠ r₀) (h3 : u₀ ≠ r₀)
    (hφ1 : ∑ u : Fin (2 * n), φ u = 1)
    (hweq : ∀ u v, u ≠ v →
      w u v - φ u - φ v =
        if (u = u₀ ∧ v = v₀) ∨ (u = v₀ ∧ v = u₀) ∨
           (u = v₀ ∧ v = r₀) ∨ (u = r₀ ∧ v = v₀) ∨
           (u = r₀ ∧ v = u₀) ∨ (u = u₀ ∧ v = r₀) then -1 else 0) :
    IsMatchingDegreeOneClass f := by
  right; right
  refine ⟨u₀, v₀, r₀, true, h1, h2, h3, fun M ↦ ?_⟩
  have hm : Cslib.BitString.bitVal ℝ (f M) =
      1 - Cslib.BitString.bitVal ℝ (decide (M.val u₀ = v₀ ∨ M.val v₀ = r₀ ∨ M.val r₀ = u₀)) := by
    rw [hbit M, matchingEvalWeight_sub_potential 0 w φ M, zero_add, hφ1,
      ← matchingEvalWeight_tri u₀ v₀ r₀ h1 h2 h3 M]
    simp only [matchingEvalWeight, zero_add]
    have hsum : (∑ u : Fin (2 * n),
          if u = M.val u then (0 : ℝ) else w u (M.val u) - φ u - φ (M.val u)) =
        -(∑ u : Fin (2 * n),
          if (u = u₀ ∧ M.val u = v₀) ∨ (u = v₀ ∧ M.val u = u₀) ∨
             (u = v₀ ∧ M.val u = r₀) ∨ (u = r₀ ∧ M.val u = v₀) ∨
             (u = r₀ ∧ M.val u = u₀) ∨ (u = u₀ ∧ M.val u = r₀) then (1 : ℝ) else 0) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hne : u ≠ M.val u := (M.apply_ne u).symm
      simp only [hne, ↓reduceIte, hweq u (M.val u) hne]
      split_ifs <;> ring
    rw [hsum]; ring
  cases hf : f M <;>
    cases hd : decide (M.val u₀ = v₀ ∨ M.val v₀ = r₀ ∨ M.val r₀ = u₀) <;>
    simp_all [Cslib.BitString.bitVal]

/-- Bundled normalized edge-weight representation of a non-constant degree-1 Boolean function on
`M_{2n}` around a sensitive 4-set `{a, b, c, d}`. -/
structure NormalizedMatchingData (n : ℕ) where
  /-- First vertex of the sensitive 4-set. -/
  a : Fin (2 * n)
  /-- Second vertex of the sensitive 4-set. -/
  b : Fin (2 * n)
  /-- Third vertex of the sensitive 4-set. -/
  c : Fin (2 * n)
  /-- Fourth vertex of the sensitive 4-set. -/
  d : Fin (2 * n)
  /-- `a ≠ b`. -/
  hab : a ≠ b
  /-- `a ≠ c`. -/
  hac : a ≠ c
  /-- `a ≠ d`. -/
  had : a ≠ d
  /-- `b ≠ c`. -/
  hbc : b ≠ c
  /-- `b ≠ d`. -/
  hbd : b ≠ d
  /-- `c ≠ d`. -/
  hcd : c ≠ d
  /-- Weight parameter `δ = w b c ∈ {0, 1}`. -/
  δ : ℝ
  /-- `δ ∈ {0, 1}`. -/
  hδ : δ = 0 ∨ δ = 1
  /-- Symmetric edge-weight matrix. -/
  w : Fin (2 * n) → Fin (2 * n) → ℝ
  /-- Symmetry of `w`. -/
  hsym : ∀ u v, w u v = w v u
  /-- Zero diagonal of `w`. -/
  hdiag : ∀ u, w u u = 0
  /-- `w` vanishes on pairs outside `{a, b, c, d}`. -/
  hwR : ∀ x y, x ∉ ({a, b, c, d} : Finset (Fin (2 * n))) →
    y ∉ ({a, b, c, d} : Finset (Fin (2 * n))) → w x y = 0
  /-- `w a b = 0`. -/
  hw_ab : w a b = 0
  /-- `w c d = 0`. -/
  hw_cd : w c d = 0
  /-- `w b d = 0`. -/
  hw_bd : w b d = 0
  /-- `w a d = 0`. -/
  hw_ad : w a d = 0
  /-- `w a c = 1`. -/
  hw_ac : w a c = 1
  /-- `w b c = δ`. -/
  hw_bc : w b c = δ
  /-- Boolean function represented by `w`. -/
  f : TauCeti.PerfectMatching (Fin (2 * n)) → Bool
  /-- `bitVal (f M) = matchingEvalWeight 0 w M`. -/
  hbit : ∀ M, Cslib.BitString.bitVal ℝ (f M) = matchingEvalWeight 0 w M

/-- The 4-element sensitive set `Q = {a, b, c, d}` of `NormalizedMatchingData`. -/
@[expose] def NormalizedMatchingData.Q {n : ℕ} (D : NormalizedMatchingData n) :
    Finset (Fin (2 * n)) :=
  {D.a, D.b, D.c, D.d}

/-- Definition equation for `NormalizedMatchingData.Q`. -/
theorem NormalizedMatchingData.Q_eq {n : ℕ} (D : NormalizedMatchingData n) :
    D.Q = {D.a, D.b, D.c, D.d} := rfl

/-- The complement `R = univ \ Q` of the sensitive 4-set. -/
@[expose] def NormalizedMatchingData.R {n : ℕ} (D : NormalizedMatchingData n) :
    Finset (Fin (2 * n)) :=
  Finset.univ \ D.Q

/-- Definition equation for `NormalizedMatchingData.R`. -/
theorem NormalizedMatchingData.R_eq {n : ℕ} (D : NormalizedMatchingData n) :
    D.R = Finset.univ \ D.Q := rfl

/-- Expanding a sum over `D.Q = {D.a, D.b, D.c, D.d}`. -/
theorem NormalizedMatchingData.sum_Q {n : ℕ} (D : NormalizedMatchingData n)
    (g : Fin (2 * n) → ℝ) :
    ∑ u ∈ D.Q, g u = g D.a + g D.b + g D.c + g D.d := by
  rw [NormalizedMatchingData.Q, Finset.sum_insert (by simp [D.hab, D.hac, D.had]),
    Finset.sum_insert (by simp [D.hbc, D.hbd]), Finset.sum_pair D.hcd]
  ring

/-- Cardinality of `R = univ \ {a, b, c, d}`. -/
theorem NormalizedMatchingData.card_R {n : ℕ} (D : NormalizedMatchingData n) :
    D.R.card = 2 * n - 4 := by
  rw [NormalizedMatchingData.R, Finset.card_sdiff_of_subset (Finset.subset_univ D.Q),
    Finset.card_univ, Fintype.card_fin, NormalizedMatchingData.Q,
    Finset.card_insert_of_notMem (by simp [D.hab, D.hac, D.had]),
    Finset.card_insert_of_notMem (by simp [D.hbc, D.hbd]),
    Finset.card_pair D.hcd]

/-- Every matching weight in `NormalizedMatchingData` takes values in `{0, 1}`. -/
theorem NormalizedMatchingData.val_zero_or_one {n : ℕ} (D : NormalizedMatchingData n)
    (M : TauCeti.PerfectMatching (Fin (2 * n))) :
    matchingEvalWeight 0 D.w M = 0 ∨ matchingEvalWeight 0 D.w M = 1 := by
  rw [← D.hbit M]
  cases D.f M <;> simp [Cslib.BitString.bitVal]

/-- Evaluating `matchingEvalWeight 0 D.w M` depends only on the edges incident to `D.Q`. -/
theorem NormalizedMatchingData.eval_eq_sum_Q {n : ℕ} (D : NormalizedMatchingData n)
    (M : TauCeti.PerfectMatching (Fin (2 * n))) :
    matchingEvalWeight 0 D.w M = (1 / 2 : ℝ) *
      ∑ u ∈ D.Q, (D.w u (M.val u) + if M.val u ∈ D.Q then 0 else D.w (M.val u) u) := by
  simp only [matchingEvalWeight, zero_add]
  congr 1
  have hpart : ∑ u : Fin (2 * n), D.w u (M.val u) =
      (∑ u ∈ D.Q, D.w u (M.val u)) + (∑ u ∈ D.R, D.w u (M.val u)) := by
    rw [add_comm, NormalizedMatchingData.R, Finset.sum_sdiff (Finset.subset_univ D.Q)]
  rw [hpart, Finset.sum_add_distrib]
  congr 1
  have hR_filt : ∑ u ∈ D.R, D.w u (M.val u) =
      ∑ u ∈ D.R.filter (fun u ↦ M.val u ∈ D.Q), D.w u (M.val u) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun u hu hnot ↦ ?_
    simp only [mem_filter, hu, true_and] at hnot
    exact D.hwR u (M.val u) (mem_sdiff.mp hu).2 hnot
  rw [hR_filt]
  have hQ_filt : ∑ u ∈ D.Q, (if M.val u ∈ D.Q then (0 : ℝ) else D.w (M.val u) u) =
      ∑ u ∈ D.Q.filter (fun u ↦ M.val u ∉ D.Q), D.w (M.val u) u := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases h : M.val u ∈ D.Q <;> simp [h]
  rw [hQ_filt]
  refine Finset.sum_bij (fun u _ ↦ M.val u) ?_ ?_ ?_ ?_
  · intro u hu
    obtain ⟨huR, hMuQ⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨hMuQ, by rw [M.apply_apply]; exact (mem_sdiff.mp huR).2⟩
  · intro _ _ _ _ h; exact M.val.injective h
  · intro v hv
    obtain ⟨hvQ, hMvQ⟩ := mem_filter.mp hv
    exact ⟨M.val v, mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hMvQ⟩,
      by rw [M.apply_apply]; exact hvQ⟩, M.apply_apply v⟩
  · intro u _; rw [M.apply_apply]

/-- The 6 binary weight equations obtained from any two distinct vertices `x, y ∈ D.R`. -/
theorem NormalizedMatchingData.six_eqs {n : ℕ} (D : NormalizedMatchingData n)
    {x y : Fin (2 * n)} (hx : x ∈ D.R) (hy : y ∈ D.R) (hxy : x ≠ y) :
    (1 + D.w D.b x + D.w D.d y = 0 ∨ 1 + D.w D.b x + D.w D.d y = 1) ∧
    (D.w D.c x + D.w D.d y = 0 ∨ D.w D.c x + D.w D.d y = 1) ∧
    (D.w D.a x + D.w D.b y = 0 ∨ D.w D.a x + D.w D.b y = 1) ∧
    (D.w D.a x + D.w D.c y = 0 ∨ D.w D.a x + D.w D.c y = 1) ∧
    (D.w D.b x + D.w D.c y = 0 ∨ D.w D.b x + D.w D.c y = 1) ∧
    (D.δ + D.w D.a x + D.w D.d y = 0 ∨ D.δ + D.w D.a x + D.w D.d y = 1) := by
  have hxQ : x ∉ D.Q := (mem_sdiff.mp hx).2
  have hyQ : y ∉ D.Q := (mem_sdiff.mp hy).2
  have hxne : x ≠ D.a ∧ x ≠ D.b ∧ x ≠ D.c ∧ x ≠ D.d := by
    simp only [NormalizedMatchingData.Q, mem_insert, mem_singleton, not_or] at hxQ; exact hxQ
  have hyne : y ≠ D.a ∧ y ≠ D.b ∧ y ≠ D.c ∧ y ≠ D.d := by
    simp only [NormalizedMatchingData.Q, mem_insert, mem_singleton, not_or] at hyQ; exact hyQ
  have hQsum : ∀ M : TauCeti.PerfectMatching (Fin (2 * n)),
      matchingEvalWeight 0 D.w M = (1 / 2 : ℝ) *
        ((D.w D.a (M.val D.a) + if M.val D.a ∈ D.Q then 0 else D.w (M.val D.a) D.a) +
         (D.w D.b (M.val D.b) + if M.val D.b ∈ D.Q then 0 else D.w (M.val D.b) D.b) +
         (D.w D.c (M.val D.c) + if M.val D.c ∈ D.Q then 0 else D.w (M.val D.c) D.c) +
         (D.w D.d (M.val D.d) + if M.val D.d ∈ D.Q then 0 else D.w (M.val D.d) D.d)) := by
    intro M
    rw [D.eval_eq_sum_Q M, D.sum_Q]
  have h3 : ∀ (u₁ v₁ u₂ v₂ u₃ v₃ : Fin (2 * n)),
      ([u₁, v₁, u₂, v₂, u₃, v₃]).Nodup →
      ∃ M : TauCeti.PerfectMatching (Fin (2 * n)),
        M.val u₁ = v₁ ∧ M.val u₂ = v₂ ∧ M.val u₃ = v₃ := by
    intro u₁ v₁ u₂ v₂ u₃ v₃ hnd
    obtain ⟨M, hM⟩ := exists_matching_with_edges [(u₁, v₁), (u₂, v₂), (u₃, v₃)] hnd
    exact ⟨M, hM (u₁, v₁) (by simp), hM (u₂, v₂) (by simp), hM (u₃, v₃) (by simp)⟩
  have hQa : D.a ∈ D.Q := by simp [NormalizedMatchingData.Q]
  have hQb : D.b ∈ D.Q := by simp [NormalizedMatchingData.Q]
  have hQc : D.c ∈ D.Q := by simp [NormalizedMatchingData.Q]
  have hQd : D.d ∈ D.Q := by simp [NormalizedMatchingData.Q]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨M, h1, h2, h3'⟩ := h3 D.a D.c D.b x D.d y (by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨D.hac, D.hab, hxne.1.symm, D.had, hyne.1.symm⟩,
             ⟨D.hbc.symm, hxne.2.2.1.symm, D.hcd, hyne.2.2.1.symm⟩,
             ⟨hxne.2.1.symm, D.hbd, hyne.2.1.symm⟩, ⟨hxne.2.2.2, hxy⟩, hyne.2.2.2.symm⟩)
    have hc1 : M.val D.c = D.a := by rw [← h1, M.apply_apply]
    have hv := D.val_zero_or_one M
    rw [hQsum M, h1, h2, hc1, h3'] at hv
    simp only [hQa, hQc, hxQ, hyQ, ↓reduceIte, D.hw_ac, D.hsym D.c D.a, D.hsym x D.b,
      D.hsym y D.d] at hv
    rcases hv with hv | hv <;> [left; right] <;> linarith
  · obtain ⟨M, h1, h2, h3'⟩ := h3 D.a D.b D.c x D.d y (by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨D.hab, D.hac, hxne.1.symm, D.had, hyne.1.symm⟩,
             ⟨D.hbc, hxne.2.1.symm, D.hbd, hyne.2.1.symm⟩,
             ⟨hxne.2.2.1.symm, D.hcd, hyne.2.2.1.symm⟩, ⟨hxne.2.2.2, hxy⟩, hyne.2.2.2.symm⟩)
    have hb1 : M.val D.b = D.a := by rw [← h1, M.apply_apply]
    have hv := D.val_zero_or_one M
    rw [hQsum M, h1, hb1, h2, h3'] at hv
    simp only [hQa, hQb, hxQ, hyQ, ↓reduceIte, D.hw_ab, D.hsym D.b D.a, D.hsym x D.c,
      D.hsym y D.d] at hv
    rcases hv with hv | hv <;> [left; right] <;> linarith
  · obtain ⟨M, h1, h2, h3'⟩ := h3 D.c D.d D.a x D.b y (by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨D.hcd, D.hac.symm, hxne.2.2.1.symm, D.hbc.symm, hyne.2.2.1.symm⟩,
             ⟨D.had.symm, hxne.2.2.2.symm, D.hbd.symm, hyne.2.2.2.symm⟩,
             ⟨hxne.1.symm, D.hab, hyne.1.symm⟩, ⟨hxne.2.1, hxy⟩, hyne.2.1.symm⟩)
    have hd1 : M.val D.d = D.c := by rw [← h1, M.apply_apply]
    have hv := D.val_zero_or_one M
    rw [hQsum M, h2, h3', h1, hd1] at hv
    simp only [hQc, hQd, hxQ, hyQ, ↓reduceIte, D.hw_cd, D.hsym D.d D.c, D.hsym x D.a,
      D.hsym y D.b] at hv
    rcases hv with hv | hv <;> [left; right] <;> linarith
  · obtain ⟨M, h1, h2, h3'⟩ := h3 D.b D.d D.a x D.c y (by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨D.hbd, D.hab.symm, hxne.2.1.symm, D.hbc, hyne.2.1.symm⟩,
             ⟨D.had.symm, hxne.2.2.2.symm, D.hcd.symm, hyne.2.2.2.symm⟩,
             ⟨hxne.1.symm, D.hac, hyne.1.symm⟩, ⟨hxne.2.2.1, hxy⟩, hyne.2.2.1.symm⟩)
    have hd1 : M.val D.d = D.b := by rw [← h1, M.apply_apply]
    have hv := D.val_zero_or_one M
    rw [hQsum M, h2, h1, h3', hd1] at hv
    simp only [hQb, hQd, hxQ, hyQ, ↓reduceIte, D.hw_bd, D.hsym D.d D.b, D.hsym x D.a,
      D.hsym y D.c] at hv
    rcases hv with hv | hv <;> [left; right] <;> linarith
  · obtain ⟨M, h1, h2, h3'⟩ := h3 D.a D.d D.b x D.c y (by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨D.had, D.hab, hxne.1.symm, D.hac, hyne.1.symm⟩,
             ⟨D.hbd.symm, hxne.2.2.2.symm, D.hcd.symm, hyne.2.2.2.symm⟩,
             ⟨hxne.2.1.symm, D.hbc, hyne.2.1.symm⟩, ⟨hxne.2.2.1, hxy⟩, hyne.2.2.1.symm⟩)
    have hd1 : M.val D.d = D.a := by rw [← h1, M.apply_apply]
    have hv := D.val_zero_or_one M
    rw [hQsum M, h1, h2, h3', hd1] at hv
    simp only [hQa, hQd, hxQ, hyQ, ↓reduceIte, D.hw_ad, D.hsym D.d D.a, D.hsym x D.b,
      D.hsym y D.c] at hv
    rcases hv with hv | hv <;> [left; right] <;> linarith
  · obtain ⟨M, h1, h2, h3'⟩ := h3 D.b D.c D.a x D.d y (by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨D.hbc, D.hab.symm, hxne.2.1.symm, D.hbd, hyne.2.1.symm⟩,
             ⟨D.hac.symm, hxne.2.2.1.symm, D.hcd, hyne.2.2.1.symm⟩,
             ⟨hxne.1.symm, D.had, hyne.1.symm⟩, ⟨hxne.2.2.2, hxy⟩, hyne.2.2.2.symm⟩)
    have hc1 : M.val D.c = D.b := by rw [← h1, M.apply_apply]
    have hv := D.val_zero_or_one M
    rw [hQsum M, h2, h1, hc1, h3'] at hv
    simp only [hQb, hQc, hxQ, hyQ, ↓reduceIte, D.hw_bc, D.hsym D.c D.b, D.hsym x D.a,
      D.hsym y D.d] at hv
    rcases hv with hv | hv <;> [left; right] <;> linarith

/-- Four-vertex equation on `D.R` when `|D.R| ≥ 4`. -/
theorem NormalizedMatchingData.four_eq {n : ℕ} (D : NormalizedMatchingData n)
    {x y z t : Fin (2 * n)} (hx : x ∈ D.R) (hy : y ∈ D.R) (hz : z ∈ D.R) (ht : t ∈ D.R)
    (hxy : x ≠ y) (hxz : x ≠ z) (hxt : x ≠ t) (hyz : y ≠ z) (hyt : y ≠ t) (hzt : z ≠ t) :
    D.w D.a x + D.w D.b y + D.w D.c z + D.w D.d t = 0 ∨
    D.w D.a x + D.w D.b y + D.w D.c z + D.w D.d t = 1 := by
  have hxQ : x ∉ D.Q := (mem_sdiff.mp hx).2
  have hyQ : y ∉ D.Q := (mem_sdiff.mp hy).2
  have hzQ : z ∉ D.Q := (mem_sdiff.mp hz).2
  have htQ : t ∉ D.Q := (mem_sdiff.mp ht).2
  have hneQ : ∀ u, u ∉ D.Q → u ≠ D.a ∧ u ≠ D.b ∧ u ≠ D.c ∧ u ≠ D.d := fun u hu ↦ by
    simp only [NormalizedMatchingData.Q, mem_insert, mem_singleton, not_or] at hu; exact hu
  have hx' := hneQ x hxQ; have hy' := hneQ y hyQ
  have hz' := hneQ z hzQ; have ht' := hneQ t htQ
  obtain ⟨M, hM⟩ := exists_matching_with_edges [(D.a, x), (D.b, y), (D.c, z), (D.d, t)] (by
    simp only [List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
      not_false_eq_true, and_true]
    exact ⟨⟨hx'.1.symm, D.hab, hy'.1.symm, D.hac, hz'.1.symm, D.had, ht'.1.symm⟩,
           ⟨hx'.2.1, hxy, hx'.2.2.1, hxz, hx'.2.2.2, hxt⟩,
           ⟨hy'.2.1.symm, D.hbc, hz'.2.1.symm, D.hbd, ht'.2.1.symm⟩,
           ⟨hy'.2.2.1, hyz, hy'.2.2.2, hyt⟩,
           ⟨hz'.2.2.1.symm, D.hcd, ht'.2.2.1.symm⟩,
           ⟨hz'.2.2.2, hzt⟩, ht'.2.2.2.symm⟩)
  have h1 : M.val D.a = x := hM (D.a, x) (by simp)
  have h2 : M.val D.b = y := hM (D.b, y) (by simp)
  have h3 : M.val D.c = z := hM (D.c, z) (by simp)
  have h4 : M.val D.d = t := hM (D.d, t) (by simp)
  have hv := D.val_zero_or_one M
  rw [D.eval_eq_sum_Q M, D.sum_Q, h1, h2, h3, h4] at hv
  simp only [hxQ, hyQ, hzQ, htQ, ↓reduceIte, D.hsym x D.a, D.hsym y D.b, D.hsym z D.c,
    D.hsym t D.d] at hv
  rcases hv with hv | hv <;> [left; right] <;> linarith

/-- Helper for summing a potential supported on `{D.a, D.b, D.c, D.d}`. -/
theorem NormalizedMatchingData.sum_pot_Q {n : ℕ} (D : NormalizedMatchingData n)
    (pa pb pc pd : ℝ) :
    ∑ u : Fin (2 * n),
      (if u = D.a then pa else if u = D.b then pb else if u = D.c then pc
       else if u = D.d then pd else 0) = pa + pb + pc + pd := by
  rw [← Finset.sum_subset (Finset.subset_univ D.Q)]
  · rw [D.sum_Q]
    simp only [↓reduceIte, D.hab.symm, D.hac.symm, D.had.symm, D.hbc.symm, D.hbd.symm, D.hcd.symm]
  · intro u _ hu
    simp only [NormalizedMatchingData.Q, mem_insert, mem_singleton, not_or] at hu
    simp [hu.1, hu.2.1, hu.2.2.1, hu.2.2.2]

/-- Symmetry C: relabel `(a, b, c, d) ↦ (c, d, a, b)` keeping `f` unchanged, shifting by a
potential on `Q` so `w' c x = w c x - δ / 2` for `x ∈ R`. -/
@[expose] noncomputable def NormalizedMatchingData.symC {n : ℕ} (D : NormalizedMatchingData n) :
    NormalizedMatchingData n :=
  let φ : Fin (2 * n) → ℝ := fun u ↦
    if u = D.a then -D.δ / 2 else if u = D.b then D.δ / 2
    else if u = D.c then D.δ / 2 else if u = D.d then -D.δ / 2 else 0
  let w' : Fin (2 * n) → Fin (2 * n) → ℝ := fun u v ↦
    if u = v then 0 else D.w u v - φ u - φ v
  { a := D.c, b := D.d, c := D.a, d := D.b
    hab := D.hcd, hac := D.hac.symm, had := D.hbc.symm, hbc := D.had.symm, hbd := D.hbd.symm,
    hcd := D.hab, δ := D.δ, hδ := D.hδ, w := w'
    hsym := fun u v ↦ by
      by_cases huv : u = v
      · subst huv; simp [w']
      · simp [w', huv, Ne.symm huv, D.hsym u v]; ring
    hdiag := fun u ↦ by simp [w']
    hwR := fun x y hx hy ↦ by
      have hx' : x ∉ D.Q := fun h ↦ hx (by
        simp only [NormalizedMatchingData.Q, mem_insert, mem_singleton] at h ⊢; tauto)
      have hy' : y ∉ D.Q := fun h ↦ hy (by
        simp only [NormalizedMatchingData.Q, mem_insert, mem_singleton] at h ⊢; tauto)
      by_cases hxy : x = y
      · subst hxy; simp [w']
      · simp only [NormalizedMatchingData.Q, mem_insert, mem_singleton, not_or] at hx' hy'
        simp [w', hxy, φ, hx'.1, hx'.2.1, hx'.2.2.1, hx'.2.2.2,
          hy'.1, hy'.2.1, hy'.2.2.1, hy'.2.2.2,
          D.hwR x y (by simp [hx'.1, hx'.2.1, hx'.2.2.1, hx'.2.2.2])
            (by simp [hy'.1, hy'.2.1, hy'.2.2.1, hy'.2.2.2])]
    hw_ab := by
      simp [w', φ, D.hcd, D.hcd.symm, D.hac.symm, D.hbc.symm, D.had.symm, D.hbd.symm, D.hw_cd]
      ring
    hw_cd := by simp [w', φ, D.hab, D.hab.symm, D.hw_ab]; ring
    hw_bd := by
      simp [w', φ, D.hbd.symm, D.hab.symm, D.had.symm, D.hcd.symm, D.hsym D.d D.b, D.hw_bd]; ring
    hw_ad := by
      simp [w', φ, D.hbc.symm, D.hac.symm, D.hab.symm, D.hsym D.c D.b, D.hw_bc]; ring
    hw_ac := by
      simp [w', φ, D.hac.symm, D.hbc.symm, D.hsym D.c D.a, D.hw_ac]; ring
    hw_bc := by
      simp [w', φ, D.had.symm, D.hbd.symm, D.hcd.symm, D.hsym D.d D.a, D.hw_ad]; ring
    f := D.f
    hbit := fun M ↦ by
      rw [D.hbit M, matchingEvalWeight_sub_potential 0 D.w φ M]
      have hφ0 : ∑ u : Fin (2 * n), φ u = 0 := by
        rw [D.sum_pot_Q]; ring
      rw [zero_add, hφ0] }

/-- Symmetry B: negate `f` and relabel `(a, b, c, d) ↦ (b, d, a, c)`, shifting `-w` so
`w' b x = -w b x + δ / 2` for `x ∈ R`. -/
@[expose] noncomputable def NormalizedMatchingData.symB {n : ℕ} (D : NormalizedMatchingData n) :
    NormalizedMatchingData n :=
  let φ : Fin (2 * n) → ℝ := fun u ↦
    if u = D.a then D.δ / 2 - 1 else if u = D.b then -D.δ / 2
    else if u = D.c then -D.δ / 2 else if u = D.d then D.δ / 2 else 0
  let w' : Fin (2 * n) → Fin (2 * n) → ℝ := fun u v ↦
    if u = v then 0 else -D.w u v - φ u - φ v
  { a := D.b, b := D.d, c := D.a, d := D.c
    hab := D.hbd, hac := D.hab.symm, had := D.hbc, hbc := D.had.symm, hbd := D.hcd.symm,
    hcd := D.hac, δ := 1 - D.δ
    hδ := by rcases D.hδ with h | h <;> [right; left] <;> linarith
    w := w'
    hsym := fun u v ↦ by
      by_cases huv : u = v
      · subst huv; simp [w']
      · simp [w', huv, Ne.symm huv, D.hsym u v]; ring
    hdiag := fun u ↦ by simp [w']
    hwR := fun x y hx hy ↦ by
      have hx' : x ∉ D.Q := fun h ↦ hx (by
        simp only [NormalizedMatchingData.Q, mem_insert, mem_singleton] at h ⊢; tauto)
      have hy' : y ∉ D.Q := fun h ↦ hy (by
        simp only [NormalizedMatchingData.Q, mem_insert, mem_singleton] at h ⊢; tauto)
      by_cases hxy : x = y
      · subst hxy; simp [w']
      · simp only [NormalizedMatchingData.Q, mem_insert, mem_singleton, not_or] at hx' hy'
        simp [w', hxy, φ, hx'.1, hx'.2.1, hx'.2.2.1, hx'.2.2.2,
          hy'.1, hy'.2.1, hy'.2.2.1, hy'.2.2.2,
          D.hwR x y (by simp [hx'.1, hx'.2.1, hx'.2.2.1, hx'.2.2.2])
            (by simp [hy'.1, hy'.2.1, hy'.2.2.1, hy'.2.2.2])]
    hw_ab := by
      simp [w', φ, D.hbd, D.hbd.symm, D.hab.symm, D.had.symm, D.hcd.symm, D.hw_bd]; ring
    hw_cd := by
      simp [w', φ, D.hac, D.hac.symm, D.hbc.symm, D.hw_ac]; ring
    hw_bd := by
      simp [w', φ, D.hcd.symm, D.had.symm, D.hbd.symm, D.hac.symm, D.hbc.symm,
        D.hsym D.d D.c, D.hw_cd]; ring
    hw_ad := by
      simp [w', φ, D.hbc, D.hab.symm, D.hac.symm, D.hw_bc]; ring
    hw_ac := by
      simp [w', φ, D.hab.symm, D.hsym D.b D.a, D.hw_ab]; ring
    hw_bc := by
      simp [w', φ, D.had.symm, D.hbd.symm, D.hcd.symm, D.hsym D.d D.a, D.hw_ad]; ring
    f := fun M ↦ !D.f M
    hbit := fun M ↦ by
      have hneg : Cslib.BitString.bitVal ℝ (!D.f M) =
          matchingEvalWeight 1 (fun u v ↦ -D.w u v) M := by
        have h1 : Cslib.BitString.bitVal ℝ (!D.f M) = 1 - Cslib.BitString.bitVal ℝ (D.f M) := by
          cases D.f M <;> simp [Cslib.BitString.bitVal]
        rw [h1, D.hbit M]
        simp only [matchingEvalWeight, zero_add, Finset.sum_neg_distrib]
        ring
      rw [hneg, matchingEvalWeight_sub_potential 1 (fun u v ↦ -D.w u v) φ M]
      have hφ : 1 + ∑ u : Fin (2 * n), φ u = 0 := by
        rw [D.sum_pot_Q]; ring
      rw [hφ] }

/-- Symmetry D: negate `f` and relabel `(a, b, c, d) ↦ (d, b, c, a)`, shifting `-w` so
`w' d x = -w d x` for `x ∈ R`. -/
@[expose] noncomputable def NormalizedMatchingData.symD {n : ℕ} (D : NormalizedMatchingData n) :
    NormalizedMatchingData n :=
  let φ : Fin (2 * n) → ℝ := fun u ↦
    if u = D.a then 0 else if u = D.b then 0 else if u = D.c then -1 else if u = D.d then 0 else 0
  let w' : Fin (2 * n) → Fin (2 * n) → ℝ := fun u v ↦
    if u = v then 0 else -D.w u v - φ u - φ v
  { a := D.d, b := D.b, c := D.c, d := D.a
    hab := D.hbd.symm, hac := D.hcd.symm, had := D.had.symm, hbc := D.hbc, hbd := D.hab.symm,
    hcd := D.hac.symm, δ := 1 - D.δ
    hδ := by rcases D.hδ with h | h <;> [right; left] <;> linarith
    w := w'
    hsym := fun u v ↦ by
      by_cases huv : u = v
      · subst huv; simp [w']
      · simp [w', huv, Ne.symm huv, D.hsym u v]; ring
    hdiag := fun u ↦ by simp [w']
    hwR := fun x y hx hy ↦ by
      have hx' : x ∉ D.Q := fun h ↦ hx (by
        simp only [NormalizedMatchingData.Q, mem_insert, mem_singleton] at h ⊢; tauto)
      have hy' : y ∉ D.Q := fun h ↦ hy (by
        simp only [NormalizedMatchingData.Q, mem_insert, mem_singleton] at h ⊢; tauto)
      by_cases hxy : x = y
      · subst hxy; simp [w']
      · simp only [NormalizedMatchingData.Q, mem_insert, mem_singleton, not_or] at hx' hy'
        simp [w', hxy, φ, hx'.1, hx'.2.1, hx'.2.2.1, hy'.1, hy'.2.1, hy'.2.2.1,
          D.hwR x y (by simp [hx'.1, hx'.2.1, hx'.2.2.1, hx'.2.2.2])
            (by simp [hy'.1, hy'.2.1, hy'.2.2.1, hy'.2.2.2])]
    hw_ab := by
      simp [w', φ, D.hbd.symm, D.hab.symm, D.had.symm, D.hcd.symm, D.hsym D.d D.b, D.hw_bd]
    hw_cd := by
      simp [w', φ, D.hac.symm, D.hbc.symm, D.hsym D.c D.a, D.hw_ac]
    hw_bd := by
      simp [w', φ, D.hab.symm, D.hsym D.b D.a, D.hw_ab]
    hw_ad := by
      simp [w', φ, D.had.symm, D.hbd.symm, D.hcd.symm, D.hsym D.d D.a, D.hw_ad]
    hw_ac := by
      simp [w', φ, D.hcd.symm, D.had.symm, D.hbd.symm, D.hac.symm, D.hbc.symm,
        D.hsym D.d D.c, D.hw_cd]
    hw_bc := by
      simp [w', φ, D.hbc, D.hbc.symm, D.hab.symm, D.hac.symm, D.hw_bc]; ring
    f := fun M ↦ !D.f M
    hbit := fun M ↦ by
      have hneg : Cslib.BitString.bitVal ℝ (!D.f M) =
          matchingEvalWeight 1 (fun u v ↦ -D.w u v) M := by
        have h1 : Cslib.BitString.bitVal ℝ (!D.f M) = 1 - Cslib.BitString.bitVal ℝ (D.f M) := by
          cases D.f M <;> simp [Cslib.BitString.bitVal]
        rw [h1, D.hbit M]
        simp only [matchingEvalWeight, zero_add, Finset.sum_neg_distrib]
        ring
      rw [hneg, matchingEvalWeight_sub_potential 1 (fun u v ↦ -D.w u v) φ M]
      have hφ : 1 + ∑ u : Fin (2 * n), φ u = 0 := by
        rw [D.sum_pot_Q]; ring
      rw [hφ] }

/-- `D.symC` has the same complement `R` as `D`. -/
theorem NormalizedMatchingData.symC_R {n : ℕ} (D : NormalizedMatchingData n) :
    D.symC.R = D.R := by
  ext x
  simp only [NormalizedMatchingData.R, NormalizedMatchingData.Q, NormalizedMatchingData.symC,
    mem_sdiff, mem_univ, mem_insert, mem_singleton, true_and, not_or]
  tauto

/-- Weight of `D.symC` from `D.symC.a` to any `x ∈ D.R`. -/
theorem NormalizedMatchingData.symC_w_a {n : ℕ} (D : NormalizedMatchingData n)
    {x : Fin (2 * n)} (hx : x ∈ D.R) :
    D.symC.w D.symC.a x = D.w D.c x - D.δ / 2 := by
  have hxne := (mem_sdiff.mp hx).2
  simp only [NormalizedMatchingData.Q, mem_insert, mem_singleton, not_or] at hxne
  simp only [NormalizedMatchingData.symC, hxne.1, hxne.2.1, hxne.2.2.1, hxne.2.2.2,
    Ne.symm hxne.2.2.1, D.hac.symm, D.hbc.symm, ↓reduceIte, sub_zero]

/-- `D.symB` has the same complement `R` as `D`. -/
theorem NormalizedMatchingData.symB_R {n : ℕ} (D : NormalizedMatchingData n) :
    D.symB.R = D.R := by
  ext x
  simp only [NormalizedMatchingData.R, NormalizedMatchingData.Q, NormalizedMatchingData.symB,
    mem_sdiff, mem_univ, mem_insert, mem_singleton, true_and, not_or]
  tauto

/-- Weight of `D.symB` from `D.symB.a` to any `x ∈ D.R`. -/
theorem NormalizedMatchingData.symB_w_a {n : ℕ} (D : NormalizedMatchingData n)
    {x : Fin (2 * n)} (hx : x ∈ D.R) :
    D.symB.w D.symB.a x = -D.w D.b x + D.δ / 2 := by
  have hxne := (mem_sdiff.mp hx).2
  simp only [NormalizedMatchingData.Q, mem_insert, mem_singleton, not_or] at hxne
  simp only [NormalizedMatchingData.symB, hxne.1, hxne.2.1, hxne.2.2.1, hxne.2.2.2,
    Ne.symm hxne.2.1, D.hab.symm, ↓reduceIte, sub_zero]
  ring

/-- `D.symD` has the same complement `R` as `D`. -/
theorem NormalizedMatchingData.symD_R {n : ℕ} (D : NormalizedMatchingData n) :
    D.symD.R = D.R := by
  ext x
  simp only [NormalizedMatchingData.R, NormalizedMatchingData.Q, NormalizedMatchingData.symD,
    mem_sdiff, mem_univ, mem_insert, mem_singleton, true_and, not_or]
  tauto

/-- Weight of `D.symD` from `D.symD.a` to any `x ∈ D.R`. -/
theorem NormalizedMatchingData.symD_w_a {n : ℕ} (D : NormalizedMatchingData n)
    {x : Fin (2 * n)} (hx : x ∈ D.R) :
    D.symD.w D.symD.a x = -D.w D.d x := by
  have hxne := (mem_sdiff.mp hx).2
  simp only [NormalizedMatchingData.Q, mem_insert, mem_singleton, not_or] at hxne
  simp only [NormalizedMatchingData.symD, hxne.1, hxne.2.1, hxne.2.2.1, hxne.2.2.2,
    Ne.symm hxne.2.2.2, D.had.symm, D.hbd.symm, D.hcd.symm, ↓reduceIte, sub_zero]

end Papers.lipics_itcs_2021_87

