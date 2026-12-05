module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcelo Campos, Matthew Coulson, Oriol
   Serra, Maximilian Wötzel, "The Typical Approximate Structure of Sets with Bounded Sumset",
   arXiv:2108.06253, https://arxiv.org/abs/2108.06253, DOI: https://doi.org/10.1137/22m1511801.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2108_06253.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Int.GCD
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2108_06253.RobustKneser

/-!
# Robust Asymmetric Freiman Theorem and Relative Sumset Stability

This module formalizes the asymmetric robust Freiman `3k - 4` theorem for restricted sumsets of
integers and its relative stability corollary from Section 3 of Campos, Coulson, Serra, and
Wötzel (`arXiv:2108.06253`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2108.06253».prop_freiman3k4robust`: asymmetric robust Freiman structural theorem
  covering `(1 - √ε)`-fractions of `U` and `V` by proper arithmetic progressions `P` and `Q` of
  common difference `d > 0` when `|U +_Γ V| - |U| - |V| < min(|U|, |V|)/2 - 13 √ε max(|U|, |V|)`.
* `Papers.«arxiv-2108.06253».cor_relativestability`: relative stability dichotomy for integer
  subsets `A₁, A₂, B` with `(1 - ε)|B| ≤ |A₁| + |A₂|` and `2 / ε ≤ max(|A₁|, |A₂|)`.
* `Papers.«arxiv-2108.06253».not_cor_relativestability_without_size_bounds`: counterexample on
  `Finset ℤ` demonstrating that omitting `2 / ε ≤ max(|A₁|, |A₂|)` invalidates the dichotomy.

## Source correspondence

* `main.tex:358-366, 668-752` — Theorem 3.3 (`\label{prop:freiman3k4robust}`):
  `prop_freiman3k4robust`.
* `main.tex:377-405` — Corollary 3.4 (`\label{cor:relativestability}`): `cor_relativestability`
  and `not_cor_relativestability_without_size_bounds`.

## Formalization notes

In `arXiv:2108.06253` (`main.tex:377-385`, `\label{cor:relativestability}`), the statement omits
a lower bound on `max(|A₁|, |A₂|)`, whereas the proof (`main.tex:397`) applies
`\label{prop:freiman3k4robust}` with `ε²` in place of `ε`, which requires
`2 / √(ε²) = 2 / ε ≤ max(|A₁|, |A₂|)` (once `2 / ε ≤ max(|A₁|, |A₂|)` holds, `min(|A₁|, |A₂|) ≥ 3`
follows automatically from the remaining hypotheses). Without this size condition,
`s₁ = s₂ = 1`, `ε = 1 / 10000`, `A₁ = A₂ = {0, 1, 3}`, and `B = {0, 1, 2, 3, 4, 6}` satisfy all
printed hypotheses while failing both conclusions (`not_cor_relativestability_without_size_bounds`).
-/

public section

namespace Papers.arxiv_2108_06253

open Finset
open scoped Pointwise

/-! ### Popular-sum saturation and sharp modular fiber lifting -/

private lemma popular_saturation {A B : Finset ℤ} {G₀ : Finset (ℤ × ℤ)} (hG₀ : G₀ ⊆ A ×ˢ B)
    (K : ℕ) {s : ℕ} (hleft : ∀ a ∈ A, (#B : ℤ) - (s : ℤ) ≤ (leftDeg G₀ a : ℤ))
    (hright : ∀ b ∈ B, (#A : ℤ) - (s : ℤ) ≤ (rightDeg G₀ b : ℤ)) :
    let G' := G₀ ∪ (A ×ˢ B).filter (fun p ↦ K ≤ A.addConvolution B (p.1 + p.2))
    G₀ ⊆ G' ∧ IsRegularRestricted A B K s G' ∧
      #(restrictedSumset G' \ restrictedSumset G₀) * K ≤ #((A ×ˢ B) \ G₀) ∧
      #(restrictedSumset G') =
        #(restrictedSumset G₀) + #(restrictedSumset G' \ restrictedSumset G₀) := by
  intro G'
  have hsub : G₀ ⊆ G' := subset_union_left
  have hreg : IsRegularRestricted A B K s G' := by
    rw [isRegularRestricted_iff]
    refine ⟨union_subset hG₀ (filter_subset _ _), fun a ha ↦ ?_, fun b hb ↦ ?_, fun c hc hconv ↦ ?_⟩
    · refine (hleft a ha).trans (Nat.cast_le.mpr ?_)
      rw [leftDeg_def, leftDeg_def]
      exact card_le_card fun b hb ↦ mem_leftNbh_iff.mpr (hsub (mem_leftNbh_iff.mp hb))
    · refine (hright b hb).trans (Nat.cast_le.mpr ?_)
      rw [rightDeg_def, rightDeg_def]
      exact card_le_card fun a ha ↦ mem_rightNbh_iff.mpr (hsub (mem_rightNbh_iff.mp ha))
    · obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hc
      exact mem_restrictedSumset_iff.mpr
        ⟨(a, b), mem_union_right _ (mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩, hconv⟩), rfl⟩
  set New := restrictedSumset G' \ restrictedSumset G₀
  have hmul : #New * K ≤ #((A ×ˢ B) \ G₀) := by
    let fib : ℤ → Finset (ℤ × ℤ) := fun c ↦ ((A ×ˢ B) \ G₀).filter (fun q ↦ q.1 + q.2 = c)
    have hfib_ge : ∀ c ∈ New, K ≤ #(fib c) := by
      intro c hc
      obtain ⟨hcG', hcNot⟩ := mem_sdiff.mp hc
      obtain ⟨p, hpG', rfl⟩ := mem_restrictedSumset_iff.mp hcG'
      have hp_pop : p ∈ (A ×ˢ B).filter (fun q ↦ K ≤ A.addConvolution B (q.1 + q.2)) :=
        (mem_union.mp hpG').resolve_left fun hp0 ↦
          hcNot (mem_restrictedSumset_iff.mpr ⟨p, hp0, rfl⟩)
      have hfib_eq : fib (p.1 + p.2) = (A ×ˢ B).filter (fun q ↦ q.1 + q.2 = p.1 + p.2) := by
        ext q; simp only [fib, mem_filter, mem_sdiff]
        exact ⟨fun ⟨⟨hq, _⟩, hs⟩ ↦ ⟨hq, hs⟩, fun ⟨hq, hs⟩ ↦
          ⟨⟨hq, fun h0 ↦ hcNot (mem_restrictedSumset_iff.mpr ⟨q, h0, hs⟩)⟩, hs⟩⟩
      rw [hfib_eq, card_add_eq]; exact (mem_filter.mp hp_pop).2
    calc #New * K = ∑ _ ∈ New, K := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ c ∈ New, #(fib c) := sum_le_sum hfib_ge
      _ = #(New.biUnion fib) := (card_biUnion fun _ _ _ _ hne ↦ disjoint_left.mpr fun _ h₁ h₂ ↦
          hne ((mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2)).symm
      _ ≤ #((A ×ˢ B) \ G₀) := card_le_card (biUnion_subset.mpr fun _ _ ↦ filter_subset _ _)
  exact ⟨hsub, hreg, hmul,
    (card_sdiff_add_card_eq_card (restrictedSumset_mono hsub)).symm.trans (add_comm _ _)⟩

private lemma card_sub_one_le_card_image_zmod_rf {ℓ : ℕ} {S : Finset ℤ} (hS : S ⊆ Icc 0 (ℓ : ℤ)) :
    #S - 1 ≤ #(S.image (Int.castAddHom (ZMod ℓ))) := by
  have hinj : Set.InjOn (Int.castAddHom (ZMod ℓ)) ((S \ {(ℓ : ℤ)} : Finset ℤ) : Set ℤ) := by
    intro x hx y hy hxy
    simp only [mem_coe, mem_sdiff, mem_singleton] at hx hy
    have hxI := mem_Icc.mp (hS hx.1); have hyI := mem_Icc.mp (hS hy.1)
    have hxlt : x < (ℓ : ℤ) := lt_of_le_of_ne hxI.2 hx.2
    have hylt : y < (ℓ : ℤ) := lt_of_le_of_ne hyI.2 hy.2
    have hsub : ((y - x : ℤ) : ZMod ℓ) = 0 := by
      push_cast; exact sub_eq_zero.mpr (by simpa using hxy.symm)
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (y - x) ℓ).mp hsub
    have hk0 : k = 0 := by nlinarith
    rw [hk0, mul_zero] at hk; linarith
  calc #S - 1 ≤ #(S \ {(ℓ : ℤ)}) := by simpa using le_card_sdiff {(ℓ : ℤ)} S
    _ = #((S \ {(ℓ : ℤ)}).image (Int.castAddHom (ZMod ℓ))) := (card_image_of_injOn hinj).symm
    _ ≤ #(S.image (Int.castAddHom (ZMod ℓ))) := card_le_card (image_subset_image sdiff_subset)

private lemma card_restrictedSumset_ge_add_inter_nbh {A B : Finset ℤ} {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (h0A : (0 : ℤ) ∈ A) (hℓA : (ℓ : ℤ) ∈ A) (hA : A ⊆ Icc 0 (ℓ : ℤ))
    (h0B : (0 : ℤ) ∈ B) (hB : B ⊆ Icc 0 (ℓ : ℤ))
    {K s : ℕ} (hK : 1 ≤ K) {G : Finset (ℤ × ℤ)} (hreg : IsRegularRestricted A B K s G)
    (hcond : (ℓ : ℤ) ≤ (#A : ℤ) + (#B : ℤ) - 2 * (K : ℤ) - 2) :
    ℓ + #(leftNbh G 0 ∩ leftNbh G (ℓ : ℤ)) ≤ #(restrictedSumset G) := by
  have : NeZero ℓ := ⟨by omega⟩
  let f := Int.castAddHom (ZMod ℓ)
  set Am := A.image f; set Bm := B.image f; set Gm := G.image (Prod.map f f)
  have hregm := mod_gamma_isRegularRestricted h0A hℓA hA h0B hB hK hreg
  have hA_pos : 1 ≤ #A := card_pos.mpr ⟨0, h0A⟩; have hB_pos : 1 ≤ #B := card_pos.mpr ⟨0, h0B⟩
  have hAm_card : #A - 1 ≤ #Am := card_sub_one_le_card_image_zmod_rf hA
  have hBm_card : #B - 1 ≤ #Bm := card_sub_one_le_card_image_zmod_rf hB
  have hfib : ∀ xm : ZMod ℓ, ((restrictedSumset G).filter (fun w ↦ f w = xm)).Nonempty := by
    intro xm
    let W := Bm.image (fun vm ↦ xm - vm)
    have hW_card : #W = #Bm :=
      card_image_of_injective Bm (Function.Involutive.injective fun vm ↦ by abel)
    have hunion_le : #(Am ∪ W) ≤ ℓ := (card_le_univ _).trans_eq (ZMod.card ℓ)
    have hie := card_union_add_card_inter Am W
    have hinter_conv : #(Am ∩ W) ≤ Am.addConvolution Bm xm := by
      rw [← card_add_eq]
      refine card_le_card_of_injOn (fun um ↦ (um, xm - um)) ?_ fun _ _ _ _ h ↦ (Prod.mk.inj h).1
      intro um hum; simp only [W, mem_coe, mem_inter, mem_image, mem_filter, mem_product] at hum ⊢
      obtain ⟨humA, vm, hvmB, rfl⟩ := hum
      exact ⟨⟨humA, by rwa [show xm - (xm - vm) = vm by abel]⟩, by abel⟩
    have hconv : 2 * K ≤ Am.addConvolution Bm xm := (by omega : 2 * K ≤ #(Am ∩ W)).trans hinter_conv
    have hmem_Gm := (isRegularRestricted_iff.mp hregm).2.2.2 xm
      (addConvolution_pos.mp (lt_of_lt_of_le (by omega) hconv)) hconv
    obtain ⟨pm, hpm, hsum_m⟩ := mem_restrictedSumset_iff.mp hmem_Gm
    obtain ⟨⟨a, b⟩, habG, rfl⟩ := mem_image.mp hpm
    exact ⟨a + b, mem_filter.mpr
      ⟨mem_restrictedSumset_iff.mpr ⟨(a, b), habG, rfl⟩, (map_add f a b).trans hsum_m⟩⟩
  let m : ZMod ℓ → ℤ := fun xm ↦ ((restrictedSumset G).filter (fun w ↦ f w = xm)).min' (hfib xm)
  have hm_mem : ∀ xm, m xm ∈ restrictedSumset G ∧ f (m xm) = xm :=
    fun xm ↦ mem_filter.mp (min'_mem _ (hfib xm))
  have hm_inj : Function.Injective m := fun x₁ x₂ h ↦
    (hm_mem x₁).2.symm.trans ((congrArg f h).trans (hm_mem x₂).2)
  set I := leftNbh G 0 ∩ leftNbh G (ℓ : ℤ)
  let M_set := (univ : Finset (ZMod ℓ)).image m
  let J_set := I.image (fun b ↦ b + (ℓ : ℤ))
  have hfℓ : f (ℓ : ℤ) = 0 := by change ((ℓ : ℤ) : ZMod ℓ) = 0; exact_mod_cast ZMod.natCast_self ℓ
  have hMJ_sub : M_set ∪ J_set ⊆ restrictedSumset G := union_subset
    (fun w hw ↦ by obtain ⟨xm, _, rfl⟩ := mem_image.mp hw; exact (hm_mem xm).1)
    (fun w hw ↦ by
      obtain ⟨b, hbI, rfl⟩ := mem_image.mp hw
      exact mem_restrictedSumset_iff.mpr
        ⟨((ℓ : ℤ), b), mem_leftNbh_iff.mp (mem_inter.mp hbI).2, add_comm _ _⟩)
  have hMJ_disj : Disjoint M_set J_set := disjoint_left.mpr fun w hwM hwJ ↦ by
    obtain ⟨xm, _, hmx⟩ := mem_image.mp hwM; obtain ⟨b, hbI, hb_eq⟩ := mem_image.mp hwJ
    have hb0 : b ∈ restrictedSumset G :=
      mem_restrictedSumset_iff.mpr ⟨(0, b), mem_leftNbh_iff.mp (mem_inter.mp hbI).1, zero_add b⟩
    have hfb : f b = xm := by
      calc f b = f (b + (ℓ : ℤ)) := by rw [map_add, hfℓ, add_zero]
        _ = f (m xm) := by rw [hb_eq, hmx]
        _ = xm := (hm_mem xm).2
    have hle : m xm ≤ b := min'_le _ b (mem_filter.mpr ⟨hb0, hfb⟩)
    omega
  calc ℓ + #I = #M_set + #J_set := by
        rw [(card_image_of_injective _ hm_inj).trans (by rw [card_univ, ZMod.card]),
          card_image_of_injective I (add_left_injective (ℓ : ℤ))]
    _ = #(M_set ∪ J_set) := (card_union_of_disjoint hMJ_disj).symm
    _ ≤ #(restrictedSumset G) := card_le_card hMJ_sub

/-! ### Normalized case analysis for the robust asymmetric Freiman theorem -/

private lemma deg_lb_of_sdiff_le {A B : Finset ℤ} {G₀ : Finset (ℤ × ℤ)} (hG₀ : G₀ ⊆ A ×ˢ B)
    (s : ℕ) (hleft : ∀ a ∈ A, #(B \ leftNbh G₀ a) ≤ s)
    (hright : ∀ b ∈ B, #(A \ rightNbh G₀ b) ≤ s) :
    (∀ a ∈ A, (#B : ℤ) - (s : ℤ) ≤ (leftDeg G₀ a : ℤ)) ∧
      (∀ b ∈ B, (#A : ℤ) - (s : ℤ) ≤ (rightDeg G₀ b : ℤ)) :=
  ⟨fun a ha ↦ by
    have := card_sdiff_add_card_eq_card (leftNbh_subset_of_subset_product hG₀ a)
    have := hleft a ha; rw [leftDeg_def]; omega,
   fun b hb ↦ by
    have := card_sdiff_add_card_eq_card (rightNbh_subset_of_subset_product hG₀ b)
    have := hright b hb; rw [rightDeg_def]; omega⟩

private lemma saturation_card_ub {ε : ℝ} (hε₀ : 0 < ε) {u_card v_card : ℕ}
    (hM : 2 / Real.sqrt ε ≤ max (u_card : ℝ) (v_card : ℝ)) {A B : Finset ℤ}
    {G₀ G' : Finset (ℤ × ℤ)} (hmiss : (#((A ×ˢ B) \ G₀) : ℝ) ≤ ε * (u_card : ℝ) * (v_card : ℝ))
    (hmul : #(restrictedSumset G' \ restrictedSumset G₀) *
      ⌈Real.sqrt ε * max (u_card : ℝ) (v_card : ℝ)⌉₊ ≤ #((A ×ˢ B) \ G₀))
    (hpart : #(restrictedSumset G') =
      #(restrictedSumset G₀) + #(restrictedSumset G' \ restrictedSumset G₀)) :
    (#(restrictedSumset G') : ℝ) ≤
      (#(restrictedSumset G₀) : ℝ) + Real.sqrt ε * min (u_card : ℝ) (v_card : ℝ) := by
  set δ := Real.sqrt ε; set N_r := min (u_card : ℝ) (v_card : ℝ)
  set M_r := max (u_card : ℝ) (v_card : ℝ); set K := ⌈δ * M_r⌉₊
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr hε₀
  have hδ_sq : δ * δ = ε := Real.mul_self_sqrt hε₀.le
  have h2_le : 2 ≤ δ * M_r := by linarith [(div_le_iff₀ hδ_pos).mp hM]
  have hMN_prod : (u_card : ℝ) * (v_card : ℝ) = M_r * N_r := by
    rcases le_total (u_card : ℝ) (v_card : ℝ) with h | h <;>
      simp [M_r, N_r, h, mul_comm]
  set New := restrictedSumset G' \ restrictedSumset G₀
  have hmul_r : (#New : ℝ) * (K : ℝ) ≤ (#((A ×ˢ B) \ G₀) : ℝ) := by exact_mod_cast hmul
  have hNew_bound : (#New : ℝ) * (δ * M_r) ≤ (δ * N_r) * (δ * M_r) := by
    calc (#New : ℝ) * (δ * M_r)
        ≤ (#New : ℝ) * (K : ℝ) := mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg _)
      _ ≤ ε * ((u_card : ℝ) * (v_card : ℝ)) := hmul_r.trans (by linarith)
      _ = (δ * N_r) * (δ * M_r) := by rw [← hδ_sq, hMN_prod]; ring
  have hNew_le : (#New : ℝ) ≤ δ * N_r := by nlinarith only [hNew_bound, h2_le]
  have hpart_r : (#(restrictedSumset G') : ℝ) = (#(restrictedSumset G₀) : ℝ) + (#New : ℝ) := by
    exact_mod_cast hpart
  linarith only [hpart_r, hNew_le]

section NormalizedCases

private lemma basic_param_bounds {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2)
    {u_card v_card : ℕ} (hM : 2 / Real.sqrt ε ≤ max (u_card : ℝ) (v_card : ℝ)) :
    let δ := Real.sqrt ε; let M_r := max (u_card : ℝ) (v_card : ℝ)
    0 < δ ∧ δ < 3 / 4 ∧ 2 ≤ δ * M_r ∧ (⌊δ * M_r⌋₊ : ℝ) ≤ δ * M_r ∧
      2 ≤ ⌈δ * M_r⌉₊ ∧ (⌈δ * M_r⌉₊ : ℝ) < δ * M_r + 1 := by
  intro δ M_r
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr hε₀
  have hδ_sq : δ * δ = ε := Real.mul_self_sqrt hε₀.le
  have h2_le : 2 ≤ δ * M_r := by linarith [(div_le_iff₀ hδ_pos).mp hM]
  exact ⟨hδ_pos, by nlinarith only [hδ_pos, hδ_sq, hε₁], h2_le, Nat.floor_le (by linarith),
    by exact_mod_cast (h2_le.trans (Nat.le_ceil _) : (2 : ℝ) ≤ _),
    Nat.ceil_lt_add_one (by linarith)⟩

private lemma freiman_case1 {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2)
    {u_card v_card S_card L_U L_V : ℕ}
    (hM : 2 / Real.sqrt ε ≤ max (u_card : ℝ) (v_card : ℝ))
    (hr : (S_card : ℝ) - (u_card : ℝ) - (v_card : ℝ) <
      min (u_card : ℝ) (v_card : ℝ) / 2 - 13 * Real.sqrt ε * max (u_card : ℝ) (v_card : ℝ))
    (hLV_le : L_V ≤ L_U) {U'' V'' : Finset ℤ} (hgcd : intSetGcd (U'' ∪ V'') = 1)
    (hU''_hull : intConvexHull U'' = Icc 0 (L_U : ℤ))
    (hV''_hull : intConvexHull V'' = Icc 0 (L_V : ℤ))
    (hU''_lb : (1 - Real.sqrt ε) * (u_card : ℝ) ≤ (#U'' : ℝ))
    (hV''_lb : (1 - Real.sqrt ε) * (v_card : ℝ) ≤ (#V'' : ℝ))
    {Γ₁ : Finset (ℤ × ℤ)} (hΓ₁_sub : Γ₁ ⊆ U'' ×ˢ V'') (hS_le : #(restrictedSumset Γ₁) ≤ S_card)
    (hmiss : (#((U'' ×ˢ V'') \ Γ₁) : ℝ) ≤ ε * (u_card : ℝ) * (v_card : ℝ))
    (hleft_sd : ∀ u ∈ U'', (#(V'' \ leftNbh Γ₁ u) : ℝ) ≤ Real.sqrt ε * (v_card : ℝ))
    (hright_sd : ∀ v ∈ V'', (#(U'' \ rightNbh Γ₁ v) : ℝ) ≤ Real.sqrt ε * (u_card : ℝ))
    (hhole : (L_V : ℤ) + 1 - (#V'' : ℤ) < (L_U : ℤ) + 1 - (#U'' : ℤ)) :
    (L_U : ℝ) + 1 ≤
        (S_card : ℝ) - (v_card : ℝ) + 5 * Real.sqrt ε * max (u_card : ℝ) (v_card : ℝ) ∧
      (L_V : ℝ) + 1 ≤
        (S_card : ℝ) - (u_card : ℝ) + 5 * Real.sqrt ε * max (u_card : ℝ) (v_card : ℝ) := by
  set δ := Real.sqrt ε; set N_r := min (u_card : ℝ) (v_card : ℝ)
  set M_r := max (u_card : ℝ) (v_card : ℝ); set s : ℕ := ⌊δ * M_r⌋₊; set K : ℕ := ⌈δ * M_r⌉₊
  obtain ⟨hδ_pos, hδ_lt, h2_le, hs_le, hK_ge2, hK_lt⟩ := basic_param_bounds hε₀ hε₁ hM
  change 0 < δ at hδ_pos; change δ < 3 / 4 at hδ_lt; change 2 ≤ δ * M_r at h2_le
  change (s : ℝ) ≤ δ * M_r at hs_le; change 2 ≤ K at hK_ge2; change (K : ℝ) < δ * M_r + 1 at hK_lt
  have hd_u : δ * (u_card : ℝ) ≤ δ * M_r := mul_le_mul_of_nonneg_left (le_max_left _ _) hδ_pos.le
  have hd_v : δ * (v_card : ℝ) ≤ δ * M_r := mul_le_mul_of_nonneg_left (le_max_right _ _) hδ_pos.le
  have hd_N : δ * N_r ≤ δ * M_r :=
    mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (le_max_left _ _)) hδ_pos.le
  have hdegs := deg_lb_of_sdiff_le hΓ₁_sub s
    (fun u hu ↦ Nat.le_floor ((hleft_sd u hu).trans hd_v))
    (fun v hv ↦ Nat.le_floor ((hright_sd v hv).trans hd_u))
  obtain ⟨_, hreg', hmul', hpart'⟩ := popular_saturation hΓ₁_sub K hdegs.1 hdegs.2
  set Γ' := Γ₁ ∪ (U'' ×ˢ V'').filter (fun p ↦ K ≤ U''.addConvolution V'' (p.1 + p.2))
  have hS'_ub : (#(restrictedSumset Γ') : ℝ) ≤ (S_card : ℝ) + δ * N_r :=
    (saturation_card_ub hε₀ hM hmiss hmul' hpart').trans (add_le_add_left (Nat.cast_le.mpr hS_le) _)
  have halm := prop_almost1 hLV_le hgcd hU''_hull hV''_hull hK_ge2 hreg'
  change ((L_U : ℤ) ≤ (#U'' : ℤ) + (#V'' : ℤ) - 2 * (K : ℤ) - 2 →
      (L_U : ℝ) + (#V'' : ℝ) - 2 * (s : ℝ) ≤ (#(restrictedSumset Γ') : ℝ)) ∧
    ((#U'' : ℤ) + (#V'' : ℤ) - 2 * (K : ℤ) - 2 < (L_U : ℤ) →
      (#U'' : ℝ) + (#V'' : ℝ) + min (#U'' : ℝ) (#V'' : ℝ) / 2 -
        4 * (s : ℝ) - 2 * (K : ℝ) - 2 ≤ (#(restrictedSumset Γ') : ℝ)) at halm
  have hU_lin : (u_card : ℝ) - δ * M_r ≤ (#U'' : ℝ) := by linarith only [hU''_lb, hd_u]
  have hV_lin : (v_card : ℝ) - δ * M_r ≤ (#V'' : ℝ) := by linarith only [hV''_lb, hd_v]
  by_cases hcond : (L_U : ℤ) ≤ (#U'' : ℤ) + (#V'' : ℤ) - 2 * (K : ℤ) - 2
  · have hb1 := halm.1 hcond
    have hhole_r : (L_V : ℝ) + 1 ≤ (L_U : ℝ) + (#V'' : ℝ) - (#U'' : ℝ) := by
      exact_mod_cast (show (L_V : ℤ) + 1 ≤ (L_U : ℤ) + (#V'' : ℤ) - (#U'' : ℤ) by omega)
    exact ⟨by linarith only [hb1, hS'_ub, hV_lin, hs_le, h2_le, hd_N],
      by linarith only [hb1, hhole_r, hS'_ub, hU_lin, hs_le, h2_le, hd_N]⟩
  · exfalso
    have hb2 := halm.2 (lt_of_not_ge hcond)
    have hmin_lb : N_r - δ * M_r ≤ min (#U'' : ℝ) (#V'' : ℝ) :=
      le_min (by linarith only [hU_lin, min_le_left (u_card : ℝ) (v_card : ℝ)])
        (by linarith only [hV_lin, min_le_right (u_card : ℝ) (v_card : ℝ)])
    linarith only [hb2, hS'_ub, hr, hU_lin, hV_lin, hmin_lb, hs_le, hK_lt, h2_le, hd_N]

private lemma freiman_case2a {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2)
    {u_card v_card S_card L_U L_V : ℕ}
    (hM : 2 / Real.sqrt ε ≤ max (u_card : ℝ) (v_card : ℝ))
    (hr : (S_card : ℝ) - (u_card : ℝ) - (v_card : ℝ) <
      min (u_card : ℝ) (v_card : ℝ) / 2 - 13 * Real.sqrt ε * max (u_card : ℝ) (v_card : ℝ))
    {U'' V'' : Finset ℤ} (hgcd : intSetGcd (U'' ∪ V'') = 1)
    (hU''_hull : intConvexHull U'' = Icc 0 (L_U : ℤ))
    (hV''_hull : intConvexHull V'' = Icc 0 (L_V : ℤ))
    (hU''_lb : (1 - Real.sqrt ε) * (u_card : ℝ) ≤ (#U'' : ℝ))
    (hV''_lb : (1 - Real.sqrt ε) * (v_card : ℝ) ≤ (#V'' : ℝ))
    {Γ₁ : Finset (ℤ × ℤ)} (hΓ₁_sub : Γ₁ ⊆ U'' ×ˢ V'') (hS_le : #(restrictedSumset Γ₁) ≤ S_card)
    (hleft_sd : ∀ u ∈ U'', (#(V'' \ leftNbh Γ₁ u) : ℝ) ≤ Real.sqrt ε * (v_card : ℝ))
    (hright_sd : ∀ v ∈ V'', (#(U'' \ rightNbh Γ₁ v) : ℝ) ≤ Real.sqrt ε * (u_card : ℝ))
    (hd' : 2 ≤ intSetGcd (U''.filter (fun u ↦ u ≤ (L_V : ℤ)) ∪ V'')) : False := by
  set δ := Real.sqrt ε; set N_r := min (u_card : ℝ) (v_card : ℝ)
  set M_r := max (u_card : ℝ) (v_card : ℝ)
  set U₁'' := U''.filter (fun u ↦ u ≤ (L_V : ℤ)); set d' := intSetGcd (U₁'' ∪ V'')
  obtain ⟨h0U, _, hU_sub⟩ := (intConvexHull_eq_Icc_iff (Nat.cast_nonneg L_U)).mp hU''_hull
  obtain ⟨_, hLV_V, hV_sub⟩ := (intConvexHull_eq_Icc_iff (Nat.cast_nonneg L_V)).mp hV''_hull
  let E₁ := U''.filter (fun u ↦ ¬ ((d' : ℤ) ∣ u))
  have hE₁_ne : E₁.Nonempty := by
    by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
    have hdvd_one : d' ∣ 1 := by
      rw [← hgcd, intSetGcd_def]
      refine Finset.dvd_gcd fun x hx ↦ Int.natCast_dvd.mp ?_
      rcases mem_union.mp hx with hxU | hxV
      · by_contra hndvd; exact notMem_empty x (hemp ▸ mem_filter.mpr ⟨hxU, hndvd⟩)
      · exact intSetGcd_dvd (mem_union_right U₁'' hxV)
    have := Nat.le_of_dvd Nat.one_pos hdvd_one; omega
  set u_star := E₁.min' hE₁_ne
  have hustar_mem : u_star ∈ E₁ := min'_mem E₁ hE₁_ne
  have hustar_U : u_star ∈ U'' := (mem_filter.mp hustar_mem).1
  have hustar_ndvd : ¬ ((d' : ℤ) ∣ u_star) := (mem_filter.mp hustar_mem).2
  have hustar_gt : (L_V : ℤ) < u_star := lt_of_not_ge fun hle ↦
    hustar_ndvd (intSetGcd_dvd (mem_union_left V'' (mem_filter.mpr ⟨hustar_U, hle⟩)))
  set S_A := leftNbh Γ₁ 0 \ {(L_V : ℤ)}
  set S_B := (rightNbh Γ₁ (L_V : ℤ) \ ({0, u_star} : Finset ℤ)).image (fun u ↦ u + (L_V : ℤ))
  set S_C := (leftNbh Γ₁ u_star).image (fun v ↦ u_star + v)
  have hSA_sub : S_A ⊆ restrictedSumset Γ₁ := fun v hv ↦
    mem_restrictedSumset_iff.mpr ⟨(0, v), mem_leftNbh_iff.mp (mem_sdiff.mp hv).1, zero_add v⟩
  have hSB_sub : S_B ⊆ restrictedSumset Γ₁ := fun x hx ↦ by
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    exact mem_restrictedSumset_iff.mpr
      ⟨(u, (L_V : ℤ)), mem_rightNbh_iff.mp (mem_sdiff.mp hu).1, rfl⟩
  have hSC_sub : S_C ⊆ restrictedSumset Γ₁ := fun x hx ↦ by
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
    exact mem_restrictedSumset_iff.mpr ⟨(u_star, v), mem_leftNbh_iff.mp hv, rfl⟩
  have hSA_lt : ∀ x ∈ S_A, x < (L_V : ℤ) := fun x hx ↦ by
    obtain ⟨hx_nbh, hx_ne⟩ := mem_sdiff.mp hx
    exact lt_of_le_of_ne
      (mem_Icc.mp (hV_sub (leftNbh_subset_of_subset_product hΓ₁_sub 0 hx_nbh))).2
      (mem_singleton.not.mp hx_ne)
  have hSB_gt : ∀ x ∈ S_B, (L_V : ℤ) < x := fun x hx ↦ by
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx; obtain ⟨hu_nbh, hu_not⟩ := mem_sdiff.mp hu
    have hu0 : u ≠ 0 := fun h ↦ hu_not (by simp [h])
    have := (mem_Icc.mp (hU_sub (rightNbh_subset_of_subset_product hΓ₁_sub _ hu_nbh))).1; omega
  have hSC_gt : ∀ x ∈ S_C, (L_V : ℤ) < x := fun x hx ↦ by
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
    have := (mem_Icc.mp (hV_sub (leftNbh_subset_of_subset_product hΓ₁_sub _ hv))).1; omega
  have hdisj_AB : Disjoint S_A S_B :=
    disjoint_left.mpr fun x hxA hxB ↦ (lt_irrefl x) ((hSA_lt x hxA).trans (hSB_gt x hxB))
  have hdisj_AB_C : Disjoint (S_A ∪ S_B) S_C := disjoint_left.mpr fun x hxAB hxC ↦ by
    rcases mem_union.mp hxAB with hxA | hxB
    · exact (lt_irrefl x) ((hSA_lt x hxA).trans (hSC_gt x hxC))
    · obtain ⟨u, hu, rfl⟩ := mem_image.mp hxB; obtain ⟨hu_nbh, hu_not⟩ := mem_sdiff.mp hu
      have huU : u ∈ U'' := rightNbh_subset_of_subset_product hΓ₁_sub _ hu_nbh
      have hu_ne_star : u ≠ u_star := fun h ↦ hu_not (by simp [h])
      obtain ⟨v, hv_nbh, heq⟩ := mem_image.mp hxC
      have hvV : v ∈ V'' := leftNbh_subset_of_subset_product hΓ₁_sub _ hv_nbh
      by_cases hdvd_u : (d' : ℤ) ∣ u
      · have hdvd_LV : (d' : ℤ) ∣ (L_V : ℤ) := intSetGcd_dvd (mem_union_right U₁'' hLV_V)
        have hdvd_v : (d' : ℤ) ∣ v := intSetGcd_dvd (mem_union_right U₁'' hvV)
        exact hustar_ndvd ((show u_star = u + (L_V : ℤ) - v by omega) ▸
          dvd_sub (dvd_add hdvd_u hdvd_LV) hdvd_v)
      · have hlt_u := lt_of_le_of_ne (min'_le E₁ u (mem_filter.mpr ⟨huU, hdvd_u⟩)) hu_ne_star.symm
        have hv_le := (mem_Icc.mp (hV_sub hvV)).2; omega
  have hsum3_r : (#S_A : ℝ) + (#S_B : ℝ) + (#S_C : ℝ) ≤ (S_card : ℝ) := by
    have hnat : #S_A + #S_B + #S_C ≤ S_card := by
      rw [← card_union_of_disjoint hdisj_AB, ← card_union_of_disjoint hdisj_AB_C]
      exact (card_le_card (union_subset (union_subset hSA_sub hSB_sub) hSC_sub)).trans hS_le
    exact_mod_cast hnat
  have hSA_card : (#V'' : ℝ) ≤ (#S_A : ℝ) + (#(V'' \ leftNbh Γ₁ 0) : ℝ) + 1 := by
    have hp := card_sdiff_add_card_eq_card (leftNbh_subset_of_subset_product hΓ₁_sub 0)
    have hpA : #(leftNbh Γ₁ 0 ∩ {(L_V : ℤ)}) + #S_A = #(leftNbh Γ₁ 0) :=
      card_inter_add_card_sdiff (leftNbh Γ₁ 0) {(L_V : ℤ)}
    have hc1 : #(leftNbh Γ₁ 0 ∩ {(L_V : ℤ)}) ≤ 1 :=
      (card_le_card inter_subset_right).trans (by simp)
    exact_mod_cast (show #V'' ≤ #S_A + #(V'' \ leftNbh Γ₁ 0) + 1 by omega)
  have hSB_card : (#U'' : ℝ) ≤ (#S_B : ℝ) + (#(U'' \ rightNbh Γ₁ (L_V : ℤ)) : ℝ) + 2 := by
    have hp := card_sdiff_add_card_eq_card (rightNbh_subset_of_subset_product hΓ₁_sub (L_V : ℤ))
    have hpB := card_inter_add_card_sdiff (rightNbh Γ₁ (L_V : ℤ)) ({0, u_star} : Finset ℤ)
    have hc2 : #(rightNbh Γ₁ (L_V : ℤ) ∩ ({0, u_star} : Finset ℤ)) ≤ 2 :=
      (card_le_card inter_subset_right).trans ((card_insert_le _ _).trans (by simp))
    have himg : #S_B = #(rightNbh Γ₁ (L_V : ℤ) \ {0, u_star}) :=
      card_image_of_injective _ (add_left_injective (L_V : ℤ))
    exact_mod_cast (show #U'' ≤ #S_B + #(U'' \ rightNbh Γ₁ (L_V : ℤ)) + 2 by omega)
  have hSC_card : (#V'' : ℝ) ≤ (#S_C : ℝ) + (#(V'' \ leftNbh Γ₁ u_star) : ℝ) := by
    have hp := card_sdiff_add_card_eq_card (leftNbh_subset_of_subset_product hΓ₁_sub u_star)
    have himg : #S_C = #(leftNbh Γ₁ u_star) :=
      card_image_of_injective _ (add_right_injective u_star)
    exact_mod_cast (show #V'' ≤ #S_C + #(V'' \ leftNbh Γ₁ u_star) by omega)
  obtain ⟨hδ_pos, _, h2_le, _, _, _⟩ := basic_param_bounds hε₀ hε₁ hM
  change 0 < δ at hδ_pos; change 2 ≤ δ * M_r at h2_le
  have hd_u : δ * (u_card : ℝ) ≤ δ * M_r := mul_le_mul_of_nonneg_left (le_max_left _ _) hδ_pos.le
  have hd_v : δ * (v_card : ℝ) ≤ δ * M_r := mul_le_mul_of_nonneg_left (le_max_right _ _) hδ_pos.le
  have hU_lin : (u_card : ℝ) - δ * M_r ≤ (#U'' : ℝ) := by linarith only [hU''_lb, hd_u]
  have hV_lin : (v_card : ℝ) - δ * M_r ≤ (#V'' : ℝ) := by linarith only [hV''_lb, hd_v]
  have hN_le_v : N_r ≤ (v_card : ℝ) := min_le_right _ _
  have hN_nn : (0 : ℝ) ≤ N_r := le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  linarith only [hr, hsum3_r, hSA_card, hSB_card, hSC_card, hleft_sd 0 h0U,
    hright_sd (L_V : ℤ) hLV_V, hleft_sd u_star hustar_U, hU_lin, hV_lin, h2_le, hd_u, hd_v,
    hN_le_v, hN_nn]

private lemma split_at_cutoff {U'' V'' : Finset ℤ} {L_U L_V S_card : ℕ}
    (hU_sub : U'' ⊆ Icc 0 (L_U : ℤ)) (hV_sub : V'' ⊆ Icc 0 (L_V : ℤ))
    (hLV_V : (L_V : ℤ) ∈ V'') {Γ₁ : Finset (ℤ × ℤ)} (hΓ₁_sub : Γ₁ ⊆ U'' ×ˢ V'')
    (hS_le : #(restrictedSumset Γ₁) ≤ S_card) :
    let U₁'' := U''.filter (fun u ↦ u ≤ (L_V : ℤ))
    let U₂'' := U''.filter (fun u ↦ ¬ (u ≤ (L_V : ℤ)))
    let Γ₁' := Γ₁ ∩ (U₁'' ×ˢ V'')
    #U₁'' + #U₂'' = #U'' ∧ #U₂'' ≤ L_U - L_V ∧
      #(restrictedSumset Γ₁') + #U₂'' ≤ S_card + #(U₂'' \ rightNbh Γ₁ (L_V : ℤ)) ∧
      (∀ u ∈ U₁'', leftNbh Γ₁' u = leftNbh Γ₁ u) ∧
      (∀ v ∈ V'', U₁'' \ rightNbh Γ₁' v = U₁'' \ rightNbh Γ₁ v) ∧
      #(U₁'' \ rightNbh Γ₁' (L_V : ℤ)) + #(U₂'' \ rightNbh Γ₁ (L_V : ℤ)) =
        #(U'' \ rightNbh Γ₁ (L_V : ℤ)) := by
  intro U₁'' U₂'' Γ₁'
  have hU₁_sub : U₁'' ⊆ Icc 0 (L_V : ℤ) := fun u hu ↦
    mem_Icc.mpr ⟨(mem_Icc.mp (hU_sub (mem_filter.mp hu).1)).1, (mem_filter.mp hu).2⟩
  have hU₂_le : #U₂'' ≤ L_U - L_V := by
    have hsub_Ioc : U₂'' ⊆ Ioc (L_V : ℤ) (L_U : ℤ) := fun u hu ↦
      mem_Ioc.mpr ⟨lt_of_not_ge (mem_filter.mp hu).2, (mem_Icc.mp (hU_sub (mem_filter.mp hu).1)).2⟩
    exact (card_le_card hsub_Ioc).trans (by rw [Int.card_Ioc]; omega)
  let T₂ := (U₂'' ∩ rightNbh Γ₁ (L_V : ℤ)).image (fun u ↦ u + (L_V : ℤ))
  have hsplit : #(restrictedSumset Γ₁') + #T₂ ≤ S_card := by
    have hsub2 : T₂ ⊆ restrictedSumset Γ₁ := fun x hx ↦ by
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
      exact mem_restrictedSumset_iff.mpr
        ⟨(u, (L_V : ℤ)), mem_rightNbh_iff.mp (mem_inter.mp hu).2, rfl⟩
    have hdisj : Disjoint (restrictedSumset Γ₁') T₂ := disjoint_left.mpr fun x hx1 hx2 ↦ by
      obtain ⟨⟨u₁, v₁⟩, hp1, rfl⟩ := mem_restrictedSumset_iff.mp hx1
      obtain ⟨hu₁, hv₁⟩ := mem_product.mp (inter_subset_right hp1)
      have hu₁_le := (mem_Icc.mp (hU₁_sub hu₁)).2; have hv₁_le := (mem_Icc.mp (hV_sub hv₁)).2
      obtain ⟨u₂, hu₂, heq⟩ := mem_image.mp hx2
      have hu₂_gt : (L_V : ℤ) < u₂ := lt_of_not_ge (mem_filter.mp (mem_inter.mp hu₂).1).2; omega
    rw [← card_union_of_disjoint hdisj]
    exact (card_le_card (union_subset (restrictedSumset_mono inter_subset_left) hsub2)).trans hS_le
  have hT₂_card : #T₂ + #(U₂'' \ rightNbh Γ₁ (L_V : ℤ)) = #U₂'' := by
    rw [card_image_of_injective _ (add_left_injective (L_V : ℤ))]
    exact card_inter_add_card_sdiff U₂'' (rightNbh Γ₁ (L_V : ℤ))
  have hnbh_l : ∀ u ∈ U₁'', leftNbh Γ₁' u = leftNbh Γ₁ u := fun u hu ↦ by
    ext v; simp only [Γ₁', mem_leftNbh_iff, mem_inter, mem_product]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hu, (mem_product.mp (hΓ₁_sub h)).2⟩⟩
  have hnbh_r : ∀ v ∈ V'', U₁'' \ rightNbh Γ₁' v = U₁'' \ rightNbh Γ₁ v := fun v hv ↦ by
    ext u; simp only [Γ₁', mem_sdiff, mem_rightNbh_iff, mem_inter, mem_product]
    exact ⟨fun ⟨hu₁, hn⟩ ↦ ⟨hu₁, fun h ↦ hn ⟨h, hu₁, hv⟩⟩, fun ⟨hu₁, hn⟩ ↦ ⟨hu₁, fun h ↦ hn h.1⟩⟩
  have hshared : #(U₁'' \ rightNbh Γ₁' (L_V : ℤ)) + #(U₂'' \ rightNbh Γ₁ (L_V : ℤ)) =
      #(U'' \ rightNbh Γ₁ (L_V : ℤ)) := by
    rw [hnbh_r (L_V : ℤ) hLV_V, ← card_union_of_disjoint]
    · congr 1; ext u; simp only [U₁'', U₂'', mem_union, mem_sdiff, mem_filter]; tauto
    · exact disjoint_left.mpr fun u h1 h2 ↦
        (mem_filter.mp (mem_sdiff.mp h2).1).2 (mem_filter.mp (mem_sdiff.mp h1).1).2
  exact ⟨card_filter_add_card_filter_not _, hU₂_le, by omega, hnbh_l, hnbh_r, hshared⟩

private lemma freiman_case2b {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2)
    {u_card v_card S_card L_U L_V : ℕ} (hLV_pos : 1 ≤ L_V) (hLV_le : L_V ≤ L_U)
    (hM : 2 / Real.sqrt ε ≤ max (u_card : ℝ) (v_card : ℝ))
    (hr : (S_card : ℝ) - (u_card : ℝ) - (v_card : ℝ) <
      min (u_card : ℝ) (v_card : ℝ) / 2 - 13 * Real.sqrt ε * max (u_card : ℝ) (v_card : ℝ))
    {U'' V'' : Finset ℤ} (hU''_hull : intConvexHull U'' = Icc 0 (L_U : ℤ))
    (hV''_hull : intConvexHull V'' = Icc 0 (L_V : ℤ))
    (hU''_lb : (1 - Real.sqrt ε) * (u_card : ℝ) ≤ (#U'' : ℝ))
    (hV''_lb : (1 - Real.sqrt ε) * (v_card : ℝ) ≤ (#V'' : ℝ))
    {Γ₁ : Finset (ℤ × ℤ)} (hΓ₁_sub : Γ₁ ⊆ U'' ×ˢ V'') (hS_le : #(restrictedSumset Γ₁) ≤ S_card)
    (hmiss : (#((U'' ×ˢ V'') \ Γ₁) : ℝ) ≤ ε * (u_card : ℝ) * (v_card : ℝ))
    (hleft_sd : ∀ u ∈ U'', (#(V'' \ leftNbh Γ₁ u) : ℝ) ≤ Real.sqrt ε * (v_card : ℝ))
    (hright_sd : ∀ v ∈ V'', (#(U'' \ rightNbh Γ₁ v) : ℝ) ≤ Real.sqrt ε * (u_card : ℝ))
    (hhole : (L_U : ℤ) + 1 - (#U'' : ℤ) ≤ (L_V : ℤ) + 1 - (#V'' : ℤ))
    (hd' : intSetGcd (U''.filter (fun u ↦ u ≤ (L_V : ℤ)) ∪ V'') = 1) :
    (L_U : ℝ) + 1 ≤
        (S_card : ℝ) - (v_card : ℝ) + 5 * Real.sqrt ε * max (u_card : ℝ) (v_card : ℝ) ∧
      (L_V : ℝ) + 1 ≤
        (S_card : ℝ) - (u_card : ℝ) + 5 * Real.sqrt ε * max (u_card : ℝ) (v_card : ℝ) := by
  set δ := Real.sqrt ε; set N_r := min (u_card : ℝ) (v_card : ℝ)
  set M_r := max (u_card : ℝ) (v_card : ℝ); set s : ℕ := ⌊δ * M_r⌋₊; set K : ℕ := ⌈δ * M_r⌉₊
  set U₁'' := U''.filter (fun u ↦ u ≤ (L_V : ℤ))
  set U₂'' := U''.filter (fun u ↦ ¬ (u ≤ (L_V : ℤ)))
  set Γ₁' := Γ₁ ∩ (U₁'' ×ˢ V'')
  obtain ⟨h0U, _, hU_sub⟩ := (intConvexHull_eq_Icc_iff (Nat.cast_nonneg L_U)).mp hU''_hull
  obtain ⟨h0V, hLV_V, hV_sub⟩ := (intConvexHull_eq_Icc_iff (Nat.cast_nonneg L_V)).mp hV''_hull
  obtain ⟨hpart_U, hU₂_le, hsplit_sum, hnbh_left_eq, hnbh_right_sd_eq, hshared_LV⟩ :=
    split_at_cutoff hU_sub hV_sub hLV_V hΓ₁_sub hS_le
  change #U₁'' + #U₂'' = #U'' at hpart_U; change #U₂'' ≤ L_U - L_V at hU₂_le
  have hV_le_U₁ : #V'' ≤ #U₁'' := by omega
  have h0U₁ : (0 : ℤ) ∈ U₁'' := mem_filter.mpr ⟨h0U, Nat.cast_nonneg L_V⟩
  have hU₁_ne : U₁''.Nonempty := ⟨0, h0U₁⟩
  have hU₁_sub : U₁'' ⊆ Icc 0 (L_V : ℤ) := fun u hu ↦
    mem_Icc.mpr ⟨(mem_Icc.mp (hU_sub (mem_filter.mp hu).1)).1, (mem_filter.mp hu).2⟩
  let L_U1 : ℕ := (U₁''.max' hU₁_ne).toNat
  have hLU1_cast : (L_U1 : ℤ) = U₁''.max' hU₁_ne := Int.toNat_of_nonneg (le_max' U₁'' 0 h0U₁)
  have hLU1_le : L_U1 ≤ L_V := by
    have := (mem_Icc.mp (hU₁_sub (max'_mem U₁'' hU₁_ne))).2; omega
  have hU₁_hull : intConvexHull U₁'' = Icc 0 (L_U1 : ℤ) :=
    (intConvexHull_eq_Icc_iff (Nat.cast_nonneg L_U1)).mpr ⟨h0U₁,
      hLU1_cast ▸ max'_mem U₁'' hU₁_ne, fun u hu ↦
        mem_Icc.mpr ⟨(mem_Icc.mp (hU₁_sub hu)).1, hLU1_cast.symm ▸ le_max' U₁'' u hu⟩⟩
  have hsd0_U₁ : (#(U₁'' \ rightNbh Γ₁' 0) : ℝ) ≤ δ * (u_card : ℝ) := by
    rw [hnbh_right_sd_eq 0 h0V]
    exact (Nat.cast_le.mpr (card_le_card (sdiff_subset_sdiff (filter_subset _ _) Subset.rfl))).trans
      (hright_sd 0 h0V)
  have hmiss' : (#((U₁'' ×ˢ V'') \ Γ₁') : ℝ) ≤ ε * (u_card : ℝ) * (v_card : ℝ) :=
    (Nat.cast_le.mpr (card_le_card fun p hp ↦ mem_sdiff.mpr
      ⟨product_subset_product_left (filter_subset _ _) (mem_sdiff.mp hp).1,
        fun h ↦ (mem_sdiff.mp hp).2 (mem_inter.mpr ⟨h, (mem_sdiff.mp hp).1⟩)⟩)).trans hmiss
  obtain ⟨hδ_pos, _, h2_le, hs_le, hK_ge2, hK_lt⟩ := basic_param_bounds hε₀ hε₁ hM
  change 0 < δ at hδ_pos; change 2 ≤ δ * M_r at h2_le
  change (s : ℝ) ≤ δ * M_r at hs_le; change 2 ≤ K at hK_ge2; change (K : ℝ) < δ * M_r + 1 at hK_lt
  have hd_u : δ * (u_card : ℝ) ≤ δ * M_r := mul_le_mul_of_nonneg_left (le_max_left _ _) hδ_pos.le
  have hd_v : δ * (v_card : ℝ) ≤ δ * M_r := mul_le_mul_of_nonneg_left (le_max_right _ _) hδ_pos.le
  have hd_N : δ * N_r ≤ δ * M_r :=
    mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (le_max_left _ _)) hδ_pos.le
  have hU_lin : (u_card : ℝ) - δ * M_r ≤ (#U'' : ℝ) := by linarith only [hU''_lb, hd_u]
  have hV_lin : (v_card : ℝ) - δ * M_r ≤ (#V'' : ℝ) := by linarith only [hV''_lb, hd_v]
  have hdegs' := deg_lb_of_sdiff_le (inter_subset_right : Γ₁' ⊆ U₁'' ×ˢ V'') s
    (fun u hu ↦ by
      rw [hnbh_left_eq u hu]
      exact Nat.le_floor ((hleft_sd u (filter_subset _ _ hu)).trans hd_v))
    (fun v hv ↦ by
      rw [hnbh_right_sd_eq v hv]
      exact Nat.le_floor (((Nat.cast_le.mpr (card_le_card
        (sdiff_subset_sdiff (filter_subset _ _) Subset.rfl))).trans (hright_sd v hv)).trans hd_u))
  obtain ⟨hsub'', hreg'', hmul'', hpart''⟩ :=
    popular_saturation (G₀ := Γ₁') inter_subset_right K hdegs'.1 hdegs'.2
  set Γ'' := Γ₁' ∪ (U₁'' ×ˢ V'').filter (fun p ↦ K ≤ U₁''.addConvolution V'' (p.1 + p.2))
  change #(restrictedSumset Γ'') =
    #(restrictedSumset Γ₁') + #(restrictedSumset Γ'' \ restrictedSumset Γ₁') at hpart''
  have hS''_ub : (#(restrictedSumset Γ'') : ℝ) ≤ (#(restrictedSumset Γ₁') : ℝ) + δ * N_r :=
    saturation_card_ub hε₀ hM hmiss' hmul'' hpart''
  have hgcd_sw : intSetGcd (V'' ∪ U₁'') = 1 := by rw [union_comm]; exact hd'
  have hreg_sw : IsRegularRestricted V'' U₁'' K s (Γ''.image Prod.swap) :=
    isRegularRestricted_swap hreg''
  by_cases hcond : (L_V : ℤ) ≤ (#V'' : ℤ) + (#U₁'' : ℤ) - 2 * (K : ℤ) - 2
  · have hsharp := card_restrictedSumset_ge_add_inter_nbh hLV_pos h0V hLV_V hV_sub h0U₁ hU₁_sub
      (by omega) hreg_sw hcond
    rw [restrictedSumset_swap, show leftNbh (Γ''.image Prod.swap) 0 = rightNbh Γ'' 0 by
        ext; simp [mem_leftNbh_iff, mem_rightNbh_iff],
      show leftNbh (Γ''.image Prod.swap) (L_V : ℤ) = rightNbh Γ'' (L_V : ℤ) by
        ext; simp [mem_leftNbh_iff, mem_rightNbh_iff]] at hsharp
    set I := rightNbh Γ'' 0 ∩ rightNbh Γ'' (L_V : ℤ)
    have hI_sub : I ⊆ U₁'' := inter_subset_left.trans
      (rightNbh_subset_of_subset_product (isRegularRestricted_iff.mp hreg'').1 0)
    have hsdiff_I : #(U₁'' \ I) ≤ #(U₁'' \ rightNbh Γ₁' 0) + #(U₁'' \ rightNbh Γ₁' (L_V : ℤ)) := by
      refine (card_le_card fun u hu ↦ ?_).trans (card_union_le _ _)
      obtain ⟨hu₁, hnotI⟩ := mem_sdiff.mp hu
      by_cases h0 : u ∈ rightNbh Γ₁' 0
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hu₁, fun hLV ↦ hnotI (mem_inter.mpr
          ⟨mem_rightNbh_iff.mpr (hsub'' (mem_rightNbh_iff.mp h0)),
           mem_rightNbh_iff.mpr (hsub'' (mem_rightNbh_iff.mp hLV))⟩)⟩)
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hu₁, h0⟩)
    have hpI := card_sdiff_add_card_eq_card hI_sub
    have hcomb_nat : L_V + #U'' ≤ S_card + #(restrictedSumset Γ'' \ restrictedSumset Γ₁') +
        #(U₁'' \ rightNbh Γ₁' 0) + #(U'' \ rightNbh Γ₁ (L_V : ℤ)) := by
      change #(restrictedSumset Γ₁') + #U₂'' ≤
        S_card + #(U₂'' \ rightNbh Γ₁ (L_V : ℤ)) at hsplit_sum
      change #(U₁'' \ rightNbh Γ₁' (L_V : ℤ)) + #(U₂'' \ rightNbh Γ₁ (L_V : ℤ)) =
        #(U'' \ rightNbh Γ₁ (L_V : ℤ)) at hshared_LV
      omega
    have hcomb_r : (L_V : ℝ) + (#U'' : ℝ) ≤ (S_card : ℝ) + δ * N_r + 2 * δ * (u_card : ℝ) := by
      have h1 : (L_V : ℝ) + (#U'' : ℝ) ≤ (S_card : ℝ) +
          (#(restrictedSumset Γ'' \ restrictedSumset Γ₁') : ℝ) +
          (#(U₁'' \ rightNbh Γ₁' 0) : ℝ) + (#(U'' \ rightNbh Γ₁ (L_V : ℤ)) : ℝ) := by
        exact_mod_cast hcomb_nat
      have hpart''_r : (#(restrictedSumset Γ'') : ℝ) =
          (#(restrictedSumset Γ₁') : ℝ) + (#(restrictedSumset Γ'' \ restrictedSumset Γ₁') : ℝ) := by
        exact_mod_cast hpart''
      linarith only [h1, hpart''_r, hS''_ub, hsd0_U₁, hright_sd (L_V : ℤ) hLV_V]
    have hhole_r : (L_U : ℝ) + 1 - (#U'' : ℝ) ≤ (L_V : ℝ) + 1 - (#V'' : ℝ) := by
      exact_mod_cast hhole
    exact ⟨by linarith only [hcomb_r, hhole_r, hV_lin, h2_le, hd_u, hd_N],
      by linarith only [hcomb_r, hU_lin, h2_le, hd_u, hd_N]⟩
  · exfalso
    have hb2 := (prop_almost1 hLU1_le hgcd_sw hV''_hull hU₁_hull hK_ge2 hreg_sw).2
      (lt_of_not_ge hcond)
    change (#V'' : ℝ) + (#U₁'' : ℝ) + min (#V'' : ℝ) (#U₁'' : ℝ) / 2 -
        4 * (s : ℝ) - 2 * (K : ℝ) - 2 ≤ (#(restrictedSumset (Γ''.image Prod.swap)) : ℝ) at hb2
    rw [restrictedSumset_swap, min_eq_left (Nat.cast_le.mpr hV_le_U₁)] at hb2
    have hsd2_le : (#(U₂'' \ rightNbh Γ₁ (L_V : ℤ)) : ℝ) ≤ δ * (u_card : ℝ) :=
      (Nat.cast_le.mpr (card_le_card (sdiff_subset_sdiff (filter_subset _ _) Subset.rfl))).trans
        (hright_sd (L_V : ℤ) hLV_V)
    have h3 : (#(restrictedSumset Γ₁') : ℝ) + (#U₂'' : ℝ) ≤
        (S_card : ℝ) + (#(U₂'' \ rightNbh Γ₁ (L_V : ℤ)) : ℝ) := by exact_mod_cast hsplit_sum
    have h5 : (#U₁'' : ℝ) + (#U₂'' : ℝ) = (#U'' : ℝ) := by exact_mod_cast hpart_U
    linarith only [hb2, hS''_ub, hsd2_le, h3, h5, hr, hU_lin, hV_lin, hs_le, hK_lt,
      h2_le, hd_u, hd_N, min_le_right (u_card : ℝ) (v_card : ℝ)]

private lemma normalized_freiman_le {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2)
    {u_card v_card S_card L_U L_V : ℕ} (hLV_pos : 1 ≤ L_V) (hLV_le : L_V ≤ L_U)
    (hM : 2 / Real.sqrt ε ≤ max (u_card : ℝ) (v_card : ℝ))
    (hr : (S_card : ℝ) - (u_card : ℝ) - (v_card : ℝ) <
      min (u_card : ℝ) (v_card : ℝ) / 2 - 13 * Real.sqrt ε * max (u_card : ℝ) (v_card : ℝ))
    {U'' V'' : Finset ℤ} (hgcd : intSetGcd (U'' ∪ V'') = 1)
    (hU''_hull : intConvexHull U'' = Icc 0 (L_U : ℤ))
    (hV''_hull : intConvexHull V'' = Icc 0 (L_V : ℤ))
    (hU''_lb : (1 - Real.sqrt ε) * (u_card : ℝ) ≤ (#U'' : ℝ))
    (hV''_lb : (1 - Real.sqrt ε) * (v_card : ℝ) ≤ (#V'' : ℝ))
    {Γ₁ : Finset (ℤ × ℤ)} (hΓ₁_sub : Γ₁ ⊆ U'' ×ˢ V'') (hS_le : #(restrictedSumset Γ₁) ≤ S_card)
    (hmiss : (#((U'' ×ˢ V'') \ Γ₁) : ℝ) ≤ ε * (u_card : ℝ) * (v_card : ℝ))
    (hleft_sd : ∀ u ∈ U'', (#(V'' \ leftNbh Γ₁ u) : ℝ) ≤ Real.sqrt ε * (v_card : ℝ))
    (hright_sd : ∀ v ∈ V'', (#(U'' \ rightNbh Γ₁ v) : ℝ) ≤ Real.sqrt ε * (u_card : ℝ)) :
    (L_U : ℝ) + 1 ≤
        (S_card : ℝ) - (v_card : ℝ) + 5 * Real.sqrt ε * max (u_card : ℝ) (v_card : ℝ) ∧
      (L_V : ℝ) + 1 ≤
        (S_card : ℝ) - (u_card : ℝ) + 5 * Real.sqrt ε * max (u_card : ℝ) (v_card : ℝ) := by
  by_cases hhole : (L_V : ℤ) + 1 - (#V'' : ℤ) < (L_U : ℤ) + 1 - (#U'' : ℤ)
  · exact freiman_case1 hε₀ hε₁ hM hr hLV_le hgcd hU''_hull hV''_hull hU''_lb hV''_lb
      hΓ₁_sub hS_le hmiss hleft_sd hright_sd hhole
  · push Not at hhole
    set d' := intSetGcd (U''.filter (fun u ↦ u ≤ (L_V : ℤ)) ∪ V'')
    have hd'_pos : 1 ≤ d' := by
      obtain ⟨_, hLV_V, _⟩ := (intConvexHull_eq_Icc_iff (Nat.cast_nonneg L_V)).mp hV''_hull
      have hdvd : ((d' : ℕ) : ℤ) ∣ (L_V : ℤ) := intSetGcd_dvd (mem_union_right _ hLV_V)
      by_contra h0; rw [(by omega : d' = 0), Nat.cast_zero, zero_dvd_iff] at hdvd; omega
    by_cases hd'2 : 2 ≤ d'
    · exact False.elim (freiman_case2a hε₀ hε₁ hM hr hgcd hU''_hull hV''_hull hU''_lb hV''_lb
        hΓ₁_sub hS_le hleft_sd hright_sd hd'2)
    · exact freiman_case2b hε₀ hε₁ hLV_pos hLV_le hM hr hU''_hull hV''_hull hU''_lb hV''_lb
        hΓ₁_sub hS_le hmiss hleft_sd hright_sd hhole (by omega)

private lemma normalized_freiman {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2)
    {u_card v_card S_card L_U L_V : ℕ} (hLU_pos : 1 ≤ L_U) (hLV_pos : 1 ≤ L_V)
    (hM : 2 / Real.sqrt ε ≤ max (u_card : ℝ) (v_card : ℝ))
    (hr : (S_card : ℝ) - (u_card : ℝ) - (v_card : ℝ) <
      min (u_card : ℝ) (v_card : ℝ) / 2 - 13 * Real.sqrt ε * max (u_card : ℝ) (v_card : ℝ))
    {U'' V'' : Finset ℤ} (hgcd : intSetGcd (U'' ∪ V'') = 1)
    (hU''_hull : intConvexHull U'' = Icc 0 (L_U : ℤ))
    (hV''_hull : intConvexHull V'' = Icc 0 (L_V : ℤ))
    (hU''_lb : (1 - Real.sqrt ε) * (u_card : ℝ) ≤ (#U'' : ℝ))
    (hV''_lb : (1 - Real.sqrt ε) * (v_card : ℝ) ≤ (#V'' : ℝ))
    {Γ₁ : Finset (ℤ × ℤ)} (hΓ₁_sub : Γ₁ ⊆ U'' ×ˢ V'') (hS_le : #(restrictedSumset Γ₁) ≤ S_card)
    (hmiss : (#((U'' ×ˢ V'') \ Γ₁) : ℝ) ≤ ε * (u_card : ℝ) * (v_card : ℝ))
    (hleft_sd : ∀ u ∈ U'', (#(V'' \ leftNbh Γ₁ u) : ℝ) ≤ Real.sqrt ε * (v_card : ℝ))
    (hright_sd : ∀ v ∈ V'', (#(U'' \ rightNbh Γ₁ v) : ℝ) ≤ Real.sqrt ε * (u_card : ℝ)) :
    (L_U : ℝ) + 1 ≤
        (S_card : ℝ) - (v_card : ℝ) + 5 * Real.sqrt ε * max (u_card : ℝ) (v_card : ℝ) ∧
      (L_V : ℝ) + 1 ≤
        (S_card : ℝ) - (u_card : ℝ) + 5 * Real.sqrt ε * max (u_card : ℝ) (v_card : ℝ) := by
  rcases le_total L_V L_U with hle | hle
  · exact normalized_freiman_le hε₀ hε₁ hLV_pos hle hM hr hgcd hU''_hull hV''_hull
      hU''_lb hV''_lb hΓ₁_sub hS_le hmiss hleft_sd hright_sd
  · set Γ_sw := Γ₁.image Prod.swap
    have hsub_sw : Γ_sw ⊆ V'' ×ˢ U'' := fun p hp ↦ by
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
      exact mem_product.mpr ⟨(mem_product.mp (hΓ₁_sub hq)).2, (mem_product.mp (hΓ₁_sub hq)).1⟩
    have hmiss_sw : (#((V'' ×ˢ U'') \ Γ_sw) : ℝ) ≤ ε * (v_card : ℝ) * (u_card : ℝ) := by
      have hcard_eq : #((V'' ×ˢ U'') \ Γ_sw) = #((U'' ×ˢ V'') \ Γ₁) := by
        refine card_bij (fun p _ ↦ p.swap) ?_ (fun _ _ _ _ h ↦ Prod.swap_injective h) ?_
        · intro ⟨v, u⟩ hp; obtain ⟨hvu, hnot⟩ := mem_sdiff.mp hp
          exact mem_sdiff.mpr ⟨mem_product.mpr ⟨(mem_product.mp hvu).2, (mem_product.mp hvu).1⟩,
            fun hmem ↦ hnot (mem_image.mpr ⟨(u, v), hmem, rfl⟩)⟩
        · intro ⟨u, v⟩ hp; obtain ⟨huv, hnot⟩ := mem_sdiff.mp hp
          refine ⟨(v, u), mem_sdiff.mpr ⟨mem_product.mpr
            ⟨(mem_product.mp huv).2, (mem_product.mp huv).1⟩, fun hmem ↦ ?_⟩, rfl⟩
          obtain ⟨⟨a, b⟩, hab, heq⟩ := mem_image.mp hmem
          exact hnot ((Prod.mk.inj heq).2 ▸ (Prod.mk.inj heq).1 ▸ hab)
      rw [hcard_eq]; linarith only [hmiss]
    obtain ⟨hb_V, hb_U⟩ := normalized_freiman_le (S_card := S_card) hε₀ hε₁ hLU_pos hle
      (by rwa [max_comm]) (by rw [min_comm, max_comm]; linarith only [hr])
      (by rwa [union_comm]) hV''_hull hU''_hull hV''_lb hU''_lb hsub_sw
      (by rwa [restrictedSumset_swap]) hmiss_sw
      (fun v hv ↦ by
        rw [show leftNbh Γ_sw v = rightNbh Γ₁ v by ext; simp [Γ_sw, mem_leftNbh_iff]]
        exact hright_sd v hv)
      (fun u hu ↦ by
        rw [show rightNbh Γ_sw u = leftNbh Γ₁ u by ext; simp [Γ_sw, mem_rightNbh_iff]]
        exact hleft_sd u hu)
    rw [max_comm] at hb_V hb_U; exact ⟨hb_U, hb_V⟩

end NormalizedCases

/-! ### High-degree trimming, affine rescaling, and proof of the robust Freiman theorem -/

private lemma high_deg_filter_card {δ : ℝ} (hδ_pos : 0 < δ) {A B : Finset ℤ}
    (hB_pos : 0 < #B) {Γ : Finset (ℤ × ℤ)} (hΓ_sub : Γ ⊆ A ×ˢ B)
    (hΓ_card : (1 - δ * δ) * (#A : ℝ) * (#B : ℝ) ≤ (#Γ : ℝ)) :
    (1 - δ) * (#A : ℝ) ≤
      (#(A.filter (fun a ↦ (1 - δ) * (#B : ℝ) ≤ (leftDeg Γ a : ℝ))) : ℝ) := by
  set A' := A.filter (fun a ↦ (1 - δ) * (#B : ℝ) ≤ (leftDeg Γ a : ℝ))
  have hB_r : (0 : ℝ) < (#B : ℝ) := Nat.cast_pos.mpr hB_pos
  have hsum : (#Γ : ℝ) = ∑ a ∈ A, (leftDeg Γ a : ℝ) := by
    exact_mod_cast (sum_leftDeg_eq_card hΓ_sub).symm
  have hA'_sub : A' ⊆ A := filter_subset _ A
  have hpart : (#(A \ A') : ℝ) + (#A' : ℝ) = (#A : ℝ) := by
    exact_mod_cast card_sdiff_add_card_eq_card hA'_sub
  have hub1 : ∑ a ∈ A', (leftDeg Γ a : ℝ) ≤ (#A' : ℝ) * (#B : ℝ) := by
    calc ∑ a ∈ A', (leftDeg Γ a : ℝ)
        ≤ ∑ _ ∈ A', (#B : ℝ) := sum_le_sum fun a _ ↦ Nat.cast_le.mpr
            (by rw [leftDeg_def]; exact card_le_card (leftNbh_subset_of_subset_product hΓ_sub a))
      _ = (#A' : ℝ) * (#B : ℝ) := by rw [sum_const, nsmul_eq_mul]
  have hub2 : ∑ a ∈ A \ A', (leftDeg Γ a : ℝ) ≤ (#(A \ A') : ℝ) * ((1 - δ) * (#B : ℝ)) := by
    calc ∑ a ∈ A \ A', (leftDeg Γ a : ℝ)
        ≤ ∑ _ ∈ A \ A', (1 - δ) * (#B : ℝ) := sum_le_sum fun a ha ↦ le_of_not_gt fun hlt ↦
            (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨(mem_sdiff.mp ha).1, hlt.le⟩)
      _ = (#(A \ A') : ℝ) * ((1 - δ) * (#B : ℝ)) := by rw [sum_const, nsmul_eq_mul]
  have hΓ_ub : (#Γ : ℝ) ≤ ((1 - δ) * (#A : ℝ) + δ * (#A' : ℝ)) * (#B : ℝ) := by
    calc (#Γ : ℝ) = (∑ a ∈ A', (leftDeg Γ a : ℝ)) + ∑ a ∈ A \ A', (leftDeg Γ a : ℝ) := by
          rw [hsum, ← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset hA'_sub]
      _ ≤ (#A' : ℝ) * (#B : ℝ) + (#(A \ A') : ℝ) * ((1 - δ) * (#B : ℝ)) := add_le_add hub1 hub2
      _ = ((1 - δ) * ((#(A \ A') : ℝ) + (#A' : ℝ)) + δ * (#A' : ℝ)) * (#B : ℝ) := by ring
      _ = ((1 - δ) * (#A : ℝ) + δ * (#A' : ℝ)) * (#B : ℝ) := by rw [hpart]
  have hcancel : (1 - δ * δ) * (#A : ℝ) ≤ (1 - δ) * (#A : ℝ) + δ * (#A' : ℝ) := by
    nlinarith only [hΓ_card, hΓ_ub, hB_r]
  nlinarith only [hcancel, hδ_pos]

private lemma trim_high_degree {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2)
    {U V : Finset ℤ} (hN : 3 ≤ min #U #V) (hM : 2 / Real.sqrt ε ≤ max (#U : ℝ) (#V : ℝ))
    {Γ : Finset (ℤ × ℤ)} (hΓ_sub : Γ ⊆ U ×ˢ V)
    (hΓ_card : (1 - ε) * (#U : ℝ) * (#V : ℝ) ≤ (#Γ : ℝ))
    (hr : (#(restrictedSumset Γ) : ℝ) - (#U : ℝ) - (#V : ℝ) <
      min (#U : ℝ) (#V : ℝ) / 2 - 13 * Real.sqrt ε * max (#U : ℝ) (#V : ℝ)) :
    let δ := Real.sqrt ε
    let U' := U.filter (fun u ↦ (1 - δ) * (#V : ℝ) ≤ (leftDeg Γ u : ℝ))
    let V' := V.filter (fun v ↦ (1 - δ) * (#U : ℝ) ≤ (rightDeg Γ v : ℝ))
    (1 - δ) * (#U : ℝ) ≤ (#U' : ℝ) ∧ (1 - δ) * (#V : ℝ) ≤ (#V' : ℝ) ∧
      2 ≤ #U' ∧ 2 ≤ #V' := by
  intro δ U' V'
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr hε₀
  have hδ_sq : δ * δ = ε := Real.mul_self_sqrt hε₀.le
  have hδ_lt : δ < 3 / 4 := by nlinarith only [hδ_pos, hδ_sq, hε₁]
  have hU_ge3 : 3 ≤ #U := hN.trans (min_le_left _ _)
  have hV_ge3 : 3 ≤ #V := hN.trans (min_le_right _ _)
  have hU'_lb := high_deg_filter_card hδ_pos (by omega) hΓ_sub (hδ_sq.symm ▸ hΓ_card)
  have hV'_lb : (1 - δ) * (#V : ℝ) ≤ (#V' : ℝ) := by
    let Γ_sw := Γ.image Prod.swap
    have hsw_sub : Γ_sw ⊆ V ×ˢ U := fun p hp ↦ by
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
      exact mem_product.mpr ⟨(mem_product.mp (hΓ_sub hq)).2, (mem_product.mp (hΓ_sub hq)).1⟩
    have hsw_deg : ∀ v : ℤ, leftDeg Γ_sw v = rightDeg Γ v := fun v ↦ by
      rw [leftDeg_def, rightDeg_def]; congr 1; ext; simp [Γ_sw, mem_leftNbh_iff]
    rw [show V' = V.filter (fun v ↦ (1 - δ) * (#U : ℝ) ≤ (leftDeg Γ_sw v : ℝ)) by
      ext; simp [V', hsw_deg]]
    exact high_deg_filter_card hδ_pos (by omega) hsw_sub
      (by rw [card_image_of_injective Γ Prod.swap_injective, hδ_sq]; linarith only [hΓ_card])
  have hU_r_pos : (0 : ℝ) < (#U : ℝ) := Nat.cast_pos.mpr (by omega)
  have hV_r_pos : (0 : ℝ) < (#V : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨u₀, hu₀⟩ : U'.Nonempty := card_pos.mp
    (by exact_mod_cast (show (0 : ℝ) < (#U' : ℝ) by nlinarith only [hU'_lb, hδ_lt, hU_r_pos]))
  obtain ⟨v₀, hv₀⟩ : V'.Nonempty := card_pos.mp
    (by exact_mod_cast (show (0 : ℝ) < (#V' : ℝ) by nlinarith only [hV'_lb, hδ_lt, hV_r_pos]))
  have hS_ge_V : (1 - δ) * (#V : ℝ) ≤ (#(restrictedSumset Γ) : ℝ) :=
    (mem_filter.mp hu₀).2.trans (Nat.cast_le.mpr (by
      rw [leftDeg_def, ← card_image_of_injective _ (add_right_injective u₀)]
      refine card_le_card fun x hx ↦ ?_
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
      exact mem_restrictedSumset_iff.mpr ⟨(u₀, v), mem_leftNbh_iff.mp hv, rfl⟩))
  have hS_ge_U : (1 - δ) * (#U : ℝ) ≤ (#(restrictedSumset Γ) : ℝ) :=
    (mem_filter.mp hv₀).2.trans (Nat.cast_le.mpr (by
      rw [rightDeg_def, ← card_image_of_injective _ (add_left_injective v₀)]
      refine card_le_card fun x hx ↦ ?_
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
      exact mem_restrictedSumset_iff.mpr ⟨(u, v₀), mem_rightNbh_iff.mp hu, rfl⟩))
  have hS_ge_M : (1 - δ) * max (#U : ℝ) (#V : ℝ) ≤ (#(restrictedSumset Γ) : ℝ) := by
    rcases le_total (#U : ℝ) (#V : ℝ) with h | h
    · rw [max_eq_right h]; exact hS_ge_V
    · rw [max_eq_left h]; exact hS_ge_U
  have h2_le : 2 ≤ δ * max (#U : ℝ) (#V : ℝ) := by linarith [(div_le_iff₀ hδ_pos).mp hM]
  have hN_gt16 : 16 < min (#U : ℝ) (#V : ℝ) := by
    nlinarith only [hr, hS_ge_M, min_add_max (#U : ℝ) (#V : ℝ), h2_le]
  exact ⟨hU'_lb, hV'_lb,
    by exact_mod_cast (show (2 : ℝ) ≤ (#U' : ℝ) by
      nlinarith only [hU'_lb, hδ_lt, hN_gt16, min_le_left (#U : ℝ) (#V : ℝ)]),
    by exact_mod_cast (show (2 : ℝ) ≤ (#V' : ℝ) by
      nlinarith only [hV'_lb, hδ_lt, hN_gt16, min_le_right (#U : ℝ) (#V : ℝ)])⟩

private lemma affine_rescale_finset {X : Finset ℤ} (hX2 : 2 ≤ #X) (hX_ne : X.Nonempty)
    {d : ℤ} (hd_pos : 0 < d) (hd_dvd : ∀ x ∈ X, d ∣ (x - X.min' hX_ne)) :
    let x_min := X.min' hX_ne; let x_max := X.max' hX_ne
    let φ : ℤ → ℤ := fun x ↦ (x - x_min) / d; let L : ℕ := (φ x_max).toNat
    (∀ x ∈ X, φ x * d = x - x_min) ∧ 1 ≤ L ∧ (L : ℤ) = φ x_max ∧
      intConvexHull (X.image φ) = Icc 0 (L : ℤ) ∧ #(X.image φ) = #X ∧
      X ⊆ intArithProg x_min d (L + 1) := by
  intro x_min x_max φ L
  have hspan : x_min < x_max := lt_of_le_of_ne (min'_le X _ (max'_mem X hX_ne)) fun heq ↦ by
    have hc1 := card_le_card (fun x hx ↦ mem_singleton.mpr
      (le_antisymm (heq ▸ le_max' X x hx) (min'_le X x hx)) : X ⊆ {x_min})
    rw [card_singleton] at hc1; omega
  have hφ_mul : ∀ x ∈ X, φ x * d = x - x_min := fun x hx ↦ Int.ediv_mul_cancel (hd_dvd x hx)
  have hφ_inj : Set.InjOn φ (X : Set ℤ) := fun x₁ hx₁ x₂ hx₂ heq ↦ by
    have h1 := hφ_mul x₁ hx₁; have h2 := hφ_mul x₂ hx₂; rw [heq] at h1; linarith only [h1, h2]
  have hL_pos_z : 1 ≤ φ x_max := by
    have hm := hφ_mul x_max (max'_mem X hX_ne); nlinarith only [hm, hspan, hd_pos]
  have hL_cast : (L : ℤ) = φ x_max := Int.toNat_of_nonneg (by omega)
  have hhull : intConvexHull (X.image φ) = Icc 0 (L : ℤ) := by
    rw [intConvexHull_eq_Icc_iff (Nat.cast_nonneg L)]
    refine ⟨(show φ x_min = 0 by simp [φ]) ▸ mem_image_of_mem φ (min'_mem X hX_ne),
      hL_cast ▸ mem_image_of_mem φ (max'_mem X hX_ne), fun z hz ↦ ?_⟩
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    have hm1 := hφ_mul x hx; have hm2 := hφ_mul x_max (max'_mem X hX_ne)
    have hlo := min'_le X x hx; have hhi := le_max' X x hx
    exact mem_Icc.mpr ⟨by nlinarith only [hm1, hlo, hd_pos],
      by rw [hL_cast]; nlinarith only [hm1, hm2, hhi, hd_pos]⟩
  have hsub_ap : X ⊆ intArithProg x_min d (L + 1) := fun x hx ↦ by
    obtain ⟨h0_le, hle_L⟩ := mem_Icc.mp
      ((intConvexHull_eq_Icc_iff (Nat.cast_nonneg L)).mp hhull |>.2.2 (mem_image_of_mem φ hx))
    exact mem_intArithProg_iff.mpr
      ⟨(φ x).toNat, by omega, by rw [Int.toNat_of_nonneg h0_le, hφ_mul x hx]; ring⟩
  exact ⟨hφ_mul, by omega, hL_cast, hhull, card_image_of_injOn hφ_inj, hsub_ap⟩

/-- Asymmetric robust Freiman structural theorem for restricted sumsets in `ℤ`: for `0 < ε < 1/2`,
finite sets `U, V ⊆ ℤ` with `min(|U|, |V|) ≥ 3` and `max(|U|, |V|) ≥ 2 / √ε`, and a pair set
`Γ ⊆ U ×ˢ V` of size `|Γ| ≥ (1 - ε)|U||V|`, if
`|U +_Γ V| - |U| - |V| < min(|U|, |V|)/2 - 13 √ε max(|U|, |V|)`, then there exist a positive
common difference `d > 0` and proper arithmetic progressions `P, Q` of difference `d` satisfying
`|P| ≤ |U| + r + 5 √ε M`, `|Q| ≤ |V| + r + 5 √ε M`, `|P ∩ U| ≥ (1 - √ε)|U|`, and
`|Q ∩ V| ≥ (1 - √ε)|V|`, where `r = |U +_Γ V| - |U| - |V|` and `M = max(|U|, |V|)`. -/
theorem prop_freiman3k4robust {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2)
    {U V : Finset ℤ} (hN : 3 ≤ min #U #V)
    (hM : 2 / Real.sqrt ε ≤ (max #U #V : ℝ))
    {Γ : Finset (ℤ × ℤ)} (hΓ_sub : Γ ⊆ U ×ˢ V)
    (hΓ_card : (1 - ε) * (#U : ℝ) * (#V : ℝ) ≤ (#Γ : ℝ))
    (hr : (#(restrictedSumset Γ) : ℝ) - (#U : ℝ) - (#V : ℝ) <
      (min #U #V : ℝ) / 2 - 13 * Real.sqrt ε * (max #U #V : ℝ)) :
    ∃ (d : ℤ) (P Q : Finset ℤ),
      IsIntArithProg d P ∧ IsIntArithProg d Q ∧
      (#P : ℝ) ≤ (#U : ℝ) + ((#(restrictedSumset Γ) : ℝ) - (#U : ℝ) - (#V : ℝ)) +
        5 * Real.sqrt ε * (max #U #V : ℝ) ∧
      (#Q : ℝ) ≤ (#V : ℝ) + ((#(restrictedSumset Γ) : ℝ) - (#U : ℝ) - (#V : ℝ)) +
        5 * Real.sqrt ε * (max #U #V : ℝ) ∧
      (1 - Real.sqrt ε) * (#U : ℝ) ≤ (#(P ∩ U) : ℝ) ∧
      (1 - Real.sqrt ε) * (#V : ℝ) ≤ (#(Q ∩ V) : ℝ) := by
  set δ := Real.sqrt ε
  set U' := U.filter (fun u ↦ (1 - δ) * (#V : ℝ) ≤ (leftDeg Γ u : ℝ))
  set V' := V.filter (fun v ↦ (1 - δ) * (#U : ℝ) ≤ (rightDeg Γ v : ℝ))
  obtain ⟨hU'_lb, hV'_lb, hU'_ge2, hV'_ge2⟩ :=
    trim_high_degree hε₀ hε₁ hN hM hΓ_sub hΓ_card hr
  change 2 ≤ #U' at hU'_ge2; change 2 ≤ #V' at hV'_ge2
  have hU'_ne : U'.Nonempty := card_pos.mp (by omega)
  have hV'_ne : V'.Nonempty := card_pos.mp (by omega)
  set u_min := U'.min' hU'_ne; set u_max := U'.max' hU'_ne
  set v_min := V'.min' hV'_ne; set v_max := V'.max' hV'_ne
  let U_sh := U'.image (fun u ↦ u - u_min); let V_sh := V'.image (fun v ↦ v - v_min)
  let d_nat := intSetGcd (U_sh ∪ V_sh); let d : ℤ := (d_nat : ℤ)
  have hd_dvd_U : ∀ u ∈ U', d ∣ (u - u_min) := fun u hu ↦
    intSetGcd_dvd (mem_union_left V_sh (mem_image_of_mem _ hu))
  have hd_dvd_V : ∀ v ∈ V', d ∣ (v - v_min) := fun v hv ↦
    intSetGcd_dvd (mem_union_right U_sh (mem_image_of_mem _ hv))
  have hd_pos : 0 < d := by
    have hu_span : u_min < u_max := lt_of_le_of_ne (min'_le U' _ (max'_mem U' hU'_ne)) fun heq ↦ by
      have hc1 := card_le_card (fun x hx ↦ mem_singleton.mpr
        (le_antisymm (heq ▸ le_max' U' x hx) (min'_le U' x hx)) : U' ⊆ {u_min})
      rw [card_singleton] at hc1; omega
    have hdvd := hd_dvd_U u_max (max'_mem U' hU'_ne)
    have hne0 : d ≠ 0 := fun h0 ↦ by rw [h0, zero_dvd_iff] at hdvd; omega
    omega
  let φU : ℤ → ℤ := fun u ↦ (u - u_min) / d; let φV : ℤ → ℤ := fun v ↦ (v - v_min) / d
  let L_U : ℕ := (φU u_max).toNat; let L_V : ℕ := (φV v_max).toNat
  obtain ⟨hφU_mul, hLU_pos, hLU_cast, hU''_hull, hU''_card, hU'_ap⟩ :=
    affine_rescale_finset hU'_ge2 hU'_ne hd_pos hd_dvd_U
  obtain ⟨hφV_mul, hLV_pos, _, hV''_hull, hV''_card, hV'_ap⟩ :=
    affine_rescale_finset hV'_ge2 hV'_ne hd_pos hd_dvd_V
  change 1 ≤ L_U at hLU_pos; change 1 ≤ L_V at hLV_pos
  set U'' := U'.image φU; set V'' := V'.image φV
  have hgcd : intSetGcd (U'' ∪ V'') = 1 := by
    set g := intSetGcd (U'' ∪ V'')
    have hg_pos : 1 ≤ g := by
      have hdvd : ((g : ℕ) : ℤ) ∣ (L_U : ℤ) := intSetGcd_dvd
        (mem_union_left V'' (hLU_cast ▸ mem_image_of_mem φU (max'_mem U' hU'_ne)))
      by_contra h0; rw [(by omega : g = 0), Nat.cast_zero, zero_dvd_iff] at hdvd; omega
    have hgd_dvd : g * d_nat ∣ d_nat := by
      change g * d_nat ∣ intSetGcd (U_sh ∪ V_sh); rw [intSetGcd_def]
      refine Finset.dvd_gcd fun z hz ↦ ?_
      rw [← Int.natCast_dvd]; push_cast
      rcases mem_union.mp hz with hzU | hzV
      · obtain ⟨u, hu, rfl⟩ := mem_image.mp hzU; rw [← hφU_mul u hu]
        exact mul_dvd_mul_right (intSetGcd_dvd (mem_union_left V'' (mem_image_of_mem φU hu))) d
      · obtain ⟨v, hv, rfl⟩ := mem_image.mp hzV; rw [← hφV_mul v hv]
        exact mul_dvd_mul_right (intSetGcd_dvd (mem_union_right U'' (mem_image_of_mem φV hv))) d
    have hd_nat_pos : 1 ≤ d_nat := by omega
    exact le_antisymm (Nat.le_of_mul_le_mul_right
      ((one_mul d_nat).symm ▸ Nat.le_of_dvd hd_nat_pos hgd_dvd) hd_nat_pos) hg_pos
  set Γ₀ := Γ ∩ (U' ×ˢ V'); set Γ₁ := Γ₀.image (Prod.map φU φV)
  have hΓ₁_sub : Γ₁ ⊆ U'' ×ˢ V'' := fun p hp ↦ by
    obtain ⟨⟨u, v⟩, hq, rfl⟩ := mem_image.mp hp
    obtain ⟨hu, hv⟩ := mem_product.mp (mem_inter.mp hq).2
    exact mem_product.mpr ⟨mem_image_of_mem φU hu, mem_image_of_mem φV hv⟩
  have hS_le : #(restrictedSumset Γ₁) ≤ #(restrictedSumset Γ) := by
    have hinj_sum : Set.InjOn (fun c ↦ (c - u_min - v_min) / d) (restrictedSumset Γ₀ : Set ℤ) := by
      intro c₁ hc₁ c₂ hc₂ heq
      obtain ⟨⟨u₁, v₁⟩, hp₁, rfl⟩ := mem_restrictedSumset_iff.mp hc₁
      obtain ⟨⟨u₂, v₂⟩, hp₂, rfl⟩ := mem_restrictedSumset_iff.mp hc₂
      obtain ⟨hu₁, hv₁⟩ := mem_product.mp (mem_inter.mp hp₁).2
      obtain ⟨hu₂, hv₂⟩ := mem_product.mp (mem_inter.mp hp₂).2
      have hm1 := Int.ediv_mul_cancel (show d ∣ u₁ + v₁ - u_min - v_min by
        rw [show u₁ + v₁ - u_min - v_min = (u₁ - u_min) + (v₁ - v_min) by ring]
        exact dvd_add (hd_dvd_U u₁ hu₁) (hd_dvd_V v₁ hv₁))
      have hm2 := Int.ediv_mul_cancel (show d ∣ u₂ + v₂ - u_min - v_min by
        rw [show u₂ + v₂ - u_min - v_min = (u₂ - u_min) + (v₂ - v_min) by ring]
        exact dvd_add (hd_dvd_U u₂ hu₂) (hd_dvd_V v₂ hv₂))
      dsimp only at heq; rw [heq] at hm1; linarith only [hm1, hm2]
    have himg_sum : restrictedSumset Γ₁ ⊆
        (restrictedSumset Γ₀).image (fun c ↦ (c - u_min - v_min) / d) := fun z hz ↦ by
      obtain ⟨p, hp, rfl⟩ := mem_restrictedSumset_iff.mp hz
      obtain ⟨⟨u, v⟩, hq, rfl⟩ := mem_image.mp hp
      obtain ⟨hu, hv⟩ := mem_product.mp (mem_inter.mp hq).2
      refine mem_image.mpr ⟨u + v, mem_restrictedSumset_iff.mpr ⟨(u, v), hq, rfl⟩, ?_⟩
      have hsum_eq : u + v - u_min - v_min = (φU u + φV v) * d := by
        calc u + v - u_min - v_min = (u - u_min) + (v - v_min) := by ring
          _ = (φU u + φV v) * d := by rw [← hφU_mul u hu, ← hφV_mul v hv]; ring
      rw [hsum_eq, Int.mul_ediv_cancel _ hd_pos.ne']; rfl
    exact (card_le_card himg_sum).trans ((card_image_of_injOn hinj_sum).trans_le
      (card_le_card (restrictedSumset_mono inter_subset_left)))
  have hmiss : (#((U'' ×ˢ V'') \ Γ₁) : ℝ) ≤ ε * (#U : ℝ) * (#V : ℝ) := by
    have hsub_img : (U'' ×ˢ V'') \ Γ₁ ⊆ ((U' ×ˢ V') \ Γ₀).image (Prod.map φU φV) := by
      rintro ⟨p₁, p₂⟩ hp; obtain ⟨hp_prod, hp_not⟩ := mem_sdiff.mp hp
      obtain ⟨u, hu, rfl⟩ := mem_image.mp (mem_product.mp hp_prod).1
      obtain ⟨v, hv, rfl⟩ := mem_image.mp (mem_product.mp hp_prod).2
      exact mem_image.mpr ⟨(u, v), mem_sdiff.mpr ⟨mem_product.mpr ⟨hu, hv⟩,
        fun h ↦ hp_not (mem_image_of_mem (Prod.map φU φV) h)⟩, rfl⟩
    have hc_le : #((U'' ×ˢ V'') \ Γ₁) ≤ #((U ×ˢ V) \ Γ) :=
      (card_le_card hsub_img).trans (card_image_le.trans (card_le_card fun p hp ↦
        mem_sdiff.mpr ⟨product_subset_product (filter_subset _ _) (filter_subset _ _)
          (mem_sdiff.mp hp).1,
          fun h ↦ (mem_sdiff.mp hp).2 (mem_inter.mpr ⟨h, (mem_sdiff.mp hp).1⟩)⟩))
    have hp_UV := card_sdiff_add_card_eq_card hΓ_sub; rw [card_product] at hp_UV
    have hp_r : (#((U ×ˢ V) \ Γ) : ℝ) + (#Γ : ℝ) = (#U : ℝ) * (#V : ℝ) := by exact_mod_cast hp_UV
    linarith only [hp_r, (Nat.cast_le.mpr hc_le : (#((U'' ×ˢ V'') \ Γ₁) : ℝ) ≤ _), hΓ_card]
  have hleft_sd : ∀ u' ∈ U'', (#(V'' \ leftNbh Γ₁ u') : ℝ) ≤ δ * (#V : ℝ) := fun u' hu' ↦ by
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hu'
    have hc : #(V'' \ leftNbh Γ₁ (φU u)) ≤ #(V \ leftNbh Γ u) :=
      (card_le_card fun v' hv' ↦ by
        obtain ⟨hv'V'', hv'_not⟩ := mem_sdiff.mp hv'; obtain ⟨v, hv, rfl⟩ := mem_image.mp hv'V''
        exact mem_image_of_mem φV (mem_sdiff.mpr ⟨filter_subset _ V hv, fun hv_nbh ↦ hv'_not
          (mem_leftNbh_iff.mpr (mem_image_of_mem (Prod.map φU φV)
            (mem_inter.mpr ⟨mem_leftNbh_iff.mp hv_nbh, mem_product.mpr ⟨hu, hv⟩⟩)))⟩)).trans
        card_image_le
    have hp := card_sdiff_add_card_eq_card (leftNbh_subset_of_subset_product hΓ_sub u)
    have hdeg := (mem_filter.mp hu).2; rw [leftDeg_def] at hdeg
    have hp_r : (#(V \ leftNbh Γ u) : ℝ) + (#(leftNbh Γ u) : ℝ) = (#V : ℝ) := by exact_mod_cast hp
    linarith only [hp_r, (Nat.cast_le.mpr hc : (#(V'' \ leftNbh Γ₁ (φU u)) : ℝ) ≤ _), hdeg]
  have hright_sd : ∀ v' ∈ V'', (#(U'' \ rightNbh Γ₁ v') : ℝ) ≤ δ * (#U : ℝ) := fun v' hv' ↦ by
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hv'
    have hc : #(U'' \ rightNbh Γ₁ (φV v)) ≤ #(U \ rightNbh Γ v) :=
      (card_le_card fun u' hu' ↦ by
        obtain ⟨hu'U'', hu'_not⟩ := mem_sdiff.mp hu'; obtain ⟨u, hu, rfl⟩ := mem_image.mp hu'U''
        exact mem_image_of_mem φU (mem_sdiff.mpr ⟨filter_subset _ U hu, fun hu_nbh ↦ hu'_not
          (mem_rightNbh_iff.mpr (mem_image_of_mem (Prod.map φU φV)
            (mem_inter.mpr ⟨mem_rightNbh_iff.mp hu_nbh, mem_product.mpr ⟨hu, hv⟩⟩)))⟩)).trans
        card_image_le
    have hp := card_sdiff_add_card_eq_card (rightNbh_subset_of_subset_product hΓ_sub v)
    have hdeg := (mem_filter.mp hv).2; rw [rightDeg_def] at hdeg
    have hp_r : (#(U \ rightNbh Γ v) : ℝ) + (#(rightNbh Γ v) : ℝ) = (#U : ℝ) := by exact_mod_cast hp
    linarith only [hp_r, (Nat.cast_le.mpr hc : (#(U'' \ rightNbh Γ₁ (φV v)) : ℝ) ≤ _), hdeg]
  obtain ⟨hb_U, hb_V⟩ := normalized_freiman hε₀ hε₁ hLU_pos hLV_pos hM hr hgcd
    hU''_hull hV''_hull (hU''_card.symm ▸ hU'_lb) (hV''_card.symm ▸ hV'_lb)
    hΓ₁_sub hS_le hmiss hleft_sd hright_sd
  let P := intArithProg u_min d (L_U + 1); let Q := intArithProg v_min d (L_V + 1)
  have hP_card : (#P : ℝ) = (L_U : ℝ) + 1 := by
    exact_mod_cast card_intArithProg (a := u_min) hd_pos.ne' (L_U + 1)
  have hQ_card : (#Q : ℝ) = (L_V : ℝ) + 1 := by
    exact_mod_cast card_intArithProg (a := v_min) hd_pos.ne' (L_V + 1)
  refine ⟨d, P, Q, isIntArithProg_intArithProg hd_pos u_min (L_U + 1),
    isIntArithProg_intArithProg hd_pos v_min (L_V + 1),
    by linarith only [hP_card, hb_U], by linarith only [hQ_card, hb_V],
    hU'_lb.trans (Nat.cast_le.mpr (card_le_card (subset_inter hU'_ap (filter_subset _ U)))),
    hV'_lb.trans (Nat.cast_le.mpr (card_le_card (subset_inter hV'_ap (filter_subset _ V))))⟩

/-! ### Relative stability corollary and size-threshold counterexample -/

private lemma relative_stability_sumset_lt {α₁ α₂ ε η : ℝ} (hε₀ : 0 < ε) (hη_pos : 0 < η)
    (hα_sum : α₁ + α₂ = 1) (hα_le : α₁ ≤ α₂) (h16η_le : 16 * η ≤ α₁)
    (hη_le : η ≤ 1 / 32) (hε_le_η : 32 * ε ≤ η) {A₁ A₂ B : Finset ℤ} (hB_pos : 0 < (#B : ℝ))
    (hA₁_lb : (α₁ - ε - 2 * η) * (#B : ℝ) ≤ (#A₁ : ℝ))
    (hA₂_lb : (α₂ - ε - 2 * η) * (#B : ℝ) ≤ (#A₂ : ℝ)) :
    (#B : ℝ) < (#A₁ : ℝ) + (#A₂ : ℝ) + min (#A₁ : ℝ) (#A₂ : ℝ) / 2 -
      13 * ε * max (#A₁ : ℝ) (#A₂ : ℝ) := by
  have hpoly : ∀ x : ℝ, 16 * η ≤ x →
      1 < (3 / 2) * (x - ε - 2 * η) + (1 - 13 * ε) * (1 - x - ε - 2 * η) := fun x hx_lo ↦ by
    rw [show (3 / 2) * (x - ε - 2 * η) + (1 - 13 * ε) * (1 - x - ε - 2 * η) =
      1 + (1 / 2) * x - 5 * η - (31 / 2) * ε + 13 * ε * x + 26 * ε * η + 13 * ε * ε by ring]
    have hpos1 : 0 ≤ 13 * ε * x := by nlinarith only [hε₀, hη_pos, hx_lo]
    have hpos2 : 0 ≤ 26 * ε * η + 13 * ε * ε := by positivity
    nlinarith only [hx_lo, hε_le_η, hη_pos, hpos1, hpos2]
  have h13 : 0 < 1 - 13 * ε := by linarith only [hε_le_η, hη_le]
  rcases le_total (#A₁ : ℝ) (#A₂ : ℝ) with hle | hle
  · rw [min_eq_left hle, max_eq_right hle]
    have hp1 := hpoly α₁ h16η_le
    have hcomb_lb : ((3 / 2) * (α₁ - ε - 2 * η) + (1 - 13 * ε) * (1 - α₁ - ε - 2 * η)) *
        (#B : ℝ) ≤ (3 / 2) * (#A₁ : ℝ) + (1 - 13 * ε) * (#A₂ : ℝ) := by
      rw [show 1 - α₁ = α₂ by linarith only [hα_sum]]; nlinarith only [hA₁_lb, hA₂_lb, h13]
    nlinarith only [hp1, hcomb_lb, hB_pos]
  · rw [min_eq_right hle, max_eq_left hle]
    have hp2 := hpoly α₂ (h16η_le.trans hα_le)
    have hcomb_lb : ((3 / 2) * (α₂ - ε - 2 * η) + (1 - 13 * ε) * (1 - α₂ - ε - 2 * η)) *
        (#B : ℝ) ≤ (3 / 2) * (#A₂ : ℝ) + (1 - 13 * ε) * (#A₁ : ℝ) := by
      rw [show 1 - α₂ = α₁ by linarith only [hα_sum]]; nlinarith only [hA₁_lb, hA₂_lb, h13]
    nlinarith only [hp2, hcomb_lb, hB_pos]

/-- Relative sumset stability dichotomy in `ℤ`: for `0 < s₁ ≤ s₂`,
`0 < ε ≤ 2⁻⁸ (s₁ / (s₁ + s₂))²`, and finite sets `A₁, A₂, B ⊆ ℤ` satisfying
`2 / ε ≤ max(|A₁|, |A₂|)`, `(1 - ε)|B| ≤ |A₁| + |A₂|`, and
`|A_i| ≤ (s_i / (s₁ + s₂) + 2 √ε)|B|`, either at least `ε² |A₁| |A₂|` pairs in `A₁ ×ˢ A₂` have
sums outside `B`, or there exist a positive common difference `d > 0` and proper arithmetic
progressions `P₁, P₂` of difference `d` with `|P_i| ≤ (s_i / (s₁ + s₂) + 4 √ε)|B|` and
`|A_i \ P_i| ≤ ε |A_i|`. -/
theorem cor_relativestability {s₁ s₂ : ℕ} (hs₁ : 0 < s₁) (hs : s₁ ≤ s₂)
    {ε : ℝ} (hε₀ : 0 < ε)
    (hε₁ : ε ≤ 2⁻¹ ^ 8 * ((s₁ : ℝ) / ((s₁ : ℝ) + (s₂ : ℝ))) ^ 2)
    {A₁ A₂ B : Finset ℤ}
    (hmax : 2 / ε ≤ (max #A₁ #A₂ : ℝ))
    (hsum : (1 - ε) * (#B : ℝ) ≤ (#A₁ : ℝ) + (#A₂ : ℝ))
    (hA₁ : (#A₁ : ℝ) ≤ ((s₁ : ℝ) / ((s₁ : ℝ) + (s₂ : ℝ)) + 2 * Real.sqrt ε) * (#B : ℝ))
    (hA₂ : (#A₂ : ℝ) ≤ ((s₂ : ℝ) / ((s₁ : ℝ) + (s₂ : ℝ)) + 2 * Real.sqrt ε) * (#B : ℝ)) :
    ε ^ 2 * (#A₁ : ℝ) * (#A₂ : ℝ) ≤
        (#((A₁ ×ˢ A₂).filter (fun p ↦ p.1 + p.2 ∉ B)) : ℝ) ∨
      ∃ (d : ℤ) (P₁ P₂ : Finset ℤ),
        IsIntArithProg d P₁ ∧ IsIntArithProg d P₂ ∧
        (#P₁ : ℝ) ≤ (s₁ : ℝ) / ((s₁ : ℝ) + (s₂ : ℝ)) * (#B : ℝ) +
          4 * Real.sqrt ε * (#B : ℝ) ∧
        (#P₂ : ℝ) ≤ (s₂ : ℝ) / ((s₁ : ℝ) + (s₂ : ℝ)) * (#B : ℝ) +
          4 * Real.sqrt ε * (#B : ℝ) ∧
        (#(A₁ \ P₁) : ℝ) ≤ ε * (#A₁ : ℝ) ∧
        (#(A₂ \ P₂) : ℝ) ≤ ε * (#A₂ : ℝ) := by
  by_cases hmany :
      ε ^ 2 * (#A₁ : ℝ) * (#A₂ : ℝ) ≤ (#((A₁ ×ˢ A₂).filter (fun p ↦ p.1 + p.2 ∉ B)) : ℝ)
  · exact Or.inl hmany
  push Not at hmany; refine Or.inr ?_
  set α₁ : ℝ := (s₁ : ℝ) / ((s₁ : ℝ) + (s₂ : ℝ))
  set α₂ : ℝ := (s₂ : ℝ) / ((s₁ : ℝ) + (s₂ : ℝ)); set η : ℝ := Real.sqrt ε
  have hs₁_r : (0 : ℝ) < (s₁ : ℝ) := Nat.cast_pos.mpr hs₁
  have hs_r : (s₁ : ℝ) ≤ (s₂ : ℝ) := Nat.cast_le.mpr hs
  have hsum_s_pos : (0 : ℝ) < (s₁ : ℝ) + (s₂ : ℝ) := by linarith only [hs₁_r, hs_r]
  have hα_sum : α₁ + α₂ = 1 := by simp only [α₁, α₂]; field_simp
  have hα_le : α₁ ≤ α₂ := div_le_div_of_nonneg_right hs_r hsum_s_pos.le
  have hα₁_pos : 0 < α₁ := div_pos hs₁_r hsum_s_pos
  have hη_pos : 0 < η := Real.sqrt_pos.mpr hε₀
  have hη_sq : η * η = ε := Real.mul_self_sqrt hε₀.le
  have h16η_le : 16 * η ≤ α₁ := by
    have hsq : η * η ≤ (α₁ / 16) * (α₁ / 16) := by
      calc η * η = ε := hη_sq
        _ ≤ 2⁻¹ ^ 8 * α₁ ^ 2 := hε₁
        _ = (α₁ / 16) * (α₁ / 16) := by rw [show (2⁻¹ : ℝ) ^ 8 = 1 / 256 by norm_num]; ring
    nlinarith only [hsq, hη_pos, hα₁_pos]
  have hη_le : η ≤ 1 / 32 := by linarith only [h16η_le, hα_sum, hα_le]
  have hε_le_η : 32 * ε ≤ η := by nlinarith only [hη_sq, hη_pos, hη_le]
  have hB_nn : (0 : ℝ) ≤ (#B : ℝ) := Nat.cast_nonneg _
  have hmax_le_B : max (#A₁ : ℝ) (#A₂ : ℝ) ≤ (#B : ℝ) :=
    max_le (by nlinarith only [hA₁, hα_sum, h16η_le, hη_pos, hB_nn, hα_le])
      (by nlinarith only [hA₂, hα_sum, h16η_le, hη_pos, hB_nn])
  have h2_le_εB : 2 ≤ ε * (#B : ℝ) := by linarith [(div_le_iff₀ hε₀).mp (hmax.trans hmax_le_B)]
  have hB_pos : 0 < (#B : ℝ) := by nlinarith only [h2_le_εB, hε₀, hB_nn]
  have hA₁_lb : (α₁ - ε - 2 * η) * (#B : ℝ) ≤ (#A₁ : ℝ) := by
    nlinarith only [hsum, hA₂, hα_sum, hB_nn]
  have hA₂_lb : (α₂ - ε - 2 * η) * (#B : ℝ) ≤ (#A₂ : ℝ) := by
    nlinarith only [hsum, hA₁, hα_sum, hB_nn]
  have hmin_ge3 : 3 ≤ min #A₁ #A₂ := by
    have h1 : 13 * η * (#B : ℝ) ≤ (#A₁ : ℝ) := by nlinarith only [hA₁_lb, h16η_le, hε_le_η, hB_nn]
    have h2 : 26 ≤ η * (#A₁ : ℝ) := by nlinarith only [h1, h2_le_εB, hη_sq, hη_pos]
    have h3 : 13 * η * (#B : ℝ) ≤ (#A₂ : ℝ) := by
      nlinarith only [hA₂_lb, h16η_le, hα_le, hε_le_η, hB_nn]
    have h4 : 26 ≤ η * (#A₂ : ℝ) := by nlinarith only [h3, h2_le_εB, hη_sq, hη_pos]
    exact le_min (by exact_mod_cast (show (3 : ℝ) ≤ (#A₁ : ℝ) by nlinarith only [h2, hη_le]))
      (by exact_mod_cast (show (3 : ℝ) ≤ (#A₂ : ℝ) by nlinarith only [h4, hη_le]))
  let Γ := (A₁ ×ˢ A₂).filter (fun p ↦ p.1 + p.2 ∈ B)
  have hΓ_card : (1 - ε ^ 2) * (#A₁ : ℝ) * (#A₂ : ℝ) ≤ (#Γ : ℝ) := by
    have hp := card_filter_add_card_filter_not (fun p : ℤ × ℤ ↦ p.1 + p.2 ∈ B) (s := A₁ ×ˢ A₂)
    rw [card_product] at hp
    have hp_r : (#Γ : ℝ) + (#((A₁ ×ˢ A₂).filter (fun p ↦ p.1 + p.2 ∉ B)) : ℝ) =
        (#A₁ : ℝ) * (#A₂ : ℝ) := by exact_mod_cast hp
    linarith only [hp_r, hmany]
  have hS_le_B : (#(restrictedSumset Γ) : ℝ) ≤ (#B : ℝ) := Nat.cast_le.mpr (card_le_card fun c hc ↦
    by obtain ⟨p, hp, rfl⟩ := mem_restrictedSumset_iff.mp hc; exact (mem_filter.mp hp).2)
  have hsqrt_sq : Real.sqrt (ε ^ 2) = ε := Real.sqrt_sq hε₀.le
  have hB_lt := relative_stability_sumset_lt hε₀ hη_pos hα_sum hα_le h16η_le hη_le hε_le_η
    hB_pos hA₁_lb hA₂_lb
  obtain ⟨d, P₁, P₂, hP₁_ap, hP₂_ap, hP₁_len, hP₂_len, hP₁_int, hP₂_int⟩ :=
    prop_freiman3k4robust (sq_pos_of_pos hε₀) (by nlinarith only [hε₀, hε_le_η, hη_le])
      hmin_ge3 (by rwa [hsqrt_sq]) (filter_subset _ _) hΓ_card
      (by rw [hsqrt_sq]; linarith only [hS_le_B, hB_lt])
  rw [hsqrt_sq] at hP₁_len hP₂_len hP₁_int hP₂_int
  have hsd₁ : (#(A₁ \ P₁) : ℝ) ≤ ε * (#A₁ : ℝ) := by
    have hp := card_inter_add_card_sdiff A₁ P₁; rw [inter_comm] at hp
    have hp_r : (#(P₁ ∩ A₁) : ℝ) + (#(A₁ \ P₁) : ℝ) = (#A₁ : ℝ) := by exact_mod_cast hp
    linarith only [hp_r, hP₁_int]
  have hsd₂ : (#(A₂ \ P₂) : ℝ) ≤ ε * (#A₂ : ℝ) := by
    have hp := card_inter_add_card_sdiff A₂ P₂; rw [inter_comm] at hp
    have hp_r : (#(P₂ ∩ A₂) : ℝ) + (#(A₂ \ P₂) : ℝ) = (#A₂ : ℝ) := by exact_mod_cast hp
    linarith only [hp_r, hP₂_int]
  exact ⟨d, P₁, P₂, hP₁_ap, hP₂_ap,
    by nlinarith only [hP₁_len, hS_le_B, hA₂_lb, hmax_le_B, hα_sum, hε_le_η, hε₀, hB_nn],
    by nlinarith only [hP₂_len, hS_le_B, hA₁_lb, hmax_le_B, hα_sum, hε_le_η, hε₀, hB_nn],
    hsd₁, hsd₂⟩

/-- Counterexample on genuine `Finset ℤ` carriers (`s₁ = s₂ = 1`, `ε = 1 / 10000`,
`A₁ = A₂ = {0, 1, 3}`, `B = {0, 1, 2, 3, 4, 6}`) demonstrating that without the size bound
`2 / ε ≤ max(|A₁|, |A₂|)`, all remaining hypotheses of the relative stability dichotomy hold
while both conclusions fail. -/
theorem not_cor_relativestability_without_size_bounds :
    ∃ (s₁ s₂ : ℕ) (ε : ℝ) (A₁ A₂ B : Finset ℤ),
      0 < s₁ ∧ s₁ ≤ s₂ ∧
      0 < ε ∧ ε ≤ 2⁻¹ ^ 8 * ((s₁ : ℝ) / ((s₁ : ℝ) + (s₂ : ℝ))) ^ 2 ∧
      (1 - ε) * (#B : ℝ) ≤ (#A₁ : ℝ) + (#A₂ : ℝ) ∧
      (#A₁ : ℝ) ≤ ((s₁ : ℝ) / ((s₁ : ℝ) + (s₂ : ℝ)) + 2 * Real.sqrt ε) * (#B : ℝ) ∧
      (#A₂ : ℝ) ≤ ((s₂ : ℝ) / ((s₁ : ℝ) + (s₂ : ℝ)) + 2 * Real.sqrt ε) * (#B : ℝ) ∧
      ¬ (ε ^ 2 * (#A₁ : ℝ) * (#A₂ : ℝ) ≤
            (#((A₁ ×ˢ A₂).filter (fun p ↦ p.1 + p.2 ∉ B)) : ℝ) ∨
          ∃ (d : ℤ) (P₁ P₂ : Finset ℤ),
            IsIntArithProg d P₁ ∧ IsIntArithProg d P₂ ∧
            (#P₁ : ℝ) ≤ (s₁ : ℝ) / ((s₁ : ℝ) + (s₂ : ℝ)) * (#B : ℝ) +
              4 * Real.sqrt ε * (#B : ℝ) ∧
            (#P₂ : ℝ) ≤ (s₂ : ℝ) / ((s₁ : ℝ) + (s₂ : ℝ)) * (#B : ℝ) +
              4 * Real.sqrt ε * (#B : ℝ) ∧
            (#(A₁ \ P₁) : ℝ) ≤ ε * (#A₁ : ℝ) ∧
            (#(A₂ \ P₂) : ℝ) ≤ ε * (#A₂ : ℝ)) := by
  let A : Finset ℤ := {0, 1, 3}; let B : Finset ℤ := {0, 1, 2, 3, 4, 6}
  let ε : ℝ := ((1 : ℝ) / 100) ^ 2
  have hsqrt : Real.sqrt ε = 1 / 100 := Real.sqrt_sq (by norm_num)
  have hcardA : #A = 3 := by decide
  have hcardB : #B = 6 := by decide
  have hcard_bad : #((A ×ˢ A).filter (fun p ↦ p.1 + p.2 ∉ B)) = 0 := by decide
  refine ⟨1, 1, ε, A, A, B, by decide, le_rfl, by norm_num [ε], by norm_num [ε],
    by rw [hcardA, hcardB]; norm_num [ε], by rw [hcardA, hcardB, hsqrt]; norm_num,
    by rw [hcardA, hcardB, hsqrt]; norm_num, ?_⟩
  rintro (hleft | ⟨d, P₁, _, hP₁_ap, _, hP₁_len, _, hA_diff, _⟩)
  · rw [hcardA, hcard_bad] at hleft; norm_num [ε] at hleft
  · rw [hcardA] at hA_diff
    have hsd_lt_nat : #(A \ P₁) < 1 := by
      exact_mod_cast (show (#(A \ P₁) : ℝ) < 1 by norm_num [ε] at hA_diff; linarith)
    have hA_sub : A ⊆ P₁ := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))
    rw [hcardB, hsqrt] at hP₁_len
    have hP₁_lt4 : #P₁ < 4 := by
      exact_mod_cast (show (#P₁ : ℝ) < 4 by norm_num at hP₁_len; linarith)
    have hP₁_eq_A : P₁ = A := (eq_of_subset_of_card_le hA_sub (hcardA ▸ by omega)).symm
    obtain ⟨hd, a, L, hP₁_def⟩ := isIntArithProg_iff.mp hP₁_ap
    have hL3 : L = 3 := by
      have hc := card_intArithProg (a := a) hd.ne' L
      rw [← hP₁_def, hP₁_eq_A, hcardA] at hc; exact hc.symm
    subst hL3
    obtain ⟨k₀, hk₀, heq₀⟩ := mem_intArithProg_iff.mp
      (show (0 : ℤ) ∈ intArithProg a d 3 by rw [← hP₁_def, hP₁_eq_A]; decide)
    obtain ⟨k₁, hk₁, heq₁⟩ := mem_intArithProg_iff.mp
      (show (1 : ℤ) ∈ intArithProg a d 3 by rw [← hP₁_def, hP₁_eq_A]; decide)
    obtain ⟨k₂, hk₂, heq₂⟩ := mem_intArithProg_iff.mp
      (show (3 : ℤ) ∈ intArithProg a d 3 by rw [← hP₁_def, hP₁_eq_A]; decide)
    interval_cases k₀ <;> interval_cases k₁ <;> interval_cases k₂ <;> omega

end Papers.arxiv_2108_06253
