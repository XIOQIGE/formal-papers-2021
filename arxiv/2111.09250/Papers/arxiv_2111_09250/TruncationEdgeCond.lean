module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Jones, Aaron Potechin, Goutham
   Rajendran, Madhur Tulsiani, Jeff Xu, "Sum-of-Squares Lower Bounds for Sparse Independent
   Set", arXiv:2111.09250, https://arxiv.org/abs/2111.09250. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_09250.TruncationVertBounds

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Edge-Truncation Vanishing, Subfamily Conditioning & Frobenius Markov (`psdness.tex` §6.7)

Shared infrastructure for both initial (`augTEdgeInitAll`) and depth-`j` step (`augTEdgeStep`)
edge-truncation bounds:
1. Exact vanishing `augTruncErrorEdges_eq_zero_of_large_C` when `D_V ^ 2 ≤ C * d` (dense regime).
2. General subfamily conditioning `condition_subfamily_eq` and excess-edge conditioning weight
   bounds (`condWeight_super_excess_abs_le`, `condWeight_sub_abs_le_two`,
   `condWeight_sub_excess_abs_le`).
3. Reusable Frobenius-to-Markov tail bound `frob_markov_lt`, `cBase_mono_C`, and
   `stdWeight_nonneg_and_le`.
-/

public section

namespace Papers.arxiv_2111_09250

open Finset SimpleGraph Matrix Real
open scoped BigOperators

/-! ### Section 1: Exact vanishing of `augTruncErrorEdges` when `D_V ^ 2 ≤ C * d` -/

/-- Any ribbon on at most `D_V` vertices has at most `D_V ^ 2` middle edges. -/
theorem properRibbon_midEdges_le_sq {n D_V : ℕ} {R : Ribbon n} (hRV : R.V.card ≤ D_V) :
    R.midEdges.card ≤ D_V ^ 2 := by
  have hsub1 : R.midEdges ⊆ R.edgeSupport := Finset.filter_subset _ _
  have hsub2 : R.edgeSupport ⊆ edgesInside R.V := fun e he ↦
    mem_edgesInside.mpr fun v hv ↦ R.hE e (Multiset.mem_toFinset.mp he) v hv
  have h1 : R.midEdges.card ≤ R.V.card.choose 2 :=
    (Finset.card_le_card (hsub1.trans hsub2)).trans_eq (card_edgesInside R.V)
  have h2 : R.V.card.choose 2 ≤ R.V.card ^ 2 := by
    rw [Nat.choose_two_right]
    calc R.V.card * (R.V.card - 1) / 2 ≤ R.V.card * (R.V.card - 1) := Nat.div_le_self _ _
      _ ≤ R.V.card * R.V.card := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ = R.V.card ^ 2 := (sq _).symm
  exact h1.trans (h2.trans (Nat.pow_le_pow_left hRV 2))

/-- When `D_V ^ 2 ≤ C * d`, `augTEdgeInitAll` vanishes identically. -/
theorem augTEdgeInitAll_eq_zero_of_large_C {n d D_V C : ℕ} (hC : D_V ^ 2 ≤ C * d)
    (k p : ℝ) (ω : NonDiagEdge n → Bool) :
    augTEdgeInitAll n d D_V C k p ω = 0 := by
  classical
  simp only [augTEdgeInitAll_eq]
  apply Finset.sum_eq_zero
  intro x hx
  obtain ⟨hprod, _, hgt⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ x).mp hx
  have hTm := (Finset.mem_product.mp (Finset.mem_product.mp hprod).1).2
  have hTV : x.1.2.V.card ≤ D_V :=
    (mem_properRibbonsLe.mp (Finset.mem_filter.mp hTm).1).2.2.2
  have hle := properRibbon_midEdges_le_sq hTV
  omega

/-- When `D_V ^ 2 ≤ C * d`, `augTEdgeStep` vanishes identically for every depth `j`. -/
theorem augTEdgeStep_eq_zero_of_large_C {n d D_V C j : ℕ} (hC : D_V ^ 2 ≤ C * d)
    (k p : ℝ) (ω : NonDiagEdge n → Bool) :
    augTEdgeStep n d D_V C j k p ω = 0 := by
  classical
  simp only [augTEdgeStep_eq]
  apply Finset.sum_eq_zero
  intro x hx
  obtain ⟨hprod, _, _, _, _, hgt⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ x).mp hx
  have hGG' := (Finset.mem_product.mp (Finset.mem_product.mp hprod).1).2
  obtain ⟨hG, hG'⟩ := Finset.mem_product.mp hGG'
  have hGV : x.1.2.1.V.card ≤ D_V :=
    (mem_properRibbonsLe.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hG).1).1).2.2.2
  have hG'V : x.1.2.2.V.card ≤ D_V :=
    (mem_properRibbonsLe.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hG').1).1).2.2.2
  have h1 := properRibbon_midEdges_le_sq hGV
  have h2 := properRibbon_midEdges_le_sq hG'V
  omega

/-- When `D_V ^ 2 ≤ C * d`, the entire edge-truncation error `augTruncErrorEdges` is `0`. -/
theorem augTruncErrorEdges_eq_zero_of_large_C {n d D_V C : ℕ} (hC : D_V ^ 2 ≤ C * d)
    (k p : ℝ) (ω : NonDiagEdge n → Bool) :
    augTruncErrorEdges n d D_V C k p ω = 0 := by
  simp only [augTruncErrorEdges_eq]
  rw [augTEdgeInitAll_eq_zero_of_large_C hC, zero_add]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [augTEdgeStep_eq_zero_of_large_C hC, smul_zero]

/-! ### Section 2: Subfamily conditioning and excess-edge conditioning weight decay -/

/-- Excess-edge conditioning tail bound starting from at least `m_min ≥ 1` extra edges:
summing over subsets of size `≥ m_min` gives `≤ 2 * (4 * D_V^4 * p)^m_min`. -/
theorem conditioning_is_negligible_from {n D_V m_min : ℕ} {p : ℝ} (hm : 1 ≤ m_min)
    (hp0 : 0 < p) (hp12 : p ≤ 1 / 2)
    (R : Ribbon n) (hRV : R.V.card ≤ D_V) (hsmall : 8 * (D_V : ℝ) ^ 4 * p ≤ 1)
    (c : Finset (NonDiagEdge n) → ℝ)
    (hc : ∀ E_extra : Finset (NonDiagEdge n),
      |c E_extra| ≤ (2 * ((R.V.card : ℝ) ^ 2) * Real.sqrt p) ^ E_extra.card) :
    ∑ E_extra ∈ ((edgesInside R.V \ R.edgeSupport).powerset.filter fun S ↦ m_min ≤ S.card),
        (Real.sqrt (p / (1 - p))) ^ E_extra.card * |c E_extra| ≤
      2 * (4 * (D_V : ℝ) ^ 4 * p) ^ m_min := by
  classical
  set A := edgesInside R.V \ R.edgeSupport
  have hsqrt_le : Real.sqrt (p / (1 - p)) ≤ 2 * Real.sqrt p := by
    have h1 : p / (1 - p) ≤ 2 * p := by rw [div_le_iff₀ (by linarith)]; nlinarith
    have h2 : Real.sqrt (p / (1 - p)) ≤ Real.sqrt (2 * p) := Real.sqrt_le_sqrt h1
    have h3 : Real.sqrt (2 * p) = Real.sqrt 2 * Real.sqrt p := Real.sqrt_mul (by norm_num) p
    have h4 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    linarith [mul_le_mul_of_nonneg_right h4 (Real.sqrt_nonneg p)]
  have hA_card : (A.card : ℝ) ≤ (D_V : ℝ) ^ 2 := by
    have h1 : A.card ≤ R.V.card.choose 2 :=
      (Finset.card_le_card Finset.sdiff_subset).trans_eq (card_edgesInside R.V)
    have h2 : R.V.card.choose 2 ≤ R.V.card ^ 2 := by
      rw [Nat.choose_two_right]
      calc R.V.card * (R.V.card - 1) / 2 ≤ R.V.card * (R.V.card - 1) := Nat.div_le_self _ _
        _ ≤ R.V.card * R.V.card := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        _ = R.V.card ^ 2 := (sq _).symm
    exact_mod_cast h1.trans (h2.trans (Nat.pow_le_pow_left hRV 2))
  set r : ℝ := 4 * (D_V : ℝ) ^ 4 * p
  have hr_nn : 0 ≤ r := by positivity
  have hr_le : r ≤ 1 / 2 := by linarith
  have hterm : ∀ S ∈ A.powerset.filter (fun S ↦ m_min ≤ S.card),
      (Real.sqrt (p / (1 - p))) ^ S.card * |c S| ≤ (4 * (D_V : ℝ) ^ 2 * p) ^ S.card := by
    intro S _
    have hRV_r : (R.V.card : ℝ) ≤ D_V := by exact_mod_cast hRV
    have hc' : |c S| ≤ (2 * (D_V : ℝ) ^ 2 * Real.sqrt p) ^ S.card :=
      (hc S).trans (pow_le_pow_left₀ (by positivity) (by gcongr) S.card)
    calc (Real.sqrt (p / (1 - p))) ^ S.card * |c S|
        ≤ (2 * Real.sqrt p) ^ S.card * (2 * (D_V : ℝ) ^ 2 * Real.sqrt p) ^ S.card :=
          mul_le_mul (pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le _) hc'
            (abs_nonneg _) (by positivity)
      _ = (2 * Real.sqrt p * (2 * (D_V : ℝ) ^ 2 * Real.sqrt p)) ^ S.card := (mul_pow _ _ _).symm
      _ = (4 * (D_V : ℝ) ^ 2 * (Real.sqrt p * Real.sqrt p)) ^ S.card := by congr 1; ring
      _ = (4 * (D_V : ℝ) ^ 2 * p) ^ S.card := by rw [Real.mul_self_sqrt hp0.le]
  have hsum_bin : ∑ S ∈ A.powerset.filter (fun S ↦ m_min ≤ S.card),
        (4 * (D_V : ℝ) ^ 2 * p) ^ S.card =
      ∑ m ∈ Finset.Icc m_min A.card, (A.card.choose m : ℝ) * (4 * (D_V : ℝ) ^ 2 * p) ^ m := by
    have hfiber : A.powerset.filter (fun S ↦ m_min ≤ S.card) =
        (Finset.Icc m_min A.card).biUnion fun m ↦ A.powersetCard m := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_Icc,
        Finset.mem_powersetCard]
      exact ⟨fun ⟨hSA, hmS⟩ ↦ ⟨S.card, ⟨hmS, Finset.card_le_card hSA⟩, hSA, rfl⟩,
        fun ⟨m, ⟨hm1, _⟩, hSA, hScard⟩ ↦ ⟨hSA, hScard ▸ hm1⟩⟩
    rw [hfiber, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      calc ∑ S ∈ A.powersetCard m, (4 * (D_V : ℝ) ^ 2 * p) ^ S.card
          = ∑ _S ∈ A.powersetCard m, (4 * (D_V : ℝ) ^ 2 * p) ^ m :=
            Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_powersetCard.mp hS).2]
        _ = (A.card.choose m : ℝ) * (4 * (D_V : ℝ) ^ 2 * p) ^ m := by
            simp [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
    · intro m₁ _ m₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro S h1 h2
      exact hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
  have hm_le : ∀ m ∈ Finset.Icc m_min A.card,
      (A.card.choose m : ℝ) * (4 * (D_V : ℝ) ^ 2 * p) ^ m ≤ r ^ m := by
    intro m _
    have hch : (A.card.choose m : ℝ) ≤ (A.card : ℝ) ^ m := by
      have hdesc := Nat.descFactorial_le_pow A.card m
      rw [Nat.descFactorial_eq_factorial_mul_choose] at hdesc
      exact_mod_cast (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)).trans hdesc
    calc (A.card.choose m : ℝ) * (4 * (D_V : ℝ) ^ 2 * p) ^ m
        ≤ ((D_V : ℝ) ^ 2) ^ m * (4 * (D_V : ℝ) ^ 2 * p) ^ m :=
          mul_le_mul_of_nonneg_right (hch.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hA_card m))
            (by positivity)
      _ = ((D_V : ℝ) ^ 2 * (4 * (D_V : ℝ) ^ 2 * p)) ^ m := (mul_pow _ _ _).symm
      _ = r ^ m := by congr 1; simp only [r]; ring
  have _ := hm
  calc ∑ S ∈ A.powerset.filter (fun S ↦ m_min ≤ S.card),
        (Real.sqrt (p / (1 - p))) ^ S.card * |c S|
      ≤ ∑ S ∈ A.powerset.filter (fun S ↦ m_min ≤ S.card), (4 * (D_V : ℝ) ^ 2 * p) ^ S.card :=
        Finset.sum_le_sum hterm
    _ = ∑ m ∈ Finset.Icc m_min A.card, (A.card.choose m : ℝ) * (4 * (D_V : ℝ) ^ 2 * p) ^ m :=
        hsum_bin
    _ ≤ ∑ m ∈ Finset.Icc m_min A.card, r ^ m := Finset.sum_le_sum hm_le
    _ ≤ r ^ m_min * ∑ j ∈ Finset.range (A.card + 1), r ^ j := by
        rw [Finset.mul_sum]
        have heq : ∑ m ∈ Finset.Icc m_min A.card, r ^ m =
            ∑ j ∈ (Finset.Icc m_min A.card).image (fun m ↦ m - m_min), r ^ m_min * r ^ j := by
          refine Finset.sum_bij (fun m _ ↦ m - m_min) (fun m hm ↦ Finset.mem_image_of_mem _ hm)
            ?_ ?_ ?_
          · intro a ha b hb hEq
            have := (Finset.mem_Icc.mp ha).1; have := (Finset.mem_Icc.mp hb).1; omega
          · intro j hj; obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hj; exact ⟨m, hm, rfl⟩
          · intro m hm
            have hm1 : m_min ≤ m := (Finset.mem_Icc.mp hm).1
            rw [← pow_add, Nat.add_sub_cancel' hm1]
        rw [heq]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
        intro j hj
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hj
        rw [Finset.mem_range]
        have hm2 := (Finset.mem_Icc.mp hm).2
        omega
    _ ≤ r ^ m_min * 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc ∑ j ∈ Finset.range (A.card + 1), r ^ j
            ≤ ∑ j ∈ Finset.range (A.card + 1), (1 / 2 : ℝ) ^ j :=
              Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ hr_nn hr_le j
          _ ≤ 2 := by
              rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
              have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (A.card + 1) := by positivity
              have : ((1 / 2 : ℝ) ^ (A.card + 1) - 1) / (1 / 2 - 1) =
                  2 - 2 * (1 / 2 : ℝ) ^ (A.card + 1) := by ring
              linarith
    _ = 2 * (4 * (D_V : ℝ) ^ 4 * p) ^ m_min := by simp only [r]; ring

/-- **Subfamily conditioning identity**: conditioning any subfamily `𝒮_sub ⊆ 𝒮` reduces its
weighted sum to the sparse members of the ambient closed family `𝒮` with weights
`condWeight ... 𝒮_sub w`. -/
theorem condition_subfamily_eq {n d D_V s_base s_res : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {ω : NonDiagEdge n → Bool} (hsparse : IsLocallySparse D_V s_base ω)
    {Keep : AugRibbon n → Finset (NonDiagEdge n) → Prop}
    {𝒮 𝒮_sub : Finset (AugRibbon n)} (hsub : 𝒮_sub ⊆ 𝒮) (w : AugRibbon n → ℝ)
    (hvalid : ∀ R ∈ 𝒮, R.toRibbon.IsProper ∧ R.V.card ≤ D_V ∧
      (validResFinset Keep R).Nonempty ∧
      ∀ F ∈ validResFinset Keep R,
        (F.card ≤ s_res * R.nonABVerts.card ∧
          R.toRibbon.edgeSupport \ F ⊆ edgesInside R.nonABVerts) ∧
        ∀ (E' : Finset (NonDiagEdge n)) (hE' : E' ⊆ R.toRibbon.edgeSupport),
          F ⊆ E' → R.withEdges E' hE' ∈ 𝒮) :
    ∑ R ∈ 𝒮_sub, w R • R.subMatrix d p ω =
      ∑ U ∈ @Finset.filter _ (AugRibbon.IsSparse (s_base + s_res)) (Classical.decPred _) 𝒮,
        condWeight s_base s_res Keep p 𝒮_sub w U • U.subMatrix d p ω := by
  classical
  calc ∑ R ∈ 𝒮_sub, w R • R.subMatrix d p ω
      = ∑ R ∈ 𝒮_sub, w R •
          ∑ U ∈ 𝒮.filter (AugRibbon.IsSparse (s_base + s_res)),
            avgCondCoeff s_base s_res Keep p U R • U.subMatrix d p ω := by
        refine Finset.sum_congr rfl fun R hR ↦ ?_
        obtain ⟨hRp, hRV, hne, hres⟩ := hvalid R (hsub hR)
        rw [avgCondCoeff_subMatrix_eq hp0 hp1 hsparse (hsub hR) hRp hRV hne hres]
    _ = ∑ R ∈ 𝒮_sub, ∑ U ∈ 𝒮.filter (AugRibbon.IsSparse (s_base + s_res)),
          (avgCondCoeff s_base s_res Keep p U R * w R) • U.subMatrix d p ω := by
        refine Finset.sum_congr rfl fun R _ ↦ ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun U _ ↦ ?_
        rw [smul_smul, mul_comm]
    _ = ∑ U ∈ 𝒮.filter (AugRibbon.IsSparse (s_base + s_res)),
          ∑ R ∈ 𝒮_sub, (avgCondCoeff s_base s_res Keep p U R * w R) • U.subMatrix d p ω :=
        Finset.sum_comm
    _ = ∑ U ∈ 𝒮.filter (AugRibbon.IsSparse (s_base + s_res)),
          condWeight s_base s_res Keep p 𝒮_sub w U • U.subMatrix d p ω := by
        refine Finset.sum_congr rfl fun U _ ↦ ?_
        rw [← Finset.sum_smul, condWeight_eq_sum]

/-- Superribbon contribution bound for `condWeight` when every non-sparse superribbon `R ∈ 𝒮_sub`
above sparse `U ∈ 𝒮` has at least `m_min ≥ 1` extra edges. -/
theorem condWeight_super_excess_abs_le {n D_V s_base s_res m_min : ℕ} {k p : ℝ}
    (hm : 1 ≤ m_min) (hp0 : 0 < p) (hp12 : p ≤ 1 / 2)
    (hsmall : 8 * (D_V : ℝ) ^ 4 * p ≤ 1)
    {Keep : AugRibbon n → Finset (NonDiagEdge n) → Prop}
    {𝒮 𝒮_sub : Finset (AugRibbon n)} (hsub : 𝒮_sub ⊆ 𝒮) {U : AugRibbon n}
    (hUV : U.V.card ≤ D_V)
    (h𝒮 : ∀ R ∈ 𝒮, R.toRibbon.IsProper ∧ (validResFinset Keep R).Nonempty ∧
      ∀ F ∈ validResFinset Keep R,
        F.card ≤ s_res * R.nonABVerts.card ∧
          R.toRibbon.edgeSupport \ F ⊆ edgesInside R.nonABVerts)
    (hgap : ∀ R ∈ 𝒮_sub, U.IsSubRibbon R → ¬ R.IsSparse (s_base + s_res) →
      m_min ≤ R.toRibbon.edgeSupport.card - U.toRibbon.edgeSupport.card) :
    |∑ R ∈ @Finset.filter _ (fun R : AugRibbon n ↦
          U.IsSubRibbon R ∧ ¬ R.IsSparse (s_base + s_res)) (Classical.decPred _) 𝒮_sub,
        avgCondCoeff s_base s_res Keep p U R * stdWeight k p R| ≤
      2 * (4 * (D_V : ℝ) ^ 4 * p) ^ m_min * |stdWeight k p U| := by
  classical
  set 𝒮_super := 𝒮_sub.filter fun R ↦ U.IsSubRibbon R ∧ ¬ R.IsSparse (s_base + s_res)
  set A := edgesInside U.V \ U.toRibbon.edgeSupport
  let c : Finset (NonDiagEdge n) → ℝ := fun E_extra ↦
    if h : ∃ R ∈ 𝒮_super, R.toRibbon.edgeSupport \ U.toRibbon.edgeSupport = E_extra then
      avgCondCoeff s_base s_res Keep p U (Classical.choose h)
    else 0
  have hsuper_extra : ∀ R ∈ 𝒮_super,
      R.toRibbon.edgeSupport \ U.toRibbon.edgeSupport ∈
        A.powerset.filter (fun S ↦ m_min ≤ S.card) := by
    intro R hR
    obtain ⟨hRm, hsubR, hnotsp⟩ := Finset.mem_filter.mp hR
    have hEsub : R.toRibbon.edgeSupport \ U.toRibbon.edgeSupport ⊆ A := by
      intro e he
      obtain ⟨heR, henotU⟩ := Finset.mem_sdiff.mp he
      exact Finset.mem_sdiff.mpr ⟨mem_edgesInside.mpr fun v hv ↦
        hsubR.1 ▸ R.hE e (Multiset.mem_toFinset.mp heR) v hv, henotU⟩
    have hcard : m_min ≤ (R.toRibbon.edgeSupport \ U.toRibbon.edgeSupport).card := by
      rw [Finset.card_sdiff_of_subset hsubR.2.2.2.2.2.2.2]
      exact hgap R hRm hsubR hnotsp
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hEsub, hcard⟩
  have hsuper_inj : ∀ R₁ ∈ 𝒮_super, ∀ R₂ ∈ 𝒮_super,
      R₁.toRibbon.edgeSupport \ U.toRibbon.edgeSupport =
        R₂.toRibbon.edgeSupport \ U.toRibbon.edgeSupport → R₁ = R₂ := by
    intro R₁ hR₁ R₂ hR₂ hEq
    have hsub₁ := (Finset.mem_filter.mp hR₁).2.1
    have hsub₂ := (Finset.mem_filter.mp hR₂).2.1
    have hEeq : R₁.toRibbon.edgeSupport = R₂.toRibbon.edgeSupport := by
      rw [← Finset.union_sdiff_of_subset hsub₁.2.2.2.2.2.2.2,
        ← Finset.union_sdiff_of_subset hsub₂.2.2.2.2.2.2.2, hEq]
    apply AugRibbon.ext
    · exact hsub₁.1.symm.trans hsub₂.1
    · exact hsub₁.2.1.symm.trans hsub₂.2.1
    · exact hsub₁.2.2.1.symm.trans hsub₂.2.2.1
    · have h1 : R₁.E = R₁.toRibbon.edgeSupport.val := by
        simp only [Ribbon.edgeSupport_eq, AugRibbon.toRibbon_E,
          Multiset.toFinset_val]
        exact (Multiset.dedup_eq_self.mpr (Ribbon.isProper_iff.mp hsub₁.2.2.2.2.2.2.1)).symm
      have h2 : R₂.E = R₂.toRibbon.edgeSupport.val := by
        simp only [Ribbon.edgeSupport_eq, AugRibbon.toRibbon_E,
          Multiset.toFinset_val]
        exact (Multiset.dedup_eq_self.mpr (Ribbon.isProper_iff.mp hsub₂.2.2.2.2.2.2.1)).symm
      rw [h1, h2, hEeq]
    · exact hsub₁.2.2.2.1.symm.trans hsub₂.2.2.2.1
    · exact hsub₁.2.2.2.2.1.symm.trans hsub₂.2.2.2.2.1
  have hc_bound : ∀ E_extra : Finset (NonDiagEdge n),
      |c E_extra| ≤ (2 * (U.toRibbon.V.card : ℝ) ^ 2 * Real.sqrt p) ^ E_extra.card := by
    intro E_extra
    dsimp only [c]
    split_ifs with h
    · set R := Classical.choose h
      have hspec := Classical.choose_spec h
      have hR𝒮 := hsub (Finset.mem_filter.mp hspec.1).1
      have hsubR := (Finset.mem_filter.mp hspec.1).2.1
      have hnotsp := (Finset.mem_filter.mp hspec.1).2.2
      have hcard_eq : E_extra.card = R.toRibbon.edgeSupport.card - U.toRibbon.edgeSupport.card := by
        rw [← hspec.2, Finset.card_sdiff_of_subset hsubR.2.2.2.2.2.2.2]
      rw [hcard_eq, show U.toRibbon.V.card = R.V.card from congrArg Finset.card hsubR.1]
      exact avgCondCoeff_abs_le hp0 hp12 hnotsp (h𝒮 R hR𝒮).2.1 (h𝒮 R hR𝒮).2.2
    · rw [abs_zero]; positivity
  have hneg := conditioning_is_negligible_from hm hp0 hp12 U.toRibbon hUV hsmall c hc_bound
  calc |∑ R ∈ @Finset.filter _ (fun R ↦ U.IsSubRibbon R ∧ ¬ R.IsSparse (s_base + s_res))
          (Classical.decPred _) 𝒮_sub, avgCondCoeff s_base s_res Keep p U R * stdWeight k p R|
      = |∑ R ∈ 𝒮_super, avgCondCoeff s_base s_res Keep p U R * stdWeight k p R| :=
        congrArg abs (Finset.sum_congr (by ext R; simp [𝒮_super]) fun _ _ ↦ rfl)
    _ ≤ ∑ R ∈ 𝒮_super, |avgCondCoeff s_base s_res Keep p U R * stdWeight k p R| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = (∑ R ∈ 𝒮_super,
          (Real.sqrt (p / (1 - p))) ^
            (R.toRibbon.edgeSupport \ U.toRibbon.edgeSupport).card *
            |avgCondCoeff s_base s_res Keep p U R|) * |stdWeight k p U| := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun R hR ↦ ?_
        have hsubR := (Finset.mem_filter.mp hR).2.1
        have hw := AugRibbon.weights_of_isSubRibbon hsubR k p
        have hcard_s : (R.toRibbon.edgeSupport \ U.toRibbon.edgeSupport).card =
            R.toRibbon.edgeSupport.card - U.toRibbon.edgeSupport.card :=
          Finset.card_sdiff_of_subset hsubR.2.2.2.2.2.2.2
        have hw_eq : stdWeight k p R =
            (Real.sqrt (p / (1 - p))) ^
              (R.toRibbon.edgeSupport \ U.toRibbon.edgeSupport).card * stdWeight k p U := by
          simp only [stdWeight_eq]; rw [hw.1, hw.2, hcard_s]; ring
        rw [hw_eq, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (Real.sqrt_nonneg _) _)]; ring
    _ ≤ (∑ E_extra ∈ A.powerset.filter (fun S ↦ m_min ≤ S.card),
          (Real.sqrt (p / (1 - p))) ^ E_extra.card * |c E_extra|) * |stdWeight k p U| := by
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        have hsum_img : ∑ R ∈ 𝒮_super,
              (Real.sqrt (p / (1 - p))) ^
                (R.toRibbon.edgeSupport \ U.toRibbon.edgeSupport).card *
                |avgCondCoeff s_base s_res Keep p U R| =
            ∑ E_extra ∈ 𝒮_super.image (fun R ↦ R.toRibbon.edgeSupport \ U.toRibbon.edgeSupport),
              (Real.sqrt (p / (1 - p))) ^ E_extra.card * |c E_extra| := by
          symm
          rw [Finset.sum_image (fun R₁ h₁ R₂ h₂ hEq ↦ hsuper_inj R₁ h₁ R₂ h₂ hEq)]
          refine Finset.sum_congr rfl fun R hR ↦ ?_
          congr 2
          have hex : ∃ R' ∈ 𝒮_super,
              R'.toRibbon.edgeSupport \ U.toRibbon.edgeSupport =
                R.toRibbon.edgeSupport \ U.toRibbon.edgeSupport := ⟨R, hR, rfl⟩
          simp only [c, dite_eq_left hex]
          rw [hsuper_inj _ (Classical.choose_spec hex).1 R hR (Classical.choose_spec hex).2]
        rw [hsum_img]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
        intro E_extra hE
        obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp hE
        exact hsuper_extra R hR
    _ ≤ 2 * (4 * (D_V : ℝ) ^ 4 * p) ^ m_min * |stdWeight k p U| :=
        mul_le_mul_of_nonneg_right hneg (abs_nonneg _)

/-- General `≤ 2 * |stdWeight k p U|` bound for any subfamily `𝒮_sub ⊆ 𝒮` at any sparse `U ∈ 𝒮`. -/
theorem condWeight_sub_abs_le_two {n D_V s_base s_res : ℕ} {k p : ℝ}
    (hp0 : 0 < p) (hp12 : p ≤ 1 / 2) (hsmall : 8 * (D_V : ℝ) ^ 4 * p ≤ 1)
    {Keep : AugRibbon n → Finset (NonDiagEdge n) → Prop}
    {𝒮 𝒮_sub : Finset (AugRibbon n)} (hsub : 𝒮_sub ⊆ 𝒮) {U : AugRibbon n}
    (hUsp : U.IsSparse (s_base + s_res)) (hUV : U.V.card ≤ D_V)
    (h𝒮 : ∀ R ∈ 𝒮, R.toRibbon.IsProper ∧ (validResFinset Keep R).Nonempty ∧
      ∀ F ∈ validResFinset Keep R,
        F.card ≤ s_res * R.nonABVerts.card ∧
          R.toRibbon.edgeSupport \ F ⊆ edgesInside R.nonABVerts) :
    |condWeight s_base s_res Keep p 𝒮_sub (stdWeight k p) U| ≤ 2 * |stdWeight k p U| := by
  classical
  set 𝒮_super := 𝒮_sub.filter fun R ↦ U.IsSubRibbon R ∧ ¬ R.IsSparse (s_base + s_res)
  have hgap1 : ∀ R ∈ 𝒮_sub, U.IsSubRibbon R → ¬ R.IsSparse (s_base + s_res) →
      1 ≤ R.toRibbon.edgeSupport.card - U.toRibbon.edgeSupport.card := by
    intro R _ hsubR hnotsp
    rw [← Finset.card_sdiff_of_subset hsubR.2.2.2.2.2.2.2, Finset.one_le_card]
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
    have hEqE : R.toRibbon.edgeSupport = U.toRibbon.edgeSupport :=
      Finset.Subset.antisymm hempty hsubR.2.2.2.2.2.2.2
    apply hnotsp
    simp only [AugRibbon.isSparse_iff, AugRibbon.nonABEdges_eq, AugRibbon.nonABVerts_eq] at hUsp ⊢
    rw [hEqE, ← hsubR.1, ← hsubR.2.1, ← hsubR.2.2.1]; exact hUsp
  have hsup := condWeight_super_excess_abs_le (m_min := 1) (k := k) le_rfl hp0 hp12 hsmall hsub
    hUV h𝒮 hgap1
  rw [pow_one] at hsup
  have hsup_eq : (∑ R ∈ @Finset.filter _ (fun R ↦ U.IsSubRibbon R ∧ ¬ R.IsSparse (s_base + s_res))
        (Classical.decPred _) 𝒮_sub, avgCondCoeff s_base s_res Keep p U R * stdWeight k p R) =
      ∑ R ∈ 𝒮_super, avgCondCoeff s_base s_res Keep p U R * stdWeight k p R :=
    Finset.sum_congr (by ext R; simp [𝒮_super]) fun _ _ ↦ rfl
  rw [hsup_eq] at hsup
  have hzero_rest : ∀ R ∈ 𝒮_sub, R ≠ U → R ∉ 𝒮_super →
      avgCondCoeff s_base s_res Keep p U R * stdWeight k p R = 0 := by
    intro R hRm hne hnot
    by_cases hRsp : R.IsSparse (s_base + s_res)
    · rw [avgCondCoeff_of_sparse hRsp (h𝒮 R (hsub hRm)).2.1, ite_eq_right hne.symm, zero_mul]
    · have hnotSub : ¬ U.IsSubRibbon R := fun hs ↦ hnot (Finset.mem_filter.mpr ⟨hRm, hs, hRsp⟩)
      rw [avgCondCoeff_eq_zero_of_not_sub _ _ _ _ (h𝒮 R (hsub hRm)).1 hnotSub, zero_mul]
  by_cases hUsub : U ∈ 𝒮_sub
  · have hdecomp : condWeight s_base s_res Keep p 𝒮_sub (stdWeight k p) U =
        stdWeight k p U +
          ∑ R ∈ 𝒮_super, avgCondCoeff s_base s_res Keep p U R * stdWeight k p R := by
      rw [condWeight_eq_sum, ← Finset.add_sum_erase _ _ hUsub,
        avgCondCoeff_of_sparse hUsp (h𝒮 U (hsub hUsub)).2.1, ite_eq_left rfl, one_mul]
      congr 1; symm
      refine Finset.sum_subset ?_ fun R hR hnot ↦ ?_
      · intro R hR
        obtain ⟨hRm, _, hnotsp⟩ := Finset.mem_filter.mp hR
        exact Finset.mem_erase.mpr ⟨fun hEq ↦ hnotsp (hEq ▸ hUsp), hRm⟩
      · obtain ⟨hne, hRm⟩ := Finset.mem_erase.mp hR
        exact hzero_rest R hRm hne hnot
    rw [hdecomp]
    have htri := abs_add_le (stdWeight k p U)
      (∑ R ∈ 𝒮_super, avgCondCoeff s_base s_res Keep p U R * stdWeight k p R)
    have h1 : 2 * (4 * (D_V : ℝ) ^ 4 * p) * |stdWeight k p U| ≤ |stdWeight k p U| := by
      nlinarith [abs_nonneg (stdWeight k p U)]
    linarith
  · have hdecomp : condWeight s_base s_res Keep p 𝒮_sub (stdWeight k p) U =
        ∑ R ∈ 𝒮_super, avgCondCoeff s_base s_res Keep p U R * stdWeight k p R := by
      rw [condWeight_eq_sum]; symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun R hRm hnot ↦
        hzero_rest R hRm (fun hEq ↦ hUsub (hEq ▸ hRm)) hnot
    rw [hdecomp]
    have h1 : 2 * (4 * (D_V : ℝ) ^ 4 * p) * |stdWeight k p U| ≤ |stdWeight k p U| := by
      nlinarith [abs_nonneg (stdWeight k p U)]
    linarith [abs_nonneg (stdWeight k p U)]

/-- Excess-edge conditioning weight bound: if every superribbon `R ∈ 𝒮_sub` above sparse `U` has
at least `m_min ≥ 1` extra edges, then
`|condWeight 𝒮_sub (stdWeight k p) U| ≤ 2 * (4 * D_V^4 * p)^m_min * |stdWeight k p U|`. -/
theorem condWeight_sub_excess_abs_le {n D_V s_base s_res m_min : ℕ} {k p : ℝ}
    (hm : 1 ≤ m_min) (hp0 : 0 < p) (hp12 : p ≤ 1 / 2)
    (hsmall : 8 * (D_V : ℝ) ^ 4 * p ≤ 1)
    {Keep : AugRibbon n → Finset (NonDiagEdge n) → Prop}
    {𝒮 𝒮_sub : Finset (AugRibbon n)} (hsub : 𝒮_sub ⊆ 𝒮) {U : AugRibbon n}
    (hUV : U.V.card ≤ D_V)
    (h𝒮 : ∀ R ∈ 𝒮, R.toRibbon.IsProper ∧ (validResFinset Keep R).Nonempty ∧
      ∀ F ∈ validResFinset Keep R,
        F.card ≤ s_res * R.nonABVerts.card ∧
          R.toRibbon.edgeSupport \ F ⊆ edgesInside R.nonABVerts)
    (hgap : ∀ R ∈ 𝒮_sub, U.IsSubRibbon R →
      m_min ≤ R.toRibbon.edgeSupport.card - U.toRibbon.edgeSupport.card) :
    |condWeight s_base s_res Keep p 𝒮_sub (stdWeight k p) U| ≤
      2 * (4 * (D_V : ℝ) ^ 4 * p) ^ m_min * |stdWeight k p U| := by
  classical
  set 𝒮_super := 𝒮_sub.filter fun R ↦ U.IsSubRibbon R ∧ ¬ R.IsSparse (s_base + s_res)
  have hUnot : U ∉ 𝒮_sub := fun hUm ↦ by
    have hUself : U.IsSubRibbon U :=
      ⟨rfl, rfl, rfl, rfl, rfl, (h𝒮 U (hsub hUm)).1, (h𝒮 U (hsub hUm)).1, Subset.rfl⟩
    have := hgap U hUm hUself
    omega
  have hdecomp : condWeight s_base s_res Keep p 𝒮_sub (stdWeight k p) U =
      ∑ R ∈ 𝒮_super, avgCondCoeff s_base s_res Keep p U R * stdWeight k p R := by
    rw [condWeight_eq_sum]; symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun R hRm hnot ↦ ?_
    by_cases hRsp : R.IsSparse (s_base + s_res)
    · have hne : U ≠ R := fun hEq ↦ hUnot (hEq ▸ hRm)
      rw [avgCondCoeff_of_sparse hRsp (h𝒮 R (hsub hRm)).2.1, ite_eq_right hne, zero_mul]
    · have hnotSub : ¬ U.IsSubRibbon R := fun hs ↦ hnot (Finset.mem_filter.mpr ⟨hRm, hs, hRsp⟩)
      rw [avgCondCoeff_eq_zero_of_not_sub _ _ _ _ (h𝒮 R (hsub hRm)).1 hnotSub, zero_mul]
  rw [hdecomp]
  exact (congrArg abs (Finset.sum_congr (by ext R; simp [𝒮_super]) fun _ _ ↦ rfl)).trans_le
    (condWeight_super_excess_abs_le (s_base := s_base) (k := k) hm hp0 hp12 hsmall hsub hUV h𝒮
      (fun R hR hs _ ↦ hgap R hR hs))

/-! ### Section 3: Shared scalar helpers (`stdWeight`, `cBase`, Frobenius-Markov) -/

/-- Nonnegativity and exponential upper bound for `stdWeight k p U`. -/
theorem stdWeight_nonneg_and_le {n d : ℕ} {k p M_m : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hk : 0 ≤ k)
    (hMm_ge1 : 1 ≤ M_m) (hMm : ((1 - p)⁻¹) ^ (2 * d : ℝ) ≤ M_m)
    {U : AugRibbon n} (hAd : U.A.card ≤ d) (hBd : U.B.card ≤ d) :
    0 ≤ stdWeight k p U ∧
      stdWeight k p U ≤ M_m ^ (2 * (AugShape.ofRibbon U).vertexExcess) *
        ((k / (n : ℝ)) ^ (AugShape.ofRibbon U).vertexExcess *
          (Real.sqrt (p / (1 - p))) ^ U.E.card) := by
  have hm_nn : 0 ≤ AugRibbon.mFactor p U.toRibbon := by
    simp only [AugRibbon.mFactor_eq]; exact Real.rpow_nonneg (inv_nonneg.mpr (by linarith)) _
  have hc_eq : ribbonCoeff k p U.toRibbon =
      (k / (n : ℝ)) ^ (AugShape.ofRibbon U).vertexExcess *
        (Real.sqrt (p / (1 - p))) ^ U.E.card := by
    rw [ofRibbon_vertexExcess U]; rfl
  have hc_nn : 0 ≤ ribbonCoeff k p U.toRibbon := by rw [hc_eq]; positivity
  have hnab_le : ((U.V \ (U.A ∩ U.B)).card : ℝ) ≤ 2 * (AugShape.ofRibbon U).vertexExcess := by
    change (U.nonABVerts.card : ℝ) ≤ _
    rw [← ofRibbon_nonABVerts_card U]
    linarith [(AugShape.ofRibbon U).vertexExcess_ge.2]
  have hm_le : AugRibbon.mFactor p U.toRibbon ≤
      M_m ^ (2 * (AugShape.ofRibbon U).vertexExcess) := by
    calc AugRibbon.mFactor p U.toRibbon
        ≤ (((1 - p)⁻¹) ^ (2 * d : ℝ)) ^ ((U.V \ (U.A ∩ U.B)).card : ℝ) :=
          AugRibbon.mFactor_le hp0.le hp1 U.toRibbon hAd hBd
      _ ≤ M_m ^ ((U.V \ (U.A ∩ U.B)).card : ℝ) :=
          Real.rpow_le_rpow (by positivity) hMm (Nat.cast_nonneg _)
      _ ≤ M_m ^ (2 * (AugShape.ofRibbon U).vertexExcess) :=
          Real.rpow_le_rpow_of_exponent_le hMm_ge1 hnab_le
  refine ⟨mul_nonneg hm_nn hc_nn, ?_⟩
  simp only [stdWeight_eq]; rw [hc_eq]
  exact mul_le_mul_of_nonneg_right hm_le (by positivity)

/-- Nonnegativity of `stdWeight k p U` for any augmented ribbon `U`. -/
theorem stdWeight_nonneg {n : ℕ} {k p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hk : 0 ≤ k)
    (U : AugRibbon n) : 0 ≤ stdWeight k p U := by
  have hm_nn : 0 ≤ AugRibbon.mFactor p U.toRibbon := by
    simp only [AugRibbon.mFactor_eq]; exact Real.rpow_nonneg (inv_nonneg.mpr (by linarith)) _
  have hc_nn : 0 ≤ ribbonCoeff k p U.toRibbon := by
    simp only [ribbonCoeff_eq]; positivity
  exact mul_nonneg hm_nn hc_nn

/-- Monotonicity of `cBase d C` in `C`. -/
theorem cBase_mono_C {d C₁ C₂ : ℕ} (h : C₁ ≤ C₂) : cBase d C₁ ≤ cBase d C₂ := by
  simp only [cBase_eq]
  have h1 : ((C₁ + 12 : ℕ) : ℝ) ≤ ((C₂ + 12 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : C₁ + 12 ≤ C₂ + 12)
  have h2 : ((2 * C₁ * d : ℕ) : ℝ) ≤ ((2 * C₂ * d : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_right d (Nat.mul_le_mul_left 2 h)
  gcongr

/-- From a second-moment Frobenius bound `√𝔼[tr(M Mᵀ)] ≤ B` with `0 < B`, Markov's inequality
gives `ℙ[(1 / ε) * B < matOpNorm (M ω)] < ε`. -/
theorem frob_markov_lt {n d : ℕ} {p B ε : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hB : 0 < B) (hε : 0 < ε)
    {M : (NonDiagEdge n → Bool) → Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ}
    (hfrob : Real.sqrt (Cslib.BitString.bernoulliAverage p fun ω ↦
      Matrix.trace (M ω * (M ω)ᵀ)) ≤ B) :
    Cslib.BitString.bernoulliAverage p (fun ω ↦
      @ite ℝ ((1 / ε) * B < matOpNorm (M ω)) (Classical.propDecidable _) (1 : ℝ) 0) < ε := by
  classical
  have hE_norm : Cslib.BitString.bernoulliAverage p (fun ω ↦ matOpNorm (M ω)) ≤
      ε * ((1 / ε) * B) := by
    have h1 : Cslib.BitString.bernoulliAverage p (fun ω ↦ matOpNorm (M ω)) ≤ B := by
      refine (bernoulliAverage_le_sqrt_sq hp0.le hp1.le fun _ ↦ matOpNorm_nonneg _).trans ?_
      refine (Real.sqrt_le_sqrt
        (Cslib.BitString.bernoulliAverage_mono hp0.le hp1.le fun ω ↦ ?_)).trans hfrob
      simpa using matOpNorm_pow_two_mul_le_trace_pow (M ω) (q := 1) le_rfl
    have h2 : ε * ((1 / ε) * B) = B := by field_simp [hε.ne']
    linarith
  exact bernoulliAverage_markov_lt hp0.le hp1.le
    (fun _ ↦ matOpNorm_nonneg _) (by positivity) hε hE_norm

end Papers.arxiv_2111_09250
