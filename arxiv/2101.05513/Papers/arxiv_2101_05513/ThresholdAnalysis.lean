module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunal Marwaha, "Local classical MAX-CUT
   algorithm outperforms $p=2$ QAOA on high-girth regular graphs", arXiv:2101.05513,
   https://arxiv.org/abs/2101.05513, DOI: https://doi.org/10.22331/q-2021-04-20-437. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_05513.ThresholdFormulas

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Multi-Step Threshold MAX-CUT Analysis on High-Girth Regular Graphs (`arXiv:2101.05513`)

This module proves the exact closed-form expectations of Section 3 (`main.tex:96-120`) and
Appendix D (`\label{sec:threshold2_analysis}`, `main.tex:640-721`) of Kunal Marwaha, *"Local
classical MAX-CUT algorithm outperforms $p=2$ QAOA on high-girth regular graphs"*
(`arXiv:2101.05513`, DOI `10.22331/q-2021-04-20-437`), building on the algorithm definitions and
formulas in `Papers.«arxiv-2101.05513».ThresholdFormulas`:

* Exact $1$-step threshold spin correlation and cut fraction on triangle-free $(n+1)$-regular
  graphs (`threshold1_edgeCorr_eq`, `threshold1_expectedCutFraction_eq`).
* Exact $2$-step threshold spin correlation and cut fraction on $(n+1)$-regular graphs of
  girth $> 5$ (Appendix D, `threshold2_edgeCorr_eq`, `threshold2_expectedCutFraction_eq`).

## Main results

* `Papers.«arxiv-2101.05513».threshold1_edgeCorr_eq`, `threshold1_expectedCutFraction_eq`:
  exact $1$-step threshold performance on triangle-free $(n+1)$-regular graphs.
* `Papers.«arxiv-2101.05513».threshold2_edgeCorr_eq`, `threshold2_expectedCutFraction_eq`:
  exact Appendix D $2$-step threshold performance on $(n+1)$-regular graphs of girth $> 5$.
-/

public section

noncomputable section

namespace Papers.arxiv_2101_05513

open Cslib.BitString Finset SimpleGraph
open scoped BigOperators

section UniformBoolEngine

/-- Predicate asserting that `f : (α → Bool) → β` depends only on coordinates in `S`. -/
private def DependsOn {α β : Type*} (S : Finset α) (f : (α → Bool) → β) : Prop :=
  ∀ z₁ z₂ : α → Bool, (∀ a ∈ S, z₁ a = z₂ a) → f z₁ = f z₂

/-- Uniform expectation over all Boolean assignments `α → Bool`. -/
private def avgBool {α : Type*} [Fintype α] [DecidableEq α] (f : (α → Bool) → ℝ) : ℝ :=
  (∑ z : α → Bool, f z) / (2 : ℝ) ^ Fintype.card α

private lemma avgBool_congr {α : Type*} [Fintype α] [DecidableEq α] {f g : (α → Bool) → ℝ}
    (h : ∀ z, f z = g z) : avgBool f = avgBool g := by
  unfold avgBool
  congr 1
  exact Finset.sum_congr rfl fun z _ ↦ h z

private lemma avgBool_const {α : Type*} [Fintype α] [DecidableEq α] (c : ℝ) :
    avgBool (fun _ : α → Bool ↦ c) = c := by
  unfold avgBool
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul]
  have h2ne : (2 : ℝ) ^ Fintype.card α ≠ 0 := by positivity
  push_cast
  field_simp [h2ne]

private lemma avgBool_add {α : Type*} [Fintype α] [DecidableEq α] (f g : (α → Bool) → ℝ) :
    avgBool (fun z ↦ f z + g z) = avgBool f + avgBool g := by
  unfold avgBool
  rw [Finset.sum_add_distrib, add_div]

private lemma avgBool_const_mul {α : Type*} [Fintype α] [DecidableEq α]
    (c : ℝ) (f : (α → Bool) → ℝ) :
    avgBool (fun z ↦ c * f z) = c * avgBool f := by
  unfold avgBool
  rw [← Finset.mul_sum, mul_div_assoc]

private lemma avgBool_mul_const {α : Type*} [Fintype α] [DecidableEq α]
    (f : (α → Bool) → ℝ) (c : ℝ) :
    avgBool (fun z ↦ f z * c) = avgBool f * c := by
  unfold avgBool
  rw [← Finset.sum_mul, div_mul_eq_mul_div]

private lemma avgBool_sum {α ι : Type*} [Fintype α] [DecidableEq α]
    (s : Finset ι) (f : ι → (α → Bool) → ℝ) :
    avgBool (fun z ↦ ∑ i ∈ s, f i z) = ∑ i ∈ s, avgBool (f i) := by
  unfold avgBool
  rw [Finset.sum_comm, Finset.sum_div]

/-- Conditioning / iterated expectation along a decidable bipartition `P` of `α`. -/
private lemma avgBool_split {α : Type*} [Fintype α] [DecidableEq α]
    (P : α → Prop) [DecidablePred P] (f : (α → Bool) → ℝ) :
    avgBool f =
      avgBool (fun z₁ : {a // P a} → Bool ↦
        avgBool (fun z₂ : {a // ¬ P a} → Bool ↦
          f (fun a ↦ if h : P a then z₁ ⟨a, h⟩ else z₂ ⟨a, h⟩))) := by
  unfold avgBool
  let e : (α → Bool) ≃ ({a // P a} → Bool) × ({a // ¬ P a} → Bool) :=
    Equiv.piEquivPiSubtypeProd P (fun _ : α ↦ Bool)
  have hsum : ∑ z : α → Bool, f z =
      ∑ p : ({a // P a} → Bool) × ({a // ¬ P a} → Bool),
        f (fun a ↦ if h : P a then p.1 ⟨a, h⟩ else p.2 ⟨a, h⟩) := by
    refine Fintype.sum_equiv e _ _ fun z ↦ ?_
    congr 1
    ext a
    by_cases h : P a <;> simp [e, h]
  rw [hsum, Fintype.sum_prod_type]
  have hcard : Fintype.card α = Fintype.card {a // P a} + Fintype.card {a // ¬ P a} := by
    have h1 := Fintype.card_subtype_compl P
    have h2 := Fintype.card_subtype_le P
    omega
  rw [hcard, pow_add, ← Finset.sum_div, div_div,
    mul_comm ((2 : ℝ) ^ Fintype.card {a // ¬ P a})]

/-- Conditioning / iterated expectation along a finset bipartition `S ⊆ α`, using the canonical
`Finset.Subtype.fintype S` instance on `{a // a ∈ S}`. -/
private lemma avgBool_split_finset {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (f : (α → Bool) → ℝ) :
    avgBool f =
      avgBool (fun z₁ : {a // a ∈ S} → Bool ↦
        avgBool (fun z₂ : {a // a ∉ S} → Bool ↦
          f (fun a ↦ if h : a ∈ S then z₁ ⟨a, h⟩ else z₂ ⟨a, h⟩))) := by
  convert avgBool_split (fun a ↦ a ∈ S) f

/-- Independence of uniform expectations for functions depending on disjoint coordinate sets. -/
private lemma avgBool_prod_of_disjoint {α : Type*} [Fintype α] [DecidableEq α]
    {S₁ S₂ : Finset α} {f₁ f₂ : (α → Bool) → ℝ}
    (hf₁ : DependsOn S₁ f₁) (hf₂ : DependsOn S₂ f₂) (hdisj : Disjoint S₁ S₂) :
    avgBool (fun z ↦ f₁ z * f₂ z) = avgBool f₁ * avgBool f₂ := by
  rw [avgBool_split_finset S₁ (fun z ↦ f₁ z * f₂ z)]
  have hinner : ∀ z₁ : {a // a ∈ S₁} → Bool,
      avgBool (fun z₂ : {a // a ∉ S₁} → Bool ↦
          f₁ (fun a ↦ if h : a ∈ S₁ then z₁ ⟨a, h⟩ else z₂ ⟨a, h⟩) *
            f₂ (fun a ↦ if h : a ∈ S₁ then z₁ ⟨a, h⟩ else z₂ ⟨a, h⟩)) =
        f₁ (fun a ↦ if h : a ∈ S₁ then z₁ ⟨a, h⟩ else false) *
          avgBool (fun z₂ : {a // a ∉ S₁} → Bool ↦
            f₂ (fun a ↦ if h : a ∈ S₁ then false else z₂ ⟨a, h⟩)) := by
    intro z₁
    have h1 : ∀ z₂ : {a // a ∉ S₁} → Bool,
        f₁ (fun a ↦ if h : a ∈ S₁ then z₁ ⟨a, h⟩ else z₂ ⟨a, h⟩) =
          f₁ (fun a ↦ if h : a ∈ S₁ then z₁ ⟨a, h⟩ else false) := by
      intro z₂
      exact hf₁ _ _ fun a ha ↦ by simp [ha]
    have h2 : ∀ z₂ : {a // a ∉ S₁} → Bool,
        f₂ (fun a ↦ if h : a ∈ S₁ then z₁ ⟨a, h⟩ else z₂ ⟨a, h⟩) =
          f₂ (fun a ↦ if h : a ∈ S₁ then false else z₂ ⟨a, h⟩) := by
      intro z₂
      exact hf₂ _ _ fun a ha ↦ by
        have ha' : a ∉ S₁ := Finset.disjoint_right.mp hdisj ha
        simp [ha']
    simp_rw [h1, h2]
    exact avgBool_const_mul _ _
  simp_rw [hinner]
  rw [avgBool_mul_const]
  have hleft : avgBool (fun z₁ : {a // a ∈ S₁} → Bool ↦
      f₁ (fun a ↦ if h : a ∈ S₁ then z₁ ⟨a, h⟩ else false)) = avgBool f₁ := by
    rw [avgBool_split_finset S₁ f₁]
    refine avgBool_congr fun z₁ ↦ ?_
    have hconst : ∀ z₂ : {a // a ∉ S₁} → Bool,
        f₁ (fun a ↦ if h : a ∈ S₁ then z₁ ⟨a, h⟩ else z₂ ⟨a, h⟩) =
          f₁ (fun a ↦ if h : a ∈ S₁ then z₁ ⟨a, h⟩ else false) :=
      fun z₂ ↦ hf₁ _ _ fun a ha ↦ by simp [ha]
    simp_rw [hconst]
    exact (avgBool_const _).symm
  have hright : avgBool (fun z₂ : {a // a ∉ S₁} → Bool ↦
      f₂ (fun a ↦ if h : a ∈ S₁ then false else z₂ ⟨a, h⟩)) = avgBool f₂ := by
    rw [avgBool_split_finset S₁ f₂]
    have hconst : ∀ z₁ : {a // a ∈ S₁} → Bool,
        avgBool (fun z₂ : {a // a ∉ S₁} → Bool ↦
            f₂ (fun a ↦ if h : a ∈ S₁ then z₁ ⟨a, h⟩ else z₂ ⟨a, h⟩)) =
          avgBool (fun z₂ : {a // a ∉ S₁} → Bool ↦
            f₂ (fun a ↦ if h : a ∈ S₁ then false else z₂ ⟨a, h⟩)) := by
      intro z₁
      refine avgBool_congr fun z₂ ↦ hf₂ _ _ fun a ha ↦ ?_
      have ha' : a ∉ S₁ := Finset.disjoint_right.mp hdisj ha
      simp [ha']
    simp_rw [hconst]
    exact (avgBool_const _).symm
  rw [hleft, hright]

private lemma dependsOn_prod {α β : Type*} [DecidableEq α] (S : Finset β)
    (dom : β → Finset α) (f : β → (α → Bool) → ℝ)
    (hf : ∀ b ∈ S, DependsOn (dom b) (f b)) :
    DependsOn (S.biUnion dom) (fun z ↦ ∏ b ∈ S, f b z) := by
  intro z₁ z₂ hz
  refine Finset.prod_congr rfl fun b hb ↦ hf b hb z₁ z₂ fun a ha ↦ ?_
  exact hz a (Finset.mem_biUnion.mpr ⟨b, hb, ha⟩)

/-- Mutual independence of a finite product of functions on pairwise-disjoint coordinate sets. -/
private lemma avgBool_prod_finset {α β : Type*} [Fintype α] [DecidableEq α]
    (S : Finset β) (dom : β → Finset α) (f : β → (α → Bool) → ℝ)
    (hf : ∀ b ∈ S, DependsOn (dom b) (f b))
    (hdisj : (S : Set β).PairwiseDisjoint dom) :
    avgBool (fun z ↦ ∏ b ∈ S, f b z) = ∏ b ∈ S, avgBool (f b) := by
  classical
  induction S using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty]
    exact avgBool_const 1
  | @insert b₀ s hb₀ ih =>
    have hf_s : ∀ b ∈ s, DependsOn (dom b) (f b) :=
      fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    have hdisj_s : (s : Set β).PairwiseDisjoint dom :=
      hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert b₀ s))
    have hdisj_b₀ : Disjoint (dom b₀) (s.biUnion dom) := by
      rw [Finset.disjoint_biUnion_right]
      intro b hb
      have hne : b₀ ≠ b := fun h ↦ hb₀ (h ▸ hb)
      exact hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self b₀ s))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hb)) hne
    simp_rw [Finset.prod_insert hb₀]
    rw [avgBool_prod_of_disjoint (hf b₀ (Finset.mem_insert_self b₀ s))
      (dependsOn_prod s dom f hf_s) hdisj_b₀, ih hf_s hdisj_s]

/-- Indicator product checking whether the set of `b ∈ S` with `E b z = true` equals `T`. -/
private def matchInd {α β : Type*} [DecidableEq β] (S T : Finset β)
    (E : β → (α → Bool) → Bool) (z : α → Bool) : ℝ :=
  ∏ b ∈ S, if b ∈ T then (if E b z then 1 else 0) else (if E b z then 0 else 1)

private lemma matchInd_eq_ite {α β : Type*} [DecidableEq β] {S T : Finset β}
    (hTS : T ⊆ S) (E : β → (α → Bool) → Bool) (z : α → Bool) :
    matchInd S T E z = if S.filter (fun b ↦ E b z = true) = T then 1 else 0 := by
  unfold matchInd
  split_ifs with h
  · refine Finset.prod_eq_one fun b hb ↦ ?_
    have hiff : b ∈ T ↔ E b z = true := by
      rw [← h, Finset.mem_filter]
      exact ⟨fun h' ↦ h'.2, fun h' ↦ ⟨hb, h'⟩⟩
    by_cases hbT : b ∈ T
    · simp [hbT, hiff.mp hbT]
    · have hE : E b z = false := by
        cases hval : E b z
        · rfl
        · exact absurd (hiff.mpr hval) hbT
      simp [hbT, hE]
  · have hex : ∃ b ∈ S, (b ∈ T ∧ E b z = false) ∨ (b ∉ T ∧ E b z = true) := by
      by_contra hall
      push Not at hall
      apply h
      ext b
      rw [Finset.mem_filter]
      constructor
      · intro ⟨hbS, hEb⟩
        by_contra hbT
        exact (hall b hbS).2 hbT hEb
      · intro hbT
        have hbS : b ∈ S := hTS hbT
        refine ⟨hbS, ?_⟩
        cases hval : E b z
        · exact absurd hval ((hall b hbS).1 hbT)
        · rfl
    rcases hex with ⟨b, hbS, ⟨hbT, hEb⟩ | ⟨hbT, hEb⟩⟩
    · exact Finset.prod_eq_zero hbS (by simp [hbT, hEb])
    · exact Finset.prod_eq_zero hbS (by simp [hbT, hEb])

private lemma dependsOn_matchInd {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S T : Finset β) (dom : β → Finset α) (E : β → (α → Bool) → Bool)
    (hE : ∀ b ∈ S, DependsOn (dom b) (E b)) :
    DependsOn (S.biUnion dom) (matchInd S T E) := by
  refine dependsOn_prod S dom _ fun b hb z₁ z₂ hz ↦ ?_
  have hEq : E b z₁ = E b z₂ := hE b hb z₁ z₂ hz
  simp [hEq]

private lemma avgBool_matchInd {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    {S T : Finset β} (hTS : T ⊆ S) (dom : β → Finset α) (E : β → (α → Bool) → Bool)
    {p : ℝ} (hE : ∀ b ∈ S, DependsOn (dom b) (E b))
    (hprob : ∀ b ∈ S, avgBool (fun z ↦ if E b z then (1 : ℝ) else 0) = p)
    (hdisj : (S : Set β).PairwiseDisjoint dom) :
    avgBool (matchInd S T E) = p ^ T.card * (1 - p) ^ (S.card - T.card) := by
  unfold matchInd
  rw [avgBool_prod_finset S dom _ (fun b hb z₁ z₂ hz ↦ by simp [hE b hb z₁ z₂ hz]) hdisj]
  have hfac : ∀ b ∈ S,
      avgBool (fun z ↦ if b ∈ T then (if E b z then (1 : ℝ) else 0)
        else (if E b z then 0 else 1)) = if b ∈ T then p else 1 - p := by
    intro b hb
    by_cases hbT : b ∈ T
    · simp only [hbT, ↓reduceIte]
      exact hprob b hb
    · simp only [hbT, ↓reduceIte]
      have h1 : (fun z ↦ if E b z = true then (0 : ℝ) else 1) =
          fun z ↦ 1 + (-1) * (if E b z = true then (1 : ℝ) else 0) := by
        ext z; cases E b z <;> norm_num
      rw [h1, avgBool_add, avgBool_const, avgBool_const_mul, hprob b hb]
      ring
  rw [Finset.prod_congr rfl hfac, Finset.prod_ite]
  have h1 : S.filter (fun b ↦ b ∈ T) = T := by
    ext b; simp only [Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hTS h, h⟩⟩
  have h2 : (S.filter (fun b ↦ b ∉ T)).card = S.card - T.card := by
    rw [show S.filter (fun b ↦ b ∉ T) = S \ T by ext b; simp [Finset.mem_sdiff],
      Finset.card_sdiff_of_subset hTS]
  rw [h1, Finset.prod_const, Finset.prod_const, h2]

private lemma sum_powerset_by_card {β : Type*} (S : Finset β) (f : ℕ → ℝ) :
    ∑ T ∈ S.powerset, f T.card =
      ∑ l ∈ range (S.card + 1), (S.card.choose l : ℝ) * f l := by
  classical
  have hmaps : ∀ T ∈ S.powerset, T.card ∈ range (S.card + 1) := by
    intro T hT
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact Finset.card_le_card (Finset.mem_powerset.mp hT)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hfilt : S.powerset.filter (fun T ↦ T.card = l) = S.powersetCard l := by
    ext T; simp [Finset.mem_powersetCard]
  rw [hfilt]
  have hconst : ∀ T ∈ S.powersetCard l, f T.card = f l :=
    fun T hT ↦ by rw [(Finset.mem_powersetCard.mp hT).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]

/-- Independent-indicator binomial expectation for a single family of events on pairwise-disjoint
coordinate sets. -/
private lemma avgBool_count_indicators {α β : Type*} [Fintype α] [DecidableEq α]
    (S : Finset β) (dom : β → Finset α) (E : β → (α → Bool) → Bool) {p : ℝ}
    (hE : ∀ b ∈ S, DependsOn (dom b) (E b))
    (hprob : ∀ b ∈ S, avgBool (fun z ↦ if E b z then (1 : ℝ) else 0) = p)
    (hdisj : (S : Set β).PairwiseDisjoint dom) (g : ℕ → ℝ) :
    avgBool (fun z ↦ g (S.filter (fun b ↦ E b z = true)).card) =
      ∑ l ∈ range (S.card + 1), binomWeight p S.card l * g l := by
  classical
  have hexpand : ∀ z : α → Bool,
      g (S.filter (fun b ↦ E b z = true)).card =
        ∑ T ∈ S.powerset, matchInd S T E z * g T.card := by
    intro z
    have hmem : S.filter (fun b ↦ E b z = true) ∈ S.powerset :=
      Finset.mem_powerset.mpr (Finset.filter_subset _ S)
    rw [Finset.sum_eq_single (S.filter (fun b ↦ E b z = true))]
    · rw [matchInd_eq_ite (Finset.filter_subset _ S)]; simp
    · intro T hT hne
      rw [matchInd_eq_ite (Finset.mem_powerset.mp hT)]; simp [Ne.symm hne]
    · intro hnot; exact absurd hmem hnot
  simp_rw [hexpand]
  rw [avgBool_sum]
  have hterm : ∀ T ∈ S.powerset,
      avgBool (fun z ↦ matchInd S T E z * g T.card) =
        p ^ T.card * (1 - p) ^ (S.card - T.card) * g T.card := by
    intro T hT
    rw [avgBool_mul_const,
      avgBool_matchInd (Finset.mem_powerset.mp hT) dom E hE hprob hdisj]
  rw [Finset.sum_congr rfl hterm,
    sum_powerset_by_card S (fun l ↦ p ^ l * (1 - p) ^ (S.card - l) * g l)]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [binomWeight_eq]
  ring

/-- Independent-indicator joint binomial expectation for two disjoint families of events on
mutually pairwise-disjoint coordinate sets. -/
private lemma avgBool_two_counts {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    (S₁ S₂ : Finset β) (hSdisj : Disjoint S₁ S₂)
    (dom : β → Finset α) (E : β → (α → Bool) → Bool) {p₁ p₂ : ℝ}
    (hE : ∀ b ∈ S₁ ∪ S₂, DependsOn (dom b) (E b))
    (hp₁ : ∀ b ∈ S₁, avgBool (fun z ↦ if E b z then (1 : ℝ) else 0) = p₁)
    (hp₂ : ∀ b ∈ S₂, avgBool (fun z ↦ if E b z then (1 : ℝ) else 0) = p₂)
    (hdisj : ((S₁ ∪ S₂ : Finset β) : Set β).PairwiseDisjoint dom)
    (g : ℕ → ℕ → ℝ) :
    avgBool (fun z ↦
        g (S₁.filter (fun b ↦ E b z = true)).card (S₂.filter (fun b ↦ E b z = true)).card) =
      ∑ l ∈ range (S₁.card + 1), ∑ r ∈ range (S₂.card + 1),
        binomWeight p₁ S₁.card l * binomWeight p₂ S₂.card r * g l r := by
  have hexpand : ∀ z : α → Bool,
      g (S₁.filter (fun b ↦ E b z = true)).card (S₂.filter (fun b ↦ E b z = true)).card =
        ∑ T₁ ∈ S₁.powerset, ∑ T₂ ∈ S₂.powerset,
          (matchInd S₁ T₁ E z * matchInd S₂ T₂ E z) * g T₁.card T₂.card := by
    intro z
    have hmem₁ : S₁.filter (fun b ↦ E b z = true) ∈ S₁.powerset :=
      Finset.mem_powerset.mpr (Finset.filter_subset _ S₁)
    have hmem₂ : S₂.filter (fun b ↦ E b z = true) ∈ S₂.powerset :=
      Finset.mem_powerset.mpr (Finset.filter_subset _ S₂)
    rw [Finset.sum_eq_single (S₁.filter (fun b ↦ E b z = true))]
    · rw [Finset.sum_eq_single (S₂.filter (fun b ↦ E b z = true))]
      · rw [matchInd_eq_ite (Finset.filter_subset _ S₁),
          matchInd_eq_ite (Finset.filter_subset _ S₂)]
        simp
      · intro T₂ hT₂ hne₂
        rw [matchInd_eq_ite (Finset.mem_powerset.mp hT₂)]
        simp [Ne.symm hne₂]
      · intro hnot; exact absurd hmem₂ hnot
    · intro T₁ hT₁ hne₁
      refine Finset.sum_eq_zero fun T₂ _ ↦ ?_
      rw [matchInd_eq_ite (Finset.mem_powerset.mp hT₁)]
      simp [Ne.symm hne₁]
    · intro hnot; exact absurd hmem₁ hnot
  simp_rw [hexpand]
  rw [avgBool_sum]
  have hE₁ : ∀ b ∈ S₁, DependsOn (dom b) (E b) :=
    fun b hb ↦ hE b (Finset.mem_union_left S₂ hb)
  have hE₂ : ∀ b ∈ S₂, DependsOn (dom b) (E b) :=
    fun b hb ↦ hE b (Finset.mem_union_right S₁ hb)
  have hdisj₁ : (S₁ : Set β).PairwiseDisjoint dom :=
    hdisj.subset (Finset.coe_subset.mpr Finset.subset_union_left)
  have hdisj₂ : (S₂ : Set β).PairwiseDisjoint dom :=
    hdisj.subset (Finset.coe_subset.mpr Finset.subset_union_right)
  have hUdisj : Disjoint (S₁.biUnion dom) (S₂.biUnion dom) := by
    rw [Finset.disjoint_biUnion_left]
    intro b₁ hb₁
    rw [Finset.disjoint_biUnion_right]
    intro b₂ hb₂
    have hne : b₁ ≠ b₂ := fun h ↦ Finset.disjoint_left.mp hSdisj hb₁ (h ▸ hb₂)
    exact hdisj (Finset.mem_coe.mpr (Finset.mem_union_left S₂ hb₁))
      (Finset.mem_coe.mpr (Finset.mem_union_right S₁ hb₂)) hne
  have houter : ∀ T₁ ∈ S₁.powerset,
      avgBool (fun z ↦ ∑ T₂ ∈ S₂.powerset,
          (matchInd S₁ T₁ E z * matchInd S₂ T₂ E z) * g T₁.card T₂.card) =
        p₁ ^ T₁.card * (1 - p₁) ^ (S₁.card - T₁.card) *
          ∑ r ∈ range (S₂.card + 1), binomWeight p₂ S₂.card r * g T₁.card r := by
    intro T₁ hT₁
    rw [avgBool_sum]
    have hinner : ∀ T₂ ∈ S₂.powerset,
        avgBool (fun z ↦
            (matchInd S₁ T₁ E z * matchInd S₂ T₂ E z) * g T₁.card T₂.card) =
          p₁ ^ T₁.card * (1 - p₁) ^ (S₁.card - T₁.card) *
            (p₂ ^ T₂.card * (1 - p₂) ^ (S₂.card - T₂.card) * g T₁.card T₂.card) := by
      intro T₂ hT₂
      rw [avgBool_mul_const,
        avgBool_prod_of_disjoint (dependsOn_matchInd S₁ T₁ dom E hE₁)
          (dependsOn_matchInd S₂ T₂ dom E hE₂) hUdisj,
        avgBool_matchInd (Finset.mem_powerset.mp hT₁) dom E hE₁ hp₁ hdisj₁,
        avgBool_matchInd (Finset.mem_powerset.mp hT₂) dom E hE₂ hp₂ hdisj₂]
      ring
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum,
      sum_powerset_by_card S₂ (fun r ↦ p₂ ^ r * (1 - p₂) ^ (S₂.card - r) * g T₁.card r)]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [binomWeight_eq]; ring
  rw [Finset.sum_congr rfl houter,
    sum_powerset_by_card S₁ (fun l ↦
      p₁ ^ l * (1 - p₁) ^ (S₁.card - l) *
        ∑ r ∈ range (S₂.card + 1), binomWeight p₂ S₂.card r * g l r)]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [binomWeight_eq, binomWeight_eq]; ring

/-- Uniform expectation of `g (#{v ∈ S | z v = target})` for a single subset `S : Finset α`
(the special case `p = 1/2`, `dom v = {v}`). -/
private lemma avgBool_count_eq {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (target : Bool) (g : ℕ → ℝ) :
    avgBool (fun z : α → Bool ↦ g (S.filter (fun v ↦ z v = target)).card) =
      ∑ k ∈ range (S.card + 1), binomProb S.card k * g k := by
  have hE : ∀ v ∈ S,
      DependsOn ({v} : Finset α) (fun z : α → Bool ↦ decide (z v = target)) := by
    intro v _ z₁ z₂ hz
    simp [hz v (Finset.mem_singleton_self v)]
  have hprob : ∀ v ∈ S,
      avgBool (fun z : α → Bool ↦ if decide (z v = target) then (1 : ℝ) else 0) = 1 / 2 := by
    intro v _
    rw [avgBool_split (fun a ↦ a = v)]
    have hstep : ∀ z₁ : {a // a = v} → Bool,
        avgBool (fun z₂ : {a // ¬ a = v} → Bool ↦
            if decide ((fun a ↦ if h : a = v then z₁ ⟨a, h⟩ else z₂ ⟨a, h⟩) v = target) = true
            then (1 : ℝ) else 0) =
          if z₁ ⟨v, rfl⟩ = target then 1 else 0 := by
      intro z₁
      dsimp only
      simp only [↓reduceDIte, decide_eq_true_eq]
      exact avgBool_const (α := {a // ¬ a = v}) (if z₁ ⟨v, rfl⟩ = target then (1 : ℝ) else 0)
    unfold avgBool at hstep ⊢
    dsimp only at hstep ⊢
    rw [Finset.sum_congr rfl (fun z₁ _ ↦ hstep z₁)]
    let e : ({a // a = v} → Bool) ≃ Bool :=
      { toFun := fun f ↦ f ⟨v, rfl⟩
        invFun := fun b _ ↦ b
        left_inv := fun f ↦ by ext ⟨a, ha⟩; subst ha; rfl
        right_inv := fun _ ↦ rfl }
    have hsum :
        (∑ z₁ ∈ (@Finset.univ ({a // a = v} → Bool)
            (@Pi.instFintype _ _ _ (Subtype.fintype (fun a ↦ a = v)) _)),
          if z₁ ⟨v, rfl⟩ = target then (1 : ℝ) else 0) =
          ∑ b : Bool, if b = target then (1 : ℝ) else 0 := by
      convert Fintype.sum_equiv e _
        (fun b : Bool ↦ if b = target then (1 : ℝ) else 0) (fun _ ↦ rfl)
    have hcard : @Fintype.card {a // a = v} (Subtype.fintype (fun a ↦ a = v)) = 1 :=
      @Fintype.card_eq_one_iff {a // a = v} (Subtype.fintype (fun a ↦ a = v)) |>.mpr
        ⟨⟨v, rfl⟩, fun ⟨a, ha⟩ ↦ Subtype.ext ha⟩
    rw [hsum, hcard, pow_one, Fintype.sum_bool]
    cases target <;> norm_num
  have hdisj : (S : Set α).PairwiseDisjoint (fun v ↦ ({v} : Finset α)) := by
    intro a _ b _ hab
    exact Finset.disjoint_singleton.mpr hab
  have hmain := avgBool_count_indicators S (fun v ↦ ({v} : Finset α))
    (fun v z ↦ decide (z v = target)) hE hprob hdisj g
  have hfilt : ∀ z : α → Bool,
      S.filter (fun v ↦ decide (z v = target) = true) = S.filter (fun v ↦ z v = target) := by
    intro z; ext v; simp
  simp_rw [hfilt] at hmain
  rw [hmain]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hle : k ≤ S.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [binomWeight_eq, binomProb_eq]
  have hhalf : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
  have hpow : (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (S.card - k) = ((2 : ℝ) ^ S.card)⁻¹ := by
    rw [← pow_add, Nat.add_sub_of_le hle, one_div, inv_pow]
  rw [hhalf, div_eq_mul_inv]
  linear_combination (S.card.choose k : ℝ) * g k * hpow

/-- Single-step spin identity:
`signVal (thresholdStep G τ z i) = signVal (z i) * threshFn τ k`. -/
private lemma signVal_thresholdStep {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (τ : ℕ) (z : V → Bool) (i : V) :
    signVal (thresholdStep G τ z i) =
      signVal (z i) * threshFn τ ((G.neighborFinset i).filter (fun w ↦ z w = z i)).card := by
  rw [thresholdStep_apply, threshFn_eq]
  split_ifs with h
  · rw [signVal_not]; ring
  · ring

/-- Neighbor-count split around an edge `u ~ v`: separates `v` from `otherNeighbors G u v`. -/
private lemma card_neighbor_agree_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v) (z : V → Bool) :
    ((G.neighborFinset u).filter (fun w ↦ z w = z u)).card =
      ((otherNeighbors G u v).filter (fun w ↦ z w = z u)).card +
        if z v = z u then 1 else 0 := by
  have hsplit : G.neighborFinset u = insert v (otherNeighbors G u v) := by
    ext w
    simp only [G.mem_neighborFinset, Finset.mem_insert, mem_otherNeighbors]
    by_cases hwv : w = v
    · subst hwv; simp [huv]
    · simp [hwv]
  have hvnot : v ∉ otherNeighbors G u v := by
    simp [mem_otherNeighbors]
  rw [hsplit, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp [hvnot])]
  · simp

end UniformBoolEngine

section Threshold1Analysis

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **1-Step Threshold Spin Correlation on Triangle-Free Regular Graphs** (`main.tex:96-100`):
for any $(n+1)$-regular graph $G$ with girth $> 3$ (`(3 : ℕ∞) < G.egirth`) and edge `u ~ v`,
the expected spin correlation after one threshold step with threshold `τ` equals
`threshold1CorrFormula n τ`. -/
theorem threshold1_edgeCorr_eq {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ}
    (hreg : G.IsRegularOfDegree (n + 1)) (hg : (3 : ℕ∞) < G.egirth)
    {u v : V} (huv : G.Adj u v) (τ : ℕ) :
    thresholdEdgeCorr G [τ] u v = threshold1CorrFormula n τ := by
  rw [thresholdEdgeCorr_eq]
  simp only [thresholdRun_cons, thresholdRun_nil]
  change avgBool (fun z : V → Bool ↦
      signVal (thresholdStep G τ z u) * signVal (thresholdStep G τ z v)) =
    threshold1CorrFormula n τ
  let A : Finset V := otherNeighbors G u v
  let B : Finset V := otherNeighbors G v u
  have hAcard : A.card = n := by simpa using card_otherNeighbors hreg huv
  have hBcard : B.card = n := by simpa using card_otherNeighbors hreg huv.symm
  have hAB : Disjoint A B := disjoint_otherNeighbors hg huv
  have huA : u ∉ A := by simp [A, mem_otherNeighbors]
  have hvA : v ∉ A := by simp [A, mem_otherNeighbors]
  have huB : u ∉ B := by simp [B, mem_otherNeighbors]
  have hvB : v ∉ B := by simp [B, mem_otherNeighbors]
  -- Condition on the initial spins of {u, v}
  rw [avgBool_split (fun a ↦ a = u ∨ a = v)]
  have hinner : ∀ z₁ : {a // a = u ∨ a = v} → Bool,
      avgBool (fun z₂ : {a // ¬(a = u ∨ a = v)} → Bool ↦
          let z : V → Bool := fun a ↦ if h : a = u ∨ a = v then z₁ ⟨a, h⟩ else z₂ ⟨a, h⟩
          signVal (thresholdStep G τ z u) * signVal (thresholdStep G τ z v)) =
        let bu := z₁ ⟨u, Or.inl rfl⟩
        let bv := z₁ ⟨v, Or.inr rfl⟩
        signVal bu * signVal bv *
          (∑ k ∈ range (n + 1), binomProb n k *
            threshFn τ (k + if bv = bu then 1 else 0)) *
          (∑ r ∈ range (n + 1), binomProb n r *
            threshFn τ (r + if bu = bv then 1 else 0)) := by
    intro z₁
    let bu := z₁ ⟨u, Or.inl rfl⟩
    let bv := z₁ ⟨v, Or.inr rfl⟩
    let A' : Finset {a // ¬(a = u ∨ a = v)} := A.subtype (fun a ↦ ¬(a = u ∨ a = v))
    let B' : Finset {a // ¬(a = u ∨ a = v)} := B.subtype (fun a ↦ ¬(a = u ∨ a = v))
    have hA'card : A'.card = n := by
      have hc : A'.card = A.card := Finset.card_bij (fun w _ ↦ w.1)
        (fun _ hw ↦ Finset.mem_subtype.mp hw) (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun w hw ↦ ⟨⟨w, fun h ↦ h.elim (fun h ↦ huA (h ▸ hw)) (fun h ↦ hvA (h ▸ hw))⟩,
          Finset.mem_subtype.mpr hw, rfl⟩)
      rw [hc, hAcard]
    have hB'card : B'.card = n := by
      have hc : B'.card = B.card := Finset.card_bij (fun w _ ↦ w.1)
        (fun _ hw ↦ Finset.mem_subtype.mp hw) (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun w hw ↦ ⟨⟨w, fun h ↦ h.elim (fun h ↦ huB (h ▸ hw)) (fun h ↦ hvB (h ▸ hw))⟩,
          Finset.mem_subtype.mpr hw, rfl⟩)
      rw [hc, hBcard]
    have hA'B' : Disjoint A' B' := by
      rw [Finset.disjoint_left]
      intro w hwA hwB
      exact Finset.disjoint_left.mp hAB (Finset.mem_subtype.mp hwA) (Finset.mem_subtype.mp hwB)
    have hrew : ∀ z₂ : {a // ¬(a = u ∨ a = v)} → Bool,
        let z : V → Bool := fun a ↦ if h : a = u ∨ a = v then z₁ ⟨a, h⟩ else z₂ ⟨a, h⟩
        signVal (thresholdStep G τ z u) * signVal (thresholdStep G τ z v) =
          (signVal bu * signVal bv) *
            (threshFn τ ((A'.filter (fun w ↦ z₂ w = bu)).card + if bv = bu then 1 else 0) *
              threshFn τ ((B'.filter (fun w ↦ z₂ w = bv)).card + if bu = bv then 1 else 0)) := by
      intro z₂
      dsimp only
      set z : V → Bool := fun a ↦ if h : a = u ∨ a = v then z₁ ⟨a, h⟩ else z₂ ⟨a, h⟩
      have hzu : z u = bu := by simp [z, bu]
      have hzv : z v = bv := by simp [z, bv]
      rw [signVal_thresholdStep, signVal_thresholdStep, card_neighbor_agree_eq huv,
        card_neighbor_agree_eq huv.symm, hzu, hzv]
      have hcntA : (A.filter (fun w ↦ z w = bu)).card = (A'.filter (fun w ↦ z₂ w = bu)).card := by
        refine Finset.card_bij (fun w hw ↦ ⟨w,
          fun h ↦ h.elim (fun h ↦ huA (h ▸ (Finset.mem_filter.mp hw).1))
            (fun h ↦ hvA (h ▸ (Finset.mem_filter.mp hw).1))⟩) ?_ ?_ ?_
        · intro w hw
          rcases Finset.mem_filter.mp hw with ⟨hwA, hzw⟩
          have hnot : ¬(w = u ∨ w = v) :=
            fun h ↦ h.elim (fun h ↦ huA (h ▸ hwA)) (fun h ↦ hvA (h ▸ hwA))
          rw [Finset.mem_filter, Finset.mem_subtype]
          refine ⟨hwA, ?_⟩
          simpa [z, hnot] using hzw
        · intro w₁ _ w₂ _ h; exact congrArg Subtype.val h
        · intro ⟨w, hnot⟩ hw
          rcases Finset.mem_filter.mp hw with ⟨hwA, hzw⟩
          refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_subtype.mp hwA, by simpa [z,
            hnot] using hzw⟩,
            rfl⟩
      have hcntB : (B.filter (fun w ↦ z w = bv)).card = (B'.filter (fun w ↦ z₂ w = bv)).card := by
        refine Finset.card_bij (fun w hw ↦ ⟨w,
          fun h ↦ h.elim (fun h ↦ huB (h ▸ (Finset.mem_filter.mp hw).1))
            (fun h ↦ hvB (h ▸ (Finset.mem_filter.mp hw).1))⟩) ?_ ?_ ?_
        · intro w hw
          rcases Finset.mem_filter.mp hw with ⟨hwB, hzw⟩
          have hnot : ¬(w = u ∨ w = v) :=
            fun h ↦ h.elim (fun h ↦ huB (h ▸ hwB)) (fun h ↦ hvB (h ▸ hwB))
          rw [Finset.mem_filter, Finset.mem_subtype]
          refine ⟨hwB, ?_⟩
          simpa [z, hnot] using hzw
        · intro w₁ _ w₂ _ h; exact congrArg Subtype.val h
        · intro ⟨w, hnot⟩ hw
          rcases Finset.mem_filter.mp hw with ⟨hwB, hzw⟩
          refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_subtype.mp hwB, by simpa [z,
            hnot] using hzw⟩,
            rfl⟩
      rw [hcntA, hcntB]
      ring
    simp_rw [hrew]
    rw [avgBool_const_mul]
    have hf₁ : DependsOn A' (fun z₂ ↦
        threshFn τ ((A'.filter (fun w ↦ z₂ w = bu)).card + if bv = bu then 1 else 0)) := by
      intro a b hab
      dsimp only
      have hflt : A'.filter (fun w ↦ a w = bu) = A'.filter (fun w ↦ b w = bu) :=
        Finset.filter_congr fun w hw ↦ by simp [hab w hw]
      rw [hflt]
    have hf₂ : DependsOn B' (fun z₂ ↦
        threshFn τ ((B'.filter (fun w ↦ z₂ w = bv)).card + if bu = bv then 1 else 0)) := by
      intro a b hab
      dsimp only
      have hflt : B'.filter (fun w ↦ a w = bv) = B'.filter (fun w ↦ b w = bv) :=
        Finset.filter_congr fun w hw ↦ by simp [hab w hw]
      rw [hflt]
    rw [avgBool_prod_of_disjoint hf₁ hf₂ hA'B',
      avgBool_count_eq A' bu (fun k ↦ threshFn τ (k + if bv = bu then 1 else 0)),
      avgBool_count_eq B' bv (fun r ↦ threshFn τ (r + if bu = bv then 1 else 0)),
      hA'card, hB'card]
    ring
  simp_rw [hinner]
  -- Evaluate the average over the 4 pairs of initial spins (bu, bv)
  unfold avgBool
  dsimp only
  rw [threshold1CorrFormula_eq]
  let e : ({a // a = u ∨ a = v} → Bool) ≃ Bool × Bool :=
    { toFun := fun f ↦ (f ⟨u, Or.inl rfl⟩, f ⟨v, Or.inr rfl⟩)
      invFun := fun p ⟨a, _⟩ ↦ if a = u then p.1 else p.2
      left_inv := fun f ↦ by
        ext ⟨a, ha⟩
        rcases ha with rfl | rfl
        · simp
        · simp [huv.ne.symm]
      right_inv := fun ⟨b₁, b₂⟩ ↦ by simp [huv.ne.symm] }
  have hsum4 :
      (∑ z : {a // a = u ∨ a = v} → Bool,
        signVal (z ⟨u, Or.inl rfl⟩) * signVal (z ⟨v, Or.inr rfl⟩) *
          (∑ k ∈ range (n + 1),
            binomProb n k *
              threshFn τ (k + if z ⟨v, Or.inr rfl⟩ = z ⟨u, Or.inl rfl⟩ then 1 else 0)) *
          (∑ r ∈ range (n + 1),
            binomProb n r *
              threshFn τ (r + if z ⟨u, Or.inl rfl⟩ = z ⟨v, Or.inr rfl⟩ then 1 else 0))) =
        ∑ p : Bool × Bool,
          signVal p.1 * signVal p.2 *
            (∑ k ∈ range (n + 1), binomProb n k * threshFn τ (k + if p.2 = p.1 then 1 else 0)) *
            (∑ r ∈ range (n + 1), binomProb n r * threshFn τ (r + if p.1 = p.2 then 1 else 0)) :=
    Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
  rw [hsum4]
  have hcard2 : Fintype.card {a // a = u ∨ a = v} = 2 := by
    rw [Fintype.card_congr (Equiv.subtypeEquivRight (fun a ↦ by rfl))]
    have hset : ({a : V | a = u ∨ a = v} : Set V) = ↑({u, v} : Finset V) := by
      ext a; simp
    have hcard_eq : Fintype.card {a // a = u ∨ a = v} = ({u, v} : Finset V).card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr
        ⟨fun ⟨a, ha⟩ ↦ ⟨a, by simpa using ha⟩, fun ⟨a, ha⟩ ↦ ⟨a, by simpa using ha⟩,
          fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [hcard_eq, Finset.card_pair huv.ne]
  rw [hcard2, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  simp only [signVal_false, signVal_true, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true,
    add_zero]
  ring

/-- **1-Step Threshold Expected Cut Fraction on Triangle-Free Regular Graphs**
(`main.tex:96-100`). -/
theorem threshold1_expectedCutFraction_eq {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ}
    (hreg : G.IsRegularOfDegree (n + 1)) (hg : (3 : ℕ∞) < G.egirth)
    (hE : G.edgeFinset.Nonempty) (τ : ℕ) :
    thresholdExpectedCutFraction G [τ] = threshold1CutFractionFormula n τ := by
  refine thresholdExpectedCutFraction_eq_of_const [τ] ?_ hE
  intro u v huv
  rw [thresholdEdgeCutProb_eq_half_sub_half_corr, threshold1_edgeCorr_eq hreg hg huv τ,
    threshold1CutFractionFormula_eq]

end Threshold1Analysis

section Threshold2Analysis

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma pPlus_eq_prob_agree {n τ₁ : ℕ} :
    pPlus n τ₁ =
      ∑ m ∈ range (n + 1), binomProb n m * (if m + 1 < τ₁ then (1 : ℝ) else 0) := by
  rw [pPlus_eq, z1Plus_eq]
  have hsum1 : ∑ m ∈ range (n + 1), binomProb n m = 1 := by
    simp_rw [binomProb_eq]
    rw [← Finset.sum_div]
    have hnat : ∑ m ∈ range (n + 1), n.choose m = 2 ^ n := Nat.sum_range_choose n
    have hreal : (∑ m ∈ range (n + 1), (n.choose m : ℝ)) = (2 : ℝ) ^ n := by
      exact_mod_cast hnat
    rw [hreal, div_self (by positivity)]
  conv_lhs => rw [← hsum1]
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [threshFn_eq]
  split_ifs with h1 h2
  · omega
  · ring
  · ring
  · omega

private lemma pMinus_eq_prob_agree {n τ₁ : ℕ} :
    pMinus n τ₁ =
      ∑ m ∈ range (n + 1), binomProb n m * (if τ₁ ≤ m then (1 : ℝ) else 0) := by
  rw [pMinus_eq, z1Minus_eq]
  have hsum1 : ∑ m ∈ range (n + 1), binomProb n m = 1 := by
    simp_rw [binomProb_eq]
    rw [← Finset.sum_div]
    have hnat : ∑ m ∈ range (n + 1), n.choose m = 2 ^ n := Nat.sum_range_choose n
    have hreal : (∑ m ∈ range (n + 1), (n.choose m : ℝ)) = (2 : ℝ) ^ n := by
      exact_mod_cast hnat
    rw [hreal, div_self (by positivity)]
  conv_lhs => rw [← hsum1]
  rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [threshFn_eq]
  split_ifs with h
  · ring
  · ring

/-- Single-side outer expectation lemma for the 2-step threshold algorithm: conditioned on initial
spins `z₁` on a set `R₁` containing `{u, v} ∪ otherNeighbors G u v ∪ otherNeighbors G v u` and
disjoint from all outer neighborhoods of `otherNeighbors G u v`, the step-2 spin of `u` depends
only on the outer neighborhoods of `otherNeighbors G u v` and has outer average equal to
`z2Side n τ₁ τ₂ k zu1 (signVal bu) zv1`. -/
private lemma threshold2_side_avg {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ}
    (hreg : G.IsRegularOfDegree (n + 1)) (hg4 : (4 : ℕ∞) < G.egirth)
    {u v : V} (huv : G.Adj u v) (τ₁ τ₂ : ℕ) (R₁ : Finset V)
    (huR₁ : u ∈ R₁) (hvR₁ : v ∈ R₁)
    (hAsubR₁ : otherNeighbors G u v ⊆ R₁) (hBsubR₁ : otherNeighbors G v u ⊆ R₁)
    (houter : ∀ w ∈ otherNeighbors G u v, ∀ y ∈ otherNeighbors G w u, y ∉ R₁)
    (z₁ : {a // a ∈ R₁} → Bool) :
    let A := otherNeighbors G u v
    let B := otherNeighbors G v u
    let zExt : ({a // a ∉ R₁} → Bool) → (V → Bool) :=
      fun z₂ a ↦ if h : a ∈ R₁ then z₁ ⟨a, h⟩ else z₂ ⟨a, h⟩
    let bu := z₁ ⟨u, huR₁⟩
    let bv := z₁ ⟨v, hvR₁⟩
    let k := (A.filter (fun w ↦ (if h : w ∈ R₁ then z₁ ⟨w, h⟩ else false) = bu)).card
    let u' := (B.filter (fun x ↦ (if h : x ∈ R₁ then z₁ ⟨x, h⟩ else false) = bv)).card
    let zu1 := signVal bu * threshFn τ₁ (k + if bv = bu then 1 else 0)
    let zv1 := signVal bv * threshFn τ₁ (u' + if bu = bv then 1 else 0)
    let domA : V → Finset {a // a ∉ R₁} :=
      fun w ↦ (otherNeighbors G w u).subtype (fun a ↦ a ∉ R₁)
    DependsOn (A.biUnion domA) (fun z₂ ↦
        signVal (thresholdStep G τ₂ (thresholdStep G τ₁ (zExt z₂)) u)) ∧
      avgBool (fun z₂ ↦
          signVal (thresholdStep G τ₂ (thresholdStep G τ₁ (zExt z₂)) u)) =
        z2Side n τ₁ τ₂ k zu1 (signVal bu) zv1 := by
  dsimp only
  let A := otherNeighbors G u v
  let B := otherNeighbors G v u
  let zExt : ({a // a ∉ R₁} → Bool) → (V → Bool) :=
    fun z₂ a ↦ if h : a ∈ R₁ then z₁ ⟨a, h⟩ else z₂ ⟨a, h⟩
  let bu := z₁ ⟨u, huR₁⟩
  let bv := z₁ ⟨v, hvR₁⟩
  let A_ag := A.filter (fun w ↦ (if h : w ∈ R₁ then z₁ ⟨w, h⟩ else false) = bu)
  let A_dis := A.filter (fun w ↦ (if h : w ∈ R₁ then z₁ ⟨w, h⟩ else false) ≠ bu)
  let B_ag := B.filter (fun x ↦ (if h : x ∈ R₁ then z₁ ⟨x, h⟩ else false) = bv)
  have hAcard : A.card = n := by simpa using card_otherNeighbors hreg huv
  have hA_disj : Disjoint A_ag A_dis :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hA_union : A_ag ∪ A_dis = A := by
    ext w
    by_cases h : (if h : w ∈ R₁ then z₁ ⟨w, h⟩ else false) = bu <;> simp [A_ag, A_dis, h]
  have hA_dis_card : A_dis.card = n - A_ag.card := by
    have := Finset.card_union_of_disjoint hA_disj
    rw [hA_union, hAcard] at this
    omega
  let domA : V → Finset {a // a ∉ R₁} :=
    fun w ↦ (otherNeighbors G w u).subtype (fun a ↦ a ∉ R₁)
  have hdomA_card : ∀ w ∈ A, (domA w).card = n := by
    intro w hw
    have hcard_sub : (domA w).card = (otherNeighbors G w u).card := by
      refine Finset.card_bij (fun y _ ↦ y.1) (fun y hy ↦ Finset.mem_subtype.mp hy)
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun y hy ↦ ⟨⟨y, houter w hw y hy⟩,
          Finset.mem_subtype.mpr hy, rfl⟩)
    rw [hcard_sub]
    have hwu : G.Adj w u := (mem_otherNeighbors.mp hw).1.symm
    simpa using card_otherNeighbors hreg hwu
  have hdomA_disj : (A : Set V).PairwiseDisjoint domA := by
    intro w₁ hw₁ w₂ hw₂ hne
    change Disjoint (domA w₁) (domA w₂)
    rw [Finset.disjoint_left]
    intro ⟨y, _⟩ hy₁ hy₂
    exact Finset.disjoint_left.mp (disjoint_outer_same_side hg4 hw₁ hw₂ hne)
      (Finset.mem_subtype.mp hy₁) (Finset.mem_subtype.mp hy₂)
  let zu1b : Bool := if τ₁ ≤ A_ag.card + if bv = bu then 1 else 0 then !bu else bu
  let zv1b : Bool := if τ₁ ≤ B_ag.card + if bu = bv then 1 else 0 then !bv else bv
  have hz1_u : ∀ z₂, thresholdStep G τ₁ (zExt z₂) u = zu1b := by
    intro z₂
    rw [thresholdStep_apply]
    have hzu : zExt z₂ u = bu := by simp [zExt, huR₁, bu]
    have hzv : zExt z₂ v = bv := by simp [zExt, hvR₁, bv]
    rw [card_neighbor_agree_eq huv, hzu, hzv]
    have hflt : A.filter (fun w ↦ zExt z₂ w = bu) = A_ag :=
      Finset.filter_congr fun w hw ↦ by simp [zExt, hAsubR₁ hw]
    rw [hflt]
  have hz1_v : ∀ z₂, thresholdStep G τ₁ (zExt z₂) v = zv1b := by
    intro z₂
    rw [thresholdStep_apply]
    have hzu : zExt z₂ u = bu := by simp [zExt, huR₁, bu]
    have hzv : zExt z₂ v = bv := by simp [zExt, hvR₁, bv]
    rw [card_neighbor_agree_eq huv.symm, hzu, hzv]
    have hflt : B.filter (fun x ↦ zExt z₂ x = bv) = B_ag :=
      Finset.filter_congr fun x hx ↦ by simp [zExt, hBsubR₁ hx]
    rw [hflt]
  let EA : V → ({a // a ∉ R₁} → Bool) → Bool :=
    fun w z₂ ↦ decide (thresholdStep G τ₁ (zExt z₂) w = bu)
  have hEA_expr : ∀ (w : V) (hw : w ∈ A), ∀ z₂,
      EA w z₂ =
        let bw := z₁ ⟨w, hAsubR₁ hw⟩
        let m := ((domA w).filter (fun y ↦ z₂ y = bw)).card
        if bw = bu then decide (m + 1 < τ₁) else decide (τ₁ ≤ m) := by
    intro w hw z₂
    dsimp only [EA]
    have hwu : G.Adj w u := (mem_otherNeighbors.mp hw).1.symm
    have hzw : zExt z₂ w = z₁ ⟨w, hAsubR₁ hw⟩ := by simp [zExt, hAsubR₁ hw]
    have hzu : zExt z₂ u = bu := by simp [zExt, huR₁, bu]
    have hcnt :
        ((otherNeighbors G w u).filter (fun y ↦ zExt z₂ y = z₁ ⟨w, hAsubR₁ hw⟩)).card =
          ((domA w).filter (fun y ↦ z₂ y = z₁ ⟨w, hAsubR₁ hw⟩)).card := by
      refine Finset.card_bij
        (fun y hy ↦ ⟨y, houter w hw y (Finset.mem_filter.mp hy).1⟩) ?_ ?_ ?_
      · intro y hy
        rcases Finset.mem_filter.mp hy with ⟨hyw, hzy⟩
        have hnot := houter w hw y hyw
        rw [Finset.mem_filter, Finset.mem_subtype]
        exact ⟨hyw, by simpa [zExt, hnot] using hzy⟩
      · intro _ _ _ _ h; exact congrArg Subtype.val h
      · intro ⟨y, hnot⟩ hy
        rcases Finset.mem_filter.mp hy with ⟨hyw, hzy⟩
        refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_subtype.mp hyw,
          by simpa [zExt, hnot] using hzy⟩, rfl⟩
    rw [thresholdStep_apply]
    rw [card_neighbor_agree_eq hwu, hzw, hzu, hcnt]
    by_cases hbw : z₁ ⟨w, hAsubR₁ hw⟩ = bu
    · simp only [hbw, ↓reduceIte]
      split_ifs with hle
      · have hnotlt : ¬ (((domA w).filter (fun y ↦ z₂ y = bu)).card + 1 < τ₁) := by omega
        simp [hnotlt]
      · have hlt : ((domA w).filter (fun y ↦ z₂ y = bu)).card + 1 < τ₁ := by omega
        simp [hlt]
    · have hbw' : bu ≠ z₁ ⟨w, hAsubR₁ hw⟩ := Ne.symm hbw
      simp only [hbw, hbw', ↓reduceIte, add_zero]
      have hnot_eq : (!z₁ ⟨w, hAsubR₁ hw⟩) = bu := by
        cases h1 : z₁ ⟨w, hAsubR₁ hw⟩ <;> cases h2 : bu <;> simp_all
      split_ifs with hle
      · simp [hle, hnot_eq]
      · simp [hle, hbw]
  have hEA_dep : ∀ w ∈ A, DependsOn (domA w) (EA w) := by
    intro w hw a b hab
    rw [hEA_expr w hw a, hEA_expr w hw b]
    dsimp only
    have hflt : (domA w).filter (fun y ↦ a y = z₁ ⟨w, hAsubR₁ hw⟩) =
        (domA w).filter (fun y ↦ b y = z₁ ⟨w, hAsubR₁ hw⟩) :=
      Finset.filter_congr fun y hy ↦ by simp [hab y hy]
    rw [hflt]
  have hEA_prob_ag : ∀ w ∈ A_ag,
      avgBool (fun z₂ ↦ if EA w z₂ then (1 : ℝ) else 0) = pPlus n τ₁ := by
    intro w hw
    have hwA : w ∈ A := (Finset.mem_filter.mp hw).1
    have hbw : z₁ ⟨w, hAsubR₁ hwA⟩ = bu := by
      simpa [hAsubR₁ hwA] using (Finset.mem_filter.mp hw).2
    have hfn : (fun z₂ ↦ if EA w z₂ = true then (1 : ℝ) else 0) =
        fun z₂ ↦ if ((domA w).filter (fun y ↦ z₂ y = bu)).card + 1 < τ₁ then 1 else 0 := by
      ext z₂; rw [hEA_expr w hwA z₂]; simp [hbw]
    rw [hfn, avgBool_count_eq (domA w) bu (fun m ↦ if m + 1 < τ₁ then (1 : ℝ) else 0),
      hdomA_card w hwA, pPlus_eq_prob_agree]
  have hEA_prob_dis : ∀ w ∈ A_dis,
      avgBool (fun z₂ ↦ if EA w z₂ then (1 : ℝ) else 0) = pMinus n τ₁ := by
    intro w hw
    have hwA : w ∈ A := (Finset.mem_filter.mp hw).1
    have hbw : z₁ ⟨w, hAsubR₁ hwA⟩ ≠ bu := by
      simpa [hAsubR₁ hwA] using (Finset.mem_filter.mp hw).2
    have hfn : (fun z₂ ↦ if EA w z₂ = true then (1 : ℝ) else 0) =
        fun z₂ ↦ if τ₁ ≤ ((domA w).filter (fun y ↦ z₂ y = z₁ ⟨w, hAsubR₁ hwA⟩)).card
          then 1 else 0 := by
      ext z₂; rw [hEA_expr w hwA z₂]; simp [hbw]
    rw [hfn, avgBool_count_eq (domA w) (z₁ ⟨w, hAsubR₁ hwA⟩)
      (fun m ↦ if τ₁ ≤ m then (1 : ℝ) else 0), hdomA_card w hwA, pMinus_eq_prob_agree]
  have hzu1_sign :
      signVal zu1b = signVal bu * threshFn τ₁ (A_ag.card + if bv = bu then 1 else 0) := by
    dsimp only [zu1b]; rw [threshFn_eq]
    split_ifs <;> simp [signVal_not]
  have hzv1_sign :
      signVal zv1b = signVal bv * threshFn τ₁ (B_ag.card + if bu = bv then 1 else 0) := by
    dsimp only [zv1b]; rw [threshFn_eq]
    split_ifs <;> simp [signVal_not]
  have hstep2_u : ∀ z₂,
      signVal (thresholdStep G τ₂ (thresholdStep G τ₁ (zExt z₂)) u) =
        signVal zu1b *
          threshFn τ₂ (q2Arg n
            (A_ag.filter (fun w ↦ EA w z₂ = true)).card
            (A_dis.filter (fun w ↦ EA w z₂ = true)).card
            (signVal zu1b * signVal bu) (signVal zu1b * signVal zv1b)) := by
    intro z₂
    rw [signVal_thresholdStep, card_neighbor_agree_eq huv, hz1_u z₂, hz1_v z₂]
    congr 2
    rw [q2Arg_eq]
    have hBterm : (if zv1b = zu1b then 1 else 0) =
        if signVal zu1b * signVal zv1b = 1 then 1 else 0 := by
      rw [signVal_mul_signVal]
      by_cases h : zu1b = zv1b
      · simp [h]
      · have h' : zv1b ≠ zu1b := Ne.symm h
        have hne : (-1 : ℝ) ≠ 1 := by norm_num
        simp [h, h', hne]
    have htot : (A.filter (fun w ↦ EA w z₂ = true)).card =
        (A_ag.filter (fun w ↦ EA w z₂ = true)).card +
          (A_dis.filter (fun w ↦ EA w z₂ = true)).card := by
      rw [← Finset.card_union_of_disjoint
        (hA_disj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
        ← Finset.filter_union, hA_union]
    rw [hBterm]
    congr 1
    rw [signVal_mul_signVal]
    by_cases hsame : zu1b = bu
    · simp only [hsame, ↓reduceIte]
      rw [← htot]
      exact congrArg Finset.card (Finset.filter_congr fun w _ ↦ by simp [EA])
    · simp only [hsame, ↓reduceIte, show (-1 : ℝ) ≠ 1 by norm_num]
      have hcomp : A.filter (fun w ↦ thresholdStep G τ₁ (zExt z₂) w = zu1b) =
          A.filter (fun w ↦ ¬(EA w z₂ = true)) := by
        refine Finset.filter_congr fun w _ ↦ ?_
        dsimp only [EA]
        cases h1 : thresholdStep G τ₁ (zExt z₂) w <;> cases h2 : zu1b <;> cases h3 : bu <;>
          simp_all
      rw [hcomp, ← htot]
      have hdisjF : Disjoint (A.filter (fun w ↦ EA w z₂ = true))
          (A.filter (fun w ↦ ¬(EA w z₂ = true))) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
      have hunionF : A.filter (fun w ↦ EA w z₂ = true) ∪
          A.filter (fun w ↦ ¬(EA w z₂ = true)) = A := by
        ext w; by_cases h : EA w z₂ = true <;> simp [h]
      have hadd := Finset.card_union_of_disjoint hdisjF
      rw [hunionF, hAcard] at hadd
      omega
  refine ⟨?_, ?_⟩
  · intro a b hab
    dsimp only
    rw [hstep2_u a, hstep2_u b]
    have h1 : A_ag.filter (fun w ↦ EA w a = true) = A_ag.filter (fun w ↦ EA w b = true) :=
      Finset.filter_congr fun w hw ↦ by
        have hwA : w ∈ A := (Finset.mem_filter.mp hw).1
        rw [hEA_dep w hwA a b (fun y hy ↦ hab y (Finset.mem_biUnion.mpr ⟨w, hwA, hy⟩))]
    have h2 : A_dis.filter (fun w ↦ EA w a = true) = A_dis.filter (fun w ↦ EA w b = true) :=
      Finset.filter_congr fun w hw ↦ by
        have hwA : w ∈ A := (Finset.mem_filter.mp hw).1
        rw [hEA_dep w hwA a b (fun y hy ↦ hab y (Finset.mem_biUnion.mpr ⟨w, hwA, hy⟩))]
    rw [h1, h2]
  · change avgBool (fun z₂ ↦ signVal (thresholdStep G τ₂ (thresholdStep G τ₁ (zExt z₂)) u)) = _
    simp_rw [hstep2_u]
    rw [avgBool_const_mul,
      avgBool_two_counts A_ag A_dis hA_disj domA EA (by rwa [hA_union])
        hEA_prob_ag hEA_prob_dis (by rwa [hA_union])
        (fun l r ↦ threshFn τ₂ (q2Arg n l r (signVal zu1b * signVal bu)
          (signVal zu1b * signVal zv1b))),
      hA_dis_card, hzu1_sign, hzv1_sign, z2Side_eq]
    simp_rw [hProb_eq]
    rfl

/-- **Appendix D: Exact 2-Step Threshold Spin Correlation Formula** (`main.tex:640-721`):
on any $(n+1)$-regular graph $G$ of girth $> 5$ (`(5 : ℕ∞) < G.egirth`) and edge `u ~ v`,
the expected spin correlation $\langle Z_{u,2} Z_{v,2} \rangle$ after two threshold steps with
thresholds `τ₁, τ₂` equals `threshold2CorrFormula n τ₁ τ₂`. -/
theorem threshold2_edgeCorr_eq {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ}
    (hreg : G.IsRegularOfDegree (n + 1)) (hg : (5 : ℕ∞) < G.egirth)
    {u v : V} (huv : G.Adj u v) (τ₁ τ₂ : ℕ) :
    thresholdEdgeCorr G [τ₁, τ₂] u v = threshold2CorrFormula n τ₁ τ₂ := by
  have hg3 : (3 : ℕ∞) < G.egirth := lt_trans (by decide : (3 : ℕ∞) < 5) hg
  have hg4 : (4 : ℕ∞) < G.egirth := lt_trans (by decide : (4 : ℕ∞) < 5) hg
  rw [thresholdEdgeCorr_eq]
  simp only [thresholdRun_cons, thresholdRun_nil]
  change avgBool (fun z : V → Bool ↦
      signVal (thresholdStep G τ₂ (thresholdStep G τ₁ z) u) *
        signVal (thresholdStep G τ₂ (thresholdStep G τ₁ z) v)) =
    threshold2CorrFormula n τ₁ τ₂
  let A : Finset V := otherNeighbors G u v
  let B : Finset V := otherNeighbors G v u
  let R₁ : Finset V := insert u (insert v (A ∪ B))
  have hAcard : A.card = n := by simpa using card_otherNeighbors hreg huv
  have hBcard : B.card = n := by simpa using card_otherNeighbors hreg huv.symm
  have hAB : Disjoint A B := disjoint_otherNeighbors hg3 huv
  have huA : u ∉ A := by simp [A, mem_otherNeighbors]
  have hvA : v ∉ A := by simp [A, mem_otherNeighbors]
  have huB : u ∉ B := by simp [B, mem_otherNeighbors]
  have hvB : v ∉ B := by simp [B, mem_otherNeighbors]
  have hAsubR₁ : A ⊆ R₁ := fun w hw ↦
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left B hw))
  have hBsubR₁ : B ⊆ R₁ := fun w hw ↦
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right A hw))
  have huR₁ : u ∈ R₁ := Finset.mem_insert_self u _
  have hvR₁ : v ∈ R₁ := Finset.mem_insert_of_mem (Finset.mem_insert_self v _)
  have houterA : ∀ w ∈ A, ∀ y ∈ otherNeighbors G w u, y ∉ R₁ := by
    intro w hw y hy
    have hnr := not_mem_radius1_of_mem_outer hg4 huv hw hy
    simp only [R₁, Finset.mem_insert, Finset.mem_union, not_or]
    exact ⟨hnr.1, hnr.2.1, hnr.2.2.1, hnr.2.2.2⟩
  have houterB : ∀ x ∈ B, ∀ y ∈ otherNeighbors G x v, y ∉ R₁ := by
    intro x hx y hy
    have hnr := not_mem_radius1_of_mem_outer hg4 huv.symm hx hy
    simp only [R₁, Finset.mem_insert, Finset.mem_union, not_or]
    exact ⟨hnr.2.1, hnr.1, hnr.2.2.2, hnr.2.2.1⟩
  let domA : V → Finset {a // a ∉ R₁} :=
    fun w ↦ (otherNeighbors G w u).subtype (fun a ↦ a ∉ R₁)
  let domB : V → Finset {a // a ∉ R₁} :=
    fun x ↦ (otherNeighbors G x v).subtype (fun a ↦ a ∉ R₁)
  have hdomAB_disj : Disjoint (A.biUnion domA) (B.biUnion domB) := by
    rw [Finset.disjoint_biUnion_left]
    intro w hw
    rw [Finset.disjoint_biUnion_right]
    intro x hx
    rw [Finset.disjoint_left]
    intro ⟨y, _⟩ hyw hyx
    exact Finset.disjoint_left.mp (disjoint_outer_opposite_side hg huv hw hx)
      (Finset.mem_subtype.mp hyw) (Finset.mem_subtype.mp hyx)
  -- Step 1: Condition on all initial spins in the radius-1 ball R₁ = {u, v} ∪ A ∪ B.
  rw [avgBool_split_finset R₁]
  have hinner_R₁ : ∀ z₁ : {a // a ∈ R₁} → Bool,
      avgBool (fun z₂ : {a // a ∉ R₁} → Bool ↦
          let z : V → Bool := fun a ↦ if h : a ∈ R₁ then z₁ ⟨a, h⟩ else z₂ ⟨a, h⟩
          signVal (thresholdStep G τ₂ (thresholdStep G τ₁ z) u) *
            signVal (thresholdStep G τ₂ (thresholdStep G τ₁ z) v)) =
        let bu := z₁ ⟨u, huR₁⟩
        let bv := z₁ ⟨v, hvR₁⟩
        let k := (A.filter (fun w ↦
          (if h : w ∈ R₁ then z₁ ⟨w, h⟩ else false) = bu)).card
        let u' := (B.filter (fun x ↦
          (if h : x ∈ R₁ then z₁ ⟨x, h⟩ else false) = bv)).card
        let zu1 := signVal bu * threshFn τ₁ (k + if bv = bu then 1 else 0)
        let zv1 := signVal bv * threshFn τ₁ (u' + if bu = bv then 1 else 0)
        z2Side n τ₁ τ₂ k zu1 (signVal bu) zv1 * z2Side n τ₁ τ₂ u' zv1 (signVal bv) zu1 := by
    intro z₁
    have hU := threshold2_side_avg hreg hg4 huv τ₁ τ₂ R₁ huR₁ hvR₁ hAsubR₁ hBsubR₁ houterA z₁
    have hV := threshold2_side_avg hreg hg4 huv.symm τ₁ τ₂ R₁ hvR₁ huR₁ hBsubR₁ hAsubR₁ houterB z₁
    rw [avgBool_prod_of_disjoint hU.1 hV.1 hdomAB_disj, hU.2, hV.2]
  simp_rw [hinner_R₁]
  -- Step 2: Average over R₁ by splitting {u, v} from A ∪ B, then A from B.
  rw [avgBool_split (fun a : {x // x ∈ R₁} ↦ a.1 = u ∨ a.1 = v)]
  have hinner_uv : ∀ z₀ : {a : {x // x ∈ R₁} // a.1 = u ∨ a.1 = v} → Bool,
      avgBool (fun zAB : {a : {x // x ∈ R₁} // ¬(a.1 = u ∨ a.1 = v)} → Bool ↦
          let z₁ : {x // x ∈ R₁} → Bool := fun a ↦
            if h : a.1 = u ∨ a.1 = v then z₀ ⟨a, h⟩ else zAB ⟨a, h⟩
          let bu := z₁ ⟨u, huR₁⟩
          let bv := z₁ ⟨v, hvR₁⟩
          let k := (A.filter (fun w ↦
            (if h : w ∈ R₁ then z₁ ⟨w, h⟩ else false) = bu)).card
          let u' := (B.filter (fun x ↦
            (if h : x ∈ R₁ then z₁ ⟨x, h⟩ else false) = bv)).card
          let zu1 := signVal bu * threshFn τ₁ (k + if bv = bu then 1 else 0)
          let zv1 := signVal bv * threshFn τ₁ (u' + if bu = bv then 1 else 0)
          z2Side n τ₁ τ₂ k zu1 (signVal bu) zv1 * z2Side n τ₁ τ₂ u' zv1 (signVal bv) zu1) =
        let bu := z₀ ⟨⟨u, huR₁⟩, Or.inl rfl⟩
        let bv := z₀ ⟨⟨v, hvR₁⟩, Or.inr rfl⟩
        ∑ k ∈ range (n + 1), ∑ u' ∈ range (n + 1),
          binomProb n k * binomProb n u' *
            (z2Side n τ₁ τ₂ k (signVal bu * threshFn τ₁ (k + if bv = bu then 1 else 0))
                (signVal bu) (signVal bv * threshFn τ₁ (u' + if bu = bv then 1 else 0)) *
              z2Side n τ₁ τ₂ u' (signVal bv * threshFn τ₁ (u' + if bu = bv then 1 else 0))
                (signVal bv) (signVal bu * threshFn τ₁ (k + if bv = bu then 1 else 0))) := by
    intro z₀
    let bu := z₀ ⟨⟨u, huR₁⟩, Or.inl rfl⟩
    let bv := z₀ ⟨⟨v, hvR₁⟩, Or.inr rfl⟩
    let T := {a : {x // x ∈ R₁} // ¬(a.1 = u ∨ a.1 = v)}
    let A'' : Finset T := Finset.univ.filter (fun t : T ↦ t.1.1 ∈ A)
    let B'' : Finset T := Finset.univ.filter (fun t : T ↦ t.1.1 ∈ B)
    have hA''card : A''.card = n := by
      have : A''.card = A.card := by
        refine Finset.card_bij (fun t _ ↦ t.1.1) ?_ ?_ ?_
        · intro t ht; exact (Finset.mem_filter.mp ht).2
        · intro t₁ _ t₂ _ h; ext; exact h
        · intro w hw
          have hnot : ¬(w = u ∨ w = v) :=
            fun h ↦ h.elim (fun h ↦ huA (h ▸ hw)) (fun h ↦ hvA (h ▸ hw))
          exact ⟨⟨⟨w, hAsubR₁ hw⟩, hnot⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩
      rw [this, hAcard]
    have hB''card : B''.card = n := by
      have : B''.card = B.card := by
        refine Finset.card_bij (fun t _ ↦ t.1.1) ?_ ?_ ?_
        · intro t ht; exact (Finset.mem_filter.mp ht).2
        · intro t₁ _ t₂ _ h; ext; exact h
        · intro x hx
          have hnot : ¬(x = u ∨ x = v) :=
            fun h ↦ h.elim (fun h ↦ huB (h ▸ hx)) (fun h ↦ hvB (h ▸ hx))
          exact ⟨⟨⟨x, hBsubR₁ hx⟩, hnot⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
      rw [this, hBcard]
    have hAB'' : Disjoint A'' B'' := by
      rw [Finset.disjoint_left]
      intro t htA htB
      exact Finset.disjoint_left.mp hAB (Finset.mem_filter.mp htA).2 (Finset.mem_filter.mp htB).2
    let EAB : T → (T → Bool) → Bool :=
      fun t zAB ↦ decide (zAB t = if t.1.1 ∈ A then bu else bv)
    have hEAB_dep : ∀ t ∈ A'' ∪ B'', DependsOn ({t} : Finset T) (EAB t) := by
      intro t _ a b hab
      simp [EAB, hab t (Finset.mem_singleton_self t)]
    have hEAB_prob : ∀ t : T,
        avgBool (fun zAB : T → Bool ↦ if EAB t zAB then (1 : ℝ) else 0) = 1 / 2 := by
      intro t
      have h1 := avgBool_count_eq ({t} : Finset T) (if t.1.1 ∈ A then bu else bv)
        (fun c ↦ if c = 1 then (1 : ℝ) else 0)
      have hlhs : (fun zAB : T → Bool ↦ if EAB t zAB = true then (1 : ℝ) else 0) =
          fun zAB ↦ if (({t} : Finset T).filter
            (fun s ↦ zAB s = if t.1.1 ∈ A then bu else bv)).card = 1 then 1 else 0 := by
        ext zAB
        dsimp only [EAB]
        rw [Finset.filter_singleton]
        by_cases h : zAB t = if t.1.1 ∈ A then bu else bv <;> simp [h]
      rw [hlhs, h1]
      simp_rw [binomProb_eq]
      simp
    have hdisj_sing :
        ((A'' ∪ B'' : Finset T) : Set T).PairwiseDisjoint (fun t ↦ ({t} : Finset T)) :=
      fun a _ b _ hab ↦ Finset.disjoint_singleton.mpr hab
    -- Match filter cardinalities to A'' and B''
    have hrew : ∀ zAB : T → Bool,
        let z₁ : {x // x ∈ R₁} → Bool := fun a ↦
          if h : a.1 = u ∨ a.1 = v then z₀ ⟨a, h⟩ else zAB ⟨a, h⟩
        let k := (A.filter (fun w ↦
          (if h : w ∈ R₁ then z₁ ⟨w, h⟩ else false) = z₁ ⟨u, huR₁⟩)).card
        let u' := (B.filter (fun x ↦
          (if h : x ∈ R₁ then z₁ ⟨x, h⟩ else false) = z₁ ⟨v, hvR₁⟩)).card
        k = (A''.filter (fun t ↦ EAB t zAB = true)).card ∧
          u' = (B''.filter (fun t ↦ EAB t zAB = true)).card := by
      intro zAB
      dsimp only
      simp only [true_or, or_true, ↓reduceDIte]
      constructor
      · refine Finset.card_bij (fun w hw ↦ ⟨⟨w, hAsubR₁ (Finset.mem_filter.mp hw).1⟩,
          fun h ↦ h.elim (fun h ↦ huA (h ▸ (Finset.mem_filter.mp hw).1))
            (fun h ↦ hvA (h ▸ (Finset.mem_filter.mp hw).1))⟩) ?_ ?_ ?_
        · intro w hw
          rcases Finset.mem_filter.mp hw with ⟨hwA, hzw⟩
          have hnot : ¬(w = u ∨ w = v) :=
            fun h ↦ h.elim (fun h ↦ huA (h ▸ hwA)) (fun h ↦ hvA (h ▸ hwA))
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwA⟩, ?_⟩
          simp only [EAB, hwA, ↓reduceIte, decide_eq_true_eq]
          simpa [hAsubR₁ hwA, hnot, bu] using hzw
        · intro _ _ _ _ h; exact congrArg (fun t : T ↦ t.1.1) h
        · intro t ht
          rcases Finset.mem_filter.mp ht with ⟨htA, hEt⟩
          have hwA : t.1.1 ∈ A := (Finset.mem_filter.mp htA).2
          refine ⟨t.1.1, Finset.mem_filter.mpr ⟨hwA, ?_⟩, by ext; rfl⟩
          simp only [EAB, hwA, ↓reduceIte, decide_eq_true_eq] at hEt
          simpa [hAsubR₁ hwA, t.2, bu] using hEt
      · refine Finset.card_bij (fun x hx ↦ ⟨⟨x, hBsubR₁ (Finset.mem_filter.mp hx).1⟩,
          fun h ↦ h.elim (fun h ↦ huB (h ▸ (Finset.mem_filter.mp hx).1))
            (fun h ↦ hvB (h ▸ (Finset.mem_filter.mp hx).1))⟩) ?_ ?_ ?_
        · intro x hx
          rcases Finset.mem_filter.mp hx with ⟨hxB, hzx⟩
          have hnot : ¬(x = u ∨ x = v) :=
            fun h ↦ h.elim (fun h ↦ huB (h ▸ hxB)) (fun h ↦ hvB (h ▸ hxB))
          have hxnotA : x ∉ A := Finset.disjoint_right.mp hAB hxB
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxB⟩, ?_⟩
          simp only [EAB, hxnotA, ↓reduceIte, decide_eq_true_eq]
          simpa [hBsubR₁ hxB, hnot, bv] using hzx
        · intro _ _ _ _ h; exact congrArg (fun t : T ↦ t.1.1) h
        · intro t ht
          rcases Finset.mem_filter.mp ht with ⟨htB, hEt⟩
          have hxB : t.1.1 ∈ B := (Finset.mem_filter.mp htB).2
          have hxnotA : t.1.1 ∉ A := Finset.disjoint_right.mp hAB hxB
          refine ⟨t.1.1, Finset.mem_filter.mpr ⟨hxB, ?_⟩, by ext; rfl⟩
          simp only [EAB, hxnotA, ↓reduceIte, decide_eq_true_eq] at hEt
          simpa [hBsubR₁ hxB, t.2, bv] using hEt
    have hcongr : ∀ zAB : T → Bool,
        (let z₁ : {x // x ∈ R₁} → Bool := fun a ↦
          if h : a.1 = u ∨ a.1 = v then z₀ ⟨a, h⟩ else zAB ⟨a, h⟩
        let bu' := z₁ ⟨u, huR₁⟩
        let bv' := z₁ ⟨v, hvR₁⟩
        let k := (A.filter (fun w ↦
          (if h : w ∈ R₁ then z₁ ⟨w, h⟩ else false) = bu')).card
        let u' := (B.filter (fun x ↦
          (if h : x ∈ R₁ then z₁ ⟨x, h⟩ else false) = bv')).card
        let zu1 := signVal bu' * threshFn τ₁ (k + if bv' = bu' then 1 else 0)
        let zv1 := signVal bv' * threshFn τ₁ (u' + if bu' = bv' then 1 else 0)
        z2Side n τ₁ τ₂ k zu1 (signVal bu') zv1 * z2Side n τ₁ τ₂ u' zv1 (signVal bv') zu1) =
        (let k := (A''.filter (fun t ↦ EAB t zAB = true)).card
        let u' := (B''.filter (fun t ↦ EAB t zAB = true)).card
        let zu1 := signVal bu * threshFn τ₁ (k + if bv = bu then 1 else 0)
        let zv1 := signVal bv * threshFn τ₁ (u' + if bu = bv then 1 else 0)
        z2Side n τ₁ τ₂ k zu1 (signVal bu) zv1 * z2Side n τ₁ τ₂ u' zv1 (signVal bv) zu1) := by
      intro zAB
      have h12 := hrew zAB
      dsimp only at h12 ⊢
      simp only [true_or, or_true, ↓reduceDIte] at h12 ⊢
      rw [h12.1, h12.2]
    rw [avgBool_congr hcongr]
    rw [avgBool_two_counts A'' B'' hAB'' (fun t ↦ ({t} : Finset T)) EAB hEAB_dep
      (fun t _ ↦ hEAB_prob t) (fun t _ ↦ hEAB_prob t) hdisj_sing
      (fun k u' ↦
        z2Side n τ₁ τ₂ k (signVal bu * threshFn τ₁ (k + if bv = bu then 1 else 0))
            (signVal bu) (signVal bv * threshFn τ₁ (u' + if bu = bv then 1 else 0)) *
          z2Side n τ₁ τ₂ u' (signVal bv * threshFn τ₁ (u' + if bu = bv then 1 else 0))
            (signVal bv) (signVal bu * threshFn τ₁ (k + if bv = bu then 1 else 0)))]
    rw [hA''card, hB''card]
    refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun u' hu' ↦ ?_
    have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hule : u' ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu')
    have hbw : ∀ m ≤ n, binomWeight (1 / 2 : ℝ) n m = binomProb n m := by
      intro m hm
      rw [binomWeight_eq, binomProb_eq]
      have hhalf : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
      rw [hhalf, mul_assoc, ← pow_add, Nat.add_sub_of_le hm, one_div, inv_pow, div_eq_mul_inv]
    rw [hbw k hkle, hbw u' hule]
  rw [avgBool_congr hinner_uv]
  -- Step 3: Average over the 4 initial pairs (bu, bv) ∈ Bool × Bool using spin-flip symmetry.
  have hz2_neg : ∀ k z1 z0 z1o,
      z2Side n τ₁ τ₂ k (-z1) (-z0) (-z1o) = -z2Side n τ₁ τ₂ k z1 z0 z1o := by
    intro k z1 z0 z1o
    rw [z2Side_eq, z2Side_eq, neg_mul]
    simp only [neg_mul_neg]
  unfold avgBool
  dsimp only
  rw [threshold2CorrFormula_eq]
  let e : ({a : {x // x ∈ R₁} // a.1 = u ∨ a.1 = v} → Bool) ≃ Bool × Bool :=
    { toFun := fun f ↦ (f ⟨⟨u, huR₁⟩, Or.inl rfl⟩, f ⟨⟨v, hvR₁⟩, Or.inr rfl⟩)
      invFun := fun p x ↦ if x.1.1 = u then p.1 else p.2
      left_inv := fun f ↦ by
        ext ⟨⟨a, haR⟩, ha⟩
        change (if a = u then f ⟨⟨u, huR₁⟩, Or.inl rfl⟩ else f ⟨⟨v, hvR₁⟩, Or.inr rfl⟩) =
          f ⟨⟨a, haR⟩, ha⟩
        have ha' : a = u ∨ a = v := ha
        rcases ha' with h | h
        · simp only [h, ↓reduceIte]
        · simp only [h, huv.ne.symm, ↓reduceIte]
      right_inv := fun ⟨b₁, b₂⟩ ↦ by simp [huv.ne.symm] }
  have hsum4 :
      (∑ z₀ : {a : {x // x ∈ R₁} // a.1 = u ∨ a.1 = v} → Bool,
        ∑ k ∈ range (n + 1), ∑ u' ∈ range (n + 1),
          binomProb n k * binomProb n u' *
            (z2Side n τ₁ τ₂ k
                (signVal (z₀ ⟨⟨u, huR₁⟩, Or.inl rfl⟩) *
                  threshFn τ₁ (k + if z₀ ⟨⟨v, hvR₁⟩, Or.inr rfl⟩ =
                    z₀ ⟨⟨u, huR₁⟩, Or.inl rfl⟩ then 1 else 0))
                (signVal (z₀ ⟨⟨u, huR₁⟩, Or.inl rfl⟩))
                (signVal (z₀ ⟨⟨v, hvR₁⟩, Or.inr rfl⟩) *
                  threshFn τ₁ (u' + if z₀ ⟨⟨u, huR₁⟩, Or.inl rfl⟩ =
                    z₀ ⟨⟨v, hvR₁⟩, Or.inr rfl⟩ then 1 else 0)) *
              z2Side n τ₁ τ₂ u'
                (signVal (z₀ ⟨⟨v, hvR₁⟩, Or.inr rfl⟩) *
                  threshFn τ₁ (u' + if z₀ ⟨⟨u, huR₁⟩, Or.inl rfl⟩ =
                    z₀ ⟨⟨v, hvR₁⟩, Or.inr rfl⟩ then 1 else 0))
                (signVal (z₀ ⟨⟨v, hvR₁⟩, Or.inr rfl⟩))
                (signVal (z₀ ⟨⟨u, huR₁⟩, Or.inl rfl⟩) *
                  threshFn τ₁ (k + if z₀ ⟨⟨v, hvR₁⟩, Or.inr rfl⟩ =
                    z₀ ⟨⟨u, huR₁⟩, Or.inl rfl⟩ then 1 else 0)))) =
        ∑ p : Bool × Bool,
          ∑ k ∈ range (n + 1), ∑ u' ∈ range (n + 1),
            binomProb n k * binomProb n u' *
              (z2Side n τ₁ τ₂ k (signVal p.1 * threshFn τ₁ (k + if p.2 = p.1 then 1 else 0))
                  (signVal p.1) (signVal p.2 * threshFn τ₁ (u' + if p.1 = p.2 then 1 else 0)) *
                z2Side n τ₁ τ₂ u' (signVal p.2 * threshFn τ₁ (u' + if p.1 = p.2 then 1 else 0))
                  (signVal p.2) (signVal p.1 * threshFn τ₁ (k + if p.2 = p.1 then 1 else 0))) :=
    Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
  rw [hsum4]
  have hcard2 : Fintype.card {a : {x // x ∈ R₁} // a.1 = u ∨ a.1 = v} = 2 := by
    have heq : Fintype.card {a : {x // x ∈ R₁} // a.1 = u ∨ a.1 = v} =
        ({u, v} : Finset V).card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr
        { toFun := fun ⟨⟨a, _⟩, ha⟩ ↦ ⟨a, by simpa using ha⟩
          invFun := fun ⟨a, ha⟩ ↦ by
            have ha' : a = u ∨ a = v := by simpa using ha
            exact ⟨⟨a, ha'.elim (fun h ↦ h ▸ huR₁) (fun h ↦ h ▸ hvR₁)⟩, ha'⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [heq, Finset.card_pair huv.ne]
  rw [hcard2, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  simp only [signVal_false, signVal_true, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true,
    one_mul, add_zero, hz2_neg, mul_neg, neg_mul, neg_neg]
  simp_rw [← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun u' _ ↦ ?_
  have hflip1 :
      z2Side n τ₁ τ₂ k (-threshFn τ₁ k) (-1) (threshFn τ₁ u') =
        -z2Side n τ₁ τ₂ k (threshFn τ₁ k) 1 (-threshFn τ₁ u') := by
    have h := hz2_neg k (threshFn τ₁ k) 1 (-threshFn τ₁ u')
    rwa [neg_neg] at h
  have hflip2 :
      z2Side n τ₁ τ₂ u' (threshFn τ₁ u') 1 (-threshFn τ₁ k) =
        -z2Side n τ₁ τ₂ u' (-threshFn τ₁ u') (-1) (threshFn τ₁ k) := by
    have h := hz2_neg u' (-threshFn τ₁ u') (-1) (threshFn τ₁ k)
    rwa [neg_neg, neg_neg] at h
  rw [hflip1, hflip2]
  ring

/-- **Appendix D: Exact 2-Step Threshold Expected Cut Fraction** (`main.tex:109, 640-721`):
on any $(n+1)$-regular graph $G$ of girth $> 5$ with nonempty edge set, the expected cut fraction
of the $2$-step threshold algorithm equals `threshold2CutFractionFormula n τ₁ τ₂`. -/
theorem threshold2_expectedCutFraction_eq {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ}
    (hreg : G.IsRegularOfDegree (n + 1)) (hg : (5 : ℕ∞) < G.egirth)
    (hE : G.edgeFinset.Nonempty) (τ₁ τ₂ : ℕ) :
    thresholdExpectedCutFraction G [τ₁, τ₂] = threshold2CutFractionFormula n τ₁ τ₂ := by
  refine thresholdExpectedCutFraction_eq_of_const [τ₁, τ₂] ?_ hE
  intro u v huv
  rw [thresholdEdgeCutProb_eq_half_sub_half_corr, threshold2_edgeCorr_eq hreg hg huv τ₁ τ₂,
    threshold2CutFractionFormula_eq]

end Threshold2Analysis

end Papers.arxiv_2101_05513
