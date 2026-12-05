module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremiah Blocki, Kuan Cheng, Elena
   Grigorescu, Xin Li, Yu Zheng, Minshen Zhu, "Exponential Lower Bounds for Locally Decodable
   and Correctable Codes for Insertions and Deletions", arXiv:2111.01060,
   https://arxiv.org/abs/2111.01060. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2111_01060.Defs
public import Papers.arxiv_2111_01060.DeletionMap
public import Papers.arxiv_2111_01060.ProbBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import all Papers.arxiv_2111_01060.DeletionMap

/-!
# General Multi-Layer Deletion Error Distributions (Section 4)

This module formalizes the general layered block-deletion distribution
$\mathcal{D}(L, \mathbf{s}, \mathbf{h})$ (`genDelPMF`), its total-error concentration bounds
(Proposition 5 including Step 3 prefix deletions), layer-matching sets
(`layerMatchSet`), gap-tuple lifting (`MapsToGapTuple`, `liftGapTuple`), and the gap-expansion
concentration bound (Lemma 4 Item 1) from Section 4 of Blocki, Cheng, Grigorescu, Li, Zheng, and
Zhu, *Exponential Lower Bounds for Locally Decodable and Correctable Codes for Insertions and
Deletions* (`arXiv:2111.01060`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2111_01060.genBlock`, `Papers.arxiv_2111_01060.genDelStep1PMF`,
  `Papers.arxiv_2111_01060.genDelStep12PMF`, `Papers.arxiv_2111_01060.genDelPMF`:
  Multi-layer block-deletion distribution $\mathcal{D}(L, \mathbf{s}, \mathbf{h})$.
* `Papers.arxiv_2111_01060.genDelPMF_prob_card_inter_left_gt_le_exp`,
  `Papers.arxiv_2111_01060.genDelStep12PMF_prob_card_gt_le_exp`,
  `Papers.arxiv_2111_01060.genDelPMF_prob_card_gt_le_exp`,
  `Papers.arxiv_2111_01060.badDelProb_genDelPMF_le`:
  Total deletion bounds (Proposition 5 and Step 3 prefix deletions).
* `Papers.arxiv_2111_01060.layerMatchSet`, `Papers.arxiv_2111_01060.MapsToGapTuple`,
  `Papers.arxiv_2111_01060.liftGapTuple`,
  `Papers.arxiv_2111_01060.genDelPMF_prob_exists_gap_gt_le`:
  Layer-matching sets, gap-tuple lifting, and gap-expansion concentration bound (Lemma 4 Item 1).

## Source correspondence

* Error distribution $\mathcal{D}(L, \mathbf{s}, \mathbf{h})$ (`general-error.tex:4-17`) ↔
  `genDelStep1PMF`, `genDelStep12PMF`, `genDelStep3PMF`, `genDelPMF`.
* Proposition 5 (`\label{prop:total-error-bound}`, `general-error.tex:22-36`) ↔
  `genDelPMF_prob_card_inter_left_gt_le_exp`, `genDelStep12PMF_prob_card_gt_le_exp`,
  `genDelPMF_prob_card_gt_le_exp`, `badDelProb_genDelPMF_le`.
* Lemma 4 Item 1 (`\label{lem:distribution-generalized}`, `general-error.tex:46-64`) ↔
  `genDelPMF_prob_gap_gt_le`, `genDelPMF_prob_exists_gap_gt_le`.
-/

public section

namespace Papers.arxiv_2111_01060

open Finset

/-! ### Private arithmetic, cardinality, and PMF helpers -/

private theorem pmf_sum_toReal_eq_one {α : Type*} [Fintype α] (μ : PMF α) :
    (∑ a : α, (μ a).toReal) = 1 := by
  have hts := μ.tsum_coe
  rw [tsum_fintype] at hts
  rw [← ENNReal.toReal_sum (fun a _ ↦ μ.apply_ne_top a), hts, ENNReal.toReal_one]

private theorem card_inter_add_compl_inter {α : Type*} [Fintype α] [DecidableEq α]
    (D S : Finset α) :
    (D ∩ S).card + (Dᶜ ∩ S).card = S.card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x h1 h2 ↦
    (Finset.mem_compl.mp (Finset.mem_inter.mp h2).1) (Finset.mem_inter.mp h1).1)]
  congr 1
  ext x
  simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]
  tauto

private theorem card_fin_Ico_eq {N a b : ℕ} (hb : b ≤ N) :
    (Finset.univ.filter fun j : Fin N ↦ a ≤ j.1 ∧ j.1 < b).card = b - a := by
  refine Finset.card_bij (fun j _ ↦ j.1)
    (fun j hj ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hj).2)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun y hy ↦ by
      rw [Finset.mem_Ico] at hy
      exact ⟨⟨y, lt_of_lt_of_le hy.2 hb⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, rfl⟩)
  |>.trans (Nat.card_Ico a b)

private theorem card_prefixFilter_le {m : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ)
    (e₂ : Fin (Nat.floor (δ * (m : ℝ) / 4) + 1)) :
    ((Finset.univ.filter fun j : Fin (2 * m) ↦ j.1 < e₂.1).card : ℝ) ≤ δ * (m : ℝ) / 4 := by
  have hle_e₂ : (Finset.univ.filter fun j : Fin (2 * m) ↦ j.1 < e₂.1).card ≤ e₂.1 := by
    calc
      (Finset.univ.filter fun j : Fin (2 * m) ↦ j.1 < e₂.1).card
        ≤ (Finset.range e₂.1).card :=
          Finset.card_le_card_of_injOn Fin.val
            (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
            (fun _ _ _ _ h ↦ Fin.ext h)
      _ = e₂.1 := Finset.card_range e₂.1
  have he₂_fl : (e₂.1 : ℝ) ≤ (Nat.floor (δ * (m : ℝ) / 4) : ℝ) := by
    exact_mod_cast Nat.lt_succ_iff.mp e₂.2
  exact le_trans (by exact_mod_cast hle_e₂) (he₂_fl.trans (Nat.floor_le (by positivity)))

/-! ### Multi-way `pmfUnion` and isolation of a single mixture component -/

/-- Algebraic associativity of `pmfUnion`. -/
theorem pmfUnion_assoc {N : ℕ} (μ₁ μ₂ μ₃ : PMF (Finset (Fin N))) :
    pmfUnion (pmfUnion μ₁ μ₂) μ₃ = pmfUnion μ₁ (pmfUnion μ₂ μ₃) := by
  classical
  ext D
  rw [← ENNReal.toReal_eq_toReal_iff' ((pmfUnion _ _).apply_ne_top D)
    ((pmfUnion _ _).apply_ne_top D)]
  have h1 := expect_pmfUnion (pmfUnion μ₁ μ₂) μ₃ (fun S ↦ if S = D then (1 : ℝ) else 0)
  have h2 := expect_pmfUnion μ₁ (pmfUnion μ₂ μ₃) (fun S ↦ if S = D then (1 : ℝ) else 0)
  have h1L : (∑ S : Finset (Fin N),
      (pmfUnion (pmfUnion μ₁ μ₂) μ₃ S).toReal * (if S = D then (1 : ℝ) else 0)) =
      (pmfUnion (pmfUnion μ₁ μ₂) μ₃ D).toReal := by simp
  have h2L : (∑ S : Finset (Fin N),
      (pmfUnion μ₁ (pmfUnion μ₂ μ₃) S).toReal * (if S = D then (1 : ℝ) else 0)) =
      (pmfUnion μ₁ (pmfUnion μ₂ μ₃) D).toReal := by simp
  rw [h1L] at h1
  rw [h2L] at h2
  rw [h1, h2]
  have hL : (∑ D₁₂, (pmfUnion μ₁ μ₂ D₁₂).toReal *
      ∑ D₃, (μ₃ D₃).toReal * if D₁₂ ∪ D₃ = D then 1 else 0) =
      ∑ D₁, (μ₁ D₁).toReal * ∑ D₂, (μ₂ D₂).toReal *
        ∑ D₃, (μ₃ D₃).toReal * if (D₁ ∪ D₂) ∪ D₃ = D then 1 else 0 := by
    rw [expect_pmfUnion]
  have hR : (∑ D₁, (μ₁ D₁).toReal *
      ∑ D₂₃, (pmfUnion μ₂ μ₃ D₂₃).toReal * if D₁ ∪ D₂₃ = D then 1 else 0) =
      ∑ D₁, (μ₁ D₁).toReal * ∑ D₂, (μ₂ D₂).toReal *
        ∑ D₃, (μ₃ D₃).toReal * if D₁ ∪ (D₂ ∪ D₃) = D then 1 else 0 := by
    refine Finset.sum_congr rfl fun D₁ _ ↦ ?_
    congr 1
    exact expect_pmfUnion μ₂ μ₃ (fun D₂₃ ↦ if D₁ ∪ D₂₃ = D then 1 else 0)
  rw [hL, hR]
  simp_rw [Finset.union_assoc]

/-- Finite union of independent random deletion distributions indexed by `Fin K`. -/
noncomputable def pmfUnionFin {N : ℕ} :
    {K : ℕ} → (Fin K → PMF (Finset (Fin N))) → PMF (Finset (Fin N))
  | 0, _ => PMF.pure ∅
  | _ + 1, μ => pmfUnion (μ 0) (pmfUnionFin (fun j ↦ μ j.succ))

/-- Finite union of all components except `i₀ : Fin K`. -/
noncomputable def pmfUnionFinExcept {N : ℕ} :
    {K : ℕ} → (Fin K → PMF (Finset (Fin N))) → Fin K → PMF (Finset (Fin N))
  | 0, _, i₀ => Fin.elim0 i₀
  | _ + 1, μ, i₀ =>
    Fin.cases (pmfUnionFin (fun j ↦ μ j.succ))
      (fun k ↦ pmfUnion (μ 0) (pmfUnionFinExcept (fun j ↦ μ j.succ) k)) i₀

theorem pmfUnionFin_eq_pmfUnion_except {N : ℕ} :
    ∀ {K : ℕ} (μ : Fin K → PMF (Finset (Fin N))) (i₀ : Fin K),
      pmfUnionFin μ = pmfUnion (pmfUnionFinExcept μ i₀) (μ i₀)
  | 0, _, i₀ => Fin.elim0 i₀
  | _ + 1, μ, ⟨0, _⟩ => by
    change pmfUnion (μ 0) (pmfUnionFin (fun j ↦ μ j.succ)) =
      pmfUnion (pmfUnionFin (fun j ↦ μ j.succ)) (μ 0)
    exact pmfUnion_comm _ _
  | _ + 1, μ, ⟨k + 1, hk⟩ => by
    let k' : Fin _ := ⟨k, Nat.succ_lt_succ_iff.mp hk⟩
    have ih := pmfUnionFin_eq_pmfUnion_except (fun j ↦ μ j.succ) k'
    have hex : pmfUnionFinExcept μ ⟨k + 1, hk⟩ =
        pmfUnion (μ 0) (pmfUnionFinExcept (fun j ↦ μ j.succ) k') := rfl
    change pmfUnion (μ 0) (pmfUnionFin (fun j ↦ μ j.succ)) =
      pmfUnion (pmfUnionFinExcept μ ⟨k + 1, hk⟩) (μ k'.succ)
    rw [hex, ih, pmfUnion_assoc]

theorem InIndepDelHull.pmfUnionFin {N : ℕ} :
    ∀ {K : ℕ} {u : Fin K → Fin N → ℝ} {μ : Fin K → PMF (Finset (Fin N))},
      (∀ i, InIndepDelHull (u i) (μ i)) →
      InIndepDelHull (fun j ↦ ∑ i : Fin K, u i j) (Papers.arxiv_2111_01060.pmfUnionFin μ)
  | 0, _, _, _ => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact InIndepDelHull.pure_empty
  | _ + 1, u, μ, h => by
    refine ((h 0).union (InIndepDelHull.pmfUnionFin (fun i ↦ h i.succ))).mono fun j ↦ ?_
    rw [Fin.sum_univ_succ]

theorem InIndepDelHull.pmfUnionFinExcept {N : ℕ} :
    ∀ {K : ℕ} {u : Fin K → Fin N → ℝ} {μ : Fin K → PMF (Finset (Fin N))} (i₀ : Fin K),
      (∀ i, InIndepDelHull (u i) (μ i)) →
      InIndepDelHull (fun j ↦ ∑ i ∈ Finset.univ.erase i₀, u i j)
        (Papers.arxiv_2111_01060.pmfUnionFinExcept μ i₀)
  | 0, _, _, i₀, _ => Fin.elim0 i₀
  | K + 1, u, μ, ⟨0, _⟩, h => by
    refine (InIndepDelHull.pmfUnionFin (fun i ↦ h i.succ)).mono fun j ↦ ?_
    have heq : (∑ i : Fin K, u i.succ j) =
        ∑ i ∈ Finset.univ.erase (0 : Fin (K + 1)), u i j :=
      Finset.sum_bij (fun i _ ↦ i.succ)
        (fun i _ ↦ Finset.mem_erase.mpr ⟨Fin.succ_ne_zero i, Finset.mem_univ _⟩)
        (fun _ _ _ _ he ↦ Fin.succ_injective _ he)
        (fun a ha ↦ ⟨a.pred (Finset.mem_erase.mp ha).1, Finset.mem_univ _, Fin.succ_pred _ _⟩)
        (fun _ _ ↦ rfl)
    exact heq.le
  | K + 1, u, μ, ⟨k + 1, hk⟩, h => by
    let k' : Fin K := ⟨k, Nat.succ_lt_succ_iff.mp hk⟩
    refine ((h 0).union (InIndepDelHull.pmfUnionFinExcept k' (fun i ↦ h i.succ))).mono fun j ↦ ?_
    have h0mem : (0 : Fin (K + 1)) ∈ Finset.univ.erase (⟨k + 1, hk⟩ : Fin (K + 1)) :=
      Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩
    have heq : u 0 j + ∑ i ∈ Finset.univ.erase k', u i.succ j =
        ∑ i ∈ Finset.univ.erase ⟨k + 1, hk⟩, u i j := by
      rw [← Finset.add_sum_erase _ _ h0mem]
      congr 1
      refine Finset.sum_bij (fun i _ ↦ i.succ)
        (fun i hi ↦ by
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi ⊢
          refine ⟨Fin.succ_ne_zero i, fun heq ↦ hi (Fin.ext ?_)⟩
          have hval := congrArg Fin.val heq
          simp only [Fin.val_succ] at hval
          dsimp only [k']
          omega)
        (fun _ _ _ _ he ↦ Fin.succ_injective _ he)
        (fun a ha ↦ by
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at ha
          refine ⟨a.pred ha.1, Finset.mem_erase.mpr ⟨fun he ↦ ha.2 (Fin.ext ?_),
            Finset.mem_univ _⟩, Fin.succ_pred _ _⟩
          have hval := congrArg Fin.val he
          have ha0 : a.1 ≠ 0 := fun h0 ↦ ha.1 (Fin.ext h0)
          simp only [Fin.val_pred] at hval
          dsimp only [k'] at hval
          dsimp only
          omega)
        (fun _ _ ↦ rfl)
    exact heq.le

/-! ### Consecutive blocks and $\mathcal{D}(L, \mathbf{s}, \mathbf{h})$ -/

/-- Number of blocks of size `s` covering `Fin (2 * m)`. -/
def genNumBlocks (m s : ℕ) : ℕ :=
  (2 * m + s - 1) / s

/-- The `b`-th consecutive block of size `s` inside `Fin (2 * m)`. -/
def genBlock (m s b : ℕ) : Finset (Fin (2 * m)) :=
  Finset.univ.filter fun j : Fin (2 * m) ↦ b * s ≤ j.1 ∧ j.1 < (b + 1) * s

theorem genBlock_pairwiseDisjoint (m s : ℕ) :
    (Set.univ : Set (Fin (genNumBlocks m s))).PairwiseDisjoint (fun b ↦ genBlock m s b.1) := by
  intro b₁ _ b₂ _ hne
  refine Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦ ?_
  simp only [genBlock, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
  rcases Nat.lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with hlt | hlt
  · have hle : (b₁.1 + 1) * s ≤ b₂.1 * s := Nat.mul_le_mul_right s hlt; omega
  · have hle : (b₂.1 + 1) * s ≤ b₁.1 * s := Nat.mul_le_mul_right s hlt; omega

theorem exists_genBlock_subset_Ioo {m s : ℕ} (hs : 1 ≤ s) {k₁ k₂ : Fin (2 * m)}
    (hlen : 2 * s ≤ k₂.1 - k₁.1) :
    ∃ b : Fin (genNumBlocks m s),
      genBlock m s b.1 ⊆ Finset.Ioo k₁ k₂ ∧ (genBlock m s b.1).card = s := by
  let a : ℕ := k₁.1 + 1
  let q₀ : ℕ := (a + s - 1) / s
  have hmod : q₀ * s + (a + s - 1) % s = a + s - 1 := by
    simpa [q₀, mul_comm] using Nat.div_add_mod (a + s - 1) s
  have hlt := Nat.mod_lt (a + s - 1) hs
  have ha_le : a ≤ q₀ * s := by omega
  have hq_le : q₀ * s ≤ a + s - 1 := by omega
  have hnext_le : (q₀ + 1) * s ≤ k₂.1 := by
    have : (q₀ + 1) * s = q₀ * s + s := Nat.succ_mul q₀ s
    omega
  have hnext_lt : (q₀ + 1) * s < 2 * m := lt_of_le_of_lt hnext_le k₂.2
  have hq_lt : q₀ < genNumBlocks m s := by
    have hlt_div : q₀ + 1 ≤ (2 * m) / s := (Nat.le_div_iff_mul_le hs).mpr hnext_lt.le
    exact lt_of_lt_of_le (Nat.lt_succ_self q₀) (hlt_div.trans (Nat.div_le_div_right (by omega)))
  refine ⟨⟨q₀, hq_lt⟩, ?_, ?_⟩
  · intro j hj
    simp only [genBlock, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact Finset.mem_Ioo.mpr ⟨Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩
  · have : (q₀ + 1) * s - q₀ * s = s := by rw [Nat.succ_mul]; omega
    exact (card_fin_Ico_eq hnext_lt.le).trans this

/-- Single layer of Step 1 of $\mathcal{D}(L, \mathbf{s}, \mathbf{h})$. -/
noncomputable def genDelStep1LayerPMF (m s : ℕ) (hval δ : ℝ)
    (hh0 : 0 ≤ hval) (hδ0 : 0 ≤ δ) (hhl : hval * δ ≤ 1) : PMF (Finset (Fin (2 * m))) :=
  pmfUnionFin fun b : Fin (genNumBlocks m s) ↦
    uniformRateDelPMF (genBlock m s b.1) (a := 0) (b := hval * δ) le_rfl (mul_nonneg hh0 hδ0) hhl

/-- Step 1 deletion distribution over all `L` layers. -/
noncomputable def genDelStep1PMF (m L : ℕ) (s : Fin L → ℕ) (h : Fin L → ℝ)
    (hh0 : ∀ ℓ, 0 ≤ h ℓ) (hsum : (∑ ℓ : Fin L, h ℓ) ≤ 1 / 4) (δ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) : PMF (Finset (Fin (2 * m))) :=
  pmfUnionFin fun ℓ : Fin L ↦
    have hℓ_le : h ℓ ≤ 1 / 4 :=
      (Finset.single_le_sum (fun x _ ↦ hh0 x) (Finset.mem_univ ℓ)).trans hsum
    genDelStep1LayerPMF m (s ℓ) (h ℓ) δ (hh0 ℓ) hδ0 (by nlinarith)

/-- Step 1 + Step 2 deletion distribution $D_2$. -/
noncomputable def genDelStep12PMF (m L : ℕ) (s : Fin L → ℕ) (h : Fin L → ℝ)
    (hh0 : ∀ ℓ, 0 ≤ h ℓ) (hsum : (∑ ℓ : Fin L, h ℓ) ≤ 1 / 4) (δ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) : PMF (Finset (Fin (2 * m))) :=
  pmfUnion (genDelStep1PMF m L s h hh0 hsum δ hδ0 hδ1)
    (uniformRateDelPMF (Finset.univ : Finset (Fin (2 * m))) (a := 0) (b := δ / 4) le_rfl
      (by linarith) (by linarith))

/-- Step 3 uniform prefix deletion distribution. -/
noncomputable def genDelStep3PMF (m : ℕ) (δ : ℝ) : PMF (Finset (Fin (2 * m))) :=
  (uniformFintype (Fin (Nat.floor (δ * (m : ℝ) / 4) + 1))).map
    fun e₂ ↦ Finset.univ.filter fun j : Fin (2 * m) ↦ j.1 < e₂.1

/-- Full error distribution $\mathcal{D}(L, \mathbf{s}, \mathbf{h})$ combining Steps 1, 2, 3. -/
noncomputable def genDelPMF (m L : ℕ) (s : Fin L → ℕ) (h : Fin L → ℝ)
    (hh0 : ∀ ℓ, 0 ≤ h ℓ) (hsum : (∑ ℓ : Fin L, h ℓ) ≤ 1 / 4) (δ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) : PMF (Finset (Fin (2 * m))) :=
  pmfUnion (genDelStep12PMF m L s h hh0 hsum δ hδ0 hδ1) (genDelStep3PMF m δ)

theorem genDelPMF_def (m L : ℕ) (s : Fin L → ℕ) (h : Fin L → ℝ)
    (hh0 : ∀ ℓ, 0 ≤ h ℓ) (hsum : (∑ ℓ : Fin L, h ℓ) ≤ 1 / 4) (δ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    genDelPMF m L s h hh0 hsum δ hδ0 hδ1 =
      pmfUnion (genDelStep12PMF m L s h hh0 hsum δ hδ0 hδ1) (genDelStep3PMF m δ) := by
  rfl

theorem inIndepDelHull_genDelStep1LayerPMF (m s : ℕ) (hval δ : ℝ)
    (hh0 : 0 ≤ hval) (hδ0 : 0 ≤ δ) (hhl : hval * δ ≤ 1) :
    InIndepDelHull (fun _ ↦ hval * δ) (genDelStep1LayerPMF m s hval δ hh0 hδ0 hhl) := by
  have hu := InIndepDelHull.pmfUnionFin
    (u := fun (b : Fin (genNumBlocks m s)) (j : Fin (2 * m)) ↦
      if j ∈ genBlock m s b.1 then hval * δ else 0)
    (fun b ↦ InIndepDelHull.uniformRate (genBlock m s b.1) (a := 0) (b := hval * δ) le_rfl
      (mul_nonneg hh0 hδ0) hhl)
  refine hu.mono fun j ↦ ?_
  by_cases hex : ∃ b : Fin (genNumBlocks m s), j ∈ genBlock m s b.1
  · rcases hex with ⟨b₀, hb₀⟩
    rw [Finset.sum_eq_single b₀]
    · simp [hb₀]
    · intro b _ hne
      have hdisj : j ∉ genBlock m s b.1 := Finset.disjoint_right.mp
        (genBlock_pairwiseDisjoint m s (Set.mem_univ b) (Set.mem_univ b₀) hne) hb₀
      simp [hdisj]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ b₀))
  · push Not at hex
    rw [Finset.sum_eq_zero fun b _ ↦ ite_eq_right_iff.mpr (fun h ↦ False.elim (hex b h))]
    exact mul_nonneg hh0 hδ0

theorem inIndepDelHull_genDelStep1PMF (m L : ℕ) (s : Fin L → ℕ) (h : Fin L → ℝ)
    (hh0 : ∀ ℓ, 0 ≤ h ℓ) (hsum : (∑ ℓ : Fin L, h ℓ) ≤ 1 / 4) (δ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    InIndepDelHull (fun _ ↦ (∑ ℓ : Fin L, h ℓ) * δ)
      (genDelStep1PMF m L s h hh0 hsum δ hδ0 hδ1) := by
  refine (InIndepDelHull.pmfUnionFin fun ℓ ↦ inIndepDelHull_genDelStep1LayerPMF m (s ℓ) (h ℓ) δ
    (hh0 ℓ) hδ0 (by
      have hℓ_le : h ℓ ≤ 1 / 4 :=
        (Finset.single_le_sum (fun x _ ↦ hh0 x) (Finset.mem_univ ℓ)).trans hsum
      nlinarith)).mono fun _ ↦ ?_
  rw [Finset.sum_mul]

theorem inIndepDelHull_genDelStep1PMF_quarter (m L : ℕ) (s : Fin L → ℕ) (h : Fin L → ℝ)
    (hh0 : ∀ ℓ, 0 ≤ h ℓ) (hsum : (∑ ℓ : Fin L, h ℓ) ≤ 1 / 4) (δ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    InIndepDelHull (fun _ ↦ δ / 4) (genDelStep1PMF m L s h hh0 hsum δ hδ0 hδ1) :=
  (inIndepDelHull_genDelStep1PMF m L s h hh0 hsum δ hδ0 hδ1).mono fun _ ↦ by nlinarith

theorem inIndepDelHull_genDelStep12PMF (m L : ℕ) (s : Fin L → ℕ) (h : Fin L → ℝ)
    (hh0 : ∀ ℓ, 0 ≤ h ℓ) (hsum : (∑ ℓ : Fin L, h ℓ) ≤ 1 / 4) (δ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    InIndepDelHull (fun _ ↦ (∑ ℓ : Fin L, h ℓ + 1 / 4) * δ)
      (genDelStep12PMF m L s h hh0 hsum δ hδ0 hδ1) := by
  have h1 := inIndepDelHull_genDelStep1PMF m L s h hh0 hsum δ hδ0 hδ1
  have h2 := InIndepDelHull.uniformRate (Finset.univ : Finset (Fin (2 * m)))
    (a := 0) (b := δ / 4) le_rfl (by linarith) (by linarith)
  refine (h1.union h2).mono fun j ↦ ?_
  simp only [Finset.mem_univ, ↓reduceIte]
  linarith

theorem inIndepDelHull_genDelStep12PMF_half (m L : ℕ) (s : Fin L → ℕ) (h : Fin L → ℝ)
    (hh0 : ∀ ℓ, 0 ≤ h ℓ) (hsum : (∑ ℓ : Fin L, h ℓ) ≤ 1 / 4) (δ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    InIndepDelHull (fun _ ↦ δ / 2) (genDelStep12PMF m L s h hh0 hsum δ hδ0 hδ1) :=
  (inIndepDelHull_genDelStep12PMF m L s h hh0 hsum δ hδ0 hδ1).mono fun _ ↦ by nlinarith

/-! ### Proposition 5: Total deletion bounds and Step 3 prefix-deletion bound -/

private theorem expect_genDelStep3PMF {m : ℕ} (δ : ℝ) (f : Finset (Fin (2 * m)) → ℝ) :
    (∑ D₃ : Finset (Fin (2 * m)), (genDelStep3PMF m δ D₃).toReal * f D₃) =
      (((Nat.floor (δ * (m : ℝ) / 4) + 1 : ℕ) : ℝ))⁻¹ *
        ∑ e₂ : Fin (Nat.floor (δ * (m : ℝ) / 4) + 1),
          f (Finset.univ.filter fun j : Fin (2 * m) ↦ j.1 < e₂.1) := by
  classical
  let K : ℕ := Nat.floor (δ * (m : ℝ) / 4)
  let pref (e₂ : Fin (K + 1)) : Finset (Fin (2 * m)) :=
    Finset.univ.filter fun j : Fin (2 * m) ↦ j.1 < e₂.1
  have hpt : ∀ D₃ : Finset (Fin (2 * m)), (genDelStep3PMF m δ D₃).toReal =
      (((K + 1 : ℕ) : ℝ))⁻¹ * ∑ e₂ : Fin (K + 1), if pref e₂ = D₃ then 1 else 0 := by
    intro D₃
    dsimp only [genDelStep3PMF]
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun e₂ _ ↦ by
      split_ifs <;> [exact (uniformFintype _).apply_ne_top e₂; exact ENNReal.zero_ne_top])]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e₂ _ ↦ ?_
    dsimp only [pref]
    by_cases h : D₃ = Finset.univ.filter fun j : Fin (2 * m) ↦ j.1 < e₂.1
    · have h' : (Finset.univ.filter fun j : Fin (2 * m) ↦ j.1 < e₂.1) = D₃ := h.symm
      simp only [h', ↓reduceIte, uniformFintype_apply, Fintype.card_fin,
        ENNReal.toReal_inv, ENNReal.toReal_natCast, mul_one]
      rfl
    · have h' : (Finset.univ.filter fun j : Fin (2 * m) ↦ j.1 < e₂.1) ≠ D₃ :=
        fun he ↦ h he.symm
      simp only [h, h', ↓reduceIte, ENNReal.toReal_zero, mul_zero]
  simp_rw [hpt]
  have hpull : (∑ D₃ : Finset (Fin (2 * m)),
      (((K + 1 : ℕ) : ℝ))⁻¹ * (∑ e₂ : Fin (K + 1), if pref e₂ = D₃ then 1 else 0) * f D₃) =
      (((K + 1 : ℕ) : ℝ))⁻¹ * ∑ D₃ : Finset (Fin (2 * m)), ∑ e₂ : Fin (K + 1),
        (if pref e₂ = D₃ then 1 else 0) * f D₃ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun D₃ _ ↦ by rw [mul_assoc, Finset.sum_mul]
  rw [hpull]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e₂ _ ↦ by
    dsimp only [pref]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

theorem prob_genDelPMF_eq_avg {m L : ℕ} (s : Fin L → ℕ) (h : Fin L → ℝ)
    (hh0 : ∀ ℓ, 0 ≤ h ℓ) (hsum : (∑ ℓ : Fin L, h ℓ) ≤ 1 / 4) (δ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (P : Finset (Fin (2 * m)) → Prop) [DecidablePred P] :
    (∑ D : Finset (Fin (2 * m)),
        if P D then (genDelPMF m L s h hh0 hsum δ hδ0 hδ1 D).toReal else 0) =
      (((Nat.floor (δ * (m : ℝ) / 4) + 1 : ℕ) : ℝ))⁻¹ *
        ∑ e₂ : Fin (Nat.floor (δ * (m : ℝ) / 4) + 1),
          ∑ D₂ : Finset (Fin (2 * m)),
            if P (D₂ ∪ Finset.univ.filter fun j : Fin (2 * m) ↦ j.1 < e₂.1) then
              (genDelStep12PMF m L s h hh0 hsum δ hδ0 hδ1 D₂).toReal
            else 0 := by
  have hrew : (∑ D : Finset (Fin (2 * m)),
      if P D then (genDelPMF m L s h hh0 hsum δ hδ0 hδ1 D).toReal else 0) =
      ∑ D : Finset (Fin (2 * m)),
        (genDelPMF m L s h hh0 hsum δ hδ0 hδ1 D).toReal * (if P D then 1 else 0) :=
    Finset.sum_congr rfl fun D _ ↦ by split_ifs <;> ring
  rw [hrew, genDelPMF, expect_pmfUnion]
  simp_rw [expect_genDelStep3PMF]
  have hpull1 : (∑ D₂ : Finset (Fin (2 * m)),
      (genDelStep12PMF m L s h hh0 hsum δ hδ0 hδ1 D₂).toReal *
        ((((Nat.floor (δ * (m : ℝ) / 4) + 1 : ℕ) : ℝ))⁻¹ *
          ∑ e₂ : Fin (Nat.floor (δ * (m : ℝ) / 4) + 1),
            if P (D₂ ∪ Finset.univ.filter fun j : Fin (2 * m) ↦ j.1 < e₂.1) then 1 else 0)) =
      (((Nat.floor (δ * (m : ℝ) / 4) + 1 : ℕ) : ℝ))⁻¹ *
        ∑ D₂ : Finset (Fin (2 * m)), ∑ e₂ : Fin (Nat.floor (δ * (m : ℝ) / 4) + 1),
          if P (D₂ ∪ Finset.univ.filter fun j : Fin (2 * m) ↦ j.1 < e₂.1) then
            (genDelStep12PMF m L s h hh0 hsum δ hδ0 hδ1 D₂).toReal
          else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun D₂ _ ↦ ?_
    rw [mul_left_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun e₂ _ ↦ by split_ifs <;> ring
  rw [hpull1, Finset.sum_comm]

theorem genDelPMF_prob_le_of_step12_avg {m L : ℕ} (s : Fin L → ℕ) (h : Fin L → ℝ)
    (hh0 : ∀ ℓ, 0 ≤ h ℓ) (hsum : (∑ ℓ : Fin L, h ℓ) ≤ 1 / 4) (δ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (P : Finset (Fin (2 * m)) → Prop) [DecidablePred P]
    {B : ℝ}
    (hstep : ∀ e₂ : Fin (Nat.floor (δ * (m : ℝ) / 4) + 1),
      (∑ D₂ : Finset (Fin (2 * m)),
        if P (D₂ ∪ Finset.univ.filter fun j : Fin (2 * m) ↦ j.1 < e₂.1) then
          (genDelStep12PMF m L s h hh0 hsum δ hδ0 hδ1 D₂).toReal else 0) ≤ B) :
    (∑ D : Finset (Fin (2 * m)),
      if P D then (genDelPMF m L s h hh0 hsum δ hδ0 hδ1 D).toReal else 0) ≤ B := by
  rw [prob_genDelPMF_eq_avg]
  let K : ℕ := Nat.floor (δ * (m : ℝ) / 4)
  calc
    (((K + 1 : ℕ) : ℝ))⁻¹ * ∑ e₂ : Fin (K + 1), _
      ≤ (((K + 1 : ℕ) : ℝ))⁻¹ * ∑ _e₂ : Fin (K + 1), B :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e₂ _ ↦ hstep e₂) (by positivity)
    _ = B := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hpos : ((K + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero K)
        field_simp [hpos]

/-- **Proposition 5 (Part 1)**: under $\mathcal{D}(L, \mathbf{s}, \mathbf{h})$, the probability
of deleting strictly more than $\delta m$ bits in `[m]` is at most $\exp(-\delta^2 m / 8)$. -/
theorem genDelPMF_prob_card_inter_left_gt_le_exp {m L : ℕ} (s : Fin L → ℕ) (h : Fin L → ℝ)
    (hh0 : ∀ ℓ, 0 ≤ h ℓ) (hsum : (∑ ℓ : Fin L, h ℓ) ≤ 1 / 4) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (∑ D : Finset (Fin (2 * m)),
      if δ * (m : ℝ) < ((D.filter fun j : Fin (2 * m) ↦ j.1 < m).card : ℝ) then
        (genDelPMF m L s h hh0 hsum δ hδ0 hδ1 D).toReal
      else 0) ≤ Real.exp (-δ ^ 2 * (m : ℝ) / 8) := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Finset.sum_eq_zero fun D _ ↦ by simp]; exact (Real.exp_pos _).le
  · let S : Finset (Fin (2 * m)) := Finset.univ.filter fun j : Fin (2 * m) ↦ j.1 < m
    have hS_card : S.card = m := (card_fin_Ico_eq (by omega)).trans (Nat.sub_zero m)
    have hS_ne : S.Nonempty := Finset.card_pos.mp (by rw [hS_card]; exact hm)
    have hhoeff :=
      (inIndepDelHull_genDelStep12PMF_half m L s h hh0 hsum δ hδ0 hδ1).card_inter_ge_le_exp
        hS_ne (q := δ / 2) (t := δ / 4 * (m : ℝ)) (fun _ _ ↦ le_rfl) (by positivity)
    have hexp_eq : -2 * (δ / 4 * (m : ℝ)) ^ 2 / (S.card : ℝ) = -δ ^ 2 * (m : ℝ) / 8 := by
      rw [hS_card]; have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'; field_simp [hm0]; ring
    rw [hexp_eq] at hhoeff
    refine genDelPMF_prob_le_of_step12_avg s h hh0 hsum δ hδ0 hδ1 _ fun e₂ ↦
      le_trans (Finset.sum_le_sum fun D₂ _ ↦ ?_) hhoeff
    let P₃ : Finset (Fin (2 * m)) := Finset.univ.filter fun j : Fin (2 * m) ↦ j.1 < e₂.1
    have hP₃_card := card_prefixFilter_le (m := m) hδ0 e₂
    change (if δ * (m : ℝ) < (((D₂ ∪ P₃).filter fun j : Fin (2 * m) ↦ j.1 < m).card : ℝ) then
      (genDelStep12PMF m L s h hh0 hsum δ hδ0 hδ1 D₂).toReal else 0) ≤ _
    by_cases hgt : δ * (m : ℝ) < (((D₂ ∪ P₃).filter fun j : Fin (2 * m) ↦ j.1 < m).card : ℝ)
    · have hsub : ((D₂ ∪ P₃).filter fun j : Fin (2 * m) ↦ j.1 < m) ⊆ (D₂ ∩ S) ∪ P₃ := by
        intro j hj; rw [Finset.mem_filter] at hj
        rcases Finset.mem_union.mp hj.1 with hj2 | hj3
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hj2, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hj.2⟩⟩)
        · exact Finset.mem_union_right _ hj3
      have hcard_le : (((D₂ ∪ P₃).filter fun j : Fin (2 * m) ↦ j.1 < m).card : ℝ) ≤
          ((D₂ ∩ S).card : ℝ) + (P₃.card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hge : (δ / 2) * (S.card : ℝ) + (δ / 4 * (m : ℝ)) ≤ ((D₂ ∩ S).card : ℝ) := by
        rw [hS_card]; linarith
      simp only [hgt, hge, ↓reduceIte, le_rfl]
    · simp only [hgt, ↓reduceIte]
      split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]

/-- **Proposition 5 (Part 2, on $D_2$)**: under Step 1 + Step 2,
`Pr[|D₂| > m] ≤ exp(-(1 - δ)^2 * m)` for all `0 ≤ δ ≤ 1`. -/
theorem genDelStep12PMF_prob_card_gt_le_exp {m L : ℕ} (s : Fin L → ℕ) (h : Fin L → ℝ)
    (hh0 : ∀ ℓ, 0 ≤ h ℓ) (hsum : (∑ ℓ : Fin L, h ℓ) ≤ 1 / 4) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (∑ D₂ : Finset (Fin (2 * m)),
      if m < D₂.card then (genDelStep12PMF m L s h hh0 hsum δ hδ0 hδ1 D₂).toReal else 0) ≤
      Real.exp (-(1 - δ) ^ 2 * (m : ℝ)) := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Finset.sum_eq_zero fun D₂ _ ↦ by
      have : D₂ = ∅ := Finset.eq_empty_of_forall_notMem fun x _ ↦ Fin.elim0 x
      simp [this]]
    exact (Real.exp_pos _).le
  · let S : Finset (Fin (2 * m)) := Finset.univ
    have hS_card : S.card = 2 * m := Fintype.card_fin (2 * m)
    have hhoeff :=
      (inIndepDelHull_genDelStep12PMF_half m L s h hh0 hsum δ hδ0 hδ1).card_inter_ge_le_exp
        (Finset.card_pos.mp (by omega) : S.Nonempty)
        (q := δ / 2) (t := (1 - δ) * (m : ℝ)) (fun _ _ ↦ le_rfl) (by nlinarith)
    have hexp_eq : -2 * ((1 - δ) * (m : ℝ)) ^ 2 / (S.card : ℝ) = -(1 - δ) ^ 2 * (m : ℝ) := by
      rw [hS_card, Nat.cast_mul, Nat.cast_ofNat]
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      field_simp [hm0]
    rw [hexp_eq] at hhoeff
    refine le_trans (Finset.sum_le_sum fun D₂ _ ↦ ?_) hhoeff
    by_cases hgt : m < D₂.card
    · have hm1 : (m : ℝ) ≤ (D₂.card : ℝ) := by exact_mod_cast hgt.le
      have hge : (δ / 2) * (S.card : ℝ) + (1 - δ) * (m : ℝ) ≤ ((D₂ ∩ S).card : ℝ) := by
        rw [hS_card, Finset.inter_univ, Nat.cast_mul, Nat.cast_ofNat]; linarith
      simp only [hgt, hge, ↓reduceIte, le_rfl]
    · simp only [hgt, ↓reduceIte]
      split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]

/-- **Proposition 5 (Part 2, full deletion set $D$)**: for all `0 ≤ δ ≤ 4 / 5`,
`Pr[|D| > m] ≤ exp(-(1 - 5 * δ / 4)^2 * m)`. -/
theorem genDelPMF_prob_card_gt_le_exp {m L : ℕ} (s : Fin L → ℕ) (h : Fin L → ℝ)
    (hh0 : ∀ ℓ, 0 ≤ h ℓ) (hsum : (∑ ℓ : Fin L, h ℓ) ≤ 1 / 4) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ45 : δ ≤ 4 / 5) :
    (∑ D : Finset (Fin (2 * m)),
      if m < D.card then
        (genDelPMF m L s h hh0 hsum δ hδ0 (by linarith) D).toReal
      else 0) ≤ Real.exp (-(1 - 5 * δ / 4) ^ 2 * (m : ℝ)) := by
  classical
  have hδ1 : δ ≤ 1 := by linarith
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Finset.sum_eq_zero fun D _ ↦ by
      have : D = ∅ := Finset.eq_empty_of_forall_notMem fun x _ ↦ Fin.elim0 x
      simp [this]]
    exact (Real.exp_pos _).le
  · let S : Finset (Fin (2 * m)) := Finset.univ
    have hS_card : S.card = 2 * m := Fintype.card_fin (2 * m)
    have hhoeff :=
      (inIndepDelHull_genDelStep12PMF_half m L s h hh0 hsum δ hδ0 hδ1).card_inter_ge_le_exp
        (Finset.card_pos.mp (by omega) : S.Nonempty)
        (q := δ / 2) (t := (1 - 5 * δ / 4) * (m : ℝ)) (fun _ _ ↦ le_rfl)
        (mul_nonneg (by linarith) (Nat.cast_nonneg m))
    have hexp_eq : -2 * ((1 - 5 * δ / 4) * (m : ℝ)) ^ 2 / (S.card : ℝ) =
        -(1 - 5 * δ / 4) ^ 2 * (m : ℝ) := by
      rw [hS_card, Nat.cast_mul, Nat.cast_ofNat]
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      field_simp [hm0]
    rw [hexp_eq] at hhoeff
    refine genDelPMF_prob_le_of_step12_avg s h hh0 hsum δ hδ0 hδ1 _ fun e₂ ↦
      le_trans (Finset.sum_le_sum fun D₂ _ ↦ ?_) hhoeff
    let P₃ : Finset (Fin (2 * m)) := Finset.univ.filter fun j : Fin (2 * m) ↦ j.1 < e₂.1
    have hP₃_card := card_prefixFilter_le (m := m) hδ0 e₂
    change (if m < (D₂ ∪ P₃).card then
      (genDelStep12PMF m L s h hh0 hsum δ hδ0 hδ1 D₂).toReal else 0) ≤ _
    by_cases hgt : m < (D₂ ∪ P₃).card
    · have hcard_le : ((D₂ ∪ P₃).card : ℝ) ≤ (D₂.card : ℝ) + (P₃.card : ℝ) := by
        exact_mod_cast Finset.card_union_le D₂ P₃
      have hm1 : (m : ℝ) ≤ ((D₂ ∪ P₃).card : ℝ) := by exact_mod_cast hgt.le
      have hge : (δ / 2) * (S.card : ℝ) + (1 - 5 * δ / 4) * (m : ℝ) ≤ ((D₂ ∩ S).card : ℝ) := by
        rw [hS_card, Finset.inter_univ, Nat.cast_mul, Nat.cast_ofNat]; linarith
      simp only [hgt, hge, ↓reduceIte, le_rfl]
    · simp only [hgt, ↓reduceIte]
      split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]

/-- Combined failure probability bound `badDelProb m δ genDelPMF` for `0 ≤ δ ≤ 4 / 5`. -/
theorem badDelProb_genDelPMF_le {m L : ℕ} (s : Fin L → ℕ) (h : Fin L → ℝ)
    (hh0 : ∀ ℓ, 0 ≤ h ℓ) (hsum : (∑ ℓ : Fin L, h ℓ) ≤ 1 / 4) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ45 : δ ≤ 4 / 5) :
    badDelProb m δ (genDelPMF m L s h hh0 hsum δ hδ0 (by linarith)) ≤
      Real.exp (-δ ^ 2 * (m : ℝ) / 8) + Real.exp (-(1 - 5 * δ / 4) ^ 2 * (m : ℝ)) := by
  classical
  have h1 := genDelPMF_prob_card_inter_left_gt_le_exp (m := m) s h hh0 hsum hδ0 (by linarith)
  have h2 := genDelPMF_prob_card_gt_le_exp (m := m) s h hh0 hsum hδ0 hδ45
  have hbad_eq : badDelProb m δ (genDelPMF m L s h hh0 hsum δ hδ0 (by linarith)) =
      ∑ D : Finset (Fin (2 * m)), if IsGoodDelSet m δ D then 0 else
        (genDelPMF m L s h hh0 hsum δ hδ0 (by linarith) D).toReal := by
    change (∑ D : Finset (Fin (2 * m)), if IsGoodDelSet m δ D then 0 else
      (genDelPMF m L s h hh0 hsum δ hδ0 (by linarith) D).toReal) = _
    refine Finset.sum_congr rfl fun D _ ↦ ?_
    split_ifs <;> rfl
  have hle : badDelProb m δ (genDelPMF m L s h hh0 hsum δ hδ0 (by linarith)) ≤
      (∑ D : Finset (Fin (2 * m)),
        if δ * (m : ℝ) < ((D.filter fun j : Fin (2 * m) ↦ j.1 < m).card : ℝ) then
          (genDelPMF m L s h hh0 hsum δ hδ0 (by linarith) D).toReal else 0) +
      (∑ D : Finset (Fin (2 * m)),
        if m < D.card then
          (genDelPMF m L s h hh0 hsum δ hδ0 (by linarith) D).toReal else 0) := by
    rw [hbad_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun D _ ↦ ?_
    by_cases hgood : IsGoodDelSet m δ D
    · simp only [hgood, ↓reduceIte]; split_ifs <;> positivity
    · simp only [hgood, ↓reduceIte]
      have hbad : m < D.card ∨
          δ * (m : ℝ) < ((D.filter fun j : Fin (2 * m) ↦ j.1 < m).card : ℝ) := by
        by_contra hnot; push Not at hnot; exact hgood ⟨hnot.1, hnot.2⟩
      rcases hbad with hmgt | hleft
      · have hnn : 0 ≤ (if δ * (m : ℝ) <
            ((D.filter fun j : Fin (2 * m) ↦ j.1 < m).card : ℝ) then
            (genDelPMF m L s h hh0 hsum δ hδ0 (by linarith) D).toReal else 0) := by
          split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
        simp only [hmgt, ↓reduceIte]; linarith
      · have hnn : 0 ≤ (if m < D.card then
            (genDelPMF m L s h hh0 hsum δ hδ0 (by linarith) D).toReal else 0) := by
          split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
        simp only [hleft, ↓reduceIte]; linarith
  exact hle.trans (add_le_add h1 h2)

/-! ### Layer-matching sets, gap-tuple lifting, and Lemma 4 concentration (Item 1) -/

/-- Layer-matching set
$F_i = \{\ell \in \mathrm{Fin}\,L \mid h_\ell \neq 0 \land d / 4 \le s_\ell \le d / 2\}$. -/
noncomputable def layerMatchSet {L : ℕ} (s : Fin L → ℕ) (h : Fin L → ℝ) (d : ℕ) :
    Finset (Fin L) := by
  classical
  exact Finset.univ.filter fun ℓ : Fin L ↦
    h ℓ ≠ 0 ∧ (d : ℝ) / 4 ≤ (s ℓ : ℝ) ∧ (s ℓ : ℝ) ≤ (d : ℝ) / 2

theorem mem_layerMatchSet_iff {L : ℕ} (s : Fin L → ℕ) (h : Fin L → ℝ) (d : ℕ) (ℓ : Fin L) :
    ℓ ∈ layerMatchSet s h d ↔ h ℓ ≠ 0 ∧ (d : ℝ) / 4 ≤ (s ℓ : ℝ) ∧ (s ℓ : ℝ) ≤ (d : ℝ) / 2 := by
  classical
  simp [layerMatchSet]

/-- Event `D.card ≤ m` and the lifted `q`-tuple of `T` under `delPreimage D` equals `T'`. -/
def MapsToGapTuple {m q : ℕ} (D : Finset (Fin (2 * m)))
    (T : GapTuple m q) (T' : GapTuple (2 * m) q) : Prop :=
  ∃ hD : D.card ≤ m,
    ∀ r : Fin q,
      delPreimage D ⟨(T.coord r).1, lt_of_lt_of_le (T.coord r).2 (by omega)⟩ = T'.coord r

theorem mapsToGapTuple_iff_liftQuerySet {m q : ℕ} (D : Finset (Fin (2 * m)))
    (T : GapTuple m q) (T' : GapTuple (2 * m) q) :
    MapsToGapTuple D T T' ↔
      ∃ hD : D.card ≤ m, liftQuerySet D hD T.toFinset = T'.toFinset := by
  constructor
  · rintro ⟨hD, hr⟩
    refine ⟨hD, ?_⟩
    ext x
    rw [mem_liftQuerySet_iff, GapTuple.mem_toFinset_iff]
    constructor
    · rintro ⟨j, hj, rfl⟩
      rw [GapTuple.mem_toFinset_iff] at hj; rcases hj with ⟨r, rfl⟩; exact ⟨r, (hr r).symm⟩
    · rintro ⟨r, rfl⟩
      exact ⟨T.coord r, (GapTuple.mem_toFinset_iff T (T.coord r)).mpr ⟨r, rfl⟩, hr r⟩
  · rintro ⟨hD, hset⟩
    refine ⟨hD, ?_⟩
    let f₁ : Fin q → Fin (2 * m) := fun r ↦
      delPreimage D ⟨(T.coord r).1, lt_of_lt_of_le (T.coord r).2 (by omega)⟩
    have hf₁_strict : StrictMono f₁ := fun r₁ r₂ hr ↦
      delPreimage_strictMono D (Fin.lt_def.mpr (Fin.lt_def.mp (T.coord_strictMono hr)))
    have hrange : Set.range (OrderEmbedding.ofStrictMono f₁ hf₁_strict) =
        Set.range (OrderEmbedding.ofStrictMono T'.coord T'.coord_strictMono) := by
      ext x; simp only [OrderEmbedding.coe_ofStrictMono, Set.mem_range, f₁]
      constructor
      · rintro ⟨r, rfl⟩
        have hx : delPreimage D ⟨(T.coord r).1, lt_of_lt_of_le (T.coord r).2 (by omega)⟩ ∈
            liftQuerySet D hD T.toFinset := by
          rw [mem_liftQuerySet_iff]
          exact ⟨T.coord r, (GapTuple.mem_toFinset_iff T (T.coord r)).mpr ⟨r, rfl⟩, rfl⟩
        rw [hset, GapTuple.mem_toFinset_iff] at hx; exact hx
      · rintro ⟨r, rfl⟩
        have hx : T'.coord r ∈ liftQuerySet D hD T.toFinset := by
          rw [hset, GapTuple.mem_toFinset_iff]; exact ⟨r, rfl⟩
        rw [mem_liftQuerySet_iff] at hx; rcases hx with ⟨j, hj, hjeq⟩
        rw [GapTuple.mem_toFinset_iff] at hj; rcases hj with ⟨r₀, rfl⟩; exact ⟨r₀, hjeq⟩
    exact fun r ↦ congrArg (fun g : Fin q ↪o Fin (2 * m) ↦ g r)
      (OrderEmbedding.eq_of_range_eq hrange)

theorem GapTuple.coord_succ_sub_coord {M q : ℕ} (T : GapTuple M q) (j : Fin (q - 1)) :
    (T.coord ⟨j.1 + 1, by omega⟩).1 - (T.coord ⟨j.1, by omega⟩).1 = T.gaps j := by
  have h1 := Finset.add_sum_erase Finset.univ
    (fun i : Fin (q - 1) ↦ if i.1 < j.1 + 1 then T.gaps i else 0) (Finset.mem_univ j)
  have h2 := Finset.add_sum_erase Finset.univ
    (fun i : Fin (q - 1) ↦ if i.1 < j.1 then T.gaps i else 0) (Finset.mem_univ j)
  have heq_er : (∑ i ∈ Finset.univ.erase j, if i.1 < j.1 + 1 then T.gaps i else 0) =
      ∑ i ∈ Finset.univ.erase j, if i.1 < j.1 then T.gaps i else 0 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne : i.1 ≠ j.1 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
    have hiff : i.1 < j.1 + 1 ↔ i.1 < j.1 := by omega
    simp [hiff]
  have hj1 : (if j.1 < j.1 + 1 then T.gaps j else 0) = T.gaps j :=
    ite_eq_left_iff.mpr fun h ↦ False.elim (h (Nat.lt_succ_self _))
  have hj0 : (if j.1 < j.1 then T.gaps j else 0) = 0 :=
    ite_eq_right_iff.mpr fun h ↦ False.elim (Nat.lt_irrefl _ h)
  have hsum : (∑ i : Fin (q - 1), if i.1 < j.1 + 1 then T.gaps i else 0) =
      (∑ i : Fin (q - 1), if i.1 < j.1 then T.gaps i else 0) + T.gaps j := by
    omega
  rw [GapTuple.coord_def, GapTuple.coord_def]
  dsimp only
  omega

theorem GapTuple.coord_zero {M q : ℕ} (hq : 1 ≤ q) (T : GapTuple M q) :
    (T.coord ⟨0, hq⟩).1 = T.start := by
  rw [GapTuple.coord_def]; simp

/-- Lifted `GapTuple (2 * m) q` corresponding to `T : GapTuple m q` under `D` (`D.card ≤ m`). -/
def liftGapTuple {m q : ℕ} (hq : 1 ≤ q) (D : Finset (Fin (2 * m))) (hD : D.card ≤ m)
    (T : GapTuple m q) : GapTuple (2 * m) q :=
  (gapTupleEquivFinset hq).symm
    ⟨liftQuerySet D hD T.toFinset, (card_liftQuerySet D hD T.toFinset).trans T.card_toFinset⟩

theorem liftGapTuple_coord {m q : ℕ} (hq : 1 ≤ q) (D : Finset (Fin (2 * m))) (hD : D.card ≤ m)
    (T : GapTuple m q) (r : Fin q) :
    (liftGapTuple hq D hD T).coord r =
      delPreimage D ⟨(T.coord r).1, lt_of_lt_of_le (T.coord r).2 (by omega)⟩ := by
  have hmaps : MapsToGapTuple D T (liftGapTuple hq D hD T) := by
    rw [mapsToGapTuple_iff_liftQuerySet]
    refine ⟨hD, ?_⟩
    have hEq := congrArg Subtype.val
      ((gapTupleEquivFinset hq).apply_symm_apply
        ⟨liftQuerySet D hD T.toFinset, (card_liftQuerySet D hD T.toFinset).trans T.card_toFinset⟩)
    rw [gapTupleEquivFinset_apply] at hEq
    exact hEq.symm
  rcases hmaps with ⟨_, hr⟩; exact (hr r).symm

theorem mapsToGapTuple_liftGapTuple {m q : ℕ} (hq : 1 ≤ q) (D : Finset (Fin (2 * m)))
    (hD : D.card ≤ m) (T : GapTuple m q) :
    MapsToGapTuple D T (liftGapTuple hq D hD T) :=
  ⟨hD, fun r ↦ (liftGapTuple_coord hq D hD T r).symm⟩

theorem liftRuleQueries_eq_iff_mapsToGapTuple {α β : Type*} {m q : ℕ} (hq : 1 ≤ q) (hqm : q ≤ m)
    (D : Finset (Fin (2 * m))) (hD : D.card ≤ m) (r : NonAdaptiveRule α β m q)
    (T' : GapTuple (2 * m) q) :
    (liftRuleQueries hqm D hD r).1 = T'.toFinset ↔
      MapsToGapTuple D
        ((gapTupleEquivFinset hq).symm
          ⟨(r.toExactQueryRule hqm).queries, (r.toExactQueryRule hqm).card_eq⟩) T' := by
  have hlq : (liftRuleQueries hqm D hD r).1 =
      liftQuerySet D hD (r.toExactQueryRule hqm).queries := by rfl
  rw [hlq, mapsToGapTuple_iff_liftQuerySet]
  have hto : ((gapTupleEquivFinset hq).symm
      ⟨(r.toExactQueryRule hqm).queries, (r.toExactQueryRule hqm).card_eq⟩).toFinset =
      (r.toExactQueryRule hqm).queries := by
    have hEq := congrArg Subtype.val
      ((gapTupleEquivFinset hq).apply_symm_apply
        ⟨(r.toExactQueryRule hqm).queries, (r.toExactQueryRule hqm).card_eq⟩)
    rwa [gapTupleEquivFinset_apply] at hEq
  rw [hto]
  exact ⟨fun heq ↦ ⟨hD, heq⟩, fun ⟨_, heq⟩ ↦ heq⟩

theorem liftGapTuple_gaps {m q : ℕ} (hq : 1 ≤ q) (D : Finset (Fin (2 * m))) (hD : D.card ≤ m)
    (T : GapTuple m q) (j : Fin (q - 1)) :
    (liftGapTuple hq D hD T).gaps j =
      T.gaps j + (D ∩ Finset.Ioo
        ((liftGapTuple hq D hD T).coord ⟨j.1, by omega⟩)
        ((liftGapTuple hq D hD T).coord ⟨j.1 + 1, by omega⟩)).card := by
  rw [← GapTuple.coord_succ_sub_coord _ j, liftGapTuple_coord, liftGapTuple_coord]
  have hlt : (⟨(T.coord ⟨j.1, by omega⟩).1,
      lt_of_lt_of_le (T.coord ⟨j.1, by omega⟩).2 (by omega)⟩ : Fin (2 * m - D.card)) <
      ⟨(T.coord ⟨j.1 + 1, by omega⟩).1,
      lt_of_lt_of_le (T.coord ⟨j.1 + 1, by omega⟩).2 (by omega)⟩ :=
    Fin.lt_def.mpr (Fin.lt_def.mp (T.coord_strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j.1))))
  rw [delPreimage_sub_eq_add_card_inter_Ioo D hlt]
  congr 1
  exact GapTuple.coord_succ_sub_coord T j

private theorem c_log_ineq {q : ℕ} (hq : 3 ≤ q) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    let c : ℝ := 4 * Real.log ((q : ℝ) / ε)
    4 < c ∧ Real.log ((q : ℝ) / ε) ≤ (c - 2) ^ 2 / (2 * c) := by
  intro c
  have hqε_ge6 : (6 : ℝ) ≤ (q : ℝ) / ε := by
    have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    rw [le_div_iff₀ hε0]; nlinarith
  have hexp74 : Real.exp (7 / 4 : ℝ) < 6 := by
    have he : Real.exp 1 < 2.75 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hpow : Real.exp (7 / 4 : ℝ) ^ 4 < (6 : ℝ) ^ 4 := by
      have hexp7 : Real.exp (7 / 4 : ℝ) ^ 4 = (Real.exp 1) ^ 7 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; norm_num
      rw [hexp7]
      exact (pow_lt_pow_left₀ he (Real.exp_pos _).le (by norm_num)).trans (by norm_num)
    by_contra hnot; push Not at hnot
    linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 6) hnot 4]
  have hu_ge : (7 / 4 : ℝ) < Real.log ((q : ℝ) / ε) := by
    have h1 := Real.log_lt_log (Real.exp_pos _) hexp74
    rw [Real.log_exp] at h1
    exact lt_of_lt_of_le h1 (Real.log_le_log (by norm_num) hqε_ge6)
  refine ⟨by dsimp only [c]; linarith, ?_⟩
  rw [le_div_iff₀ (by dsimp only [c]; linarith)]
  nlinarith [hu_ge]

/-- **Lemma 4 (Item 1, single-coordinate bound)**: for any `j : Fin (q - 1)`,
the probability that `D.card ≤ m` and `(liftGapTuple hq D hD T).gaps j > c * T.gaps j`
is at most `ε / (q - 1)`. -/
theorem genDelPMF_prob_gap_gt_le {m L q : ℕ} (s : Fin L → ℕ) (h : Fin L → ℝ)
    (hh0 : ∀ ℓ, 0 ≤ h ℓ) (hsum : (∑ ℓ : Fin L, h ℓ) ≤ 1 / 4)
    {δ ε : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hq : 3 ≤ q) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (T : GapTuple m q) (j : Fin (q - 1)) :
    let c : ℝ := 4 * Real.log ((q : ℝ) / ε)
    (∑ D : Finset (Fin (2 * m)),
      if hD : D.card ≤ m then
        if c * (T.gaps j : ℝ) < ((liftGapTuple (by omega) D hD T).gaps j : ℝ) then
          (genDelPMF m L s h hh0 hsum δ hδ0 hδ1 D).toReal
        else 0
      else 0) ≤ ε / ((q - 1 : ℕ) : ℝ) := by
  classical
  intro c
  obtain ⟨hc4, hcu⟩ := c_log_ineq hq hε0 hε1
  let d : ℕ := T.gaps j
  have hd_pos : 1 ≤ d := T.gaps_pos j
  let Llen : ℕ := Nat.floor (c * (d : ℝ))
  have hLlen_pos : 1 ≤ Llen := by
    rw [Nat.succ_le_iff, Nat.floor_pos]
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
    nlinarith
  have hLlen_lt : c * (d : ℝ) < (Llen : ℝ) + 1 := Nat.lt_floor_add_one _
  have hLlen_le : (Llen : ℝ) ≤ c * (d : ℝ) := Nat.floor_le (by positivity)
  let kL : Fin m := T.coord ⟨j.1, by omega⟩
  let rhs : ℝ := ε / ((q - 1 : ℕ) : ℝ)
  have hrew : (∑ D : Finset (Fin (2 * m)),
      if hD : D.card ≤ m then
        if c * (T.gaps j : ℝ) < ((liftGapTuple (by omega) D hD T).gaps j : ℝ) then
          (genDelPMF m L s h hh0 hsum δ hδ0 hδ1 D).toReal
        else 0
      else 0) =
      ∑ D : Finset (Fin (2 * m)),
        if ∃ hD : D.card ≤ m, c * (d : ℝ) < ((liftGapTuple (by omega) D hD T).gaps j : ℝ) then
          (genDelPMF m L s h hh0 hsum δ hδ0 hδ1 D).toReal else 0 :=
    Finset.sum_congr rfl fun D _ ↦ by by_cases hD : D.card ≤ m <;> simp [hD, d]
  rw [hrew]
  refine genDelPMF_prob_le_of_step12_avg s h hh0 hsum δ hδ0 hδ1 _ fun e₂ ↦ ?_
  let P₃ : Finset (Fin (2 * m)) := Finset.univ.filter fun x : Fin (2 * m) ↦ x.1 < e₂.1
  let Ju (u : Fin (2 * m)) : Finset (Fin (2 * m)) :=
    Finset.univ.filter fun v : Fin (2 * m) ↦ u.1 < v.1 ∧ v.1 ≤ u.1 + Llen
  let EvU (u : Fin (2 * m)) (D₂ : Finset (Fin (2 * m))) : Prop :=
    e₂.1 ≤ u.1 ∧ u ∉ D₂ ∧ kL.1 + ((D₂ ∪ P₃) ∩ Finset.Iio u).card = u.1
  let EvBig (u : Fin (2 * m)) (D₂ : Finset (Fin (2 * m))) : Prop :=
    (Llen - d + 1 : ℕ) ≤ (D₂ ∩ Ju u).card
  have hEvU_disj : ∀ D₂ (u₁ u₂ : Fin (2 * m)), EvU u₁ D₂ → EvU u₂ D₂ → u₁ = u₂ := by
    intro D₂ u₁ u₂ h₁ h₂
    by_contra hne
    wlog hlt : u₁.1 < u₂.1 generalizing u₁ u₂
    · exact this u₂ u₁ h₂ h₁ (Ne.symm hne) (Nat.lt_of_le_of_ne (not_lt.mp hlt)
        (fun h ↦ hne (Fin.ext h.symm)))
    let D := D₂ ∪ P₃
    have hsub : insert u₁ (Dᶜ ∩ Finset.Iio u₁) ⊆ Dᶜ ∩ Finset.Iio u₂ := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · refine Finset.mem_inter.mpr ⟨Finset.mem_compl.mpr ?_, Finset.mem_Iio.mpr hlt⟩
        intro hxD
        rcases Finset.mem_union.mp hxD with hx2 | hx3
        · exact h₁.2.1 hx2
        · have := (Finset.mem_filter.mp hx3).2; omega
      · rw [Finset.mem_inter, Finset.mem_Iio] at hx1 ⊢
        exact ⟨hx1.1, lt_trans hx1.2 hlt⟩
    have hnot : u₁ ∉ Dᶜ ∩ Finset.Iio u₁ := fun hx ↦
      lt_irrefl u₁ (Finset.mem_Iio.mp (Finset.mem_inter.mp hx).2)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot] at hcard
    have hc1 := card_inter_add_compl_inter D (Finset.Iio u₁)
    have hc2 := card_inter_add_compl_inter D (Finset.Iio u₂)
    rw [Fin.card_Iio] at hc1 hc2
    have he1 := h₁.2.2; have he2 := h₂.2.2
    change kL.1 + (D ∩ Finset.Iio u₁).card = u₁.1 at he1
    change kL.1 + (D ∩ Finset.Iio u₂).card = u₂.1 at he2
    omega
  have himpl : ∀ D₂ : Finset (Fin (2 * m)),
      (∃ hD : (D₂ ∪ P₃).card ≤ m,
        c * (d : ℝ) < ((liftGapTuple (by omega) (D₂ ∪ P₃) hD T).gaps j : ℝ)) →
      ∃ u : Fin (2 * m), u.1 + Llen < 2 * m ∧ EvU u D₂ ∧ EvBig u D₂ := by
    rintro D₂ ⟨hD, hgap_gt⟩
    let D := D₂ ∪ P₃
    let T' := liftGapTuple (by omega) D hD T
    let u : Fin (2 * m) := T'.coord ⟨j.1, by omega⟩
    let v : Fin (2 * m) := T'.coord ⟨j.1 + 1, by omega⟩
    have hu_pre : delPreimage D ⟨kL.1, lt_of_lt_of_le kL.2 (by dsimp only [D]; omega)⟩ = u :=
      (liftGapTuple_coord (by omega) D hD T ⟨j.1, by omega⟩).symm
    have hu_eq := (delPreimage_eq_iff D ⟨kL.1, _⟩ u).mp hu_pre
    have hv_sub : v.1 - u.1 = T'.gaps j := GapTuple.coord_succ_sub_coord T' j
    have hgap_ge : Llen + 1 ≤ T'.gaps j := by
      have hlt_nat : Llen < T'.gaps j := by exact_mod_cast lt_of_le_of_lt hLlen_le hgap_gt
      omega
    have hu_ev : EvU u D₂ := ⟨by
      by_contra hnot; apply hu_eq.1
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩),
      fun h2 ↦ hu_eq.1 (Finset.mem_union_left _ h2), hu_eq.2⟩
    have hJu_sub : Ju u ⊆ Finset.Ioo u v := by
      intro x hx
      simp only [Ju, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact Finset.mem_Ioo.mpr ⟨Fin.lt_def.mpr hx.1, Fin.lt_def.mpr (by omega)⟩
    have hJu_card : (Ju u).card = Llen := by
      have hJu_eq : Ju u = Finset.univ.filter fun w : Fin (2 * m) ↦
          u.1 + 1 ≤ w.1 ∧ w.1 < u.1 + Llen + 1 := by
        ext w
        simp only [Ju, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, Nat.lt_succ_of_le h2⟩,
          fun ⟨h1, h2⟩ ↦ ⟨h1, Nat.lt_succ_iff.mp h2⟩⟩
      have hle_2m : u.1 + Llen + 1 ≤ 2 * m := by have := v.2; omega
      rw [hJu_eq, card_fin_Ico_eq hle_2m]; omega
    have hd_le_Llen : d ≤ Llen := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
      have hlt_r : (d : ℝ) < (Llen : ℝ) + 1 := by nlinarith
      exact Nat.lt_succ_iff.mp (by exact_mod_cast hlt_r)
    have hIoo_del : (D ∩ Finset.Ioo u v).card = T'.gaps j - d := by
      have hg := liftGapTuple_gaps (by omega) D hD T j
      change T'.gaps j = d + (D ∩ Finset.Ioo u v).card at hg
      omega
    have hle_gaps : d ≤ T'.gaps j := by
      have hg := liftGapTuple_gaps (by omega) D hD T j
      change T'.gaps j = d + (D ∩ Finset.Ioo u v).card at hg
      omega
    have hIoo_c : (Finset.Ioo u v).card = T'.gaps j - 1 := by
      have hIoo_eq : Finset.Ioo u v =
          Finset.univ.filter fun w : Fin (2 * m) ↦ u.1 + 1 ≤ w.1 ∧ w.1 < v.1 := by
        ext w; simp only [Finset.mem_Ioo, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.lt_def]; omega
      rw [hIoo_eq, card_fin_Ico_eq v.2.le]; omega
    have hDc_Ioo : (Dᶜ ∩ Finset.Ioo u v).card = d - 1 := by
      have := card_inter_add_compl_inter D (Finset.Ioo u v); omega
    have hDc_Ju : (Dᶜ ∩ Ju u).card ≤ d - 1 :=
      (Finset.card_le_card (Finset.inter_subset_inter Subset.rfl hJu_sub)).trans_eq hDc_Ioo
    have hD_Ju : Llen - (d - 1) ≤ (D ∩ Ju u).card := by
      have hpart := card_inter_add_compl_inter D (Ju u)
      rw [hJu_card] at hpart
      omega
    have hD₂_Ju : D ∩ Ju u = D₂ ∩ Ju u := by
      ext x; simp only [Finset.mem_inter, D, Finset.mem_union, Ju, Finset.mem_filter,
        Finset.mem_univ, true_and, P₃]
      exact ⟨fun ⟨hx, hJ⟩ ↦ ⟨hx.elim id (fun hx3 ↦ by have := hu_ev.1; omega), hJ⟩,
        fun ⟨hx2, hJ⟩ ↦ ⟨Or.inl hx2, hJ⟩⟩
    refine ⟨u, lt_trans (by omega : u.1 + Llen < v.1) v.2, hu_ev, ?_⟩
    change Llen - d + 1 ≤ (D₂ ∩ Ju u).card
    rw [← hD₂_Ju]; omega
  refine le_trans (Finset.sum_le_sum fun D₂ _ ↦ ?_) ((inIndepDelHull_genDelStep12PMF_half m L s h
    hh0 hsum δ hδ0 hδ1).prob_le (fun D₂ ↦ ∃ u : Fin (2 * m),
      u.1 + Llen < 2 * m ∧ EvU u D₂ ∧ EvBig u D₂) (by positivity) fun p hp0 hp1 hpu ↦ ?_)
  · change (if ∃ hD : (D₂ ∪ P₃).card ≤ m,
        c * (d : ℝ) < ((liftGapTuple (by omega) (D₂ ∪ P₃) hD T).gaps j : ℝ) then
      (genDelStep12PMF m L s h hh0 hsum δ hδ0 hδ1 D₂).toReal else 0) ≤ _
    by_cases hP : ∃ hD : (D₂ ∪ P₃).card ≤ m,
        c * (d : ℝ) < ((liftGapTuple (by omega) (D₂ ∪ P₃) hD T).gaps j : ℝ)
    · have hex : ∃ u : Fin (2 * m), u.1 + Llen < 2 * m ∧ EvU u D₂ ∧ EvBig u D₂ := himpl D₂ hP
      simp only [hP, hex, ↓reduceIte, le_rfl]
    · simp only [hP, ↓reduceIte]; split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
  · have hunion : (∑ D₂, if ∃ u : Fin (2 * m), u.1 + Llen < 2 * m ∧ EvU u D₂ ∧ EvBig u D₂ then
        (indepDelPMF p hp0 hp1 D₂).toReal else 0) ≤
        ∑ u : Fin (2 * m), if u.1 + Llen < 2 * m then
          ∑ D₂, (indepDelPMF p hp0 hp1 D₂).toReal *
            ((if EvU u D₂ then (1 : ℝ) else 0) * (if EvBig u D₂ then 1 else 0)) else 0 := by
      have h1 : ∀ D₂ : Finset (Fin (2 * m)),
          (if ∃ u : Fin (2 * m), u.1 + Llen < 2 * m ∧ EvU u D₂ ∧ EvBig u D₂ then
            (indepDelPMF p hp0 hp1 D₂).toReal else 0) ≤
          ∑ u : Fin (2 * m), if u.1 + Llen < 2 * m then
            (indepDelPMF p hp0 hp1 D₂).toReal *
              ((if EvU u D₂ then (1 : ℝ) else 0) * (if EvBig u D₂ then 1 else 0)) else 0 := by
        intro D₂
        by_cases hex : ∃ u : Fin (2 * m), u.1 + Llen < 2 * m ∧ EvU u D₂ ∧ EvBig u D₂
        · rcases hex with ⟨u₀, hu₀_lt, hu₀_ev, hu₀_big⟩
          have hle := Finset.single_le_sum (f := fun u : Fin (2 * m) ↦
            if u.1 + Llen < 2 * m then (indepDelPMF p hp0 hp1 D₂).toReal *
              ((if EvU u D₂ then (1 : ℝ) else 0) * (if EvBig u D₂ then 1 else 0)) else 0)
            (fun u _ ↦ by
              by_cases hlt : u.1 + Llen < 2 * m <;> by_cases hE : EvU u D₂ <;>
                by_cases hB : EvBig u D₂ <;> simp only [hlt, hE, hB, ↓reduceIte, mul_one, mul_zero]
              · exact ENNReal.toReal_nonneg
              all_goals exact le_rfl)
            (Finset.mem_univ u₀)
          have heq_u₀ : (if u₀.1 + Llen < 2 * m then (indepDelPMF p hp0 hp1 D₂).toReal *
              ((if EvU u₀ D₂ then (1 : ℝ) else 0) * (if EvBig u₀ D₂ then 1 else 0)) else 0) =
              (indepDelPMF p hp0 hp1 D₂).toReal := by
            simp only [hu₀_lt, hu₀_ev, hu₀_big, ↓reduceIte, mul_one]
          rw [heq_u₀] at hle
          have hex' : ∃ u : Fin (2 * m), u.1 + Llen < 2 * m ∧ EvU u D₂ ∧ EvBig u D₂ :=
            ⟨u₀, hu₀_lt, hu₀_ev, hu₀_big⟩
          simp only [hex', ↓reduceIte]
          exact hle
        · simp only [hex, ↓reduceIte]
          exact Finset.sum_nonneg fun u _ ↦ by
            by_cases hlt : u.1 + Llen < 2 * m <;> by_cases hE : EvU u D₂ <;>
              by_cases hB : EvBig u D₂ <;> simp only [hlt, hE, hB, ↓reduceIte, mul_one, mul_zero]
            · exact False.elim (hex ⟨u, hlt, hE, hB⟩)
            all_goals exact le_rfl
      calc
        _ ≤ ∑ D₂, ∑ u : Fin (2 * m), if u.1 + Llen < 2 * m then
            (indepDelPMF p hp0 hp1 D₂).toReal *
              ((if EvU u D₂ then (1 : ℝ) else 0) * (if EvBig u D₂ then 1 else 0)) else 0 :=
          Finset.sum_le_sum fun D₂ _ ↦ h1 D₂
        _ = ∑ u : Fin (2 * m), ∑ D₂, if u.1 + Llen < 2 * m then
            (indepDelPMF p hp0 hp1 D₂).toReal *
              ((if EvU u D₂ then (1 : ℝ) else 0) * (if EvBig u D₂ then 1 else 0)) else 0 :=
          Finset.sum_comm
        _ = _ := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          by_cases hlt : u.1 + Llen < 2 * m <;> simp [hlt]
    have hu_term : ∀ u : Fin (2 * m), u.1 + Llen < 2 * m →
        (∑ D₂, (indepDelPMF p hp0 hp1 D₂).toReal *
          ((if EvU u D₂ then (1 : ℝ) else 0) * (if EvBig u D₂ then 1 else 0))) ≤
        rhs * ∑ D₂, (indepDelPMF p hp0 hp1 D₂).toReal * (if EvU u D₂ then 1 else 0) := by
      intro u hu_lt
      let S_u : Finset (Fin (2 * m)) := Finset.Iic u
      have hEvU_dep : ∀ D₂, EvU u D₂ ↔ EvU u (D₂ ∩ S_u) := fun D₂ ↦ by
        have hm1 : u ∉ D₂ ↔ u ∉ D₂ ∩ S_u := by simp [S_u]
        have hm2 : (D₂ ∪ P₃) ∩ Finset.Iio u = ((D₂ ∩ S_u) ∪ P₃) ∩ Finset.Iio u := by
          ext x; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_Iio, S_u, Finset.mem_Iic]
          exact ⟨fun ⟨hx, hxu⟩ ↦ ⟨hx.elim (fun h ↦ Or.inl ⟨h, hxu.le⟩) Or.inr, hxu⟩,
            fun ⟨hx, hxu⟩ ↦ ⟨hx.elim (fun h ↦ Or.inl h.1) Or.inr, hxu⟩⟩
        simp only [EvU, hm1, hm2]
      have hJu_sub_compl : Ju u ⊆ S_uᶜ := fun v hv ↦ by
        simp only [Ju, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        simp [S_u, Fin.le_def, not_le.mpr hv.1]
      have hEvBig_dep : ∀ D₂, EvBig u D₂ ↔ EvBig u (D₂ ∩ S_uᶜ) := fun D₂ ↦ by
        have hEq : D₂ ∩ Ju u = (D₂ ∩ S_uᶜ) ∩ Ju u := by
          rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hJu_sub_compl]
        simp only [EvBig, hEq]
      have hsplit : (∑ D₂, (indepDelPMF p hp0 hp1 D₂).toReal *
          ((if EvU u D₂ then (1 : ℝ) else 0) * (if EvBig u D₂ then 1 else 0))) =
          (∑ D₂, (indepDelPMF p hp0 hp1 D₂).toReal * (if EvU u D₂ then 1 else 0)) *
          (∑ D₂, (indepDelPMF p hp0 hp1 D₂).toReal * (if EvBig u D₂ then 1 else 0)) := by
        have h1 := expect_indepDelPMF_inter_compl_mul p hp0 hp1 S_u
          (fun A ↦ if EvU u A then 1 else 0) (fun B ↦ if EvBig u B then 1 else 0)
        have hA : ∀ D₂, (if EvU u (D₂ ∩ S_u) then (1 : ℝ) else 0) =
            (if EvU u D₂ then 1 else 0) := fun D₂ ↦ by simp [← hEvU_dep D₂]
        have hB : ∀ D₂, (if EvBig u (D₂ ∩ S_uᶜ) then (1 : ℝ) else 0) =
            (if EvBig u D₂ then 1 else 0) := fun D₂ ↦ by simp [← hEvBig_dep D₂]
        simp_rw [hA, hB] at h1
        exact h1
      have hJu_card : (Ju u).card = Llen := by
        have hJu_eq : Ju u = Finset.univ.filter fun w : Fin (2 * m) ↦
            u.1 + 1 ≤ w.1 ∧ w.1 < u.1 + Llen + 1 := by
          ext w
          simp only [Ju, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, Nat.lt_succ_of_le h2⟩,
            fun ⟨h1, h2⟩ ↦ ⟨h1, Nat.lt_succ_iff.mp h2⟩⟩
        rw [hJu_eq, card_fin_Ico_eq hu_lt]; omega
      have hhoeff_u : (∑ D₂, (indepDelPMF p hp0 hp1 D₂).toReal *
          (if EvBig u D₂ then 1 else 0)) ≤ rhs := by
        let t_val : ℝ := ((Llen - d + 1 : ℕ) : ℝ) - (δ / 2) * (Llen : ℝ)
        have ht_ge : (c - 2) / 2 * (d : ℝ) ≤ t_val := by
          have hsub_cast : (Llen : ℝ) - (d : ℝ) + 1 ≤ ((Llen - d + 1 : ℕ) : ℝ) := by
            rcases le_or_gt d Llen with hle | hgt
            · rw [Nat.cast_add, Nat.cast_sub hle, Nat.cast_one]
            · rw [Nat.sub_eq_zero_of_le hgt.le, zero_add, Nat.cast_one]
              have : (Llen : ℝ) - (d : ℝ) < 0 := by exact_mod_cast (by omega : (Llen : ℤ) - d < 0)
              linarith
          have hcd : (c - 2) / 2 * (d : ℝ) ≤ (1 - δ / 2) * (Llen : ℝ) - (d : ℝ) + 1 := by nlinarith
          dsimp only [t_val]; linarith
        have hc2_nn : 0 ≤ c - 2 := by linarith
        have ht_nonneg : 0 ≤ t_val := by
          have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
          linarith [show 0 ≤ (c - 2) / 2 * (d : ℝ) by positivity]
        have h2 := indepDelPMF_card_inter_ge_le_exp p hp0 hp1
          (Finset.card_pos.mp (by rw [hJu_card]; exact hLlen_pos) : (Ju u).Nonempty)
          (q := δ / 2) (t := t_val) (fun j _ ↦ hpu j) ht_nonneg
        have hrew_sum : (∑ D₂, (indepDelPMF p hp0 hp1 D₂).toReal *
            (if EvBig u D₂ then 1 else 0)) =
            ∑ D₂, if (δ / 2) * ((Ju u).card : ℝ) + t_val ≤ ((D₂ ∩ Ju u).card : ℝ) then
              (indepDelPMF p hp0 hp1 D₂).toReal else 0 := by
          refine Finset.sum_congr rfl fun D₂ _ ↦ ?_
          have hiff : EvBig u D₂ ↔
              (δ / 2) * ((Ju u).card : ℝ) + t_val ≤ ((D₂ ∩ Ju u).card : ℝ) := by
            dsimp only [EvBig, t_val]; rw [hJu_card]
            constructor <;> intro hle
            · have : ((Llen - d + 1 : ℕ) : ℝ) ≤ ((D₂ ∩ Ju u).card : ℝ) := by exact_mod_cast hle
              linarith
            · have : ((Llen - d + 1 : ℕ) : ℝ) ≤ ((D₂ ∩ Ju u).card : ℝ) := by linarith
              exact_mod_cast this
          by_cases h : EvBig u D₂ <;> [simp [h, hiff.mp h]; simp [h, mt hiff.mpr h]]
        rw [hrew_sum]
        refine h2.trans ?_
        have hLlen_rpos : (0 : ℝ) < (Llen : ℝ) := by exact_mod_cast hLlen_pos
        have hc_pos : 0 < c := by linarith
        have hsq : ((c - 2) / 2 * (d : ℝ)) ^ 2 ≤ t_val ^ 2 := by
          have hnn : 0 ≤ (c - 2) / 2 * (d : ℝ) := by positivity
          nlinarith
        have hexp_le : -2 * t_val ^ 2 / ((Ju u).card : ℝ) ≤ -Real.log ((q : ℝ) / ε) := by
          rw [hJu_card, neg_mul, neg_div, neg_le_neg_iff]
          calc
            Real.log ((q : ℝ) / ε) ≤ (c - 2) ^ 2 / (2 * c) := hcu
            _ ≤ (c - 2) ^ 2 / (2 * c) * (d : ℝ) :=
              le_mul_of_one_le_right (by positivity) (by exact_mod_cast hd_pos)
            _ = 2 * ((c - 2) / 2 * (d : ℝ)) ^ 2 / (c * (d : ℝ)) := by
              have hd0 : (d : ℝ) ≠ 0 := by positivity
              field_simp [hc_pos.ne', hd0]
            _ ≤ 2 * t_val ^ 2 / (Llen : ℝ) :=
              div_le_div₀ (by positivity) (by linarith) hLlen_rpos hLlen_le
        calc
          Real.exp (-2 * t_val ^ 2 / ((Ju u).card : ℝ))
            ≤ Real.exp (-Real.log ((q : ℝ) / ε)) := Real.exp_le_exp.mpr hexp_le
          _ = ε / (q : ℝ) := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
          _ ≤ rhs := div_le_div_of_nonneg_left hε0.le
              (by exact_mod_cast (by omega : 0 < q - 1)) (by exact_mod_cast Nat.sub_le q 1)
      rw [hsplit, mul_comm rhs]
      exact mul_le_mul_of_nonneg_left hhoeff_u (Finset.sum_nonneg fun D₂ _ ↦
        mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num))
    calc
      _ ≤ ∑ u : Fin (2 * m), if u.1 + Llen < 2 * m then
          ∑ D₂, (indepDelPMF p hp0 hp1 D₂).toReal *
            ((if EvU u D₂ then (1 : ℝ) else 0) * (if EvBig u D₂ then 1 else 0)) else 0 := hunion
      _ ≤ ∑ u : Fin (2 * m), rhs * ∑ D₂, (indepDelPMF p hp0 hp1 D₂).toReal *
            (if EvU u D₂ then 1 else 0) := by
          refine Finset.sum_le_sum fun u _ ↦ ?_
          by_cases hlt : u.1 + Llen < 2 * m
          · simp only [hlt, ↓reduceIte]; exact hu_term u hlt
          · simp only [hlt, ↓reduceIte]
            exact mul_nonneg (by positivity) (Finset.sum_nonneg fun D₂ _ ↦
              mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num))
      _ = rhs * ∑ D₂, (indepDelPMF p hp0 hp1 D₂).toReal *
            ∑ u : Fin (2 * m), if EvU u D₂ then 1 else 0 := by
          rw [← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun D₂ _ ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ rhs * ∑ D₂, (indepDelPMF p hp0 hp1 D₂).toReal * 1 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun D₂ _ ↦
            mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg) (by positivity)
          by_cases hex : ∃ u₀ : Fin (2 * m), EvU u₀ D₂
          · rcases hex with ⟨u₀, hu₀⟩
            rw [Finset.sum_eq_single u₀
              (fun u _ hne ↦ by simp [mt (fun h ↦ hEvU_disj D₂ u u₀ h hu₀) hne])
              (fun hnot ↦ False.elim (hnot (Finset.mem_univ u₀)))]
            simp [hu₀]
          · push Not at hex; rw [Finset.sum_eq_zero fun u _ ↦ by simp [hex u]]; norm_num
      _ = rhs := by simp_rw [mul_one]; rw [pmf_sum_toReal_eq_one, mul_one]

/-- **Lemma 4 (Item 1, union bound)**: under $\mathcal{D}(L, \mathbf{s}, \mathbf{h})$, with
`c = 4 * Real.log (q / ε)`, the probability that `D.card ≤ m` and at least one gap expands beyond
`c * T.gaps j` is at most `ε`. -/
theorem genDelPMF_prob_exists_gap_gt_le {m L q : ℕ} (s : Fin L → ℕ) (h : Fin L → ℝ)
    (hh0 : ∀ ℓ, 0 ≤ h ℓ) (hsum : (∑ ℓ : Fin L, h ℓ) ≤ 1 / 4)
    {δ ε : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hq : 3 ≤ q) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (T : GapTuple m q) :
    let c : ℝ := 4 * Real.log ((q : ℝ) / ε)
    (∑ D : Finset (Fin (2 * m)),
      if hD : D.card ≤ m then
        if ∃ j : Fin (q - 1),
            c * (T.gaps j : ℝ) < ((liftGapTuple (by omega) D hD T).gaps j : ℝ) then
          (genDelPMF m L s h hh0 hsum δ hδ0 hδ1 D).toReal
        else 0
      else 0) ≤ ε := by
  classical
  intro c
  calc
    (∑ D : Finset (Fin (2 * m)), _)
      ≤ ∑ D : Finset (Fin (2 * m)), ∑ j : Fin (q - 1),
          if hD : D.card ≤ m then
            if c * (T.gaps j : ℝ) < ((liftGapTuple (by omega) D hD T).gaps j : ℝ) then
              (genDelPMF m L s h hh0 hsum δ hδ0 hδ1 D).toReal else 0 else 0 := by
        refine Finset.sum_le_sum fun D _ ↦ ?_
        by_cases hD : D.card ≤ m
        · simp only [hD, ↓reduceDIte]
          by_cases hex : ∃ j : Fin (q - 1),
              c * (T.gaps j : ℝ) < ((liftGapTuple (by omega) D hD T).gaps j : ℝ)
          · rcases hex with ⟨j₀, hj₀⟩
            have hex' : ∃ j : Fin (q - 1),
                c * (T.gaps j : ℝ) < ((liftGapTuple (by omega) D hD T).gaps j : ℝ) := ⟨j₀, hj₀⟩
            simp only [hex', ↓reduceIte]
            have hle := Finset.single_le_sum (f := fun j : Fin (q - 1) ↦
              if hD : D.card ≤ m then
                if c * (T.gaps j : ℝ) < ((liftGapTuple (by omega) D hD T).gaps j : ℝ) then
                  (genDelPMF m L s h hh0 hsum δ hδ0 hδ1 D).toReal else 0 else 0)
              (fun j _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
              (Finset.mem_univ j₀)
            simpa [hD, hj₀] using hle
          · simp only [hex, ↓reduceIte]
            exact Finset.sum_nonneg fun j _ ↦ by
              split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
        · simp [hD]
    _ = ∑ j : Fin (q - 1), ∑ D : Finset (Fin (2 * m)), _ := Finset.sum_comm
    _ ≤ ∑ _j : Fin (q - 1), (ε / ((q - 1 : ℕ) : ℝ)) :=
        Finset.sum_le_sum fun j _ ↦ genDelPMF_prob_gap_gt_le s h hh0 hsum hδ0 hδ1 hq hε0 hε1 T j
    _ = ε := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hpos : ((q - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hpos]

end Papers.arxiv_2111_01060
