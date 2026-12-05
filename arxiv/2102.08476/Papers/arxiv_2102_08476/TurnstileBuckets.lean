module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew McGregor, David Tench, Hoa T. Vu,
   "Maximum Coverage in the Data Stream Model: Parameterized and Generalized", arXiv:2102.08476,
   https://arxiv.org/abs/2102.08476. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_08476.Defs
public import Papers.arxiv_2102_08476.Sketches
public import Papers.arxiv_2102_08476.L0Sampler
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Computability.Streaming.DistinctElements
import CslibFrontier.Foundations.Combinatorics.SmallSubsets
import CslibFrontier.Foundations.Data.Finset.LowestInsert
import CslibFrontier.Foundations.Data.Nat.Choose.Sum
import CslibFrontier.Probability.PairwiseIndependentHash
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turnstile Bucketing, Sketch Pool, and Dyadic Subsampling (`arXiv:2102.08476`, Section 6.2)

This module provides the structural building blocks for Section 6.2 (`sec:deletion-streams-2`,
`main.tex:672-685`) of McGregor, Tench, and Vu (`arXiv:2102.08476`):

1. **Turnstile specifications & geometric size bucketing** (`TurnstileMultLE`,
   `TurnstileMaxCoverageValApproxRel`, `sizeBucket`, `sizeBucket_ratio_le`).
2. **Seed-independent `F₀`-sketch pool** (`SmallSkSet`, `SketchPool`, `card_sketchPool_le`,
   `encodeSk`, `decodeSk`, `decodeSk_encodeSk`, `f0MergeFinset_decodeSk_image`).
3. **Pairwise-independent dyadic subsampling concentration** (`dyadic_subsample_error_le`).
4. **Top-down greedy bucket recovery** (`TurnstileApproxState`, `TurnstileApproxSeed`,
   `clampedLevel`, `greedyBucketRecover`, `greedyBucketRecover_spec`).
-/

public section

namespace Papers.arxiv_2102_08476

open Finset Fintype Cslib.Streaming Cslib.Probability
open scoped BigOperators

/-! ### Turnstile Specifications and Geometric Bucketing -/

section SpecsAndBuckets

/-- Turnstile multiplicity bound: every universe element belongs to at most `r` active sets in
`activeSets s`. -/
@[expose] def TurnstileMultLE {α : Type*} [DecidableEq α] (r : ℕ) :
    List (StreamUpdate α) → Prop :=
  fun s => ∀ x : α, multiplicity (activeSets s) x ≤ r

/-- Turnstile value-estimation streaming relation for `α_approx`-approximate `Max Coverage`: on
valid turnstile streams satisfying `P`, the output `est : ℝ` lies in `[OPT / α_approx, OPT]`. -/
@[expose] def TurnstileMaxCoverageValApproxRel {α : Type*} [DecidableEq α]
    (k : ℕ) (α_approx : ℝ) (P : List (StreamUpdate α) → Prop) :
    List (StreamUpdate α) → ℝ → Prop :=
  fun s est =>
    ValidTurnstileStream s → P s →
      (maxCoverage k (activeSets s) : ℝ) ≤ α_approx * est ∧
      est ≤ maxCoverage k (activeSets s)

/-- Geometric size bucket index `g ∈ {0, ..., G}` of a set `S`: the smallest `g ≤ G` with
`#S ≤ (1 + ε_b) ^ g` (clamped to `G` if none exists). -/
noncomputable def sizeBucket {n : ℕ} (ε_b : ℝ) (G : ℕ) (S : Finset (Fin n)) : Fin (G + 1) := by
  classical
  exact
    let cand := Finset.univ.filter fun g : Fin (G + 1) => (S.card : ℝ) ≤ (1 + ε_b) ^ g.val
    if h : cand.Nonempty then cand.min' h else ⟨G, Nat.lt_succ_self G⟩

/-- If `1 ≤ #S`, `(n : ℝ) ≤ (1 + ε_b) ^ G`, and `sizeBucket ε_b G T ≤ sizeBucket ε_b G S`,
then `#T ≤ (1 + ε_b) * #S`. -/
theorem sizeBucket_ratio_le {n G : ℕ} {ε_b : ℝ} (hε : 0 < ε_b)
    (hG : (n : ℝ) ≤ (1 + ε_b) ^ G) {S T : Finset (Fin n)} (hS : S.Nonempty)
    (hle : sizeBucket ε_b G T ≤ sizeBucket ε_b G S) :
    (T.card : ℝ) ≤ (1 + ε_b) * S.card := by
  classical
  have h1e : 1 ≤ 1 + ε_b := by linarith
  have hcand (U : Finset (Fin n)) :
      (Finset.univ.filter fun g : Fin (G + 1) => (U.card : ℝ) ≤ (1 + ε_b) ^ g.val).Nonempty := by
    refine ⟨⟨G, Nat.lt_succ_self G⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    have hUn : (U.card : ℝ) ≤ n := by exact_mod_cast (card_le_univ U).trans (by simp)
    exact hUn.trans hG
  have hspec (U : Finset (Fin n)) :
      (U.card : ℝ) ≤ (1 + ε_b) ^ (sizeBucket ε_b G U).val ∧
      ∀ g : Fin (G + 1), g < sizeBucket ε_b G U → (1 + ε_b) ^ g.val < (U.card : ℝ) := by
    have hne := hcand U
    have hdef : sizeBucket ε_b G U =
        (Finset.univ.filter fun g : Fin (G + 1) =>
          (U.card : ℝ) ≤ (1 + ε_b) ^ g.val).min' hne := by
      unfold sizeBucket; exact dite_eq_left hne
    refine ⟨?_, ?_⟩
    · rw [hdef]; exact (mem_filter.mp (min'_mem _ hne)).2
    · intro g hg
      by_contra hnot
      push Not at hnot
      have hmem : g ∈ Finset.univ.filter fun g : Fin (G + 1) =>
          (U.card : ℝ) ≤ (1 + ε_b) ^ g.val := mem_filter.mpr ⟨mem_univ _, hnot⟩
      have hge := min'_le _ g hmem
      rw [← hdef] at hge
      exact not_lt_of_ge hge hg
  obtain ⟨hTle, _⟩ := hspec T
  obtain ⟨_, hSmin⟩ := hspec S
  set gS := sizeBucket ε_b G S
  set gT := sizeBucket ε_b G T
  have hgT_le : gT.val ≤ gS.val := hle
  by_cases hg0 : gS.val = 0
  · have hgT0 : gT.val = 0 := by omega
    rw [hgT0, pow_zero] at hTle
    have hS1 : (1 : ℝ) ≤ S.card := by exact_mod_cast card_pos.mpr hS
    nlinarith
  · have hprev_lt : (⟨gS.val - 1, by omega⟩ : Fin (G + 1)) < gS := by
      change gS.val - 1 < gS.val; omega
    have hSgt : (1 + ε_b) ^ (gS.val - 1) < (S.card : ℝ) := hSmin ⟨gS.val - 1, by omega⟩ hprev_lt
    have hpow : (1 + ε_b) ^ gT.val ≤ (1 + ε_b) ^ gS.val := pow_le_pow_right₀ h1e hgT_le
    have hsplit : (1 + ε_b) ^ gS.val = (1 + ε_b) * (1 + ε_b) ^ (gS.val - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hg0)]
    nlinarith

end SpecsAndBuckets

/-! ### Seed-Independent `F₀`-Sketch Pool -/

section SketchPool

/-- Subsets of `Fin n` of size at most `t` (one copy of a KMV sketch). -/
abbrev SmallSkSet (n t : ℕ) : Type :=
  {E : Finset (Fin n) // E.card ≤ t}

/-- Seed-independent canonical pool of `c`-copy KMV `F₀` sketches on `Fin n` with `t` bottom keys
per copy. -/
abbrev SketchPool (n t c : ℕ) : Type :=
  Fin c → SmallSkSet n t

/-- Cardinality bound on `SketchPool n t c`: at most `(n + 1) ^ (c * t)` distinct codes. -/
theorem card_sketchPool_le (n t c : ℕ) :
    Fintype.card (SketchPool n t c) ≤ (n + 1) ^ (c * t) := by
  classical
  have h1 : Fintype.card (SmallSkSet n t) ≤ (n + 1) ^ t := by
    rw [Fintype.card_subtype, card_filter_card_le_eq_sum_choose, Fintype.card_fin]
    exact Cslib.sum_range_choose_le_add_one_pow n t
  change Fintype.card (Fin c → SmallSkSet n t) ≤ _
  rw [Fintype.card_fun, Fintype.card_fin]
  calc Fintype.card (SmallSkSet n t) ^ c ≤ ((n + 1) ^ t) ^ c := Nat.pow_le_pow_left h1 c
    _ = (n + 1) ^ (c * t) := by rw [← pow_mul, mul_comm t c]

/-- Encode a set `S : Finset (Fin n)` into `SketchPool n t c` by extracting its `t` lowest-key
elements under each hash seed `ω i`. -/
def encodeSk {ι : Type*} {n M : ℕ} (h : ι → Fin n → Fin M) (t c : ℕ) (ω : Fin c → ι)
    (S : Finset (Fin n)) : SketchPool n t c :=
  fun i =>
    ⟨S.filter fun a => kmvKey h (ω i) a ∈ lowest t (S.image (kmvKey h (ω i))), by
      have himg : (S.filter fun a => kmvKey h (ω i) a ∈ lowest t (S.image (kmvKey h (ω i)))).image
          (kmvKey h (ω i)) = lowest t (S.image (kmvKey h (ω i))) := by
        refine Subset.antisymm (image_subset_iff.mpr fun a ha => (mem_filter.mp ha).2) ?_
        intro p hp
        obtain ⟨a, haS, rfl⟩ := mem_image.mp (lowest_subset t _ hp)
        exact mem_image_of_mem _ (mem_filter.mpr ⟨haS, hp⟩)
      rw [← card_image_of_injective _ (kmvKey_injective h (ω i)), himg, card_lowest]
      exact min_le_left _ _⟩

/-- Decode a `SketchPool n t c` code back to `F0SketchState (Fin n) M c` under seed `ω`. -/
def decodeSk {ι : Type*} {n M t c : ℕ} (h : ι → Fin n → Fin M) (ω : Fin c → ι)
    (p : SketchPool n t c) : F0SketchState (Fin n) M c :=
  fun i => (p i).1.image (kmvKey h (ω i))

/-- Exact round-trip: decoding `encodeSk h t c ω S` recovers `f0SketchOfSet h t c ω S`. -/
theorem decodeSk_encodeSk {ι : Type*} {n M : ℕ} (h : ι → Fin n → Fin M) (t c : ℕ)
    (ω : Fin c → ι) (S : Finset (Fin n)) :
    decodeSk h ω (encodeSk h t c ω S) = f0SketchOfSet h t c ω S := by
  funext i
  rw [f0SketchOfSet_apply]
  simp only [decodeSk, encodeSk]
  refine Subset.antisymm (image_subset_iff.mpr fun a ha => (mem_filter.mp ha).2) ?_
  intro p hp
  obtain ⟨a, haS, rfl⟩ := mem_image.mp (lowest_subset t _ hp)
  exact mem_image_of_mem _ (mem_filter.mpr ⟨haS, hp⟩)

/-- Merging decoded codes of `C.image (encodeSk h t c ω)` equals
`f0SketchOfSet h t c ω (covered C)`. -/
theorem f0MergeFinset_decodeSk_image {ι : Type*} {n M : ℕ} (h : ι → Fin n → Fin M) (t c : ℕ)
    (ω : Fin c → ι) (C : Finset (Finset (Fin n))) :
    f0MergeFinset t (decodeSk h ω) (C.image (encodeSk h t c ω)) =
      f0SketchOfSet h t c ω (covered C) := by
  have h1 : f0MergeFinset t (decodeSk h ω) (C.image (encodeSk h t c ω)) =
      f0MergeFinset t (fun S : Finset (Fin n) => f0SketchOfSet h t c ω S) C := by
    funext i
    rw [f0MergeFinset_apply, f0MergeFinset_apply]
    congr 1
    ext p
    simp only [mem_biUnion, mem_image]
    constructor
    · rintro ⟨q, ⟨S, hSC, rfl⟩, hp⟩
      exact ⟨S, hSC, by rwa [← decodeSk_encodeSk h t c ω S]⟩
    · rintro ⟨S, hSC, hp⟩
      exact ⟨encodeSk h t c ω S, ⟨S, hSC, rfl⟩, by rwa [decodeSk_encodeSk h t c ω S]⟩
  rw [h1, f0MergeFinset_eq_f0SketchOfSet_biUnion]
  congr 1
  ext x; simp [mem_covered]

end SketchPool

/-! ### Pairwise-Independent Dyadic Subsampling Concentration -/

section DyadicSubsampling

/-- **Dyadic subsampling concentration**: for any support set `S ⊆ Fin N` (`N ≤ 2 ^ B`) with
`8 * L < #S ≤ m` and `8 ≤ L`, there exists a dyadic level `ℓ* < Nat.clog 2 (max 1 m)` (with
`ℓ* < B + 2`) such that among `R_sub` independent `PrefixSeed B` hashes, the probability that no
repetition yields between `L` and `8 * L` sampled elements is at most `(1 / 2) ^ R_sub`. -/
theorem dyadic_subsample_error_le {N B m L R_sub L_lvl : ℕ} (hNB : N ≤ 2 ^ B) (hL8 : 8 ≤ L)
    (hLvl : Nat.clog 2 (max 1 m) ≤ L_lvl)
    {S : Finset (Fin N)} (hSlo : 8 * L < S.card) (hShi : S.card ≤ m) :
    ∃ ℓstar : Fin L_lvl, ∃ hltB : ℓstar.val < B + 2,
      (dens (Finset.univ.filter fun σ : Fin R_sub → PrefixSeed B =>
        ∀ rep : Fin R_sub,
          let sub := S.filter fun i =>
            prefixAffineHash B ⟨ℓstar.val, hltB⟩ (σ rep) (finToBits B i) = 0
          ¬(L ≤ sub.card ∧ sub.card ≤ 8 * L)) : ℝ) ≤ (1 / 2 : ℝ) ^ R_sub := by
  classical
  set e : ℕ := Nat.log 2 (S.card / (2 * L))
  have hq4 : 4 ≤ S.card / (2 * L) := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < 2 * L)]; omega
  have he2 : 2 ≤ e := by
    have : Nat.log 2 4 ≤ Nat.log 2 (S.card / (2 * L)) := Nat.log_mono_right hq4
    have hlog4 : Nat.log 2 4 = 2 := by decide
    omega
  have hpow_le : 2 ^ e ≤ S.card / (2 * L) := Nat.pow_log_le_self 2 (by omega)
  have hpow_gt : S.card / (2 * L) < 2 ^ (e + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  have hS_lo : 2 * L * 2 ^ e ≤ S.card := by
    have := (Nat.le_div_iff_mul_le (by omega : 0 < 2 * L)).mp hpow_le
    linarith
  have hS_hi : S.card < 4 * L * 2 ^ e := by
    have hdiv_lt : S.card < (2 * L) * 2 ^ (e + 1) := by
      by_contra hge; push Not at hge
      have h1 : 2 ^ (e + 1) * (2 * L) ≤ S.card := by linarith
      have := (Nat.le_div_iff_mul_le (by omega : 0 < 2 * L)).mpr h1
      omega
    rw [pow_succ'] at hdiv_lt; linarith
  have hlt_lvl : e - 1 < L_lvl := by
    have hm_le : m ≤ 2 ^ L_lvl :=
      ((le_max_right 1 m).trans (Nat.le_pow_clog (by decide : 1 < 2) _)).trans
        (Nat.pow_le_pow_right (by decide : 0 < 2) hLvl)
    have hpow_lt : 2 ^ e < 2 ^ L_lvl := by
      have h1 : 2 ^ e < S.card := by nlinarith
      exact h1.trans_le (hShi.trans hm_le)
    have he_lt : e < L_lvl := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow_lt
    omega
  have hlt_B : e - 1 < B + 2 := by
    have hSN : S.card ≤ N := (card_le_univ S).trans (by simp)
    have hpow_lt : 2 ^ e < 2 ^ (B + 2) := by
      have h1 : 2 ^ e < S.card := by nlinarith
      have h2 : 2 ^ B < 2 ^ (B + 2) := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
      exact (h1.trans_le (hSN.trans hNB)).trans h2
    have he_lt : e < B + 2 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow_lt
    omega
  let ℓstar : Fin L_lvl := ⟨e - 1, hlt_lvl⟩
  let jstar : Fin (B + 2) := ⟨e - 1, hlt_B⟩
  refine ⟨ℓstar, hlt_B, ?_⟩
  have hcardY : Fintype.card (PrefixIdx B jstar → ZMod 2) = 2 ^ e := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_subtype]
    have hfil : (Finset.univ.filter fun i : Fin (B + 2) => i.val < jstar.val + 1).card = e := by
      have heq : jstar.val + 1 = e := by simp [jstar]; omega
      rw [heq]
      have hbij : (Finset.univ.filter fun i : Fin (B + 2) => i.val < e).card =
          (Finset.univ : Finset (Fin e)).card := by
        refine Finset.card_bij (fun i hi => ⟨i.val, (mem_filter.mp hi).2⟩) ?_ ?_ ?_
        · intro _ _; exact mem_univ _
        · intro a _ b _ h; exact Fin.ext (Fin.mk.inj h)
        · intro a _; exact ⟨⟨a.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, a.isLt⟩, rfl⟩
      rw [hbij, card_univ, Fintype.card_fin]
    rw [hfil]
  have hh_j : IsPairwiseIndependentHash
      (fun s : PrefixSeed B => fun i : Fin N => prefixAffineHash B jstar s (finToBits B i)) :=
    (isPairwiseIndependentHash_prefixAffineHash B jstar).comp (finToBits_injective B hNB)
  set badOne : Finset (PrefixSeed B) := Finset.univ.filter fun s =>
    let sub := S.filter fun i => prefixAffineHash B jstar s (finToBits B i) = 0
    ¬(L ≤ sub.card ∧ sub.card ≤ 8 * L)
  have hbadOne_le : (dens badOne : ℝ) ≤ 1 / 2 := by
    have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
    have hcheb := hh_j.dens_filter_le_abs_sub_le (𝕜 := ℝ) S 0 hLpos
    have hsub1 : badOne ⊆ Finset.univ.filter fun s : PrefixSeed B =>
        (L : ℝ) ≤ |((S.filter fun i => prefixAffineHash B jstar s (finToBits B i) = 0).card : ℝ) -
          (S.card : ℝ) / Fintype.card (PrefixIdx B jstar → ZMod 2)| := by
      intro s hs
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      by_contra hlt
      push Not at hlt
      have hmean_lo : (2 * L : ℝ) ≤ (S.card : ℝ) / Fintype.card (PrefixIdx B jstar → ZMod 2) := by
        rw [hcardY, le_div_iff₀ (by positivity : (0 : ℝ) < (2 ^ e : ℕ))]
        exact_mod_cast hS_lo
      have hmean_hi : (S.card : ℝ) / Fintype.card (PrefixIdx B jstar → ZMod 2) < (4 * L : ℝ) := by
        rw [hcardY, div_lt_iff₀ (by positivity : (0 : ℝ) < (2 ^ e : ℕ))]
        exact_mod_cast hS_hi
      have habs := abs_lt.mp hlt
      have hloR : (L : ℝ) < ((S.filter fun i =>
          prefixAffineHash B jstar s (finToBits B i) = 0).card : ℝ) := by linarith
      have hhiR : ((S.filter fun i =>
          prefixAffineHash B jstar s (finToBits B i) = 0).card : ℝ) < (8 * L : ℝ) := by linarith
      have hloN : L ≤ (S.filter fun i =>
          prefixAffineHash B jstar s (finToBits B i) = 0).card := by
        exact_mod_cast hloR.le
      have hhiN : (S.filter fun i =>
          prefixAffineHash B jstar s (finToBits B i) = 0).card ≤ 8 * L := by
        exact_mod_cast hhiR.le
      exact (mem_filter.mp hs).2 ⟨hloN, hhiN⟩
    have hmean_hi : (S.card : ℝ) / Fintype.card (PrefixIdx B jstar → ZMod 2) < (4 * L : ℝ) := by
      rw [hcardY, div_lt_iff₀ (by positivity : (0 : ℝ) < (2 ^ e : ℕ))]
      exact_mod_cast hS_hi
    have hle1 : (dens badOne : ℝ) ≤
        (dens (Finset.univ.filter fun s : PrefixSeed B =>
          (L : ℝ) ≤ |((S.filter fun i =>
            prefixAffineHash B jstar s (finToBits B i) = 0).card : ℝ) -
            (S.card : ℝ) / Fintype.card (PrefixIdx B jstar → ZMod 2)|) : ℝ) := by
      exact_mod_cast dens_le_dens hsub1
    refine (hle1.trans hcheb).trans ?_
    have hdiv_le : ((S.card : ℝ) / Fintype.card (PrefixIdx B jstar → ZMod 2)) / (L : ℝ) ^ 2 ≤
        (4 * L : ℝ) / (L : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right hmean_hi.le (by positivity)
    refine hdiv_le.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    have hL8R : (8 : ℝ) ≤ L := by exact_mod_cast hL8
    nlinarith
  have hpi : (Finset.univ.filter fun σ : Fin R_sub → PrefixSeed B =>
      ∀ rep : Fin R_sub,
        let sub := S.filter fun i =>
          prefixAffineHash B jstar (σ rep) (finToBits B i) = 0
        ¬(L ≤ sub.card ∧ sub.card ≤ 8 * L)) = Fintype.piFinset fun _ : Fin R_sub => badOne := by
    ext σ; simp [Fintype.mem_piFinset, badOne]
  rw [hpi, Finset.nnratCast_dens, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin,
    Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_pow, ← div_pow]
  rw [Finset.nnratCast_dens] at hbadOne_le
  exact pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hbadOne_le R_sub

end DyadicSubsampling

/-! ### Top-Down Greedy Bucket Recovery -/

section GreedyBucketRecovery

/-- State of the Section 6.2 turnstile `(1 + ε)`-approximation algorithm: for each geometric size
bucket `g : Fin (G + 1)`, one unsubsampled Count-Min sparse recovery table plus `L_lvl * R_sub`
dyadically subsampled Count-Min sparse recovery tables. -/
abbrev TurnstileApproxState (G L_lvl R_sub D w q : ℕ) : Type :=
  Fin (G + 1) → CMSparseState D w q × (Fin L_lvl → Fin R_sub → CMSparseState D w q)

/-- Full randomness seed: `2 * r_f0` pairwise-independent `F₀` hashes, `R_sub` shared prefix-affine
dyadic subsampling seeds, and a shared Count-Min sparse recovery seed. -/
abbrev TurnstileApproxSeed (ι : Type) (r_f0 B_sk R_sub D w q : ℕ) : Type :=
  (Fin (2 * r_f0) → ι) × (Fin R_sub → PrefixSeed B_sk) × CMSparseSeed B_sk D w q

/-- Clamped level index in `Fin (B_sk + 2)` for dyadic level `ℓ : Fin L_lvl`. -/
def clampedLevel (B_sk : ℕ) {L_lvl : ℕ} (ℓ : Fin L_lvl) : Fin (B_sk + 2) :=
  ⟨min ℓ.val (B_sk + 1), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

/-- The underlying natural value of `clampedLevel B_sk ℓ`. -/
theorem clampedLevel_val (B_sk : ℕ) {L_lvl : ℕ} (ℓ : Fin L_lvl) :
    (clampedLevel B_sk ℓ).val = min ℓ.val (B_sk + 1) := by
  rfl

/-- Greedy top-down recovery over geometric buckets `rem, rem - 1, ..., 0`: accumulates recovered
`F₀`-sketch indices from largest buckets downward, stopping as soon as at least `L` distinct
sketches are collected (using a dyadic subsampling table if needed on the boundary bucket). -/
noncomputable def greedyBucketRecover (N_sk L G L_lvl R_sub D w q : ℕ) (r : ZMod q)
    (st : TurnstileApproxState G L_lvl R_sub D w q) :
    ℕ → Finset (Fin N_sk) → Finset (Fin N_sk)
  | 0, acc =>
      let g : Fin (G + 1) := ⟨0, Nat.zero_lt_succ G⟩
      let acc' := acc ∪ cmSparseRecover N_sk r (st g).1
      if L ≤ acc'.card then acc'
      else
        if h : ∃ p : Fin L_lvl × Fin R_sub,
            L ≤ (cmSparseRecover N_sk r ((st g).2 p.1 p.2)).card then
          let p := Classical.choose h
          acc' ∪ cmSparseRecover N_sk r ((st g).2 p.1 p.2)
        else acc'
  | rem + 1, acc =>
      if hlt : rem + 1 < G + 1 then
        let g : Fin (G + 1) := ⟨rem + 1, hlt⟩
        let acc' := acc ∪ cmSparseRecover N_sk r (st g).1
        if L ≤ acc'.card then acc'
        else
          if h : ∃ p : Fin L_lvl × Fin R_sub,
              L ≤ (cmSparseRecover N_sk r ((st g).2 p.1 p.2)).card then
            let p := Classical.choose h
            acc' ∪ cmSparseRecover N_sk r ((st g).2 p.1 p.2)
          else greedyBucketRecover N_sk L G L_lvl R_sub D w q r st rem acc'
      else greedyBucketRecover N_sk L G L_lvl R_sub D w q r st rem acc

/-- Structural correctness invariant of `greedyBucketRecover`: under zero false positives and
per-bucket completeness (either exact level-0 recovery or some dyadic level recovering `≥ L`
items), the recovered set `Q` either captures every bucket's support or identifies a boundary
bucket `gstar` with `#Q ≥ L`, all `idx ∈ Q` from buckets `≥ gstar`, and all buckets `> gstar`
captured completely. -/
theorem greedyBucketRecover_spec (N_sk L G L_lvl R_sub D w q : ℕ) (r : ZMod q)
    (st : TurnstileApproxState G L_lvl R_sub D w q)
    (supp : Fin (G + 1) → Finset (Fin N_sk))
    (hfp0 : ∀ g : Fin (G + 1), cmSparseRecover N_sk r (st g).1 ⊆ supp g)
    (hfpS : ∀ g : Fin (G + 1), ∀ ℓ : Fin L_lvl, ∀ rep : Fin R_sub,
      cmSparseRecover N_sk r ((st g).2 ℓ rep) ⊆ supp g)
    (hexact : ∀ g : Fin (G + 1),
      cmSparseRecover N_sk r (st g).1 = supp g ∨
      ∃ p : Fin L_lvl × Fin R_sub, L ≤ (cmSparseRecover N_sk r ((st g).2 p.1 p.2)).card) :
    ∀ (rem : ℕ) (_hrem : rem < G + 1) (acc : Finset (Fin N_sk)),
      (∀ idx ∈ acc, ∃ g : Fin (G + 1), rem < g.val ∧ idx ∈ supp g) →
      (∀ g : Fin (G + 1), rem < g.val → supp g ⊆ acc) →
      let Q := greedyBucketRecover N_sk L G L_lvl R_sub D w q r st rem acc
      (∀ idx ∈ Q, ∃ g : Fin (G + 1), idx ∈ supp g) ∧
      ((∀ g : Fin (G + 1), supp g ⊆ Q) ∨
        ∃ gstar : Fin (G + 1), L ≤ Q.card ∧
          (∀ idx ∈ Q, ∃ g : Fin (G + 1), gstar ≤ g ∧ idx ∈ supp g) ∧
          (∀ g : Fin (G + 1), gstar < g → supp g ⊆ Q)) := by
  classical
  intro rem
  induction rem with
  | zero =>
    intro hrem acc hacc_gt hacc_all
    let g0 : Fin (G + 1) := ⟨0, hrem⟩
    set R0 := cmSparseRecover N_sk r (st g0).1
    set acc' := acc ∪ R0
    have hacc'_supp : ∀ idx ∈ acc', ∃ g : Fin (G + 1), g0 ≤ g ∧ idx ∈ supp g := by
      intro idx hidx
      rcases mem_union.mp hidx with h1 | h2
      · obtain ⟨g, hg, hmem⟩ := hacc_gt idx h1
        exact ⟨g, Nat.zero_le _, hmem⟩
      · exact ⟨g0, le_rfl, hfp0 g0 h2⟩
    simp only [greedyBucketRecover]
    by_cases hL : L ≤ acc'.card
    · rw [ite_eq_left hL]
      refine ⟨fun idx hidx => let ⟨g, _, hm⟩ := hacc'_supp idx hidx; ⟨g, hm⟩,
        Or.inr ⟨g0, hL, hacc'_supp, fun g hg => (hacc_all g hg).trans subset_union_left⟩⟩
    · rw [ite_eq_right hL]
      by_cases hex : ∃ p : Fin L_lvl × Fin R_sub,
          L ≤ (cmSparseRecover N_sk r ((st g0).2 p.1 p.2)).card
      · rw [dite_eq_left hex]
        set p := Classical.choose hex
        have hpL : L ≤ (cmSparseRecover N_sk r ((st g0).2 p.1 p.2)).card :=
          Classical.choose_spec hex
        have hQsupp : ∀ idx ∈ acc' ∪ cmSparseRecover N_sk r ((st g0).2 p.1 p.2),
            ∃ g : Fin (G + 1), g0 ≤ g ∧ idx ∈ supp g := by
          intro idx hidx
          rcases mem_union.mp hidx with h1 | h2
          · exact hacc'_supp idx h1
          · exact ⟨g0, le_rfl, hfpS g0 p.1 p.2 h2⟩
        refine ⟨fun idx hidx => let ⟨g, _, hm⟩ := hQsupp idx hidx; ⟨g, hm⟩,
          Or.inr ⟨g0, hpL.trans (card_le_card subset_union_right), hQsupp,
            fun g hg => (hacc_all g hg).trans
              (subset_union_left.trans subset_union_left)⟩⟩
      · rw [dite_eq_right hex]
        have hR0_eq : R0 = supp g0 := (hexact g0).resolve_right hex
        refine ⟨fun idx hidx => let ⟨g, _, hm⟩ := hacc'_supp idx hidx; ⟨g, hm⟩, Or.inl fun g => ?_⟩
        by_cases hg0 : g.val = 0
        · have : g = g0 := Fin.ext hg0
          rw [this, ← hR0_eq]; exact subset_union_right
        · exact (hacc_all g (Nat.pos_of_ne_zero hg0)).trans subset_union_left
  | succ rem ih =>
    intro hrem acc hacc_gt hacc_all
    let gcur : Fin (G + 1) := ⟨rem + 1, hrem⟩
    set R0 := cmSparseRecover N_sk r (st gcur).1
    set acc' := acc ∪ R0
    have hacc'_ge : ∀ idx ∈ acc', ∃ g : Fin (G + 1), gcur ≤ g ∧ idx ∈ supp g := by
      intro idx hidx
      rcases mem_union.mp hidx with h1 | h2
      · obtain ⟨g, hg, hmem⟩ := hacc_gt idx h1
        exact ⟨g, Nat.le_of_lt hg, hmem⟩
      · exact ⟨gcur, le_rfl, hfp0 gcur h2⟩
    simp only [greedyBucketRecover, dite_eq_left hrem]
    by_cases hL : L ≤ acc'.card
    · rw [ite_eq_left hL]
      refine ⟨fun idx hidx => let ⟨g, _, hm⟩ := hacc'_ge idx hidx; ⟨g, hm⟩,
        Or.inr ⟨gcur, hL, hacc'_ge, fun g hg => (hacc_all g hg).trans subset_union_left⟩⟩
    · rw [ite_eq_right hL]
      by_cases hex : ∃ p : Fin L_lvl × Fin R_sub,
          L ≤ (cmSparseRecover N_sk r ((st gcur).2 p.1 p.2)).card
      · rw [dite_eq_left hex]
        set p := Classical.choose hex
        have hpL : L ≤ (cmSparseRecover N_sk r ((st gcur).2 p.1 p.2)).card :=
          Classical.choose_spec hex
        have hQsupp : ∀ idx ∈ acc' ∪ cmSparseRecover N_sk r ((st gcur).2 p.1 p.2),
            ∃ g : Fin (G + 1), gcur ≤ g ∧ idx ∈ supp g := by
          intro idx hidx
          rcases mem_union.mp hidx with h1 | h2
          · exact hacc'_ge idx h1
          · exact ⟨gcur, le_rfl, hfpS gcur p.1 p.2 h2⟩
        refine ⟨fun idx hidx => let ⟨g, _, hm⟩ := hQsupp idx hidx; ⟨g, hm⟩,
          Or.inr ⟨gcur, hpL.trans (card_le_card subset_union_right), hQsupp,
            fun g hg => (hacc_all g hg).trans
              (subset_union_left.trans subset_union_left)⟩⟩
      · rw [dite_eq_right hex]
        have hR0_eq : R0 = supp gcur := (hexact gcur).resolve_right hex
        refine ih (Nat.lt_of_succ_lt hrem) acc' ?_ ?_
        · intro idx hidx
          obtain ⟨g, hg, hm⟩ := hacc'_ge idx hidx
          exact ⟨g, Nat.lt_of_succ_le hg, hm⟩
        · intro g hg
          by_cases hEq : g.val = rem + 1
          · have : g = gcur := Fin.ext hEq
            rw [this, ← hR0_eq]; exact subset_union_right
          · exact (hacc_all g (by omega)).trans subset_union_left

end GreedyBucketRecovery

end Papers.arxiv_2102_08476

end
