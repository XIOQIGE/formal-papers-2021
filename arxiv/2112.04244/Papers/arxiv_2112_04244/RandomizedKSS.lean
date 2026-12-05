module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonis Antonopoulos, Aris Pagourtzis,
   Stavros Petsalakis, Manolis Vasilakis, "Faster Algorithms for $k$-Subset Sum and Variations",
   arXiv:2112.04244, https://arxiv.org/abs/2112.04244. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Query.Arith.FFT.Defs
public import CslibFrontier.Probability.PMF.Event
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2112_04244.Defs
public import Papers.arxiv_2112_04244.MultiDimFFT
public import Papers.arxiv_2112_04244.RandomizedLayer
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2112_04244.Deterministic

/-!
# Randomized `Õ(n + t^k)` $k$-Subset Sum (`Algorithm 6`, Theorem `theorem:bringmann`)

Formalizes Section 3.2.3 (Algorithm 6 `kSubsetSum` at `main.tex` L547–562 and Theorem
`theorem:bringmann` at `main.tex` L568–570) of Antonopoulos, Pagourtzis, Petsalakis, and
Vasilakis, *Faster Algorithms for $k$-Subset Sum and Variations* (`arXiv:2112.04244`, `main.tex`).

## Main definitions

* `numLayers`, `dyadicLayer`, `layerDelta`: dyadic partitioning of `Z ∩ [0, t]` into
  `max 1 ⌈log₂ n⌉` layers.
* `KssRandCoins`, `kSubsetSumRandCoinsPMF`: finite product coin space and distribution across
  layers.
* `kSubsetSumRand`, `kSubsetSumRandLaw`: Algorithm 6 in `FreeM (ArithQuery ℂ)` and its induced
  output distribution.

## Main results

* `dyadicLayer_pairwise_disjoint`, `biUnion_dyadicLayer`, `dyadicLayer_isLayerInstance`:
  partition and `$2^i$-layer` properties of the dyadic layers.
* `kSubsetSumRand_sound`: one-sided soundness on every coin realization.
* `theorem_randomized_kss`: Theorem `theorem:bringmann` (`main.tex` L568–570), deciding
  $k$-Subset Sum with probability `≥ 1 - δ` in `Õ(n + t^k)` arithmetic operations.
-/

public section

namespace Papers.arxiv_2112_04244

open Finset Cslib Cslib.Query Cslib.Query.ArithQuery Cslib.Probability.PMF
open scoped ENNReal

/-- Number of dyadic layers `L = max 1 ⌈log₂ n⌉` (`main.tex` L544, L554). -/
def numLayers (n : ℕ) : ℕ := max 1 (Nat.clog 2 n)

/-- `1 ≤ numLayers n`. -/
theorem one_le_numLayers (n : ℕ) : 1 ≤ numLayers n := le_max_left 1 _

/-- `n ≤ 2 ^ numLayers n` for every `n : ℕ`. -/
theorem le_two_pow_numLayers (n : ℕ) : n ≤ 2 ^ numLayers n :=
  (Nat.le_pow_clog (by norm_num : 1 < 2) n).trans
    (Nat.pow_le_pow_right (by norm_num) (le_max_right 1 _))

/-- The `i`-th dyadic layer (`0 ≤ i < L`, matching 1-based index `i + 1` in `main.tex` L554):
for `i + 1 < L`, `Z' ∩ (t / 2^(i+1), t / 2^i]`; for `i + 1 = L`, `Z' ∩ [0, t / 2^i]`. -/
noncomputable def dyadicLayer (Z' : Finset ℕ) (t L : ℕ) (i : Fin L) : Finset ℕ := by
  classical
  exact if i.val + 1 < L then
    Z'.filter fun z ↦ (t : ℝ) / (2 : ℝ) ^ (i.val + 1) < (z : ℝ) ∧
      (z : ℝ) ≤ (t : ℝ) / (2 : ℝ) ^ i.val
  else
    Z'.filter fun z ↦ (z : ℝ) ≤ (t : ℝ) / (2 : ℝ) ^ i.val

/-- Every dyadic layer is a subset of `Z'`. -/
theorem dyadicLayer_subset (Z' : Finset ℕ) (t L : ℕ) (i : Fin L) :
    dyadicLayer Z' t L i ⊆ Z' := by
  classical
  rw [dyadicLayer]; split_ifs <;> exact filter_subset _ _

/-- Distinct dyadic layers are pairwise disjoint. -/
theorem dyadicLayer_pairwise_disjoint (Z' : Finset ℕ) (t L : ℕ) :
    Pairwise (fun i j : Fin L ↦ Disjoint (dyadicLayer Z' t L i) (dyadicLayer Z' t L j)) := by
  classical
  have hlt : ∀ {i j : Fin L}, i.val < j.val →
      Disjoint (dyadicLayer Z' t L i) (dyadicLayer Z' t L j) := by
    intro i j hij
    have hi_lt : i.val + 1 < L := by omega
    rw [Finset.disjoint_left]
    intro z hzi hzj
    simp only [dyadicLayer, hi_lt, ↓reduceIte, mem_filter] at hzi
    have hz_le_j : (z : ℝ) ≤ (t : ℝ) / (2 : ℝ) ^ j.val := by
      rw [dyadicLayer] at hzj
      split_ifs at hzj <;> rw [mem_filter] at hzj
      · exact hzj.2.2
      · exact hzj.2
    have hpow : (2 : ℝ) ^ (i.val + 1) ≤ (2 : ℝ) ^ j.val :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hdiv : (t : ℝ) / (2 : ℝ) ^ j.val ≤ (t : ℝ) / (2 : ℝ) ^ (i.val + 1) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg t) (by positivity) hpow
    linarith [hzi.2.1]
  intro i j hij
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
  · exact hlt h
  · exact (hlt h).symm

/-- Dyadic layers partition `Z'` whenever every element of `Z'` is `≤ t`. -/
theorem biUnion_dyadicLayer {Z' : Finset ℕ} {t L : ℕ} (hL : 1 ≤ L) (hle : ∀ z ∈ Z', z ≤ t) :
    Finset.univ.biUnion (dyadicLayer Z' t L) = Z' := by
  classical
  ext z
  simp only [mem_biUnion, mem_univ, true_and]
  constructor
  · rintro ⟨i, hzi⟩; exact dyadicLayer_subset Z' t L i hzi
  · intro hz
    have hle0 : (z : ℝ) ≤ (t : ℝ) / (2 : ℝ) ^ (0 : ℕ) := by
      simp only [pow_zero, div_one]; exact_mod_cast hle z hz
    let S := (Finset.range L).filter fun m ↦ (z : ℝ) ≤ (t : ℝ) / (2 : ℝ) ^ m
    have h0S : 0 ∈ S := mem_filter.mpr ⟨Finset.mem_range.mpr hL, hle0⟩
    have hSne : S.Nonempty := ⟨0, h0S⟩
    let m := S.max' hSne
    have hmS : m ∈ S := Finset.max'_mem S hSne
    have hm_lt : m < L := Finset.mem_range.mp (mem_filter.mp hmS).1
    have hm_le : (z : ℝ) ≤ (t : ℝ) / (2 : ℝ) ^ m := (mem_filter.mp hmS).2
    refine ⟨⟨m, hm_lt⟩, ?_⟩
    rw [dyadicLayer]
    split_ifs with hlt
    · refine mem_filter.mpr ⟨hz, ?_, hm_le⟩
      by_contra hnot
      push Not at hnot
      have hm1S : m + 1 ∈ S := mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hnot⟩
      have hmax := Finset.le_max' S (m + 1) hm1S
      omega
    · exact mem_filter.mpr ⟨hz, hm_le⟩

/-- Each dyadic layer `i` is a `2^(i + 1)`-layer instance (`main.tex` L554, L557). -/
theorem dyadicLayer_isLayerInstance {Z' : Finset ℕ} {t L : ℕ} (hcard : Z'.card ≤ 2 ^ L)
    (i : Fin L) : IsLayerInstance (dyadicLayer Z' t L i) t (2 ^ (i.val + 1)) := by
  classical
  rw [isLayerInstance_iff]
  refine ⟨one_le_pow₀ (by norm_num), ?_⟩
  have h2t : (t : ℝ) / (2 : ℝ) ^ i.val = 2 * (t : ℝ) / ((2 ^ (i.val + 1) : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ]; ring
  rw [dyadicLayer]
  split_ifs with hlt
  · left
    intro z hz
    rw [mem_filter] at hz
    refine ⟨?_, ?_⟩
    · rw [Nat.cast_pow, Nat.cast_ofNat]; exact hz.2.1.le
    · rw [← h2t]; exact hz.2.2
  · right
    have hi_eq : i.val + 1 = L := by omega
    refine ⟨fun z hz ↦ ?_, ?_⟩
    · rw [mem_filter] at hz; rw [← h2t]; exact hz.2
    · rw [hi_eq]; exact (Finset.card_filter_le _ _).trans hcard

/-- Per-layer error budget `min δ (1 / 2^(k+1)) / L` for Algorithm 6. -/
noncomputable def layerDelta (k L : ℕ) (δ : ℝ) : ℝ :=
  min δ (1 / (2 : ℝ) ^ (k + 1)) / (L : ℝ)

/-- Finite coin space for Algorithm 6 (`kSubsetSum`). -/
abbrev KssRandCoins (k : ℕ) (Z : Finset ℕ) (t : ℕ) (δ : ℝ) : Type :=
  ∀ i : Fin (numLayers Z.card),
    LayerCoins k (dyadicLayer (Z.filter (· ≤ t)) t (numLayers Z.card) i)
      (2 ^ (i.val + 1)) (layerDelta k (numLayers Z.card) δ)

/-- Independent product coin distribution across the `numLayers Z.card` dyadic layers. -/
noncomputable def kSubsetSumRandCoinsPMF (k : ℕ) (Z : Finset ℕ) (t : ℕ) (δ : ℝ) :
    PMF (KssRandCoins k Z t δ) :=
  Cslib.Probability.PMF.pi fun i : Fin (numLayers Z.card) ↦
    layerCoinsPMF k (dyadicLayer (Z.filter (· ≤ t)) t (numLayers Z.card) i)
      (2 ^ (i.val + 1)) (layerDelta k (numLayers Z.card) δ)

/-- Loop of Algorithm 6 (`main.tex` L555–559) combining the first `m` layers via `mdFftSumset`. -/
noncomputable def kSubsetSumRandLoop (k : ℕ) (Z : Finset ℕ) (t : ℕ) (δ : ℝ)
    (coins : KssRandCoins k Z t δ) : ℕ → FreeM (ArithQuery ℂ) (Finset (Fin k → ℕ))
  | 0 => pure {0}
  | m + 1 =>
    if hm : m < numLayers Z.card then do
      let acc ← kSubsetSumRandLoop k Z t δ coins m
      let s_m ← colorCodingLayer k
        (dyadicLayer (Z.filter (· ≤ t)) t (numLayers Z.card) ⟨m, hm⟩) t (2 ^ (m + 1))
        (layerDelta k (numLayers Z.card) δ) (coins ⟨m, hm⟩)
      mdFftSumset (fun _ : Fin k ↦ t) acc s_m
    else
      kSubsetSumRandLoop k Z t δ coins m

/-- **Algorithm 6 (`kSubsetSum`, `main.tex` L547–562)** in `FreeM (ArithQuery ℂ)`. -/
noncomputable def kSubsetSumRand (k : ℕ) (Z : Finset ℕ) (t : ℕ) (δ : ℝ)
    (coins : KssRandCoins k Z t δ) : FreeM (ArithQuery ℂ) (Finset (Fin k → ℕ)) :=
  kSubsetSumRandLoop k Z t δ coins (numLayers Z.card)

/-- Output distribution of Algorithm 6 (`kSubsetSumRand`). -/
noncomputable def kSubsetSumRandLaw (k : ℕ) (Z : Finset ℕ) (t : ℕ) (δ : ℝ) :
    PMF (Finset (Fin k → ℕ)) :=
  (kSubsetSumRandCoinsPMF k Z t δ).map fun coins ↦ (kSubsetSumRand k Z t δ coins).eval honest

/-- Soundness invariant for `kSubsetSumRandLoop`. -/
private theorem kSubsetSumRandLoop_sound (k : ℕ) (Z : Finset ℕ) (t : ℕ) (δ : ℝ)
    (coins : KssRandCoins k Z t δ) :
    ∀ m : ℕ, ∀ v ∈ (kSubsetSumRandLoop k Z t δ coins m).eval honest,
      HasKSubsetSum k
        ((Finset.univ.filter fun i : Fin (numLayers Z.card) ↦ i.val < m).biUnion
          (dyadicLayer (Z.filter (· ≤ t)) t (numLayers Z.card))) v ∧
      ∀ i, v i ≤ t
  | 0, v, hv => by
    simp only [kSubsetSumRandLoop, FreeM.eval_pure, mem_singleton] at hv
    subst hv
    exact ⟨hasKSubsetSum_zero k _, fun _ ↦ Nat.zero_le t⟩
  | m + 1, v, hv => by
    classical
    rw [kSubsetSumRandLoop] at hv
    split_ifs at hv with hm
    · simp only [FreeM.eval_bind, eval_mdFftSumset, mem_cappedSumset, mem_sumset] at hv
      obtain ⟨⟨x, hx, y, hy, rfl⟩, hle⟩ := hv
      let L := numLayers Z.card
      let Z' := Z.filter (· ≤ t)
      let pref := (Finset.univ.filter fun i : Fin L ↦ i.val < m).biUnion (dyadicLayer Z' t L)
      let curr := dyadicLayer Z' t L ⟨m, hm⟩
      have hU_sub : pref ⊆ (Finset.univ.filter fun i : Fin L ↦ i.val < m + 1).biUnion
          (dyadicLayer Z' t L) :=
        Finset.biUnion_subset_biUnion_of_subset_left _ (fun i hi ↦ by
          rw [mem_filter] at hi ⊢; exact ⟨hi.1, Nat.lt_succ_of_lt hi.2⟩)
      have hC_sub : curr ⊆ (Finset.univ.filter fun i : Fin L ↦ i.val < m + 1).biUnion
          (dyadicLayer Z' t L) :=
        Finset.subset_biUnion_of_mem _ (mem_filter.mpr ⟨mem_univ _, Nat.lt_succ_self m⟩)
      have hdisj : Disjoint pref curr := by
        rw [Finset.disjoint_biUnion_left]
        intro i hi
        rw [mem_filter] at hi
        exact dyadicLayer_pairwise_disjoint Z' t L (fun heq ↦ by
          have := congr_arg Fin.val heq; dsimp only at this; omega)
      have hxK : HasKSubsetSum k pref x := by
        rcases mem_insert.mp hx with rfl | hx'
        · exact hasKSubsetSum_zero k pref
        · exact (kSubsetSumRandLoop_sound k Z t δ coins m x hx').1
      have hyK : HasKSubsetSum k curr y := by
        rcases mem_insert.mp hy with rfl | hy'
        · exact hasKSubsetSum_zero k curr
        · exact (colorCodingLayer_sound k curr t (2 ^ (m + 1)) (layerDelta k L δ)
            (coins ⟨m, hm⟩) hy').1
      exact ⟨(hxK.of_disjoint_union hdisj hyK).mono (union_subset hU_sub hC_sub), hle⟩
    · obtain ⟨hK, hle⟩ := kSubsetSumRandLoop_sound k Z t δ coins m v hv
      have hU_sub : (Finset.univ.filter fun i : Fin (numLayers Z.card) ↦ i.val < m).biUnion
            (dyadicLayer (Z.filter (· ≤ t)) t (numLayers Z.card)) ⊆
          (Finset.univ.filter fun i : Fin (numLayers Z.card) ↦ i.val < m + 1).biUnion
            (dyadicLayer (Z.filter (· ≤ t)) t (numLayers Z.card)) :=
        Finset.biUnion_subset_biUnion_of_subset_left _ (fun i hi ↦ by
          rw [mem_filter] at hi ⊢; exact ⟨hi.1, Nat.lt_succ_of_lt hi.2⟩)
      exact ⟨hK.mono hU_sub, hle⟩

/-- One-sided soundness of `kSubsetSumRand`. -/
theorem kSubsetSumRand_sound (k : ℕ) (Z : Finset ℕ) (t : ℕ) (δ : ℝ)
    (coins : KssRandCoins k Z t δ) {v : Fin k → ℕ}
    (hv : v ∈ (kSubsetSumRand k Z t δ coins).eval honest) :
    HasKSubsetSum k Z v ∧ ∀ i, v i ≤ t := by
  obtain ⟨hK, hle⟩ := kSubsetSumRandLoop_sound k Z t δ coins (numLayers Z.card) v hv
  have hsub : (Finset.univ.filter fun i : Fin (numLayers Z.card) ↦ i.val < numLayers Z.card).biUnion
      (dyadicLayer (Z.filter (· ≤ t)) t (numLayers Z.card)) ⊆ Z :=
    Finset.biUnion_subset.mpr fun i _ ↦ (dyadicLayer_subset _ _ _ i).trans (filter_subset _ _)
  exact ⟨hK.mono hsub, hle⟩

/-- Completeness of `kSubsetSumRandLoop` when every layer captures its slice of `Y`. -/
private theorem kSubsetSumRandLoop_complete {k : ℕ} {Z : Finset ℕ} {t : ℕ} {δ : ℝ}
    {coins : KssRandCoins k Z t δ} {Y : Fin k → Finset ℕ}
    (hsum : ∀ i, (Y i).sum id ≤ t)
    (hgood : ∀ j : Fin (numLayers Z.card),
      (fun i ↦ (Y i ∩ dyadicLayer (Z.filter (· ≤ t)) t (numLayers Z.card) j).sum id) ∈
        (colorCodingLayer k (dyadicLayer (Z.filter (· ≤ t)) t (numLayers Z.card) j) t
          (2 ^ (j.val + 1)) (layerDelta k (numLayers Z.card) δ) (coins j)).eval honest) :
    ∀ m ≤ numLayers Z.card,
      (fun i ↦ (Y i ∩ (Finset.univ.filter fun j : Fin (numLayers Z.card) ↦ j.val < m).biUnion
        (dyadicLayer (Z.filter (· ≤ t)) t (numLayers Z.card))).sum id) ∈
      (kSubsetSumRandLoop k Z t δ coins m).eval honest := by
  classical
  let Z' := Z.filter (· ≤ t)
  intro m hm
  induction m with
  | zero =>
    simp only [kSubsetSumRandLoop, FreeM.eval_pure, mem_singleton, Nat.not_lt_zero,
      filter_false, biUnion_empty, inter_empty, sum_empty]
    rfl
  | succ m ih =>
    have hmL : m < numLayers Z.card := hm
    have ih' := ih (Nat.le_of_lt hmL)
    rw [kSubsetSumRandLoop]
    simp only [hmL, ↓reduceDIte, FreeM.eval_bind, eval_mdFftSumset, mem_cappedSumset]
    let pref := (Finset.univ.filter fun j : Fin (numLayers Z.card) ↦ j.val < m).biUnion
      (dyadicLayer Z' t (numLayers Z.card))
    let curr := dyadicLayer Z' t (numLayers Z.card) ⟨m, hmL⟩
    have hunion : (Finset.univ.filter fun j : Fin (numLayers Z.card) ↦ j.val < m + 1).biUnion
        (dyadicLayer Z' t (numLayers Z.card)) = pref ∪ curr := by
      ext x
      simp only [pref, curr, mem_union, mem_biUnion, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨j, hj, hxj⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · exact Or.inl ⟨j, hlt, hxj⟩
        · right; have hj_eq : j = ⟨m, hmL⟩ := Fin.ext heq; rwa [← hj_eq]
      · rintro (⟨j, hj, hxj⟩ | hxc)
        · exact ⟨j, Nat.lt_succ_of_lt hj, hxj⟩
        · exact ⟨⟨m, hmL⟩, Nat.lt_succ_self m, hxc⟩
    have hdisj : Disjoint pref curr := by
      rw [Finset.disjoint_biUnion_left]
      intro j hj
      rw [mem_filter] at hj
      exact dyadicLayer_pairwise_disjoint Z' t (numLayers Z.card) (fun heq ↦ by
        have := congr_arg Fin.val heq; dsimp only at this; omega)
    have hadd : (fun i ↦ (Y i ∩ (pref ∪ curr)).sum id) =
        (fun i ↦ (Y i ∩ pref).sum id) + (fun i ↦ (Y i ∩ curr).sum id) := by
      ext i; simp only [Pi.add_apply, inter_union_distrib_left]
      exact sum_union (hdisj.mono inter_subset_right inter_subset_right)
    rw [hunion, hadd]
    refine ⟨add_mem_sumset ih' (hgood ⟨m, hmL⟩), fun i ↦ ?_⟩
    exact (Finset.sum_le_sum_of_subset inter_subset_left).trans (hsum i)

/-- Query count bound for `kSubsetSumRandLoop`. -/
private theorem countQueries_kSubsetSumRandLoop_le {k : ℕ} (hk : 1 ≤ k) (Z : Finset ℕ) (t : ℕ)
    (δ : ℝ) (coins : KssRandCoins k Z t δ) :
    ∀ m ≤ numLayers Z.card,
      (kSubsetSumRandLoop k Z t δ coins m).countQueries honest ≤
        (∑ j ∈ Finset.univ.filter (fun j : Fin (numLayers Z.card) ↦ j.val < m),
          (colorCodingLayer k (dyadicLayer (Z.filter (· ≤ t)) t (numLayers Z.card) j) t
            (2 ^ (j.val + 1)) (layerDelta k (numLayers Z.card) δ) (coins j)).countQueries honest) +
        m * (9 * k * 4 ^ k * (t + 1) ^ k * (Nat.log 2 (t + 1) + 2)) := by
  intro m hm
  induction m with
  | zero =>
    simp only [kSubsetSumRandLoop, FreeM.countQueries_pure, Nat.not_lt_zero, filter_false,
      sum_empty, zero_mul, add_zero, le_refl]
  | succ m ih =>
    have hmL : m < numLayers Z.card := hm
    have ih' := ih (Nat.le_of_lt hmL)
    rw [kSubsetSumRandLoop]
    simp only [hmL, ↓reduceDIte, FreeM.countQueries_bind]
    have hfft := countQueries_mdFftSumset_uniform_le hk t
      ((kSubsetSumRandLoop k Z t δ coins m).eval honest)
      ((colorCodingLayer k (dyadicLayer (Z.filter (· ≤ t)) t (numLayers Z.card) ⟨m, hmL⟩) t
        (2 ^ (m + 1)) (layerDelta k (numLayers Z.card) δ) (coins ⟨m, hmL⟩)).eval honest)
    have hfilt : (Finset.univ.filter fun j : Fin (numLayers Z.card) ↦ j.val < m + 1) =
        insert ⟨m, hmL⟩ (Finset.univ.filter fun j : Fin (numLayers Z.card) ↦ j.val < m) := by
      ext j; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
      omega
    have hnotmem : (⟨m, hmL⟩ : Fin (numLayers Z.card)) ∉
        Finset.univ.filter fun j : Fin (numLayers Z.card) ↦ j.val < m := by
      simp only [mem_filter, mem_univ, true_and, lt_self_iff_false, not_false_eq_true]
    rw [hfilt, Finset.sum_insert hnotmem]
    dsimp only
    set K := 9 * k * 4 ^ k * (t + 1) ^ k * (Nat.log 2 (t + 1) + 2)
    have hmul : (m + 1) * K = m * K + K := by ring
    omega

/-- **Theorem `theorem:bringmann` (`main.tex` L568–570)**:
Given a set `Z ⊆ ℕ` of `n ≥ 1` positive integers, targets `t_1, ..., t_k` (`≤ t`, `1 ≤ t`), and
error tolerance `δ ∈ (0, 1]`, Algorithm 6 (`kSubsetSumRand`) is one-sided sound, captures
`targets` with probability `≥ 1 - δ` whenever `HasKSubsetSum k Z targets` holds, and runs in
`Õ(n + t^k)` arithmetic operations on every coin realization. -/
theorem theorem_randomized_kss {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Z : Finset ℕ) (targets : Fin k → ℕ) (t : ℕ) (δ : ℝ),
      (∀ z ∈ Z, 0 < z) → 1 ≤ Z.card → 1 ≤ t → (∀ i, targets i ≤ t) → 0 < δ → δ ≤ 1 →
        (∀ S ∈ (kSubsetSumRandLaw k Z t δ).support, ∀ v ∈ S,
          HasKSubsetSum k Z v ∧ ∀ i, v i ≤ t) ∧
        (HasKSubsetSum k Z targets →
          1 - δ ≤ ((kSubsetSumRandLaw k Z t δ).toOuterMeasure {S | targets ∈ S}).toReal) ∧
        (∀ coins, (Z.card : ℝ) + ((kSubsetSumRand k Z t δ coins).countQueries honest : ℝ) ≤
          C * ((Z.card : ℝ) + (t : ℝ) ^ k * (Real.log (t : ℝ) + 1) *
            (Real.log (Z.card : ℝ) + 1) *
            (Real.log (Z.card : ℝ) + Real.log (1 / δ) + 1) ^ (k + 2))) := by
  classical
  obtain ⟨Clayer, hClayer_pos, hClayer⟩ := lemma_colorCodingLayer hk
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set Klog : ℝ := 2 / Real.log 2 + 6
  set Klayers : ℝ := 1 / Real.log 2 + 2
  set Karg : ℝ := 2 * Klayers + ((k : ℝ) + 1) * Real.log 2 + 2
  set Cfft : ℝ := 9 * (k : ℝ) * 4 ^ k * 2 ^ k * Klog
  set C₀ : ℝ := max 1 (Klayers * (Clayer * (1 + Karg ^ (k + 2)) + Cfft))
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C₀, hC₀_pos, fun Z targets t δ hpos hZcard ht htargets hδ hδ1 ↦ ?_⟩
  let L := numLayers Z.card
  let Z' := Z.filter (· ≤ t)
  let δ' := layerDelta k L δ
  have hL1 : 1 ≤ L := one_le_numLayers Z.card
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
  have hδ'_pos : 0 < δ' := div_pos (lt_min hδ (by positivity)) hLpos
  have hδ'_le : δ' ≤ 1 / (2 : ℝ) ^ (k + 1) := by
    calc δ' = min δ (1 / (2 : ℝ) ^ (k + 1)) / (L : ℝ) := rfl
      _ ≤ (1 / (2 : ℝ) ^ (k + 1)) / 1 :=
          div_le_div₀ (by positivity) (min_le_right _ _) zero_lt_one (by exact_mod_cast hL1)
      _ = 1 / (2 : ℝ) ^ (k + 1) := div_one _
  have hZ'card : Z'.card ≤ 2 ^ L := (Finset.card_filter_le _ _).trans (le_two_pow_numLayers Z.card)
  refine ⟨fun S hS v hv ↦ ?_, fun hK ↦ ?_, fun coins ↦ ?_⟩
  · simp only [kSubsetSumRandLaw, PMF.mem_support_map_iff] at hS
    obtain ⟨c, _, rfl⟩ := hS
    exact kSubsetSumRand_sound k Z t δ c hv
  · obtain ⟨Y, hYsub, hYdisj, hYsum⟩ :=
      hasKSubsetSum_iff.mp ((hasKSubsetSum_filter_le_iff htargets).mpr hK)
    have hYsum_le : ∀ i, (Y i).sum id ≤ t := fun i ↦ (hYsum i).le.trans (htargets i)
    have hfail_le : ((kSubsetSumRandLaw k Z t δ).toOuterMeasure {S | targets ∈ S}ᶜ).toReal ≤ δ := by
      rw [kSubsetSumRandLaw, PMF.toOuterMeasure_map_apply]
      let bad : ∀ j : Fin L, Set (LayerCoins k (dyadicLayer Z' t L j) (2 ^ (j.val + 1)) δ') :=
        fun j ↦ {c_j | (fun i ↦ (Y i ∩ dyadicLayer Z' t L j).sum id) ∉
          (colorCodingLayer k (dyadicLayer Z' t L j) t (2 ^ (j.val + 1)) δ' c_j).eval honest}
      have hcov : (fun c ↦ (kSubsetSumRand k Z t δ c).eval honest) ⁻¹' {S | targets ∈ S}ᶜ ⊆
          {c | ∃ j : Fin L, c j ∈ bad j} := by
        intro c hc
        by_contra hnb
        simp only [Set.mem_ofPred_eq, not_exists] at hnb
        have hgood : ∀ j : Fin L,
            (fun i ↦ (Y i ∩ dyadicLayer Z' t L j).sum id) ∈
              (colorCodingLayer k (dyadicLayer Z' t L j) t (2 ^ (j.val + 1)) δ' (c j)).eval
                honest := fun j ↦ by
          have hj := hnb j
          change ¬ ((fun i ↦ (Y i ∩ dyadicLayer Z' t L j).sum id) ∉
            (colorCodingLayer k (dyadicLayer Z' t L j) t (2 ^ (j.val + 1)) δ' (c j)).eval honest)
            at hj
          exact not_not.mp hj
        have hloop := kSubsetSumRandLoop_complete hYsum_le hgood L le_rfl
        have hbiU : (Finset.univ.filter fun j : Fin L ↦ j.val < L).biUnion (dyadicLayer Z' t L) =
            Z' := by
          have hf : (Finset.univ.filter fun j : Fin L ↦ j.val < L) = Finset.univ := by
            ext j; simp only [mem_filter, mem_univ, j.isLt, and_self]
          rw [hf, biUnion_dyadicLayer hL1 (fun z hz ↦ (mem_filter.mp hz).2)]
        rw [hbiU] at hloop
        have heq_t : (fun i ↦ (Y i ∩ Z').sum id) = targets := by
          ext i; rw [inter_eq_left.mpr (hYsub i), hYsum i]
        rw [heq_t] at hloop
        exact hc hloop
      have hmono := ENNReal.toReal_mono (toOuterMeasure_ne_top (kSubsetSumRandCoinsPMF k Z t δ) _)
        (MeasureTheory.measure_mono hcov)
      refine hmono.trans ((prob_pi_exists_le_sum _ bad).trans ?_)
      have hper_j : ∀ j : Fin L,
          ((layerCoinsPMF k (dyadicLayer Z' t L j) (2 ^ (j.val + 1)) δ').toOuterMeasure
            (bad j)).toReal ≤ δ' := by
        intro j
        have hpos_j : ∀ z ∈ dyadicLayer Z' t L j, 0 < z := fun z hz ↦
          hpos z ((filter_subset _ _) (dyadicLayer_subset Z' t L j hz))
        have hlayer_j := dyadicLayer_isLayerInstance (t := t) hZ'card j
        have hsucc := (hClayer (dyadicLayer Z' t L j) t (2 ^ (j.val + 1)) δ' hpos_j hlayer_j ht
          hδ'_pos hδ'_le).2.1 (fun i ↦ Y i ∩ dyadicLayer Z' t L j)
          (fun _ ↦ inter_subset_right)
          (fun i₁ i₂ hne ↦ (hYdisj hne).mono inter_subset_left inter_subset_left)
          (fun i ↦ (Finset.sum_le_sum_of_subset inter_subset_left).trans (hYsum_le i))
        have hcompl := toOuterMeasure_toReal_add_compl
          (colorCodingLayerLaw k (dyadicLayer Z' t L j) t (2 ^ (j.val + 1)) δ')
          {S | (fun i ↦ (Y i ∩ dyadicLayer Z' t L j).sum id) ∈ S}
        have hmap_bad : (colorCodingLayerLaw k (dyadicLayer Z' t L j) t (2 ^ (j.val + 1))
            δ').toOuterMeasure {S | (fun i ↦ (Y i ∩ dyadicLayer Z' t L j).sum id) ∈ S}ᶜ =
            (layerCoinsPMF k (dyadicLayer Z' t L j) (2 ^ (j.val + 1)) δ').toOuterMeasure
              (bad j) := by
          rw [colorCodingLayerLaw_eq, PMF.toOuterMeasure_map_apply]; rfl
        rw [hmap_bad] at hcompl
        linarith
      calc ∑ j : Fin L, ((layerCoinsPMF k (dyadicLayer Z' t L j) (2 ^ (j.val + 1))
              δ').toOuterMeasure (bad j)).toReal
          ≤ ∑ _j : Fin L, δ' := Finset.sum_le_sum fun j _ ↦ hper_j j
        _ = (L : ℝ) * δ' := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = min δ (1 / (2 : ℝ) ^ (k + 1)) := mul_div_cancel₀ _ hLpos.ne'
        _ ≤ δ := min_le_left _ _
    have hcompl := toOuterMeasure_toReal_add_compl (kSubsetSumRandLaw k Z t δ) {S | targets ∈ S}
    linarith
  · have hq_nat := countQueries_kSubsetSumRandLoop_le hk Z t δ coins L le_rfl
    have hfilt_univ : (Finset.univ.filter fun j : Fin L ↦ j.val < L) = Finset.univ := by
      ext j; simp only [mem_filter, mem_univ, j.isLt, and_self]
    rw [hfilt_univ] at hq_nat
    have hqR : ((kSubsetSumRand k Z t δ coins).countQueries honest : ℝ) ≤
        (∑ j : Fin L, ((colorCodingLayer k (dyadicLayer Z' t L j) t (2 ^ (j.val + 1)) δ'
          (coins j)).countQueries honest : ℝ)) +
        (L : ℝ) * (9 * (k : ℝ) * 4 ^ k * ((t : ℝ) + 1) ^ k * ((Nat.log 2 (t + 1) : ℝ) + 2)) := by
      exact_mod_cast hq_nat
    have hlogn0 : 0 ≤ Real.log (Z.card : ℝ) := Real.log_nonneg (by exact_mod_cast hZcard)
    have hlogt0 : 0 ≤ Real.log (t : ℝ) := Real.log_nonneg (by exact_mod_cast ht)
    have hlogd0 : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ).mpr hδ1)
    have hL_le : (L : ℝ) ≤ Klayers * (Real.log (Z.card : ℝ) + 1) := by
      have hc := natClog_two_le_real_log hZcard
      have hLmax : (L : ℝ) = max 1 (Nat.clog 2 Z.card : ℝ) := by
        simp only [L, numLayers, Nat.cast_max, Nat.cast_one]
      rw [hLmax]
      refine max_le ?_ ?_
      · simp only [Klayers]; nlinarith [div_pos zero_lt_one hlog2]
      · simp only [Klayers]
        have h1 : Real.log (Z.card : ℝ) / Real.log 2 = (1 / Real.log 2) * Real.log (Z.card : ℝ) :=
          by ring
        nlinarith [div_pos zero_lt_one hlog2]
    have hlogL_le : Real.log (L : ℝ) ≤ Klayers * (Real.log (Z.card : ℝ) + 1) := by
      have h1 : Real.log (L : ℝ) ≤ (L : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos hLpos]
      exact h1.trans hL_le
    have hlog_inv_δ' : Real.log (1 / δ') ≤
        Real.log (L : ℝ) + Real.log (1 / δ) + ((k : ℝ) + 1) * Real.log 2 := by
      have hmin_ge : 1 / min δ (1 / (2 : ℝ) ^ (k + 1)) ≤ (1 / δ) * (2 : ℝ) ^ (k + 1) := by
        rw [one_div_le (lt_min hδ (by positivity)) (by positivity)]
        rcases le_total δ (1 / (2 : ℝ) ^ (k + 1)) with hle | hle
        · rw [min_eq_left hle]
          calc 1 / (1 / δ * (2 : ℝ) ^ (k + 1)) = δ / (2 : ℝ) ^ (k + 1) := by field_simp
            _ ≤ δ := div_le_self hδ.le (one_le_pow₀ (by norm_num))
        · rw [min_eq_right hle]
          calc 1 / (1 / δ * (2 : ℝ) ^ (k + 1)) = δ * (1 / (2 : ℝ) ^ (k + 1)) := by field_simp
            _ ≤ 1 * (1 / (2 : ℝ) ^ (k + 1)) := by gcongr
            _ = 1 / (2 : ℝ) ^ (k + 1) := one_mul _
      have h1d' : 1 / δ' = (L : ℝ) * (1 / min δ (1 / (2 : ℝ) ^ (k + 1))) := by
        simp only [δ', layerDelta]; field_simp
      rw [h1d', Real.log_mul hLpos.ne' (by positivity)]
      have hlog_m : Real.log (1 / min δ (1 / (2 : ℝ) ^ (k + 1))) ≤
          Real.log ((1 / δ) * (2 : ℝ) ^ (k + 1)) :=
        Real.log_le_log (by positivity) hmin_ge
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog_m
      push_cast at hlog_m
      linarith
    have hper_j_q : ∀ j : Fin L,
        ((colorCodingLayer k (dyadicLayer Z' t L j) t (2 ^ (j.val + 1)) δ'
          (coins j)).countQueries honest : ℝ) ≤
        Clayer * (1 + Karg ^ (k + 2)) * (t : ℝ) ^ k * (Real.log (t : ℝ) + 1) *
          (Real.log (Z.card : ℝ) + Real.log (1 / δ) + 1) ^ (k + 2) := by
      intro j
      have hpos_j : ∀ z ∈ dyadicLayer Z' t L j, 0 < z := fun z hz ↦
        hpos z ((filter_subset _ _) (dyadicLayer_subset Z' t L j hz))
      have hq_j := (hClayer (dyadicLayer Z' t L j) t (2 ^ (j.val + 1)) δ' hpos_j
        (dyadicLayer_isLayerInstance hZ'card j) ht hδ'_pos hδ'_le).2.2 (coins j)
      have hlog_arg : Real.log (((2 ^ (j.val + 1) : ℕ) : ℝ) / δ') + 1 ≤
          Karg * (Real.log (Z.card : ℝ) + Real.log (1 / δ) + 1) := by
        rw [div_eq_mul_inv, Real.log_mul (by positivity) (inv_ne_zero hδ'_pos.ne'),
          Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, ← one_div]
        have hjL : ((j.val + 1 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast j.isLt
        have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
        have hj_term : ((j.val + 1 : ℕ) : ℝ) * Real.log 2 ≤
            Klayers * (Real.log (Z.card : ℝ) + 1) := by
          calc ((j.val + 1 : ℕ) : ℝ) * Real.log 2 ≤ (L : ℝ) * 1 :=
                mul_le_mul hjL hlog2_le hlog2.le hLpos.le
            _ = (L : ℝ) := mul_one _
            _ ≤ Klayers * (Real.log (Z.card : ℝ) + 1) := hL_le
        set S := Real.log (Z.card : ℝ) + Real.log (1 / δ) + 1
        have hS1 : 1 ≤ S := by simp only [S]; linarith
        have hlogn_le_S : Real.log (Z.card : ℝ) + 1 ≤ S := by simp only [S]; linarith
        have hlogd_le_S : Real.log (1 / δ) ≤ S := by simp only [S]; linarith
        have hK1 : 0 ≤ Klayers := by simp only [Klayers]; positivity
        have hK2 : 0 ≤ ((k : ℝ) + 1) * Real.log 2 + 1 := by positivity
        have hA : ((j.val + 1 : ℕ) : ℝ) * Real.log 2 ≤ Klayers * S :=
          hj_term.trans (mul_le_mul_of_nonneg_left hlogn_le_S hK1)
        have hB : Real.log (L : ℝ) ≤ Klayers * S :=
          hlogL_le.trans (mul_le_mul_of_nonneg_left hlogn_le_S hK1)
        have hC : ((k : ℝ) + 1) * Real.log 2 + 1 ≤ (((k : ℝ) + 1) * Real.log 2 + 1) * S := by
          calc ((k : ℝ) + 1) * Real.log 2 + 1 = (((k : ℝ) + 1) * Real.log 2 + 1) * 1 :=
                (mul_one _).symm
            _ ≤ (((k : ℝ) + 1) * Real.log 2 + 1) * S := mul_le_mul_of_nonneg_left hS1 hK2
        have hKarg_eq : Karg * S =
            Klayers * S + Klayers * S + (((k : ℝ) + 1) * Real.log 2 + 1) * S + S := by
          simp only [Karg]; ring
        linarith
      have hlog_arg_nonneg : 0 ≤ Real.log (((2 ^ (j.val + 1) : ℕ) : ℝ) / δ') + 1 := by
        have h1 : 1 ≤ ((2 ^ (j.val + 1) : ℕ) : ℝ) / δ' := by
          rw [one_le_div hδ'_pos]
          have hδ'1 : δ' ≤ 1 := hδ'_le.trans (div_le_self zero_le_one (one_le_pow₀ (by norm_num)))
          have h2 : (1 : ℝ) ≤ ((2 ^ (j.val + 1) : ℕ) : ℝ) := by
            exact_mod_cast one_le_pow₀ (by norm_num : 1 ≤ 2)
          linarith
        linarith [Real.log_nonneg h1]
      have hdenom1 : (1 : ℝ) ≤ (((2 ^ (j.val + 1) : ℕ) : ℝ)) ^ (k - 1) := by
        exact_mod_cast one_le_pow₀ (one_le_pow₀ (by norm_num : 1 ≤ 2))
      have hfrac_le : (Real.log (((2 ^ (j.val + 1) : ℕ) : ℝ) / δ') + 1) ^ (k + 2) /
            (((2 ^ (j.val + 1) : ℕ) : ℝ)) ^ (k - 1) ≤
          Karg ^ (k + 2) * (Real.log (Z.card : ℝ) + Real.log (1 / δ) + 1) ^ (k + 2) := by
        calc _ ≤ (Real.log (((2 ^ (j.val + 1) : ℕ) : ℝ) / δ') + 1) ^ (k + 2) :=
              div_le_self (by positivity) hdenom1
          _ ≤ (Karg * (Real.log (Z.card : ℝ) + Real.log (1 / δ) + 1)) ^ (k + 2) :=
              pow_le_pow_left₀ hlog_arg_nonneg hlog_arg (k + 2)
          _ = Karg ^ (k + 2) * (Real.log (Z.card : ℝ) + Real.log (1 / δ) + 1) ^ (k + 2) :=
              mul_pow _ _ _
      have hone_le_pow : (1 : ℝ) ≤ (Real.log (Z.card : ℝ) + Real.log (1 / δ) + 1) ^ (k + 2) :=
        one_le_pow₀ (by linarith)
      refine hq_j.trans ?_
      calc Clayer * (t : ℝ) ^ k * (Real.log (t : ℝ) + 1) *
            (1 + (Real.log (((2 ^ (j.val + 1) : ℕ) : ℝ) / δ') + 1) ^ (k + 2) /
              (((2 ^ (j.val + 1) : ℕ) : ℝ)) ^ (k - 1))
          ≤ Clayer * (t : ℝ) ^ k * (Real.log (t : ℝ) + 1) *
            ((1 + Karg ^ (k + 2)) *
              (Real.log (Z.card : ℝ) + Real.log (1 / δ) + 1) ^ (k + 2)) := by
            gcongr; linarith
        _ = Clayer * (1 + Karg ^ (k + 2)) * (t : ℝ) ^ k * (Real.log (t : ℝ) + 1) *
              (Real.log (Z.card : ℝ) + Real.log (1 / δ) + 1) ^ (k + 2) := by ring
    have htp1 : ((t : ℝ) + 1) ^ k ≤ 2 ^ k * (t : ℝ) ^ k := by
      have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) k
    have hlogt : (Nat.log 2 (t + 1) : ℝ) + 2 ≤ Klog * (Real.log (t : ℝ) + 1) :=
      natLog_succ_add_two_le ht
    have hone_le_pow : (1 : ℝ) ≤ (Real.log (Z.card : ℝ) + Real.log (1 / δ) + 1) ^ (k + 2) :=
      one_le_pow₀ (by linarith)
    have hsum_q : (∑ j : Fin L, ((colorCodingLayer k (dyadicLayer Z' t L j) t (2 ^ (j.val + 1)) δ'
          (coins j)).countQueries honest : ℝ)) ≤
        (L : ℝ) * (Clayer * (1 + Karg ^ (k + 2)) * (t : ℝ) ^ k * (Real.log (t : ℝ) + 1) *
          (Real.log (Z.card : ℝ) + Real.log (1 / δ) + 1) ^ (k + 2)) := by
      calc _ ≤ ∑ _j : Fin L, _ := Finset.sum_le_sum fun j _ ↦ hper_j_q j
        _ = _ := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hfft_q : (L : ℝ) * (9 * (k : ℝ) * 4 ^ k * ((t : ℝ) + 1) ^ k *
          ((Nat.log 2 (t + 1) : ℝ) + 2)) ≤
        (L : ℝ) * (Cfft * (t : ℝ) ^ k * (Real.log (t : ℝ) + 1) *
          (Real.log (Z.card : ℝ) + Real.log (1 / δ) + 1) ^ (k + 2)) := by
      calc (L : ℝ) * (9 * (k : ℝ) * 4 ^ k * ((t : ℝ) + 1) ^ k * ((Nat.log 2 (t + 1) : ℝ) + 2))
          ≤ (L : ℝ) * (9 * (k : ℝ) * 4 ^ k * (2 ^ k * (t : ℝ) ^ k) *
              (Klog * (Real.log (t : ℝ) + 1))) := by gcongr
        _ = (L : ℝ) * (Cfft * (t : ℝ) ^ k * (Real.log (t : ℝ) + 1) * 1) := by
            simp only [Cfft]; ring
        _ ≤ (L : ℝ) * (Cfft * (t : ℝ) ^ k * (Real.log (t : ℝ) + 1) *
              (Real.log (Z.card : ℝ) + Real.log (1 / δ) + 1) ^ (k + 2)) := by gcongr
    have hq_tot : ((kSubsetSumRand k Z t δ coins).countQueries honest : ℝ) ≤
        C₀ * ((t : ℝ) ^ k * (Real.log (t : ℝ) + 1) * (Real.log (Z.card : ℝ) + 1) *
          (Real.log (Z.card : ℝ) + Real.log (1 / δ) + 1) ^ (k + 2)) := by
      have hC_ge : Klayers * (Clayer * (1 + Karg ^ (k + 2)) + Cfft) ≤ C₀ := le_max_right _ _
      calc ((kSubsetSumRand k Z t δ coins).countQueries honest : ℝ)
          ≤ (L : ℝ) * ((Clayer * (1 + Karg ^ (k + 2)) + Cfft) * (t : ℝ) ^ k *
              (Real.log (t : ℝ) + 1) *
              (Real.log (Z.card : ℝ) + Real.log (1 / δ) + 1) ^ (k + 2)) := by linarith
        _ ≤ (Klayers * (Real.log (Z.card : ℝ) + 1)) *
              ((Clayer * (1 + Karg ^ (k + 2)) + Cfft) * (t : ℝ) ^ k *
              (Real.log (t : ℝ) + 1) *
              (Real.log (Z.card : ℝ) + Real.log (1 / δ) + 1) ^ (k + 2)) := by gcongr
        _ = (Klayers * (Clayer * (1 + Karg ^ (k + 2)) + Cfft)) *
              ((t : ℝ) ^ k * (Real.log (t : ℝ) + 1) * (Real.log (Z.card : ℝ) + 1) *
              (Real.log (Z.card : ℝ) + Real.log (1 / δ) + 1) ^ (k + 2)) := by ring
        _ ≤ C₀ * ((t : ℝ) ^ k * (Real.log (t : ℝ) + 1) * (Real.log (Z.card : ℝ) + 1) *
              (Real.log (Z.card : ℝ) + Real.log (1 / δ) + 1) ^ (k + 2)) := by gcongr
    have h1C : (1 : ℝ) ≤ C₀ := le_max_left _ _
    have hZ_le : (Z.card : ℝ) ≤ C₀ * (Z.card : ℝ) := by
      calc (Z.card : ℝ) = 1 * (Z.card : ℝ) := (one_mul _).symm
        _ ≤ C₀ * (Z.card : ℝ) := mul_le_mul_of_nonneg_right h1C (Nat.cast_nonneg _)
    linarith

end Papers.arxiv_2112_04244
