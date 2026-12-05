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
public import CslibFrontier.Probability.PMF.EventBind
public import CslibFrontier.Probability.PMF.Uniform
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2112_04244.ColorCoding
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
# Randomized Cardinality-Constrained $k$-Subset Sum (`CardColorCodingLayer`)

Formalizes Section 4.2 (`main.tex` L660–752, `CardColorCodingLayer` and Theorem L717–719) of
Antonopoulos, Pagourtzis, Petsalakis, and Vasilakis, *Faster Algorithms for $k$-Subset Sum and
Variations* (`arXiv:2112.04244`, `main.tex`).

## Formalization Note (Discrepancy 3)

Section 4.2 (`main.tex` L669, L707–715, L730, L737) omits layering and defines
`CardColorCodingLayer(Z, t, c, δ)` identically to `ColorCodingLayer` (Algorithm 5) while keeping
the leaf sum cap `⌊2 γ t / c⌋`. Because `Z` is not a `c`-layer instance, any solution containing
an element `z > 2 γ t / c` is dropped with probability `1`. We prove this formally in
`cardColorCodingLayerOrig_fails_counterexample` (`k = 2, c_1 = 1, c_2 = 128, c = 128,
t_1 = 100000, t_2 = 8256, t = 100000, δ = 1/8`, where `2 γ t / c = 93750 < 100000`).

The sharp repair (`cardColorCodingLayer`) keeps sum cap `t` (instead of `2 γ t / c`) in each
leaf `CardColorCoding(Z_j, t, γ, δ / c)` and cardinality cap `min c (2^h γ)` at binary-tree
level `h`. This preserves exact one-sided soundness and success probability `≥ 1 - δ` for all
valid instances, while achieving the exact stated `Õ(n + t^k c^k)` complexity of Theorem
L717–719 (`theorem_randomized_kss_card`).

## Main definitions

* `combineTreeCardOrig`, `cardColorCodingLayerOrig`, `cardColorCodingLayerOrigLaw`: literal
  Section 4.2 `CardColorCodingLayer` retaining the `2 γ t / c` sum cap.
* `combineTreeCard`, `cardColorCodingLayer`, `cardColorCodingLayerLaw`: repaired
  `CardColorCodingLayer` keeping sum cap `t` and cardinality caps `min c (2^h γ)`.

## Main results

* `cardColorCodingLayerOrig_fails_counterexample`: Discrepancy 3 counterexample (`main.tex`
  L707–719, L730).
* `cardColorCodingLayer_sound`, `cardColorCodingLayer_prob_ge`: one-sided soundness and
  `≥ 1 - δ` success probability of repaired `cardColorCodingLayer`.
* `theorem_randomized_kss_card`: Theorem L717–719 (`main.tex`), deciding
  cardinality-constrained $k$-Subset Sum w.p. `≥ 1 - δ` in `Õ(n + t^k c^k)` arithmetic
  operations.
-/

public section

namespace Papers.arxiv_2112_04244

open Finset Cslib Cslib.Query Cslib.Query.ArithQuery Cslib.Probability.PMF
open scoped ENNReal

/-! ### Discrepancy 3: Literal `CardColorCodingLayer` (`main.tex` L707–715, L730) -/

/-- Binary-tree combination with literal sum cap `(2^(d + 1) * 2 * γ * t) / c`
(`main.tex` L480, L707–712, L737). -/
noncomputable def combineTreeCardOrig (k t c γ : ℕ)
    (leaves : ℕ → FreeM (ArithQuery ℂ) (Finset (Fin (2 * k) → ℕ))) :
    (d offset : ℕ) → FreeM (ArithQuery ℂ) (Finset (Fin (2 * k) → ℕ))
  | 0, offset => leaves offset
  | d + 1, offset => do
    let left ← combineTreeCardOrig k t c γ leaves d offset
    let right ← combineTreeCardOrig k t c γ leaves d (offset + 2 ^ d)
    mdFftSumset (packPair (fun _ : Fin k ↦ (2 ^ (d + 1) * 2 * γ * t) / c) (fun _ : Fin k ↦ c))
      left right

/-- Literal `CardColorCodingLayer` as specified at `main.tex` L707–715 & L730 (retaining the
`2 γ t / c` leaf sum cap). -/
noncomputable def cardColorCodingLayerOrig (k : ℕ) (Z : Finset ℕ) (t c : ℕ) (δ : ℝ)
    (coins : LayerCoins k Z c δ) : FreeM (ArithQuery ℂ) (Finset (Fin (2 * k) → ℕ)) := by
  classical
  exact if Z = ∅ then
    pure {0}
  else if layerUseDirect c δ then
    cardColorCoding k Z t c δ coins.1
  else
    let h := coins.2.1
    let hs := coins.2.2
    let γ := layerGamma c δ
    let leaves : ℕ → FreeM (ArithQuery ℂ) (Finset (Fin (2 * k) → ℕ)) := fun j ↦
      if hj : j < layerM c δ then
        cardColorCoding k (bucket Z h ⟨j, hj⟩) ((2 * γ * t) / c) γ (δ / (c : ℝ)) (hs ⟨j, hj⟩)
      else
        pure {0}
    do
      let S ← combineTreeCardOrig k t c γ leaves (layerHeight c δ) 0
      pure (S ∩ box (packPair (fun _ : Fin k ↦ t) (fun _ : Fin k ↦ c)))

/-- Output distribution of literal `CardColorCodingLayer`. -/
noncomputable def cardColorCodingLayerOrigLaw (k : ℕ) (Z : Finset ℕ) (t c : ℕ) (δ : ℝ) :
    PMF (Finset (Fin (2 * k) → ℕ)) :=
  (layerCoinsPMF k Z c δ).map fun coins ↦ (cardColorCodingLayerOrig k Z t c δ coins).eval honest

/-- Split a power-of-two subtree bound into left and right child bounds. -/
private theorem tree_split_bounds {offset d m : ℕ} (hle : offset + 2 ^ (d + 1) ≤ m) :
    offset + 2 ^ d ≤ m ∧ offset + 2 ^ d + 2 ^ d ≤ m := by
  have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
  rw [hpow] at hle
  exact ⟨(Nat.add_le_add_left (Nat.le_add_right (2 ^ d) (2 ^ d)) offset).trans hle,
    by rwa [add_assoc]⟩

/-- Every tuple produced by `combineTreeCardOrig` uses only elements `≤ cap₀` whenever every
leaf uses only elements `≤ cap₀`. -/
private theorem combineTreeCardOrig_sound_filter (k t c γ cap₀ : ℕ) (Z : Finset ℕ) {m : ℕ}
    (h : Z → Fin m) (leaves : ℕ → FreeM (ArithQuery ℂ) (Finset (Fin (2 * k) → ℕ)))
    (hleaves : ∀ j (hj : j < m), ∀ v ∈ (leaves j).eval honest,
      HasKSubsetSumCard k ((bucket Z h ⟨j, hj⟩).filter (· ≤ cap₀)) (unpackFst v) (unpackSnd v)) :
    ∀ (d offset : ℕ), offset + 2 ^ d ≤ m →
      ∀ v ∈ (combineTreeCardOrig k t c γ leaves d offset).eval honest,
        HasKSubsetSumCard k ((bucketRange Z h d offset).filter (· ≤ cap₀))
          (unpackFst v) (unpackSnd v)
  | 0, offset, hle, v, hv => by
    have hoff : offset < m := by omega
    have hK := hleaves offset hoff v hv
    rwa [bucketRange_zero Z h hoff]
  | d + 1, offset, hle, v, hv => by
    simp only [combineTreeCardOrig, FreeM.eval_bind, eval_mdFftSumset, mem_cappedSumset,
      mem_sumset] at hv
    obtain ⟨⟨x, hx, y, hy, rfl⟩, _⟩ := hv
    obtain ⟨hleL, hleR⟩ := tree_split_bounds hle
    have hK₁ : HasKSubsetSumCard k ((bucketRange Z h d offset).filter (· ≤ cap₀))
        (unpackFst x) (unpackSnd x) := by
      rcases mem_insert.mp hx with rfl | hx'
      · simpa only [unpackFst_zero, unpackSnd_zero] using hasKSubsetSumCard_zero k _
      · exact combineTreeCardOrig_sound_filter k t c γ cap₀ Z h leaves hleaves d offset hleL x hx'
    have hK₂ : HasKSubsetSumCard k ((bucketRange Z h d (offset + 2 ^ d)).filter (· ≤ cap₀))
        (unpackFst y) (unpackSnd y) := by
      rcases mem_insert.mp hy with rfl | hy'
      · simpa only [unpackFst_zero, unpackSnd_zero] using hasKSubsetSumCard_zero k _
      · exact combineTreeCardOrig_sound_filter k t c γ cap₀ Z h leaves hleaves d
          (offset + 2 ^ d) hleR y hy'
    obtain ⟨hunion, hdisj⟩ := bucketRange_succ Z h d offset
    have hfilt_union : (bucketRange Z h (d + 1) offset).filter (· ≤ cap₀) =
        (bucketRange Z h d offset).filter (· ≤ cap₀) ∪
        (bucketRange Z h d (offset + 2 ^ d)).filter (· ≤ cap₀) := by
      rw [hunion, Finset.filter_union]
    have hdisj_f : Disjoint ((bucketRange Z h d offset).filter (· ≤ cap₀))
        ((bucketRange Z h d (offset + 2 ^ d)).filter (· ≤ cap₀)) :=
      hdisj.mono (filter_subset _ _) (filter_subset _ _)
    rw [hfilt_union, unpackFst_add, unpackSnd_add]
    exact hK₁.of_disjoint_union hdisj_f hK₂

/-- In the split branch (`Z ≠ ∅`, `¬ layerUseDirect c δ`), every tuple output by literal
`cardColorCodingLayerOrig` uses only elements `z ≤ (2 * layerGamma c δ * t) / c`. -/
theorem cardColorCodingLayerOrig_subset_le_cap {k : ℕ} {Z : Finset ℕ} {t c : ℕ} {δ : ℝ}
    (hZ : Z ≠ ∅) (hndir : ¬ layerUseDirect c δ) (coins : LayerCoins k Z c δ)
    {v : Fin (2 * k) → ℕ} (hv : v ∈ (cardColorCodingLayerOrig k Z t c δ coins).eval honest) :
    HasKSubsetSumCard k (Z.filter (· ≤ (2 * layerGamma c δ * t) / c))
      (unpackFst v) (unpackSnd v) := by
  classical
  rw [cardColorCodingLayerOrig] at hv
  simp only [hZ, hndir, ↓reduceIte, FreeM.eval_bind, FreeM.eval_pure, mem_inter] at hv
  have hleaves : ∀ j (hj : j < layerM c δ), ∀ u ∈ (if hj' : j < layerM c δ then
        cardColorCoding k (bucket Z coins.2.1 ⟨j, hj'⟩) ((2 * layerGamma c δ * t) / c)
          (layerGamma c δ) (δ / (c : ℝ)) (coins.2.2 ⟨j, hj'⟩) else pure {0}).eval honest,
      HasKSubsetSumCard k ((bucket Z coins.2.1 ⟨j, hj⟩).filter
        (· ≤ (2 * layerGamma c δ * t) / c)) (unpackFst u) (unpackSnd u) := by
    intro j hj u hu
    simp only [hj, ↓reduceDIte] at hu
    obtain ⟨hK, hs_le, _⟩ := cardColorCoding_sound k _ _ _ _ _ hu
    exact (hasKSubsetSumCard_filter_le_iff hs_le).mpr hK
  have hK := combineTreeCardOrig_sound_filter k t c (layerGamma c δ)
    ((2 * layerGamma c δ * t) / c) Z coins.2.1 _ hleaves (layerHeight c δ) 0
    (by simp only [zero_add, layerM_eq, le_refl]) v hv.1
  have hsub : (bucketRange Z coins.2.1 (layerHeight c δ) 0).filter
      (· ≤ (2 * layerGamma c δ * t) / c) ⊆ Z.filter (· ≤ (2 * layerGamma c δ * t) / c) :=
    Finset.filter_subset_filter _ (bucketRange_subset Z coins.2.1 (layerHeight c δ) 0)
  exact hK.mono hsub

/-- **Discrepancy 3 Counterexample (`main.tex` L669, L707–719, L730)**:
For `k = 2`, `c = 128`, `t = 100000`, `δ = 1 / 8 = 1 / 2^(2 + 1)`, and
`Z = insert 100000 (Finset.Icc 1 128)` (`|Z| = 129`), the disjoint subsets `Y 0 = {100000}`
(`sum = 100000`, `card = 1`) and `Y 1 = Finset.Icc 1 128` (`sum = 8256`, `card = 128`) satisfy
every standing and local hypothesis of Section 4.2 (`c_1 + c_2 = 129 = |Z|`,
`c = max {c_1, c_2} = 128`, `t = max {t_1, t_2} = 100000`, `δ ∈ (0, 1 / 2^(k + 1)]`),
yet literal `cardColorCodingLayerOrig` returns `packPair ![100000, 8256] ![1, 128]` with
probability `0` (since `2 γ t / c = 93750 < 100000`). -/
theorem cardColorCodingLayerOrig_fails_counterexample :
    let Z : Finset ℕ := insert 100000 (Finset.Icc 1 128)
    let Y : Fin 2 → Finset ℕ := ![{100000}, Finset.Icc 1 128]
    (∀ z ∈ Z, 0 < z) ∧ Z.card = 129 ∧
    (∀ i, Y i ⊆ Z) ∧ Pairwise (fun i j ↦ Disjoint (Y i) (Y j)) ∧
    (∀ i, (Y i).sum id ≤ 100000) ∧ (∀ i, (Y i).card ≤ 128) ∧
    (0 : ℝ) < 1 / 8 ∧ (1 / 8 : ℝ) ≤ 1 / (2 : ℝ) ^ (2 + 1) ∧
    ((cardColorCodingLayerOrigLaw 2 Z 100000 128 (1 / 8)).toOuterMeasure
      {S | packPair (fun i ↦ (Y i).sum id) (fun i ↦ (Y i).card) ∈ S}).toReal = 0 := by
  have hlog_eq : Real.log ((128 : ℝ) / (1 / 8 : ℝ)) / Real.log 2 = 10 := by
    have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have h1024 : (128 : ℝ) / (1 / 8 : ℝ) = (2 : ℝ) ^ (10 : ℕ) := by norm_num
    rw [h1024, Real.log_pow]
    push_cast
    field_simp
  have hndir : ¬ layerUseDirect 128 (1 / 8 : ℝ) := by
    rw [layerUseDirect_iff]
    push_cast
    rw [hlog_eq]
    norm_num
  have hgamma : layerGamma 128 (1 / 8 : ℝ) = 60 := by
    rw [layerGamma_eq]
    push_cast
    rw [hlog_eq]
    norm_num
  have hcap : (2 * layerGamma 128 (1 / 8 : ℝ) * 100000) / 128 = 93750 := by
    rw [hgamma]
  let Z : Finset ℕ := insert 100000 (Finset.Icc 1 128)
  let Y : Fin 2 → Finset ℕ := ![{100000}, Finset.Icc 1 128]
  have h01 : ∀ i : Fin 2, i = 0 ∨ i = 1 := fun i ↦ by omega
  have hZne : Z ≠ ∅ := insert_ne_empty _ _
  have hZpos : ∀ z ∈ Z, 0 < z := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hI
    · omega
    · rw [Finset.mem_Icc] at hI; omega
  have hZcard : Z.card = 129 := by
    have hnot : (100000 : ℕ) ∉ Finset.Icc 1 128 := by simp
    rw [card_insert_of_notMem hnot, Nat.card_Icc]
  have hdisj : Pairwise (fun i j : Fin 2 ↦ Disjoint (Y i) (Y j)) := by
    intro i j hij
    rcases h01 i with rfl | rfl <;> rcases h01 j with rfl | rfl
    · exact absurd rfl hij
    · simp only [Y, Matrix.cons_val_zero, Matrix.cons_val_one, Finset.disjoint_singleton_left,
        Finset.mem_Icc]
      omega
    · simp only [Y, Matrix.cons_val_zero, Matrix.cons_val_one, Finset.disjoint_singleton_right,
        Finset.mem_Icc]
      omega
    · exact absurd rfl hij
  have hsumIcc : (Finset.Icc 1 128).sum id = 8256 := by
    have h1 : (Finset.Icc 1 128).sum id = (Finset.range 129).sum id := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_range.mpr (by omega : 0 < 129))]
      simp only [id_eq, add_zero]
      refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext x
      simp only [Finset.mem_Icc, Finset.mem_erase, Finset.mem_range]
      omega
    rw [h1]
    simpa only [id_eq] using Finset.sum_range_id 129
  have hfilt : Z.filter (· ≤ 93750) = Finset.Icc 1 128 := by
    ext x
    simp only [Z, mem_filter, mem_insert, Finset.mem_Icc]
    omega
  have hnever : ∀ coins,
      packPair (fun i ↦ (Y i).sum id) (fun i ↦ (Y i).card) ∉
        (cardColorCodingLayerOrig 2 Z 100000 128 (1 / 8) coins).eval honest := by
    intro coins hmem
    have hK := cardColorCodingLayerOrig_subset_le_cap hZne hndir coins hmem
    rw [hcap, hfilt, unpackFst_packPair, unpackSnd_packPair] at hK
    obtain ⟨W, hWsub, _, hWsum, _⟩ := hasKSubsetSumCard_iff.mp hK
    have h0 : (W 0).sum id = 100000 := by
      have := hWsum 0
      simpa only [Y, Matrix.cons_val_zero, sum_singleton, id_eq] using this
    have hle : (W 0).sum id ≤ (Finset.Icc 1 128).sum id :=
      Finset.sum_le_sum_of_subset (hWsub 0)
    omega
  refine ⟨hZpos, hZcard, fun i ↦ ?_, hdisj, fun i ↦ ?_, fun i ↦ ?_, by norm_num, by norm_num, ?_⟩
  · rcases h01 i with rfl | rfl
    · intro x hx; simp only [Matrix.cons_val_zero, mem_singleton] at hx; subst hx
      exact mem_insert_self _ _
    · exact subset_insert _ _
  · rcases h01 i with rfl | rfl
    · simp only [Matrix.cons_val_zero, sum_singleton, id_eq, le_refl]
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, hsumIcc]; omega
  · rcases h01 i with rfl | rfl
    · simp only [Matrix.cons_val_zero, card_singleton]; omega
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Nat.card_Icc]; omega
  · rw [cardColorCodingLayerOrigLaw, PMF.toOuterMeasure_map_apply]
    have hempty : (fun coins ↦ (cardColorCodingLayerOrig 2 Z 100000 128 (1 / 8) coins).eval
        honest) ⁻¹' {S | packPair (fun i ↦ (Y i).sum id) (fun i ↦ (Y i).card) ∈ S} = ∅ := by
      ext coins
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact hnever coins
    rw [hempty, MeasureTheory.measure_empty, ENNReal.toReal_zero]

/-! ### Repaired `CardColorCodingLayer` and Theorem L717–719 (`main.tex` L717–752) -/

/-- Binary-tree combination for repaired `CardColorCodingLayer`: keeps sum cap `t` and caps
cardinalities at `min c (2^(d + 1) * γ)` at tree height `d + 1`. -/
noncomputable def combineTreeCard (k t c γ : ℕ)
    (leaves : ℕ → FreeM (ArithQuery ℂ) (Finset (Fin (2 * k) → ℕ))) :
    (d offset : ℕ) → FreeM (ArithQuery ℂ) (Finset (Fin (2 * k) → ℕ))
  | 0, offset => leaves offset
  | d + 1, offset => do
    let left ← combineTreeCard k t c γ leaves d offset
    let right ← combineTreeCard k t c γ leaves d (offset + 2 ^ d)
    mdFftSumset (packPair (fun _ : Fin k ↦ t) (fun _ : Fin k ↦ min c (2 ^ (d + 1) * γ)))
      left right

/-- **Repaired `CardColorCodingLayer` (`main.tex` Section 4.2, L705–752)**:
keeps sum cap `t` (instead of `2 γ t / c`) in every leaf `cardColorCoding` call and caps
cardinalities at `min c (2^h * γ)` in the binary tree, preserving exactness on arbitrary
(non-layered) instances while achieving `Õ(n + t^k c^k)`. -/
noncomputable def cardColorCodingLayer (k : ℕ) (Z : Finset ℕ) (t c : ℕ) (δ : ℝ)
    (coins : LayerCoins k Z c δ) : FreeM (ArithQuery ℂ) (Finset (Fin (2 * k) → ℕ)) := by
  classical
  exact if Z = ∅ then
    pure {0}
  else if layerUseDirect c δ then
    cardColorCoding k Z t c δ coins.1
  else
    let h := coins.2.1
    let hs := coins.2.2
    let γ := layerGamma c δ
    let leaves : ℕ → FreeM (ArithQuery ℂ) (Finset (Fin (2 * k) → ℕ)) := fun j ↦
      if hj : j < layerM c δ then
        cardColorCoding k (bucket Z h ⟨j, hj⟩) t γ (δ / (c : ℝ)) (hs ⟨j, hj⟩)
      else
        pure {0}
    do
      let S ← combineTreeCard k t c γ leaves (layerHeight c δ) 0
      pure (S ∩ box (packPair (fun _ : Fin k ↦ t) (fun _ : Fin k ↦ c)))

/-- Output distribution of repaired `cardColorCodingLayer`. -/
noncomputable def cardColorCodingLayerLaw (k : ℕ) (Z : Finset ℕ) (t c : ℕ) (δ : ℝ) :
    PMF (Finset (Fin (2 * k) → ℕ)) :=
  (layerCoinsPMF k Z c δ).map fun coins ↦ (cardColorCodingLayer k Z t c δ coins).eval honest

/-- Soundness of `combineTreeCard`. -/
private theorem combineTreeCard_sound (k t c γ : ℕ) (Z : Finset ℕ) {m : ℕ} (h : Z → Fin m)
    (leaves : ℕ → FreeM (ArithQuery ℂ) (Finset (Fin (2 * k) → ℕ)))
    (hleaves : ∀ j (hj : j < m), ∀ v ∈ (leaves j).eval honest,
      HasKSubsetSumCard k (bucket Z h ⟨j, hj⟩) (unpackFst v) (unpackSnd v)) :
    ∀ (d offset : ℕ), offset + 2 ^ d ≤ m →
      ∀ v ∈ (combineTreeCard k t c γ leaves d offset).eval honest,
        HasKSubsetSumCard k (bucketRange Z h d offset) (unpackFst v) (unpackSnd v)
  | 0, offset, hle, v, hv => by
    have hoff : offset < m := by omega
    have hK := hleaves offset hoff v hv
    rwa [bucketRange_zero Z h hoff]
  | d + 1, offset, hle, v, hv => by
    simp only [combineTreeCard, FreeM.eval_bind, eval_mdFftSumset, mem_cappedSumset,
      mem_sumset] at hv
    obtain ⟨⟨x, hx, y, hy, rfl⟩, _⟩ := hv
    obtain ⟨hleL, hleR⟩ := tree_split_bounds hle
    have hK₁ : HasKSubsetSumCard k (bucketRange Z h d offset) (unpackFst x) (unpackSnd x) := by
      rcases mem_insert.mp hx with rfl | hx'
      · simpa only [unpackFst_zero, unpackSnd_zero] using hasKSubsetSumCard_zero k _
      · exact combineTreeCard_sound k t c γ Z h leaves hleaves d offset hleL x hx'
    have hK₂ : HasKSubsetSumCard k (bucketRange Z h d (offset + 2 ^ d))
        (unpackFst y) (unpackSnd y) := by
      rcases mem_insert.mp hy with rfl | hy'
      · simpa only [unpackFst_zero, unpackSnd_zero] using hasKSubsetSumCard_zero k _
      · exact combineTreeCard_sound k t c γ Z h leaves hleaves d (offset + 2 ^ d) hleR y hy'
    obtain ⟨hunion, hdisj⟩ := bucketRange_succ Z h d offset
    rw [hunion, unpackFst_add, unpackSnd_add]
    exact hK₁.of_disjoint_union hdisj hK₂

/-- Completeness of `combineTreeCard`: whenever every leaf captures the bucket slice of `Y`
and `|Y i ∩ bucket Z h j| ≤ γ` for all `i, j`, the tree captures the full range. -/
private theorem combineTreeCard_complete {k t c γ : ℕ} (Z : Finset ℕ) {m : ℕ} (h : Z → Fin m)
    (leaves : ℕ → FreeM (ArithQuery ℂ) (Finset (Fin (2 * k) → ℕ)))
    (Y : Fin k → Finset ℕ) (hsum : ∀ i, (Y i).sum id ≤ t) (hcardY : ∀ i, (Y i).card ≤ c)
    (hleaves : ∀ j (hj : j < m),
      packPair (fun i ↦ (Y i ∩ bucket Z h ⟨j, hj⟩).sum id)
        (fun i ↦ (Y i ∩ bucket Z h ⟨j, hj⟩).card) ∈ (leaves j).eval honest)
    (hcard : ∀ (j : Fin m) (i : Fin k), (Y i ∩ bucket Z h j).card ≤ γ) :
    ∀ (d offset : ℕ), offset + 2 ^ d ≤ m →
      packPair (fun i ↦ (Y i ∩ bucketRange Z h d offset).sum id)
        (fun i ↦ (Y i ∩ bucketRange Z h d offset).card) ∈
        (combineTreeCard k t c γ leaves d offset).eval honest ∧
      ∀ i, (Y i ∩ bucketRange Z h d offset).card ≤ 2 ^ d * γ
  | 0, offset, hle => by
    have hoff : offset < m := by omega
    rw [bucketRange_zero Z h hoff, pow_zero, one_mul]
    exact ⟨hleaves offset hoff, fun i ↦ hcard ⟨offset, hoff⟩ i⟩
  | d + 1, offset, hle => by
    obtain ⟨hleL, hleR⟩ := tree_split_bounds hle
    obtain ⟨hL_mem, hL_card⟩ :=
      combineTreeCard_complete Z h leaves Y hsum hcardY hleaves hcard d offset hleL
    obtain ⟨hR_mem, hR_card⟩ :=
      combineTreeCard_complete Z h leaves Y hsum hcardY hleaves hcard d (offset + 2 ^ d) hleR
    obtain ⟨hunion, hdisj⟩ := bucketRange_succ Z h d offset
    have hadd_s : (fun i ↦ (Y i ∩ bucketRange Z h (d + 1) offset).sum id) =
        (fun i ↦ (Y i ∩ bucketRange Z h d offset).sum id) +
        (fun i ↦ (Y i ∩ bucketRange Z h d (offset + 2 ^ d)).sum id) := by
      ext i
      rw [hunion, inter_union_distrib_left, Pi.add_apply]
      exact sum_union (hdisj.mono inter_subset_right inter_subset_right)
    have hadd_c : (fun i ↦ (Y i ∩ bucketRange Z h (d + 1) offset).card) =
        (fun i ↦ (Y i ∩ bucketRange Z h d offset).card) +
        (fun i ↦ (Y i ∩ bucketRange Z h d (offset + 2 ^ d)).card) := by
      ext i
      rw [hunion, inter_union_distrib_left, Pi.add_apply]
      exact card_union_of_disjoint (hdisj.mono inter_subset_right inter_subset_right)
    have hcard_tot : ∀ i, (Y i ∩ bucketRange Z h (d + 1) offset).card ≤ 2 ^ (d + 1) * γ := by
      intro i
      rw [hunion, inter_union_distrib_left,
        card_union_of_disjoint (hdisj.mono inter_subset_right inter_subset_right)]
      have := hL_card i; have := hR_card i
      rw [show 2 ^ (d + 1) = 2 ^ d + 2 ^ d by ring, add_mul]; omega
    refine ⟨?_, hcard_tot⟩
    simp only [combineTreeCard, FreeM.eval_bind, eval_mdFftSumset, mem_cappedSumset]
    refine ⟨?_, ?_⟩
    · rw [hadd_s, hadd_c, ← packPair_add]
      exact add_mem_sumset hL_mem hR_mem
    · rw [packPair_le_iff]
      exact ⟨fun i ↦ (Finset.sum_le_sum_of_subset inter_subset_left).trans (hsum i),
        fun i ↦ le_min ((Finset.card_le_card inter_subset_left).trans (hcardY i)) (hcard_tot i)⟩

/-- Query count bound for `combineTreeCard`. -/
private theorem countQueries_combineTreeCard_le {k : ℕ} (hk : 1 ≤ k) (t c γ : ℕ)
    (leaves : ℕ → FreeM (ArithQuery ℂ) (Finset (Fin (2 * k) → ℕ))) :
    ∀ d offset : ℕ,
      (combineTreeCard k t c γ leaves d offset).countQueries honest ≤
        (∑ j ∈ Finset.range (2 ^ d), (leaves (offset + j)).countQueries honest) +
        ∑ r ∈ Finset.range d, 2 ^ (d - 1 - r) *
          (9 * k * 4 ^ (2 * k) * (t + 1) ^ k * (min c (2 ^ (r + 1) * γ) + 1) ^ k *
            (Nat.log 2 (t + 1) + Nat.log 2 (min c (2 ^ (r + 1) * γ) + 1) + 4))
  | 0, offset => by
    simp only [combineTreeCard, pow_zero, Finset.range_one, Finset.sum_singleton, add_zero,
      Finset.range_zero, Finset.sum_empty, le_refl]
  | d + 1, offset => by
    simp only [combineTreeCard, FreeM.countQueries_bind]
    have ihL := countQueries_combineTreeCard_le hk t c γ leaves d offset
    have ihR := countQueries_combineTreeCard_le hk t c γ leaves d (offset + 2 ^ d)
    have hfft := countQueries_mdFftSumset_pair_le hk t (min c (2 ^ (d + 1) * γ))
      ((combineTreeCard k t c γ leaves d offset).eval honest)
      ((combineTreeCard k t c γ leaves d (offset + 2 ^ d)).eval honest)
    have hleaf_split : ∑ j ∈ Finset.range (2 ^ (d + 1)), (leaves (offset + j)).countQueries honest =
        (∑ j ∈ Finset.range (2 ^ d), (leaves (offset + j)).countQueries honest) +
        ∑ j ∈ Finset.range (2 ^ d), (leaves (offset + 2 ^ d + j)).countQueries honest := by
      rw [show 2 ^ (d + 1) = 2 ^ d + 2 ^ d by ring, Finset.sum_range_add]
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by rw [add_assoc]
    have htree_split :
        ∑ r ∈ Finset.range (d + 1), 2 ^ (d + 1 - 1 - r) *
          (9 * k * 4 ^ (2 * k) * (t + 1) ^ k * (min c (2 ^ (r + 1) * γ) + 1) ^ k *
            (Nat.log 2 (t + 1) + Nat.log 2 (min c (2 ^ (r + 1) * γ) + 1) + 4)) =
        2 * (∑ r ∈ Finset.range d, 2 ^ (d - 1 - r) *
          (9 * k * 4 ^ (2 * k) * (t + 1) ^ k * (min c (2 ^ (r + 1) * γ) + 1) ^ k *
            (Nat.log 2 (t + 1) + Nat.log 2 (min c (2 ^ (r + 1) * γ) + 1) + 4))) +
        9 * k * 4 ^ (2 * k) * (t + 1) ^ k * (min c (2 ^ (d + 1) * γ) + 1) ^ k *
          (Nat.log 2 (t + 1) + Nat.log 2 (min c (2 ^ (d + 1) * γ) + 1) + 4) := by
      rw [Finset.sum_range_succ, Finset.mul_sum]
      simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
      congr 1
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_range] at hr
      have hexp : d - r = (d - 1 - r) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    omega

/-- One-sided soundness of repaired `cardColorCodingLayer`. -/
theorem cardColorCodingLayer_sound (k : ℕ) (Z : Finset ℕ) (t c : ℕ) (δ : ℝ)
    (coins : LayerCoins k Z c δ) {v : Fin (2 * k) → ℕ}
    (hv : v ∈ (cardColorCodingLayer k Z t c δ coins).eval honest) :
    HasKSubsetSumCard k Z (unpackFst v) (unpackSnd v) ∧
    (∀ i, unpackFst v i ≤ t) ∧ (∀ i, unpackSnd v i ≤ c) := by
  classical
  rw [cardColorCodingLayer] at hv
  split_ifs at hv with hZ hdir
  · simp only [FreeM.eval_pure, mem_singleton] at hv
    subst hv
    exact ⟨by simpa only [unpackFst_zero, unpackSnd_zero] using hasKSubsetSumCard_zero k Z,
      fun _ ↦ Nat.zero_le t, fun _ ↦ Nat.zero_le c⟩
  · exact cardColorCoding_sound k Z t c δ coins.1 hv
  · simp only [FreeM.eval_bind, FreeM.eval_pure, mem_inter, mem_box] at hv
    obtain ⟨hv_tree, hv_le⟩ := hv
    have hleaves : ∀ j (hj : j < layerM c δ), ∀ u ∈ (if hj' : j < layerM c δ then
          cardColorCoding k (bucket Z coins.2.1 ⟨j, hj'⟩) t (layerGamma c δ) (δ / (c : ℝ))
            (coins.2.2 ⟨j, hj'⟩) else pure {0}).eval honest,
        HasKSubsetSumCard k (bucket Z coins.2.1 ⟨j, hj⟩) (unpackFst u) (unpackSnd u) := by
      intro j hj u hu
      simp only [hj, ↓reduceDIte] at hu
      exact (cardColorCoding_sound k _ _ _ _ _ hu).1
    have hK := combineTreeCard_sound k t c (layerGamma c δ) Z coins.2.1 _ hleaves
      (layerHeight c δ) 0 (by simp only [zero_add, layerM_eq, le_refl]) v hv_tree
    have hsub : bucketRange Z coins.2.1 (layerHeight c δ) 0 ⊆ Z :=
      bucketRange_subset Z coins.2.1 (layerHeight c δ) 0
    have hle_pack : ∀ i, packPair (unpackFst v) (unpackSnd v) i ≤
        packPair (fun _ : Fin k ↦ t) (fun _ : Fin k ↦ c) i := fun i ↦ by
      rw [packPair_unpack]; exact hv_le i
    have hle' := packPair_le_iff.mp hle_pack
    exact ⟨hK.mono hsub, hle'.1, hle'.2⟩

/-- Success probability of repaired `cardColorCodingLayer` (`≥ 1 - δ`). -/
theorem cardColorCodingLayer_prob_ge {k : ℕ} (hk : 1 ≤ k) {Z : Finset ℕ} {t c : ℕ} {δ : ℝ}
    (hc : 1 ≤ c) (hδ : 0 < δ) (hδle : δ ≤ 1 / (2 : ℝ) ^ (k + 1))
    {Y : Fin k → Finset ℕ} (hsub : ∀ i, Y i ⊆ Z)
    (hdisj : Pairwise (fun i j ↦ Disjoint (Y i) (Y j)))
    (hsum : ∀ i, (Y i).sum id ≤ t) (hcard : ∀ i, (Y i).card ≤ c) :
    1 - δ ≤ ((cardColorCodingLayerLaw k Z t c δ).toOuterMeasure
      {S : Finset (Fin (2 * k) → ℕ) |
        packPair (fun i ↦ (Y i).sum id) (fun i ↦ (Y i).card) ∈ S}).toReal := by
  classical
  by_cases hZ : Z = ∅
  · have hYempty : ∀ i, Y i = ∅ := fun i ↦ Finset.subset_empty.mp (hZ ▸ hsub i)
    have hv0 : packPair (fun i ↦ (Y i).sum id) (fun i ↦ (Y i).card) = 0 := by
      have hs : (fun i ↦ (Y i).sum id) = 0 := by ext i; rw [hYempty i]; simp
      have hcd : (fun i ↦ (Y i).card) = 0 := by ext i; rw [hYempty i]; simp
      rw [hs, hcd, packPair_zero]
    have hlaw : cardColorCodingLayerLaw k Z t c δ = PMF.pure {0} := by
      simp only [cardColorCodingLayerLaw, cardColorCodingLayer, hZ, ↓reduceIte, FreeM.eval_pure]
      exact pmf_map_const _ _
    rw [hlaw, hv0]
    have hmem : ({0} : Finset (Fin (2 * k) → ℕ)) ∈
        {S : Finset (Fin (2 * k) → ℕ) | (0 : Fin (2 * k) → ℕ) ∈ S} := mem_singleton_self 0
    simp only [PMF.toOuterMeasure_pure_apply, hmem, ↓reduceIte, ENNReal.toReal_one]
    linarith
  · by_cases hdir : layerUseDirect c δ
    · have hlaw : cardColorCodingLayerLaw k Z t c δ = cardColorCodingLaw k Z t c δ := by
        rw [cardColorCodingLayerLaw, cardColorCodingLaw_eq, ← layerCoinsPMF_map_fst k Z c δ,
          PMF.map_comp]
        simp only [cardColorCodingLayer, hZ, hdir, ↓reduceIte]
        rfl
      rw [hlaw]
      exact cardColorCoding_prob_ge Z t c hδ hsub hdisj hsum hcard
    · obtain ⟨_, hL4, _, hm_ge, _, hm_half, hγ_ge, _⟩ :=
        layer_split_params hk hc hδ hδle hdir
      set L : ℝ := Real.log ((c : ℝ) / δ) / Real.log 2
      set m : ℕ := layerM c δ
      set γ : ℕ := layerGamma c δ
      set target : Fin (2 * k) → ℕ := packPair (fun i ↦ (Y i).sum id) (fun i ↦ (Y i).card)
      have hfail_le : ((cardColorCodingLayerLaw k Z t c δ).toOuterMeasure
          {S : Finset (Fin (2 * k) → ℕ) | target ∈ S}ᶜ).toReal ≤ δ := by
        have hlaw : cardColorCodingLayerLaw k Z t c δ =
            (layerSplitCoinsPMF k Z c δ).map (fun sc ↦
              ((combineTreeCard k t c γ (fun j ↦ if hj : j < m then
                cardColorCoding k (bucket Z sc.1 ⟨j, hj⟩) t γ (δ / (c : ℝ)) (sc.2 ⟨j, hj⟩)
                else pure {0}) (layerHeight c δ) 0).eval honest) ∩
              box (packPair (fun _ : Fin k ↦ t) (fun _ : Fin k ↦ c))) := by
          simp only [cardColorCodingLayerLaw, cardColorCodingLayer, hZ, hdir, ↓reduceIte,
            FreeM.eval_bind, FreeM.eval_pure]
          rw [← layerCoinsPMF_map_snd k Z c δ, PMF.map_comp]
          rfl
        rw [hlaw, PMF.toOuterMeasure_map_apply, layerSplitCoinsPMF_eq]
        let pre : Set (Z → Fin m) :=
          {h | ∀ (j : Fin m) (i : Fin k), (Y i ∩ bucket Z h j).card ≤ γ}
        let failure : Set (LayerSplitCoins k Z c δ) :=
          (fun sc ↦ ((combineTreeCard k t c γ (fun j ↦ if hj : j < m then
              cardColorCoding k (bucket Z sc.1 ⟨j, hj⟩) t γ (δ / (c : ℝ)) (sc.2 ⟨j, hj⟩)
              else pure {0}) (layerHeight c δ) 0).eval honest) ∩
            box (packPair (fun _ : Fin k ↦ t) (fun _ : Fin k ↦ c))) ⁻¹'
            {S : Finset (Fin (2 * k) → ℕ) | target ∈ S}ᶜ
        have hstage1 : ((uniformHashPMF Z m).toOuterMeasure preᶜ).toReal ≤ δ / 2 := by
          have hcov : preᶜ ⊆ ⋃ p ∈ (Finset.univ : Finset (Fin m × Fin k)),
              {h : Z → Fin m | 6 * L ≤ ((Y p.2 ∩ bucket Z h p.1).card : ℝ)} := by
            intro h hh
            simp only [pre, Set.mem_compl_iff, Set.mem_ofPred_eq] at hh
            push Not at hh
            obtain ⟨j, i, hgt⟩ := hh
            simp only [Set.mem_iUnion, mem_univ, Set.mem_ofPred_eq]
            refine ⟨(j, i), trivial, hγ_ge.trans (show (γ : ℝ) ≤ ((Y i ∩ bucket Z h j).card : ℝ) by
              exact_mod_cast hgt.le)⟩
          have hmono := ENNReal.toReal_mono (toOuterMeasure_ne_top (uniformHashPMF Z m) _)
            (MeasureTheory.measure_mono hcov)
          refine hmono.trans ((toOuterMeasure_biUnion_toReal_le _ _ _).trans ?_)
          have hterm : ∀ p : Fin m × Fin k,
              ((uniformHashPMF Z m).toOuterMeasure
                {h : Z → Fin m | 6 * L ≤ ((Y p.2 ∩ bucket Z h p.1).card : ℝ)}).toReal ≤
              ((c : ℝ) / δ)⁻¹ ^ 5 := by
            intro ⟨j, i⟩
            have hmean : ((Y i).card : ℝ) / (m : ℝ) ≤ L := by
              have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast NeZero.pos m
              have hLpos : 0 < L := by linarith
              calc ((Y i).card : ℝ) / (m : ℝ)
                  ≤ (c : ℝ) / (m : ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast hcard i)
                    hm_pos.le
                _ ≤ (c : ℝ) / ((c : ℝ) / L) :=
                    div_le_div_of_nonneg_left (Nat.cast_nonneg c) (div_pos (by exact_mod_cast hc)
                      hLpos) hm_ge
                _ = L := by field_simp
            have hR1 : 1 ≤ (c : ℝ) / δ := by
              rw [one_le_div hδ]
              have hδ1 : δ ≤ 1 := hδle.trans (div_le_self zero_le_one (one_le_pow₀ (by norm_num)))
              have : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
              linarith
            exact (prob_bucket_card_ge_le Z (hsub i) j hmean).trans
              (exp_neg_25_div_7_le_inv_pow_five hR1)
          have hsum_le : ∑ p ∈ (Finset.univ : Finset (Fin m × Fin k)),
              ((uniformHashPMF Z m).toOuterMeasure
                {h : Z → Fin m | 6 * L ≤ ((Y p.2 ∩ bucket Z h p.1).card : ℝ)}).toReal ≤
              (m : ℝ) * (k : ℝ) * (δ / (c : ℝ)) ^ 5 := by
            calc _ ≤ ∑ _p ∈ (Finset.univ : Finset (Fin m × Fin k)), ((c : ℝ) / δ)⁻¹ ^ 5 :=
                  Finset.sum_le_sum fun p _ ↦ hterm p
              _ = ((m : ℝ) * (k : ℝ)) * (δ / (c : ℝ)) ^ 5 := by
                  simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
                    nsmul_eq_mul, Nat.cast_mul, inv_div]
          refine hsum_le.trans ?_
          have hkd : (k : ℝ) * (δ / (c : ℝ)) ^ 4 ≤ 1 := by
            have hkl2 : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self.le
            have hdc : δ / (c : ℝ) ≤ 1 / (2 : ℝ) ^ k := by
              have hc1R : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
              calc δ / (c : ℝ) ≤ δ / 1 := div_le_div_of_nonneg_left hδ.le zero_lt_one hc1R
                _ = δ := div_one δ
                _ ≤ 1 / (2 : ℝ) ^ (k + 1) := hδle
                _ ≤ 1 / (2 : ℝ) ^ k :=
                    one_div_le_one_div_of_le (by positivity)
                      (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k))
            calc (k : ℝ) * (δ / (c : ℝ)) ^ 4
                ≤ (2 : ℝ) ^ k * (1 / (2 : ℝ) ^ k) ^ 4 := by gcongr
              _ = 1 / ((2 : ℝ) ^ k) ^ 3 := by rw [one_div, inv_pow]; field_simp
              _ ≤ 1 := div_le_self zero_le_one (one_le_pow₀ (one_le_pow₀ (by norm_num)))
          calc (m : ℝ) * (k : ℝ) * (δ / (c : ℝ)) ^ 5
              ≤ ((c : ℝ) / 2) * (k : ℝ) * (δ / (c : ℝ)) ^ 5 := by gcongr
            _ = ((k : ℝ) * (δ / (c : ℝ)) ^ 4) * (δ / 2) := by
                have hcne : (c : ℝ) ≠ 0 := by positivity
                field_simp
            _ ≤ 1 * (δ / 2) := mul_le_mul_of_nonneg_right hkd (by positivity)
            _ = δ / 2 := one_mul _
        have hstage2 : ∀ h ∈ (uniformHashPMF Z m).support, h ∈ pre →
            (((Cslib.Probability.PMF.pi fun j : Fin m ↦
                repeatedHashPMF (bucket Z h j) (colorCodingBuckets k γ)
                  (colorCodingReps (δ / (c : ℝ)))).map fun hs ↦
                    (⟨h, hs⟩ : LayerSplitCoins k Z c δ)).toOuterMeasure
                failure).toReal ≤ δ / 2 := by
          intro h _ hpre
          rw [PMF.toOuterMeasure_map_apply]
          let bad : ∀ j : Fin m, Set (Fin (colorCodingReps (δ / (c : ℝ))) → bucket Z h j →
              Fin (colorCodingBuckets k γ)) := fun j ↦
            {hs_j | packPair (fun i ↦ (Y i ∩ bucket Z h j).sum id)
                (fun i ↦ (Y i ∩ bucket Z h j).card) ∉
              (cardColorCoding k (bucket Z h j) t γ (δ / (c : ℝ)) hs_j).eval honest}
          have hcov2 : (fun hs ↦ (⟨h, hs⟩ : LayerSplitCoins k Z c δ)) ⁻¹' failure ⊆
              {hs | ∃ j : Fin m, hs j ∈ bad j} := by
            intro hs hfail_hs
            by_contra hnot_bad
            simp only [Set.mem_ofPred_eq, not_exists] at hnot_bad
            have hgood_leaves : ∀ j (hj : j < m),
                packPair (fun i ↦ (Y i ∩ bucket Z h ⟨j, hj⟩).sum id)
                  (fun i ↦ (Y i ∩ bucket Z h ⟨j, hj⟩).card) ∈
                  (if hj' : j < m then
                    cardColorCoding k (bucket Z h ⟨j, hj'⟩) t γ (δ / (c : ℝ)) (hs ⟨j, hj'⟩)
                    else pure {0}).eval honest := by
              intro j hj
              simp only [hj, ↓reduceDIte]
              have hnb := hnot_bad ⟨j, hj⟩
              change ¬ (packPair (fun i ↦ (Y i ∩ bucket Z h ⟨j, hj⟩).sum id)
                  (fun i ↦ (Y i ∩ bucket Z h ⟨j, hj⟩).card) ∉
                (cardColorCoding k (bucket Z h ⟨j, hj⟩) t γ (δ / (c : ℝ))
                  (hs ⟨j, hj⟩)).eval honest) at hnb
              exact not_not.mp hnb
            have htree := (combineTreeCard_complete Z h _ Y hsum hcard hgood_leaves hpre
              (layerHeight c δ) 0 (by simp only [zero_add, m, layerM_eq, le_refl])).1
            have hbiU : bucketRange Z h (layerHeight c δ) 0 = Z :=
              bucketRange_full Z h (le_of_eq (layerM_eq c δ))
            rw [hbiU] at htree
            have hinter_s : (fun i ↦ (Y i ∩ Z).sum id) = fun i ↦ (Y i).sum id := by
              ext i; rw [inter_eq_left.mpr (hsub i)]
            have hinter_c : (fun i ↦ (Y i ∩ Z).card) = fun i ↦ (Y i).card := by
              ext i; rw [inter_eq_left.mpr (hsub i)]
            rw [hinter_s, hinter_c] at htree
            have hin_box : target ∈ box (packPair (fun _ : Fin k ↦ t) (fun _ : Fin k ↦ c)) := by
              rw [mem_box, packPair_le_iff]; exact ⟨hsum, hcard⟩
            exact hfail_hs (mem_inter.mpr ⟨htree, hin_box⟩)
          have hmono2 := ENNReal.toReal_mono (toOuterMeasure_ne_top
              (Cslib.Probability.PMF.pi fun j : Fin m ↦
                repeatedHashPMF (bucket Z h j) (colorCodingBuckets k γ)
                  (colorCodingReps (δ / (c : ℝ)))) _)
            (MeasureTheory.measure_mono hcov2)
          refine hmono2.trans ((prob_pi_exists_le_sum _ bad).trans ?_)
          have hper_j : ∀ j : Fin m,
              ((repeatedHashPMF (bucket Z h j) (colorCodingBuckets k γ)
                (colorCodingReps (δ / (c : ℝ)))).toOuterMeasure (bad j)).toReal ≤ δ / (c : ℝ) := by
            intro j
            have hcposR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
            have hsucc := cardColorCoding_prob_ge (bucket Z h j) t γ
              (div_pos hδ hcposR)
              (fun _ ↦ inter_subset_right)
              (fun i₁ i₂ hne ↦ (hdisj hne).mono inter_subset_left inter_subset_left)
              (fun i ↦ (Finset.sum_le_sum_of_subset inter_subset_left).trans (hsum i))
              (hpre j)
            have hcompl := toOuterMeasure_toReal_add_compl
              (cardColorCodingLaw k (bucket Z h j) t γ (δ / (c : ℝ)))
              {S | packPair (fun i ↦ (Y i ∩ bucket Z h j).sum id)
                (fun i ↦ (Y i ∩ bucket Z h j).card) ∈ S}
            have hmap_bad : (cardColorCodingLaw k (bucket Z h j) t γ (δ / (c : ℝ))).toOuterMeasure
                  {S | packPair (fun i ↦ (Y i ∩ bucket Z h j).sum id)
                    (fun i ↦ (Y i ∩ bucket Z h j).card) ∈ S}ᶜ =
                (repeatedHashPMF (bucket Z h j) (colorCodingBuckets k γ)
                  (colorCodingReps (δ / (c : ℝ)))).toOuterMeasure (bad j) := by
              rw [cardColorCodingLaw_eq, PMF.toOuterMeasure_map_apply]; rfl
            rw [hmap_bad] at hcompl
            linarith
          calc ∑ j : Fin m, ((repeatedHashPMF (bucket Z h j) (colorCodingBuckets k γ)
                  (colorCodingReps (δ / (c : ℝ)))).toOuterMeasure (bad j)).toReal
              ≤ ∑ _j : Fin m, (δ / (c : ℝ)) := Finset.sum_le_sum fun j _ ↦ hper_j j
            _ = (m : ℝ) * (δ / (c : ℝ)) := by
                simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
            _ ≤ ((c : ℝ) / 2) * (δ / (c : ℝ)) := by gcongr
            _ = δ / 2 := by
                have hcne : (c : ℝ) ≠ 0 := by positivity
                field_simp
        have hbind := toOuterMeasure_bind_failure_toReal_le (uniformHashPMF Z m) _ pre failure
          (by positivity : 0 ≤ δ / 2) hstage2
        linarith
      have hcompl := toOuterMeasure_toReal_add_compl (cardColorCodingLayerLaw k Z t c δ)
        {S : Finset (Fin (2 * k) → ℕ) | target ∈ S}
      linarith

/-- Binary-tree query bound helper for `theorem_randomized_kss_card` (factored to avoid `set`
unfolding overhead). -/
private theorem card_tree_sum_bound {k t c γ d : ℕ} {δ : ℝ} (hk : 1 ≤ k) (ht : 1 ≤ t) (hc : 1 ≤ c)
    (hγ1 : 1 ≤ γ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hL4 : 4 ≤ Real.log ((c : ℝ) / δ) / Real.log 2)
    (hm_le : ((2 ^ d : ℕ) : ℝ) ≤ 2 * (c : ℝ) / (Real.log ((c : ℝ) / δ) / Real.log 2))
    (hγ_le : (γ : ℝ) ≤ 7 * (Real.log ((c : ℝ) / δ) / Real.log 2)) :
    ∑ r ∈ Finset.range d, (2 : ℝ) ^ (d - 1 - r) *
        (9 * (k : ℝ) * 4 ^ (2 * k) * ((t : ℝ) + 1) ^ k *
          ((min c (2 ^ (r + 1) * γ) : ℕ) + 1 : ℝ) ^ k *
          ((Nat.log 2 (t + 1) : ℝ) +
            (Nat.log 2 (min c (2 ^ (r + 1) * γ) + 1) : ℝ) + 4)) ≤
      (9 * (k : ℝ) * 4 ^ (2 * k) * 2 ^ k * 2 ^ k * (4 / Real.log 2 + 12) *
        (14 * (1 / Real.log 2) + 2 * 14 ^ k)) *
      ((t : ℝ) ^ k * (Real.log ((t * c : ℕ) : ℝ) + 1) *
        ((c : ℝ) ^ k + (c : ℝ) * (Real.log ((c : ℝ) / δ) + 1) ^ (k + 2))) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hinv_log2 : 0 < 1 / Real.log 2 := div_pos zero_lt_one hlog2
  have hlogtc0 : 0 ≤ Real.log ((t * c : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.mul_pos ht hc)
  have hlogcd0 : 0 ≤ Real.log ((c : ℝ) / δ) := by
    refine Real.log_nonneg ((one_le_div hδ).mpr ?_)
    have : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    linarith
  let L : ℝ := Real.log ((c : ℝ) / δ) / Real.log 2
  have hLpos : 0 < L := by linarith
  have hL_le_log : L ≤ (1 / Real.log 2) * (Real.log ((c : ℝ) / δ) + 1) := by
    simp only [L]
    rw [div_eq_mul_inv, ← one_div, mul_comm]
    have : 0 ≤ 1 / Real.log 2 := hinv_log2.le
    nlinarith
  let KlogPair : ℝ := 4 / Real.log 2 + 12
  have htp1 : ((t : ℝ) + 1) ^ k ≤ 2 ^ k * (t : ℝ) ^ k := by
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) k
  have hlog_pair : ∀ r, (Nat.log 2 (t + 1) : ℝ) +
        (Nat.log 2 (min c (2 ^ (r + 1) * γ) + 1) : ℝ) + 4 ≤
      KlogPair * (Real.log ((t * c : ℕ) : ℝ) + 1) := by
    intro r
    have h1 := natLog_succ_add_two_le ht
    have h2 := natLog_succ_add_two_le hc
    have hmono : (Nat.log 2 (min c (2 ^ (r + 1) * γ) + 1) : ℝ) ≤
        (Nat.log 2 (c + 1) : ℝ) := by
      exact_mod_cast Nat.log_mono_right (Nat.add_le_add_right (Nat.min_le_left _ _) 1)
    have h3 : Real.log (t : ℝ) ≤ Real.log ((t * c : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast ht) (by exact_mod_cast Nat.le_mul_of_pos_right t hc)
    have h4 : Real.log (c : ℝ) ≤ Real.log ((t * c : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast hc) (by exact_mod_cast Nat.le_mul_of_pos_left c ht)
    have hposK : 0 ≤ 2 / Real.log 2 + 6 := by positivity
    have hK : 2 * (2 / Real.log 2 + 6) = KlogPair := by simp only [KlogPair]; ring
    have h1' : (Nat.log 2 (t + 1) : ℝ) + 2 ≤
        (2 / Real.log 2 + 6) * (Real.log ((t * c : ℕ) : ℝ) + 1) :=
      h1.trans (mul_le_mul_of_nonneg_left (by linarith) hposK)
    have h2' : (Nat.log 2 (c + 1) : ℝ) + 2 ≤
        (2 / Real.log 2 + 6) * (Real.log ((t * c : ℕ) : ℝ) + 1) :=
      h2.trans (mul_le_mul_of_nonneg_left (by linarith) hposK)
    rw [← hK]; linarith
  have hterm_r : ∀ r ∈ Finset.range d,
      (2 : ℝ) ^ (d - 1 - r) *
        (9 * (k : ℝ) * 4 ^ (2 * k) * ((t : ℝ) + 1) ^ k *
          ((min c (2 ^ (r + 1) * γ) : ℕ) + 1 : ℝ) ^ k *
          ((Nat.log 2 (t + 1) : ℝ) +
            (Nat.log 2 (min c (2 ^ (r + 1) * γ) + 1) : ℝ) + 4)) ≤
      (9 * (k : ℝ) * 4 ^ (2 * k) * 2 ^ k * 2 ^ k * KlogPair * (t : ℝ) ^ k *
        (Real.log ((t * c : ℕ) : ℝ) + 1)) *
        ((2 : ℝ) ^ d * (γ : ℝ) ^ k * ((2 : ℝ) ^ (k - 1)) ^ (r + 1)) := by
    intro r hr
    have hrd : r < d := Finset.mem_range.mp hr
    have hmin1 : 1 ≤ min c (2 ^ (r + 1) * γ) :=
      le_min hc (Nat.mul_pos (by positivity) hγ1)
    have hmin_pow : ((min c (2 ^ (r + 1) * γ) : ℕ) + 1 : ℝ) ^ k ≤
        2 ^ k * ((2 : ℝ) ^ (r + 1) * (γ : ℝ)) ^ k := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ k
      have hge1 : (1 : ℝ) ≤ ((min c (2 ^ (r + 1) * γ) : ℕ) : ℝ) := by
        simpa only [Nat.cast_one] using Nat.cast_le (α := ℝ).mpr hmin1
      have hle_rg : ((min c (2 ^ (r + 1) * γ) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (r + 1) * (γ : ℝ) := by
        simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
          Nat.cast_le (α := ℝ).mpr (Nat.min_le_right c (2 ^ (r + 1) * γ))
      linarith
    have h2split := two_pow_tree_split hk hrd
    calc _ ≤ (2 : ℝ) ^ (d - 1 - r) *
          (9 * (k : ℝ) * 4 ^ (2 * k) * (2 ^ k * (t : ℝ) ^ k) *
            (2 ^ k * ((2 : ℝ) ^ (r + 1) * (γ : ℝ)) ^ k) *
            (KlogPair * (Real.log ((t * c : ℕ) : ℝ) + 1))) := by
          have hlp := hlog_pair r
          gcongr
      _ = (9 * (k : ℝ) * 4 ^ (2 * k) * 2 ^ k * 2 ^ k * KlogPair * (t : ℝ) ^ k *
            (Real.log ((t * c : ℕ) : ℝ) + 1)) *
            (((2 : ℝ) ^ (d - 1 - r) * ((2 : ℝ) ^ (r + 1)) ^ k) * (γ : ℝ) ^ k) := by
          rw [mul_pow]; ring
      _ = (9 * (k : ℝ) * 4 ^ (2 * k) * 2 ^ k * 2 ^ k * KlogPair * (t : ℝ) ^ k *
            (Real.log ((t * c : ℕ) : ℝ) + 1)) *
            ((2 : ℝ) ^ d * (γ : ℝ) ^ k * ((2 : ℝ) ^ (k - 1)) ^ (r + 1)) := by
          rw [h2split]; ring
  have hsum_tree : (∑ r ∈ Finset.range d, (2 : ℝ) ^ (d - 1 - r) *
        (9 * (k : ℝ) * 4 ^ (2 * k) * ((t : ℝ) + 1) ^ k *
          ((min c (2 ^ (r + 1) * γ) : ℕ) + 1 : ℝ) ^ k *
          ((Nat.log 2 (t + 1) : ℝ) +
            (Nat.log 2 (min c (2 ^ (r + 1) * γ) + 1) : ℝ) + 4))) ≤
      (9 * (k : ℝ) * 4 ^ (2 * k) * 2 ^ k * 2 ^ k * KlogPair * (t : ℝ) ^ k *
        (Real.log ((t * c : ℕ) : ℝ) + 1)) *
        ((2 : ℝ) ^ d * (γ : ℝ) ^ k *
          ∑ r ∈ Finset.range d, ((2 : ℝ) ^ (k - 1)) ^ (r + 1)) := by
    calc _ ≤ ∑ r ∈ Finset.range d, _ := Finset.sum_le_sum hterm_r
      _ = _ := by rw [← Finset.mul_sum, ← Finset.mul_sum]
  refine hsum_tree.trans ?_
  have h2d_le : (2 : ℝ) ^ d ≤ 2 * (c : ℝ) / L := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hm_le
  have hmγ : (2 : ℝ) ^ d * (γ : ℝ) ≤ 14 * (c : ℝ) := by
    calc (2 : ℝ) ^ d * (γ : ℝ) ≤ (2 * (c : ℝ) / L) * (7 * L) := by gcongr
      _ = 14 * (c : ℝ) := by field_simp; ring
  have hgeom_bound : (2 : ℝ) ^ d * (γ : ℝ) ^ k *
        (∑ r ∈ Finset.range d, ((2 : ℝ) ^ (k - 1)) ^ (r + 1)) ≤
      (14 * (1 / Real.log 2) + 2 * 14 ^ k) *
        ((c : ℝ) ^ k + (c : ℝ) * (Real.log ((c : ℝ) / δ) + 1) ^ (k + 2)) := by
    rcases eq_or_lt_of_le hk with rfl | hk2
    · simp only [Nat.sub_self, pow_zero, one_pow, sum_const, card_range, nsmul_eq_mul,
        mul_one, pow_one]
      have hd_le_L : (d : ℝ) ≤ L := by
        have h2d_le_c : (2 : ℝ) ^ d ≤ (c : ℝ) := by
          have h2c : (2 : ℝ) * (c : ℝ) / L ≤ (c : ℝ) := by
            rw [div_le_iff₀ hLpos]; nlinarith [Nat.cast_nonneg (α := ℝ) c]
          exact h2d_le.trans h2c
        have hlog_d : (d : ℝ) * Real.log 2 ≤ Real.log (c : ℝ) := by
          have := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ d) h2d_le_c
          rwa [Real.log_pow] at this
        have hlogc_le : Real.log (c : ℝ) ≤ Real.log ((c : ℝ) / δ) :=
          Real.log_le_log (by exact_mod_cast hc)
            ((le_div_iff₀ hδ).mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) c]))
        simp only [L]; rw [le_div_iff₀ hlog2]; linarith
      have hL_le_cube : L ≤ (1 / Real.log 2) * (Real.log ((c : ℝ) / δ) + 1) ^ 3 := by
        have h1 : (1 : ℝ) ≤ Real.log ((c : ℝ) / δ) + 1 := by linarith
        have hcube : Real.log ((c : ℝ) / δ) + 1 ≤ (Real.log ((c : ℝ) / δ) + 1) ^ 3 := by
          calc Real.log ((c : ℝ) / δ) + 1 = (Real.log ((c : ℝ) / δ) + 1) ^ 1 := (pow_one _).symm
            _ ≤ (Real.log ((c : ℝ) / δ) + 1) ^ 3 := pow_le_pow_right₀ h1 (by omega)
        exact hL_le_log.trans (mul_le_mul_of_nonneg_left hcube hinv_log2.le)
      have h14 : (2 : ℝ) ^ d * (γ : ℝ) * (d : ℝ) ≤
          (14 * (1 / Real.log 2)) * ((c : ℝ) * (Real.log ((c : ℝ) / δ) + 1) ^ 3) := by
        calc (2 : ℝ) ^ d * (γ : ℝ) * (d : ℝ)
            ≤ (14 * (c : ℝ)) * ((1 / Real.log 2) * (Real.log ((c : ℝ) / δ) + 1) ^ 3) :=
              mul_le_mul hmγ (hd_le_L.trans hL_le_cube) (Nat.cast_nonneg d) (by positivity)
          _ = (14 * (1 / Real.log 2)) * ((c : ℝ) * (Real.log ((c : ℝ) / δ) + 1) ^ 3) := by ring
      have hnonneg1 : 0 ≤ (c : ℝ) * (Real.log ((c : ℝ) / δ) + 1) ^ 3 := by positivity
      have hnonneg2 : 0 ≤ (c : ℝ) := Nat.cast_nonneg c
      have hnonneg3 : 0 ≤ 14 * (1 / Real.log 2) := by positivity
      nlinarith
    · have hgeom := sum_geom_two_pow_le hk2 d
      have hm_pow : ((2 : ℝ) ^ (k - 1)) ^ d = ((2 : ℝ) ^ d) ^ (k - 1) := by
        rw [← pow_mul, ← pow_mul, mul_comm]
      have hmul_m : (2 : ℝ) ^ d * ((2 : ℝ) ^ d) ^ (k - 1) = ((2 : ℝ) ^ d) ^ k := by
        rw [← pow_succ']; congr 1; omega
      have hle2 : (2 : ℝ) ^ d * (γ : ℝ) ^ k *
          (∑ r ∈ Finset.range d, ((2 : ℝ) ^ (k - 1)) ^ (r + 1)) ≤
          2 * 14 ^ k * (c : ℝ) ^ k := by
        calc _ ≤ (2 : ℝ) ^ d * (γ : ℝ) ^ k * (2 * ((2 : ℝ) ^ d) ^ (k - 1)) := by
              rw [← hm_pow]; gcongr
          _ = 2 * ((2 : ℝ) ^ d * ((2 : ℝ) ^ d) ^ (k - 1) * (γ : ℝ) ^ k) := by ring
          _ = 2 * ((2 : ℝ) ^ d * (γ : ℝ)) ^ k := by rw [hmul_m, mul_pow]
          _ ≤ 2 * (14 * (c : ℝ)) ^ k := by gcongr
          _ = 2 * 14 ^ k * (c : ℝ) ^ k := by rw [mul_pow]; ring
      have hnonneg1 : 0 ≤ (c : ℝ) * (Real.log ((c : ℝ) / δ) + 1) ^ (k + 2) := by positivity
      have hnonneg2 : 0 ≤ (c : ℝ) ^ k := by positivity
      have hnonneg3 : 0 ≤ 14 * (1 / Real.log 2) := by positivity
      have hnonneg4 : 0 ≤ 2 * (14 : ℝ) ^ k := by positivity
      nlinarith
  have hKp0 : 0 ≤ KlogPair := by simp only [KlogPair]; positivity
  calc _ ≤ (9 * (k : ℝ) * 4 ^ (2 * k) * 2 ^ k * 2 ^ k * KlogPair * (t : ℝ) ^ k *
          (Real.log ((t * c : ℕ) : ℝ) + 1)) *
        ((14 * (1 / Real.log 2) + 2 * 14 ^ k) *
          ((c : ℝ) ^ k + (c : ℝ) * (Real.log ((c : ℝ) / δ) + 1) ^ (k + 2))) := by gcongr
    _ = (9 * (k : ℝ) * 4 ^ (2 * k) * 2 ^ k * 2 ^ k * (4 / Real.log 2 + 12) *
          (14 * (1 / Real.log 2) + 2 * 14 ^ k)) *
        ((t : ℝ) ^ k * (Real.log ((t * c : ℕ) : ℝ) + 1) *
          ((c : ℝ) ^ k + (c : ℝ) * (Real.log ((c : ℝ) / δ) + 1) ^ (k + 2))) := by
        simp only [KlogPair]; ring

/-- **Section 4.2 Theorem (`main.tex` L717–719, Repaired)**:
Given `Z ⊆ ℕ` of size `n`, targets `t_1, ..., t_k` (`≤ t`, `1 ≤ t`), cardinalities
`c_1, ..., c_k` (`≤ c`, `1 ≤ c`), and `δ ∈ (0, 1 / 2^(k+1)]`, repaired `cardColorCodingLayer`
is one-sided sound, captures `packPair targets cards` with probability `≥ 1 - δ` whenever
`HasKSubsetSumCard k Z targets cards` holds, and runs in
`Õ(n + t^k c^k)` arithmetic operations on every coin realization. -/
theorem theorem_randomized_kss_card {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Z : Finset ℕ) (targets cards : Fin k → ℕ) (t c : ℕ) (δ : ℝ),
      1 ≤ t → 1 ≤ c → (∀ i, targets i ≤ t) → (∀ i, cards i ≤ c) →
      0 < δ → δ ≤ 1 / (2 : ℝ) ^ (k + 1) →
        (∀ S ∈ (cardColorCodingLayerLaw k Z t c δ).support, ∀ v ∈ S,
          HasKSubsetSumCard k Z (unpackFst v) (unpackSnd v) ∧
            (∀ i, unpackFst v i ≤ t) ∧ (∀ i, unpackSnd v i ≤ c)) ∧
        (HasKSubsetSumCard k Z targets cards →
          1 - δ ≤ ((cardColorCodingLayerLaw k Z t c δ).toOuterMeasure
            {S | packPair targets cards ∈ S}).toReal) ∧
        (∀ coins, (Z.card : ℝ) + ((cardColorCodingLayer k Z t c δ coins).countQueries honest : ℝ) ≤
          C * ((Z.card : ℝ) + (t : ℝ) ^ k * (Real.log ((t * c : ℕ) : ℝ) + 1) *
            ((c : ℝ) ^ k + (c : ℝ) * (Real.log ((c : ℝ) / δ) + 1) ^ (k + 2)))) := by
  classical
  obtain ⟨Cccc, hCccc_pos, hCccc⟩ := lemma_cardColorCoding hk
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hinv_log2 : 0 < 1 / Real.log 2 := div_pos zero_lt_one hlog2
  set Klog7 : ℝ := Real.log 7 + 1
  set KlogPair : ℝ := 4 / Real.log 2 + 12
  set Cdir : ℝ := Cccc * (1 / Real.log 2) ^ (k + 1)
  set Cleaves : ℝ := Cccc * 2 * 7 ^ (k + 2) * 2 * (1 / Real.log 2) ^ (k + 2) * Klog7
  set Ctree : ℝ := 9 * (k : ℝ) * 4 ^ (2 * k) * 2 ^ k * 2 ^ k * KlogPair *
      (14 * (1 / Real.log 2) + 2 * 14 ^ k)
  set C₀ : ℝ := max 1 (max Cdir (Cleaves + Ctree))
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C₀, hC₀_pos, fun Z targets cards t c δ ht hc htargets hcards hδ hδle ↦ ?_⟩
  have hδ1 : δ ≤ 1 := hδle.trans (div_le_self zero_le_one (one_le_pow₀ (by norm_num)))
  have hlogd0 : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ).mpr hδ1)
  have hlogtc0 : 0 ≤ Real.log ((t * c : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.mul_pos ht hc)
  have hlogcd0 : 0 ≤ Real.log ((c : ℝ) / δ) := by
    refine Real.log_nonneg ((one_le_div hδ).mpr ?_)
    have : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    linarith
  refine ⟨fun S hS v hv ↦ ?_, fun hK ↦ ?_, fun coins ↦ ?_⟩
  · simp only [cardColorCodingLayerLaw, PMF.mem_support_map_iff] at hS
    obtain ⟨cn, _, rfl⟩ := hS
    exact cardColorCodingLayer_sound k Z t c δ cn hv
  · obtain ⟨Y, hYsub, hYdisj, hYsum, hYcard⟩ := hasKSubsetSumCard_iff.mp hK
    have hYsum_le : ∀ i, (Y i).sum id ≤ t := fun i ↦ (hYsum i).le.trans (htargets i)
    have hYcard_le : ∀ i, (Y i).card ≤ c := fun i ↦ (hYcard i).le.trans (hcards i)
    have heq_t : packPair (fun i ↦ (Y i).sum id) (fun i ↦ (Y i).card) = packPair targets cards := by
      congr 1 <;> ext i
      · exact hYsum i
      · exact hYcard i
    rw [← heq_t]
    exact cardColorCodingLayer_prob_ge hk hc hδ hδle hYsub hYdisj hYsum_le hYcard_le
  · have h1C : (1 : ℝ) ≤ C₀ := le_max_left _ _
    have hZ_le : (Z.card : ℝ) ≤ C₀ * (Z.card : ℝ) := by
      calc (Z.card : ℝ) = 1 * (Z.card : ℝ) := (one_mul _).symm
        _ ≤ C₀ * (Z.card : ℝ) := mul_le_mul_of_nonneg_right h1C (Nat.cast_nonneg _)
    suffices hq_bound : ((cardColorCodingLayer k Z t c δ coins).countQueries honest : ℝ) ≤
        C₀ * ((t : ℝ) ^ k * (Real.log ((t * c : ℕ) : ℝ) + 1) *
          ((c : ℝ) ^ k + (c : ℝ) * (Real.log ((c : ℝ) / δ) + 1) ^ (k + 2))) by
      linarith
    rw [cardColorCodingLayer]
    split_ifs with hZ hdir
    · simp only [FreeM.countQueries_pure, Nat.cast_zero]
      positivity
    · have hq := (hCccc Z t c δ ht hc hδ hδ1).2.2 coins.1
      have hc_lt : (c : ℝ) ≤ (1 / Real.log 2) * (Real.log ((c : ℝ) / δ) + 1) := by
        have h1 : (c : ℝ) < Real.log ((c : ℝ) / δ) / Real.log 2 := (layerUseDirect_iff c δ).mp hdir
        rw [div_eq_mul_inv, ← one_div, mul_comm] at h1
        have : (1 / Real.log 2) * Real.log ((c : ℝ) / δ) ≤
            (1 / Real.log 2) * (Real.log ((c : ℝ) / δ) + 1) := by nlinarith
        linarith
      have hlog_mono : Real.log (1 / δ) + 1 ≤ Real.log ((c : ℝ) / δ) + 1 := by
        have : 1 / δ ≤ (c : ℝ) / δ := div_le_div_of_nonneg_right (by exact_mod_cast hc) hδ.le
        linarith [Real.log_le_log (by positivity) this]
      have hpow_c : (c : ℝ) ^ (k + 1) ≤
          (1 / Real.log 2) ^ (k + 1) * (Real.log ((c : ℝ) / δ) + 1) ^ (k + 1) := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg c) hc_lt (k + 1)
      have hCdir_le : Cdir ≤ C₀ := (le_max_left _ _).trans (le_max_right _ _)
      have hck0 : 0 ≤ (c : ℝ) ^ k := by positivity
      calc ((cardColorCoding k Z t c δ coins.1).countQueries honest : ℝ)
          ≤ Cccc * ((c : ℝ) * (c : ℝ) ^ (k + 1)) * (Real.log (1 / δ) + 1) * (t : ℝ) ^ k *
              (Real.log ((t * c : ℕ) : ℝ) + 1) := by
            rw [← pow_succ']; exact hq
        _ ≤ Cccc * ((c : ℝ) * ((1 / Real.log 2) ^ (k + 1) *
              (Real.log ((c : ℝ) / δ) + 1) ^ (k + 1))) *
              (Real.log ((c : ℝ) / δ) + 1) * (t : ℝ) ^ k *
              (Real.log ((t * c : ℕ) : ℝ) + 1) := by gcongr
        _ = Cdir * ((t : ℝ) ^ k * (Real.log ((t * c : ℕ) : ℝ) + 1) *
              ((c : ℝ) * (Real.log ((c : ℝ) / δ) + 1) ^ (k + 2))) := by
            simp only [Cdir]; rw [pow_succ]; ring
        _ ≤ C₀ * ((t : ℝ) ^ k * (Real.log ((t * c : ℕ) : ℝ) + 1) *
              ((c : ℝ) ^ k + (c : ℝ) * (Real.log ((c : ℝ) / δ) + 1) ^ (k + 2))) := by
            gcongr; linarith
    · obtain ⟨_, hL4, hLle, _, hm_le, _, _, hγ_le⟩ := layer_split_params hk hc hδ hδle hdir
      set L : ℝ := Real.log ((c : ℝ) / δ) / Real.log 2
      set m : ℕ := layerM c δ
      set γ : ℕ := layerGamma c δ
      set d : ℕ := layerHeight c δ
      have hγ1 : 1 ≤ γ := one_le_layerGamma c δ
      have hLpos : 0 < L := by linarith
      have hL_le_log : L ≤ (1 / Real.log 2) * (Real.log ((c : ℝ) / δ) + 1) := by
        simp only [L]
        rw [div_eq_mul_inv, ← one_div, mul_comm]
        have : 0 ≤ 1 / Real.log 2 := hinv_log2.le
        nlinarith
      have hL_ge_half : Real.log ((c : ℝ) / δ) + 1 ≤ 2 * L := by
        have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
        have h1 : Real.log ((c : ℝ) / δ) ≤ L := by
          simp only [L]; rw [le_div_iff₀ hlog2]; nlinarith
        linarith
      simp only [FreeM.countQueries_bind, FreeM.countQueries_pure, add_zero]
      let leaves : ℕ → FreeM (ArithQuery ℂ) (Finset (Fin (2 * k) → ℕ)) := fun j ↦
        if hj : j < m then
          cardColorCoding k (bucket Z coins.2.1 ⟨j, hj⟩) t γ (δ / (c : ℝ)) (coins.2.2 ⟨j, hj⟩)
        else pure {0}
      have htree_nat := countQueries_combineTreeCard_le hk t c γ leaves d 0
      have htreeR : ((combineTreeCard k t c γ leaves d 0).countQueries honest : ℝ) ≤
          (∑ j ∈ Finset.range m, ((leaves j).countQueries honest : ℝ)) +
          ∑ r ∈ Finset.range d, (2 : ℝ) ^ (d - 1 - r) *
            (9 * (k : ℝ) * 4 ^ (2 * k) * ((t : ℝ) + 1) ^ k *
              ((min c (2 ^ (r + 1) * γ) : ℕ) + 1 : ℝ) ^ k *
              ((Nat.log 2 (t + 1) : ℝ) +
                (Nat.log 2 (min c (2 ^ (r + 1) * γ) + 1) : ℝ) + 4)) := by
        have hcast : ((combineTreeCard k t c γ leaves d 0).countQueries honest : ℝ) ≤
            (∑ j ∈ Finset.range (2 ^ d), ((leaves (0 + j)).countQueries honest : ℝ)) +
            ∑ r ∈ Finset.range d, (2 : ℝ) ^ (d - 1 - r) *
              (9 * (k : ℝ) * 4 ^ (2 * k) * ((t : ℝ) + 1) ^ k *
                ((min c (2 ^ (r + 1) * γ) : ℕ) + 1 : ℝ) ^ k *
                ((Nat.log 2 (t + 1) : ℝ) +
                  (Nat.log 2 (min c (2 ^ (r + 1) * γ) + 1) : ℝ) + 4)) := by
          exact_mod_cast htree_nat
        simpa only [zero_add, m, layerM_eq, d] using hcast
      have hleaves_bound : (∑ j ∈ Finset.range m, ((leaves j).countQueries honest : ℝ)) ≤
          Cleaves * ((t : ℝ) ^ k * (Real.log ((t * c : ℕ) : ℝ) + 1) *
            ((c : ℝ) * (Real.log ((c : ℝ) / δ) + 1) ^ (k + 2))) := by
        have hδc_pos : 0 < δ / (c : ℝ) := div_pos hδ (by exact_mod_cast hc)
        have hδc_le1 : δ / (c : ℝ) ≤ 1 :=
          (div_le_one (by exact_mod_cast hc)).mpr (hδ1.trans (by exact_mod_cast hc))
        have hlog_tγ : Real.log ((t * γ : ℕ) : ℝ) + 1 ≤
            Klog7 * (Real.log ((t * c : ℕ) : ℝ) + 1) := by
          have hγ_le_7c : (γ : ℝ) ≤ 7 * (c : ℝ) := by linarith
          have h1 : ((t * γ : ℕ) : ℝ) ≤ 7 * ((t * c : ℕ) : ℝ) := by
            push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) t]
          have h2 : Real.log ((t * γ : ℕ) : ℝ) ≤ Real.log (7 * ((t * c : ℕ) : ℝ)) :=
            Real.log_le_log (by exact_mod_cast Nat.mul_pos ht hγ1) h1
          have htc_ne : ((t * c : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.mul_pos ht hc).ne'
          rw [Real.log_mul (by norm_num) htc_ne] at h2
          have hlog7_pos : 0 ≤ Real.log 7 := Real.log_nonneg (by norm_num)
          simp only [Klog7]; nlinarith
        have hper_leaf : ∀ j ∈ Finset.range m, ((leaves j).countQueries honest : ℝ) ≤
            Cccc * (7 * L) ^ (k + 2) * (2 * L) * (t : ℝ) ^ k *
              (Klog7 * (Real.log ((t * c : ℕ) : ℝ) + 1)) := by
          intro j hj
          have hjm : j < m := Finset.mem_range.mp hj
          simp only [leaves, hjm, ↓reduceDIte]
          have hq := (hCccc (bucket Z coins.2.1 ⟨j, hjm⟩) t γ (δ / (c : ℝ)) ht hγ1 hδc_pos
            hδc_le1).2.2 (coins.2.2 ⟨j, hjm⟩)
          have h1dc : 1 / (δ / (c : ℝ)) = (c : ℝ) / δ := by field_simp
          rw [h1dc] at hq
          refine hq.trans ?_
          gcongr
        have hsum_m : (∑ j ∈ Finset.range m, ((leaves j).countQueries honest : ℝ)) ≤
            (2 * (c : ℝ) / L) * (Cccc * (7 * L) ^ (k + 2) * (2 * L) * (t : ℝ) ^ k *
              (Klog7 * (Real.log ((t * c : ℕ) : ℝ) + 1))) := by
          calc _ ≤ ∑ _j ∈ Finset.range m, (Cccc * (7 * L) ^ (k + 2) * (2 * L) * (t : ℝ) ^ k *
                  (Klog7 * (Real.log ((t * c : ℕ) : ℝ) + 1))) :=
                Finset.sum_le_sum hper_leaf
            _ = (m : ℝ) * (Cccc * (7 * L) ^ (k + 2) * (2 * L) * (t : ℝ) ^ k *
                  (Klog7 * (Real.log ((t * c : ℕ) : ℝ) + 1))) := by
                simp only [sum_const, card_range, nsmul_eq_mul]
            _ ≤ (2 * (c : ℝ) / L) * _ := by gcongr
        refine hsum_m.trans ?_
        have hLpow : L ^ (k + 2) ≤
            (1 / Real.log 2) ^ (k + 2) * (Real.log ((c : ℝ) / δ) + 1) ^ (k + 2) := by
          rw [← mul_pow]; exact pow_le_pow_left₀ hLpos.le hL_le_log (k + 2)
        calc (2 * (c : ℝ) / L) * (Cccc * (7 * L) ^ (k + 2) * (2 * L) * (t : ℝ) ^ k *
              (Klog7 * (Real.log ((t * c : ℕ) : ℝ) + 1)))
            = (Cccc * 2 * 7 ^ (k + 2) * 2 * Klog7) * (t : ℝ) ^ k *
                (Real.log ((t * c : ℕ) : ℝ) + 1) * ((c : ℝ) * L ^ (k + 2)) := by
              rw [mul_pow]; field_simp
          _ ≤ (Cccc * 2 * 7 ^ (k + 2) * 2 * Klog7) * (t : ℝ) ^ k *
                (Real.log ((t * c : ℕ) : ℝ) + 1) *
                ((c : ℝ) * ((1 / Real.log 2) ^ (k + 2) *
                  (Real.log ((c : ℝ) / δ) + 1) ^ (k + 2))) := by gcongr
          _ = Cleaves * ((t : ℝ) ^ k * (Real.log ((t * c : ℕ) : ℝ) + 1) *
                ((c : ℝ) * (Real.log ((c : ℝ) / δ) + 1) ^ (k + 2))) := by
              simp only [Cleaves]; ring
      have hm_le' : ((2 ^ d : ℕ) : ℝ) ≤ 2 * (c : ℝ) / (Real.log ((c : ℝ) / δ) / Real.log 2) := by
        rw [← layerM_eq c δ]; exact hm_le
      have htree_bound : (∑ r ∈ Finset.range d, (2 : ℝ) ^ (d - 1 - r) *
            (9 * (k : ℝ) * 4 ^ (2 * k) * ((t : ℝ) + 1) ^ k *
              ((min c (2 ^ (r + 1) * γ) : ℕ) + 1 : ℝ) ^ k *
              ((Nat.log 2 (t + 1) : ℝ) +
                (Nat.log 2 (min c (2 ^ (r + 1) * γ) + 1) : ℝ) + 4))) ≤
          Ctree * ((t : ℝ) ^ k * (Real.log ((t * c : ℕ) : ℝ) + 1) *
            ((c : ℝ) ^ k + (c : ℝ) * (Real.log ((c : ℝ) / δ) + 1) ^ (k + 2))) :=
        card_tree_sum_bound hk ht hc hγ1 hδ hδ1 hL4 hm_le' hγ_le
      have hC_sum : Cleaves + Ctree ≤ C₀ := (le_max_right _ _).trans (le_max_right _ _)
      have hfactor_nonneg : 0 ≤ (t : ℝ) ^ k * (Real.log ((t * c : ℕ) : ℝ) + 1) *
          ((c : ℝ) ^ k + (c : ℝ) * (Real.log ((c : ℝ) / δ) + 1) ^ (k + 2)) := by positivity
      have hCleaves_nonneg : 0 ≤ Cleaves := by
        have : 0 ≤ Real.log 7 := Real.log_nonneg (by norm_num)
        simp only [Cleaves, Klog7]; positivity
      have hCleaves_le : Cleaves * ((t : ℝ) ^ k * (Real.log ((t * c : ℕ) : ℝ) + 1) *
            ((c : ℝ) * (Real.log ((c : ℝ) / δ) + 1) ^ (k + 2))) ≤
          Cleaves * ((t : ℝ) ^ k * (Real.log ((t * c : ℕ) : ℝ) + 1) *
            ((c : ℝ) ^ k + (c : ℝ) * (Real.log ((c : ℝ) / δ) + 1) ^ (k + 2))) := by
        have hck0 : 0 ≤ (c : ℝ) ^ k := by positivity
        refine mul_le_mul_of_nonneg_left ?_ hCleaves_nonneg
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have hsum_both : ((combineTreeCard k t c γ leaves d 0).countQueries honest : ℝ) ≤
          (Cleaves + Ctree) * ((t : ℝ) ^ k * (Real.log ((t * c : ℕ) : ℝ) + 1) *
            ((c : ℝ) ^ k + (c : ℝ) * (Real.log ((c : ℝ) / δ) + 1) ^ (k + 2))) := by
        have h1 := htreeR.trans (add_le_add (hleaves_bound.trans hCleaves_le) htree_bound)
        linarith
      calc ((combineTreeCard k t c γ leaves d 0).countQueries honest : ℝ)
          ≤ (Cleaves + Ctree) * ((t : ℝ) ^ k * (Real.log ((t * c : ℕ) : ℝ) + 1) *
              ((c : ℝ) ^ k + (c : ℝ) * (Real.log ((c : ℝ) / δ) + 1) ^ (k + 2))) := hsum_both
        _ ≤ C₀ * ((t : ℝ) ^ k * (Real.log ((t * c : ℕ) : ℝ) + 1) *
              ((c : ℝ) ^ k + (c : ℝ) * (Real.log ((c : ℝ) / δ) + 1) ^ (k + 2))) :=
            mul_le_mul_of_nonneg_right hC_sum hfactor_nonneg

end Papers.arxiv_2112_04244
