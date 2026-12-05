module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gomathi C S, Mohanapriya N, Vernold Vivin
   J, "On $r$-dynamic coloring on lexicographic product of star graphs", arXiv:2105.08225,
   https://arxiv.org/abs/2105.08225. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_08225.Preliminaries

import Mathlib.Tactic.Linarith

/-!
# $r$-Dynamic Coloring of $K_m[P_n]$ and $K_m[P_2]$

This module formalizes Section 3's Lemma 5, Theorem 5, and Remark 2 of `arXiv:2105.08225`,
computing the minimum and maximum degrees and the exact $r$-dynamic chromatic number of
`((⊤ : SimpleGraph (Fin m)).lexProd (pathGraph n))` for `3 ≤ m`, `3 ≤ n`, and `1 ≤ r`, together
with the `(m - 1)`-fold repetition law for the increment `i = (r - 2) / (m - 1)` and the `n = 2`
complete-graph boundary case `K_m[P_2]` and `P_2[K_m]`.

## Main declarations

- `Papers.arxiv_2105_08225.minDegree_top_lexProd_pathGraph`,
  `Papers.arxiv_2105_08225.maxDegree_top_lexProd_pathGraph`
- `Papers.arxiv_2105_08225.completePathStep_repeats_m_sub_one_times`
- `Papers.arxiv_2105_08225.paper_lemma_5_low`,
  `Papers.arxiv_2105_08225.paper_lemma_5_mid`,
  `Papers.arxiv_2105_08225.paper_lemma_5_high`,
  `Papers.arxiv_2105_08225.paper_lemma_5`,
  `Papers.arxiv_2105_08225.paper_lemma_5_by_degree`
- `Papers.arxiv_2105_08225.paper_theorem_5`,
  `Papers.arxiv_2105_08225.paper_theorem_5_by_degree`
- `Papers.arxiv_2105_08225.paper_remark_2_iso_complete`,
  `Papers.arxiv_2105_08225.paper_remark_2_degrees`,
  `Papers.arxiv_2105_08225.paper_remark_2`

## Source correspondence

Corresponds to Section 3 of `main.tex` (`arXiv:2105.08225`):
- Minimum and maximum degrees of $K_m[P_n]$ (line 383): `minDegree_top_lexProd_pathGraph`,
  `maxDegree_top_lexProd_pathGraph`.
- Repetition pattern $i = 2, 3, \dots$ repeating $(m - 1)$ times on $2m \le r \le \delta$
  (lines 374, 393, 429): `completePathStep_repeats_m_sub_one_times`.
- Lemma 5 (lines 369–386): `paper_lemma_5_low`, `paper_lemma_5_mid`, `paper_lemma_5_high`,
  `paper_lemma_5`, `paper_lemma_5_by_degree`.
- Theorem 5 (lines 388–438): `paper_theorem_5`, `paper_theorem_5_by_degree`.
- Remark 2 (lines 440–442): `paper_remark_2_iso_complete`, `paper_remark_2_degrees`,
  `paper_remark_2`.

## Formalization Notes

- In the proof of Lemma 5 (lines 384–386), applying the maximum-degree lower bound
  `min r Δ + 1 = (m - 1) * n + 3` yields only `(m - 1) * n + 3 < m * n` when `n ≥ 4`
  (see `ErrataCounterexamples.lean` for `K_3[P_4]`); Lemma 5 itself holds unconditionally via
  pairwise disjointness of the `m` fibers of `K_m[P_n]` and leaf-neighborhood counting.
- In Remark 2 (line 441), writing `χ_r(K_m[P_2]) = χ_r(P_2[K_n])` after fixing `n = 2` is a
  subscript typo for `χ_r(P_2[K_m])` (`paper_remark_2` establishes
  `χ_r(K_m[P_2]) = 2 * m = χ_r(P_2[K_m])`).
-/

public section

open SimpleGraph
open scoped Finset

namespace Papers.arxiv_2105_08225

section DegreesAndStepPattern

private lemma top_neighborFinset_fin {m : ℕ} (j : Fin m) :
    (⊤ : SimpleGraph (Fin m)).neighborFinset j = Finset.univ.erase j := by
  ext j'
  simp

private lemma top_degree_fin {m : ℕ} (j : Fin m) :
    (⊤ : SimpleGraph (Fin m)).degree j = m - 1 := by
  rw [degree, top_neighborFinset_fin, Finset.card_erase_of_mem (Finset.mem_univ j),
    Finset.card_univ, Fintype.card_fin]

private lemma top_minDegree_fin {m : ℕ} (hm : 1 ≤ m) :
    (⊤ : SimpleGraph (Fin m)).minDegree = m - 1 := by
  have _ : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  refine le_antisymm ?_ (le_minDegree_of_forall_le_degree _ _ fun j ↦ by rw [top_degree_fin])
  calc (⊤ : SimpleGraph (Fin m)).minDegree
      ≤ (⊤ : SimpleGraph (Fin m)).degree ⟨0, by omega⟩ := minDegree_le_degree _ _
    _ = m - 1 := top_degree_fin _

private lemma top_maxDegree_fin {m : ℕ} (hm : 1 ≤ m) :
    (⊤ : SimpleGraph (Fin m)).maxDegree = m - 1 := by
  refine le_antisymm (maxDegree_le_of_forall_degree_le _ _ fun j ↦ by rw [top_degree_fin]) ?_
  calc m - 1 = (⊤ : SimpleGraph (Fin m)).degree ⟨0, by omega⟩ := (top_degree_fin _).symm
    _ ≤ (⊤ : SimpleGraph (Fin m)).maxDegree := degree_le_maxDegree _ _

/-- Minimum degree of `K_m[P_n]` for `1 ≤ m` and `2 ≤ n`: `(m - 1) * n + 1`. -/
theorem minDegree_top_lexProd_pathGraph {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n) :
    ((⊤ : SimpleGraph (Fin m)).lexProd (pathGraph n)).minDegree = (m - 1) * n + 1 := by
  have _ : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [minDegree_lexProd, Fintype.card_fin, top_minDegree_fin hm, minDegree_pathGraph hn,
    mul_comm]

/-- Maximum degree of `K_m[P_n]` for `1 ≤ m` and `3 ≤ n`: `(m - 1) * n + 2`. -/
theorem maxDegree_top_lexProd_pathGraph {m n : ℕ} (hm : 1 ≤ m) (hn : 3 ≤ n) :
    ((⊤ : SimpleGraph (Fin m)).lexProd (pathGraph n)).maxDegree = (m - 1) * n + 2 := by
  have _ : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [maxDegree_lexProd, Fintype.card_fin, top_maxDegree_fin hm,
    maxDegree_pathGraph_of_three_le hn, mul_comm]

/-- On the middle regime `2 * m ≤ r ≤ (m - 1) * n + 1` (`2 ≤ m`, `3 ≤ n`), the increment
`(r - 2) / (m - 1)` takes each value `2 + q` (`q < n - 2`) on the block
`[2 * m + q * (m - 1), 2 * m + (q + 1) * (m - 1))` of exact length `m - 1`, partitioning
`Finset.Icc (2 * m) ((m - 1) * n + 1)` into `n - 2` consecutive blocks of size `m - 1`. -/
theorem completePathStep_repeats_m_sub_one_times {m n : ℕ} (hm : 2 ≤ m) (hn : 3 ≤ n) :
    (∀ q < n - 2,
      ((Finset.Icc (2 * m) ((m - 1) * n + 1)).filter
        (fun r ↦ (r - 2) / (m - 1) = 2 + q)).card = m - 1) ∧
    (∀ r ∈ Finset.Icc (2 * m) ((m - 1) * n + 1),
      2 ≤ (r - 2) / (m - 1) ∧ (r - 2) / (m - 1) ≤ n - 1) := by
  refine ⟨fun q hq ↦ ?_, fun r hr ↦ ?_⟩
  · have hfilt : (Finset.Icc (2 * m) ((m - 1) * n + 1)).filter
        (fun r ↦ (r - 2) / (m - 1) = 2 + q) =
        Finset.Ico (2 * m + q * (m - 1)) (2 * m + (q + 1) * (m - 1)) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
      have hmax : 2 * m + (q + 1) * (m - 1) ≤ (m - 1) * n + 2 := by
        have hq1 : q + 3 ≤ n := by omega
        have hmul : (m - 1) * (q + 3) ≤ (m - 1) * n := Nat.mul_le_mul_left (m - 1) hq1
        zify [show 1 ≤ m by omega] at hmul ⊢
        linarith
      constructor
      · rintro ⟨⟨hr1, hr2⟩, hdiv⟩
        have hmod := Nat.div_add_mod (r - 2) (m - 1)
        have hlt := Nat.mod_lt (r - 2) (show 0 < m - 1 by omega)
        rw [hdiv] at hmod
        have hlin1 : (m - 1) * (2 + q) = (2 * m - 2) + q * (m - 1) := by
          zify [show 1 ≤ m by omega, show 2 ≤ 2 * m by omega]
          ring
        have hlin2 : 2 * m + (q + 1) * (m - 1) = 2 * m + q * (m - 1) + (m - 1) := by ring
        omega
      · rintro ⟨hlo, hhi⟩
        have hlin2 : 2 * m + (q + 1) * (m - 1) = 2 * m + q * (m - 1) + (m - 1) := by ring
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        have hdecomp : r - 2 = (r - (2 * m + q * (m - 1))) + (2 + q) * (m - 1) := by
          have h1 : 2 * m + q * (m - 1) ≤ r := hlo
          zify [show 2 ≤ r by omega, h1, show 1 ≤ m by omega]
          ring
        rw [hdecomp, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
    rw [hfilt, Nat.card_Ico]
    have hlin : 2 * m + (q + 1) * (m - 1) = 2 * m + q * (m - 1) + (m - 1) := by ring
    omega
  · rw [Finset.mem_Icc] at hr
    refine ⟨?_, ?_⟩
    · refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
      omega
    · have hlt : (r - 2) / (m - 1) < n := by
        refine (Nat.div_lt_iff_lt_mul (by omega)).mpr ?_
        rw [mul_comm]
        omega
      omega

end DegreesAndStepPattern

section LowerBounds

/-- For any `m : ℕ`, `2 ≤ n`, and `r : ℕ`, `2 * m ≤ χ_r(K_m[P_n])`. -/
theorem paper_lemma_5_low {m n : ℕ} (hn : 2 ≤ n) (r : ℕ) :
    ((2 * m : ℕ) : ℕ∞) ≤
      ((⊤ : SimpleGraph (Fin m)).lexProd (pathGraph n)).rDynamicChromaticNumber r := by
  rw [le_rDynamicChromaticNumber_iff]
  intro k hk hcol
  obtain ⟨c, hc⟩ := rDynamicColorable_iff.mp hcol
  have hdisj : ∀ ⦃j₁ j₂ : Fin m⦄, j₁ ≠ j₂ → Disjoint (fiberColors c j₁) (fiberColors c j₂) :=
    fun _ _ hne ↦ disjoint_fiberColors_of_adj hc.isProperColoring hne
  have hfiber : ∀ j : Fin m, 2 ≤ (fiberColors c j).card := by
    intro j
    have hchr := card_fiberColors_ge_chromaticNumber hc.isProperColoring j
    have hP : (pathGraph n).chromaticNumber = 2 :=
      chromaticNumber_eq_two_iff.mpr ⟨IsBipartite.pathGraph n, pathGraph_ne_bot hn⟩
    rw [hP] at hchr
    exact_mod_cast hchr
  have hsum : 2 * m ≤ k := by
    calc 2 * m = ∑ _ : Fin m, 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
      _ ≤ ∑ j : Fin m, (fiberColors c j).card := Finset.sum_le_sum fun j _ ↦ hfiber j
      _ = ((Finset.univ : Finset (Fin m)).biUnion (fiberColors c)).card :=
          (Finset.card_biUnion (fun _ _ _ _ hne ↦ hdisj hne)).symm
      _ ≤ Fintype.card (Fin k) := Finset.card_le_univ _
      _ = k := Fintype.card_fin k
  omega

private lemma mul_sub_one_le_implies_add_div_le {m r k : ℕ} (hm : 2 ≤ m) (hr : 2 ≤ r)
    (hle : m * (r - 1) ≤ (m - 1) * k) : r + (r - 2) / (m - 1) ≤ k := by
  let q := (r - 2) / (m - 1)
  let d := (r - 2) % (m - 1)
  have hdiv : (m - 1) * q + d = r - 2 := Nat.div_add_mod (r - 2) (m - 1)
  have hd_lt : d < m - 1 := Nat.mod_lt _ (by omega)
  have hid : (m - 1) * (r + q - 1) + (d + 1) = m * (r - 1) := by
    have hr_eq : r = (m - 1) * q + d + 2 := by omega
    have hm_eq : m = (m - 1) + 1 := by omega
    have h1 : 1 ≤ r + q := Nat.le_add_right_of_le (by omega)
    have h2 : 1 ≤ r := by omega
    zify [h1, h2]
    rw [show (r : ℤ) = ((m - 1 : ℕ) : ℤ) * q + d + 2 by exact_mod_cast hr_eq,
      show (m : ℤ) = ((m - 1 : ℕ) : ℤ) + 1 by exact_mod_cast hm_eq]
    ring
  have hlt : (m - 1) * (r + q - 1) < (m - 1) * k := by omega
  have hlt' := Nat.lt_of_mul_lt_mul_left hlt
  omega

/-- For `3 ≤ m`, `3 ≤ n`, and `2 ≤ r ≤ (m - 1) * n + 1`,
`r + (r - 2) / (m - 1) ≤ χ_r(K_m[P_n])`. -/
theorem paper_lemma_5_mid {m n r : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (hr2 : 2 ≤ r)
    (hrδ : r ≤ (m - 1) * n + 1) :
    ((r + (r - 2) / (m - 1) : ℕ) : ℕ∞) ≤
      ((⊤ : SimpleGraph (Fin m)).lexProd (pathGraph n)).rDynamicChromaticNumber r := by
  rw [le_rDynamicChromaticNumber_iff]
  intro k hk hcol
  obtain ⟨c, hc⟩ := rDynamicColorable_iff.mp hcol
  have hdisj : ∀ ⦃j₁ j₂ : Fin m⦄, j₁ ≠ j₂ → Disjoint (fiberColors c j₁) (fiberColors c j₂) :=
    fun _ _ hne ↦ disjoint_fiberColors_of_adj hc.isProperColoring hne
  let S : ℕ := ∑ j : Fin m, (fiberColors c j).card
  have hS_le : S ≤ k := by
    calc S = ((Finset.univ : Finset (Fin m)).biUnion (fiberColors c)).card :=
          (Finset.card_biUnion (fun _ _ _ _ hne ↦ hdisj hne)).symm
      _ ≤ Fintype.card (Fin k) := Finset.card_le_univ _
      _ = k := Fintype.card_fin k
  have hfiber_sum : ∀ j : Fin m, r - 1 + (fiberColors c j).card ≤ S := by
    intro j
    have h0 := card_biUnion_fiberColors_ge_of_degree_one hc (u := j)
      (w := (⟨0, by omega⟩ : Fin n)) (pathGraph_degree_zero (by omega))
    rw [Fintype.card_fin, top_degree_fin j, min_eq_left (by nlinarith)] at h0
    have hbi : (((⊤ : SimpleGraph (Fin m)).neighborFinset j).biUnion (fiberColors c)).card =
        ∑ j' ∈ Finset.univ.erase j, (fiberColors c j').card := by
      rw [top_neighborFinset_fin, Finset.card_biUnion]
      intro a _ b _ hab
      exact hdisj hab
    have hsplit : (∑ j' ∈ Finset.univ.erase j, (fiberColors c j').card) +
        (fiberColors c j).card = S := by
      dsimp [S]
      exact Finset.sum_erase_add Finset.univ (fun j' ↦ (fiberColors c j').card)
        (Finset.mem_univ j)
    omega
  have hsum_all : m * (r - 1) + S ≤ m * S := by
    calc m * (r - 1) + S
        = (∑ _ : Fin m, (r - 1)) + ∑ j : Fin m, (fiberColors c j).card := by
            dsimp [S]
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ = ∑ j : Fin m, (r - 1 + (fiberColors c j).card) := by rw [Finset.sum_add_distrib]
      _ ≤ ∑ _ : Fin m, S := Finset.sum_le_sum fun j _ ↦ hfiber_sum j
      _ = m * S := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hmul_le : m * (r - 1) ≤ (m - 1) * k := by
    have hm1 : (m - 1) * S ≤ (m - 1) * k := Nat.mul_le_mul_left (m - 1) hS_le
    have hm_eq : m * S = (m - 1) * S + S := by
      zify [show 1 ≤ m by omega]
      ring
    omega
  have hres := mul_sub_one_le_implies_add_div_le (by omega) hr2 hmul_le
  omega

/-- For `3 ≤ m`, `3 ≤ n`, and `(m - 1) * n + 1 ≤ r`, `m * n ≤ χ_r(K_m[P_n])`. -/
theorem paper_lemma_5_high {m n r : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    (hr : (m - 1) * n + 1 ≤ r) :
    ((m * n : ℕ) : ℕ∞) ≤
      ((⊤ : SimpleGraph (Fin m)).lexProd (pathGraph n)).rDynamicChromaticNumber r := by
  let r₀ := (m - 1) * n + 1
  have hr₀_ge : 2 ≤ (m - 1) * n + 1 := by
    have : 2 * 3 ≤ (m - 1) * n := Nat.mul_le_mul (by omega) hn
    omega
  have hmid := paper_lemma_5_mid hm hn (r := r₀) hr₀_ge le_rfl
  have hdiv : (r₀ - 2) / (m - 1) = n - 1 := by
    have hnum : r₀ - 2 = (m - 2) + (n - 1) * (m - 1) := by
      dsimp [r₀]
      zify [show 1 ≤ m by omega, show 1 ≤ n by omega, show 2 ≤ m by omega, hr₀_ge]
      ring
    rw [hnum, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
  have hval : r₀ + (r₀ - 2) / (m - 1) = m * n := by
    rw [hdiv]
    dsimp [r₀]
    zify [show 1 ≤ m by omega, show 1 ≤ n by omega]
    ring
  rw [hval] at hmid
  exact hmid.trans
    (((⊤ : SimpleGraph (Fin m)).lexProd (pathGraph n)).rDynamicChromaticNumber_mono hr)

/-- Piecewise lower bound on `χ_r(K_m[P_n])` for `3 ≤ m`, `3 ≤ n`, and any `r : ℕ`: `2 * m` for
`r ≤ 2 * m - 1`, `r + (r - 2) / (m - 1)` for `2 * m ≤ r ≤ (m - 1) * n + 1`, and `m * n` for
`(m - 1) * n + 2 ≤ r`. -/
theorem paper_lemma_5 {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (r : ℕ) :
    (if r ≤ 2 * m - 1 then ((2 * m : ℕ) : ℕ∞)
     else if r ≤ (m - 1) * n + 1 then ((r + (r - 2) / (m - 1) : ℕ) : ℕ∞)
     else ((m * n : ℕ) : ℕ∞)) ≤
      ((⊤ : SimpleGraph (Fin m)).lexProd (pathGraph n)).rDynamicChromaticNumber r := by
  split_ifs with hlow hmid
  · exact paper_lemma_5_low (by omega) r
  · exact paper_lemma_5_mid hm hn (by omega) hmid
  · exact paper_lemma_5_high hm hn (by omega)

/-- Degree-indexed lower bound on `χ_r(K_m[P_n])` (`3 ≤ m`, `3 ≤ n`, `r : ℕ`), phrased directly
in terms of `minDegree` (`δ = (m - 1) * n + 1`) and `maxDegree` (`Δ = (m - 1) * n + 2`). -/
theorem paper_lemma_5_by_degree {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (r : ℕ) :
    let G := (⊤ : SimpleGraph (Fin m)).lexProd (pathGraph n)
    (r ≤ 2 * m - 1 → ((2 * m : ℕ) : ℕ∞) ≤ G.rDynamicChromaticNumber r) ∧
    (2 * m ≤ r → r ≤ G.minDegree →
      ((r + (r - 2) / (m - 1) : ℕ) : ℕ∞) ≤ G.rDynamicChromaticNumber r) ∧
    (G.maxDegree ≤ r → ((m * n : ℕ) : ℕ∞) ≤ G.rDynamicChromaticNumber r) := by
  intro G
  have hmin : G.minDegree = (m - 1) * n + 1 :=
    minDegree_top_lexProd_pathGraph (by omega) (by omega)
  have hmax : G.maxDegree = (m - 1) * n + 2 :=
    maxDegree_top_lexProd_pathGraph (by omega) hn
  refine ⟨fun _ ↦ paper_lemma_5_low (by omega) r, fun hr2m hrδ ↦ ?_, fun hrΔ ↦ ?_⟩
  · rw [hmin] at hrδ
    exact paper_lemma_5_mid hm hn (by omega) hrδ
  · rw [hmax] at hrΔ
    exact paper_lemma_5_high hm hn (by omega)

end LowerBounds

section ExactnessAndBoundary

private lemma rDynamicChromaticNumber_top_lexProd_pathGraph_le_two_mul {m n r : ℕ} (hm : 3 ≤ m)
    (hn : 3 ≤ n) (hr : r ≤ 2 * m - 1) :
    ((⊤ : SimpleGraph (Fin m)).lexProd (pathGraph n)).rDynamicChromaticNumber r ≤
      ((2 * m : ℕ) : ℕ∞) := by
  rw [rDynamicChromaticNumber_le_iff, rDynamicColorable_iff]
  let c : Fin m × Fin n → Fin (2 * m) := fun p ↦
    ⟨2 * p.1.val + p.2.val % 2, by have := p.1.isLt; omega⟩
  have hc_prop : ((⊤ : SimpleGraph (Fin m)).lexProd (pathGraph n)).IsProperColoring c := by
    intro p₁ p₂ hadj heq
    simp only [c, Fin.ext_iff] at heq
    rcases lexProd_adj.mp hadj with htop | ⟨h1, hP⟩
    · have : p₁.1 ≠ p₂.1 := htop
      omega
    · rw [pathGraph_adj] at hP
      omega
  refine ⟨c, isRDynamicColoring_iff.mpr ⟨hc_prop, fun ⟨j, k⟩ ↦ ?_⟩⟩
  rw [isRDynamicAt_lexProd_iff hc_prop j k]
  let S : Finset (Fin (2 * m)) :=
    (Finset.univ.erase j).biUnion fun j' ↦
      {⟨2 * j'.val, by have := j'.isLt; omega⟩,
       ⟨2 * j'.val + 1, by have := j'.isLt; omega⟩}
  have hS_sub : S ⊆ ((⊤ : SimpleGraph (Fin m)).neighborFinset j).biUnion (fiberColors c) := by
    intro a ha
    obtain ⟨j', hj', ha'⟩ := Finset.mem_biUnion.mp ha
    have hj'nb : j' ∈ (⊤ : SimpleGraph (Fin m)).neighborFinset j := by
      rw [top_neighborFinset_fin]
      exact hj'
    refine Finset.mem_biUnion.mpr ⟨j', hj'nb, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha'
    rcases ha' with rfl | rfl
    · exact mem_fiberColors_iff.mpr ⟨⟨0, by omega⟩, by simp [c]⟩
    · exact mem_fiberColors_iff.mpr ⟨⟨1, by omega⟩, by simp [c]⟩
  have hS_card : S.card = 2 * (m - 1) := by
    rw [Finset.card_biUnion]
    · have hpair : ∀ j' : Fin m, ({(⟨2 * j'.val, by have := j'.isLt; omega⟩ : Fin (2 * m)),
          ⟨2 * j'.val + 1, by have := j'.isLt; omega⟩} : Finset (Fin (2 * m))).card = 2 := by
        intro j'
        refine Finset.card_pair ?_
        simp [Fin.ext_iff]
      simp only [Finset.sum_congr rfl fun j' _ ↦ hpair j']
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_comm]
    · intro a _ b _ hab
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hxa hxb
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hxa hxb
      rcases hxa with h1 | h1 <;> rcases hxb with h2 | h2 <;> omega
  have hcross : 2 * (m - 1) ≤
      (((⊤ : SimpleGraph (Fin m)).neighborFinset j).biUnion (fiberColors c)).card :=
    hS_card.symm.trans_le (Finset.card_le_card hS_sub)
  have hk_nb : ((pathGraph n).neighborFinset k).Nonempty := by
    rw [← Finset.card_pos, card_neighborFinset_eq_degree]
    exact degree_pos_pathGraph (by omega) k
  have hsame : 1 ≤ ((pathGraph n).neighborFinset k |>.image fun k' ↦ c (j, k')).card :=
    Finset.card_pos.mpr (hk_nb.image _)
  calc min r (Fintype.card (Fin n) * (⊤ : SimpleGraph (Fin m)).degree j + (pathGraph n).degree k)
      ≤ r := min_le_left _ _
    _ ≤ 2 * m - 1 := hr
    _ = 2 * (m - 1) + 1 := by omega
    _ ≤ (((⊤ : SimpleGraph (Fin m)).neighborFinset j).biUnion (fiberColors c)).card +
          ((pathGraph n).neighborFinset k |>.image fun k' ↦ c (j, k')).card :=
        Nat.add_le_add hcross hsame

private lemma rDynamicChromaticNumber_top_lexProd_pathGraph_le_mid {m n r : ℕ} (hm : 3 ≤ m)
    (hn : 3 ≤ n) (hr1 : 2 * m ≤ r) (hr2 : r ≤ (m - 1) * n + 1) :
    ((⊤ : SimpleGraph (Fin m)).lexProd (pathGraph n)).rDynamicChromaticNumber r ≤
      ((r + (r - 2) / (m - 1) : ℕ) : ℕ∞) := by
  let T := r + (r - 2) / (m - 1)
  have hT_ge : 2 * m ≤ T := by
    have : 2 ≤ (r - 2) / (m - 1) := by
      have : 2 * (m - 1) ≤ r - 2 := by omega
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa [mul_comm] using this)
    dsimp [T]
    omega
  have hT_le : T ≤ m * n := by
    have hdiv_lt : (r - 2) / (m - 1) < n := by
      refine (Nat.div_lt_iff_lt_mul (by omega)).mpr ?_
      rw [mul_comm]
      omega
    have hm1 : (m - 1) * n + n = m * n := by
      zify [show 1 ≤ m by omega]
      ring
    dsimp [T]
    omega
  have hm_mul_T : m * (r - 1) ≤ (m - 1) * T := by
    let q := (r - 2) / (m - 1)
    let d := (r - 2) % (m - 1)
    have hdiv : (m - 1) * q + d = r - 2 := Nat.div_add_mod (r - 2) (m - 1)
    have hd_lt : d < m - 1 := Nat.mod_lt _ (by omega)
    have hT_eq : T = m * q + d + 2 := by
      have hmq : (m - 1) * q + q = m * q := by
        zify [show 1 ≤ m by omega]
        ring
      change r + q = m * q + d + 2
      omega
    have hid : m * (r - 1) + (m - 2 - d) = (m - 1) * T := by
      have hr_eq : r = (m - 1) * q + d + 2 := by omega
      have hm_eq : m = (m - 1) + 1 := by omega
      zify [show d ≤ m - 2 by omega, show 2 ≤ m by omega, show 1 ≤ m by omega,
        show 1 ≤ r by omega]
      rw [hT_eq]
      push_cast
      rw [show (r : ℤ) = ((m - 1 : ℕ) : ℤ) * q + d + 2 by exact_mod_cast hr_eq,
        show (m : ℤ) = ((m - 1 : ℕ) : ℤ) + 1 by exact_mod_cast hm_eq]
      ring
    omega
  let block : Fin m → ℕ := fun j ↦ T / m + if j.val < T % m then 1 else 0
  have hblock_ge : ∀ j : Fin m, 2 ≤ block j := by
    intro j
    have h2le : 2 ≤ T / m :=
      (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa [mul_comm] using hT_ge)
    dsimp [block]
    omega
  have hblock_le : ∀ j : Fin m, block j ≤ n := by
    intro j
    dsimp [block]
    by_cases hmod : T % m = 0
    · simp only [hmod, Nat.not_lt_zero, ↓reduceIte, add_zero]
      exact Nat.div_le_of_le_mul hT_le
    · have hlt : T < m * n := by
        by_contra! hge
        have hEq : T = m * n := le_antisymm hT_le hge
        rw [hEq, Nat.mul_mod_right] at hmod
        exact hmod rfl
      have hdiv_lt : T / m < n :=
        (Nat.div_lt_iff_lt_mul (by omega)).mpr (by simpa [mul_comm] using hlt)
      split_ifs <;> omega
  have hblock_sum : ∑ j : Fin m, block j = T := by
    dsimp [block]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hcount : ∑ j : Fin m, (if j.val < T % m then 1 else 0) = T % m := by
      have hlt_m : T % m ≤ m := (Nat.mod_lt T (by omega)).le
      have hfilt : (Finset.univ.filter fun j : Fin m ↦ j.val < T % m) =
          (Finset.univ : Finset (Fin (T % m))).image (Fin.castLE hlt_m) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff]
        refine ⟨fun hj ↦ ⟨⟨j.val, hj⟩, rfl⟩, ?_⟩
        rintro ⟨i, hi⟩
        have := i.isLt
        dsimp at hi
        omega
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one, hfilt,
        Finset.card_image_of_injective _ (Fin.castLE_injective hlt_m), Finset.card_univ,
        Fintype.card_fin]
    rw [hcount, Nat.div_add_mod]
  let C := Σ j : Fin m, Fin (block j)
  have hC_card : Fintype.card C = T := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact hblock_sum
  let c : Fin m × Fin n → C := fun p ↦
    ⟨p.1, ⟨if p.2.val < block p.1 then p.2.val else (p.2.val - block p.1) % 2, by
      have h2 := hblock_ge p.1
      split_ifs with h
      · exact h
      · exact (Nat.mod_lt _ (by omega)).trans_le h2⟩⟩
  have hc_prop : ((⊤ : SimpleGraph (Fin m)).lexProd (pathGraph n)).IsProperColoring c := by
    intro p₁ p₂ hadj heq
    rcases lexProd_adj.mp hadj with htop | ⟨hfst, hP⟩
    · have h1 : (c p₁).1 = (c p₂).1 := congrArg Sigma.fst heq
      exact htop h1
    · have hceq : c (p₁.1, p₁.2) = c (p₁.1, p₂.2) := by
        change c p₁ = c (p₁.1, p₂.2)
        rw [heq, hfst]
      have h2 : (c (p₁.1, p₁.2)).2.val = (c (p₁.1, p₂.2)).2.val :=
        congrArg Fin.val (eq_of_heq (Sigma.ext_iff.mp hceq).2)
      dsimp only [c] at h2
      have hbg := hblock_ge p₁.1
      rw [pathGraph_adj] at hP
      split_ifs at h2 <;> omega
  have hc_dyn : ((⊤ : SimpleGraph (Fin m)).lexProd (pathGraph n)).IsRDynamicColoring r c := by
    refine isRDynamicColoring_iff.mpr ⟨hc_prop, fun ⟨j, k⟩ ↦ ?_⟩
    rw [isRDynamicAt_lexProd_iff hc_prop j k]
    have hfiber_eq : ∀ j' : Fin m, fiberColors c j' =
        Finset.univ.image (fun b : Fin (block j') ↦ (⟨j', b⟩ : C)) := by
      intro j'
      ext a
      simp only [mem_fiberColors_iff, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨k', rfl⟩
        exact ⟨_, rfl⟩
      · rintro ⟨b, rfl⟩
        have hb : b.val < n := b.isLt.trans_le (hblock_le j')
        refine ⟨⟨b.val, hb⟩, ?_⟩
        dsimp only [c]
        have hlt : b.val < block j' := b.isLt
        simp only [hlt, ↓reduceIte, Fin.eta]
    have hdisj : ∀ ⦃j₁ j₂ : Fin m⦄, j₁ ≠ j₂ → Disjoint (fiberColors c j₁) (fiberColors c j₂) :=
      fun _ _ hne ↦ disjoint_fiberColors_of_adj hc_prop hne
    have hcross_eq :
        (((⊤ : SimpleGraph (Fin m)).neighborFinset j).biUnion (fiberColors c)).card =
          T - block j := by
      rw [top_neighborFinset_fin, Finset.card_biUnion (fun _ _ _ _ hab ↦ hdisj hab)]
      have hcard_j' : ∀ j' : Fin m, (fiberColors c j').card = block j' := by
        intro j'
        rw [hfiber_eq, Finset.card_image_of_injective _ (fun a b hab ↦ ?_), Finset.card_univ,
          Fintype.card_fin]
        have := Sigma.ext_iff.mp hab
        exact Fin.ext (congrArg Fin.val (eq_of_heq this.2))
      rw [Finset.sum_congr rfl fun j' _ ↦ hcard_j' j']
      have hsplit : (∑ j' ∈ Finset.univ.erase j, block j') + block j = T :=
        (Finset.sum_erase_add Finset.univ block (Finset.mem_univ j)).trans hblock_sum
      exact Nat.eq_sub_of_add_eq hsplit
    have hm_block_le : m * block j ≤ T + (m - 1) := by
      dsimp [block]
      by_cases hj : j.val < T % m
      · have hmod_pos : 1 ≤ T % m := by omega
        have hdiv_mod := Nat.div_add_mod T m
        simp only [hj, ↓reduceIte, Nat.mul_add, mul_one]
        omega
      · have hdiv_mod := Nat.div_add_mod T m
        simp only [hj, ↓reduceIte, add_zero]
        omega
    have hcross : r - 1 ≤
        (((⊤ : SimpleGraph (Fin m)).neighborFinset j).biUnion (fiberColors c)).card := by
      rw [hcross_eq]
      by_contra! hlt
      have hmul : m * (T - block j) ≤ m * (r - 2) := Nat.mul_le_mul_left m (by omega)
      have hsub : m * T - m * block j ≤ m * (r - 2) := by rwa [← Nat.mul_sub_left_distrib]
      have hmT : (m - 1) * T + T = m * T := by
        zify [show 1 ≤ m by omega]
        ring
      have hmr : m * (r - 1) = m * (r - 2) + m := by
        rw [show r - 1 = (r - 2) + 1 by omega, Nat.mul_add, mul_one]
      have hblock_le_T : m * block j ≤ m * T := by
        have hb : block j ≤ T := by
          rw [← hblock_sum]
          exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
        exact Nat.mul_le_mul_left m hb
      omega
    have hk_nb : ((pathGraph n).neighborFinset k).Nonempty := by
      rw [← Finset.card_pos, card_neighborFinset_eq_degree]
      exact degree_pos_pathGraph (by omega) k
    have hsame : 1 ≤ ((pathGraph n).neighborFinset k |>.image fun k' ↦ c (j, k')).card :=
      Finset.card_pos.mpr (hk_nb.image _)
    calc min r (Fintype.card (Fin n) * (⊤ : SimpleGraph (Fin m)).degree j + (pathGraph n).degree k)
        ≤ r := min_le_left _ _
      _ = (r - 1) + 1 := by omega
      _ ≤ (((⊤ : SimpleGraph (Fin m)).neighborFinset j).biUnion (fiberColors c)).card +
            ((pathGraph n).neighborFinset k |>.image fun k' ↦ c (j, k')).card :=
          Nat.add_le_add hcross hsame
  have hcol := rDynamicColorable_of_isRDynamicColoring hc_dyn
  rw [hC_card] at hcol
  exact hcol.rDynamicChromaticNumber_le

/-- Exact `r`-dynamic chromatic number of `K_m[P_n]` for `3 ≤ m`, `3 ≤ n`, and any `r : ℕ`:
`2 * m` (`r ≤ 2 * m - 1`), `r + (r - 2) / (m - 1)` (`2 * m ≤ r ≤ (m - 1) * n + 1`), and
`m * n` (`(m - 1) * n + 2 ≤ r`). -/
theorem paper_theorem_5 {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (r : ℕ) :
    ((⊤ : SimpleGraph (Fin m)).lexProd (pathGraph n)).rDynamicChromaticNumber r =
      if r ≤ 2 * m - 1 then ((2 * m : ℕ) : ℕ∞)
      else if r ≤ (m - 1) * n + 1 then ((r + (r - 2) / (m - 1) : ℕ) : ℕ∞)
      else ((m * n : ℕ) : ℕ∞) := by
  refine le_antisymm ?_ (paper_lemma_5 hm hn r)
  split_ifs with hlow hmid
  · exact rDynamicChromaticNumber_top_lexProd_pathGraph_le_two_mul hm hn hlow
  · exact rDynamicChromaticNumber_top_lexProd_pathGraph_le_mid hm hn (by omega) hmid
  · calc ((⊤ : SimpleGraph (Fin m)).lexProd (pathGraph n)).rDynamicChromaticNumber r
        ≤ Fintype.card (Fin m × Fin n) := rDynamicChromaticNumber_le_card _ r
      _ = ((m * n : ℕ) : ℕ∞) := by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- Degree-indexed exact formula for `χ_r(K_m[P_n])` (`3 ≤ m`, `3 ≤ n`, `r : ℕ`) in terms of
`minDegree` (`δ = (m - 1) * n + 1`) and `maxDegree` (`Δ = (m - 1) * n + 2`). -/
theorem paper_theorem_5_by_degree {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (r : ℕ) :
    let G := (⊤ : SimpleGraph (Fin m)).lexProd (pathGraph n)
    (r ≤ 2 * m - 1 → G.rDynamicChromaticNumber r = 2 * m) ∧
    (2 * m ≤ r → r ≤ G.minDegree →
      G.rDynamicChromaticNumber r = ((r + (r - 2) / (m - 1) : ℕ) : ℕ∞)) ∧
    (G.maxDegree ≤ r → G.rDynamicChromaticNumber r = m * n) := by
  intro G
  have hmin : G.minDegree = (m - 1) * n + 1 :=
    minDegree_top_lexProd_pathGraph (by omega) (by omega)
  have hmax : G.maxDegree = (m - 1) * n + 2 :=
    maxDegree_top_lexProd_pathGraph (by omega) hn
  have hmain := paper_theorem_5 hm hn r
  refine ⟨fun h1 ↦ ?_, fun h1 h2 ↦ ?_, fun h3 ↦ ?_⟩
  · change ((⊤ : SimpleGraph (Fin m)).lexProd (pathGraph n)).rDynamicChromaticNumber r =
      ((2 * m : ℕ) : ℕ∞)
    simp only [hmain, h1, ↓reduceIte]
  · rw [hmin] at h2
    change ((⊤ : SimpleGraph (Fin m)).lexProd (pathGraph n)).rDynamicChromaticNumber r = _
    rw [hmain]
    split_ifs <;> first | rfl | omega
  · rw [hmax] at h3
    have hmul : (m - 1) * 3 ≤ (m - 1) * n := Nat.mul_le_mul_left (m - 1) hn
    change ((⊤ : SimpleGraph (Fin m)).lexProd (pathGraph n)).rDynamicChromaticNumber r =
      ((m * n : ℕ) : ℕ∞)
    rw [hmain]
    split_ifs <;> first | rfl | omega

private lemma top_lexProd_top_eq_top {V W : Type*} :
    (⊤ : SimpleGraph V).lexProd (⊤ : SimpleGraph W) = (⊤ : SimpleGraph (V × W)) := by
  ext ⟨u₁, w₁⟩ ⟨u₂, w₂⟩
  simp only [lexProd_adj, top_adj, ne_eq, Prod.ext_iff, not_and]
  tauto

/-- Graph isomorphism identifying `K_m[P_2]` with the complete graph `K_{2m}`. -/
def paper_remark_2_iso_complete (m : ℕ) :
    (⊤ : SimpleGraph (Fin m)).lexProd (pathGraph 2) ≃g (⊤ : SimpleGraph (Fin (2 * m))) where
  toEquiv := finProdFinEquiv.trans (finCongr (mul_comm m 2))
  map_rel_iff' := by
    intro a b
    have heq : (⊤ : SimpleGraph (Fin m)).lexProd (pathGraph 2) =
        (⊤ : SimpleGraph (Fin m × Fin 2)) := by
      rw [pathGraph_two_eq_top, top_lexProd_top_eq_top]
    simp [heq]

/-- Minimum and maximum degrees of `K_m[P_2]` (`1 ≤ m`): both equal `2 * m - 1`. -/
theorem paper_remark_2_degrees {m : ℕ} (hm : 1 ≤ m) :
    ((⊤ : SimpleGraph (Fin m)).lexProd (pathGraph 2)).minDegree = 2 * m - 1 ∧
    ((⊤ : SimpleGraph (Fin m)).lexProd (pathGraph 2)).maxDegree = 2 * m - 1 := by
  rw [minDegree_top_lexProd_pathGraph hm le_rfl]
  refine ⟨by omega, ?_⟩
  have _ : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have _ : Nonempty (Fin 2) := ⟨0⟩
  rw [maxDegree_lexProd, Fintype.card_fin, top_maxDegree_fin hm, maxDegree_pathGraph_two]
  omega

/-- For any `m, r : ℕ`, `χ_r(K_m[P_2]) = 2 * m = χ_r(P_2[K_m])`. -/
theorem paper_remark_2 (m r : ℕ) :
    ((⊤ : SimpleGraph (Fin m)).lexProd (pathGraph 2)).rDynamicChromaticNumber r = 2 * m ∧
    ((⊤ : SimpleGraph (Fin m)).lexProd (pathGraph 2)).rDynamicChromaticNumber r =
      ((pathGraph 2).lexProd (⊤ : SimpleGraph (Fin m))).rDynamicChromaticNumber r := by
  have h1 : (⊤ : SimpleGraph (Fin m)).lexProd (pathGraph 2) =
      (⊤ : SimpleGraph (Fin m × Fin 2)) := by
    rw [pathGraph_two_eq_top, top_lexProd_top_eq_top]
  have h2 : (pathGraph 2).lexProd (⊤ : SimpleGraph (Fin m)) =
      (⊤ : SimpleGraph (Fin 2 × Fin m)) := by
    rw [pathGraph_two_eq_top, top_lexProd_top_eq_top]
  rw [h1, h2, rDynamicChromaticNumber_top, rDynamicChromaticNumber_top,
    Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  refine ⟨by push_cast; ring, by push_cast; ring⟩

end ExactnessAndBoundary

end Papers.arxiv_2105_08225
