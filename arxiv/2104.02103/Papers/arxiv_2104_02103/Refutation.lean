module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghazaleh Parvini, David Fernández-Baca,
   "Exact Algorithms for No-Rainbow Coloring and Phylogenetic Decisiveness", arXiv:2104.02103,
   https://arxiv.org/abs/2104.02103. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_02103.CycleBlock
public import Papers.arxiv_2104_02103.Randomized

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Formal Refutation of Lemma 4 and Theorem 2 (Section 4)

Using the cyclic-block `r`-uniform hypergraph family `cycleBlockHypergraph r s` from
`CycleBlock.lean`, this module establishes the exact Markov-step and trapped-bad-vertex barrier
upper bounds for `RandLocalSearch` and formally refutes the success-probability lower bounds of
Lemma 4 (`lem:localSearch`, `main.tex:348–350`) and Theorem 2 (`main.tex:376–379`) of Parvini and
Fernández-Baca (`arXiv:2104.02103`) under all standing and local hypotheses, for every valid edge
selector `sel` and every step budget `k`.

## Main definitions

- `HasBarrier`, `HasTrappedBad`, `untrappedSubsets`: cycle barrier predicate and untrapped bad
  subsets on `Fin s \ {k₀}`.
- `canonTransversalSeed`: canonical `r`-element transversal seed `{(0, 0), ..., (0, r - 1)}`.

## Main results

- `randLocalSearchFuel_cycleBlock_le`, `randLocalSearchFuel_eq_zero_of_hasBarrier`: Markov-step
  and barrier upper bounds on `cycleBlockHypergraph r s`.
- `card_untrappedSubsets_le`, `randLocalSearchPMF_cycleBlock_le`: general probability upper bound
  `(1 + s(s - 1) / 2)^r / r^(r(s - 1))` for all `r ≥ 3`, `s ≥ 2`, all valid selectors `sel`, and
  all step budgets `k`.
- `refute_lemma_localSearch_r4`, `refute_lemma_localSearch_r3`: public disproofs of Lemma 4
  (`lem:localSearch`, `main.tex:348–350`).
- `refute_theorem_randNRC_r4`, `refute_theorem_randNRC_r3`: public disproofs of Theorem 2's
  success-probability bound (`main.tex:376–379`).
- `refute_lemma_localSearch_literal_offByOne`: disproof of the literal `for i = 1 to n - r` loop
  at `r = 4, n = 4`.
- `exists_unsound_modified_line321`: disproof showing that replacing Line 321 with the
  commented-out condition (`main.tex:212`) introduces false positives.
- `exists_nonvacuous_cycleBlock_standing_hyps`: joint non-vacuity witness for standing hypotheses.
-/

public section

open Finset Cslib.Probability.PMF
open scoped ENNReal

namespace Papers.arxiv_2104_02103

section UpperBoundAndBarriers

variable {r s : ℕ}

/-- **Key Markov-step upper bound:** on `cycleBlockHypergraph r s`, from any state `(c, F)`
covering all parts and matching `σ` on `F`, for ANY valid selector `sel` and ANY step budget `k`,
the success probability of `randLocalSearchFuel` is at most `(r - 1) ^ -(#badSet σ c F)`. -/
theorem randLocalSearchFuel_cycleBlock_le {hr : 3 ≤ r} {hs : 2 ≤ s}
    {sel : (Fin s × Fin r → Fin r) → Finset (Fin s × Fin r) → Option (Finset (Fin s × Fin r))}
    (hsel : IsValidEdgeSelector (cycleBlockHypergraph r s) sel)
    (σ : Equiv.Perm (Fin r)) (k : ℕ)
    {c : Fin s × Fin r → Fin r} {F : Finset (Fin s × Fin r)}
    (hcov : CoversAllParts F) (hmatch : MatchesTargetOn σ c F) :
    randLocalSearchFuel (cycleBlockHypergraph r s) sel (by omega) k c F true ≤
      (((r - 1 : ℕ) : ℝ≥0∞)⁻¹) ^ (badSet σ c F).card := by
  induction k generalizing c F with
  | zero =>
    rw [randLocalSearchFuel_zero]
    split_ifs with hrbF hnr hall
    · simp
    · obtain ⟨τ, hτ⟩ := unique_noRainbowColoring_cycleBlockHypergraph hr hs hnr
      have hτσ : τ = σ := Equiv.ext fun i ↦ by
        obtain ⟨a, ha⟩ := coversAllParts_iff.mp hcov i
        exact (hτ (a, i)).symm.trans (matchesTargetOn_iff.mp hmatch (a, i) ha)
      have hbad : badSet σ c F = ∅ := by
        ext v
        simp only [mem_badSet_iff, notMem_empty, iff_false, not_and, not_not]
        intro _
        rw [hτ v, hτσ]
      rw [hbad, card_empty, pow_zero]
      simp
    · have hFuniv : F = Finset.univ := by
        by_contra hne
        obtain ⟨e, he, hinter⟩ := exists_edge_card_inter_eq_sub_one_of_ne_univ (hr := hr)
          (hs := hs) hcov hne
        exact hall e he hinter
      have hbad : badSet σ c F = ∅ := by
        ext v
        simp [mem_badSet_iff, hFuniv]
      rw [hbad, card_empty, pow_zero]
      simp
    · simp
  | succ k ih =>
    rw [randLocalSearchFuel_succ]
    split_ifs with hrbF hnr hall
    · simp
    · obtain ⟨τ, hτ⟩ := unique_noRainbowColoring_cycleBlockHypergraph hr hs hnr
      have hτσ : τ = σ := Equiv.ext fun i ↦ by
        obtain ⟨a, ha⟩ := coversAllParts_iff.mp hcov i
        exact (hτ (a, i)).symm.trans (matchesTargetOn_iff.mp hmatch (a, i) ha)
      have hbad : badSet σ c F = ∅ := by
        ext v
        simp only [mem_badSet_iff, notMem_empty, iff_false, not_and, not_not]
        intro _
        rw [hτ v, hτσ]
      rw [hbad, card_empty, pow_zero]
      simp
    · have hFuniv : F = Finset.univ := by
        by_contra hne
        obtain ⟨e, he, hinter⟩ := exists_edge_card_inter_eq_sub_one_of_ne_univ (hr := hr)
          (hs := hs) hcov hne
        exact hall e he hinter
      have hbad : badSet σ c F = ∅ := by
        ext v
        simp [mem_badSet_iff, hFuniv]
      rw [hbad, card_empty, pow_zero]
      simp
    · cases hopt : sel c F with
      | none => simp
      | some e =>
        dsimp only
        split_ifs with h1
        · obtain ⟨he, hrbe, hinter⟩ := hsel.some_spec hopt
          set v := uniqueUnfrozen e F h1
          have hv_not_F : v ∉ F := uniqueUnfrozen_notMem e F h1
          have hspec := rainbow_inter_edge_spec (hr := hr) hmatch he hrbe hinter
          have hcv_ne : c v ≠ σ v.2 := hspec.1
          obtain ⟨a, haF, hadj⟩ := hspec.2
          rw [PMF.bind_apply, tsum_eq_single (σ v.2)]
          · rw [uniformOtherColor_apply_of_ne (by omega) hcv_ne.symm]
            have hcov' : CoversAllParts (insert v F) := coversAllParts_iff.mpr fun p ↦
              let ⟨x, hx⟩ := coversAllParts_iff.mp hcov p; ⟨x, mem_insert_of_mem hx⟩
            have hmatch' : MatchesTargetOn σ (Function.update c v (σ v.2)) (insert v F) :=
              matchesTargetOn_iff.mpr fun u hu ↦ by
                rcases mem_insert.mp hu with rfl | huF
                · simp
                · rw [Function.update_of_ne (fun (h : u = v) ↦ hv_not_F (h ▸ huF))]
                  exact matchesTargetOn_iff.mp hmatch u huF
            have hbad_eq : badSet σ c F =
                insert v (badSet σ (Function.update c v (σ v.2)) (insert v F)) := by
              ext u
              simp only [mem_badSet_iff, mem_insert]
              by_cases huv : u = v
              · subst huv
                simp [hv_not_F, hcv_ne]
              · simp [huv]
            have hv_not_bad' : v ∉ badSet σ (Function.update c v (σ v.2)) (insert v F) := by
              simp [mem_badSet_iff]
            have hcard_eq : (badSet σ c F).card =
                (badSet σ (Function.update c v (σ v.2)) (insert v F)).card + 1 := by
              rw [hbad_eq, card_insert_of_notMem hv_not_bad']
            rw [hcard_eq, pow_succ']
            gcongr
            exact ih hcov' hmatch'
          · intro j hj_ne
            by_cases hj_cv : j = c v
            · subst hj_cv
              simp [uniformOtherColor_apply_self]
            · have hrb_next : InducesRainbowEdgeIn (cycleBlockHypergraph r s)
                  (Function.update c v j) (insert v F) :=
                inducesRainbowEdgeIn_of_wrong_recolor (hr := hr)
                  hcov hmatch haF hv_not_F hadj hj_ne
              rw [randLocalSearchFuel_eq_zero_of_inducesRainbowEdgeIn k hrb_next, mul_zero]
        · simp

/-- Trapped-bad-vertex barrier condition in part `i`: there exist `g₁ < b < g₂` in rotated
coordinates (starting at `k₀`) with `g₁, g₂` good (`= σ i`), `b` bad (`≠ σ i`), and no frozen
vertex in the interval `[g₁, g₂]`. -/
def HasBarrier (hs : 1 ≤ s) (σ : Equiv.Perm (Fin r)) (k₀ : Fin s) (i : Fin r)
    (c : Fin s × Fin r → Fin r) (F : Finset (Fin s × Fin r)) : Prop :=
  ∃ g₁ b g₂ : Fin s,
    1 ≤ (cycleRot s hs k₀ g₁).val ∧
    (cycleRot s hs k₀ g₁).val < (cycleRot s hs k₀ b).val ∧
    (cycleRot s hs k₀ b).val < (cycleRot s hs k₀ g₂).val ∧
    c (g₁, i) = σ i ∧ c (g₂, i) = σ i ∧ c (b, i) ≠ σ i ∧
    ∀ x : Fin s, (cycleRot s hs k₀ g₁).val ≤ (cycleRot s hs k₀ x).val →
      (cycleRot s hs k₀ x).val ≤ (cycleRot s hs k₀ g₂).val → (x, i) ∉ F

/-- **Barrier theorem:** if a state `(c, F)` covering all parts and matching `σ` on `F` has a
barrier in some block `i`, then `randLocalSearchFuel` succeeds with probability `0` for every
valid selector `sel` and every step budget `k`. -/
theorem randLocalSearchFuel_eq_zero_of_hasBarrier {hr : 3 ≤ r} {hs : 2 ≤ s}
    {sel : (Fin s × Fin r → Fin r) → Finset (Fin s × Fin r) → Option (Finset (Fin s × Fin r))}
    (hsel : IsValidEdgeSelector (cycleBlockHypergraph r s) sel)
    (σ : Equiv.Perm (Fin r)) (k₀ : Fin s) (i : Fin r) (k : ℕ)
    {c : Fin s × Fin r → Fin r} {F : Finset (Fin s × Fin r)}
    (hcov : CoversAllParts F) (hmatch : MatchesTargetOn σ c F)
    (hbar : HasBarrier (by omega) σ k₀ i c F) :
    randLocalSearchFuel (cycleBlockHypergraph r s) sel (by omega) k c F true = 0 := by
  induction k generalizing c F with
  | zero =>
    obtain ⟨g₁, b, g₂, hg1, h1, h2, hc1, hc2, hcb, hout⟩ := hbar
    rw [randLocalSearchFuel_zero]
    split_ifs with hrbF hnr hall
    · simp
    · exfalso
      obtain ⟨τ, hτ⟩ := unique_noRainbowColoring_cycleBlockHypergraph hr hs hnr
      have hτσ : τ = σ := Equiv.ext fun p ↦ by
        obtain ⟨a, ha⟩ := coversAllParts_iff.mp hcov p
        exact (hτ (a, p)).symm.trans (matchesTargetOn_iff.mp hmatch (a, p) ha)
      exact hcb ((hτ (b, i)).trans (by rw [hτσ]))
    · exfalso
      have hFuniv : F = Finset.univ := by
        by_contra hne
        obtain ⟨e, he, hinter⟩ := exists_edge_card_inter_eq_sub_one_of_ne_univ (hr := hr)
          (hs := hs) hcov hne
        exact hall e he hinter
      exact hout b (le_of_lt h1) (le_of_lt h2) (hFuniv ▸ mem_univ (b, i))
    · simp
  | succ k ih =>
    obtain ⟨g₁, b, g₂, hg1, h1, h2, hc1, hc2, hcb, hout⟩ := hbar
    rw [randLocalSearchFuel_succ]
    split_ifs with hrbF hnr hall
    · simp
    · exfalso
      obtain ⟨τ, hτ⟩ := unique_noRainbowColoring_cycleBlockHypergraph hr hs hnr
      have hτσ : τ = σ := Equiv.ext fun p ↦ by
        obtain ⟨a, ha⟩ := coversAllParts_iff.mp hcov p
        exact (hτ (a, p)).symm.trans (matchesTargetOn_iff.mp hmatch (a, p) ha)
      exact hcb ((hτ (b, i)).trans (by rw [hτσ]))
    · exfalso
      have hFuniv : F = Finset.univ := by
        by_contra hne
        obtain ⟨e, he, hinter⟩ := exists_edge_card_inter_eq_sub_one_of_ne_univ (hr := hr)
          (hs := hs) hcov hne
        exact hall e he hinter
      exact hout b (le_of_lt h1) (le_of_lt h2) (hFuniv ▸ mem_univ (b, i))
    · cases hopt : sel c F with
      | none => simp
      | some e =>
        dsimp only
        split_ifs with h1e
        · obtain ⟨he, hrbe, hinter⟩ := hsel.some_spec hopt
          set v := uniqueUnfrozen e F h1e
          have hv_not_F : v ∉ F := uniqueUnfrozen_notMem e F h1e
          have hspec := rainbow_inter_edge_spec (hr := hr) hmatch he hrbe hinter
          have hcv_ne : c v ≠ σ v.2 := hspec.1
          obtain ⟨a, haF, hadj⟩ := hspec.2
          rw [PMF.bind_apply, tsum_eq_zero_iff]
          intro j
          by_cases hj_ne : j = σ v.2
          · subst hj_ne
            have hv_out : ∀ x : Fin s,
                (cycleRot s (by omega) k₀ g₁).val ≤ (cycleRot s (by omega) k₀ x).val →
                (cycleRot s (by omega) k₀ x).val ≤ (cycleRot s (by omega) k₀ g₂).val →
                v ≠ (x, i) := by
              intro x hx1 hx2 hvx
              have hv2 : v.2 = i := congrArg Prod.snd hvx
              have hv1 : v.1 = x := congrArg Prod.fst hvx
              by_cases hxeq1 : x = g₁
              · subst hxeq1
                exact hcv_ne (by rw [hvx, hc1])
              · by_cases hxeq2 : x = g₂
                · subst hxeq2
                  exact hcv_ne (by rw [hvx, hc2])
                · have hlt1 : (cycleRot s (by omega) k₀ g₁).val <
                      (cycleRot s (by omega) k₀ x).val := by
                    rcases lt_or_eq_of_le hx1 with hlt | heq
                    · exact hlt
                    · exact absurd ((cycleRot s (by omega) k₀).injective (Fin.ext heq)).symm hxeq1
                  have hlt2 : (cycleRot s (by omega) k₀ x).val <
                      (cycleRot s (by omega) k₀ g₂).val := by
                    rcases lt_or_eq_of_le hx2 with hlt | heq
                    · exact hlt
                    · exact absurd ((cycleRot s (by omega) k₀).injective (Fin.ext heq)) hxeq2
                  have hadj_rot := cycleAdj_rot (by omega) k₀ a x (hv1 ▸ hadj)
                  have habounds := cycleAdj_interior_bounds hg1 hlt1 hlt2 hadj_rot
                  exact hout a habounds.1 habounds.2 (hv2 ▸ haF)
            have hcov' : CoversAllParts (insert v F) := coversAllParts_iff.mpr fun p ↦
              let ⟨x, hx⟩ := coversAllParts_iff.mp hcov p; ⟨x, mem_insert_of_mem hx⟩
            have hmatch' : MatchesTargetOn σ (Function.update c v (σ v.2)) (insert v F) :=
              matchesTargetOn_iff.mpr fun u hu ↦ by
                rcases mem_insert.mp hu with rfl | huF
                · simp
                · rw [Function.update_of_ne (fun (h : u = v) ↦ hv_not_F (h ▸ huF))]
                  exact matchesTargetOn_iff.mp hmatch u huF
            have hbar' : HasBarrier (by omega) σ k₀ i (Function.update c v (σ v.2))
                (insert v F) := by
              refine ⟨g₁, b, g₂, hg1, h1, h2, ?_, ?_, ?_, ?_⟩
              · rw [Function.update_of_ne (hv_out g₁ le_rfl (le_of_lt (h1.trans h2))).symm]
                exact hc1
              · rw [Function.update_of_ne (hv_out g₂ (le_of_lt (h1.trans h2)) le_rfl).symm]
                exact hc2
              · rw [Function.update_of_ne (hv_out b (le_of_lt h1) (le_of_lt h2)).symm]
                exact hcb
              · intro x hx1 hx2 hxF
                rcases mem_insert.mp hxF with hxv | hxF'
                · exact hv_out x hx1 hx2 hxv.symm
                · exact hout x hx1 hx2 hxF'
            rw [ih hcov' hmatch' hbar', mul_zero]
          · by_cases hj_cv : j = c v
            · subst hj_cv
              simp [uniformOtherColor_apply_self]
            · have hrb_next : InducesRainbowEdgeIn (cycleBlockHypergraph r s)
                  (Function.update c v j) (insert v F) :=
                inducesRainbowEdgeIn_of_wrong_recolor (hr := hr)
                  hcov hmatch haF hv_not_F hadj hj_ne
              rw [randLocalSearchFuel_eq_zero_of_inducesRainbowEdgeIn k hrb_next, mul_zero]
        · simp

/-- Predicate that a subset `B ⊆ Fin s` (missing `k₀`) has a trapped vertex between two elements
of `Fin s \ (B ∪ {k₀})` in rotated order. -/
def HasTrappedBad (hs : 1 ≤ s) (k₀ : Fin s) (B : Finset (Fin s)) : Prop :=
  ∃ g₁ b g₂ : Fin s,
    1 ≤ (cycleRot s hs k₀ g₁).val ∧
    (cycleRot s hs k₀ g₁).val < (cycleRot s hs k₀ b).val ∧
    (cycleRot s hs k₀ b).val < (cycleRot s hs k₀ g₂).val ∧
    g₁ ∉ B ∧ b ∈ B ∧ g₂ ∉ B

/-- The finset of untrapped bad subsets `B ⊆ Fin s \ {k₀}`. -/
noncomputable def untrappedSubsets (s : ℕ) (hs : 1 ≤ s) (k₀ : Fin s) : Finset (Finset (Fin s)) :=
  @Finset.filter (Finset (Fin s)) (fun B ↦ k₀ ∉ B ∧ ¬ HasTrappedBad hs k₀ B)
    (Classical.decPred _) Finset.univ

/-- Number of pairs `(a, b) : Fin s × Fin s` with `1 ≤ a ≤ b < s` equals `s * (s - 1) / 2`. -/
private theorem card_interval_pairs (s : ℕ) :
    (Finset.univ.filter fun p : Fin s × Fin s ↦ 1 ≤ p.1.val ∧ p.1.val ≤ p.2.val).card =
      s * (s - 1) / 2 := by
  have hbij : (Finset.univ.filter fun p : Fin s × Fin s ↦ 1 ≤ p.1.val ∧ p.1.val ≤ p.2.val).card =
      ∑ b ∈ Finset.range s, b := by
    rw [card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := fun p : Fin s × Fin s ↦ p.2.val)
      (t := Finset.range s) (fun p _ ↦ mem_range.mpr p.2.isLt)]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hbs : b < s := mem_range.mp hb
    rw [← card_eq_sum_ones]
    have hcard : ((Finset.univ.filter fun p : Fin s × Fin s ↦
        1 ≤ p.1.val ∧ p.1.val ≤ p.2.val).filter fun p ↦ p.2.val = b).card =
        (Finset.Ico 1 (b + 1)).card := by
      refine Finset.card_bij (fun p _ ↦ p.1.val) ?_ ?_ ?_
      · intro p hp
        simp only [mem_filter, mem_univ, true_and] at hp
        rw [Finset.mem_Ico]
        omega
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [mem_filter, mem_univ, true_and] at hp₁ hp₂
        exact Prod.ext (Fin.ext heq) (Fin.ext (hp₁.2.trans hp₂.2.symm))
      · intro a ha
        rw [Finset.mem_Ico] at ha
        exact ⟨(⟨a, by omega⟩, ⟨b, hbs⟩), by simp; omega, rfl⟩
    rw [hcard, Nat.card_Ico]
    omega
  rw [hbij, Finset.sum_range_id]

/-- Cardinality upper bound: there are at most `1 + s * (s - 1) / 2` untrapped subsets of
`Fin s \ {k₀}`. -/
theorem card_untrappedSubsets_le (s : ℕ) (hs : 1 ≤ s) (k₀ : Fin s) :
    (untrappedSubsets s hs k₀).card ≤ 1 + s * (s - 1) / 2 := by
  classical
  let pairs : Finset (Fin s × Fin s) :=
    Finset.univ.filter fun p ↦ 1 ≤ p.1.val ∧ p.1.val ≤ p.2.val
  let target : Finset (Option (Fin s × Fin s)) := insert none (pairs.image some)
  let rot := cycleRot s hs k₀
  let φ : Finset (Fin s) → Option (Fin s × Fin s) := fun B ↦
    let G := (Finset.univ.erase k₀ \ B).image rot
    if hG : G.Nonempty then some (G.min' hG, G.max' hG) else none
  have hmaps : ∀ B ∈ untrappedSubsets s hs k₀, φ B ∈ target := by
    intro B _
    dsimp only [φ]
    set G := (Finset.univ.erase k₀ \ B).image rot
    split_ifs with hG
    · refine mem_insert_of_mem (mem_image.mpr ⟨(G.min' hG, G.max' hG), ?_, rfl⟩)
      simp only [pairs, mem_filter, mem_univ, true_and]
      have hmin_mem : G.min' hG ∈ G := min'_mem G hG
      obtain ⟨x, hx, hrx⟩ := mem_image.mp hmin_mem
      have hxk : x ≠ k₀ := (mem_erase.mp (Finset.mem_sdiff.mp hx).1).1
      have hpos : 1 ≤ (G.min' hG).val := by
        by_contra h0
        have hval0 : (rot x).val = 0 := by rw [hrx]; omega
        have hreq : rot x = rot k₀ := Fin.ext (by rw [hval0, cycleRot_self])
        exact hxk (rot.injective hreq)
      exact ⟨hpos, Fin.le_iff_val_le_val.mp (min'_le G (G.max' hG) (max'_mem G hG))⟩
    · exact mem_insert_self ..
  have hG_char : ∀ B ∈ untrappedSubsets s hs k₀,
      ∀ hG : ((Finset.univ.erase k₀ \ B).image rot).Nonempty,
        let G := (Finset.univ.erase k₀ \ B).image rot
        ∀ y : Fin s, y ∈ G ↔ (G.min' hG).val ≤ y.val ∧ y.val ≤ (G.max' hG).val := by
    intro B hB hG G y
    have hB' : k₀ ∉ B ∧ ¬ HasTrappedBad hs k₀ B := by
      simpa [untrappedSubsets] using hB
    constructor
    · intro hy
      exact ⟨Fin.le_iff_val_le_val.mp (min'_le G y hy),
        Fin.le_iff_val_le_val.mp (le_max' G y hy)⟩
    · rintro ⟨hle1, hle2⟩
      by_cases hymin : y = G.min' hG
      · exact hymin ▸ min'_mem G hG
      · by_cases hymax : y = G.max' hG
        · exact hymax ▸ max'_mem G hG
        · obtain ⟨g₁, hg₁, hrg₁⟩ := mem_image.mp (min'_mem G hG)
          obtain ⟨g₂, hg₂, hrg₂⟩ := mem_image.mp (max'_mem G hG)
          have hpos1 : 1 ≤ (rot g₁).val := by
            have hne : g₁ ≠ k₀ := (mem_erase.mp (Finset.mem_sdiff.mp hg₁).1).1
            by_contra h0
            have : rot g₁ = rot k₀ := Fin.ext (by rw [cycleRot_self]; omega)
            exact hne (rot.injective this)
          let b : Fin s := rot.symm y
          have hrb : rot b = y := rot.apply_symm_apply y
          have hb_ne_k₀ : b ≠ k₀ := by
            intro hbk
            have : y.val = 0 := by rw [← hrb, hbk, cycleRot_self]
            omega
          by_contra hy_not
          have hb_in_B : b ∈ B := by
            by_contra hb_not
            exact hy_not (mem_image.mpr
              ⟨b, Finset.mem_sdiff.mpr ⟨mem_erase.mpr ⟨hb_ne_k₀, mem_univ _⟩, hb_not⟩, hrb⟩)
          have hlt1 : (rot g₁).val < (rot b).val := by
            rw [hrg₁, hrb]
            exact lt_of_le_of_ne hle1 fun h ↦ hymin (Fin.ext h.symm)
          have hlt2 : (rot b).val < (rot g₂).val := by
            rw [hrg₂, hrb]
            exact lt_of_le_of_ne hle2 fun h ↦ hymax (Fin.ext h)
          exact hB'.2 ⟨g₁, b, g₂, hpos1, hlt1, hlt2,
            (Finset.mem_sdiff.mp hg₁).2, hb_in_B, (Finset.mem_sdiff.mp hg₂).2⟩
  have hinj : Set.InjOn φ (untrappedSubsets s hs k₀ : Set (Finset (Fin s))) := by
    intro B₁ hB₁ B₂ hB₂ heq
    have hB₁' : k₀ ∉ B₁ := (by simpa [untrappedSubsets] using hB₁ : k₀ ∉ B₁ ∧ _).1
    have hB₂' : k₀ ∉ B₂ := (by simpa [untrappedSubsets] using hB₂ : k₀ ∉ B₂ ∧ _).1
    set G₁ := (Finset.univ.erase k₀ \ B₁).image rot
    set G₂ := (Finset.univ.erase k₀ \ B₂).image rot
    have hGeq : G₁ = G₂ := by
      dsimp only [φ] at heq
      split_ifs at heq with h1 h2 h2'
      · obtain ⟨hmin, hmax⟩ := Prod.mk.inj (Option.some.inj heq)
        ext y
        rw [hG_char B₁ hB₁ h1 y, hG_char B₂ hB₂ h2 y, hmin, hmax]
      · dsimp only [G₁, G₂]
        rw [Finset.not_nonempty_iff_eq_empty.mp h1, Finset.not_nonempty_iff_eq_empty.mp h2']
    ext x
    by_cases hxk : x = k₀
    · subst hxk; simp [hB₁', hB₂']
    · have hmem_iff : ∀ B : Finset (Fin s),
          rot x ∈ (Finset.univ.erase k₀ \ B).image rot ↔ x ∉ B := by
        intro B
        simp only [mem_image, Finset.mem_sdiff, mem_erase, mem_univ, and_true]
        constructor
        · rintro ⟨a, ⟨-, haB⟩, hax⟩
          rwa [rot.injective hax] at haB
        · intro hxB
          exact ⟨x, ⟨hxk, hxB⟩, rfl⟩
      have h1 := hmem_iff B₁
      have h2 := hmem_iff B₂
      dsimp only [G₁, G₂] at hGeq
      rw [hGeq] at h1
      tauto
  calc (untrappedSubsets s hs k₀).card
      ≤ target.card := Finset.card_le_card_of_injOn φ hmaps hinj
    _ ≤ (pairs.image some).card + 1 := card_insert_le _ _
    _ ≤ pairs.card + 1 := Nat.add_le_add_right card_image_le 1
    _ = 1 + s * (s - 1) / 2 := by rw [card_interval_pairs s, Nat.add_comm]

/-- **Main general probability upper bound on `cycleBlockHypergraph r s`:**
for `3 ≤ r`, `2 ≤ s`, any valid selector `sel`, any step budget `k`, and any candidate pair
`(c₀, F₀)` with `F₀.card = r`,
`(randLocalSearchPMF (cycleBlockHypergraph r s) sel hr k c₀ F₀ true).toReal` is at most
`(1 + s * (s - 1) / 2) ^ r / r ^ (r * (s - 1))`. -/
theorem randLocalSearchPMF_cycleBlock_le {hr : 3 ≤ r} {hs : 2 ≤ s}
    {sel : (Fin s × Fin r → Fin r) → Finset (Fin s × Fin r) → Option (Finset (Fin s × Fin r))}
    (hsel : IsValidEdgeSelector (cycleBlockHypergraph r s) sel)
    (k : ℕ) {c₀ : Fin s × Fin r → Fin r} {F₀ : Finset (Fin s × Fin r)}
    (hcand : IsCandidatePair c₀ F₀) (hF₀ : F₀.card = r) :
    (randLocalSearchPMF (cycleBlockHypergraph r s) sel (by omega) k c₀ F₀ true).toReal ≤
      ((1 + s * (s - 1) / 2 : ℝ) ^ r) / ((r : ℝ) ^ (r * (s - 1))) := by
  classical
  by_cases hcov : CoversAllParts F₀
  · choose k₀ hk₀ using coversAllParts_iff.mp hcov
    have hF₀_eq : F₀ = Finset.univ.image (fun i : Fin r ↦ (k₀ i, i)) := by
      have hsub : Finset.univ.image (fun i : Fin r ↦ (k₀ i, i)) ⊆ F₀ := by
        intro x hx
        obtain ⟨i, -, rfl⟩ := mem_image.mp hx
        exact hk₀ i
      have hinj : Function.Injective (fun i : Fin r ↦ (k₀ i, i)) :=
        fun _ _ h ↦ (Prod.mk.inj h).2
      exact (eq_of_subset_of_card_le hsub (by
        rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin, hF₀])).symm
    let f : Fin r → Fin r := fun i ↦ c₀ (k₀ i, i)
    have hf_surj : Function.Surjective f := by
      intro j
      obtain ⟨v, hvF, hcv⟩ := isCandidatePair_iff.mp hcand j
      rw [hF₀_eq] at hvF
      obtain ⟨i, -, rfl⟩ := mem_image.mp hvF
      exact ⟨i, hcv⟩
    let σ : Equiv.Perm (Fin r) :=
      Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr hf_surj, hf_surj⟩
    have hmatch₀ : MatchesTargetOn σ c₀ F₀ := matchesTargetOn_iff.mpr fun v hv ↦ by
      rw [hF₀_eq] at hv
      obtain ⟨i, -, rfl⟩ := mem_image.mp hv
      rfl
    have hcard_diff : Fintype.card (Fin s × Fin r) - F₀.card = r * (s - 1) := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hF₀]
      cases s with
      | zero => omega
      | succ m =>
        rw [Nat.add_sub_cancel, Nat.add_mul, one_mul, Nat.add_sub_cancel, Nat.mul_comm]
    let goodBadSets : Finset (Finset (Fin s × Fin r)) :=
      (Fintype.piFinset fun i : Fin r ↦ untrappedSubsets s (by omega) (k₀ i)).image
        fun tup ↦ Finset.univ.filter fun v : Fin s × Fin r ↦ v.1 ∈ tup v.2
    have hgood_card : goodBadSets.card ≤ (1 + s * (s - 1) / 2) ^ r := by
      calc goodBadSets.card
          ≤ (Fintype.piFinset fun i : Fin r ↦ untrappedSubsets s (by omega) (k₀ i)).card :=
            card_image_le
        _ = ∏ i : Fin r, (untrappedSubsets s (by omega) (k₀ i)).card := Fintype.card_piFinset _
        _ ≤ ∏ _i : Fin r, (1 + s * (s - 1) / 2) := by
            gcongr with i _
            exact card_untrappedSubsets_le s (by omega) (k₀ i)
        _ = (1 + s * (s - 1) / 2) ^ r := by simp
    have henn : randLocalSearchPMF (cycleBlockHypergraph r s) sel (by omega) k c₀ F₀ true ≤
        (goodBadSets.card : ℝ≥0∞) * (((r ^ (r * (s - 1)) : ℕ) : ℝ≥0∞))⁻¹ := by
      rw [randLocalSearchPMF_apply_true]
      let allAgree : Finset (Fin s × Fin r → Fin r) :=
        Finset.univ.filter fun c ↦ AgreeOn c₀ c F₀ ∧ badSet σ c F₀ ∈ goodBadSets
      have hsum_restrict :
          ∑ c : Fin s × Fin r → Fin r,
              uniformExtendColoring (by omega) c₀ F₀ c *
                randLocalSearchFuel (cycleBlockHypergraph r s) sel (by omega) k c F₀ true =
            ∑ c ∈ allAgree,
              uniformExtendColoring (by omega) c₀ F₀ c *
                randLocalSearchFuel (cycleBlockHypergraph r s) sel (by omega) k c F₀ true := by
        symm
        refine Finset.sum_subset (subset_univ _) fun c _ hnot ↦ ?_
        simp only [allAgree, mem_filter, mem_univ, true_and, not_and] at hnot
        by_cases hagree : AgreeOn c₀ c F₀
        · have hnot_mem : badSet σ c F₀ ∉ goodBadSets := hnot hagree
          have hmatch : MatchesTargetOn σ c F₀ := matchesTargetOn_iff.mpr fun v hv ↦
            (hagree.apply hv).symm.trans (matchesTargetOn_iff.mp hmatch₀ v hv)
          let tup : Fin r → Finset (Fin s) := fun i ↦
            Finset.univ.filter fun a ↦ (a, i) ∈ badSet σ c F₀
          have hbad_eq_tup : badSet σ c F₀ =
              Finset.univ.filter fun v : Fin s × Fin r ↦ v.1 ∈ tup v.2 := by
            ext ⟨a, i⟩
            simp [tup]
          have hnot_pi : tup ∉ Fintype.piFinset fun i : Fin r ↦
              untrappedSubsets s (by omega) (k₀ i) := fun hpi ↦
            hnot_mem (mem_image.mpr ⟨tup, hpi, hbad_eq_tup.symm⟩)
          rw [Fintype.mem_piFinset] at hnot_pi
          push Not at hnot_pi
          obtain ⟨i, hi_not⟩ := hnot_pi
          have hk₀_not : k₀ i ∉ tup i := by
            simp [tup, mem_badSet_iff, hk₀ i]
          have htrap : HasTrappedBad (by omega) (k₀ i) (tup i) := by
            by_contra hnt
            exact hi_not (by simpa [untrappedSubsets] using ⟨hk₀_not, hnt⟩)
          obtain ⟨g₁, b, g₂, hg1, h1, h2, hg1_not, hb_in, hg2_not⟩ := htrap
          have hne_k₀ : ∀ x : Fin s, 1 ≤ (cycleRot s (by omega) (k₀ i) x).val → x ≠ k₀ i := by
            intro x hx hxk
            rw [hxk, cycleRot_self] at hx
            omega
          have hg1_ne : g₁ ≠ k₀ i := hne_k₀ g₁ hg1
          have hg2_ne : g₂ ≠ k₀ i := hne_k₀ g₂ (by omega)
          have hbar : HasBarrier (by omega) σ (k₀ i) i c F₀ := by
            refine ⟨g₁, b, g₂, hg1, h1, h2, ?_, ?_, ?_, ?_⟩
            · have hg1F : (g₁, i) ∉ F₀ := by
                rw [hF₀_eq, mem_image]
                rintro ⟨p, -, hpeq⟩
                obtain ⟨h1', h2'⟩ := Prod.mk.inj hpeq
                exact hg1_ne (h2' ▸ h1').symm
              by_contra hne
              exact hg1_not (mem_filter.mpr ⟨mem_univ _, mem_badSet_iff.mpr ⟨hg1F, hne⟩⟩)
            · have hg2F : (g₂, i) ∉ F₀ := by
                rw [hF₀_eq, mem_image]
                rintro ⟨p, -, hpeq⟩
                obtain ⟨h1', h2'⟩ := Prod.mk.inj hpeq
                exact hg2_ne (h2' ▸ h1').symm
              by_contra hne
              exact hg2_not (mem_filter.mpr ⟨mem_univ _, mem_badSet_iff.mpr ⟨hg2F, hne⟩⟩)
            · exact (mem_badSet_iff.mp (mem_filter.mp hb_in).2).2
            · intro x hx1 _ hxF
              rw [hF₀_eq, mem_image] at hxF
              obtain ⟨p, -, hpeq⟩ := hxF
              obtain ⟨h1', h2'⟩ := Prod.mk.inj hpeq
              exact hne_k₀ x (by omega) (h2' ▸ h1').symm
          rw [randLocalSearchFuel_eq_zero_of_hasBarrier (hr := hr) (hs := hs) hsel σ (k₀ i) i k
            hcov hmatch hbar, mul_zero]
        · rw [uniformExtendColoring_apply_of_not_agreeOn (by omega) hagree, zero_mul]
      rw [hsum_restrict]
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun c ↦ badSet σ c F₀) (t := goodBadSets)
        (fun c hc ↦ (mem_filter.mp hc).2.2)]
      calc ∑ B ∈ goodBadSets, ∑ c ∈ allAgree.filter (fun c ↦ badSet σ c F₀ = B),
              uniformExtendColoring (by omega) c₀ F₀ c *
                randLocalSearchFuel (cycleBlockHypergraph r s) sel (by omega) k c F₀ true
          ≤ ∑ B ∈ goodBadSets, ∑ c ∈ allAgree.filter (fun c ↦ badSet σ c F₀ = B),
              (((r ^ (r * (s - 1)) : ℕ) : ℝ≥0∞))⁻¹ * (((r - 1 : ℕ) : ℝ≥0∞)⁻¹) ^ B.card := by
            refine Finset.sum_le_sum fun B _ ↦ Finset.sum_le_sum fun c hc ↦ ?_
            have hc' := mem_filter.mp hc
            have hagree : AgreeOn c₀ c F₀ := (mem_filter.mp hc'.1).2.1
            have hB_eq : badSet σ c F₀ = B := hc'.2
            have hmatch : MatchesTargetOn σ c F₀ := matchesTargetOn_iff.mpr fun v hv ↦
              (hagree.apply hv).symm.trans (matchesTargetOn_iff.mp hmatch₀ v hv)
            rw [uniformExtendColoring_apply_of_agreeOn (by omega) hagree, hcard_diff, ← hB_eq]
            gcongr
            exact randLocalSearchFuel_cycleBlock_le (hr := hr) (hs := hs) hsel σ k hcov hmatch
        _ = ∑ B ∈ goodBadSets,
              ((allAgree.filter (fun c ↦ badSet σ c F₀ = B)).card : ℝ≥0∞) *
                ((((r ^ (r * (s - 1)) : ℕ) : ℝ≥0∞))⁻¹ * (((r - 1 : ℕ) : ℝ≥0∞)⁻¹) ^ B.card) := by
            refine Finset.sum_congr rfl fun B _ ↦ ?_
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ _B ∈ goodBadSets, (((r ^ (r * (s - 1)) : ℕ) : ℝ≥0∞))⁻¹ := by
            refine Finset.sum_le_sum fun B _ ↦ ?_
            have hfiber_le :
                (allAgree.filter (fun c ↦ badSet σ c F₀ = B)).card ≤ (r - 1) ^ B.card := by
              let Φ : (Fin s × Fin r → Fin r) → ∀ v : B, {j : Fin r // j ≠ σ v.1.2} :=
                fun c v ↦
                  if hne : c v.1 ≠ σ v.1.2 then ⟨c v.1, hne⟩
                  else ⟨⟨((σ v.1.2).val + 1) % r, Nat.mod_lt _ (by omega)⟩, by
                    intro hEq
                    have hval := congrArg Fin.val hEq
                    dsimp only at hval
                    have hlt := (σ v.1.2).isLt
                    by_cases hwrap : (σ v.1.2).val + 1 < r
                    · rw [Nat.mod_eq_of_lt hwrap] at hval; omega
                    · have : (σ v.1.2).val + 1 = r := by omega
                      rw [this, Nat.mod_self] at hval; omega⟩
              have hinj : Set.InjOn Φ
                  ((allAgree.filter (fun c ↦ badSet σ c F₀ = B) : Finset _) : Set _) := by
                intro c₁ hc₁ c₂ hc₂ hΦ
                have h1 := mem_filter.mp hc₁
                have h2 := mem_filter.mp hc₂
                have hag1 : AgreeOn c₀ c₁ F₀ := (mem_filter.mp h1.1).2.1
                have hag2 : AgreeOn c₀ c₂ F₀ := (mem_filter.mp h2.1).2.1
                ext v
                by_cases hvF : v ∈ F₀
                · rw [← hag1.apply hvF, ← hag2.apply hvF]
                · by_cases hvB : v ∈ B
                  · have hv1 : c₁ v ≠ σ v.2 := by
                      have : v ∈ badSet σ c₁ F₀ := h1.2.symm ▸ hvB
                      exact (mem_badSet_iff.mp this).2
                    have hv2 : c₂ v ≠ σ v.2 := by
                      have : v ∈ badSet σ c₂ F₀ := h2.2.symm ▸ hvB
                      exact (mem_badSet_iff.mp this).2
                    have hsub := congrArg Subtype.val (congrFun hΦ ⟨v, hvB⟩)
                    dsimp only [Φ] at hsub
                    split_ifs at hsub
                    exact congrArg Fin.val hsub
                  · have hc1v : c₁ v = σ v.2 := by
                      by_contra hne
                      exact hvB (h1.2 ▸ mem_badSet_iff.mpr ⟨hvF, hne⟩)
                    have hc2v : c₂ v = σ v.2 := by
                      by_contra hne
                      exact hvB (h2.2 ▸ mem_badSet_iff.mpr ⟨hvF, hne⟩)
                    rw [hc1v, hc2v]
              have hcard_target :
                  Fintype.card (∀ v : B, {j : Fin r // j ≠ σ v.1.2}) = (r - 1) ^ B.card := by
                rw [Fintype.card_pi]
                have hterm : ∀ v : B, Fintype.card {j : Fin r // j ≠ σ v.1.2} = r - 1 := by
                  intro v
                  rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
                simp_rw [hterm]
                rw [Finset.prod_const, card_univ, Fintype.card_coe]
              calc (allAgree.filter (fun c ↦ badSet σ c F₀ = B)).card
                  ≤ Fintype.card (∀ v : B, {j : Fin r // j ≠ σ v.1.2}) := by
                    simpa only [card_univ] using Finset.card_le_card_of_injOn Φ
                      (fun _ _ ↦ mem_univ _) hinj
                _ = (r - 1) ^ B.card := hcard_target
            have hcast_le : ((allAgree.filter (fun c ↦ badSet σ c F₀ = B)).card : ℝ≥0∞) ≤
                (((r - 1 : ℕ) : ℝ≥0∞)) ^ B.card := by
              exact_mod_cast hfiber_le
            have hcancel : (((r - 1 : ℕ) : ℝ≥0∞)) ^ B.card *
                ((((r - 1 : ℕ) : ℝ≥0∞))⁻¹) ^ B.card = 1 := by
              rw [← mul_pow,
                ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top _),
                one_pow]
            calc ((allAgree.filter (fun c ↦ badSet σ c F₀ = B)).card : ℝ≥0∞) *
                    ((((r ^ (r * (s - 1)) : ℕ) : ℝ≥0∞))⁻¹ * (((r - 1 : ℕ) : ℝ≥0∞)⁻¹) ^ B.card)
                ≤ (((r - 1 : ℕ) : ℝ≥0∞)) ^ B.card *
                    ((((r ^ (r * (s - 1)) : ℕ) : ℝ≥0∞))⁻¹ * (((r - 1 : ℕ) : ℝ≥0∞)⁻¹) ^ B.card) := by
                  gcongr
              _ = (((r ^ (r * (s - 1)) : ℕ) : ℝ≥0∞))⁻¹ *
                    ((((r - 1 : ℕ) : ℝ≥0∞)) ^ B.card * ((((r - 1 : ℕ) : ℝ≥0∞))⁻¹) ^ B.card) := by
                  ring
              _ = (((r ^ (r * (s - 1)) : ℕ) : ℝ≥0∞))⁻¹ := by rw [hcancel, mul_one]
        _ = (goodBadSets.card : ℝ≥0∞) * (((r ^ (r * (s - 1)) : ℕ) : ℝ≥0∞))⁻¹ := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hfin : (goodBadSets.card : ℝ≥0∞) * (((r ^ (r * (s - 1)) : ℕ) : ℝ≥0∞))⁻¹ ≠ ⊤ := by
      refine ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ?_
      simp only [ne_eq, ENNReal.inv_eq_top, Nat.cast_eq_zero, pow_eq_zero_iff']
      omega
    have hreal := ENNReal.toReal_mono hfin henn
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, Nat.cast_pow, ← div_eq_mul_inv] at hreal
    have hcast_good : (goodBadSets.card : ℝ) ≤ ((1 + s * (s - 1) / 2 : ℝ) ^ r) := by
      have h1 : (goodBadSets.card : ℝ) ≤ (((1 + s * (s - 1) / 2) ^ r : ℕ) : ℝ) :=
        Nat.cast_le.mpr hgood_card
      have heven : 2 ∣ s * (s - 1) := by
        rcases Nat.even_or_odd s with ⟨m, hm⟩ | ⟨m, hm⟩
        · exact ⟨m * (s - 1), by rw [hm]; ring⟩
        · have : s - 1 = 2 * m := by omega
          exact ⟨s * m, by rw [this]; ring⟩
      have hdiv : ((s * (s - 1) / 2 : ℕ) : ℝ) = (s : ℝ) * ((s : ℝ) - 1) / 2 := by
        rw [Nat.cast_div heven (by norm_num), Nat.cast_mul, Nat.cast_sub (by omega),
          Nat.cast_one, Nat.cast_ofNat]
      simpa [Nat.cast_pow, Nat.cast_add, hdiv] using h1
    exact hreal.trans (div_le_div_of_nonneg_right hcast_good (by positivity))
  · have hno_ext : ¬ ∃ cStar : Fin s × Fin r → Fin r,
        IsNoRainbowColoring (cycleBlockHypergraph r s) cStar ∧ AgreeOn c₀ cStar F₀ := by
      rintro ⟨cStar, hStar, hagree⟩
      obtain ⟨σ, hσ⟩ := unique_noRainbowColoring_cycleBlockHypergraph hr hs hStar
      apply hcov
      rw [coversAllParts_iff]
      intro i
      obtain ⟨v, hvF, hcv⟩ := isCandidatePair_iff.mp hcand (σ i)
      have hv2 : v.2 = i := σ.injective (by rw [← hσ v, ← hagree.apply hvF, hcv])
      exact ⟨v.1, hv2 ▸ hvF⟩
    rw [randLocalSearchPMF_eq_zero_of_no_extension hcand hno_ext]
    simp only [ENNReal.toReal_zero]
    have hs1 : (0 : ℝ) ≤ (s : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr hs
      linarith
    positivity

end UpperBoundAndBarriers

section PublicRefutations

/-- Canonical transversal seed subset `{(0, 0), ..., (0, r - 1)}` in `Fin s × Fin r`. -/
def canonTransversalSeed (r s : ℕ) (hs : 1 ≤ s) : Finset (Fin s × Fin r) :=
  Finset.univ.image fun i : Fin r ↦ (⟨0, by omega⟩, i)

/-- Properties of `canonTransversalSeed r s hs`: candidate pair for `canonBlockColoring` with
cardinality `r`. -/
theorem canonTransversalSeed_spec {r s : ℕ} (hs : 1 ≤ s) :
    IsCandidatePair (canonBlockColoring r s) (canonTransversalSeed r s hs) ∧
      (canonTransversalSeed r s hs).card = r := by
  refine ⟨isCandidatePair_iff.mpr fun i ↦
    ⟨(⟨0, by omega⟩, i), mem_image_of_mem _ (mem_univ i), canonBlockColoring_apply r s _⟩, ?_⟩
  rw [canonTransversalSeed, card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
    card_univ, Fintype.card_fin]

/-- **Public Case-2 Refutation of Lemma 4 (`lem:localSearch`, `main.tex:348–350`) at `r = 4`:**
for `H = cycleBlockHypergraph 4 7` (`n = 28` vertices, `|F₀| = 4 = r`, satisfying both the literal
`|F| = 4` text and the intended `|F| = r`), `H` admits a no-rainbow `4`-coloring agreeing with
`c₀` on `F₀`, yet for EVERY valid edge selector `sel` and EVERY step budget `k : ℕ`,
`Pr[RandLocalSearch = true] < (2 / 4)^28`. -/
theorem refute_lemma_localSearch_r4 :
    ∃ (H : TauCeti.UniformHypergraph 4 (Fin 7 × Fin 4))
      (c₀ : Fin 7 × Fin 4 → Fin 4) (F₀ : Finset (Fin 7 × Fin 4)),
      Fintype.card (Fin 7 × Fin 4) = 28 ∧
      IsCandidatePair c₀ F₀ ∧ F₀.card = 4 ∧
      (∃ cStar, IsNoRainbowColoring H cStar ∧ AgreeOn c₀ cStar F₀) ∧
      ∀ sel, IsValidEdgeSelector H sel → ∀ k : ℕ,
        (randLocalSearchPMF H sel (by omega) k c₀ F₀ true).toReal <
          (2 / (4 : ℝ)) ^ Fintype.card (Fin 7 × Fin 4) := by
  let H := cycleBlockHypergraph 4 7
  let c₀ := canonBlockColoring 4 7
  let F₀ := canonTransversalSeed 4 7 (by omega)
  have hspec := canonTransversalSeed_spec (r := 4) (s := 7) (by omega)
  refine ⟨H, c₀, F₀, by decide, hspec.1, hspec.2,
    ⟨c₀, isNoRainbowColoring_canonBlockColoring (by omega) (by omega), agreeOn_refl _ _⟩, ?_⟩
  intro sel hsel k
  have hle := randLocalSearchPMF_cycleBlock_le (r := 4) (s := 7) (hr := by omega)
    (hs := by omega) hsel k hspec.1 hspec.2
  refine hle.trans_lt ?_
  have hcard : Fintype.card (Fin 7 × Fin 4) = 28 := by decide
  rw [hcard]
  norm_num

/-- **Public Case-2 Refutation of Lemma 4 (`lem:localSearch`, `main.tex:348–350`) at `r = 3`:**
for `H = cycleBlockHypergraph 3 6` (`n = 18` vertices, `|F₀| = 3 = r`), `Pr[RandLocalSearch = true]`
is strictly smaller than `(2 / 3)^18` for EVERY valid selector `sel` and EVERY step budget `k`. -/
theorem refute_lemma_localSearch_r3 :
    ∃ (H : TauCeti.UniformHypergraph 3 (Fin 6 × Fin 3))
      (c₀ : Fin 6 × Fin 3 → Fin 3) (F₀ : Finset (Fin 6 × Fin 3)),
      Fintype.card (Fin 6 × Fin 3) = 18 ∧
      IsCandidatePair c₀ F₀ ∧ F₀.card = 3 ∧
      (∃ cStar, IsNoRainbowColoring H cStar ∧ AgreeOn c₀ cStar F₀) ∧
      ∀ sel, IsValidEdgeSelector H sel → ∀ k : ℕ,
        (randLocalSearchPMF H sel (by omega) k c₀ F₀ true).toReal <
          (2 / (3 : ℝ)) ^ Fintype.card (Fin 6 × Fin 3) := by
  let H := cycleBlockHypergraph 3 6
  let c₀ := canonBlockColoring 3 6
  let F₀ := canonTransversalSeed 3 6 (by omega)
  have hspec := canonTransversalSeed_spec (r := 3) (s := 6) (by omega)
  refine ⟨H, c₀, F₀, by decide, hspec.1, hspec.2,
    ⟨c₀, isNoRainbowColoring_canonBlockColoring (by omega) (by omega), agreeOn_refl _ _⟩, ?_⟩
  intro sel hsel k
  have hle := randLocalSearchPMF_cycleBlock_le (r := 3) (s := 6) (hr := by omega)
    (hs := by omega) hsel k hspec.1 hspec.2
  refine hle.trans_lt ?_
  have hcard : Fintype.card (Fin 6 × Fin 3) = 18 := by decide
  rw [hcard]
  norm_num

/-- Helper bounding the sum of per-seed `randLocalSearchPMF` probabilities over any list of
`r`-element candidate seeds on `cycleBlockHypergraph r s`. -/
private theorem sum_seeds_cycleBlock_le {r s : ℕ} (hr : 3 ≤ r) (hs : 2 ≤ s)
    {sel : (Fin s × Fin r → Fin r) → Finset (Fin s × Fin r) → Option (Finset (Fin s × Fin r))}
    (hsel : IsValidEdgeSelector (cycleBlockHypergraph r s) sel) (k : ℕ)
    (seeds : List ((Fin s × Fin r → Fin r) × Finset (Fin s × Fin r)))
    (hseeds : ∀ p ∈ seeds, IsCandidatePair p.1 p.2 ∧ p.2.card = r)
    {M : ℕ} (hcount : (seeds.filter fun p ↦ decide (CoversAllParts p.2)).length ≤ M) :
    (seeds.map fun p ↦
      (randLocalSearchPMF (cycleBlockHypergraph r s) sel (by omega) k p.1 p.2 true).toReal).sum ≤
      (M : ℝ) * (((1 + s * (s - 1) / 2 : ℝ) ^ r) / ((r : ℝ) ^ (r * (s - 1)))) := by
  classical
  set B : ℝ := ((1 + s * (s - 1) / 2 : ℝ) ^ r) / ((r : ℝ) ^ (r * (s - 1)))
  have hs1 : (0 : ℝ) ≤ (s : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr hs
    linarith
  have hB_nonneg : 0 ≤ B := by positivity
  have hind : ∀ l : List ((Fin s × Fin r → Fin r) × Finset (Fin s × Fin r)),
      (∀ p ∈ l, IsCandidatePair p.1 p.2 ∧ p.2.card = r) →
      (l.map fun p ↦
        (randLocalSearchPMF (cycleBlockHypergraph r s) sel (by omega) k p.1 p.2 true).toReal).sum ≤
      ((l.filter fun p ↦ decide (CoversAllParts p.2)).length : ℝ) * B := by
    intro l hl
    induction l with
    | nil => simp
    | cons p ps ih =>
      have hp := hl p (List.mem_cons_self ..)
      have hps := ih fun q hq ↦ hl q (List.mem_cons_of_mem p hq)
      simp only [List.map_cons, List.sum_cons, List.filter_cons]
      by_cases hcov : CoversAllParts p.2
      · simp only [decide_eq_true hcov, ↓reduceIte, List.length_cons, Nat.cast_add, Nat.cast_one,
          add_mul, one_mul]
        have hple : (randLocalSearchPMF (cycleBlockHypergraph r s) sel (by omega) k
            p.1 p.2 true).toReal ≤ B :=
          randLocalSearchPMF_cycleBlock_le (hr := hr) (hs := hs) hsel k hp.1 hp.2
        linarith
      · simp only [decide_eq_false hcov, Bool.false_eq_true, ↓reduceIte]
        have hno_ext : ¬ ∃ cStar : Fin s × Fin r → Fin r,
            IsNoRainbowColoring (cycleBlockHypergraph r s) cStar ∧ AgreeOn p.1 cStar p.2 := by
          rintro ⟨cStar, hStar, hagree⟩
          obtain ⟨σ, hσ⟩ := unique_noRainbowColoring_cycleBlockHypergraph hr hs hStar
          apply hcov
          rw [coversAllParts_iff]
          intro i
          obtain ⟨v, hvF, hcv⟩ := isCandidatePair_iff.mp hp.1 (σ i)
          have hv2 : v.2 = i := σ.injective (by rw [← hσ v, ← hagree.apply hvF, hcv])
          exact ⟨v.1, hv2 ▸ hvF⟩
        rw [randLocalSearchPMF_eq_zero_of_no_extension hp.1 hno_ext, ENNReal.toReal_zero, zero_add]
        exact hps
  exact (hind seeds hseeds).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcount) hB_nonneg)

/-- Number of transversal `r`-subsets of `Fin s × Fin r` is at most `s ^ r`. -/
private theorem card_transversal_subsets (r s : ℕ) :
    (((Finset.univ : Finset (Fin s × Fin r)).powersetCard r).filter
      fun F ↦ CoversAllParts F).card ≤ s ^ r := by
  classical
  let Φ : (Fin r → Fin s) → Finset (Fin s × Fin r) :=
    fun f ↦ Finset.univ.image fun i : Fin r ↦ (f i, i)
  have hsub : ((Finset.univ : Finset (Fin s × Fin r)).powersetCard r).filter
      (fun F ↦ CoversAllParts F) ⊆ Finset.univ.image Φ := by
    intro F hF
    rw [mem_filter, mem_powersetCard] at hF
    obtain ⟨⟨-, hcard⟩, hcov⟩ := hF
    choose f hf using coversAllParts_iff.mp hcov
    refine mem_image.mpr ⟨f, mem_univ f, ?_⟩
    have hle : Φ f ⊆ F := by
      intro x hx
      obtain ⟨i, -, rfl⟩ := mem_image.mp hx
      exact hf i
    have hinj : Function.Injective (fun i : Fin r ↦ (f i, i)) :=
      fun _ _ h ↦ (Prod.mk.inj h).2
    exact eq_of_subset_of_card_le hle (by
      rw [hcard, card_image_of_injective _ hinj, card_univ, Fintype.card_fin])
  calc (((Finset.univ : Finset (Fin s × Fin r)).powersetCard r).filter
          fun F ↦ CoversAllParts F).card
      ≤ (Finset.univ.image Φ).card := card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin r → Fin s)).card := card_image_le
    _ = s ^ r := by simp [Fintype.card_pi]

/-- Elementary exponential bound: `1 / 2 < 1 - Real.exp (-2)`. -/
private theorem half_lt_one_sub_exp_neg_two : (1 / 2 : ℝ) < 1 - Real.exp (-2) := by
  have he : (2 : ℝ) < Real.exp 1 := by
    have h3 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h3
    norm_num at h3
    linarith
  have he2 : (4 : ℝ) < Real.exp 2 := by
    have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    rw [this]
    nlinarith
  have hneg : Real.exp (-2) < 1 / 4 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 2) (by norm_num)]
    linarith
  linarith

/-- **Public Case-2 Refutation of Theorem 2 (`main.tex:376–379`) at `r = 4`:**
on `H = cycleBlockHypergraph 4 15` (`n = 60` vertices) with `α = 2 > 1`, `H` admits a no-rainbow
`4`-coloring, yet `RandNRC` with `T = ⌈2 · (4 / 2)^60⌉` outer trials succeeds with probability
strictly less than `1 - exp (-2)` for EVERY valid selector `sel`, EVERY step budget `k : ℕ`, and
BOTH `canonSeeds` and `allSeeds`. -/
theorem refute_theorem_randNRC_r4 :
    ∃ (H : TauCeti.UniformHypergraph 4 (Fin 15 × Fin 4)),
      HasNoRainbowColoring H ∧ (1 : ℝ) < 2 ∧
      let T := Nat.ceil ((2 : ℝ) * ((4 : ℝ) / 2) ^ Fintype.card (Fin 15 × Fin 4))
      ∀ sel, IsValidEdgeSelector H sel → ∀ k : ℕ,
        (randNRCPMF H sel (by omega) k (canonSeeds _ 4 (by omega)) T true).toReal <
          1 - Real.exp (-2) ∧
        (randNRCPMF H sel (by omega) k (allSeeds _ 4 (by omega)) T true).toReal <
          1 - Real.exp (-2) := by
  classical
  let H := cycleBlockHypergraph 4 15
  refine ⟨H, hasNoRainbowColoring_cycleBlockHypergraph (by omega) (by omega), by norm_num, ?_⟩
  intro T sel hsel k
  have hcard : Fintype.card (Fin 15 × Fin 4) = 60 := by decide
  have hT_eq : T = 2 ^ 61 := by
    dsimp only [T]
    rw [hcard]
    have hval : (2 : ℝ) * ((4 : ℝ) / 2) ^ 60 = ((2 ^ 61 : ℕ) : ℝ) := by norm_num
    rw [hval, Nat.ceil_natCast]
  have hcanon_cnt :
      ((canonSeeds (Fin 15 × Fin 4) 4 (by omega)).filter
        fun p ↦ decide (CoversAllParts p.2)).length ≤ 15 ^ 4 := by
    rw [length_filter_canonSeeds_eq]
    exact card_transversal_subsets 4 15
  have hall_cnt :
      ((allSeeds (Fin 15 × Fin 4) 4 (by omega)).filter
        fun p ↦ decide (CoversAllParts p.2)).length ≤ Nat.factorial 4 * 15 ^ 4 :=
    (length_filter_allSeeds_le _ _).trans
      (Nat.mul_le_mul_left _ (card_transversal_subsets 4 15))
  have hcanon_le :
      (randNRCPMF H sel (by omega) k (canonSeeds _ 4 (by omega)) T true).toReal ≤
        (T : ℝ) * ((15 ^ 4 : ℕ) : ℝ) *
          (((1 + 15 * (15 - 1) / 2 : ℝ) ^ 4) / ((4 : ℝ) ^ (4 * (15 - 1)))) := by
    have h1 := randNRCPMF_true_toReal_le H sel (by omega) k (canonSeeds _ 4 (by omega)) T
    have h2 := sum_seeds_cycleBlock_le (r := 4) (s := 15) (by omega) (by omega) hsel k
      (canonSeeds _ 4 (by omega)) (fun p hp ↦ mem_canonSeeds_spec (by omega) hp) hcanon_cnt
    have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg T))
    simpa [mul_assoc] using h3
  have hall_le :
      (randNRCPMF H sel (by omega) k (allSeeds _ 4 (by omega)) T true).toReal ≤
        (T : ℝ) * ((Nat.factorial 4 * 15 ^ 4 : ℕ) : ℝ) *
          (((1 + 15 * (15 - 1) / 2 : ℝ) ^ 4) / ((4 : ℝ) ^ (4 * (15 - 1)))) := by
    have h1 := randNRCPMF_true_toReal_le H sel (by omega) k (allSeeds _ 4 (by omega)) T
    have h2 := sum_seeds_cycleBlock_le (r := 4) (s := 15) (by omega) (by omega) hsel k
      (allSeeds _ 4 (by omega)) (fun p hp ↦ mem_allSeeds_spec (by omega) hp) hall_cnt
    have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg T))
    simpa [mul_assoc] using h3
  have hhalf := half_lt_one_sub_exp_neg_two
  constructor
  · refine hcanon_le.trans_lt (lt_trans ?_ hhalf)
    rw [hT_eq]
    norm_num
  · refine hall_le.trans_lt (lt_trans ?_ hhalf)
    rw [hT_eq]
    norm_num [Nat.factorial]

/-- **Public Case-2 Refutation of Theorem 2 (`main.tex:376–379`) at `r = 3`:**
on `H = cycleBlockHypergraph 3 14` (`n = 42` vertices) with `α = 2 > 1`, `H` admits a no-rainbow
`3`-coloring, yet `RandNRC` with `T = ⌈2 · (3 / 2)^42⌉` outer trials succeeds with probability
strictly less than `1 - exp (-2)` for EVERY valid selector `sel`, EVERY step budget `k : ℕ`, and
BOTH `canonSeeds` and `allSeeds`. -/
theorem refute_theorem_randNRC_r3 :
    ∃ (H : TauCeti.UniformHypergraph 3 (Fin 14 × Fin 3)),
      HasNoRainbowColoring H ∧ (1 : ℝ) < 2 ∧
      let T := Nat.ceil ((2 : ℝ) * ((3 : ℝ) / 2) ^ Fintype.card (Fin 14 × Fin 3))
      ∀ sel, IsValidEdgeSelector H sel → ∀ k : ℕ,
        (randNRCPMF H sel (by omega) k (canonSeeds _ 3 (by omega)) T true).toReal <
          1 - Real.exp (-2) ∧
        (randNRCPMF H sel (by omega) k (allSeeds _ 3 (by omega)) T true).toReal <
          1 - Real.exp (-2) := by
  classical
  let H := cycleBlockHypergraph 3 14
  refine ⟨H, hasNoRainbowColoring_cycleBlockHypergraph (by omega) (by omega), by norm_num, ?_⟩
  intro T sel hsel k
  have hcard : Fintype.card (Fin 14 × Fin 3) = 42 := by decide
  have hT_le : (T : ℝ) ≤ (2 : ℝ) * ((3 : ℝ) / 2) ^ 42 + 1 := by
    dsimp only [T]
    rw [hcard]
    exact (Nat.ceil_lt_add_one (by positivity)).le
  have hcanon_cnt :
      ((canonSeeds (Fin 14 × Fin 3) 3 (by omega)).filter
        fun p ↦ decide (CoversAllParts p.2)).length ≤ 14 ^ 3 := by
    rw [length_filter_canonSeeds_eq]
    exact card_transversal_subsets 3 14
  have hall_cnt :
      ((allSeeds (Fin 14 × Fin 3) 3 (by omega)).filter
        fun p ↦ decide (CoversAllParts p.2)).length ≤ Nat.factorial 3 * 14 ^ 3 :=
    (length_filter_allSeeds_le _ _).trans
      (Nat.mul_le_mul_left _ (card_transversal_subsets 3 14))
  have hcanon_le :
      (randNRCPMF H sel (by omega) k (canonSeeds _ 3 (by omega)) T true).toReal ≤
        ((2 : ℝ) * ((3 : ℝ) / 2) ^ 42 + 1) * ((14 ^ 3 : ℕ) : ℝ) *
          (((1 + 14 * (14 - 1) / 2 : ℝ) ^ 3) / ((3 : ℝ) ^ (3 * (14 - 1)))) := by
    have h1 := randNRCPMF_true_toReal_le H sel (by omega) k (canonSeeds _ 3 (by omega)) T
    have h2 := sum_seeds_cycleBlock_le (r := 3) (s := 14) (by omega) (by omega) hsel k
      (canonSeeds _ 3 (by omega)) (fun p hp ↦ mem_canonSeeds_spec (by omega) hp) hcanon_cnt
    have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg T))
    have h4 : (T : ℝ) * (((14 ^ 3 : ℕ) : ℝ) *
          (((1 + 14 * (14 - 1) / 2 : ℝ) ^ 3) / ((3 : ℝ) ^ (3 * (14 - 1))))) ≤
        ((2 : ℝ) * ((3 : ℝ) / 2) ^ 42 + 1) * (((14 ^ 3 : ℕ) : ℝ) *
          (((1 + 14 * (14 - 1) / 2 : ℝ) ^ 3) / ((3 : ℝ) ^ (3 * (14 - 1))))) :=
      mul_le_mul_of_nonneg_right hT_le (by positivity)
    linarith
  have hall_le :
      (randNRCPMF H sel (by omega) k (allSeeds _ 3 (by omega)) T true).toReal ≤
        ((2 : ℝ) * ((3 : ℝ) / 2) ^ 42 + 1) * ((Nat.factorial 3 * 14 ^ 3 : ℕ) : ℝ) *
          (((1 + 14 * (14 - 1) / 2 : ℝ) ^ 3) / ((3 : ℝ) ^ (3 * (14 - 1)))) := by
    have h1 := randNRCPMF_true_toReal_le H sel (by omega) k (allSeeds _ 3 (by omega)) T
    have h2 := sum_seeds_cycleBlock_le (r := 3) (s := 14) (by omega) (by omega) hsel k
      (allSeeds _ 3 (by omega)) (fun p hp ↦ mem_allSeeds_spec (by omega) hp) hall_cnt
    have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg T))
    have h4 : (T : ℝ) * (((Nat.factorial 3 * 14 ^ 3 : ℕ) : ℝ) *
          (((1 + 14 * (14 - 1) / 2 : ℝ) ^ 3) / ((3 : ℝ) ^ (3 * (14 - 1))))) ≤
        ((2 : ℝ) * ((3 : ℝ) / 2) ^ 42 + 1) * (((Nat.factorial 3 * 14 ^ 3 : ℕ) : ℝ) *
          (((1 + 14 * (14 - 1) / 2 : ℝ) ^ 3) / ((3 : ℝ) ^ (3 * (14 - 1))))) :=
      mul_le_mul_of_nonneg_right hT_le (by positivity)
    linarith
  have hhalf := half_lt_one_sub_exp_neg_two
  constructor
  · refine hcanon_le.trans_lt (lt_trans ?_ hhalf)
    norm_num
  · refine hall_le.trans_lt (lt_trans ?_ hhalf)
    norm_num [Nat.factorial]

/-- **Formalization Note witness (literal `for i = 1 to n - r` off-by-one at `main.tex:316`):**
on the edgeless `4`-uniform hypergraph on `Fin 4` (`n = r = 4`), every bijective coloring is a
no-rainbow `4`-coloring, yet `randLocalSearchLiteralPMF` executes `4 - 4 = 0` loop iterations and
returns `true` with probability `0 < (2 / 4)^4`. -/
theorem refute_lemma_localSearch_literal_offByOne :
    ∃ (H : TauCeti.UniformHypergraph 4 (Fin 4)) (c₀ : Fin 4 → Fin 4) (F₀ : Finset (Fin 4)),
      IsCandidatePair c₀ F₀ ∧ F₀.card = 4 ∧
      (∃ cStar, IsNoRainbowColoring H cStar ∧ AgreeOn c₀ cStar F₀) ∧
      ∀ sel, (randLocalSearchLiteralPMF H sel (by omega) c₀ F₀ true).toReal = 0 ∧
        (randLocalSearchLiteralPMF H sel (by omega) c₀ F₀ true).toReal <
          (2 / (4 : ℝ)) ^ Fintype.card (Fin 4) := by
  let H := TauCeti.UniformHypergraph.empty 4 (Fin 4)
  refine ⟨H, id, Finset.univ, isCandidatePair_iff.mpr fun i ↦ ⟨i, mem_univ i, rfl⟩, by decide,
    ⟨id, isNoRainbowColoring_iff.mpr ⟨Function.surjective_id, fun h ↦ by
      obtain ⟨e, he, _⟩ := inducesRainbowEdge_iff.mp h
      simp [H] at he⟩, agreeOn_refl _ _⟩, ?_⟩
  intro sel
  have h0 : randLocalSearchLiteralPMF H sel (by omega) id Finset.univ true = 0 :=
    randLocalSearchLiteralPMF_eq_zero_of_card_le H sel (by omega) id Finset.univ (by decide)
  rw [h0, ENNReal.toReal_zero]
  refine ⟨rfl, ?_⟩
  norm_num

/-- **Formalization Note witness (unsoundness of commented-out condition at `main.tex:212`):**
replacing Line 321 (`∀ e ∈ E, |e ∩ F| ≠ r - 1`) with the commented-out check
`∀ e ∈ E, IsRainbowEdge c e → |e ∩ F| ≤ r - 2` produces false positives: there exists a
`3`-uniform hypergraph `H` on `Fin 6` and candidate pair `(c, F)` such that no rainbow edge lies
in `F` and every rainbow edge has `|e ∩ F| ≤ 1`, yet `H` admits NO no-rainbow `3`-coloring
agreeing with `c` on `F`. -/
theorem exists_unsound_modified_line321 :
    ∃ (H : TauCeti.UniformHypergraph 3 (Fin 6)) (c : Fin 6 → Fin 3) (F : Finset (Fin 6)),
      IsCandidatePair c F ∧ F.card = 3 ∧
      ¬ InducesRainbowEdgeIn H c F ∧
      (∀ e ∈ H.edges, IsRainbowEdge c e → (e ∩ F).card ≤ 1) ∧
      ¬ ∃ cStar : Fin 6 → Fin 3, IsNoRainbowColoring H cStar ∧ AgreeOn c cStar F := by
  let e1 : Finset (Fin 6) := {0, 1, 3}
  let e2 : Finset (Fin 6) := {0, 2, 3}
  let e3 : Finset (Fin 6) := {0, 1, 4}
  let e4 : Finset (Fin 6) := {1, 2, 4}
  let e5 : Finset (Fin 6) := {0, 2, 5}
  let e6 : Finset (Fin 6) := {1, 2, 5}
  let e7 : Finset (Fin 6) := {3, 4, 5}
  let E : Finset (Finset (Fin 6)) := {e1, e2, e3, e4, e5, e6, e7}
  let H : TauCeti.UniformHypergraph 3 (Fin 6) :=
    ⟨E, fun e he ↦ by
      simp only [E, mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide⟩
  let c : Fin 6 → Fin 3 := ![0, 1, 2, 0, 1, 2]
  let F : Finset (Fin 6) := {0, 1, 2}
  have hcand : IsCandidatePair c F := isCandidatePair_iff.mpr fun i ↦ by
    fin_cases i
    · exact ⟨0, by decide, rfl⟩
    · exact ⟨1, by decide, rfl⟩
    · exact ⟨2, by decide, rfl⟩
  refine ⟨H, c, F, hcand, by decide, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨e, he, -, hsub⟩ := inducesRainbowEdgeIn_iff.mp h
    simp only [H, E, mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (hsub (by decide : (3 : Fin 6) ∈ e1)) (by decide)
    · exact absurd (hsub (by decide : (3 : Fin 6) ∈ e2)) (by decide)
    · exact absurd (hsub (by decide : (4 : Fin 6) ∈ e3)) (by decide)
    · exact absurd (hsub (by decide : (4 : Fin 6) ∈ e4)) (by decide)
    · exact absurd (hsub (by decide : (5 : Fin 6) ∈ e5)) (by decide)
    · exact absurd (hsub (by decide : (5 : Fin 6) ∈ e6)) (by decide)
    · exact absurd (hsub (by decide : (3 : Fin 6) ∈ e7)) (by decide)
  · intro e he hrb
    rw [isRainbowEdge_iff] at hrb
    simp only [H, E, mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso; obtain ⟨v, hv, hcv⟩ := hrb 2; fin_cases v <;> simp [e1, c] at hv hcv
    · exfalso; obtain ⟨v, hv, hcv⟩ := hrb 1; fin_cases v <;> simp [e2, c] at hv hcv
    · exfalso; obtain ⟨v, hv, hcv⟩ := hrb 2; fin_cases v <;> simp [e3, c] at hv hcv
    · exfalso; obtain ⟨v, hv, hcv⟩ := hrb 0; fin_cases v <;> simp [e4, c] at hv hcv
    · exfalso; obtain ⟨v, hv, hcv⟩ := hrb 1; fin_cases v <;> simp [e5, c] at hv hcv
    · exfalso; obtain ⟨v, hv, hcv⟩ := hrb 0; fin_cases v <;> simp [e6, c] at hv hcv
    · decide
  · rintro ⟨cStar, hStar, hagree⟩
    have hno := hStar.not_inducesRainbowEdge
    have hc0 : cStar 0 = 0 := (hagree.apply (by decide : (0 : Fin 6) ∈ F)).symm
    have hc1 : cStar 1 = 1 := (hagree.apply (by decide : (1 : Fin 6) ∈ F)).symm
    have hc2 : cStar 2 = 2 := (hagree.apply (by decide : (2 : Fin 6) ∈ F)).symm
    have hc3 : cStar 3 = 0 := by
      have hne2 : cStar 3 ≠ 2 := fun h3 ↦ hno (inducesRainbowEdge_iff.mpr
        ⟨e1, by simp [H, E], isRainbowEdge_iff.mpr fun i ↦ by
          fin_cases i
          · exact ⟨0, by decide, hc0⟩
          · exact ⟨1, by decide, hc1⟩
          · exact ⟨3, by decide, h3⟩⟩)
      have hne1 : cStar 3 ≠ 1 := fun h3 ↦ hno (inducesRainbowEdge_iff.mpr
        ⟨e2, by simp [H, E], isRainbowEdge_iff.mpr fun i ↦ by
          fin_cases i
          · exact ⟨0, by decide, hc0⟩
          · exact ⟨3, by decide, h3⟩
          · exact ⟨2, by decide, hc2⟩⟩)
      match h3 : cStar 3 with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => exact absurd h3 hne1
      | ⟨2, _⟩ => exact absurd h3 hne2
    have hc4 : cStar 4 = 1 := by
      have hne2 : cStar 4 ≠ 2 := fun h4 ↦ hno (inducesRainbowEdge_iff.mpr
        ⟨e3, by simp [H, E], isRainbowEdge_iff.mpr fun i ↦ by
          fin_cases i
          · exact ⟨0, by decide, hc0⟩
          · exact ⟨1, by decide, hc1⟩
          · exact ⟨4, by decide, h4⟩⟩)
      have hne0 : cStar 4 ≠ 0 := fun h4 ↦ hno (inducesRainbowEdge_iff.mpr
        ⟨e4, by simp [H, E], isRainbowEdge_iff.mpr fun i ↦ by
          fin_cases i
          · exact ⟨4, by decide, h4⟩
          · exact ⟨1, by decide, hc1⟩
          · exact ⟨2, by decide, hc2⟩⟩)
      match h4 : cStar 4 with
      | ⟨0, _⟩ => exact absurd h4 hne0
      | ⟨1, _⟩ => rfl
      | ⟨2, _⟩ => exact absurd h4 hne2
    have hc5 : cStar 5 = 2 := by
      have hne1 : cStar 5 ≠ 1 := fun h5 ↦ hno (inducesRainbowEdge_iff.mpr
        ⟨e5, by simp [H, E], isRainbowEdge_iff.mpr fun i ↦ by
          fin_cases i
          · exact ⟨0, by decide, hc0⟩
          · exact ⟨5, by decide, h5⟩
          · exact ⟨2, by decide, hc2⟩⟩)
      have hne0 : cStar 5 ≠ 0 := fun h5 ↦ hno (inducesRainbowEdge_iff.mpr
        ⟨e6, by simp [H, E], isRainbowEdge_iff.mpr fun i ↦ by
          fin_cases i
          · exact ⟨5, by decide, h5⟩
          · exact ⟨1, by decide, hc1⟩
          · exact ⟨2, by decide, hc2⟩⟩)
      match h5 : cStar 5 with
      | ⟨0, _⟩ => exact absurd h5 hne0
      | ⟨1, _⟩ => exact absurd h5 hne1
      | ⟨2, _⟩ => rfl
    refine hno (inducesRainbowEdge_iff.mpr ⟨e7, by simp [H, E], isRainbowEdge_iff.mpr fun i ↦ ?_⟩)
    fin_cases i
    · exact ⟨3, by decide, hc3⟩
    · exact ⟨4, by decide, hc4⟩
    · exact ⟨5, by decide, hc5⟩

/-- Joint non-vacuity witness for the standing and local hypotheses of `cycleBlockHypergraph` and
the refutation theorems: `cycleBlockHypergraph 4 7` has nonempty edge set, valid edge selector,
and a no-rainbow `4`-coloring agreeing with its canonical transversal seed of size `4`. -/
theorem exists_nonvacuous_cycleBlock_standing_hyps :
    ∃ (H : TauCeti.UniformHypergraph 4 (Fin 7 × Fin 4))
      (c₀ : Fin 7 × Fin 4 → Fin 4) (F₀ : Finset (Fin 7 × Fin 4))
      (sel : (Fin 7 × Fin 4 → Fin 4) → Finset (Fin 7 × Fin 4) →
        Option (Finset (Fin 7 × Fin 4))),
      H.edges.Nonempty ∧ IsValidEdgeSelector H sel ∧
      IsCandidatePair c₀ F₀ ∧ F₀.card = 4 ∧
      IsNoRainbowColoring H c₀ := by
  let H := cycleBlockHypergraph 4 7
  let c₀ := canonBlockColoring 4 7
  let F₀ := canonTransversalSeed 4 7 (by omega)
  have hspec := canonTransversalSeed_spec (r := 4) (s := 7) (by omega)
  have he : ({(0, 0), (1, 0), (2, 0), (3, 0)} : Finset (Fin 7 × Fin 4)) ∈ H.edges := by
    rw [mem_cycleBlockHypergraph_edges]
    exact ⟨by decide, isCycleBlockEdge_iff.mpr (Or.inl (by decide))⟩
  exact ⟨H, c₀, F₀, defaultEdgeSelector H, ⟨_, he⟩, isValidEdgeSelector_defaultEdgeSelector H,
    hspec.1, hspec.2, isNoRainbowColoring_canonBlockColoring (by omega) (by omega)⟩

end PublicRefutations

end Papers.arxiv_2104_02103
