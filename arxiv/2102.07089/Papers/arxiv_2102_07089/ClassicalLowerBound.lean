module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jackson Morris, Fang Song, "Simple vertex
   coloring algorithms", arXiv:2102.07089, https://arxiv.org/abs/2102.07089. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_07089.TranscriptFiber

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Sqrt
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Classical Lower Bounds for `2Δ`-Coloring (`arXiv:2102.07089` §3, Corollary 1)

This module proves the unconditional classical query lower bounds in the combined pair/neighbor
graph query model:

1. The Monte Carlo lower bound (Assadi–Chen–Khanna 2019, Lemma 5.6, cited in the proof of
   Corollary 1): any randomized algorithm making at most `n √n / 400000` queries fails to return
   a valid `2Δ`-coloring with probability at least `1 / 4` on some `n`-vertex graph of maximum
   degree `Δ = ⌊√(n / 3)⌋` (for `n ≥ 120000`).
2. Corollary 1 (`cor:lvlb`): any Las Vegas algorithm returning a valid `2Δ`-coloring requires
   `Ω(n √n)` queries in expectation (both quantitatively with explicit constant `1 / 2000000`
   and in the paper's asymptotic `o(n √n)` contradiction form).

## Main results

* `Papers.arxiv_2102_07089.deterministic_twoDelta_coloring_lower_bound`: distributional failure
  lower bound on `HardInst d` for deterministic adaptive query strategies.
* `Papers.arxiv_2102_07089.monteCarlo_twoDelta_coloring_lower_bound`: unconditional proof of
  Assadi–Chen–Khanna (2019) Lemma 5.6 via Yao's minimax principle.
* `Papers.arxiv_2102_07089.lasVegas_twoDelta_coloring_lower_bound`: quantitative Corollary 1
  (`≥ n √n / 2000000` expected queries).
* `Papers.arxiv_2102_07089.lasVegas_twoDelta_coloring_no_sub_n_sqrt_n`: asymptotic Corollary 1
  matching the proof in `arXiv:2102.07089` Section 3.
-/

public section

namespace Papers.arxiv_2102_07089

open Finset MeasureTheory

/-! ### Part A: Leaf Validity Ratio Bound on Exact Product Fibers -/

/-- Removing vertices incident to `D` from `crossMonoPairs h3m c p₁ p₂` removes at most
`2 * (d + 2) * D.card` pairs when `c` is valid on the base cliques. -/
private theorem card_unmatched_crossMonoPairs_ge {n d : ℕ}
    (h3m : 3 * ((d + 2) * (d + 1)) ≤ n) (c : Fin n → Fin (2 * (d + 2)))
    (hc : IsBaseCliqueValid h3m c) (p₁ p₂ : Fin 3)
    (D : Finset (PartVert d × PartVert d)) :
    (crossMonoPairs h3m c p₁ p₂).card - 2 * (d + 2) * D.card ≤
      ((crossMonoPairs h3m c p₁ p₂).filter fun xy =>
        ∀ q ∈ D, q.1 ≠ xy.1 ∧ q.2 ≠ xy.2).card := by
  let P := crossMonoPairs h3m c p₁ p₂
  let badL := P.filter fun xy => xy.1 ∈ D.image Prod.fst
  let badR := P.filter fun xy => xy.2 ∈ D.image Prod.snd
  have hsub : P \ (badL ∪ badR) ⊆ P.filter fun xy => ∀ q ∈ D, q.1 ≠ xy.1 ∧ q.2 ≠ xy.2 := by
    intro xy hxy
    rw [mem_sdiff, mem_union] at hxy
    rw [mem_filter]
    refine ⟨hxy.1, fun q hq => ⟨?_, ?_⟩⟩
    · intro heq; exact hxy.2 (Or.inl (mem_filter.mpr ⟨hxy.1, mem_image.mpr ⟨q, hq, heq⟩⟩))
    · intro heq; exact hxy.2 (Or.inr (mem_filter.mpr ⟨hxy.1, mem_image.mpr ⟨q, hq, heq⟩⟩))
  have hdeg_color : ∀ (p : Fin 3) (γ : Fin (2 * (d + 2))),
      (univ.filter fun y : PartVert d => c (activeVert h3m (p, y)) = γ).card ≤ d + 2 := by
    intro p γ
    have hinj : Set.InjOn (Prod.fst : PartVert d → Fin (d + 2))
        ((univ.filter fun y : PartVert d => c (activeVert h3m (p, y)) = γ) : Set (PartVert d)) := by
      intro y₁ hy₁ y₂ hy₂ hcl
      simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hy₁ hy₂
      rcases y₁ with ⟨cl₁, r₁⟩; rcases y₂ with ⟨cl₂, r₂⟩
      dsimp only at hcl; subst hcl
      by_contra hne
      exact hc p cl₁ r₁ r₂ (fun h => hne (by subst h; rfl)) (hy₁.trans hy₂.symm)
    calc (univ.filter fun y : PartVert d => c (activeVert h3m (p, y)) = γ).card
        ≤ (univ : Finset (Fin (d + 2))).card :=
          card_le_card_of_injOn Prod.fst (fun _ _ => mem_univ _) hinj
      _ = d + 2 := by simp
  have hbadL : badL.card ≤ (d + 2) * D.card := by
    have hfib := Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := badL)
      (t := D.image Prod.fst) (fun xy hxy => (mem_filter.mp hxy).2)
    rw [hfib]
    calc ∑ x ∈ D.image Prod.fst, (badL.filter fun xy => xy.1 = x).card
        ≤ ∑ _x ∈ D.image Prod.fst, (d + 2) := by
          refine sum_le_sum fun x _ => ?_
          have hsub' : (badL.filter fun xy => xy.1 = x) ⊆
              ({x} ×ˢ univ.filter fun y : PartVert d =>
                c (activeVert h3m (p₂, y)) = c (activeVert h3m (p₁, x))) := by
            intro xy hxy
            simp only [badL, mem_filter] at hxy
            have hmono := mem_crossMonoPairs.mp hxy.1.1
            simp only [mem_product, mem_singleton, mem_filter, mem_univ, true_and]
            exact ⟨hxy.2, hxy.2 ▸ hmono.symm⟩
          calc (badL.filter fun xy => xy.1 = x).card
              ≤ _ := card_le_card hsub'
            _ = (univ.filter fun y : PartVert d =>
                  c (activeVert h3m (p₂, y)) = c (activeVert h3m (p₁, x))).card := by
                rw [card_product, card_singleton, one_mul]
            _ ≤ d + 2 := hdeg_color p₂ _
      _ = (D.image Prod.fst).card * (d + 2) := by rw [sum_const, smul_eq_mul]
      _ ≤ D.card * (d + 2) := Nat.mul_le_mul_right _ card_image_le
      _ = (d + 2) * D.card := Nat.mul_comm _ _
  have hbadR : badR.card ≤ (d + 2) * D.card := by
    have hfib := Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (s := badR)
      (t := D.image Prod.snd) (fun xy hxy => (mem_filter.mp hxy).2)
    rw [hfib]
    calc ∑ y ∈ D.image Prod.snd, (badR.filter fun xy => xy.2 = y).card
        ≤ ∑ _y ∈ D.image Prod.snd, (d + 2) := by
          refine sum_le_sum fun y _ => ?_
          have hsub' : (badR.filter fun xy => xy.2 = y) ⊆
              ((univ.filter fun x : PartVert d =>
                c (activeVert h3m (p₁, x)) = c (activeVert h3m (p₂, y))) ×ˢ {y}) := by
            intro xy hxy
            simp only [badR, mem_filter] at hxy
            have hmono := mem_crossMonoPairs.mp hxy.1.1
            simp only [mem_product, mem_singleton, mem_filter, mem_univ, true_and]
            exact ⟨hxy.2 ▸ hmono, hxy.2⟩
          calc (badR.filter fun xy => xy.2 = y).card
              ≤ _ := card_le_card hsub'
            _ = (univ.filter fun x : PartVert d =>
                  c (activeVert h3m (p₁, x)) = c (activeVert h3m (p₂, y))).card := by
                rw [card_product, card_singleton, mul_one]
            _ ≤ d + 2 := hdeg_color p₁ _
      _ = (D.image Prod.snd).card * (d + 2) := by rw [sum_const, smul_eq_mul]
      _ ≤ D.card * (d + 2) := Nat.mul_le_mul_right _ card_image_le
      _ = (d + 2) * D.card := Nat.mul_comm _ _
  have h1 := card_le_card hsub
  have h2 := le_card_sdiff (badL ∪ badR) P
  have h3 := card_union_le badL badR
  have h2d : 2 * (d + 2) * D.card = (d + 2) * D.card + (d + 2) * D.card := by ring
  change P.card - 2 * (d + 2) * D.card ≤ (P.filter _).card
  omega

/-- Leaf validity ratio bound on a single bijection factor. -/
private theorem validPerms_avoid_ratio {d B : ℕ} (hd : 50 ≤ d)
    (D N M : Finset (PartVert d × PartVert d))
    (hdisj : ∀ p ∈ M, ∀ q ∈ D, q.1 ≠ p.1 ∧ q.2 ≠ p.2)
    (hM : (d + 2) * (d + 1) * (d + 2) / 6 ≤ M.card)
    (hN : N.card ≤ B) (hB : 48 * B ≤ (d + 2) * (d + 1) * (d + 2)) :
    (d + 2) * ((validPerms D N).filter fun σ => ∀ p ∈ M, σ p.1 ≠ p.2).card ≤
      12 * (validPerms D N).card := by
  classical
  let m : ℕ := (d + 2) * (d + 1)
  have hm_pos : 0 < m := by positivity
  have hcard_α : Fintype.card (PartVert d) = m := card_partVert d
  have hsw := card_validPerms_avoid_le D N M hdisj
  rw [hcard_α] at hsw
  have hM_mul : m * (d + 2) ≤ 12 * (M.card - 2 * N.card) := by
    have hM' : m * (d + 2) / 6 ≤ M.card := hM
    have hB' : 48 * B ≤ m * (d + 2) := hB
    have h20le : 20 ≤ m * (d + 2) := by
      have hm_ge : 52 * 51 ≤ (d + 2) * (d + 1) := by nlinarith
      have : 20 ≤ (d + 2) * (d + 1) * (d + 2) := by nlinarith
      exact this
    omega
  have hmain : m * (d + 2) *
      ((validPerms D N).filter fun σ => ∀ p ∈ M, σ p.1 ≠ p.2).card ≤
      12 * m * (validPerms D N).card := by
    calc m * (d + 2) * _
        ≤ 12 * (M.card - 2 * N.card) * _ := Nat.mul_le_mul_right _ hM_mul
      _ = 12 * ((M.card - 2 * N.card) * _) := by ring
      _ ≤ 12 * (m * (validPerms D N).card) := Nat.mul_le_mul_left 12 hsw
      _ = 12 * m * (validPerms D N).card := by ring
  have hmul : m * ((d + 2) * ((validPerms D N).filter fun σ => ∀ p ∈ M, σ p.1 ≠ p.2).card) ≤
      m * (12 * (validPerms D N).card) := by linarith
  exact Nat.le_of_mul_le_mul_left hmul hm_pos

/-- **Leaf validity ratio bound**: on any fiber `fiberSet ts` with `totalDiscovered ≤ m / 12` and
`|N01| + |N12| + |N20| ≤ B` (where `d ≥ 50` and `48 * B ≤ m * (d + 2)`), any fixed coloring `c`
is valid on at most `12 / (d + 2)` of the instances in `fiberSet ts`. -/
private theorem card_fiberSet_valid_le {n d B : ℕ}
    (h3m : 3 * ((d + 2) * (d + 1)) ≤ n) (hd : 50 ≤ d)
    (ts : TranscriptState d) (c : Fin n → Fin (2 * (d + 2)))
    [DecidablePred fun I : HardInst d => IsValidColoring (hardGraph h3m I) c]
    (hD : ts.totalDiscovered ≤ (d + 2) * (d + 1) / 12)
    (hN : ts.N01.card + ts.N12.card + ts.N20.card ≤ B)
    (hB : 48 * B ≤ (d + 2) * (d + 1) * (d + 2)) :
    (d + 2) * ((fiberSet ts).filter fun I => IsValidColoring (hardGraph h3m I) c).card ≤
      12 * (fiberSet ts).card := by
  classical
  by_cases hbase : IsBaseCliqueValid h3m c
  · let m : ℕ := (d + 2) * (d + 1)
    let M01 := (crossMonoPairs h3m c 0 1).filter fun xy =>
      ∀ q ∈ ts.D01, q.1 ≠ xy.1 ∧ q.2 ≠ xy.2
    let M12 := (crossMonoPairs h3m c 1 2).filter fun xy =>
      ∀ q ∈ ts.D12, q.1 ≠ xy.1 ∧ q.2 ≠ xy.2
    let M20 := (crossMonoPairs h3m c 2 0).filter fun xy =>
      ∀ q ∈ ts.D20, q.1 ≠ xy.1 ∧ q.2 ≠ xy.2
    have hcs := crossMonoPairs_sum_ge h3m c hbase
    have hu01 : (crossMonoPairs h3m c 0 1).card - 2 * (d + 2) * ts.D01.card ≤ M01.card :=
      card_unmatched_crossMonoPairs_ge h3m c hbase 0 1 ts.D01
    have hu12 : (crossMonoPairs h3m c 1 2).card - 2 * (d + 2) * ts.D12.card ≤ M12.card :=
      card_unmatched_crossMonoPairs_ge h3m c hbase 1 2 ts.D12
    have hu20 : (crossMonoPairs h3m c 2 0).card - 2 * (d + 2) * ts.D20.card ≤ M20.card :=
      card_unmatched_crossMonoPairs_ge h3m c hbase 2 0 ts.D20
    have hDtot : ts.D01.card + ts.D12.card + ts.D20.card ≤ m / 12 := by
      rwa [← TranscriptState.totalDiscovered_eq]
    have hsumM : m * (d + 2) / 2 ≤ M01.card + M12.card + M20.card := by
      have hmD : 12 * (ts.D01.card + ts.D12.card + ts.D20.card) ≤ m := by omega
      have h1 : (crossMonoPairs h3m c 0 1).card ≤ M01.card + 2 * (d + 2) * ts.D01.card := by omega
      have h2 : (crossMonoPairs h3m c 1 2).card ≤ M12.card + 2 * (d + 2) * ts.D12.card := by omega
      have h3 : (crossMonoPairs h3m c 2 0).card ≤ M20.card + 2 * (d + 2) * ts.D20.card := by omega
      have hge1 : 3 * m * (d - 1) ≤
          4 * (M01.card + M12.card + M20.card) +
          8 * (d + 2) * (ts.D01.card + ts.D12.card + ts.D20.card) := by
        have hcs' : 3 * m * (d - 1) ≤
            4 * ((crossMonoPairs h3m c 0 1).card + (crossMonoPairs h3m c 1 2).card +
              (crossMonoPairs h3m c 2 0).card) := hcs
        have hmul_sum : 8 * (d + 2) * (ts.D01.card + ts.D12.card + ts.D20.card) =
            4 * (2 * (d + 2) * ts.D01.card) + 4 * (2 * (d + 2) * ts.D12.card) +
            4 * (2 * (d + 2) * ts.D20.card) := by ring
        linarith
      have h24 : 24 * (d + 2) * (ts.D01.card + ts.D12.card + ts.D20.card) ≤ 2 * m * (d + 2) := by
        have hmul := Nat.mul_le_mul_left (2 * (d + 2)) hmD
        have heq1 : 2 * (d + 2) * (12 * (ts.D01.card + ts.D12.card + ts.D20.card)) =
            24 * (d + 2) * (ts.D01.card + ts.D12.card + ts.D20.card) := by ring
        have heq2 : 2 * (d + 2) * m = 2 * m * (d + 2) := by ring
        linarith
      have h9 : 6 * (m * (d + 2)) + 2 * (m * (d + 2)) ≤ 9 * m * (d - 1) := by
        zify [show 1 ≤ d by omega]
        nlinarith
      have hge3 : 9 * m * (d - 1) ≤
          12 * (M01.card + M12.card + M20.card) +
          24 * (d + 2) * (ts.D01.card + ts.D12.card + ts.D20.card) := by linarith
      have h6m : 6 * (m * (d + 2)) ≤ 12 * (M01.card + M12.card + M20.card) := by linarith
      omega
    have hbig : m * (d + 2) / 6 ≤ M01.card ∨ m * (d + 2) / 6 ≤ M12.card ∨
        m * (d + 2) / 6 ≤ M20.card := by omega
    rcases hbig with h01 | h12 | h20
    · have hle_filt : ((fiberSet ts).filter fun I => IsValidColoring (hardGraph h3m I) c).card ≤
          ((fiberSet ts).filter fun I => ∀ p ∈ M01, I.π01 p.1 ≠ p.2).card :=
        card_le_card fun I hI => by
          rw [mem_filter] at hI ⊢
          refine ⟨hI.1, fun p hp hπ => ?_⟩
          have hmono := mem_crossMonoPairs.mp ((filter_subset _ _) hp)
          refine (isValidColoring_iff.mp hI.2) (activeVert h3m (0, p.1)) (activeVert h3m (1, p.2))
            ?_ hmono
          rw [hardGraph_adj_iff, decodeVert_activeVert, decodeVert_activeVert]
          dsimp only; rw [hardAdjActive_iff]
          exact Or.inr (Or.inl ⟨rfl, rfl, hπ⟩)
      have hfac := card_fiberSet_filter_π01 ts (fun σ => ∀ p ∈ M01, σ p.1 ≠ p.2)
      rw [hfac] at hle_filt
      have hrat := validPerms_avoid_ratio hd ts.D01 ts.N01 M01
        (fun p hp => (mem_filter.mp hp).2) h01 (by omega) hB
      calc (d + 2) * ((fiberSet ts).filter fun I => IsValidColoring (hardGraph h3m I) c).card
          ≤ (d + 2) * (((validPerms ts.D01 ts.N01).filter fun σ => ∀ p ∈ M01, σ p.1 ≠ p.2).card *
              (validPerms ts.D12 ts.N12).card * (validPerms ts.D20 ts.N20).card *
              (slotPerms ts).card) := Nat.mul_le_mul_left _ hle_filt
        _ = ((d + 2) * ((validPerms ts.D01 ts.N01).filter fun σ => ∀ p ∈ M01, σ p.1 ≠ p.2).card) *
            ((validPerms ts.D12 ts.N12).card * (validPerms ts.D20 ts.N20).card *
              (slotPerms ts).card) := by ring
        _ ≤ (12 * (validPerms ts.D01 ts.N01).card) *
            ((validPerms ts.D12 ts.N12).card * (validPerms ts.D20 ts.N20).card *
              (slotPerms ts).card) := Nat.mul_le_mul_right _ hrat
        _ = 12 * (fiberSet ts).card := by rw [card_fiberSet]; ring
    · have hle_filt : ((fiberSet ts).filter fun I => IsValidColoring (hardGraph h3m I) c).card ≤
          ((fiberSet ts).filter fun I => ∀ p ∈ M12, I.π12 p.1 ≠ p.2).card :=
        card_le_card fun I hI => by
          rw [mem_filter] at hI ⊢
          refine ⟨hI.1, fun p hp hπ => ?_⟩
          have hmono := mem_crossMonoPairs.mp ((filter_subset _ _) hp)
          refine (isValidColoring_iff.mp hI.2) (activeVert h3m (1, p.1)) (activeVert h3m (2, p.2))
            ?_ hmono
          rw [hardGraph_adj_iff, decodeVert_activeVert, decodeVert_activeVert]
          dsimp only; rw [hardAdjActive_iff]
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hπ⟩)))
      have hfac := card_fiberSet_filter_π12 ts (fun σ => ∀ p ∈ M12, σ p.1 ≠ p.2)
      rw [hfac] at hle_filt
      have hrat := validPerms_avoid_ratio hd ts.D12 ts.N12 M12
        (fun p hp => (mem_filter.mp hp).2) h12 (by omega) hB
      calc (d + 2) * ((fiberSet ts).filter fun I => IsValidColoring (hardGraph h3m I) c).card
          ≤ (d + 2) * ((validPerms ts.D01 ts.N01).card *
              ((validPerms ts.D12 ts.N12).filter fun σ => ∀ p ∈ M12, σ p.1 ≠ p.2).card *
              (validPerms ts.D20 ts.N20).card * (slotPerms ts).card) :=
                Nat.mul_le_mul_left _ hle_filt
        _ = ((d + 2) * ((validPerms ts.D12 ts.N12).filter fun σ => ∀ p ∈ M12, σ p.1 ≠ p.2).card) *
            ((validPerms ts.D01 ts.N01).card * (validPerms ts.D20 ts.N20).card *
              (slotPerms ts).card) := by ring
        _ ≤ (12 * (validPerms ts.D12 ts.N12).card) *
            ((validPerms ts.D01 ts.N01).card * (validPerms ts.D20 ts.N20).card *
              (slotPerms ts).card) := Nat.mul_le_mul_right _ hrat
        _ = 12 * (fiberSet ts).card := by rw [card_fiberSet]; ring
    · have hle_filt : ((fiberSet ts).filter fun I => IsValidColoring (hardGraph h3m I) c).card ≤
          ((fiberSet ts).filter fun I => ∀ p ∈ M20, I.π20 p.1 ≠ p.2).card :=
        card_le_card fun I hI => by
          rw [mem_filter] at hI ⊢
          refine ⟨hI.1, fun p hp hπ => ?_⟩
          have hmono := mem_crossMonoPairs.mp ((filter_subset _ _) hp)
          refine (isValidColoring_iff.mp hI.2) (activeVert h3m (2, p.1)) (activeVert h3m (0, p.2))
            ?_ hmono
          rw [hardGraph_adj_iff, decodeVert_activeVert, decodeVert_activeVert]
          dsimp only; rw [hardAdjActive_iff]
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hπ⟩)))))
      have hfac := card_fiberSet_filter_π20 ts (fun σ => ∀ p ∈ M20, σ p.1 ≠ p.2)
      rw [hfac] at hle_filt
      have hrat := validPerms_avoid_ratio hd ts.D20 ts.N20 M20
        (fun p hp => (mem_filter.mp hp).2) h20 (by omega) hB
      calc (d + 2) * ((fiberSet ts).filter fun I => IsValidColoring (hardGraph h3m I) c).card
          ≤ (d + 2) * ((validPerms ts.D01 ts.N01).card * (validPerms ts.D12 ts.N12).card *
              ((validPerms ts.D20 ts.N20).filter fun σ => ∀ p ∈ M20, σ p.1 ≠ p.2).card *
              (slotPerms ts).card) := Nat.mul_le_mul_left _ hle_filt
        _ = ((d + 2) * ((validPerms ts.D20 ts.N20).filter fun σ => ∀ p ∈ M20, σ p.1 ≠ p.2).card) *
            ((validPerms ts.D01 ts.N01).card * (validPerms ts.D12 ts.N12).card *
              (slotPerms ts).card) := by ring
        _ ≤ (12 * (validPerms ts.D20 ts.N20).card) *
            ((validPerms ts.D01 ts.N01).card * (validPerms ts.D12 ts.N12).card *
              (slotPerms ts).card) := Nat.mul_le_mul_right _ hrat
        _ = 12 * (fiberSet ts).card := by rw [card_fiberSet]; ring
  · have hemp : ((fiberSet ts).filter fun I => IsValidColoring (hardGraph h3m I) c) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun I hI => hbase ((mem_filter.mp hI).2.isBaseCliqueValid)
    simp [hemp]

/-! ### Part B: Per-Step Light Discovery Bounds -/

/-- Per-step light neighbor hit bound: for every step `k`,
`(d + 2) * #{I | isLightNbrHit k I} ≤ 4 * |HardInst d|`. -/
private theorem card_isLightNbrHit_le {n d : ℕ} {α : Type*}
    (h3m : 3 * ((d + 2) * (d + 1)) ≤ n) (S : QueryStrategy n α) (k : ℕ)
    [DecidablePred fun I : HardInst d => isLightNbrHit h3m S k I] :
    (d + 2) * (univ.filter fun I : HardInst d => isLightNbrHit h3m S k I).card ≤
      4 * Fintype.card (HardInst d) := by
  classical
  let Tset : Finset (QueryHistory n) := univ.image fun I : HardInst d =>
    runTranscript S (hardOracle h3m I) k
  have hpart_hit := Finset.card_eq_sum_card_fiberwise
    (f := fun I : HardInst d => runTranscript S (hardOracle h3m I) k)
    (s := univ.filter fun I : HardInst d => isLightNbrHit h3m S k I)
    (t := Tset) (fun I _ => mem_image.mpr ⟨I, mem_univ _, rfl⟩)
  have hpart_all := Finset.card_eq_sum_card_fiberwise
    (f := fun I : HardInst d => runTranscript S (hardOracle h3m I) k)
    (s := (univ : Finset (HardInst d)))
    (t := Tset) (fun I _ => mem_image.mpr ⟨I, mem_univ _, rfl⟩)
  rw [hpart_hit, ← card_univ, hpart_all, mul_sum, mul_sum]
  refine sum_le_sum fun H hH => ?_
  obtain ⟨I₀, _, rfl⟩ := mem_image.mp hH
  set ts := stateOfHistory h3m (runTranscript S (hardOracle h3m I₀) k)
  have hfib_eq : (univ.filter fun I : HardInst d =>
      runTranscript S (hardOracle h3m I) k = runTranscript S (hardOracle h3m I₀) k) =
      fiberSet ts := by
    ext I; simp only [mem_filter, mem_univ, true_and]
    exact runTranscript_eq_iff_mem_fiberSet h3m S k I₀ I
  rw [hfib_eq]
  have hhit_eq : ((univ.filter fun I : HardInst d => isLightNbrHit h3m S k I).filter fun I =>
      runTranscript S (hardOracle h3m I) k = runTranscript S (hardOracle h3m I₀) k) =
      (fiberSet ts).filter fun I => isLightNbrHit h3m S k I := by
    ext I; simp only [mem_filter, mem_univ, true_and, ← hfib_eq]; tauto
  rw [hhit_eq]
  cases hS : S (runTranscript S (hardOracle h3m I₀) k) with
  | inl _ =>
    have hemp : ((fiberSet ts).filter fun I => isLightNbrHit h3m S k I) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun I hI => by
        rw [mem_filter, isLightNbrHit_iff] at hI
        have htr := (runTranscript_eq_iff_mem_fiberSet h3m S k I₀ I).mpr hI.1
        obtain ⟨_, _, _, _, hS', _⟩ := hI.2
        rw [htr, hS] at hS'; cases hS'
    simp [hemp]
  | inr q =>
    cases q with
    | pair u v =>
      have hemp : ((fiberSet ts).filter fun I => isLightNbrHit h3m S k I) = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun I hI => by
          rw [mem_filter, isLightNbrHit_iff] at hI
          have htr := (runTranscript_eq_iff_mem_fiberSet h3m S k I₀ I).mpr hI.1
          obtain ⟨_, _, _, _, hS', _⟩ := hI.2
          rw [htr, hS] at hS'; cases hS'
      simp [hemp]
    | neighbor v j =>
      cases hv : decodeVert h3m v with
      | none =>
        have hemp : ((fiberSet ts).filter fun I => isLightNbrHit h3m S k I) = ∅ :=
          eq_empty_iff_forall_notMem.mpr fun I hI => by
            rw [mem_filter, isLightNbrHit_iff] at hI
            have htr := (runTranscript_eq_iff_mem_fiberSet h3m S k I₀ I).mpr hI.1
            obtain ⟨v', j', a', _, hS', hv', _⟩ := hI.2
            rw [htr, hS] at hS'; cases hS'
            rw [hv] at hv'; cases hv'
        simp [hemp]
      | some a =>
        by_cases hj : j.val < d + 2
        · let j' : Fin (d + 2) := ⟨j.val, hj⟩
          by_cases hcond : j' ∉ ts.slotQ a ∧ (ts.slotQ a).card < (d + 2) / 2
          · have hfilt : ((fiberSet ts).filter fun I => isLightNbrHit h3m S k I) =
                ((fiberSet ts).filter fun I => d ≤ (I.slot a j').val) := by
              ext I; simp only [mem_filter]
              constructor
              · rintro ⟨hI, hhit⟩
                rw [isLightNbrHit_iff] at hhit
                have htr := (runTranscript_eq_iff_mem_fiberSet h3m S k I₀ I).mpr hI
                obtain ⟨v', j'', a', hj'', hS', hv', _, _, hdle⟩ := hhit
                rw [htr, hS] at hS'; cases hS'
                rw [hv] at hv'; cases hv'
                exact ⟨hI, hdle⟩
              · rintro ⟨hI, hhit⟩
                have htr := (runTranscript_eq_iff_mem_fiberSet h3m S k I₀ I).mpr hI
                refine ⟨hI, (isLightNbrHit_iff h3m S k I).mpr
                  ⟨v, j, a, hj, by rw [htr, hS], hv, by rw [htr]; exact hcond.1,
                    by rw [htr]; exact hcond.2, hhit⟩⟩
            rw [hfilt]
            have hsw := card_slot_hit_le (ts.slotQ a) (ts.slotVal a) j' hcond.1
            have hfac := card_fiberSet_filter_slot ts a (fun τ => d ≤ (τ j').val)
            have hhalf : d + 2 ≤ 2 * (d + 2 - (ts.slotQ a).card) := by omega
            have hslot_pos : 0 < (slotPermsAt ts a).card := by
              have hI₀_mem : I₀ ∈ fiberSet ts :=
                (runTranscript_eq_iff_mem_fiberSet h3m S k I₀ I₀).mp rfl
              rw [mem_fiberSet, mem_slotPerms] at hI₀_mem
              exact Finset.card_pos.mpr ⟨I₀.slot a, hI₀_mem.2.2.2 a⟩
            have hsw' : (d + 2) * ((slotPermsAt ts a).filter fun τ => d ≤ (τ j').val).card ≤
                4 * (slotPermsAt ts a).card := by
              have heq_f : ((slotPermsAt ts a).filter fun τ => d ≤ (τ j').val) =
                  univ.filter fun τ : Equiv.Perm (Fin (d + 2)) =>
                    (∀ r ∈ ts.slotQ a, τ r = ts.slotVal a r) ∧ d ≤ (τ j').val := by
                ext τ; simp [mem_slotPermsAt]
              have heq_all : slotPermsAt ts a =
                  univ.filter fun τ : Equiv.Perm (Fin (d + 2)) =>
                    ∀ r ∈ ts.slotQ a, τ r = ts.slotVal a r := by
                ext τ; simp [mem_slotPermsAt]
              rw [heq_f, heq_all]
              calc (d + 2) * _ ≤ 2 * (d + 2 - (ts.slotQ a).card) * _ := Nat.mul_le_mul_right _ hhalf
                _ = 2 * ((d + 2 - (ts.slotQ a).card) * _) := by ring
                _ ≤ 2 * (2 * _) := Nat.mul_le_mul_left 2 hsw
                _ = 4 * _ := by ring
            have hmul : (slotPermsAt ts a).card *
                ((d + 2) * ((fiberSet ts).filter fun I => d ≤ (I.slot a j').val).card) ≤
                (slotPermsAt ts a).card * (4 * (fiberSet ts).card) := by
              calc (slotPermsAt ts a).card *
                    ((d + 2) * ((fiberSet ts).filter fun I => d ≤ (I.slot a j').val).card)
                  = (d + 2) * (((fiberSet ts).filter fun I => d ≤ (I.slot a j').val).card *
                      (slotPermsAt ts a).card) := by ring
                _ = (d + 2) * ((fiberSet ts).card *
                      ((slotPermsAt ts a).filter fun τ => d ≤ (τ j').val).card) := by rw [hfac]
                _ = (fiberSet ts).card *
                      ((d + 2) * ((slotPermsAt ts a).filter fun τ => d ≤ (τ j').val).card) := by
                        ring
                _ ≤ (fiberSet ts).card * (4 * (slotPermsAt ts a).card) :=
                      Nat.mul_le_mul_left _ hsw'
                _ = (slotPermsAt ts a).card * (4 * (fiberSet ts).card) := by ring
            exact Nat.le_of_mul_le_mul_left hmul hslot_pos
          · have hemp : ((fiberSet ts).filter fun I => isLightNbrHit h3m S k I) = ∅ :=
              eq_empty_iff_forall_notMem.mpr fun I hI => by
                rw [mem_filter, isLightNbrHit_iff] at hI
                have htr := (runTranscript_eq_iff_mem_fiberSet h3m S k I₀ I).mpr hI.1
                obtain ⟨v', j'', a', hj'', hS', hv', h1, h2, _⟩ := hI.2
                rw [htr, hS] at hS'; cases hS'
                rw [hv] at hv'; cases hv'
                rw [htr] at h1 h2
                exact hcond ⟨h1, h2⟩
            simp [hemp]
        · have hemp : ((fiberSet ts).filter fun I => isLightNbrHit h3m S k I) = ∅ :=
            eq_empty_iff_forall_notMem.mpr fun I hI => by
              rw [mem_filter, isLightNbrHit_iff] at hI
              have htr := (runTranscript_eq_iff_mem_fiberSet h3m S k I₀ I).mpr hI.1
              obtain ⟨v', j'', a', hj'', hS', _⟩ := hI.2
              rw [htr, hS] at hS'; cases hS'
              exact hj hj''
          simp [hemp]

/-- Per-step light pair hit bound: for `d ≥ 10` and every step `k`,
`((d + 2) * (d + 1)) * #{I | isLightPairHit k I} ≤ 3 * |HardInst d|`. -/
private theorem card_isLightPairHit_le {n d : ℕ} {α : Type*}
    (h3m : 3 * ((d + 2) * (d + 1)) ≤ n) (hd : 10 ≤ d) (S : QueryStrategy n α) (k : ℕ)
    [DecidablePred fun I : HardInst d => isLightPairHit h3m S k I] :
    ((d + 2) * (d + 1)) * (univ.filter fun I : HardInst d => isLightPairHit h3m S k I).card ≤
      3 * Fintype.card (HardInst d) := by
  classical
  let m : ℕ := (d + 2) * (d + 1)
  have hm_ge : 132 ≤ m := by dsimp only [m]; nlinarith
  let Tset : Finset (QueryHistory n) := univ.image fun I : HardInst d =>
    runTranscript S (hardOracle h3m I) k
  have hpart_hit := Finset.card_eq_sum_card_fiberwise
    (f := fun I : HardInst d => runTranscript S (hardOracle h3m I) k)
    (s := univ.filter fun I : HardInst d => isLightPairHit h3m S k I)
    (t := Tset) (fun I _ => mem_image.mpr ⟨I, mem_univ _, rfl⟩)
  have hpart_all := Finset.card_eq_sum_card_fiberwise
    (f := fun I : HardInst d => runTranscript S (hardOracle h3m I) k)
    (s := (univ : Finset (HardInst d)))
    (t := Tset) (fun I _ => mem_image.mpr ⟨I, mem_univ _, rfl⟩)
  rw [hpart_hit, ← card_univ, hpart_all, mul_sum, mul_sum]
  refine sum_le_sum fun H hH => ?_
  obtain ⟨I₀, _, rfl⟩ := mem_image.mp hH
  set ts := stateOfHistory h3m (runTranscript S (hardOracle h3m I₀) k)
  have hfib_eq : (univ.filter fun I : HardInst d =>
      runTranscript S (hardOracle h3m I) k = runTranscript S (hardOracle h3m I₀) k) =
      fiberSet ts := by
    ext I; simp only [mem_filter, mem_univ, true_and]
    exact runTranscript_eq_iff_mem_fiberSet h3m S k I₀ I
  rw [hfib_eq]
  have hhit_eq : ((univ.filter fun I : HardInst d => isLightPairHit h3m S k I).filter fun I =>
      runTranscript S (hardOracle h3m I) k = runTranscript S (hardOracle h3m I₀) k) =
      (fiberSet ts).filter fun I => isLightPairHit h3m S k I := by
    ext I; simp only [mem_filter, mem_univ, true_and, ← hfib_eq]; tauto
  rw [hhit_eq]
  have hsingle : ∀ (D N : Finset (PartVert d × PartVert d)) (x y : PartVert d),
      D.card < m / 12 →
      (∀ p ∈ D, p.1 ≠ x ∧ p.2 ≠ y) →
      (N.filter fun p => p.1 = x).card < m / 4 →
      (N.filter fun p => p.2 = y).card < m / 4 →
      m * ((validPerms D N).filter fun σ => σ x = y).card ≤ 3 * (validPerms D N).card := by
    intro D N x y hD hxy hdx hdy
    have hsw := card_validPerms_pair_hit_le D N x y (fun p hp => (hxy p hp).1)
      (fun p hp => (hxy p hp).2)
    have hcard_α : Fintype.card (PartVert d) = m := card_partVert d
    rw [hcard_α] at hsw
    have hZ_le : ((validPerms D N).filter fun σ => σ x ≠ y).card ≤ (validPerms D N).card :=
      card_le_card (filter_subset _ _)
    have hcoeff : m ≤ 3 * (m - D.card - 1 - (N.filter fun p => p.1 = x).card -
        (N.filter fun p => p.2 = y).card) := by omega
    calc m * ((validPerms D N).filter fun σ => σ x = y).card
        ≤ 3 * (m - D.card - 1 - (N.filter fun p => p.1 = x).card -
            (N.filter fun p => p.2 = y).card) *
          ((validPerms D N).filter fun σ => σ x = y).card := Nat.mul_le_mul_right _ hcoeff
      _ = 3 * ((m - D.card - 1 - (N.filter fun p => p.1 = x).card -
            (N.filter fun p => p.2 = y).card) *
          ((validPerms D N).filter fun σ => σ x = y).card) := by ring
      _ ≤ 3 * ((validPerms D N).filter fun σ => σ x ≠ y).card := Nat.mul_le_mul_left 3 hsw
      _ ≤ 3 * (validPerms D N).card := Nat.mul_le_mul_left 3 hZ_le
  have hfiber_le : ∀ (P : HardInst d → Prop) [DecidablePred P],
      (∀ I ∈ fiberSet ts, isLightPairHit h3m S k I → P I) →
      m * ((fiberSet ts).filter P).card ≤ 3 * (fiberSet ts).card →
      m * ((fiberSet ts).filter fun I => isLightPairHit h3m S k I).card ≤
        3 * (fiberSet ts).card := by
    intro P _ himp hbound
    exact (Nat.mul_le_mul_left m (card_le_card fun I hI => by
      rw [mem_filter] at hI ⊢; exact ⟨hI.1, himp I hI.1 hI.2⟩)).trans hbound
  by_cases hDtot : ts.totalDiscovered < m / 12
  · have hDsum : ts.D01.card + ts.D12.card + ts.D20.card < m / 12 := by
      rwa [← TranscriptState.totalDiscovered_eq]
    cases hS : S (runTranscript S (hardOracle h3m I₀) k) with
    | inl _ =>
      refine hfiber_le (fun _ => False) (fun I hI hh => ?_) (by simp)
      have htr := (runTranscript_eq_iff_mem_fiberSet h3m S k I₀ I).mpr hI
      obtain ⟨_, _, _, _, _, hS', _⟩ := isLightPairHit_elim h3m S k I hh
      rw [htr, hS] at hS'; cases hS'
    | inr q =>
      cases q with
      | neighbor _ _ =>
        refine hfiber_le (fun _ => False) (fun I hI hh => ?_) (by simp)
        have htr := (runTranscript_eq_iff_mem_fiberSet h3m S k I₀ I).mpr hI
        obtain ⟨_, _, _, _, _, hS', _⟩ := isLightPairHit_elim h3m S k I hh
        rw [htr, hS] at hS'; cases hS'
      | pair u v =>
        cases hu : decodeVert h3m u with
        | none =>
          refine hfiber_le (fun _ => False) (fun I hI hh => ?_) (by simp)
          have htr := (runTranscript_eq_iff_mem_fiberSet h3m S k I₀ I).mpr hI
          obtain ⟨_, _, _, _, _, hS', hu', _⟩ := isLightPairHit_elim h3m S k I hh
          rw [htr, hS] at hS'; cases hS'
          rw [hu] at hu'; cases hu'
        | some a =>
          cases hv : decodeVert h3m v with
          | none =>
            refine hfiber_le (fun _ => False) (fun I hI hh => ?_) (by simp)
            have htr := (runTranscript_eq_iff_mem_fiberSet h3m S k I₀ I).mpr hI
            obtain ⟨_, _, _, _, _, hS', _, hv', _⟩ := isLightPairHit_elim h3m S k I hh
            rw [htr, hS] at hS'; cases hS'
            rw [hv] at hv'; cases hv'
          | some b =>
            rcases a with ⟨pa, xa⟩; rcases b with ⟨pb, xb⟩
            have h01 : ∀ x y,
                (∀ I ∈ fiberSet ts, isLightPairHit h3m S k I →
                  (∀ p ∈ ts.D01, p.1 ≠ x ∧ p.2 ≠ y) ∧
                  (ts.N01.filter fun p => p.1 = x).card < m / 4 ∧
                  (ts.N01.filter fun p => p.2 = y).card < m / 4 ∧ I.π01 x = y) →
                m * ((fiberSet ts).filter fun I => isLightPairHit h3m S k I).card ≤
                  3 * (fiberSet ts).card := by
              intro x y himp
              by_cases hcond : (∀ p ∈ ts.D01, p.1 ≠ x ∧ p.2 ≠ y) ∧
                  (ts.N01.filter fun p => p.1 = x).card < m / 4 ∧
                  (ts.N01.filter fun p => p.2 = y).card < m / 4
              · refine hfiber_le (fun I => I.π01 x = y)
                  (fun I hI hh => (himp I hI hh).2.2.2) ?_
                have hfac : ((fiberSet ts).filter fun I => I.π01 x = y).card =
                    ((validPerms ts.D01 ts.N01).filter fun σ => σ x = y).card *
                    (validPerms ts.D12 ts.N12).card * (validPerms ts.D20 ts.N20).card *
                    (slotPerms ts).card := by
                  convert card_fiberSet_filter_π01 ts (fun σ => σ x = y)
                rw [hfac, card_fiberSet]
                have h1 := hsingle ts.D01 ts.N01 x y (by omega) hcond.1 hcond.2.1 hcond.2.2
                calc m * (((validPerms ts.D01 ts.N01).filter fun σ => σ x = y).card *
                      (validPerms ts.D12 ts.N12).card * (validPerms ts.D20 ts.N20).card *
                      (slotPerms ts).card)
                    = (m * ((validPerms ts.D01 ts.N01).filter fun σ => σ x = y).card) *
                      ((validPerms ts.D12 ts.N12).card * (validPerms ts.D20 ts.N20).card *
                        (slotPerms ts).card) := by ring
                  _ ≤ (3 * (validPerms ts.D01 ts.N01).card) * _ := Nat.mul_le_mul_right _ h1
                  _ = _ := by ring
              · exact hfiber_le (fun _ => False) (fun I hI hh => by
                  have h := himp I hI hh; exact hcond ⟨h.1, h.2.1, h.2.2.1⟩) (by simp)
            have h12 : ∀ x y,
                (∀ I ∈ fiberSet ts, isLightPairHit h3m S k I →
                  (∀ p ∈ ts.D12, p.1 ≠ x ∧ p.2 ≠ y) ∧
                  (ts.N12.filter fun p => p.1 = x).card < m / 4 ∧
                  (ts.N12.filter fun p => p.2 = y).card < m / 4 ∧ I.π12 x = y) →
                m * ((fiberSet ts).filter fun I => isLightPairHit h3m S k I).card ≤
                  3 * (fiberSet ts).card := by
              intro x y himp
              by_cases hcond : (∀ p ∈ ts.D12, p.1 ≠ x ∧ p.2 ≠ y) ∧
                  (ts.N12.filter fun p => p.1 = x).card < m / 4 ∧
                  (ts.N12.filter fun p => p.2 = y).card < m / 4
              · refine hfiber_le (fun I => I.π12 x = y)
                  (fun I hI hh => (himp I hI hh).2.2.2) ?_
                have hfac : ((fiberSet ts).filter fun I => I.π12 x = y).card =
                    (validPerms ts.D01 ts.N01).card *
                    ((validPerms ts.D12 ts.N12).filter fun σ => σ x = y).card *
                    (validPerms ts.D20 ts.N20).card * (slotPerms ts).card := by
                  convert card_fiberSet_filter_π12 ts (fun σ => σ x = y)
                rw [hfac, card_fiberSet]
                have h1 := hsingle ts.D12 ts.N12 x y (by omega) hcond.1 hcond.2.1 hcond.2.2
                calc m * ((validPerms ts.D01 ts.N01).card *
                      ((validPerms ts.D12 ts.N12).filter fun σ => σ x = y).card *
                      (validPerms ts.D20 ts.N20).card * (slotPerms ts).card)
                    = (m * ((validPerms ts.D12 ts.N12).filter fun σ => σ x = y).card) *
                      ((validPerms ts.D01 ts.N01).card * (validPerms ts.D20 ts.N20).card *
                        (slotPerms ts).card) := by ring
                  _ ≤ (3 * (validPerms ts.D12 ts.N12).card) * _ := Nat.mul_le_mul_right _ h1
                  _ = _ := by ring
              · exact hfiber_le (fun _ => False) (fun I hI hh => by
                  have h := himp I hI hh; exact hcond ⟨h.1, h.2.1, h.2.2.1⟩) (by simp)
            have h20 : ∀ x y,
                (∀ I ∈ fiberSet ts, isLightPairHit h3m S k I →
                  (∀ p ∈ ts.D20, p.1 ≠ x ∧ p.2 ≠ y) ∧
                  (ts.N20.filter fun p => p.1 = x).card < m / 4 ∧
                  (ts.N20.filter fun p => p.2 = y).card < m / 4 ∧ I.π20 x = y) →
                m * ((fiberSet ts).filter fun I => isLightPairHit h3m S k I).card ≤
                  3 * (fiberSet ts).card := by
              intro x y himp
              by_cases hcond : (∀ p ∈ ts.D20, p.1 ≠ x ∧ p.2 ≠ y) ∧
                  (ts.N20.filter fun p => p.1 = x).card < m / 4 ∧
                  (ts.N20.filter fun p => p.2 = y).card < m / 4
              · refine hfiber_le (fun I => I.π20 x = y)
                  (fun I hI hh => (himp I hI hh).2.2.2) ?_
                have hfac : ((fiberSet ts).filter fun I => I.π20 x = y).card =
                    (validPerms ts.D01 ts.N01).card * (validPerms ts.D12 ts.N12).card *
                    ((validPerms ts.D20 ts.N20).filter fun σ => σ x = y).card *
                    (slotPerms ts).card := by
                  convert card_fiberSet_filter_π20 ts (fun σ => σ x = y)
                rw [hfac, card_fiberSet]
                have h1 := hsingle ts.D20 ts.N20 x y (by omega) hcond.1 hcond.2.1 hcond.2.2
                calc m * ((validPerms ts.D01 ts.N01).card * (validPerms ts.D12 ts.N12).card *
                      ((validPerms ts.D20 ts.N20).filter fun σ => σ x = y).card *
                      (slotPerms ts).card)
                    = (m * ((validPerms ts.D20 ts.N20).filter fun σ => σ x = y).card) *
                      ((validPerms ts.D01 ts.N01).card * (validPerms ts.D12 ts.N12).card *
                        (slotPerms ts).card) := by ring
                  _ ≤ (3 * (validPerms ts.D20 ts.N20).card) * _ := Nat.mul_le_mul_right _ h1
                  _ = _ := by ring
              · exact hfiber_le (fun _ => False) (fun I hI hh => by
                  have h := himp I hI hh; exact hcond ⟨h.1, h.2.1, h.2.2.1⟩) (by simp)
            have helim : ∀ I ∈ fiberSet ts, isLightPairHit h3m S k I →
                (pa = 0 ∧ pb = 1 ∧ pairHitCond ts.D01 ts.N01 I.π01 xa xb) ∨
                (pa = 1 ∧ pb = 0 ∧ pairHitCond ts.D01 ts.N01 I.π01 xb xa) ∨
                (pa = 1 ∧ pb = 2 ∧ pairHitCond ts.D12 ts.N12 I.π12 xa xb) ∨
                (pa = 2 ∧ pb = 1 ∧ pairHitCond ts.D12 ts.N12 I.π12 xb xa) ∨
                (pa = 2 ∧ pb = 0 ∧ pairHitCond ts.D20 ts.N20 I.π20 xa xb) ∨
                (pa = 0 ∧ pb = 2 ∧ pairHitCond ts.D20 ts.N20 I.π20 xb xa) := by
              intro I hI hh
              have htr := (runTranscript_eq_iff_mem_fiberSet h3m S k I₀ I).mpr hI
              obtain ⟨_, u', v', a', b', hS', hu', hv', hcases⟩ := isLightPairHit_elim h3m S k I hh
              rw [htr, hS] at hS'; cases hS'
              rw [hu] at hu'; cases hu'
              rw [hv] at hv'; cases hv'
              simpa only [htr] using hcases
            fin_cases pa <;> fin_cases pb
            · refine hfiber_le (fun _ => False) (fun I hI hh => ?_) (by simp)
              have hc := helim I hI hh; simp at hc
            · exact h01 xa xb fun I hI hh => by
                have hc := helim I hI hh; simp only [pairHitCond_iff] at hc; simpa using hc
            · exact h20 xb xa fun I hI hh => by
                have hc := helim I hI hh; simp only [pairHitCond_iff] at hc; simpa using hc
            · exact h01 xb xa fun I hI hh => by
                have hc := helim I hI hh; simp only [pairHitCond_iff] at hc; simpa using hc
            · refine hfiber_le (fun _ => False) (fun I hI hh => ?_) (by simp)
              have hc := helim I hI hh; simp at hc
            · exact h12 xa xb fun I hI hh => by
                have hc := helim I hI hh; simp only [pairHitCond_iff] at hc; simpa using hc
            · exact h20 xa xb fun I hI hh => by
                have hc := helim I hI hh; simp only [pairHitCond_iff] at hc; simpa using hc
            · exact h12 xb xa fun I hI hh => by
                have hc := helim I hI hh; simp only [pairHitCond_iff] at hc; simpa using hc
            · refine hfiber_le (fun _ => False) (fun I hI hh => ?_) (by simp)
              have hc := helim I hI hh; simp at hc
  · refine hfiber_le (fun _ => False) (fun I hI hh => ?_) (by simp)
    have htr := (runTranscript_eq_iff_mem_fiberSet h3m S k I₀ I).mpr hI
    have hlt := (isLightPairHit_elim h3m S k I hh).1
    rw [htr] at hlt
    exact hDtot hlt

/-! ### Part C: Discovered-Edge Decomposition and Deterministic Lower Bound -/

/-- Every instance reaching `> m / 12` discovered cross-part edges within `B` queries accumulates
at least `m / 12` edges across light neighbor hits, light pair hits, heavy-slot endpoints
(`≤ 5 * B / (d + 2)`), and heavy-non-edge endpoints (`≤ 10 * B / m`). -/
private theorem discovered_decomp {n d B : ℕ} {α : Type*}
    (h3m : 3 * ((d + 2) * (d + 1)) ≤ n) (hd : 50 ≤ d) (S : QueryStrategy n α)
    (I : HardInst d)
    [DecidablePred fun k => isLightNbrHit h3m S k I]
    [DecidablePred fun k => isLightPairHit h3m S k I]
    (hbig : (d + 2) * (d + 1) / 12 <
      (stateOfHistory h3m (runTranscript S (hardOracle h3m I) B)).totalDiscovered) :
    (d + 2) * (d + 1) / 12 ≤
      ((range B).filter fun k => isLightNbrHit h3m S k I).card +
      ((range B).filter fun k => isLightPairHit h3m S k I).card +
      5 * B / (d + 2) + 10 * B / ((d + 2) * (d + 1)) := by
  classical
  let m : ℕ := (d + 2) * (d + 1)
  have hm_ge : 2652 ≤ m := by dsimp only [m]; nlinarith
  let tsAt : ℕ → TranscriptState d := fun k =>
    stateOfHistory h3m (runTranscript S (hardOracle h3m I) k)
  let tsB := tsAt B
  have hexK : ∃ K, m / 12 ≤ (tsAt K).totalDiscovered := ⟨B, le_of_lt hbig⟩
  let K := Nat.find hexK
  have hK_le : K ≤ B := Nat.find_min' hexK (le_of_lt hbig)
  have hK_ge : m / 12 ≤ (tsAt K).totalDiscovered := Nat.find_spec hexK
  have hlt_before : ∀ k < K, (tsAt k).totalDiscovered < m / 12 := fun k hk =>
    lt_of_not_ge (Nat.find_min hexK hk)
  let clean01 (s : TranscriptState d) := s.D01.filter fun p =>
    ((tsB.slotQ (0, p.1)).card < (d + 2) / 2) ∧ ((tsB.slotQ (1, p.2)).card < (d + 2) / 2) ∧
    ((tsB.N01.filter fun q => q.1 = p.1).card < m / 4) ∧
    ((tsB.N01.filter fun q => q.2 = p.2).card < m / 4)
  let clean12 (s : TranscriptState d) := s.D12.filter fun p =>
    ((tsB.slotQ (1, p.1)).card < (d + 2) / 2) ∧ ((tsB.slotQ (2, p.2)).card < (d + 2) / 2) ∧
    ((tsB.N12.filter fun q => q.1 = p.1).card < m / 4) ∧
    ((tsB.N12.filter fun q => q.2 = p.2).card < m / 4)
  let clean20 (s : TranscriptState d) := s.D20.filter fun p =>
    ((tsB.slotQ (2, p.1)).card < (d + 2) / 2) ∧ ((tsB.slotQ (0, p.2)).card < (d + 2) / 2) ∧
    ((tsB.N20.filter fun q => q.1 = p.1).card < m / 4) ∧
    ((tsB.N20.filter fun q => q.2 = p.2).card < m / 4)
  let cleanCount (k : ℕ) : ℕ :=
    (clean01 (tsAt k)).card + (clean12 (tsAt k)).card + (clean20 (tsAt k)).card
  have hclean_le : ∀ j ≤ K, cleanCount j ≤
      ((range j).filter fun k => isLightNbrHit h3m S k I ∨ isLightPairHit h3m S k I).card := by
    intro j hj
    induction j with
    | zero =>
      have hnil := stateOfHistory_nil_D h3m
      have h0 : tsAt 0 = stateOfHistory h3m [] := by simp [tsAt, runTranscript_zero]
      simp [cleanCount, clean01, clean12, clean20, h0, hnil.1, hnil.2.1, hnil.2.2]
    | succ j ih =>
      have hjK : j < K := by omega
      have hstep := stateOfHistory_step_clean_inc (B := B) h3m S I j (by omega) (hlt_before j hjK)
      have hih := ih (by omega)
      rw [range_add_one, filter_insert]
      by_cases hlt : cleanCount j < cleanCount (j + 1)
      · have hor : isLightNbrHit h3m S j I ∨ isLightPairHit h3m S j I := hstep.2 hlt
        simp only [hor, ↓reduceIte]
        rw [card_insert_of_notMem (by simp)]
        have hinc : cleanCount (j + 1) ≤ cleanCount j + 1 := hstep.1
        omega
      · have hle : cleanCount (j + 1) ≤ cleanCount j := by omega
        split_ifs
        · rw [card_insert_of_notMem (by simp)]; omega
        · omega
  have hcleanK : cleanCount K ≤
      ((range B).filter fun k => isLightNbrHit h3m S k I).card +
      ((range B).filter fun k => isLightPairHit h3m S k I).card := by
    have h1 := hclean_le K le_rfl
    have hsub : ((range K).filter fun k => isLightNbrHit h3m S k I ∨ isLightPairHit h3m S k I) ⊆
        ((range B).filter fun k => isLightNbrHit h3m S k I) ∪
        ((range B).filter fun k => isLightPairHit h3m S k I) := by
      intro k hk
      rw [mem_filter, mem_range] at hk
      rw [mem_union, mem_filter, mem_filter, mem_range]
      rcases hk.2 with h | h
      · exact Or.inl ⟨by omega, h⟩
      · exact Or.inr ⟨by omega, h⟩
    exact h1.trans ((card_le_card hsub).trans (card_union_le _ _))
  let heavySlot : Finset (Fin 3 × PartVert d) :=
    univ.filter fun a => (d + 2) / 2 ≤ (tsB.slotQ a).card
  let heavyN01L : Finset (PartVert d) :=
    univ.filter fun x => m / 4 ≤ (tsB.N01.filter fun p => p.1 = x).card
  let heavyN01R : Finset (PartVert d) :=
    univ.filter fun y => m / 4 ≤ (tsB.N01.filter fun p => p.2 = y).card
  let heavyN12L : Finset (PartVert d) :=
    univ.filter fun x => m / 4 ≤ (tsB.N12.filter fun p => p.1 = x).card
  let heavyN12R : Finset (PartVert d) :=
    univ.filter fun y => m / 4 ≤ (tsB.N12.filter fun p => p.2 = y).card
  let heavyN20L : Finset (PartVert d) :=
    univ.filter fun x => m / 4 ≤ (tsB.N20.filter fun p => p.1 = x).card
  let heavyN20R : Finset (PartVert d) :=
    univ.filter fun y => m / 4 ≤ (tsB.N20.filter fun p => p.2 = y).card
  have hI_mem : I ∈ fiberSet (tsAt K) :=
    (runTranscript_eq_iff_mem_fiberSet h3m S K I I).mp rfl
  rw [mem_fiberSet, mem_validPerms, mem_validPerms, mem_validPerms] at hI_mem
  have hpart_bound : ∀ (p₁ p₂ : Fin 3) (π : Equiv.Perm (PartVert d))
      (D N : Finset (PartVert d × PartVert d)),
      (∀ p ∈ D, π p.1 = p.2) →
      D.card ≤
        (D.filter fun p =>
          ((tsB.slotQ (p₁, p.1)).card < (d + 2) / 2) ∧
          ((tsB.slotQ (p₂, p.2)).card < (d + 2) / 2) ∧
          ((N.filter fun q => q.1 = p.1).card < m / 4) ∧
          ((N.filter fun q => q.2 = p.2).card < m / 4)).card +
        (heavySlot.filter fun a => a.1 = p₁).card +
        (heavySlot.filter fun a => a.1 = p₂).card +
        (univ.filter fun x => m / 4 ≤ (N.filter fun q => q.1 = x).card).card +
        (univ.filter fun y => m / 4 ≤ (N.filter fun q => q.2 = y).card).card := by
    intro p₁ p₂ π D N hDπ
    let S0 := D.filter fun p =>
      ((tsB.slotQ (p₁, p.1)).card < (d + 2) / 2) ∧
      ((tsB.slotQ (p₂, p.2)).card < (d + 2) / 2) ∧
      ((N.filter fun q => q.1 = p.1).card < m / 4) ∧
      ((N.filter fun q => q.2 = p.2).card < m / 4)
    let S1 := D.filter fun p => (d + 2) / 2 ≤ (tsB.slotQ (p₁, p.1)).card
    let S2 := D.filter fun p => (d + 2) / 2 ≤ (tsB.slotQ (p₂, p.2)).card
    let S3 := D.filter fun p => m / 4 ≤ (N.filter fun q => q.1 = p.1).card
    let S4 := D.filter fun p => m / 4 ≤ (N.filter fun q => q.2 = p.2).card
    have hcov : D ⊆ S0 ∪ S1 ∪ S2 ∪ S3 ∪ S4 := by
      intro p hp
      by_cases h1 : (tsB.slotQ (p₁, p.1)).card < (d + 2) / 2
      · by_cases h2 : (tsB.slotQ (p₂, p.2)).card < (d + 2) / 2
        · by_cases h3 : (N.filter fun q => q.1 = p.1).card < m / 4
          · by_cases h4 : (N.filter fun q => q.2 = p.2).card < m / 4
            · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _
                (mem_filter.mpr ⟨hp, h1, h2, h3, h4⟩))))
            · exact mem_union_right _ (mem_filter.mpr ⟨hp, by omega⟩)
          · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hp, by omega⟩))
        · exact mem_union_left _ (mem_union_left _ (mem_union_right _
            (mem_filter.mpr ⟨hp, by omega⟩)))
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _
          (mem_filter.mpr ⟨hp, by omega⟩))))
    have hinj1 : Set.InjOn Prod.fst (D : Set (PartVert d × PartVert d)) := by
      intro a ha b hb hfst
      exact Prod.ext hfst (by rw [← hDπ a ha, ← hDπ b hb, hfst])
    have hinj2 : Set.InjOn Prod.snd (D : Set (PartVert d × PartVert d)) := by
      intro a ha b hb hsnd
      exact Prod.ext (π.injective (by rw [hDπ a ha, hDπ b hb, hsnd])) hsnd
    have hS1 : S1.card ≤ (heavySlot.filter fun a => a.1 = p₁).card :=
      card_le_card_of_injOn (fun p => (p₁, p.1))
        (fun p hp => by
          rw [mem_coe, mem_filter] at hp ⊢
          exact ⟨mem_filter.mpr ⟨mem_univ _, hp.2⟩, rfl⟩)
        (fun a ha b hb heq => hinj1 (mem_filter.mp ha).1 (mem_filter.mp hb).1 (Prod.mk.inj heq).2)
    have hS2 : S2.card ≤ (heavySlot.filter fun a => a.1 = p₂).card :=
      card_le_card_of_injOn (fun p => (p₂, p.2))
        (fun p hp => by
          rw [mem_coe, mem_filter] at hp ⊢
          exact ⟨mem_filter.mpr ⟨mem_univ _, hp.2⟩, rfl⟩)
        (fun a ha b hb heq => hinj2 (mem_filter.mp ha).1 (mem_filter.mp hb).1 (Prod.mk.inj heq).2)
    have hS3 : S3.card ≤ (univ.filter fun x => m / 4 ≤ (N.filter fun q => q.1 = x).card).card :=
      card_le_card_of_injOn Prod.fst
        (fun p hp => by
          rw [mem_coe, mem_filter] at hp ⊢
          exact ⟨mem_univ _, hp.2⟩)
        (fun a ha b hb heq => hinj1 (mem_filter.mp ha).1 (mem_filter.mp hb).1 heq)
    have hS4 : S4.card ≤ (univ.filter fun y => m / 4 ≤ (N.filter fun q => q.2 = y).card).card :=
      card_le_card_of_injOn Prod.snd
        (fun p hp => by
          rw [mem_coe, mem_filter] at hp ⊢
          exact ⟨mem_univ _, hp.2⟩)
        (fun a ha b hb heq => hinj2 (mem_filter.mp ha).1 (mem_filter.mp hb).1 heq)
    have hcu := (card_le_card hcov).trans (card_union_le _ _)
    have hcu2 := card_union_le (S0 ∪ S1 ∪ S2) S3
    have hcu3 := card_union_le (S0 ∪ S1) S2
    have hcu4 := card_union_le S0 S1
    have hS0 : S0.card = (D.filter fun p =>
        ((tsB.slotQ (p₁, p.1)).card < (d + 2) / 2) ∧
        ((tsB.slotQ (p₂, p.2)).card < (d + 2) / 2) ∧
        ((N.filter fun q => q.1 = p.1).card < m / 4) ∧
        ((N.filter fun q => q.2 = p.2).card < m / 4)).card := rfl
    omega
  have hb01 := hpart_bound 0 1 I.π01 (tsAt K).D01 tsB.N01 hI_mem.1.1
  have hb12 := hpart_bound 1 2 I.π12 (tsAt K).D12 tsB.N12 hI_mem.2.1.1
  have hb20 := hpart_bound 2 0 I.π20 (tsAt K).D20 tsB.N20 hI_mem.2.2.1.1
  have hslot_part : (heavySlot.filter fun a => a.1 = 0).card +
      (heavySlot.filter fun a => a.1 = 1).card +
      (heavySlot.filter fun a => a.1 = 2).card = heavySlot.card := by
    have hfib := Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := heavySlot)
      (t := (univ : Finset (Fin 3))) (fun _ _ => mem_univ _)
    rw [hfib, Fin.sum_univ_three]
  have hslot_sum : ∑ a : Fin 3 × PartVert d, (tsB.slotQ a).card ≤ B :=
    (stateOfHistory_slotQ_sum_le h3m _).trans (runTranscript_length_le S (hardOracle h3m I) B)
  have hheavySlot : 2 * heavySlot.card ≤ 5 * B / (d + 2) := by
    have hsum : heavySlot.card * ((d + 2) / 2) ≤ B := by
      calc heavySlot.card * ((d + 2) / 2)
          = ∑ _a ∈ heavySlot, ((d + 2) / 2) := by rw [sum_const, smul_eq_mul]
        _ ≤ ∑ a ∈ heavySlot, (tsB.slotQ a).card := sum_le_sum fun a ha => (mem_filter.mp ha).2
        _ ≤ ∑ a, (tsB.slotQ a).card := sum_le_sum_of_subset (subset_univ _)
        _ ≤ B := hslot_sum
    have h52 : 2 * (d + 2) ≤ 5 * ((d + 2) / 2) := by omega
    rw [Nat.le_div_iff_mul_le (by omega)]
    calc 2 * heavySlot.card * (d + 2)
        = heavySlot.card * (2 * (d + 2)) := by ring
      _ ≤ heavySlot.card * (5 * ((d + 2) / 2)) := Nat.mul_le_mul_left _ h52
      _ = 5 * (heavySlot.card * ((d + 2) / 2)) := by ring
      _ ≤ 5 * B := Nat.mul_le_mul_left 5 hsum
  have hN_one : ∀ (N : Finset (PartVert d × PartVert d)),
      (univ.filter fun x => m / 4 ≤ (N.filter fun p => p.1 = x).card).card * (m / 4) ≤ N.card ∧
      (univ.filter fun y => m / 4 ≤ (N.filter fun p => p.2 = y).card).card * (m / 4) ≤ N.card := by
    intro N
    constructor
    · calc _ = ∑ _x ∈ univ.filter fun x => m / 4 ≤ (N.filter fun p => p.1 = x).card, (m / 4) := by
            rw [sum_const, smul_eq_mul]
        _ ≤ ∑ x ∈ univ.filter fun x => m / 4 ≤ (N.filter fun p => p.1 = x).card,
              (N.filter fun p => p.1 = x).card := sum_le_sum fun x hx => (mem_filter.mp hx).2
        _ ≤ ∑ x : PartVert d, (N.filter fun p => p.1 = x).card :=
            sum_le_sum_of_subset (subset_univ _)
        _ = N.card := (Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := N)
            (t := univ) (fun _ _ => mem_univ _)).symm
    · calc _ = ∑ _y ∈ univ.filter fun y => m / 4 ≤ (N.filter fun p => p.2 = y).card, (m / 4) := by
            rw [sum_const, smul_eq_mul]
        _ ≤ ∑ y ∈ univ.filter fun y => m / 4 ≤ (N.filter fun p => p.2 = y).card,
              (N.filter fun p => p.2 = y).card := sum_le_sum fun y hy => (mem_filter.mp hy).2
        _ ≤ ∑ y : PartVert d, (N.filter fun p => p.2 = y).card :=
            sum_le_sum_of_subset (subset_univ _)
        _ = N.card := (Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (s := N)
            (t := univ) (fun _ _ => mem_univ _)).symm
  have hN01 := hN_one tsB.N01
  have hN12 := hN_one tsB.N12
  have hN20 := hN_one tsB.N20
  have hNsum : tsB.N01.card + tsB.N12.card + tsB.N20.card ≤ B :=
    (stateOfHistory_N_card_le h3m _).trans (runTranscript_length_le S (hardOracle h3m I) B)
  have hheavyN : heavyN01L.card + heavyN01R.card + heavyN12L.card + heavyN12R.card +
      heavyN20L.card + heavyN20R.card ≤ 10 * B / m := by
    let H := heavyN01L.card + heavyN01R.card + heavyN12L.card + heavyN12R.card +
      heavyN20L.card + heavyN20R.card
    have hHm : H * (m / 4) ≤ 2 * B := by
      have hexp : H * (m / 4) = heavyN01L.card * (m / 4) + heavyN01R.card * (m / 4) +
          heavyN12L.card * (m / 4) + heavyN12R.card * (m / 4) +
          heavyN20L.card * (m / 4) + heavyN20R.card * (m / 4) := by ring
      dsimp only [heavyN01L, heavyN01R, heavyN12L, heavyN12R, heavyN20L, heavyN20R] at hexp
      linarith [hN01.1, hN01.2, hN12.1, hN12.2, hN20.1, hN20.2]
    have hm54 : m ≤ 5 * (m / 4) := by omega
    rw [Nat.le_div_iff_mul_le (by omega)]
    calc H * m ≤ H * (5 * (m / 4)) := Nat.mul_le_mul_left H hm54
      _ = 5 * (H * (m / 4)) := by ring
      _ ≤ 5 * (2 * B) := Nat.mul_le_mul_left 5 hHm
      _ = 10 * B := by ring
  have hK_tot : m / 12 ≤ (tsAt K).D01.card + (tsAt K).D12.card + (tsAt K).D20.card := by
    rwa [← TranscriptState.totalDiscovered_eq]
  dsimp only [cleanCount, clean01, clean12, clean20] at hcleanK
  dsimp only [heavyN01L, heavyN01R, heavyN12L, heavyN12R, heavyN20L, heavyN20R] at hheavyN
  dsimp only [m] at hcleanK hheavyN hK_tot hb01 hb12 hb20
  omega

/-- **Distributional lower bound for deterministic strategies**: for `d ≥ 198`,
`3 * (d + 2) * (d + 1) ≤ n`, and `50000 * B ≤ (d + 2) * (d + 1) * (d + 2)`, any deterministic
adaptive query strategy `S` fails to output a valid `2(d + 2)`-coloring within `B` queries on at
least `1 / 4` of the hard instances `HardInst d`. -/
theorem deterministic_twoDelta_coloring_lower_bound {n d B : ℕ}
    (h3m : 3 * ((d + 2) * (d + 1)) ≤ n) (hd : 198 ≤ d)
    (hB : 50000 * B ≤ (d + 2) * (d + 1) * (d + 2))
    (S : QueryStrategy n (Fin n → Fin (2 * (d + 2)))) :
    Fintype.card (HardInst d) ≤
      4 * Nat.card {I : HardInst d //
        ¬ ∃ (c : Fin n → Fin (2 * (d + 2))) (k : ℕ),
          runSteps S (hardOracle h3m I) B = some (c, k) ∧
          IsValidColoring (hardGraph h3m I) c} := by
  classical
  let m : ℕ := (d + 2) * (d + 1)
  have hm_ge : 39800 ≤ m := by dsimp only [m]; nlinarith
  have hm_pos : 0 < m := by omega
  have hd2_le_m : d + 2 ≤ m := by dsimp only [m]; nlinarith
  let High : Finset (HardInst d) := univ.filter fun I =>
    m / 12 < (stateOfHistory h3m (runTranscript S (hardOracle h3m I) B)).totalDiscovered
  let Succ : Finset (HardInst d) := univ.filter fun I =>
    ∃ (c : Fin n → Fin (2 * (d + 2))) (k : ℕ),
      runSteps S (hardOracle h3m I) B = some (c, k) ∧ IsValidColoring (hardGraph h3m I) c
  let Fail : Finset (HardInst d) := univ.filter fun I =>
    ¬ ∃ (c : Fin n → Fin (2 * (d + 2))) (k : ℕ),
      runSteps S (hardOracle h3m I) B = some (c, k) ∧ IsValidColoring (hardGraph h3m I) c
  let LowSucc : Finset (HardInst d) := Succ.filter fun I =>
    (stateOfHistory h3m (runTranscript S (hardOracle h3m I) B)).totalDiscovered ≤ m / 12
  have hLowSucc : 4 * LowSucc.card ≤ Fintype.card (HardInst d) := by
    let Tset : Finset (QueryHistory n) := univ.image fun I : HardInst d =>
      runTranscript S (hardOracle h3m I) B
    have hpart_ls := Finset.card_eq_sum_card_fiberwise
      (f := fun I : HardInst d => runTranscript S (hardOracle h3m I) B)
      (s := LowSucc) (t := Tset) (fun I _ => mem_image.mpr ⟨I, mem_univ _, rfl⟩)
    have hpart_all := Finset.card_eq_sum_card_fiberwise
      (f := fun I : HardInst d => runTranscript S (hardOracle h3m I) B)
      (s := (univ : Finset (HardInst d))) (t := Tset)
      (fun I _ => mem_image.mpr ⟨I, mem_univ _, rfl⟩)
    have h12 : (d + 2) * LowSucc.card ≤ 12 * Fintype.card (HardInst d) := by
      rw [hpart_ls, ← card_univ, hpart_all, mul_sum, mul_sum]
      refine sum_le_sum fun H hH => ?_
      obtain ⟨I₀, _, rfl⟩ := mem_image.mp hH
      set ts := stateOfHistory h3m (runTranscript S (hardOracle h3m I₀) B)
      have hfib_eq : (univ.filter fun I : HardInst d =>
          runTranscript S (hardOracle h3m I) B = runTranscript S (hardOracle h3m I₀) B) =
          fiberSet ts := by
        ext I; simp only [mem_filter, mem_univ, true_and]
        exact runTranscript_eq_iff_mem_fiberSet h3m S B I₀ I
      rw [hfib_eq]
      by_cases hne : (LowSucc.filter fun I =>
          runTranscript S (hardOracle h3m I) B = runTranscript S (hardOracle h3m I₀) B).Nonempty
      · obtain ⟨I₁, hI₁⟩ := hne
        rw [mem_filter] at hI₁
        have hI₁_ls := hI₁.1
        have htr₁ : runTranscript S (hardOracle h3m I₁) B =
            runTranscript S (hardOracle h3m I₀) B := hI₁.2
        simp only [LowSucc, Succ, mem_filter, mem_univ, true_and] at hI₁_ls
        obtain ⟨⟨c₁, k₁, hrun₁, _⟩, hD₁⟩ := hI₁_ls
        rw [htr₁] at hD₁
        have hsub : (LowSucc.filter fun I =>
            runTranscript S (hardOracle h3m I) B = runTranscript S (hardOracle h3m I₀) B) ⊆
            (fiberSet ts).filter fun I => IsValidColoring (hardGraph h3m I) c₁ := by
          intro I hI
          rw [mem_filter] at hI ⊢
          have hI_mem : I ∈ fiberSet ts :=
            (runTranscript_eq_iff_mem_fiberSet h3m S B I₀ I).mp hI.2
          have hI_succ := (mem_filter.mp hI.1).1
          simp only [Succ, mem_filter, mem_univ, true_and] at hI_succ
          obtain ⟨c, k, hrun, hval⟩ := hI_succ
          have hreq : runSteps S (hardOracle h3m I) B = runSteps S (hardOracle h3m I₁) B :=
            runSteps_eq_of_runTranscript_eq S _ _ B (hI.2.trans htr₁.symm)
          rw [hrun, hrun₁] at hreq
          have hc : c = c₁ := (Prod.mk.inj (Option.some.inj hreq)).1
          exact ⟨hI_mem, hc ▸ hval⟩
        have hNle : ts.N01.card + ts.N12.card + ts.N20.card ≤ B :=
          (stateOfHistory_N_card_le h3m _).trans (runTranscript_length_le S (hardOracle h3m I₀) B)
        have hB48 : 48 * B ≤ (d + 2) * (d + 1) * (d + 2) := by omega
        have hleaf := card_fiberSet_valid_le h3m (by omega) ts c₁ hD₁ hNle hB48
        exact (Nat.mul_le_mul_left (d + 2) (card_le_card hsub)).trans hleaf
      · rw [not_nonempty_iff_eq_empty.mp hne, card_empty, mul_zero]; exact Nat.zero_le _
    have h48 : 48 ≤ d + 2 := by omega
    have hmul : 48 * LowSucc.card ≤ 12 * Fintype.card (HardInst d) :=
      (Nat.mul_le_mul_right _ h48).trans h12
    omega
  have hHigh : 4 * High.card ≤ Fintype.card (HardInst d) := by
    have hB_slot : 5 * B / (d + 2) ≤ m / 1000 := by
      rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
      have hm1000 : m ≤ 2000 * (m / 1000) := by omega
      have h1 : 50000 * B ≤ 2000 * (m / 1000) * (d + 2) :=
        hB.trans (Nat.mul_le_mul_right (d + 2) hm1000)
      nlinarith
    have hB_N : 10 * B / m ≤ m / 1000 := by
      rw [Nat.div_le_iff_le_mul_add_pred hm_pos]
      have hm1000 : m ≤ 2000 * (m / 1000) := by omega
      have h1 : 50000 * B ≤ m * m := hB.trans (Nat.mul_le_mul_left m hd2_le_m)
      have h2 : 50000 * B ≤ 2000 * (m / 1000) * m :=
        h1.trans (Nat.mul_le_mul_right m hm1000)
      nlinarith
    have hmarkov : High.card * (m / 24) ≤
        (∑ I : HardInst d, ((range B).filter fun k => isLightNbrHit h3m S k I).card) +
        (∑ I : HardInst d, ((range B).filter fun k => isLightPairHit h3m S k I).card) := by
      calc High.card * (m / 24)
          = ∑ _I ∈ High, (m / 24) := by rw [sum_const, smul_eq_mul]
        _ ≤ ∑ I ∈ High, (((range B).filter fun k => isLightNbrHit h3m S k I).card +
              ((range B).filter fun k => isLightPairHit h3m S k I).card) := by
            refine sum_le_sum fun I hI => ?_
            have hdec := discovered_decomp h3m (by omega) S I (mem_filter.mp hI).2
            dsimp only [m] at hB_slot hB_N ⊢
            omega
        _ ≤ ∑ I : HardInst d, (((range B).filter fun k => isLightNbrHit h3m S k I).card +
              ((range B).filter fun k => isLightPairHit h3m S k I).card) :=
            sum_le_sum_of_subset (subset_univ _)
        _ = _ := sum_add_distrib
    have hsum_nbr : (d + 2) *
        (∑ I : HardInst d, ((range B).filter fun k => isLightNbrHit h3m S k I).card) ≤
        4 * B * Fintype.card (HardInst d) := by
      have hswap : ∑ I : HardInst d, ((range B).filter fun k => isLightNbrHit h3m S k I).card =
          ∑ k ∈ range B, (univ.filter fun I : HardInst d => isLightNbrHit h3m S k I).card := by
        simp_rw [card_filter]
        exact Finset.sum_comm
      rw [hswap, mul_sum]
      calc ∑ k ∈ range B, (d + 2) *
              (univ.filter fun I : HardInst d => isLightNbrHit h3m S k I).card
          ≤ ∑ _k ∈ range B, (4 * Fintype.card (HardInst d)) :=
            sum_le_sum fun k _ => card_isLightNbrHit_le h3m S k
        _ = B * (4 * Fintype.card (HardInst d)) := by rw [sum_const, card_range, smul_eq_mul]
        _ = 4 * B * Fintype.card (HardInst d) := by ring
    have hsum_pair : m *
        (∑ I : HardInst d, ((range B).filter fun k => isLightPairHit h3m S k I).card) ≤
        3 * B * Fintype.card (HardInst d) := by
      have hswap : ∑ I : HardInst d, ((range B).filter fun k => isLightPairHit h3m S k I).card =
          ∑ k ∈ range B, (univ.filter fun I : HardInst d => isLightPairHit h3m S k I).card := by
        simp_rw [card_filter]
        exact Finset.sum_comm
      rw [hswap, mul_sum]
      calc ∑ k ∈ range B, m *
              (univ.filter fun I : HardInst d => isLightPairHit h3m S k I).card
          ≤ ∑ _k ∈ range B, (3 * Fintype.card (HardInst d)) :=
            sum_le_sum fun k _ => card_isLightPairHit_le h3m (by omega) S k
        _ = B * (3 * Fintype.card (HardInst d)) := by rw [sum_const, card_range, smul_eq_mul]
        _ = 3 * B * Fintype.card (HardInst d) := by ring
    set N := Fintype.card (HardInst d)
    have hcomb : m * (d + 2) * (High.card * (m / 24)) ≤ 7 * m * B * N := by
      calc m * (d + 2) * (High.card * (m / 24))
          ≤ m * (d + 2) *
              ((∑ I : HardInst d, ((range B).filter fun k => isLightNbrHit h3m S k I).card) +
              (∑ I : HardInst d, ((range B).filter fun k => isLightPairHit h3m S k I).card)) :=
            Nat.mul_le_mul_left _ hmarkov
        _ = m * ((d + 2) * ∑ I : HardInst d,
              ((range B).filter fun k => isLightNbrHit h3m S k I).card) +
            (d + 2) * (m * ∑ I : HardInst d,
              ((range B).filter fun k => isLightPairHit h3m S k I).card) := by ring
        _ ≤ m * (4 * B * N) + (d + 2) * (3 * B * N) :=
            Nat.add_le_add (Nat.mul_le_mul_left m hsum_nbr) (Nat.mul_le_mul_left (d + 2) hsum_pair)
        _ ≤ m * (4 * B * N) + m * (3 * B * N) :=
            Nat.add_le_add_left (Nat.mul_le_mul_right _ hd2_le_m) _
        _ = 7 * m * B * N := by ring
    have hmul50k : m * (d + 2) * (50000 * High.card * (m / 24)) ≤
        m * (d + 2) * (7 * m * N) := by
      calc m * (d + 2) * (50000 * High.card * (m / 24))
          = 50000 * (m * (d + 2) * (High.card * (m / 24))) := by ring
        _ ≤ 50000 * (7 * m * B * N) := Nat.mul_le_mul_left 50000 hcomb
        _ = 7 * m * (50000 * B) * N := by ring
        _ ≤ 7 * m * (m * (d + 2)) * N := Nat.mul_le_mul_right N (Nat.mul_le_mul_left (7 * m) hB)
        _ = m * (d + 2) * (7 * m * N) := by ring
    have hcancel1 : 50000 * High.card * (m / 24) ≤ 7 * m * N :=
      Nat.le_of_mul_le_mul_left hmul50k (by positivity)
    have hm25 : m ≤ 25 * (m / 24) := by omega
    have hcancel2 : m * (2000 * High.card) ≤ m * (7 * N) := by
      calc m * (2000 * High.card)
          = 2000 * High.card * m := by ring
        _ ≤ 2000 * High.card * (25 * (m / 24)) := Nat.mul_le_mul_left _ hm25
        _ = 50000 * High.card * (m / 24) := by ring
        _ ≤ 7 * m * N := hcancel1
        _ = m * (7 * N) := by ring
    have hcancel3 : 2000 * High.card ≤ 7 * N := Nat.le_of_mul_le_mul_left hcancel2 hm_pos
    omega
  have hSucc_le : Succ.card ≤ High.card + LowSucc.card := by
    have hsub : Succ ⊆ High ∪ LowSucc := by
      intro I hI
      rw [mem_union]
      by_cases h :
          m / 12 < (stateOfHistory h3m (runTranscript S (hardOracle h3m I) B)).totalDiscovered
      · exact Or.inl (mem_filter.mpr ⟨mem_univ _, h⟩)
      · exact Or.inr (mem_filter.mpr ⟨hI, by omega⟩)
    exact (card_le_card hsub).trans (card_union_le High LowSucc)
  have hcompl : Succ.card + Fail.card = Fintype.card (HardInst d) := by
    have hunion : Succ ∪ Fail = univ := by
      ext I; simp only [Succ, Fail, mem_union, mem_filter, mem_univ, true_and, iff_true]; tauto
    have hdisj : Disjoint Succ Fail := disjoint_left.mpr fun I h1 h2 =>
      (mem_filter.mp h2).2 (mem_filter.mp h1).2
    rw [← card_union_of_disjoint hdisj, hunion, card_univ]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  change Fintype.card (HardInst d) ≤ 4 * Fail.card
  omega

/-! ### Part D: Yao's Minimax (ACK19 Lemma 5.6) and Corollary 1 (`cor:lvlb`) -/

/-- Strict sum inequality in `ENNReal` when every summand is strictly below a constant `c`. -/
private theorem ennreal_sum_lt_card_mul {ι : Type*} {s : Finset ι}
    (hs : s.Nonempty) {f : ι → ENNReal} {c : ENNReal}
    (hf : ∀ i ∈ s, f i < c) :
    ∑ i ∈ s, f i < (s.card : ENNReal) * c := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (mem_singleton_self a)
  | cons a t ha ht ih =>
    rw [sum_cons, card_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
    have hfa : f a < c := hf a (mem_cons_self a t)
    have hft : ∑ i ∈ t, f i < (t.card : ENNReal) * c :=
      ih fun i hi => hf i (mem_cons_of_mem hi)
    exact ENNReal.add_lt_add hft hfa

/-- **Monte Carlo `2Δ`-coloring lower bound** (Assadi–Chen–Khanna 2019, Lemma 5.6, cited in the
proof of Corollary 1 of `arXiv:2102.07089`): for every `n ≥ 120000`, letting `Δ = ⌊√(n / 3)⌋`,
any randomized graph query algorithm making at most `B ≤ n √n / 400000` queries fails to return
a valid `2Δ`-coloring with probability at least `1 / 4` on some `n`-vertex graph of maximum
degree `Δ`. -/
theorem monteCarlo_twoDelta_coloring_lower_bound {Ω : Type*} [MeasurableSpace Ω]
    (n B : ℕ) (hn : 120000 ≤ n) (hB : B ≤ n * Nat.sqrt n / 400000)
    (A : RandomizedQueryAlg Ω n (Fin n → Fin (2 * Nat.sqrt (n / 3)))) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj) (O : GraphOracle G),
      G.maxDegree = Nat.sqrt (n / 3) ∧
      (1 / 4 : ENNReal) ≤ A.failureProb B O := by
  classical
  let Δ : ℕ := Nat.sqrt (n / 3)
  have hΔ_ge : 200 ≤ Δ := Nat.le_sqrt.mpr (by omega)
  let d : ℕ := Δ - 2
  have hd_ge : 198 ≤ d := by omega
  have hd2_eq : d + 2 = Δ := by omega
  let m : ℕ := (d + 2) * (d + 1)
  have hΔsq : Δ * Δ ≤ n / 3 := Nat.sqrt_le (n / 3)
  have h3m : 3 * m ≤ n := by
    have : m ≤ Δ * Δ := by
      dsimp only [m]; rw [hd2_eq]; exact Nat.mul_le_mul_left Δ (by omega)
    omega
  have hn_lt : n / 3 < (Δ + 1) * (Δ + 1) := Nat.lt_succ_sqrt (n / 3)
  have hn_le_4m : n ≤ 4 * m := by
    have : n ≤ 3 * (n / 3) + 2 := by omega
    have h4 : 3 * ((Δ + 1) * (Δ + 1)) + 2 ≤ 4 * (Δ * (Δ - 1)) := by
      zify [show 1 ≤ Δ by omega]; nlinarith
    have hm_eq : m = Δ * (Δ - 1) := by
      dsimp only [m]; rw [hd2_eq, show d + 1 = Δ - 1 by omega]
    omega
  have hsqrt_le : Nat.sqrt n ≤ 2 * (d + 2) := by
    by_contra hgt
    have hge : 2 * (d + 2) + 1 ≤ Nat.sqrt n := by omega
    have hsq := Nat.le_sqrt.mp hge
    have : m ≤ (d + 2) * (d + 2) := Nat.mul_le_mul_left (d + 2) (by omega)
    nlinarith
  have hB_hard : 50000 * B ≤ m * (d + 2) := by
    have h400 : 400000 * B ≤ n * Nat.sqrt n := by
      have := Nat.div_mul_le_self (n * Nat.sqrt n) 400000
      linarith
    have hprod : n * Nat.sqrt n ≤ 4 * m * (2 * (d + 2)) :=
      Nat.mul_le_mul hn_le_4m hsqrt_le
    linarith
  let failSet (I : HardInst d) : Set Ω :=
    {ω | ¬ ∃ (c : Fin n → Fin (2 * Δ)) (k : ℕ),
      runSteps (A.strat ω) (hardOracle h3m I) B = some (c, k) ∧
      IsValidColoring (hardGraph h3m I) c}
  have hmeas : ∀ I : HardInst d, MeasurableSet (failSet I) := fun I =>
    A.measurable_runSteps (hardOracle h3m I) B
      {r | ¬ ∃ (c : Fin n → Fin (2 * Δ)) (k : ℕ),
        r = some (c, k) ∧ IsValidColoring (hardGraph h3m I) c}
  have hprob_eq : ∀ I : HardInst d,
      A.failureProb B (hardOracle h3m I) = ∫⁻ ω, (failSet I).indicator 1 ω ∂A.μ :=
    fun I => A.failureProb_eq_lintegral B (hardOracle h3m I)
  have hcast_det : ∀ (k : ℕ) (hk : d + 2 = k) (S : QueryStrategy n (Fin n → Fin (2 * k))),
      Fintype.card (HardInst d) ≤
        4 * Nat.card {I : HardInst d //
          ¬ ∃ (c : Fin n → Fin (2 * k)) (t : ℕ),
            runSteps S (hardOracle h3m I) B = some (c, t) ∧
            IsValidColoring (hardGraph h3m I) c} := by
    intro k hk S
    cases hk
    exact deterministic_twoDelta_coloring_lower_bound h3m hd_ge hB_hard S
  have hpt : ∀ ω : Ω, (Fintype.card (HardInst d) : ENNReal) ≤
      4 * ∑ I : HardInst d, (failSet I).indicator (1 : Ω → ENNReal) ω := by
    intro ω
    have hdet := hcast_det Δ hd2_eq (A.strat ω)
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hdet
    have hsum_eq : ∑ I : HardInst d, (failSet I).indicator (1 : Ω → ENNReal) ω =
        ((univ.filter fun I : HardInst d => ω ∈ failSet I).card : ENNReal) := by
      rw [card_filter, Nat.cast_sum]
      refine sum_congr rfl fun I _ => ?_
      by_cases h : ω ∈ failSet I <;> simp [h]
    rw [hsum_eq]
    exact_mod_cast hdet
  have havg : (Fintype.card (HardInst d) : ENNReal) ≤
      4 * ∑ I : HardInst d, A.failureProb B (hardOracle h3m I) := by
    have hsum_int : ∑ I : HardInst d, A.failureProb B (hardOracle h3m I) =
        ∫⁻ ω, (∑ I : HardInst d, (failSet I).indicator (1 : Ω → ENNReal) ω) ∂A.μ := by
      simp_rw [hprob_eq]
      rw [← lintegral_finsetSum]
      intro I _
      exact measurable_const.indicator (hmeas I)
    rw [hsum_int, ← lintegral_const_mul' (4 : ENNReal) _ (by simp)]
    calc (Fintype.card (HardInst d) : ENNReal)
        = ∫⁻ _ω, (Fintype.card (HardInst d) : ENNReal) ∂A.μ := by
          have := A.isProb
          simp [lintegral_const, measure_univ]
      _ ≤ ∫⁻ ω, 4 * (∑ I : HardInst d, (failSet I).indicator (1 : Ω → ENNReal) ω) ∂A.μ :=
          lintegral_mono hpt
  have hne : Nonempty (HardInst d) :=
    ⟨⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ => Equiv.refl _⟩⟩
  have hexI : ∃ I : HardInst d, (1 / 4 : ENNReal) ≤ A.failureProb B (hardOracle h3m I) := by
    by_contra hall
    push Not at hall
    have hlt : ∑ I : HardInst d, A.failureProb B (hardOracle h3m I) <
        ((univ : Finset (HardInst d)).card : ENNReal) * (1 / 4 : ENNReal) :=
      ennreal_sum_lt_card_mul univ_nonempty fun I _ => hall I
    rw [card_univ] at hlt
    have hmul : (∑ I : HardInst d, A.failureProb B (hardOracle h3m I)) * (4 : ENNReal) <
        ((Fintype.card (HardInst d) : ENNReal) * (1 / 4 : ENNReal)) * (4 : ENNReal) :=
      ENNReal.mul_lt_mul_left (by norm_num) (by norm_num) hlt
    have hsimp : ((Fintype.card (HardInst d) : ENNReal) * (1 / 4 : ENNReal)) * (4 : ENNReal) =
        (Fintype.card (HardInst d) : ENNReal) := by
      rw [mul_assoc, one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]
    rw [hsimp, mul_comm] at hmul
    exact not_le_of_gt hmul havg
  obtain ⟨I, hI⟩ := hexI
  refine ⟨hardGraph h3m I, inferInstance, hardOracle h3m I, ?_, hI⟩
  rw [maxDegree_hardGraph h3m I, hd2_eq]

/-- **Corollary 1 (`cor:lvlb`, quantitative form)**: any Las Vegas algorithm that always returns a
valid `2Δ`-coloring on every `n`-vertex graph of maximum degree `Δ = ⌊√(n / 3)⌋` (`n ≥ 120000`)
requires at least `n √n / 2000000` queries in expectation on some `(G, O)` with
`G.maxDegree = Δ`. -/
theorem lasVegas_twoDelta_coloring_lower_bound {Ω : Type*} [MeasurableSpace Ω]
    (n : ℕ) (hn : 120000 ≤ n)
    (A : RandomizedQueryAlg Ω n (Fin n → Fin (2 * Nat.sqrt (n / 3))))
    (hLV : ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (O : GraphOracle G),
      G.maxDegree = Nat.sqrt (n / 3) → A.IsLasVegasColoring G O) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj) (O : GraphOracle G),
      G.maxDegree = Nat.sqrt (n / 3) ∧
      ((n * Nat.sqrt n / 2000000 : ℕ) : ENNReal) ≤ A.expectedQueries O := by
  have hΔ_pos : 0 < Nat.sqrt (n / 3) := by
    have : 200 ≤ Nat.sqrt (n / 3) := Nat.le_sqrt.mpr (by omega)
    omega
  let B : ℕ := n * Nat.sqrt n / 400000
  have hB_pos : 0 < B := by
    have hsq : 346 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
    have hprod : 400000 ≤ n * Nat.sqrt n := by nlinarith
    exact Nat.div_pos hprod (by omega)
  let fallback : Fin n → Fin (2 * Nat.sqrt (n / 3)) := fun _ => ⟨0, by omega⟩
  obtain ⟨G, instDec, O, hdeg, hfail⟩ :=
    monteCarlo_twoDelta_coloring_lower_bound n B hn le_rfl (A.truncate B fallback)
  have hmarkov := A.failureProb_truncate_le B hB_pos fallback O (@hLV G instDec O hdeg)
  have h14 : (1 / 4 : ENNReal) ≤ A.expectedQueries O / (B : ENNReal) := hfail.trans hmarkov
  have hB_le : (B : ENNReal) / 4 ≤ A.expectedQueries O := by
    have hmul : (1 / 4 : ENNReal) * (B : ENNReal) ≤
        (A.expectedQueries O / (B : ENNReal)) * (B : ENNReal) :=
      mul_le_mul_of_nonneg_right h14 zero_le
    have hBne0 : (B : ENNReal) ≠ 0 := by exact_mod_cast hB_pos.ne'
    have hBtop : (B : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top B
    rw [ENNReal.div_mul_cancel hBne0 hBtop, one_div, mul_comm, ← div_eq_mul_inv] at hmul
    exact hmul
  have h5 : 4 * (n * Nat.sqrt n / 2000000) ≤ B := by dsimp only [B]; omega
  have hcast : ((n * Nat.sqrt n / 2000000 : ℕ) : ENNReal) ≤ (B : ENNReal) / 4 := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num)), mul_comm]
    exact_mod_cast h5
  exact ⟨G, instDec, O, hdeg, hcast.trans hB_le⟩

/-- **Corollary 1 (`cor:lvlb`, asymptotic contradiction form)**: matching the proof in
`arXiv:2102.07089` Section 3 (`main.tex:408–427`), no family of Las Vegas `2Δ`-coloring algorithms
can achieve expected query complexity `O(n √n / T(n))` for any `T : ℕ → ℕ` with `T(n) → ∞`. -/
theorem lasVegas_twoDelta_coloring_no_sub_n_sqrt_n
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (A : ∀ n, RandomizedQueryAlg (Ω n) n (Fin n → Fin (2 * Nat.sqrt (n / 3))))
    (hLV : ∀ n (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (O : GraphOracle G),
      G.maxDegree = Nat.sqrt (n / 3) → (A n).IsLasVegasColoring G O)
    (T : ℕ → ℕ) (hT : Filter.Tendsto T Filter.atTop Filter.atTop)
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ n, 0 < T n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (O : GraphOracle G),
      G.maxDegree = Nat.sqrt (n / 3) →
      (A n).expectedQueries O ≤ ENNReal.ofReal (C * (n : ℝ) * Real.sqrt n / (T n : ℝ))) :
    False := by
  obtain ⟨N₀, hN₀⟩ := Filter.tendsto_atTop_atTop.mp hT (Nat.ceil (4000000 * (C + 1)) + 1)
  set n : ℕ := max N₀ 120000
  have hn : 120000 ≤ n := le_max_right _ _
  have hTn_ge : Nat.ceil (4000000 * (C + 1)) + 1 ≤ T n := hN₀ n (le_max_left _ _)
  have hTn_pos : 0 < T n := by omega
  obtain ⟨G, instDec, O, hdeg, hlb⟩ :=
    lasVegas_twoDelta_coloring_lower_bound n hn (A n) (hLV n)
  have hub := @hbound n hTn_pos G instDec O hdeg
  have hle : ((n * Nat.sqrt n / 2000000 : ℕ) : ENNReal) ≤
      ENNReal.ofReal (C * (n : ℝ) * Real.sqrt n / (T n : ℝ)) := hlb.trans hub
  have hle_real : ((n * Nat.sqrt n / 2000000 : ℕ) : ℝ) ≤
      C * (n : ℝ) * Real.sqrt n / (T n : ℝ) := by
    have hnn : 0 ≤ C * (n : ℝ) * Real.sqrt n / (T n : ℝ) := by positivity
    rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff hnn] at hle
    exact hle
  have hsq_pos : 346 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
  have hsq_real : Real.sqrt (n : ℝ) ≤ (Nat.sqrt n : ℝ) + 1 := by
    have hlt : (n : ℝ) < ((Nat.sqrt n + 1 : ℕ) : ℝ) ^ 2 := by
      have : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
      exact_mod_cast (by simpa [sq] using this)
    have h := Real.sqrt_lt_sqrt (Nat.cast_nonneg n) hlt
    rw [Real.sqrt_sq (by positivity)] at h
    push_cast at h; linarith
  have hsq_ratio : Real.sqrt (n : ℝ) ≤ 2 * (Nat.sqrt n : ℝ) * (3 / 4) := by
    have h1 : (346 : ℝ) ≤ (Nat.sqrt n : ℝ) := by exact_mod_cast hsq_pos
    linarith
  have hdiv_ge' : (n * Nat.sqrt n : ℝ) / 2500000 ≤ ((n * Nat.sqrt n / 2000000 : ℕ) : ℝ) := by
    have h4 : 4 * (n * Nat.sqrt n) ≤ 5 * (2000000 * (n * Nat.sqrt n / 2000000)) := by
      have : 40000000 ≤ n * Nat.sqrt n := by nlinarith
      omega
    have h4r : (4 : ℝ) * ((n * Nat.sqrt n : ℕ) : ℝ) ≤
        5 * (2000000 * ((n * Nat.sqrt n / 2000000 : ℕ) : ℝ)) := by exact_mod_cast h4
    push_cast at h4r
    linarith
  have hTn_real : 4000000 * (C + 1) < (T n : ℝ) := by
    have h1 : 4000000 * (C + 1) ≤ (Nat.ceil (4000000 * (C + 1)) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (4000000 * (C + 1)) : ℝ) + 1 ≤ (T n : ℝ) := by exact_mod_cast hTn_ge
    linarith
  have hTn_rpos : (0 : ℝ) < (T n : ℝ) := by positivity
  have hn_rpos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsqrt_rpos : (0 : ℝ) < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_rpos
  have hlb_final : (n : ℝ) * Real.sqrt (n : ℝ) / 3750000 ≤
      C * (n : ℝ) * Real.sqrt (n : ℝ) / (T n : ℝ) := by
    have h1 : (n : ℝ) * Real.sqrt (n : ℝ) ≤ (3 / 2 : ℝ) * ((n : ℝ) * (Nat.sqrt n : ℝ)) := by
      nlinarith
    linarith
  have hub_strict : C * (n : ℝ) * Real.sqrt (n : ℝ) / (T n : ℝ) <
      (n : ℝ) * Real.sqrt (n : ℝ) / 4000000 := by
    rw [div_lt_div_iff₀ hTn_rpos (by positivity)]
    have hC_lt : 4000000 * C < (T n : ℝ) := by linarith
    have hprod_pos : 0 < (n : ℝ) * Real.sqrt (n : ℝ) := mul_pos hn_rpos hsqrt_rpos
    nlinarith
  have hprod_pos : 0 < (n : ℝ) * Real.sqrt (n : ℝ) := mul_pos hn_rpos hsqrt_rpos
  linarith

end Papers.arxiv_2102_07089
