module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingao Yuan, Zuofeng Shang, "Heterogeneous
   Dense Subhypergraph Detection", arXiv:2104.04047 (v1), https://arxiv.org/abs/2104.04047.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_04047.AdaptiveConsistencyBounds

/-!
# Planted Consistency of the Plug-In Edge Estimator at $D^*_S$

This module establishes the expectation-shift bounds for $A_{\mathcal{V}}$ and $A_{D^*_S,
(D^*_S)^c}$ and the resulting relative consistency $\widehat{p}_{D^*_{S_k}, m} = (1 +
o_{\mathbb{P}_{S_k}}(1)) \mathbb{E}_0[A_{D^*_{S_k}}]$ under the planted alternative
$\mathbb{P}_{S_k}$, as required by Theorem 3.1 (`main.tex:387–391`) of Mingao Yuan and Zuofeng
Shang, *Heterogeneous Dense Subhypergraph Detection* (`arXiv:2104.04047v1`):

- `Papers.arxiv_2104_04047.rank1_plantedMeasure_adaptiveEdgeEstimator_consistent_at`: under
  rank-1 heterogeneity (`RankOneHeterogeneityCond`) and the planted model conditions on $S_k$
  ($|S_k| = n_k$),
  $$\widehat{p}_{D^*_{S_k}, m} = \bigl(1 + o_{\mathbb{P}_{S_k}}(1)\bigr)
    \mathbb{E}_0[A_{D^*_{S_k}}].$$

## Source correspondence

- `main.tex`:
  - Section 3 (Proof of Theorem 3.1, `main.tex:484–505`):
    `rank1_plantedMeasure_adaptiveEdgeEstimator_consistent_at`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter TauCeti.Probability
open scoped ProbabilityTheory unitInterval ENNReal NNReal Topology

namespace Papers.arxiv_2104_04047

section AdaptivePlantedConsistency

private lemma rank1_rho_mul_wMax_pow_le {m N n : ℕ} (hm : 2 ≤ m) (W : Fin N → unitInterval)
    {S : Finset (Fin N)} {ρ : ℝ} (hwMin : 0 < wMin W) (hmn : m ≤ n) (hS : S.card = n)
    (hρ0 : 0 ≤ ρ) (hρ1 : ∀ e ∈ subHyperedges m S, ρ * (rankOneProb (m := m) W e : ℝ) ≤ 1) :
    ρ * (wMax W) ^ m ≤ (wMax W / wMin W) ^ m := by
  have hN0 : 0 < N := by
    have : 0 < S.card := by omega
    exact Finset.card_pos.mp this |>.elim fun x _ ↦ x.pos
  have hwMax_nn : 0 ≤ wMax W :=
    hwMin.le.trans ((wMin_le W ⟨0, hN0⟩).trans (le_wMax W ⟨0, hN0⟩))
  rcases Finset.exists_subset_card_eq (hS ▸ hmn) with ⟨e₀, he₀S, he₀m⟩
  let edge₀ : Hyperedge m N := ⟨e₀, he₀m⟩
  have hedge₀ : edge₀ ∈ subHyperedges m S := mem_subHyperedges_iff.mpr he₀S
  have hρ_wMin : ρ * (wMin W) ^ m ≤ 1 := by
    have hw : (wMin W) ^ m ≤ (rankOneProb (m := m) W edge₀ : ℝ) := by
      rw [coe_rankOneProb]
      calc
        (wMin W) ^ m = ∏ _i ∈ e₀, wMin W := by rw [Finset.prod_const, he₀m]
        _ ≤ ∏ i ∈ e₀, (W i : ℝ) := by
            gcongr with i
            exact wMin_le W i
    exact (mul_le_mul_of_nonneg_left hw hρ0).trans (hρ1 edge₀ hedge₀)
  have hwMin_pow_ne : (wMin W) ^ m ≠ 0 := (pow_pos hwMin m).ne'
  calc
    ρ * (wMax W) ^ m = (ρ * (wMin W) ^ m) * (wMax W / wMin W) ^ m := by
        rw [div_pow]; field_simp [hwMin_pow_ne]
    _ ≤ 1 * (wMax W / wMin W) ^ m := mul_le_mul_of_nonneg_right hρ_wMin (by positivity)
    _ = (wMax W / wMin W) ^ m := one_mul _

private lemma rank1_plantedProb_univ_bounds {m N n : ℕ} (hm : 2 ≤ m)
    (W : Fin N → unitInterval) {S : Finset (Fin N)} {ρ δ' : ℝ}
    (hwMin : 0 < wMin W) (hδ'0 : 0 < δ') (hS : S.card = n) (hn : m ≤ n ∧ n < N)
    (hρ1_gt : 1 < ρ) (hρ1 : ∀ e ∈ subHyperedges m S, ρ * (rankOneProb (m := m) W e : ℝ) ≤ 1)
    (hsu : ((wMax W / wMin W) ^ m) / ((wMin W) ^ m * ((N : ℝ) / (n : ℝ)) ^ (m - 1)) ≤
      δ' * (1 / (m : ℝ)) ^ m) :
    nullExpectedEdges (rankOneProb (m := m) W) Finset.univ ≤
        nullExpectedEdges (plantedProb (rankOneProb (m := m) W) S ρ) Finset.univ ∧
      nullExpectedEdges (plantedProb (rankOneProb (m := m) W) S ρ) Finset.univ ≤
        (1 + δ') * nullExpectedEdges (rankOneProb (m := m) W) Finset.univ := by
  have hm1 : 1 ≤ m := by omega
  have hN0 : 0 < N := by omega
  have hn1 : 1 ≤ n := hm1.trans hn.1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN0
  have hwMax_nn : 0 ≤ wMax W :=
    hwMin.le.trans ((wMin_le W ⟨0, hN0⟩).trans (le_wMax W ⟨0, hN0⟩))
  let p0 := rankOneProb (m := m) W
  let p1 := plantedProb p0 S ρ
  have hle : ∀ e, (p0 e : ℝ) ≤ (p1 e : ℝ) := fun e ↦ by
    by_cases heS : (e : Finset (Fin N)) ⊆ S
    · dsimp only [p1]
      rw [coe_plantedProb_of_subset p0 S ρ heS (by linarith)
        (hρ1 e (mem_subHyperedges_iff.mpr heS))]
      nlinarith [unitInterval.nonneg (p0 e)]
    · dsimp only [p1]; rw [coe_plantedProb_of_not_subset p0 S ρ heS]
  refine ⟨by rw [nullExpectedEdges_def, nullExpectedEdges_def]
             exact Finset.sum_le_sum fun e _ ↦ hle e,
    ?_⟩
  have hdiff_eq :
      nullExpectedEdges p1 Finset.univ - nullExpectedEdges p0 Finset.univ =
        ∑ e ∈ subHyperedges m S, ((p1 e : ℝ) - (p0 e : ℝ)) := by
    rw [nullExpectedEdges_def, nullExpectedEdges_def, ← Finset.sum_sub_distrib]
    symm
    refine Finset.sum_subset (subHyperedges_mono (Finset.subset_univ S)) fun e _ heS ↦ ?_
    rw [mem_subHyperedges_iff] at heS
    dsimp only [p1]; rw [coe_plantedProb_of_not_subset p0 S ρ heS, sub_self]
  have hdiff_le :
      nullExpectedEdges p1 Finset.univ - nullExpectedEdges p0 Finset.univ ≤
        (n ^ m : ℝ) * (wMax W / wMin W) ^ m := by
    have hchoose_n : (n.choose m : ℝ) ≤ (n : ℝ) ^ m := by
      have h1 : n.choose m ≤ n ^ m := by
        have := Nat.descFactorial_le_pow n m
        rw [Nat.descFactorial_eq_factorial_mul_choose] at this
        nlinarith [Nat.factorial_pos m]
      exact_mod_cast h1
    have hsum_le :
        (∑ e ∈ subHyperedges m S, ((p1 e : ℝ) - (p0 e : ℝ))) ≤
          (n.choose m : ℝ) * (ρ * (wMax W) ^ m) := by
      rw [show (n.choose m : ℝ) * (ρ * (wMax W) ^ m) =
        ∑ _e ∈ subHyperedges m S, ρ * (wMax W) ^ m by
          rw [Finset.sum_const, nsmul_eq_mul, card_subHyperedges, hS]]
      refine Finset.sum_le_sum fun e he ↦ ?_
      have heS := mem_subHyperedges_iff.mp he
      dsimp only [p1]; rw [coe_plantedProb_of_subset p0 S ρ heS (by linarith) (hρ1 e he)]
      have hw : (p0 e : ℝ) ≤ (wMax W) ^ m := by
        dsimp only [p0]; rw [coe_rankOneProb]
        calc
          ∏ i ∈ (e : Finset (Fin N)), (W i : ℝ)
            ≤ ∏ _i ∈ (e : Finset (Fin N)), wMax W := by
              gcongr with i
              · exact fun j _ ↦ unitInterval.nonneg (W j)
              · exact le_wMax W i
          _ = (wMax W) ^ m := by rw [Finset.prod_const, card_coe_hyperedge]
      nlinarith [unitInterval.nonneg (p0 e)]
    rw [hdiff_eq]
    exact hsum_le.trans (mul_le_mul hchoose_n
      (rank1_rho_mul_wMax_pow_le hm W hwMin hn.1 hS (by linarith) hρ1)
      (by positivity) (by positivity))
  have huniv_raw := nullExpectedEdges_rankOneProb_univ_ge hm1 (by omega : m ≤ N) W
  have h1 := (div_le_iff₀ (mul_pos (pow_pos hwMin m)
    (pow_pos (div_pos hN_pos hn_pos) (m - 1)))).mp hsu
  have hn_le_N : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn.2.le
  have hcancel_n : (n : ℝ) ^ (m - 1) * ((N : ℝ) / (n : ℝ)) ^ (m - 1) = (N : ℝ) ^ (m - 1) := by
    rw [div_pow, mul_div_cancel₀ _ (pow_pos hn_pos (m - 1)).ne']
  have hstep1 :
      (n : ℝ) ^ m * (wMax W / wMin W) ^ m ≤
        δ' * (((N : ℝ) / (m : ℝ)) ^ m * (wMin W) ^ m) := by
    have h2 : (n : ℝ) ^ m = (n : ℝ) * (n : ℝ) ^ (m - 1) := by rw [← pow_succ']; congr 1; omega
    calc
      (n : ℝ) ^ m * (wMax W / wMin W) ^ m
        ≤ (n : ℝ) ^ m *
            (δ' * (1 / (m : ℝ)) ^ m * ((wMin W) ^ m * ((N : ℝ) / (n : ℝ)) ^ (m - 1))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = δ' * (1 / (m : ℝ)) ^ m * (wMin W) ^ m *
            ((n : ℝ) * ((n : ℝ) ^ (m - 1) * ((N : ℝ) / (n : ℝ)) ^ (m - 1))) := by rw [h2]; ring
      _ ≤ δ' * (1 / (m : ℝ)) ^ m * (wMin W) ^ m * ((N : ℝ) * (N : ℝ) ^ (m - 1)) := by
          rw [hcancel_n]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul_of_nonneg_right hn_le_N (by positivity)
      _ = δ' * (((N : ℝ) / (m : ℝ)) ^ m * (wMin W) ^ m) := by
          have hN_pow : (N : ℝ) * (N : ℝ) ^ (m - 1) = (N : ℝ) ^ m := by
            rw [← pow_succ']; congr 1; omega
          rw [hN_pow, div_pow, one_pow]; ring
  have hdiff_le_δ' :
      nullExpectedEdges p1 Finset.univ - nullExpectedEdges p0 Finset.univ ≤
        δ' * nullExpectedEdges p0 Finset.univ :=
    hdiff_le.trans (hstep1.trans (mul_le_mul_of_nonneg_left huniv_raw hδ'0.le))
  linarith

private lemma rank1_plantedProb_oddCut_bounds {m N n : ℕ} (hm : 2 ≤ m)
    (W : Fin N → unitInterval) {S D : Finset (Fin N)} {ρ δ' : ℝ}
    (hwMin : 0 < wMin W) (hδ'0 : 0 < δ') (hS : S.card = n) (hn : m ≤ n ∧ n < N)
    (hmnN : m * n ≤ N) (hDn : D.card ≤ n)
    (hρ1_gt : 1 < ρ) (hρ1 : ∀ e ∈ subHyperedges m S, ρ * (rankOneProb (m := m) W e : ℝ) ≤ 1)
    (hsc : ((wMax W / wMin W) ^ m) / ((wMin W) ^ m * ((N : ℝ) / (n : ℝ)) ^ (m - 1)) ≤
      δ' * (1 / (2 * ((m - 1 : ℕ) : ℝ))) ^ (m - 1)) :
    nullExpectedOddCut (rankOneProb (m := m) W) D ≤
        nullExpectedOddCut (plantedProb (rankOneProb (m := m) W) S ρ) D ∧
      nullExpectedOddCut (plantedProb (rankOneProb (m := m) W) S ρ) D ≤
        (1 + δ') * nullExpectedOddCut (rankOneProb (m := m) W) D := by
  have hm1 : 1 ≤ m := by omega
  have hN0 : 0 < N := by omega
  have hn1 : 1 ≤ n := hm1.trans hn.1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN0
  have hwMax_nn : 0 ≤ wMax W :=
    hwMin.le.trans ((wMin_le W ⟨0, hN0⟩).trans (le_wMax W ⟨0, hN0⟩))
  let p0 := rankOneProb (m := m) W
  let p1 := plantedProb p0 S ρ
  have hle : ∀ e, (p0 e : ℝ) ≤ (p1 e : ℝ) := fun e ↦ by
    by_cases heS : (e : Finset (Fin N)) ⊆ S
    · dsimp only [p1]
      rw [coe_plantedProb_of_subset p0 S ρ heS (by linarith)
        (hρ1 e (mem_subHyperedges_iff.mpr heS))]
      nlinarith [unitInterval.nonneg (p0 e)]
    · dsimp only [p1]; rw [coe_plantedProb_of_not_subset p0 S ρ heS]
  refine ⟨by rw [nullExpectedOddCut_def, nullExpectedOddCut_def]
             exact Finset.sum_le_sum fun e _ ↦ hle e,
    ?_⟩
  let cutS : Finset (Hyperedge m N) :=
    (oddCutHyperedges m D).filter (fun e : Hyperedge m N ↦ (e : Finset (Fin N)) ⊆ S)
  have hdiff_eq :
      nullExpectedOddCut p1 D - nullExpectedOddCut p0 D =
        ∑ e ∈ cutS, ((p1 e : ℝ) - (p0 e : ℝ)) := by
    rw [nullExpectedOddCut_def, nullExpectedOddCut_def, ← Finset.sum_sub_distrib]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun e he hnot ↦ ?_
    have heS : ¬(e : Finset (Fin N)) ⊆ S := fun h ↦ hnot (Finset.mem_filter.mpr ⟨he, h⟩)
    dsimp only [p1]; rw [coe_plantedProb_of_not_subset p0 S ρ heS, sub_self]
  have hcutS_card : (cutS.card : ℝ) ≤ (D.card : ℝ) * (n : ℝ) ^ (m - 1) := by
    have hsub_bi :
        cutS ⊆ D.biUnion fun v ↦
          (subHyperedges m S).filter (fun e : Hyperedge m N ↦ v ∈ (e : Finset (Fin N))) := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨hodd, heS⟩
      have hodd_card : Odd ((e : Finset (Fin N)) ∩ D).card := mem_oddCutHyperedges_iff.mp hodd
      have hne : ((e : Finset (Fin N)) ∩ D).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; intro hemp
        rw [hemp, Finset.card_empty] at hodd_card; exact Nat.not_odd_zero hodd_card
      rcases hne with ⟨v, hv⟩
      rcases Finset.mem_inter.mp hv with ⟨hve, hvD⟩
      exact Finset.mem_biUnion.mpr ⟨v, hvD,
        Finset.mem_filter.mpr ⟨mem_subHyperedges_iff.mpr heS, hve⟩⟩
    have hper_v : ∀ v ∈ D,
        (((subHyperedges m S).filter
            (fun e : Hyperedge m N ↦ v ∈ (e : Finset (Fin N)))).card : ℝ) ≤
          (n : ℝ) ^ (m - 1) := by
      intro v _
      let Fv : Finset (Hyperedge m N) :=
        (subHyperedges m S).filter (fun e : Hyperedge m N ↦ v ∈ (e : Finset (Fin N)))
      have hinj :
          Set.InjOn (fun e : Hyperedge m N ↦ (e : Finset (Fin N)).erase v)
            (Fv : Set (Hyperedge m N)) := by
        intro e₁ he₁ e₂ he₂ heq
        have hv₁ : v ∈ (e₁ : Finset (Fin N)) := (Finset.mem_filter.mp he₁).2
        have hv₂ : v ∈ (e₂ : Finset (Fin N)) := (Finset.mem_filter.mp he₂).2
        apply Subtype.ext
        dsimp only at heq ⊢
        rw [← Finset.insert_erase hv₁, ← Finset.insert_erase hv₂, heq]
      have himg_sub :
          Fv.image (fun e : Hyperedge m N ↦ (e : Finset (Fin N)).erase v) ⊆
            S.powersetCard (m - 1) := by
        intro s hs
        rcases Finset.mem_image.mp hs with ⟨e, he, rfl⟩
        rcases Finset.mem_filter.mp he with ⟨heS, hve⟩
        refine Finset.mem_powersetCard.mpr ⟨(Finset.erase_subset v _).trans
          (mem_subHyperedges_iff.mp heS), ?_⟩
        rw [Finset.card_erase_of_mem hve, card_coe_hyperedge]
      have hcard_le : Fv.card ≤ n ^ (m - 1) := by
        calc
          Fv.card = (Fv.image (fun e : Hyperedge m N ↦
              (e : Finset (Fin N)).erase v)).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ (S.powersetCard (m - 1)).card := Finset.card_le_card himg_sub
          _ = n.choose (m - 1) := by rw [Finset.card_powersetCard, hS]
          _ ≤ n ^ (m - 1) := by
            have := Nat.descFactorial_le_pow n (m - 1)
            rw [Nat.descFactorial_eq_factorial_mul_choose] at this
            nlinarith [Nat.factorial_pos (m - 1)]
      exact_mod_cast hcard_le
    have h1 : (cutS.card : ℝ) ≤
        ∑ v ∈ D, (((subHyperedges m S).filter
          (fun e : Hyperedge m N ↦ v ∈ (e : Finset (Fin N)))).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub_bi).trans Finset.card_biUnion_le
    calc
      (cutS.card : ℝ) ≤ ∑ _v ∈ D, (n : ℝ) ^ (m - 1) := h1.trans (Finset.sum_le_sum hper_v)
      _ = (D.card : ℝ) * (n : ℝ) ^ (m - 1) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hdiff_le :
      nullExpectedOddCut p1 D - nullExpectedOddCut p0 D ≤
        (D.card : ℝ) * (n : ℝ) ^ (m - 1) * (wMax W / wMin W) ^ m := by
    rw [hdiff_eq]
    have hterm : ∀ e ∈ cutS, (p1 e : ℝ) - (p0 e : ℝ) ≤ ρ * (wMax W) ^ m := by
      intro e he
      have heS : (e : Finset (Fin N)) ⊆ S := (Finset.mem_filter.mp he).2
      dsimp only [p1]
      rw [coe_plantedProb_of_subset p0 S ρ heS (by linarith)
        (hρ1 e (mem_subHyperedges_iff.mpr heS))]
      have hw : (p0 e : ℝ) ≤ (wMax W) ^ m := by
        dsimp only [p0]; rw [coe_rankOneProb]
        calc
          ∏ i ∈ (e : Finset (Fin N)), (W i : ℝ)
            ≤ ∏ _i ∈ (e : Finset (Fin N)), wMax W := by
              gcongr with i
              · exact fun j _ ↦ unitInterval.nonneg (W j)
              · exact le_wMax W i
          _ = (wMax W) ^ m := by rw [Finset.prod_const, card_coe_hyperedge]
      nlinarith [unitInterval.nonneg (p0 e)]
    calc
      ∑ e ∈ cutS, ((p1 e : ℝ) - (p0 e : ℝ))
        ≤ ∑ _e ∈ cutS, ρ * (wMax W) ^ m := Finset.sum_le_sum hterm
      _ = (cutS.card : ℝ) * (ρ * (wMax W) ^ m) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((D.card : ℝ) * (n : ℝ) ^ (m - 1)) * (wMax W / wMin W) ^ m :=
          mul_le_mul hcutS_card (rank1_rho_mul_wMax_pow_le hm W hwMin hn.1 hS (by linarith) hρ1)
            (by positivity) (by positivity)
  have hm_sub_pos : 0 < m - 1 := by omega
  have hmn_add_N : m + n ≤ N := by nlinarith [hm, hn.1]
  have hcut_raw := nullExpectedOddCut_rankOneProb_ge hm W (by omega : m - 1 ≤ N - D.card)
  have h1 := (div_le_iff₀ (mul_pos (pow_pos hwMin m)
    (pow_pos (div_pos hN_pos hn_pos) (m - 1)))).mp hsc
  have hDc_ge_half : (N : ℝ) / 2 ≤ ((N - D.card : ℕ) : ℝ) := by
    have hsub : ((N - D.card : ℕ) : ℝ) = (N : ℝ) - (D.card : ℝ) := by
      exact_mod_cast Nat.cast_sub (hDn.trans hn.2.le)
    have hDn_r : (D.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hDn
    have h2n_r : 2 * (n : ℝ) ≤ (N : ℝ) := by
      have : 2 * n ≤ N := by nlinarith [hm]
      exact_mod_cast this
    linarith
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hm_sub_pos
  have hbase_ge :
      (1 / (2 * ((m - 1 : ℕ) : ℝ))) * (N : ℝ) ≤
        ((N - D.card : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ) := by
    rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) hm1_pos]
    nlinarith
  have hpow_N :
      (1 / (2 * ((m - 1 : ℕ) : ℝ))) ^ (m - 1) * (N : ℝ) ^ (m - 1) ≤
        (((N - D.card : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ)) ^ (m - 1) := by
    have h := pow_le_pow_left₀ (by positivity) hbase_ge (m - 1)
    rwa [mul_pow] at h
  have hcancel : (n : ℝ) ^ (m - 1) * ((N : ℝ) / (n : ℝ)) ^ (m - 1) = (N : ℝ) ^ (m - 1) := by
    rw [div_pow, mul_div_cancel₀ _ (pow_pos hn_pos (m - 1)).ne']
  have hstep :
      (D.card : ℝ) * (n : ℝ) ^ (m - 1) * (wMax W / wMin W) ^ m ≤
        δ' * ((D.card : ℝ) *
          (((N - D.card : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ)) ^ (m - 1) * (wMin W) ^ m) := by
    calc
      (D.card : ℝ) * (n : ℝ) ^ (m - 1) * (wMax W / wMin W) ^ m
        ≤ (D.card : ℝ) * (n : ℝ) ^ (m - 1) *
            (δ' * (1 / (2 * ((m - 1 : ℕ) : ℝ))) ^ (m - 1) *
              ((wMin W) ^ m * ((N : ℝ) / (n : ℝ)) ^ (m - 1))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = δ' * (D.card : ℝ) *
            ((1 / (2 * ((m - 1 : ℕ) : ℝ))) ^ (m - 1) *
              ((n : ℝ) ^ (m - 1) * ((N : ℝ) / (n : ℝ)) ^ (m - 1))) * (wMin W) ^ m := by ring
      _ ≤ δ' * (D.card : ℝ) *
            (((N - D.card : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ)) ^ (m - 1) * (wMin W) ^ m := by
          rw [hcancel]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow_N (by positivity)) (by positivity)
      _ = δ' * ((D.card : ℝ) *
            (((N - D.card : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ)) ^ (m - 1) * (wMin W) ^ m) := by ring
  have hdiff_le_δ' :
      nullExpectedOddCut p1 D - nullExpectedOddCut p0 D ≤ δ' * nullExpectedOddCut p0 D :=
    hdiff_le.trans (hstep.trans (mul_le_mul_of_nonneg_left hcut_raw hδ'0.le))
  linarith

private lemma planted_estimator_good_of_concentrated {m N n : ℕ} (hm : 2 ≤ m)
    (hn : m ≤ n ∧ n < N) (W : Fin N → unitInterval) (hwMin : 0 < wMin W)
    {δ δ' η : ℝ} (hδ_pos : 0 < δ) (hδ_lt_eighth : δ < 1 / 4) (hδ' : δ' = δ / 4)
    (hδ_low : |((1 - δ) * (1 - δ)) ^ m / (((1 + δ) / (1 - δ)) ^ (m - 1)) * (1 - δ) - 1| < η)
    (hδ_upp : |((1 + δ) * (1 + δ)) ^ m /
      (((1 - δ) / (1 + δ) - 2 * δ) ^ (m - 1)) * (1 + δ) - 1| < η)
    (hYX : (m : ℝ) * (((n : ℝ) / (N : ℝ)) * (wMax W / wMin W)) ≤ δ / ((1 + δ) * (1 + δ)))
    (hW_univ : |weightSum W Finset.univ ^ m / (m.factorial : ℝ) /
      nullExpectedEdges (rankOneProb (m := m) W) Finset.univ - 1| ≤ δ)
    (D : Finset (Fin N)) (hD1 : 1 ≤ D.card) (hDn : D.card ≤ n)
    (hCut_rat : |nullExpectedOddCut (rankOneProb (m := m) W) D /
      ((m : ℝ) * weightSum W D * weightSum W Finset.univ ^ (m - 1) / (m.factorial : ℝ)) - 1| ≤ δ)
    (hW_D : |weightSum W D ^ m / (m.factorial : ℝ) /
      nullExpectedEdges (rankOneProb (m := m) W) D - 1| ≤ δ)
    (p₁ : Hyperedge m N → unitInterval)
    (hEV0_pos : 0 < nullExpectedEdges (rankOneProb (m := m) W) Finset.univ)
    (hCut0_pos : 0 < nullExpectedOddCut (rankOneProb (m := m) W) D)
    (hEV1_bounds : nullExpectedEdges (rankOneProb (m := m) W) Finset.univ ≤
        nullExpectedEdges p₁ Finset.univ ∧
      nullExpectedEdges p₁ Finset.univ ≤
        (1 + δ') * nullExpectedEdges (rankOneProb (m := m) W) Finset.univ)
    (hCut1_bounds : nullExpectedOddCut (rankOneProb (m := m) W) D ≤
        nullExpectedOddCut p₁ D ∧
      nullExpectedOddCut p₁ D ≤
        (1 + δ') * nullExpectedOddCut (rankOneProb (m := m) W) D)
    (ω : HypergraphSample m N)
    (hAV1_good : |subEdgeCount Finset.univ ω / nullExpectedEdges p₁ Finset.univ - 1| ≤ δ')
    (hCut1_good : |oddCutEdgeCount D ω / nullExpectedOddCut p₁ D - 1| ≤ δ') :
    |adaptiveEdgeEstimator D ω / nullExpectedEdges (rankOneProb (m := m) W) D - 1| ≤ η := by
  let p₀ := rankOneProb (m := m) W
  have hδ'0 : 0 < δ' := by rw [hδ']; linarith
  have hδ'_le : δ' ≤ δ := by rw [hδ']; linarith
  have hprod : (1 + δ') * (1 + δ') ≤ 1 + δ := by rw [hδ']; nlinarith
  have hAV0_good : |subEdgeCount Finset.univ ω / nullExpectedEdges p₀ Finset.univ - 1| ≤ δ := by
    rw [abs_le] at hAV1_good ⊢
    have h1 : (1 - δ') * nullExpectedEdges p₁ Finset.univ ≤ subEdgeCount Finset.univ ω :=
      (le_div_iff₀ (hEV0_pos.trans_le hEV1_bounds.1)).mp (by linarith [hAV1_good.1])
    have h2 : subEdgeCount Finset.univ ω ≤ (1 + δ') * nullExpectedEdges p₁ Finset.univ :=
      (div_le_iff₀ (hEV0_pos.trans_le hEV1_bounds.1)).mp (by linarith [hAV1_good.2])
    refine ⟨?_, ?_⟩
    · have hlow : (1 - δ) * nullExpectedEdges p₀ Finset.univ ≤
          (1 - δ') * nullExpectedEdges p₁ Finset.univ := by
        nlinarith [hEV1_bounds.1, hEV0_pos]
      have hdiv := (le_div_iff₀ hEV0_pos).mpr (hlow.trans h1)
      linarith
    · have hupp : (1 + δ') * nullExpectedEdges p₁ Finset.univ ≤
          (1 + δ) * nullExpectedEdges p₀ Finset.univ := by
        nlinarith [hEV1_bounds.2, hEV0_pos]
      have hdiv := (div_le_iff₀ hEV0_pos).mpr (h2.trans hupp)
      linarith
  have hCut0_good : |oddCutEdgeCount D ω / nullExpectedOddCut p₀ D - 1| ≤ δ := by
    rw [abs_le] at hCut1_good ⊢
    have h1 : (1 - δ') * nullExpectedOddCut p₁ D ≤ oddCutEdgeCount D ω :=
      (le_div_iff₀ (hCut0_pos.trans_le hCut1_bounds.1)).mp (by linarith [hCut1_good.1])
    have h2 : oddCutEdgeCount D ω ≤ (1 + δ') * nullExpectedOddCut p₁ D :=
      (div_le_iff₀ (hCut0_pos.trans_le hCut1_bounds.1)).mp (by linarith [hCut1_good.2])
    refine ⟨?_, ?_⟩
    · have hlow : (1 - δ) * nullExpectedOddCut p₀ D ≤
          (1 - δ') * nullExpectedOddCut p₁ D := by
        nlinarith [hCut1_bounds.1, hCut0_pos]
      have hdiv := (le_div_iff₀ hCut0_pos).mpr (hlow.trans h1)
      linarith
    · have hupp : (1 + δ') * nullExpectedOddCut p₁ D ≤
          (1 + δ) * nullExpectedOddCut p₀ D := by
        nlinarith [hCut1_bounds.2, hCut0_pos]
      have hdiv := (div_le_iff₀ hCut0_pos).mpr (h2.trans hupp)
      linarith
  have hdet := rank1_adaptiveEdgeEstimator_deterministic_bounds hm hn W hwMin hδ_pos
    hδ_lt_eighth hδ_low hδ_upp hYX hW_univ D hD1 hDn hCut_rat ω hAV0_good hCut0_good
  exact hdet.2 hW_D

private lemma rank1_wMin_mul_rpow_tendsto_atTop {m : ℕ} (hm : 2 ≤ m) {N n : ℕ → ℕ}
    (W : ∀ k, Fin (N k) → unitInterval) {δm : ℝ} (hn : ∀ k, m ≤ n k ∧ n k < N k)
    (hRank1 : RankOneHeterogeneityCond (m := m) W n δm)
    (hshift_tendsto :
      Filter.Tendsto
        (fun k ↦
          ((wMax (W k) / wMin (W k)) ^ m) /
            ((wMin (W k)) ^ m * ((N k : ℝ) / (n k : ℝ)) ^ (m - 1)))
        Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun k ↦ (wMin (W k)) ^ m * ((N k : ℝ) / (n k : ℝ)) ^ (m - 1))
      Filter.atTop Filter.atTop := by
  have hm1 : 1 ≤ m := by omega
  have hm_sub_pos : 0 < m - 1 := by omega
  have hpos : ∀ᶠ k in Filter.atTop,
      (((wMin (W k)) ^ m * ((N k : ℝ) / (n k : ℝ)) ^ (m - 1)))⁻¹ ∈ Set.Ioi (0 : ℝ) := by
    filter_upwards [hRank1.eventually_wMin_pos] with k hwMin
    have hn_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr (hm1.trans (hn k).1)
    have hN_pos : (0 : ℝ) < (N k : ℝ) := Nat.cast_pos.mpr (by have := (hn k).2; omega)
    exact inv_pos.mpr (mul_pos (pow_pos hwMin m) (pow_pos (div_pos hN_pos hn_pos) (m - 1)))
  have hinv0 :
      Filter.Tendsto (fun k ↦
          (((wMin (W k)) ^ m * ((N k : ℝ) / (n k : ℝ)) ^ (m - 1)))⁻¹)
        Filter.atTop (nhds 0) := by
    refine squeeze_zero'
      (Eventually.of_forall fun k ↦ inv_nonneg.mpr
        (mul_nonneg (pow_nonneg (wMin_nonneg (W k)) m)
          (pow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (m - 1))))
      ?_ hshift_tendsto
    filter_upwards [hRank1.eventually_wMin_pos] with k hwMin
    have hN0 : 0 < N k := by have := (hn k).2; omega
    have hge1 : 1 ≤ (wMax (W k) / wMin (W k)) ^ m :=
      one_le_pow₀ ((one_le_div hwMin).mpr
        ((wMin_le (W k) ⟨0, hN0⟩).trans (le_wMax (W k) ⟨0, hN0⟩)))
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_right hge1 (by positivity)
  exact (Tendsto.inv_tendsto_nhdsGT_zero
    (tendsto_nhdsWithin_iff.mpr ⟨hinv0, hpos⟩)).congr fun _ ↦ inv_inv _

private lemma plantedMeasure_real_abs_sum_div_sub_one_gt_le {m N : ℕ}
    (p : Hyperedge m N → unitInterval) (S : Finset (Fin N)) (ρ : ℝ)
    (s : Finset (Hyperedge m N)) {μ δ : ℝ} (hμ_eq : ∑ e ∈ s, (plantedProb p S ρ e : ℝ) = μ)
    (hμ : 0 < μ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (plantedMeasure p S ρ).real {ω | |(∑ e ∈ s, (ω e : ℝ)) / μ - 1| > δ} ≤
      Real.exp (-μ * klRate δ) + Real.exp (-μ * klRate (-δ)) := by
  have hae_meas : ∀ e : Hyperedge m N,
      AEMeasurable (fun ω : HypergraphSample m N ↦ (ω e : ℝ)) (plantedMeasure p S ρ) :=
    fun e ↦ measurable_from_top.comp_aemeasurable (hasLaw_eval_plantedMeasure p S ρ e).aemeasurable
  have hae_icc : ∀ e : Hyperedge m N,
      ∀ᵐ ω ∂(plantedMeasure p S ρ), (ω e : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    intro e
    have h01 : ∀ᵐ ω ∂(plantedMeasure p S ρ), ω e ∈ ({0, 1} : Set ℕ) := by
      have hm : Measurable (fun x : ℕ ↦ x ∈ ({0, 1} : Set ℕ)) := measurable_from_top
      rw [(hasLaw_eval_plantedMeasure p S ρ e).ae_iff hm, ae_iff]
      exact bernoulliMeasure_apply_of_notMem_of_notMem (plantedProb p S ρ e)
        MeasurableSpace.measurableSet_top (by simp) (by simp)
    refine h01.mono fun ω hω ↦ ?_
    rcases Set.mem_insert_iff.mp hω with h0 | h1
    · simp [h0]
    · rw [Set.mem_singleton_iff] at h1; simp [h1]
  have hsum : (∑ e ∈ s, ∫ ω, (ω e : ℝ) ∂(plantedMeasure p S ρ)) = μ := by
    have hint : ∀ e : Hyperedge m N,
        ∫ ω, (ω e : ℝ) ∂(plantedMeasure p S ρ) = (plantedProb p S ρ e : ℝ) := by
      intro e
      have hlaw1 := hasLaw_eval_plantedMeasure p S ρ e
      have hlaw0 := hasLaw_eval_nullMeasure (plantedProb p S ρ) e
      have h1 : ∫ ω, (ω e : ℝ) ∂(plantedMeasure p S ρ) =
          ∫ x : ℕ, (x : ℝ) ∂Ber((1 : ℕ), 0, plantedProb p S ρ e) := by
        rw [← hlaw1.map_eq,
          integral_map hlaw1.aemeasurable measurable_from_top.aestronglyMeasurable]
      have h0 : ∫ ω, (ω e : ℝ) ∂(nullMeasure (plantedProb p S ρ)) =
          ∫ x : ℕ, (x : ℝ) ∂Ber((1 : ℕ), 0, plantedProb p S ρ e) := by
        rw [← hlaw0.map_eq,
          integral_map hlaw0.aemeasurable measurable_from_top.aestronglyMeasurable]
      rw [h1, ← h0, integral_cast_eval_nullMeasure]
    simp_rw [hint]; exact hμ_eq
  have hupp :=
    (iIndepFun_cast_eval_plantedMeasure p S ρ).measureReal_sum_ge_one_add_mul_le_exp_bennettRate
      (s := s) (fun e _ ↦ hae_meas e) (fun e _ ↦ hae_icc e) hδ0.le
  have hlow :=
    (iIndepFun_cast_eval_plantedMeasure p S ρ).measureReal_sum_le_one_sub_mul_le_exp_bennettRate
      (s := s) (fun e _ ↦ hae_meas e) (fun e _ ↦ hae_icc e) hδ0.le hδ1
  rw [hsum, ← klRate_def] at hupp hlow
  have hsub :
      {ω : HypergraphSample m N | |(∑ e ∈ s, (ω e : ℝ)) / μ - 1| > δ} ⊆
        {ω | (1 + δ) * μ ≤ ∑ e ∈ s, (ω e : ℝ)} ∪
          {ω | ∑ e ∈ s, (ω e : ℝ) ≤ (1 - δ) * μ} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, gt_iff_lt, lt_abs] at hω
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    rcases hω with hgt | hlt
    · left
      have h1 : δ + 1 < (∑ e ∈ s, (ω e : ℝ)) / μ := by linarith
      exact ((lt_div_iff₀ hμ).mp h1).le.trans_eq' (by ring)
    · right
      have h1 : (∑ e ∈ s, (ω e : ℝ)) / μ < 1 - δ := by linarith
      exact ((div_lt_iff₀ hμ).mp h1).le
  exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans (add_le_add hupp hlow)

private lemma rank1_plantedMeasure_adaptiveEdgeEstimator_step_le {m N n : ℕ} (hm : 2 ≤ m)
    (W : Fin N → unitInterval) {S : Finset (Fin N)} {ρ δ δ' η M_exp : ℝ}
    (hS : S.card = n) (hn : m ≤ n ∧ n < N) (hn1 : 1 ≤ n) (hwMin : 0 < wMin W)
    (hδ_pos : 0 < δ) (hδ_lt_eighth : δ < 1 / 4) (hδ' : δ' = δ / 4)
    (hδ_low : |((1 - δ) * (1 - δ)) ^ m / (((1 + δ) / (1 - δ)) ^ (m - 1)) * (1 - δ) - 1| < η)
    (hδ_upp : |((1 + δ) * (1 + δ)) ^ m /
      (((1 - δ) / (1 + δ) - 2 * δ) ^ (m - 1)) * (1 + δ) - 1| < η)
    (hρ : 1 < ρ ∧ ∀ e ∈ subHyperedges m S, ρ * (rankOneProb (m := m) W e : ℝ) ≤ 1)
    (hW_rat : ∀ D' : Finset (Fin N), (n : ℝ) ^ (1 / ((m : ℝ) + 1)) ≤ (D'.card : ℝ) →
      |(weightSum W D') ^ m / (m.factorial : ℝ) /
        nullExpectedEdges (rankOneProb (m := m) W) D' - 1| ≤ δ)
    (hCut_rat : ∀ D' : Finset (Fin N), 1 ≤ D'.card → D'.card ≤ n →
      |nullExpectedOddCut (rankOneProb (m := m) W) D' /
        ((m : ℝ) * weightSum W D' * (weightSum W Finset.univ) ^ (m - 1) / (m.factorial : ℝ)) -
        1| ≤ δ)
    (hYX : (m : ℝ) * (((n : ℝ) / (N : ℝ)) * (wMax W / wMin W)) ≤ δ / ((1 + δ) * (1 + δ)))
    (hcard_opt : (n : ℝ) ^ (1 / ((m : ℝ) + 1)) ≤
      ((optimalSignalSubset (rankOneProb (m := m) W) S).card : ℝ))
    (hmnN_r : (n : ℝ) / (N : ℝ) < 1 / (m : ℝ))
    (hsc : ((wMax W / wMin W) ^ m) / ((wMin W) ^ m * ((N : ℝ) / (n : ℝ)) ^ (m - 1)) ≤
      δ' * (1 / (2 * ((m - 1 : ℕ) : ℝ))) ^ (m - 1))
    (hsu : ((wMax W / wMin W) ^ m) / ((wMin W) ^ m * ((N : ℝ) / (n : ℝ)) ^ (m - 1)) ≤
      δ' * (1 / (m : ℝ)) ^ m)
    (hM_eq : M_exp = min ((1 / (m : ℝ)) ^ m * ((wMin W) ^ m * ((N : ℝ) / (n : ℝ)) ^ (m - 1)))
      ((1 / (2 * ((m - 1 : ℕ) : ℝ))) ^ (m - 1) *
        ((wMin W) ^ m * ((N : ℝ) / (n : ℝ)) ^ (m - 1))))
    (hM1 : 1 ≤ M_exp) :
    (plantedMeasure (rankOneProb (m := m) W) S ρ).real
        {ω | |adaptiveEdgeEstimator (optimalSignalSubset (rankOneProb (m := m) W) S) ω /
              nullExpectedEdges (rankOneProb (m := m) W)
                (optimalSignalSubset (rankOneProb (m := m) W) S) - 1| > η} ≤
      4 * Real.exp (-min (klRate δ') (klRate (-δ')) * M_exp) := by
  have hm1 : 1 ≤ m := by omega
  have hm_sub_pos : 0 < m - 1 := by omega
  have hm_pos_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hN0 : 0 < N := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN0
  have hδ'0 : 0 < δ' := by linarith
  have hδ'1 : δ' < 1 := by linarith
  have hkl_pos : 0 < min (klRate δ') (klRate (-δ')) :=
    lt_min (klRate_pos hδ'0)
      (lt_of_lt_of_le (by positivity) (sq_div_two_le_klRate_neg hδ'0.le hδ'1))
  let p := rankOneProb (m := m) W
  let D := optimalSignalSubset p S
  let cm' : ℝ := (1 / (2 * ((m - 1 : ℕ) : ℝ))) ^ (m - 1)
  have hmnN : m * n ≤ N := by
    have h1 := (div_lt_div_iff₀ hN_pos hm_pos_r).mp hmnN_r
    exact_mod_cast (by linarith : (m : ℝ) * (n : ℝ) ≤ (N : ℝ))
  have hmn_add_N : m + n ≤ N := by nlinarith [hm, hn.1]
  have hDn : D.card ≤ n := hS ▸ optimalSignalSubset_card_le p S
  have hD1 : 1 ≤ D.card := by
    have h1 : (1 : ℝ) ≤ (D.card : ℝ) :=
      (Real.one_le_rpow (by exact_mod_cast hn1) (by positivity)).trans hcard_opt
    exact_mod_cast h1
  have hUniv_low :
      (n : ℝ) ^ (1 / ((m : ℝ) + 1)) ≤ ((Finset.univ : Finset (Fin N)).card : ℝ) := by
    rw [Finset.card_univ, Fintype.card_fin]
    have h1 : (n : ℝ) ^ (1 / ((m : ℝ) + 1)) ≤ (n : ℝ) := by
      calc
        (n : ℝ) ^ (1 / ((m : ℝ) + 1)) ≤ (n : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1)
            ((div_le_one (by positivity)).mpr
              (by linarith [show (0 : ℝ) ≤ (m : ℝ) by positivity]))
        _ = (n : ℝ) := Real.rpow_one _
    exact h1.trans (by exact_mod_cast hn.2.le)
  have hEV1_bounds := rank1_plantedProb_univ_bounds hm W hwMin hδ'0 hS hn hρ.1 hρ.2 hsu
  have hCut1_bounds := rank1_plantedProb_oddCut_bounds hm W hwMin hδ'0 hS hn hmnN hDn hρ.1 hρ.2 hsc
  have hEV0_ge :
      (1 / (m : ℝ)) ^ m * ((wMin W) ^ m * ((N : ℝ) / (n : ℝ)) ^ (m - 1)) ≤
        nullExpectedEdges p Finset.univ := by
    have h1 := nullExpectedEdges_rankOneProb_univ_ge hm1 (by omega : m ≤ N) W
    refine le_trans ?_ h1
    rw [div_eq_mul_inv, mul_pow, one_pow, one_mul]
    have hdiv_le : (N : ℝ) / (n : ℝ) ≤ (N : ℝ) := div_le_self hN_pos.le (by exact_mod_cast hn1)
    have hpow_le : ((N : ℝ) / (n : ℝ)) ^ (m - 1) ≤ (N : ℝ) ^ m :=
      (pow_le_pow_left₀ (by positivity) hdiv_le (m - 1)).trans
        (pow_le_pow_right₀ (by exact_mod_cast hN0) (by omega))
    calc
      ((m : ℝ)⁻¹) ^ m * ((wMin W) ^ m * ((N : ℝ) / (n : ℝ)) ^ (m - 1))
        ≤ ((m : ℝ)⁻¹) ^ m * ((wMin W) ^ m * (N : ℝ) ^ m) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_le (by positivity))
            (by positivity)
      _ = ((N : ℝ) / (m : ℝ)) ^ m * (wMin W) ^ m := by rw [div_eq_mul_inv, mul_pow]; ring
  have hCut0_ge :
      cm' * ((wMin W) ^ m * ((N : ℝ) / (n : ℝ)) ^ (m - 1)) ≤ nullExpectedOddCut p D := by
    have h1 := nullExpectedOddCut_rankOneProb_ge hm W (by omega : m - 1 ≤ N - D.card)
    have hD_ge1 : (1 : ℝ) ≤ (D.card : ℝ) := by exact_mod_cast hD1
    have hdiv_ge : (1 / 2) * ((N : ℝ) / (n : ℝ)) ≤
        ((N - D.card : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ) := by
      have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hm_sub_pos
      have hm1_le_n : ((m - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (by omega : m - 1 ≤ n)
      have hsub : ((N - D.card : ℕ) : ℝ) = (N : ℝ) - (D.card : ℝ) := by
        exact_mod_cast Nat.cast_sub (hDn.trans hn.2.le)
      have hDn_r : (D.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hDn
      have h2nN_r : 2 * (n : ℝ) ≤ (N : ℝ) := by
        have : 2 * n ≤ N := by nlinarith [hm]
        exact_mod_cast this
      have hhalf_le : (N : ℝ) / 2 ≤ (N : ℝ) - (D.card : ℝ) := by linarith
      rw [hsub, one_div_mul_eq_div, div_div, div_le_div_iff₀ (by positivity) hm1_pos]
      nlinarith only [hhalf_le, hm1_le_n, hm1_pos, hn_pos]
    have hcm'_le_half : cm' ≤ (1 / 2) ^ (m - 1) := by
      dsimp only [cm']; refine pow_le_pow_left₀ (by positivity) ?_ (m - 1)
      have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hm_sub_pos
      have h1_le : (1 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m - 1)
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
    have hpow_ge :
        ((1 / 2) * ((N : ℝ) / (n : ℝ))) ^ (m - 1) ≤
          (((N - D.card : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ)) ^ (m - 1) :=
      pow_le_pow_left₀ (by positivity) hdiv_ge (m - 1)
    have hprod1 :
        (1 / 2) ^ (m - 1) * ((N : ℝ) / (n : ℝ)) ^ (m - 1) ≤
          (D.card : ℝ) * (((N - D.card : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ)) ^ (m - 1) := by
      rw [← mul_pow]
      exact (one_mul _).symm.trans_le (mul_le_mul hD_ge1 hpow_ge (by positivity) (by positivity))
    calc
      cm' * ((wMin W) ^ m * ((N : ℝ) / (n : ℝ)) ^ (m - 1))
        ≤ (1 / 2) ^ (m - 1) * ((wMin W) ^ m * ((N : ℝ) / (n : ℝ)) ^ (m - 1)) :=
          mul_le_mul_of_nonneg_right hcm'_le_half (by positivity)
      _ = ((1 / 2) ^ (m - 1) * ((N : ℝ) / (n : ℝ)) ^ (m - 1)) * (wMin W) ^ m := by ring
      _ ≤ (D.card : ℝ) * (((N - D.card : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ)) ^ (m - 1) *
            (wMin W) ^ m :=
          mul_le_mul_of_nonneg_right hprod1 (by positivity)
      _ ≤ nullExpectedOddCut p D := h1
  have hEV0_pos : 0 < nullExpectedEdges p Finset.univ := by
    have hle : M_exp ≤ (1 / (m : ℝ)) ^ m * ((wMin W) ^ m * ((N : ℝ) / (n : ℝ)) ^ (m - 1)) := by
      rw [hM_eq]; exact min_le_left _ _
    linarith
  have hCut0_pos : 0 < nullExpectedOddCut p D := by
    have hle : M_exp ≤ cm' * ((wMin W) ^ m * ((N : ℝ) / (n : ℝ)) ^ (m - 1)) := by
      rw [hM_eq]; exact min_le_right _ _
    linarith
  let p₁ := plantedProb p S ρ
  have hsub :
      {ω : HypergraphSample m N |
        |adaptiveEdgeEstimator D ω / nullExpectedEdges p D - 1| > η} ⊆
        {ω | |subEdgeCount Finset.univ ω / nullExpectedEdges p₁ Finset.univ - 1| > δ'} ∪
          {ω | |oddCutEdgeCount D ω / nullExpectedOddCut p₁ D - 1| > δ'} := by
    intro ω hbad
    by_contra hgood
    simp only [Set.mem_union, Set.mem_ofPred_eq, gt_iff_lt, not_or, not_lt] at hgood
    rcases hgood with ⟨hAV1_good, hCut1_good⟩
    exact hbad.not_ge (planted_estimator_good_of_concentrated hm hn W hwMin hδ_pos
      hδ_lt_eighth hδ' hδ_low hδ_upp hYX (hW_rat Finset.univ hUniv_low) D hD1 hDn
      (hCut_rat D hD1 hDn) (hW_rat D hcard_opt) p₁ hEV0_pos hCut0_pos
      hEV1_bounds hCut1_bounds ω hAV1_good hCut1_good)
  have hEV1_ge_M : M_exp ≤ nullExpectedEdges p₁ Finset.univ := by
    have hle : M_exp ≤ (1 / (m : ℝ)) ^ m * ((wMin W) ^ m * ((N : ℝ) / (n : ℝ)) ^ (m - 1)) := by
      rw [hM_eq]; exact min_le_left _ _
    linarith [hEV0_ge, hEV1_bounds.1]
  have hCut1_ge_M : M_exp ≤ nullExpectedOddCut p₁ D := by
    have hle : M_exp ≤ cm' * ((wMin W) ^ m * ((N : ℝ) / (n : ℝ)) ^ (m - 1)) := by
      rw [hM_eq]; exact min_le_right _ _
    linarith [hCut0_ge, hCut1_bounds.1]
  have hch_AV :
      (plantedMeasure p S ρ).real
          {ω | |subEdgeCount Finset.univ ω / nullExpectedEdges p₁ Finset.univ - 1| > δ'} ≤
        Real.exp (-nullExpectedEdges p₁ Finset.univ * klRate δ') +
          Real.exp (-nullExpectedEdges p₁ Finset.univ * klRate (-δ')) := by
    simpa only [subEdgeCount_def] using
      plantedMeasure_real_abs_sum_div_sub_one_gt_le p S ρ (subHyperedges m Finset.univ)
        (nullExpectedEdges_def p₁ Finset.univ).symm (hEV0_pos.trans_le hEV1_bounds.1) hδ'0 hδ'1
  have hch_Cut :
      (plantedMeasure p S ρ).real
          {ω | |oddCutEdgeCount D ω / nullExpectedOddCut p₁ D - 1| > δ'} ≤
        Real.exp (-nullExpectedOddCut p₁ D * klRate δ') +
          Real.exp (-nullExpectedOddCut p₁ D * klRate (-δ')) := by
    simpa only [oddCutEdgeCount_def] using
      plantedMeasure_real_abs_sum_div_sub_one_gt_le p S ρ (oddCutHyperedges m D)
        (nullExpectedOddCut_def p₁ D).symm (hCut0_pos.trans_le hCut1_bounds.1) hδ'0 hδ'1
  have hkl_le_left : min (klRate δ') (klRate (-δ')) ≤ klRate δ' := min_le_left _ _
  have hkl_le_right : min (klRate δ') (klRate (-δ')) ≤ klRate (-δ') := min_le_right _ _
  have hb1 :
      Real.exp (-nullExpectedEdges p₁ Finset.univ * klRate δ') ≤
        Real.exp (-min (klRate δ') (klRate (-δ')) * M_exp) := by
    refine Real.exp_le_exp.mpr ?_
    have hmul : min (klRate δ') (klRate (-δ')) * M_exp ≤
        klRate δ' * nullExpectedEdges p₁ Finset.univ :=
      mul_le_mul hkl_le_left hEV1_ge_M (by linarith) (klRate_pos hδ'0).le
    linarith
  have hb2 :
      Real.exp (-nullExpectedEdges p₁ Finset.univ * klRate (-δ')) ≤
        Real.exp (-min (klRate δ') (klRate (-δ')) * M_exp) := by
    refine Real.exp_le_exp.mpr ?_
    have hmul : min (klRate δ') (klRate (-δ')) * M_exp ≤
        klRate (-δ') * nullExpectedEdges p₁ Finset.univ :=
      mul_le_mul hkl_le_right hEV1_ge_M (by linarith) (hkl_pos.le.trans hkl_le_right)
    linarith
  have hb3 :
      Real.exp (-nullExpectedOddCut p₁ D * klRate δ') ≤
        Real.exp (-min (klRate δ') (klRate (-δ')) * M_exp) := by
    refine Real.exp_le_exp.mpr ?_
    have hmul : min (klRate δ') (klRate (-δ')) * M_exp ≤
        klRate δ' * nullExpectedOddCut p₁ D :=
      mul_le_mul hkl_le_left hCut1_ge_M (by linarith) (klRate_pos hδ'0).le
    linarith
  have hb4 :
      Real.exp (-nullExpectedOddCut p₁ D * klRate (-δ')) ≤
        Real.exp (-min (klRate δ') (klRate (-δ')) * M_exp) := by
    refine Real.exp_le_exp.mpr ?_
    have hmul : min (klRate δ') (klRate (-δ')) * M_exp ≤
        klRate (-δ') * nullExpectedOddCut p₁ D :=
      mul_le_mul hkl_le_right hCut1_ge_M (by linarith) (hkl_pos.le.trans hkl_le_right)
    linarith
  exact ((measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_union_le _ _)).trans
    (by linarith [hch_AV, hch_Cut, hb1, hb2, hb3, hb4])

/-- **Planted consistency of $\widehat{p}_{D^*_{S_k}, m}$ under $\mathbb{P}_{S_k}$**: under
rank-1 heterogeneity and the planted-model assumptions on $S_k$ ($|S_k| = n_k$),
$$\widehat{p}_{D^*_{S_k}, m} = \bigl(1 + o_{\mathbb{P}_{S_k}}(1)\bigr)
  \mathbb{E}_0[A_{D^*_{S_k}}].$$ -/
theorem rank1_plantedMeasure_adaptiveEdgeEstimator_consistent_at {m : ℕ} (hm : 2 ≤ m)
    {N n : ℕ → ℕ} (W : ∀ k, Fin (N k) → unitInterval) (ρ : ∀ k, Finset (Fin (N k)) → ℝ)
    {δm : ℝ} (hn : ∀ k, m ≤ n k ∧ n k < N k)
    (hn_top : Filter.Tendsto n Filter.atTop Filter.atTop)
    (hnoN : Filter.Tendsto (fun k ↦ (n k : ℝ) / (N k : ℝ)) Filter.atTop (nhds 0))
    (hRank1 : RankOneHeterogeneityCond (m := m) W n δm)
    (hρ : ∀ k (S : Finset (Fin (N k))), S.card = n k →
      1 < ρ k S ∧ ∀ e ∈ subHyperedges m S, ρ k S * (rankOneProb (m := m) (W k) e : ℝ) ≤ 1)
    (S : ∀ k, Finset (Fin (N k))) (hS : ∀ k, (S k).card = n k)
    {η : ℝ} (hη : 0 < η) :
    Filter.Tendsto
      (fun k ↦
        (plantedMeasure (rankOneProb (m := m) (W k)) (S k) (ρ k (S k))).real
          {ω | |adaptiveEdgeEstimator (optimalSignalSubset (rankOneProb (m := m) (W k)) (S k)) ω /
                nullExpectedEdges (rankOneProb (m := m) (W k))
                  (optimalSignalSubset (rankOneProb (m := m) (W k)) (S k)) - 1| > η})
      Filter.atTop (nhds 0) := by
  have hm1 : 1 ≤ m := by omega
  let fLow (s : ℝ) : ℝ := ((1 - s) * (1 - s)) ^ m / (((1 + s) / (1 - s)) ^ (m - 1)) * (1 - s)
  let fUpp (s : ℝ) : ℝ :=
    ((1 + s) * (1 + s)) ^ m / (((1 - s) / (1 + s) - 2 * s) ^ (m - 1)) * (1 + s)
  have hcont_low : ContinuousAt fLow 0 := by
    dsimp only [fLow]
    exact ContinuousAt.mul (ContinuousAt.div (by fun_prop)
      (ContinuousAt.pow (ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)) (m - 1))
      (by norm_num)) (by fun_prop)
  have hcont_upp : ContinuousAt fUpp 0 := by
    dsimp only [fUpp]
    exact ContinuousAt.mul (ContinuousAt.div (by fun_prop)
      (ContinuousAt.pow
        (ContinuousAt.sub (ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num))
          (by fun_prop))
        (m - 1))
      (by norm_num)) (by fun_prop)
  rcases Metric.continuousAt_iff.mp hcont_low η hη with ⟨δ₁, hδ₁_pos, hδ₁⟩
  rcases Metric.continuousAt_iff.mp hcont_upp η hη with ⟨δ₂, hδ₂_pos, hδ₂⟩
  let δ : ℝ := min (1 / 8) (min (δ₁ / 2) (δ₂ / 2))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hδ_lt_eighth : δ < 1 / 4 := (min_le_left _ _).trans_lt (by norm_num)
  have hδ_low : |fLow δ - 1| < η := by
    have hd : dist δ 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
      exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
    simpa [Real.dist_eq, show fLow 0 = 1 by simp [fLow]] using hδ₁ hd
  have hδ_upp : |fUpp δ - 1| < η := by
    have hd : dist δ 0 < δ₂ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
      exact ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by linarith)
    simpa [Real.dist_eq, show fUpp 0 = 1 by simp [fUpp]] using hδ₂ hd
  let δ' : ℝ := δ / 4
  have hδ'0 : 0 < δ' := by dsimp only [δ']; linarith
  have hδ'1 : δ' < 1 := by dsimp only [δ']; linarith
  have hkl_pos : 0 < min (klRate δ') (klRate (-δ')) :=
    lt_min (klRate_pos hδ'0)
      (lt_of_lt_of_le (by positivity) (sq_div_two_le_klRate_neg hδ'0.le hδ'1))
  have hW_ratio_ev :=
    rank1_weightSum_pow_div_nullExpectedEdges_tendsto_one hm W hn_top hRank1 hδ_pos
  have hCut_ratio_ev :=
    rank1_nullExpectedOddCut_div_tendsto_one hm W hn hnoN hRank1 hδ_pos
  have hYX_ev :
      ∀ᶠ k in Filter.atTop,
        (m : ℝ) * (((n k : ℝ) / (N k : ℝ)) * (wMax (W k) / wMin (W k))) ≤
          δ / ((1 + δ) * (1 + δ)) := by
    have hlim := (hRank1.tendsto_div_mul_wMax_div_wMin hm hn).const_mul (m : ℝ)
    rw [mul_zero] at hlim
    exact (hlim.eventually (gt_mem_nhds (by positivity))).mono fun _ hk ↦ hk.le
  have hhh1 : ∀ᶠ k in Filter.atTop, 1 ≤ n k ∧ n k < N k :=
    Eventually.of_forall fun k ↦ ⟨hm1.trans (hn k).1, (hn k).2⟩
  have hbranch2 := hRank1.tendsto_wMax_div_wMin_pow_div_wMin_mul_rpow hhh1
  have hRank_unfold := hRank1
  rw [rankOneHeterogeneityCond_def] at hRank_unfold
  have hexp_le : (m : ℝ) - 1 - δm ≤ (m : ℝ) - 1 := by
    have h1 := hRank_unfold.1; split_ifs at h1
    · linarith
    · linarith [h1.1]
  have hshift_tendsto :
      Filter.Tendsto
        (fun k ↦
          ((wMax (W k) / wMin (W k)) ^ m) /
            ((wMin (W k)) ^ m * ((N k : ℝ) / (n k : ℝ)) ^ (m - 1)))
        Filter.atTop (nhds 0) := by
    refine squeeze_zero'
      (Eventually.of_forall fun k ↦ div_nonneg (pow_nonneg (div_nonneg (wMax_nonneg _)
        (wMin_nonneg _)) m) (mul_nonneg (pow_nonneg (wMin_nonneg _) m)
          (pow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (m - 1))))
      ?_ hbranch2
    filter_upwards [hRank1.eventually_wMin_pos] with k hwMin
    have hn_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr (hm1.trans (hn k).1)
    have hN_pos : (0 : ℝ) < (N k : ℝ) := Nat.cast_pos.mpr (by have := (hn k).2; omega)
    have hNn_ge1 : (1 : ℝ) ≤ (N k : ℝ) / (n k : ℝ) :=
      (one_le_div hn_pos).mpr (by exact_mod_cast (hn k).2.le)
    have hrpow_le :
        ((N k : ℝ) / (n k : ℝ)) ^ ((m : ℝ) - 1 - δm) ≤ ((N k : ℝ) / (n k : ℝ)) ^ (m - 1) := by
      rw [← Real.rpow_natCast ((N k : ℝ) / (n k : ℝ)) (m - 1), Nat.cast_sub hm1, Nat.cast_one]
      exact Real.rpow_le_rpow_of_exponent_le hNn_ge1 hexp_le
    have hwMax_nn : 0 ≤ wMax (W k) :=
      hwMin.le.trans ((wMin_le (W k) ⟨0, by have := (hn k).2; omega⟩).trans
        (le_wMax (W k) ⟨0, by have := (hn k).2; omega⟩))
    exact div_le_div_of_nonneg_left (pow_nonneg (div_nonneg hwMax_nn hwMin.le) m)
      (mul_pos (pow_pos hwMin m) (Real.rpow_pos_of_pos (div_pos hN_pos hn_pos) _))
      (mul_le_mul_of_nonneg_left hrpow_le (pow_nonneg hwMin.le m))
  have hm_sub_pos : 0 < m - 1 := by omega
  let cm' : ℝ := (1 / (2 * ((m - 1 : ℕ) : ℝ))) ^ (m - 1)
  have hcm'_pos : 0 < cm' := by dsimp only [cm']; positivity
  have hshift_cut_ev :=
    (hshift_tendsto.eventually (gt_mem_nhds (by positivity : 0 < δ' * cm'))).mono fun _ h ↦ h.le
  have hshift_univ_ev :=
    (hshift_tendsto.eventually
      (gt_mem_nhds (by positivity : 0 < δ' * (1 / (m : ℝ)) ^ m))).mono fun _ h ↦ h.le
  let M_exp : ℕ → ℝ := fun k ↦
    min ((1 / (m : ℝ)) ^ m * ((wMin (W k)) ^ m * ((N k : ℝ) / (n k : ℝ)) ^ (m - 1)))
      (cm' * ((wMin (W k)) ^ m * ((N k : ℝ) / (n k : ℝ)) ^ (m - 1)))
  have hden_atTop := rank1_wMin_mul_rpow_tendsto_atTop hm W hn hRank1 hshift_tendsto
  have hM_atTop : Filter.Tendsto M_exp Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop.mpr fun B ↦ by
      have hc1 : 0 < (1 / (m : ℝ)) ^ m := by positivity
      filter_upwards [Filter.tendsto_atTop.mp (hden_atTop.const_mul_atTop hc1) B,
        Filter.tendsto_atTop.mp (hden_atTop.const_mul_atTop hcm'_pos) B] with k hk1 hk2
      exact le_min hk1 hk2
  have hexp_tendsto :
      Filter.Tendsto (fun k ↦ 4 * Real.exp (-min (klRate δ') (klRate (-δ')) * M_exp k))
        Filter.atTop (nhds 0) := by
    have hneg :
        Filter.Tendsto (fun k ↦ -min (klRate δ') (klRate (-δ')) * M_exp k)
          Filter.atTop Filter.atBot := by
      simpa only [neg_mul, Function.comp_def] using
        tendsto_neg_atTop_atBot.comp (hM_atTop.const_mul_atTop hkl_pos)
    simpa using (Real.tendsto_exp_atBot.comp hneg).const_mul 4
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hexp_tendsto
  filter_upwards [hW_ratio_ev, hCut_ratio_ev, hYX_ev,
    rank1lemma1_card_optimalSignalSubset_ge hm W hn hn_top hnoN hRank1,
    hn_top.eventually (Filter.eventually_ge_atTop 1),
    hRank1.eventually_wMin_pos,
    (hnoN.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / (m : ℝ)))),
    hshift_cut_ev, hshift_univ_ev,
    Filter.tendsto_atTop.mp hM_atTop 1] with
    k hW_rat hCut_rat hYX hcard_opt hn1 hwMin hmnN_r hsc hsu hM1
  exact rank1_plantedMeasure_adaptiveEdgeEstimator_step_le hm (W k) (hS k) (hn k) hn1 hwMin
    hδ_pos hδ_lt_eighth rfl hδ_low hδ_upp (hρ k (S k) (hS k)) hW_rat hCut_rat hYX
    (hcard_opt (S k) (hS k)) hmnN_r hsc hsu rfl hM1

end AdaptivePlantedConsistency

end Papers.arxiv_2104_04047
