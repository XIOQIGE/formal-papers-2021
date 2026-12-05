module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Grandoni, Rafail Ostrovsky, Yuval
   Rabani, Leonard J. Schulman, Rakesh Venkat, "A Refined Approximation for Euclidean k-Means",
   arXiv:2107.07358, https://arxiv.org/abs/2107.07358. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_07358.Case2Proof
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# End-to-End Approximation Guarantee for `euclideanKMeansAlg`

Proves that for any constant `ε > 0`, there exist fixed constants `(m, L, Kconst, eps1, δ₀)` such
that `euclideanKMeansAlg m L Kconst eps1 δ₀` outputs a feasible `≤ k`-center Euclidean `k`-Means
solution of cost at most `(ρ* + ε) * OPT` on every well-formed rational instance
(`main.tex:125-127`, `373-378`).

## Main results

* `Papers.arxiv_2107_07358.euclideanKMeansAlg_approx`: `(1 + √δ₀)² (1 + ε₁)³` approximation
  guarantee on every `WellFormed` rational `k`-Means instance.
* `Papers.arxiv_2107_07358.exists_params_for_eps`: existence of fixed rational/natural algorithm
  parameters achieving `(ρ* + ε)` for any `ε > 0`.
-/

public section

namespace Papers.arxiv_2107_07358

/-- Non-trivial branch `2 ≤ k < |dedup D|` of `euclideanKMeansAlg_approx`. -/
private theorem euclideanKMeansAlg_ge2 {m L Kconst dim k : ℕ} {eps1 δ₀ : ℚ}
    (hm : 1 ≤ m) (heps1_pos : 0 < eps1)
    (hm_eps : (1 : ℝ) / (m : ℝ) ≤ (eps1 : ℝ))
    (hL : 100000 * eps1.den ≤ L) (hKconst : L + 5000 * eps1.den ≤ Kconst)
    (hδ_lo : deltaStar ≤ (δ₀ : ℝ)) (hδ_hi : (δ₀ : ℝ) ≤ 4)
    (D : List RatPoint) (hDne : D ≠ []) (hDlen : ∀ x ∈ D, x.length = dim)
    (hk2 : 2 ≤ k) (hk_lt_U : k < (dedupRatPoints D).length) :
    let F := dkkrCandidates m D dim
    let cand1 := pseudoApproxAlg D F δ₀ eps1 (k - 1)
    let gonz := gonzalezKCenter D k
    let cands2 := case2Candidates D F dim L Kconst eps1 gonz
    let allCands := (gonz :: cand1 :: cands2).filter
      (fun S => !S.isEmpty && decide (S.length ≤ k))
    let best := pickBestCenters D allCands gonz
    best ≠ [] ∧
    best.length ≤ k ∧
    (∀ s ∈ best, s.length = dim) ∧
    (ratKMeansCost D best : ℝ) ≤
      (1 + Real.sqrt (δ₀ : ℝ)) ^ 2 * (1 + (eps1 : ℝ)) ^ 3 *
        optKMeansCost (Finset.univ : Finset (Fin D.length))
          (fun j => toEuclidean dim D[j]) k := by
  classical
  dsimp only []
  have hk1 : 1 ≤ k := by omega
  set p : Fin D.length → EuclideanSpace ℝ (Fin dim) := fun j => toEuclidean dim D[j]
  set OPT := optKMeansCost (Finset.univ : Finset (Fin D.length)) p k
  have hOPT_nn : 0 ≤ OPT := optKMeansCost_nonneg Finset.univ p hk1
  have heps1_r_nn : (0 : ℝ) ≤ (eps1 : ℝ) := by exact_mod_cast heps1_pos.le
  have hρ_gt3 : (3 : ℝ) ≤ (1 + Real.sqrt (δ₀ : ℝ)) ^ 2 := by
    have h2 : (2 : ℝ) < deltaStar := two_lt_deltaStar
    have hs : (1 : ℝ) ≤ Real.sqrt deltaStar := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt deltaStar := Real.sqrt_le_sqrt (by linarith)
    have hs' := Real.sqrt_le_sqrt hδ_lo
    nlinarith
  set F := dkkrCandidates m D dim
  have hFlen : ∀ y ∈ F, y.length = dim := dkkrCandidates_length_eq hDlen
  have hDF : ∀ x ∈ D, x ∈ F := fun x hx => mem_dkkrCandidates_of_mem hx
  have hFne : F ≠ [] := by
    cases hD : D with
    | nil => exact absurd hD hDne
    | cons a _ =>
      intro h
      have := hDF a (by rw [hD]; exact List.mem_cons_self)
      rw [h] at this; cases this
  set FE : Finset (EuclideanSpace ℝ (Fin dim)) := (F.map (toEuclidean dim)).toFinset
  have hFEne : FE.Nonempty := by
    cases hF : F with
    | nil => exact absurd hF hFne
    | cons y _ => exact ⟨toEuclidean dim y, List.mem_toFinset.mpr (by simp [hF])⟩
  -- Discretization bound: `OPT_F ≤ (1 + 1 / m) * OPT ≤ (1 + eps1) * OPT`.
  have hdisc : optKMeansCostOn Finset.univ p FE k ≤ (1 + (eps1 : ℝ)) * OPT := by
    have hDfin : (Finset.univ : Finset (Fin D.length)).Nonempty :=
      ⟨⟨0, List.length_pos_of_ne_nil hDne⟩, Finset.mem_univ _⟩
    have hdkkr := dkkr03_discretization (Finset.univ : Finset (Fin D.length)) hDfin p hk1 hm
    have himg_eq : (Finset.univ : Finset (Fin D.length)).image p =
        (D.map (toEuclidean dim)).toFinset := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, List.mem_toFinset,
        List.mem_map, p]
      constructor
      · rintro ⟨j, rfl⟩; exact ⟨D[j], List.getElem_mem j.isLt, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
        exact ⟨⟨j, hj⟩, rfl⟩
    have hsub_F : dkkrCentroids ((Finset.univ : Finset (Fin D.length)).image p) m ⊆ FE := by
      rw [himg_eq]; exact dkkrCentroids_subset_dkkrCandidates
    have hmono : optKMeansCostOn Finset.univ p FE k ≤
        optKMeansCostOn Finset.univ p
          (dkkrCentroids ((Finset.univ : Finset (Fin D.length)).image p) m) k := by
      have hCne :
          (dkkrCentroids ((Finset.univ : Finset (Fin D.length)).image p) m).Nonempty := by
        obtain ⟨j₀, hj₀⟩ := hDfin
        refine ⟨((m : ℝ)⁻¹) • ∑ _t : Fin m, p j₀, mem_dkkrCentroids.mpr
          ⟨fun _ => p j₀, fun _ => Finset.mem_image_of_mem p hj₀, rfl⟩⟩
      exact le_optKMeansCostOn Finset.univ p hCne hk1 fun T hTF hTne hTcard =>
        optKMeansCostOn_le Finset.univ p (hTF.trans hsub_F) hTne hTcard
    exact hmono.trans (hdkkr.trans (mul_le_mul_of_nonneg_right (by linarith) hOPT_nn))
  set cand1 := pseudoApproxAlg D F δ₀ eps1 (k - 1)
  set gonz := gonzalezKCenter D k
  set cands2 := case2Candidates D F dim L Kconst eps1 gonz
  set allCands := (gonz :: cand1 :: cands2).filter
    (fun S => !S.isEmpty && decide (S.length ≤ k))
  set best := pickBestCenters D allCands gonz
  obtain ⟨hgonz_ne, hgonz_len, hgonz_sub, hR2_nn, hgonz_cost_le, hR2_lb⟩ :=
    gonzalezKCenter_bounds D k hDne hDlen hk1
  obtain ⟨hcand1_ne, hcand1_len, hcand1_sub, hcand1_cost⟩ :=
    pseudoApproxAlg_spec D F δ₀ eps1 (k - 1) hDne hDlen hFlen hDF (by omega) (by omega)
      hδ_lo hδ_hi heps1_pos
  obtain ⟨hbest_mem, hbest_le_gonz, hbest_le_all⟩ := pickBestCenters_spec D allCands gonz
  have hgonz_dim : ∀ s ∈ gonz, s.length = dim := fun s hs => hDlen s (hgonz_sub s hs)
  have hcand1_dim : ∀ s ∈ cand1, s.length = dim := fun s hs => hFlen s (hcand1_sub s hs)
  have hbest_valid : best ≠ [] ∧ best.length ≤ k ∧ ∀ s ∈ best, s.length = dim := by
    dsimp only [best]
    rcases hbest_mem with heq | hmem
    · rw [heq]; exact ⟨hgonz_ne, hgonz_len.le, hgonz_dim⟩
    · have hf := List.mem_filter.mp hmem
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
        decide_eq_true_eq] at hf
      refine ⟨hf.2.1, hf.2.2, ?_⟩
      rcases List.mem_cons.mp hf.1 with heq | hrest
      · rw [heq]; exact hgonz_dim
      · rcases List.mem_cons.mp hrest with heq | hc2
        · rw [heq]; exact hcand1_dim
        · exact case2Candidates_point_length hFlen _ hc2
  refine ⟨hbest_valid.1, hbest_valid.2.1, hbest_valid.2.2, ?_⟩
  obtain ⟨Sstar, hSstar_sub, hSstar_ne, hSstar_card_le, hSstar_opt⟩ :=
    exists_opt_kMeansCostOn Finset.univ p hFEne hk1
  set OPTF := optKMeansCostOn Finset.univ p FE k
  have hOPTF_ge_OPT : OPT ≤ OPTF := optKMeansCost_le_optKMeansCostOn Finset.univ p hFEne hk1
  have hcand1_in : cand1 ∈ allCands := by
    refine List.mem_filter.mpr ⟨List.mem_cons_of_mem gonz List.mem_cons_self, ?_⟩
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      decide_eq_true_eq]
    have hlen' : cand1.length ≤ k - 1 + 1 := hcand1_len
    exact ⟨hcand1_ne, by omega⟩
  have hcase1_win : ∀ T : Finset (EuclideanSpace ℝ (Fin dim)),
      T ⊆ FE → T.Nonempty → T.card ≤ k - 1 →
      indexedKMeansCost Finset.univ p T ≤ (1 + (eps1 : ℝ)) * OPTF →
      (ratKMeansCost D best : ℝ) ≤
        (1 + Real.sqrt (δ₀ : ℝ)) ^ 2 * (1 + (eps1 : ℝ)) ^ 3 * OPT := by
    intro T hTF hTne hTcard hTcost
    have hlift : ∀ t ∈ T, ∃ i : Fin F.length, toEuclidean dim F[i] = t := by
      intro t ht
      obtain ⟨y, hyF, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hTF ht))
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hyF
      exact ⟨⟨idx, hidx⟩, rfl⟩
    let I_T : Finset (Fin F.length) := T.attach.image fun t => (hlift t.1 t.2).choose
    have hIT_ne : I_T.Nonempty := hTne.attach.image _
    have hIT_card : I_T.card ≤ k - 1 :=
      (Finset.card_image_le).trans (by simpa using hTcard)
    have hIT_img : I_T.image (fun i => toEuclidean dim F[i]) = T := by
      ext x
      simp only [Finset.mem_image, I_T, Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨i, ⟨t, ht, rfl⟩, rfl⟩; rw [(hlift t ht).choose_spec]; exact ht
      · intro hx; exact ⟨(hlift x hx).choose, ⟨x, hx, rfl⟩, (hlift x hx).choose_spec⟩
    have hlp_le : optKMeansLP (Finset.univ : Finset (Fin F.length))
        (Finset.univ : Finset (Fin D.length))
        (fun j i => sqDist (toEuclidean dim D[j]) (toEuclidean dim F[i])) (k - 1) ≤
        indexedKMeansCost Finset.univ p T := by
      have h1 := optKMeansLP_le_indexedKMeansCost
        (F := (Finset.univ : Finset (Fin F.length)))
        (D := (Finset.univ : Finset (Fin D.length)))
        (f := fun i => toEuclidean dim F[i]) (p := p) (Finset.subset_univ _) hIT_ne hIT_card
      rwa [hIT_img] at h1
    have hbest_le : (ratKMeansCost D best : ℝ) ≤ (ratKMeansCost D cand1 : ℝ) := by
      exact_mod_cast hbest_le_all cand1 hcand1_in
    have hcand1_cost' : (ratKMeansCost D cand1 : ℝ) ≤
        ((1 : ℝ) + Real.sqrt (δ₀ : ℝ)) ^ 2 * ((1 : ℝ) + (eps1 : ℝ)) *
          optKMeansLP (Finset.univ : Finset (Fin F.length))
            (Finset.univ : Finset (Fin D.length))
            (fun j i => sqDist (toEuclidean dim D[j]) (toEuclidean dim F[i])) (k - 1) :=
      hcand1_cost
    have hρ_nn : 0 ≤ ((1 : ℝ) + Real.sqrt (δ₀ : ℝ)) ^ 2 := by positivity
    calc (ratKMeansCost D best : ℝ)
        ≤ (ratKMeansCost D cand1 : ℝ) := hbest_le
      _ ≤ ((1 : ℝ) + Real.sqrt (δ₀ : ℝ)) ^ 2 * ((1 : ℝ) + (eps1 : ℝ)) *
            optKMeansLP (Finset.univ : Finset (Fin F.length))
              (Finset.univ : Finset (Fin D.length))
              (fun j i => sqDist (toEuclidean dim D[j]) (toEuclidean dim F[i])) (k - 1) :=
            hcand1_cost'
      _ ≤ ((1 : ℝ) + Real.sqrt (δ₀ : ℝ)) ^ 2 * ((1 : ℝ) + (eps1 : ℝ)) *
            (((1 : ℝ) + (eps1 : ℝ)) * OPTF) :=
            mul_le_mul_of_nonneg_left (hlp_le.trans hTcost) (by positivity)
      _ ≤ ((1 : ℝ) + Real.sqrt (δ₀ : ℝ)) ^ 2 * ((1 : ℝ) + (eps1 : ℝ)) *
            (((1 : ℝ) + (eps1 : ℝ)) * (((1 : ℝ) + (eps1 : ℝ)) * OPT)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hdisc (by linarith)) (by positivity)
      _ = ((1 : ℝ) + Real.sqrt (δ₀ : ℝ)) ^ 2 * ((1 : ℝ) + (eps1 : ℝ)) ^ 3 * OPT := by ring
  by_cases hScard_lt : Sstar.card ≤ k - 1
  · exact hcase1_win Sstar hSstar_sub hSstar_ne hScard_lt
      (by rw [hSstar_opt]; nlinarith [hOPT_nn, hOPTF_ge_OPT])
  have hSstar_card : Sstar.card = k := by omega
  let assign : Fin D.length → EuclideanSpace ℝ (Fin dim) := fun j =>
    (exists_mem_sqDistToSet_eq (p j) hSstar_ne).choose
  have hassign_mem : ∀ j, assign j ∈ Sstar := fun j =>
    (exists_mem_sqDistToSet_eq (p j) hSstar_ne).choose_spec.1
  have hassign_eq : ∀ j, sqDistToSet (p j) Sstar = sqDist (p j) (assign j) := fun j =>
    (exists_mem_sqDistToSet_eq (p j) hSstar_ne).choose_spec.2
  have hassign_min : ∀ j, ∀ o ∈ Sstar, sqDist (p j) (assign j) ≤ sqDist (p j) o :=
    fun j o ho => (hassign_eq j) ▸ sqDistToSet_le (p j) ho
  have hsum_OPTF : ∑ j : Fin D.length, sqDist (p j) (assign j) = OPTF := by
    rw [← hSstar_opt, indexedKMeansCost_eq_sum]
    exact Finset.sum_congr rfl fun j _ => (hassign_eq j).symm
  by_cases hex_emp : ∃ o ∈ Sstar,
      ¬ (Finset.univ.filter (fun j : Fin D.length => assign j = o)).Nonempty
  · obtain ⟨o₀, ho₀, hemp⟩ := hex_emp
    have hTne : (Sstar.erase o₀).Nonempty := Finset.card_pos.mp
      (by rw [Finset.card_erase_of_mem ho₀, hSstar_card]; omega)
    have hTcard : (Sstar.erase o₀).card ≤ k - 1 := by
      rw [Finset.card_erase_of_mem ho₀, hSstar_card]
    have hTcost : indexedKMeansCost Finset.univ p (Sstar.erase o₀) ≤
        (1 + (eps1 : ℝ)) * OPTF := by
      have hle : indexedKMeansCost Finset.univ p (Sstar.erase o₀) ≤ OPTF := by
        rw [← hsum_OPTF, indexedKMeansCost_eq_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        have hne : assign j ≠ o₀ := fun heq =>
          hemp ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq⟩⟩
        exact sqDistToSet_le (p j) (Finset.mem_erase.mpr ⟨hne, hassign_mem j⟩)
      nlinarith [hOPT_nn, hOPTF_ge_OPT]
    exact hcase1_win (Sstar.erase o₀) ((Finset.erase_subset _ _).trans hSstar_sub)
      hTne hTcard hTcost
  push Not at hex_emp
  set R2 := gonzalezRadius D gonz
  by_cases hR0 : R2 = 0
  · have hgonz0 : (ratKMeansCost D gonz : ℝ) ≤ 0 := by
      have hq : ratKMeansCost D gonz ≤ 0 := by simpa [hR0] using hgonz_cost_le
      exact_mod_cast hq
    have hbest_le : (ratKMeansCost D best : ℝ) ≤ (ratKMeansCost D gonz : ℝ) := by
      exact_mod_cast hbest_le_gonz
    have h0_le : 0 ≤ (1 + Real.sqrt (δ₀ : ℝ)) ^ 2 * (1 + (eps1 : ℝ)) ^ 3 * OPT := by
      positivity
    linarith
  have hR2_pos : 0 < R2 := lt_of_le_of_ne hR2_nn (Ne.symm hR0)
  have hR2_r_pos : (0 : ℝ) < (R2 : ℝ) := by exact_mod_cast hR2_pos
  have hOPT_pos : 0 < OPT := by linarith
  have hOPTF_pos : 0 < OPTF := lt_of_lt_of_le hOPT_pos hOPTF_ge_OPT
  by_cases hcase1 : ∃ o ∈ Sstar, ∃ o' ∈ Sstar, o' ≠ o ∧
      (∑ j ∈ Finset.univ.filter (fun j : Fin D.length => assign j = o),
        sqDist (p j) o) +
      2 * ((Finset.univ.filter (fun j : Fin D.length => assign j = o)).card : ℝ) *
        sqDist o o' ≤ (eps1 : ℝ) * OPTF
  · obtain ⟨o₀, ho₀, o', ho', hne', hmerge⟩ := hcase1
    have hTne : (Sstar.erase o₀).Nonempty := Finset.card_pos.mp
      (by rw [Finset.card_erase_of_mem ho₀, hSstar_card]; omega)
    have hTcard : (Sstar.erase o₀).card ≤ k - 1 := by
      rw [Finset.card_erase_of_mem ho₀, hSstar_card]
    have ho'_mem : o' ∈ Sstar.erase o₀ := Finset.mem_erase.mpr ⟨hne', ho'⟩
    have hTcost : indexedKMeansCost Finset.univ p (Sstar.erase o₀) ≤
        (1 + (eps1 : ℝ)) * OPTF := by
      let C₀ := Finset.univ.filter (fun j : Fin D.length => assign j = o₀)
      rw [indexedKMeansCost_eq_sum, ← Finset.sum_add_sum_compl C₀]
      have h1 : ∑ j ∈ C₀, sqDistToSet (p j) (Sstar.erase o₀) ≤
          2 * (∑ j ∈ C₀, sqDist (p j) o₀) + 2 * (C₀.card : ℝ) * sqDist o₀ o' := by
        calc ∑ j ∈ C₀, sqDistToSet (p j) (Sstar.erase o₀)
            ≤ ∑ j ∈ C₀, sqDist (p j) o' :=
                Finset.sum_le_sum fun j _ => sqDistToSet_le (p j) ho'_mem
          _ ≤ ∑ j ∈ C₀, (2 * sqDist (p j) o₀ + 2 * sqDist o₀ o') :=
                Finset.sum_le_sum fun j _ => sqDist_triangle_two (p j) o₀ o'
          _ = 2 * (∑ j ∈ C₀, sqDist (p j) o₀) + 2 * (C₀.card : ℝ) * sqDist o₀ o' := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
                ring
      have h2 : ∑ j ∈ C₀ᶜ, sqDistToSet (p j) (Sstar.erase o₀) ≤
          ∑ j ∈ C₀ᶜ, sqDist (p j) (assign j) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hne : assign j ≠ o₀ := fun heq =>
          (Finset.mem_compl.mp hj) (Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq⟩)
        exact sqDistToSet_le (p j) (Finset.mem_erase.mpr ⟨hne, hassign_mem j⟩)
      have hsplit : (∑ j ∈ C₀, sqDist (p j) o₀) + ∑ j ∈ C₀ᶜ, sqDist (p j) (assign j) =
          OPTF := by
        rw [← hsum_OPTF, ← Finset.sum_add_sum_compl C₀]
        congr 1
        exact Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]
      linarith
    exact hcase1_win (Sstar.erase o₀) ((Finset.erase_subset _ _).trans hSstar_sub)
      hTne hTcard hTcost
  · push Not at hcase1
    have hgonz_OPTF : OPTF ≤ (D.length : ℝ) * (R2 : ℝ) := by
      have hsub_FE : (gonz.map (toEuclidean dim)).toFinset ⊆ FE := by
        intro x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
        exact List.mem_toFinset.mpr (List.mem_map_of_mem (hDF y (hgonz_sub y hy)))
      have hne_E : (gonz.map (toEuclidean dim)).toFinset.Nonempty := by
        cases hg : gonz with
        | nil => exact absurd hg hgonz_ne
        | cons a _ => exact ⟨toEuclidean dim a, List.mem_toFinset.mpr (by simp)⟩
      have hcard_E : (gonz.map (toEuclidean dim)).toFinset.card ≤ k :=
        (List.toFinset_card_le _).trans (by rw [List.length_map]; exact hgonz_len.le)
      have h1 := optKMeansCostOn_le Finset.univ p hsub_FE hne_E hcard_E
      rw [← ratKMeansCost_eq_indexedKMeansCost hDlen hgonz_ne hgonz_dim] at h1
      have h2 : (ratKMeansCost D gonz : ℝ) ≤ (D.length : ℝ) * (R2 : ℝ) := by
        exact_mod_cast hgonz_cost_le
      exact h1.trans h2
    obtain ⟨r, hr_lt, hgrid_lo, hgrid_hi⟩ :=
      exists_grid_guess hOPTF_pos hR2_r_pos D.length (hR2_lb.trans hOPTF_ge_OPT) hgonz_OPTF
    set tildeO : ℚ := (R2 / 2) * (2 : ℚ) ^ r
    have htilde_eq : (tildeO : ℝ) = ((R2 : ℝ) / 2) * (2 : ℝ) ^ r := by
      dsimp [tildeO]; push_cast; rfl
    obtain ⟨S_cand, hScand_in, hScand_ne, hScand_len, hScand_cost⟩ :=
      case2_for_guess_approx hDlen hFlen heps1_pos hL hKconst hSstar_sub
        hSstar_card hk1 assign hassign_mem hassign_min hex_emp
        (hsum_OPTF.symm ▸ hOPTF_pos) (hsum_OPTF.symm ▸ htilde_eq ▸ hgrid_lo)
        (hsum_OPTF.symm ▸ htilde_eq ▸ hgrid_hi)
        (fun o ho o' ho' hne => by rw [hsum_OPTF]; exact hcase1 o ho o' ho' hne)
    have hScand_cands2 : S_cand ∈ cands2 :=
      List.mem_flatMap.mpr ⟨r, List.mem_range.mpr hr_lt, hScand_in⟩
    have hScand_all : S_cand ∈ allCands := by
      refine List.mem_filter.mpr
        ⟨List.mem_cons_of_mem gonz (List.mem_cons_of_mem cand1 hScand_cands2), ?_⟩
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
        decide_eq_true_eq]
      exact ⟨hScand_ne, hScand_len.le⟩
    have hbest_le : (ratKMeansCost D best : ℝ) ≤ (ratKMeansCost D S_cand : ℝ) := by
      exact_mod_cast hbest_le_all S_cand hScand_all
    rw [hsum_OPTF] at hScand_cost
    have h3_le : (3 : ℝ) * (1 + (eps1 : ℝ)) ≤
        (1 + Real.sqrt (δ₀ : ℝ)) ^ 2 * (1 + (eps1 : ℝ)) ^ 3 := by
      have hpow1 : (1 + (eps1 : ℝ)) ≤ (1 + (eps1 : ℝ)) ^ 3 := by
        have h1 : (1 : ℝ) ≤ (1 + (eps1 : ℝ)) ^ 2 := one_le_pow₀ (by linarith)
        nlinarith
      nlinarith
    calc (ratKMeansCost D best : ℝ)
        ≤ (ratKMeansCost D S_cand : ℝ) := hbest_le
      _ ≤ 3 * OPTF := hScand_cost
      _ ≤ 3 * ((1 + (eps1 : ℝ)) * OPT) := by linarith
      _ = 3 * (1 + (eps1 : ℝ)) * OPT := by ring
      _ ≤ (1 + Real.sqrt (δ₀ : ℝ)) ^ 2 * (1 + (eps1 : ℝ)) ^ 3 * OPT :=
            mul_le_mul_of_nonneg_right h3_le hOPT_nn

/-! ### Master Approximation Guarantee for `euclideanKMeansAlg` -/

/-- End-to-end approximation theorem for `euclideanKMeansAlg` with explicit parameter constraints:
on any `WellFormed` rational instance `inst`, `euclideanKMeansAlg m L Kconst eps1 δ₀ inst` returns
a nonempty center list `S` of length `≤ inst.k` with all points of length `inst.dim` and cost at
most `(1 + √δ₀)² * (1 + eps1)³ * optKMeansCost ... inst.k`. -/
public theorem euclideanKMeansAlg_approx {m L Kconst : ℕ} {eps1 δ₀ : ℚ}
    (hm : 1 ≤ m) (heps1_pos : 0 < eps1)
    (hm_eps : (1 : ℝ) / (m : ℝ) ≤ (eps1 : ℝ))
    (hL : 100000 * eps1.den ≤ L) (hKconst : L + 5000 * eps1.den ≤ Kconst)
    (hδ_lo : deltaStar ≤ (δ₀ : ℝ)) (hδ_hi : (δ₀ : ℝ) ≤ 4)
    (inst : RatKMeansInstance) (hwf : inst.WellFormed) :
    let S := euclideanKMeansAlg m L Kconst eps1 δ₀ inst
    S ≠ [] ∧
    S.length ≤ inst.k ∧
    (∀ s ∈ S, s.length = inst.dim) ∧
    (ratKMeansCost inst.demands S : ℝ) ≤
      (1 + Real.sqrt (δ₀ : ℝ)) ^ 2 * (1 + (eps1 : ℝ)) ^ 3 *
        optKMeansCost (Finset.univ : Finset (Fin inst.demands.length))
          (fun j => toEuclidean inst.dim inst.demands[j]) inst.k := by
  classical
  dsimp only []
  obtain ⟨hDne, hDlen, hk1, hkD⟩ := hwf
  set D := inst.demands with hD_def
  set dim := inst.dim
  set k := inst.k with hk_def
  set p : Fin D.length → EuclideanSpace ℝ (Fin dim) := fun j => toEuclidean dim D[j]
  set OPT := optKMeansCost (Finset.univ : Finset (Fin D.length)) p k
  have hOPT_nn : 0 ≤ OPT := optKMeansCost_nonneg Finset.univ p hk1
  have heps1_r_nn : (0 : ℝ) ≤ (eps1 : ℝ) := by exact_mod_cast heps1_pos.le
  have hρ_gt3 : (3 : ℝ) ≤ (1 + Real.sqrt (δ₀ : ℝ)) ^ 2 := by
    have h2 : (2 : ℝ) < deltaStar := two_lt_deltaStar
    have hs : (1 : ℝ) ≤ Real.sqrt deltaStar := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt deltaStar := Real.sqrt_le_sqrt (by linarith)
    have hs' := Real.sqrt_le_sqrt hδ_lo
    nlinarith
  have hfac_ge1 : 1 ≤ (1 + Real.sqrt (δ₀ : ℝ)) ^ 2 * (1 + (eps1 : ℝ)) ^ 3 := by
    have h1 : (1 : ℝ) ≤ (1 + (eps1 : ℝ)) ^ 3 := one_le_pow₀ (by linarith)
    nlinarith
  have heffDim : (D.headD []).length = dim := by
    cases hD : D with
    | nil => exact absurd hD hDne
    | cons a _ => exact hDlen a (by rw [hD]; exact List.mem_cons_self)
  have heffK : min k D.length = k := min_eq_left hkD
  have hne_bool : D.isEmpty = false := List.isEmpty_eq_false_iff.mpr hDne
  have hk_ne0 : k ≠ 0 := by omega
  rw [euclideanKMeansAlg_eq]
  simp only [← hD_def, ← hk_def, hne_bool, Bool.false_eq_true, ↓reduceIte, heffDim, heffK, hk_ne0]
  set U := dedupRatPoints D
  by_cases hUle : U.length ≤ k
  · simp only [hUle, ↓reduceIte]
    have hUne : U ≠ [] := dedupRatPoints_ne_nil hDne
    have hUlen : ∀ s ∈ U, s.length = dim := fun s hs => hDlen s (mem_dedupRatPoints.mp hs)
    have hcost0 : ratKMeansCost D U = 0 :=
      ratKMeansCost_eq_zero_of_subset (fun x hx => mem_dedupRatPoints.mpr hx)
    refine ⟨hUne, trivial, hUlen, ?_⟩
    rw [hcost0, Rat.cast_zero]
    positivity
  · simp only [hUle, ↓reduceIte]
    by_cases hk_eq1 : k = 1
    · simp only [hk_eq1, ↓reduceIte]
      have hne : [ratCentroid D dim] ≠ [] := by simp
      have hlen1 : [ratCentroid D dim].length ≤ 1 := by simp
      have hdim1 : ∀ s ∈ [ratCentroid D dim], s.length = dim := by
        intro s hs; rw [List.mem_singleton.mp hs]; exact ratCentroid_length D dim
      refine ⟨hne, hlen1, hdim1, ?_⟩
      rw [ratKMeansCost_eq_indexedKMeansCost hDlen hne hdim1]
      have hcost_le_OPT :
          indexedKMeansCost Finset.univ p ([ratCentroid D dim].map (toEuclidean dim)).toFinset ≤
            optKMeansCost Finset.univ p 1 := by
        apply le_optKMeansCost Finset.univ p le_rfl
        intro S hSne hScard
        have hcard1 : S.card = 1 := by
          have := Finset.card_pos.mpr hSne; omega
        obtain ⟨s₀, rfl⟩ := Finset.card_eq_one.mp hcard1
        have hDfin : (Finset.univ : Finset (Fin D.length)).Nonempty :=
          ⟨⟨0, List.length_pos_of_ne_nil hDne⟩, Finset.mem_univ _⟩
        have h1 : indexedKMeansCost Finset.univ p
            ([ratCentroid D dim].map (toEuclidean dim)).toFinset =
            indexedClusterCost Finset.univ p := by
          rw [indexedKMeansCost_eq_sum, indexedClusterCost_eq_sum]
          simp only [List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil,
            insert_empty_eq, toEuclidean_ratCentroid]
          refine Finset.sum_congr rfl fun j _ => sqDistToSet_singleton _ _
        have h2 : indexedKMeansCost Finset.univ p {s₀} =
            ∑ j : Fin D.length, sqDist (p j) s₀ := by
          rw [indexedKMeansCost_eq_sum]
          exact Finset.sum_congr rfl fun j _ => sqDistToSet_singleton _ _
        rw [h1, h2]
        exact indexedClusterCost_le_sum_sqDist Finset.univ hDfin p s₀
      have hOPT1_nn : 0 ≤ optKMeansCost Finset.univ p 1 :=
        optKMeansCost_nonneg Finset.univ p le_rfl
      have hOPT_eq : OPT = optKMeansCost Finset.univ p 1 := by simp [OPT, hk_eq1]
      nlinarith
    · simp only [hk_eq1, ↓reduceIte]
      have hk2 : 2 ≤ k := by omega
      have hk_lt_U : k < (dedupRatPoints D).length := by
        change ¬ (dedupRatPoints D).length ≤ k at hUle
        omega
      exact euclideanKMeansAlg_ge2 hm heps1_pos hm_eps hL hKconst hδ_lo hδ_hi D hDne hDlen
        hk2 hk_lt_U

/-- For every `ε > 0`, there exist fixed algorithm parameters `(m, L, Kconst, eps1, δ₀)` satisfying
all preconditions of `euclideanKMeansAlg_approx` with
`(1 + √δ₀)² * (1 + eps1)³ ≤ rhoStar + ε`. -/
public theorem exists_params_for_eps {ε : ℝ} (hε : 0 < ε) :
    ∃ (m L Kconst : ℕ) (eps1 δ₀ : ℚ),
      1 ≤ m ∧ 0 < eps1 ∧ (1 : ℝ) / (m : ℝ) ≤ (eps1 : ℝ) ∧
      100000 * eps1.den ≤ L ∧ L + 5000 * eps1.den ≤ Kconst ∧
      deltaStar ≤ (δ₀ : ℝ) ∧ (δ₀ : ℝ) ≤ 4 ∧
      (1 + Real.sqrt (δ₀ : ℝ)) ^ 2 * (1 + (eps1 : ℝ)) ^ 3 ≤ rhoStar + ε := by
  have hη_pos : 0 < min (ε / 2) 1 := lt_min (by linarith) one_pos
  obtain ⟨δ₀, hδ_gt, hρ_lt⟩ := exists_rat_delta_approx hη_pos
  have hδ_le4 : (δ₀ : ℝ) ≤ 4 := by
    have hρ9 : (1 + Real.sqrt (δ₀ : ℝ)) ^ 2 < 9 := by
      have h1 : rhoStar < 6.12903 := rhoStar_lt
      have h2 : min (ε / 2) 1 ≤ 1 := min_le_right _ _
      linarith
    have hsqrt_lt2 : Real.sqrt (δ₀ : ℝ) < 2 := by
      by_contra hge; push Not at hge
      have : (9 : ℝ) ≤ (1 + Real.sqrt (δ₀ : ℝ)) ^ 2 := by nlinarith
      linarith
    have hδ_nn : 0 ≤ (δ₀ : ℝ) := (deltaStar_pos.trans hδ_gt).le
    have hsq : Real.sqrt (δ₀ : ℝ) ^ 2 < 2 ^ 2 := by nlinarith [Real.sqrt_nonneg (δ₀ : ℝ)]
    rw [Real.sq_sqrt hδ_nn] at hsq
    linarith
  have hρ_le9 : (1 + Real.sqrt (δ₀ : ℝ)) ^ 2 ≤ 9 := by
    have h1 : rhoStar < 6.12903 := rhoStar_lt
    have h2 : min (ε / 2) 1 ≤ 1 := min_le_right _ _
    linarith
  have hρ_nn : 0 ≤ (1 + Real.sqrt (δ₀ : ℝ)) ^ 2 := by positivity
  set t : ℝ := min (1 / 10 : ℝ) (ε / 100)
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / t)
  have hN_pos : 1 ≤ N := by
    have h1 : (1 : ℝ) < 1 / t := by
      have : t ≤ 1 / 10 := min_le_left _ _
      rw [one_lt_div ht_pos]; linarith
    have : (1 : ℝ) < (N : ℝ) := h1.trans hN
    exact_mod_cast this.le
  set eps1 : ℚ := 1 / (N : ℚ)
  have heps1_pos : 0 < eps1 := by
    have : (0 : ℚ) < (N : ℚ) := by exact_mod_cast hN_pos
    dsimp [eps1]; positivity
  have heps1_le_t : (eps1 : ℝ) ≤ t := by
    have hN_r : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
    have h1 : 1 / (N : ℝ) < t := by
      rw [div_lt_iff₀ hN_r]
      have := (div_lt_iff₀ ht_pos).mp hN
      linarith
    have heq : (eps1 : ℝ) = 1 / (N : ℝ) := by dsimp [eps1]; push_cast; rfl
    linarith
  have heps1_le_tenth : (eps1 : ℝ) ≤ 1 / 10 := heps1_le_t.trans (min_le_left _ _)
  have heps1_le_eps : (eps1 : ℝ) ≤ ε / 100 := heps1_le_t.trans (min_le_right _ _)
  refine ⟨N, 100000 * eps1.den, 100000 * eps1.den + 5000 * eps1.den, eps1, δ₀,
    hN_pos, heps1_pos, ?_, le_rfl, le_rfl, hδ_gt.le, hδ_le4, ?_⟩
  · have : (eps1 : ℝ) = (1 : ℝ) / (N : ℝ) := by dsimp [eps1]; push_cast; rfl
    linarith
  · have hcube : (1 + (eps1 : ℝ)) ^ 3 ≤ 1 + 4 * (eps1 : ℝ) := by
      have hnn : (0 : ℝ) ≤ (eps1 : ℝ) := by exact_mod_cast heps1_pos.le
      have hsq : (eps1 : ℝ) ^ 2 ≤ (1 / 10 : ℝ) * (eps1 : ℝ) := by nlinarith
      nlinarith [sq_nonneg (eps1 : ℝ)]
    have hmul : (1 + Real.sqrt (δ₀ : ℝ)) ^ 2 * (1 + (eps1 : ℝ)) ^ 3 ≤
        (1 + Real.sqrt (δ₀ : ℝ)) ^ 2 + 36 * (eps1 : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hcube hρ_nn
      have hnn : (0 : ℝ) ≤ (eps1 : ℝ) := by exact_mod_cast heps1_pos.le
      nlinarith
    have hη_le : min (ε / 2) 1 ≤ ε / 2 := min_le_left _ _
    linarith

end Papers.arxiv_2107_07358
