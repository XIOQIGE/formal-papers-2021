module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dániel Gerbner, "Generalized Turán problems
   for $K_{2,t}$", arXiv:2107.10610, https://arxiv.org/abs/2107.10610, DOI:
   https://doi.org/10.37236/10588. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.FurediGraph
public import PaperLib.Combinatorics.ExtremalGraphTheory.GeneralizedTuran
public import Papers.arxiv_2107_10610.CountingLinear
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

import PaperLib.Combinatorics.ExtremalGraphTheory.MultipartiteTuran
import Papers.arxiv_2107_10610.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Counting

/-!
# Quadratic and Higher Regimes for Counting $K_{2, t}$ (`arXiv:2107.10610`, Section 3)

Formalizes Proposition 3.3 (`main.tex:422-433`) and Theorem 1.3 (`main.tex:233-253, 443-452`)
branches 1, 3, 4, and 5:

* `copyCount_k2t_furediGraph_isEquivalent`,
  `generalizedExtremalNumber_k2t_k2rPendant_quadratic_isEquivalent`,
  `generalizedExtremalNumber_k2t_k2rPendant_quadratic_ge_three`,
  `generalizedExtremalNumber_k22_k2rPendant_quadratic`, `not_isEquivalent_k22_quadratic_literal`.
* `generalizedExtremalNumber_k2t_eq_zero_of_isContained`.
* `IsBetaAtLeastThree`, `generalizedExtremalNumber_k2t_isOmega_of_isBetaAtLeastThree`,
  `isBipartite_star_succ`, `free_star_succ_k2t`, `isEmpty_iso_star_succ_k2rPendant`,
  `generalizedExtremalNumber_k2t_star_succ_le`,
  `not_isOmega_generalizedExtremalNumber_k2t_star_succ`.
* `maxMultipartiteK2t`, `maxMultipartiteK2t_eq_generalizedExtremalNumber_top`,
  `exists_isCompleteMultipartite_copyCount_eq_maxMultipartiteK2t`, `maxMultipartiteK2t_isOmega`,
  `generalizedExtremalNumber_k2t_chromaticNumber_isEquivalent`.
-/

public section

noncomputable section

open Filter Finset Function SimpleGraph
open scoped Asymptotics Topology

namespace Papers.arxiv_2107_10610

/-! ### 1. Proposition 3.3: Quadratic Regime $2 \le t < r$ -/

section Proposition33

private lemma k2t_forall_exists_adj {t : ℕ} (ht : 1 ≤ t) :
    ∀ w : Fin 2 ⊕ Fin t, ∃ w', (completeBipartiteGraph (Fin 2) (Fin t)).Adj w w' := by
  rintro (_ | _) <;> [exact ⟨.inr ⟨0, ht⟩, by simp⟩; exact ⟨.inl 0, by simp⟩]

private lemma two_mul_choose_two_eq (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]

private lemma pairCommonChooseSum_furediFieldGraph_bounds (K : Type*) [Field K] [Fintype K]
    {t r : ℕ} (hr : 2 ≤ r) (hdvd : (r - 1) ∣ Fintype.card K - 1)
    [DecidableEq (FurediVertex K (r - 1))] [DecidableRel (furediFieldGraph K (r - 1)).Adj] :
    (Fintype.card (FurediVertex K (r - 1)) - 2 * Fintype.card K) *
        (Fintype.card (FurediVertex K (r - 1)) - 3 * Fintype.card K) * (r - 1).choose t ≤
      pairCommonChooseSum (furediFieldGraph K (r - 1)) t ∧
    pairCommonChooseSum (furediFieldGraph K (r - 1)) t ≤
      Fintype.card (FurediVertex K (r - 1)) * (Fintype.card (FurediVertex K (r - 1)) - 1) *
        (r - 1).choose t := by
  rw [pairCommonChooseSum_def]
  let _ : DecidablePred (IsFurediSpecial (K := K) (s := r - 1)) := Classical.decPred _
  let _ : ∀ u : FurediVertex K (r - 1), DecidablePred (AreFurediCollinear u) :=
    fun _ ↦ Classical.decPred _
  have hs : 1 ≤ r - 1 := by omega
  constructor
  · let goodU : Finset (FurediVertex K (r - 1)) := univ.filter fun u ↦ ¬IsFurediSpecial u
    have hspec := card_isFurediSpecial_le K (r - 1)
    have hgoodU : Fintype.card (FurediVertex K (r - 1)) - 2 * Fintype.card K ≤ #goodU := by
      have htot := card_filter_add_card_filter_not (s := (univ : Finset (FurediVertex K (r - 1))))
        (IsFurediSpecial (K := K) (s := r - 1))
      rw [card_univ] at htot; dsimp only [goodU]; omega
    have hinner : ∀ u ∈ goodU,
        (Fintype.card (FurediVertex K (r - 1)) - 3 * Fintype.card K) * (r - 1).choose t ≤
          ∑ v ∈ univ.erase u, (#((furediFieldGraph K (r - 1)).neighborFinset u ∩
            (furediFieldGraph K (r - 1)).neighborFinset v)).choose t := by
      intro u hu
      have hnu : ¬IsFurediSpecial u := (mem_filter.mp hu).2
      let badV : Finset (FurediVertex K (r - 1)) :=
        univ.filter (AreFurediCollinear u) ∪ univ.filter (IsFurediSpecial (K := K) (s := r - 1))
      have hsub : univ \ badV ⊆ univ.erase u := fun v hv ↦ mem_erase.mpr
        ⟨fun hvu ↦ (mem_sdiff.mp hv).2 (mem_union_left _
          (mem_filter.mpr ⟨mem_univ _, hvu ▸ areFurediCollinear_refl u⟩)), mem_univ v⟩
      have hbad_le : #badV ≤ 3 * Fintype.card K := by
        have hcol := card_areFurediCollinear K hdvd u
        have hdiv : (Fintype.card K - 1) / (r - 1) ≤ Fintype.card K :=
          (Nat.div_le_self _ _).trans (Nat.sub_le _ 1)
        exact (card_union_le _ _).trans (by omega)
      have hrem : Fintype.card (FurediVertex K (r - 1)) - 3 * Fintype.card K ≤ #(univ \ badV) := by
        rw [card_sdiff_of_subset (subset_univ badV), card_univ]; omega
      calc (Fintype.card (FurediVertex K (r - 1)) - 3 * Fintype.card K) * (r - 1).choose t
          ≤ #(univ \ badV) * (r - 1).choose t := Nat.mul_le_mul_right _ hrem
        _ = ∑ _v ∈ univ \ badV, (r - 1).choose t := by rw [sum_const, smul_eq_mul]
        _ = ∑ v ∈ univ \ badV, (#((furediFieldGraph K (r - 1)).neighborFinset u ∩
              (furediFieldGraph K (r - 1)).neighborFinset v)).choose t := by
            refine sum_congr rfl fun v hv ↦ ?_
            have hnb := (mem_sdiff.mp hv).2
            rw [card_commonNeighbors_furediFieldGraph_eq_of_not_collinear hdvd
              (fun h ↦ hnb (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩)))
              (fun ⟨_, h⟩ ↦ h.elim hnu
                (fun h' ↦ hnb (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h'⟩))))]
        _ ≤ ∑ v ∈ univ.erase u, (#((furediFieldGraph K (r - 1)).neighborFinset u ∩
              (furediFieldGraph K (r - 1)).neighborFinset v)).choose t := sum_le_sum_of_subset hsub
    calc (Fintype.card (FurediVertex K (r - 1)) - 2 * Fintype.card K) *
            (Fintype.card (FurediVertex K (r - 1)) - 3 * Fintype.card K) * (r - 1).choose t
        = (Fintype.card (FurediVertex K (r - 1)) - 2 * Fintype.card K) *
            ((Fintype.card (FurediVertex K (r - 1)) - 3 * Fintype.card K) * (r - 1).choose t) :=
          mul_assoc _ _ _
      _ ≤ #goodU * ((Fintype.card (FurediVertex K (r - 1)) - 3 * Fintype.card K) *
            (r - 1).choose t) := Nat.mul_le_mul_right _ hgoodU
      _ = ∑ _u ∈ goodU, (Fintype.card (FurediVertex K (r - 1)) - 3 * Fintype.card K) *
            (r - 1).choose t := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ u ∈ goodU, ∑ v ∈ univ.erase u, (#((furediFieldGraph K (r - 1)).neighborFinset u ∩
            (furediFieldGraph K (r - 1)).neighborFinset v)).choose t := sum_le_sum hinner
      _ ≤ ∑ u : FurediVertex K (r - 1), ∑ v ∈ univ.erase u,
            (#((furediFieldGraph K (r - 1)).neighborFinset u ∩
              (furediFieldGraph K (r - 1)).neighborFinset v)).choose t :=
          sum_le_sum_of_subset (subset_univ goodU)
  · calc ∑ u : FurediVertex K (r - 1), ∑ v ∈ univ.erase u,
            (#((furediFieldGraph K (r - 1)).neighborFinset u ∩
              (furediFieldGraph K (r - 1)).neighborFinset v)).choose t
        ≤ ∑ u : FurediVertex K (r - 1), ∑ _v ∈ univ.erase u, (r - 1).choose t :=
          sum_le_sum fun _ _ ↦ sum_le_sum fun _ hv ↦ Nat.choose_le_choose t
            (card_commonNeighbors_furediFieldGraph_le hs (mem_erase.mp hv).1.symm)
      _ = Fintype.card (FurediVertex K (r - 1)) * (Fintype.card (FurediVertex K (r - 1)) - 1) *
            (r - 1).choose t := by simp [card_erase_of_mem (mem_univ _), mul_assoc]

private lemma tendsto_furediCard_div_id {r : ℕ} (hr : 2 ≤ r) :
    Tendsto (fun n : ℕ ↦ (((furediPrimePower n r ^ 2 - 1) / (r - 1) : ℕ) : ℝ) / (n : ℝ))
      atTop (𝓝 1) := by
  have hr1 : (0 : ℝ) < (r : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ r from Nat.cast_le.mpr hr]
  have hdiv : Tendsto (fun n : ℕ ↦ (furediPrimePower n r : ℝ) ^ 2 / (((r : ℝ) - 1) * (n : ℝ)))
      atTop (𝓝 1) := by
    refine (by simpa using (tendsto_furediPrimePower_div_sqrt hr).pow 2 :
      Tendsto (fun n : ℕ ↦ ((furediPrimePower n r : ℝ) /
        Real.sqrt (((r : ℝ) - 1) * (n : ℝ))) ^ 2) atTop (𝓝 1)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    rw [div_pow, Real.sq_sqrt (mul_nonneg hr1.le (Nat.cast_nonneg n))]
  have herr : Tendsto (fun n : ℕ ↦ 1 / (((r : ℝ) - 1) * (n : ℝ))) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, mul_comm, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (1 / ((r : ℝ) - 1))
  have hsub : Tendsto (fun n : ℕ ↦
      ((furediPrimePower n r : ℝ) ^ 2 - 1) / (((r : ℝ) - 1) * (n : ℝ))) atTop (𝓝 1) := by
    have h0 := hdiv.sub herr; rw [sub_zero] at h0; exact h0.congr fun n ↦ (sub_div _ _ _).symm
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop 1, eventually_isPrimePow_furediPrimePower hr]
    with n hn ⟨hq_pp, hdvd, _⟩
  have hq1 : 1 ≤ furediPrimePower n r ^ 2 :=
    Nat.one_le_pow _ _ (Nat.pos_of_ne_zero hq_pp.ne_zero)
  have hsq_dvd : (r - 1) ∣ (furediPrimePower n r ^ 2 - 1) := by
    rw [show furediPrimePower n r ^ 2 - 1 = (furediPrimePower n r - 1) * (furediPrimePower n r + 1)
      by zify [Nat.one_le_of_lt hq_pp.one_lt, hq1]; ring]
    exact dvd_mul_of_dvd_left hdvd _
  have hm_r : (((furediPrimePower n r ^ 2 - 1) / (r - 1) : ℕ) : ℝ) * ((r : ℝ) - 1) =
      (furediPrimePower n r : ℝ) ^ 2 - 1 := by
    simpa [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_sub hq1] using
      congrArg (Nat.cast (R := ℝ)) (Nat.div_mul_cancel hsq_dvd)
  rw [← hm_r]; field_simp [hr1.ne', (Nat.cast_pos.mpr hn).ne']

private lemma tendsto_furediPrimePower_div_id {r : ℕ} (hr : 2 ≤ r) :
    Tendsto (fun n : ℕ ↦ (furediPrimePower n r : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  have hr1 : (0 : ℝ) < (r : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ r from Nat.cast_le.mpr hr]
  have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt ((r : ℝ) - 1) / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, mul_comm, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul
        (Real.sqrt ((r : ℝ) - 1))
  refine (by simpa using (tendsto_furediPrimePower_div_sqrt hr).mul hsqrt :
    Tendsto (fun n : ℕ ↦ ((furediPrimePower n r : ℝ) / Real.sqrt (((r : ℝ) - 1) * (n : ℝ))) *
      (Real.sqrt ((r : ℝ) - 1) / Real.sqrt (n : ℝ))) atTop (𝓝 0)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [Real.sqrt_mul hr1.le]
  calc (furediPrimePower n r : ℝ) / (Real.sqrt ((r : ℝ) - 1) * Real.sqrt (n : ℝ)) *
        (Real.sqrt ((r : ℝ) - 1) / Real.sqrt (n : ℝ))
      = (furediPrimePower n r : ℝ) / (Real.sqrt (n : ℝ) ^ 2) := by
        field_simp [(Real.sqrt_pos.mpr hr1).ne', (Real.sqrt_pos.mpr hn_pos).ne']
    _ = (furediPrimePower n r : ℝ) / (n : ℝ) := by rw [Real.sq_sqrt hn_pos.le]

private lemma tendsto_natSub_div_id {f g : ℕ → ℕ} {a b : ℝ}
    (hf : Tendsto (fun n ↦ (f n : ℝ) / (n : ℝ)) atTop (𝓝 a))
    (hg : Tendsto (fun n ↦ (g n : ℝ) / (n : ℝ)) atTop (𝓝 b)) (hab : b < a) :
    Tendsto (fun n ↦ ((f n - g n : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 (a - b)) := by
  refine (hf.sub hg).congr' ?_
  filter_upwards [eventually_ge_atTop 1,
    (hf.sub hg).eventually (lt_mem_nhds (sub_pos.mpr hab))] with n hn hfg
  have hlt : (g n : ℝ) < (f n : ℝ) := by
    rw [← sub_div, div_pos_iff_of_pos_right (Nat.cast_pos.mpr hn)] at hfg; linarith
  rw [Nat.cast_sub (le_of_lt (Nat.cast_lt.mp hlt)), sub_div]

private lemma k2tFactor_mul_copyCount_furediGraph_bounds {n t r : ℕ} (ht : 2 ≤ t) (hr : 2 ≤ r)
    (hq : IsPrimePow (furediPrimePower n r)) (hdvd : (r - 1) ∣ furediPrimePower n r - 1) :
    let q := furediPrimePower n r
    let N := (q ^ 2 - 1) / (r - 1)
    (N - 2 * q) * (N - 3 * q) * (r - 1).choose t ≤
      k2tFactor t * (furediGraph n r).copyCount (completeBipartiteGraph (Fin 2) (Fin t)) ∧
    k2tFactor t * (furediGraph n r).copyCount (completeBipartiteGraph (Fin 2) (Fin t)) ≤
      N * (N - 1) * (r - 1).choose t := by
  classical
  obtain ⟨K, _, _, f, hKcard, hG⟩ := exists_field_embedding_furediGraph hr hq
  have hcard : Fintype.card (FurediVertex K (r - 1)) = (furediPrimePower n r ^ 2 - 1) / (r - 1) :=
    by rw [card_furediVertex K (hKcard ▸ hdvd), hKcard]
  have hmap : (furediGraph n r).copyCount (completeBipartiteGraph (Fin 2) (Fin t)) =
      (furediFieldGraph K (r - 1)).copyCount (completeBipartiteGraph (Fin 2) (Fin t)) := by
    rw [hG]; exact copyCount_map_of_forall_exists_adj (k2t_forall_exists_adj (by omega)) _ f
  have hb := pairCommonChooseSum_furediFieldGraph_bounds K (t := t) hr (hKcard ▸ hdvd)
  rw [← k2tFactor_mul_copyCount_k2t _ ht, ← hmap, hcard, hKcard] at hb; exact hb

/-- Exact asymptotic copy count of $K_{2, t}$ in Füredi's graph $F(n, r)$ for $2 \le t < r$
(`main.tex:422-424`). -/
theorem copyCount_k2t_furediGraph_isEquivalent {t r : ℕ} (ht : 2 ≤ t) (htr : t < r) :
    (fun n : ℕ ↦ ((furediGraph n r).copyCount (completeBipartiteGraph (Fin 2) (Fin t)) : ℝ))
      ~[atTop]
    (fun n : ℕ ↦ (2 / (k2tFactor t : ℝ)) * (n.choose 2 : ℝ) * ((r - 1).choose t : ℝ)) := by
  have hr : 2 ≤ r := by omega
  have hch_pos : (0 : ℝ) < ((r - 1).choose t : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hfac_pos : (0 : ℝ) < (k2tFactor t : ℝ) := Nat.cast_pos.mpr (k2tFactor_pos t)
  have htarget_ne : ∀ᶠ n : ℕ in atTop,
      (2 / (k2tFactor t : ℝ)) * (n.choose 2 : ℝ) * ((r - 1).choose t : ℝ) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have : (0 : ℝ) < (n.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hn); positivity
  rw [Asymptotics.isEquivalent_iff_tendsto_one htarget_ne]
  let N (n : ℕ) : ℕ := (furediPrimePower n r ^ 2 - 1) / (r - 1)
  let q (n : ℕ) : ℕ := furediPrimePower n r
  have hN := tendsto_furediCard_div_id hr
  have hq := tendsto_furediPrimePower_div_id hr
  have h2q : Tendsto (fun n ↦ ((2 * q n : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    simpa [Nat.cast_mul, mul_div_assoc] using hq.const_mul 2
  have h3q : Tendsto (fun n ↦ ((3 * q n : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    simpa [Nat.cast_mul, mul_div_assoc] using hq.const_mul 3
  have h1n : Tendsto (fun n : ℕ ↦ ((1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hN2q : Tendsto (fun n ↦ ((N n - 2 * q n : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_natSub_div_id hN h2q zero_lt_one
  have hN3q : Tendsto (fun n ↦ ((N n - 3 * q n : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_natSub_div_id hN h3q zero_lt_one
  have hN1 : Tendsto (fun n ↦ ((N n - 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_natSub_div_id hN h1n zero_lt_one
  have hn1 : Tendsto (fun n : ℕ ↦ ((n - 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    have hid : Tendsto (fun n : ℕ ↦ (n : ℝ) / (n : ℝ)) atTop (𝓝 1) :=
      tendsto_const_nhds.congr' (by filter_upwards [eventually_ge_atTop 1] with n hn
                                    exact (div_self (Nat.cast_pos.mpr hn).ne').symm)
    simpa using tendsto_natSub_div_id hid h1n zero_lt_one
  have hlo_t : Tendsto (fun n ↦
      (((N n - 2 * q n : ℕ) : ℝ) / (n : ℝ)) * (((N n - 3 * q n : ℕ) : ℝ) / (n : ℝ)) /
        (((n - 1 : ℕ) : ℝ) / (n : ℝ))) atTop (𝓝 1) := by
    convert (hN2q.mul hN3q).div hn1 one_ne_zero using 1; norm_num
  have hhi_t : Tendsto (fun n ↦
      ((N n : ℝ) / (n : ℝ)) * (((N n - 1 : ℕ) : ℝ) / (n : ℝ)) /
        (((n - 1 : ℕ) : ℝ) / (n : ℝ))) atTop (𝓝 1) := by
    convert (hN.mul hN1).div hn1 one_ne_zero using 1; norm_num
  have halg : ∀ n : ℕ, 2 ≤ n → ∀ a b : ℝ,
      (a / (n : ℝ)) * (b / (n : ℝ)) / (((n - 1 : ℕ) : ℝ) / (n : ℝ)) *
        ((k2tFactor t : ℝ) * ((2 / (k2tFactor t : ℝ)) * (n.choose 2 : ℝ) *
          ((r - 1).choose t : ℝ))) = a * b * ((r - 1).choose t : ℝ) := fun n hn a b ↦ by
    have h2c : (2 : ℝ) * (n.choose 2 : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast two_mul_choose_two_eq n
    have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega : 0 < n)).ne'
    have hn1_ne : ((n - 1 : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega : 0 < n - 1)).ne'
    have hfacT : (k2tFactor t : ℝ) * ((2 / (k2tFactor t : ℝ)) * (n.choose 2 : ℝ) *
        ((r - 1).choose t : ℝ)) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((r - 1).choose t : ℝ) := by
      rw [← h2c]; field_simp [hfac_pos.ne']
    rw [hfacT]; field_simp [hn_ne, hn1_ne]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_t hhi_t ?_ ?_
  · filter_upwards [eventually_ge_atTop 2, eventually_isPrimePow_furediPrimePower hr]
      with n hn ⟨hq_pp, hdvd, _⟩
    have hlo_r : ((N n - 2 * q n : ℕ) : ℝ) * ((N n - 3 * q n : ℕ) : ℝ) * ((r - 1).choose t : ℝ) ≤
        (k2tFactor t : ℝ) * ((furediGraph n r).copyCount
          (completeBipartiteGraph (Fin 2) (Fin t)) : ℝ) := by
      exact_mod_cast (k2tFactor_mul_copyCount_furediGraph_bounds ht hr hq_pp hdvd).1
    have hden_pos : (0 : ℝ) < (2 / (k2tFactor t : ℝ)) * (n.choose 2 : ℝ) *
        ((r - 1).choose t : ℝ) := by
      have : (0 : ℝ) < (n.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hn); positivity
    rw [Pi.div_apply, le_div_iff₀ hden_pos]
    have hmul := halg n hn ((N n - 2 * q n : ℕ) : ℝ) ((N n - 3 * q n : ℕ) : ℝ)
    exact le_of_mul_le_mul_left (by linarith : (k2tFactor t : ℝ) * _ ≤ (k2tFactor t : ℝ) * _)
      hfac_pos
  · filter_upwards [eventually_ge_atTop 2, eventually_isPrimePow_furediPrimePower hr]
      with n hn ⟨hq_pp, hdvd, _⟩
    have hhi_r : (k2tFactor t : ℝ) * ((furediGraph n r).copyCount
          (completeBipartiteGraph (Fin 2) (Fin t)) : ℝ) ≤
        (N n : ℝ) * ((N n - 1 : ℕ) : ℝ) * ((r - 1).choose t : ℝ) := by
      exact_mod_cast (k2tFactor_mul_copyCount_furediGraph_bounds ht hr hq_pp hdvd).2
    have hden_pos : (0 : ℝ) < (2 / (k2tFactor t : ℝ)) * (n.choose 2 : ℝ) *
        ((r - 1).choose t : ℝ) := by
      have : (0 : ℝ) < (n.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hn); positivity
    rw [Pi.div_apply, div_le_iff₀ hden_pos]
    have hmul := halg n hn (N n : ℝ) ((N n - 1 : ℕ) : ℝ)
    exact le_of_mul_le_mul_left (by linarith : (k2tFactor t : ℝ) * _ ≤ (k2tFactor t : ℝ) * _)
      hfac_pos

private lemma card_commonNeighbors_le_of_high_degree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {p q r : ℕ}
    (hfree : (k2rPendant p q r).Free G) {u v : V} (huv : u ≠ v)
    (hu : p + q + r + 1 ≤ G.degree u) (hv : p + q + r + 1 ≤ G.degree v) :
    #(G.neighborFinset u ∩ G.neighborFinset v) ≤ r - 1 := by
  by_contra hlt
  obtain ⟨R, hRC, hRc⟩ := Finset.exists_subset_card_eq
    (show r ≤ #(G.neighborFinset u ∩ G.neighborFinset v) by omega)
  have hRu : R ⊆ (G.neighborFinset u).erase v := fun x hx ↦ mem_erase.mpr
    ⟨((G.mem_neighborFinset _ _).mp (mem_inter.mp (hRC hx)).2).ne.symm, (mem_inter.mp (hRC hx)).1⟩
  have hdu : p + q + r ≤ #((G.neighborFinset u).erase v) := by
    have h := pred_card_le_card_erase (s := G.neighborFinset u) (a := v)
    rw [G.card_neighborFinset_eq_degree] at h; omega
  obtain ⟨P, hP_sub, hPc⟩ := Finset.exists_subset_card_eq
    (show p ≤ #((G.neighborFinset u).erase v \ R) by rw [card_sdiff_of_subset hRu, hRc]; omega)
  have hdv : p + q + r ≤ #((G.neighborFinset v).erase u) := by
    have h := pred_card_le_card_erase (s := G.neighborFinset v) (a := u)
    rw [G.card_neighborFinset_eq_degree] at h; omega
  have hQ_avail : q ≤ #((G.neighborFinset v).erase u \ (R ∪ P)) := by
    have hsdiff := card_sdiff_add_card_inter ((G.neighborFinset v).erase u) (R ∪ P)
    have hinter : #((G.neighborFinset v).erase u ∩ (R ∪ P)) ≤ r + p :=
      (card_le_card inter_subset_right).trans ((card_union_le R P).trans (by omega))
    omega
  obtain ⟨Q, hQ_sub, hQc⟩ := Finset.exists_subset_card_eq hQ_avail
  exact hfree (isContained_k2rPendant_of_sets huv hRC hRc.ge hP_sub hPc.ge hQ_sub hQc.ge)

private lemma sum_commonNeighbors_choose_eq_sum_powersetCard {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) (t : ℕ) :
    ∑ v ∈ univ.erase u, (#(G.neighborFinset u ∩ G.neighborFinset v)).choose t =
      ∑ S ∈ (G.neighborFinset u).powersetCard t,
        #((univ.erase u).filter fun v ↦ S ⊆ G.neighborFinset v) := by
  have hterm : ∀ v : V, (#(G.neighborFinset u ∩ G.neighborFinset v)).choose t =
      ∑ S ∈ (G.neighborFinset u).powersetCard t, if S ⊆ G.neighborFinset v then 1 else 0 := by
    intro v; rw [← card_powersetCard, ← card_filter]; congr 1
    ext S; simp only [mem_powersetCard, mem_filter, subset_inter_iff]; tauto
  calc ∑ v ∈ univ.erase u, (#(G.neighborFinset u ∩ G.neighborFinset v)).choose t
      = ∑ v ∈ univ.erase u, ∑ S ∈ (G.neighborFinset u).powersetCard t,
          if S ⊆ G.neighborFinset v then 1 else 0 := sum_congr rfl fun v _ ↦ hterm v
    _ = ∑ S ∈ (G.neighborFinset u).powersetCard t, ∑ v ∈ univ.erase u,
          if S ⊆ G.neighborFinset v then 1 else 0 := sum_comm
    _ = ∑ S ∈ (G.neighborFinset u).powersetCard t,
          #((univ.erase u).filter fun v ↦ S ⊆ G.neighborFinset v) :=
        sum_congr rfl fun _ _ ↦ by rw [← card_filter]

private lemma sum_commonNeighbors_choose_le_of_low_degree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {p q r t : ℕ} (ht : 2 ≤ t)
    (hfree : (k2rPendant p q r).Free G) {u : V} (hu : G.degree u < p + q + r + 1) :
    ∑ v ∈ univ.erase u, (#(G.neighborFinset u ∩ G.neighborFinset v)).choose t ≤
      (p + q + r - 1) * (p + q + r + 1).choose t := by
  rw [sum_commonNeighbors_choose_eq_sum_powersetCard]
  calc ∑ S ∈ (G.neighborFinset u).powersetCard t,
        #((univ.erase u).filter fun v ↦ S ⊆ G.neighborFinset v)
      ≤ ∑ _S ∈ (G.neighborFinset u).powersetCard t, (p + q + r - 1) := sum_le_sum fun S hS ↦ by
        obtain ⟨w₁, hw₁, w₂, hw₂, hw₁₂⟩ :=
          one_lt_card.mp (by rw [(mem_powersetCard.mp hS).2]; omega)
        have hsub : (univ.erase u).filter (fun v ↦ S ⊆ G.neighborFinset v) ⊆
            G.neighborFinset w₁ ∩ G.neighborFinset w₂ := fun v hv ↦ mem_inter.mpr
          ⟨(G.mem_neighborFinset _ _).mpr
              ((G.mem_neighborFinset _ _).mp ((mem_filter.mp hv).2 hw₁)).symm,
           (G.mem_neighborFinset _ _).mpr
              ((G.mem_neighborFinset _ _).mp ((mem_filter.mp hv).2 hw₂)).symm⟩
        exact (card_le_card hsub).trans (card_commonNeighbors_le_of_free_k2rPendant hfree hw₁₂)
    _ = (G.degree u).choose t * (p + q + r - 1) := by
        rw [sum_const, smul_eq_mul, card_powersetCard, G.card_neighborFinset_eq_degree]
    _ ≤ (p + q + r - 1) * (p + q + r + 1).choose t := by
        rw [mul_comm]; exact Nat.mul_le_mul_left _ (Nat.choose_le_choose t (by omega))

private lemma pairCommonChooseSum_le_of_free_k2rPendant {n p q r t : ℕ} (ht : 2 ≤ t)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hfree : (k2rPendant p q r).Free G) :
    pairCommonChooseSum G t ≤ n * (n - 1) * (r - 1).choose t +
      2 * n * ((p + q + r - 1) * (p + q + r + 1).choose t) := by
  let D := p + q + r + 1
  let f : Fin n → Fin n → ℕ :=
    fun u v ↦ (#(G.neighborFinset u ∩ G.neighborFinset v)).choose t
  have hpoint : ∀ u : Fin n, ∀ v ∈ univ.erase u,
      f u v ≤ (r - 1).choose t + (if G.degree u < D then f u v else 0) +
        (if G.degree v < D then f v u else 0) := fun u v hv ↦ by
    by_cases hu : G.degree u < D
    · simp only [hu, ↓reduceIte]; omega
    · by_cases hv' : G.degree v < D
      · have hsym : f v u = f u v := by simp only [f, inter_comm]
        simp only [hv', ↓reduceIte, hsym]; omega
      · have hch : f u v ≤ (r - 1).choose t := Nat.choose_le_choose t
          (card_commonNeighbors_le_of_high_degree hfree (mem_erase.mp hv).1.symm
            (by omega) (by omega))
        omega
  have hswap : (∑ u : Fin n, ∑ v ∈ univ.erase u, if G.degree v < D then f v u else 0) =
      ∑ v : Fin n, ∑ u ∈ univ.erase v, if G.degree v < D then f v u else 0 := by
    have h1 : ∀ g : Fin n → Fin n → ℕ, (∑ u : Fin n, ∑ v ∈ univ.erase u, g u v) =
        ∑ u : Fin n, ∑ v : Fin n, if v ≠ u then g u v else 0 := fun g ↦
      sum_congr rfl fun u _ ↦ by rw [← sum_filter, filter_ne']
    rw [h1, h1, sum_comm]
    refine sum_congr rfl fun v _ ↦ sum_congr rfl fun u _ ↦ ?_
    by_cases h : u = v <;> [simp [h]; simp [h, Ne.symm h]]
  have hlow : (∑ u : Fin n, ∑ v ∈ univ.erase u, if G.degree u < D then f u v else 0) ≤
      n * ((p + q + r - 1) * D.choose t) :=
    (sum_le_sum fun u _ ↦ by
      by_cases hu : G.degree u < D
      · simp only [hu, ↓reduceIte]; exact sum_commonNeighbors_choose_le_of_low_degree ht hfree hu
      · simp [hu]).trans_eq (by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul])
  rw [pairCommonChooseSum_def]
  calc ∑ u : Fin n, ∑ v ∈ univ.erase u, f u v
      ≤ ∑ u : Fin n, ∑ v ∈ univ.erase u, ((r - 1).choose t +
          (if G.degree u < D then f u v else 0) + (if G.degree v < D then f v u else 0)) :=
        sum_le_sum fun u _ ↦ sum_le_sum fun v hv ↦ hpoint u v hv
    _ = (∑ u : Fin n, ∑ _v ∈ univ.erase u, (r - 1).choose t) +
          (∑ u : Fin n, ∑ v ∈ univ.erase u, if G.degree u < D then f u v else 0) +
          (∑ u : Fin n, ∑ v ∈ univ.erase u, if G.degree v < D then f v u else 0) := by
        simp_rw [sum_add_distrib]
    _ ≤ n * (n - 1) * (r - 1).choose t + n * ((p + q + r - 1) * D.choose t) +
          n * ((p + q + r - 1) * D.choose t) := by
        rw [hswap, show (∑ u : Fin n, ∑ _v ∈ univ.erase u, (r - 1).choose t) =
            n * (n - 1) * (r - 1).choose t by simp [card_erase_of_mem (mem_univ _), mul_assoc]]
        exact Nat.add_le_add (Nat.add_le_add_left hlow _) hlow
    _ = n * (n - 1) * (r - 1).choose t + 2 * n * ((p + q + r - 1) * D.choose t) := by ring

private lemma free_k2rPendant_furediGraph (n p q : ℕ) {r : ℕ} (hr : 2 ≤ r) :
    (k2rPendant p q r).Free (furediGraph n r) := by
  have hsub : completeBipartiteGraph (Fin 2) (Fin r) ⊑ k2rPendant p q r := by
    refine ⟨⟨⟨fun x ↦ match x with | .inl i => .inl i | .inr k => .inr (.inl k), ?_⟩, ?_⟩⟩
    · rintro (i | k) (j | l) h <;> simp [completeBipartiteGraph_adj] at h ⊢
    · rintro (i | k) (j | l) h <;> cases h <;> rfl
  exact fun h ↦ free_completeBipartiteGraph_two_furediGraph n hr (hsub.trans h)

private lemma generalizedExtremalNumber_k2t_k2rPendant_quadratic_target_isEquivalent
    {p q r t : ℕ} (ht : 2 ≤ t) (htr : t < r) :
    (fun n : ℕ ↦ (generalizedExtremalNumber n (completeBipartiteGraph (Fin 2) (Fin t))
        (k2rPendant p q r) : ℝ))
      ~[atTop]
    (fun n : ℕ ↦ (2 / (k2tFactor t : ℝ)) * (n.choose 2 : ℝ) * ((r - 1).choose t : ℝ)) := by
  have hr : 2 ≤ r := by omega
  have hch_pos : (0 : ℝ) < ((r - 1).choose t : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hfac_pos : (0 : ℝ) < (k2tFactor t : ℝ) := Nat.cast_pos.mpr (k2tFactor_pos t)
  let T (n : ℕ) : ℝ := (2 / (k2tFactor t : ℝ)) * (n.choose 2 : ℝ) * ((r - 1).choose t : ℝ)
  have hT_pos : ∀ n ≥ 2, 0 < T n := fun n hn ↦ by
    have : (0 : ℝ) < (n.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hn)
    dsimp only [T]; positivity
  have hT_ne : ∀ᶠ n : ℕ in atTop, T n ≠ 0 := by
    filter_upwards [eventually_ge_atTop 2] with n hn; exact (hT_pos n hn).ne'
  rw [Asymptotics.isEquivalent_iff_tendsto_one hT_ne]
  have hlo_t := (Asymptotics.isEquivalent_iff_tendsto_one hT_ne).mp
    (copyCount_k2t_furediGraph_isEquivalent ht htr)
  let C : ℝ := 2 * (((p + q + r - 1) * (p + q + r + 1).choose t : ℕ) : ℝ) /
    ((r - 1).choose t : ℝ)
  have hhi_t : Tendsto (fun n : ℕ ↦ 1 + C / ((n - 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
    have herr : Tendsto (fun n : ℕ ↦ C / ((n - 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv, mul_comm, Function.comp_def] using
        (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_sub_atTop_nat 1))).const_mul C
    simpa using tendsto_const_nhds.add herr
  have hne_bot : k2rPendant p q r ≠ ⊥ := fun h ↦ by
    have hadj : (k2rPendant p q r).Adj (.inl 0) (.inr (.inl ⟨0, by omega⟩)) := by simp
    rw [h] at hadj; exact hadj
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_t hhi_t ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    dsimp only [Pi.div_apply]
    refine div_le_div_of_nonneg_right ?_ (hT_pos n hn).le
    exact_mod_cast copyCount_le_generalizedExtremalNumber
      (H := completeBipartiteGraph (Fin 2) (Fin t)) (Fintype.card_fin n)
      (free_k2rPendant_furediGraph n p q hr)
  · filter_upwards [eventually_ge_atTop 2] with n hn
    classical
    obtain ⟨G, hG_free, hG_eq⟩ := exists_free_copyCount_eq_generalizedExtremalNumber (n := n)
      (H := completeBipartiteGraph (Fin 2) (Fin t)) ⟨⊥, free_bot hne_bot⟩
    have hup_nat := pairCommonChooseSum_le_of_free_k2rPendant (n := n) ht hG_free
    rw [← k2tFactor_mul_copyCount_k2t G ht, hG_eq] at hup_nat
    have hup_r : (k2tFactor t : ℝ) * (generalizedExtremalNumber n
          (completeBipartiteGraph (Fin 2) (Fin t)) (k2rPendant p q r) : ℝ) ≤
        (n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((r - 1).choose t : ℝ) +
          2 * (n : ℝ) * (((p + q + r - 1) * (p + q + r + 1).choose t : ℕ) : ℝ) := by
      exact_mod_cast hup_nat
    have hfacT : (k2tFactor t : ℝ) * T n =
        (n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((r - 1).choose t : ℝ) := by
      have h2c : (2 : ℝ) * (n.choose 2 : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by
        exact_mod_cast two_mul_choose_two_eq n
      dsimp only [T]; rw [← h2c]; field_simp [hfac_pos.ne']
    rw [Pi.div_apply, div_le_iff₀ (hT_pos n hn)]
    have hrhs : (1 + C / ((n - 1 : ℕ) : ℝ)) * ((k2tFactor t : ℝ) * T n) =
        (n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((r - 1).choose t : ℝ) +
          2 * (n : ℝ) * (((p + q + r - 1) * (p + q + r + 1).choose t : ℕ) : ℝ) := by
      have hn1_ne : ((n - 1 : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega : 0 < n - 1)).ne'
      rw [hfacT]; dsimp only [C]; field_simp [hn1_ne, hch_pos.ne']
    exact le_of_mul_le_mul_left (by linarith : (k2tFactor t : ℝ) * _ ≤ (k2tFactor t : ℝ) * _)
      hfac_pos

/-- **Proposition 3.3 (first equality, `main.tex:422-424`)**: for $2 \le t < r$,
$\mathrm{ex}(n, K_{2, t}, K_{2, r}^{p, q}) \sim \mathcal{N}(K_{2, t}, F(n, r))$. -/
theorem generalizedExtremalNumber_k2t_k2rPendant_quadratic_isEquivalent {p q r t : ℕ}
    (ht : 2 ≤ t) (htr : t < r) :
    (fun n : ℕ ↦ (generalizedExtremalNumber n (completeBipartiteGraph (Fin 2) (Fin t))
        (k2rPendant p q r) : ℝ))
      ~[atTop]
    (fun n : ℕ ↦ ((furediGraph n r).copyCount (completeBipartiteGraph (Fin 2) (Fin t)) : ℝ)) :=
  (generalizedExtremalNumber_k2t_k2rPendant_quadratic_target_isEquivalent ht htr).trans
    (copyCount_k2t_furediGraph_isEquivalent ht htr).symm

/-- **Proposition 3.3 (second equality for $t \ge 3$, `main.tex:422-424`)**:
for $3 \le t < r$,
$\mathrm{ex}(n, K_{2, t}, K_{2, r}^{p, q}) \sim \binom{n}{2}\binom{r - 1}{t}$. -/
theorem generalizedExtremalNumber_k2t_k2rPendant_quadratic_ge_three {p q r t : ℕ}
    (ht : 3 ≤ t) (htr : t < r) :
    (fun n : ℕ ↦ (generalizedExtremalNumber n (completeBipartiteGraph (Fin 2) (Fin t))
        (k2rPendant p q r) : ℝ))
      ~[atTop]
    (fun n : ℕ ↦ (n.choose 2 : ℝ) * ((r - 1).choose t : ℝ)) := by
  have h := generalizedExtremalNumber_k2t_k2rPendant_quadratic_target_isEquivalent
    (p := p) (q := q) (by omega : 2 ≤ t) htr
  rw [k2tFactor_of_ne_two (by omega)] at h; simpa using h

/-- **Proposition 3.3 (sharp repair for $t = 2$, `main.tex:422-424`)**:
for $3 \le r$,
$\mathrm{ex}(n, K_{2, 2}, K_{2, r}^{p, q}) \sim \frac{1}{2}\binom{n}{2}\binom{r - 1}{2}$. -/
theorem generalizedExtremalNumber_k22_k2rPendant_quadratic {p q r : ℕ} (hr : 3 ≤ r) :
    (fun n : ℕ ↦ (generalizedExtremalNumber n (completeBipartiteGraph (Fin 2) (Fin 2))
        (k2rPendant p q r) : ℝ))
      ~[atTop]
    (fun n : ℕ ↦ (1 / 2 : ℝ) * (n.choose 2 : ℝ) * ((r - 1).choose 2 : ℝ)) := by
  have h := generalizedExtremalNumber_k2t_k2rPendant_quadratic_target_isEquivalent
    (p := p) (q := q) (t := 2) (r := r) le_rfl (by omega)
  rw [k2tFactor_two] at h; refine h.congr_right (Eventually.of_forall fun n ↦ ?_); norm_num

/-- **Disproof of the literal second equality of Proposition 3.3 at $t = 2$** (`main.tex:423`):
each $C_4 = K_{2, 2}$ has two opposite pairs of vertices, so the exact leading coefficient is
$\frac{1}{2}\binom{n}{2}\binom{r - 1}{2}$, not $\binom{n}{2}\binom{r - 1}{2}$. -/
theorem not_isEquivalent_k22_quadratic_literal {p q r : ℕ} (hr : 3 ≤ r) :
    ¬ ((fun n : ℕ ↦ (generalizedExtremalNumber n (completeBipartiteGraph (Fin 2) (Fin 2))
          (k2rPendant p q r) : ℝ))
        ~[atTop]
      (fun n : ℕ ↦ (n.choose 2 : ℝ) * ((r - 1).choose 2 : ℝ))) := by
  intro hlit
  have hg_ne : ∀ᶠ n : ℕ in atTop, (n.choose 2 : ℝ) * ((r - 1).choose 2 : ℝ) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have h1 : (0 : ℝ) < (n.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hn)
    have h2 : (0 : ℝ) < ((r - 1).choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    positivity
  have htend1 := (Asymptotics.isEquivalent_iff_tendsto_one hg_ne).mp
    ((generalizedExtremalNumber_k22_k2rPendant_quadratic (p := p) (q := q) hr).symm.trans hlit)
  have htend2 : Tendsto (fun n : ℕ ↦
      ((1 / 2 : ℝ) * (n.choose 2 : ℝ) * ((r - 1).choose 2 : ℝ)) /
        ((n.choose 2 : ℝ) * ((r - 1).choose 2 : ℝ))) atTop (𝓝 (1 / 2 : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hg_ne] with n hn; rw [mul_assoc, mul_div_cancel_right₀ _ hn]
  have heq : (1 / 2 : ℝ) = 1 := tendsto_nhds_unique htend2 htend1
  norm_num at heq

end Proposition33

/-! ### 2. Theorem 1.3 Branch 1: $K_{2, t}$ Contains $F$ -/

section Theorem13Branch1

/-- **Theorem 1.3, branch 1 (`main.tex:239`)**: if $F \subseteq K_{2, t}$, then
$\mathrm{ex}(n, K_{2, t}, F) = 0$ for every $n \in \mathbb{N}$. -/
theorem generalizedExtremalNumber_k2t_eq_zero_of_isContained {U : Type*} {F : SimpleGraph U}
    {t : ℕ} (hF : F.IsContained (completeBipartiteGraph (Fin 2) (Fin t))) (n : ℕ) :
    generalizedExtremalNumber n (completeBipartiteGraph (Fin 2) (Fin t)) F = 0 :=
  Nat.eq_zero_of_le_zero <| generalizedExtremalNumber_le_iff.mpr fun _ hfree ↦
    (copyCount_eq_zero.mpr fun hsub ↦ hfree (hF.trans hsub)).le

end Theorem13Branch1

/-! ### 3. Theorem 1.3 Branch 4: $\beta(F) \ge 3$ Repair and $K_{1, t + 1}$ Counterexample -/

section Theorem13Branch4

private lemma pow_sub_le_descFactorial (m t : ℕ) : (m - t) ^ t ≤ m.descFactorial t := by
  induction t with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Nat.descFactorial_succ]
    exact (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) k)).trans
      (Nat.mul_le_mul_left _ ih)

private lemma mul_descFactorial_le_four_mul_copyCount_bipartite (a b : ℕ) {t : ℕ} (ht : 2 ≤ t) :
    a * (a - 1) * (b - t) ^ t ≤ t.factorial *
      (4 * (completeBipartiteGraph (Fin a) (Fin b)).copyCount
        (completeBipartiteGraph (Fin 2) (Fin t))) := by
  classical
  let B := completeBipartiteGraph (Fin a) (Fin b)
  let L : Finset (Fin a ⊕ Fin b) := univ.image (Sum.inl : Fin a → Fin a ⊕ Fin b)
  have hcn : ∀ i j : Fin a, i ≠ j → #(B.neighborFinset (.inl i) ∩ B.neighborFinset (.inl j)) = b :=
    fun i j _ ↦ by
      rw [show B.neighborFinset (.inl i) ∩ B.neighborFinset (.inl j) =
            univ.image (Sum.inr : Fin b → Fin a ⊕ Fin b) by
          ext x; rcases x with _ | _ <;> simp [B, completeBipartiteGraph_adj],
        card_image_of_injective _ Sum.inr_injective, card_univ, Fintype.card_fin]
  have hsum_ge : a * (a - 1) * b.choose t ≤ pairCommonChooseSum B t := by
    rw [pairCommonChooseSum_def]
    calc a * (a - 1) * b.choose t
        = ∑ _i : Fin a, ∑ _j ∈ univ.erase _i, b.choose t := by
          simp [card_erase_of_mem (mem_univ _), mul_assoc]
      _ = ∑ u ∈ L, ∑ v ∈ L.erase u, (#(B.neighborFinset u ∩ B.neighborFinset v)).choose t := by
          rw [sum_image fun _ _ _ _ h ↦ Sum.inl_injective h]
          refine sum_congr rfl fun i _ ↦ ?_
          rw [show L.erase (.inl i) = (univ.erase i).image Sum.inl by
              ext x; rcases x with _ | _ <;> simp [L],
            sum_image fun _ _ _ _ h ↦ Sum.inl_injective h]
          exact sum_congr rfl fun j hj ↦ by rw [hcn i j (mem_erase.mp hj).1.symm]
      _ ≤ ∑ u ∈ L, ∑ v ∈ univ.erase u, (#(B.neighborFinset u ∩ B.neighborFinset v)).choose t :=
          sum_le_sum fun u _ ↦ sum_le_sum_of_subset (erase_subset_erase u (subset_univ L))
      _ ≤ ∑ u : Fin a ⊕ Fin b, ∑ v ∈ univ.erase u,
            (#(B.neighborFinset u ∩ B.neighborFinset v)).choose t :=
          sum_le_sum_of_subset (subset_univ L)
  have hfac_le : k2tFactor t ≤ 4 := by rw [k2tFactor_def]; split_ifs <;> omega
  have hdesc := pow_sub_le_descFactorial b t
  rw [Nat.descFactorial_eq_factorial_mul_choose] at hdesc
  calc a * (a - 1) * (b - t) ^ t
      ≤ a * (a - 1) * (t.factorial * b.choose t) := Nat.mul_le_mul_left _ hdesc
    _ = t.factorial * (a * (a - 1) * b.choose t) := by ring
    _ ≤ t.factorial * (4 * B.copyCount (completeBipartiteGraph (Fin 2) (Fin t))) :=
        Nat.mul_le_mul_left _ (hsum_ge.trans ((k2tFactor_mul_copyCount_k2t B ht).symm.le.trans
          (Nat.mul_le_mul_right _ hfac_le)))

/-- The invariant condition $\beta(F) \ge 3$ (`main.tex:251`): $F$ is not contained in $K_{2, m}$
for any $m \in \mathbb{N}$. -/
def IsBetaAtLeastThree {U : Type*} (F : SimpleGraph U) : Prop :=
  ∀ m : ℕ, F.Free (completeBipartiteGraph (Fin 2) (Fin m))

/-- Definitional unfolding of `IsBetaAtLeastThree`. -/
theorem isBetaAtLeastThree_def {U : Type*} (F : SimpleGraph U) :
    IsBetaAtLeastThree F ↔ ∀ m : ℕ, F.Free (completeBipartiteGraph (Fin 2) (Fin m)) := by
  unfold IsBetaAtLeastThree; rfl

/-- Non-vacuity witness: `K_{3, 3}` satisfies `IsBetaAtLeastThree` (`β(K_{3, 3}) ≥ 3`). -/
theorem isBetaAtLeastThree_completeBipartiteGraph_three_three :
    IsBetaAtLeastThree (completeBipartiteGraph (Fin 3) (Fin 3)) := by
  intro m ⟨f⟩
  rcases h0 : f (.inl 0) with i₀ | j₀
  · have hinr : ∀ b : Fin 3, ∃ j : Fin m, f (.inr b) = .inr j := fun b ↦ by
      have hadj : (completeBipartiteGraph (Fin 2) (Fin m)).Adj (f (.inl 0)) (f (.inr b)) :=
        f.toHom.map_rel (by simp [completeBipartiteGraph_adj])
      rw [h0] at hadj
      rcases hfb : f (.inr b) with i | j
      · rw [hfb] at hadj; simp [completeBipartiteGraph_adj] at hadj
      · exact ⟨j, rfl⟩
    obtain ⟨j, hj⟩ := hinr 0
    have hinl : ∀ a : Fin 3, ∃ i : Fin 2, f (.inl a) = .inl i := fun a ↦ by
      have hadj : (completeBipartiteGraph (Fin 2) (Fin m)).Adj (f (.inl a)) (f (.inr 0)) :=
        f.toHom.map_rel (by simp [completeBipartiteGraph_adj])
      rw [hj] at hadj
      rcases hfa : f (.inl a) with i | j'
      · exact ⟨i, rfl⟩
      · rw [hfa] at hadj; simp [completeBipartiteGraph_adj] at hadj
    choose g hg using hinl
    have hginj : Function.Injective g := fun a₁ a₂ h ↦ by
      apply Sum.inl_injective; apply f.injective
      change f (.inl a₁) = f (.inl a₂)
      rw [hg a₁, hg a₂, h]
    exact absurd (Fintype.card_le_of_injective g hginj) (by simp)
  · have hinr : ∀ b : Fin 3, ∃ i : Fin 2, f (.inr b) = .inl i := fun b ↦ by
      have hadj : (completeBipartiteGraph (Fin 2) (Fin m)).Adj (f (.inl 0)) (f (.inr b)) :=
        f.toHom.map_rel (by simp [completeBipartiteGraph_adj])
      rw [h0] at hadj
      rcases hfb : f (.inr b) with i | j
      · exact ⟨i, rfl⟩
      · rw [hfb] at hadj; simp [completeBipartiteGraph_adj] at hadj
    choose g hg using hinr
    have hginj : Function.Injective g := fun b₁ b₂ h ↦ by
      apply Sum.inr_injective; apply f.injective
      change f (.inr b₁) = f (.inr b₂)
      rw [hg b₁, hg b₂, h]
    exact absurd (Fintype.card_le_of_injective g hginj) (by simp)

/-- **Theorem 1.3, branch 4 (repaired under $\beta(F) \ge 3$, `main.tex:242, 251, 445`)**: if
$\beta(F) \ge 3$ and $t \ge 2$, then $\mathrm{ex}(n, K_{2, t}, F) = \Omega(n^t)$ via
$K_{2, n - 2}$. -/
theorem generalizedExtremalNumber_k2t_isOmega_of_isBetaAtLeastThree {U : Type*}
    {F : SimpleGraph U} {t : ℕ} (ht : 2 ≤ t) (hβ : IsBetaAtLeastThree F) :
    (fun n : ℕ ↦ (n : ℝ) ^ t) =O[atTop]
      (fun n : ℕ ↦ (generalizedExtremalNumber n (completeBipartiteGraph (Fin 2) (Fin t)) F : ℝ)) :=
  by
  refine Asymptotics.IsBigO.of_bound (4 * 2 ^ t * (t.factorial : ℝ)) ?_
  filter_upwards [eventually_ge_atTop (2 * (t + 2))] with n hn
  have hcard : Fintype.card (Fin 2 ⊕ Fin (n - 2)) = n := by
    simp [Fintype.card_sum, Fintype.card_fin]; omega
  have hcopy_le :=
    copyCount_le_generalizedExtremalNumber (H := completeBipartiteGraph (Fin 2) (Fin t))
      hcard (hβ (n - 2))
  have hr : ((n - 2 - t : ℕ) : ℝ) ^ t ≤ (t.factorial : ℝ) * (4 *
      (generalizedExtremalNumber n (completeBipartiteGraph (Fin 2) (Fin t)) F : ℝ)) := by
    exact_mod_cast (show (n - 2 - t) ^ t ≤ 2 * (2 - 1) * (n - 2 - t) ^ t by omega).trans
      ((mul_descFactorial_le_four_mul_copyCount_bipartite 2 (n - 2) ht).trans
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hcopy_le)))
  have hhalf : (n : ℝ) / 2 ≤ ((n - 2 - t : ℕ) : ℝ) := by
    have : (n : ℝ) ≤ 2 * ((n - 2 - t : ℕ) : ℝ) := by
      exact_mod_cast (by omega : n ≤ 2 * (n - 2 - t))
    linarith
  have hpow : (n : ℝ) ^ t / (2 : ℝ) ^ t ≤ ((n - 2 - t : ℕ) : ℝ) ^ t := by
    rw [← div_pow]; exact pow_le_pow_left₀ (by positivity) hhalf t
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have h2t : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
  exact (((div_le_iff₀ h2t).mp hpow).trans_eq (mul_comm _ _)).trans
    ((mul_le_mul_of_nonneg_left hr h2t.le).trans_eq (by ring))

/-- The star $K_{1, t + 1}$ is bipartite. -/
theorem isBipartite_star_succ (t : ℕ) :
    (completeBipartiteGraph (Fin 1) (Fin (t + 1))).IsBipartite :=
  IsBipartite.completeBipartiteGraph (Fin 1) (Fin (t + 1))

/-- For $t \ge 2$, $K_{2, t}$ does not contain the star $K_{1, t + 1}$. -/
theorem free_star_succ_k2t {t : ℕ} (ht : 2 ≤ t) :
    (completeBipartiteGraph (Fin 1) (Fin (t + 1))).Free
      (completeBipartiteGraph (Fin 2) (Fin t)) := by
  classical
  rintro ⟨f⟩
  let G := completeBipartiteGraph (Fin 2) (Fin t)
  have hle : t + 1 ≤ #(G.neighborFinset (f (.inl 0))) := by
    have hsub : (univ : Finset (Fin (t + 1))).image (fun j ↦ f (.inr j)) ⊆
        G.neighborFinset (f (.inl 0)) := fun _ hv ↦ by
      obtain ⟨j, _, rfl⟩ := mem_image.mp hv
      exact (G.mem_neighborFinset _ _).mpr (f.toHom.map_rel (by simp))
    have hinj : Function.Injective fun j : Fin (t + 1) ↦ f (.inr j) :=
      fun _ _ h ↦ Sum.inr_injective (f.injective h)
    simpa using (card_image_of_injective _ hinj).symm.trans_le (card_le_card hsub)
  have hdeg : #(G.neighborFinset (f (.inl 0))) ≤ t := by
    rcases h : f (.inl 0) with i | j
    · refine (card_le_card (t := (univ : Finset (Fin t)).image Sum.inr) fun x hx ↦ ?_).trans
        (card_image_le.trans (by simp))
      rcases x with _ | j' <;>
        [simp [G, completeBipartiteGraph_adj] at hx; exact mem_image.mpr ⟨j', mem_univ _, rfl⟩]
    · refine (card_le_card (t := (univ : Finset (Fin 2)).image Sum.inl) fun x hx ↦ ?_).trans
        (card_image_le.trans (by simp; omega))
      rcases x with i' | _ <;>
        [exact mem_image.mpr ⟨i', mem_univ _, rfl⟩; simp [G, completeBipartiteGraph_adj] at hx]
  omega

/-- For $t \ge 2$ and any $p, q, r \in \mathbb{N}$, $K_{1, t + 1}$ is not isomorphic to
$K_{2, r}^{p, q}$. -/
theorem isEmpty_iso_star_succ_k2rPendant {t : ℕ} (ht : 2 ≤ t) (p q r : ℕ) :
    IsEmpty (completeBipartiteGraph (Fin 1) (Fin (t + 1)) ≃g k2rPendant p q r) := by
  refine ⟨fun e ↦ ?_⟩
  have hcard : t + 2 = 2 + r + p + q := by
    have := Fintype.card_congr e.toEquiv; simp only [Fintype.card_sum, Fintype.card_fin] at this
    omega
  have hall : ∀ v, v ≠ e (.inl 0) → (k2rPendant p q r).Adj (e (.inl 0)) v := fun v hv ↦ by
    have hne : e.symm v ≠ .inl 0 := fun h ↦ hv (by rw [← e.apply_symm_apply v, h])
    rcases hx : e.symm v with i | j
    · exact absurd (congrArg Sum.inl (Fin.eq_zero i) ▸ hx) hne
    · have hadj : (completeBipartiteGraph (Fin 1) (Fin (t + 1))).Adj (.inl 0) (e.symm v) := by
        rw [hx]; simp
      simpa using e.map_rel_iff.mpr hadj
  rcases hc : e (.inl 0) with i | y
  · have hne : (i + 1 : Fin 2) ≠ i := by fin_cases i <;> decide
    have hadj := hall (.inl (i + 1)) (by rw [hc]; exact Sum.inl_injective.ne hne)
    rw [hc] at hadj; exact k2rPendant_adj_inl_inl p q r i (i + 1) hadj
  · have _ : Nontrivial (Fin r ⊕ Fin p ⊕ Fin q) := Fintype.one_lt_card_iff_nontrivial.mp
      (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
    obtain ⟨y', hy'⟩ := exists_ne y
    have hadj := hall (.inr y') (by rw [hc]; exact Sum.inr_injective.ne hy')
    rw [hc] at hadj; exact k2rPendant_adj_inr_inr p q r y y' hadj

/-- Linear upper bound $\mathrm{ex}(n, K_{2, t}, K_{1, t + 1}) \le n t$ for $t \ge 2$. -/
theorem generalizedExtremalNumber_k2t_star_succ_le (n : ℕ) {t : ℕ} (ht : 2 ≤ t) :
    generalizedExtremalNumber n (completeBipartiteGraph (Fin 2) (Fin t))
      (completeBipartiteGraph (Fin 1) (Fin (t + 1))) ≤ n * t := by
  classical
  refine generalizedExtremalNumber_le_iff.mpr fun G hfree ↦ ?_
  have hdeg : ∀ v : Fin n, G.degree v ≤ t := fun v ↦ by
    by_contra hgt
    obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq
      (show t + 1 ≤ #(G.neighborFinset v) by rw [G.card_neighborFinset_eq_degree]; omega)
    let eS : Fin (t + 1) ≃ S := (Finset.equivFinOfCardEq hS_card).symm
    have hne : ∀ j, (eS j).1 ≠ v := fun j ↦
      ((G.mem_neighborFinset _ _).mp (hS_sub (eS j).2)).ne.symm
    refine hfree ⟨⟨⟨fun x ↦ match x with | .inl _ => v | .inr j => (eS j).1, ?_⟩, ?_⟩⟩
    · rintro (_ | j) (_ | j') h
      · simp [completeBipartiteGraph_adj] at h
      · exact (G.mem_neighborFinset _ _).mp (hS_sub (eS j').2)
      · exact ((G.mem_neighborFinset _ _).mp (hS_sub (eS j).2)).symm
      · simp [completeBipartiteGraph_adj] at h
    · rintro (i | j) (i' | j') h
      · exact congrArg Sum.inl (Subsingleton.elim i i')
      · exact absurd h.symm (hne j')
      · exact absurd h (hne j)
      · exact congrArg Sum.inr (eS.injective (Subtype.ext h))
  have hsum : pairCommonChooseSum G t ≤ n * t := by
    rw [pairCommonChooseSum_def]
    calc ∑ u : Fin n, ∑ v ∈ univ.erase u, (#(G.neighborFinset u ∩ G.neighborFinset v)).choose t
        ≤ ∑ _u : Fin n, t := sum_le_sum fun u _ ↦ by
          rw [sum_commonNeighbors_choose_eq_sum_powersetCard]
          calc ∑ S ∈ (G.neighborFinset u).powersetCard t,
                #((univ.erase u).filter fun v ↦ S ⊆ G.neighborFinset v)
              ≤ ∑ _S ∈ (G.neighborFinset u).powersetCard t, t := sum_le_sum fun S hS ↦ by
                obtain ⟨w, hw⟩ := card_pos.mp (by rw [(mem_powersetCard.mp hS).2]; omega : 0 < #S)
                have hsub : (univ.erase u).filter (fun v ↦ S ⊆ G.neighborFinset v) ⊆
                    G.neighborFinset w := fun v hv ↦ (G.mem_neighborFinset _ _).mpr
                  ((G.mem_neighborFinset _ _).mp ((mem_filter.mp hv).2 hw)).symm
                exact (card_le_card hsub).trans
                  (by rw [G.card_neighborFinset_eq_degree]; exact hdeg w)
            _ = (G.degree u).choose t * t := by
                rw [sum_const, smul_eq_mul, card_powersetCard, G.card_neighborFinset_eq_degree]
            _ ≤ 1 * t := Nat.mul_le_mul_right t
                ((Nat.choose_le_choose t (hdeg u)).trans_eq (Nat.choose_self t))
            _ = t := one_mul t
      _ = n * t := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  exact (Nat.le_mul_of_pos_left _ (k2tFactor_pos t)).trans
    ((k2tFactor_mul_copyCount_k2t G ht).le.trans hsum)

/-- **Counterexample to the literal fourth branch of Theorem 1.3** (`main.tex:242`): for every
$t \ge 2$, $K_{1, t + 1}$ is bipartite, not contained in $K_{2, t}$, and not isomorphic to any
$K_{2, r}^{p, q}$, yet $\mathrm{ex}(n, K_{2, t}, K_{1, t + 1}) \le n t \neq \Omega(n^t)$. -/
theorem not_isOmega_generalizedExtremalNumber_k2t_star_succ {t : ℕ} (ht : 2 ≤ t) :
    ¬ ((fun n : ℕ ↦ (n : ℝ) ^ t) =O[atTop]
      (fun n : ℕ ↦ (generalizedExtremalNumber n (completeBipartiteGraph (Fin 2) (Fin t))
        (completeBipartiteGraph (Fin 1) (Fin (t + 1))) : ℝ))) := by
  intro hO
  obtain ⟨C, hC⟩ := hO.bound; obtain ⟨N, hN⟩ := eventually_atTop.mp hC
  obtain ⟨m, hm⟩ := exists_nat_gt (max C 0 * (t : ℝ))
  let n : ℕ := max N (max 1 m)
  have hn1 : 1 ≤ n := (le_max_left 1 m).trans (le_max_right N _)
  have hbound := hN n (le_max_left _ _)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hbound
  have hex : (generalizedExtremalNumber n (completeBipartiteGraph (Fin 2) (Fin t))
      (completeBipartiteGraph (Fin 1) (Fin (t + 1))) : ℝ) ≤ (n : ℝ) * (t : ℝ) := by
    exact_mod_cast generalizedExtremalNumber_k2t_star_succ_le n ht
  have h1 : (n : ℝ) ^ t ≤ max C 0 * ((n : ℝ) * (t : ℝ)) :=
    hbound.trans (mul_le_mul (le_max_left C 0) hex (by positivity) (le_max_right C 0))
  have h2 : (n : ℝ) * (n : ℝ) ≤ (n : ℝ) ^ t := by
    rw [← sq]; exact pow_le_pow_right₀ (by exact_mod_cast hn1) ht
  have h4 : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr ((le_max_right 1 m).trans (le_max_right N _))
  nlinarith [show (0 : ℝ) < n from Nat.cast_pos.mpr hn1, h1, h2, h4, hm]

end Theorem13Branch4

/-! ### 4. Theorem 1.3 Branch 5: $\chi(F) = k \ge 3$ and $M(k - 1, t)$ -/

section Theorem13Branch5

/-- Maximum number of copies of $K_{2, t}$ in an `n`-vertex `k`-colorable complete multipartite
graph (`M(k, t)` in `main.tex:230`). -/
def maxMultipartiteK2t (n k t : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ G : SimpleGraph (Fin n), G.IsCompleteMultipartite ∧ G.Colorable k ∧
    G.copyCount (completeBipartiteGraph (Fin 2) (Fin t)) = m}

/-- Definitional unfolding of `maxMultipartiteK2t`. -/
theorem maxMultipartiteK2t_def (n k t : ℕ) :
    maxMultipartiteK2t n k t =
      sSup {m : ℕ | ∃ G : SimpleGraph (Fin n), G.IsCompleteMultipartite ∧ G.Colorable k ∧
        G.copyCount (completeBipartiteGraph (Fin 2) (Fin t)) = m} := by
  unfold maxMultipartiteK2t; rfl

private lemma free_top_of_colorable_pred {V : Type*} {G : SimpleGraph V} {k : ℕ} (hk : 2 ≤ k)
    (hc : G.Colorable (k - 1)) : (⊤ : SimpleGraph (Fin k)).Free G := by
  rintro ⟨f⟩
  let col : G.Coloring (Fin (k - 1)) := hc.toColoring (by simp)
  have hle := Fintype.card_le_of_injective (fun i : Fin k ↦ col (f i)) fun i j hij ↦ by
    by_contra hne; exact col.valid (f.toHom.map_rel hne) hij
  simp only [Fintype.card_fin] at hle; omega

/-- By the Győri–Pach–Simonovits theorem, `maxMultipartiteK2t n (k - 1) t` equals
`ex(n, K_{2, t}, K_k)` for every $k \ge 2$. -/
theorem maxMultipartiteK2t_eq_generalizedExtremalNumber_top (n : ℕ) {k : ℕ} (hk : 2 ≤ k)
    (t : ℕ) :
    maxMultipartiteK2t n (k - 1) t =
      generalizedExtremalNumber n (completeBipartiteGraph (Fin 2) (Fin t))
        (⊤ : SimpleGraph (Fin k)) := by
  obtain ⟨G, hcm, hcol, _, heq⟩ :=
    exists_isCompleteMultipartite_copyCount_eq_generalizedExtremalNumber n hk
      (IsCompleteMultipartite.completeBipartiteGraph (Fin 2) (Fin t))
  have hbdd : BddAbove {m : ℕ | ∃ G' : SimpleGraph (Fin n), G'.IsCompleteMultipartite ∧
      G'.Colorable (k - 1) ∧ G'.copyCount (completeBipartiteGraph (Fin 2) (Fin t)) = m} :=
    ((Set.finite_range fun G' : SimpleGraph (Fin n) ↦
        G'.copyCount (completeBipartiteGraph (Fin 2) (Fin t))).subset
      (by rintro _ ⟨G', -, -, rfl⟩; exact ⟨G', rfl⟩)).bddAbove
  rw [maxMultipartiteK2t_def]
  exact le_antisymm
    (csSup_le ⟨G.copyCount (completeBipartiteGraph (Fin 2) (Fin t)), ⟨G, hcm, hcol, rfl⟩⟩
      fun _ ⟨_, _, hc', hm⟩ ↦ hm ▸ copyCount_le_generalizedExtremalNumber (Fintype.card_fin n)
        (free_top_of_colorable_pred hk hc'))
    (heq ▸ le_csSup hbdd ⟨G, hcm, hcol, rfl⟩)

/-- Existence of a `(k - 1)`-colorable complete multipartite graph on `Fin n` attaining
`maxMultipartiteK2t n (k - 1) t` (`k ≥ 2`). -/
theorem exists_isCompleteMultipartite_copyCount_eq_maxMultipartiteK2t (n : ℕ) {k : ℕ} (hk : 2 ≤ k)
    (t : ℕ) :
    ∃ G : SimpleGraph (Fin n), G.IsCompleteMultipartite ∧ G.Colorable (k - 1) ∧
      G.copyCount (completeBipartiteGraph (Fin 2) (Fin t)) = maxMultipartiteK2t n (k - 1) t := by
  obtain ⟨G, hcm, hcol, _, heq⟩ :=
    exists_isCompleteMultipartite_copyCount_eq_generalizedExtremalNumber n hk
      (IsCompleteMultipartite.completeBipartiteGraph (Fin 2) (Fin t))
  exact ⟨G, hcm, hcol, heq.trans (maxMultipartiteK2t_eq_generalizedExtremalNumber_top n hk t).symm⟩

/-- Lower bound $M(k - 1, t) = \Omega(n^{t + 2})$ for $k \ge 3$ and $t \ge 2$ via the balanced
complete bipartite graph $K_{\lfloor n / 2 \rfloor, \lceil n / 2 \rceil}$ (`main.tex:230`). -/
theorem maxMultipartiteK2t_isOmega {t k : ℕ} (ht : 2 ≤ t) (hk : 3 ≤ k) :
    (fun n : ℕ ↦ (n : ℝ) ^ (t + 2)) =O[atTop]
      (fun n : ℕ ↦ (maxMultipartiteK2t n (k - 1) t : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound (4 ^ (t + 3) * (t.factorial : ℝ)) ?_
  filter_upwards [eventually_ge_atTop (4 * (t + 2))] with n hn
  let a := n / 2; let b := n - n / 2
  let B := completeBipartiteGraph (Fin a) (Fin b)
  have hcard : Fintype.card (Fin a ⊕ Fin b) = n := by
    simp only [Fintype.card_sum, Fintype.card_fin, a, b]; omega
  have hcol2 : B.Colorable 2 :=
    ⟨Coloring.mk (fun x ↦ match x with | .inl _ => (0 : Fin 2) | .inr _ => (1 : Fin 2))
      fun {u v} h ↦ by rcases u with _ | _ <;> rcases v with _ | _ <;>
        simp [B, completeBipartiteGraph_adj] at h ⊢⟩
  have hcopy_le : B.copyCount (completeBipartiteGraph (Fin 2) (Fin t)) ≤
      maxMultipartiteK2t n (k - 1) t := by
    rw [maxMultipartiteK2t_eq_generalizedExtremalNumber_top n (by omega) t]
    exact copyCount_le_generalizedExtremalNumber hcard
      (free_top_of_colorable_pred (by omega) (hcol2.mono (by omega)))
  have hr : (a : ℝ) * ((a - 1 : ℕ) : ℝ) * ((b - t : ℕ) : ℝ) ^ t ≤
      (t.factorial : ℝ) * (4 * (maxMultipartiteK2t n (k - 1) t : ℝ)) := by
    exact_mod_cast (mul_descFactorial_le_four_mul_copyCount_bipartite a b ht).trans
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hcopy_le))
  have ha_ge : (n : ℝ) / 4 ≤ (a : ℝ) := by
    have : (n : ℝ) ≤ 4 * (a : ℝ) := by exact_mod_cast (by omega : n ≤ 4 * a)
    linarith
  have ha1_ge : (n : ℝ) / 4 ≤ ((a - 1 : ℕ) : ℝ) := by
    have : (n : ℝ) ≤ 4 * ((a - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 4 * (a - 1))
    linarith
  have hbt_ge : (n : ℝ) / 4 ≤ ((b - t : ℕ) : ℝ) := by
    have : (n : ℝ) ≤ 4 * ((b - t : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 4 * (b - t))
    linarith
  have hpow_ge : (n : ℝ) ^ (t + 2) / (4 : ℝ) ^ (t + 2) ≤
      (a : ℝ) * ((a - 1 : ℕ) : ℝ) * ((b - t : ℕ) : ℝ) ^ t := by
    rw [← div_pow, pow_add, sq]
    calc ((n : ℝ) / 4) ^ t * ((n : ℝ) / 4 * ((n : ℝ) / 4))
        ≤ ((b - t : ℕ) : ℝ) ^ t * ((a : ℝ) * ((a - 1 : ℕ) : ℝ)) :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) hbt_ge t)
            (mul_le_mul ha_ge ha1_ge (by positivity) (by positivity))
            (by positivity) (by positivity)
      _ = (a : ℝ) * ((a - 1 : ℕ) : ℝ) * ((b - t : ℕ) : ℝ) ^ t := by ring
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have hfin : (n : ℝ) ^ (t + 2) ≤ (4 : ℝ) ^ (t + 2) *
      ((t.factorial : ℝ) * (4 * (maxMultipartiteK2t n (k - 1) t : ℝ))) :=
    ((div_le_iff₀ (by positivity)).mp (hpow_ge.trans hr)).trans_eq (mul_comm _ _)
  have hpow_eq : (4 : ℝ) ^ (t + 3) = (4 : ℝ) ^ (t + 2) * 4 := by
    rw [show t + 3 = (t + 2) + 1 by omega, pow_succ]
  exact hfin.trans_eq (by rw [hpow_eq]; ring)

/-- **Theorem 1.3, branch 5 (`main.tex:243, 447`)**: for $t \ge 2$ and any finite
graph $F$ with $\chi(F) = k \ge 3$,
$\mathrm{ex}(n, K_{2, t}, F) \sim \mathcal{N}(K_{2, t}, M(k - 1, t))$. -/
theorem generalizedExtremalNumber_k2t_chromaticNumber_isEquivalent {U : Type*} [Finite U]
    {F : SimpleGraph U} {t k : ℕ} (ht : 2 ≤ t) (hk : 3 ≤ k)
    (hχ : F.chromaticNumber = (k : ℕ∞)) :
    (fun n : ℕ ↦ (generalizedExtremalNumber n (completeBipartiteGraph (Fin 2) (Fin t)) F : ℝ))
      ~[atTop]
    (fun n : ℕ ↦ (maxMultipartiteK2t n (k - 1) t : ℝ)) := by
  cases nonempty_fintype U
  have ho := generalizedExtremalNumber_chromaticNumber_sub_le_isLittleO (by omega : 2 ≤ k)
    (IsCompleteMultipartite.completeBipartiteGraph (Fin 2) (Fin t)) hχ
  rw [show Fintype.card (Fin 2 ⊕ Fin t) = t + 2 by
    simp only [Fintype.card_sum, Fintype.card_fin]; omega] at ho
  have ho' : (fun n : ℕ ↦
      (generalizedExtremalNumber n (completeBipartiteGraph (Fin 2) (Fin t)) F : ℝ) -
        (maxMultipartiteK2t n (k - 1) t : ℝ)) =o[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (t + 2)) := by
    refine ho.congr' (Eventually.of_forall fun n ↦ ?_) EventuallyEq.rfl
    dsimp only; rw [maxMultipartiteK2t_eq_generalizedExtremalNumber_top n (by omega) t]
  exact ho'.trans_isBigO (maxMultipartiteK2t_isOmega ht hk)

end Theorem13Branch5

end Papers.arxiv_2107_10610
