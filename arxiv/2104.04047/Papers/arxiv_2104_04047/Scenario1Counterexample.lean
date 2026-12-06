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

public import Papers.arxiv_2104_04047.Indistinguishability

import Mathlib.Data.Nat.Choose.Bounds

/-!
# Asymptotic Counterexample to Literal Scenario 1 Heterogeneity (Eq. (5))

This module proves `scenario1_global_vs_local_heterogeneity_counterexample`, showing that replacing
`|S|^{(m)} / |S|` with the printed global normalization `N^{(m)} / N` in Scenario 1 Equation (5)
(`main.tex:228`) admits valid model sequences satisfying all standing assumptions of Section 2
(`SparsityCondition`, `IndistinguishabilityCondition`, `n = O(N^{1/2 - δ})`, Eq. (6), and
printed Eq. (5)) that violate the local inequality at `main.tex:570` and the cardinality lower
bound of Lemma 4.3 (`main.tex:556–575`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ProbabilityTheory unitInterval ENNReal NNReal

namespace Papers.arxiv_2104_04047

section Scenario1AsymptoticCounterexample

private structure Scenario1CexpCtx where
  M : ℕ → ℕ
  hM1000 : ∀ k, 1000 ≤ M k
  hM_top : Tendsto M atTop atTop

private def scN (c : Scenario1CexpCtx) (k : ℕ) : ℕ := (c.M k) ^ 16
private def scn (c : Scenario1CexpCtx) (k : ℕ) : ℕ := (c.M k) ^ 6
private def scd (c : Scenario1CexpCtx) (k : ℕ) : ℕ := (c.M k) ^ 2

private noncomputable def scHi (c : Scenario1CexpCtx) (k : ℕ) : unitInterval :=
  ⟨1 / (c.M k : ℝ), div_nonneg zero_le_one (Nat.cast_nonneg _),
    (div_le_one (Nat.cast_pos.mpr (by have := c.hM1000 k; omega))).mpr
      (by exact_mod_cast (by have := c.hM1000 k; omega : 1 ≤ c.M k))⟩

private noncomputable def scLo (c : Scenario1CexpCtx) (k : ℕ) : unitInterval :=
  ⟨1 / (c.M k : ℝ) ^ 10, div_nonneg zero_le_one (pow_nonneg (Nat.cast_nonneg _) 10),
    (div_le_one (pow_pos (Nat.cast_pos.mpr (by have := c.hM1000 k; omega)) 10)).mpr
      (by exact_mod_cast Nat.one_le_pow 10 _ (by have := c.hM1000 k; omega))⟩

private def scD0 (c : Scenario1CexpCtx) (k : ℕ) : Finset (Fin (scN c k)) :=
  (Finset.range (scd c k)).attach.map
    ⟨fun i ↦ ⟨i.1, (Finset.mem_range.mp i.2).trans
      (Nat.pow_lt_pow_right (by have := c.hM1000 k; omega) (by decide : 2 < 16))⟩,
      fun _ _ h ↦ Subtype.ext (congrArg Fin.val h)⟩

private def scS0 (c : Scenario1CexpCtx) (k : ℕ) : Finset (Fin (scN c k)) :=
  (Finset.range (scn c k)).attach.map
    ⟨fun i ↦ ⟨i.1, (Finset.mem_range.mp i.2).trans
      (Nat.pow_lt_pow_right (by have := c.hM1000 k; omega) (by decide : 6 < 16))⟩,
      fun _ _ h ↦ Subtype.ext (congrArg Fin.val h)⟩

private noncomputable def scP (c : Scenario1CexpCtx) (k : ℕ)
    (e : Hyperedge 3 (scN c k)) : unitInterval :=
  by classical exact if (e : Finset (Fin (scN c k))) ⊆ scD0 c k then scHi c k else scLo c k

private noncomputable def scRho (c : Scenario1CexpCtx) (k : ℕ)
    (_S : Finset (Fin (scN c k))) : ℝ :=
  1 + Real.sqrt (40 * Real.log (c.M k : ℝ) / (c.M k : ℝ) ^ 3)

private lemma cexp_M_rge (c : Scenario1CexpCtx) (k : ℕ) : (1000 : ℝ) ≤ (c.M k : ℝ) := by
  exact_mod_cast c.hM1000 k

private lemma cexp_M_pos (c : Scenario1CexpCtx) (k : ℕ) : (0 : ℝ) < (c.M k : ℝ) := by
  linarith only [cexp_M_rge c k]

private lemma cexp_log_M_ge6 {M : ℕ} (hM : 1000 ≤ M) : 6 ≤ Real.log (M : ℝ) := by
  have h16 : (5 / 6 : ℝ) ≤ Real.exp (-(1 / 6 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 6 : ℝ))]
  have hexp_16 : Real.exp (1 / 6 : ℝ) ≤ 6 / 5 := by
    have hpos := Real.exp_pos (1 / 6 : ℝ)
    rw [Real.exp_neg] at h16
    have h2 : (5 / 6 : ℝ) * Real.exp (1 / 6 : ℝ) ≤ 1 := by
      simpa [inv_mul_cancel₀ hpos.ne'] using mul_le_mul_of_nonneg_right h16 hpos.le
    linarith
  have hexp_6 : Real.exp 6 ≤ (1000 : ℝ) := by
    have hpow : (Real.exp (1 / 6 : ℝ)) ^ 36 = Real.exp 6 := by rw [← Real.exp_nat_mul]; norm_num
    calc Real.exp 6 = (Real.exp (1 / 6 : ℝ)) ^ 36 := hpow.symm
      _ ≤ (6 / 5 : ℝ) ^ 36 := pow_le_pow_left₀ (Real.exp_pos _).le hexp_16 36
      _ ≤ 1000 := by norm_num
  have hM_r : (1000 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have h2 := Real.log_le_log (Real.exp_pos 6) (hexp_6.trans hM_r)
  rwa [Real.log_exp] at h2

private lemma cexp_choose_3_ge_cube_div_24 {x : ℕ} (hx : 10 ≤ x) :
    (x : ℝ) ^ 3 / 24 ≤ (x.choose 3 : ℝ) := by
  have hdf := Nat.descFactorial_eq_factorial_mul_choose x 3
  have hfact : (3 : ℕ).factorial = 6 := by decide
  rw [hfact] at hdf
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, mul_one] at hdf
  have hcast : 6 * (x.choose 3 : ℝ) = ((x : ℝ) - 2) * (((x : ℝ) - 1) * (x : ℝ)) := by
    have h1 : (6 * x.choose 3 : ℕ) = (x - 2) * ((x - 1) * x) := hdf.symm
    have h2 := congrArg (Nat.cast (R := ℝ)) h1
    push_cast [Nat.cast_sub (by omega : 2 ≤ x), Nat.cast_sub (by omega : 1 ≤ x)] at h2
    exact h2
  have hx1 : (x : ℝ) ≤ 2 * ((x : ℝ) - 1) := by
    have : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (by omega : 2 ≤ x)
    linarith
  have hx2 : (x : ℝ) ≤ 2 * ((x : ℝ) - 2) := by
    have : (4 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (by omega : 4 ≤ x)
    linarith
  have hx0 : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg x
  nlinarith [mul_le_mul hx1 (mul_le_mul hx2 le_rfl hx0 (by linarith)) (by positivity) (by linarith)]

private lemma cexp_choose_3_div_card_le_sq (d : ℕ) : (d.choose 3 : ℝ) / (d : ℝ) ≤ (d : ℝ) ^ 2 := by
  by_cases hd0 : d = 0
  · subst hd0; simp
  · have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
    have hch : (d.choose 3 : ℝ) ≤ (d : ℝ) ^ 3 := by exact_mod_cast Nat.choose_le_pow d 3
    rw [div_le_iff₀ hd_pos]
    linarith [show (d : ℝ) ^ 2 * (d : ℝ) = (d : ℝ) ^ 3 by ring]

private lemma cexp_choose_3_le_cube_div_6 (x : ℕ) : (x.choose 3 : ℝ) ≤ (x : ℝ) ^ 3 / 6 := by
  have hdf := Nat.descFactorial_eq_factorial_mul_choose x 3
  have hfact : (3 : ℕ).factorial = 6 := by decide
  rw [hfact] at hdf
  have hle : 6 * x.choose 3 ≤ x ^ 3 := by
    rw [hdf.symm]; exact Nat.descFactorial_le_pow x 3
  have hcast : (6 : ℝ) * (x.choose 3 : ℝ) ≤ (x : ℝ) ^ 3 := by exact_mod_cast hle
  linarith

private lemma scD0_card (c : Scenario1CexpCtx) (k : ℕ) : (scD0 c k).card = scd c k := by
  dsimp only [scD0]; rw [Finset.card_map, Finset.card_attach, Finset.card_range]

private lemma scS0_card (c : Scenario1CexpCtx) (k : ℕ) : (scS0 c k).card = scn c k := by
  dsimp only [scS0]; rw [Finset.card_map, Finset.card_attach, Finset.card_range]

private lemma scD0_sub_scS0 (c : Scenario1CexpCtx) (k : ℕ) : scD0 c k ⊆ scS0 c k := by
  intro x hx
  rcases Finset.mem_map.mp hx with ⟨a, _, rfl⟩
  have hd_lt : scd c k < scn c k :=
    Nat.pow_lt_pow_right (by have := c.hM1000 k; omega) (by decide : 2 < 6)
  refine Finset.mem_map.mpr ⟨⟨a.1, Finset.mem_range.mpr
    ((Finset.mem_range.mp a.2).trans hd_lt)⟩, Finset.mem_attach _ _, rfl⟩

private lemma sc_n_lt_N (c : Scenario1CexpCtx) (k : ℕ) : 3 ≤ scn c k ∧ scn c k < scN c k := by
  have := c.hM1000 k
  have hn3 : 3 ≤ scn c k := by
    dsimp [scn]
    have hMp : 1000 ≤ (c.M k) ^ 6 := (by omega : 1000 ≤ c.M k).trans (Nat.le_self_pow (by decide) _)
    omega
  refine ⟨hn3, ?_⟩
  dsimp [scn, scN]
  exact Nat.pow_lt_pow_right (by omega) (by decide : 6 < 16)

private lemma scP_bds (c : Scenario1CexpCtx) (k : ℕ) (e : Hyperedge 3 (scN c k)) :
    (1 / (c.M k : ℝ) ^ 10 : ℝ) ≤ (scP c k e : ℝ) ∧ (scP c k e : ℝ) ≤ 1 / (c.M k : ℝ) := by
  dsimp only [scP]; split_ifs
  · refine ⟨?_, le_rfl⟩
    dsimp [scHi]
    exact one_div_le_one_div_of_le (cexp_M_pos c k)
      (le_self_pow₀ (by linarith [cexp_M_rge c k]) (by decide))
  · refine ⟨le_rfl, ?_⟩
    dsimp [scLo]
    exact one_div_le_one_div_of_le (cexp_M_pos c k)
      (le_self_pow₀ (by linarith [cexp_M_rge c k]) (by decide))

private lemma sc_edgeRate_ge_lo (c : Scenario1CexpCtx) (k : ℕ) {D : Finset (Fin (scN c k))}
    (hD : 3 ≤ D.card) : 1 / (c.M k : ℝ) ^ 10 ≤ edgeRate (scP c k) D := by
  have hch : 0 < (D.card.choose 3 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hD)
  rw [edgeRate_def, le_div_iff₀ hch, nullExpectedEdges_def, mul_comm,
    ← show ∑ _e ∈ subHyperedges 3 D, (1 / (c.M k : ℝ) ^ 10) =
      (D.card.choose 3 : ℝ) * (1 / (c.M k : ℝ) ^ 10) by
    rw [Finset.sum_const, card_subHyperedges, nsmul_eq_mul]]
  exact Finset.sum_le_sum fun e _ ↦ (scP_bds c k e).1

private lemma sc_edgeRate_le_hi (c : Scenario1CexpCtx) (k : ℕ) (D : Finset (Fin (scN c k))) :
    edgeRate (scP c k) D ≤ 1 / (c.M k : ℝ) := by
  by_cases hD : 3 ≤ D.card
  · have hch : 0 < (D.card.choose 3 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hD)
    rw [edgeRate_def, div_le_iff₀ hch, nullExpectedEdges_def, mul_comm,
      ← show ∑ _e ∈ subHyperedges 3 D, (1 / (c.M k : ℝ)) =
        (D.card.choose 3 : ℝ) * (1 / (c.M k : ℝ)) by
      rw [Finset.sum_const, card_subHyperedges, nsmul_eq_mul]]
    exact Finset.sum_le_sum fun e _ ↦ (scP_bds c k e).2
  · push Not at hD; rw [edgeRate_eq_zero_of_card_lt _ hD]
    have hMk := cexp_M_pos c k; positivity

private lemma sc_E_upper (c : Scenario1CexpCtx) (k : ℕ) (D : Finset (Fin (scN c k))) :
    nullExpectedEdges (scP c k) D ≤
      (((D ∩ scD0 c k).card.choose 3 : ℝ) / (c.M k : ℝ)) +
        ((D.card.choose 3 : ℝ) / (c.M k : ℝ) ^ 10) := by
  classical
  have hMk := cexp_M_pos c k
  have hD0_in_D :
      (subHyperedges 3 D).filter (fun e : Hyperedge 3 (scN c k) ↦
        (e : Finset (Fin (scN c k))) ⊆ scD0 c k) ⊆ subHyperedges 3 (D ∩ scD0 c k) := fun e he ↦
    mem_subHyperedges_iff.mpr
      (Finset.subset_inter (mem_subHyperedges_iff.mp (Finset.mem_filter.mp he).1)
        (Finset.mem_filter.mp he).2)
  have hsplit : nullExpectedEdges (scP c k) D =
      ∑ e ∈ (subHyperedges 3 D).filter
          (fun e : Hyperedge 3 (scN c k) ↦ (e : Finset (Fin (scN c k))) ⊆ scD0 c k),
        (scP c k e : ℝ) +
      ∑ e ∈ (subHyperedges 3 D).filter
          (fun e : Hyperedge 3 (scN c k) ↦ ¬(e : Finset (Fin (scN c k))) ⊆ scD0 c k),
        (scP c k e : ℝ) := by
    rw [nullExpectedEdges_def, Finset.sum_filter_add_sum_filter_not]
  have h1 :
      ∑ e ∈ (subHyperedges 3 D).filter
          (fun e : Hyperedge 3 (scN c k) ↦ (e : Finset (Fin (scN c k))) ⊆ scD0 c k),
        (scP c k e : ℝ) ≤ (((D ∩ scD0 c k).card.choose 3 : ℝ) / (c.M k : ℝ)) := by
    calc ∑ e ∈ (subHyperedges 3 D).filter
            (fun e : Hyperedge 3 (scN c k) ↦ (e : Finset (Fin (scN c k))) ⊆ scD0 c k),
            (scP c k e : ℝ)
        ≤ ∑ _e ∈ (subHyperedges 3 D).filter
              (fun e : Hyperedge 3 (scN c k) ↦ (e : Finset (Fin (scN c k))) ⊆ scD0 c k),
            (1 / (c.M k : ℝ)) := Finset.sum_le_sum fun e _ ↦ (scP_bds c k e).2
      _ ≤ ∑ _e ∈ subHyperedges 3 (D ∩ scD0 c k), (1 / (c.M k : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hD0_in_D fun _ _ _ ↦ by positivity
      _ = ((D ∩ scD0 c k).card.choose 3 : ℝ) / (c.M k : ℝ) := by
          rw [Finset.sum_const, card_subHyperedges, nsmul_eq_mul]; ring
  have h2 :
      ∑ e ∈ (subHyperedges 3 D).filter
          (fun e : Hyperedge 3 (scN c k) ↦ ¬(e : Finset (Fin (scN c k))) ⊆ scD0 c k),
        (scP c k e : ℝ) ≤ (D.card.choose 3 : ℝ) / (c.M k : ℝ) ^ 10 := by
    calc ∑ e ∈ (subHyperedges 3 D).filter
            (fun e : Hyperedge 3 (scN c k) ↦ ¬(e : Finset (Fin (scN c k))) ⊆ scD0 c k),
            (scP c k e : ℝ)
        = ∑ _e ∈ (subHyperedges 3 D).filter
              (fun e : Hyperedge 3 (scN c k) ↦ ¬(e : Finset (Fin (scN c k))) ⊆ scD0 c k),
            (1 / (c.M k : ℝ) ^ 10) := by
          refine Finset.sum_congr rfl fun e he ↦ ?_
          have hnot : ¬(e : Finset (Fin (scN c k))) ⊆ scD0 c k := (Finset.mem_filter.mp he).2
          dsimp only [scP]; simp only [hnot, ↓reduceIte]; rfl
      _ ≤ ∑ _e ∈ subHyperedges 3 D, (1 / (c.M k : ℝ) ^ 10) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ ↦ by positivity
      _ = (D.card.choose 3 : ℝ) / (c.M k : ℝ) ^ 10 := by
          rw [Finset.sum_const, card_subHyperedges, nsmul_eq_mul]; ring
  rw [hsplit]; exact add_le_add h1 h2

private lemma sc_edgeRate_S_bounds (c : Scenario1CexpCtx) (k : ℕ) {S : Finset (Fin (scN c k))}
    (hS : S.card = scn c k) :
    1 / (c.M k : ℝ) ^ 10 ≤ edgeRate (scP c k) S ∧ edgeRate (scP c k) S ≤ 48 / (c.M k : ℝ) ^ 10 := by
  have hMk := cexp_M_pos c k
  have hS3 : 3 ≤ S.card := by rw [hS]; exact (sc_n_lt_N c k).1
  refine ⟨sc_edgeRate_ge_lo c k hS3, ?_⟩
  have hE := sc_E_upper c k S
  have hsub1 : (S ∩ scD0 c k).card ≤ scd c k :=
    (Finset.card_le_card Finset.inter_subset_right).trans_eq (scD0_card c k)
  have hch1 : (((S ∩ scD0 c k).card.choose 3 : ℝ) / (c.M k : ℝ)) ≤ (c.M k : ℝ) ^ 5 / 6 := by
    have h1 := (cexp_choose_3_le_cube_div_6 (S ∩ scD0 c k).card).trans
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
        (Nat.cast_le (α := ℝ).mpr hsub1) 3) (by norm_num))
    have h2 : (scd c k : ℝ) ^ 3 = (c.M k : ℝ) ^ 6 := by dsimp [scd]; push_cast; ring
    rw [h2] at h1
    calc (((S ∩ scD0 c k).card.choose 3 : ℝ) / (c.M k : ℝ))
        ≤ ((c.M k : ℝ) ^ 6 / 6) / (c.M k : ℝ) := div_le_div_of_nonneg_right h1 hMk.le
      _ = (c.M k : ℝ) ^ 5 / 6 := by field_simp [hMk.ne']
  have hch2 : (S.card.choose 3 : ℝ) / (c.M k : ℝ) ^ 10 ≤ (c.M k : ℝ) ^ 8 / 6 := by
    have h1 := cexp_choose_3_le_cube_div_6 S.card
    have h2 : (S.card : ℝ) ^ 3 = (c.M k : ℝ) ^ 18 := by rw [hS]; dsimp [scn]; push_cast; ring
    rw [h2] at h1
    calc (S.card.choose 3 : ℝ) / (c.M k : ℝ) ^ 10
        ≤ ((c.M k : ℝ) ^ 18 / 6) / (c.M k : ℝ) ^ 10 := div_le_div_of_nonneg_right h1 (by positivity)
      _ = (c.M k : ℝ) ^ 8 / 6 := by field_simp [hMk.ne']
  have hM5_le_M8 : (c.M k : ℝ) ^ 5 / 6 ≤ (c.M k : ℝ) ^ 8 / 6 :=
    div_le_div_of_nonneg_right
      (pow_le_pow_right₀ (by linarith [cexp_M_rge c k]) (by decide : 5 ≤ 8)) (by norm_num)
  have hn10 : 10 ≤ S.card := by
    rw [hS]; dsimp [scn]; have := c.hM1000 k
    exact (by decide : 10 ≤ 1000).trans
      ((by omega : 1000 ≤ c.M k).trans (Nat.le_self_pow (by decide : 6 ≠ 0) (c.M k)))
  have hch_ge : (c.M k : ℝ) ^ 18 / 24 ≤ (S.card.choose 3 : ℝ) := by
    have h1 := cexp_choose_3_ge_cube_div_24 hn10
    have h2 : (S.card : ℝ) ^ 3 = (c.M k : ℝ) ^ 18 := by rw [hS]; dsimp [scn]; push_cast; ring
    rwa [h2] at h1
  rw [edgeRate_def]
  calc nullExpectedEdges (scP c k) S / (S.card.choose 3 : ℝ)
      ≤ ((c.M k : ℝ) ^ 8 / 6 + (c.M k : ℝ) ^ 8 / 6) / ((c.M k : ℝ) ^ 18 / 24) :=
        div_le_div₀ (by positivity) (hE.trans (add_le_add (hch1.trans hM5_le_M8) hch2))
          (by positivity) hch_ge
    _ = 8 / (c.M k : ℝ) ^ 10 := by field_simp [hMk.ne']; ring
    _ ≤ 48 / (c.M k : ℝ) ^ 10 := by gcongr; norm_num

private lemma sc_ind_cond (c : Scenario1CexpCtx) :
    IndistinguishabilityCondition (scP c) (scn c) (scRho c) (1 / 4) := by
  rw [indistinguishabilityCondition_iff]
  refine ⟨by norm_num, by norm_num, Eventually.of_forall fun k S hS ↦ ⟨?_, fun D hDS ↦ ?_⟩⟩
  · have hMk := cexp_M_pos c k; dsimp [scRho]
    linarith [Real.sqrt_nonneg (40 * Real.log (c.M k : ℝ) / (c.M k : ℝ) ^ 3)]
  · by_cases h3 : 3 ≤ D.card
    · have hMk := cexp_M_pos c k; have hMr := cexp_M_rge c k
      have hD_le_n : D.card ≤ scn c k := hS ▸ Finset.card_le_card hDS
      have hD_pos : (0 : ℝ) < (D.card : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlogM_pos : 0 < Real.log (c.M k : ℝ) := by linarith [cexp_log_M_ge6 (c.hM1000 k)]
      have hkl_le : klRate (scRho c k S - 1) ≤ 40 * Real.log (c.M k : ℝ) / (c.M k : ℝ) ^ 3 := by
        dsimp [scRho]; rw [add_sub_cancel_left]
        exact (klRate_le_sq (Real.sqrt_nonneg _)).trans_eq (Real.sq_sqrt (by positivity))
      have hlog_Nn : 10 * Real.log (c.M k : ℝ) ≤ Real.log ((scN c k : ℝ) / (D.card : ℝ)) := by
        have h1 : (c.M k : ℝ) ^ 10 ≤ (scN c k : ℝ) / (D.card : ℝ) := by
          rw [show (scN c k : ℝ) = (c.M k : ℝ) ^ 16 by dsimp [scN]; push_cast; ring,
            le_div_iff₀ hD_pos]
          have hDn : (D.card : ℝ) ≤ (c.M k : ℝ) ^ 6 := by
            have := Nat.cast_le (α := ℝ).mpr hD_le_n
            dsimp [scn] at this; push_cast at this; exact this
          calc (c.M k : ℝ) ^ 10 * (D.card : ℝ) ≤ (c.M k : ℝ) ^ 10 * (c.M k : ℝ) ^ 6 :=
                mul_le_mul_of_nonneg_left hDn (pow_nonneg hMk.le 10)
            _ = (c.M k : ℝ) ^ 16 := by ring
        have h2 := Real.log_le_log (pow_pos hMk 10) h1
        rwa [Real.log_pow, Nat.cast_ofNat] at h2
      have hlog_D_pos : 0 < Real.log ((scN c k : ℝ) / (D.card : ℝ)) :=
        lt_of_lt_of_le (mul_pos (by norm_num) hlogM_pos) hlog_Nn
      have hpart2 : ((D.card.choose 3 : ℝ) / (c.M k : ℝ) ^ 10) /
          ((D.card : ℝ) * Real.log ((scN c k : ℝ) / (D.card : ℝ))) ≤
          (c.M k : ℝ) ^ 2 / (60 * Real.log (c.M k : ℝ)) := by
        have h1 : (D.card.choose 3 : ℝ) / (D.card : ℝ) ≤ (D.card : ℝ) ^ 2 / 6 := by
          rw [div_le_div_iff₀ hD_pos (by norm_num)]; linarith [cexp_choose_3_le_cube_div_6 D.card]
        have hD_le_M6 : (D.card : ℝ) ≤ (c.M k : ℝ) ^ 6 := by
          have := Nat.cast_le (α := ℝ).mpr hD_le_n
          dsimp [scn] at this; push_cast at this; exact this
        have h2 : (D.card.choose 3 : ℝ) / (D.card : ℝ) ≤ (c.M k : ℝ) ^ 12 / 6 :=
          h1.trans ((div_le_div_of_nonneg_right (pow_le_pow_left₀ hD_pos.le hD_le_M6 2)
            (by norm_num)).trans_eq (by ring))
        calc ((D.card.choose 3 : ℝ) / (c.M k : ℝ) ^ 10) /
              ((D.card : ℝ) * Real.log ((scN c k : ℝ) / (D.card : ℝ)))
            = ((D.card.choose 3 : ℝ) / (D.card : ℝ)) /
                ((c.M k : ℝ) ^ 10 * Real.log ((scN c k : ℝ) / (D.card : ℝ))) := by ring
          _ ≤ ((c.M k : ℝ) ^ 12 / 6) / ((c.M k : ℝ) ^ 10 * (10 * Real.log (c.M k : ℝ))) :=
              div_le_div₀ (by positivity) h2 (by positivity)
                (mul_le_mul_of_nonneg_left hlog_Nn (by positivity))
          _ = (c.M k : ℝ) ^ 2 / (60 * Real.log (c.M k : ℝ)) := by
              field_simp [hMk.ne', hlogM_pos.ne']; ring
      have hpart1 : (((D ∩ scD0 c k).card.choose 3 : ℝ) / (c.M k : ℝ)) /
          ((D.card : ℝ) * Real.log ((scN c k : ℝ) / (D.card : ℝ))) ≤
          (c.M k : ℝ) ^ 3 / (80 * Real.log (c.M k : ℝ)) := by
        let a := (D ∩ scD0 c k).card
        have ha_le_d : a ≤ scd c k :=
          (Finset.card_le_card Finset.inter_subset_right).trans_eq (scD0_card c k)
        have ha_r_le_d : (a : ℝ) ≤ (c.M k : ℝ) ^ 2 := by
          have := Nat.cast_le (α := ℝ).mpr ha_le_d
          dsimp [scd] at this; push_cast at this; exact this
        have ha_r_le_D : (a : ℝ) ≤ (D.card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)
        by_cases hD_big : 2 * scd c k ≤ D.card
        · have hnum : (a.choose 3 : ℝ) / (D.card : ℝ) ≤ (c.M k : ℝ) ^ 4 / 12 := by
            have hch := cexp_choose_3_le_cube_div_6 a
            have ha3 : (a : ℝ) ^ 3 ≤ ((c.M k : ℝ) ^ 2) ^ 3 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) ha_r_le_d 3
            have hD2d : 2 * (c.M k : ℝ) ^ 2 ≤ (D.card : ℝ) := by
              have := Nat.cast_le (α := ℝ).mpr hD_big
              dsimp [scd] at this; push_cast at this; exact this
            calc (a.choose 3 : ℝ) / (D.card : ℝ)
                ≤ ((c.M k : ℝ) ^ 6 / 6) / (2 * (c.M k : ℝ) ^ 2) :=
                  div_le_div₀ (by positivity) (hch.trans (div_le_div_of_nonneg_right
                    (ha3.trans_eq (by ring)) (by norm_num))) (by positivity) hD2d
              _ = (c.M k : ℝ) ^ 4 / 12 := by field_simp [hMk.ne']; ring
          calc ((a.choose 3 : ℝ) / (c.M k : ℝ)) /
                ((D.card : ℝ) * Real.log ((scN c k : ℝ) / (D.card : ℝ)))
              = ((a.choose 3 : ℝ) / (D.card : ℝ)) /
                  ((c.M k : ℝ) * Real.log ((scN c k : ℝ) / (D.card : ℝ))) := by ring
            _ ≤ ((c.M k : ℝ) ^ 4 / 12) / ((c.M k : ℝ) * (10 * Real.log (c.M k : ℝ))) :=
                div_le_div₀ (by positivity) hnum (by positivity)
                  (mul_le_mul_of_nonneg_left hlog_Nn hMk.le)
            _ = (c.M k : ℝ) ^ 3 / (120 * Real.log (c.M k : ℝ)) := by
                field_simp [hMk.ne', hlogM_pos.ne']; ring
            _ ≤ (c.M k : ℝ) ^ 3 / (80 * Real.log (c.M k : ℝ)) := by gcongr; norm_num
        · push Not at hD_big
          have hnum : (a.choose 3 : ℝ) / (D.card : ℝ) ≤ (c.M k : ℝ) ^ 4 / 6 := by
            have hch := cexp_choose_3_le_cube_div_6 a
            have h1 : (a : ℝ) ^ 3 ≤ (D.card : ℝ) * (c.M k : ℝ) ^ 4 := by
              calc (a : ℝ) ^ 3 = (a : ℝ) * (a : ℝ) ^ 2 := by ring
                _ ≤ (D.card : ℝ) * ((c.M k : ℝ) ^ 2) ^ 2 :=
                    mul_le_mul ha_r_le_D (pow_le_pow_left₀ (Nat.cast_nonneg _) ha_r_le_d 2)
                      (by positivity) hD_pos.le
                _ = (D.card : ℝ) * (c.M k : ℝ) ^ 4 := by ring
            calc (a.choose 3 : ℝ) / (D.card : ℝ)
                ≤ ((D.card : ℝ) * (c.M k : ℝ) ^ 4 / 6) / (D.card : ℝ) :=
                  div_le_div_of_nonneg_right
                    (hch.trans (div_le_div_of_nonneg_right h1 (by norm_num))) hD_pos.le
              _ = (c.M k : ℝ) ^ 4 / 6 := by field_simp [hD_pos.ne']
          have hlog_Dsmall : (40 / 3 : ℝ) * Real.log (c.M k : ℝ) ≤
              Real.log ((scN c k : ℝ) / (D.card : ℝ)) := by
            have h1 : (c.M k : ℝ) ^ 14 / 2 ≤ (scN c k : ℝ) / (D.card : ℝ) := by
              rw [show (scN c k : ℝ) = (c.M k : ℝ) ^ 16 by dsimp [scN]; push_cast; ring,
                div_le_div_iff₀ (by norm_num) hD_pos]
              have hD2d : (D.card : ℝ) ≤ 2 * (c.M k : ℝ) ^ 2 := by
                have := Nat.cast_le (α := ℝ).mpr hD_big.le
                dsimp [scd] at this; push_cast at this; exact this
              calc (c.M k : ℝ) ^ 14 * (D.card : ℝ) ≤ (c.M k : ℝ) ^ 14 * (2 * (c.M k : ℝ) ^ 2) :=
                    mul_le_mul_of_nonneg_left hD2d (pow_nonneg hMk.le 14)
                _ = (c.M k : ℝ) ^ 16 * 2 := by ring
            have h2 : (c.M k : ℝ) ^ (40 / 3 : ℝ) ≤ (c.M k : ℝ) ^ 14 / 2 := by
              have hle : (2 : ℝ) ≤ (c.M k : ℝ) ^ (2 / 3 : ℝ) := by
                have h3 := Real.rpow_le_rpow (by norm_num) (by linarith : (8 : ℝ) ≤ c.M k)
                  (by norm_num : (0 : ℝ) ≤ 2 / 3)
                have h8eq : (8 : ℝ) ^ (2 / 3 : ℝ) = 4 := by
                  rw [show (8 : ℝ) = 2 ^ 3 by norm_num, ← Real.rpow_natCast (2 : ℝ) 3,
                    ← Real.rpow_mul (by norm_num)]; norm_num
                linarith
              rw [le_div_iff₀ (by norm_num)]
              calc (c.M k : ℝ) ^ (40 / 3 : ℝ) * 2
                  ≤ (c.M k : ℝ) ^ (40 / 3 : ℝ) * (c.M k : ℝ) ^ (2 / 3 : ℝ) :=
                    mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hMk.le _)
                _ = (c.M k : ℝ) ^ 14 := by rw [← Real.rpow_add hMk]; norm_num
            have h3 := Real.log_le_log (Real.rpow_pos_of_pos hMk _) (h2.trans h1)
            rwa [Real.log_rpow hMk] at h3
          calc ((a.choose 3 : ℝ) / (c.M k : ℝ)) /
                ((D.card : ℝ) * Real.log ((scN c k : ℝ) / (D.card : ℝ)))
              = ((a.choose 3 : ℝ) / (D.card : ℝ)) /
                  ((c.M k : ℝ) * Real.log ((scN c k : ℝ) / (D.card : ℝ))) := by ring
            _ ≤ ((c.M k : ℝ) ^ 4 / 6) / ((c.M k : ℝ) * ((40 / 3 : ℝ) * Real.log (c.M k : ℝ))) :=
                div_le_div₀ (by positivity) hnum (by positivity)
                  (mul_le_mul_of_nonneg_left hlog_Dsmall hMk.le)
            _ = (c.M k : ℝ) ^ 3 / (80 * Real.log (c.M k : ℝ)) := by
                field_simp [hMk.ne', hlogM_pos.ne']; ring
      have hsum_bd :
          (c.M k : ℝ) ^ 3 / (80 * Real.log (c.M k : ℝ)) +
              (c.M k : ℝ) ^ 2 / (60 * Real.log (c.M k : ℝ)) ≤
            (c.M k : ℝ) ^ 3 / (76 * Real.log (c.M k : ℝ)) := by
        have hM2_le : (c.M k : ℝ) ^ 2 ≤ (c.M k : ℝ) ^ 3 / 1000 := by
          rw [le_div_iff₀ (by norm_num)]
          calc (c.M k : ℝ) ^ 2 * 1000 ≤ (c.M k : ℝ) ^ 2 * (c.M k : ℝ) :=
                mul_le_mul_of_nonneg_left hMr (sq_nonneg _)
            _ = (c.M k : ℝ) ^ 3 := by ring
        have h1 : (c.M k : ℝ) ^ 2 / (60 * Real.log (c.M k : ℝ)) ≤
            (c.M k : ℝ) ^ 3 / (60000 * Real.log (c.M k : ℝ)) :=
          (div_le_div_of_nonneg_right hM2_le (mul_nonneg (by norm_num) hlogM_pos.le)).trans_eq
            (by ring)
        have h3 := mul_le_mul_of_nonneg_right (by norm_num : (1 / 80 + 1 / 60000 : ℝ) ≤ 1 / 76)
          (div_nonneg (pow_nonneg hMk.le 3) hlogM_pos.le)
        linarith only [h1, h3,
          show (1 / 80 + 1 / 60000 : ℝ) * ((c.M k : ℝ) ^ 3 / Real.log (c.M k : ℝ)) =
            (c.M k : ℝ) ^ 3 / (80 * Real.log (c.M k : ℝ)) +
              (c.M k : ℝ) ^ 3 / (60000 * Real.log (c.M k : ℝ)) by ring,
          show (1 / 76 : ℝ) * ((c.M k : ℝ) ^ 3 / Real.log (c.M k : ℝ)) =
            (c.M k : ℝ) ^ 3 / (76 * Real.log (c.M k : ℝ)) by ring]
      have hE_bd :
          nullExpectedEdges (scP c k) D / ((D.card : ℝ) * Real.log ((scN c k : ℝ) / (D.card : ℝ))) ≤
            (c.M k : ℝ) ^ 3 / (76 * Real.log (c.M k : ℝ)) := by
        calc nullExpectedEdges (scP c k) D /
                ((D.card : ℝ) * Real.log ((scN c k : ℝ) / (D.card : ℝ)))
            ≤ (((D ∩ scD0 c k).card.choose 3 : ℝ) / (c.M k : ℝ) +
                (D.card.choose 3 : ℝ) / (c.M k : ℝ) ^ 10) /
                ((D.card : ℝ) * Real.log ((scN c k : ℝ) / (D.card : ℝ))) :=
              div_le_div_of_nonneg_right (sc_E_upper c k D) (mul_nonneg hD_pos.le hlog_D_pos.le)
          _ = (((D ∩ scD0 c k).card.choose 3 : ℝ) / (c.M k : ℝ)) /
                ((D.card : ℝ) * Real.log ((scN c k : ℝ) / (D.card : ℝ))) +
              ((D.card.choose 3 : ℝ) / (c.M k : ℝ) ^ 10) /
                ((D.card : ℝ) * Real.log ((scN c k : ℝ) / (D.card : ℝ))) := add_div _ _ _
          _ ≤ (c.M k : ℝ) ^ 3 / (80 * Real.log (c.M k : ℝ)) +
                (c.M k : ℝ) ^ 2 / (60 * Real.log (c.M k : ℝ)) := add_le_add hpart1 hpart2
          _ ≤ (c.M k : ℝ) ^ 3 / (76 * Real.log (c.M k : ℝ)) := hsum_bd
      have hrew :
          ((D.card.choose 3 : ℝ) / (D.card : ℝ)) *
            (edgeRate (scP c k) D * klRate (scRho c k S - 1) /
              Real.log ((scN c k : ℝ) / (D.card : ℝ))) =
            (nullExpectedEdges (scP c k) D /
              ((D.card : ℝ) * Real.log ((scN c k : ℝ) / (D.card : ℝ)))) *
              klRate (scRho c k S - 1) := by
        rw [← choose_mul_edgeRate_eq_nullExpectedEdges (scP c k) h3]; ring
      rw [hrew]
      have hkl_nn : 0 ≤ klRate (scRho c k S - 1) := by
        dsimp [scRho]; rw [add_sub_cancel_left]; exact klRate_nonneg (Real.sqrt_nonneg _)
      calc (nullExpectedEdges (scP c k) D /
              ((D.card : ℝ) * Real.log ((scN c k : ℝ) / (D.card : ℝ)))) *
            klRate (scRho c k S - 1)
          ≤ ((c.M k : ℝ) ^ 3 / (76 * Real.log (c.M k : ℝ))) *
              (40 * Real.log (c.M k : ℝ) / (c.M k : ℝ) ^ 3) :=
            mul_le_mul hE_bd hkl_le hkl_nn
              (div_nonneg (pow_nonneg hMk.le 3) (mul_nonneg (by norm_num) hlogM_pos.le))
        _ = 40 / 76 := by
            field_simp [(pow_pos hMk 3).ne', hlogM_pos.ne']
        _ ≤ 1 - 1 / 4 := by norm_num
    · push Not at h3
      rw [Nat.choose_eq_zero_of_lt h3, Nat.cast_zero, zero_div, zero_mul]; norm_num

private lemma sc_sig_cond (c : Scenario1CexpCtx) :
    ∀ η > (0 : ℝ), ∀ᶠ k in atTop, ∀ S : Finset (Fin (scN c k)), S.card = scn c k →
      0 < edgeRate (scP c k) S ∧
      (scn c k : ℝ) * Real.log ((scN c k : ℝ) / (scn c k : ℝ)) /
        (((scn c k).choose 3 : ℝ) * edgeRate (scP c k) S) ≤ η := by
  intro η hη
  have hM_tend : Tendsto (fun k ↦ 240 * Real.log (c.M k : ℝ) / (c.M k : ℝ) ^ 2) atTop (nhds 0) := by
    refine squeeze_zero (fun k ↦ by positivity) (fun k ↦ ?_)
      ((tendsto_const_nhds (x := (240 : ℝ))).div_atTop (tendsto_natCast_atTop_atTop.comp c.hM_top))
    have hMk := cexp_M_pos c k
    have hlog_le : Real.log (c.M k : ℝ) ≤ (c.M k : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos hMk]
    calc 240 * Real.log (c.M k : ℝ) / (c.M k : ℝ) ^ 2
        ≤ 240 * (c.M k : ℝ) / (c.M k : ℝ) ^ 2 := by gcongr
      _ = 240 / (c.M k : ℝ) := by field_simp [hMk.ne']
  filter_upwards [hM_tend.eventually (Iic_mem_nhds hη)] with k hk S hS
  have hMk := cexp_M_pos c k; have hμ_ge := (sc_edgeRate_S_bounds c k hS).1
  refine ⟨lt_of_lt_of_le (by positivity) hμ_ge, ?_⟩
  have hn10 : 10 ≤ S.card := by
    rw [hS]; dsimp [scn]; have := c.hM1000 k
    exact (by decide : 10 ≤ 1000).trans
      ((by omega : 1000 ≤ c.M k).trans (Nat.le_self_pow (by decide : 6 ≠ 0) (c.M k)))
  have hch_ge : (c.M k : ℝ) ^ 18 / 24 ≤ (S.card.choose 3 : ℝ) := by
    have h1 := cexp_choose_3_ge_cube_div_24 hn10
    have h2 : (S.card : ℝ) ^ 3 = (c.M k : ℝ) ^ 18 := by rw [hS]; dsimp [scn]; push_cast; ring
    rwa [h2] at h1
  have hden_ge : (c.M k : ℝ) ^ 8 / 24 ≤ ((scn c k).choose 3 : ℝ) * edgeRate (scP c k) S := by
    rw [← hS]
    calc (c.M k : ℝ) ^ 8 / 24 = ((c.M k : ℝ) ^ 18 / 24) * (1 / (c.M k : ℝ) ^ 10) := by
          field_simp [hMk.ne']
      _ ≤ (S.card.choose 3 : ℝ) * edgeRate (scP c k) S :=
          mul_le_mul hch_ge hμ_ge (by positivity) (Nat.cast_nonneg _)
  have hlog_Nn : Real.log ((scN c k : ℝ) / (scn c k : ℝ)) = 10 * Real.log (c.M k : ℝ) := by
    rw [show (scN c k : ℝ) / (scn c k : ℝ) = (c.M k : ℝ) ^ 10 by
      dsimp [scN, scn]; push_cast; field_simp [hMk.ne'], Real.log_pow]; norm_num
  rw [hlog_Nn]
  have hnum_eq : (scn c k : ℝ) * (10 * Real.log (c.M k : ℝ)) =
      10 * (c.M k : ℝ) ^ 6 * Real.log (c.M k : ℝ) := by dsimp [scn]; push_cast; ring
  calc (scn c k : ℝ) * (10 * Real.log (c.M k : ℝ)) /
          (((scn c k).choose 3 : ℝ) * edgeRate (scP c k) S)
      ≤ (10 * (c.M k : ℝ) ^ 6 * Real.log (c.M k : ℝ)) / ((c.M k : ℝ) ^ 8 / 24) := by
        rw [hnum_eq]; exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
    _ = 240 * Real.log (c.M k : ℝ) / (c.M k : ℝ) ^ 2 := by field_simp [hMk.ne']; ring
    _ ≤ η := hk

private lemma sc_global_het (c : Scenario1CexpCtx) :
    ∀ᶠ k in atTop, ∀ S : Finset (Fin (scN c k)), S.card = scn c k → ∀ D ⊆ S,
      (D.card : ℝ) < (scn c k : ℝ) / ((scN c k : ℝ) / (scn c k : ℝ)) ^ (1 / ((k : ℝ) + 20)) →
      ((D.card.choose 3 : ℝ) * (scN c k : ℝ)) / (((scN c k).choose 3 : ℝ) * (D.card : ℝ)) *
        (edgeRate (scP c k) D / edgeRate (scP c k) S) ≤ (1 / 8 : ℝ) := by
  refine Eventually.of_forall fun k S hS D hDS _ ↦ ?_
  by_cases hD3 : 3 ≤ D.card
  · have hMk := cexp_M_pos c k; have hMr := cexp_M_rge c k
    have hD_le_n : D.card ≤ scn c k := hS ▸ Finset.card_le_card hDS
    have hD_pos : (0 : ℝ) < (D.card : ℝ) := Nat.cast_pos.mpr (by omega)
    have hN10 : 10 ≤ scN c k := by
      dsimp [scN]; have := c.hM1000 k
      exact (by decide : 10 ≤ 1000).trans
        ((by omega : 1000 ≤ c.M k).trans (Nat.le_self_pow (by decide : 16 ≠ 0) (c.M k)))
    have hN_ch : (c.M k : ℝ) ^ 48 / 24 ≤ ((scN c k).choose 3 : ℝ) := by
      have h1 := cexp_choose_3_ge_cube_div_24 hN10
      have h2 : (scN c k : ℝ) ^ 3 = (c.M k : ℝ) ^ 48 := by dsimp [scN]; push_cast; ring
      rwa [h2] at h1
    have hD_ch : (D.card.choose 3 : ℝ) / (D.card : ℝ) ≤ (c.M k : ℝ) ^ 12 := by
      have h1 := cexp_choose_3_div_card_le_sq D.card
      have h2 : (D.card : ℝ) ≤ (c.M k : ℝ) ^ 6 := by
        have := Nat.cast_le (α := ℝ).mpr hD_le_n
        dsimp [scn] at this; push_cast at this; exact this
      exact h1.trans ((pow_le_pow_left₀ hD_pos.le h2 2).trans_eq (by ring))
    have hN_fac : (scN c k : ℝ) / ((scN c k).choose 3 : ℝ) ≤ 24 / (c.M k : ℝ) ^ 32 := by
      calc (scN c k : ℝ) / ((scN c k).choose 3 : ℝ)
          ≤ (c.M k : ℝ) ^ 16 / ((c.M k : ℝ) ^ 48 / 24) := by
            rw [show (scN c k : ℝ) = (c.M k : ℝ) ^ 16 by dsimp [scN]; push_cast; ring]
            exact div_le_div_of_nonneg_left (by positivity) (by positivity) hN_ch
        _ = 24 / (c.M k : ℝ) ^ 32 := by field_simp [hMk.ne']
    have hrat_ed : edgeRate (scP c k) D / edgeRate (scP c k) S ≤ (c.M k : ℝ) ^ 9 := by
      calc edgeRate (scP c k) D / edgeRate (scP c k) S
          ≤ (1 / (c.M k : ℝ)) / (1 / (c.M k : ℝ) ^ 10) :=
            div_le_div₀ (by positivity) (sc_edgeRate_le_hi c k D) (by positivity)
              (sc_edgeRate_S_bounds c k hS).1
        _ = (c.M k : ℝ) ^ 9 := by field_simp [hMk.ne']
    have hrew :
        ((D.card.choose 3 : ℝ) * (scN c k : ℝ)) / (((scN c k).choose 3 : ℝ) * (D.card : ℝ)) =
        ((D.card.choose 3 : ℝ) / (D.card : ℝ)) *
          ((scN c k : ℝ) / ((scN c k).choose 3 : ℝ)) := by ring
    rw [hrew]
    calc ((D.card.choose 3 : ℝ) / (D.card : ℝ)) * ((scN c k : ℝ) / ((scN c k).choose 3 : ℝ)) *
          (edgeRate (scP c k) D / edgeRate (scP c k) S)
        ≤ ((c.M k : ℝ) ^ 12 * (24 / (c.M k : ℝ) ^ 32)) * (c.M k : ℝ) ^ 9 :=
          mul_le_mul (mul_le_mul hD_ch hN_fac (by positivity) (by positivity)) hrat_ed
            (div_nonneg (edgeRate_nonneg _ _) (edgeRate_nonneg _ _)) (by positivity)
      _ = 24 / (c.M k : ℝ) ^ 11 := by field_simp [hMk.ne']
      _ ≤ 1 / 8 := by
          rw [div_le_iff₀ (pow_pos hMk 11)]
          have hM11 : (1000 : ℝ) ≤ (c.M k : ℝ) ^ 11 :=
            hMr.trans (le_self_pow₀ (by linarith) (by decide : 11 ≠ 0))
          linarith
  · push Not at hD3
    rw [Nat.choose_eq_zero_of_lt hD3, Nat.cast_zero, zero_mul, zero_div, zero_mul]; norm_num

private lemma sc_edgeRate_D0 (c : Scenario1CexpCtx) (k : ℕ) :
    edgeRate (scP c k) (scD0 c k) = 1 / (c.M k : ℝ) := by
  classical
  have hD3 : 3 ≤ (scD0 c k).card := by
    rw [scD0_card]; dsimp [scd]; have := c.hM1000 k; nlinarith
  have hch : ((scD0 c k).card.choose 3 : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos hD3)).ne'
  rw [edgeRate_def, nullExpectedEdges_def]
  have hsum : (∑ e ∈ subHyperedges 3 (scD0 c k), (scP c k e : ℝ)) =
      ∑ _e ∈ subHyperedges 3 (scD0 c k), (1 / (c.M k : ℝ)) := by
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have hesub : (e : Finset (Fin (scN c k))) ⊆ scD0 c k := mem_subHyperedges_iff.mp he
    dsimp only [scP]; simp [hesub, scHi]
  rw [hsum, Finset.sum_const, card_subHyperedges, nsmul_eq_mul, mul_div_cancel_left₀ _ hch]

private lemma sc_sparse_cond (c : Scenario1CexpCtx) :
    SparsityCondition (scP c) (scn c) (scRho c) := by
  rw [sparsityCondition_iff]
  intro η hη
  have hlogM_div : Tendsto (fun k ↦ 4 * (1 / (c.M k : ℝ))) atTop (nhds 0) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.comp c.hM_top)).const_mul (4 : ℝ)
  have hrho_le2 : ∀ᶠ k in atTop, ∀ S : Finset (Fin (scN c k)), (scRho c k S) ^ 2 ≤ 4 := by
    have hM_tend :
        Tendsto (fun k ↦ 40 * Real.log (c.M k : ℝ) / (c.M k : ℝ) ^ 3) atTop (nhds 0) := by
      refine squeeze_zero (fun k ↦ by positivity) (fun k ↦ ?_)
        ((tendsto_const_nhds (x := (40 : ℝ))).div_atTop
          ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
            (tendsto_natCast_atTop_atTop.comp c.hM_top)))
      have hMk := cexp_M_pos c k
      have hlog_le : Real.log (c.M k : ℝ) ≤ (c.M k : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos hMk]
      calc 40 * Real.log (c.M k : ℝ) / (c.M k : ℝ) ^ 3
          ≤ 40 * (c.M k : ℝ) / (c.M k : ℝ) ^ 3 := by gcongr
        _ = 40 / (c.M k : ℝ) ^ 2 := by field_simp [hMk.ne']
    filter_upwards [hM_tend.eventually (Iic_mem_nhds zero_lt_one)] with k hk S
    have hsq : Real.sqrt (40 * Real.log (c.M k : ℝ) / (c.M k : ℝ) ^ 3) ≤ 1 :=
      Real.sqrt_le_one.mpr hk
    have hρ2 : scRho c k S ≤ 2 := by dsimp [scRho]; linarith
    exact (pow_le_pow_left₀ (by dsimp [scRho]; positivity) hρ2 2).trans (by norm_num)
  filter_upwards [hrho_le2, hlogM_div.eventually (Iic_mem_nhds hη)] with k hρ2k hk S _ e _
  exact (mul_le_mul (hρ2k S) (scP_bds c k e).2 (unitInterval.nonneg _) (by norm_num)).trans hk

private lemma sc_local_violation (c : Scenario1CexpCtx) :
    ∀ᶠ k in atTop, (scS0 c k).card = scn c k ∧
      scD0 c k ∈ denseSignalSubsets (scP c k) (scn c k) (1 / 4) (scRho c k) (scS0 c k) ∧
      (scD0 c k).card < (scn c k : ℝ) / ((scN c k : ℝ) / (scn c k : ℝ)) ^ (1 / ((k : ℝ) + 20)) ∧
      (1 / 8 : ℝ) < ((scD0 c k).card.choose 3 : ℝ) * ((scS0 c k).card : ℝ) /
            (((scS0 c k).card.choose 3 : ℝ) * ((scD0 c k).card : ℝ)) *
            (edgeRate (scP c k) (scD0 c k) / edgeRate (scP c k) (scS0 c k)) := by
  filter_upwards [eventually_ge_atTop 100] with k hk100
  have hMk := cexp_M_pos c k; have hMr := cexp_M_rge c k
  refine ⟨scS0_card c k, ?_, ?_, ?_⟩
  · rw [mem_denseSignalSubsets_iff]
    refine ⟨scD0_sub_scS0 c k, ?_⟩
    have hD3 : 3 ≤ (scD0 c k).card := by rw [scD0_card]; dsimp [scd]; have := c.hM1000 k; nlinarith
    have hch_exact : (99 : ℝ) / 100 * ((c.M k : ℝ) ^ 6 / 6) ≤ ((scD0 c k).card.choose 3 : ℝ) := by
      have hdf := Nat.descFactorial_eq_factorial_mul_choose (scd c k) 3
      have hfact : (3 : ℕ).factorial = 6 := by decide
      rw [hfact] at hdf
      simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, mul_one] at hdf
      have hd_ge : 10 ^ 6 ≤ scd c k := by dsimp [scd]; have := c.hM1000 k; nlinarith
      have hcast : 6 * ((scd c k).choose 3 : ℝ) =
          ((scd c k : ℝ) - 2) * (((scd c k : ℝ) - 1) * (scd c k : ℝ)) := by
        have h1 : (6 * (scd c k).choose 3 : ℕ) = (scd c k - 2) * ((scd c k - 1) * scd c k) :=
          hdf.symm
        have h2 := congrArg (Nat.cast (R := ℝ)) h1
        push_cast [Nat.cast_sub (by omega : 2 ≤ scd c k),
          Nat.cast_sub (by omega : 1 ≤ scd c k)] at h2
        exact h2
      have hdr : (10 ^ 6 : ℝ) ≤ (scd c k : ℝ) := by exact_mod_cast hd_ge
      have h1 : 99 / 100 * (scd c k : ℝ) ^ 3 ≤
          ((scd c k : ℝ) - 2) * (((scd c k : ℝ) - 1) * (scd c k : ℝ)) := by
        nlinarith [sq_nonneg (scd c k : ℝ)]
      rw [scD0_card]
      have h2 : (scd c k : ℝ) ^ 3 = (c.M k : ℝ) ^ 6 := by dsimp [scd]; push_cast; ring
      linarith only [hcast, h1, h2]
    have hED0 :
        nullExpectedEdges (scP c k) (scD0 c k) = ((scD0 c k).card.choose 3 : ℝ) / (c.M k : ℝ) := by
      have := choose_mul_edgeRate_eq_nullExpectedEdges (scP c k) hD3
      rw [sc_edgeRate_D0 c k] at this; rw [← this]; ring
    have hRHS_ge : 66 * (c.M k : ℝ) ^ 2 * Real.log (c.M k : ℝ) / 10 ≤
        (scRho c k (scS0 c k) - 1) ^ 2 * nullExpectedEdges (scP c k) (scD0 c k) := by
      rw [hED0]; dsimp [scRho]; rw [add_sub_cancel_left]
      have hnn : 0 ≤ 40 * Real.log (c.M k : ℝ) / (c.M k : ℝ) ^ 3 := by positivity
      rw [Real.sq_sqrt hnn]
      have h1 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hch_exact hMk.le) hnn
      have hid : (40 * Real.log (c.M k : ℝ) / (c.M k : ℝ) ^ 3) *
          ((99 : ℝ) / 100 * ((c.M k : ℝ) ^ 6 / 6) / (c.M k : ℝ)) =
          66 * (c.M k : ℝ) ^ 2 * Real.log (c.M k : ℝ) / 10 := by
        field_simp [hMk.ne']; ring
      linarith only [h1, hid]
    have hLHS_le :
        (1 - (1 / 4 : ℝ) / 2) * ((scD0 c k).card : ℝ) *
          (Real.log ((scN c k : ℝ) * ((scD0 c k).card : ℝ) / ((scn c k : ℝ) ^ 2)) -
            Real.log (Real.log ((scN c k : ℝ) / (scn c k : ℝ)))) ≤
          63 * (c.M k : ℝ) ^ 2 * Real.log (c.M k : ℝ) / 10 := by
      have hlog1 : Real.log ((scN c k : ℝ) * ((scD0 c k).card : ℝ) / ((scn c k : ℝ) ^ 2)) =
          6 * Real.log (c.M k : ℝ) := by
        have hpow :
            (scN c k : ℝ) * ((scD0 c k).card : ℝ) / ((scn c k : ℝ) ^ 2) = (c.M k : ℝ) ^ 6 := by
          rw [scD0_card]; dsimp [scN, scd, scn]; push_cast; field_simp [hMk.ne']
        rw [hpow, Real.log_pow]; norm_num
      have hlog2 : 0 ≤ Real.log (Real.log ((scN c k : ℝ) / (scn c k : ℝ))) := by
        apply Real.log_nonneg
        have hpow : (scN c k : ℝ) / (scn c k : ℝ) = (c.M k : ℝ) ^ 10 := by
          dsimp [scN, scn]; push_cast; field_simp [hMk.ne']
        rw [hpow, Real.log_pow]; push_cast
        linarith [cexp_log_M_ge6 (c.hM1000 k)]
      rw [hlog1, scD0_card, show (scd c k : ℝ) = (c.M k : ℝ) ^ 2 by dsimp [scd]; push_cast; ring]
      have hsub : 6 * Real.log (c.M k : ℝ) - Real.log (Real.log ((scN c k : ℝ) / (scn c k : ℝ))) ≤
          6 * Real.log (c.M k : ℝ) := by linarith only [hlog2]
      have hmul := mul_le_mul_of_nonneg_left hsub
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 - (1 / 4 : ℝ) / 2) (pow_nonneg hMk.le 2))
      have hlogM_nn : 0 ≤ (c.M k : ℝ) ^ 2 * Real.log (c.M k : ℝ) :=
        mul_nonneg (pow_nonneg hMk.le 2) (by linarith [cexp_log_M_ge6 (c.hM1000 k)])
      linarith only [hmul, hlogM_nn]
    have hstrict : (63 : ℝ) * (c.M k : ℝ) ^ 2 * Real.log (c.M k : ℝ) / 10 <
        66 * (c.M k : ℝ) ^ 2 * Real.log (c.M k : ℝ) / 10 := by
      have hpos : 0 < (c.M k : ℝ) ^ 2 * Real.log (c.M k : ℝ) :=
        mul_pos (pow_pos hMk 2) (by linarith [cexp_log_M_ge6 (c.hM1000 k)])
      linarith only [hpos]
    exact (hLHS_le.trans_lt hstrict).trans_le hRHS_ge
  · rw [scD0_card]
    have h1 : ((scN c k : ℝ) / (scn c k : ℝ)) ^ (1 / ((k : ℝ) + 20)) < (c.M k : ℝ) ^ 4 := by
      have hNn_eq : (scN c k : ℝ) / (scn c k : ℝ) = (c.M k : ℝ) ^ 10 := by
        dsimp [scN, scn]; push_cast; field_simp [hMk.ne']
      rw [hNn_eq, ← Real.rpow_natCast (c.M k : ℝ) 10, ← Real.rpow_mul hMk.le,
        ← Real.rpow_natCast (c.M k : ℝ) 4]
      refine Real.rpow_lt_rpow_of_exponent_lt (by linarith) ?_
      have hk20 : (120 : ℝ) ≤ (k : ℝ) + 20 := by exact_mod_cast (by omega : 120 ≤ k + 20)
      rw [Nat.cast_ofNat, Nat.cast_ofNat, mul_one_div, div_lt_iff₀ (by positivity)]
      linarith
    have hN_pos : (0 : ℝ) < (scN c k : ℝ) := by dsimp [scN]; rw [Nat.cast_pow]; exact pow_pos hMk 16
    have hn_pos : (0 : ℝ) < (scn c k : ℝ) := by dsimp [scn]; rw [Nat.cast_pow]; exact pow_pos hMk 6
    rw [lt_div_iff₀ (Real.rpow_pos_of_pos (div_pos hN_pos hn_pos) _)]
    have h2 : (scd c k : ℝ) * ((scN c k : ℝ) / (scn c k : ℝ)) ^ (1 / ((k : ℝ) + 20)) <
        (c.M k : ℝ) ^ 2 * (c.M k : ℝ) ^ 4 := by
      rw [show (scd c k : ℝ) = (c.M k : ℝ) ^ 2 by dsimp [scd]; push_cast; ring]
      exact mul_lt_mul_of_pos_left h1 (pow_pos hMk 2)
    exact h2.trans_eq (by dsimp [scn]; push_cast; ring)
  · have hD10 : 10 ≤ (scD0 c k).card := by
      rw [scD0_card]; dsimp [scd]; have := c.hM1000 k; nlinarith
    have hD_ch : (c.M k : ℝ) ^ 6 / 24 ≤ ((scD0 c k).card.choose 3 : ℝ) := by
      have h1 := cexp_choose_3_ge_cube_div_24 hD10
      have h2 : ((scD0 c k).card : ℝ) ^ 3 = (c.M k : ℝ) ^ 6 := by
        rw [scD0_card]; dsimp [scd]; push_cast; ring
      linarith only [h1, h2]
    have hS_ch : ((scS0 c k).card.choose 3 : ℝ) ≤ (c.M k : ℝ) ^ 18 / 6 := by
      have h1 := cexp_choose_3_le_cube_div_6 (scS0 c k).card
      have h2 : ((scS0 c k).card : ℝ) ^ 3 = (c.M k : ℝ) ^ 18 := by
        rw [scS0_card]; dsimp [scn]; push_cast; ring
      linarith only [h1, h2]
    have hμS := (sc_edgeRate_S_bounds c k (scS0_card c k)).2
    have hμS_pos : 0 < edgeRate (scP c k) (scS0 c k) :=
      lt_of_lt_of_le (by positivity)
        (sc_edgeRate_ge_lo c k (by rw [scS0_card]; exact (sc_n_lt_N c k).1))
    have hgeo :
        (c.M k : ℝ) / 192 ≤
          ((scD0 c k).card.choose 3 : ℝ) * ((scS0 c k).card : ℝ) /
            (((scS0 c k).card.choose 3 : ℝ) * ((scD0 c k).card : ℝ)) *
            (edgeRate (scP c k) (scD0 c k) / edgeRate (scP c k) (scS0 c k)) := by
      have hfac1 : (1 / 4 : ℝ) * (1 / (c.M k : ℝ) ^ 8) ≤
          ((scD0 c k).card.choose 3 : ℝ) * ((scS0 c k).card : ℝ) /
            (((scS0 c k).card.choose 3 : ℝ) * ((scD0 c k).card : ℝ)) := by
        have hS3 : 3 ≤ (scS0 c k).card := by rw [scS0_card]; exact (sc_n_lt_N c k).1
        rw [scS0_card] at hS_ch hS3
        rw [scD0_card] at hD_ch
        rw [scS0_card, scD0_card,
          show (scn c k : ℝ) = (c.M k : ℝ) ^ 6 by dsimp [scn]; push_cast; ring,
          show (scd c k : ℝ) = (c.M k : ℝ) ^ 2 by dsimp [scd]; push_cast; ring]
        have hnum_le : (c.M k : ℝ) ^ 6 / 24 * (c.M k : ℝ) ^ 6 ≤
            ((scd c k).choose 3 : ℝ) * (c.M k : ℝ) ^ 6 :=
          mul_le_mul_of_nonneg_right hD_ch (by positivity)
        have hden_le : ((scn c k).choose 3 : ℝ) * (c.M k : ℝ) ^ 2 ≤
            (c.M k : ℝ) ^ 18 / 6 * (c.M k : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hS_ch (by positivity)
        have hdiv_eq : (1 / 4 : ℝ) * (1 / (c.M k : ℝ) ^ 8) =
            ((c.M k : ℝ) ^ 6 / 24 * (c.M k : ℝ) ^ 6) /
              ((c.M k : ℝ) ^ 18 / 6 * (c.M k : ℝ) ^ 2) := by
          field_simp [hMk.ne']; ring
        rw [hdiv_eq]
        exact div_le_div₀ (by positivity) hnum_le
          (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hS3)) (by positivity))
          hden_le
      have hfac2 : (c.M k : ℝ) ^ 9 / 48 ≤
          edgeRate (scP c k) (scD0 c k) / edgeRate (scP c k) (scS0 c k) := by
        rw [sc_edgeRate_D0 c k]
        have heq : (c.M k : ℝ) ^ 9 / 48 = (1 / (c.M k : ℝ)) / (48 / (c.M k : ℝ) ^ 10) := by
          field_simp [hMk.ne']
        rw [heq]
        exact div_le_div_of_nonneg_left (by positivity) hμS_pos hμS
      have hprod := mul_le_mul hfac1 hfac2 (by positivity) (by positivity)
      have hleft : (1 / 4 : ℝ) * (1 / (c.M k : ℝ) ^ 8) * ((c.M k : ℝ) ^ 9 / 48) =
          (c.M k : ℝ) / 192 := by field_simp [hMk.ne']; ring
      linarith only [hprod, hleft]
    exact (by linarith [hMr] : (1 / 8 : ℝ) < (c.M k : ℝ) / 192).trans_le hgeo

/-- **Asymptotic counterexample refuting the literal global $N^{(m)} / N$ normalization in
Scenario 1 Eq. (5) (`main.tex:228`)**:
there exist a 3-uniform asymptotic model sequence `(N, n, p, ρ, δ, γ)` (`m = 3`, `δ = 1 / 8`,
`γ k = 1 / (k + 20)`, `M k = k + 1000`, `N k = (M k)^16`, `n k = (M k)^6`, with `S₀ k` of size
`n k` and `D₀ k ⊆ S₀ k` of size `(M k)^2`) satisfying:
1. All standing assumptions: `0 < p < 1`, `1 < ρ`, `SparsityCondition`,
   `IndistinguishabilityCondition (1 / 4)`, `n ≤ N^{1/2 - δ}`, Eq. (6), AND the printed
   global heterogeneity bound Eq. (5) (`(|D|^{(3)} N / (N^{(3)} |D|)) (μ_D / μ_S) ≤ δ`);
2. Yet at every large `k` (hence violating `Scenario1` & Lemma 4.3, `main.tex:556–575`),
   `D₀ k ∈ denseSignalSubsets` with `(D₀ k).card < n k / (N k / n k)^(γ k)` and the local
   heterogeneity ratio `(|D₀|^{(3)} |S₀| / (|S₀|^{(3)} |D₀|)) (μ_{D₀} / μ_{S₀})` strictly
   exceeds `δ`. -/
theorem scenario1_global_vs_local_heterogeneity_counterexample :
    ∃ (N n : ℕ → ℕ) (p : ∀ k, Hyperedge 3 (N k) → unitInterval)
      (ρ : ∀ k, Finset (Fin (N k)) → ℝ) (δ : ℝ) (γ : ℕ → ℝ)
      (S₀ D₀ : ∀ k, Finset (Fin (N k))),
      δ ∈ Ioo (0 : ℝ) (1 / 2) ∧ (∀ k, 0 < γ k) ∧ Tendsto γ atTop (nhds 0) ∧
      Tendsto n atTop atTop ∧ Tendsto N atTop atTop ∧
      (∀ k, 3 ≤ n k ∧ n k < N k ∧ (n k : ℝ) ≤ (N k : ℝ) ^ (1 / 2 - δ)) ∧
      (∀ k e, 0 < (p k e : ℝ) ∧ (p k e : ℝ) < 1) ∧ (∀ k S, 1 < ρ k S) ∧
      SparsityCondition p n ρ ∧ IndistinguishabilityCondition p n ρ (1 / 4) ∧
      (∀ η > (0 : ℝ), ∀ᶠ k in atTop, ∀ S : Finset (Fin (N k)), S.card = n k →
        0 < edgeRate (p k) S ∧
        (n k : ℝ) * Real.log ((N k : ℝ) / (n k : ℝ)) /
          (((n k).choose 3 : ℝ) * edgeRate (p k) S) ≤ η) ∧
      (∀ᶠ k in atTop, ∀ S : Finset (Fin (N k)), S.card = n k → ∀ D ⊆ S,
        (D.card : ℝ) < (n k : ℝ) / ((N k : ℝ) / (n k : ℝ)) ^ (γ k) →
        ((D.card.choose 3 : ℝ) * (N k : ℝ)) / (((N k).choose 3 : ℝ) * (D.card : ℝ)) *
          (edgeRate (p k) D / edgeRate (p k) S) ≤ δ) ∧
      (∀ᶠ k in atTop, (S₀ k).card = n k ∧
        D₀ k ∈ denseSignalSubsets (p k) (n k) (1 / 4) (ρ k) (S₀ k) ∧
        (D₀ k).card < (n k : ℝ) / ((N k : ℝ) / (n k : ℝ)) ^ (γ k) ∧
        δ < ((D₀ k).card.choose 3 : ℝ) * ((S₀ k).card : ℝ) /
              (((S₀ k).card.choose 3 : ℝ) * ((D₀ k).card : ℝ)) *
              (edgeRate (p k) (D₀ k) / edgeRate (p k) (S₀ k))) := by
  let c : Scenario1CexpCtx := ⟨fun k ↦ k + 1000, fun k ↦ by omega, tendsto_add_atTop_nat 1000⟩
  let δ : ℝ := 1 / 8
  let γ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 20)
  have hn_top : Tendsto (scn c) atTop atTop :=
    (tendsto_pow_atTop (by decide : 6 ≠ 0)).comp c.hM_top
  have hN_top : Tendsto (scN c) atTop atTop :=
    (tendsto_pow_atTop (by decide : 16 ≠ 0)).comp c.hM_top
  have hγ_tend : Tendsto γ atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ 20 tendsto_natCast_atTop_atTop)
  have hScale_pow : ∀ k, (scn c k : ℝ) ≤ (scN c k : ℝ) ^ (1 / 2 - δ) := fun k ↦ by
    have h1 : (scN c k : ℝ) ^ (1 / 2 - δ) = (c.M k : ℝ) ^ 6 := by
      rw [show (scN c k : ℝ) = (c.M k : ℝ) ^ 16 by dsimp [scN]; push_cast; ring,
        ← Real.rpow_natCast (c.M k : ℝ) 16, ← Real.rpow_mul (cexp_M_pos c k).le]
      norm_num [δ]
    rw [h1]; dsimp [scn]; push_cast; rfl
  refine ⟨scN c, scn c, scP c, scRho c, δ, γ, scS0 c, scD0 c,
    ⟨by norm_num [δ], by norm_num [δ]⟩, fun k ↦ by dsimp [γ]; positivity, hγ_tend, hn_top, hN_top,
    fun k ↦ ⟨(sc_n_lt_N c k).1, (sc_n_lt_N c k).2, hScale_pow k⟩,
    fun k e ↦ ⟨lt_of_lt_of_le (by positivity) (scP_bds c k e).1,
      (scP_bds c k e).2.trans_lt (by rw [div_lt_one (cexp_M_pos c k)]; linarith [cexp_M_rge c k])⟩,
    fun k _ ↦ by
      dsimp [scRho]
      have hMk := cexp_M_pos c k
      have hlp : 0 < Real.log (c.M k : ℝ) := by linarith [cexp_log_M_ge6 (c.hM1000 k)]
      have hq : 0 < 40 * Real.log (c.M k : ℝ) / (c.M k : ℝ) ^ 3 := by positivity
      linarith [Real.sqrt_pos.mpr hq],
    sc_sparse_cond c, sc_ind_cond c, sc_sig_cond c, sc_global_het c, sc_local_violation c⟩

end Scenario1AsymptoticCounterexample

end Papers.arxiv_2104_04047
