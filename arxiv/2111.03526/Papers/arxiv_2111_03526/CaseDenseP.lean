module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juanjo Rué, Maximilian Wötzel, "Normal
   limiting distributions for systems of linear equations in random sets", arXiv:2111.03526,
   https://arxiv.org/abs/2111.03526, DOI: https://doi.org/10.1016/j.laa.2022.05.003. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_03526.MilkyWayCount

/-!
# Case 2: Asymptotic Normality for Limit Probability `a = 1`

Formalizes Case 2 (`a = 1`, `n(1 - p_n) → ∞`, `\label{proof: casea=1}`) of Section 3
(`\label{sec:mainProofIf}`) of `solutions-systems-draft_06.tex`,
together with the four-edge 3-AP path counterexample to the paper's `S''''` single-solution
deletion subclaim (Case 2 item (c), lines 675 & 686):

* `tendstoInDistribution_stdRV_typeSolCount_of_tendsto_one`: Case 2 Gaussian convergence along
  subsequences `p (ψ k) → 1` under `n (1 - p n) → ∞`, via `milkyWayFinset ⊆ pairedTupleFinset`,
  the `O((1 - p)^2 n^{4d+1})` overlap bound, and complement-product bounds
  (`exists_card_coverTupleFinset_sdiff_milkyWayFinset_le` at `s = t`).
* `erratum_case2_four_path_counterexample`: explicit 4-edge 3-AP path in `[18181]` lying in
  `coverTupleFinset threeAPMatrix {⊥} 0 18181 4 2 \ milkyWayFinset ... 4 2` that escapes `S''`
  and `S'''`, yet removing an interior solution disconnects the tuple while removing an endpoint
  (`i = 0, 3`) leaves a 3-tuple of `tupleCoverNum = 2 ≠ 1` (refuting lines 675 & 686).
* `threeAPMatrix_tendstoInDistribution_stdRV_of_tendsto_one`: joint non-vacuity witness on
  `threeAPMatrix = [[1, -2, 1]]` with `p n = 1 - (n + 1)^(-1/2)`.
-/

public section

namespace Papers.arxiv_2111_03526

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Finset Nat ProbabilityTheory Topology

/-! ### 1. Restriction to nonempty contracted proper solution sets -/

private noncomputable def filterNonemptyPartSet {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℤ)
    (Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))) (b : Fin r → ℤ) :
    Finset (Finpartition (Finset.univ : Finset (Fin m))) :=
  @Finset.filter _ (fun P ↦ (properSolSet (contractedMatrix A P) b).Nonempty)
    (Classical.decPred _) Pset

private lemma mem_filterNonemptyPartSet {r m : ℕ} {A : Matrix (Fin r) (Fin m) ℤ}
    {Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))} {b : Fin r → ℤ}
    {P : Finpartition (Finset.univ : Finset (Fin m))} :
    P ∈ filterNonemptyPartSet A Pset b ↔
      P ∈ Pset ∧ (properSolSet (contractedMatrix A P) b).Nonempty := by
  dsimp only [filterNonemptyPartSet]
  rw [@Finset.mem_filter _ _ (Classical.decPred _)]

private lemma typeSolFinset_filterNonemptyPartSet {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℤ)
    (Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))) (b : Fin r → ℤ) (n : ℕ) :
    typeSolFinset A Pset b n = typeSolFinset A (filterNonemptyPartSet A Pset b) b n := by
  ext x
  simp only [mem_typeSolFinset, mem_filterNonemptyPartSet]
  refine ⟨fun ⟨hx0, hxP, hxI⟩ ↦ ⟨hx0, ⟨hxP, ?_⟩, hxI⟩, fun ⟨hx0, hxP, hxI⟩ ↦ ⟨hx0, hxP.1, hxI⟩⟩
  rw [← nonempty_typeSolSet_singleton_iff_nonempty_properSolSet_contractedMatrix]
  exact ⟨x, mem_typeSolSet.mpr ⟨hx0, Finset.mem_singleton.mpr rfl⟩⟩

private lemma typeSolCount_filterNonemptyPartSet {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℤ)
    (Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))) (b : Fin r → ℤ) (n : ℕ) :
    typeSolCount A Pset b n = typeSolCount A (filterNonemptyPartSet A Pset b) b n := by
  ext S
  rw [typeSolCount_def, typeSolCount_def, typeSolFinset_filterNonemptyPartSet]

private lemma bot_mem_filterNonemptyPartSet {r m : ℕ} {A : Matrix (Fin r) (Fin m) ℤ}
    {Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))} {b : Fin r → ℤ}
    (hA : IsPositive A) (hb : (solSet A b).Nonempty)
    (hbot : (⊥ : Finpartition (Finset.univ : Finset (Fin m))) ∈ Pset) :
    (⊥ : Finpartition (Finset.univ : Finset (Fin m))) ∈ filterNonemptyPartSet A Pset b := by
  refine mem_filterNonemptyPartSet.mpr ⟨hbot, ?_⟩
  rw [← nonempty_typeSolSet_singleton_iff_nonempty_properSolSet_contractedMatrix,
    typeSolSet_singleton_bot]
  obtain ⟨c, hc0, N₀, hN₀⟩ := exists_pos_mul_pow_le_card_properSolFinset hA hb
  let n : ℕ := max N₀ 1
  have hpos_real : (0 : ℝ) < (#(properSolFinset A b n) : ℝ) :=
    (mul_pos hc0 (pow_pos (Nat.cast_pos.mpr (le_max_right N₀ 1)) _)).trans_le
      (hN₀ n (le_max_left N₀ 1))
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by exact_mod_cast hpos_real)
  exact ⟨x, mem_properSolSet.mpr ⟨(mem_properSolFinset.mp hx).1, (mem_properSolFinset.mp hx).2.1⟩⟩

/-! ### 2. Structural inclusions and Case 2 variance lower bound -/

private lemma milkyWayFinset_two_mul_subset_pairedTupleFinset {r m : ℕ}
    (A : Matrix (Fin r) (Fin m) ℤ)
    (Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))) (b : Fin r → ℤ) (n t : ℕ) :
    milkyWayFinset A Pset b n (2 * t) t ⊆ pairedTupleFinset A Pset b n (2 * t) := by
  intro χ hχ
  obtain ⟨hgood, hmw⟩ := mem_milkyWayFinset.mp hχ
  obtain ⟨C, v, hC_card, hC_ge2, hv_mem, _, hdisj⟩ := isMilkyWay_iff.mp hmw
  have hB_eq2 : ∀ B ∈ C.parts, #B = 2 := fun B hB ↦ by
    have htot : ∑ B' ∈ C.parts, #B' = 2 * t := by
      simpa [Finset.card_univ, Fintype.card_fin] using C.sum_card_parts
    have hrest : 2 * (t - 1) ≤ ∑ B' ∈ C.parts.erase B, #B' := by
      calc 2 * (t - 1) = #(C.parts.erase B) * 2 := by
            rw [Finset.card_erase_of_mem hB, hC_card]; ring
        _ = ∑ _B' ∈ C.parts.erase B, 2 := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ B' ∈ C.parts.erase B, #B' :=
            Finset.sum_le_sum fun B' hB' ↦ hC_ge2 B' (Finset.mem_erase.mp hB').2
    have ht1 : 1 ≤ t := hC_card ▸ Finset.card_pos.mpr ⟨B, hB⟩
    have hadd := Finset.add_sum_erase C.parts (fun B' ↦ #B') hB
    have hge := hC_ge2 B hB
    omega
  rw [mem_pairedTupleFinset]
  refine ⟨(mem_goodTupleFinset.mp hgood).1, fun i ↦ ?_⟩
  let B := C.part i
  have hB : B ∈ C.parts := C.part_mem.2 (Finset.mem_univ i)
  have hiB : i ∈ B := C.mem_part (Finset.mem_univ i)
  obtain ⟨j₀, hj₀_eq⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hiB, hB_eq2 B hB])
  obtain ⟨hj₀i, hj₀B⟩ := Finset.mem_erase.mp (hj₀_eq ▸ Finset.mem_singleton_self j₀)
  refine ⟨j₀, ⟨hj₀i, Finset.not_disjoint_iff.mpr
    ⟨v ⟨B, hB⟩, hv_mem ⟨B, hB⟩ i hiB, hv_mem ⟨B, hB⟩ j₀ hj₀B⟩⟩, fun j ⟨hji, hdj⟩ ↦ ?_⟩
  have hjB : j ∈ B := by
    by_contra hj_not
    have hdj_part := hdisj B hB (C.part j) (C.part_mem.2 (Finset.mem_univ j))
      fun h ↦ hj_not (h ▸ C.mem_part (Finset.mem_univ j))
    exact hdj (hdj_part.mono (Finset.subset_biUnion_of_mem (fun a ↦ solImg (χ a)) hiB)
      (Finset.subset_biUnion_of_mem (fun a ↦ solImg (χ a)) (C.mem_part (Finset.mem_univ j))))
  exact Finset.mem_singleton.mp (hj₀_eq ▸ Finset.mem_erase.mpr ⟨hji, hjB⟩)

private lemma exists_pos_mul_pow_mul_one_sub_le_variance {r m : ℕ}
    {A : Matrix (Fin r) (Fin m) ℤ}
    {Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))} {b : Fin r → ℤ}
    (hA : IsPositive A) (hAb : IsAbundant A) (hb : (solSet A b).Nonempty)
    (hbot : (⊥ : Finpartition (Finset.univ : Finset (Fin m))) ∈ Pset) :
    ∃ c_v : ℝ, 0 < c_v ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ p : unitInterval, (1 / 2 : ℝ) ≤ (p : ℝ) →
      c_v * (n : ℝ) ^ (2 * (m - intRank A - 1) + 1) * (1 - (p : ℝ)) ≤
        Var[typeSolCount A Pset b n; randIntSet n p] := by
  obtain ⟨c₀, hc₀, N₀, hN₀⟩ := exists_pos_mul_pow_le_card_milkyWayFinset hA hAb hb hbot
    (k := 2) (s := 1) le_rfl le_rfl
  refine ⟨(1 / 2 : ℝ) ^ (2 * m) * c₀, by positivity, N₀, fun n hn p hp ↦ ?_⟩
  let S₂₁ := milkyWayFinset A Pset b n 2 1
  have hsub : S₂₁ ⊆ goodTupleFinset A Pset b n 2 :=
    (milkyWayFinset_subset_coverTupleFinset A Pset b n 2 1).trans
      (coverTupleFinset_subset_goodTupleFinset A Pset b n 2 1)
  have hterm : ∀ χ ∈ S₂₁, (1 / 2 : ℝ) ^ (2 * m) * (1 - (p : ℝ)) ≤
      pairCov p (solImg (χ 0)) (solImg (χ 1)) := fun χ hχ ↦ by
    have hinter1 := (mem_milkyWayFinset_two_one.mp hχ).2
    have h0 : #(solImg (χ 0)) ≤ m := by simpa [Fintype.card_fin] using card_solImg_le (χ 0)
    have h1 : #(solImg (χ 1)) ≤ m := by simpa [Fintype.card_fin] using card_solImg_le (χ 1)
    have hpow_le : (1 / 2 : ℝ) ^ (2 * m) ≤ (p : ℝ) ^ (#(solImg (χ 0)) + #(solImg (χ 1)) - 1) :=
      (pow_le_pow_left₀ (by norm_num) hp (2 * m)).trans
        (pow_le_pow_of_le_one p.2.1 p.2.2 (by omega))
    exact (mul_le_mul_of_nonneg_right hpow_le (sub_nonneg.mpr p.2.2)).trans
      (pow_mul_one_sub_le_pairCov p
        (Finset.not_disjoint_iff_nonempty_inter.mpr (Finset.card_pos.mp (by omega))))
  calc (1 / 2 : ℝ) ^ (2 * m) * c₀ * (n : ℝ) ^ (2 * (m - intRank A - 1) + 1) * (1 - (p : ℝ))
      = (1 / 2 : ℝ) ^ (2 * m) * (1 - (p : ℝ)) *
          (c₀ * (n : ℝ) ^ (2 * (m - intRank A - 1) + 1)) := by ring
    _ ≤ (1 / 2 : ℝ) ^ (2 * m) * (1 - (p : ℝ)) * (#S₂₁ : ℝ) :=
        mul_le_mul_of_nonneg_left (hN₀ n hn) (mul_nonneg (by positivity) (sub_nonneg.mpr p.2.2))
    _ = ∑ _χ ∈ S₂₁, (1 / 2 : ℝ) ^ (2 * m) * (1 - (p : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ χ ∈ S₂₁, pairCov p (solImg (χ 0)) (solImg (χ 1)) := Finset.sum_le_sum hterm
    _ ≤ Var[typeSolCount A Pset b n; randIntSet n p] := sum_le_variance_typeSolCount p hsub

/-! ### 3. Case 2 disjoint-pair overlap bound (`p → 1`) -/

private lemma sum_overlap_pairCov_case2_le {r m : ℕ} {A : Matrix (Fin r) (Fin m) ℤ}
    {Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))}
    (hP : Pset ⊆ posPartSet A) (b : Fin r → ℤ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ p : unitInterval,
      (∑ y₁ ∈ goodTupleFinset A Pset b n 2, ∑ y₂ ∈ goodTupleFinset A Pset b n 2,
        (if Disjoint (solImg (y₁ 0) ∪ solImg (y₁ 1)) (solImg (y₂ 0) ∪ solImg (y₂ 1))
          then (0 : ℝ)
          else pairCov p (solImg (y₁ 0)) (solImg (y₁ 1)) *
            pairCov p (solImg (y₂ 0)) (solImg (y₂ 1)))) ≤
        C * (1 - (p : ℝ)) ^ 2 * (n : ℝ) ^ (4 * (m - intRank A - 1) + 1) := by
  classical
  obtain ⟨C₁, hC₁, hbound₁⟩ := exists_card_filter_typeSolFinset_inter_nonempty_le hP b (2 * m)
  obtain ⟨C₂, hC₂, hbound₂⟩ := exists_card_filter_typeSolFinset_inter_nonempty_le hP b m
  obtain ⟨C_s2, hC_s2, hbound_s2⟩ :=
    exists_card_filter_goodTupleFinset_components_le hP b (by decide : 1 ≤ 2) 1
  refine ⟨2 * C₁ * C₂ * (m : ℝ) ^ 2 * C_s2, by positivity, fun n p ↦ ?_⟩
  let S₂ := goodTupleFinset A Pset b n 2
  let V (y : Fin 2 → Fin m → ℤ) : Finset ℤ := solImg (y 0) ∪ solImg (y 1)
  let f (y₁ y₂ : Fin 2 → Fin m → ℤ) : ℝ :=
    if Disjoint (V y₁) (V y₂) then 0
    else pairCov p (solImg (y₁ 0)) (solImg (y₁ 1)) * pairCov p (solImg (y₂ 0)) (solImg (y₂ 1))
  have hpair_le (y : Fin 2 → Fin m → ℤ) :
      pairCov p (solImg (y 0)) (solImg (y 1)) ≤ (m : ℝ) * (1 - (p : ℝ)) :=
    (pairCov_le_card_inter_mul_one_sub p (solImg (y 0)) (solImg (y 1))).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((Finset.card_le_card
        Finset.inter_subset_left).trans (by simpa [Fintype.card_fin] using card_solImg_le (y 0))))
        (sub_nonneg.mpr p.2.2))
  have hS₂_le : (#S₂ : ℝ) ≤ C_s2 * (n : ℝ) ^ (2 * (m - intRank A - 1) + 1) := by
    have hsub : S₂ ⊆ @Finset.filter (Fin 2 → Fin m → ℤ)
        (fun χ ↦ #(overlapComponents χ).parts ≤ 1) (Classical.decPred _) S₂ := fun χ hχ ↦ by
      rw [@Finset.mem_filter _ _ (Classical.decPred _)]
      exact ⟨hχ, by simpa using card_overlapComponents_le_half_of_mem_goodTupleFinset hχ⟩
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (hbound_s2 n)
  have hinner (y₁ : Fin 2 → Fin m → ℤ) :
      (∑ y₂ ∈ S₂, f y₁ y₂) ≤
        2 * C₁ * C₂ * (m : ℝ) ^ 2 * (1 - (p : ℝ)) ^ 2 * (n : ℝ) ^ (2 * (m - intRank A - 1)) := by
    have hstep1 : (∑ y₂ ∈ S₂, f y₁ y₂) ≤ (m : ℝ) ^ 2 * (1 - (p : ℝ)) ^ 2 *
        (#(S₂.filter fun y₂ ↦ ¬ Disjoint (V y₁) (V y₂)) : ℝ) := by
      calc ∑ y₂ ∈ S₂, f y₁ y₂
          ≤ ∑ y₂ ∈ S₂, (if Disjoint (V y₁) (V y₂) then (0 : ℝ)
              else (m : ℝ) ^ 2 * (1 - (p : ℝ)) ^ 2) := Finset.sum_le_sum fun y₂ _ ↦ by
            dsimp only [f]; split_ifs
            · exact le_rfl
            · exact (mul_le_mul (hpair_le y₁) (hpair_le y₂) (pairCov_nonneg p _ _)
                (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr p.2.2))).trans_eq (by ring)
        _ = (m : ℝ) ^ 2 * (1 - (p : ℝ)) ^ 2 *
              (#(S₂.filter fun y₂ ↦ ¬ Disjoint (V y₁) (V y₂)) : ℝ) := by
            rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun y₂ _ ↦ ?_; split_ifs <;> simp
    let Z₁ : Finset ℤ := V y₁
    let T₁ := (typeSolFinset A Pset b n).filter fun x ↦ ∃ c : Fin m, x c ∈ Z₁
    let T₂ (x : Fin m → ℤ) := (typeSolFinset A Pset b n).filter fun z ↦ ∃ c : Fin m, z c ∈ solImg x
    let U := T₁.sigma T₂
    have hZ₁ : #Z₁ ≤ 2 * m := by
      have h0 : #(solImg (y₁ 0)) ≤ m := by simpa [Fintype.card_fin] using card_solImg_le (y₁ 0)
      have h1 : #(solImg (y₁ 1)) ≤ m := by simpa [Fintype.card_fin] using card_solImg_le (y₁ 1)
      exact (Finset.card_union_le _ _).trans (by omega)
    have hsub : S₂.filter (fun y₂ ↦ ¬ Disjoint Z₁ (V y₂)) ⊆
        U.image (fun q ↦ ![q.1, q.2]) ∪ U.image (fun q ↦ ![q.2, q.1]) := by
      intro y₂ hy₂
      rw [Finset.mem_filter, mem_goodTupleFinset] at hy₂
      have hcov : ¬ Disjoint (solImg (y₂ 0)) (solImg (y₂ 1)) := by
        obtain ⟨j, hj, hdj⟩ := hy₂.1.2 0
        have hj1 : j = 1 := by fin_cases j <;> simp_all
        rwa [hj1] at hdj
      have hnot : ¬ Disjoint Z₁ (solImg (y₂ 0)) ∨ ¬ Disjoint Z₁ (solImg (y₂ 1)) := by
        by_contra h; push Not at h; exact hy₂.2 (Finset.disjoint_union_right.mpr h)
      obtain ⟨w, hw0, hw1⟩ := Finset.not_disjoint_iff.mp hcov
      rw [Finset.mem_union]
      rcases hnot with h0 | h1
      · left
        obtain ⟨z, hzZ, hz0⟩ := Finset.not_disjoint_iff.mp h0
        obtain ⟨c₀, rfl⟩ := mem_solImg.mp hz0
        obtain ⟨c₁, rfl⟩ := mem_solImg.mp hw1
        exact Finset.mem_image.mpr ⟨⟨y₂ 0, y₂ 1⟩, Finset.mem_sigma.mpr
          ⟨Finset.mem_filter.mpr ⟨hy₂.1.1 0, c₀, hzZ⟩,
           Finset.mem_filter.mpr ⟨hy₂.1.1 1, c₁, hw0⟩⟩, by ext i; fin_cases i <;> rfl⟩
      · right
        obtain ⟨z, hzZ, hz1⟩ := Finset.not_disjoint_iff.mp h1
        obtain ⟨c₁, rfl⟩ := mem_solImg.mp hz1
        obtain ⟨c₀, rfl⟩ := mem_solImg.mp hw0
        exact Finset.mem_image.mpr ⟨⟨y₂ 1, y₂ 0⟩, Finset.mem_sigma.mpr
          ⟨Finset.mem_filter.mpr ⟨hy₂.1.1 1, c₁, hzZ⟩,
           Finset.mem_filter.mpr ⟨hy₂.1.1 0, c₀, hw1⟩⟩, by ext i; fin_cases i <;> rfl⟩
    have hU_nat : #(S₂.filter (fun y₂ ↦ ¬ Disjoint Z₁ (V y₂))) ≤ 2 * #U :=
      (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
        (by rw [two_mul]; exact add_le_add Finset.card_image_le Finset.card_image_le))
    have hU_real : (#U : ℝ) ≤ C₁ * C₂ * (n : ℝ) ^ (2 * (m - intRank A - 1)) := by
      rw [Finset.card_sigma, Nat.cast_sum]
      calc ∑ x ∈ T₁, (#(T₂ x) : ℝ)
          ≤ ∑ _x ∈ T₁, C₂ * (n : ℝ) ^ (m - intRank A - 1) := Finset.sum_le_sum fun x _ ↦
            hbound₂ n (solImg x) (by simpa [Fintype.card_fin] using card_solImg_le x)
        _ = (#T₁ : ℝ) * (C₂ * (n : ℝ) ^ (m - intRank A - 1)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (C₁ * (n : ℝ) ^ (m - intRank A - 1)) * (C₂ * (n : ℝ) ^ (m - intRank A - 1)) :=
            mul_le_mul_of_nonneg_right (hbound₁ n Z₁ hZ₁) (by positivity)
        _ = C₁ * C₂ * (n : ℝ) ^ (2 * (m - intRank A - 1)) := by
            rw [mul_mul_mul_comm, ← pow_add, ← two_mul]
    calc ∑ y₂ ∈ S₂, f y₁ y₂
        ≤ (m : ℝ) ^ 2 * (1 - (p : ℝ)) ^ 2 * (2 * (#U : ℝ)) :=
          hstep1.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hU_nat) (by positivity))
      _ ≤ (m : ℝ) ^ 2 * (1 - (p : ℝ)) ^ 2 *
            (2 * (C₁ * C₂ * (n : ℝ) ^ (2 * (m - intRank A - 1)))) := by gcongr
      _ = 2 * C₁ * C₂ * (m : ℝ) ^ 2 * (1 - (p : ℝ)) ^ 2 *
            (n : ℝ) ^ (2 * (m - intRank A - 1)) := by ring
  calc ∑ y₁ ∈ S₂, ∑ y₂ ∈ S₂, f y₁ y₂
      ≤ ∑ _y₁ ∈ S₂, 2 * C₁ * C₂ * (m : ℝ) ^ 2 * (1 - (p : ℝ)) ^ 2 *
          (n : ℝ) ^ (2 * (m - intRank A - 1)) := Finset.sum_le_sum fun y₁ _ ↦ hinner y₁
    _ = (#S₂ : ℝ) * (2 * C₁ * C₂ * (m : ℝ) ^ 2 * (1 - (p : ℝ)) ^ 2 *
          (n : ℝ) ^ (2 * (m - intRank A - 1))) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (C_s2 * (n : ℝ) ^ (2 * (m - intRank A - 1) + 1)) * (2 * C₁ * C₂ * (m : ℝ) ^ 2 *
          (1 - (p : ℝ)) ^ 2 * (n : ℝ) ^ (2 * (m - intRank A - 1))) :=
        mul_le_mul_of_nonneg_right hS₂_le (by positivity)
    _ = 2 * C₁ * C₂ * (m : ℝ) ^ 2 * C_s2 * (1 - (p : ℝ)) ^ 2 *
          (n : ℝ) ^ (4 * (m - intRank A - 1) + 1) := by
        rw [show 4 * (m - intRank A - 1) + 1 =
          (2 * (m - intRank A - 1) + 1) + 2 * (m - intRank A - 1) by omega, pow_add]; ring

private lemma eventually_case2_pos {r m : ℕ} {A : Matrix (Fin r) (Fin m) ℤ}
    {Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))} {b : Fin r → ℤ}
    (p : ℕ → unitInterval) {ψ : ℕ → ℕ} {c_v : ℝ} (hψ : StrictMono ψ) (hc_v : 0 < c_v)
    (hnq : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - (p n : ℝ))) atTop atTop)
    (hVar_lb : ∀ᶠ k in atTop,
      c_v * (ψ k : ℝ) ^ (2 * (m - intRank A - 1) + 1) * (1 - (p (ψ k) : ℝ)) ≤
        Var[typeSolCount A Pset b (ψ k); randIntSet (ψ k) (p (ψ k))]) :
    (∀ᶠ k in atTop, 1 ≤ (ψ k : ℝ) * (1 - (p (ψ k) : ℝ))) ∧
    (∀ᶠ k in atTop, (0 : ℝ) < (ψ k : ℝ)) ∧
    (∀ᶠ k in atTop, 0 < 1 - (p (ψ k) : ℝ)) ∧
    (∀ᶠ k in atTop, 0 < Var[typeSolCount A Pset b (ψ k); randIntSet (ψ k) (p (ψ k))]) := by
  have hnq_ev : ∀ᶠ k in atTop, 1 ≤ (ψ k : ℝ) * (1 - (p (ψ k) : ℝ)) :=
    (hnq.comp hψ.tendsto_atTop).eventually (eventually_ge_atTop 1)
  have hψ_pos_ev : ∀ᶠ k in atTop, (0 : ℝ) < (ψ k : ℝ) :=
    (tendsto_natCast_atTop_atTop.comp hψ.tendsto_atTop).eventually (eventually_gt_atTop 0)
  have hq_pos_ev : ∀ᶠ k in atTop, 0 < 1 - (p (ψ k) : ℝ) := by
    filter_upwards [hnq_ev] with k hk
    by_contra hle; push Not at hle
    rw [le_antisymm hle (sub_nonneg.mpr (p (ψ k)).2.2), mul_zero] at hk; linarith
  refine ⟨hnq_ev, hψ_pos_ev, hq_pos_ev, ?_⟩
  filter_upwards [hVar_lb, hψ_pos_ev, hq_pos_ev] with k hlb hψp hqp
  exact (mul_pos (mul_pos hc_v (pow_pos hψp _)) hqp).trans_le hlb

private lemma tendsto_zero_of_nonneg_eventually_le {f g : ℕ → ℝ}
    (h0 : ∀ᶠ k in atTop, 0 ≤ f k) (hfg : ∀ᶠ k in atTop, f k ≤ g k)
    (hg : Tendsto g atTop (𝓝 0)) : Tendsto f atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg h0 hfg

private lemma tendsto_disjointPairProdSum_div_variance_case2 {r m : ℕ}
    {A : Matrix (Fin r) (Fin m) ℤ}
    {Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))} {b : Fin r → ℤ}
    (p : ℕ → unitInterval) {ψ : ℕ → ℕ} {c_v : ℝ} (hP : Pset ⊆ posPartSet A)
    (hψ : StrictMono ψ) (hc_v : 0 < c_v)
    (hnq : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - (p n : ℝ))) atTop atTop)
    (hVar_lb : ∀ᶠ k in atTop,
      c_v * (ψ k : ℝ) ^ (2 * (m - intRank A - 1) + 1) * (1 - (p (ψ k) : ℝ)) ≤
        Var[typeSolCount A Pset b (ψ k); randIntSet (ψ k) (p (ψ k))])
    (t : ℕ) :
    Tendsto (fun k ↦ disjointPairProdSum (goodTupleFinset A Pset b (ψ k) 2)
        (fun y ↦ solImg (y 0) ∪ solImg (y 1))
        (fun y ↦ pairCov (p (ψ k)) (solImg (y 0)) (solImg (y 1))) (t + 2) /
      Var[typeSolCount A Pset b (ψ k); randIntSet (ψ k) (p (ψ k))] ^ (t + 2)) atTop (𝓝 1) := by
  let t' : ℕ := t + 2
  let d : ℕ := m - intRank A - 1
  let S₂ (k : ℕ) := goodTupleFinset A Pset b (ψ k) 2
  let V_sup (y : Fin 2 → Fin m → ℤ) : Finset ℤ := solImg (y 0) ∪ solImg (y 1)
  let w (k : ℕ) (y : Fin 2 → Fin m → ℤ) : ℝ := pairCov (p (ψ k)) (solImg (y 0)) (solImg (y 1))
  let V (k : ℕ) : ℝ := Var[typeSolCount A Pset b (ψ k); randIntSet (ψ k) (p (ψ k))]
  let D (k : ℕ) : ℝ := disjointPairProdSum (S₂ k) V_sup (w k) t'
  obtain ⟨_, hψ_pos_ev, hq_pos_ev, hVar_pos⟩ := eventually_case2_pos p hψ hc_v hnq hVar_lb
  obtain ⟨C_ovl, _, hovl_bound⟩ := sum_overlap_pairCov_case2_le hP b
  have hdiff_tend : Tendsto (fun k ↦ 1 - D k / V k ^ t') atTop (𝓝 0) := by
    have hinv : Tendsto (fun k ↦ ((t' : ℝ) ^ 2 * (C_ovl / c_v ^ 2)) * (ψ k : ℝ)⁻¹)
        atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_apply, Pi.inv_apply] using
        (((tendsto_natCast_atTop_atTop (R := ℝ)).comp
          hψ.tendsto_atTop).inv_tendsto_atTop).const_mul ((t' : ℝ) ^ 2 * (C_ovl / c_v ^ 2))
    refine tendsto_zero_of_nonneg_eventually_le ?_ ?_ hinv
    · filter_upwards [hVar_pos] with k hkV
      have hV_eq := variance_typeSolCount_eq_sum_goodTupleFinset_two A Pset b (ψ k) (p (ψ k))
      have hD_le : D k ≤ V k ^ t' := by
        dsimp only [D, V]; rw [hV_eq]
        exact disjointPairProdSum_le_pow (S₂ k) V_sup (fun _ _ ↦ pairCov_nonneg _ _ _) t'
      linarith [(div_le_one (pow_pos hkV t')).mpr hD_le]
    · filter_upwards [hVar_pos, hVar_lb, hψ_pos_ev, hq_pos_ev] with k hkV hlb hψp hqp
      have hV_eq := variance_typeSolCount_eq_sum_goodTupleFinset_two A Pset b (ψ k) (p (ψ k))
      have hsub_le := pow_sub_disjointPairProdSum_le (S₂ k) V_sup
        (w := w k) (fun _ _ ↦ pairCov_nonneg _ _ _) t'
      rw [← show V k = ∑ y ∈ S₂ k, w k y from hV_eq] at hsub_le
      have hV_split : V k ^ t' = V k ^ (t' - 2) * V k ^ 2 := by
        rw [← pow_add, show t' - 2 + 2 = t' by omega]
      have hV_t_pos : 0 < V k ^ t' := pow_pos hkV t'
      let ovl : ℝ := ∑ y₁ ∈ S₂ k, ∑ y₂ ∈ S₂ k,
        if Disjoint (V_sup y₁) (V_sup y₂) then (0 : ℝ) else w k y₁ * w k y₂
      have h1 : 1 - D k / V k ^ t' ≤ (t' : ℝ) ^ 2 * (ovl / V k ^ 2) := by
        rw [sub_div' hV_t_pos.ne', one_mul, div_le_iff₀ hV_t_pos]
        calc V k ^ t' - D k ≤ (t' : ℝ) ^ 2 * V k ^ (t' - 2) * ovl := hsub_le
          _ = (t' : ℝ) ^ 2 * (ovl / V k ^ 2 * V k ^ 2) * V k ^ (t' - 2) := by
              rw [div_mul_cancel₀ _ (pow_pos hkV 2).ne']; ring
          _ = (t' : ℝ) ^ 2 * (ovl / V k ^ 2) * V k ^ t' := by rw [hV_split]; ring
      have hV2_lb : c_v ^ 2 * (1 - (p (ψ k) : ℝ)) ^ 2 * (ψ k : ℝ) ^ (4 * d + 2) ≤ V k ^ 2 := by
        calc c_v ^ 2 * (1 - (p (ψ k) : ℝ)) ^ 2 * (ψ k : ℝ) ^ (4 * d + 2)
            = (c_v * (ψ k : ℝ) ^ (2 * d + 1) * (1 - (p (ψ k) : ℝ))) ^ 2 := by
              rw [mul_pow, mul_pow, ← pow_mul, show (2 * d + 1) * 2 = 4 * d + 2 by omega]; ring
          _ ≤ V k ^ 2 := pow_le_pow_left₀ (by positivity) hlb 2
      have h2 : ovl / V k ^ 2 ≤ (C_ovl / c_v ^ 2) * (ψ k : ℝ)⁻¹ := by
        calc ovl / V k ^ 2
            ≤ (C_ovl * (1 - (p (ψ k) : ℝ)) ^ 2 * (ψ k : ℝ) ^ (4 * d + 1)) /
                (c_v ^ 2 * (1 - (p (ψ k) : ℝ)) ^ 2 * (ψ k : ℝ) ^ (4 * d + 2)) :=
              div_le_div₀ (by positivity) (hovl_bound (ψ k) (p (ψ k))) (by positivity) hV2_lb
          _ = (C_ovl / c_v ^ 2) * (ψ k : ℝ)⁻¹ := by
              rw [show 4 * d + 2 = (4 * d + 1) + 1 by omega, pow_succ]
              field_simp [hc_v.ne', hqp.ne', hψp.ne']; ring
      exact h1.trans ((mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans_eq (by ring))
  have h1_sub : (fun k ↦ D k / V k ^ t') = fun k ↦ 1 - (1 - D k / V k ^ t') := by ext k; ring
  change Tendsto (fun k ↦ D k / V k ^ t') atTop (𝓝 1)
  rw [h1_sub]
  simpa only [sub_zero] using tendsto_const_nhds.sub hdiff_tend

/-! ### 4. Even/odd moment remainder limits and main Case 2 theorem (`\label{proof: casea=1}`) -/

private lemma abs_integral_prod_solSetCentered_le_of_mem_coverTupleFinset {r m : ℕ}
    {A : Matrix (Fin r) (Fin m) ℤ}
    {Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))} {b : Fin r → ℤ}
    {n k s : ℕ} (p : unitInterval) {χ : Fin k → Fin m → ℤ}
    (hχ : χ ∈ coverTupleFinset A Pset b n k s) :
    |∫ S, (∏ i : Fin k, solSetCentered p (χ i) S) ∂randIntSet n p| ≤
      (2 * ((m : ℝ) + 1)) ^ (k * (m + 1)) * (1 - (p : ℝ)) ^ s := by
  have heq : (fun S ↦ ∏ i : Fin k, solSetCentered p (χ i) S) =
      fun S ↦ (-1 : ℝ) ^ k * ∏ i : Fin k, solSetComplCentered p (χ i) S := by
    ext S; exact prod_solSetCentered_eq_neg_one_pow_compl p χ S
  rw [heq, integral_const_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact abs_integral_prod_solSetComplCentered_le p hχ

private lemma exists_card_coverTupleFinset_s_le {r m : ℕ} {A : Matrix (Fin r) (Fin m) ℤ}
    {Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))} (hP : Pset ⊆ posPartSet A)
    (b : Fin r → ℤ) {k : ℕ} (hk : 1 ≤ k) (hm : 0 < m) (s : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      (#(coverTupleFinset A Pset b n k s) : ℝ) ≤
        C * (n : ℝ) ^ (k * (m - intRank A - 1) + s) := by
  classical
  obtain ⟨C, hC0, hbound⟩ := exists_card_filter_goodTupleFinset_components_le hP b hk s
  refine ⟨C, hC0, fun n ↦ ?_⟩
  have hsub : coverTupleFinset A Pset b n k s ⊆
      @Finset.filter (Fin k → Fin m → ℤ) (fun χ ↦ #(overlapComponents χ).parts ≤ s)
        (Classical.decPred _) (goodTupleFinset A Pset b n k) := fun χ hχ ↦ by
    have hcov := mem_coverTupleFinset.mp hχ
    rw [@Finset.mem_filter _ _ (Classical.decPred _)]
    exact ⟨hcov.1, (card_overlapComponents_le_tupleCoverNum χ hm).trans_eq hcov.2⟩
  exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (hbound n)

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∑ i ∈ s, f i k) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa only [zero_add] using
      (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_even_moment_div_variance_case2 {r m : ℕ} {A : Matrix (Fin r) (Fin m) ℤ}
    {Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))} {b : Fin r → ℤ}
    (p : ℕ → unitInterval) {ψ : ℕ → ℕ} {c_v : ℝ}
    (hAb : IsAbundant A) (hP : Pset ⊆ posPartSet A)
    (hψ : StrictMono ψ) (hc_v : 0 < c_v)
    (hp : Tendsto (fun k ↦ (p (ψ k) : ℝ)) atTop (𝓝 1))
    (hnq : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - (p n : ℝ))) atTop atTop)
    (hVar_lb : ∀ᶠ k in atTop,
      c_v * (ψ k : ℝ) ^ (2 * (m - intRank A - 1) + 1) * (1 - (p (ψ k) : ℝ)) ≤
        Var[typeSolCount A Pset b (ψ k); randIntSet (ψ k) (p (ψ k))])
    (t : ℕ) :
    Tendsto (fun k ↦
      centralMoment (typeSolCount A Pset b (ψ k)) (2 * t) (randIntSet (ψ k) (p (ψ k))) /
        Var[typeSolCount A Pset b (ψ k); randIntSet (ψ k) (p (ψ k))] ^ t)
      atTop (𝓝 (((2 * t)! : ℝ) / ((2 : ℝ) ^ t * (t ! : ℝ)))) := by
  have hm : 0 < m := lt_of_lt_of_le (by decide : 0 < 3) hAb.three_le_cols
  obtain ⟨hnq_ev, hψ_pos_ev, hq_pos_ev, hVar_pos⟩ :=
    eventually_case2_pos p hψ hc_v hnq hVar_lb
  rcases t with _ | _ | t
  · simp only [mul_zero, centralMoment, pow_zero, Pi.one_apply, integral_const, probReal_univ,
      smul_eq_mul, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
    exact tendsto_const_nhds
  · have hconst : (1 : ℝ) = ((2 * 1)! : ℝ) / ((2 : ℝ) ^ 1 * ((1 : ℕ)! : ℝ)) := by norm_num
    rw [← hconst]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hVar_pos] with k hk
    rw [show 2 * (0 + 1) = 2 by omega, show (0 + 1 : ℕ) = 1 by rfl,
      centralMoment_two_eq_variance (measurable_typeSolCount A Pset b (ψ k)).aemeasurable,
      pow_one, div_self hk.ne']
  · let t' : ℕ := t + 2
    let d : ℕ := m - intRank A - 1
    let S₂ (k : ℕ) := goodTupleFinset A Pset b (ψ k) 2
    let M (k : ℕ) : ℝ :=
      centralMoment (typeSolCount A Pset b (ψ k)) (2 * t') (randIntSet (ψ k) (p (ψ k)))
    let P_sum (k : ℕ) : ℝ := ∑ χ ∈ pairedTupleFinset A Pset b (ψ k) (2 * t'),
      ∫ S, (∏ i : Fin (2 * t'), solSetCentered (p (ψ k)) (χ i) S) ∂randIntSet (ψ k) (p (ψ k))
    let V (k : ℕ) : ℝ := Var[typeSolCount A Pset b (ψ k); randIntSet (ψ k) (p (ψ k))]
    let D (k : ℕ) : ℝ := disjointPairProdSum (S₂ k) (fun y ↦ solImg (y 0) ∪ solImg (y 1))
      (fun y ↦ pairCov (p (ψ k)) (solImg (y 0)) (solImg (y 1))) t'
    let C_m : ℝ := (2 * ((m : ℝ) + 1)) ^ ((2 * t') * (m + 1))
    let remTerm (s k : ℕ) : ℝ :=
      (#(coverTupleFinset A Pset b (ψ k) (2 * t') s \
          pairedTupleFinset A Pset b (ψ k) (2 * t')) : ℝ) *
        (C_m * (1 - (p (ψ k) : ℝ)) ^ s)
    have hVt_lb : ∀ᶠ k in atTop,
        c_v ^ t' * (ψ k : ℝ) ^ (2 * t' * d + t') * (1 - (p (ψ k) : ℝ)) ^ t' ≤ V k ^ t' := by
      filter_upwards [hVar_lb, hq_pos_ev] with k hlb _
      calc c_v ^ t' * (ψ k : ℝ) ^ (2 * t' * d + t') * (1 - (p (ψ k) : ℝ)) ^ t'
          = (c_v * (ψ k : ℝ) ^ (2 * d + 1) * (1 - (p (ψ k) : ℝ))) ^ t' := by
            rw [mul_pow, mul_pow, ← pow_mul, show (2 * d + 1) * t' = 2 * t' * d + t' by ring]
        _ ≤ V k ^ t' := pow_le_pow_left₀ (by positivity) hlb t'
    have hrem_nn (s k : ℕ) : 0 ≤ remTerm s k / V k ^ t' :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr (p (ψ k)).2.2) _)))
        (pow_nonneg (variance_nonneg _ _) _)
    have hrem_tend : Tendsto (fun k ↦ (M k - P_sum k) / V k ^ t') atTop (𝓝 0) := by
      have hterm_tend (s : ℕ) (hs : s ∈ Finset.Icc 1 (2 * t')) :
          Tendsto (fun k ↦ remTerm s k / V k ^ t') atTop (𝓝 0) := by
        rw [Finset.mem_Icc] at hs
        rcases lt_trichotomy s t' with hlt | hst | hgt
        · obtain ⟨C_s, _, hbound_s⟩ :=
            exists_card_coverTupleFinset_s_le hP b (by omega : 1 ≤ 2 * t') hm s
          have hmaj : Tendsto (fun k ↦ (C_s * C_m / c_v ^ t') *
              ((ψ k : ℝ) * (1 - (p (ψ k) : ℝ)))⁻¹) atTop (𝓝 0) := by
            simpa only [mul_zero, Function.comp_apply, Pi.inv_apply] using
              ((hnq.comp hψ.tendsto_atTop).inv_tendsto_atTop).const_mul (C_s * C_m / c_v ^ t')
          refine tendsto_zero_of_nonneg_eventually_le (Eventually.of_forall (hrem_nn s)) ?_ hmaj
          filter_upwards [hVt_lb, hnq_ev, hψ_pos_ev, hq_pos_ev] with k hVlb hnqk hψp hqp
          have hcard : (#(coverTupleFinset A Pset b (ψ k) (2 * t') s \
              pairedTupleFinset A Pset b (ψ k) (2 * t')) : ℝ) ≤
              C_s * (ψ k : ℝ) ^ (2 * t' * d + s) :=
            (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)).trans (hbound_s (ψ k))
          have hnum : remTerm s k ≤ C_s * C_m * (ψ k : ℝ) ^ (2 * t' * d + s) *
              (1 - (p (ψ k) : ℝ)) ^ s :=
            (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by ring)
          have hnq_pow := pow_le_pow_right₀ hnqk (by omega : s + 1 ≤ t')
          calc remTerm s k / V k ^ t'
              ≤ (C_s * C_m * (ψ k : ℝ) ^ (2 * t' * d + s) * (1 - (p (ψ k) : ℝ)) ^ s) /
                  (c_v ^ t' * (ψ k : ℝ) ^ (2 * t' * d + t') * (1 - (p (ψ k) : ℝ)) ^ t') :=
                div_le_div₀ (by positivity) hnum (by positivity) hVlb
            _ = (C_s * C_m / c_v ^ t') * (((ψ k : ℝ) * (1 - (p (ψ k) : ℝ))) ^ s /
                  ((ψ k : ℝ) * (1 - (p (ψ k) : ℝ))) ^ t') := by
                rw [pow_add (ψ k : ℝ) (2 * t' * d) s,
                  pow_add (ψ k : ℝ) (2 * t' * d) t', mul_pow, mul_pow]
                field_simp [hc_v.ne', hψp.ne', hqp.ne']
            _ ≤ (C_s * C_m / c_v ^ t') * (((ψ k : ℝ) * (1 - (p (ψ k) : ℝ))) ^ s /
                  ((ψ k : ℝ) * (1 - (p (ψ k) : ℝ))) ^ (s + 1)) := by gcongr
            _ = (C_s * C_m / c_v ^ t') * ((ψ k : ℝ) * (1 - (p (ψ k) : ℝ)))⁻¹ := by
                rw [pow_succ]; field_simp [(mul_pos hψp hqp).ne']; ring
        · subst hst
          obtain ⟨C_mw, _, hbound_mw⟩ :=
            exists_card_coverTupleFinset_sdiff_milkyWayFinset_le hAb hP b (2 * t')
              (by omega : 1 ≤ t')
          have hmaj : Tendsto (fun k ↦ (C_mw * C_m / c_v ^ t') * (ψ k : ℝ)⁻¹) atTop (𝓝 0) := by
            simpa only [mul_zero, Function.comp_apply, Pi.inv_apply] using
              (((tendsto_natCast_atTop_atTop (R := ℝ)).comp
                hψ.tendsto_atTop).inv_tendsto_atTop).const_mul (C_mw * C_m / c_v ^ t')
          refine tendsto_zero_of_nonneg_eventually_le (Eventually.of_forall (hrem_nn t')) ?_ hmaj
          filter_upwards [hVt_lb, hψ_pos_ev, hq_pos_ev] with k hVlb hψp hqp
          have hcard : (#(coverTupleFinset A Pset b (ψ k) (2 * t') t' \
              pairedTupleFinset A Pset b (ψ k) (2 * t')) : ℝ) ≤
              C_mw * (ψ k : ℝ) ^ (2 * t' * d + (t' - 1)) :=
            (Nat.cast_le.mpr (Finset.card_le_card (Finset.sdiff_subset_sdiff Finset.Subset.rfl
              (milkyWayFinset_two_mul_subset_pairedTupleFinset A Pset b (ψ k) t')))).trans
                (hbound_mw (ψ k))
          have hnum : remTerm t' k ≤ C_mw * C_m * (ψ k : ℝ) ^ (2 * t' * d + (t' - 1)) *
              (1 - (p (ψ k) : ℝ)) ^ t' :=
            (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by ring)
          calc remTerm t' k / V k ^ t'
              ≤ (C_mw * C_m * (ψ k : ℝ) ^ (2 * t' * d + (t' - 1)) *
                    (1 - (p (ψ k) : ℝ)) ^ t') /
                  (c_v ^ t' * (ψ k : ℝ) ^ (2 * t' * d + t') * (1 - (p (ψ k) : ℝ)) ^ t') :=
                div_le_div₀ (by positivity) hnum (by positivity) hVlb
            _ = (C_mw * C_m / c_v ^ t') * (ψ k : ℝ)⁻¹ := by
                rw [show 2 * t' * d + t' = (2 * t' * d + (t' - 1)) + 1 by omega, pow_succ]
                field_simp [hc_v.ne', hψp.ne', hqp.ne']; ring
        · obtain ⟨C_u, _, hbound_u⟩ := exists_card_coverTupleFinset_le hP b (2 * t')
          have hq_tend : Tendsto (fun k ↦ 1 - (p (ψ k) : ℝ)) atTop (𝓝 0) := by
            simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hp
          have hmaj : Tendsto (fun k ↦ (C_u * C_m / c_v ^ t') * (1 - (p (ψ k) : ℝ)))
              atTop (𝓝 0) := by simpa only [mul_zero] using hq_tend.const_mul _
          refine tendsto_zero_of_nonneg_eventually_le (Eventually.of_forall (hrem_nn s)) ?_ hmaj
          filter_upwards [hVt_lb, hψ_pos_ev, hq_pos_ev] with k hVlb hψp hqp
          have hcard : (#(coverTupleFinset A Pset b (ψ k) (2 * t') s \
              pairedTupleFinset A Pset b (ψ k) (2 * t')) : ℝ) ≤
              C_u * (ψ k : ℝ) ^ (2 * t' * d + t') := by
            have h := hbound_u (ψ k) s
            rw [show (2 * t') / 2 = t' by omega] at h
            exact (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)).trans h
          have hq_pow := pow_le_pow_of_le_one (sub_nonneg.mpr (p (ψ k)).2.2)
            (sub_le_self 1 (p (ψ k)).2.1) (by omega : t' + 1 ≤ s)
          have hnum : remTerm s k ≤ C_u * C_m * (ψ k : ℝ) ^ (2 * t' * d + t') *
              (1 - (p (ψ k) : ℝ)) ^ (t' + 1) :=
            (mul_le_mul hcard (mul_le_mul_of_nonneg_left hq_pow (by positivity))
              (by positivity) (by positivity)).trans_eq (by ring)
          calc remTerm s k / V k ^ t'
              ≤ (C_u * C_m * (ψ k : ℝ) ^ (2 * t' * d + t') * (1 - (p (ψ k) : ℝ)) ^ (t' + 1)) /
                  (c_v ^ t' * (ψ k : ℝ) ^ (2 * t' * d + t') * (1 - (p (ψ k) : ℝ)) ^ t') :=
                div_le_div₀ (by positivity) hnum (by positivity) hVlb
            _ = (C_u * C_m / c_v ^ t') * (1 - (p (ψ k) : ℝ)) := by
                rw [pow_succ]; field_simp [hc_v.ne', hψp.ne', hqp.ne']
      have hsum_tend := tendsto_finset_sum_zero (Finset.Icc 1 (2 * t')) hterm_tend
      refine tendsto_zero_iff_norm_tendsto_zero.mpr <| tendsto_zero_of_nonneg_eventually_le
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hsum_tend
      simp_rw [Real.norm_eq_abs]
      filter_upwards [hVar_pos] with k hkV
      have hdiff_eq : M k - P_sum k = ∑ s ∈ Finset.Icc 1 (2 * t'),
          ∑ χ ∈ coverTupleFinset A Pset b (ψ k) (2 * t') s \
              pairedTupleFinset A Pset b (ψ k) (2 * t'),
            ∫ S, (∏ i : Fin (2 * t'), solSetCentered (p (ψ k)) (χ i) S)
              ∂randIntSet (ψ k) (p (ψ k)) := by
        dsimp only [M, P_sum]
        rw [centralMoment_typeSolCount_eq_sum_goodTupleFinset,
          ← Finset.sum_sdiff (pairedTupleFinset_subset_goodTupleFinset A Pset b (ψ k) (2 * t')),
          add_sub_cancel_right]
        have hpart : goodTupleFinset A Pset b (ψ k) (2 * t') \
              pairedTupleFinset A Pset b (ψ k) (2 * t') =
            (Finset.Icc 1 (2 * t')).biUnion fun s ↦
              coverTupleFinset A Pset b (ψ k) (2 * t') s \
                pairedTupleFinset A Pset b (ψ k) (2 * t') := by
          conv_lhs => rw [goodTupleFinset_eq_biUnion_coverTupleFinset A Pset b (ψ k) (2 * t')
            (by omega) hm]
          ext χ; simp only [Finset.mem_biUnion, Finset.mem_sdiff]
          exact ⟨fun ⟨⟨s, hs, hχs⟩, hnp⟩ ↦ ⟨s, hs, hχs, hnp⟩,
            fun ⟨s, hs, hχs, hnp⟩ ↦ ⟨⟨s, hs, hχs⟩, hnp⟩⟩
        rw [hpart, Finset.sum_biUnion fun s₁ hs₁ s₂ hs₂ hne ↦
          (pairwiseDisjoint_coverTupleFinset A Pset b (ψ k) (2 * t') hs₁ hs₂ hne).mono
            Finset.sdiff_subset Finset.sdiff_subset]
      have hM_le : |M k - P_sum k| ≤ ∑ s ∈ Finset.Icc 1 (2 * t'), remTerm s k := by
        rw [hdiff_eq]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦
          (Finset.abs_sum_le_sum_abs _ _).trans ?_)
        calc ∑ χ ∈ coverTupleFinset A Pset b (ψ k) (2 * t') s \
                pairedTupleFinset A Pset b (ψ k) (2 * t'),
              |∫ S, (∏ i : Fin (2 * t'), solSetCentered (p (ψ k)) (χ i) S)
                ∂randIntSet (ψ k) (p (ψ k))|
            ≤ ∑ _χ ∈ coverTupleFinset A Pset b (ψ k) (2 * t') s \
                pairedTupleFinset A Pset b (ψ k) (2 * t'), C_m * (1 - (p (ψ k) : ℝ)) ^ s :=
              Finset.sum_le_sum fun χ hχ ↦
                abs_integral_prod_solSetCentered_le_of_mem_coverTupleFinset (p (ψ k))
                  (Finset.mem_sdiff.mp hχ).1
          _ = remTerm s k := by rw [Finset.sum_const, nsmul_eq_mul]
      rw [abs_div, abs_of_pos (pow_pos hkV t'), ← Finset.sum_div]
      exact div_le_div_of_nonneg_right hM_le (pow_nonneg hkV.le t')
    have hD_tend := tendsto_disjointPairProdSum_div_variance_case2 p hP hψ hc_v hnq hVar_lb t
    have hP_eq (k : ℕ) : P_sum k = (#(fpfInvolutionFinset (2 * t')) : ℝ) * D k :=
      sum_pairedTupleFinset_integral_eq A Pset b (ψ k) t' (p (ψ k))
    have hM_split (k : ℕ) : M k / V k ^ t' =
        (M k - P_sum k) / V k ^ t' +
          (#(fpfInvolutionFinset (2 * t')) : ℝ) * (D k / V k ^ t') := by rw [hP_eq k]; ring
    change Tendsto (fun k ↦ M k / V k ^ t') atTop
      (𝓝 (((2 * t')! : ℝ) / ((2 : ℝ) ^ t' * (t' ! : ℝ))))
    simp_rw [hM_split]
    rw [← card_fpfInvolutionFinset_two_mul_real t']
    simpa only [zero_add, mul_one] using
      hrem_tend.add (hD_tend.const_mul (#(fpfInvolutionFinset (2 * t')) : ℝ))

private lemma tendsto_odd_moment_div_sqrt_variance_case2 {r m : ℕ} {A : Matrix (Fin r) (Fin m) ℤ}
    {Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))} {b : Fin r → ℤ}
    (p : ℕ → unitInterval) {ψ : ℕ → ℕ} {c_v : ℝ}
    (hAb : IsAbundant A) (hP : Pset ⊆ posPartSet A)
    (hψ : StrictMono ψ) (hc_v : 0 < c_v)
    (hp : Tendsto (fun k ↦ (p (ψ k) : ℝ)) atTop (𝓝 1))
    (hnq : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - (p n : ℝ))) atTop atTop)
    (hVar_lb : ∀ᶠ k in atTop,
      c_v * (ψ k : ℝ) ^ (2 * (m - intRank A - 1) + 1) * (1 - (p (ψ k) : ℝ)) ≤
        Var[typeSolCount A Pset b (ψ k); randIntSet (ψ k) (p (ψ k))])
    (t : ℕ) :
    Tendsto (fun k ↦
      centralMoment (typeSolCount A Pset b (ψ k)) (2 * t + 1) (randIntSet (ψ k) (p (ψ k))) /
        (Real.sqrt Var[typeSolCount A Pset b (ψ k); randIntSet (ψ k) (p (ψ k))]) ^ (2 * t + 1))
      atTop (𝓝 0) := by
  have hm : 0 < m := lt_of_lt_of_le (by decide : 0 < 3) hAb.three_le_cols
  let d : ℕ := m - intRank A - 1
  let V (k : ℕ) : ℝ := Var[typeSolCount A Pset b (ψ k); randIntSet (ψ k) (p (ψ k))]
  let C_m : ℝ := (2 * ((m : ℝ) + 1)) ^ ((2 * t + 1) * (m + 1))
  let oddTerm (s k : ℕ) : ℝ :=
    (#(coverTupleFinset A Pset b (ψ k) (2 * t + 1) s) : ℝ) * (C_m * (1 - (p (ψ k) : ℝ)) ^ s)
  obtain ⟨hnq_ev, hψ_pos_ev, hq_pos_ev, hVar_pos⟩ := eventually_case2_pos p hψ hc_v hnq hVar_lb
  have hsqrt_pow_lb : ∀ᶠ k in atTop,
      (c_v ^ t * Real.sqrt c_v) * (ψ k : ℝ) ^ ((2 * t + 1) * d + t) *
        (1 - (p (ψ k) : ℝ)) ^ t * Real.sqrt ((ψ k : ℝ) * (1 - (p (ψ k) : ℝ))) ≤
      (Real.sqrt (V k)) ^ (2 * t + 1) := by
    filter_upwards [hVar_lb, hψ_pos_ev, hq_pos_ev] with k hlb hψp _
    have hVt : c_v ^ t * (ψ k : ℝ) ^ (2 * t * d + t) * (1 - (p (ψ k) : ℝ)) ^ t ≤ V k ^ t := by
      calc c_v ^ t * (ψ k : ℝ) ^ (2 * t * d + t) * (1 - (p (ψ k) : ℝ)) ^ t
          = (c_v * (ψ k : ℝ) ^ (2 * d + 1) * (1 - (p (ψ k) : ℝ))) ^ t := by
            rw [mul_pow, mul_pow, ← pow_mul, show (2 * d + 1) * t = 2 * t * d + t by ring]
        _ ≤ V k ^ t := pow_le_pow_left₀ (by positivity) hlb t
    have hVsq : Real.sqrt c_v * (ψ k : ℝ) ^ d * Real.sqrt ((ψ k : ℝ) * (1 - (p (ψ k) : ℝ))) ≤
        Real.sqrt (V k) := by
      calc Real.sqrt c_v * (ψ k : ℝ) ^ d * Real.sqrt ((ψ k : ℝ) * (1 - (p (ψ k) : ℝ)))
          = Real.sqrt (c_v * ((ψ k : ℝ) ^ d) ^ 2 * ((ψ k : ℝ) * (1 - (p (ψ k) : ℝ)))) := by
            conv_rhs => rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hc_v.le,
              Real.sqrt_sq (pow_nonneg hψp.le d)]
        _ = Real.sqrt (c_v * (ψ k : ℝ) ^ (2 * d + 1) * (1 - (p (ψ k) : ℝ))) := by
            rw [← pow_mul, pow_succ]; ring_nf
        _ ≤ Real.sqrt (V k) := Real.sqrt_le_sqrt hlb
    rw [pow_succ, pow_mul, Real.sq_sqrt (variance_nonneg _ _)]
    calc (c_v ^ t * Real.sqrt c_v) * (ψ k : ℝ) ^ ((2 * t + 1) * d + t) *
          (1 - (p (ψ k) : ℝ)) ^ t * Real.sqrt ((ψ k : ℝ) * (1 - (p (ψ k) : ℝ)))
        = (c_v ^ t * (ψ k : ℝ) ^ (2 * t * d + t) * (1 - (p (ψ k) : ℝ)) ^ t) *
            (Real.sqrt c_v * (ψ k : ℝ) ^ d * Real.sqrt ((ψ k : ℝ) * (1 - (p (ψ k) : ℝ)))) := by
          rw [show (2 * t + 1) * d + t = (2 * t * d + t) + d by ring, pow_add]; ring
      _ ≤ V k ^ t * Real.sqrt (V k) :=
          mul_le_mul hVt hVsq (by positivity) (pow_nonneg (variance_nonneg _ _) _)
  have hodd_nn (s k : ℕ) : 0 ≤ oddTerm s k / (Real.sqrt (V k)) ^ (2 * t + 1) := div_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by positivity)
      (pow_nonneg (sub_nonneg.mpr (p (ψ k)).2.2) _)))
    (pow_nonneg (Real.sqrt_nonneg _) _)
  have hterm_tend (s : ℕ) (hs : s ∈ Finset.Icc 1 (2 * t + 1)) :
      Tendsto (fun k ↦ oddTerm s k / (Real.sqrt (V k)) ^ (2 * t + 1)) atTop (𝓝 0) := by
    rw [Finset.mem_Icc] at hs
    rcases le_or_gt s t with hst | hts
    · obtain ⟨C_s, _, hbound_s⟩ :=
        exists_card_coverTupleFinset_s_le hP b (by omega : 1 ≤ 2 * t + 1) hm s
      have hmaj : Tendsto (fun k ↦ (C_s * C_m / (c_v ^ t * Real.sqrt c_v)) *
          (Real.sqrt ((ψ k : ℝ) * (1 - (p (ψ k) : ℝ))))⁻¹) atTop (𝓝 0) := by
        simpa only [mul_zero, Function.comp_apply, Pi.inv_apply] using
          ((Real.tendsto_sqrt_atTop.comp
            (hnq.comp hψ.tendsto_atTop)).inv_tendsto_atTop).const_mul _
      refine tendsto_zero_of_nonneg_eventually_le (Eventually.of_forall (hodd_nn s)) ?_ hmaj
      filter_upwards [hsqrt_pow_lb, hnq_ev, hψ_pos_ev, hq_pos_ev] with k hden hnqk hψp hqp
      have hnum : oddTerm s k ≤ C_s * C_m * (ψ k : ℝ) ^ ((2 * t + 1) * d + s) *
          (1 - (p (ψ k) : ℝ)) ^ s :=
        (mul_le_mul_of_nonneg_right (hbound_s (ψ k)) (by positivity)).trans_eq (by ring)
      have hnq_pow := pow_le_pow_right₀ hnqk hst
      calc oddTerm s k / (Real.sqrt (V k)) ^ (2 * t + 1)
          ≤ (C_s * C_m * (ψ k : ℝ) ^ ((2 * t + 1) * d + s) * (1 - (p (ψ k) : ℝ)) ^ s) /
              ((c_v ^ t * Real.sqrt c_v) * (ψ k : ℝ) ^ ((2 * t + 1) * d + t) *
                (1 - (p (ψ k) : ℝ)) ^ t * Real.sqrt ((ψ k : ℝ) * (1 - (p (ψ k) : ℝ)))) :=
            div_le_div₀ (by positivity) hnum (by positivity) hden
        _ = (C_s * C_m / (c_v ^ t * Real.sqrt c_v)) *
              ((((ψ k : ℝ) * (1 - (p (ψ k) : ℝ))) ^ s /
                ((ψ k : ℝ) * (1 - (p (ψ k) : ℝ))) ^ t) *
                (Real.sqrt ((ψ k : ℝ) * (1 - (p (ψ k) : ℝ))))⁻¹) := by
            rw [pow_add, pow_add, mul_pow, mul_pow]
            field_simp [hc_v.ne', hψp.ne', hqp.ne', (Real.sqrt_pos.mpr hc_v).ne',
              (Real.sqrt_pos.mpr (mul_pos hψp hqp)).ne']
        _ ≤ (C_s * C_m / (c_v ^ t * Real.sqrt c_v)) *
              (1 * (Real.sqrt ((ψ k : ℝ) * (1 - (p (ψ k) : ℝ))))⁻¹) := by
            gcongr; exact (div_le_one (by positivity)).mpr hnq_pow
        _ = (C_s * C_m / (c_v ^ t * Real.sqrt c_v)) *
              (Real.sqrt ((ψ k : ℝ) * (1 - (p (ψ k) : ℝ))))⁻¹ := by rw [one_mul]
    · obtain ⟨C_u, _, hbound_u⟩ := exists_card_coverTupleFinset_le hP b (2 * t + 1)
      have hq_tend : Tendsto (fun k ↦ 1 - (p (ψ k) : ℝ)) atTop (𝓝 0) := by
        simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hp
      have hmaj : Tendsto (fun k ↦ (C_u * C_m / (c_v ^ t * Real.sqrt c_v)) *
          (1 - (p (ψ k) : ℝ))) atTop (𝓝 0) := by simpa only [mul_zero] using hq_tend.const_mul _
      refine tendsto_zero_of_nonneg_eventually_le (Eventually.of_forall (hodd_nn s)) ?_ hmaj
      filter_upwards [hsqrt_pow_lb, hnq_ev, hψ_pos_ev, hq_pos_ev] with k hden hnqk hψp hqp
      have hcard : (#(coverTupleFinset A Pset b (ψ k) (2 * t + 1) s) : ℝ) ≤
          C_u * (ψ k : ℝ) ^ ((2 * t + 1) * d + t) := by
        have h := hbound_u (ψ k) s; rwa [show (2 * t + 1) / 2 = t by omega] at h
      have hq_pow := pow_le_pow_of_le_one (sub_nonneg.mpr (p (ψ k)).2.2)
        (sub_le_self 1 (p (ψ k)).2.1) (by omega : t + 1 ≤ s)
      have hnum : oddTerm s k ≤ C_u * C_m * (ψ k : ℝ) ^ ((2 * t + 1) * d + t) *
          (1 - (p (ψ k) : ℝ)) ^ (t + 1) :=
        (mul_le_mul hcard (mul_le_mul_of_nonneg_left hq_pow (by positivity))
          (by positivity) (by positivity)).trans_eq (by ring)
      have hsqrt_ge1 : 1 ≤ Real.sqrt ((ψ k : ℝ) * (1 - (p (ψ k) : ℝ))) := by
        simpa using Real.sqrt_le_sqrt hnqk
      calc oddTerm s k / (Real.sqrt (V k)) ^ (2 * t + 1)
          ≤ (C_u * C_m * (ψ k : ℝ) ^ ((2 * t + 1) * d + t) * (1 - (p (ψ k) : ℝ)) ^ (t + 1)) /
              ((c_v ^ t * Real.sqrt c_v) * (ψ k : ℝ) ^ ((2 * t + 1) * d + t) *
                (1 - (p (ψ k) : ℝ)) ^ t * Real.sqrt ((ψ k : ℝ) * (1 - (p (ψ k) : ℝ)))) :=
            div_le_div₀ (by positivity) hnum (by positivity) hden
        _ = (C_u * C_m / (c_v ^ t * Real.sqrt c_v)) *
              ((1 - (p (ψ k) : ℝ)) / Real.sqrt ((ψ k : ℝ) * (1 - (p (ψ k) : ℝ)))) := by
            rw [pow_succ]
            field_simp [hc_v.ne', hψp.ne', hqp.ne', (Real.sqrt_pos.mpr hc_v).ne',
              (Real.sqrt_pos.mpr (mul_pos hψp hqp)).ne']
        _ ≤ (C_u * C_m / (c_v ^ t * Real.sqrt c_v)) * ((1 - (p (ψ k) : ℝ)) / 1) := by gcongr
        _ = (C_u * C_m / (c_v ^ t * Real.sqrt c_v)) * (1 - (p (ψ k) : ℝ)) := by rw [div_one]
  have hsum_tend := tendsto_finset_sum_zero (Finset.Icc 1 (2 * t + 1)) hterm_tend
  refine tendsto_zero_iff_norm_tendsto_zero.mpr <| tendsto_zero_of_nonneg_eventually_le
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hsum_tend
  simp_rw [Real.norm_eq_abs]
  filter_upwards [hVar_pos] with k hkV
  have hmom_le : |centralMoment (typeSolCount A Pset b (ψ k)) (2 * t + 1)
      (randIntSet (ψ k) (p (ψ k)))| ≤ ∑ s ∈ Finset.Icc 1 (2 * t + 1), oddTerm s k := by
    rw [centralMoment_typeSolCount_eq_sum_goodTupleFinset,
      sum_goodTupleFinset_eq_sum_Icc_coverTupleFinset A Pset b (ψ k) (2 * t + 1) (by omega) hm]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans ?_)
    calc ∑ χ ∈ coverTupleFinset A Pset b (ψ k) (2 * t + 1) s,
          |∫ S, (∏ i : Fin (2 * t + 1), solSetCentered (p (ψ k)) (χ i) S)
            ∂randIntSet (ψ k) (p (ψ k))|
        ≤ ∑ _χ ∈ coverTupleFinset A Pset b (ψ k) (2 * t + 1) s,
            C_m * (1 - (p (ψ k) : ℝ)) ^ s := Finset.sum_le_sum fun χ hχ ↦
          abs_integral_prod_solSetCentered_le_of_mem_coverTupleFinset (p (ψ k)) hχ
      _ = oddTerm s k := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [abs_div, abs_of_pos (pow_pos (Real.sqrt_pos.mpr hkV) _), ← Finset.sum_div]
  exact div_le_div_of_nonneg_right hmom_le (pow_nonneg (Real.sqrt_nonneg _) _)

private theorem tendstoInDistribution_stdRV_typeSolCount_of_subset_posPartSet_of_tendsto_one
    {r m : ℕ} {A : Matrix (Fin r) (Fin m) ℤ}
    {Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))} {b : Fin r → ℤ}
    (p : ℕ → unitInterval) {ψ : ℕ → ℕ}
    (hA : IsPositive A) (hAb : IsAbundant A) (hb : (solSet A b).Nonempty)
    (hbot : (⊥ : Finpartition (Finset.univ : Finset (Fin m))) ∈ Pset)
    (hP : Pset ⊆ posPartSet A) (hψ : StrictMono ψ)
    (hp : Tendsto (fun k ↦ (p (ψ k) : ℝ)) atTop (𝓝 1))
    (hnq : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - (p n : ℝ))) atTop atTop) :
    TendstoInDistribution
      (fun k ↦ stdRV (typeSolCount A Pset b (ψ k)) (randIntSet (ψ k) (p (ψ k))))
      atTop id (fun k ↦ randIntSet (ψ k) (p (ψ k))) (gaussianReal 0 1) := by
  obtain ⟨c_v, hc_v, N₀, hN₀⟩ := exists_pos_mul_pow_mul_one_sub_le_variance hA hAb hb hbot
  have hVar_lb : ∀ᶠ k in atTop,
      c_v * (ψ k : ℝ) ^ (2 * (m - intRank A - 1) + 1) * (1 - (p (ψ k) : ℝ)) ≤
        Var[typeSolCount A Pset b (ψ k); randIntSet (ψ k) (p (ψ k))] := by
    filter_upwards [hψ.tendsto_atTop.eventually (eventually_ge_atTop N₀),
      hp.eventually (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with k hkN hkp
    exact hN₀ (ψ k) hkN (p (ψ k)) hkp
  obtain ⟨_, _, _, hVar_pos⟩ := eventually_case2_pos p hψ hc_v hnq hVar_lb
  exact tendstoInDistribution_gaussianReal_of_moment_goal
    (fun k ↦ (measurable_typeSolCount A Pset b (ψ k)).aemeasurable)
    (fun m' ↦ Eventually.of_forall fun k ↦
      integrable_typeSolCount_sub_pow A Pset b (ψ k) m' (p (ψ k)))
    hVar_pos
    (tendsto_even_moment_div_variance_case2 p hAb hP hψ hc_v hp hnq hVar_lb)
    (tendsto_odd_moment_div_sqrt_variance_case2 p hAb hP hψ hc_v hp hnq hVar_lb)

/-- **Case 2 (`a = 1`) central limit theorem (`\label{proof: casea=1}`):**
if `A` is positive and abundant, `(solSet A b).Nonempty`, `⊥ ∈ Pset`, every `P ∈ Pset` with
nonempty contracted proper solution set lies in `posPartSet A`, `(p (ψ k) : ℝ) → 1` along a
strictly increasing subsequence `ψ`, and `n * (1 - p n) → ∞`, then the standardized type-`Pset`
solution count `stdRV (typeSolCount A Pset b (ψ k)) (randIntSet (ψ k) (p (ψ k)))` converges in
distribution to the standard normal distribution `gaussianReal 0 1`. -/
theorem tendstoInDistribution_stdRV_typeSolCount_of_tendsto_one
    {r m : ℕ} {A : Matrix (Fin r) (Fin m) ℤ}
    {Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))} {b : Fin r → ℤ}
    (p : ℕ → unitInterval) {ψ : ℕ → ℕ}
    (hA : IsPositive A) (hAb : IsAbundant A) (hb : (solSet A b).Nonempty)
    (hbot : (⊥ : Finpartition (Finset.univ : Finset (Fin m))) ∈ Pset)
    (hpos : ∀ P ∈ Pset, (properSolSet (contractedMatrix A P) b).Nonempty → P ∈ posPartSet A)
    (hψ : StrictMono ψ)
    (hp : Tendsto (fun k ↦ (p (ψ k) : ℝ)) atTop (𝓝 1))
    (hnq : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - (p n : ℝ))) atTop atTop) :
    TendstoInDistribution
      (fun k ↦ stdRV (typeSolCount A Pset b (ψ k)) (randIntSet (ψ k) (p (ψ k))))
      atTop id (fun k ↦ randIntSet (ψ k) (p (ψ k))) (gaussianReal 0 1) := by
  let Pset' := filterNonemptyPartSet A Pset b
  have hbot' : (⊥ : Finpartition (Finset.univ : Finset (Fin m))) ∈ Pset' :=
    bot_mem_filterNonemptyPartSet hA hb hbot
  have hP' : Pset' ⊆ posPartSet A := fun P hP ↦ by
    obtain ⟨hP_in, hne⟩ := mem_filterNonemptyPartSet.mp hP
    exact hpos P hP_in hne
  have hmain := tendstoInDistribution_stdRV_typeSolCount_of_subset_posPartSet_of_tendsto_one
    p hA hAb hb hbot' hP' hψ hp hnq
  have hcongr : (fun k ↦ stdRV (typeSolCount A Pset' b (ψ k)) (randIntSet (ψ k) (p (ψ k)))) =
      (fun k ↦ stdRV (typeSolCount A Pset b (ψ k)) (randIntSet (ψ k) (p (ψ k)))) := by
    ext k S
    rw [← typeSolCount_filterNonemptyPartSet A Pset b (ψ k)]
  rw [← hcongr]
  exact hmain

/-! ### 5. Four-path counterexample (`\label{proof: casea=1}`, Case 2 item (c)) -/

private lemma solImg_fin3 (x : Fin 3 → ℤ) : solImg x = {x 0, x 1, x 2} := by
  ext z
  simp only [mem_solImg, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨j, rfl⟩; fin_cases j <;> simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

private lemma two_le_tupleCoverNum_of_disjoint {m k : ℕ} {χ : Fin k → Fin m → ℤ} (hm : 0 < m)
    {i₀ i₁ : Fin k} (hdj : Disjoint (solImg (χ i₀)) (solImg (χ i₁))) :
    2 ≤ tupleCoverNum χ := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨H, hH_mem, hH_card⟩ :=
    exists_card_eq_minHitSetCard (nonempty_hitSetFinset fun i _ ↦ solImg_nonempty (χ i))
  rw [tupleCoverNum_def, ← hH_card]
  obtain ⟨z₀, hz₀H, hz₀E⟩ :=
    Finset.not_disjoint_iff.mp ((mem_hitSetFinset.mp hH_mem).2 i₀ (Finset.mem_univ _))
  obtain ⟨z₁, hz₁H, hz₁E⟩ :=
    Finset.not_disjoint_iff.mp ((mem_hitSetFinset.mp hH_mem).2 i₁ (Finset.mem_univ _))
  have hne : z₀ ≠ z₁ := fun heq ↦ Finset.disjoint_left.mp hdj hz₀E (heq ▸ hz₁E)
  exact Finset.one_lt_card.mpr ⟨z₀, hz₀H, z₁, hz₁H, hne⟩

private lemma tupleCoverNum_le_two_of_hitSet {m k : ℕ} {χ : Fin k → Fin m → ℤ}
    {H : Finset ℤ} (hH_sub : H ⊆ Finset.univ.biUnion fun i ↦ solImg (χ i))
    (hH_hit : ∀ i : Fin k, ¬ Disjoint H (solImg (χ i))) (hH_card : #H ≤ 2) :
    tupleCoverNum χ ≤ 2 := by
  have hmem : H ∈ hitSetFinset (fun i ↦ solImg (χ i)) Finset.univ :=
    mem_hitSetFinset.mpr ⟨hH_sub, fun i _ ↦ hH_hit i⟩
  rw [tupleCoverNum_def]
  exact (minHitSetCard_le_card hmem).trans hH_card

private lemma tupleCoverNum_fin3_path_eq_two {χ : Fin 3 → Fin 3 → ℤ} {a b : ℤ}
    (hdj : Disjoint (solImg (χ 0)) (solImg (χ 2)))
    (ha0 : a ∈ solImg (χ 0)) (ha1 : a ∈ solImg (χ 1)) (hb2 : b ∈ solImg (χ 2)) :
    tupleCoverNum χ = 2 := by
  refine le_antisymm ?_ (two_le_tupleCoverNum_of_disjoint (by decide : 0 < 3) hdj)
  refine tupleCoverNum_le_two_of_hitSet (H := {a, b}) ?_ (fun i ↦ ?_) Finset.card_le_two
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ 0, ha0⟩
    · rw [Finset.mem_singleton.mp hz']; exact Finset.mem_biUnion.mpr ⟨2, Finset.mem_univ 2, hb2⟩
  · fin_cases i
    · exact Finset.not_disjoint_iff.mpr ⟨a, Finset.mem_insert_self a {b}, ha0⟩
    · exact Finset.not_disjoint_iff.mpr ⟨a, Finset.mem_insert_self a {b}, ha1⟩
    · exact Finset.not_disjoint_iff.mpr
        ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b), hb2⟩

private lemma erratum_case2_four_path_aux (n : ℕ) (hn : (18181 : ℤ) ≤ n) :
    let Pset : Finset (Finpartition (Finset.univ : Finset (Fin 3))) := {⊥}
    let χ : Fin 4 → Fin 3 → ℤ :=
      ![ ![1, 10, 19], ![19, 100, 181], ![181, 1000, 1819], ![1819, 10000, 18181] ]
    χ ∈ coverTupleFinset threeAPMatrix Pset 0 n 4 2 ∧
    χ ∉ milkyWayFinset threeAPMatrix Pset 0 n 4 2 ∧
    (¬ ∃ i j : Fin 4, i ≠ j ∧
      Disjoint (solImg (χ i) ∪ solImg (χ j))
        (((Finset.univ.erase i).erase j).biUnion fun a ↦ solImg (χ a)) ∧
      2 ≤ #(solImg (χ i) ∩ solImg (χ j))) ∧
    (¬ ∃ i : Fin 4, 2 ≤ #(solImg (χ i) ∩ ((Finset.univ.erase i).biUnion fun a ↦ solImg (χ a))) ∧
      (fun a : Fin 3 ↦ χ (i.succAbove a)) ∈
        coverTupleFinset threeAPMatrix Pset 0 n 3 2 ∪
          coverTupleFinset threeAPMatrix Pset 0 n 3 1) ∧
    (∀ i : Fin 4,
      (fun a : Fin 3 ↦ χ (i.succAbove a)) ∉ coverTupleFinset threeAPMatrix Pset 0 n 3 1) ∧
    ((fun a : Fin 3 ↦ χ ((0 : Fin 4).succAbove a)) ∈ goodTupleFinset threeAPMatrix Pset 0 n 3 ∧
      solImg (χ 0) ∩ ((Finset.univ.erase 0).biUnion fun a ↦ solImg (χ a)) =
        solImg (χ 0) ∩ solImg (χ 1) ∧ #(solImg (χ 0) ∩ solImg (χ 1)) = 1 ∧
      tupleCoverNum (fun a : Fin 3 ↦ χ ((0 : Fin 4).succAbove a)) ≠ 1 ∧
      tupleCoverNum (fun a : Fin 3 ↦ χ ((0 : Fin 4).succAbove a)) = 2) ∧
    ((fun a : Fin 3 ↦ χ ((3 : Fin 4).succAbove a)) ∈ goodTupleFinset threeAPMatrix Pset 0 n 3 ∧
      solImg (χ 3) ∩ ((Finset.univ.erase 3).biUnion fun a ↦ solImg (χ a)) =
        solImg (χ 3) ∩ solImg (χ 2) ∧ #(solImg (χ 3) ∩ solImg (χ 2)) = 1 ∧
      tupleCoverNum (fun a : Fin 3 ↦ χ ((3 : Fin 4).succAbove a)) ≠ 1 ∧
      tupleCoverNum (fun a : Fin 3 ↦ χ ((3 : Fin 4).succAbove a)) = 2) := by
  intro Pset χ
  have hmem : ∀ i : Fin 4, χ i ∈ typeSolFinset threeAPMatrix Pset 0 n := fun i ↦ by
    rw [mem_typeSolFinset, Finset.mem_singleton, solFinpartition_eq_bot_iff_injective]
    refine ⟨?_, fun a b hab ↦ ?_, fun j ↦ ?_⟩
    · ext r; fin_cases r; fin_cases i <;>
        simp [χ, threeAPMatrix_def, mulVec, dotProduct, Fin.sum_univ_three]
    · fin_cases i <;> fin_cases a <;> fin_cases b <;> simp_all [χ]
    · have h18 : 1 ≤ χ i j ∧ χ i j ≤ (18181 : ℤ) := by fin_cases i <;> fin_cases j <;> decide
      exact ⟨h18.1, h18.2.trans hn⟩
  have hs0 : solImg (χ 0) = ({1, 10, 19} : Finset ℤ) := by rw [solImg_fin3]; decide
  have hs1 : solImg (χ 1) = ({19, 100, 181} : Finset ℤ) := by rw [solImg_fin3]; decide
  have hs2 : solImg (χ 2) = ({181, 1000, 1819} : Finset ℤ) := by rw [solImg_fin3]; decide
  have hs3 : solImg (χ 3) = ({1819, 10000, 18181} : Finset ℤ) := by rw [solImg_fin3]; decide
  have hdj02 : Disjoint (solImg (χ 0)) (solImg (χ 2)) := hs0 ▸ hs2 ▸ by decide
  have hdj03 : Disjoint (solImg (χ 0)) (solImg (χ 3)) := hs0 ▸ hs3 ▸ by decide
  have hdj13 : Disjoint (solImg (χ 1)) (solImg (χ 3)) := hs1 ▸ hs3 ▸ by decide
  have hnd01 : ¬ Disjoint (solImg (χ 0)) (solImg (χ 1)) :=
    Finset.not_disjoint_iff.mpr ⟨19, by rw [hs0]; decide, by rw [hs1]; decide⟩
  have hnd12 : ¬ Disjoint (solImg (χ 1)) (solImg (χ 2)) :=
    Finset.not_disjoint_iff.mpr ⟨181, by rw [hs1]; decide, by rw [hs2]; decide⟩
  have hnd23 : ¬ Disjoint (solImg (χ 2)) (solImg (χ 3)) :=
    Finset.not_disjoint_iff.mpr ⟨1819, by rw [hs2]; decide, by rw [hs3]; decide⟩
  have hgood4 : χ ∈ goodTupleFinset threeAPMatrix Pset 0 n 4 := mem_goodTupleFinset.mpr ⟨hmem,
    fun i ↦ by fin_cases i; exacts [⟨1, by decide, hnd01⟩, ⟨0, by decide, fun h ↦ hnd01 h.symm⟩,
      ⟨3, by decide, hnd23⟩, ⟨2, by decide, fun h ↦ hnd23 h.symm⟩]⟩
  have hcov4 : tupleCoverNum χ = 2 := by
    refine le_antisymm ?_ (two_le_tupleCoverNum_of_disjoint (by decide : 0 < 3) hdj03)
    refine tupleCoverNum_le_two_of_hitSet (H := {19, 1819}) (fun z hz ↦ ?_) (fun i ↦ ?_) (by decide)
    · rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ 0, by rw [hs0]; decide⟩
      · rw [Finset.mem_singleton.mp hz']
        exact Finset.mem_biUnion.mpr ⟨3, Finset.mem_univ 3, by rw [hs3]; decide⟩
    · rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
      · exact Finset.not_disjoint_iff.mpr ⟨19, by decide, by rw [hs0]; decide⟩
      · exact Finset.not_disjoint_iff.mpr ⟨19, by decide, by rw [hs1]; decide⟩
      · exact Finset.not_disjoint_iff.mpr ⟨1819, by decide, by rw [hs2]; decide⟩
      · exact Finset.not_disjoint_iff.mpr ⟨1819, by decide, by rw [hs3]; decide⟩
  have hnot_mw : χ ∉ milkyWayFinset threeAPMatrix Pset 0 n 4 2 := fun hmw ↦ by
    have hp := (mem_pairedTupleFinset.mp
      (milkyWayFinset_two_mul_subset_pairedTupleFinset threeAPMatrix Pset 0 n 2 hmw)).2 1
    exact (by decide : (0 : Fin 4) ≠ 2)
      (hp.unique ⟨by decide, fun h ↦ hnd01 h.symm⟩ ⟨by decide, hnd12⟩)
  have hnot_s2 : ¬ ∃ i j : Fin 4, i ≠ j ∧
      Disjoint (solImg (χ i) ∪ solImg (χ j))
        (((Finset.univ.erase i).erase j).biUnion fun a ↦ solImg (χ a)) ∧
      2 ≤ #(solImg (χ i) ∩ solImg (χ j)) := by
    rintro ⟨i, j, hij, _, h2⟩
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with
      rfl | rfl | rfl | rfl <;>
      rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with
        rfl | rfl | rfl | rfl
    all_goals first
      | exact hij rfl
      | (rw [solImg_fin3, solImg_fin3] at h2; exact absurd h2 (by decide))
  have hgood0 : (fun a : Fin 3 ↦ χ ((0 : Fin 4).succAbove a)) ∈
      goodTupleFinset threeAPMatrix Pset 0 n 3 := mem_goodTupleFinset.mpr
    ⟨fun a ↦ hmem ((0 : Fin 4).succAbove a), fun a ↦ by
      fin_cases a; exacts [⟨1, by decide, hnd12⟩, ⟨0, by decide, fun h ↦ hnd12 h.symm⟩,
        ⟨1, by decide, fun h ↦ hnd23 h.symm⟩]⟩
  have hgood3 : (fun a : Fin 3 ↦ χ ((3 : Fin 4).succAbove a)) ∈
      goodTupleFinset threeAPMatrix Pset 0 n 3 := mem_goodTupleFinset.mpr
    ⟨fun a ↦ hmem ((3 : Fin 4).succAbove a), fun a ↦ by
      fin_cases a; exacts [⟨1, by decide, hnd01⟩, ⟨0, by decide, fun h ↦ hnd01 h.symm⟩,
        ⟨1, by decide, fun h ↦ hnd12 h.symm⟩]⟩
  have hcov0 : tupleCoverNum (fun a : Fin 3 ↦ χ ((0 : Fin 4).succAbove a)) = 2 :=
    tupleCoverNum_fin3_path_eq_two (a := 181) (b := 1819) hdj13
      (by change (181 : ℤ) ∈ solImg (χ 1); rw [hs1]; decide)
      (by change (181 : ℤ) ∈ solImg (χ 2); rw [hs2]; decide)
      (by change (1819 : ℤ) ∈ solImg (χ 3); rw [hs3]; decide)
  have hcov3 : tupleCoverNum (fun a : Fin 3 ↦ χ ((3 : Fin 4).succAbove a)) = 2 :=
    tupleCoverNum_fin3_path_eq_two (a := 19) (b := 181) hdj02
      (by change (19 : ℤ) ∈ solImg (χ 0); rw [hs0]; decide)
      (by change (19 : ℤ) ∈ solImg (χ 1); rw [hs1]; decide)
      (by change (181 : ℤ) ∈ solImg (χ 2); rw [hs2]; decide)
  have hnot_good1 : (fun a : Fin 3 ↦ χ ((1 : Fin 4).succAbove a)) ∉
      goodTupleFinset threeAPMatrix Pset 0 n 3 := fun hg ↦ by
    obtain ⟨j, hj0, hnd⟩ := (mem_goodTupleFinset.mp hg).2 0
    fin_cases j <;> [exact hj0 rfl; exact hnd hdj02; exact hnd hdj03]
  have hnot_good2 : (fun a : Fin 3 ↦ χ ((2 : Fin 4).succAbove a)) ∉
      goodTupleFinset threeAPMatrix Pset 0 n 3 := fun hg ↦ by
    obtain ⟨j, hj2, hnd⟩ := (mem_goodTupleFinset.mp hg).2 2
    fin_cases j <;> [exact hnd hdj03.symm; exact hnd hdj13.symm; exact hj2 rfl]
  have hnot_cov1 : ∀ i : Fin 4, (fun a : Fin 3 ↦ χ (i.succAbove a)) ∉
      coverTupleFinset threeAPMatrix Pset 0 n 3 1 := fun i hi ↦ by
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
    · have hc := (mem_coverTupleFinset.mp hi).2; rw [hcov0] at hc; omega
    · exact hnot_good1 (mem_coverTupleFinset.mp hi).1
    · exact hnot_good2 (mem_coverTupleFinset.mp hi).1
    · have hc := (mem_coverTupleFinset.mp hi).2; rw [hcov3] at hc; omega
  have hinter0 : solImg (χ 0) ∩ ((Finset.univ.erase 0).biUnion fun a ↦ solImg (χ a)) =
      solImg (χ 0) ∩ solImg (χ 1) := by
    have hun : Finset.univ.erase (0 : Fin 4) = {1, 2, 3} := by decide
    rw [hun, Finset.biUnion_insert, Finset.biUnion_insert, Finset.singleton_biUnion,
      hs0, hs1, hs2, hs3]; decide
  have hinter3 : solImg (χ 3) ∩ ((Finset.univ.erase 3).biUnion fun a ↦ solImg (χ a)) =
      solImg (χ 3) ∩ solImg (χ 2) := by
    have hun : Finset.univ.erase (3 : Fin 4) = {0, 1, 2} := by decide
    rw [hun, Finset.biUnion_insert, Finset.biUnion_insert, Finset.singleton_biUnion,
      hs0, hs1, hs2, hs3]; decide
  have hnot_s3 : ¬ ∃ i : Fin 4,
      2 ≤ #(solImg (χ i) ∩ ((Finset.univ.erase i).biUnion fun a ↦ solImg (χ a))) ∧
      ((fun a : Fin 3 ↦ χ (i.succAbove a)) ∈
        coverTupleFinset threeAPMatrix Pset 0 n 3 2 ∪
          coverTupleFinset threeAPMatrix Pset 0 n 3 1) := by
    rintro ⟨i, h2, hi⟩
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
    · rw [hinter0, hs0, hs1] at h2; exact absurd h2 (by decide)
    · rcases Finset.mem_union.mp hi with hi2 | hi1 <;>
        exact hnot_good1 (mem_coverTupleFinset.mp ‹_›).1
    · rcases Finset.mem_union.mp hi with hi2 | hi1 <;>
        exact hnot_good2 (mem_coverTupleFinset.mp ‹_›).1
    · rw [hinter3, hs3, hs2] at h2; exact absurd h2 (by decide)
  exact ⟨mem_coverTupleFinset.mpr ⟨hgood4, hcov4⟩, hnot_mw, hnot_s2, hnot_s3, hnot_cov1,
    ⟨hgood0, hinter0, by rw [hs0, hs1]; decide, by omega, hcov0⟩,
    ⟨hgood3, hinter3, by rw [hs3, hs2]; decide, by omega, hcov3⟩⟩

/-- **Four-path counterexample to Case 2 item (c) (`\label{proof: casea=1}`, `.tex:675, 686`):**
for `threeAPMatrix`, `Pset = {⊥}`, `b = 0`, `n = 18181`, the four-edge 3-AP path
`χ = ([1, 10, 19], [19, 100, 181], [181, 1000, 1819], [1819, 10000, 18181])` lies in
`coverTupleFinset ... 4 2 \ milkyWayFinset ... 4 2`, satisfies neither the `S''` condition
(line 647) nor the `S'''` condition (line 648), yet admits no index `i` whose removal lowers
the cover number to `1` (refuting line 675), and specifically at the degree-1 endpoints `i = 0`
(`j₀ = 1`) and `i = 3` (`j₃ = 2`) satisfies `{x_i} ∩ {χ^{[4]\{i\}}} = {x_i} ∩ {x_{j_i}}` of
size `1` while the remaining 3-tuple still has `tupleCoverNum = 2 ≠ 1` (refuting line 686). -/
theorem erratum_case2_four_path_counterexample :
    let Pset : Finset (Finpartition (Finset.univ : Finset (Fin 3))) := {⊥}
    let χ : Fin 4 → Fin 3 → ℤ :=
      ![ ![1, 10, 19], ![19, 100, 181], ![181, 1000, 1819], ![1819, 10000, 18181] ]
    χ ∈ coverTupleFinset threeAPMatrix Pset 0 18181 4 2 ∧
    χ ∉ milkyWayFinset threeAPMatrix Pset 0 18181 4 2 ∧
    (¬ ∃ i j : Fin 4, i ≠ j ∧
      Disjoint (solImg (χ i) ∪ solImg (χ j))
        (((Finset.univ.erase i).erase j).biUnion fun a ↦ solImg (χ a)) ∧
      2 ≤ #(solImg (χ i) ∩ solImg (χ j))) ∧
    (¬ ∃ i : Fin 4,
      2 ≤ #(solImg (χ i) ∩ ((Finset.univ.erase i).biUnion fun a ↦ solImg (χ a))) ∧
      ((fun a : Fin 3 ↦ χ (i.succAbove a)) ∈
        coverTupleFinset threeAPMatrix Pset 0 18181 3 2 ∪
          coverTupleFinset threeAPMatrix Pset 0 18181 3 1)) ∧
    (∀ i : Fin 4,
      (fun a : Fin 3 ↦ χ (i.succAbove a)) ∉
        coverTupleFinset threeAPMatrix Pset 0 18181 3 1) ∧
    ((fun a : Fin 3 ↦ χ ((0 : Fin 4).succAbove a)) ∈
        goodTupleFinset threeAPMatrix Pset 0 18181 3 ∧
      solImg (χ 0) ∩ ((Finset.univ.erase 0).biUnion fun a ↦ solImg (χ a)) =
        solImg (χ 0) ∩ solImg (χ 1) ∧
      #(solImg (χ 0) ∩ solImg (χ 1)) = 1 ∧
      tupleCoverNum (fun a : Fin 3 ↦ χ ((0 : Fin 4).succAbove a)) ≠ 1 ∧
      tupleCoverNum (fun a : Fin 3 ↦ χ ((0 : Fin 4).succAbove a)) = 2) ∧
    ((fun a : Fin 3 ↦ χ ((3 : Fin 4).succAbove a)) ∈
        goodTupleFinset threeAPMatrix Pset 0 18181 3 ∧
      solImg (χ 3) ∩ ((Finset.univ.erase 3).biUnion fun a ↦ solImg (χ a)) =
        solImg (χ 3) ∩ solImg (χ 2) ∧
      #(solImg (χ 3) ∩ solImg (χ 2)) = 1 ∧
      tupleCoverNum (fun a : Fin 3 ↦ χ ((3 : Fin 4).succAbove a)) ≠ 1 ∧
      tupleCoverNum (fun a : Fin 3 ↦ χ ((3 : Fin 4).succAbove a)) = 2) :=
  erratum_case2_four_path_aux 18181 le_rfl

/-! ### 6. Joint non-vacuity witness on `threeAPMatrix` -/

/-- Joint non-vacuity witness on `threeAPMatrix = [[1, -2, 1]]`: all hypotheses of
`tendstoInDistribution_stdRV_typeSolCount_of_tendsto_one` hold for `b = 0`, `Pset = {⊥}`,
`ψ = id`, and `p n = 1 - (n + 1) ^ (-1 / 2) → 1`. -/
theorem threeAPMatrix_tendstoInDistribution_stdRV_of_tendsto_one :
    let p : ℕ → unitInterval := fun n ↦
      ⟨1 - ((n + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)),
        sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast Nat.succ_pos n)
          (by norm_num)),
        sub_le_self 1 (Real.rpow_nonneg (Nat.cast_nonneg _) _)⟩
    TendstoInDistribution (fun k ↦ stdRV (typeSolCount threeAPMatrix {⊥} 0 k) (randIntSet k (p k)))
      atTop id (fun k ↦ randIntSet k (p k)) (gaussianReal 0 1) := by
  intro p
  have hp_lim : Tendsto (fun k ↦ (p k : ℝ)) atTop (𝓝 1) := by
    dsimp only [p]
    simpa only [sub_zero, Function.comp_apply] using tendsto_const_nhds.sub
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
  have hnq_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - (p n : ℝ))) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))))
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hn_half : (1 / 2 : ℝ) * ((n + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
      push_cast; linarith [show (1 : ℝ) ≤ (n : ℝ) from by exact_mod_cast hn]
    have hrpow : ((n + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) =
        ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_one_add' h1.le (by norm_num)]; norm_num
    change (1 / 2 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) * (1 - (p n : ℝ))
    rw [show (1 - (p n : ℝ)) = ((n + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) by dsimp only [p]; ring,
      hrpow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hn_half (Real.rpow_nonneg h1.le _)
  exact tendstoInDistribution_stdRV_typeSolCount_of_tendsto_one p
    isPositive_threeAPMatrix isAbundant_threeAPMatrix ⟨0, by simp [mem_solSet]⟩
    (Finset.mem_singleton.mpr rfl)
    (fun P hP _ ↦ (Finset.mem_singleton.mp hP) ▸ bot_mem_posPartSet isPositive_threeAPMatrix)
    strictMono_id hp_lim hnq_lim

end Papers.arxiv_2111_03526
