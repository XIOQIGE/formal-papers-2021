module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thinh Quang Dinh, Diep N. Nguyen, Dinh Thai
   Hoang, Pham Tran Vu, Eryk Dutkiewicz, "Enabling Large-Scale Federated Learning over Wireless
   Edge Networks", arXiv:2109.10489 (v1), https://arxiv.org/abs/2109.10489. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_10489.RandomizedRounding

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6 Benchmarks, Joint Non-Vacuity, and Errata Counterexamples (`arXiv:2109.10489v1`)

Provides concrete intended-domain instantiations from Section 6 of Thinh Quang Dinh, Diep N.
Nguyen, Dinh Thai Hoang, Pham Tran Vu, and Eryk Dutkiewicz, *"Enabling Large-Scale Federated
Learning over Wireless Edge Networks"* (`arXiv:2109.10489v1`), together with compiling
counterexamples witnessing the necessity of the explicit boundary hypotheses in
`README.md#formalization-notes`:

- **Section 6 wireless edge FL network (`section6Network`)**: $M = 9$ edge nodes with fronthaul
  capacity $B^{\mathrm{fr}}_m = 1\text{ Gbps}$ ($125\text{ MB/s}$), backhaul capacity
  $B^{\mathrm{bk}}_m = 1\text{ Gbps}$ ($125\text{ MB/s}$), cloud downlink $W^d = 2\text{ Gbps}$
  ($250\text{ MB/s}$), and model sizes for VGG16 ($528\text{ MB}$), ResNet152 ($232\text{ MB}$),
  Xception ($88\text{ MB}$), and DenseNet121 ($33\text{ MB}$).
- **Joint non-vacuity witness (`section6_joint_nonvacuity_witness`)**: demonstrates that all
  hypotheses of Theorem 1, Lemma 1, Lemma 2, and Theorem 2 hold simultaneously on a concrete
  non-degenerate instance ($K = 18$ users, $M = 9$ edge nodes, Xception $D = 88\text{ MB}$).
- **Errata counterexamples (`README.md#formalization-notes`)**:
  1. `erratum1_literal_p3_unbounded_below`: Eqs. (19b)--(19c) (`camera_proof.tex`, lines 476--477)
     write upper bounds $\gamma_m \le D / B^{\mathrm{bk}}_m$ and $\gamma_m \le D \sum_k a_{km} /
     B^{\mathrm{bk}}_m$ without a lower bound or equality, allowing arbitrarily negative $y$ and
     collapsing to $\gamma_m = 0$ even under $\gamma_m \ge 0$.
  2. `erratum2_theorem2_unnormalized_fronthaul_counterexample`: omitting $D / B^{\mathrm{fr}}_m
     \le 1$ in Theorem 2 (`camera_proof.tex`, lines 522--525) violates the bound against
     $\mathrm{OPT}(\mathscr{P}_2)$ with probability strictly exceeding $M / K$ (and strictly
     violating the $1 - M / K$ success probability bound), even when $D / B^{\mathrm{bk}}_m \le
     y^\dagger$ holds everywhere.
  3. `erratum3_theorem2_vanishing_backhaul_counterexample`: omitting $D / B^{\mathrm{bk}}_m \le
     y^\dagger$ in Theorem 2 (`camera_proof.tex`, lines 522--525) violates the bound against
     $\mathrm{OPT}(\mathscr{P}_2)$ with probability strictly exceeding $M / K$ when fractional
     edge loads $\sum_k a^\dagger_{km} < 1$ scale down $\gamma^\dagger_m$ below
     $D / B^{\mathrm{bk}}_m$, even when $D / B^{\mathrm{fr}}_m \le 1$ holds everywhere.

## Main declarations

- `Papers.arxiv_2109_10489.section6Network`: concrete $M = 9$ edge-node network from Section 6.
- `Papers.arxiv_2109_10489.section6_resnet152_overhead_witness`,
  `Papers.arxiv_2109_10489.section6_model_sizes_unit_step`: Section 6 numerical instantiations.
- `Papers.arxiv_2109_10489.section6_joint_nonvacuity_witness`: simultaneous satisfiability of all
  main-theorem hypotheses on a non-degenerate $K = 18, M = 9$ network.
- `Papers.arxiv_2109_10489.erratum1_literal_p3_unbounded_below`,
  `Papers.arxiv_2109_10489.erratum2_theorem2_unnormalized_fronthaul_counterexample`,
  `Papers.arxiv_2109_10489.erratum3_theorem2_vanishing_backhaul_counterexample`: compiling
  counterexamples for the three discrepancies documented in `README.md#formalization-notes`.

## Source correspondence

- Section 6 (`camera_proof.tex`, lines 538--591): `section6Network`,
  `section6_resnet152_overhead_witness`, `section6_model_sizes_unit_step`.
- Section 5, Eqs. (19b)--(19c) (`camera_proof.tex`, lines 476--477):
  `erratum1_literal_p3_unbounded_below`.
- Section 5, Theorem 2 (`camera_proof.tex`, lines 522--525):
  `erratum2_theorem2_unnormalized_fronthaul_counterexample`,
  `erratum3_theorem2_vanishing_backhaul_counterexample`.
-/

public section

namespace Papers.arxiv_2109_10489

open MeasureTheory ProbabilityTheory Real Set

/-! ### Section 6: Concrete Benchmark Network and Joint Non-Vacuity Witness -/

section Section6Benchmarks

/-- Concrete `EdgeFLNetwork 9` instantiation matching Section 6 (`camera_proof.tex`,
lines 540--546) in consistent `MB` and `MB/s` units: `M = 9` edge nodes with
`B^{fr}_m = 1` Gbps (`125` MB/s), `B^{bk}_m = 1` Gbps (`125` MB/s), cloud downlink
`W^d = 2` Gbps (`250` MB/s), and model size `D > 0` MB. -/
noncomputable def section6Network (D : ℝ) (hD : 0 < D) : EdgeFLNetwork 9 where
  modelSize := D
  cloudDownlink := 250
  fronthaulCap := fun _ ↦ 125
  backhaulCap := fun _ ↦ 125
  modelSize_pos := hD
  cloudDownlink_pos := by norm_num
  fronthaulCap_pos := fun _ ↦ by norm_num
  backhaulCap_pos := fun _ ↦ by norm_num

/-- Model size projection of `section6Network`. -/
@[simp]
lemma section6Network_modelSize (D : ℝ) (hD : 0 < D) :
    (section6Network D hD).modelSize = D := by
  rfl

/-- Cloud downlink capacity projection of `section6Network`. -/
@[simp]
lemma section6Network_cloudDownlink (D : ℝ) (hD : 0 < D) :
    (section6Network D hD).cloudDownlink = 250 := by
  rfl

/-- Fronthaul capacity projection of `section6Network`. -/
@[simp]
lemma section6Network_fronthaulCap (D : ℝ) (hD : 0 < D) (m : Fin 9) :
    (section6Network D hD).fronthaulCap m = 125 := by
  rfl

/-- Backhaul capacity projection of `section6Network`. -/
@[simp]
lemma section6Network_backhaulCap (D : ℝ) (hD : 0 < D) (m : Fin 9) :
    (section6Network D hD).backhaulCap m = 125 := by
  rfl

/-- Verification of Section 6 cloud traffic, downlink latency, and computation reduction for
ResNet152 (`D = 232` MB, `K = 1000` users, `M = 9` edge nodes, `1 Gbps = 125 MB/s`,
`2 Gbps = 250 MB/s`): star traffic is `232000` MB (`232` GB) with per-model broadcast latency
`232 / 250 = 0.928` s (matching `928` s across `1000` users), while INA cloud traffic is at most
`9 * 232 = 2088` MB (`≤ 2.32` GB) and cloud aggregations drop from `1000` to at most `9`. -/
theorem section6_resnet152_overhead_witness :
    starCloudUplinkTraffic 1000 (section6Network 232 (by norm_num)) = 232000 ∧
    1000 * broadcastLatency (section6Network 232 (by norm_num)) = 928 ∧
    ∀ A : Matrix (Fin 1000) (Fin 9) ℝ,
      inaCloudUplinkTraffic (section6Network 232 (by norm_num)) A ≤ 2088 ∧
      inaCloudCompLoad A ≤ 9 := by
  refine ⟨by norm_num, by simp; norm_num, fun A ↦ ?_⟩
  have h1 := (theorem1_cloudUplinkTraffic_reduction (section6Network 232 (by norm_num)) A).1
  have h2 := (theorem1_cloudCompLoad_reduction A).1
  rw [section6Network_modelSize] at h1
  exact ⟨h1.trans (by norm_num), h2⟩

/-- Evaluation of the single-user fronthaul step size `D / B^{fr}_m` on `section6Network`
(`1 Gbps = 125 MB/s`) across all four Section 6 architectures: `Xception` (`88` MB) and
`DenseNet121` (`33` MB) satisfy `D / B^{fr}_m ≤ 1` in seconds, whereas `VGG16` (`528` MB) and
`ResNet152` (`232` MB) exceed `1` s. -/
theorem section6_model_sizes_unit_step :
    (∀ m : Fin 9, (section6Network 88 (by norm_num)).modelSize /
        (section6Network 88 (by norm_num)).fronthaulCap m ≤ 1) ∧
      (∀ m : Fin 9, (section6Network 33 (by norm_num)).modelSize /
        (section6Network 33 (by norm_num)).fronthaulCap m ≤ 1) ∧
      (∀ m : Fin 9, 1 < (section6Network 528 (by norm_num)).modelSize /
        (section6Network 528 (by norm_num)).fronthaulCap m) ∧
      (∀ m : Fin 9, 1 < (section6Network 232 (by norm_num)).modelSize /
        (section6Network 232 (by norm_num)).fronthaulCap m) := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩ <;> simp <;> norm_num

/-- **Joint Non-Vacuity Witness**: On `section6Network 88` (Xception, `M = 9`, `D = 88` MB,
`1 Gbps = 125 MB/s`) with `K = 18` users, uniform fractional LP solution `A^†_{km} = 1 / 9`,
`y^† = 264 / 125 = 2.112` s, and balanced binary assignment `A_star` placing two users at each edge
node, all hypotheses of Theorem 1 (all `9` edge nodes active), Lemma 1, Lemma 2 (`IsOptimalP2` and
`IsOptimalP1`), and Theorem 2 (`IsOptimalP4`, `D / B^{fr}_m ≤ 1`, `D / B^{bk}_m ≤ y^†`, and
`0 < 1 - M / K`) hold simultaneously. -/
theorem section6_joint_nonvacuity_witness :
    let net := section6Network 88 (by norm_num)
    let A_dag : Matrix (Fin 18) (Fin 9) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ) / 9
    let γ_dag : Fin 9 → ℝ := fractionalBackhaulLatency net A_dag
    let y_dag : ℝ := 264 / 125
    let assign_star : Fin 18 → Fin 9 := fun k ↦ ⟨k.val / 2, by omega⟩
    let A_star : Matrix (Fin 18) (Fin 9) ℝ := assocMatrixOfAssign assign_star
    IsOptimalP4 net y_dag γ_dag A_dag ∧
      IsOptimalP2 net A_star ∧
      IsOptimalP1 net A_star (equalRateAlloc net A_star) ∧
      (∀ m : Fin 9, (assocUsers A_star m).Nonempty) ∧
      reducedTotalLatency net A_star = y_dag ∧
      (∀ m : Fin 9, net.modelSize / net.fronthaulCap m ≤ 1) ∧
      (∀ m : Fin 9, net.modelSize / net.backhaulCap m ≤ y_dag) ∧
      0 < 1 - (9 : ℝ) / (18 : ℝ) := by
  dsimp only
  set net := section6Network 88 (by norm_num)
  set A_dag : Matrix (Fin 18) (Fin 9) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ) / 9
  set γ_dag : Fin 9 → ℝ := fractionalBackhaulLatency net A_dag
  set y_dag : ℝ := 264 / 125
  set assign_star : Fin 18 → Fin 9 := fun k ↦ ⟨k.val / 2, by omega⟩
  set A_star : Matrix (Fin 18) (Fin 9) ℝ := assocMatrixOfAssign assign_star
  have hcol : ∀ m : Fin 9, (∑ k : Fin 18, A_dag k m) = 2 := by
    intro m
    simp only [A_dag, Matrix.of_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    norm_num
  have hγ : ∀ m : Fin 9, γ_dag m = 88 / 125 := by
    intro m
    simp only [γ_dag, fractionalBackhaulLatency_def, hcol m, net, section6Network_modelSize,
      section6Network_backhaulCap]
    norm_num
  have hp4_opt : IsOptimalP4 net y_dag γ_dag A_dag := by
    simp only [isOptimalP4_iff, isFeasibleP4_iff, isFractionalAssocMatrix_iff]
    refine ⟨⟨⟨fun _ _ ↦ by simp [A_dag]; norm_num, fun _ ↦ ?_⟩, fun _ ↦ rfl, fun m ↦ ?_⟩,
        fun y γ A hP4 ↦ ?_⟩
    · simp only [A_dag, Matrix.of_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      norm_num
    · rw [hγ m, hcol m]
      simp only [net, section6Network_modelSize, section6Network_fronthaulCap, y_dag]
      norm_num
    · have hsum_all : (∑ m : Fin 9, ∑ k : Fin 18, A k m) = 18 := by
        rw [Finset.sum_comm]
        simp_rw [hP4.1.2]
        simp
      have hex_m : ∃ m : Fin 9, 2 ≤ ∑ k : Fin 18, A k m := by
        by_contra hall
        push Not at hall
        have hlt : ∑ m : Fin 9, ∑ k : Fin 18, A k m < ∑ _m : Fin 9, (2 : ℝ) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun m _ ↦ hall m
        simp at hlt
        linarith
      obtain ⟨m₀, hm₀⟩ := hex_m
      have h1 := hP4.2.2 m₀
      rw [hP4.2.1 m₀, fractionalBackhaulLatency_def] at h1
      simp only [net, section6Network_modelSize, section6Network_fronthaulCap,
        section6Network_backhaulCap] at h1
      have hbk_m : (88 : ℝ) / 125 ≤ min (88 / 125) (88 * (∑ k : Fin 18, A k m₀) / 125) := by
        refine le_min (by norm_num) ?_
        linarith
      dsimp only [y_dag]
      linarith
  have hstar_bin : IsAssocMatrix A_star := isAssocMatrix_assocMatrixOfAssign assign_star
  have hstar_ge2 : ∀ m : Fin 9, 2 ≤ (assocUsers A_star m).card := by
    intro m
    let k₀ : Fin 18 := ⟨2 * m.val, by omega⟩
    let k₁ : Fin 18 := ⟨2 * m.val + 1, by omega⟩
    have hk₀ : k₀ ∈ assocUsers A_star m := by
      simp only [A_star, assocUsers_assocMatrixOfAssign, Finset.mem_filter, Finset.mem_univ,
        true_and, assign_star, k₀, Fin.ext_iff]
      omega
    have hk₁ : k₁ ∈ assocUsers A_star m := by
      simp only [A_star, assocUsers_assocMatrixOfAssign, Finset.mem_filter, Finset.mem_univ,
        true_and, assign_star, k₁, Fin.ext_iff]
      omega
    have hne : k₀ ≠ k₁ := by
      simp only [ne_eq, k₀, k₁, Fin.ext_iff]
      omega
    exact Finset.one_lt_card.mpr ⟨k₀, hk₀, k₁, hk₁, hne⟩
  have hstar_card : ∀ m : Fin 9, (assocUsers A_star m).card = 2 := by
    have hsum : ∑ m : Fin 9, (assocUsers A_star m).card = 18 :=
      (biUnion_assocUsers_and_sum_card hstar_bin).2
    intro m
    by_contra hne2
    have hgt2 : 2 < (assocUsers A_star m).card := lt_of_le_of_ne (hstar_ge2 m) (Ne.symm hne2)
    have hsum_gt : ∑ _j : Fin 9, 2 < ∑ j : Fin 9, (assocUsers A_star j).card :=
      Finset.sum_lt_sum (fun j _ ↦ hstar_ge2 j) ⟨m, Finset.mem_univ m, hgt2⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum_gt
    omega
  have hstar_ne : ∀ m : Fin 9, (assocUsers A_star m).Nonempty := fun m ↦
    Finset.card_pos.mp (by rw [hstar_card m]; omega)
  have hstar_lat : reducedTotalLatency net A_star = y_dag := by
    rw [reducedTotalLatency_def]
    split_ifs with hM
    · apply le_antisymm
      · refine Finset.sup'_le _ _ fun m _ ↦ ?_
        rw [reducedEnLatency_apply, enBackhaulLatencyINC_apply, hstar_card m]
        simp only [net, section6Network_modelSize, section6Network_fronthaulCap,
          section6Network_backhaulCap, y_dag]
        norm_num
      · refine le_trans ?_
          (Finset.le_sup' (reducedEnLatency net A_star) (Finset.mem_univ (0 : Fin 9)))
        rw [reducedEnLatency_apply, enBackhaulLatencyINC_apply, hstar_card 0]
        simp only [net, section6Network_modelSize, section6Network_fronthaulCap,
          section6Network_backhaulCap, y_dag]
        norm_num
    · exact (hM Finset.univ_nonempty).elim
  have hp2_opt : IsOptimalP2 net A_star := by
    rw [isOptimalP2_iff]
    refine ⟨hstar_bin, fun A hA ↦ ?_⟩
    rw [hstar_lat]
    exact p4_lower_bound_of_p2 net hp4_opt hA
  exact ⟨hp4_opt, hp2_opt, (lemma2_optimal_P1_of_optimal_P2 net hp2_opt).1, hstar_ne, hstar_lat,
    fun _ ↦ by simp [net]; norm_num, fun _ ↦ by simp [net, y_dag]; norm_num, by norm_num⟩

end Section6Benchmarks

/-! ### Compiling Counterexamples for `README.md#formalization-notes` Discrepancies -/

section ErrataCounterexamples

private noncomputable def cexAssocMatrix : Matrix (Fin 10) (Fin 6) ℝ :=
  Matrix.of fun _ m ↦ if m.val < 5 then 11 / 500 else 89 / 100

private lemma isFractionalAssocMatrix_cex : IsFractionalAssocMatrix cexAssocMatrix := by
  rw [isFractionalAssocMatrix_iff]
  refine ⟨fun _ m ↦ ?_, fun _ ↦ ?_⟩
  · simp only [cexAssocMatrix, Matrix.of_apply]
    split_ifs <;> norm_num
  · simp only [cexAssocMatrix, Matrix.of_apply, Fin.sum_univ_six, Fin.val_zero, Fin.val_one,
      Fin.val_two]
    norm_num

private lemma cexAssocMatrix_colSum_lt (m : Fin 6) (hm : m.val < 5) :
    (∑ k : Fin 10, cexAssocMatrix k m) = 11 / 50 := by
  simp only [cexAssocMatrix, Matrix.of_apply, hm, ↓reduceIte, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  norm_num

private lemma cexAssocMatrix_colSum_last :
    (∑ k : Fin 10, cexAssocMatrix k 5) = 89 / 10 := by
  simp only [cexAssocMatrix, Matrix.of_apply, show ¬ ((5 : Fin 6).val < 5) by decide, ↓reduceIte,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

private lemma log_ten_lt_four : Real.log 10 < 4 := by
  have h2e : (2 : ℝ) < Real.exp 1 :=
    lt_of_le_of_lt (by norm_num) (Real.add_one_lt_exp one_ne_zero)
  have h10 : (10 : ℝ) < Real.exp 4 := by
    have hpow : (2 : ℝ) ^ (4 : ℕ) < Real.exp 1 ^ (4 : ℕ) := by gcongr
    rw [← Real.exp_nat_mul] at hpow
    norm_num at hpow ⊢
    exact lt_trans (by norm_num) hpow
  exact (Real.log_lt_log (by norm_num) h10).trans_eq (Real.log_exp 4)

private lemma cex_singleton_measure_lt :
    (algRoundingMeasure cexAssocMatrix).real {fun _ : Fin 10 ↦ (5 : Fin 6)} <
      1 - (6 : ℝ) / (10 : ℝ) := by
  have : ∀ k : Fin 10, IsProbabilityMeasure (rowCatMeasure cexAssocMatrix k) :=
    isProbabilityMeasure_rowCatMeasure isFractionalAssocMatrix_cex
  let a₀ : Fin 10 → Fin 6 := fun _ ↦ 5
  have hpi : ({a₀} : Set (Fin 10 → Fin 6)) =
      Set.univ.pi fun k : Fin 10 ↦ ({a₀ k} : Set (Fin 6)) := by
    ext ω
    simp [funext_iff]
  have hmeas : (algRoundingMeasure cexAssocMatrix).real {a₀} = ((89 : ℝ) / 100) ^ 10 := by
    rw [measureReal_def, algRoundingMeasure_def, hpi, Measure.pi_pi]
    have hprod : ∏ k : Fin 10, rowCatMeasure cexAssocMatrix k {a₀ k} =
        ENNReal.ofReal (((89 : ℝ) / 100) ^ 10) := by
      have hterm : ∀ k : Fin 10, rowCatMeasure cexAssocMatrix k {a₀ k} =
          ENNReal.ofReal ((89 : ℝ) / 100) := fun k ↦ by
        rw [rowCatMeasure_singleton]
        simp [a₀, cexAssocMatrix]
      simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 89 / 100)]
    rw [hprod, ENNReal.toReal_ofReal (by positivity)]
  rw [show ({fun _ : Fin 10 ↦ (5 : Fin 6)} : Set (Fin 10 → Fin 6)) = {a₀} from rfl, hmeas]
  norm_num

private lemma exists_colSum_gt_of_isFractionalAssocMatrix {A : Matrix (Fin 10) (Fin 6) ℝ}
    (hA : IsFractionalAssocMatrix A) (hx : ∑ k : Fin 10, A k 5 < 89 / 10) :
    ∃ m : Fin 6, m.val < 5 ∧ 11 / 50 < ∑ k : Fin 10, A k m := by
  have hA' := (isFractionalAssocMatrix_iff A).mp hA
  have hsum_all : (∑ m : Fin 6, ∑ k : Fin 10, A k m) = 10 := by
    rw [Finset.sum_comm]
    simp_rw [hA'.2]
    simp
  let S : Finset (Fin 6) := Finset.univ.filter fun m : Fin 6 ↦ m.val < 5
  have hsplit : (∑ m : Fin 6, ∑ k : Fin 10, A k m) =
      (∑ m ∈ S, ∑ k : Fin 10, A k m) + ∑ k : Fin 10, A k 5 := by
    have hS : (Finset.univ : Finset (Fin 6)) = insert 5 S := by
      ext m
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff, S]
      omega
    have hnot : (5 : Fin 6) ∉ S := by simp [S]
    rw [hS, Finset.sum_insert hnot, add_comm]
  have hS_gt : 11 / 10 < ∑ m ∈ S, ∑ k : Fin 10, A k m := by linarith
  have hScard : S.card = 5 := by decide
  by_contra hall
  push Not at hall
  have hle : ∑ m ∈ S, ∑ k : Fin 10, A k m ≤ ∑ _m ∈ S, ((11 : ℝ) / 50) :=
    Finset.sum_le_sum fun m hm ↦ hall m (Finset.mem_filter.mp hm).2
  rw [Finset.sum_const, hScard, nsmul_eq_mul] at hle
  linarith

private lemma exists_lt_five_nonempty_of_ne_const {ω : Fin 10 → Fin 6}
    (hω : ω ≠ fun _ ↦ 5) :
    ∃ m : Fin 6, m.val < 5 ∧ (assocUsers (algAssocMatrix ω) m).Nonempty := by
  have hex : ∃ k : Fin 10, ω k ≠ 5 := by
    by_contra hall
    push Not at hall
    exact hω (funext hall)
  obtain ⟨k, hk⟩ := hex
  refine ⟨ω k, by omega, ⟨k, ?_⟩⟩
  rw [algAssocMatrix_def, assocUsers_assocMatrixOfAssign]
  simp

private lemma isAssocMatrix_col_nonempty_or_last {A : Matrix (Fin 10) (Fin 6) ℝ}
    (hA : IsAssocMatrix A) :
    (∃ m : Fin 6, m.val < 5 ∧ 1 ≤ (assocUsers A m).card) ∨ (assocUsers A 5).card = 10 := by
  by_cases hex : ∃ m : Fin 6, m.val < 5 ∧ (assocUsers A m).Nonempty
  · obtain ⟨m, hm, hne⟩ := hex
    exact Or.inl ⟨m, hm, Finset.card_pos.mpr hne⟩
  · push Not at hex
    right
    have hzero : ∀ m : Fin 6, m.val < 5 → (assocUsers A m).card = 0 := fun m hm ↦
      Finset.card_eq_zero.mpr (hex m hm)
    have hsum := (biUnion_assocUsers_and_sum_card hA).2
    rw [Fin.sum_univ_six, hzero 0 (by decide), hzero 1 (by decide), hzero 2 (by decide),
      hzero 3 (by decide), hzero 4 (by decide)] at hsum
    omega

/-- **Erratum 1 Counterexample (`camera_proof.tex`, lines 476--477)**: if $\mathscr{P}_3$ replaces
$\gamma_m = \min\{D / B^{\mathrm{bk}}_m, D \sum_k a_{km} / B^{\mathrm{bk}}_m\}$ with the two
upper-bound inequalities $\gamma_m \le D / B^{\mathrm{bk}}_m$ and
$\gamma_m \le D \sum_k a_{km} / B^{\mathrm{bk}}_m$ (Eqs. (19b)--(19c)), then arbitrarily negative
objective values (such as `y = -1`) are feasible even on a unit-capacity network (`K = 1, M = 1,
D = 1, B^{fr}_0 = 1, B^{bk}_0 = 1`), and even under an implicit nonnegativity constraint `0 ≤ γ_m`
the minimum collapses to `γ_0 = 0, y = 1 < 2 = reducedTotalLatency net A`. -/
theorem erratum1_literal_p3_unbounded_below :
    let net : EdgeFLNetwork 1 := {
      modelSize := 1
      cloudDownlink := 1
      fronthaulCap := fun _ ↦ 1
      backhaulCap := fun _ ↦ 1
      modelSize_pos := zero_lt_one
      cloudDownlink_pos := zero_lt_one
      fronthaulCap_pos := fun _ ↦ zero_lt_one
      backhaulCap_pos := fun _ ↦ zero_lt_one
    }
    let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let γ : Fin 1 → ℝ := fun _ ↦ -2
    let y : ℝ := -1
    let γ_nn : Fin 1 → ℝ := fun _ ↦ 0
    let y_nn : ℝ := 1
    IsAssocMatrix A ∧
      reducedTotalLatency net A = 2 ∧
      (∀ m : Fin 1, net.modelSize * (∑ k : Fin 1, A k m) / net.fronthaulCap m + γ m ≤ y) ∧
      (∀ m : Fin 1, γ m ≤ net.modelSize / net.backhaulCap m) ∧
      (∀ m : Fin 1, γ m ≤ net.modelSize * (∑ k : Fin 1, A k m) / net.backhaulCap m) ∧
      y < 0 ∧
      (∀ m : Fin 1, 0 ≤ γ_nn m) ∧
      (∀ m : Fin 1, net.modelSize * (∑ k : Fin 1, A k m) / net.fronthaulCap m + γ_nn m ≤ y_nn) ∧
      (∀ m : Fin 1, γ_nn m ≤ net.modelSize / net.backhaulCap m) ∧
      (∀ m : Fin 1, γ_nn m ≤ net.modelSize * (∑ k : Fin 1, A k m) / net.backhaulCap m) ∧
      y_nn < reducedTotalLatency net A := by
  dsimp only
  set net : EdgeFLNetwork 1 := {
    modelSize := 1
    cloudDownlink := 1
    fronthaulCap := fun _ ↦ 1
    backhaulCap := fun _ ↦ 1
    modelSize_pos := zero_lt_one
    cloudDownlink_pos := zero_lt_one
    fronthaulCap_pos := fun _ ↦ zero_lt_one
    backhaulCap_pos := fun _ ↦ zero_lt_one
  }
  set A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  have hA : IsAssocMatrix A := (isAssocMatrix_iff A).mpr ⟨fun _ _ ↦ Or.inr rfl, fun _ ↦ by simp [A]⟩
  have hlat : reducedTotalLatency net A = 2 := by
    have hcard : (assocUsers A 0).card = 1 := by
      have h : (∑ k : Fin 1, A k 0) = ((assocUsers A 0).card : ℝ) :=
        colSum_eq_card_assocUsers hA 0
      simp only [A, Matrix.of_apply, Fin.sum_univ_one] at h
      exact_mod_cast h.symm
    have hm0 : reducedEnLatency net A 0 = 2 := by
      rw [reducedEnLatency_apply, enBackhaulLatencyINC_apply, hcard]
      simp only [net]
      norm_num
    apply le_antisymm
    · rw [reducedTotalLatency_le_iff net A (by norm_num)]
      intro m
      rw [Fin.eq_zero m, hm0]
    · rw [reducedTotalLatency_def]
      split_ifs with hM
      · exact hm0.symm.le.trans
          (Finset.le_sup' (reducedEnLatency net A) (Finset.mem_univ (0 : Fin 1)))
      · exact (hM Finset.univ_nonempty).elim
  refine ⟨hA, hlat, fun _ ↦ by simp [A]; norm_num, fun _ ↦ by norm_num,
    fun _ ↦ by simp [A]; norm_num, by norm_num, fun _ ↦ le_rfl,
    fun _ ↦ by simp [A], fun _ ↦ by norm_num,
    fun _ ↦ by simp [A], by rw [hlat]; norm_num⟩

/-- **Erratum 2 Counterexample (`camera_proof.tex`, lines 522--525)**: omitting the unit-step
normalization `D / B^{fr}_m ≤ 1` in Theorem 2 violates the approximation bound against
`OPT(P_2)` with probability strictly exceeding `M / K`, even when `D / B^{bk}_m ≤ y^†` holds
for every edge node. For `K = 10, M = 6, D = 440, B^{fr}_{0..4} = 1, B^{fr}_5 = 44,
B^{bk}_m = 44`, the LP optimum is `y^† = 99` (with `D / B^{bk}_m = 10 ≤ 99`), the binary
optimum is `OPT(P_2) = 110`, and `(2 * ln 10 / y^† + 3) * OPT(P_2) < 450`, so any assignment
using an edge node `m < 5` exceeds the bound; consequently the probability that Algorithm 1
meets the Theorem 2 bound is at most `(89 / 100)^10 < 2 / 5 = 1 - M / K`. -/
theorem erratum2_theorem2_unnormalized_fronthaul_counterexample :
    let net : EdgeFLNetwork 6 := {
      modelSize := 440
      cloudDownlink := 440
      fronthaulCap := fun m ↦ if m.val < 5 then 1 else 44
      backhaulCap := fun _ ↦ 44
      modelSize_pos := by norm_num
      cloudDownlink_pos := by norm_num
      fronthaulCap_pos := fun m ↦ by split_ifs <;> norm_num
      backhaulCap_pos := fun _ ↦ by norm_num
    }
    let A_dag : Matrix (Fin 10) (Fin 6) ℝ :=
      Matrix.of fun _ m ↦ if m.val < 5 then (11 : ℝ) / 500 else 89 / 100
    let γ_dag : Fin 6 → ℝ := fractionalBackhaulLatency net A_dag
    let y_dag : ℝ := 99
    let A_star : Matrix (Fin 10) (Fin 6) ℝ := assocMatrixOfAssign fun _ ↦ 5
    IsOptimalP4 net y_dag γ_dag A_dag ∧
      IsOptimalP2 net A_star ∧
      reducedTotalLatency net A_star = 110 ∧
      (∀ m : Fin 6, net.modelSize / net.backhaulCap m ≤ y_dag) ∧
      (∃ m : Fin 6, 1 < net.modelSize / net.fronthaulCap m) ∧
      0 < 1 - (6 : ℝ) / (10 : ℝ) ∧
      (algRoundingMeasure A_dag).real
        {ω | totalUplinkLatencyINC net (algAssocMatrix ω) (algRateMatrix net ω) ≤
          (2 * Real.log 10 / y_dag + 3) * reducedTotalLatency net A_star} <
        1 - (6 : ℝ) / (10 : ℝ) := by
  dsimp only
  set net : EdgeFLNetwork 6 := {
    modelSize := 440
    cloudDownlink := 440
    fronthaulCap := fun m ↦ if m.val < 5 then 1 else 44
    backhaulCap := fun _ ↦ 44
    modelSize_pos := by norm_num
    cloudDownlink_pos := by norm_num
    fronthaulCap_pos := fun m ↦ by split_ifs <;> norm_num
    backhaulCap_pos := fun _ ↦ by norm_num
  }
  have hAdag_eq :
      (Matrix.of fun (_ : Fin 10) (m : Fin 6) ↦
        if m.val < 5 then (11 : ℝ) / 500 else 89 / 100) = cexAssocMatrix := rfl
  rw [hAdag_eq]
  set A_dag : Matrix (Fin 10) (Fin 6) ℝ := cexAssocMatrix
  set γ_dag : Fin 6 → ℝ := fractionalBackhaulLatency net A_dag
  set y_dag : ℝ := 99
  set A_star : Matrix (Fin 10) (Fin 6) ℝ := assocMatrixOfAssign fun _ ↦ 5
  have hp4 : IsOptimalP4 net y_dag γ_dag A_dag := by
    rw [isOptimalP4_iff, isFeasibleP4_iff]
    refine ⟨⟨isFractionalAssocMatrix_cex, fun _ ↦ rfl, fun m ↦ ?_⟩, fun y γ A hP4 ↦ ?_⟩
    · by_cases hm : m.val < 5
      · rw [show γ_dag m = fractionalBackhaulLatency net A_dag m from rfl,
          fractionalBackhaulLatency_def, cexAssocMatrix_colSum_lt m hm]
        simp only [net, hm, ↓reduceIte, y_dag]
        norm_num
      · have hm5 : m = 5 := Fin.ext (by omega)
        subst hm5
        rw [show γ_dag 5 = fractionalBackhaulLatency net A_dag 5 from rfl,
          fractionalBackhaulLatency_def, cexAssocMatrix_colSum_last]
        simp only [net, show ¬ ((5 : Fin 6).val < 5) by decide, ↓reduceIte, y_dag]
        norm_num
    · have hP4' := (isFeasibleP4_iff net y γ A).mp hP4
      by_cases hx : 89 / 10 ≤ ∑ k : Fin 10, A k 5
      · have h1 := hP4'.2.2 5
        rw [hP4'.2.1 5, fractionalBackhaulLatency_def] at h1
        simp only [net, show ¬ ((5 : Fin 6).val < 5) by decide, ↓reduceIte] at h1
        have hbk5 : (10 : ℝ) ≤ min (440 / 44) (440 * (∑ k : Fin 10, A k 5) / 44) := by
          refine le_min (by norm_num) ?_
          linarith
        dsimp only [y_dag]
        linarith
      · push Not at hx
        obtain ⟨m₀, hm₀, hs⟩ := exists_colSum_gt_of_isFractionalAssocMatrix hP4'.1 hx
        have h1 := hP4'.2.2 m₀
        rw [hP4'.2.1 m₀, fractionalBackhaulLatency_def] at h1
        simp only [net, hm₀, ↓reduceIte] at h1
        set s : ℝ := ∑ k : Fin 10, A k m₀
        have hmin : (450 : ℝ) * (11 / 50) ≤ 440 * s / 1 + min (440 / 44) (440 * s / 44) := by
          rcases le_or_gt 1 s with hs1 | hs1
          · have hle1 : (10 : ℝ) ≤ min (440 / 44) (440 * s / 44) :=
              le_min (by norm_num) (by linarith)
            linarith
          · have hle2 : 10 * s ≤ min (440 / 44) (440 * s / 44) :=
              le_min (by linarith) (by linarith)
            linarith
        dsimp only [y_dag]
        linarith
  have hstar_lat : reducedTotalLatency net A_star = 110 := by
    have h0 : ∀ m : Fin 6, m.val < 5 → (assocUsers A_star m).card = 0 := fun m hm ↦ by
      rw [assocUsers_assocMatrixOfAssign]
      have hemp : (Finset.univ.filter fun _ : Fin 10 ↦ (5 : Fin 6) = m) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro _ _ h5
        omega
      rw [hemp, Finset.card_empty]
    have h5 : (assocUsers A_star 5).card = 10 := by
      rw [assocUsers_assocMatrixOfAssign]
      simp
    rw [reducedTotalLatency_def]
    split_ifs with hM
    · apply le_antisymm
      · refine Finset.sup'_le _ _ fun m _ ↦ ?_
        by_cases hm : m.val < 5
        · rw [reducedEnLatency_apply, enBackhaulLatencyINC_apply, h0 m hm]
          simp only [net, Nat.cast_zero, mul_zero, zero_div]
          norm_num
        · have hm5 : m = 5 := Fin.ext (by omega)
          subst hm5
          rw [reducedEnLatency_apply, enBackhaulLatencyINC_apply, h5]
          simp only [net, show ¬ ((5 : Fin 6).val < 5) by decide, ↓reduceIte]
          norm_num
      · refine le_trans ?_
          (Finset.le_sup' (reducedEnLatency net A_star) (Finset.mem_univ (5 : Fin 6)))
        rw [reducedEnLatency_apply, enBackhaulLatencyINC_apply, h5]
        simp only [net, show ¬ ((5 : Fin 6).val < 5) by decide, ↓reduceIte]
        norm_num
    · exact (hM Finset.univ_nonempty).elim
  have hp2 : IsOptimalP2 net A_star := by
    rw [isOptimalP2_iff]
    refine ⟨isAssocMatrix_assocMatrixOfAssign _, fun A hA ↦ ?_⟩
    rw [hstar_lat, reducedTotalLatency_def]
    split_ifs with hM
    · rcases isAssocMatrix_col_nonempty_or_last hA with ⟨m₀, hm₀, hc⟩ | hc5
      · refine le_trans ?_ (Finset.le_sup' (reducedEnLatency net A) (Finset.mem_univ m₀))
        have hcr : (1 : ℝ) ≤ ((assocUsers A m₀).card : ℝ) := by exact_mod_cast hc
        rw [reducedEnLatency_apply, enBackhaulLatencyINC_apply]
        simp only [net, hm₀, ↓reduceIte]
        have hmin : (10 : ℝ) ≤ min (440 / 44) (440 * ((assocUsers A m₀).card : ℝ) / 44) :=
          le_min (by norm_num) (by linarith)
        linarith
      · refine le_trans ?_ (Finset.le_sup' (reducedEnLatency net A) (Finset.mem_univ (5 : Fin 6)))
        rw [reducedEnLatency_apply, enBackhaulLatencyINC_apply, hc5]
        simp only [net, show ¬ ((5 : Fin 6).val < 5) by decide, ↓reduceIte]
        norm_num
    · exact (hM Finset.univ_nonempty).elim
  have hsub : {ω : Fin 10 → Fin 6 |
      totalUplinkLatencyINC net (algAssocMatrix ω) (algRateMatrix net ω) ≤
        (2 * Real.log 10 / y_dag + 3) * reducedTotalLatency net A_star} ⊆
      {fun _ : Fin 10 ↦ (5 : Fin 6)} := by
    intro ω hω
    by_contra hne
    obtain ⟨m₀, hm₀, hne₀⟩ := exists_lt_five_nonempty_of_ne_const hne
    have hlat_ge : (450 : ℝ) ≤
        totalUplinkLatencyINC net (algAssocMatrix ω) (algRateMatrix net ω) := by
      rw [algRateMatrix_def, totalUplinkLatencyINC_equalRateAlloc, reducedTotalLatency_def]
      split_ifs with hM
      · refine le_trans ?_ (Finset.le_sup' (reducedEnLatency net (algAssocMatrix ω))
          (Finset.mem_univ m₀))
        have hc : (1 : ℝ) ≤ ((assocUsers (algAssocMatrix ω) m₀).card : ℝ) := by
          exact_mod_cast Finset.card_pos.mpr hne₀
        rw [reducedEnLatency_apply, enBackhaulLatencyINC_apply]
        simp only [net, hm₀, ↓reduceIte]
        have hmin : (10 : ℝ) ≤
            min (440 / 44) (440 * ((assocUsers (algAssocMatrix ω) m₀).card : ℝ) / 44) :=
          le_min (by norm_num) (by linarith)
        linarith
      · exact (hM Finset.univ_nonempty).elim
    have hlog := log_ten_lt_four
    have hrhs_lt : (2 * Real.log 10 / y_dag + 3) * reducedTotalLatency net A_star < 450 := by
      rw [hstar_lat]
      dsimp only [y_dag]
      linarith
    simp only [Set.mem_ofPred_eq] at hω
    linarith
  have : IsProbabilityMeasure (algRoundingMeasure A_dag) :=
    isProbabilityMeasure_algRoundingMeasure isFractionalAssocMatrix_cex
  have hprob_lt : (algRoundingMeasure A_dag).real
      {ω | totalUplinkLatencyINC net (algAssocMatrix ω) (algRateMatrix net ω) ≤
        (2 * Real.log 10 / y_dag + 3) * reducedTotalLatency net A_star} <
      1 - (6 : ℝ) / (10 : ℝ) :=
    (measureReal_mono hsub).trans_lt cex_singleton_measure_lt
  exact ⟨hp4, hp2, hstar_lat, fun _ ↦ by norm_num [y_dag],
    ⟨0, by norm_num⟩, by norm_num, hprob_lt⟩

/-- **Erratum 3 Counterexample (`camera_proof.tex`, lines 522--525)**: omitting the backhaul scale
condition `D / B^{bk}_m ≤ y^†` in Theorem 2 violates the approximation bound against `OPT(P_2)`
with probability strictly exceeding `M / K`, even when `D / B^{fr}_m ≤ 1` holds for every edge node.
For `K = 10, M = 6, D = 1, B^{fr}_m = 1, B^{bk}_{0..4} = 1 / 44, B^{bk}_5 = 1`, the LP optimum is
`y^† = 99 / 10` (with `D / B^{fr}_m = 1 ≤ 1`), the binary optimum is `OPT(P_2) = 11`, and
`(2 * ln 10 / y^† + 3) * OPT(P_2) < 45`, so any assignment using an edge node `m < 5` exceeds
the bound; consequently the probability that Algorithm 1 meets the Theorem 2 bound is at most
`(89 / 100)^10 < 2 / 5 = 1 - M / K`. -/
theorem erratum3_theorem2_vanishing_backhaul_counterexample :
    let net : EdgeFLNetwork 6 := {
      modelSize := 1
      cloudDownlink := 1
      fronthaulCap := fun _ ↦ 1
      backhaulCap := fun m ↦ if m.val < 5 then (1 : ℝ) / 44 else 1
      modelSize_pos := zero_lt_one
      cloudDownlink_pos := zero_lt_one
      fronthaulCap_pos := fun _ ↦ zero_lt_one
      backhaulCap_pos := fun m ↦ by split_ifs <;> norm_num
    }
    let A_dag : Matrix (Fin 10) (Fin 6) ℝ :=
      Matrix.of fun _ m ↦ if m.val < 5 then (11 : ℝ) / 500 else 89 / 100
    let γ_dag : Fin 6 → ℝ := fractionalBackhaulLatency net A_dag
    let y_dag : ℝ := 99 / 10
    let A_star : Matrix (Fin 10) (Fin 6) ℝ := assocMatrixOfAssign fun _ ↦ 5
    IsOptimalP4 net y_dag γ_dag A_dag ∧
      IsOptimalP2 net A_star ∧
      reducedTotalLatency net A_star = 11 ∧
      (∀ m : Fin 6, net.modelSize / net.fronthaulCap m ≤ 1) ∧
      (∃ m : Fin 6, y_dag < net.modelSize / net.backhaulCap m) ∧
      0 < 1 - (6 : ℝ) / (10 : ℝ) ∧
      (algRoundingMeasure A_dag).real
        {ω | totalUplinkLatencyINC net (algAssocMatrix ω) (algRateMatrix net ω) ≤
          (2 * Real.log 10 / y_dag + 3) * reducedTotalLatency net A_star} <
        1 - (6 : ℝ) / (10 : ℝ) := by
  dsimp only
  set net : EdgeFLNetwork 6 := {
    modelSize := 1
    cloudDownlink := 1
    fronthaulCap := fun _ ↦ 1
    backhaulCap := fun m ↦ if m.val < 5 then (1 : ℝ) / 44 else 1
    modelSize_pos := zero_lt_one
    cloudDownlink_pos := zero_lt_one
    fronthaulCap_pos := fun _ ↦ zero_lt_one
    backhaulCap_pos := fun m ↦ by split_ifs <;> norm_num
  }
  have hAdag_eq :
      (Matrix.of fun (_ : Fin 10) (m : Fin 6) ↦
        if m.val < 5 then (11 : ℝ) / 500 else 89 / 100) = cexAssocMatrix := rfl
  rw [hAdag_eq]
  set A_dag : Matrix (Fin 10) (Fin 6) ℝ := cexAssocMatrix
  set γ_dag : Fin 6 → ℝ := fractionalBackhaulLatency net A_dag
  set y_dag : ℝ := 99 / 10
  set A_star : Matrix (Fin 10) (Fin 6) ℝ := assocMatrixOfAssign fun _ ↦ 5
  have hp4 : IsOptimalP4 net y_dag γ_dag A_dag := by
    rw [isOptimalP4_iff, isFeasibleP4_iff]
    refine ⟨⟨isFractionalAssocMatrix_cex, fun _ ↦ rfl, fun m ↦ ?_⟩, fun y γ A hP4 ↦ ?_⟩
    · by_cases hm : m.val < 5
      · rw [show γ_dag m = fractionalBackhaulLatency net A_dag m from rfl,
          fractionalBackhaulLatency_def, cexAssocMatrix_colSum_lt m hm]
        simp only [net, hm, ↓reduceIte, y_dag]
        norm_num
      · have hm5 : m = 5 := Fin.ext (by omega)
        subst hm5
        rw [show γ_dag 5 = fractionalBackhaulLatency net A_dag 5 from rfl,
          fractionalBackhaulLatency_def, cexAssocMatrix_colSum_last]
        simp only [net, show ¬ ((5 : Fin 6).val < 5) by decide, ↓reduceIte, y_dag]
        norm_num
    · have hP4' := (isFeasibleP4_iff net y γ A).mp hP4
      by_cases hx : 89 / 10 ≤ ∑ k : Fin 10, A k 5
      · have h1 := hP4'.2.2 5
        rw [hP4'.2.1 5, fractionalBackhaulLatency_def] at h1
        simp only [net, show ¬ ((5 : Fin 6).val < 5) by decide, ↓reduceIte] at h1
        have hbk5 : (1 : ℝ) ≤ min (1 / 1) (1 * (∑ k : Fin 10, A k 5) / 1) := by
          refine le_min (by norm_num) ?_
          linarith
        dsimp only [y_dag]
        linarith
      · push Not at hx
        obtain ⟨m₀, hm₀, hs⟩ := exists_colSum_gt_of_isFractionalAssocMatrix hP4'.1 hx
        have h1 := hP4'.2.2 m₀
        rw [hP4'.2.1 m₀, fractionalBackhaulLatency_def] at h1
        simp only [net, hm₀, ↓reduceIte] at h1
        set s : ℝ := ∑ k : Fin 10, A k m₀
        have hmin : (45 : ℝ) * (11 / 50) ≤ 1 * s / 1 + min (1 / (1 / 44)) (1 * s / (1 / 44)) := by
          rcases le_or_gt 1 s with hs1 | hs1
          · have hle1 : (44 : ℝ) ≤ min (1 / (1 / 44)) (1 * s / (1 / 44)) :=
              le_min (by norm_num) (by linarith)
            linarith
          · have hle2 : 44 * s ≤ min (1 / (1 / 44)) (1 * s / (1 / 44)) :=
              le_min (by linarith) (by linarith)
            linarith
        dsimp only [y_dag]
        linarith
  have hstar_lat : reducedTotalLatency net A_star = 11 := by
    have h0 : ∀ m : Fin 6, m.val < 5 → (assocUsers A_star m).card = 0 := fun m hm ↦ by
      rw [assocUsers_assocMatrixOfAssign]
      have hemp : (Finset.univ.filter fun _ : Fin 10 ↦ (5 : Fin 6) = m) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro _ _ h5
        omega
      rw [hemp, Finset.card_empty]
    have h5 : (assocUsers A_star 5).card = 10 := by
      rw [assocUsers_assocMatrixOfAssign]
      simp
    rw [reducedTotalLatency_def]
    split_ifs with hM
    · apply le_antisymm
      · refine Finset.sup'_le _ _ fun m _ ↦ ?_
        by_cases hm : m.val < 5
        · rw [reducedEnLatency_apply, enBackhaulLatencyINC_apply, h0 m hm]
          simp only [net, Nat.cast_zero, mul_zero, zero_div]
          norm_num
        · have hm5 : m = 5 := Fin.ext (by omega)
          subst hm5
          rw [reducedEnLatency_apply, enBackhaulLatencyINC_apply, h5]
          simp only [net, show ¬ ((5 : Fin 6).val < 5) by decide, ↓reduceIte]
          norm_num
      · refine le_trans ?_
          (Finset.le_sup' (reducedEnLatency net A_star) (Finset.mem_univ (5 : Fin 6)))
        rw [reducedEnLatency_apply, enBackhaulLatencyINC_apply, h5]
        simp only [net, show ¬ ((5 : Fin 6).val < 5) by decide, ↓reduceIte]
        norm_num
    · exact (hM Finset.univ_nonempty).elim
  have hp2 : IsOptimalP2 net A_star := by
    rw [isOptimalP2_iff]
    refine ⟨isAssocMatrix_assocMatrixOfAssign _, fun A hA ↦ ?_⟩
    rw [hstar_lat, reducedTotalLatency_def]
    split_ifs with hM
    · rcases isAssocMatrix_col_nonempty_or_last hA with ⟨m₀, hm₀, hc⟩ | hc5
      · refine le_trans ?_ (Finset.le_sup' (reducedEnLatency net A) (Finset.mem_univ m₀))
        have hcr : (1 : ℝ) ≤ ((assocUsers A m₀).card : ℝ) := by exact_mod_cast hc
        rw [reducedEnLatency_apply, enBackhaulLatencyINC_apply]
        simp only [net, hm₀, ↓reduceIte]
        have hmin : (44 : ℝ) ≤
            min (1 / (1 / 44)) (1 * ((assocUsers A m₀).card : ℝ) / (1 / 44)) :=
          le_min (by norm_num) (by linarith)
        linarith
      · refine le_trans ?_ (Finset.le_sup' (reducedEnLatency net A) (Finset.mem_univ (5 : Fin 6)))
        rw [reducedEnLatency_apply, enBackhaulLatencyINC_apply, hc5]
        simp only [net, show ¬ ((5 : Fin 6).val < 5) by decide, ↓reduceIte]
        norm_num
    · exact (hM Finset.univ_nonempty).elim
  have hsub : {ω : Fin 10 → Fin 6 |
      totalUplinkLatencyINC net (algAssocMatrix ω) (algRateMatrix net ω) ≤
        (2 * Real.log 10 / y_dag + 3) * reducedTotalLatency net A_star} ⊆
      {fun _ : Fin 10 ↦ (5 : Fin 6)} := by
    intro ω hω
    by_contra hne
    obtain ⟨m₀, hm₀, hne₀⟩ := exists_lt_five_nonempty_of_ne_const hne
    have hlat_ge : (45 : ℝ) ≤
        totalUplinkLatencyINC net (algAssocMatrix ω) (algRateMatrix net ω) := by
      rw [algRateMatrix_def, totalUplinkLatencyINC_equalRateAlloc, reducedTotalLatency_def]
      split_ifs with hM
      · refine le_trans ?_ (Finset.le_sup' (reducedEnLatency net (algAssocMatrix ω))
          (Finset.mem_univ m₀))
        have hc : (1 : ℝ) ≤ ((assocUsers (algAssocMatrix ω) m₀).card : ℝ) := by
          exact_mod_cast Finset.card_pos.mpr hne₀
        rw [reducedEnLatency_apply, enBackhaulLatencyINC_apply]
        simp only [net, hm₀, ↓reduceIte]
        have hmin : (44 : ℝ) ≤
            min (1 / (1 / 44)) (1 * ((assocUsers (algAssocMatrix ω) m₀).card : ℝ) / (1 / 44)) :=
          le_min (by norm_num) (by linarith)
        linarith
      · exact (hM Finset.univ_nonempty).elim
    have hlog := log_ten_lt_four
    have hrhs_lt : (2 * Real.log 10 / y_dag + 3) * reducedTotalLatency net A_star < 45 := by
      rw [hstar_lat]
      dsimp only [y_dag]
      linarith
    simp only [Set.mem_ofPred_eq] at hω
    linarith
  have : IsProbabilityMeasure (algRoundingMeasure A_dag) :=
    isProbabilityMeasure_algRoundingMeasure isFractionalAssocMatrix_cex
  have hprob_lt : (algRoundingMeasure A_dag).real
      {ω | totalUplinkLatencyINC net (algAssocMatrix ω) (algRateMatrix net ω) ≤
        (2 * Real.log 10 / y_dag + 3) * reducedTotalLatency net A_star} <
      1 - (6 : ℝ) / (10 : ℝ) :=
    (measureReal_mono hsub).trans_lt cex_singleton_measure_lt
  exact ⟨hp4, hp2, hstar_lat, fun _ ↦ by norm_num,
    ⟨0, by simp [y_dag]; norm_num⟩, by norm_num, hprob_lt⟩

end ErrataCounterexamples

end Papers.arxiv_2109_10489
