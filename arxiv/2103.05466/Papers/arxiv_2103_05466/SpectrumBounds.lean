module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adel Farhat, Anouar Ben Mabrouk, "A mixed
   multifractal analysis for quasi Ahlfors vector-valued measures", arXiv:2103.05466,
   https://arxiv.org/abs/2103.05466. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2103_05466.Spectrum

/-!
# Mixed Multifractal Spectrum Bounds and Legendre Upper Estimates

Measure-comparison bounds, Corollary 4.1 dimension spectrum inequalities, Legendre conjugate upper
bounds, slope-interval emptiness results, and concrete benchmark witnesses under standard Lean
axioms for Borel probability measures $\mu = (\mu_1, \dots, \mu_k)$ controlled by a
quasi-Ahlfors gauge $\nu$ on $\mathbb{R}^d$.

## Main declarations

- Measure comparisons: `mixedHausdorffMeasure_nu_le_of_upperLevelLe`,
  `mixedHausdorffMeasure_nu_le_of_lowerLevelGe`, `mixedPackingMeasure_nu_le_of_upperLevelLe`,
  `mixedPackingMeasure_nu_le_of_lowerLevelGe`, `mixedHausdorffMeasure_le_nu_of_subset_upperLevelLe`,
  `mixedHausdorffMeasure_le_nu_of_subset_lowerLevelGe`,
  `mixedPackingMeasure_le_nu_of_subset_upperLevelLe`,
  `mixedPackingMeasure_le_nu_of_subset_lowerLevelGe`,
  `mixedHausdorffMeasure_nu_le_of_subset_relLevelSet`,
  `mixedHausdorffMeasure_le_nu_of_subset_relLevelSet`,
  `mixedPackingMeasure_nu_le_of_subset_relLevelSet`,
  `mixedPackingMeasure_le_nu_of_subset_relLevelSet`.
- Dimension spectrum inequalities (Corollary 4.1): `nuHausdorffDim_upperLevelLe_le`,
  `nuHausdorffDim_lowerLevelGe_le`, `nuHausdorffDim_upperLevelLe_le_jointSupport`,
  `nuHausdorffDim_lowerLevelGe_le_jointSupport`, `nuHausdorffDim_upperLevelLe_le_coord`,
  `nuPackingDim_upperLevelLe_le`, `nuPackingDim_lowerLevelGe_le`,
  `nuPackingDim_upperLevelLe_le_jointSupport`, `nuPackingDim_lowerLevelGe_le_jointSupport`,
  `nuPackingDim_upperLevelLe_le_coord`, `nuHausdorffDim_relLevelSet_le`,
  `nuPackingDim_relLevelSet_le`, `le_nuHausdorffDim_of_subset_lowerLevelGe`,
  `forall_le_nuHausdorffDim_of_subset_lowerLevelGe`, `le_nuPackingDim_of_subset_lowerLevelGe`,
  `forall_le_nuPackingDim_of_subset_lowerLevelGe`.
- Legendre bounds & Theorem 4.1: `legendreConj`, `aLowerBound`, `aUpperBound`, `ALowerBound`,
  `AUpperBound`, `nuHausdorffDim_relLevelSet_le_legendreConj`,
  `nuPackingDim_relLevelSet_le_legendreConj`,
  `nuHausdorffDim_relLevelSet_le_legendreConj_jointSupport`,
  `nuPackingDim_relLevelSet_le_legendreConj_jointSupport`,
  `relLevelSet_eq_empty_of_outside_aBounds`, `relLevelSet_eq_empty_of_outside_ABounds`, and
  benchmark witnesses `relLevelSet_const_volume_restrict_single`,
  `nuHausdorffDim_relLevelSet_const_volume_restrict_single`,
  `nuPackingDim_relLevelSet_const_volume_restrict_single`,
  `legendreConj_const_volume_restrict_single`, `aBounds_const_volume_restrict`.

## Source correspondence & formalization notes

- `main.tex` (`arXiv:2103.05466v1`): Section 4, Proposition 4.1
  (lines 836--990), `\label{corollaire-1-spectre}`, and `\label{upperbounds}`.
- See `README.md` (`## Formalization Notes`) for details on the statement clarifications:
  Proposition 4.1 items 6, 8 (`arXiv:2103.05466v1`) write $\overline{\mathcal{K}}^\gamma$ instead
  of $\underline{K}_\gamma$ (or $A$), and $\delta \le \langle\gamma, q\rangle + t$ is unnecessary;
  `\label{corollaire-1-spectre}` assumes $\langle\gamma, q\rangle + b_\xi(q) \ge 0$ (resp. $B_\xi$);
  `\label{upperbounds}` claims $\dim_\nu(K(\gamma)) \le 0$ for $\gamma \notin (\underline{a}_\xi,
  \overline{a}_\xi)^k$ (counterexample: $\mu_0 = \nu_0 = \lambda^1|_{\overline{B}(0, 1/2)}$).
-/

@[expose] public section

open Filter Function Metric MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2103_05466

/-! ### Private Measure, Support, Inner-Product, and Exhaustion Helpers -/

private lemma measure_ball_pos_of_mem_support {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hx : x ∈ μ.support) (hr : 0 < r) :
    0 < μ (Metric.ball x r) :=
  (Measure.mem_support_iff_forall x).mp hx (Metric.ball x r) (Metric.ball_mem_nhds x hr)
private lemma rpow_le_rpow_of_nonpos {a b : ℝ≥0∞} {p : ℝ} (hp : p ≤ 0) (hab : a ≤ b) :
    b ^ p ≤ a ^ p := by
  simpa [ENNReal.rpow_neg] using
    ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow hab (neg_nonneg.mpr hp))
private lemma rpow_le_one_of_le_one_of_nonneg {u : ℝ≥0∞} {p : ℝ} (hu : u ≤ 1) (hp : 0 ≤ p) :
    u ^ p ≤ 1 := by simpa using ENNReal.rpow_le_rpow hu hp
private lemma one_le_rpow_of_le_one_of_nonpos {u : ℝ≥0∞} {p : ℝ} (hu : u ≤ 1) (hp : p ≤ 0) :
    1 ≤ u ^ p := by simpa using rpow_le_rpow_of_nonpos hp hu
private lemma exists_real_btwn_ereal {a b : EReal} (hab : a < b) :
    ∃ t : ℝ, a < (t : EReal) ∧ (t : EReal) < b := by
  induction a using EReal.rec with
  | bot => induction b using EReal.rec with
    | bot => exact (lt_irrefl ⊥ hab).elim
    | coe y => exact ⟨y - 1, EReal.bot_lt_coe _, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
    | top => exact ⟨0, EReal.bot_lt_coe 0, EReal.coe_lt_top 0⟩
  | coe x => induction b using EReal.rec with
    | bot => exact (not_lt_bot hab).elim
    | coe y => have := EReal.coe_lt_coe_iff.mp hab; exact ⟨(x + y) / 2,
        EReal.coe_lt_coe_iff.mpr (by linarith), EReal.coe_lt_coe_iff.mpr (by linarith)⟩
    | top => exact ⟨x + 1, EReal.coe_lt_coe_iff.mpr (by linarith), EReal.coe_lt_top _⟩
  | top => exact (not_top_lt hab).elim
private lemma finset_prod_rpow_of_pos_ne_top {ι : Type*} (s : Finset ι) {u : ℝ≥0∞}
    (hu0 : u ≠ 0) (hutop : u ≠ ⊤) (f : ι → ℝ) : (∏ i ∈ s, u ^ f i) = u ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, ENNReal.rpow_add _ _ hu0 hutop]
private lemma inner_eq_sum {k : ℕ} (γ q : EuclideanSpace ℝ (Fin k)) :
    inner ℝ γ q = ∑ j : Fin k, γ.ofLp j * q.ofLp j := by simp [PiLp.inner_apply, mul_comm]
private lemma inner_single_right {k : ℕ} (γ : EuclideanSpace ℝ (Fin k)) (i : Fin k) (a : ℝ) :
    inner ℝ γ (EuclideanSpace.single i a) = γ.ofLp i * a := by
  simpa [mul_comm] using EuclideanSpace.inner_single_right i a γ
private lemma eventually_nhdsWithin_Ioi_iff {P : ℝ → Prop} :
    (∀ᶠ r : ℝ in 𝓝[>] 0, P r) ↔ ∃ δ : ℝ, 0 < δ ∧ ∀ {r : ℝ}, 0 < r → r < δ → P r := by
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  exact ⟨fun ⟨δ, hδ, h⟩ ↦ ⟨δ, hδ, fun hr hrδ ↦
      h (by rw [Real.dist_eq, sub_zero, abs_of_pos hr]; exact hrδ) hr⟩,
    fun ⟨δ, hδ, h⟩ ↦ ⟨δ, hδ, fun y hy hmem ↦
      h hmem (by rwa [Real.dist_eq, sub_zero, abs_of_pos hmem] at hy)⟩⟩
private lemma mixedHausdorffMeasure_zero_q {d k : ℕ}
    (μ : Fin k → Measure (EuclideanSpace ℝ (Fin d))) (ν : Measure (EuclideanSpace ℝ (Fin d)))
    (t : ℝ) (E : Set (EuclideanSpace ℝ (Fin d))) :
    mixedHausdorffMeasure μ ν 0 t E = mixedHausdorffMeasure Fin.elim0 ν 0 t E := by
  simp [mixedHausdorffMeasure_def, mixedHausdorffPre_def, mixedHausdorffPreAux_def,
    mixedBallWeight_def]
private lemma mixedPackingMeasure_zero_q {d k : ℕ}
    (μ : Fin k → Measure (EuclideanSpace ℝ (Fin d))) (ν : Measure (EuclideanSpace ℝ (Fin d)))
    (t : ℝ) (E : Set (EuclideanSpace ℝ (Fin d))) :
    mixedPackingMeasure μ ν 0 t E = mixedPackingMeasure Fin.elim0 ν 0 t E := by
  simp [mixedPackingMeasure_def, mixedPackingPre_def, mixedPackingPreAux_def, mixedBallWeight_def]
private lemma lowerSemicontinuous_measure_ball {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (r : ℝ) :
    LowerSemicontinuous (fun x ↦ μ (Metric.ball x r)) := by
  rcases le_or_gt r 0 with hr | hr
  · simp [Metric.ball_eq_empty.mpr hr, lowerSemicontinuous_const]
  · rw [lowerSemicontinuous_iff_isOpen_preimage]; intro c; rw [isOpen_iff_mem_nhds]; intro x hx
    change c < μ (Metric.ball x r) at hx
    have hmono : Monotone (fun n : ℕ ↦ Metric.ball x (r - 1 / (n + 1 : ℝ))) := fun _ _ hmn ↦
      Metric.ball_subset_ball (sub_le_sub_left (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hmn 1)) r)
    have hunion : Metric.ball x r = ⋃ n : ℕ, Metric.ball x (r - 1 / (n + 1 : ℝ)) := by
      ext y; simp only [mem_iUnion, Metric.mem_ball]
      exact ⟨fun hy ↦ let ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hy); ⟨n, by linarith⟩,
        fun ⟨_, hn⟩ ↦ hn.trans (sub_lt_self r (by positivity))⟩
    rw [hunion, hmono.measure_iUnion] at hx; obtain ⟨n, hn⟩ := lt_iSup_iff.mp hx
    refine Filter.mem_of_superset
      (Metric.ball_mem_nhds x (by positivity : (0 : ℝ) < 1 / (n + 1 : ℝ))) fun x' hx' ↦
        hn.trans_le (measure_mono fun y hy ↦ (dist_triangle y x x').trans_lt ?_)
    rw [Metric.mem_ball] at hy; rw [Metric.mem_ball, dist_comm] at hx'; linarith
private lemma measurable_measure_ball {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (r : ℝ) :
    Measurable (fun x ↦ μ (Metric.ball x r)) := (lowerSemicontinuous_measure_ball μ r).measurable
private lemma exists_rat_seq_tendsto_measure_ball_rpow {d : ℕ}
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d))
    {r c : ℝ} (hr : 0 < r) (hc : 0 ≤ c) :
    ∃ q : ℕ → ℚ, (∀ n, 0 < (q n : ℝ) ∧ (q n : ℝ) < r) ∧
      Tendsto (fun n ↦ (ν (Metric.ball x (q n))) ^ c) atTop (𝓝 ((ν (Metric.ball x r)) ^ c)) ∧
      Tendsto (fun n ↦ μ (Metric.ball x (q n))) atTop (𝓝 (μ (Metric.ball x r))) := by
  let u : ℕ → ℝ := fun n ↦ r - r / (n + 2 : ℝ)
  have hu_lt : ∀ n : ℕ, u n < r := fun n ↦ sub_lt_self r (div_pos hr (by positivity))
  have hbm : Monotone (fun n ↦ Metric.ball x (u n)) := fun _ _ hmn ↦ Metric.ball_subset_ball
    (sub_le_sub_left (div_le_div_of_nonneg_left hr.le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hmn 2)) r)
  have hunion : Metric.ball x r = ⋃ n : ℕ, Metric.ball x (u n) := by
    ext y; simp only [mem_iUnion, Metric.mem_ball]
    refine ⟨fun hy ↦ ?_, fun ⟨n, hn⟩ ↦ hn.trans (hu_lt n)⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos (sub_pos.mpr hy) hr)
    have h1 := mul_lt_mul_of_pos_left hn hr; rw [mul_div_cancel₀ _ hr.ne', mul_one_div] at h1
    have h2 : r / (n + 2 : ℝ) ≤ r / (n + 1 : ℝ) :=
      div_le_div_of_nonneg_left hr.le (by positivity) (by linarith)
    exact ⟨n, by dsimp [u]; linarith⟩
  let q : ℕ → ℚ := fun n ↦ (exists_rat_btwn (hu_lt n)).choose
  have hq : ∀ n, u n < (q n : ℝ) ∧ (q n : ℝ) < r := fun n ↦ (exists_rat_btwn (hu_lt n)).choose_spec
  have tend_ball : ∀ (ρ : Measure (EuclideanSpace ℝ (Fin d))),
      Tendsto (fun n ↦ ρ (Metric.ball x (q n))) atTop (𝓝 (ρ (Metric.ball x r))) := fun ρ ↦
    tendsto_of_tendsto_of_tendsto_of_le_of_le (by
      rw [hunion, hbm.measure_iUnion]
      exact tendsto_atTop_iSup fun _ _ hmn ↦ measure_mono (hbm hmn))
      tendsto_const_nhds (fun n ↦ measure_mono (Metric.ball_subset_ball (hq n).1.le))
      (fun n ↦ measure_mono (Metric.ball_subset_ball (hq n).2.le))
  refine ⟨q, fun n ↦ ⟨(by dsimp [u]; linarith [div_lt_self hr (by linarith : (1 : ℝ) < n + 2)] :
    0 < u n).trans (hq n).1, (hq n).2⟩, ?_, tend_ball μ⟩
  rcases eq_or_lt_of_le hc with rfl | _
  · simp
  · exact (ENNReal.continuous_rpow_const.tendsto _).comp (tend_ball ν)
private lemma measurableSet_ball_cmp_of_rat {d : ℕ} (f g : EuclideanSpace ℝ (Fin d) → ℝ → ℝ≥0∞)
    (hf : ∀ q : ℚ, Measurable (fun x ↦ f x q)) (hg : ∀ q : ℚ, Measurable (fun x ↦ g x q))
    {E : Set (EuclideanSpace ℝ (Fin d))} (hEm : MeasurableSet E) (R : ℝ)
    (ht : ∀ x r, 0 < r → ∃ q : ℕ → ℚ, (∀ n, 0 < (q n : ℝ) ∧ (q n : ℝ) < r) ∧
      Tendsto (fun n ↦ f x (q n)) atTop (𝓝 (f x r)) ∧
      Tendsto (fun n ↦ g x (q n)) atTop (𝓝 (g x r))) :
    MeasurableSet {x ∈ E | ∀ r : ℝ, 0 < r → r < R → f x r ≤ g x r} := by
  have heq : {x ∈ E | ∀ r : ℝ, 0 < r → r < R → f x r ≤ g x r} =
      E ∩ ⋂ q : ℚ, ⋂ (_ : 0 < (q : ℝ) ∧ (q : ℝ) < R),
        {x : EuclideanSpace ℝ (Fin d) | f x q ≤ g x q} := by
    ext x; simp only [mem_sep_iff, mem_inter_iff, mem_iInter]
    refine ⟨fun ⟨hxE, hx⟩ ↦ ⟨hxE, fun q hq ↦ hx q hq.1 hq.2⟩,
      fun ⟨hxE, hx⟩ ↦ ⟨hxE, fun r hr hR ↦ ?_⟩⟩
    obtain ⟨q, hq, htf, htg⟩ := ht x r hr
    exact le_of_tendsto_of_tendsto' htf htg fun n ↦ hx (q n) ⟨(hq n).1, (hq n).2.trans hR⟩
  rw [heq]; exact hEm.inter (MeasurableSet.iInter fun q ↦
    MeasurableSet.iInter fun _ ↦ measurableSet_le (hf q) (hg q))
private lemma measurableSet_ball_rpow_le {d : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
    {E : Set (EuclideanSpace ℝ (Fin d))} (hEm : MeasurableSet E) (c R : ℝ) (hc : 0 ≤ c) :
    MeasurableSet
      {x ∈ E | ∀ r : ℝ, 0 < r → r < R → (ν (Metric.ball x r)) ^ c ≤ μ (Metric.ball x r)} :=
  measurableSet_ball_cmp_of_rat (fun x r ↦ (ν (Metric.ball x r)) ^ c)
    (fun x r ↦ μ (Metric.ball x r))
    (fun q ↦ ENNReal.continuous_rpow_const.measurable.comp (measurable_measure_ball ν q))
    (fun q ↦ measurable_measure_ball μ q) hEm R
    (fun x _ hr ↦ exists_rat_seq_tendsto_measure_ball_rpow μ ν x hr hc)
private lemma measurableSet_le_ball_rpow {d : ℕ}
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {E : Set (EuclideanSpace ℝ (Fin d))} (hEm : MeasurableSet E) (c R : ℝ) : MeasurableSet
      {x ∈ E | ∀ r : ℝ, 0 < r → r < R → μ (Metric.ball x r) ≤ (ν (Metric.ball x r)) ^ c} := by
  rcases lt_or_ge c 0 with hc | hc
  · rw [show {x ∈ E | ∀ r : ℝ, 0 < r → r < R → μ (Metric.ball x r) ≤ (ν (Metric.ball x r)) ^ c} =
        E by ext x; simp only [mem_sep_iff, and_iff_left_iff_imp]; intro _ _ _ _
             exact (prob_le_one : μ _ ≤ 1).trans
               (one_le_rpow_of_le_one_of_nonpos prob_le_one hc.le)]
    exact hEm
  · exact measurableSet_ball_cmp_of_rat (fun x r ↦ μ (Metric.ball x r))
      (fun x r ↦ (ν (Metric.ball x r)) ^ c) (fun q ↦ measurable_measure_ball μ q)
      (fun q ↦ ENNReal.continuous_rpow_const.measurable.comp (measurable_measure_ball ν q)) hEm R
      (fun x _ hr ↦ let ⟨q, hq, htr, htμ⟩ := exists_rat_seq_tendsto_measure_ball_rpow μ ν x hr hc
        ⟨q, hq, htμ, htr⟩)
private lemma mixedMeasures_le_of_exhaustion {d k₁ k₂ : ℕ}
    (μ₁ : Fin k₁ → Measure (EuclideanSpace ℝ (Fin d)))
    (μ₂ : Fin k₂ → Measure (EuclideanSpace ℝ (Fin d))) (ν : Measure (EuclideanSpace ℝ (Fin d)))
    (q₁ : EuclideanSpace ℝ (Fin k₁)) (t₁ : ℝ) (q₂ : EuclideanSpace ℝ (Fin k₂)) (t₂ : ℝ)
    {E : Set (EuclideanSpace ℝ (Fin d))} (Em : ℕ → Set (EuclideanSpace ℝ (Fin d)))
    (hmono : Monotone Em) (hmeas : ∀ m, MeasurableSet (Em m)) (hunion : E = ⋃ m, Em m)
    (hle : ∀ m : ℕ, ∃ η : ℝ, 0 < η ∧ ∀ x ∈ Em m, ∀ r : ℝ, 0 < r → r < η →
      mixedBallWeight μ₁ ν q₁ t₁ x r ≤ mixedBallWeight μ₂ ν q₂ t₂ x r) :
    mixedHausdorffMeasure μ₁ ν q₁ t₁ E ≤ mixedHausdorffMeasure μ₂ ν q₂ t₂ E ∧
      mixedPackingMeasure μ₁ ν q₁ t₁ E ≤ mixedPackingMeasure μ₂ ν q₂ t₂ E := by
  constructor
  · have hm_le : ∀ m : ℕ, mixedHausdorffMeasure μ₁ ν q₁ t₁ (Em m) ≤
        mixedHausdorffMeasure μ₂ ν q₂ t₂ (Em m) := fun m ↦ by
      obtain ⟨η, hη, hw⟩ := hle m; refine iSup₂_le fun F hF ↦ ?_
      have hpre : mixedHausdorffPre μ₁ ν q₁ t₁ F ≤ mixedHausdorffPre μ₂ ν q₂ t₂ F := by
        refine iSup₂_le fun ε hε ↦ ?_
        have haux : mixedHausdorffPreAux μ₁ ν q₁ t₁ (min ε η) F ≤
            mixedHausdorffPreAux μ₂ ν q₂ t₂ (min ε η) F :=
          le_iInf₂ fun S x ↦ le_iInf₂ fun r hc ↦ ((iInf₂_le S x).trans (iInf₂_le r hc)).trans
            (tsum_le_tsum fun i ↦ hw (x i.1) (hF (hc.1 i.1 i.2).1) (r i.1) (hc.1 i.1 i.2).2.1
              (by linarith [(hc.1 i.1 i.2).2.2, min_le_right ε η]))
        exact (mixedHausdorffPreAux_anti_eps μ₁ ν q₁ t₁ (min_le_left ε η) F).trans
          (haux.trans (mixedHausdorffPreAux_le_mixedHausdorffPre μ₂ ν q₂ t₂ (lt_min hε hη) F))
      exact hpre.trans ((mixedHausdorffPre_le_mixedHausdorffMeasure μ₂ ν q₂ t₂ F).trans
        (mixedHausdorffMeasure_mono μ₂ ν q₂ t₂ hF))
    rw [hunion, ← mixedHausdorffBorelMeasure_apply μ₁ ν q₁ t₁ (MeasurableSet.iUnion hmeas),
      hmono.measure_iUnion]
    exact iSup_le fun m ↦ (mixedHausdorffBorelMeasure_apply μ₁ ν q₁ t₁ (hmeas m)).symm ▸
      (hm_le m).trans (mixedHausdorffMeasure_mono μ₂ ν q₂ t₂ (subset_iUnion Em m))
  · have hm_le : ∀ m : ℕ, mixedPackingMeasure μ₁ ν q₁ t₁ (Em m) ≤
        mixedPackingMeasure μ₂ ν q₂ t₂ (Em m) := fun m ↦ by
      obtain ⟨η, hη, hw⟩ := hle m
      have hpre_sub : ∀ F ⊆ Em m,
          mixedPackingPre μ₁ ν q₁ t₁ F ≤ mixedPackingPre μ₂ ν q₂ t₂ F := fun F hF ↦ by
        refine le_iInf₂ fun ε hε ↦ ?_
        have haux : mixedPackingPreAux μ₁ ν q₁ t₁ (min ε η) F ≤
            mixedPackingPreAux μ₂ ν q₂ t₂ (min ε η) F :=
          iSup₂_le fun S x ↦ iSup₂_le fun r hp ↦ le_iSup₂_of_le S x <| le_iSup₂_of_le r hp <|
            tsum_le_tsum fun i ↦ hw (x i.1) (hF (hp.1 i.1 i.2).1) (r i.1) (hp.1 i.1 i.2).2.1
              (by linarith [(hp.1 i.1 i.2).2.2, min_le_right ε η])
        exact (mixedPackingPre_le_mixedPackingPreAux μ₁ ν q₁ t₁ (lt_min hε hη) F).trans
          (haux.trans (mixedPackingPreAux_mono_eps μ₂ ν q₂ t₂ (min_le_left ε η) F))
      rw [mixedPackingMeasure_def, mixedPackingMeasure_def]; refine le_iInf₂ fun u hu ↦ ?_
      exact (iInf₂_le (fun n ↦ u n ∩ Em m) fun x hx ↦ let ⟨n, hn⟩ := mem_iUnion.mp (hu hx)
        mem_iUnion.mpr ⟨n, hn, hx⟩).trans (tsum_le_tsum fun n ↦
        (hpre_sub _ inter_subset_right).trans (mixedPackingPre_mono μ₂ ν q₂ t₂ inter_subset_left))
    rw [hunion, ← mixedPackingBorelMeasure_apply μ₁ ν q₁ t₁ (MeasurableSet.iUnion hmeas),
      hmono.measure_iUnion]
    exact iSup_le fun m ↦ (mixedPackingBorelMeasure_apply μ₁ ν q₁ t₁ (hmeas m)).symm ▸
      (hm_le m).trans (mixedPackingMeasure_mono μ₂ ν q₂ t₂ (subset_iUnion Em m))

/-! ### Measure-Comparison Inequalities on Singularity Level Sets -/

section MeasureComparisons

private lemma rpow_add_delta_le {d : ℕ} {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure ν] {x : EuclideanSpace ℝ (Fin d)} {r γj qj δ : ℝ} (hδ : 0 < δ)
    (hpos : 0 < qj → (ν (Metric.ball x r)) ^ (γj + δ / qj) ≤ μ (Metric.ball x r))
    (hneg : qj < 0 → μ (Metric.ball x r) ≤ (ν (Metric.ball x r)) ^ (γj + δ / qj)) :
    (ν (Metric.ball x r)) ^ (γj * qj + δ) ≤ (μ (Metric.ball x r)) ^ qj := by
  rcases lt_trichotomy qj 0 with hqn | rfl | hqp
  · rw [show γj * qj + δ = (γj + δ / qj) * qj by field_simp [hqn.ne], ENNReal.rpow_mul]
    exact rpow_le_rpow_of_nonpos hqn.le (hneg hqn)
  · simpa using rpow_le_one_of_le_one_of_nonneg prob_le_one hδ.le
  · rw [show γj * qj + δ = (γj + δ / qj) * qj by field_simp [hqp.ne'], ENNReal.rpow_mul]
    exact ENNReal.rpow_le_rpow (hpos hqp) hqp.le
private lemma rpow_le_sub_delta {d : ℕ} {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure ν] {x : EuclideanSpace ℝ (Fin d)} {r γj qj δ : ℝ} (hδ : 0 < δ)
    (hpos : 0 < qj → μ (Metric.ball x r) ≤ (ν (Metric.ball x r)) ^ (γj - δ / qj))
    (hneg : qj < 0 → (ν (Metric.ball x r)) ^ (γj - δ / qj) ≤ μ (Metric.ball x r)) :
    (μ (Metric.ball x r)) ^ qj ≤ (ν (Metric.ball x r)) ^ (γj * qj - δ) := by
  rcases lt_trichotomy qj 0 with hqn | rfl | hqp
  · rw [show γj * qj - δ = (γj - δ / qj) * qj by field_simp [hqn.ne], ENNReal.rpow_mul]
    exact rpow_le_rpow_of_nonpos hqn.le (hneg hqn)
  · simpa using one_le_rpow_of_le_one_of_nonpos prob_le_one (by linarith)
  · rw [show γj * qj - δ = (γj - δ / qj) * qj by field_simp [hqp.ne'], ENNReal.rpow_mul]
    exact ENNReal.rpow_le_rpow (hpos hqp) hqp.le

variable {d k : ℕ} (μ : Fin k → Measure (EuclideanSpace ℝ (Fin d)))
  (ν : Measure (EuclideanSpace ℝ (Fin d)))
private lemma ballWeight_nu_le_of_components [IsProbabilityMeasure ν]
    (γ q : EuclideanSpace ℝ (Fin k)) (t δ : ℝ) {x : EuclideanSpace ℝ (Fin d)} (hxν : x ∈ ν.support)
    {r : ℝ} (hr : 0 < r) (hcomp : ∀ j : Fin k,
      (ν (Metric.ball x r)) ^ (γ.ofLp j * q.ofLp j + δ) ≤ (μ j (Metric.ball x r)) ^ (q.ofLp j)) :
    mixedBallWeight μ ν 0 (inner ℝ γ q + t + (k : ℝ) * δ) x r ≤ mixedBallWeight μ ν q t x r := by
  have hν0 : ν (Metric.ball x r) ≠ 0 := (measure_ball_pos_of_mem_support hxν hr).ne'
  have hνtop : ν (Metric.ball x r) ≠ ⊤ := (prob_le_one.trans_lt ENNReal.one_lt_top).ne
  rw [mixedBallWeight_zero_q, mixedBallWeight_def, show inner ℝ γ q + t + (k : ℝ) * δ =
      (∑ j : Fin k, (γ.ofLp j * q.ofLp j + δ)) + t by
    rw [inner_eq_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    ring, ENNReal.rpow_add _ _ hν0 hνtop,
    ← finset_prod_rpow_of_pos_ne_top Finset.univ hν0 hνtop (fun j ↦ γ.ofLp j * q.ofLp j + δ)]
  exact mul_le_mul' (Finset.prod_le_prod fun j _ ↦ hcomp j) le_rfl
private lemma ballWeight_le_nu_of_components [IsProbabilityMeasure ν]
    (γ q : EuclideanSpace ℝ (Fin k)) (t δ : ℝ) {x : EuclideanSpace ℝ (Fin d)} (hxν : x ∈ ν.support)
    {r : ℝ} (hr : 0 < r) (hcomp : ∀ j : Fin k,
      (μ j (Metric.ball x r)) ^ (q.ofLp j) ≤ (ν (Metric.ball x r)) ^ (γ.ofLp j * q.ofLp j - δ)) :
    mixedBallWeight μ ν q t x r ≤ mixedBallWeight μ ν 0 (inner ℝ γ q + t - (k : ℝ) * δ) x r := by
  have hν0 : ν (Metric.ball x r) ≠ 0 := (measure_ball_pos_of_mem_support hxν hr).ne'
  have hνtop : ν (Metric.ball x r) ≠ ⊤ := (prob_le_one.trans_lt ENNReal.one_lt_top).ne
  rw [mixedBallWeight_zero_q, mixedBallWeight_def, show inner ℝ γ q + t - (k : ℝ) * δ =
      (∑ j : Fin k, (γ.ofLp j * q.ofLp j - δ)) + t by
    rw [inner_eq_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    ring, ENNReal.rpow_add _ _ hν0 hνtop,
    ← finset_prod_rpow_of_pos_ne_top Finset.univ hν0 hνtop (fun j ↦ γ.ofLp j * q.ofLp j - δ)]
  exact mul_le_mul' (Finset.prod_le_prod fun j _ ↦ hcomp j) le_rfl

section
variable [∀ j, IsProbabilityMeasure (μ j)] [IsProbabilityMeasure ν]

private lemma mixed_coord_exhaustion (a b : Fin k → Prop) (ca cb : Fin k → ℝ)
    (hca : ∀ j, a j → 0 ≤ ca j) {A : Set (EuclideanSpace ℝ (Fin d))} (hAm : MeasurableSet A)
    (hev : ∀ x ∈ A, ∀ j : Fin k,
      (a j → ∀ᶠ r in 𝓝[>] 0, (ν (Metric.ball x r)) ^ ca j ≤ μ j (Metric.ball x r)) ∧
      (b j → ∀ᶠ r in 𝓝[>] 0, μ j (Metric.ball x r) ≤ (ν (Metric.ball x r)) ^ cb j)) :
    ∃ Em : ℕ → Set (EuclideanSpace ℝ (Fin d)), Monotone Em ∧ (∀ m, MeasurableSet (Em m)) ∧
      A = ⋃ m, Em m ∧ ∀ m : ℕ, ∀ x ∈ Em m, ∀ r : ℝ, 0 < r → r < 1 / (m + 1 : ℝ) →
        ∀ j : Fin k, (a j → (ν (Metric.ball x r)) ^ ca j ≤ μ j (Metric.ball x r)) ∧
          (b j → μ j (Metric.ball x r) ≤ (ν (Metric.ball x r)) ^ cb j) := by
  classical
  let Em : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun m ↦ {x ∈ A | ∀ j : Fin k,
    (a j → ∀ r : ℝ, 0 < r → r < 1 / (m + 1 : ℝ) →
      (ν (Metric.ball x r)) ^ ca j ≤ μ j (Metric.ball x r)) ∧
    (b j → ∀ r : ℝ, 0 < r → r < 1 / (m + 1 : ℝ) →
      μ j (Metric.ball x r) ≤ (ν (Metric.ball x r)) ^ cb j)}
  have hmono_r : ∀ {m n : ℕ}, m ≤ n → (1 / (n + 1 : ℝ)) ≤ 1 / (m + 1 : ℝ) := fun hmn ↦
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
  refine ⟨Em, fun _ _ hmn _ hx ↦ ⟨hx.1, fun j ↦
    ⟨fun ha _ hr hrn ↦ (hx.2 j).1 ha _ hr (hrn.trans_le (hmono_r hmn)),
     fun hb _ hr hrn ↦ (hx.2 j).2 hb _ hr (hrn.trans_le (hmono_r hmn))⟩⟩,
    fun m ↦ ?_, ?_, fun _ _ hx _ hr hrη j ↦
    ⟨fun ha ↦ (hx.2 j).1 ha _ hr hrη, fun hb ↦ (hx.2 j).2 hb _ hr hrη⟩⟩
  · rw [show Em m = A ∩ ⋂ j : Fin k,
        ((if a j then {x ∈ A | ∀ r : ℝ, 0 < r → r < 1 / (m + 1 : ℝ) →
            (ν (Metric.ball x r)) ^ ca j ≤ μ j (Metric.ball x r)} else Set.univ) ∩
        (if b j then {x ∈ A | ∀ r : ℝ, 0 < r → r < 1 / (m + 1 : ℝ) →
            μ j (Metric.ball x r) ≤ (ν (Metric.ball x r)) ^ cb j} else Set.univ)) by
      ext x; simp only [Em, mem_sep_iff, mem_inter_iff, mem_iInter]
      by_cases hx : x ∈ A
      · simp only [hx, true_and]; refine forall_congr' fun j ↦ ?_
        by_cases ha : a j <;> by_cases hb : b j <;> simp [ha, hb, hx]
      · simp [hx]]
    refine hAm.inter (MeasurableSet.iInter fun j ↦ MeasurableSet.inter ?_ ?_)
    · split_ifs with ha
      · exact measurableSet_ball_rpow_le (μ j) ν hAm _ _ (hca j ha)
      · exact MeasurableSet.univ
    · split_ifs with hb
      · exact measurableSet_le_ball_rpow (μ j) ν hAm _ _
      · exact MeasurableSet.univ
  · ext x; simp only [Em, mem_iUnion, mem_sep_iff]; refine ⟨fun hxA ↦ ?_, fun ⟨_, hxA, _⟩ ↦ hxA⟩
    have h_ev : ∀ {P : Prop} {Q : ℝ → Prop}, (P → ∀ᶠ r in 𝓝[>] 0, Q r) →
        ∃ m : ℕ, P → ∀ r : ℝ, 0 < r → r < 1 / (m + 1 : ℝ) → Q r := fun {P Q} hP ↦ by
      by_cases h : P
      · obtain ⟨d₀, hd₀, hq⟩ := eventually_nhdsWithin_Ioi_iff.mp (hP h)
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt hd₀
        exact ⟨m, fun _ _ hr hrm ↦ hq hr (hrm.trans hm)⟩
      · exact ⟨0, fun hp ↦ (h hp).elim⟩
    have hex : ∀ j : Fin k, ∃ m₁ m₂ : ℕ,
        (a j → ∀ r : ℝ, 0 < r → r < 1 / (m₁ + 1 : ℝ) →
          (ν (Metric.ball x r)) ^ ca j ≤ μ j (Metric.ball x r)) ∧
        (b j → ∀ r : ℝ, 0 < r → r < 1 / (m₂ + 1 : ℝ) →
          μ j (Metric.ball x r) ≤ (ν (Metric.ball x r)) ^ cb j) := fun j ↦
      let ⟨m₁, h₁⟩ := h_ev (hev x hxA j).1; let ⟨m₂, h₂⟩ := h_ev (hev x hxA j).2; ⟨m₁, m₂, h₁, h₂⟩
    choose m₁ m₂ hm using hex; let M : ℕ := Finset.univ.sup (fun j ↦ max (m₁ j) (m₂ j))
    exact ⟨M, hxA, fun j ↦
      ⟨fun ha _ hr hrM ↦ (hm j).1 ha _ hr (hrM.trans_le (hmono_r
        ((le_max_left _ _).trans (Finset.le_sup (f := fun j ↦ max (m₁ j) (m₂ j))
          (Finset.mem_univ j))))),
       fun hb _ hr hrM ↦ (hm j).2 hb _ hr (hrM.trans_le (hmono_r
        ((le_max_right _ _).trans (Finset.le_sup (f := fun j ↦ max (m₁ j) (m₂ j))
          (Finset.mem_univ j)))))⟩⟩
private lemma mixedMeasures_nu_le {α : ℝ} (hν : IsQuasiAhlforsMeasure ν α)
    {γ : EuclideanSpace ℝ (Fin k)} (hγ : ∀ j, 0 ≤ γ.ofLp j) (q : EuclideanSpace ℝ (Fin k))
    (t : ℝ) {δ : ℝ} (hδ : 0 < δ) {A : Set (EuclideanSpace ℝ (Fin d))} (hAm : MeasurableSet A)
    (hAsup : A ⊆ commonSupport μ ν)
    (hup : ∀ x ∈ A, ∀ j : Fin k, 0 < q.ofLp j → relUpperDim (μ j) ν x ≤ ENNReal.ofReal (γ.ofLp j))
    (hlow : ∀ x ∈ A, ∀ j : Fin k, q.ofLp j < 0 →
      ENNReal.ofReal (γ.ofLp j) ≤ relLowerDim (μ j) ν x) :
    mixedHausdorffMeasure μ ν 0 (inner ℝ γ q + t + (k : ℝ) * δ) A ≤
        mixedHausdorffMeasure μ ν q t A ∧
      mixedPackingMeasure μ ν 0 (inner ℝ γ q + t + (k : ℝ) * δ) A ≤
        mixedPackingMeasure μ ν q t A := by
  obtain ⟨Em, hmono, hmeas, hunion, hEm⟩ := mixed_coord_exhaustion μ ν
    (fun j ↦ 0 < q.ofLp j) (fun j ↦ q.ofLp j < 0)
    (fun j ↦ γ.ofLp j + δ / q.ofLp j) (fun j ↦ γ.ofLp j + δ / q.ofLp j)
    (fun j hj ↦ add_nonneg (hγ j) (div_nonneg hδ.le hj.le)) hAm fun x hxA j ↦
      ⟨fun hj ↦ (relUpperDim_le_ofReal_iff hν (mem_commonSupport_iff.mp (hAsup hxA)).2 (hγ j)).mp
          (hup x hxA j hj) _ (lt_add_of_pos_right _ (div_pos hδ hj)),
       fun hj ↦ (ofReal_le_relLowerDim_iff hν (mem_commonSupport_iff.mp (hAsup hxA)).2 (hγ j)).mp
          (hlow x hxA j hj) _ (by linarith [div_neg_of_pos_of_neg hδ hj])⟩
  exact mixedMeasures_le_of_exhaustion μ μ ν 0 _ q t Em hmono hmeas hunion fun m ↦ ⟨1 / (m + 1 : ℝ),
    by positivity, fun x hx r hr hrη ↦ ballWeight_nu_le_of_components μ ν γ q t δ
      (mem_commonSupport_iff.mp (hAsup (hunion.symm ▸ mem_iUnion.mpr ⟨m, hx⟩))).2 hr fun j ↦
        rpow_add_delta_le hδ (hEm m x hx r hr hrη j).1 (hEm m x hx r hr hrη j).2⟩
private lemma mixedMeasures_le_nu {α : ℝ} (hν : IsQuasiAhlforsMeasure ν α)
    {γ : EuclideanSpace ℝ (Fin k)} (hγ : ∀ j, 0 ≤ γ.ofLp j) (q : EuclideanSpace ℝ (Fin k))
    (t : ℝ) {δ : ℝ} (hδ : 0 < δ) {A : Set (EuclideanSpace ℝ (Fin d))} (hAm : MeasurableSet A)
    (hAsup : A ⊆ commonSupport μ ν)
    (hup : ∀ x ∈ A, ∀ j : Fin k, q.ofLp j < 0 → relUpperDim (μ j) ν x ≤ ENNReal.ofReal (γ.ofLp j))
    (hlow : ∀ x ∈ A, ∀ j : Fin k, 0 < q.ofLp j →
      ENNReal.ofReal (γ.ofLp j) ≤ relLowerDim (μ j) ν x) :
    mixedHausdorffMeasure μ ν q t A ≤
        mixedHausdorffMeasure μ ν 0 (inner ℝ γ q + t - (k : ℝ) * δ) A ∧
      mixedPackingMeasure μ ν q t A ≤
        mixedPackingMeasure μ ν 0 (inner ℝ γ q + t - (k : ℝ) * δ) A := by
  obtain ⟨Em, hmono, hmeas, hunion, hEm⟩ := mixed_coord_exhaustion μ ν
    (fun j ↦ q.ofLp j < 0) (fun j ↦ 0 < q.ofLp j)
    (fun j ↦ γ.ofLp j - δ / q.ofLp j) (fun j ↦ γ.ofLp j - δ / q.ofLp j)
    (fun j hj ↦ sub_nonneg.mpr ((div_neg_of_pos_of_neg hδ hj).le.trans (hγ j))) hAm fun x hxA j ↦
      ⟨fun hj ↦ (relUpperDim_le_ofReal_iff hν (mem_commonSupport_iff.mp (hAsup hxA)).2 (hγ j)).mp
          (hup x hxA j hj) _ (by linarith [div_neg_of_pos_of_neg hδ hj]),
       fun hj ↦ (ofReal_le_relLowerDim_iff hν (mem_commonSupport_iff.mp (hAsup hxA)).2 (hγ j)).mp
          (hlow x hxA j hj) _ (sub_lt_self _ (div_pos hδ hj))⟩
  exact mixedMeasures_le_of_exhaustion μ μ ν q t 0 _ Em hmono hmeas hunion fun m ↦ ⟨1 / (m + 1 : ℝ),
    by positivity, fun x hx r hr hrη ↦ ballWeight_le_nu_of_components μ ν γ q t δ
      (mem_commonSupport_iff.mp (hAsup (hunion.symm ▸ mem_iUnion.mpr ⟨m, hx⟩))).2 hr fun j ↦
        rpow_le_sub_delta hδ (hEm m x hx r hr hrη j).2 (hEm m x hx r hr hrη j).1⟩
/-- Measure comparison item 1 ($q \ge 0$, Hausdorff lower bound on
$\overline{\mathcal{K}}^\gamma$). -/
theorem mixedHausdorffMeasure_nu_le_of_upperLevelLe {α : ℝ} (hν : IsQuasiAhlforsMeasure ν α)
    {γ q : EuclideanSpace ℝ (Fin k)} (hγ : ∀ j, 0 ≤ γ.ofLp j) (hq : ∀ j, 0 ≤ q.ofLp j)
    (t : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    mixedHausdorffMeasure μ ν 0 (inner ℝ γ q + t + (k : ℝ) * δ) (upperLevelLe μ ν γ) ≤
      mixedHausdorffMeasure μ ν q t (upperLevelLe μ ν γ) :=
  (mixedMeasures_nu_le μ ν hν hγ q t hδ (measurableSet_upperLevelLe μ ν hν γ)
    (upperLevelLe_subset_commonSupport μ ν γ) (fun _ hx j _ ↦ hx.2 j)
    (fun _ _ j hj ↦ ((hq j).not_gt hj).elim)).1
/-- Measure comparison item 2 ($q \le 0$, Hausdorff lower bound on $\underline{K}_\gamma$). -/
theorem mixedHausdorffMeasure_nu_le_of_lowerLevelGe {α : ℝ} (hν : IsQuasiAhlforsMeasure ν α)
    {γ q : EuclideanSpace ℝ (Fin k)} (hγ : ∀ j, 0 ≤ γ.ofLp j) (hq : ∀ j, q.ofLp j ≤ 0)
    (t : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    mixedHausdorffMeasure μ ν 0 (inner ℝ γ q + t + (k : ℝ) * δ) (lowerLevelGe μ ν γ) ≤
      mixedHausdorffMeasure μ ν q t (lowerLevelGe μ ν γ) :=
  (mixedMeasures_nu_le μ ν hν hγ q t hδ (measurableSet_lowerLevelGe μ ν hν γ)
    (lowerLevelGe_subset_commonSupport μ ν γ) (fun _ _ j hj ↦ ((hq j).not_gt hj).elim)
    (fun _ hx j _ ↦ hx.2 j)).1
/-- Measure comparison item 3 ($q \ge 0$, packing lower bound on
$\overline{\mathcal{K}}^\gamma$). -/
theorem mixedPackingMeasure_nu_le_of_upperLevelLe {α : ℝ} (hν : IsQuasiAhlforsMeasure ν α)
    {γ q : EuclideanSpace ℝ (Fin k)} (hγ : ∀ j, 0 ≤ γ.ofLp j) (hq : ∀ j, 0 ≤ q.ofLp j)
    (t : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    mixedPackingMeasure μ ν 0 (inner ℝ γ q + t + (k : ℝ) * δ) (upperLevelLe μ ν γ) ≤
      mixedPackingMeasure μ ν q t (upperLevelLe μ ν γ) :=
  (mixedMeasures_nu_le μ ν hν hγ q t hδ (measurableSet_upperLevelLe μ ν hν γ)
    (upperLevelLe_subset_commonSupport μ ν γ) (fun _ hx j _ ↦ hx.2 j)
    (fun _ _ j hj ↦ ((hq j).not_gt hj).elim)).2
/-- Measure comparison item 4 ($q \le 0$, packing lower bound on $\underline{K}_\gamma$). -/
theorem mixedPackingMeasure_nu_le_of_lowerLevelGe {α : ℝ} (hν : IsQuasiAhlforsMeasure ν α)
    {γ q : EuclideanSpace ℝ (Fin k)} (hγ : ∀ j, 0 ≤ γ.ofLp j) (hq : ∀ j, q.ofLp j ≤ 0)
    (t : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    mixedPackingMeasure μ ν 0 (inner ℝ γ q + t + (k : ℝ) * δ) (lowerLevelGe μ ν γ) ≤
      mixedPackingMeasure μ ν q t (lowerLevelGe μ ν γ) :=
  (mixedMeasures_nu_le μ ν hν hγ q t hδ (measurableSet_lowerLevelGe μ ν hν γ)
    (lowerLevelGe_subset_commonSupport μ ν γ) (fun _ _ j hj ↦ ((hq j).not_gt hj).elim)
    (fun _ hx j _ ↦ hx.2 j)).2
/-- Measure comparison item 5 (sharp subset RHS, $q \le 0$). -/
theorem mixedHausdorffMeasure_le_nu_of_subset_upperLevelLe {α : ℝ} (hν : IsQuasiAhlforsMeasure ν α)
    {γ q : EuclideanSpace ℝ (Fin k)} (hγ : ∀ j, 0 ≤ γ.ofLp j) (hq : ∀ j, q.ofLp j ≤ 0)
    (t : ℝ) {δ : ℝ} (hδ : 0 < δ) {A : Set (EuclideanSpace ℝ (Fin d))}
    (hAm : MeasurableSet A) (hA : A ⊆ upperLevelLe μ ν γ) : mixedHausdorffMeasure μ ν q t A ≤
      mixedHausdorffMeasure μ ν 0 (inner ℝ γ q + t - (k : ℝ) * δ) A :=
  (mixedMeasures_le_nu μ ν hν hγ q t hδ hAm (hA.trans (upperLevelLe_subset_commonSupport μ ν γ))
    (fun _ hx j _ ↦ (hA hx).2 j) (fun _ _ j hj ↦ ((hq j).not_gt hj).elim)).1
/-- Measure comparison item 5 (level-set RHS, $q \le 0$). -/
theorem mixedHausdorffMeasure_le_nu_upperLevelLe_of_subset {α : ℝ} (hν : IsQuasiAhlforsMeasure ν α)
    {γ q : EuclideanSpace ℝ (Fin k)} (hγ : ∀ j, 0 ≤ γ.ofLp j) (hq : ∀ j, q.ofLp j ≤ 0)
    (t : ℝ) {δ : ℝ} (hδ : 0 < δ) {A : Set (EuclideanSpace ℝ (Fin d))}
    (hAm : MeasurableSet A) (hA : A ⊆ upperLevelLe μ ν γ) : mixedHausdorffMeasure μ ν q t A ≤
      mixedHausdorffMeasure μ ν 0 (inner ℝ γ q + t - (k : ℝ) * δ) (upperLevelLe μ ν γ) :=
  (mixedHausdorffMeasure_le_nu_of_subset_upperLevelLe μ ν hν hγ hq t hδ hAm hA).trans
    (mixedHausdorffMeasure_mono μ ν 0 _ hA)
/-- Measure comparison item 6 (repaired sharp subset RHS, $q \ge 0$). -/
theorem mixedHausdorffMeasure_le_nu_of_subset_lowerLevelGe {α : ℝ} (hν : IsQuasiAhlforsMeasure ν α)
    {γ q : EuclideanSpace ℝ (Fin k)} (hγ : ∀ j, 0 ≤ γ.ofLp j) (hq : ∀ j, 0 ≤ q.ofLp j)
    (t : ℝ) {δ : ℝ} (hδ : 0 < δ) {A : Set (EuclideanSpace ℝ (Fin d))}
    (hAm : MeasurableSet A) (hA : A ⊆ lowerLevelGe μ ν γ) : mixedHausdorffMeasure μ ν q t A ≤
      mixedHausdorffMeasure μ ν 0 (inner ℝ γ q + t - (k : ℝ) * δ) A :=
  (mixedMeasures_le_nu μ ν hν hγ q t hδ hAm (hA.trans (lowerLevelGe_subset_commonSupport μ ν γ))
    (fun _ _ j hj ↦ ((hq j).not_gt hj).elim) (fun _ hx j _ ↦ (hA hx).2 j)).1
/-- Measure comparison item 6 (repaired level-set RHS, $q \ge 0$). -/
theorem mixedHausdorffMeasure_le_nu_lowerLevelGe_of_subset {α : ℝ} (hν : IsQuasiAhlforsMeasure ν α)
    {γ q : EuclideanSpace ℝ (Fin k)} (hγ : ∀ j, 0 ≤ γ.ofLp j) (hq : ∀ j, 0 ≤ q.ofLp j)
    (t : ℝ) {δ : ℝ} (hδ : 0 < δ) {A : Set (EuclideanSpace ℝ (Fin d))}
    (hAm : MeasurableSet A) (hA : A ⊆ lowerLevelGe μ ν γ) : mixedHausdorffMeasure μ ν q t A ≤
      mixedHausdorffMeasure μ ν 0 (inner ℝ γ q + t - (k : ℝ) * δ) (lowerLevelGe μ ν γ) :=
  (mixedHausdorffMeasure_le_nu_of_subset_lowerLevelGe μ ν hν hγ hq t hδ hAm hA).trans
    (mixedHausdorffMeasure_mono μ ν 0 _ hA)
/-- Measure comparison item 7 (sharp subset RHS, $q \le 0$). -/
theorem mixedPackingMeasure_le_nu_of_subset_upperLevelLe {α : ℝ} (hν : IsQuasiAhlforsMeasure ν α)
    {γ q : EuclideanSpace ℝ (Fin k)} (hγ : ∀ j, 0 ≤ γ.ofLp j) (hq : ∀ j, q.ofLp j ≤ 0)
    (t : ℝ) {δ : ℝ} (hδ : 0 < δ) {A : Set (EuclideanSpace ℝ (Fin d))}
    (hAm : MeasurableSet A) (hA : A ⊆ upperLevelLe μ ν γ) : mixedPackingMeasure μ ν q t A ≤
      mixedPackingMeasure μ ν 0 (inner ℝ γ q + t - (k : ℝ) * δ) A :=
  (mixedMeasures_le_nu μ ν hν hγ q t hδ hAm (hA.trans (upperLevelLe_subset_commonSupport μ ν γ))
    (fun _ hx j _ ↦ (hA hx).2 j) (fun _ _ j hj ↦ ((hq j).not_gt hj).elim)).2
/-- Measure comparison item 7 (level-set RHS, $q \le 0$). -/
theorem mixedPackingMeasure_le_nu_upperLevelLe_of_subset {α : ℝ} (hν : IsQuasiAhlforsMeasure ν α)
    {γ q : EuclideanSpace ℝ (Fin k)} (hγ : ∀ j, 0 ≤ γ.ofLp j) (hq : ∀ j, q.ofLp j ≤ 0)
    (t : ℝ) {δ : ℝ} (hδ : 0 < δ) {A : Set (EuclideanSpace ℝ (Fin d))}
    (hAm : MeasurableSet A) (hA : A ⊆ upperLevelLe μ ν γ) : mixedPackingMeasure μ ν q t A ≤
      mixedPackingMeasure μ ν 0 (inner ℝ γ q + t - (k : ℝ) * δ) (upperLevelLe μ ν γ) :=
  (mixedPackingMeasure_le_nu_of_subset_upperLevelLe μ ν hν hγ hq t hδ hAm hA).trans
    (mixedPackingMeasure_mono μ ν 0 _ hA)
/-- Measure comparison item 8 (repaired sharp subset RHS, $q \ge 0$). -/
theorem mixedPackingMeasure_le_nu_of_subset_lowerLevelGe {α : ℝ} (hν : IsQuasiAhlforsMeasure ν α)
    {γ q : EuclideanSpace ℝ (Fin k)} (hγ : ∀ j, 0 ≤ γ.ofLp j) (hq : ∀ j, 0 ≤ q.ofLp j)
    (t : ℝ) {δ : ℝ} (hδ : 0 < δ) {A : Set (EuclideanSpace ℝ (Fin d))}
    (hAm : MeasurableSet A) (hA : A ⊆ lowerLevelGe μ ν γ) : mixedPackingMeasure μ ν q t A ≤
      mixedPackingMeasure μ ν 0 (inner ℝ γ q + t - (k : ℝ) * δ) A :=
  (mixedMeasures_le_nu μ ν hν hγ q t hδ hAm (hA.trans (lowerLevelGe_subset_commonSupport μ ν γ))
    (fun _ _ j hj ↦ ((hq j).not_gt hj).elim) (fun _ hx j _ ↦ (hA hx).2 j)).2
/-- Measure comparison item 8 (repaired level-set RHS, $q \ge 0$). -/
theorem mixedPackingMeasure_le_nu_lowerLevelGe_of_subset {α : ℝ} (hν : IsQuasiAhlforsMeasure ν α)
    {γ q : EuclideanSpace ℝ (Fin k)} (hγ : ∀ j, 0 ≤ γ.ofLp j) (hq : ∀ j, 0 ≤ q.ofLp j)
    (t : ℝ) {δ : ℝ} (hδ : 0 < δ) {A : Set (EuclideanSpace ℝ (Fin d))}
    (hAm : MeasurableSet A) (hA : A ⊆ lowerLevelGe μ ν γ) : mixedPackingMeasure μ ν q t A ≤
      mixedPackingMeasure μ ν 0 (inner ℝ γ q + t - (k : ℝ) * δ) (lowerLevelGe μ ν γ) :=
  (mixedPackingMeasure_le_nu_of_subset_lowerLevelGe μ ν hν hγ hq t hδ hAm hA).trans
    (mixedPackingMeasure_mono μ ν 0 _ hA)
/-- Mixed-sign Hausdorff lower bound on Borel $A \subseteq K(\gamma)$ for any $q$. -/
theorem mixedHausdorffMeasure_nu_le_of_subset_relLevelSet {α : ℝ} (hν : IsQuasiAhlforsMeasure ν α)
    {γ : EuclideanSpace ℝ (Fin k)} (hγ : ∀ j, 0 ≤ γ.ofLp j) (q : EuclideanSpace ℝ (Fin k))
    (t : ℝ) {δ : ℝ} (hδ : 0 < δ) {A : Set (EuclideanSpace ℝ (Fin d))}
    (hAm : MeasurableSet A) (hA : A ⊆ relLevelSet μ ν γ) :
    mixedHausdorffMeasure μ ν 0 (inner ℝ γ q + t + (k : ℝ) * δ) A ≤
      mixedHausdorffMeasure μ ν q t A :=
  (mixedMeasures_nu_le μ ν hν hγ q t hδ hAm (hA.trans (relLevelSet_subset_commonSupport μ ν γ))
    (fun _ hx j _ ↦ ((mem_relLevelSet_iff.mp (hA hx)).2 j).2)
    (fun _ hx j _ ↦ ((mem_relLevelSet_iff.mp (hA hx)).2 j).1)).1
/-- Mixed-sign Hausdorff upper bound on Borel $A \subseteq K(\gamma)$ for any $q$. -/
theorem mixedHausdorffMeasure_le_nu_of_subset_relLevelSet {α : ℝ} (hν : IsQuasiAhlforsMeasure ν α)
    {γ : EuclideanSpace ℝ (Fin k)} (hγ : ∀ j, 0 ≤ γ.ofLp j) (q : EuclideanSpace ℝ (Fin k))
    (t : ℝ) {δ : ℝ} (hδ : 0 < δ) {A : Set (EuclideanSpace ℝ (Fin d))}
    (hAm : MeasurableSet A) (hA : A ⊆ relLevelSet μ ν γ) : mixedHausdorffMeasure μ ν q t A ≤
      mixedHausdorffMeasure μ ν 0 (inner ℝ γ q + t - (k : ℝ) * δ) A :=
  (mixedMeasures_le_nu μ ν hν hγ q t hδ hAm (hA.trans (relLevelSet_subset_commonSupport μ ν γ))
    (fun _ hx j _ ↦ ((mem_relLevelSet_iff.mp (hA hx)).2 j).2)
    (fun _ hx j _ ↦ ((mem_relLevelSet_iff.mp (hA hx)).2 j).1)).1
/-- Mixed-sign packing lower bound on Borel $A \subseteq K(\gamma)$ for any $q$. -/
theorem mixedPackingMeasure_nu_le_of_subset_relLevelSet {α : ℝ} (hν : IsQuasiAhlforsMeasure ν α)
    {γ : EuclideanSpace ℝ (Fin k)} (hγ : ∀ j, 0 ≤ γ.ofLp j) (q : EuclideanSpace ℝ (Fin k))
    (t : ℝ) {δ : ℝ} (hδ : 0 < δ) {A : Set (EuclideanSpace ℝ (Fin d))}
    (hAm : MeasurableSet A) (hA : A ⊆ relLevelSet μ ν γ) :
    mixedPackingMeasure μ ν 0 (inner ℝ γ q + t + (k : ℝ) * δ) A ≤
      mixedPackingMeasure μ ν q t A :=
  (mixedMeasures_nu_le μ ν hν hγ q t hδ hAm (hA.trans (relLevelSet_subset_commonSupport μ ν γ))
    (fun _ hx j _ ↦ ((mem_relLevelSet_iff.mp (hA hx)).2 j).2)
    (fun _ hx j _ ↦ ((mem_relLevelSet_iff.mp (hA hx)).2 j).1)).2
/-- Mixed-sign packing upper bound on Borel $A \subseteq K(\gamma)$ for any $q$. -/
theorem mixedPackingMeasure_le_nu_of_subset_relLevelSet {α : ℝ} (hν : IsQuasiAhlforsMeasure ν α)
    {γ : EuclideanSpace ℝ (Fin k)} (hγ : ∀ j, 0 ≤ γ.ofLp j) (q : EuclideanSpace ℝ (Fin k))
    (t : ℝ) {δ : ℝ} (hδ : 0 < δ) {A : Set (EuclideanSpace ℝ (Fin d))}
    (hAm : MeasurableSet A) (hA : A ⊆ relLevelSet μ ν γ) : mixedPackingMeasure μ ν q t A ≤
      mixedPackingMeasure μ ν 0 (inner ℝ γ q + t - (k : ℝ) * δ) A :=
  (mixedMeasures_le_nu μ ν hν hγ q t hδ hAm (hA.trans (relLevelSet_subset_commonSupport μ ν γ))
    (fun _ hx j _ ↦ ((mem_relLevelSet_iff.mp (hA hx)).2 j).2)
    (fun _ hx j _ ↦ ((mem_relLevelSet_iff.mp (hA hx)).2 j).1)).2

end

end MeasureComparisons

/-! ### Dimension Spectrum Inequalities -/

section DimensionSpectrum

private lemma ereal_le_add_of_forall_pos {d₀ : EReal} {c : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → d₀ ≤ ((c + ε : ℝ) : EReal)) : d₀ ≤ (c : EReal) := by
  induction d₀ using EReal.rec with
  | bot => exact bot_le
  | coe _ =>
    exact EReal.coe_le_coe_iff.mpr
      (le_of_forall_pos_le_add fun ε hε ↦ EReal.coe_le_coe_iff.mp (h ε hε))
  | top => exact (not_le.mpr (EReal.coe_lt_top (c + 1)) (h 1 zero_lt_one)).elim
private lemma ereal_add_le_of_forall_pos {d₀ : EReal} {c : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ((c - ε : ℝ) : EReal) ≤ d₀) : (c : EReal) ≤ d₀ := by
  induction d₀ using EReal.rec with
  | bot => exact (not_le.mpr (EReal.bot_lt_coe (c - 1)) (h 1 zero_lt_one)).elim
  | coe _ =>
    exact EReal.coe_le_coe_iff.mpr
      (le_of_forall_pos_le_add fun ε hε ↦ by linarith [EReal.coe_le_coe_iff.mp (h ε hε)])
  | top => exact le_top
private lemma nuDim_le_of_cutoff_comparison {k : ℕ} (mν mξ : ℝ → ℝ≥0∞) (b : EReal) (a : ℝ)
    (hzero : ∀ t : ℝ, b < (t : EReal) → mξ t = 0)
    (hle : ∀ t δ : ℝ, 0 < δ → mν (a + t + (k : ℝ) * δ) ≤ mξ t)
    (hcut : ∀ u : ℝ, mν u = 0 → sInf (Real.toEReal '' {t : ℝ | mν t = 0}) ≤ (u : EReal)) :
    sInf (Real.toEReal '' {t : ℝ | mν t = 0}) ≤ ((a : ℝ) : EReal) + b := by
  induction b using EReal.rec with
  | bot =>
    have hu : ∀ u : ℝ, mν u = 0 := fun u ↦ nonpos_iff_eq_zero.mp <| by
      have h := hle (u - a - (k : ℝ)) 1 zero_lt_one
      rw [show a + (u - a - (k : ℝ)) + (k : ℝ) * 1 = u by ring,
        hzero _ (EReal.bot_lt_coe _)] at h; exact h
    have hbot : sInf (Real.toEReal '' {t : ℝ | mν t = 0}) = ⊥ :=
      eq_bot_iff.mpr (le_of_not_gt fun hgt ↦ by
        generalize hs : sInf (Real.toEReal '' {t : ℝ | mν t = 0}) = d₀ at hgt
        induction d₀ using EReal.rec with
        | bot => exact lt_irrefl _ hgt
        | coe y =>
          exact (EReal.coe_lt_coe_iff.mpr (by linarith : y - 1 < y)).not_ge
            (hs ▸ hcut (y - 1) (hu (y - 1)))
        | top => exact (EReal.coe_lt_top (0 : ℝ)).not_ge (hs ▸ hcut 0 (hu 0)))
    rw [hbot]; exact bot_le
  | coe r =>
    rw [← EReal.coe_add]; refine ereal_le_add_of_forall_pos fun ε hε ↦ ?_
    let t : ℝ := r + ε / 2; let δ : ℝ := ε / (2 * ((k : ℝ) + 1))
    have hm0 : mν (a + t + (k : ℝ) * δ) = 0 := nonpos_iff_eq_zero.mp <| by
      have h := hle t δ (by positivity)
      rw [hzero t (EReal.coe_lt_coe_iff.mpr (by dsimp [t]; linarith))] at h; exact h
    have hkd : (k : ℝ) * δ ≤ ε / 2 := by
      dsimp [δ]; calc (k : ℝ) * (ε / (2 * ((k : ℝ) + 1)))
          ≤ ((k : ℝ) + 1) * (ε / (2 * ((k : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = ε / 2 := by field_simp
    exact (hcut _ hm0).trans (EReal.coe_le_coe_iff.mpr (by dsimp [t]; linarith))
  | top => rw [EReal.coe_add_top]; exact le_top

variable {d k : ℕ} (μ : Fin k → Measure (EuclideanSpace ℝ (Fin d)))
  (ν : Measure (EuclideanSpace ℝ (Fin d)))
/-- Mass-distribution lower bound $\mu_i(A) \le \mathcal{H}_\xi^{e_i, 0}(A)$. -/
theorem measure_le_mixedHausdorffMeasure_basisVec (i : Fin k) (A : Set (EuclideanSpace ℝ (Fin d))) :
    μ i A ≤ mixedHausdorffMeasure μ ν (EuclideanSpace.single i (1 : ℝ)) 0 A := by
  have hpre : μ i A ≤ mixedHausdorffPre μ ν (EuclideanSpace.single i (1 : ℝ)) 0 A := by
    refine le_trans ?_ (mixedHausdorffPreAux_le_mixedHausdorffPre μ ν _ 0 zero_lt_one A)
    refine le_iInf₂ fun S x ↦ le_iInf₂ fun r hc ↦ ?_
    have : Countable ↥S := S.to_countable
    have hcov : A ⊆ ⋃ n : ↥S, Metric.ball (x n.1) (r n.1) := fun z hz ↦ by
      obtain ⟨n, hn, hzn⟩ := mem_iUnion₂.mp (hc.2 hz); exact mem_iUnion.mpr ⟨⟨n, hn⟩, hzn⟩
    exact ((measure_mono hcov).trans (measure_iUnion_le _)).trans (tsum_congr fun n ↦ by
      rw [mixedBallWeight_basisVec, ENNReal.rpow_zero, mul_one]).le
  exact hpre.trans (mixedHausdorffPre_le_mixedHausdorffMeasure μ ν _ 0 A)
private lemma nuHausdorffDim_le_of_measure_comparison {α : ℝ} (hν : IsQuasiAhlforsMeasure ν α)
    (q : EuclideanSpace ℝ (Fin k)) {E S : Set (EuclideanSpace ℝ (Fin d))} (hES : E ⊆ S) (a : ℝ)
    (hcmp : ∀ t δ : ℝ, 0 < δ →
      mixedHausdorffMeasure μ ν 0 (a + t + (k : ℝ) * δ) E ≤ mixedHausdorffMeasure μ ν q t E) :
    nuHausdorffDim ν E ≤ ((a : ℝ) : EReal) + mixedHausdorffDim μ ν q S := by
  rw [nuHausdorffDim_def, mixedHausdorffDim_def]
  exact nuDim_le_of_cutoff_comparison
    (fun u ↦ mixedHausdorffMeasure Fin.elim0 ν 0 u E) (fun t ↦ mixedHausdorffMeasure μ ν q t E)
    (mixedHausdorffDim μ ν q S) a
    (fun t ht ↦ nonpos_iff_eq_zero.mp ((mixedHausdorffMeasure_mono μ ν q t hES).trans_eq
      (mixedHausdorffMeasure_eq_zero_of_mixedHausdorffDim_lt μ ν q hν ht)))
    (fun t δ hδ ↦ (mixedHausdorffMeasure_zero_q μ ν _ E) ▸ hcmp t δ hδ)
    (fun u hu ↦ sInf_le ⟨u, hu, rfl⟩)
private lemma nuPackingDim_le_of_measure_comparison {α : ℝ} (hν : IsQuasiAhlforsMeasure ν α)
    (q : EuclideanSpace ℝ (Fin k)) {E S : Set (EuclideanSpace ℝ (Fin d))} (hES : E ⊆ S) (a : ℝ)
    (hcmp : ∀ t δ : ℝ, 0 < δ →
      mixedPackingMeasure μ ν 0 (a + t + (k : ℝ) * δ) E ≤ mixedPackingMeasure μ ν q t E) :
    nuPackingDim ν E ≤ ((a : ℝ) : EReal) + mixedPackingDim μ ν q S := by
  rw [nuPackingDim_def, mixedPackingDim_def]
  exact nuDim_le_of_cutoff_comparison
    (fun u ↦ mixedPackingMeasure Fin.elim0 ν 0 u E) (fun t ↦ mixedPackingMeasure μ ν q t E)
    (mixedPackingDim μ ν q S) a
    (fun t ht ↦ nonpos_iff_eq_zero.mp ((mixedPackingMeasure_mono μ ν q t hES).trans_eq
      (mixedPackingMeasure_eq_zero_of_mixedPackingDim_lt μ ν q hν ht)))
    (fun t δ hδ ↦ (mixedPackingMeasure_zero_q μ ν _ E) ▸ hcmp t δ hδ)
    (fun u hu ↦ sInf_le ⟨u, hu, rfl⟩)

section
variable [∀ j, IsProbabilityMeasure (μ j)] [IsProbabilityMeasure ν] {α : ℝ}
  (hν : IsQuasiAhlforsMeasure ν α)
include hν
/-- Hausdorff dimension upper bound on $\overline{\mathcal{K}}^\gamma$ for $q \ge 0$. -/
theorem nuHausdorffDim_upperLevelLe_le {γ q : EuclideanSpace ℝ (Fin k)} (hγ : ∀ j, 0 ≤ γ.ofLp j)
    (hq : ∀ j, 0 ≤ q.ofLp j) {S : Set (EuclideanSpace ℝ (Fin d))} (hS : upperLevelLe μ ν γ ⊆ S) :
    nuHausdorffDim ν (upperLevelLe μ ν γ) ≤
      ((inner ℝ γ q : ℝ) : EReal) + mixedHausdorffDim μ ν q S :=
  nuHausdorffDim_le_of_measure_comparison μ ν hν q hS (inner ℝ γ q) fun t _ hδ ↦
    mixedHausdorffMeasure_nu_le_of_upperLevelLe μ ν hν hγ hq t hδ
/-- Hausdorff dimension upper bound on $\underline{K}_\gamma$ for $q \le 0$. -/
theorem nuHausdorffDim_lowerLevelGe_le {γ q : EuclideanSpace ℝ (Fin k)} (hγ : ∀ j, 0 ≤ γ.ofLp j)
    (hq : ∀ j, q.ofLp j ≤ 0) {S : Set (EuclideanSpace ℝ (Fin d))} (hS : lowerLevelGe μ ν γ ⊆ S) :
    nuHausdorffDim ν (lowerLevelGe μ ν γ) ≤
      ((inner ℝ γ q : ℝ) : EReal) + mixedHausdorffDim μ ν q S :=
  nuHausdorffDim_le_of_measure_comparison μ ν hν q hS (inner ℝ γ q) fun t _ hδ ↦
    mixedHausdorffMeasure_nu_le_of_lowerLevelGe μ ν hν hγ hq t hδ
/-- Hausdorff dimension upper bound on $\overline{\mathcal{K}}^\gamma$ for $q \ge 0$ on the
joint support. -/
theorem nuHausdorffDim_upperLevelLe_le_jointSupport {γ q : EuclideanSpace ℝ (Fin k)}
    (hγ : ∀ j, 0 ≤ γ.ofLp j) (hq : ∀ j, 0 ≤ q.ofLp j) :
    nuHausdorffDim ν (upperLevelLe μ ν γ) ≤
      ((inner ℝ γ q : ℝ) : EReal) + mixedHausdorffDim μ ν q (jointSupport μ ν) :=
  nuHausdorffDim_upperLevelLe_le μ ν hν hγ hq
    ((upperLevelLe_subset_commonSupport μ ν γ).trans (commonSupport_subset_jointSupport μ ν))
/-- Hausdorff dimension upper bound on $\underline{K}_\gamma$ for $q \le 0$ on the joint
support. -/
theorem nuHausdorffDim_lowerLevelGe_le_jointSupport {γ q : EuclideanSpace ℝ (Fin k)}
    (hγ : ∀ j, 0 ≤ γ.ofLp j) (hq : ∀ j, q.ofLp j ≤ 0) :
    nuHausdorffDim ν (lowerLevelGe μ ν γ) ≤
      ((inner ℝ γ q : ℝ) : EReal) + mixedHausdorffDim μ ν q (jointSupport μ ν) :=
  nuHausdorffDim_lowerLevelGe_le μ ν hν hγ hq
    ((lowerLevelGe_subset_commonSupport μ ν γ).trans (commonSupport_subset_jointSupport μ ν))
/-- Coordinatewise Hausdorff upper bound $\dim_\nu(\overline{\mathcal{K}}^\gamma) \le \gamma_i$.
-/
theorem nuHausdorffDim_upperLevelLe_le_coord {γ : EuclideanSpace ℝ (Fin k)}
    (hγ : ∀ j, 0 ≤ γ.ofLp j) (i : Fin k) :
    nuHausdorffDim ν (upperLevelLe μ ν γ) ≤ (γ.ofLp i : EReal) := by
  let q := EuclideanSpace.single i (1 : ℝ)
  have hq : ∀ j, 0 ≤ q.ofLp j := fun j ↦ by by_cases hj : j = i <;> simp [q, hj]
  have hle := nuHausdorffDim_upperLevelLe_le_jointSupport μ ν hν hγ hq
  rwa [inner_single_right, mul_one, mixedHausdorffDim_basisVec μ ν hν i, add_zero] at hle
/-- Packing dimension upper bound on $\overline{\mathcal{K}}^\gamma$ for $q \ge 0$. -/
theorem nuPackingDim_upperLevelLe_le {γ q : EuclideanSpace ℝ (Fin k)} (hγ : ∀ j, 0 ≤ γ.ofLp j)
    (hq : ∀ j, 0 ≤ q.ofLp j) {S : Set (EuclideanSpace ℝ (Fin d))} (hS : upperLevelLe μ ν γ ⊆ S) :
    nuPackingDim ν (upperLevelLe μ ν γ) ≤
      ((inner ℝ γ q : ℝ) : EReal) + mixedPackingDim μ ν q S :=
  nuPackingDim_le_of_measure_comparison μ ν hν q hS (inner ℝ γ q) fun t _ hδ ↦
    mixedPackingMeasure_nu_le_of_upperLevelLe μ ν hν hγ hq t hδ
/-- Packing dimension upper bound on $\underline{K}_\gamma$ for $q \le 0$. -/
theorem nuPackingDim_lowerLevelGe_le {γ q : EuclideanSpace ℝ (Fin k)} (hγ : ∀ j, 0 ≤ γ.ofLp j)
    (hq : ∀ j, q.ofLp j ≤ 0) {S : Set (EuclideanSpace ℝ (Fin d))} (hS : lowerLevelGe μ ν γ ⊆ S) :
    nuPackingDim ν (lowerLevelGe μ ν γ) ≤
      ((inner ℝ γ q : ℝ) : EReal) + mixedPackingDim μ ν q S :=
  nuPackingDim_le_of_measure_comparison μ ν hν q hS (inner ℝ γ q) fun t _ hδ ↦
    mixedPackingMeasure_nu_le_of_lowerLevelGe μ ν hν hγ hq t hδ
/-- Packing dimension upper bound on $\overline{\mathcal{K}}^\gamma$ for $q \ge 0$ on the joint
support. -/
theorem nuPackingDim_upperLevelLe_le_jointSupport {γ q : EuclideanSpace ℝ (Fin k)}
    (hγ : ∀ j, 0 ≤ γ.ofLp j) (hq : ∀ j, 0 ≤ q.ofLp j) :
    nuPackingDim ν (upperLevelLe μ ν γ) ≤
      ((inner ℝ γ q : ℝ) : EReal) + mixedPackingDim μ ν q (jointSupport μ ν) :=
  nuPackingDim_upperLevelLe_le μ ν hν hγ hq
    ((upperLevelLe_subset_commonSupport μ ν γ).trans (commonSupport_subset_jointSupport μ ν))
/-- Packing dimension upper bound on $\underline{K}_\gamma$ for $q \le 0$ on the joint
support. -/
theorem nuPackingDim_lowerLevelGe_le_jointSupport {γ q : EuclideanSpace ℝ (Fin k)}
    (hγ : ∀ j, 0 ≤ γ.ofLp j) (hq : ∀ j, q.ofLp j ≤ 0) :
    nuPackingDim ν (lowerLevelGe μ ν γ) ≤
      ((inner ℝ γ q : ℝ) : EReal) + mixedPackingDim μ ν q (jointSupport μ ν) :=
  nuPackingDim_lowerLevelGe_le μ ν hν hγ hq
    ((lowerLevelGe_subset_commonSupport μ ν γ).trans (commonSupport_subset_jointSupport μ ν))
/-- Coordinatewise packing upper bound $\mathrm{Dim}_\nu(\overline{\mathcal{K}}^\gamma) \le
\gamma_i$. -/
theorem nuPackingDim_upperLevelLe_le_coord {γ : EuclideanSpace ℝ (Fin k)} (hγ : ∀ j, 0 ≤ γ.ofLp j)
    (i : Fin k) : nuPackingDim ν (upperLevelLe μ ν γ) ≤ (γ.ofLp i : EReal) := by
  let q := EuclideanSpace.single i (1 : ℝ)
  have hq : ∀ j, 0 ≤ q.ofLp j := fun j ↦ by by_cases hj : j = i <;> simp [q, hj]
  have hle := nuPackingDim_upperLevelLe_le_jointSupport μ ν hν hγ hq
  rwa [inner_single_right, mul_one, mixedPackingDim_basisVec μ ν hν i, add_zero] at hle
/-- Mixed-sign Hausdorff dimension upper bound on $K(\gamma)$ for arbitrary $q$. -/
theorem nuHausdorffDim_relLevelSet_le {γ : EuclideanSpace ℝ (Fin k)} (hγ : ∀ j, 0 ≤ γ.ofLp j)
    (q : EuclideanSpace ℝ (Fin k)) {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : relLevelSet μ ν γ ⊆ S) : nuHausdorffDim ν (relLevelSet μ ν γ) ≤
      ((inner ℝ γ q : ℝ) : EReal) + mixedHausdorffDim μ ν q S :=
  nuHausdorffDim_le_of_measure_comparison μ ν hν q hS (inner ℝ γ q) fun t _ hδ ↦
    mixedHausdorffMeasure_nu_le_of_subset_relLevelSet μ ν hν hγ q t hδ
      (measurableSet_relLevelSet μ ν hν γ) Subset.rfl
/-- Mixed-sign packing dimension upper bound on $K(\gamma)$ for arbitrary $q$. -/
theorem nuPackingDim_relLevelSet_le {γ : EuclideanSpace ℝ (Fin k)} (hγ : ∀ j, 0 ≤ γ.ofLp j)
    (q : EuclideanSpace ℝ (Fin k)) {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : relLevelSet μ ν γ ⊆ S) : nuPackingDim ν (relLevelSet μ ν γ) ≤
      ((inner ℝ γ q : ℝ) : EReal) + mixedPackingDim μ ν q S :=
  nuPackingDim_le_of_measure_comparison μ ν hν q hS (inner ℝ γ q) fun t _ hδ ↦
    mixedPackingMeasure_nu_le_of_subset_relLevelSet μ ν hν hγ q t hδ
      (measurableSet_relLevelSet μ ν hν γ) Subset.rfl
/-- Hausdorff lower bound $\gamma_i \le \dim_\nu(A)$ on $A \subseteq \underline{K}_\gamma$. -/
theorem le_nuHausdorffDim_of_subset_lowerLevelGe {γ : EuclideanSpace ℝ (Fin k)}
    (hγ : ∀ j, 0 ≤ γ.ofLp j) {A : Set (EuclideanSpace ℝ (Fin d))} (hAm : MeasurableSet A)
    (hA : A ⊆ lowerLevelGe μ ν γ) {i : Fin k} (hμA : 0 < μ i A) :
    (γ.ofLp i : EReal) ≤ nuHausdorffDim ν A := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Fin.pos i)
  refine ereal_add_le_of_forall_pos fun ε hε ↦ ?_
  let q := EuclideanSpace.single i (1 : ℝ)
  have hq : ∀ j, 0 ≤ q.ofLp j := fun j ↦ by by_cases hj : j = i <;> simp [q, hj]
  have hcmp := mixedHausdorffMeasure_le_nu_of_subset_lowerLevelGe μ ν hν hγ hq 0
    (div_pos hε hk_pos) hAm hA
  rw [inner_single_right, mul_one, add_zero,
    show (k : ℝ) * (ε / k) = ε by field_simp [hk_pos.ne'], mixedHausdorffMeasure_zero_q] at hcmp
  have hpos : 0 < mixedHausdorffMeasure Fin.elim0 ν 0 (γ.ofLp i - ε) A :=
    (hμA.trans_le (measure_le_mixedHausdorffMeasure_basisVec μ ν i A)).trans_le hcmp
  rw [nuHausdorffDim_def]
  exact le_mixedHausdorffDim_of_mixedHausdorffMeasure_ne_zero Fin.elim0 ν 0 hν hpos.ne'
/-- Coordinatewise Hausdorff lower bound $\gamma_i \le \dim_\nu(A)$ when $\mu_j(A) > 0$. -/
theorem forall_le_nuHausdorffDim_of_subset_lowerLevelGe {γ : EuclideanSpace ℝ (Fin k)}
    (hγ : ∀ j, 0 ≤ γ.ofLp j) {A : Set (EuclideanSpace ℝ (Fin d))} (hAm : MeasurableSet A)
    (hA : A ⊆ lowerLevelGe μ ν γ) (hμA : ∀ i : Fin k, 0 < μ i A) (i : Fin k) :
    (γ.ofLp i : EReal) ≤ nuHausdorffDim ν A :=
  le_nuHausdorffDim_of_subset_lowerLevelGe μ ν hν hγ hAm hA (hμA i)
/-- Packing lower bound $\gamma_i \le \mathrm{Dim}_\nu(A)$ on $A \subseteq \underline{K}_\gamma$. -/
theorem le_nuPackingDim_of_subset_lowerLevelGe {γ : EuclideanSpace ℝ (Fin k)}
    (hγ : ∀ j, 0 ≤ γ.ofLp j) {A : Set (EuclideanSpace ℝ (Fin d))} (hAm : MeasurableSet A)
    (hA : A ⊆ lowerLevelGe μ ν γ) {i : Fin k} (hμA : 0 < μ i A) :
    (γ.ofLp i : EReal) ≤ nuPackingDim ν A :=
  (le_nuHausdorffDim_of_subset_lowerLevelGe μ ν hν hγ hAm hA hμA).trans
    (mixedHausdorffDim_le_mixedPackingDim Fin.elim0 ν 0 A)
/-- Coordinatewise packing lower bound $\gamma_i \le \mathrm{Dim}_\nu(A)$ when $\mu_j(A) > 0$. -/
theorem forall_le_nuPackingDim_of_subset_lowerLevelGe {γ : EuclideanSpace ℝ (Fin k)}
    (hγ : ∀ j, 0 ≤ γ.ofLp j) {A : Set (EuclideanSpace ℝ (Fin d))} (hAm : MeasurableSet A)
    (hA : A ⊆ lowerLevelGe μ ν γ) (hμA : ∀ i : Fin k, 0 < μ i A) (i : Fin k) :
    (γ.ofLp i : EReal) ≤ nuPackingDim ν A :=
  le_nuPackingDim_of_subset_lowerLevelGe μ ν hν hγ hAm hA (hμA i)

end

end DimensionSpectrum

/-! ### Legendre Bounds, Upper Spectrum Theorem, and Benchmark Witness -/

section LegendreAndSpectrumTheorem

/-- Legendre conjugate
$f^*(\gamma) := \inf_{q \in \mathbb{R}^k} (\langle \gamma, q \rangle + f(q))$. -/
noncomputable def legendreConj {k : ℕ} (f : EuclideanSpace ℝ (Fin k) → EReal)
    (γ : EuclideanSpace ℝ (Fin k)) : EReal :=
  ⨅ q : EuclideanSpace ℝ (Fin k), ((inner ℝ γ q : ℝ) : EReal) + f q
/-- Definitional unfolding of `legendreConj`. -/
theorem legendreConj_def {k : ℕ} (f : EuclideanSpace ℝ (Fin k) → EReal)
    (γ : EuclideanSpace ℝ (Fin k)) :
    legendreConj f γ = ⨅ q : EuclideanSpace ℝ (Fin k), ((inner ℝ γ q : ℝ) : EReal) + f q := rfl
/-- Any nonempty set has $\mathcal{H}_\xi^{0, 0}(E) \ge 1$. -/
theorem one_le_mixedHausdorffMeasure_zero_of_nonempty {d k : ℕ}
    (μ : Fin k → Measure (EuclideanSpace ℝ (Fin d))) (ν : Measure (EuclideanSpace ℝ (Fin d)))
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : E.Nonempty) :
    1 ≤ mixedHausdorffMeasure μ ν 0 0 E := by
  obtain ⟨x₀, hx₀⟩ := hE
  have hpre : 1 ≤ mixedHausdorffPre μ ν 0 0 {x₀} := by
    refine le_trans (le_iInf₂ fun S x ↦ le_iInf₂ fun r hc ↦ ?_)
      (mixedHausdorffPreAux_le_mixedHausdorffPre μ ν 0 0 zero_lt_one {x₀})
    obtain ⟨m, hm, _⟩ := mem_iUnion₂.mp (hc.2 (mem_singleton x₀))
    exact (by simp : (1 : ℝ≥0∞) = mixedBallWeight μ ν 0 0 (x m) (r m)) ▸
      le_tsum (fun i : ↥S ↦ mixedBallWeight μ ν 0 0 (x i.1) (r i.1)) ⟨m, hm⟩
  exact hpre.trans ((mixedHausdorffPre_le_mixedHausdorffMeasure μ ν 0 0 {x₀}).trans
    (mixedHausdorffMeasure_mono μ ν 0 0 (singleton_subset_iff.mpr hx₀)))
/-- Any nonempty set has nonnegative `nuHausdorffDim`. -/
theorem zero_le_nuHausdorffDim_of_nonempty {d : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d)))
    {α : ℝ} (hν : IsQuasiAhlforsMeasure ν α) {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : E.Nonempty) : 0 ≤ nuHausdorffDim ν E := by
  rw [nuHausdorffDim_def]
  exact le_mixedHausdorffDim_of_mixedHausdorffMeasure_ne_zero Fin.elim0 ν 0 hν
    (zero_lt_one.trans_le (one_le_mixedHausdorffMeasure_zero_of_nonempty Fin.elim0 ν hE)).ne'
/-- Any nonempty set has nonnegative `nuPackingDim`. -/
theorem zero_le_nuPackingDim_of_nonempty {d : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d)))
    {α : ℝ} (hν : IsQuasiAhlforsMeasure ν α) {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : E.Nonempty) : 0 ≤ nuPackingDim ν E :=
  (zero_le_nuHausdorffDim_of_nonempty ν hν hE).trans
    (mixedHausdorffDim_le_mixedPackingDim Fin.elim0 ν 0 E)

variable {d k : ℕ} (μ : Fin k → Measure (EuclideanSpace ℝ (Fin d)))
  (ν : Measure (EuclideanSpace ℝ (Fin d)))
/-- Lower Hausdorff slope bound
$\underline{a}_\xi := \sup_{q_i > 0,\, |q| > 0} (-b_\xi(q) / |q|)$. -/
noncomputable def aLowerBound : EReal :=
  ⨆ (q : EuclideanSpace ℝ (Fin k)) (_ : (∀ i, 0 < q.ofLp i) ∧ 0 < ∑ i, q.ofLp i),
    ((1 / (∑ i, q.ofLp i) : ℝ) : EReal) * (-mixedHausdorffDim μ ν q (jointSupport μ ν))
/-- Definitional unfolding of `aLowerBound`. -/
theorem aLowerBound_def : aLowerBound μ ν =
    ⨆ (q : EuclideanSpace ℝ (Fin k)) (_ : (∀ i, 0 < q.ofLp i) ∧ 0 < ∑ i, q.ofLp i),
      ((1 / (∑ i, q.ofLp i) : ℝ) : EReal) * (-mixedHausdorffDim μ ν q (jointSupport μ ν)) := rfl
/-- Upper Hausdorff slope bound
$\overline{a}_\xi := \inf_{q_i < 0,\, |q| < 0} (-b_\xi(q) / |q|)$. -/
noncomputable def aUpperBound : EReal :=
  ⨅ (q : EuclideanSpace ℝ (Fin k)) (_ : (∀ i, q.ofLp i < 0) ∧ ∑ i, q.ofLp i < 0),
    ((1 / (-(∑ i, q.ofLp i)) : ℝ) : EReal) * mixedHausdorffDim μ ν q (jointSupport μ ν)
/-- Definitional unfolding of `aUpperBound`. -/
theorem aUpperBound_def : aUpperBound μ ν =
    ⨅ (q : EuclideanSpace ℝ (Fin k)) (_ : (∀ i, q.ofLp i < 0) ∧ ∑ i, q.ofLp i < 0),
      ((1 / (-(∑ i, q.ofLp i)) : ℝ) : EReal) * mixedHausdorffDim μ ν q (jointSupport μ ν) := rfl
/-- Lower packing slope bound
$\underline{A}_\xi := \sup_{q_i > 0,\, |q| > 0} (-B_\xi(q) / |q|)$. -/
noncomputable def ALowerBound : EReal :=
  ⨆ (q : EuclideanSpace ℝ (Fin k)) (_ : (∀ i, 0 < q.ofLp i) ∧ 0 < ∑ i, q.ofLp i),
    ((1 / (∑ i, q.ofLp i) : ℝ) : EReal) * (-mixedPackingDim μ ν q (jointSupport μ ν))
/-- Definitional unfolding of `ALowerBound`. -/
theorem ALowerBound_def : ALowerBound μ ν =
    ⨆ (q : EuclideanSpace ℝ (Fin k)) (_ : (∀ i, 0 < q.ofLp i) ∧ 0 < ∑ i, q.ofLp i),
      ((1 / (∑ i, q.ofLp i) : ℝ) : EReal) * (-mixedPackingDim μ ν q (jointSupport μ ν)) := rfl
/-- Upper packing slope bound
$\overline{A}_\xi := \inf_{q_i < 0,\, |q| < 0} (-B_\xi(q) / |q|)$. -/
noncomputable def AUpperBound : EReal :=
  ⨅ (q : EuclideanSpace ℝ (Fin k)) (_ : (∀ i, q.ofLp i < 0) ∧ ∑ i, q.ofLp i < 0),
    ((1 / (-(∑ i, q.ofLp i)) : ℝ) : EReal) * mixedPackingDim μ ν q (jointSupport μ ν)
/-- Definitional unfolding of `AUpperBound`. -/
theorem AUpperBound_def : AUpperBound μ ν =
    ⨅ (q : EuclideanSpace ℝ (Fin k)) (_ : (∀ i, q.ofLp i < 0) ∧ ∑ i, q.ofLp i < 0),
      ((1 / (-(∑ i, q.ofLp i)) : ℝ) : EReal) * mixedPackingDim μ ν q (jointSupport μ ν) := rfl

section
variable [∀ j, IsProbabilityMeasure (μ j)] [IsProbabilityMeasure ν] {α : ℝ}
  (hν : IsQuasiAhlforsMeasure ν α)
include hν
/-- General Hausdorff Legendre upper bound
$\dim_\nu(K(\gamma)) \le b_\xi(S, \cdot)^*(\gamma)$. -/
theorem nuHausdorffDim_relLevelSet_le_legendreConj {γ : EuclideanSpace ℝ (Fin k)}
    (hγ : ∀ j, 0 ≤ γ.ofLp j) {S : Set (EuclideanSpace ℝ (Fin d))} (hS : relLevelSet μ ν γ ⊆ S) :
    nuHausdorffDim ν (relLevelSet μ ν γ) ≤ legendreConj (fun q ↦ mixedHausdorffDim μ ν q S) γ :=
  le_iInf fun q ↦ nuHausdorffDim_relLevelSet_le μ ν hν hγ q hS
/-- General packing Legendre upper bound
$\mathrm{Dim}_\nu(K(\gamma)) \le B_\xi(S, \cdot)^*(\gamma)$. -/
theorem nuPackingDim_relLevelSet_le_legendreConj {γ : EuclideanSpace ℝ (Fin k)}
    (hγ : ∀ j, 0 ≤ γ.ofLp j) {S : Set (EuclideanSpace ℝ (Fin d))} (hS : relLevelSet μ ν γ ⊆ S) :
    nuPackingDim ν (relLevelSet μ ν γ) ≤ legendreConj (fun q ↦ mixedPackingDim μ ν q S) γ :=
  le_iInf fun q ↦ nuPackingDim_relLevelSet_le μ ν hν hγ q hS
/-- Hausdorff Legendre upper bound on the joint support
$\dim_\nu(K(\gamma)) \le b_\xi^*(\gamma)$. -/
theorem nuHausdorffDim_relLevelSet_le_legendreConj_jointSupport {γ : EuclideanSpace ℝ (Fin k)}
    (hγ : ∀ j, 0 ≤ γ.ofLp j) :
    nuHausdorffDim ν (relLevelSet μ ν γ) ≤
      legendreConj (fun q ↦ mixedHausdorffDim μ ν q (jointSupport μ ν)) γ :=
  nuHausdorffDim_relLevelSet_le_legendreConj μ ν hν hγ
    ((relLevelSet_subset_commonSupport μ ν γ).trans (commonSupport_subset_jointSupport μ ν))
/-- Packing Legendre upper bound on the joint support
$\mathrm{Dim}_\nu(K(\gamma)) \le B_\xi^*(\gamma)$. -/
theorem nuPackingDim_relLevelSet_le_legendreConj_jointSupport {γ : EuclideanSpace ℝ (Fin k)}
    (hγ : ∀ j, 0 ≤ γ.ofLp j) :
    nuPackingDim ν (relLevelSet μ ν γ) ≤
      legendreConj (fun q ↦ mixedPackingDim μ ν q (jointSupport μ ν)) γ :=
  nuPackingDim_relLevelSet_le_legendreConj μ ν hν hγ
    ((relLevelSet_subset_commonSupport μ ν γ).trans (commonSupport_subset_jointSupport μ ν))
/-- Whenever $K(\gamma)$ is nonempty, $0 \le b_\xi(S, \cdot)^*(\gamma)$. -/
theorem zero_le_legendreConj_hausdorff_of_nonempty {γ : EuclideanSpace ℝ (Fin k)}
    (hγ : ∀ j, 0 ≤ γ.ofLp j) {S : Set (EuclideanSpace ℝ (Fin d))} (hS : relLevelSet μ ν γ ⊆ S)
    (hne : (relLevelSet μ ν γ).Nonempty) :
    0 ≤ legendreConj (fun q ↦ mixedHausdorffDim μ ν q S) γ :=
  (zero_le_nuHausdorffDim_of_nonempty ν hν hne).trans
    (nuHausdorffDim_relLevelSet_le_legendreConj μ ν hν hγ hS)
/-- Whenever $K(\gamma)$ is nonempty, $0 \le B_\xi(S, \cdot)^*(\gamma)$. -/
theorem zero_le_legendreConj_packing_of_nonempty {γ : EuclideanSpace ℝ (Fin k)}
    (hγ : ∀ j, 0 ≤ γ.ofLp j) {S : Set (EuclideanSpace ℝ (Fin d))} (hS : relLevelSet μ ν γ ⊆ S)
    (hne : (relLevelSet μ ν γ).Nonempty) :
    0 ≤ legendreConj (fun q ↦ mixedPackingDim μ ν q S) γ :=
  (zero_le_nuPackingDim_of_nonempty ν hν hne).trans
    (nuPackingDim_relLevelSet_le_legendreConj μ ν hν hγ hS)
/-- If $b_\xi(S, \cdot)^*(\gamma) < 0$, then $K(\gamma) = \emptyset$ and
$\dim_\nu(K(\gamma)) = \bot$. -/
theorem relLevelSet_eq_empty_of_legendreConj_hausdorff_lt_zero {γ : EuclideanSpace ℝ (Fin k)}
    (hγ : ∀ j, 0 ≤ γ.ofLp j) {S : Set (EuclideanSpace ℝ (Fin d))} (hS : relLevelSet μ ν γ ⊆ S)
    (hlt : legendreConj (fun q ↦ mixedHausdorffDim μ ν q S) γ < 0) :
    relLevelSet μ ν γ = ∅ ∧ nuHausdorffDim ν (relLevelSet μ ν γ) = ⊥ :=
  have he : relLevelSet μ ν γ = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx ↦
    hlt.not_ge (zero_le_legendreConj_hausdorff_of_nonempty μ ν hν hγ hS ⟨x, hx⟩)
  ⟨he, by rw [he, nuHausdorffDim_def, mixedHausdorffDim_empty]⟩
/-- If $B_\xi(S, \cdot)^*(\gamma) < 0$, then $K(\gamma) = \emptyset$ and
$\mathrm{Dim}_\nu(K(\gamma)) = \bot$. -/
theorem relLevelSet_eq_empty_of_legendreConj_packing_lt_zero {γ : EuclideanSpace ℝ (Fin k)}
    (hγ : ∀ j, 0 ≤ γ.ofLp j) {S : Set (EuclideanSpace ℝ (Fin d))} (hS : relLevelSet μ ν γ ⊆ S)
    (hlt : legendreConj (fun q ↦ mixedPackingDim μ ν q S) γ < 0) :
    relLevelSet μ ν γ = ∅ ∧ nuPackingDim ν (relLevelSet μ ν γ) = ⊥ :=
  have he : relLevelSet μ ν γ = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx ↦
    hlt.not_ge (zero_le_legendreConj_packing_of_nonempty μ ν hν hγ hS ⟨x, hx⟩)
  ⟨he, by rw [he, nuPackingDim_def, mixedPackingDim_empty]⟩

end

private lemma legendreConj_lt_zero_of_lt_sup_slope [NeZero k]
    (f : EuclideanSpace ℝ (Fin k) → EReal) {γ : EuclideanSpace ℝ (Fin k)}
    (hlt : ∀ i : Fin k, (γ.ofLp i : EReal) <
      ⨆ (q : EuclideanSpace ℝ (Fin k)) (_ : (∀ j, 0 < q.ofLp j) ∧ 0 < ∑ j, q.ofLp j),
        ((1 / (∑ j, q.ofLp j) : ℝ) : EReal) * (-f q)) : legendreConj f γ < 0 := by
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ γ.ofLp i)
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ γ.ofLp i)
  have hMlt := hi₀ ▸ hlt i₀; change (M : EReal) < ⨆ q : EuclideanSpace ℝ (Fin k), _ at hMlt
  rw [lt_iSup_iff] at hMlt; obtain ⟨q, hMlt⟩ := hMlt
  rw [lt_iSup_iff] at hMlt; obtain ⟨⟨hqpos, hsum_pos⟩, hMlt⟩ := hMlt
  have hinner_le : inner ℝ γ q ≤ M * (∑ j : Fin k, q.ofLp j) := by
    rw [inner_eq_sum, Finset.mul_sum]; exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
      (Finset.le_sup' (fun i ↦ γ.ofLp i) (Finset.mem_univ j)) (hqpos j).le
  refine (iInf_le (fun p ↦ ((inner ℝ γ p : ℝ) : EReal) + f p) q).trans_lt ?_
  induction hfq : f q using EReal.rec with
  | bot => simp
  | coe b =>
    rw [hfq, ← EReal.coe_neg, ← EReal.coe_mul, EReal.coe_lt_coe_iff] at hMlt
    have h1 := mul_lt_mul_of_pos_right hMlt hsum_pos
    rw [show ((1 / ∑ j, q.ofLp j) * -b) * ∑ j, q.ofLp j = -b by field_simp [hsum_pos.ne']] at h1
    rw [← EReal.coe_add, ← EReal.coe_zero, EReal.coe_lt_coe_iff]; linarith
  | top => rw [hfq, EReal.neg_top, EReal.coe_mul_bot_of_pos (div_pos one_pos hsum_pos)] at hMlt
           exact (not_lt_bot hMlt).elim
private lemma legendreConj_lt_zero_of_inf_slope_lt [NeZero k]
    (f : EuclideanSpace ℝ (Fin k) → EReal) {γ : EuclideanSpace ℝ (Fin k)} (hlt : ∀ i : Fin k,
      (⨅ (q : EuclideanSpace ℝ (Fin k)) (_ : (∀ j, q.ofLp j < 0) ∧ ∑ j, q.ofLp j < 0),
        ((1 / (-(∑ j, q.ofLp j)) : ℝ) : EReal) * f q) < (γ.ofLp i : EReal)) :
    legendreConj f γ < 0 := by
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ γ.ofLp i)
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i ↦ γ.ofLp i)
  have hmlt := hi₀ ▸ hlt i₀; change (⨅ q : EuclideanSpace ℝ (Fin k), _) < (m : EReal) at hmlt
  rw [iInf_lt_iff] at hmlt; obtain ⟨q, hmlt⟩ := hmlt
  rw [iInf_lt_iff] at hmlt; obtain ⟨⟨hqneg, hsum_neg⟩, hmlt⟩ := hmlt
  have hs_pos : 0 < -(∑ j : Fin k, q.ofLp j) := neg_pos.mpr hsum_neg
  have hinner_le : inner ℝ γ q ≤ m * (∑ j : Fin k, q.ofLp j) := by
    rw [inner_eq_sum, Finset.mul_sum]; exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonpos_right
      (Finset.inf'_le (fun i ↦ γ.ofLp i) (Finset.mem_univ j)) (hqneg j).le
  refine (iInf_le (fun p ↦ ((inner ℝ γ p : ℝ) : EReal) + f p) q).trans_lt ?_
  induction hfq : f q using EReal.rec with
  | bot => simp
  | coe b =>
    rw [hfq, ← EReal.coe_mul, EReal.coe_lt_coe_iff] at hmlt
    have h1 := mul_lt_mul_of_pos_right hmlt hs_pos
    rw [show ((1 / (-(∑ j, q.ofLp j))) * b) * (-(∑ j, q.ofLp j)) = b by
      field_simp [hsum_neg.ne]] at h1
    rw [← EReal.coe_add, ← EReal.coe_zero, EReal.coe_lt_coe_iff]; linarith
  | top => rw [hfq, EReal.coe_mul_top_of_pos (div_pos one_pos hs_pos)] at hmlt
           exact (not_top_lt hmlt).elim
/-- If $\forall i,\; \gamma_i < \underline{a}_\xi$, then $b_\xi^*(\gamma) < 0$. -/
theorem legendreConj_hausdorff_lt_zero_of_lt_aLowerBound [NeZero k]
    {γ : EuclideanSpace ℝ (Fin k)} (hγ : ∀ i : Fin k, (γ.ofLp i : EReal) < aLowerBound μ ν) :
    legendreConj (fun q ↦ mixedHausdorffDim μ ν q (jointSupport μ ν)) γ < 0 :=
  legendreConj_lt_zero_of_lt_sup_slope _ hγ
/-- If $\forall i,\; \overline{a}_\xi < \gamma_i$, then $b_\xi^*(\gamma) < 0$. -/
theorem legendreConj_hausdorff_lt_zero_of_aUpperBound_lt [NeZero k]
    {γ : EuclideanSpace ℝ (Fin k)} (hγ : ∀ i : Fin k, aUpperBound μ ν < (γ.ofLp i : EReal)) :
    legendreConj (fun q ↦ mixedHausdorffDim μ ν q (jointSupport μ ν)) γ < 0 :=
  legendreConj_lt_zero_of_inf_slope_lt _ hγ
/-- If $\forall i,\; \gamma_i < \underline{A}_\xi$, then $B_\xi^*(\gamma) < 0$. -/
theorem legendreConj_packing_lt_zero_of_lt_ALowerBound [NeZero k]
    {γ : EuclideanSpace ℝ (Fin k)} (hγ : ∀ i : Fin k, (γ.ofLp i : EReal) < ALowerBound μ ν) :
    legendreConj (fun q ↦ mixedPackingDim μ ν q (jointSupport μ ν)) γ < 0 :=
  legendreConj_lt_zero_of_lt_sup_slope _ hγ
/-- If $\forall i,\; \overline{A}_\xi < \gamma_i$, then $B_\xi^*(\gamma) < 0$. -/
theorem legendreConj_packing_lt_zero_of_AUpperBound_lt [NeZero k]
    {γ : EuclideanSpace ℝ (Fin k)} (hγ : ∀ i : Fin k, AUpperBound μ ν < (γ.ofLp i : EReal)) :
    legendreConj (fun q ↦ mixedPackingDim μ ν q (jointSupport μ ν)) γ < 0 :=
  legendreConj_lt_zero_of_inf_slope_lt _ hγ
/-- Emptiness and $\dim_\nu(K(\gamma)) = \bot$ outside $[\underline{a}_\xi, \overline{a}_\xi]$. -/
theorem relLevelSet_eq_empty_of_outside_aBounds [NeZero k] [∀ j, IsProbabilityMeasure (μ j)]
    [IsProbabilityMeasure ν] {α : ℝ} (hν : IsQuasiAhlforsMeasure ν α)
    {γ : EuclideanSpace ℝ (Fin k)} (hγ : ∀ j, 0 ≤ γ.ofLp j)
    (hout : (∀ i, (γ.ofLp i : EReal) < aLowerBound μ ν) ∨
      (∀ i, aUpperBound μ ν < (γ.ofLp i : EReal))) :
    relLevelSet μ ν γ = ∅ ∧ nuHausdorffDim ν (relLevelSet μ ν γ) = ⊥ :=
  relLevelSet_eq_empty_of_legendreConj_hausdorff_lt_zero μ ν hν hγ
    ((relLevelSet_subset_commonSupport μ ν γ).trans (commonSupport_subset_jointSupport μ ν))
    (hout.elim (legendreConj_hausdorff_lt_zero_of_lt_aLowerBound μ ν)
      (legendreConj_hausdorff_lt_zero_of_aUpperBound_lt μ ν))
/-- Emptiness and $\mathrm{Dim}_\nu(K(\gamma)) = \bot$ outside
$[\underline{A}_\xi, \overline{A}_\xi]$. -/
theorem relLevelSet_eq_empty_of_outside_ABounds [NeZero k] [∀ j, IsProbabilityMeasure (μ j)]
    [IsProbabilityMeasure ν] {α : ℝ} (hν : IsQuasiAhlforsMeasure ν α)
    {γ : EuclideanSpace ℝ (Fin k)} (hγ : ∀ j, 0 ≤ γ.ofLp j)
    (hout : (∀ i, (γ.ofLp i : EReal) < ALowerBound μ ν) ∨
      (∀ i, AUpperBound μ ν < (γ.ofLp i : EReal))) :
    relLevelSet μ ν γ = ∅ ∧ nuPackingDim ν (relLevelSet μ ν γ) = ⊥ :=
  relLevelSet_eq_empty_of_legendreConj_packing_lt_zero μ ν hν hγ
    ((relLevelSet_subset_commonSupport μ ν γ).trans (commonSupport_subset_jointSupport μ ν))
    (hout.elim (legendreConj_packing_lt_zero_of_lt_ALowerBound μ ν)
      (legendreConj_packing_lt_zero_of_AUpperBound_lt μ ν))
/-- Benchmark witness on $\nu_0 := \lambda^1|_{\overline{B}(0, 1/2)}$:
$K(e_0) = \mathrm{supp}(\nu_0)$. -/
theorem relLevelSet_const_volume_restrict_single :
    let ν₀ := volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2))
    relLevelSet (fun _ : Fin 1 ↦ ν₀) ν₀ (EuclideanSpace.single 0 (1 : ℝ)) = ν₀.support := by
  let ν₀ := volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2))
  have hqa : IsQuasiAhlforsMeasure ν₀ 1 := isQuasiAhlforsMeasure_volume_restrict_closedBall
  ext x; simp only [mem_relLevelSet_iff, mem_commonSupport_iff, Fin.forall_fin_one]
  refine ⟨fun ⟨⟨_, hxν⟩, _⟩ ↦ hxν, fun hxν ↦ ⟨⟨hxν, hxν⟩, ?_⟩⟩
  simp only [PiLp.single_apply, ↓reduceIte, ENNReal.ofReal_one]
  exact ⟨(relLowerDim_self hqa hxν).symm.le, (relUpperDim_self hqa hxν).le⟩
/-- Benchmark witness on $\nu_0 := \lambda^1|_{\overline{B}(0, 1/2)}$:
$\dim_{\nu_0}(K(e_0)) = 1$. -/
theorem nuHausdorffDim_relLevelSet_const_volume_restrict_single :
    let ν₀ := volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2))
    nuHausdorffDim ν₀
      (relLevelSet (fun _ : Fin 1 ↦ ν₀) ν₀ (EuclideanSpace.single 0 (1 : ℝ))) = 1 := by
  intro ν₀; have _ : IsProbabilityMeasure ν₀ := isProbabilityMeasure_volume_restrict_closedBall
  have hrel := relLevelSet_const_volume_restrict_single; dsimp only at hrel
  rw [hrel, nuHausdorffDim_support ν₀ isQuasiAhlforsMeasure_volume_restrict_closedBall]
/-- Benchmark witness on $\nu_0 := \lambda^1|_{\overline{B}(0, 1/2)}$:
$\mathrm{Dim}_{\nu_0}(K(e_0)) = 1$. -/
theorem nuPackingDim_relLevelSet_const_volume_restrict_single :
    let ν₀ := volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2))
    nuPackingDim ν₀
      (relLevelSet (fun _ : Fin 1 ↦ ν₀) ν₀ (EuclideanSpace.single 0 (1 : ℝ))) = 1 := by
  intro ν₀; have _ : IsProbabilityMeasure ν₀ := isProbabilityMeasure_volume_restrict_closedBall
  have hrel := relLevelSet_const_volume_restrict_single; dsimp only at hrel
  rw [hrel, nuPackingDim_support ν₀ isQuasiAhlforsMeasure_volume_restrict_closedBall]
/-- Benchmark Legendre equality on $\nu_0 := \lambda^1|_{\overline{B}(0, 1/2)}$:
$b_{\xi_0}^*(e_0) = 1$. -/
theorem legendreConj_const_volume_restrict_single :
    let ν₀ := volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2))
    legendreConj (fun q ↦ mixedHausdorffDim (fun _ : Fin 1 ↦ ν₀) ν₀ q ν₀.support)
      (EuclideanSpace.single 0 (1 : ℝ)) = 1 := by
  intro ν₀; have _ : IsProbabilityMeasure ν₀ := isProbabilityMeasure_volume_restrict_closedBall
  rw [legendreConj_def]; simp_rw [show ∀ q : EuclideanSpace ℝ (Fin 1),
      ((inner ℝ (EuclideanSpace.single 0 (1 : ℝ)) q : ℝ) : EReal) +
        mixedHausdorffDim (fun _ : Fin 1 ↦ ν₀) ν₀ q ν₀.support = (1 : EReal) from fun q ↦ by
    rw [mixedHausdorffDim_const_support ν₀ isQuasiAhlforsMeasure_volume_restrict_closedBall q,
      Fin.sum_univ_one, inner_eq_sum, Fin.sum_univ_one]
    simp only [PiLp.single_apply, ↓reduceIte, one_mul, ← EReal.coe_add, ← EReal.coe_one]
    congr 1; ring]
  exact ciInf_const
/-- Benchmark slope witness on $\nu_0 := \lambda^1|_{\overline{B}(0, 1/2)}$:
`aLowerBound = 1` and `aUpperBound = 1`. -/
theorem aBounds_const_volume_restrict :
    let ν₀ := volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2))
    aLowerBound (fun _ : Fin 1 ↦ ν₀) ν₀ = 1 ∧ aUpperBound (fun _ : Fin 1 ↦ ν₀) ν₀ = 1 := by
  let ν₀ := volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2))
  have _ : IsProbabilityMeasure ν₀ := isProbabilityMeasure_volume_restrict_closedBall
  have hqa : IsQuasiAhlforsMeasure ν₀ 1 := isQuasiAhlforsMeasure_volume_restrict_closedBall
  have hsup : jointSupport (fun _ : Fin 1 ↦ ν₀) ν₀ = ν₀.support := by
    ext x; simp [jointSupport_def, vectorSupport_eq_iUnion]
  have hmax_div : ∀ ε : ℝ, 0 < ε → 1 / max 1 (2 / ε) ≤ ε / 2 := fun ε hε ↦ by
    rw [div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left (le_max_right (1 : ℝ) (2 / ε)) hε.le,
      div_mul_cancel₀ (2 : ℝ) hε.ne']
  refine ⟨le_antisymm (iSup₂_le fun q ⟨_, hs⟩ ↦ ?_) (le_of_not_gt fun hlt ↦ ?_),
    le_antisymm (le_of_not_gt fun hlt ↦ ?_) (le_iInf₂ fun q ⟨_, hsum⟩ ↦ ?_)⟩
  · rw [hsup, mixedHausdorffDim_const_support ν₀ hqa q, ← EReal.coe_neg, ← EReal.coe_mul,
      ← EReal.coe_one, EReal.coe_le_coe_iff, show (1 / (∑ i : Fin 1, q.ofLp i)) *
        -(1 - ∑ i : Fin 1, q.ofLp i) = 1 - 1 / (∑ i : Fin 1, q.ofLp i) by
        field_simp [hs.ne']; ring]
    linarith [div_pos one_pos hs]
  · rw [← EReal.coe_one] at hlt; obtain ⟨r, hr_lt, hr_one⟩ := exists_real_btwn_ereal hlt
    have hr_lt1 : r < 1 := EReal.coe_lt_coe_iff.mp hr_one
    let n : ℝ := max 1 (2 / (1 - r)); have hn : 0 < n := by positivity
    let q : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 n
    have hs : ∑ i : Fin 1, q.ofLp i = n := by rw [Fin.sum_univ_one]; simp [q]
    have h1n := hmax_div (1 - r) (sub_pos.mpr hr_lt1)
    have hqpos : ∀ i : Fin 1, 0 < q.ofLp i := fun i ↦ by fin_cases i; simpa [q] using hn
    have hval : (r : EReal) < ((1 / n : ℝ) : EReal) * (-mixedHausdorffDim
        (fun _ : Fin 1 ↦ ν₀) ν₀ q (jointSupport (fun _ : Fin 1 ↦ ν₀) ν₀)) := by
      rw [hsup, mixedHausdorffDim_const_support ν₀ hqa q, hs, ← EReal.coe_neg, ← EReal.coe_mul,
        EReal.coe_lt_coe_iff, show (1 / n) * -(1 - n) = 1 - 1 / n by field_simp [hn.ne']; ring]
      linarith [sub_pos.mpr hr_lt1]
    exact hr_lt.not_ge (hval.le.trans (by
      rw [aLowerBound_def, ← hs]; exact le_iSup₂_of_le q ⟨hqpos, hs ▸ hn⟩ le_rfl))
  · rw [← EReal.coe_one] at hlt; obtain ⟨r, hr_one, hr_lt⟩ := exists_real_btwn_ereal hlt
    have hr_gt1 : 1 < r := EReal.coe_lt_coe_iff.mp hr_one
    let n : ℝ := max 1 (2 / (r - 1)); have hn : 0 < n := by positivity
    let q : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (-n)
    have hs : ∑ i : Fin 1, q.ofLp i = -n := by rw [Fin.sum_univ_one]; simp [q]
    have h1n := hmax_div (r - 1) (sub_pos.mpr hr_gt1)
    have hqneg : ∀ i : Fin 1, q.ofLp i < 0 := fun i ↦ by fin_cases i; simp [q]; linarith
    have hval : ((1 / n : ℝ) : EReal) * mixedHausdorffDim (fun _ : Fin 1 ↦ ν₀) ν₀ q
        (jointSupport (fun _ : Fin 1 ↦ ν₀) ν₀) < (r : EReal) := by
      rw [hsup, mixedHausdorffDim_const_support ν₀ hqa q, hs, ← EReal.coe_mul, EReal.coe_lt_coe_iff,
        show (1 / n) * (1 - -n) = 1 + 1 / n by field_simp [hn.ne']; ring]
      linarith [sub_pos.mpr hr_gt1]
    have hle : aUpperBound (fun _ : Fin 1 ↦ ν₀) ν₀ ≤ ((1 / n : ℝ) : EReal) *
        mixedHausdorffDim (fun _ : Fin 1 ↦ ν₀) ν₀ q (jointSupport (fun _ : Fin 1 ↦ ν₀) ν₀) := by
      rw [aUpperBound_def]
      refine iInf₂_le_of_le q ⟨hqneg, by rw [hs]; linarith⟩ ?_
      rw [hs, neg_neg]
    exact hr_lt.not_ge (hle.trans hval.le)
  · rw [hsup, mixedHausdorffDim_const_support ν₀ hqa q, ← EReal.coe_mul, ← EReal.coe_one,
      EReal.coe_le_coe_iff]
    let s : ℝ := ∑ i : Fin 1, q.ofLp i
    rw [show (1 / (-s)) * (1 - s) = -(s⁻¹) + s * s⁻¹ by ring, mul_inv_cancel₀ hsum.ne]
    linarith [neg_pos.mpr (inv_lt_zero.mpr hsum)]

end LegendreAndSpectrumTheorem

end Papers.arxiv_2103_05466
