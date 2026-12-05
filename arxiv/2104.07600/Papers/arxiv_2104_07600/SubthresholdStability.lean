module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brooks Butler, Ciyuan Zhang, Ian Walter,
   Nishant Nair, Raphael Stern, Philip E. Paré, "The Effect of Population Flow on Epidemic
   Spread: Analysis and Control", arXiv:2104.07600 (v1), https://arxiv.org/abs/2104.07600.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_07600.ConsensusAnalysis

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section III (continued): Sub-Threshold Lyapunov Stability and Joint Non-Vacuity

Formalization of the sub-threshold Lyapunov stability analysis for Section III
(``) of Brooks Butler, Ciyuan Zhang, Ian Walter, Nishant Nair, Raphael
Stern, and Philip E. Paré, *"The Effect of Population Flow on Epidemic Spread: Analysis and
Control"* (`arXiv:2104.07600v1`), under standard Lean axioms.

## Main declarations

- **Uniform compartmental metric**: `equilibriumDist` (`ℓ^∞` distance between SEIR states) and
  its nonnegativity and coordinatewise `equilibriumDist_lt_iff` characterization.
- **Discrete Lyapunov descent & sub-threshold stability**: `weightedActiveInfection_step_le` and
  `theorem1_subthreshold_stability` (Lyapunov stability of every healthy equilibrium
  `healthyEquilibriumState α` for `α ∈ [0, 1]` and global attractivity of the equilibrium manifold
  under `β k i ≤ (1 - η) * δ k i` with `η > 0`).
- **Joint intended-domain non-vacuity**: `exists_subthreshold_wellPosed_stronglyConnected_network`
  witnessing that `IsFlowBalanced`, `hμ`, `hy`, `IsKStronglyConnectedNetwork`, `hsub`,
  `IsSimplexState z₀`, active seed `z₀.x 0 ∈ (0, 1]`, and `IsWellPosedParams` hold
  simultaneously on a heterogeneous two-node network (`N = ![10, 20]`).

## Source correspondence (`arXiv2021.tex`, `arXiv:2104.07600v1`)

- `` (lines 692–860): `equilibriumDist`, `weightedActiveInfection_step_le`,
  `theorem1_subthreshold_stability`, `exists_subthreshold_wellPosed_stronglyConnected_network`

## Formalization Notes

In ``, the preprint omits the sub-threshold condition
$\beta_i^k < \delta_i^k$ required for Lyapunov stability of the healthy equilibrium manifold
(see `Papers/arxiv_2104_07600/EquilibriumCounterexamples.lean` for the super-threshold
instability counterexample).
-/

@[expose] public section

namespace Papers.arxiv_2104_07600

section SubthresholdLyapunovStability

variable {n : ℕ}

/-- Uniform `ℓ^∞` compartmental distance `equilibriumDist z w` between two SEIR states. -/
noncomputable def equilibriumDist (z w : PopulationProportions n) : ℝ :=
  ⨆ i : Fin n, max |z.s i - w.s i| (max |z.e i - w.e i| (max |z.x i - w.x i| |z.r i - w.r i|))

lemma equilibriumDist_def (z w : PopulationProportions n) : equilibriumDist z w =
    ⨆ i : Fin n, max |z.s i - w.s i| (max |z.e i - w.e i| (max |z.x i - w.x i| |z.r i - w.r i|)) :=
  rfl

@[simp, grind =] theorem equilibriumDist_apply (z w : PopulationProportions n) :
    equilibriumDist z w = ⨆ i : Fin n,
      max |z.s i - w.s i| (max |z.e i - w.e i| (max |z.x i - w.x i| |z.r i - w.r i|)) := rfl

/-- Nonnegativity of `equilibriumDist`. -/
theorem equilibriumDist_nonneg (z w : PopulationProportions n) : 0 ≤ equilibriumDist z w := by
  rw [equilibriumDist_apply]; rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact le_ciSup_of_le (Set.Finite.bddAbove (Set.finite_range _)) ⟨0, hn⟩
      (le_max_of_le_left (abs_nonneg _))

/-- Coordinatewise characterization of `equilibriumDist z w < ε` for `ε > 0`. -/
theorem equilibriumDist_lt_iff {z w : PopulationProportions n} {ε : ℝ} (hε : 0 < ε) :
    equilibriumDist z w < ε ↔ ∀ i : Fin n,
      |z.s i - w.s i| < ε ∧ |z.e i - w.e i| < ε ∧ |z.x i - w.x i| < ε ∧ |z.r i - w.r i| < ε := by
  rw [equilibriumDist_apply]; rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hε]
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    refine ⟨fun h i ↦ by simpa [max_lt_iff, and_assoc] using
      (le_ciSup (Set.Finite.bddAbove (Set.finite_range _)) i).trans_lt h, fun h ↦ ?_⟩
    obtain ⟨i₀, _, hi₀⟩ := Finset.univ.exists_max_image (fun i : Fin n ↦ max |z.s i - w.s i|
      (max |z.e i - w.e i| (max |z.x i - w.x i| |z.r i - w.r i|))) Finset.univ_nonempty
    exact (ciSup_le fun i ↦ hi₀ i (Finset.mem_univ i)).trans_lt
      (by simpa [max_lt_iff, and_assoc] using h i₀)

/-- Sub-threshold discrete Lyapunov step inequality for total active infection
`V(z) = weightedExposed N z + weightedInfected N z`. -/
theorem weightedActiveInfection_step_le {h : ℝ} {N β σ δ : Fin n → ℝ}
    {F : Matrix (Fin n) (Fin n) ℝ} {px : Fin n → ℝ} {z : PopulationProportions n}
    (hh : 0 ≤ h) (hN : ∀ i, 0 < N i) (hF : ∀ i j, 0 ≤ F i j) (hpx : ∀ i, 0 ≤ px i)
    (hx : ∀ i, 0 ≤ z.x i) (hs : ∀ i, z.s i ≤ 1) (hle : ∀ i, px i * z.x i ≤ outflowRate N F i)
    (hβ : ∀ i, 0 ≤ β i) {η : ℝ} (hsub : ∀ i, β i ≤ (1 - η) * δ i) :
    weightedExposed N (seirFlowStep h N β σ δ F px z) +
        weightedInfected N (seirFlowStep h N β σ δ F px z) ≤
      weightedExposed N z + weightedInfected N z -
        η * h * ∑ i : Fin n, N i * δ i * z.x i := by
  have hNe : ∀ i, N i ≠ 0 := fun i ↦ (hN i).ne'
  rw [weightedExposed_seirFlowStep hNe hF hpx hx hle,
    weightedInfected_seirFlowStep hNe hF hpx hx hle]
  have hsum : ∑ i : Fin n, N i * β i * z.x i * z.s i ≤
      (1 - η) * ∑ i : Fin n, N i * δ i * z.x i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 : N i * β i * z.x i * z.s i ≤ N i * β i * z.x i * 1 :=
      mul_le_mul_of_nonneg_left (hs i) (mul_nonneg (mul_nonneg (hN i).le (hβ i)) (hx i))
    have h2 : N i * β i * z.x i ≤ N i * ((1 - η) * δ i) * z.x i :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hsub i) (hN i).le) (hx i)
    linarith
  have hmul : h * (∑ i : Fin n, N i * β i * z.x i * z.s i - ∑ i : Fin n, N i * δ i * z.x i) ≤
      h * ((1 - η) * ∑ i : Fin n, N i * δ i * z.x i - ∑ i : Fin n, N i * δ i * z.x i) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_right hsum _) hh
  have heq : h * ((1 - η) * ∑ i : Fin n, N i * δ i * z.x i - ∑ i : Fin n, N i * δ i * z.x i) =
      -(η * h * ∑ i : Fin n, N i * δ i * z.x i) := by ring
  linarith

private lemma subthreshold_lyapunov_traj_bounds {h : ℝ} {N : Fin n → ℝ}
    {β σ δ : ℕ → Fin n → ℝ} {F : ℕ → Matrix (Fin n) (Fin n) ℝ} {px : ℕ → Fin n → ℝ}
    {z₀ : PopulationProportions n} (hbal : IsFlowBalanced F)
    (hwp : IsWellPosedParams h N β σ δ F px z₀) (hz₀ : IsSimplexState z₀)
    {η : ℝ} (hη : 0 < η) (hsub : ∀ k i, β k i ≤ (1 - η) * δ k i) (k : ℕ) :
    let z := seirFlowTraj h N β σ δ F px z₀
    weightedExposed N (z k) + weightedInfected N (z k) ≤
      weightedExposed N z₀ + weightedInfected N z₀ ∧
    weightedSusceptible N z₀ - (weightedExposed N z₀ + weightedInfected N z₀) / η ≤
      weightedSusceptible N (z k) := by
  have ⟨hh, hN, hF, _, hpx, hpaper, hextra⟩ := hwp
  let z := seirFlowTraj h N β σ δ F px z₀
  let V : ℕ → ℝ := fun m ↦ weightedExposed N (z m) + weightedInfected N (z m)
  have hstep : ∀ m, V (m + 1) ≤ V m - η * (h * ∑ i : Fin n, N i * δ m i * (z m).x i) ∧
      0 ≤ h * ∑ i : Fin n, N i * δ m i * (z m).x i := fun m ↦ by
    have hzm := (isSimplexState_iff _).mp (isSimplexState_seirFlowTraj hbal hwp hz₀ m)
    have hV := weightedActiveInfection_step_le (σ := σ m) hh.le hN (hF m) (fun i ↦ (hpx m i).1)
      (fun i ↦ (hzm i).2.2.1.1) (fun i ↦ (hzm i).1.2) (fun i ↦ (hextra m i).2.1)
      (fun i ↦ (hpaper m i).1.le) (hsub m)
    exact ⟨by dsimp only [V, z]; rw [seirFlowTraj_succ]; linarith,
      mul_nonneg hh.le (Finset.sum_nonneg fun i _ ↦
        mul_nonneg (mul_nonneg (hN i).le (hpaper m i).2.1.le) (hzm i).2.2.1.1)⟩
  have hV_le : V k ≤ V 0 :=
    (antitone_nat_of_succ_le fun m ↦ by linarith [(hstep m).1, mul_nonneg hη.le (hstep m).2])
      (Nat.zero_le k)
  have hSV_mono : ∀ m, weightedSusceptible N (z m) - V m / η ≤
      weightedSusceptible N (z (m + 1)) - V (m + 1) / η := fun m ↦ by
    have hzm := (isSimplexState_iff _).mp (isSimplexState_seirFlowTraj hbal hwp hz₀ m)
    have ha := weightedActive_seirFlowStep (h := h) (β := β m) (σ := σ m) (δ := δ m)
      (fun i ↦ (hN i).ne') (hF m) (fun i ↦ (hpx m i).1) (fun i ↦ (hzm i).2.2.1.1)
      (fun i ↦ (hextra m i).2.1)
    have hact : weightedSusceptible N (z (m + 1)) + V (m + 1) =
        weightedSusceptible N (z m) + V m - h * ∑ i : Fin n, N i * δ m i * (z m).x i := by
      dsimp only [V, z]; rw [seirFlowTraj_succ]; linarith
    have hS_inc : weightedSusceptible N (z m) - weightedSusceptible N (z (m + 1)) ≤
        h * ∑ i : Fin n, N i * δ m i * (z m).x i := by
      linarith [(hstep m).1, mul_nonneg hη.le (hstep m).2]
    have hV_dec : h * ∑ i : Fin n, N i * δ m i * (z m).x i ≤ V m / η - V (m + 1) / η := by
      rw [← sub_div]; exact (le_div_iff₀ hη).mpr (by linarith [(hstep m).1])
    linarith [(hstep m).2]
  have hSV_all : ∀ m, weightedSusceptible N (z 0) - V 0 / η ≤
      weightedSusceptible N (z m) - V m / η := fun m ↦ by
    induction m with
    | zero => exact le_rfl
    | succ m ih => exact ih.trans (hSV_mono m)
  have hSV_k := hSV_all k
  have hzk := (isSimplexState_iff _).mp (isSimplexState_seirFlowTraj hbal hwp hz₀ k)
  have hVk_div_nn : 0 ≤ V k / η := div_nonneg (add_nonneg
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hN i).le (hzk i).2.1.1)
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hN i).le (hzk i).2.2.1.1)) hη.le
  dsimp only [V, z] at hV_le hSV_k
  rw [seirFlowTraj_zero] at hV_le hSV_k
  exact ⟨hV_le, by linarith⟩

/-- Under balanced flows, uniform positive progression/recovery bounds, uniform positive
diagonal/coupling entry bounds, `K`-strong connectivity, and the sub-threshold condition
`β k i ≤ (1 - η) * δ k i` (`η > 0`), every healthy equilibrium `healthyEquilibriumState α`
(`α ∈ [0, 1]`) is Lyapunov stable and the healthy equilibrium manifold is globally attractive on
all well-posed simplex trajectories. -/
theorem theorem1_subthreshold_stability {h : ℝ} {N : Fin n → ℝ}
    {β σ δ : ℕ → Fin n → ℝ} {F : ℕ → Matrix (Fin n) (Fin n) ℝ} {px : ℕ → Fin n → ℝ}
    {K : ℕ} (hbal : IsFlowBalanced F)
    (hμ : ∃ μ : ℝ, 0 < μ ∧ ∀ k i, μ ≤ h * σ k i ∧ μ ≤ h * δ k i)
    (hy : ∃ y : ℝ, 0 < y ∧ (∀ k i, y ≤ 1 - h * outflowRate N (F k) i) ∧
      (∀ k i j, 0 < F k i j → y ≤ h * (F k i j / N i)))
    (hconn : IsKStronglyConnectedNetwork N F K)
    (hsub : ∃ η : ℝ, 0 < η ∧ ∀ k i, β k i ≤ (1 - η) * δ k i) :
    (∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ ε > 0, ∃ δ₀ > 0, ∀ z₀ : PopulationProportions n,
      IsSimplexState z₀ → IsWellPosedParams h N β σ δ F px z₀ →
      (∀ i, |z₀.s i - α| < δ₀ ∧ z₀.e i < δ₀ ∧ z₀.x i < δ₀ ∧ |z₀.r i - (1 - α)| < δ₀) →
      ∀ k i, |(seirFlowTraj h N β σ δ F px z₀ k).s i - α| < ε ∧
        (seirFlowTraj h N β σ δ F px z₀ k).e i < ε ∧
        (seirFlowTraj h N β σ δ F px z₀ k).x i < ε ∧
        |(seirFlowTraj h N β σ δ F px z₀ k).r i - (1 - α)| < ε) ∧
    (∀ z₀ : PopulationProportions n, IsSimplexState z₀ → IsWellPosedParams h N β σ δ F px z₀ →
      ∃ α ∈ Set.Icc (0 : ℝ) 1, ∀ i,
        Filter.Tendsto (fun k ↦ (seirFlowTraj h N β σ δ F px z₀ k).s i) Filter.atTop (nhds α) ∧
        Filter.Tendsto (fun k ↦ (seirFlowTraj h N β σ δ F px z₀ k).e i) Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun k ↦ (seirFlowTraj h N β σ δ F px z₀ k).x i) Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun k ↦ (seirFlowTraj h N β σ δ F px z₀ k).r i) Filter.atTop
          (nhds (1 - α))) := by
  refine ⟨fun α _ ε hε ↦ ?_,
    fun z₀ hz₀ hwp ↦ theorem1_equilibrium_convergence hbal hwp hz₀ hμ hy hconn⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, zero_lt_one, fun _ _ _ _ _ i ↦ i.elim0⟩
  · by_cases hw : ∃ z_w : PopulationProportions n, IsWellPosedParams h N β σ δ F px z_w
    · obtain ⟨z_w, hh, hN, hF, hdiag, hpx, _, _⟩ := hw
      have hne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      obtain ⟨y, hy_pos, hy_diag, hy_off⟩ := hy
      obtain ⟨η, hη, hsub_bd⟩ := hsub
      have hγ_le : ∀ k i, h * outflowRate N (F k) i ≤ 1 := fun k i ↦ by linarith [hy_diag k i]
      let Q : ℕ → Matrix (Fin n) (Fin n) ℝ := fun k ↦ susceptibleFlowMatrix h N (F k)
      obtain ⟨hQ, hQ_diag, hQ_pos, hconnQ⟩ :=
        susceptibleFlowMatrix_chain_assumptions hy_pos hh hN hF hbal hy_diag hy_off hconn
      set W : ℝ := ∑ j : Fin n, N j
      have hW_pos : 0 < W := Finset.sum_pos (fun j _ ↦ hN j) Finset.univ_nonempty
      set Nmin : ℝ := Finset.univ.inf' Finset.univ_nonempty N
      have hNmin_pos : 0 < Nmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hN i
      set C_ex : ℝ := 2 * W / Nmin
      have hC_ex_pos : 0 < C_ex := div_pos (mul_pos two_pos hW_pos) hNmin_pos
      set L : ℕ := (Fintype.card (Fin n) - 1) * K
      have hyL_pos : 0 < y ^ L := pow_pos hy_pos L
      have hyL_le1 : y ^ L ≤ 1 := pow_le_one₀ hy_pos.le (by
        have hγ0 : 0 ≤ h * outflowRate N (F 0) ⟨0, hn⟩ :=
          mul_nonneg hh.le (outflowRate_nonneg (hN ⟨0, hn⟩).le fun j _ ↦ hF 0 j ⟨0, hn⟩)
        linarith [hγ_le 0 ⟨0, hn⟩, hy_diag 0 ⟨0, hn⟩])
      set C_u : ℝ := (h + 2) * (∑ j : Fin n, (1 + N j / Nmin)) * C_ex
      have hC_u_nn : 0 ≤ C_u := mul_nonneg (mul_nonneg (by linarith)
        (Finset.sum_nonneg fun j _ ↦ add_nonneg zero_le_one
          (div_nonneg (hN j).le hNmin_pos.le))) hC_ex_pos.le
      set C_span : ℝ := 2 + 2 * (L : ℝ) * ((y ^ L)⁻¹ + 1) * C_u
      have hC_span_pos : 0 < C_span := by positivity
      set C_total : ℝ := C_span + 1 + 2 / η + 2 * C_ex + 1
      have hC_total_pos : 0 < C_total := by positivity
      refine ⟨ε / C_total, div_pos hε hC_total_pos, fun z₀ hz₀ hwp hinit k i ↦ ?_⟩
      set δ₀ : ℝ := ε / C_total; have hδ₀_pos : 0 < δ₀ := div_pos hε hC_total_pos
      set z := seirFlowTraj h N β σ δ F px z₀
      have hzk : ∀ m i, (z m).s i ∈ Set.Icc 0 1 ∧ (z m).e i ∈ Set.Icc 0 1 ∧
          (z m).x i ∈ Set.Icc 0 1 ∧ (z m).r i ∈ Set.Icc 0 1 ∧ nodeMass (z m) i = 1 :=
        fun m ↦ (isSimplexState_iff _).mp (isSimplexState_seirFlowTraj hbal hwp hz₀ m)
      have hlyap := fun m ↦ subthreshold_lyapunov_traj_bounds hbal hwp hz₀ hη hsub_bd m
      have hV0_lt : weightedExposed N z₀ + weightedInfected N z₀ < 2 * W * δ₀ := by
        rw [weightedExposed_apply, weightedInfected_apply, ← Finset.sum_add_distrib]
        simp_rw [← mul_add]
        have hsum_lt : ∑ j : Fin n, N j * (z₀.e j + z₀.x j) < ∑ j : Fin n, N j * (2 * δ₀) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦
            mul_lt_mul_of_pos_left (by linarith [(hinit j).2.1, (hinit j).2.2.1]) (hN j)
        rw [← Finset.sum_mul] at hsum_lt; change _ < W * (2 * δ₀) at hsum_lt; linarith
      have hex_lt : ∀ m j, (z m).e j < C_ex * δ₀ ∧ (z m).x j < C_ex * δ₀ := fun m j ↦ by
        have hcomp : ∀ a b : Fin n → ℝ, (∀ l, 0 ≤ a l) → (∀ l, 0 ≤ b l) →
            Nmin * a j ≤ (∑ l, N l * a l) + ∑ l, N l * b l := fun a b ha hb ↦ by
          have h1 := mul_le_mul_of_nonneg_right (Finset.inf'_le N (Finset.mem_univ j)) (ha j)
          have h2 := Finset.single_le_sum
            (fun l _ ↦ mul_nonneg (hN l).le (ha l)) (Finset.mem_univ j)
          have h3 : 0 ≤ ∑ l : Fin n, N l * b l :=
            Finset.sum_nonneg fun l _ ↦ mul_nonneg (hN l).le (hb l)
          simpa using add_le_add (h1.trans h2) h3
        have hV_lt : (∑ l, N l * (z m).e l) + (∑ l, N l * (z m).x l) < Nmin * (C_ex * δ₀) := by
          have heq : Nmin * (C_ex * δ₀) = 2 * W * δ₀ := by simp only [C_ex]; field_simp
          rw [← weightedExposed_apply, ← weightedInfected_apply]; linarith [(hlyap m).1]
        exact ⟨lt_of_mul_lt_mul_left ((hcomp _ _ (fun l ↦ (hzk m l).2.1.1)
            (fun l ↦ (hzk m l).2.2.1.1)).trans_lt hV_lt) hNmin_pos.le,
          lt_of_mul_lt_mul_left ((hcomp _ _ (fun l ↦ (hzk m l).2.2.1.1)
            (fun l ↦ (hzk m l).2.1.1)).trans_lt (add_comm (∑ l, N l * (z m).e l)
              (∑ l, N l * (z m).x l) ▸ hV_lt)) hNmin_pos.le⟩
      have hu_bd : ∀ m, ‖susceptiblePerturbation h N β F px z m‖ ≤ C_u * δ₀ := fun m ↦ by
        have h1 := norm_susceptiblePerturbation_le_of_pos hh hN hF hpx
          (fun t j ↦ (hwp.2.2.2.2.2.1 t j).1.le)
          (fun t j ↦ (hwp.2.2.2.2.2.1 t j).2.2.2.1.2) hγ_le
          (isSimplexState_seirFlowTraj hbal hwp hz₀) m
        have hsum_le : ∑ j : Fin n, (1 + N j / Nmin) * (z m).x j ≤
            (∑ j : Fin n, (1 + N j / Nmin)) * (C_ex * δ₀) := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hex_lt m j).2.le
            (add_nonneg zero_le_one (div_nonneg (hN j).le hNmin_pos.le))
        have h2 := mul_le_mul_of_nonneg_left hsum_le (by linarith : 0 ≤ h + 2)
        have h3 : (h + 2) * ((∑ j : Fin n, (1 + N j / Nmin)) * (C_ex * δ₀)) = C_u * δ₀ := by
          simp only [C_u]; ring
        linarith
      have hsp0 : Matrix.spanSeminorm z₀.s ≤ 2 * δ₀ := Matrix.spanSeminorm_le_iff.mpr fun a b ↦ by
        linarith [(abs_lt.mp (hinit a).1).1, (abs_lt.mp (hinit a).1).2,
          (abs_lt.mp (hinit b).1).1, (abs_lt.mp (hinit b).1).2]
      have hsp_k : Matrix.spanSeminorm (z k).s ≤ C_span * δ₀ := by
        have hbd := PaperLib.Matrix.spanSeminorm_le_of_mulVec_add_bound (x := fun m ↦ (z m).s)
          (u := susceptiblePerturbation h N β F px z) hQ hy_pos hQ_diag hQ_pos hconnQ
          (fun m ↦ seirFlowTraj_s_succ_eq_mulVec_add h N β σ δ F px z₀
            (fun j ↦ (hN j).ne') hF hdiag m) (mul_nonneg hC_u_nn hδ₀_pos.le) hu_bd k
        have h1 : (1 - y ^ L) ^ (k / L) * Matrix.spanSeminorm (z 0).s ≤ 1 * (2 * δ₀) := by
          change (1 - y ^ L) ^ (k / L) * Matrix.spanSeminorm z₀.s ≤ 1 * (2 * δ₀)
          exact mul_le_mul (pow_le_one₀ (sub_nonneg.mpr hyL_le1) (sub_le_self 1 hyL_pos.le)) hsp0
            (Matrix.spanSeminorm_nonneg _) zero_le_one
        have heq : 1 * (2 * δ₀) + 2 * (L : ℝ) * ((y ^ L)⁻¹ + 1) * (C_u * δ₀) = C_span * δ₀ := by
          simp only [C_span]; ring
        linarith
      have hs_mean_diff : |(z k).s i - weightedSusceptible N (z k) / W| ≤ C_span * δ₀ := by
        have hid' : (z k).s i - weightedSusceptible N (z k) / W =
            (∑ j : Fin n, N j * ((z k).s i - (z k).s j)) / W := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, weightedSusceptible_apply]
          rw [sub_div, mul_div_cancel_left₀ _ hW_pos.ne']
        rw [hid', abs_div, abs_of_pos hW_pos, div_le_iff₀ hW_pos]
        calc |∑ j : Fin n, N j * ((z k).s i - (z k).s j)|
            ≤ ∑ j : Fin n, |N j * ((z k).s i - (z k).s j)| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j : Fin n, N j * |(z k).s i - (z k).s j| :=
              Finset.sum_congr rfl fun j _ ↦ by rw [abs_mul, abs_of_pos (hN j)]
          _ ≤ ∑ j : Fin n, N j * Matrix.spanSeminorm (z k).s := Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_left (Matrix.abs_sub_le_spanSeminorm (z k).s i j) (hN j).le
          _ = Matrix.spanSeminorm (z k).s * W := by rw [← Finset.sum_mul, mul_comm]
          _ ≤ (C_span * δ₀) * W := mul_le_mul_of_nonneg_right hsp_k hW_pos.le
      have hSw_upper : weightedSusceptible N (z k) < W * α + W * δ₀ := by
        have hanti : weightedSusceptible N (z k) ≤ weightedSusceptible N z₀ := by
          simpa [z, seirFlowTraj_zero] using
            weightedSusceptible_antitone hbal hwp hz₀ (Nat.zero_le k)
        have hlt : ∑ j : Fin n, N j * z₀.s j < ∑ j : Fin n, N j * (α + δ₀) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦
            mul_lt_mul_of_pos_left (by linarith [(abs_lt.mp (hinit j).1).2]) (hN j)
        have hW_add : ∑ j : Fin n, N j * (α + δ₀) = W * α + W * δ₀ := by
          rw [← Finset.sum_mul]; have hW : (∑ j : Fin n, N j) = W := rfl; rw [hW]; ring
        simp_rw [weightedSusceptible_apply] at hanti ⊢; linarith
      have hSw_lower : W * α - W * δ₀ - (2 * W * δ₀) / η < weightedSusceptible N (z k) := by
        have hlow := (hlyap k).2
        have hlt0 : ∑ j : Fin n, N j * (α - δ₀) < ∑ j : Fin n, N j * z₀.s j :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦
            mul_lt_mul_of_pos_left (by linarith [(abs_lt.mp (hinit j).1).1]) (hN j)
        have hW_sub : ∑ j : Fin n, N j * (α - δ₀) = W * α - W * δ₀ := by
          rw [← Finset.sum_mul]; have hW : (∑ j : Fin n, N j) = W := rfl; rw [hW]; ring
        rw [weightedSusceptible_apply] at hlow
        linarith [div_lt_div_of_pos_right hV0_lt hη]
      have hSw_mean_abs : |weightedSusceptible N (z k) / W - α| < (1 + 2 / η) * δ₀ := by
        have hW_ne : W ≠ 0 := hW_pos.ne'
        have heq1 : (W * α + W * δ₀) / W = α + δ₀ := by field_simp
        have heq2 : (W * α - W * δ₀ - (2 * W * δ₀) / η) / W = α - (1 + 2 / η) * δ₀ := by
          field_simp; ring
        have h1 := (div_lt_div_of_pos_right hSw_upper hW_pos).trans_eq heq1
        have h2 := heq2.symm.trans_lt (div_lt_div_of_pos_right hSw_lower hW_pos)
        have h2η_nn : 0 ≤ (2 / η) * δ₀ := mul_nonneg (div_nonneg two_pos.le hη.le) hδ₀_pos.le
        rw [abs_lt]; constructor <;> linarith
      have hs_abs : |(z k).s i - α| < (C_span + 1 + 2 / η) * δ₀ := by
        linarith [abs_sub_le ((z k).s i) (weightedSusceptible N (z k) / W) α]
      have hC_eq : C_total * δ₀ = ε := mul_div_cancel₀ ε hC_total_pos.ne'
      have h2η_pos : 0 < 2 / η := div_pos two_pos hη
      have hbd1 := mul_lt_mul_of_pos_right (by linarith : C_span + 1 + 2 / η < C_total) hδ₀_pos
      have hbd2 := mul_lt_mul_of_pos_right (by linarith : C_ex < C_total) hδ₀_pos
      have hbd3 := mul_lt_mul_of_pos_right
        (by linarith : C_span + 1 + 2 / η + 2 * C_ex < C_total) hδ₀_pos
      refine ⟨by linarith, by linarith [(hex_lt k i).1], by linarith [(hex_lt k i).2], ?_⟩
      have hmass := (hzk k i).2.2.2.2; rw [nodeMass_apply] at hmass
      have hreq : (z k).r i - (1 - α) = -((z k).s i - α) - (z k).e i - (z k).x i := by linarith
      have hrabs : |(z k).r i - (1 - α)| ≤ |(z k).s i - α| + (z k).e i + (z k).x i := by
        rw [hreq, abs_le]
        constructor <;> linarith [le_abs_self ((z k).s i - α), neg_abs_le ((z k).s i - α),
          (hzk k i).2.1.1, (hzk k i).2.2.1.1]
      linarith [(hex_lt k i).1, (hex_lt k i).2]
    · exact ⟨1, zero_lt_one, fun z₀ _ hwp ↦ absurd ⟨z₀, hwp⟩ hw⟩

/-- Joint intended-domain non-vacuity witness showing that all hypotheses of
`theorem1_equilibrium_convergence_with_active_seed` and `theorem1_subthreshold_stability` are
simultaneously satisfied on a heterogeneous `2`-node epidemic network (`N = ![10, 20]`) with active
exposed and infected compartments. -/
theorem exists_subthreshold_wellPosed_stronglyConnected_network :
    ∃ (h : ℝ) (N : Fin 2 → ℝ) (β σ δ : ℕ → Fin 2 → ℝ)
      (F : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (px : ℕ → Fin 2 → ℝ)
      (z₀ : PopulationProportions 2) (K : ℕ),
      IsSimplexState z₀ ∧ (∃ i : Fin 2, z₀.x i ∈ Set.Ioc 0 1 ∨ z₀.e i ∈ Set.Ioc 0 1) ∧
        IsFlowBalanced F ∧ IsWellPosedParams h N β σ δ F px z₀ ∧
        IsKStronglyConnectedNetwork N F K ∧
        (∃ μ : ℝ, 0 < μ ∧ ∀ k i, μ ≤ h * σ k i ∧ μ ≤ h * δ k i) ∧
        (∃ y : ℝ, 0 < y ∧ (∀ k i, y ≤ 1 - h * outflowRate N (F k) i) ∧
          (∀ k i j, 0 < F k i j → y ≤ h * (F k i j / N i))) ∧
        (∃ η : ℝ, 0 < η ∧ ∀ k i, β k i ≤ (1 - η) * δ k i) := by
  let h : ℝ := 1 / 2
  let N : Fin 2 → ℝ := ![10, 20]
  let β : ℕ → Fin 2 → ℝ := fun _ _ ↦ 1 / 4
  let σ : ℕ → Fin 2 → ℝ := fun _ _ ↦ 1 / 4
  let δ : ℕ → Fin 2 → ℝ := fun _ _ ↦ 1 / 2
  let F : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.of fun i j ↦ if i = j then 0 else 1
  let px : ℕ → Fin 2 → ℝ := fun _ _ ↦ 1 / 20
  let z₀ : PopulationProportions 2 :=
    { s := ![1 / 2, 1 / 2], e := ![1 / 4, 0], x := ![1 / 4, 0], r := ![0, 1 / 2] }
  have hN : ∀ i : Fin 2, 0 < N i := fun i ↦ by fin_cases i <;> norm_num [N]
  have hF : ∀ k (i j : Fin 2), 0 ≤ F k i j := fun k i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [F]
  have hdiag : ∀ k (i : Fin 2), F k i i = 0 := fun k i ↦ by simp [F]
  have hbal : IsFlowBalanced F := fun k i ↦ by fin_cases i <;> simp [F]
  have hγ : ∀ k (i : Fin 2), outflowRate N (F k) i = if i = 0 then 1 / 10 else 1 / 20 := by
    intro k i; fin_cases i <;> simp [outflowRate_apply, F, N]
  have hz₀ : IsSimplexState z₀ := by
    rw [isSimplexState_iff]; intro i; fin_cases i
    · simp [nodeMass_apply, z₀]; norm_num
    · simp [nodeMass_apply, z₀]; norm_num
  have hwp := (isWellPosedParams_of_static_bound (Xmax := 1 / 2) (h := h) (N := N) (β := β)
    (σ := σ) (δ := δ) (F := F) (px := px) (z₀ := z₀) (by norm_num [h]) hN hF hdiag hbal
    (fun _ _ ↦ by norm_num [β]) (fun _ _ ↦ by norm_num [δ]) (fun _ _ ↦ by norm_num [σ])
    (fun k i ↦ by rw [hγ k i]; fin_cases i <;> simp [px] <;> norm_num)
    hz₀ ⟨by norm_num, by norm_num⟩ (fun i ↦ by fin_cases i <;> simp [z₀]; norm_num)
    (fun k i ↦ by rw [hγ k i]; fin_cases i <;> simp [σ, δ, px] <;> norm_num)
    (fun k i ↦ by rw [hγ k i]; fin_cases i <;> simp [h, β, σ, δ, px] <;> norm_num)).2
  have hconn : IsKStronglyConnectedNetwork N F 1 := by
    rw [isKStronglyConnectedNetwork_iff_pos_flow hN hF]
    refine ⟨le_rfl, fun k u v ↦ ?_⟩
    fin_cases u <;> fin_cases v <;> first
      | exact .refl
      | exact .single ⟨by decide, k, Finset.mem_Ico.mpr ⟨le_rfl, Nat.lt_succ_self k⟩,
          by simp [F]⟩
  refine ⟨h, N, β, σ, δ, F, px, z₀, 1, hz₀, ⟨0, Or.inl ⟨by norm_num [z₀], by norm_num [z₀]⟩⟩,
    hbal, hwp, hconn, ⟨1 / 8, by norm_num, fun _ _ ↦ by norm_num [h, σ, δ]⟩,
    ⟨1 / 40, by norm_num,
      fun k i ↦ by rw [hγ k i]; fin_cases i <;> simp [h] <;> norm_num,
      fun k i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp [F] at hij ⊢ <;> norm_num [h, N]⟩,
    ⟨1 / 2, by norm_num, fun _ _ ↦ by norm_num [β, δ]⟩⟩

end SubthresholdLyapunovStability

end Papers.arxiv_2104_07600
