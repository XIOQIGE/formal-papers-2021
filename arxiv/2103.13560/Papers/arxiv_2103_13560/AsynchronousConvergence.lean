module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Run Chen, Andrew L. Liu, "Distributed and
   Asynchronous Algorithms for N-block Convex Optimization with Coupling Constraints",
   arXiv:2103.13560 (v1), https://arxiv.org/abs/2103.13560. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_13560.AsynchronousPCPM

import Papers.arxiv_2103_13560.ConvergenceRates

/-!
# Repaired Sublinear O(1/K) Convergence of Asynchronous N-Block PCPM

This module formalizes the repaired Theorem 3.2 ergodic $O(1/K)$ convergence rate for Asynchronous
$N$-block PCPM (`arXiv:2103.13560v1`, Section 3.2 and Appendix B) under non-increasing worker
arrival intervals (`HasNonincreasingDelays`) and the corrected $A_{\max}^2$ step-size bound, in
Lean with standard Lean axioms.

## Main declarations

- `Papers.arxiv_2103_13560.asyncSublinearC0`,
- `Papers.arxiv_2103_13560.asyncSublinearC1`,
- `Papers.arxiv_2103_13560.asyncSublinearC2`,
- `Papers.arxiv_2103_13560.asyncPCPM_sublinear_convergence`,
- `Papers.arxiv_2103_13560.asyncStepSize_of_two_le_delay`,
- `Papers.arxiv_2103_13560.asyncPCPM_sublinear_convergence_appendix_stepSize`,
- `Papers.arxiv_2103_13560.asyncPCPM_sublinear_convergence_of_hasLinearSlaterCQ`.

## Source correspondence

- Repaired Theorem 3.2 `thm: sub-linear convergence` (Equations (28)–(29)) and Appendix B
  `app: AN-PCPM Proof_1`: `asyncSublinearC0`, `asyncSublinearC1`, `asyncSublinearC2`,
  `asyncPCPM_sublinear_convergence`, `asyncStepSize_of_two_le_delay`,
  `asyncPCPM_sublinear_convergence_appendix_stepSize`,
  `asyncPCPM_sublinear_convergence_of_hasLinearSlaterCQ`.
-/

public section

open Filter Function Matrix Metric Set Topology
open scoped InnerProductSpace Matrix.Norms.L2Operator NNReal

namespace Papers.arxiv_2103_13560

/-! ### 4. Repaired Theorem 3.2: Sublinear O(1/K) Convergence Rate -/

section RepairedTheorem32

variable {N m : ℕ} {n : Fin N → ℕ}

private lemma async_iter_mem_X
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ}
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {ρ : ℝ} (hρ : 0 < ρ) (active : ℕ → Finset (Fin N)) (s₀ : AsyncPCPMState N m n)
    (hx₀ : ∀ i : Fin N, s₀.x i ∈ X i)
    (hX_closed : ∀ i : Fin N, IsClosed (X i))
    (hf_conv : ∀ i : Fin N, ConvexOn ℝ (X i) (f i))
    (hf_cont : ∀ i : Fin N, ContinuousOn (f i) (X i)) (k : ℕ) (i : Fin N) :
    (asyncPCPMIter X f A b ρ active s₀ k).x i ∈ X i := by
  induction k with
  | zero => exact hx₀ i
  | succ k ih =>
    rw [asyncPCPMIter_succ, asyncPCPMStep_x]
    split_ifs with hi
    · exact (asyncWorkerProxStep_mem_and_isMinOn A _ _ _
        ⟨_, hx₀ i⟩ (hX_closed i) (hf_conv i) (hf_cont i) hρ).1
    · exact ih

private lemma asyncErgodicAvg_mem_X
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ}
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {ρ : ℝ} (hρ : 0 < ρ) (active : ℕ → Finset (Fin N)) (s₀ : AsyncPCPMState N m n)
    (hx₀ : ∀ i : Fin N, s₀.x i ∈ X i)
    (hX_closed : ∀ i : Fin N, IsClosed (X i))
    (hf_conv : ∀ i : Fin N, ConvexOn ℝ (X i) (f i))
    (hf_cont : ∀ i : Fin N, ContinuousOn (f i) (X i)) {K : ℕ} (hK : 0 < K) (i : Fin N) :
    asyncErgodicAvg X f A b ρ active s₀ K i ∈ X i := by
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hsum_mem : asyncErgodicAvg X f A b ρ active s₀ K i =
      ∑ k ∈ Finset.range K, ((K : ℝ)⁻¹) • (asyncPCPMIter X f A b ρ active s₀ (k + 1)).x i := by
    rw [asyncErgodicAvg_def]; exact Finset.smul_sum
  rw [hsum_mem]
  refine (hf_conv i).1.sum_mem (fun _ _ ↦ by positivity) ?_ fun k _ ↦
    async_iter_mem_X A b hρ active s₀ hx₀ hX_closed hf_conv hf_cont (k + 1) i
  simp [hK_ne]

/-- Index of the most recent arrival of worker `i` at or before `k` (assuming `i ∈ active 0`). -/
private noncomputable def lastArrival {N : ℕ} (active : ℕ → Finset (Fin N))
    (i : Fin N) (k : ℕ) : ℕ := by
  classical
  exact if h : ((Finset.range (k + 1)).filter (fun j ↦ i ∈ active j)).Nonempty
    then ((Finset.range (k + 1)).filter (fun j ↦ i ∈ active j)).max' h else 0

private lemma lastArrival_le {N : ℕ} (active : ℕ → Finset (Fin N)) (i : Fin N) (k : ℕ) :
    lastArrival active i k ≤ k := by
  classical
  dsimp only [lastArrival]
  split_ifs with h
  · exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem _ h)).1)
  · exact Nat.zero_le k

private lemma mem_active_lastArrival {N : ℕ} {active : ℕ → Finset (Fin N)} {i : Fin N}
    (hi0 : i ∈ active 0) (k : ℕ) : i ∈ active (lastArrival active i k) := by
  classical
  have hne : ((Finset.range (k + 1)).filter (fun j ↦ i ∈ active j)).Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ k), hi0⟩⟩
  dsimp only [lastArrival]
  rw [dite_eq_left hne]
  exact (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2

private lemma not_mem_active_of_lastArrival_lt_le {N : ℕ} (active : ℕ → Finset (Fin N))
    (i : Fin N) {k j : ℕ} (hj1 : lastArrival active i k < j) (hj2 : j ≤ k) : i ∉ active j := by
  classical
  intro hij
  have hne : ((Finset.range (k + 1)).filter (fun j ↦ i ∈ active j)).Nonempty :=
    ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj2), hij⟩⟩
  have hmem : j ∈ (Finset.range (k + 1)).filter (fun j ↦ i ∈ active j) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj2), hij⟩
  have hle : j ≤ ((Finset.range (k + 1)).filter (fun j ↦ i ∈ active j)).max' hne :=
    Finset.le_max' _ j hmem
  have hlast : lastArrival active i k =
      ((Finset.range (k + 1)).filter (fun j ↦ i ∈ active j)).max' hne := by
    dsimp only [lastArrival]; rw [dite_eq_left hne]
  omega

private lemma lt_lastArrival_add_tau {N τ : ℕ} {active : ℕ → Finset (Fin N)}
    (hbd : HasBoundedDelay τ active) (i : Fin N) (k : ℕ) :
    k < lastArrival active i k + τ := by
  classical
  obtain ⟨j, hjk, hkj, hij⟩ := hbd.2 k i
  have hne : ((Finset.range (k + 1)).filter (fun l ↦ i ∈ active l)).Nonempty :=
    ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hjk), hij⟩⟩
  have hle : j ≤ lastArrival active i k := by
    dsimp only [lastArrival]; rw [dite_eq_left hne]
    exact Finset.le_max' _ j (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hjk), hij⟩)
  omega

private lemma x_eq_at_lastArrival
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ}
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (ρ : ℝ) (active : ℕ → Finset (Fin N)) (s₀ : AsyncPCPMState N m n)
    (i : Fin N) (k : ℕ) :
    (asyncPCPMIter X f A b ρ active s₀ (k + 1)).x i =
      (asyncPCPMIter X f A b ρ active s₀ (lastArrival active i k + 1)).x i := by
  set t := lastArrival active i k
  have ht_le : t ≤ k := lastArrival_le active i k
  suffices h : ∀ u, t + 1 ≤ u → u ≤ k + 1 →
      (asyncPCPMIter X f A b ρ active s₀ u).x i =
        (asyncPCPMIter X f A b ρ active s₀ (t + 1)).x i from h (k + 1) (by omega) le_rfl
  intro u hu1 hu2
  induction u with
  | zero => omega
  | succ u ih =>
    rcases eq_or_lt_of_le hu1 with heq | hlt
    · have : u = t := by omega
      subst this; rfl
    · have hu_le : u ≤ k := by omega
      have hnot : i ∉ active u := not_mem_active_of_lastArrival_lt_le active i (by omega) hu_le
      rw [asyncPCPMIter_succ, asyncPCPMStep_x, ite_eq_right hnot]
      exact ih (by omega) (by omega)

private lemma xHat_gamHat_after_arrival
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ}
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (ρ : ℝ) (active : ℕ → Finset (Fin N)) (s₀ : AsyncPCPMState N m n)
    (i : Fin N) {p t : ℕ} (hpt : p < t) (hip : i ∈ active p)
    (hgap : ∀ j, p < j → j < t → i ∉ active j) :
    (asyncPCPMIter X f A b ρ active s₀ t).xHat i =
        (asyncPCPMIter X f A b ρ active s₀ (p + 1)).x i ∧
      (asyncPCPMIter X f A b ρ active s₀ t).gamHat i =
        2 • (asyncPCPMIter X f A b ρ active s₀ (p + 1)).lam -
          (asyncPCPMIter X f A b ρ active s₀ p).lam := by
  set traj := asyncPCPMIter X f A b ρ active s₀
  suffices h : ∀ u, p + 1 ≤ u → u ≤ t →
      (traj u).xHat i = (traj (p + 1)).x i ∧
        (traj u).gamHat i = 2 • (traj (p + 1)).lam - (traj p).lam from h t hpt le_rfl
  intro u hu1 hu2
  induction u with
  | zero => omega
  | succ u ih =>
    rcases eq_or_lt_of_le hu1 with heq | hlt
    · have hu_eq : u = p := by omega
      subst hu_eq
      dsimp only [traj]
      refine ⟨?_, ?_⟩
      · rw [asyncPCPMIter_succ, asyncPCPMStep_xHat, ite_eq_left hip]
      · rw [asyncPCPMIter_succ, asyncPCPMStep_gamHat, ite_eq_left hip,
          asyncPCPMStep_lam, two_smul]
        abel
    · have hnot : i ∉ active u := hgap u (by omega) (by omega)
      have ih' := ih (by omega) (by omega)
      dsimp only [traj]
      rw [asyncPCPMIter_succ, asyncPCPMStep_xHat, ite_eq_right hnot,
        asyncPCPMIter_succ, asyncPCPMStep_gamHat, ite_eq_right hnot]
      exact ih'

private lemma async_iter_isMinOn_at_step
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ}
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {ρ : ℝ} (hρ : 0 < ρ) (active : ℕ → Finset (Fin N)) (x₀ : BlockVec n)
    (lam₀ : EuclideanSpace ℝ (Fin m)) (hx₀ : ∀ i : Fin N, x₀ i ∈ X i)
    (hX_closed : ∀ i : Fin N, IsClosed (X i))
    (hf_conv : ∀ i : Fin N, ConvexOn ℝ (X i) (f i))
    (hf_cont : ∀ i : Fin N, ContinuousOn (f i) (X i))
    (hi0 : ∀ i : Fin N, i ∈ active 0) (k : ℕ) (i : Fin N) :
    let s₀ := asyncPCPMInit A b ρ x₀ lam₀
    let traj := asyncPCPMIter X f A b ρ active s₀
    let t := lastArrival active i k
    (traj (k + 1)).x i ∈ X i ∧
      IsMinOn (asyncWorkerProxObj f A ρ ((traj t).gamHat i) i ((traj t).xHat i)) (X i)
        ((traj (k + 1)).x i) := by
  intro s₀ traj t
  rw [x_eq_at_lastArrival A b ρ active s₀ i k]
  have hit : i ∈ active t := mem_active_lastArrival (hi0 i) k
  dsimp only [traj]
  rw [asyncPCPMIter_succ, asyncPCPMStep_x, ite_eq_left hit]
  exact asyncWorkerProxStep_mem_and_isMinOn A _ i _
    ⟨x₀ i, hx₀ i⟩ (hX_closed i) (hf_conv i) (hf_cont i) hρ

private lemma abel_sum_antitone_le {R : ℕ} (hR : 1 ≤ R) (m d : ℕ → ℝ)
    (hm_nonneg : 0 ≤ m (R - 1))
    (hm_anti : ∀ r, r + 1 < R → m (r + 1) ≤ m r)
    (hd_nonneg : ∀ r, 0 ≤ d r) :
    ∑ r ∈ Finset.range R, m r * (d r - d (r + 1)) ≤ m 0 * d 0 := by
  have hid : ∀ n : ℕ, 1 ≤ n →
      ∑ r ∈ Finset.range n, m r * (d r - d (r + 1)) =
        m 0 * d 0 - m (n - 1) * d n -
          ∑ r ∈ Finset.range (n - 1), (m r - m (r + 1)) * d (r + 1) := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      rcases eq_or_lt_of_le hn with h1 | hgt
      · have hn0 : n = 0 := by omega
        subst hn0; simp; ring
      · have ihn := ih (by omega)
        have hsub : n + 1 - 1 = n := rfl
        have hsum_succ : ∑ r ∈ Finset.range n, (m r - m (r + 1)) * d (r + 1) =
            (∑ r ∈ Finset.range (n - 1), (m r - m (r + 1)) * d (r + 1)) +
              (m (n - 1) - m n) * d n := by
          conv_lhs => rw [show n = (n - 1) + 1 by omega, Finset.sum_range_succ]
          rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]
        rw [Finset.sum_range_succ, ihn, hsub, hsum_succ]
        ring
  rw [hid R hR]
  have hterm : 0 ≤ m (R - 1) * d R := mul_nonneg hm_nonneg (hd_nonneg R)
  have hsum : 0 ≤ ∑ r ∈ Finset.range (R - 1), (m r - m (r + 1)) * d (r + 1) := by
    refine Finset.sum_nonneg fun r hr ↦ ?_
    have hr' : r + 1 < R := by rw [Finset.mem_range] at hr; omega
    exact mul_nonneg (sub_nonneg.mpr (hm_anti r hr')) (hd_nonneg (r + 1))
  linarith

private lemma sum_prox_center_diff_le_tau
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ}
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (ρ : ℝ) {τ : ℕ} {active : ℕ → Finset (Fin N)}
    (hnd : HasNonincreasingDelays τ active) (x₀ xStar : BlockVec n)
    (lam₀ : EuclideanSpace ℝ (Fin m)) {K : ℕ} (hK : 0 < K) (i : Fin N) :
    let s₀ := asyncPCPMInit A b ρ x₀ lam₀
    let traj := asyncPCPMIter X f A b ρ active s₀
    ∑ k ∈ Finset.range K,
      (‖(traj (lastArrival active i k)).xHat i - xStar i‖ ^ 2 -
        ‖(traj (k + 1)).x i - xStar i‖ ^ 2) ≤
      (τ : ℝ) * ‖x₀ i - xStar i‖ ^ 2 := by
  classical
  intro s₀ traj
  have hbd : HasBoundedDelay τ active := hnd.1
  have hi0 : i ∈ active 0 := mem_active_zero_of_hasBoundedDelay hbd i
  let S : Finset ℕ := (Finset.range K).filter (fun t ↦ i ∈ active t)
  have h0S : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hK, hi0⟩
  let R : ℕ := S.card
  have hR_pos : 0 < R := Finset.card_pos.mpr ⟨0, h0S⟩
  let e : Fin R ↪o ℕ := S.orderEmbOfFin rfl
  have he_mem : ∀ r : Fin R, e r ∈ S := fun r ↦ S.orderEmbOfFin_mem rfl r
  have he_lt_K : ∀ r : Fin R, e r < K :=
    fun r ↦ Finset.mem_range.mp (Finset.mem_filter.mp (he_mem r)).1
  have he_act : ∀ r : Fin R, i ∈ active (e r) := fun r ↦ (Finset.mem_filter.mp (he_mem r)).2
  have he_zero : e ⟨0, hR_pos⟩ = 0 := by
    have h0_mem : 0 ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact h0S
    obtain ⟨r₀, hr₀⟩ := h0_mem
    have hle : e ⟨0, hR_pos⟩ ≤ e r₀ := e.monotone (Nat.zero_le r₀)
    omega
  have he_no_between : ∀ (r : ℕ) (hr : r + 1 < R) (j : ℕ),
      e ⟨r, by omega⟩ < j → j < e ⟨r + 1, hr⟩ → i ∉ active j := by
    intro r hr j hj1 hj2 hij
    have hjK : j < K := lt_trans hj2 (he_lt_K ⟨r + 1, hr⟩)
    have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjK, hij⟩
    have hj_rng : j ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hjS
    obtain ⟨r', hr'⟩ := hj_rng
    have h1 : (⟨r, by omega⟩ : Fin R) < r' := e.lt_iff_lt.mp (by rw [hr']; exact hj1)
    have h2 : r' < ⟨r + 1, hr⟩ := e.lt_iff_lt.mp (by rw [hr']; exact hj2)
    change r < r'.1 at h1
    change r'.1 < r + 1 at h2
    omega
  have he_last_no : ∀ (j : ℕ), e ⟨R - 1, Nat.sub_lt hR_pos zero_lt_one⟩ < j → j < K →
      i ∉ active j := by
    intro j hj1 hj2 hij
    have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj2, hij⟩
    have hj_rng : j ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hjS
    obtain ⟨r', hr'⟩ := hj_rng
    have h1 : (⟨R - 1, Nat.sub_lt hR_pos zero_lt_one⟩ : Fin R) < r' :=
      e.lt_iff_lt.mp (by rw [hr']; exact hj1)
    change R - 1 < r'.1 at h1
    omega
  have hxHat_eq : ∀ (r : ℕ) (hr : r < R),
      (traj (e ⟨r, hr⟩)).xHat i =
        if r = 0 then x₀ i else (traj (e ⟨r - 1, by omega⟩ + 1)).x i := by
    intro r hr
    by_cases h0 : r = 0
    · subst h0
      rw [ite_eq_left rfl, he_zero]; rfl
    · rw [ite_eq_right h0]
      have hlt : e ⟨r - 1, by omega⟩ < e ⟨r, hr⟩ := e.strictMono (by simp; omega)
      have hgap : ∀ j, e ⟨r - 1, by omega⟩ < j → j < e ⟨r, hr⟩ → i ∉ active j := by
        intro j hj1 hj2
        have h1 : r - 1 + 1 < R := by omega
        have hj2' : j < e ⟨r - 1 + 1, h1⟩ := by
          have : (⟨r - 1 + 1, h1⟩ : Fin R) = ⟨r, hr⟩ := by ext; simp; omega
          rwa [this]
        exact he_no_between (r - 1) h1 j hj1 hj2'
      exact (xHat_gamHat_after_arrival A b ρ active s₀ i hlt (he_act ⟨r - 1, by omega⟩) hgap).1
  let d : ℕ → ℝ := fun r ↦
    if r = 0 then ‖x₀ i - xStar i‖ ^ 2
    else if hr' : r - 1 < R then ‖(traj (e ⟨r - 1, hr'⟩ + 1)).x i - xStar i‖ ^ 2 else 0
  have hd_nonneg : ∀ r, 0 ≤ d r := fun r ↦ by
    dsimp only [d]; split_ifs <;> positivity
  let nextEnd : ℕ → ℕ := fun r ↦ if hr : r + 1 < R then e ⟨r + 1, hr⟩ else K
  let mFun : ℕ → ℕ := fun r ↦ if hr : r < R then nextEnd r - e ⟨r, hr⟩ else 0
  have hm_eq_card : ∀ (r : ℕ) (hr : r < R),
      ((Finset.range K).filter (fun k ↦ lastArrival active i k = e ⟨r, hr⟩)).card = mFun r := by
    intro r hr
    have hset : (Finset.range K).filter (fun k ↦ lastArrival active i k = e ⟨r, hr⟩) =
        Finset.Ico (e ⟨r, hr⟩) (nextEnd r) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      constructor
      · rintro ⟨hkK, hlast⟩
        refine ⟨hlast ▸ lastArrival_le active i k, ?_⟩
        dsimp only [nextEnd]
        split_ifs with hr1
        · by_contra hge; push Not at hge
          have hnot := not_mem_active_of_lastArrival_lt_le active i
            (by rw [hlast]; exact e.strictMono (by simp)) hge
          exact hnot (he_act ⟨r + 1, hr1⟩)
        · exact hkK
      · rintro ⟨hk1, hk2⟩
        have hkK : k < K := by
          dsimp only [nextEnd] at hk2
          split_ifs at hk2 with hr1
          · exact lt_trans hk2 (he_lt_K ⟨r + 1, hr1⟩)
          · exact hk2
        refine ⟨hkK, ?_⟩
        have hlast_ge : e ⟨r, hr⟩ ≤ lastArrival active i k := by
          have hne : ((Finset.range (k + 1)).filter (fun j ↦ i ∈ active j)).Nonempty :=
            ⟨e ⟨r, hr⟩, Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk1), he_act ⟨r, hr⟩⟩⟩
          dsimp only [lastArrival]; rw [dite_eq_left hne]
          exact Finset.le_max' _ (e ⟨r, hr⟩) (Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk1), he_act ⟨r, hr⟩⟩)
        have hlast_le : lastArrival active i k ≤ e ⟨r, hr⟩ := by
          by_contra hgt; push Not at hgt
          have hlast_le_k : lastArrival active i k ≤ k := lastArrival_le active i k
          have hnot : i ∉ active (lastArrival active i k) := by
            dsimp only [nextEnd] at hk2
            split_ifs at hk2 with hr1
            · exact he_no_between r hr1 (lastArrival active i k) hgt (lt_of_le_of_lt hlast_le_k hk2)
            · have hr_eq : r = R - 1 := by omega
              subst hr_eq
              exact he_last_no (lastArrival active i k) hgt (lt_of_le_of_lt hlast_le_k hk2)
          exact hnot (mem_active_lastArrival hi0 k)
        omega
    rw [hset, Nat.card_Ico]
    dsimp only [mFun]
    rw [dite_eq_left hr]
  have hmaps : ∀ k ∈ Finset.range K, lastArrival active i k ∈ S := fun k hk ↦ by
    rw [Finset.mem_range] at hk
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (lt_of_le_of_lt (lastArrival_le active i k) hk),
        mem_active_lastArrival hi0 k⟩
  have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.range K) (t := S)
    (g := lastArrival active i) hmaps
    (fun k ↦ ‖(traj (lastArrival active i k)).xHat i - xStar i‖ ^ 2 -
      ‖(traj (k + 1)).x i - xStar i‖ ^ 2)
  have hsum_step1 : ∑ k ∈ Finset.range K,
      (‖(traj (lastArrival active i k)).xHat i - xStar i‖ ^ 2 -
        ‖(traj (k + 1)).x i - xStar i‖ ^ 2) =
      ∑ t ∈ S, ∑ k ∈ (Finset.range K).filter (fun k ↦ lastArrival active i k = t),
        (‖(traj t).xHat i - xStar i‖ ^ 2 - ‖(traj (t + 1)).x i - xStar i‖ ^ 2) := by
    rw [← hfib]
    refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨_, hkt⟩ := Finset.mem_filter.mp hk
    rw [hkt, x_eq_at_lastArrival A b ρ active s₀ i k, hkt]
  have hsum_step2 : ∑ t ∈ S, ∑ k ∈ (Finset.range K).filter (fun k ↦ lastArrival active i k = t),
      (‖(traj t).xHat i - xStar i‖ ^ 2 - ‖(traj (t + 1)).x i - xStar i‖ ^ 2) =
      ∑ r ∈ Finset.range R, (mFun r : ℝ) * (d r - d (r + 1)) := by
    have hS_eq : S = (Finset.univ : Finset (Fin R)).image e := by
      ext t; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      have h := Finset.range_orderEmbOfFin S rfl
      constructor
      · intro ht; exact (Set.ext_iff.mp h t).mpr ht
      · rintro ⟨r, rfl⟩; exact he_mem r
    rw [hS_eq, Finset.sum_image (fun a _ b _ h ↦ e.injective h)]
    have hstep_r : ∀ r : Fin R,
        (∑ k ∈ (Finset.range K).filter (fun k ↦ lastArrival active i k = e r),
          (‖(traj (e r)).xHat i - xStar i‖ ^ 2 - ‖(traj (e r + 1)).x i - xStar i‖ ^ 2)) =
          (mFun r.1 : ℝ) * (d r.1 - d (r.1 + 1)) := by
      intro r
      rcases r with ⟨r, hrR⟩
      simp only [Finset.sum_const, nsmul_eq_mul, hm_eq_card r hrR]
      congr 1
      have h1 : ‖(traj (e ⟨r, hrR⟩)).xHat i - xStar i‖ ^ 2 = d r := by
        rw [hxHat_eq r hrR]
        dsimp only [d]
        by_cases h0 : r = 0
        · subst h0; simp
        · have hne : r ≠ 0 := h0
          have hltR : r - 1 < R := by omega
          rw [ite_eq_right hne, ite_eq_right hne, dite_eq_left hltR]
      have h2 : ‖(traj (e ⟨r, hrR⟩ + 1)).x i - xStar i‖ ^ 2 = d (r + 1) := by
        dsimp only [d]
        rw [ite_eq_right (Nat.succ_ne_zero r), dite_eq_left (by simpa using hrR)]
        rfl
      rw [h1, h2]
    rw [Finset.sum_congr rfl fun r _ ↦ hstep_r r]
    exact Fin.sum_univ_eq_sum_range (fun r ↦ (mFun r : ℝ) * (d r - d (r + 1))) R
  rw [hsum_step1, hsum_step2]
  have hm_anti : ∀ r, r + 1 < R → (mFun (r + 1) : ℝ) ≤ (mFun r : ℝ) := by
    intro r hr1
    have hr : r < R := by omega
    have hle_nat : mFun (r + 1) ≤ mFun r := by
      dsimp only [mFun]
      rw [dite_eq_left hr1, dite_eq_left hr]
      have hne_r : nextEnd r = e ⟨r + 1, hr1⟩ := by dsimp [nextEnd]; rw [dite_eq_left hr1]
      rw [hne_r]
      have hk₁₂ : e ⟨r, hr⟩ < e ⟨r + 1, hr1⟩ := e.strictMono (by simp)
      have hnext_gt : e ⟨r + 1, hr1⟩ < nextEnd (r + 1) := by
        dsimp only [nextEnd]
        split_ifs with hr2
        · exact e.strictMono (by simp)
        · exact he_lt_K ⟨r + 1, hr1⟩
      have hk₂₃ : e ⟨r + 1, hr1⟩ ≤ nextEnd (r + 1) - 1 := by omega
      have hgap2 : ∀ j, e ⟨r + 1, hr1⟩ < j → j ≤ nextEnd (r + 1) - 1 → i ∉ active j := by
        intro j hj1 hj2
        dsimp only [nextEnd] at hj2
        split_ifs at hj2 with hr2
        · exact he_no_between (r + 1) hr2 j hj1 (by omega)
        · have hr1_eq : r + 1 = R - 1 := by omega
          have heq : (⟨r + 1, hr1⟩ : Fin R) = ⟨R - 1, Nat.sub_lt hR_pos zero_lt_one⟩ := by
            ext; exact hr1_eq
          rw [heq] at hj1
          exact he_last_no j hj1 (by omega)
      have hnd_step := hnd.2 i (e ⟨r, hr⟩) (e ⟨r + 1, hr1⟩) (nextEnd (r + 1) - 1)
        hk₁₂ hk₂₃ (he_act ⟨r, hr⟩) (he_act ⟨r + 1, hr1⟩) (he_no_between r hr1) hgap2
      omega
    exact Nat.cast_le.mpr hle_nat
  have hm0_le : mFun 0 ≤ τ := by
    dsimp only [mFun]
    rw [dite_eq_left hR_pos, he_zero, Nat.sub_zero]
    have hnext_pos : 0 < nextEnd 0 := by
      dsimp only [nextEnd]
      split_ifs with hr1
      · calc 0 = e ⟨0, hR_pos⟩ := he_zero.symm
          _ < e ⟨1, hr1⟩ := e.strictMono (by simp)
      · exact hK
    have hlast0 : lastArrival active i (nextEnd 0 - 1) = 0 := by
      have hnot : ∀ j, 0 < j → j ≤ nextEnd 0 - 1 → i ∉ active j := by
        intro j hj1 hj2
        dsimp only [nextEnd] at hj2
        split_ifs at hj2 with hr1
        · have hj1' : e ⟨0, hR_pos⟩ < j := by rw [he_zero]; exact hj1
          exact he_no_between 0 hr1 j hj1' (by omega)
        · have hR1 : R - 1 = 0 := by omega
          have hj1' : e ⟨R - 1, Nat.sub_lt hR_pos zero_lt_one⟩ < j := by
            have : (⟨R - 1, Nat.sub_lt hR_pos zero_lt_one⟩ : Fin R) = ⟨0, hR_pos⟩ := by
              ext; exact hR1
            rw [this, he_zero]; exact hj1
          exact he_last_no j hj1' (by omega)
      by_contra hne
      have hmem := mem_active_lastArrival hi0 (nextEnd 0 - 1)
      have hle := lastArrival_le active i (nextEnd 0 - 1)
      exact hnot (lastArrival active i (nextEnd 0 - 1)) (Nat.pos_of_ne_zero hne) hle hmem
    have hbd0 := lt_lastArrival_add_tau hbd i (nextEnd 0 - 1)
    rw [hlast0, Nat.zero_add] at hbd0
    omega
  have habel := abel_sum_antitone_le hR_pos (fun r ↦ (mFun r : ℝ)) d
    (Nat.cast_nonneg _) hm_anti hd_nonneg
  have hm0_d0 : (mFun 0 : ℝ) * d 0 ≤ (τ : ℝ) * ‖x₀ i - xStar i‖ ^ 2 := by
    have hd0 : d 0 = ‖x₀ i - xStar i‖ ^ 2 := rfl
    rw [hd0]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm0_le) (sq_nonneg _)
  exact habel.trans hm0_d0

private lemma gamDiff_decomp
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ}
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (ρ : ℝ) {τ : ℕ} {active : ℕ → Finset (Fin N)}
    (hbd : HasBoundedDelay τ active) (x₀ : BlockVec n) (lam₀ : EuclideanSpace ℝ (Fin m))
    (i : Fin N) (k : ℕ) :
    let s₀ := asyncPCPMInit A b ρ x₀ lam₀
    let traj := asyncPCPMIter X f A b ρ active s₀
    let t := lastArrival active i k
    let p := if t = 0 then 0 else lastArrival active i (t - 1)
    let Δlam := fun l : ℕ ↦ (traj (l + 1)).lam - (traj l).lam
    let termSign := fun l : ℕ ↦ if t ≠ 0 ∧ l = p then (-1 : ℝ) else 1
    let initTerm := if t = 0 then -(ρ • (linearCoupling A x₀ - b)) else 0
    (t = 0 → k < τ) ∧
      (t ≠ 0 → p < t ∧ k < p + 2 * τ) ∧
      (traj (k + 1)).lam - (traj t).gamHat i =
        (∑ l ∈ Finset.Icc p k, termSign l • Δlam l) + initTerm := by
  intro s₀ traj t p Δlam termSign initTerm
  have hi0 : i ∈ active 0 := mem_active_zero_of_hasBoundedDelay hbd i
  have ht_le : t ≤ k := lastArrival_le active i k
  have hk_lt_t : k < t + τ := lt_lastArrival_add_tau hbd i k
  have hsum_Icc : ∀ a c : ℕ, a ≤ c →
      ∑ l ∈ Finset.Icc a c, Δlam l = (traj (c + 1)).lam - (traj a).lam := by
    intro a c hac
    induction c, hac using Nat.le_induction with
    | base => simp [Δlam]
    | succ c hca ih =>
      have hIcc_ins : Finset.Icc a (c + 1) = insert (c + 1) (Finset.Icc a c) := by
        ext l; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : c + 1 ∉ Finset.Icc a c := by simp
      rw [hIcc_ins, Finset.sum_insert hnot, ih]
      dsimp only [Δlam]; abel
  by_cases ht0 : t = 0
  · refine ⟨fun _ ↦ by dsimp only [t] at hk_lt_t; omega, fun hne ↦ absurd ht0 hne, ?_⟩
    have hp0 : p = 0 := by dsimp only [p]; rw [ite_eq_left ht0]
    have hts : ∀ l, termSign l = 1 := fun l ↦ by dsimp [termSign]; simp [ht0]
    have hinit : initTerm = -(ρ • (linearCoupling A x₀ - b)) := by
      dsimp [initTerm]; rw [ite_eq_left ht0]
    have hgam : (traj t).gamHat i = lam₀ + ρ • (linearCoupling A x₀ - b) := by
      rw [ht0]; rfl
    have hlam0 : lam₀ = (traj 0).lam := rfl
    rw [hp0, hinit, hgam, hlam0]
    simp_rw [hts, one_smul]
    rw [hsum_Icc 0 k (Nat.zero_le k)]
    abel
  · have ht_pos : 0 < t := Nat.pos_of_ne_zero ht0
    have hp_def : p = lastArrival active i (t - 1) := by dsimp only [p]; rw [ite_eq_right ht0]
    have hp_lt_t : p < t := by
      rw [hp_def]; exact Nat.lt_of_le_pred ht_pos (lastArrival_le active i (t - 1))
    have ht_lt_p : t - 1 < p + τ := by rw [hp_def]; exact lt_lastArrival_add_tau hbd i (t - 1)
    have hkp : k < p + 2 * τ := by omega
    refine ⟨fun h ↦ absurd h ht0, fun _ ↦ ⟨hp_lt_t, hkp⟩, ?_⟩
    have hip : i ∈ active p := by rw [hp_def]; exact mem_active_lastArrival hi0 (t - 1)
    have hgap : ∀ j, p < j → j < t → i ∉ active j := fun j hj1 hj2 ↦ by
      rw [hp_def] at hj1
      exact not_mem_active_of_lastArrival_lt_le active i hj1 (Nat.le_pred_of_lt hj2)
    have hgam : (traj t).gamHat i = 2 • (traj (p + 1)).lam - (traj p).lam :=
      (xHat_gamHat_after_arrival A b ρ active s₀ i hp_lt_t hip hgap).2
    have hinit : initTerm = 0 := by dsimp [initTerm]; rw [ite_eq_right ht0]
    have hp_le_k : p ≤ k := le_trans hp_lt_t.le ht_le
    have hsplit : Finset.Icc p k = insert p (Finset.Icc (p + 1) k) := by
      ext l; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hp_not : p ∉ Finset.Icc (p + 1) k := by simp
    have hts_p : termSign p = -1 := by dsimp [termSign]; simp [ht0]
    have hts_tail : ∀ l ∈ Finset.Icc (p + 1) k, termSign l = 1 := fun l hl ↦ by
      rw [Finset.mem_Icc] at hl
      dsimp [termSign]; simp [show l ≠ p by omega]
    rw [hinit, add_zero, hgam, hsplit, Finset.sum_insert hp_not, hts_p, neg_one_smul]
    have hsum_tail : ∑ l ∈ Finset.Icc (p + 1) k, termSign l • Δlam l =
        (traj (k + 1)).lam - (traj (p + 1)).lam := by
      rw [Finset.sum_congr rfl fun l hl ↦ by rw [hts_tail l hl, one_smul]]
      exact hsum_Icc (p + 1) k (le_trans hp_lt_t ht_le)
    rw [hsum_tail]
    dsimp only [Δlam]
    rw [two_smul]; abel

private lemma gamDiff_inner_sum_bound
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ}
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (ρ : ℝ) {τ : ℕ} {active : ℕ → Finset (Fin N)}
    (hbd : HasBoundedDelay τ active) (x₀ xStar : BlockVec n) (lam₀ : EuclideanSpace ℝ (Fin m))
    (K : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    let s₀ := asyncPCPMInit A b ρ x₀ lam₀
    let traj := asyncPCPMIter X f A b ρ active s₀
    let Δlam := fun l : ℕ ↦ (traj (l + 1)).lam - (traj l).lam
    let M : ℝ := max (3 * (τ : ℝ) - 2) 2
    ∑ k ∈ Finset.range K, ∑ i : Fin N,
      ⟪(traj (k + 1)).lam - (traj (lastArrival active i k)).gamHat i,
        toEuclideanCLM (A i) ((traj (k + 1)).x i - xStar i)⟫_ℝ ≤
      (M * (N : ℝ) / (2 * δ ^ 2)) * ∑ l ∈ Finset.range K, ‖Δlam l‖ ^ 2 +
        (M * δ ^ 2 * aMax A ^ 2 / 2) *
          ∑ k ∈ Finset.range K, ∑ i : Fin N, ‖(traj (k + 1)).x i - xStar i‖ ^ 2 +
        ((τ : ℝ) * (N : ℝ) / (2 * δ ^ 2)) * ‖ρ • (linearCoupling A x₀ - b)‖ ^ 2 := by
  intro s₀ traj Δlam M
  have hτ1 : 1 ≤ τ := hbd.1
  let Mnat : ℕ := max (3 * τ - 2) 2
  have hMnat_cast : (Mnat : ℝ) = M := by
    dsimp only [Mnat, M]
    have h3 : 2 ≤ 3 * τ := by omega
    rw [Nat.cast_max, Nat.cast_sub h3]
    push_cast; rfl
  have hi0 : ∀ i : Fin N, i ∈ active 0 := fun i ↦ mem_active_zero_of_hasBoundedDelay hbd i
  let tFun : Fin N → ℕ → ℕ := fun i k ↦ lastArrival active i k
  let pFun : Fin N → ℕ → ℕ := fun i k ↦
    if tFun i k = 0 then 0 else lastArrival active i (tFun i k - 1)
  let termSign : Fin N → ℕ → ℕ → ℝ := fun i k l ↦
    if tFun i k ≠ 0 ∧ l = pFun i k then (-1 : ℝ) else 1
  let initTerm : Fin N → ℕ → EuclideanSpace ℝ (Fin m) := fun i k ↦
    if tFun i k = 0 then -(ρ • (linearCoupling A x₀ - b)) else 0
  have hterm_single : ∀ (i : Fin N) (k : ℕ),
      ⟪(traj (k + 1)).lam - (traj (tFun i k)).gamHat i,
        toEuclideanCLM (A i) ((traj (k + 1)).x i - xStar i)⟫_ℝ ≤
        (∑ l ∈ Finset.Icc (pFun i k) k,
          ((1 / (2 * δ ^ 2)) * ‖Δlam l‖ ^ 2 +
            (δ ^ 2 * aMax A ^ 2 / 2) * ‖(traj (k + 1)).x i - xStar i‖ ^ 2)) +
          (if tFun i k = 0 then
            (1 / (2 * δ ^ 2)) * ‖ρ • (linearCoupling A x₀ - b)‖ ^ 2 +
              (δ ^ 2 * aMax A ^ 2 / 2) * ‖(traj (k + 1)).x i - xStar i‖ ^ 2
          else 0) := by
    intro i k
    obtain ⟨_, _, hdecomp⟩ := gamDiff_decomp (X := X) (f := f) A b ρ hbd x₀ lam₀ i k
    have hdec' : (traj (k + 1)).lam - (traj (tFun i k)).gamHat i =
        (∑ l ∈ Finset.Icc (pFun i k) k, termSign i k l • Δlam l) + initTerm i k := hdecomp
    rw [hdec', inner_add_left, sum_inner]
    refine add_le_add ?_ ?_
    · refine Finset.sum_le_sum fun l _ ↦ ?_
      have hts_sq : (termSign i k l) ^ 2 = 1 := by
        dsimp only [termSign]; split_ifs <;> norm_num
      have hy := inner_le_young_sq (termSign i k l • Δlam l)
        (toEuclideanCLM (A i) ((traj (k + 1)).x i - xStar i)) hδ.ne'
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hts_sq, one_mul] at hy
      have hA_bd : ‖toEuclideanCLM (A i) ((traj (k + 1)).x i - xStar i)‖ ^ 2 ≤
          aMax A ^ 2 * ‖(traj (k + 1)).x i - xStar i‖ ^ 2 := by
        simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _)
          (norm_toEuclideanCLM_apply_le_aMax A i ((traj (k + 1)).x i - xStar i)) 2
      have hmul : (δ ^ 2 / 2) * ‖toEuclideanCLM (A i) ((traj (k + 1)).x i - xStar i)‖ ^ 2 ≤
          (δ ^ 2 * aMax A ^ 2 / 2) * ‖(traj (k + 1)).x i - xStar i‖ ^ 2 := by
        calc (δ ^ 2 / 2) * ‖toEuclideanCLM (A i) ((traj (k + 1)).x i - xStar i)‖ ^ 2
            ≤ (δ ^ 2 / 2) * (aMax A ^ 2 * ‖(traj (k + 1)).x i - xStar i‖ ^ 2) :=
                mul_le_mul_of_nonneg_left hA_bd (by positivity)
          _ = (δ ^ 2 * aMax A ^ 2 / 2) * ‖(traj (k + 1)).x i - xStar i‖ ^ 2 := by ring
      linarith
    · by_cases ht0 : tFun i k = 0
      · dsimp only [initTerm]
        rw [ite_eq_left ht0, ite_eq_left ht0]
        have hy := inner_le_young_sq (-(ρ • (linearCoupling A x₀ - b)))
          (toEuclideanCLM (A i) ((traj (k + 1)).x i - xStar i)) hδ.ne'
        rw [norm_neg] at hy
        have hA_bd : ‖toEuclideanCLM (A i) ((traj (k + 1)).x i - xStar i)‖ ^ 2 ≤
            aMax A ^ 2 * ‖(traj (k + 1)).x i - xStar i‖ ^ 2 := by
          simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _)
            (norm_toEuclideanCLM_apply_le_aMax A i ((traj (k + 1)).x i - xStar i)) 2
        have hmul : (δ ^ 2 / 2) * ‖toEuclideanCLM (A i) ((traj (k + 1)).x i - xStar i)‖ ^ 2 ≤
            (δ ^ 2 * aMax A ^ 2 / 2) * ‖(traj (k + 1)).x i - xStar i‖ ^ 2 := by
          calc (δ ^ 2 / 2) * ‖toEuclideanCLM (A i) ((traj (k + 1)).x i - xStar i)‖ ^ 2
              ≤ (δ ^ 2 / 2) * (aMax A ^ 2 * ‖(traj (k + 1)).x i - xStar i‖ ^ 2) :=
                  mul_le_mul_of_nonneg_left hA_bd (by positivity)
            _ = (δ ^ 2 * aMax A ^ 2 / 2) * ‖(traj (k + 1)).x i - xStar i‖ ^ 2 := by ring
        linarith
      · dsimp only [initTerm]
        rw [ite_eq_right ht0, ite_eq_right ht0, inner_zero_left]
  have hsum_step := Finset.sum_le_sum (s := Finset.range K) fun k _ ↦
    Finset.sum_le_sum (s := (Finset.univ : Finset (Fin N))) fun i _ ↦ hterm_single i k
  have hcard_le : ∀ (i : Fin N) (k : ℕ),
      (Finset.Icc (pFun i k) k).card + (if tFun i k = 0 then 1 else 0) ≤ Mnat := by
    intro i k
    obtain ⟨h0_bd, hne_bd, _⟩ := gamDiff_decomp (X := X) (f := f) A b ρ hbd x₀ lam₀ i k
    by_cases ht0 : tFun i k = 0
    · have hk_lt : k < τ := h0_bd ht0
      have hp0 : pFun i k = 0 := by dsimp only [pFun]; rw [ite_eq_left ht0]
      rw [ite_eq_left ht0, hp0, Nat.card_Icc]
      dsimp only [Mnat]
      omega
    · have hkp : k < pFun i k + 2 * τ := (hne_bd ht0).2
      rw [ite_eq_right ht0, Nat.card_Icc, add_zero]
      dsimp only [Mnat]
      by_cases hpk : pFun i k ≤ k <;> omega
  have hinit_count : ∀ i : Fin N,
      ((Finset.range K).filter (fun k ↦ tFun i k = 0)).card ≤ τ := fun i ↦ by
    have hsub : (Finset.range K).filter (fun k ↦ tFun i k = 0) ⊆ Finset.range τ := by
      intro k hk
      rw [Finset.mem_filter] at hk
      rw [Finset.mem_range]
      exact (gamDiff_decomp (X := X) (f := f) A b ρ hbd x₀ lam₀ i k).1 hk.2
    exact (Finset.card_le_card hsub).trans_eq (Finset.card_range τ)
  have hlam_count : ∀ (i : Fin N) (l : ℕ), l < K →
      ((Finset.range K).filter (fun k ↦ pFun i k ≤ l ∧ l ≤ k)).card ≤ Mnat := by
    intro i l _
    have hsub : (Finset.range K).filter (fun k ↦ pFun i k ≤ l ∧ l ≤ k) ⊆
        Finset.Ico l (l + Mnat) := by
      intro k hk
      rw [Finset.mem_filter] at hk
      obtain ⟨h0_bd, hne_bd, _⟩ := gamDiff_decomp (X := X) (f := f) A b ρ hbd x₀ lam₀ i k
      rw [Finset.mem_Ico]
      refine ⟨hk.2.2, ?_⟩
      by_cases ht0 : tFun i k = 0
      · have hk_lt : k < τ := h0_bd ht0
        dsimp only [Mnat]; omega
      · have hkp : k < pFun i k + 2 * τ := (hne_bd ht0).2
        dsimp only [Mnat]; omega
    have hcard_ico : (Finset.Ico l (l + Mnat)).card = Mnat := by
      rw [Nat.card_Ico]; omega
    exact (Finset.card_le_card hsub).trans_eq hcard_ico
  -- Split the sum over k, i into the three target pieces
  have hsplit_main :
      ∑ k ∈ Finset.range K, ∑ i : Fin N,
        ((∑ l ∈ Finset.Icc (pFun i k) k,
            ((1 / (2 * δ ^ 2)) * ‖Δlam l‖ ^ 2 +
              (δ ^ 2 * aMax A ^ 2 / 2) * ‖(traj (k + 1)).x i - xStar i‖ ^ 2)) +
          (if tFun i k = 0 then
            (1 / (2 * δ ^ 2)) * ‖ρ • (linearCoupling A x₀ - b)‖ ^ 2 +
              (δ ^ 2 * aMax A ^ 2 / 2) * ‖(traj (k + 1)).x i - xStar i‖ ^ 2
          else 0)) =
      (∑ k ∈ Finset.range K, ∑ i : Fin N, ∑ l ∈ Finset.Icc (pFun i k) k,
          (1 / (2 * δ ^ 2)) * ‖Δlam l‖ ^ 2) +
        (∑ k ∈ Finset.range K, ∑ i : Fin N,
          (((Finset.Icc (pFun i k) k).card + (if tFun i k = 0 then 1 else 0) : ℕ) : ℝ) *
            ((δ ^ 2 * aMax A ^ 2 / 2) * ‖(traj (k + 1)).x i - xStar i‖ ^ 2)) +
        (∑ i : Fin N, ∑ k ∈ Finset.range K,
          if tFun i k = 0 then (1 / (2 * δ ^ 2)) * ‖ρ • (linearCoupling A x₀ - b)‖ ^ 2
          else 0) := by
    have hpt_eq : ∀ k (i : Fin N),
        (∑ l ∈ Finset.Icc (pFun i k) k,
            ((1 / (2 * δ ^ 2)) * ‖Δlam l‖ ^ 2 +
              (δ ^ 2 * aMax A ^ 2 / 2) * ‖(traj (k + 1)).x i - xStar i‖ ^ 2)) +
          (if tFun i k = 0 then
            (1 / (2 * δ ^ 2)) * ‖ρ • (linearCoupling A x₀ - b)‖ ^ 2 +
              (δ ^ 2 * aMax A ^ 2 / 2) * ‖(traj (k + 1)).x i - xStar i‖ ^ 2
          else 0) =
        (∑ l ∈ Finset.Icc (pFun i k) k, (1 / (2 * δ ^ 2)) * ‖Δlam l‖ ^ 2) +
          (((Finset.Icc (pFun i k) k).card + (if tFun i k = 0 then 1 else 0) : ℕ) : ℝ) *
            ((δ ^ 2 * aMax A ^ 2 / 2) * ‖(traj (k + 1)).x i - xStar i‖ ^ 2) +
          (if tFun i k = 0 then
            (1 / (2 * δ ^ 2)) * ‖ρ • (linearCoupling A x₀ - b)‖ ^ 2 else 0) := by
      intro k i
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      split_ifs <;> push_cast <;> ring
    simp_rw [hpt_eq, Finset.sum_add_distrib]
    have hswap :
        ∑ k ∈ Finset.range K, ∑ i : Fin N,
            (if tFun i k = 0 then (1 / (2 * δ ^ 2)) * ‖ρ • (linearCoupling A x₀ - b)‖ ^ 2
              else 0) =
          ∑ i : Fin N, ∑ k ∈ Finset.range K,
            (if tFun i k = 0 then (1 / (2 * δ ^ 2)) * ‖ρ • (linearCoupling A x₀ - b)‖ ^ 2
              else 0) := Finset.sum_comm
    rw [hswap]
  have hp1 : ∑ k ∈ Finset.range K, ∑ i : Fin N, ∑ l ∈ Finset.Icc (pFun i k) k,
      (1 / (2 * δ ^ 2)) * ‖Δlam l‖ ^ 2 ≤
      (M * (N : ℝ) / (2 * δ ^ 2)) * ∑ l ∈ Finset.range K, ‖Δlam l‖ ^ 2 := by
    rw [Finset.sum_comm]
    have hblock_lam : ∀ i : Fin N,
        (∑ k ∈ Finset.range K, ∑ l ∈ Finset.Icc (pFun i k) k, (1 / (2 * δ ^ 2)) * ‖Δlam l‖ ^ 2) ≤
        (M / (2 * δ ^ 2)) * ∑ l ∈ Finset.range K, ‖Δlam l‖ ^ 2 := fun i ↦ by
      have hswap :
          ∑ k ∈ Finset.range K, ∑ l ∈ Finset.Icc (pFun i k) k, (1 / (2 * δ ^ 2)) * ‖Δlam l‖ ^ 2 =
          ∑ l ∈ Finset.range K,
            (((Finset.range K).filter (fun k ↦ pFun i k ≤ l ∧ l ≤ k)).card : ℝ) *
              ((1 / (2 * δ ^ 2)) * ‖Δlam l‖ ^ 2) := by
        have heq_f : ∀ k ∈ Finset.range K,
            (∑ l ∈ Finset.Icc (pFun i k) k, (1 / (2 * δ ^ 2)) * ‖Δlam l‖ ^ 2) =
              ∑ l ∈ Finset.range K,
                (if pFun i k ≤ l ∧ l ≤ k then (1 / (2 * δ ^ 2)) * ‖Δlam l‖ ^ 2 else 0) := by
          intro k hk
          rw [Finset.mem_range] at hk
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext l; simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]; omega
        rw [Finset.sum_congr rfl heq_f, Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      rw [hswap]
      have hle : ∑ l ∈ Finset.range K,
          (((Finset.range K).filter (fun k ↦ pFun i k ≤ l ∧ l ≤ k)).card : ℝ) *
            ((1 / (2 * δ ^ 2)) * ‖Δlam l‖ ^ 2) ≤
          ∑ l ∈ Finset.range K, (Mnat : ℝ) * ((1 / (2 * δ ^ 2)) * ‖Δlam l‖ ^ 2) := by
        refine Finset.sum_le_sum fun l hl ↦ ?_
        rw [Finset.mem_range] at hl
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hlam_count i l hl)) (by positivity)
      rw [← Finset.mul_sum, ← Finset.mul_sum, hMnat_cast] at hle
      calc _ ≤ M * ((1 / (2 * δ ^ 2)) * ∑ l ∈ Finset.range K, ‖Δlam l‖ ^ 2) := hle
        _ = (M / (2 * δ ^ 2)) * ∑ l ∈ Finset.range K, ‖Δlam l‖ ^ 2 := by ring
    calc ∑ i : Fin N, ∑ k ∈ Finset.range K,
          ∑ l ∈ Finset.Icc (pFun i k) k, (1 / (2 * δ ^ 2)) * ‖Δlam l‖ ^ 2
        ≤ ∑ i : Fin N, (M / (2 * δ ^ 2)) * ∑ l ∈ Finset.range K, ‖Δlam l‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ hblock_lam i
      _ = (M * (N : ℝ) / (2 * δ ^ 2)) * ∑ l ∈ Finset.range K, ‖Δlam l‖ ^ 2 := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
  have hp2 : ∑ k ∈ Finset.range K, ∑ i : Fin N,
      (((Finset.Icc (pFun i k) k).card + (if tFun i k = 0 then 1 else 0) : ℕ) : ℝ) *
        ((δ ^ 2 * aMax A ^ 2 / 2) * ‖(traj (k + 1)).x i - xStar i‖ ^ 2) ≤
      (M * δ ^ 2 * aMax A ^ 2 / 2) *
        ∑ k ∈ Finset.range K, ∑ i : Fin N, ‖(traj (k + 1)).x i - xStar i‖ ^ 2 := by
    have hle : ∑ k ∈ Finset.range K, ∑ i : Fin N,
        (((Finset.Icc (pFun i k) k).card + (if tFun i k = 0 then 1 else 0) : ℕ) : ℝ) *
          ((δ ^ 2 * aMax A ^ 2 / 2) * ‖(traj (k + 1)).x i - xStar i‖ ^ 2) ≤
        ∑ k ∈ Finset.range K, ∑ i : Fin N,
          (Mnat : ℝ) * ((δ ^ 2 * aMax A ^ 2 / 2) * ‖(traj (k + 1)).x i - xStar i‖ ^ 2) := by
      refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hcard_le i k)) (by positivity)
    simp_rw [← Finset.mul_sum, hMnat_cast] at hle
    calc _ ≤ M * ((δ ^ 2 * aMax A ^ 2 / 2) *
          ∑ k ∈ Finset.range K, ∑ i : Fin N, ‖(traj (k + 1)).x i - xStar i‖ ^ 2) := hle
      _ = (M * δ ^ 2 * aMax A ^ 2 / 2) *
          ∑ k ∈ Finset.range K, ∑ i : Fin N, ‖(traj (k + 1)).x i - xStar i‖ ^ 2 := by ring
  have hp3 : (∑ i : Fin N, ∑ k ∈ Finset.range K,
      if tFun i k = 0 then (1 / (2 * δ ^ 2)) * ‖ρ • (linearCoupling A x₀ - b)‖ ^ 2 else 0) ≤
      ((τ : ℝ) * (N : ℝ) / (2 * δ ^ 2)) * ‖ρ • (linearCoupling A x₀ - b)‖ ^ 2 := by
    have hbi : ∀ i : Fin N, (∑ k ∈ Finset.range K,
        if tFun i k = 0 then (1 / (2 * δ ^ 2)) * ‖ρ • (linearCoupling A x₀ - b)‖ ^ 2 else 0) ≤
        ((τ : ℝ) / (2 * δ ^ 2)) * ‖ρ • (linearCoupling A x₀ - b)‖ ^ 2 := fun i ↦ by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      calc (((Finset.range K).filter (fun k ↦ tFun i k = 0)).card : ℝ) *
            ((1 / (2 * δ ^ 2)) * ‖ρ • (linearCoupling A x₀ - b)‖ ^ 2)
          ≤ (τ : ℝ) * ((1 / (2 * δ ^ 2)) * ‖ρ • (linearCoupling A x₀ - b)‖ ^ 2) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hinit_count i)) (by positivity)
        _ = ((τ : ℝ) / (2 * δ ^ 2)) * ‖ρ • (linearCoupling A x₀ - b)‖ ^ 2 := by ring
    calc ∑ i : Fin N, _ ≤ ∑ _i : Fin N,
          ((τ : ℝ) / (2 * δ ^ 2)) * ‖ρ • (linearCoupling A x₀ - b)‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ hbi i
      _ = ((τ : ℝ) * (N : ℝ) / (2 * δ ^ 2)) * ‖ρ • (linearCoupling A x₀ - b)‖ ^ 2 := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
  rw [hsplit_main] at hsum_step
  exact hsum_step.trans (add_le_add (add_le_add hp1 hp2) hp3)

/-- Ergodic energy constant $C_0$ appearing in the asynchronous $O(1/K)$ convergence bounds. -/
@[expose, nolint defsWithUnderscore] noncomputable def asyncSublinearC0 {N m : ℕ} {n : Fin N → ℕ}
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (τ : ℕ) (ρ : ℝ) (x₀ xStar : BlockVec n) : ℝ :=
  (τ : ℝ) / (2 * ρ) * blockNormSq (x₀ - xStar) +
    (τ : ℝ) * (N : ℝ) * ρ * ‖linearCoupling A x₀ - b‖ ^ 2 / 2

theorem asyncSublinearC0_def {N m : ℕ} {n : Fin N → ℕ}
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (τ : ℕ) (ρ : ℝ) (x₀ xStar : BlockVec n) :
    asyncSublinearC0 A b τ ρ x₀ xStar =
      (τ : ℝ) / (2 * ρ) * blockNormSq (x₀ - xStar) +
        (τ : ℝ) * (N : ℝ) * ρ * ‖linearCoupling A x₀ - b‖ ^ 2 / 2 := rfl

/-- Coupling residual constant $C_1$ in the asynchronous $O(1/K)$ ergodic convergence bound. -/
@[expose, nolint defsWithUnderscore] noncomputable def asyncSublinearC1 {N m : ℕ} {n : Fin N → ℕ}
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (τ : ℕ) (ρ : ℝ) (x₀ xStar : BlockVec n)
    (lam₀ lamStar : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (1 / (2 * ρ)) * (‖lam₀ - lamStar‖ + 1) ^ 2 + asyncSublinearC0 A b τ ρ x₀ xStar

theorem asyncSublinearC1_def {N m : ℕ} {n : Fin N → ℕ}
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (τ : ℕ) (ρ : ℝ) (x₀ xStar : BlockVec n)
    (lam₀ lamStar : EuclideanSpace ℝ (Fin m)) :
    asyncSublinearC1 A b τ ρ x₀ xStar lam₀ lamStar =
      (1 / (2 * ρ)) * (‖lam₀ - lamStar‖ + 1) ^ 2 + asyncSublinearC0 A b τ ρ x₀ xStar := rfl

/-- Objective gap constant $C_2$ in the asynchronous $O(1/K)$ ergodic convergence bound. -/
@[expose, nolint defsWithUnderscore] noncomputable def asyncSublinearC2 {N m : ℕ} {n : Fin N → ℕ}
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (τ : ℕ) (ρ : ℝ) (x₀ xStar : BlockVec n)
    (lam₀ lamStar : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (1 / (2 * ρ)) * ‖lam₀ - lamStar‖ ^ 2 + asyncSublinearC0 A b τ ρ x₀ xStar

theorem asyncSublinearC2_def {N m : ℕ} {n : Fin N → ℕ}
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (τ : ℕ) (ρ : ℝ) (x₀ xStar : BlockVec n)
    (lam₀ lamStar : EuclideanSpace ℝ (Fin m)) :
    asyncSublinearC2 A b τ ρ x₀ xStar lam₀ lamStar =
      (1 / (2 * ρ)) * ‖lam₀ - lamStar‖ ^ 2 + asyncSublinearC0 A b τ ρ x₀ xStar := rfl

/-- **Ergodic $O(1/K)$ sublinear convergence of asynchronous $N$-block PCPM** (Theorem 3.2,
`thm: sub-linear convergence`, `main.tex:549-559`, repaired):
under closed block domains $\mathcal{X}_i$, a linear saddle point $(\mathbf{x}^*, \bm{\lambda}^*)$,
blockwise strong convexity (`HasStrongConvexObjectives`), bounded delay with non-increasing
inter-arrival intervals (`HasNonincreasingDelays τ active`), $\rho > 0$, and the scaling-invariant
step-size bound $(\max(3\tau - 2, 2))^2 N A_{\max}^2 \rho \le \sigma_{\min}$, the 1-shifted ergodic
average $\bar{\mathbf{x}}^K$ satisfies both $O(1/K)$ primal objective gap and $O(1/K)$ linear
coupling residual bounds with explicit finite constants `asyncSublinearC1` and `asyncSublinearC2`.
-/
theorem asyncPCPM_sublinear_convergence
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ}
    {A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {σ : Fin N → ℝ} {xStar : BlockVec n} {lamStar : EuclideanSpace ℝ (Fin m)}
    {τ : ℕ} {active : ℕ → Finset (Fin N)} {ρ : ℝ}
    (hX_closed : ∀ i : Fin N, IsClosed (X i))
    (hsaddle : IsLinearSaddlePoint X f A b xStar lamStar)
    (hstrong : HasStrongConvexObjectives X f σ)
    (hnd : HasNonincreasingDelays τ active)
    (hρ : 0 < ρ)
    (hstep : (max (3 * (τ : ℝ) - 2) 2 ^ 2 * (N : ℝ) * aMax A ^ 2) * ρ ≤ sigmaMin σ)
    (x₀ : BlockVec n) (hx₀ : ∀ i : Fin N, x₀ i ∈ X i) (lam₀ : EuclideanSpace ℝ (Fin m)) :
    let s₀ := asyncPCPMInit A b ρ x₀ lam₀
    let C₁ := asyncSublinearC1 A b τ ρ x₀ xStar lam₀ lamStar
    let C₂ := asyncSublinearC2 A b τ ρ x₀ xStar lam₀ lamStar
    ∀ K : ℕ, 0 < K →
      (∀ i : Fin N, asyncErgodicAvg X f A b ρ active s₀ K i ∈ X i) ∧
        ‖linearCoupling A (asyncErgodicAvg X f A b ρ active s₀ K) - b‖ ≤ C₁ / (K : ℝ) ∧
        |(∑ i : Fin N, f i (asyncErgodicAvg X f A b ρ active s₀ K i)) -
            ∑ i : Fin N, f i (xStar i)| ≤
          (‖lamStar‖ * C₁ + C₂) / (K : ℝ) := by
  intro s₀ C₁ C₂ K hK
  let C₀ := asyncSublinearC0 A b τ ρ x₀ xStar
  have hbd : HasBoundedDelay τ active := hnd.1
  have hτ1 : 1 ≤ τ := hbd.1
  have hτ_real : (1 : ℝ) ≤ (τ : ℝ) := Nat.one_le_cast.mpr hτ1
  let M : ℝ := max (3 * (τ : ℝ) - 2) 2
  have hM_ge_two : 2 ≤ M := le_max_right _ _
  have hM_pos : 0 < M := by positivity
  have hi0 : ∀ i : Fin N, i ∈ active 0 := fun i ↦ mem_active_zero_of_hasBoundedDelay hbd i
  have hf_conv : ∀ i : Fin N, ConvexOn ℝ (X i) (f i) := fun i ↦
    (hstrong i).2.1.convexOn (fun r ↦ mul_nonneg (div_nonneg (hstrong i).1.le (by norm_num))
      (sq_nonneg r))
  have hf_cont : ∀ i : Fin N, ContinuousOn (f i) (X i) := fun i ↦ (hstrong i).2.2
  have hmem_avg : ∀ i : Fin N, asyncErgodicAvg X f A b ρ active s₀ K i ∈ X i :=
    fun i ↦ asyncErgodicAvg_mem_X A b hρ active s₀ hx₀ hX_closed hf_conv hf_cont hK i
  have hxStar_mem : ∀ i : Fin N, xStar i ∈ X i := hsaddle.1
  have hlin_xStar : linearCoupling A xStar = b := hsaddle.linearCoupling_eq
  let traj := asyncPCPMIter X f A b ρ active s₀
  let Δlam := fun l : ℕ ↦ (traj (l + 1)).lam - (traj l).lam
  -- Master inequality for arbitrary multiplier `lam`
  have hmaster : ∀ lam : EuclideanSpace ℝ (Fin m),
      (∑ k ∈ Finset.range K, ∑ i : Fin N, (f i ((traj (k + 1)).x i) - f i (xStar i))) +
        ⟪lam, ∑ k ∈ Finset.range K, (linearCoupling A (traj (k + 1)).x - b)⟫_ℝ ≤
      (1 / (2 * ρ)) * ‖lam₀ - lam‖ ^ 2 - (1 / (2 * ρ)) * ‖(traj K).lam - lam‖ ^ 2 + C₀ := by
    intro lam
    have hblock_three_pt : ∀ (k : ℕ) (i : Fin N),
        f i ((traj (k + 1)).x i) - f i (xStar i) +
          ⟪(traj (lastArrival active i k)).gamHat i,
            toEuclideanCLM (A i) ((traj (k + 1)).x i - xStar i)⟫_ℝ ≤
        (1 / (2 * ρ)) * ‖(traj (lastArrival active i k)).xHat i - xStar i‖ ^ 2 -
          (σ i / 2 + 1 / (2 * ρ)) * ‖(traj (k + 1)).x i - xStar i‖ ^ 2 -
          (1 / (2 * ρ)) * ‖(traj (k + 1)).x i - (traj (lastArrival active i k)).xHat i‖ ^ 2 := by
      intro k i
      set t := lastArrival active i k
      have hmin_ki := async_iter_isMinOn_at_step A b hρ active x₀ lam₀ hx₀ hX_closed hf_conv
        hf_cont hi0 k i
      have hsc_F : StrongConvexOn (X i) (σ i)
          (fun w ↦ f i w + ⟪(traj t).gamHat i, toEuclideanCLM (A i) w⟫_ℝ) := by
        refine ⟨(hstrong i).2.1.1, fun x hx y hy a c ha hc hac ↦ ?_⟩
        have h1 := (hstrong i).2.1.2 hx hy ha hc hac
        simp only [smul_eq_mul] at h1 ⊢
        simp only [map_add, map_smul, inner_add_right, real_inner_smul_right]
        linarith
      have h3pt := prox_min_strongConvex_three_point_le hsc_F hρ hmin_ki.1 hmin_ki.2
        (hxStar_mem i)
      have hlin_sub : ⟪(traj t).gamHat i, toEuclideanCLM (A i) ((traj (k + 1)).x i)⟫_ℝ -
          ⟪(traj t).gamHat i, toEuclideanCLM (A i) (xStar i)⟫_ℝ =
          ⟪(traj t).gamHat i, toEuclideanCLM (A i) ((traj (k + 1)).x i - xStar i)⟫_ℝ := by
        rw [map_sub, inner_sub_right]
      linarith
    have hper_k : ∀ k : ℕ,
        (∑ i : Fin N, (f i ((traj (k + 1)).x i) - f i (xStar i))) +
          ⟪lam, linearCoupling A (traj (k + 1)).x - b⟫_ℝ ≤
        -(sigmaMin σ / 2) * (∑ i : Fin N, ‖(traj (k + 1)).x i - xStar i‖ ^ 2) +
          (1 / (2 * ρ)) * ∑ i : Fin N,
            (‖(traj (lastArrival active i k)).xHat i - xStar i‖ ^ 2 -
              ‖(traj (k + 1)).x i - xStar i‖ ^ 2) -
          (1 / ρ) * ⟪(traj (k + 1)).lam - lam, (traj (k + 1)).lam - (traj k).lam⟫_ℝ +
          ∑ i : Fin N, ⟪(traj (k + 1)).lam - (traj (lastArrival active i k)).gamHat i,
            toEuclideanCLM (A i) ((traj (k + 1)).x i - xStar i)⟫_ℝ := by
      intro k
      have hsum_3pt := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hblock_three_pt k i
      have hcoup_eq : ∑ i : Fin N, toEuclideanCLM (A i) ((traj (k + 1)).x i - xStar i) =
          linearCoupling A (traj (k + 1)).x - b := by
        rw [← hlin_xStar, linearCoupling_def, linearCoupling_def, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact map_sub (toEuclideanCLM (A i)) ((traj (k + 1)).x i) (xStar i)
      have hlam_step : (traj (k + 1)).lam - (traj k).lam =
          ρ • (linearCoupling A (traj (k + 1)).x - b) := by
        change (traj k).lam + ρ • (linearCoupling A (traj (k + 1)).x - b) - (traj k).lam = _
        abel
      have hd_term : ⟪(traj (k + 1)).lam - lam, linearCoupling A (traj (k + 1)).x - b⟫_ℝ =
          (1 / ρ) * ⟪(traj (k + 1)).lam - lam, (traj (k + 1)).lam - (traj k).lam⟫_ℝ := by
        rw [hlam_step, real_inner_smul_right, one_div, inv_mul_cancel_left₀ hρ.ne']
      have hsigma_le : (sigmaMin σ / 2) * (∑ i : Fin N, ‖(traj (k + 1)).x i - xStar i‖ ^ 2) ≤
          ∑ i : Fin N, (σ i / 2) * ‖(traj (k + 1)).x i - xStar i‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (sigmaMin_le σ i) (by norm_num)) (sq_nonneg _)
      have hprox_nonneg : 0 ≤ ∑ i : Fin N,
          (1 / (2 * ρ)) * ‖(traj (k + 1)).x i - (traj (lastArrival active i k)).xHat i‖ ^ 2 :=
        Finset.sum_nonneg fun i _ ↦ by positivity
      have hid_gam : ∑ i : Fin N,
          ⟪(traj (lastArrival active i k)).gamHat i,
            toEuclideanCLM (A i) ((traj (k + 1)).x i - xStar i)⟫_ℝ =
          ⟪lam, linearCoupling A (traj (k + 1)).x - b⟫_ℝ +
            ⟪(traj (k + 1)).lam - lam, linearCoupling A (traj (k + 1)).x - b⟫_ℝ -
            ∑ i : Fin N, ⟪(traj (k + 1)).lam - (traj (lastArrival active i k)).gamHat i,
              toEuclideanCLM (A i) ((traj (k + 1)).x i - xStar i)⟫_ℝ := by
        rw [← hcoup_eq, inner_sum, inner_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← inner_add_left, ← inner_sub_left]
        congr 1; abel
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum_3pt
      have hhalf : ∀ i : Fin N,
          (σ i / 2 + 1 / (2 * ρ)) * ‖(traj (k + 1)).x i - xStar i‖ ^ 2 =
            (σ i / 2) * ‖(traj (k + 1)).x i - xStar i‖ ^ 2 +
              (1 / (2 * ρ)) * ‖(traj (k + 1)).x i - xStar i‖ ^ 2 := fun i ↦ by ring
      simp_rw [hhalf, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_sub_distrib]
        at hsum_3pt
      have h_f_sub : (∑ i : Fin N, (f i ((traj (k + 1)).x i) - f i (xStar i))) =
          ∑ i : Fin N, f i ((traj (k + 1)).x i) - ∑ i : Fin N, f i (xStar i) :=
        Finset.sum_sub_distrib (f := fun i ↦ f i ((traj (k + 1)).x i)) (g := fun i ↦ f i (xStar i))
      have h_x_sub : (∑ i : Fin N,
          (‖(traj (lastArrival active i k)).xHat i - xStar i‖ ^ 2 -
            ‖(traj (k + 1)).x i - xStar i‖ ^ 2)) =
          ∑ i : Fin N, ‖(traj (lastArrival active i k)).xHat i - xStar i‖ ^ 2 -
            ∑ i : Fin N, ‖(traj (k + 1)).x i - xStar i‖ ^ 2 :=
        Finset.sum_sub_distrib
          (f := fun i ↦ ‖(traj (lastArrival active i k)).xHat i - xStar i‖ ^ 2)
          (g := fun i ↦ ‖(traj (k + 1)).x i - xStar i‖ ^ 2)
      set S_f := ∑ i : Fin N, f i ((traj (k + 1)).x i)
      set S_fStar := ∑ i : Fin N, f i (xStar i)
      set S_gam := ∑ i : Fin N, ⟪(traj (lastArrival active i k)).gamHat i,
        toEuclideanCLM (A i) ((traj (k + 1)).x i - xStar i)⟫_ℝ
      set S_xHat := ∑ i : Fin N, ‖(traj (lastArrival active i k)).xHat i - xStar i‖ ^ 2
      set S_x := ∑ i : Fin N, ‖(traj (k + 1)).x i - xStar i‖ ^ 2
      set S_sig := ∑ i : Fin N, (σ i / 2) * ‖(traj (k + 1)).x i - xStar i‖ ^ 2
      set S_prox := ∑ i : Fin N,
        (1 / (2 * ρ)) * ‖(traj (k + 1)).x i - (traj (lastArrival active i k)).xHat i‖ ^ 2
      set S_diff := ∑ i : Fin N, ⟪(traj (k + 1)).lam - (traj (lastArrival active i k)).gamHat i,
        toEuclideanCLM (A i) ((traj (k + 1)).x i - xStar i)⟫_ℝ
      set L_lam := ⟪lam, linearCoupling A (traj (k + 1)).x - b⟫_ℝ
      set L_d := ⟪(traj (k + 1)).lam - lam, linearCoupling A (traj (k + 1)).x - b⟫_ℝ
      set L_e := (1 / ρ) * ⟪(traj (k + 1)).lam - lam, (traj (k + 1)).lam - (traj k).lam⟫_ℝ
      have hsum_3pt' : (S_f - S_fStar) + S_gam ≤
          (1 / (2 * ρ)) * S_xHat - (S_sig + (1 / (2 * ρ)) * S_x) - S_prox := by
        simpa only [S_f, S_fStar, S_prox, Finset.sum_sub_distrib, ← Finset.mul_sum] using hsum_3pt
      change S_gam = L_lam + L_d - S_diff at hid_gam
      change L_d = L_e at hd_term
      change (sigmaMin σ / 2) * S_x ≤ S_sig at hsigma_le
      change 0 ≤ S_prox at hprox_nonneg
      rw [h_f_sub, h_x_sub]
      change (S_f - S_fStar) + L_lam ≤
        -(sigmaMin σ / 2) * S_x + (1 / (2 * ρ)) * (S_xHat - S_x) - L_e + S_diff
      linarith
    have hsum_k := Finset.sum_le_sum fun k (_ : k ∈ Finset.range K) ↦ hper_k k
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← inner_sum] at hsum_k
    -- 1. Proximal center telescoping via sum_prox_center_diff_le_tau
    have hprox_sum : (1 / (2 * ρ)) * ∑ k ∈ Finset.range K, ∑ i : Fin N,
        (‖(traj (lastArrival active i k)).xHat i - xStar i‖ ^ 2 -
          ‖(traj (k + 1)).x i - xStar i‖ ^ 2) ≤
        ((τ : ℝ) / (2 * ρ)) * blockNormSq (x₀ - xStar) := by
      have hswap : ∑ k ∈ Finset.range K, ∑ i : Fin N,
          (‖(traj (lastArrival active i k)).xHat i - xStar i‖ ^ 2 -
            ‖(traj (k + 1)).x i - xStar i‖ ^ 2) =
          ∑ i : Fin N, ∑ k ∈ Finset.range K,
            (‖(traj (lastArrival active i k)).xHat i - xStar i‖ ^ 2 -
              ‖(traj (k + 1)).x i - xStar i‖ ^ 2) := Finset.sum_comm
      rw [hswap]
      have hle_i : ∀ i : Fin N, ∑ k ∈ Finset.range K,
          (‖(traj (lastArrival active i k)).xHat i - xStar i‖ ^ 2 -
            ‖(traj (k + 1)).x i - xStar i‖ ^ 2) ≤
          (τ : ℝ) * ‖x₀ i - xStar i‖ ^ 2 :=
        fun i ↦ sum_prox_center_diff_le_tau A b ρ hnd x₀ xStar lam₀ hK i
      have hsum_le : ∑ i : Fin N, ∑ k ∈ Finset.range K,
          (‖(traj (lastArrival active i k)).xHat i - xStar i‖ ^ 2 -
            ‖(traj (k + 1)).x i - xStar i‖ ^ 2) ≤
          (τ : ℝ) * blockNormSq (x₀ - xStar) := by
        calc _ ≤ ∑ i : Fin N, (τ : ℝ) * ‖x₀ i - xStar i‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hle_i i
          _ = (τ : ℝ) * blockNormSq (x₀ - xStar) := by rw [← Finset.mul_sum, ← blockNormSq_def]; rfl
      calc (1 / (2 * ρ)) * _ ≤ (1 / (2 * ρ)) * ((τ : ℝ) * blockNormSq (x₀ - xStar)) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = ((τ : ℝ) / (2 * ρ)) * blockNormSq (x₀ - xStar) := by ring
    -- 2. Dual telescoping identity (e)
    have he_id : (1 / ρ) * ∑ k ∈ Finset.range K,
        ⟪(traj (k + 1)).lam - lam, (traj (k + 1)).lam - (traj k).lam⟫_ℝ =
        (1 / (2 * ρ)) * ‖(traj K).lam - lam‖ ^ 2 - (1 / (2 * ρ)) * ‖lam₀ - lam‖ ^ 2 +
          (1 / (2 * ρ)) * ∑ k ∈ Finset.range K, ‖Δlam k‖ ^ 2 := by
      have hpt : ∀ k : ℕ, 2 * ⟪(traj (k + 1)).lam - lam, (traj (k + 1)).lam - (traj k).lam⟫_ℝ =
          ‖(traj (k + 1)).lam - lam‖ ^ 2 - ‖(traj k).lam - lam‖ ^ 2 + ‖Δlam k‖ ^ 2 := by
        intro k
        have hsq : ‖(traj k).lam - lam‖ ^ 2 =
            ‖((traj (k + 1)).lam - lam) - Δlam k‖ ^ 2 := by
          congr 1; dsimp only [Δlam]; abel
        have hn : ‖((traj (k + 1)).lam - lam) - Δlam k‖ ^ 2 =
            ‖(traj (k + 1)).lam - lam‖ ^ 2 -
              2 * ⟪(traj (k + 1)).lam - lam, Δlam k⟫_ℝ + ‖Δlam k‖ ^ 2 :=
          norm_sub_sq_real _ _
        have hdk : Δlam k = (traj (k + 1)).lam - (traj k).lam := rfl
        rw [hdk] at hn
        linarith
      have hsum_e : 2 * ∑ k ∈ Finset.range K,
          ⟪(traj (k + 1)).lam - lam, (traj (k + 1)).lam - (traj k).lam⟫_ℝ =
          ‖(traj K).lam - lam‖ ^ 2 - ‖lam₀ - lam‖ ^ 2 +
            ∑ k ∈ Finset.range K, ‖Δlam k‖ ^ 2 := by
        rw [Finset.mul_sum]
        simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        have htel : ∑ k ∈ Finset.range K, ‖(traj (k + 1)).lam - lam‖ ^ 2 -
            ∑ k ∈ Finset.range K, ‖(traj k).lam - lam‖ ^ 2 =
            ‖(traj K).lam - lam‖ ^ 2 - ‖lam₀ - lam‖ ^ 2 := by
          rw [← Finset.sum_sub_distrib,
            Finset.sum_range_sub (fun k ↦ ‖(traj k).lam - lam‖ ^ 2) K]
          rfl
        rw [htel]
      have h12 : (1 / ρ) * ∑ k ∈ Finset.range K,
          ⟪(traj (k + 1)).lam - lam, (traj (k + 1)).lam - (traj k).lam⟫_ℝ =
          (1 / (2 * ρ)) * (2 * ∑ k ∈ Finset.range K,
            ⟪(traj (k + 1)).lam - lam, (traj (k + 1)).lam - (traj k).lam⟫_ℝ) := by ring
      rw [h12, hsum_e]; ring
    -- 3. Choose δ so both ‖Δlam‖² and ‖x - x*‖² coefficients are ≤ 0
    let δ : ℝ := Real.sqrt (ρ * M * (N : ℝ))
    by_cases hN0 : N = 0
    · subst hN0
      have hg_zero : ∑ k ∈ Finset.range K, ∑ i : Fin 0,
          ⟪(traj (k + 1)).lam - (traj (lastArrival active i k)).gamHat i,
            toEuclideanCLM (A i) ((traj (k + 1)).x i - xStar i)⟫_ℝ = 0 := by simp
      have hx_sq_zero : ∑ k ∈ Finset.range K, ∑ i : Fin 0,
          ‖(traj (k + 1)).x i - xStar i‖ ^ 2 = 0 := by simp
      have hlam_sum_nn : 0 ≤ (1 / (2 * ρ)) * ∑ k ∈ Finset.range K, ‖Δlam k‖ ^ 2 :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hC0_eq : C₀ = 0 := by
        dsimp only [C₀]
        rw [asyncSublinearC0_def]
        have hb0 : blockNormSq (x₀ - xStar) = 0 := by
          rw [blockNormSq_def]
          exact Finset.sum_eq_zero fun i _ ↦ absurd i.isLt (Nat.not_lt_zero _)
        rw [hb0]; simp
      have hprox0 :
          ∑ k ∈ Finset.range K, ∑ i : Fin 0,
            ‖(traj (lastArrival active i k)).xHat i - xStar i‖ ^ 2 = 0 := by simp
      have hsum_k0 :
          (∑ k ∈ Finset.range K, ∑ i : Fin 0, (f i ((traj (k + 1)).x i) - f i (xStar i))) +
            ⟪lam, ∑ k ∈ Finset.range K, (linearCoupling A (traj (k + 1)).x - b)⟫_ℝ ≤
          -(1 / ρ) * ∑ k ∈ Finset.range K,
            ⟪(traj (k + 1)).lam - lam, (traj (k + 1)).lam - (traj k).lam⟫_ℝ := by
        have hsum_k' := hsum_k
        simp only [hg_zero, hx_sq_zero, hprox0, mul_zero, zero_add, sub_zero] at hsum_k'
        have hcoup : ∑ k ∈ Finset.range K, (linearCoupling A (traj (k + 1)).x - b) =
            ∑ k ∈ Finset.range K, linearCoupling A (traj (k + 1)).x -
              ∑ _k ∈ Finset.range K, b :=
          Finset.sum_sub_distrib
            (f := fun k ↦ linearCoupling A (traj (k + 1)).x) (g := fun _ ↦ b)
        have h0lhs : ∑ k ∈ Finset.range K, ∑ i : Fin 0,
            (f i ((traj (k + 1)).x i) - f i (xStar i)) = 0 := by simp
        have h00 :
            ∑ x ∈ Finset.range K, ∑ x_1 : Fin 0, f x_1 ((traj (x + 1)).x x_1) = 0 := by simp
        have h01 : ∑ x ∈ Finset.range K, ∑ x : Fin 0, f x (xStar x) = 0 := by simp
        rw [h00, h01, sub_zero, zero_add] at hsum_k'
        rw [hcoup, h0lhs, zero_add]
        have h_rhs :
            0 - 1 / ρ * ∑ i ∈ Finset.range K,
                ⟪(traj (i + 1)).lam - lam, (traj (i + 1)).lam - (traj i).lam⟫_ℝ + 0 =
              -(1 / ρ) * ∑ k ∈ Finset.range K,
                ⟪(traj (k + 1)).lam - lam, (traj (k + 1)).lam - (traj k).lam⟫_ℝ := by ring
        have h_lhs :
            ∑ x ∈ Finset.range K, linearCoupling A (traj (x + 1)).x - ∑ _k ∈ Finset.range K, b =
              ∑ x ∈ Finset.range K, linearCoupling A (traj (x + 1)).x - K • b := by
          rw [Finset.sum_const, Finset.card_range]
        rw [h_lhs]
        have hsum_k'' :
            ⟪lam, ∑ x ∈ Finset.range K, linearCoupling A (traj (x + 1)).x - K • b⟫_ℝ ≤
              0 - 1 / ρ * ∑ i ∈ Finset.range K,
                ⟪(traj (i + 1)).lam - lam, (traj (i + 1)).lam - (traj i).lam⟫_ℝ + 0 := by
          simpa only [Finset.sum_const, Finset.card_range] using hsum_k'
        linarith [hsum_k'', h_rhs]
      rw [hC0_eq, add_zero]
      linarith [hsum_k0, he_id, hlam_sum_nn]
    · have hN_pos : 0 < N := Nat.pos_of_ne_zero hN0
      have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
      have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by positivity)
      have hδ_sq : δ ^ 2 = ρ * M * (N : ℝ) := Real.sq_sqrt (by positivity)
      have hgam_bd :
          ∑ k ∈ Finset.range K, ∑ i : Fin N,
            ⟪(traj (k + 1)).lam - (traj (lastArrival active i k)).gamHat i,
              toEuclideanCLM (A i) ((traj (k + 1)).x i - xStar i)⟫_ℝ ≤
            (M * (N : ℝ) / (2 * δ ^ 2)) * ∑ l ∈ Finset.range K, ‖Δlam l‖ ^ 2 +
              (M * δ ^ 2 * aMax A ^ 2 / 2) *
                ∑ k ∈ Finset.range K, ∑ i : Fin N, ‖(traj (k + 1)).x i - xStar i‖ ^ 2 +
              ((τ : ℝ) * (N : ℝ) / (2 * δ ^ 2)) * ‖ρ • (linearCoupling A x₀ - b)‖ ^ 2 :=
        gamDiff_inner_sum_bound (X := X) (f := f) A b ρ hbd x₀ xStar lam₀ K hδ_pos
      have hlam_coef : M * (N : ℝ) / (2 * δ ^ 2) = 1 / (2 * ρ) := by
        rw [hδ_sq]
        field_simp [hρ.ne', hM_pos.ne', hN_real_pos.ne']
      have hx_coef : M * δ ^ 2 * aMax A ^ 2 / 2 ≤ sigmaMin σ / 2 := by
        rw [hδ_sq]
        have hstep' : (M ^ 2 * (N : ℝ) * aMax A ^ 2) * ρ ≤ sigmaMin σ := hstep
        linarith
      have hinit_eq : ((τ : ℝ) * (N : ℝ) / (2 * δ ^ 2)) * ‖ρ • (linearCoupling A x₀ - b)‖ ^ 2 =
          (τ : ℝ) * ρ * ‖linearCoupling A x₀ - b‖ ^ 2 / (2 * M) := by
        rw [hδ_sq, norm_smul, Real.norm_of_nonneg hρ.le, mul_pow]
        field_simp [hρ.ne', hM_pos.ne', hN_real_pos.ne']
      have hinit_le : ((τ : ℝ) * (N : ℝ) / (2 * δ ^ 2)) * ‖ρ • (linearCoupling A x₀ - b)‖ ^ 2 ≤
          (τ : ℝ) * (N : ℝ) * ρ * ‖linearCoupling A x₀ - b‖ ^ 2 / 2 := by
        rw [hinit_eq]
        have h1_le_prod : 1 ≤ (N : ℝ) * M := by
          nlinarith [show (1 : ℝ) ≤ (N : ℝ) from Nat.one_le_cast.mpr hN_pos]
        have hnum_nn : 0 ≤ (τ : ℝ) * ρ * ‖linearCoupling A x₀ - b‖ ^ 2 := by positivity
        calc (τ : ℝ) * ρ * ‖linearCoupling A x₀ - b‖ ^ 2 / (2 * M)
            = ((τ : ℝ) * ρ * ‖linearCoupling A x₀ - b‖ ^ 2) / (2 * M) := rfl
          _ ≤ ((τ : ℝ) * ρ * ‖linearCoupling A x₀ - b‖ ^ 2 * ((N : ℝ) * M)) / (2 * M) := by
              refine div_le_div_of_nonneg_right ?_ (by positivity)
              calc _ = ((τ : ℝ) * ρ * ‖linearCoupling A x₀ - b‖ ^ 2) * 1 := (mul_one _).symm
                _ ≤ _ := mul_le_mul_of_nonneg_left h1_le_prod hnum_nn
          _ = (τ : ℝ) * (N : ℝ) * ρ * ‖linearCoupling A x₀ - b‖ ^ 2 / 2 := by
              have hd2 : (2 : ℝ) * M ≠ 0 := mul_ne_zero (by norm_num) hM_pos.ne'
              rw [div_eq_div_iff hd2 (by norm_num)]
              ring
      have hx_sum_nonneg :
          0 ≤ ∑ k ∈ Finset.range K, ∑ i : Fin N, ‖(traj (k + 1)).x i - xStar i‖ ^ 2 :=
        Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _
      have hx_bd :
          (M * δ ^ 2 * aMax A ^ 2 / 2) *
              (∑ k ∈ Finset.range K, ∑ i : Fin N, ‖(traj (k + 1)).x i - xStar i‖ ^ 2) ≤
            (sigmaMin σ / 2) *
              (∑ k ∈ Finset.range K, ∑ i : Fin N, ‖(traj (k + 1)).x i - xStar i‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hx_coef hx_sum_nonneg
      rw [hlam_coef] at hgam_bd
      have hgb :
          ∑ k ∈ Finset.range K, ∑ i : Fin N,
            ⟪(traj (k + 1)).lam - (traj (lastArrival active i k)).gamHat i,
              toEuclideanCLM (A i) ((traj (k + 1)).x i - xStar i)⟫_ℝ ≤
            (1 / (2 * ρ)) * ∑ l ∈ Finset.range K, ‖Δlam l‖ ^ 2 +
              (sigmaMin σ / 2) *
                ∑ k ∈ Finset.range K, ∑ i : Fin N, ‖(traj (k + 1)).x i - xStar i‖ ^ 2 +
              (τ : ℝ) * (N : ℝ) * ρ * ‖linearCoupling A x₀ - b‖ ^ 2 / 2 := by
        have hstep1 :
            (1 / (2 * ρ)) * ∑ l ∈ Finset.range K, ‖Δlam l‖ ^ 2 +
                (M * δ ^ 2 * aMax A ^ 2 / 2) *
                  ∑ k ∈ Finset.range K, ∑ i : Fin N, ‖(traj (k + 1)).x i - xStar i‖ ^ 2 ≤
              (1 / (2 * ρ)) * ∑ l ∈ Finset.range K, ‖Δlam l‖ ^ 2 +
                (sigmaMin σ / 2) *
                  ∑ k ∈ Finset.range K, ∑ i : Fin N, ‖(traj (k + 1)).x i - xStar i‖ ^ 2 :=
          add_le_add_right hx_bd _
        exact hgam_bd.trans (add_le_add hstep1 hinit_le)
      have hsum_k_re :
          (∑ k ∈ Finset.range K, ∑ i : Fin N, (f i ((traj (k + 1)).x i) - f i (xStar i))) +
            ⟪lam, ∑ k ∈ Finset.range K, (linearCoupling A (traj (k + 1)).x - b)⟫_ℝ ≤
          -(sigmaMin σ / 2) *
                (∑ k ∈ Finset.range K, ∑ i : Fin N, ‖(traj (k + 1)).x i - xStar i‖ ^ 2) +
              (1 / (2 * ρ)) * ∑ k ∈ Finset.range K, ∑ i : Fin N,
                (‖(traj (lastArrival active i k)).xHat i - xStar i‖ ^ 2 -
                  ‖(traj (k + 1)).x i - xStar i‖ ^ 2) -
              (1 / ρ) * ∑ k ∈ Finset.range K,
                ⟪(traj (k + 1)).lam - lam, (traj (k + 1)).lam - (traj k).lam⟫_ℝ +
              ∑ k ∈ Finset.range K, ∑ i : Fin N,
                ⟪(traj (k + 1)).lam - (traj (lastArrival active i k)).gamHat i,
                  toEuclideanCLM (A i) ((traj (k + 1)).x i - xStar i)⟫_ℝ := by
        simpa only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          using hsum_k
      calc (∑ k ∈ Finset.range K, ∑ i : Fin N, (f i ((traj (k + 1)).x i) - f i (xStar i))) +
            ⟪lam, ∑ k ∈ Finset.range K, (linearCoupling A (traj (k + 1)).x - b)⟫_ℝ
          ≤ -(sigmaMin σ / 2) *
                (∑ k ∈ Finset.range K, ∑ i : Fin N, ‖(traj (k + 1)).x i - xStar i‖ ^ 2) +
              ((τ : ℝ) / (2 * ρ)) * blockNormSq (x₀ - xStar) -
              ((1 / (2 * ρ)) * ‖(traj K).lam - lam‖ ^ 2 - (1 / (2 * ρ)) * ‖lam₀ - lam‖ ^ 2 +
                (1 / (2 * ρ)) * ∑ k ∈ Finset.range K, ‖Δlam k‖ ^ 2) +
              ((1 / (2 * ρ)) * ∑ l ∈ Finset.range K, ‖Δlam l‖ ^ 2 +
                (sigmaMin σ / 2) *
                  ∑ k ∈ Finset.range K, ∑ i : Fin N, ‖(traj (k + 1)).x i - xStar i‖ ^ 2 +
                (τ : ℝ) * (N : ℝ) * ρ * ‖linearCoupling A x₀ - b‖ ^ 2 / 2) := by
              linarith [hsum_k_re, hprox_sum, he_id, hgb]
        _ = (1 / (2 * ρ)) * ‖lam₀ - lam‖ ^ 2 - (1 / (2 * ρ)) * ‖(traj K).lam - lam‖ ^ 2 + C₀ := by
              dsimp only [C₀]; rw [asyncSublinearC0_def]; ring
  -- Convert master inequality into ergodic inequality using convexity of f_i
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hK_ne : (K : ℝ) ≠ 0 := hK_pos.ne'
  have hergodic_tight : ∀ lam : EuclideanSpace ℝ (Fin m),
      (∑ i : Fin N, f i (asyncErgodicAvg X f A b ρ active s₀ K i)) -
        (∑ i : Fin N, f i (xStar i)) +
        ⟪lam, linearCoupling A (asyncErgodicAvg X f A b ρ active s₀ K) - b⟫_ℝ ≤
      ((1 / (2 * ρ)) * ‖lam₀ - lam‖ ^ 2 + C₀) / (K : ℝ) := by
    intro lam
    have hconv_avg : ∑ i : Fin N, f i (asyncErgodicAvg X f A b ρ active s₀ K i) ≤
        ((K : ℝ)⁻¹) * ∑ k ∈ Finset.range K, ∑ i : Fin N, f i ((traj (k + 1)).x i) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have havg_i : asyncErgodicAvg X f A b ρ active s₀ K i =
          ∑ k ∈ Finset.range K, ((K : ℝ)⁻¹) • (traj (k + 1)).x i := by
        rw [asyncErgodicAvg_def]; exact Finset.smul_sum
      rw [havg_i]
      have hsum_w : ∑ _k ∈ Finset.range K, (K : ℝ)⁻¹ = 1 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hK_ne]
      have hjens := (hf_conv i).map_sum_le (fun _ _ ↦ by positivity) hsum_w
        fun k _ ↦ async_iter_mem_X A b hρ active s₀ hx₀ hX_closed hf_conv hf_cont (k + 1) i
      simpa only [smul_eq_mul, ← Finset.mul_sum] using hjens
    have hlin_avg : linearCoupling A (asyncErgodicAvg X f A b ρ active s₀ K) - b =
        ((K : ℝ)⁻¹) • ∑ k ∈ Finset.range K, (linearCoupling A (traj (k + 1)).x - b) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, smul_sub]
      congr 1
      · rw [linearCoupling_def, asyncErgodicAvg_def]
        simp_rw [map_smul, map_sum, ← Finset.smul_sum]
        rw [Finset.sum_comm]; rfl
      · rw [← Nat.cast_smul_eq_nsmul (R := ℝ), smul_smul, inv_mul_cancel₀ hK_ne, one_smul]
    have h1 := hmaster lam
    have hlam_sq_nn : 0 ≤ (1 / (2 * ρ)) * ‖(traj K).lam - lam‖ ^ 2 := by positivity
    have h2 : (∑ k ∈ Finset.range K, ∑ i : Fin N, (f i ((traj (k + 1)).x i) - f i (xStar i))) +
        ⟪lam, ∑ k ∈ Finset.range K, (linearCoupling A (traj (k + 1)).x - b)⟫_ℝ ≤
        (1 / (2 * ρ)) * ‖lam₀ - lam‖ ^ 2 + C₀ := by linarith
    have hsum_f : ∑ k ∈ Finset.range K, ∑ i : Fin N, (f i ((traj (k + 1)).x i) - f i (xStar i)) =
        (∑ k ∈ Finset.range K, ∑ i : Fin N, f i ((traj (k + 1)).x i)) -
          (K : ℝ) * ∑ i : Fin N, f i (xStar i) := by
      simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hsum_f] at h2
    have h2_div : ((K : ℝ)⁻¹) *
        ((∑ k ∈ Finset.range K, ∑ i : Fin N, f i ((traj (k + 1)).x i)) -
          (K : ℝ) * ∑ i : Fin N, f i (xStar i) +
          ⟪lam, ∑ k ∈ Finset.range K, (linearCoupling A (traj (k + 1)).x - b)⟫_ℝ) ≤
        ((1 / (2 * ρ)) * ‖lam₀ - lam‖ ^ 2 + C₀) / (K : ℝ) := by
      calc ((K : ℝ)⁻¹) *
            ((∑ k ∈ Finset.range K, ∑ i : Fin N, f i ((traj (k + 1)).x i)) -
              (K : ℝ) * ∑ i : Fin N, f i (xStar i) +
              ⟪lam, ∑ k ∈ Finset.range K, (linearCoupling A (traj (k + 1)).x - b)⟫_ℝ)
          ≤ ((K : ℝ)⁻¹) * ((1 / (2 * ρ)) * ‖lam₀ - lam‖ ^ 2 + C₀) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = ((1 / (2 * ρ)) * ‖lam₀ - lam‖ ^ 2 + C₀) / (K : ℝ) := by ring
    rw [hlin_avg, real_inner_smul_right]
    have hlin_eq : ((K : ℝ)⁻¹) *
        ((∑ k ∈ Finset.range K, ∑ i : Fin N, f i ((traj (k + 1)).x i)) -
          (K : ℝ) * ∑ i : Fin N, f i (xStar i) +
          ⟪lam, ∑ k ∈ Finset.range K, (linearCoupling A (traj (k + 1)).x - b)⟫_ℝ) =
        ((K : ℝ)⁻¹) * (∑ k ∈ Finset.range K, ∑ i : Fin N, f i ((traj (k + 1)).x i)) -
          ∑ i : Fin N, f i (xStar i) +
          ((K : ℝ)⁻¹) * ⟪lam, ∑ k ∈ Finset.range K, (linearCoupling A (traj (k + 1)).x - b)⟫_ℝ := by
      have hK_mul_inv : (K : ℝ)⁻¹ * (K : ℝ) = 1 := inv_mul_cancel₀ hK_ne
      calc _ = (K : ℝ)⁻¹ * (∑ k ∈ Finset.range K, ∑ i : Fin N, f i ((traj (k + 1)).x i)) -
              ((K : ℝ)⁻¹ * (K : ℝ)) * ∑ i : Fin N, f i (xStar i) +
              (K : ℝ)⁻¹ * ⟪lam, ∑ k ∈ Finset.range K,
                (linearCoupling A (traj (k + 1)).x - b)⟫_ℝ := by
            ring
        _ = _ := by rw [hK_mul_inv, one_mul]
    linarith
  -- Part 1: Feasibility residual bound `‖A xBar - b‖ ≤ C₁ / K`
  let rK : EuclideanSpace ℝ (Fin m) :=
    linearCoupling A (asyncErgodicAvg X f A b ρ active s₀ K) - b
  have hfeas : ‖rK‖ ≤ C₁ / (K : ℝ) := by
    by_cases hr0 : rK = 0
    · rw [hr0, norm_zero]
      have hC0_nn : 0 ≤ C₀ := by
        dsimp only [C₀]; rw [asyncSublinearC0_def]
        have := blockNormSq_nonneg (x₀ - xStar); positivity
      have hC1_nn : 0 ≤ C₁ := by
        dsimp only [C₁]; rw [asyncSublinearC1_def]; positivity
      exact div_nonneg hC1_nn hK_pos.le
    · have hr_pos : 0 < ‖rK‖ := norm_pos_iff.mpr hr0
      let uK : EuclideanSpace ℝ (Fin m) := (‖rK‖⁻¹) • rK
      have huK_norm : ‖uK‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le),
          inv_mul_cancel₀ hr_pos.ne']
      have huK_inner : ⟪uK, rK⟫_ℝ = ‖rK‖ := by
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
          inv_mul_cancel₀ hr_pos.ne', one_mul]
      have h_sad_ge : 0 ≤ (∑ i : Fin N, f i (asyncErgodicAvg X f A b ρ active s₀ K i)) -
          (∑ i : Fin N, f i (xStar i)) + ⟪lamStar, rK⟫_ℝ := by
        have h := hsaddle.obj_add_inner_ge hmem_avg
        dsimp only [rK]; linarith
      have h_tri_norm : ‖lam₀ - (lamStar + uK)‖ ≤ ‖lam₀ - lamStar‖ + 1 := by
        calc ‖lam₀ - (lamStar + uK)‖ = ‖(lam₀ - lamStar) - uK‖ := by congr 1; abel
          _ ≤ ‖lam₀ - lamStar‖ + ‖uK‖ := norm_sub_le _ _
          _ = ‖lam₀ - lamStar‖ + 1 := by rw [huK_norm]
      have h_sq_norm : ‖lam₀ - (lamStar + uK)‖ ^ 2 ≤ (‖lam₀ - lamStar‖ + 1) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h_tri_norm 2
      have h_erg := hergodic_tight (lamStar + uK)
      rw [inner_add_left, huK_inner] at h_erg
      have h_rhs : ((1 / (2 * ρ)) * ‖lam₀ - (lamStar + uK)‖ ^ 2 + C₀) / (K : ℝ) ≤
          C₁ / (K : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ hK_pos.le
        dsimp only [C₁]; rw [asyncSublinearC1_def]
        have hm := mul_le_mul_of_nonneg_left h_sq_norm (by positivity : 0 ≤ 1 / (2 * ρ))
        linarith
      dsimp only [rK] at h_erg ⊢
      linarith
  -- Part 2: Objective value gap `|∑ f_i(xBar_i) - ∑ f_i(x*_i)| ≤ (‖lamStar‖ * C₁ + C₂) / K`
  have hobj : |(∑ i : Fin N, f i (asyncErgodicAvg X f A b ρ active s₀ K i)) -
      ∑ i : Fin N, f i (xStar i)| ≤ (‖lamStar‖ * C₁ + C₂) / (K : ℝ) := by
    have hupper_lam : (∑ i : Fin N, f i (asyncErgodicAvg X f A b ρ active s₀ K i)) -
        (∑ i : Fin N, f i (xStar i)) + ⟪lamStar, rK⟫_ℝ ≤ C₂ / (K : ℝ) := by
      dsimp only [C₂]; rw [asyncSublinearC2_def]; exact hergodic_tight lamStar
    have hlower_lam : 0 ≤ (∑ i : Fin N, f i (asyncErgodicAvg X f A b ρ active s₀ K i)) -
        (∑ i : Fin N, f i (xStar i)) + ⟪lamStar, rK⟫_ℝ := by
      have h := hsaddle.obj_add_inner_ge hmem_avg
      dsimp only [rK]; linarith
    have hcs : |⟪lamStar, rK⟫_ℝ| ≤ ‖lamStar‖ * ‖rK‖ := abs_real_inner_le_norm lamStar rK
    have hinner_bd : ‖lamStar‖ * ‖rK‖ ≤ ‖lamStar‖ * (C₁ / (K : ℝ)) :=
      mul_le_mul_of_nonneg_left hfeas (norm_nonneg _)
    have habs_inner : |⟪lamStar, rK⟫_ℝ| ≤ ‖lamStar‖ * C₁ / (K : ℝ) := by
      calc |⟪lamStar, rK⟫_ℝ| ≤ ‖lamStar‖ * ‖rK‖ := hcs
        _ ≤ ‖lamStar‖ * (C₁ / (K : ℝ)) := hinner_bd
        _ = ‖lamStar‖ * C₁ / (K : ℝ) := by ring
    obtain ⟨h1, h2⟩ := abs_le.mp habs_inner
    have hC2_nn : (0 : ℝ) ≤ C₂ / (K : ℝ) := by
      dsimp only [C₂, C₀]; rw [asyncSublinearC2_def, asyncSublinearC0_def]
      have := blockNormSq_nonneg (x₀ - xStar)
      exact div_nonneg (by positivity) hK_pos.le
    rw [abs_le]
    constructor <;> linarith [show (‖lamStar‖ * C₁ + C₂) / (K : ℝ) =
      ‖lamStar‖ * C₁ / (K : ℝ) + C₂ / (K : ℝ) by ring]
  exact ⟨hmem_avg, hfeas, hobj⟩

/-- For $\tau \ge 2$, $\max(3\tau - 2, 2) = 3\tau - 2$, reducing the repaired step-size
condition of `asyncPCPM_sublinear_convergence` to $(3\tau - 2)^2 N A_{\max}^2 \rho \le
\sigma_{\min}$. -/
theorem asyncStepSize_of_two_le_delay {N τ : ℕ} (hτ2 : 2 ≤ τ) (aMaxVal sigmaMinVal ρ : ℝ)
    (hstep : ((3 * (τ : ℝ) - 2) ^ 2 * (N : ℝ) * aMaxVal ^ 2) * ρ ≤ sigmaMinVal) :
    (max (3 * (τ : ℝ) - 2) 2 ^ 2 * (N : ℝ) * aMaxVal ^ 2) * ρ ≤ sigmaMinVal := by
  have h2τ : (2 : ℝ) ≤ (τ : ℝ) := Nat.ofNat_le_cast.mpr hτ2
  rwa [max_eq_left (by linarith)]

/-- **Ergodic $O(1/K)$ sublinear convergence under the $25 N (\tau - 1)^2 A_{\max}^2$ step-size
bound** (Theorem 3.2, `thm: sub-linear convergence`, Appendix B, `main.tex:1109`):
for all $\tau \ge 2$, $25 N (\tau - 1)^2 A_{\max}^2 \rho \le \sigma_{\min}$ implies
$(3\tau - 2)^2 N A_{\max}^2 \rho \le \sigma_{\min}$, yielding the $O(1/K)$ ergodic convergence
bounds of `asyncPCPM_sublinear_convergence`. -/
theorem asyncPCPM_sublinear_convergence_appendix_stepSize
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ}
    {A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {σ : Fin N → ℝ} {xStar : BlockVec n} {lamStar : EuclideanSpace ℝ (Fin m)}
    {τ : ℕ} {active : ℕ → Finset (Fin N)} {ρ : ℝ}
    (hX_closed : ∀ i : Fin N, IsClosed (X i))
    (hsaddle : IsLinearSaddlePoint X f A b xStar lamStar)
    (hstrong : HasStrongConvexObjectives X f σ)
    (hnd : HasNonincreasingDelays τ active) (hτ2 : 2 ≤ τ) (hρ : 0 < ρ)
    (hstep : (25 * (N : ℝ) * ((τ : ℝ) - 1) ^ 2 * aMax A ^ 2) * ρ ≤ sigmaMin σ)
    (x₀ : BlockVec n) (hx₀ : ∀ i : Fin N, x₀ i ∈ X i) (lam₀ : EuclideanSpace ℝ (Fin m)) :
    let s₀ := asyncPCPMInit A b ρ x₀ lam₀
    let C₁ := asyncSublinearC1 A b τ ρ x₀ xStar lam₀ lamStar
    let C₂ := asyncSublinearC2 A b τ ρ x₀ xStar lam₀ lamStar
    ∀ K : ℕ, 0 < K →
      (∀ i : Fin N, asyncErgodicAvg X f A b ρ active s₀ K i ∈ X i) ∧
        ‖linearCoupling A (asyncErgodicAvg X f A b ρ active s₀ K) - b‖ ≤ C₁ / (K : ℝ) ∧
        |(∑ i : Fin N, f i (asyncErgodicAvg X f A b ρ active s₀ K i)) -
            ∑ i : Fin N, f i (xStar i)| ≤
          (‖lamStar‖ * C₁ + C₂) / (K : ℝ) := by
  have hτ_real : (2 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hτ2
  have hcoef_le : (3 * (τ : ℝ) - 2) ^ 2 ≤ 25 * ((τ : ℝ) - 1) ^ 2 := by
    have hsq : (25 * ((τ : ℝ) - 1) ^ 2) - (3 * (τ : ℝ) - 2) ^ 2 =
        (2 * (τ : ℝ) - 3) * (8 * (τ : ℝ) - 7) := by ring
    nlinarith [show 0 ≤ 2 * (τ : ℝ) - 3 by linarith, show 0 ≤ 8 * (τ : ℝ) - 7 by linarith]
  have hstep' : ((3 * (τ : ℝ) - 2) ^ 2 * (N : ℝ) * aMax A ^ 2) * ρ ≤ sigmaMin σ := by
    have hnn : 0 ≤ (N : ℝ) * aMax A ^ 2 * ρ := by positivity
    calc ((3 * (τ : ℝ) - 2) ^ 2 * (N : ℝ) * aMax A ^ 2) * ρ
        = (3 * (τ : ℝ) - 2) ^ 2 * ((N : ℝ) * aMax A ^ 2 * ρ) := by ring
      _ ≤ (25 * ((τ : ℝ) - 1) ^ 2) * ((N : ℝ) * aMax A ^ 2 * ρ) :=
          mul_le_mul_of_nonneg_right hcoef_le hnn
      _ = (25 * (N : ℝ) * ((τ : ℝ) - 1) ^ 2 * aMax A ^ 2) * ρ := by ring
      _ ≤ sigmaMin σ := hstep
  exact asyncPCPM_sublinear_convergence hX_closed hsaddle hstrong hnd hρ
    (asyncStepSize_of_two_le_delay hτ2 _ _ _ hstep') x₀ hx₀ lam₀

/-- **Ergodic $O(1/K)$ sublinear convergence under Slater's constraint qualification**
(Theorem 3.2, `thm: sub-linear convergence`, `main.tex:549-559`):
given primal optimality `IsLinearPrimalOptimal` and Slater's relative-interior condition
`HasLinearSlaterCQ`, existence of a saddle-point multiplier $\bm{\lambda}^*$ follows from
`exists_isLinearSaddlePoint_of_hasLinearSlaterCQ`. -/
theorem asyncPCPM_sublinear_convergence_of_hasLinearSlaterCQ
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ}
    {A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {σ : Fin N → ℝ} {xStar : BlockVec n}
    {τ : ℕ} {active : ℕ → Finset (Fin N)} {ρ : ℝ}
    (hX_closed : ∀ i : Fin N, IsClosed (X i))
    (hstrong : HasStrongConvexObjectives X f σ)
    (hslater : HasLinearSlaterCQ X A b)
    (hopt : IsLinearPrimalOptimal X f A b xStar)
    (hnd : HasNonincreasingDelays τ active) (hρ : 0 < ρ)
    (hstep : (max (3 * (τ : ℝ) - 2) 2 ^ 2 * (N : ℝ) * aMax A ^ 2) * ρ ≤ sigmaMin σ)
    (x₀ : BlockVec n) (hx₀ : ∀ i : Fin N, x₀ i ∈ X i) (lam₀ : EuclideanSpace ℝ (Fin m)) :
    ∃ (lamStar : EuclideanSpace ℝ (Fin m)),
      IsLinearSaddlePoint X f A b xStar lamStar ∧
      (let s₀ := asyncPCPMInit A b ρ x₀ lam₀
       let C₁ := asyncSublinearC1 A b τ ρ x₀ xStar lam₀ lamStar
       let C₂ := asyncSublinearC2 A b τ ρ x₀ xStar lam₀ lamStar
       ∀ K : ℕ, 0 < K →
         (∀ i : Fin N, asyncErgodicAvg X f A b ρ active s₀ K i ∈ X i) ∧
           ‖linearCoupling A (asyncErgodicAvg X f A b ρ active s₀ K) - b‖ ≤ C₁ / (K : ℝ) ∧
           |(∑ i : Fin N, f i (asyncErgodicAvg X f A b ρ active s₀ K i)) -
               ∑ i : Fin N, f i (xStar i)| ≤
             (‖lamStar‖ * C₁ + C₂) / (K : ℝ)) := by
  have hX_conv : ∀ i : Fin N, Convex ℝ (X i) := fun i ↦ (hstrong i).2.1.1
  have hf_conv : ∀ i : Fin N, ConvexOn ℝ (X i) (f i) := fun i ↦
    (hstrong i).2.1.convexOn (fun r ↦ mul_nonneg (div_nonneg (hstrong i).1.le (by norm_num))
      (sq_nonneg r))
  obtain ⟨lamStar, hsaddle⟩ := exists_isLinearSaddlePoint_of_hasLinearSlaterCQ
    hX_conv hf_conv hslater hopt
  exact ⟨lamStar, hsaddle,
    asyncPCPM_sublinear_convergence hX_closed hsaddle hstrong hnd hρ hstep x₀ hx₀ lam₀⟩

end RepairedTheorem32

end Papers.arxiv_2103_13560
