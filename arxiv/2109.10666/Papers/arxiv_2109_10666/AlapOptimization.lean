module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Antoine Aspeel, Kwesi Rutledge, Raphaël M. Jungers, Benoit Macq, and Necmiye Özay,
"Optimal Control for Linear Networked Control Systems with Information Transmission Constraints",
arXiv:2109.10666 (2021-09-22), https://arxiv.org/abs/2109.10666.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2109_10666.MilpEquivalence

/-!
# Safety as Long as Possible: Optimization, Monotonicity, MILP Reduction, and Binary Search

This module formalizes Section II-A (`sections/related_problems.tex`, Problem 2) of Antoine
Aspeel, Kwesi Rutledge, Raphaël M. Jungers, Benoit Macq, and Necmiye Özay, *Optimal Control for
Linear Networked Control Systems with Information Transmission Constraints* (`arXiv:2109.10666v1`).

## Main declarations

- `Papers.arxiv_2109_10666.SafetyAlapCandidateFeasible`: candidate horizon feasibility for
  Problem 2, faithfully quantifying $w_t \in \mathcal{W}$ and $v_t \in \mathcal{V}$ over
  $t \in \{0, \dots, T - 1\}$.
- `Papers.arxiv_2109_10666.IsOptimalAlapHorizon`: maximization objective
  $\max_{T \in \{0, \dots, \bar{T}\}} T$ of Problem 2 (`IsGreatest`).
- `Papers.arxiv_2109_10666.safetyProblemFeasible_of_le`: downward horizon monotonicity under
  nonempty $\mathcal{W}, \mathcal{V}$.
- `Papers.arxiv_2109_10666.safetyAlapCandidateFeasible_iff_safetyProblemFeasible`: unconditional
  equivalence between Problem 2 candidate feasibility and Problem 1 feasibility at $T \le \bar{T}$.
- `Papers.arxiv_2109_10666.isOptimalAlapHorizon_iff_isGreatest_safetyProblem`,
  `Papers.arxiv_2109_10666.isOptimalAlapHorizon_iff_isGreatest_milp`: equivalence of Problem 2
  optimal horizons with the largest $T \le \bar{T}$ feasible for Problem 1 and (under
  `UncertaintyNonempty`) for the MILP of Theorem 1.
- `Papers.arxiv_2109_10666.existsUnique_isOptimalAlapHorizon_of_zero_feasible`: existence and
  uniqueness of an optimal horizon $T^* \le \bar{T}$ whenever horizon $0$ is feasible.
- `Papers.arxiv_2109_10666.safetyAlapCandidateFeasible_iff_le_optimal`: monotone-threshold
  characterization certifying binary search.
- `Papers.arxiv_2109_10666.binarySearchMax`, `Papers.arxiv_2109_10666.binarySearchMax_spec`,
  `Papers.arxiv_2109_10666.binarySearchMax_safetyProblem_optimal`,
  `Papers.arxiv_2109_10666.binarySearchMax_milp_optimal`: exact binary search recovering the
  optimal horizon $T^*$ in at most $\lceil \log_2(\bar{T} + 1) \rceil$ feasibility queries.

## Source correspondence

- Section II-A (`sections/related_problems.tex`): Problem 2 (lines 55–74), reduction to
  Problem 1, downward horizon monotonicity, and $O(\log_2 \bar{T})$ binary search.

## Formalization notes

See `README.md#formalization-notes` Item 1 regarding the nonemptiness requirement on
$\mathcal{W}, \mathcal{V}$ for downward horizon monotonicity (`related_problems.tex:74`).
-/

@[expose] public section

namespace Papers.arxiv_2109_10666

open Matrix

section AlapOptimization

variable {n_x n_u n_y n_z m_X m_W m_V m_U m_Z : ℕ}

/-- Candidate horizon feasibility for the safety-as-long-as-possible optimization problem at horizon
$T \le \bar{T}$ with budgets `(N_m, N_c)` over ambient horizon $\bar{T}$: binary schedules and
controller gains are defined on $\mathrm{Fin}\,\bar{T}$ meeting the budget bounds, while all
$x_0 \in \mathcal{X}_0$ and disturbances with $w_t \in \mathcal{W}$, $v_t \in \mathcal{V}$ for
$t < T$ keep $z_t \in \mathcal{Z}$ for $t \le T$ and $u_t \in \mathcal{U}$ for $t < T$. -/
def SafetyAlapCandidateFeasible
    (sys : PolyhedralSystem n_x n_u n_y n_z m_X m_W m_V m_U m_Z) (T_bar T N_m N_c : ℕ) : Prop :=
  ∃ (hT : T ≤ T_bar) (σ_m σ_c : Fin T_bar → ℝ) (f : Fin T_bar → Fin n_u → ℝ)
    (F : Fin T_bar → Fin T_bar → Matrix (Fin n_u) (Fin n_y) ℝ),
      IsBinarySchedule σ_m ∧ IsBinarySchedule σ_c ∧ SatisfiesBudget N_m N_c σ_m σ_c ∧
      ∀ (x₀ : Fin n_x → ℝ) (w : Fin T_bar → Fin n_x → ℝ) (v : Fin T_bar → Fin n_y → ℝ),
        x₀ ∈ sys.setX₀ →
        (∀ t : Fin T, w (Fin.castLE hT t) ∈ sys.setW) →
        (∀ t : Fin T, v (Fin.castLE hT t) ∈ sys.setV) →
          (∀ t : Fin (T + 1),
            scheduledOutput sys σ_m σ_c f F x₀ w v ⟨t.val, by omega⟩ ∈ sys.setZ) ∧
          (∀ t : Fin T,
            scheduledInput sys σ_m σ_c f F x₀ w v ⟨t.val, by omega⟩ ∈ sys.setU)

/-- Definitional unfolding of `SafetyAlapCandidateFeasible`. -/
lemma safetyAlapCandidateFeasible_def
    (sys : PolyhedralSystem n_x n_u n_y n_z m_X m_W m_V m_U m_Z) (T_bar T N_m N_c : ℕ) :
    SafetyAlapCandidateFeasible sys T_bar T N_m N_c =
      ∃ (hT : T ≤ T_bar) (σ_m σ_c : Fin T_bar → ℝ) (f : Fin T_bar → Fin n_u → ℝ)
        (F : Fin T_bar → Fin T_bar → Matrix (Fin n_u) (Fin n_y) ℝ),
          IsBinarySchedule σ_m ∧ IsBinarySchedule σ_c ∧ SatisfiesBudget N_m N_c σ_m σ_c ∧
          ∀ (x₀ : Fin n_x → ℝ) (w : Fin T_bar → Fin n_x → ℝ) (v : Fin T_bar → Fin n_y → ℝ),
            x₀ ∈ sys.setX₀ →
            (∀ t : Fin T, w (Fin.castLE hT t) ∈ sys.setW) →
            (∀ t : Fin T, v (Fin.castLE hT t) ∈ sys.setV) →
              (∀ t : Fin (T + 1),
                scheduledOutput sys σ_m σ_c f F x₀ w v ⟨t.val, by omega⟩ ∈ sys.setZ) ∧
              (∀ t : Fin T,
                scheduledInput sys σ_m σ_c f F x₀ w v ⟨t.val, by omega⟩ ∈ sys.setU) :=
  rfl

lemma safetyAlapCandidateFeasible_iff
    {sys : PolyhedralSystem n_x n_u n_y n_z m_X m_W m_V m_U m_Z} {T_bar T N_m N_c : ℕ} :
    SafetyAlapCandidateFeasible sys T_bar T N_m N_c ↔
      ∃ (hT : T ≤ T_bar) (σ_m σ_c : Fin T_bar → ℝ) (f : Fin T_bar → Fin n_u → ℝ)
        (F : Fin T_bar → Fin T_bar → Matrix (Fin n_u) (Fin n_y) ℝ),
          IsBinarySchedule σ_m ∧ IsBinarySchedule σ_c ∧ SatisfiesBudget N_m N_c σ_m σ_c ∧
          ∀ (x₀ : Fin n_x → ℝ) (w : Fin T_bar → Fin n_x → ℝ) (v : Fin T_bar → Fin n_y → ℝ),
            x₀ ∈ sys.setX₀ →
            (∀ t : Fin T, w (Fin.castLE hT t) ∈ sys.setW) →
            (∀ t : Fin T, v (Fin.castLE hT t) ∈ sys.setV) →
              (∀ t : Fin (T + 1),
                scheduledOutput sys σ_m σ_c f F x₀ w v ⟨t.val, by omega⟩ ∈ sys.setZ) ∧
              (∀ t : Fin T,
                scheduledInput sys σ_m σ_c f F x₀ w v ⟨t.val, by omega⟩ ∈ sys.setU) :=
  Iff.rfl

/-- Optimality predicate for the safety-as-long-as-possible maximization problem: `T_star` is the
largest horizon in $\{0, \dots, \bar{T}\}$ for which `SafetyAlapCandidateFeasible` holds. -/
def IsOptimalAlapHorizon
    (sys : PolyhedralSystem n_x n_u n_y n_z m_X m_W m_V m_U m_Z) (T_bar N_m N_c T_star : ℕ) :
    Prop :=
  IsGreatest {T : ℕ | SafetyAlapCandidateFeasible sys T_bar T N_m N_c} T_star

/-- Definitional unfolding of `IsOptimalAlapHorizon`. -/
lemma isOptimalAlapHorizon_def
    (sys : PolyhedralSystem n_x n_u n_y n_z m_X m_W m_V m_U m_Z) (T_bar N_m N_c T_star : ℕ) :
    IsOptimalAlapHorizon sys T_bar N_m N_c T_star =
      IsGreatest {T : ℕ | SafetyAlapCandidateFeasible sys T_bar T N_m N_c} T_star :=
  rfl

@[simp, grind =]
lemma isOptimalAlapHorizon_iff
    {sys : PolyhedralSystem n_x n_u n_y n_z m_X m_W m_V m_U m_Z} {T_bar N_m N_c T_star : ℕ} :
    IsOptimalAlapHorizon sys T_bar N_m N_c T_star ↔
      SafetyAlapCandidateFeasible sys T_bar T_star N_m N_c ∧
        ∀ T, SafetyAlapCandidateFeasible sys T_bar T N_m N_c → T ≤ T_star :=
  Iff.rfl

private lemma sum_castLE_le_of_binary {T T' : ℕ} (hTT' : T ≤ T') {σ : Fin T' → ℝ}
    (hσ : IsBinarySchedule σ) :
    (∑ t : Fin T, σ (Fin.castLE hTT' t)) ≤ ∑ t : Fin T', σ t := by
  have hsub : Finset.univ.map (Fin.castLEEmb hTT') ⊆ (Finset.univ : Finset (Fin T')) :=
    Finset.subset_univ _
  calc
    ∑ t : Fin T, σ (Fin.castLE hTT' t)
      = ∑ t ∈ Finset.univ.map (Fin.castLEEmb hTT'), σ t := by
          rw [Finset.sum_map]
          rfl
    _ ≤ ∑ t : Fin T', σ t :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ hσ.nonneg i

/-- **Downward monotonicity of finite-horizon safety feasibility in the horizon**: if
`SafetyProblemFeasible sys T' N_m N_c` holds and the disturbance sets $\mathcal{W}, \mathcal{V}$
are nonempty, then `SafetyProblemFeasible sys T N_m N_c` holds for every $T \le T'$. -/
theorem safetyProblemFeasible_of_le
    (sys : PolyhedralSystem n_x n_u n_y n_z m_X m_W m_V m_U m_Z)
    {T T' N_m N_c : ℕ} (hTT' : T ≤ T')
    (hW : sys.setW.Nonempty) (hV : sys.setV.Nonempty)
    (hfeas : SafetyProblemFeasible sys T' N_m N_c) :
    SafetyProblemFeasible sys T N_m N_c := by
  rcases hfeas with ⟨σ_m, σ_c, f, F, hσm, hσc, hbud, hsafe⟩
  rcases hW with ⟨w₀, hw₀⟩
  rcases hV with ⟨v₀, hv₀⟩
  refine ⟨fun t ↦ σ_m (Fin.castLE hTT' t), fun t ↦ σ_c (Fin.castLE hTT' t),
    fun t ↦ f (Fin.castLE hTT' t), fun t τ ↦ F (Fin.castLE hTT' t) (Fin.castLE hTT' τ),
    fun t ↦ hσm _, fun t ↦ hσc _,
    ⟨le_trans (sum_castLE_le_of_binary hTT' hσm) hbud.1,
      le_trans (sum_castLE_le_of_binary hTT' hσc) hbud.2⟩,
    fun x₀ w v hx₀ hw hv ↦ ?_⟩
  let w' : Fin T' → Fin n_x → ℝ := fun t ↦ if ht : t.val < T then w ⟨t.val, ht⟩ else w₀
  let v' : Fin T' → Fin n_y → ℝ := fun t ↦ if ht : t.val < T then v ⟨t.val, ht⟩ else v₀
  have hw' : ∀ t, w' t ∈ sys.setW := fun t ↦ by
    dsimp only [w']
    split_ifs with ht
    · exact hw ⟨t.val, ht⟩
    · exact hw₀
  have hv' : ∀ t, v' t ∈ sys.setV := fun t ↦ by
    dsimp only [v']
    split_ifs with ht
    · exact hv ⟨t.val, ht⟩
    · exact hv₀
  have hw_res : (fun t : Fin T ↦ w' (Fin.castLE hTT' t)) = w := by
    funext t; simp [w', t.isLt]
  have hv_res : (fun t : Fin T ↦ v' (Fin.castLE hTT' t)) = v := by
    funext t; simp [v', t.isLt]
  have hsafe' := hsafe x₀ w' v' hx₀ hw' hv'
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · have hout := scheduledOutput_horizon_restrict sys hTT' σ_m σ_c f F x₀ w' v' t
    rw [hw_res, hv_res] at hout
    rw [hout]
    exact hsafe'.1 ⟨t.val, by omega⟩
  · have hin := scheduledInput_horizon_restrict sys hTT' σ_m σ_c f F x₀ w' v' t
    rw [hw_res, hv_res] at hin
    rw [hin]
    exact hsafe'.2 ⟨t.val, by omega⟩

/-- **Unconditional equivalence of safety-as-long-as-possible candidate feasibility and
fixed-horizon safety feasibility**: a candidate horizon $T \le \bar{T}$ satisfies
`SafetyAlapCandidateFeasible sys T_bar T N_m N_c` if and only if
`SafetyProblemFeasible sys T N_m N_c` holds. -/
theorem safetyAlapCandidateFeasible_iff_safetyProblemFeasible
    (sys : PolyhedralSystem n_x n_u n_y n_z m_X m_W m_V m_U m_Z)
    {T_bar T N_m N_c : ℕ} (hT : T ≤ T_bar) :
    SafetyAlapCandidateFeasible sys T_bar T N_m N_c ↔ SafetyProblemFeasible sys T N_m N_c := by
  constructor
  · rintro ⟨_, σ_m, σ_c, f, F, hσm, hσc, hbud, hsafe⟩
    refine ⟨fun t ↦ σ_m (Fin.castLE hT t), fun t ↦ σ_c (Fin.castLE hT t),
      fun t ↦ f (Fin.castLE hT t), fun t τ ↦ F (Fin.castLE hT t) (Fin.castLE hT τ),
      fun t ↦ hσm _, fun t ↦ hσc _,
      ⟨le_trans (sum_castLE_le_of_binary hT hσm) hbud.1,
        le_trans (sum_castLE_le_of_binary hT hσc) hbud.2⟩,
      fun x₀ w v hx₀ hw hv ↦ ?_⟩
    let w' : Fin T_bar → Fin n_x → ℝ := fun t ↦ if ht : t.val < T then w ⟨t.val, ht⟩ else 0
    let v' : Fin T_bar → Fin n_y → ℝ := fun t ↦ if ht : t.val < T then v ⟨t.val, ht⟩ else 0
    have hw' : ∀ t : Fin T, w' (Fin.castLE hT t) ∈ sys.setW := fun t ↦ by
      simpa [w', t.isLt] using hw t
    have hv' : ∀ t : Fin T, v' (Fin.castLE hT t) ∈ sys.setV := fun t ↦ by
      simpa [v', t.isLt] using hv t
    have hw_res : (fun t : Fin T ↦ w' (Fin.castLE hT t)) = w := by
      funext t; simp [w', t.isLt]
    have hv_res : (fun t : Fin T ↦ v' (Fin.castLE hT t)) = v := by
      funext t; simp [v', t.isLt]
    have hsafe' := hsafe x₀ w' v' hx₀ hw' hv'
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · have hout := scheduledOutput_horizon_restrict sys hT σ_m σ_c f F x₀ w' v' t
      rw [hw_res, hv_res] at hout
      rw [hout]
      exact hsafe'.1 t
    · have hin := scheduledInput_horizon_restrict sys hT σ_m σ_c f F x₀ w' v' t
      rw [hw_res, hv_res] at hin
      rw [hin]
      exact hsafe'.2 t
  · rintro ⟨σ_m, σ_c, f, F, hσm, hσc, hbud, hsafe⟩
    let σ_m' : Fin T_bar → ℝ := fun t ↦ if ht : t.val < T then σ_m ⟨t.val, ht⟩ else 0
    let σ_c' : Fin T_bar → ℝ := fun t ↦ if ht : t.val < T then σ_c ⟨t.val, ht⟩ else 0
    let f' : Fin T_bar → Fin n_u → ℝ := fun t ↦ if ht : t.val < T then f ⟨t.val, ht⟩ else 0
    let F' : Fin T_bar → Fin T_bar → Matrix (Fin n_u) (Fin n_y) ℝ := fun t τ ↦
      if ht : t.val < T then if hτ : τ.val < T then F ⟨t.val, ht⟩ ⟨τ.val, hτ⟩ else 0 else 0
    have hsum_eq : ∀ (σ : Fin T → ℝ),
        (∑ t : Fin T_bar, if ht : t.val < T then σ ⟨t.val, ht⟩ else 0) = ∑ t : Fin T, σ t := by
      intro σ
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
        (p := fun t : Fin T_bar ↦ t.val < T)]
      have hzero :
          ∑ t ∈ Finset.univ.filter (fun t : Fin T_bar ↦ ¬ t.val < T),
            (if ht : t.val < T then σ ⟨t.val, ht⟩ else 0) = 0 := by
        refine Finset.sum_eq_zero fun t ht ↦ ?_
        have hnot : ¬ t.val < T := (Finset.mem_filter.mp ht).2
        simp [hnot]
      rw [hzero, add_zero]
      refine Finset.sum_bij
        (fun (t : Fin T_bar) ht ↦ (⟨t.val, (Finset.mem_filter.mp ht).2⟩ : Fin T))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun a _ b _ h ↦ Fin.ext (congrArg (fun x : Fin T ↦ x.val) h))
        (fun t _ ↦ ⟨Fin.castLE hT t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.isLt⟩,
          Fin.ext rfl⟩)
        (fun t ht ↦ by simp [(Finset.mem_filter.mp ht).2])
    refine ⟨hT, σ_m', σ_c', f', F', ?_, ?_, ?_, ?_⟩
    · intro t
      dsimp only [σ_m']
      split_ifs with ht
      · exact hσm _
      · exact Or.inl rfl
    · intro t
      dsimp only [σ_c']
      split_ifs with ht
      · exact hσc _
      · exact Or.inl rfl
    · exact ⟨by simpa [σ_m', hsum_eq σ_m] using hbud.1,
        by simpa [σ_c', hsum_eq σ_c] using hbud.2⟩
    · intro x₀ w v hx₀ hw hv
      have hσm_res : (fun t : Fin T ↦ σ_m' (Fin.castLE hT t)) = σ_m := by
        funext t; simp [σ_m', t.isLt]
      have hσc_res : (fun t : Fin T ↦ σ_c' (Fin.castLE hT t)) = σ_c := by
        funext t; simp [σ_c', t.isLt]
      have hf_res : (fun t : Fin T ↦ f' (Fin.castLE hT t)) = f := by
        funext t; simp [f', t.isLt]
      have hF_res : (fun t τ : Fin T ↦ F' (Fin.castLE hT t) (Fin.castLE hT τ)) = F := by
        funext t τ; simp [F', t.isLt, τ.isLt]
      have hsafe' := hsafe x₀ (fun t ↦ w (Fin.castLE hT t)) (fun t ↦ v (Fin.castLE hT t))
        hx₀ hw hv
      refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
      · have hout := scheduledOutput_horizon_restrict sys hT σ_m' σ_c' f' F' x₀ w v t
        rw [hσm_res, hσc_res, hf_res, hF_res] at hout
        rw [← hout]
        exact hsafe'.1 t
      · have hin := scheduledInput_horizon_restrict sys hT σ_m' σ_c' f' F' x₀ w v t
        rw [hσm_res, hσc_res, hf_res, hF_res] at hin
        rw [← hin]
        exact hsafe'.2 t

/-- **Reduction of the safety-as-long-as-possible maximization problem**: `T_star` is an optimal
horizon (`IsOptimalAlapHorizon`) if and only if `T_star` is the greatest $T \le \bar{T}$ for
which `SafetyProblemFeasible sys T N_m N_c` holds. -/
theorem isOptimalAlapHorizon_iff_isGreatest_safetyProblem
    (sys : PolyhedralSystem n_x n_u n_y n_z m_X m_W m_V m_U m_Z) (T_bar N_m N_c T_star : ℕ) :
    IsOptimalAlapHorizon sys T_bar N_m N_c T_star ↔
      IsGreatest {T : ℕ | T ≤ T_bar ∧ SafetyProblemFeasible sys T N_m N_c} T_star := by
  have hset :
      {T : ℕ | SafetyAlapCandidateFeasible sys T_bar T N_m N_c} =
        {T : ℕ | T ≤ T_bar ∧ SafetyProblemFeasible sys T N_m N_c} := by
    ext T
    constructor
    · intro h
      have hT : T ≤ T_bar := h.1
      exact ⟨hT, (safetyAlapCandidateFeasible_iff_safetyProblemFeasible sys hT).mp h⟩
    · rintro ⟨hT, hfeas⟩
      exact (safetyAlapCandidateFeasible_iff_safetyProblemFeasible sys hT).mpr hfeas
  rw [isOptimalAlapHorizon_def, hset]

/-- **MILP characterization of optimal safety-as-long-as-possible horizons**: when the uncertainty
polyhedra $\mathcal{X}_0, \mathcal{W}, \mathcal{V}$ are nonempty, `T_star` is an optimal horizon
(`IsOptimalAlapHorizon`) if and only if `T_star` is the greatest $T \le \bar{T}$ for which the
Q-parameterized MILP (`MilpFeasible`) is feasible. -/
theorem isOptimalAlapHorizon_iff_isGreatest_milp
    (sys : PolyhedralSystem n_x n_u n_y n_z m_X m_W m_V m_U m_Z) (T_bar N_m N_c T_star : ℕ)
    (hne : sys.UncertaintyNonempty) :
    IsOptimalAlapHorizon sys T_bar N_m N_c T_star ↔
      IsGreatest {T : ℕ | T ≤ T_bar ∧ MilpFeasible sys T N_m N_c} T_star := by
  rw [isOptimalAlapHorizon_iff_isGreatest_safetyProblem]
  have hset :
      {T : ℕ | T ≤ T_bar ∧ SafetyProblemFeasible sys T N_m N_c} =
        {T : ℕ | T ≤ T_bar ∧ MilpFeasible sys T N_m N_c} := by
    ext T
    exact and_congr_right fun _ ↦ safetyProblemFeasible_iff_milpFeasible sys hne
  rw [hset]

/-- **Existence and uniqueness of the optimal horizon**: whenever horizon $T = 0$ is feasible
(i.e., $D x_0 + d \in \mathcal{Z}$ for all $x_0 \in \mathcal{X}_0$), there exists a unique
$T^* \le \bar{T}$ satisfying `IsOptimalAlapHorizon sys T_bar N_m N_c T_star`. -/
theorem existsUnique_isOptimalAlapHorizon_of_zero_feasible
    (sys : PolyhedralSystem n_x n_u n_y n_z m_X m_W m_V m_U m_Z) (T_bar N_m N_c : ℕ)
    (h0 : SafetyProblemFeasible sys 0 N_m N_c) :
    ∃! T_star : ℕ, IsOptimalAlapHorizon sys T_bar N_m N_c T_star := by
  classical
  let S : Finset ℕ := (Finset.range (T_bar + 1)).filter
    (fun T ↦ SafetyAlapCandidateFeasible sys T_bar T N_m N_c)
  have hS0 : 0 ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), ?_⟩
    exact (safetyAlapCandidateFeasible_iff_safetyProblemFeasible sys (Nat.zero_le T_bar)).mpr h0
  refine ⟨S.max' ⟨0, hS0⟩, ?_, ?_⟩
  · refine ⟨(Finset.mem_filter.mp (Finset.max'_mem S ⟨0, hS0⟩)).2, fun T hT ↦ ?_⟩
    have hTle : T ≤ T_bar := hT.1
    have hmem : T ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hTle), hT⟩
    exact Finset.le_max' S T hmem
  · intro T' hT'
    have hmax_feas : SafetyAlapCandidateFeasible sys T_bar (S.max' ⟨0, hS0⟩) N_m N_c :=
      (Finset.mem_filter.mp (Finset.max'_mem S ⟨0, hS0⟩)).2
    have hle1 : S.max' ⟨0, hS0⟩ ≤ T' := hT'.2 hmax_feas
    have hle2 : T' ≤ S.max' ⟨0, hS0⟩ :=
      Finset.le_max' S T' (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hT'.1.1), hT'.1⟩)
    exact le_antisymm hle2 hle1

/-- **Threshold characterization certifying binary search**: when $\mathcal{W}$ and $\mathcal{V}$
are nonempty and `T_star` is the optimal horizon for ambient bound `T_bar`, a candidate horizon
$T \le \bar{T}$ is feasible if and only if $T \le T^*$. -/
theorem safetyAlapCandidateFeasible_iff_le_optimal
    (sys : PolyhedralSystem n_x n_u n_y n_z m_X m_W m_V m_U m_Z) {T_bar N_m N_c T_star : ℕ}
    (hW : sys.setW.Nonempty) (hV : sys.setV.Nonempty)
    (hopt : IsOptimalAlapHorizon sys T_bar N_m N_c T_star) :
    ∀ T ≤ T_bar, SafetyAlapCandidateFeasible sys T_bar T N_m N_c ↔ T ≤ T_star := by
  intro T hT
  constructor
  · intro hfeas
    exact hopt.2 hfeas
  · intro hle
    have hopt_feas : SafetyProblemFeasible sys T_star N_m N_c :=
      (safetyAlapCandidateFeasible_iff_safetyProblemFeasible sys hopt.1.1).mp hopt.1
    have hT_feas : SafetyProblemFeasible sys T N_m N_c :=
      safetyProblemFeasible_of_le sys hle hW hV hopt_feas
    exact (safetyAlapCandidateFeasible_iff_safetyProblemFeasible sys hT).mpr hT_feas

/-- Binary search returning `(T*, queries)` for the largest $T \in [\mathrm{lo}, \mathrm{hi}]$
satisfying a downward-closed predicate `P : ℕ → Prop`, tracking the exact number of oracle calls.
-/
def binarySearchMax (P : ℕ → Prop) [DecidablePred P] : ℕ → ℕ → ℕ × ℕ
  | lo, hi =>
    if hlt : lo < hi then
      let mid := (lo + hi + 1) / 2
      have h1 : hi - mid < hi - lo := by omega
      have h2 : (mid - 1) - lo < hi - lo := by omega
      if P mid then
        let res := binarySearchMax P mid hi
        (res.1, res.2 + 1)
      else
        let res := binarySearchMax P lo (mid - 1)
        (res.1, res.2 + 1)
    else (lo, 0)
termination_by lo hi => hi - lo

/-- Definitional unfolding equation for `binarySearchMax`. -/
lemma binarySearchMax_def (P : ℕ → Prop) [DecidablePred P] (lo hi : ℕ) :
    binarySearchMax P lo hi =
      if lo < hi then
        let mid := (lo + hi + 1) / 2
        if P mid then
          let res := binarySearchMax P mid hi
          (res.1, res.2 + 1)
        else
          let res := binarySearchMax P lo (mid - 1)
          (res.1, res.2 + 1)
      else (lo, 0) := by
  rw [binarySearchMax]
  split_ifs <;> rfl

/-- Base-case evaluation of `binarySearchMax` when `hi ≤ lo`. -/
@[simp, grind =]
lemma binarySearchMax_of_le (P : ℕ → Prop) [DecidablePred P] {lo hi : ℕ} (h : hi ≤ lo) :
    binarySearchMax P lo hi = (lo, 0) := by
  rw [binarySearchMax_def, ite_eq_right_iff]
  intro hlt
  omega

/-- **Exactness and logarithmic query bound for `binarySearchMax`**: for any downward-closed
predicate `P` on `ℕ` with `lo ≤ hi` and `P lo`, `binarySearchMax P lo hi` returns the unique
greatest $T^* \in [\mathrm{lo}, \mathrm{hi}]$ satisfying `P`, using at most
$\lceil \log_2(\mathrm{hi} - \mathrm{lo} + 1) \rceil$ evaluations of `P`. -/
theorem binarySearchMax_spec (P : ℕ → Prop) [DecidablePred P]
    (hmono : ∀ a b, a ≤ b → P b → P a) :
    ∀ (d lo hi : ℕ), hi - lo = d → lo ≤ hi → P lo →
      let res := binarySearchMax P lo hi
      lo ≤ res.1 ∧ res.1 ≤ hi ∧ P res.1 ∧ (∀ t, t ≤ hi → P t → t ≤ res.1) ∧
      res.2 ≤ Nat.clog 2 (d + 1) := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro lo hi hd hle hPlo
    by_cases hlt : lo < hi
    · let mid := (lo + hi + 1) / 2
      have hmid_gt : lo < mid := by omega
      have hmid_le : mid ≤ hi := by omega
      have hstep : 1 ≤ Nat.clog 2 (d + 1) := by
        by_contra hnot
        have hzero : Nat.clog 2 (d + 1) = 0 := by omega
        have hpow : d + 1 ≤ 2 ^ Nat.clog 2 (d + 1) := Nat.le_pow_clog (by norm_num) _
        rw [hzero, pow_zero] at hpow
        omega
      have hhalf_clog : ∀ m : ℕ, 2 * (m + 1) ≤ d + 2 →
          Nat.clog 2 (m + 1) + 1 ≤ Nat.clog 2 (d + 1) := by
        intro m hm
        have hpow : d + 1 ≤ 2 ^ Nat.clog 2 (d + 1) := Nat.le_pow_clog (by norm_num) _
        have hdiv : m + 1 ≤ 2 ^ (Nat.clog 2 (d + 1) - 1) := by
          have h2 : 2 * 2 ^ (Nat.clog 2 (d + 1) - 1) = 2 ^ Nat.clog 2 (d + 1) := by
            rw [← pow_succ', Nat.sub_add_cancel hstep]
          omega
        have hclog_le : Nat.clog 2 (m + 1) ≤ Nat.clog 2 (d + 1) - 1 :=
          Nat.clog_le_of_le_pow hdiv
        omega
      by_cases hPmid : P mid
      · have hsub_lt : hi - mid < d := by omega
        have hrec := ih (hi - mid) hsub_lt mid hi rfl hmid_le hPmid
        have hbd : (binarySearchMax P mid hi).2 + 1 ≤ Nat.clog 2 (d + 1) := by
          have h1 := hrec.2.2.2.2
          have h2 := hhalf_clog (hi - mid) (by omega)
          omega
        have hunfold : binarySearchMax P lo hi =
            ((binarySearchMax P mid hi).1, (binarySearchMax P mid hi).2 + 1) := by
          rw [binarySearchMax]
          simp only [hlt, ↓reduceDIte]
          change (if P mid then _ else _) = _
          simp only [hPmid, ↓reduceIte]
          rfl
        rw [hunfold]
        exact ⟨le_trans (le_of_lt hmid_gt) hrec.1, hrec.2.1, hrec.2.2.1,
          hrec.2.2.2.1, hbd⟩
      · have hsub_lt : (mid - 1) - lo < d := by omega
        have hlo_le : lo ≤ mid - 1 := by omega
        have hrec := ih ((mid - 1) - lo) hsub_lt lo (mid - 1) rfl hlo_le hPlo
        have hbd : (binarySearchMax P lo (mid - 1)).2 + 1 ≤ Nat.clog 2 (d + 1) := by
          have h1 := hrec.2.2.2.2
          have h2 := hhalf_clog ((mid - 1) - lo) (by omega)
          omega
        have hunfold : binarySearchMax P lo hi =
            ((binarySearchMax P lo (mid - 1)).1, (binarySearchMax P lo (mid - 1)).2 + 1) := by
          rw [binarySearchMax]
          simp only [hlt, ↓reduceDIte]
          change (if P mid then _ else _) = _
          simp only [hPmid, ↓reduceIte]
          rfl
        rw [hunfold]
        refine ⟨hrec.1, le_trans hrec.2.1 (by omega), hrec.2.2.1, fun t _ hPt ↦ ?_, hbd⟩
        have ht_le : t ≤ mid - 1 := by
          by_contra hnot
          have hge : mid ≤ t := by omega
          exact hPmid (hmono mid t hge hPt)
        exact hrec.2.2.2.1 t ht_le hPt
    · have heq : lo = hi := le_antisymm hle (not_lt.mp hlt)
      subst heq
      have hunfold : binarySearchMax P lo lo = (lo, 0) := by
        rw [binarySearchMax]
        simp only [hlt, ↓reduceDIte]
      rw [hunfold]
      exact ⟨le_rfl, le_rfl, hPlo, fun t ht _ ↦ ht, Nat.zero_le _⟩

/-- **Logarithmic binary-search exactness for safety-as-long-as-possible**: when $\mathcal{W},
\mathcal{V}$ are nonempty and horizon $0$ is feasible, running `binarySearchMax` on
`fun T ↦ SafetyProblemFeasible sys T N_m N_c` over `[0, T_bar]` returns the unique optimal
horizon `T*` (`IsOptimalAlapHorizon`) in at most $\lceil \log_2(\bar{T} + 1) \rceil$ feasibility
checks. -/
theorem binarySearchMax_safetyProblem_optimal
    (sys : PolyhedralSystem n_x n_u n_y n_z m_X m_W m_V m_U m_Z) (T_bar N_m N_c : ℕ)
    (hW : sys.setW.Nonempty) (hV : sys.setV.Nonempty)
    (h0 : SafetyProblemFeasible sys 0 N_m N_c)
    [DecidablePred fun T ↦ SafetyProblemFeasible sys T N_m N_c] :
    let res := binarySearchMax (fun T ↦ SafetyProblemFeasible sys T N_m N_c) 0 T_bar
    IsOptimalAlapHorizon sys T_bar N_m N_c res.1 ∧ res.2 ≤ Nat.clog 2 (T_bar + 1) := by
  have hspec := binarySearchMax_spec (fun T ↦ SafetyProblemFeasible sys T N_m N_c)
    (fun a b hab hb ↦ safetyProblemFeasible_of_le sys hab hW hV hb)
    T_bar 0 T_bar (Nat.sub_zero T_bar) (Nat.zero_le T_bar) h0
  refine ⟨(isOptimalAlapHorizon_iff_isGreatest_safetyProblem sys T_bar N_m N_c _).mpr ?_,
    hspec.2.2.2.2⟩
  exact ⟨⟨hspec.2.1, hspec.2.2.1⟩, fun T hT ↦ hspec.2.2.2.1 T hT.1 hT.2⟩

/-- **Logarithmic binary-search exactness via MILP feasibility queries**: when $\mathcal{X}_0,
\mathcal{W}, \mathcal{V}$ are nonempty and horizon $0$ is feasible, running `binarySearchMax` on
`fun T ↦ MilpFeasible sys T N_m N_c` over `[0, T_bar]` returns the unique optimal horizon `T*`
(`IsOptimalAlapHorizon`) in at most $\lceil \log_2(\bar{T} + 1) \rceil$ MILP solves. -/
theorem binarySearchMax_milp_optimal
    (sys : PolyhedralSystem n_x n_u n_y n_z m_X m_W m_V m_U m_Z) (T_bar N_m N_c : ℕ)
    (hne : sys.UncertaintyNonempty) (h0 : MilpFeasible sys 0 N_m N_c)
    [DecidablePred fun T ↦ MilpFeasible sys T N_m N_c] :
    let res := binarySearchMax (fun T ↦ MilpFeasible sys T N_m N_c) 0 T_bar
    IsOptimalAlapHorizon sys T_bar N_m N_c res.1 ∧ res.2 ≤ Nat.clog 2 (T_bar + 1) := by
  have hmono : ∀ a b, a ≤ b → MilpFeasible sys b N_m N_c → MilpFeasible sys a N_m N_c := by
    intro a b hab hb
    exact (safetyProblemFeasible_iff_milpFeasible sys hne).mp
      (safetyProblemFeasible_of_le sys hab hne.2.1 hne.2.2
        ((safetyProblemFeasible_iff_milpFeasible sys hne).mpr hb))
  have hspec := binarySearchMax_spec (fun T ↦ MilpFeasible sys T N_m N_c) hmono
    T_bar 0 T_bar (Nat.sub_zero T_bar) (Nat.zero_le T_bar) h0
  refine ⟨(isOptimalAlapHorizon_iff_isGreatest_milp sys T_bar N_m N_c _ hne).mpr ?_,
    hspec.2.2.2.2⟩
  exact ⟨⟨hspec.2.1, hspec.2.2.1⟩, fun T hT ↦ hspec.2.2.2.1 T hT.1 hT.2⟩

end AlapOptimization

end Papers.arxiv_2109_10666
