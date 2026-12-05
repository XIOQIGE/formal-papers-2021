module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin-long Luo, Jia-hui Lv, Hang Xiao,
   "Explicit continuation methods with L-BFGS updating formulas for linearly constrained
   optimization problems", arXiv:2101.07055, https://arxiv.org/abs/2101.07055. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_07055.StepBounds

/-!
# Global Convergence and Finite-Tolerance Termination of the Eptctr Method

Formalizes the global convergence (`liminf ‖P ∇f(x_k)‖ = 0`), extraction of a strictly increasing
convergent subsequence, and finite-step `ℓ^∞` KKT and feasibility stopping guarantee from
Sections 3 and 4 of Xin-long Luo, Jia-hui Lv, and Hang Xiao, *"Explicit continuation methods with
L-BFGS updating formulas for linearly constrained optimization problems"* (`arXiv:2101.07055v1`).

## Main declarations

- `eptctr_frequently_norm_projGrad_lt_of_isAdmissible`
- `eptctr_isCoboundedUnder_projGrad`
- `eptctr_liminf_projGrad_eq_zero_of_isAdmissible`
- `eptctr_liminf_projGrad_eq_zero_feasible_of_isAdmissible`
- `eptctr_liminf_projGrad_eq_zero`
- `eptctr_liminf_projGrad_eq_zero_feasible`
- `eptctr_exists_subseq_tendsto_projGrad_zero`
- `eptctr_exists_step_linf_tol`

## Source correspondence

- Section 3 (Theorem 1, Eq. (51)):
  `eptctr_frequently_norm_projGrad_lt_of_isAdmissible`,
  `eptctr_liminf_projGrad_eq_zero_of_isAdmissible`,
  `eptctr_liminf_projGrad_eq_zero_feasible_of_isAdmissible`,
  `eptctr_liminf_projGrad_eq_zero`,
  `eptctr_liminf_projGrad_eq_zero_feasible`,
  `eptctr_exists_subseq_tendsto_projGrad_zero`.
- Section 4 (Eqs. (54)--(55)): `eptctr_exists_step_linf_tol`.
-/

@[expose] public section

open Filter Matrix Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2101_07055

/-! ### Section 3 & Section 4: Global Convergence and Finite-Tolerance Stopping -/

section GlobalConvergenceAndTermination
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

private lemma eptctrIter_eq_of_projGrad_eq_zero {f : EuclideanSpace ℝ n → ℝ} {A : Matrix m n ℝ}
    {b : EuclideanSpace ℝ m} {p : EptctrParams} {x₀ : EuclideanSpace ℝ n} {k₀ : ℕ}
    (hpg₀ : (projMatrix A).toEuclideanLin (gradient f (eptctrSeq f A b p x₀ k₀)) = 0) :
    ∀ j : ℕ, eptctrIter f A b p x₀ (k₀ + j) = eptctrIter f A b p x₀ k₀ := fun j ↦ by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← Nat.add_assoc, eptctrIter_succ, ih]; exact eptctrStep_of_projGrad_eq_zero p hpg₀

private lemma div_four_one_add_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a / (4 * (1 + a)) ≤ b / (4 * (1 + b)) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith

/-- Cofinal smallness of the projected gradient norm along `eptctrSeq`: under full row rank,
`p.IsAdmissible`, `ContDiff ℝ 1 f`, Lipschitz gradient on `S_f`, and `BddBelow (f '' S_f)`, for
every `ε > 0` there are infinitely many indices `k` with
`‖(projMatrix A).toEuclideanLin (gradient f (eptctrSeq f A b p x₀ k))‖ < ε`. -/
theorem eptctr_frequently_norm_projGrad_lt_of_isAdmissible
    {f : EuclideanSpace ℝ n → ℝ} {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    {p : EptctrParams} {x₀ : EuclideanSpace ℝ n} {Lc : ℝ}
    (hA : A.rank = Fintype.card m) (hp : p.IsAdmissible) (hf : ContDiff ℝ 1 f)
    (hLip : ∀ x ∈ constrainedLevelSet f A b (feasibleInit A b x₀),
      ∀ y ∈ constrainedLevelSet f A b (feasibleInit A b x₀),
        ‖gradient f x - gradient f y‖ ≤ Lc * ‖x - y‖)
    (hbdd : BddBelow (f '' constrainedLevelSet f A b (feasibleInit A b x₀)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ k in Filter.atTop,
      ‖(projMatrix A).toEuclideanLin (gradient f (eptctrSeq f A b p x₀ k))‖ < ε := by
  rw [Filter.frequently_atTop]
  by_cases hex_zero :
      ∃ k₀ : ℕ, (projMatrix A).toEuclideanLin (gradient f (eptctrSeq f A b p x₀ k₀)) = 0
  · obtain ⟨k₀, hk₀⟩ := hex_zero; intro K; refine ⟨max K k₀, le_max_left K k₀, ?_⟩
    have hstay := eptctrIter_eq_of_projGrad_eq_zero hk₀ (max K k₀ - k₀)
    rw [Nat.add_sub_of_le (le_max_right K k₀)] at hstay
    rw [eptctrSeq_def, hstay, ← eptctrSeq_def, hk₀, norm_zero]; exact hε
  · push Not at hex_zero; intro K; by_contra! hall_ge
    obtain ⟨δ, hδ_pos, hdt_lb⟩ := exists_eptctr_dt_lower_bound_of_isAdmissible hA hp hf hLip
    set dtMin := p.γ₂ * δ; have hdtMin_pos : 0 < dtMin := mul_pos hp.γ₂_pos hδ_pos
    have hex_accept : ∀ M : ℕ, ∃ k ≥ M, eptctrSeq f A b p x₀ (k + 1) ≠ eptctrSeq f A b p x₀ k := by
      intro M; by_contra! hall_rej
      have hpow : ∀ j : ℕ,
          (eptctrIter f A b p x₀ (M + j)).dt = p.γ₂ ^ j * (eptctrIter f A b p x₀ M).dt := by
        intro j; induction j with
        | zero => simp
        | succ j ih =>
          set stj := eptctrIter f A b p x₀ (M + j); have hpg_ne := hex_zero (M + j)
          set pgj := (projMatrix A).toEuclideanLin (gradient f stj.x)
          set sTrial := (stj.dt / (1 + stj.dt)) • lbfgsDirection p.θ stj.s stj.y pgj
          have hρ_le : eptctrRatio (f stj.x) (f (stj.x + sTrial)) stj.dt
              (gradient f stj.x) sTrial ≤ p.ηa := by
            by_contra hnot
            have hstay := hall_rej (M + j) (Nat.le_add_right M j)
            rw [eptctrSeq_succ, eptctrStep_of_accept hpg_ne hnot, eptctrSeq_def] at hstay
            have hred := modelReduction_eptctrIter_ge f hA b hp x₀ (M + j)
            change (stj.dt / (4 * (1 + stj.dt))) * ‖pgj‖ ^ 2 ≤
              eptctrLinearModel stj.dt (gradient f stj.x) 0 -
                eptctrLinearModel stj.dt (gradient f stj.x) sTrial at hred
            have hs_zero : sTrial = 0 := add_eq_left.mp hstay; rw [hs_zero, sub_self] at hred
            have hpos : 0 < (stj.dt / (4 * (1 + stj.dt))) * ‖pgj‖ ^ 2 :=
              mul_pos (div_pos (eptctrIter_dt_pos f A b hp x₀ (M + j))
                (by linarith [eptctrIter_dt_pos f A b hp x₀ (M + j)] :
                  (0 : ℝ) < 4 * (1 + stj.dt)))
                (sq_pos_of_pos (norm_pos_iff.mpr hpg_ne))
            linarith
          rw [← Nat.add_assoc, eptctrIter_succ, eptctrStep_of_reject hpg_ne hρ_le,
            eptctrNextDt_of_le_eta hp hρ_le, ih, pow_succ']; ring
      have htend : Filter.Tendsto
          (fun j : ℕ ↦ p.γ₂ ^ j * (eptctrIter f A b p x₀ M).dt) Filter.atTop (𝓝 0) := by
        simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hp.γ₂_pos.le
          hp.γ₂_lt_one).mul_const (eptctrIter f A b p x₀ M).dt
      obtain ⟨j, hj⟩ := (htend.eventually (gt_mem_nhds hdtMin_pos)).exists
      have hge := hdt_lb (M + j); rw [hpow j] at hge; linarith [Set.mem_Iio.mp hj]
    set c := p.ηa * (dtMin / (4 * (1 + dtMin))) * ε ^ 2
    have hc_pos : 0 < c := mul_pos (mul_pos hp.ηa_pos
      (div_pos hdtMin_pos (by linarith : (0 : ℝ) < 4 * (1 + dtMin)))) (sq_pos_of_pos hε)
    have hdrop : ∀ k ≥ K, eptctrSeq f A b p x₀ (k + 1) ≠ eptctrSeq f A b p x₀ k →
        c ≤ f (eptctrSeq f A b p x₀ k) - f (eptctrSeq f A b p x₀ (k + 1)) := by
      intro k hk hne_x; set stk := eptctrIter f A b p x₀ k; have hpg_ne := hex_zero k
      set pgk := (projMatrix A).toEuclideanLin (gradient f stk.x)
      set sTrial := (stk.dt / (1 + stk.dt)) • lbfgsDirection p.θ stk.s stk.y pgk
      have hnot : ¬ eptctrRatio (f stk.x) (f (stk.x + sTrial)) stk.dt
          (gradient f stk.x) sTrial ≤ p.ηa := fun hle ↦ by
        rw [eptctrSeq_succ, eptctrStep_of_reject hpg_ne hle, eptctrSeq_def] at hne_x
        exact hne_x rfl
      rw [eptctrSeq_succ, eptctrStep_of_accept hpg_ne hnot, eptctrSeq_def]
      have hρ_gt := not_le.mp hnot; have hdt_k := eptctrIter_dt_pos f A b hp x₀ k
      have hred := modelReduction_eptctrIter_ge f hA b hp x₀ k
      change (stk.dt / (4 * (1 + stk.dt))) * ‖pgk‖ ^ 2 ≤
        eptctrLinearModel stk.dt (gradient f stk.x) 0 -
          eptctrLinearModel stk.dt (gradient f stk.x) sTrial at hred
      have hred_ge : (dtMin / (4 * (1 + dtMin))) * ε ^ 2 ≤
          eptctrLinearModel stk.dt (gradient f stk.x) 0 -
            eptctrLinearModel stk.dt (gradient f stk.x) sTrial :=
        (mul_le_mul (div_four_one_add_mono hdtMin_pos.le (hdt_lb k))
          (pow_le_pow_left₀ hε.le (hall_ge k hk) 2) (sq_nonneg ε)
          (div_nonneg hdt_k.le (by linarith))).trans hred
      have hred_pos : 0 < eptctrLinearModel stk.dt (gradient f stk.x) 0 -
          eptctrLinearModel stk.dt (gradient f stk.x) sTrial :=
        (mul_pos (div_pos hdtMin_pos (by linarith : (0 : ℝ) < 4 * (1 + dtMin)))
          (sq_pos_of_pos hε)).trans_le hred_ge
      rw [eptctrRatio_def, lt_div_iff₀ hred_pos] at hρ_gt
      have hdm := mul_le_mul_of_nonneg_left hred_ge hp.ηa_pos.le
      nlinarith [show c = p.ηa * ((dtMin / (4 * (1 + dtMin))) * ε ^ 2) by simp only [c]; ring]
    have haccum : ∀ N : ℕ, ∃ M ≥ K,
        (N : ℝ) * c ≤ f (eptctrSeq f A b p x₀ 0) - f (eptctrSeq f A b p x₀ M) := by
      intro N; induction N with
      | zero =>
        refine ⟨K, le_rfl, ?_⟩; rw [Nat.cast_zero, zero_mul, sub_nonneg]
        exact eptctrSeq_obj_antitone f hA b hp x₀ (Nat.zero_le K)
      | succ N ih =>
        obtain ⟨M, hMK, hMc⟩ := ih; obtain ⟨k, hkM, hne_k⟩ := hex_accept M
        refine ⟨k + 1, hMK.trans (hkM.trans (Nat.le_succ k)), ?_⟩
        have hfkM := eptctrSeq_obj_antitone f hA b hp x₀ hkM
        have hdropk := hdrop k (hMK.trans hkM) hne_k; push_cast; linarith
    obtain ⟨B, hB⟩ := hbdd; obtain ⟨N, hN⟩ := exists_nat_gt ((f (eptctrSeq f A b p x₀ 0) - B) / c)
    obtain ⟨M, _, hMc⟩ := haccum N
    have hBM := hB ⟨eptctrSeq f A b p x₀ M, eptctrSeq_mem_constrainedLevelSet f hA b hp x₀ M, rfl⟩
    linarith [(div_lt_iff₀ hc_pos).mp hN]

/-- Non-vacuous coboundedness of the projected gradient norm sequence for `Filter.liminf`. -/
theorem eptctr_isCoboundedUnder_projGrad {f : EuclideanSpace ℝ n → ℝ} {A : Matrix m n ℝ}
    {b : EuclideanSpace ℝ m} {p : EptctrParams} {x₀ : EuclideanSpace ℝ n} {Lc : ℝ}
    (hA : A.rank = Fintype.card m) (hp : p.IsAdmissible) (hf : ContDiff ℝ 1 f)
    (hLip : ∀ x ∈ constrainedLevelSet f A b (feasibleInit A b x₀),
      ∀ y ∈ constrainedLevelSet f A b (feasibleInit A b x₀),
        ‖gradient f x - gradient f y‖ ≤ Lc * ‖x - y‖)
    (hbdd : BddBelow (f '' constrainedLevelSet f A b (feasibleInit A b x₀))) :
    Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop
      (fun k ↦ ‖(projMatrix A).toEuclideanLin (gradient f (eptctrSeq f A b p x₀ k))‖) := by
  refine ⟨0, fun a ha ↦ ?_⟩; rw [Filter.eventually_map] at ha; by_contra! ha_pos
  exact (eptctr_frequently_norm_projGrad_lt_of_isAdmissible hA hp hf hLip hbdd ha_pos)
    (ha.mono fun k hk ↦ not_lt.mpr hk)

/-- Global convergence (`liminf ‖P ∇f(x_k)‖ = 0`) for general admissible parameters and arbitrary
initial point `x₀`. -/
theorem eptctr_liminf_projGrad_eq_zero_of_isAdmissible {f : EuclideanSpace ℝ n → ℝ}
    {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m} {p : EptctrParams} {x₀ : EuclideanSpace ℝ n}
    {Lc : ℝ} (hA : A.rank = Fintype.card m) (hp : p.IsAdmissible) (hf : ContDiff ℝ 1 f)
    (hLip : ∀ x ∈ constrainedLevelSet f A b (feasibleInit A b x₀),
      ∀ y ∈ constrainedLevelSet f A b (feasibleInit A b x₀),
        ‖gradient f x - gradient f y‖ ≤ Lc * ‖x - y‖)
    (hbdd : BddBelow (f '' constrainedLevelSet f A b (feasibleInit A b x₀))) :
    Filter.liminf
      (fun k ↦ ‖(projMatrix A).toEuclideanLin (gradient f (eptctrSeq f A b p x₀ k))‖)
      Filter.atTop = 0 := by
  have hbdd_u : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
      (fun k ↦ ‖(projMatrix A).toEuclideanLin (gradient f (eptctrSeq f A b p x₀ k))‖) :=
    ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)⟩
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    (Filter.le_liminf_of_le (eptctr_isCoboundedUnder_projGrad hA hp hf hLip hbdd)
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _))
  rw [zero_add]; exact Filter.liminf_le_of_frequently_le
    ((eptctr_frequently_norm_projGrad_lt_of_isAdmissible hA hp hf hLip hbdd hε).mono
      fun _ hk ↦ hk.le) hbdd_u

/-- Global convergence (`liminf ‖P ∇f(x_k)‖ = 0`) for general admissible parameters and a feasible
initial point `x₀ ∈ linearFeasibleSet A b`. -/
theorem eptctr_liminf_projGrad_eq_zero_feasible_of_isAdmissible {f : EuclideanSpace ℝ n → ℝ}
    {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m} {p : EptctrParams} {x₀ : EuclideanSpace ℝ n}
    {Lc : ℝ} (hA : A.rank = Fintype.card m) (hp : p.IsAdmissible)
    (hx₀ : x₀ ∈ linearFeasibleSet A b) (hf : ContDiff ℝ 1 f)
    (hLip : ∀ x ∈ constrainedLevelSet f A b x₀, ∀ y ∈ constrainedLevelSet f A b x₀,
      ‖gradient f x - gradient f y‖ ≤ Lc * ‖x - y‖)
    (hbdd : BddBelow (f '' constrainedLevelSet f A b x₀)) :
    Filter.liminf
      (fun k ↦ ‖(projMatrix A).toEuclideanLin (gradient f (eptctrSeq f A b p x₀ k))‖)
      Filter.atTop = 0 :=
  eptctr_liminf_projGrad_eq_zero_of_isAdmissible hA hp hf
    ((feasibleInit_eq_self_iff hA b x₀).mpr hx₀ |>.symm ▸ hLip)
    ((feasibleInit_eq_self_iff hA b x₀).mpr hx₀ |>.symm ▸ hbdd)

/-- Global convergence (`liminf ‖P ∇f(x_k)‖ = 0`) for `EptctrParams.default` and arbitrary initial
point `x₀`. -/
theorem eptctr_liminf_projGrad_eq_zero {f : EuclideanSpace ℝ n → ℝ} {A : Matrix m n ℝ}
    {b : EuclideanSpace ℝ m} {x₀ : EuclideanSpace ℝ n} {Lc : ℝ} (hA : A.rank = Fintype.card m)
    (hf : ContDiff ℝ 1 f) (hLip : ∀ x ∈ constrainedLevelSet f A b (feasibleInit A b x₀),
      ∀ y ∈ constrainedLevelSet f A b (feasibleInit A b x₀),
        ‖gradient f x - gradient f y‖ ≤ Lc * ‖x - y‖)
    (hbdd : BddBelow (f '' constrainedLevelSet f A b (feasibleInit A b x₀))) :
    Filter.liminf (fun k ↦ ‖(projMatrix A).toEuclideanLin
      (gradient f (eptctrSeq f A b EptctrParams.default x₀ k))‖) Filter.atTop = 0 :=
  eptctr_liminf_projGrad_eq_zero_of_isAdmissible hA EptctrParams.isAdmissible_default hf hLip hbdd

/-- Global convergence (`liminf ‖P ∇f(x_k)‖ = 0`) for `EptctrParams.default` and a feasible initial
point `x₀ ∈ linearFeasibleSet A b`. -/
theorem eptctr_liminf_projGrad_eq_zero_feasible {f : EuclideanSpace ℝ n → ℝ} {A : Matrix m n ℝ}
    {b : EuclideanSpace ℝ m} {x₀ : EuclideanSpace ℝ n} {Lc : ℝ} (hA : A.rank = Fintype.card m)
    (hx₀ : x₀ ∈ linearFeasibleSet A b) (hf : ContDiff ℝ 1 f)
    (hLip : ∀ x ∈ constrainedLevelSet f A b x₀, ∀ y ∈ constrainedLevelSet f A b x₀,
      ‖gradient f x - gradient f y‖ ≤ Lc * ‖x - y‖)
    (hbdd : BddBelow (f '' constrainedLevelSet f A b x₀)) :
    Filter.liminf (fun k ↦ ‖(projMatrix A).toEuclideanLin
      (gradient f (eptctrSeq f A b EptctrParams.default x₀ k))‖) Filter.atTop = 0 :=
  eptctr_liminf_projGrad_eq_zero_feasible_of_isAdmissible hA EptctrParams.isAdmissible_default
    hx₀ hf hLip hbdd

/-- Extraction of a strictly increasing subsequence along which the projected gradient norm tends
to zero (`Tendsto (fun i ↦ ‖P ∇f(x_{φ i})‖) atTop (𝓝 0)`). -/
theorem eptctr_exists_subseq_tendsto_projGrad_zero {f : EuclideanSpace ℝ n → ℝ} {A : Matrix m n ℝ}
    {b : EuclideanSpace ℝ m} {p : EptctrParams} {x₀ : EuclideanSpace ℝ n} {Lc : ℝ}
    (hA : A.rank = Fintype.card m) (hp : p.IsAdmissible) (hf : ContDiff ℝ 1 f)
    (hLip : ∀ x ∈ constrainedLevelSet f A b (feasibleInit A b x₀),
      ∀ y ∈ constrainedLevelSet f A b (feasibleInit A b x₀),
        ‖gradient f x - gradient f y‖ ≤ Lc * ‖x - y‖)
    (hbdd : BddBelow (f '' constrainedLevelSet f A b (feasibleInit A b x₀))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Filter.Tendsto
      (fun i ↦ ‖(projMatrix A).toEuclideanLin (gradient f (eptctrSeq f A b p x₀ (φ i)))‖)
      Filter.atTop (𝓝 0) := by
  set u : ℕ → ℝ := fun k ↦ ‖(projMatrix A).toEuclideanLin (gradient f (eptctrSeq f A b p x₀ k))‖
  have hex : ∀ (M i : ℕ), ∃ k : ℕ, M < k ∧ u k < 1 / ((i : ℝ) + 1) := fun M i ↦ by
    obtain ⟨k, hk, hlt⟩ := Filter.frequently_atTop.mp
      (eptctr_frequently_norm_projGrad_lt_of_isAdmissible hA hp hf hLip hbdd
        (by positivity : (0 : ℝ) < 1 / ((i : ℝ) + 1))) (M + 1)
    exact ⟨k, Nat.lt_of_succ_le hk, hlt⟩
  let φ : ℕ → ℕ := fun i ↦ Nat.rec (hex 0 0).choose (fun j prev ↦ (hex prev (j + 1)).choose) i
  exact ⟨φ, strictMono_nat_of_lt_succ fun i ↦ (hex (φ i) (i + 1)).choose_spec.1,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun _ ↦ norm_nonneg _) fun i ↦ by
        cases i with
        | zero => exact (hex 0 0).choose_spec.2.le
        | succ j => exact (hex (φ j) (j + 1)).choose_spec.2.le⟩

/-- Finite-tolerance `ℓ^∞` KKT and feasibility stopping guarantee for `EptctrParams.default`. -/
theorem eptctr_exists_step_linf_tol {f : EuclideanSpace ℝ n → ℝ} {A : Matrix m n ℝ}
    {b : EuclideanSpace ℝ m} {x₀ : EuclideanSpace ℝ n} {Lc : ℝ} (hA : A.rank = Fintype.card m)
    (hf : ContDiff ℝ 1 f) (hLip : ∀ x ∈ constrainedLevelSet f A b (feasibleInit A b x₀),
      ∀ y ∈ constrainedLevelSet f A b (feasibleInit A b x₀),
        ‖gradient f x - gradient f y‖ ≤ Lc * ‖x - y‖)
    (hbdd : BddBelow (f '' constrainedLevelSet f A b (feasibleInit A b x₀))) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ,
      let xk := eptctrSeq f A b EptctrParams.default x₀ k
      let lamk := kktMultiplier f A xk
      ‖(projMatrix A).toEuclideanLin (gradient f xk)‖ ≤ ε ∧
        ‖(gradient (fun z ↦ linearLagrangianFn f A b z lamk) xk).ofLp‖ ≤ ε ∧
        ‖(A.toEuclideanLin xk - b).ofLp‖ = 0 ∧ ‖(A.toEuclideanLin xk - b).ofLp‖ ≤ ε := by
  obtain ⟨k, _, hk_lt⟩ := Filter.frequently_atTop.mp
    (eptctr_frequently_norm_projGrad_lt_of_isAdmissible hA EptctrParams.isAdmissible_default
      hf hLip hbdd hε) 1
  refine ⟨k, ?_⟩; dsimp only
  set xk := eptctrSeq f A b EptctrParams.default x₀ k; set lamk := kktMultiplier f A xk
  have hlag : gradient (fun z ↦ linearLagrangianFn f A b z lamk) xk =
      (projMatrix A).toEuclideanLin (gradient f xk) := by
    rw [gradient_linearLagrangianFn A b lamk ((hf.differentiable one_ne_zero) xk),
      grad_add_transpose_kktMultiplier]
  have hfeas : A.toEuclideanLin xk - b = 0 := sub_eq_zero.mpr (mem_linearFeasibleSet_iff.mp
    (eptctrSeq_mem_linearFeasibleSet f hA b EptctrParams.default x₀ k))
  have hres0 : ‖(A.toEuclideanLin xk - b).ofLp‖ = 0 := by rw [hfeas]; simp
  exact ⟨hk_lt.le, hlag ▸ ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦
    PiLp.norm_apply_le _ i).trans hk_lt.le, hres0, hres0 ▸ hε.le⟩

end GlobalConvergenceAndTermination

end Papers.arxiv_2101_07055
