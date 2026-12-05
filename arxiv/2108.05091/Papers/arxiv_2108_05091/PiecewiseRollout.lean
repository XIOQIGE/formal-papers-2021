module

public import Papers.arxiv_2108_05091.ActiveFaultDiagnosis

/-!
# Piecewise-Constant Active Fault Diagnosis Inputs and Multi-Stage ODE Rollout

Offline piecewise-constant input schedules `piecewiseAFDInput`, evaluation and measurability
properties, admissible-input invariance, two-stage concatenation `IsModelSolution.concat`, and
arbitrary finite multi-stage ODE rollout concatenation `IsModelSolution.piecewise_rollout_fin`,
formalizing Section III.B (`Offline AFD Procedure III.6`) of Ioannis Tzortzis and Marios M.
Polycarpou, *Active Fault Diagnosis for a Class of Nonlinear Uncertain Systems: A Distributionally
Robust Approach* (`arXiv:2108.05091v1`).

## Main declarations (`Papers.arxiv_2108_05091.*`)

- `piecewiseAFDInput`, `piecewiseAFDInput_zero`, `piecewiseAFDInput_succ`,
  `piecewiseAFDInput_of_lt_first`, `piecewiseAFDInput_of_mem_Ico_zero`,
  `piecewiseAFDInput_of_mem_Ico`, `piecewiseAFDInput_of_last_le`,
  `piecewiseAFDInput_of_mem_Ico_last`, `piecewiseAFDInput_at_tMeas`,
  `measurable_piecewiseAFDInput`, `piecewiseAFDInput_mem`:
  piecewise-constant control input signal across $m$ measurement instants and its exact stage
  evaluations, Borel measurability, and admissible-input preservation.
- `IsModelSolution.piecewise_rollout`, `IsModelSolution.concat`,
  `IsModelSolution.piecewise_rollout_fin`:
  two-stage and arbitrary finite multi-stage ODE trajectory concatenation across measurement
  instants $0 = b_0 < b_1 < \dots < b_{m + 1} = T$ on $[0, T]$.

## Source correspondence

In `Robust_AFD_onecolumn.tex` (`arXiv:2108.05091v1`):
- Section III.B, Offline AFD Procedure III.6 ``, and piecewise input display
  (lines 361–375): `piecewiseAFDInput`, `piecewiseAFDInput_of_lt_first`,
  `piecewiseAFDInput_at_tMeas`, `piecewiseAFDInput_of_last_le`, `piecewiseAFDInput_of_mem_Ico`,
  `measurable_piecewiseAFDInput`, `piecewiseAFDInput_mem`, `IsModelSolution.piecewise_rollout`,
  `IsModelSolution.concat`, `IsModelSolution.piecewise_rollout_fin`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set Filter
open scoped Topology

namespace Papers.arxiv_2108_05091

/-! ### Section III.B: Piecewise-constant AFD input schedule and ODE rollout concatenation -/

section PiecewiseAFDInput

/-- Piecewise-constant control input signal across $m$ measurement instants `tMeas : Fin m → ℝ`
taking stage values `uBar : Fin (m + 1) → α`: equals `uBar 0` for $t < t_{m_1}$, `uBar k` on
$[t_{m_k}, t_{m_{k + 1}})$, and `uBar m` for $t_{m_m} \le t$ (constant `uBar 0` when $m = 0$). -/
noncomputable def piecewiseAFDInput {α : Type*} :
    {m : ℕ} → (Fin m → ℝ) → (Fin (m + 1) → α) → ℝ → α
  | 0, _, uBar, _ => uBar 0
  | _ + 1, tMeas, uBar, t =>
      if t < tMeas 0 then uBar 0
      else piecewiseAFDInput (fun i ↦ tMeas i.succ) (fun i ↦ uBar i.succ) t

@[simp, grind =]
theorem piecewiseAFDInput_zero {α : Type*} (tMeas : Fin 0 → ℝ) (uBar : Fin 1 → α) (t : ℝ) :
    piecewiseAFDInput tMeas uBar t = uBar 0 := by rfl

/-- Recursive step equation for `piecewiseAFDInput` at $m + 1$ measurement instants. -/
theorem piecewiseAFDInput_succ {α : Type*} {m : ℕ} (tMeas : Fin (m + 1) → ℝ)
    (uBar : Fin (m + 2) → α) (t : ℝ) :
    piecewiseAFDInput tMeas uBar t =
      if t < tMeas 0 then uBar 0
      else piecewiseAFDInput (fun i ↦ tMeas i.succ) (fun i ↦ uBar i.succ) t := by rfl

/-- Before the first measurement instant ($t < t_{m_1}$), `piecewiseAFDInput` evaluates to
`uBar 0`. -/
@[simp]
theorem piecewiseAFDInput_of_lt_first {α : Type*} {m : ℕ} (tMeas : Fin (m + 1) → ℝ)
    (uBar : Fin (m + 2) → α) {t : ℝ} (ht : t < tMeas 0) :
    piecewiseAFDInput tMeas uBar t = uBar 0 := by
  rw [piecewiseAFDInput_succ, ite_eq_left ht]

/-- On $[0, t_{m_1})$, `piecewiseAFDInput` evaluates to the initial stage input `uBar 0`. -/
theorem piecewiseAFDInput_of_mem_Ico_zero {α : Type*} {m : ℕ} (tMeas : Fin (m + 1) → ℝ)
    (uBar : Fin (m + 2) → α) {t : ℝ} (ht : t ∈ Set.Ico 0 (tMeas 0)) :
    piecewiseAFDInput tMeas uBar t = uBar 0 :=
  piecewiseAFDInput_of_lt_first tMeas uBar ht.2

/-- On each inter-measurement half-open interval $[t_{m_k}, t_{m_{k + 1}})$ under strictly
increasing measurement times `StrictMono tMeas`, `piecewiseAFDInput` evaluates to stage control
`uBar k.succ.castSucc`. -/
theorem piecewiseAFDInput_of_mem_Ico {α : Type*} {m : ℕ} {tMeas : Fin (m + 1) → ℝ}
    (hmono : StrictMono tMeas) (uBar : Fin (m + 2) → α) (k : Fin m) {t : ℝ}
    (ht : t ∈ Set.Ico (tMeas k.castSucc) (tMeas k.succ)) :
    piecewiseAFDInput tMeas uBar t = uBar k.succ.castSucc := by
  induction m with
  | zero => exact k.elim0
  | succ m ih =>
    have h0_le : tMeas 0 ≤ t := (hmono.monotone (Fin.zero_le k.castSucc)).trans ht.1
    rw [piecewiseAFDInput_succ, ite_eq_right (not_lt.mpr h0_le)]
    revert ht
    refine Fin.cases ?_ (fun k' ↦ ?_) k <;> intro ht
    · exact piecewiseAFDInput_of_lt_first _ _ ht.2
    · exact ih (fun i j hij ↦ hmono (Fin.succ_lt_succ_iff.mpr hij)) (fun i ↦ uBar i.succ) k' ht

/-- Beyond the final measurement instant ($t_{m_m} \le t$) under `StrictMono tMeas`,
`piecewiseAFDInput` evaluates to the terminal stage control `uBar (Fin.last (m + 1))`. -/
@[simp]
theorem piecewiseAFDInput_of_last_le {α : Type*} {m : ℕ} {tMeas : Fin (m + 1) → ℝ}
    (hmono : StrictMono tMeas) (uBar : Fin (m + 2) → α) {t : ℝ}
    (ht : tMeas (Fin.last m) ≤ t) :
    piecewiseAFDInput tMeas uBar t = uBar (Fin.last (m + 1)) := by
  induction m with
  | zero =>
    have ht0 : tMeas 0 ≤ t := ht
    rw [piecewiseAFDInput_succ, ite_eq_right (not_lt.mpr ht0), piecewiseAFDInput_zero]; rfl
  | succ m ih =>
    have h0_le : tMeas 0 ≤ t := (hmono.monotone (Fin.zero_le (Fin.last (m + 1)))).trans ht
    rw [piecewiseAFDInput_succ, ite_eq_right (not_lt.mpr h0_le)]
    exact ih (fun i j hij ↦ hmono (Fin.succ_lt_succ_iff.mpr hij)) (fun i ↦ uBar i.succ) ht

/-- On the terminal horizon interval $[t_{m_m}, T)$ under `StrictMono tMeas`, `piecewiseAFDInput`
evaluates to `uBar (Fin.last (m + 1))`. -/
theorem piecewiseAFDInput_of_mem_Ico_last {α : Type*} {m : ℕ} {tMeas : Fin (m + 1) → ℝ}
    (hmono : StrictMono tMeas) (uBar : Fin (m + 2) → α) {T t : ℝ}
    (ht : t ∈ Set.Ico (tMeas (Fin.last m)) T) :
    piecewiseAFDInput tMeas uBar t = uBar (Fin.last (m + 1)) :=
  piecewiseAFDInput_of_last_le hmono uBar ht.1

/-- Exact evaluation of `piecewiseAFDInput` at any measurement instant `tMeas k` under
`StrictMono tMeas`. -/
@[simp]
theorem piecewiseAFDInput_at_tMeas {α : Type*} {m : ℕ} {tMeas : Fin (m + 1) → ℝ}
    (hmono : StrictMono tMeas) (uBar : Fin (m + 2) → α) (k : Fin (m + 1)) :
    piecewiseAFDInput tMeas uBar (tMeas k) = uBar k.succ := by
  refine Fin.lastCases ?_ (fun i ↦ ?_) k
  · rw [piecewiseAFDInput_of_last_le hmono uBar le_rfl]; rfl
  · exact piecewiseAFDInput_of_mem_Ico hmono uBar i ⟨le_rfl, hmono i.castSucc_lt_succ⟩

/-- Borel measurability of `piecewiseAFDInput tMeas uBar` into any measurable space $\alpha$. -/
theorem measurable_piecewiseAFDInput {α : Type*} [MeasurableSpace α] {m : ℕ}
    (tMeas : Fin m → ℝ) (uBar : Fin (m + 1) → α) :
    Measurable (piecewiseAFDInput tMeas uBar) := by
  induction m with
  | zero => exact measurable_const
  | succ m ih =>
    exact Measurable.ite (p := fun t : ℝ ↦ t < tMeas 0) measurableSet_Iio measurable_const
      (ih (fun i ↦ tMeas i.succ) (fun i ↦ uBar i.succ))

/-- Admissible-input constraint preservation: if every stage value `uBar k` lies in `USet`, then
`piecewiseAFDInput tMeas uBar t ∈ USet` for all $t \in \mathbb{R}$. -/
theorem piecewiseAFDInput_mem {α : Type*} {m : ℕ} (tMeas : Fin m → ℝ)
    {uBar : Fin (m + 1) → α} {USet : Set α} (hU : ∀ k, uBar k ∈ USet) (t : ℝ) :
    piecewiseAFDInput tMeas uBar t ∈ USet := by
  induction m with
  | zero => exact hU 0
  | succ m ih =>
    rw [piecewiseAFDInput_succ]
    split_ifs
    · exact hU 0
    · exact ih (fun i ↦ tMeas i.succ) (fun i ↦ hU i.succ)

end PiecewiseAFDInput

section RolloutConcat

variable {n_f n_x n_u n_θ n_y n_v : ℕ}

/-- Two-stage multi-model rollout across $[0, t_1]$ and $[t_1, T]$ ($0 \le t_1 \le T$) with state
hand-off $x_2(t_1) = x_1(t_1)$: the spliced trajectory $x(t) = \mathbf{1}_{t < t_1} x_1(t) +
\mathbf{1}_{t \ge t_1} x_2(t)$ under spliced input $u(t)$ satisfies the initial condition,
continuity on $[0, T]$, state-input constraints on $[0, T]$, the full $[0, T]$ derivative on
$[0, t_1)$ and $(t_1, T]$, and the right-hand $[t_1, T]$ derivative on all of $[t_1, T]$. -/
theorem IsModelSolution.piecewise_rollout
    {M : NonlinearAFDModelFamily n_f n_x n_u n_θ n_y n_v}
    {j : Fin (n_f + 1)} {t₁ T : ℝ} {u₁ u₂ : ℝ → Fin n_u → ℝ} {θ : Fin n_θ → ℝ}
    {x₁ x₂ : ℝ → Fin n_x → ℝ}
    (h₁ : IsModelSolution M j t₁ u₁ θ x₁) (ht₁T : t₁ ≤ T) (hmatch : x₂ t₁ = x₁ t₁)
    (h₂_constr : ∀ t ∈ Set.Icc t₁ T, (x₂ t, u₂ t) ∈ M.stateConstraint ×ˢ M.inputConstraint)
    (h₂_deriv : ∀ t ∈ Set.Icc t₁ T, ∀ k : Fin n_x,
      HasDerivWithinAt (fun s ↦ x₂ s k) (M.dynamics j (x₂ t) (u₂ t) θ k) (Set.Icc t₁ T) t) :
    let u : ℝ → Fin n_u → ℝ := fun t ↦ if t < t₁ then u₁ t else u₂ t
    let x : ℝ → Fin n_x → ℝ := fun t ↦ if t < t₁ then x₁ t else x₂ t
    x 0 = M.initState j ∧
      ContinuousOn x (Set.Icc 0 T) ∧
      (∀ t ∈ Set.Icc 0 T, (x t, u t) ∈ M.stateConstraint ×ˢ M.inputConstraint) ∧
      (∀ t ∈ Set.Ico 0 t₁, ∀ k : Fin n_x,
        HasDerivWithinAt (fun s ↦ x s k) (M.dynamics j (x t) (u t) θ k) (Set.Icc 0 T) t) ∧
      (∀ t ∈ Set.Icc t₁ T, ∀ k : Fin n_x,
        HasDerivWithinAt (fun s ↦ x s k) (M.dynamics j (x t) (u t) θ k) (Set.Icc t₁ T) t) ∧
      (∀ t ∈ Set.Ioc t₁ T, ∀ k : Fin n_x,
        HasDerivWithinAt (fun s ↦ x s k) (M.dynamics j (x t) (u t) θ k) (Set.Icc 0 T) t) := by
  intro u x
  have ht₁_nn : 0 ≤ t₁ := h₁.horizon_nonneg
  have hx_left : ∀ s ∈ Set.Icc 0 t₁, x s = x₁ s := fun s hs ↦ by
    dsimp only [x]; split_ifs with hlt
    · rfl
    · rw [le_antisymm hs.2 (not_lt.mp hlt), hmatch]
  have hx_right : ∀ s ∈ Set.Icc t₁ T, x s = x₂ s := fun s hs ↦ by
    dsimp only [x]; rw [ite_eq_right (not_lt.mpr hs.1)]
  have hx0 : x 0 = M.initState j := by rw [hx_left 0 ⟨le_rfl, ht₁_nn⟩, h₁.init]
  have hconstr : ∀ t ∈ Set.Icc 0 T, (x t, u t) ∈ M.stateConstraint ×ˢ M.inputConstraint := by
    intro t ht; dsimp only [x, u]; split_ifs with hlt
    · exact ⟨h₁.state_mem ⟨ht.1, hlt.le⟩, h₁.input_mem ⟨ht.1, hlt.le⟩⟩
    · exact h₂_constr t ⟨not_lt.mp hlt, ht.2⟩
  have hleft_Icc : ∀ t ∈ Set.Icc 0 t₁, ∀ k : Fin n_x,
      HasDerivWithinAt (fun s ↦ x s k) (M.dynamics j (x₁ t) (u₁ t) θ k) (Set.Icc 0 t₁) t :=
    fun t ht k ↦ (h₁.hasDerivWithinAt ht k).congr (fun s hs ↦ congrFun (hx_left s hs) k)
      (congrFun (hx_left t ht) k)
  have hright_Icc : ∀ t ∈ Set.Icc t₁ T, ∀ k : Fin n_x,
      HasDerivWithinAt (fun s ↦ x s k) (M.dynamics j (x t) (u t) θ k) (Set.Icc t₁ T) t := by
    intro t ht k
    rw [hx_right t ht, show u t = u₂ t from ite_eq_right (not_lt.mpr ht.1)]
    exact (h₂_deriv t ht k).congr (fun s hs ↦ congrFun (hx_right s hs) k)
      (congrFun (hx_right t ht) k)
  have hleft_Ico : ∀ t ∈ Set.Ico 0 t₁, ∀ k : Fin n_x,
      HasDerivWithinAt (fun s ↦ x s k) (M.dynamics j (x t) (u t) θ k) (Set.Icc 0 T) t := by
    intro t ht k
    rw [show x t = x₁ t from ite_eq_left ht.2, show u t = u₁ t from ite_eq_left ht.2]
    refine (hleft_Icc t ⟨ht.1, ht.2.le⟩ k).mono_of_mem_nhdsWithin ?_
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    exact ⟨Set.Iio t₁, isOpen_Iio.mem_nhds ht.2, fun s hs ↦ ⟨hs.2.1, hs.1.le⟩⟩
  have hright_Ioc : ∀ t ∈ Set.Ioc t₁ T, ∀ k : Fin n_x,
      HasDerivWithinAt (fun s ↦ x s k) (M.dynamics j (x t) (u t) θ k) (Set.Icc 0 T) t := by
    intro t ht k
    refine (hright_Icc t ⟨ht.1.le, ht.2⟩ k).mono_of_mem_nhdsWithin ?_
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    exact ⟨Set.Ioi t₁, isOpen_Ioi.mem_nhds ht.1, fun s hs ↦ ⟨hs.1.le, hs.2.2⟩⟩
  have hunion : Set.Icc 0 t₁ ∪ Set.Icc t₁ T = Set.Icc 0 T :=
    Set.Icc_union_Icc_eq_Icc ht₁_nn ht₁T
  have hcont : ContinuousOn x (Set.Icc 0 T) := by
    rw [← hunion]; refine continuousOn_pi.mpr fun k t ht ↦ ?_
    have hc1 : ContinuousOn (fun s ↦ x s k) (Set.Icc 0 t₁) :=
      fun s hs ↦ (hleft_Icc s hs k).continuousWithinAt
    have hc2 : ContinuousOn (fun s ↦ x s k) (Set.Icc t₁ T) :=
      fun s hs ↦ (hright_Icc s hs k).continuousWithinAt
    rcases lt_trichotomy t t₁ with hlt | rfl | hgt
    · have ht1 : t ∈ Set.Icc 0 t₁ :=
        ht.elim id fun ht' ↦ absurd hlt (not_lt.mpr ht'.1)
      refine (hc1 t ht1).mono_of_mem_nhdsWithin ?_
      rw [hunion, mem_nhdsWithin_iff_exists_mem_nhds_inter]
      exact ⟨Set.Iio t₁, isOpen_Iio.mem_nhds hlt, fun s hs ↦ ⟨hs.2.1, hs.1.le⟩⟩
    · exact (hc1 t ⟨ht₁_nn, le_rfl⟩).union (hc2 t ⟨le_rfl, ht₁T⟩)
    · have ht2 : t ∈ Set.Icc t₁ T :=
        ht.elim (fun ht' ↦ absurd hgt (not_lt.mpr ht'.2)) id
      refine (hc2 t ht2).mono_of_mem_nhdsWithin ?_
      rw [hunion, mem_nhdsWithin_iff_exists_mem_nhds_inter]
      exact ⟨Set.Ioi t₁, isOpen_Ioi.mem_nhds hgt, fun s hs ↦ ⟨hs.1.le, hs.2.2⟩⟩
  exact ⟨hx0, hcont, hconstr, hleft_Ico, hright_Icc, hright_Ioc⟩

/-- Two-stage ODE trajectory concatenation `IsModelSolution.concat`: if `x₁` solves model `j` on
$[0, t_1]$ and `x₂` solves model `j` on $[t_1, T]$ ($t_1 \le T$) with $x_2(t_1) = x_1(t_1)$ and
matching vector field values at the hand-off time $t_1$, then the concatenated trajectory solves
model `j` on the full horizon $[0, T]$. -/
theorem IsModelSolution.concat
    {M : NonlinearAFDModelFamily n_f n_x n_u n_θ n_y n_v}
    {j : Fin (n_f + 1)} {t₁ T : ℝ} {u₁ u₂ : ℝ → Fin n_u → ℝ} {θ : Fin n_θ → ℝ}
    {x₁ x₂ : ℝ → Fin n_x → ℝ}
    (h₁ : IsModelSolution M j t₁ u₁ θ x₁) (ht₁T : t₁ ≤ T) (hmatch : x₂ t₁ = x₁ t₁)
    (h₂_constr : ∀ t ∈ Set.Icc t₁ T, (x₂ t, u₂ t) ∈ M.stateConstraint ×ˢ M.inputConstraint)
    (h₂_deriv : ∀ t ∈ Set.Icc t₁ T, ∀ k : Fin n_x,
      HasDerivWithinAt (fun s ↦ x₂ s k) (M.dynamics j (x₂ t) (u₂ t) θ k) (Set.Icc t₁ T) t)
    (hdyn_match : M.dynamics j (x₁ t₁) (u₁ t₁) θ = M.dynamics j (x₂ t₁) (u₂ t₁) θ) :
    IsModelSolution M j T (fun t ↦ if t < t₁ then u₁ t else u₂ t) θ
      (fun t ↦ if t < t₁ then x₁ t else x₂ t) := by
  rcases h₁.piecewise_rollout ht₁T hmatch h₂_constr h₂_deriv with
    ⟨hx0, _, hconstr, hleft_Ico, hright_Icc, hright_Ioc⟩
  rw [isModelSolution_iff]
  refine ⟨h₁.horizon_nonneg.trans ht₁T, hx0, hconstr, fun t ht k ↦ ?_⟩
  rcases lt_trichotomy t t₁ with hlt | rfl | hgt
  · exact hleft_Ico t ⟨ht.1, hlt⟩ k
  · have hx_left : ∀ s ∈ Set.Icc 0 t, (if s < t then x₁ s else x₂ s) k = x₁ s k := fun s hs ↦ by
      split_ifs with hs_lt
      · rfl
      · rw [le_antisymm hs.2 (not_lt.mp hs_lt), hmatch]
    have hd_left :
        HasDerivWithinAt (fun s ↦ (if s < t then x₁ s else x₂ s) k)
          (M.dynamics j (x₂ t) (u₂ t) θ k) (Set.Icc 0 t) t := by
      rw [← hdyn_match]
      exact (h₁.hasDerivWithinAt ⟨h₁.horizon_nonneg, le_rfl⟩ k).congr hx_left
        (hx_left t ⟨h₁.horizon_nonneg, le_rfl⟩)
    have hd_right :
        HasDerivWithinAt (fun s ↦ (if s < t then x₁ s else x₂ s) k)
          (M.dynamics j (x₂ t) (u₂ t) θ k) (Set.Icc t T) t := by
      simpa [lt_irrefl] using hright_Icc t ⟨le_rfl, ht₁T⟩ k
    have hunion : Set.Icc 0 t ∪ Set.Icc t T = Set.Icc 0 T :=
      Set.Icc_union_Icc_eq_Icc h₁.horizon_nonneg ht₁T
    simpa [lt_irrefl, hunion] using hd_left.union hd_right
  · exact hright_Ioc t ⟨hgt, ht.2⟩ k

private lemma piecewiseAFDInput_eq_ite_last {α : Type*} {m : ℕ}
    {tMeas : Fin (m + 1) → ℝ} (hmono : StrictMono tMeas) (uBar : Fin (m + 2) → α) (t : ℝ) :
    piecewiseAFDInput tMeas uBar t =
      if t < tMeas (Fin.last m) then
        piecewiseAFDInput (fun i : Fin m ↦ tMeas i.castSucc)
          (fun i : Fin (m + 1) ↦ uBar i.castSucc) t
      else uBar (Fin.last (m + 1)) := by
  induction m with
  | zero =>
    rw [piecewiseAFDInput_succ]
    simp [Fin.last_zero]
  | succ m ih =>
    by_cases hlt0 : t < tMeas 0
    · have hlt_last : t < tMeas (Fin.last (m + 1)) :=
        lt_of_lt_of_le hlt0 (hmono.monotone (Fin.zero_le _))
      have hlt0' : t < (fun i : Fin (m + 1) ↦ tMeas i.castSucc) 0 := by simpa using hlt0
      rw [piecewiseAFDInput_of_lt_first tMeas uBar hlt0,
        ite_eq_left_iff.mpr (fun hnot ↦ absurd hlt_last hnot),
        piecewiseAFDInput_of_lt_first _ _ hlt0']
      rfl
    · have h0_le' : (fun i : Fin (m + 1) ↦ tMeas i.castSucc) 0 ≤ t := by
        simpa [Fin.castSucc_zero] using not_lt.mp hlt0
      rw [piecewiseAFDInput_succ, ite_eq_right_iff.mpr (fun hlt ↦ absurd hlt hlt0)]
      have hmono' : StrictMono (fun i : Fin (m + 1) ↦ tMeas i.succ) :=
        fun i j hij ↦ hmono (Fin.succ_lt_succ_iff.mpr hij)
      rw [ih hmono' (fun i ↦ uBar i.succ)]
      have hlast_eq : (Fin.last m).succ = Fin.last (m + 1) := rfl
      rw [hlast_eq]
      split_ifs with hlt_last
      · rw [piecewiseAFDInput_succ,
          ite_eq_right_iff.mpr (fun hlt ↦ absurd hlt (not_lt.mpr h0_le'))]
        have ht_eq : (fun i : Fin m ↦ tMeas i.castSucc.succ) =
            fun i : Fin m ↦ tMeas i.succ.castSucc :=
          funext fun i ↦ congrArg tMeas (Fin.ext rfl)
        have hu_eq : (fun i : Fin (m + 1) ↦ uBar i.castSucc.succ) =
            fun i : Fin (m + 1) ↦ uBar i.succ.castSucc :=
          funext fun i ↦ congrArg uBar (Fin.ext rfl)
        rw [ht_eq, hu_eq]
      · rfl

private lemma piecewiseAFDInput_prev_at_cut {α : Type*} {m : ℕ}
    {b : Fin (m + 3) → ℝ} (hb_strict : StrictMono b) (f : Fin (m + 2) → α) :
    let b_prev : Fin (m + 2) → ℝ := fun i ↦ b i.castSucc
    let tMeas_prev : Fin m → ℝ := fun k ↦ b_prev k.succ.castSucc
    let f_prev : Fin (m + 1) → α := fun k ↦ f k.castSucc
    piecewiseAFDInput tMeas_prev f_prev (b (Fin.last (m + 1)).castSucc) =
      f (Fin.last m).castSucc := by
  intro b_prev tMeas_prev f_prev
  cases m with
  | zero =>
    rw [piecewiseAFDInput_zero]
    rfl
  | succ p =>
    have hmono_prev : StrictMono tMeas_prev := fun i j hij ↦
      hb_strict (Fin.castSucc_lt_castSucc_iff.mpr
        (Fin.succ_lt_succ_iff.mpr (Fin.castSucc_lt_castSucc_iff.mpr hij)))
    have hle : tMeas_prev (Fin.last p) ≤ b (Fin.last (p + 2)).castSucc := by
      refine (hb_strict ?_).le
      change (Fin.last p).succ.castSucc.castSucc < (Fin.last (p + 2)).castSucc
      simp [Fin.lt_def]
    rw [piecewiseAFDInput_of_last_le hmono_prev f_prev hle]

private lemma piecewise_rollout_fin_partial
    {M : NonlinearAFDModelFamily n_f n_x n_u n_θ n_y n_v}
    {j : Fin (n_f + 1)} (m : ℕ) {T : ℝ} {b : Fin (m + 2) → ℝ}
    (hb_strict : StrictMono b) (hb0 : b 0 = 0) (hbT : b (Fin.last (m + 1)) = T)
    {uBar : Fin (m + 1) → Fin n_u → ℝ} {θ : Fin n_θ → ℝ}
    {xStage : Fin (m + 1) → ℝ → Fin n_x → ℝ}
    (hx0 : xStage 0 0 = M.initState j)
    (hmatch : ∀ k : Fin m,
      xStage k.succ (b k.succ.castSucc) = xStage k.castSucc (b k.succ.castSucc))
    (hconstr : ∀ k : Fin (m + 1), ∀ t ∈ Set.Icc (b k.castSucc) (b k.succ),
      (xStage k t, uBar k) ∈ M.stateConstraint ×ˢ M.inputConstraint)
    (hderiv : ∀ k : Fin (m + 1), ∀ t ∈ Set.Icc (b k.castSucc) (b k.succ), ∀ coord : Fin n_x,
      HasDerivWithinAt (fun s ↦ xStage k s coord)
        (M.dynamics j (xStage k t) (uBar k) θ coord)
        (Set.Icc (b k.castSucc) (b k.succ)) t) :
    let tMeas : Fin m → ℝ := fun k ↦ b k.succ.castSucc
    let u : ℝ → Fin n_u → ℝ := piecewiseAFDInput tMeas uBar
    let x : ℝ → Fin n_x → ℝ := fun t ↦ piecewiseAFDInput tMeas xStage t t
    x 0 = M.initState j ∧
      ContinuousOn x (Set.Icc 0 T) ∧
      (∀ t ∈ Set.Icc 0 T, (x t, u t) ∈ M.stateConstraint ×ˢ M.inputConstraint) ∧
      (∀ k : Fin (m + 1), ∀ t ∈ Set.Ioo (b k.castSucc) (b k.succ), ∀ coord : Fin n_x,
        HasDerivWithinAt (fun s ↦ x s coord) (M.dynamics j (x t) (u t) θ coord)
          (Set.Icc 0 T) t) ∧
      (∀ coord : Fin n_x,
        HasDerivWithinAt (fun s ↦ x s coord) (M.dynamics j (x 0) (u 0) θ coord)
          (Set.Icc 0 T) 0) ∧
      (∀ coord : Fin n_x,
        HasDerivWithinAt (fun s ↦ x s coord) (M.dynamics j (x T) (u T) θ coord)
          (Set.Icc 0 T) T) := by
  induction m generalizing T with
  | zero =>
    intro tMeas u x
    have h0T : 0 ≤ T := by
      rw [← hb0, ← hbT]
      exact (hb_strict (show (0 : Fin 2) < Fin.last 1 by decide)).le
    have hx_eq : x = xStage 0 := rfl
    have hu_eq : u = fun _ ↦ uBar 0 := rfl
    have hIcc : Set.Icc (b (0 : Fin 1).castSucc) (b (0 : Fin 1).succ) = Set.Icc 0 T := by
      rw [Fin.castSucc_zero, hb0, show (0 : Fin 1).succ = Fin.last 1 from Fin.ext rfl, hbT]
    have hIoo : Set.Ioo (b (0 : Fin 1).castSucc) (b (0 : Fin 1).succ) = Set.Ioo 0 T := by
      rw [Fin.castSucc_zero, hb0, show (0 : Fin 1).succ = Fin.last 1 from Fin.ext rfl, hbT]
    have hderiv0 := hderiv 0
    have hconstr0 := hconstr 0
    rw [hIcc] at hderiv0 hconstr0
    have hcont : ContinuousOn x (Set.Icc 0 T) :=
      continuousOn_pi.mpr fun coord ↦ HasDerivWithinAt.continuousOn fun t ht ↦
        hderiv0 t ht coord
    refine ⟨hx0, hcont, hconstr0, fun k t ht coord ↦ ?_, fun coord ↦ hderiv0 0 ⟨le_rfl, h0T⟩ coord,
      fun coord ↦ hderiv0 T ⟨h0T, le_rfl⟩ coord⟩
    have hk0 : k = 0 := Fin.eq_zero k
    subst hk0
    rw [hIoo] at ht
    exact hderiv0 t ⟨ht.1.le, ht.2.le⟩ coord
  | succ m' ih =>
    intro tMeas u x
    let t_cut : ℝ := b (Fin.last (m' + 1)).castSucc
    let b_prev : Fin (m' + 2) → ℝ := fun i ↦ b i.castSucc
    let uBar_prev : Fin (m' + 1) → Fin n_u → ℝ := fun k ↦ uBar k.castSucc
    let xStage_prev : Fin (m' + 1) → ℝ → Fin n_x → ℝ := fun k ↦ xStage k.castSucc
    let tMeas_prev : Fin m' → ℝ := fun k ↦ b_prev k.succ.castSucc
    let u_prev : ℝ → Fin n_u → ℝ := piecewiseAFDInput tMeas_prev uBar_prev
    let x_prev : ℝ → Fin n_x → ℝ := fun t ↦ piecewiseAFDInput tMeas_prev xStage_prev t t
    have h0_lt_cut : 0 < t_cut := by
      rw [← hb0]
      exact hb_strict (show (0 : Fin (m' + 3)) < (Fin.last (m' + 1)).castSucc by simp [Fin.lt_def])
    have hcut_lt_T : t_cut < T := by
      rw [← hbT]
      exact hb_strict
        (show (Fin.last (m' + 1)).castSucc < Fin.last (m' + 2) by simp [Fin.lt_def])
    have hb_strict_prev : StrictMono b_prev :=
      fun i j hij ↦ hb_strict (Fin.castSucc_lt_castSucc_iff.mpr hij)
    have hb0_prev : b_prev 0 = 0 := hb0
    have hbT_prev : b_prev (Fin.last (m' + 1)) = t_cut := rfl
    have hmatch_prev : ∀ k : Fin m',
        xStage_prev k.succ (b_prev k.succ.castSucc) =
          xStage_prev k.castSucc (b_prev k.succ.castSucc) := fun k ↦ by
      simpa [xStage_prev, b_prev] using hmatch k.castSucc
    have hconstr_prev : ∀ k : Fin (m' + 1), ∀ t ∈ Set.Icc (b_prev k.castSucc) (b_prev k.succ),
        (xStage_prev k t, uBar_prev k) ∈ M.stateConstraint ×ˢ M.inputConstraint := fun k t ht ↦ by
      simpa [xStage_prev, uBar_prev, b_prev] using hconstr k.castSucc t (by simpa [b_prev] using ht)
    have hderiv_prev : ∀ k : Fin (m' + 1), ∀ t ∈ Set.Icc (b_prev k.castSucc) (b_prev k.succ),
        ∀ coord : Fin n_x,
          HasDerivWithinAt (fun s ↦ xStage_prev k s coord)
            (M.dynamics j (xStage_prev k t) (uBar_prev k) θ coord)
            (Set.Icc (b_prev k.castSucc) (b_prev k.succ)) t := fun k t ht coord ↦ by
      simpa [xStage_prev, uBar_prev, b_prev] using
        hderiv k.castSucc t (by simpa [b_prev] using ht) coord
    obtain ⟨hih_0, hih_cont, hih_constr, hih_Ioo, hih_d0, _⟩ :=
      ih hb_strict_prev hb0_prev hbT_prev hx0 hmatch_prev hconstr_prev hderiv_prev
    have htMeas_strict : StrictMono tMeas := fun i j hij ↦
      hb_strict (Fin.castSucc_lt_castSucc_iff.mpr (Fin.succ_lt_succ_iff.mpr hij))
    have hu_split : ∀ t, u t = if t < t_cut then u_prev t else uBar (Fin.last (m' + 1)) := by
      intro t
      have h := piecewiseAFDInput_eq_ite_last htMeas_strict uBar t
      have hlast : tMeas (Fin.last m') = t_cut := rfl
      have ht_eq : (fun i : Fin m' ↦ tMeas i.castSucc) = tMeas_prev :=
        funext fun i ↦ congrArg b (Fin.ext rfl)
      rw [hlast, ht_eq] at h
      exact h
    have hx_split : ∀ t, x t = if t < t_cut then x_prev t else xStage (Fin.last (m' + 1)) t := by
      intro t
      have h := piecewiseAFDInput_eq_ite_last htMeas_strict xStage t
      have hlast : tMeas (Fin.last m') = t_cut := rfl
      have ht_eq : (fun i : Fin m' ↦ tMeas i.castSucc) = tMeas_prev :=
        funext fun i ↦ congrArg b (Fin.ext rfl)
      rw [hlast, ht_eq] at h
      dsimp only [x]
      rw [h]
      split_ifs <;> rfl
    have hx_cut : xStage (Fin.last (m' + 1)) t_cut = x_prev t_cut := by
      have hm := hmatch (Fin.last m')
      have hprev := piecewiseAFDInput_prev_at_cut hb_strict xStage
      dsimp only [x_prev, b_prev, tMeas_prev, xStage_prev, t_cut] at hprev ⊢
      rw [hprev]
      exact hm
    have hx_left : ∀ s ∈ Set.Icc 0 t_cut, x s = x_prev s := fun s hs ↦ by
      rw [hx_split s]
      split_ifs with hlt
      · rfl
      · rw [le_antisymm hs.2 (not_lt.mp hlt), hx_cut]
    have hx_right : ∀ s ∈ Set.Icc t_cut T, x s = xStage (Fin.last (m' + 1)) s := fun s hs ↦ by
      rw [hx_split s, ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr hs.1)]
    have hIcc_last :
        Set.Icc (b (Fin.last (m' + 1)).castSucc) (b (Fin.last (m' + 1)).succ) =
          Set.Icc t_cut T := by
      rw [show (Fin.last (m' + 1)).succ = Fin.last (m' + 2) from Fin.ext rfl, hbT]
    have hIoo_last :
        Set.Ioo (b (Fin.last (m' + 1)).castSucc) (b (Fin.last (m' + 1)).succ) =
          Set.Ioo t_cut T := by
      rw [show (Fin.last (m' + 1)).succ = Fin.last (m' + 2) from Fin.ext rfl, hbT]
    have hconstr_last := hconstr (Fin.last (m' + 1))
    have hderiv_last := hderiv (Fin.last (m' + 1))
    rw [hIcc_last] at hconstr_last hderiv_last
    have hx_0 : x 0 = M.initState j := by
      rw [hx_left 0 ⟨le_rfl, h0_lt_cut.le⟩]
      exact hih_0
    have hunion : Set.Icc 0 t_cut ∪ Set.Icc t_cut T = Set.Icc 0 T :=
      Set.Icc_union_Icc_eq_Icc h0_lt_cut.le hcut_lt_T.le
    have hcont : ContinuousOn x (Set.Icc 0 T) := by
      have hc1 : ContinuousOn x (Set.Icc 0 t_cut) := hih_cont.congr hx_left
      have hc2 : ContinuousOn x (Set.Icc t_cut T) :=
        (continuousOn_pi.mpr fun coord ↦
          HasDerivWithinAt.continuousOn fun t ht ↦ hderiv_last t ht coord).congr hx_right
      rw [← hunion]
      exact hc1.union_of_isClosed hc2 isClosed_Icc isClosed_Icc
    have hconstr_all : ∀ t ∈ Set.Icc 0 T,
        (x t, u t) ∈ M.stateConstraint ×ˢ M.inputConstraint := by
      intro t ht
      rw [hx_split t, hu_split t]
      split_ifs with hlt
      · exact hih_constr t ⟨ht.1, hlt.le⟩
      · exact hconstr_last t ⟨not_lt.mp hlt, ht.2⟩
    have hIoo_all : ∀ k : Fin (m' + 2), ∀ t ∈ Set.Ioo (b k.castSucc) (b k.succ),
        ∀ coord : Fin n_x,
          HasDerivWithinAt (fun s ↦ x s coord) (M.dynamics j (x t) (u t) θ coord)
            (Set.Icc 0 T) t := by
      intro k
      refine Fin.lastCases ?_ (fun k' ↦ ?_) k <;> intro t ht coord
      · rw [hIoo_last] at ht
        have hx_t : x t = xStage (Fin.last (m' + 1)) t := hx_right t ⟨ht.1.le, ht.2.le⟩
        have hu_t : u t = uBar (Fin.last (m' + 1)) := by
          rw [hu_split t, ite_eq_right_iff.mpr fun hlt ↦ absurd ht.1 hlt.asymm]
        rw [hx_t, hu_t]
        refine ((hderiv_last t ⟨ht.1.le, ht.2.le⟩ coord).congr
          (fun s hs ↦ congrFun (hx_right s hs) coord)
          (congrFun hx_t coord)).mono_of_mem_nhdsWithin ?_
        rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
        exact ⟨Set.Ioi t_cut, isOpen_Ioi.mem_nhds ht.1, fun s hs ↦ ⟨hs.1.le, hs.2.2⟩⟩
      · have hlo_eq : b_prev k'.castSucc = b k'.castSucc.castSucc := rfl
        have hhi_eq : b_prev k'.succ = b k'.castSucc.succ := congrArg b (Fin.ext rfl)
        have ht' : t ∈ Set.Ioo (b_prev k'.castSucc) (b_prev k'.succ) := by
          rw [hlo_eq, hhi_eq]
          exact ht
        have ht_lt_cut : t < t_cut :=
          ht'.2.trans_le (hb_strict_prev.monotone (Fin.le_last k'.succ))
        have h0_le_t : 0 ≤ t := by
          rw [← hb0_prev]
          exact (hb_strict_prev.monotone (Fin.zero_le _)).trans ht'.1.le
        have hx_t : x t = x_prev t := hx_left t ⟨h0_le_t, ht_lt_cut.le⟩
        have hu_t : u t = u_prev t := by
          rw [hu_split t, ite_eq_left_iff.mpr fun hnot ↦ absurd ht_lt_cut hnot]
        rw [hx_t, hu_t]
        refine ((hih_Ioo k' t ht' coord).congr
          (fun s hs ↦ congrFun (hx_left s hs) coord)
          (congrFun hx_t coord)).mono_of_mem_nhdsWithin ?_
        rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
        exact ⟨Set.Iio t_cut, isOpen_Iio.mem_nhds ht_lt_cut, fun s hs ↦ ⟨hs.2.1, hs.1.le⟩⟩
    have hd0_all : ∀ coord : Fin n_x,
        HasDerivWithinAt (fun s ↦ x s coord) (M.dynamics j (x 0) (u 0) θ coord)
          (Set.Icc 0 T) 0 := by
      intro coord
      have hx_0' : x 0 = x_prev 0 := hx_left 0 ⟨le_rfl, h0_lt_cut.le⟩
      have hu_0' : u 0 = u_prev 0 := by
        rw [hu_split 0, ite_eq_left_iff.mpr fun hnot ↦ absurd h0_lt_cut hnot]
      rw [hx_0', hu_0']
      refine ((hih_d0 coord).congr
        (fun s hs ↦ congrFun (hx_left s hs) coord)
        (congrFun hx_0' coord)).mono_of_mem_nhdsWithin ?_
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      exact ⟨Set.Iio t_cut, isOpen_Iio.mem_nhds h0_lt_cut, fun s hs ↦ ⟨hs.2.1, hs.1.le⟩⟩
    have hdT_all : ∀ coord : Fin n_x,
        HasDerivWithinAt (fun s ↦ x s coord) (M.dynamics j (x T) (u T) θ coord)
          (Set.Icc 0 T) T := by
      intro coord
      have hx_T : x T = xStage (Fin.last (m' + 1)) T := hx_right T ⟨hcut_lt_T.le, le_rfl⟩
      have hu_T : u T = uBar (Fin.last (m' + 1)) := by
        rw [hu_split T, ite_eq_right_iff.mpr fun hlt ↦ absurd hcut_lt_T hlt.asymm]
      rw [hx_T, hu_T]
      refine ((hderiv_last T ⟨hcut_lt_T.le, le_rfl⟩ coord).congr
        (fun s hs ↦ congrFun (hx_right s hs) coord)
        (congrFun hx_T coord)).mono_of_mem_nhdsWithin ?_
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      exact ⟨Set.Ioi t_cut, isOpen_Ioi.mem_nhds hcut_lt_T, fun s hs ↦ ⟨hs.1.le, hs.2.2⟩⟩
    exact ⟨hx_0, hcont, hconstr_all, hIoo_all, hd0_all, hdT_all⟩

private lemma piecewise_rollout_fin_concat
    {M : NonlinearAFDModelFamily n_f n_x n_u n_θ n_y n_v}
    {j : Fin (n_f + 1)} (m : ℕ) {T : ℝ} {b : Fin (m + 2) → ℝ}
    (hb_strict : StrictMono b) (hb0 : b 0 = 0) (hbT : b (Fin.last (m + 1)) = T)
    {uBar : Fin (m + 1) → Fin n_u → ℝ} {θ : Fin n_θ → ℝ}
    {xStage : Fin (m + 1) → ℝ → Fin n_x → ℝ}
    (hx0 : xStage 0 0 = M.initState j)
    (hmatch : ∀ k : Fin m,
      xStage k.succ (b k.succ.castSucc) = xStage k.castSucc (b k.succ.castSucc))
    (hconstr : ∀ k : Fin (m + 1), ∀ t ∈ Set.Icc (b k.castSucc) (b k.succ),
      (xStage k t, uBar k) ∈ M.stateConstraint ×ˢ M.inputConstraint)
    (hderiv : ∀ k : Fin (m + 1), ∀ t ∈ Set.Icc (b k.castSucc) (b k.succ), ∀ coord : Fin n_x,
      HasDerivWithinAt (fun s ↦ xStage k s coord)
        (M.dynamics j (xStage k t) (uBar k) θ coord)
        (Set.Icc (b k.castSucc) (b k.succ)) t)
    (hdyn_match : ∀ k : Fin m,
      M.dynamics j (xStage k.castSucc (b k.succ.castSucc)) (uBar k.castSucc) θ =
        M.dynamics j (xStage k.succ (b k.succ.castSucc)) (uBar k.succ) θ) :
    let tMeas : Fin m → ℝ := fun k ↦ b k.succ.castSucc
    IsModelSolution M j T (piecewiseAFDInput tMeas uBar) θ
      (fun t ↦ piecewiseAFDInput tMeas xStage t t) := by
  induction m generalizing T with
  | zero =>
    intro tMeas
    have h0T : 0 ≤ T := by
      rw [← hb0, ← hbT]
      exact (hb_strict (show (0 : Fin 2) < Fin.last 1 by decide)).le
    have hIcc : Set.Icc (b (0 : Fin 1).castSucc) (b (0 : Fin 1).succ) = Set.Icc 0 T := by
      rw [Fin.castSucc_zero, hb0, show (0 : Fin 1).succ = Fin.last 1 from Fin.ext rfl, hbT]
    have hconstr0 := hconstr 0
    have hderiv0 := hderiv 0
    rw [hIcc] at hconstr0 hderiv0
    exact isModelSolution_iff.mpr ⟨h0T, hx0, hconstr0, hderiv0⟩
  | succ m' ih =>
    intro tMeas
    let t_cut : ℝ := b (Fin.last (m' + 1)).castSucc
    let b_prev : Fin (m' + 2) → ℝ := fun i ↦ b i.castSucc
    let uBar_prev : Fin (m' + 1) → Fin n_u → ℝ := fun k ↦ uBar k.castSucc
    let xStage_prev : Fin (m' + 1) → ℝ → Fin n_x → ℝ := fun k ↦ xStage k.castSucc
    let tMeas_prev : Fin m' → ℝ := fun k ↦ b_prev k.succ.castSucc
    let u_prev : ℝ → Fin n_u → ℝ := piecewiseAFDInput tMeas_prev uBar_prev
    let x_prev : ℝ → Fin n_x → ℝ := fun t ↦ piecewiseAFDInput tMeas_prev xStage_prev t t
    have hcut_le_T : t_cut ≤ T := by
      rw [← hbT]
      exact (hb_strict
        (show (Fin.last (m' + 1)).castSucc < Fin.last (m' + 2) by simp [Fin.lt_def])).le
    have hb_strict_prev : StrictMono b_prev :=
      fun i j hij ↦ hb_strict (Fin.castSucc_lt_castSucc_iff.mpr hij)
    have hmatch_prev : ∀ k : Fin m',
        xStage_prev k.succ (b_prev k.succ.castSucc) =
          xStage_prev k.castSucc (b_prev k.succ.castSucc) := fun k ↦ by
      simpa [xStage_prev, b_prev] using hmatch k.castSucc
    have hconstr_prev : ∀ k : Fin (m' + 1), ∀ t ∈ Set.Icc (b_prev k.castSucc) (b_prev k.succ),
        (xStage_prev k t, uBar_prev k) ∈ M.stateConstraint ×ˢ M.inputConstraint := fun k t ht ↦ by
      simpa [xStage_prev, uBar_prev, b_prev] using hconstr k.castSucc t (by simpa [b_prev] using ht)
    have hderiv_prev : ∀ k : Fin (m' + 1), ∀ t ∈ Set.Icc (b_prev k.castSucc) (b_prev k.succ),
        ∀ coord : Fin n_x,
          HasDerivWithinAt (fun s ↦ xStage_prev k s coord)
            (M.dynamics j (xStage_prev k t) (uBar_prev k) θ coord)
            (Set.Icc (b_prev k.castSucc) (b_prev k.succ)) t := fun k t ht coord ↦ by
      simpa [xStage_prev, uBar_prev, b_prev] using
        hderiv k.castSucc t (by simpa [b_prev] using ht) coord
    have hdyn_prev : ∀ k : Fin m',
        M.dynamics j (xStage_prev k.castSucc (b_prev k.succ.castSucc)) (uBar_prev k.castSucc) θ =
          M.dynamics j (xStage_prev k.succ (b_prev k.succ.castSucc)) (uBar_prev k.succ) θ :=
      fun k ↦ by simpa [xStage_prev, uBar_prev, b_prev] using hdyn_match k.castSucc
    have h_prev : IsModelSolution M j t_cut u_prev θ x_prev :=
      ih hb_strict_prev hb0 rfl hx0 hmatch_prev hconstr_prev hderiv_prev hdyn_prev
    have hx_cut : xStage (Fin.last (m' + 1)) t_cut = x_prev t_cut := by
      have hm := hmatch (Fin.last m')
      have hprev := piecewiseAFDInput_prev_at_cut hb_strict xStage
      dsimp only [x_prev, b_prev, tMeas_prev, xStage_prev, t_cut] at hprev ⊢
      rw [hprev]
      exact hm
    have hu_cut : u_prev t_cut = uBar (Fin.last m').castSucc := by
      exact piecewiseAFDInput_prev_at_cut hb_strict uBar
    have hIcc_last :
        Set.Icc (b (Fin.last (m' + 1)).castSucc) (b (Fin.last (m' + 1)).succ) =
          Set.Icc t_cut T := by
      rw [show (Fin.last (m' + 1)).succ = Fin.last (m' + 2) from Fin.ext rfl, hbT]
    have hconstr_last := hconstr (Fin.last (m' + 1))
    have hderiv_last := hderiv (Fin.last (m' + 1))
    rw [hIcc_last] at hconstr_last hderiv_last
    have hdyn_cut :
        M.dynamics j (x_prev t_cut) (u_prev t_cut) θ =
          M.dynamics j (xStage (Fin.last (m' + 1)) t_cut) (uBar (Fin.last (m' + 1))) θ := by
      have hcut_eq : b (Fin.last m').succ.castSucc = t_cut := congrArg b (Fin.ext rfl)
      have hu_last : uBar (Fin.last m').succ = uBar (Fin.last (m' + 1)) :=
        congrArg uBar (Fin.ext rfl)
      have hx_last : xStage (Fin.last m').succ = xStage (Fin.last (m' + 1)) :=
        congrArg xStage (Fin.ext rfl)
      calc M.dynamics j (x_prev t_cut) (u_prev t_cut) θ
        _ = M.dynamics j (xStage (Fin.last (m' + 1)) t_cut) (uBar (Fin.last m').castSucc) θ := by
            rw [← hx_cut, hu_cut]
        _ = M.dynamics j (xStage (Fin.last m').castSucc (b (Fin.last m').succ.castSucc))
              (uBar (Fin.last m').castSucc) θ := by
            rw [← hx_last, ← hcut_eq, hmatch (Fin.last m')]
        _ = M.dynamics j (xStage (Fin.last m').succ (b (Fin.last m').succ.castSucc))
              (uBar (Fin.last m').succ) θ := hdyn_match (Fin.last m')
        _ = M.dynamics j (xStage (Fin.last (m' + 1)) t_cut) (uBar (Fin.last (m' + 1))) θ := by
            rw [hx_last, hu_last, hcut_eq]
    have hcat := h_prev.concat hcut_le_T hx_cut hconstr_last hderiv_last hdyn_cut
    have htMeas_strict : StrictMono tMeas := fun i j hij ↦
      hb_strict (Fin.castSucc_lt_castSucc_iff.mpr (Fin.succ_lt_succ_iff.mpr hij))
    have hu_eq : piecewiseAFDInput tMeas uBar =
        fun t ↦ if t < t_cut then u_prev t else uBar (Fin.last (m' + 1)) := by
      ext t : 1
      have h := piecewiseAFDInput_eq_ite_last htMeas_strict uBar t
      have hlast : tMeas (Fin.last m') = t_cut := rfl
      have ht_eq : (fun i : Fin m' ↦ tMeas i.castSucc) = tMeas_prev :=
        funext fun i ↦ congrArg b (Fin.ext rfl)
      rw [hlast, ht_eq] at h
      exact h
    have hx_eq : (fun t ↦ piecewiseAFDInput tMeas xStage t t) =
        fun t ↦ if t < t_cut then x_prev t else xStage (Fin.last (m' + 1)) t := by
      ext t : 1
      have h := piecewiseAFDInput_eq_ite_last htMeas_strict xStage t
      have hlast : tMeas (Fin.last m') = t_cut := rfl
      have ht_eq : (fun i : Fin m' ↦ tMeas i.castSucc) = tMeas_prev :=
        funext fun i ↦ congrArg b (Fin.ext rfl)
      rw [hlast, ht_eq] at h
      rw [h]
      split_ifs <;> rfl
    rwa [hu_eq, hx_eq]

/-- Multi-stage offline AFD rollout across $m$ strictly increasing measurement instants
$0 = b_0 < b_1 < \dots < b_{m + 1} = T$ (Offline AFD Procedure III.6): given stage inputs `uBar`
and stage trajectories `xStage` with continuous state hand-offs $x_{k + 1}(b_{k + 1}) =
x_k(b_{k + 1})$, the spliced signal `u = piecewiseAFDInput tMeas uBar` and trajectory
`x t = piecewiseAFDInput tMeas xStage t t` satisfy the initial condition, continuity on $[0, T]$,
state-input constraints on $[0, T]$, full $[0, T]$ derivatives on every open stage
$(b_k, b_{k + 1})$ and at the endpoints $0$ and $T$, and form a complete `IsModelSolution` on
$[0, T]$ whenever the stage vector fields match at every measurement hand-off instant. -/
theorem IsModelSolution.piecewise_rollout_fin
    {M : NonlinearAFDModelFamily n_f n_x n_u n_θ n_y n_v}
    {j : Fin (n_f + 1)} {m : ℕ} {T : ℝ} {b : Fin (m + 2) → ℝ}
    (hb_strict : StrictMono b) (hb0 : b 0 = 0) (hbT : b (Fin.last (m + 1)) = T)
    {uBar : Fin (m + 1) → Fin n_u → ℝ} {θ : Fin n_θ → ℝ}
    {xStage : Fin (m + 1) → ℝ → Fin n_x → ℝ}
    (hx0 : xStage 0 0 = M.initState j)
    (hmatch : ∀ k : Fin m,
      xStage k.succ (b k.succ.castSucc) = xStage k.castSucc (b k.succ.castSucc))
    (hconstr : ∀ k : Fin (m + 1), ∀ t ∈ Set.Icc (b k.castSucc) (b k.succ),
      (xStage k t, uBar k) ∈ M.stateConstraint ×ˢ M.inputConstraint)
    (hderiv : ∀ k : Fin (m + 1), ∀ t ∈ Set.Icc (b k.castSucc) (b k.succ), ∀ coord : Fin n_x,
      HasDerivWithinAt (fun s ↦ xStage k s coord)
        (M.dynamics j (xStage k t) (uBar k) θ coord)
        (Set.Icc (b k.castSucc) (b k.succ)) t) :
    let tMeas : Fin m → ℝ := fun k ↦ b k.succ.castSucc
    let u : ℝ → Fin n_u → ℝ := piecewiseAFDInput tMeas uBar
    let x : ℝ → Fin n_x → ℝ := fun t ↦ piecewiseAFDInput tMeas xStage t t
    x 0 = M.initState j ∧
      ContinuousOn x (Set.Icc 0 T) ∧
      (∀ t ∈ Set.Icc 0 T, (x t, u t) ∈ M.stateConstraint ×ˢ M.inputConstraint) ∧
      (∀ k : Fin (m + 1), ∀ t ∈ Set.Ioo (b k.castSucc) (b k.succ), ∀ coord : Fin n_x,
        HasDerivWithinAt (fun s ↦ x s coord) (M.dynamics j (x t) (u t) θ coord)
          (Set.Icc 0 T) t) ∧
      (∀ coord : Fin n_x,
        HasDerivWithinAt (fun s ↦ x s coord) (M.dynamics j (x 0) (u 0) θ coord)
          (Set.Icc 0 T) 0) ∧
      (∀ coord : Fin n_x,
        HasDerivWithinAt (fun s ↦ x s coord) (M.dynamics j (x T) (u T) θ coord)
          (Set.Icc 0 T) T) ∧
      ((∀ k : Fin m,
          M.dynamics j (xStage k.castSucc (b k.succ.castSucc)) (uBar k.castSucc) θ =
            M.dynamics j (xStage k.succ (b k.succ.castSucc)) (uBar k.succ) θ) →
        IsModelSolution M j T u θ x) := by
  rcases piecewise_rollout_fin_partial m hb_strict hb0 hbT hx0 hmatch hconstr hderiv with
    ⟨h0, hcont, hcon, hIoo, hd0, hdT⟩
  exact ⟨h0, hcont, hcon, hIoo, hd0, hdT, fun hdyn ↦
    piecewise_rollout_fin_concat m hb_strict hb0 hbT hx0 hmatch hconstr hderiv hdyn⟩

end RolloutConcat

end Papers.arxiv_2108_05091
