module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jochen Schütz, David C. Seal, Jonas
   Zeifang, "Parallel-in-time high-order multiderivative IMEX solvers", arXiv:2101.07846 (v1),
   https://arxiv.org/abs/2101.07846, DOI: https://doi.org/10.1007/s10915-021-01733-3.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2101_07846.Algorithm
public import Papers.arxiv_2101_07846.Tableaus

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Parallel-in-Time Dependency DAGs, Pipelined Schedules, Speedups, and `LO-Parallel`

Section 4 (`sec_parallel.tex:2-65`) and Figure 1 of Schütz–Seal–Zeifang (*Parallel-in-time
high-order multiderivative IMEX solvers*, `arXiv:2101.07846v1`): task-graph dependency DAGs for
`HO-Parallel` (Algorithm 1), the serial Seal–Schütz (2019) scheme, and `LO-Parallel`
(`\eqref{eq:lo-parallel}`); causal pipelined schedules, processor assignments, critical-path bounds,
and asymptotic speedups (`\eqref{eq:alg1-scaling}`, `sec_parallel.tex:62`); Banach well-posedness
and global $O(\Delta t^2)$ convergence of `LO-Parallel`; and sharp order reduction refuting
$O(\Delta t^3)$ convergence on $w' = w$ under `hbTableau4`.

## Main declarations

- `TaskNode`, `IsCausalSchedule`, `HODep`, `hoDep_zero_iff`, `hoDep_intermediate_iff`,
  `hoDep_last_iff`, `hbpcStepSol_congr_of_hoDep`, `SerialDep`, `serialSchedule`,
  `isCausalSchedule_serialSchedule`, `serialSchedule_injective`, `serialSchedule_le_of_causal`,
  `serialSchedule_lower_bound_of_causal`, `LODep`.
- `hoSchedule`, `hoProc`, `isCausalSchedule_hoSchedule`, `hoSchedule_conflict_free`,
  `hoProc_adj_of_hoDep`, `hoSchedule_max_eq`, `hoSchedule_le_max`, `hoSchedule_fig1_cycles`,
  `hoSchedule_lower_bound_of_causal`, `fig1_ho_schedule`, `fig1_ho_min_twelve_cycles`,
  `hoSchedule_lower_bound_one_of_conflict_free`, `hoSpeedup`, `tendsto_hoSpeedup`.
- `IsLOHBPCStep`, `IsLOHBPCTrajectory`, `loStepSol`, `loTraj`, `loApprox`,
  `existsUnique_isLOHBPCStep`, `existsUnique_isLOHBPCTrajectory`, `loSchedule`, `loProc`,
  `isCausalSchedule_loSchedule`, `loSchedule_conflict_free`, `loProc_succ_of_loDep`,
  `loSchedule_max_eq`, `loSchedule_lower_bound_of_causal`, `loSpeedupExact`, `loSpeedupPaper`,
  `tendsto_loSpeedupExact`, `tendsto_loSpeedupPaper`.
- `exists_loParallel_second_order`, `expSplitODE`, `isSmoothLipschitz_expSplitODE`,
  `isSplitODESolution_expSplitODE`, `loParallel_not_third_order`,
  `loParallel_approx_not_third_order`.

## Source correspondence

- `sec_parallel.tex` (`L2-65`, ``,
  `\eqref{eq:alg1-scaling}`, `\eqref{eq:lo-parallel}`).

## Formalization Notes

None.
-/

public section

open scoped NNReal ContDiff

namespace Papers.arxiv_2101_07846

open NumericalAnalysis

/-! ### Task Nodes, Direct Dependency DAGs, and Serial Critical Path -/

/-- Space-time task node `(n, k)` in `Fin N × Fin (kmax + 1)` representing computation of all
stage values `W^{n+1}_{k, l}` (`l : Fin (M + 1)`) at step `n` and iterate `k`. -/
abbrev TaskNode (N kmax : ℕ) := Fin N × Fin (kmax + 1)

/-- A cycle assignment `σ : α → ℕ` is causal for `dep` if `dep u v` implies `σ u < σ v`. -/
def IsCausalSchedule {α : Type*} (dep : α → α → Prop) (σ : α → ℕ) : Prop :=
  ∀ u v : α, dep u v → σ u < σ v
lemma isCausalSchedule_def {α : Type*} (dep : α → α → Prop) (σ : α → ℕ) :
    IsCausalSchedule dep σ = ∀ u v : α, dep u v → σ u < σ v := by rfl
@[simp, grind =] lemma isCausalSchedule_iff {α : Type*} {dep : α → α → Prop} {σ : α → ℕ} :
    IsCausalSchedule dep σ ↔ ∀ u v : α, dep u v → σ u < σ v := by rfl

/-- Direct dependency relation of Algorithm 1 (`HO-Parallel`, `sec_parallel.tex:3-10`, Figure 1). -/
def HODep (N kmax : ℕ) (u v : TaskNode N kmax) : Prop :=
  (u.1 = v.1 ∧ u.2.1 + 1 = v.2.1) ∨
    (u.1.1 + 1 = v.1.1 ∧ u.2.1 = if v.2.1 = 0 then 0 else min (v.2.1 + 1) kmax)
lemma hoDep_def (N kmax : ℕ) (u v : TaskNode N kmax) :
    HODep N kmax u v = ((u.1 = v.1 ∧ u.2.1 + 1 = v.2.1) ∨
      (u.1.1 + 1 = v.1.1 ∧ u.2.1 = if v.2.1 = 0 then 0 else min (v.2.1 + 1) kmax)) := by rfl
@[simp, grind =] lemma hoDep_iff {N kmax : ℕ} {u v : TaskNode N kmax} :
    HODep N kmax u v ↔ (u.1 = v.1 ∧ u.2.1 + 1 = v.2.1) ∨
      (u.1.1 + 1 = v.1.1 ∧ u.2.1 = if v.2.1 = 0 then 0 else min (v.2.1 + 1) kmax) := by rfl

/-- First bullet (`sec_parallel.tex:4`): predictor `(n, 0)` depends solely on `(n - 1, 0)`. -/
theorem hoDep_zero_iff {N kmax : ℕ} (u : TaskNode N kmax) (n : Fin N) :
    HODep N kmax u (n, 0) ↔ u.1.1 + 1 = n.1 ∧ u.2 = 0 := by
  rw [hoDep_iff, Fin.ext_iff]; simp

/-- Second bullet (`sec_parallel.tex:6`): intermediate corrector `(n, k)` (`1 ≤ k < kmax`) depends
solely on `(n, k - 1)` and `(n - 1, k + 1)`. -/
theorem hoDep_intermediate_iff {N kmax : ℕ} (u : TaskNode N kmax) (n : Fin N)
    {k : Fin (kmax + 1)} (hk0 : 1 ≤ k.1) (hkm : k.1 < kmax) :
    HODep N kmax u (n, k) ↔
      u = (n, ⟨k.1 - 1, by omega⟩) ∨ (u.1.1 + 1 = n.1 ∧ u.2.1 = k.1 + 1) := by
  have hk_ne : k.1 ≠ 0 := by omega
  rw [hoDep_iff]; simp only [hk_ne, ↓reduceIte, Nat.min_eq_left (by omega : k.1 + 1 ≤ kmax),
    Prod.ext_iff, Fin.ext_iff]; omega

/-- Third bullet (`sec_parallel.tex:8`): final corrector `(n, Fin.last kmax)` (`1 ≤ kmax`) depends
solely on `(n, kmax - 1)` and `(n - 1, Fin.last kmax)`. -/
theorem hoDep_last_iff {N kmax : ℕ} (hkmax : 1 ≤ kmax) (u : TaskNode N kmax) (n : Fin N) :
    HODep N kmax u (n, Fin.last kmax) ↔
      u = (n, ⟨kmax - 1, by omega⟩) ∨ (u.1.1 + 1 = n.1 ∧ u.2 = Fin.last kmax) := by
  have hk_ne : kmax ≠ 0 := by omega
  rw [hoDep_iff]; simp only [Fin.val_last, hk_ne, ↓reduceIte, Nat.min_eq_right (Nat.le_succ kmax),
    Prod.ext_iff, Fin.ext_iff]; omega

/-- Algorithmic dependency bridge for `HO-Parallel`: when `nPrev.1 + 1 = nCur.1`, `hbpcStepSol` at
iterate `k` depends only on previous-step indices `j` having an `HODep` edge into `{0, ..., k}`. -/
theorem hbpcStepSol_congr_of_hoDep {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {M N kmax : ℕ} (ode : SplitODE E)
    (T : TwoDerivativeButcherTableau (M + 1)) (dt : ℝ) {L_I L_dI : ℝ≥0}
    (hI : LipschitzWith L_I ode.phiI) (hdI : LipschitzWith L_dI ode.dPhii)
    (hT : T.IsInUnitInterval) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (hdt : |dt| * ↑L_I + |dt| ^ 2 / 2 * ↑L_dI ≤ θ) {nPrev nCur : Fin N} (hn : nPrev.1 + 1 = nCur.1)
    {wPrev₁ wPrev₂ : Fin (kmax + 1) → E} (k : Fin (kmax + 1))
    (hdep : ∀ j : Fin (kmax + 1),
      (∃ m : Fin (kmax + 1), m ≤ k ∧ HODep N kmax (nPrev, j) (nCur, m)) → wPrev₁ j = wPrev₂ j) :
    hbpcStepSol ode T dt hI hdI hT hθ hdt kmax wPrev₁ k =
      hbpcStepSol ode T dt hI hdI hT hθ hdt kmax wPrev₂ k := by
  suffices ∀ m : Fin (kmax + 1), m ≤ k → hbpcStepSol ode T dt hI hdI hT hθ hdt kmax wPrev₁ m =
      hbpcStepSol ode T dt hI hdI hT hθ hdt kmax wPrev₂ m from this k le_rfl
  intro m; induction m using Fin.induction with
  | zero =>
    intro _
    rw [hbpcStepSol_zero, hbpcStepSol_zero, hdep 0 ⟨0, Fin.zero_le k, Or.inr ⟨hn, by simp⟩⟩]
  | succ i ih =>
    intro hik
    have hprev := hdep (hbpcPrevIdx kmax i)
      ⟨i.succ, hik, Or.inr ⟨hn, by simp [hbpcPrevIdx_val, Fin.val_succ]⟩⟩
    rw [hbpcStepSol_succ, hbpcStepSol_succ, ih (i.castSucc_lt_succ.le.trans hik), hprev]

/-- Direct dependency relation of the serial Seal–Schütz (2019) scheme (Figure 1 middle). -/
def SerialDep (N kmax : ℕ) (u v : TaskNode N kmax) : Prop :=
  (u.1 = v.1 ∧ u.2.1 + 1 = v.2.1) ∨ (u.1.1 + 1 = v.1.1 ∧ u.2 = Fin.last kmax)
lemma serialDep_def (N kmax : ℕ) (u v : TaskNode N kmax) :
    SerialDep N kmax u v =
      ((u.1 = v.1 ∧ u.2.1 + 1 = v.2.1) ∨ (u.1.1 + 1 = v.1.1 ∧ u.2 = Fin.last kmax)) := by rfl
@[simp, grind =] lemma serialDep_iff {N kmax : ℕ} {u v : TaskNode N kmax} :
    SerialDep N kmax u v ↔
      (u.1 = v.1 ∧ u.2.1 + 1 = v.2.1) ∨ (u.1.1 + 1 = v.1.1 ∧ u.2 = Fin.last kmax) := by rfl

/-- Canonical sequential schedule `n * (kmax + 1) + k` for `SerialDep`. -/
def serialSchedule {N kmax : ℕ} (u : TaskNode N kmax) : ℕ := u.1.1 * (kmax + 1) + u.2.1
lemma serialSchedule_def {N kmax : ℕ} (u : TaskNode N kmax) :
    serialSchedule u = u.1.1 * (kmax + 1) + u.2.1 := by rfl
@[simp, grind =] lemma serialSchedule_apply {N kmax : ℕ} (u : TaskNode N kmax) :
    serialSchedule u = u.1.1 * (kmax + 1) + u.2.1 := by rfl

/-- `serialSchedule` is causal for `SerialDep`. -/
theorem isCausalSchedule_serialSchedule {N kmax : ℕ} :
    IsCausalSchedule (SerialDep N kmax) serialSchedule := by
  rintro ⟨n₁, k₁⟩ ⟨n₂, k₂⟩ (⟨hn, hk⟩ | ⟨hn, hk⟩) <;> dsimp only at hn hk
  · subst hn; simp only [serialSchedule_apply]; omega
  · subst hk; simp only [serialSchedule_apply, Fin.val_last]
    have hmul : n₂.1 * (kmax + 1) = n₁.1 * (kmax + 1) + (kmax + 1) := by rw [← hn, Nat.succ_mul]
    omega

/-- `serialSchedule` is injective, precluding any concurrent task execution under it. -/
theorem serialSchedule_injective {N kmax : ℕ} :
    Function.Injective (serialSchedule (N := N) (kmax := kmax)) := by
  rintro ⟨n₁, k₁⟩ ⟨n₂, k₂⟩ h
  simp only [serialSchedule_apply] at h
  have hk₁ := k₁.isLt; have hk₂ := k₂.isLt
  have hn : n₁.1 = n₂.1 := by nlinarith
  rw [hn] at h
  exact Prod.ext (Fin.ext hn) (Fin.ext (by dsimp only; omega))

/-- Every causal schedule `σ` for `SerialDep N kmax` satisfies `serialSchedule u ≤ σ u`. -/
theorem serialSchedule_le_of_causal {N kmax : ℕ} {σ : TaskNode N kmax → ℕ}
    (hσ : IsCausalSchedule (SerialDep N kmax) σ) (u : TaskNode N kmax) :
    serialSchedule u ≤ σ u := by
  suffices ∀ s : ℕ, ∀ v : TaskNode N kmax, serialSchedule v = s → s ≤ σ v from this _ u rfl
  intro s; induction s with
  | zero => intro _ _; omega
  | succ s ih =>
    rintro ⟨n, k⟩ hs; simp only [serialSchedule_apply] at hs
    by_cases hk0 : k.1 = 0
    · have hn0 : 0 < n.1 := by by_contra h0; simp [Nat.eq_zero_of_not_pos h0, hk0] at hs
      let u' : TaskNode N kmax := (⟨n.1 - 1, by omega⟩, Fin.last kmax)
      have hmul : n.1 * (kmax + 1) = (n.1 - 1) * (kmax + 1) + (kmax + 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hn0, Nat.succ_mul]
      have hlt := hσ u' (n, k) (Or.inr ⟨by dsimp [u']; omega, rfl⟩)
      have := ih u' (by simp only [serialSchedule_apply, u', Fin.val_last]; omega); omega
    · let u' : TaskNode N kmax := (n, ⟨k.1 - 1, by omega⟩)
      have hlt := hσ u' (n, k) (Or.inl ⟨rfl, by dsimp [u']; omega⟩)
      have := ih u' (by simp only [serialSchedule_apply, u']; omega); omega

/-- Serial critical-path lower bound (`0 < N`):
`N * (kmax + 1) - 1 ≤ σ (⟨N - 1, _⟩, Fin.last kmax)`. -/
theorem serialSchedule_lower_bound_of_causal {N kmax : ℕ} (hN : 0 < N)
    {σ : TaskNode N kmax → ℕ} (hσ : IsCausalSchedule (SerialDep N kmax) σ) :
    N * (kmax + 1) - 1 ≤ σ (⟨N - 1, by omega⟩, Fin.last kmax) := by
  have h := serialSchedule_le_of_causal hσ (⟨N - 1, by omega⟩, Fin.last kmax)
  have hmul : N * (kmax + 1) = (N - 1) * (kmax + 1) + (kmax + 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hN, Nat.succ_mul]
  simp only [serialSchedule_apply, Fin.val_last] at h; omega

/-- Direct dependency relation of `LO-Parallel` (`\eqref{eq:lo-parallel}`, Figure 1 right). -/
def LODep (N kmax : ℕ) (u v : TaskNode N kmax) : Prop :=
  (u.1 = v.1 ∧ u.2.1 + 1 = v.2.1) ∨ (u.1.1 + 1 = v.1.1 ∧ u.2 = v.2)
lemma loDep_def (N kmax : ℕ) (u v : TaskNode N kmax) :
    LODep N kmax u v = ((u.1 = v.1 ∧ u.2.1 + 1 = v.2.1) ∨ (u.1.1 + 1 = v.1.1 ∧ u.2 = v.2)) := by
  rfl
@[simp, grind =] lemma loDep_iff {N kmax : ℕ} {u v : TaskNode N kmax} :
    LODep N kmax u v ↔ (u.1 = v.1 ∧ u.2.1 + 1 = v.2.1) ∨ (u.1.1 + 1 = v.1.1 ∧ u.2 = v.2) := by rfl

/-! ### `HO-Parallel` Pipelined Schedule, Processor Pairing, and Speedup -/

/-- Zero-indexed causal pipelined cycle schedule `2 * n + k` for `HO-Parallel` realizing the
`2 * N + kmax - 1` cycle count in `\eqref{eq:alg1-scaling}` (`sec_parallel.tex:36-41`). -/
def hoSchedule {N kmax : ℕ} (u : TaskNode N kmax) : ℕ := 2 * u.1.1 + u.2.1
lemma hoSchedule_def {N kmax : ℕ} (u : TaskNode N kmax) :
    hoSchedule u = 2 * u.1.1 + u.2.1 := by rfl
@[simp, grind =] lemma hoSchedule_apply {N kmax : ℕ} (u : TaskNode N kmax) :
    hoSchedule u = 2 * u.1.1 + u.2.1 := by rfl

/-- Paired processor assignment `⌊k / 2⌋` for `HO-Parallel` (`sec_parallel.tex:14`). -/
def hoProc {N kmax : ℕ} (u : TaskNode N kmax) : ℕ := u.2.1 / 2
lemma hoProc_def {N kmax : ℕ} (u : TaskNode N kmax) : hoProc u = u.2.1 / 2 := by rfl
@[simp, grind =] lemma hoProc_apply {N kmax : ℕ} (u : TaskNode N kmax) :
    hoProc u = u.2.1 / 2 := by rfl

/-- `hoSchedule` is causal for `HODep`. -/
theorem isCausalSchedule_hoSchedule {N kmax : ℕ} :
    IsCausalSchedule (HODep N kmax) hoSchedule := by
  rintro ⟨n₁, k₁⟩ ⟨n₂, k₂⟩ (⟨hn, hk⟩ | ⟨hn, hk⟩) <;> dsimp only at hn hk
  · subst hn; simp only [hoSchedule_apply]; omega
  · simp only [hoSchedule_apply]; split_ifs at hk <;> omega

/-- Conflict-freedom of `(hoSchedule, hoProc)` on distinct tasks sharing a processor. -/
theorem hoSchedule_conflict_free {N kmax : ℕ} {u v : TaskNode N kmax}
    (huv : u ≠ v) (hp : hoProc u = hoProc v) : hoSchedule u ≠ hoSchedule v := fun hs ↦ by
  simp only [hoProc_apply, hoSchedule_apply] at hp hs
  exact huv (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))

/-- Cross-processor `HODep` edges connect only adjacent paired processors (`|p_u - p_v| = 1`). -/
theorem hoProc_adj_of_hoDep {N kmax : ℕ} {u v : TaskNode N kmax}
    (hdep : HODep N kmax u v) (hne : hoProc u ≠ hoProc v) :
    hoProc v = hoProc u + 1 ∨ hoProc u = hoProc v + 1 := by
  simp only [hoProc_apply] at hne ⊢
  rcases hdep with ⟨_, hk⟩ | ⟨_, hk⟩; · omega
  split_ifs at hk <;> omega

/-- Terminal 0-indexed cycle `2 * N + kmax - 2` of `hoSchedule` (`0 < N`). -/
theorem hoSchedule_max_eq {N kmax : ℕ} (hN : 0 < N) :
    hoSchedule (N := N) (kmax := kmax) (⟨N - 1, by omega⟩, Fin.last kmax) =
      2 * N + kmax - 2 := by simp only [hoSchedule_apply, Fin.val_last]; omega

/-- Upper bound `hoSchedule u ≤ 2 * N + kmax - 2` (`0 < N`). -/
theorem hoSchedule_le_max {N kmax : ℕ} (hN : 0 < N) (u : TaskNode N kmax) :
    hoSchedule u ≤ 2 * N + kmax - 2 := by
  have hn := u.1.isLt; have hk := u.2.isLt; simp only [hoSchedule_apply]; omega

/-- Cycle count for the Figure 1 left parameters (`N = 4, kmax = 5`): `\eqref{eq:alg1-scaling}`
and the exact 1-indexed schedule `hoSchedule u + 1 = 2 * n + k + 1` drawn in
`parallel_highorder.pdf` (spanning `1..12`) give `2 * 4 + 5 - 1 = 12` causal cycles. -/
theorem hoSchedule_fig1_cycles :
    (Finset.Iic (hoSchedule (N := 4) (kmax := 5) (⟨3, by omega⟩, Fin.last 5))).card = 12 := by
  simp [hoSchedule_apply]

/-- Critical-path makespan lower bound for `HODep` (`0 < N`, `2 ≤ kmax`): ANY causal schedule `σ`
for `HODep N kmax` satisfies `2 * N + kmax - 2 ≤ σ (⟨N - 1, _⟩, Fin.last kmax)`. -/
theorem hoSchedule_lower_bound_of_causal {N kmax : ℕ} (hN : 0 < N) (hkmax : 2 ≤ kmax)
    {σ : TaskNode N kmax → ℕ} (hσ : IsCausalSchedule (HODep N kmax) σ) :
    2 * N + kmax - 2 ≤ σ (⟨N - 1, by omega⟩, Fin.last kmax) := by
  have hspine : ∀ n : ℕ, ∀ hn : n < N, 2 * n + 2 ≤ σ (⟨n, hn⟩, ⟨2, by omega⟩) := by
    intro n; induction n with
    | zero =>
      intro hn
      have h01 := hσ (⟨0, hn⟩, ⟨0, by omega⟩) (⟨0, hn⟩, ⟨1, by omega⟩) (Or.inl ⟨rfl, rfl⟩)
      have h12 := hσ (⟨0, hn⟩, ⟨1, by omega⟩) (⟨0, hn⟩, ⟨2, by omega⟩) (Or.inl ⟨rfl, rfl⟩); omega
    | succ n ih =>
      intro hn; have hprev := ih (by omega)
      have hlt1 := hσ (⟨n, by omega⟩, ⟨2, by omega⟩) (⟨n + 1, hn⟩, ⟨1, by omega⟩)
        (Or.inr ⟨rfl, by simp [Nat.min_eq_left hkmax]⟩)
      have hlt2 := hσ (⟨n + 1, hn⟩, ⟨1, by omega⟩) (⟨n + 1, hn⟩, ⟨2, by omega⟩) (Or.inl ⟨rfl, rfl⟩)
      omega
  have htail : ∀ j : ℕ, ∀ hj : j + 2 ≤ kmax,
      2 * N + j ≤ σ (⟨N - 1, by omega⟩, ⟨j + 2, by omega⟩) := by
    intro j; induction j with
    | zero =>
      intro _; have h := hspine (N - 1) (by omega)
      have h2 : (⟨0 + 2, by omega⟩ : Fin (kmax + 1)) = ⟨2, by omega⟩ := by ext; simp
      rw [h2]; omega
    | succ j ih =>
      intro hj; have hprev := ih (by omega)
      have hlt := hσ (⟨N - 1, by omega⟩, ⟨j + 2, by omega⟩)
        (⟨N - 1, by omega⟩, ⟨j + 1 + 2, by omega⟩) (Or.inl ⟨rfl, rfl⟩); omega
  have hlast := htail (kmax - 2) (by omega)
  have hfin : (⟨kmax - 2 + 2, by omega⟩ : Fin (kmax + 1)) = Fin.last kmax := by ext; simp; omega
  rw [hfin] at hlast; omega

/-- Exact 1-indexed causal, processor-conflict-free pipelined schedule `hoSchedule u + 1` for
`HO-Parallel`, matching the circle labels `2 * n + k + 1` drawn in `parallel_highorder.pdf`
(spanning `1..12` at `N = 4, kmax = 5`) and the cycle count `2 * N + kmax - 1` in
`\eqref{eq:alg1-scaling}`. -/
theorem fig1_ho_schedule {N kmax : ℕ} (hN : 0 < N) :
    let σ : TaskNode N kmax → ℕ := fun u ↦ hoSchedule u + 1
    IsCausalSchedule (HODep N kmax) σ ∧
      (∀ u v : TaskNode N kmax, u ≠ v → hoProc u = hoProc v → σ u ≠ σ v) ∧
      (∀ u : TaskNode N kmax, 1 ≤ σ u) ∧
      (∀ u : TaskNode N kmax, σ u ≤ 2 * N + kmax - 1) ∧
      σ (⟨N - 1, by omega⟩, Fin.last kmax) = 2 * N + kmax - 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u v hdep
    exact Nat.add_lt_add_right (isCausalSchedule_hoSchedule u v hdep) 1
  · intro u v huv hp hEq
    exact hoSchedule_conflict_free huv hp (Nat.add_right_cancel hEq)
  · intro u; exact Nat.succ_le_succ (Nat.zero_le _)
  · intro u
    have hle := hoSchedule_le_max hN u
    dsimp only; omega
  · have hmax := hoSchedule_max_eq (kmax := kmax) hN
    dsimp only; omega

/-- Sharp 1-indexed critical-path lower bound for `HODep 4 5` (`N = 4, kmax = 5`): any 1-indexed
causal schedule requires at least `12` cycles, matching the `1..12` labels in
`parallel_highorder.pdf`. -/
theorem fig1_ho_min_twelve_cycles {σ : TaskNode 4 5 → ℕ}
    (hσ : IsCausalSchedule (HODep 4 5) σ) (hone : ∀ u : TaskNode 4 5, 1 ≤ σ u) :
    12 ≤ σ (⟨3, by omega⟩, Fin.last 5) := by
  have hσ' : IsCausalSchedule (HODep 4 5) (fun u ↦ σ u - 1) := fun u v hdep ↦ by
    have hlt := hσ u v hdep; have hu := hone u; dsimp only; omega
  have hlb : 11 ≤ σ (⟨3, by omega⟩, Fin.last 5) - 1 :=
    hoSchedule_lower_bound_of_causal (N := 4) (kmax := 5) (by omega) (by omega) hσ'
  omega

/-- Processor-paired lower bound at `kmax = 1` (`0 < N`): any causal schedule `σ` for `HODep N 1`
conflict-free on `hoProc` satisfies `2 * N - 1 ≤ σ (⟨N - 1, _⟩, Fin.last 1)`. -/
theorem hoSchedule_lower_bound_one_of_conflict_free {N : ℕ} (hN : 0 < N)
    {σ : TaskNode N 1 → ℕ} (hσ : IsCausalSchedule (HODep N 1) σ)
    (hcf : ∀ u v : TaskNode N 1, u ≠ v → hoProc u = hoProc v → σ u ≠ σ v) :
    2 * N - 1 ≤ σ (⟨N - 1, by omega⟩, Fin.last 1) := by
  have hinj : Function.Injective σ := fun u v huv ↦ by
    by_contra hne
    exact hcf u v hne (by have := u.2.isLt; have := v.2.isLt; simp only [hoProc_apply]; omega) huv
  have hchain : ∀ m : ℕ, ∀ hm : m < N,
      σ (⟨m, hm⟩, Fin.last 1) ≤ σ (⟨N - 1, by omega⟩, Fin.last 1) := by
    intro m hm; obtain ⟨d, hd⟩ : ∃ d : ℕ, m + d = N - 1 := ⟨N - 1 - m, by omega⟩
    induction d generalizing m with
    | zero =>
      have hm_eq : (⟨m, hm⟩ : Fin N) = ⟨N - 1, by omega⟩ := by ext; omega
      simp [hm_eq]
    | succ d ih =>
      exact (hσ (⟨m, hm⟩, Fin.last 1) (⟨m + 1, by omega⟩, Fin.last 1)
        (Or.inr ⟨rfl, by simp⟩)).le.trans (ih (m + 1) (by omega) (by omega))
  have hsub : Finset.univ.image σ ⊆ Finset.Iic (σ (⟨N - 1, by omega⟩, Fin.last 1)) := by
    intro c hc; rcases Finset.mem_image.mp hc with ⟨⟨n, k⟩, _, rfl⟩
    rw [Finset.mem_Iic]; fin_cases k
    · exact (hσ (n, 0) (n, Fin.last 1) (Or.inl ⟨rfl, rfl⟩)).le.trans (hchain n.1 n.isLt)
    · exact hchain n.1 n.isLt
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, Nat.card_Iic] at hcard; omega

/-- Theoretical `HO-Parallel` speedup `(N * (kmax + 1)) / (2 * N + kmax - 1)`
(`\eqref{eq:alg1-scaling}`). -/
noncomputable def hoSpeedup (kmax N : ℕ) : ℝ :=
  ((N : ℝ) * ((kmax : ℝ) + 1)) / (2 * (N : ℝ) + (kmax : ℝ) - 1)
lemma hoSpeedup_def (kmax N : ℕ) :
    hoSpeedup kmax N = ((N : ℝ) * ((kmax : ℝ) + 1)) / (2 * (N : ℝ) + (kmax : ℝ) - 1) := by rfl
@[simp, grind =] lemma hoSpeedup_apply (kmax N : ℕ) :
    hoSpeedup kmax N = ((N : ℝ) * ((kmax : ℝ) + 1)) / (2 * (N : ℝ) + (kmax : ℝ) - 1) := by rfl

private lemma tendsto_nat_mul_div_linear (a c d : ℝ) (hc : c ≠ 0) :
    Filter.Tendsto (fun N : ℕ ↦ ((N : ℝ) * a) / (c * (N : ℝ) + d))
      Filter.atTop (nhds (a / c)) := by
  have hden : Filter.Tendsto (fun N : ℕ ↦ c + d / (N : ℝ)) Filter.atTop (nhds c) := by
    simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat d)
  have hq : Filter.Tendsto (fun N : ℕ ↦ a / (c + d / (N : ℝ))) Filter.atTop (nhds (a / c)) :=
    tendsto_const_nhds.div hden hc
  refine hq.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

/-- Asymptotic `HO-Parallel` speedup limit `hoSpeedup kmax N → (kmax + 1) / 2` as `N → ∞`
(`\eqref{eq:alg1-scaling}`). -/
theorem tendsto_hoSpeedup (kmax : ℕ) :
    Filter.Tendsto (hoSpeedup kmax) Filter.atTop (nhds (((kmax : ℝ) + 1) / 2)) :=
  (tendsto_nat_mul_div_linear ((kmax : ℝ) + 1) 2 ((kmax : ℝ) - 1) two_ne_zero).congr fun N ↦ by
    simp only [hoSpeedup_apply]; ring_nf

/-! ### `LO-Parallel` Method (`\eqref{eq:lo-parallel}`), Well-Posedness, Schedule, and Speedup -/

section LOParallelMethod
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Single-step predicate for `LO-Parallel` (`\eqref{eq:lo-parallel}`, `sec_parallel.tex:47-58`). -/
def IsLOHBPCStep {M : ℕ} (ode : SplitODE E) (T : TwoDerivativeButcherTableau (M + 1))
    (kmax : ℕ) (dt : ℝ) (wPrevLast : Fin (kmax + 1) → E)
    (W : Fin (kmax + 1) → Fin (M + 1) → E) : Prop :=
  IsHBPCPredict ode T dt (wPrevLast 0) (W 0) ∧
    ∀ m : Fin kmax, IsHBPCCorrect ode T dt (W m.castSucc) (wPrevLast m.succ) (W m.succ)
lemma isLOHBPCStep_def {M : ℕ} (ode : SplitODE E) (T : TwoDerivativeButcherTableau (M + 1))
    (kmax : ℕ) (dt : ℝ) (wPrevLast : Fin (kmax + 1) → E)
    (W : Fin (kmax + 1) → Fin (M + 1) → E) :
    IsLOHBPCStep ode T kmax dt wPrevLast W = (IsHBPCPredict ode T dt (wPrevLast 0) (W 0) ∧
      ∀ m : Fin kmax, IsHBPCCorrect ode T dt (W m.castSucc) (wPrevLast m.succ) (W m.succ)) := by rfl
@[simp, grind =] lemma isLOHBPCStep_iff {M : ℕ} {ode : SplitODE E}
    {T : TwoDerivativeButcherTableau (M + 1)} {kmax : ℕ} {dt : ℝ}
    {wPrevLast : Fin (kmax + 1) → E} {W : Fin (kmax + 1) → Fin (M + 1) → E} :
    IsLOHBPCStep ode T kmax dt wPrevLast W ↔ IsHBPCPredict ode T dt (wPrevLast 0) (W 0) ∧
      ∀ m : Fin kmax, IsHBPCCorrect ode T dt (W m.castSucc) (wPrevLast m.succ) (W m.succ) := by rfl

/-- Multi-step trajectory predicate for `LO-Parallel` (`\eqref{eq:lo-parallel}`). -/
def IsLOHBPCTrajectory {M : ℕ} (ode : SplitODE E) (T : TwoDerivativeButcherTableau (M + 1))
    (kmax : ℕ) (dt : ℝ) (sol : ℕ → Fin (kmax + 1) → Fin (M + 1) → E) : Prop :=
  sol 0 = (fun _ _ ↦ ode.w0) ∧
    ∀ n : ℕ, IsLOHBPCStep ode T kmax dt (fun k ↦ sol n k (Fin.last M)) (sol (n + 1))
lemma isLOHBPCTrajectory_def {M : ℕ} (ode : SplitODE E) (T : TwoDerivativeButcherTableau (M + 1))
    (kmax : ℕ) (dt : ℝ) (sol : ℕ → Fin (kmax + 1) → Fin (M + 1) → E) :
    IsLOHBPCTrajectory ode T kmax dt sol = (sol 0 = (fun _ _ ↦ ode.w0) ∧
      ∀ n : ℕ, IsLOHBPCStep ode T kmax dt (fun k ↦ sol n k (Fin.last M)) (sol (n + 1))) := by rfl
@[simp, grind =] lemma isLOHBPCTrajectory_iff {M : ℕ} {ode : SplitODE E}
    {T : TwoDerivativeButcherTableau (M + 1)} {kmax : ℕ} {dt : ℝ}
    {sol : ℕ → Fin (kmax + 1) → Fin (M + 1) → E} :
    IsLOHBPCTrajectory ode T kmax dt sol ↔ sol 0 = (fun _ _ ↦ ode.w0) ∧
      ∀ n : ℕ, IsLOHBPCStep ode T kmax dt (fun k ↦ sol n k (Fin.last M)) (sol (n + 1)) := by rfl

section Complete
variable [CompleteSpace E] {M : ℕ} (ode : SplitODE E)
  (T : TwoDerivativeButcherTableau (M + 1)) (dt : ℝ) {L_I L_dI : ℝ≥0}
  (hI : LipschitzWith L_I ode.phiI) (hdI : LipschitzWith L_dI ode.dPhii)
  (hT : T.IsInUnitInterval) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
  (hdt : |dt| * ↑L_I + |dt| ^ 2 / 2 * ↑L_dI ≤ θ)

/-- Constructive Banach fixed-point single-step solver for `LO-Parallel`. -/
noncomputable def loStepSol (kmax : ℕ) (wPrev : Fin (kmax + 1) → E)
    (k : Fin (kmax + 1)) : Fin (M + 1) → E :=
  Nat.rec (hbpcPredictStage ode T dt hI hdI hT hθ hdt (wPrev 0))
    (fun m prev ↦ if hm : m < kmax then
      hbpcCorrectStage ode T dt hI hdI hθ hdt prev (wPrev ⟨m + 1, Nat.succ_lt_succ hm⟩) else prev)
    k.1
@[simp, grind =] lemma loStepSol_zero (kmax : ℕ) (wPrev : Fin (kmax + 1) → E) :
    loStepSol ode T dt hI hdI hT hθ hdt kmax wPrev 0 =
      hbpcPredictStage ode T dt hI hdI hT hθ hdt (wPrev 0) := by rfl
@[simp, grind =] lemma loStepSol_succ (kmax : ℕ) (wPrev : Fin (kmax + 1) → E) (m : Fin kmax) :
    loStepSol ode T dt hI hdI hT hθ hdt kmax wPrev m.succ =
      hbpcCorrectStage ode T dt hI hdI hθ hdt
        (loStepSol ode T dt hI hdI hT hθ hdt kmax wPrev m.castSucc) (wPrev m.succ) := by
  simp only [loStepSol, Fin.val_succ, m.isLt, ↓reduceDIte]; rfl

/-- `loStepSol` satisfies `IsLOHBPCStep`. -/
theorem isLOHBPCStep_loStepSol (kmax : ℕ) (wPrev : Fin (kmax + 1) → E) :
    IsLOHBPCStep ode T kmax dt wPrev (loStepSol ode T dt hI hdI hT hθ hdt kmax wPrev) :=
  ⟨isHBPCPredict_hbpcPredictStage ode T dt hI hdI hT hθ hdt (wPrev 0), fun m ↦ by
    rw [loStepSol_succ]; exact isHBPCCorrect_hbpcCorrectStage ode T dt hI hdI hθ hdt _ _⟩

/-- Uniqueness of `IsLOHBPCStep` solutions under the contraction condition. -/
theorem eq_loStepSol_of_isLOHBPCStep {kmax : ℕ} {wPrev : Fin (kmax + 1) → E}
    {W : Fin (kmax + 1) → Fin (M + 1) → E} (hW : IsLOHBPCStep ode T kmax dt wPrev W) :
    W = loStepSol ode T dt hI hdI hT hθ hdt kmax wPrev := by
  rw [isLOHBPCStep_iff] at hW; refine funext fun k ↦ ?_
  induction k using Fin.induction with
  | zero => rw [loStepSol_zero]; exact eq_hbpcPredictStage_of_isHBPCPredict hI hdI hT hθ hdt hW.1
  | succ m ih =>
    rw [loStepSol_succ]; have hm := hW.2 m; rw [ih] at hm
    exact eq_hbpcCorrectStage_of_isHBPCCorrect hI hdI hθ hdt hm

include hI hdI hT hθ hdt in
/-- Existence and uniqueness (`∃!`) of single-step solutions of `LO-Parallel` on a Banach space. -/
theorem existsUnique_isLOHBPCStep (kmax : ℕ) (wPrev : Fin (kmax + 1) → E) :
    ∃! W : Fin (kmax + 1) → Fin (M + 1) → E, IsLOHBPCStep ode T kmax dt wPrev W :=
  ⟨loStepSol ode T dt hI hdI hT hθ hdt kmax wPrev,
    isLOHBPCStep_loStepSol ode T dt hI hdI hT hθ hdt kmax wPrev,
    fun _ hW ↦ eq_loStepSol_of_isLOHBPCStep ode T dt hI hdI hT hθ hdt hW⟩

/-- Constructive Banach fixed-point multi-step trajectory for `LO-Parallel`. -/
noncomputable def loTraj (kmax : ℕ) : ℕ → Fin (kmax + 1) → Fin (M + 1) → E
  | 0 => fun _ _ ↦ ode.w0
  | n + 1 => loStepSol ode T dt hI hdI hT hθ hdt kmax (fun k ↦ loTraj kmax n k (Fin.last M))
lemma loTraj_zero (kmax : ℕ) : loTraj ode T dt hI hdI hT hθ hdt kmax 0 = fun _ _ ↦ ode.w0 := by
  rfl
@[simp, grind =] lemma loTraj_zero_apply (kmax : ℕ) (k : Fin (kmax + 1)) (l : Fin (M + 1)) :
    loTraj ode T dt hI hdI hT hθ hdt kmax 0 k l = ode.w0 := by rfl
@[simp, grind =] lemma loTraj_succ (kmax n : ℕ) :
    loTraj ode T dt hI hdI hT hθ hdt kmax (n + 1) =
      loStepSol ode T dt hI hdI hT hθ hdt kmax
        (fun k ↦ loTraj ode T dt hI hdI hT hθ hdt kmax n k (Fin.last M)) := by rfl

/-- `loTraj` satisfies `IsLOHBPCTrajectory`. -/
theorem isLOHBPCTrajectory_loTraj (kmax : ℕ) :
    IsLOHBPCTrajectory ode T kmax dt (loTraj ode T dt hI hdI hT hθ hdt kmax) :=
  ⟨(by rfl), fun _ ↦ isLOHBPCStep_loStepSol ode T dt hI hdI hT hθ hdt kmax _⟩

/-- Uniqueness of `IsLOHBPCTrajectory` solutions under the contraction condition. -/
theorem eq_loTraj_of_isLOHBPCTrajectory {kmax : ℕ}
    {sol : ℕ → Fin (kmax + 1) → Fin (M + 1) → E} (hsol : IsLOHBPCTrajectory ode T kmax dt sol) :
    sol = loTraj ode T dt hI hdI hT hθ hdt kmax := by
  rw [isLOHBPCTrajectory_iff] at hsol; refine funext fun n ↦ ?_
  induction n with
  | zero => rw [hsol.1, loTraj_zero]
  | succ n ih =>
    have hn := hsol.2 n; rw [ih] at hn; rw [loTraj_succ]
    exact eq_loStepSol_of_isLOHBPCStep ode T dt hI hdI hT hθ hdt hn

include hI hdI hT hθ hdt in
/-- Existence and uniqueness (`∃!`) of global `LO-Parallel` trajectories on a Banach space. -/
theorem existsUnique_isLOHBPCTrajectory (kmax : ℕ) :
    ∃! sol : ℕ → Fin (kmax + 1) → Fin (M + 1) → E, IsLOHBPCTrajectory ode T kmax dt sol :=
  ⟨loTraj ode T dt hI hdI hT hθ hdt kmax,
    isLOHBPCTrajectory_loTraj ode T dt hI hdI hT hθ hdt kmax,
    fun _ hsol ↦ eq_loTraj_of_isLOHBPCTrajectory ode T dt hI hdI hT hθ hdt hsol⟩

/-- Final-stage readout `w^n` at time node `t^n` of the `LO-Parallel` solver. -/
noncomputable def loApprox (kmax n : ℕ) : E :=
  loTraj ode T dt hI hdI hT hθ hdt kmax n (Fin.last kmax) (Fin.last M)
lemma loApprox_def (kmax n : ℕ) :
    loApprox ode T dt hI hdI hT hθ hdt kmax n =
      loTraj ode T dt hI hdI hT hθ hdt kmax n (Fin.last kmax) (Fin.last M) := by rfl
@[simp, grind =] lemma loApprox_zero (kmax : ℕ) :
    loApprox ode T dt hI hdI hT hθ hdt kmax 0 = ode.w0 := by rfl

end Complete
end LOParallelMethod

/-- Zero-indexed pipelined cycle schedule `n + k` for `LO-Parallel` (Figure 1 right). -/
def loSchedule {N kmax : ℕ} (u : TaskNode N kmax) : ℕ := u.1.1 + u.2.1
lemma loSchedule_def {N kmax : ℕ} (u : TaskNode N kmax) : loSchedule u = u.1.1 + u.2.1 := by rfl
@[simp, grind =] lemma loSchedule_apply {N kmax : ℕ} (u : TaskNode N kmax) :
    loSchedule u = u.1.1 + u.2.1 := by rfl

/-- Dedicated per-iterate processor assignment `k` for `LO-Parallel` (`sec_parallel.tex:47`). -/
def loProc {N kmax : ℕ} (u : TaskNode N kmax) : ℕ := u.2.1
lemma loProc_def {N kmax : ℕ} (u : TaskNode N kmax) : loProc u = u.2.1 := by rfl
@[simp, grind =] lemma loProc_apply {N kmax : ℕ} (u : TaskNode N kmax) : loProc u = u.2.1 := by rfl

/-- `loSchedule` is causal for `LODep`. -/
theorem isCausalSchedule_loSchedule {N kmax : ℕ} :
    IsCausalSchedule (LODep N kmax) loSchedule := by
  rintro ⟨n₁, k₁⟩ ⟨n₂, k₂⟩ (⟨hn, hk⟩ | ⟨hn, hk⟩) <;> dsimp only at hn hk
  · subst hn; simp only [loSchedule_apply]; omega
  · subst hk; simp only [loSchedule_apply]; omega

/-- Conflict-freedom of `(loSchedule, loProc)` on distinct tasks sharing processor `k`. -/
theorem loSchedule_conflict_free {N kmax : ℕ} {u v : TaskNode N kmax}
    (huv : u ≠ v) (hp : loProc u = loProc v) : loSchedule u ≠ loSchedule v := fun hs ↦ by
  simp only [loProc_apply, loSchedule_apply] at hp hs
  exact huv (Prod.ext (Fin.ext (by omega)) (Fin.ext hp))

/-- Unidirectional inter-processor communication in `LO-Parallel` (Figure 1 right). -/
theorem loProc_succ_of_loDep {N kmax : ℕ} {u v : TaskNode N kmax}
    (hdep : LODep N kmax u v) (hne : loProc u ≠ loProc v) : loProc v = loProc u + 1 := by
  simp only [loProc_apply] at hne ⊢
  rcases hdep with ⟨_, hk⟩ | ⟨_, hk⟩; · omega
  exact absurd (congr_arg Fin.val hk) hne

/-- Terminal cycle index `N + kmax - 1` of `loSchedule` (`0 < N`, giving `N + kmax` cycles, e.g.
`4 + 5 = 9` in Figure 1 right). -/
theorem loSchedule_max_eq {N kmax : ℕ} (hN : 0 < N) :
    loSchedule (N := N) (kmax := kmax) (⟨N - 1, by omega⟩, Fin.last kmax) = N + kmax - 1 := by
  simp only [loSchedule_apply, Fin.val_last]; omega

/-- Every task node in `TaskNode N kmax` (`0 < N`) completes at or before `N + kmax - 1`. -/
theorem loSchedule_le_max {N kmax : ℕ} (hN : 0 < N) (u : TaskNode N kmax) :
    loSchedule u ≤ N + kmax - 1 := by
  have hn := u.1.isLt; have hk := u.2.isLt; simp only [loSchedule_apply]; omega

/-- Critical-path optimality of `loSchedule`: any causal schedule `σ` for `LODep N kmax` satisfies
`loSchedule u ≤ σ u` at every task node `u`. -/
theorem loSchedule_le_of_causal {N kmax : ℕ} {σ : TaskNode N kmax → ℕ}
    (hσ : IsCausalSchedule (LODep N kmax) σ) (u : TaskNode N kmax) :
    loSchedule u ≤ σ u := by
  suffices ∀ s : ℕ, ∀ v : TaskNode N kmax, loSchedule v = s → s ≤ σ v from this _ u rfl
  intro s; induction s with
  | zero => intro _ _; omega
  | succ s ih =>
    rintro ⟨n, k⟩ hs; simp only [loSchedule_apply] at hs
    by_cases hk0 : k.1 = 0
    · let u' : TaskNode N kmax := (⟨n.1 - 1, by omega⟩, k)
      have hlt := hσ u' (n, k) (Or.inr ⟨by dsimp [u']; omega, rfl⟩)
      have := ih u' (by simp only [loSchedule_apply, u']; omega); omega
    · let u' : TaskNode N kmax := (n, ⟨k.1 - 1, by omega⟩)
      have hlt := hσ u' (n, k) (Or.inl ⟨rfl, by dsimp [u']; omega⟩)
      have := ih u' (by simp only [loSchedule_apply, u']; omega); omega

/-- Makespan lower bound for `LODep` (`0 < N`): `N + kmax - 1 ≤ σ (⟨N - 1, _⟩, Fin.last kmax)`. -/
theorem loSchedule_lower_bound_of_causal {N kmax : ℕ} (hN : 0 < N)
    {σ : TaskNode N kmax → ℕ} (hσ : IsCausalSchedule (LODep N kmax) σ) :
    N + kmax - 1 ≤ σ (⟨N - 1, by omega⟩, Fin.last kmax) := by
  have h := loSchedule_le_of_causal hσ (⟨N - 1, by omega⟩, Fin.last kmax)
  rw [loSchedule_max_eq hN] at h; exact h

/-- Exact pipelined speedup `(N * (kmax + 1)) / (N + kmax)` of `loSchedule` (Figure 1 right). -/
noncomputable def loSpeedupExact (kmax N : ℕ) : ℝ :=
  ((N : ℝ) * ((kmax : ℝ) + 1)) / ((N : ℝ) + (kmax : ℝ))
lemma loSpeedupExact_def (kmax N : ℕ) :
    loSpeedupExact kmax N = ((N : ℝ) * ((kmax : ℝ) + 1)) / ((N : ℝ) + (kmax : ℝ)) := by rfl
@[simp, grind =] lemma loSpeedupExact_apply (kmax N : ℕ) :
    loSpeedupExact kmax N = ((N : ℝ) * ((kmax : ℝ) + 1)) / ((N : ℝ) + (kmax : ℝ)) := by rfl

/-- Asymptotic limit `loSpeedupExact kmax N → kmax + 1` as `N → ∞`. -/
theorem tendsto_loSpeedupExact (kmax : ℕ) :
    Filter.Tendsto (loSpeedupExact kmax) Filter.atTop (nhds ((kmax : ℝ) + 1)) := by
  have h := tendsto_nat_mul_div_linear ((kmax : ℝ) + 1) 1 (kmax : ℝ) one_ne_zero
  rw [div_one] at h; exact h.congr fun N ↦ by simp [loSpeedupExact_apply]

/-- Startup-lagged `LO-Parallel` speedup `(N * (kmax + 1)) / (N + (kmax + 1))`
(`sec_parallel.tex:62`). -/
noncomputable def loSpeedupPaper (kmax N : ℕ) : ℝ :=
  ((N : ℝ) * ((kmax : ℝ) + 1)) / ((N : ℝ) + ((kmax : ℝ) + 1))
lemma loSpeedupPaper_def (kmax N : ℕ) :
    loSpeedupPaper kmax N =
      ((N : ℝ) * ((kmax : ℝ) + 1)) / ((N : ℝ) + ((kmax : ℝ) + 1)) := by rfl
@[simp, grind =] lemma loSpeedupPaper_apply (kmax N : ℕ) :
    loSpeedupPaper kmax N =
      ((N : ℝ) * ((kmax : ℝ) + 1)) / ((N : ℝ) + ((kmax : ℝ) + 1)) := by rfl

/-- Asymptotic limit `loSpeedupPaper kmax N → kmax + 1` as `N → ∞` (`sec_parallel.tex:62`). -/
theorem tendsto_loSpeedupPaper (kmax : ℕ) :
    Filter.Tendsto (loSpeedupPaper kmax) Filter.atTop (nhds ((kmax : ℝ) + 1)) := by
  have h := tendsto_nat_mul_div_linear ((kmax : ℝ) + 1) 1 ((kmax : ℝ) + 1) one_ne_zero
  rw [div_one] at h; exact h.congr fun N ↦ by simp [loSpeedupPaper_apply]

/-! ### Global $O(\Delta t^2)$ Convergence and Order Reduction of `LO-Parallel` -/

section LOConvergence
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma norm_smul_le_mul {c B : ℝ} {v : E} (hc : 0 ≤ c) (hv : ‖v‖ ≤ B) :
    ‖c • v‖ ≤ c * B := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]; exact mul_le_mul_of_nonneg_left hv hc

omit [NormedSpace ℝ E] in
private lemma norm_add3_le (a b c : E) : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ :=
  (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)

omit [NormedSpace ℝ E] in
private lemma norm_sub_le_of_contracting {F : E → E} {θ A B : ℝ} {z w : E}
    (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1 / 2) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hc : ContractingWith ⟨θ, hθ0⟩ F) (hz : F z = z) (hFw : ‖F w - w‖ ≤ A + B) :
    ‖z - w‖ ≤ (1 + 2 * θ) * A + 2 * B := by
  have hd : ‖F z - F w‖ ≤ θ * ‖z - w‖ := by
    have h := hc.2.dist_le_mul z w; rwa [dist_eq_norm, dist_eq_norm] at h
  have hsplit : z - w = (F z - F w) + (F w - w) := by rw [hz]; abel
  have htri : ‖z - w‖ ≤ ‖F z - F w‖ + ‖F w - w‖ := hsplit ▸ norm_add_le (F z - F w) (F w - w)
  have h1m : (1 - θ) * ‖z - w‖ ≤ A + B := by linarith
  nlinarith [mul_nonneg hθ0 (by linarith : 0 ≤ 1 - 2 * θ)]

private lemma norm_taylor_one_le {g dg : ℝ → E} {t₀ h K : ℝ} (hh : 0 ≤ h) (hK : 0 ≤ K)
    (hg : ∀ t, HasDerivAt g (dg t) t)
    (hdg : ∀ t ∈ Set.Icc t₀ (t₀ + h), ‖dg t - dg t₀‖ ≤ K * (t - t₀)) :
    ‖g (t₀ + h) - (g t₀ + h • dg t₀)‖ ≤ K * h ^ 2 := by
  let R : ℝ → E := fun t ↦ g t - g t₀ - (t - t₀) • dg t₀
  have hR : ∀ t ∈ Set.Icc t₀ (t₀ + h),
      HasDerivWithinAt R (dg t - dg t₀) (Set.Icc t₀ (t₀ + h)) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun τ ↦ (τ - t₀) • dg t₀) (dg t₀) t := by
      simpa [one_smul] using ((hasDerivAt_id t).sub_const t₀).smul_const (dg t₀)
    exact (((hg t).sub_const (g t₀)).sub h1).hasDerivWithinAt
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.Icc t₀ (t₀ + h)) hR
    (fun t ht ↦ (hdg t ht).trans (mul_le_mul_of_nonneg_left (show t - t₀ ≤ h by linarith [ht.2])
      hK))
    (convex_Icc t₀ (t₀ + h)) ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
  have hRh : R (t₀ + h) - R t₀ = g (t₀ + h) - (g t₀ + h • dg t₀) := by
    simp [R, sub_eq_add_neg]; abel
  rw [hRh, add_sub_cancel_left, Real.norm_eq_abs, abs_of_nonneg hh] at hm; linarith

private lemma norm_taylor_two_le {g g₁ g₂ : ℝ → E} {t₀ h K : ℝ} (hh : 0 ≤ h) (hK : 0 ≤ K)
    (hg : ∀ t, HasDerivAt g (g₁ t) t) (hg₁ : ∀ t, HasDerivAt g₁ (g₂ t) t)
    (hg₂ : ∀ t ∈ Set.Icc t₀ (t₀ + h), ‖g₂ t - g₂ t₀‖ ≤ K * (t - t₀)) :
    ‖g (t₀ + h) - (g t₀ + h • g₁ t₀ + (h ^ 2 / 2) • g₂ t₀)‖ ≤ K * h ^ 3 := by
  let R : ℝ → E := fun t ↦ g t - g t₀ - (t - t₀) • g₁ t₀ - ((t - t₀) ^ 2 / 2) • g₂ t₀
  let S : ℝ → E := fun t ↦ g₁ t - g₁ t₀ - (t - t₀) • g₂ t₀
  have hR : ∀ t ∈ Set.Icc t₀ (t₀ + h), HasDerivWithinAt R (S t) (Set.Icc t₀ (t₀ + h)) t :=
    fun t _ ↦ by
      have h1 : HasDerivAt (fun τ ↦ (τ - t₀) • g₁ t₀) (g₁ t₀) t := by
        simpa [one_smul] using ((hasDerivAt_id t).sub_const t₀).smul_const (g₁ t₀)
      have hsq : HasDerivAt (fun τ ↦ (τ - t₀) ^ 2 / 2) (t - t₀) t :=
        ((((hasDerivAt_id t).sub_const t₀).pow 2).div_const 2).congr_deriv (by simp)
      exact ((((hg t).sub_const (g t₀)).sub h1).sub (hsq.smul_const (g₂ t₀))).hasDerivWithinAt
  have hS : ∀ t ∈ Set.Icc t₀ (t₀ + h), ‖S t‖ ≤ K * h ^ 2 := fun t ht ↦ by
    have h1 := norm_taylor_one_le (sub_nonneg.mpr ht.1) hK hg₁ fun τ hτ ↦
      hg₂ τ ⟨hτ.1, by linarith [hτ.2, ht.2]⟩
    rw [add_sub_cancel, ← sub_sub] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (by nlinarith [ht.1, ht.2]) hK)
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hR hS
    (convex_Icc t₀ (t₀ + h)) ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
  have hRh : R (t₀ + h) - R t₀ = g (t₀ + h) - (g t₀ + h • g₁ t₀ + (h ^ 2 / 2) • g₂ t₀) := by
    simp [R, sub_eq_add_neg]; abel
  rw [hRh, add_sub_cancel_left, Real.norm_eq_abs, abs_of_nonneg hh] at hm; nlinarith

private lemma discrete_gronwall_const {tend K D dt : ℝ} {N : ℕ}
    (htend : 0 ≤ tend) (hK : 0 ≤ K) (hD : 0 ≤ D) (hN : 0 < N) (hdt_eq : dt = stepSize tend N)
    {e : ℕ → ℝ} (he0 : e 0 = 0)
    (hstep : ∀ n < N, e (n + 1) ≤ (1 + K * dt) * e n + D * dt ^ 3) :
    ∀ n ≤ N, e n ≤ (tend * D * Real.exp (K * tend)) * dt ^ 2 := by
  have hdt0 : 0 ≤ dt := by rw [hdt_eq, stepSize_apply]; exact div_nonneg htend (Nat.cast_nonneg N)
  have hKd : 0 ≤ K * dt := mul_nonneg hK hdt0
  have h1K : 0 ≤ 1 + K * dt := by linarith
  have hDdt : 0 ≤ D * dt ^ 3 := mul_nonneg hD (pow_nonneg hdt0 3)
  have hrec : ∀ n ≤ N, e n ≤ (n : ℝ) * (D * dt ^ 3) * (1 + K * dt) ^ n := by
    intro n; induction n with
    | zero => intro _; simp [he0]
    | succ n ih =>
      intro hn; have hpow : 1 ≤ (1 + K * dt) ^ (n + 1) := one_le_pow₀ (by linarith)
      have h1 := (hstep n (by omega)).trans
        (add_le_add (mul_le_mul_of_nonneg_left (ih (by omega)) h1K) le_rfl)
      have hid : ((n + 1 : ℕ) : ℝ) * (D * dt ^ 3) * (1 + K * dt) ^ (n + 1) -
          ((1 + K * dt) * ((n : ℝ) * (D * dt ^ 3) * (1 + K * dt) ^ n) + D * dt ^ 3) =
          (D * dt ^ 3) * ((1 + K * dt) ^ (n + 1) - 1) := by push_cast; rw [pow_succ _ n]; ring
      have hnn := mul_nonneg hDdt (sub_nonneg.mpr hpow); linarith
  intro n hn
  have hndt : (n : ℝ) * dt ≤ tend := by
    rw [hdt_eq]; simpa only [timeNode_apply] using timeNode_stepSize_le htend hN hn
  have hexp1 : 1 + K * dt ≤ Real.exp (K * dt) := by linarith [Real.add_one_le_exp (K * dt)]
  have hKndt : (n : ℝ) * (K * dt) ≤ K * tend := by
    calc (n : ℝ) * (K * dt) = K * ((n : ℝ) * dt) := by ring
      _ ≤ K * tend := mul_le_mul_of_nonneg_left hndt hK
  have hexp : (1 + K * dt) ^ n ≤ Real.exp (K * tend) :=
    (pow_le_pow_left₀ h1K hexp1 n).trans
      (by rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr hKndt)
  calc e n ≤ (n : ℝ) * (D * dt ^ 3) * (1 + K * dt) ^ n := hrec n hn
    _ = (((n : ℝ) * dt) * D * dt ^ 2) * (1 + K * dt) ^ n := by ring
    _ ≤ (tend * D * dt ^ 2) * Real.exp (K * tend) :=
        mul_le_mul (by gcongr) hexp (pow_nonneg h1K n) (by positivity)
    _ = (tend * D * Real.exp (K * tend)) * dt ^ 2 := by ring

private lemma lo_predict_stage_err {s : ℕ} {ode : SplitODE E}
    {T : TwoDerivativeButcherTableau s} {L_I L_E L_dI L_dE : ℝ≥0}
    (hI : LipschitzWith L_I ode.phiI) (hE : LipschitzWith L_E ode.phiE)
    (hdI : LipschitzWith L_dI ode.dPhii) (hdE : LipschitzWith L_dE ode.dPhie)
    (hdΦ : LipschitzWith (L_dI + L_dE) ode.dotPhi) (hT : T.IsInUnitInterval)
    {wEx : ℝ → E} {t₀ dt B₁ e₀ : ℝ} {u₀ z : E} {l : Fin s}
    (hdt0 : 0 < dt) (hdt1 : dt ≤ 1) (hθ : dt * ↑L_I + dt ^ 2 / 2 * ↑L_dI ≤ 1 / 2)
    (hB₁ : 0 ≤ B₁) (he₀ : 0 ≤ e₀) (hu₀ : ‖u₀ - wEx t₀‖ ≤ e₀)
    (hw_d : ∀ t, HasDerivAt wEx (ode.phi (wEx t)) t)
    (hI_d : ∀ t, HasDerivAt (fun τ ↦ ode.phiI (wEx τ)) (ode.dPhii (wEx t)) t)
    (hf_d : ∀ t, HasDerivAt (fun τ ↦ ode.phi (wEx τ)) (ode.dotPhi (wEx t)) t)
    (hw_lip : ∀ t ∈ Set.Icc t₀ (t₀ + T.nodes l * dt), ‖wEx t - wEx t₀‖ ≤ B₁ * (t - t₀))
    (hz : hbpcPredictMap ode T dt u₀ l z = z) :
    ‖z - wEx (t₀ + T.nodes l * dt)‖ ≤
      (1 + (2 * (↑L_I + ↑L_dI) + (↑L_E + ↑L_dE) +
          2 * (↑L_I + ↑L_dI) * (↑L_E + ↑L_dE)) * dt) * e₀ +
        2 * ((3 * ↑L_dI + ↑L_dE) * B₁) * dt ^ 3 := by
  set h : ℝ := T.nodes l * dt; set Ws : E := wEx (t₀ + h)
  set θ : ℝ := dt * ↑L_I + dt ^ 2 / 2 * ↑L_dI
  have hc_mem := hT l; have hh0 : 0 ≤ h := mul_nonneg hc_mem.1 hdt0.le
  have hh_le : h ≤ dt := by nlinarith [hc_mem.2]
  have hh2 : h ^ 2 / 2 ≤ dt := by nlinarith
  have hdt_sq : dt ^ 2 ≤ dt := by nlinarith
  have hθ_nn : 0 ≤ θ := by positivity
  have hθ_lin : θ ≤ dt * (↑L_I + ↑L_dI) := by dsimp only [θ]; nlinarith [L_dI.coe_nonneg]
  have hbase : ‖hbpcPredictMap ode T dt u₀ l Ws - hbpcPredictMap ode T dt (wEx t₀) l Ws‖ ≤
      (1 + dt * (↑L_E + ↑L_dE)) * e₀ := by
    have hdiff : hbpcPredictMap ode T dt u₀ l Ws - hbpcPredictMap ode T dt (wEx t₀) l Ws =
        (u₀ - wEx t₀) + h • (ode.phiE u₀ - ode.phiE (wEx t₀)) +
          (h ^ 2 / 2) • (ode.dPhie u₀ - ode.dPhie (wEx t₀)) := by
      simp only [hbpcPredictMap_apply, h]; module
    rw [hdiff]; refine (norm_add3_le _ _ _).trans ?_
    have h1 := hE.dist_le_mul u₀ (wEx t₀); rw [dist_eq_norm, dist_eq_norm] at h1
    have h2 := hdE.dist_le_mul u₀ (wEx t₀); rw [dist_eq_norm, dist_eq_norm] at h2
    have hE1 : ‖h • (ode.phiE u₀ - ode.phiE (wEx t₀))‖ ≤ dt * (↑L_E * e₀) :=
      (norm_smul_le_mul hh0 (h1.trans (mul_le_mul_of_nonneg_left hu₀ L_E.coe_nonneg))).trans
        (mul_le_mul_of_nonneg_right hh_le (by positivity))
    have hE2 : ‖(h ^ 2 / 2) • (ode.dPhie u₀ - ode.dPhie (wEx t₀))‖ ≤ dt * (↑L_dE * e₀) :=
      (norm_smul_le_mul (by positivity) (h2.trans
        (mul_le_mul_of_nonneg_left hu₀ L_dE.coe_nonneg))).trans
        (mul_le_mul_of_nonneg_right hh2 (by positivity))
    have hr : e₀ + dt * (↑L_E * e₀) + dt * (↑L_dE * e₀) = (1 + dt * (↑L_E + ↑L_dE)) * e₀ := by
      ring
    linarith
  have htay2 : ‖Ws - (wEx t₀ + h • ode.phi (wEx t₀) + (h ^ 2 / 2) • ode.dotPhi (wEx t₀))‖ ≤
      ((↑L_dI + ↑L_dE) * B₁) * h ^ 3 :=
    norm_taylor_two_le hh0 (by positivity) hw_d hf_d fun t ht ↦ by
      have hd := hdΦ.dist_le_mul (wEx t) (wEx t₀); rw [dist_eq_norm, dist_eq_norm] at hd
      exact hd.trans
        ((mul_le_mul_of_nonneg_left (hw_lip t ht) (by positivity)).trans_eq (by push_cast; ring))
  have htay1 : ‖ode.phiI Ws - (ode.phiI (wEx t₀) + h • ode.dPhii (wEx t₀))‖ ≤
      (↑L_dI * B₁) * h ^ 2 :=
    norm_taylor_one_le hh0 (by positivity) hI_d fun t ht ↦ by
      have hd := hdI.dist_le_mul (wEx t) (wEx t₀); rw [dist_eq_norm, dist_eq_norm] at hd
      exact hd.trans ((mul_le_mul_of_nonneg_left (hw_lip t ht) L_dI.coe_nonneg).trans_eq (by ring))
  have hdI_diff : ‖ode.dPhii Ws - ode.dPhii (wEx t₀)‖ ≤ (↑L_dI * B₁) * h := by
    have hd := hdI.dist_le_mul Ws (wEx t₀); rw [dist_eq_norm, dist_eq_norm] at hd
    exact hd.trans ((mul_le_mul_of_nonneg_left (hw_lip (t₀ + h) ⟨by linarith, le_rfl⟩)
      L_dI.coe_nonneg).trans_eq (by ring))
  have hcons : ‖hbpcPredictMap ode T dt (wEx t₀) l Ws - Ws‖ ≤
      ((3 * ↑L_dI + ↑L_dE) * B₁) * dt ^ 3 := by
    have hid : hbpcPredictMap ode T dt (wEx t₀) l Ws - Ws =
        -(Ws - (wEx t₀ + h • ode.phi (wEx t₀) + (h ^ 2 / 2) • ode.dotPhi (wEx t₀))) +
          h • (ode.phiI Ws - (ode.phiI (wEx t₀) + h • ode.dPhii (wEx t₀))) +
          (-(h ^ 2 / 2) • (ode.dPhii Ws - ode.dPhii (wEx t₀))) := by
      simp only [hbpcPredictMap_apply, SplitODE.phi_apply, SplitODE.dotPhi_apply, h]; module
    rw [hid]; refine (norm_add3_le _ _ _).trans ?_; rw [norm_neg, neg_smul, norm_neg]
    have hs1 := (norm_smul_le_mul hh0 htay1).trans_eq (by ring :
      h * ((↑L_dI * B₁) * h ^ 2) = (↑L_dI * B₁) * h ^ 3)
    have hs2 := (norm_smul_le_mul (show 0 ≤ h ^ 2 / 2 by positivity) hdI_diff).trans_eq (by ring :
      h ^ 2 / 2 * ((↑L_dI * B₁) * h) = (↑L_dI * B₁ / 2) * h ^ 3)
    have hnn : 0 ≤ ↑L_dI * B₁ * h ^ 3 := by positivity
    have hch : ‖Ws - (wEx t₀ + h • ode.phi (wEx t₀) + (h ^ 2 / 2) • ode.dotPhi (wEx t₀))‖ +
        ‖h • (ode.phiI Ws - (ode.phiI (wEx t₀) + h • ode.dPhii (wEx t₀)))‖ +
        ‖(h ^ 2 / 2) • (ode.dPhii Ws - ode.dPhii (wEx t₀))‖ ≤
        ((3 * ↑L_dI + ↑L_dE) * B₁) * h ^ 3 := by linarith
    exact hch.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh0 hh_le 3) (by positivity))
  have hFWs : ‖hbpcPredictMap ode T dt u₀ l Ws - Ws‖ ≤
      (1 + dt * (↑L_E + ↑L_dE)) * e₀ + ((3 * ↑L_dI + ↑L_dE) * B₁) * dt ^ 3 := by
    have hsp : hbpcPredictMap ode T dt u₀ l Ws - Ws =
        (hbpcPredictMap ode T dt u₀ l Ws - hbpcPredictMap ode T dt (wEx t₀) l Ws) +
          (hbpcPredictMap ode T dt (wEx t₀) l Ws - Ws) := by abel
    exact (hsp ▸ norm_add_le _ _).trans (add_le_add hbase hcons)
  have hraw := norm_sub_le_of_contracting hθ_nn hθ (by positivity) (by positivity)
    (contractingWith_hbpcPredictMap ode T (dt := dt) hI hdI hT ⟨hθ_nn, by linarith⟩
      (by rw [abs_of_pos hdt0]) u₀ l) hz hFWs
  have hK1 : (1 + 2 * θ) * (1 + dt * (↑L_E + ↑L_dE)) ≤
      (1 + 2 * (↑L_I + ↑L_dI) * dt) * (1 + dt * (↑L_E + ↑L_dE)) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hK_id : 1 + (2 * (↑L_I + ↑L_dI) + (↑L_E + ↑L_dE) +
      2 * (↑L_I + ↑L_dI) * (↑L_E + ↑L_dE)) * dt -
      (1 + 2 * (↑L_I + ↑L_dI) * dt) * (1 + dt * (↑L_E + ↑L_dE)) =
      2 * (↑L_I + ↑L_dI) * (↑L_E + ↑L_dE) * (dt - dt ^ 2) := by ring
  have hK2 : 0 ≤ 2 * (↑L_I + ↑L_dI) * (↑L_E + ↑L_dE) * (dt - dt ^ 2) :=
    mul_nonneg (by positivity) (by linarith)
  have hK : (1 + 2 * θ) * (1 + dt * (↑L_E + ↑L_dE)) ≤
      1 + (2 * (↑L_I + ↑L_dI) + (↑L_E + ↑L_dE) +
        2 * (↑L_I + ↑L_dI) * (↑L_E + ↑L_dE)) * dt := by linarith
  have hKe := mul_le_mul_of_nonneg_right hK he₀; linarith

private lemma lo_correct_stage_err [CompleteSpace E] {M : ℕ} {ode : SplitODE E}
    {T : TwoDerivativeButcherTableau (M + 1)} {L_I L_E L_dI L_dE : ℝ≥0}
    (hI : LipschitzWith L_I ode.phiI) (hΦ : LipschitzWith (L_I + L_E) ode.phi)
    (hdI : LipschitzWith L_dI ode.dPhii) (hdΦ : LipschitzWith (L_dI + L_dE) ode.dotPhi)
    (hT_unit : T.IsInUnitInterval) (hT_ord : T.HasStageOrder 2) (hT_z : T.nodes 0 = 0)
    {wEx : ℝ → E} {t₀ dt B₂ en Cm : ℝ} {Wprev : Fin (M + 1) → E} {uNext z : E}
    {l : Fin (M + 1)}
    (hdt0 : 0 < dt) (hdt1 : dt ≤ 1) (hθ : dt * ↑L_I + dt ^ 2 / 2 * ↑L_dI ≤ 1 / 2)
    (hB₂ : 0 ≤ B₂) (hen : 0 ≤ en) (hCm : 0 ≤ Cm) (huNext : ‖uNext - wEx t₀‖ ≤ en)
    (hWprev : ∀ j, ‖Wprev j - wEx (t₀ + T.nodes j * dt)‖ ≤ Cm * dt ^ 2)
    (hw_d : ∀ t, HasDerivAt wEx (ode.phi (wEx t)) t)
    (hf_cd : ContDiff ℝ (2 : ℕ) (fun t ↦ ode.phi (wEx t)))
    (hf_der : deriv (fun t ↦ ode.phi (wEx t)) = fun t ↦ ode.dotPhi (wEx t))
    (hB₂_bd : ∀ t ∈ Set.Icc t₀ (t₀ + dt), ‖iteratedDeriv 2 (fun t ↦ ode.phi (wEx t)) t‖ ≤ B₂)
    (hz : hbpcCorrectMap ode T dt Wprev uNext l z = z) :
    ‖z - wEx (t₀ + T.nodes l * dt)‖ ≤
      (1 + 2 * (↑L_I + ↑L_dI) * dt) * en +
        2 * ((↑L_I + ↑L_dI + T.rowSumNorm1 * (↑L_I + ↑L_E) +
            T.rowSumNorm2 * (↑L_dI + ↑L_dE)) * Cm +
          (1 + T.rowSumNorm1 + 2 * T.rowSumNorm2) / 2 * B₂) * dt ^ 3 := by
  let Wstar : Fin (M + 1) → E := fun j ↦ wEx (t₀ + T.nodes j * dt)
  have hR1 := T.rowSumNorm1_nonneg; have hR2 := T.rowSumNorm2_nonneg
  set C_cpl : ℝ := ↑L_I + ↑L_dI + T.rowSumNorm1 * (↑L_I + ↑L_E) + T.rowSumNorm2 * (↑L_dI + ↑L_dE)
  set C_quad : ℝ := (1 + T.rowSumNorm1 + 2 * T.rowSumNorm2) / 2 * B₂
  by_cases hl : l = 0
  · subst hl; rw [hbpcCorrectMap_apply_zero] at hz; rw [← hz, hT_z, zero_mul, add_zero]
    have h1 : 0 ≤ 2 * (↑L_I + ↑L_dI) * dt * en := by positivity
    have h2 : 0 ≤ 2 * (C_cpl * Cm + C_quad) * dt ^ 3 := by positivity
    linarith
  · set θ : ℝ := dt * ↑L_I + dt ^ 2 / 2 * ↑L_dI
    have hdt_sq : dt ^ 2 ≤ dt := by nlinarith
    have hθ_nn : 0 ≤ θ := by positivity
    have hθ_lin : θ ≤ dt * (↑L_I + ↑L_dI) := by dsimp only [θ]; nlinarith [L_dI.coe_nonneg]
    set ep : ℝ := Cm * dt ^ 2
    have hep_nn : 0 ≤ ep := by positivity
    have hWp : ∀ j, ‖Wprev j - Wstar j‖ ≤ ep := hWprev
    have hcpl : ‖hbpcCorrectMap ode T dt Wprev uNext l (Wstar l) -
        hbpcCorrectMap ode T dt Wstar (wEx t₀) l (Wstar l)‖ ≤ en + C_cpl * Cm * dt ^ 3 := by
      have hid : hbpcCorrectMap ode T dt Wprev uNext l (Wstar l) -
          hbpcCorrectMap ode T dt Wstar (wEx t₀) l (Wstar l) =
          ((uNext - wEx t₀) + (-dt) • (ode.phiI (Wprev l) - ode.phiI (Wstar l)) +
            (dt ^ 2 / 2) • (ode.dPhii (Wprev l) - ode.dPhii (Wstar l))) +
            rkQuad T dt ((fun j ↦ ode.phi (Wprev j)) - fun j ↦ ode.phi (Wstar j))
              ((fun j ↦ ode.dotPhi (Wprev j)) - fun j ↦ ode.dotPhi (Wstar j)) l := by
        simp only [hbpcCorrectMap_apply_ne_zero _ _ _ _ _ hl, ← rkQuad_sub]; module
      rw [hid]; refine ((norm_add_le _ _).trans (add_le_add (norm_add3_le _ _ _) le_rfl)).trans ?_
      rw [neg_smul, norm_neg]
      have hd1 := hI.dist_le_mul (Wprev l) (Wstar l); rw [dist_eq_norm, dist_eq_norm] at hd1
      have hd2 := hdI.dist_le_mul (Wprev l) (Wstar l); rw [dist_eq_norm, dist_eq_norm] at hd2
      have hI_p : ‖dt • (ode.phiI (Wprev l) - ode.phiI (Wstar l))‖ ≤ dt * (↑L_I * ep) :=
        norm_smul_le_mul hdt0.le (hd1.trans (mul_le_mul_of_nonneg_left (hWp l) L_I.coe_nonneg))
      have hdI_p :
          ‖(dt ^ 2 / 2) • (ode.dPhii (Wprev l) - ode.dPhii (Wstar l))‖ ≤ dt * (↑L_dI * ep) :=
        (norm_smul_le_mul (by positivity)
          (hd2.trans (mul_le_mul_of_nonneg_left (hWp l) L_dI.coe_nonneg))).trans
          (mul_le_mul_of_nonneg_right (by linarith : dt ^ 2 / 2 ≤ dt) (by positivity))
      have hrk1 := norm_rkQuad_le T dt
        (fVals := (fun j ↦ ode.phi (Wprev j)) - fun j ↦ ode.phi (Wstar j))
        (dfVals := (fun j ↦ ode.dotPhi (Wprev j)) - fun j ↦ ode.dotPhi (Wstar j))
        (M₁ := (↑L_I + ↑L_E) * ep) (M₂ := (↑L_dI + ↑L_dE) * ep)
        (fun j ↦ by
          rw [Pi.sub_apply]
          have h := hΦ.dist_le_mul (Wprev j) (Wstar j); rw [dist_eq_norm, dist_eq_norm] at h
          exact h.trans ((mul_le_mul_of_nonneg_left (hWp j) (by positivity)).trans_eq
            (by push_cast; ring)))
        (fun j ↦ by
          rw [Pi.sub_apply]
          have h := hdΦ.dist_le_mul (Wprev j) (Wstar j); rw [dist_eq_norm, dist_eq_norm] at h
          exact h.trans ((mul_le_mul_of_nonneg_left (hWp j) (by positivity)).trans_eq
            (by push_cast; ring))) l
      rw [abs_of_pos hdt0] at hrk1
      have hrk2 : dt ^ 2 * T.rowSumNorm2 * ((↑L_dI + ↑L_dE) * ep) ≤
          dt * T.rowSumNorm2 * ((↑L_dI + ↑L_dE) * ep) := by
        have := mul_le_mul_of_nonneg_right hdt_sq
          (by positivity : 0 ≤ T.rowSumNorm2 * ((↑L_dI + ↑L_dE) * ep))
        linarith
      have hsum_id : en + dt * (↑L_I * ep) + dt * (↑L_dI * ep) +
          (dt * T.rowSumNorm1 * ((↑L_I + ↑L_E) * ep) +
            dt * T.rowSumNorm2 * ((↑L_dI + ↑L_dE) * ep)) = en + C_cpl * Cm * dt ^ 3 := by
        dsimp only [C_cpl, ep]; ring
      linarith
    have hcons : ‖hbpcCorrectMap ode T dt Wstar (wEx t₀) l (Wstar l) - Wstar l‖ ≤
        C_quad * dt ^ 3 := by
      let f : ℝ → E := fun t ↦ ode.phi (wEx t)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := t₀)
        (b := t₀ + dt * T.nodes l) (fun t _ ↦ hw_d t) (hf_cd.continuous.intervalIntegrable _ _)
      have hqb := T.norm_integral_sub_quadRule_le_of_contDiff hT_unit hT_ord (by omega) hdt0 hf_cd
        hB₂_bd l
      have hrk_eq : T.quadRule f (deriv f) t₀ dt l =
          rkQuad T dt (fun j ↦ ode.phi (Wstar j)) (fun j ↦ ode.dotPhi (Wstar j)) l := by
        rw [hf_der, ← rkQuad_comp_eq_quadRule]; simp only [f, Wstar, mul_comm dt (T.nodes _)]
      have hmap_eq : hbpcCorrectMap ode T dt Wstar (wEx t₀) l (Wstar l) - Wstar l =
          -((∫ t in t₀..(t₀ + dt * T.nodes l), f t) - T.quadRule f (deriv f) t₀ dt l) := by
        rw [hbpcCorrectMap_apply_ne_zero _ _ _ _ _ hl, hftc, hrk_eq]
        simp only [Wstar, mul_comm (T.nodes l) dt, sub_self, smul_zero, add_zero, sub_zero]; abel
      rw [hmap_eq, norm_neg]; exact hqb
    have hFW : ‖hbpcCorrectMap ode T dt Wprev uNext l (Wstar l) - Wstar l‖ ≤
        en + (C_cpl * Cm + C_quad) * dt ^ 3 := by
      have hsp : hbpcCorrectMap ode T dt Wprev uNext l (Wstar l) - Wstar l =
          (hbpcCorrectMap ode T dt Wprev uNext l (Wstar l) -
            hbpcCorrectMap ode T dt Wstar (wEx t₀) l (Wstar l)) +
          (hbpcCorrectMap ode T dt Wstar (wEx t₀) l (Wstar l) - Wstar l) := by abel
      have h := (hsp ▸ norm_add_le _ _).trans (add_le_add hcpl hcons); linarith
    have hraw := norm_sub_le_of_contracting hθ_nn hθ hen (by positivity)
      (contractingWith_hbpcCorrectMap ode T (dt := dt) hI hdI ⟨hθ_nn, by linarith⟩
        (by rw [abs_of_pos hdt0]) Wprev uNext l) hz hFW
    have hKe := mul_le_mul_of_nonneg_right (by linarith : 1 + 2 * θ ≤ 1 + 2 * (↑L_I + ↑L_dI) * dt)
      hen
    change ‖z - Wstar l‖ ≤ _; linarith

/-- Global $O(\Delta t^2)$ convergence of `LO-Parallel` (`sec_parallel.tex:64`): on any Banach
space `E`, under `IsSmoothLipschitz` and an `(M + 1)`-stage (`M ≥ 1`) equidistant Hermite–Birkhoff
tableau, every iterate `k` and stage `l` of `LO-Parallel` converges globally at order
$O(\Delta t^2)$. -/
theorem exists_loParallel_second_order [CompleteSpace E] {M : ℕ} (ode : SplitODE E)
    (htend : 0 < ode.tend) {L_I L_E L_dI L_dE : ℝ≥0}
    (hreg : IsSmoothLipschitz ode L_I L_E L_dI L_dE) (hM : 1 ≤ M) (kmax : ℕ) {w : ℝ → E}
    (hw : IsSplitODESolution ode w) :
    ∃ C dt₀ : ℝ, 0 < C ∧ 0 < dt₀ ∧
      ∀ {N : ℕ}, 0 < N → stepSize ode.tend N ≤ dt₀ →
        ∀ sol : ℕ → Fin (kmax + 1) → Fin (M + 1) → E,
          IsLOHBPCTrajectory ode
            (TwoDerivativeButcherTableau.hermiteBirkhoff (Quadrature.equidistantUnitNodes M))
            kmax (stepSize ode.tend N) sol →
            ∀ n ≤ N, ∀ (k : Fin (kmax + 1)) (l : Fin (M + 1)),
              ‖sol n k l - (if n = 0 then ode.w0 else w (timeNode (stepSize ode.tend N) (n - 1) +
                (TwoDerivativeButcherTableau.hermiteBirkhoff
                  (Quadrature.equidistantUnitNodes M)).nodes l * stepSize ode.tend N))‖ ≤
                C * (stepSize ode.tend N) ^ 2 := by
  set T := TwoDerivativeButcherTableau.hermiteBirkhoff (Quadrature.equidistantUnitNodes M)
  obtain ⟨_, hT_stage, _, hT_exp0, hT_unit⟩ := equidistant_hermiteBirkhoff_properties hM
  have hT_last : T.nodes (Fin.last M) = 1 := Quadrature.equidistantUnitNodes_last hM
  rcases isSmoothLipschitz_iff.mp hreg with ⟨hI_cd, hE_cd, hI_lip, hE_lip, hdI_lip, hdE_lip⟩
  have hΦ := lipschitzWith_phi hI_lip hE_lip; have hdΦ := lipschitzWith_dotPhi hdI_lip hdE_lip
  let wEx : ℝ → E := ode.exactSol hΦ
  have hwEx_deriv : ∀ t : ℝ, HasDerivAt wEx (ode.phi (wEx t)) t := hasDerivAt_exactSol ode hΦ
  have hw_eq : ∀ t ∈ Set.Icc 0 ode.tend, w t = wEx t := eq_exactSol_on_Icc ode hΦ hw htend.le
  let f : ℝ → E := fun t ↦ ode.phi (wEx t)
  have hf_cd : ContDiff ℝ ∞ f :=
    (contDiff_phi hI_cd hE_cd).comp (contDiff_exactSol ode hΦ hI_cd hE_cd)
  have hgI_d : ∀ t : ℝ, HasDerivAt (fun τ ↦ ode.phiI (wEx τ)) (ode.dPhii (wEx t)) t := fun t ↦ by
    rw [SplitODE.dPhii_apply]
    exact (hI_cd.differentiable (by simp) (wEx t)).hasFDerivAt.comp_hasDerivAt t (hwEx_deriv t)
  have hgE_d : ∀ t : ℝ, HasDerivAt (fun τ ↦ ode.phiE (wEx τ)) (ode.dPhie (wEx t)) t := fun t ↦ by
    rw [SplitODE.dPhie_apply]
    exact (hE_cd.differentiable (by simp) (wEx t)).hasFDerivAt.comp_hasDerivAt t (hwEx_deriv t)
  have hf_d : ∀ t : ℝ, HasDerivAt f (ode.dotPhi (wEx t)) t := fun t ↦ by
    have hf_eq : f = (fun τ ↦ ode.phiI (wEx τ)) + fun τ ↦ ode.phiE (wEx τ) := by ext τ; simp [f]
    rw [hf_eq, SplitODE.dotPhi_apply]; exact (hgI_d t).add (hgE_d t)
  have hf_der : deriv f = fun t ↦ ode.dotPhi (wEx t) := funext fun t ↦ (hf_d t).deriv
  obtain ⟨M₁, hM₁⟩ := (isCompact_Icc (a := 0) (b := ode.tend)).exists_bound_of_continuousOn
    hf_cd.continuous.continuousOn
  obtain ⟨M₂, hM₂⟩ := (isCompact_Icc (a := 0) (b := ode.tend)).exists_bound_of_continuousOn
    (hf_cd.continuous_iteratedDeriv 2 (by simp)).continuousOn
  set B₁ : ℝ := max M₁ 0; set B₂ : ℝ := max M₂ 0
  have hB₁_nn : 0 ≤ B₁ := le_max_right _ _; have hB₂_nn : 0 ≤ B₂ := le_max_right _ _
  have hwEx_lip : ∀ {a b : ℝ}, a ∈ Set.Icc 0 ode.tend → b ∈ Set.Icc 0 ode.tend → a ≤ b →
      ‖wEx b - wEx a‖ ≤ B₁ * (b - a) := fun {a b} ha hb hab ↦ by
    simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] using
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.Icc a b)
        (fun t _ ↦ (hwEx_deriv t).hasDerivWithinAt)
        (fun t ht ↦ (hM₁ t ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩).trans (le_max_left _ _))
        (convex_Icc a b) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
  let dt₀ : ℝ := min 1 (1 / (2 * (1 + (L_I : ℝ) + (L_dI : ℝ))))
  let K₀ : ℝ := 2 * (↑L_I + ↑L_dI) + (↑L_E + ↑L_dE) + 2 * (↑L_I + ↑L_dI) * (↑L_E + ↑L_dE)
  let K₁ : ℝ := 2 * (↑L_I + ↑L_dI)
  let C_cpl : ℝ := ↑L_I + ↑L_dI + T.rowSumNorm1 * (↑L_I + ↑L_E) + T.rowSumNorm2 * (↑L_dI + ↑L_dE)
  let C_quad : ℝ := (1 + T.rowSumNorm1 + 2 * T.rowSumNorm2) / 2 * B₂
  have hR1 := T.rowSumNorm1_nonneg; have hR2 := T.rowSumNorm2_nonneg
  let Cseq : ℕ → ℝ :=
    Nat.rec (ode.tend * (2 * ((3 * ↑L_dI + ↑L_dE) * B₁)) * Real.exp (K₀ * ode.tend))
      fun _ prev ↦ ode.tend * (2 * (C_cpl * prev + C_quad)) * Real.exp (K₁ * ode.tend)
  have hCseq_nn : ∀ m : ℕ, 0 ≤ Cseq m := fun m ↦ by
    induction m with
    | zero => exact mul_nonneg (mul_nonneg htend.le (by positivity)) (Real.exp_pos _).le
    | succ m ih =>
      dsimp only [Cseq, C_cpl, C_quad]
      exact mul_nonneg (mul_nonneg htend.le (by positivity)) (Real.exp_pos _).le
  let C : ℝ := 1 + ∑ j : Fin (kmax + 1), Cseq j.1
  have hsum_nn : 0 ≤ ∑ j : Fin (kmax + 1), Cseq j.1 := Finset.sum_nonneg fun j _ ↦ hCseq_nn j.1
  refine ⟨C, dt₀, by dsimp only [C]; linarith, lt_min zero_lt_one (by positivity), ?_⟩
  intro N hN hdt_le sol hsol
  set dt : ℝ := stepSize ode.tend N with hdt_def
  have hdt_pos : 0 < dt := stepSize_pos htend hN
  have hdt_le_one : dt ≤ 1 := hdt_le.trans (min_le_left _ _)
  have hθ_half : dt * ↑L_I + dt ^ 2 / 2 * ↑L_dI ≤ 1 / 2 := by
    have hmul := (le_div_iff₀ (by positivity : 0 < 2 * (1 + (L_I : ℝ) + (L_dI : ℝ)))).mp
      (hdt_le.trans (min_le_right _ _))
    nlinarith [sq_nonneg dt, hdt_le_one, L_I.coe_nonneg, L_dI.coe_nonneg]
  let exSt : ℕ → Fin (M + 1) → E := fun n l ↦
    if n = 0 then ode.w0 else wEx (timeNode dt (n - 1) + T.nodes l * dt)
  have hex_last : ∀ n : ℕ, exSt n (Fin.last M) = wEx (timeNode dt n) := fun n ↦ by
    rcases n with _ | r; · simp [exSt, wEx]
    simp [exSt, hT_last, timeNode_apply, add_mul]
  let err : ℕ → Fin (kmax + 1) → ℝ := fun n k ↦
    ↑(Finset.univ.sup fun l : Fin (M + 1) ↦ ‖sol n k l - exSt n l‖₊)
  have herr_nn : ∀ n k, 0 ≤ err n k := fun _ _ ↦ NNReal.coe_nonneg _
  have herr_le : ∀ n k l, ‖sol n k l - exSt n l‖ ≤ err n k := fun n k l ↦ by
    exact_mod_cast Finset.le_sup (f := fun j : Fin (M + 1) ↦ ‖sol n k j - exSt n j‖₊)
      (Finset.mem_univ l)
  have herr_sup : ∀ {n k R}, 0 ≤ R → (∀ l, ‖sol n k l - exSt n l‖ ≤ R) → err n k ≤ R :=
    fun {n k R} hR h ↦ by
      change ((Finset.univ.sup _ : ℝ≥0) : ℝ) ≤ R
      rw [← NNReal.coe_mk R hR, NNReal.coe_le_coe, Finset.sup_le_iff]; intro l _; exact_mod_cast h l
  rw [isLOHBPCTrajectory_iff] at hsol
  have herr0 : ∀ k, err 0 k = 0 := fun k ↦
    le_antisymm (herr_sup le_rfl fun l ↦ by simp [hsol.1, exSt]) (herr_nn 0 k)
  have hmain : ∀ k : Fin (kmax + 1), ∀ n ≤ N, err n k ≤ Cseq k.1 * dt ^ 2 := by
    intro k; induction k using Fin.induction with
    | zero =>
      have hK₀_nn : 0 ≤ K₀ := by dsimp only [K₀]; positivity
      refine discrete_gronwall_const htend.le hK₀_nn (by positivity) hN hdt_def (herr0 0)
        fun n hn ↦ herr_sup (by have := herr_nn n 0; positivity) fun l ↦ ?_
      have hsub : Set.Icc (timeNode dt n) (timeNode dt n + T.nodes l * dt) ⊆ Set.Icc 0 ode.tend :=
        (Set.Icc_subset_Icc_right (by nlinarith [(hT_unit l).2])).trans
          (step_Icc_subset_Icc htend.le hN (by omega))
      simpa only [exSt, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] using
        lo_predict_stage_err hI_lip hE_lip hdI_lip hdE_lip hdΦ hT_unit hdt_pos hdt_le_one hθ_half
          hB₁_nn (herr_nn n 0) (by rw [← hex_last n]; exact herr_le n 0 (Fin.last M)) hwEx_deriv
          hgI_d hf_d (fun t ht ↦ hwEx_lip (hsub ⟨le_rfl, by nlinarith [(hT_unit l).1]⟩)
            (hsub ht) ht.1) (isHBPCPredict_iff.mp (isLOHBPCStep_iff.mp (hsol.2 n)).1 l)
    | succ m ih =>
      have hK₁_nn : 0 ≤ K₁ := by dsimp only [K₁]; positivity
      have hDm_nn : 0 ≤ 2 * (C_cpl * Cseq m.1 + C_quad) := by
        have := hCseq_nn m.1; dsimp only [C_cpl, C_quad]; positivity
      refine discrete_gronwall_const htend.le hK₁_nn hDm_nn hN hdt_def (herr0 m.succ)
        fun n hn ↦ herr_sup (by have := herr_nn n m.succ; positivity) fun l ↦ ?_
      have hsub := step_Icc_subset_Icc htend.le hN (by omega : n + 1 ≤ N)
      simpa only [exSt, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] using
        lo_correct_stage_err hI_lip hΦ hdI_lip hdΦ hT_unit
          (hT_stage.mono (by omega : 2 ≤ 2 * (M + 1))) hT_exp0.1 hdt_pos hdt_le_one hθ_half
          hB₂_nn (herr_nn n m.succ) (hCseq_nn m.1)
          (by rw [← hex_last n]; exact herr_le n m.succ (Fin.last M))
          (fun j ↦ le_trans (by simpa only [exSt, Nat.succ_ne_zero, ↓reduceIte,
            Nat.add_sub_cancel] using herr_le (n + 1) m.castSucc j) (ih (n + 1) (by omega)))
          hwEx_deriv (hf_cd.of_le (WithTop.coe_le_coe.mpr le_top)) hf_der
          (fun t ht ↦ (hM₂ t (hsub ht)).trans (le_max_left _ _))
          (isHBPCCorrect_iff.mp ((isLOHBPCStep_iff.mp (hsol.2 n)).2 m) l)
  intro n hn k l
  have hk_le : Cseq k.1 ≤ C := by
    have := Finset.single_le_sum (fun j _ ↦ hCseq_nn j.1) (Finset.mem_univ k)
    dsimp only [C]; linarith
  by_cases hn0 : n = 0
  · subst hn0; simp only [hsol.1, ↓reduceIte, sub_self, norm_zero]
    dsimp only [C]; nlinarith [sq_nonneg dt]
  · have hmem : timeNode dt (n - 1) + T.nodes l * dt ∈ Set.Icc 0 ode.tend :=
      step_Icc_subset_Icc htend.le hN (by omega : (n - 1) + 1 ≤ N)
        ⟨by nlinarith [(hT_unit l).1], by nlinarith [(hT_unit l).2]⟩
    simp only [hn0, ↓reduceIte]; rw [hw_eq _ hmem]
    have hex_eq : exSt n l = wEx (timeNode dt (n - 1) + T.nodes l * dt) := by simp [exSt, hn0]
    rw [← hex_eq]
    exact (herr_le n k l).trans
      ((hmain k n hn).trans (mul_le_mul_of_nonneg_right hk_le (sq_nonneg dt)))

end LOConvergence

/-- Scalar test initial value problem `w' = w`, `w(0) = 1`, `T_end = 1` with `Φ_I = 0` and
`Φ_E = id`. -/
def expSplitODE : SplitODE ℝ := ⟨0, id, 1, 1⟩
lemma expSplitODE_def : expSplitODE = ⟨0, id, 1, 1⟩ := by rfl

/-- `expSplitODE` satisfies `IsSmoothLipschitz` with constants `(0, 1, 0, 1)`. -/
theorem isSmoothLipschitz_expSplitODE : IsSmoothLipschitz expSplitODE 0 1 0 1 := by
  rw [isSmoothLipschitz_iff]
  refine ⟨contDiff_const, contDiff_id, LipschitzWith.const 0, LipschitzWith.id, ?_, ?_⟩
  · convert LipschitzWith.const (0 : ℝ) using 1; ext x; simp [expSplitODE, SplitODE.dPhii_apply]
  · convert LipschitzWith.id using 1
    ext x; simp [expSplitODE, SplitODE.dPhie_apply, SplitODE.phi_apply]

/-- `Real.exp` is the exact solution of `expSplitODE` on `[0, 1]`. -/
theorem isSplitODESolution_expSplitODE : IsSplitODESolution expSplitODE Real.exp := by
  rw [isSplitODESolution_iff]
  exact ⟨Real.continuous_exp.continuousOn,
    fun t _ ↦ by simpa [expSplitODE, SplitODE.phi_apply] using Real.hasDerivAt_exp t, Real.exp_zero⟩

private lemma expSplitODE_loParallel_rec {kmax : ℕ} {dt : ℝ} {sol : ℕ → Fin (kmax + 1) → Fin 2 → ℝ}
    (hsol : IsLOHBPCTrajectory expSplitODE hbTableau4 kmax dt sol) :
    (∀ n : ℕ, sol n 0 1 = (1 + dt + dt ^ 2 / 2) ^ n) ∧
      (∀ (m : Fin kmax) (n : ℕ), sol (n + 1) m.succ 1 = sol n m.succ 1 +
        (dt / 2 + dt ^ 2 / 12) * sol n m.castSucc 1 +
        (dt / 2 - dt ^ 2 / 12) * sol (n + 1) m.castSucc 1) := by
  rw [isLOHBPCTrajectory_iff] at hsol
  have hphiI : expSplitODE.phiI = 0 := rfl; have hphiE : expSplitODE.phiE = id := rfl
  have hdPhii : ∀ x : ℝ, expSplitODE.dPhii x = 0 := fun x ↦ by
    simp [expSplitODE, SplitODE.dPhii_apply]
  have hdPhie : ∀ x : ℝ, expSplitODE.dPhie x = x := fun x ↦ by
    simp [expSplitODE, SplitODE.dPhie_apply, SplitODE.phi_apply]
  have hlast1 : (Fin.last 1 : Fin 2) = 1 := rfl
  have hpred1 : ∀ n : ℕ, sol n 0 1 = (1 + dt + dt ^ 2 / 2) ^ n := by
    intro n; induction n with
    | zero => simp [hsol.1, expSplitODE]
    | succ n ih =>
      have hp := isHBPCPredict_iff.mp (isLOHBPCStep_iff.mp (hsol.2 n)).1 1
      simp only [hbpcPredictMap_apply, hbTableau4_nodes_one, one_mul, hphiI, hphiE, Pi.zero_apply,
        id_eq, zero_add, hdPhii, hdPhie, sub_zero, smul_eq_mul, hlast1] at hp
      rw [← hp, ih]; ring
  have hpred0 : ∀ n : ℕ, sol (n + 1) 0 0 = (1 + dt + dt ^ 2 / 2) ^ n := fun n ↦ by
    have hp := isHBPCPredict_iff.mp (isLOHBPCStep_iff.mp (hsol.2 n)).1 0
    simp only [hbpcPredictMap_apply, hbTableau4_nodes_zero, zero_mul, smul_eq_mul,
      zero_pow (by norm_num : 2 ≠ 0), zero_div, add_zero, hlast1] at hp
    simpa [hpred1 n] using hp.symm
  have hcorr0 : ∀ (m : Fin kmax) (n : ℕ), sol (n + 1) m.succ 0 = sol n m.succ 1 := fun m n ↦ by
    have hc := isHBPCCorrect_iff.mp ((isLOHBPCStep_iff.mp (hsol.2 n)).2 m) 0
    simpa [hbpcCorrectMap_apply_zero, hlast1] using hc.symm
  refine ⟨hpred1, fun m n ↦ ?_⟩
  have hstage0 : sol (n + 1) m.castSucc 0 = sol n m.castSucc 1 := by
    cases hk : m.1 with
    | zero =>
      have hm0 : m.castSucc = 0 := Fin.ext (by simp [hk])
      rw [hm0, hpred0 n, hpred1 n]
    | succ k' =>
      let m' : Fin kmax := ⟨k', by omega⟩
      have hm' : m'.succ = m.castSucc := Fin.ext (by simp [m', hk])
      rw [← hm', hcorr0 m' n]
  have hc := isHBPCCorrect_iff.mp ((isLOHBPCStep_iff.mp (hsol.2 n)).2 m) 1
  rw [hbpcCorrectMap_apply_ne_zero _ _ _ _ _ (by decide : (1 : Fin 2) ≠ 0),
    rkQuad_apply, Fin.sum_univ_two, Fin.sum_univ_two] at hc
  simp only [hbTableau4_matrix1_one, hbTableau4_matrix2_one_zero, hbTableau4_matrix2_one_one,
    SplitODE.phi_apply, SplitODE.dotPhi_apply, hphiI, hphiE, hdPhii, hdPhie, Pi.zero_apply,
    id_eq, zero_add, sub_zero, smul_eq_mul] at hc
  rw [← hc, hlast1, hstage0]; ring

private lemma loParallel_exp_step_gap {dt : ℝ} (hdt : 0 < dt) (hdt6 : dt ≤ 1 / 6) :
    let a := dt / 2 + dt ^ 2 / 12
    let b := dt / 2 - dt ^ 2 / 12
    0 ≤ a ∧ 0 ≤ b ∧ a + b = dt ∧
      ∀ n : ℕ,
        a * Real.exp (↑n * dt) + b * Real.exp (↑(n + 1) * dt) ≤
          Real.exp (↑(n + 1) * dt) - Real.exp (↑n * dt) := by
  intro a b
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hb : 0 ≤ b := by dsimp only [b]; nlinarith
  have hab : a + b = dt := by dsimp only [a, b]; ring
  refine ⟨ha, hb, hab, fun n ↦ ?_⟩
  have hhexp : Real.exp (↑(n + 1) * dt) = Real.exp (↑n * dt) * Real.exp dt := by
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, Real.exp_add]
  have h1m : a + b * Real.exp dt ≤ Real.exp dt - 1 := by
    suffices h : 1 + a ≤ (1 - b) * Real.exp dt by linarith
    have hexp_ge :
        1 + dt + dt ^ 2 / 2 + dt ^ 3 / 6 + dt ^ 4 / 24 + dt ^ 5 / 120 ≤ Real.exp dt := by
      have hsum := Real.sum_le_exp_of_nonneg hdt.le 6
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hsum
      norm_num [Nat.factorial] at hsum; linarith
    have hid : (1 - b) * (1 + dt + dt ^ 2 / 2 + dt ^ 3 / 6 + dt ^ 4 / 24 + dt ^ 5 / 120) -
        (1 + a) = dt ^ 5 * (1 / 720 - dt / 1440) + dt ^ 7 / 1440 := by dsimp only [a, b]; ring
    have h1mb : 0 ≤ 1 - b := by dsimp only [b]; nlinarith
    have hpoly : 0 ≤ dt ^ 5 * (1 / 720 - dt / 1440) + dt ^ 7 / 1440 :=
      add_nonneg (mul_nonneg (pow_nonneg hdt.le 5) (by linarith)) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hexp_ge h1mb]
  rw [hhexp]
  have hen : 0 < Real.exp (↑n * dt) := Real.exp_pos _
  nlinarith [mul_le_mul_of_nonneg_left h1m hen.le]

private lemma loParallel_expSplitODE_upper {kmax : ℕ} {dt : ℝ} (hdt : 0 < dt)
    (hdt6 : dt ≤ 1 / 6) {sol : ℕ → Fin (kmax + 1) → Fin 2 → ℝ}
    (hsol : IsLOHBPCTrajectory expSplitODE hbTableau4 kmax dt sol) :
    ∀ k : Fin (kmax + 1), ∀ n : ℕ,
      sol n k (Fin.last 1) ≤ Real.exp (↑n * dt) -
        (dt ^ (k.1 + 3) / 6) * ((n.choose (k.1 + 1) : ℕ) : ℝ) := by
  have hrec := expSplitODE_loParallel_rec hsol
  obtain ⟨ha, hb, hab, hgap⟩ := loParallel_exp_step_gap hdt hdt6
  let a : ℝ := dt / 2 + dt ^ 2 / 12
  let b : ℝ := dt / 2 - dt ^ 2 / 12
  have hsol0 : ∀ k : Fin (kmax + 1), sol 0 k (Fin.last 1) = 1 := fun k ↦ by
    have h0 := (isLOHBPCTrajectory_iff.mp hsol).1
    simp [h0, expSplitODE]
  have hlast1 : (Fin.last 1 : Fin 2) = 1 := rfl
  intro k
  induction k using Fin.induction with
  | zero =>
    intro n
    rw [hlast1, hrec.1 n, Fin.val_zero, zero_add]
    set r : ℝ := 1 + dt + dt ^ 2 / 2
    set E : ℝ := Real.exp dt
    have hr_ge : 1 ≤ r := by dsimp only [r]; nlinarith [sq_nonneg dt]
    have hexp_ge : r + dt ^ 3 / 6 ≤ E := by
      have hsum := Real.sum_le_exp_of_nonneg hdt.le 4
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one] at hsum
      norm_num [Nat.factorial] at hsum; dsimp only [r, E]; linarith
    have hEr_ge : r ≤ E := by linarith [pow_pos hdt 3]
    have hE_ge : 1 ≤ E := Real.one_le_exp hdt.le
    have hpow_diff : ∀ m : ℕ, (dt ^ 3 / 6) * (m : ℝ) ≤ E ^ m - r ^ m := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        have hr_pow : 1 ≤ r ^ m := one_le_pow₀ hr_ge
        have hdiff_nn : 0 ≤ E ^ m - r ^ m := le_trans (by positivity) ih
        have hmul1 : (dt ^ 3 / 6) * (m : ℝ) ≤ E * (E ^ m - r ^ m) :=
          le_trans ih (le_mul_of_one_le_left hdiff_nn hE_ge)
        have hmul2 : dt ^ 3 / 6 ≤ (E - r) * r ^ m :=
          le_trans (by linarith : dt ^ 3 / 6 ≤ E - r)
            (le_mul_of_one_le_right (sub_nonneg.mpr hEr_ge) hr_pow)
        have hsplit : E ^ (m + 1) - r ^ (m + 1) = E * (E ^ m - r ^ m) + (E - r) * r ^ m := by
          rw [pow_succ, pow_succ]; ring
        rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, hsplit]
        linarith
    have hEn : Real.exp (↑n * dt) = E ^ n := by rw [← Real.exp_nat_mul]
    rw [hEn, Nat.choose_one_right]; linarith [hpow_diff n]
  | succ m ih =>
    intro n; induction n with
    | zero =>
      rw [hsol0 m.succ, Nat.cast_zero, zero_mul, Real.exp_zero, Fin.val_succ, Nat.choose_zero_succ,
        Nat.cast_zero, mul_zero, sub_zero]
    | succ n ihn =>
      rw [hlast1] at ih ihn ⊢
      have hstep := hrec.2 m n
      have ha_mul : a * sol n m.castSucc 1 ≤ a * (Real.exp (↑n * dt) -
          dt ^ (m.1 + 3) / 6 * ((n.choose (m.1 + 1) : ℕ) : ℝ)) := by
        simpa only [Fin.val_castSucc] using mul_le_mul_of_nonneg_left (ih n) ha
      have hb_mul : b * sol (n + 1) m.castSucc 1 ≤ b * (Real.exp (↑(n + 1) * dt) -
          dt ^ (m.1 + 3) / 6 * (((n + 1).choose (m.1 + 1) : ℕ) : ℝ)) := by
        simpa only [Fin.val_castSucc] using mul_le_mul_of_nonneg_left (ih (n + 1)) hb
      have hchoose_le : ((n.choose (m.1 + 1) : ℕ) : ℝ) ≤ (((n + 1).choose (m.1 + 1) : ℕ) : ℝ) :=
        Nat.cast_le.mpr (Nat.choose_le_choose (m.1 + 1) (Nat.le_succ n))
      have hcoeff_nn : 0 ≤ dt ^ (m.1 + 3) / 6 := by positivity
      have hb_ch : (a + b) * ((n.choose (m.1 + 1) : ℕ) : ℝ) ≤
          a * ((n.choose (m.1 + 1) : ℕ) : ℝ) + b * (((n + 1).choose (m.1 + 1) : ℕ) : ℝ) := by
        rw [add_mul]; exact add_le_add_right (mul_le_mul_of_nonneg_left hchoose_le hb) _
      have hmul_ch : dt ^ (m.1 + 4) / 6 * ((n.choose (m.1 + 1) : ℕ) : ℝ) ≤
          a * (dt ^ (m.1 + 3) / 6 * ((n.choose (m.1 + 1) : ℕ) : ℝ)) +
            b * (dt ^ (m.1 + 3) / 6 * (((n + 1).choose (m.1 + 1) : ℕ) : ℝ)) := by
        have h1 := mul_le_mul_of_nonneg_left hb_ch hcoeff_nn
        have h2 : dt ^ (m.1 + 3) / 6 * ((a + b) * ((n.choose (m.1 + 1) : ℕ) : ℝ)) =
            dt ^ (m.1 + 4) / 6 * ((n.choose (m.1 + 1) : ℕ) : ℝ) := by
          rw [hab, pow_succ']; ring
        have h3 : dt ^ (m.1 + 3) / 6 * (a * ((n.choose (m.1 + 1) : ℕ) : ℝ) +
            b * (((n + 1).choose (m.1 + 1) : ℕ) : ℝ)) =
            a * (dt ^ (m.1 + 3) / 6 * ((n.choose (m.1 + 1) : ℕ) : ℝ)) +
              b * (dt ^ (m.1 + 3) / 6 * (((n + 1).choose (m.1 + 1) : ℕ) : ℝ)) := by ring
        linarith
      have hgapn := hgap n
      have hcomb : a * (Real.exp (↑n * dt) - dt ^ (m.1 + 3) / 6 * ((n.choose (m.1 + 1) : ℕ) : ℝ)) +
          b * (Real.exp (↑(n + 1) * dt) -
            dt ^ (m.1 + 3) / 6 * (((n + 1).choose (m.1 + 1) : ℕ) : ℝ)) ≤
          Real.exp (↑(n + 1) * dt) - Real.exp (↑n * dt) -
            dt ^ (m.1 + 4) / 6 * ((n.choose (m.1 + 1) : ℕ) : ℝ) := by
        have hexp : a * (Real.exp (↑n * dt) -
            dt ^ (m.1 + 3) / 6 * ((n.choose (m.1 + 1) : ℕ) : ℝ)) +
            b * (Real.exp (↑(n + 1) * dt) -
              dt ^ (m.1 + 3) / 6 * (((n + 1).choose (m.1 + 1) : ℕ) : ℝ)) =
            (a * Real.exp (↑n * dt) + b * Real.exp (↑(n + 1) * dt)) -
              (a * (dt ^ (m.1 + 3) / 6 * ((n.choose (m.1 + 1) : ℕ) : ℝ)) +
                b * (dt ^ (m.1 + 3) / 6 * (((n + 1).choose (m.1 + 1) : ℕ) : ℝ))) := by ring
        change a * Real.exp (↑n * dt) + b * Real.exp (↑(n + 1) * dt) ≤
          Real.exp (↑(n + 1) * dt) - Real.exp (↑n * dt) at hgapn
        linarith
      have hpascal : (((n + 1).choose (m.1 + 2) : ℕ) : ℝ) =
          ((n.choose (m.1 + 2) : ℕ) : ℝ) + ((n.choose (m.1 + 1) : ℕ) : ℝ) := by
        exact_mod_cast (by rw [Nat.choose_succ_succ, Nat.add_comm] :
          (n + 1).choose (m.1 + 2) = n.choose (m.1 + 2) + n.choose (m.1 + 1))
      have hpow_eq : dt ^ (m.succ.1 + 3) = dt ^ (m.1 + 4) := by simp [Fin.val_succ]
      have hch_eq : (n + 1).choose (m.succ.1 + 1) = (n + 1).choose (m.1 + 2) := by
        simp [Fin.val_succ]
      have hpow_ihn : dt ^ (m.succ.1 + 3) = dt ^ (m.1 + 4) := hpow_eq
      have hch_ihn : n.choose (m.succ.1 + 1) = n.choose (m.1 + 2) := by simp [Fin.val_succ]
      rw [hpow_ihn, hch_ihn] at ihn
      rw [hpow_eq, hch_eq, hpascal]
      change sol (n + 1) m.succ 1 = sol n m.succ 1 + a * sol n m.castSucc 1 +
        b * sol (n + 1) m.castSucc 1 at hstep
      linarith

private lemma choose_ge_pow_div_factorial {N m : ℕ} (hm : 2 * m ≤ N + 1) :
    ((N : ℝ) / 2) ^ m / (m.factorial : ℝ) ≤ (N.choose m : ℝ) := by
  have hm_fac : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  rw [div_le_iff₀ hm_fac]
  have hdesc_nat : m.factorial * N.choose m = ∏ i ∈ Finset.range m, (N - i) :=
    (Nat.descFactorial_eq_factorial_mul_choose N m).symm.trans
      (Nat.descFactorial_eq_prod_range N m)
  have hdesc : ((N.choose m : ℕ) : ℝ) * (m.factorial : ℝ) =
      ∏ i ∈ Finset.range m, ((N - i : ℕ) : ℝ) := by
    rw [mul_comm]; exact_mod_cast hdesc_nat
  rw [hdesc]
  have hrange : ∀ k : ℕ, 2 * k ≤ N + 1 →
      ((N : ℝ) / 2) ^ k ≤ ∏ i ∈ Finset.range k, ((N - i : ℕ) : ℝ) := by
    intro k hk; induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, pow_succ]
      have hstep : (N : ℝ) / 2 ≤ ((N - k : ℕ) : ℝ) := by
        have hkN : k ≤ N := by omega
        rw [Nat.cast_sub hkN, div_le_iff₀ zero_lt_two]
        have h2k : 2 * (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 * k ≤ N)
        linarith
      exact mul_le_mul (ih (by omega)) hstep (by positivity) (by positivity)
  exact hrange m hm

/-- Rigorous overall second-order barrier for `LO-Parallel` (`sec_parallel.tex:64`,
`sec_numerics.tex:389`): for `hbTableau4` (`q = 4`) and EVERY `kmax : ℕ`, the overall final-iterate
readout `sol N (Fin.last kmax) (Fin.last 1)` (`loApprox`) on `expSplitODE` at `T_end = 1` is NOT
$O(\Delta t^3)$ convergent. -/
theorem loParallel_not_third_order (kmax : ℕ) :
    ¬ ∃ C dt₀ : ℝ, 0 < dt₀ ∧ ∀ {N : ℕ}, 0 < N → stepSize 1 N ≤ dt₀ →
      ∀ sol : ℕ → Fin (kmax + 1) → Fin 2 → ℝ,
        IsLOHBPCTrajectory expSplitODE hbTableau4 kmax (stepSize 1 N) sol →
          |sol N (Fin.last kmax) (Fin.last 1) - Real.exp 1| ≤ C * (stepSize 1 N) ^ 3 := by
  rintro ⟨C, dt₀, hdt₀, hbound⟩
  let D : ℝ := 6 * 2 ^ (kmax + 1) * ((kmax + 1).factorial : ℝ)
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  obtain ⟨N, hN_gt⟩ := exists_nat_gt
    (max (max 6 (1 / dt₀)) (max (2 * (kmax : ℝ) + 1) (D * max C 0)))
  have h6 : (6 : ℝ) < (N : ℝ) := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hN_gt
  have hN_pos : 0 < N := by exact_mod_cast (by linarith : (0 : ℝ) < (N : ℝ))
  have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  set dt : ℝ := stepSize 1 N with hdt_def
  have hdt_pos : 0 < dt := stepSize_pos zero_lt_one hN_pos
  have hNdt : (N : ℝ) * dt = 1 := by rw [hdt_def, stepSize_apply]; field_simp
  have hdt_le_dt₀ : dt ≤ dt₀ := by
    have h1 := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hN_gt
    rw [hdt_def, stepSize_apply, div_le_iff₀ hNR_pos]; linarith [(div_lt_iff₀ hdt₀).mp h1]
  have hdt_le_six : dt ≤ 1 / 6 := by rw [hdt_def, stepSize_apply, div_le_iff₀ hNR_pos]; linarith
  have hkN : 2 * (kmax + 1) ≤ N + 1 := by
    have h1 : 2 * (kmax : ℝ) + 1 < (N : ℝ) :=
      lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hN_gt
    exact_mod_cast (by linarith : (2 : ℝ) * (↑kmax + 1) ≤ ↑N + 1)
  have hCD : C * dt < 1 / D := by
    have h1 := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hN_gt
    have hCN : C * (N : ℝ)⁻¹ < 1 / D := by
      rw [lt_div_iff₀ hD_pos, mul_assoc]
      calc C * ((N : ℝ)⁻¹ * D) = (C * D) * (N : ℝ)⁻¹ := by ring
        _ ≤ (max C 0 * D) * (N : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_left _ _) hD_pos.le) (inv_nonneg.mpr hNR_pos.le)
        _ = (D * max C 0) * (N : ℝ)⁻¹ := by ring
        _ < (N : ℝ) * (N : ℝ)⁻¹ := mul_lt_mul_of_pos_right h1 (inv_pos.mpr hNR_pos)
        _ = 1 := mul_inv_cancel₀ hNR_pos.ne'
    simpa [dt, stepSize_apply, div_eq_mul_inv] using hCN
  rcases isSmoothLipschitz_iff.mp isSmoothLipschitz_expSplitODE with ⟨_, _, hI0, _, hdI0, _⟩
  obtain ⟨sol, htraj, -⟩ := existsUnique_isLOHBPCTrajectory expSplitODE hbTableau4 dt hI0 hdI0
    hbTableau4_isInUnitInterval (θ := 0) ⟨le_rfl, zero_lt_one⟩ (by simp) kmax
  have hup := loParallel_expSplitODE_upper hdt_pos hdt_le_six htraj (Fin.last kmax) N
  rw [Fin.val_last, hNdt] at hup
  have hchoose := choose_ge_pow_div_factorial hkN
  have hdrop : dt ^ 2 / D ≤ (dt ^ (kmax + 3) / 6) * ((N.choose (kmax + 1) : ℕ) : ℝ) := by
    have hterm_eq : dt ^ 2 / D =
        (dt ^ (kmax + 3) / 6) * (((N : ℝ) / 2) ^ (kmax + 1) / ((kmax + 1).factorial : ℝ)) := by
      have hpow_eq : (N : ℝ) ^ (kmax + 1) * dt ^ (kmax + 1) = 1 := by
        rw [← mul_pow, hNdt, one_pow]
      have hpow_split : dt ^ (kmax + 3) = dt ^ 2 * dt ^ (kmax + 1) := by ring
      dsimp only [D]
      calc dt ^ 2 / (6 * 2 ^ (kmax + 1) * ((kmax + 1).factorial : ℝ))
          = dt ^ 2 * ((N : ℝ) ^ (kmax + 1) * dt ^ (kmax + 1)) /
              (6 * 2 ^ (kmax + 1) * ((kmax + 1).factorial : ℝ)) := by rw [hpow_eq, mul_one]
        _ = (dt ^ (kmax + 3) / 6) *
              (((N : ℝ) / 2) ^ (kmax + 1) / ((kmax + 1).factorial : ℝ)) := by
            rw [hpow_split, div_pow]; ring
    rw [hterm_eq]
    exact mul_le_mul_of_nonneg_left hchoose (by positivity)
  have hgap_nonneg : 0 ≤ Real.exp 1 - sol N (Fin.last kmax) (Fin.last 1) := by
    have hdrop_nn : 0 ≤ dt ^ 2 / D := by positivity
    linarith [hdrop, hup]
  have hgap_lb : dt ^ 2 / D ≤ |sol N (Fin.last kmax) (Fin.last 1) - Real.exp 1| := by
    rw [abs_sub_comm, abs_of_nonneg hgap_nonneg]; linarith
  have habs_ub := hbound hN_pos hdt_le_dt₀ sol htraj
  have hlt : C * dt ^ 3 < dt ^ 2 / D := by
    calc C * dt ^ 3 = (C * dt) * dt ^ 2 := by ring
      _ < (1 / D) * dt ^ 2 := mul_lt_mul_of_pos_right hCD (sq_pos_of_pos hdt_pos)
      _ = dt ^ 2 / D := by ring
  linarith

/-- Formulation of `loParallel_not_third_order` directly in terms of the constructive readout
`loApprox`. -/
theorem loParallel_approx_not_third_order (kmax : ℕ) :
    ¬ ∃ C dt₀ : ℝ, 0 < dt₀ ∧ ∀ {N : ℕ}, 0 < N → stepSize 1 N ≤ dt₀ →
      |(let L := isSmoothLipschitz_iff.mp isSmoothLipschitz_expSplitODE
        loApprox expSplitODE hbTableau4 (stepSize 1 N) L.2.2.1 L.2.2.2.2.1
          hbTableau4_isInUnitInterval (θ := 0) ⟨le_rfl, zero_lt_one⟩ (by simp) kmax N) -
          Real.exp 1| ≤ C * (stepSize 1 N) ^ 3 := by
  intro ⟨C, dt₀, hdt₀, hbound⟩
  refine loParallel_not_third_order kmax ⟨C, dt₀, hdt₀, fun {N} hN hdt sol htraj ↦ ?_⟩
  rcases isSmoothLipschitz_iff.mp isSmoothLipschitz_expSplitODE with ⟨_, _, hI0, _, hdI0, _⟩
  have heq := eq_loTraj_of_isLOHBPCTrajectory expSplitODE hbTableau4 (stepSize 1 N) hI0 hdI0
    hbTableau4_isInUnitInterval (θ := 0) ⟨le_rfl, zero_lt_one⟩ (by simp) htraj
  have hNbound := hbound hN hdt
  convert hNbound using 1
  simp only [heq]
  rfl

end Papers.arxiv_2101_07846
