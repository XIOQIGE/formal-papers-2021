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

public import Papers.arxiv_2109_10489.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Latency Modeling and Optimization Reformulations (`arXiv:2109.10489v1`, Sections 2.2, 3.2, 4, 5)

Formalizes the uplink latency model, the joint routing and resource allocation MINLP
$\mathscr{P}_1$, and its exact integer and continuous relaxation reformulations $\mathscr{P}_2$,
$\mathscr{P}_4$ from Thinh Quang Dinh, Diep N. Nguyen, Dinh Thai Hoang, Pham Tran Vu, and Eryk
Dutkiewicz, *"Enabling Large-Scale Federated Learning over Wireless Edge Networks"*
(`arXiv:2109.10489v1`):

- **Edge fronthaul and backhaul latency** (Sections 2.2 & 3.2, Eqs. (5)--(6), (11)): fronthaul
  bottleneck latency $T^{\mathrm{u,fr}}_m = \max_{k \in \mathcal{K}_m} \{D a_{km} / r_{km}\}$,
  non-INA vs. INA backhaul latencies $\gamma_m$ and $\gamma'_m$, monotonicity
  $\gamma'_m \le \gamma_m$, and system-wide uplink latency $T^{\mathrm{u}}(\mathbf{A}, \mathbf{R})$.
- **Joint optimization problem $\mathscr{P}_1$ and equal-rate optimality** (Section 4, Eq. (13) &
  Section 5, Lemma 1 / `\label{lemma:2}`): for any binary association $\mathbf{A}$ with
  $|\mathcal{K}_m| > 0$, equal fronthaul allocation $r_{km} = B^{\mathrm{fr}}_m / |\mathcal{K}_m|$
  minimizes $T^{\mathrm{u}}_m$ (`lemma1_enUplinkLatency_lower_bound`,
  `enUplinkLatencyINC_equalRateAlloc`).
- **Reduced integer program $\mathscr{P}_2$ and Lemma 2** (Section 5, Eqs. (14)--(15)): exact
  recovery of an optimal $(\mathbf{A}^*, \mathbf{R}^*)$ for $\mathscr{P}_1$ from an optimal
  $\mathbf{A}^{**}$ for $\mathscr{P}_2$ (`lemma2_optimal_P1_of_optimal_P2`).
- **Epigraph reformulation $\mathscr{P}_3$ and continuous relaxation $\mathscr{P}_4$** (Section 5,
  Eqs. (16)--(18)): exact equivalence between $\mathscr{P}_2$ and $\mathscr{P}_3$
  (`p2_to_p3_feasible`, `p3_to_p2_lower_bound`) and relaxation lower bound
  (`p4_lower_bound_of_p2`).

## Main declarations

- `Papers.arxiv_2109_10489.enFronthaulLatency`,
  `Papers.arxiv_2109_10489.enBackhaulLatencyNonINC`,
  `Papers.arxiv_2109_10489.enBackhaulLatencyINC`,
  `Papers.arxiv_2109_10489.enUplinkLatencyINC`,
  `Papers.arxiv_2109_10489.totalUplinkLatencyINC`: uplink latency model with and without INA.
- `Papers.arxiv_2109_10489.IsFeasibleP1`, `Papers.arxiv_2109_10489.IsOptimalP1`,
  `Papers.arxiv_2109_10489.equalRateAlloc`,
  `Papers.arxiv_2109_10489.lemma1_enUplinkLatency_lower_bound`: Problem $\mathscr{P}_1$ and
  Lemma 1.
- `Papers.arxiv_2109_10489.reducedEnLatency`, `Papers.arxiv_2109_10489.reducedTotalLatency`,
  `Papers.arxiv_2109_10489.IsOptimalP2`,
  `Papers.arxiv_2109_10489.lemma2_optimal_P1_of_optimal_P2`: Problem $\mathscr{P}_2$ and Lemma 2.
- `Papers.arxiv_2109_10489.IsFeasibleP3`, `Papers.arxiv_2109_10489.IsFractionalAssocMatrix`,
  `Papers.arxiv_2109_10489.IsFeasibleP4`, `Papers.arxiv_2109_10489.IsOptimalP4`,
  `Papers.arxiv_2109_10489.p4_lower_bound_of_p2`: epigraph reformulation $\mathscr{P}_3$ and
  continuous relaxation $\mathscr{P}_4$.

## Source correspondence

- Section 2.2, Eqs. (5)--(6) (`camera_proof.tex`, lines 366--377): `enFronthaulLatency`,
  `enBackhaulLatencyNonINC`, `enUplinkLatencyNonINC`.
- Section 3.2, Eq. (11) (`camera_proof.tex`, lines 404--408): `enBackhaulLatencyINC`,
  `enBackhaulLatencyINC_le_nonINC`.
- Section 4, Eqs. (12)--(13) (`camera_proof.tex`, lines 411--425): `totalUplinkLatencyINC`,
  `IsFeasibleP1`.
- Section 5, Lemma 1, Eqs. (14)--(18), Lemma 2 (`camera_proof.tex`,
  lines 435--487): `lemma1_enUplinkLatency_lower_bound`, `reducedTotalLatency`,
  `lemma2_optimal_P1_of_optimal_P2`, `IsFeasibleP3`, `IsFeasibleP4`, `p4_lower_bound_of_p2`.

## Formalization Notes

- Eqs. (17b)--(17c) (`camera_proof.tex`, lines 476--477) write upper-bound inequalities
  $\gamma_m \le D / B^{\mathrm{bk}}_m$ and $\gamma_m \le D \sum_k a_{km} / B^{\mathrm{bk}}_m$ in a
  minimization over $(y, \bm{\gamma}, \mathbf{A})$; `IsFeasibleP3` and `IsFeasibleP4` enforce the
  intended backhaul latency equality $\gamma_m = \min\{D / B^{\mathrm{bk}}_m,
  D \sum_k a_{km} /
  B^{\mathrm{bk}}_m\}$ from Eq. (11) / line 469 (see `README.md#formalization-notes` and
  `BenchmarksAndErrata.lean`).
-/

public section

namespace Papers.arxiv_2109_10489

/-! ### Sections 2.2 & 3.2: Fronthaul, Backhaul, and Total Uplink Latency -/

section UplinkLatency

/-- Uplink fronthaul communication latency `T^{u,fr}_m = max_{k ∈ K_m} (D * a_{km} / r_{km})` at
edge node `m` (`0` if `K_m = ∅`). -/
noncomputable def enFronthaulLatency {K M : ℕ} (net : EdgeFLNetwork M)
    (A R : Matrix (Fin K) (Fin M) ℝ) (m : Fin M) : ℝ :=
  if h : (assocUsers A m).Nonempty then
    (assocUsers A m).sup' h fun k ↦ net.modelSize * (A k m / R k m)
  else
    0

/-- Definitional unfolding of `enFronthaulLatency`. -/
lemma enFronthaulLatency_def {K M : ℕ} (net : EdgeFLNetwork M)
    (A R : Matrix (Fin K) (Fin M) ℝ) (m : Fin M) :
    enFronthaulLatency net A R m =
      if h : (assocUsers A m).Nonempty then
        (assocUsers A m).sup' h fun k ↦ net.modelSize * (A k m / R k m)
      else
        0 := by
  rfl

/-- When no users are associated with edge node `m`, `enFronthaulLatency` is `0`. -/
@[simp]
lemma enFronthaulLatency_eq_zero_of_not_nonempty {K M : ℕ} (net : EdgeFLNetwork M)
    (A R : Matrix (Fin K) (Fin M) ℝ) (m : Fin M) (h : ¬ (assocUsers A m).Nonempty) :
    enFronthaulLatency net A R m = 0 := by
  rw [enFronthaulLatency_def]
  split_ifs
  rfl

/-- Evaluation rule for `enFronthaulLatency` when `assocUsers A m` is nonempty. -/
lemma enFronthaulLatency_eq_sup' {K M : ℕ} (net : EdgeFLNetwork M)
    (A R : Matrix (Fin K) (Fin M) ℝ) (m : Fin M) (h : (assocUsers A m).Nonempty) :
    enFronthaulLatency net A R m =
      (assocUsers A m).sup' h fun k ↦ net.modelSize / R k m := by
  rw [enFronthaulLatency_def]
  split_ifs
  refine Finset.sup'_congr h rfl fun k hk ↦ ?_
  rw [(mem_assocUsers_iff A m k).mp hk, one_div, mul_comm, inv_mul_eq_div]

/-- Individual user fronthaul latency lower-bounds `enFronthaulLatency`. -/
lemma div_le_enFronthaulLatency {K M : ℕ} (net : EdgeFLNetwork M)
    (A R : Matrix (Fin K) (Fin M) ℝ) (m : Fin M) {k : Fin K} (hk : k ∈ assocUsers A m) :
    net.modelSize / R k m ≤ enFronthaulLatency net A R m := by
  have hne : (assocUsers A m).Nonempty := ⟨k, hk⟩
  rw [enFronthaulLatency_eq_sup' net A R m hne]
  exact Finset.le_sup' (fun j ↦ net.modelSize / R j m) hk

/-- Nonnegativity of `enFronthaulLatency` when associated rates are nonnegative. -/
lemma enFronthaulLatency_nonneg {K M : ℕ} (net : EdgeFLNetwork M)
    (A R : Matrix (Fin K) (Fin M) ℝ) (m : Fin M)
    (hR : ∀ k ∈ assocUsers A m, 0 ≤ R k m) :
    0 ≤ enFronthaulLatency net A R m := by
  by_cases hne : (assocUsers A m).Nonempty
  · obtain ⟨k, hk⟩ := hne
    exact (div_nonneg net.modelSize_pos.le (hR k hk)).trans
      (div_le_enFronthaulLatency net A R m hk)
  · simp [hne]

/-- Backhaul transmission latency `γ_m = (D * ∑_{k ∈ K_m} a_{km}) / B^{bk}_m` without in-network
aggregation. -/
noncomputable def enBackhaulLatencyNonINC {K M : ℕ} (net : EdgeFLNetwork M)
    (A : Matrix (Fin K) (Fin M) ℝ) (m : Fin M) : ℝ :=
  net.modelSize * (∑ k ∈ assocUsers A m, A k m) / net.backhaulCap m

/-- Definitional unfolding of `enBackhaulLatencyNonINC`. -/
lemma enBackhaulLatencyNonINC_def {K M : ℕ} (net : EdgeFLNetwork M)
    (A : Matrix (Fin K) (Fin M) ℝ) (m : Fin M) :
    enBackhaulLatencyNonINC net A m =
      net.modelSize * (∑ k ∈ assocUsers A m, A k m) / net.backhaulCap m := by
  rfl

/-- Evaluation rule for `enBackhaulLatencyNonINC`. -/
@[simp]
lemma enBackhaulLatencyNonINC_apply {K M : ℕ} (net : EdgeFLNetwork M)
    (A : Matrix (Fin K) (Fin M) ℝ) (m : Fin M) :
    enBackhaulLatencyNonINC net A m =
      net.modelSize * ((assocUsers A m).card : ℝ) / net.backhaulCap m := by
  rw [enBackhaulLatencyNonINC_def]
  have hsum : (∑ k ∈ assocUsers A m, A k m) = ((assocUsers A m).card : ℝ) := by
    calc
      (∑ k ∈ assocUsers A m, A k m) = ∑ _k ∈ assocUsers A m, (1 : ℝ) :=
        Finset.sum_congr rfl fun k hk ↦ (mem_assocUsers_iff A m k).mp hk
      _ = ((assocUsers A m).card : ℝ) := by simp
  rw [hsum]

/-- Total uplink latency `T^u_m = T^{u,fr}_m + γ_m` of edge node `m` without in-network
aggregation. -/
noncomputable def enUplinkLatencyNonINC {K M : ℕ} (net : EdgeFLNetwork M)
    (A R : Matrix (Fin K) (Fin M) ℝ) (m : Fin M) : ℝ :=
  enFronthaulLatency net A R m + enBackhaulLatencyNonINC net A m

/-- Definitional unfolding of `enUplinkLatencyNonINC`. -/
lemma enUplinkLatencyNonINC_def {K M : ℕ} (net : EdgeFLNetwork M)
    (A R : Matrix (Fin K) (Fin M) ℝ) (m : Fin M) :
    enUplinkLatencyNonINC net A R m =
      enFronthaulLatency net A R m + enBackhaulLatencyNonINC net A m := by
  rfl

/-- Revised backhaul latency `γ'_m = min(D / B^{bk}_m, (D * ∑_{k ∈ K_m} a_{km}) / B^{bk}_m)`
under the in-network aggregation protocol. -/
noncomputable def enBackhaulLatencyINC {K M : ℕ} (net : EdgeFLNetwork M)
    (A : Matrix (Fin K) (Fin M) ℝ) (m : Fin M) : ℝ :=
  min (net.modelSize / net.backhaulCap m)
    (net.modelSize * (∑ k ∈ assocUsers A m, A k m) / net.backhaulCap m)

/-- Definitional unfolding of `enBackhaulLatencyINC`. -/
lemma enBackhaulLatencyINC_def {K M : ℕ} (net : EdgeFLNetwork M)
    (A : Matrix (Fin K) (Fin M) ℝ) (m : Fin M) :
    enBackhaulLatencyINC net A m =
      min (net.modelSize / net.backhaulCap m)
        (net.modelSize * (∑ k ∈ assocUsers A m, A k m) / net.backhaulCap m) := by
  rfl

/-- Evaluation rule for `enBackhaulLatencyINC` in terms of `(assocUsers A m).card`. -/
@[simp]
lemma enBackhaulLatencyINC_apply {K M : ℕ} (net : EdgeFLNetwork M)
    (A : Matrix (Fin K) (Fin M) ℝ) (m : Fin M) :
    enBackhaulLatencyINC net A m =
      min (net.modelSize / net.backhaulCap m)
        (net.modelSize * ((assocUsers A m).card : ℝ) / net.backhaulCap m) := by
  rw [enBackhaulLatencyINC_def, ← enBackhaulLatencyNonINC_def, enBackhaulLatencyNonINC_apply]

/-- Nonnegativity of `enBackhaulLatencyINC`. -/
lemma enBackhaulLatencyINC_nonneg {K M : ℕ} (net : EdgeFLNetwork M)
    (A : Matrix (Fin K) (Fin M) ℝ) (m : Fin M) :
    0 ≤ enBackhaulLatencyINC net A m := by
  rw [enBackhaulLatencyINC_apply]
  refine le_min (div_nonneg net.modelSize_pos.le (net.backhaulCap_pos m).le) ?_
  have hD : 0 ≤ net.modelSize := net.modelSize_pos.le
  have hB : 0 ≤ net.backhaulCap m := (net.backhaulCap_pos m).le
  positivity

/-- Upper bound `enBackhaulLatencyINC net A m ≤ D / B^{bk}_m`. -/
lemma enBackhaulLatencyINC_le_div {K M : ℕ} (net : EdgeFLNetwork M)
    (A : Matrix (Fin K) (Fin M) ℝ) (m : Fin M) :
    enBackhaulLatencyINC net A m ≤ net.modelSize / net.backhaulCap m := by
  rw [enBackhaulLatencyINC_def]
  exact min_le_left _ _

/-- When edge node `m` has no associated users, `enBackhaulLatencyINC net A m = 0`. -/
lemma enBackhaulLatencyINC_eq_zero_of_card_eq_zero {K M : ℕ} (net : EdgeFLNetwork M)
    (A : Matrix (Fin K) (Fin M) ℝ) (m : Fin M) (h : (assocUsers A m).card = 0) :
    enBackhaulLatencyINC net A m = 0 := by
  rw [enBackhaulLatencyINC_apply, h, Nat.cast_zero, mul_zero, zero_div]
  exact min_eq_right (div_nonneg net.modelSize_pos.le (net.backhaulCap_pos m).le)

/-- When edge node `m` has at least one associated user,
`enBackhaulLatencyINC net A m = D / B^{bk}_m`. -/
lemma enBackhaulLatencyINC_eq_div_of_card_pos {K M : ℕ} (net : EdgeFLNetwork M)
    (A : Matrix (Fin K) (Fin M) ℝ) (m : Fin M) (h : 0 < (assocUsers A m).card) :
    enBackhaulLatencyINC net A m = net.modelSize / net.backhaulCap m := by
  rw [enBackhaulLatencyINC_apply]
  have h1 : (1 : ℝ) ≤ ((assocUsers A m).card : ℝ) := by exact_mod_cast h
  have hle : net.modelSize / net.backhaulCap m ≤
      net.modelSize * ((assocUsers A m).card : ℝ) / net.backhaulCap m :=
    div_le_div_of_nonneg_right
      (le_mul_of_one_le_right net.modelSize_pos.le h1) (net.backhaulCap_pos m).le
  exact min_eq_left hle

/-- In-network aggregation never increases backhaul latency (`γ'_m ≤ γ_m`). -/
lemma enBackhaulLatencyINC_le_nonINC {K M : ℕ} (net : EdgeFLNetwork M)
    (A : Matrix (Fin K) (Fin M) ℝ) (m : Fin M) :
    enBackhaulLatencyINC net A m ≤ enBackhaulLatencyNonINC net A m := by
  rw [enBackhaulLatencyINC_def, enBackhaulLatencyNonINC_def]
  exact min_le_right _ _

/-- Total uplink latency `T^u_m = T^{u,fr}_m + γ'_m` at edge node `m` under INA. -/
noncomputable def enUplinkLatencyINC {K M : ℕ} (net : EdgeFLNetwork M)
    (A R : Matrix (Fin K) (Fin M) ℝ) (m : Fin M) : ℝ :=
  enFronthaulLatency net A R m + enBackhaulLatencyINC net A m

/-- Definitional unfolding of `enUplinkLatencyINC`. -/
lemma enUplinkLatencyINC_def {K M : ℕ} (net : EdgeFLNetwork M)
    (A R : Matrix (Fin K) (Fin M) ℝ) (m : Fin M) :
    enUplinkLatencyINC net A R m =
      enFronthaulLatency net A R m + enBackhaulLatencyINC net A m := by
  rfl

/-- Evaluation rule for `enUplinkLatencyINC`. -/
@[simp]
lemma enUplinkLatencyINC_apply {K M : ℕ} (net : EdgeFLNetwork M)
    (A R : Matrix (Fin K) (Fin M) ℝ) (m : Fin M) :
    enUplinkLatencyINC net A R m =
      enFronthaulLatency net A R m + enBackhaulLatencyINC net A m := by
  rfl

/-- When edge node `m` has no associated users, `enUplinkLatencyINC net A R m = 0`. -/
lemma enUplinkLatencyINC_eq_zero_of_not_nonempty {K M : ℕ} (net : EdgeFLNetwork M)
    (A R : Matrix (Fin K) (Fin M) ℝ) (m : Fin M) (h : ¬ (assocUsers A m).Nonempty) :
    enUplinkLatencyINC net A R m = 0 := by
  have hcard : (assocUsers A m).card = 0 :=
    Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp h)
  rw [enUplinkLatencyINC_apply, enFronthaulLatency_eq_zero_of_not_nonempty net A R m h,
    enBackhaulLatencyINC_eq_zero_of_card_eq_zero net A m hcard, add_zero]

/-- Nonnegativity of `enUplinkLatencyINC` when associated rates are nonnegative. -/
lemma enUplinkLatencyINC_nonneg {K M : ℕ} (net : EdgeFLNetwork M)
    (A R : Matrix (Fin K) (Fin M) ℝ) (m : Fin M)
    (hR : ∀ k ∈ assocUsers A m, 0 ≤ R k m) :
    0 ≤ enUplinkLatencyINC net A R m :=
  add_nonneg (enFronthaulLatency_nonneg net A R m hR) (enBackhaulLatencyINC_nonneg net A m)

/-- System-wide uplink aggregation latency `T^u(A, R) = max_m (T^{u,fr}_m + γ'_m)` under INA. -/
noncomputable def totalUplinkLatencyINC {K M : ℕ} (net : EdgeFLNetwork M)
    (A R : Matrix (Fin K) (Fin M) ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin M)).Nonempty then
    Finset.univ.sup' h (enUplinkLatencyINC net A R)
  else
    0

/-- Definitional unfolding of `totalUplinkLatencyINC`. -/
lemma totalUplinkLatencyINC_def {K M : ℕ} (net : EdgeFLNetwork M)
    (A R : Matrix (Fin K) (Fin M) ℝ) :
    totalUplinkLatencyINC net A R =
      if h : (Finset.univ : Finset (Fin M)).Nonempty then
        Finset.univ.sup' h (enUplinkLatencyINC net A R)
      else
        0 := by
  rfl

/-- Evaluation rule for `totalUplinkLatencyINC` when `0 < M`. -/
lemma totalUplinkLatencyINC_eq_sup' {K M : ℕ} [NeZero M] (net : EdgeFLNetwork M)
    (A R : Matrix (Fin K) (Fin M) ℝ) :
    totalUplinkLatencyINC net A R =
      Finset.univ.sup' Finset.univ_nonempty (enUplinkLatencyINC net A R) := by
  rw [totalUplinkLatencyINC_def]
  split_ifs with h
  · rfl
  · exact (h Finset.univ_nonempty).elim

/-- Upper-bound characterization for `totalUplinkLatencyINC`: `totalUplinkLatencyINC net A R ≤ T`
holds for `0 ≤ T` iff `enUplinkLatencyINC net A R m ≤ T` for every `m : Fin M`. -/
lemma totalUplinkLatencyINC_le_iff {K M : ℕ} (net : EdgeFLNetwork M)
    (A R : Matrix (Fin K) (Fin M) ℝ) {T : ℝ} (hT : 0 ≤ T) :
    totalUplinkLatencyINC net A R ≤ T ↔ ∀ m : Fin M, enUplinkLatencyINC net A R m ≤ T := by
  rw [totalUplinkLatencyINC_def]
  split_ifs with hM
  · exact ⟨fun h m ↦ (Finset.le_sup' (enUplinkLatencyINC net A R) (Finset.mem_univ m)).trans h,
      fun h ↦ Finset.sup'_le _ _ fun m _ ↦ h m⟩
  · exact ⟨fun _ m ↦ (hM ⟨m, Finset.mem_univ m⟩).elim, fun _ ↦ hT⟩

end UplinkLatency

/-! ### Sections 4 & 5: Optimization Formulations P1--P4 and Lemmas 1 & 2 -/

section OptimizationFormulations

/-- Feasibility predicate for Problem `P_1` (Eq. (13)): `A` is a valid binary association matrix,
the sum of allocated uplink rates at each edge node `m` is at most `B^{fr}_m`, and every rate entry
lies in `[0, B^{fr}_m]`. -/
def IsFeasibleP1 {K M : ℕ} (net : EdgeFLNetwork M)
    (A R : Matrix (Fin K) (Fin M) ℝ) : Prop :=
  IsAssocMatrix A ∧
    (∀ m : Fin M, ∑ k ∈ assocUsers A m, R k m ≤ net.fronthaulCap m) ∧
    ∀ k : Fin K, ∀ m : Fin M, R k m ∈ Set.Icc 0 (net.fronthaulCap m)

/-- Definitional unfolding of `IsFeasibleP1`. -/
lemma isFeasibleP1_def {K M : ℕ} (net : EdgeFLNetwork M) (A R : Matrix (Fin K) (Fin M) ℝ) :
    IsFeasibleP1 net A R =
      (IsAssocMatrix A ∧
        (∀ m : Fin M, ∑ k ∈ assocUsers A m, R k m ≤ net.fronthaulCap m) ∧
        ∀ k : Fin K, ∀ m : Fin M, R k m ∈ Set.Icc 0 (net.fronthaulCap m)) := by
  rfl

/-- Guard ensuring that every associated user `k ∈ assocUsers A m` receives a strictly positive
fronthaul data rate `0 < R k m` (excluding zero-rate links where `D / 0` would totalize to `0`). -/
def HasPositiveAssocRates {K M : ℕ} (A R : Matrix (Fin K) (Fin M) ℝ) : Prop :=
  ∀ m : Fin M, ∀ k ∈ assocUsers A m, 0 < R k m

/-- Definitional unfolding of `HasPositiveAssocRates`. -/
lemma hasPositiveAssocRates_def {K M : ℕ} (A R : Matrix (Fin K) (Fin M) ℝ) :
    HasPositiveAssocRates A R = ∀ m : Fin M, ∀ k ∈ assocUsers A m, 0 < R k m := by
  rfl

/-- Equal fronthaul rate allocation `r_{km} = B^{fr}_m / |K_m|` for `k ∈ K_m` and `0` otherwise. -/
noncomputable def equalRateAlloc {K M : ℕ} (net : EdgeFLNetwork M)
    (A : Matrix (Fin K) (Fin M) ℝ) : Matrix (Fin K) (Fin M) ℝ := by
  classical
  exact Matrix.of fun k m ↦
    if k ∈ assocUsers A m then net.fronthaulCap m / ((assocUsers A m).card : ℝ) else 0

/-- Evaluation rule for `equalRateAlloc` when `k ∈ assocUsers A m`. -/
@[simp]
lemma equalRateAlloc_apply_of_mem {K M : ℕ} (net : EdgeFLNetwork M)
    (A : Matrix (Fin K) (Fin M) ℝ) {k : Fin K} {m : Fin M} (hk : k ∈ assocUsers A m) :
    equalRateAlloc net A k m = net.fronthaulCap m / ((assocUsers A m).card : ℝ) := by
  classical
  simp only [equalRateAlloc, Matrix.of_apply, ite_eq_left_iff]
  exact fun hnot ↦ (hnot hk).elim

/-- Evaluation rule for `equalRateAlloc` when `k ∉ assocUsers A m`. -/
@[simp]
lemma equalRateAlloc_apply_of_notMem {K M : ℕ} (net : EdgeFLNetwork M)
    (A : Matrix (Fin K) (Fin M) ℝ) {k : Fin K} {m : Fin M} (hk : k ∉ assocUsers A m) :
    equalRateAlloc net A k m = 0 := by
  classical
  simp only [equalRateAlloc, Matrix.of_apply, ite_eq_right_iff]
  exact fun hmem ↦ (hk hmem).elim

/-- Equal rate allocation satisfies `IsFeasibleP1` and `HasPositiveAssocRates` for any valid
binary association matrix `A`. -/
lemma isFeasibleP1_equalRateAlloc {K M : ℕ} (net : EdgeFLNetwork M)
    {A : Matrix (Fin K) (Fin M) ℝ} (hA : IsAssocMatrix A) :
    IsFeasibleP1 net A (equalRateAlloc net A) ∧
      HasPositiveAssocRates A (equalRateAlloc net A) := by
  refine ⟨⟨hA, fun m ↦ ?_, fun k m ↦ ?_⟩, fun m k hk ↦ ?_⟩
  · by_cases hne : (assocUsers A m).Nonempty
    · have hcard : 0 < (assocUsers A m).card := Finset.card_pos.mpr hne
      have hcard0 : ((assocUsers A m).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hcard)
      calc
        ∑ k ∈ assocUsers A m, equalRateAlloc net A k m
          = ∑ _k ∈ assocUsers A m, (net.fronthaulCap m / ((assocUsers A m).card : ℝ)) :=
            Finset.sum_congr rfl fun k hk ↦ equalRateAlloc_apply_of_mem net A hk
        _ = ((assocUsers A m).card : ℝ) * (net.fronthaulCap m / ((assocUsers A m).card : ℝ)) := by
            simp
        _ = net.fronthaulCap m := mul_div_cancel₀ _ hcard0
        _ ≤ net.fronthaulCap m := le_rfl
    · have hemp : assocUsers A m = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      rw [hemp, Finset.sum_empty]
      exact (net.fronthaulCap_pos m).le
  · by_cases hk : k ∈ assocUsers A m
    · rw [equalRateAlloc_apply_of_mem net A hk]
      have hcard : 1 ≤ ((assocUsers A m).card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr ⟨k, hk⟩
      exact ⟨div_nonneg (net.fronthaulCap_pos m).le (by linarith),
        div_le_self (net.fronthaulCap_pos m).le hcard⟩
    · rw [equalRateAlloc_apply_of_notMem net A hk]
      exact ⟨le_rfl, (net.fronthaulCap_pos m).le⟩
  · rw [equalRateAlloc_apply_of_mem net A hk]
    have hcard : (0 : ℝ) < ((assocUsers A m).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨k, hk⟩
    exact div_pos (net.fronthaulCap_pos m) hcard

/-- Reduced single-edge uplink latency `D * |K_m| / B^{fr}_m + γ'_m` after eliminating the rate
variables `R` via equal fronthaul allocation (objective term of Problem `P_2`). -/
noncomputable def reducedEnLatency {K M : ℕ} (net : EdgeFLNetwork M)
    (A : Matrix (Fin K) (Fin M) ℝ) (m : Fin M) : ℝ :=
  net.modelSize * ((assocUsers A m).card : ℝ) / net.fronthaulCap m +
    enBackhaulLatencyINC net A m

/-- Definitional unfolding of `reducedEnLatency`. -/
lemma reducedEnLatency_def {K M : ℕ} (net : EdgeFLNetwork M)
    (A : Matrix (Fin K) (Fin M) ℝ) (m : Fin M) :
    reducedEnLatency net A m =
      net.modelSize * ((assocUsers A m).card : ℝ) / net.fronthaulCap m +
        enBackhaulLatencyINC net A m := by
  rfl

/-- Evaluation rule for `reducedEnLatency`. -/
@[simp]
lemma reducedEnLatency_apply {K M : ℕ} (net : EdgeFLNetwork M)
    (A : Matrix (Fin K) (Fin M) ℝ) (m : Fin M) :
    reducedEnLatency net A m =
      net.modelSize * ((assocUsers A m).card : ℝ) / net.fronthaulCap m +
        enBackhaulLatencyINC net A m := by
  rfl

/-- Equal fronthaul allocation achieves `reducedEnLatency` at every edge node `m`. -/
lemma enUplinkLatencyINC_equalRateAlloc {K M : ℕ} (net : EdgeFLNetwork M)
    (A : Matrix (Fin K) (Fin M) ℝ) (m : Fin M) :
    enUplinkLatencyINC net A (equalRateAlloc net A) m = reducedEnLatency net A m := by
  rw [enUplinkLatencyINC_apply, reducedEnLatency_apply]
  congr 1
  by_cases hne : (assocUsers A m).Nonempty
  · rw [enFronthaulLatency_eq_sup' net A (equalRateAlloc net A) m hne]
    have hconst : ∀ k ∈ assocUsers A m,
        net.modelSize / equalRateAlloc net A k m =
          net.modelSize * ((assocUsers A m).card : ℝ) / net.fronthaulCap m := by
      intro k hk
      rw [equalRateAlloc_apply_of_mem net A hk, div_div_eq_mul_div]
    calc
      (assocUsers A m).sup' hne (fun k ↦ net.modelSize / equalRateAlloc net A k m)
        = (assocUsers A m).sup' hne
            (fun _ ↦ net.modelSize * ((assocUsers A m).card : ℝ) / net.fronthaulCap m) :=
          Finset.sup'_congr hne rfl hconst
      _ = net.modelSize * ((assocUsers A m).card : ℝ) / net.fronthaulCap m :=
          Finset.sup'_const hne _
  · have hcard : (assocUsers A m).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)
    rw [enFronthaulLatency_eq_zero_of_not_nonempty net A _ m hne, hcard, Nat.cast_zero, mul_zero,
      zero_div]

/-- **Lemma 1 (`lemma:2`)**: For any binary association matrix `A` with `0 < (assocUsers A m).card`
and any positive associated rates satisfying `∑_{k ∈ K_m} R_{km} ≤ B^{fr}_m`, the uplink latency
at edge node `m` is bounded below by `reducedEnLatency net A m`, with equality achieved at
`equalRateAlloc net A`. -/
theorem lemma1_enUplinkLatency_lower_bound {K M : ℕ} (net : EdgeFLNetwork M)
    {A R : Matrix (Fin K) (Fin M) ℝ} {m : Fin M}
    (hcard : 0 < (assocUsers A m).card)
    (hRpos : ∀ k ∈ assocUsers A m, 0 < R k m)
    (hRsum : ∑ k ∈ assocUsers A m, R k m ≤ net.fronthaulCap m) :
    reducedEnLatency net A m ≤ enUplinkLatencyINC net A R m ∧
      enUplinkLatencyINC net A (equalRateAlloc net A) m = reducedEnLatency net A m := by
  refine ⟨?_, enUplinkLatencyINC_equalRateAlloc net A m⟩
  rw [reducedEnLatency_apply, enUplinkLatencyINC_apply]
  gcongr
  have hex : ∃ k₀ ∈ assocUsers A m,
      ((assocUsers A m).card : ℝ) * R k₀ m ≤ net.fronthaulCap m := by
    by_contra hall
    push Not at hall
    have hsum_gt : ∑ _k ∈ assocUsers A m, net.fronthaulCap m <
        ∑ k ∈ assocUsers A m, ((assocUsers A m).card : ℝ) * R k m :=
      Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hcard) hall
    rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hsum_gt
    have hcpos : (0 : ℝ) < ((assocUsers A m).card : ℝ) := by exact_mod_cast hcard
    have hlt : net.fronthaulCap m < ∑ k ∈ assocUsers A m, R k m :=
      (mul_lt_mul_iff_right₀ hcpos).mp hsum_gt
    linarith
  obtain ⟨k₀, hk₀, hle₀⟩ := hex
  have hB : 0 < net.fronthaulCap m := net.fronthaulCap_pos m
  have hRk₀ : 0 < R k₀ m := hRpos k₀ hk₀
  have hdiv : net.modelSize * ((assocUsers A m).card : ℝ) / net.fronthaulCap m ≤
      net.modelSize / R k₀ m := by
    rw [div_le_div_iff₀ hB hRk₀]
    calc
      net.modelSize * ((assocUsers A m).card : ℝ) * R k₀ m
        = net.modelSize * (((assocUsers A m).card : ℝ) * R k₀ m) := by ring
      _ ≤ net.modelSize * net.fronthaulCap m :=
        mul_le_mul_of_nonneg_left hle₀ net.modelSize_pos.le
  exact hdiv.trans (div_le_enFronthaulLatency net A R m hk₀)

/-- System-wide reduced uplink aggregation latency `max_m reducedEnLatency net A m` (objective of
Problem `P_2`). -/
noncomputable def reducedTotalLatency {K M : ℕ} (net : EdgeFLNetwork M)
    (A : Matrix (Fin K) (Fin M) ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin M)).Nonempty then
    Finset.univ.sup' h (reducedEnLatency net A)
  else
    0

/-- Definitional unfolding of `reducedTotalLatency`. -/
lemma reducedTotalLatency_def {K M : ℕ} (net : EdgeFLNetwork M)
    (A : Matrix (Fin K) (Fin M) ℝ) :
    reducedTotalLatency net A =
      if h : (Finset.univ : Finset (Fin M)).Nonempty then
        Finset.univ.sup' h (reducedEnLatency net A)
      else
        0 := by
  rfl

/-- Evaluation of `totalUplinkLatencyINC` at `equalRateAlloc net A`. -/
lemma totalUplinkLatencyINC_equalRateAlloc {K M : ℕ} (net : EdgeFLNetwork M)
    (A : Matrix (Fin K) (Fin M) ℝ) :
    totalUplinkLatencyINC net A (equalRateAlloc net A) = reducedTotalLatency net A := by
  rw [totalUplinkLatencyINC_def, reducedTotalLatency_def]
  split_ifs with hM
  · exact Finset.sup'_congr hM rfl fun m _ ↦ enUplinkLatencyINC_equalRateAlloc net A m
  · rfl

/-- Upper-bound characterization for `reducedTotalLatency`. -/
lemma reducedTotalLatency_le_iff {K M : ℕ} (net : EdgeFLNetwork M)
    (A : Matrix (Fin K) (Fin M) ℝ) {T : ℝ} (hT : 0 ≤ T) :
    reducedTotalLatency net A ≤ T ↔ ∀ m : Fin M, reducedEnLatency net A m ≤ T := by
  rw [← totalUplinkLatencyINC_equalRateAlloc]
  refine (totalUplinkLatencyINC_le_iff net A (equalRateAlloc net A) hT).trans ?_
  simp_rw [enUplinkLatencyINC_equalRateAlloc]

/-- Optimality predicate for Problem `P_1` over feasible `(A, R)` with positive associated rates. -/
def IsOptimalP1 {K M : ℕ} (net : EdgeFLNetwork M)
    (A_star R_star : Matrix (Fin K) (Fin M) ℝ) : Prop :=
  IsFeasibleP1 net A_star R_star ∧
    HasPositiveAssocRates A_star R_star ∧
    ∀ A R : Matrix (Fin K) (Fin M) ℝ, IsFeasibleP1 net A R → HasPositiveAssocRates A R →
      totalUplinkLatencyINC net A_star R_star ≤ totalUplinkLatencyINC net A R

/-- Equivalence characterization of `IsOptimalP1`. -/
@[simp, grind =]
lemma isOptimalP1_iff {K M : ℕ} (net : EdgeFLNetwork M)
    (A_star R_star : Matrix (Fin K) (Fin M) ℝ) :
    IsOptimalP1 net A_star R_star ↔
      IsFeasibleP1 net A_star R_star ∧
        HasPositiveAssocRates A_star R_star ∧
        ∀ A R : Matrix (Fin K) (Fin M) ℝ, IsFeasibleP1 net A R → HasPositiveAssocRates A R →
          totalUplinkLatencyINC net A_star R_star ≤ totalUplinkLatencyINC net A R :=
  Iff.rfl

/-- Optimality predicate for Problem `P_2` over binary association matrices `A`. -/
def IsOptimalP2 {K M : ℕ} (net : EdgeFLNetwork M) (A_star : Matrix (Fin K) (Fin M) ℝ) : Prop :=
  IsAssocMatrix A_star ∧
    ∀ A : Matrix (Fin K) (Fin M) ℝ, IsAssocMatrix A →
      reducedTotalLatency net A_star ≤ reducedTotalLatency net A

/-- Equivalence characterization of `IsOptimalP2`. -/
@[simp, grind =]
lemma isOptimalP2_iff {K M : ℕ} (net : EdgeFLNetwork M) (A_star : Matrix (Fin K) (Fin M) ℝ) :
    IsOptimalP2 net A_star ↔
      IsAssocMatrix A_star ∧
        ∀ A : Matrix (Fin K) (Fin M) ℝ, IsAssocMatrix A →
          reducedTotalLatency net A_star ≤ reducedTotalLatency net A :=
  Iff.rfl

/-- **Lemma 2**: If `A_star` is optimal for `P_2`, then `(A_star, equalRateAlloc net A_star)` is
optimal for `P_1`, with equal optimal objective value. -/
theorem lemma2_optimal_P1_of_optimal_P2 {K M : ℕ} (net : EdgeFLNetwork M)
    {A_star : Matrix (Fin K) (Fin M) ℝ} (hOpt : IsOptimalP2 net A_star) :
    IsOptimalP1 net A_star (equalRateAlloc net A_star) ∧
      totalUplinkLatencyINC net A_star (equalRateAlloc net A_star) =
        reducedTotalLatency net A_star := by
  obtain ⟨hfeas, hpos⟩ := isFeasibleP1_equalRateAlloc net hOpt.1
  refine ⟨⟨hfeas, hpos, fun A R hAR hRpos ↦ ?_⟩, totalUplinkLatencyINC_equalRateAlloc net A_star⟩
  rw [totalUplinkLatencyINC_equalRateAlloc]
  have hP2 : reducedTotalLatency net A_star ≤ reducedTotalLatency net A := hOpt.2 A hAR.1
  refine hP2.trans ?_
  have hTnonneg : 0 ≤ totalUplinkLatencyINC net A R := by
    rw [totalUplinkLatencyINC_def]
    split_ifs with hM
    · obtain ⟨m₀, hm₀⟩ := hM
      exact (enUplinkLatencyINC_nonneg net A R m₀ fun k hk ↦ (hRpos m₀ k hk).le).trans
        (Finset.le_sup' (enUplinkLatencyINC net A R) hm₀)
    · exact le_rfl
  rw [reducedTotalLatency_le_iff net A hTnonneg]
  intro m
  have hm_le : enUplinkLatencyINC net A R m ≤ totalUplinkLatencyINC net A R := by
    rw [totalUplinkLatencyINC_def]
    split_ifs with hM
    · exact Finset.le_sup' (enUplinkLatencyINC net A R) (Finset.mem_univ m)
    · exact (hM ⟨m, Finset.mem_univ m⟩).elim
  refine le_trans ?_ hm_le
  by_cases hcard : 0 < (assocUsers A m).card
  · exact (lemma1_enUplinkLatency_lower_bound net hcard (hRpos m) (hAR.2.1 m)).1
  · push Not at hcard
    have hcard0 : (assocUsers A m).card = 0 := Nat.le_zero.mp hcard
    have hnotne : ¬ (assocUsers A m).Nonempty := by
      rw [← Finset.card_pos]
      omega
    rw [reducedEnLatency_apply, hcard0, Nat.cast_zero, mul_zero, zero_div,
      enBackhaulLatencyINC_eq_zero_of_card_eq_zero net A m hcard0, add_zero,
      enUplinkLatencyINC_eq_zero_of_not_nonempty net A R m hnotne]

/-- For any `0 < M`, Problem `P_2` attains an optimal binary association matrix `A_star`. -/
theorem exists_isOptimalP2 {K M : ℕ} [NeZero M] (net : EdgeFLNetwork M) :
    ∃ A_star : Matrix (Fin K) (Fin M) ℝ, IsOptimalP2 net A_star := by
  classical
  have hne : (Finset.univ : Finset (Fin K → Fin M)).Nonempty := ⟨fun _ ↦ 0, Finset.mem_univ _⟩
  obtain ⟨assign_star, _, hmin⟩ :=
    (Finset.univ : Finset (Fin K → Fin M)).exists_min_image
      (fun f ↦ reducedTotalLatency net (assocMatrixOfAssign f)) hne
  refine ⟨assocMatrixOfAssign assign_star, isAssocMatrix_assocMatrixOfAssign assign_star, ?_⟩
  intro A hA
  rw [← assocMatrixOfAssign_assignOfAssocMatrix hA]
  exact hmin (assignOfAssocMatrix A hA) (Finset.mem_univ _)

/-- For any `0 < M`, Problem `P_1` attains an optimal solution `(A_star, R_star)`. -/
theorem exists_isOptimalP1 {K M : ℕ} [NeZero M] (net : EdgeFLNetwork M) :
    ∃ A_star R_star : Matrix (Fin K) (Fin M) ℝ, IsOptimalP1 net A_star R_star := by
  obtain ⟨A_star, hOpt⟩ := exists_isOptimalP2 (K := K) net
  exact ⟨A_star, equalRateAlloc net A_star, (lemma2_optimal_P1_of_optimal_P2 net hOpt).1⟩

/-- For a valid binary association matrix `A`, the column sum `∑ k, A k m` equals
`((assocUsers A m).card : ℝ)`. -/
lemma colSum_eq_card_assocUsers {K M : ℕ} {A : Matrix (Fin K) (Fin M) ℝ}
    (hA : IsAssocMatrix A) (m : Fin M) :
    (∑ k : Fin K, A k m) = ((assocUsers A m).card : ℝ) := by
  classical
  have hA1 := (isAssocMatrix_iff A).mp hA
  have hsplit : ∑ k : Fin K, A k m =
      (∑ k ∈ assocUsers A m, A k m) + ∑ k ∈ Finset.univ \ assocUsers A m, A k m :=
    (Finset.sum_sdiff (Finset.subset_univ (assocUsers A m))).symm.trans (add_comm _ _)
  have h1 : ∑ k ∈ assocUsers A m, A k m = ((assocUsers A m).card : ℝ) := by
    calc
      ∑ k ∈ assocUsers A m, A k m = ∑ _k ∈ assocUsers A m, (1 : ℝ) :=
        Finset.sum_congr rfl fun k hk ↦ (mem_assocUsers_iff A m k).mp hk
      _ = ((assocUsers A m).card : ℝ) := by simp
  have h0 : ∑ k ∈ Finset.univ \ assocUsers A m, A k m = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have hnot : A k m ≠ 1 := by
      intro h1k
      exact (Finset.mem_sdiff.mp hk).2 ((mem_assocUsers_iff A m k).mpr h1k)
    exact (hA1.1 k m).resolve_right hnot
  linarith

/-- Fractional backhaul latency expression `min(D / B^{bk}_m, D * (∑ k, A k m) / B^{bk}_m)`
used in the epigraph reformulation `P_3` and continuous relaxation `P_4`. -/
noncomputable def fractionalBackhaulLatency {K M : ℕ} (net : EdgeFLNetwork M)
    (A : Matrix (Fin K) (Fin M) ℝ) (m : Fin M) : ℝ :=
  min (net.modelSize / net.backhaulCap m)
    (net.modelSize * (∑ k : Fin K, A k m) / net.backhaulCap m)

/-- Definitional unfolding of `fractionalBackhaulLatency`. -/
lemma fractionalBackhaulLatency_def {K M : ℕ} (net : EdgeFLNetwork M)
    (A : Matrix (Fin K) (Fin M) ℝ) (m : Fin M) :
    fractionalBackhaulLatency net A m =
      min (net.modelSize / net.backhaulCap m)
        (net.modelSize * (∑ k : Fin K, A k m) / net.backhaulCap m) := by
  rfl

/-- On binary association matrices, `fractionalBackhaulLatency` equals `enBackhaulLatencyINC`. -/
lemma fractionalBackhaulLatency_eq_enBackhaulLatencyINC {K M : ℕ} (net : EdgeFLNetwork M)
    {A : Matrix (Fin K) (Fin M) ℝ} (hA : IsAssocMatrix A) (m : Fin M) :
    fractionalBackhaulLatency net A m = enBackhaulLatencyINC net A m := by
  rw [fractionalBackhaulLatency_def, enBackhaulLatencyINC_apply, colSum_eq_card_assocUsers hA m]

/-- Feasibility predicate for the epigraph reformulation `P_3` (Eq. (17) with backhaul equality
`γ_m = min(D / B^{bk}_m, D * (∑ k, A k m) / B^{bk}_m)`). -/
def IsFeasibleP3 {K M : ℕ} (net : EdgeFLNetwork M)
    (y : ℝ) (γ : Fin M → ℝ) (A : Matrix (Fin K) (Fin M) ℝ) : Prop :=
  IsAssocMatrix A ∧
    (∀ m : Fin M, γ m = fractionalBackhaulLatency net A m) ∧
    ∀ m : Fin M, net.modelSize * (∑ k : Fin K, A k m) / net.fronthaulCap m + γ m ≤ y

/-- Equivalence characterization of `IsFeasibleP3`. -/
@[simp, grind =]
lemma isFeasibleP3_iff {K M : ℕ} (net : EdgeFLNetwork M)
    (y : ℝ) (γ : Fin M → ℝ) (A : Matrix (Fin K) (Fin M) ℝ) :
    IsFeasibleP3 net y γ A ↔
      IsAssocMatrix A ∧
        (∀ m : Fin M, γ m = fractionalBackhaulLatency net A m) ∧
        ∀ m : Fin M, net.modelSize * (∑ k : Fin K, A k m) / net.fronthaulCap m + γ m ≤ y :=
  Iff.rfl

/-- Every binary association matrix `A` extends to a feasible triple `(y, γ, A)` for `P_3`
with `y = reducedTotalLatency net A`. -/
lemma p2_to_p3_feasible {K M : ℕ} (net : EdgeFLNetwork M)
    {A : Matrix (Fin K) (Fin M) ℝ} (hA : IsAssocMatrix A) :
    IsFeasibleP3 net (reducedTotalLatency net A) (enBackhaulLatencyINC net A) A := by
  refine ⟨hA, fun m ↦ (fractionalBackhaulLatency_eq_enBackhaulLatencyINC net hA m).symm, fun m ↦ ?_⟩
  have hnonneg : 0 ≤ reducedTotalLatency net A := by
    rw [← totalUplinkLatencyINC_equalRateAlloc, totalUplinkLatencyINC_def]
    split_ifs with hM
    · obtain ⟨m₀, hm₀⟩ := hM
      exact (enUplinkLatencyINC_nonneg net A _ m₀ fun k hk ↦
        ((isFeasibleP1_equalRateAlloc net hA).2 m₀ k hk).le).trans
        (Finset.le_sup' _ hm₀)
    · exact le_rfl
  have hm := (reducedTotalLatency_le_iff net A hnonneg).mp le_rfl m
  rwa [reducedEnLatency_apply, ← colSum_eq_card_assocUsers hA m] at hm

/-- Any feasible triple `(y, γ, A)` for `P_3` with `0 < M` satisfies
`reducedTotalLatency net A ≤ y`. -/
lemma p3_to_p2_lower_bound {K M : ℕ} [NeZero M] (net : EdgeFLNetwork M)
    {y : ℝ} {γ : Fin M → ℝ} {A : Matrix (Fin K) (Fin M) ℝ}
    (hP3 : IsFeasibleP3 net y γ A) :
    reducedTotalLatency net A ≤ y := by
  have hm_bound : ∀ m : Fin M, reducedEnLatency net A m ≤ y := by
    intro m
    have h1 := hP3.2.2 m
    rw [hP3.2.1 m, fractionalBackhaulLatency_eq_enBackhaulLatencyINC net hP3.1 m,
      colSum_eq_card_assocUsers hP3.1 m] at h1
    exact h1
  rw [reducedTotalLatency_def]
  split_ifs with hM
  · exact Finset.sup'_le _ _ fun m _ ↦ hm_bound m
  · exact (hM Finset.univ_nonempty).elim

/-- Predicate asserting that `A : Matrix (Fin K) (Fin M) ℝ` is a fractional association matrix
in `[0, 1]^{K × M}` whose rows sum to `1` (`∑ m, A k m = 1`). -/
def IsFractionalAssocMatrix {K M : ℕ} (A : Matrix (Fin K) (Fin M) ℝ) : Prop :=
  (∀ k m, A k m ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ k, ∑ m, A k m = 1

/-- Definitional unfolding of `IsFractionalAssocMatrix`. -/
lemma isFractionalAssocMatrix_def {K M : ℕ} (A : Matrix (Fin K) (Fin M) ℝ) :
    IsFractionalAssocMatrix A =
      ((∀ k m, A k m ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ k, ∑ m, A k m = 1) := by
  rfl

/-- Equivalence characterization of `IsFractionalAssocMatrix`. -/
@[simp, grind =]
lemma isFractionalAssocMatrix_iff {K M : ℕ} (A : Matrix (Fin K) (Fin M) ℝ) :
    IsFractionalAssocMatrix A ↔ (∀ k m, A k m ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ k, ∑ m, A k m = 1 :=
  Iff.rfl

/-- Every binary association matrix is a fractional association matrix. -/
lemma isFractionalAssocMatrix_of_isAssocMatrix {K M : ℕ} {A : Matrix (Fin K) (Fin M) ℝ}
    (hA : IsAssocMatrix A) : IsFractionalAssocMatrix A := by
  have hA1 := (isAssocMatrix_iff A).mp hA
  refine ⟨fun k m ↦ ?_, hA1.2⟩
  rcases hA1.1 k m with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Feasibility predicate for the continuous relaxation `P_4` (Eq. (18)): `A` is a fractional
association matrix in `[0, 1]^{K × M}`, `γ_m = fractionalBackhaulLatency net A m`, and
`D * (∑ k, A k m) / B^{fr}_m + γ_m ≤ y` for every `m`. -/
def IsFeasibleP4 {K M : ℕ} (net : EdgeFLNetwork M)
    (y : ℝ) (γ : Fin M → ℝ) (A : Matrix (Fin K) (Fin M) ℝ) : Prop :=
  IsFractionalAssocMatrix A ∧
    (∀ m : Fin M, γ m = fractionalBackhaulLatency net A m) ∧
    ∀ m : Fin M, net.modelSize * (∑ k : Fin K, A k m) / net.fronthaulCap m + γ m ≤ y

/-- Equivalence characterization of `IsFeasibleP4`. -/
@[simp, grind =]
lemma isFeasibleP4_iff {K M : ℕ} (net : EdgeFLNetwork M)
    (y : ℝ) (γ : Fin M → ℝ) (A : Matrix (Fin K) (Fin M) ℝ) :
    IsFeasibleP4 net y γ A ↔
      IsFractionalAssocMatrix A ∧
        (∀ m : Fin M, γ m = fractionalBackhaulLatency net A m) ∧
        ∀ m : Fin M, net.modelSize * (∑ k : Fin K, A k m) / net.fronthaulCap m + γ m ≤ y :=
  Iff.rfl

/-- Optimality predicate for the continuous relaxation `P_4`. -/
def IsOptimalP4 {K M : ℕ} (net : EdgeFLNetwork M)
    (y_dag : ℝ) (γ_dag : Fin M → ℝ) (A_dag : Matrix (Fin K) (Fin M) ℝ) : Prop :=
  IsFeasibleP4 net y_dag γ_dag A_dag ∧
    ∀ y : ℝ, ∀ γ : Fin M → ℝ, ∀ A : Matrix (Fin K) (Fin M) ℝ,
      IsFeasibleP4 net y γ A → y_dag ≤ y

/-- Equivalence characterization of `IsOptimalP4`. -/
@[simp, grind =]
lemma isOptimalP4_iff {K M : ℕ} (net : EdgeFLNetwork M)
    (y_dag : ℝ) (γ_dag : Fin M → ℝ) (A_dag : Matrix (Fin K) (Fin M) ℝ) :
    IsOptimalP4 net y_dag γ_dag A_dag ↔
      IsFeasibleP4 net y_dag γ_dag A_dag ∧
        ∀ y : ℝ, ∀ γ : Fin M → ℝ, ∀ A : Matrix (Fin K) (Fin M) ℝ,
          IsFeasibleP4 net y γ A → y_dag ≤ y :=
  Iff.rfl

/-- Every feasible triple `(y, γ, A)` of `P_3` is feasible for the relaxation `P_4`. -/
lemma isFeasibleP4_of_isFeasibleP3 {K M : ℕ} (net : EdgeFLNetwork M)
    {y : ℝ} {γ : Fin M → ℝ} {A : Matrix (Fin K) (Fin M) ℝ}
    (hP3 : IsFeasibleP3 net y γ A) :
    IsFeasibleP4 net y γ A :=
  ⟨isFractionalAssocMatrix_of_isAssocMatrix hP3.1, hP3.2⟩

/-- **Relaxation Lower Bound (`y^† ≤ OPT(P_2)`)**: For any optimal solution `(y^†, γ^†, A^†)` of
`P_4` and any valid binary association matrix `A`, `y^† ≤ reducedTotalLatency net A`. -/
theorem p4_lower_bound_of_p2 {K M : ℕ} (net : EdgeFLNetwork M)
    {y_dag : ℝ} {γ_dag : Fin M → ℝ} {A_dag : Matrix (Fin K) (Fin M) ℝ}
    (hOpt4 : IsOptimalP4 net y_dag γ_dag A_dag)
    {A : Matrix (Fin K) (Fin M) ℝ} (hA : IsAssocMatrix A) :
    y_dag ≤ reducedTotalLatency net A :=
  hOpt4.2 _ _ _ (isFeasibleP4_of_isFeasibleP3 net (p2_to_p3_feasible net hA))

end OptimizationFormulations

end Papers.arxiv_2109_10489
