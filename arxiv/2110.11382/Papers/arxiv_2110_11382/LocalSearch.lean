module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jannis Kurtz, Bubacarr Bah, "Efficient and
   Robust Mixed-Integer Optimization Methods for Training Binarized Deep Neural Networks",
   arXiv:2110.11382v2, https://arxiv.org/abs/2110.11382v2. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_11382.Defs
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Binarized Deep Neural Networks: Local Search Heuristic

Formalization of the Mountain-Climbing local search heuristic (Section 2.2, Algorithm 1) for the
Mixed-Integer Nonlinear Programming (MINLP) formulation of Binarized Deep Neural Network training.

## Main declarations

- `Papers.arxiv_2110_11382.MINLPState`: combined network parameters `(W, λ)` and binary neuron
  activation variables `u^{i,k}` for `m` training samples across `K` layers.
- `Papers.arxiv_2110_11382.IsValidMINLPState` / `stateObjective`: Big-M MINLP feasibility
  predicate and empirical loss objective.
- `Papers.arxiv_2110_11382.unique_activations_of_fixed_params`: uniqueness of feasible activation
  patterns `u` when the network parameters `(W, λ)` are fixed.
- `Papers.arxiv_2110_11382.IsOneIndexedEven` / `IsOneIndexedOdd` / `AgreesOnEvenNonLast` /
  `AgreesOnOddNonLast` / `IsH1Feasible` / `IsH2Feasible`: alternating layer-parity variable
  fixations `V_fix^1`, `V_fix^2` and subproblems `(H1)` and `(H2)`.
- `Papers.arxiv_2110_11382.h1_bilinear_free` / `h2_bilinear_free`: absence of products of two
  free decision variables in every layer constraint of `(H1)` and `(H2)`.
- `Papers.arxiv_2110_11382.IsAlternatingUpdate` / `localSearch_finite_termination`: objective
  monotonicity and finite termination of Algorithm 1 in at most `2 ^ (m * d_K)` iterations.

## Source correspondence

- `main_paper.tex`, Section 2.2, Algorithm 1 (`arXiv:2110.11382v2`).
-/

namespace Papers.arxiv_2110_11382

open scoped Matrix

public section

/-- Joint state `(P, u)` of the MINLP training formulation for `m` samples and `K` layers,
consisting of network parameters `P = (W, λ)` and neuron activation variables `u^{i,k}`. -/
@[ext]
structure MINLPState (K m : ℕ) (d : Fin (K + 1) → ℕ) where
  /-- Network weight matrices and activation thresholds. -/
  P : BDNNParams K d
  /-- Neuron activation variables `u^{i,k} ∈ ℝ^{d_k}` for sample `i` and layer `k`. -/
  u : Fin m → (k : Fin K) → Fin (d k.succ) → ℝ

/-- Layer index `K - 1` corresponding to the `K`-th (output) layer of a `K`-layer network. -/
def lastLayerIdx (K : ℕ) [NeZero K] : Fin K :=
  ⟨K - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne K)) Nat.zero_lt_one⟩

lemma lastLayerIdx_def (K : ℕ) [NeZero K] :
    lastLayerIdx K = ⟨K - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne K)) Nat.zero_lt_one⟩ := by
  simp [lastLayerIdx]

lemma lastLayerIdx_succ (K : ℕ) [NeZero K] :
    (lastLayerIdx K).succ = Fin.last K := by
  ext
  simp [lastLayerIdx, Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne K))]

/-- Output-layer activation vector `u^{i,K} ∈ ℝ^{d_K}` extracted from `u`. -/
def uLast {K m : ℕ} [NeZero K] {d : Fin (K + 1) → ℕ}
    (u : Fin m → (k : Fin K) → Fin (d k.succ) → ℝ) (i : Fin m) :
    Fin (d (Fin.last K)) → ℝ :=
  lastLayerIdx_succ K ▸ u i (lastLayerIdx K)

lemma uLast_def {K m : ℕ} [NeZero K] {d : Fin (K + 1) → ℕ}
    (u : Fin m → (k : Fin K) → Fin (d k.succ) → ℝ) (i : Fin m) :
    uLast u i = lastLayerIdx_succ K ▸ u i (lastLayerIdx K) := by
  simp [uLast]

@[simp]
lemma isBinaryVec_uLast {K m : ℕ} [NeZero K] {d : Fin (K + 1) → ℕ}
    {u : Fin m → (k : Fin K) → Fin (d k.succ) → ℝ} {i : Fin m}
    (hu : IsBinaryVec (u i (lastLayerIdx K))) : IsBinaryVec (uLast u i) := by
  rw [uLast_def]
  have h : ∀ {a b : Fin (K + 1)} (hab : a = b) (v : Fin (d a) → ℝ),
      IsBinaryVec v → IsBinaryVec (hab ▸ v) := by
    rintro a _ rfl v hv
    exact hv
  exact h (lastLayerIdx_succ K) _ hu

/-- Empirical loss objective `∑_{i=1}^m ℓ(y^i, u^{i,K})` of an MINLP state. -/
noncomputable def stateObjective {K m : ℕ} [NeZero K] {d : Fin (K + 1) → ℕ}
    (ℓ : Bool → (Fin (d (Fin.last K)) → ℝ) → ℝ) (y : Fin m → Bool)
    (s : MINLPState K m d) : ℝ :=
  ∑ i : Fin m, ℓ (y i) (uLast s.u i)

lemma stateObjective_def {K m : ℕ} [NeZero K] {d : Fin (K + 1) → ℕ}
    (ℓ : Bool → (Fin (d (Fin.last K)) → ℝ) → ℝ) (y : Fin m → Bool)
    (s : MINLPState K m d) :
    stateObjective ℓ y s = ∑ i : Fin m, ℓ (y i) (uLast s.u i) := by
  simp [stateObjective]

/-- Feasibility predicate for the Big-M MINLP formulation with first-layer Big-M bound `M₁`
and hidden/output-layer Big-M bounds `M_hidden`. -/
def IsValidMINLPState {K m : ℕ} {d : Fin (K + 1) → ℕ} (M₁ : ℝ) (M_hidden : Fin K → ℝ)
    (x : Fin m → Fin (d 0) → ℝ) (s : MINLPState K m d) : Prop :=
  IsUnitBoxParams s.P ∧
  (∀ (i : Fin m) (k : Fin K), IsBinaryVec (s.u i k)) ∧
  (∀ (hK : 0 < K) (i : Fin m) (j : Fin (d (⟨0, hK⟩ : Fin K).succ)),
    (s.P.W ⟨0, hK⟩ *ᵥ x i) j < M₁ * s.u i ⟨0, hK⟩ j + s.P.lam ⟨0, hK⟩ ∧
    M₁ * (s.u i ⟨0, hK⟩ j - 1) + s.P.lam ⟨0, hK⟩ ≤ (s.P.W ⟨0, hK⟩ *ᵥ x i) j) ∧
  (∀ (k : ℕ) (hk : k + 1 < K) (i : Fin m) (j : Fin (d (⟨k + 1, hk⟩ : Fin K).succ)),
    (s.P.W ⟨k + 1, hk⟩ *ᵥ s.u i ⟨k, Nat.lt_of_succ_lt hk⟩) j <
      M_hidden ⟨k + 1, hk⟩ * s.u i ⟨k + 1, hk⟩ j + s.P.lam ⟨k + 1, hk⟩ ∧
    M_hidden ⟨k + 1, hk⟩ * (s.u i ⟨k + 1, hk⟩ j - 1) + s.P.lam ⟨k + 1, hk⟩ ≤
      (s.P.W ⟨k + 1, hk⟩ *ᵥ s.u i ⟨k, Nat.lt_of_succ_lt hk⟩) j)

lemma isValidMINLPState_def {K m : ℕ} {d : Fin (K + 1) → ℕ} (M₁ : ℝ) (M_hidden : Fin K → ℝ)
    (x : Fin m → Fin (d 0) → ℝ) (s : MINLPState K m d) :
    IsValidMINLPState M₁ M_hidden x s ↔
      IsUnitBoxParams s.P ∧
      (∀ (i : Fin m) (k : Fin K), IsBinaryVec (s.u i k)) ∧
      (∀ (hK : 0 < K) (i : Fin m) (j : Fin (d (⟨0, hK⟩ : Fin K).succ)),
        (s.P.W ⟨0, hK⟩ *ᵥ x i) j < M₁ * s.u i ⟨0, hK⟩ j + s.P.lam ⟨0, hK⟩ ∧
        M₁ * (s.u i ⟨0, hK⟩ j - 1) + s.P.lam ⟨0, hK⟩ ≤ (s.P.W ⟨0, hK⟩ *ᵥ x i) j) ∧
      (∀ (k : ℕ) (hk : k + 1 < K) (i : Fin m) (j : Fin (d (⟨k + 1, hk⟩ : Fin K).succ)),
        (s.P.W ⟨k + 1, hk⟩ *ᵥ s.u i ⟨k, Nat.lt_of_succ_lt hk⟩) j <
          M_hidden ⟨k + 1, hk⟩ * s.u i ⟨k + 1, hk⟩ j + s.P.lam ⟨k + 1, hk⟩ ∧
        M_hidden ⟨k + 1, hk⟩ * (s.u i ⟨k + 1, hk⟩ j - 1) + s.P.lam ⟨k + 1, hk⟩ ≤
          (s.P.W ⟨k + 1, hk⟩ *ᵥ s.u i ⟨k, Nat.lt_of_succ_lt hk⟩) j) :=
  Iff.rfl

private lemma binary_bigM_eq_stepAct {M α lam u : ℝ} (hu : IsBinary u)
    (hlt : α < M * u + lam) (hle : M * (u - 1) + lam ≤ α) :
    u = stepAct lam α := by
  rw [isBinary_def] at hu
  rcases hu with rfl | rfl
  · simp at hlt
    simp [hlt]
  · simp at hle
    simp [hle]

/-- In any feasible MINLP state, every activation variable `u^{i,k}` equals the forward-pass
activation `bdnnLayerOut s.P (x i) k` determined by the parameters `s.P`. -/
theorem IsValidMINLPState.u_eq_bdnnLayerOut {K m : ℕ} {d : Fin (K + 1) → ℕ}
    {M₁ : ℝ} {M_hidden : Fin K → ℝ} {x : Fin m → Fin (d 0) → ℝ} {s : MINLPState K m d}
    (hs : IsValidMINLPState M₁ M_hidden x s) (i : Fin m) (k : Fin K) :
    s.u i k = bdnnLayerOut s.P (x i) k := by
  rcases hs with ⟨_, hbin, hfirst, hrest⟩
  rcases k with ⟨k, hk⟩
  induction k with
  | zero =>
      ext j
      rw [bdnnLayerOut_zero]
      obtain ⟨hlt, hle⟩ := hfirst hk i j
      exact (binary_bigM_eq_stepAct ((isBinaryVec_def _).mp (hbin i ⟨0, hk⟩) j) hlt hle).trans
        (bdnnLayerStep_apply (s.P.W ⟨0, hk⟩) (s.P.lam ⟨0, hk⟩) (x i) j).symm
  | succ k ih =>
      have hk' : k < K := Nat.lt_of_succ_lt hk
      have hprev : s.u i ⟨k, hk'⟩ = bdnnLayerOut s.P (x i) ⟨k, hk'⟩ := ih hk'
      ext j
      rw [bdnnLayerOut_succ, bdnnLayerStep_apply, ← hprev]
      obtain ⟨hlt, hle⟩ := hrest k hk i j
      exact binary_bigM_eq_stepAct ((isBinaryVec_def _).mp (hbin i ⟨k + 1, hk⟩) j) hlt hle

/-- Uniqueness of feasible activations for fixed parameters: if `M₁ > 0`, `M_hidden k > 0`, and
two valid MINLP states `s₁, s₂` share the same parameters `s₁.P = s₂.P`, then `s₁.u = s₂.u` and
both equal the forward-pass activations `bdnnLayerOut s₁.P (x i) k`. -/
theorem unique_activations_of_fixed_params {K m : ℕ} {d : Fin (K + 1) → ℕ}
    {M₁ : ℝ} {M_hidden : Fin K → ℝ} {x : Fin m → Fin (d 0) → ℝ}
    (_hM₁ : 0 < M₁) (_hM : ∀ k : Fin K, 0 < M_hidden k)
    {s₁ s₂ : MINLPState K m d}
    (hs₁ : IsValidMINLPState M₁ M_hidden x s₁)
    (hs₂ : IsValidMINLPState M₁ M_hidden x s₂)
    (hP : s₁.P = s₂.P) :
    s₁.u = s₂.u ∧ ∀ (i : Fin m) (k : Fin K), s₁.u i k = bdnnLayerOut s₁.P (x i) k := by
  refine ⟨?_, hs₁.u_eq_bdnnLayerOut⟩
  funext i k
  rw [hs₁.u_eq_bdnnLayerOut i k, hs₂.u_eq_bdnnLayerOut i k, hP]

/-- In any feasible MINLP state, the output-layer activation `uLast s.u i` equals the network
evaluation `bdnnEval s.P (x i)`, and `stateObjective` equals `bdnnEmpiricalRisk`. -/
theorem IsValidMINLPState.uLast_eq_bdnnEval {K m : ℕ} [NeZero K] {d : Fin (K + 1) → ℕ}
    {M₁ : ℝ} {M_hidden : Fin K → ℝ} {x : Fin m → Fin (d 0) → ℝ} {s : MINLPState K m d}
    (hs : IsValidMINLPState M₁ M_hidden x s) (i : Fin m) :
    uLast s.u i = bdnnEval s.P (x i) := by
  rw [uLast_def, bdnnEval_def, hs.u_eq_bdnnLayerOut i (lastLayerIdx K)]
  rfl

/-- A 0-indexed layer `k : Fin K` has even 1-indexed position `k + 1 ∈ [K]`. -/
def IsOneIndexedEven {K : ℕ} (k : Fin K) : Prop :=
  Even (k.val + 1)

lemma isOneIndexedEven_def {K : ℕ} (k : Fin K) :
    IsOneIndexedEven k ↔ Even (k.val + 1) :=
  Iff.rfl

/-- A 0-indexed layer `k : Fin K` has odd 1-indexed position `k + 1 ∈ [K]`. -/
def IsOneIndexedOdd {K : ℕ} (k : Fin K) : Prop :=
  Odd (k.val + 1)

lemma isOneIndexedOdd_def {K : ℕ} (k : Fin K) :
    IsOneIndexedOdd k ↔ Odd (k.val + 1) :=
  Iff.rfl

lemma isOneIndexedEven_or_odd {K : ℕ} (k : Fin K) :
    IsOneIndexedEven k ∨ IsOneIndexedOdd k :=
  Nat.even_or_odd (k.val + 1)

lemma isOneIndexedEven_iff_not_odd {K : ℕ} (k : Fin K) :
    IsOneIndexedEven k ↔ ¬ IsOneIndexedOdd k :=
  Nat.not_odd_iff_even.symm

lemma isOneIndexedOdd_iff_not_even {K : ℕ} (k : Fin K) :
    IsOneIndexedOdd k ↔ ¬ IsOneIndexedEven k :=
  Nat.not_even_iff_odd.symm

lemma isOneIndexedEven_succ_iff {K : ℕ} (k : ℕ) (hk : k + 1 < K) :
    IsOneIndexedEven (⟨k + 1, hk⟩ : Fin K) ↔
      IsOneIndexedOdd (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin K) := by
  rw [isOneIndexedEven_def, isOneIndexedOdd_def]
  exact Nat.even_add_one.trans Nat.not_even_iff_odd

lemma isOneIndexedOdd_succ_iff {K : ℕ} (k : ℕ) (hk : k + 1 < K) :
    IsOneIndexedOdd (⟨k + 1, hk⟩ : Fin K) ↔
      IsOneIndexedEven (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin K) := by
  rw [isOneIndexedOdd_def, isOneIndexedEven_def]
  exact Nat.odd_add_one.trans Nat.not_odd_iff_even

/-- Agreement on non-last 1-indexed even layers `{W^k, λ_k, u^{i,k} : k ≠ K, k even}`. -/
def AgreesOnEvenNonLast {K m : ℕ} {d : Fin (K + 1) → ℕ}
    (s₁ s₂ : MINLPState K m d) : Prop :=
  ∀ k : Fin K, k.val + 1 < K → IsOneIndexedEven k →
    s₁.P.W k = s₂.P.W k ∧ s₁.P.lam k = s₂.P.lam k ∧ ∀ i : Fin m, s₁.u i k = s₂.u i k

lemma agreesOnEvenNonLast_def {K m : ℕ} {d : Fin (K + 1) → ℕ}
    (s₁ s₂ : MINLPState K m d) :
    AgreesOnEvenNonLast s₁ s₂ ↔
      ∀ k : Fin K, k.val + 1 < K → IsOneIndexedEven k →
        s₁.P.W k = s₂.P.W k ∧ s₁.P.lam k = s₂.P.lam k ∧ ∀ i : Fin m, s₁.u i k = s₂.u i k :=
  Iff.rfl

/-- Agreement on non-last 1-indexed odd layers `{W^k, λ_k, u^{i,k} : k ≠ K, k odd}`. -/
def AgreesOnOddNonLast {K m : ℕ} {d : Fin (K + 1) → ℕ}
    (s₁ s₂ : MINLPState K m d) : Prop :=
  ∀ k : Fin K, k.val + 1 < K → IsOneIndexedOdd k →
    s₁.P.W k = s₂.P.W k ∧ s₁.P.lam k = s₂.P.lam k ∧ ∀ i : Fin m, s₁.u i k = s₂.u i k

lemma agreesOnOddNonLast_def {K m : ℕ} {d : Fin (K + 1) → ℕ}
    (s₁ s₂ : MINLPState K m d) :
    AgreesOnOddNonLast s₁ s₂ ↔
      ∀ k : Fin K, k.val + 1 < K → IsOneIndexedOdd k →
        s₁.P.W k = s₂.P.W k ∧ s₁.P.lam k = s₂.P.lam k ∧ ∀ i : Fin m, s₁.u i k = s₂.u i k :=
  Iff.rfl

/-- Fixed-variable relation `V_fix^1` for subproblem `(H1)`: parameters `(W^k, λ_k)` are fixed
for all 1-indexed even layers `k ∈ [K]` and activations `u^{i,k}` are fixed for all non-last
1-indexed even layers `k ∈ [K - 1]`. -/
def FixedInH1 {K m : ℕ} {d : Fin (K + 1) → ℕ}
    (s_ref s : MINLPState K m d) : Prop :=
  (∀ k : Fin K, IsOneIndexedEven k → s.P.W k = s_ref.P.W k ∧ s.P.lam k = s_ref.P.lam k) ∧
  (∀ (k : Fin K) (i : Fin m), k.val + 1 < K → IsOneIndexedEven k → s.u i k = s_ref.u i k)

lemma fixedInH1_def {K m : ℕ} {d : Fin (K + 1) → ℕ}
    (s_ref s : MINLPState K m d) :
    FixedInH1 s_ref s ↔
      (∀ k : Fin K, IsOneIndexedEven k → s.P.W k = s_ref.P.W k ∧ s.P.lam k = s_ref.P.lam k) ∧
      (∀ (k : Fin K) (i : Fin m), k.val + 1 < K → IsOneIndexedEven k → s.u i k = s_ref.u i k) :=
  Iff.rfl

lemma FixedInH1.refl {K m : ℕ} {d : Fin (K + 1) → ℕ} (s : MINLPState K m d) :
    FixedInH1 s s :=
  ⟨fun _ _ ↦ ⟨rfl, rfl⟩, fun _ _ _ _ ↦ rfl⟩

lemma FixedInH1.agreesOnEvenNonLast {K m : ℕ} {d : Fin (K + 1) → ℕ}
    {s_ref s : MINLPState K m d} (h : FixedInH1 s_ref s) :
    AgreesOnEvenNonLast s_ref s := by
  intro k hk heven
  obtain ⟨hW, hlam⟩ := h.1 k heven
  exact ⟨hW.symm, hlam.symm, fun i ↦ (h.2 k i hk heven).symm⟩

/-- Fixed-variable relation `V_fix^2` for subproblem `(H2)`: parameters `(W^k, λ_k)` are fixed
for all 1-indexed odd layers `k ∈ [K]` and activations `u^{i,k}` are fixed for all non-last
1-indexed odd layers `k ∈ [K - 1]`. -/
def FixedInH2 {K m : ℕ} {d : Fin (K + 1) → ℕ}
    (s_ref s : MINLPState K m d) : Prop :=
  (∀ k : Fin K, IsOneIndexedOdd k → s.P.W k = s_ref.P.W k ∧ s.P.lam k = s_ref.P.lam k) ∧
  (∀ (k : Fin K) (i : Fin m), k.val + 1 < K → IsOneIndexedOdd k → s.u i k = s_ref.u i k)

lemma fixedInH2_def {K m : ℕ} {d : Fin (K + 1) → ℕ}
    (s_ref s : MINLPState K m d) :
    FixedInH2 s_ref s ↔
      (∀ k : Fin K, IsOneIndexedOdd k → s.P.W k = s_ref.P.W k ∧ s.P.lam k = s_ref.P.lam k) ∧
      (∀ (k : Fin K) (i : Fin m), k.val + 1 < K → IsOneIndexedOdd k → s.u i k = s_ref.u i k) :=
  Iff.rfl

lemma FixedInH2.refl {K m : ℕ} {d : Fin (K + 1) → ℕ} (s : MINLPState K m d) :
    FixedInH2 s s :=
  ⟨fun _ _ ↦ ⟨rfl, rfl⟩, fun _ _ _ _ ↦ rfl⟩

lemma FixedInH2.agreesOnOddNonLast {K m : ℕ} {d : Fin (K + 1) → ℕ}
    {s_ref s : MINLPState K m d} (h : FixedInH2 s_ref s) :
    AgreesOnOddNonLast s_ref s := by
  intro k hk hodd
  obtain ⟨hW, hlam⟩ := h.1 k hodd
  exact ⟨hW.symm, hlam.symm, fun i ↦ (h.2 k i hk hodd).symm⟩

/-- Feasibility of state `s` in subproblem `(H1)` with fixed variables taken from `s_ref`. -/
def IsH1Feasible {K m : ℕ} {d : Fin (K + 1) → ℕ} (M₁ : ℝ) (M_hidden : Fin K → ℝ)
    (x : Fin m → Fin (d 0) → ℝ) (s_ref s : MINLPState K m d) : Prop :=
  IsValidMINLPState M₁ M_hidden x s ∧ FixedInH1 s_ref s

lemma isH1Feasible_def {K m : ℕ} {d : Fin (K + 1) → ℕ} (M₁ : ℝ) (M_hidden : Fin K → ℝ)
    (x : Fin m → Fin (d 0) → ℝ) (s_ref s : MINLPState K m d) :
    IsH1Feasible M₁ M_hidden x s_ref s ↔
      IsValidMINLPState M₁ M_hidden x s ∧ FixedInH1 s_ref s :=
  Iff.rfl

lemma IsH1Feasible.refl {K m : ℕ} {d : Fin (K + 1) → ℕ} {M₁ : ℝ} {M_hidden : Fin K → ℝ}
    {x : Fin m → Fin (d 0) → ℝ} {s : MINLPState K m d}
    (hs : IsValidMINLPState M₁ M_hidden x s) : IsH1Feasible M₁ M_hidden x s s :=
  ⟨hs, FixedInH1.refl s⟩

/-- Feasibility of state `s` in subproblem `(H2)` with fixed variables taken from `s_ref`. -/
def IsH2Feasible {K m : ℕ} {d : Fin (K + 1) → ℕ} (M₁ : ℝ) (M_hidden : Fin K → ℝ)
    (x : Fin m → Fin (d 0) → ℝ) (s_ref s : MINLPState K m d) : Prop :=
  IsValidMINLPState M₁ M_hidden x s ∧ FixedInH2 s_ref s

lemma isH2Feasible_def {K m : ℕ} {d : Fin (K + 1) → ℕ} (M₁ : ℝ) (M_hidden : Fin K → ℝ)
    (x : Fin m → Fin (d 0) → ℝ) (s_ref s : MINLPState K m d) :
    IsH2Feasible M₁ M_hidden x s_ref s ↔
      IsValidMINLPState M₁ M_hidden x s ∧ FixedInH2 s_ref s :=
  Iff.rfl

lemma IsH2Feasible.refl {K m : ℕ} {d : Fin (K + 1) → ℕ} {M₁ : ℝ} {M_hidden : Fin K → ℝ}
    {x : Fin m → Fin (d 0) → ℝ} {s : MINLPState K m d}
    (hs : IsValidMINLPState M₁ M_hidden x s) : IsH2Feasible M₁ M_hidden x s s :=
  ⟨hs, FixedInH2.refl s⟩

/-- Bilinear-freeness of subproblem `(H1)`: in every hidden or output layer `k = k' + 1`, either
the weight matrix `s.P.W k` is fixed to `s_ref.P.W k` or the incoming activation vector
`s.u i k'` is fixed to `s_ref.u i k'` (while layer `0` multiplies `s.P.W 0` by constant data
`x i`). Consequently, `(H1)` contains no products of two free decision variables. -/
theorem h1_bilinear_free {K m : ℕ} {d : Fin (K + 1) → ℕ} {M₁ : ℝ} {M_hidden : Fin K → ℝ}
    {x : Fin m → Fin (d 0) → ℝ} {s_ref s : MINLPState K m d}
    (hs : IsH1Feasible M₁ M_hidden x s_ref s) (k' : ℕ) (hk : k' + 1 < K) :
    s.P.W ⟨k' + 1, hk⟩ = s_ref.P.W ⟨k' + 1, hk⟩ ∨
    ∀ i : Fin m, s.u i ⟨k', Nat.lt_of_succ_lt hk⟩ = s_ref.u i ⟨k', Nat.lt_of_succ_lt hk⟩ := by
  rcases isOneIndexedEven_or_odd (⟨k' + 1, hk⟩ : Fin K) with heven | hodd
  · exact Or.inl (hs.2.1 ⟨k' + 1, hk⟩ heven).1
  · refine Or.inr fun i ↦ ?_
    have heven' : IsOneIndexedEven (⟨k', Nat.lt_of_succ_lt hk⟩ : Fin K) :=
      (isOneIndexedOdd_succ_iff k' hk).mp hodd
    exact hs.2.2 ⟨k', Nat.lt_of_succ_lt hk⟩ i hk heven'

/-- Bilinear-freeness of subproblem `(H2)`: in every hidden or output layer `k = k' + 1`, either
the weight matrix `s.P.W k` is fixed to `s_ref.P.W k` or the incoming activation vector
`s.u i k'` is fixed to `s_ref.u i k'` (and in layer `0`, `s.P.W 0` itself is fixed to
`s_ref.P.W 0`). Consequently, `(H2)` contains no products of two free decision variables. -/
theorem h2_bilinear_free {K m : ℕ} {d : Fin (K + 1) → ℕ} {M₁ : ℝ} {M_hidden : Fin K → ℝ}
    {x : Fin m → Fin (d 0) → ℝ} {s_ref s : MINLPState K m d}
    (hs : IsH2Feasible M₁ M_hidden x s_ref s) (k' : ℕ) (hk : k' + 1 < K) :
    s.P.W ⟨k' + 1, hk⟩ = s_ref.P.W ⟨k' + 1, hk⟩ ∨
    ∀ i : Fin m, s.u i ⟨k', Nat.lt_of_succ_lt hk⟩ = s_ref.u i ⟨k', Nat.lt_of_succ_lt hk⟩ := by
  rcases isOneIndexedEven_or_odd (⟨k' + 1, hk⟩ : Fin K) with heven | hodd
  · refine Or.inr fun i ↦ ?_
    have hodd' : IsOneIndexedOdd (⟨k', Nat.lt_of_succ_lt hk⟩ : Fin K) :=
      (isOneIndexedEven_succ_iff k' hk).mp heven
    exact hs.2.2 ⟨k', Nat.lt_of_succ_lt hk⟩ i hk hodd'
  · exact Or.inl (hs.2.1 ⟨k' + 1, hk⟩ hodd).1

/-- Optimality of `s₁` as a solution to subproblem `(H1)` with fixed variables from `s₀`. -/
def IsH1Optimal {K m : ℕ} [NeZero K] {d : Fin (K + 1) → ℕ} (M₁ : ℝ) (M_hidden : Fin K → ℝ)
    (x : Fin m → Fin (d 0) → ℝ) (ℓ : Bool → (Fin (d (Fin.last K)) → ℝ) → ℝ)
    (y : Fin m → Bool) (s₀ s₁ : MINLPState K m d) : Prop :=
  IsH1Feasible M₁ M_hidden x s₀ s₁ ∧
  ∀ s : MINLPState K m d, IsH1Feasible M₁ M_hidden x s₀ s →
    stateObjective ℓ y s₁ ≤ stateObjective ℓ y s

lemma isH1Optimal_def {K m : ℕ} [NeZero K] {d : Fin (K + 1) → ℕ} (M₁ : ℝ) (M_hidden : Fin K → ℝ)
    (x : Fin m → Fin (d 0) → ℝ) (ℓ : Bool → (Fin (d (Fin.last K)) → ℝ) → ℝ)
    (y : Fin m → Bool) (s₀ s₁ : MINLPState K m d) :
    IsH1Optimal M₁ M_hidden x ℓ y s₀ s₁ ↔
      IsH1Feasible M₁ M_hidden x s₀ s₁ ∧
      ∀ s : MINLPState K m d, IsH1Feasible M₁ M_hidden x s₀ s →
        stateObjective ℓ y s₁ ≤ stateObjective ℓ y s :=
  Iff.rfl

/-- Optimality of `s₂` as a solution to subproblem `(H2)` with fixed variables from `s₁`. -/
def IsH2Optimal {K m : ℕ} [NeZero K] {d : Fin (K + 1) → ℕ} (M₁ : ℝ) (M_hidden : Fin K → ℝ)
    (x : Fin m → Fin (d 0) → ℝ) (ℓ : Bool → (Fin (d (Fin.last K)) → ℝ) → ℝ)
    (y : Fin m → Bool) (s₁ s₂ : MINLPState K m d) : Prop :=
  IsH2Feasible M₁ M_hidden x s₁ s₂ ∧
  ∀ s : MINLPState K m d, IsH2Feasible M₁ M_hidden x s₁ s →
    stateObjective ℓ y s₂ ≤ stateObjective ℓ y s

lemma isH2Optimal_def {K m : ℕ} [NeZero K] {d : Fin (K + 1) → ℕ} (M₁ : ℝ) (M_hidden : Fin K → ℝ)
    (x : Fin m → Fin (d 0) → ℝ) (ℓ : Bool → (Fin (d (Fin.last K)) → ℝ) → ℝ)
    (y : Fin m → Bool) (s₁ s₂ : MINLPState K m d) :
    IsH2Optimal M₁ M_hidden x ℓ y s₁ s₂ ↔
      IsH2Feasible M₁ M_hidden x s₁ s₂ ∧
      ∀ s : MINLPState K m d, IsH2Feasible M₁ M_hidden x s₁ s →
        stateObjective ℓ y s₂ ≤ stateObjective ℓ y s :=
  Iff.rfl

/-- One full iteration `s₀ ↦ s₁ ↦ s₂` of Algorithm 1: `s₁` optimally solves `(H1)` with fixations
from `s₀`, and `s₂` optimally solves `(H2)` with fixations from `s₁`. -/
def IsAlternatingUpdate {K m : ℕ} [NeZero K] {d : Fin (K + 1) → ℕ} (M₁ : ℝ)
    (M_hidden : Fin K → ℝ) (x : Fin m → Fin (d 0) → ℝ)
    (ℓ : Bool → (Fin (d (Fin.last K)) → ℝ) → ℝ) (y : Fin m → Bool)
    (s₀ s₂ : MINLPState K m d) : Prop :=
  ∃ s₁ : MINLPState K m d,
    IsH1Optimal M₁ M_hidden x ℓ y s₀ s₁ ∧ IsH2Optimal M₁ M_hidden x ℓ y s₁ s₂

lemma isAlternatingUpdate_def {K m : ℕ} [NeZero K] {d : Fin (K + 1) → ℕ} (M₁ : ℝ)
    (M_hidden : Fin K → ℝ) (x : Fin m → Fin (d 0) → ℝ)
    (ℓ : Bool → (Fin (d (Fin.last K)) → ℝ) → ℝ) (y : Fin m → Bool)
    (s₀ s₂ : MINLPState K m d) :
    IsAlternatingUpdate M₁ M_hidden x ℓ y s₀ s₂ ↔
      ∃ s₁ : MINLPState K m d,
        IsH1Optimal M₁ M_hidden x ℓ y s₀ s₁ ∧ IsH2Optimal M₁ M_hidden x ℓ y s₁ s₂ :=
  Iff.rfl

/-- An alternating update starting from a valid MINLP state preserves validity and never
increases the objective value. -/
theorem IsAlternatingUpdate.objective_le {K m : ℕ} [NeZero K] {d : Fin (K + 1) → ℕ}
    {M₁ : ℝ} {M_hidden : Fin K → ℝ} {x : Fin m → Fin (d 0) → ℝ}
    {ℓ : Bool → (Fin (d (Fin.last K)) → ℝ) → ℝ} {y : Fin m → Bool}
    {s₀ s₂ : MINLPState K m d}
    (hs₀ : IsValidMINLPState M₁ M_hidden x s₀)
    (hstep : IsAlternatingUpdate M₁ M_hidden x ℓ y s₀ s₂) :
    IsValidMINLPState M₁ M_hidden x s₂ ∧ stateObjective ℓ y s₂ ≤ stateObjective ℓ y s₀ := by
  rcases hstep with ⟨s₁, hh1, hh2⟩
  have h10 : stateObjective ℓ y s₁ ≤ stateObjective ℓ y s₀ :=
    hh1.2 s₀ (IsH1Feasible.refl hs₀)
  have h21 : stateObjective ℓ y s₂ ≤ stateObjective ℓ y s₁ :=
    hh2.2 s₁ (IsH2Feasible.refl hh1.1.1)
  exact ⟨hh2.1.1, le_trans h21 h10⟩

/-- If an alternating update `s₀ ↦ s₁ ↦ s₂` yields no strict decrease in objective value, then
`s₀` is already optimal for `(H1)` and `s₁` is already optimal for `(H2)`. -/
theorem IsAlternatingUpdate.stationary_of_no_improvement {K m : ℕ} [NeZero K]
    {d : Fin (K + 1) → ℕ} {M₁ : ℝ} {M_hidden : Fin K → ℝ} {x : Fin m → Fin (d 0) → ℝ}
    {ℓ : Bool → (Fin (d (Fin.last K)) → ℝ) → ℝ} {y : Fin m → Bool}
    {s₀ s₁ s₂ : MINLPState K m d}
    (hs₀ : IsValidMINLPState M₁ M_hidden x s₀)
    (hh1 : IsH1Optimal M₁ M_hidden x ℓ y s₀ s₁)
    (hh2 : IsH2Optimal M₁ M_hidden x ℓ y s₁ s₂)
    (hno : stateObjective ℓ y s₀ ≤ stateObjective ℓ y s₂) :
    IsH1Optimal M₁ M_hidden x ℓ y s₀ s₀ ∧ IsH2Optimal M₁ M_hidden x ℓ y s₁ s₁ := by
  have h10 : stateObjective ℓ y s₁ ≤ stateObjective ℓ y s₀ :=
    hh1.2 s₀ (IsH1Feasible.refl hs₀)
  have h21 : stateObjective ℓ y s₂ ≤ stateObjective ℓ y s₁ :=
    hh2.2 s₁ (IsH2Feasible.refl hh1.1.1)
  have eq10 : stateObjective ℓ y s₁ = stateObjective ℓ y s₀ := by linarith
  have eq21 : stateObjective ℓ y s₂ = stateObjective ℓ y s₁ := by linarith
  refine ⟨⟨IsH1Feasible.refl hs₀, fun s hs ↦ ?_⟩, ⟨IsH2Feasible.refl hh1.1.1, fun s hs ↦ ?_⟩⟩
  · rw [← eq10]
    exact hh1.2 s hs
  · rw [← eq21]
    exact hh2.2 s hs

/-- Boolean encoding of the terminal-layer activation variables `u^{i,K}`. -/
noncomputable def terminalBoolAct {K m : ℕ} [NeZero K] {d : Fin (K + 1) → ℕ}
    (s : MINLPState K m d) : Fin m → Fin (d (Fin.last K)) → Bool :=
  fun i ↦ realVecToBool (uLast s.u i)

lemma terminalBoolAct_def {K m : ℕ} [NeZero K] {d : Fin (K + 1) → ℕ}
    (s : MINLPState K m d) :
    terminalBoolAct s = fun i ↦ realVecToBool (uLast s.u i) := by
  ext i
  simp [terminalBoolAct]

private lemma stateObjective_eq_of_terminalBoolAct_eq {K m : ℕ} [NeZero K] {d : Fin (K + 1) → ℕ}
    {M₁ : ℝ} {M_hidden : Fin K → ℝ} {x : Fin m → Fin (d 0) → ℝ}
    {ℓ : Bool → (Fin (d (Fin.last K)) → ℝ) → ℝ} {y : Fin m → Bool}
    {s₁ s₂ : MINLPState K m d}
    (hs₁ : IsValidMINLPState M₁ M_hidden x s₁)
    (hs₂ : IsValidMINLPState M₁ M_hidden x s₂)
    (hact : terminalBoolAct s₁ = terminalBoolAct s₂) :
    stateObjective ℓ y s₁ = stateObjective ℓ y s₂ := by
  rw [stateObjective_def, stateObjective_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hb₁ : IsBinaryVec (uLast s₁.u i) := isBinaryVec_uLast (hs₁.2.1 i (lastLayerIdx K))
  have hb₂ : IsBinaryVec (uLast s₂.u i) := isBinaryVec_uLast (hs₂.2.1 i (lastLayerIdx K))
  have hi : terminalBoolAct s₁ i = terminalBoolAct s₂ i := congrFun hact i
  have hu : uLast s₁.u i = uLast s₂.u i := by
    rw [← boolVecToReal_realVecToBool hb₁, ← boolVecToReal_realVecToBool hb₂]
    exact congrArg boolVecToReal hi
  rw [hu]

private lemma strictly_decreasing_lt {n : ℕ} {f : Fin (n + 1) → ℝ}
    (hdec : ∀ t : Fin n, f t.succ < f t.castSucc) {a b : Fin (n + 1)} (hab : a < b) :
    f b < f a := by
  rcases a with ⟨a, ha⟩
  rcases b with ⟨b, hb⟩
  simp only [Fin.lt_def] at hab
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hab
  induction k with
  | zero =>
      exact hdec ⟨a, Nat.lt_of_succ_lt_succ hb⟩
  | succ k ih =>
      have hk1 : a + k + 1 < n + 1 := Nat.lt_of_succ_lt hb
      have h1 : f ⟨a + k + 1, hk1⟩ < f ⟨a, ha⟩ := ih hk1 (Nat.lt_add_of_pos_right (Nat.succ_pos k))
      have h2 : f ⟨a + k + 1 + 1, hb⟩ < f ⟨a + k + 1, hk1⟩ :=
        hdec ⟨a + k + 1, Nat.lt_of_succ_lt_succ hb⟩
      exact lt_trans h2 h1

/-- Finite termination of Algorithm 1: because the objective `stateObjective ℓ y s` depends only
on the binary terminal activations `u^{i,K} ∈ {0, 1}^{m × d_K}`, any chain of `n + 1` valid MINLP
states with strictly decreasing objective satisfies `n + 1 ≤ 2 ^ (m * d_K)`. -/
theorem localSearch_finite_termination {K m n : ℕ} [NeZero K] {d : Fin (K + 1) → ℕ}
    {M₁ : ℝ} {M_hidden : Fin K → ℝ} {x : Fin m → Fin (d 0) → ℝ}
    {ℓ : Bool → (Fin (d (Fin.last K)) → ℝ) → ℝ} {y : Fin m → Bool}
    (s : Fin (n + 1) → MINLPState K m d)
    (hvalid : ∀ t : Fin (n + 1), IsValidMINLPState M₁ M_hidden x (s t))
    (hdec : ∀ t : Fin n, stateObjective ℓ y (s t.succ) < stateObjective ℓ y (s t.castSucc)) :
    n + 1 ≤ 2 ^ (m * d (Fin.last K)) := by
  have hinj : Function.Injective (fun t : Fin (n + 1) ↦ terminalBoolAct (s t)) := by
    intro a b hab
    have hobj : stateObjective ℓ y (s a) = stateObjective ℓ y (s b) :=
      stateObjective_eq_of_terminalBoolAct_eq (hvalid a) (hvalid b) hab
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact absurd hobj
        (ne_of_gt (strictly_decreasing_lt (f := fun t ↦ stateObjective ℓ y (s t)) hdec hlt))
    · rfl
    · exact absurd hobj
        (ne_of_lt (strictly_decreasing_lt (f := fun t ↦ stateObjective ℓ y (s t)) hdec hgt))
  have hcard := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, ← pow_mul] at hcard
  rwa [Nat.mul_comm] at hcard

end

end Papers.arxiv_2110_11382
