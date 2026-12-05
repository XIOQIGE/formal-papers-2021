module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bojan Mohar, "Min-max theorem for the game
   of Cops and Robber on geodesic spaces", arXiv:2112.03018, https://arxiv.org/abs/2112.03018.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_03018.Subdivision
public import Papers.arxiv_2112_03018.Volatile

/-!
# Limits of Strategies, Approximate-Limit Erratum, and Min-Max Theorem

This module formalizes Section 7 of Bojan Mohar, *Min-max theorem for the game of Cops and
Robber on geodesic spaces* (`arXiv:2112.03018`,
`CR_geodesic_spaces_minmaxthm.tex`, lines 454–505):

1. **Finite-game optimality and diagonal `ε`-approximate limit strategies**:
   `IsOptFiniteRobberChoice`, `IsOptFiniteCopChoice`, `IsApproxLimitRobber`, `IsApproxLimitCop`,
   `IsApproxLimitStrategies`, `exists_approxLimit_robberMoveStrategy`, and the lower-value bound
   `infVal_sub_four_mul_lt_gameOutcomeFrom_of_isApproxLimitRobber`.
2. **Fixed decreasing agility minimax and repaired Corollary 11**:
   `valRAt_le_iSup_infVal_of_decreasing`, `valCAt_eq_valRAt_of_decreasing`, and
   `exists_eps_optimal_pair_of_decreasing` (using a finite-horizon `optCopStep` strategy).
3. **Compiled-source erratum counterexample (`unitInterval`, `k = 1`, `τ n = 1 + 1 / (n + 1)`)**:
   `lemma10_corollary11_erratum_unitInterval` exhibits valid `ε`-approximate limit pairs
   `(s₀, q₀)` of optimal finite-game strategies refuting both inequalities of Lemma
   `\label{lem:approximate limits approximate the value}` and the upper bound of Corollary 11.
4. **Main Min-Max Theorem**:
   `stdVal_eq_sSup_infVal_decreasing`, `iSup_stdVal_le_valC`, `valRAt_le_iSup_stdVal`,
   `valC_eq_valR`, `valC_eq_iSup_stdVal`, `valR_eq_iSup_stdVal`, and `copsWin_iff_not_robberWins`,
   proved over any `[PseudoMetricSpace X] [CompactSpace X] [Nonempty X] [IsGeodesicSpace X]`.

## Main declarations

* `Papers.arxiv_2112_03018.IsOptFiniteRobberChoice`,
  `Papers.arxiv_2112_03018.IsOptFiniteCopChoice`,
  `Papers.arxiv_2112_03018.IsApproxLimitRobber`,
  `Papers.arxiv_2112_03018.IsApproxLimitCop`,
  `Papers.arxiv_2112_03018.IsApproxLimitStrategies`.
* `Papers.arxiv_2112_03018.exists_approxLimit_robberMoveStrategy`,
  `Papers.arxiv_2112_03018.infVal_sub_four_mul_lt_gameOutcomeFrom_of_isApproxLimitRobber`,
  `Papers.arxiv_2112_03018.infVal_le_valCFrom`,
  `Papers.arxiv_2112_03018.iSup_infVal_le_valCAt`.
* `Papers.arxiv_2112_03018.valRAt_le_iSup_infVal_of_decreasing`,
  `Papers.arxiv_2112_03018.valCAt_eq_valRAt_of_decreasing`,
  `Papers.arxiv_2112_03018.exists_eps_optimal_pair_of_decreasing`.
* `Papers.arxiv_2112_03018.lemma10_corollary11_erratum_unitInterval`.
* `Papers.arxiv_2112_03018.valC_eq_valR`,
  `Papers.arxiv_2112_03018.valC_eq_iSup_stdVal`,
  `Papers.arxiv_2112_03018.valR_eq_iSup_stdVal`,
  `Papers.arxiv_2112_03018.copsWin_iff_not_robberWins`.

## Source correspondence

* `CR_geodesic_spaces_minmaxthm.tex`, Section 7 (lines 454–505):
  - `ε`-approximate limits of strategies: `IsApproxLimitRobber`, `IsApproxLimitCop`,
    `IsApproxLimitStrategies`, `exists_approxLimit_robberMoveStrategy`.
  - Lemma `\label{lem:approximate limits approximate the value}` (valid robber half):
    `infVal_sub_four_mul_lt_gameOutcomeFrom_of_isApproxLimitRobber`, `infVal_le_valCFrom`,
    `iSup_infVal_le_valCAt`.
  - Repaired Corollary 11: `exists_eps_optimal_pair_of_decreasing`.
  - Theorem `\label{thm:ValC=ValR}`: `valCAt_eq_valRAt_of_decreasing`, `valC_eq_valR`.
  - Section 3 dichotomy (lines 160–163): `copsWin_iff_not_robberWins`.

## Formalization Notes

* In Lemma `\label{lem:approximate limits approximate the value}` and Corollary 11 (lines
  474–496), finite-horizon optimal cop strategies `q_i` may postpone capture until their final
  step `N_i - 1`, so a diagonal `ε`-approximate limit `q₀` can coincide with `CopStrategy.stay`
  while `valRAt = valCAt = 0`. On `X = unitInterval`, `k = 1`, `τ n = 1 + 1 / (n + 1)`, `r₀ = 0`,
  `c₀ = fun _ ↦ 1`, `N_i = i + 1`, and `ε = 1 / 8`, `lemma10_corollary11_erratum_unitInterval`
  exhibits valid `ε`-approximate limit pairs `(s₀, q₀)` refuting both inequalities of Lemma 10
  and Corollary 11. Replacing `q₀` with a uniform finite-horizon `optCopStep` strategy repairs
  Corollary 11 (`exists_eps_optimal_pair_of_decreasing`) and establishes Theorem 12
  (`valC_eq_valR`).
-/

public section

namespace Papers.arxiv_2112_03018

/-! ### 1. Finite-Game Optimality and Diagonal `ε`-Approximate Limits -/

section FiniteOptAndLimits

section Definitions

variable {X : Type*} [PseudoMetricSpace X] {k : ℕ} [NeZero k]

/-- `r'` is an optimal robber move at the first step of the `(m + 1)`-step finite game
`finiteVal (m + 1) r c τ`. -/
def IsOptFiniteRobberChoice (m : ℕ) (r : X) (c : Fin k → X) (τ : ℕ → ℝ) (r' : X) : Prop :=
  dist r r' ≤ max (τ 0) 0 ∧
    sInf ((fun c' ↦ finiteVal m r' c' (shift τ)) '' Metric.closedBall c (max (τ 0) 0)) =
      finiteVal (m + 1) r c τ

lemma isOptFiniteRobberChoice_def (m : ℕ) (r : X) (c : Fin k → X) (τ : ℕ → ℝ) (r' : X) :
    IsOptFiniteRobberChoice m r c τ r' ↔
      dist r r' ≤ max (τ 0) 0 ∧
        sInf ((fun c' ↦ finiteVal m r' c' (shift τ)) '' Metric.closedBall c (max (τ 0) 0)) =
          finiteVal (m + 1) r c τ :=
  Iff.rfl

/-- `c'` is an optimal cop response to `r'` at the first step of the `(m + 1)`-step finite game
from `c` with agility `τ`. -/
def IsOptFiniteCopChoice (m : ℕ) (r' : X) (c : Fin k → X) (τ : ℕ → ℝ)
    (c' : Fin k → X) : Prop :=
  dist c c' ≤ max (τ 0) 0 ∧
    finiteVal m r' c' (shift τ) =
      sInf ((fun c'' ↦ finiteVal m r' c'' (shift τ)) '' Metric.closedBall c (max (τ 0) 0))

lemma isOptFiniteCopChoice_def (m : ℕ) (r' : X) (c : Fin k → X) (τ : ℕ → ℝ)
    (c' : Fin k → X) :
    IsOptFiniteCopChoice m r' c τ c' ↔
      dist c c' ≤ max (τ 0) 0 ∧
        finiteVal m r' c' (shift τ) =
          sInf ((fun c'' ↦ finiteVal m r' c'' (shift τ)) ''
            Metric.closedBall c (max (τ 0) 0)) :=
  Iff.rfl

/-- Finite `δ`-net predicate on `X × (Fin k → X)`. -/
def IsEpsNet (Y : Finset (X × (Fin k → X))) (δ : ℝ) : Prop :=
  ∀ p : X × (Fin k → X), ∃ q ∈ Y, dist p q < δ

omit [NeZero k] in
lemma isEpsNet_def (Y : Finset (X × (Fin k → X))) (δ : ℝ) :
    IsEpsNet Y δ ↔ ∀ p : X × (Fin k → X), ∃ q ∈ Y, dist p q < δ :=
  Iff.rfl

/-- Nested diagonal subsequence predicate along `N : ℕ → ℕ`: `subSeq (n + 1)` is a subsequence
of `subSeq n` and `n + 1 ≤ N (subSeq n i)` for every `n, i`. -/
def IsNestedSubseq (N : ℕ → ℕ) (subSeq : ℕ → ℕ → ℕ) : Prop :=
  StrictMono (subSeq 0) ∧
    (∀ n, ∃ f : ℕ → ℕ, StrictMono f ∧ subSeq (n + 1) = subSeq n ∘ f) ∧
    (∀ n i, n + 1 ≤ N (subSeq n i))

lemma isNestedSubseq_def (N : ℕ → ℕ) (subSeq : ℕ → ℕ → ℕ) :
    IsNestedSubseq N subSeq ↔
      StrictMono (subSeq 0) ∧
        (∀ n, ∃ f : ℕ → ℕ, StrictMono f ∧ subSeq (n + 1) = subSeq n ∘ f) ∧
        (∀ n i, n + 1 ≤ N (subSeq n i)) :=
  Iff.rfl

lemma IsNestedSubseq.strictMono {N : ℕ → ℕ} {subSeq : ℕ → ℕ → ℕ}
    (h : IsNestedSubseq N subSeq) (n : ℕ) : StrictMono (subSeq n) := by
  induction n with
  | zero => exact h.1
  | succ n ih =>
    obtain ⟨f, hf, hEq⟩ := h.2.1 n
    rw [hEq]
    exact ih.comp hf

lemma IsNestedSubseq.mem_range_of_le {N : ℕ → ℕ} {subSeq : ℕ → ℕ → ℕ}
    (h : IsNestedSubseq N subSeq) {n m : ℕ} (hnm : n ≤ m) (i : ℕ) :
    subSeq m i ∈ Set.range (subSeq n) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  induction d generalizing i with
  | zero => exact ⟨i, rfl⟩
  | succ d ih =>
    obtain ⟨f, _, hEq⟩ := h.2.1 (n + d)
    have hmem : subSeq (n + d + 1) i = subSeq (n + d) (f i) := by rw [hEq]; rfl
    rw [← Nat.add_assoc, hmem]
    exact ih (f i) (Nat.le_add_right n d)

/-- Robber strategy `s₀` is an `ε`-approximate limit of optimal finite-game strategies for
`(N_i, τ)` using finite nets `Y n` (`ε_n = ε / 2^(n+2)`) and nested subsequences `subSeq n`. -/
def IsApproxLimitRobberWith (τ : ℕ → ℝ) (ε : ℝ) (N : ℕ → ℕ)
    (Y : ℕ → Finset (X × (Fin k → X))) (subSeq : ℕ → ℕ → ℕ)
    (s₀ : RobberMoveStrategy X k) : Prop :=
  (∀ n, IsEpsNet (Y n) (ε / 2 ^ (n + 2))) ∧
    IsNestedSubseq N subSeq ∧
    ∃ (sFin : ℕ → ℕ → X → (Fin k → X) → X) (sLim : ℕ → X × (Fin k → X) → X),
      (∀ i n, n < N i → ∀ r c,
        IsOptFiniteRobberChoice (N i - n - 1) r c (shift^[n] τ) (sFin i n r c)) ∧
      (∀ n, ∀ p ∈ Y n,
        dist p.1 (sLim n p) ≤ max (τ n) 0 ∧
        Filter.Tendsto (fun i ↦ sFin (subSeq n i) n p.1 p.2)
          Filter.atTop (nhds (sLim n p)) ∧
        ∀ i, dist (sFin (subSeq n i) n p.1 p.2) (sLim n p) < ε / 2 ^ (n + 2)) ∧
      (∀ n r c,
        ((r, c) ∈ Y n → s₀.move r c (shift^[n] τ) = sLim n (r, c)) ∧
        ∃ p ∈ Y n, (∀ q ∈ Y n, dist (r, c) p ≤ dist (r, c) q) ∧
          dist (r, c) p < ε / 2 ^ (n + 2) ∧
          dist (s₀.move r c (shift^[n] τ)) (sLim n p) ≤ dist r p.1)

lemma isApproxLimitRobberWith_def (τ : ℕ → ℝ) (ε : ℝ) (N : ℕ → ℕ)
    (Y : ℕ → Finset (X × (Fin k → X))) (subSeq : ℕ → ℕ → ℕ)
    (s₀ : RobberMoveStrategy X k) :
    IsApproxLimitRobberWith τ ε N Y subSeq s₀ ↔
      (∀ n, IsEpsNet (Y n) (ε / 2 ^ (n + 2))) ∧
      IsNestedSubseq N subSeq ∧
      ∃ (sFin : ℕ → ℕ → X → (Fin k → X) → X) (sLim : ℕ → X × (Fin k → X) → X),
        (∀ i n, n < N i → ∀ r c,
          IsOptFiniteRobberChoice (N i - n - 1) r c (shift^[n] τ) (sFin i n r c)) ∧
        (∀ n, ∀ p ∈ Y n,
          dist p.1 (sLim n p) ≤ max (τ n) 0 ∧
          Filter.Tendsto (fun i ↦ sFin (subSeq n i) n p.1 p.2)
            Filter.atTop (nhds (sLim n p)) ∧
          ∀ i, dist (sFin (subSeq n i) n p.1 p.2) (sLim n p) < ε / 2 ^ (n + 2)) ∧
        (∀ n r c,
          ((r, c) ∈ Y n → s₀.move r c (shift^[n] τ) = sLim n (r, c)) ∧
          ∃ p ∈ Y n, (∀ q ∈ Y n, dist (r, c) p ≤ dist (r, c) q) ∧
            dist (r, c) p < ε / 2 ^ (n + 2) ∧
            dist (s₀.move r c (shift^[n] τ)) (sLim n p) ≤ dist r p.1) :=
  Iff.rfl

/-- Cop strategy `q₀` is an `ε`-approximate limit of optimal finite-game strategies for
`(N_i, τ)` using finite nets `Y n` and nested subsequences `subSeq n`. -/
def IsApproxLimitCopWith (τ : ℕ → ℝ) (ε : ℝ) (N : ℕ → ℕ)
    (Y : ℕ → Finset (X × (Fin k → X))) (subSeq : ℕ → ℕ → ℕ)
    (q₀ : CopStrategy X k) : Prop :=
  (∀ n, IsEpsNet (Y n) (ε / 2 ^ (n + 2))) ∧
    IsNestedSubseq N subSeq ∧
    ∃ (qFin : ℕ → ℕ → X → (Fin k → X) → (Fin k → X))
      (qLim : ℕ → X × (Fin k → X) → (Fin k → X)),
      (∀ i n, n < N i → ∀ r' c,
        IsOptFiniteCopChoice (N i - n - 1) r' c (shift^[n] τ) (qFin i n r' c)) ∧
      (∀ n, ∀ p ∈ Y n,
        dist p.2 (qLim n p) ≤ max (τ n) 0 ∧
        Filter.Tendsto (fun i ↦ qFin (subSeq n i) n p.1 p.2)
          Filter.atTop (nhds (qLim n p)) ∧
        ∀ i, dist (qFin (subSeq n i) n p.1 p.2) (qLim n p) < ε / 2 ^ (n + 2)) ∧
      (∀ n r' c,
        ((r', c) ∈ Y n → q₀.move r' c (shift^[n] τ) = qLim n (r', c)) ∧
        ∃ p ∈ Y n, (∀ q ∈ Y n, dist (r', c) p ≤ dist (r', c) q) ∧
          dist (r', c) p < ε / 2 ^ (n + 2) ∧
          dist (q₀.move r' c (shift^[n] τ)) (qLim n p) ≤ dist c p.2)

lemma isApproxLimitCopWith_def (τ : ℕ → ℝ) (ε : ℝ) (N : ℕ → ℕ)
    (Y : ℕ → Finset (X × (Fin k → X))) (subSeq : ℕ → ℕ → ℕ)
    (q₀ : CopStrategy X k) :
    IsApproxLimitCopWith τ ε N Y subSeq q₀ ↔
      (∀ n, IsEpsNet (Y n) (ε / 2 ^ (n + 2))) ∧
      IsNestedSubseq N subSeq ∧
      ∃ (qFin : ℕ → ℕ → X → (Fin k → X) → (Fin k → X))
        (qLim : ℕ → X × (Fin k → X) → (Fin k → X)),
        (∀ i n, n < N i → ∀ r' c,
          IsOptFiniteCopChoice (N i - n - 1) r' c (shift^[n] τ) (qFin i n r' c)) ∧
        (∀ n, ∀ p ∈ Y n,
          dist p.2 (qLim n p) ≤ max (τ n) 0 ∧
          Filter.Tendsto (fun i ↦ qFin (subSeq n i) n p.1 p.2)
            Filter.atTop (nhds (qLim n p)) ∧
          ∀ i, dist (qFin (subSeq n i) n p.1 p.2) (qLim n p) < ε / 2 ^ (n + 2)) ∧
        (∀ n r' c,
          ((r', c) ∈ Y n → q₀.move r' c (shift^[n] τ) = qLim n (r', c)) ∧
          ∃ p ∈ Y n, (∀ q ∈ Y n, dist (r', c) p ≤ dist (r', c) q) ∧
            dist (r', c) p < ε / 2 ^ (n + 2) ∧
            dist (q₀.move r' c (shift^[n] τ)) (qLim n p) ≤ dist c p.2) :=
  Iff.rfl

/-- Robber strategy `s₀` is an `ε`-approximate limit of optimal finite-game strategies. -/
def IsApproxLimitRobber (τ : ℕ → ℝ) (ε : ℝ) (N : ℕ → ℕ)
    (s₀ : RobberMoveStrategy X k) : Prop :=
  ∃ Y subSeq, IsApproxLimitRobberWith τ ε N Y subSeq s₀

lemma isApproxLimitRobber_def (τ : ℕ → ℝ) (ε : ℝ) (N : ℕ → ℕ) (s₀ : RobberMoveStrategy X k) :
    IsApproxLimitRobber τ ε N s₀ ↔ ∃ Y subSeq, IsApproxLimitRobberWith τ ε N Y subSeq s₀ :=
  Iff.rfl

/-- Cop strategy `q₀` is an `ε`-approximate limit of optimal finite-game strategies. -/
def IsApproxLimitCop (τ : ℕ → ℝ) (ε : ℝ) (N : ℕ → ℕ) (q₀ : CopStrategy X k) : Prop :=
  ∃ Y subSeq, IsApproxLimitCopWith τ ε N Y subSeq q₀

lemma isApproxLimitCop_def (τ : ℕ → ℝ) (ε : ℝ) (N : ℕ → ℕ) (q₀ : CopStrategy X k) :
    IsApproxLimitCop τ ε N q₀ ↔ ∃ Y subSeq, IsApproxLimitCopWith τ ε N Y subSeq q₀ :=
  Iff.rfl

/-- Joint `ε`-approximate limit pair `(s₀, q₀)` sharing the same finite nets `Y n` and nested
subsequences `subSeq n` (Section 7, lines 465–473). -/
def IsApproxLimitStrategies (τ : ℕ → ℝ) (ε : ℝ) (N : ℕ → ℕ)
    (s₀ : RobberMoveStrategy X k) (q₀ : CopStrategy X k) : Prop :=
  ∃ Y subSeq, IsApproxLimitRobberWith τ ε N Y subSeq s₀ ∧ IsApproxLimitCopWith τ ε N Y subSeq q₀

lemma isApproxLimitStrategies_def (τ : ℕ → ℝ) (ε : ℝ) (N : ℕ → ℕ)
    (s₀ : RobberMoveStrategy X k) (q₀ : CopStrategy X k) :
    IsApproxLimitStrategies τ ε N s₀ q₀ ↔
      ∃ Y subSeq, IsApproxLimitRobberWith τ ε N Y subSeq s₀ ∧
        IsApproxLimitCopWith τ ε N Y subSeq q₀ :=
  Iff.rfl

lemma IsApproxLimitStrategies.isApproxLimitRobber {τ : ℕ → ℝ} {ε : ℝ} {N : ℕ → ℕ}
    {s₀ : RobberMoveStrategy X k} {q₀ : CopStrategy X k}
    (h : IsApproxLimitStrategies τ ε N s₀ q₀) : IsApproxLimitRobber τ ε N s₀ :=
  let ⟨Y, subSeq, hs, _⟩ := h
  ⟨Y, subSeq, hs⟩

lemma IsApproxLimitStrategies.isApproxLimitCop {τ : ℕ → ℝ} {ε : ℝ} {N : ℕ → ℕ}
    {s₀ : RobberMoveStrategy X k} {q₀ : CopStrategy X k}
    (h : IsApproxLimitStrategies τ ε N s₀ q₀) : IsApproxLimitCop τ ε N q₀ :=
  let ⟨Y, subSeq, _, hq⟩ := h
  ⟨Y, subSeq, hq⟩

end Definitions

section GeodesicFiniteChoiceLemmas

variable {X : Type*} [PseudoMetricSpace X] [TauCeti.IsGeodesicSpace X] {k : ℕ} [NeZero k]

lemma isOptFiniteRobberChoice_optRobberStep [CompactSpace X] (m : ℕ) (r : X) (c : Fin k → X)
    (τ : ℕ → ℝ) : IsOptFiniteRobberChoice m r c τ (optRobberStep m r c τ) :=
  ⟨by rw [dist_comm]; exact Metric.mem_closedBall.mp (optRobberStep_mem_closedBall m r c τ),
    optRobberStep_spec m r c τ⟩

lemma isOptFiniteCopChoice_optCopStep [CompactSpace X] (m : ℕ) (r' : X) (c : Fin k → X)
    (τ : ℕ → ℝ) : IsOptFiniteCopChoice m r' c τ (optCopStep m r' c τ) :=
  ⟨by rw [dist_comm]; exact Metric.mem_closedBall.mp (optCopStep_mem_closedBall m r' c τ),
    optCopStep_spec m r' c τ⟩

omit [TauCeti.IsGeodesicSpace X] in
lemma le_finiteVal_of_isOptFiniteRobberChoice {m : ℕ} {r r' : X} {c c' : Fin k → X}
    {τ : ℕ → ℝ} (hopt : IsOptFiniteRobberChoice m r c τ r')
    (hc' : ∀ i, dist (c i) (c' i) ≤ max (τ 0) 0) :
    finiteVal (m + 1) r c τ ≤ finiteVal m r' c' (shift τ) := by
  rw [← hopt.2]
  have hc'_mem : c' ∈ Metric.closedBall c (max (τ 0) 0) := by
    rw [Metric.mem_closedBall]
    exact (dist_pi_le_iff (le_max_right (τ 0) 0)).2 fun i ↦ by rw [dist_comm]; exact hc' i
  exact csInf_le ⟨0, by rintro _ ⟨c'', _, rfl⟩; exact finiteVal_nonneg m r' c'' (shift τ)⟩
    ⟨c', hc'_mem, rfl⟩

lemma finiteVal_le_succ_of_isOptFiniteCopChoice {m : ℕ} {r r' : X} {c c' : Fin k → X}
    {τ : ℕ → ℝ} (hopt : IsOptFiniteCopChoice m r' c τ c')
    (hr' : dist r r' ≤ max (τ 0) 0) :
    finiteVal m r' c' (shift τ) ≤ finiteVal (m + 1) r c τ := by
  rw [hopt.2, finiteVal_succ]
  have hr'_mem : r' ∈ Metric.closedBall r (max (τ 0) 0) := by
    rw [Metric.mem_closedBall, dist_comm]; exact hr'
  have houter : BddAbove ((fun u ↦ sInf ((fun c'' ↦ finiteVal m u c'' (shift τ)) ''
      Metric.closedBall c (max (τ 0) 0))) '' Metric.closedBall r (max (τ 0) 0)) := by
    refine ⟨copDist r c + max (τ 0) 0, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    have hbb : BddBelow ((fun c'' ↦ finiteVal m u c'' (shift τ)) ''
        Metric.closedBall c (max (τ 0) 0)) :=
      ⟨0, by rintro _ ⟨c'', _, rfl⟩; exact finiteVal_nonneg m u c'' (shift τ)⟩
    refine (csInf_le hbb ⟨c, Metric.mem_closedBall_self (le_max_right _ _), rfl⟩).trans ?_
    have h1 := finiteVal_le_copDist m u c (shift τ)
    have h2 := (abs_sub_le_iff.mp (abs_copDist_sub_le u r c c)).1
    rw [dist_self, add_zero] at h2
    have h3 : dist u r ≤ max (τ 0) 0 := Metric.mem_closedBall.mp hu
    linarith
  exact le_csSup houter ⟨r', hr'_mem, rfl⟩

end GeodesicFiniteChoiceLemmas

section LimitExistenceAndLowerBound

variable {X : Type*} [PseudoMetricSpace X] [CompactSpace X] [Nonempty X]
  [TauCeti.IsGeodesicSpace X] {k : ℕ} [NeZero k]

omit [TauCeti.IsGeodesicSpace X] [NeZero k] in
/-- Existence of a nonempty finite `δ`-net covering `X × (Fin k → X)`. -/
theorem exists_isEpsNet {δ : ℝ} (hδ : 0 < δ) :
    ∃ Y : Finset (X × (Fin k → X)), Y.Nonempty ∧ IsEpsNet Y δ := by
  classical
  have hcov : (Set.univ : Set (X × (Fin k → X))) ⊆
      ⋃ p : X × (Fin k → X), Metric.ball p δ :=
    fun p _ ↦ Set.mem_iUnion.2 ⟨p, Metric.mem_ball_self hδ⟩
  obtain ⟨Y, hY⟩ := isCompact_univ.elim_finite_subcover
    (fun p : X × (Fin k → X) ↦ Metric.ball p δ) (fun _ ↦ Metric.isOpen_ball) hcov
  have hne : Y.Nonempty := by
    let p₀ : X × (Fin k → X) := Classical.arbitrary _
    have hp₀ := hY (Set.mem_univ p₀)
    rw [Set.mem_iUnion₂] at hp₀
    obtain ⟨q, hq, _⟩ := hp₀
    exact ⟨q, hq⟩
  refine ⟨Y, hne, fun p ↦ ?_⟩
  have hp := hY (Set.mem_univ p)
  rw [Set.mem_iUnion₂] at hp
  obtain ⟨q, hq, hpq⟩ := hp
  exact ⟨q, hq, Metric.mem_ball.mp hpq⟩

private lemma exists_finset_subseq_converge {α Z : Type*} [PseudoMetricSpace Z] [CompactSpace Z]
    [Nonempty Z] {N : ℕ → ℕ} (hN : Filter.Tendsto N Filter.atTop Filter.atTop)
    {prev : ℕ → ℕ} (hprev : StrictMono prev) (n₀ : ℕ) (S : Finset α) (u : α → ℕ → Z)
    (center : α → Z) {rad : ℝ}
    (hu : ∀ x ∈ S, ∀ i, n₀ ≤ N i → dist (center x) (u x i) ≤ rad)
    {η : ℝ} (hη : 0 < η) :
    ∃ (f : ℕ → ℕ) (lim : α → Z), StrictMono f ∧ (∀ i, n₀ ≤ N (prev (f i))) ∧
      ∀ x ∈ S, dist (center x) (lim x) ≤ rad ∧
        Filter.Tendsto (fun i ↦ u x (prev (f i))) Filter.atTop (nhds (lim x)) ∧
        ∀ i, dist (u x (prev (f i))) (lim x) < η := by
  classical
  have htendN : Filter.Tendsto (N ∘ prev) Filter.atTop Filter.atTop :=
    hN.comp hprev.tendsto_atTop
  obtain ⟨M₀, hM₀⟩ :=
    Filter.eventually_atTop.mp (htendN.eventually (Filter.eventually_ge_atTop n₀))
  let shiftF : ℕ → ℕ := fun i ↦ i + M₀
  have hshiftF : StrictMono shiftF := fun _ _ h ↦ Nat.add_lt_add_right h M₀
  have hn₀ : ∀ i, n₀ ≤ N (prev (shiftF i)) := fun i ↦ hM₀ (i + M₀) (Nat.le_add_left M₀ i)
  have hmain : ∀ T : Finset α,
      (∀ x ∈ T, ∀ i, n₀ ≤ N i → dist (center x) (u x i) ≤ rad) →
      ∃ (g : ℕ → ℕ) (lim : α → Z), StrictMono g ∧
        ∀ x ∈ T, dist (center x) (lim x) ≤ rad ∧
          Filter.Tendsto (fun i ↦ u x (prev (shiftF (g i)))) Filter.atTop (nhds (lim x)) ∧
          ∀ i, dist (u x (prev (shiftF (g i)))) (lim x) < η := by
    intro T
    induction T using Finset.induction with
    | empty =>
      intro _
      exact ⟨id, fun _ ↦ Classical.arbitrary Z, strictMono_id, fun _ hx ↦ by simp at hx⟩
    | @insert a T ha ih =>
      intro huT
      obtain ⟨g, limT, hg, hT⟩ := ih fun x hx ↦ huT x (Finset.mem_insert_of_mem hx)
      let seqA : ℕ → Z := fun i ↦ u a (prev (shiftF (g i)))
      obtain ⟨la, _, h, hh, hla⟩ := isCompact_univ.tendsto_subseq (x := seqA)
        (fun _ ↦ Set.mem_univ _)
      have hla_ball : dist (center a) la ≤ rad := by
        have hmem : ∀ i, seqA (h i) ∈ Metric.closedBall (center a) rad := fun i ↦ by
          rw [Metric.mem_closedBall, dist_comm]
          exact huT a (Finset.mem_insert_self a T) _ (hn₀ (g (h i)))
        have hcl :=
          Metric.isClosed_closedBall.mem_of_tendsto hla (Filter.Eventually.of_forall hmem)
        rwa [Metric.mem_closedBall, dist_comm] at hcl
      obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hla η hη
      let h' : ℕ → ℕ := fun i ↦ g (h (i + K))
      have hh' : StrictMono h' := fun _ _ hab ↦ hg (hh (Nat.add_lt_add_right hab K))
      let lim : α → Z := fun x ↦ if x = a then la else limT x
      refine ⟨h', lim, hh', fun x hx ↦ ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hxT
      · simp only [lim, ↓reduceIte]
        refine ⟨hla_ball, ?_, fun i ↦ hK (i + K) (Nat.le_add_left K i)⟩
        exact (Filter.tendsto_add_atTop_iff_nat K).mpr hla
      · have hne : x ≠ a := fun heq ↦ ha (heq ▸ hxT)
        simp only [lim, hne, ↓reduceIte]
        obtain ⟨hx_rad, hx_tend, hx_dist⟩ := hT x hxT
        have hsub : StrictMono (fun i ↦ h (i + K)) :=
          fun _ _ hab ↦ hh (Nat.add_lt_add_right hab K)
        refine ⟨hx_rad, hx_tend.comp hsub.tendsto_atTop, fun i ↦ hx_dist (h (i + K))⟩
  obtain ⟨g, lim, hg, hS⟩ := hmain S hu
  exact ⟨shiftF ∘ g, lim, hshiftF.comp hg, fun i ↦ hn₀ (g i), hS⟩

/-- Existence of a valid `ε`-approximate limit robber move strategy for any decreasing agility `τ`
and any horizon sequence `N_i → ∞` (Section 7, lines 465–473). -/
theorem exists_approxLimit_robberMoveStrategy {τ : ℕ → ℝ} (hτ : IsDecreasingAgility τ)
    {ε : ℝ} (hε : 0 < ε) {N : ℕ → ℕ} (hN : Filter.Tendsto N Filter.atTop Filter.atTop) :
    ∃ s₀ : RobberMoveStrategy X k, IsApproxLimitRobber τ ε N s₀ := by
  classical
  have hnet_ex : ∀ n : ℕ, ∃ Y : Finset (X × (Fin k → X)),
      Y.Nonempty ∧ IsEpsNet Y (ε / 2 ^ (n + 2)) :=
    fun n ↦ exists_isEpsNet (by positivity)
  choose Y hYne hYnet using hnet_ex
  let sFin : ℕ → ℕ → X → (Fin k → X) → X :=
    fun i n r c ↦ if n < N i then optRobberStep (N i - n - 1) r c (shift^[n] τ) else r
  have hsFin_opt : ∀ i n, n < N i → ∀ r c,
      IsOptFiniteRobberChoice (N i - n - 1) r c (shift^[n] τ) (sFin i n r c) := by
    intro i n hn r c
    simp only [sFin, hn, ↓reduceIte]
    exact isOptFiniteRobberChoice_optRobberStep (N i - n - 1) r c (shift^[n] τ)
  have hsFin_dist : ∀ (n : ℕ) (p : X × (Fin k → X)) (i : ℕ), n + 1 ≤ N i →
      dist p.1 (sFin i n p.1 p.2) ≤ max (τ n) 0 := by
    intro n p i hni
    have hopt := hsFin_opt i n hni p.1 p.2
    simpa [shift_iterate] using hopt.1
  let StepState (n : ℕ) :=
    { d : (ℕ → ℕ) × (X × (Fin k → X) → X) //
      StrictMono d.1 ∧ (∀ i, n + 1 ≤ N (d.1 i)) ∧
        ∀ p ∈ Y n, dist p.1 (d.2 p) ≤ max (τ n) 0 ∧
          Filter.Tendsto (fun i ↦ sFin (d.1 i) n p.1 p.2) Filter.atTop (nhds (d.2 p)) ∧
          ∀ i, dist (sFin (d.1 i) n p.1 p.2) (d.2 p) < ε / 2 ^ (n + 2) }
  have hstep0 : ∃ d : StepState 0, True := by
    obtain ⟨f, lim, hf, hNf, hlim⟩ := exists_finset_subseq_converge hN strictMono_id 1 (Y 0)
      (fun p i ↦ sFin i 0 p.1 p.2) (fun p ↦ p.1) (fun p _ i hi ↦ hsFin_dist 0 p i hi)
      (η := ε / 2 ^ (0 + 2)) (by positivity)
    exact ⟨⟨(f, lim), hf, hNf, hlim⟩, trivial⟩
  let nextState (n : ℕ) (dn : StepState n) : Σ' (f : ℕ → ℕ),
      StrictMono f ∧ ∃ d' : StepState (n + 1), d'.1.1 = dn.1.1 ∘ f := by
    have hex := exists_finset_subseq_converge hN dn.2.1 (n + 2) (Y (n + 1))
      (fun p i ↦ sFin i (n + 1) p.1 p.2) (fun p ↦ p.1)
      (fun p _ i hi ↦ hsFin_dist (n + 1) p i hi) (η := ε / 2 ^ (n + 1 + 2)) (by positivity)
    let f := hex.choose
    let lim := hex.choose_spec.choose
    have hspec := hex.choose_spec.choose_spec
    exact ⟨f, hspec.1, ⟨(dn.1.1 ∘ f, lim), dn.2.1.comp hspec.1, hspec.2.1, hspec.2.2⟩, rfl⟩
  let seqData : ∀ n, StepState n := fun n ↦
    Nat.rec hstep0.choose (fun k dk ↦ (nextState k dk).2.2.choose) n
  let subSeq : ℕ → ℕ → ℕ := fun n ↦ (seqData n).1.1
  let sLim : ℕ → X × (Fin k → X) → X := fun n ↦ (seqData n).1.2
  have hnested : IsNestedSubseq N subSeq := by
    refine ⟨(seqData 0).2.1, fun n ↦ ?_, fun n i ↦ (seqData n).2.2.1 i⟩
    refine ⟨(nextState n (seqData n)).1, (nextState n (seqData n)).2.1, ?_⟩
    exact (nextState n (seqData n)).2.2.choose_spec
  let chooseClosest : ℕ → X × (Fin k → X) → X × (Fin k → X) := fun n rc ↦
    (Finset.exists_min_image (Y n) (fun q ↦ dist rc q) (hYne n)).choose
  have hclosest_spec : ∀ n rc, chooseClosest n rc ∈ Y n ∧
      ∀ q ∈ Y n, dist rc (chooseClosest n rc) ≤ dist rc q := fun n rc ↦
    (Finset.exists_min_image (Y n) (fun q ↦ dist rc q) (hYne n)).choose_spec
  have hclosest_net : ∀ n rc, dist rc (chooseClosest n rc) < ε / 2 ^ (n + 2) := by
    intro n rc
    obtain ⟨q, hqY, hq⟩ := hYnet n rc
    exact lt_of_le_of_lt ((hclosest_spec n rc).2 q hqY) hq
  have hanchor : ∀ n r c, ∃ r'' : X,
      dist r r'' ≤ τ n ∧ dist r'' (sLim n (chooseClosest n (r, c))) ≤ dist r
        (chooseClosest n (r, c)).1 := by
    intro n r c
    let p := chooseClosest n (r, c)
    have hp_lim : dist p.1 (sLim n p) ≤ τ n := by
      have h1 := ((seqData n).2.2.2 p (hclosest_spec n (r, c)).1).1
      exact h1.trans_eq (max_eq_left (hτ.isAgility.nonneg n))
    exact exists_via_anchor (le_refl (dist r p.1)) hp_lim (hτ.isAgility.nonneg n)
  let s₀ : RobberMoveStrategy X k :=
    { move := fun r c σ ↦
        let := Classical.propDecidable
        if h : ∃ n : ℕ, σ = shift^[n] τ then
          let n := Nat.find h
          if (r, c) ∈ Y n then sLim n (r, c) else (hanchor n r c).choose
        else r
      dist_move_le := fun r c σ hσ ↦ by
        dsimp only
        split_ifs with h hmem
        · have hn := Nat.find_spec h
          have h0 : τ (Nat.find h) = σ 0 := by
            have := congrFun hn 0; simpa [shift_iterate] using this.symm
          have h1 := ((seqData (Nat.find h)).2.2.2 (r, c) hmem).1
          exact h1.trans_eq ((max_eq_left (hτ.isAgility.nonneg _)).trans h0)
        · have hn := Nat.find_spec h
          have h0 : τ (Nat.find h) = σ 0 := by
            have := congrFun hn 0; simpa [shift_iterate] using this.symm
          rw [← h0]
          exact (hanchor (Nat.find h) r c).choose_spec.1
        · simpa only [dist_self] using hσ }
  refine ⟨s₀, Y, subSeq, hYnet, hnested, sFin, sLim, hsFin_opt, ?_, ?_⟩
  · intro n p hp
    exact (seqData n).2.2.2 p hp
  · intro n r c
    have hex : ∃ m : ℕ, shift^[n] τ = shift^[m] τ := ⟨n, rfl⟩
    have hfind : Nat.find hex = n := by
      have hm := congrFun (Nat.find_spec hex) 0
      simp only [shift_iterate, zero_add] at hm
      exact hτ.injective hm.symm
    have hmove_mem : (r, c) ∈ Y n → s₀.move r c (shift^[n] τ) = sLim n (r, c) := by
      intro hmem
      change (let := Classical.propDecidable; if h : ∃ m, shift^[n] τ = shift^[m] τ then
        if (r, c) ∈ Y (Nat.find h) then sLim (Nat.find h) (r, c)
        else (hanchor (Nat.find h) r c).choose else r) = sLim n (r, c)
      rw [dite_eq_left hex, hfind, ite_eq_left hmem]
    refine ⟨hmove_mem, ?_⟩
    by_cases hmem : (r, c) ∈ Y n
    · refine ⟨(r, c), hmem, fun q _ ↦ by simp, by simp only [dist_self]; positivity, ?_⟩
      rw [hmove_mem hmem, dist_self, dist_self]
    · refine ⟨chooseClosest n (r, c), (hclosest_spec n (r, c)).1,
        (hclosest_spec n (r, c)).2, hclosest_net n (r, c), ?_⟩
      change dist (let := Classical.propDecidable; if h : ∃ m, shift^[n] τ = shift^[m] τ then
        if (r, c) ∈ Y (Nat.find h) then sLim (Nat.find h) (r, c)
        else (hanchor (Nat.find h) r c).choose else r) (sLim n (chooseClosest n (r, c))) ≤
        dist r (chooseClosest n (r, c)).1
      rw [dite_eq_left hex, hfind, ite_eq_right hmem]
      exact (hanchor n r c).choose_spec.2

private lemma sum_range_three_mul_half_lt {ε : ℝ} (hε : 0 < ε) (M : ℕ) :
    ∑ j ∈ Finset.range M, 3 * ε / 2 ^ (j + 1) < 3 * ε := by
  have hgeom : ∑ j ∈ Finset.range M, (1 / 2 : ℝ) ^ (j + 1) < 1 := by
    have hpow : ∑ j ∈ Finset.range M, (1 / 2 : ℝ) ^ j = 2 * (1 - (1 / 2 : ℝ) ^ M) := by
      rw [geom_sum_eq (by norm_num)]; ring
    have hmul : ∑ j ∈ Finset.range M, (1 / 2 : ℝ) ^ (j + 1) =
        (1 / 2 : ℝ) * ∑ j ∈ Finset.range M, (1 / 2 : ℝ) ^ j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ']
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ M := by positivity
    rw [hmul, hpow]
    linarith
  calc
    ∑ j ∈ Finset.range M, 3 * ε / 2 ^ (j + 1)
        = (3 * ε) * ∑ j ∈ Finset.range M, (1 / 2 : ℝ) ^ (j + 1) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [one_div, inv_pow, div_eq_mul_inv]
    _ < (3 * ε) * 1 := mul_lt_mul_of_pos_left hgeom (by positivity)
    _ = 3 * ε := mul_one _

omit [CompactSpace X] [Nonempty X] in
/-- Volatile-game link (Lemma 9 + Section 7 line 486): `infVal r₀ c₀ τ - 4 * ε` lies strictly
below `volatileValC M r₀ c₀ τ (fun j ↦ ε / 2 ^ (j + 1))`. -/
theorem infVal_sub_four_mul_lt_volatileValC (M : ℕ) (r₀ : X) (c₀ : Fin k → X) (τ : ℕ → ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    infVal r₀ c₀ τ - 4 * ε < volatileValC M r₀ c₀ τ (fun j ↦ ε / 2 ^ (j + 1)) := by
  have h1 := finiteVal_sub_two_mul_pertSum_le_volatileValC (N := M) r₀ c₀ τ
    (eps := fun j ↦ ε / 2 ^ (j + 1)) (fun i _ ↦ by positivity)
  have h2 : infVal r₀ c₀ τ ≤ finiteVal M r₀ c₀ τ := infVal_le_finiteVal M r₀ c₀ τ
  have hpert : 2 * pertSum (fun j ↦ ε / 2 ^ (j + 1)) M < 4 * ε := by
    rw [pertSum_def]
    have hsum : ∑ j ∈ Finset.range (M + 1), ε / 2 ^ (j + 1) < 2 * ε := by
      have h3 := sum_range_three_mul_half_lt hε (M + 1)
      have heq : ∑ j ∈ Finset.range (M + 1), 3 * ε / 2 ^ (j + 1) =
          3 * ∑ j ∈ Finset.range (M + 1), ε / 2 ^ (j + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      linarith
    linarith
  linarith

omit [CompactSpace X] [Nonempty X] in
/-- **Lemma 10 (valid robber inequality)**: any `ε`-approximate limit robber move strategy `s₀`
guarantees `infVal r₀ c₀ τ - 4 * ε < gameOutcomeFrom r₀ c₀ τ s₀ q` against every cop strategy
`q`. -/
theorem infVal_sub_four_mul_lt_gameOutcomeFrom_of_isApproxLimitRobber {τ : ℕ → ℝ}
    (hτ : IsAgility τ) {ε : ℝ} (hε : 0 < ε) {N : ℕ → ℕ} {s₀ : RobberMoveStrategy X k}
    (hs₀ : IsApproxLimitRobber τ ε N s₀) (r₀ : X) (c₀ : Fin k → X) (q : CopStrategy X k) :
    infVal r₀ c₀ τ - 4 * ε < gameOutcomeFrom r₀ c₀ τ s₀ q := by
  rcases hs₀ with ⟨Y, subSeq, _, hnested, sFin, sLim, hsFin_opt, hsLim, hs₀_spec⟩
  suffices hM : ∀ M : ℕ, infVal r₀ c₀ τ - 3 * ε ≤
      copDist (trajectory r₀ c₀ τ s₀ q M).1 (trajectory r₀ c₀ τ s₀ q M).2 by
    have hle : infVal r₀ c₀ τ - 3 * ε ≤ gameOutcomeFrom r₀ c₀ τ s₀ q :=
      le_gameOutcomeFrom_iff.2 hM
    linarith
  intro M
  cases M with
  | zero =>
    rw [trajectory_zero]
    linarith [infVal_le_copDist r₀ c₀ τ]
  | succ m =>
    let idx : ℕ := subSeq m 0
    let Nstar : ℕ := N idx
    have hm_le_Nstar : m + 1 ≤ Nstar := hnested.2.2 m 0
    have hinv : ∀ n ≤ m + 1,
        finiteVal Nstar r₀ c₀ τ - ∑ j ∈ Finset.range n, 3 * ε / 2 ^ (j + 1) ≤
          finiteVal (Nstar - n) (trajectory r₀ c₀ τ s₀ q n).1
            (trajectory r₀ c₀ τ s₀ q n).2 (shift^[n] τ) := by
      intro n
      induction n with
      | zero =>
        intro _
        simp
      | succ n ih =>
        intro hn_succ
        have hn_le_m : n ≤ m := Nat.lt_succ_iff.mp hn_succ
        have ih' := ih (Nat.le_trans (Nat.le_succ n) hn_succ)
        obtain ⟨i_n, hi_n⟩ := hnested.mem_range_of_le hn_le_m 0
        have hn_lt_Nstar : n < Nstar := by omega
        set p_cur := trajectory r₀ c₀ τ s₀ q n
        set p_next := trajectory r₀ c₀ τ s₀ q (n + 1)
        obtain ⟨ab, habY, _, hab_dist, hr_lim_dist⟩ := (hs₀_spec n p_cur.1 p_cur.2).2
        have hrob_lim : dist (sFin idx n ab.1 ab.2) (sLim n ab) < ε / 2 ^ (n + 2) := by
          dsimp only [idx]
          rw [← hi_n]
          exact (hsLim n ab habY).2.2 i_n
        have hr_next_eq : p_next.1 = s₀.move p_cur.1 p_cur.2 (shift^[n] τ) := rfl
        have hr_opt_dist : dist p_next.1 (sFin idx n ab.1 ab.2) ≤ ε / 2 ^ (n + 1) := by
          have htri := dist_triangle p_next.1 (sLim n ab) (sFin idx n ab.1 ab.2)
          rw [dist_comm (sLim n ab) (sFin idx n ab.1 ab.2)] at htri
          have hr_a : dist p_cur.1 ab.1 < ε / 2 ^ (n + 2) :=
            lt_of_le_of_lt (le_max_left _ _) hab_dist
          have hr1 : dist p_next.1 (sLim n ab) < ε / 2 ^ (n + 2) :=
            lt_of_le_of_lt (by simpa only [hr_next_eq] using hr_lim_dist) hr_a
          have hpow : ε / 2 ^ (n + 2) + ε / 2 ^ (n + 2) = ε / 2 ^ (n + 1) := by
            rw [pow_succ]; ring
          linarith
        have hcb_dist : dist p_cur.2 ab.2 ≤ ε / 2 ^ (n + 2) :=
          le_trans (le_max_right _ _) hab_dist.le
        have hcc_dist : dist p_cur.2 p_next.2 ≤ τ n :=
          trajectory_cops_dist_le r₀ c₀ s₀ q (hτ.nonneg n)
        obtain ⟨c_opt, hc_opt_b, hc_opt_next⟩ :=
          exists_ball_shift_pi hcb_dist hcc_dist (hτ.nonneg n)
        have hopt := hsFin_opt idx n hn_lt_Nstar ab.1 ab.2
        have hrem_eq : Nstar - n - 1 + 1 = Nstar - n := by omega
        have hrem_eq' : Nstar - n - 1 = Nstar - (n + 1) := by omega
        have hstep_opt : finiteVal (Nstar - n) ab.1 ab.2 (shift^[n] τ) ≤
            finiteVal (Nstar - (n + 1)) (sFin idx n ab.1 ab.2) c_opt (shift^[n + 1] τ) := by
          have hle := le_finiteVal_of_isOptFiniteRobberChoice hopt fun i ↦ by
            have h1 := (dist_le_pi_dist ab.2 c_opt i).trans hc_opt_b
            have h0 : 0 ≤ (shift^[n] τ) 0 := by simpa [shift_iterate] using hτ.nonneg n
            rw [max_eq_left h0]
            simpa [shift_iterate] using h1
          rw [hrem_eq, hrem_eq', ← Function.iterate_succ_apply' shift n τ] at hle
          exact hle
        have hdiff_start := (abs_sub_le_iff.mp (abs_finiteVal_sub_le_two_mul_dist_of_le
          (Nstar - n) hab_dist.le (shift^[n] τ))).1
        have hpnext_opt_dist : dist (sFin idx n ab.1 ab.2, c_opt) p_next ≤ ε / 2 ^ (n + 1) := by
          rw [Prod.dist_eq, dist_comm (sFin idx n ab.1 ab.2) p_next.1, dist_comm c_opt p_next.2]
          have hhalf : ε / 2 ^ (n + 2) ≤ ε / 2 ^ (n + 1) :=
            div_le_div_of_nonneg_left hε.le (by positivity)
              (pow_le_pow_right₀ (by norm_num) (by omega))
          exact max_le hr_opt_dist (hc_opt_next.trans hhalf)
        have hdiff_end := (abs_sub_le_iff.mp (abs_finiteVal_sub_le_two_mul_dist_of_le
          (Nstar - (n + 1)) (r := sFin idx n ab.1 ab.2) (r' := p_next.1)
          (c := c_opt) (c' := p_next.2) hpnext_opt_dist (shift^[n + 1] τ))).1
        have hsum_step : ∑ j ∈ Finset.range (n + 1), 3 * ε / 2 ^ (j + 1) =
            (∑ j ∈ Finset.range n, 3 * ε / 2 ^ (j + 1)) +
              (2 * (ε / 2 ^ (n + 2)) + 2 * (ε / 2 ^ (n + 1))) := by
          rw [Finset.sum_range_succ, pow_succ (2 : ℝ) (n + 1)]
          ring
        linarith
    have hfinal := hinv (m + 1) (le_refl _)
    have hinf_le : infVal r₀ c₀ τ ≤ finiteVal Nstar r₀ c₀ τ := infVal_le_finiteVal Nstar r₀ c₀ τ
    have hfin_le : finiteVal (Nstar - (m + 1)) (trajectory r₀ c₀ τ s₀ q (m + 1)).1
        (trajectory r₀ c₀ τ s₀ q (m + 1)).2 (shift^[m + 1] τ) ≤
        copDist (trajectory r₀ c₀ τ s₀ q (m + 1)).1 (trajectory r₀ c₀ τ s₀ q (m + 1)).2 :=
      finiteVal_le_copDist _ _ _ _
    have hsum_lt := sum_range_three_mul_half_lt hε (m + 1)
    linarith

/-- Uniform approximate robber move strategy for a strictly decreasing agility `τ`: for every
`0 < ε`, there exists `s₀` guaranteeing `infVal r₀ c₀ τ - 4 * ε < gameOutcomeFrom r₀ c₀ τ s₀ q`
for all `(r₀, c₀)` and all `q`. -/
theorem exists_robberMoveStrategy_infVal_sub_lt {τ : ℕ → ℝ} (hτ : IsDecreasingAgility τ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ s₀ : RobberMoveStrategy X k, ∀ (r₀ : X) (c₀ : Fin k → X) (q : CopStrategy X k),
      infVal r₀ c₀ τ - 4 * ε < gameOutcomeFrom r₀ c₀ τ s₀ q := by
  obtain ⟨s₀, hs₀⟩ := exists_approxLimit_robberMoveStrategy (X := X) (k := k) hτ hε
    (N := fun i ↦ i + 1) (Filter.tendsto_add_atTop_nat 1)
  exact ⟨s₀, fun r₀ c₀ q ↦
    infVal_sub_four_mul_lt_gameOutcomeFrom_of_isApproxLimitRobber hτ.isAgility hε hs₀ r₀ c₀ q⟩

/-- For every strictly decreasing agility `τ` and initial position `(r₀, c₀)`,
`infVal r₀ c₀ τ ≤ valCFrom r₀ c₀ τ`. -/
theorem infVal_le_valCFrom {τ : ℕ → ℝ} (hτ : IsDecreasingAgility τ)
    (r₀ : X) (c₀ : Fin k → X) : infVal r₀ c₀ τ ≤ valCFrom r₀ c₀ τ := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨s₀, hs₀⟩ := exists_robberMoveStrategy_infVal_sub_lt (X := X) (k := k) hτ
    (show 0 < ε / 4 by positivity)
  have hle : infVal r₀ c₀ τ - ε ≤ valCFrom r₀ c₀ τ :=
    le_valCFrom_of_strategy s₀ fun q ↦ by
      have hq := hs₀ r₀ c₀ q
      linarith
  linarith

/-- For every strictly decreasing agility `τ`,
`\sup_{r, c} \Val(r, c, τ) ≤ \underline{\mathrm{Val}}_C(τ)`. -/
theorem iSup_infVal_le_valCAt {τ : ℕ → ℝ} (hτ : IsDecreasingAgility τ) :
    (⨆ p : X × (Fin k → X), infVal p.1 p.2 τ) ≤ valCAt X k τ := by
  refine ciSup_le fun p ↦ ?_
  rw [valCAt_eq_iSup_valCFrom]
  have hbdd : BddAbove (Set.range fun q : X × (Fin k → X) ↦ valCFrom q.1 q.2 τ) :=
    ⟨Metric.diam (Set.univ : Set X), Set.forall_mem_range.2 fun q ↦ valCFrom_le_diam q.1 q.2 τ⟩
  exact (infVal_le_valCFrom hτ p.1 p.2).trans (le_ciSup hbdd p)

end LimitExistenceAndLowerBound

end FiniteOptAndLimits

/-! ### 2. Decreasing-Agility Upper Bound and Repaired Corollary 11 -/

section DecreasingMinimax

variable {X : Type*} [PseudoMetricSpace X] [CompactSpace X] [Nonempty X]
  [TauCeti.IsGeodesicSpace X] {k : ℕ} [NeZero k]

omit [Nonempty X] [TauCeti.IsGeodesicSpace X] in
private lemma bddAbove_range_infVal (τ : ℕ → ℝ) :
    BddAbove (Set.range fun p : X × (Fin k → X) ↦ infVal p.1 p.2 τ) :=
  ⟨Metric.diam (Set.univ : Set X),
    Set.forall_mem_range.2 fun p ↦ (infVal_le_copDist p.1 p.2 τ).trans (copDist_le_diam p.1 p.2)⟩

omit [Nonempty X] in
/-- Uniform finite-horizon optimal cop strategy for a strictly decreasing agility `τ`: given
`0 < ε`, there exists `q₀ : CopStrategy X k` guaranteeing
`gameOutcome τ s q₀ < (⨆ p, infVal p.1 p.2 τ) + ε` against every robber strategy `s`. -/
theorem exists_copStrategy_lt_iSup_infVal_add_of_decreasing {τ : ℕ → ℝ}
    (hτ : IsDecreasingAgility τ) {ε : ℝ} (hε : 0 < ε) :
    ∃ q₀ : CopStrategy X k, ∀ s : RobberStrategy X k,
      gameOutcome τ s q₀ < (⨆ p : X × (Fin k → X), infVal p.1 p.2 τ) + ε := by
  classical
  obtain ⟨N₀, hN₀⟩ := exists_forall_isEpsApprox (X := X) (k := k) hε τ
  let q₀ : CopStrategy X k :=
    { move := fun r' c σ ↦
        if h : ∃ n < N₀, σ = shift^[n] τ then
          optCopStep (N₀ - 1 - Nat.find h) r' c (shift^[Nat.find h] τ)
        else c
      dist_move_le := fun r' c σ hσ i ↦ by
        split_ifs with h
        · have h0 : 0 ≤ (shift^[Nat.find h] τ) 0 := by
            rw [← (Nat.find_spec h).2]; exact hσ
          have hle := dist_optCopStep_apply_le (N := N₀ - 1 - Nat.find h) r' c h0 i
          exact hle.trans_eq (by rw [← (Nat.find_spec h).2])
        · simpa only [dist_self] using hσ }
  refine ⟨q₀, fun s ↦ ?_⟩
  have htraj : ∀ n ≤ N₀,
      finiteVal (N₀ - n) (trajectory s.initR s.initC τ s.moveStrat q₀ n).1
        (trajectory s.initR s.initC τ s.moveStrat q₀ n).2 (shift^[n] τ) ≤
        finiteVal N₀ s.initR s.initC τ := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn_le
      have hn : n < N₀ := Nat.lt_of_succ_le hn_le
      have ih' := ih hn.le
      set p := trajectory s.initR s.initC τ s.moveStrat q₀ n
      have hrob : dist p.1 (s.moveStrat.move p.1 p.2 (shift^[n] τ)) ≤ (shift^[n] τ) 0 :=
        s.moveStrat.dist_move_le p.1 p.2 (shift^[n] τ)
          (by simpa [shift_iterate] using hτ.isAgility.nonneg n)
      have hex : ∃ m < N₀, shift^[n] τ = shift^[m] τ := ⟨n, hn, rfl⟩
      have hfind : Nat.find hex = n := by
        have hm := congrFun (Nat.find_spec hex).2 0
        simp only [shift_iterate, zero_add] at hm
        exact hτ.injective hm.symm
      have hcop_eq : (trajectory s.initR s.initC τ s.moveStrat q₀ (n + 1)).2 =
          optCopStep (N₀ - 1 - n) (s.moveStrat.move p.1 p.2 (shift^[n] τ)) p.2 (shift^[n] τ) := by
        rw [trajectory_succ]
        change (if h : ∃ m < N₀, shift^[n] τ = shift^[m] τ then
            optCopStep (N₀ - 1 - Nat.find h) _ p.2 (shift^[Nat.find h] τ) else p.2) = _
        rw [dite_eq_left hex, hfind]
      have hstep := finiteVal_optCopStep_le_succ (N := N₀ - 1 - n) (r := p.1)
        (r' := s.moveStrat.move p.1 p.2 (shift^[n] τ)) (c := p.2) (τ := shift^[n] τ)
        (by simpa [shift_iterate] using hτ.isAgility.nonneg n) hrob
      have hrem1 : N₀ - 1 - n = N₀ - (n + 1) := by omega
      have hrem2 : N₀ - (n + 1) + 1 = N₀ - n := by omega
      have hrob_eq : (trajectory s.initR s.initC τ s.moveStrat q₀ (n + 1)).1 =
          s.moveStrat.move p.1 p.2 (shift^[n] τ) := rfl
      rw [hrob_eq, hcop_eq, hrem1]
      rw [hrem1, hrem2, ← Function.iterate_succ_apply' shift n τ] at hstep
      exact hstep.trans ih'
  have hN_le := htraj N₀ (le_refl N₀)
  rw [Nat.sub_self, finiteVal_zero] at hN_le
  have happrox := hN₀ N₀ (le_refl N₀) s.initR s.initC
  have hsup : infVal s.initR s.initC τ ≤ ⨆ p : X × (Fin k → X), infVal p.1 p.2 τ :=
    le_ciSup (bddAbove_range_infVal τ) (s.initR, s.initC)
  have hout := gameOutcomeFrom_le_step s.initR s.initC τ s.moveStrat q₀ N₀
  change gameOutcome τ s q₀ ≤ _ at hout
  linarith

/-- Upper minimax bound for any strictly decreasing agility `τ`:
`\overline{\mathrm{Val}}_R(τ) ≤ \sup_{r, c} \Val(r, c, τ)`. -/
theorem valRAt_le_iSup_infVal_of_decreasing {τ : ℕ → ℝ} (hτ : IsDecreasingAgility τ) :
    valRAt X k τ ≤ ⨆ p : X × (Fin k → X), infVal p.1 p.2 τ := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨q₀, hq₀⟩ := exists_copStrategy_lt_iSup_infVal_add_of_decreasing (X := X) (k := k) hτ hε
  exact valRAt_le_of_strategy q₀ fun s ↦ (hq₀ s).le

/-- For every strictly decreasing agility `τ`, `valCAt X k τ = ⨆ p, infVal p.1 p.2 τ`. -/
theorem valCAt_eq_iSup_infVal_of_decreasing {τ : ℕ → ℝ} (hτ : IsDecreasingAgility τ) :
    valCAt X k τ = ⨆ p : X × (Fin k → X), infVal p.1 p.2 τ :=
  le_antisymm ((valCAt_le_valRAt τ).trans (valRAt_le_iSup_infVal_of_decreasing hτ))
    (iSup_infVal_le_valCAt hτ)

/-- For every strictly decreasing agility `τ`, `valRAt X k τ = ⨆ p, infVal p.1 p.2 τ`. -/
theorem valRAt_eq_iSup_infVal_of_decreasing {τ : ℕ → ℝ} (hτ : IsDecreasingAgility τ) :
    valRAt X k τ = ⨆ p : X × (Fin k → X), infVal p.1 p.2 τ :=
  le_antisymm (valRAt_le_iSup_infVal_of_decreasing hτ)
    ((iSup_infVal_le_valCAt hτ).trans (valCAt_le_valRAt τ))

/-- **Fixed decreasing agility min-max theorem**: for every strictly decreasing agility `τ`,
`\underline{\mathrm{Val}}_C(τ) = \overline{\mathrm{Val}}_R(τ)`. -/
theorem valCAt_eq_valRAt_of_decreasing {τ : ℕ → ℝ} (hτ : IsDecreasingAgility τ) :
    valCAt X k τ = valRAt X k τ :=
  le_antisymm (valCAt_le_valRAt τ)
    ((valRAt_le_iSup_infVal_of_decreasing hτ).trans (iSup_infVal_le_valCAt hτ))

/-- **Repaired Corollary 11**: for every strictly decreasing agility `τ` and every `ε > 0`, there
exist a robber strategy `s₀` (whose move strategy is an `(ε / 8)`-approximate limit) and a
finite-horizon cop strategy `q₀` forming a uniform `ε`-approximate saddle pair. -/
theorem exists_eps_optimal_pair_of_decreasing {τ : ℕ → ℝ} (hτ : IsDecreasingAgility τ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (s₀ : RobberStrategy X k) (q₀ : CopStrategy X k),
      (∀ q : CopStrategy X k, valCAt X k τ - ε < gameOutcome τ s₀ q) ∧
      (∀ s : RobberStrategy X k, gameOutcome τ s q₀ < valRAt X k τ + ε) ∧
      (valRAt X k τ - ε ≤ gameOutcome τ s₀ q₀ ∧
        gameOutcome τ s₀ q₀ ≤ valCAt X k τ + ε) := by
  have hlt_sup : valCAt X k τ - ε / 2 < ⨆ p : X × (Fin k → X), infVal p.1 p.2 τ := by
    rw [← valCAt_eq_iSup_infVal_of_decreasing hτ]; linarith
  obtain ⟨p₀, hp₀⟩ := exists_lt_of_lt_ciSup hlt_sup
  obtain ⟨sMove, hsMove⟩ := exists_robberMoveStrategy_infVal_sub_lt (X := X) (k := k) hτ
    (show 0 < ε / 8 by positivity)
  let s₀ : RobberStrategy X k := ⟨p₀.1, p₀.2, sMove⟩
  obtain ⟨q₀, hq₀⟩ := exists_copStrategy_lt_iSup_infVal_add_of_decreasing (X := X) (k := k) hτ hε
  have hs_bound : ∀ q : CopStrategy X k, valCAt X k τ - ε < gameOutcome τ s₀ q := fun q ↦ by
    have hq := hsMove p₀.1 p₀.2 q
    change infVal p₀.1 p₀.2 τ - 4 * (ε / 8) < gameOutcome τ s₀ q at hq
    linarith
  have hq_bound : ∀ s : RobberStrategy X k, gameOutcome τ s q₀ < valRAt X k τ + ε := fun s ↦ by
    have hs := hq₀ s
    rwa [← valRAt_eq_iSup_infVal_of_decreasing hτ] at hs
  have hcr := valCAt_eq_valRAt_of_decreasing (X := X) (k := k) hτ
  exact ⟨s₀, q₀, hs_bound, hq_bound,
    ⟨by linarith [hs_bound q₀], by linarith [hq_bound s₀]⟩⟩

end DecreasingMinimax

/-! ### 3. Compiled-Source Erratum Counterexample on `unitInterval` -/

section ErratumCounterexample

/-- Strictly decreasing diverging agility `τ n = 1 + 1 / (n + 1)` on `unitInterval`, exceeding the
diameter `1` at every step. -/
noncomputable def unitIntervalErratumAgility (n : ℕ) : ℝ :=
  1 + 1 / ((n : ℝ) + 1)

lemma unitIntervalErratumAgility_def (n : ℕ) :
    unitIntervalErratumAgility n = 1 + 1 / ((n : ℝ) + 1) := by
  rfl

lemma one_lt_unitIntervalErratumAgility (n : ℕ) : 1 < unitIntervalErratumAgility n := by
  rw [unitIntervalErratumAgility_def]
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  linarith

lemma isDecreasingAgility_unitIntervalErratumAgility :
    IsDecreasingAgility unitIntervalErratumAgility := by
  refine ⟨⟨fun n ↦ lt_trans zero_lt_one (one_lt_unitIntervalErratumAgility n), ?_⟩, ?_⟩
  · intro hsum
    have htend : Filter.Tendsto unitIntervalErratumAgility Filter.atTop (nhds 0) :=
      hsum.tendsto_atTop_zero
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend (1 / 2) (by norm_num)
    have h1 := one_lt_unitIntervalErratumAgility N
    have h2 := hN N (le_refl N)
    rw [Real.dist_eq, sub_zero, abs_of_pos (lt_trans zero_lt_one h1)] at h2
    linarith
  · refine strictAnti_nat_of_succ_lt fun n ↦ ?_
    simp only [unitIntervalErratumAgility_def, Nat.cast_add, Nat.cast_one]
    have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h2 : (n : ℝ) + 1 < (n : ℝ) + 1 + 1 := by linarith
    have hdiv : 1 / ((n : ℝ) + 1 + 1) < 1 / ((n : ℝ) + 1) :=
      div_lt_div_of_pos_left one_pos h1 h2
    linarith

private lemma dist_unitInterval_le_one (x y : unitInterval) : dist x y ≤ 1 := by
  rw [Subtype.dist_eq, Real.dist_eq, abs_le]
  constructor <;> linarith [unitInterval.nonneg x, unitInterval.le_one x,
    unitInterval.nonneg y, unitInterval.le_one y]

private lemma dist_pi_unitInterval_le_one {k : ℕ} (c₁ c₂ : Fin k → unitInterval) :
    dist c₁ c₂ ≤ 1 :=
  (dist_pi_le_iff zero_le_one).2 fun i ↦ dist_unitInterval_le_one (c₁ i) (c₂ i)

private lemma finiteVal_unitIntervalErratum_eq_zero {m : ℕ} (hm : 1 ≤ m)
    (r : unitInterval) (c : Fin 1 → unitInterval) (n : ℕ) :
    finiteVal m r c (shift^[n] unitIntervalErratumAgility) = 0 := by
  have : TauCeti.IsGeodesicSpace unitInterval := instIsGeodesicSpaceUnitInterval
  have h1 : finiteVal 1 r c (shift^[n] unitIntervalErratumAgility) = 0 := by
    refine le_antisymm ?_ (finiteVal_nonneg 1 r c _)
    have hpos0 : 0 ≤ (shift^[n] unitIntervalErratumAgility) 0 := by
      simpa [shift_iterate] using (lt_trans zero_lt_one (one_lt_unitIntervalErratumAgility n)).le
    rw [finiteVal_succ_of_nonneg hpos0]
    refine csSup_le (nonempty_image_closedBall r hpos0 _) ?_
    rintro _ ⟨r', _, rfl⟩
    have hbb :
        BddBelow ((fun c' ↦ finiteVal 0 r' c' (shift (shift^[n] unitIntervalErratumAgility))) ''
          Metric.closedBall c ((shift^[n] unitIntervalErratumAgility) 0)) :=
      ⟨0, by rintro _ ⟨c', _, rfl⟩; exact finiteVal_nonneg 0 r' c' _⟩
    let c' : Fin 1 → unitInterval := fun _ ↦ r'
    have hc'_mem : c' ∈ Metric.closedBall c ((shift^[n] unitIntervalErratumAgility) 0) := by
      rw [Metric.mem_closedBall, dist_comm]
      have h1lt := (one_lt_unitIntervalErratumAgility n).le
      have hc_le : dist c c' ≤ 1 := dist_pi_unitInterval_le_one c c'
      simpa [shift_iterate] using hc_le.trans h1lt
    refine (csInf_le hbb ⟨c', hc'_mem, rfl⟩).trans ?_
    simp only [finiteVal_zero]
    exact (copDist_le r' c' 0).trans (by simp [c'])
  refine le_antisymm ?_ (finiteVal_nonneg m r c _)
  exact (finiteVal_le_of_le hm r c _).trans h1.le

private lemma isOptFiniteRobberChoice_unitIntervalErratum (m n : ℕ)
    (r r' : unitInterval) (c : Fin 1 → unitInterval) :
    IsOptFiniteRobberChoice m r c (shift^[n] unitIntervalErratumAgility) r' := by
  have hτ0 : (shift^[n] unitIntervalErratumAgility) 0 = unitIntervalErratumAgility n := by
    simp [shift_iterate]
  have hpos0 : 0 ≤ (shift^[n] unitIntervalErratumAgility) 0 := by
    rw [hτ0]; exact (lt_trans zero_lt_one (one_lt_unitIntervalErratumAgility n)).le
  have hdist : dist r r' ≤ max ((shift^[n] unitIntervalErratumAgility) 0) 0 := by
    rw [max_eq_left hpos0, hτ0]
    exact (dist_unitInterval_le_one r r').trans (one_lt_unitIntervalErratumAgility n).le
  refine ⟨hdist, ?_⟩
  rw [finiteVal_unitIntervalErratum_eq_zero (Nat.succ_pos m) r c n]
  have hbb : BddBelow ((fun c' ↦ finiteVal m r' c' (shift (shift^[n] unitIntervalErratumAgility)))
      '' Metric.closedBall c (max ((shift^[n] unitIntervalErratumAgility) 0) 0)) :=
    ⟨0, by rintro _ ⟨c', _, rfl⟩; exact finiteVal_nonneg m r' c' _⟩
  refine le_antisymm ?_ (le_csInf (nonempty_image_closedBall c (le_max_right _ _) _)
    (by rintro _ ⟨c', _, rfl⟩; exact finiteVal_nonneg m r' c' _))
  let c' : Fin 1 → unitInterval := fun _ ↦ r'
  have hc'_mem : c' ∈ Metric.closedBall c (max ((shift^[n] unitIntervalErratumAgility) 0) 0) := by
    rw [Metric.mem_closedBall, dist_comm, max_eq_left hpos0, hτ0]
    exact (dist_pi_unitInterval_le_one c c').trans (one_lt_unitIntervalErratumAgility n).le
  refine (csInf_le hbb ⟨c', hc'_mem, rfl⟩).trans ?_
  cases m with
  | zero =>
    simp only [finiteVal_zero]
    exact (copDist_le r' c' 0).trans (by simp [c'])
  | succ m =>
    dsimp only
    rw [← Function.iterate_succ_apply' shift n]
    exact (finiteVal_unitIntervalErratum_eq_zero (Nat.succ_pos m) r' c' (n + 1)).le

private lemma isOptFiniteCopChoice_unitIntervalErratum_last (N_i n : ℕ) (hn : n < N_i)
    (r' : unitInterval) (c : Fin 1 → unitInterval) :
    IsOptFiniteCopChoice (N_i - n - 1) r' c (shift^[n] unitIntervalErratumAgility)
      (if n + 1 < N_i then c else fun _ ↦ r') := by
  have hτ0 : (shift^[n] unitIntervalErratumAgility) 0 = unitIntervalErratumAgility n := by
    simp [shift_iterate]
  have hpos0 : 0 ≤ (shift^[n] unitIntervalErratumAgility) 0 := by
    rw [hτ0]; exact (lt_trans zero_lt_one (one_lt_unitIntervalErratumAgility n)).le
  split_ifs with hlt
  · have hm : 1 ≤ N_i - n - 1 := by omega
    refine ⟨by simp, ?_⟩
    rw [← Function.iterate_succ_apply' shift n,
      finiteVal_unitIntervalErratum_eq_zero hm r' c (n + 1)]
    refine eq_comm.mp (le_antisymm ?_ (le_csInf (nonempty_image_closedBall c (le_max_right _ _) _)
      (by rintro _ ⟨c'', _, rfl⟩; exact finiteVal_nonneg _ r' c'' _)))
    exact csInf_le ⟨0, by rintro _ ⟨c'', _, rfl⟩; exact finiteVal_nonneg _ r' c'' _⟩
      ⟨c, Metric.mem_closedBall_self (le_max_right _ _), by
        dsimp only
        exact finiteVal_unitIntervalErratum_eq_zero hm r' c (n + 1)⟩
  · have hm0 : N_i - n - 1 = 0 := by omega
    let c' : Fin 1 → unitInterval := fun _ ↦ r'
    have hdist : dist c c' ≤ max ((shift^[n] unitIntervalErratumAgility) 0) 0 := by
      rw [max_eq_left hpos0, hτ0]
      exact (dist_pi_unitInterval_le_one c c').trans (one_lt_unitIntervalErratumAgility n).le
    refine ⟨hdist, ?_⟩
    rw [hm0, finiteVal_zero]
    have h0 : copDist r' c' = 0 :=
      le_antisymm ((copDist_le r' c' 0).trans (by simp [c'])) (copDist_nonneg r' c')
    rw [h0]
    refine eq_comm.mp (le_antisymm ?_ (le_csInf (nonempty_image_closedBall c (le_max_right _ _) _)
      (by rintro _ ⟨c'', _, rfl⟩; exact finiteVal_nonneg 0 r' c'' _)))
    exact csInf_le ⟨0, by rintro _ ⟨c'', _, rfl⟩; exact finiteVal_nonneg 0 r' c'' _⟩
      ⟨c', by rw [Metric.mem_closedBall, dist_comm]; exact hdist, by simp [h0]⟩

/-- Value of the game on `unitInterval` with `1` cop vanishes for every standard agility `σ`. -/
theorem valRAt_unitInterval_eq_zero {σ : ℕ → ℝ} (hσ : IsAgility σ) :
    valRAt unitInterval 1 σ = 0 ∧ valCAt unitInterval 1 σ = 0 := by
  obtain ⟨q, hq⟩ := copsAlwaysCatch_unitInterval_one σ hσ
  have hR : valRAt unitInterval 1 σ = 0 := le_antisymm
    (valRAt_le_of_strategy q fun s ↦ (gameOutcome_eq_zero_of_copsCatch (hq s)).le)
    (valRAt_nonneg σ)
  have hC : valCAt unitInterval 1 σ = 0 :=
    le_antisymm ((valCAt_le_valRAt σ).trans hR.le) (valCAt_nonneg σ)
  exact ⟨hR, hC⟩

/-- **Compiled-source erratum counterexample for Lemma 10 and Corollary 11** (`unitInterval`,
`k = 1`, `τ n = 1 + 1 / (n + 1)`, `r₀ = 0`, `c₀ = fun _ ↦ 1`, `N_i = i + 1`, `ε = 1 / 8`):
there exist valid `ε`-approximate limit strategy pairs `(s₀_stay, q₀_stay)` and
`(s₀_jump, q₀_stay)` satisfying `IsApproxLimitStrategies` such that:
1. `(s₀_stay, q₀_stay)` attains `gameOutcomeFrom = 1` whereas `valCAt = valRAt = 0` and
   one-step capture `q_catch` attains `gameOutcomeFrom = 0`, refuting both the second
   inequality of Lemma `\label{lem:approximate limits approximate the value}` (`1 < 0 + 4 * ε`)
   and Corollary 11 (`1 ≤ valCAt + ε`);
2. `(s₀_jump, q₀_stay)` attains `gameOutcomeFrom = 0` whereas `s₀_stay` against `q₀_stay`
   attains `1`, refuting the first inequality of Lemma 10 (`1 - 4 * ε < 0`). -/
theorem lemma10_corollary11_erratum_unitInterval :
    let τ : ℕ → ℝ := unitIntervalErratumAgility
    let r₀ : unitInterval := 0
    let c₀ : Fin 1 → unitInterval := fun _ ↦ 1
    let N : ℕ → ℕ := fun i ↦ i + 1
    let ε : ℝ := 1 / 8
    IsDecreasingAgility τ ∧
    Filter.Tendsto N Filter.atTop Filter.atTop ∧
    valCAt unitInterval 1 τ = 0 ∧
    valRAt unitInterval 1 τ = 0 ∧
    ∃ (s₀_stay s₀_jump : RobberMoveStrategy unitInterval 1)
      (q₀_stay q_catch : CopStrategy unitInterval 1),
      IsApproxLimitStrategies τ ε N s₀_stay q₀_stay ∧
      IsApproxLimitStrategies τ ε N s₀_jump q₀_stay ∧
      gameOutcomeFrom r₀ c₀ τ s₀_stay q₀_stay = 1 ∧
      gameOutcome τ ⟨r₀, c₀, s₀_stay⟩ q₀_stay = 1 ∧
      gameOutcomeFrom r₀ c₀ τ s₀_stay q_catch = 0 ∧
      gameOutcomeFrom r₀ c₀ τ s₀_jump q₀_stay = 0 ∧
      ¬ (gameOutcomeFrom r₀ c₀ τ s₀_stay q₀_stay <
          gameOutcomeFrom r₀ c₀ τ s₀_stay q_catch + 4 * ε) ∧
      ¬ (gameOutcome τ ⟨r₀, c₀, s₀_stay⟩ q₀_stay ≤ valCAt unitInterval 1 τ + ε) ∧
      ¬ (gameOutcomeFrom r₀ c₀ τ s₀_stay q₀_stay - 4 * ε <
          gameOutcomeFrom r₀ c₀ τ s₀_jump q₀_stay) := by
  classical
  dsimp only
  set τ : ℕ → ℝ := unitIntervalErratumAgility
  set r₀ : unitInterval := 0
  set c₀ : Fin 1 → unitInterval := fun _ ↦ 1
  set N : ℕ → ℕ := fun i ↦ i + 1
  set ε : ℝ := 1 / 8
  have hτ : IsDecreasingAgility τ := isDecreasingAgility_unitIntervalErratumAgility
  have hN : Filter.Tendsto N Filter.atTop Filter.atTop := Filter.tendsto_add_atTop_nat 1
  obtain ⟨hR0, hC0⟩ := valRAt_unitInterval_eq_zero hτ.isAgility
  have hnet_ex : ∀ n : ℕ, ∃ Y₀ : Finset (unitInterval × (Fin 1 → unitInterval)),
      Y₀.Nonempty ∧ IsEpsNet Y₀ (ε / 2 ^ (n + 2)) :=
    fun n ↦ exists_isEpsNet (by positivity)
  choose Y₀ _ hY₀net using hnet_ex
  let Y : ℕ → Finset (unitInterval × (Fin 1 → unitInterval)) :=
    fun n ↦ insert (r₀, c₀) (Y₀ n)
  have hYnet : ∀ n, IsEpsNet (Y n) (ε / 2 ^ (n + 2)) := fun n p ↦ by
    obtain ⟨q, hq, hpq⟩ := hY₀net n p
    exact ⟨q, Finset.mem_insert_of_mem hq, hpq⟩
  have hYne : ∀ n, (Y n).Nonempty := fun n ↦ ⟨(r₀, c₀), Finset.mem_insert_self _ _⟩
  let subSeq : ℕ → ℕ → ℕ := fun n i ↦ i + (n + 2)
  have hnested : IsNestedSubseq N subSeq := by
    refine ⟨fun a b hab ↦ by dsimp [subSeq]; omega, fun n ↦ ⟨Nat.succ, fun _ _ h ↦ by omega,
      ?_⟩, fun n i ↦ by dsimp [subSeq, N]; omega⟩
    funext i; dsimp [subSeq]; omega
  let chooseClosest : ℕ → unitInterval × (Fin 1 → unitInterval) →
      unitInterval × (Fin 1 → unitInterval) := fun n rc ↦
    (Finset.exists_min_image (Y n) (fun q ↦ dist rc q) (hYne n)).choose
  have hclosest_spec : ∀ n rc, chooseClosest n rc ∈ Y n ∧
      ∀ q ∈ Y n, dist rc (chooseClosest n rc) ≤ dist rc q := fun n rc ↦
    (Finset.exists_min_image (Y n) (fun q ↦ dist rc q) (hYne n)).choose_spec
  have hclosest_net : ∀ n rc, dist rc (chooseClosest n rc) < ε / 2 ^ (n + 2) := fun n rc ↦ by
    obtain ⟨q, hqY, hq⟩ := hYnet n rc
    exact lt_of_le_of_lt ((hclosest_spec n rc).2 q hqY) hq
  let s₀_stay : RobberMoveStrategy unitInterval 1 := RobberMoveStrategy.stay unitInterval 1
  let q₀_stay : CopStrategy unitInterval 1 := CopStrategy.stay unitInterval 1
  let s₀_jump : RobberMoveStrategy unitInterval 1 :=
    { move := fun r _ σ ↦
        let := Classical.propDecidable
        if σ = τ then (1 : unitInterval) else r
      dist_move_le := fun r _ σ hσ ↦ by
        dsimp only
        split_ifs with h
        · rw [h]
          exact (dist_unitInterval_le_one r 1).trans (one_lt_unitIntervalErratumAgility 0).le
        · simpa only [dist_self] using hσ }
  let q_catch : CopStrategy unitInterval 1 :=
    { move := fun r' c σ ↦
        let := Classical.propDecidable
        if 1 ≤ σ 0 then fun _ ↦ r' else c
      dist_move_le := fun r' c _ hσ i ↦ by
        dsimp only
        split_ifs with h
        · exact (dist_unitInterval_le_one (c i) r').trans h
        · simpa only [dist_self] using hσ }
  let qFin : ℕ → ℕ → unitInterval → (Fin 1 → unitInterval) → (Fin 1 → unitInterval) :=
    fun i n r' c ↦ if n + 1 < N i then c else fun _ ↦ r'
  have hqFin_opt : ∀ i n, n < N i → ∀ r' c,
      IsOptFiniteCopChoice (N i - n - 1) r' c (shift^[n] τ) (qFin i n r' c) :=
    fun i n hn r' c ↦ isOptFiniteCopChoice_unitIntervalErratum_last (N i) n hn r' c
  have hq_lim : IsApproxLimitCopWith τ ε N Y subSeq q₀_stay := by
    refine ⟨hYnet, hnested, qFin, fun _ p ↦ p.2, hqFin_opt, fun n p _ ↦ ?_, fun n r' c ↦ ?_⟩
    · have hconst : (fun i ↦ qFin (subSeq n i) n p.1 p.2) = fun _ ↦ p.2 := by
        funext i; dsimp [qFin, subSeq, N]; exact ite_eq_left (by omega)
      refine ⟨by simp, by rw [hconst]; exact tendsto_const_nhds, fun i ↦ ?_⟩
      rw [congrFun hconst i, dist_self]; positivity
    · exact ⟨fun _ ↦ rfl, chooseClosest n (r', c), (hclosest_spec n (r', c)).1,
        (hclosest_spec n (r', c)).2, hclosest_net n (r', c), le_rfl⟩
  have hs_stay_lim : IsApproxLimitRobberWith τ ε N Y subSeq s₀_stay := by
    refine ⟨hYnet, hnested, fun _ _ r _ ↦ r, fun _ p ↦ p.1,
      fun i n _ r c ↦ isOptFiniteRobberChoice_unitIntervalErratum (N i - n - 1) n r r c,
      fun n p _ ↦ ⟨by simp, tendsto_const_nhds, fun _ ↦ by
        rw [dist_self]; positivity⟩,
      fun n r c ↦ ⟨fun _ ↦ rfl, chooseClosest n (r, c), (hclosest_spec n (r, c)).1,
        (hclosest_spec n (r, c)).2, hclosest_net n (r, c), le_rfl⟩⟩
  have hs_jump_lim : IsApproxLimitRobberWith τ ε N Y subSeq s₀_jump := by
    refine ⟨hYnet, hnested, fun _ n r _ ↦ if n = 0 then (1 : unitInterval) else r,
      fun n p ↦ if n = 0 then (1 : unitInterval) else p.1,
      fun i n _ r c ↦ isOptFiniteRobberChoice_unitIntervalErratum (N i - n - 1) n r _ c,
      fun n p _ ↦ ?_, fun n r c ↦ ?_⟩
    · by_cases hn0 : n = 0
      · subst hn0
        refine ⟨(dist_unitInterval_le_one p.1 1).trans
          ((one_lt_unitIntervalErratumAgility 0).le.trans (le_max_left _ _)),
          by simp, fun _ ↦ by simp only [↓reduceIte, dist_self]; positivity⟩
      · simp only [hn0, ↓reduceIte, dist_self]
        exact ⟨le_max_right _ _, tendsto_const_nhds, fun _ ↦ by positivity⟩
    · by_cases hn0 : n = 0
      · subst hn0
        have hm0 : s₀_jump.move r c (shift^[0] τ) = 1 := by
          change (let := Classical.propDecidable
            if shift^[0] τ = τ then (1 : unitInterval) else r) = 1
          simp
        have hm0' : s₀_jump.move r c τ = 1 := hm0
        refine ⟨fun _ ↦ by simp [hm0'], chooseClosest 0 (r, c), (hclosest_spec 0 (r, c)).1,
          (hclosest_spec 0 (r, c)).2, hclosest_net 0 (r, c), by simp [hm0']⟩
      · have hm_ne : shift^[n] τ ≠ τ := by
          intro hEq
          have h0 := congrFun hEq 0
          simp only [shift_iterate, zero_add] at h0
          exact (Nat.pos_of_ne_zero hn0).ne' (hτ.injective h0)
        have hm_n : s₀_jump.move r c (shift^[n] τ) = r := by
          change (let := Classical.propDecidable; if shift^[n] τ = τ then (1 : unitInterval)
            else r) = r
          exact ite_eq_right hm_ne
        refine ⟨fun _ ↦ by simp [hm_n, hn0], chooseClosest n (r, c),
          (hclosest_spec n (r, c)).1, (hclosest_spec n (r, c)).2,
          hclosest_net n (r, c), by simp [hm_n, hn0]⟩
  have hstay_traj : ∀ n : ℕ, trajectory r₀ c₀ τ s₀_stay q₀_stay n = (r₀, c₀) := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => rw [trajectory_succ, ih]; rfl
  have hout_stay : gameOutcomeFrom r₀ c₀ τ s₀_stay q₀_stay = 1 := by
    have hcop01 : copDist r₀ c₀ = 1 := by
      have hle : copDist r₀ c₀ ≤ 1 :=
        (copDist_le r₀ c₀ 0).trans (by simp [r₀, c₀, Subtype.dist_eq])
      have hge : 1 ≤ copDist r₀ c₀ := le_copDist_iff.2 fun i ↦ by
        rw [Fin.eq_zero i]; simp [r₀, c₀, Subtype.dist_eq]
      exact le_antisymm hle hge
    refine le_antisymm ((gameOutcomeFrom_le_copDist_zero r₀ c₀ τ s₀_stay q₀_stay).trans hcop01.le)
      (le_gameOutcomeFrom_iff.2 fun n ↦ ?_)
    rw [hstay_traj n, hcop01]
  have hout_catch : gameOutcomeFrom r₀ c₀ τ s₀_stay q_catch = 0 := by
    refine le_antisymm ?_ (gameOutcomeFrom_nonneg r₀ c₀ τ s₀_stay q_catch)
    refine (gameOutcomeFrom_le_step r₀ c₀ τ s₀_stay q_catch 1).trans ?_
    have h1 : trajectory r₀ c₀ τ s₀_stay q_catch 1 = (r₀, fun _ ↦ r₀) := by
      rw [trajectory_succ, trajectory_zero]
      dsimp only
      have hmoveR : s₀_stay.move r₀ c₀ (shift^[0] τ) = r₀ := rfl
      have hτ0 : 1 ≤ (shift^[0] τ) 0 := by
        simpa [shift_iterate] using (one_lt_unitIntervalErratumAgility 0).le
      have hmoveC : q_catch.move r₀ c₀ (shift^[0] τ) = fun _ ↦ r₀ := by
        change (let := Classical.propDecidable; if 1 ≤ (shift^[0] τ) 0 then fun _ ↦ r₀
          else c₀) = _
        exact ite_eq_left hτ0
      rw [hmoveR, hmoveC]
    rw [h1]
    exact (copDist_le r₀ (fun _ ↦ r₀) 0).trans (by simp)
  have hout_jump : gameOutcomeFrom r₀ c₀ τ s₀_jump q₀_stay = 0 := by
    refine le_antisymm ?_ (gameOutcomeFrom_nonneg r₀ c₀ τ s₀_jump q₀_stay)
    refine (gameOutcomeFrom_le_step r₀ c₀ τ s₀_jump q₀_stay 1).trans ?_
    have h1 : trajectory r₀ c₀ τ s₀_jump q₀_stay 1 = ((1 : unitInterval), c₀) := by
      rw [trajectory_succ, trajectory_zero]
      dsimp only
      have hmoveR : s₀_jump.move r₀ c₀ (shift^[0] τ) = (1 : unitInterval) := by
        change (let := Classical.propDecidable; if shift^[0] τ = τ then (1 : unitInterval)
          else r₀) = 1
        simp
      rw [hmoveR]; rfl
    rw [h1]
    exact (copDist_le (1 : unitInterval) c₀ 0).trans (by simp [c₀])
  refine ⟨hτ, hN, hC0, hR0, s₀_stay, s₀_jump, q₀_stay, q_catch,
    ⟨Y, subSeq, hs_stay_lim, hq_lim⟩, ⟨Y, subSeq, hs_jump_lim, hq_lim⟩,
    hout_stay, hout_stay, hout_catch, hout_jump, ?_, ?_, ?_⟩
  · rw [hout_stay, hout_catch]; norm_num [ε]
  · change ¬ (gameOutcomeFrom r₀ c₀ τ s₀_stay q₀_stay ≤ valCAt unitInterval 1 τ + ε)
    rw [hout_stay, hC0]; norm_num [ε]
  · rw [hout_stay, hout_jump]; norm_num [ε]

end ErratumCounterexample

/-! ### 4. Main Min-Max Theorem -/

section MainMinMax

variable {X : Type*} [PseudoMetricSpace X] [CompactSpace X] [Nonempty X]
  [TauCeti.IsGeodesicSpace X] {k : ℕ} [NeZero k]

omit [Nonempty X] in
private lemma bddAbove_range_stdVal :
    BddAbove (Set.range fun p : X × (Fin k → X) ↦ stdVal p.1 p.2) :=
  ⟨Metric.diam (Set.univ : Set X),
    Set.forall_mem_range.2 fun p ↦ (stdVal_le_copDist p.1 p.2).trans (copDist_le_diam p.1 p.2)⟩

omit [CompactSpace X] [Nonempty X] in
private lemma bddAbove_infVal_image_dec (r : X) (c : Fin k → X) :
    BddAbove (infVal r c '' {τ : ℕ → ℝ | IsDecreasingAgility τ}) :=
  ⟨stdVal r c, by rintro _ ⟨τ, hτ, rfl⟩; exact infVal_le_stdVal r c hτ.isAgility⟩

omit [Nonempty X] [TauCeti.IsGeodesicSpace X] in
private lemma bddAbove_range_valCFrom (τ : ℕ → ℝ) :
    BddAbove (Set.range fun q : X × (Fin k → X) ↦ valCFrom q.1 q.2 τ) :=
  ⟨Metric.diam (Set.univ : Set X),
    Set.forall_mem_range.2 fun q ↦ valCFrom_le_diam q.1 q.2 τ⟩

omit [Nonempty X] in
/-- The standard game value `stdVal r c` equals the supremum of `infVal r c τ` over strictly
decreasing standard agilities. -/
theorem stdVal_eq_sSup_infVal_decreasing (r : X) (c : Fin k → X) :
    stdVal r c = sSup (infVal r c '' {τ : ℕ → ℝ | IsDecreasingAgility τ}) := by
  have hne : (infVal r c '' {τ : ℕ → ℝ | IsDecreasingAgility τ}).Nonempty :=
    ⟨infVal r c (harmonicAgility 1), harmonicAgility 1,
      isDecreasingAgility_harmonicAgility one_pos, rfl⟩
  refine le_antisymm ?_ (csSup_le hne (by
    rintro _ ⟨τ, hτ, rfl⟩; exact infVal_le_stdVal r c hτ.isAgility))
  rw [stdVal_eq_sSup_infVal]
  refine csSup_le
    ⟨infVal r c (constAgility 1), constAgility 1, isAgility_constAgility one_pos, rfl⟩ ?_
  rintro _ ⟨τ, hτ, rfl⟩
  obtain ⟨τ', hτ', hsub⟩ := exists_decreasing_subdivision hτ
  have hle := infVal_le_of_isSubdivision hsub hτ'.isAgility.isPos hτ.isPos r c
  exact hle.trans (le_csSup (bddAbove_infVal_image_dec r c) ⟨τ', hτ', rfl⟩)

/-- For every compact nonempty geodesic space, `⨆ p, stdVal p.1 p.2 ≤ valC X k`. -/
theorem iSup_stdVal_le_valC :
    (⨆ p : X × (Fin k → X), stdVal p.1 p.2) ≤ valC X k := by
  refine ciSup_le fun p ↦ ?_
  rw [stdVal_eq_sSup_infVal_decreasing]
  have hne : (infVal p.1 p.2 '' {τ : ℕ → ℝ | IsDecreasingAgility τ}).Nonempty :=
    ⟨infVal p.1 p.2 (harmonicAgility 1), harmonicAgility 1,
      isDecreasingAgility_harmonicAgility one_pos, rfl⟩
  refine csSup_le hne ?_
  rintro _ ⟨τ, hτ, rfl⟩
  have h1 : infVal p.1 p.2 τ ≤ valCFrom p.1 p.2 τ := infVal_le_valCFrom hτ p.1 p.2
  have h2 : valCFrom p.1 p.2 τ ≤ valCAt X k τ := by
    rw [valCAt_eq_iSup_valCFrom]
    exact le_ciSup (bddAbove_range_valCFrom τ) p
  exact h1.trans (h2.trans (le_valC_of_agility hτ.isAgility))

/-- Arbitrary-agility upper bound: for every standard agility `τ` (not necessarily decreasing),
`valRAt X k τ ≤ ⨆ p, stdVal p.1 p.2`. -/
theorem valRAt_le_iSup_stdVal {τ : ℕ → ℝ} (hτ : IsAgility τ) :
    valRAt X k τ ≤ ⨆ p : X × (Fin k → X), stdVal p.1 p.2 := by
  classical
  set V : ℝ := ⨆ p : X × (Fin k → X), stdVal p.1 p.2
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let GoodN (r' : X) (c : Fin k → X) (σ : ℕ → ℝ) (M : ℕ) : Prop :=
    ∃ c' : Fin k → X, (∀ i, dist (c i) (c' i) ≤ max (σ 0) 0) ∧
      finiteVal M r' c' (shift σ) < V + ε
  have hgood_exists : ∀ (r' : X) (c : Fin k → X) {σ : ℕ → ℝ}, IsAgility σ →
      ∃ M : ℕ, GoodN r' c σ M := by
    intro r' c σ hσ
    obtain ⟨M, hM⟩ := exists_isEpsApprox (X := X) (k := k) hε r' c (shift σ)
    rw [isEpsApprox_iff] at hM
    have hinf_le : infVal r' c (shift σ) ≤ V :=
      (infVal_le_stdVal r' c hσ.shift).trans (le_ciSup bddAbove_range_stdVal (r', c))
    refine ⟨M, c, fun i ↦ ?_, by linarith⟩
    simpa only [dist_self] using le_max_right (σ 0) 0
  let q : CopStrategy X k :=
    { move := fun r' c σ ↦
        let := Classical.propDecidable
        if h : ∃ M : ℕ, GoodN r' c σ M then
          (Nat.find_spec h).choose
        else c
      dist_move_le := fun r' c σ hσ i ↦ by
        dsimp only
        split_ifs with h
        · have hle := (Nat.find_spec h).choose_spec.1 i
          exact hle.trans_eq (max_eq_left hσ)
        · simpa only [dist_self] using hσ }
  refine valRAt_le_of_strategy q fun s ↦ ?_
  let traj := trajectory s.initR s.initC τ s.moveStrat q
  have hex : ∀ m : ℕ, ∃ M : ℕ,
      GoodN (traj (m + 1)).1 (traj m).2 (shift^[m] τ) M :=
    fun m ↦ hgood_exists (traj (m + 1)).1 (traj m).2 (hτ.shift_iterate m)
  have hstep_val : ∀ m : ℕ,
      finiteVal (Nat.find (hex m)) (traj (m + 1)).1 (traj (m + 1)).2 (shift^[m + 1] τ) <
        V + ε := by
    intro m
    have hcm : (traj (m + 1)).2 = q.move (traj (m + 1)).1 (traj m).2 (shift^[m] τ) := rfl
    have hqm : q.move (traj (m + 1)).1 (traj m).2 (shift^[m] τ) =
        (Nat.find_spec (hex m)).choose := by
      dsimp only [q]
      exact dite_eq_left (hex m)
    rw [hcm, hqm, Function.iterate_succ_apply']
    exact (Nat.find_spec (hex m)).choose_spec.2
  have hdescent : ∀ k₀ m : ℕ, Nat.find (hex m) ≤ k₀ →
      ∃ n : ℕ, copDist (traj n).1 (traj n).2 < V + ε := by
    intro k₀
    induction k₀ with
    | zero =>
      intro m hm
      have hm0 : Nat.find (hex m) = 0 := Nat.le_zero.mp hm
      have h0 := hstep_val m
      rw [hm0, finiteVal_zero] at h0
      exact ⟨m + 1, h0⟩
    | succ k₀ ih =>
      intro m hm
      rcases lt_or_eq_of_le hm with hlt | heq
      · exact ih m (Nat.lt_succ_iff.mp hlt)
      · have hmv := hstep_val m
        rw [heq] at hmv
        have hrob : dist (traj (m + 1)).1 (traj (m + 2)).1 ≤ (shift^[m + 1] τ) 0 :=
          (trajectory_robber_dist_le s.initR s.initC s.moveStrat q
            (hτ.nonneg (m + 1))).trans_eq (by simp [shift_iterate])
        let c'' := optCopStep k₀ (traj (m + 2)).1 (traj (m + 1)).2 (shift^[m + 1] τ)
        have hc''_dist : ∀ i, dist ((traj (m + 1)).2 i) (c'' i) ≤
            max ((shift^[m + 1] τ) 0) 0 := fun i ↦
          (dist_optCopStep_apply_le (traj (m + 2)).1 (traj (m + 1)).2
            (by simpa [shift_iterate] using hτ.nonneg (m + 1)) i).trans (le_max_left _ _)
        have hopt := finiteVal_optCopStep_le_succ (N := k₀) (r := (traj (m + 1)).1)
          (r' := (traj (m + 2)).1) (c := (traj (m + 1)).2) (τ := shift^[m + 1] τ)
          (by simpa [shift_iterate] using hτ.nonneg (m + 1)) hrob
        have hgood_next : GoodN (traj (m + 2)).1 (traj (m + 1)).2 (shift^[m + 1] τ) k₀ :=
          ⟨c'', hc''_dist, lt_of_le_of_lt hopt hmv⟩
        exact ih (m + 1) (Nat.find_min' (hex (m + 1)) hgood_next)
  obtain ⟨n, hn⟩ := hdescent (Nat.find (hex 0)) 0 (le_refl _)
  exact ((gameOutcomeFrom_le_step s.initR s.initC τ s.moveStrat q n).trans hn.le)

/-- `valR X k ≤ ⨆ p, stdVal p.1 p.2`. -/
theorem valR_le_iSup_stdVal :
    valR X k ≤ ⨆ p : X × (Fin k → X), stdVal p.1 p.2 :=
  valR_le_iff.2 fun _ hτ ↦ valRAt_le_iSup_stdVal hτ

/-- **Main Min-Max Theorem**: for every compact nonempty geodesic
space `X` and `k ≥ 1`, `\underline{\mathrm{Val}}_C = \overline{\mathrm{Val}}_R`. -/
theorem valC_eq_valR : valC X k = valR X k :=
  le_antisymm valC_le_valR (valR_le_iSup_stdVal.trans iSup_stdVal_le_valC)

/-- Characterization of `valC X k` as the supremum of `stdVal` over all initial positions. -/
theorem valC_eq_iSup_stdVal :
    valC X k = ⨆ p : X × (Fin k → X), stdVal p.1 p.2 :=
  le_antisymm (valC_le_valR.trans valR_le_iSup_stdVal) iSup_stdVal_le_valC

/-- Characterization of `valR X k` as the supremum of `stdVal` over all initial positions. -/
theorem valR_eq_iSup_stdVal :
    valR X k = ⨆ p : X × (Fin k → X), stdVal p.1 p.2 :=
  valC_eq_valR.symm.trans valC_eq_iSup_stdVal

/-- **Game determinacy / winning dichotomy** (Section 3, lines 160–163): the cops win if and only
if the robber does not win. -/
theorem copsWin_iff_not_robberWins : CopsWin X k ↔ ¬ RobberWins X k := by
  rw [copsWin_def, robberWins_def, valC_eq_valR]
  constructor
  · intro h hpos; linarith
  · intro hnot
    exact le_antisymm (not_lt.mp hnot) valR_nonneg

end MainMinMax

end Papers.arxiv_2112_03018

end
