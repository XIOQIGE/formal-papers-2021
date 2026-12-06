module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingao Yuan, Zuofeng Shang, "Heterogeneous
   Dense Subhypergraph Detection", arXiv:2104.04047 (v1), https://arxiv.org/abs/2104.04047.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2104_04047.LikelihoodRatio
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Indistinguishability Boundary, Truncation Multiplier, and First-Moment Convergence

Lower-bound / indistinguishability analysis from Section 2 (`main.tex:214–300`)
and Section 4 (Lemmas 4.1–4.3, `main.tex:537–578`) of Mingao Yuan and Zuofeng
Shang, *Heterogeneous Dense Subhypergraph Detection* (`arXiv:2104.04047v1`).

## Main declarations

- `denseSignalSubsets`, `zetaD`, `Scenario1`, `Scenario2`, `SparsityCondition`,
  `IndistinguishabilityCondition`.
- `lem3_card_ge_of_mem_denseSignalSubsets_scenario1`, `lem3_log_ratio_tendsto`, `cTerm`,
  `lem2_cTerm_tendsto_atTop`, `lem1_zetaD_lt_sq_and_logOddsTilt_le_two_mul`.
- `thm1_truncEvent_prob_tendsto_one`, `thm1_first_moment_truncAvgLR_tendsto_one`,
  `edgeRate_inv_ge_one`.

## Source correspondence

- `main.tex`: Section 2 (`main.tex:214–300`, Eqs. (4)–(8)) and Section 4
  (Lemmas 4.1–4.3, `main.tex:542–578`).

## Formalization Notes

- Scenario 2 Eq. (7) (`main.tex:236`) prints trailing `= o(1)` after $\mu_{S,m}^{-1}$,
  whereas $\mu_{S,m}^{-1} \ge 1$ (`edgeRate_inv_ge_one`). The Scenario 1 heterogeneity
  counterexample (Eq. (5), `main.tex:228`) lives in `Scenario1Counterexample.lean`, and
  Section 2 non-vacuity witnesses live in `Section2Witnesses.lean`.
-/
public section
open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ProbabilityTheory unitInterval ENNReal NNReal
namespace Papers.arxiv_2104_04047
/-! ### 3. Dense-signal subset family $E_S$ and Lemmas 4.1, 4.2, 4.3 -/
section DenseSignalAndLemmas
/-- The family $E_S$ of dense-signal subsets $D \subseteq S$. -/
@[nolint defsWithUnderscore]
noncomputable def denseSignalSubsets {m N : ℕ} (p : Hyperedge m N → unitInterval) (n : ℕ) (ε : ℝ)
    (ρ : Finset (Fin N) → ℝ) (S : Finset (Fin N)) : Finset (Finset (Fin N)) :=
    S.powerset.filter fun D ↦ (1 - ε / 2) * (D.card : ℝ) * (log ((N : ℝ) * (D.card : ℝ) / ((n : ℝ)
    ^ 2)) - log (log ((N : ℝ) / (n : ℝ)))) < (ρ S - 1) ^ 2 * nullExpectedEdges p D
/-- Definitional unfolding of `denseSignalSubsets`. -/
theorem denseSignalSubsets_def {m N : ℕ} (p : Hyperedge m N → unitInterval) (n : ℕ) (ε : ℝ) (ρ :
    Finset (Fin N) → ℝ) (S : Finset (Fin N)) : denseSignalSubsets p n ε ρ S = S.powerset.filter fun
    D ↦ (1 - ε / 2) * (D.card : ℝ) * (log ((N : ℝ) * (D.card : ℝ) / ((n : ℝ) ^ 2)) - Real.log (log
    ((N : ℝ) / (n : ℝ)))) < (ρ S - 1) ^ 2 * nullExpectedEdges p D := by rfl
/-- Characterization of membership $D \in E_S$. -/
@[simp, grind =] theorem mem_denseSignalSubsets_iff {m N : ℕ} (p : Hyperedge m N → unitInterval) (n
    : ℕ) (ε : ℝ) (ρ : Finset (Fin N) → ℝ) (S D : Finset (Fin N)) : D ∈ denseSignalSubsets p n ε ρ S
    ↔ D ⊆ S ∧ (1 - ε / 2) * (D.card : ℝ) * (log ((N : ℝ) * (D.card : ℝ) / ((n : ℝ) ^ 2)) - log (log
    ((N : ℝ) / (n : ℝ)))) < (ρ S - 1) ^ 2 * nullExpectedEdges p D := by simp [denseSignalSubsets]
private lemma card_pos_of_mem_denseSignalSubsets {m N : ℕ} (p : Hyperedge m N → unitInterval) {n :
    ℕ} {ε : ℝ} {ρ : Finset (Fin N) → ℝ} {S D : Finset (Fin N)} (hm : 0 < m) (hD : D ∈
    denseSignalSubsets p n ε ρ S) : 0 < D.card := by
  rcases mem_denseSignalSubsets_iff p n ε ρ S D |>.mp hD with ⟨_, hD_ineq⟩; by_contra h0
  have hD0 : D.card = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_not_lt h0)
  simp [hD0, nullExpectedEdges_eq_zero_of_card_lt p (D := D) (by omega)] at hD_ineq
/-- **Existence and uniqueness of the truncation multiplier $\zeta_D \ge 1$**. -/
theorem lem1_existsUnique_zetaD {m N : ℕ} (p : Hyperedge m N → unitInterval) {ε : ℝ} {D : Finset
    (Fin N)} (hε : 0 < ε) (hE : 0 < nullExpectedEdges p D) (hD0 : 0 < D.card) : ∃! ζ : ℝ, 1 ≤ ζ ∧
    (1 + ε) * nullExpectedEdges p D * klRate (ζ - 1) = (D.card : ℝ) * log ((N : ℝ) / (D.card : ℝ))
    := by
  have hDN : D.card ≤ N := (by simpa using D.card_le_univ)
  have hD_pos : (0 : ℝ) < (D.card : ℝ) := Nat.cast_pos.mpr hD0
  have hND_ge1 : (1 : ℝ) ≤ (N : ℝ) / (D.card : ℝ) := (one_le_div hD_pos).mpr (Nat.cast_le.mpr hDN)
  have hden_pos : 0 < (1 + ε) * nullExpectedEdges p D := (by positivity)
  let y : ℝ := (D.card : ℝ) * log ((N : ℝ) / (D.card : ℝ)) / ((1 + ε) * nullExpectedEdges p D)
  have hy_nn : 0 ≤ y := div_nonneg (mul_nonneg hD_pos.le (log_nonneg hND_ge1)) hden_pos.le
  rcases existsUnique_nonneg_klRate_eq hy_nn with ⟨x, ⟨hx0, hxy⟩, huniq⟩
  refine ⟨x + 1, ⟨by linarith, by rw [add_sub_cancel_right, hxy, mul_div_cancel₀ _ hden_pos.ne']⟩,
    fun ζ ⟨hζ1, hζeq⟩ ↦ ?_⟩
  have hx' : ζ - 1 = x := huniq (ζ - 1) ⟨by linarith, (eq_div_iff hden_pos.ne').mpr (by linarith)⟩
  linarith
/-- The unique truncation multiplier $\zeta_D \ge 1$ satisfying
  $(1 + \varepsilon) \mathbb{E}_0[A_D] h(\zeta_D - 1) = |D| \log(N / |D|)$ when
  $\varepsilon > 0$, $\mathbb{E}_0[A_D] > 0$, and $|D| > 0$, and $1$ otherwise. -/
@[nolint defsWithUnderscore]
noncomputable def zetaD {m N : ℕ} (p : Hyperedge m N → unitInterval) (ε : ℝ) (D : Finset (Fin N)) :
    ℝ := if h : 0 < ε ∧ 0 < nullExpectedEdges p D ∧ 0 < D.card then (lem1_existsUnique_zetaD p h.1
    h.2.1 h.2.2).exists.choose else 1
/-- For all parameters, $1 \le \zeta_D$. -/
theorem one_le_zetaD {m N : ℕ} (p : Hyperedge m N → unitInterval) (ε : ℝ) (D : Finset (Fin N)) : 1
    ≤ zetaD p ε D := by
  unfold zetaD; split_ifs with h
  · exact (lem1_existsUnique_zetaD p h.1 h.2.1 h.2.2).exists.choose_spec.1
  · exact le_rfl
/-- Defining equation $(1 + \varepsilon) \mathbb{E}_0[A_D] h(\zeta_D - 1) = |D| \log(N / |D|)$
  for `zetaD`. -/
theorem zetaD_spec {m N : ℕ} (p : Hyperedge m N → unitInterval) {ε : ℝ} {D : Finset (Fin N)} (hε :
    0 < ε) (hE : 0 < nullExpectedEdges p D) (hD0 : 0 < D.card) : (1 + ε) * nullExpectedEdges p D *
    klRate (zetaD p ε D - 1) = (D.card : ℝ) * log ((N : ℝ) / (D.card : ℝ)) := by
  have h : 0 < ε ∧ 0 < nullExpectedEdges p D ∧ 0 < D.card := ⟨hε, hE, hD0⟩; unfold zetaD; split_ifs
  exact (lem1_existsUnique_zetaD p h.1 h.2.1 h.2.2).exists.choose_spec.2
/-- Explicit expression for $h(\zeta_D - 1)$. -/
theorem klRate_zetaD_sub_one_eq {m N : ℕ} (p : Hyperedge m N → unitInterval) {ε : ℝ} {D : Finset
    (Fin N)} (hε : 0 < ε) (hE : 0 < nullExpectedEdges p D) (hD0 : 0 < D.card) : klRate (zetaD p ε D
    - 1) = (D.card : ℝ) * log ((N : ℝ) / (D.card : ℝ)) / ((1 + ε) * nullExpectedEdges p D) := by
  have hden : (1 + ε) * nullExpectedEdges p D ≠ 0 := (by positivity)
  rw [eq_div_iff hden, mul_comm, zetaD_spec p hε hE hD0]
/-- Standing sparsity condition $\max_{|S| = n} \max_{e \subseteq S} \rho_S^2 p_e = o(1)$. -/
@[nolint defsWithUnderscore]
def SparsityCondition {m : ℕ} {N : ℕ → ℕ} (p : ∀ k, Hyperedge m (N k) → unitInterval) (n : ℕ → ℕ)
    (ρ : ∀ k, Finset (Fin (N k)) → ℝ) : Prop :=
  ∀ η > (0 : ℝ), ∀ᶠ k in atTop, ∀ S : Finset (Fin (N k)), S.card = n k →
    ∀ e ∈ subHyperedges m S, (ρ k S) ^ 2 * (p k e : ℝ) ≤ η
/-- Definitional unfolding of `SparsityCondition`. -/
theorem sparsityCondition_def {m : ℕ} {N : ℕ → ℕ} (p : ∀ k, Hyperedge m (N k) → unitInterval)
    (n : ℕ → ℕ) (ρ : ∀ k, Finset (Fin (N k)) → ℝ) :
    SparsityCondition p n ρ =
      (∀ η > (0 : ℝ), ∀ᶠ k in atTop, ∀ S : Finset (Fin (N k)), S.card = n k →
        ∀ e ∈ subHyperedges m S, (ρ k S) ^ 2 * (p k e : ℝ) ≤ η) := by rfl
/-- Characterization of `SparsityCondition`. -/
@[simp, grind =]
theorem sparsityCondition_iff {m : ℕ} {N : ℕ → ℕ} (p : ∀ k, Hyperedge m (N k) → unitInterval)
    (n : ℕ → ℕ) (ρ : ∀ k, Finset (Fin (N k)) → ℝ) :
    SparsityCondition p n ρ ↔
      ∀ η > (0 : ℝ), ∀ᶠ k in atTop, ∀ S : Finset (Fin (N k)), S.card = n k →
        ∀ e ∈ subHyperedges m S, (ρ k S) ^ 2 * (p k e : ℝ) ≤ η := by rfl
/-- Indistinguishability boundary condition across all candidate subsets $D \subseteq S$. -/
@[nolint defsWithUnderscore]
def IndistinguishabilityCondition {m : ℕ} {N : ℕ → ℕ} (p : ∀ k, Hyperedge m (N k) → unitInterval)
    (n : ℕ → ℕ) (ρ : ∀ k, Finset (Fin (N k)) → ℝ) (ε : ℝ) : Prop :=
  0 < ε ∧ ε < 1 ∧ ∀ᶠ k in atTop, ∀ S : Finset (Fin (N k)), S.card = n k →
    1 ≤ ρ k S ∧ ∀ D ⊆ S,
      ((D.card.choose m : ℝ) / (D.card : ℝ)) *
        (edgeRate (p k) D * klRate (ρ k S - 1) / log ((N k : ℝ) / (D.card : ℝ))) ≤ 1 - ε
/-- Definitional unfolding of `IndistinguishabilityCondition`. -/
theorem indistinguishabilityCondition_def {m : ℕ} {N : ℕ → ℕ}
    (p : ∀ k, Hyperedge m (N k) → unitInterval) (n : ℕ → ℕ)
    (ρ : ∀ k, Finset (Fin (N k)) → ℝ) (ε : ℝ) :
    IndistinguishabilityCondition p n ρ ε =
      (0 < ε ∧ ε < 1 ∧ ∀ᶠ k in atTop, ∀ S : Finset (Fin (N k)), S.card = n k →
        1 ≤ ρ k S ∧ ∀ D ⊆ S,
          ((D.card.choose m : ℝ) / (D.card : ℝ)) *
            (edgeRate (p k) D * klRate (ρ k S - 1) / log ((N k : ℝ) / (D.card : ℝ))) ≤ 1 - ε) := by
  rfl
/-- Characterization of `IndistinguishabilityCondition`. -/
@[simp, grind =]
theorem indistinguishabilityCondition_iff {m : ℕ} {N : ℕ → ℕ}
    (p : ∀ k, Hyperedge m (N k) → unitInterval) (n : ℕ → ℕ)
    (ρ : ∀ k, Finset (Fin (N k)) → ℝ) (ε : ℝ) :
    IndistinguishabilityCondition p n ρ ε ↔
      0 < ε ∧ ε < 1 ∧ ∀ᶠ k in atTop, ∀ S : Finset (Fin (N k)), S.card = n k →
        1 ≤ ρ k S ∧ ∀ D ⊆ S,
          ((D.card.choose m : ℝ) / (D.card : ℝ)) *
            (edgeRate (p k) D * klRate (ρ k S - 1) / log ((N k : ℝ) / (D.card : ℝ))) ≤ 1 - ε := by
  rfl
/-- **Scenario 1**: polynomial-sparsity and local degree-heterogeneity regime. -/
@[nolint defsWithUnderscore]
def Scenario1 {m : ℕ} {N : ℕ → ℕ} (p : ∀ k, Hyperedge m (N k) → unitInterval) (n : ℕ → ℕ)
    (δ : ℝ) (γ : ℕ → ℝ) : Prop :=
  2 ≤ m ∧ δ ∈ Ioo (0 : ℝ) (1 / 2) ∧ (∀ k, 0 < γ k) ∧ Tendsto γ atTop (nhds 0) ∧
    Tendsto n atTop atTop ∧ Tendsto N atTop atTop ∧
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop, m ≤ n k ∧ n k < N k ∧
      (n k : ℝ) ≤ C * (N k : ℝ) ^ (1 / 2 - δ)) ∧
    (∀ᶠ k in atTop, ∀ S : Finset (Fin (N k)), S.card = n k → ∀ D ⊆ S,
      (D.card : ℝ) < (n k : ℝ) / ((N k : ℝ) / (n k : ℝ)) ^ (γ k) →
      ((D.card.choose m : ℝ) * (S.card : ℝ)) / ((S.card.choose m : ℝ) * (D.card : ℝ)) *
        (edgeRate (p k) D / edgeRate (p k) S) ≤ δ) ∧
    (∀ η > (0 : ℝ), ∀ᶠ k in atTop, ∀ S : Finset (Fin (N k)), S.card = n k →
      0 < edgeRate (p k) S ∧
      (n k : ℝ) * log ((N k : ℝ) / (n k : ℝ)) / (((n k).choose m : ℝ) * edgeRate (p k) S) ≤ η)
/-- Definitional unfolding of `Scenario1`. -/
theorem scenario1_def {m : ℕ} {N : ℕ → ℕ} (p : ∀ k, Hyperedge m (N k) → unitInterval)
    (n : ℕ → ℕ) (δ : ℝ) (γ : ℕ → ℝ) :
    Scenario1 p n δ γ =
      (2 ≤ m ∧ δ ∈ Ioo (0 : ℝ) (1 / 2) ∧ (∀ k, 0 < γ k) ∧ Tendsto γ atTop (nhds 0) ∧
        Tendsto n atTop atTop ∧ Tendsto N atTop atTop ∧
        (∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop, m ≤ n k ∧ n k < N k ∧
          (n k : ℝ) ≤ C * (N k : ℝ) ^ (1 / 2 - δ)) ∧
        (∀ᶠ k in atTop, ∀ S : Finset (Fin (N k)), S.card = n k → ∀ D ⊆ S,
          (D.card : ℝ) < (n k : ℝ) / ((N k : ℝ) / (n k : ℝ)) ^ (γ k) →
          ((D.card.choose m : ℝ) * (S.card : ℝ)) / ((S.card.choose m : ℝ) * (D.card : ℝ)) *
            (edgeRate (p k) D / edgeRate (p k) S) ≤ δ) ∧
        (∀ η > (0 : ℝ), ∀ᶠ k in atTop, ∀ S : Finset (Fin (N k)), S.card = n k →
          0 < edgeRate (p k) S ∧
          (n k : ℝ) * log ((N k : ℝ) / (n k : ℝ)) /
            (((n k).choose m : ℝ) * edgeRate (p k) S) ≤ η)) := by rfl
/-- **Scenario 2**: sub-logarithmic planted-size and moderate-sparsity regime. -/
@[nolint defsWithUnderscore]
def Scenario2 {m : ℕ} {N : ℕ → ℕ} (p : ∀ k, Hyperedge m (N k) → unitInterval) (n : ℕ → ℕ) : Prop :=
  2 ≤ m ∧ Tendsto n atTop atTop ∧ Tendsto N atTop atTop ∧
    (∀ᶠ k in atTop, m ≤ n k ∧ n k < N k) ∧
    Tendsto (fun k ↦ log (n k : ℝ) / log (N k : ℝ)) atTop (nhds 0) ∧
    (∀ η > (0 : ℝ), ∀ᶠ k in atTop, ∀ S : Finset (Fin (N k)), S.card = n k →
      0 < edgeRate (p k) S ∧
      log (n k : ℝ) / (edgeRate (p k) S * log ((N k : ℝ) / (n k : ℝ))) ≤ η)
/-- Definitional unfolding of `Scenario2`. -/
theorem scenario2_def {m : ℕ} {N : ℕ → ℕ} (p : ∀ k, Hyperedge m (N k) → unitInterval)
    (n : ℕ → ℕ) :
    Scenario2 p n =
      (2 ≤ m ∧ Tendsto n atTop atTop ∧ Tendsto N atTop atTop ∧
        (∀ᶠ k in atTop, m ≤ n k ∧ n k < N k) ∧
        Tendsto (fun k ↦ log (n k : ℝ) / log (N k : ℝ)) atTop (nhds 0) ∧
        (∀ η > (0 : ℝ), ∀ᶠ k in atTop, ∀ S : Finset (Fin (N k)), S.card = n k →
          0 < edgeRate (p k) S ∧
          log (n k : ℝ) / (edgeRate (p k) S * log ((N k : ℝ) / (n k : ℝ))) ≤ η)) := by rfl
/-- Eventually `K ≤ log (N_k / n_k)` under either `Scenario1` or `Scenario2`. -/
lemma log_div_eventually_ge_of_scenario {m : ℕ} {N : ℕ → ℕ}
    {p : ∀ k, Hyperedge m (N k) → unitInterval} {n : ℕ → ℕ}
    (hScen : (∃ δ γ, Scenario1 p n δ γ) ∨ Scenario2 p n) (K : ℝ) :
    ∀ᶠ k in atTop, 2 ≤ m ∧ m ≤ n k ∧ n k < N k ∧ K ≤ log ((N k : ℝ) / (n k : ℝ)) := by
  let K' : ℝ := max K 1; have hK'_pos : 0 < K' := lt_max_of_lt_right zero_lt_one
  rcases hScen with ⟨δ, γ, h1⟩ | h2
  · rcases h1 with ⟨hm, ⟨hδ0, _⟩, _, _, _, hN_top, ⟨C, hC_pos, hSc⟩, _, _⟩
    let B : ℝ := max (log C) 0
    filter_upwards [hSc,
      hN_top.eventually_ge_atTop ⌈rexp ((K' + B) / (1 / 2 + δ))⌉₊] with k
      ⟨hmn, hnN, hn_pow⟩ hk
    have hn_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hN_pos : (0 : ℝ) < (N k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hNkb : rexp ((K' + B) / (1 / 2 + δ)) ≤ (N k : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr hk)
    have hlogN : (K' + B) / (1 / 2 + δ) ≤ log (N k : ℝ) := by
      rw [← log_exp ((K' + B) / (1 / 2 + δ))]; exact log_le_log (exp_pos _) hNkb
    have hNn_pow : (N k : ℝ) ^ (1 / 2 + δ) / C ≤ (N k : ℝ) / (n k : ℝ) := by
      rw [div_le_div_iff₀ hC_pos hn_pos]
      calc (N k : ℝ) ^ (1 / 2 + δ) * (n k : ℝ) ≤
          (N k : ℝ) ^ (1 / 2 + δ) * (C * (N k : ℝ) ^ (1 / 2 - δ)) :=
          mul_le_mul_of_nonneg_left hn_pow (rpow_nonneg hN_pos.le _)
        _ = (N k : ℝ) * C := by
          rw [← mul_assoc, mul_comm ((N k : ℝ) ^ (1 / 2 + δ)) C, mul_assoc, ← rpow_add hN_pos]
          ring_nf; rw [rpow_one]
    have h2 : (1 / 2 + δ) * log (N k : ℝ) - log C ≤ log ((N k : ℝ) / (n k : ℝ)) := by
      rw [← log_rpow hN_pos, ← log_div (rpow_pos_of_pos hN_pos _).ne' hC_pos.ne']
      exact log_le_log (div_pos (rpow_pos_of_pos hN_pos _) hC_pos) hNn_pow
    have hmul : K' + B ≤ (1 / 2 + δ) * log (N k : ℝ) := by
      have h1 := (div_le_iff₀ (by linarith : (0 : ℝ) < 1 / 2 + δ)).mp hlogN
      linarith
    have hC_le_B : log C ≤ B := le_max_left _ _
    exact ⟨hm, hmn, hnN, (le_max_left K 1).trans (by linarith)⟩
  · rcases h2 with ⟨hm, _, hN_top, hSc, hLog_tend, _⟩
    filter_upwards [hSc, hLog_tend.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      hN_top.eventually_ge_atTop ⌈rexp (2 * K')⌉₊] with k ⟨hmn, hnN⟩ hrat hk
    have hn_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hN_pos : (0 : ℝ) < (N k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hNkb : rexp (2 * K') ≤ (N k : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hk)
    have hlogN : 2 * K' ≤ log (N k : ℝ) := by
      rw [← log_exp (2 * K')]; exact log_le_log (exp_pos _) hNkb
    have hlNp : 0 < log (N k : ℝ) := lt_of_lt_of_le (by positivity) hlogN
    have hlogn : log (n k : ℝ) ≤ (1 / 2) * log (N k : ℝ) := (div_le_iff₀ hlNp).mp hrat
    refine ⟨hm, hmn, hnN, (le_max_left K 1).trans ?_⟩
    rw [log_div hN_pos.ne' hn_pos.ne']; linarith
/-- For $c > 0$ and $4 / c^2 \le x$, $\log x \le c x$. -/
lemma log_le_mul_of_ge {c x : ℝ} (hc : 0 < c) (hx : 4 / c ^ 2 ≤ x) : log x ≤ c * x := by
  have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx
  have h1 : log ((c / 2) * x) ≤ (c / 2) * x - 1 := log_le_sub_one_of_pos (by positivity)
  rw [log_mul (by positivity) hx_pos.ne'] at h1
  have hlog2c : log (2 / c) ≤ 2 / c - 1 := log_le_sub_one_of_pos (by positivity)
  have hmul := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ c / 2)
  have hsimp : (c / 2) * (4 / c ^ 2) = 2 / c := (by field_simp [hc.ne']; ring); rw [hsimp] at hmul
  have hinv : log (c / 2) = -log (2 / c) := (by rw [← log_inv, inv_div]); linarith
private lemma sq_le_two_mul_one_add_klRate {x : ℝ} (hx : 0 ≤ x) (hkl : klRate x ≤ 1) : x ≤ 3 ∧ x ^
    2 ≤ 2 * (1 + x / 3) * klRate x := by
  have hbern := bernstein_rate_le_klRate hx; have hden : 0 < 2 * (1 + x / 3) := (by positivity)
  have hsq : x ^ 2 ≤ 2 * (1 + x / 3) * klRate x := by have := (div_le_iff₀ hden).mp hbern; linarith
  refine ⟨?_, hsq⟩
  by_contra hgt; push Not at hgt
  have h1 : x ^ 2 ≤ 2 * (1 + x / 3) * 1 := hsq.trans (mul_le_mul_of_nonneg_left hkl hden.le)
  nlinarith
private lemma scenario1_log_lower_bound {N n d : ℕ} {C δ ε : ℝ} (hC : 0 < C) (hδ0 : 0 < δ)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hd0 : 0 < d) (hn1 : 1 ≤ n) (hnN : n < N)
    (hn_pow : (n : ℝ) ≤ C * (N : ℝ) ^ (1 / 2 - δ))
    (hL_ge : max (4 / (ε * δ / 6) ^ 2) (2 * max (log C) 0 / (ε * δ / 6)) ≤
      log ((N : ℝ) / (n : ℝ))) :
    0 < (d : ℝ) * (2 * δ * (1 - 2 * ε / 3) * log ((N : ℝ) / (n : ℝ))) ∧
      (d : ℝ) * (2 * δ * (1 - 2 * ε / 3) * log ((N : ℝ) / (n : ℝ))) ≤
        (1 - ε / 2) * (d : ℝ) *
          (log ((N : ℝ) * (d : ℝ) / ((n : ℝ) ^ 2)) - Real.log (log ((N : ℝ) / (n : ℝ)))) := by
  let c₀ : ℝ := ε * δ / 6; have hc₀_pos : 0 < c₀ := (by positivity)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd0
  have hL_pos : 0 < log ((N : ℝ) / (n : ℝ)) :=
    log_pos ((one_lt_div hn_pos).mpr (Nat.cast_lt.mpr hnN))
  have hlLl := log_le_mul_of_ge hc₀_pos ((le_max_left _ _).trans hL_ge)
  have hC_ge_log : 2 * log C ≤ c₀ * log ((N : ℝ) / (n : ℝ)) := by
    have h1 := (div_le_iff₀ hc₀_pos).mp ((le_max_right _ _).trans hL_ge)
    have h2 : log C ≤ max (log C) 0 := le_max_left _ _
    nlinarith
  have hND_ge :
      ((N : ℝ) / (n : ℝ)) ^ (2 * δ) / C ^ 2 ≤ (N : ℝ) * (d : ℝ) / ((n : ℝ) ^ 2) := by
    have h1 : ((N : ℝ) / (n : ℝ)) ^ (2 * δ) ≤ (N : ℝ) ^ (2 * δ) := rpow_le_rpow (by
      positivity) (div_le_self hN_pos.le (Nat.one_le_cast.mpr hn1)) (by positivity)
    have hsq : (n : ℝ) ^ 2 ≤ C ^ 2 * (N : ℝ) ^ ((1 / 2 - δ) * 2) := by
      rw [rpow_mul hN_pos.le, rpow_two, ← mul_pow]
      exact pow_le_pow_left₀ hn_pos.le hn_pow 2
    have h2 : (N : ℝ) ^ (2 * δ) / C ^ 2 ≤ (N : ℝ) / ((n : ℝ) ^ 2) := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hC) (sq_pos_of_pos hn_pos)]
      calc (N : ℝ) ^ (2 * δ) * (n : ℝ) ^ 2 ≤
          (N : ℝ) ^ (2 * δ) * (C ^ 2 * (N : ℝ) ^ ((1 / 2 - δ) * 2)) :=
          mul_le_mul_of_nonneg_left hsq (rpow_nonneg hN_pos.le _)
        _ = (N : ℝ) * C ^ 2 := by
          rw [← mul_assoc, mul_comm ((N : ℝ) ^ (2 * δ)) (C ^ 2), mul_assoc, ← rpow_add hN_pos]
          ring_nf; rw [rpow_one]
    exact (div_le_div_of_nonneg_right h1 (sq_nonneg C)).trans
      (h2.trans (div_le_div_of_nonneg_right (le_mul_of_one_le_right hN_pos.le
        (Nat.one_le_cast.mpr hd0)) (sq_nonneg _)))
  have hlog_ND :
      2 * δ * log ((N : ℝ) / (n : ℝ)) - 2 * log C ≤
        log ((N : ℝ) * (d : ℝ) / ((n : ℝ) ^ 2)) := by
    have h1 : 2 * δ * log ((N : ℝ) / (n : ℝ)) - 2 * log C =
        log (((N : ℝ) / (n : ℝ)) ^ (2 * δ) / C ^ 2) := by
      rw [log_div (rpow_pos_of_pos (div_pos hN_pos hn_pos) _).ne' (sq_pos_of_pos hC).ne',
        log_rpow (div_pos hN_pos hn_pos), log_pow]
      norm_num
    rw [h1]
    exact log_le_log (div_pos (rpow_pos_of_pos (div_pos hN_pos hn_pos) _) (sq_pos_of_pos hC)) hND_ge
  refine ⟨by have : 0 < 1 - 2 * ε / 3 := (by linarith); positivity, ?_⟩
  have hcoeff : 2 * δ * (1 - 2 * ε / 3) ≤ (1 - ε / 2) * (2 * δ - 2 * c₀) := by
    dsimp only [c₀]; nlinarith [mul_pos hε0 hδ0, mul_pos (sq_pos_of_pos hε0) hδ0]
  calc (d : ℝ) * (2 * δ * (1 - 2 * ε / 3) * log ((N : ℝ) / (n : ℝ))) ≤
      (1 - ε / 2) * (d : ℝ) * ((2 * δ - 2 * c₀) * log ((N : ℝ) / (n : ℝ))) := by
        nlinarith [mul_le_mul_of_nonneg_right hcoeff (mul_pos hd_pos hL_pos).le]
    _ ≤ (1 - ε / 2) * (d : ℝ) * (log ((N : ℝ) * (d : ℝ) / ((n : ℝ) ^ 2)) -
        log (log ((N : ℝ) / (n : ℝ)))) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by linarith) hd_pos.le)
private lemma scenario1_rho_bounds {m : ℕ} {N : ℕ → ℕ} (p : ∀ k, Hyperedge m (N k) → unitInterval)
    (n : ℕ → ℕ) (ρ : ∀ k, Finset (Fin (N k)) → ℝ) {δ ε : ℝ} {γ : ℕ → ℝ} (hScen1 : Scenario1 p n δ
    γ) (hCond : IndistinguishabilityCondition p n ρ ε) {η : ℝ} (hη : 0 < η) : ∀ᶠ k in atTop, ∀ S :
    Finset (Fin (N k)), S.card = n k → 0 < edgeRate (p k) S ∧ ρ k S - 1 ≤ η ∧ (ρ k S - 1) ^ 2 *
    (((n k).choose m : ℝ) * edgeRate (p k) S) ≤ 2 * (1 - 2 * ε / 3) * (n k : ℝ) * log ((N k : ℝ) /
    (n k : ℝ)) := by
  rcases hScen1 with ⟨_, _, _, _, _, _, ⟨_, _, hScale⟩, _, hSig⟩
  rcases hCond with ⟨hε0, hε1, hInd⟩
  let η₀ : ℝ := min 1 (min (η ^ 2 / 4) ((ε / (3 * (1 - ε))) ^ 2 / 4))
  have hη₀_pos : 0 < η₀ := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  filter_upwards [hScale, hSig η₀ hη₀_pos, hInd] with k ⟨hmn, hnN, _⟩ hSgk hIk S hS
  rcases hIk S hS with ⟨hρ1, hCond_D⟩; rcases hSgk S hS with ⟨hμS_pos, hSig_S⟩
  have hn_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL_pos : 0 < log ((N k : ℝ) / (n k : ℝ)) := log_pos ((one_lt_div hn_pos).mpr
    (Nat.cast_lt.mpr hnN))
  have hchp : (0 : ℝ) < ((n k).choose m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hmn)
  have hCond_S := hCond_D S Subset.rfl; rw [hS] at hCond_S
  have hkl_prod : klRate (ρ k S - 1) * (((n k).choose m : ℝ) * edgeRate (p k) S) ≤ (1 - ε) * ((n k
    : ℝ) * log ((N k : ℝ) / (n k : ℝ))) := by
    have hmul := mul_le_mul_of_nonneg_right hCond_S (mul_pos hn_pos hL_pos).le
    have hsimp : (((n k).choose m : ℝ) / (n k : ℝ)) * (edgeRate (p k) S * klRate (ρ k S - 1) / log
      ((N k : ℝ) / (n k : ℝ))) * ((n k : ℝ) * log ((N k : ℝ) / (n k : ℝ))) = klRate (ρ k S - 1) *
      (((n k).choose m : ℝ) * edgeRate (p k) S) := (by field_simp [hn_pos.ne', hL_pos.ne'])
    linarith
  have hkl_η : klRate (ρ k S - 1) ≤ η₀ := by
    refine ((le_div_iff₀ (mul_pos hchp hμS_pos)).mpr hkl_prod).trans (le_trans ?_ hSig_S)
    rw [mul_div_assoc]; exact mul_le_of_le_one_left (by positivity) (by linarith)
  rcases sq_le_two_mul_one_add_klRate (sub_nonneg.mpr hρ1) (hkl_η.trans (min_le_left _ _)) with
    ⟨hx3, hsq_kl⟩
  have h4 : (ρ k S - 1) ^ 2 ≤ 4 * klRate (ρ k S - 1) := hsq_kl.trans (mul_le_mul_of_nonneg_right
    (by linarith) (klRate_nonneg (sub_nonneg.mpr hρ1)))
  have hx_η : ρ k S - 1 ≤ η := by
    have := (hkl_η.trans (min_le_right _ _)).trans (min_le_left _ _)
    by_contra hgt; push Not at hgt; have := pow_lt_pow_left₀ hgt hη.le two_ne_zero; linarith
  have hx_small : ρ k S - 1 ≤ ε / (3 * (1 - ε)) := by
    have : klRate (ρ k S - 1) ≤ (ε / (3 * (1 - ε))) ^ 2 / 4 := (hkl_η.trans (min_le_right _
      _)).trans (min_le_right _ _)
    by_contra hgt; push Not at hgt
    have := pow_lt_pow_left₀ hgt (by positivity) two_ne_zero; linarith
  have h1x_le : (1 - ε) * (1 + (ρ k S - 1) / 3) ≤ 1 - 2 * ε / 3 := by
    have hmul := mul_le_mul_of_nonneg_left hx_small (by linarith : 0 ≤ (1 - ε) / 3)
    have hcancel : ((1 - ε) / 3) * (ε / (3 * (1 - ε))) = ε / 9 := by
      field_simp [(sub_pos.mpr hε1).ne']; ring
    linarith
  refine ⟨hμS_pos, hx_η, ?_⟩
  calc (ρ k S - 1) ^ 2 * (((n k).choose m : ℝ) * edgeRate (p k) S) ≤
      2 * (1 + (ρ k S - 1) / 3) * (klRate (ρ k S - 1) * (((n k).choose m : ℝ) * edgeRate (p k) S))
      := by nlinarith [mul_le_mul_of_nonneg_right hsq_kl (mul_pos hchp hμS_pos).le]
    _ ≤ 2 * (1 + (ρ k S - 1) / 3) * ((1 - ε) * ((n k : ℝ) * log ((N k : ℝ) / (n k : ℝ)))) :=
      mul_le_mul_of_nonneg_left hkl_prod (by linarith)
    _ ≤ 2 * (1 - 2 * ε / 3) * (n k : ℝ) * log ((N k : ℝ) / (n k : ℝ)) := by
      nlinarith [mul_le_mul_of_nonneg_right h1x_le (mul_pos hn_pos hL_pos).le]
/-- **Cardinality lower bound for dense-signal subsets under Scenario 1**:
  under `Scenario1 p n δ γ` and `IndistinguishabilityCondition p n ρ ε`, eventually every
  $D \in E_S$ (with $|S| = n_k$) satisfies $|D| \ge n_k / (N_k / n_k)^{\gamma_k}$. -/
theorem lem3_card_ge_of_mem_denseSignalSubsets_scenario1 {m : ℕ} {N : ℕ → ℕ} (p : ∀ k, Hyperedge m
    (N k) → unitInterval) (n : ℕ → ℕ) (ρ : ∀ k, Finset (Fin (N k)) → ℝ) {δ ε : ℝ} {γ : ℕ → ℝ}
    (hScen1 : Scenario1 p n δ γ) (hCond : IndistinguishabilityCondition p n ρ ε) : ∀ᶠ k in atTop, ∀
    S : Finset (Fin (N k)), S.card = n k → ∀ D ∈ denseSignalSubsets (p k) (n k) ε (ρ k) S, (n k :
    ℝ) / ((N k : ℝ) / (n k : ℝ)) ^ (γ k) ≤ (D.card : ℝ) := by
  have hρ_bds := scenario1_rho_bounds p n ρ hScen1 hCond zero_lt_one
  rcases hScen1 with ⟨hm, ⟨hδ0, hδ1⟩, hγp, hγt, hn_top, hN_top, ⟨C, hC_pos, hScale⟩, hHet, hSig⟩
  have hScen1' : Scenario1 p n δ γ := ⟨hm, ⟨hδ0, hδ1⟩, hγp, hγt, hn_top, hN_top,
    ⟨C, hC_pos, hScale⟩, hHet, hSig⟩
  have hL_big := log_div_eventually_ge_of_scenario (Or.inl ⟨δ, γ, hScen1'⟩)
    (max (4 / (ε * δ / 6) ^ 2) (2 * max (log C) 0 / (ε * δ / 6)))
  rcases hCond with ⟨hε0, hε1, _⟩
  filter_upwards [hScale, hHet, hρ_bds, hL_big] with k ⟨hmn, hnN, hn_pow⟩ hHk hρ_k ⟨_, _, _,
    hL_ge⟩ S hS D hD
  by_contra hlt; push Not at hlt
  have hDc0 := card_pos_of_mem_denseSignalSubsets (p k) (by omega) hD
  rcases mem_denseSignalSubsets_iff (p k) (n k) ε (ρ k) S D |>.mp hD with ⟨hDS, hD_ineq⟩
  rcases scenario1_log_lower_bound hC_pos hδ0 hε0 hε1 hDc0 (by omega) hnN hn_pow hL_ge with
    ⟨_, hLHS_ge⟩
  have hDm : m ≤ D.card := by
    by_contra hlt_m; push Not at hlt_m
    rw [nullExpectedEdges_eq_zero_of_card_lt (p k) hlt_m, mul_zero] at hD_ineq; linarith
  have hn_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hD_pos : (0 : ℝ) < (D.card : ℝ) := Nat.cast_pos.mpr hDc0
  have hchp : (0 : ℝ) < ((n k).choose m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hmn)
  rcases hρ_k S hS with ⟨hμS_pos, _, hsq_bound⟩
  have hHet_D := hHk S hS D hDS hlt; rw [hS] at hHet_D
  have hHet_D' : nullExpectedEdges (p k) D * (n k : ℝ) ≤
      δ * (D.card : ℝ) * (((n k).choose m : ℝ) * edgeRate (p k) S) := by
    rw [← choose_mul_edgeRate_eq_nullExpectedEdges (p k) hDm]
    rw [← mul_div_mul_comm] at hHet_D
    have h1 := (div_le_iff₀ (by positivity)).mp hHet_D; linarith
  have hRHS := mul_le_mul_of_nonneg_left hHet_D' (sq_nonneg (ρ k S - 1))
  have hRHS2 := mul_le_mul_of_nonneg_left hsq_bound (mul_nonneg hδ0.le hD_pos.le)
  have : (ρ k S - 1) ^ 2 * nullExpectedEdges (p k) D * (n k : ℝ) ≤
      (D.card : ℝ) * (2 * δ * (1 - 2 * ε / 3) * log ((N k : ℝ) / (n k : ℝ))) * (n k : ℝ) := by
    linarith [show (ρ k S - 1) ^ 2 * (nullExpectedEdges (p k) D * (n k : ℝ)) =
        (ρ k S - 1) ^ 2 * nullExpectedEdges (p k) D * (n k : ℝ) by ring,
      show (ρ k S - 1) ^ 2 * (δ * (D.card : ℝ) * (((n k).choose m : ℝ) * edgeRate (p k) S)) =
        (δ * (D.card : ℝ)) * ((ρ k S - 1) ^ 2 * (((n k).choose m : ℝ) * edgeRate (p k) S)) by ring,
      show (δ * (D.card : ℝ)) * (2 * (1 - 2 * ε / 3) * (n k : ℝ) * log ((N k : ℝ) / (n k : ℝ))) =
        (D.card : ℝ) * (2 * δ * (1 - 2 * ε / 3) * log ((N k : ℝ) / (n k : ℝ))) * (n k : ℝ) by ring]
  linarith [hD_ineq, hLHS_ge, le_of_mul_le_mul_right this hn_pos]
private lemma log_two_ge_half : (1 : ℝ) / 2 ≤ log 2 := by
  have h := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
  rw [one_div, log_inv] at h; linarith
/-- **Uniform logarithmic ratio limits for dense-signal subsets $D \in E_S$**. -/
theorem lem3_log_ratio_tendsto {m : ℕ} {N : ℕ → ℕ} (p : ∀ k, Hyperedge m (N k) → unitInterval) (n :
    ℕ → ℕ) (ρ : ∀ k, Finset (Fin (N k)) → ℝ) {ε : ℝ} (hScen : (∃ δ γ, Scenario1 p n δ γ) ∨
    Scenario2 p n) (hSparse : SparsityCondition p n ρ) (hCond : IndistinguishabilityCondition p n ρ
    ε) : (∀ η > (0 : ℝ), ∀ᶠ k in atTop, ∀ S : Finset (Fin (N k)), S.card = n k → ∀ D ∈
    denseSignalSubsets (p k) (n k) ε (ρ k) S, (log ((n k : ℝ) / (D.card : ℝ)) / log ((N k : ℝ) / (n
    k : ℝ))) * max (log (ρ k S)) 1 ≤ η) ∧ (∀ M : ℝ, ∀ᶠ k in atTop, ∀ S : Finset (Fin (N k)), S.card
    = n k → M * log (ρ k S) ≤ log ((N k : ℝ) / (n k : ℝ))) := by
  rcases hScen with ⟨δ, γ, hScen1⟩ | hScen2
  · have hCard := lem3_card_ge_of_mem_denseSignalSubsets_scenario1 p n ρ hScen1 hCond
    have hL1 := log_div_eventually_ge_of_scenario (Or.inl ⟨δ, γ, hScen1⟩) 1
    have hρ_small : ∀ η > (0 : ℝ), ∀ᶠ k in atTop, ∀ S : Finset (Fin (N k)), S.card = n k → Real.log
      (ρ k S) ≤ η := fun η hη ↦ by
      filter_upwards [scenario1_rho_bounds p n ρ hScen1 hCond hη, hCond.2.2] with k hρ_k hIk S hS
      exact (log_le_sub_one_of_pos (zero_lt_one.trans_le (hIk S hS).1)).trans (hρ_k S hS).2.1
    rcases hScen1 with ⟨_, _, _, hγ_tend, _, _, ⟨_, _, hScale⟩, _, _⟩
    refine ⟨fun η hη ↦ ?_, fun M ↦ ?_⟩
    · filter_upwards [hScale, hCard, hρ_small 1 zero_lt_one,
        hγ_tend.eventually (Iic_mem_nhds hη)] with k ⟨_, hnN, _⟩ hCk hρ_k hγ_k S hS D hD
      have hn_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hNn_pos : 0 < (N k : ℝ) / (n k : ℝ) := div_pos (Nat.cast_pos.mpr (by omega)) hn_pos
      have hL_pos : 0 < log ((N k : ℝ) / (n k : ℝ)) := log_pos ((one_lt_div hn_pos).mpr
        (Nat.cast_lt.mpr hnN)); have hD_ge := hCk S hS D hD
      have hD_pos : (0 : ℝ) < (D.card : ℝ) := lt_of_lt_of_le (div_pos hn_pos (rpow_pos_of_pos
        hNn_pos _)) hD_ge
      have hdiv_le : (n k : ℝ) / (D.card : ℝ) ≤ ((N k : ℝ) / (n k : ℝ)) ^ (γ k) := by
        rw [div_le_iff₀ hD_pos]
        have := (div_le_iff₀ (rpow_pos_of_pos hNn_pos (γ k))).mp hD_ge; linarith
      have hlog_le : log ((n k : ℝ) / (D.card : ℝ)) ≤ γ k * log ((N k : ℝ) / (n k : ℝ)) := by
        rw [← log_rpow hNn_pos]; exact log_le_log (div_pos hn_pos hD_pos) hdiv_le
      rw [max_eq_right (hρ_k S hS), mul_one]; exact ((div_le_iff₀ hL_pos).mpr hlog_le).trans hγ_k
    · let M' : ℝ := max M 1; have hM'_pos : 0 < M' := lt_max_of_lt_right zero_lt_one
      filter_upwards [hCond.2.2, hρ_small (1 / M') (by positivity), hL1] with k hIk hρ_k ⟨_, _, _,
        h1L⟩ S hS
      calc M * log (ρ k S) ≤ M' * log (ρ k S) :=
          mul_le_mul_of_nonneg_right (le_max_left M 1) (log_nonneg (hIk S hS).1)
        _ ≤ M' * (1 / M') := mul_le_mul_of_nonneg_left (hρ_k S hS) hM'_pos.le
        _ = 1 := mul_one_div_cancel hM'_pos.ne'
        _ ≤ log ((N k : ℝ) / (n k : ℝ)) := h1L
  · rcases hScen2 with ⟨hm, hn_top, _, hScale, _, hSig⟩; rcases hCond with ⟨hε0, hε1, hInd⟩
    have hρ_inv_μ : ∀ᶠ k in atTop, ∀ S : Finset (Fin (N k)), S.card = n k → max (log (ρ k S)) 1 ≤ 1
      / edgeRate (p k) S := by
      filter_upwards [hScale, hInd, hSparse 1 zero_lt_one, hSig 1 zero_lt_one] with k ⟨hmn,
        _⟩ hIk hSpk hSgk S hS
      have hρ1 : 1 ≤ ρ k S := (hIk S hS).1; have hμ_pos : 0 < edgeRate (p k) S := (hSgk S hS).1
      have hchp : (0 : ℝ) < (S.card.choose m : ℝ) := by
        rw [hS]; exact Nat.cast_pos.mpr (Nat.choose_pos hmn)
      have hsum : (ρ k S) ^ 2 * nullExpectedEdges (p k) S ≤ (S.card.choose m : ℝ) := by
        rw [nullExpectedEdges_def, Finset.mul_sum]
        exact (Finset.sum_le_sum fun e he ↦ hSpk S hS e he).trans_eq
          (by rw [Finset.sum_const, card_subHyperedges, nsmul_eq_mul, mul_one])
      have hρ2_le : (ρ k S) ^ 2 ≤ 1 / edgeRate (p k) S := by
        rw [le_div_iff₀ hμ_pos]
        have hmul := (div_le_iff₀ hchp).mpr (by linarith : (ρ k S) ^ 2 * nullExpectedEdges (p k) S
          ≤ 1 * (S.card.choose m : ℝ)); rwa [mul_div_assoc, ← edgeRate_def] at hmul
      exact max_le (((log_le_sub_one_of_pos (zero_lt_one.trans_le hρ1)).trans
        (by nlinarith : ρ k S - 1 ≤ (ρ k S) ^ 2)).trans hρ2_le)
        ((one_le_div hμ_pos).mpr (edgeRate_le_one (p k) S))
    refine ⟨fun η hη ↦ ?_, fun M ↦ ?_⟩
    · filter_upwards [hScale, hρ_inv_μ, hSig η hη] with k ⟨_, hnN⟩ hρ_k hSgk S hS D hD
      have hDc0 := card_pos_of_mem_denseSignalSubsets (p k) (by omega) hD
      have hDS := (mem_denseSignalSubsets_iff (p k) (n k) ε (ρ k) S D |>.mp hD).1
      have hn_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hD_pos : (0 : ℝ) < (D.card : ℝ) := Nat.cast_pos.mpr hDc0
      have hL_pos : 0 < log ((N k : ℝ) / (n k : ℝ)) := log_pos ((one_lt_div hn_pos).mpr
        (Nat.cast_lt.mpr hnN))
      have hln0 : 0 ≤ log ((n k : ℝ) / (D.card : ℝ)) := log_nonneg ((one_le_div hD_pos).mpr
        (Nat.cast_le.mpr (hS ▸ Finset.card_le_card hDS)))
      have hln1 : log ((n k : ℝ) / (D.card : ℝ)) ≤ log (n k : ℝ) := log_le_log (div_pos hn_pos
        hD_pos) (div_le_self hn_pos.le (Nat.one_le_cast.mpr hDc0))
      calc (log ((n k : ℝ) / (D.card : ℝ)) / log ((N k : ℝ) / (n k : ℝ))) * max (log (ρ k S)) 1 ≤
          (log (n k : ℝ) / log ((N k : ℝ) / (n k : ℝ))) * (1 / edgeRate (p k) S) :=
          mul_le_mul (div_le_div_of_nonneg_right hln1 hL_pos.le) (hρ_k S hS)
            (by positivity) (div_nonneg (hln0.trans hln1) hL_pos.le)
        _ = log (n k : ℝ) / (edgeRate (p k) S * log ((N k : ℝ) / (n k : ℝ))) := by ring
        _ ≤ η := (hSgk S hS).2
    · let M' : ℝ := max M 1; have hM'_pos : 0 < M' := lt_max_of_lt_right zero_lt_one
      filter_upwards [hScale, hInd, hρ_inv_μ, hSig (1 / M') (by positivity),
        hn_top.eventually_ge_atTop 4] with k ⟨_, hnN⟩ hIk hρ_k hSgk hn4 S hS
      have hρ1 : 1 ≤ ρ k S := (hIk S hS).1; have hμ_pos : 0 < edgeRate (p k) S := (hSgk S hS).1
      have hn_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hL_pos : 0 < log ((N k : ℝ) / (n k : ℝ)) := log_pos ((one_lt_div hn_pos).mpr
        (Nat.cast_lt.mpr hnN))
      have hlog_n_ge1 : 1 ≤ log (n k : ℝ) := by
        have hlog4 : (1 : ℝ) ≤ log 4 := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, log_pow, Nat.cast_ofNat]
          linarith [log_two_ge_half]
        exact hlog4.trans (log_le_log (by norm_num) (by exact_mod_cast hn4))
      have h0 : log (ρ k S) ≤ 1 / edgeRate (p k) S := (le_max_left _ _).trans (hρ_k S hS)
      have h1 : log (ρ k S) * edgeRate (p k) S ≤ log (n k : ℝ) :=
        ((le_div_iff₀ hμ_pos).mp h0).trans hlog_n_ge1
      have h2 := (div_le_iff₀ (mul_pos hμ_pos hL_pos)).mp (hSgk S hS).2
      have h3 : M' * (log (ρ k S) * edgeRate (p k) S) ≤
          edgeRate (p k) S * log ((N k : ℝ) / (n k : ℝ)) :=
        (mul_le_mul_of_nonneg_left h1 hM'_pos.le).trans
          ((mul_le_mul_of_nonneg_left h2 hM'_pos.le).trans_eq
            (by field_simp [hM'_pos.ne']))
      have hM'L : M' * log (ρ k S) ≤ log ((N k : ℝ) / (n k : ℝ)) := by nlinarith
      exact (mul_le_mul_of_nonneg_right (le_max_left M 1) (log_nonneg hρ1)).trans hM'L
/-- The truncation exponent gap $c(S, D)$ for a planted set $S$ and subset $D \subseteq S$. -/
@[nolint defsWithUnderscore]
noncomputable def cTerm {m N : ℕ} (p : Hyperedge m N → unitInterval) (n : ℕ) (ε : ℝ) (ρ : Finset
    (Fin N) → ℝ) (S D : Finset (Fin N)) : ℝ := (1 - ε) * ((D.card.choose m : ℝ) / (D.card :
    ℝ)) * ρ S * edgeRate p D * klRate (zetaD p ε D / ρ S - 1) - log ((n : ℝ) / (D.card : ℝ))
/-- Definitional unfolding of `cTerm`. -/
theorem cTerm_def {m N : ℕ} (p : Hyperedge m N → unitInterval) (n : ℕ) (ε : ℝ) (ρ : Finset (Fin N)
    → ℝ) (S D : Finset (Fin N)) : cTerm p n ε ρ S D = (1 - ε) * ((D.card.choose m : ℝ) / (D.card :
    ℝ)) * ρ S * edgeRate p D * klRate (zetaD p ε D / ρ S - 1) - log ((n : ℝ) / (D.card : ℝ)) :=
    by rfl
/-- The truncation event $\Gamma_S$ bounding $A_D(\omega) \le \zeta_D \mathbb{E}_0[A_D]$. -/
@[nolint defsWithUnderscore]
def truncEvent {m N : ℕ} (p : Hyperedge m N → unitInterval) (n : ℕ) (ε : ℝ) (ρ : Finset (Fin N) →
    ℝ) (S : Finset (Fin N)) : Set (HypergraphSample m N) := {ω | ∀ D ∈ denseSignalSubsets p n ε ρ
    S, subEdgeCount D ω ≤ zetaD p ε D * nullExpectedEdges p D}
/-- Definitional unfolding of `truncEvent`. -/
theorem truncEvent_def {m N : ℕ} (p : Hyperedge m N → unitInterval) (n : ℕ) (ε : ℝ) (ρ : Finset
    (Fin N) → ℝ) (S : Finset (Fin N)) : truncEvent p n ε ρ S = {ω | ∀ D ∈ denseSignalSubsets p n ε
    ρ S, subEdgeCount D ω ≤ zetaD p ε D * nullExpectedEdges p D} := by rfl
/-- **Bennett upper tail bound for the complement of the truncation event $\Gamma_S$**. -/
theorem one_sub_plantedMeasure_real_truncEvent_le {m N : ℕ} (p : Hyperedge m N → unitInterval) (n :
    ℕ) (ε : ℝ) (ρ : Finset (Fin N) → ℝ) (S : Finset (Fin N)) (hρ0 : 0 ≤ ρ S) (hρ1 : ∀ e ∈
    subHyperedges m S, ρ S * (p e : ℝ) ≤ 1) (hζ : ∀ D ∈ denseSignalSubsets p n ε ρ S, ρ S ≤ zetaD p
    ε D) : 1 - (plantedMeasure p S (ρ S)).real (truncEvent p n ε ρ S) ≤ ∑ D ∈ denseSignalSubsets p
    n ε ρ S, rexp (-ρ S * nullExpectedEdges p D * klRate (zetaD p ε D / ρ S - 1)) := by
  rw [← probReal_compl_eq_one_sub MeasurableSet.of_discrete]
  have hcompl : (truncEvent p n ε ρ S)ᶜ = ⋃ D ∈ denseSignalSubsets p n ε ρ S, {ω : HypergraphSample
    m N | zetaD p ε D * nullExpectedEdges p D < subEdgeCount D ω} := by
    ext ω; simp only [truncEvent, mem_compl_iff, mem_ofPred_eq, mem_iUnion, exists_prop,
      not_forall, not_le]
  rw [hcompl]
  refine (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun D hD ↦ ?_)
  by_cases hpos : 0 < ρ S * nullExpectedEdges p D
  · have hDS : D ⊆ S := (mem_denseSignalSubsets_iff p n ε ρ S D |>.mp hD).1
    have hρ_pos : 0 < ρ S := by
      by_contra hle; push Not at hle; have h0 : ρ S = 0 := le_antisymm hle hρ0; simp [h0] at hpos
    have hu : 0 ≤ zetaD p ε D / ρ S - 1 := (by rw [sub_nonneg, one_le_div hρ_pos]; exact hζ D hD)
    have hsub : {ω : HypergraphSample m N | zetaD p ε D * nullExpectedEdges p D < subEdgeCount D ω}
      ⊆ {ω : HypergraphSample m N | (1 + (zetaD p ε D / ρ S - 1)) * (ρ S * nullExpectedEdges p D) ≤
      ∑ e ∈ subHyperedges m D, (ω e : ℝ)} := by
      intro ω hω; simp only [mem_ofPred_eq, subEdgeCount_def] at hω ⊢
      have heq : (1 + (zetaD p ε D / ρ S - 1)) * (ρ S * nullExpectedEdges p D) = zetaD p ε D *
        nullExpectedEdges p D := (by rw [add_sub_cancel]; field_simp [hρ_pos.ne']); linarith
    have hsum_int : ∑ e ∈ subHyperedges m D, ∫ ω : HypergraphSample m N, (ω e : ℝ) ∂(plantedMeasure
      p S (ρ S)) = ρ S * nullExpectedEdges p D := by
      rw [← integral_finsetSum _ (fun e _ ↦ integrable_plantedMeasure p S (ρ S) _)]
      simp_rw [← subEdgeCount_def]
      exact integral_subEdgeCount_plantedMeasure_of_subset p hDS hρ0 hρ1
    have hIcc : ∀ e ∈ subHyperedges m D, ∀ᵐ ω ∂(plantedMeasure p S (ρ S)), (ω e : ℝ) ∈ Icc (0 : ℝ)
      1 := fun e _ ↦ by
      rw [ae_iff]
      have hpre : {ω : HypergraphSample m N | (ω e : ℝ) ∉ Icc (0 : ℝ) 1} = (fun ω :
        HypergraphSample m N ↦ ω e) ⁻¹' ({0, 1} : Set ℕ)ᶜ := (by ext ω; simp; omega)
      rw [hpre, ← Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
        (hasLaw_eval_plantedMeasure p S (ρ S) e).map_eq]
      exact bernoulliMeasure_apply_of_notMem_of_notMem _ MeasurableSet.of_discrete (by simp) (by
        simp)
    have hben := (iIndepFun_cast_eval_plantedMeasure p S (ρ
      S)).measureReal_sum_ge_one_add_mul_le_exp_bennettRate (s := subHyperedges m D) (fun _ _ ↦
      Measurable.of_discrete.aemeasurable) hIcc hu
    rw [hsum_int, ← klRate_def, ← neg_mul] at hben; exact (measureReal_mono hsub).trans hben
  · push Not at hpos
    have h0 : ρ S * nullExpectedEdges p D = 0 := le_antisymm hpos (mul_nonneg hρ0
      (nullExpectedEdges_nonneg p D))
    have hexp0 : -ρ S * nullExpectedEdges p D * klRate (zetaD p ε D / ρ S - 1) = 0 := by
      calc -ρ S * nullExpectedEdges p D * klRate (zetaD p ε D / ρ S - 1) =
          -(ρ S * nullExpectedEdges p D) * klRate (zetaD p ε D / ρ S - 1) := by ring
        _ = 0 := (by rw [h0, neg_zero, zero_mul])
    rw [hexp0, exp_zero, ← probReal_univ (μ := plantedMeasure p S (ρ S))]
    exact measureReal_mono (subset_univ _)
private lemma klRate_div_sub_one_lower_bound {ρ ζ δ : ℝ} (hρ : 1 ≤ ρ) (hζ : 1 < ζ) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (hratio : klRate (ρ - 1) ≤ (1 - δ) * klRate (ζ - 1)) : ρ ≤ ζ ∧ (δ ^ 2 / (102400 *
    max (log ρ) 1)) * klRate (ζ - 1) ≤ ρ * klRate (ζ / ρ - 1) := by
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ; have hζ_pos : 0 < ζ := zero_lt_one.trans hζ
  have hkζp : 0 < klRate (ζ - 1) := klRate_pos (sub_pos.mpr hζ)
  have hρ_lt_ζ : ρ < ζ := by
    by_contra hge; push Not at hge
    have hmono := monotoneOn_klRate_Ici (sub_nonneg.mpr hζ.le) (sub_nonneg.mpr hρ) (by linarith)
    linarith [mul_lt_of_lt_one_left hkζp (by linarith : 1 - δ < 1)]
  refine ⟨hρ_lt_ζ.le, ?_⟩
  have hdiff_ge : δ * klRate (ζ - 1) ≤ (ζ - ρ) * log ζ := by
    have h1 : log (ζ / ρ) ≤ ζ / ρ - 1 := log_le_sub_one_of_pos (div_pos hζ_pos hρ_pos)
    rw [log_div hζ_pos.ne' hρ_pos.ne'] at h1
    have h2 : ρ * (log ζ - log ρ) ≤ ζ - ρ :=
      (mul_le_mul_of_nonneg_left h1 hρ_pos.le).trans_eq (by field_simp [hρ_pos.ne'])
    have h4 : klRate (ζ - 1) - klRate (ρ - 1) ≤ (ζ - ρ) * log ζ := by
      rw [klRate_apply, klRate_apply, sub_add_cancel, sub_add_cancel]; nlinarith
    linarith
  have hbd : (ζ - ρ) ^ 2 / (2 * ζ) ≤ ρ * klRate (ζ / ρ - 1) := by
    have hu : 0 ≤ ζ / ρ - 1 := sub_nonneg.mpr ((one_le_div hρ_pos).mpr hρ_lt_ζ.le)
    rw [show (ζ - ρ) ^ 2 / (2 * ζ) = ρ * ((ζ / ρ - 1) ^ 2 / (2 * (ζ / ρ))) by
      field_simp [hρ_pos.ne', hζ_pos.ne']]
    exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (by linarith)) hρ_pos.le).trans (mul_le_mul_of_nonneg_left (bernstein_rate_le_klRate hu)
        hρ_pos.le)
  have hm1 : 1 ≤ max (log ρ) 1 := le_max_right _ _; have hlζp : 0 < log ζ := log_pos hζ
  by_cases hζ256 : ζ ≤ 256
  · have hlog_le : (ζ - ρ) * log ζ ≤ (ζ - ρ) * (ζ - 1) :=
      mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hζ_pos) (by linarith)
    have h200 : (ζ - 1) ^ 2 ≤ klRate (ζ - 1) * 200 :=
      (div_le_iff₀ (by norm_num : (0 : ℝ) < 200)).mp
        ((div_le_div_of_nonneg_left (sq_nonneg (ζ - 1)) (by positivity) (by linarith)).trans
          (bernstein_rate_le_klRate (sub_nonneg.mpr hζ.le)))
    have hsq3 : δ ^ 2 / 200 * klRate (ζ - 1) ≤ (ζ - ρ) ^ 2 :=
      le_of_mul_le_mul_right (by
        have hsq1 := pow_le_pow_left₀ (by positivity) (hdiff_ge.trans hlog_le) 2
        have : (ζ - 1) ^ 2 / 200 * klRate (ζ - 1) ≤ klRate (ζ - 1) ^ 2 := by nlinarith [h200, hkζp]
        nlinarith [sq_pos_of_pos hδ0]) (sq_pos_of_pos (sub_pos.mpr hζ))
    have hdiv512 : (δ ^ 2 / 102400) * klRate (ζ - 1) ≤ (ζ - ρ) ^ 2 / (2 * ζ) :=
      (by linarith [div_le_div_of_nonneg_right hsq3 (by norm_num : (0 : ℝ) ≤ 512)] :
        (δ ^ 2 / 102400) * klRate (ζ - 1) ≤ (ζ - ρ) ^ 2 / 512).trans
        (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith))
    exact ((mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) (by norm_num)
      (by linarith)) hkζp.le).trans hdiv512).trans hbd
  · push Not at hζ256
    have hlζ4 : 4 ≤ log ζ :=
      (by rw [show (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ) by norm_num, log_pow, Nat.cast_ofNat]
          linarith [log_two_ge_half] : (4 : ℝ) ≤ log 256).trans
        (log_le_log (by norm_num) hζ256.le)
    by_cases hζ_ρ2 : ζ ≤ ρ ^ 2
    · have hkl_ge : (3 / 4) * (ζ * log ζ) ≤ klRate (ζ - 1) := by
        rw [klRate_apply, sub_add_cancel]; nlinarith [hζ256, hlζ4]
      have hζsg : (3 / 4) * δ * ζ ≤ ζ - ρ :=
        le_of_mul_le_mul_right (by nlinarith [mul_le_mul_of_nonneg_left hkl_ge hδ0.le, hdiff_ge])
          hlζp
      have hprod := mul_le_mul hζsg hdiff_ge (by positivity) (by linarith)
      have hdl : (3 * δ ^ 2 / (8 * log ζ)) * klRate (ζ - 1) ≤ (ζ - ρ) ^ 2 / (2 * ζ) := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      have hl2m : log ζ ≤ 2 * max (log ρ) 1 := by
        have h1 : log ζ ≤ log (ρ ^ (2 : ℕ)) := log_le_log hζ_pos hζ_ρ2
        rw [log_pow, Nat.cast_ofNat] at h1; linarith [le_max_left (log ρ) 1]
      exact ((mul_le_mul_of_nonneg_right ((div_le_div_iff₀ (by positivity) (by positivity)).mpr
        (by nlinarith [sq_pos_of_pos hδ0, hm1])) hkζp.le).trans hdl).trans hbd
    · push Not at hζ_ρ2
      have hlρl : log ρ ≤ (1 / 2) * log ζ := by
        have h1 : log (ρ ^ (2 : ℕ)) ≤ log ζ := log_le_log (sq_pos_of_pos hρ_pos) hζ_ρ2.le
        rw [log_pow, Nat.cast_ofNat] at h1; linarith
      have hkl_le : klRate (ζ - 1) ≤ ζ * log ζ := (by rw [klRate_apply, sub_add_cancel]; linarith)
      have hrhs_ge : (1 / 4) * (ζ * log ζ) ≤ ρ * klRate (ζ / ρ - 1) := by
        have hid : ρ * klRate (ζ / ρ - 1) = ζ * (log ζ - log ρ) - ζ + ρ := by
          rw [klRate_apply, sub_add_cancel, log_div hζ_pos.ne' hρ_pos.ne']
          field_simp [hρ_pos.ne']; ring
        rw [hid]; nlinarith [hζ256, hlζ4, hlρl, hρ]
      have hcmp : (δ ^ 2 / (102400 * max (log ρ) 1)) * klRate (ζ - 1) ≤ (1 / 4) * klRate (ζ - 1) :=
        mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr
          (by nlinarith [hδ0, hδ1, hm1])) hkζp.le
      exact (hcmp.trans (mul_le_mul_of_nonneg_left hkl_le (by norm_num))).trans hrhs_ge
private lemma lem2_cTerm_and_bounds_tendsto {m : ℕ} {N : ℕ → ℕ} (p : ∀ k, Hyperedge m (N k) →
    unitInterval) (n : ℕ → ℕ) (ρ : ∀ k, Finset (Fin (N k)) → ℝ) {ε : ℝ} (hScen : (∃ δ γ, Scenario1
    p n δ γ) ∨ Scenario2 p n) (hSparse : SparsityCondition p n ρ) (hCond :
    IndistinguishabilityCondition p n ρ ε) (M : ℝ) : ∀ᶠ k in atTop, ∀ S : Finset (Fin (N k)),
    S.card = n k → ∀ D ∈ denseSignalSubsets (p k) (n k) ε (ρ k) S, m ≤ D.card ∧ ρ k S ≤ zetaD (p k)
    ε D ∧ M ≤ cTerm (p k) (n k) ε (ρ k) S D := by
  rcases lem3_log_ratio_tendsto p n ρ hScen hSparse hCond with ⟨hRat1, hRat2⟩
  rcases hCond with ⟨hε0, hε1, hInd⟩; let α : ℝ := ((1 - ε) / (1 + ε)) * (ε ^ 4 / 102400)
  have hα_pos : 0 < α := (by dsimp only [α]; positivity)
  let M' : ℝ := max M 1; have hM'_pos : 0 < M' := lt_max_of_lt_right zero_lt_one
  let K : ℝ := max (2 * M' / α) 16; have hK_pos : 0 < K := lt_max_of_lt_right (by norm_num)
  filter_upwards [log_div_eventually_ge_of_scenario hScen K, hInd, hRat1 (α / 2) (by positivity),
    hRat1 (1 / 4) (by norm_num), hRat2 K] with k ⟨hm, hmn, hnN, hL_k⟩ hIk hR1k hRq hR2k S hS D hD
  have hDc0 := card_pos_of_mem_denseSignalSubsets (p k) (by omega) hD
  rcases mem_denseSignalSubsets_iff (p k) (n k) ε (ρ k) S D |>.mp hD with ⟨hDS, hD_ineq⟩
  rcases hIk S hS with ⟨hρ1, hCond_D⟩; have hD_le_n : D.card ≤ n k := hS ▸ Finset.card_le_card hDS
  have hD_pos : (0 : ℝ) < (D.card : ℝ) := Nat.cast_pos.mpr hDc0
  have hn_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < (N k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL_pos : 0 < log ((N k : ℝ) / (n k : ℝ)) := lt_of_lt_of_le hK_pos hL_k
  have hlNDg : log ((N k : ℝ) / (n k : ℝ)) ≤ log ((N k : ℝ) / (D.card : ℝ)) := log_le_log (div_pos
    hN_pos hn_pos) (div_le_div_of_nonneg_left hN_pos.le hD_pos (Nat.cast_le.mpr hD_le_n))
  have hE_pos : 0 < nullExpectedEdges (p k) D := by
    by_contra hle; push Not at hle
    have hE0 : nullExpectedEdges (p k) D = 0 := le_antisymm hle (nullExpectedEdges_nonneg (p k) D)
    rw [hE0, mul_zero] at hD_ineq; have hrat_D := hRq S hS D hD
    have hln0 : 0 ≤ log ((n k : ℝ) / (D.card : ℝ)) := log_nonneg ((one_le_div hD_pos).mpr
      (Nat.cast_le.mpr hD_le_n))
    have hln1 : log ((n k : ℝ) / (D.card : ℝ)) ≤ (1 / 4) * log ((N k : ℝ) / (n k : ℝ)) :=
      (div_le_iff₀ hL_pos).mp ((le_mul_of_one_le_right (div_nonneg hln0 hL_pos.le)
        (le_max_right _ _)).trans hrat_D)
    have hlND : log ((N k : ℝ) * (D.card : ℝ) / ((n k : ℝ) ^ 2)) = log ((N k : ℝ) / (n k : ℝ)) -
      log ((n k : ℝ) / (D.card : ℝ)) := by
      rw [← log_div (div_pos hN_pos hn_pos).ne' (div_pos hn_pos hD_pos).ne']
      congr 1; field_simp [hn_pos.ne', hD_pos.ne']
    have hlLl : log (log ((N k : ℝ) / (n k : ℝ))) ≤ (1 / 2) * log ((N k : ℝ) / (n k : ℝ)) :=
      log_le_mul_of_ge (by norm_num) (by have := le_max_right (2 * M' / α) 16; linarith)
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - ε / 2) hD_pos.le]
  have hDm : m ≤ D.card := by
    by_contra hlt_m; push Not at hlt_m; linarith [nullExpectedEdges_eq_zero_of_card_lt (p k) hlt_m]
  have hspec := zetaD_spec (p k) hε0 hE_pos hDc0
  have hkζp : 0 < klRate (zetaD (p k) ε D - 1) := by
    by_contra hle; push Not at hle
    have h0 : klRate (zetaD (p k) ε D - 1) = 0 := le_antisymm hle (klRate_nonneg (sub_nonneg.mpr
      (one_le_zetaD (p k) ε D)))
    rw [h0, mul_zero] at hspec; linarith [mul_pos hD_pos (lt_of_lt_of_le hL_pos hlNDg)]
  have hζ_gt1 : 1 < zetaD (p k) ε D := by
    rcases eq_or_lt_of_le (one_le_zetaD (p k) ε D) with heq | hlt
    · rw [← heq, sub_self, klRate_zero] at hkζp; exact False.elim (lt_irrefl 0 hkζp)
    · exact hlt
  have hED_eq := choose_mul_edgeRate_eq_nullExpectedEdges (p k) hDm; have hCond_D' := hCond_D D hDS
  have hklr : klRate (ρ k S - 1) ≤ (1 - ε ^ 2) * klRate (zetaD (p k) ε D - 1) := by
    have hlNDp : 0 < log ((N k : ℝ) / (D.card : ℝ)) := lt_of_lt_of_le hL_pos hlNDg
    have h1 := mul_le_mul_of_nonneg_right hCond_D' (mul_pos hD_pos hlNDp).le
    have hsimp : ((D.card.choose m : ℝ) / (D.card : ℝ)) * (edgeRate (p k) D * klRate (ρ k S - 1) /
      log ((N k : ℝ) / (D.card : ℝ))) * ((D.card : ℝ) * log ((N k : ℝ) / (D.card : ℝ))) =
      nullExpectedEdges (p k) D * klRate (ρ k S - 1) := by
      rw [← hED_eq]; field_simp [hD_pos.ne', hlNDp.ne']
    rw [hsimp, ← hspec] at h1
    exact le_of_mul_le_mul_left (by nlinarith) hE_pos
  rcases klRate_div_sub_one_lower_bound hρ1 hζ_gt1 (sq_pos_of_pos hε0)
    (pow_lt_one₀ hε0.le hε1 two_ne_zero) hklr with ⟨hρ_le_ζ, hbreg⟩
  have hfg : (α / max (log (ρ k S)) 1) * log ((N k : ℝ) / (n k : ℝ)) ≤ (1 - ε) * ((D.card.choose m
    : ℝ) / (D.card : ℝ)) * ρ k S * edgeRate (p k) D * klRate (zetaD (p k) ε D / ρ k S - 1) := by
    have hmul := mul_le_mul_of_nonneg_left hbreg (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - ε)
      (div_nonneg hE_pos.le hD_pos.le))
    have hrhs_eq : (1 - ε) * (nullExpectedEdges (p k) D / (D.card : ℝ)) * (ρ k S * klRate (zetaD (p
      k) ε D / ρ k S - 1)) = (1 - ε) * ((D.card.choose m : ℝ) / (D.card : ℝ)) * ρ k S * edgeRate (p
      k) D * klRate (zetaD (p k) ε D / ρ k S - 1) := (by rw [← hED_eq]; ring)
    have hlhs_eq : (1 - ε) * (nullExpectedEdges (p k) D / (D.card : ℝ)) * (((ε ^ 2) ^ 2 / (102400 *
      max (log (ρ k S)) 1)) * klRate (zetaD (p k) ε D - 1)) = (α / max (log (ρ k S)) 1) * (((1 + ε)
      * nullExpectedEdges (p k) D * klRate (zetaD (p k) ε D - 1)) / (D.card : ℝ)) := by
      dsimp only [α]; have h1ε : (1 : ℝ) + ε ≠ 0 := (by linarith); field_simp [h1ε, hD_pos.ne']
    rw [hrhs_eq, hlhs_eq, hspec, mul_div_cancel_left₀ _ hD_pos.ne'] at hmul
    exact (mul_le_mul_of_nonneg_left hlNDg (by positivity)).trans hmul
  have hmax_pos : 0 < max (log (ρ k S)) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hln1 : log ((n k : ℝ) / (D.card : ℝ)) ≤ ((α / 2) / max (log (ρ k S)) 1) * log ((N k : ℝ) /
    (n k : ℝ)) := by
    have h1 := (le_div_iff₀ hmax_pos).mpr (hR1k S hS D hD); have h2 := (div_le_iff₀ hL_pos).mp h1
    linarith [show α / 2 / max (log (ρ k S)) 1 * log ((N k : ℝ) / (n k : ℝ)) = ((α / 2) / max (log
      (ρ k S)) 1) * log ((N k : ℝ) / (n k : ℝ)) by ring]
  have hLm : 2 * M' / α ≤ log ((N k : ℝ) / (n k : ℝ)) / max (log (ρ k S)) 1 := by
    refine (le_max_left (2 * M' / α) 16).trans ?_
    rw [le_div_iff₀ hmax_pos, mul_max_of_nonneg _ _ hK_pos.le]
    exact max_le (hR2k S hS) (by linarith [hL_k])
  refine ⟨hDm, hρ_le_ζ, ?_⟩; rw [cTerm_def]
  have hM'_le : M' ≤ ((α / 2) / max (log (ρ k S)) 1) * log ((N k : ℝ) / (n k : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left hLm (by positivity : 0 ≤ α / 2)
    have h2 : (α / 2) * (2 * M' / α) = M' := (by field_simp [hα_pos.ne'])
    linarith [show (α / 2) * (log ((N k : ℝ) / (n k : ℝ)) / max (log (ρ k S)) 1) = ((α / 2) / max
      (log (ρ k S)) 1) * log ((N k : ℝ) / (n k : ℝ)) by ring]
  linarith [le_max_left M 1, hfg, hln1, hM'_le, show (α / max (log (ρ k S)) 1) * log ((N k : ℝ) /
    (n k : ℝ)) - ((α / 2) / max (log (ρ k S)) 1) * log ((N k : ℝ) / (n k : ℝ)) = ((α / 2) / max
    (log (ρ k S)) 1) * log ((N k : ℝ) / (n k : ℝ)) by ring]
/-- **Uniform divergence of the truncation exponent gap $c(S, D) \to \infty$ on $E_S$**. -/
theorem lem2_cTerm_tendsto_atTop {m : ℕ} {N : ℕ → ℕ} (p : ∀ k, Hyperedge m (N k) → unitInterval) (n
    : ℕ → ℕ) (ρ : ∀ k, Finset (Fin (N k)) → ℝ) {ε : ℝ} (hScen : (∃ δ γ, Scenario1 p n δ γ) ∨
    Scenario2 p n) (hSparse : SparsityCondition p n ρ) (hCond : IndistinguishabilityCondition p n ρ
    ε) (M : ℝ) : ∀ᶠ k in atTop, ∀ S : Finset (Fin (N k)), S.card = n k → ∀ D ∈ denseSignalSubsets
    (p k) (n k) ε (ρ k) S, M ≤ cTerm (p k) (n k) ε (ρ k) S D := by
  filter_upwards [lem2_cTerm_and_bounds_tendsto p n ρ hScen hSparse hCond M] with k hk S hS D hD
  exact (hk S hS D hD).2.2

/-- Uniform bounds on $D \in E_S$ under Theorem 2.1 hypotheses: eventually $|D| \ge m$,
$\mathbb{E}_0[A_D] > 0$, $\rho_S \le \zeta_D \le \rho_S^2$, and $M \le c(S, D)$. -/
lemma eventually_denseSignal_bounds {m : ℕ} {N : ℕ → ℕ}
    (p : ∀ k, Hyperedge m (N k) → unitInterval) (n : ℕ → ℕ)
    (ρ : ∀ k, Finset (Fin (N k)) → ℝ) {ε : ℝ}
    (hScen : (∃ δ γ, Scenario1 p n δ γ) ∨ Scenario2 p n)
    (hSparse : SparsityCondition p n ρ)
    (hCond : IndistinguishabilityCondition p n ρ ε) (M : ℝ) :
    ∀ᶠ k in atTop, ∀ S : Finset (Fin (N k)), S.card = n k →
      ∀ D ∈ denseSignalSubsets (p k) (n k) ε (ρ k) S,
        m ≤ D.card ∧ 0 < nullExpectedEdges (p k) D ∧ ρ k S ≤ zetaD (p k) ε D ∧
          zetaD (p k) ε D ≤ (ρ k S) ^ 2 ∧ M ≤ cTerm (p k) (n k) ε (ρ k) S D := by
  rcases lem3_log_ratio_tendsto p n ρ hScen hSparse hCond with ⟨hRat1, _⟩
  have hCond' := hCond
  rw [indistinguishabilityCondition_iff] at hCond'
  rcases hCond' with ⟨hε0, hε1, hInd⟩
  filter_upwards [log_div_eventually_ge_of_scenario hScen 64, hInd,
    hRat1 (1 / 8) (by norm_num),
    lem2_cTerm_tendsto_atTop p n ρ hScen hSparse hCond M] with k
    ⟨hm, hmn, hnN, hL64⟩ hIk hR1k hL2k S hS D hD
  have hM_c := hL2k S hS D hD
  rcases mem_denseSignalSubsets_iff (p k) (n k) ε (ρ k) S D |>.mp hD with ⟨hDS, hD_ineq⟩
  rcases hIk S hS with ⟨hρ1, hCond_D⟩
  have hD0 : 0 < D.card := by
    by_contra h0
    have hD_zero : D.card = 0 := by omega
    rw [nullExpectedEdges_eq_zero_of_card_lt (p k) (D := D) (by omega),
      hD_zero, Nat.cast_zero, mul_zero, zero_mul, mul_zero] at hD_ineq
    exact lt_irrefl 0 hD_ineq
  have hD_le_n : D.card ≤ n k := hS ▸ Finset.card_le_card hDS
  have hD_pos : (0 : ℝ) < (D.card : ℝ) := Nat.cast_pos.mpr hD0
  have hn_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < (N k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL_pos : 0 < log ((N k : ℝ) / (n k : ℝ)) := lt_of_lt_of_le (by norm_num) hL64
  have hlND_ge : log ((N k : ℝ) / (n k : ℝ)) ≤ log ((N k : ℝ) / (D.card : ℝ)) :=
    log_le_log (div_pos hN_pos hn_pos)
      (div_le_div_of_nonneg_left hN_pos.le hD_pos (Nat.cast_le.mpr hD_le_n))
  have hln_le : log ((n k : ℝ) / (D.card : ℝ)) ≤
      (1 / 8) * log ((N k : ℝ) / (n k : ℝ)) := by
    have hln0 : 0 ≤ log ((n k : ℝ) / (D.card : ℝ)) :=
      log_nonneg ((one_le_div hD_pos).mpr (Nat.cast_le.mpr hD_le_n))
    have h1 := (le_mul_of_one_le_right (div_nonneg hln0 hL_pos.le)
      (le_max_right _ _)).trans (hR1k S hS D hD)
    exact (div_le_iff₀ hL_pos).mp h1
  have hlLl : log (log ((N k : ℝ) / (n k : ℝ))) ≤
      (1 / 4) * log ((N k : ℝ) / (n k : ℝ)) :=
    log_le_mul_of_ge (by norm_num) (by linarith)
  have hlog_split :
      log ((N k : ℝ) * (D.card : ℝ) / ((n k : ℝ) ^ 2)) =
        log ((N k : ℝ) / (D.card : ℝ)) - 2 * log ((n k : ℝ) / (D.card : ℝ)) := by
    have h2log : 2 * log ((n k : ℝ) / (D.card : ℝ)) =
        log (((n k : ℝ) / (D.card : ℝ)) ^ (2 : ℕ)) := by
      rw [log_pow, Nat.cast_ofNat]
    rw [h2log, ← log_div (div_pos hN_pos hD_pos).ne'
      (sq_pos_of_pos (div_pos hn_pos hD_pos)).ne']
    congr 1; field_simp [hD_pos.ne', hn_pos.ne']
  have hlog_ge :
      (1 / 2) * log ((N k : ℝ) / (D.card : ℝ)) ≤
        log ((N k : ℝ) * (D.card : ℝ) / ((n k : ℝ) ^ 2)) -
          log (log ((N k : ℝ) / (n k : ℝ))) := by
    linarith
  have hLHS_pos :
      0 < (1 - ε / 2) * (D.card : ℝ) *
        (log ((N k : ℝ) * (D.card : ℝ) / ((n k : ℝ) ^ 2)) -
          log (log ((N k : ℝ) / (n k : ℝ)))) := by
    have h1 : 0 < (1 - ε / 2) * (D.card : ℝ) := mul_pos (by linarith) hD_pos
    have h2 : 0 < log ((N k : ℝ) * (D.card : ℝ) / ((n k : ℝ) ^ 2)) -
        log (log ((N k : ℝ) / (n k : ℝ))) := by
      linarith [lt_of_lt_of_le hL_pos hlND_ge, hlog_ge]
    exact mul_pos h1 h2
  have hE_pos : 0 < nullExpectedEdges (p k) D := by
    by_contra hle; push Not at hle
    have hE0 : nullExpectedEdges (p k) D = 0 :=
      le_antisymm hle (nullExpectedEdges_nonneg (p k) D)
    rw [hE0, mul_zero] at hD_ineq; linarith
  have hDm : m ≤ D.card := by
    by_contra hlt_m; push Not at hlt_m
    linarith [nullExpectedEdges_eq_zero_of_card_lt (p k) hlt_m]
  have hspec := zetaD_spec (p k) hε0 hE_pos hD0
  have hED_eq := choose_mul_edgeRate_eq_nullExpectedEdges (p k) hDm
  have hρ_le_ζ : ρ k S ≤ zetaD (p k) ε D := by
    have hlNDp : 0 < log ((N k : ℝ) / (D.card : ℝ)) := lt_of_lt_of_le hL_pos hlND_ge
    have h1 := mul_le_mul_of_nonneg_right (hCond_D D hDS) (mul_pos hD_pos hlNDp).le
    have hsimp :
        ((D.card.choose m : ℝ) / (D.card : ℝ)) *
          (edgeRate (p k) D * klRate (ρ k S - 1) / log ((N k : ℝ) / (D.card : ℝ))) *
          ((D.card : ℝ) * log ((N k : ℝ) / (D.card : ℝ))) =
          nullExpectedEdges (p k) D * klRate (ρ k S - 1) := by
      rw [← hED_eq]; field_simp [hD_pos.ne', hlNDp.ne']
    rw [hsimp, ← hspec] at h1
    have hkl_ζ_nn : 0 ≤ klRate (zetaD (p k) ε D - 1) :=
      klRate_nonneg (sub_nonneg.mpr (one_le_zetaD (p k) ε D))
    have hε2_nn : 0 ≤ ε ^ 2 * (nullExpectedEdges (p k) D * klRate (zetaD (p k) ε D - 1)) :=
      mul_nonneg (sq_nonneg ε) (mul_nonneg hE_pos.le hkl_ζ_nn)
    have hmul_le : nullExpectedEdges (p k) D * klRate (ρ k S - 1) ≤
        nullExpectedEdges (p k) D * klRate (zetaD (p k) ε D - 1) := by linarith
    have hkl_le := le_of_mul_le_mul_left hmul_le hE_pos
    by_contra hgt; push Not at hgt
    have hlt := strictMonoOn_klRate_Ici (sub_nonneg.mpr (one_le_zetaD (p k) ε D))
      (sub_nonneg.mpr hρ1) (by linarith)
    linarith
  have hζ_le_ρ2 : zetaD (p k) ε D ≤ (ρ k S) ^ 2 := by
    have h1 :
        (1 - ε / 2) * (1 / 2) * ((1 + ε) * nullExpectedEdges (p k) D *
          klRate (zetaD (p k) ε D - 1)) ≤ (ρ k S - 1) ^ 2 * nullExpectedEdges (p k) D := by
      rw [hspec]
      calc
        (1 - ε / 2) * (1 / 2) * ((D.card : ℝ) * log ((N k : ℝ) / (D.card : ℝ))) =
            (1 - ε / 2) * (D.card : ℝ) * ((1 / 2) * log ((N k : ℝ) / (D.card : ℝ))) := by ring
        _ ≤ (1 - ε / 2) * (D.card : ℝ) *
              (log ((N k : ℝ) * (D.card : ℝ) / ((n k : ℝ) ^ 2)) -
                log (log ((N k : ℝ) / (n k : ℝ)))) :=
          mul_le_mul_of_nonneg_left hlog_ge (mul_nonneg (by linarith) hD_pos.le)
        _ ≤ (ρ k S - 1) ^ 2 * nullExpectedEdges (p k) D := hD_ineq.le
    have hkl_nn : 0 ≤ klRate (zetaD (p k) ε D - 1) :=
      klRate_nonneg (sub_nonneg.mpr (one_le_zetaD (p k) ε D))
    have hdiff_nn : 0 ≤ (1 / 4) * (ε * (1 - ε)) *
        (nullExpectedEdges (p k) D * klRate (zetaD (p k) ε D - 1)) :=
      mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg hε0.le (by linarith)))
        (mul_nonneg hE_pos.le hkl_nn)
    have h2 : (1 / 2) * klRate (zetaD (p k) ε D - 1) * nullExpectedEdges (p k) D ≤
        (ρ k S - 1) ^ 2 * nullExpectedEdges (p k) D := by linarith
    have h3 := le_of_mul_le_mul_right h2 hE_pos
    have h4 : klRate (zetaD (p k) ε D - 1) ≤ klRate ((ρ k S) ^ 2 - 1) := by
      have hdom := two_mul_sq_le_klRate_sq_sub_one (sub_nonneg.mpr hρ1)
      rw [show 1 + (ρ k S - 1) = ρ k S by ring] at hdom; linarith
    by_contra hgt; push Not at hgt
    have hlt := strictMonoOn_klRate_Ici (by nlinarith : 0 ≤ (ρ k S) ^ 2 - 1)
      (sub_nonneg.mpr (one_le_zetaD (p k) ε D)) (by linarith)
    linarith
  exact ⟨hDm, hE_pos, hρ_le_ζ, hζ_le_ρ2, hM_c⟩

private lemma klRate_sq_sub_one_sub_two_sq_ge_half_cube {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 / 2 : ℝ) * t ^ 3 ≤ klRate ((1 + t) ^ 2 - 1) - 2 * t ^ 2 := by
  let g : ℝ → ℝ := fun s ↦ klRate ((1 + s) ^ 2 - 1) - 2 * s ^ 2 - (1 / 2 : ℝ) * s ^ 3
  have hg_deriv : ∀ s ∈ Icc (0 : ℝ) t,
      HasDerivAt g (4 * klRate s - (3 / 2 : ℝ) * s ^ 2) s := by
    intro s hs
    have h1s : 0 < 1 + s := by linarith [hs.1]
    have hsq_gt : -1 < (1 + s) ^ 2 - 1 := by
      have : 0 < (1 + s) ^ 2 := sq_pos_of_pos h1s; linarith
    have hinner : HasDerivAt (fun u : ℝ ↦ (1 + u) ^ 2 - 1) (2 * (1 + s)) s := by
      have h1 : HasDerivAt (fun u : ℝ ↦ 1 + u) 1 s := by
        simpa using (hasDerivAt_id s).const_add 1
      convert (h1.pow 2).sub_const 1 using 1; ring
    have hcomp : HasDerivAt (fun u : ℝ ↦ klRate ((1 + u) ^ 2 - 1))
        (log (1 + ((1 + s) ^ 2 - 1)) * (2 * (1 + s))) s :=
      (hasDerivAt_klRate hsq_gt).comp s hinner
    have hq : HasDerivAt (fun u : ℝ ↦ 2 * u ^ 2) (4 * s) s := by
      convert (hasDerivAt_pow 2 s).const_mul (2 : ℝ) using 1; ring
    have hc : HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) * u ^ 3) ((3 / 2 : ℝ) * s ^ 2) s := by
      convert (hasDerivAt_pow 3 s).const_mul (1 / 2 : ℝ) using 1; ring
    convert (hcomp.sub hq).sub hc using 1
    have hlog : log (1 + ((1 + s) ^ 2 - 1)) = 2 * log (1 + s) := by
      rw [show 1 + ((1 + s) ^ 2 - 1) = (1 + s) ^ 2 by ring, log_pow, Nat.cast_ofNat]
    rw [hlog, klRate_apply, add_comm s 1]; ring
  rcases ht0.eq_or_lt with rfl | ht_pos
  · simp
  · have hcont : ContinuousOn g (Icc 0 t) :=
      fun s hs ↦ (hg_deriv s hs).continuousAt.continuousWithinAt
    rcases exists_hasDerivAt_eq_slope g (fun s ↦ 4 * klRate s - (3 / 2 : ℝ) * s ^ 2) ht_pos hcont
        (fun s hs ↦ hg_deriv s ⟨hs.1.le, hs.2.le⟩) with ⟨c, hc, hslope⟩
    have hc_le1 : c ≤ 1 := hc.2.le.trans ht1
    have hbern := bernstein_rate_le_klRate hc.1.le
    have hc3 : 2 * (1 + c / 3) ≤ 8 / 3 := by linarith
    have h1 : (3 / 2 : ℝ) * c ^ 2 ≤ 4 * klRate c := by
      have hnum : (3 / 8 : ℝ) * c ^ 2 ≤ c ^ 2 / (2 * (1 + c / 3)) := by
        rw [show (3 / 8 : ℝ) * c ^ 2 = (3 * c ^ 2) / 8 by ring,
          div_le_div_iff₀ (by norm_num) (by linarith [hc.1])]
        nlinarith only [hc.1, hc_le1, sq_nonneg c]
      linarith only [hnum, hbern]
    have hg0 : g 0 = 0 := by simp [g]
    rw [hg0, sub_zero, sub_zero, eq_div_iff ht_pos.ne'] at hslope
    have hgt_nn : 0 ≤ g t := hslope ▸ mul_nonneg (sub_nonneg.mpr h1) ht_pos.le
    dsimp only [g] at hgt_nn; linarith

private lemma klRate_scaled_sq_sub_two_sq_pos {r : ℝ} (hr : 2 ≤ r) :
    0 < klRate ((31 / 32 : ℝ) * r ^ 2 - 1) - 2 * (r - 1) ^ 2 := by
  let f : ℝ → ℝ := fun s ↦ klRate ((31 / 32 : ℝ) * s ^ 2 - 1) - 2 * (s - 1) ^ 2
  have hf_deriv : ∀ s ≥ (2 : ℝ),
      HasDerivAt f ((31 / 16 : ℝ) * s * log ((31 / 32 : ℝ) * s ^ 2) - 4 * (s - 1)) s := by
    intro s hs
    have hsq_pos : 0 < (31 / 32 : ℝ) * s ^ 2 := by positivity
    have h1 : -1 < (31 / 32 : ℝ) * s ^ 2 - 1 := by nlinarith only [hs]
    have hinner : HasDerivAt (fun u : ℝ ↦ (31 / 32 : ℝ) * u ^ 2 - 1) ((31 / 16 : ℝ) * s) s := by
      simpa [mul_assoc, show (31 / 32 : ℝ) * (2 * s) = (31 / 16 : ℝ) * s by ring] using
        (((hasDerivAt_id s).pow 2).const_mul (31 / 32 : ℝ)).sub_const 1
    have hcomp : HasDerivAt (fun u : ℝ ↦ klRate ((31 / 32 : ℝ) * u ^ 2 - 1))
        (log (1 + ((31 / 32 : ℝ) * s ^ 2 - 1)) * ((31 / 16 : ℝ) * s)) s :=
      (hasDerivAt_klRate h1).comp s hinner
    have hq : HasDerivAt (fun u : ℝ ↦ 2 * (u - 1) ^ 2) (4 * (s - 1)) s := by
      have hs1 : HasDerivAt (fun u : ℝ ↦ u - 1) 1 s := by
        simpa using (hasDerivAt_id s).sub_const 1
      simpa [mul_assoc, show (2 : ℝ) * (2 * (s - 1)) = 4 * (s - 1) by ring] using
        (hs1.pow 2).const_mul 2
    convert hcomp.sub hq using 1
    rw [show 1 + ((31 / 32 : ℝ) * s ^ 2 - 1) = (31 / 32 : ℝ) * s ^ 2 by ring]; ring
  have hlog_padé : ∀ u : ℝ, 1 ≤ u → 2 * (u - 1) / (u + 1) ≤ log u := by
    intro u hu
    rcases hu.eq_or_lt with rfl | hu1
    · simp
    · let g : ℝ → ℝ := fun t ↦ log t - 2 * (t - 1) / (t + 1)
      have hg_deriv : ∀ t ∈ Icc (1 : ℝ) u,
          HasDerivAt g ((t - 1) ^ 2 / (t * (t + 1) ^ 2)) t := by
        intro t ht
        have ht0 : 0 < t := by linarith [ht.1]
        have ht1 : t + 1 ≠ 0 := by linarith [ht.1]
        have hnum : HasDerivAt (fun s : ℝ ↦ 2 * (s - 1)) 2 t := by
          simpa using (((hasDerivAt_id t).sub_const 1).const_mul 2)
        have hden : HasDerivAt (fun s : ℝ ↦ s + 1) 1 t := by
          simpa using (hasDerivAt_id t).add_const 1
        convert (hasDerivAt_log ht0.ne').sub (hnum.div hden ht1) using 1
        field_simp [ht0.ne', ht1]; ring
      have hcont : ContinuousOn g (Icc 1 u) :=
        fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt
      rcases exists_hasDerivAt_eq_slope g (fun t ↦ (t - 1) ^ 2 / (t * (t + 1) ^ 2)) hu1 hcont
          (fun t ht ↦ hg_deriv t ⟨ht.1.le, ht.2.le⟩) with ⟨c, hc, hslope⟩
      have hc0 : 0 < c := by linarith [hc.1]
      have hslope_nn : 0 ≤ (c - 1) ^ 2 / (c * (c + 1) ^ 2) := by positivity
      have hg1 : g 1 = 0 := by simp [g]
      rw [hg1, sub_zero, eq_div_iff (sub_pos.mpr hu1).ne'] at hslope
      have hgu : 0 ≤ g u := hslope ▸ mul_nonneg hslope_nn (sub_nonneg.mpr hu1.le)
      dsimp only [g] at hgu; linarith
  have hlog_31_8 : (40 / 31 : ℝ) ≤ log (31 / 8 : ℝ) := by
    have h1 := hlog_padé (4 / 3 : ℝ) (by norm_num)
    have h2 := hlog_padé (2511 / 2048 : ℝ) (by norm_num)
    have hprod : (31 / 8 : ℝ) = (4 / 3 : ℝ) ^ (4 : ℕ) * (2511 / 2048 : ℝ) := by norm_num
    rw [hprod, log_mul (by norm_num) (by norm_num), log_pow]; push_cast
    linarith only [h1, h2]
  have hf2 : 0 < f 2 := by
    dsimp only [f]
    rw [klRate_apply, show (31 / 32 : ℝ) * 2 ^ 2 - 1 + 1 = 31 / 8 by norm_num]
    linarith only [hlog_31_8]
  have hf_deriv_pos : ∀ s ≥ (2 : ℝ),
      0 < (31 / 16 : ℝ) * s * log ((31 / 32 : ℝ) * s ^ 2) - 4 * (s - 1) := by
    intro s hs
    have hlog_sq : log ((31 / 32 : ℝ) * s ^ 2) = log (31 / 8 : ℝ) + 2 * log (s / 2) := by
      have hid : (31 / 32 : ℝ) * s ^ 2 = (31 / 8 : ℝ) * (s / 2) ^ (2 : ℕ) := by ring
      rw [hid, log_mul (by norm_num) (by positivity), log_pow]; push_cast; ring
    rw [hlog_sq]
    by_cases hs25 : s ≤ 5 / 2
    · have hlog_s2 : 0 ≤ log (s / 2) := log_nonneg (by linarith only [hs])
      nlinarith only [hs, hs25, hlog_31_8, hlog_s2]
    · push Not at hs25
      by_cases hs3 : s ≤ 3
      · have hlog_s2 : (2 / 9 : ℝ) ≤ log (s / 2) := by
          have h1 := hlog_padé (5 / 4 : ℝ) (by norm_num)
          have h2 := log_le_log (by norm_num : (0 : ℝ) < 5 / 4)
            (by linarith only [hs25] : 5 / 4 ≤ s / 2)
          linarith only [h1, h2]
        nlinarith only [hs25, hs3, hlog_31_8, hlog_s2]
      · push Not at hs3
        have hlog_s2 : (2 / 5 : ℝ) ≤ log (s / 2) := by
          have h1 := hlog_padé (3 / 2 : ℝ) (by norm_num)
          have h2 := log_le_log (by norm_num : (0 : ℝ) < 3 / 2)
            (by linarith only [hs3] : 3 / 2 ≤ s / 2)
          linarith only [h1, h2]
        nlinarith only [hs3, hlog_31_8, hlog_s2]
  rcases hr.eq_or_lt with rfl | hr2
  · exact hf2
  · have hcont : ContinuousOn f (Icc 2 r) :=
      fun s hs ↦ (hf_deriv s hs.1).continuousAt.continuousWithinAt
    rcases exists_hasDerivAt_eq_slope f
        (fun s ↦ (31 / 16 : ℝ) * s * log ((31 / 32 : ℝ) * s ^ 2) - 4 * (s - 1)) hr2 hcont
        (fun s hs ↦ hf_deriv s hs.1.le) with ⟨c, hc, hslope⟩
    rw [eq_div_iff (sub_pos.mpr hr2).ne'] at hslope
    have hpos_slope := hf_deriv_pos c hc.1.le
    have hfc : f 2 < f r := by nlinarith only [hc.1, hslope, hpos_slope, hr2]
    exact hf2.trans hfc

/-- **Lemma 4.1 (`main.tex:542–548`)**: under Theorem 2.1 conditions
(`Scenario1` or `Scenario2`, `SparsityCondition`, `IndistinguishabilityCondition`) and
standing alternative separation `1 < ρ k S`, eventually for all $|S| = n_k$ and $D \in E_S$,
$\zeta_D < \rho_S^2$ and $\theta_{p_e}(\zeta_D p_e) \le 2 \theta_{p_e}(\rho_S p_e)$ for every
edge $e \subseteq D$ with $p_e > 0$. -/
theorem lem1_zetaD_lt_sq_and_logOddsTilt_le_two_mul {m : ℕ} {N : ℕ → ℕ}
    (p : ∀ k, Hyperedge m (N k) → unitInterval) (n : ℕ → ℕ)
    (ρ : ∀ k, Finset (Fin (N k)) → ℝ) {ε : ℝ}
    (hScen : (∃ δ γ, Scenario1 p n δ γ) ∨ Scenario2 p n)
    (hSparse : SparsityCondition p n ρ)
    (hCond : IndistinguishabilityCondition p n ρ ε)
    (hρ : ∀ᶠ k in atTop, ∀ S : Finset (Fin (N k)), S.card = n k → 1 < ρ k S) :
    ∀ᶠ k in atTop, ∀ S : Finset (Fin (N k)), S.card = n k →
      ∀ D ∈ denseSignalSubsets (p k) (n k) ε (ρ k) S,
        zetaD (p k) ε D < (ρ k S) ^ 2 ∧
          ∀ e ∈ subHyperedges m D, 0 < (p k e : ℝ) →
            logOddsTilt (p k e : ℝ) (zetaD (p k) ε D * (p k e : ℝ)) ≤
              2 * logOddsTilt (p k e : ℝ) (ρ k S * (p k e : ℝ)) := by
  have hSparse' := (sparsityCondition_iff p n ρ).mp hSparse
  rcases lem3_log_ratio_tendsto p n ρ hScen hSparse hCond with ⟨hRat1, _⟩
  have hCond' := hCond; rw [indistinguishabilityCondition_iff] at hCond'
  rcases hCond' with ⟨hε0, hε1, hInd⟩
  filter_upwards [log_div_eventually_ge_of_scenario hScen 64, hInd,
    hRat1 (1 / 8) (by norm_num),
    eventually_denseSignal_bounds p n ρ hScen hSparse hCond 0,
    hSparse' (1 / 64) (by norm_num), hρ] with k
    ⟨hm, hmn, hnN, hL64⟩ hIk hR1k hDbds hSpk hρ_k S hS D hD
  rcases hDbds S hS D hD with ⟨hDm, hE_pos, hρ_le_ζ, hζ_le_ρ2, _⟩
  have hρ_gt1 : 1 < ρ k S := hρ_k S hS
  have hρ0 : 0 < ρ k S := by linarith only [hρ_gt1]
  have hζ1 : 1 ≤ zetaD (p k) ε D := one_le_zetaD (p k) ε D
  have hζ_pos : 0 < zetaD (p k) ε D := by linarith only [hζ1]
  rcases mem_denseSignalSubsets_iff (p k) (n k) ε (ρ k) S D |>.mp hD with ⟨hDS, hD_ineq⟩
  have hD0 : 0 < D.card := card_pos_of_mem_denseSignalSubsets (p k) (by omega) hD
  have hD_le_n : D.card ≤ n k := hS ▸ Finset.card_le_card hDS
  have hD_pos : (0 : ℝ) < (D.card : ℝ) := Nat.cast_pos.mpr hD0
  have hn_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < (N k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL_pos : 0 < log ((N k : ℝ) / (n k : ℝ)) := lt_of_lt_of_le (by norm_num) hL64
  have hkl_ζ_le : klRate (zetaD (p k) ε D - 1) ≤ 2 * (ρ k S - 1) ^ 2 := by
    have hlND_ge : log ((N k : ℝ) / (n k : ℝ)) ≤ log ((N k : ℝ) / (D.card : ℝ)) :=
      log_le_log (div_pos hN_pos hn_pos)
        (div_le_div_of_nonneg_left hN_pos.le hD_pos (Nat.cast_le.mpr hD_le_n))
    have hln_le : log ((n k : ℝ) / (D.card : ℝ)) ≤ (1 / 8) * log ((N k : ℝ) / (n k : ℝ)) := by
      have hln0 : 0 ≤ log ((n k : ℝ) / (D.card : ℝ)) :=
        log_nonneg ((one_le_div hD_pos).mpr (Nat.cast_le.mpr hD_le_n))
      exact (div_le_iff₀ hL_pos).mp
        ((le_mul_of_one_le_right (div_nonneg hln0 hL_pos.le) (le_max_right _ _)).trans
          (hR1k S hS D hD))
    have hlLl : log (log ((N k : ℝ) / (n k : ℝ))) ≤ (1 / 4) * log ((N k : ℝ) / (n k : ℝ)) :=
      log_le_mul_of_ge (by norm_num) (by linarith only [hL64])
    have hlog_split :
        log ((N k : ℝ) * (D.card : ℝ) / ((n k : ℝ) ^ 2)) =
          log ((N k : ℝ) / (D.card : ℝ)) - 2 * log ((n k : ℝ) / (D.card : ℝ)) := by
      have h2log : 2 * log ((n k : ℝ) / (D.card : ℝ)) =
          log (((n k : ℝ) / (D.card : ℝ)) ^ (2 : ℕ)) := by rw [log_pow, Nat.cast_ofNat]
      rw [h2log, ← log_div (div_pos hN_pos hD_pos).ne'
        (sq_pos_of_pos (div_pos hn_pos hD_pos)).ne']
      congr 1; field_simp [hD_pos.ne', hn_pos.ne']
    have hlog_ge :
        (1 / 2) * log ((N k : ℝ) / (D.card : ℝ)) ≤
          log ((N k : ℝ) * (D.card : ℝ) / ((n k : ℝ) ^ 2)) -
            log (log ((N k : ℝ) / (n k : ℝ))) := by
      linarith only [hlND_ge, hln_le, hlLl, hlog_split]
    have h1 :
        (1 - ε / 2) * (1 / 2) * ((1 + ε) * nullExpectedEdges (p k) D *
          klRate (zetaD (p k) ε D - 1)) ≤ (ρ k S - 1) ^ 2 * nullExpectedEdges (p k) D := by
      rw [zetaD_spec (p k) hε0 hE_pos hD0]
      calc (1 - ε / 2) * (1 / 2) * ((D.card : ℝ) * log ((N k : ℝ) / (D.card : ℝ))) =
            (1 - ε / 2) * (D.card : ℝ) * ((1 / 2) * log ((N k : ℝ) / (D.card : ℝ))) := by ring
        _ ≤ (1 - ε / 2) * (D.card : ℝ) *
              (log ((N k : ℝ) * (D.card : ℝ) / ((n k : ℝ) ^ 2)) -
                log (log ((N k : ℝ) / (n k : ℝ)))) :=
            mul_le_mul_of_nonneg_left hlog_ge
              (mul_nonneg (by linarith only [hε1]) hD_pos.le)
        _ ≤ (ρ k S - 1) ^ 2 * nullExpectedEdges (p k) D := hD_ineq.le
    have hkl_nn : 0 ≤ klRate (zetaD (p k) ε D - 1) := klRate_nonneg (sub_nonneg.mpr hζ1)
    have hdiff_nn : 0 ≤ (1 / 4) * (ε * (1 - ε)) *
        (nullExpectedEdges (p k) D * klRate (zetaD (p k) ε D - 1)) :=
      mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg hε0.le (by linarith only [hε1])))
        (mul_nonneg hE_pos.le hkl_nn)
    have h2 : (1 / 2) * klRate (zetaD (p k) ε D - 1) * nullExpectedEdges (p k) D ≤
        (ρ k S - 1) ^ 2 * nullExpectedEdges (p k) D := by
      linarith only [h1, hdiff_nn]
    linarith only [le_of_mul_le_mul_right h2 hE_pos]
  have hζ_lt_ρ2 : zetaD (p k) ε D < (ρ k S) ^ 2 := by
    by_cases hρ2 : ρ k S ≤ 2
    · have hgap := klRate_sq_sub_one_sub_two_sq_ge_half_cube
        (sub_nonneg.mpr hρ_gt1.le) (by linarith only [hρ2])
      rw [show 1 + (ρ k S - 1) = ρ k S by ring] at hgap
      have hkl_lt : klRate (zetaD (p k) ε D - 1) < klRate ((ρ k S) ^ 2 - 1) := by
        have hcube_pos : 0 < (1 / 2 : ℝ) * (ρ k S - 1) ^ 3 := by
          have : 0 < ρ k S - 1 := sub_pos.mpr hρ_gt1; positivity
        linarith only [hkl_ζ_le, hgap, hcube_pos]
      by_contra hge; push Not at hge
      have hnn : 0 ≤ (ρ k S) ^ 2 - 1 := by nlinarith only [hρ_gt1]
      have hmono := monotoneOn_klRate_Ici hnn (sub_nonneg.mpr hζ1) (by linarith only [hge])
      linarith only [hkl_lt, hmono]
    · push Not at hρ2
      have hgap := klRate_scaled_sq_sub_two_sq_pos (by linarith only [hρ2] : 2 ≤ ρ k S)
      have hkl_lt : klRate (zetaD (p k) ε D - 1) < klRate ((31 / 32 : ℝ) * (ρ k S) ^ 2 - 1) := by
        linarith only [hkl_ζ_le, hgap]
      have hζ_lt_scaled : zetaD (p k) ε D < (31 / 32 : ℝ) * (ρ k S) ^ 2 := by
        by_contra hge; push Not at hge
        have hnn : 0 ≤ (31 / 32 : ℝ) * (ρ k S) ^ 2 - 1 := by nlinarith only [hρ2]
        have hmono := monotoneOn_klRate_Ici hnn (sub_nonneg.mpr hζ1) (by linarith only [hge])
        linarith only [hkl_lt, hmono]
      nlinarith only [sq_pos_of_pos hρ0, hζ_lt_scaled]
  refine ⟨hζ_lt_ρ2, fun e heD hpe0 ↦ ?_⟩
  have heS : e ∈ subHyperedges m S := subHyperedges_mono hDS heD
  have hsp := hSpk S hS e heS
  have hp_lt_one : (p k e : ℝ) < 1 := by
    have : 1 * (p k e : ℝ) ≤ (ρ k S) ^ 2 * (p k e : ℝ) :=
      mul_le_mul_of_nonneg_right (by nlinarith only [hρ_gt1]) hpe0.le
    linarith only [this, hsp]
  have hρp_lt_one : ρ k S * (p k e : ℝ) < 1 := by
    have : ρ k S * (p k e : ℝ) ≤ (ρ k S) ^ 2 * (p k e : ℝ) :=
      mul_le_mul_of_nonneg_right (by nlinarith only [hρ_gt1]) hpe0.le
    linarith only [this, hsp]
  have hζp_lt_one : zetaD (p k) ε D * (p k e : ℝ) < 1 := by
    have : zetaD (p k) ε D * (p k e : ℝ) ≤ (ρ k S) ^ 2 * (p k e : ℝ) :=
      mul_le_mul_of_nonneg_right hζ_lt_ρ2.le hpe0.le
    linarith only [this, hsp]
  have hmain_alg :
      (p k e : ℝ) * (ρ k S) ^ 2 * (ρ k S - 1) ^ 2 <
        ((ρ k S) ^ 2 - zetaD (p k) ε D) * (1 + ρ k S * (ρ k S - 2) * (p k e : ℝ)) := by
    by_cases hρ2 : ρ k S ≤ 2
    · have hgap := klRate_sq_sub_one_sub_two_sq_ge_half_cube
        (sub_nonneg.mpr hρ_gt1.le) (by linarith only [hρ2])
      rw [show 1 + (ρ k S - 1) = ρ k S by ring] at hgap
      have hmvt :
          klRate ((ρ k S) ^ 2 - 1) - klRate (zetaD (p k) ε D - 1) ≤
            ((ρ k S) ^ 2 - zetaD (p k) ε D) * log ((ρ k S) ^ 2) := by
        let klFun := fun x : ℝ ↦ klRate (x - 1)
        have hderiv : ∀ x ∈ Icc (zetaD (p k) ε D) ((ρ k S) ^ 2),
            HasDerivAt klFun (log x) x := fun x hx ↦ by
          have h1 : HasDerivAt (fun u : ℝ ↦ u - 1) 1 x := by
            simpa using (hasDerivAt_id x).sub_const 1
          have hcomp := (hasDerivAt_klRate (by linarith only [hζ_pos, hx.1] : -1 < x - 1)).comp x h1
          have hid : (klRate ∘ fun u : ℝ ↦ u - 1) = klFun := rfl
          simpa [hid] using hcomp
        have hcont : ContinuousOn klFun (Icc (zetaD (p k) ε D) ((ρ k S) ^ 2)) :=
          fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt
        rcases exists_hasDerivAt_eq_slope klFun log hζ_lt_ρ2 hcont
            (fun x hx ↦ hderiv x ⟨hx.1.le, hx.2.le⟩) with ⟨c, hc, hslope⟩
        have hlogc_le : log c ≤ log ((ρ k S) ^ 2) :=
          log_le_log (lt_trans hζ_pos hc.1) hc.2.le
        rw [eq_div_iff (sub_pos.mpr hζ_lt_ρ2).ne'] at hslope
        dsimp only [klFun] at hslope
        have hpos_diff : 0 < (ρ k S) ^ 2 - zetaD (p k) ε D := sub_pos.mpr hζ_lt_ρ2
        have h1 : klRate ((ρ k S) ^ 2 - 1) - klRate (zetaD (p k) ε D - 1) =
            log c * ((ρ k S) ^ 2 - zetaD (p k) ε D) := hslope.symm
        nlinarith only [h1, hlogc_le, hpos_diff]
      have hlog_sq_le : log ((ρ k S) ^ 2) ≤ 2 * (ρ k S - 1) := by
        have hpow_log : log ((ρ k S) ^ 2) = 2 * log (ρ k S) := by
          rw [log_pow, Nat.cast_ofNat]
        linarith only [hpow_log, log_le_sub_one_of_pos hρ0]
      have hdiff_ge : (1 / 4 : ℝ) * (ρ k S - 1) ^ 2 ≤ (ρ k S) ^ 2 - zetaD (p k) ε D := by
        have hρ_sub_pos : 0 < ρ k S - 1 := sub_pos.mpr hρ_gt1
        have hpos_diff : 0 < (ρ k S) ^ 2 - zetaD (p k) ε D := sub_pos.mpr hζ_lt_ρ2
        have h2 : ((ρ k S) ^ 2 - zetaD (p k) ε D) * log ((ρ k S) ^ 2) ≤
            ((ρ k S) ^ 2 - zetaD (p k) ε D) * (2 * (ρ k S - 1)) :=
          mul_le_mul_of_nonneg_left hlog_sq_le hpos_diff.le
        have h1 : (1 / 2 : ℝ) * (ρ k S - 1) ^ 3 ≤
            ((ρ k S) ^ 2 - zetaD (p k) ε D) * (2 * (ρ k S - 1)) := by
          linarith only [hkl_ζ_le, hgap, hmvt, h2]
        nlinarith only [hρ_sub_pos, h1]
      have hρ_factor_ge : (1 / 2 : ℝ) ≤ 1 + ρ k S * (ρ k S - 2) * (p k e : ℝ) := by
        have h1p : (p k e : ℝ) ≤ 1 / 64 := by
          have : 1 * (p k e : ℝ) ≤ (ρ k S) ^ 2 * (p k e : ℝ) :=
            mul_le_mul_of_nonneg_right (by nlinarith only [hρ_gt1]) hpe0.le
          linarith only [this, hsp]
        have hneg : ρ k S * (ρ k S - 2) ≥ -1 := by nlinarith only [hρ_gt1, hρ2]
        nlinarith only [h1p, hpe0, hneg]
      have hlhs : (p k e : ℝ) * (ρ k S) ^ 2 * (ρ k S - 1) ^ 2 ≤
          (1 / 64 : ℝ) * (ρ k S - 1) ^ 2 := by
        have : (p k e : ℝ) * (ρ k S) ^ 2 * (ρ k S - 1) ^ 2 =
            ((ρ k S) ^ 2 * (p k e : ℝ)) * (ρ k S - 1) ^ 2 := by ring
        nlinarith only [this, hsp, sq_nonneg (ρ k S - 1)]
      nlinarith only [sq_pos_of_pos (sub_pos.mpr hρ_gt1), hdiff_ge, hρ_factor_ge, hlhs]
    · push Not at hρ2
      have hgap := klRate_scaled_sq_sub_two_sq_pos (by linarith only [hρ2] : 2 ≤ ρ k S)
      have hζ_lt_scaled : zetaD (p k) ε D < (31 / 32 : ℝ) * (ρ k S) ^ 2 := by
        by_contra hge; push Not at hge
        have hnn : 0 ≤ (31 / 32 : ℝ) * (ρ k S) ^ 2 - 1 := by nlinarith only [hρ2]
        linarith only [monotoneOn_klRate_Ici hnn (sub_nonneg.mpr hζ1) (by linarith only [hge]),
          hkl_ζ_le, hgap]
      have hdiff_ge : (1 / 32 : ℝ) * (ρ k S) ^ 2 < (ρ k S) ^ 2 - zetaD (p k) ε D := by
        linarith only [hζ_lt_scaled]
      have hfac_ge : 1 ≤ 1 + ρ k S * (ρ k S - 2) * (p k e : ℝ) := by
        have : 0 ≤ ρ k S * (ρ k S - 2) * (p k e : ℝ) := by positivity
        linarith only [this]
      have hlhs : (p k e : ℝ) * (ρ k S) ^ 2 * (ρ k S - 1) ^ 2 ≤
          (1 / 64 : ℝ) * (ρ k S) ^ 2 := by
        have h1 : (p k e : ℝ) * (ρ k S) ^ 2 * (ρ k S - 1) ^ 2 =
            ((ρ k S) ^ 2 * (p k e : ℝ)) * (ρ k S - 1) ^ 2 := by ring
        have h2 : (ρ k S - 1) ^ 2 ≤ (ρ k S) ^ 2 := by nlinarith only [hρ2]
        nlinarith only [h1, h2, hsp]
      nlinarith only [sq_pos_of_pos hρ0, hdiff_ge, hfac_ge, hlhs]
  have h1p_pos : 0 < 1 - (p k e : ℝ) := sub_pos.mpr hp_lt_one
  have h1ζp_pos : 0 < 1 - zetaD (p k) ε D * (p k e : ℝ) := sub_pos.mpr hζp_lt_one
  have h1ρp_pos : 0 < 1 - ρ k S * (p k e : ℝ) := sub_pos.mpr hρp_lt_one
  have hfrac_le :
      zetaD (p k) ε D * (1 - (p k e : ℝ)) / (1 - zetaD (p k) ε D * (p k e : ℝ)) ≤
        (ρ k S * (1 - (p k e : ℝ)) / (1 - ρ k S * (p k e : ℝ))) ^ 2 := by
    rw [div_pow, mul_pow, div_le_div_iff₀ h1ζp_pos (by positivity)]
    have hid :
        (ρ k S) ^ 2 * (1 - (p k e : ℝ)) ^ 2 * (1 - zetaD (p k) ε D * (p k e : ℝ)) -
          zetaD (p k) ε D * (1 - (p k e : ℝ)) * (1 - ρ k S * (p k e : ℝ)) ^ 2 =
          (1 - (p k e : ℝ)) *
            (((ρ k S) ^ 2 - zetaD (p k) ε D) * (1 + ρ k S * (ρ k S - 2) * (p k e : ℝ)) -
              (p k e : ℝ) * (ρ k S) ^ 2 * (ρ k S - 1) ^ 2) := by ring
    have hpos_diff :
        0 < ((ρ k S) ^ 2 - zetaD (p k) ε D) * (1 + ρ k S * (ρ k S - 2) * (p k e : ℝ)) -
          (p k e : ℝ) * (ρ k S) ^ 2 * (ρ k S - 1) ^ 2 := by linarith only [hmain_alg]
    have hprod_pos :
        0 < (1 - (p k e : ℝ)) *
          (((ρ k S) ^ 2 - zetaD (p k) ε D) * (1 + ρ k S * (ρ k S - 2) * (p k e : ℝ)) -
            (p k e : ℝ) * (ρ k S) ^ 2 * (ρ k S - 1) ^ 2) := by positivity
    linarith only [hid, hprod_pos]
  have h1_eq :
      zetaD (p k) ε D * (p k e : ℝ) * (1 - (p k e : ℝ)) /
          ((p k e : ℝ) * (1 - zetaD (p k) ε D * (p k e : ℝ))) =
        zetaD (p k) ε D * (1 - (p k e : ℝ)) / (1 - zetaD (p k) ε D * (p k e : ℝ)) := by
    field_simp [hpe0.ne', h1ζp_pos.ne']
  have h2_eq :
      ρ k S * (p k e : ℝ) * (1 - (p k e : ℝ)) /
          ((p k e : ℝ) * (1 - ρ k S * (p k e : ℝ))) =
        ρ k S * (1 - (p k e : ℝ)) / (1 - ρ k S * (p k e : ℝ)) := by
    field_simp [hpe0.ne', h1ρp_pos.ne']
  have h2log :
      log ((ρ k S * (1 - (p k e : ℝ)) / (1 - ρ k S * (p k e : ℝ))) ^ 2) =
        2 * log (ρ k S * (1 - (p k e : ℝ)) / (1 - ρ k S * (p k e : ℝ))) := by
    rw [log_pow]; norm_num
  rw [logOddsTilt_def, logOddsTilt_def, h1_eq, h2_eq, ← h2log]
  exact log_le_log (div_pos (mul_pos hζ_pos h1p_pos) h1ζp_pos) hfrac_le
private lemma choose_le_exp_add_mul_log {n d : ℕ} (hd : 0 < d) (hn : 0 < n) : (n.choose d : ℝ) ≤
    rexp ((d : ℝ) + (d : ℝ) * log ((n : ℝ) / (d : ℝ))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  calc (n.choose d : ℝ) ≤ (n : ℝ) ^ d / (d.factorial : ℝ) := Nat.choose_le_pow_div d n
    _ = ((d : ℝ) ^ d / (d.factorial : ℝ)) * ((n : ℝ) / (d : ℝ)) ^ d := by
        rw [div_pow]; field_simp [(pow_pos hd_pos d).ne']
    _ ≤ rexp (d : ℝ) * rexp ((d : ℝ) * log ((n : ℝ) / (d : ℝ))) := by
        refine mul_le_mul (pow_div_factorial_le_exp (d : ℝ) hd_pos.le d) ?_ (by positivity)
          (exp_pos _).le
        rw [exp_nat_mul, exp_log (div_pos hn_pos hd_pos)]
    _ = rexp ((d : ℝ) + (d : ℝ) * log ((n : ℝ) / (d : ℝ))) := (exp_add _ _).symm
/-- **Asymptotic probability $1$ of the truncation event $\Gamma_S$**:
$\min_{|S| = n_k} \mathbb{P}_S(\Gamma_S) \to 1$. -/
theorem thm1_truncEvent_prob_tendsto_one {m : ℕ} {N : ℕ → ℕ} (p : ∀ k, Hyperedge m (N k) →
    unitInterval) (n : ℕ → ℕ) (ρ : ∀ k, Finset (Fin (N k)) → ℝ) {ε : ℝ} (hScen : (∃ δ γ, Scenario1
    p n δ γ) ∨ Scenario2 p n) (hSparse : SparsityCondition p n ρ) (hCond :
    IndistinguishabilityCondition p n ρ ε) : ∀ η > (0 : ℝ), ∀ᶠ k in atTop, ∀ S : Finset (Fin (N
    k)), S.card = n k → 1 - η ≤ (plantedMeasure (p k) S (ρ k S)).real (truncEvent (p k) (n k) ε (ρ
    k) S) := by
  intro η hη; let M : ℝ := max (2 - log (η / 2)) 4; have hM4 : 4 ≤ M := le_max_right _ _
  have hM_eta : 2 * rexp (-(M - 2)) ≤ η := by
    have h1 : -(M - 2) ≤ log (η / 2) := (by have := le_max_left (2 - log (η / 2)) 4; linarith)
    calc 2 * rexp (-(M - 2)) ≤ 2 * rexp (log (η / 2)) :=
          mul_le_mul_of_nonneg_left (exp_le_exp.mpr h1) (by norm_num)
      _ = η := (by rw [exp_log (by positivity)]; ring)
  filter_upwards [log_div_eventually_ge_of_scenario hScen 1, hCond.2.2, hSparse 1 zero_lt_one,
    lem2_cTerm_and_bounds_tendsto p n ρ hScen hSparse hCond M] with k ⟨hm, hmn, _, _⟩ hIk hSpk hL2k
    S hS
  have hρ1 : 1 ≤ ρ k S := (hIk S hS).1
  have hρe_le1 : ∀ e ∈ subHyperedges m S, ρ k S * (p k e : ℝ) ≤ 1 := fun e he ↦ by
    have h2 := hSpk S hS e he; nlinarith [unitInterval.nonneg (p k e)]
  have hben := one_sub_plantedMeasure_real_truncEvent_le (p k) (n k) ε (ρ k) S (zero_le_one.trans
    hρ1) hρe_le1 (fun D hD ↦ (hL2k S hS D hD).2.1)
  have hterm_le : ∀ D ∈ denseSignalSubsets (p k) (n k) ε (ρ k) S, rexp (-ρ k S * nullExpectedEdges
    (p k) D * klRate (zetaD (p k) ε D / ρ k S - 1)) ≤ rexp (-(M - 2)) * (1 / 2 : ℝ) ^ D.card /
    (S.card.choose D.card : ℝ) := fun D hD ↦ by
    rcases hL2k S hS D hD with ⟨hDm, hρ_le_ζ, hM_c⟩
    have hDS : D ⊆ S := (mem_denseSignalSubsets_iff (p k) (n k) ε (ρ k) S D |>.mp hD).1
    have hD0 : 0 < D.card := card_pos_of_mem_denseSignalSubsets (p k) (by omega) hD
    have hD_le_S : D.card ≤ S.card := Finset.card_le_card hDS
    have hD_pos : (0 : ℝ) < (D.card : ℝ) := Nat.cast_pos.mpr hD0
    have hch_pos : (0 : ℝ) < (S.card.choose D.card : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hD_le_S)
    have hc_id : cTerm (p k) (n k) ε (ρ k) S D + log ((n k : ℝ) / (D.card : ℝ)) = (1 - ε) * (ρ k S
      * nullExpectedEdges (p k) D * klRate (zetaD (p k) ε D / ρ k S - 1)) / (D.card : ℝ) := by
      rw [cTerm_def, sub_add_cancel, ← choose_mul_edgeRate_eq_nullExpectedEdges (p k) hDm]; ring
    have hexp_ge : (D.card : ℝ) * (M + log ((n k : ℝ) / (D.card : ℝ))) ≤ ρ k S * nullExpectedEdges
      (p k) D * klRate (zetaD (p k) ε D / ρ k S - 1) := by
      have h2 := (le_div_iff₀ hD_pos).mp (by linarith : M + log ((n k : ℝ) / (D.card : ℝ)) ≤
        (1 - ε) * (ρ k S * nullExpectedEdges (p k) D * klRate (zetaD (p k) ε D / ρ k S - 1)) /
          (D.card : ℝ))
      have h3 : 0 ≤ ρ k S * nullExpectedEdges (p k) D * klRate (zetaD (p k) ε D / ρ k S - 1) :=
        mul_nonneg (mul_nonneg (zero_le_one.trans hρ1) (nullExpectedEdges_nonneg (p k)
        D)) (klRate_nonneg (sub_nonneg.mpr ((one_le_div (zero_lt_one.trans_le hρ1)).mpr hρ_le_ζ)))
      nlinarith [hCond.1]
    have hch_exp : (S.card.choose D.card : ℝ) ≤ rexp ((D.card : ℝ) + (D.card : ℝ) * log ((n k : ℝ)
      / (D.card : ℝ))) := (by rw [hS]; exact choose_le_exp_add_mul_log hD0 (by omega))
    rw [le_div_iff₀ hch_pos, mul_comm _ (S.card.choose D.card : ℝ)]
    have h1d : (1 : ℝ) ≤ (D.card : ℝ) := Nat.one_le_cast.mpr hD0
    calc (S.card.choose D.card : ℝ) *
          rexp (-ρ k S * nullExpectedEdges (p k) D * klRate (zetaD (p k) ε D / ρ k S - 1)) ≤
        rexp ((D.card : ℝ) + (D.card : ℝ) * log ((n k : ℝ) / (D.card : ℝ))) *
          rexp (-((D.card : ℝ) * (M + log ((n k : ℝ) / (D.card : ℝ))))) :=
          mul_le_mul hch_exp (exp_le_exp.mpr (by linarith)) (exp_pos _).le (exp_pos _).le
      _ = rexp (-(D.card : ℝ) * (M - 1)) := by rw [← exp_add]; congr 1; ring
      _ ≤ rexp (-(M - 2) - (D.card : ℝ)) := exp_le_exp.mpr (by nlinarith)
      _ = rexp (-(M - 2)) * (rexp (-1)) ^ D.card := by
          rw [sub_eq_add_neg, exp_add, ← exp_nat_mul]; congr 2; ring
      _ ≤ rexp (-(M - 2)) * (1 / 2 : ℝ) ^ D.card := by
          refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le ?_ _) (exp_pos _).le
          rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]; linarith [add_one_le_exp (1 : ℝ)]
  have hsum1 : ∑ D ∈ denseSignalSubsets (p k) (n k) ε (ρ k) S, rexp (-ρ k S * nullExpectedEdges (p
    k) D * klRate (zetaD (p k) ε D / ρ k S - 1)) ≤ ∑ D ∈ S.powerset, rexp (-(M - 2)) * (1 / 2 : ℝ)
    ^ D.card / (S.card.choose D.card : ℝ) := (Finset.sum_le_sum
    hterm_le).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ ↦
    by positivity))
  have hsum2 : ∑ D ∈ S.powerset, rexp (-(M - 2)) * (1 / 2 : ℝ) ^ D.card / (S.card.choose D.card :
    ℝ) = rexp (-(M - 2)) * ∑ d ∈ Finset.range (S.card + 1), (1 / 2 : ℝ) ^ d := by
    rw [Finset.sum_powerset, Finset.mul_sum]; refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hch_ne : (S.card.choose d : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)))).ne'
    rw [Finset.sum_congr rfl (fun D hD ↦ by rw [(Finset.mem_powersetCard.mp hD).2]),
      Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_div_cancel₀ _ hch_ne]
  have hgeom := geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1) (S.card + 1)
  have hring : ((1 / 2 : ℝ) ^ (S.card + 1) - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ (S.card + 1)
    := by ring
  have hgeom_le : ∑ d ∈ Finset.range (S.card + 1), (1 / 2 : ℝ) ^ d ≤ 2 := by
    rw [hgeom, hring]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (S.card + 1)]
  linarith [hben, hsum1, hsum2, hM_eta,
    mul_le_mul_of_nonneg_left hgeom_le (exp_pos (-(M - 2))).le]
/-- **First-moment convergence $\mathbb{E}_0[\tilde{L}_k] \to 1$** of the truncated averaged
likelihood ratio statistic. -/
theorem thm1_first_moment_truncAvgLR_tendsto_one {m : ℕ} {N : ℕ → ℕ} (p : ∀ k, Hyperedge m (N k) →
    unitInterval) (n : ℕ → ℕ) (ρ : ∀ k, Finset (Fin (N k)) → ℝ) {ε : ℝ} (hScen : (∃ δ γ, Scenario1
    p n δ γ) ∨ Scenario2 p n) (hSparse : SparsityCondition p n ρ) (hCond :
    IndistinguishabilityCondition p n ρ ε) : Tendsto (fun k ↦ ∫ ω, truncAvgLR (p k) (n k) (ρ k)
    (truncEvent (p k) (n k) ε (ρ k)) ω ∂(nullMeasure (p k))) atTop (nhds 1) := by
  rw [Metric.tendsto_atTop]; intro η hη
  rcases eventually_atTop.mp ((log_div_eventually_ge_of_scenario hScen 1).and ((hCond.2.2).and
    ((hSparse (1 / 2) (by norm_num)).and (thm1_truncEvent_prob_tendsto_one p n ρ hScen hSparse
      hCond (η / 2) (by positivity))))) with ⟨K, hK⟩
  refine ⟨K, fun k hk ↦ ?_⟩; rcases hK k hk with ⟨⟨_, _, hnN, _⟩, hIk, hSpk, hPrk⟩
  have hbds : (∀ S ∈ (Finset.univ : Finset (Fin (N k))).powersetCard (n k), 0 ≤ ρ k S) ∧
      (∀ S ∈ (Finset.univ : Finset (Fin (N k))).powersetCard (n k), ∀ e ∈ subHyperedges m S,
        (p k e : ℝ) < 1) ∧
      (∀ S ∈ (Finset.univ : Finset (Fin (N k))).powersetCard (n k), ∀ e ∈ subHyperedges m S,
        ρ k S * (p k e : ℝ) ≤ 1) :=
    ⟨fun S hS ↦ zero_le_one.trans (hIk S (Finset.mem_powersetCard.mp hS).2).1,
     fun S hS e he ↦ by
       nlinarith [(hIk S (Finset.mem_powersetCard.mp hS).2).1,
         hSpk S (Finset.mem_powersetCard.mp hS).2 e he, unitInterval.nonneg (p k e)],
     fun S hS e he ↦ by
       nlinarith [(hIk S (Finset.mem_powersetCard.mp hS).2).1,
         hSpk S (Finset.mem_powersetCard.mp hS).2 e he, unitInterval.nonneg (p k e)]⟩
  have hint := integral_truncAvgLR_nullMeasure (p k) (n k) (ρ k) (truncEvent (p k) (n k) ε (ρ k))
    hbds.1 hbds.2.1 hbds.2.2
  have hch_pos : (0 : ℝ) < ((N k).choose (n k) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hnN.le)
  have hsum_ge : ∑ _S ∈ (Finset.univ : Finset (Fin (N k))).powersetCard (n k), (1 - η / 2) ≤ ∑ S ∈
    (Finset.univ : Finset (Fin (N k))).powersetCard (n k), (plantedMeasure (p k) S (ρ k S)).real
    (truncEvent (p k) (n k) ε (ρ k) S) :=
    Finset.sum_le_sum fun S hS ↦ hPrk S (Finset.mem_powersetCard.mp hS).2
  have hsum_le : ∑ S ∈ (Finset.univ : Finset (Fin (N k))).powersetCard (n k), (plantedMeasure (p k)
    S (ρ k S)).real (truncEvent (p k) (n k) ε (ρ k) S) ≤ ∑ _S ∈ (Finset.univ : Finset (Fin (N
    k))).powersetCard (n k), (1 : ℝ) := Finset.sum_le_sum fun S _ ↦ measureReal_le_one
  rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum_ge hsum_le; have h_ge := (le_inv_mul_iff₀ hch_pos).mpr hsum_ge
  have h_le := (inv_mul_le_iff₀ hch_pos).mpr (by linarith : ∑ S ∈ (Finset.univ : Finset (Fin (N
    k))).powersetCard (n k), (plantedMeasure (p k) S (ρ k S)).real (truncEvent (p k) (n k) ε (ρ k)
    S) ≤ ((N k).choose (n k) : ℝ) * 1); rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-- For any background probability profile `p` and subset `S` with $\mu_{S, m} > 0$,
$\mu_{S, m}^{-1} \ge 1$ (refuting the trailing `= o(1)` in Eq. (7), `main.tex:236`). -/
theorem edgeRate_inv_ge_one {m N : ℕ} (p : Hyperedge m N → unitInterval) (S : Finset (Fin N))
    (hμ : 0 < edgeRate p S) : 1 ≤ (edgeRate p S)⁻¹ := by
  rw [← inv_one]; exact inv_anti₀ hμ (edgeRate_le_one p S)

end DenseSignalAndLemmas
end Papers.arxiv_2104_04047
