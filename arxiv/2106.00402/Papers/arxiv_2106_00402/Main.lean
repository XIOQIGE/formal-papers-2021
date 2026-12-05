module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolaos Fryganiotis, Symeon Papavassiliou,
   Christos Pelekis, "A note on the network coloring game: A randomized distributed $(\Delta
   +1)$-coloring algorithm", arXiv:2106.00402, https://arxiv.org/abs/2106.00402. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_00402.Coupling
public import Papers.arxiv_2106_00402.Greedy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Main Theorem (Theorem 2), Corollaries, Counterexamples, and Non-Vacuity Witnesses

This module proves the main theorem (``, Theorem 2) of Fryganiotis,
Papavassiliou, and Pelekis (`arXiv:2106.00402`), together with its expectation and almost-sure
convergence corollaries, public counterexamples documenting the literal boundary discrepancies
in Lemma 1 (line 315), Lemma 3 (`t ∈ (0, 1)`), and Remark 2 (happy vertices), and non-degenerate
non-vacuity witnesses on $K_3$.

## Main definitions

- `frugalCoupledMax` — the coupled dominating maximum $T = \max_{v \in V} Y_v$ constructed on
  `(ℕ → (V → Fin k)) × ℝ` with law `frugalCouplingMeasure`.
- `edgeGraph` — the single-edge complete graph $K_2$ on `Fin 2`.

## Main results

- `frugal_coupledMax_bounds` — explicit stochastic domination, `L²` integrability, expectation
  bound $\mathbb{E}[T] \le (2 / \mu)(1 + \log n)$, and variance bound
  $\mathrm{Var}(T) \le 4n / \mu^2$ for `frugalCoupledMax`.
- `frugal_main_theorem` — **Theorem 2 (``, lines 264–274)** in exact literal
  existential form on the entire real line `ℝ`.
- `integrable_frugalTauReal`, `frugal_expected_tau_le`, `frugal_reaches_proper_coloring_ae` —
  expectation bound for $\tau$ and almost-sure convergence to a proper $k$-coloring (Nash
  equilibrium).
- `lemma1_literal_counterexample`, `lemma1_literal_trajectory_counterexample`,
  `lemma3_literal_counterexample`, `remark2_happy_counterexample` — public standard-axiom
  counterexamples documenting the Case-1 boundary repairs in `## Formalization Notes`.
- `frugal_main_theorem_nonvacuous_K3`, `frugal_second_round_nonvacuous_K3`,
  `greedy_ccj_nonvacuous_K3` — non-degenerate joint non-vacuity witnesses on $K_3$.
-/

public section

namespace Papers.arxiv_2106_00402

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

section MainTheorem

universe u

variable {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The simultaneously coupled dominating maximum $T = \max_{v \in V} Y_v$ on the enlarged
product space `(ℕ → (V → Fin k)) × ℝ`. -/
noncomputable def frugalCoupledMax [Nonempty V] (k : ℕ) (hk0 : 0 < k)
    (p : (ℕ → (V → Fin k)) × ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun v ↦ coupledDomVar G k hk0 v p)

private theorem measurable_finset_sup'_real {Ω ι : Type*} [MeasurableSpace Ω]
    {s : Finset ι} (hs : s.Nonempty) {X : ι → Ω → ℝ}
    (hX : ∀ i ∈ s, Measurable (X i)) :
    Measurable fun ω ↦ s.sup' hs (fun i ↦ X i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a t ha ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simpa using hX a (Finset.mem_singleton_self a)
    · have hfn : (fun ω ↦ (insert a t).sup' hs (fun i ↦ X i ω)) =
          fun ω ↦ max (X a ω) (t.sup' ht (fun i ↦ X i ω)) := by
        ext ω
        exact Finset.sup'_insert ht (f := fun i ↦ X i ω)
      rw [hfn]
      exact (hX a (Finset.mem_insert_self a t)).max
        (ih ht fun i hi ↦ hX i (Finset.mem_insert_of_mem hi))

/-- Measurability of `frugalCoupledMax`. -/
@[fun_prop]
theorem measurable_frugalCoupledMax [Nonempty V] (k : ℕ) (hk0 : 0 < k) :
    Measurable (frugalCoupledMax G k hk0) :=
  measurable_finset_sup'_real Finset.univ_nonempty fun v _ ↦ measurable_coupledDomVar G k hk0 v

/-- Almost surely on the enlarged product space,
`frugalTauReal G k p.1 ≤ frugalCoupledMax G k hk0 p`. -/
theorem ae_frugalTauReal_le_frugalCoupledMax [Nonempty V] {k : ℕ} (hk : G.maxDegree + 1 ≤ k) :
    ∀ᵐ p ∂(frugalCouplingMeasure G k (by omega)),
      frugalTauReal G k p.1 ≤ frugalCoupledMax G k (by omega) p := by
  have hk0 : 0 < k := by omega
  have hsup : ∀ᵐ p ∂(frugalCouplingMeasure G k hk0),
      frugalTauReal G k p.1 =
        Finset.univ.sup' Finset.univ_nonempty (fun v ↦ frugalTauVertexReal G k v p.1) :=
    QuasiMeasurePreserving.ae (quasiMeasurePreserving_fst_frugalCouplingMeasure G k hk0)
      (ae_frugalTauReal_eq_sup' G hk)
  have hall : ∀ᵐ p ∂(frugalCouplingMeasure G k hk0),
      ∀ v : V, frugalTauVertexReal G k v p.1 ≤ coupledDomVar G k hk0 v p :=
    ae_all_iff.mpr fun v ↦ ae_frugalTauVertexReal_le_coupledDomVar G hk v
  filter_upwards [hsup, hall] with p hp hle
  rw [hp, frugalCoupledMax]
  refine Finset.sup'_le _ _ fun v _ ↦ (hle v).trans ?_
  exact Finset.le_sup' (fun u ↦ coupledDomVar G k hk0 u p) (Finset.mem_univ v)

/-- Explicit Theorem 2 bounds for `frugalCoupledMax` on `frugalCouplingMeasure`:
stochastic domination over `frugalTauReal`, `L²` integrability, expectation bound
`(2 / μ) * (1 + log n)`, and variance bound `4 * n / μ²`. -/
theorem frugal_coupledMax_bounds [Nonempty V] {k : ℕ} (hk : G.maxDegree + 1 ≤ k) :
    let hk0 : 0 < k := by omega
    let Q := frugalCouplingMeasure G k hk0
    let T := frugalCoupledMax G k hk0
    Cslib.Probability.StochasticallyDominates
      (Q.map T) ((frugalLaw G k hk0).map (frugalTauReal G k)) ∧
    MemLp T 2 Q ∧
    (∫ p, T p ∂Q ≤ (2 / frugalMu) * (1 + Real.log (Fintype.card V))) ∧
    (variance T Q ≤ 4 * (Fintype.card V : ℝ) / frugalMu ^ 2) := by
  intro hk0 Q T
  have hT_meas : Measurable T := measurable_frugalCoupledMax G k hk0
  have htau_fst_meas : Measurable (fun p : (ℕ → (V → Fin k)) × ℝ ↦ frugalTauReal G k p.1) :=
    (measurable_frugalTauReal G k).comp measurable_fst
  -- 1. Stochastic domination from the a.e. coupling inequality.
  have hdom : Cslib.Probability.StochasticallyDominates
      (Q.map T) ((frugalLaw G k hk0).map (frugalTauReal G k)) := by
    have hlaw_eq : (frugalLaw G k hk0).map (frugalTauReal G k) =
        Q.map (fun p : (ℕ → (V → Fin k)) × ℝ ↦ frugalTauReal G k p.1) := by
      rw [← map_fst_frugalCouplingMeasure G k hk0,
        Measure.map_map (measurable_frugalTauReal G k) measurable_fst]
      rfl
    rw [hlaw_eq]
    exact Cslib.Probability.StochasticallyDominates.of_ae_le hT_meas htau_fst_meas
      (ae_frugalTauReal_le_frugalCoupledMax G hk)
  -- 2. `L²` integrability of `coupledDomVar` and `T`.
  have hY_L2 (v : V) : MemLp (coupledDomVar G k hk0 v) 2 Q := by
    have hlaw := hasLaw_coupledDomVar G hk v
    have hL2_map : MemLp id 2 (Q.map (coupledDomVar G k hk0 v)) :=
      hlaw.map_eq.symm ▸ memLp_id_frugalDomMeasure
    have h := (memLp_map_measure_iff (p := 2) hL2_map.aestronglyMeasurable hlaw.aemeasurable).mp
      hL2_map
    simpa [Function.comp_def] using h
  have hT_L2 : MemLp T 2 Q :=
    memLp_finset_sup' Finset.univ_nonempty fun v _ ↦ hY_L2 v
  -- 3. Expectation upper bound via Lai–Robbins at `a = 1 + (2 / μ) * log n`.
  have hexp : ∫ p, T p ∂Q ≤ (2 / frugalMu) * (1 + Real.log (Fintype.card V)) := by
    let n : ℕ := Fintype.card V
    have hn1 : 1 ≤ n := Fintype.card_pos
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
    let a : ℝ := 1 + (2 / frugalMu) * Real.log (n : ℝ)
    have ha : 1 ≤ a := by
      dsimp only [a]
      have hpos : 0 ≤ (2 / frugalMu) * Real.log (n : ℝ) :=
        mul_nonneg (div_nonneg (by norm_num) frugalMu_pos.le) hlog_nn
      linarith
    have hLR := integral_sup'_le_lai_robbins (P := Q)
      (X := fun v ↦ coupledDomVar G k hk0 v)
      (fun v ↦ (hY_L2 v).integrable one_le_two) a
    have hterm (v : V) :
        ∫ p, max (coupledDomVar G k hk0 v p - a) 0 ∂Q =
          frugalMixProb * (2 / frugalMu) * (n : ℝ)⁻¹ := by
      have hlaw := hasLaw_coupledDomVar G hk v
      have hmeas_g : Measurable (fun x : ℝ ↦ max (x - a) 0) :=
        (measurable_id.sub measurable_const).max measurable_const
      have hmap_int : ∫ p, max (coupledDomVar G k hk0 v p - a) 0 ∂Q =
          ∫ x, max (x - a) 0 ∂frugalDomMeasure := by
        rw [← hlaw.map_eq, integral_map hlaw.aemeasurable hmeas_g.aestronglyMeasurable]
      rw [hmap_int, integral_max_sub_frugalDomMeasure ha]
      have hexp_arg : -(frugalMu / 2) * (a - 1) = -Real.log (n : ℝ) := by
        dsimp only [a]
        field_simp [frugalMu_pos.ne']
        ring
      rw [hexp_arg, Real.exp_neg, Real.exp_log hn_pos]
    have hsum :
        a + ∑ v : V, ∫ p, max (coupledDomVar G k hk0 v p - a) 0 ∂Q =
          1 + (2 / frugalMu) * Real.log (n : ℝ) + frugalMixProb * (2 / frugalMu) := by
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change a + (n : ℝ) * (frugalMixProb * (2 / frugalMu) * (n : ℝ)⁻¹) = _
      have hcancel : (n : ℝ) * (frugalMixProb * (2 / frugalMu) * (n : ℝ)⁻¹) =
          frugalMixProb * (2 / frugalMu) := by
        field_simp [hn_pos.ne']
      rw [hcancel]
    have hdiff_nn :
        0 ≤ (2 / frugalMu) * (1 + Real.log (n : ℝ)) -
          (1 + (2 / frugalMu) * Real.log (n : ℝ) + frugalMixProb * (2 / frugalMu)) := by
      have hfactor :
          (2 / frugalMu) * (1 + Real.log (n : ℝ)) -
            (1 + (2 / frugalMu) * Real.log (n : ℝ) + frugalMixProb * (2 / frugalMu)) =
          (2 * (1 - frugalMixProb) - frugalMu) / frugalMu := by
        field_simp [frugalMu_pos.ne']
        ring
      rw [hfactor]
      exact div_nonneg (by linarith [frugalMu_le_two_mul_one_sub_mixProb]) frugalMu_pos.le
    change ∫ p, T p ∂Q ≤ (2 / frugalMu) * (1 + Real.log (n : ℝ))
    have hLR' : ∫ p, T p ∂Q ≤
        1 + (2 / frugalMu) * Real.log (n : ℝ) + frugalMixProb * (2 / frugalMu) := by
      rw [← hsum]
      exact hLR
    linarith
  -- 4. Variance upper bound via Rychlik's theorem.
  have hvar : variance T Q ≤ 4 * (Fintype.card V : ℝ) / frugalMu ^ 2 := by
    have hR := variance_sup'_le_card_mul (P := Q)
      (X := fun v ↦ coupledDomVar G k hk0 v)
      (fun v ↦ hasLaw_coupledDomVar G hk v) memLp_id_frugalDomMeasure
    calc
      variance T Q ≤ (Fintype.card V : ℝ) * variance id frugalDomMeasure := hR
      _ ≤ (Fintype.card V : ℝ) * (4 / frugalMu ^ 2) :=
          mul_le_mul_of_nonneg_left variance_id_frugalDomMeasure_le (Nat.cast_nonneg _)
      _ = 4 * (Fintype.card V : ℝ) / frugalMu ^ 2 := by ring
  exact ⟨hdom, hT_L2, hexp, hvar⟩

/-- **Theorem 2 (``, Section 1.3, lines 264–274)**:
Let `G` be a finite nonempty graph on `n` vertices with maximum degree `Δ`, and let `k ≥ Δ + 1`.
Under the Frugal strategy, the convergence time `τ = frugalTauReal G k` is stochastically smaller
than a square-integrable random variable `T` on a probability space `(Ω, P)` satisfying:
1. `P(τ > t) ≤ P(T > t)` for every `t : ℝ`
   (and `StochasticallyDominates (P.map T) (frugalLaw.map τ)`),
2. `E[T] ≤ (2 / μ) * (1 + log n)`,
3. `Var(T) ≤ 4 * n / μ²`,
where `μ = frugalMu = -log(1 - 1 / (2^6 * e^5))`. -/
theorem frugal_main_theorem [Nonempty V] {k : ℕ} (hk : G.maxDegree + 1 ≤ k) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (T : Ω → ℝ),
      Measurable T ∧
      MemLp T 2 P ∧
      Cslib.Probability.StochasticallyDominates
        (P.map T) ((frugalLaw G k (by omega)).map (frugalTauReal G k)) ∧
      (∀ t : ℝ, (frugalLaw G k (by omega)).real {ω | t < frugalTauReal G k ω} ≤
        P.real {ω' | t < T ω'}) ∧
      (∫ ω', T ω' ∂P ≤ (2 / frugalMu) * (1 + Real.log (Fintype.card V))) ∧
      (variance T P ≤ 4 * (Fintype.card V : ℝ) / frugalMu ^ 2) := by
  have hk0 : 0 < k := by omega
  obtain ⟨hdom, hL2, hexp, hvar⟩ := frugal_coupledMax_bounds G hk
  refine ⟨(ℕ → (V → Fin k)) × ℝ, inferInstance, frugalCouplingMeasure G k hk0, inferInstance,
    frugalCoupledMax G k hk0, measurable_frugalCoupledMax G k hk0, hL2, hdom, ?_, hexp, hvar⟩
  intro t
  have hT_meas : Measurable (frugalCoupledMax G k hk0) := measurable_frugalCoupledMax G k hk0
  have _ : IsProbabilityMeasure ((frugalCouplingMeasure G k hk0).map (frugalCoupledMax G k hk0)) :=
    ⟨by rw [Measure.map_apply hT_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hIoi := hdom.real_Ioi_le t
  rw [map_measureReal_apply (measurable_frugalTauReal G k) measurableSet_Ioi,
    map_measureReal_apply hT_meas measurableSet_Ioi] at hIoi
  exact hIoi

/-- `frugalTauReal` is integrable under `frugalLaw` for every nonempty graph and `k ≥ Δ + 1`. -/
theorem integrable_frugalTauReal [Nonempty V] {k : ℕ} (hk : G.maxDegree + 1 ≤ k) :
    Integrable (frugalTauReal G k) (frugalLaw G k (by omega)) := by
  have hk0 : 0 < k := by omega
  let Q := frugalCouplingMeasure G k hk0
  have hT_int : Integrable (frugalCoupledMax G k hk0) Q :=
    (frugal_coupledMax_bounds G hk).2.1.integrable one_le_two
  have hcomp_int : Integrable (fun p : (ℕ → (V → Fin k)) × ℝ ↦ frugalTauReal G k p.1) Q := by
    refine hT_int.mono'
      ((measurable_frugalTauReal G k).comp measurable_fst).aestronglyMeasurable ?_
    filter_upwards [ae_frugalTauReal_le_frugalCoupledMax G hk] with p hp
    have hnn : 0 ≤ frugalTauReal G k p.1 := by
      rw [frugalTauReal_eq_toNat]
      exact Nat.cast_nonneg _
    rw [Real.norm_of_nonneg hnn]
    exact hp
  rw [← map_fst_frugalCouplingMeasure G k hk0]
  exact (integrable_map_measure (measurable_frugalTauReal G k).aestronglyMeasurable
    measurable_fst.aemeasurable).mpr hcomp_int

/-- Corollary of Theorem 2: the expected convergence time of the Frugal strategy satisfies
`E[τ] ≤ (2 / μ) * (1 + log n)`. -/
theorem frugal_expected_tau_le [Nonempty V] {k : ℕ} (hk : G.maxDegree + 1 ≤ k) :
    ∫ ω, frugalTauReal G k ω ∂(frugalLaw G k (by omega)) ≤
      (2 / frugalMu) * (1 + Real.log (Fintype.card V)) := by
  have hk0 : 0 < k := by omega
  let Q := frugalCouplingMeasure G k hk0
  obtain ⟨_, hL2, hexp, _⟩ := frugal_coupledMax_bounds G hk
  have hT_int : Integrable (frugalCoupledMax G k hk0) Q := hL2.integrable one_le_two
  have hcomp_int : Integrable (fun p : (ℕ → (V → Fin k)) × ℝ ↦ frugalTauReal G k p.1) Q := by
    have hint := integrable_frugalTauReal G hk
    rw [← map_fst_frugalCouplingMeasure G k hk0] at hint
    exact (integrable_map_measure (measurable_frugalTauReal G k).aestronglyMeasurable
      measurable_fst.aemeasurable).mp hint
  have hmap_eq : ∫ ω, frugalTauReal G k ω ∂(frugalLaw G k hk0) =
      ∫ p, frugalTauReal G k p.1 ∂Q := by
    rw [← map_fst_frugalCouplingMeasure G k hk0,
      integral_map measurable_fst.aemeasurable
        (measurable_frugalTauReal G k).aestronglyMeasurable]
  rw [hmap_eq]
  exact (integral_mono_ae hcomp_int hT_int (ae_frugalTauReal_le_frugalCoupledMax G hk)).trans hexp

/-- Corollary of Theorem 2: under `k ≥ Δ + 1`, the Frugal strategy almost surely reaches a Nash
equilibrium (and hence a proper `k`-coloring of `G`) in finite time and remains there forever. -/
theorem frugal_reaches_proper_coloring_ae {k : ℕ} (hk : G.maxDegree + 1 ≤ k) :
    ∀ᵐ ω ∂(frugalLaw G k (by omega)),
      ∃ m : ℕ, (∀ m' : ℕ, m ≤ m' → isNashEquilibrium G (ω m')) ∧
        Nonempty (G.Coloring (Fin k)) := by
  have hk0 : 0 < k := by omega
  filter_upwards [ae_frugalTau_ne_top G hk, ae_frugal_happy_mono G k hk0] with ω hfin hmono
  let m := (frugalTau G k ω).toNat
  have hcoe : (m : ℕ∞) = frugalTau G k ω := ENat.natCast_toNat hfin
  have hNash : ∀ m' : ℕ, m ≤ m' → isNashEquilibrium G (ω m') := by
    intro m' hm'
    have hall : ∀ v : V, isHappy G (ω m') v := by
      intro v
      have hv_le : frugalTauVertex G k v ω ≤ (m : ℕ∞) := by
        rw [hcoe, frugalTau_eq_sup]
        exact Finset.le_sup (f := fun u ↦ frugalTauVertex G k u ω) (Finset.mem_univ v)
      rcases (frugalTauVertex_le_natCast_iff G k v ω m).mp hv_le with ⟨r, hr, hhr⟩
      exact hmono v r m' (by omega) hhr
    exact (isNashEquilibrium_iff_proper G (ω m')).mpr fun u v huv ↦
      ((isHappy_iff_adj G (ω m') u).mp (hall u) v huv).symm
  exact ⟨m, hNash, ⟨toProperColoring G (ω m) (hNash m le_rfl)⟩⟩

end MainTheorem

section Counterexamples

/-- The single-edge complete graph $K_2$ on `Fin 2`. -/
abbrev edgeGraph : SimpleGraph (Fin 2) := ⊤

/-- The edge graph $K_2$ has maximum degree `1`. -/
theorem edgeGraph_maxDegree : edgeGraph.maxDegree = 1 := by
  decide

private theorem edgeGraph_neighborFinset_zero : edgeGraph.neighborFinset 0 = {1} := by
  decide

private theorem edgeGraph_neighborFinset_one : edgeGraph.neighborFinset 1 = {0} := by
  decide

private theorem edgeGraph_isHappy_zero_iff {k : ℕ} (c : Fin 2 → Fin k) :
    isHappy edgeGraph c 0 ↔ c 1 ≠ c 0 := by
  rw [isHappy_iff_neighborFinset, edgeGraph_neighborFinset_zero]
  simp

private theorem edgeGraph_isHappy_one_iff {k : ℕ} (c : Fin 2 → Fin k) :
    isHappy edgeGraph c 1 ↔ c 0 ≠ c 1 := by
  rw [isHappy_iff_neighborFinset, edgeGraph_neighborFinset_one]
  simp

private theorem edgeGraph_frugalAvailColors_eq_univ {k : ℕ} {c : Fin 2 → Fin k}
    (hEq : c 0 = c 1) (v : Fin 2) :
    frugalAvailColors edgeGraph c v = Finset.univ := by
  fin_cases v
  · change frugalAvailColors edgeGraph c 0 = Finset.univ
    have hunh : ¬ isHappy edgeGraph c 0 := by
      rw [edgeGraph_isHappy_zero_iff]
      exact not_not.mpr hEq.symm
    rw [frugalAvailColors_of_not_isHappy edgeGraph c hunh]
    ext i
    simp only [mem_candidateColors, mem_neighborColors, edgeGraph_neighborFinset_zero,
      Finset.mem_singleton, exists_eq_left, Finset.mem_univ, iff_true]
    rw [← hEq]
    rcases eq_or_ne i (c 0) with h | h
    · exact Or.inl h
    · exact Or.inr h.symm
  · change frugalAvailColors edgeGraph c 1 = Finset.univ
    have hunh : ¬ isHappy edgeGraph c 1 := by
      rw [edgeGraph_isHappy_one_iff]
      exact not_not.mpr hEq
    rw [frugalAvailColors_of_not_isHappy edgeGraph c hunh]
    ext i
    simp only [mem_candidateColors, mem_neighborColors, edgeGraph_neighborFinset_one,
      Finset.mem_singleton, exists_eq_left, Finset.mem_univ, iff_true]
    rw [hEq]
    rcases eq_or_ne i (c 1) with h | h
    · exact Or.inl h
    · exact Or.inr h.symm

private theorem edgeGraph_happyNeighborColorCount_zero_of_eq {k : ℕ} {c : Fin 2 → Fin k}
    (hEq : c 0 = c 1) :
    happyNeighborColorCount edgeGraph c 0 = 0 := by
  rw [happyNeighborColorCount_eq_card, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro i hi
  rw [mem_happyNeighborColors] at hi
  rcases hi with ⟨u, hu, _⟩
  rw [mem_happyNeighbors, edgeGraph_neighborFinset_zero, Finset.mem_singleton] at hu
  rcases hu with ⟨rfl, hh1⟩
  rw [edgeGraph_isHappy_one_iff] at hh1
  exact hh1 hEq

private theorem edgeGraph_step_prob_literal_17 {c : Fin 2 → Fin 17} (hEq : c 0 = c 1) :
    (frugalStepPMF edgeGraph 17 c).toMeasure.real
      {c' : Fin 2 → Fin 17 |
        ((17 - happyNeighborColorCount edgeGraph c 0 : ℕ) : ℝ) / 5 ≤
          ((frugalAvailColors edgeGraph c' 0).card : ℝ)} = 1 / 17 := by
  have hf0 : happyNeighborColorCount edgeGraph c 0 = 0 :=
    edgeGraph_happyNeighborColorCount_zero_of_eq hEq
  rw [hf0, Nat.sub_zero]
  have hset :
      {c' : Fin 2 → Fin 17 | ((17 : ℕ) : ℝ) / 5 ≤ ((frugalAvailColors edgeGraph c' 0).card : ℝ)} =
        {c' : Fin 2 → Fin 17 | c' 0 = c' 1} := by
    ext c'
    simp only [Set.mem_ofPred_eq]
    by_cases h' : c' 0 = c' 1
    · rw [edgeGraph_frugalAvailColors_eq_univ h' 0, Finset.card_univ, Fintype.card_fin]
      constructor <;> intro _
      · exact h'
      · norm_num
    · have hh : isHappy edgeGraph c' 0 := (edgeGraph_isHappy_zero_iff c').mpr (Ne.symm h')
      rw [frugalAvailColors_of_isHappy edgeGraph c' hh, Finset.card_singleton]
      constructor
      · intro hge
        norm_num at hge
      · intro hcontra
        exact absurd hcontra h'
  rw [hset, pmf_toMeasure_real_eq_sum]
  have hprob (c' : Fin 2 → Fin 17) :
      (frugalStepPMF edgeGraph 17 c c').toReal = 1 / 289 := by
    rw [frugalStepPMF_apply, Fin.prod_univ_two, frugalPlayerPMF_apply, frugalPlayerPMF_apply,
      edgeGraph_frugalAvailColors_eq_univ hEq 0, edgeGraph_frugalAvailColors_eq_univ hEq 1]
    simp only [Finset.mem_univ, ite_true, Finset.card_univ, Fintype.card_fin]
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    norm_num
  have hsum :
      (∑ c' : Fin 2 → Fin 17, if c' 0 = c' 1 then (frugalStepPMF edgeGraph 17 c c').toReal else 0) =
        ((Finset.univ.filter (fun c' : Fin 2 → Fin 17 ↦ c' 0 = c' 1)).card : ℝ) * (1 / 289) := by
    simp_rw [hprob, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  simp only [Set.mem_ofPred_eq]
  rw [hsum]
  have hcard : (Finset.univ.filter (fun c' : Fin 2 → Fin 17 ↦ c' 0 = c' 1)).card = 17 := by
    let e : Fin 17 ≃ {c' : Fin 2 → Fin 17 // c' 0 = c' 1} :=
      { toFun := fun a ↦ ⟨fun _ ↦ a, rfl⟩
        invFun := fun x ↦ x.1 0
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨c', hc'⟩ ↦ Subtype.ext <| funext fun i ↦ by
          fin_cases i
          · rfl
          · exact hc' }
    have h1 := Fintype.card_congr e
    rw [Fintype.card_fin, Fintype.card_subtype] at h1
    exact h1.symm
  rw [hcard]
  norm_num

/-- **Case-1 Counterexample to Literal Lemma 1 (one-step form, `main.tex` line 315)**:
Under the literal definition `𝒜_{t+1}(v) = {c_{t+1}(v)}` on `H_{t+1}` (line 315), on $K_2$ with
$k = 17 \ge \Delta + 1$ and starting configuration $c = (0, 0)$ (so $0 \in U_t$ and $f_t(0) = 0$),
the probability that $|\mathcal{A}_{t+1}(0)| \ge (k - f_t(0)) / 5$ is exactly $1/17 < 1/16$.
See `frugal_first_round_freeColors`, `frugal_first_round_candidateColors`, and
`frugal_first_round_disjunctive` for the sharp repairs. -/
theorem lemma1_literal_counterexample :
    let c : Fin 2 → Fin 17 := fun _ ↦ 0
    edgeGraph.maxDegree + 1 ≤ 17 ∧
    ¬ isHappy edgeGraph c 0 ∧
    (frugalStepPMF edgeGraph 17 c).toMeasure.real
      {c' : Fin 2 → Fin 17 |
        ((17 - happyNeighborColorCount edgeGraph c 0 : ℕ) : ℝ) / 5 ≤
          ((frugalAvailColors edgeGraph c' 0).card : ℝ)} = 1 / 17 ∧
    (frugalStepPMF edgeGraph 17 c).toMeasure.real
      {c' : Fin 2 → Fin 17 |
        ((17 - happyNeighborColorCount edgeGraph c 0 : ℕ) : ℝ) / 5 ≤
          ((frugalAvailColors edgeGraph c' 0).card : ℝ)} < 1 / 16 := by
  intro c
  have hk : edgeGraph.maxDegree + 1 ≤ 17 := by rw [edgeGraph_maxDegree]; norm_num
  have hunh : ¬ isHappy edgeGraph c 0 := by
    rw [edgeGraph_isHappy_zero_iff]
    exact not_not.mpr rfl
  have heq := edgeGraph_step_prob_literal_17 (c := c) rfl
  refine ⟨hk, hunh, heq, ?_⟩
  rw [heq]
  norm_num

/-- **Case-1 Counterexample to Literal Lemma 1 (trajectory conditional form at round `t = 1`)**:
Under `frugalLaw` on $K_2$ with $k = 17$, the event $\{0 \in U_1\}$ has positive probability
$1/17$, and conditioned on $0 \in U_1$ the literal event
$|\mathcal{A}_2(0)| \ge (17 - f_1(0)) / 5$ has probability $1/17 < 1/16$. -/
theorem lemma1_literal_trajectory_counterexample :
    let P := frugalLaw edgeGraph 17 (by decide)
    let U1 : Set (ℕ → (Fin 2 → Fin 17)) := {ω | ¬ isHappy edgeGraph (ω 0) 0}
    let E2 : Set (ℕ → (Fin 2 → Fin 17)) :=
      {ω | ((17 - happyNeighborColorCount edgeGraph (ω 0) 0 : ℕ) : ℝ) / 5 ≤
        ((frugalAvailColors edgeGraph (ω 1) 0).card : ℝ)}
    P U1 ≠ 0 ∧ (P[|U1]).real E2 = 1 / 17 ∧ (P[|U1]).real E2 < 1 / 16 := by
  intro P U1 E2
  have hPU1_real : P.real U1 = 1 / 17 := by
    dsimp only [P, U1]
    rw [frugalLaw_round1_unhappy]
    have hdeg : edgeGraph.degree 0 = 1 := by decide
    rw [hdeg]
    norm_num
  have hPU1_ne : P U1 ≠ 0 := by
    intro h0
    rw [Measure.real, h0, ENNReal.toReal_zero] at hPU1_real
    norm_num at hPU1_real
  have hU1_m : MeasurableSet U1 := measurableSet_eval_pred 17 0 (fun c ↦ ¬ isHappy edgeGraph c 0)
  have hpair_law : P.map (fun ω ↦ (ω 0, ω 1)) =
      (P.map (fun ω ↦ ω 0)) ⊗ₘ (frugalKernel edgeGraph 17) := by
    dsimp only [P]
    rw [frugalLaw_eq_markovChainLaw]
    exact TauCeti.Probability.markovChainLaw_map_pair_succ _ _ 0
  let S : Set ((Fin 2 → Fin 17) × (Fin 2 → Fin 17)) :=
    {p | ¬ isHappy edgeGraph p.1 0 ∧
      ((17 - happyNeighborColorCount edgeGraph p.1 0 : ℕ) : ℝ) / 5 ≤
        ((frugalAvailColors edgeGraph p.2 0).card : ℝ)}
  have hSm : MeasurableSet S := MeasurableSet.of_discrete
  have hpre : U1 ∩ E2 = (fun ω ↦ (ω 0, ω 1)) ⁻¹' S := rfl
  have hjoint : P (U1 ∩ E2) = ENNReal.ofReal (1 / 17) * P U1 := by
    rw [hpre,
      ← Measure.map_apply ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)) hSm,
      hpair_law, Measure.compProd_apply hSm]
    let U0 : Set (Fin 2 → Fin 17) := {c | ¬ isHappy edgeGraph c 0}
    have hU0m : MeasurableSet U0 := MeasurableSet.of_discrete
    have hpt (c : Fin 2 → Fin 17) :
        frugalKernel edgeGraph 17 c (Prod.mk c ⁻¹' S) =
          ENNReal.ofReal (1 / 17) * U0.indicator (1 : (Fin 2 → Fin 17) → ℝ≥0∞) c := by
      rw [frugalKernel_eq_ofPMF, Kernel.ofPMF_apply]
      by_cases hc : ¬ isHappy edgeGraph c 0
      · have hmem : c ∈ U0 := hc
        rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
        have hEq : c 0 = c 1 := by
          rw [edgeGraph_isHappy_zero_iff, not_not] at hc
          exact hc.symm
        have hslice : Prod.mk c ⁻¹' S =
            {c' : Fin 2 → Fin 17 |
              ((17 - happyNeighborColorCount edgeGraph c 0 : ℕ) : ℝ) / 5 ≤
                ((frugalAvailColors edgeGraph c' 0).card : ℝ)} := by
          ext c'
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, S]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨hc, h⟩⟩
        rw [hslice, ← ENNReal.ofReal_toReal (measure_ne_top _ _)]
        exact congrArg ENNReal.ofReal (edgeGraph_step_prob_literal_17 hEq)
      · have hnot : c ∉ U0 := hc
        rw [Set.indicator_of_notMem hnot, mul_zero]
        have hempty : Prod.mk c ⁻¹' S = ∅ := by
          ext c'
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, S]
          exact fun h ↦ hc h.1
        rw [hempty, measure_empty]
    simp_rw [hpt]
    rw [lintegral_const_mul _ (measurable_one.indicator hU0m), lintegral_indicator hU0m,
      Pi.one_def, lintegral_one, Measure.restrict_apply_univ,
      Measure.map_apply (measurable_pi_apply 0) hU0m]
    rfl
  have hcond_eq : (P[|U1]).real E2 = 1 / 17 := by
    rw [Measure.real, cond_apply hU1_m, hjoint, mul_left_comm,
      ENNReal.inv_mul_cancel hPU1_ne (measure_ne_top P U1), mul_one,
      ENNReal.toReal_ofReal (by norm_num)]
  refine ⟨hPU1_ne, hcond_eq, ?_⟩
  rw [hcond_eq]
  norm_num

/-- **Case-1 Counterexample to Literal Lemma 3 on `(0, 1)` (`main.tex` lines 490–511)**:
Because the Frugal rounds are 1-indexed (`τ_v ≥ 1` a.s.), for $K_2$ with $k = 2 = \Delta + 1$ and
$t = 1/2 \in (0, 1)$, $\mathbb{P}(\tau_0 > 1/2) = 1 > e^{-\mu/4} = \mathbb{P}(2 E_\mu > 1/2)$,
so literal real-line stochastic dominance `τ_0 ≤_{st} 2 E_μ` fails on `(0, 1)`.
See `frugal_third_lemma_outside_unit_open`, `frugal_third_lemma_int`,
`frugal_third_lemma_shifted`, and `frugal_third_lemma_domMeasure` for the sharp repairs. -/
theorem lemma3_literal_counterexample :
    let P := frugalLaw edgeGraph 2 (by decide)
    edgeGraph.maxDegree + 1 ≤ 2 ∧
    P.real {ω | (1 / 2 : ℝ) < frugalTauVertexReal edgeGraph 2 0 ω} = 1 ∧
    ((expMeasure frugalMu).map (2 * ·)).real (Set.Ioi (1 / 2 : ℝ)) < 1 ∧
    ¬ Cslib.Probability.StochasticallyDominates
      ((expMeasure frugalMu).map (2 * ·))
      (P.map (frugalTauVertexReal edgeGraph 2 0)) := by
  intro P
  have hk : edgeGraph.maxDegree + 1 ≤ 2 := by rw [edgeGraph_maxDegree]
  have hP_one : P.real {ω | (1 / 2 : ℝ) < frugalTauVertexReal edgeGraph 2 0 ω} = 1 := by
    have hae : ∀ᵐ ω ∂P, (1 / 2 : ℝ) < frugalTauVertexReal edgeGraph 2 0 ω := by
      filter_upwards [ae_frugalTauVertex_eq_toNat edgeGraph hk 0] with ω ⟨_, h1⟩
      rw [frugalTauVertexReal_eq_toNat]
      have h1r : (1 : ℝ) ≤ ((frugalTauVertex edgeGraph 2 0 ω).toNat : ℝ) := by exact_mod_cast h1
      linarith
    have hcompl : P {ω | ¬ (1 / 2 : ℝ) < frugalTauVertexReal edgeGraph 2 0 ω} = 0 :=
      ae_iff.mp hae
    have hset : {ω : ℕ → (Fin 2 → Fin 2) | (1 / 2 : ℝ) < frugalTauVertexReal edgeGraph 2 0 ω} =
        {ω | ¬ (1 / 2 : ℝ) < frugalTauVertexReal edgeGraph 2 0 ω}ᶜ := by
      ext ω
      simp
    have hmeas : MeasurableSet
        {ω : ℕ → (Fin 2 → Fin 2) | ¬ (1 / 2 : ℝ) < frugalTauVertexReal edgeGraph 2 0 ω} := by
      have hpre :
          {ω : ℕ → (Fin 2 → Fin 2) | ¬ (1 / 2 : ℝ) < frugalTauVertexReal edgeGraph 2 0 ω} =
            frugalTauVertexReal edgeGraph 2 0 ⁻¹' (Set.Ioi (1 / 2 : ℝ))ᶜ := by
        ext ω
        simp
      rw [hpre]
      exact (measurable_frugalTauVertexReal edgeGraph 2 0) measurableSet_Ioi.compl
    rw [hset, measureReal_compl hmeas, probReal_univ, Measure.real, hcompl,
      ENNReal.toReal_zero, sub_zero]
  have hexp_lt : ((expMeasure frugalMu).map (2 * ·)).real (Set.Ioi (1 / 2 : ℝ)) < 1 := by
    have hscale : (expMeasure frugalMu).map (2 * ·) = expMeasure (frugalMu / 2) :=
      TauCeti.Probability.expMeasure_map_const_mul (by norm_num : (0 : ℝ) < 2)
    have hrate : 0 < frugalMu / 2 := half_pos frugalMu_pos
    rw [hscale, TauCeti.Probability.measureReal_Ioi_expMeasure hrate, ite_eq_left (by norm_num)]
    exact Real.exp_lt_one_iff.mpr (by linarith [frugalMu_pos])
  refine ⟨hk, hP_one, hexp_lt, fun hdom ↦ ?_⟩
  have hrate : 0 < frugalMu / 2 := half_pos frugalMu_pos
  have _ : IsProbabilityMeasure ((expMeasure frugalMu).map (2 * ·)) := by
    rw [TauCeti.Probability.expMeasure_map_const_mul (by norm_num : (0 : ℝ) < 2)]
    exact isProbabilityMeasure_expMeasure hrate
  have hle := hdom.real_Ioi_le (1 / 2 : ℝ)
  rw [map_measureReal_apply (measurable_frugalTauVertexReal edgeGraph 2 0) measurableSet_Ioi]
    at hle
  have hpre : frugalTauVertexReal edgeGraph 2 0 ⁻¹' Set.Ioi (1 / 2 : ℝ) =
      {ω | (1 / 2 : ℝ) < frugalTauVertexReal edgeGraph 2 0 ω} := rfl
  rw [hpre, hP_one] at hle
  linarith

/-- **Boundary Observation for Remark 2 (`main.tex` lines 246–252)**:
For $K_2$ with $k = 2 = \Delta + 1$ and the proper coloring `c = id`, player `0` is happy and
`|(candidateColors edgeGraph c 0)| = 1 < 2`, showing that Remark 2's cardinality lower bound `≥ 2`
requires player `v` to be unhappy (`two_le_card_candidateColors_of_not_isHappy`). -/
theorem remark2_happy_counterexample :
    let c : Fin 2 → Fin 2 := fun i ↦ i
    edgeGraph.maxDegree + 1 ≤ 2 ∧
    isHappy edgeGraph c 0 ∧
    (candidateColors edgeGraph c 0).card = 1 ∧
    (frugalAvailColors edgeGraph c 0).card = 1 := by
  intro c
  have hk : edgeGraph.maxDegree + 1 ≤ 2 := by rw [edgeGraph_maxDegree]
  have hh : isHappy edgeGraph c 0 := (edgeGraph_isHappy_zero_iff c).mpr (by decide)
  have hcand : candidateColors edgeGraph c 0 = {0} := by
    ext i
    simp only [mem_candidateColors, mem_neighborColors, edgeGraph_neighborFinset_zero,
      Finset.mem_singleton, exists_eq_left, c]
    fin_cases i <;> decide
  refine ⟨hk, hh, ?_, ?_⟩
  · rw [hcand, Finset.card_singleton]
  · rw [frugalAvailColors_of_isHappy edgeGraph c hh, Finset.card_singleton]

end Counterexamples

section NonVacuityWitnesses

/-- Non-degenerate joint non-vacuity witness for **Theorem 2 (`frugal_main_theorem`)** on the
triangle graph $K_3$ with $k = 3 = \Delta + 1$. -/
theorem frugal_main_theorem_nonvacuous_K3 :
    Fintype.card (Fin 3) = 3 ∧
    triangleGraph.maxDegree = 2 ∧
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (T : Ω → ℝ),
      Measurable T ∧
      MemLp T 2 P ∧
      Cslib.Probability.StochasticallyDominates
        (P.map T) ((frugalLaw triangleGraph 3 (by decide)).map (frugalTauReal triangleGraph 3)) ∧
      (∀ t : ℝ, (frugalLaw triangleGraph 3 (by decide)).real
          {ω | t < frugalTauReal triangleGraph 3 ω} ≤ P.real {ω' | t < T ω'}) ∧
      (∫ ω', T ω' ∂P ≤ (2 / frugalMu) * (1 + Real.log 3)) ∧
      (variance T P ≤ 12 / frugalMu ^ 2) := by
  have hk : triangleGraph.maxDegree + 1 ≤ 3 := by rw [triangleGraph_maxDegree]
  obtain ⟨Ω, hM, P, hP, T, hTm, hL2, hdom, hsurv, hexp, hvar⟩ :=
    frugal_main_theorem triangleGraph hk
  refine ⟨Fintype.card_fin 3, triangleGraph_maxDegree, Ω, hM, P, hP, T, hTm, hL2, hdom, hsurv, ?_,
    ?_⟩
  · simpa [Fintype.card_fin] using hexp
  · have hvar' : variance T P ≤ 4 * (3 : ℝ) / frugalMu ^ 2 := by
      simpa [Fintype.card_fin] using hvar
    linarith

/-- Non-degenerate joint non-vacuity witness for **Lemma 2 (`frugal_second_round`)** on $K_3$ with
$k = 3$ at round $t = 1$, explicitly verifying that the conditioning event `{0 ∈ U_1}` has
nonzero probability $5 / 9$. -/
theorem frugal_second_round_nonvacuous_K3 :
    let P := frugalLaw triangleGraph 3 (by decide)
    P.real {ω | ¬ isHappy triangleGraph (ω 0) 0} = 5 / 9 ∧
    P {ω | ¬ isHappy triangleGraph (ω 0) 0} ≠ 0 ∧
    (1 / (2 ^ 6 * Real.exp 5) : ℝ) ≤
      (P[| {ω | ¬ isHappy triangleGraph (ω 0) 0}]).real
        {ω | isHappy triangleGraph (ω 2) 0} := by
  intro P
  have hk : triangleGraph.maxDegree + 1 ≤ 3 := by rw [triangleGraph_maxDegree]
  have hreal : P.real {ω | ¬ isHappy triangleGraph (ω 0) 0} = 5 / 9 := by
    dsimp only [P]
    rw [frugalLaw_round1_unhappy]
    have hdeg : triangleGraph.degree 0 = 2 := by decide
    rw [hdeg]
    norm_num
  have hne : P {ω | ¬ isHappy triangleGraph (ω 0) 0} ≠ 0 := by
    intro h0
    rw [Measure.real, h0, ENNReal.toReal_zero] at hreal
    norm_num at hreal
  exact ⟨hreal, hne, frugal_second_round triangleGraph hk 0 1 le_rfl hne⟩

/-- Non-degenerate joint non-vacuity witness for **Theorem 1 (`greedy_ccj_theorem`)** on $K_3$ with
$k = 4 = \Delta + 2$, monochromatic initial coloring, and $\delta = 1 / 2$. -/
theorem greedy_ccj_nonvacuous_K3 :
    let hk : triangleGraph.maxDegree + 1 ≤ 4 := by rw [triangleGraph_maxDegree]; norm_num
    (1 / 2 : ℝ) ≤
      (greedyLaw triangleGraph 4 hk (fun _ ↦ 0)).real
        {ω | greedyTau triangleGraph 4 ω ≠ ⊤ ∧
          greedyTauReal triangleGraph 4 ω ≤ 1050 * Real.exp 9 * Real.log 6} := by
  intro hk
  have hk2 : triangleGraph.maxDegree + 2 ≤ 4 := by rw [triangleGraph_maxDegree]
  have h := greedy_ccj_theorem triangleGraph hk2 (fun _ ↦ (0 : Fin 4)) (δ := 1 / 2) (by norm_num)
  have h6 : ((Fintype.card (Fin 3) : ℝ) / (1 / 2 : ℝ)) = 6 := by
    rw [Fintype.card_fin]
    norm_num
  have hhalf : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
  rwa [h6, hhalf] at h

end NonVacuityWitnesses

end Papers.arxiv_2106_00402
