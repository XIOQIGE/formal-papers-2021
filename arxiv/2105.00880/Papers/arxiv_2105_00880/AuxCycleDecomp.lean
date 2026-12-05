module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dirk Erhard, Guilherme Reis, "Stochastic
   processes with competing reinforcements", arXiv:2105.00880, https://arxiv.org/abs/2105.00880,
   DOI: https://doi.org/10.1214/24-aap2073. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_00880.AntRadonNikodym
public import Papers.arxiv_2105_00880.StoppingDigraph
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Auxiliary Monotone Process: Infinitely Moving Walkers and Unicyclic 1-Factor Decomposition

This module proves the first half of Lemma 5.5 for the auxiliary directed
reinforced walk $\vec{Y}^\tau$ from Dirk Erhard and Guilherme Reis, *Stochastic processes with
competing reinforcements*, `arXiv:2105.00880` (*Ann. Appl. Probab.*, DOI `10.1214/24-aap2073`),
under standard Lean axioms.

## Main declarations

- `allWalkersMoveIO`, `antAuxLaw_allWalkersMoveIO_eq_one`, `antLaw_allWalkersMoveIO_eq_one`: every
  particle steps infinitely often almost surely under both `antAuxLaw` and `antLaw`.
- `antStopDigraph_outDegree_eq_one_of_unicyclic`, `antAuxTrapSet_of_unicyclic_mem`,
  `antAuxLaw_stopDigraph_antAuxTrapSet_eq_one_of_unicyclic`: unicyclic trapping (`outDegree = 1`).
- `antAuxTrapSet_of_no_double_out_arc`: deterministic 1-factor directed cycle decomposition.
- `antAuxLaw_stopDigraph_ae_good_and_move`: almost sure monotonicity and infinite movement.

## Source correspondence

- `ER_Polynomial_Reinforcement_RW-R2.tex`, Section 5 (`\label{lemma:suppYn}`, lines 1172--1179)
  and Section 5.3 (`\label{sec:lemma:suppYn}`, lines 1410--1442).

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-level formalization notes.
-/

public section

namespace Papers.arxiv_2105_00880

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

private abbrev AntSt (V : Type*) (N : ℕ) := (Fin N → V) × (V → V → ℤ)
private abbrev evalAt {α : Type*} (n : ℕ) (ω : ℕ → α) : α := ω n
private lemma measure_inter_eq_of_ae_mem {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {G A : Set α} (hae : ∀ᵐ ω ∂μ, ω ∈ G) : μ (G ∩ A) = μ A :=
  le_antisymm (measure_mono Set.inter_subset_right) ((measure_mono fun _ h ↦ (Classical.em
    (_ ∈ G)).elim (fun hg ↦ Or.inl ⟨hg, h⟩) Or.inr).trans ((measure_union_le (G ∩ A) Gᶜ).trans
    (by rw [show μ Gᶜ = 0 from ae_iff.mp hae, add_zero])))
private lemma hasAntFlowInvariant_parts {V : Type*} [Fintype V] {G : SimpleGraph V} {N : ℕ}
    {x₀ x : Fin N → V} {c : V → V → ℤ} (hinv : HasAntFlowInvariant G N x₀ x c) :
    IsAntisymmCross c ∧ IsSupportedOnGraph G c ∧
      ∀ w : V, -(N : ℤ) ≤ antTotalFlow G c w ∧ (w ∉ antEndSet x → 0 ≤ antTotalFlow G c w) := by
  classical
  have h := (hasAntFlowInvariant_def G N x₀ x c).mp hinv
  exact ⟨h.1, h.2.1, fun w ↦ ⟨(hinv.flow_bounds w).1, (hinv.flow_bounds w).2.2⟩⟩
private lemma stopDigraph_closed_props {V : Type*} [Fintype V] (G : SimpleGraph V) {N : ℕ}
    {x₀ x : Fin N → V} {c : V → V → ℤ} (hinv : HasAntFlowInvariant G N x₀ x c)
    (hstop : antEndSet x ⊆ antStrongSet N c) :
    (∀ v ∈ antStopVerts G x c, ∃ w : V, (antStopDigraph G x c).Adj v w) ∧
    (∀ u v : V, (antStopDigraph G x c).Adj u v → v ∈ antStopVerts G x c) ∧
    (∀ j : Fin N, x j ∈ antStopVerts G x c) ∧
    (∀ u v : V, (antStopDigraph G x c).Adj u v → 0 ≤ c u v) :=
  let ⟨ha, hs, hf⟩ := hasAntFlowInvariant_parts hinv
  ⟨fun _ hv ↦ antStopDigraph_exists_adj G x c ha hs hstop hf hv,
    fun _ _ h ↦ ((antStopDigraph_adj G x c _ _).mp h).2.1,
    fun j ↦ antStopVerts_eq_union G x c ▸ Or.inl (mem_antEndSet_iff.mpr ⟨j, rfl⟩),
    fun _ _ h ↦ ((antStopDigraph_adj G x c _ _).mp h).2.2.2.le⟩
private lemma measurable_fst_seq {V : Type*} [MeasurableSpace V] (N : ℕ) :
    Measurable (fun ω : ℕ → AntSt V N ↦ fun n ↦ (ω n).1) :=
  measurable_pi_iff.mpr fun n ↦ measurable_fst.comp (measurable_pi_apply n)
private lemma measurableSet_piLE_of_equiv {α : Type*} [MeasurableSpace α] (m : ℕ)
    {S : Set (ℕ → α)} (P : (Fin (m + 1) → α) → Prop) (hP : MeasurableSet {w | P w})
    (hiff : ∀ ω : ℕ → α, ω ∈ S ↔ P (fun i : Fin (m + 1) ↦ ω i.1)) :
    MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ α) m] S := by
  rw [show S = {ω | (fun i : Fin (m + 1) ↦ ω i.1) ∈ {w | P w}} from Set.ext hiff,
    Filtration.piLE_eq_comap_prefix m]; exact ⟨_, hP, rfl⟩

/-! ### Section 1: Every Walker Moves Infinitely Often -/
section AllWalkersMove
variable {V : Type*}

/-- Event on position trajectories `ℕ → Fin N → V` that every walker `j : Fin N` changes vertex
infinitely many times. -/
def allWalkersMoveIO (N : ℕ) : Set (ℕ → Fin N → V) :=
  {π | ∀ j : Fin N, ∀ m : ℕ, ∃ n ≥ m, π (n + 1) j ≠ π n j}

theorem allWalkersMoveIO_def (N : ℕ) :
    allWalkersMoveIO (V := V) N =
      {π | ∀ j : Fin N, ∀ m : ℕ, ∃ n ≥ m, π (n + 1) j ≠ π n j} := by rfl

theorem measurableSet_allWalkersMoveIO (V : Type*) [Countable V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (N : ℕ) : MeasurableSet (allWalkersMoveIO (V := V) N) := by
  have hd : MeasurableSet {p : V × V | p.1 ≠ p.2} := (by ext ⟨a, b⟩; simp [eq_comm] :
      {p : V × V | p.1 ≠ p.2} = (⋃ v : V, ({v} : Set V) ×ˢ ({v} : Set V))ᶜ) ▸
    (MeasurableSet.iUnion fun v ↦
      (measurableSet_singleton v).prod (measurableSet_singleton v)).compl
  rw [show allWalkersMoveIO (V := V) N = ⋂ j : Fin N, ⋂ m : ℕ, ⋃ n : {n : ℕ // m ≤ n},
      (fun π : ℕ → Fin N → V ↦ (π (n.1 + 1) j, π n.1 j)) ⁻¹' {p : V × V | p.1 ≠ p.2} by
    ext; simp [allWalkersMoveIO_def]]
  exact .iInter fun j ↦ .iInter fun _ ↦ .iUnion fun n ↦ hd.preimage
    (((measurable_pi_apply j).comp (measurable_pi_apply (n.1 + 1))).prodMk
      ((measurable_pi_apply j).comp (measurable_pi_apply n.1)))

private lemma stay_le_of_step_sum [Finite V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    {N : ℕ} {μ : Measure (AntSt V N)} [IsProbabilityMeasure μ]
    (s : AntSt V N) (j : Fin N) (outF : Finset V) (hne : outF.Nonempty) (f : V → AntSt V N)
    (hf_fst : ∀ u ∈ outF, (f u).1 = Function.update s.1 j u) (hno_loop : ∀ u ∈ outF, u ≠ s.1 j)
    (w : V → ℝ) (hw_pos : ∀ u, 0 < w u)
    (hstep : ∀ u ∈ outF, μ {f u} = ENNReal.ofReal ((1 / (N : ℝ)) * (w u / ∑ x ∈ outF, w x))) :
    μ {s' | s'.1 j = s.1 j} ≤ ENNReal.ofReal (1 - 1 / (N : ℝ)) := by
  classical
  have hden : 0 < ∑ x ∈ outF, w x := Finset.sum_pos (fun x _ ↦ hw_pos x) hne
  have hsum : ∑ u ∈ outF, μ {f u} = ENNReal.ofReal (1 / (N : ℝ)) := by
    rw [Finset.sum_congr rfl hstep, ← ENNReal.ofReal_sum_of_nonneg fun u _ ↦ mul_nonneg
      (by positivity) (div_nonneg (hw_pos u).le hden.le), ← Finset.mul_sum, ← Finset.sum_div,
      div_self hden.ne', mul_one]
  have hbi : ∑ u ∈ outF, μ {f u} ≤ μ {s' | s'.1 j ≠ s.1 j} := by
    rw [← measure_biUnion_finset (fun _ h₁ _ h₂ hn ↦ Set.disjoint_singleton.mpr fun e ↦ hn
        (by simpa [hf_fst _ h₁, hf_fst _ h₂] using congrFun (congrArg Prod.fst e) j))
      (fun _ _ ↦ MeasurableSet.of_discrete)]
    exact measure_mono fun _ hx ↦ by
      rcases Set.mem_iUnion₂.mp hx with ⟨u, hu, h⟩; rw [Set.mem_singleton_iff] at h; subst h
      simp [hf_fst u hu, hno_loop u hu]
  rw [show {s' : AntSt V N | s'.1 j = s.1 j} = {s' | s'.1 j ≠ s.1 j}ᶜ by ext; simp,
    prob_compl_eq_one_sub MeasurableSet.of_discrete, ← ENNReal.ofReal_one,
    ENNReal.ofReal_sub 1 (by positivity), ENNReal.ofReal_one]
  exact tsub_le_tsub_left (hsum ▸ hbi) 1
private lemma markovChainLaw_allWalkersMoveIO_eq_one [Finite V] {N : ℕ} [NeZero N]
    [MeasurableSpace V] [DiscreteMeasurableSpace V] (κ : Kernel (AntSt V N) (AntSt V N))
    [IsMarkovKernel κ] (GoodS : Set (AntSt V N)) (hGood_step : ∀ s ∈ GoodS, κ s GoodSᶜ = 0)
    (hstay : ∀ s ∈ GoodS, ∀ j : Fin N, κ s {s' | s'.1 j = s.1 j} ≤ ENNReal.ofReal (1 - 1 / (N : ℝ)))
    {ξ : AntSt V N} (hξ : ξ ∈ GoodS) :
    markovChainLaw (Measure.dirac ξ) κ {ω | (fun n ↦ (ω n).1) ∈ allWalkersMoveIO N} = 1 := by
  classical
  let _ := Fintype.ofFinite V; let P := markovChainLaw (Measure.dirac ξ) κ
  have hall_good : ∀ᵐ ω ∂P, ∀ n : ℕ, ω n ∈ GoodS := by
    have hs (n : ℕ) : ∀ᵐ ω ∂P, ω n ∈ GoodS → ω (n + 1) ∈ GoodS := by
      let Bad : Set (AntSt V N × AntSt V N) := {p | p.1 ∈ GoodS ∧ p.2 ∉ GoodS}
      rw [ae_iff, show {ω : ℕ → AntSt V N | ¬ (ω n ∈ GoodS → ω (n + 1) ∈ GoodS)} = (fun ω ↦
          (ω n, ω (n + 1))) ⁻¹' Bad by ext; simp [Bad], ← Measure.map_apply ((measurable_pi_apply
        n).prodMk (measurable_pi_apply (n + 1))) MeasurableSet.of_discrete,
        markovChainLaw_map_pair_succ, Measure.compProd_apply MeasurableSet.of_discrete]
      simp_rw [fun a ↦ show κ a (Prod.mk a ⁻¹' Bad) = 0 by by_cases ha : a ∈ GoodS <;> simp [Bad,
        ha, show Prod.mk a ⁻¹' Bad = if a ∈ GoodS then GoodSᶜ else ∅ by ext; simp [Bad, ha],
        hGood_step], lintegral_zero]
    filter_upwards [markovChainLaw_dirac_ae_apply_zero κ ξ, ae_all_iff.mpr hs] with ω h0 hs n
    induction n with | zero => exact h0 ▸ hξ | succ n ih => exact hs n ih
  let q : ℝ≥0∞ := ENNReal.ofReal (1 - 1 / (N : ℝ))
  have hq_lt : q < 1 := ENNReal.ofReal_lt_one.mpr
    (by linarith [div_pos zero_lt_one (Nat.cast_pos.mpr (NeZero.pos N) : (0 : ℝ) < N)])
  have hidle_null (j : Fin N) (m : ℕ) :
      P {ω | (∀ n, ω n ∈ GoodS) ∧ ∀ t ≥ m, (ω (t + 1)).1 j = (ω t).1 j} = 0 := by
    let B (k : ℕ) : Set (ℕ → AntSt V N) := {ω | (∀ t ≤ m + k, ω t ∈ GoodS) ∧
      ∀ t, m ≤ t → t < m + k → (ω (t + 1)).1 j = (ω t).1 j}
    have hB_m (k : ℕ) : MeasurableSet[Filtration.piLE (m + k)] (B k) := measurableSet_piLE_of_equiv
      (m + k) (fun w ↦ (∀ t, w t ∈ GoodS) ∧ ∀ t : Fin (m + k), m ≤ t.1 →
        (w t.succ).1 j = (w t.castSucc).1 j) MeasurableSet.of_discrete fun _ ↦
      ⟨fun ⟨g, i⟩ ↦ ⟨fun t ↦ g t.1 (Nat.le_of_lt_succ t.2), fun t h ↦ i t.1 h t.2⟩,
        fun ⟨g, i⟩ ↦ ⟨fun t h ↦ g ⟨t, Nat.lt_succ_of_le h⟩, fun t h1 h2 ↦ i ⟨t, h2⟩ h1⟩⟩
    have hB_b (k : ℕ) : P (B k) ≤ q ^ k := by
      induction k with
      | zero => simp [prob_le_one]
      | succ k ih =>
        let Bv (v : V) : Set (ℕ → AntSt V N) := B k ∩ {ω | (ω (m + k)).1 j = v}
        have hBv_m (v : V) : MeasurableSet[Filtration.piLE (m + k)] (Bv v) := (hB_m k).inter
          (measurableSet_piLE_of_equiv (m + k) (fun w ↦ (w (Fin.last (m + k))).1 j = v)
            MeasurableSet.of_discrete fun _ ↦ Iff.rfl)
        calc P (B (k + 1)) ≤ ∑ v : V, P (Bv v ∩ ((fun ω ↦ ω (m + k + 1)) ⁻¹' {s' | s'.1 j = v})) :=
              (measure_mono (s := B (k + 1)) (t := ⋃ v : V, Bv v ∩ ((fun ω ↦ ω (m + k + 1)) ⁻¹'
                  {s' | s'.1 j = v})) fun ω hω ↦ Set.mem_iUnion.mpr ⟨(ω (m + k)).1 j,
                ⟨⟨fun t ht ↦ hω.1 t (by omega), fun t h1 h2 ↦ hω.2 t h1 (by omega)⟩, rfl⟩,
                hω.2 (m + k) (Nat.le_add_right m k) (by omega)⟩).trans
                (measure_iUnion_fintype_le _ _)
          _ ≤ ∑ v : V, q * P (Bv v) := Finset.sum_le_sum fun v _ ↦ by
              rw [Measure.markovChainLaw_inter_preimage_eval_succ (Measure.dirac ξ) κ (m + k)
                (hBv_m v) MeasurableSet.of_discrete]
              exact (setLIntegral_mono' (Filtration.le _ (m + k) _ (hBv_m v)) fun ω hω ↦ hω.2 ▸
                hstay (ω (m + k)) (hω.1.1 (m + k) le_rfl) j).trans_eq (setLIntegral_const _ _)
          _ = q * P (B k) := by
              rw [← Finset.mul_sum, ← measure_biUnion_finset (f := Bv) (fun _ _ _ _ huv ↦
                Set.disjoint_left.mpr fun _ hu hv ↦ huv (hu.2.symm.trans hv.2))
                (fun v _ ↦ Filtration.le _ (m + k) _ (hBv_m v))]
              congr 2; ext; simp [Bv]
          _ ≤ q ^ (k + 1) := (mul_le_mul_right ih q).trans_eq (pow_succ' q k).symm
    exact le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq_lt) fun k ↦
      (measure_mono (s := {ω : ℕ → AntSt V N | (∀ n, ω n ∈ GoodS) ∧ ∀ t ≥ m,
          (ω (t + 1)).1 j = (ω t).1 j}) (t := B k) fun _ hω ↦ ⟨fun t _ ↦ hω.1 t,
        fun t ht _ ↦ hω.2 t ht⟩).trans (hB_b k)) bot_le
  refine (prob_compl_eq_zero_iff ((measurableSet_allWalkersMoveIO V N).preimage
      (measurable_fst_seq N))).mp (measure_mono_null (fun ω hω ↦ ?_) (measure_union_null
    (ae_iff.mp hall_good) (measure_iUnion_null fun j ↦ measure_iUnion_null (hidle_null j))))
  by_cases hg : ∀ n : ℕ, ω n ∈ GoodS
  · simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_ofPred_eq, allWalkersMoveIO_def,
      not_forall, not_exists, not_and, not_not] at hω
    rcases hω with ⟨j, m, hm⟩; exact Or.inr (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨m, hg, hm⟩⟩)
  · exact Or.inl hg

/-- Under `antAuxLaw` on a loopless digraph `D` with a closed vertex set `W` of positive
out-degree, every walker moves infinitely often almost surely. -/
theorem antAuxLaw_allWalkersMoveIO_eq_one [Finite V] (D : Digraph V) (hloop : D.IsLoopless)
    (N : ℕ) [NeZero N] (W₁ : ℕ → ℝ) (hW₁ : ∀ k, 0 < W₁ k)
    [MeasurableSpace V] [DiscreteMeasurableSpace V]
    {W : Set V} (hout : ∀ v ∈ W, ∃ w : V, D.Adj v w) (hclosed : ∀ u v : V, D.Adj u v → v ∈ W)
    {ξ : (Fin N → V) × (V → V → ℤ)} (hξ : ∀ j : Fin N, ξ.1 j ∈ W) :
    antAuxLaw D N W₁ hW₁ ξ {ω | (fun n ↦ (ω n).1) ∈ allWalkersMoveIO N} = 1 := by
  classical
  let _ := Fintype.ofFinite V; rw [antAuxLaw_def]
  exact markovChainLaw_allWalkersMoveIO_eq_one (antAuxKernel D N W₁ hW₁) {s | ∀ j, s.1 j ∈ W}
    (fun s hs ↦ (Set.biUnion_of_singleton _ ▸ measure_biUnion_null_iff (Set.to_countable _)).mpr
      fun _ hs' ↦ antAuxKernel_apply_eq_zero D N W₁ hW₁ (fun j ↦ hout _ (hs j))
        fun j u hadj heq ↦ hs' fun i ↦ heq ▸ if hij : i = j then by
          subst hij; simpa using hclosed _ _ hadj
        else by simpa [Function.update_of_ne hij] using hs i)
    (fun s hs j ↦ let ⟨w₀, hw₀⟩ := hout (s.1 j) (hs j); stay_le_of_step_sum s j
      (Finset.univ.filter (D.Adj (s.1 j) ·)) ⟨w₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw₀⟩⟩
      (fun u ↦ (Function.update s.1 j u, antAuxCrossUpdate s.2 (s.1 j) u)) (fun _ _ ↦ rfl)
      (fun u hu ↦ (hloop.ne_of_adj (Finset.mem_filter.mp hu).2).symm)
      (fun u ↦ W₁ (s.2 (s.1 j) u).toNat) (fun _ ↦ hW₁ _)
      (fun u hu ↦ by
        simpa using antAuxKernel_apply_step D hloop N W₁ hW₁ s (Finset.mem_filter.mp hu).2)) hξ

/-- Under `antLaw` on any finite graph `G` with nonempty neighbor sets, every walker moves
infinitely often almost surely. -/
theorem antLaw_allWalkersMoveIO_eq_one [Finite V] (G : SimpleGraph V)
    (hdeg : ∀ v : V, (G.neighborSet v).Nonempty) (N : ℕ) [NeZero N] (W₁ W₂ : ℕ → ℝ)
    (hW₁ : ∀ k, 0 < W₁ k) (hW₂ : ∀ k, 0 < W₂ k) [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (ξ : (Fin N → V) × (V → V → ℤ)) :
    antLaw G hdeg N W₁ W₂ hW₁ hW₂ ξ {ω | (fun n ↦ (ω n).1) ∈ allWalkersMoveIO N} = 1 := by
  classical
  let _ := Fintype.ofFinite V; rw [antLaw_def]
  exact markovChainLaw_allWalkersMoveIO_eq_one (antKernel G hdeg N W₁ W₂ hW₁ hW₂) Set.univ
    (fun _ _ ↦ by simp) (fun s _ j ↦ let ⟨w₀, hw₀⟩ := hdeg (s.1 j); stay_le_of_step_sum s j
      (G.neighborFinset (s.1 j)) ⟨w₀, (G.mem_neighborFinset _ _).mpr hw₀⟩
      (fun u ↦ (Function.update s.1 j u, antCrossUpdate s.2 (s.1 j) u)) (fun _ _ ↦ rfl)
      (fun u hu ↦ (G.ne_of_adj ((G.mem_neighborFinset _ _).mp hu)).symm)
      (fun u ↦ antSignedWeight W₁ W₂ (s.2 (s.1 j) u)) (fun _ ↦ antSignedWeight_pos hW₁ hW₂ _)
      (fun u hu ↦ by
        simpa using antKernel_apply_step G hdeg N W₁ W₂ hW₁ hW₂ s
          ((G.mem_neighborFinset _ _).mp hu))) trivial

end AllWalkersMove

/-! ### Section 2: Unicyclic Stopping Digraph Out-Degree Equals One -/
section UnicyclicOutDegree
open SimpleGraph
variable {V : Type*}

private lemma isDirectedCycle_three_le_length {D : Digraph V} (hori : D.IsOriented)
    {C : List V} (hC : D.IsDirectedCycle C) : 3 ≤ C.length := by
  by_contra h; rcases C with _ | ⟨u, _ | ⟨v, _ | _⟩⟩
  exacts [hC.ne_nil rfl, (Digraph.isOriented_iff.mp hori) hC.adj_getLast_head hC.adj_getLast_head,
    (Digraph.isOriented_iff.mp hori) (List.isChain_cons_cons.mp hC.isChain).1 hC.adj_getLast_head,
    by simp at h]
private lemma exists_walkOfChain {G : SimpleGraph V} :
    ∀ (t : List V) (a : V), (a :: t).IsChain G.Adj →
      ∃ p : G.Walk a ((a :: t).getLast (List.cons_ne_nil a t)), p.support = a :: t ∧
        (∀ e : Sym2 V, e ∈ p.edges ↔ ∃ u v : V, (u, v) ∈ (a :: t).zip t ∧ e = s(u, v))
  | [], _, _ => ⟨Walk.nil, rfl, by simp⟩
  | b :: t, a, hc => by
    have hp := List.isChain_cons_cons.mp hc; obtain ⟨p, hsup, hedg⟩ := exists_walkOfChain t b hp.2
    refine ⟨Walk.cons hp.1 (p.copy rfl (List.getLast_cons _).symm), by simp [hsup], fun e ↦ ?_⟩
    simp only [Walk.edges_cons, Walk.edges_copy, List.mem_cons, hedg, List.zip_cons_cons]
    exact ⟨(·.elim (⟨a, b, Or.inl rfl, ·⟩) fun ⟨u, v, h, e⟩ ↦ ⟨u, v, Or.inr h, e⟩),
      fun ⟨u, v, h, e⟩ ↦ h.elim (fun q ↦ Or.inl (by cases q; exact e)) (Or.inr ⟨u, v, ·, e⟩)⟩
private lemma zip_append_singleton (x : V) : ∀ (a : V) (t : List V) (ht : t ≠ []),
      (a :: t).zip (t ++ [x]) = (a :: t).zip t ++ [(t.getLast ht, x)]
  | _, [], ht => absurd rfl ht
  | _, [_], _ => rfl
  | _, b :: c :: s, _ => by
    simp only [List.cons_append, List.zip_cons_cons, List.getLast_cons (List.cons_ne_nil c s)]
    exact congrArg ((_, b) :: ·) (zip_append_singleton x b (c :: s) (List.cons_ne_nil c s))
private lemma isDirectedCycle_toUndirectedCircuit {G : SimpleGraph V} {D : Digraph V}
    (hori : D.IsOriented) (hle : D ≤ G.toDigraph) {C : List V} (hC : D.IsDirectedCycle C) :
    ∃ U : UndirectedCircuit G, (∀ v : V, v ∈ U.vertexSet ↔ v ∈ C) ∧
      (∀ e : Sym2 V, e ∈ U.edgeSet ↔ ∃ u v : V, (u, v) ∈ cycleListArcSet C ∧ e = s(u, v)) := by
  have hlen3 := isDirectedCycle_three_le_length hori hC
  rcases C with _ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩ <;> simp only [List.length_nil, List.length_cons]
    at hlen3 <;> try omega
  obtain ⟨p, hp_sup, hp_edg⟩ :=
    exists_walkOfChain (b :: c :: r) a (hC.isChain.imp fun _ _ h ↦ hle h)
  have hp_path : p.IsPath := Walk.IsPath.mk' (by rw [hp_sup]; exact hC.nodup)
  have hnot_mem : s((a :: b :: c :: r).getLast hC.ne_nil, a) ∉ p.edges := fun hm ↦ by
    have := p.length_support; rw [hp_sup] at this; simp only [List.length_cons] at this
    rw [Sym2.eq_swap] at hm; have := hp_path.length_eq_one_of_mem_edges hm; omega
  have hadjG : G.Adj ((a :: b :: c :: r).getLast hC.ne_nil) a := hle hC.adj_getLast_head
  refine ⟨UndirectedCircuit.ofWalk (.cons hadjG p) ((Walk.cons_isCycle_iff p hadjG).mpr
    ⟨hp_path, hnot_mem⟩), fun v ↦ ?_, fun e ↦ ?_⟩
  · rw [UndirectedCircuit.vertexSet_ofWalk, Walk.support_cons, hp_sup]
    exact ⟨(List.mem_cons.mp · |>.elim (· ▸ List.getLast_mem hC.ne_nil) id),
      List.mem_cons_of_mem _⟩
  · rw [UndirectedCircuit.edgeSet_ofWalk, Walk.edges_cons]; simp only [Set.mem_ofPred_eq,
      List.mem_cons]; simp_rw [mem_cycleListArcSet_iff]; rw [hp_edg, show (a :: b :: c :: r).rotate
        1 = (b :: c :: r) ++ [a] by simp [List.rotate_cons_succ],
      zip_append_singleton a a (b :: c :: r) (List.cons_ne_nil _ _)]
    simp only [List.mem_append, List.mem_singleton]
    exact ⟨(·.elim (⟨(b :: c :: r).getLast _, a, Or.inr rfl, ·⟩) fun ⟨u, v, huv, he⟩ ↦
      ⟨u, v, Or.inl huv, he⟩), fun ⟨u, v, huv, he⟩ ↦ huv.elim (fun h ↦ Or.inr ⟨u, v, h, he⟩)
      fun h ↦ by cases h; exact Or.inl he⟩
private lemma walk_in_undirectedCircuit {G : SimpleGraph V} (U : UndirectedCircuit G)
    {z₁ z₂ : V} (hz₁ : z₁ ∈ U.vertexSet) (hz₂ : z₂ ∈ U.vertexSet) :
    ∃ Q : G.Walk z₁ z₂, ∀ e ∈ Q.edges, e ∈ U.edgeSet := by
  classical
  obtain ⟨_, c, hc, hedge⟩ := U.exists_walk
  have hU_eq : U = UndirectedCircuit.ofWalk c hc :=
    UndirectedCircuit.ext (by rw [UndirectedCircuit.edgeSet_ofWalk, hedge])
  rw [hU_eq, UndirectedCircuit.vertexSet_ofWalk] at hz₁ hz₂
  refine ⟨(c.takeUntil z₁ hz₁).reverse.append (c.takeUntil z₂ hz₂), fun e he ↦ ?_⟩
  rw [Walk.edges_append, List.mem_append, Walk.edges_reverse, List.mem_reverse] at he; rw [← hedge]
  exact he.elim (Walk.edges_takeUntil_subset_edges c hz₁ ·)
    (Walk.edges_takeUntil_subset_edges c hz₂ ·)
private lemma cycleListArcSet_adj {D : Digraph V} {C : List V} (hC : D.IsDirectedCycle C)
    {u v : V} (huv : (u, v) ∈ cycleListArcSet C) : D.Adj u v := by
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp (mem_cycleListArcSet_iff.mp huv)
  simp only [List.length_zip, List.length_rotate, min_self] at hi
  rw [List.getElem_zip, List.getElem_rotate, Prod.mk.injEq] at hget; rcases hget with ⟨rfl, rfl⟩
  by_cases hlt : i + 1 < C.length
  · simpa [Nat.mod_eq_of_lt hlt] using (List.isChain_iff_getElem.mp hC.isChain) i hlt
  · rw [show C[(i + 1) % C.length]'(Nat.mod_lt _ hC.isDirectedPath.length_pos) =
        C[0]'hC.isDirectedPath.length_pos by congr 1; simp [show i + 1 = C.length by omega],
      show C[i] = C.getLast hC.ne_nil by rw [List.getLast_eq_getElem]; congr 1; omega,
      show C[0] = C.head hC.ne_nil from (List.head_eq_getElem_zero hC.ne_nil).symm]
    exact hC.adj_getLast_head
private lemma cycleListArcSet_unique_out {C : List V} (hnd : C.Nodup) {v w₁ w₂ : V}
    (h₁ : (v, w₁) ∈ cycleListArcSet C) (h₂ : (v, w₂) ∈ cycleListArcSet C) : w₁ = w₂ := by
  obtain ⟨i₁, hi₁, hg₁⟩ := List.mem_iff_getElem.mp (mem_cycleListArcSet_iff.mp h₁)
  obtain ⟨i₂, hi₂, hg₂⟩ := List.mem_iff_getElem.mp (mem_cycleListArcSet_iff.mp h₂)
  simp only [List.length_zip, List.length_rotate, min_self] at hi₁ hi₂
  rw [List.getElem_zip, List.getElem_rotate, Prod.mk.injEq] at hg₁ hg₂
  obtain rfl : i₁ = i₂ := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd)
    (hg₁.1.trans hg₂.1.symm) : (⟨i₁, hi₁⟩ : Fin C.length) = ⟨i₂, hi₂⟩)
  exact hg₁.2.symm.trans hg₂.2
private lemma exists_directedCycle_from_seq [Finite V] {D : Digraph V}
    (seq : ℕ → V) (hadj : ∀ n : ℕ, D.Adj (seq n) (seq (n + 1))) :
    ∃ a b : ℕ, a < b ∧ (∀ i j : ℕ, i < b → j < b → seq i = seq j → i = j) ∧ seq a = seq b ∧
      D.IsDirectedCycle ((List.range (b - a)).map fun k ↦ seq (a + k)) := by
  classical
  have hrep : ∃ b : ℕ, ∃ a < b, seq a = seq b :=
    let ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite seq
    (lt_or_gt_of_ne hij).elim (⟨j, i, ·, heq⟩) (⟨i, j, ·, heq.symm⟩)
  let b := Nat.find hrep; obtain ⟨a, hab, hseq_eq⟩ := Nat.find_spec hrep
  have hinj (i j : ℕ) (hi : i < b) (hj : j < b) (heq : seq i = seq j) : i = j := by_contra fun h ↦
    (lt_or_gt_of_ne h).elim (Nat.find_min hrep hj ⟨i, ·, heq⟩)
      (Nat.find_min hrep hi ⟨j, ·, heq.symm⟩)
  refine ⟨a, b, hab, hinj, hseq_eq, fun hn ↦ ?_,
    List.nodup_iff_injective_getElem.mpr fun ⟨i, hi⟩ ⟨j, hj⟩ heq ↦ ?_,
    List.isChain_iff_getElem.mpr fun i hi ↦ ?_, ?_⟩
  · have := congrArg List.length hn; simp at this; omega
  · simp only [List.length_map, List.length_range] at hi hj
    simp only [List.getElem_map, List.getElem_range] at heq
    exact Fin.ext (Nat.add_left_cancel (hinj (a + i) (a + j) (by omega) (by omega) heq))
  · simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range] at hi ⊢
    simpa [Nat.add_assoc] using hadj (a + i)
  · rw [List.getLast_eq_getElem, List.head_eq_getElem_zero]; simp only [List.length_map,
      List.length_range, List.getElem_map, List.getElem_range, Nat.add_zero,
      show a + (b - a - 1) = b - 1 by omega, hseq_eq]
    simpa [show b - 1 + 1 = b by omega] using hadj (b - 1)
private lemma exists_walk_to_unique_circuit [Finite V] {G : SimpleGraph V} {D : Digraph V}
    (hori : D.IsOriented) (hleG : D ≤ G.toDigraph) (huniq : Subsingleton (UndirectedCircuit G))
    (U₁ : UndirectedCircuit G) {v w : V} (hw : D.Adj v w) (seq : ℕ → V) (h0 : seq 0 = v)
    (hw1 : seq 1 = w) (hadj : ∀ n : ℕ, D.Adj (seq n) (seq (n + 1))) :
    ∃ (m : ℕ) (pw : G.Walk w (seq m)) (p0 : G.Walk v (seq m)), 1 ≤ m ∧ seq m ∈ U₁.vertexSet ∧
      s(v, w) ∉ pw.edges ∧ (v ∉ U₁.vertexSet → ∀ u : V, u ≠ w → s(v, u) ∉ p0.edges) := by
  classical
  have hwalk (k₁ k₂ : ℕ) (hk : k₁ ≤ k₂) : ∃ p : G.Walk (seq k₁) (seq k₂),
      ∀ e ∈ p.edges, ∃ i : ℕ, k₁ ≤ i ∧ i < k₂ ∧ e = s(seq i, seq (i + 1)) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk; induction d with
    | zero => exact ⟨Walk.nil, by simp⟩
    | succ d ih =>
      obtain ⟨p, hp⟩ := ih (Nat.le_add_right k₁ d)
      have hadjG : G.Adj (seq (k₁ + d)) (seq (k₁ + d + 1)) := hleG (hadj (k₁ + d))
      refine ⟨p.append (Walk.cons hadjG .nil), fun e he ↦ ?_⟩
      simp only [Walk.edges_append, Walk.edges_cons, Walk.edges_nil, List.mem_append,
        List.mem_singleton] at he
      exact he.elim (fun h ↦ let ⟨i, h1, h2, e⟩ := hp _ h; ⟨i, h1, Nat.lt_succ_of_lt h2, e⟩)
        (⟨k₁ + d, Nat.le_add_right k₁ d, Nat.lt_succ_self _, ·⟩)
  obtain ⟨a, b, hab, hinj, heq, hC⟩ := exists_directedCycle_from_seq seq hadj
  obtain ⟨U, hUV, _⟩ := isDirectedCycle_toUndirectedCircuit hori hleG hC
  have hmem_a : seq a ∈ U₁.vertexSet := by
    rw [← huniq.elim U U₁, hUV]; exact List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), rfl⟩
  have hhit : ∃ k : ℕ, 1 ≤ k ∧ seq k ∈ U₁.vertexSet := if ha0 : a = 0 then
    ⟨b, by omega, by rw [← heq, ha0]; exact ha0 ▸ hmem_a⟩ else ⟨a, by omega, hmem_a⟩
  let m := Nat.find hhit; obtain ⟨hm1, hmU⟩ := Nat.find_spec hhit
  have hm_le_b : m ≤ b := if ha0 : a = 0 then Nat.find_le ⟨by omega, by
    rw [← heq, ha0]; exact ha0 ▸ hmem_a⟩ else (Nat.find_le ⟨by omega, hmem_a⟩).trans hab.le
  have hno_ret (k : ℕ) (hk1 : 1 ≤ k) (hkm : k < m) (hkv : seq k = v) : False := by
    have := hinj 0 k (by omega) (lt_of_lt_of_le hkm hm_le_b) (h0.trans hkv.symm); omega
  obtain ⟨pw0, hpw0⟩ := hwalk 1 m hm1; obtain ⟨p00, hp00⟩ := hwalk 0 m (Nat.zero_le m)
  refine ⟨m, pw0.copy hw1 rfl, p00.copy h0 rfl, hm1, hmU, fun hm ↦ ?_, fun hvU u hu_ne hm ↦ ?_⟩
  · rcases hpw0 s(v, w) (Walk.edges_copy _ _ _ ▸ hm) with ⟨i, hi1, him, heqi⟩
    rcases Sym2.eq_iff.mp heqi with ⟨h1', _⟩ | ⟨h1', h2'⟩
    · exact hno_ret i hi1 him h1'.symm
    · by_cases him1 : i + 1 < m; · exact hno_ret (i + 1) (by omega) him1 h1'.symm
      · have hi1_eq := hinj 1 i (by omega) (lt_of_lt_of_le him hm_le_b) (hw1.trans h2')
        exact (Digraph.isOriented_iff.mp hori) hw (by
          rw [← hw1, show v = seq (1 + 1) by rw [← hi1_eq] at h1'; exact h1']; exact hadj 1)
  · rcases hp00 s(v, u) (Walk.edges_copy _ _ _ ▸ hm) with ⟨i, _, him, heqi⟩
    rcases Nat.eq_zero_or_pos i with rfl | hi_pos
    · rw [h0, hw1] at heqi; rcases Sym2.eq_iff.mp heqi with ⟨_, h2'⟩ | ⟨h1', _⟩
      exacts [hu_ne h2', (hleG hw).ne h1']
    · have hne_i1 : seq (i + 1) ≠ v := if him1 : i + 1 < m then hno_ret (i + 1) (by omega) him1
        else fun heqv ↦ hvU ((heqv.symm.trans (congrArg seq (by omega : i + 1 = m))) ▸ hmU)
      rcases Sym2.eq_iff.mp heqi with ⟨h1', _⟩ | ⟨h1', _⟩
      exacts [hno_ret i hi_pos him h1'.symm, hne_i1 h1'.symm]

/-- If `G` is finite and unicyclic (`Subsingleton (UndirectedCircuit G)`), then every vertex
`v ∈ antStopVerts G x c` of the stopping digraph has out-degree equal to `1`. -/
theorem antStopDigraph_outDegree_eq_one_of_unicyclic [Fintype V] (G : SimpleGraph V)
    (huniq : Subsingleton (UndirectedCircuit G)) {N : ℕ} {x₀ x : Fin N → V}
    {c : V → V → ℤ} (hinv : HasAntFlowInvariant G N x₀ x c)
    (hstop : antEndSet x ⊆ antStrongSet N c) {v : V} (hv : v ∈ antStopVerts G x c) :
    (antStopDigraph G x c).outDegree v = 1 := by
  classical
  obtain ⟨hanti, _, _⟩ := hasAntFlowInvariant_parts hinv
  obtain ⟨hout, hclosed, _, _⟩ := stopDigraph_closed_props G hinv hstop
  let D := antStopDigraph G x c; have hori : D.IsOriented := antStopDigraph_isOriented G x hanti
  have hleG : D ≤ G.toDigraph := fun _ _ h ↦ ((antStopDigraph_adj G x c _ _).mp h).2.2.1
  have hge1 : 1 ≤ D.outDegree v := antStopDigraph_outDegree_ge_one_of_invariant G hinv hstop hv
  by_contra hne1; have hge2 : 2 ≤ D.outDegree v := by change D.outDegree v ≠ 1 at hne1; omega
  obtain ⟨w₁, hw₁, w₂, hw₂, hne⟩ := Finset.one_lt_card.mp (D.outDegree_eq_card_filter v ▸ hge2)
  have hadj₁ : D.Adj v w₁ := (Finset.mem_filter.mp hw₁).2
  have hadj₂ : D.Adj v w₂ := (Finset.mem_filter.mp hw₂).2
  let nextV (u : V) : V := if hu : u ∈ antStopVerts G x c then (hout u hu).choose else u
  have hnext {u : V} (hu : u ∈ antStopVerts G x c) : D.Adj u (nextV u) := by
    simp only [nextV, hu, ↓reduceDIte]; exact (hout u hu).choose_spec
  let seqOf (w : V) : ℕ → V | 0 => v | k + 1 => nextV^[k] w
  have hseq_mem (w : V) (hw : D.Adj v w) (n : ℕ) : seqOf w n ∈ antStopVerts G x c := by
    cases n with | zero => exact hv | succ k => induction k with
      | zero => exact hclosed _ _ hw
      | succ k ih => simpa [seqOf, Function.iterate_succ_apply'] using hclosed _ _ (hnext ih)
  have hseq_adj (w : V) (hw : D.Adj v w) (n : ℕ) : D.Adj (seqOf w n) (seqOf w (n + 1)) := by
    cases n with | zero => exact hw | succ k =>
      simpa [seqOf, Function.iterate_succ_apply'] using hnext (hseq_mem w hw (k + 1))
  obtain ⟨a₁, b₁, _, _, _, hC₁⟩ := exists_directedCycle_from_seq (seqOf w₁) (hseq_adj w₁ hadj₁)
  let C₁ := (List.range (b₁ - a₁)).map fun k ↦ seqOf w₁ (a₁ + k)
  obtain ⟨U₁, _, hU₁E⟩ := isDirectedCycle_toUndirectedCircuit hori hleG (hC₁ : D.IsDirectedCycle C₁)
  have h_edge_mem_U₁ (w : V) (hw : D.Adj v w) : s(v, w) ∈ U₁.edgeSet := by
    by_contra hnot
    have hbridge : G.IsBridge s(v, w) := (isBridge_iff_forall_cycle_notMem (hleG hw)).mpr
      fun _ p hp hmem ↦ hnot (by
        rw [← huniq.elim (UndirectedCircuit.ofWalk p hp) U₁, UndirectedCircuit.edgeSet_ofWalk]
        exact hmem)
    obtain ⟨m, pw, _, _, hmU, hnot_pw, _⟩ :=
      exists_walk_to_unique_circuit hori hleG huniq U₁ hw (seqOf w) rfl rfl (hseq_adj w hw)
    by_cases hvU : v ∈ U₁.vertexSet
    · obtain ⟨pu, hpu⟩ := walk_in_undirectedCircuit U₁ hmU hvU
      have hm := (isBridge_iff_forall_walk_mem_edges.mp hbridge) (pw.append pu).reverse
      rw [Walk.edges_reverse, List.mem_reverse, Walk.edges_append, List.mem_append] at hm
      exact hm.elim hnot_pw fun hm' ↦ hnot (hpu _ hm')
    · let w' := if w = w₁ then w₂ else w₁
      have hww' : w ≠ w' := by dsimp only [w']; split_ifs with h <;> simp [h, hne]
      have hw' : D.Adj v w' := by dsimp only [w']; split_ifs <;> assumption
      obtain ⟨m', _, p0m', _, hm'U, _, hnot_p0⟩ :=
        exists_walk_to_unique_circuit hori hleG huniq U₁ hw' (seqOf w') rfl rfl (hseq_adj w' hw')
      obtain ⟨pu, hpu⟩ := walk_in_undirectedCircuit U₁ hmU hm'U
      have hm := (isBridge_iff_forall_walk_mem_edges.mp hbridge)
        (pw.append (pu.append p0m'.reverse)).reverse
      simp only [Walk.edges_reverse, List.mem_reverse, Walk.edges_append, List.mem_append] at hm
      rcases hm with h1 | (h2 | h3); exacts [hnot_pw h1, hnot (hpu _ h2), hnot_p0 hvU w hww' h3]
  have hmem_arc {w : V} (hw : D.Adj v w) : (v, w) ∈ cycleListArcSet C₁ := by
    rcases (hU₁E s(v, w)).mp (h_edge_mem_U₁ w hw) with ⟨u₁, u₂, hu, heq⟩
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hu, absurd (cycleListArcSet_adj hC₁ hu) ((Digraph.isOriented_iff.mp hori) hw)]
  exact hne (cycleListArcSet_unique_out hC₁.nodup (hmem_arc hadj₁) (hmem_arc hadj₂))

end UnicyclicOutDegree

/-! ### Section 3: Deterministic 1-Factor Cycle Decomposition on
`antAuxGoodTrajSet ∩ allWalkersMoveIO` -/
section DeterministicCycleDecomp
variable {V : Type*}

private lemma mem_of_mem_cycleListArcSet {C : List V} {u v : V}
    (h : (u, v) ∈ cycleListArcSet C) : u ∈ C ∧ v ∈ C :=
  let ⟨hu, hv⟩ := List.of_mem_zip (mem_cycleListArcSet_iff.mp h); ⟨hu, List.mem_rotate.mp hv⟩
private lemma antInfArcDigraph_le_of_good {D : Digraph V} {N : ℕ} {π : ℕ → Fin N → V}
    (hgood : π ∈ antAuxGoodTrajSet D N) : antInfArcDigraph π ≤ D := by
  intro u v huv; rw [antInfArcDigraph_adj] at huv; obtain ⟨n, _, j, hnj, hnj1⟩ := huv.2 0
  rcases latticeDigraph_adj.mp ((mem_antAuxGoodTrajSet_iff.mp hgood) n) with ⟨j₀, hfix, hadj⟩
  obtain rfl : j = j₀ := by_contra fun hjne ↦ huv.1 (hnj.symm.trans ((hfix j hjne).trans hnj1))
  simpa [hnj, hnj1] using hadj
private lemma antInfArcDigraph_mem_antInfVertices {N : ℕ} {π : ℕ → Fin N → V} {u v : V}
    (h : (antInfArcDigraph π).Adj u v) : u ∈ antInfVertices π ∧ v ∈ antInfVertices π := by
  rw [antInfArcDigraph_adj] at h
  exact ⟨mem_antInfVertices_iff_forall_exists.mpr fun m ↦ let ⟨n, hn, j, a, _⟩ := h.2 m;
      ⟨n, hn, j, a⟩, mem_antInfVertices_iff_forall_exists.mpr fun m ↦
      let ⟨n, hn, j, _, b⟩ := h.2 m; ⟨n + 1, Nat.le_succ_of_le hn, j, b⟩⟩
private lemma walker_exists_out_in [Finite V] {N : ℕ} {π : ℕ → Fin N → V}
    (hmove : π ∈ allWalkersMoveIO N) :
    (∀ v ∈ antInfVertices π, ∃ w : V, (antInfArcDigraph π).Adj v w) ∧
    (∀ w ∈ antInfVertices π, ∃ v : V, (antInfArcDigraph π).Adj v w) := by
  classical
  refine ⟨fun v hv ↦ ?_, fun w hw ↦ ?_⟩
  · rcases mem_antInfVertices_iff.mp hv with ⟨j, hj⟩
    choose fn hg heq hne using show ∀ m, ∃ n ≥ m, π n j = v ∧ π (n + 1) j ≠ v from fun m ↦ by
      obtain ⟨n₁, hn₁, h1v⟩ := hj m; obtain ⟨n₂, hn12, h2ne⟩ := hmove j n₁
      let S := (Finset.Icc n₁ n₂).filter (π · j = v)
      have hS : S.Nonempty := ⟨n₁, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hn12⟩, h1v⟩⟩
      let n := S.max' hS; have hm := Finset.mem_filter.mp (Finset.max'_mem S hS)
      have hI := Finset.mem_Icc.mp hm.1; refine ⟨n, hn₁.trans hI.1, hm.2, fun hnv ↦ ?_⟩
      by_cases hl : n = n₂; · exact h2ne (by rw [← hl, hnv, hm.2])
      · have := Finset.le_max' S (n + 1) (Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, lt_of_le_of_ne hI.2 hl⟩, hnv⟩); omega
    obtain ⟨w, hw⟩ := Finite.exists_infinite_fiber fun m ↦ π (fn m + 1) j
    exact ⟨w, (antInfArcDigraph_adj π v w).mpr
      ⟨fun h ↦ hne _ (hw.nonempty.some.2.trans h.symm), fun m ↦
      let ⟨k, hk, hgt⟩ := Set.infinite_iff_exists_gt.mp (Set.infinite_coe_iff.mp hw) m
      ⟨fn k, hgt.le.trans (hg k), j, heq k, hk⟩⟩⟩
  · rcases mem_antInfVertices_iff.mp hw with ⟨j, hj⟩
    choose fn hg hne heq using show ∀ m, ∃ n ≥ m, π n j ≠ w ∧ π (n + 1) j = w from fun m ↦ by
      obtain ⟨n₁, _, h1ne⟩ := hmove j m; obtain ⟨n₂, hn₂, h2w⟩ := hj (n₁ + 1)
      let S := (Finset.Ioc n₁ n₂).filter (π · j = w)
      have hS : S.Nonempty := ⟨n₂, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hn₂, le_rfl⟩, h2w⟩⟩
      let k := S.min' hS; have hm := Finset.mem_filter.mp (Finset.min'_mem S hS)
      have hk := (Finset.mem_Ioc.mp hm.1).1
      refine ⟨k - 1, by omega, fun heq ↦ ?_, by rw [Nat.sub_add_cancel (by omega)]; exact hm.2⟩
      by_cases hf : k = n₁ + 1
      · rw [show k - 1 = n₁ by omega] at heq; exact h1ne (by rw [← hf, hm.2, heq])
      · have := Finset.min'_le S (k - 1) (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
          ⟨by omega, (Nat.sub_le _ _).trans (Finset.mem_Ioc.mp hm.1).2⟩, heq⟩); omega
    obtain ⟨v, hv⟩ := Finite.exists_infinite_fiber fun m ↦ π (fn m) j
    exact ⟨v, (antInfArcDigraph_adj π v w).mpr
      ⟨fun h ↦ hne _ (hv.nonempty.some.2.trans h), fun m ↦
      let ⟨k, hk, hgt⟩ := Set.infinite_iff_exists_gt.mp (Set.infinite_coe_iff.mp hv) m
      ⟨fn k, hgt.le.trans (hg k), j, hk, heq k⟩⟩⟩

/-- Deterministic 1-factor directed cycle decomposition: any trajectory
`π ∈ antAuxGoodTrajSet D N ∩ allWalkersMoveIO N` on a finite digraph `D` with no two
distinct infinitely crossed outgoing arcs at any vertex belongs to `antAuxTrapSet D N`. -/
theorem antAuxTrapSet_of_no_double_out_arc [Finite V] (D : Digraph V)
    {N : ℕ} [NeZero N] {π : ℕ → Fin N → V} (hgood : π ∈ antAuxGoodTrajSet D N)
    (hmove : π ∈ allWalkersMoveIO N)
    (hdeg1 : ∀ z w₁ w₂ : V, D.Adj z w₁ → D.Adj z w₂ →
      (antInfArcDigraph π).Adj z w₁ → (antInfArcDigraph π).Adj z w₂ → w₁ = w₂) :
    π ∈ antAuxTrapSet D N := by
  classical
  let _ := Fintype.ofFinite V
  let Vinf := antInfVertices π; let Dinf := antInfArcDigraph π; let Dsub := Dinf.induce Vinf
  have hleD : Dinf ≤ D := antInfArcDigraph_le_of_good hgood
  have hVne : Vinf.Nonempty := let ⟨v, hv⟩ := Finite.exists_infinite_fiber (fun n ↦ π n 0)
    ⟨v, mem_antInfVertices_iff.mpr ⟨0, fun m ↦
      let ⟨n, a, b⟩ := Set.infinite_iff_exists_gt.mp (Set.infinite_coe_iff.mp hv) m; ⟨n, b.le, a⟩⟩⟩
  obtain ⟨hout_inf, hin_inf⟩ := walker_exists_out_in hmove
  have h_uniq (v w₁ w₂ : V) (h₁ : Dinf.Adj v w₁) (h₂ : Dinf.Adj v w₂) : w₁ = w₂ :=
    hdeg1 v w₁ w₂ (hleD h₁) (hleD h₂) h₁ h₂
  have hout_sub (v : Vinf) : 1 ≤ Dsub.outDegree v := let ⟨w, hw⟩ := hout_inf v.1 v.2
    Digraph.outDegree_pos_iff.mpr ⟨⟨w, (antInfArcDigraph_mem_antInfVertices hw).2⟩,
      Digraph.induce_adj.mpr hw⟩
  have hout_eq1 (v : Vinf) : Dsub.outDegree v = 1 := le_antisymm (by
    rw [Digraph.outDegree_eq_card_filter, Finset.card_le_one]
    exact fun _ h₁ _ h₂ ↦ Subtype.ext (h_uniq v.1 _ _ (Digraph.induce_adj.mp
      (Finset.mem_filter.mp h₁).2) (Digraph.induce_adj.mp (Finset.mem_filter.mp h₂).2)))
    (hout_sub v)
  have hin_sub (w : Vinf) : 1 ≤ Dsub.inDegree w := let ⟨v, hv⟩ := hin_inf w.1 w.2
    Digraph.inDegree_pos_iff.mpr ⟨⟨v, (antInfArcDigraph_mem_antInfVertices hv).1⟩,
      Digraph.induce_adj.mpr hv⟩
  have hin_eq1 (w : Vinf) : Dsub.inDegree w = 1 := by
    have hsum : ∑ _u : Vinf, (1 : ℕ) = ∑ u : Vinf, Dsub.inDegree u := by
      rw [← Digraph.sum_outDegree_eq_sum_inDegree]
      exact Finset.sum_congr rfl fun v _ ↦ (hout_eq1 v).symm
    by_contra hne1; exact absurd hsum (Finset.sum_lt_sum (fun u _ ↦ hin_sub u)
      ⟨w, Finset.mem_univ w, Nat.lt_of_le_of_ne (hin_sub w) (Ne.symm hne1)⟩).ne
  let nextFun (v : Vinf) : Vinf := (Digraph.outDegree_pos_iff.mp (hout_sub v)).choose
  have hnext_adj (v : Vinf) : Dsub.Adj v (nextFun v) :=
    (Digraph.outDegree_pos_iff.mp (hout_sub v)).choose_spec
  have hnext_surj : Function.Surjective nextFun := fun w ↦ by
    obtain ⟨v, hv⟩ := Digraph.inDegree_pos_iff.mp (hin_eq1 w ▸ Nat.zero_lt_one)
    exact ⟨v, Subtype.ext (h_uniq v.1 (nextFun v).1 w.1
      (Digraph.induce_adj.mp (hnext_adj v)) (Digraph.induce_adj.mp hv))⟩
  obtain ⟨Cs, _, hCs_cyc, hCs_disj, hCs_cov, _⟩ := (show Dsub.IsOneFactor (Equiv.ofBijective
    nextFun (Finite.surjective_iff_bijective.mp hnext_surj)) from
    hnext_adj).exists_cycle_decomposition
  let K := Cs.length; let C (i : Fin K) : List V := (Cs[i.1]).map Subtype.val
  have hK1 : 1 ≤ K := let ⟨v₀, hv₀⟩ := hVne; let ⟨C₀, hC₀, _⟩ := hCs_cov ⟨v₀, hv₀⟩
    List.length_pos_of_ne_nil (List.ne_nil_of_mem hC₀)
  have hC_Dinf (i : Fin K) : Dinf.IsDirectedCycle (C i) :=
    (hCs_cyc (Cs[i.1]) (List.getElem_mem ..)).map_subtypeVal
  have hC_disj (i j : Fin K) (hij : i ≠ j) : List.Disjoint (C i) (C j) := fun v hvi hvj ↦ by
    rcases List.mem_map.mp hvi with ⟨a, ha, rfl⟩; rcases List.mem_map.mp hvj with ⟨b, hb, hab⟩
    obtain rfl : a = b := Subtype.ext hab.symm
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    exacts [(List.pairwise_iff_getElem.mp hCs_disj) i.1 j.1 i.2 j.2 hlt ha hb,
      (List.pairwise_iff_getElem.mp hCs_disj) j.1 i.1 j.2 i.2 hgt hb ha]
  have hV_eq : antInfVertices π = ⋃ i : Fin K, {v : V | v ∈ C i} := by
    ext v; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, C, List.mem_map]
    refine ⟨fun hv ↦ ?_, fun ⟨i, u, _, heq⟩ ↦ heq ▸ u.2⟩
    obtain ⟨C₀, hC₀, hvC₀⟩ := hCs_cov ⟨v, hv⟩; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hC₀
    exact ⟨⟨i, hi⟩, ⟨v, hv⟩, hvC₀, rfl⟩
  have hE_eq : (antInfArcDigraph π).arcSet = ⋃ i : Fin K, cycleListArcSet (C i) := by
    ext ⟨u, v⟩; simp only [Digraph.mem_arcSet_iff, Set.mem_iUnion]
    refine ⟨fun huv ↦ ?_, fun ⟨i, hm⟩ ↦ cycleListArcSet_adj (hC_Dinf i) hm⟩
    obtain ⟨C₀, hC₀, huC₀⟩ := hCs_cov ⟨u, (antInfArcDigraph_mem_antInfVertices huv).1⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hC₀
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp huC₀
    let w := (Cs[i][(idx + 1) % Cs[i].length]'(Nat.mod_lt _
      (hCs_cyc Cs[i] (List.getElem_mem ..)).isDirectedPath.length_pos)).1
    have harc : (u, w) ∈ cycleListArcSet (C ⟨i, hi⟩) := mem_cycleListArcSet_iff.mpr
      (List.mem_iff_getElem.mpr ⟨idx, by simp [C, hidx], by
        simp only [C, List.getElem_zip, List.getElem_map, List.getElem_rotate, List.length_map]
        exact Prod.ext (congrArg Subtype.val hget) rfl⟩)
    exact ⟨⟨i, hi⟩, h_uniq u w v (cycleListArcSet_adj (hC_Dinf ⟨i, hi⟩) harc) huv ▸ harc⟩
  have hKN : K ≤ N := by
    let vOfC (i : Fin K) : Vinf := ⟨(C i).head (hC_Dinf i).ne_nil, by
      change _ ∈ antInfVertices π; rw [hV_eq]; exact Set.mem_iUnion.mpr ⟨i, List.head_mem _⟩⟩
    let jOfC (i : Fin K) : Fin N := (mem_antInfVertices_iff.mp (vOfC i).2).choose
    have hj_io (i : Fin K) : ∀ m, ∃ n ≥ m, π n (jOfC i) = (vOfC i).1 :=
      (mem_antInfVertices_iff.mp (vOfC i).2).choose_spec
    have hj_inj : Function.Injective jOfC := fun i₁ i₂ hij ↦ by
      let j := jOfC i₁
      choose mfun hmfun using show ∀ p : V × V, ∃ m, (p.1 ≠ p.2 ∧ ¬ Dinf.Adj p.1 p.2) →
          ∀ n ≥ m, ¬ (π n j = p.1 ∧ π (n + 1) j = p.2) from fun ⟨u, v⟩ ↦ by
        by_cases hc : u ≠ v ∧ ¬ Dinf.Adj u v
        · have hn : ¬ ∀ m, ∃ n ≥ m, ∃ k : Fin N, π n k = u ∧ π (n + 1) k = v :=
            fun hall ↦ hc.2 ((antInfArcDigraph_adj π u v).mpr ⟨hc.1, hall⟩)
          push Not at hn; obtain ⟨m, hm⟩ := hn; exact ⟨m, fun _ n hn hp ↦ hm n hn j hp.1 hp.2⟩
        · exact ⟨0, fun h ↦ absurd h hc⟩
      obtain ⟨n₁, _, hn₁v⟩ := hj_io i₁ (Finset.univ.sup mfun)
      obtain ⟨n₂, hn₂, hn₂v⟩ := (show ∀ m, ∃ n ≥ m, π n j = (vOfC i₂).1 from
        fun m ↦ by rw [show j = jOfC i₂ from hij]; exact hj_io i₂ m) n₁
      have hstay (t : ℕ) : π (n₁ + t) j ∈ C i₁ := by
        induction t with
        | zero => rw [Nat.add_zero, hn₁v]; exact List.head_mem (hC_Dinf i₁).ne_nil
        | succ t ih =>
          by_cases heq : π (n₁ + t) j = π (n₁ + t + 1) j; · rwa [← Nat.add_assoc, ← heq]
          · have hadj_mem : (π (n₁ + t) j, π (n₁ + t + 1) j) ∈ (antInfArcDigraph π).arcSet :=
              Digraph.mem_arcSet_iff.mpr (by_contra fun hn ↦ hmfun (_, _) ⟨heq, hn⟩ (n₁ + t)
                ((Finset.le_sup (Finset.mem_univ _)).trans (by omega)) ⟨rfl, rfl⟩)
            obtain ⟨i', hi'⟩ := Set.mem_iUnion.mp (hE_eq ▸ hadj_mem)
            obtain ⟨_, hv'⟩ := mem_of_mem_cycleListArcSet hi'
            obtain rfl : i₁ = i' := by_contra fun hne ↦
              hC_disj i₁ i' hne ih (mem_of_mem_cycleListArcSet hi').1
            simpa [← Nat.add_assoc] using hv'
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn₂; by_contra hne
      exact hC_disj i₁ i₂ hne (hn₂v ▸ hstay d) (List.head_mem _)
    exact (Fintype.card_fin K).symm ▸ (Fintype.card_le_of_injective jOfC hj_inj).trans_eq
      (Fintype.card_fin N)
  rw [antAuxTrapSet_def]
  exact ⟨hgood, K, C, hK1, hKN, fun i ↦ (hC_Dinf i).mono hleD, hC_disj, hV_eq, hE_eq⟩

/-- In a unicyclic finite graph `G`, every trajectory in
`antAuxGoodTrajSet D N ∩ allWalkersMoveIO N` for `D = antStopDigraph G x c` belongs to
`antAuxTrapSet D N`. -/
theorem antAuxTrapSet_of_unicyclic_mem [Fintype V] (G : SimpleGraph V)
    (huniq : Subsingleton (UndirectedCircuit G)) {N : ℕ} [NeZero N]
    {x₀ x : Fin N → V} {c : V → V → ℤ} (hinv : HasAntFlowInvariant G N x₀ x c)
    (hstop : antEndSet x ⊆ antStrongSet N c) {π : ℕ → Fin N → V}
    (hgood : π ∈ antAuxGoodTrajSet (antStopDigraph G x c) N) (hmove : π ∈ allWalkersMoveIO N) :
    π ∈ antAuxTrapSet (antStopDigraph G x c) N := by
  classical
  refine antAuxTrapSet_of_no_double_out_arc (antStopDigraph G x c) hgood hmove
    fun z _ _ h₁ h₂ _ _ ↦ ?_
  obtain ⟨w₀, hw₀⟩ := Finset.card_eq_one.mp ((antStopDigraph G x c).outDegree_eq_card_filter z ▸
    antStopDigraph_outDegree_eq_one_of_unicyclic G huniq hinv hstop
      ((antStopDigraph_adj G x c _ _).mp h₁).1)
  exact (Finset.mem_singleton.mp (hw₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₁⟩)).trans
    (Finset.mem_singleton.mp (hw₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₂⟩)).symm

/-- Measurability of the monotone path set `antAuxGoodTrajSet D N`. -/
theorem measurableSet_antAuxGoodTrajSet (V : Type*) [Countable V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (D : Digraph V) (N : ℕ) :
    MeasurableSet (antAuxGoodTrajSet D N) :=
  (by ext; simp [antAuxGoodTrajSet_def, isAuxStep_def] : antAuxGoodTrajSet D N = ⋂ n : ℕ,
    (fun π : ℕ → Fin N → V ↦ (π n, π (n + 1))) ⁻¹' {p | (latticeDigraph D N).Adj p.1 p.2}) ▸
    .iInter fun n ↦ MeasurableSet.of_discrete.preimage
      ((measurable_pi_apply n).prodMk (measurable_pi_apply (n + 1)))

private lemma measurableSet_mem_antInfVertices (V : Type*) [MeasurableSpace V]
    [MeasurableSingletonClass V] (N : ℕ) (v : V) :
    MeasurableSet {π : ℕ → Fin N → V | v ∈ antInfVertices π} :=
  (by ext π; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, Set.mem_preimage,
      Set.mem_singleton_iff, mem_antInfVertices_iff_forall_exists]
      exact ⟨fun h m ↦ let ⟨n, hn, j, hj⟩ := h m; ⟨⟨n, hn⟩, j, hj⟩,
        fun h m ↦ let ⟨⟨n, hn⟩, j, hj⟩ := h m; ⟨n, hn, j, hj⟩⟩ :
    {π : ℕ → Fin N → V | v ∈ antInfVertices π} = ⋂ m : ℕ, ⋃ n : {n : ℕ // m ≤ n},
      ⋃ j : Fin N, (fun π : ℕ → Fin N → V ↦ π n.1 j) ⁻¹' {v}) ▸
    .iInter fun _ ↦ .iUnion fun n ↦ .iUnion fun j ↦
      (measurableSet_singleton v).preimage ((measurable_pi_apply j).comp (measurable_pi_apply n.1))
private lemma measurableSet_antInfArcDigraph_adj (V : Type*) [MeasurableSpace V]
    [MeasurableSingletonClass V] (N : ℕ) (u v : V) :
    MeasurableSet {π : ℕ → Fin N → V | (antInfArcDigraph π).Adj u v} := by
  by_cases huv : u = v; · subst huv; simp [antInfArcDigraph_adj]
  · exact (by ext; simp [antInfArcDigraph_adj, huv] :
      {π : ℕ → Fin N → V | (antInfArcDigraph π).Adj u v} = ⋂ m : ℕ, ⋃ n : {n : ℕ // m ≤ n},
        ⋃ j : Fin N, (fun π : ℕ → Fin N → V ↦ (π n.1 j, π (n.1 + 1) j)) ⁻¹' {(u, v)}) ▸
      .iInter fun _ ↦ .iUnion fun n ↦ .iUnion fun j ↦ (measurableSet_singleton (u, v)).preimage
        (((measurable_pi_apply j).comp (measurable_pi_apply n.1)).prodMk
          ((measurable_pi_apply j).comp (measurable_pi_apply (n.1 + 1))))
private lemma measurableSet_pred_set_eq {α β : Type*} [Countable β] [MeasurableSpace α]
    (P : α → β → Prop) (S : Set β) (hP : ∀ b : β, MeasurableSet {a | P a b}) :
    MeasurableSet {a | {b | P a b} = S} := by
  classical
  rw [show {a | {b | P a b} = S} = ⋂ b : β, if b ∈ S then {a | P a b} else {a | P a b}ᶜ by
    ext a; simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.ext_iff]
    exact forall_congr' fun b ↦ by by_cases hb : b ∈ S <;> simp [hb]]
  exact .iInter fun b ↦ by split_ifs; exacts [hP b, (hP b).compl]

/-- Measurability of `antAuxTrapSet D N` for any finite vertex type `V`. -/
theorem measurableSet_antAuxTrapSet (V : Type*) [Finite V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (D : Digraph V) (N : ℕ) : MeasurableSet (antAuxTrapSet D N) := by
  classical
  let GoodC := {p : Σ K : Fin (N + 1), (Fin K.1 → List V) // 1 ≤ p.1.1 ∧
    (∀ i : Fin p.1.1, D.IsDirectedCycle (p.2 i)) ∧
    (∀ i j : Fin p.1.1, i ≠ j → List.Disjoint (p.2 i) (p.2 j))}
  rw [show antAuxTrapSet D N = antAuxGoodTrajSet D N ∩ ⋃ q : GoodC,
      ({π : ℕ → Fin N → V | antInfVertices π = ⋃ i : Fin q.1.1.1, {v : V | v ∈ q.1.2 i}} ∩
       {π : ℕ → Fin N → V | {p : V × V | (antInfArcDigraph π).Adj p.1 p.2} =
         ⋃ i : Fin q.1.1.1, cycleListArcSet (q.1.2 i)}) by
    ext π; simp only [antAuxTrapSet_def, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
    have hE (E : Set (V × V)) : ((antInfArcDigraph π).arcSet = E) ↔
        ({p : V × V | (antInfArcDigraph π).Adj p.1 p.2} = E) := by
      simp [Set.ext_iff, Digraph.mem_arcSet_iff]
    exact ⟨fun ⟨hg, K, C, h1, hN, hc, hd, hV, hE'⟩ ↦ ⟨hg, ⟨⟨⟨K, Nat.lt_succ_of_le hN⟩, C⟩,
        h1, hc, hd⟩, hV, (hE _).mp hE'⟩, fun ⟨hg, ⟨⟨⟨K, hN⟩, C⟩, h1, hc, hd⟩, hV, hE'⟩ ↦
        ⟨hg, K, C, h1, Nat.lt_succ_iff.mp hN, hc, hd, hV, (hE _).mpr hE'⟩⟩]
  refine (measurableSet_antAuxGoodTrajSet V D N).inter (.iUnion fun q ↦
    (measurableSet_pred_set_eq (fun π (v : V) ↦ v ∈ antInfVertices π) _
      (measurableSet_mem_antInfVertices V N)).inter
    (measurableSet_pred_set_eq (fun π (p : V × V) ↦ (antInfArcDigraph π).Adj p.1 p.2) _
      fun p ↦ measurableSet_antInfArcDigraph_adj V N p.1 p.2))

/-- Measurability of `{ω | (fun n ↦ (ω n).1) ∈ antAuxTrapSet D N}` and its intersection with
any measurable set. -/
theorem measurableSet_antAuxTrapSet_inter (V : Type*) [Finite V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (D : Digraph V) (N : ℕ)
    {A : Set (ℕ → (Fin N → V) × (V → V → ℤ))} (hA : MeasurableSet A) :
    MeasurableSet ({ω : ℕ → (Fin N → V) × (V → V → ℤ) |
        (fun n ↦ (ω n).1) ∈ antAuxTrapSet D N} ∩ A) :=
  ((measurableSet_antAuxTrapSet V D N).preimage (measurable_fst_seq N)).inter hA

/-- Almost every trajectory under `antAuxLaw` on `antStopDigraph G x c` is monotone and
moves every walker infinitely often. -/
theorem antAuxLaw_stopDigraph_ae_good_and_move [Fintype V] (G : SimpleGraph V)
    {N : ℕ} [NeZero N] (W₁ : ℕ → ℝ) (hW₁ : ∀ k, 0 < W₁ k)
    [MeasurableSpace V] [DiscreteMeasurableSpace V] {x₀ x : Fin N → V} {c : V → V → ℤ}
    (hinv : HasAntFlowInvariant G N x₀ x c) (hstop : antEndSet x ⊆ antStrongSet N c) :
    ∀ᵐ ω ∂antAuxLaw (antStopDigraph G x c) N W₁ hW₁ (x, c),
      (fun n ↦ (ω n).1) ∈ antAuxGoodTrajSet (antStopDigraph G x c) N ∧
      (fun n ↦ (ω n).1) ∈ allWalkersMoveIO N :=
  let ⟨hout, hclosed, hξ, _⟩ := stopDigraph_closed_props G hinv hstop
  ((antAuxLaw_stopDigraph_ae_alltimes G W₁ hW₁ hinv hstop).mono fun _ h ↦ h.2).and
    ((mem_ae_iff_prob_eq_one ((measurableSet_allWalkersMoveIO V N).preimage
      (measurable_fst_seq N))).mpr (antAuxLaw_allWalkersMoveIO_eq_one (antStopDigraph G x c)
      (antStopDigraph_isLoopless G x c) N W₁ hW₁ hout hclosed (ξ := (x, c)) hξ))

/-- Lemma 5.5 (`\label{lemma:suppYn}`, unicyclic case): if `G` has at most one undirected
circuit, then `antAuxTrapSet (antStopDigraph G x c) N` has probability `1` under `antAuxLaw`
for any `W₁ > 0`. -/
theorem antAuxLaw_stopDigraph_antAuxTrapSet_eq_one_of_unicyclic [Fintype V] (G : SimpleGraph V)
    (huniq : Subsingleton (UndirectedCircuit G)) {N : ℕ} [NeZero N] (W₁ : ℕ → ℝ)
    (hW₁ : ∀ k, 0 < W₁ k) [MeasurableSpace V] [DiscreteMeasurableSpace V]
    {x₀ x : Fin N → V} {c : V → V → ℤ} (hinv : HasAntFlowInvariant G N x₀ x c)
    (hstop : antEndSet x ⊆ antStrongSet N c) :
    antAuxLaw (antStopDigraph G x c) N W₁ hW₁ (x, c)
      {ω | (fun n ↦ (ω n).1) ∈ antAuxTrapSet (antStopDigraph G x c) N} = 1 := by
  refine (mem_ae_iff_prob_eq_one ((measurableSet_antAuxTrapSet V
    (antStopDigraph G x c) N).preimage (measurable_fst_seq N))).mp ?_
  filter_upwards [antAuxLaw_stopDigraph_ae_good_and_move G W₁ hW₁ hinv hstop] with ω ⟨hg, hm⟩
  exact antAuxTrapSet_of_unicyclic_mem G huniq hinv hstop hg hm

end DeterministicCycleDecomp

end Papers.arxiv_2105_00880
