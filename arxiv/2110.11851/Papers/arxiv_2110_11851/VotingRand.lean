module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Méot, Arnaud de Mesmay, Moritz
   Mühlenthaler, Alantha Newman, "Voting algorithms for unique games on complete graphs",
   arXiv:2110.11851, https://arxiv.org/abs/2110.11851. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_11851.Voting
public import Cslib.Probability.PMF
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.OrderClosed

/-!
# Equivalent Implementation & Randomized Voting Algorithm (`arXiv:2110.11851`, Sections 3.2–3.3)

This module formalizes:
- **Section 3.2 (`\label{sec:n2-alg}`, `main.tex:739–760`)**: the compressed 2-path majority
  graph `G^2_*` (`twoStepMajorityGraph`) and the exact equivalence theorem
  `pivot_twoStepMajority_eq_voting`.
- **Section 3.3 (`\label{T:main-rand}`, `main.tex:761–778`)**: Markov pivot selection
  (`card_pivots_low_redDeg`) and **Theorem 3.7** (`randomized_voting_main_sharp` with limit `24`
  and `randomized_voting_main` with limit `32`) under `PMF.uniformOfFintype V`.
-/

public section

namespace Papers.arxiv_2110_11851

open SimpleGraph Filter Topology

section VotingExtensions

variable {V : Type*} [Fintype V] [DecidableEq V] {Q : Type*} [DecidableEq Q]

/-! ### Section 3.2: Equivalent Implementation via `G^2_*` (`main.tex:739–760`) -/

/-- The 2-path multiplicity count on `G^2_mult` (`main.tex:742–747`): number of intermediate
vertices `w ∉ {u, v}` whose path `u - w - v` induces edge label `a = c u w + c w v`. -/
def twoPathCount {q : ℕ} (I : LinearEqInstance V (⊤ : SimpleGraph V) q) (u v : V)
    (a : ZMod q) : ℕ :=
  ((UniqueGamesInstance.completeVoters v u).filter fun w => I.c u w + I.c w v = a).card

/-- The 2-path tally `twoPathCount I v p a` coincides identically with the voting tally
`voteCount` for vertex `v` under pivot `p` (`main.tex:748–759`). -/
theorem twoPathCount_eq_voteCount {q : ℕ} (I : LinearEqInstance V (⊤ : SimpleGraph V) q)
    (p v : V) (a : ZMod q) :
    twoPathCount I v p a =
      I.toUG.voteCount (UniqueGamesInstance.completeVoters p v)
        (I.toUG.pivotAssign p 0) v a := by
  rw [twoPathCount, UniqueGamesInstance.voteCount_eq_card]
  congr 1
  ext w
  simp only [Finset.mem_filter, UniqueGamesInstance.mem_completeVoters,
    UniqueGamesInstance.castVote_linearEq, UniqueGamesInstance.pivotAssign_linearEq_zero]

/-- Skew-symmetric tie-breaking rule on `ZMod q`: `tie (f ∘ Neg.neg) = - tie f`. -/
def IsSkewPluralityRule {q : ℕ} (tie : (ZMod q → ℕ) → ZMod q) : Prop :=
  UniqueGamesInstance.IsPluralityRule tie ∧
    ∀ f : ZMod q → ℕ, tie (fun a => f (-a)) = - tie f

/-- The compressed simple complete graph `G^2_*` (`main.tex:747–750`): each edge `uv` takes
the most popular 2-path value from `G^2_mult` under a skew-symmetric plurality rule `tie`. -/
def twoStepMajorityGraph {q : ℕ} (I : LinearEqInstance V (⊤ : SimpleGraph V) q)
    (tie : (ZMod q → ℕ) → ZMod q) (htie : IsSkewPluralityRule tie) :
    LinearEqInstance V (⊤ : SimpleGraph V) q where
  c u v := if u = v then 0 else tie (twoPathCount I u v)
  c_skew u v := by
    by_cases huv : u = v
    · subst huv; simp
    · have hvu : v ≠ u := Ne.symm huv
      simp only [huv, hvu, ↓reduceIte]
      have hcnt : twoPathCount I v u = fun a => twoPathCount I u v (-a) := by
        ext a
        simp only [twoPathCount]
        congr 1
        ext w
        simp only [Finset.mem_filter, UniqueGamesInstance.mem_completeVoters]
        constructor
        · rintro ⟨⟨hwv, hwu⟩, heq⟩
          refine ⟨⟨hwu, hwv⟩, ?_⟩
          rw [I.c_skew w v, I.c_skew u w] at heq
          linear_combination -heq
        · rintro ⟨⟨hwu, hwv⟩, heq⟩
          refine ⟨⟨hwv, hwu⟩, ?_⟩
          rw [I.c_skew w v, I.c_skew u w]
          linear_combination -heq
      rw [hcnt, htie.2]
  c_diag u := by simp

/-- **Equivalent implementation theorem** (`main.tex:754–759`): for `n ≥ 2` and every pivot
`p : V`, running the Pivot Algorithm on `G^2_*` yields the exact same assignment as running
the Voting Algorithm on `G` with pivot `p`. -/
theorem pivot_twoStepMajority_eq_voting {q : ℕ} (I : LinearEqInstance V (⊤ : SimpleGraph V) q)
    (tie : (ZMod q → ℕ) → ZMod q) (htie : IsSkewPluralityRule tie)
    (hn : 2 ≤ Fintype.card V) (p : V) :
    (twoStepMajorityGraph I tie htie).toUG.pivotAssign p 0 =
      I.toUG.votingFin tie p 0 := by
  ext v
  rw [UniqueGamesInstance.pivotAssign_linearEq_zero]
  by_cases hvp : v = p
  · subst hvp
    rw [(twoStepMajorityGraph I tie htie).c_diag]
    exact (pivot_not_flipped I.toUG htie.1 hn v 0).symm
  · rw [UniqueGamesInstance.votingFin_apply]
    simp only [twoStepMajorityGraph, hvp, ↓reduceIte]
    congr 1
    ext a
    exact twoPathCount_eq_voteCount I p v a

/-! ### Section 3.3: Faster Randomized Voting Algorithm (`main.tex:761–778`) -/

/-- Explicit sharp constant function for the Randomized Voting Algorithm with limit `24` as
`ε → 0⁺`. -/
noncomputable def randVotingConst24 (ε : ℝ) : ℝ :=
  if ε ≤ 0 then 24
  else if ε < 1 / 16 then
    let δ := 1 / (Real.sqrt (2 / ε) - 1)
    let ν := 2 / (1 - 4 * ε - δ)
    2 * ν * (4 + ν * (1 + δ))
  else
    (1 - ε) / ε ^ 2

/-- Explicit constant function for **Theorem 3.7** (`\label{T:main-rand}`, `main.tex:773–778`)
with limit `32` as `ε → 0⁺` (`randVotingConst24 ε ≤ randVotingConst32 ε` for all `ε`). -/
noncomputable def randVotingConst32 (ε : ℝ) : ℝ :=
  if ε < 1 / 16 then randVotingConst24 ε + 8 else randVotingConst24 ε

theorem randVotingConst24_le_32 (ε : ℝ) : randVotingConst24 ε ≤ randVotingConst32 ε := by
  unfold randVotingConst32
  split_ifs <;> linarith

theorem tendsto_randVotingConst24 : Tendsto randVotingConst24 (𝓝[≥] 0) (𝓝 24) := by
  have hright : Tendsto randVotingConst24 (𝓝[>] 0) (𝓝 24) := by
    have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hdiv : Tendsto (fun ε : ℝ => 2 / ε) (𝓝[>] 0) atTop :=
      Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_inv_nhdsGT_zero
    have hsqrt : Tendsto (fun ε : ℝ => Real.sqrt (2 / ε)) (𝓝[>] 0) atTop := by
      rw [Filter.tendsto_atTop]
      intro M
      filter_upwards [(Filter.tendsto_atTop.mp hdiv) ((max M 0) ^ 2)] with ε hε
      calc M ≤ max M 0 := le_max_left _ _
        _ = Real.sqrt ((max M 0) ^ 2) := (Real.sqrt_sq (le_max_right M 0)).symm
        _ ≤ Real.sqrt (2 / ε) := Real.sqrt_le_sqrt hε
    have hδ : Tendsto (fun ε : ℝ => 1 / (Real.sqrt (2 / ε) - 1)) (𝓝[>] 0) (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Filter.Tendsto.atTop_add hsqrt tendsto_const_nhds)
    have hden : Tendsto (fun ε : ℝ => 1 - 4 * ε - 1 / (Real.sqrt (2 / ε) - 1))
        (𝓝[>] 0) (𝓝 (1 - 4 * 0 - 0)) :=
      (tendsto_const_nhds.sub (tendsto_const_nhds.mul hid)).sub hδ
    have hν : Tendsto (fun ε : ℝ => 2 / (1 - 4 * ε - 1 / (Real.sqrt (2 / ε) - 1)))
        (𝓝[>] 0) (𝓝 2) := by
      have h := (tendsto_const_nhds (x := (2 : ℝ))).div hden
        (by norm_num : (1 - 4 * (0 : ℝ) - 0) ≠ 0)
      convert h using 1
      norm_num
    have hmain : Tendsto (fun ε : ℝ =>
        2 * (2 / (1 - 4 * ε - 1 / (Real.sqrt (2 / ε) - 1))) *
          (4 + (2 / (1 - 4 * ε - 1 / (Real.sqrt (2 / ε) - 1))) *
            (1 + 1 / (Real.sqrt (2 / ε) - 1)))) (𝓝[>] 0) (𝓝 24) := by
      have h1 := (tendsto_const_nhds (x := (2 : ℝ))).mul hν
      have h2 := (tendsto_const_nhds (x := (4 : ℝ))).add
        (hν.mul ((tendsto_const_nhds (x := (1 : ℝ))).add hδ))
      convert h1.mul h2 using 1
      norm_num
    refine hmain.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 16)] with ε hε
    have h1 : ¬ ε ≤ 0 := not_le.mpr hε.1
    simp only [randVotingConst24, h1, hε.2, ↓reduceIte]
  have hnhds : (𝓝[≥] (0 : ℝ)) = pure 0 ⊔ 𝓝[>] 0 := by
    have hset : Set.Ici (0 : ℝ) = insert 0 (Set.Ioi 0) := by
      ext x; simp [le_iff_eq_or_lt, eq_comm]
    rw [show (𝓝[≥] (0 : ℝ)) = 𝓝[Set.Ici 0] 0 from rfl, hset, nhdsWithin_insert]
  rw [hnhds, Filter.tendsto_sup]
  refine ⟨?_, hright⟩
  rw [Filter.tendsto_pure_left]
  intro s hs
  simpa [randVotingConst24] using mem_of_mem_nhds hs

theorem tendsto_randVotingConst32 : Tendsto randVotingConst32 (𝓝[≥] 0) (𝓝 32) := by
  have h1 : Tendsto (fun ε : ℝ => randVotingConst24 ε + 8) (𝓝[≥] 0) (𝓝 (24 + 8)) :=
    tendsto_randVotingConst24.add tendsto_const_nhds
  rw [show (24 : ℝ) + 8 = 32 by norm_num] at h1
  refine h1.congr' ?_
  have hmem : Set.Ico (0 : ℝ) (1 / 16) ∈ 𝓝[≥] (0 : ℝ) :=
    Ico_mem_nhdsGE (by norm_num : (0 : ℝ) < 1 / 16)
  filter_upwards [hmem] with ε hε
  simp only [randVotingConst32, hε.2, ↓reduceIte]

/-- **Markov's inequality for pivot red degree** (`main.tex:767–769`): for any assignment `opt`,
at least half of all vertices `p ∈ V` have `unsatDeg opt p ≤ 2 * (2 * unsatCount opt / n)`. -/
theorem card_pivots_low_redDeg (I : UniqueGamesInstance V (⊤ : SimpleGraph V) Q)
    (opt : V → Q) :
    Fintype.card V ≤ 2 * (Finset.univ.filter fun p : V =>
      Fintype.card V * I.unsatDeg opt p ≤ 4 * I.unsatCount opt).card := by
  set good := Finset.univ.filter fun p : V =>
    Fintype.card V * I.unsatDeg opt p ≤ 4 * I.unsatCount opt
  set bad := Finset.univ.filter fun p : V =>
    4 * I.unsatCount opt < Fintype.card V * I.unsatDeg opt p
  have hpart : good.card + bad.card = Fintype.card V := by
    have hdisj : Disjoint good bad := by
      rw [Finset.disjoint_filter]; intro p _ h1 h2; omega
    rw [← Finset.card_union_of_disjoint hdisj]
    have hu : good ∪ bad = Finset.univ := by
      ext p; simp only [good, bad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_true_intro (le_or_gt (Fintype.card V * I.unsatDeg opt p) (4 * I.unsatCount opt))
    rw [hu, Finset.card_univ]
  by_cases hbad0 : bad.card = 0
  · omega
  · have hsum : bad.card * (4 * I.unsatCount opt) <
        ∑ p ∈ bad, Fintype.card V * I.unsatDeg opt p := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (Nat.pos_of_ne_zero hbad0))
        fun p hp => (Finset.mem_filter.mp hp).2
    have hle : ∑ p ∈ bad, Fintype.card V * I.unsatDeg opt p ≤
        Fintype.card V * (2 * I.unsatCount opt) := by
      calc ∑ p ∈ bad, Fintype.card V * I.unsatDeg opt p
          ≤ ∑ p : V, Fintype.card V * I.unsatDeg opt p :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        _ = Fintype.card V * (2 * I.unsatCount opt) := by
            rw [← Finset.mul_sum, I.sum_unsatDeg]
    have hlt : 2 * bad.card * (2 * I.unsatCount opt) < Fintype.card V * (2 * I.unsatCount opt) := by
      linarith
    have hbad_lt : 2 * bad.card < Fintype.card V := lt_of_mul_lt_mul_right hlt (Nat.zero_le _)
    omega

/-- **Theorem 3.7 (Sharp form, limit 24)** (`\label{T:main-rand}`, `main.tex:773–778`):
on a `(1 - ε)`-satisfiable instance of `\minLinEqQcomp` on `K_n` (`n ≥ 3`, `0 ≤ ε < 1/2`),
picking `p ∈ V` uniformly at random (`PMF.uniformOfFintype V`), with probability at least `1/2`
the Randomized Voting Algorithm returns a solution with at most
`(ε + randVotingConst24 ε * ε^2) * m` unsatisfied constraints. -/
theorem randomized_voting_main_sharp [Nonempty V] {q : ℕ}
    (I : LinearEqInstance V (⊤ : SimpleGraph V) q)
    {tie : (ZMod q → ℕ) → ZMod q} (htie : UniqueGamesInstance.IsPluralityRule tie)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 1 / 2)
    (hn : 3 ≤ Fintype.card V) (hsat : I.toUG.IsEpsSatisfiable ε) :
    (1 / 2 : ENNReal) ≤
      (Cslib.Probability.PMF.uniformOfFintype V).toOuterMeasure
        { p : V | (I.toUG.unsatCount (I.toUG.votingFin tie p 0) : ℝ) ≤
          (ε + randVotingConst24 ε * ε ^ 2) * ((⊤ : SimpleGraph V).edgeFinset.card : ℝ) } := by
  classical
  set n : ℕ := Fintype.card V
  set m : ℕ := (⊤ : SimpleGraph V).edgeFinset.card
  set E : Set V := { p : V | (I.toUG.unsatCount (I.toUG.votingFin tie p 0) : ℝ) ≤
    (ε + randVotingConst24 ε * ε ^ 2) * (m : ℝ) }
  have hprob_eq : ∀ S : Finset V,
      (Cslib.Probability.PMF.uniformOfFintype V).toOuterMeasure (S : Set V) =
        (S.card : ENNReal) / (n : ENNReal) := by
    intro S
    rw [PMF.toOuterMeasure_apply_finset]
    simp [Cslib.Probability.PMF.uniformOfFintype_apply, div_eq_mul_inv, n]
  have hcard_suff : ∀ S : Finset V, (∀ p ∈ S, p ∈ E) → n ≤ 2 * S.card →
      (1 / 2 : ENNReal) ≤ (Cslib.Probability.PMF.uniformOfFintype V).toOuterMeasure E := by
    intro S hSE hcard
    have hle : (Cslib.Probability.PMF.uniformOfFintype V).toOuterMeasure (S : Set V) ≤
        (Cslib.Probability.PMF.uniformOfFintype V).toOuterMeasure E :=
      PMF.toOuterMeasure_mono _ (fun p hp => hSE p hp.1)
    refine le_trans ?_ hle
    rw [hprob_eq S]
    have hn0 : (n : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn_top : (n : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top n
    rw [ENNReal.le_div_iff_mul_le (Or.inl hn0) (Or.inl hn_top), one_div,
      ENNReal.inv_mul_le_iff (by norm_num) (by norm_num)]
    exact_mod_cast hcard
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have h : 2 * m = n * (n - 1) := UniqueGamesInstance.twice_card_edgeFinset_top (V := V)
    have : 0 < m := by
      have h1 : 2 ≤ n - 1 := by omega
      have : 6 ≤ n * (n - 1) := by nlinarith
      omega
    exact_mod_cast this
  -- Easy regime 1: `ε ≥ 1/16`, where `ε + randVotingConst24 ε * ε^2 = 1`, so every pivot works!
  by_cases h16 : 1 / 16 ≤ ε
  · refine hcard_suff Finset.univ (fun p _ => ?_) (by simp [n]; omega)
    have hε_pos : 0 < ε := by linarith
    have hc : ε + randVotingConst24 ε * ε ^ 2 = 1 := by
      unfold randVotingConst24
      simp only [not_le.mpr hε_pos, not_lt.mpr h16, ↓reduceIte]
      have hne : ε ≠ 0 := hε_pos.ne'
      field_simp
      ring
    simp only [E, Set.mem_ofPred_eq, hc, one_mul]
    exact_mod_cast I.toUG.unsatCount_le_card_edges (I.toUG.votingFin tie p 0)
  push Not at h16
  -- Easy regime 2: `optVal = 0`, where every pivot gives 0 unsatisfied edges!
  by_cases hopt0 : I.toUG.optVal = 0
  · refine hcard_suff Finset.univ (fun p _ => ?_) (by simp [n]; omega)
    obtain ⟨opt, hopt_p, hopt_cnt⟩ := I.exists_optimal_at_zero p
    have h0_cnt : I.toUG.unsatCount opt = 0 := hopt_cnt.trans hopt0
    have hdeg0 : I.toUG.unsatDeg opt p = 0 := by
      have h := I.toUG.sum_unsatDeg opt
      have hle : I.toUG.unsatDeg opt p ≤ ∑ v : V, I.toUG.unsatDeg opt v :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)
      omega
    have hlast := voting_val_sub_opt_le I.toUG htie opt (p := p) le_rfl
      (by norm_num : (0 : ℝ) < 1 / 2) hn (by simp [h0_cnt]) (by simp [hdeg0])
    rw [hopt_p, h0_cnt] at hlast
    simp only [Nat.cast_zero, sub_zero, zero_mul] at hlast
    have hval0 : (I.toUG.unsatCount (I.toUG.votingFin tie p 0) : ℝ) = 0 :=
      le_antisymm hlast (Nat.cast_nonneg _)
    simp only [E, Set.mem_ofPred_eq, hval0]
    have hc_nn : 0 ≤ randVotingConst24 ε := by
      unfold randVotingConst24
      split_ifs with h0
      · norm_num
      · have hpos : 0 < ε := lt_of_not_ge h0
        have hsqrt : 5 < Real.sqrt (2 / ε) := by
          rw [Real.lt_sqrt (by norm_num), lt_div_iff₀ hpos]; linarith
        have hδ_lt : 1 / (Real.sqrt (2 / ε) - 1) < 1 / 4 := by
          rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
        have hden : 0 < 1 - 4 * ε - 1 / (Real.sqrt (2 / ε) - 1) := by linarith
        have hδ_pos : 0 < 1 / (Real.sqrt (2 / ε) - 1) := by
          have : 0 < Real.sqrt (2 / ε) - 1 := by linarith
          positivity
        positivity
    positivity
  -- Main regime: `0 < ε < 1/16` and `optVal ≥ 1`.
  obtain ⟨opt0, hopt0_eq⟩ := I.toUG.exists_optimal
  let goodPivots := Finset.univ.filter fun p : V =>
    n * I.toUG.unsatDeg opt0 p ≤ 4 * I.toUG.unsatCount opt0
  refine hcard_suff goodPivots (fun p hp => ?_) (card_pivots_low_redDeg I.toUG opt0)
  have hp_bd : n * I.toUG.unsatDeg opt0 p ≤ 4 * I.toUG.unsatCount opt0 :=
    (Finset.mem_filter.mp hp).2
  -- Shift `opt0` so `opt p = 0`.
  let opt : V → ZMod q := fun v => opt0 v + (-opt0 p)
  have hopt_p : opt p = 0 := by simp [opt]
  have hopt_cnt : I.toUG.unsatCount opt = I.toUG.optVal := by
    rw [I.unsatCount_add_const, hopt0_eq]
  have hopt_deg : I.toUG.unsatDeg opt p = I.toUG.unsatDeg opt0 p := by
    rw [UniqueGamesInstance.unsatDeg_eq_card, UniqueGamesInstance.unsatDeg_eq_card]
    congr 1; ext u
    simp only [Finset.mem_filter, opt, I.satisfiesEdge_add_const]
  have hopt_pos : (1 : ℝ) ≤ (I.toUG.optVal : ℝ) := by
    have : 1 ≤ I.toUG.optVal := Nat.pos_of_ne_zero hopt0
    exact_mod_cast this
  have hsatR : (I.toUG.optVal : ℝ) ≤ ε * (m : ℝ) := (I.toUG.isEpsSatisfiable_iff ε).mp hsat
  have hε_pos : 0 < ε := by
    by_contra hle; push Not at hle
    have hε_eq : ε = 0 := le_antisymm hle hε0
    rw [hε_eq, zero_mul] at hsatR
    linarith
  have h2m : 2 * (m : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    have h : 2 * m = n * (n - 1) := UniqueGamesInstance.twice_card_edgeFinset_top (V := V)
    have h' : (2 * m : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := by exact_mod_cast h
    rw [Nat.cast_mul, Nat.cast_sub (by omega)] at h'
    push_cast at h' ⊢
    linarith
  have hnn1 : 2 / ε ≤ (n : ℝ) * ((n : ℝ) - 1) := by
    rw [div_le_iff₀ hε_pos]
    nlinarith [h2m, hopt_pos, hsatR]
  have hn_ge6 : (6 : ℝ) ≤ n := by
    have : (32 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) := by
      have : (32 : ℝ) < 2 / ε := by rw [lt_div_iff₀ hε_pos]; linarith
      linarith
    have hnat : 6 ≤ n := by
      by_contra hlt
      have : n ≤ 5 := by omega
      have hR : (n : ℝ) ≤ 5 := by exact_mod_cast this
      nlinarith
    exact_mod_cast hnat
  set r : ℕ := I.toUG.unsatDeg opt p
  have hr : (r : ℝ) ≤ 2 * ε * ((n : ℝ) - 1) := by
    have hpR : (n : ℝ) * (r : ℝ) ≤ 4 * (I.toUG.optVal : ℝ) := by
      rw [hopt_deg, ← hopt0_eq]
      exact_mod_cast hp_bd
    have hmul : (n : ℝ) * (r : ℝ) ≤ (n : ℝ) * (2 * ε * ((n : ℝ) - 1)) := by nlinarith
    exact le_of_mul_le_mul_left hmul (by linarith)
  set fin := I.toUG.votingFin tie p 0
  set flipped := Finset.univ.filter fun u : V => fin u ≠ opt u
  have hfin_eq : fin = I.toUG.votingFin tie p (opt p) := by simp [fin, hopt_p]
  -- Bound `flipped.card` using `n - 2 - 2r ≤ 2 * d'_R(v)`.
  set δ_n : ℝ := 1 / ((n : ℝ) - 1)
  set δ : ℝ := 1 / (Real.sqrt (2 / ε) - 1)
  have hsqrt_gt : 5 < Real.sqrt (2 / ε) := by
    rw [Real.lt_sqrt (by norm_num), lt_div_iff₀ hε_pos]; linarith
  have hsqrt_le : Real.sqrt (2 / ε) ≤ (n : ℝ) := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  have hδ_le : δ_n ≤ δ := one_div_le_one_div_of_le (by linarith) (by linarith)
  have hδ_lt : δ < 1 / 4 := by
    dsimp only [δ]; rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hden_pos : 0 < 1 - 4 * ε - δ := by linarith
  have hden_n_pos : 0 < 1 - 4 * ε - δ_n := by linarith
  set ν : ℝ := 2 / (1 - 4 * ε - δ)
  have hν_pos : 0 < ν := by dsimp only [ν]; positivity
  have hf_bound : (flipped.card : ℝ) ≤ ε * ν * (n : ℝ) := by
    have hpoint : ∀ v ∈ flipped,
        ((n : ℝ) - 2 - 2 * (r : ℝ)) ≤ 2 * ((redVoters I.toUG opt p v).card : ℝ) := by
      intro v hv
      have hfl : I.toUG.votingFin tie p (opt p) v ≠ opt v := by
        rw [← hfin_eq]; exact (Finset.mem_filter.mp hv).2
      obtain ⟨hvp, hbd⟩ := flipped_redVoters_bound I.toUG htie opt (by omega) hfl
      have h2 := card_rogueVoters_le I.toUG opt hvp
      have hnat : n - 2 ≤ 2 * (redVoters I.toUG opt p v).card + 2 * r := by omega
      have hreal : ((n - 2 : ℕ) : ℝ) ≤ ((2 * (redVoters I.toUG opt p v).card + 2 * r : ℕ) : ℝ) := by
        exact_mod_cast hnat
      rw [Nat.cast_sub (by omega)] at hreal
      push_cast at hreal
      linarith
    have hflip_sub : flipped ⊆ Finset.univ.erase p := by
      intro v hv
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ v⟩
      rintro rfl
      have hfl := (Finset.mem_filter.mp hv).2
      rw [hfin_eq] at hfl
      exact hfl (pivot_not_flipped I.toUG htie (by omega) v (opt v))
    have hsum1 : (flipped.card : ℝ) * ((n : ℝ) - 2 - 2 * (r : ℝ)) ≤
        4 * (I.toUG.unsatCount opt : ℝ) := by
      calc (flipped.card : ℝ) * ((n : ℝ) - 2 - 2 * (r : ℝ))
          = ∑ _v ∈ flipped, ((n : ℝ) - 2 - 2 * (r : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ v ∈ flipped, (2 * ((redVoters I.toUG opt p v).card : ℝ)) :=
            Finset.sum_le_sum hpoint
        _ ≤ ∑ v ∈ Finset.univ.erase p, (2 * ((redVoters I.toUG opt p v).card : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hflip_sub fun _ _ _ => by positivity
        _ ≤ 4 * (I.toUG.unsatCount opt : ℝ) := by
            rw [← Finset.mul_sum]
            have h := sum_redVoters_erase_le I.toUG opt p
            have h' : ((∑ v ∈ Finset.univ.erase p, (redVoters I.toUG opt p v).card : ℕ) : ℝ) ≤
                2 * (I.toUG.unsatCount opt : ℝ) := by exact_mod_cast h
            push_cast at h'
            linarith
    have hden_ge : ((n : ℝ) - 1) * (1 - 4 * ε - δ) ≤ (n : ℝ) - 2 - 2 * (r : ℝ) := by
      have hn1_ne : (n : ℝ) - 1 ≠ 0 := by linarith
      have hδn_eq : ((n : ℝ) - 1) * δ_n = 1 := by
        dsimp only [δ_n]; field_simp
      have h1 : ((n : ℝ) - 1) * (1 - 4 * ε - δ_n) = (n : ℝ) - 2 - 4 * ε * ((n : ℝ) - 1) := by
        calc ((n : ℝ) - 1) * (1 - 4 * ε - δ_n)
            = ((n : ℝ) - 1) - 4 * ε * ((n : ℝ) - 1) - ((n : ℝ) - 1) * δ_n := by ring
          _ = (n : ℝ) - 2 - 4 * ε * ((n : ℝ) - 1) := by linarith
      nlinarith
    have h4opt : 4 * (I.toUG.unsatCount opt : ℝ) ≤ 2 * ε * (n : ℝ) * ((n : ℝ) - 1) := by
      rw [hopt_cnt]; nlinarith
    have hmul_le : (flipped.card : ℝ) * (((n : ℝ) - 1) * (1 - 4 * ε - δ)) ≤
        2 * ε * (n : ℝ) * ((n : ℝ) - 1) := by
      have hnn : (0 : ℝ) ≤ (flipped.card : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have hmul_le' : (flipped.card : ℝ) * (1 - 4 * ε - δ) ≤ 2 * ε * (n : ℝ) := by
      nlinarith
    rw [show ε * ν * (n : ℝ) = (2 * ε * (n : ℝ)) / (1 - 4 * ε - δ) by dsimp only [ν]; ring]
    exact (le_div_iff₀ hden_pos).mpr hmul_le'
  -- Combine with `charge_le_two_r_add_flipped` and `unsatCount_sub_le_sum_charges`.
  have hchg := unsatCount_sub_le_sum_charges I.toUG opt fin
  have hchgR : (I.toUG.unsatCount fin : ℝ) - (I.toUG.unsatCount opt : ℝ) ≤
      ∑ v ∈ flipped,
        ((posCharge I.toUG opt fin v : ℝ) - (negChargeUnique I.toUG opt fin v : ℝ)) := by
    have hcast : ((I.toUG.unsatCount fin : ℤ) - (I.toUG.unsatCount opt : ℤ) : ℝ) ≤
        ((∑ v ∈ flipped, ((posCharge I.toUG opt fin v : ℤ) -
          (negChargeUnique I.toUG opt fin v : ℤ)) : ℤ) : ℝ) := by
      exact_mod_cast hchg
    push_cast at hcast
    exact hcast
  have hper : ∀ v ∈ flipped,
      (posCharge I.toUG opt fin v : ℝ) - (negChargeUnique I.toUG opt fin v : ℝ) ≤
        4 * ε * ((n : ℝ) - 1) + ε * ν * (n : ℝ) := by
    intro v hv
    have hfl : I.toUG.votingFin tie p (opt p) v ≠ opt v := by
      rw [← hfin_eq]; exact (Finset.mem_filter.mp hv).2
    have h1 := charge_le_two_r_add_flipped I.toUG htie opt (by omega) p hfl
    have h1R : (posCharge I.toUG opt fin v : ℝ) - (negChargeUnique I.toUG opt fin v : ℝ) ≤
        2 * (r : ℝ) + (flipped.card : ℝ) := by
      rw [← hfin_eq] at h1
      exact_mod_cast h1
    linarith
  have hsum_le : ∑ v ∈ flipped, ((posCharge I.toUG opt fin v : ℝ) -
      (negChargeUnique I.toUG opt fin v : ℝ)) ≤
      (ε * ν * (n : ℝ)) * (4 * ε * ((n : ℝ) - 1) + ε * ν * (n : ℝ)) := by
    have h1 : ∑ v ∈ flipped, ((posCharge I.toUG opt fin v : ℝ) -
        (negChargeUnique I.toUG opt fin v : ℝ)) ≤
        (flipped.card : ℝ) * (4 * ε * ((n : ℝ) - 1) + ε * ν * (n : ℝ)) := by
      calc _ ≤ ∑ _v ∈ flipped, (4 * ε * ((n : ℝ) - 1) + ε * ν * (n : ℝ)) := Finset.sum_le_sum hper
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hterm_nn : 0 ≤ 4 * ε * ((n : ℝ) - 1) + ε * ν * (n : ℝ) := by
      have : (0 : ℝ) ≤ (n : ℝ) - 1 := by linarith
      positivity
    exact h1.trans (mul_le_mul_of_nonneg_right hf_bound hterm_nn)
  have halg : (ε * ν * (n : ℝ)) * (4 * ε * ((n : ℝ) - 1) + ε * ν * (n : ℝ)) ≤
      (2 * ν * (4 + ν * (1 + δ))) * ε ^ 2 * (m : ℝ) := by
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have hstep : (ε * ν * (n : ℝ)) * (4 * ε * ((n : ℝ) - 1) + ε * ν * (n : ℝ)) =
        (2 * ν * (4 + ν * (1 + δ_n))) * ε ^ 2 * ((n : ℝ) * ((n : ℝ) - 1) / 2) := by
      dsimp only [δ_n]
      field_simp
      ring
    rw [hstep, show (m : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 by linarith]
    have hcoeff : 0 ≤ 2 * ν * ε ^ 2 * ((n : ℝ) * ((n : ℝ) - 1) / 2) := by positivity
    have hinner : 4 + ν * (1 + δ_n) ≤ 4 + ν * (1 + δ) := by nlinarith
    calc (2 * ν * (4 + ν * (1 + δ_n))) * ε ^ 2 * ((n : ℝ) * ((n : ℝ) - 1) / 2)
        = (2 * ν * ε ^ 2 * ((n : ℝ) * ((n : ℝ) - 1) / 2)) * (4 + ν * (1 + δ_n)) := by ring
      _ ≤ (2 * ν * ε ^ 2 * ((n : ℝ) * ((n : ℝ) - 1) / 2)) * (4 + ν * (1 + δ)) :=
          mul_le_mul_of_nonneg_left hinner hcoeff
      _ = (2 * ν * (4 + ν * (1 + δ))) * ε ^ 2 * ((n : ℝ) * ((n : ℝ) - 1) / 2) := by ring
  have hc_eq : randVotingConst24 ε = 2 * ν * (4 + ν * (1 + δ)) := by
    unfold randVotingConst24
    simp only [not_le.mpr hε_pos, h16, ↓reduceIte]
    rfl
  simp only [E, Set.mem_ofPred_eq, hc_eq]
  have hopt_le : (I.toUG.unsatCount opt : ℝ) ≤ ε * (m : ℝ) := by
    rw [hopt_cnt]; exact hsatR
  linarith

/-- **Theorem 3.7** (`\label{T:main-rand}`, `main.tex:773–778`): on a `(1 - ε)`-satisfiable
instance of `\minLinEqQcomp` on `K_n` (`n ≥ 3`, `0 ≤ ε < 1/2`), with probability at least `1/2`
the Randomized Voting Algorithm returns a solution with at most
`(ε + randVotingConst32 ε * ε^2) * m` unsatisfied constraints, where
`lim_{ε → 0⁺} randVotingConst32 ε = 32`. -/
theorem randomized_voting_main [Nonempty V] {q : ℕ}
    (I : LinearEqInstance V (⊤ : SimpleGraph V) q)
    {tie : (ZMod q → ℕ) → ZMod q} (htie : UniqueGamesInstance.IsPluralityRule tie)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 1 / 2)
    (hn : 3 ≤ Fintype.card V) (hsat : I.toUG.IsEpsSatisfiable ε) :
    (1 / 2 : ENNReal) ≤
      (Cslib.Probability.PMF.uniformOfFintype V).toOuterMeasure
        { p : V | (I.toUG.unsatCount (I.toUG.votingFin tie p 0) : ℝ) ≤
          (ε + randVotingConst32 ε * ε ^ 2) * ((⊤ : SimpleGraph V).edgeFinset.card : ℝ) } := by
  refine (randomized_voting_main_sharp I htie hε0 hε hn hsat).trans (PMF.toOuterMeasure_mono _ ?_)
  intro p hp
  have hp' := hp.1
  simp only [Set.mem_ofPred_eq] at hp' ⊢
  have hle := randVotingConst24_le_32 ε
  have hsq : 0 ≤ ε ^ 2 := sq_nonneg ε
  have hm : (0 : ℝ) ≤ ((⊤ : SimpleGraph V).edgeFinset.card : ℝ) := Nat.cast_nonneg _
  have h1 : ε + randVotingConst24 ε * ε ^ 2 ≤ ε + randVotingConst32 ε * ε ^ 2 := by nlinarith
  exact hp'.trans (mul_le_mul_of_nonneg_right h1 hm)

end VotingExtensions

end Papers.arxiv_2110_11851
