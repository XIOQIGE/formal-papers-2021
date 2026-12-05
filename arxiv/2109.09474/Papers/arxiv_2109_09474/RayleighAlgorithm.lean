module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishnu Narayanan Moothedath, Jaya Prakash
   Champati, James Gross, "Energy Efficient Sampling Policies for Edge Computing Feedback
   Systems", arXiv:2109.09474 (v1), https://arxiv.org/abs/2109.09474, DOI:
   https://doi.org/10.1109/TMC.2022.3165852. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_09474.DiscreteOffsetAndSystems

/-!
# Two-Level Bisection Algorithm and Global Rayleigh Minimizers

Formalization of Algorithm 1 (two-level bisection and binary search over integer-multiple offsets
$\delta = n T_s$) and global existence of discrete-offset and continuous-offset Rayleigh
minimizers from Section 4.3 of Vishnu Narayanan Moothedath, Jaya Prakash Champati, and James
Gross, *"Energy Efficient Sampling Policies for Edge Computing Feedback Systems"*
(`arXiv:2109.09474v1`).

## Main declarations

* `Papers.arxiv_2109_09474.rayleighDiscreteOptIntervalUpperBound`,
  `Papers.arxiv_2109_09474.rayleighOptIntervalUpperBound`,
  `Papers.arxiv_2109_09474.rayleighDiscreteOptInterval_lt_upperBound`,
  `Papers.arxiv_2109_09474.rayleighDiscreteOptInterval_lt_uniformUpperBound`,
  `Papers.arxiv_2109_09474.rayleighOptInterval_lt_upperBound`: explicit closed-form upper bounds
  on $T_s^*(n)$ and $T_s^\#$ certifying valid search intervals $(0, T_s^{(\max)}]$.
* `Papers.arxiv_2109_09474.rayleighBisectStep`,
  `Papers.arxiv_2109_09474.rayleighInnerBisectSteps`,
  `Papers.arxiv_2109_09474.rayleighInnerBisect`,
  `Papers.arxiv_2109_09474.rayleighInnerBisectMid`: inner bisection solver for
  $\frac{\partial}{\partial T_s} \mathcal{E}(T_s, n T_s) = 0$, together with bracket invariance
  (`rayleighInnerBisect_iterate_bracket`), width halving (`rayleighInnerBisect_iterate_width`),
  and $\xi$-tolerance convergence (`rayleighInnerBisect_error_le`).
* `Papers.arxiv_2109_09474.rayleighOuterSearchStep`,
  `Papers.arxiv_2109_09474.rayleighOuterSearch_iterate_bounds`,
  `Papers.arxiv_2109_09474.rayleighAlgorithm1`,
  `Papers.arxiv_2109_09474.rayleighAlgorithm1_outer_bracket`,
  `Papers.arxiv_2109_09474.rayleighAlgorithm1_spec`,
  `Papers.arxiv_2109_09474.rayleighAlgorithm1_spec_of_upperBound`,
  `Papers.arxiv_2109_09474.rayleighEnergyPenalty_self_sub_zero`,
  `Papers.arxiv_2109_09474.rayleighAlgorithm1_offset_lt_nMax_mul`,
  `Papers.arxiv_2109_09474.rayleighAlgorithm1_two_eq_periodic`: outer binary search over
  $n \in \{1, \dots, n^{(\max)}\}$ returning a valid policy $(T_s^*, n T_s^*) \in \Pi$ with
  inner $\xi / 2$ accuracy and exact boundary/floor-midpoint characterizations.
* `Papers.arxiv_2109_09474.exists_globalMin_rayleighDiscretePenalty`,
  `Papers.arxiv_2109_09474.exists_globalMin_rayleighEnergyPenalty`,
  `Papers.arxiv_2109_09474.exists_globalMin_energyPenalty_rayleighMeasure`,
  `Papers.arxiv_2109_09474.exists_globalMin_systemEnergyPenalty_rayleighMeasure`: global existence
  of discrete-offset and continuous-offset Rayleigh minimizers.

## Source correspondence

* Section 4.3 (`Algo`): `rayleighDiscreteOptIntervalUpperBound`, `rayleighOptIntervalUpperBound`,
  `rayleighDiscreteOptInterval_lt_upperBound`, `rayleighBisectStep`, `rayleighInnerBisectSteps`,
  `rayleighInnerBisect`, `rayleighInnerBisectMid`, `rayleighInnerBisect_iterate_bracket`,
  `rayleighInnerBisect_error_le`, `rayleighOuterSearchStep`, `rayleighOuterSearch_iterate_bounds`,
  `rayleighAlgorithm1`, `rayleighAlgorithm1_outer_bracket`, `rayleighAlgorithm1_spec`,
  `rayleighAlgorithm1_spec_of_upperBound`, `rayleighEnergyPenalty_self_sub_zero`,
  `rayleighAlgorithm1_offset_lt_nMax_mul`, `rayleighAlgorithm1_two_eq_periodic`.
* Section 4.3 (global discrete and joint minimizers):
  `exists_globalMin_rayleighDiscretePenalty`, `exists_globalMin_rayleighEnergyPenalty`,
  `exists_globalMin_energyPenalty_rayleighMeasure`,
  `exists_globalMin_systemEnergyPenalty_rayleighMeasure`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology

namespace Papers.arxiv_2109_09474

/-! ### Inner Bisection and Outer Discrete Search (Algorithm 1) -/

/-- One bisection step on a bracket `(lo, hi)` for the first derivative
`rayleighDiscretePenaltyDeriv α β σ n mid + n * β`. -/
noncomputable def rayleighBisectStep (α β σ : ℝ) (n : ℕ) (b : ℝ × ℝ) : ℝ × ℝ :=
  let mid := (b.1 + b.2) / 2
  if 0 ≤ rayleighDiscretePenaltyDeriv α β σ n mid + (n : ℝ) * β then
    (b.1, mid)
  else
    (mid, b.2)

/-- Definitional expansion of `rayleighBisectStep`. -/
theorem rayleighBisectStep_def (α β σ : ℝ) (n : ℕ) (b : ℝ × ℝ) :
    rayleighBisectStep α β σ n b =
      let mid := (b.1 + b.2) / 2
      if 0 ≤ rayleighDiscretePenaltyDeriv α β σ n mid + (n : ℝ) * β then
        (b.1, mid)
      else
        (mid, b.2) :=
  rfl

/-- Number of inner bisection iterations $\lceil \log_2 \lceil T_s^{(\max)} / \xi \rceil \rceil$
guaranteeing bracket width at most $\xi$. -/
noncomputable def rayleighInnerBisectSteps (TsMax ξ : ℝ) : ℕ :=
  Nat.clog 2 ⌈TsMax / ξ⌉₊

/-- Definitional expansion of `rayleighInnerBisectSteps`. -/
theorem rayleighInnerBisectSteps_def (TsMax ξ : ℝ) :
    rayleighInnerBisectSteps TsMax ξ = Nat.clog 2 ⌈TsMax / ξ⌉₊ :=
  rfl

/-- Final bracket `(TsL, TsH)` produced by the inner bisection loop starting from `(0, TsMax)`. -/
noncomputable def rayleighInnerBisect (α β σ TsMax ξ : ℝ) (n : ℕ) : ℝ × ℝ :=
  Nat.iterate (rayleighBisectStep α β σ n) (rayleighInnerBisectSteps TsMax ξ) (0, TsMax)

/-- Definitional expansion of `rayleighInnerBisect`. -/
theorem rayleighInnerBisect_def (α β σ TsMax ξ : ℝ) (n : ℕ) :
    rayleighInnerBisect α β σ TsMax ξ n =
      Nat.iterate (rayleighBisectStep α β σ n) (rayleighInnerBisectSteps TsMax ξ) (0, TsMax) :=
  rfl

/-- Midpoint approximation $\hat{T}_s(n)$ returned by the inner bisection loop. -/
noncomputable def rayleighInnerBisectMid (α β σ TsMax ξ : ℝ) (n : ℕ) : ℝ :=
  let b := rayleighInnerBisect α β σ TsMax ξ n
  (b.1 + b.2) / 2

/-- Definitional expansion of `rayleighInnerBisectMid`. -/
theorem rayleighInnerBisectMid_def (α β σ TsMax ξ : ℝ) (n : ℕ) :
    rayleighInnerBisectMid α β σ TsMax ξ n =
      ((rayleighInnerBisect α β σ TsMax ξ n).1 +
        (rayleighInnerBisect α β σ TsMax ξ n).2) / 2 :=
  rfl

private lemma rayleighBisectStep_ordered (α β σ : ℝ) (n : ℕ) {b : ℝ × ℝ}
    (h0 : 0 ≤ b.1) (hlt : b.1 < b.2) :
    0 ≤ (rayleighBisectStep α β σ n b).1 ∧
      (rayleighBisectStep α β σ n b).1 < (rayleighBisectStep α β σ n b).2 := by
  rw [rayleighBisectStep_def]
  dsimp only
  split_ifs <;> constructor <;> linarith

private lemma rayleighBisectStep_width (α β σ : ℝ) (n : ℕ) (b : ℝ × ℝ) :
    (rayleighBisectStep α β σ n b).2 - (rayleighBisectStep α β σ n b).1 = (b.2 - b.1) / 2 := by
  rw [rayleighBisectStep_def]
  dsimp only
  split_ifs <;> ring

private lemma rayleighBisectStep_bracket {α β σ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hσ : 0 < σ)
    {n : ℕ} (hn : 1 ≤ n) {b : ℝ × ℝ} (h0 : 0 ≤ b.1) (hlt : b.1 < b.2)
    (hlo : b.1 ≤ rayleighDiscreteOptInterval α β σ n)
    (hhi : rayleighDiscreteOptInterval α β σ n ≤ b.2) :
    (rayleighBisectStep α β σ n b).1 ≤ rayleighDiscreteOptInterval α β σ n ∧
      rayleighDiscreteOptInterval α β σ n ≤ (rayleighBisectStep α β σ n b).2 := by
  set Topt := rayleighDiscreteOptInterval α β σ n
  have hopt_pos : 0 < Topt := rayleighDiscreteOptInterval_pos hα hβ hσ hn
  have hopt_spec : rayleighDiscretePenaltyDeriv α β σ n Topt + (n : ℝ) * β = 0 :=
    rayleighDiscreteOptInterval_spec hα hβ hσ hn
  have hmono : StrictMonoOn
      (fun t : ℝ ↦ rayleighDiscretePenaltyDeriv α β σ n t + (n : ℝ) * β) (Set.Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
    · exact fun t ht ↦
        ((hasDerivAt_rayleighDiscretePenaltyDeriv α β hσ ht n).add_const
          _).continuousAt.continuousWithinAt
    · rw [interior_Ioi]
      intro t ht
      rw [((hasDerivAt_rayleighDiscretePenaltyDeriv α β hσ ht n).add_const _).deriv]
      exact rayleighDiscretePenaltyDeriv2_pos hα.le hβ.le (add_pos hα hβ) hσ ht n
  let mid := (b.1 + b.2) / 2
  have hmid_pos : 0 < mid := by
    dsimp only [mid]
    linarith
  rw [rayleighBisectStep_def]
  dsimp only
  split_ifs with hsign
  · refine ⟨hlo, ?_⟩
    by_contra! hgt
    have hlt_val := hmono hmid_pos hopt_pos hgt
    change rayleighDiscretePenaltyDeriv α β σ n mid + (n : ℝ) * β <
      rayleighDiscretePenaltyDeriv α β σ n Topt + (n : ℝ) * β at hlt_val
    linarith
  · refine ⟨?_, hhi⟩
    push Not at hsign
    by_contra! hlt_opt
    have hle_val := hmono.monotoneOn hopt_pos hmid_pos hlt_opt.le
    change rayleighDiscretePenaltyDeriv α β σ n Topt + (n : ℝ) * β ≤
      rayleighDiscretePenaltyDeriv α β σ n mid + (n : ℝ) * β at hle_val
    linarith

/-- Ordering preservation along `k` iterations of `rayleighBisectStep`. -/
theorem rayleighInnerBisect_iterate_ordered (α β σ : ℝ) (n : ℕ) {lo hi : ℝ}
    (h0 : 0 ≤ lo) (hlt : lo < hi) (k : ℕ) :
    0 ≤ ((rayleighBisectStep α β σ n)^[k] (lo, hi)).1 ∧
      ((rayleighBisectStep α β σ n)^[k] (lo, hi)).1 <
        ((rayleighBisectStep α β σ n)^[k] (lo, hi)).2 := by
  induction k with
  | zero => exact ⟨h0, hlt⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact rayleighBisectStep_ordered α β σ n ih.1 ih.2

/-- Exact geometric width halving `(hi - lo) / 2 ^ k` along `k` iterations of
`rayleighBisectStep`. -/
theorem rayleighInnerBisect_iterate_width (α β σ : ℝ) (n : ℕ) (lo hi : ℝ) (k : ℕ) :
    ((rayleighBisectStep α β σ n)^[k] (lo, hi)).2 -
        ((rayleighBisectStep α β σ n)^[k] (lo, hi)).1 =
      (hi - lo) / 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', rayleighBisectStep_width, ih, pow_succ]
    ring

/-- Bracket invariance: if `rayleighDiscreteOptInterval α β σ n ∈ [lo, hi]`, then every iterate of
`rayleighBisectStep` continues to bracket `rayleighDiscreteOptInterval α β σ n`. -/
theorem rayleighInnerBisect_iterate_bracket {α β σ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hσ : 0 < σ)
    {n : ℕ} (hn : 1 ≤ n) {lo hi : ℝ} (h0 : 0 ≤ lo) (hlt : lo < hi)
    (hlo : lo ≤ rayleighDiscreteOptInterval α β σ n)
    (hhi : rayleighDiscreteOptInterval α β σ n ≤ hi) (k : ℕ) :
    ((rayleighBisectStep α β σ n)^[k] (lo, hi)).1 ≤ rayleighDiscreteOptInterval α β σ n ∧
      rayleighDiscreteOptInterval α β σ n ≤ ((rayleighBisectStep α β σ n)^[k] (lo, hi)).2 := by
  induction k with
  | zero => exact ⟨hlo, hhi⟩
  | succ k ih =>
    have hord := rayleighInnerBisect_iterate_ordered α β σ n h0 hlt k
    rw [Function.iterate_succ_apply']
    exact rayleighBisectStep_bracket hα hβ hσ hn hord.1 hord.2 ih.1 ih.2

/-- Positivity of the inner bisection midpoint `rayleighInnerBisectMid` for `0 < TsMax`. -/
theorem rayleighInnerBisectMid_pos (α β σ : ℝ) {TsMax : ℝ} (hTs : 0 < TsMax) (ξ : ℝ) (n : ℕ) :
    0 < rayleighInnerBisectMid α β σ TsMax ξ n := by
  rw [rayleighInnerBisectMid_def, rayleighInnerBisect_def]
  have hord := rayleighInnerBisect_iterate_ordered α β σ n le_rfl hTs
    (rayleighInnerBisectSteps TsMax ξ)
  linarith

/-- Convergence of the inner bisection solver: for `0 < TsMax`, `0 < ξ`, and
`rayleighDiscreteOptInterval α β σ n ≤ TsMax`, the final bracket width is at most `ξ` and the
midpoint error is at most `ξ / 2`. -/
theorem rayleighInnerBisect_error_le {α β σ TsMax ξ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hσ : 0 < σ) {n : ℕ} (hn : 1 ≤ n)
    (hTs : 0 < TsMax) (hξ : 0 < ξ)
    (hle : rayleighDiscreteOptInterval α β σ n ≤ TsMax) :
    (rayleighInnerBisect α β σ TsMax ξ n).2 - (rayleighInnerBisect α β σ TsMax ξ n).1 ≤ ξ ∧
      |rayleighInnerBisectMid α β σ TsMax ξ n - rayleighDiscreteOptInterval α β σ n| ≤ ξ / 2 := by
  set k := rayleighInnerBisectSteps TsMax ξ
  let b := rayleighInnerBisect α β σ TsMax ξ n
  set Topt := rayleighDiscreteOptInterval α β σ n
  have hopt_pos : 0 < Topt := rayleighDiscreteOptInterval_pos hα hβ hσ hn
  have hbr := rayleighInnerBisect_iterate_bracket hα hβ hσ hn le_rfl hTs hopt_pos.le hle k
  have hwid : b.2 - b.1 = TsMax / 2 ^ k := by
    simpa [b, k, rayleighInnerBisect_def] using
      rayleighInnerBisect_iterate_width α β σ n 0 TsMax k
  have hpow_nat : ⌈TsMax / ξ⌉₊ ≤ 2 ^ k := Nat.le_pow_clog one_lt_two _
  have hpow_real : TsMax / ξ ≤ (2 : ℝ) ^ k := by
    have h1 : TsMax / ξ ≤ (⌈TsMax / ξ⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈TsMax / ξ⌉₊ : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast hpow_nat
    simpa using h1.trans h2
  have hwid_le : b.2 - b.1 ≤ ξ := by
    rw [hwid, div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hξ] at hpow_real
    linarith
  refine ⟨hwid_le, ?_⟩
  have hbr' : b.1 ≤ Topt ∧ Topt ≤ b.2 := hbr
  rw [rayleighInnerBisectMid_def]
  change |(b.1 + b.2) / 2 - Topt| ≤ ξ / 2
  rw [abs_le]
  constructor <;> linarith [hbr'.1, hbr'.2]

/-- One outer binary-search step on `(nL, nH)` comparing $\mathcal{E}(T_s, n T_s)$ against
$\mathcal{E}(T_s, (n - 1) T_s)$ at the midpoint $n = (n_L + n_H) / 2$. -/
noncomputable def rayleighOuterSearchStep (α β σ TsMax ξ : ℝ) (b : ℕ × ℕ) : ℕ × ℕ :=
  let n := (b.1 + b.2) / 2
  let Ts := rayleighInnerBisectMid α β σ TsMax ξ n
  if 0 ≤ rayleighEnergyPenalty α β σ Ts ((n : ℝ) * Ts) -
      rayleighEnergyPenalty α β σ Ts (((n - 1 : ℕ) : ℝ) * Ts) then
    (b.1, n)
  else
    (n, b.2)

/-- Definitional expansion of `rayleighOuterSearchStep`. -/
theorem rayleighOuterSearchStep_def (α β σ TsMax ξ : ℝ) (b : ℕ × ℕ) :
    rayleighOuterSearchStep α β σ TsMax ξ b =
      let n := (b.1 + b.2) / 2
      let Ts := rayleighInnerBisectMid α β σ TsMax ξ n
      if 0 ≤ rayleighEnergyPenalty α β σ Ts ((n : ℝ) * Ts) -
          rayleighEnergyPenalty α β σ Ts (((n - 1 : ℕ) : ℝ) * Ts) then
        (b.1, n)
      else
        (n, b.2) :=
  rfl

private lemma rayleighOuterSearchStep_bounds (α β σ TsMax ξ : ℝ) {b : ℕ × ℕ}
    (h1 : 1 ≤ b.1) (hle : b.1 ≤ b.2) :
    1 ≤ (rayleighOuterSearchStep α β σ TsMax ξ b).1 ∧
      (rayleighOuterSearchStep α β σ TsMax ξ b).1 ≤
        (rayleighOuterSearchStep α β σ TsMax ξ b).2 ∧
      (rayleighOuterSearchStep α β σ TsMax ξ b).2 ≤ b.2 := by
  rw [rayleighOuterSearchStep_def]
  rcases b with ⟨b1, b2⟩
  dsimp only
  split_ifs <;> omega

/-- Bounds preservation $1 \le n_L \le n_H \le n_{\mathrm{init}, H}$ along `k` iterations of
`rayleighOuterSearchStep`. -/
theorem rayleighOuterSearch_iterate_bounds (α β σ TsMax ξ : ℝ) {nL nH : ℕ}
    (h1 : 1 ≤ nL) (hle : nL ≤ nH) (k : ℕ) :
    1 ≤ ((rayleighOuterSearchStep α β σ TsMax ξ)^[k] (nL, nH)).1 ∧
      ((rayleighOuterSearchStep α β σ TsMax ξ)^[k] (nL, nH)).1 ≤
        ((rayleighOuterSearchStep α β σ TsMax ξ)^[k] (nL, nH)).2 ∧
      ((rayleighOuterSearchStep α β σ TsMax ξ)^[k] (nL, nH)).2 ≤ nH := by
  induction k with
  | zero => exact ⟨h1, hle, le_rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hstep := rayleighOuterSearchStep_bounds α β σ TsMax ξ ih.1 ih.2.1
    exact ⟨hstep.1, hstep.2.1, hstep.2.2.trans ih.2.2⟩

/-- Sampling policy $(T_s^*, n T_s^*) \in \Pi$ produced by Algorithm 1 after
$\lceil \log_2(n^{(\max)} - 1) \rceil + 1$ outer binary-search iterations on `[1, nMax]`. -/
noncomputable def rayleighAlgorithm1 (α β σ TsMax ξ : ℝ) (nMax : ℕ)
    (hTs : 0 < TsMax) (hn : 1 ≤ nMax) : SamplingPolicy :=
  let steps := Nat.clog 2 (nMax - 1) + 1
  let b := Nat.iterate (rayleighOuterSearchStep α β σ TsMax ξ) steps (1, nMax)
  let n := (b.1 + b.2) / 2
  let Ts := rayleighInnerBisectMid α β σ TsMax ξ n
  have hTs_pos : 0 < Ts := rayleighInnerBisectMid_pos α β σ hTs ξ n
  have hn_pos : 1 ≤ n := by
    have hb := rayleighOuterSearch_iterate_bounds α β σ TsMax ξ le_rfl hn steps
    have hb1 : 1 ≤ b.1 := hb.1
    have hb2 : b.1 ≤ b.2 := hb.2.1
    dsimp only [n]
    omega
  have hle_off : Ts ≤ (n : ℝ) * Ts :=
    le_mul_of_one_le_left hTs_pos.le (by exact_mod_cast hn_pos)
  ⟨Ts, (n : ℝ) * Ts, hTs_pos, hle_off⟩

/-- Definitional expansion of `rayleighAlgorithm1`. -/
theorem rayleighAlgorithm1_def (α β σ TsMax ξ : ℝ) (nMax : ℕ)
    (hTs : 0 < TsMax) (hn : 1 ≤ nMax) :
    let steps := Nat.clog 2 (nMax - 1) + 1
    let b := Nat.iterate (rayleighOuterSearchStep α β σ TsMax ξ) steps (1, nMax)
    let n := (b.1 + b.2) / 2
    let Ts := rayleighInnerBisectMid α β σ TsMax ξ n
    (rayleighAlgorithm1 α β σ TsMax ξ nMax hTs hn).Ts = Ts ∧
      (rayleighAlgorithm1 α β σ TsMax ξ nMax hTs hn).offset = (n : ℝ) * Ts :=
  ⟨rfl, rfl⟩

/-- The policy returned by `rayleighAlgorithm1` satisfies $\delta = n T_s$ for an integer
$1 \le n \le n^{(\max)}$. -/
theorem rayleighAlgorithm1_offset_eq (α β σ TsMax ξ : ℝ) (nMax : ℕ)
    (hTs : 0 < TsMax) (hn : 1 ≤ nMax) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ nMax ∧
      (rayleighAlgorithm1 α β σ TsMax ξ nMax hTs hn).offset =
        (n : ℝ) * (rayleighAlgorithm1 α β σ TsMax ξ nMax hTs hn).Ts := by
  let steps := Nat.clog 2 (nMax - 1) + 1
  let b := Nat.iterate (rayleighOuterSearchStep α β σ TsMax ξ) steps (1, nMax)
  let n := (b.1 + b.2) / 2
  have hb := rayleighOuterSearch_iterate_bounds α β σ TsMax ξ le_rfl hn steps
  have hb1 : 1 ≤ b.1 := hb.1
  have hb2 : b.1 ≤ b.2 := hb.2.1
  have hb3 : b.2 ≤ nMax := hb.2.2
  refine ⟨n, by dsimp only [n]; omega, by dsimp only [n]; omega, rfl⟩

/-! ### Closed-Form $T_s^{(\max)}$ Upper Bounds and End-to-End Algorithm 1 Guarantees -/

/-- Explicit closed-form upper bound
$2\sigma + \frac{16\sigma}{n} + \frac{64\alpha}{n^2 \beta}$ on the $n$-th discrete optimal
sampling interval $T_s^*(n)$ for $n \ge 1$. -/
noncomputable def rayleighDiscreteOptIntervalUpperBound (α β σ : ℝ) (n : ℕ) : ℝ :=
  2 * σ + 16 * σ / (n : ℝ) + 64 * α / ((n : ℝ) ^ 2 * β)

/-- Definitional expansion of `rayleighDiscreteOptIntervalUpperBound`. -/
theorem rayleighDiscreteOptIntervalUpperBound_def (α β σ : ℝ) (n : ℕ) :
    rayleighDiscreteOptIntervalUpperBound α β σ n =
      2 * σ + 16 * σ / (n : ℝ) + 64 * α / ((n : ℝ) ^ 2 * β) :=
  rfl

/-- Uniform closed-form upper bound $18\sigma + \frac{64\alpha}{\beta}$ dominating
`rayleighDiscreteOptInterval α β σ n` for every $n \ge 1$ (as well as `rayleighOptInterval α β σ`).
-/
noncomputable def rayleighOptIntervalUpperBound (α β σ : ℝ) : ℝ :=
  18 * σ + 64 * α / β

/-- Definitional expansion of `rayleighOptIntervalUpperBound`. -/
theorem rayleighOptIntervalUpperBound_def (α β σ : ℝ) :
    rayleighOptIntervalUpperBound α β σ = 18 * σ + 64 * α / β :=
  rfl

/-- Positivity of `rayleighDiscreteOptIntervalUpperBound α β σ n` for $\alpha \ge 0$, $\beta > 0$,
$\sigma > 0$, and $n \ge 1$. -/
theorem rayleighDiscreteOptIntervalUpperBound_pos {α β σ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hσ : 0 < σ) {n : ℕ} (hn : 1 ≤ n) :
    0 < rayleighDiscreteOptIntervalUpperBound α β σ n := by
  rw [rayleighDiscreteOptIntervalUpperBound_def]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  positivity

/-- Positivity of `rayleighOptIntervalUpperBound α β σ` for $\alpha \ge 0$, $\beta > 0$, and
$\sigma > 0$. -/
theorem rayleighOptIntervalUpperBound_pos {α β σ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hσ : 0 < σ) :
    0 < rayleighOptIntervalUpperBound α β σ := by
  rw [rayleighOptIntervalUpperBound_def]
  positivity

/-- Uniform domination `rayleighDiscreteOptIntervalUpperBound α β σ n ≤
rayleighOptIntervalUpperBound α β σ` for all $n \ge 1$. -/
theorem rayleighDiscreteOptIntervalUpperBound_le {α β σ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hσ : 0 < σ) {n : ℕ} (hn : 1 ≤ n) :
    rayleighDiscreteOptIntervalUpperBound α β σ n ≤ rayleighOptIntervalUpperBound α β σ := by
  rw [rayleighDiscreteOptIntervalUpperBound_def, rayleighOptIntervalUpperBound_def]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have h1 : 16 * σ / (n : ℝ) ≤ 16 * σ := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have h2 : 64 * α / ((n : ℝ) ^ 2 * β) ≤ 64 * α / β := by
    rw [div_le_div_iff₀ (by positivity) hβ]
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 64 * α) hβ.le]
  linarith

private lemma rayleighDiscretePenaltyDeriv_eq_tsum (α β : ℝ) {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t)
    (n : ℕ) :
    rayleighDiscretePenaltyDeriv α β σ n t =
      ∑' m : ℕ,
        (β - ((m + n : ℕ) : ℝ) ^ 2 * t * (α + β * t) / σ ^ 2) *
          Real.exp (-(((m + n : ℕ) : ℝ) ^ 2 * t ^ 2) / (2 * σ ^ 2)) := by
  let g : ℕ → ℝ := fun k ↦
    (β - (k : ℝ) ^ 2 * t * (α + β * t) / σ ^ 2) *
      Real.exp (-((k : ℝ) ^ 2 * t ^ 2) / (2 * σ ^ 2))
  have hs0 := (summable_rayleighPeriodicSeries hσ ht).mul_left β
  have hs1 := (summable_rayleighPeriodicSeriesDeriv hσ ht).mul_left (α + β * t)
  have hgsumm : Summable g := by
    refine (hs0.add hs1).congr fun k ↦ ?_
    dsimp only [g]
    ring
  have hper_eq : rayleighPeriodicPenaltyDeriv α β σ t = ∑' k : ℕ, g k := by
    have hlin : rayleighPeriodicPenaltyDeriv α β σ t =
        β * rayleighPeriodicSeries σ t +
          (α + β * t) * rayleighPeriodicSeriesDeriv σ t := by
      rw [rayleighPeriodicPenaltyDeriv_def, rayleighWaitSeriesDeriv_def]
      ring
    rw [hlin, rayleighPeriodicSeries_def, rayleighPeriodicSeriesDeriv_def,
      ← tsum_mul_left, ← tsum_mul_left, ← hs0.tsum_add hs1]
    refine tsum_congr fun k ↦ ?_
    dsimp only [g]
    ring
  rw [rayleighDiscretePenaltyDeriv_def, hper_eq, ← hgsumm.sum_add_tsum_nat_add n]
  change (∑ k ∈ Finset.range n, g k) + (∑' m : ℕ, g (m + n)) - ∑ k ∈ Finset.range n, g k =
    ∑' m : ℕ, g (m + n)
  ring

private lemma rayleighDiscretePenalty_term_ge {α β σ U : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hσ : 0 < σ) (hU_pos : 0 < U) {n : ℕ} (hn : 1 ≤ n)
    (hu_gt2 : 2 < U / σ) (hnu_gt16 : 16 < (n : ℝ) * (U / σ))
    (hn2u_gt : 64 * α / (β * σ) < (n : ℝ) ^ 2 * (U / σ)) (m : ℕ) :
    -((β / 4) * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m)) ≤
      (β - ((m + n : ℕ) : ℝ) ^ 2 * U * (α + β * U) / σ ^ 2) *
        Real.exp (-(((m + n : ℕ) : ℝ) ^ 2 * U ^ 2) / (2 * σ ^ 2)) := by
  let u : ℝ := U / σ
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  let j : ℝ := ((m + n : ℕ) : ℝ)
  have hj_ge_n : (n : ℝ) ≤ j := Nat.cast_le.mpr (by omega)
  have hj1 : 1 ≤ j := hn1.trans hj_ge_n
  have hj2_ge_n2 : (n : ℝ) ^ 2 ≤ j ^ 2 := pow_le_pow_left₀ hn_pos.le hj_ge_n 2
  have hj2_ge_m : 1 + (m : ℝ) ≤ j ^ 2 := by
    dsimp only [j]
    exact_mod_cast (show 1 + m ≤ (m + n) ^ 2 by nlinarith)
  let x : ℝ := j ^ 2 * u ^ 2 / 2
  have hx_eq : -(((m + n : ℕ) : ℝ) ^ 2 * U ^ 2) / (2 * σ ^ 2) = -x := by
    change -(j ^ 2 * U ^ 2) / (2 * σ ^ 2) = -(j ^ 2 * (U / σ) ^ 2 / 2)
    field_simp [hσ.ne']
  rw [hx_eq]
  have hx_nn : 0 ≤ x := by positivity
  have hx2_ge_m : (m : ℝ) + 1 ≤ x / 2 := by
    have hu2 : 4 ≤ u ^ 2 := by dsimp only [u]; nlinarith
    have h1 : 1 + (m : ℝ) ≤ j ^ 2 * (u ^ 2 / 4) := by nlinarith
    have h2 : j ^ 2 * (u ^ 2 / 4) = x / 2 := by dsimp only [x]; ring
    linarith
  have hexp_inv : Real.exp (-(x / 2)) = (Real.exp (x / 2))⁻¹ := Real.exp_neg (x / 2)
  have hexp_half1 : Real.exp (-(x / 2)) ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hpow : (2 : ℝ) ^ (m + 1) ≤ Real.exp (x / 2) := by
      calc (2 : ℝ) ^ (m + 1) ≤ Real.exp 1 ^ (m + 1) := pow_le_pow_left₀ (by norm_num) h2e _
        _ = Real.exp (((m + 1 : ℕ) : ℝ) * 1) := (Real.exp_nat_mul 1 (m + 1)).symm
        _ ≤ Real.exp (x / 2) := Real.exp_le_exp.mpr (by push_cast; linarith)
    rw [hexp_inv]
    calc (Real.exp (x / 2))⁻¹ ≤ ((2 : ℝ) ^ (m + 1))⁻¹ := inv_anti₀ (by positivity) hpow
      _ = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m := by
          rw [pow_succ', mul_inv, ← inv_pow]
          norm_num
  have hexp_sum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ x / 2) 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hexp_sum
  norm_num at hexp_sum
  have hquad_term : (j ^ 2 * U * (α + β * U) / σ ^ 2) * Real.exp (-(x / 2)) ≤ β / 4 := by
    have hcoeff : j ^ 2 * U * (α + β * U) / σ ^ 2 = j ^ 2 * u * (α / σ + β * u) := by
      dsimp only [u]; field_simp [hσ.ne']
    have hden_pos : 0 < j ^ 4 * u ^ 4 / 32 := by positivity
    have hexp_ge_quart : j ^ 4 * u ^ 4 / 32 ≤ Real.exp (x / 2) := by
      have h1 : (x / 2) ^ 2 / 2 = j ^ 4 * u ^ 4 / 32 := by dsimp only [x]; ring
      have h2 : 0 ≤ x / 2 := by positivity
      linarith
    have hbound1 : (j ^ 2 * u * (α / σ + β * u)) * Real.exp (-(x / 2)) ≤
        32 * (α / σ + β * u) / ((n : ℝ) ^ 2 * u ^ 3) := by
      rw [hexp_inv]
      calc (j ^ 2 * u * (α / σ + β * u)) * (Real.exp (x / 2))⁻¹
          ≤ (j ^ 2 * u * (α / σ + β * u)) * (j ^ 4 * u ^ 4 / 32)⁻¹ :=
            mul_le_mul_of_nonneg_left (inv_anti₀ hden_pos hexp_ge_quart) (by positivity)
        _ = 32 * (α / σ + β * u) / (j ^ 2 * u ^ 3) := by
            have hj_ne : j ≠ 0 := by linarith
            have hu_ne : u ≠ 0 := by dsimp only [u]; linarith
            field_simp [hj_ne, hu_ne]
        _ ≤ 32 * (α / σ + β * u) / ((n : ℝ) ^ 2 * u ^ 3) := by
            refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
            exact mul_le_mul_of_nonneg_right hj2_ge_n2 (by positivity)
    have hpart_a : 32 * (α / σ) / ((n : ℝ) ^ 2 * u ^ 3) ≤ β / 8 := by
      have h1 : 256 * (α / σ) ≤ β * ((n : ℝ) ^ 2 * u ^ 3) := by
        have ha1 : 64 * (α / σ) ≤ β * ((n : ℝ) ^ 2 * u) := by
          have hn2u' : 64 * α / (β * σ) < (n : ℝ) ^ 2 * u := hn2u_gt
          rw [div_lt_iff₀ (by positivity)] at hn2u'
          have : 64 * (α / σ) * (β * σ) = 64 * α * β := by field_simp [hσ.ne']
          nlinarith [mul_pos hβ hσ]
        have hu2 : 4 ≤ u ^ 2 := by dsimp only [u]; nlinarith
        have hub : 0 ≤ β * ((n : ℝ) ^ 2 * u) := by positivity
        calc 256 * (α / σ) = 4 * (64 * (α / σ)) := by ring
          _ ≤ 4 * (β * ((n : ℝ) ^ 2 * u)) := by linarith
          _ ≤ u ^ 2 * (β * ((n : ℝ) ^ 2 * u)) := mul_le_mul_of_nonneg_right hu2 hub
          _ = β * ((n : ℝ) ^ 2 * u ^ 3) := by ring
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hpart_b : 32 * (β * u) / ((n : ℝ) ^ 2 * u ^ 3) ≤ β / 8 := by
      have h1 : 256 * (β * u) ≤ β * ((n : ℝ) ^ 2 * u ^ 3) := by
        have hnu2 : 256 ≤ ((n : ℝ) * u) ^ 2 := by dsimp only [u]; nlinarith
        have hbu : 0 < β * u := by positivity
        calc 256 * (β * u) ≤ ((n : ℝ) * u) ^ 2 * (β * u) :=
              mul_le_mul_of_nonneg_right hnu2 hbu.le
          _ = β * ((n : ℝ) ^ 2 * u ^ 3) := by ring
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hsum_ab : 32 * (α / σ + β * u) / ((n : ℝ) ^ 2 * u ^ 3) ≤ β / 4 := by
      rw [mul_add, add_div]
      exact (add_le_add hpart_a hpart_b).trans_eq (by ring)
    rw [hcoeff]
    exact hbound1.trans hsum_ab
  have hexp_split : Real.exp (-x) = Real.exp (-(x / 2)) * Real.exp (-(x / 2)) := by
    rw [← Real.exp_add]
    exact congrArg Real.exp (by ring)
  have hprod_le : (j ^ 2 * U * (α + β * U) / σ ^ 2) * Real.exp (-x) ≤
      (β / 4) * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m) := by
    rw [hexp_split, ← mul_assoc]
    have hpos_half : 0 ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m :=
      mul_nonneg (by norm_num) (pow_nonneg (by norm_num) m)
    exact mul_le_mul hquad_term hexp_half1 (Real.exp_pos _).le (by linarith)
  have hfirst_nn : 0 ≤ β * Real.exp (-x) := mul_nonneg hβ.le (Real.exp_pos _).le
  change -((β / 4) * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m)) ≤
    (β - j ^ 2 * U * (α + β * U) / σ ^ 2) * Real.exp (-x)
  rw [sub_mul, ← zero_sub]
  exact sub_le_sub hfirst_nn hprod_le

/-- Explicit closed-form upper bound on `rayleighDiscreteOptInterval α β σ n`:
$T_s^*(n) < 2\sigma + \frac{16\sigma}{n} + \frac{64\alpha}{n^2 \beta}$ for all $\alpha, \beta,
\sigma > 0$ and $n \ge 1$. -/
theorem rayleighDiscreteOptInterval_lt_upperBound {α β σ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hσ : 0 < σ) {n : ℕ} (hn : 1 ≤ n) :
    rayleighDiscreteOptInterval α β σ n < rayleighDiscreteOptIntervalUpperBound α β σ n := by
  have hU_pos : 0 < rayleighDiscreteOptIntervalUpperBound α β σ n :=
    rayleighDiscreteOptIntervalUpperBound_pos hα.le hβ hσ hn
  obtain ⟨U, hU_eq⟩ : ∃ U, U = rayleighDiscreteOptIntervalUpperBound α β σ n := ⟨_, rfl⟩
  rw [← hU_eq] at hU_pos ⊢
  let u : ℝ := U / σ
  have hu_def : u = 2 + 16 / (n : ℝ) + 64 * α / ((n : ℝ) ^ 2 * β * σ) := by
    dsimp only [u]
    rw [hU_eq, rayleighDiscreteOptIntervalUpperBound_def]
    field_simp [hσ.ne', hβ.ne']
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hu_gt2 : 2 < U / σ := by
    change 2 < u
    rw [hu_def]
    have hpos1 : 0 < 16 / (n : ℝ) := by positivity
    have hpos2 : 0 < 64 * α / ((n : ℝ) ^ 2 * β * σ) := by positivity
    linarith
  have hnu_gt16 : 16 < (n : ℝ) * (U / σ) := by
    change 16 < (n : ℝ) * u
    calc (16 : ℝ) = (n : ℝ) * (16 / (n : ℝ)) := by field_simp [hn_pos.ne']
      _ < (n : ℝ) * u := by
          refine mul_lt_mul_of_pos_left ?_ hn_pos
          rw [hu_def]
          have hpos2 : 0 < 64 * α / ((n : ℝ) ^ 2 * β * σ) := by positivity
          linarith
  have hn2u_gt : 64 * α / (β * σ) < (n : ℝ) ^ 2 * (U / σ) := by
    change 64 * α / (β * σ) < (n : ℝ) ^ 2 * u
    calc 64 * α / (β * σ)
        = (n : ℝ) ^ 2 * (64 * α / ((n : ℝ) ^ 2 * β * σ)) := by
          field_simp [hn_pos.ne', hβ.ne', hσ.ne']
      _ < (n : ℝ) ^ 2 * u := by
          refine mul_lt_mul_of_pos_left ?_ (by positivity)
          rw [hu_def]
          have hpos1 : 0 < 16 / (n : ℝ) := by positivity
          linarith
  have hgeom : Summable (fun m : ℕ ↦ (β / 4) * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m)) :=
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _).mul_left _
  have hs0 := (summable_rayleighPeriodicSeries hσ hU_pos).mul_left β
  have hs1 := (summable_rayleighPeriodicSeriesDeriv hσ hU_pos).mul_left (α + β * U)
  have hgsumm_full : Summable (fun k : ℕ ↦
      (β - (k : ℝ) ^ 2 * U * (α + β * U) / σ ^ 2) *
        Real.exp (-((k : ℝ) ^ 2 * U ^ 2) / (2 * σ ^ 2))) := by
    refine (hs0.add hs1).congr fun k ↦ ?_
    ring
  have hgsumm := (summable_nat_add_iff n).2 hgsumm_full
  have hterm_ge : ∀ m : ℕ,
      -((β / 4) * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m)) ≤
        (β - ((m + n : ℕ) : ℝ) ^ 2 * U * (α + β * U) / σ ^ 2) *
          Real.exp (-(((m + n : ℕ) : ℝ) ^ 2 * U ^ 2) / (2 * σ ^ 2)) :=
    rayleighDiscretePenalty_term_ge hα hβ hσ hU_pos hn hu_gt2 hnu_gt16 hn2u_gt
  have htsum_ge : -(β / 4) ≤ rayleighDiscretePenaltyDeriv α β σ n U := by
    rw [rayleighDiscretePenaltyDeriv_eq_tsum α β hσ hU_pos n]
    have hle := hgeom.neg.tsum_le_tsum hterm_ge hgsumm
    have hgeom_val : ∑' m : ℕ, -((β / 4) * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m)) = -(β / 4) := by
      rw [tsum_neg, tsum_mul_left, tsum_mul_left, tsum_geometric_two]
      ring
    linarith
  have hderiv_pos : 0 < rayleighDiscretePenaltyDeriv α β σ n U + (n : ℝ) * β := by
    have hnb : β ≤ (n : ℝ) * β := by
      calc β = 1 * β := (one_mul _).symm
        _ ≤ (n : ℝ) * β := mul_le_mul_of_nonneg_right hn1 hβ.le
    linarith
  have hopt_spec : rayleighDiscretePenaltyDeriv α β σ n (rayleighDiscreteOptInterval α β σ n) +
      (n : ℝ) * β = 0 :=
    rayleighDiscreteOptInterval_spec hα hβ hσ hn
  have hmono : StrictMonoOn
      (fun t : ℝ ↦ rayleighDiscretePenaltyDeriv α β σ n t + (n : ℝ) * β) (Set.Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
    · exact fun t ht ↦
        ((hasDerivAt_rayleighDiscretePenaltyDeriv α β hσ ht n).add_const
          _).continuousAt.continuousWithinAt
    · rw [interior_Ioi]
      intro t ht
      rw [((hasDerivAt_rayleighDiscretePenaltyDeriv α β hσ ht n).add_const _).deriv]
      exact rayleighDiscretePenaltyDeriv2_pos hα.le hβ.le (add_pos hα hβ) hσ ht n
  by_contra! hle_opt
  have hle_val := hmono.monotoneOn hU_pos (rayleighDiscreteOptInterval_pos hα hβ hσ hn) hle_opt
  change rayleighDiscretePenaltyDeriv α β σ n U + (n : ℝ) * β ≤
    rayleighDiscretePenaltyDeriv α β σ n (rayleighDiscreteOptInterval α β σ n) +
      (n : ℝ) * β at hle_val
  linarith

/-- Uniform closed-form upper bound $T_s^*(n) < 18\sigma + \frac{64\alpha}{\beta}$ valid for
every $n \ge 1$. -/
theorem rayleighDiscreteOptInterval_lt_uniformUpperBound {α β σ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hσ : 0 < σ) {n : ℕ} (hn : 1 ≤ n) :
    rayleighDiscreteOptInterval α β σ n < rayleighOptIntervalUpperBound α β σ :=
  (rayleighDiscreteOptInterval_lt_upperBound hα hβ hσ hn).trans_le
    (rayleighDiscreteOptIntervalUpperBound_le hα.le hβ hσ hn)

/-- Closed-form upper bound $T_s^\# < 18\sigma + \frac{64\alpha}{\beta}$ on the optimal periodic
Rayleigh sampling interval. -/
theorem rayleighOptInterval_lt_upperBound {α β σ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hσ : 0 < σ) :
    rayleighOptInterval α β σ < rayleighOptIntervalUpperBound α β σ := by
  rw [← rayleighDiscreteOptInterval_one_eq hα hβ hσ]
  exact rayleighDiscreteOptInterval_lt_uniformUpperBound hα hβ hσ le_rfl

private lemma rayleighOuterSearchStep_width (α β σ TsMax ξ : ℝ) {b : ℕ × ℕ}
    (h1 : 1 ≤ b.1) (hle : b.1 ≤ b.2) {m : ℕ} (hw : b.2 - b.1 ≤ 2 ^ (m + 1)) :
    (rayleighOuterSearchStep α β σ TsMax ξ b).2 -
      (rayleighOuterSearchStep α β σ TsMax ξ b).1 ≤ 2 ^ m := by
  rw [rayleighOuterSearchStep_def]
  rcases b with ⟨b1, b2⟩
  dsimp only at h1 hle hw ⊢
  rw [pow_succ'] at hw
  split_ifs <;> omega

private lemma rayleighOuterSearchStep_width_le_one (α β σ TsMax ξ : ℝ) {b : ℕ × ℕ}
    (h1 : 1 ≤ b.1) (hle : b.1 ≤ b.2) (hw : b.2 - b.1 ≤ 1) :
    (rayleighOuterSearchStep α β σ TsMax ξ b).2 -
      (rayleighOuterSearchStep α β σ TsMax ξ b).1 ≤ 1 := by
  rw [rayleighOuterSearchStep_def]
  rcases b with ⟨b1, b2⟩
  dsimp only at h1 hle hw ⊢
  split_ifs <;> omega

private lemma rayleighOuterSearch_iterate_width (α β σ TsMax ξ : ℝ) {nL nH : ℕ}
    (h1 : 1 ≤ nL) (hle : nL ≤ nH) {m : ℕ} (hw : nH - nL ≤ 2 ^ m) :
    ((rayleighOuterSearchStep α β σ TsMax ξ)^[m] (nL, nH)).2 -
      ((rayleighOuterSearchStep α β σ TsMax ξ)^[m] (nL, nH)).1 ≤ 1 := by
  induction m generalizing nL nH with
  | zero =>
    simpa using hw
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    have hstep_b := rayleighOuterSearchStep_bounds α β σ TsMax ξ (b := (nL, nH)) h1 hle
    have hstep_w := rayleighOuterSearchStep_width α β σ TsMax ξ (b := (nL, nH)) h1 hle hw
    exact ih hstep_b.1 hstep_b.2.1 hstep_w

/-- Final outer bracket $(n_L, n_H)$ produced by `rayleighAlgorithm1` satisfies
$1 \le n_L \le n_H \le n^{(\max)}$ and $n_H - n_L \le 1$. -/
theorem rayleighAlgorithm1_outer_bracket (α β σ TsMax ξ : ℝ) (nMax : ℕ) (hn : 1 ≤ nMax) :
    let steps := Nat.clog 2 (nMax - 1) + 1
    let b := Nat.iterate (rayleighOuterSearchStep α β σ TsMax ξ) steps (1, nMax)
    1 ≤ b.1 ∧ b.1 ≤ b.2 ∧ b.2 ≤ nMax ∧ b.2 - b.1 ≤ 1 := by
  intro steps b
  have hb := rayleighOuterSearch_iterate_bounds α β σ TsMax ξ le_rfl hn steps
  refine ⟨hb.1, hb.2.1, hb.2.2, ?_⟩
  set k := Nat.clog 2 (nMax - 1)
  have hw0 : nMax - 1 ≤ 2 ^ k := Nat.le_pow_clog one_lt_two _
  have hw_k := rayleighOuterSearch_iterate_width α β σ TsMax ξ le_rfl hn hw0
  have hb_k := rayleighOuterSearch_iterate_bounds α β σ TsMax ξ le_rfl hn k
  change ((rayleighOuterSearchStep α β σ TsMax ξ)^[k + 1] (1, nMax)).2 -
    ((rayleighOuterSearchStep α β σ TsMax ξ)^[k + 1] (1, nMax)).1 ≤ 1
  rw [Function.iterate_succ_apply']
  exact rayleighOuterSearchStep_width_le_one α β σ TsMax ξ hb_k.1 hb_k.2.1 hw_k

/-- End-to-end guarantee for `rayleighAlgorithm1`: whenever $T_s^{(\max)}$ dominates
$T_s^*(m)$ for all $1 \le m \le n^{(\max)}$, the returned sampling policy $\pi = (T_s, n T_s)$
satisfies $1 \le n \le n^{(\max)}$ and $|T_s - T_s^*(n)| \le \xi / 2$. -/
theorem rayleighAlgorithm1_spec {α β σ TsMax ξ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hσ : 0 < σ) {nMax : ℕ} (hn : 1 ≤ nMax)
    (hTs : 0 < TsMax) (hξ : 0 < ξ)
    (hbound : ∀ m : ℕ, 1 ≤ m → m ≤ nMax → rayleighDiscreteOptInterval α β σ m ≤ TsMax) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ nMax ∧
      (rayleighAlgorithm1 α β σ TsMax ξ nMax hTs hn).offset =
        (n : ℝ) * (rayleighAlgorithm1 α β σ TsMax ξ nMax hTs hn).Ts ∧
      |(rayleighAlgorithm1 α β σ TsMax ξ nMax hTs hn).Ts -
        rayleighDiscreteOptInterval α β σ n| ≤ ξ / 2 := by
  let steps := Nat.clog 2 (nMax - 1) + 1
  let b := Nat.iterate (rayleighOuterSearchStep α β σ TsMax ξ) steps (1, nMax)
  let n := (b.1 + b.2) / 2
  have hb := rayleighAlgorithm1_outer_bracket α β σ TsMax ξ nMax hn
  have hb1 : 1 ≤ b.1 := hb.1
  have hb2 : b.1 ≤ b.2 := hb.2.1
  have hb3 : b.2 ≤ nMax := hb.2.2.1
  have hn_lo : 1 ≤ n := by dsimp only [n]; omega
  have hn_hi : n ≤ nMax := by dsimp only [n]; omega
  refine ⟨n, hn_lo, hn_hi, rfl, ?_⟩
  exact (rayleighInnerBisect_error_le hα hβ hσ hn_lo hTs hξ (hbound n hn_lo hn_hi)).2

/-- End-to-end guarantee for `rayleighAlgorithm1` using the closed-form upper bound
`rayleighOptIntervalUpperBound α β σ ≤ TsMax`. -/
theorem rayleighAlgorithm1_spec_of_upperBound {α β σ TsMax ξ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hσ : 0 < σ) {nMax : ℕ} (hn : 1 ≤ nMax)
    (hξ : 0 < ξ) (hTsMax : rayleighOptIntervalUpperBound α β σ ≤ TsMax) :
    have hTs : 0 < TsMax :=
      (rayleighOptIntervalUpperBound_pos hα.le hβ hσ).trans_le hTsMax
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ nMax ∧
      (rayleighAlgorithm1 α β σ TsMax ξ nMax hTs hn).offset =
        (n : ℝ) * (rayleighAlgorithm1 α β σ TsMax ξ nMax hTs hn).Ts ∧
      |(rayleighAlgorithm1 α β σ TsMax ξ nMax hTs hn).Ts -
        rayleighDiscreteOptInterval α β σ n| ≤ ξ / 2 := by
  intro hTs
  exact rayleighAlgorithm1_spec hα hβ hσ hn hTs hξ fun m hm _ ↦
    (rayleighDiscreteOptInterval_lt_uniformUpperBound hα hβ hσ hm).le.trans hTsMax

/-- At $n = 1$, comparing $\mathcal{E}(T_s, T_s)$ with $\mathcal{E}(T_s, 0)$ (as in line 11 of
Algorithm 1, where $(n - 1) T_s = 0 < T_s$ lies outside $\Pi$) yields $-\alpha$. -/
theorem rayleighEnergyPenalty_self_sub_zero (α β : ℝ) {σ Ts : ℝ} (hσ : 0 < σ) (hTs : 0 < Ts) :
    rayleighEnergyPenalty α β σ Ts Ts - rayleighEnergyPenalty α β σ Ts 0 = -α := by
  have h0 : rayleighThetaSeries σ Ts 0 = rayleighPeriodicSeries σ Ts := by
    rw [rayleighThetaSeries_def, rayleighPeriodicSeries_def]
    refine tsum_congr fun k ↦ ?_
    congr 1
    ring
  rw [rayleighEnergyPenalty_periodic α β hσ hTs, rayleighEnergyPenalty_def, h0,
    rayleighPeriodicPenalty_def]
  ring

/-- Because `rayleighOuterSearchStep` uses integer floor midpoint `(b.1 + b.2) / 2`, the upper
endpoint `nMax` is strictly unreachable whenever `2 ≤ nMax`. -/
theorem rayleighAlgorithm1_offset_lt_nMax_mul (α β σ TsMax ξ : ℝ) {nMax : ℕ} (hn2 : 2 ≤ nMax)
    (hTs : 0 < TsMax) :
    let hn1 : 1 ≤ nMax := by omega
    (rayleighAlgorithm1 α β σ TsMax ξ nMax hTs hn1).offset <
      (nMax : ℝ) * (rayleighAlgorithm1 α β σ TsMax ξ nMax hTs hn1).Ts := by
  intro hn1
  have hlt_fst : ∀ k : ℕ, ((rayleighOuterSearchStep α β σ TsMax ξ)^[k] (1, nMax)).1 < nMax := by
    intro k
    induction k with
    | zero => dsimp only [Function.iterate_zero_apply]; omega
    | succ k ih =>
      have hbk := rayleighOuterSearch_iterate_bounds α β σ TsMax ξ le_rfl hn1 k
      have hbk2 : ((rayleighOuterSearchStep α β σ TsMax ξ)^[k] (1, nMax)).2 ≤ nMax := hbk.2.2
      rw [Function.iterate_succ_apply', rayleighOuterSearchStep_def]
      dsimp only
      split_ifs <;> omega
  let steps := Nat.clog 2 (nMax - 1) + 1
  let b := Nat.iterate (rayleighOuterSearchStep α β σ TsMax ξ) steps (1, nMax)
  let n := (b.1 + b.2) / 2
  have hb := rayleighOuterSearch_iterate_bounds α β σ TsMax ξ le_rfl hn1 steps
  have hb_lt : b.1 < nMax := hlt_fst steps
  have hb3 : b.2 ≤ nMax := hb.2.2
  have hn_lt : n < nMax := by dsimp only [n]; omega
  have hn_real : (n : ℝ) < (nMax : ℝ) := by exact_mod_cast hn_lt
  have hTs_pos : 0 < (rayleighAlgorithm1 α β σ TsMax ξ nMax hTs hn1).Ts :=
    rayleighInnerBisectMid_pos α β σ hTs ξ n
  change (n : ℝ) * (rayleighAlgorithm1 α β σ TsMax ξ nMax hTs hn1).Ts <
    (nMax : ℝ) * (rayleighAlgorithm1 α β σ TsMax ξ nMax hTs hn1).Ts
  exact mul_lt_mul_of_pos_right hn_real hTs_pos

/-- For $n^{(\max)} = 2$, integer floor midpoint `(1 + 2) / 2 = 1` fixes the outer search at
$n = 1$, so `rayleighAlgorithm1` returns the periodic policy $\delta = T_s$. -/
theorem rayleighAlgorithm1_two_eq_periodic (α β σ TsMax ξ : ℝ) (hTs : 0 < TsMax) :
    (rayleighAlgorithm1 α β σ TsMax ξ 2 hTs (by omega)).offset =
      (rayleighAlgorithm1 α β σ TsMax ξ 2 hTs (by omega)).Ts := by
  have hstep : ∀ k : ℕ, ((rayleighOuterSearchStep α β σ TsMax ξ)^[k] (1, 2)).1 = 1 ∧
      1 ≤ ((rayleighOuterSearchStep α β σ TsMax ξ)^[k] (1, 2)).2 ∧
      ((rayleighOuterSearchStep α β σ TsMax ξ)^[k] (1, 2)).2 ≤ 2 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', rayleighOuterSearchStep_def]
      rcases ih with ⟨ih1, ih2, ih3⟩
      have hmid :
          (((rayleighOuterSearchStep α β σ TsMax ξ)^[k] (1, 2)).1 +
            ((rayleighOuterSearchStep α β σ TsMax ξ)^[k] (1, 2)).2) / 2 = 1 := by
        omega
      dsimp only
      rw [hmid]
      split_ifs <;> simp [ih1, ih2, ih3]
  let steps := Nat.clog 2 (2 - 1) + 1
  have hs := hstep steps
  have hmid :
      (((rayleighOuterSearchStep α β σ TsMax ξ)^[steps] (1, 2)).1 +
        ((rayleighOuterSearchStep α β σ TsMax ξ)^[steps] (1, 2)).2) / 2 = 1 := by
    omega
  change (((((rayleighOuterSearchStep α β σ TsMax ξ)^[steps] (1, 2)).1 +
      ((rayleighOuterSearchStep α β σ TsMax ξ)^[steps] (1, 2)).2) / 2 : ℕ) : ℝ) *
    (rayleighAlgorithm1 α β σ TsMax ξ 2 hTs (by omega)).Ts =
    (rayleighAlgorithm1 α β σ TsMax ξ 2 hTs (by omega)).Ts
  rw [hmid]
  simp

/-! ### Existence of Global Discrete-Offset and Continuous-Offset Rayleigh Minimizers -/

private lemma rayleighEnergyPenalty_gt_of_large_offset {α β σ Ts δ M : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hσ : 0 < σ) (hTs : 0 < Ts)
    (hB : max 1 ((M + β * σ * Real.sqrt (Real.pi / 2) - α + 1) / β) < δ) :
    M < rayleighEnergyPenalty α β σ Ts δ := by
  have hB2 : (M + β * σ * Real.sqrt (Real.pi / 2) - α + 1) / β < δ :=
    lt_of_le_of_lt (le_max_right _ _) hB
  rw [div_lt_iff₀ hβ] at hB2
  have htheta : 0 < (α + β * Ts) * rayleighThetaSeries σ Ts δ :=
    mul_pos (by positivity) (rayleighThetaSeries_pos hσ hTs δ)
  rw [rayleighEnergyPenalty_def]
  linarith

private lemma rayleighThetaSeries_lower_bound {σ Ts δ B : ℝ}
    (hσ : 0 < σ) (hTs : 0 < Ts) (hδ0 : 0 ≤ δ) (hδB : δ ≤ B) :
    Real.exp (-(1 + B) ^ 2 / (2 * σ ^ 2)) / Ts ≤ rayleighThetaSeries σ Ts δ := by
  let N : ℕ := Nat.floor (1 / Ts) + 1
  let c₀ : ℝ := Real.exp (-(1 + B) ^ 2 / (2 * σ ^ 2))
  have hc₀_pos : 0 < c₀ := Real.exp_pos _
  have hterm_ge : ∀ k ∈ Finset.range N,
      c₀ ≤ Real.exp (-((k : ℝ) * Ts + δ) ^ 2 / (2 * σ ^ 2)) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hk_le : (k : ℝ) ≤ 1 / Ts := by
      have hk1 : k ≤ Nat.floor (1 / Ts) := by omega
      exact (Nat.cast_le.mpr hk1).trans (Nat.floor_le (by positivity))
    have hkTs : (k : ℝ) * Ts ≤ 1 := by
      rw [le_div_iff₀ hTs] at hk_le
      exact hk_le
    have hu_nn : 0 ≤ (k : ℝ) * Ts + δ := by positivity
    have hu_le : (k : ℝ) * Ts + δ ≤ 1 + B := by linarith
    have hsq : ((k : ℝ) * Ts + δ) ^ 2 ≤ (1 + B) ^ 2 := pow_le_pow_left₀ hu_nn hu_le 2
    refine Real.exp_le_exp.mpr ?_
    have hden : 0 < 2 * σ ^ 2 := by positivity
    exact div_le_div_of_nonneg_right (neg_le_neg hsq) hden.le
  have hsum_ge : (N : ℝ) * c₀ ≤
      ∑ k ∈ Finset.range N, Real.exp (-((k : ℝ) * Ts + δ) ^ 2 / (2 * σ ^ 2)) := by
    calc (N : ℝ) * c₀
        = ∑ _k ∈ Finset.range N, c₀ := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.range N, Real.exp (-((k : ℝ) * Ts + δ) ^ 2 / (2 * σ ^ 2)) :=
            Finset.sum_le_sum hterm_ge
  have htsum_ge : (N : ℝ) * c₀ ≤ rayleighThetaSeries σ Ts δ := by
    rw [rayleighThetaSeries_def]
    exact hsum_ge.trans ((summable_rayleighThetaSeries hσ hTs δ).sum_le_tsum
      (Finset.range N) (fun k _ ↦ (Real.exp_pos _).le))
  have hN_gt : 1 / Ts < (N : ℝ) := by
    dsimp only [N]
    push_cast
    exact Nat.lt_floor_add_one (1 / Ts)
  have hdiv_le : c₀ / Ts ≤ (N : ℝ) * c₀ := by
    calc c₀ / Ts = (1 / Ts) * c₀ := by ring
      _ ≤ (N : ℝ) * c₀ := mul_le_mul_of_nonneg_right hN_gt.le hc₀_pos.le
  exact hdiv_le.trans htsum_ge

private lemma exists_rayleigh_coercive_box {α β σ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hσ : 0 < σ) :
    ∃ tMin B : ℝ, 0 < tMin ∧ tMin ≤ 1 ∧ 1 ≤ B ∧
      ∀ Ts δ : ℝ, 0 < Ts → Ts ≤ δ → (Ts < tMin ∨ B < δ) →
        rayleighEnergyPenalty α β σ 1 1 < rayleighEnergyPenalty α β σ Ts δ := by
  let M : ℝ := rayleighEnergyPenalty α β σ 1 1
  let B : ℝ := max 1 ((M + β * σ * Real.sqrt (Real.pi / 2) - α + 1) / β)
  have hB1 : 1 ≤ B := le_max_left _ _
  let c₀ : ℝ := Real.exp (-(1 + B) ^ 2 / (2 * σ ^ 2))
  have hc₀_pos : 0 < c₀ := Real.exp_pos _
  let D : ℝ := max 1 (M + β * σ * Real.sqrt (Real.pi / 2) - α + 1)
  have hD_pos : 0 < D := by positivity
  let tMin : ℝ := min (1 / 2) (α * c₀ / D)
  have htMin_pos : 0 < tMin := by positivity
  have htMin_half : tMin ≤ 1 / 2 := min_le_left _ _
  have htMin_one : tMin ≤ 1 := by linarith
  refine ⟨tMin, B, htMin_pos, htMin_one, hB1, fun Ts δ hTs hTsδ hcase ↦ ?_⟩
  by_cases hB_lt : B < δ
  · exact rayleighEnergyPenalty_gt_of_large_offset hα hβ hσ hTs hB_lt
  · have hδ_le : δ ≤ B := not_lt.mp hB_lt
    have hTs_lt : Ts < tMin := hcase.resolve_right hB_lt
    have htheta := rayleighThetaSeries_lower_bound hσ hTs (hTs.trans_le hTsδ).le hδ_le
    have htheta_pos : 0 < rayleighThetaSeries σ Ts δ := rayleighThetaSeries_pos hσ hTs δ
    have hwt : α * (c₀ / Ts) ≤ (α + β * Ts) * rayleighThetaSeries σ Ts δ := by
      have h1 : α * (c₀ / Ts) ≤ α * rayleighThetaSeries σ Ts δ :=
        mul_le_mul_of_nonneg_left htheta hα.le
      have h2 : α * rayleighThetaSeries σ Ts δ ≤ (α + β * Ts) * rayleighThetaSeries σ Ts δ :=
        mul_le_mul_of_nonneg_right (by linarith [mul_pos hβ hTs]) htheta_pos.le
      exact h1.trans h2
    have hTs_bound : Ts < α * c₀ / D := lt_of_lt_of_le hTs_lt (min_le_right _ _)
    rw [lt_div_iff₀ hD_pos] at hTs_bound
    have hdiv_gt : D < α * c₀ / Ts := by
      rw [lt_div_iff₀ hTs]
      linarith
    have hD_ge : M + β * σ * Real.sqrt (Real.pi / 2) - α + 1 ≤ D := le_max_right _ _
    have hδ_nn : 0 ≤ β * δ := mul_nonneg hβ.le (hTs.trans_le hTsδ).le
    rw [rayleighEnergyPenalty_def]
    change rayleighEnergyPenalty α β σ 1 1 <
      (α + β * Ts) * rayleighThetaSeries σ Ts δ - β * σ * Real.sqrt (Real.pi / 2) + β * δ + α
    dsimp only [M] at hD_ge
    dsimp only [c₀] at hwt hdiv_gt
    rw [← mul_div_assoc] at hwt
    linarith

/-- Global existence of an optimal discrete-offset pair $(n^*, T_s^*)$ with $n^* \ge 1$ and
$T_s^* > 0$ minimizing `rayleighEnergyPenalty α β σ Ts (n * Ts)` over all $n \ge 1$ and
$T_s > 0$. -/
theorem exists_globalMin_rayleighDiscretePenalty {α β σ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hσ : 0 < σ) :
    ∃ nOpt : ℕ, 1 ≤ nOpt ∧
      ∀ n : ℕ, 1 ≤ n → ∀ Ts : ℝ, 0 < Ts →
        rayleighEnergyPenalty α β σ (rayleighDiscreteOptInterval α β σ nOpt)
            ((nOpt : ℝ) * rayleighDiscreteOptInterval α β σ nOpt) ≤
          rayleighEnergyPenalty α β σ Ts ((n : ℝ) * Ts) := by
  obtain ⟨tMin, B, htMin_pos, htMin_one, hB1, hcoerc⟩ :=
    exists_rayleigh_coercive_box hα hβ hσ
  let Nmax : ℕ := Nat.floor (B / tMin)
  have hNmax_ge : 1 ≤ Nmax := by
    refine Nat.le_floor ?_
    rw [Nat.cast_one, le_div_iff₀ htMin_pos]
    linarith
  let g : ℕ → ℝ := fun k ↦
    rayleighEnergyPenalty α β σ (rayleighDiscreteOptInterval α β σ k)
      ((k : ℝ) * rayleighDiscreteOptInterval α β σ k)
  have hne : (Finset.Icc 1 Nmax).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hNmax_ge⟩⟩
  obtain ⟨nOpt, hnOpt_mem, hnOpt_min⟩ := Finset.exists_min_image (Finset.Icc 1 Nmax) g hne
  rw [Finset.mem_Icc] at hnOpt_mem
  have hg_le_one : g nOpt ≤ rayleighEnergyPenalty α β σ 1 1 := by
    have h1 := hnOpt_min 1 (Finset.mem_Icc.mpr ⟨le_rfl, hNmax_ge⟩)
    have h2 : g 1 ≤ rayleighEnergyPenalty α β σ 1 ((1 : ℕ) * (1 : ℝ)) :=
      isMinOn_rayleighEnergyPenalty_nat_mul hα hβ hσ le_rfl zero_lt_one
    simpa using h1.trans h2
  refine ⟨nOpt, hnOpt_mem.1, fun n hn Ts hTs ↦ ?_⟩
  by_cases hn_le : n ≤ Nmax
  · have hmin_n : g n ≤ rayleighEnergyPenalty α β σ Ts ((n : ℝ) * Ts) :=
      isMinOn_rayleighEnergyPenalty_nat_mul hα hβ hσ hn hTs
    exact (hnOpt_min n (Finset.mem_Icc.mpr ⟨hn, hn_le⟩)).trans hmin_n
  · have hn_gt : Nmax < n := Nat.lt_of_not_ge hn_le
    have hn_real : B / tMin < (n : ℝ) := by
      have h1 : B / tMin < ((Nat.floor (B / tMin) : ℕ) : ℝ) + 1 :=
        Nat.lt_floor_add_one (B / tMin)
      have h2 : ((Nat.floor (B / tMin) : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by
        exact_mod_cast (by omega : Nmax + 1 ≤ n)
      exact h1.trans_le h2
    have hTs_le : Ts ≤ (n : ℝ) * Ts :=
      le_mul_of_one_le_left hTs.le (by exact_mod_cast hn)
    have hcase : Ts < tMin ∨ B < (n : ℝ) * Ts := by
      by_cases hTs_lt : Ts < tMin
      · exact Or.inl hTs_lt
      · right
        have hTs_ge : tMin ≤ Ts := le_of_not_gt hTs_lt
        rw [div_lt_iff₀ htMin_pos] at hn_real
        nlinarith
    exact hg_le_one.trans (hcoerc Ts ((n : ℝ) * Ts) hTs hTs_le hcase).le

private lemma continuousOn_rayleighEnergyPenalty_box {α β σ tMin B : ℝ}
    (hσ : 0 < σ) (htMin : 0 < tMin) :
    ContinuousOn (fun p : ℝ × ℝ ↦ rayleighEnergyPenalty α β σ p.1 p.2)
      ((Set.Icc tMin B) ×ˢ (Set.Icc tMin B)) := by
  let K : Set (ℝ × ℝ) := (Set.Icc tMin B) ×ˢ (Set.Icc tMin B)
  have htheta : ContinuousOn (fun p : ℝ × ℝ ↦ rayleighThetaSeries σ p.1 p.2) K := by
    have hfn : (fun p : ℝ × ℝ ↦ rayleighThetaSeries σ p.1 p.2) =
        fun p : ℝ × ℝ ↦ ∑' k : ℕ, Real.exp (-((k : ℝ) * p.1 + p.2) ^ 2 / (2 * σ ^ 2)) := by
      ext p
      exact rayleighThetaSeries_def σ p.1 p.2
    rw [hfn]
    refine continuousOn_tsum (fun k ↦ by fun_prop)
      (summable_rayleighThetaSeries hσ htMin tMin) fun k p hp ↦ ?_
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Real.exp_le_exp.mpr ?_
    have hden : 0 < 2 * σ ^ 2 := by positivity
    refine div_le_div_of_nonneg_right (neg_le_neg ?_) hden.le
    have h0 : 0 ≤ (k : ℝ) * tMin + tMin := by positivity
    have hle : (k : ℝ) * tMin + tMin ≤ (k : ℝ) * p.1 + p.2 := by
      have hk1 : (k : ℝ) * tMin ≤ (k : ℝ) * p.1 :=
        mul_le_mul_of_nonneg_left hp.1.1 (Nat.cast_nonneg k)
      linarith [hp.2.1]
    exact pow_le_pow_left₀ h0 hle 2
  have hfn : (fun p : ℝ × ℝ ↦ rayleighEnergyPenalty α β σ p.1 p.2) =
      fun p : ℝ × ℝ ↦ (α + β * p.1) * rayleighThetaSeries σ p.1 p.2 -
        β * σ * Real.sqrt (Real.pi / 2) + β * p.2 + α := by
    ext p
    exact rayleighEnergyPenalty_def α β σ p.1 p.2
  rw [hfn]
  exact (((((continuousOn_const.add (continuousOn_const.mul continuousOn_fst)).mul htheta).sub
    continuousOn_const).add (continuousOn_const.mul continuousOn_snd)).add continuousOn_const)

/-- Existence of a joint global minimizer $\pi^* = (T_s^*, \delta^*) \in \Pi$ minimizing
`rayleighEnergyPenalty α β σ π.Ts π.offset` over all sampling policies $\pi \in \Pi$. -/
theorem exists_globalMin_rayleighEnergyPenalty {α β σ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hσ : 0 < σ) :
    ∃ πOpt : SamplingPolicy, ∀ π : SamplingPolicy,
      rayleighEnergyPenalty α β σ πOpt.Ts πOpt.offset ≤
        rayleighEnergyPenalty α β σ π.Ts π.offset := by
  obtain ⟨tMin, B, htMin_pos, htMin_one, hB1, hcoerc⟩ :=
    exists_rayleigh_coercive_box hα hβ hσ
  let K : Set (ℝ × ℝ) := ((Set.Icc tMin B) ×ˢ (Set.Icc tMin B)) ∩ {p : ℝ × ℝ | p.1 ≤ p.2}
  have hclosed : IsClosed {p : ℝ × ℝ | p.1 ≤ p.2} := by
    have hset : {p : ℝ × ℝ | p.1 ≤ p.2} = (fun p : ℝ × ℝ ↦ p.1 - p.2) ⁻¹' Set.Iic 0 := by
      ext p
      simp
    rw [hset]
    exact isClosed_Iic.preimage (continuous_fst.sub continuous_snd)
  have hK_compact : IsCompact K := (isCompact_Icc.prod isCompact_Icc).inter_right hclosed
  have h11_mem : (1, 1) ∈ K := ⟨⟨⟨htMin_one, hB1⟩, ⟨htMin_one, hB1⟩⟩, show (1 : ℝ) ≤ 1 from le_rfl⟩
  have hK_cont : ContinuousOn (fun p : ℝ × ℝ ↦ rayleighEnergyPenalty α β σ p.1 p.2) K :=
    (continuousOn_rayleighEnergyPenalty_box hσ htMin_pos).mono Set.inter_subset_left
  obtain ⟨pOpt, hpOpt_mem, hpOpt_min⟩ := hK_compact.exists_isMinOn ⟨(1, 1), h11_mem⟩ hK_cont
  have hpOpt_le_one : rayleighEnergyPenalty α β σ pOpt.1 pOpt.2 ≤
      rayleighEnergyPenalty α β σ 1 1 :=
    hpOpt_min h11_mem
  refine ⟨⟨pOpt.1, pOpt.2, htMin_pos.trans_le hpOpt_mem.1.1.1, hpOpt_mem.2⟩, fun π ↦ ?_⟩
  by_cases hbox : tMin ≤ π.Ts ∧ π.offset ≤ B
  · have hmem : (π.Ts, π.offset) ∈ K :=
      ⟨⟨⟨hbox.1, π.ts_le_offset.trans hbox.2⟩, ⟨hbox.1.trans π.ts_le_offset, hbox.2⟩⟩,
        π.ts_le_offset⟩
    exact hpOpt_min hmem
  · have hcase : π.Ts < tMin ∨ B < π.offset := by
      by_cases hTs : π.Ts < tMin
      · exact Or.inl hTs
      · right
        exact lt_of_not_ge fun hB ↦ hbox ⟨le_of_not_gt hTs, hB⟩
    exact hpOpt_le_one.trans (hcoerc π.Ts π.offset π.ts_pos π.ts_le_offset hcase).le

/-- Probabilistic existence of a joint global minimizer $\pi^* = (T_s^*, \delta^*) \in \Pi$
minimizing `energyPenalty α β π T P` over all policies $\pi \in \Pi$ for a Rayleigh TTE. -/
theorem exists_globalMin_energyPenalty_rayleighMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {Ω : Type*} [MeasurableSpace Ω] {T : Ω → ℝ} {σ : ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hT : HasLaw T (rayleighMeasure σ) P) :
    ∃ πOpt : SamplingPolicy, ∀ π : SamplingPolicy,
      energyPenalty α β πOpt T P ≤ energyPenalty α β π T P := by
  have hσ : 0 < σ := pos_of_hasLaw_rayleighMeasure hT
  obtain ⟨πOpt, hmin⟩ := exists_globalMin_rayleighEnergyPenalty hα hβ hσ
  refine ⟨πOpt, fun π ↦ ?_⟩
  rw [energyPenalty_rayleighMeasure_offset α β πOpt hT,
    energyPenalty_rayleighMeasure_offset α β π hT]
  exact hmin π

/-- Probabilistic existence of a joint global minimizer $\pi^* \in \Pi$ for physical system
parameters `sys` under a Rayleigh TTE distribution. -/
theorem exists_globalMin_systemEnergyPenalty_rayleighMeasure (sys : FeedbackSystemParams)
    {Ω : Type*} [MeasurableSpace Ω] {T : Ω → ℝ} {σ : ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hT : HasLaw T (rayleighMeasure σ) P) :
    ∃ πOpt : SamplingPolicy, ∀ π : SamplingPolicy,
      systemEnergyPenalty sys πOpt T P ≤ systemEnergyPenalty sys π T P :=
  exists_globalMin_energyPenalty_rayleighMeasure sys.sampleWeight_pos sys.waitWeight_pos hT

end Papers.arxiv_2109_09474
