module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Martin Lind,
"A sharp estimate of the discrepancy of a certain numerical sequence",
arXiv:2107.13086v1, https://arxiv.org/abs/2107.13086.
Original paper copyright (c) 2021 Martin Lind, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import Papers.arxiv_2107_13086.BlockDiscrepancy
public import Papers.arxiv_2107_13086.PrimeSumAsymptotics

import Papers.arxiv_2107_13086.IncompleteKloosterman

/-!
# Sharp Star Discrepancy of the Prime-Inverse Sequence

This module formalizes the prime-inverse block prefix discrepancy estimate, the contrasting linear
lower bound for increasing uniform blocks, the prime-inverse sequence $\eta$, and the sharp
convergence rate of its star discrepancy $D_N^*(\eta)$ from Martin Lind,
*"A sharp estimate of the discrepancy of a certain numerical sequence"* (`arXiv:2107.13086v1`,
<https://arxiv.org/abs/2107.13086>):

- **Prime-inverse block prefix discrepancy**: for every prime $p$ and prefix length
  $1 \le k \le p - 1$, combining Erdős–Turán interval discrepancy with incomplete Kloosterman sum
  bounds yields $k D_k^*(E_p) \le 60 \sqrt{p} (\ln p)^2$, whence
  $\max_{1 \le k \le p_m - 1} k D_k^*(E_{p_m}) = O(m^{1/2} (\ln m)^{5/2}) = o(m)$ as $m \to \infty$.
- **Order sensitivity of uniform interior blocks**: for every prime $p$, the increasingly ordered
  block $\zeta_p = \{j / p\}_{j=1}^{p-1}$ satisfies
  $\max_{1 \le k \le p - 1} k D_k^*(\zeta_p) \ge (p - 1) / 8$, so
  $\frac{1}{m} \max_{1 \le k \le p_m - 1} k D_k^*(\zeta_{p_m}) \to \infty$ as $m \to \infty$.
- **The prime-inverse sequence $\eta$**: concatenation of the prime-inverse blocks
  $E_{p_1}, E_{p_2}, \dots$ produces a rational sequence in $[0, 1]$ whose $N$-element prefix
  decomposes into $m(N)$ complete blocks $E_{p_1}, \dots, E_{p_{m(N)}}$ followed by the first
  $N - P(m(N))$ terms of $E_{p_{m(N)+1}}$.
- **Sharp star discrepancy rate**: $D_N^*(\eta) = O(1 / \sqrt{N \ln N})$ (with sharp upper constant
  $\limsup_{N \to \infty} \sqrt{N \ln N} \, D_N^*(\eta) \le 2$, implying equidistribution of $\eta$
  in $[0, 1]$) and $\liminf_{N \to \infty} \sqrt{N \ln N} \, D_N^*(\eta) \ge 1 > 1 / 2$.

## Main declarations

All declarations below reside in `Papers.arxiv_2107_13086`:

- `mul_finStarDiscrepancy_primeInvBlock_le`, `exists_mul_finStarDiscrepancy_primeInvBlock_le`,
  `maxPrefixPrimeInvDiscrepancy`, `isBigO_maxPrefixPrimeInvDiscrepancy`,
  `tendsto_maxPrefixPrimeInvDiscrepancy_div`, `isLittleO_maxPrefixPrimeInvDiscrepancy`,
  `isLittleO_sup_mul_finStarDiscrepancy_primeInvBlock`:
  $O(\sqrt{p} (\ln p)^2)$ prefix discrepancy bound on $E_p$ and the $o(m)$ block-prefix estimate.
- `div_eight_le_sup_mul_finStarDiscrepancy_uniformInteriorBlock`,
  `tendsto_inv_mul_sup_finStarDiscrepancy_uniformInteriorBlock_atTop`:
  $(p - 1) / 8$ prefix discrepancy lower bound and divergence for the increasing block $\zeta_p$.
- `primeInvSeq`, `primeInvSeq_mem_Icc`, `primeInvSeq_le_one_sub_inv`,
  `map_range_primeInvSeq_eq_append`:
  the prime-inverse sequence $\eta$ and its finite-prefix block decomposition.
- `exists_starDiscrepancyIcc_primeInvSeq_le`, `starDiscrepancyIcc_primeInvSeq_isBigO`,
  `isEquidistributedUnitInterval_primeInvSeq`,
  `limsup_sqrt_mul_log_mul_starDiscrepancyIcc_primeInvSeq_le_two`,
  `inv_nthPrimeOne_primeBlockIndex_succ_le_starDiscrepancyIcc_primeInvSeq`,
  `one_le_liminf_sqrt_mul_log_mul_starDiscrepancyIcc_primeInvSeq`,
  `one_half_lt_liminf_sqrt_mul_log_mul_starDiscrepancyIcc_primeInvSeq`,
  `primeInvSeq_starDiscrepancy_sharp`:
  sharp $1 / \sqrt{N \ln N}$ convergence rate for $D_N^*(\eta)$.

## Source correspondence

- Section 1, lines 113–117 (`\label{etaDefn}`) and Section 4, line 313:
  `primeInvSeq`, `primeInvSeq_def`, `primeInvSeq_zero`, `primeInvSeq_one`, `primeInvSeq_two`,
  `primeInvSeq_three`, `primeInvSeq_four`, `primeInvSeq_five`, `primeInvSeq_six`,
  `primeInvSeq_seven`, `primeInvSeq_mem_Icc`, `primeInvSeq_le_one_sub_inv`,
  `map_range_primeInvSeq_eq_append`.
- Section 1, lines 123–135 (`\label{mainteo}`, `\label{mainestimate}`, `\label{mainestimate2}`)
  and Section 4, lines 308–351:
  `mul_starDiscrepancyIcc_primeInvSeq_le`, `exists_starDiscrepancyIcc_primeInvSeq_le`,
  `starDiscrepancyIcc_primeInvSeq_isBigO`, `isEquidistributedUnitInterval_primeInvSeq`,
  `isBoundedUnder_ge_sqrt_mul_log_mul_starDiscrepancyIcc_primeInvSeq`,
  `isBoundedUnder_le_sqrt_mul_log_mul_starDiscrepancyIcc_primeInvSeq`,
  `isCoboundedUnder_ge_sqrt_mul_log_mul_starDiscrepancyIcc_primeInvSeq`,
  `limsup_sqrt_mul_log_mul_starDiscrepancyIcc_primeInvSeq_le_two`,
  `inv_nthPrimeOne_primeBlockIndex_succ_le_starDiscrepancyIcc_primeInvSeq`,
  `one_le_liminf_sqrt_mul_log_mul_starDiscrepancyIcc_primeInvSeq`,
  `one_half_lt_liminf_sqrt_mul_log_mul_starDiscrepancyIcc_primeInvSeq`,
  `primeInvSeq_starDiscrepancy_sharp`.
- Section 2, lines 173–206 (`\label{inverseLemma}`, `\label{restEstimate2}`,
  `\label{restEstimate}`):
  `mul_finStarDiscrepancy_primeInvBlock_le`, `exists_mul_finStarDiscrepancy_primeInvBlock_le`,
  `maxPrefixPrimeInvDiscrepancy`, `maxPrefixPrimeInvDiscrepancy_def`,
  `le_maxPrefixPrimeInvDiscrepancy`, `maxPrefixPrimeInvDiscrepancy_nonneg`,
  `maxPrefixPrimeInvDiscrepancy_le_mul_sqrt_mul_log_sq`, `isBigO_maxPrefixPrimeInvDiscrepancy`,
  `tendsto_maxPrefixPrimeInvDiscrepancy_div`, `isLittleO_maxPrefixPrimeInvDiscrepancy`,
  `isLittleO_sup_mul_finStarDiscrepancy_primeInvBlock`.
- Section 2, lines 207–224 (`\label{orderingRemark}`, `\label{increasingOrder}`):
  `div_eight_le_sup_mul_finStarDiscrepancy_uniformInteriorBlock`,
  `tendsto_inv_mul_sup_finStarDiscrepancy_uniformInteriorBlock_atTop`.

## Formalization notes

- In Section 2, Remark 6 (`\label{orderingRemark}`, lines 215–218 of `arXiv:2107.13086v1`), the
  choice $k = (p - 1) / 2$ yields an integer index only for odd primes $p \ge 3$; for $p = 2$,
  evaluating at the unique index $k = 1$ gives $1 \cdot D_1^*(\{1/2\}) = 1/2 \ge (2 - 1)/8 = 1/8$,
  so equation `(9)` (`\label{increasingOrder}`) holds for every prime $p$
  (`div_eight_le_sup_mul_finStarDiscrepancy_uniformInteriorBlock`).
- In Section 4, line 319 of `arXiv:2107.13086v1`, the full-block term is written as
  $(p_j - 1) D_{p_j - 1}^*(E_{p_j}) = 1$; the exact value is $(p_j - 1) / p_j < 1$, so the upper
  bound $(p_j - 1) D_{p_j - 1}^*(E_{p_j}) \le 1$ (`mul_finStarDiscrepancy_primeInvBlock_le_one`)
  holds and yields the stated inequality $N D_N^*(\eta) \le m(1 + o(1))$ on line 325.
- In Section 4, lines 331–350 of `arXiv:2107.13086v1`, the proof of `\label{mainestimate2}`
  ($\liminf_{N \to \infty} \sqrt{N \ln N} \, D_N^*(\eta) > 1/2$) restricts to the block-boundary
  subsequence $N = P(m)$ with test point $r = 1 - 1 / (2 p_m)$ and concludes with the non-strict
  bound $\ge 1/2$. Evaluating for arbitrary $N \ge 1$ at $r = 1 - 1 / p_{m(N)+1}$ shows that all
  first $N$ terms lie in $[0, r]$, giving $D_N^*(\eta) \ge 1 / p_{m(N)+1}$ for every $N \ge 1$
  (`inv_nthPrimeOne_primeBlockIndex_succ_le_starDiscrepancyIcc_primeInvSeq`) and hence
  $\liminf_{N \to \infty} \sqrt{N \ln N} \, D_N^*(\eta) \ge 1 > 1/2$ over all $N \to \infty$
  (`one_le_liminf_sqrt_mul_log_mul_starDiscrepancyIcc_primeInvSeq`,
  `one_half_lt_liminf_sqrt_mul_log_mul_starDiscrepancyIcc_primeInvSeq`).
-/

public section

open Asymptotics Filter Set
open scoped Asymptotics Topology

namespace Papers.arxiv_2107_13086

/-! ### 1. Prefix Discrepancy of Prime-Inverse Blocks $E_p$ -/

/-- Explicit prefix star discrepancy bound for the prime-inverse block $E_p$: for every prime $p$
and $1 \le k \le p - 1$, $k D_k^*(E_p) \le 60 \sqrt{p} (\ln p)^2$. -/
theorem mul_finStarDiscrepancy_primeInvBlock_le {p k : ℕ} (hp : p.Prime)
    (hk : k ∈ Finset.Icc 1 (p - 1)) :
    (k : ℝ) * finStarDiscrepancy (primeInvBlock p) k ≤
      60 * Real.sqrt (p : ℝ) * (Real.log (p : ℝ)) ^ 2 := by
  classical
  obtain ⟨hk1, hkp⟩ := Finset.mem_Icc.mp hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  rw [finStarDiscrepancy_of_pos hk1, ← le_div_iff₀' hk_pos]
  refine csSup_le ⟨|(finSeqCountIcc (primeInvBlock p) k 1 : ℝ) / (k : ℝ) - 1|,
    1, ⟨zero_lt_one, le_rfl⟩, rfl⟩ ?_
  rintro y ⟨r, hr, rfl⟩
  dsimp only
  have hr_Icc : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr.1.le, hr.2⟩
  have hdiv : (finSeqCountIcc (primeInvBlock p) k r : ℝ) / (k : ℝ) - r =
      ((finSeqCountIcc (primeInvBlock p) k r : ℝ) - (k : ℝ) * r) / (k : ℝ) := by
    field_simp [hk_pos.ne']
  rw [hdiv, abs_div, abs_of_pos hk_pos, div_le_div_iff_of_pos_right hk_pos,
    finSeqCountIcc_primeInvBlock_eq_card_filter hkp r]
  simp_rw [modInvNatRep_def]
  exact abs_card_Icc_inv_val_div_sub_le hp hk hr_Icc

/-- Existential prefix star discrepancy bound for $E_p$: there exists an absolute constant $C > 0$
such that $k D_k^*(E_p) \le C \sqrt{p} (\ln p)^2$ for every prime $p$ and $1 \le k \le p - 1$. -/
theorem exists_mul_finStarDiscrepancy_primeInvBlock_le :
    ∃ C > 0, ∀ {p : ℕ}, p.Prime → ∀ k ∈ Finset.Icc 1 (p - 1),
      (k : ℝ) * finStarDiscrepancy (primeInvBlock p) k ≤
        C * Real.sqrt (p : ℝ) * (Real.log (p : ℝ)) ^ 2 :=
  ⟨60, by norm_num, fun hp k hk ↦ mul_finStarDiscrepancy_primeInvBlock_le hp hk⟩

/-- Maximum unnormalized prefix star discrepancy
$\max_{1 \le k \le p_m - 1} k D_k^*(E_{p_m})$ across all proper prefixes of the $m$-th
prime-inverse block $E_{p_m}$. -/
noncomputable def maxPrefixPrimeInvDiscrepancy (m : ℕ) : ℝ :=
  (Finset.Icc 1 (Nat.nthPrimeOne m - 1)).sup'
    (Finset.nonempty_Icc.mpr (by have h := Nat.two_le_nthPrimeOne m; omega))
    (fun k ↦ (k : ℝ) * finStarDiscrepancy (primeInvBlock (Nat.nthPrimeOne m)) k)

/-- Definitional unfolding of `maxPrefixPrimeInvDiscrepancy`. -/
theorem maxPrefixPrimeInvDiscrepancy_def (m : ℕ) :
    maxPrefixPrimeInvDiscrepancy m =
      (Finset.Icc 1 (Nat.nthPrimeOne m - 1)).sup'
        (Finset.nonempty_Icc.mpr (by have h := Nat.two_le_nthPrimeOne m; omega))
        (fun k ↦ (k : ℝ) * finStarDiscrepancy (primeInvBlock (Nat.nthPrimeOne m)) k) := by rfl

/-- Every prefix discrepancy $k D_k^*(E_{p_m})$ ($1 \le k \le p_m - 1$) is bounded above by
`maxPrefixPrimeInvDiscrepancy m`. -/
theorem le_maxPrefixPrimeInvDiscrepancy {m k : ℕ}
    (hk : k ∈ Finset.Icc 1 (Nat.nthPrimeOne m - 1)) :
    (k : ℝ) * finStarDiscrepancy (primeInvBlock (Nat.nthPrimeOne m)) k ≤
      maxPrefixPrimeInvDiscrepancy m := by
  rw [maxPrefixPrimeInvDiscrepancy_def]
  exact Finset.le_sup'
    (f := fun j : ℕ ↦ (j : ℝ) * finStarDiscrepancy (primeInvBlock (Nat.nthPrimeOne m)) j) hk

/-- Nonnegativity of `maxPrefixPrimeInvDiscrepancy`. -/
theorem maxPrefixPrimeInvDiscrepancy_nonneg (m : ℕ) :
    0 ≤ maxPrefixPrimeInvDiscrepancy m := by
  have h1 : 1 ∈ Finset.Icc 1 (Nat.nthPrimeOne m - 1) :=
    Finset.mem_Icc.mpr ⟨le_rfl, by have h := Nat.two_le_nthPrimeOne m; omega⟩
  exact (mul_nonneg (Nat.cast_nonneg 1) (finStarDiscrepancy_nonneg _ 1)).trans
    (le_maxPrefixPrimeInvDiscrepancy h1)

/-- Explicit upper bound $\max_{1 \le k \le p_m - 1} k D_k^*(E_{p_m}) \le 60 \sqrt{p_m} (\ln p_m)^2$
for every $m \in \mathbb{N}$. -/
theorem maxPrefixPrimeInvDiscrepancy_le_mul_sqrt_mul_log_sq (m : ℕ) :
    maxPrefixPrimeInvDiscrepancy m ≤
      60 * Real.sqrt (Nat.nthPrimeOne m : ℝ) * (Real.log (Nat.nthPrimeOne m : ℝ)) ^ 2 := by
  rw [maxPrefixPrimeInvDiscrepancy_def]
  exact Finset.sup'_le _ _ fun k hk ↦
    mul_finStarDiscrepancy_primeInvBlock_le (Nat.nthPrimeOne_prime m) hk

/-- Intermediate asymptotic bound
$\max_{1 \le k \le p_m - 1} k D_k^*(E_{p_m}) = O\bigl(m^{1/2} (\ln m)^{5/2}\bigr)$ as
$m \to \infty$. -/
theorem isBigO_maxPrefixPrimeInvDiscrepancy :
    Asymptotics.IsBigO Filter.atTop maxPrefixPrimeInvDiscrepancy
      (fun m : ℕ ↦ (m : ℝ) ^ (1 / 2 : ℝ) * (Real.log (m : ℝ)) ^ (5 / 2 : ℝ)) := by
  have hrat : ∀ᶠ m : ℕ in atTop,
      (Nat.nthPrimeOne m : ℝ) / ((m : ℝ) * Real.log (m : ℝ)) < 2 :=
    tendsto_nthPrimeOne_div_mul_log.eventually (Iio_mem_nhds one_lt_two)
  have hlog1 : ∀ᶠ m : ℕ in atTop, 1 ≤ Real.log (m : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  refine Asymptotics.IsBigO.of_bound 1080 ?_
  filter_upwards [eventually_ge_atTop 2, hrat, hlog1] with m hm2 hpm hlm
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm2
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hlm_pos : (0 : ℝ) < Real.log (m : ℝ) := zero_lt_one.trans_le hlm
  have hden_pos : 0 < (m : ℝ) * Real.log (m : ℝ) := mul_pos hm_pos hlm_pos
  have hp_le : (Nat.nthPrimeOne m : ℝ) ≤ 2 * ((m : ℝ) * Real.log (m : ℝ)) :=
    ((div_lt_iff₀ hden_pos).mp hpm).le
  have hlog_le_self : Real.log (m : ℝ) ≤ (m : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos hm_pos]
  have hp_le_cube : (Nat.nthPrimeOne m : ℝ) ≤ (m : ℝ) ^ 3 := by
    calc (Nat.nthPrimeOne m : ℝ)
        ≤ 2 * ((m : ℝ) * Real.log (m : ℝ)) := hp_le
      _ ≤ (m : ℝ) * ((m : ℝ) * (m : ℝ)) := by nlinarith
      _ = (m : ℝ) ^ 3 := by ring
  have hp_pos : (0 : ℝ) < (Nat.nthPrimeOne m : ℝ) :=
    Nat.cast_pos.mpr (Nat.nthPrimeOne_pos m)
  have hlogp_nn : 0 ≤ Real.log (Nat.nthPrimeOne m : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (Nat.nthPrimeOne_prime m).one_le)
  have hlogp_le : Real.log (Nat.nthPrimeOne m : ℝ) ≤ 3 * Real.log (m : ℝ) := by
    calc Real.log (Nat.nthPrimeOne m : ℝ)
        ≤ Real.log ((m : ℝ) ^ 3) := Real.log_le_log hp_pos hp_le_cube
      _ = 3 * Real.log (m : ℝ) := by rw [Real.log_pow]; norm_num
  have hlogp_sq : (Real.log (Nat.nthPrimeOne m : ℝ)) ^ 2 ≤ 9 * (Real.log (m : ℝ)) ^ 2 := by
    nlinarith
  have hsqrt_p : Real.sqrt (Nat.nthPrimeOne m : ℝ) ≤
      2 * (m : ℝ) ^ (1 / 2 : ℝ) * (Real.log (m : ℝ)) ^ (1 / 2 : ℝ) := by
    have hs2 : Real.sqrt 2 ≤ 2 := by
      have h4 : Real.sqrt 2 ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      rwa [Real.sqrt_sq zero_le_two] at h4
    calc Real.sqrt (Nat.nthPrimeOne m : ℝ)
        ≤ Real.sqrt (2 * ((m : ℝ) * Real.log (m : ℝ))) := Real.sqrt_le_sqrt hp_le
      _ = Real.sqrt 2 * (Real.sqrt (m : ℝ) * Real.sqrt (Real.log (m : ℝ))) := by
          rw [Real.sqrt_mul zero_le_two, Real.sqrt_mul hm_pos.le]
      _ ≤ 2 * (Real.sqrt (m : ℝ) * Real.sqrt (Real.log (m : ℝ))) :=
          mul_le_mul_of_nonneg_right hs2 (by positivity)
      _ = 2 * (m : ℝ) ^ (1 / 2 : ℝ) * (Real.log (m : ℝ)) ^ (1 / 2 : ℝ) := by
          rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, mul_assoc]
  have hrpow_log : (Real.log (m : ℝ)) ^ (1 / 2 : ℝ) * (Real.log (m : ℝ)) ^ 2 =
      (Real.log (m : ℝ)) ^ (5 / 2 : ℝ) := by
    rw [← Real.rpow_natCast (Real.log (m : ℝ)) 2, ← Real.rpow_add hlm_pos]
    norm_num
  have hrhs_nn : 0 ≤ (m : ℝ) ^ (1 / 2 : ℝ) * (Real.log (m : ℝ)) ^ (5 / 2 : ℝ) := by positivity
  rw [Real.norm_of_nonneg (maxPrefixPrimeInvDiscrepancy_nonneg m), Real.norm_of_nonneg hrhs_nn]
  calc maxPrefixPrimeInvDiscrepancy m
      ≤ 60 * Real.sqrt (Nat.nthPrimeOne m : ℝ) * (Real.log (Nat.nthPrimeOne m : ℝ)) ^ 2 :=
        maxPrefixPrimeInvDiscrepancy_le_mul_sqrt_mul_log_sq m
    _ ≤ 60 * (2 * (m : ℝ) ^ (1 / 2 : ℝ) * (Real.log (m : ℝ)) ^ (1 / 2 : ℝ)) *
          (9 * (Real.log (m : ℝ)) ^ 2) := by
        have h1 : 60 * Real.sqrt (Nat.nthPrimeOne m : ℝ) ≤
            60 * (2 * (m : ℝ) ^ (1 / 2 : ℝ) * (Real.log (m : ℝ)) ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hsqrt_p (by norm_num)
        exact mul_le_mul h1 hlogp_sq (sq_nonneg _) (by positivity)
    _ = 1080 * ((m : ℝ) ^ (1 / 2 : ℝ) *
          ((Real.log (m : ℝ)) ^ (1 / 2 : ℝ) * (Real.log (m : ℝ)) ^ 2)) := by ring
    _ = 1080 * ((m : ℝ) ^ (1 / 2 : ℝ) * (Real.log (m : ℝ)) ^ (5 / 2 : ℝ)) := by rw [hrpow_log]

/-- Ratio form of the prime-inverse prefix discrepancy estimate:
$\bigl(\max_{1 \le k \le p_m - 1} k D_k^*(E_{p_m})\bigr) / m \to 0$ as $m \to \infty$. -/
theorem tendsto_maxPrefixPrimeInvDiscrepancy_div :
    Filter.Tendsto (fun m : ℕ ↦ maxPrefixPrimeInvDiscrepancy m / (m : ℝ))
      Filter.atTop (nhds 0) := by
  obtain ⟨C, hC_pos, hC⟩ := isBigO_maxPrefixPrimeInvDiscrepancy.exists_pos
  let u : ℕ → ℝ := fun m ↦ Real.sqrt (Real.sqrt (Real.sqrt (m : ℝ)))
  have hu_top : Tendsto u atTop atTop :=
    Real.tendsto_sqrt_atTop.comp
      (Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
  have hup_zero : Tendsto (fun m : ℕ ↦ (192 * C) / u m) atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := 192 * C)).mul (tendsto_inv_atTop_zero.comp hu_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup_zero ?_ ?_
  · exact Eventually.of_forall fun m ↦
      div_nonneg (maxPrefixPrimeInvDiscrepancy_nonneg m) (Nat.cast_nonneg m)
  · filter_upwards [eventually_ge_atTop 2, hC.bound] with m hm2 hmC
    have hm_real : (2 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm2
    have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
    have hlm_pos : (0 : ℝ) < Real.log (m : ℝ) := Real.log_pos (by linarith)
    have hu_ge1 : 1 ≤ u m := by
      dsimp only [u]
      have hs1 : 1 ≤ Real.sqrt (m : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
      have hs2 : 1 ≤ Real.sqrt (Real.sqrt (m : ℝ)) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hs1
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hs2
    have hu_pos : 0 < u m := zero_lt_one.trans_le hu_ge1
    have hu2 : u m ^ 2 = Real.sqrt (Real.sqrt (m : ℝ)) := Real.sq_sqrt (Real.sqrt_nonneg _)
    have hu4 : u m ^ 4 = Real.sqrt (m : ℝ) := by
      calc u m ^ 4 = (u m ^ 2) ^ 2 := by ring
        _ = Real.sqrt (m : ℝ) := by rw [hu2, Real.sq_sqrt (Real.sqrt_nonneg _)]
    have hu8 : u m ^ 8 = (m : ℝ) := by
      calc u m ^ 8 = (u m ^ 4) ^ 2 := by ring
        _ = (m : ℝ) := by rw [hu4, Real.sq_sqrt hm_pos.le]
    have hlog_u : Real.log (m : ℝ) ≤ 8 * u m := by
      rw [← hu8, Real.log_pow]
      have hlu := Real.log_le_sub_one_of_pos hu_pos
      norm_num; linarith
    have hsqrt_log : Real.sqrt (Real.log (m : ℝ)) ≤ 3 * u m := by
      calc Real.sqrt (Real.log (m : ℝ))
          ≤ Real.sqrt (3 ^ 2 * u m ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = 3 * u m := by
            rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num), Real.sqrt_sq hu_pos.le]
    have hrpow_log : (Real.log (m : ℝ)) ^ (5 / 2 : ℝ) =
        (Real.log (m : ℝ)) ^ 2 * Real.sqrt (Real.log (m : ℝ)) := by
      rw [show (5 / 2 : ℝ) = (2 : ℕ) + (1 / 2 : ℝ) by norm_num, Real.rpow_add hlm_pos,
        Real.rpow_natCast, Real.sqrt_eq_rpow]
    have hprod_le : (m : ℝ) ^ (1 / 2 : ℝ) * (Real.log (m : ℝ)) ^ (5 / 2 : ℝ) ≤
        192 * u m ^ 7 := by
      rw [← Real.sqrt_eq_rpow, ← hu4, hrpow_log]
      have hsq_log : (Real.log (m : ℝ)) ^ 2 ≤ 64 * u m ^ 2 := by nlinarith
      calc u m ^ 4 * ((Real.log (m : ℝ)) ^ 2 * Real.sqrt (Real.log (m : ℝ)))
          ≤ u m ^ 4 * ((64 * u m ^ 2) * (3 * u m)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hsq_log hsqrt_log (Real.sqrt_nonneg _) (by positivity)) (by positivity)
        _ = 192 * u m ^ 7 := by ring
    rw [Real.norm_of_nonneg (maxPrefixPrimeInvDiscrepancy_nonneg m),
      Real.norm_of_nonneg (by positivity)] at hmC
    rw [div_le_iff₀ hm_pos]
    calc maxPrefixPrimeInvDiscrepancy m
        ≤ C * ((m : ℝ) ^ (1 / 2 : ℝ) * (Real.log (m : ℝ)) ^ (5 / 2 : ℝ)) := hmC
      _ ≤ C * (192 * u m ^ 7) := mul_le_mul_of_nonneg_left hprod_le hC_pos.le
      _ = ((192 * C) / u m) * (m : ℝ) := by
          rw [← hu8]; field_simp [hu_pos.ne']

/-- Little-$o$ estimate `maxPrefixPrimeInvDiscrepancy = o(m)` as $m \to \infty$. -/
theorem isLittleO_maxPrefixPrimeInvDiscrepancy :
    Asymptotics.IsLittleO Filter.atTop maxPrefixPrimeInvDiscrepancy (fun m : ℕ ↦ (m : ℝ)) := by
  refine (Asymptotics.isLittleO_iff_tendsto' ?_).mpr tendsto_maxPrefixPrimeInvDiscrepancy_div
  filter_upwards [eventually_ge_atTop 1] with m hm hm0
  exact False.elim ((Nat.cast_pos.mpr hm).ne' hm0)

/-- Sublinear maximum prefix discrepancy of the $m$-th prime-inverse block:
$\max_{1 \le k \le p_m - 1} k D_k^*(E_{p_m}) = o(m)$ as $m \to \infty$. -/
theorem isLittleO_sup_mul_finStarDiscrepancy_primeInvBlock :
    Asymptotics.IsLittleO Filter.atTop
      (fun m : ℕ ↦
        (Finset.Icc 1 (Nat.nthPrimeOne m - 1)).sup'
          (Finset.nonempty_Icc.mpr (by have h := Nat.two_le_nthPrimeOne m; omega))
          (fun k ↦ (k : ℝ) * finStarDiscrepancy (primeInvBlock (Nat.nthPrimeOne m)) k))
      (fun m : ℕ ↦ (m : ℝ)) := by
  simpa only [← maxPrefixPrimeInvDiscrepancy_def] using isLittleO_maxPrefixPrimeInvDiscrepancy

/-! ### 2. Linear Prefix Discrepancy Lower Bound for Increasing Uniform Blocks -/

/-- For every prime $p$, the increasingly ordered uniform interior block
$\zeta_p = \{j / p\}_{j=1}^{p-1}$ satisfies
$\max_{1 \le k \le p - 1} k D_k^*(\zeta_p) \ge (p - 1) / 8$. -/
theorem div_eight_le_sup_mul_finStarDiscrepancy_uniformInteriorBlock {p : ℕ} (hp : p.Prime) :
    ((p : ℝ) - 1) / 8 ≤
      (Finset.Icc 1 (p - 1)).sup'
        (Finset.nonempty_Icc.mpr (by have h := hp.two_le; omega))
        (fun k ↦ (k : ℝ) * finStarDiscrepancy (uniformInteriorBlock p) k) := by
  classical
  rcases hp.eq_two_or_odd with rfl | hodd
  · have hmem : 1 ∈ Finset.Icc 1 (2 - 1) := Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩
    have hsup := Finset.le_sup'
      (f := fun k : ℕ ↦ (k : ℝ) * finStarDiscrepancy (uniformInteriorBlock 2) k) hmem
    have hval := finStarDiscrepancy_uniformInteriorBlock (by norm_num : 2 ≤ 2)
    norm_num at hval hsup ⊢
    linarith
  · have hp3 : 3 ≤ p := by have h := hp.two_le; omega
    let k : ℕ := (p - 1) / 2
    have h2k : 2 * k = p - 1 := by omega
    have hk1 : 1 ≤ k := by omega
    have hkp : k ≤ p - 1 := by omega
    have hk_mem : k ∈ Finset.Icc 1 (p - 1) := Finset.mem_Icc.mpr ⟨hk1, hkp⟩
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    have hcnt : finSeqCountIcc (uniformInteriorBlock p) k (3 / 4) = k := by
      rw [finSeqCountIcc_uniformInteriorBlock_eq_card_filter hkp (3 / 4),
        Finset.filter_true_of_mem fun j hj ↦ by
          obtain ⟨hj1, hjk⟩ := Finset.mem_Icc.mp hj
          refine ⟨by positivity, (div_le_iff₀ hp_pos).mpr ?_⟩
          have h2j : 2 * j ≤ p - 1 := by omega
          have h2j_r : (2 : ℝ) * (j : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by exact_mod_cast h2j
          rw [Nat.cast_sub hp.one_le, Nat.cast_one] at h2j_r
          linarith]
      simp [Nat.card_Icc]
    have hpt := abs_finSeqCountIcc_div_sub_le_finStarDiscrepancy
      (L := uniformInteriorBlock p) hk1 (r := 3 / 4) ⟨by norm_num, by norm_num⟩
    rw [hcnt, div_self hk_pos.ne', show |(1 : ℝ) - 3 / 4| = 1 / 4 by norm_num] at hpt
    have hk_cast : (k : ℝ) = ((p : ℝ) - 1) / 2 := by
      have h2k_r : (2 : ℝ) * (k : ℝ) = ((p - 1 : ℕ) : ℝ) := by exact_mod_cast h2k
      rw [Nat.cast_sub hp.one_le, Nat.cast_one] at h2k_r
      linarith
    have hle_k : ((p : ℝ) - 1) / 8 ≤ (k : ℝ) * finStarDiscrepancy (uniformInteriorBlock p) k := by
      calc ((p : ℝ) - 1) / 8 = (k : ℝ) * (1 / 4) := by rw [hk_cast]; ring
        _ ≤ (k : ℝ) * finStarDiscrepancy (uniformInteriorBlock p) k :=
          mul_le_mul_of_nonneg_left hpt hk_pos.le
    exact hle_k.trans
      (Finset.le_sup'
        (f := fun j : ℕ ↦ (j : ℝ) * finStarDiscrepancy (uniformInteriorBlock p) j) hk_mem)

/-- Divergence of the normalized maximum prefix discrepancy for the increasing uniform blocks
$\zeta_{p_m}$:
$\frac{1}{m} \max_{1 \le k \le p_m - 1} k D_k^*(\zeta_{p_m}) \to \infty$ as $m \to \infty$. -/
theorem tendsto_inv_mul_sup_finStarDiscrepancy_uniformInteriorBlock_atTop :
    Filter.Tendsto
      (fun m : ℕ ↦
        (1 / (m : ℝ)) *
          (Finset.Icc 1 (Nat.nthPrimeOne m - 1)).sup'
            (Finset.nonempty_Icc.mpr (by have h := Nat.two_le_nthPrimeOne m; omega))
            (fun k ↦ (k : ℝ) * finStarDiscrepancy (uniformInteriorBlock (Nat.nthPrimeOne m)) k))
      Filter.atTop Filter.atTop := by
  have hrat : ∀ᶠ m : ℕ in atTop,
      (1 / 2 : ℝ) < (Nat.nthPrimeOne m : ℝ) / ((m : ℝ) * Real.log (m : ℝ)) :=
    tendsto_nthPrimeOne_div_mul_log.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  have hlog_top : Tendsto (fun m : ℕ ↦ (1 / 16 : ℝ) * Real.log (m : ℝ) - 1 / 8) atTop atTop :=
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (by norm_num : (0 : ℝ) < 1 / 16)).atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono' atTop ?_ hlog_top
  filter_upwards [eventually_ge_atTop 2, hrat] with m hm2 hpm
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm2
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hlm_pos : (0 : ℝ) < Real.log (m : ℝ) := Real.log_pos (by linarith)
  have hp_gt : (1 / 2 : ℝ) * ((m : ℝ) * Real.log (m : ℝ)) ≤ (Nat.nthPrimeOne m : ℝ) :=
    ((lt_div_iff₀ (mul_pos hm_pos hlm_pos)).mp hpm).le
  have hsup := div_eight_le_sup_mul_finStarDiscrepancy_uniformInteriorBlock
    (Nat.nthPrimeOne_prime m)
  have hmul := mul_le_mul_of_nonneg_left hsup (one_div_nonneg.mpr hm_pos.le)
  refine le_trans ?_ hmul
  have hgoal : (1 / 16 : ℝ) * Real.log (m : ℝ) - 1 / 8 =
      ((1 / 2 : ℝ) * ((m : ℝ) * Real.log (m : ℝ)) - (m : ℝ)) / (8 * (m : ℝ)) := by
    field_simp [hm_pos.ne']; ring
  have hrhs : (1 / (m : ℝ)) * (((Nat.nthPrimeOne m : ℝ) - 1) / 8) =
      ((Nat.nthPrimeOne m : ℝ) - 1) / (8 * (m : ℝ)) := by ring
  rw [hgoal, hrhs]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-! ### 3. The Prime-Inverse Sequence $\eta$ and Finite-Prefix Block Decomposition -/

/-- The $1$-indexed prime-inverse sequence
$\eta = \{1/2, 1/3, 2/3, 1/5, 3/5, 2/5, 4/5, \dots\}$ obtained by concatenating the prime-inverse
blocks $E_{p_1}, E_{p_2}, \dots$, where $p_m$ is the $m$-th prime and
$E_p = \{\overline{j} / p\}_{j=1}^{p-1}$ lists normalized modular inverses modulo $p$ (with
$\eta_0 = 0$). -/
noncomputable def primeInvSeq (n : ℕ) : ℝ :=
  if n = 0 then 0
  else
    let b := primeBlockIndex (n - 1)
    let p := Nat.nthPrimeOne (b + 1)
    (modInvNatRep p (n - primePredSum b) : ℝ) / (p : ℝ)

/-- Definitional unfolding of `primeInvSeq`. -/
theorem primeInvSeq_def (n : ℕ) :
    primeInvSeq n =
      if n = 0 then 0
      else
        let b := primeBlockIndex (n - 1)
        let p := Nat.nthPrimeOne (b + 1)
        (modInvNatRep p (n - primePredSum b) : ℝ) / (p : ℝ) := by rfl

@[simp, grind =]
theorem primeInvSeq_zero : primeInvSeq 0 = 0 := by
  simp [primeInvSeq_def]

private lemma primeInvSeq_of_primeBlockIndex_eq {n b : ℕ} (hn : 1 ≤ n)
    (hb : primeBlockIndex (n - 1) = b) :
    primeInvSeq n =
      (modInvNatRep (Nat.nthPrimeOne (b + 1)) (n - primePredSum b) : ℝ) /
        (Nat.nthPrimeOne (b + 1) : ℝ) := by
  have hn0 : n ≠ 0 := by omega
  simp [primeInvSeq_def, hn0, hb]

private lemma modInvNatRep_eq_of_mul_mod_eq_one {p j v : ℕ} (hp : p.Prime) (hv : v < p)
    (hmul : (j * v) % p = 1) : modInvNatRep p j = v := by
  have : Fact p.Prime := ⟨hp⟩
  have hinv : (j : ZMod p)⁻¹ = (v : ZMod p) := by
    refine inv_eq_of_mul_eq_one_right ?_
    have h1 : (((j * v : ℕ) : ZMod p)) = ((1 : ℕ) : ZMod p) := by
      rw [← ZMod.natCast_mod, hmul]
    simpa [Nat.cast_mul] using h1
  rw [modInvNatRep_def, hinv, ZMod.val_natCast_of_lt hv]

/-- Evaluation $\eta_1 = 1 / 2$. -/
theorem primeInvSeq_one : primeInvSeq 1 = 1 / 2 := by
  rw [primeInvSeq_of_primeBlockIndex_eq le_rfl primeBlockIndex_zero, zero_add, primePredSum_zero,
    Nat.sub_zero, Nat.nthPrimeOne_one,
    modInvNatRep_eq_of_mul_mod_eq_one Nat.prime_two (v := 1) (by omega) (by norm_num)]
  norm_num

/-- Evaluation $\eta_2 = 1 / 3$. -/
theorem primeInvSeq_two : primeInvSeq 2 = 1 / 3 := by
  have hb : primeBlockIndex 1 = 1 :=
    primeBlockIndex_eq_iff.mpr ⟨by simp [primePredSum_one], by simp [primePredSum_two]⟩
  rw [primeInvSeq_of_primeBlockIndex_eq (by omega) hb, primePredSum_one, Nat.nthPrimeOne_two,
    modInvNatRep_eq_of_mul_mod_eq_one Nat.prime_three (v := 1) (by omega) (by norm_num)]
  norm_num

/-- Evaluation $\eta_3 = 2 / 3$. -/
theorem primeInvSeq_three : primeInvSeq 3 = 2 / 3 := by
  have hb : primeBlockIndex 2 = 1 :=
    primeBlockIndex_eq_iff.mpr ⟨by simp [primePredSum_one], by simp [primePredSum_two]⟩
  rw [primeInvSeq_of_primeBlockIndex_eq (by omega) hb, primePredSum_one, Nat.nthPrimeOne_two,
    modInvNatRep_eq_of_mul_mod_eq_one Nat.prime_three (v := 2) (by omega) (by norm_num)]
  norm_num

/-- Evaluation $\eta_4 = 1 / 5$. -/
theorem primeInvSeq_four : primeInvSeq 4 = 1 / 5 := by
  have hb : primeBlockIndex 3 = 2 :=
    primeBlockIndex_eq_iff.mpr ⟨by simp [primePredSum_two], by simp [primePredSum_three]⟩
  rw [primeInvSeq_of_primeBlockIndex_eq (by omega) hb, primePredSum_two, Nat.nthPrimeOne_three,
    modInvNatRep_eq_of_mul_mod_eq_one Nat.prime_five (v := 1) (by omega) (by norm_num)]
  norm_num

/-- Evaluation $\eta_5 = 3 / 5$. -/
theorem primeInvSeq_five : primeInvSeq 5 = 3 / 5 := by
  have hb : primeBlockIndex 4 = 2 :=
    primeBlockIndex_eq_iff.mpr ⟨by simp [primePredSum_two], by simp [primePredSum_three]⟩
  rw [primeInvSeq_of_primeBlockIndex_eq (by omega) hb, primePredSum_two, Nat.nthPrimeOne_three,
    modInvNatRep_eq_of_mul_mod_eq_one Nat.prime_five (v := 3) (by omega) (by norm_num)]
  norm_num

/-- Evaluation $\eta_6 = 2 / 5$. -/
theorem primeInvSeq_six : primeInvSeq 6 = 2 / 5 := by
  have hb : primeBlockIndex 5 = 2 :=
    primeBlockIndex_eq_iff.mpr ⟨by simp [primePredSum_two], by simp [primePredSum_three]⟩
  rw [primeInvSeq_of_primeBlockIndex_eq (by omega) hb, primePredSum_two, Nat.nthPrimeOne_three,
    modInvNatRep_eq_of_mul_mod_eq_one Nat.prime_five (v := 2) (by omega) (by norm_num)]
  norm_num

/-- Evaluation $\eta_7 = 4 / 5$. -/
theorem primeInvSeq_seven : primeInvSeq 7 = 4 / 5 := by
  have hb : primeBlockIndex 6 = 2 :=
    primeBlockIndex_eq_iff.mpr ⟨by simp [primePredSum_two], by simp [primePredSum_three]⟩
  rw [primeInvSeq_of_primeBlockIndex_eq (by omega) hb, primePredSum_two, Nat.nthPrimeOne_three,
    modInvNatRep_eq_of_mul_mod_eq_one Nat.prime_five (v := 4) (by omega) (by norm_num)]
  norm_num

/-- Uniform upper bound away from $1$ on the $N$-element prefix of $\eta$: for every
$1 \le n \le N$, $\eta_n \le 1 - 1 / p_{m(N) + 1}$. -/
theorem primeInvSeq_le_one_sub_inv {N n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    primeInvSeq n ≤ 1 - 1 / (Nat.nthPrimeOne (primeBlockIndex N + 1) : ℝ) := by
  rw [primeInvSeq_of_primeBlockIndex_eq hn1 rfl]
  obtain ⟨hlo, hhi⟩ := primeBlockIndex_spec (n - 1)
  rw [primePredSum_succ] at hhi
  set b := primeBlockIndex (n - 1)
  set p := Nat.nthPrimeOne (b + 1)
  have hj_mem : n - primePredSum b ∈ Finset.Icc 1 (p - 1) :=
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hp_prime : p.Prime := Nat.nthPrimeOne_prime (b + 1)
  have hinv_mem := Finset.mem_Icc.mp (modInvNatRep_mem_Icc hp_prime hj_mem)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
  have hdiv_le : (modInvNatRep p (n - primePredSum b) : ℝ) / (p : ℝ) ≤ 1 - 1 / (p : ℝ) := by
    have hnum_le : (modInvNatRep p (n - primePredSum b) : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by
      exact_mod_cast hinv_mem.2
    rw [Nat.cast_sub hp_prime.one_le, Nat.cast_one] at hnum_le
    calc (modInvNatRep p (n - primePredSum b) : ℝ) / (p : ℝ)
        ≤ ((p : ℝ) - 1) / (p : ℝ) := div_le_div_of_nonneg_right hnum_le hp_pos.le
      _ = 1 - 1 / (p : ℝ) := by field_simp [hp_pos.ne']
  have hb_le : b + 1 ≤ primeBlockIndex N + 1 :=
    Nat.add_le_add_right (monotone_primeBlockIndex (by omega : n - 1 ≤ N)) 1
  have hp_le : (p : ℝ) ≤ (Nat.nthPrimeOne (primeBlockIndex N + 1) : ℝ) :=
    Nat.cast_le.mpr (Nat.nthPrimeOne_le_nthPrimeOne hb_le)
  have hinv_le : 1 / (Nat.nthPrimeOne (primeBlockIndex N + 1) : ℝ) ≤ 1 / (p : ℝ) :=
    one_div_le_one_div_of_le hp_pos hp_le
  linarith

/-- Every positive-index term $\eta_n$ ($n \ge 1$) of `primeInvSeq` belongs to $[0, 1]$. -/
theorem primeInvSeq_mem_Icc {n : ℕ} (hn : 1 ≤ n) : primeInvSeq n ∈ Set.Icc 0 1 := by
  refine ⟨?_, ?_⟩
  · rw [primeInvSeq_of_primeBlockIndex_eq hn rfl]
    positivity
  · have hle := primeInvSeq_le_one_sub_inv hn le_rfl
    have hpos : 0 ≤ 1 / (Nat.nthPrimeOne (primeBlockIndex n + 1) : ℝ) := by positivity
    linarith

private lemma map_range_add_primePredSum_primeInvSeq {m r : ℕ}
    (hr : r ≤ Nat.nthPrimeOne (m + 1) - 1) :
    (List.range r).map (fun k ↦ primeInvSeq (primePredSum m + k + 1)) =
      (primeInvBlock (Nat.nthPrimeOne (m + 1))).take r := by
  rw [primeInvBlock_def, ← List.map_take, List.take_range, Nat.min_eq_left hr]
  refine List.map_congr_left fun k hk ↦ ?_
  rw [List.mem_range] at hk
  have hb : primeBlockIndex (primePredSum m + k) = m := by
    rw [primeBlockIndex_eq_iff, primePredSum_succ]
    omega
  rw [primeInvSeq_of_primeBlockIndex_eq (by omega) hb,
    show primePredSum m + k + 1 - primePredSum m = k + 1 by omega]

private lemma map_range_primePredSum_primeInvSeq (m : ℕ) :
    (List.range (primePredSum m)).map (fun i ↦ primeInvSeq (i + 1)) =
      ((List.range m).map fun j ↦ primeInvBlock (Nat.nthPrimeOne (j + 1))).flatten := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [primePredSum_succ, List.range_add, List.map_append, ih, List.range_succ, List.map_append,
      List.map_singleton, List.flatten_append, List.flatten_singleton]
    congr 1
    calc ((List.range (Nat.nthPrimeOne (m + 1) - 1)).map (fun k ↦ primePredSum m + k)).map
          (fun i ↦ primeInvSeq (i + 1))
        = (List.range (Nat.nthPrimeOne (m + 1) - 1)).map
            (fun k ↦ primeInvSeq (primePredSum m + k + 1)) := by
          simp [List.map_map, Function.comp_def, add_assoc]
      _ = (primeInvBlock (Nat.nthPrimeOne (m + 1))).take (Nat.nthPrimeOne (m + 1) - 1) :=
          map_range_add_primePredSum_primeInvSeq le_rfl
      _ = primeInvBlock (Nat.nthPrimeOne (m + 1)) := by
          rw [← length_primeInvBlock (Nat.nthPrimeOne (m + 1)), List.take_length]

/-- Exact block-concatenation decomposition of the $N$-element prefix $\{\eta_1, \dots, \eta_N\}$
into the $m(N)$ complete blocks $E_{p_1}, \dots, E_{p_{m(N)}}$ followed by the first
$N - P(m(N))$ elements of $E_{p_{m(N)+1}}$. -/
theorem map_range_primeInvSeq_eq_append (N : ℕ) :
    (List.range N).map (fun i ↦ primeInvSeq (i + 1)) =
      ((List.range (primeBlockIndex N)).map
          (fun j ↦ primeInvBlock (Nat.nthPrimeOne (j + 1)))).flatten ++
        (primeInvBlock (Nat.nthPrimeOne (primeBlockIndex N + 1))).take
          (N - primePredSum (primeBlockIndex N)) := by
  obtain ⟨hlo, hhi⟩ := primeBlockIndex_spec N
  rw [primePredSum_succ] at hhi
  have hsplit : N = primePredSum (primeBlockIndex N) + (N - primePredSum (primeBlockIndex N)) := by
    omega
  conv_lhs => rw [hsplit]
  rw [List.range_add, List.map_append, map_range_primePredSum_primeInvSeq]
  congr 1
  calc ((List.range (N - primePredSum (primeBlockIndex N))).map
        (fun k ↦ primePredSum (primeBlockIndex N) + k)).map (fun i ↦ primeInvSeq (i + 1))
      = (List.range (N - primePredSum (primeBlockIndex N))).map
          (fun k ↦ primeInvSeq (primePredSum (primeBlockIndex N) + k + 1)) := by
        simp [List.map_map, Function.comp_def, add_assoc]
    _ = (primeInvBlock (Nat.nthPrimeOne (primeBlockIndex N + 1))).take
          (N - primePredSum (primeBlockIndex N)) :=
        map_range_add_primePredSum_primeInvSeq (by omega)

/-! ### 4. Sharp Star Discrepancy Rate of $\eta$ -/

private lemma length_flatten_primeInvBlock (m : ℕ) :
    (((List.range m).map fun j ↦ primeInvBlock (Nat.nthPrimeOne (j + 1))).flatten).length =
      primePredSum m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
      List.flatten_singleton, List.length_append, ih, length_primeInvBlock, primePredSum_succ]

/-- Pointwise concatenation bound on the unnormalized star discrepancy of $\eta$: for every
$N \in \mathbb{N}$,
$N D_N^*(\eta) \le m(N) + \max_{1 \le k \le p_{m(N)+1} - 1} k D_k^*(E_{p_{m(N)+1}})$. -/
theorem mul_starDiscrepancyIcc_primeInvSeq_le (N : ℕ) :
    (N : ℝ) * starDiscrepancyIcc primeInvSeq N ≤
      (primeBlockIndex N : ℝ) + maxPrefixPrimeInvDiscrepancy (primeBlockIndex N + 1) := by
  obtain ⟨hlo, hhi⟩ := primeBlockIndex_spec N
  rw [primePredSum_succ] at hhi
  rw [starDiscrepancyIcc_eq_finStarDiscrepancy, map_range_primeInvSeq_eq_append]
  set m := primeBlockIndex N
  set r := N - primePredSum m
  have hr_le : r ≤ Nat.nthPrimeOne (m + 1) - 1 := by omega
  let full := ((List.range m).map fun j ↦ primeInvBlock (Nat.nthPrimeOne (j + 1))).flatten
  let rem := (primeInvBlock (Nat.nthPrimeOne (m + 1))).take r
  have hfull_len : full.length = primePredSum m := length_flatten_primeInvBlock m
  have hrem_len : rem.length = r := by
    dsimp only [rem]
    rw [List.length_take, length_primeInvBlock, Nat.min_eq_left hr_le]
  have htot_len : (full ++ rem).length = N := by
    rw [List.length_append, hfull_len, hrem_len]; omega
  change (N : ℝ) * finStarDiscrepancy (full ++ rem) N ≤
    (m : ℝ) + maxPrefixPrimeInvDiscrepancy (m + 1)
  rw [← htot_len]
  have happ := mul_finStarDiscrepancy_append_le full rem
  have hfull_bound : (full.length : ℝ) * finStarDiscrepancy full full.length ≤ (m : ℝ) := by
    refine (mul_finStarDiscrepancy_flatten_le _).trans ?_
    have hsum : ∀ b : ℕ,
        (((List.range b).map fun j ↦ primeInvBlock (Nat.nthPrimeOne (j + 1))).map
          fun ξ ↦ (ξ.length : ℝ) * finStarDiscrepancy ξ ξ.length).sum ≤ (b : ℝ) := by
      intro b
      induction b with
      | zero => simp
      | succ j ih =>
        rw [List.range_succ, List.map_append, List.map_append, List.sum_append, Nat.cast_succ]
        simp only [List.map_singleton, List.sum_singleton, length_primeInvBlock]
        linarith [mul_finStarDiscrepancy_primeInvBlock_le_one (Nat.nthPrimeOne_prime (j + 1))]
    exact hsum m
  have hrem_bound : (rem.length : ℝ) * finStarDiscrepancy rem rem.length ≤
      maxPrefixPrimeInvDiscrepancy (m + 1) := by
    rw [hrem_len]
    dsimp only [rem]
    rw [finStarDiscrepancy_take]
    rcases eq_or_ne r 0 with hr0 | hr0
    · rw [hr0]; simpa using maxPrefixPrimeInvDiscrepancy_nonneg (m + 1)
    · exact le_maxPrefixPrimeInvDiscrepancy (Finset.mem_Icc.mpr ⟨by omega, hr_le⟩)
  linarith

private lemma tendsto_sqrt_mul_log_mul_upper_bound :
    Tendsto
      (fun N : ℕ ↦
        Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) *
          (((primeBlockIndex N : ℝ) + maxPrefixPrimeInvDiscrepancy (primeBlockIndex N + 1)) /
            (N : ℝ)))
      atTop (nhds 2) := by
  have hsucc_ratio : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) / (m : ℝ)) atTop (nhds 1) := by
    have hinv : Tendsto (fun m : ℕ ↦ 1 + (m : ℝ)⁻¹) atTop (nhds 1) := by
      simpa [Function.comp_def] using
        (tendsto_const_nhds (x := (1 : ℝ))).add
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    refine hinv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; field_simp [hm_ne]
  have hrem_m :
      Tendsto (fun m : ℕ ↦ maxPrefixPrimeInvDiscrepancy (m + 1) / (m : ℝ)) atTop (nhds 0) := by
    have h1 : Tendsto (fun m : ℕ ↦ maxPrefixPrimeInvDiscrepancy (m + 1) / ((m + 1 : ℕ) : ℝ))
        atTop (nhds 0) :=
      tendsto_maxPrefixPrimeInvDiscrepancy_div.comp (tendsto_add_atTop_nat 1)
    have hprod := h1.mul hsucc_ratio
    rw [zero_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hm1_ne]
  have hrem_N :
      Tendsto
        (fun N : ℕ ↦ maxPrefixPrimeInvDiscrepancy (primeBlockIndex N + 1) / (primeBlockIndex N : ℝ))
        atTop (nhds 0) :=
    hrem_m.comp tendsto_primeBlockIndex_atTop
  have hprod :
      Tendsto
        (fun N : ℕ ↦
          ((primeBlockIndex N : ℝ) / Real.sqrt ((N : ℝ) / Real.log (N : ℝ))) *
            (1 + maxPrefixPrimeInvDiscrepancy (primeBlockIndex N + 1) / (primeBlockIndex N : ℝ)))
        atTop (nhds 2) := by
    simpa using tendsto_primeBlockIndex_div_sqrt_div_log.mul
      ((tendsto_const_nhds (x := (1 : ℝ))).add hrem_N)
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hN_real : (2 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlogN_pos : (0 : ℝ) < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hm_ne : (primeBlockIndex N : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by have h := one_le_primeBlockIndex (by omega : 1 ≤ N); omega)
  have hsN_ne : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
  have hsL_ne : Real.sqrt (Real.log (N : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hlogN_pos).ne'
  rw [Real.sqrt_mul hN_pos.le, Real.sqrt_div hN_pos.le]
  field_simp [hm_ne, hsN_ne, hsL_ne, hN_pos.ne']
  rw [Real.sq_sqrt hN_pos.le]
  ring

private lemma sqrt_mul_log_mul_starDiscrepancyIcc_primeInvSeq_le_upper {N : ℕ} (hN : 1 ≤ N) :
    Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) * starDiscrepancyIcc primeInvSeq N ≤
      Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) *
        (((primeBlockIndex N : ℝ) + maxPrefixPrimeInvDiscrepancy (primeBlockIndex N + 1)) /
          (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hdiv : starDiscrepancyIcc primeInvSeq N ≤
      ((primeBlockIndex N : ℝ) + maxPrefixPrimeInvDiscrepancy (primeBlockIndex N + 1)) / (N : ℝ) :=
    (le_div_iff₀' hN_pos).mpr (mul_starDiscrepancyIcc_primeInvSeq_le N)
  exact mul_le_mul_of_nonneg_left hdiv (Real.sqrt_nonneg _)

/-- Explicit constant upper bound on the star discrepancy of $\eta$: there exist $C > 0$ and
$N_0 \ge 1$ such that $D_N^*(\eta) \le C / \sqrt{N \ln N}$ for all $N \ge N_0$. -/
theorem exists_starDiscrepancyIcc_primeInvSeq_le :
    ∃ C > 0, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N ≥ N₀,
      starDiscrepancyIcc primeInvSeq N ≤
        C * (1 / Real.sqrt ((N : ℝ) * Real.log (N : ℝ))) := by
  have hlt3 : ∀ᶠ N : ℕ in atTop,
      Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) *
        (((primeBlockIndex N : ℝ) + maxPrefixPrimeInvDiscrepancy (primeBlockIndex N + 1)) /
          (N : ℝ)) < 3 :=
    tendsto_sqrt_mul_log_mul_upper_bound.eventually (Iio_mem_nhds (by norm_num : (2 : ℝ) < 3))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((eventually_ge_atTop 2).and hlt3)
  refine ⟨3, by norm_num, N₀, by have h := (hN₀ N₀ le_rfl).1; omega, fun N hN ↦ ?_⟩
  obtain ⟨hN2, hU3⟩ := hN₀ N hN
  have hN_real : (2 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN2
  have hsqrt_pos : 0 < Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) :=
    Real.sqrt_pos.mpr (mul_pos (by linarith) (Real.log_pos (by linarith)))
  have hprod_le : Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) * starDiscrepancyIcc primeInvSeq N ≤ 3 :=
    (sqrt_mul_log_mul_starDiscrepancyIcc_primeInvSeq_le_upper (by omega)).trans hU3.le
  rw [mul_one_div, le_div_iff₀' hsqrt_pos]
  exact hprod_le

/-- Asymptotic upper bound $D_N^*(\eta) = O\bigl(1 / \sqrt{N \ln N}\bigr)$ as $N \to \infty$. -/
theorem starDiscrepancyIcc_primeInvSeq_isBigO :
    Asymptotics.IsBigO Filter.atTop (starDiscrepancyIcc primeInvSeq)
      (fun N : ℕ ↦ 1 / Real.sqrt ((N : ℝ) * Real.log (N : ℝ))) := by
  obtain ⟨C, _, N₀, _, hC⟩ := exists_starDiscrepancyIcc_primeInvSeq_le
  refine Asymptotics.IsBigO.of_bound C (eventually_atTop.mpr ⟨N₀, fun N hN ↦ ?_⟩)
  rw [Real.norm_of_nonneg (starDiscrepancyIcc_nonneg _ _),
    Real.norm_of_nonneg (one_div_nonneg.mpr (Real.sqrt_nonneg _))]
  exact hC N hN

/-- The prime-inverse sequence $\eta$ is equidistributed in $[0, 1]$. -/
theorem isEquidistributedUnitInterval_primeInvSeq :
    IsEquidistributedUnitInterval primeInvSeq := by
  rw [isEquidistributedUnitInterval_iff_tendsto_starDiscrepancyIcc]
  obtain ⟨C, _, N₀, _, hC⟩ := exists_starDiscrepancyIcc_primeInvSeq_le
  have hmul_top : Tendsto (fun N : ℕ ↦ (N : ℝ) * Real.log (N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_atTop₀
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have htend0 :
      Tendsto (fun N : ℕ ↦ C * (1 / Real.sqrt ((N : ℝ) * Real.log (N : ℝ)))) atTop (nhds 0) := by
    have hinv : Tendsto (fun N : ℕ ↦ (Real.sqrt ((N : ℝ) * Real.log (N : ℝ)))⁻¹)
        atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hmul_top)
    simpa [one_div] using hinv.const_mul C
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend0
    (Eventually.of_forall (starDiscrepancyIcc_nonneg primeInvSeq))
    (eventually_atTop.mpr ⟨N₀, hC⟩)

/-- Lower boundedness of $\sqrt{N \ln N} \, D_N^*(\eta)$ under `Filter.atTop`. -/
theorem isBoundedUnder_ge_sqrt_mul_log_mul_starDiscrepancyIcc_primeInvSeq :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
      (fun N : ℕ ↦ Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) * starDiscrepancyIcc primeInvSeq N) :=
  ⟨0, eventually_map.mpr (Eventually.of_forall fun N ↦
    mul_nonneg (Real.sqrt_nonneg _) (starDiscrepancyIcc_nonneg primeInvSeq N))⟩

/-- Upper boundedness of $\sqrt{N \ln N} \, D_N^*(\eta)$ under `Filter.atTop`. -/
theorem isBoundedUnder_le_sqrt_mul_log_mul_starDiscrepancyIcc_primeInvSeq :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun N : ℕ ↦ Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) * starDiscrepancyIcc primeInvSeq N) := by
  have hlt3 : ∀ᶠ N : ℕ in atTop,
      Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) *
        (((primeBlockIndex N : ℝ) + maxPrefixPrimeInvDiscrepancy (primeBlockIndex N + 1)) /
          (N : ℝ)) < 3 :=
    tendsto_sqrt_mul_log_mul_upper_bound.eventually (Iio_mem_nhds (by norm_num : (2 : ℝ) < 3))
  refine ⟨3, eventually_map.mpr ?_⟩
  filter_upwards [eventually_ge_atTop 1, hlt3] with N hN1 hU3
  exact (sqrt_mul_log_mul_starDiscrepancyIcc_primeInvSeq_le_upper hN1).trans hU3.le

/-- Coboundedness of $\sqrt{N \ln N} \, D_N^*(\eta)$ with respect to `≥` under `Filter.atTop`,
ensuring `Filter.liminf` does not degenerate to a default value on `ℝ`. -/
theorem isCoboundedUnder_ge_sqrt_mul_log_mul_starDiscrepancyIcc_primeInvSeq :
    Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop
      (fun N : ℕ ↦ Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) * starDiscrepancyIcc primeInvSeq N) :=
  isBoundedUnder_le_sqrt_mul_log_mul_starDiscrepancyIcc_primeInvSeq.isCobounded_ge

/-- Sharp asymptotic upper constant:
$\limsup_{N \to \infty} \sqrt{N \ln N} \, D_N^*(\eta) \le 2$. -/
theorem limsup_sqrt_mul_log_mul_starDiscrepancyIcc_primeInvSeq_le_two :
    Filter.limsup
      (fun N : ℕ ↦ Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) * starDiscrepancyIcc primeInvSeq N)
      Filter.atTop ≤ 2 := by
  rw [← tendsto_sqrt_mul_log_mul_upper_bound.limsup_eq]
  exact Filter.limsup_le_limsup
    ((eventually_ge_atTop 1).mono fun N hN ↦
      sqrt_mul_log_mul_starDiscrepancyIcc_primeInvSeq_le_upper hN)
    isBoundedUnder_ge_sqrt_mul_log_mul_starDiscrepancyIcc_primeInvSeq.isCobounded_le
    tendsto_sqrt_mul_log_mul_upper_bound.isBoundedUnder_le

/-- Pointwise star discrepancy lower bound $1 / p_{m(N) + 1} \le D_N^*(\eta)$ for every $N \ge 1$.
-/
theorem inv_nthPrimeOne_primeBlockIndex_succ_le_starDiscrepancyIcc_primeInvSeq {N : ℕ}
    (hN : 1 ≤ N) :
    1 / (Nat.nthPrimeOne (primeBlockIndex N + 1) : ℝ) ≤ starDiscrepancyIcc primeInvSeq N := by
  classical
  let p := Nat.nthPrimeOne (primeBlockIndex N + 1)
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr (Nat.two_le_nthPrimeOne (primeBlockIndex N + 1))
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let r : ℝ := 1 - 1 / (p : ℝ)
  have hr : r ∈ Set.Ioc 0 1 := by
    have hinv_le : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le zero_lt_two hp2
    have hinv_pos : 0 < 1 / (p : ℝ) := one_div_pos.mpr hp_pos
    exact ⟨by dsimp [r]; linarith, by dsimp [r]; linarith⟩
  have hcnt : seqCountIcc primeInvSeq N r = N := by
    rw [seqCountIcc_def, seqCount_eq_card_filter,
      Finset.filter_true_of_mem fun n hn ↦ by
        obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
        exact ⟨(primeInvSeq_mem_Icc hn1).1, primeInvSeq_le_one_sub_inv hn1 hnN⟩]
    simp [Nat.card_Icc]
  have hpt := abs_seqCountIcc_div_sub_le_starDiscrepancyIcc (ξ := primeInvSeq) hN hr
  rw [hcnt, div_self hN_pos.ne'] at hpt
  have habs : |1 - r| = 1 / (p : ℝ) := by
    dsimp [r]
    rw [sub_sub_cancel, abs_of_pos (one_div_pos.mpr hp_pos)]
  rwa [habs] at hpt

/-- Sharp asymptotic lower constant:
$1 \le \liminf_{N \to \infty} \sqrt{N \ln N} \, D_N^*(\eta)$. -/
theorem one_le_liminf_sqrt_mul_log_mul_starDiscrepancyIcc_primeInvSeq :
    1 ≤ Filter.liminf
      (fun N : ℕ ↦ Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) * starDiscrepancyIcc primeInvSeq N)
      Filter.atTop := by
  rw [← tendsto_sqrt_mul_log_div_nthPrimeOne_primeBlockIndex_succ.liminf_eq]
  refine Filter.liminf_le_liminf ?_
    tendsto_sqrt_mul_log_div_nthPrimeOne_primeBlockIndex_succ.isBoundedUnder_ge
    isCoboundedUnder_ge_sqrt_mul_log_mul_starDiscrepancyIcc_primeInvSeq
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left
    (inv_nthPrimeOne_primeBlockIndex_succ_le_starDiscrepancyIcc_primeInvSeq hN)
    (Real.sqrt_nonneg _)

/-- Strict lower bound $\frac{1}{2} < \liminf_{N \to \infty} \sqrt{N \ln N} \, D_N^*(\eta)$
establishing sharpness of the $1 / \sqrt{N \ln N}$ convergence rate. -/
theorem one_half_lt_liminf_sqrt_mul_log_mul_starDiscrepancyIcc_primeInvSeq :
    (1 / 2 : ℝ) < Filter.liminf
      (fun N : ℕ ↦ Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) * starDiscrepancyIcc primeInvSeq N)
      Filter.atTop :=
  lt_of_lt_of_le (by norm_num) one_le_liminf_sqrt_mul_log_mul_starDiscrepancyIcc_primeInvSeq

/-- Sharp star discrepancy rate for the prime-inverse sequence $\eta$:
$D_N^*(\eta) = O\bigl(1 / \sqrt{N \ln N}\bigr)$ and
$\liminf_{N \to \infty} \sqrt{N \ln N} \, D_N^*(\eta) > 1 / 2$. -/
theorem primeInvSeq_starDiscrepancy_sharp :
    Asymptotics.IsBigO Filter.atTop (starDiscrepancyIcc primeInvSeq)
        (fun N : ℕ ↦ 1 / Real.sqrt ((N : ℝ) * Real.log (N : ℝ))) ∧
      (1 / 2 : ℝ) < Filter.liminf
        (fun N : ℕ ↦ Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) * starDiscrepancyIcc primeInvSeq N)
        Filter.atTop :=
  ⟨starDiscrepancyIcc_primeInvSeq_isBigO,
    one_half_lt_liminf_sqrt_mul_log_mul_starDiscrepancyIcc_primeInvSeq⟩

end Papers.arxiv_2107_13086

end
