module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Axenovich, Christian Winter, "Poset
   Ramsey numbers: large Boolean lattice versus a fixed poset", arXiv:2110.07648,
   https://arxiv.org/abs/2110.07648. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_07648.Duality
public import Papers.arxiv_2110_07648.RandomShrubColoring

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Off-Diagonal Boolean-Lattice Poset Ramsey Bounds and the Forbidden-Fan Dichotomy

This module formalizes Section 1 and Section 5 of Maria Axenovich and Christian Winter,
*Poset Ramsey numbers: large Boolean lattice versus a fixed poset* (`arXiv:2110.07648`),
combining the duality theorem for $X$-good Boolean cubes and $\mathcal{Y}$-shrubs with the
probabilistic $\mathcal{Y}$-framework coloring and the prefix-chain shift lemma:

1. **Asymptotic bounds for $R(\Lambda, Q_n)$**:
   `Papers.arxiv_2110_07648.posetRamsey₂_fanPoset_two_upper`,
   `Papers.arxiv_2110_07648.posetRamsey₂_fanPoset_two_lower`, and
   `Papers.arxiv_2110_07648.posetRamsey₂_fanPoset_two_bounds`, showing that for every
   $\varepsilon > 0$ and all sufficiently large $n$,
   $$n + \frac{1}{15}\frac{n}{\log_2 n} \le R(\Lambda, Q_n) \le
     n + (1 + \varepsilon)\frac{n}{\log_2 n}.$$
2. **Bounds and $\Theta(n / \log_2 n)$ asymptotics for $R(Q_2, Q_n)$**:
   `Papers.arxiv_2110_07648.fanPosetTwoToFinsetFinTwo`,
   `Papers.arxiv_2110_07648.posetRamsey₂_fanPoset_two_le_finset_fin_two`,
   `Papers.arxiv_2110_07648.posetRamsey₂_finset_fin_two_bounds`,
   `Papers.arxiv_2110_07648.posetRamsey₂_finset_fin_two_sandwich`, and
   `Papers.arxiv_2110_07648.posetRamsey₂_finset_fin_two_sub_isTheta`.
3. **Sharp jump dichotomy for $R(P, Q_n)$ over finite posets $P$**:
   `Papers.arxiv_2110_07648.chainRamseyOffset`,
   `Papers.arxiv_2110_07648.posetRamsey₂_le_add_chainRamseyOffset`,
   `Papers.arxiv_2110_07648.posetRamsey₂_ge_of_hasPosetPattern_fanPoset_two_or_dual`, and
   `Papers.arxiv_2110_07648.posetRamsey₂_dichotomy`, together with joint intended-domain
   non-vacuity witnesses on $V = (\mathrm{FanPoset}\,2)^{\mathrm{od}}$
   (`Papers.arxiv_2110_07648.exists_dichotomy_lower_witness_dual_fan`) and the multi-chain poset
   $\mathrm{Fin}\,2 \oplus \mathrm{Fin}\,3$
   (`Papers.arxiv_2110_07648.dichotomy_upper_witness_fin_two_sum_fin_three`).

## Main declarations

- `Papers.arxiv_2110_07648.posetRamsey₂_fanPoset_two_upper`,
  `Papers.arxiv_2110_07648.posetRamsey₂_fanPoset_two_lower`,
  `Papers.arxiv_2110_07648.posetRamsey₂_fanPoset_two_bounds`: upper, lower, and combined
  asymptotic bounds on $R(\Lambda, Q_n)$.
- `Papers.arxiv_2110_07648.fanPosetTwoToFinsetFinTwo`,
  `Papers.arxiv_2110_07648.posetRamsey₂_fanPoset_two_le_finset_fin_two`,
  `Papers.arxiv_2110_07648.posetRamsey₂_finset_fin_two_bounds`,
  `Papers.arxiv_2110_07648.posetRamsey₂_finset_fin_two_sandwich`,
  `Papers.arxiv_2110_07648.posetRamsey₂_finset_fin_two_sub_isTheta`: canonical embedding
  $\Lambda \hookrightarrow_o Q_2$, Grósz–Methuku–Tompkins bounds, explicit constant sandwich, and
  $R(Q_2, Q_n) - n = \Theta(n / \log_2 n)$.
- `Papers.arxiv_2110_07648.chainRamseyOffset`,
  `Papers.arxiv_2110_07648.posetRamsey₂_le_add_chainRamseyOffset`,
  `Papers.arxiv_2110_07648.posetRamsey₂_ge_of_hasPosetPattern_fanPoset_two_or_dual`,
  `Papers.arxiv_2110_07648.posetRamsey₂_dichotomy`: additive offset $2|\min(P)| + |P|$ and the
  forbidden-$(\Lambda, V)$ dichotomy for $R(P, Q_n)$.
- `Papers.arxiv_2110_07648.exists_dichotomy_lower_witness_dual_fan`,
  `Papers.arxiv_2110_07648.dichotomy_upper_witness_fin_two_sum_fin_three`,
  `Papers.arxiv_2110_07648.not_dichotomy_lower_nat_sum_fanPoset_two`: joint intended-domain
  benchmark witnesses for both branches of the dichotomy and infinite-poset disproof of the
  lower-bound branch without `[Finite P]`.

## Source correspondence

Corresponds to `Ramsey_Qn_V-preprint.tex`
(Section 1, lines 175–225, and Section 5, `\label{sec_proof}`, lines 1009–1070):
- `\label{thm_main}` (lines 208–210 & 1012–1046):
  `Papers.arxiv_2110_07648.posetRamsey₂_fanPoset_two_upper`,
  `Papers.arxiv_2110_07648.posetRamsey₂_fanPoset_two_lower`,
  `Papers.arxiv_2110_07648.posetRamsey₂_fanPoset_two_bounds`.
- `\label{thm_grosz}` (lines 175–178 & line 213 remark):
  `Papers.arxiv_2110_07648.fanPosetTwoToFinsetFinTwo`,
  `Papers.arxiv_2110_07648.posetRamsey₂_fanPoset_two_le_finset_fin_two`,
  `Papers.arxiv_2110_07648.posetRamsey₂_finset_fin_two_bounds`.
- `\label{cor_Q2}` (lines 222–224):
  `Papers.arxiv_2110_07648.posetRamsey₂_finset_fin_two_sandwich`,
  `Papers.arxiv_2110_07648.posetRamsey₂_finset_fin_two_sub_isTheta`.
- `\label{thm-MAIN}` (lines 192–196 & 1050–1069): `Papers.arxiv_2110_07648.chainRamseyOffset`,
  `Papers.arxiv_2110_07648.posetRamsey₂_le_add_chainRamseyOffset`,
  `Papers.arxiv_2110_07648.posetRamsey₂_ge_of_hasPosetPattern_fanPoset_two_or_dual`,
  `Papers.arxiv_2110_07648.posetRamsey₂_dichotomy`,
  `Papers.arxiv_2110_07648.not_dichotomy_lower_nat_sum_fanPoset_two`.
-/

@[expose] public section

namespace Papers.arxiv_2110_07648

open Order

/-! ### 1. Asymptotic Bounds on $R(\Lambda, Q_n)$ -/

section FanPosetBounds

private theorem isPosetRamsey₂_fanPoset_two_of_two_pow_lt_factorial {n k : ℕ}
    (hfac : 2 ^ (n + k) < k.factorial) :
    IsPosetRamsey₂ (n + k) (FanPoset 2) (Finset (Fin n)) := by
  rw [isPosetRamsey₂_iff]
  intro χ
  by_cases hblue : HasMonoPosetCopy (FanPoset 2) χ false
  · exact Or.inl hblue
  · right
    by_contra hred
    have hall := (not_hasMonoPosetCopy_finset_iff_forall_hasMonoShrubOn hblue).mp hred
    let Y : Finset (Fin (n + k)) := (Finset.univ : Finset (Fin k)).map (Fin.natAddEmb n)
    have hYcard : Y.card = k := by rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hYmem : Y ∈ (Finset.univ : Finset (Fin (n + k))).powersetCard k :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ Y, hYcard⟩
    obtain ⟨P, hP, -⟩ := hasMonoShrubOn_iff.mp (hall Y hYmem)
    obtain ⟨M, -, -, hMcard⟩ := hP.exists_isAntichain_card_eq_factorial
    have hMle : M.card ≤ 2 ^ (n + k) := by
      simpa [Fintype.card_finset, Fintype.card_fin] using Finset.card_le_univ M
    rw [hMcard, hYcard] at hMle
    omega

private lemma pow_div_exp_le_factorial (k : ℕ) :
    ((k : ℝ) / Real.exp 1) ^ k ≤ (k.factorial : ℝ) := by
  have h1 : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) :=
    Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k
  have hexp : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
    simpa only [mul_one] using Real.exp_nat_mul 1 k
  rw [hexp, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))] at h1
  rw [div_pow, div_le_iff₀ (by positivity)]
  linarith

/-- Asymptotic upper bound on $R(\Lambda, Q_n)$: for every $\varepsilon > 0$, there exists
$n_0 \ge 2$ such that for all $n \ge n_0$,
$R(\mathrm{FanPoset}\,2, Q_n) \le n + (1 + \varepsilon) n / \log_2 n$. -/
theorem posetRamsey₂_fanPoset_two_upper {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n ≥ n₀,
      (posetRamsey₂ (FanPoset 2) (Finset (Fin n)) : ℝ) ≤
        (n : ℝ) + (1 + ε) * ((n : ℝ) / Real.logb 2 (n : ℝ)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt_one : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  let δ : ℝ := ε / (8 + 4 * ε)
  have hδ : 0 < δ := by positivity
  have h1m2δ : 0 < 1 - 2 * δ := by
    have hlt : 2 * δ < 1 := by
      calc 2 * δ = (2 * ε) / (8 + 4 * ε) := by dsimp only [δ]; ring
        _ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    linarith
  have hident : (1 + ε / 2) * (1 - 2 * δ) = 1 + ε / 4 := by dsimp only [δ]; field_simp; ring
  let L₀ : ℝ := max 1 (max (4 / (ε * Real.log 2))
    (max (1 / ((1 + ε / 2) * Real.log 2 * δ ^ 2)) (max (16 * (1 + ε) / ε) (8 / ε))))
  let n₀ : ℕ := max 2 ⌈Real.exp L₀⌉₊
  refine ⟨n₀, le_max_left 2 _, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 2 ≤ n := (le_max_left 2 _).trans hn; positivity
  have hn_exp : Real.exp L₀ ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right 2 _).trans hn))
  let L : ℝ := Real.log (n : ℝ)
  have hLL₀ : L₀ ≤ L := (Real.le_log_iff_exp_le hn_pos).mpr hn_exp
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hLL₀)
  have hL_c1 : 4 / (ε * Real.log 2) ≤ L :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hLL₀)
  have hL_c2 : 1 / ((1 + ε / 2) * Real.log 2 * δ ^ 2) ≤ L :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hLL₀))
  have hL_c3 : 16 * (1 + ε) / ε ≤ L := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hLL₀)))
  have hL_c4 : 8 / ε ≤ L := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hLL₀)))
  have hlogb_eq : Real.logb 2 (n : ℝ) = L / Real.log 2 := by rw [Real.logb]
  let x : ℝ := (1 + ε) * ((n : ℝ) / Real.logb 2 (n : ℝ))
  have hx_eq : x = (1 + ε) * Real.log 2 * ((n : ℝ) / L) := by
    dsimp only [x]; rw [hlogb_eq]; field_simp
  let k : ℕ := ⌊x⌋₊
  have hk_le_x : (k : ℝ) ≤ x := Nat.floor_le (by dsimp only [x]; rw [hlogb_eq]; positivity)
  have hexpL : Real.exp L = (n : ℝ) := Real.exp_log hn_pos
  have hn_div_L : L / 2 ≤ (n : ℝ) / L := by
    have hsq : L ^ 2 / 2 ≤ Real.exp L := by
      simpa using Real.pow_div_factorial_le_exp L hL_pos.le 2
    rw [hexpL] at hsq
    exact (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hL_pos).mpr (by nlinarith)
  have hslack_one : 1 ≤ (ε / 2) * Real.log 2 * ((n : ℝ) / L) := by
    have h1 := (div_le_iff₀ (by positivity)).mp hL_c1
    have h2 : 1 ≤ (ε / 2) * Real.log 2 * (L / 2) := by nlinarith
    have h3 := mul_le_mul_of_nonneg_left hn_div_L (by positivity : 0 ≤ (ε / 2) * Real.log 2)
    linarith
  have hk_lower : (1 + ε / 2) * Real.log 2 * ((n : ℝ) / L) ≤ (k : ℝ) := by
    have hfloor : x - 1 < (k : ℝ) := Nat.sub_one_lt_floor x
    have hx_split : x = (1 + ε / 2) * Real.log 2 * ((n : ℝ) / L) +
        (ε / 2) * Real.log 2 * ((n : ℝ) / L) := by rw [hx_eq]; ring
    linarith
  have hk_pos : 0 < (k : ℝ) := lt_of_lt_of_le (by positivity) hk_lower
  have hk_exp : Real.exp ((1 - 2 * δ) * L) ≤ (k : ℝ) := by
    have hδL : δ * L ≤ Real.exp (δ * L) := by linarith [Real.add_one_le_exp (δ * L)]
    have hsplit : Real.exp L = Real.exp (δ * L) *
        (Real.exp (δ * L) * Real.exp ((1 - 2 * δ) * L)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hquot : δ * Real.exp (δ * L) * Real.exp ((1 - 2 * δ) * L) ≤ (n : ℝ) / L := by
      rw [le_div_iff₀ hL_pos, ← hexpL, hsplit]
      calc δ * Real.exp (δ * L) * Real.exp ((1 - 2 * δ) * L) * L
          = (δ * L) * (Real.exp (δ * L) * Real.exp ((1 - 2 * δ) * L)) := by ring
        _ ≤ Real.exp (δ * L) * (Real.exp (δ * L) * Real.exp ((1 - 2 * δ) * L)) :=
            mul_le_mul_of_nonneg_right hδL (by positivity)
    have hc2' := (div_le_iff₀ (by positivity)).mp hL_c2
    have hcoef : 1 ≤ (1 + ε / 2) * Real.log 2 * (δ * Real.exp (δ * L)) := by
      have hmono := mul_le_mul_of_nonneg_left hδL
        (by positivity : 0 ≤ (1 + ε / 2) * Real.log 2 * δ)
      nlinarith
    calc Real.exp ((1 - 2 * δ) * L)
        ≤ ((1 + ε / 2) * Real.log 2 * (δ * Real.exp (δ * L))) *
            Real.exp ((1 - 2 * δ) * L) := le_mul_of_one_le_left (Real.exp_pos _).le hcoef
      _ = (1 + ε / 2) * Real.log 2 * (δ * Real.exp (δ * L) * Real.exp ((1 - 2 * δ) * L)) := by ring
      _ ≤ (1 + ε / 2) * Real.log 2 * ((n : ℝ) / L) :=
          mul_le_mul_of_nonneg_left hquot (by positivity)
      _ ≤ (k : ℝ) := hk_lower
  have hlogk : (1 - 2 * δ) * L ≤ Real.log (k : ℝ) := (Real.le_log_iff_exp_le hk_pos).mpr hk_exp
  have hklogk : (1 + ε / 4) * Real.log 2 * (n : ℝ) ≤ (k : ℝ) * Real.log (k : ℝ) := by
    have hprod := mul_le_mul hk_lower hlogk (by positivity) hk_pos.le
    have hcancel : ((n : ℝ) / L) * L = (n : ℝ) := div_mul_cancel₀ (n : ℝ) hL_pos.ne'
    have hlhs : ((1 + ε / 2) * Real.log 2 * ((n : ℝ) / L)) * ((1 - 2 * δ) * L) =
        (1 + ε / 4) * Real.log 2 * (n : ℝ) := by
      calc ((1 + ε / 2) * Real.log 2 * ((n : ℝ) / L)) * ((1 - 2 * δ) * L)
          = ((1 + ε / 2) * (1 - 2 * δ)) * Real.log 2 * (((n : ℝ) / L) * L) := by ring
        _ = (1 + ε / 4) * Real.log 2 * (n : ℝ) := by rw [hident, hcancel]
    linarith
  have hk_upper_eps : (k : ℝ) ≤ (ε / 16) * Real.log 2 * (n : ℝ) := by
    have hc3' := (div_le_iff₀ hε).mp hL_c3
    have hdiv : (1 + ε) / L ≤ ε / 16 :=
      (div_le_div_iff₀ hL_pos (by norm_num : (0 : ℝ) < 16)).mpr (by linarith)
    calc (k : ℝ) ≤ x := hk_le_x
      _ = ((1 + ε) / L) * (Real.log 2 * (n : ℝ)) := by rw [hx_eq]; ring
      _ ≤ (ε / 16) * (Real.log 2 * (n : ℝ)) := mul_le_mul_of_nonneg_right hdiv (by positivity)
      _ = (ε / 16) * Real.log 2 * (n : ℝ) := by ring
  have hklog_sub : ((n : ℝ) + (k : ℝ) + 1) * Real.log 2 ≤ (k : ℝ) * (Real.log (k : ℝ) - 1) := by
    have hLn : L ≤ (n : ℝ) := by rw [← hexpL]; linarith [Real.add_one_le_exp L]
    have hc4' := (div_le_iff₀ hε).mp (hL_c4.trans hLn)
    have hk_term : (k : ℝ) * (1 + Real.log 2) ≤ (ε / 8) * Real.log 2 * (n : ℝ) := by nlinarith
    have hn_term : ((n : ℝ) + 1) * Real.log 2 ≤ (1 + ε / 8) * Real.log 2 * (n : ℝ) := by nlinarith
    linarith
  have hpow_le : (2 : ℝ) ^ (n + k + 1) ≤ ((k : ℝ) / Real.exp 1) ^ k := by
    have hlhs : (2 : ℝ) ^ (n + k + 1) = Real.exp (((n : ℝ) + (k : ℝ) + 1) * Real.log 2) := by
      rw [← Real.exp_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (n + k + 1)), Real.log_pow]
      push_cast; rfl
    have hrhs : ((k : ℝ) / Real.exp 1) ^ k = Real.exp ((k : ℝ) * (Real.log (k : ℝ) - 1)) := by
      rw [← Real.exp_log (pow_pos (by positivity : 0 < (k : ℝ) / Real.exp 1) k), Real.log_pow,
        Real.log_div hk_pos.ne' (Real.exp_pos 1).ne', Real.log_exp]
    rw [hlhs, hrhs]; exact Real.exp_le_exp.mpr hklog_sub
  have hfac : 2 ^ (n + k) < k.factorial := by
    have hstrict : ((2 ^ (n + k) : ℕ) : ℝ) < (2 : ℝ) ^ (n + k + 1) := by
      push_cast; rw [pow_succ]; linarith [pow_pos (by norm_num : (0 : ℝ) < 2) (n + k)]
    exact Nat.cast_lt.mp (lt_of_lt_of_le hstrict (hpow_le.trans (pow_div_exp_le_factorial k)))
  have hram : posetRamsey₂ (FanPoset 2) (Finset (Fin n)) ≤ n + k :=
    posetRamsey₂_le_iff.mpr (isPosetRamsey₂_fanPoset_two_of_two_pow_lt_factorial hfac)
  calc (posetRamsey₂ (FanPoset 2) (Finset (Fin n)) : ℝ)
      ≤ ((n + k : ℕ) : ℝ) := Nat.cast_le.mpr hram
    _ = (n : ℝ) + (k : ℝ) := Nat.cast_add n k
    _ ≤ (n : ℝ) + x := by linarith

/-- Asymptotic lower bound on $R(\Lambda, Q_n)$: there exists $n_0 \ge 2$ such that for all
$n \ge n_0$, $n + \frac{1}{15} n / \log_2 n \le R(\mathrm{FanPoset}\,2, Q_n)$. -/
theorem posetRamsey₂_fanPoset_two_lower :
    ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n ≥ n₀,
      (n : ℝ) + (1 / 15 : ℝ) * ((n : ℝ) / Real.logb 2 (n : ℝ)) ≤
        (posetRamsey₂ (FanPoset 2) (Finset (Fin n)) : ℝ) := by
  obtain ⟨N₀, hN₀2, hLB⟩ := exists_coloring_no_blue_fanPoset_forall_hasMonoShrubOn_of_le
  refine ⟨max N₀ 256, hN₀2.trans (le_max_left _ _), fun n hn ↦ ?_⟩
  have hn_ge256 : (256 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr ((le_max_right _ _).trans hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log 2 < 25 / 36 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hlogn_ge1 : 1 ≤ Real.log (n : ℝ) :=
    (Real.le_log_iff_exp_le hn_pos).mpr (by linarith [Real.exp_one_lt_d9])
  have hlogn_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one hlogn_ge1
  let x : ℝ := (1 / 15 : ℝ) * ((n : ℝ) / Real.logb 2 (n : ℝ))
  have hx_eq : x = ((1 / 15 : ℝ) * Real.log 2) * ((n : ℝ) / Real.log (n : ℝ)) := by
    dsimp only [x]; rw [Real.logb]; field_simp
  let k : ℕ := ⌊x⌋₊
  let N : ℕ := n + k
  have hN_ge_n : (n : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.le_add_right n k)
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le hn_pos hN_ge_n
  have hlogN_pos : 0 < Real.log (N : ℝ) :=
    lt_of_lt_of_le hlogn_pos (Real.log_le_log hn_pos hN_ge_n)
  have hmono_div : (n : ℝ) / Real.log (n : ℝ) ≤ (N : ℝ) / Real.log (N : ℝ) := by
    have hsub := Real.log_le_sub_one_of_pos (div_pos hN_pos hn_pos)
    rw [Real.log_div hN_pos.ne' hn_pos.ne'] at hsub
    have hmul : (n : ℝ) * (Real.log (N : ℝ) - Real.log (n : ℝ)) ≤ (N : ℝ) - (n : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hsub hn_pos.le
      have hrhs : (n : ℝ) * ((N : ℝ) / (n : ℝ) - 1) = (N : ℝ) - (n : ℝ) := by field_simp
      linarith
    exact (div_le_div_iff₀ hlogn_pos hlogN_pos).mpr (by nlinarith)
  have hk_le : (k : ℝ) ≤ (10 / 216 : ℝ) * (N : ℝ) / Real.log (N : ℝ) := by
    have hk_x : (k : ℝ) ≤ x := Nat.floor_le (by rw [hx_eq]; positivity)
    calc (k : ℝ) ≤ ((1 / 15 : ℝ) * Real.log 2) * ((n : ℝ) / Real.log (n : ℝ)) := hx_eq ▸ hk_x
      _ ≤ (10 / 216 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ (10 / 216 : ℝ) * ((N : ℝ) / Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hmono_div (by positivity)
      _ = (10 / 216 : ℝ) * (N : ℝ) / Real.log (N : ℝ) := by ring
  obtain ⟨χ, hno_blue, hall⟩ :=
    hLB N (((le_max_left _ _).trans hn).trans (Nat.le_add_right n k)) k hk_le
  have hnot_ramsey : ¬ IsPosetRamsey₂ N (FanPoset 2) (Finset (Fin n)) := by
    rw [isPosetRamsey₂_iff]
    intro h
    rcases h χ with hblue | hred
    · exact hno_blue hblue
    · exact (not_hasMonoPosetCopy_finset_iff_forall_hasMonoShrubOn hno_blue).mpr hall hred
  have hlt : n + k < posetRamsey₂ (FanPoset 2) (Finset (Fin n)) :=
    lt_posetRamsey₂_of_not_isPosetRamsey₂ hnot_ramsey
  have hle_nat : ((n + k + 1 : ℕ) : ℝ) ≤ (posetRamsey₂ (FanPoset 2) (Finset (Fin n)) : ℝ) :=
    Nat.cast_le.mpr hlt
  have hfloor : x - 1 < (k : ℝ) := Nat.sub_one_lt_floor x
  dsimp only [x] at hfloor
  push_cast at hle_nat
  linarith

/-- Combined two-sided asymptotic bounds on $R(\Lambda, Q_n)$: for every $\varepsilon > 0$, there
exists $n_0 \ge 2$ such that for all $n \ge n_0$,
$n + \frac{1}{15} n / \log_2 n \le R(\mathrm{FanPoset}\,2, Q_n) \le
n + (1 + \varepsilon) n / \log_2 n$. -/
theorem posetRamsey₂_fanPoset_two_bounds {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n ≥ n₀,
      (n : ℝ) + (1 / 15 : ℝ) * ((n : ℝ) / Real.logb 2 (n : ℝ)) ≤
        (posetRamsey₂ (FanPoset 2) (Finset (Fin n)) : ℝ) ∧
      (posetRamsey₂ (FanPoset 2) (Finset (Fin n)) : ℝ) ≤
        (n : ℝ) + (1 + ε) * ((n : ℝ) / Real.logb 2 (n : ℝ)) := by
  obtain ⟨n₁, hn₁, hlow⟩ := posetRamsey₂_fanPoset_two_lower
  obtain ⟨n₂, hn₂, hupp⟩ := posetRamsey₂_fanPoset_two_upper hε
  exact ⟨max n₁ n₂, hn₁.trans (le_max_left _ _),
    fun n hn ↦ ⟨hlow n ((le_max_left _ _).trans hn), hupp n ((le_max_right _ _).trans hn)⟩⟩

end FanPosetBounds

/-! ### 2. Bounds and $\Theta(n / \log_2 n)$ Asymptotics for $R(Q_2, Q_n)$ -/

section RankTwoCubeBounds

/-- Canonical order embedding of $\Lambda = \mathrm{FanPoset}\,2$ into $Q_2 =
\mathrm{Finset}\,(\mathrm{Fin}\,2)$ sending `.leaf 0 ↦ {0}`, `.leaf 1 ↦ {1}`, and
`.top ↦ {0, 1}`. -/
def fanPosetTwoToFinsetFinTwo : FanPoset 2 ↪o Finset (Fin 2) :=
  OrderEmbedding.ofMapLEIff
    (fun | .leaf i => {i} | .top => {0, 1})
    (by decide)

@[scoped simp, scoped grind =]
lemma fanPosetTwoToFinsetFinTwo_leaf (i : Fin 2) :
    fanPosetTwoToFinsetFinTwo (.leaf i) = {i} := rfl

@[scoped simp, scoped grind =]
lemma fanPosetTwoToFinsetFinTwo_top :
    fanPosetTwoToFinsetFinTwo .top = {0, 1} := rfl

/-- Monotonicity inequality $R(\Lambda, Q_n) \le R(Q_2, Q_n)$ induced by
`Order.fanPosetTwoToFinsetFinTwo`. -/
theorem posetRamsey₂_fanPoset_two_le_finset_fin_two (n : ℕ) :
    posetRamsey₂ (FanPoset 2) (Finset (Fin n)) ≤
      posetRamsey₂ (Finset (Fin 2)) (Finset (Fin n)) :=
  posetRamsey₂_le_of_orderEmbedding fanPosetTwoToFinsetFinTwo (OrderIso.refl _).toOrderEmbedding

/-- Two-sided bounds on $R(Q_2, Q_n)$: for every $\varepsilon > 0$, there exists $n_0 \ge 2$ such
that for all $n \ge n_0$,
$n + 3 \le R(Q_2, Q_n) \le n + (2 + \varepsilon) n / \log_2 n$. -/
theorem posetRamsey₂_finset_fin_two_bounds {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n ≥ n₀,
      n + 3 ≤ posetRamsey₂ (Finset (Fin 2)) (Finset (Fin n)) ∧
      (posetRamsey₂ (Finset (Fin 2)) (Finset (Fin n)) : ℝ) ≤
        (n : ℝ) + (2 + ε) * ((n : ℝ) / Real.logb 2 (n : ℝ)) := by
  obtain ⟨n₁, hn₁, hlow⟩ := posetRamsey₂_fanPoset_two_lower
  obtain ⟨n₂, _, hupp⟩ := posetRamsey₂_finset_fin_two_upper hε
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let n₃ : ℕ := ⌈Real.exp (90 / Real.log 2)⌉₊
  refine ⟨max (max n₁ n₂) n₃, hn₁.trans ((le_max_left _ _).trans (le_max_left _ _)),
    fun n hn ↦ ⟨?_, hupp n ((le_max_right _ _).trans ((le_max_left _ _).trans hn))⟩⟩
  have hn₁_le : n₁ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by have := hn₁.trans hn₁_le; positivity
  have hn_exp : Real.exp (90 / Real.log 2) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hn))
  let L : ℝ := Real.log (n : ℝ)
  have hL_ge : 90 / Real.log 2 ≤ L := (Real.le_log_iff_exp_le hn_pos).mpr hn_exp
  have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) hL_ge
  have hsq : L ^ 2 / 2 ≤ (n : ℝ) := by
    have h := Real.pow_div_factorial_le_exp L hL_pos.le 2
    rw [Real.exp_log hn_pos] at h
    simpa using h
  have hn_div_L : L / 2 ≤ (n : ℝ) / L :=
    (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hL_pos).mpr (by nlinarith)
  have h3_le : 3 ≤ (1 / 15 : ℝ) * ((n : ℝ) / Real.logb 2 (n : ℝ)) := by
    have h90 : 90 / Real.log 2 = 2 * (45 / Real.log 2) := by ring
    have h45 : 45 / Real.log 2 ≤ (n : ℝ) / L := by linarith
    have hmul := mul_le_mul_of_nonneg_left h45 (by positivity : 0 ≤ Real.log 2 / 15)
    have hlhs : (Real.log 2 / 15) * (45 / Real.log 2) = 3 := by field_simp; norm_num
    have hrhs : (Real.log 2 / 15) * ((n : ℝ) / L) =
        (1 / 15 : ℝ) * ((n : ℝ) / Real.logb 2 (n : ℝ)) := by
      dsimp only [L]; rw [Real.logb]; field_simp
    linarith
  have hcast : ((n + 3 : ℕ) : ℝ) ≤ (posetRamsey₂ (Finset (Fin 2)) (Finset (Fin n)) : ℝ) := by
    calc ((n + 3 : ℕ) : ℝ) = (n : ℝ) + 3 := by push_cast; rfl
      _ ≤ (n : ℝ) + (1 / 15 : ℝ) * ((n : ℝ) / Real.logb 2 (n : ℝ)) := by linarith
      _ ≤ (posetRamsey₂ (FanPoset 2) (Finset (Fin n)) : ℝ) := hlow n hn₁_le
      _ ≤ (posetRamsey₂ (Finset (Fin 2)) (Finset (Fin n)) : ℝ) :=
          Nat.cast_le.mpr (posetRamsey₂_fanPoset_two_le_finset_fin_two n)
  exact Nat.cast_le.mp hcast

/-- Explicit constant sandwich on $R(Q_2, Q_n)$: there exists $n_0 \ge 2$ such that for all
$n \ge n_0$,
$n + \frac{1}{15} n / \log_2 n \le R(Q_2, Q_n) \le n + 3 n / \log_2 n$. -/
theorem posetRamsey₂_finset_fin_two_sandwich :
    ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n ≥ n₀,
      (n : ℝ) + (1 / 15 : ℝ) * ((n : ℝ) / Real.logb 2 (n : ℝ)) ≤
        (posetRamsey₂ (Finset (Fin 2)) (Finset (Fin n)) : ℝ) ∧
      (posetRamsey₂ (Finset (Fin 2)) (Finset (Fin n)) : ℝ) ≤
        (n : ℝ) + 3 * ((n : ℝ) / Real.logb 2 (n : ℝ)) := by
  obtain ⟨n₁, hn₁, hlow⟩ := posetRamsey₂_fanPoset_two_lower
  obtain ⟨n₂, _, hupp⟩ := posetRamsey₂_finset_fin_two_upper zero_lt_one
  refine ⟨max n₁ n₂, hn₁.trans (le_max_left _ _), fun n hn ↦ ⟨?_, ?_⟩⟩
  · exact (hlow n ((le_max_left _ _).trans hn)).trans
      (Nat.cast_le.mpr (posetRamsey₂_fanPoset_two_le_finset_fin_two n))
  · simpa only [show (2 : ℝ) + 1 = 3 by norm_num] using hupp n ((le_max_right _ _).trans hn)

/-- Exact asymptotic order of the excess Ramsey number $R(Q_2, Q_n) - n$:
$R(Q_2, Q_n) - n = \Theta(n / \log_2 n)$ as $n \to \infty$. -/
theorem posetRamsey₂_finset_fin_two_sub_isTheta :
    (fun n : ℕ ↦ (posetRamsey₂ (Finset (Fin 2)) (Finset (Fin n)) : ℝ) - (n : ℝ)) =Θ[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) / Real.logb 2 (n : ℝ)) := by
  obtain ⟨n₀, hn₀, hsand⟩ := posetRamsey₂_finset_fin_two_sandwich
  have hnorms : ∀ n ≥ n₀,
      ‖(posetRamsey₂ (Finset (Fin 2)) (Finset (Fin n)) : ℝ) - (n : ℝ)‖ =
        (posetRamsey₂ (Finset (Fin 2)) (Finset (Fin n)) : ℝ) - (n : ℝ) ∧
      ‖(n : ℝ) / Real.logb 2 (n : ℝ)‖ = (n : ℝ) / Real.logb 2 (n : ℝ) := fun n hn ↦ by
    obtain ⟨hlo, -⟩ := hsand n hn
    have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    have hg : 0 ≤ (n : ℝ) / Real.logb 2 (n : ℝ) :=
      div_nonneg (Nat.cast_nonneg n) (Real.logb_pos (by norm_num) hn1).le
    exact ⟨Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hg⟩
  refine ⟨Asymptotics.IsBigO.of_bound 3 (Filter.eventually_atTop.mpr ⟨n₀, fun n hn ↦ ?_⟩),
    Asymptotics.IsBigO.of_bound 15 (Filter.eventually_atTop.mpr ⟨n₀, fun n hn ↦ ?_⟩)⟩
  · rw [(hnorms n hn).1, (hnorms n hn).2]; linarith [(hsand n hn).2]
  · rw [(hnorms n hn).1, (hnorms n hn).2]; linarith [(hsand n hn).1]

end RankTwoCubeBounds

/-! ### 3. The Forbidden-Fan Dichotomy for Finite Posets $P$ -/

section Dichotomy

/-- Explicit additive offset $2|\min(P)| + |P|$ associated with a relational carrier `P` equipped
with `[LE P]`; bounds $R(P, Q_n) - n$ when `P` is a finite $(\Lambda, V)$-free partial order. -/
noncomputable def chainRamseyOffset (P : Type*) [LE P] : ℕ :=
  2 * Nat.card {r : P // IsMin r} + Nat.card P

lemma chainRamseyOffset_def (P : Type*) [LE P] :
    chainRamseyOffset P = 2 * Nat.card {r : P // IsMin r} + Nat.card P := rfl

@[scoped simp]
lemma chainRamseyOffset_of_isEmpty (P : Type*) [LE P] [IsEmpty P] :
    chainRamseyOffset P = 0 := by
  simp [chainRamseyOffset_def]

private lemma lt_centralBinom (k : ℕ) : k < (2 * k).choose k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h2 : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [h2, Nat.choose_succ_succ (2 * k + 1) k]
    have hpos : 0 < (2 * k + 1).choose k.succ := Nat.choose_pos (by omega)
    have hge : (2 * k).choose k ≤ (2 * k + 1).choose k := by
      rcases k with _ | k'
      · decide
      · rw [show 2 * (k' + 1) + 1 = (2 * k' + 2) + 1 by omega,
          Nat.choose_succ_succ (2 * k' + 2) k']
        exact Nat.le_add_left _ _
    omega

private lemma inter_left_of_disjoint' {α : Type*} [DecidableEq α] {X Y U V : Finset α}
    (hdisj : Disjoint X Y) (hU : U ⊆ X) (hV : V ⊆ Y) : (U ∪ V) ∩ X = U := by
  rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hU,
    Finset.disjoint_iff_inter_eq_empty.mp (hdisj.symm.mono_left hV), Finset.union_empty]

private lemma inter_right_of_disjoint' {α : Type*} [DecidableEq α] {X Y U V : Finset α}
    (hdisj : Disjoint X Y) (hU : U ⊆ X) (hV : V ⊆ Y) : (U ∪ V) ∩ Y = V :=
  Finset.union_comm U V ▸ inter_left_of_disjoint' hdisj.symm hV hU

/-- If a finite partial order `P` avoids both $\Lambda = \mathrm{FanPoset}\,2$ and
$V = (\mathrm{FanPoset}\,2)^{\mathrm{od}}$, then $R(P, Q_n) \le n + \mathrm{chainRamseyOffset}(P)$
for every `n : ℕ`. -/
theorem posetRamsey₂_le_add_chainRamseyOffset {P : Type*} [PartialOrder P] [Finite P]
    (hΛ : IsPosetPatternFree (FanPoset 2) P) (hV : IsPosetPatternFree (FanPoset 2)ᵒᵈ P)
    (n : ℕ) :
    posetRamsey₂ P (Finset (Fin n)) ≤ n + chainRamseyOffset P := by
  obtain ⟨k, ℓ, hk_eq, hℓ_le, ⟨eP⟩⟩ := exists_orderIso_sigma_fin_of_isPosetPatternFree hΛ hV
  let m : ℕ := Nat.card P
  have hN_eq : (n + m) + 2 * k = n + chainRamseyOffset P := by
    rw [chainRamseyOffset_def, ← hk_eq]; omega
  rw [← hN_eq, posetRamsey₂_le_iff]
  let X₀ : Finset (Fin ((n + m) + 2 * k)) :=
    (Finset.univ : Finset (Fin n)).map ((Fin.castAddEmb m).trans (Fin.castAddEmb (2 * k)))
  let X₁ : Finset (Fin ((n + m) + 2 * k)) :=
    (Finset.univ : Finset (Fin m)).map ((Fin.natAddEmb n).trans (Fin.castAddEmb (2 * k)))
  let Y : Finset (Fin ((n + m) + 2 * k)) :=
    (Finset.univ : Finset (Fin (2 * k))).map (Fin.natAddEmb (n + m))
  have hdisj₀₁ : Disjoint X₀ X₁ := by
    rw [Finset.disjoint_left]; intro z hz₀ hz₁
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hz₀
    obtain ⟨b, -, hb⟩ := Finset.mem_map.mp hz₁
    have hval := congrArg Fin.val hb
    simp only [Function.Embedding.trans_apply, Fin.castAddEmb_apply, Fin.natAddEmb_apply,
      Fin.val_castAdd, Fin.val_natAdd] at hval
    omega
  let X : Finset (Fin ((n + m) + 2 * k)) := X₀ ∪ X₁
  have hX₀ : X₀.card = n := by rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hX₁ : X₁.card = m := by rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hX : X.card = n + m := by rw [Finset.card_union_of_disjoint hdisj₀₁, hX₀, hX₁]
  have hY : Y.card = 2 * k := by rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hdisjXY : Disjoint X Y := by
    rw [Finset.disjoint_left]; intro z hzX hzY
    obtain ⟨b, -, rfl⟩ := Finset.mem_map.mp hzY
    rcases Finset.mem_union.mp hzX with hz₀ | hz₁ <;>
      { obtain ⟨a, -, ha⟩ := Finset.mem_map.mp ‹_›
        have hval := congrArg Fin.val ha
        simp only [Function.Embedding.trans_apply, Fin.castAddEmb_apply, Fin.natAddEmb_apply,
          Fin.val_castAdd, Fin.val_natAdd] at hval
        omega }
  have hXY : (X ∪ Y).card = (n + m) + 2 * k := by
    rw [Finset.card_union_of_disjoint hdisjXY, hX, hY]
  rw [isPosetRamsey₂_iff_forall_powerset hXY]
  intro χ
  by_cases hred : HasMonoPosetCopy (Finset (Fin n)) χ true
  · exact Or.inr hred
  · left
    have hk_card : k ≤ (Y.powersetCard k).card := by
      rw [Finset.card_powersetCard, hY]; exact (lt_centralBinom k).le
    obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hk_card
    let eS : Fin k ≃ ↥S := (S.equivFinOfCardEq hS_card).symm
    let Ysub : Fin k → Finset (Fin ((n + m) + 2 * k)) := fun i ↦ (eS i).1
    have hYsub_mem : ∀ i, Ysub i ∈ Y.powersetCard k := fun i ↦ hS_sub (eS i).2
    have hYsub_Y : ∀ i, Ysub i ⊆ Y := fun i ↦ (Finset.mem_powersetCard.mp (hYsub_mem i)).1
    have hYsub_card : ∀ i, (Ysub i).card = k :=
      fun i ↦ (Finset.mem_powersetCard.mp (hYsub_mem i)).2
    let ψ : Fin k → ↥X.powerset → ↥(X ∪ Y).powerset := fun i U ↦
      ⟨U.1 ∪ Ysub i, Finset.mem_powerset.mpr
        (Finset.union_subset_union (Finset.mem_powerset.mp U.2) (hYsub_Y i))⟩
    have hψ_le_iff : ∀ (i j : Fin k) (U₁ U₂ : ↥X.powerset),
        ψ i U₁ ≤ ψ j U₂ ↔ i = j ∧ U₁ ≤ U₂ := by
      intro i j U₁ U₂
      refine ⟨fun hle ↦ ?_, fun ⟨hij, hU⟩ ↦ hij ▸ Finset.union_subset_union_left hU⟩
      have hsubY : Ysub i ⊆ Ysub j := by
        rw [← inter_right_of_disjoint' hdisjXY (Finset.mem_powerset.mp U₁.2) (hYsub_Y i),
          ← inter_right_of_disjoint' hdisjXY (Finset.mem_powerset.mp U₂.2) (hYsub_Y j)]
        exact Finset.inter_subset_inter_right hle
      have hij : i = j := eS.injective (Subtype.ext
        (Finset.eq_of_subset_of_card_le hsubY (by rw [hYsub_card, hYsub_card])))
      have hsubX : U₁.1 ⊆ U₂.1 := by
        rw [← inter_left_of_disjoint' hdisjXY (Finset.mem_powerset.mp U₁.2) (hYsub_Y i),
          ← inter_left_of_disjoint' hdisjXY (Finset.mem_powerset.mp U₂.2) (hYsub_Y j)]
        exact Finset.inter_subset_inter_right hle
      exact ⟨hij, hsubX⟩
    let B : Fin k → Set ↥X.powerset := fun i ↦ {U | χ (ψ i U) = false}
    have hchain_ex : ∀ i : Fin k, Nonempty (Fin (m + 1) ↪o ↥(B i)) := fun i ↦ by
      by_contra hempty
      rw [not_nonempty_iff] at hempty
      obtain ⟨φ, hφ⟩ := exists_cubeCopy_disjoint_of_isEmpty_chain hdisj₀₁ hX₀ hX₁ (B i) hempty
      let ψEmb : ↥X.powerset ↪o ↥(X ∪ Y).powerset :=
        OrderEmbedding.ofMapLEIff (ψ i)
          (fun U₁ U₂ ↦ (hψ_le_iff i i U₁ U₂).trans (and_iff_right rfl))
      refine hred (hasMonoPosetCopy_iff.mpr ⟨φ.trans ψEmb, fun u ↦ ?_⟩)
      exact Bool.eq_true_of_not_eq_false (hφ u)
    let g : ∀ i : Fin k, Fin (m + 1) ↪o ↥(B i) := fun i ↦ (hchain_ex i).some
    let c : ∀ i : Fin k, Fin (ℓ i) ↪o ↥X.powerset := fun i ↦
      OrderEmbedding.ofMapLEIff
        (fun t ↦ (g i (Fin.castLE (Nat.le_succ_of_le (hℓ_le i)) t)).1)
        (fun _ _ ↦ (g i).map_rel_iff)
    have hc_blue : ∀ (i : Fin k) (t : Fin (ℓ i)), χ (ψ i (c i t)) = false := fun i t ↦
      (g i (Fin.castLE (Nat.le_succ_of_le (hℓ_le i)) t)).2
    let F : (Σ i : Fin k, Fin (ℓ i)) ↪o ↥(X ∪ Y).powerset :=
      OrderEmbedding.ofMapLEIff (fun z ↦ ψ z.1 (c z.1 z.2)) fun ⟨i, t⟩ ⟨j, s⟩ ↦ by
        dsimp only
        rw [hψ_le_iff, Sigma.le_def]
        constructor
        · rintro ⟨rfl, hle⟩; exact ⟨rfl, (c i).map_rel_iff.mp hle⟩
        · intro ⟨hij, hle⟩; cases hij; exact ⟨rfl, (c i).map_rel_iff.mpr hle⟩
    exact hasMonoPosetCopy_iff.mpr ⟨eP.toOrderEmbedding.trans F, fun x ↦ hc_blue (eP x).1 (eP x).2⟩

/-- If a finite partial order `P` contains an induced copy of $\Lambda = \mathrm{FanPoset}\,2$ or
$V = (\mathrm{FanPoset}\,2)^{\mathrm{od}}$, then there exists $n_0 \ge 2$ such that
$n + \frac{1}{15} n / \log_2 n \le R(P, Q_n)$ for all $n \ge n_0$. -/
theorem posetRamsey₂_ge_of_hasPosetPattern_fanPoset_two_or_dual {P : Type*} [PartialOrder P]
    [Finite P] (hP : HasPosetPattern (FanPoset 2) P ∨ HasPosetPattern (FanPoset 2)ᵒᵈ P) :
    ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n ≥ n₀,
      (n : ℝ) + (1 / 15 : ℝ) * ((n : ℝ) / Real.logb 2 (n : ℝ)) ≤
        (posetRamsey₂ P (Finset (Fin n)) : ℝ) := by
  obtain ⟨n₀, hn₀, hlow⟩ := posetRamsey₂_fanPoset_two_lower
  refine ⟨n₀, hn₀, fun n hn ↦ (hlow n hn).trans (Nat.cast_le.mpr ?_)⟩
  rcases hP with hΛ | hV
  · obtain ⟨f⟩ := hasPosetPattern_iff_nonempty_orderEmbedding.mp hΛ
    exact posetRamsey₂_le_of_orderEmbedding f (OrderIso.refl _).toOrderEmbedding
  · obtain ⟨f⟩ := hasPosetPattern_iff_nonempty_orderEmbedding.mp hV
    rw [← posetRamsey₂_orderDual_left_finset (FanPoset 2) n]
    exact posetRamsey₂_le_of_orderEmbedding f (OrderIso.refl _).toOrderEmbedding

/-- Dichotomy for off-diagonal Boolean-lattice poset Ramsey numbers $R(P, Q_n)$ over a finite
partial order `P`: there exists $n_0 \ge 1$ such that for every $n > n_0$, if `P` contains an
induced copy of $\Lambda = \mathrm{FanPoset}\,2$ or $V = (\mathrm{FanPoset}\,2)^{\mathrm{od}}$ then
$R(P, Q_n) \ge n + \frac{1}{15} n / \log_2 n$, whereas if `P` avoids both $\Lambda$ and $V$ then
$R(P, Q_n) \le n + \mathrm{chainRamseyOffset}(P)$. -/
theorem posetRamsey₂_dichotomy (P : Type*) [PartialOrder P] [Finite P] :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n > n₀,
      ((HasPosetPattern (FanPoset 2) P ∨ HasPosetPattern (FanPoset 2)ᵒᵈ P) →
        (n : ℝ) + (1 / 15 : ℝ) * ((n : ℝ) / Real.logb 2 (n : ℝ)) ≤
          (posetRamsey₂ P (Finset (Fin n)) : ℝ)) ∧
      (IsPosetPatternFree (FanPoset 2) P ∧ IsPosetPatternFree (FanPoset 2)ᵒᵈ P →
        posetRamsey₂ P (Finset (Fin n)) ≤ n + chainRamseyOffset P) := by
  have hle_P : ∀ n : ℕ, HasPosetPattern (FanPoset 2) P ∨ HasPosetPattern (FanPoset 2)ᵒᵈ P →
      posetRamsey₂ (FanPoset 2) (Finset (Fin n)) ≤ posetRamsey₂ P (Finset (Fin n)) := by
    rintro n (hΛ | hV)
    · obtain ⟨f⟩ := hasPosetPattern_iff_nonempty_orderEmbedding.mp hΛ
      exact posetRamsey₂_le_of_orderEmbedding f (OrderIso.refl _).toOrderEmbedding
    · obtain ⟨f⟩ := hasPosetPattern_iff_nonempty_orderEmbedding.mp hV
      rw [← posetRamsey₂_orderDual_left_finset (FanPoset 2) n]
      exact posetRamsey₂_le_of_orderEmbedding f (OrderIso.refl _).toOrderEmbedding
  obtain ⟨n₀, hn₀, hlow⟩ := posetRamsey₂_fanPoset_two_lower
  exact ⟨n₀, by omega, fun n hn ↦ ⟨fun hP ↦ (hlow n hn.le).trans (Nat.cast_le.mpr (hle_P n hP)),
    fun ⟨hΛ, hV⟩ ↦ posetRamsey₂_le_add_chainRamseyOffset hΛ hV n⟩⟩

end Dichotomy

/-! ### 4. Intended-Domain Benchmark Witnesses -/

section BenchmarkWitnesses

/-- Joint intended-domain witness for the super-additive lower-bound branch of
`Order.posetRamsey₂_dichotomy`: the dual fan poset $V = (\mathrm{FanPoset}\,2)^{\mathrm{od}}$ is
$\Lambda$-free, contains $V$, and satisfies
$n + \frac{1}{15} n / \log_2 n \le R(V, Q_n)$ for all sufficiently large $n$. -/
theorem exists_dichotomy_lower_witness_dual_fan :
    IsPosetPatternFree (FanPoset 2) (FanPoset 2)ᵒᵈ ∧
    HasPosetPattern (FanPoset 2)ᵒᵈ (FanPoset 2)ᵒᵈ ∧
    ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n ≥ n₀,
      (n : ℝ) + (1 / 15 : ℝ) * ((n : ℝ) / Real.logb 2 (n : ℝ)) ≤
        (posetRamsey₂ (FanPoset 2)ᵒᵈ (Finset (Fin n)) : ℝ) :=
  ⟨isPosetPatternFree_fanPoset_two_orderDual_fanPoset_two,
    HasPosetPattern.refl (FanPoset 2)ᵒᵈ,
    posetRamsey₂_ge_of_hasPosetPattern_fanPoset_two_or_dual
      (Or.inr (HasPosetPattern.refl (FanPoset 2)ᵒᵈ))⟩

private lemma isMin_fin_two_sum_fin_three_iff (r : Fin 2 ⊕ Fin 3) :
    IsMin r ↔ r = Sum.inl 0 ∨ r = Sum.inr 0 := by
  rcases r with i | j
  · constructor
    · intro hr
      refine Or.inl (congrArg Sum.inl (Fin.ext ?_))
      have hle : i ≤ 0 := Sum.inl_le_inl_iff.mp (hr (Sum.inl_le_inl_iff.mpr (Fin.zero_le i)))
      omega
    · rintro (h | h)
      · cases h; rintro (x | y) hle
        · exact Sum.inl_le_inl_iff.mpr (Fin.zero_le x)
        · exact (Sum.not_inr_le_inl hle).elim
      · cases h
  · constructor
    · intro hr
      refine Or.inr (congrArg Sum.inr (Fin.ext ?_))
      have hle : j ≤ 0 := Sum.inr_le_inr_iff.mp (hr (Sum.inr_le_inr_iff.mpr (Fin.zero_le j)))
      omega
    · rintro (h | h)
      · cases h
      · cases h; rintro (x | y) hle
        · exact (Sum.not_inl_le_inr hle).elim
        · exact Sum.inr_le_inr_iff.mpr (Fin.zero_le y)

/-- Joint intended-domain witness for the bounded-offset upper-bound branch of
`Order.posetRamsey₂_dichotomy`: the disjoint union of chains
$\mathrm{Fin}\,2 \oplus \mathrm{Fin}\,3$ is neither a chain nor an antichain, avoids both $\Lambda$
and $V$, has `chainRamseyOffset (Fin 2 ⊕ Fin 3) = 9`, and satisfies
$R(\mathrm{Fin}\,2 \oplus \mathrm{Fin}\,3, Q_n) \le n + 9$ for every `n : ℕ`. -/
theorem dichotomy_upper_witness_fin_two_sum_fin_three :
    ¬ IsChain (· ≤ ·) (Set.univ : Set (Fin 2 ⊕ Fin 3)) ∧
    ¬ IsAntichain (· ≤ ·) (Set.univ : Set (Fin 2 ⊕ Fin 3)) ∧
    IsPosetPatternFree (FanPoset 2) (Fin 2 ⊕ Fin 3) ∧
    IsPosetPatternFree (FanPoset 2)ᵒᵈ (Fin 2 ⊕ Fin 3) ∧
    chainRamseyOffset (Fin 2 ⊕ Fin 3) = 9 ∧
    ∀ n : ℕ, posetRamsey₂ (Fin 2 ⊕ Fin 3) (Finset (Fin n)) ≤ n + 9 := by
  have hΛ : IsPosetPatternFree (FanPoset 2) (Fin 2 ⊕ Fin 3) :=
    isPosetPatternFree_fanPoset_two_iff_isForestPoset.mpr
      ((IsForestPoset.of_linearOrder (Fin 2)).sum (IsForestPoset.of_linearOrder (Fin 3)))
  have hV : IsPosetPatternFree (FanPoset 2)ᵒᵈ (Fin 2 ⊕ Fin 3) :=
    isPosetPatternFree_dual_fanPoset_two_iff_isDualForestPoset.mpr
      ((IsDualForestPoset.of_linearOrder (Fin 2)).sum (IsDualForestPoset.of_linearOrder (Fin 3)))
  let eMin : Bool ≃ {r : Fin 2 ⊕ Fin 3 // IsMin r} :=
    { toFun := fun b ↦ match b with
        | false => ⟨Sum.inl 0, (isMin_fin_two_sum_fin_three_iff _).mpr (Or.inl rfl)⟩
        | true => ⟨Sum.inr 0, (isMin_fin_two_sum_fin_three_iff _).mpr (Or.inr rfl)⟩
      invFun := fun r ↦ match r.1 with
        | Sum.inl _ => false
        | Sum.inr _ => true
      left_inv := fun b ↦ by cases b <;> rfl
      right_inv := fun ⟨r, hr⟩ ↦ by
        rcases (isMin_fin_two_sum_fin_three_iff r).mp hr with rfl | rfl <;> rfl }
  have hcard_min : Nat.card {r : Fin 2 ⊕ Fin 3 // IsMin r} = 2 := by
    rw [← Nat.card_congr eMin]; simp
  have hoff : chainRamseyOffset (Fin 2 ⊕ Fin 3) = 9 := by
    rw [chainRamseyOffset_def, hcard_min]; simp
  refine ⟨?_, ?_, hΛ, hV, hoff, fun n ↦ hoff ▸ posetRamsey₂_le_add_chainRamseyOffset hΛ hV n⟩
  · intro hch
    rcases hch (Set.mem_univ (Sum.inl 0)) (Set.mem_univ (Sum.inr 0)) (by decide) with h | h
    · exact Sum.not_inl_le_inr h
    · exact Sum.not_inr_le_inl h
  · intro hanti
    exact hanti (Set.mem_univ (Sum.inl 0)) (Set.mem_univ (Sum.inl 1)) (by decide)
      (Sum.inl_le_inl_iff.mpr (by decide))

/-- Finiteness-sharpness disproof for the super-additive lower-bound branch of
`Order.posetRamsey₂_dichotomy`: the infinite disjoint union $\mathbb{N} \oplus \mathrm{FanPoset}\,2$
contains an induced copy of $\Lambda = \mathrm{FanPoset}\,2$, yet fails `Order.IsPosetRamsey₂` at
every dimension `N` so `posetRamsey₂ (ℕ ⊕ FanPoset 2) (Finset (Fin n)) = 0`, refuting the lower
bound $n + \frac{1}{15} n / \log_2 n \le R(P, Q_n)$ for all $n \ge 2$. -/
theorem not_dichotomy_lower_nat_sum_fanPoset_two :
    HasPosetPattern (FanPoset 2) (ℕ ⊕ FanPoset 2) ∧
    (∀ N n : ℕ, ¬ IsPosetRamsey₂ N (ℕ ⊕ FanPoset 2) (Finset (Fin n))) ∧
    (∀ n : ℕ, 2 ≤ n →
      ¬ ((n : ℝ) + (1 / 15 : ℝ) * ((n : ℝ) / Real.logb 2 (n : ℝ)) ≤
        (posetRamsey₂ (ℕ ⊕ FanPoset 2) (Finset (Fin n)) : ℝ))) := by
  have hpat : HasPosetPattern (FanPoset 2) (ℕ ⊕ FanPoset 2) :=
    hasPosetPattern_iff_nonempty_orderEmbedding.mpr
      ⟨⟨⟨Sum.inr, Sum.inr_injective⟩, Sum.inr_le_inr_iff⟩⟩
  have hnot : ∀ N n : ℕ, ¬ IsPosetRamsey₂ N (ℕ ⊕ FanPoset 2) (Finset (Fin n)) := fun N n hram ↦ by
    let g : ℕ ↪o ℕ ⊕ FanPoset 2 := ⟨⟨Sum.inl, Sum.inl_injective⟩, Sum.inl_le_inl_iff⟩
    refine not_isPosetRamsey₂_nat N n (isPosetRamsey₂_iff.mpr fun χ ↦ ?_)
    exact (isPosetRamsey₂_iff.mp hram χ).imp (fun hb ↦ hb.of_orderEmbedding_left g) id
  refine ⟨hpat, hnot, fun n hn hle ↦ ?_⟩
  have hempty :
      {N : ℕ | IsPosetRamsey N (twoColorPoset (ℕ ⊕ FanPoset 2) (Finset (Fin n)))} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun N hN ↦ by
      change IsPosetRamsey N (twoColorPoset (ℕ ⊕ FanPoset 2) (Finset (Fin n))) at hN
      rw [← isPosetRamsey₂_def] at hN
      exact hnot N n hN
  have hzero : posetRamsey₂ (ℕ ⊕ FanPoset 2) (Finset (Fin n)) = 0 := by
    rw [posetRamsey₂_def, posetRamsey_def, hempty, Nat.sInf_empty]
  rw [hzero, Nat.cast_zero] at hle
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hpos : 0 < (1 / 15 : ℝ) * ((n : ℝ) / Real.logb 2 (n : ℝ)) :=
    mul_pos (by norm_num) (div_pos (by positivity) (Real.logb_pos (by norm_num) hn1))
  linarith

end BenchmarkWitnesses

end Papers.arxiv_2110_07648
