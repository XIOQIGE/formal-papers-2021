module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asaf Cohen Antonir, Asaf Shapira, "Exact
   Limit Theorems for Restricted Integer Partitions", arXiv:2104.02692,
   https://arxiv.org/abs/2104.02692. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_02692.ExtremalSets
public import Papers.arxiv_2104_02692.PigeonholeBound

import PaperLib.Combinatorics.Enumerative.BinomialAsymptotics
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Exact Limit Theorem for Restricted Partitions of Given Upper Density

This module formalizes Section 3 (``) and the upper-density main theorem
(``, `\eqref{eqTheo1}`, `\eqref{eqTheo2}`) of *Exact Limit Theorems for Restricted
Integer Partitions* (`arXiv:2104.02692v1`) by Asaf Cohen and Asaf Shapira, establishing the optimal
constant $(\sqrt{6} \log 2) / \pi$ for
$\limsup_{n \to \infty} \log p_A(n) / \log p(\lfloor \beta n \rfloor)$ over sets
$A \subseteq \mathbb{N}$ of upper natural density $\beta \in (0, 1)$ and refuting Nathanson's
upper-density inverse question for $\beta \in (0, 2 / 3]$. All proofs use only standard Lean axioms.

## Main declarations

- `Papers.arxiv_2104_02692.le_limsup_log_restrictedCount_of_upperNaturalDensity`
  (`\eqref{eqTheo2}`),
  `Papers.arxiv_2104_02692.const_le_limsup_log_restrictedCount_of_upperNaturalDensity`.
- `Papers.arxiv_2104_02692.restrictedCount_tail_Icc_le_exp` (``).
- `Papers.arxiv_2104_02692.eventually_log_restrictedCount_upperExtremalSet_le`,
  `Papers.arxiv_2104_02692.limsup_log_restrictedCount_upperExtremalSet_le` (`\eqref{eqTheo1}`).
- `Papers.arxiv_2104_02692.exact_limit_theorem_upperDensity` (``),
  `Papers.arxiv_2104_02692.exists_upperDensity_limsup_lt_one`,
  `Papers.arxiv_2104_02692.upperBound_nonvacuity_witness`.

## Source correspondence

Corresponds to `main.tex` (``, ``):
- `\eqref{eqTheo2}` (l. 243; proof at l. 692):
  `Papers.arxiv_2104_02692.le_limsup_log_restrictedCount_of_upperNaturalDensity`,
  `Papers.arxiv_2104_02692.const_le_limsup_log_restrictedCount_of_upperNaturalDensity`.
- `` (Lemma 3.2, l. 707):
  `Papers.arxiv_2104_02692.restrictedCount_tail_Icc_le_exp`.
- `\eqref{eqTheo1}` (l. 239; proof at l. 771):
  `Papers.arxiv_2104_02692.eventually_log_restrictedCount_upperExtremalSet_le`,
  `Papers.arxiv_2104_02692.limsup_log_restrictedCount_upperExtremalSet_le`.
- `` (Theorem 1.2, l. 238) and Nathanson's upper-density question (l. 233–236):
  `Papers.arxiv_2104_02692.exact_limit_theorem_upperDensity`,
  `Papers.arxiv_2104_02692.exists_upperDensity_limsup_lt_one`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2104_02692

open Nat.Partition
open scoped BigOperators

/-! ### 1. Universal Lower Bound on the Upper Limit -/

section UniversalLowerBound

private lemma log_restrictedCount_le_log_card_partition (A : Set ℕ) (n : ℕ) :
    Real.log (restrictedCount A n : ℝ) ≤ Real.log (Fintype.card (Nat.Partition n) : ℝ) := by
  have hcard1 : 1 ≤ Fintype.card (Nat.Partition n) :=
    (by decide : 1 ≤ Fintype.card (Nat.Partition 0)).trans (card_partition_mono (Nat.zero_le n))
  rcases eq_or_ne (restrictedCount A n) 0 with h0 | hne
  · rw [h0, Nat.cast_zero, Real.log_zero]; exact Real.log_nonneg (by exact_mod_cast hcard1)
  · exact Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne))
      (Nat.cast_le.mpr (restrictedCount_le_card_partition A n))

/-- Sharp universal lower bound on the upper limit of
$\log p_A(n) / \log p(\lfloor \beta n \rfloor)$ for any subset $A \subseteq \mathbb{N}$ of positive
upper natural density $\beta > 0$:
$$\frac{\sqrt{6} \log 2}{\pi \sqrt{1 - \beta / 4}} \le
  \limsup_{n \to \infty} \frac{\log p_A(n)}{\log p(\lfloor \beta n \rfloor)}\;.$$ -/
theorem le_limsup_log_restrictedCount_of_upperNaturalDensity {A : Set ℕ} {β : ℝ}
    (hβ0 : 0 < β) (hdens : Dynamics.upperNaturalDensity A = β) :
    Real.sqrt 6 * Real.log 2 / (Real.pi * Real.sqrt (1 - β / 4)) ≤
      Filter.limsup
        (fun n : ℕ ↦ Real.log (restrictedCount A n : ℝ) /
          Real.log (Fintype.card (Nat.Partition ⌊β * (n : ℝ)⌋₊) : ℝ))
        Filter.atTop := by
  classical
  have hβ_le_one : β ≤ 1 := hdens ▸ Dynamics.upperNaturalDensity_le_one A
  obtain ⟨m, hm_mono, hm_pos, hm_tendsto⟩ :=
    Dynamics.exists_strictMono_pos_tendsto_upperNaturalDensity_Icc A
  rw [hdens] at hm_tendsto
  let Afin : ℕ → Finset ℕ := fun i ↦ (Finset.Icc 1 (m i)).filter (· ∈ A)
  have hAfin_card : ∀ i, (Afin i).card = Dynamics.prefixCardIcc A (m i) := fun i ↦
    (Dynamics.prefixCardIcc_eq_card_filter A (m i)).symm
  let βseq : ℕ → ℝ := fun i ↦ ((Afin i).card : ℝ) / (m i : ℝ)
  have hβseq_lim : Filter.Tendsto βseq Filter.atTop (nhds β) := by
    simpa only [βseq, hAfin_card] using hm_tendsto
  obtain ⟨r, hr_lim, hr_spec⟩ := exists_tendsto_zero_pigeonhole_lower_bound (half_pos hβ0)
  have hev_valid : ∀ᶠ i : ℕ in Filter.atTop, 2 ≤ (Afin i).card ∧ β / 2 ≤ βseq i := by
    filter_upwards [hβseq_lim.eventually (lt_mem_nhds (half_lt_self hβ0)),
      hm_mono.tendsto_atTop.eventually_ge_atTop ⌈4 / β⌉₊] with i hβi hmi
    refine ⟨?_, hβi.le⟩
    have h4 : 4 ≤ (m i : ℝ) * β :=
      (div_le_iff₀ hβ0).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr hmi))
    have hmul := (lt_div_iff₀ (Nat.cast_pos.mpr (hm_pos i))).mp hβi
    exact (Nat.cast_lt.mp (by linarith : (2 : ℝ) < ((Afin i).card : ℝ))).le
  let prop_i : ℕ → ℕ → Prop := fun i n ↦
    (βseq i) ^ 2 * (m i : ℝ) ^ 2 / 4 ≤ (n : ℝ) ∧
      (n : ℝ) ≤ βseq i * (1 - βseq i / 4) * (m i : ℝ) ^ 2 ∧
      1 ≤ restrictedCount (Afin i : Set ℕ) n ∧
      (2 * Real.log 2 - r n) * Real.sqrt (βseq i * (n : ℝ) / (1 - βseq i / 4)) ≤
        Real.log (restrictedCount (Afin i : Set ℕ) n : ℝ)
  let nseq : ℕ → ℕ := fun i ↦
    if h : ∃ n : ℕ, prop_i i n then Classical.choose h else i
  have hnseq_spec : ∀ᶠ i : ℕ in Filter.atTop, prop_i i (nseq i) := by
    filter_upwards [hev_valid] with i ⟨hcard_i, hβ_i⟩
    have hex : ∃ n : ℕ, prop_i i n :=
      hr_spec (m i) (hm_pos i) (Afin i)
        (fun x hx ↦ Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1)
        hcard_i hβ_i
    simp only [nseq, hex, ↓reduceDIte]; exact Classical.choose_spec hex
  have hnseq_atTop : Filter.Tendsto nseq Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop.mpr fun B ↦ ?_
    filter_upwards [hnseq_spec, hev_valid,
      hm_mono.tendsto_atTop.eventually_ge_atTop (⌈4 * Real.sqrt B / β⌉₊ + 1)] with
      i hpi ⟨_, hβ_i⟩ hmi
    have hbm : 4 * Real.sqrt B < (m i : ℝ) * β :=
      (div_lt_iff₀ hβ0).mp ((Nat.le_ceil _).trans_lt (by exact_mod_cast hmi))
    have hbm_ge : β / 2 * (m i : ℝ) ≤ βseq i * (m i : ℝ) :=
      mul_le_mul_of_nonneg_right hβ_i (Nat.cast_nonneg _)
    have hsq_B : (B : ℝ) ≤ (Real.sqrt B) ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg B)).symm.le
    have hlo := hpi.1
    exact_mod_cast (by nlinarith [Real.sqrt_nonneg B] : (B : ℝ) ≤ (nseq i : ℝ))
  let L : ℕ → ℝ := fun i ↦
    ((2 * Real.log 2 - r (nseq i)) / 2) * Real.sqrt ((βseq i / β) / (1 - βseq i / 4))
  have hL_lim : Filter.Tendsto L Filter.atTop (nhds (Real.log 2 / Real.sqrt (1 - β / 4))) := by
    have h1 : Filter.Tendsto (fun i ↦ (2 * Real.log 2 - r (nseq i)) / 2)
        Filter.atTop (nhds (Real.log 2)) := by
      simpa [Function.comp_def] using
        ((tendsto_const_nhds (x := 2 * Real.log 2)).sub (hr_lim.comp hnseq_atTop)).div_const 2
    have h2 : Filter.Tendsto (fun i ↦ Real.sqrt ((βseq i / β) / (1 - βseq i / 4)))
        Filter.atTop (nhds (Real.sqrt (1 / (1 - β / 4)))) := by
      refine (Real.continuous_sqrt.tendsto _).comp ?_
      have hnum : Filter.Tendsto (fun i ↦ βseq i / β) Filter.atTop (nhds 1) := by
        simpa [div_self hβ0.ne'] using hβseq_lim.div_const β
      exact hnum.div (tendsto_const_nhds.sub (hβseq_lim.div_const 4)) (by linarith)
    have hprod := h1.mul h2
    rwa [Real.sqrt_div zero_le_one, Real.sqrt_one, mul_one_div] at hprod
  have hsub : ∀ᶠ i : ℕ in Filter.atTop,
      2 * L i * Real.sqrt (β * (nseq i : ℝ)) ≤
        Real.log (restrictedCount A (nseq i) : ℝ) := by
    filter_upwards [hnseq_spec, hev_valid] with i hpi ⟨_, hβ_i⟩
    have hβseq_le : βseq i ≤ 1 := by
      dsimp only [βseq]
      rw [← Dynamics.prefixCardIcc_eq_card_filter]
      exact Dynamics.prefixCardIcc_div_le_one A (m i)
    have hlog_mono : Real.log (restrictedCount (Afin i : Set ℕ) (nseq i) : ℝ) ≤
        Real.log (restrictedCount A (nseq i) : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr hpi.2.2.1) (Nat.cast_le.mpr (restrictedCount_mono
        (fun x hx ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2) (nseq i)))
    have hident : 2 * L i * Real.sqrt (β * (nseq i : ℝ)) =
        (2 * Real.log 2 - r (nseq i)) *
          Real.sqrt (βseq i * (nseq i : ℝ) / (1 - βseq i / 4)) := by
      have hnn : 0 ≤ (βseq i / β) / (1 - βseq i / 4) :=
        div_nonneg (div_nonneg (by linarith) hβ0.le) (by linarith)
      calc 2 * L i * Real.sqrt (β * (nseq i : ℝ))
          = (2 * Real.log 2 - r (nseq i)) *
              (Real.sqrt ((βseq i / β) / (1 - βseq i / 4)) * Real.sqrt (β * (nseq i : ℝ))) := by
            dsimp only [L]; ring
        _ = (2 * Real.log 2 - r (nseq i)) *
              Real.sqrt (βseq i * (nseq i : ℝ) / (1 - βseq i / 4)) := by
            rw [← Real.sqrt_mul hnn]; congr 2; field_simp [hβ0.ne']
    exact (hident.trans_le hpi.2.2.2).trans hlog_mono
  have hmain := le_limsup_div_log_card_partition_floor_of_subseq hβ0
    (Filter.Eventually.of_forall (log_restrictedCount_le_log_card_partition A))
    hnseq_atTop hL_lim hsub
  exact (show Real.sqrt 6 * Real.log 2 / (Real.pi * Real.sqrt (1 - β / 4)) =
    Real.sqrt 6 / Real.pi * (Real.log 2 / Real.sqrt (1 - β / 4)) by ring).trans_le hmain

/-- Constant universal lower bound: every subset $A \subseteq \mathbb{N}$ of positive upper natural
density $\beta > 0$ satisfies
$$\frac{\sqrt{6} \log 2}{\pi} \le
  \limsup_{n \to \infty} \frac{\log p_A(n)}{\log p(\lfloor \beta n \rfloor)}\;.$$ -/
theorem const_le_limsup_log_restrictedCount_of_upperNaturalDensity {A : Set ℕ} {β : ℝ}
    (hβ0 : 0 < β) (hdens : Dynamics.upperNaturalDensity A = β) :
    Real.sqrt 6 * Real.log 2 / Real.pi ≤
      Filter.limsup
        (fun n : ℕ ↦ Real.log (restrictedCount A n : ℝ) /
          Real.log (Fintype.card (Nat.Partition ⌊β * (n : ℝ)⌋₊) : ℝ))
        Filter.atTop := by
  have hβ_le_one : β ≤ 1 := hdens ▸ Dynamics.upperNaturalDensity_le_one A
  have hsqrt_pos : 0 < Real.sqrt (1 - β / 4) := Real.sqrt_pos.mpr (by linarith)
  have hsqrt_le_one : Real.sqrt (1 - β / 4) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  exact (div_le_div_of_nonneg_left
    (mul_nonneg (Real.sqrt_nonneg 6) (Real.log_nonneg (by norm_num)))
    (mul_pos Real.pi_pos hsqrt_pos) (by nlinarith [Real.pi_pos])).trans
    (le_limsup_log_restrictedCount_of_upperNaturalDensity hβ0 hdens)

end UniversalLowerBound

/-! ### 2. Tail-Interval Partition Upper Bound -/

section TailIntervalUpperBound

private lemma binEntropy_ratio_le {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ((1 + t) * Real.log (1 + t) - t * Real.log t) / Real.sqrt t ≤ 2 * Real.log 2 := by
  rcases eq_or_lt_of_le ht1 with rfl | hlt
  · norm_num
  · let F : ℝ → ℝ := fun u ↦ ((1 + u) * Real.log (1 + u) - u * Real.log u) / Real.sqrt u
    let F' : ℝ → ℝ :=
      fun u ↦ ((u - 1) * Real.log (1 + u) - u * Real.log u) / (2 * u * Real.sqrt u)
    have hderiv : ∀ u : ℝ, 0 < u → HasDerivAt F (F' u) u := fun u hu ↦ by
      have hu1 : 0 < 1 + u := by linarith
      have hsu : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hu).ne'
      have hd1 : HasDerivAt (fun x ↦ 1 + x) 1 u := by simpa using (hasDerivAt_id u).const_add 1
      have hnum1 : HasDerivAt (fun x ↦ (1 + x) * Real.log (1 + x))
          (1 * Real.log (1 + u) + (1 + u) * (1 / (1 + u))) u := hd1.mul (hd1.log hu1.ne')
      have hnum2 : HasDerivAt (fun x ↦ x * Real.log x)
          (1 * Real.log u + u * (1 / u)) u :=
        (hasDerivAt_id u).mul ((hasDerivAt_id u).log hu.ne')
      have hnum : HasDerivAt (fun x ↦ (1 + x) * Real.log (1 + x) - x * Real.log x)
          ((1 * Real.log (1 + u) + (1 + u) * (1 / (1 + u))) -
            (1 * Real.log u + u * (1 / u))) u := hnum1.sub hnum2
      refine (hnum.div (Real.hasDerivAt_sqrt hu.ne') hsu).congr_deriv ?_
      dsimp only [F']
      have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu.le
      field_simp [hu.ne', hu1.ne', hsu]; rw [hsq]; ring
    have hcont : ContinuousOn F (Set.Icc t 1) := fun u hu ↦
      (hderiv u (ht0.trans_le hu.1)).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hc_eq⟩ :=
      exists_hasDerivAt_eq_slope F F' hlt hcont fun u hu ↦ hderiv u (ht0.trans hu.1)
    have hc_pos : 0 < c := ht0.trans hc.1
    have hlog1 : Real.log (1 + c) ≤ c := by
      linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + c)]
    have hlog2 : 1 - c ≤ -Real.log c := by linarith [Real.log_le_sub_one_of_pos hc_pos]
    have hmul1 : (1 - c) * Real.log (1 + c) ≤ c * (1 - c) := by nlinarith [hc.2]
    have hmul2 : c * (1 - c) ≤ -c * Real.log c := by nlinarith
    have hF'_nonneg : 0 ≤ F' c := div_nonneg (by linarith) (by positivity)
    rw [hc_eq, div_nonneg_iff] at hF'_nonneg
    exact (by rcases hF'_nonneg with ⟨hnum, _⟩ | ⟨_, hden⟩ <;> linarith : F t ≤ F 1).trans_eq
      (by dsimp only [F]; norm_num)

private lemma mul_binEntropy_div_add_le_of_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : x ≤ y) :
    (x + y) * Real.binEntropy (x / (x + y)) ≤ 2 * Real.log 2 * Real.sqrt (x * y) := by
  have ht0 : 0 < x / y := _root_.div_pos hx hy
  have ht1 : x / y ≤ 1 := (div_le_one hy).mpr hxy
  have hxy_pos : 0 < x + y := add_pos hx hy
  have h1t_pos : 0 < 1 + x / y := by linarith
  have hratio1 : x / (x + y) = (x / y) / (1 + x / y) := by
    field_simp [hy.ne', hxy_pos.ne', h1t_pos.ne']; ring
  have hratio2 : 1 - (x / y) / (1 + x / y) = 1 / (1 + x / y) := by
    field_simp [h1t_pos.ne']; ring
  have hent_eq : (x + y) * Real.binEntropy (x / (x + y)) =
      y * ((1 + x / y) * Real.log (1 + x / y) - (x / y) * Real.log (x / y)) := by
    have hx_eq : x + y = y * (1 + x / y) := by field_simp [hy.ne']; ring
    rw [hratio1, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
    dsimp only
    rw [hratio2, Real.log_div ht0.ne' h1t_pos.ne', Real.log_div one_ne_zero h1t_pos.ne',
      Real.log_one, hx_eq]
    field_simp [h1t_pos.ne']; ring
  have hbound := mul_le_mul_of_nonneg_left (binEntropy_ratio_le ht0 ht1)
    (mul_nonneg hy.le (Real.sqrt_nonneg (x / y)))
  have hst : Real.sqrt (x / y) ≠ 0 := (Real.sqrt_pos.mpr ht0).ne'
  have hlhs : y * Real.sqrt (x / y) *
      (((1 + x / y) * Real.log (1 + x / y) - (x / y) * Real.log (x / y)) / Real.sqrt (x / y)) =
      y * ((1 + x / y) * Real.log (1 + x / y) - (x / y) * Real.log (x / y)) := by field_simp [hst]
  have hrhs : y * Real.sqrt (x / y) * (2 * Real.log 2) =
      2 * Real.log 2 * Real.sqrt (x * y) := by
    have hsq_y : y * Real.sqrt (x / y) = Real.sqrt (x * y) := by
      calc y * Real.sqrt (x / y) = Real.sqrt (y ^ 2) * Real.sqrt (x / y) := by
            rw [Real.sqrt_sq hy.le]
        _ = Real.sqrt (y ^ 2 * (x / y)) := (Real.sqrt_mul (sq_nonneg y) (x / y)).symm
        _ = Real.sqrt (x * y) := by congr 1; field_simp [hy.ne']
    rw [hsq_y]; ring
  rw [hent_eq]; linarith

private lemma mul_binEntropy_div_add_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (x + y) * Real.binEntropy (x / (x + y)) ≤ 2 * Real.log 2 * Real.sqrt (x * y) := by
  rcases le_or_gt x y with hxy | hyx
  · exact mul_binEntropy_div_add_le_of_le hx hy hxy
  · have h1 : 1 - y / (y + x) = x / (x + y) := by
      field_simp [(add_pos hx hy).ne', (add_pos hy hx).ne']; ring
    rw [← h1, Real.binEntropy_one_sub, add_comm x y, mul_comm x y]
    exact mul_binEntropy_div_add_le_of_le hy hx hyx.le

/-- Upper bound for partitions of $m$ into parts in the upper tail interval
$[\lceil (1 - \beta) n + 1 \rceil_+, n]$: for every $0 < \beta < 1$ and all $n, m \in \mathbb{N}$,
$$p_{[\lceil (1 - \beta) n + 1 \rceil_+, n]}(m) \le
  \exp\Bigl(2 \log 2 \sqrt{\frac{\beta}{1 - \beta} m}\Bigr)\;.$$ -/
theorem restrictedCount_tail_Icc_le_exp {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (n m : ℕ) :
    (restrictedCount (Set.Icc ⌈(1 - β) * (n : ℝ) + 1⌉₊ n) m : ℝ) ≤
      Real.exp (2 * Real.log 2 * Real.sqrt (β / (1 - β) * (m : ℝ))) := by
  classical
  have h1mβ : 0 < 1 - β := sub_pos.mpr hβ1
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  let L : ℕ := ⌈(1 - β) * (n : ℝ) + 1⌉₊
  rcases lt_or_ge n L with hnL | hLn
  · have hemp : Set.Icc L n = ∅ := Set.Icc_eq_empty hnL.not_ge
    change (restrictedCount (Set.Icc L n) m : ℝ) ≤ _
    simp only [hemp, restrictedCount_empty, hm0, ↓reduceIte, Nat.cast_zero]
    exact (Real.exp_pos _).le
  · have hL_pos : 1 ≤ L := Nat.ceil_pos.mpr (by positivity)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (hL_pos.trans hLn)
    let S : Finset ℕ := Finset.Icc L n
    let B : ℕ := S.card
    have hB_pos_nat : 1 ≤ B := by dsimp only [B, S]; rw [Nat.card_Icc]; omega
    have hB_le : (B : ℝ) ≤ β * (n : ℝ) := by
      have hceil := Nat.le_ceil ((1 - β) * (n : ℝ) + 1)
      rw [show (B : ℝ) = (n : ℝ) + 1 - (L : ℝ) by
        rw [show B = n + 1 - L from Nat.card_Icc L n,
          Nat.cast_sub (hLn.trans (Nat.le_succ n)), Nat.cast_succ]]
      dsimp only [L]; linarith
    let K : ℕ := ⌊(m : ℝ) / ((1 - β) * (n : ℝ))⌋₊
    have hparts_le_K : ∀ p : Nat.Partition m, (∀ a ∈ p.parts, a ∈ Set.Icc L n) →
        p.parts.card ≤ K := fun p hp ↦ by
      refine Nat.le_floor ((le_div_iff₀ (mul_pos h1mβ hn_pos)).mpr ?_)
      have hcast : (p.parts.card : ℝ) * (L : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast (by
          simpa [p.parts_sum] using p.parts.card_nsmul_le_sum fun a ha ↦ (hp a ha).1 :
          p.parts.card * L ≤ m)
      have hL_ge : (1 - β) * (n : ℝ) ≤ (L : ℝ) := by
        dsimp only [L]; linarith [Nat.le_ceil ((1 - β) * (n : ℝ) + 1)]
      exact (mul_le_mul_of_nonneg_left hL_ge (Nat.cast_nonneg _)).trans hcast
    rcases eq_or_ne K 0 with hK0 | hK_ne
    · have hzero : restrictedCount (Set.Icc L n) m = 0 := by
        rw [restrictedCount_def, Set.ncard_eq_zero]
        ext p; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hp
        have hc0 := Nat.eq_zero_of_le_zero (hK0 ▸ hparts_le_K p hp)
        exact hm0 (by simpa [Multiset.card_eq_zero.mp hc0] using p.parts_sum.symm)
      change (restrictedCount (Set.Icc L n) m : ℝ) ≤ _
      rw [hzero, Nat.cast_zero]; exact (Real.exp_pos _).le
    · have hK_pos_nat : 1 ≤ K := Nat.pos_of_ne_zero hK_ne
      have hrc_le_choose : restrictedCount (Set.Icc L n) m ≤ (K + B).choose B := by
        let e : Fin B ≃ S := S.equivFin.symm
        let P : Set (Nat.Partition m) := {p : Nat.Partition m | ∀ a ∈ p.parts, a ∈ Set.Icc L n}
        let enc : Nat.Partition m → (Fin (B + 1) → ℕ) := fun p ↦
          Fin.snoc (fun i : Fin B ↦ p.parts.count (e i).1) (K - p.parts.card)
        have hmaps : enc '' P ⊆ {x : Fin (B + 1) → ℕ | ∑ j, x j = K} := by
          rintro _ ⟨p, hp, rfl⟩
          have hsub : p.parts.toFinset ⊆ S := fun a ha ↦
            Finset.mem_Icc.mpr (hp a (Multiset.mem_toFinset.mp ha))
          have hsum_B : ∑ i : Fin B, p.parts.count (e i).1 = p.parts.card := by
            rw [Fintype.sum_equiv e _ (fun a : S ↦ p.parts.count a.1) fun _ ↦ rfl,
              Finset.sum_coe_sort S (fun a ↦ p.parts.count a),
              ← Finset.sum_subset hsub fun a _ ha ↦
                Multiset.count_eq_zero.mpr (Multiset.mem_toFinset.not.mp ha),
              Multiset.toFinset_sum_count_eq]
          change ∑ j : Fin (B + 1), enc p j = K
          dsimp only [enc]; rw [Fin.sum_univ_castSucc]
          simp only [Fin.snoc_castSucc, Fin.snoc_last]
          rw [hsum_B, Nat.add_sub_of_le (hparts_le_K p hp)]
        have hinj : Set.InjOn enc P := by
          intro p₁ hp₁ p₂ hp₂ hEq
          refine Nat.Partition.ext (Multiset.ext.mpr fun a ↦ ?_)
          by_cases ha : a ∈ S
          · obtain ⟨i, hi⟩ := e.surjective ⟨a, ha⟩
            have h := congrFun hEq (Fin.castSucc i)
            dsimp only [enc] at h; simp only [Fin.snoc_castSucc] at h
            simpa [congrArg Subtype.val hi] using h
          · have ha_not : a ∉ Set.Icc L n := fun h ↦ ha (Finset.mem_Icc.mpr h)
            rw [Multiset.count_eq_zero.mpr fun h ↦ ha_not (hp₁ a h),
              Multiset.count_eq_zero.mpr fun h ↦ ha_not (hp₂ a h)]
        have hfin_comp : {x : Fin (B + 1) → ℕ | ∑ j, x j = K}.Finite :=
          (Set.Finite.pi fun _ : Fin (B + 1) ↦ Set.finite_Iic K).subset fun x hx j _ ↦
            (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans_eq hx
        rw [restrictedCount_def, ← hinj.ncard_image]
        exact (Set.ncard_le_ncard hmaps hfin_comp).trans_eq
          (by simpa using ncard_weakCompositions_fin (Nat.succ_pos B) K)
      have hK_le : (K : ℝ) ≤ (m : ℝ) / ((1 - β) * (n : ℝ)) := Nat.floor_le (by positivity)
      have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB_pos_nat
      have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos_nat
      have hprod_le : (B : ℝ) * (K : ℝ) ≤ β / (1 - β) * (m : ℝ) :=
        (mul_le_mul hB_le hK_le hK_pos.le (by positivity)).trans_eq
          (by field_simp [h1mβ.ne', hn_pos.ne'])
      have hexp_le :
          (((K + B : ℕ) : ℝ) * Real.binEntropy ((B : ℝ) / ((K + B : ℕ) : ℝ))) ≤
            2 * Real.log 2 * Real.sqrt (β / (1 - β) * (m : ℝ)) := by
        rw [Nat.cast_add, add_comm (K : ℝ) (B : ℝ)]
        exact (mul_binEntropy_div_add_le hB_pos hK_pos).trans (mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt hprod_le) (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))))
      change (restrictedCount (Set.Icc L n) m : ℝ) ≤ _
      exact (Nat.cast_le.mpr hrc_le_choose).trans
        ((Real.choose_le_exp_mul_binEntropy (by omega) (Nat.le_add_left B K)).trans
          (Real.exp_le_exp.mpr hexp_le))

end TailIntervalUpperBound

/-! ### 3. Extremal Construction Upper Bound -/

section ExtremalConstructionUpperBound

private lemma tendsto_log_succ_div_fourthRoot_nat :
    Filter.Tendsto
      (fun m : ℕ ↦ Real.log ((m : ℝ) + 1) / Real.sqrt (Real.sqrt (m : ℝ)))
      Filter.atTop (nhds 0) := by
  let u : ℕ → ℝ := fun m ↦ Real.sqrt (Real.sqrt (m : ℝ))
  have hu_atTop : Filter.Tendsto u Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have h2u_atTop : Filter.Tendsto (fun m : ℕ ↦ 2 * u m) Filter.atTop Filter.atTop :=
    hu_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
  have hbase : Filter.Tendsto (fun x : ℝ ↦ Real.log x / x) Filter.atTop (nhds 0) := by
    simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hmaj : Filter.Tendsto (fun m : ℕ ↦ 8 * (Real.log (2 * u m) / (2 * u m)))
      Filter.atTop (nhds 0) := by simpa using (hbase.comp h2u_atTop).const_mul 8
  refine squeeze_zero' ?_ ?_ hmaj
  · filter_upwards [Filter.eventually_ge_atTop 1] with m _
    exact div_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) m]))
      (Real.sqrt_nonneg _)
  · filter_upwards [Filter.eventually_ge_atTop 1] with m hm1
    have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have hu_pos : 0 < u m := by dsimp only [u]; positivity
    have hu4 : (u m) ^ 4 = (m : ℝ) := by
      dsimp only [u]
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
        Real.sq_sqrt (Nat.cast_nonneg m)]
    have hm1_le : (m : ℝ) + 1 ≤ (2 * u m) ^ 4 := by rw [mul_pow, hu4]; linarith
    have hlog_le : Real.log ((m : ℝ) + 1) ≤ 4 * Real.log (2 * u m) :=
      (Real.log_le_log (by positivity) hm1_le).trans_eq (by rw [Real.log_pow, Nat.cast_ofNat])
    exact (div_le_div_of_nonneg_right hlog_le hu_pos.le).trans_eq
      (by field_simp [hu_pos.ne']; ring)

private lemma mul_pow_eq_exp_one_add_mul_log {x : ℝ} (hx : 0 < x) (a : ℕ) (y : ℝ) :
    x * (x ^ a * Real.exp y) = Real.exp ((1 + (a : ℝ)) * Real.log x + y) := by
  have hxa : x ^ a = Real.exp ((a : ℝ) * Real.log x) := by
    rw [← Real.rpow_natCast x a, Real.rpow_def_of_pos hx, mul_comm]
  conv_lhs => arg 1; rw [← Real.exp_log hx]
  rw [hxa, ← Real.exp_add, ← Real.exp_add]
  congr 1; ring

private lemma mul_pow_pow_eq_exp_mul_log {x : ℝ} (hx : 0 < x) (a b : ℕ) :
    x * (x ^ a * x ^ b) = Real.exp ((1 + (a : ℝ) + (b : ℝ)) * Real.log x) := by
  have hxb : x ^ b = Real.exp ((b : ℝ) * Real.log x) := by
    rw [← Real.rpow_natCast x b, Real.rpow_def_of_pos hx, mul_comm]
  rw [hxb, mul_pow_eq_exp_one_add_mul_log hx a]; congr 1; ring

private lemma tendsto_upperExtremal_err {β : ℝ} (hβ0 : 0 < β) (Cβ : ℝ) :
    Filter.Tendsto
      (fun m : ℕ ↦ if m = 0 then (0 : ℝ) else
        (Cβ + Real.logb 2 (m : ℝ)) * Real.log ((m : ℝ) + 1) / Real.sqrt (β * (m : ℝ)))
      Filter.atTop (nhds 0) := by
  let u : ℕ → ℝ := fun m ↦ Real.sqrt (Real.sqrt (m : ℝ))
  have hu_inv : Filter.Tendsto (fun m : ℕ ↦ Cβ / u m) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
  have hlogb_u : Filter.Tendsto (fun m : ℕ ↦ Real.logb 2 (m : ℝ) / u m) Filter.atTop (nhds 0) := by
    refine squeeze_zero'
      (Filter.eventually_ge_atTop 1 |>.mono fun m hm1 ↦
        div_nonneg (Real.logb_nonneg (by norm_num) (by exact_mod_cast hm1)) (Real.sqrt_nonneg _))
      (Filter.eventually_ge_atTop 1 |>.mono fun m hm1 ↦ ?_)
      (by simpa using tendsto_log_succ_div_fourthRoot_nat.div_const (Real.log 2))
    have hlog_le :=
      Real.log_le_log (Nat.cast_pos.mpr hm1) (by linarith : (m : ℝ) ≤ (m : ℝ) + 1)
    rw [← Real.log_div_log, div_right_comm]
    exact div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right hlog_le (Real.sqrt_nonneg _)) (Real.log_nonneg (by norm_num))
  have hprod := ((hu_inv.add hlogb_u).mul tendsto_log_succ_div_fourthRoot_nat).div_const
    (Real.sqrt β)
  simp only [add_zero, mul_zero, zero_div] at hprod
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with m hm1
  have hm0 : m ≠ 0 := by omega
  have hu_ne : u m ≠ 0 := by dsimp only [u]; positivity
  have hsβ : Real.sqrt β ≠ 0 := (Real.sqrt_pos.mpr hβ0).ne'
  have hu2 : (u m) ^ 2 = Real.sqrt (m : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
  change ((Cβ / u m + Real.logb 2 (m : ℝ) / u m) * (Real.log ((m : ℝ) + 1) / u m)) /
    Real.sqrt β = _
  simp only [hm0, ↓reduceIte, Real.sqrt_mul hβ0.le]
  field_simp [hu_ne, hsβ]; rw [← hu2]; ring

private lemma restrictedCount_biUnion_upperExtremalBlock_le {β : ℝ} (hβ1 : β < 1)
    (t k m : ℕ) (hkm : k ≤ m) :
    (restrictedCount (⋃ r ∈ Finset.range (t + 1), upperExtremalBlock β r) k : ℝ) ≤
      ((m : ℝ) + 1) ^ upperExtremalScale β t := by
  have hfin : ((⋃ r ∈ Finset.range (t + 1), upperExtremalBlock β r) \ {0}).Finite :=
    (Set.finite_Icc 1 (upperExtremalScale β t)).subset
      (Set.sdiff_subset.trans (biUnion_upperExtremalBlock_subset_Icc hβ1 t))
  have hnc : ((⋃ r ∈ Finset.range (t + 1), upperExtremalBlock β r) \ {0}).ncard ≤
      upperExtremalScale β t :=
    (Set.ncard_le_ncard Set.sdiff_subset
      ((Set.finite_Icc 1 _).subset (biUnion_upperExtremalBlock_subset_Icc hβ1 t))).trans
      (ncard_biUnion_upperExtremalBlock_le hβ1 t)
  exact_mod_cast (restrictedCount_le_pow_ncard hfin k).trans
    ((Nat.pow_le_pow_left (Nat.add_le_add_right hkm 1) _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos m) hnc))

private lemma sum_restrictedCount_mul_le {β : ℝ} (B : Set ℕ) (t m : ℕ) {U : ℝ}
    (hB : ∀ k ≤ m, (restrictedCount B k : ℝ) ≤ ((m : ℝ) + 1) ^ upperExtremalScale β t)
    (hU : ∀ k ≤ m, (restrictedCount (upperExtremalBlock β (t + 1)) (m - k) : ℝ) ≤ U) :
    ((∑ k ∈ Finset.range (m + 1),
      restrictedCount B k * restrictedCount (upperExtremalBlock β (t + 1)) (m - k) : ℕ) : ℝ) ≤
      ((m : ℝ) + 1) * (((m : ℝ) + 1) ^ upperExtremalScale β t * U) := by
  push_cast
  refine (Finset.sum_le_sum fun k hk ↦ ?_).trans_eq
    (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one])
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  exact mul_le_mul (hB k hkm) (hU k hkm) (Nat.cast_nonneg _) (by positivity)

private lemma restrictedCount_upperExtremalSet_le_exp_of_lt_ceil {β : ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) {q m : ℕ} (hi_ltm : upperExtremalScale β (q + 1) < m)
    (hcase : m < ⌈(1 - β) * (upperExtremalScale β (q + 2) : ℝ) + 1⌉₊)
    (hgap : upperExtremalScale β q < ⌈(1 - β) * (upperExtremalScale β (q + 1) : ℝ) + 1⌉₊) :
    (restrictedCount (upperExtremalSet β) m : ℝ) ≤
      Real.exp (((1 + 1 / (1 - β) + Real.logb 2 (1 / (1 - β))) + Real.logb 2 (m : ℝ)) *
        Real.log ((m : ℝ) + 1) + 2 * Real.log 2 * Real.sqrt (β / (1 - β) * (m : ℝ))) := by
  have h1mβ : 0 < 1 - β := sub_pos.mpr hβ1
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  let Bq : Set ℕ := ⋃ t ∈ Finset.range (q + 1), upperExtremalBlock β t
  have hinter : upperExtremalSet β ∩ Set.Icc 1 m = Bq ∪ upperExtremalBlock β (q + 1) := by
    simpa only [Bq] using upperExtremalSet_inter_Icc_of_lt_ceil hβ1 hi_ltm.le hcase
  have hdisj : Disjoint (Bq \ {0}) (upperExtremalBlock β (q + 1) \ {0}) :=
    (disjoint_biUnion_upperExtremalBlock_of_lt_ceil hβ1 hgap).mono
      Set.sdiff_subset Set.sdiff_subset
  have hconv : restrictedCount (upperExtremalSet β) m = ∑ k ∈ Finset.range (m + 1),
      restrictedCount Bq k * restrictedCount (upperExtremalBlock β (q + 1)) (m - k) := by
    rw [← restrictedCount_inter_Icc, hinter, restrictedCount_union_eq_sum hdisj]
  have hfq_le_logb : (upperExtremalScale β q : ℝ) ≤ Real.logb 2 (m : ℝ) := by
    have hpow_lt : (2 : ℝ) ^ upperExtremalScale β q < (m : ℝ) := by
      exact_mod_cast (show 2 ^ upperExtremalScale β q < m by
        simpa only [upperExtremalScale_succ] using hi_ltm)
    exact (by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] :
      (upperExtremalScale β q : ℝ) = Real.logb 2 ((2 : ℝ) ^ upperExtremalScale β q)).trans_le
      (Real.logb_le_logb_of_le (by norm_num) (by positivity) hpow_lt.le)
  have hsum_real : (restrictedCount (upperExtremalSet β) m : ℝ) ≤
      ((m : ℝ) + 1) * (((m : ℝ) + 1) ^ upperExtremalScale β q *
        Real.exp (2 * Real.log 2 * Real.sqrt (β / (1 - β) * (m : ℝ)))) := by
    rw [hconv]
    refine sum_restrictedCount_mul_le Bq q m
      (fun k ↦ restrictedCount_biUnion_upperExtremalBlock_le hβ1 q k m) fun k _ ↦ ?_
    rw [upperExtremalBlock_def]
    refine (restrictedCount_tail_Icc_le_exp hβ0 hβ1 _ (m - k)).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_)
        (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))))
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le m k)) (by positivity)
  rw [mul_pow_eq_exp_one_add_mul_log (by positivity) (upperExtremalScale β q)] at hsum_real
  refine hsum_real.trans (Real.exp_le_exp.mpr ?_)
  have hlogb_1mβ : 0 ≤ Real.logb 2 (1 / (1 - β)) :=
    Real.logb_nonneg (by norm_num) (one_le_one_div h1mβ (by linarith))
  nlinarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ (m : ℝ) + 1),
    show 0 ≤ 1 / (1 - β) by positivity]

/-- Quantitative pointwise upper bound on $\log p_{\mathrm{upperExtremalSet}(\beta)}(m)$: for every
$0 < \beta < 1$, there exists $r : \mathbb{N} \to \mathbb{R}$ with $r(m) \to 0$ as $m \to \infty$
such that eventually
$$\log p_{\mathrm{upperExtremalSet}(\beta)}(m) \le
  \Bigl(\frac{2 \log 2}{\sqrt{1 - \beta}} + r(m)\Bigr) \sqrt{\beta m}\;.$$ -/
theorem eventually_log_restrictedCount_upperExtremalSet_le {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ r : ℕ → ℝ, Filter.Tendsto r Filter.atTop (nhds 0) ∧
      ∀ᶠ m : ℕ in Filter.atTop,
        Real.log (restrictedCount (upperExtremalSet β) m : ℝ) ≤
          (2 * (Real.log 2 / Real.sqrt (1 - β)) + r m) * Real.sqrt (β * (m : ℝ)) := by
  have h1mβ : 0 < 1 - β := sub_pos.mpr hβ1
  let Cβ : ℝ := 1 + 1 / (1 - β) + Real.logb 2 (1 / (1 - β))
  let r : ℕ → ℝ := fun m ↦
    if m = 0 then 0 else
      (Cβ + Real.logb 2 (m : ℝ)) * Real.log ((m : ℝ) + 1) / Real.sqrt (β * (m : ℝ))
  refine ⟨r, tendsto_upperExtremal_err hβ0 Cβ, ?_⟩
  have hmono := strictMono_upperExtremalScale β
  obtain ⟨I₀, hI₀⟩ := Filter.eventually_atTop.mp (eventually_upperExtremalScale_lt_ceil_succ hβ1)
  refine Filter.eventually_atTop.mpr ⟨max 2 (upperExtremalScale β (I₀ + 1) + 1), fun m hm_ge ↦ ?_⟩
  have hm2 : 2 ≤ m := (le_max_left _ _).trans hm_ge
  have hm_scale : upperExtremalScale β (I₀ + 1) + 1 ≤ m := (le_max_right _ _).trans hm_ge
  have hm0 : m ≠ 0 := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hex : ∃ j : ℕ, m ≤ upperExtremalScale β j := ⟨m, hmono.id_le m⟩
  classical
  let j := Nat.find hex
  have hj_spec : m ≤ upperExtremalScale β j := Nat.find_spec hex
  have hj_ge : I₀ + 2 ≤ j := by
    by_contra hlt; have := hmono.monotone (by omega : j ≤ I₀ + 1); omega
  let i : ℕ := j - 1
  have hi_ge : I₀ + 1 ≤ i := by omega
  rw [show j = i + 1 by omega] at hj_spec
  have hi_ltm : upperExtremalScale β i < m := by
    by_contra hge; exact Nat.find_min hex (by omega : i < j) (Nat.le_of_not_gt hge)
  have hlogb_1mβ : 0 ≤ Real.logb 2 (1 / (1 - β)) :=
    Real.logb_nonneg (by norm_num) (one_le_one_div h1mβ (by linarith))
  have hrc_exp : (restrictedCount (upperExtremalSet β) m : ℝ) ≤
      Real.exp ((Cβ + Real.logb 2 (m : ℝ)) * Real.log ((m : ℝ) + 1) +
        2 * Real.log 2 * Real.sqrt (β / (1 - β) * (m : ℝ))) := by
    by_cases hcase : m < ⌈(1 - β) * (upperExtremalScale β (i + 1) : ℝ) + 1⌉₊
    · obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ i)
      rw [hq] at hi_ltm hcase hi_ge
      exact restrictedCount_upperExtremalSet_le_exp_of_lt_ceil hβ0 hβ1 hi_ltm hcase
        (hI₀ q (by omega))
    · let L_next : ℕ := ⌈(1 - β) * (upperExtremalScale β (i + 1) : ℝ) + 1⌉₊
      have hge_ceil : L_next ≤ m := Nat.le_of_not_gt hcase
      let Bi : Set ℕ := ⋃ t ∈ Finset.range (i + 1), upperExtremalBlock β t
      have hconv_le : restrictedCount (upperExtremalSet β) m ≤
          ∑ k ∈ Finset.range (m + 1),
            restrictedCount Bi k * restrictedCount (upperExtremalBlock β (i + 1)) (m - k) := by
        have hinter := upperExtremalSet_inter_Icc_of_le_scale hβ1 hi_ltm.le hj_spec
          (hI₀ (i + 1) (by omega))
        have hdisj : Disjoint (Bi \ {0}) (upperExtremalBlock β (i + 1) \ {0}) :=
          (disjoint_biUnion_upperExtremalBlock_of_lt_ceil hβ1 (hI₀ i (by omega))).mono
            Set.sdiff_subset Set.sdiff_subset
        rw [← restrictedCount_inter_Icc, ← restrictedCount_union_eq_sum hdisj]
        exact restrictedCount_mono
          (hinter ▸ Set.union_subset_union_right Bi Set.inter_subset_left) m
      have hL_ge : (1 - β) * (upperExtremalScale β (i + 1) : ℝ) + 1 ≤ (L_next : ℝ) :=
        Nat.le_ceil _
      have hfi_le_logb :
          (upperExtremalScale β i : ℝ) ≤ Real.logb 2 (1 / (1 - β)) + Real.logb 2 (m : ℝ) := by
        have hpow_le : (2 : ℝ) ^ upperExtremalScale β i ≤ (1 / (1 - β)) * (m : ℝ) := by
          have hf_succ : (upperExtremalScale β (i + 1) : ℝ) = (2 : ℝ) ^ upperExtremalScale β i := by
            exact_mod_cast upperExtremalScale_succ β i
          have hm_ge_ceil : (L_next : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hge_ceil
          rw [hf_succ] at hL_ge
          rw [one_div_mul_eq_div, le_div_iff₀ h1mβ]; linarith
        rw [← Real.logb_mul (by positivity) hm_pos.ne']
        exact (by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] :
          (upperExtremalScale β i : ℝ) = Real.logb 2 ((2 : ℝ) ^ upperExtremalScale β i)).trans_le
          (Real.logb_le_logb_of_le (by norm_num) (by positivity) hpow_le)
      have hL_next_pos : 1 ≤ L_next := Nat.ceil_pos.mpr (by positivity)
      have hdiv_le : ∀ s ≤ m, (s / L_next : ℕ) ≤ ⌊1 / (1 - β)⌋₊ := fun s hsm ↦ by
        refine Nat.le_floor ((le_div_iff₀ h1mβ).mpr ?_)
        have hmul_real : ((s / L_next : ℕ) : ℝ) * (L_next : ℝ) ≤
            (upperExtremalScale β (i + 1) : ℝ) := by
          exact_mod_cast ((Nat.div_mul_le_self s L_next).trans hsm).trans hj_spec
        have hf_pos : (0 : ℝ) < (upperExtremalScale β (i + 1) : ℝ) :=
          Nat.cast_pos.mpr (Nat.zero_lt_of_lt (two_le_upperExtremalScale hβ0 hβ1 (i + 1)))
        have h1 := (mul_le_mul_of_nonneg_left (by linarith :
          (1 - β) * (upperExtremalScale β (i + 1) : ℝ) ≤ (L_next : ℝ))
          (Nat.cast_nonneg _)).trans hmul_real
        exact le_of_mul_le_mul_right (by linarith :
          (((s / L_next : ℕ) : ℝ) * (1 - β)) * (upperExtremalScale β (i + 1) : ℝ) ≤
            1 * (upperExtremalScale β (i + 1) : ℝ)) hf_pos
      have hsum_real : (restrictedCount (upperExtremalSet β) m : ℝ) ≤
          ((m : ℝ) + 1) * (((m : ℝ) + 1) ^ upperExtremalScale β i *
            ((m : ℝ) + 1) ^ ⌊1 / (1 - β)⌋₊) := by
        refine (Nat.cast_le.mpr hconv_le).trans (sum_restrictedCount_mul_le Bi i m
          (fun k ↦ restrictedCount_biUnion_upperExtremalBlock_le hβ1 i k m) fun k _ ↦ ?_)
        have hblk_lb : ∀ a ∈ upperExtremalBlock β (i + 1) \ {0}, L_next ≤ a :=
          fun a ha ↦ (mem_upperExtremalBlock_iff.mp ha.1).1
        exact_mod_cast (restrictedCount_le_pow_div hL_next_pos hblk_lb (n := m - k)).trans
          ((Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.sub_le m k) 1) _).trans
            (Nat.pow_le_pow_right (Nat.succ_pos m) (hdiv_le (m - k) (Nat.sub_le m k))))
      rw [mul_pow_pow_eq_exp_mul_log (by positivity) (upperExtremalScale β i) ⌊1 / (1 - β)⌋₊]
        at hsum_real
      refine hsum_real.trans (Real.exp_le_exp.mpr ?_)
      have hfl_le : (⌊1 / (1 - β)⌋₊ : ℝ) ≤ 1 / (1 - β) := Nat.floor_le (by positivity)
      have hlog_m1 : 0 ≤ Real.log ((m : ℝ) + 1) := Real.log_nonneg (by linarith)
      have hsqrt_nn : 0 ≤ 2 * Real.log 2 * Real.sqrt (β / (1 - β) * (m : ℝ)) := by positivity
      dsimp only [Cβ]; nlinarith
  have hrhs_eq : (Cβ + Real.logb 2 (m : ℝ)) * Real.log ((m : ℝ) + 1) +
      2 * Real.log 2 * Real.sqrt (β / (1 - β) * (m : ℝ)) =
      (2 * (Real.log 2 / Real.sqrt (1 - β)) + r m) * Real.sqrt (β * (m : ℝ)) := by
    have hbm_ne : Real.sqrt (β * (m : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hs1mβ : Real.sqrt (1 - β) ≠ 0 := (Real.sqrt_pos.mpr h1mβ).ne'
    have hsq_split : Real.sqrt (β / (1 - β) * (m : ℝ)) =
        Real.sqrt (β * (m : ℝ)) / Real.sqrt (1 - β) := by
      rw [show β / (1 - β) * (m : ℝ) = (β * (m : ℝ)) / (1 - β) by ring,
        Real.sqrt_div (by positivity)]
    simp only [r, hm0, ↓reduceIte, hsq_split]
    field_simp [hbm_ne, hs1mβ]; ring
  rw [← hrhs_eq]
  rcases eq_or_ne (restrictedCount (upperExtremalSet β) m) 0 with hrc0 | hrc_ne
  · rw [hrc0, Nat.cast_zero, Real.log_zero]
    have hlogb_m : 0 ≤ Real.logb 2 (m : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ m))
    have hCβ_pos : 0 ≤ Cβ := by dsimp only [Cβ]; positivity
    exact add_nonneg (mul_nonneg (add_nonneg hCβ_pos hlogb_m) (Real.log_nonneg (by linarith)))
      (mul_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))) (Real.sqrt_nonneg _))
  · exact (Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hrc_ne)) hrc_exp).trans_eq
      (Real.log_exp _)

/-- Sharp upper bound on the upper limit of $\log p_A(n) / \log p(\lfloor \beta n \rfloor)$ for the
tower-exponential extremal set $A = \mathrm{upperExtremalSet}(\beta)$ ($0 < \beta < 1$):
$$\limsup_{n \to \infty}
  \frac{\log p_{\mathrm{upperExtremalSet}(\beta)}(n)}{\log p(\lfloor \beta n \rfloor)} \le
  \frac{\sqrt{6} \log 2}{\pi \sqrt{1 - \beta}}\;.$$ -/
theorem limsup_log_restrictedCount_upperExtremalSet_le {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    Filter.limsup
        (fun n : ℕ ↦ Real.log (restrictedCount (upperExtremalSet β) n : ℝ) /
          Real.log (Fintype.card (Nat.Partition ⌊β * (n : ℝ)⌋₊) : ℝ))
        Filter.atTop ≤
      Real.sqrt 6 * Real.log 2 / (Real.pi * Real.sqrt (1 - β)) := by
  obtain ⟨r, hr_lim, hev_le⟩ := eventually_log_restrictedCount_upperExtremalSet_le hβ0 hβ1
  have hg_nonneg : ∀ᶠ n : ℕ in Filter.atTop,
      0 ≤ Real.log (restrictedCount (upperExtremalSet β) n : ℝ) :=
    Filter.Eventually.of_forall fun n ↦ by
      rcases eq_or_ne (restrictedCount (upperExtremalSet β) n) 0 with h0 | hne
      · simp [h0]
      · exact Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hne)
  exact (limsup_div_log_card_partition_floor_le hβ0 hg_nonneg hr_lim hev_le).trans_eq (by ring)

end ExtremalConstructionUpperBound

/-! ### 4. Exact Limit Theorem for Upper Density and Nathanson Refutation -/

section MainTheorem

/-- Exact limit theorem for restricted partitions of given upper natural density: there exists an
error function $\mathrm{err} : \mathbb{R} \to \mathbb{R}$ with $\mathrm{err}(\beta) \to 0$ as
$\beta \to 0^+$ such that for every $0 < \beta < 1$:
1. There exists $A \subseteq \mathbb{N}_{\ge 1}$ with $\gcd(A) = 1$ and upper natural density
   $\overline{d}(A) = \beta$ satisfying
   $$\limsup_{n \to \infty} \frac{\log p_A(n)}{\log p(\lfloor \beta n \rfloor)} \le
     \frac{\sqrt{6} \log 2}{\pi} + \mathrm{err}(\beta)\;.$$
2. Every subset $A \subseteq \mathbb{N}$ of upper natural density $\overline{d}(A) = \beta$
   satisfies
   $$\frac{\sqrt{6} \log 2}{\pi} \le
     \limsup_{n \to \infty} \frac{\log p_A(n)}{\log p(\lfloor \beta n \rfloor)}\;.$$ -/
theorem exact_limit_theorem_upperDensity :
    ∃ err : ℝ → ℝ, Filter.Tendsto err (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
      ∀ ⦃β : ℝ⦄, 0 < β → β < 1 →
        (∃ A : Set ℕ, (∀ a ∈ A, 1 ≤ a) ∧ Nat.setGcd A = 1 ∧
          Dynamics.upperNaturalDensity A = β ∧
          Filter.limsup
            (fun n : ℕ ↦ Real.log (restrictedCount A n : ℝ) /
              Real.log (Fintype.card (Nat.Partition ⌊β * (n : ℝ)⌋₊) : ℝ))
            Filter.atTop ≤
            Real.sqrt 6 * Real.log 2 / Real.pi + err β) ∧
        (∀ A : Set ℕ, Dynamics.upperNaturalDensity A = β →
          Real.sqrt 6 * Real.log 2 / Real.pi ≤
            Filter.limsup
              (fun n : ℕ ↦ Real.log (restrictedCount A n : ℝ) /
                Real.log (Fintype.card (Nat.Partition ⌊β * (n : ℝ)⌋₊) : ℝ))
              Filter.atTop) := by
  let err : ℝ → ℝ := fun β ↦
    Real.sqrt 6 * Real.log 2 / Real.pi * (1 / Real.sqrt (1 - β) - 1)
  have herr_lim : Filter.Tendsto err (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hcont : ContinuousAt err 0 :=
      continuousAt_const.mul
        ((continuousAt_const.div ((continuousAt_const.sub continuousAt_id).sqrt)
          (by norm_num)).sub continuousAt_const)
    have herr0 : err 0 = 0 := by dsimp only [err]; norm_num
    exact (herr0 ▸ hcont.tendsto).mono_left nhdsWithin_le_nhds
  refine ⟨err, herr_lim, fun β hβ0 hβ1 ↦ ⟨?_, fun A hdens ↦
    const_le_limsup_log_restrictedCount_of_upperNaturalDensity hβ0 hdens⟩⟩
  refine ⟨upperExtremalSet β, fun a ha ↦ pos_of_mem_upperExtremalSet hβ1 ha,
    setGcd_upperExtremalSet hβ0 hβ1, upperNaturalDensity_upperExtremalSet hβ0 hβ1, ?_⟩
  exact (limsup_log_restrictedCount_upperExtremalSet_le hβ0 hβ1).trans_eq (by
    dsimp only [err]; field_simp [Real.pi_pos.ne', (Real.sqrt_pos.mpr (sub_pos.mpr hβ1)).ne']
    ring)

private lemma upperExtremal_constant_lt_one_of_le_two_thirds {β : ℝ} (hβ1 : β ≤ 2 / 3) :
    Real.sqrt 6 * Real.log 2 / (Real.pi * Real.sqrt (1 - β)) < 1 := by
  have h1mβ : 1 / 3 ≤ 1 - β := by linarith
  have hs_pos : 0 < Real.sqrt (1 - β) := Real.sqrt_pos.mpr (by linarith)
  rw [div_lt_one (mul_pos Real.pi_pos hs_pos)]
  have hlog2 : Real.log 2 < 7 / 10 := Real.log_two_lt_d9.trans (by norm_num)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hsq_lhs : (Real.sqrt 6 * Real.log 2) ^ 2 < 294 / 100 := by
    have hlog2_sq : (Real.log 2) ^ 2 < (7 / 10 : ℝ) ^ 2 := by nlinarith
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; nlinarith
  have hsq_rhs : (3 : ℝ) < (Real.pi * Real.sqrt (1 - β)) ^ 2 := by
    have hpi_sq : (9 : ℝ) < Real.pi ^ 2 := by nlinarith
    rw [mul_pow, Real.sq_sqrt (by linarith)]; nlinarith
  have hsq_lt := hsq_lhs.trans ((by norm_num : (294 / 100 : ℝ) < 3).trans hsq_rhs)
  nlinarith [show 0 ≤ Real.sqrt 6 * Real.log 2 by positivity,
    show 0 ≤ Real.pi * Real.sqrt (1 - β) by positivity]

/-- Negative answer to Nathanson's upper-density inverse question: there exists $\beta_0 > 0$
(explicitly $\beta_0 = 2 / 3$) such that for every $0 < \beta \le \beta_0$, there exists a set of
positive integers $A \subseteq \mathbb{N}_{\ge 1}$ with $\gcd(A) = 1$ and upper natural density
$\overline{d}(A) = \beta$ satisfying
$$\limsup_{n \to \infty} \frac{\log p_A(n)}{\log p(\lfloor \beta n \rfloor)} < 1\;.$$ -/
theorem exists_upperDensity_limsup_lt_one :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ ⦃β : ℝ⦄, 0 < β → β ≤ β₀ →
      ∃ A : Set ℕ, (∀ a ∈ A, 1 ≤ a) ∧ Nat.setGcd A = 1 ∧
        Dynamics.upperNaturalDensity A = β ∧
        Filter.limsup
          (fun n : ℕ ↦ Real.log (restrictedCount A n : ℝ) /
            Real.log (Fintype.card (Nat.Partition ⌊β * (n : ℝ)⌋₊) : ℝ))
          Filter.atTop < 1 := by
  refine ⟨2 / 3, by norm_num, fun β hβ0 hβ_le ↦ ?_⟩
  have hβ1 : β < 1 := by linarith
  exact ⟨upperExtremalSet β, fun a ha ↦ pos_of_mem_upperExtremalSet hβ1 ha,
    setGcd_upperExtremalSet hβ0 hβ1, upperNaturalDensity_upperExtremalSet hβ0 hβ1,
    (limsup_log_restrictedCount_upperExtremalSet_le hβ0 hβ1).trans_lt
      (upperExtremal_constant_lt_one_of_le_two_thirds hβ_le)⟩

/-- Concrete non-vacuity witness at $\beta = 1 / 10$: the set
$A = \mathrm{upperExtremalSet}(1 / 10)$ consists of positive integers, satisfies $\gcd(A) = 1$ and
$\overline{d}(A) = 1 / 10$, and has upper limit strictly between $0$ and $1$:
$$\frac{\sqrt{6} \log 2}{\pi} \le
  \limsup_{n \to \infty}
    \frac{\log p_{\mathrm{upperExtremalSet}(1 / 10)}(n)}{\log p(\lfloor n / 10 \rfloor)} < 1\;.$$ -/
theorem upperBound_nonvacuity_witness :
    (∀ a ∈ upperExtremalSet (1 / 10), 1 ≤ a) ∧
      Nat.setGcd (upperExtremalSet (1 / 10)) = 1 ∧
      Dynamics.upperNaturalDensity (upperExtremalSet (1 / 10)) = 1 / 10 ∧
      Real.sqrt 6 * Real.log 2 / Real.pi ≤
        Filter.limsup
          (fun n : ℕ ↦ Real.log (restrictedCount (upperExtremalSet (1 / 10)) n : ℝ) /
            Real.log (Fintype.card (Nat.Partition ⌊(1 / 10 : ℝ) * (n : ℝ)⌋₊) : ℝ))
          Filter.atTop ∧
      Filter.limsup
        (fun n : ℕ ↦ Real.log (restrictedCount (upperExtremalSet (1 / 10)) n : ℝ) /
          Real.log (Fintype.card (Nat.Partition ⌊(1 / 10 : ℝ) * (n : ℝ)⌋₊) : ℝ))
        Filter.atTop < 1 := by
  have hdens := upperNaturalDensity_upperExtremalSet
    (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num : (1 / 10 : ℝ) < 1)
  exact ⟨fun a ha ↦ pos_of_mem_upperExtremalSet (by norm_num) ha,
    setGcd_upperExtremalSet (by norm_num) (by norm_num), hdens,
    const_le_limsup_log_restrictedCount_of_upperNaturalDensity (by norm_num) hdens,
    (limsup_log_restrictedCount_upperExtremalSet_le (by norm_num) (by norm_num)).trans_lt
      (upperExtremal_constant_lt_one_of_le_two_thirds (by norm_num))⟩

end MainTheorem

end Papers.arxiv_2104_02692
