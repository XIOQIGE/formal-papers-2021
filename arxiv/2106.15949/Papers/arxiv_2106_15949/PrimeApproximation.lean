module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. Bochkov, R. Romanov, "On zeroes and
   poles of Helson zeta functions", arXiv:2106.15949, https://arxiv.org/abs/2106.15949, DOI:
   https://doi.org/10.1016/j.jfa.2022.109398. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2106_15949.Defs

import PaperLib.NumberTheory.Analytic.BakerHarmanPintz
import PaperLib.NumberTheory.LSeries.RiemannHypothesis
import Papers.arxiv_2106_15949.PrimeApproximationEngine
import Papers.arxiv_2106_15949.RiemannHypothesisPrimes
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Prime Approximation of Mellin Integrals (Lemma 1)

This module proves Lemma 1 of I. Bochkov and R. Romanov, *On zeroes and poles of Helson zeta
functions* (`arXiv:2106.15949`): for any locally integrable $q : [1, \infty) \to \mathbb{C}$
with $q(x) \to 0$ as $x \to +\infty$, there exists a Helson character $\chi$ such that
$$\int_1^\infty q(x)\, x^{-s}\, dx + \sum_p \chi(p) (\log p)\, p^{-s},$$
initially defined for $\Re s > 1$, extends analytically to $\Re s > 21/40$
(`lemma1_unconditional`, via Baker--Harman--Pintz short-interval prime density) and to
$\Re s > 1/2$ (`lemma1_of_rh` assuming explicit `hRH : RiemannHypothesis` under standard Lean
axioms via `RiemannHypothesisPrimes`, and `lemma1_rh` via `PaperLib.RiemannZeta.riemannHypothesis`).

Both branches instantiate a shared greedy-approximation and Abel-summation engine built on
`Papers/arxiv_2106_15949/PrimeApproximationEngine.lean`.

## Main declarations

- `Papers.arxiv_2106_15949.lemma1_unconditional`
- `Papers.arxiv_2106_15949.lemma1_of_rh`
- `Papers.arxiv_2106_15949.lemma1_rh`

## Source correspondence

- `main.tex` (`arXiv:2106.15949`), lines 94--124 (Lemma 1):
  `lemma1_unconditional`, `lemma1_of_rh`, and `lemma1_rh`.

## Formalization notes

None.
-/

public section

open Complex Filter MeasureTheory Metric Set Topology

namespace Papers.arxiv_2106_15949

section GreedyEngine

/-- Recursive greedy step sequence `x₀`, `x_{j+1} = x_j + Δ(x_j)`. -/
private noncomputable def xSeq (Δ : ℝ → ℝ) (x₀ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | j + 1 => xSeq Δ x₀ j + Δ (xSeq Δ x₀ j)

/-- Prime finset in the `j`-th greedy step interval `(⌊x_j⌋₊, ⌊x_{j+1}⌋₊]`. -/
private noncomputable def primeBlock (Δ : ℝ → ℝ) (x₀ : ℝ) (j : ℕ) : Finset ℕ :=
  (Finset.Ioc ⌊xSeq Δ x₀ j⌋₊ ⌊xSeq Δ x₀ (j + 1)⌋₊).filter Nat.Prime

/-- Monotonicity and linear growth of `xSeq Δ x₀` when `1 ≤ Δ x` for `x ≥ x₀`. -/
private theorem xSeq_ge_add_nat {Δ : ℝ → ℝ} {x₀ : ℝ}
    (hΔ1 : ∀ x : ℝ, x₀ ≤ x → 1 ≤ Δ x) (j : ℕ) :
    x₀ + (j : ℝ) ≤ xSeq Δ x₀ j := by
  induction j with
  | zero => simp [xSeq]
  | succ m ih =>
    have hm : x₀ ≤ xSeq Δ x₀ m := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hstep := hΔ1 (xSeq Δ x₀ m) hm
    simp only [xSeq, Nat.cast_add, Nat.cast_one]
    linarith

private theorem xSeq_strictMono {Δ : ℝ → ℝ} {x₀ : ℝ}
    (hΔ1 : ∀ x : ℝ, x₀ ≤ x → 1 ≤ Δ x) :
    StrictMono (xSeq Δ x₀) :=
  strictMono_nat_of_lt_succ fun j ↦ by
    have hj : x₀ ≤ xSeq Δ x₀ j := by
      linarith [xSeq_ge_add_nat hΔ1 j, Nat.cast_nonneg (α := ℝ) j]
    have hstep := hΔ1 (xSeq Δ x₀ j) hj
    simp only [xSeq]; linarith

private theorem primeBlock_disjoint {Δ : ℝ → ℝ} {x₀ : ℝ}
    (hΔ1 : ∀ x : ℝ, x₀ ≤ x → 1 ≤ Δ x) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (primeBlock Δ x₀ i) (primeBlock Δ x₀ j) := by
  wlog hlt : i < j generalizing i j
  · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
  refine Finset.disjoint_left.mpr fun p hpi hpj ↦ ?_
  have h1 : p ≤ ⌊xSeq Δ x₀ (i + 1)⌋₊ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hpi).1).2
  have h2 : ⌊xSeq Δ x₀ j⌋₊ < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hpj).1).1
  have h3 : ⌊xSeq Δ x₀ (i + 1)⌋₊ ≤ ⌊xSeq Δ x₀ j⌋₊ :=
    Nat.floor_mono ((xSeq_strictMono hΔ1).monotone (Nat.succ_le_of_lt hlt))
  omega

/-- Single greedy transition step: given current shifted remainder `r` with `‖r‖ ≤ log (x_j)`,
produces a subset `P_j ⊆ primeBlock Δ x₀ j` and unimodular phase `u_j` keeping the next shifted
remainder bounded by `log (x_{j+1})`. -/
private theorem exists_greedy_step {q : ℝ → ℂ} {Δ : ℝ → ℝ} {c x₀ : ℝ}
    (hx₀2 : 2 ≤ x₀) (hc : 0 < c)
    (hΔ1 : ∀ x : ℝ, x₀ ≤ x → 1 ≤ Δ x)
    (hsum : ∀ x : ℝ, x₀ ≤ x →
      c * Δ x ≤ ∑ p ∈ (Finset.Ioc ⌊x⌋₊ ⌊x + Δ x⌋₊).filter Nat.Prime, Real.log (p : ℝ))
    (hq_bound : ∀ x : ℝ, x₀ ≤ x → ‖q x‖ ≤ c / 4)
    (hlog_bound : ∀ x : ℝ, x₀ ≤ x → Real.log x ≤ (c / 4) * Δ x)
    (j : ℕ) (r : ℂ) (hr : ‖r‖ ≤ Real.log (xSeq Δ x₀ j)) :
    ∃ P ⊆ primeBlock Δ x₀ j, ∃ u : ℂ, ‖u‖ = 1 ∧
      ‖r + (∫ y in Ioc (xSeq Δ x₀ j) (xSeq Δ x₀ (j + 1)), q y) +
        u * ((∑ p ∈ P, Real.log (p : ℝ) : ℝ) : ℂ)‖ ≤ Real.log (xSeq Δ x₀ (j + 1)) := by
  have hj_ge : x₀ ≤ xSeq Δ x₀ j := by
    linarith [xSeq_ge_add_nat hΔ1 j, Nat.cast_nonneg (α := ℝ) j]
  have hΔ_pos : 0 < Δ (xSeq Δ x₀ j) := lt_of_lt_of_le zero_lt_one (hΔ1 _ hj_ge)
  have hj1_eq : xSeq Δ x₀ (j + 1) = xSeq Δ x₀ j + Δ (xSeq Δ x₀ j) := rfl
  set w : ℂ := r + ∫ y in Ioc (xSeq Δ x₀ j) (xSeq Δ x₀ (j + 1)), q y
  have hint_norm : ‖∫ y in Ioc (xSeq Δ x₀ j) (xSeq Δ x₀ (j + 1)), q y‖ ≤
      (c / 4) * Δ (xSeq Δ x₀ j) := by
    have hle := MeasureTheory.norm_setIntegral_le_of_norm_le_const (μ := volume)
      (s := Ioc (xSeq Δ x₀ j) (xSeq Δ x₀ (j + 1))) (C := c / 4)
      measure_Ioc_lt_top (fun y hy ↦ hq_bound y (le_trans hj_ge hy.1.le))
    have hvol : volume.real (Ioc (xSeq Δ x₀ j) (xSeq Δ x₀ (j + 1))) = Δ (xSeq Δ x₀ j) := by
      rw [Real.volume_real_Ioc_of_le (by rw [hj1_eq]; linarith), hj1_eq]; ring
    rwa [hvol] at hle
  have hw_le : ‖w‖ ≤ ∑ p ∈ primeBlock Δ x₀ j, Real.log (p : ℝ) := by
    have htri : ‖w‖ ≤ ‖r‖ + ‖∫ y in Ioc (xSeq Δ x₀ j) (xSeq Δ x₀ (j + 1)), q y‖ :=
      norm_add_le _ _
    have hlogj := hlog_bound (xSeq Δ x₀ j) hj_ge
    have hprime := hsum (xSeq Δ x₀ j) hj_ge
    have hhalf : (c / 4) * Δ (xSeq Δ x₀ j) + (c / 4) * Δ (xSeq Δ x₀ j) ≤ c * Δ (xSeq Δ x₀ j) := by
      nlinarith
    dsimp only [primeBlock]
    rw [hj1_eq]
    linarith
  have ha : ∀ p ∈ primeBlock Δ x₀ j, 0 ≤ Real.log (p : ℝ) ∧
      Real.log (p : ℝ) ≤ Real.log (xSeq Δ x₀ (j + 1)) := by
    intro p hp
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
    have hp_le : (p : ℝ) ≤ xSeq Δ x₀ (j + 1) :=
      le_trans (Nat.cast_le.mpr (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2)
        (Nat.floor_le (by linarith))
    exact ⟨Real.log_nonneg (by exact_mod_cast hp_prime.one_lt.le),
      Real.log_le_log (by exact_mod_cast hp_prime.pos) hp_le⟩
  obtain ⟨P, hPsub, hPabs⟩ := exists_subset_abs_sub_sum_le (primeBlock Δ x₀ j)
    (fun p ↦ Real.log (p : ℝ)) (Real.log (xSeq Δ x₀ (j + 1))) ‖w‖
    (Real.log_nonneg (by rw [hj1_eq]; linarith)) ha (norm_nonneg w) hw_le
  set u : ℂ := if w = 0 then 1 else -w / (‖w‖ : ℂ)
  have hu : ‖u‖ = 1 := by
    by_cases hw0 : w = 0
    · simp [u, hw0]
    · simp only [u, hw0, ↓reduceIte, norm_div, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg w)]
      exact div_self (norm_ne_zero_iff.mpr hw0)
  refine ⟨P, hPsub, u, hu, ?_⟩
  set t : ℝ := ∑ p ∈ P, Real.log (p : ℝ)
  have hnorm_eq : ‖w + u * (t : ℂ)‖ = |‖w‖ - t| := by
    by_cases hw0 : w = 0
    · simp [u, hw0]
    · have hwn : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw0)
      have hfac : w + (-w / (‖w‖ : ℂ)) * (t : ℂ) = ((‖w‖ - t : ℝ) : ℂ) * (w / (‖w‖ : ℂ)) := by
        push_cast; field_simp [hwn]; ring
      simp only [u, hw0, ↓reduceIte]
      rw [hfac, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg w), div_self (norm_ne_zero_iff.mpr hw0), mul_one]
  exact hnorm_eq.trans_le hPabs

/-- Shared abstract engine for Lemma 1: any short-interval Chebyshev lower bound with step
`Δ(x) ≤ B x^α (log x)^k` and `log x / Δ(x) → 0` yields a Helson character `χ` whose prime series
plus Mellin integral extends analytically to `rightHalfPlane α` (strictly standard Lean axioms). -/
private theorem exists_helsonCharacter_of_shortInterval_sum_log
    {α c X₀ B : ℝ} {k : ℕ} {Δ : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hc : 0 < c) (hX₀ : 2 ≤ X₀) (hB : 0 < B)
    (hΔ1 : ∀ x : ℝ, X₀ ≤ x → 1 ≤ Δ x)
    (hΔ_upper : ∀ x : ℝ, X₀ ≤ x → Δ x ≤ B * x ^ α * (Real.log x) ^ k)
    (hsum : ∀ x : ℝ, X₀ ≤ x →
      c * Δ x ≤ ∑ p ∈ (Finset.Ioc ⌊x⌋₊ ⌊x + Δ x⌋₊).filter Nat.Prime, Real.log (p : ℝ))
    (hlog_div : Tendsto (fun x : ℝ ↦ Real.log x / Δ x) atTop (𝓝 0))
    {q : ℝ → ℂ} (hq_loc : LocallyIntegrableOn q (Ici (1 : ℝ)) volume)
    (hq_lim : Tendsto q atTop (𝓝 0)) :
    ∃ χ : ArithmeticFunction ℂ, IsHelsonCharacter χ ∧
      ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h (rightHalfPlane α) ∧
        ∀ s ∈ rightHalfPlane 1,
          (∫ x in Ioi (1 : ℝ), q x * (x : ℂ) ^ (-s)) + primeLogSeries χ s = h s := by
  classical
  have hc4 : 0 < c / 4 := by linarith
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp
    ((tendsto_zero_iff_norm_tendsto_zero.mp hq_lim).eventually (Metric.ball_mem_nhds 0 hc4))
  obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp (hlog_div.eventually (Metric.ball_mem_nhds 0 hc4))
  set x₀ : ℝ := max X₀ (max M₁ M₂)
  have hx₀_X₀ : X₀ ≤ x₀ := le_max_left _ _
  have hx₀2 : 2 ≤ x₀ := le_trans hX₀ hx₀_X₀
  have hΔ1' : ∀ x : ℝ, x₀ ≤ x → 1 ≤ Δ x := fun x hx ↦ hΔ1 x (le_trans hx₀_X₀ hx)
  have hsum' : ∀ x : ℝ, x₀ ≤ x →
      c * Δ x ≤ ∑ p ∈ (Finset.Ioc ⌊x⌋₊ ⌊x + Δ x⌋₊).filter Nat.Prime, Real.log (p : ℝ) :=
    fun x hx ↦ hsum x (le_trans hx₀_X₀ hx)
  have hq_bound : ∀ x : ℝ, x₀ ≤ x → ‖q x‖ ≤ c / 4 := fun x hx ↦ by
    have h := Metric.mem_ball.mp
      (hM₁ x (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx))
    simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using h.le
  have hlog_bound : ∀ x : ℝ, x₀ ≤ x → Real.log x ≤ (c / 4) * Δ x := fun x hx ↦ by
    have h := Metric.mem_ball.mp
      (hM₂ x (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx))
    have hdiv : Real.log x / Δ x ≤ c / 4 := by
      have h' : |Real.log x / Δ x| ≤ c / 4 := by
        simpa only [Real.dist_eq, sub_zero] using h.le
      exact (abs_le.mp h').2
    have hΔpos : 0 < Δ x := lt_of_lt_of_le zero_lt_one (hΔ1' x hx)
    exact (div_le_iff₀ hΔpos).mp hdiv
  let chooseStep : (j : ℕ) → (r : ℂ) → (‖r‖ ≤ Real.log (xSeq Δ x₀ j)) →
      { t : Finset ℕ × ℂ // t.1 ⊆ primeBlock Δ x₀ j ∧ ‖t.2‖ = 1 ∧
        ‖r + (∫ y in Ioc (xSeq Δ x₀ j) (xSeq Δ x₀ (j + 1)), q y) +
          t.2 * ((∑ p ∈ t.1, Real.log (p : ℝ) : ℝ) : ℂ)‖ ≤ Real.log (xSeq Δ x₀ (j + 1)) } :=
    fun j r hr ↦ by
      have hex := exists_greedy_step hx₀2 hc hΔ1' hsum' hq_bound hlog_bound j r hr
      exact ⟨(hex.choose, hex.choose_spec.2.choose), hex.choose_spec.1,
        hex.choose_spec.2.choose_spec.1, hex.choose_spec.2.choose_spec.2⟩
  let remState : (j : ℕ) → { r : ℂ // ‖r‖ ≤ Real.log (xSeq Δ x₀ j) } :=
    Nat.rec ⟨0, by rw [norm_zero]; exact Real.log_nonneg (by simp only [xSeq]; linarith)⟩ fun j st ↦
      let t := chooseStep j st.1 st.2
      ⟨st.1 + (∫ y in Ioc (xSeq Δ x₀ j) (xSeq Δ x₀ (j + 1)), q y) +
        t.1.2 * ((∑ p ∈ t.1.1, Real.log (p : ℝ) : ℝ) : ℂ), t.2.2.2⟩
  let P : ℕ → Finset ℕ := fun j ↦ (chooseStep j (remState j).1 (remState j).2).1.1
  let u : ℕ → ℂ := fun j ↦ (chooseStep j (remState j).1 (remState j).2).1.2
  have hP_sub : ∀ j, P j ⊆ primeBlock Δ x₀ j := fun j ↦
    (chooseStep j (remState j).1 (remState j).2).2.1
  have hu_norm : ∀ j, ‖u j‖ = 1 := fun j ↦
    (chooseStep j (remState j).1 (remState j).2).2.2.1
  have hq_int_Ioc : ∀ ⦃a b : ℝ⦄, 1 ≤ a → a ≤ b → IntegrableOn q (Ioc a b) volume := fun a b ha _ ↦
    (hq_loc.integrableOn_compact_subset (t := Icc a b)
      (fun x hx ↦ le_trans ha hx.1) isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hrem_eq : ∀ j : ℕ,
      (remState j).1 = (∫ y in Ioc x₀ (xSeq Δ x₀ j), q y) +
        ∑ m ∈ Finset.range j, u m * ((∑ p ∈ P m, Real.log (p : ℝ) : ℝ) : ℂ) := by
    intro j
    induction j with
    | zero =>
      change (0 : ℂ) = _
      simp [xSeq]
    | succ m ih =>
      have hm_ge : x₀ ≤ xSeq Δ x₀ m := by
        linarith [xSeq_ge_add_nat hΔ1' m, Nat.cast_nonneg (α := ℝ) m]
      have hm_le : xSeq Δ x₀ m ≤ xSeq Δ x₀ (m + 1) :=
        (xSeq_strictMono hΔ1').monotone (Nat.le_succ m)
      have hunion : Ioc x₀ (xSeq Δ x₀ (m + 1)) =
          Ioc x₀ (xSeq Δ x₀ m) ∪ Ioc (xSeq Δ x₀ m) (xSeq Δ x₀ (m + 1)) :=
        (Ioc_union_Ioc_eq_Ioc hm_ge hm_le).symm
      have hint_split :
          ∫ y in Ioc x₀ (xSeq Δ x₀ (m + 1)), q y =
            (∫ y in Ioc x₀ (xSeq Δ x₀ m), q y) +
              (∫ y in Ioc (xSeq Δ x₀ m) (xSeq Δ x₀ (m + 1)), q y) := by
        rw [hunion, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          (hq_int_Ioc (by linarith) hm_ge) (hq_int_Ioc (by linarith) hm_le)]
      change (remState m).1 + (∫ y in Ioc (xSeq Δ x₀ m) (xSeq Δ x₀ (m + 1)), q y) +
          u m * ((∑ p ∈ P m, Real.log (p : ℝ) : ℝ) : ℂ) = _
      rw [ih, Finset.sum_range_succ, hint_split]
      ring
  set used : Set ℕ := {p | ∃ j, p ∈ P j}
  let f : ℕ → ℂ := fun p ↦
    if h : ∃ j, p ∈ P j then u (Classical.choose h)
    else if p.Prime then (-1 : ℂ) ^ (unusedRank used p) else 1
  have hf_norm : ∀ p : ℕ, p.Prime → ‖f p‖ = 1 := fun p hp ↦ by
    dsimp only [f]
    split_ifs with h
    · exact hu_norm _
    · simp
  have hf_used : ∀ j, ∀ p ∈ P j, f p = u j := fun j p hp ↦ by
    have hex : ∃ i, p ∈ P i := ⟨j, hp⟩
    simp only [f, hex, ↓reduceDIte]
    have hch : p ∈ P (Classical.choose hex) := Classical.choose_spec hex
    have heq : Classical.choose hex = j := by
      by_contra hne
      exact Finset.disjoint_left.mp (primeBlock_disjoint hΔ1' hne)
        (hP_sub _ hch) (hP_sub _ hp)
    rw [heq]
  have hf_unused : ∀ p : ℕ, p.Prime → p ∉ used → f p = (-1 : ℂ) ^ (unusedRank used p) :=
    fun p hp hnot ↦ by
      have hne : ¬ ∃ j, p ∈ P j := hnot
      simp [f, hne, hp]
  set χ : ArithmeticFunction ℂ := helsonCharacterOfPrimeValues f
  have hχ : IsHelsonCharacter χ := isHelsonCharacter_helsonCharacterOfPrimeValues hf_norm
  set R : ℝ → ℂ := fun x ↦
    (∫ y in Ioc (1 : ℝ) x, q y) +
      ∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime, χ p * (Real.log (p : ℝ) : ℂ)
  -- Uniform growth bound on R(x) for x ≥ 1.
  set C_init : ℝ :=
    (∫ y in Ioc (1 : ℝ) x₀, ‖q y‖) +
      ∑ p ∈ (Finset.Iic ⌊x₀⌋₊).filter Nat.Prime, Real.log (p : ℝ)
  set K : ℝ := C_init + 3 + (c / 4 + 2) * B
  have hC_init_nn : 0 ≤ C_init := by
    refine add_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) (Finset.sum_nonneg fun p hp ↦ ?_)
    exact Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt.le)
  have hK_nn : 0 ≤ K := by dsimp only [K]; positivity
  have hR_bound : ∀ x : ℝ, 1 ≤ x → ‖R x‖ ≤ K * x ^ α * (Real.log x + 1) ^ (k + 1) := by
    intro x hx1
    have hpow_ge1 : 1 ≤ x ^ α * (Real.log x + 1) ^ (k + 1) := by
      have h1 : 1 ≤ x ^ α := Real.one_le_rpow hx1 hα0.le
      have h2 : 1 ≤ (Real.log x + 1) ^ (k + 1) :=
        one_le_pow₀ (by linarith [Real.log_nonneg hx1])
      nlinarith
    by_cases hx_lt : x < x₀
    · have hint_le : ‖∫ y in Ioc (1 : ℝ) x, q y‖ ≤ ∫ y in Ioc (1 : ℝ) x₀, ‖q y‖ := by
        calc ‖∫ y in Ioc (1 : ℝ) x, q y‖
            ≤ ∫ y in Ioc (1 : ℝ) x, ‖q y‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ y in Ioc (1 : ℝ) x₀, ‖q y‖ :=
              setIntegral_mono_set (hq_int_Ioc le_rfl (by linarith)).norm
                (Eventually.of_forall fun _ ↦ norm_nonneg _)
                (Eventually.of_forall (Ioc_subset_Ioc_right hx_lt.le))
      have hsum_le :
          ‖∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime, χ p * (Real.log (p : ℝ) : ℂ)‖ ≤
            ∑ p ∈ (Finset.Iic ⌊x₀⌋₊).filter Nat.Prime, Real.log (p : ℝ) := by
        calc ‖∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime, χ p * (Real.log (p : ℝ) : ℂ)‖
            ≤ ∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime, ‖χ p * (Real.log (p : ℝ) : ℂ)‖ :=
              norm_sum_le _ _
          _ = ∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime, Real.log (p : ℝ) := by
              refine Finset.sum_congr rfl fun p hp ↦ ?_
              have hpp : p.Prime := (Finset.mem_filter.mp hp).2
              rw [norm_mul, hχ.norm_eq_one hpp.ne_zero, one_mul, Complex.norm_real,
                Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast hpp.one_lt.le))]
          _ ≤ ∑ p ∈ (Finset.Iic ⌊x₀⌋₊).filter Nat.Prime, Real.log (p : ℝ) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.filter_subset_filter _
                  (Finset.Iic_subset_Iic.mpr (Nat.floor_mono hx_lt.le)))
                fun p hp _ ↦ Real.log_nonneg
                  (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt.le)
      have hR_le : ‖R x‖ ≤ C_init := (norm_add_le _ _).trans (add_le_add hint_le hsum_le)
      have hCK : C_init ≤ K := by dsimp only [K]; nlinarith
      calc ‖R x‖ ≤ C_init := hR_le
        _ ≤ K := hCK
        _ = K * 1 := (mul_one K).symm
        _ ≤ K * (x ^ α * (Real.log x + 1) ^ (k + 1)) := mul_le_mul_of_nonneg_left hpow_ge1 hK_nn
        _ = K * x ^ α * (Real.log x + 1) ^ (k + 1) := by ring
    · push Not at hx_lt
      have hex_gt : ∃ n : ℕ, x < xSeq Δ x₀ n := by
        obtain ⟨n, hn⟩ := exists_nat_gt (x - x₀)
        exact ⟨n, by linarith [xSeq_ge_add_nat hΔ1' n]⟩
      set n₀ : ℕ := Nat.find hex_gt
      have hn₀_gt : x < xSeq Δ x₀ n₀ := Nat.find_spec hex_gt
      have hn₀_pos : 0 < n₀ := by
        by_contra h0
        have hn0 : n₀ = 0 := by omega
        rw [hn0, xSeq] at hn₀_gt; linarith
      set j : ℕ := n₀ - 1
      have hj1_eq : j + 1 = n₀ := Nat.sub_add_cancel hn₀_pos
      have hj_le : xSeq Δ x₀ j ≤ x := not_lt.mp (Nat.find_min hex_gt (by omega))
      have hx_lt_j1 : x < xSeq Δ x₀ (j + 1) := by rwa [hj1_eq]
      have hj_ge_x₀ : x₀ ≤ xSeq Δ x₀ j := by
        linarith [xSeq_ge_add_nat hΔ1' j, Nat.cast_nonneg (α := ℝ) j]
      have hint_split :
          ∫ y in Ioc (1 : ℝ) x, q y =
            (∫ y in Ioc (1 : ℝ) x₀, q y) + (∫ y in Ioc x₀ (xSeq Δ x₀ j), q y) +
              (∫ y in Ioc (xSeq Δ x₀ j) x, q y) := by
        have h1 : Ioc (1 : ℝ) x = Ioc (1 : ℝ) x₀ ∪ Ioc x₀ x :=
          (Ioc_union_Ioc_eq_Ioc (by linarith) hx_lt).symm
        have h2 : Ioc x₀ x = Ioc x₀ (xSeq Δ x₀ j) ∪ Ioc (xSeq Δ x₀ j) x :=
          (Ioc_union_Ioc_eq_Ioc hj_ge_x₀ hj_le).symm
        rw [h1, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
            (hq_int_Ioc le_rfl (by linarith)) (hq_int_Ioc (by linarith) hx_lt),
          h2, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
            (hq_int_Ioc (by linarith) hj_ge_x₀) (hq_int_Ioc (by linarith) hj_le), add_assoc]
      set Sx : Finset ℕ := (Finset.Iic ⌊x⌋₊).filter Nat.Prime
      set S₀ : Finset ℕ := (Finset.Iic ⌊x₀⌋₊).filter Nat.Prime
      set Ux : Finset ℕ := (Finset.Iic ⌊x⌋₊).filter (fun p ↦ p.Prime ∧ p ∉ used)
      set U₀ : Finset ℕ := (Finset.Iic ⌊x₀⌋₊).filter (fun p ↦ p.Prime ∧ p ∉ used)
      set UsedPrev : Finset ℕ := (Finset.range j).biUnion P
      set UsedCur : Finset ℕ := (P j).filter (fun p ↦ p ≤ ⌊x⌋₊)
      have hU₀_sub : U₀ ⊆ Ux :=
        Finset.filter_subset_filter _ (Finset.Iic_subset_Iic.mpr (Nat.floor_mono hx_lt))
      have hP_gt_x₀ : ∀ m, ∀ p ∈ P m, ⌊x₀⌋₊ < p := fun m p hp ↦ by
        have h1 : ⌊xSeq Δ x₀ m⌋₊ < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hP_sub m hp)).1).1
        have hm_ge : x₀ ≤ xSeq Δ x₀ m := by
          linarith [xSeq_ge_add_nat hΔ1' m, Nat.cast_nonneg (α := ℝ) m]
        exact lt_of_le_of_lt (Nat.floor_mono hm_ge) h1
      have hSx_part : Sx = S₀ ∪ (UsedPrev ∪ (UsedCur ∪ (Ux \ U₀))) := by
        ext p
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_range,
          Finset.mem_filter, Finset.mem_Iic, Sx, S₀, Ux, U₀, UsedPrev, UsedCur]
        constructor
        · rintro ⟨hple, hpp⟩
          by_cases hpx₀ : p ≤ ⌊x₀⌋₊
          · exact Or.inl ⟨hpx₀, hpp⟩
          · right
            by_cases hused : p ∈ used
            · obtain ⟨m, hpm⟩ := hused
              rcases lt_trichotomy m j with hmj | rfl | hjm
              · exact Or.inl ⟨m, hmj, hpm⟩
              · exact Or.inr (Or.inl ⟨hpm, hple⟩)
              · exfalso
                have hgt : ⌊xSeq Δ x₀ m⌋₊ < p :=
                  (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hP_sub m hpm)).1).1
                have hle_m : xSeq Δ x₀ (j + 1) ≤ xSeq Δ x₀ m :=
                  (xSeq_strictMono hΔ1').monotone hjm
                have : ⌊x⌋₊ ≤ ⌊xSeq Δ x₀ m⌋₊ := Nat.floor_mono (hx_lt_j1.le.trans hle_m)
                omega
            · exact Or.inr (Or.inr ⟨⟨hple, hpp, hused⟩, fun h ↦ hpx₀ h.1⟩)
        · rintro (⟨hpx₀, hpp⟩ | ⟨m, hmj, hpm⟩ | ⟨hpm, hple⟩ | ⟨⟨hple, hpp, _⟩, _⟩)
          · exact ⟨hpx₀.trans (Nat.floor_mono hx_lt), hpp⟩
          · have hsub := Finset.mem_filter.mp (hP_sub m hpm)
            have hle_j : xSeq Δ x₀ (m + 1) ≤ xSeq Δ x₀ j :=
              (xSeq_strictMono hΔ1').monotone (Nat.succ_le_of_lt hmj)
            exact ⟨(Finset.mem_Ioc.mp hsub.1).2.trans (Nat.floor_mono (hle_j.trans hj_le)), hsub.2⟩
          · exact ⟨hple, (Finset.mem_filter.mp (hP_sub j hpm)).2⟩
          · exact ⟨hple, hpp⟩
      have hd1 : Disjoint S₀ (UsedPrev ∪ (UsedCur ∪ (Ux \ U₀))) := by
        refine Finset.disjoint_left.mpr fun p hp₀ hp_rest ↦ ?_
        have hle₀ : p ≤ ⌊x₀⌋₊ := (Finset.mem_Iic.mp (Finset.mem_filter.mp hp₀).1)
        simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter,
          Finset.mem_sdiff, Finset.mem_Iic, UsedPrev, UsedCur, Ux, U₀] at hp_rest
        rcases hp_rest with ⟨m, _, hpm⟩ | ⟨hpm, _⟩ | ⟨⟨_, hpp, hnu⟩, hnot⟩
        · exact absurd (hP_gt_x₀ m p hpm) (not_lt.mpr hle₀)
        · exact absurd (hP_gt_x₀ j p hpm) (not_lt.mpr hle₀)
        · exact hnot ⟨hle₀, hpp, hnu⟩
      have hd2 : Disjoint UsedPrev (UsedCur ∪ (Ux \ U₀)) := by
        refine Finset.disjoint_left.mpr fun p hp1 hp2 ↦ ?_
        obtain ⟨m, hmj, hpm⟩ := Finset.mem_biUnion.mp hp1
        have hmj' : m < j := Finset.mem_range.mp hmj
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, UsedCur, Ux] at hp2
        rcases hp2 with ⟨hpj, _⟩ | ⟨⟨_, _, hnu⟩, _⟩
        · exact Finset.disjoint_left.mp (primeBlock_disjoint hΔ1' hmj'.ne)
            (hP_sub m hpm) (hP_sub j hpj)
        · exact hnu ⟨m, hpm⟩
      have hd3 : Disjoint UsedCur (Ux \ U₀) := by
        refine Finset.disjoint_left.mpr fun p hp1 hp2 ↦ ?_
        have hpj : p ∈ P j := (Finset.mem_filter.mp hp1).1
        exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp2).1).2.2 ⟨j, hpj⟩
      have hUsedPrev_sum :
          ∑ p ∈ UsedPrev, χ p * (Real.log (p : ℝ) : ℂ) =
            ∑ m ∈ Finset.range j, u m * ((∑ p ∈ P m, Real.log (p : ℝ) : ℝ) : ℂ) := by
        rw [Finset.sum_biUnion (fun a _ b _ hab ↦
          (primeBlock_disjoint hΔ1' hab).mono (hP_sub a) (hP_sub b))]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Complex.ofReal_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hpp : p.Prime := (Finset.mem_filter.mp (hP_sub m hp)).2
        rw [helsonCharacterOfPrimeValues_prime f hpp, hf_used m p hp]
      have hUnused_sum :
          ∑ p ∈ Ux \ U₀, χ p * (Real.log (p : ℝ) : ℂ) =
            (∑ p ∈ Ux, (-1 : ℂ) ^ (unusedRank used p) * (Real.log (p : ℝ) : ℂ)) -
              (∑ p ∈ U₀, (-1 : ℂ) ^ (unusedRank used p) * (Real.log (p : ℝ) : ℂ)) := by
        rw [Finset.sum_sdiff_eq_sub hU₀_sub]
        congr 1
        · refine Finset.sum_congr rfl fun p hp ↦ ?_
          obtain ⟨_, hpp, hnu⟩ := Finset.mem_filter.mp hp
          rw [helsonCharacterOfPrimeValues_prime f hpp, hf_unused p hpp hnu]
        · refine Finset.sum_congr rfl fun p hp ↦ ?_
          obtain ⟨_, hpp, hnu⟩ := Finset.mem_filter.mp hp
          rw [helsonCharacterOfPrimeValues_prime f hpp, hf_unused p hpp hnu]
      have hRx_eq :
          R x =
            ((∫ y in Ioc (1 : ℝ) x₀, q y) + ∑ p ∈ S₀, χ p * (Real.log (p : ℝ) : ℂ)) +
            (remState j).1 +
            (∫ y in Ioc (xSeq Δ x₀ j) x, q y) +
            (∑ p ∈ UsedCur, χ p * (Real.log (p : ℝ) : ℂ)) +
            (∑ p ∈ Ux \ U₀, χ p * (Real.log (p : ℝ) : ℂ)) := by
        have hsum_sx :
            ∑ p ∈ Sx, χ p * (Real.log (p : ℝ) : ℂ) =
              (∑ p ∈ S₀, χ p * (Real.log (p : ℝ) : ℂ)) +
              (∑ m ∈ Finset.range j, u m * ((∑ p ∈ P m, Real.log (p : ℝ) : ℝ) : ℂ)) +
              (∑ p ∈ UsedCur, χ p * (Real.log (p : ℝ) : ℂ)) +
              (∑ p ∈ Ux \ U₀, χ p * (Real.log (p : ℝ) : ℂ)) := by
          rw [hSx_part, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_union hd3,
            hUsedPrev_sum]
          ring
        change (∫ y in Ioc (1 : ℝ) x, q y) + ∑ p ∈ Sx, χ p * (Real.log (p : ℝ) : ℂ) = _
        rw [hint_split, hsum_sx, hrem_eq j]
        ring
      have hb1 : ‖(∫ y in Ioc (1 : ℝ) x₀, q y) + ∑ p ∈ S₀, χ p * (Real.log (p : ℝ) : ℂ)‖ ≤
          C_init := by
        refine (norm_add_le _ _).trans (add_le_add (norm_integral_le_integral_norm _) ?_)
        refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun p hp ↦ ?_)
        have hpp : p.Prime := (Finset.mem_filter.mp hp).2
        rw [norm_mul, hχ.norm_eq_one hpp.ne_zero, one_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast hpp.one_lt.le))]
      have hlog_x_nn : 0 ≤ Real.log x := Real.log_nonneg hx1
      have hb2 : ‖(remState j).1‖ ≤ Real.log x :=
        (remState j).2.trans (Real.log_le_log (by linarith) hj_le)
      have hΔj_le : Δ (xSeq Δ x₀ j) ≤ B * x ^ α * (Real.log x) ^ k := by
        calc Δ (xSeq Δ x₀ j)
            ≤ B * (xSeq Δ x₀ j) ^ α * (Real.log (xSeq Δ x₀ j)) ^ k :=
              hΔ_upper (xSeq Δ x₀ j) (le_trans hx₀_X₀ hj_ge_x₀)
          _ ≤ B * x ^ α * (Real.log x) ^ k := by
              have h1 : (xSeq Δ x₀ j) ^ α ≤ x ^ α :=
                Real.rpow_le_rpow (by linarith) hj_le hα0.le
              have h2 : (Real.log (xSeq Δ x₀ j)) ^ k ≤ (Real.log x) ^ k :=
                pow_le_pow_left₀ (Real.log_nonneg (by linarith))
                  (Real.log_le_log (by linarith) hj_le) k
              have h3 : B * (xSeq Δ x₀ j) ^ α ≤ B * x ^ α :=
                mul_le_mul_of_nonneg_left h1 hB.le
              exact mul_le_mul h3 h2 (pow_nonneg (Real.log_nonneg (by linarith)) k) (by positivity)
      have hb3 : ‖∫ y in Ioc (xSeq Δ x₀ j) x, q y‖ ≤ (c / 4) * B * x ^ α * (Real.log x) ^ k := by
        have hle := MeasureTheory.norm_setIntegral_le_of_norm_le_const (μ := volume)
          (s := Ioc (xSeq Δ x₀ j) x) (C := c / 4) measure_Ioc_lt_top
          (fun y hy ↦ hq_bound y (le_trans hj_ge_x₀ hy.1.le))
        rw [Real.volume_real_Ioc_of_le hj_le] at hle
        have hxdiff : x - xSeq Δ x₀ j ≤ Δ (xSeq Δ x₀ j) := by
          have : xSeq Δ x₀ (j + 1) = xSeq Δ x₀ j + Δ (xSeq Δ x₀ j) := rfl
          linarith
        calc ‖∫ y in Ioc (xSeq Δ x₀ j) x, q y‖
            ≤ (c / 4) * (x - xSeq Δ x₀ j) := hle
          _ ≤ (c / 4) * Δ (xSeq Δ x₀ j) := mul_le_mul_of_nonneg_left hxdiff hc4.le
          _ ≤ (c / 4) * (B * x ^ α * (Real.log x) ^ k) := mul_le_mul_of_nonneg_left hΔj_le hc4.le
          _ = (c / 4) * B * x ^ α * (Real.log x) ^ k := by ring
      have hb4 : ‖∑ p ∈ UsedCur, χ p * (Real.log (p : ℝ) : ℂ)‖ ≤
          2 * B * x ^ α * (Real.log x) ^ (k + 1) := by
        have hcard : (UsedCur.card : ℝ) ≤ 2 * Δ (xSeq Δ x₀ j) := by
          have hsub : UsedCur ⊆ Finset.Ioc ⌊xSeq Δ x₀ j⌋₊ ⌊xSeq Δ x₀ (j + 1)⌋₊ :=
            (Finset.filter_subset _ _).trans ((hP_sub j).trans (Finset.filter_subset _ _))
          have hc1 : UsedCur.card ≤ ⌊xSeq Δ x₀ (j + 1)⌋₊ - ⌊xSeq Δ x₀ j⌋₊ := by
            simpa [Nat.card_Ioc] using Finset.card_le_card hsub
          have hfl_le : ⌊xSeq Δ x₀ j⌋₊ ≤ ⌊xSeq Δ x₀ (j + 1)⌋₊ :=
            Nat.floor_mono ((xSeq_strictMono hΔ1').monotone (Nat.le_succ j))
          have h1 : (UsedCur.card : ℝ) ≤ (⌊xSeq Δ x₀ (j + 1)⌋₊ : ℝ) - (⌊xSeq Δ x₀ j⌋₊ : ℝ) := by
            rw [← Nat.cast_sub hfl_le]; exact_mod_cast hc1
          have h2 : (⌊xSeq Δ x₀ (j + 1)⌋₊ : ℝ) ≤ xSeq Δ x₀ j + Δ (xSeq Δ x₀ j) :=
            Nat.floor_le (by linarith [hΔ1' _ hj_ge_x₀])
          have h3 : xSeq Δ x₀ j - 1 < (⌊xSeq Δ x₀ j⌋₊ : ℝ) := by
            linarith [Nat.lt_floor_add_one (xSeq Δ x₀ j)]
          have h4 : 1 ≤ Δ (xSeq Δ x₀ j) := hΔ1' _ hj_ge_x₀
          linarith
        calc ‖∑ p ∈ UsedCur, χ p * (Real.log (p : ℝ) : ℂ)‖
            ≤ ∑ p ∈ UsedCur, ‖χ p * (Real.log (p : ℝ) : ℂ)‖ := norm_sum_le _ _
          _ ≤ ∑ _p ∈ UsedCur, Real.log x := by
              refine Finset.sum_le_sum fun p hp ↦ ?_
              have hpp : p.Prime := (Finset.mem_filter.mp (hP_sub j (Finset.mem_filter.mp hp).1)).2
              have hple : (p : ℝ) ≤ x :=
                le_trans (Nat.cast_le.mpr (Finset.mem_filter.mp hp).2) (Nat.floor_le (by linarith))
              rw [norm_mul, hχ.norm_eq_one hpp.ne_zero, one_mul, Complex.norm_real,
                Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast hpp.one_lt.le))]
              exact Real.log_le_log (by exact_mod_cast hpp.pos) hple
          _ = (UsedCur.card : ℝ) * Real.log x := by simp
          _ ≤ (2 * Δ (xSeq Δ x₀ j)) * Real.log x := mul_le_mul_of_nonneg_right hcard hlog_x_nn
          _ ≤ (2 * (B * x ^ α * (Real.log x) ^ k)) * Real.log x := by gcongr
          _ = 2 * B * x ^ α * (Real.log x) ^ (k + 1) := by rw [pow_succ]; ring
      have hb5 : ‖∑ p ∈ Ux \ U₀, χ p * (Real.log (p : ℝ) : ℂ)‖ ≤ 2 * Real.log x := by
        rw [hUnused_sum]
        have hx2 : 2 ≤ x := le_trans hx₀2 hx_lt
        have hmx : max (⌊x⌋₊ : ℝ) 2 ≤ x := max_le (Nat.floor_le (by linarith)) hx2
        have hmx₀ : max (⌊x₀⌋₊ : ℝ) 2 ≤ x :=
          max_le ((Nat.floor_le (by linarith)).trans hx_lt) hx2
        have hind : ∀ N : ℕ,
            ∑ p ∈ (Finset.Iic N).filter (fun p ↦ p.Prime ∧ p ∉ used),
                (-1 : ℂ) ^ (unusedRank used p) * (Real.log (p : ℝ) : ℂ) =
              ∑ p ∈ (Finset.Iic N).filter Nat.Prime,
                Set.indicator usedᶜ
                  (fun p ↦ (-1 : ℂ) ^ (unusedRank used p) * (Real.log (p : ℝ) : ℂ)) p := by
          intro N
          have hflt : (Finset.Iic N).filter (fun p ↦ p.Prime ∧ p ∉ used) =
              ((Finset.Iic N).filter Nat.Prime).filter (fun p ↦ p ∉ used) := by
            ext p; simp [and_assoc]
          rw [hflt, Finset.sum_filter]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          by_cases hp : p ∈ used <;> simp [Set.indicator, hp]
        have h1 : ‖∑ p ∈ Ux, (-1 : ℂ) ^ (unusedRank used p) * (Real.log (p : ℝ) : ℂ)‖ ≤
            Real.log x := by
          rw [show Ux = (Finset.Iic ⌊x⌋₊).filter (fun p ↦ p.Prime ∧ p ∉ used) from rfl,
            hind ⌊x⌋₊]
          exact (norm_sum_unused_primes_le used ⌊x⌋₊).trans
            (Real.log_le_log (lt_of_lt_of_le (by norm_num) (le_max_right _ _)) hmx)
        have h2 : ‖∑ p ∈ U₀, (-1 : ℂ) ^ (unusedRank used p) * (Real.log (p : ℝ) : ℂ)‖ ≤
            Real.log x := by
          rw [show U₀ = (Finset.Iic ⌊x₀⌋₊).filter (fun p ↦ p.Prime ∧ p ∉ used) from rfl,
            hind ⌊x₀⌋₊]
          exact (norm_sum_unused_primes_le used ⌊x₀⌋₊).trans
            (Real.log_le_log (lt_of_lt_of_le (by norm_num) (le_max_right _ _)) hmx₀)
        linarith [norm_sub_le
          (∑ p ∈ Ux, (-1 : ℂ) ^ (unusedRank used p) * (Real.log (p : ℝ) : ℂ))
          (∑ p ∈ U₀, (-1 : ℂ) ^ (unusedRank used p) * (Real.log (p : ℝ) : ℂ))]
      have hlog_le_pow : Real.log x ≤ x ^ α * (Real.log x + 1) ^ (k + 1) := by
        have h1 : 1 ≤ x ^ α := Real.one_le_rpow hx1 hα0.le
        have h2 : Real.log x ≤ (Real.log x + 1) ^ (k + 1) :=
          le_trans (by linarith) (le_self_pow₀ (by linarith) (Nat.succ_ne_zero k))
        nlinarith
      have hpow_k : x ^ α * (Real.log x) ^ k ≤ x ^ α * (Real.log x + 1) ^ (k + 1) := by
        have h1 : (Real.log x) ^ k ≤ (Real.log x + 1) ^ k :=
          pow_le_pow_left₀ hlog_x_nn (by linarith) k
        have h2 : (Real.log x + 1) ^ k ≤ (Real.log x + 1) ^ (k + 1) := by
          rw [pow_succ]; nlinarith [pow_nonneg (by linarith : 0 ≤ Real.log x + 1) k]
        exact mul_le_mul_of_nonneg_left (h1.trans h2) (Real.rpow_nonneg (by linarith) α)
      have hpow_k1 : x ^ α * (Real.log x) ^ (k + 1) ≤ x ^ α * (Real.log x + 1) ^ (k + 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_x_nn (by linarith) (k + 1))
          (Real.rpow_nonneg (by linarith) α)
      have htot : ‖R x‖ ≤ C_init + Real.log x + (c / 4) * B * x ^ α * (Real.log x) ^ k +
          2 * B * x ^ α * (Real.log x) ^ (k + 1) + 2 * Real.log x := by
        rw [hRx_eq]
        have t1 := norm_add_le
          (((∫ y in Ioc (1 : ℝ) x₀, q y) + ∑ p ∈ S₀, χ p * (Real.log (p : ℝ) : ℂ)) +
            (remState j).1 + (∫ y in Ioc (xSeq Δ x₀ j) x, q y) +
            (∑ p ∈ UsedCur, χ p * (Real.log (p : ℝ) : ℂ)))
          (∑ p ∈ Ux \ U₀, χ p * (Real.log (p : ℝ) : ℂ))
        have t2 := norm_add_le
          (((∫ y in Ioc (1 : ℝ) x₀, q y) + ∑ p ∈ S₀, χ p * (Real.log (p : ℝ) : ℂ)) +
            (remState j).1 + (∫ y in Ioc (xSeq Δ x₀ j) x, q y))
          (∑ p ∈ UsedCur, χ p * (Real.log (p : ℝ) : ℂ))
        have t3 := norm_add_le
          (((∫ y in Ioc (1 : ℝ) x₀, q y) + ∑ p ∈ S₀, χ p * (Real.log (p : ℝ) : ℂ)) +
            (remState j).1)
          (∫ y in Ioc (xSeq Δ x₀ j) x, q y)
        have t4 := norm_add_le
          ((∫ y in Ioc (1 : ℝ) x₀, q y) + ∑ p ∈ S₀, χ p * (Real.log (p : ℝ) : ℂ))
          (remState j).1
        linarith
      dsimp only [K]
      nlinarith [mul_le_mul_of_nonneg_left hpow_ge1 hC_init_nn,
        mul_le_mul_of_nonneg_left hpow_k (by positivity : 0 ≤ (c / 4) * B),
        mul_le_mul_of_nonneg_left hpow_k1 (by positivity : 0 ≤ 2 * B)]
  -- Measurability of R on Ioi 1.
  have hR_meas : AEStronglyMeasurable R (volume.restrict (Ioi (1 : ℝ))) := by
    have h1 : ContinuousOn (fun x : ℝ ↦ ∫ y in Ioc (1 : ℝ) x, q y) (Ioi (1 : ℝ)) := by
      intro x hx
      set M : ℝ := x + 1
      have hInt : IntegrableOn q (Icc (1 : ℝ) M) volume :=
        hq_loc.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc
      have hcont := intervalIntegral.continuousOn_primitive hInt
      exact (hcont.continuousAt (Icc_mem_nhds hx (by dsimp only [M]; linarith))).continuousWithinAt
    have h2 : Measurable (fun x : ℝ ↦
        ∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime, χ p * (Real.log (p : ℝ) : ℂ)) :=
      (measurable_of_countable (fun n : ℕ ↦
        ∑ p ∈ (Finset.Iic n).filter Nat.Prime, χ p * (Real.log (p : ℝ) : ℂ))).comp
        Nat.measurable_floor
    exact (h1.aestronglyMeasurable measurableSet_Ioi).add h2.aestronglyMeasurable
  set h : ℂ → ℂ := fun s ↦ s * ∫ x in Ioi (1 : ℝ), R x * (x : ℂ) ^ (-s - 1)
  refine ⟨χ, hχ, h, analyticOnNhd_mellin_of_bound hK_nn hR_meas hR_bound, fun s hs ↦ ?_⟩
  obtain ⟨hI₁_int, hI₁_eq⟩ := abel_integral_part hq_loc hq_lim hs
  have hI₂_eq := abel_prime_part hχ hs
  have hR_int : IntegrableOn (fun x : ℝ ↦ R x * (x : ℂ) ^ (-s - 1)) (Ioi (1 : ℝ)) volume := by
    have hre : 1 < s.re := (mem_rightHalfPlane_iff).mp hs
    have hdom : IntegrableOn (fun x : ℝ ↦ K * (x ^ (α - s.re - 1) * (Real.log x + 1) ^ (k + 1)))
        (Ioi (1 : ℝ)) volume :=
      (integrableOn_Ioi_rpow_mul_log_add_one_pow (by linarith) (k + 1)).const_mul K
    have hcp : AEStronglyMeasurable (fun x : ℝ ↦ (x : ℂ) ^ (-s - 1))
        (volume.restrict (Ioi (1 : ℝ))) :=
      ContinuousOn.aestronglyMeasurable (fun x (hx : 1 < x) ↦
        (Complex.continuousAt_ofReal_cpow_const x (-s - 1)
          (Or.inr (ne_of_gt (lt_trans zero_lt_one hx)))).continuousWithinAt) measurableSet_Ioi
    refine hdom.mono' (hR_meas.mul hcp) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := lt_trans zero_lt_one hx
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]
    calc ‖R x‖ * x ^ (-s.re - 1)
        ≤ (K * x ^ α * (Real.log x + 1) ^ (k + 1)) * x ^ (-s.re - 1) :=
          mul_le_mul_of_nonneg_right (hR_bound x hx.le) (Real.rpow_nonneg hx0.le _)
      _ = K * ((x ^ α * x ^ (-s.re - 1)) * (Real.log x + 1) ^ (k + 1)) := by ring
      _ = K * (x ^ (α - s.re - 1) * (Real.log x + 1) ^ (k + 1)) := by
          rw [← Real.rpow_add hx0]; ring_nf
  have hI₂_int : IntegrableOn
      (fun x : ℝ ↦ (∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime,
        χ p * (Real.log (p : ℝ) : ℂ)) * (x : ℂ) ^ (-s - 1)) (Ioi (1 : ℝ)) volume := by
    refine (hR_int.sub hI₁_int).congr (Eventually.of_forall fun x ↦ ?_)
    simp only [Pi.sub_apply, R]
    ring
  have hadd :
      (∫ x in Ioi (1 : ℝ), R x * (x : ℂ) ^ (-s - 1)) =
        (∫ x in Ioi (1 : ℝ), (∫ y in Ioc (1 : ℝ) x, q y) * (x : ℂ) ^ (-s - 1)) +
        (∫ x in Ioi (1 : ℝ), (∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime,
          χ p * (Real.log (p : ℝ) : ℂ)) * (x : ℂ) ^ (-s - 1)) := by
    rw [← integral_add hI₁_int hI₂_int]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only [R]; ring
  dsimp only [h]
  rw [hadd, mul_add, hI₁_eq, hI₂_eq]

end GreedyEngine

section MainLemmas

/-- For any locally integrable $q : [1, \infty) \to \mathbb{C}$ with $q(x) \to 0$ as
$x \to +\infty$, there exists a Helson character $\chi$ such that
$\int_1^\infty q(x) x^{-s}\,dx + \sum_p \chi(p) (\log p) p^{-s}$ extends analytically to
$\Re s > 21 / 40$ (via Baker--Harman--Pintz short-interval prime density). -/
theorem lemma1_unconditional
    {q : ℝ → ℂ} (hq_loc : MeasureTheory.LocallyIntegrableOn q (Set.Ici 1) MeasureTheory.volume)
    (hq_lim : Filter.Tendsto q Filter.atTop (nhds 0)) :
    ∃ χ : ArithmeticFunction ℂ, IsHelsonCharacter χ ∧
      ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h (rightHalfPlane (21 / 40)) ∧
        ∀ s ∈ rightHalfPlane 1,
          (∫ x in Set.Ioi (1 : ℝ), q x * (x : ℂ) ^ (-s)) + primeLogSeries χ s = h s := by
  obtain ⟨c, hc, X₀, hX₀, hsum⟩ := Nat.exists_sum_log_primes_Ioc_add_rpow_twentyOne_fortieths
  refine exists_helsonCharacter_of_shortInterval_sum_log (α := 21 / 40) (B := 1) (k := 0)
    (Δ := fun x ↦ x ^ (21 / 40 : ℝ)) (by norm_num) (by norm_num) hc hX₀ zero_lt_one ?_ ?_ hsum ?_
    hq_loc hq_lim
  · intro x hx
    exact Real.one_le_rpow (by linarith) (by norm_num)
  · intro x _
    simp
  · simpa [div_eq_mul_inv] using
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 21 / 40)).tendsto_div_nhds_zero

/-- Assuming `hRH : RiemannHypothesis`, for any locally integrable $q : [1, \infty) \to \mathbb{C}$
with $q(x) \to 0$ as $x \to +\infty$, there exists a Helson character $\chi$ such that
$\int_1^\infty q(x) x^{-s}\,dx + \sum_p \chi(p) (\log p) p^{-s}$ extends analytically to
$\Re s > 1 / 2$. Proved strictly under standard Lean axioms. -/
theorem lemma1_of_rh
    (hRH : RiemannHypothesis)
    {q : ℝ → ℂ} (hq_loc : MeasureTheory.LocallyIntegrableOn q (Set.Ici 1) MeasureTheory.volume)
    (hq_lim : Filter.Tendsto q Filter.atTop (nhds 0)) :
    ∃ χ : ArithmeticFunction ℂ, IsHelsonCharacter χ ∧
      ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h (rightHalfPlane (1 / 2)) ∧
        ∀ s ∈ rightHalfPlane 1,
          (∫ x in Set.Ioi (1 : ℝ), q x * (x : ℂ) ^ (-s)) + primeLogSeries χ s = h s := by
  obtain ⟨C₀, hC₀, c, hc, X₁, hX₁, hsum⟩ :=
    exists_sum_log_primes_Ioc_sqrt_log_sq_of_riemannHypothesis hRH
  set X₀ : ℝ := max X₁ (max (Real.exp 1) ((1 / C₀) ^ 2))
  have hX₀2 : 2 ≤ X₀ := le_trans hX₁ (le_max_left _ _)
  refine exists_helsonCharacter_of_shortInterval_sum_log (α := 1 / 2) (B := C₀) (k := 2)
    (Δ := fun x ↦ C₀ * Real.sqrt x * (Real.log x) ^ 2) (by norm_num) (by norm_num) hc hX₀2 hC₀
    ?_ ?_ ?_ ?_ hq_loc hq_lim
  · intro x hx
    have hxe : Real.exp 1 ≤ x :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hx)
    have hxc : (1 / C₀) ^ 2 ≤ x :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hx)
    have hlog1 : 1 ≤ Real.log x := by
      simpa using Real.log_le_log (Real.exp_pos 1) hxe
    have hsqrt : 1 / C₀ ≤ Real.sqrt x := by
      have := Real.sqrt_le_sqrt hxc
      rwa [Real.sqrt_sq (by positivity)] at this
    have hmul : 1 ≤ C₀ * Real.sqrt x := by
      have := mul_le_mul_of_nonneg_left hsqrt hC₀.le
      rwa [mul_one_div_cancel hC₀.ne'] at this
    nlinarith [one_le_pow₀ hlog1 (n := 2)]
  · intro x _
    rw [Real.sqrt_eq_rpow]
  · intro x hx
    exact hsum x (le_trans (le_max_left _ _) hx)
  · have hsqrt_top : Tendsto (fun x : ℝ ↦ (C₀ * Real.sqrt x)⁻¹) atTop (𝓝 0) :=
      Tendsto.inv_tendsto_atTop
        (Tendsto.const_mul_atTop hC₀ (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2) |>.congr
          fun x ↦ (Real.sqrt_eq_rpow x).symm))
    refine squeeze_zero' ?_ ?_ hsqrt_top
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      have : 0 ≤ Real.log x := Real.log_nonneg hx.le
      positivity
    · filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
      have hlog1 : 1 ≤ Real.log x := by simpa using Real.log_le_log (Real.exp_pos 1) hx
      have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr (lt_of_lt_of_le (Real.exp_pos 1) hx)
      have hlog_pos : 0 < Real.log x := lt_of_lt_of_le zero_lt_one hlog1
      calc Real.log x / (C₀ * Real.sqrt x * (Real.log x) ^ 2)
          = (C₀ * Real.sqrt x * Real.log x)⁻¹ := by
            field_simp [hC₀.ne', hsqrt_pos.ne', hlog_pos.ne']
        _ ≤ (C₀ * Real.sqrt x)⁻¹ := by
            refine inv_anti₀ (by positivity) ?_
            nlinarith [mul_pos hC₀ hsqrt_pos]

/-- For any locally integrable $q : [1, \infty) \to \mathbb{C}$ with $q(x) \to 0$ as
$x \to +\infty$, there exists a Helson character $\chi$ such that
$\int_1^\infty q(x) x^{-s}\,dx + \sum_p \chi(p) (\log p) p^{-s}$ extends analytically to
$\Re s > 1 / 2$, deduced from `lemma1_of_rh` via `PaperLib.RiemannZeta.riemannHypothesis`. -/
theorem lemma1_rh
    {q : ℝ → ℂ} (hq_loc : MeasureTheory.LocallyIntegrableOn q (Set.Ici 1) MeasureTheory.volume)
    (hq_lim : Filter.Tendsto q Filter.atTop (nhds 0)) :
    ∃ χ : ArithmeticFunction ℂ, IsHelsonCharacter χ ∧
      ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h (rightHalfPlane (1 / 2)) ∧
        ∀ s ∈ rightHalfPlane 1,
          (∫ x in Set.Ioi (1 : ℝ), q x * (x : ℂ) ^ (-s)) + primeLogSeries χ s = h s :=
  lemma1_of_rh PaperLib.RiemannZeta.riemannHypothesis hq_loc hq_lim

end MainLemmas

end Papers.arxiv_2106_15949
