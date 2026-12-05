module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulia Belluccini, Martín López-García,
   Grant Lythe, Carmen Molina-París, "A multi-stage model of cell proliferation and death:
   tracking cell divisions with Erlang distributions", arXiv:2112.00371 (v1),
   https://arxiv.org/abs/2112.00371. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gamma
public import Papers.arxiv_2112_00371.Generations

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Comparison with the Cyton Model

Formalizes Section 3.2, Section 3.2.1 (exponential division and death
clocks), and Section 3.2.2 (Erlang division clock and exponential death clock) of Belluccini,
López-García, Lythe, and Molina-París (`arXiv:2112.00371v1`).

## Main declarations

- `cytonDivRate`, `cytonDieRate`: per-unit-time division and death fluxes $n^{\mathrm{div}}_g(t)$
  and $n^{\mathrm{die}}_g(t)$.
- `IsCytonODESol`, `IsCytonODESolOnIci`, `eqOn_Ici_of_isCytonODESolOnIci`: differential equations
  governing the expected generation counts $\widetilde{M}^g(t)$ and uniqueness on $[0, +\infty)$.
- `cytonRates_exp_eq`, `expGenMean_isCytonODESolOnIci`,
  `eqOn_Ici_expGenMean_of_isCytonODESolOnIci`: equivalence between the single-stage model
  ($N_g = 1$) and the Cyton model with exponential clocks (`Exponential time to division and
  death`, Section 3.2.1).
- `cytonRates_erlang_eq`, `erlangGenMean_isCytonODESolOnIci`,
  `eqOn_Ici_erlangGenMean_of_isCytonODESolOnIci`: equivalence between the generation-independent
  multi-stage model and the Cyton model with an Erlang division clock and exponential death clock
  (`Erlang time to division and exponential time to death`, Section 3.2.2).

## Source correspondence

- Eqs.,,,:
  `cytonDivRate`, `cytonDieRate`.
- Eqs.,: `IsCytonODESol`, `IsCytonODESolOnIci`,
  `eqOn_Ici_of_isCytonODESolOnIci`.
- Section 3.2.1 (pp. 10–11): `cytonRates_exp_eq`, `expGenMean_isCytonODESolOnIci`,
  `eqOn_Ici_expGenMean_of_isCytonODESolOnIci`.
- Section 3.2.2 (pp. 11–12): `cytonRates_erlang_eq`, `erlangGenMean_isCytonODESolOnIci`,
  `eqOn_Ici_erlangGenMean_of_isCytonODESolOnIci`, `cytonRates_erlang_zero_erratum_counterexample`.

## Formalization Notes

In Section 3.2.2 (`main.tex:693`), the printed intermediate identity for $M^0_N(t)$ omits the
initial count $C_0$ and writes $\lambda^N$ instead of $\lambda^{N-1}$.
`cytonRates_erlang_eq` uses the exact formula from `\label{M^g_j}`, and
`cytonRates_erlang_zero_erratum_counterexample` proves a concrete counterexample at
$N = 2, C_0 = 1, \lambda = 2, \mu = 0, t = 1$ (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2112_00371

open Finset MeasureTheory ProbabilityTheory Set

/-! ### General Cyton model renewal fluxes and ODEs -/

/-- Number of cells in generation $g \ge 0$ dividing per unit time at time $t \ge 0$ in the Cyton
model with initial count $C_0$, progressor fractions $\gamma_g$, division densities $\phi_g$,
and death densities $\psi_g$. -/
noncomputable def cytonDivRate (C0 : ℝ) (gamma : ℕ → ℝ) (phi psi : ℕ → ℝ → ℝ) :
    ℕ → ℝ → ℝ
  | 0, t => gamma 0 * C0 * (1 - ∫ s in (0 : ℝ)..t, psi 0 s) * phi 0 t
  | g + 1, t =>
    2 * gamma (g + 1) *
      ∫ s in (0 : ℝ)..t,
        cytonDivRate C0 gamma phi psi g s *
          (1 - ∫ l in (0 : ℝ)..(t - s), psi (g + 1) l) * phi (g + 1) (t - s)

lemma cytonDivRate_zero_def (C0 : ℝ) (gamma : ℕ → ℝ) (phi psi : ℕ → ℝ → ℝ) (t : ℝ) :
    cytonDivRate C0 gamma phi psi 0 t =
      gamma 0 * C0 * (1 - ∫ s in (0 : ℝ)..t, psi 0 s) * phi 0 t := by
  unfold cytonDivRate; rfl

lemma cytonDivRate_succ_def (C0 : ℝ) (gamma : ℕ → ℝ) (phi psi : ℕ → ℝ → ℝ) (g : ℕ) (t : ℝ) :
    cytonDivRate C0 gamma phi psi (g + 1) t =
      2 * gamma (g + 1) *
        ∫ s in (0 : ℝ)..t,
          cytonDivRate C0 gamma phi psi g s *
            (1 - ∫ l in (0 : ℝ)..(t - s), psi (g + 1) l) * phi (g + 1) (t - s) := by
  simp only [cytonDivRate]

/-- Number of cells in generation $g \ge 0$ dying per unit time at time $t \ge 0$ in the Cyton
model. -/
noncomputable def cytonDieRate (C0 : ℝ) (gamma : ℕ → ℝ) (phi psi : ℕ → ℝ → ℝ) :
    ℕ → ℝ → ℝ
  | 0, t => C0 * (1 - gamma 0 * ∫ s in (0 : ℝ)..t, phi 0 s) * psi 0 t
  | g + 1, t =>
    2 *
      ∫ s in (0 : ℝ)..t,
        cytonDivRate C0 gamma phi psi g s *
          (1 - gamma (g + 1) * ∫ l in (0 : ℝ)..(t - s), phi (g + 1) l) * psi (g + 1) (t - s)

lemma cytonDieRate_zero_def (C0 : ℝ) (gamma : ℕ → ℝ) (phi psi : ℕ → ℝ → ℝ) (t : ℝ) :
    cytonDieRate C0 gamma phi psi 0 t =
      C0 * (1 - gamma 0 * ∫ s in (0 : ℝ)..t, phi 0 s) * psi 0 t := by
  unfold cytonDieRate; rfl

lemma cytonDieRate_succ_def (C0 : ℝ) (gamma : ℕ → ℝ) (phi psi : ℕ → ℝ → ℝ) (g : ℕ) (t : ℝ) :
    cytonDieRate C0 gamma phi psi (g + 1) t =
      2 *
        ∫ s in (0 : ℝ)..t,
          cytonDivRate C0 gamma phi psi g s *
            (1 - gamma (g + 1) * ∫ l in (0 : ℝ)..(t - s), phi (g + 1) l) *
            psi (g + 1) (t - s) := by
  simp only [cytonDieRate]

/-- Differential equations governing the expected number of cells $\widetilde{M}^g(t)$ in
each generation in the Cyton model on all of $\mathbb{R}$. -/
def IsCytonODESol (C0 : ℝ) (gamma : ℕ → ℝ) (phi psi : ℕ → ℝ → ℝ)
    (Mtilde : ℕ → ℝ → ℝ) : Prop :=
  (∀ t : ℝ,
    HasDerivAt (Mtilde 0)
      (-(cytonDivRate C0 gamma phi psi 0 t + cytonDieRate C0 gamma phi psi 0 t)) t) ∧
  (∀ (g : ℕ) (t : ℝ),
    HasDerivAt (Mtilde (g + 1))
      (2 * cytonDivRate C0 gamma phi psi g t -
        cytonDivRate C0 gamma phi psi (g + 1) t -
        cytonDieRate C0 gamma phi psi (g + 1) t) t)

/-- Differential equations governing $\widetilde{M}^g(t)$ for $t \in [0, +\infty)$. -/
def IsCytonODESolOnIci (C0 : ℝ) (gamma : ℕ → ℝ) (phi psi : ℕ → ℝ → ℝ)
    (Mtilde : ℕ → ℝ → ℝ) : Prop :=
  (∀ t : ℝ, 0 ≤ t →
    HasDerivWithinAt (Mtilde 0)
      (-(cytonDivRate C0 gamma phi psi 0 t + cytonDieRate C0 gamma phi psi 0 t))
      (Set.Ici 0) t) ∧
  (∀ (g : ℕ) (t : ℝ), 0 ≤ t →
    HasDerivWithinAt (Mtilde (g + 1))
      (2 * cytonDivRate C0 gamma phi psi g t -
        cytonDivRate C0 gamma phi psi (g + 1) t -
        cytonDieRate C0 gamma phi psi (g + 1) t)
      (Set.Ici 0) t)

lemma isCytonODESol_def (C0 : ℝ) (gamma : ℕ → ℝ) (phi psi : ℕ → ℝ → ℝ)
    (Mtilde : ℕ → ℝ → ℝ) :
    IsCytonODESol C0 gamma phi psi Mtilde ↔
      (∀ t : ℝ,
        HasDerivAt (Mtilde 0)
          (-(cytonDivRate C0 gamma phi psi 0 t + cytonDieRate C0 gamma phi psi 0 t)) t) ∧
      (∀ (g : ℕ) (t : ℝ),
        HasDerivAt (Mtilde (g + 1))
          (2 * cytonDivRate C0 gamma phi psi g t -
            cytonDivRate C0 gamma phi psi (g + 1) t -
            cytonDieRate C0 gamma phi psi (g + 1) t) t) := Iff.rfl

lemma isCytonODESolOnIci_def (C0 : ℝ) (gamma : ℕ → ℝ) (phi psi : ℕ → ℝ → ℝ)
    (Mtilde : ℕ → ℝ → ℝ) :
    IsCytonODESolOnIci C0 gamma phi psi Mtilde ↔
      (∀ t : ℝ, 0 ≤ t →
        HasDerivWithinAt (Mtilde 0)
          (-(cytonDivRate C0 gamma phi psi 0 t + cytonDieRate C0 gamma phi psi 0 t))
          (Set.Ici 0) t) ∧
      (∀ (g : ℕ) (t : ℝ), 0 ≤ t →
        HasDerivWithinAt (Mtilde (g + 1))
          (2 * cytonDivRate C0 gamma phi psi g t -
            cytonDivRate C0 gamma phi psi (g + 1) t -
            cytonDieRate C0 gamma phi psi (g + 1) t)
          (Set.Ici 0) t) := Iff.rfl

/-- Any global solution of the Cyton ODEs restricts to a solution on $[0, +\infty)$. -/
theorem isCytonODESolOnIci_of_isCytonODESol {C0 : ℝ} {gamma : ℕ → ℝ} {phi psi : ℕ → ℝ → ℝ}
    {Mtilde : ℕ → ℝ → ℝ} (h : IsCytonODESol C0 gamma phi psi Mtilde) :
    IsCytonODESolOnIci C0 gamma phi psi Mtilde :=
  ⟨fun t _ ↦ (h.1 t).hasDerivWithinAt, fun g t _ ↦ (h.2 g t).hasDerivWithinAt⟩

/-- Uniqueness on $[0, +\infty)$ for solutions of the Cyton ODE system with matching initial
conditions at $t = 0$. -/
theorem eqOn_Ici_of_isCytonODESolOnIci {C0 : ℝ} {gamma : ℕ → ℝ} {phi psi : ℕ → ℝ → ℝ}
    {Mtilde1 Mtilde2 : ℕ → ℝ → ℝ}
    (h1 : IsCytonODESolOnIci C0 gamma phi psi Mtilde1)
    (h2 : IsCytonODESolOnIci C0 gamma phi psi Mtilde2)
    (h0 : ∀ g : ℕ, Mtilde1 g 0 = Mtilde2 g 0) (g : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    Mtilde1 g t = Mtilde2 g t := by
  let d : ℝ → ℝ := fun u ↦ Mtilde1 g u - Mtilde2 g u
  have hderiv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt d 0 (Set.Ici 0) s := by
    intro s hs
    cases g with
    | zero =>
      convert (h1.1 s hs).sub (h2.1 s hs) using 1
      ring
    | succ g =>
      convert (h1.2 g s hs).sub (h2.2 g s hs) using 1
      ring
  have hanti : AntitoneOn d (Set.Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun s hs ↦ (hderiv s hs).continuousWithinAt)
      (fun s hs ↦ (hderiv s (interior_subset hs)).mono interior_subset) (fun _ _ ↦ le_rfl)
  have hmono : MonotoneOn d (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun s hs ↦ (hderiv s hs).continuousWithinAt)
      (fun s hs ↦ (hderiv s (interior_subset hs)).mono interior_subset) (fun _ _ ↦ le_rfl)
  have h0_mem : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr le_rfl
  have hd_eq : d t = d 0 :=
    le_antisymm (hanti h0_mem ht ht) (hmono h0_mem ht ht)
  have hd0 : d 0 = 0 := sub_eq_zero.mpr (h0 g)
  exact sub_eq_zero.mp (hd_eq.trans hd0)

/-! ### Survival integrals for exponential and Erlang clocks -/

private lemma exponentialPDFReal_eq_of_nonneg {r x : ℝ} (hx : 0 ≤ x) :
    exponentialPDFReal r x = r * Real.exp (-r * x) := by
  unfold exponentialPDFReal
  have h1 : (1 : ℝ) = ((1 : ℕ) : ℝ) := Nat.cast_one.symm
  rw [h1, TauCeti.Probability.gammaPDFReal_nat_eq le_rfl hx]
  simp

private lemma one_sub_integral_exponentialPDFReal (r t : ℝ) (ht : 0 ≤ t) :
    1 - (∫ s in (0 : ℝ)..t, exponentialPDFReal r s) = Real.exp (-r * t) := by
  have hcongr : Set.EqOn (exponentialPDFReal r) (fun s ↦ r * Real.exp (-r * s))
      (Set.uIcc 0 t) := by
    intro s hs
    rw [Set.uIcc_of_le ht] at hs
    exact exponentialPDFReal_eq_of_nonneg hs.1
  rw [intervalIntegral.integral_congr hcongr]
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun u : ℝ ↦ -Real.exp (-r * u)) (r * Real.exp (-r * s)) s := by
    intro s _
    have hd : HasDerivAt (fun u : ℝ ↦ Real.exp (-r * u))
        (Real.exp (-r * s) * (-r)) s := by
      simpa using ((hasDerivAt_id s).const_mul (-r)).exp
    convert hd.neg using 1
    ring
  have hint : Continuous (fun s : ℝ ↦ r * Real.exp (-r * s)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint.intervalIntegrable 0 t)]
  simp

private lemma hasDerivAt_erlangNegTail (N : ℕ) (hN : 0 < N) (lam s : ℝ) :
    HasDerivAt
      (fun u : ℝ ↦ -Real.exp (-lam * u) *
        ∑ j ∈ Finset.range N, (lam * u) ^ j / (j.factorial : ℝ))
      (lam ^ N / ((N - 1).factorial : ℝ) * s ^ (N - 1) * Real.exp (-lam * s)) s := by
  have hexp : HasDerivAt (fun u : ℝ ↦ -Real.exp (-lam * u))
      (lam * Real.exp (-lam * s)) s := by
    have hd : HasDerivAt (fun u : ℝ ↦ Real.exp (-lam * u))
        (Real.exp (-lam * s) * (-lam)) s := by
      simpa using ((hasDerivAt_id s).const_mul (-lam)).exp
    convert hd.neg using 1; ring
  have hsum : HasDerivAt
      (fun u : ℝ ↦ ∑ j ∈ Finset.range N, (lam * u) ^ j / (j.factorial : ℝ))
      (∑ j ∈ Finset.range N,
        if j = 0 then (0 : ℝ) else lam * (lam * s) ^ (j - 1) / ((j - 1).factorial : ℝ)) s := by
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    cases j with
    | zero =>
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, ↓reduceIte]
      exact hasDerivAt_const s (1 : ℝ)
    | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel]
      have hlin : HasDerivAt (fun u : ℝ ↦ lam * u) (lam * 1) s :=
        (hasDerivAt_id s).const_mul lam
      have hpow := ((hlin.pow (m + 1)).div_const ((m + 1).factorial : ℝ))
      convert hpow using 1
      have hfac : ((m + 1).factorial : ℝ) = ((m : ℝ) + 1) * (m.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      rw [hfac]
      have hm_ne : (m : ℝ) + 1 ≠ 0 := by positivity
      have hfac_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      simp only [Nat.add_sub_cancel]
      field_simp
      push_cast
      ring
  have hprod := hexp.mul hsum
  convert hprod using 1
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, (Nat.sub_add_cancel hN).symm⟩
  simp only [Nat.add_sub_cancel]
  have hsum_diff :
      (∑ j ∈ Finset.range (M + 1), (lam * s) ^ j / (j.factorial : ℝ)) -
      (∑ j ∈ Finset.range (M + 1),
        if j = 0 then (0 : ℝ) else (lam * s) ^ (j - 1) / ((j - 1).factorial : ℝ)) =
      (lam * s) ^ M / (M.factorial : ℝ) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [↓reduceIte, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      Nat.add_sub_cancel]
    ring
  have hfac_sum :
      (∑ j ∈ Finset.range (M + 1),
        if j = 0 then (0 : ℝ) else lam * (lam * s) ^ (j - 1) / ((j - 1).factorial : ℝ)) =
      lam * ∑ j ∈ Finset.range (M + 1),
        if j = 0 then (0 : ℝ) else (lam * s) ^ (j - 1) / ((j - 1).factorial : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  rw [hfac_sum]
  calc lam ^ (M + 1) / (M.factorial : ℝ) * s ^ M * Real.exp (-lam * s)
      = lam * Real.exp (-lam * s) * ((lam * s) ^ M / (M.factorial : ℝ)) := by
        rw [mul_pow, pow_succ']; ring
    _ = lam * Real.exp (-lam * s) *
          ((∑ j ∈ Finset.range (M + 1), (lam * s) ^ j / (j.factorial : ℝ)) -
           ∑ j ∈ Finset.range (M + 1),
             if j = 0 then (0 : ℝ) else (lam * s) ^ (j - 1) / ((j - 1).factorial : ℝ)) := by
        rw [hsum_diff]
    _ = lam * Real.exp (-lam * s) *
          (∑ j ∈ Finset.range (M + 1), (lam * s) ^ j / (j.factorial : ℝ)) +
        -Real.exp (-lam * s) *
          (lam * ∑ j ∈ Finset.range (M + 1),
            if j = 0 then (0 : ℝ) else (lam * s) ^ (j - 1) / ((j - 1).factorial : ℝ)) := by
        ring

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    (∫ x in a..b, ∑ j ∈ s, f j x) = ∑ j ∈ s, ∫ x in a..b, f j x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    have hfi : IntervalIntegrable (f i) MeasureTheory.volume a b :=
      hf i (Finset.mem_insert_self i s)
    have hfs : IntervalIntegrable (fun x ↦ ∑ j ∈ s, f j x) MeasureTheory.volume a b :=
      (IntervalIntegrable.sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)).congr
        fun x _ ↦ Finset.sum_apply x s f
    rw [intervalIntegral.integral_add hfi hfs, ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))]

private lemma one_sub_integral_gammaPDFReal_nat (N : ℕ) (hN : 0 < N) (lam t : ℝ) (ht : 0 ≤ t) :
    1 - (∫ s in (0 : ℝ)..t, gammaPDFReal (N : ℝ) lam s) =
      Real.exp (-lam * t) * ∑ j ∈ Finset.range N, (lam * t) ^ j / (j.factorial : ℝ) := by
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hN)
  have hcongr : Set.EqOn (gammaPDFReal (N : ℝ) lam)
      (fun s ↦ lam ^ N / ((N - 1).factorial : ℝ) * s ^ (N - 1) * Real.exp (-lam * s))
      (Set.uIcc 0 t) := by
    intro s hs
    rw [Set.uIcc_of_le ht] at hs
    rw [TauCeti.Probability.gammaPDFReal_nat_eq hN1 hs.1]
    ring_nf
  rw [intervalIntegral.integral_congr hcongr]
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt
        (fun u : ℝ ↦ -Real.exp (-lam * u) *
          ∑ j ∈ Finset.range N, (lam * u) ^ j / (j.factorial : ℝ))
        (lam ^ N / ((N - 1).factorial : ℝ) * s ^ (N - 1) * Real.exp (-lam * s)) s :=
    fun s _ ↦ hasDerivAt_erlangNegTail N hN lam s
  have hint : Continuous (fun s : ℝ ↦
      lam ^ N / ((N - 1).factorial : ℝ) * s ^ (N - 1) * Real.exp (-lam * s)) := by fun_prop
  have hzero_sum : (∑ j ∈ Finset.range N, (lam * 0) ^ j / (j.factorial : ℝ)) = 1 := by
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, (Nat.sub_add_cancel hN).symm⟩
    rw [Finset.sum_range_succ']
    simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint.intervalIntegrable 0 t),
    hzero_sum]
  simp only [mul_zero, Real.exp_zero, mul_one]
  ring

/-! ### Section 3.2.1: Exponential time to division and death -/

private lemma lagrange_sum_inv_prod_eq_zero_cyton {n : ℕ} (hn : 2 ≤ n) (r : ℕ → ℝ)
    (hr : Pairwise fun i j ↦ r i ≠ r j) :
    (∑ i ∈ Finset.range n, ∏ k ∈ (Finset.range n).erase i, (r k - r i)⁻¹) = 0 := by
  let s : Finset ℕ := Finset.range n
  have hinj : Set.InjOn r (s : Set ℕ) := fun i _ j _ h ↦ by
    by_contra hne; exact hr hne h
  have hP := Lagrange.interpolate_one (F := ℝ) (s := s) (v := r) hinj
    ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hcoeff := congr_arg (fun p : Polynomial ℝ ↦ p.coeff (n - 1)) hP
  rw [Lagrange.interpolate_eq_sum] at hcoeff
  have h1 : (1 : Polynomial ℝ).coeff (n - 1) = 0 := by
    rw [Polynomial.coeff_one]
    have hne0 : n - 1 ≠ 0 := by omega
    simp [hne0]
  have hsum_coeff : ∀ (t : Finset ℕ) (f : ℕ → Polynomial ℝ),
      (∑ i ∈ t, f i).coeff (n - 1) = ∑ i ∈ t, (f i).coeff (n - 1) := by
    intro t f
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]
  rw [h1, hsum_coeff] at hcoeff
  simp only [Pi.one_apply, one_div] at hcoeff
  have hterm : ∀ i ∈ s,
      (Polynomial.C (∏ j ∈ s.erase i, (r i - r j))⁻¹ *
        ∏ j ∈ s.erase i, (Polynomial.X - Polynomial.C (r j))).coeff (n - 1) =
      (∏ j ∈ s.erase i, (r i - r j))⁻¹ := by
    intro i hi
    rw [Polynomial.coeff_C_mul]
    have hmonic : (∏ j ∈ s.erase i, (Polynomial.X - Polynomial.C (r j))).Monic :=
      Polynomial.monic_prod_X_sub_C r (s.erase i)
    have hdeg : (∏ j ∈ s.erase i, (Polynomial.X - Polynomial.C (r j))).natDegree = n - 1 := by
      rw [Polynomial.natDegree_prod _ _ (fun j _ ↦ Polynomial.X_sub_C_ne_zero (r j))]
      simp [Finset.card_erase_of_mem hi, s]
    rw [← hdeg, hmonic.coeff_natDegree, mul_one]
  rw [Finset.sum_congr rfl hterm] at hcoeff
  have hsign : ∀ i ∈ s,
      ∏ k ∈ s.erase i, (r k - r i)⁻¹ =
      (-1 : ℝ) ^ (n - 1) * (∏ k ∈ s.erase i, (r i - r k))⁻¹ := by
    intro i hi
    rw [Finset.prod_inv_distrib]
    have hflip : ∏ k ∈ s.erase i, (r k - r i) =
        (-1 : ℝ) ^ (n - 1) * ∏ k ∈ s.erase i, (r i - r k) := by
      have hsub : ∀ k ∈ s.erase i, r k - r i = (-1 : ℝ) * (r i - r k) := fun k _ ↦ by ring
      rw [Finset.prod_congr rfl hsub, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_erase_of_mem hi, Finset.card_range]
    rw [hflip, mul_inv]
    have hneg1 : ((-1 : ℝ) ^ (n - 1))⁻¹ = (-1 : ℝ) ^ (n - 1) := by
      rcases neg_one_pow_eq_or ℝ (n - 1) with h | h <;> simp [h]
    rw [hneg1]
  rw [Finset.sum_congr rfl hsign, ← Finset.mul_sum, hcoeff, mul_zero]

private lemma exp_convolution_step (C0 : ℝ) (lam mu : ℕ → ℝ)
    (hdist : Pairwise fun i j ↦ lam i + mu i ≠ lam j + mu j) (g : ℕ) (t : ℝ) :
    2 * lam g * (∫ s in (0 : ℝ)..t, expGenMean C0 lam mu g s *
      Real.exp (-(lam (g + 1) + mu (g + 1)) * (t - s))) =
    expGenMean C0 lam mu (g + 1) t := by
  let r : ℕ → ℝ := fun i ↦ lam i + mu i
  have hint_exp : ∀ (d : ℝ), d ≠ 0 →
      (∫ s in (0 : ℝ)..t, Real.exp (d * s)) = (Real.exp (d * t) - 1) / d := by
    intro d hd
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun u : ℝ ↦ Real.exp (d * u) / d) (Real.exp (d * s)) s := by
      intro s _
      have he : HasDerivAt (fun u : ℝ ↦ Real.exp (d * u)) (Real.exp (d * s) * d) s := by
        simpa using ((hasDerivAt_id s).const_mul d).exp
      convert he.div_const d using 1
      field_simp
    have hcont : Continuous (fun s : ℝ ↦ Real.exp (d * s)) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 t)]
    simp; ring
  cases g with
  | zero =>
    have hrew : (∫ s in (0 : ℝ)..t, expGenMean C0 lam mu 0 s *
        Real.exp (-(lam 1 + mu 1) * (t - s))) =
        C0 * Real.exp (-r 1 * t) * ∫ s in (0 : ℝ)..t, Real.exp ((r 1 - r 0) * s) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [expGenMean_zero_def]
      dsimp [r]
      rw [mul_assoc C0, ← Real.exp_add, mul_assoc C0, ← Real.exp_add]
      congr 2; ring
    have hd : r 1 - r 0 ≠ 0 := sub_ne_zero.mpr (hdist (by omega))
    rw [hrew, hint_exp (r 1 - r 0) hd, expGenMean_succ_def]
    simp only [Finset.prod_range_one, pow_one, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add]
    have herase0 : (Finset.range 2).erase 0 = {1} := by decide
    have herase1 : (Finset.range 2).erase 1 = {0} := by decide
    rw [herase0, herase1, Finset.prod_singleton, Finset.prod_singleton]
    have hr0 : r 0 = lam 0 + mu 0 := rfl
    have hr1 : r 1 = lam 1 + mu 1 := rfl
    have hexp_mul : Real.exp (-r 1 * t) * Real.exp ((r 1 - r 0) * t) =
        Real.exp (-(lam 0 + mu 0) * t) := by
      rw [← Real.exp_add, hr1, hr0]; congr 1; ring
    have hexp_r1 : Real.exp (-r 1 * t) = Real.exp (-(lam 1 + mu 1) * t) := by rw [hr1]
    have hdiv : (Real.exp ((r 1 - r 0) * t) - 1) / (r 1 - r 0) =
        Real.exp ((r 1 - r 0) * t) * (lam 1 + mu 1 - lam 0 - mu 0)⁻¹ +
          (lam 0 + mu 0 - lam 1 - mu 1)⁻¹ := by
      have hr_eq : r 1 - r 0 = lam 1 + mu 1 - lam 0 - mu 0 := by rw [hr1, hr0]; ring
      have hr_neg : lam 0 + mu 0 - lam 1 - mu 1 = -(lam 1 + mu 1 - lam 0 - mu 0) := by ring
      rw [hr_eq, hr_neg, inv_neg, div_eq_mul_inv, sub_mul, one_mul, sub_eq_add_neg]
    calc 2 * lam 0 * (C0 * Real.exp (-r 1 * t) * ((Real.exp ((r 1 - r 0) * t) - 1) / (r 1 - r 0)))
        = 2 * C0 * lam 0 * (Real.exp (-r 1 * t) *
            (Real.exp ((r 1 - r 0) * t) * (lam 1 + mu 1 - lam 0 - mu 0)⁻¹ +
              (lam 0 + mu 0 - lam 1 - mu 1)⁻¹)) := by rw [hdiv]; ring
      _ = 2 * C0 * lam 0 *
            (Real.exp (-(lam 0 + mu 0) * t) * (lam 1 + mu 1 - lam 0 - mu 0)⁻¹ +
              Real.exp (-(lam 1 + mu 1) * t) * (lam 0 + mu 0 - lam 1 - mu 1)⁻¹) := by
          rw [mul_add, ← mul_assoc, hexp_mul, hexp_r1]
  | succ g' =>
    let pref : ℝ := (2 : ℝ) ^ (g' + 1) * C0 * ∏ l ∈ Finset.range (g' + 1), lam l
    have hrew : (∫ s in (0 : ℝ)..t, expGenMean C0 lam mu (g' + 1) s *
        Real.exp (-(lam (g' + 2) + mu (g' + 2)) * (t - s))) =
        pref * Real.exp (-r (g' + 2) * t) *
          ∑ i ∈ Finset.range (g' + 2),
            (∏ k ∈ (Finset.range (g' + 2)).erase i, (r k - r i)⁻¹) *
              ∫ s in (0 : ℝ)..t, Real.exp ((r (g' + 2) - r i) * s) := by
      have hfun : (fun s : ℝ ↦ expGenMean C0 lam mu (g' + 1) s *
          Real.exp (-(lam (g' + 2) + mu (g' + 2)) * (t - s))) =
          fun s : ℝ ↦ pref * Real.exp (-r (g' + 2) * t) *
            ∑ i ∈ Finset.range (g' + 2),
              (∏ k ∈ (Finset.range (g' + 2)).erase i, (r k - r i)⁻¹) *
                Real.exp ((r (g' + 2) - r i) * s) := by
        ext s
        rw [expGenMean_succ_def]
        dsimp only [pref, r]
        conv_lhs => rw [mul_assoc]
        conv_rhs => rw [mul_assoc]
        congr 1
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hprod :
            (∏ k ∈ (Finset.range (g' + 1 + 1)).erase i, (lam k + mu k - lam i - mu i)⁻¹) =
            ∏ k ∈ (Finset.range (g' + 2)).erase i, (r k - r i)⁻¹ := by
          refine Finset.prod_congr rfl fun k _ ↦ by dsimp [r]; ring_nf
        rw [hprod]
        calc Real.exp (-(lam i + mu i) * s) *
              (∏ k ∈ (Finset.range (g' + 2)).erase i, (r k - r i)⁻¹) *
              Real.exp (-(lam (g' + 2) + mu (g' + 2)) * (t - s))
            = (∏ k ∈ (Finset.range (g' + 2)).erase i, (r k - r i)⁻¹) *
                (Real.exp (-(lam (g' + 2) + mu (g' + 2)) * t) *
                  (Real.exp (-(lam i + mu i) * s) *
                    Real.exp ((lam (g' + 2) + mu (g' + 2)) * s))) := by
              have hs : -(lam (g' + 2) + mu (g' + 2)) * (t - s) =
                  -(lam (g' + 2) + mu (g' + 2)) * t + (lam (g' + 2) + mu (g' + 2)) * s := by ring
              rw [hs, Real.exp_add]; ring
          _ = Real.exp (-(lam (g' + 2) + mu (g' + 2)) * t) *
                ((∏ k ∈ (Finset.range (g' + 2)).erase i, (r k - r i)⁻¹) *
                  Real.exp ((lam (g' + 2) + mu (g' + 2) - (lam i + mu i)) * s)) := by
              rw [mul_left_comm (∏ k ∈ (Finset.range (g' + 2)).erase i, (r k - r i)⁻¹),
                ← Real.exp_add]
              congr 2; ring
      rw [hfun, intervalIntegral.integral_const_mul]
      congr 1
      rw [intervalIntegral_finset_sum]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [intervalIntegral.integral_const_mul]
      · intro i _
        have hcont : Continuous (fun s : ℝ ↦
            (∏ k ∈ (Finset.range (g' + 2)).erase i, (r k - r i)⁻¹) *
              Real.exp ((r (g' + 2) - r i) * s)) := by fun_prop
        exact hcont.intervalIntegrable 0 t
    rw [hrew]
    have hsum_eval :
        (∑ i ∈ Finset.range (g' + 2),
          (∏ k ∈ (Finset.range (g' + 2)).erase i, (r k - r i)⁻¹) *
            ∫ s in (0 : ℝ)..t, Real.exp ((r (g' + 2) - r i) * s)) =
        (∑ i ∈ Finset.range (g' + 2),
          Real.exp ((r (g' + 2) - r i) * t) *
            ∏ k ∈ (Finset.range (g' + 3)).erase i, (r k - r i)⁻¹) -
        ∑ i ∈ Finset.range (g' + 2),
          ∏ k ∈ (Finset.range (g' + 3)).erase i, (r k - r i)⁻¹ := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_lt : i < g' + 2 := Finset.mem_range.mp hi
      have hne : g' + 2 ≠ i := by omega
      have hd : r (g' + 2) - r i ≠ 0 := sub_ne_zero.mpr (hdist hne)
      rw [hint_exp (r (g' + 2) - r i) hd]
      have hmem : g' + 2 ∈ (Finset.range (g' + 3)).erase i :=
        Finset.mem_erase.mpr ⟨hne, Finset.mem_range.mpr (by omega)⟩
      have herase : ((Finset.range (g' + 3)).erase i).erase (g' + 2) =
          (Finset.range (g' + 2)).erase i := by
        ext k; simp only [Finset.mem_erase, Finset.mem_range]; omega
      have hprod_ext :
          ∏ k ∈ (Finset.range (g' + 3)).erase i, (r k - r i)⁻¹ =
          (r (g' + 2) - r i)⁻¹ * ∏ k ∈ (Finset.range (g' + 2)).erase i, (r k - r i)⁻¹ := by
        rw [← Finset.mul_prod_erase _ _ hmem, herase]
      rw [hprod_ext]
      field_simp
    rw [hsum_eval]
    have hlag := lagrange_sum_inv_prod_eq_zero_cyton (n := g' + 3) (by omega) r hdist
    rw [Finset.sum_range_succ] at hlag
    have hlast_term :
        -∑ i ∈ Finset.range (g' + 2),
          ∏ k ∈ (Finset.range (g' + 3)).erase i, (r k - r i)⁻¹ =
        ∏ k ∈ (Finset.range (g' + 3)).erase (g' + 2), (r k - r (g' + 2))⁻¹ := by
      linarith
    rw [expGenMean_succ_def]
    simp only [Finset.prod_range_succ, pow_succ]
    have hlhs : 2 * lam (g' + 1) * (pref * Real.exp (-r (g' + 2) * t) *
          (∑ i ∈ Finset.range (g' + 2),
            Real.exp ((r (g' + 2) - r i) * t) *
              ∏ k ∈ (Finset.range (g' + 3)).erase i, (r k - r i)⁻¹ -
          ∑ i ∈ Finset.range (g' + 2),
            ∏ k ∈ (Finset.range (g' + 3)).erase i, (r k - r i)⁻¹)) =
        ((2 : ℝ) ^ (g' + 1) * 2 * C0 * ((∏ l ∈ Finset.range (g' + 1), lam l) * lam (g' + 1))) *
          (Real.exp (-r (g' + 2) * t) *
            (∑ i ∈ Finset.range (g' + 2),
              Real.exp ((r (g' + 2) - r i) * t) *
                ∏ k ∈ (Finset.range (g' + 3)).erase i, (r k - r i)⁻¹ -
            ∑ i ∈ Finset.range (g' + 2),
              ∏ k ∈ (Finset.range (g' + 3)).erase i, (r k - r i)⁻¹)) := by
      dsimp [pref]; ring
    rw [hlhs]
    congr 1
    · rw [pow_succ, Finset.prod_range_succ]
    rw [mul_sub, sub_eq_add_neg, ← mul_neg, hlast_term, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hexp_t : Real.exp (-r (g' + 2) * t) * Real.exp ((r (g' + 2) - r i) * t) =
          Real.exp (-(lam i + mu i) * t) := by
        rw [← Real.exp_add]; dsimp [r]; congr 1; ring
      have hprod_t : (∏ k ∈ (Finset.range (g' + 3)).erase i, (r k - r i)⁻¹) =
          ∏ k ∈ (Finset.range (g' + 3)).erase i, (lam k + mu k - lam i - mu i)⁻¹ := by
        refine Finset.prod_congr rfl fun k _ ↦ by dsimp [r]; ring_nf
      rw [← mul_assoc, hexp_t, hprod_t]
    · have hexp_last : Real.exp (-r (g' + 2) * t) =
          Real.exp (-(lam (g' + 2) + mu (g' + 2)) * t) := rfl
      have hprod_last :
          (∏ k ∈ (Finset.range (g' + 3)).erase (g' + 2), (r k - r (g' + 2))⁻¹) =
          ∏ k ∈ (Finset.range (g' + 3)).erase (g' + 2),
            (lam k + mu k - lam (g' + 2) - mu (g' + 2))⁻¹ := by
        refine Finset.prod_congr rfl fun k _ ↦ by dsimp [r]; ring_nf
      rw [hexp_last, hprod_last]

/-- Equivalence of division and death rates in the exponential single-stage case
($N_g = 1$, $\gamma_g = 1$, Section 3.2.1): $n^{\mathrm{div}}_g(t) = \lambda_g M^g(t)$ and
$n^{\mathrm{die}}_g(t) = \mu_g M^g(t)$ for all $g \ge 0$ and $t \ge 0$. -/
theorem cytonRates_exp_eq (C0 : ℝ) (lam mu : ℕ → ℝ)
    (hdist : Pairwise fun i j ↦ lam i + mu i ≠ lam j + mu j) (g : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    cytonDivRate C0 (fun _ ↦ 1) (fun k ↦ exponentialPDFReal (lam k))
      (fun k ↦ exponentialPDFReal (mu k)) g t = lam g * expGenMean C0 lam mu g t ∧
    cytonDieRate C0 (fun _ ↦ 1) (fun k ↦ exponentialPDFReal (lam k))
      (fun k ↦ exponentialPDFReal (mu k)) g t = mu g * expGenMean C0 lam mu g t := by
  induction g generalizing t with
  | zero =>
    constructor
    · rw [cytonDivRate_zero_def, one_mul, one_sub_integral_exponentialPDFReal (mu 0) t ht,
        exponentialPDFReal_eq_of_nonneg ht, expGenMean_zero_def]
      calc C0 * Real.exp (-mu 0 * t) * (lam 0 * Real.exp (-lam 0 * t))
          = lam 0 * (C0 * (Real.exp (-mu 0 * t) * Real.exp (-lam 0 * t))) := by ring
        _ = lam 0 * (C0 * Real.exp (-(lam 0 + mu 0) * t)) := by
            rw [← Real.exp_add]; congr 2; ring
    · rw [cytonDieRate_zero_def, one_mul, one_sub_integral_exponentialPDFReal (lam 0) t ht,
        exponentialPDFReal_eq_of_nonneg ht, expGenMean_zero_def]
      calc C0 * Real.exp (-lam 0 * t) * (mu 0 * Real.exp (-mu 0 * t))
          = mu 0 * (C0 * (Real.exp (-lam 0 * t) * Real.exp (-mu 0 * t))) := by ring
        _ = mu 0 * (C0 * Real.exp (-(lam 0 + mu 0) * t)) := by
            rw [← Real.exp_add]; congr 2; ring
  | succ g ih =>
    have hstep := exp_convolution_step C0 lam mu hdist g t
    constructor
    · rw [cytonDivRate_succ_def]
      have hcongr : Set.EqOn
          (fun s ↦ cytonDivRate C0 (fun _ ↦ 1) (fun k ↦ exponentialPDFReal (lam k))
              (fun k ↦ exponentialPDFReal (mu k)) g s *
            (1 - ∫ l in (0 : ℝ)..(t - s), exponentialPDFReal (mu (g + 1)) l) *
            exponentialPDFReal (lam (g + 1)) (t - s))
          (fun s ↦ lam g * lam (g + 1) * (expGenMean C0 lam mu g s *
            Real.exp (-(lam (g + 1) + mu (g + 1)) * (t - s))))
          (Set.uIcc 0 t) := by
        intro s hs
        dsimp only
        rw [Set.uIcc_of_le ht] at hs
        have hts : 0 ≤ t - s := sub_nonneg.mpr hs.2
        rw [(ih s hs.1).1, one_sub_integral_exponentialPDFReal (mu (g + 1)) (t - s) hts,
          exponentialPDFReal_eq_of_nonneg hts]
        calc lam g * expGenMean C0 lam mu g s * Real.exp (-mu (g + 1) * (t - s)) *
              (lam (g + 1) * Real.exp (-lam (g + 1) * (t - s)))
            = lam g * lam (g + 1) * (expGenMean C0 lam mu g s *
                (Real.exp (-mu (g + 1) * (t - s)) * Real.exp (-lam (g + 1) * (t - s)))) := by ring
          _ = lam g * lam (g + 1) * (expGenMean C0 lam mu g s *
                Real.exp (-(lam (g + 1) + mu (g + 1)) * (t - s))) := by
              rw [← Real.exp_add]; congr 2; ring
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
      calc 2 * 1 * (lam g * lam (g + 1) *
            ∫ s in (0 : ℝ)..t, expGenMean C0 lam mu g s *
              Real.exp (-(lam (g + 1) + mu (g + 1)) * (t - s)))
          = lam (g + 1) * (2 * lam g * ∫ s in (0 : ℝ)..t, expGenMean C0 lam mu g s *
              Real.exp (-(lam (g + 1) + mu (g + 1)) * (t - s))) := by ring
        _ = lam (g + 1) * expGenMean C0 lam mu (g + 1) t := by rw [hstep]
    · rw [cytonDieRate_succ_def]
      have hcongr : Set.EqOn
          (fun s ↦ cytonDivRate C0 (fun _ ↦ 1) (fun k ↦ exponentialPDFReal (lam k))
              (fun k ↦ exponentialPDFReal (mu k)) g s *
            (1 - 1 * ∫ l in (0 : ℝ)..(t - s), exponentialPDFReal (lam (g + 1)) l) *
            exponentialPDFReal (mu (g + 1)) (t - s))
          (fun s ↦ lam g * mu (g + 1) * (expGenMean C0 lam mu g s *
            Real.exp (-(lam (g + 1) + mu (g + 1)) * (t - s))))
          (Set.uIcc 0 t) := by
        intro s hs
        dsimp only
        rw [Set.uIcc_of_le ht] at hs
        have hts : 0 ≤ t - s := sub_nonneg.mpr hs.2
        rw [(ih s hs.1).1, one_mul,
          one_sub_integral_exponentialPDFReal (lam (g + 1)) (t - s) hts,
          exponentialPDFReal_eq_of_nonneg hts]
        calc lam g * expGenMean C0 lam mu g s * Real.exp (-lam (g + 1) * (t - s)) *
              (mu (g + 1) * Real.exp (-mu (g + 1) * (t - s)))
            = lam g * mu (g + 1) * (expGenMean C0 lam mu g s *
                (Real.exp (-lam (g + 1) * (t - s)) * Real.exp (-mu (g + 1) * (t - s)))) := by ring
          _ = lam g * mu (g + 1) * (expGenMean C0 lam mu g s *
                Real.exp (-(lam (g + 1) + mu (g + 1)) * (t - s))) := by
              rw [← Real.exp_add]; congr 2; ring
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
      calc 2 * (lam g * mu (g + 1) *
            ∫ s in (0 : ℝ)..t, expGenMean C0 lam mu g s *
              Real.exp (-(lam (g + 1) + mu (g + 1)) * (t - s)))
          = mu (g + 1) * (2 * lam g * ∫ s in (0 : ℝ)..t, expGenMean C0 lam mu g s *
              Real.exp (-(lam (g + 1) + mu (g + 1)) * (t - s))) := by ring
        _ = mu (g + 1) * expGenMean C0 lam mu (g + 1) t := by rw [hstep]

/-- In the exponential single-stage case ($N_g = 1$, $\gamma_g = 1$), `expGenMean C0 lam mu`
solves the Cyton differential equations on $[0, +\infty)$ (`\label{Cyton_0}`,
Section 3.2.1). -/
theorem expGenMean_isCytonODESolOnIci (C0 : ℝ) (lam mu : ℕ → ℝ)
    (hdist : Pairwise fun i j ↦ lam i + mu i ≠ lam j + mu j) :
    IsCytonODESolOnIci C0 (fun _ ↦ 1) (fun k ↦ exponentialPDFReal (lam k))
      (fun k ↦ exponentialPDFReal (mu k)) (expGenMean C0 lam mu) := by
  constructor
  · intro t ht
    have hd := (hasDerivAt_expGenMean C0 lam mu hdist 0 t).hasDerivWithinAt (s := Set.Ici 0)
    rcases cytonRates_exp_eq C0 lam mu hdist 0 t ht with ⟨hdiv, hdie⟩
    rw [hdiv, hdie]
    convert hd using 1
    ring
  · intro g t ht
    have hd := (hasDerivAt_expGenMean C0 lam mu hdist (g + 1) t).hasDerivWithinAt (s := Set.Ici 0)
    rcases cytonRates_exp_eq C0 lam mu hdist g t ht with ⟨hdiv_g, _⟩
    rcases cytonRates_exp_eq C0 lam mu hdist (g + 1) t ht with ⟨hdiv_g1, hdie_g1⟩
    rw [hdiv_g, hdiv_g1, hdie_g1]
    convert hd using 1
    ring

/-- Uniqueness corollary for Section 3.2.1: any solution $\widetilde{M}^g(t)$ of the exponential
Cyton model with $\widetilde{M}^0(0) = C_0$ and $\widetilde{M}^g(0) = 0$ ($g \ge 1$) coincides
with `expGenMean C0 lam mu` for all $t \ge 0$. -/
theorem eqOn_Ici_expGenMean_of_isCytonODESolOnIci {C0 : ℝ} {lam mu : ℕ → ℝ}
    (hdist : Pairwise fun i j ↦ lam i + mu i ≠ lam j + mu j)
    {Mtilde : ℕ → ℝ → ℝ}
    (hode : IsCytonODESolOnIci C0 (fun _ ↦ 1) (fun k ↦ exponentialPDFReal (lam k))
      (fun k ↦ exponentialPDFReal (mu k)) Mtilde)
    (h0 : ∀ g : ℕ, Mtilde g 0 = if g = 0 then C0 else 0) (g : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    Mtilde g t = expGenMean C0 lam mu g t :=
  eqOn_Ici_of_isCytonODESolOnIci hode (expGenMean_isCytonODESolOnIci C0 lam mu hdist)
    (fun k ↦ by rw [h0 k, expGenMean_zero C0 lam mu hdist k]) g t ht

/-! ### Section 3.2.2: Erlang time to division and exponential time to death -/

private lemma intervalIntegral_pow_mul_sub_pow (a b : ℕ) (t : ℝ) :
    (∫ s in (0 : ℝ)..t, s ^ a * (t - s) ^ b) =
      ((a.factorial * b.factorial : ℝ) / ((a + b + 1).factorial : ℝ)) * t ^ (a + b + 1) := by
  induction b generalizing a with
  | zero =>
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, add_zero]
    rw [integral_pow]
    simp only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, zero_pow,
      sub_zero]
    have hfac : ((a + 1).factorial : ℝ) = ((a : ℝ) + 1) * (a.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hfac]
    have ha1 : (a : ℝ) + 1 ≠ 0 := by positivity
    have hafac : (a.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
    field_simp
  | succ b ih =>
    let u : ℝ → ℝ := fun s ↦ (t - s) ^ (b + 1)
    let u' : ℝ → ℝ := fun s ↦ -((b : ℝ) + 1) * (t - s) ^ b
    let v : ℝ → ℝ := fun s ↦ s ^ (a + 1) / ((a : ℝ) + 1)
    let v' : ℝ → ℝ := fun s ↦ s ^ a
    have hu : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt u (u' s) s := by
      intro s _
      have hsub : HasDerivAt (fun x : ℝ ↦ t - x) (-1) s := by
        simpa [sub_eq_add_neg] using ((hasDerivAt_id s).neg).const_add t
      have hpow := hsub.pow (b + 1)
      convert hpow using 1
      dsimp [u']; push_cast; ring
    have hv : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt v (v' s) s := by
      intro s _
      have hpow := (hasDerivAt_pow (a + 1) s).div_const ((a : ℝ) + 1)
      convert hpow using 1
      dsimp [v']; push_cast
      have ha1 : (a : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    have hu' : Continuous u' := by dsimp [u']; fun_prop
    have hv' : Continuous v' := by dsimp [v']; fun_prop
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
      (hu'.intervalIntegrable 0 t) (hv'.intervalIntegrable 0 t)
    have hrew_lhs : (∫ s in (0 : ℝ)..t, u s * v' s) =
        ∫ s in (0 : ℝ)..t, s ^ a * (t - s) ^ (b + 1) := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      dsimp [u, v']; ring
    have hrew_rhs : (∫ s in (0 : ℝ)..t, u' s * v s) =
        (-((b : ℝ) + 1) / ((a : ℝ) + 1)) * ∫ s in (0 : ℝ)..t, s ^ (a + 1) * (t - s) ^ b := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      dsimp [u', v]; ring
    rw [hrew_lhs, hrew_rhs] at hibp
    have hbnd : u t * v t - u 0 * v 0 = 0 := by
      dsimp [u, v]
      simp [zero_pow (Nat.succ_ne_zero b), zero_pow (Nat.succ_ne_zero a)]
    rw [hbnd, zero_sub] at hibp
    have hstep : (∫ s in (0 : ℝ)..t, s ^ a * (t - s) ^ (b + 1)) =
        (((b : ℝ) + 1) / ((a : ℝ) + 1)) * ∫ s in (0 : ℝ)..t, s ^ (a + 1) * (t - s) ^ b := by
      rw [hibp]; ring
    rw [hstep, ih (a + 1)]
    have hidx : a + 1 + b + 1 = a + (b + 1) + 1 := by ring
    rw [hidx]
    have hfac_a : ((a + 1).factorial : ℝ) = ((a : ℝ) + 1) * (a.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfac_b : ((b + 1).factorial : ℝ) = ((b : ℝ) + 1) * (b.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hfac_a, hfac_b]
    have ha1 : (a : ℝ) + 1 ≠ 0 := by positivity
    field_simp

/-- Equivalence of division and death rates in the generation-independent Erlang division /
exponential death case ($N_g = N$, $\lambda_g = \lambda$, $\mu_g = \mu$, $\gamma_g = 1$,
Section 3.2.2): $n^{\mathrm{div}}_g(t) = \lambda M^g_N(t)$ and
$n^{\mathrm{die}}_g(t) = \mu M^g(t)$ for all $g \ge 0$ and $t \ge 0$. -/
theorem cytonRates_erlang_eq {N : ℕ} (hN : 0 < N) (C0 lam mu : ℝ) (g : ℕ) (t : ℝ)
    (ht : 0 ≤ t) :
    cytonDivRate C0 (fun _ ↦ 1) (fun _ ↦ gammaPDFReal (N : ℝ) lam)
      (fun _ ↦ exponentialPDFReal mu) g t =
      lam * erlangGenStageMean N C0 lam mu g ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ t ∧
    cytonDieRate C0 (fun _ ↦ 1) (fun _ ↦ gammaPDFReal (N : ℝ) lam)
      (fun _ ↦ exponentialPDFReal mu) g t =
      mu * erlangGenMean N C0 lam mu g t := by
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hN)
  induction g generalizing t with
  | zero =>
    constructor
    · rw [cytonDivRate_zero_def, one_sub_integral_exponentialPDFReal mu t ht,
        TauCeti.Probability.gammaPDFReal_nat_eq hN1 ht, erlangGenStageMean_def]
      simp only [mul_zero, zero_add, pow_zero, one_mul]
      have harg : -mu * t + -(lam * t) = -(lam + mu) * t := by ring
      have hpow : lam ^ N = lam * lam ^ (N - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hN1, pow_succ']
      calc C0 * Real.exp (-mu * t) *
              (lam ^ N / ((N - 1).factorial : ℝ) * t ^ (N - 1) * Real.exp (-(lam * t)))
          = C0 * (lam ^ N * t ^ (N - 1) / ((N - 1).factorial : ℝ)) *
              (Real.exp (-mu * t) * Real.exp (-(lam * t))) := by ring
        _ = lam * (C0 * lam ^ (N - 1) * (t ^ (N - 1) / ((N - 1).factorial : ℝ)) *
              Real.exp (-(lam + mu) * t)) := by
            rw [← Real.exp_add, harg, hpow]; ring
    · rw [cytonDieRate_zero_def, one_mul, one_sub_integral_gammaPDFReal_nat N hN lam t ht,
        exponentialPDFReal_eq_of_nonneg ht, erlangGenMean_eq]
      simp only [mul_zero, pow_zero, one_mul, zero_add]
      have harg : -lam * t + -mu * t = -(lam + mu) * t := by ring
      calc C0 * (Real.exp (-lam * t) *
              ∑ j ∈ Finset.range N, (lam * t) ^ j / (j.factorial : ℝ)) *
              (mu * Real.exp (-mu * t))
          = mu * (C0 * 1 * (Real.exp (-lam * t) * Real.exp (-mu * t)) *
              ∑ j ∈ Finset.range N, (lam * t) ^ j / (j.factorial : ℝ)) := by ring
        _ = mu * (C0 * 1 * Real.exp (-(lam + mu) * t) *
              ∑ j : Fin N, (lam * t) ^ j.1 / (j.1.factorial : ℝ)) := by
            rw [← Real.exp_add, harg, Finset.sum_range (fun j ↦ (lam * t) ^ j / (j.factorial : ℝ))]
  | succ g ih =>
    have hidx_pos : 0 < N * (g + 1) := Nat.mul_pos hN (Nat.succ_pos g)
    have hidx_last : N * (g + 1) - 1 + (N - 1) + 1 = N * (g + 1) + (N - 1) := by omega
    have hfac_N_ne : ((N - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    constructor
    · rw [cytonDivRate_succ_def]
      have hcongr : Set.EqOn
          (fun s ↦ cytonDivRate C0 (fun _ ↦ 1) (fun _ ↦ gammaPDFReal (N : ℝ) lam)
              (fun _ ↦ exponentialPDFReal mu) g s *
            (1 - ∫ l in (0 : ℝ)..(t - s), exponentialPDFReal mu l) *
            gammaPDFReal (N : ℝ) lam (t - s))
          (fun s ↦ ((2 : ℝ) ^ g * C0 * lam ^ (N * (g + 1) + N) /
              (((N * (g + 1) - 1).factorial : ℝ) * ((N - 1).factorial : ℝ)) *
              Real.exp (-(lam + mu) * t)) *
            (s ^ (N * (g + 1) - 1) * (t - s) ^ (N - 1)))
          (Set.uIcc 0 t) := by
        intro s hs
        dsimp only
        rw [Set.uIcc_of_le ht] at hs
        have hts : 0 ≤ t - s := sub_nonneg.mpr hs.2
        rw [(ih s hs.1).1, one_sub_integral_exponentialPDFReal mu (t - s) hts,
          TauCeti.Probability.gammaPDFReal_nat_eq hN1 hts, erlangGenStageMean_def]
        dsimp only
        have hexp_s : Real.exp (-(lam + mu) * s) * Real.exp (-mu * (t - s)) *
            Real.exp (-(lam * (t - s))) = Real.exp (-(lam + mu) * t) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        have hlam_pow : lam * (lam ^ (N * g + (N - 1)) * lam ^ N) = lam ^ (N * (g + 1) + N) := by
          have hexp_n : 1 + (N * g + (N - 1) + N) = N * (g + 1) + N := by
            rw [Nat.mul_add, mul_one]; omega
          calc lam * (lam ^ (N * g + (N - 1)) * lam ^ N)
              = lam ^ (1 + (N * g + (N - 1) + N)) := by
                rw [pow_add, pow_add, pow_one]; ring
            _ = lam ^ (N * (g + 1) + N) := by rw [hexp_n]
        have hfac_eq : N * g + (N - 1) = N * (g + 1) - 1 := by
          rw [Nat.mul_add, mul_one]; omega
        calc lam * ((2 : ℝ) ^ g * C0 * lam ^ (N * g + (N - 1)) *
              (s ^ (N * g + (N - 1)) / ((N * g + (N - 1)).factorial : ℝ)) *
              Real.exp (-(lam + mu) * s)) * Real.exp (-mu * (t - s)) *
              (lam ^ N / ((N - 1).factorial : ℝ) * (t - s) ^ (N - 1) *
                Real.exp (-(lam * (t - s))))
            = ((2 : ℝ) ^ g * C0 * (lam * (lam ^ (N * g + (N - 1)) * lam ^ N)) /
                (((N * g + (N - 1)).factorial : ℝ) * ((N - 1).factorial : ℝ)) *
                (Real.exp (-(lam + mu) * s) * Real.exp (-mu * (t - s)) *
                  Real.exp (-(lam * (t - s))))) *
              (s ^ (N * g + (N - 1)) * (t - s) ^ (N - 1)) := by ring
          _ = ((2 : ℝ) ^ g * C0 * lam ^ (N * (g + 1) + N) /
                (((N * (g + 1) - 1).factorial : ℝ) * ((N - 1).factorial : ℝ)) *
                Real.exp (-(lam + mu) * t)) *
              (s ^ (N * (g + 1) - 1) * (t - s) ^ (N - 1)) := by
              rw [hexp_s, hlam_pow, hfac_eq]
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
        intervalIntegral_pow_mul_sub_pow, hidx_last, erlangGenStageMean_def]
      have hfac_a_ne : ((N * (g + 1) - 1).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hpow_split : lam ^ (N * (g + 1) + N) = lam * lam ^ (N * (g + 1) + (N - 1)) := by
        have hexp_n : 1 + (N * (g + 1) + (N - 1)) = N * (g + 1) + N := by omega
        calc lam ^ (N * (g + 1) + N) = lam ^ (1 + (N * (g + 1) + (N - 1))) := by rw [hexp_n]
          _ = lam * lam ^ (N * (g + 1) + (N - 1)) := by rw [pow_add, pow_one]
      rw [hpow_split, pow_succ']
      field_simp
    · rw [cytonDieRate_succ_def]
      have hcongr : Set.EqOn
          (fun s ↦ cytonDivRate C0 (fun _ ↦ 1) (fun _ ↦ gammaPDFReal (N : ℝ) lam)
              (fun _ ↦ exponentialPDFReal mu) g s *
            (1 - 1 * ∫ l in (0 : ℝ)..(t - s), gammaPDFReal (N : ℝ) lam l) *
            exponentialPDFReal mu (t - s))
          (fun s ↦ ∑ j ∈ Finset.range N,
            ((2 : ℝ) ^ g * C0 * lam ^ (N * (g + 1) + j) * mu /
              (((N * (g + 1) - 1).factorial : ℝ) * (j.factorial : ℝ)) *
              Real.exp (-(lam + mu) * t)) *
            (s ^ (N * (g + 1) - 1) * (t - s) ^ j))
          (Set.uIcc 0 t) := by
        intro s hs
        dsimp only
        rw [Set.uIcc_of_le ht] at hs
        have hts : 0 ≤ t - s := sub_nonneg.mpr hs.2
        rw [(ih s hs.1).1, one_mul, one_sub_integral_gammaPDFReal_nat N hN lam (t - s) hts,
          exponentialPDFReal_eq_of_nonneg hts, erlangGenStageMean_def]
        dsimp only
        have hexp_s : Real.exp (-(lam + mu) * s) * Real.exp (-lam * (t - s)) *
            Real.exp (-mu * (t - s)) = Real.exp (-(lam + mu) * t) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        have hfac_eq : N * g + (N - 1) = N * (g + 1) - 1 := by
          rw [Nat.mul_add, mul_one]; omega
        have hlam_g : lam * lam ^ (N * g + (N - 1)) = lam ^ (N * (g + 1)) := by
          have hexp_n : 1 + (N * g + (N - 1)) = N * (g + 1) := by
            rw [Nat.mul_add, mul_one]; omega
          calc lam * lam ^ (N * g + (N - 1)) = lam ^ (1 + (N * g + (N - 1))) := by
                rw [pow_add, pow_add, pow_one]; ring
            _ = lam ^ (N * (g + 1)) := by rw [hexp_n]
        calc lam * ((2 : ℝ) ^ g * C0 * lam ^ (N * g + (N - 1)) *
              (s ^ (N * g + (N - 1)) / ((N * g + (N - 1)).factorial : ℝ)) *
              Real.exp (-(lam + mu) * s)) *
              (Real.exp (-lam * (t - s)) *
                ∑ j ∈ Finset.range N, (lam * (t - s)) ^ j / (j.factorial : ℝ)) *
              (mu * Real.exp (-mu * (t - s)))
            = ((2 : ℝ) ^ g * C0 * lam ^ (N * (g + 1)) * mu /
                ((N * (g + 1) - 1).factorial : ℝ) * Real.exp (-(lam + mu) * t) *
                s ^ (N * (g + 1) - 1)) *
              ∑ j ∈ Finset.range N, (lam * (t - s)) ^ j / (j.factorial : ℝ) := by
              calc lam * ((2 : ℝ) ^ g * C0 * lam ^ (N * g + (N - 1)) *
                    (s ^ (N * g + (N - 1)) / ((N * g + (N - 1)).factorial : ℝ)) *
                    Real.exp (-(lam + mu) * s)) *
                    (Real.exp (-lam * (t - s)) *
                      ∑ j ∈ Finset.range N, (lam * (t - s)) ^ j / (j.factorial : ℝ)) *
                    (mu * Real.exp (-mu * (t - s)))
                  = ((2 : ℝ) ^ g * C0 * (lam * lam ^ (N * g + (N - 1))) * mu /
                      ((N * (g + 1) - 1).factorial : ℝ) *
                      (Real.exp (-(lam + mu) * s) * Real.exp (-lam * (t - s)) *
                        Real.exp (-mu * (t - s))) *
                      s ^ (N * g + (N - 1))) *
                    ∑ j ∈ Finset.range N, (lam * (t - s)) ^ j / (j.factorial : ℝ) := by
                      rw [hfac_eq]; ring
                _ = _ := by rw [hexp_s, hlam_g, hfac_eq]
          _ = ∑ j ∈ Finset.range N,
                ((2 : ℝ) ^ g * C0 * lam ^ (N * (g + 1) + j) * mu /
                  (((N * (g + 1) - 1).factorial : ℝ) * (j.factorial : ℝ)) *
                  Real.exp (-(lam + mu) * t)) *
                (s ^ (N * (g + 1) - 1) * (t - s) ^ j) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [mul_pow, pow_add]
              ring
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral_finset_sum]
      · simp_rw [intervalIntegral.integral_const_mul, intervalIntegral_pow_mul_sub_pow]
        rw [erlangGenMean_eq, Finset.mul_sum,
          ← Finset.sum_range (fun j ↦ (lam * t) ^ j / ((N * (g + 1) + j).factorial : ℝ)),
          Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hidx_j : N * (g + 1) - 1 + j + 1 = N * (g + 1) + j := by omega
        rw [hidx_j]
        have hfac_a_ne : ((N * (g + 1) - 1).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hfac_j_ne : (j.factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        rw [mul_pow, pow_add, pow_succ']
        field_simp
        rw [mul_pow, pow_add]
        ring
      · intro j _
        have hcont : Continuous (fun s : ℝ ↦
            ((2 : ℝ) ^ g * C0 * lam ^ (N * (g + 1) + j) * mu /
              (((N * (g + 1) - 1).factorial : ℝ) * (j.factorial : ℝ)) *
              Real.exp (-(lam + mu) * t)) *
            (s ^ (N * (g + 1) - 1) * (t - s) ^ j)) := by fun_prop
        exact hcont.intervalIntegrable 0 t

/-- In the generation-independent Erlang division / exponential death case ($N_g = N$,
$\lambda_g = \lambda$, $\mu_g = \mu$, $\gamma_g = 1$), `erlangGenMean N C0 lam mu` solves the
Cyton differential equations on $[0, +\infty)$ (`\label{Cyton_0}`,
Section 3.2.2). -/
theorem erlangGenMean_isCytonODESolOnIci {N : ℕ} (hN : 0 < N) (C0 lam mu : ℝ) :
    IsCytonODESolOnIci C0 (fun _ ↦ 1) (fun _ ↦ gammaPDFReal (N : ℝ) lam)
      (fun _ ↦ exponentialPDFReal mu) (erlangGenMean N C0 lam mu) := by
  have hgen := hasDerivAt_genTotalOfStages (fun _ ↦ hN)
    (erlangGenStageMean_isGenMultiStageODESol N C0 lam mu).2
  have htotal_eq : ∀ g t,
      genTotalOfStages (fun _ ↦ N)
        (fun g t k ↦ if hk : k < N then erlangGenStageMean N C0 lam mu g ⟨k, hk⟩ t else 0) g t =
      erlangGenMean N C0 lam mu g t := by
    intro g t
    rw [genTotalOfStages_def, erlangGenMean_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [j.2]
  constructor
  · intro t ht
    have hd := (hgen 0 t).hasDerivWithinAt (s := Set.Ici 0)
    simp only [↓reduceIte] at hd
    have hfun : genTotalOfStages (fun _ ↦ N)
        (fun g t k ↦ if hk : k < N then erlangGenStageMean N C0 lam mu g ⟨k, hk⟩ t else 0) 0 =
        erlangGenMean N C0 lam mu 0 := funext (htotal_eq 0)
    rw [hfun] at hd
    rcases cytonRates_erlang_eq hN C0 lam mu 0 t ht with ⟨hdiv, hdie⟩
    rw [hdiv, hdie]
    convert hd using 1
    have hlast_lt : N - 1 < N := Nat.sub_lt hN zero_lt_one
    simp only [hlast_lt, ↓reduceDIte]
    ring
  · intro g t ht
    have hd := (hgen (g + 1) t).hasDerivWithinAt (s := Set.Ici 0)
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel] at hd
    have hfun : genTotalOfStages (fun _ ↦ N)
        (fun g t k ↦ if hk : k < N then erlangGenStageMean N C0 lam mu g ⟨k, hk⟩ t else 0)
        (g + 1) = erlangGenMean N C0 lam mu (g + 1) := funext (htotal_eq (g + 1))
    rw [hfun] at hd
    rcases cytonRates_erlang_eq hN C0 lam mu g t ht with ⟨hdiv_g, _⟩
    rcases cytonRates_erlang_eq hN C0 lam mu (g + 1) t ht with ⟨hdiv_g1, hdie_g1⟩
    rw [hdiv_g, hdiv_g1, hdie_g1]
    convert hd using 1
    have hlast_lt : N - 1 < N := Nat.sub_lt hN zero_lt_one
    simp only [hlast_lt, ↓reduceDIte]
    ring

/-- Uniqueness corollary for Section 3.2.2: any solution $\widetilde{M}^g(t)$ of the Erlang
Cyton model with $\widetilde{M}^0(0) = C_0$ and $\widetilde{M}^g(0) = 0$ ($g \ge 1$) coincides
with `erlangGenMean N C0 lam mu` for all $t \ge 0$. -/
theorem eqOn_Ici_erlangGenMean_of_isCytonODESolOnIci {N : ℕ} (hN : 0 < N)
    {C0 lam mu : ℝ} {Mtilde : ℕ → ℝ → ℝ}
    (hode : IsCytonODESolOnIci C0 (fun _ ↦ 1) (fun _ ↦ gammaPDFReal (N : ℝ) lam)
      (fun _ ↦ exponentialPDFReal mu) Mtilde)
    (h0 : ∀ g : ℕ, Mtilde g 0 = if g = 0 then C0 else 0) (g : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    Mtilde g t = erlangGenMean N C0 lam mu g t :=
  eqOn_Ici_of_isCytonODESolOnIci hode (erlangGenMean_isCytonODESolOnIci hN C0 lam mu)
    (fun k ↦ by
      rw [h0 k, erlangGenMean_def]
      split_ifs with hk
      · subst hk
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hN⟩ : Fin N)),
          erlangGenStageMean_zero]
        simp only [↓reduceIte, and_self]
        have hrest : ∑ j ∈ Finset.univ.erase (⟨0, hN⟩ : Fin N),
            erlangGenStageMean N C0 lam mu 0 j 0 = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          rw [erlangGenStageMean_zero]
          have hj0 : j.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
          simp [hj0]
        rw [hrest, add_zero]
      · symm
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [erlangGenStageMean_zero]
        simp [hk])
    g t ht

/-- Counterexample to the printed expression $M^0_N(t) = \frac{\lambda^N t^{N-1}}{(N-1)!}
e^{-(\lambda+\mu)t}$ in `main.tex:693` (missing $C_0$ and writing $\lambda^N$ in place of
$\lambda^{N-1}$): for $N = 2$, $C_0 = 1$, $\lambda = 2$, $\mu = 0$, $t = 1$, the true value is
$M^0_2(1) = 2 e^{-2}$ (`n^{div}_0(1) = \lambda M^0_2(1) = 4 e^{-2}`), whereas the printed
formula evaluates to $4 e^{-2} \ne 2 e^{-2}$. -/
theorem cytonRates_erlang_zero_erratum_counterexample :
    erlangGenStageMean 2 1 2 0 0 ⟨1, by omega⟩ 1 = 2 * Real.exp (-2) ∧
      (2 : ℝ) ^ 2 * 1 ^ 1 / ((1 : ℕ).factorial : ℝ) * Real.exp (-(2 + 0) * 1) ≠
        erlangGenStageMean 2 1 2 0 0 ⟨1, by omega⟩ 1 := by
  rw [erlangGenStageMean_def]
  simp only [mul_zero, zero_add, pow_zero, one_mul, Nat.factorial_one, Nat.cast_one, div_one,
    pow_one]
  refine ⟨by norm_num, ?_⟩
  have hexp_pos : 0 < Real.exp (-2) := Real.exp_pos _
  intro h
  have hnorm : Real.exp (-((2 : ℝ) + 0) * 1) = Real.exp (-2) := by norm_num
  rw [hnorm] at h
  have h0 : 4 * Real.exp (-2) = 2 * Real.exp (-2) := by linear_combination h
  linarith

end Papers.arxiv_2112_00371
