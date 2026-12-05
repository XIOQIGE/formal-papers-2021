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

public import Papers.arxiv_2105_00880.ZeroRangeDefs
import Mathlib.Analysis.PSeries

/-!
# Non-Conservative Zero Range Process: Radon--Nikodym Bounds (Lemma 3.1)

This module proves Lemma 3.1 of
Dirk Erhard and Guilherme Reis, *Stochastic processes with competing reinforcements*,
`arXiv:2105.00880` (*Ann. Appl. Probab.*, DOI `10.1214/24-aap2073`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2105_00880.nczrRnRatio_eq_prod`: exact finite-horizon product representation of
  $\frac{dH}{dK}(\eta_0^m)$ on pure-creation trajectories $\eta_0^m \in \mathcal{A}^+$.
- `Papers.arxiv_2105_00880.nczrRnRatio_exists_pos_lower_bound_of_bddDegree`,
  `nczrRnRatio_exists_pos_lower_bound`: uniform positive lower bound $\delta > 0$ on
  $\frac{dH}{dK}(\eta_0^m)$ when $p > 1 + \max\{q, r, 0\}$.
- `Papers.arxiv_2105_00880.nczrRnRatio_eventually_lt`: uniform upper bound
  $\sup_{\eta_0^m \in \mathcal{A}^+} \frac{dH}{dK}(\eta_0^m) < \varepsilon$ for large $m$ when
  $p \le 1 + \max\{q, r\}$ on connected finite graphs with $|V| \ge 2$.

## Source correspondence

- `ER_Polynomial_Reinforcement_RW-R2.tex`, Section 3 and Section 3.1
  (`\label{sec:lem:NCZR}`, equations `\label{eq:exprdHdK}`).

## Formalization Notes

See `README.md#formalization-notes` (in `\label{eq:supdHK}`, $m_0$ also depends on
$N_{\eta_0}$, and $|V| \ge 2$ ensures $\deg_G(w) \ge 1$ for all $w \in V$).
-/

public section

namespace Papers.arxiv_2105_00880

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

section PrefixAndProduct

variable {V : Type*} [Fintype V]

/-- Total particle count along a pure-creation prefix grows by `+1` at each step. -/
theorem particleCount_nczrPureCreatePrefix {η₀ : V → ℕ} {m : ℕ} {η : Fin (m + 1) → V → ℕ}
    (hη : nczrPureCreatePrefix η₀ m η) (i : Fin (m + 1)) :
    particleCount (η i) = particleCount η₀ + i.1 := by
  rw [nczrPureCreatePrefix_def] at hη
  obtain ⟨k, hk⟩ := i
  induction k with
  | zero => simp [hη.1]
  | succ k ih =>
    have hklt : k < m := Nat.succ_lt_succ_iff.mp hk
    obtain ⟨v, hv⟩ := hη.2 ⟨k, hklt⟩
    change particleCount (η ⟨k + 1, hk⟩) = particleCount η₀ + (k + 1)
    have hsucc : (⟨k + 1, hk⟩ : Fin (m + 1)) = Fin.succ ⟨k, hklt⟩ := rfl
    have hcast : (⟨k, hklt⟩ : Fin m).castSucc = ⟨k, Nat.lt_trans k.lt_succ_self hk⟩ := rfl
    rw [hsucc, hv, particleCount_nczrCreate, hcast, ih (Nat.lt_trans k.lt_succ_self hk)]
    rfl

private theorem nczrRefLaw_prefix_step_pos [Nonempty V] (p : ℝ) (η : V → ℕ) (v : V) :
    0 < ((nczrRefKernel V p) η {nczrCreate η v}).toReal := by
  rw [nczrRefKernel_apply_create, ENNReal.toReal_ofReal
    (div_nonneg (nczrCreateWeight_pos p (η v)).le (nczrCreateSum_pos p η).le)]
  exact div_pos (nczrCreateWeight_pos p (η v)) (nczrCreateSum_pos p η)

private theorem nczrLaw_prefix_step_eq_mul_ref [Nonempty V] (G : SimpleGraph V) (p q r : ℝ)
    (η : V → ℕ) (v : V) :
    ((nczrKernel G p q r) η {nczrCreate η v}).toReal =
      (nczrCreateSum p η / nczrTotalWeight G p q r η) *
        ((nczrRefKernel V p) η {nczrCreate η v}).toReal := by
  rw [nczrKernel_apply_create, nczrRefKernel_apply_create]
  rw [ENNReal.toReal_ofReal (div_nonneg (nczrCreateWeight_pos p (η v)).le
        (nczrTotalWeight_pos G p q r η).le),
    ENNReal.toReal_ofReal (div_nonneg (nczrCreateWeight_pos p (η v)).le
        (nczrCreateSum_pos p η).le)]
  have hsum : nczrCreateSum p η ≠ 0 := (nczrCreateSum_pos p η).ne'
  field_simp

/-- The auxiliary Balls-in-Bins reference chain assigns strictly positive probability to every
pure-creation prefix `η` starting at `η₀`. -/
theorem nczrRefLaw_prefix_real_pos [Nonempty V] (p : ℝ) (η₀ : V → ℕ) (m : ℕ)
    {η : Fin (m + 1) → V → ℕ} (hη : nczrPureCreatePrefix η₀ m η) :
    0 < ((nczrRefLaw p η₀).map fun k (i : Fin (m + 1)) ↦ k i.1).real {η} := by
  rw [nczrPureCreatePrefix_def] at hη
  rw [Measure.real_def, nczrRefLaw_def, markovChainLaw_map_prefix_apply_singleton]
  rw [Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_of_mem hη.1.symm,
    Pi.one_apply, one_mul, ENNReal.toReal_prod]
  refine Finset.prod_pos fun k _ ↦ ?_
  obtain ⟨v, hv⟩ := hη.2 k
  rw [hv]
  exact nczrRefLaw_prefix_step_pos p (η k.castSucc) v

/-- Product identity for the prefix probability ratio (`\label{eq:exprdHdK}`, Eq. 3.7): on any
pure-creation prefix $\eta_0^m \in \mathcal{A}^+$ starting at $\eta_0$,
$\frac{dH}{dK}(\eta_0^m) = \prod_{k=0}^{m-1} \frac{\sum_{w} \eta_w(k)^p}
{\sum_{w} (\eta_w(k)^p + \eta_w(k)^q + \deg_G(w) \eta_w(k)^r)}$. -/
theorem nczrRnRatio_eq_prod [Nonempty V] (G : SimpleGraph V) (p q r : ℝ) (η₀ : V → ℕ) (m : ℕ)
    {η : Fin (m + 1) → V → ℕ} (hη : nczrPureCreatePrefix η₀ m η) :
    nczrRnRatio G p q r η₀ m η =
      ∏ k : Fin m, (nczrCreateSum p (η k.castSucc) /
        nczrTotalWeight G p q r (η k.castSucc)) := by
  have href_pos := nczrRefLaw_prefix_real_pos p η₀ m hη
  rw [nczrPureCreatePrefix_def] at hη
  rw [nczrRnRatio_def]
  have hnum : ((nczrLaw G p q r η₀).map fun h (i : Fin (m + 1)) ↦ h i.1).real {η} =
      (∏ k : Fin m, (nczrCreateSum p (η k.castSucc) /
        nczrTotalWeight G p q r (η k.castSucc))) *
      ((nczrRefLaw p η₀).map fun k (i : Fin (m + 1)) ↦ k i.1).real {η} := by
    rw [Measure.real_def, Measure.real_def, nczrLaw_def, nczrRefLaw_def,
      markovChainLaw_map_prefix_apply_singleton, markovChainLaw_map_prefix_apply_singleton,
      Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_of_mem hη.1.symm,
      Pi.one_apply, one_mul, one_mul, ENNReal.toReal_prod, ENNReal.toReal_prod,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    obtain ⟨v, hv⟩ := hη.2 k
    rw [hv]
    exact nczrLaw_prefix_step_eq_mul_ref G p q r (η k.castSucc) v
  rw [hnum, mul_div_cancel_right₀ _ href_pos.ne']

end PrefixAndProduct

/-! ### Section 3.1: Power-Sum Bounds (Eq. 3.8) -/

section PowerBounds

private lemma rpow_le_rpow_of_le_of_nonneg_exp {a b s : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hs : 0 ≤ s) : a ^ s ≤ b ^ s :=
  Real.rpow_le_rpow ha.le hab hs

private lemma rpow_le_rpow_of_le_of_nonpos_exp {a b s : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hs : s ≤ 0) : b ^ s ≤ a ^ s :=
  Real.rpow_le_rpow_of_nonpos ha hab hs

private lemma exists_max_site {V : Type*} [Finite V] [Nonempty V] (cfg : V → ℕ) :
    ∃ w : V, ∀ u : V, cfg u ≤ cfg w := by
  let _ := Fintype.ofFinite V
  obtain ⟨w, _, hw⟩ := Finset.exists_max_image (Finset.univ : Finset V) cfg Finset.univ_nonempty
  exact ⟨w, fun u ↦ hw u (Finset.mem_univ u)⟩

private lemma exists_pos_site_of_particleCount_pos {V : Type*} [Fintype V] (cfg : V → ℕ)
    (hpos : 1 ≤ particleCount cfg) : ∃ w : V, 1 ≤ cfg w := by
  by_contra hall
  push Not at hall
  have hzero : ∀ w : V, cfg w = 0 := fun w ↦ Nat.lt_one_iff.mp (hall w)
  have hcnt : particleCount cfg = 0 := by
    rw [particleCount_def]
    exact Finset.sum_eq_zero fun w _ ↦ hzero w
  omega

/-- Lower bound for $\sum_{w \in V} \eta_w^s$ when $N_\eta \ge 1$:
for $s \ge 0$, $\sum_w \eta_w^s \ge |V|^{-s} N_\eta^s$; for $s < 0$,
$\sum_w \eta_w^s \ge N_\eta^s$. -/
private lemma sum_nczrOtherWeight_lower {V : Type*} [Fintype V] [Nonempty V] (s : ℝ)
    (cfg : V → ℕ) (hpos : 1 ≤ particleCount cfg) :
    (min ((Fintype.card V : ℝ) ^ (-s)) 1) * (particleCount cfg : ℝ) ^ s ≤
      ∑ w : V, nczrOtherWeight s (cfg w) := by
  have hNpos : (0 : ℝ) < (particleCount cfg : ℝ) := by positivity
  have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  by_cases hs : 0 ≤ s
  · obtain ⟨w, hw⟩ := exists_max_site cfg
    have hsum_le : particleCount cfg ≤ Fintype.card V * cfg w := by
      rw [particleCount_def]
      calc ∑ u : V, cfg u ≤ ∑ _u : V, cfg w := Finset.sum_le_sum fun u _ ↦ hw u
        _ = Fintype.card V * cfg w := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have hwpos : 1 ≤ cfg w := by
      by_contra h0
      have hw0 : cfg w = 0 := by omega
      rw [hw0, mul_zero] at hsum_le
      omega
    have hdiv_le : (particleCount cfg : ℝ) / (Fintype.card V : ℝ) ≤ (cfg w : ℝ) := by
      rw [div_le_iff₀ hVpos, mul_comm]
      exact_mod_cast hsum_le
    have hpow_div : ((particleCount cfg : ℝ) / (Fintype.card V : ℝ)) ^ s ≤ (cfg w : ℝ) ^ s :=
      rpow_le_rpow_of_le_of_nonneg_exp (div_pos hNpos hVpos) hdiv_le hs
    rw [Real.div_rpow hNpos.le hVpos.le, div_eq_mul_inv, ← Real.rpow_neg hVpos.le,
      mul_comm] at hpow_div
    have hsingle : nczrOtherWeight s (cfg w) ≤ ∑ u : V, nczrOtherWeight s (cfg u) :=
      Finset.single_le_sum (fun u _ ↦ nczrOtherWeight_nonneg s (cfg u)) (Finset.mem_univ w)
    rw [nczrOtherWeight_of_pos s hwpos] at hsingle
    calc min ((Fintype.card V : ℝ) ^ (-s)) 1 * (particleCount cfg : ℝ) ^ s
        ≤ (Fintype.card V : ℝ) ^ (-s) * (particleCount cfg : ℝ) ^ s :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hNpos.le s)
      _ ≤ (cfg w : ℝ) ^ s := hpow_div
      _ ≤ ∑ u : V, nczrOtherWeight s (cfg u) := hsingle
  · push Not at hs
    obtain ⟨w, hw⟩ := exists_pos_site_of_particleCount_pos cfg hpos
    have hw_le : cfg w ≤ particleCount cfg := by
      rw [particleCount_def]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ w)
    have hpow : (particleCount cfg : ℝ) ^ s ≤ (cfg w : ℝ) ^ s :=
      rpow_le_rpow_of_le_of_nonpos_exp (by positivity) (by exact_mod_cast hw_le) hs.le
    have hsingle : nczrOtherWeight s (cfg w) ≤ ∑ u : V, nczrOtherWeight s (cfg u) :=
      Finset.single_le_sum (fun u _ ↦ nczrOtherWeight_nonneg s (cfg u)) (Finset.mem_univ w)
    rw [nczrOtherWeight_of_pos s hw] at hsingle
    calc min ((Fintype.card V : ℝ) ^ (-s)) 1 * (particleCount cfg : ℝ) ^ s
        ≤ 1 * (particleCount cfg : ℝ) ^ s :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hNpos.le s)
      _ = (particleCount cfg : ℝ) ^ s := one_mul _
      _ ≤ (cfg w : ℝ) ^ s := hpow
      _ ≤ ∑ u : V, nczrOtherWeight s (cfg u) := hsingle

private lemma sum_nczrOtherWeight_le_nczrCreateSum {V : Type*} [Fintype V] (p : ℝ)
    (cfg : V → ℕ) :
    ∑ w : V, nczrOtherWeight p (cfg w) ≤ nczrCreateSum p cfg := by
  rw [nczrCreateSum_def]
  refine Finset.sum_le_sum fun w _ ↦ ?_
  rcases eq_or_lt_of_le (Nat.zero_le (cfg w)) with hw0 | hwpos
  · simp [← hw0]
  · rw [nczrOtherWeight_of_pos p hwpos, nczrCreateWeight_of_pos p hwpos]

private lemma sum_nczrOtherWeight_upper {V : Type*} [Fintype V] (s : ℝ) (cfg : V → ℕ) :
    ∑ w : V, nczrOtherWeight s (cfg w) ≤
      (Fintype.card V : ℝ) * (if 0 ≤ s then (particleCount cfg : ℝ) ^ s else 1) := by
  have hterm : ∀ w : V,
      nczrOtherWeight s (cfg w) ≤ if 0 ≤ s then (particleCount cfg : ℝ) ^ s else 1 := by
    intro w
    rcases eq_or_lt_of_le (Nat.zero_le (cfg w)) with hw0 | hwpos
    · rw [← hw0, nczrOtherWeight_zero]
      split_ifs
      · exact Real.rpow_nonneg (Nat.cast_nonneg _) s
      · exact zero_le_one
    · rw [nczrOtherWeight_of_pos s hwpos]
      have hw_le : (cfg w : ℝ) ≤ (particleCount cfg : ℝ) := by
        rw [particleCount_def]
        exact_mod_cast Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ w)
      split_ifs with hs
      · exact rpow_le_rpow_of_le_of_nonneg_exp (by positivity) hw_le hs
      · have hw1 : (1 : ℝ) ≤ (cfg w : ℝ) := by exact_mod_cast hwpos
        have hs0 : s ≤ 0 := le_of_not_ge hs
        have h1 : (cfg w : ℝ) ^ s ≤ (1 : ℝ) ^ s :=
          rpow_le_rpow_of_le_of_nonpos_exp zero_lt_one hw1 hs0
        simpa using h1
  calc ∑ w : V, nczrOtherWeight s (cfg w)
      ≤ ∑ _w : V, (if 0 ≤ s then (particleCount cfg : ℝ) ^ s else 1) :=
        Finset.sum_le_sum fun w _ ↦ hterm w
    _ = (Fintype.card V : ℝ) * (if 0 ≤ s then (particleCount cfg : ℝ) ^ s else 1) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end PowerBounds

/-! ### Section 3.1: Lemma 3.1 -/

section Lemma31

private lemma one_add_inv_ge_exp_neg {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ≤ (1 + x)⁻¹ := by
  have h1x : 0 < 1 + x := by linarith
  rw [inv_eq_one_div, le_div_iff₀ h1x]
  have hexp : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  calc Real.exp (-x) * (1 + x) ≤ Real.exp (-x) * Real.exp x :=
        mul_le_mul_of_nonneg_left hexp (Real.exp_pos (-x)).le
    _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

private lemma one_add_inv_le_exp_neg_half {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 + t)⁻¹ ≤ Real.exp (-t / 2) := by
  have h1t : 0 < 1 + t := by linarith
  have hsub : (1 + t)⁻¹ = 1 - t / (1 + t) := by
    field_simp [h1t.ne']
    ring
  have hfrac : t / 2 ≤ t / (1 + t) :=
    div_le_div_of_nonneg_left ht0 h1t (by linarith)
  have hexp := Real.add_one_le_exp (-t / 2)
  linarith

private lemma summable_nat_add_one_rpow {α : ℝ} (hα : 1 < α) :
    Summable (fun n : ℕ ↦ ((n + 1 : ℝ) ^ (-α))) := by
  have hs : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ α) :=
    Real.summable_one_div_nat_rpow.mpr hα
  have hs' := hs.comp_injective Nat.succ_injective
  refine hs'.congr fun n ↦ ?_
  simp only [Function.comp_apply, Nat.cast_succ, one_div]
  rw [Real.rpow_neg (by positivity : (0 : ℝ) ≤ n + 1)]

private lemma nczr_ratio_sub_one {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (p q r : ℝ) (cfg : V → ℕ) :
    nczrTotalWeight G p q r cfg / nczrCreateSum p cfg - 1 =
      ((∑ w : V, nczrOtherWeight q (cfg w)) +
        ∑ w : V, ((G.neighborSet w).ncard : ℝ) * nczrOtherWeight r (cfg w)) /
          nczrCreateSum p cfg := by
  have hcsPos : 0 < nczrCreateSum p cfg := nczrCreateSum_pos p cfg
  rw [div_sub_one hcsPos.ne', nczrTotalWeight_def, nczrCreateSum_def]
  simp only [Finset.sum_add_distrib]
  congr 1
  ring_nf

private lemma ratio_excess_upper_of_bddDegree {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) {nV Δ : ℕ} (hnV : Fintype.card V = nV)
    (hΔ : ∀ w : V, (G.neighborSet w).ncard ≤ Δ) (p q r : ℝ) (cfg : V → ℕ) :
    let cP := min ((nV : ℝ) ^ (-p)) 1
    let cNum := ((nV : ℝ) + (nV : ℝ) * (Δ : ℝ)) / cP
    nczrTotalWeight G p q r cfg / nczrCreateSum p cfg - 1 ≤
      if 1 ≤ particleCount cfg then
        cNum * ((particleCount cfg : ℝ) ^ (max q 0 - p) +
          (particleCount cfg : ℝ) ^ (max r 0 - p))
      else 0 := by
  intro cP cNum
  have hcsPos : 0 < nczrCreateSum p cfg := nczrCreateSum_pos p cfg
  rw [nczr_ratio_sub_one]
  split_ifs with hpos
  · have hN1 : (1 : ℝ) ≤ (particleCount cfg : ℝ) := by exact_mod_cast hpos
    have hVpos : (0 : ℝ) < (nV : ℝ) := by rw [← hnV]; exact Nat.cast_pos.mpr Fintype.card_pos
    have hcPpos : 0 < cP := lt_min (Real.rpow_pos_of_pos hVpos (-p)) zero_lt_one
    have hlow : cP * (particleCount cfg : ℝ) ^ p ≤ nczrCreateSum p cfg := by
      have h1 := sum_nczrOtherWeight_lower p cfg hpos
      rw [hnV] at h1
      exact h1.trans (sum_nczrOtherWeight_le_nczrCreateSum p cfg)
    have hq_up : ∑ w : V, nczrOtherWeight q (cfg w) ≤
        (nV : ℝ) * (particleCount cfg : ℝ) ^ (max q 0) := by
      have h := sum_nczrOtherWeight_upper q cfg
      rw [hnV] at h
      refine h.trans (mul_le_mul_of_nonneg_left ?_ hVpos.le)
      split_ifs with hq0
      · simp [max_eq_left hq0]
      · simp [max_eq_right (le_of_not_ge hq0)]
    have hr_up : ∑ w : V, ((G.neighborSet w).ncard : ℝ) * nczrOtherWeight r (cfg w) ≤
        (nV : ℝ) * (Δ : ℝ) * (particleCount cfg : ℝ) ^ (max r 0) := by
      have h1 : ∑ w : V, ((G.neighborSet w).ncard : ℝ) * nczrOtherWeight r (cfg w) ≤
          ∑ w : V, (Δ : ℝ) * nczrOtherWeight r (cfg w) := by
        refine Finset.sum_le_sum fun w _ ↦ ?_
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hΔ w) (nczrOtherWeight_nonneg r (cfg w))
      rw [← Finset.mul_sum] at h1
      have h2 := sum_nczrOtherWeight_upper r cfg
      rw [hnV] at h2
      have h3 : (if 0 ≤ r then (particleCount cfg : ℝ) ^ r else 1) ≤
          (particleCount cfg : ℝ) ^ (max r 0) := by
        split_ifs with hr0
        · simp [max_eq_left hr0]
        · simp [max_eq_right (le_of_not_ge hr0)]
      calc ∑ w : V, ((G.neighborSet w).ncard : ℝ) * nczrOtherWeight r (cfg w)
          ≤ (Δ : ℝ) * ∑ w : V, nczrOtherWeight r (cfg w) := h1
        _ ≤ (Δ : ℝ) * ((nV : ℝ) * (particleCount cfg : ℝ) ^ (max r 0)) :=
            mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 hVpos.le))
              (Nat.cast_nonneg Δ)
        _ = (nV : ℝ) * (Δ : ℝ) * (particleCount cfg : ℝ) ^ (max r 0) := by ring
    have hnum_le : (∑ w : V, nczrOtherWeight q (cfg w)) +
          ∑ w : V, ((G.neighborSet w).ncard : ℝ) * nczrOtherWeight r (cfg w) ≤
        ((nV : ℝ) + (nV : ℝ) * (Δ : ℝ)) *
          ((particleCount cfg : ℝ) ^ (max q 0) + (particleCount cfg : ℝ) ^ (max r 0)) := by
      have hqp : 0 ≤ (particleCount cfg : ℝ) ^ (max q 0) := Real.rpow_nonneg (by positivity) _
      have hrp : 0 ≤ (particleCount cfg : ℝ) ^ (max r 0) := Real.rpow_nonneg (by positivity) _
      have h1 : (nV : ℝ) * (particleCount cfg : ℝ) ^ (max q 0) ≤
          ((nV : ℝ) + (nV : ℝ) * (Δ : ℝ)) * (particleCount cfg : ℝ) ^ (max q 0) := by
        nlinarith [mul_nonneg hVpos.le (Nat.cast_nonneg Δ : (0 : ℝ) ≤ Δ)]
      have h2 : (nV : ℝ) * (Δ : ℝ) * (particleCount cfg : ℝ) ^ (max r 0) ≤
          ((nV : ℝ) + (nV : ℝ) * (Δ : ℝ)) * (particleCount cfg : ℝ) ^ (max r 0) := by
        nlinarith [hVpos]
      linarith
    have hdiv_le : ((∑ w : V, nczrOtherWeight q (cfg w)) +
          ∑ w : V, ((G.neighborSet w).ncard : ℝ) * nczrOtherWeight r (cfg w)) /
            nczrCreateSum p cfg ≤
        (((nV : ℝ) + (nV : ℝ) * (Δ : ℝ)) *
          ((particleCount cfg : ℝ) ^ (max q 0) + (particleCount cfg : ℝ) ^ (max r 0))) /
            (cP * (particleCount cfg : ℝ) ^ p) :=
      div_le_div₀ (by positivity) hnum_le (mul_pos hcPpos (Real.rpow_pos_of_pos (by positivity) p))
        hlow
    refine hdiv_le.trans_eq ?_
    have hpow_q : (particleCount cfg : ℝ) ^ (max q 0) / (particleCount cfg : ℝ) ^ p =
        (particleCount cfg : ℝ) ^ (max q 0 - p) :=
      (Real.rpow_sub (by positivity) (max q 0) p).symm
    have hpow_r : (particleCount cfg : ℝ) ^ (max r 0) / (particleCount cfg : ℝ) ^ p =
        (particleCount cfg : ℝ) ^ (max r 0 - p) :=
      (Real.rpow_sub (by positivity) (max r 0) p).symm
    dsimp only [cNum]
    rw [← hpow_q, ← hpow_r]
    ring
  · have hzero : particleCount cfg = 0 := by omega
    have hall0 : ∀ w : V, cfg w = 0 := fun w ↦ by
      have hle : cfg w ≤ particleCount cfg := by
        rw [particleCount_def]
        exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ w)
      omega
    have hq0 : ∑ w : V, nczrOtherWeight q (cfg w) = 0 :=
      Finset.sum_eq_zero fun w _ ↦ by simp [hall0 w]
    have hr0 : ∑ w : V, ((G.neighborSet w).ncard : ℝ) * nczrOtherWeight r (cfg w) = 0 :=
      Finset.sum_eq_zero fun w _ ↦ by simp [hall0 w]
    simp [hq0, hr0]

/-- Lemma 3.1, first bullet: when
$p > 1 + \max\{q, r, 0\}$, there exists a uniform positive constant
$\delta = \delta(|V|, \Delta(G), p, q, r) > 0$ (independent of initial configuration $\eta_0$,
horizon $m$, and pure-creation prefix $\eta_0^m \in \mathcal{A}^+$) such that
$\frac{dH}{dK}(\eta_0^m) \ge \delta$. -/
theorem nczrRnRatio_exists_pos_lower_bound_of_bddDegree
    (nV Δ : ℕ) {p q r : ℝ} (hp : 1 + max q (max r 0) < p) :
    ∃ δ > 0, ∀ {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V),
      Fintype.card V = nV → (∀ w : V, (G.neighborSet w).ncard ≤ Δ) →
      ∀ (η₀ : V → ℕ) (m : ℕ) (η : Fin (m + 1) → V → ℕ),
        nczrPureCreatePrefix η₀ m η → δ ≤ nczrRnRatio G p q r η₀ m η := by
  by_cases hnV0 : nV = 0
  · refine ⟨1, zero_lt_one, fun {V} _ _ _ hc _ _ _ _ _ ↦ ?_⟩
    exfalso; have := Fintype.card_pos (α := V); omega
  have hnVpos : (0 : ℝ) < (nV : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hnV0)
  set cP := min ((nV : ℝ) ^ (-p)) 1
  set cNum := ((nV : ℝ) + (nV : ℝ) * (Δ : ℝ)) / cP
  have hcNum_nn : 0 ≤ cNum := by positivity
  have hsq : 1 < p - max q 0 := by
    have : max q 0 ≤ max q (max r 0) :=
      max_le (le_max_left _ _) (le_max_of_le_right (le_max_right _ _))
    linarith
  have hsr : 1 < p - max r 0 := by
    have : max r 0 ≤ max q (max r 0) :=
      max_le (le_max_of_le_right (le_max_left _ _)) (le_max_of_le_right (le_max_right _ _))
    linarith
  have hsum_q : Summable (fun n : ℕ ↦ ((n + 1 : ℝ) ^ (max q 0 - p))) := by
    simpa [neg_sub] using summable_nat_add_one_rpow hsq
  have hsum_r : Summable (fun n : ℕ ↦ ((n + 1 : ℝ) ^ (max r 0 - p))) := by
    simpa [neg_sub] using summable_nat_add_one_rpow hsr
  set B : ℝ := cNum * (∑' n : ℕ, (n + 1 : ℝ) ^ (max q 0 - p) +
    ∑' n : ℕ, (n + 1 : ℝ) ^ (max r 0 - p))
  refine ⟨Real.exp (-B), Real.exp_pos (-B), fun {V} _ _ G hcard hΔ η₀ m η hη ↦ ?_⟩
  rw [nczrRnRatio_eq_prod G p q r η₀ m hη]
  have hprod : ∏ k : Fin m, (nczrCreateSum p (η k.castSucc) /
        nczrTotalWeight G p q r (η k.castSucc)) ≥
      ∏ k : Fin m, Real.exp (-(nczrTotalWeight G p q r (η k.castSucc) /
        nczrCreateSum p (η k.castSucc) - 1)) := by
    refine Finset.prod_le_prod₀ (fun k _ ↦ (Real.exp_pos _).le) fun k _ ↦ ?_
    have hcsPos : 0 < nczrCreateSum p (η k.castSucc) := nczrCreateSum_pos p _
    have hxnn : 0 ≤ nczrTotalWeight G p q r (η k.castSucc) /
        nczrCreateSum p (η k.castSucc) - 1 := by
      have hle := nczrCreateSum_le_nczrTotalWeight G p q r (η k.castSucc)
      rw [sub_nonneg, le_div_iff₀ hcsPos, one_mul]
      exact hle
    have hinv : (1 + (nczrTotalWeight G p q r (η k.castSucc) /
        nczrCreateSum p (η k.castSucc) - 1))⁻¹ =
        nczrCreateSum p (η k.castSucc) / nczrTotalWeight G p q r (η k.castSucc) := by
      have htot : 0 < nczrTotalWeight G p q r (η k.castSucc) :=
        nczrTotalWeight_pos G p q r _
      field_simp [hcsPos.ne', htot.ne']
      ring
    rw [← hinv]
    exact one_add_inv_ge_exp_neg hxnn
  refine le_trans ?_ hprod
  rw [← Real.exp_sum]
  apply Real.exp_le_exp.mpr
  have hnegsum : ∑ k : Fin m, -(nczrTotalWeight G p q r (η k.castSucc) /
      nczrCreateSum p (η k.castSucc) - 1) =
      -∑ k : Fin m, (nczrTotalWeight G p q r (η k.castSucc) /
        nczrCreateSum p (η k.castSucc) - 1) := by
    simp
  rw [hnegsum, neg_le_neg_iff]
  let f : ℕ → ℝ := fun n ↦ cNum * ((n + 1 : ℝ) ^ (max q 0 - p) + (n + 1 : ℝ) ^ (max r 0 - p))
  have hf_nn : ∀ n, 0 ≤ f n := fun n ↦ by positivity
  have hf_sum : Summable f := (hsum_q.add hsum_r).mul_left cNum
  have hsum_step : ∑ k : Fin m, (nczrTotalWeight G p q r (η k.castSucc) /
        nczrCreateSum p (η k.castSucc) - 1) ≤
      ∑ k : Fin m, if 1 ≤ particleCount (η k.castSucc) then f (particleCount (η k.castSucc) - 1)
        else 0 := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hex := ratio_excess_upper_of_bddDegree G hcard hΔ p q r (η k.castSucc)
    dsimp only at hex
    split_ifs with hpos
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpos h)] at hex
      have hk1 : ((particleCount (η k.castSucc) : ℝ)) =
          ((particleCount (η k.castSucc) - 1 : ℕ) : ℝ) + 1 := by
        have : (particleCount (η k.castSucc) : ℕ) = (particleCount (η k.castSucc) - 1) + 1 := by
          omega
        exact_mod_cast this
      simpa [f, hk1] using hex
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpos)] at hex
      exact hex
  have hinj : Function.Injective (fun k : Fin m ↦ particleCount (η k.castSucc)) := by
    intro k₁ k₂ heq
    dsimp only at heq
    have h1 := particleCount_nczrPureCreatePrefix hη k₁.castSucc
    have h2 := particleCount_nczrPureCreatePrefix hη k₂.castSucc
    simp only [Fin.val_castSucc] at h1 h2
    rw [h1, h2] at heq
    exact Fin.ext (by omega)
  have hsub : ∑ k : Fin m, (if 1 ≤ particleCount (η k.castSucc) then
        f (particleCount (η k.castSucc) - 1) else 0) ≤ ∑' n : ℕ, f n := by
    let S := (Finset.univ : Finset (Fin m)).filter (fun k ↦ 1 ≤ particleCount (η k.castSucc))
    have hS : ∑ k : Fin m, (if 1 ≤ particleCount (η k.castSucc) then
          f (particleCount (η k.castSucc) - 1) else 0) =
        ∑ k ∈ S, f (particleCount (η k.castSucc) - 1) := by
      rw [← Finset.sum_filter]
    rw [hS]
    have hbij : ∑ k ∈ S, f (particleCount (η k.castSucc) - 1) =
        ∑ n ∈ S.image (fun k ↦ particleCount (η k.castSucc) - 1), f n := by
      symm
      refine Finset.sum_image fun k₁ hk₁ k₂ hk₂ heq ↦ ?_
      simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
      change particleCount (η k₁.castSucc) - 1 = particleCount (η k₂.castSucc) - 1 at heq
      have heq' : particleCount (η k₁.castSucc) = particleCount (η k₂.castSucc) := by omega
      exact hinj heq'
    rw [hbij]
    exact hf_sum.sum_le_tsum _ (fun n _ ↦ hf_nn n)
  have hB : ∑' n : ℕ, f n = B := by
    dsimp only [f, B]
    rw [tsum_mul_left, hsum_q.tsum_add hsum_r]
  exact hsum_step.trans (hsub.trans_eq hB)

/-- Fixed-graph corollary of `nczrRnRatio_exists_pos_lower_bound_of_bddDegree`:
for any finite graph `G` and $p > 1 + \max\{q, r, 0\}$, there exists $\delta > 0$ such that
$\delta \le \frac{dH}{dK}(\eta_0^m)$ uniformly in $\eta_0$, $m$, and
$\eta_0^m \in \mathcal{A}^+$. -/
theorem nczrRnRatio_exists_pos_lower_bound {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) {p q r : ℝ} (hp : 1 + max q (max r 0) < p) :
    ∃ δ > 0, ∀ (η₀ : V → ℕ) (m : ℕ) (η : Fin (m + 1) → V → ℕ),
      nczrPureCreatePrefix η₀ m η → δ ≤ nczrRnRatio G p q r η₀ m η := by
  classical
  obtain ⟨δ, hδ, h⟩ := nczrRnRatio_exists_pos_lower_bound_of_bddDegree (Fintype.card V)
    (Fintype.card V) hp
  refine ⟨δ, hδ, fun η₀ m η hη ↦ h G rfl (fun w ↦ ?_) η₀ m η hη⟩
  have hsub : (G.neighborFinset w).card ≤ Fintype.card V := Finset.card_le_univ _
  have hncard : (G.neighborSet w).ncard = (G.neighborFinset w).card := by
    have heq : (G.neighborSet w).ncard = ((G.neighborFinset w : Finset V) : Set V).ncard :=
      congrArg Set.ncard (G.coe_neighborFinset w).symm
    rw [heq, Set.ncard_coe_finset]
  omega

private lemma sum_rpow_neg_one_div_not_summable (N₀ : ℕ) :
    ¬ Summable (fun k : ℕ ↦ (N₀ + k + 1 : ℝ)⁻¹) := by
  intro hsum
  have h1 : Summable (fun n : ℕ ↦ (n : ℝ)⁻¹) := by
    have hshift : Summable (fun k : ℕ ↦ ((k + (N₀ + 1) : ℕ) : ℝ)⁻¹) := by
      refine hsum.congr fun k ↦ ?_
      congr 1
      push_cast
      ring
    exact (summable_nat_add_iff (N₀ + 1)).mp hshift
  exact Real.not_summable_natCast_inv h1

private lemma degree_pos_of_connected {V : Type*} [Finite V] [Nontrivial V]
    (G : SimpleGraph V) (hconn : G.Connected) (w : V) :
    1 ≤ (G.neighborSet w).ncard := by
  obtain ⟨u, hu⟩ := exists_ne w
  obtain ⟨pw⟩ := hconn w u
  cases pw with
  | nil => cases hu rfl
  | @cons _ y _ hadj _ =>
    exact (Set.ncard_pos ((G.neighborSet w).toFinite)).mpr ⟨y, hadj⟩

private lemma nonCreationWeight_lower_of_particleCount {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) (hconn : G.Connected) (q r : ℝ) (cfg : V → ℕ)
    (hpos : 1 ≤ particleCount cfg) :
    let cS := min (min ((Fintype.card V : ℝ) ^ (-q)) 1) (min ((Fintype.card V : ℝ) ^ (-r)) 1)
    cS * (particleCount cfg : ℝ) ^ (max q r) ≤
      (∑ w : V, nczrOtherWeight q (cfg w)) +
        ∑ w : V, ((G.neighborSet w).ncard : ℝ) * nczrOtherWeight r (cfg w) := by
  classical
  have hdeg := degree_pos_of_connected G hconn
  set cQ := min ((Fintype.card V : ℝ) ^ (-q)) 1
  set cR := min ((Fintype.card V : ℝ) ^ (-r)) 1
  set cS := min cQ cR
  have hNpos : (0 : ℝ) < (particleCount cfg : ℝ) := by positivity
  have hq_nn : 0 ≤ ∑ w : V, nczrOtherWeight q (cfg w) :=
    Finset.sum_nonneg fun w _ ↦ nczrOtherWeight_nonneg q (cfg w)
  have hr_nn : 0 ≤ ∑ w : V, ((G.neighborSet w).ncard : ℝ) * nczrOtherWeight r (cfg w) :=
    Finset.sum_nonneg fun w _ ↦
      mul_nonneg (Nat.cast_nonneg _) (nczrOtherWeight_nonneg r (cfg w))
  rcases le_total q r with hqr | hrq
  · rw [max_eq_right hqr]
    have hr_low : cR * (particleCount cfg : ℝ) ^ r ≤ ∑ w : V, nczrOtherWeight r (cfg w) :=
      sum_nczrOtherWeight_lower r cfg hpos
    have hdeg_sum : ∑ w : V, nczrOtherWeight r (cfg w) ≤
        ∑ w : V, ((G.neighborSet w).ncard : ℝ) * nczrOtherWeight r (cfg w) := by
      refine Finset.sum_le_sum fun w _ ↦ ?_
      exact le_mul_of_one_le_left (nczrOtherWeight_nonneg r (cfg w)) (by exact_mod_cast hdeg w)
    calc cS * (particleCount cfg : ℝ) ^ r
        ≤ cR * (particleCount cfg : ℝ) ^ r :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hNpos.le r)
      _ ≤ ∑ w : V, ((G.neighborSet w).ncard : ℝ) * nczrOtherWeight r (cfg w) :=
          hr_low.trans hdeg_sum
      _ ≤ _ := le_add_of_nonneg_left hq_nn
  · rw [max_eq_left hrq]
    have hq_low : cQ * (particleCount cfg : ℝ) ^ q ≤ ∑ w : V, nczrOtherWeight q (cfg w) :=
      sum_nczrOtherWeight_lower q cfg hpos
    calc cS * (particleCount cfg : ℝ) ^ q
        ≤ cQ * (particleCount cfg : ℝ) ^ q :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hNpos.le q)
      _ ≤ ∑ w : V, nczrOtherWeight q (cfg w) := hq_low
      _ ≤ _ := le_add_of_nonneg_right hr_nn

private lemma ratio_excess_lower_of_nonneg_p {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) (hconn : G.Connected) {p q r : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ 1 + max q r) :
    ∃ c₀ > 0, ∀ cfg : V → ℕ, 1 ≤ particleCount cfg →
      c₀ * (particleCount cfg : ℝ)⁻¹ ≤
        nczrTotalWeight G p q r cfg / nczrCreateSum p cfg - 1 := by
  classical
  set s := max q r
  set cQ := min ((Fintype.card V : ℝ) ^ (-q)) 1
  set cR := min ((Fintype.card V : ℝ) ^ (-r)) 1
  set cS := min cQ cR
  set cUp := (Fintype.card V : ℝ) * 2
  have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcQpos : 0 < cQ := lt_min (Real.rpow_pos_of_pos hVpos (-q)) zero_lt_one
  have hcRpos : 0 < cR := lt_min (Real.rpow_pos_of_pos hVpos (-r)) zero_lt_one
  have hcSpos : 0 < cS := lt_min hcQpos hcRpos
  have hcUp_pos : 0 < cUp := by positivity
  refine ⟨cS / cUp, div_pos hcSpos hcUp_pos, fun cfg hpos ↦ ?_⟩
  have hN1 : (1 : ℝ) ≤ (particleCount cfg : ℝ) := by exact_mod_cast hpos
  have hNpos : (0 : ℝ) < (particleCount cfg : ℝ) := by positivity
  have hcsPos : 0 < nczrCreateSum p cfg := nczrCreateSum_pos p cfg
  rw [nczr_ratio_sub_one]
  have hcs_up : nczrCreateSum p cfg ≤ cUp * (particleCount cfg : ℝ) ^ p := by
    rw [nczrCreateSum_def]
    have hsplit : ∑ w : V, nczrCreateWeight p (cfg w) ≤
        ∑ w : V, (1 + nczrOtherWeight p (cfg w)) := by
      refine Finset.sum_le_sum fun w _ ↦ ?_
      rcases eq_or_lt_of_le (Nat.zero_le (cfg w)) with hw0 | hwpos
      · simp [← hw0]
      · rw [nczrCreateWeight_of_pos p hwpos, nczrOtherWeight_of_pos p hwpos]
        linarith
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hsplit
    have hp_up := sum_nczrOtherWeight_upper p cfg
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp0 h)] at hp_up
    have h1pow : (1 : ℝ) ≤ (particleCount cfg : ℝ) ^ p := Real.one_le_rpow hN1 hp0
    have hVle : (Fintype.card V : ℝ) ≤ (Fintype.card V : ℝ) * (particleCount cfg : ℝ) ^ p :=
      le_mul_of_one_le_right hVpos.le h1pow
    calc ∑ w : V, nczrCreateWeight p (cfg w)
        ≤ (Fintype.card V : ℝ) + ∑ w : V, nczrOtherWeight p (cfg w) := hsplit
      _ ≤ (Fintype.card V : ℝ) + (Fintype.card V : ℝ) * (particleCount cfg : ℝ) ^ p :=
          add_le_add_right hp_up _
      _ ≤ (Fintype.card V : ℝ) * (particleCount cfg : ℝ) ^ p +
            (Fintype.card V : ℝ) * (particleCount cfg : ℝ) ^ p :=
          add_le_add_left hVle _
      _ = cUp * (particleCount cfg : ℝ) ^ p := by dsimp only [cUp]; ring
  have hnum_low := nonCreationWeight_lower_of_particleCount G hconn q r cfg hpos
  have hdiv_ge : (cS / cUp) * (particleCount cfg : ℝ) ^ (s - p) ≤
      ((∑ w : V, nczrOtherWeight q (cfg w)) +
        ∑ w : V, ((G.neighborSet w).ncard : ℝ) * nczrOtherWeight r (cfg w)) /
          nczrCreateSum p cfg := by
    have hnum_nn : 0 ≤ cS * (particleCount cfg : ℝ) ^ s :=
      mul_nonneg hcSpos.le (Real.rpow_nonneg hNpos.le s)
    have h1 : (cS * (particleCount cfg : ℝ) ^ s) / (cUp * (particleCount cfg : ℝ) ^ p) ≤
        ((∑ w : V, nczrOtherWeight q (cfg w)) +
          ∑ w : V, ((G.neighborSet w).ncard : ℝ) * nczrOtherWeight r (cfg w)) /
            nczrCreateSum p cfg :=
      div_le_div₀ (hnum_nn.trans hnum_low) hnum_low hcsPos hcs_up
    refine le_trans ?_ h1
    have hpow : (particleCount cfg : ℝ) ^ (s - p) =
        (particleCount cfg : ℝ) ^ s / (particleCount cfg : ℝ) ^ p :=
      Real.rpow_sub hNpos s p
    rw [hpow]
    ring_nf; rfl
  have hexp : (particleCount cfg : ℝ)⁻¹ ≤ (particleCount cfg : ℝ) ^ (s - p) := by
    rw [← Real.rpow_neg_one (particleCount cfg : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  exact (mul_le_mul_of_nonneg_left hexp (div_nonneg hcSpos.le hcUp_pos.le)).trans hdiv_ge

private lemma ratio_excess_lower_of_nonneg_max {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) (hconn : G.Connected) {p q r : ℝ} (hs : -1 ≤ max q r)
    (hp : p ≤ 1 + max q r) :
    ∃ c₀ > 0, ∀ cfg : V → ℕ, 1 ≤ particleCount cfg →
      c₀ * (particleCount cfg : ℝ)⁻¹ ≤
        nczrTotalWeight G p q r cfg / nczrCreateSum p cfg - 1 := by
  by_cases hp0 : 0 ≤ p
  · exact ratio_excess_lower_of_nonneg_p G hconn hp0 hp
  · push Not at hp0
    classical
    set s := max q r
    set cQ := min ((Fintype.card V : ℝ) ^ (-q)) 1
    set cR := min ((Fintype.card V : ℝ) ^ (-r)) 1
    set cS := min cQ cR
    set cUp := (Fintype.card V : ℝ)
    have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hcQpos : 0 < cQ := lt_min (Real.rpow_pos_of_pos hVpos (-q)) zero_lt_one
    have hcRpos : 0 < cR := lt_min (Real.rpow_pos_of_pos hVpos (-r)) zero_lt_one
    have hcSpos : 0 < cS := lt_min hcQpos hcRpos
    refine ⟨cS / cUp, div_pos hcSpos hVpos, fun cfg hpos ↦ ?_⟩
    have hN1 : (1 : ℝ) ≤ (particleCount cfg : ℝ) := by exact_mod_cast hpos
    have hNpos : (0 : ℝ) < (particleCount cfg : ℝ) := by positivity
    have hcsPos : 0 < nczrCreateSum p cfg := nczrCreateSum_pos p cfg
    rw [nczr_ratio_sub_one]
    have hcs_up : nczrCreateSum p cfg ≤ cUp := by
      rw [nczrCreateSum_def]
      calc ∑ w : V, nczrCreateWeight p (cfg w)
          ≤ ∑ _w : V, (1 : ℝ) := by
            refine Finset.sum_le_sum fun w _ ↦ ?_
            rcases eq_or_lt_of_le (Nat.zero_le (cfg w)) with hw0 | hwpos
            · simp [← hw0]
            · rw [nczrCreateWeight_of_pos p hwpos]
              have hw1 : (1 : ℝ) ≤ (cfg w : ℝ) := by exact_mod_cast hwpos
              have hle := Real.rpow_le_rpow_of_nonpos zero_lt_one hw1 hp0.le
              simpa using hle
        _ = cUp := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hnum_low : cS * (particleCount cfg : ℝ) ^ s ≤
        (∑ w : V, nczrOtherWeight q (cfg w)) +
          ∑ w : V, ((G.neighborSet w).ncard : ℝ) * nczrOtherWeight r (cfg w) :=
      nonCreationWeight_lower_of_particleCount G hconn q r cfg hpos
    have hdiv_ge : (cS / cUp) * (particleCount cfg : ℝ) ^ s ≤
        ((∑ w : V, nczrOtherWeight q (cfg w)) +
          ∑ w : V, ((G.neighborSet w).ncard : ℝ) * nczrOtherWeight r (cfg w)) /
            nczrCreateSum p cfg := by
      have hnum_nn : 0 ≤ cS * (particleCount cfg : ℝ) ^ s :=
        mul_nonneg hcSpos.le (Real.rpow_nonneg hNpos.le s)
      have h1 := div_le_div₀ (hnum_nn.trans hnum_low) hnum_low hcsPos hcs_up
      refine le_trans ?_ h1
      ring_nf; rfl
    have hexp : (particleCount cfg : ℝ)⁻¹ ≤ (particleCount cfg : ℝ) ^ s := by
      rw [← Real.rpow_neg_one (particleCount cfg : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hN1 hs
    exact (mul_le_mul_of_nonneg_left hexp (div_nonneg hcSpos.le hVpos.le)).trans hdiv_ge

private lemma ratio_excess_lower_of_pos_cfg {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) (hconn : G.Connected) {p q r : ℝ} (hp0 : p ≤ 0)
    (hp : p ≤ 1 + max q r) (cfg : V → ℕ) (hpos : ∀ w : V, 1 ≤ cfg w) :
    (Fintype.card V : ℝ)⁻¹ * (particleCount cfg : ℝ)⁻¹ ≤
      nczrTotalWeight G p q r cfg / nczrCreateSum p cfg - 1 := by
  classical
  have hdeg := degree_pos_of_connected G hconn
  obtain ⟨w₀, -, hw₀⟩ := Finset.exists_min_image (Finset.univ : Finset V) cfg Finset.univ_nonempty
  set m : ℕ := cfg w₀
  have hm1 : 1 ≤ m := hpos w₀
  have hm_le_N : m ≤ particleCount cfg := by
    rw [particleCount_def]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ w₀)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcsPos : 0 < nczrCreateSum p cfg := nczrCreateSum_pos p cfg
  rw [nczr_ratio_sub_one]
  have hcs_up : nczrCreateSum p cfg ≤ (Fintype.card V : ℝ) * (m : ℝ) ^ p := by
    rw [nczrCreateSum_def]
    calc ∑ w : V, nczrCreateWeight p (cfg w)
        ≤ ∑ _w : V, (m : ℝ) ^ p := by
          refine Finset.sum_le_sum fun w _ ↦ ?_
          rw [nczrCreateWeight_of_pos p (hpos w)]
          exact Real.rpow_le_rpow_of_nonpos hm_pos
            (by exact_mod_cast hw₀ w (Finset.mem_univ w)) hp0
      _ = (Fintype.card V : ℝ) * (m : ℝ) ^ p := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hnum_low : (m : ℝ) ^ (max q r) ≤
      (∑ w : V, nczrOtherWeight q (cfg w)) +
        ∑ w : V, ((G.neighborSet w).ncard : ℝ) * nczrOtherWeight r (cfg w) := by
    have hq_nn : 0 ≤ ∑ w : V, nczrOtherWeight q (cfg w) :=
      Finset.sum_nonneg fun w _ ↦ nczrOtherWeight_nonneg q (cfg w)
    have hr_nn : 0 ≤ ∑ w : V, ((G.neighborSet w).ncard : ℝ) * nczrOtherWeight r (cfg w) :=
      Finset.sum_nonneg fun w _ ↦
        mul_nonneg (Nat.cast_nonneg _) (nczrOtherWeight_nonneg r (cfg w))
    rcases le_total q r with hqr | hrq
    · rw [max_eq_right hqr]
      have hterm : (m : ℝ) ^ r ≤ ((G.neighborSet w₀).ncard : ℝ) * nczrOtherWeight r (cfg w₀) := by
        rw [nczrOtherWeight_of_pos r hm1]
        exact le_mul_of_one_le_left (Real.rpow_nonneg hm_pos.le r) (by exact_mod_cast hdeg w₀)
      have hsingle : ((G.neighborSet w₀).ncard : ℝ) * nczrOtherWeight r (cfg w₀) ≤
          ∑ w : V, ((G.neighborSet w).ncard : ℝ) * nczrOtherWeight r (cfg w) :=
        Finset.single_le_sum
          (fun w _ ↦ mul_nonneg (Nat.cast_nonneg (G.neighborSet w).ncard)
            (nczrOtherWeight_nonneg r (cfg w)))
          (Finset.mem_univ w₀)
      exact (hterm.trans hsingle).trans (le_add_of_nonneg_left hq_nn)
    · rw [max_eq_left hrq]
      have hterm : (m : ℝ) ^ q = nczrOtherWeight q (cfg w₀) :=
        (nczrOtherWeight_of_pos q hm1).symm
      have hsingle : nczrOtherWeight q (cfg w₀) ≤ ∑ w : V, nczrOtherWeight q (cfg w) :=
        Finset.single_le_sum
          (fun w _ ↦ nczrOtherWeight_nonneg q (cfg w)) (Finset.mem_univ w₀)
      exact (hterm.le.trans hsingle).trans (le_add_of_nonneg_right hr_nn)
  have hdiv_ge : (Fintype.card V : ℝ)⁻¹ * (m : ℝ) ^ (max q r - p) ≤
      ((∑ w : V, nczrOtherWeight q (cfg w)) +
        ∑ w : V, ((G.neighborSet w).ncard : ℝ) * nczrOtherWeight r (cfg w)) /
          nczrCreateSum p cfg := by
    have hnum_nn : 0 ≤ (m : ℝ) ^ (max q r) := Real.rpow_nonneg hm_pos.le _
    have h1 := div_le_div₀ (hnum_nn.trans hnum_low) hnum_low hcsPos hcs_up
    refine le_of_eq_of_le ?_ h1
    rw [Real.rpow_sub hm_pos]
    field_simp [hV_pos.ne', (Real.rpow_pos_of_pos hm_pos p).ne']
  have hexp1 : (particleCount cfg : ℝ)⁻¹ ≤ (m : ℝ) ^ (-1 : ℝ) := by
    rw [← Real.rpow_neg_one (particleCount cfg : ℝ)]
    exact Real.rpow_le_rpow_of_nonpos hm_pos (by exact_mod_cast hm_le_N) (by norm_num)
  have hexp2 : (m : ℝ) ^ (-1 : ℝ) ≤ (m : ℝ) ^ (max q r - p) :=
    Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith)
  exact (mul_le_mul_of_nonneg_left (hexp1.trans hexp2) (inv_nonneg.mpr hV_pos.le)).trans hdiv_ge

private lemma nczrPureCreatePrefix_ge_init {V : Type*} {η₀ : V → ℕ} {m : ℕ}
    {η : Fin (m + 1) → V → ℕ} (hη : nczrPureCreatePrefix η₀ m η)
    (i : Fin (m + 1)) (w : V) : η₀ w ≤ η i w := by
  rw [nczrPureCreatePrefix_def] at hη
  obtain ⟨k, hk⟩ := i
  induction k with
  | zero => rw [show (⟨0, hk⟩ : Fin (m + 1)) = 0 from rfl, hη.1]
  | succ k ih =>
    have hklt : k < m := Nat.succ_lt_succ_iff.mp hk
    obtain ⟨v, hv⟩ := hη.2 ⟨k, hklt⟩
    have hprev := ih (Nat.lt_trans k.lt_succ_self hk)
    have hstep : (η (Fin.castSucc ⟨k, hklt⟩)) w ≤ (η (Fin.succ ⟨k, hklt⟩)) w := by
      rw [hv]
      by_cases hwv : w = v
      · subst hwv; rw [nczrCreate_self]; omega
      · rw [nczrCreate_of_ne _ hwv]
    exact hprev.trans hstep

private lemma nczrRnRatio_eventually_lt_of_step_lower {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (p q r : ℝ) (η₀ : V → ℕ) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hlow : ∀ (m : ℕ) (η : Fin (m + 1) → V → ℕ), nczrPureCreatePrefix η₀ m η →
      ∀ k : Fin m, 1 ≤ k.1 →
        c₀ * (particleCount (η k.castSucc) : ℝ)⁻¹ ≤
          nczrTotalWeight G p q r (η k.castSucc) / nczrCreateSum p (η k.castSucc) - 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ η : Fin (m + 1) → V → ℕ,
      nczrPureCreatePrefix η₀ m η → nczrRnRatio G p q r η₀ m η < ε := by
  set c₁ := min c₀ 1
  have hc₁_pos : 0 < c₁ := lt_min hc₀ zero_lt_one
  have hc₁_le1 : c₁ ≤ 1 := min_le_right _ _
  have hc₁_lec0 : c₁ ≤ c₀ := min_le_left _ _
  have hnot : ¬ Summable (fun k : ℕ ↦ (particleCount η₀ + k + 1 : ℝ)⁻¹) :=
    sum_rpow_neg_one_div_not_summable (particleCount η₀)
  have hdiv : Filter.Tendsto
      (fun m : ℕ ↦ ∑ k ∈ Finset.range m, (particleCount η₀ + k + 1 : ℝ)⁻¹)
      Filter.atTop Filter.atTop := by
    rw [summable_iff_not_tendsto_nat_atTop_of_nonneg
      (fun k ↦ inv_nonneg.mpr (by positivity))] at hnot
    exact not_not.mp hnot
  have hM : ∃ m₁ : ℕ, ∀ m ≥ m₁,
      -(Real.log ε) / (c₁ / 2) < ∑ k ∈ Finset.range m, (particleCount η₀ + k + 1 : ℝ)⁻¹ := by
    obtain ⟨m₁, hm₁⟩ := Filter.eventually_atTop.mp (hdiv.eventually (Filter.eventually_ge_atTop
      (-(Real.log ε) / (c₁ / 2) + 1)))
    exact ⟨m₁, fun m hm ↦ lt_of_lt_of_le (by linarith) (hm₁ m hm)⟩
  obtain ⟨m₁, hm₁⟩ := hM
  refine ⟨m₁ + 1, fun m hm η hη ↦ ?_⟩
  rw [nczrRnRatio_eq_prod G p q r η₀ m hη]
  have hstep_le : ∀ k : Fin m,
      nczrCreateSum p (η k.castSucc) / nczrTotalWeight G p q r (η k.castSucc) ≤
        if 1 ≤ k.1 then
          Real.exp (-(c₁ / 2 * ((particleCount η₀ + (k.1 - 1) + 1 : ℕ) : ℝ)⁻¹))
        else 1 := by
    intro k
    have hcsPos : 0 < nczrCreateSum p (η k.castSucc) := nczrCreateSum_pos p _
    have htotPos : 0 < nczrTotalWeight G p q r (η k.castSucc) := nczrTotalWeight_pos G p q r _
    have hdiv_le_one : nczrCreateSum p (η k.castSucc) / nczrTotalWeight G p q r (η k.castSucc) ≤
        1 :=
      div_le_one_of_le₀ (nczrCreateSum_le_nczrTotalWeight G p q r _) htotPos.le
    split_ifs with hk1
    · have hpc : particleCount (η k.castSucc) = particleCount η₀ + k.1 := by
        simpa [Fin.val_castSucc] using particleCount_nczrPureCreatePrefix hη k.castSucc
      have hpc1 : 1 ≤ particleCount (η k.castSucc) := by omega
      have hpc_eq : (particleCount (η k.castSucc) : ℝ) =
          ((particleCount η₀ + (k.1 - 1) + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : particleCount (η k.castSucc) = particleCount η₀ + (k.1 - 1) + 1)
      set t := c₁ * (particleCount (η k.castSucc) : ℝ)⁻¹
      have ht_pos : 0 < t := mul_pos hc₁_pos (inv_pos.mpr (by positivity))
      have ht_le1 : t ≤ 1 := by
        have hinv1 : (particleCount (η k.castSucc) : ℝ)⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (by exact_mod_cast hpc1)
        calc t = c₁ * (particleCount (η k.castSucc) : ℝ)⁻¹ := rfl
          _ ≤ 1 * 1 := mul_le_mul hc₁_le1 hinv1 (by positivity) zero_le_one
          _ = 1 := one_mul 1
      have hinv_eq : nczrCreateSum p (η k.castSucc) / nczrTotalWeight G p q r (η k.castSucc) =
          (1 + (nczrTotalWeight G p q r (η k.castSucc) /
            nczrCreateSum p (η k.castSucc) - 1))⁻¹ := by
        field_simp [hcsPos.ne', htotPos.ne']
        ring
      have htx : t ≤ nczrTotalWeight G p q r (η k.castSucc) /
          nczrCreateSum p (η k.castSucc) - 1 := by
        have h1 : t ≤ c₀ * (particleCount (η k.castSucc) : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right hc₁_lec0 (by positivity)
        exact h1.trans (hlow m η hη k hk1)
      have hmono : (1 + (nczrTotalWeight G p q r (η k.castSucc) /
          nczrCreateSum p (η k.castSucc) - 1))⁻¹ ≤ (1 + t)⁻¹ :=
        inv_anti₀ (by linarith) (by linarith)
      have hexp : (1 + t)⁻¹ ≤ Real.exp (-t / 2) := one_add_inv_le_exp_neg_half ht_pos.le ht_le1
      rw [hinv_eq]
      refine (hmono.trans hexp).trans_eq ?_
      congr 1
      rw [← hpc_eq]
      dsimp only [t]
      ring
    · exact hdiv_le_one
  have hprod_le : ∏ k : Fin m, (nczrCreateSum p (η k.castSucc) /
        nczrTotalWeight G p q r (η k.castSucc)) ≤
      ∏ k : Fin m, (if 1 ≤ k.1 then
        Real.exp (-(c₁ / 2 * ((particleCount η₀ + (k.1 - 1) + 1 : ℕ) : ℝ)⁻¹))
      else 1) := by
    refine Finset.prod_le_prod₀ (fun k _ ↦
      div_nonneg (nczrCreateSum_pos p _).le (nczrTotalWeight_pos G p q r _).le)
      (fun k _ ↦ hstep_le k)
  have hprod_eq : ∏ k : Fin m, (if 1 ≤ k.1 then
        Real.exp (-(c₁ / 2 * ((particleCount η₀ + (k.1 - 1) + 1 : ℕ) : ℝ)⁻¹))
      else 1) =
      Real.exp (-(c₁ / 2 * ∑ j ∈ Finset.range (m - 1),
        (particleCount η₀ + j + 1 : ℝ)⁻¹)) := by
    have hre : ∏ k : Fin m, (if 1 ≤ k.1 then
          Real.exp (-(c₁ / 2 * ((particleCount η₀ + (k.1 - 1) + 1 : ℕ) : ℝ)⁻¹))
        else 1) =
        ∏ j ∈ Finset.range (m - 1),
          Real.exp (-(c₁ / 2 * (particleCount η₀ + j + 1 : ℝ)⁻¹)) := by
      rw [← Finset.prod_filter_ne_one]
      have hfilt : ((Finset.univ : Finset (Fin m)).filter fun k ↦
          (if 1 ≤ k.1 then
            Real.exp (-(c₁ / 2 * ((particleCount η₀ + (k.1 - 1) + 1 : ℕ) : ℝ)⁻¹))
          else 1) ≠ 1) = (Finset.univ : Finset (Fin m)).filter (fun k ↦ 1 ≤ k.1) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs with hk
        · simp only [hk, iff_true, ne_eq, Real.exp_eq_one_iff, neg_eq_zero, mul_eq_zero,
            div_eq_zero_iff, OfNat.ofNat_ne_zero, or_false, inv_eq_zero, not_or]
          exact ⟨hc₁_pos.ne', by positivity⟩
        · simp [hk]
      rw [hfilt]
      refine Finset.prod_bij (fun k _ ↦ k.1 - 1) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        rw [Finset.mem_range]
        omega
      · intro k₁ hk₁ k₂ hk₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
        exact Fin.ext (by omega)
      · intro j hj
        rw [Finset.mem_range] at hj
        have hjlt : j + 1 < m := by omega
        refine ⟨⟨j + 1, hjlt⟩, by simp, rfl⟩
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        simp only [hk, ↓reduceIte, Nat.cast_add, Nat.cast_one]
    have hneg_eq : ∑ j ∈ Finset.range (m - 1),
          -(c₁ / 2 * (particleCount η₀ + j + 1 : ℝ)⁻¹) =
        -(c₁ / 2 * ∑ j ∈ Finset.range (m - 1), (particleCount η₀ + j + 1 : ℝ)⁻¹) := by
      rw [Finset.sum_neg_distrib, Finset.mul_sum]
    rw [hre, ← Real.exp_sum, hneg_eq]
  have hsum_gt : -(Real.log ε) / (c₁ / 2) <
      ∑ j ∈ Finset.range (m - 1), (particleCount η₀ + j + 1 : ℝ)⁻¹ :=
    hm₁ (m - 1) (by omega)
  have hexp_lt : Real.exp (-(c₁ / 2 * ∑ j ∈ Finset.range (m - 1),
      (particleCount η₀ + j + 1 : ℝ)⁻¹)) < ε := by
    rw [← Real.exp_log hε]
    apply Real.exp_lt_exp.mpr
    have hmul : -(Real.log ε) < c₁ / 2 * ∑ j ∈ Finset.range (m - 1),
        (particleCount η₀ + j + 1 : ℝ)⁻¹ := by
      exact (div_lt_iff₀' (by positivity : 0 < c₁ / 2)).mp hsum_gt
    linarith
  exact (hprod_le.trans_eq hprod_eq).trans_lt hexp_lt

/-- Lemma 3.1, second bullet: on a connected finite
graph `G` with $|V| \ge 2$, under the condition $p \le 1 + \max\{q, r\}$ together with
$0 \le p$ or $-1 \le \max\{q, r\}$ (see `README.md#formalization-notes` for why $p < 0$ and
$\max\{q, r\} < -1$
fails under the $0^p = 1$ convention), for every initial configuration $\eta_0$ and every
$\varepsilon > 0$ there exists $m_0$ such that for all $m \ge m_0$ and every pure-creation prefix
$\eta_0^m \in \mathcal{A}^+$, $\frac{dH}{dK}(\eta_0^m) < \varepsilon$. -/
theorem nczrRnRatio_eventually_lt {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) (hconn : G.Connected) {p q r : ℝ} (hp : p ≤ 1 + max q r)
    (hnondeg : 0 ≤ p ∨ -1 ≤ max q r)
    (η₀ : V → ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ η : Fin (m + 1) → V → ℕ,
      nczrPureCreatePrefix η₀ m η → nczrRnRatio G p q r η₀ m η < ε := by
  have hlower : ∃ c₀ > 0, ∀ cfg : V → ℕ, 1 ≤ particleCount cfg →
      c₀ * (particleCount cfg : ℝ)⁻¹ ≤
        nczrTotalWeight G p q r cfg / nczrCreateSum p cfg - 1 := by
    rcases hnondeg with hp0 | hs
    · exact ratio_excess_lower_of_nonneg_p G hconn hp0 hp
    · exact ratio_excess_lower_of_nonneg_max G hconn hs hp
  obtain ⟨c₀, hc₀, hlow⟩ := hlower
  exact nczrRnRatio_eventually_lt_of_step_lower G p q r η₀ hc₀
    (fun m η hη k hk1 ↦ hlow (η k.castSucc) (by
      have hpc : particleCount (η k.castSucc) = particleCount η₀ + k.1 := by
        simpa [Fin.val_castSucc] using particleCount_nczrPureCreatePrefix hη k.castSucc
      omega)) hε

/-- Strictly positive initial configuration counterpart of `nczrRnRatio_eventually_lt` for all
$p \le 0$ and $p \le 1 + \max\{q, r\}$: when every site already carries at least one particle
($\forall w,\, 1 \le \eta_0(w)$), $0^p = 1$ never triggers along pure-creation prefixes and
$\frac{dH}{dK}(\eta_0^m) < \varepsilon$ for all sufficiently large $m$. -/
theorem nczrRnRatio_eventually_lt_of_pos_init {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) (hconn : G.Connected) {p q r : ℝ} (hp0 : p ≤ 0)
    (hp : p ≤ 1 + max q r) (η₀ : V → ℕ) (hη₀ : ∀ w : V, 1 ≤ η₀ w)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ η : Fin (m + 1) → V → ℕ,
      nczrPureCreatePrefix η₀ m η → nczrRnRatio G p q r η₀ m η < ε := by
  have hc₀ : (0 : ℝ) < (Fintype.card V : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  refine nczrRnRatio_eventually_lt_of_step_lower G p q r η₀ hc₀ (fun m η hη k _ ↦ ?_) hε
  exact ratio_excess_lower_of_pos_cfg G hconn hp0 hp (η k.castSucc)
    fun w ↦ (hη₀ w).trans (nczrPureCreatePrefix_ge_init hη k.castSucc w)

end Lemma31

end Papers.arxiv_2105_00880
