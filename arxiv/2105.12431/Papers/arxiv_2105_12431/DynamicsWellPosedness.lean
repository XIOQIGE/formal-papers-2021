module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioannis Kordonis, Athanasios-Rafail Lagos,
   George P. Papavassilopoulos, "Dynamic Games of Social Distancing during an Epidemic: Analysis
   of Asymmetric Solutions", arXiv:2105.12431 (v1), https://arxiv.org/abs/2105.12431. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_12431.Dynamics
public import Mathlib.Analysis.ODE.ExistUnique

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dynamic Social Distancing Game: Invariance, Positivity, and Uniqueness

This module formalizes the joint measurability, global $[0, 1]^2$-invariance, strict infection
positivity, and uniqueness of solutions to the continuum-agent SIR/SIRD infection dynamics
(1) under standing Assumptions 1–3, stated in Section 2, Section 3, and Appendix A.1 of
Kordonis, Lagos, and Papavassilopoulos (`arXiv:2105.12431v1`):

- `measurable_caratheodory_Icc`: joint Borel measurability on $\mathbb{R} \times [a, b]$ of
  Carathéodory functions $f(i, t)$ that are measurable in $i$ and continuous on $[a, b]$ in $t$,
  established via piecewise-linear hat-function interpolation.
- `invariant_unit_simplex_of_isIndividualDynamicsSol`: proof that every solution $(S^i(t), I^i(t))$
  to (1) starting in $[0, 1]^2$ remains in
  $0 \le S^i(t), 0 \le I^i(t), S^i(t) + I^i(t) \le 1$ on $[0, 1) \times [0, T]$,
  established without a priori boundedness assumptions via integrating-factor bounds and scalar
  Grönwall (`gronwall_integral_eq_zero`) on the negative part of $I^i$.
- `unique_isIndividualDynamicsSol`: uniqueness of the solution $(S^i(t), I^i(t))$ to
  (1) for all $i \in [0, 1)$ and $t \in [0, T]$, proved step-by-step
  via Fubini/Tonelli interchange and `gronwall_integral_eq_zero`.
- `IfStep_pos`: strict positivity $I^f_k > 0$ on every decision interval when at least one player
  type has $I^j(0) > 0$.

## Main declarations

- `Papers.arxiv_2105_12431.measurable_caratheodory_Icc`: Carathéodory joint measurability on
  $[a, b]$.
- `Papers.arxiv_2105_12431.invariant_unit_simplex_of_isIndividualDynamicsSol`: global
  $[0, 1]^2$-invariance for (1).
- `Papers.arxiv_2105_12431.unique_isIndividualDynamicsSol`: uniqueness of solutions to (1).
- `Papers.arxiv_2105_12431.IfStep_pos`: strict positivity of step public infected density $I^f_k$.

## Source correspondence

- Section 2, Section 3, and Appendix A.1 (`dynamicGame_.tex:218, 248, 591, 607`):
  `invariant_unit_simplex_of_isIndividualDynamicsSol`, `unique_isIndividualDynamicsSol`,
  `IfStep_pos`.
-/

open MeasureTheory Set Filter Topology
open scoped BigOperators NNReal

namespace Papers.arxiv_2105_12431

private noncomputable def hatBasis (m : ℕ) (q : Fin (m + 2)) (s : ℝ) : ℝ :=
  max 0 (1 - |((m + 1 : ℕ) : ℝ) * s - (q : ℝ)|)

private lemma continuous_hatBasis (m : ℕ) (q : Fin (m + 2)) : Continuous (hatBasis m q) := by
  unfold hatBasis
  exact continuous_const.max
    (continuous_const.sub ((continuous_const.mul continuous_id).sub continuous_const).abs)

private lemma hatBasis_nonneg (m : ℕ) (q : Fin (m + 2)) (s : ℝ) : 0 ≤ hatBasis m q s :=
  le_max_left _ _

private lemma hatBasis_eq_zero_of_one_le_abs (m : ℕ) (q : Fin (m + 2)) {s : ℝ}
    (hs : 1 ≤ |((m + 1 : ℕ) : ℝ) * s - (q : ℝ)|) : hatBasis m q s = 0 := by
  unfold hatBasis
  exact max_eq_left (sub_nonpos.mpr hs)

private lemma sum_hatBasis_eq_one (m : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ∑ q : Fin (m + 2), hatBasis m q s = 1 := by
  let M : ℝ := ((m + 1 : ℕ) : ℝ)
  have hM_pos : 0 < M := Nat.cast_pos.mpr (Nat.succ_pos m)
  let x : ℝ := M * s
  have hx0 : 0 ≤ x := mul_nonneg (le_of_lt hM_pos) hs0
  have hxM : x ≤ M := by
    calc
      x = M * s := rfl
      _ ≤ M * 1 := mul_le_mul_of_nonneg_left hs1 (le_of_lt hM_pos)
      _ = M := mul_one _
  let k : ℕ := min ⌊x⌋₊ m
  have hk_le_m : k ≤ m := min_le_right _ _
  have hk_le_x : (k : ℝ) ≤ x := by
    have h1 : k ≤ ⌊x⌋₊ := min_le_left _ _
    exact le_trans (Nat.cast_le.mpr h1) (Nat.floor_le hx0)
  have hx_le_k1 : x ≤ (k : ℝ) + 1 := by
    by_cases hfl : ⌊x⌋₊ ≤ m
    · have hk_eq : k = ⌊x⌋₊ := min_eq_left hfl
      rw [hk_eq]
      exact le_of_lt (Nat.lt_floor_add_one x)
    · have hfl_gt : m + 1 ≤ ⌊x⌋₊ := Nat.succ_le_of_lt (Nat.lt_of_not_ge hfl)
      have hk_eq : k = m := min_eq_right (le_of_lt (Nat.lt_of_not_ge hfl))
      rw [hk_eq]
      have hM_le_fl : ((m + 1 : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hfl_gt
      have hfl_le_x : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
      have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := Nat.cast_succ m
      linarith
  let q0 : Fin (m + 2) := ⟨k, by omega⟩
  let q1 : Fin (m + 2) := ⟨k + 1, by omega⟩
  have hq_ne : q0 ≠ q1 := by
    intro h
    have : k = k + 1 := congrArg Fin.val h
    omega
  have h_other : ∀ q ∈ (Finset.univ : Finset (Fin (m + 2))),
      q ∉ ({q0, q1} : Finset (Fin (m + 2))) → hatBasis m q s = 0 := by
    intro q _ hq
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
    have hq_val_ne0 : (q : ℕ) ≠ k := fun h ↦ hq.1 (Fin.ext h)
    have hq_val_ne1 : (q : ℕ) ≠ k + 1 := fun h ↦ hq.2 (Fin.ext h)
    refine hatBasis_eq_zero_of_one_le_abs m q ?_
    change 1 ≤ |x - (q : ℝ)|
    rcases lt_or_gt_of_ne hq_val_ne0 with hlt | hgt
    · have hq_le : (q : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      rw [abs_of_nonneg (by linarith)]
      linarith
    · have hq_ge : (k : ℝ) + 2 ≤ (q : ℝ) := by
        have : k + 2 ≤ (q : ℕ) := by omega
        exact_mod_cast this
      rw [abs_of_nonpos (by linarith)]
      linarith
  rw [← Finset.sum_subset (Finset.subset_univ ({q0, q1} : Finset (Fin (m + 2)))) h_other,
    Finset.sum_pair hq_ne]
  have h0 : hatBasis m q0 s = 1 - (x - (k : ℝ)) := by
    unfold hatBasis
    change max 0 (1 - |x - (k : ℝ)|) = 1 - (x - (k : ℝ))
    rw [abs_of_nonneg (sub_nonneg.mpr hk_le_x)]
    exact max_eq_right (by linarith)
  have h1 : hatBasis m q1 s = x - (k : ℝ) := by
    unfold hatBasis
    have hq1_cast : ((q1 : Fin (m + 2)) : ℝ) = (k : ℝ) + 1 := by simp [q1]
    change max 0 (1 - |x - ((q1 : Fin (m + 2)) : ℝ)|) = x - (k : ℝ)
    rw [hq1_cast, abs_of_nonpos (by linarith)]
    have h_alg : 1 - -(x - ((k : ℝ) + 1)) = x - (k : ℝ) := by ring
    rw [h_alg]
    exact max_eq_right (sub_nonneg.mpr hk_le_x)
  rw [h0, h1]
  ring

public section

/-- Carathéodory joint measurability: a real-valued function $f(i, t)$ that is Borel measurable
in $i \in \mathbb{R}$ for every $t \in [a, b]$ and continuous in $t \in [a, b]$ for every $i$
is jointly Borel measurable on $\mathbb{R} \times [a, b]$. -/
lemma measurable_caratheodory_Icc {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ → ℝ}
    (hmeas : ∀ t ∈ Icc a b, Measurable (fun i ↦ f i t))
    (hcont : ∀ i : ℝ, ContinuousOn (fun t ↦ f i t) (Icc a b)) :
    Measurable (fun p : ℝ × Icc a b ↦ f p.1 p.2.1) := by
  by_cases hab_eq : a = b
  · subst hab_eq
    have h_eq : (fun p : ℝ × Icc a a ↦ f p.1 p.2.1) = (fun p ↦ f p.1 a) := by
      ext ⟨i, ⟨t, ht⟩⟩
      have hta : t = a := le_antisymm ht.2 ht.1
      simp [hta]
    rw [h_eq]
    exact (hmeas a ⟨le_rfl, le_rfl⟩).comp measurable_fst
  · have hab_lt : a < b := lt_of_le_of_ne hab hab_eq
    have hba_pos : 0 < b - a := sub_pos.mpr hab_lt
    let grid : (m : ℕ) → Fin (m + 2) → ℝ := fun m q ↦
      a + ((q : ℝ) / ((m + 1 : ℕ) : ℝ)) * (b - a)
    have hgrid_mem : ∀ (m : ℕ) (q : Fin (m + 2)), grid m q ∈ Icc a b := by
      intro m q
      have hM_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
      have hq_nonneg : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg _
      have hq_le : (q : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_of_lt_succ q.isLt
      have hdiv0 : 0 ≤ (q : ℝ) / ((m + 1 : ℕ) : ℝ) := div_nonneg hq_nonneg (le_of_lt hM_pos)
      have hdiv1 : (q : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ 1 := (div_le_one hM_pos).mpr hq_le
      constructor
      · dsimp only [grid]
        linarith [mul_nonneg hdiv0 (le_of_lt hba_pos)]
      · dsimp only [grid]
        nlinarith
    let approx : ℕ → ℝ × Icc a b → ℝ := fun m p ↦
      ∑ q : Fin (m + 2), f p.1 (grid m q) * hatBasis m q ((p.2.1 - a) / (b - a))
    have happrox_meas : ∀ m : ℕ, Measurable (approx m) := by
      intro m
      refine Finset.measurable_sum Finset.univ fun q _ ↦ ?_
      have h1 : Measurable (fun p : ℝ × Icc a b ↦ f p.1 (grid m q)) :=
        (hmeas (grid m q) (hgrid_mem m q)).comp measurable_fst
      have h2 : Measurable (fun p : ℝ × Icc a b ↦
          hatBasis m q ((p.2.1 - a) / (b - a))) := by
        refine (continuous_hatBasis m q).measurable.comp ?_
        exact (((measurable_subtype_coe.comp measurable_snd).sub measurable_const).div
          measurable_const)
      exact h1.mul h2
    refine measurable_of_tendsto_metrizable happrox_meas (tendsto_pi_nhds.mpr fun ⟨i, ⟨t, ht⟩⟩ ↦ ?_)
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hcont_at : ContinuousWithinAt (fun τ ↦ f i τ) (Icc a b) t := hcont i t ht
    rw [Metric.continuousWithinAt_iff] at hcont_at
    obtain ⟨δ, hδ, hδ_prop⟩ := hcont_at (ε / 2) (half_pos hε)
    obtain ⟨N0, hN0⟩ := exists_nat_gt ((b - a) / δ)
    refine ⟨N0, fun m hm ↦ ?_⟩
    let s : ℝ := (t - a) / (b - a)
    have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr ht.1) (le_of_lt hba_pos)
    have hs1 : s ≤ 1 := (div_le_one hba_pos).mpr (sub_le_sub_right ht.2 a)
    have hsum1 : ∑ q : Fin (m + 2), hatBasis m q s = 1 := sum_hatBasis_eq_one m hs0 hs1
    have hdiff_eq : approx m (i, ⟨t, ht⟩) - f i t =
        ∑ q : Fin (m + 2), (f i (grid m q) - f i t) * hatBasis m q s := by
      dsimp only [approx]
      calc
        ∑ q : Fin (m + 2), f i (grid m q) * hatBasis m q s - f i t
          = ∑ q : Fin (m + 2), f i (grid m q) * hatBasis m q s -
              f i t * ∑ q : Fin (m + 2), hatBasis m q s := by rw [hsum1, mul_one]
        _ = ∑ q : Fin (m + 2), (f i (grid m q) * hatBasis m q s - f i t * hatBasis m q s) := by
              rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        _ = ∑ q : Fin (m + 2), (f i (grid m q) - f i t) * hatBasis m q s := by
              refine Finset.sum_congr rfl fun q _ ↦ by ring
    rw [Real.dist_eq, hdiff_eq]
    have hM_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
    have hstep_lt : (b - a) / ((m + 1 : ℕ) : ℝ) < δ := by
      have hm_gt : (b - a) / δ < ((m + 1 : ℕ) : ℝ) := by
        have hN0_le : (N0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_of_le hm
        linarith
      rw [div_lt_iff₀ hM_pos]
      rw [div_lt_iff₀ hδ] at hm_gt
      linarith
    have hterm_le : ∀ q : Fin (m + 2),
        |(f i (grid m q) - f i t) * hatBasis m q s| ≤ (ε / 2) * hatBasis m q s := by
      intro q
      rw [abs_mul, abs_of_nonneg (hatBasis_nonneg m q s)]
      by_cases hhat : hatBasis m q s = 0
      · simp [hhat]
      · have habs_lt_one : |((m + 1 : ℕ) : ℝ) * s - (q : ℝ)| < 1 := by
          by_contra hge
          push Not at hge
          exact hhat (hatBasis_eq_zero_of_one_le_abs m q hge)
        have hdist_grid : dist (grid m q) t < δ := by
          rw [Real.dist_eq]
          have h_id : grid m q - t =
              (((q : ℝ) - ((m + 1 : ℕ) : ℝ) * s) / ((m + 1 : ℕ) : ℝ)) * (b - a) := by
            dsimp only [grid, s]
            field_simp [ne_of_gt hM_pos, ne_of_gt hba_pos]
            ring
          rw [h_id, abs_mul, abs_div, abs_of_pos hM_pos, abs_of_pos hba_pos, abs_sub_comm]
          calc
            |((m + 1 : ℕ) : ℝ) * s - (q : ℝ)| / ((m + 1 : ℕ) : ℝ) * (b - a)
              ≤ 1 / ((m + 1 : ℕ) : ℝ) * (b - a) :=
                  mul_le_mul_of_nonneg_right
                    (div_le_div_of_nonneg_right (le_of_lt habs_lt_one) (le_of_lt hM_pos))
                    (le_of_lt hba_pos)
            _ = (b - a) / ((m + 1 : ℕ) : ℝ) := one_div_mul_eq_div _ _
            _ < δ := hstep_lt
        have hf_lt : |f i (grid m q) - f i t| < ε / 2 := by
          rw [← Real.dist_eq]
          exact hδ_prop (hgrid_mem m q) hdist_grid
        exact mul_le_mul_of_nonneg_right (le_of_lt hf_lt) (hatBasis_nonneg m q s)
    calc
      |∑ q : Fin (m + 2), (f i (grid m q) - f i t) * hatBasis m q s|
        ≤ ∑ q : Fin (m + 2), |(f i (grid m q) - f i t) * hatBasis m q s| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ q : Fin (m + 2), (ε / 2) * hatBasis m q s := Finset.sum_le_sum fun q _ ↦ hterm_le q
      _ = (ε / 2) * ∑ q : Fin (m + 2), hatBasis m q s := by rw [← Finset.mul_sum]
      _ = ε / 2 := by rw [hsum1, mul_one]
      _ < ε := half_lt_self hε

private lemma step_invariant_unit_simplex (P : GameParams) (prof : AdmissibleProfile P)
    {S I : ℝ → ℝ → ℝ} (k : Fin P.N)
    (hSa_bounds : ∀ i ∈ Ico (0 : ℝ) 1,
      0 ≤ S i (P.t k.castSucc) ∧ 0 ≤ I i (P.t k.castSucc) ∧
        S i (P.t k.castSucc) + I i (P.t k.castSucc) ≤ 1)
    (hcont : ∀ i ∈ Ico (0 : ℝ) 1,
      ContinuousOn (S i) (Icc (P.t k.castSucc) (P.t k.succ)) ∧
      ContinuousOn (I i) (Icc (P.t k.castSucc) (P.t k.succ)))
    (hI_meas : ∀ τ ∈ Icc (P.t k.castSucc) (P.t k.succ), Measurable (fun i ↦ I i τ))
    (hI_int : ∀ τ ∈ Icc (P.t k.castSucc) (P.t k.succ),
      IntegrableOn (fun i ↦ I i τ) (Ico (0 : ℝ) 1) volume)
    (hIf_cont : ContinuousOn (stepPublicDensity P prof I k) (Icc (P.t k.castSucc) (P.t k.succ)))
    (hderiv : ∀ i ∈ Ico (0 : ℝ) 1, ∀ τ ∈ Ioo (P.t k.castSucc) (P.t k.succ),
      HasDerivAt (S i) (-P.r * prof.act i k * stepPublicDensity P prof I k τ * S i τ) τ ∧
      HasDerivAt (I i) (P.r * prof.act i k * stepPublicDensity P prof I k τ * S i τ -
        P.αAgent i * I i τ) τ) :
    ∀ i ∈ Ico (0 : ℝ) 1, ∀ t ∈ Icc (P.t k.castSucc) (P.t k.succ),
      0 ≤ S i t ∧ 0 ≤ I i t ∧ S i t + I i t ≤ 1 := by
  let a := P.t k.castSucc
  let b := P.t k.succ
  have hab : a ≤ b := le_of_lt (P.ht_strictMono Fin.castSucc_lt_succ)
  have huM_pos : 0 < P.u_M := lt_trans P.hum P.hu_lt
  obtain ⟨M_If, hM_If⟩ := isCompact_Icc.exists_bound_of_continuousOn hIf_cont
  let M₀ : ℝ := max M_If 0
  have hM₀_nn : 0 ≤ M₀ := le_max_right _ _
  have hIf_abs : ∀ s ∈ Icc a b, |stepPublicDensity P prof I k s| ≤ M₀ := fun s hs ↦
    le_trans (by simpa [Real.norm_eq_abs] using hM_If s hs) (le_max_left _ _)
  have hS_eq : ∀ i ∈ Ico (0 : ℝ) 1, ∀ t ∈ Icc a b,
      S i t =
        S i a * Real.exp (-P.r * prof.act i k * ∫ s in a..t, stepPublicDensity P prof I k s) :=
    fun i hi t ht ↦ step_susceptible_integrating_factor hab (hcont i hi).1 hIf_cont
      (fun τ hτ ↦ (hderiv i hi τ hτ).1) ht
  let C_S : ℝ := Real.exp (P.r * P.u_M * (M₀ * (b - a)))
  have hC_S_pos : 0 < C_S := Real.exp_pos _
  have hS_bounds : ∀ i ∈ Ico (0 : ℝ) 1, ∀ t ∈ Icc a b, 0 ≤ S i t ∧ S i t ≤ C_S := by
    intro i hi t ht
    rw [hS_eq i hi t ht]
    refine ⟨mul_nonneg (hSa_bounds i hi).1 (Real.exp_pos _).le, ?_⟩
    have hSa_le : S i a ≤ 1 := by linarith [(hSa_bounds i hi).2.1, (hSa_bounds i hi).2.2]
    have hub := prof.mem_actionSpace i hi k
    have hu_nn : 0 ≤ prof.act i k := le_trans P.hum.le hub.1
    have hint_abs : |∫ s in a..t, stepPublicDensity P prof I k s| ≤ M₀ * (b - a) := by
      calc
        |∫ s in a..t, stepPublicDensity P prof I k s|
          ≤ ∫ s in a..t, |stepPublicDensity P prof I k s| :=
            intervalIntegral.abs_integral_le_integral_abs ht.1
        _ ≤ ∫ _ in a..t, M₀ := intervalIntegral.integral_mono_on ht.1
            ((hIf_cont.abs.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1)
            intervalIntegrable_const fun s hs ↦ hIf_abs s (Icc_subset_Icc le_rfl ht.2 hs)
        _ = (t - a) * M₀ := by rw [intervalIntegral.integral_const, smul_eq_mul]
        _ ≤ M₀ * (b - a) := by nlinarith [ht.2]
    have hexp_arg : -P.r * prof.act i k * ∫ s in a..t, stepPublicDensity P prof I k s ≤
        P.r * P.u_M * (M₀ * (b - a)) := by
      have h1 : P.r * prof.act i k * |∫ s in a..t, stepPublicDensity P prof I k s| ≤
          P.r * P.u_M * (M₀ * (b - a)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hub.2 P.hr.le) hint_abs (abs_nonneg _)
          (mul_nonneg P.hr.le huM_pos.le)
      have h2 := neg_le_abs (P.r * prof.act i k * ∫ s in a..t, stepPublicDensity P prof I k s)
      rw [abs_mul, abs_of_nonneg (mul_nonneg P.hr.le hu_nn)] at h2
      linarith
    calc
      S i a * Real.exp (-P.r * prof.act i k * ∫ s in a..t, stepPublicDensity P prof I k s)
        ≤ 1 * C_S := mul_le_mul hSa_le (Real.exp_le_exp.mpr hexp_arg)
          (Real.exp_pos _).le zero_le_one
      _ = C_S := one_mul _
  have hI_eq : ∀ i ∈ Ico (0 : ℝ) 1, ∀ t ∈ Icc a b,
      I i t = Real.exp (-P.αAgent i * (t - a)) * I i a +
        ∫ s in a..t, Real.exp (-P.αAgent i * (t - s)) *
          (P.r * prof.act i k * stepPublicDensity P prof I k s * S i s) := by
    intro i hi t ht
    let E : ℝ → ℝ := fun s ↦ Real.exp (P.αAgent i * (s - a)) * I i s
    let g : ℝ → ℝ := fun s ↦ Real.exp (P.αAgent i * (s - a)) *
      (P.r * prof.act i k * stepPublicDensity P prof I k s * S i s)
    have hE_cont : ContinuousOn E (Icc a t) :=
      (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const)))
        |>.continuousOn.mul ((hcont i hi).2.mono (Icc_subset_Icc le_rfl ht.2))
    have hg_cont : ContinuousOn g (Icc a t) :=
      (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const)))
        |>.continuousOn.mul
          ((continuousOn_const.mul (hIf_cont.mono (Icc_subset_Icc le_rfl ht.2))).mul
            ((hcont i hi).1.mono (Icc_subset_Icc le_rfl ht.2)))
    have hE_deriv : ∀ s ∈ Ioo a t, HasDerivAt E (g s) s := by
      intro s hs
      have hs_ab : s ∈ Ioo a b := Ioo_subset_Ioo le_rfl ht.2 hs
      have hexp : HasDerivAt (fun τ ↦ Real.exp (P.αAgent i * (τ - a)))
          (Real.exp (P.αAgent i * (s - a)) * P.αAgent i) s := by
        simpa using (((hasDerivAt_id s).sub_const a).const_mul (P.αAgent i)).exp
      convert hexp.mul (hderiv i hi s hs_ab).2 using 1
      dsimp only [g]; ring
    have hint_eq : ∫ s in a..t, g s = E t - E a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hE_cont hE_deriv
        (hg_cont.intervalIntegrable_of_Icc ht.1)
    have hEa : E a = I i a := by simp [E]
    have h_mul := congrArg (Real.exp (-P.αAgent i * (t - a)) * ·) hint_eq
    rw [hEa] at h_mul
    have h_lhs : Real.exp (-P.αAgent i * (t - a)) * ∫ s in a..t, g s =
        ∫ s in a..t, Real.exp (-P.αAgent i * (t - s)) *
          (P.r * prof.act i k * stepPublicDensity P prof I k s * S i s) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      dsimp only [g]
      rw [← mul_assoc, ← Real.exp_add]
      congr 1; congr 1; ring
    have h_rhs : Real.exp (-P.αAgent i * (t - a)) * (E t - I i a) =
        I i t - Real.exp (-P.αAgent i * (t - a)) * I i a := by
      dsimp only [E]
      rw [mul_sub, ← mul_assoc, ← Real.exp_add]
      have h0 : -P.αAgent i * (t - a) + P.αAgent i * (t - a) = 0 := by ring
      rw [h0, Real.exp_zero, one_mul]
    rw [h_lhs, h_rhs] at h_mul
    linarith
  let C_I : ℝ := 1 + P.r * P.u_M * C_S * M₀ * (b - a)
  have hI_abs_le : ∀ i ∈ Ico (0 : ℝ) 1, ∀ t ∈ Icc a b, |I i t| ≤ C_I := by
    intro i hi t ht
    rw [hI_eq i hi t ht]
    have hIa_le : I i a ≤ 1 := by linarith [(hSa_bounds i hi).1, (hSa_bounds i hi).2.2]
    have hα_pos : 0 < P.αAgent i := P.hα_pos _
    have h1 : |Real.exp (-P.αAgent i * (t - a)) * I i a| ≤ 1 := by
      have hexp1 : Real.exp (-P.αAgent i * (t - a)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hα_pos, ht.1])
      rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (hSa_bounds i hi).2.1]
      nlinarith [(hSa_bounds i hi).2.1, Real.exp_pos (-P.αAgent i * (t - a))]
    have hub := prof.mem_actionSpace i hi k
    have hu_nn : 0 ≤ prof.act i k := le_trans P.hum.le hub.1
    have hg_cont : ContinuousOn (fun s ↦ Real.exp (-P.αAgent i * (t - s)) *
        (P.r * prof.act i k * stepPublicDensity P prof I k s * S i s)) (Icc a t) :=
      (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id)))
        |>.continuousOn.mul
          ((continuousOn_const.mul (hIf_cont.mono (Icc_subset_Icc le_rfl ht.2))).mul
            ((hcont i hi).1.mono (Icc_subset_Icc le_rfl ht.2)))
    have h2 : |∫ s in a..t, Real.exp (-P.αAgent i * (t - s)) *
          (P.r * prof.act i k * stepPublicDensity P prof I k s * S i s)| ≤
        P.r * P.u_M * C_S * M₀ * (b - a) := by
      calc
        |∫ s in a..t, Real.exp (-P.αAgent i * (t - s)) *
              (P.r * prof.act i k * stepPublicDensity P prof I k s * S i s)|
          ≤ ∫ s in a..t, |Real.exp (-P.αAgent i * (t - s)) *
              (P.r * prof.act i k * stepPublicDensity P prof I k s * S i s)| :=
            intervalIntegral.abs_integral_le_integral_abs ht.1
        _ ≤ ∫ _ in a..t, P.r * P.u_M * C_S * M₀ := by
            refine intervalIntegral.integral_mono_on ht.1
              (hg_cont.abs.intervalIntegrable_of_Icc ht.1) intervalIntegrable_const fun s hs ↦ ?_
            have hs_ab := Icc_subset_Icc le_rfl ht.2 hs
            have hS_b := hS_bounds i hi s hs_ab
            have hexp1 : Real.exp (-P.αAgent i * (t - s)) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by nlinarith [hα_pos, hs.2])
            rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_mul, abs_mul,
              abs_of_nonneg (mul_nonneg P.hr.le hu_nn), abs_of_nonneg hS_b.1]
            have hcoef : Real.exp (-P.αAgent i * (t - s)) * (P.r * prof.act i k * S i s) ≤
                P.r * P.u_M * C_S := by
              have hA : P.r * prof.act i k * S i s ≤ P.r * P.u_M * C_S :=
                mul_le_mul (mul_le_mul_of_nonneg_left hub.2 P.hr.le) hS_b.2 hS_b.1
                  (mul_nonneg P.hr.le huM_pos.le)
              calc
                Real.exp (-P.αAgent i * (t - s)) * (P.r * prof.act i k * S i s)
                  ≤ 1 * (P.r * P.u_M * C_S) :=
                    mul_le_mul hexp1 hA (mul_nonneg (mul_nonneg P.hr.le hu_nn) hS_b.1) zero_le_one
                _ = P.r * P.u_M * C_S := one_mul _
            calc
              Real.exp (-P.αAgent i * (t - s)) *
                  (P.r * prof.act i k * |stepPublicDensity P prof I k s| * S i s)
                = (Real.exp (-P.αAgent i * (t - s)) * (P.r * prof.act i k * S i s)) *
                    |stepPublicDensity P prof I k s| := by ring
              _ ≤ (P.r * P.u_M * C_S) * M₀ := mul_le_mul hcoef (hIf_abs s hs_ab)
                  (abs_nonneg _) (mul_nonneg (mul_nonneg P.hr.le huM_pos.le) hC_S_pos.le)
              _ = P.r * P.u_M * C_S * M₀ := by ring
        _ = (t - a) * (P.r * P.u_M * C_S * M₀) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]
        _ ≤ P.r * P.u_M * C_S * M₀ * (b - a) := by
            have hnn : 0 ≤ P.r * P.u_M * C_S * M₀ :=
              mul_nonneg (mul_nonneg (mul_nonneg P.hr.le huM_pos.le) hC_S_pos.le) hM₀_nn
            nlinarith [ht.2]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  let Neg : ℝ → ℝ := fun t ↦ ∫ i in Ico (0 : ℝ) 1, max (-I i t) 0
  have hNeg_nn : ∀ t, 0 ≤ Neg t := fun t ↦
    setIntegral_nonneg measurableSet_Ico fun _ _ ↦ le_max_right _ _
  have hNeg_intOn :
      ∀ t ∈ Icc a b, IntegrableOn (fun i ↦ max (-I i t) 0) (Ico (0 : ℝ) 1) volume := by
    intro t ht
    have hmeas_t : Measurable (fun i ↦ max (-I i t) 0) :=
      (continuous_neg.max continuous_const).measurable.comp (hI_meas t ht)
    refine Integrable.of_bound hmeas_t.aestronglyMeasurable (max C_I 0) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with i hi
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact le_trans (max_le (neg_le_abs _) (abs_nonneg _))
      (le_trans (hI_abs_le i hi t ht) (le_max_left _ _))
  have hNeg_cont : ContinuousOn Neg (Icc a b) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_iff_continuousAt.mpr fun τ₀ ↦ ?_
    refine tendsto_integral_filter_of_norm_le_const ?_ ⟨max C_I 0, ?_⟩ ?_
    · refine Filter.Eventually.of_forall fun τ : Icc a b ↦ ?_
      exact ((continuous_neg.max continuous_const).measurable.comp
        (hI_meas τ.1 τ.2)).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun τ : Icc a b ↦ ?_
      filter_upwards [ae_restrict_mem measurableSet_Ico] with i hi
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact le_trans (max_le (neg_le_abs _) (abs_nonneg _))
        (le_trans (hI_abs_le i hi τ.1 τ.2) (le_max_left _ _))
    · filter_upwards [ae_restrict_mem measurableSet_Ico] with i hi
      have hci : Continuous (fun τ : Icc a b ↦ max (-I i τ.1) 0) :=
        (continuous_neg.max continuous_const).comp
          (continuousOn_iff_continuous_domRestrict.mp (hcont i hi).2)
      exact hci.continuousAt
  have hstep_neg_le : ∀ s ∈ Icc a b, -stepPublicDensity P prof I k s ≤ P.u_M * Neg s := by
    intro s hs
    have hact_int := integrableOn_I_mul_act_of_integrableOn P prof (hI_meas s hs) (hI_int s hs) k
    rw [stepPublicDensity_def, ← integral_neg]
    calc
      ∫ i in Ico (0 : ℝ) 1, -(I i s * prof.act i k)
        ≤ ∫ i in Ico (0 : ℝ) 1, P.u_M * max (-I i s) 0 := by
          refine setIntegral_mono_on hact_int.neg ((hNeg_intOn s hs).const_mul P.u_M)
            measurableSet_Ico fun i hi ↦ ?_
          have hub := prof.mem_actionSpace i hi k
          have hu_nn : 0 ≤ prof.act i k := le_trans P.hum.le hub.1
          rw [show -(I i s * prof.act i k) = (-I i s) * prof.act i k by ring]
          calc
            (-I i s) * prof.act i k ≤ max (-I i s) 0 * prof.act i k :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) hu_nn
            _ ≤ max (-I i s) 0 * P.u_M :=
              mul_le_mul_of_nonneg_left hub.2 (le_max_right _ _)
            _ = P.u_M * max (-I i s) 0 := mul_comm _ _
      _ = P.u_M * Neg s := integral_const_mul _ _
  let C_N : ℝ := P.r * P.u_M ^ 2 * C_S
  have hC_N_nn : 0 ≤ C_N := mul_nonneg (mul_nonneg P.hr.le (sq_nonneg _)) hC_S_pos.le
  have hNeg_gronwall : ∀ t ∈ Icc a b, Neg t ≤ C_N * ∫ s in a..t, Neg s := by
    intro t ht
    have hRHS_nn : 0 ≤ C_N * ∫ s in a..t, Neg s :=
      mul_nonneg hC_N_nn (intervalIntegral.integral_nonneg ht.1 fun s _ ↦ hNeg_nn s)
    have hI_lower : ∀ i ∈ Ico (0 : ℝ) 1, max (-I i t) 0 ≤ C_N * ∫ s in a..t, Neg s := by
      intro i hi
      refine max_le ?_ hRHS_nn
      have hub := prof.mem_actionSpace i hi k
      have hu_nn : 0 ≤ prof.act i k := le_trans P.hum.le hub.1
      have hα_pos : 0 < P.αAgent i := P.hα_pos _
      have h_eq_it := hI_eq i hi t ht
      have hterm0 : 0 ≤ Real.exp (-P.αAgent i * (t - a)) * I i a :=
        mul_nonneg (Real.exp_pos _).le (hSa_bounds i hi).2.1
      have h_int_cont : ContinuousOn (fun s ↦ Real.exp (-P.αAgent i * (t - s)) *
          (P.r * prof.act i k * (-stepPublicDensity P prof I k s) * S i s)) (Icc a t) :=
        (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id)))
          |>.continuousOn.mul ((continuousOn_const.mul
            (hIf_cont.neg.mono (Icc_subset_Icc le_rfl ht.2))).mul
              ((hcont i hi).1.mono (Icc_subset_Icc le_rfl ht.2)))
      calc
        -I i t ≤ - ∫ s in a..t, Real.exp (-P.αAgent i * (t - s)) *
            (P.r * prof.act i k * stepPublicDensity P prof I k s * S i s) := by linarith
        _ = ∫ s in a..t, Real.exp (-P.αAgent i * (t - s)) *
            (P.r * prof.act i k * (-stepPublicDensity P prof I k s) * S i s) := by
          rw [← intervalIntegral.integral_neg]
          refine intervalIntegral.integral_congr fun s _ ↦ ?_
          ring
        _ ≤ ∫ s in a..t, C_N * Neg s := by
          refine intervalIntegral.integral_mono_on ht.1
            (h_int_cont.intervalIntegrable_of_Icc ht.1)
            (((hNeg_cont.mono (Icc_subset_Icc le_rfl ht.2)).const_mul
              C_N).intervalIntegrable_of_Icc ht.1)
            fun s hs ↦ ?_
          have hs_ab := Icc_subset_Icc le_rfl ht.2 hs
          have hS_b := hS_bounds i hi s hs_ab
          have hcoeff_nn : 0 ≤ Real.exp (-P.αAgent i * (t - s)) * (P.r * prof.act i k * S i s) :=
            mul_nonneg (Real.exp_pos _).le (mul_nonneg (mul_nonneg P.hr.le hu_nn) hS_b.1)
          have hcoeff_le : Real.exp (-P.αAgent i * (t - s)) * (P.r * prof.act i k * S i s) ≤
              P.r * P.u_M * C_S := by
            have hexp1 : Real.exp (-P.αAgent i * (t - s)) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by nlinarith [hα_pos, hs.2])
            have hA : P.r * prof.act i k * S i s ≤ P.r * P.u_M * C_S :=
              mul_le_mul (mul_le_mul_of_nonneg_left hub.2 P.hr.le) hS_b.2 hS_b.1
                (mul_nonneg P.hr.le huM_pos.le)
            calc
              Real.exp (-P.αAgent i * (t - s)) * (P.r * prof.act i k * S i s)
                ≤ 1 * (P.r * P.u_M * C_S) :=
                  mul_le_mul hexp1 hA (mul_nonneg (mul_nonneg P.hr.le hu_nn) hS_b.1) zero_le_one
              _ = P.r * P.u_M * C_S := one_mul _
          have hneg_bd := hstep_neg_le s hs_ab
          have hneg_rhs_nn : 0 ≤ P.u_M * Neg s := mul_nonneg huM_pos.le (hNeg_nn s)
          calc
            Real.exp (-P.αAgent i * (t - s)) *
                (P.r * prof.act i k * (-stepPublicDensity P prof I k s) * S i s)
              = (Real.exp (-P.αAgent i * (t - s)) * (P.r * prof.act i k * S i s)) *
                  (-stepPublicDensity P prof I k s) := by ring
            _ ≤ (Real.exp (-P.αAgent i * (t - s)) * (P.r * prof.act i k * S i s)) *
                  (P.u_M * Neg s) := mul_le_mul_of_nonneg_left hneg_bd hcoeff_nn
            _ ≤ (P.r * P.u_M * C_S) * (P.u_M * Neg s) :=
                mul_le_mul_of_nonneg_right hcoeff_le hneg_rhs_nn
            _ = C_N * Neg s := by dsimp only [C_N]; ring
        _ = C_N * ∫ s in a..t, Neg s := intervalIntegral.integral_const_mul _ _
    calc
      Neg t = ∫ i in Ico (0 : ℝ) 1, max (-I i t) 0 := rfl
      _ ≤ ∫ _ in Ico (0 : ℝ) 1, (C_N * ∫ s in a..t, Neg s) :=
          setIntegral_mono_on (hNeg_intOn t ht) (integrableOn_const (by simp [Real.volume_Ico]))
            measurableSet_Ico hI_lower
      _ = C_N * ∫ s in a..t, Neg s := by
          simp [Measure.real, Real.volume_Ico]
  have hNeg_zero : ∀ t ∈ Icc a b, Neg t = 0 :=
    gronwall_integral_eq_zero hab hC_N_nn hNeg_cont (fun t _ ↦ hNeg_nn t) hNeg_gronwall
  have hIf_nonneg : ∀ s ∈ Icc a b, 0 ≤ stepPublicDensity P prof I k s := by
    intro s hs
    have hle := hstep_neg_le s hs
    rw [hNeg_zero s hs, mul_zero] at hle
    linarith
  have hI_nonneg : ∀ i ∈ Ico (0 : ℝ) 1, ∀ t ∈ Icc a b, 0 ≤ I i t := by
    intro i hi t ht
    rw [hI_eq i hi t ht]
    have h1 : 0 ≤ Real.exp (-P.αAgent i * (t - a)) * I i a :=
      mul_nonneg (Real.exp_pos _).le (hSa_bounds i hi).2.1
    have h2 : 0 ≤ ∫ s in a..t, Real.exp (-P.αAgent i * (t - s)) *
        (P.r * prof.act i k * stepPublicDensity P prof I k s * S i s) := by
      refine intervalIntegral.integral_nonneg ht.1 fun s hs ↦ ?_
      have hs_ab : s ∈ Icc a b := Icc_subset_Icc le_rfl ht.2 hs
      exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (mul_nonneg (mul_nonneg P.hr.le
        (le_trans P.hum.le (prof.mem_actionSpace i hi k).1)) (hIf_nonneg s hs_ab))
        (hS_bounds i hi s hs_ab).1)
    exact add_nonneg h1 h2
  have hSI_le : ∀ i ∈ Ico (0 : ℝ) 1, ∀ t ∈ Icc a b, S i t + I i t ≤ 1 := by
    intro i hi t ht
    let Sum := fun τ ↦ S i τ + I i τ
    have hSum_cont : ContinuousOn Sum (Icc a b) := (hcont i hi).1.add (hcont i hi).2
    have hSum_deriv : ∀ τ ∈ Ioo a b, HasDerivAt Sum (-P.αAgent i * I i τ) τ := by
      intro τ hτ
      have hd := (hderiv i hi τ hτ).1.add (hderiv i hi τ hτ).2
      convert hd using 1
      ring
    have hSum_anti : AntitoneOn Sum (Icc a b) :=
      antitoneOn_of_deriv_nonpos (convex_Icc a b) hSum_cont
        (fun τ hτ ↦
          (hSum_deriv τ (interior_Icc (a := a) (b := b) ▸
            hτ)).differentiableAt.differentiableWithinAt)
        (fun τ hτ ↦ by
          have hτ' : τ ∈ Ioo a b := interior_Icc (a := a) (b := b) ▸ hτ
          rw [(hSum_deriv τ hτ').deriv]
          exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (P.hα_pos _).le)
            (hI_nonneg i hi τ (Ioo_subset_Icc_self hτ')))
    exact (hSum_anti ⟨le_rfl, hab⟩ ht ht.1).trans (hSa_bounds i hi).2.2
  exact fun i hi t ht ↦ ⟨(hS_bounds i hi t ht).1, hI_nonneg i hi t ht, hSI_le i hi t ht⟩

/-- Global $[0, 1]^2$-invariance (Appendix A.1, `dynamicGame_.tex:591`): every solution `(S, I)`
to `\eqref{individual_dynamics}` starting from `(S0, I0) ∈ [0, 1]^2` remains in
$0 \le S^i(\tau), 0 \le I^i(\tau), S^i(\tau) + I^i(\tau) \le 1$ on $[0, 1) \times [0, T]$. -/
theorem invariant_unit_simplex_of_isIndividualDynamicsSol (P : GameParams)
    (prof : AdmissibleProfile P) {S I : ℝ → ℝ → ℝ} (hsol : IsIndividualDynamicsSol P prof S I) :
    ∀ i ∈ Ico (0 : ℝ) 1, ∀ τ ∈ Icc (0 : ℝ) P.T,
      0 ≤ S i τ ∧ 0 ≤ I i τ ∧ S i τ + I i τ ≤ 1 := by
  obtain ⟨hinit, hcont, hmeas, hInt, hstepCont, hderiv⟩ :=
    (isIndividualDynamicsSol_iff P prof S I).mp hsol
  have hgrid : ∀ (n : ℕ) (hn : n ≤ P.N),
      ∀ i ∈ Ico (0 : ℝ) 1, ∀ τ ∈ Icc (0 : ℝ) (P.t ⟨n, Nat.lt_succ_of_le hn⟩),
        0 ≤ S i τ ∧ 0 ≤ I i τ ∧ S i τ + I i τ ≤ 1 := by
    intro n
    induction n with
    | zero =>
      intro hn i hi τ hτ
      have ht0_eq : P.t ⟨0, Nat.lt_succ_of_le hn⟩ = 0 := P.ht0
      rw [ht0_eq] at hτ
      have hτ0 : τ = 0 := le_antisymm hτ.2 hτ.1
      subst hτ0
      rw [(hinit i hi).1, (hinit i hi).2]
      exact ⟨le_of_lt (P.hS0_pos _), P.hI0_nonneg _, P.hSI0_le _⟩
    | succ n ih =>
      intro hn i hi τ hτ
      have hn' : n ≤ P.N := Nat.le_of_succ_le hn
      let k : Fin P.N := ⟨n, hn⟩
      by_cases hle : τ ≤ P.t k.castSucc
      · exact ih hn' i hi τ ⟨hτ.1, hle⟩
      · have ha0 : 0 ≤ P.t k.castSucc := by
          rw [← P.ht0]; exact P.ht_strictMono.monotone (Fin.zero_le _)
        have hbT : P.t k.succ ≤ P.T := by
          rw [← P.htN]; exact P.ht_strictMono.monotone (Fin.le_last _)
        have hstep_sub : Icc (P.t k.castSucc) (P.t k.succ) ⊆ Icc (0 : ℝ) P.T :=
          Icc_subset_Icc ha0 hbT
        have hstep := step_invariant_unit_simplex P prof k
          (fun a ha ↦ ih hn' a ha (P.t k.castSucc) ⟨ha0, le_rfl⟩)
          (fun a ha ↦ ⟨(hcont a ha).1.mono hstep_sub, (hcont a ha).2.mono hstep_sub⟩)
          (fun s hs ↦ (hmeas s (hstep_sub hs)).2)
          (fun s hs ↦ hInt s (hstep_sub hs))
          (hstepCont k)
          (fun a ha s hs ↦ by
            have hd := hderiv k a ha s hs
            rwa [infectedPublicDensity_eqOn_Ioo P prof I k hs] at hd)
        exact hstep i hi τ ⟨le_of_lt (lt_of_not_ge hle), hτ.2⟩
  intro i hi τ hτ
  have htN_eq : P.t ⟨P.N, Nat.lt_succ_self P.N⟩ = P.T := P.htN
  rw [← htN_eq] at hτ
  exact hgrid P.N le_rfl i hi τ hτ

private lemma stepPublicDensity_bound (P : GameParams) (prof : AdmissibleProfile P)
    {S I : ℝ → ℝ → ℝ} (hsol : IsIndividualDynamicsSol P prof S I) (k : Fin P.N)
    {s : ℝ} (hs : s ∈ Icc (P.t k.castSucc) (P.t k.succ)) :
    0 ≤ stepPublicDensity P prof I k s ∧ stepPublicDensity P prof I k s ≤ 1 := by
  have hbounds := invariant_unit_simplex_of_isIndividualDynamicsSol P prof hsol
  have ha0 : 0 ≤ P.t k.castSucc := by
    rw [← P.ht0]; exact P.ht_strictMono.monotone (Fin.zero_le _)
  have hbT : P.t k.succ ≤ P.T := by
    rw [← P.htN]; exact P.ht_strictMono.monotone (Fin.le_last _)
  have hs0T : s ∈ Icc (0 : ℝ) P.T := Icc_subset_Icc ha0 hbT hs
  rw [stepPublicDensity_def]
  refine ⟨setIntegral_nonneg measurableSet_Ico fun a ha ↦ ?_, ?_⟩
  · exact mul_nonneg (hbounds a ha s hs0T).2.1
      (le_trans (le_of_lt P.hum) (prof.mem_actionSpace a ha k).1)
  · have h_int := integrableOn_I_mul_act P prof hsol hs0T k
    calc
      ∫ a in Ico (0 : ℝ) 1, I a s * prof.act a k
        ≤ ∫ _ in Ico (0 : ℝ) 1, (1 : ℝ) := by
            refine setIntegral_mono_on h_int (integrableOn_const (by simp [Real.volume_Ico]))
              measurableSet_Ico fun a ha ↦ ?_
            have hIb := hbounds a ha s hs0T
            have hub := prof.mem_actionSpace a ha k
            nlinarith [P.huM]
      _ = 1 := by simp [Measure.real, Real.volume_Ico]

private lemma stepPublicDensity_sub_le (P : GameParams) (prof : AdmissibleProfile P)
    {S₁ I₁ S₂ I₂ : ℝ → ℝ → ℝ} (hsol1 : IsIndividualDynamicsSol P prof S₁ I₁)
    (hsol2 : IsIndividualDynamicsSol P prof S₂ I₂) (k : Fin P.N)
    {s : ℝ} (hs : s ∈ Icc (P.t k.castSucc) (P.t k.succ)) :
    |stepPublicDensity P prof I₁ k s - stepPublicDensity P prof I₂ k s| ≤
      ∫ a in Ico (0 : ℝ) 1, (|S₁ a s - S₂ a s| + |I₁ a s - I₂ a s|) := by
  have hbounds1 := invariant_unit_simplex_of_isIndividualDynamicsSol P prof hsol1
  have hbounds2 := invariant_unit_simplex_of_isIndividualDynamicsSol P prof hsol2
  have hmeas1 := ((isIndividualDynamicsSol_iff P prof S₁ I₁).mp hsol1).2.2.1
  have hmeas2 := ((isIndividualDynamicsSol_iff P prof S₂ I₂).mp hsol2).2.2.1
  have ha0 : 0 ≤ P.t k.castSucc := by
    rw [← P.ht0]; exact P.ht_strictMono.monotone (Fin.zero_le _)
  have hbT : P.t k.succ ≤ P.T := by
    rw [← P.htN]; exact P.ht_strictMono.monotone (Fin.le_last _)
  have hs0T : s ∈ Icc (0 : ℝ) P.T := Icc_subset_Icc ha0 hbT hs
  have hint1 := integrableOn_I_mul_act P prof hsol1 hs0T k
  have hint2 := integrableOn_I_mul_act P prof hsol2 hs0T k
  have hint_dom : IntegrableOn (fun a ↦ |S₁ a s - S₂ a s| + |I₁ a s - I₂ a s|)
      (Ico (0 : ℝ) 1) volume := by
    have hm_dom : Measurable (fun a ↦ |S₁ a s - S₂ a s| + |I₁ a s - I₂ a s|) :=
      (measurable_norm.comp ((hmeas1 s hs0T).1.sub (hmeas2 s hs0T).1)).add
        (measurable_norm.comp ((hmeas1 s hs0T).2.sub (hmeas2 s hs0T).2))
    refine Integrable.of_bound hm_dom.aestronglyMeasurable 4 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with a ha
    have h1 := hbounds1 a ha s hs0T
    have h2 := hbounds2 a ha s hs0T
    rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))]
    have hS : |S₁ a s - S₂ a s| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith [h1.1, h1.2.2, h2.1, h2.2.2]
    have hI : |I₁ a s - I₂ a s| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith [h1.2.1, h1.2.2, h2.2.1, h2.2.2]
    linarith
  rw [stepPublicDensity_def, stepPublicDensity_def, ← integral_sub hint1 hint2]
  calc
    |∫ a in Ico (0 : ℝ) 1, (I₁ a s * prof.act a k - I₂ a s * prof.act a k)|
      ≤ ∫ a in Ico (0 : ℝ) 1, |I₁ a s * prof.act a k - I₂ a s * prof.act a k| :=
          abs_integral_le_integral_abs
    _ ≤ ∫ a in Ico (0 : ℝ) 1, (|S₁ a s - S₂ a s| + |I₁ a s - I₂ a s|) := by
          refine setIntegral_mono_on (hint1.sub hint2).abs hint_dom measurableSet_Ico fun a ha ↦ ?_
          have hub := prof.mem_actionSpace a ha k
          have hu_nn : 0 ≤ prof.act a k := le_trans (le_of_lt P.hum) hub.1
          have hu_le : prof.act a k ≤ 1 := le_trans hub.2 P.huM
          have h_id : I₁ a s * prof.act a k - I₂ a s * prof.act a k =
              (I₁ a s - I₂ a s) * prof.act a k := by ring
          rw [h_id, abs_mul, abs_of_nonneg hu_nn]
          nlinarith [abs_nonneg (S₁ a s - S₂ a s), abs_nonneg (I₁ a s - I₂ a s)]

private lemma sol_step_integral_eq (P : GameParams) (prof : AdmissibleProfile P)
    {S I : ℝ → ℝ → ℝ} (hsol : IsIndividualDynamicsSol P prof S I) (k : Fin P.N)
    {i : ℝ} (hi : i ∈ Ico (0 : ℝ) 1) {t : ℝ} (ht : t ∈ Icc (P.t k.castSucc) (P.t k.succ)) :
    S i t - S i (P.t k.castSucc) =
      ∫ s in P.t k.castSucc..t,
        (-P.r * prof.act i k * S i s * stepPublicDensity P prof I k s) ∧
    I i t - I i (P.t k.castSucc) =
      ∫ s in P.t k.castSucc..t,
        (P.r * prof.act i k * S i s * stepPublicDensity P prof I k s - P.αAgent i * I i s) := by
  let a := P.t k.castSucc
  let b := P.t k.succ
  have ha0 : 0 ≤ a := by rw [← P.ht0]; exact P.ht_strictMono.monotone (Fin.zero_le _)
  have hbT : b ≤ P.T := by rw [← P.htN]; exact P.ht_strictMono.monotone (Fin.le_last _)
  have hIf_cont := continuousOn_stepPublicDensity P prof hsol k
  obtain ⟨_, hcont, _, _, _, hderiv⟩ := (isIndividualDynamicsSol_iff P prof S I).mp hsol
  have hS_cont : ContinuousOn (S i) (Icc a t) :=
    (hcont i hi).1.mono (Icc_subset_Icc ha0 (le_trans ht.2 hbT))
  have hI_cont : ContinuousOn (I i) (Icc a t) :=
    (hcont i hi).2.mono (Icc_subset_Icc ha0 (le_trans ht.2 hbT))
  have hIf_cont_at : ContinuousOn (stepPublicDensity P prof I k) (Icc a t) :=
    hIf_cont.mono (Icc_subset_Icc le_rfl ht.2)
  have hfS_cont : ContinuousOn
      (fun s ↦ -P.r * prof.act i k * S i s * stepPublicDensity P prof I k s) (Icc a t) :=
    ((continuousOn_const.mul hS_cont).mul hIf_cont_at)
  have hfI_cont : ContinuousOn
      (fun s ↦ P.r * prof.act i k * S i s * stepPublicDensity P prof I k s -
        P.αAgent i * I i s) (Icc a t) :=
    ((continuousOn_const.mul hS_cont).mul hIf_cont_at).sub (continuousOn_const.mul hI_cont)
  refine ⟨?_, ?_⟩
  · refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hS_cont (fun s hs ↦ ?_)
      (hfS_cont.intervalIntegrable_of_Icc ht.1)).symm
    have hs_ab : s ∈ Ioo a b := Ioo_subset_Ioo le_rfl ht.2 hs
    have h1 := (hderiv k i hi s hs_ab).1
    rw [infectedPublicDensity_eqOn_Ioo P prof I k hs_ab] at h1
    convert h1 using 1
    ring
  · refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hI_cont (fun s hs ↦ ?_)
      (hfI_cont.intervalIntegrable_of_Icc ht.1)).symm
    have hs_ab : s ∈ Ioo a b := Ioo_subset_Ioo le_rfl ht.2 hs
    have h2 := (hderiv k i hi s hs_ab).2
    rw [infectedPublicDensity_eqOn_Ioo P prof I k hs_ab] at h2
    convert h2 using 1
    ring

private lemma unique_on_step (P : GameParams) (prof : AdmissibleProfile P)
    {S₁ I₁ S₂ I₂ : ℝ → ℝ → ℝ} (hsol1 : IsIndividualDynamicsSol P prof S₁ I₁)
    (hsol2 : IsIndividualDynamicsSol P prof S₂ I₂) (k : Fin P.N)
    (hstart : ∀ i ∈ Ico (0 : ℝ) 1,
      S₁ i (P.t k.castSucc) = S₂ i (P.t k.castSucc) ∧
      I₁ i (P.t k.castSucc) = I₂ i (P.t k.castSucc)) :
    ∀ i ∈ Ico (0 : ℝ) 1, ∀ t ∈ Icc (P.t k.castSucc) (P.t k.succ),
      S₁ i t = S₂ i t ∧ I₁ i t = I₂ i t := by
  have hsol1_copy := hsol1
  have hsol2_copy := hsol2
  have hbounds1 := invariant_unit_simplex_of_isIndividualDynamicsSol P prof hsol1
  have hbounds2 := invariant_unit_simplex_of_isIndividualDynamicsSol P prof hsol2
  obtain ⟨_, hcont1, hmeas1, _, _, _⟩ := (isIndividualDynamicsSol_iff P prof S₁ I₁).mp hsol1
  obtain ⟨_, hcont2, hmeas2, _, _, _⟩ := (isIndividualDynamicsSol_iff P prof S₂ I₂).mp hsol2
  let a := P.t k.castSucc
  let b := P.t k.succ
  have hab : a ≤ b := le_of_lt (P.ht_strictMono Fin.castSucc_lt_succ)
  have ha0 : 0 ≤ a := by rw [← P.ht0]; exact P.ht_strictMono.monotone (Fin.zero_le _)
  have hbT : b ≤ P.T := by rw [← P.htN]; exact P.ht_strictMono.monotone (Fin.le_last _)
  let d : ℝ → ℝ → ℝ := fun i t ↦ |S₁ i t - S₂ i t| + |I₁ i t - I₂ i t|
  let D : ℝ → ℝ := fun t ↦ ∫ i in Ico (0 : ℝ) 1, d i t
  let C₀ : ℝ := 2 * P.r * P.u_M + satBound P
  let C₁ : ℝ := 2 * P.r * P.u_M
  have hC₀_nonneg : 0 ≤ C₀ := by
    dsimp only [C₀]
    nlinarith [satBound_pos P, P.hr, P.hum, P.hu_lt]
  have hC₁_nonneg : 0 ≤ C₁ := by
    dsimp only [C₁]
    nlinarith [P.hr, P.hum, P.hu_lt]
  have hd_nonneg : ∀ i t, 0 ≤ d i t := fun i t ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hd_le_four : ∀ i ∈ Ico (0 : ℝ) 1, ∀ t ∈ Icc a b, d i t ≤ 4 := by
    intro i hi t ht
    have ht0T : t ∈ Icc (0 : ℝ) P.T := Icc_subset_Icc ha0 hbT ht
    have h1 := hbounds1 i hi t ht0T
    have h2 := hbounds2 i hi t ht0T
    dsimp only [d]
    have hS : |S₁ i t - S₂ i t| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith [h1.1, h1.2.2, h2.1, h2.2.2]
    have hI : |I₁ i t - I₂ i t| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith [h1.2.1, h1.2.2, h2.2.1, h2.2.2]
    linarith
  have hd_meas : ∀ t ∈ Icc a b, Measurable (fun i ↦ d i t) := by
    intro t ht
    have ht0T : t ∈ Icc (0 : ℝ) P.T := Icc_subset_Icc ha0 hbT ht
    exact (measurable_norm.comp ((hmeas1 t ht0T).1.sub (hmeas2 t ht0T).1)).add
      (measurable_norm.comp ((hmeas1 t ht0T).2.sub (hmeas2 t ht0T).2))
  have hd_cont : ∀ i ∈ Ico (0 : ℝ) 1, ContinuousOn (fun t ↦ d i t) (Icc a b) := by
    intro i hi
    have hsub : Icc a b ⊆ Icc (0 : ℝ) P.T := Icc_subset_Icc ha0 hbT
    exact ((hcont1 i hi).1.sub (hcont2 i hi).1).abs.mono hsub |>.add
      (((hcont1 i hi).2.sub (hcont2 i hi).2).abs.mono hsub)
  have hD_cont : ContinuousOn D (Icc a b) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_iff_continuousAt.mpr fun s₀ ↦ ?_
    refine tendsto_integral_filter_of_norm_le_const
      (Eventually.of_forall fun s : Icc a b ↦ (hd_meas s.1 s.2).aestronglyMeasurable)
      ⟨4, Eventually.of_forall fun s : Icc a b ↦ ?_⟩ ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ico] with i hi
      rw [Real.norm_eq_abs, abs_of_nonneg (hd_nonneg i s.1)]
      exact hd_le_four i hi s.1 s.2
    · filter_upwards [ae_restrict_mem measurableSet_Ico] with i hi
      have hci : Continuous (fun s : Icc a b ↦ d i s.1) :=
        continuousOn_iff_continuous_domRestrict.mp (hd_cont i hi)
      exact hci.continuousAt
  have h_point_step : ∀ i ∈ Ico (0 : ℝ) 1, ∀ t ∈ Icc a b,
      d i t ≤ ∫ s in a..t, (C₀ * d i s +
        C₁ * |stepPublicDensity P prof I₁ k s - stepPublicDensity P prof I₂ k s|) := by
    intro i hi t ht
    have h_eq := sol_step_integral_eq P prof hsol1_copy k hi ht
    have h_eq2 := sol_step_integral_eq P prof hsol2_copy k hi ht
    have hs_eq := (hstart i hi).1
    have hi_eq := (hstart i hi).2
    have hS_sub : S₁ i t - S₂ i t =
        ∫ s in a..t, (-P.r * prof.act i k * S₁ i s * stepPublicDensity P prof I₁ k s -
          (-P.r * prof.act i k * S₂ i s * stepPublicDensity P prof I₂ k s)) := by
      have h1 : S₁ i t - S₂ i t = (S₁ i t - S₁ i a) - (S₂ i t - S₂ i a) := by
        dsimp only [a]; linarith
      rw [h1, h_eq.1, h_eq2.1, ← intervalIntegral.integral_sub]
      · refine ((continuousOn_const.mul ((hcont1 i hi).1.mono
          (Icc_subset_Icc ha0 (le_trans ht.2 hbT)))).mul
          ((continuousOn_stepPublicDensity P prof hsol1_copy k).mono
          (Icc_subset_Icc le_rfl ht.2))).intervalIntegrable_of_Icc ht.1
      · refine ((continuousOn_const.mul ((hcont2 i hi).1.mono
          (Icc_subset_Icc ha0 (le_trans ht.2 hbT)))).mul
          ((continuousOn_stepPublicDensity P prof hsol2_copy k).mono
          (Icc_subset_Icc le_rfl ht.2))).intervalIntegrable_of_Icc ht.1
    have hI_sub : I₁ i t - I₂ i t =
        ∫ s in a..t, ((P.r * prof.act i k * S₁ i s * stepPublicDensity P prof I₁ k s -
          P.αAgent i * I₁ i s) -
          (P.r * prof.act i k * S₂ i s * stepPublicDensity P prof I₂ k s -
          P.αAgent i * I₂ i s)) := by
      have h1 : I₁ i t - I₂ i t = (I₁ i t - I₁ i a) - (I₂ i t - I₂ i a) := by
        dsimp only [a]; linarith
      rw [h1, h_eq.2, h_eq2.2, ← intervalIntegral.integral_sub]
      · refine (((continuousOn_const.mul ((hcont1 i hi).1.mono
          (Icc_subset_Icc ha0 (le_trans ht.2 hbT)))).mul
          ((continuousOn_stepPublicDensity P prof hsol1_copy k).mono
          (Icc_subset_Icc le_rfl ht.2))).sub
          (continuousOn_const.mul ((hcont1 i hi).2.mono
          (Icc_subset_Icc ha0 (le_trans ht.2 hbT))))).intervalIntegrable_of_Icc ht.1
      · refine (((continuousOn_const.mul ((hcont2 i hi).1.mono
          (Icc_subset_Icc ha0 (le_trans ht.2 hbT)))).mul
          ((continuousOn_stepPublicDensity P prof hsol2_copy k).mono
          (Icc_subset_Icc le_rfl ht.2))).sub
          (continuousOn_const.mul ((hcont2 i hi).2.mono
          (Icc_subset_Icc ha0 (le_trans ht.2 hbT))))).intervalIntegrable_of_Icc ht.1
    have hIf_cont_diff : ContinuousOn
        (fun s ↦ |stepPublicDensity P prof I₁ k s - stepPublicDensity P prof I₂ k s|) (Icc a t) :=
      (((continuousOn_stepPublicDensity P prof hsol1_copy k).sub
        (continuousOn_stepPublicDensity P prof hsol2_copy k)).abs).mono
        (Icc_subset_Icc le_rfl ht.2)
    have hrhs_cont : ContinuousOn
        (fun s ↦ C₀ * d i s +
          C₁ * |stepPublicDensity P prof I₁ k s - stepPublicDensity P prof I₂ k s|) (Icc a t) :=
      (continuousOn_const.mul ((hd_cont i hi).mono (Icc_subset_Icc le_rfl ht.2))).add
        (continuousOn_const.mul hIf_cont_diff)
    have h_absS : |S₁ i t - S₂ i t| ≤
        ∫ s in a..t, |-P.r * prof.act i k * S₁ i s * stepPublicDensity P prof I₁ k s -
          (-P.r * prof.act i k * S₂ i s * stepPublicDensity P prof I₂ k s)| := by
      rw [hS_sub]
      exact intervalIntegral.abs_integral_le_integral_abs ht.1
    have h_absI : |I₁ i t - I₂ i t| ≤
        ∫ s in a..t, |(P.r * prof.act i k * S₁ i s * stepPublicDensity P prof I₁ k s -
          P.αAgent i * I₁ i s) -
          (P.r * prof.act i k * S₂ i s * stepPublicDensity P prof I₂ k s -
          P.αAgent i * I₂ i s)| := by
      rw [hI_sub]
      exact intervalIntegral.abs_integral_le_integral_abs ht.1
    have h_sum_int :
        (∫ s in a..t, |-P.r * prof.act i k * S₁ i s * stepPublicDensity P prof I₁ k s -
          (-P.r * prof.act i k * S₂ i s * stepPublicDensity P prof I₂ k s)|) +
        (∫ s in a..t, |(P.r * prof.act i k * S₁ i s * stepPublicDensity P prof I₁ k s -
          P.αAgent i * I₁ i s) -
          (P.r * prof.act i k * S₂ i s * stepPublicDensity P prof I₂ k s -
          P.αAgent i * I₂ i s)|) =
        ∫ s in a..t, (|-P.r * prof.act i k * S₁ i s * stepPublicDensity P prof I₁ k s -
          (-P.r * prof.act i k * S₂ i s * stepPublicDensity P prof I₂ k s)| +
          |(P.r * prof.act i k * S₁ i s * stepPublicDensity P prof I₁ k s -
          P.αAgent i * I₁ i s) -
          (P.r * prof.act i k * S₂ i s * stepPublicDensity P prof I₂ k s -
          P.αAgent i * I₂ i s)|) := by
      rw [← intervalIntegral.integral_add]
      · refine (((continuousOn_const.mul ((hcont1 i hi).1.mono
          (Icc_subset_Icc ha0 (le_trans ht.2 hbT)))).mul
          ((continuousOn_stepPublicDensity P prof hsol1_copy k).mono
          (Icc_subset_Icc le_rfl ht.2))).sub
          ((continuousOn_const.mul ((hcont2 i hi).1.mono
          (Icc_subset_Icc ha0 (le_trans ht.2 hbT)))).mul
          ((continuousOn_stepPublicDensity P prof hsol2_copy k).mono
          (Icc_subset_Icc le_rfl ht.2)))).abs.intervalIntegrable_of_Icc ht.1
      · refine ((((continuousOn_const.mul ((hcont1 i hi).1.mono
          (Icc_subset_Icc ha0 (le_trans ht.2 hbT)))).mul
          ((continuousOn_stepPublicDensity P prof hsol1_copy k).mono
          (Icc_subset_Icc le_rfl ht.2))).sub
          (continuousOn_const.mul ((hcont1 i hi).2.mono
          (Icc_subset_Icc ha0 (le_trans ht.2 hbT))))).sub
          (((continuousOn_const.mul ((hcont2 i hi).1.mono
          (Icc_subset_Icc ha0 (le_trans ht.2 hbT)))).mul
          ((continuousOn_stepPublicDensity P prof hsol2_copy k).mono
          (Icc_subset_Icc le_rfl ht.2))).sub
          (continuousOn_const.mul ((hcont2 i hi).2.mono
          (Icc_subset_Icc ha0 (le_trans ht.2 hbT)))))).abs.intervalIntegrable_of_Icc ht.1
    calc
      d i t = |S₁ i t - S₂ i t| + |I₁ i t - I₂ i t| := rfl
      _ ≤ (∫ s in a..t, |-P.r * prof.act i k * S₁ i s * stepPublicDensity P prof I₁ k s -
            (-P.r * prof.act i k * S₂ i s * stepPublicDensity P prof I₂ k s)|) +
          (∫ s in a..t, |(P.r * prof.act i k * S₁ i s * stepPublicDensity P prof I₁ k s -
            P.αAgent i * I₁ i s) -
            (P.r * prof.act i k * S₂ i s * stepPublicDensity P prof I₂ k s -
            P.αAgent i * I₂ i s)|) := add_le_add h_absS h_absI
      _ = ∫ s in a..t, (|-P.r * prof.act i k * S₁ i s * stepPublicDensity P prof I₁ k s -
            (-P.r * prof.act i k * S₂ i s * stepPublicDensity P prof I₂ k s)| +
            |(P.r * prof.act i k * S₁ i s * stepPublicDensity P prof I₁ k s -
            P.αAgent i * I₁ i s) -
            (P.r * prof.act i k * S₂ i s * stepPublicDensity P prof I₂ k s -
            P.αAgent i * I₂ i s)|) := h_sum_int
      _ ≤ ∫ s in a..t, (C₀ * d i s +
            C₁ * |stepPublicDensity P prof I₁ k s - stepPublicDensity P prof I₂ k s|) := by
          refine intervalIntegral.integral_mono_on ht.1 ?_
            (hrhs_cont.intervalIntegrable_of_Icc ht.1) ?_
          · refine (((((continuousOn_const.mul ((hcont1 i hi).1.mono
              (Icc_subset_Icc ha0 (le_trans ht.2 hbT)))).mul
              ((continuousOn_stepPublicDensity P prof hsol1_copy k).mono
              (Icc_subset_Icc le_rfl ht.2))).sub
              ((continuousOn_const.mul ((hcont2 i hi).1.mono
              (Icc_subset_Icc ha0 (le_trans ht.2 hbT)))).mul
              ((continuousOn_stepPublicDensity P prof hsol2_copy k).mono
              (Icc_subset_Icc le_rfl ht.2)))).abs).add
              (((((continuousOn_const.mul ((hcont1 i hi).1.mono
              (Icc_subset_Icc ha0 (le_trans ht.2 hbT)))).mul
              ((continuousOn_stepPublicDensity P prof hsol1_copy k).mono
              (Icc_subset_Icc le_rfl ht.2))).sub
              (continuousOn_const.mul ((hcont1 i hi).2.mono
              (Icc_subset_Icc ha0 (le_trans ht.2 hbT))))).sub
              (((continuousOn_const.mul ((hcont2 i hi).1.mono
              (Icc_subset_Icc ha0 (le_trans ht.2 hbT)))).mul
              ((continuousOn_stepPublicDensity P prof hsol2_copy k).mono
              (Icc_subset_Icc le_rfl ht.2))).sub
              (continuousOn_const.mul ((hcont2 i hi).2.mono
              (Icc_subset_Icc ha0 (le_trans ht.2 hbT)))))).abs)).intervalIntegrable_of_Icc ht.1
          · intro s hs
            have hs_ab : s ∈ Icc a b := Icc_subset_Icc le_rfl ht.2 hs
            have hs0T : s ∈ Icc (0 : ℝ) P.T := Icc_subset_Icc ha0 hbT hs_ab
            have hub := prof.mem_actionSpace i hi k
            have hu_nn : 0 ≤ prof.act i k := le_trans (le_of_lt P.hum) hub.1
            have hS1_b := hbounds1 i hi s hs0T
            have hIf2_b := stepPublicDensity_bound P prof hsol2_copy k hs_ab
            have hα_nn : 0 ≤ P.αAgent i := le_of_lt (P.hα_pos _)
            have hα_le : P.αAgent i ≤ satBound P := α_le_satBound P (P.typeOf i)
            have h_prod_diff :
                |P.r * prof.act i k * S₁ i s * stepPublicDensity P prof I₁ k s -
                  P.r * prof.act i k * S₂ i s * stepPublicDensity P prof I₂ k s| ≤
                P.r * P.u_M * (|S₁ i s - S₂ i s| +
                  |stepPublicDensity P prof I₁ k s - stepPublicDensity P prof I₂ k s|) := by
              have h_alg :
                  P.r * prof.act i k * S₁ i s * stepPublicDensity P prof I₁ k s -
                    P.r * prof.act i k * S₂ i s * stepPublicDensity P prof I₂ k s =
                  P.r * prof.act i k *
                    (S₁ i s * (stepPublicDensity P prof I₁ k s - stepPublicDensity P prof I₂ k s) +
                      (S₁ i s - S₂ i s) * stepPublicDensity P prof I₂ k s) := by ring
              rw [h_alg, abs_mul, abs_of_nonneg (mul_nonneg (le_of_lt P.hr) hu_nn)]
              have h_tri :
                  |S₁ i s * (stepPublicDensity P prof I₁ k s - stepPublicDensity P prof I₂ k s) +
                    (S₁ i s - S₂ i s) * stepPublicDensity P prof I₂ k s| ≤
                  |S₁ i s - S₂ i s| +
                    |stepPublicDensity P prof I₁ k s - stepPublicDensity P prof I₂ k s| := by
                calc
                  |S₁ i s * (stepPublicDensity P prof I₁ k s - stepPublicDensity P prof I₂ k s) +
                      (S₁ i s - S₂ i s) * stepPublicDensity P prof I₂ k s|
                    ≤ |S₁ i s *
                          (stepPublicDensity P prof I₁ k s - stepPublicDensity P prof I₂ k s)| +
                        |(S₁ i s - S₂ i s) * stepPublicDensity P prof I₂ k s| := abs_add_le _ _
                  _ = |S₁ i s| *
                          |stepPublicDensity P prof I₁ k s - stepPublicDensity P prof I₂ k s| +
                        |S₁ i s - S₂ i s| * |stepPublicDensity P prof I₂ k s| := by
                        rw [abs_mul, abs_mul]
                  _ ≤ 1 * |stepPublicDensity P prof I₁ k s - stepPublicDensity P prof I₂ k s| +
                        |S₁ i s - S₂ i s| * 1 := by
                        rw [abs_of_nonneg hS1_b.1, abs_of_nonneg hIf2_b.1]
                        nlinarith [hS1_b.2.2, hIf2_b.2,
                          abs_nonneg
                            (stepPublicDensity P prof I₁ k s - stepPublicDensity P prof I₂ k s),
                          abs_nonneg (S₁ i s - S₂ i s)]
                  _ = |S₁ i s - S₂ i s| +
                        |stepPublicDensity P prof I₁ k s - stepPublicDensity P prof I₂ k s| := by
                        ring
              exact mul_le_mul (mul_le_mul_of_nonneg_left hub.2 (le_of_lt P.hr)) h_tri
                (abs_nonneg _) (mul_nonneg (le_of_lt P.hr) (le_of_lt (lt_trans P.hum P.hu_lt)))
            have h_term1 :
                |-P.r * prof.act i k * S₁ i s * stepPublicDensity P prof I₁ k s -
                  (-P.r * prof.act i k * S₂ i s * stepPublicDensity P prof I₂ k s)| ≤
                P.r * P.u_M * (|S₁ i s - S₂ i s| +
                  |stepPublicDensity P prof I₁ k s - stepPublicDensity P prof I₂ k s|) := by
              have h_neg :
                  -P.r * prof.act i k * S₁ i s * stepPublicDensity P prof I₁ k s -
                    (-P.r * prof.act i k * S₂ i s * stepPublicDensity P prof I₂ k s) =
                  -(P.r * prof.act i k * S₁ i s * stepPublicDensity P prof I₁ k s -
                    P.r * prof.act i k * S₂ i s * stepPublicDensity P prof I₂ k s) := by ring
              rw [h_neg, abs_neg]
              exact h_prod_diff
            have h_term2 :
                |(P.r * prof.act i k * S₁ i s * stepPublicDensity P prof I₁ k s -
                  P.αAgent i * I₁ i s) -
                  (P.r * prof.act i k * S₂ i s * stepPublicDensity P prof I₂ k s -
                  P.αAgent i * I₂ i s)| ≤
                P.r * P.u_M * (|S₁ i s - S₂ i s| +
                  |stepPublicDensity P prof I₁ k s - stepPublicDensity P prof I₂ k s|) +
                  satBound P * |I₁ i s - I₂ i s| := by
              have h_split :
                  (P.r * prof.act i k * S₁ i s * stepPublicDensity P prof I₁ k s -
                    P.αAgent i * I₁ i s) -
                    (P.r * prof.act i k * S₂ i s * stepPublicDensity P prof I₂ k s -
                    P.αAgent i * I₂ i s) =
                  (P.r * prof.act i k * S₁ i s * stepPublicDensity P prof I₁ k s -
                    P.r * prof.act i k * S₂ i s * stepPublicDensity P prof I₂ k s) -
                    P.αAgent i * (I₁ i s - I₂ i s) := by ring
              rw [h_split]
              calc
                |(P.r * prof.act i k * S₁ i s * stepPublicDensity P prof I₁ k s -
                    P.r * prof.act i k * S₂ i s * stepPublicDensity P prof I₂ k s) -
                    P.αAgent i * (I₁ i s - I₂ i s)|
                  ≤ |P.r * prof.act i k * S₁ i s * stepPublicDensity P prof I₁ k s -
                      P.r * prof.act i k * S₂ i s * stepPublicDensity P prof I₂ k s| +
                      |P.αAgent i * (I₁ i s - I₂ i s)| := abs_sub _ _
                _ = |P.r * prof.act i k * S₁ i s * stepPublicDensity P prof I₁ k s -
                      P.r * prof.act i k * S₂ i s * stepPublicDensity P prof I₂ k s| +
                      P.αAgent i * |I₁ i s - I₂ i s| := by
                      rw [abs_mul, abs_of_nonneg hα_nn]
                _ ≤ P.r * P.u_M * (|S₁ i s - S₂ i s| +
                      |stepPublicDensity P prof I₁ k s - stepPublicDensity P prof I₂ k s|) +
                      satBound P * |I₁ i s - I₂ i s| :=
                      add_le_add h_prod_diff
                        (mul_le_mul_of_nonneg_right hα_le (abs_nonneg _))
            dsimp only [C₀, C₁, d]
            nlinarith [abs_nonneg (S₁ i s - S₂ i s), abs_nonneg (I₁ i s - I₂ i s),
              abs_nonneg (stepPublicDensity P prof I₁ k s - stepPublicDensity P prof I₂ k s),
              P.hr, P.hum]
  have hD_gronwall : ∀ t ∈ Icc a b, D t ≤ (C₀ + C₁) * ∫ s in a..t, D s := by
    intro t ht
    have h_int_d : IntegrableOn (fun i ↦ d i t) (Ico (0 : ℝ) 1) volume := by
      refine Integrable.of_bound (hd_meas t ht).aestronglyMeasurable 4 ?_
      filter_upwards [ae_restrict_mem measurableSet_Ico] with i hi
      rw [Real.norm_eq_abs, abs_of_nonneg (hd_nonneg i t)]
      exact hd_le_four i hi t ht
    let G : ℝ → ℝ → ℝ := fun i s ↦
      (Ico (0 : ℝ) 1).indicator
        (fun j ↦ C₀ * d j s +
          C₁ * |stepPublicDensity P prof I₁ k s - stepPublicDensity P prof I₂ k s|) i
    have hG_meas_i : ∀ s ∈ Icc a t, Measurable (fun i ↦ G i s) := by
      intro s hs
      exact ((measurable_const.mul (hd_meas s (Icc_subset_Icc le_rfl ht.2 hs))).add
        measurable_const).indicator measurableSet_Ico
    have hG_cont_s : ∀ i : ℝ, ContinuousOn (fun s ↦ G i s) (Icc a t) := by
      intro i
      by_cases hi : i ∈ Ico (0 : ℝ) 1
      · have h_eq : EqOn (fun s ↦ G i s)
            (fun s ↦ C₀ * d i s +
              C₁ * |stepPublicDensity P prof I₁ k s - stepPublicDensity P prof I₂ k s|)
            (Icc a t) := fun s _ ↦ indicator_of_mem hi _
        have hIf_cont_diff : ContinuousOn
            (fun s ↦ |stepPublicDensity P prof I₁ k s - stepPublicDensity P prof I₂ k s|)
            (Icc a t) :=
          (((continuousOn_stepPublicDensity P prof hsol1_copy k).sub
            (continuousOn_stepPublicDensity P prof hsol2_copy k)).abs).mono
            (Icc_subset_Icc le_rfl ht.2)
        exact ((continuousOn_const.mul ((hd_cont i hi).mono (Icc_subset_Icc le_rfl ht.2))).add
          (continuousOn_const.mul hIf_cont_diff)).congr h_eq
      · have h_eq : EqOn (fun s ↦ G i s) (fun _ ↦ 0) (Icc a t) :=
          fun s _ ↦ indicator_of_notMem hi _
        exact continuousOn_const.congr h_eq
    have hG_sub_meas : Measurable (fun q : ℝ × Icc a t ↦ G q.1 q.2.1) :=
      measurable_caratheodory_Icc ht.1 hG_meas_i hG_cont_s
    let clamp : ℝ → Icc a t := fun s ↦
      ⟨max a (min t s), le_max_left _ _, max_le ht.1 (min_le_left _ _)⟩
    have hclamp_meas : Measurable clamp :=
      (measurable_const.max (measurable_const.min measurable_id)).subtype_mk
    let Gext : ℝ × ℝ → ℝ := fun p ↦ G p.1 (clamp p.2).1
    have hGext_meas : Measurable Gext :=
      hG_sub_meas.comp (measurable_fst.prodMk (hclamp_meas.comp measurable_snd))
    have hGext_eq : ∀ p : ℝ × ℝ, p.2 ∈ Icc a t → Gext p = G p.1 p.2 := by
      intro p hs
      have hcl : (clamp p.2).1 = p.2 := by
        dsimp only [clamp]
        rw [min_eq_right hs.2, max_eq_right hs.1]
      dsimp only [Gext]
      rw [hcl]
    have hG_prod_int : Integrable Gext
        ((volume.restrict (Ico (0 : ℝ) 1)).prod (volume.restrict (Icc a t))) := by
      have : IsFiniteMeasure (volume.restrict (Ico (0 : ℝ) 1)) :=
        ⟨by simp [Real.volume_Ico]⟩
      have : IsFiniteMeasure (volume.restrict (Icc a t)) :=
        ⟨by simp [Real.volume_Icc]⟩
      refine Integrable.of_bound hGext_meas.aestronglyMeasurable (C₀ * 4 + C₁ * 2) ?_
      rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ico.prod measurableSet_Icc)] with p hp
      have hi : p.1 ∈ Ico (0 : ℝ) 1 := hp.1
      have hs : p.2 ∈ Icc a t := hp.2
      have hs_ab : p.2 ∈ Icc a b := Icc_subset_Icc le_rfl ht.2 hs
      have hIf1_b := stepPublicDensity_bound P prof hsol1_copy k hs_ab
      have hIf2_b := stepPublicDensity_bound P prof hsol2_copy k hs_ab
      have hIf_diff :
          |stepPublicDensity P prof I₁ k p.2 - stepPublicDensity P prof I₂ k p.2| ≤ 2 := by
        rw [abs_le]; constructor <;> linarith [hIf1_b.1, hIf1_b.2, hIf2_b.1, hIf2_b.2]
      rw [hGext_eq p hs]
      dsimp only [G]
      rw [indicator_of_mem hi]
      have hG_nn : 0 ≤ C₀ * d p.1 p.2 +
          C₁ * |stepPublicDensity P prof I₁ k p.2 - stepPublicDensity P prof I₂ k p.2| :=
        add_nonneg (mul_nonneg hC₀_nonneg (hd_nonneg p.1 p.2))
          (mul_nonneg hC₁_nonneg (abs_nonneg _))
      rw [Real.norm_eq_abs, abs_of_nonneg hG_nn]
      nlinarith [hd_le_four p.1 hi p.2 hs_ab]
    have h_int_G_eq : ∀ i : ℝ,
        (∫ s in a..t, G i s) = ∫ s in Icc a t, Gext (i, s) := by
      intro i
      rw [intervalIntegral.integral_of_le ht.1, ← integral_Icc_eq_integral_Ioc]
      exact setIntegral_congr_fun measurableSet_Icc fun s hs ↦ (hGext_eq (i, s) hs).symm
    have h_swap :
        (∫ i in Ico (0 : ℝ) 1, ∫ s in a..t, G i s) =
        ∫ s in a..t, ∫ i in Ico (0 : ℝ) 1, G i s := by
      calc
        (∫ i in Ico (0 : ℝ) 1, ∫ s in a..t, G i s)
          = ∫ i in Ico (0 : ℝ) 1, ∫ s in Icc a t, Gext (i, s) :=
              setIntegral_congr_fun measurableSet_Ico fun i _ ↦ h_int_G_eq i
        _ = ∫ s in Icc a t, ∫ i in Ico (0 : ℝ) 1, Gext (i, s) :=
              MeasureTheory.integral_integral_swap hG_prod_int
        _ = ∫ s in Icc a t, ∫ i in Ico (0 : ℝ) 1, G i s :=
              setIntegral_congr_fun measurableSet_Icc fun s hs ↦
                setIntegral_congr_fun measurableSet_Ico fun i _ ↦ hGext_eq (i, s) hs
        _ = ∫ s in a..t, ∫ i in Ico (0 : ℝ) 1, G i s := by
              rw [intervalIntegral.integral_of_le ht.1, ← integral_Icc_eq_integral_Ioc]
    have h_inner : ∀ s ∈ Icc a t,
        (∫ i in Ico (0 : ℝ) 1, G i s) ≤ (C₀ + C₁) * D s := by
      intro s hs
      have hs_ab : s ∈ Icc a b := Icc_subset_Icc le_rfl ht.2 hs
      have h_int_ds : IntegrableOn (fun i ↦ d i s) (Ico (0 : ℝ) 1) volume := by
        refine Integrable.of_bound (hd_meas s hs_ab).aestronglyMeasurable 4 ?_
        filter_upwards [ae_restrict_mem measurableSet_Ico] with i hi
        rw [Real.norm_eq_abs, abs_of_nonneg (hd_nonneg i s)]
        exact hd_le_four i hi s hs_ab
      have h_int_const : IntegrableOn
          (fun _ : ℝ ↦ C₁ * |stepPublicDensity P prof I₁ k s - stepPublicDensity P prof I₂ k s|)
          (Ico (0 : ℝ) 1) volume :=
        integrableOn_const (by simp [Real.volume_Ico])
      have h_eq_G : EqOn (fun i ↦ G i s)
          (fun i ↦ C₀ * d i s +
            C₁ * |stepPublicDensity P prof I₁ k s - stepPublicDensity P prof I₂ k s|)
          (Ico (0 : ℝ) 1) := fun i hi ↦ indicator_of_mem hi _
      rw [setIntegral_congr_fun measurableSet_Ico h_eq_G,
        integral_add (h_int_ds.const_mul C₀) h_int_const, integral_const_mul,
        setIntegral_const, Measure.real, Real.volume_Ico]
      simp only [sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one, one_smul]
      have hIf_le : |stepPublicDensity P prof I₁ k s - stepPublicDensity P prof I₂ k s| ≤ D s :=
        stepPublicDensity_sub_le P prof hsol1_copy hsol2_copy k hs_ab
      dsimp only [D]
      nlinarith
    have h_lhs_int : IntegrableOn (fun i ↦ ∫ s in a..t, G i s) (Ico (0 : ℝ) 1) volume := by
      have h_eq : EqOn (fun i ↦ ∫ s in a..t, G i s) (fun i ↦ ∫ s in Icc a t, Gext (i, s))
          (Ico (0 : ℝ) 1) := fun i _ ↦ h_int_G_eq i
      rw [integrableOn_congr_fun h_eq measurableSet_Ico]
      exact hG_prod_int.integral_prod_left
    calc
      D t = ∫ i in Ico (0 : ℝ) 1, d i t := rfl
      _ ≤ ∫ i in Ico (0 : ℝ) 1, ∫ s in a..t, G i s := by
          refine setIntegral_mono_on h_int_d h_lhs_int measurableSet_Ico fun i hi ↦ ?_
          have h_eq_int : (∫ s in a..t, G i s) =
              ∫ s in a..t, (C₀ * d i s +
                C₁ * |stepPublicDensity P prof I₁ k s - stepPublicDensity P prof I₂ k s|) :=
            intervalIntegral.integral_congr fun s _ ↦ indicator_of_mem hi _
          rw [h_eq_int]
          exact h_point_step i hi t ht
      _ = ∫ s in a..t, ∫ i in Ico (0 : ℝ) 1, G i s := h_swap
      _ ≤ ∫ s in a..t, (C₀ + C₁) * D s := by
          refine intervalIntegral.integral_mono_on ht.1 ?_
            (((hD_cont.mono (Icc_subset_Icc le_rfl ht.2)).const_mul
              (C₀ + C₁)).intervalIntegrable_of_Icc ht.1)
            (fun s hs ↦ h_inner s hs)
          · have h_outer_eq : EqOn (fun s ↦ ∫ i in Ico (0 : ℝ) 1, G i s)
                (fun s ↦ ∫ i in Ico (0 : ℝ) 1, Gext (i, s)) (Icc a t) :=
              fun s hs ↦ setIntegral_congr_fun measurableSet_Ico fun i _ ↦ (hGext_eq (i, s) hs).symm
            rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1,
              ← integrableOn_Icc_iff_integrableOn_Ioc,
              integrableOn_congr_fun h_outer_eq measurableSet_Icc]
            exact hG_prod_int.integral_prod_right
      _ = (C₀ + C₁) * ∫ s in a..t, D s := intervalIntegral.integral_const_mul _ _
  have hD_zero : ∀ t ∈ Icc a b, D t = 0 :=
    gronwall_integral_eq_zero hab (add_nonneg hC₀_nonneg hC₁_nonneg) hD_cont
      (fun t ht ↦ setIntegral_nonneg measurableSet_Ico fun i _ ↦ hd_nonneg i t) hD_gronwall
  have hIf_eq : ∀ s ∈ Icc a b,
      stepPublicDensity P prof I₁ k s = stepPublicDensity P prof I₂ k s := by
    intro s hs
    have hle : |stepPublicDensity P prof I₁ k s - stepPublicDensity P prof I₂ k s| ≤ D s :=
      stepPublicDensity_sub_le P prof hsol1_copy hsol2_copy k hs
    rw [hD_zero s hs] at hle
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)
  intro i hi
  have hd_ind_gronwall : ∀ t ∈ Icc a b, d i t ≤ C₀ * ∫ s in a..t, d i s := by
    intro t ht
    calc
      d i t ≤ ∫ s in a..t, (C₀ * d i s +
            C₁ * |stepPublicDensity P prof I₁ k s - stepPublicDensity P prof I₂ k s|) :=
          h_point_step i hi t ht
      _ = ∫ s in a..t, C₀ * d i s := by
          refine intervalIntegral.integral_congr fun s hs ↦ ?_
          have hs_ab : s ∈ Icc a b := Icc_subset_Icc le_rfl ht.2 (uIcc_of_le ht.1 ▸ hs)
          rw [hIf_eq s hs_ab, sub_self, abs_zero, mul_zero, add_zero]
      _ = C₀ * ∫ s in a..t, d i s := intervalIntegral.integral_const_mul _ _
  have hd_ind_zero : ∀ t ∈ Icc a b, d i t = 0 :=
    gronwall_integral_eq_zero hab hC₀_nonneg (hd_cont i hi)
      (fun t _ ↦ hd_nonneg i t) hd_ind_gronwall
  intro t ht
  have h0 := hd_ind_zero t ht
  dsimp only [d] at h0
  have hS0 : |S₁ i t - S₂ i t| = 0 := by
    linarith [abs_nonneg (S₁ i t - S₂ i t), abs_nonneg (I₁ i t - I₂ i t)]
  have hI0 : |I₁ i t - I₂ i t| = 0 := by
    linarith [abs_nonneg (S₁ i t - S₂ i t), abs_nonneg (I₁ i t - I₂ i t)]
  exact ⟨sub_eq_zero.mp (abs_eq_zero.mp hS0), sub_eq_zero.mp (abs_eq_zero.mp hI0)⟩

/-- Uniqueness of solutions to the individual infection dynamics `\eqref{individual_dynamics}`
on $[0, T]$ under standing Assumptions 1–3 (Section 2, line 218; Appendix A.1). -/
theorem unique_isIndividualDynamicsSol (P : GameParams) (prof : AdmissibleProfile P)
    {S₁ I₁ S₂ I₂ : ℝ → ℝ → ℝ} (hsol1 : IsIndividualDynamicsSol P prof S₁ I₁)
    (hsol2 : IsIndividualDynamicsSol P prof S₂ I₂) :
    ∀ i ∈ Ico (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) P.T,
      S₁ i t = S₂ i t ∧ I₁ i t = I₂ i t := by
  have hinit1 := ((isIndividualDynamicsSol_iff P prof S₁ I₁).mp hsol1).1
  have hinit2 := ((isIndividualDynamicsSol_iff P prof S₂ I₂).mp hsol2).1
  have h_grid : ∀ (n : ℕ) (hn : n ≤ P.N) (i : ℝ), i ∈ Ico (0 : ℝ) 1 →
      ∀ t ∈ Icc (0 : ℝ) (P.t ⟨n, Nat.lt_succ_of_le hn⟩),
        S₁ i t = S₂ i t ∧ I₁ i t = I₂ i t := by
    intro n
    induction n with
    | zero =>
      intro hn i hi t ht
      have ht0_eq : P.t ⟨0, Nat.lt_succ_of_le hn⟩ = 0 := P.ht0
      rw [ht0_eq] at ht
      have ht_zero : t = 0 := le_antisymm ht.2 ht.1
      subst ht_zero
      rw [(hinit1 i hi).1, (hinit2 i hi).1, (hinit1 i hi).2, (hinit2 i hi).2]
      exact ⟨rfl, rfl⟩
    | succ n ih =>
      intro hn i hi t ht
      have hn' : n ≤ P.N := Nat.le_of_succ_le hn
      let k : Fin P.N := ⟨n, hn⟩
      by_cases hle : t ≤ P.t k.castSucc
      · exact ih hn' i hi t ⟨ht.1, hle⟩
      · push Not at hle
        have hstep := unique_on_step P prof hsol1 hsol2 k (fun a ha ↦
          ih hn' a ha (P.t k.castSucc)
            ⟨by rw [← P.ht0]; exact P.ht_strictMono.monotone (Fin.zero_le _), le_rfl⟩)
        exact hstep i hi t ⟨le_of_lt hle, ht.2⟩
  intro i hi t ht
  have htN_eq : P.t ⟨P.N, Nat.lt_succ_self P.N⟩ = P.T := P.htN
  rw [← htN_eq] at ht
  exact h_grid P.N le_rfl i hi t ht

/-- Strict positivity $I^f_k > 0$ on every decision interval $k$ whenever at least one
player type starts with positive infected fraction $I^j(0) > 0$ (Section 3, line 248). -/
lemma IfStep_pos (P : GameParams) (prof : AdmissibleProfile P)
    {S I : ℝ → ℝ → ℝ} (hsol : IsIndividualDynamicsSol P prof S I)
    (hI0 : ∃ j : Fin P.M, 0 < P.I0 j) (k : Fin P.N) :
    0 < IfStep P prof I k := by
  have hIf_step_cont := continuousOn_stepPublicDensity P prof hsol k
  have hbounds := invariant_unit_simplex_of_isIndividualDynamicsSol P prof hsol
  obtain ⟨hinit, hcont, _, _, _, hderiv⟩ := (isIndividualDynamicsSol_iff P prof S I).mp hsol
  obtain ⟨j, hj0⟩ := hI0
  have hIf_nonneg : ∀ (m : Fin P.N) {τ : ℝ},
      τ ∈ Ioo (P.t m.castSucc) (P.t m.succ) → 0 ≤ infectedPublicDensity P prof I τ := by
    intro m τ hτ
    rw [infectedPublicDensity_eqOn_Ioo P prof I m hτ, stepPublicDensity_def]
    have ha0 : 0 ≤ P.t m.castSucc := by
      rw [← P.ht0]; exact P.ht_strictMono.monotone (Fin.zero_le _)
    have hbT : P.t m.succ ≤ P.T := by
      rw [← P.htN]; exact P.ht_strictMono.monotone (Fin.le_last _)
    have hτ0T : τ ∈ Icc (0 : ℝ) P.T := Icc_subset_Icc ha0 hbT (Ioo_subset_Icc_self hτ)
    refine setIntegral_nonneg measurableSet_Ico fun a ha ↦ ?_
    exact mul_nonneg (hbounds a ha τ hτ0T).2.1
      (le_trans (le_of_lt P.hum) (prof.mem_actionSpace a ha m).1)
  have hI_lower : ∀ i ∈ Ico (P.ibar j.castSucc) (P.ibar j.succ),
      ∀ τ ∈ Icc (0 : ℝ) P.T, P.I0 j * Real.exp (-P.α j * P.T) ≤ I i τ := by
    intro i hi
    have hi01 : i ∈ Ico (0 : ℝ) 1 := P.Ico_ibar_subset_Ico_zero_one j hi
    have htype : P.typeOf i = j := P.typeOf_eq_of_mem_Ico j hi
    have hα_eq : P.αAgent i = P.α j := by
      change P.α (P.typeOf i) = P.α j; rw [htype]
    have hI0_eq : I i 0 = P.I0 j := by
      rw [(hinit i hi01).2]; change P.I0 (P.typeOf i) = P.I0 j; rw [htype]
    let E : ℝ → ℝ := fun τ ↦ Real.exp (P.α j * τ) * I i τ
    have hE_step : ∀ m : Fin P.N, MonotoneOn E (Icc (P.t m.castSucc) (P.t m.succ)) := by
      intro m
      let a := P.t m.castSucc
      let b := P.t m.succ
      have ha0 : 0 ≤ a := by rw [← P.ht0]; exact P.ht_strictMono.monotone (Fin.zero_le _)
      have hbT : b ≤ P.T := by rw [← P.htN]; exact P.ht_strictMono.monotone (Fin.le_last _)
      have hE_cont : ContinuousOn E (Icc a b) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
          ((hcont i hi01).2.mono (Icc_subset_Icc ha0 hbT))
      have hE_deriv : ∀ τ ∈ Ioo a b, HasDerivAt E
          (Real.exp (P.α j * τ) *
            (P.r * prof.act i m * infectedPublicDensity P prof I τ * S i τ)) τ := by
        intro τ hτ
        have hExp_d : HasDerivAt (fun s ↦ Real.exp (P.α j * s))
            (Real.exp (P.α j * τ) * P.α j) τ := by
          simpa using ((hasDerivAt_id τ).const_mul (P.α j)).exp
        convert hExp_d.mul (hderiv m i hi01 τ hτ).2 using 1
        rw [hα_eq]; ring
      refine monotoneOn_of_deriv_nonneg (convex_Icc a b) hE_cont
        (fun τ hτ ↦ (hE_deriv τ
          (interior_Icc (a := a) (b := b) ▸ hτ)).differentiableAt.differentiableWithinAt)
        (fun τ hτ ↦ ?_)
      have hτ' : τ ∈ Ioo a b := interior_Icc (a := a) (b := b) ▸ hτ
      rw [(hE_deriv τ hτ').deriv]
      have hτ0T : τ ∈ Icc (0 : ℝ) P.T := Icc_subset_Icc ha0 hbT (Ioo_subset_Icc_self hτ')
      exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (mul_nonneg (mul_nonneg P.hr.le
        (le_trans P.hum.le (prof.mem_actionSpace i hi01 m).1)) (hIf_nonneg m hτ'))
        (hbounds i hi01 τ hτ0T).1)
    have hE_grid : ∀ (n : ℕ) (hn : n ≤ P.N),
        E 0 ≤ E (P.t ⟨n, Nat.lt_succ_of_le hn⟩) := fun n ↦ by
      induction n with
      | zero =>
        intro hn
        have ht0 : P.t ⟨0, Nat.lt_succ_of_le hn⟩ = 0 := P.ht0
        rw [ht0]
      | succ n ih =>
        intro hn
        let mn : Fin P.N := ⟨n, hn⟩
        have hab : P.t mn.castSucc ≤ P.t mn.succ := le_of_lt (P.ht_strictMono Fin.castSucc_lt_succ)
        exact (ih (Nat.le_of_succ_le hn)).trans
          (hE_step mn ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab)
    intro τ hτ
    have hE0_le : E 0 ≤ E τ := by
      by_cases hτT : τ = P.T
      · subst hτT
        have hEN := hE_grid P.N le_rfl
        have htN_eq : P.t ⟨P.N, Nat.lt_succ_self P.N⟩ = P.T := P.htN
        rwa [htN_eq] at hEN
      · let m := P.stepOfTime τ
        have hm_mem := P.mem_Ico_t_stepOfTime ⟨hτ.1, lt_of_le_of_ne hτ.2 hτT⟩
        have hab : P.t m.castSucc ≤ P.t m.succ := le_of_lt (P.ht_strictMono Fin.castSucc_lt_succ)
        exact (hE_grid m.val (le_of_lt m.isLt)).trans
          (hE_step m ⟨le_rfl, hab⟩ ⟨hm_mem.1, le_of_lt hm_mem.2⟩ hm_mem.1)
    simp only [E, mul_zero, Real.exp_zero, one_mul, hI0_eq] at hE0_le
    have hexp_mono : Real.exp (P.α j * τ) ≤ Real.exp (P.α j * P.T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτ.2 (le_of_lt (P.hα_pos j)))
    calc
      P.I0 j * Real.exp (-P.α j * P.T)
        = Real.exp (-P.α j * P.T) * P.I0 j := mul_comm _ _
      _ ≤ Real.exp (-P.α j * P.T) * (Real.exp (P.α j * τ) * I i τ) :=
        mul_le_mul_of_nonneg_left hE0_le (Real.exp_pos _).le
      _ ≤ Real.exp (-P.α j * P.T) * (Real.exp (P.α j * P.T) * I i τ) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hexp_mono (hbounds i hi01 τ hτ).2.1) (Real.exp_pos _).le
      _ = (Real.exp (-P.α j * P.T) * Real.exp (P.α j * P.T)) * I i τ := by ring
      _ = I i τ := by
        rw [← Real.exp_add]
        have : -P.α j * P.T + P.α j * P.T = 0 := by ring
        rw [this, Real.exp_zero, one_mul]
  let c : ℝ := P.I0 j * Real.exp (-P.α j * P.T) * P.u_m
  have hc_pos : 0 < c := mul_pos (mul_pos hj0 (Real.exp_pos _)) P.hum
  let a := P.t k.castSucc
  let b := P.t k.succ
  have hab : a < b := P.ht_strictMono Fin.castSucc_lt_succ
  have ha0 : 0 ≤ a := by rw [← P.ht0]; exact P.ht_strictMono.monotone (Fin.zero_le _)
  have hbT : b ≤ P.T := by rw [← P.htN]; exact P.ht_strictMono.monotone (Fin.le_last _)
  have hstep_point : ∀ τ ∈ Ioc a b, P.typeMass j * c ≤ stepPublicDensity P prof I k τ := by
    intro τ hτ
    have hτ0T : τ ∈ Icc (0 : ℝ) P.T := Icc_subset_Icc ha0 hbT (Ioc_subset_Icc_self hτ)
    have h_int_full := integrableOn_I_mul_act P prof hsol hτ0T k
    have h_sub_ge : ∫ i in Ico (P.ibar j.castSucc) (P.ibar j.succ),
        I i τ * prof.act i k ≤ stepPublicDensity P prof I k τ := by
      rw [stepPublicDensity_def]
      refine setIntegral_mono_set h_int_full ?_
        (Filter.Eventually.of_forall (P.Ico_ibar_subset_Ico_zero_one j))
      filter_upwards [ae_restrict_mem measurableSet_Ico] with i hi
      exact mul_nonneg (hbounds i hi τ hτ0T).2.1
        (le_trans (le_of_lt P.hum) (prof.mem_actionSpace i hi k).1)
    have h_const_le : P.typeMass j * c ≤
        ∫ i in Ico (P.ibar j.castSucc) (P.ibar j.succ), I i τ * prof.act i k := by
      calc
        P.typeMass j * c = ∫ _ in Ico (P.ibar j.castSucc) (P.ibar j.succ), c := by
          rw [setIntegral_const, Measure.real, Real.volume_Ico, ← GameParams.typeMass_def,
            ENNReal.toReal_ofReal (le_of_lt (P.typeMass_pos j)), smul_eq_mul]
        _ ≤ ∫ i in Ico (P.ibar j.castSucc) (P.ibar j.succ), I i τ * prof.act i k := by
          refine setIntegral_mono_on (integrableOn_const (by simp [Real.volume_Ico]))
            (h_int_full.mono_set (P.Ico_ibar_subset_Ico_zero_one j)) measurableSet_Ico
            fun i hi ↦ ?_
          have hi01 : i ∈ Ico (0 : ℝ) 1 := P.Ico_ibar_subset_Ico_zero_one j hi
          exact mul_le_mul (hI_lower i hi τ hτ0T) (prof.mem_actionSpace i hi01 k).1
            (le_of_lt P.hum) (hbounds i hi01 τ hτ0T).2.1
    exact le_trans h_const_le h_sub_ge
  rw [IfStep_eq_integral_stepPublicDensity, intervalIntegral.integral_of_le (le_of_lt hab)]
  have hdt_pos : 0 < P.dt k := P.dt_pos k
  have h_lower_int : 0 < ∫ _ in Ioc a b, (P.typeMass j * c) := by
    dsimp only [a, b]
    rw [setIntegral_const, Measure.real, Real.volume_Ioc, ← GameParams.dt_def,
      ENNReal.toReal_ofReal (le_of_lt hdt_pos), smul_eq_mul]
    exact mul_pos hdt_pos (mul_pos (P.typeMass_pos j) hc_pos)
  exact lt_of_lt_of_le h_lower_int
    (setIntegral_mono_on (integrableOn_const (by simp [Real.volume_Ioc]))
      (hIf_step_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self) measurableSet_Ioc hstep_point)

end

end Papers.arxiv_2105_12431
