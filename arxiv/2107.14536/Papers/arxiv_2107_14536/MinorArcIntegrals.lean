module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantinos Poulias, "Diophantine
   inequalities of fractional degree", arXiv:2107.14536 (v1), https://arxiv.org/abs/2107.14536,
   DOI: https://doi.org/10.1112/mtk.12112. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_14536.Kernels
public import Papers.arxiv_2107_14536.MinorArcBounds
public import Papers.arxiv_2107_14536.SupercriticalVinogradov

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Minor-Arc Integral Estimates (Lemma 4.3)

Formalization of **Lemma 4.3** (`\label{lemma2.4.3}`) and the minor-arc Fejér kernel estimate
for Constantinos Poulias, *Diophantine Inequalities of Fractional Degree*, *Mathematika* (2021),
`arXiv:2107.14536v1`, under standard Lean axioms. Combining the repaired minor-arc supremum bound
from `MinorArcBounds` with the supercritical mean-value estimate from `SupercriticalVinogradov`
and weighted AM-GM yields power-saving upper bounds and $o(P^{s - \theta})$ decay for minor-arc
integrals whenever $s \ge (\lfloor 2\theta \rfloor + 1)(\lfloor 2\theta \rfloor + 2) + 1$.

## Main declarations

- `Papers.«arxiv-2107.14536».norm_setIntegral_prod_fracExpSum_minorArcs_le`: unweighted
  power-saving minor-arc bound
  $\int_{\mathfrak{m}} \prod_{i=1}^s |f(\lambda_i \alpha; P)|\,d\alpha \le C P^{s - \theta -
  \delta}$.
- `Papers.«arxiv-2107.14536».norm_setIntegral_minorArcs_stdExp_le`,
  `Papers.«arxiv-2107.14536».norm_setIntegral_minorArcs_le`: power-saving minor-arc bounds
  against `freemanLowerKernel` and `freemanUpperKernel` (with or without phase
  `CircleMethod.stdExp (-α * L)`).
- `Papers.«arxiv-2107.14536».norm_setIntegral_minorArcs_fejer_le`: power-saving minor-arc bound
  against `scaledFejerKernel τ`.
- `Papers.«arxiv-2107.14536».tendsto_minorArcs_integral_div_pow_zero`,
  `Papers.«arxiv-2107.14536».tendsto_minorArcs_fejer_integral_div_pow_zero`: $o(P^{s - \theta})$
  limit forms of Lemma 4.3 for Freeman and scaled Fejér kernels.

## Source correspondence

- `main.tex` (`\label{lemma2.4.3}`, `\label{eq2.8.5}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2107_14536

open MeasureTheory Set
open scoped BigOperators Topology

/-! ### Private helpers -/

private lemma minorArcs_subset_Icc (θ P : ℝ) :
    minorArcs θ P ⊆ Set.Icc (-(P ^ arcOmega θ)) (P ^ arcOmega θ) := fun α hα ↦ by
  rw [minorArcs_def, Set.mem_ofPred_eq] at hα
  exact abs_le.mp hα.2.le

private lemma measurableSet_minorArcs (θ P : ℝ) : MeasurableSet (minorArcs θ P) := by
  rw [minorArcs_def]
  exact (isClosed_le continuous_const continuous_abs).measurableSet.inter
    (isOpen_lt continuous_abs continuous_const).measurableSet

private lemma norm_sum_Icc_stdExp_le {P : ℝ} (hP : 0 ≤ P) (g : ℕ → ℝ) :
    ‖∑ x ∈ Finset.Icc 1 ⌊P⌋₊, CircleMethod.stdExp (g x)‖ ≤ P := by
  calc ‖∑ x ∈ Finset.Icc 1 ⌊P⌋₊, CircleMethod.stdExp (g x)‖
      ≤ ∑ _x ∈ Finset.Icc 1 ⌊P⌋₊, ‖CircleMethod.stdExp (g _x)‖ := norm_sum_le _ _
    _ = ((Finset.Icc 1 ⌊P⌋₊).card : ℝ) := by simp [CircleMethod.norm_stdExp]
    _ = (⌊P⌋₊ : ℝ) := by rw [Nat.card_Icc]; simp
    _ ≤ P := Nat.floor_le hP

private lemma prod_le_mean_pow {s : ℕ} (hs : 1 ≤ s) (a : Fin s → ℝ) (ha : ∀ i, 0 ≤ a i) :
    ∏ i : Fin s, a i ≤ (1 / (s : ℝ)) * ∑ i : Fin s, a i ^ s := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  let w : Fin s → ℝ := fun _ ↦ 1 / (s : ℝ)
  let z : Fin s → ℝ := fun i ↦ a i ^ s
  have hw : ∀ i ∈ (Finset.univ : Finset (Fin s)), 0 ≤ w i := fun _ _ ↦ by positivity
  have hw' : ∑ i ∈ (Finset.univ : Finset (Fin s)), w i = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one_div_cancel hs_pos.ne']
  have hz : ∀ i ∈ (Finset.univ : Finset (Fin s)), 0 ≤ z i := fun i _ ↦ pow_nonneg (ha i) s
  have hgm := Real.geom_mean_le_arith_mean_weighted Finset.univ w z hw hw' hz
  have hprod : ∏ i : Fin s, z i ^ w i = ∏ i : Fin s, a i := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    dsimp [z, w]
    rw [← Real.rpow_natCast (a i) s, ← Real.rpow_mul (ha i), mul_one_div_cancel hs_pos.ne',
      Real.rpow_one]
  have hsum : ∑ i : Fin s, w i * z i = (1 / (s : ℝ)) * ∑ i : Fin s, a i ^ s := by
    dsimp [w, z]; rw [Finset.mul_sum]
  rwa [hprod, hsum] at hgm

private lemma two_dvd_mul_succ (n : ℕ) : 2 ∣ n * (n + 1) := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (k + k + 1), by ring⟩
  · exact ⟨(2 * k + 1) * (k + 1), by ring⟩

private lemma lt_two_pow_of_two_lt {θ : ℝ} (hθ : 2 < θ) : θ < (2 : ℝ) ^ θ := by
  have haux : ∀ n : ℕ, 2 ≤ n → n + 1 ≤ 2 ^ n := fun n hn ↦ by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n hn ih => rw [pow_succ]; omega
  set n : ℕ := ⌊θ⌋₊
  have hn_ge2 : 2 ≤ n := Nat.le_floor (by exact_mod_cast hθ.le)
  have h1 : θ < ((n + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one θ
  have h2 : ((n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast haux n hn_ge2
  have h3 : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ θ := by
    rw [← Real.rpow_natCast (2 : ℝ) n]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le (by linarith))
  linarith

private lemma arcOmega_lt_arcDelta0_div {θ : ℝ} (hθ : 2 < θ) :
    arcOmega θ < arcDelta0 θ / θ := by
  have hθ_pos : 0 < θ := by linarith
  have hω : arcOmega θ ≤ (5 : ℝ) ^ (-100 * θ) := by rw [arcOmega_def]; exact min_le_right _ _
  have h2θ : θ < (2 : ℝ) ^ θ := lt_two_pow_of_two_lt hθ
  have hpow : θ * (4 : ℝ) ^ θ < (5 : ℝ) ^ (100 * θ) := by
    calc θ * (4 : ℝ) ^ θ < (2 : ℝ) ^ θ * (4 : ℝ) ^ θ :=
          mul_lt_mul_of_pos_right h2θ (by positivity)
      _ = (8 : ℝ) ^ θ := by rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
      _ < ((5 : ℝ) ^ (100 : ℝ)) ^ θ := Real.rpow_lt_rpow (by norm_num) (by norm_num) hθ_pos
      _ = (5 : ℝ) ^ (100 * θ) := by rw [← Real.rpow_mul (by norm_num)]
  have h5_inv : (5 : ℝ) ^ (-100 * θ) < (4 : ℝ) ^ (-θ) / θ := by
    rw [show (-100 * θ : ℝ) = -(100 * θ) by ring, Real.rpow_neg (by norm_num),
      Real.rpow_neg (by norm_num), lt_div_iff₀ hθ_pos, inv_eq_one_div, inv_eq_one_div,
      div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  rw [arcDelta0_def]
  exact hω.trans_lt h5_inv

private lemma tendsto_div_pow_zero_of_power_saving {f : ℝ → ℝ} {γ δ C P₀ : ℝ}
    (hδ : 0 < δ) (hbd : ∀ {P : ℝ}, P₀ ≤ P → 0 ≤ f P ∧ f P ≤ C * P ^ (γ - δ)) :
    Filter.Tendsto (fun P : ℝ ↦ f P / P ^ γ) Filter.atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_
    (by simpa using tendsto_const_nhds.mul (tendsto_rpow_neg_atTop hδ) :
      Filter.Tendsto (fun P : ℝ ↦ C * P ^ (-δ)) Filter.atTop (𝓝 0))
  · exact Filter.eventually_atTop.mpr ⟨max 1 P₀, fun P hP ↦
      div_nonneg (hbd ((le_max_right _ _).trans hP)).1
        (Real.rpow_nonneg (by linarith [le_max_left 1 P₀]) _)⟩
  · refine Filter.eventually_atTop.mpr ⟨max 1 P₀, fun P hP ↦ ?_⟩
    have hP_pos : 0 < P := by linarith [le_max_left 1 P₀]
    have hPγ_pos : 0 < P ^ γ := Real.rpow_pos_of_pos hP_pos γ
    calc f P / P ^ γ ≤ (C * P ^ (γ - δ)) / P ^ γ :=
          div_le_div_of_nonneg_right (hbd ((le_max_right _ _).trans hP)).2 hPγ_pos.le
      _ = C * P ^ (-δ) := by
          rw [mul_div_assoc, ← Real.rpow_sub hP_pos, show γ - δ - γ = -δ by ring]

/-! ### Lemma 4.3 — Minor-arc integral bounds and $o(P^{s - \theta})$ decay -/

/-- Unweighted minor-arc integral bound (**Lemma 4.3** core): for non-integral $\theta > 2$,
$s \ge (\lfloor 2\theta \rfloor + 1)(\lfloor 2\theta \rfloor + 2) + 1$, and nonzero
$\lambda_1, \dots, \lambda_s$, there exist $\delta > 0$ and $C > 0$ such that
$\int_{\mathfrak{m}} \prod_{i=1}^s |f(\lambda_i \alpha; P)|\,d\alpha \le
C P^{s - \theta - \delta}$ for all $P \ge 1$. -/
theorem norm_setIntegral_prod_fracExpSum_minorArcs_le {θ : ℝ} (hθ : 2 < θ)
    (hθ_nint : ∀ n : ℤ, θ ≠ (n : ℝ)) {s : ℕ}
    (hs : (⌊2 * θ⌋₊ + 1) * (⌊2 * θ⌋₊ + 2) + 1 ≤ s)
    {lam : Fin s → ℝ} (hlam : ∀ i, lam i ≠ 0) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ {P : ℝ}, 1 ≤ P →
      ∫ α in minorArcs θ P, ‖∏ i : Fin s, fracExpSum θ P (lam i * α)‖ ≤
        C * P ^ ((s : ℝ) - θ - δ) := by
  have hθ_pos : 0 < θ := by linarith
  set s₀ : ℕ := (⌊2 * θ⌋₊ + 1) * (⌊2 * θ⌋₊ + 2)
  set t₀ : ℕ := s₀ / 2
  have hs₀_even : 2 * t₀ = s₀ := Nat.mul_div_cancel' (two_dvd_mul_succ (⌊2 * θ⌋₊ + 1))
  have hs_ge1 : 1 ≤ s := by omega
  have hs₀_lt_s : s₀ < s := by omega
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_ge1
  set gap : ℝ := arcDelta0 θ / θ - arcOmega θ
  have hgap_pos : 0 < gap := sub_pos.mpr (arcOmega_lt_arcDelta0_div hθ)
  set ε : ℝ := gap / (2 * (((s - s₀ : ℕ) : ℝ) + 1))
  have hε_pos : 0 < ε := by positivity
  set δ : ℝ := min (gap / 2) 1
  have hδ_pos : 0 < δ := lt_min (by positivity) one_pos
  have hexp_main_nn : 0 ≤ (s : ℝ) - θ - δ := by
    have hθ_lt_s0 : 2 * θ < (s₀ : ℝ) := by
      have h1 : 2 * θ < ((⌊2 * θ⌋₊ + 1 : ℕ) : ℝ) := by
        push_cast; exact Nat.lt_floor_add_one (2 * θ)
      have h2 : ⌊2 * θ⌋₊ + 1 ≤ s₀ := Nat.le_mul_of_pos_right _ (by positivity)
      exact h1.trans_le (by exact_mod_cast h2)
    have hδ_le1 : δ ≤ 1 := min_le_right _ _
    linarith [show (s₀ : ℝ) + 1 ≤ (s : ℝ) by exact_mod_cast hs]
  have hi_bd : ∀ i : Fin s, ∃ C_i P_i : ℝ, 0 < C_i ∧ 1 ≤ P_i ∧ ∀ {P : ℝ}, P_i ≤ P →
      ∫ α in minorArcs θ P, ‖fracExpSum θ P (lam i * α)‖ ^ s ≤
        C_i * P ^ ((s : ℝ) - θ - δ) := by
    intro i
    obtain ⟨C₁, hC₁, hsup⟩ := norm_fracExpSum_minorArcs_le hθ hθ_nint (hlam i) hε_pos
    obtain ⟨C₂, hC₂, hmv⟩ := scaled_fracExpSum_meanValue_le (lam i) hθ hθ_nint
      hs₀_even.ge hε_pos
    have hω_pos : 0 < arcOmega θ := arcOmega_pos θ
    set P_i : ℝ := max 1 ((|lam i|⁻¹) ^ (1 / arcOmega θ))
    have hP_i_ge1 : 1 ≤ P_i := le_max_left _ _
    refine ⟨C₁ ^ (s - s₀) * C₂, P_i, by positivity, hP_i_ge1, fun {P} hP ↦ ?_⟩
    have hP1 : 1 ≤ P := hP_i_ge1.trans hP
    have hP_pos : 0 < P := by linarith
    have hκ_lam : 1 ≤ P ^ arcOmega θ * |lam i| := by
      have hP_req : (|lam i|⁻¹) ^ (1 / arcOmega θ) ≤ P := (le_max_right _ _).trans hP
      have h1 : |lam i|⁻¹ ≤ P ^ arcOmega θ := by
        have hp := Real.rpow_le_rpow (by positivity) hP_req hω_pos.le
        rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hω_pos.ne',
          Real.rpow_one] at hp
      exact (inv_le_iff_one_le_mul₀ (abs_pos.mpr (hlam i))).mp h1
    have hm_sub := minorArcs_subset_Icc θ P
    have hcont_s : Continuous (fun α : ℝ ↦ ‖fracExpSum θ P (lam i * α)‖ ^ s) := by
      simp only [fracExpSum_def]; fun_prop
    have hcont_s0 : Continuous (fun α : ℝ ↦ ‖fracExpSum θ P (lam i * α)‖ ^ (2 * t₀)) := by
      simp only [fracExpSum_def]; fun_prop
    have hm_meas := measurableSet_minorArcs θ P
    let M₁ : ℝ := (C₁ * P ^ (1 - arcDelta0 θ / θ + ε)) ^ (s - s₀)
    have hint1 : ∫ α in minorArcs θ P, ‖fracExpSum θ P (lam i * α)‖ ^ s ≤
        ∫ α in minorArcs θ P, M₁ * ‖fracExpSum θ P (lam i * α)‖ ^ (2 * t₀) := by
      refine setIntegral_mono_on (hcont_s.integrableOn_Icc.mono_set hm_sub)
        ((hcont_s0.const_mul M₁).integrableOn_Icc.mono_set hm_sub) hm_meas fun α hα ↦ ?_
      have hpow_split : ‖fracExpSum θ P (lam i * α)‖ ^ s =
          ‖fracExpSum θ P (lam i * α)‖ ^ (s - s₀) *
            ‖fracExpSum θ P (lam i * α)‖ ^ (2 * t₀) := by
        rw [← pow_add, hs₀_even, Nat.sub_add_cancel hs₀_lt_s.le]
      rw [hpow_split]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hsup hP1 α hα) (s - s₀)) (by positivity)
    have hint2 : ∫ α in minorArcs θ P, ‖fracExpSum θ P (lam i * α)‖ ^ (2 * t₀) ≤
        ∫ α in Set.Icc (-(P ^ arcOmega θ)) (P ^ arcOmega θ),
          ‖fracExpSum θ P (lam i * α)‖ ^ (2 * t₀) :=
      setIntegral_mono_set hcont_s0.integrableOn_Icc
        (Filter.Eventually.of_forall fun _ ↦ by positivity)
        (MeasureTheory.ae_subset.mpr (by simp [Set.sdiff_eq_empty.mpr hm_sub]))
    have hmean := hmv hP1 hκ_lam
    have hexp_le : ((s - s₀ : ℕ) : ℝ) * (1 - arcDelta0 θ / θ + ε) +
        arcOmega θ + ((2 * t₀ : ℝ) - θ + ε) ≤ (s : ℝ) - θ - δ := by
      have h2t0_eq : (2 * t₀ : ℝ) = (s₀ : ℝ) := by exact_mod_cast hs₀_even
      have hsub_cast : ((s - s₀ : ℕ) : ℝ) = (s : ℝ) - (s₀ : ℝ) :=
        Nat.cast_sub hs₀_lt_s.le
      have hge1 : (1 : ℝ) ≤ ((s - s₀ : ℕ) : ℝ) := by
        exact_mod_cast (show 1 ≤ s - s₀ by omega)
      have hterm_gap : ((s - s₀ : ℕ) : ℝ) * (arcDelta0 θ / θ) ≥ arcDelta0 θ / θ :=
        le_mul_of_one_le_left (div_nonneg (arcDelta0_pos θ).le hθ_pos.le) hge1
      have hε_eq : (((s - s₀ : ℕ) : ℝ) + 1) * ε = gap / 2 := by
        dsimp [ε]
        have hne : 2 * (((s - s₀ : ℕ) : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hne]
      have hδ_le : δ ≤ gap / 2 := min_le_left _ _
      rw [h2t0_eq]
      calc ((s - s₀ : ℕ) : ℝ) * (1 - arcDelta0 θ / θ + ε) + arcOmega θ + ((s₀ : ℝ) - θ + ε)
          = ((s - s₀ : ℕ) : ℝ) + (s₀ : ℝ) - θ - ((s - s₀ : ℕ) : ℝ) * (arcDelta0 θ / θ) +
              arcOmega θ + (((s - s₀ : ℕ) : ℝ) + 1) * ε := by ring
        _ = (s : ℝ) - θ - ((s - s₀ : ℕ) : ℝ) * (arcDelta0 θ / θ) + arcOmega θ + gap / 2 := by
            rw [hε_eq, hsub_cast]; ring
        _ ≤ (s : ℝ) - θ - arcDelta0 θ / θ + arcOmega θ + gap / 2 := by linarith
        _ = (s : ℝ) - θ - gap / 2 := by dsimp [gap]; ring
        _ ≤ (s : ℝ) - θ - δ := by linarith
    calc ∫ α in minorArcs θ P, ‖fracExpSum θ P (lam i * α)‖ ^ s
        ≤ M₁ * ∫ α in minorArcs θ P, ‖fracExpSum θ P (lam i * α)‖ ^ (2 * t₀) := by
          simpa only [integral_const_mul] using hint1
      _ ≤ M₁ * (C₂ * P ^ arcOmega θ * P ^ ((2 * t₀ : ℝ) - θ + ε)) :=
          mul_le_mul_of_nonneg_left (hint2.trans hmean) (by positivity)
      _ = C₁ ^ (s - s₀) * C₂ * P ^ (((s - s₀ : ℕ) : ℝ) * (1 - arcDelta0 θ / θ + ε) +
            arcOmega θ + ((2 * t₀ : ℝ) - θ + ε)) := by
          dsimp [M₁]
          rw [mul_pow, ← Real.rpow_natCast (P ^ _) (s - s₀), ← Real.rpow_mul hP_pos.le]
          have hP_comb : P ^ ((1 - arcDelta0 θ / θ + ε) * ((s - s₀ : ℕ) : ℝ)) *
              (P ^ arcOmega θ * P ^ ((2 * t₀ : ℝ) - θ + ε)) =
              P ^ (((s - s₀ : ℕ) : ℝ) * (1 - arcDelta0 θ / θ + ε) +
                arcOmega θ + ((2 * t₀ : ℝ) - θ + ε)) := by
            rw [← Real.rpow_add hP_pos, ← Real.rpow_add hP_pos]
            congr 1; ring
          rw [← hP_comb]; ring
      _ ≤ C₁ ^ (s - s₀) * C₂ * P ^ ((s : ℝ) - θ - δ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hP1 hexp_le) (by positivity)
  choose Ci Pi hCi_pos hPi_ge1 hbd_i using hi_bd
  set P_max : ℝ := Finset.univ.sup' ⟨⟨0, hs_ge1⟩, Finset.mem_univ _⟩ Pi
  have hP_max_ge1 : 1 ≤ P_max :=
    (hPi_ge1 ⟨0, hs_ge1⟩).trans (Finset.le_sup' Pi (Finset.mem_univ ⟨0, hs_ge1⟩))
  set C_hi : ℝ := (1 / (s : ℝ)) * ∑ i : Fin s, Ci i
  set C_lo : ℝ := 2 * P_max ^ (arcOmega θ + (s : ℝ))
  refine ⟨δ, max C_hi C_lo, hδ_pos, lt_max_of_lt_right (by positivity), fun {P} hP ↦ ?_⟩
  have hP_pos : 0 < P := by linarith
  have hm_sub := minorArcs_subset_Icc θ P
  have hm_meas := measurableSet_minorArcs θ P
  rcases le_or_gt P_max P with hP_ge | hP_lt
  · have hcont_prod :
        Continuous (fun α : ℝ ↦ ‖∏ i : Fin s, fracExpSum θ P (lam i * α)‖) := by
      simp only [fracExpSum_def]; fun_prop
    have hcont_sum : Continuous (fun α : ℝ ↦
        (1 / (s : ℝ)) * ∑ i : Fin s, ‖fracExpSum θ P (lam i * α)‖ ^ s) := by
      simp only [fracExpSum_def]; fun_prop
    have hint_amgm : ∫ α in minorArcs θ P, ‖∏ i : Fin s, fracExpSum θ P (lam i * α)‖ ≤
        (1 / (s : ℝ)) * ∑ i : Fin s,
          ∫ α in minorArcs θ P, ‖fracExpSum θ P (lam i * α)‖ ^ s := by
      calc ∫ α in minorArcs θ P, ‖∏ i : Fin s, fracExpSum θ P (lam i * α)‖
          ≤ ∫ α in minorArcs θ P,
              (1 / (s : ℝ)) * ∑ i : Fin s, ‖fracExpSum θ P (lam i * α)‖ ^ s :=
            setIntegral_mono_on (hcont_prod.integrableOn_Icc.mono_set hm_sub)
              (hcont_sum.integrableOn_Icc.mono_set hm_sub) hm_meas fun α _ ↦ by
                rw [norm_prod]
                exact prod_le_mean_pow hs_ge1 _ fun _ ↦ norm_nonneg _
        _ = (1 / (s : ℝ)) * ∫ α in minorArcs θ P,
              ∑ i : Fin s, ‖fracExpSum θ P (lam i * α)‖ ^ s := integral_const_mul _ _
        _ = (1 / (s : ℝ)) * ∑ i : Fin s,
              ∫ α in minorArcs θ P, ‖fracExpSum θ P (lam i * α)‖ ^ s := by
            congr 1
            exact integral_finsetSum Finset.univ fun i _ ↦
              ((by simp only [fracExpSum_def]; fun_prop : Continuous fun α ↦
                ‖fracExpSum θ P (lam i * α)‖ ^ s).integrableOn_Icc.mono_set hm_sub)
    calc ∫ α in minorArcs θ P, ‖∏ i : Fin s, fracExpSum θ P (lam i * α)‖
        ≤ (1 / (s : ℝ)) * ∑ i : Fin s, Ci i * P ^ ((s : ℝ) - θ - δ) :=
          hint_amgm.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
            hbd_i i ((Finset.le_sup' Pi (Finset.mem_univ i)).trans hP_ge)) (by positivity))
      _ = C_hi * P ^ ((s : ℝ) - θ - δ) := by
          dsimp [C_hi]; rw [← Finset.sum_mul]; ring
      _ ≤ max C_hi C_lo * P ^ ((s : ℝ) - θ - δ) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have hpt : ∀ α : ℝ, ‖∏ i : Fin s, fracExpSum θ P (lam i * α)‖ ≤ P_max ^ s := fun α ↦ by
      rw [norm_prod]
      have hle : ∀ i : Fin s, ‖fracExpSum θ P (lam i * α)‖ ≤ P_max := fun i ↦ by
        rw [fracExpSum_def]
        exact (norm_sum_Icc_stdExp_le hP_pos.le _).trans hP_lt.le
      calc ∏ i : Fin s, ‖fracExpSum θ P (lam i * α)‖
          ≤ ∏ _i : Fin s, P_max :=
            Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ hle i)
        _ = P_max ^ s := by simp
    have hcont_prod :
        Continuous (fun α : ℝ ↦ ‖∏ i : Fin s, fracExpSum θ P (lam i * α)‖) := by
      simp only [fracExpSum_def]; fun_prop
    have hint_le : ∫ α in minorArcs θ P, ‖∏ i : Fin s, fracExpSum θ P (lam i * α)‖ ≤
        ∫ _α in Set.Icc (-(P_max ^ arcOmega θ)) (P_max ^ arcOmega θ), P_max ^ s := by
      have hm_sub_max :
          minorArcs θ P ⊆ Set.Icc (-(P_max ^ arcOmega θ)) (P_max ^ arcOmega θ) := by
        have hPω : P ^ arcOmega θ ≤ P_max ^ arcOmega θ :=
          Real.rpow_le_rpow hP_pos.le hP_lt.le (arcOmega_pos θ).le
        intro α hα; have := hm_sub hα; exact ⟨by linarith [this.1], by linarith [this.2]⟩
      calc ∫ α in minorArcs θ P, ‖∏ i : Fin s, fracExpSum θ P (lam i * α)‖
          ≤ ∫ α in Set.Icc (-(P_max ^ arcOmega θ)) (P_max ^ arcOmega θ),
              ‖∏ i : Fin s, fracExpSum θ P (lam i * α)‖ :=
            setIntegral_mono_set hcont_prod.integrableOn_Icc
              (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
              (MeasureTheory.ae_subset.mpr (by simp [Set.sdiff_eq_empty.mpr hm_sub_max]))
        _ ≤ ∫ _α in Set.Icc (-(P_max ^ arcOmega θ)) (P_max ^ arcOmega θ), P_max ^ s :=
            setIntegral_mono_on hcont_prod.integrableOn_Icc continuousOn_const.integrableOn_Icc
              measurableSet_Icc fun α _ ↦ hpt α
    have hconst :
        ∫ _α in Set.Icc (-(P_max ^ arcOmega θ)) (P_max ^ arcOmega θ), P_max ^ s = C_lo := by
      rw [MeasureTheory.setIntegral_const, Real.volume_real_Icc, smul_eq_mul, sub_neg_eq_add,
        max_eq_left (by positivity), ← Real.rpow_natCast P_max s,
        show (P_max ^ arcOmega θ + P_max ^ arcOmega θ) * P_max ^ (s : ℝ) =
          2 * (P_max ^ arcOmega θ * P_max ^ (s : ℝ)) by ring,
        ← Real.rpow_add (by linarith)]
    have h1_le_P : 1 ≤ P ^ ((s : ℝ) - θ - δ) := Real.one_le_rpow hP hexp_main_nn
    calc ∫ α in minorArcs θ P, ‖∏ i : Fin s, fracExpSum θ P (lam i * α)‖
        ≤ C_lo := hconst ▸ hint_le
      _ ≤ C_lo * P ^ ((s : ℝ) - θ - δ) :=
          le_mul_of_one_le_right (by dsimp [C_lo]; positivity) h1_le_P
      _ ≤ max C_hi C_lo * P ^ ((s : ℝ) - θ - δ) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- **Lemma 4.3** (`\label{lemma2.4.3}`): power-saving minor-arc upper bound for both
`freemanLowerKernel` and `freemanUpperKernel` with optional phase
`CircleMethod.stdExp (-α * L)`. -/
theorem norm_setIntegral_minorArcs_stdExp_le {θ : ℝ} (hθ : 2 < θ)
    (hθ_nint : ∀ n : ℤ, θ ≠ (n : ℝ)) {s h : ℕ} (_hh : 1 ≤ h)
    (hs : (⌊2 * θ⌋₊ + 1) * (⌊2 * θ⌋₊ + 2) + 1 ≤ s)
    {lam : Fin s → ℝ} (hlam : ∀ i, lam i ≠ 0) {τ : ℝ} (hτ : 0 < τ) :
    ∃ δ C P₀ : ℝ, 0 < δ ∧ 0 < C ∧ Real.exp 1 < P₀ ∧ ∀ (L : ℝ) {P : ℝ}, P₀ ≤ P →
      (∫ α in minorArcs θ P, ‖(∏ i : Fin s, fracExpSum θ P (lam i * α)) *
          CircleMethod.stdExp (-α * L) * (freemanLowerKernel h τ P α : ℂ)‖) ≤
        C * P ^ ((s : ℝ) - θ - δ) ∧
      (∫ α in minorArcs θ P, ‖(∏ i : Fin s, fracExpSum θ P (lam i * α)) *
          CircleMethod.stdExp (-α * L) * (freemanUpperKernel h τ P α : ℂ)‖) ≤
        C * P ^ ((s : ℝ) - θ - δ) := by
  obtain ⟨δ, C₀, hδ_pos, hC₀_pos, hbd⟩ :=
    norm_setIntegral_prod_fracExpSum_minorArcs_le hθ hθ_nint hs hlam
  refine ⟨δ, 4 * τ * C₀, Real.exp 1 + 1, hδ_pos, by positivity, by linarith, fun L {P} hP ↦ ?_⟩
  have hP_exp : Real.exp 1 < P := by linarith
  have hP1 : 1 ≤ P :=
    (by linarith [Real.add_one_lt_exp (one_ne_zero)] : 1 ≤ Real.exp 1).trans hP_exp.le
  have hm_sub := minorArcs_subset_Icc θ P
  have hm_meas := measurableSet_minorArcs θ P
  have hcont_base : Continuous (fun α : ℝ ↦ ‖∏ i : Fin s, fracExpSum θ P (lam i * α)‖) := by
    simp only [fracExpSum_def]; fun_prop
  have h_helper : ∀ (K : ℝ → ℝ), Continuous K → (∀ α, |K α| ≤ 4 * τ) →
      (∫ α in minorArcs θ P, ‖(∏ i : Fin s, fracExpSum θ P (lam i * α)) *
          CircleMethod.stdExp (-α * L) * (K α : ℂ)‖) ≤
        4 * τ * C₀ * P ^ ((s : ℝ) - θ - δ) := by
    intro K hK_cont hK_bd
    have hcont_int : Continuous (fun α : ℝ ↦ ‖(∏ i : Fin s, fracExpSum θ P (lam i * α)) *
        CircleMethod.stdExp (-α * L) * (K α : ℂ)‖) := by
      have h1 : Continuous (fun α : ℝ ↦ (∏ i : Fin s, fracExpSum θ P (lam i * α)) *
          CircleMethod.stdExp (-α * L) * (K α : ℂ)) := by
        simp only [fracExpSum_def]; fun_prop
      exact h1.norm
    calc ∫ α in minorArcs θ P, ‖(∏ i : Fin s, fracExpSum θ P (lam i * α)) *
            CircleMethod.stdExp (-α * L) * (K α : ℂ)‖
        ≤ ∫ α in minorArcs θ P, (4 * τ) * ‖∏ i : Fin s, fracExpSum θ P (lam i * α)‖ := by
          refine setIntegral_mono_on (hcont_int.integrableOn_Icc.mono_set hm_sub)
            ((hcont_base.const_mul (4 * τ)).integrableOn_Icc.mono_set hm_sub)
            hm_meas fun α _ ↦ ?_
          rw [norm_mul, norm_mul, CircleMethod.norm_stdExp, mul_one, Complex.norm_real,
            Real.norm_eq_abs, mul_comm]
          exact mul_le_mul_of_nonneg_right (hK_bd α) (norm_nonneg _)
      _ = (4 * τ) * ∫ α in minorArcs θ P, ‖∏ i : Fin s, fracExpSum θ P (lam i * α)‖ :=
          integral_const_mul _ _
      _ ≤ 4 * τ * (C₀ * P ^ ((s : ℝ) - θ - δ)) :=
          mul_le_mul_of_nonneg_left (hbd hP1) (by positivity)
      _ = 4 * τ * C₀ * P ^ ((s : ℝ) - θ - δ) := by ring
  refine ⟨h_helper (freemanLowerKernel h τ P) ?_
      (fun α ↦ (abs_freemanLowerKernel_le hτ hP_exp α).trans (by linarith)),
    h_helper (freemanUpperKernel h τ P) ?_ (abs_freemanUpperKernel_le hτ hP_exp)⟩
  · rw [funext (freemanLowerKernel_def h τ P)]; exact continuous_freemanKernel _ _ _
  · rw [funext (freemanUpperKernel_def h τ P)]; exact continuous_freemanKernel _ _ _

/-- **Lemma 4.3** (`\label{lemma2.4.3}`): power-saving minor-arc upper bound for both
`freemanLowerKernel` and `freemanUpperKernel`. -/
theorem norm_setIntegral_minorArcs_le {θ : ℝ} (hθ : 2 < θ) (hθ_nint : ∀ n : ℤ, θ ≠ (n : ℝ))
    {s h : ℕ} (hh : 1 ≤ h) (hs : (⌊2 * θ⌋₊ + 1) * (⌊2 * θ⌋₊ + 2) + 1 ≤ s)
    {lam : Fin s → ℝ} (hlam : ∀ i, lam i ≠ 0) {τ : ℝ} (hτ : 0 < τ) :
    ∃ δ C P₀ : ℝ, 0 < δ ∧ 0 < C ∧ Real.exp 1 < P₀ ∧ ∀ {P : ℝ}, P₀ ≤ P →
      (∫ α in minorArcs θ P, ‖(∏ i : Fin s, fracExpSum θ P (lam i * α)) *
          (freemanLowerKernel h τ P α : ℂ)‖) ≤ C * P ^ ((s : ℝ) - θ - δ) ∧
      (∫ α in minorArcs θ P, ‖(∏ i : Fin s, fracExpSum θ P (lam i * α)) *
          (freemanUpperKernel h τ P α : ℂ)‖) ≤ C * P ^ ((s : ℝ) - θ - δ) := by
  obtain ⟨δ, C, P₀, hδ, hC, hP₀, hbd⟩ :=
    norm_setIntegral_minorArcs_stdExp_le hθ hθ_nint hh hs hlam hτ
  refine ⟨δ, C, P₀, hδ, hC, hP₀, fun {P} hP ↦ ?_⟩
  simpa only [mul_zero, CircleMethod.stdExp_zero, mul_one] using hbd 0 hP

/-- Power-saving minor-arc upper bound for `scaledFejerKernel τ` with optional phase
`CircleMethod.stdExp (-α * ν)` (used in `(2.8.5)`). -/
theorem norm_setIntegral_minorArcs_fejer_le {θ : ℝ} (hθ : 2 < θ) (hθ_nint : ∀ n : ℤ, θ ≠ (n : ℝ))
    {s : ℕ} (hs : (⌊2 * θ⌋₊ + 1) * (⌊2 * θ⌋₊ + 2) + 1 ≤ s)
    {lam : Fin s → ℝ} (hlam : ∀ i, lam i ≠ 0) {τ : ℝ} (hτ : 0 < τ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ (ν : ℝ) {P : ℝ}, 1 ≤ P →
      (∫ α in minorArcs θ P, ‖(∏ i : Fin s, fracExpSum θ P (lam i * α)) *
          CircleMethod.stdExp (-α * ν) * (scaledFejerKernel τ α : ℂ)‖) ≤
        C * P ^ ((s : ℝ) - θ - δ) := by
  obtain ⟨δ, C₀, hδ_pos, hC₀_pos, hbd⟩ :=
    norm_setIntegral_prod_fracExpSum_minorArcs_le hθ hθ_nint hs hlam
  refine ⟨δ, τ * C₀, hδ_pos, by positivity, fun ν {P} hP ↦ ?_⟩
  have hm_sub := minorArcs_subset_Icc θ P
  have hm_meas := measurableSet_minorArcs θ P
  have hcont_base : Continuous (fun α : ℝ ↦ ‖∏ i : Fin s, fracExpSum θ P (lam i * α)‖) := by
    simp only [fracExpSum_def]; fun_prop
  have hcont_int : Continuous (fun α : ℝ ↦ ‖(∏ i : Fin s, fracExpSum θ P (lam i * α)) *
      CircleMethod.stdExp (-α * ν) * (scaledFejerKernel τ α : ℂ)‖) := by
    have h1 : Continuous (fun α : ℝ ↦ (∏ i : Fin s, fracExpSum θ P (lam i * α)) *
        CircleMethod.stdExp (-α * ν) * (scaledFejerKernel τ α : ℂ)) := by
      simp only [fracExpSum_def]; fun_prop
    exact h1.norm
  calc ∫ α in minorArcs θ P, ‖(∏ i : Fin s, fracExpSum θ P (lam i * α)) *
          CircleMethod.stdExp (-α * ν) * (scaledFejerKernel τ α : ℂ)‖
      ≤ ∫ α in minorArcs θ P, τ * ‖∏ i : Fin s, fracExpSum θ P (lam i * α)‖ := by
        refine setIntegral_mono_on (hcont_int.integrableOn_Icc.mono_set hm_sub)
          ((hcont_base.const_mul τ).integrableOn_Icc.mono_set hm_sub) hm_meas fun α _ ↦ ?_
        rw [norm_mul, norm_mul, CircleMethod.norm_stdExp, mul_one, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (scaledFejerKernel_nonneg hτ.le α), mul_comm]
        exact mul_le_mul_of_nonneg_right (scaledFejerKernel_le hτ.le α) (norm_nonneg _)
    _ = τ * ∫ α in minorArcs θ P, ‖∏ i : Fin s, fracExpSum θ P (lam i * α)‖ :=
        integral_const_mul _ _
    _ ≤ τ * (C₀ * P ^ ((s : ℝ) - θ - δ)) := mul_le_mul_of_nonneg_left (hbd hP) hτ.le
    _ = τ * C₀ * P ^ ((s : ℝ) - θ - δ) := by ring

/-- $o(P^{s - \theta})$ limit form of **Lemma 4.3** (`\label{lemma2.4.3}`) for both
`freemanLowerKernel` and `freemanUpperKernel` (both absolute and signed integral norms). -/
theorem tendsto_minorArcs_integral_div_pow_zero {θ : ℝ} (hθ : 2 < θ)
    (hθ_nint : ∀ n : ℤ, θ ≠ (n : ℝ)) {s h : ℕ} (hh : 1 ≤ h)
    (hs : (⌊2 * θ⌋₊ + 1) * (⌊2 * θ⌋₊ + 2) + 1 ≤ s)
    {lam : Fin s → ℝ} (hlam : ∀ i, lam i ≠ 0) {τ : ℝ} (hτ : 0 < τ) (L : ℝ) :
    Filter.Tendsto (fun P : ℝ ↦ (∫ α in minorArcs θ P,
      ‖(∏ i : Fin s, fracExpSum θ P (lam i * α)) * CircleMethod.stdExp (-α * L) *
        (freemanLowerKernel h τ P α : ℂ)‖) / P ^ ((s : ℝ) - θ)) Filter.atTop (𝓝 0) ∧
    Filter.Tendsto (fun P : ℝ ↦ (∫ α in minorArcs θ P,
      ‖(∏ i : Fin s, fracExpSum θ P (lam i * α)) * CircleMethod.stdExp (-α * L) *
        (freemanUpperKernel h τ P α : ℂ)‖) / P ^ ((s : ℝ) - θ)) Filter.atTop (𝓝 0) ∧
    Filter.Tendsto (fun P : ℝ ↦ ‖∫ α in minorArcs θ P,
      (∏ i : Fin s, fracExpSum θ P (lam i * α)) * CircleMethod.stdExp (-α * L) *
        (freemanLowerKernel h τ P α : ℂ)‖ / P ^ ((s : ℝ) - θ)) Filter.atTop (𝓝 0) ∧
    Filter.Tendsto (fun P : ℝ ↦ ‖∫ α in minorArcs θ P,
      (∏ i : Fin s, fracExpSum θ P (lam i * α)) * CircleMethod.stdExp (-α * L) *
        (freemanUpperKernel h τ P α : ℂ)‖ / P ^ ((s : ℝ) - θ)) Filter.atTop (𝓝 0) := by
  obtain ⟨δ, _, _, hδ, _, _, hbd⟩ :=
    norm_setIntegral_minorArcs_stdExp_le hθ hθ_nint hh hs hlam hτ
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact tendsto_div_pow_zero_of_power_saving hδ fun {P} hP ↦
      ⟨setIntegral_nonneg (measurableSet_minorArcs θ P) fun _ _ ↦ norm_nonneg _, (hbd L hP).1⟩
  · exact tendsto_div_pow_zero_of_power_saving hδ fun {P} hP ↦
      ⟨setIntegral_nonneg (measurableSet_minorArcs θ P) fun _ _ ↦ norm_nonneg _, (hbd L hP).2⟩
  · exact tendsto_div_pow_zero_of_power_saving hδ fun hP ↦
      ⟨norm_nonneg _, (norm_integral_le_integral_norm _).trans (hbd L hP).1⟩
  · exact tendsto_div_pow_zero_of_power_saving hδ fun hP ↦
      ⟨norm_nonneg _, (norm_integral_le_integral_norm _).trans (hbd L hP).2⟩

/-- $o(P^{s - \theta})$ limit form of **Lemma 4.3** for `scaledFejerKernel τ` with optional
phase `CircleMethod.stdExp (-α * ν)`. -/
theorem tendsto_minorArcs_fejer_integral_div_pow_zero {θ : ℝ} (hθ : 2 < θ)
    (hθ_nint : ∀ n : ℤ, θ ≠ (n : ℝ)) {s : ℕ}
    (hs : (⌊2 * θ⌋₊ + 1) * (⌊2 * θ⌋₊ + 2) + 1 ≤ s)
    {lam : Fin s → ℝ} (hlam : ∀ i, lam i ≠ 0) {τ : ℝ} (hτ : 0 < τ) (ν : ℝ) :
    Filter.Tendsto (fun P : ℝ ↦ (∫ α in minorArcs θ P,
      ‖(∏ i : Fin s, fracExpSum θ P (lam i * α)) * CircleMethod.stdExp (-α * ν) *
        (scaledFejerKernel τ α : ℂ)‖) / P ^ ((s : ℝ) - θ)) Filter.atTop (𝓝 0) ∧
    Filter.Tendsto (fun P : ℝ ↦ ‖∫ α in minorArcs θ P,
      (∏ i : Fin s, fracExpSum θ P (lam i * α)) * CircleMethod.stdExp (-α * ν) *
        (scaledFejerKernel τ α : ℂ)‖ / P ^ ((s : ℝ) - θ)) Filter.atTop (𝓝 0) := by
  obtain ⟨δ, _, hδ, _, hbd⟩ := norm_setIntegral_minorArcs_fejer_le hθ hθ_nint hs hlam hτ
  refine ⟨?_, ?_⟩
  · exact tendsto_div_pow_zero_of_power_saving hδ (P₀ := 1) fun {P} hP ↦
      ⟨setIntegral_nonneg (measurableSet_minorArcs θ P) fun _ _ ↦ norm_nonneg _, hbd ν hP⟩
  · exact tendsto_div_pow_zero_of_power_saving hδ (P₀ := 1) fun hP ↦
      ⟨norm_nonneg _, (norm_integral_le_integral_norm _).trans (hbd ν hP)⟩

end Papers.arxiv_2107_14536
