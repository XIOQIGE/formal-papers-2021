module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaodong Wang, Fushing Hsieh, "An Encoding
   Approach for Stable Change Point Detection", arXiv:2105.05341 (v1),
   https://arxiv.org/abs/2105.05341. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_05341.MultiChangeApprox
public import Papers.arxiv_2105_05341.MultiChangeBounds
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.Independence.CesaroStrongLaw.TriangularArray
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multiple Change-Point Consistency for Multivariate Bernoulli Encoding

This module formalizes Theorem 2 (Multiple Change-Point Consistency, Section 3.4) of Wang and
Hsieh (2021), *An Encoding Approach for Stable Change Point Detection* (`arXiv:2105.05341v1`), in
Lean with standard Lean axioms.

## Main declarations

- `Papers.arxiv_2105_05341.multi_change_point_consistency`: convergence in probability of the
  normalized multi-cut within-group variance minimizer `\hat{\tau}(N) / N` to `\gamma^*` as
  `N \to \infty` when `k \ge 1` change points have nonempty detecting sets `C_i` matching the
  coordinate jumps and consistent per-sequence estimators `\hat{\tau}_i^{(j)}`.

## Source correspondence

From `main.tex` (`arXiv:2105.05341v1`), Section 3.4:
- Theorem 2 (lines 334–340): `multi_change_point_consistency`.

## Formalization notes

- **Theorem 2 (`main.tex`, lines 334–340; proof lines 342–367)**: The printed statement defines
  `C_i = {j : \hat{\tau}_i^{(j)} / N \to \gamma_i^*}` with `|C_i| \ge 1` without explicitly
  requiring that consecutive segment distributions differ in some channel
  (`∃ j, p_{i-1}^{(j)} ≠ p_i^{(j)}`, cf. `main.tex:210`) and that jumping channels are included in
  `C_i` (`p_{i-1}^{(j)} ≠ p_i^{(j)} → j ∈ C_i`, unlike Theorem 1 at `main.tex:257–258`). Without
  `p_{i-1}^{(j)} ≠ p_i^{(j)} → j ∈ C_i`, the literal statement does not hold
  (`multi_change_point_consistency_literal_false` in `MultiChangeCounterexample.lean`).
  `multi_change_point_consistency` formalizes the sharp repair with `hp_jump` and `hC_jump`.
-/

public section

open Filter Finset Function MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Set
open scoped BigOperators Topology

namespace Papers.arxiv_2105_05341

private lemma sum_Ioc_eq_sum_range_multi {α : Type*} [AddCommMonoid α] (f : ℕ → α) {a b : ℕ}
    (hab : a ≤ b) :
    (∑ t ∈ Finset.Ioc a b, f t) = ∑ i ∈ Finset.range (b - a), f (a + i + 1) := by
  induction b with
  | zero =>
      have ha : a = 0 := by omega
      subst ha; simp
  | succ b ih =>
      by_cases hab' : a ≤ b
      · rw [Finset.sum_Ioc_succ_top hab', ih hab', show b + 1 - a = (b - a) + 1 by omega,
          Finset.sum_range_succ, show a + (b - a) + 1 = b + 1 by omega]
      · have ha : a = b + 1 := by omega
        subst ha; simp

private lemma measurable_maxChangePointError {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} (hk : 1 ≤ k)
    (τ : Ω → Fin k → ℕ) (hτ : Measurable τ) (N : ℕ) (γStar : Fin (k + 2) → ℝ) :
    Measurable (fun ω ↦ maxChangePointError hk (τ ω) N γStar) := by
  simp_rw [maxChangePointError_def]
  have hcoord : ∀ i : Fin k,
      Measurable (fun ω ↦ |(τ ω i : ℝ) / (N : ℝ) - γStar i.succ.castSucc|) := fun i ↦
    continuous_abs.measurable.comp
      (((measurable_from_top.comp ((measurable_pi_apply i).comp hτ)).div_const _).sub_const _)
  have hsup := Finset.measurable_sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ fun i _ ↦ hcoord i
  convert hsup using 1
  ext ω
  exact (Finset.sup'_apply (H := ⟨⟨0, hk⟩, Finset.mem_univ _⟩)
    (f := fun i ω ↦ |(τ ω i : ℝ) / (N : ℝ) - γStar i.succ.castSucc|) (b := ω)).symm

private lemma tendsto_measureReal_ge_zero_of_lt_one_multi {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {f : ℕ → Ω → ℝ}
    (hf : ∀ N, Measurable (f N))
    (hlim : ∀ δ > 0, Tendsto (fun N ↦ P.real {ω | f N ω < δ}) atTop (𝓝 1)) :
    ∀ δ > 0, Tendsto (fun N ↦ P.real {ω | δ ≤ f N ω}) atTop (𝓝 0) := by
  intro δ hδ
  have hcompl : ∀ N, P.real {ω | δ ≤ f N ω} = 1 - P.real {ω | f N ω < δ} := fun N ↦ by
    have hset : {ω | δ ≤ f N ω} = {ω | f N ω < δ}ᶜ := by ext ω; simp
    have hmeas : MeasurableSet {ω | f N ω < δ} := hf N measurableSet_Iio
    rw [hset, measureReal_compl hmeas]; simp [Measure.real_def]
  simp_rw [hcompl]; simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hlim δ hδ)

private lemma tendsto_natCast_add_one_sq_mul_exp_neg {b : ℝ} (hb : 0 < b) :
    Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1) ^ 2 * Real.exp (-b * (N : ℝ))) atTop (𝓝 0) := by
  have h0 : Tendsto (fun x : ℝ ↦ x ^ (2 : ℝ) * Real.exp (-b * x)) atTop (𝓝 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 b hb
  have hcomp : Tendsto (fun N : ℕ ↦
      ((N : ℝ) + 1) ^ (2 : ℝ) * Real.exp (-b * ((N : ℝ) + 1))) atTop (𝓝 0) :=
    h0.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have heq : (fun N : ℕ ↦ ((N : ℝ) + 1) ^ 2 * Real.exp (-b * (N : ℝ))) =
      fun N : ℕ ↦ Real.exp b * (((N : ℝ) + 1) ^ (2 : ℝ) * Real.exp (-b * ((N : ℝ) + 1))) := by
    ext N
    rw [← Real.rpow_two ((N : ℝ) + 1)]
    have hexp : Real.exp (-b * (N : ℝ)) = Real.exp b * Real.exp (-b * ((N : ℝ) + 1)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]; ring
  rw [heq]
  simpa using hcomp.const_mul (Real.exp b)

private lemma exists_unique_seg_of_mem_Ioc {k N : ℕ} (τStar : Fin (k + 2) → ℕ)
    (hτStar_zero : τStar 0 = 0) (hτStar_last : τStar (Fin.last (k + 1)) = N)
    {s : ℕ} (hs : 0 < s) (hsN : s ≤ N) :
    ∃ m : Fin (k + 1), s ∈ Finset.Ioc (τStar m.castSucc) (τStar m.succ) := by
  let S : Finset (Fin (k + 2)) := Finset.univ.filter fun i ↦ s ≤ τStar i
  have hS_ne : S.Nonempty := ⟨Fin.last (k + 1), Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hτStar_last ▸ hsN⟩⟩
  set j := S.min' hS_ne
  have hj_mem : s ≤ τStar j := (Finset.mem_filter.mp (S.min'_mem hS_ne)).2
  rcases eq_or_ne j 0 with hj0 | hj0
  · exfalso; rw [hj0, hτStar_zero] at hj_mem; omega
  · have hj_pos : 0 < j.1 := Fin.pos_iff_ne_zero.mpr hj0
    let m : Fin (k + 1) := ⟨j.1 - 1, by have := j.isLt; omega⟩
    have hm_succ : m.succ = j := Fin.ext (by simp [m]; omega)
    have hm_lt : m.castSucc < j := Fin.lt_def.mpr (by change m.1 < j.1; dsimp [m]; omega)
    have hm_not : ¬ (s ≤ τStar m.castSucc) := fun hle ↦
      not_lt_of_ge (S.min'_le m.castSucc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)) hm_lt
    exact ⟨m, Finset.mem_Ioc.mpr ⟨by omega, hm_succ ▸ hj_mem⟩⟩

private lemma seg_unique_of_mem_Ioc {k : ℕ} {τStar : Fin (k + 2) → ℕ}
    (hτStar_mono : StrictMono τStar)
    {s : ℕ} {m₁ m₂ : Fin (k + 1)}
    (h1 : s ∈ Finset.Ioc (τStar m₁.castSucc) (τStar m₁.succ))
    (h2 : s ∈ Finset.Ioc (τStar m₂.castSucc) (τStar m₂.succ)) : m₁ = m₂ := by
  rw [Finset.mem_Ioc] at h1 h2
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : τStar m₁.succ ≤ τStar m₂.castSucc :=
      hτStar_mono.monotone (Fin.le_def.mpr (by simpa using Fin.lt_def.mp hlt))
    omega
  · have hle : τStar m₂.succ ≤ τStar m₁.castSucc :=
      hτStar_mono.monotone (Fin.le_def.mpr (by simpa using Fin.lt_def.mp hgt))
    omega

/-- **Theorem 2 (Multiple Change-Point Consistency)**: Suppose `k ≥ 1`, true normalized change
points `0 = γStar 0 < γStar 1 < ... < γStar k < γStar (k + 1) = 1` satisfy
`τStar N i / N → γStar i`, and `{E N j t}_{t=1}^N` are independent `{0, 1}` Bernoulli random
variables with piecewise-constant means `p j m` on `(τStar N m, τStar N (m + 1)]`. Let `C i` be
the nonempty set of encoded sequences exhibiting a jump at change point `i`, and suppose the
per-sequence estimators `τHatSeq N j i` satisfy `τHatSeq N j i / N → γStar (i + 1)` in
probability for all `j ∈ C i`. Then any measurable ordered minimizer `τHat N` of
`multiCutVariance` converges to `γStar` in probability (`maxChangePointError hk (τHat N) N γStar
→ 0` in probability as `N → ∞`). -/
theorem multi_change_point_consistency {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {V k : ℕ} (hk : 1 ≤ k)
    (γStar : Fin (k + 2) → ℝ) (hγ_zero : γStar 0 = 0)
    (hγ_one : γStar (Fin.last (k + 1)) = 1) (hγ_mono : StrictMono γStar)
    (τStar : ℕ → Fin (k + 2) → ℕ)
    (hτStar_zero : ∀ N, τStar N 0 = 0)
    (hτStar_last : ∀ N, τStar N (Fin.last (k + 1)) = N)
    (hτStar_mono : ∀ N, k + 1 ≤ N → StrictMono (τStar N))
    (hτStar_lim : ∀ i : Fin (k + 2),
      Tendsto (fun N ↦ (τStar N i : ℝ) / (N : ℝ)) atTop (𝓝 (γStar i)))
    (p : Fin V → Fin (k + 1) → ℝ)
    (hp_jump : ∀ i : Fin k, ∃ j : Fin V, p j i.castSucc ≠ p j i.succ)
    (C : Fin k → Finset (Fin V)) (hC_ne : ∀ i : Fin k, (C i).Nonempty)
    (hC_jump : ∀ (i : Fin k) (j : Fin V), p j i.castSucc ≠ p j i.succ → j ∈ C i)
    (E : ℕ → Fin V → ℕ → Ω → ℕ) (hE_meas : ∀ N j t, Measurable (E N j t))
    (hE_bin : ∀ N j t ω, E N j t ω = 0 ∨ E N j t ω = 1)
    (hE_indep : ∀ N j, ProbabilityTheory.iIndepFun
      (fun t : Fin N ↦ fun ω ↦ (E N j (t.1 + 1) ω : ℝ)) P)
    (hE_mean : ∀ N, k + 1 ≤ N → ∀ (m : Fin (k + 1)) (j : Fin V) (t : ℕ),
      τStar N m.castSucc < t → t ≤ τStar N m.succ → ∫ ω, (E N j t ω : ℝ) ∂P = p j m)
    (τHatSeq : ℕ → Fin V → Fin k → Ω → ℕ)
    (hτHatSeq_meas : ∀ N j i, Measurable (τHatSeq N j i))
    (hτHatSeq_lim : ∀ (i : Fin k) (j : Fin V), j ∈ C i → ∀ δ > 0, Tendsto
      (fun N ↦ P.real {ω | |(τHatSeq N j i ω : ℝ) / (N : ℝ) - γStar i.succ.castSucc| < δ})
      atTop (𝓝 1))
    (τHat : ℕ → Ω → Fin k → ℕ) (hτHat_meas : ∀ N, Measurable (τHat N))
    (hτHat_ord : ∀ N ω, k + 1 ≤ N → IsOrderedCuts N k (τHat N ω))
    (hτHat_min : ∀ N ω (τ : Fin k → ℕ), k + 1 ≤ N → IsOrderedCuts N k τ →
      multiCutVariance (fun j t ↦ E N j t ω) C (fun j i ↦ τHatSeq N j i ω) N (τHat N ω) ≤
        multiCutVariance (fun j t ↦ E N j t ω) C (fun j i ↦ τHatSeq N j i ω) N τ) :
    ∀ ε > 0, Tendsto
      (fun N ↦ P.real {ω | maxChangePointError hk (τHat N ω) N γStar < ε}) atTop (𝓝 1) := by
  classical
  intro ε hε
  obtain ⟨j₀, _⟩ := hC_ne ⟨0, hk⟩
  have hV_pos : 0 < V := Nat.zero_lt_of_lt j₀.isLt
  have hp_Icc : ∀ j m, p j m ∈ Set.Icc (0 : ℝ) 1 := fun j m ↦ by
    have hlt := hτStar_mono (k + 1) le_rfl (Fin.castSucc_lt_succ (i := m))
    have hm_eq : p j m = ∫ ω, (E (k + 1) j (τStar (k + 1) m.succ) ω : ℝ) ∂P :=
      (hE_mean (k + 1) le_rfl m j (τStar (k + 1) m.succ) hlt le_rfl).symm
    rw [hm_eq]
    have h0 : ∀ ω, (0 : ℝ) ≤ (E (k + 1) j (τStar (k + 1) m.succ) ω : ℝ) := fun ω ↦
      Nat.cast_nonneg _
    have h1 : ∀ ω, (E (k + 1) j (τStar (k + 1) m.succ) ω : ℝ) ≤ 1 := fun ω ↦ by
      rcases hE_bin (k + 1) j (τStar (k + 1) m.succ) ω with h | h <;> simp [h]
    have hint_le : ∫ ω, (E (k + 1) j (τStar (k + 1) m.succ) ω : ℝ) ∂P ≤
        ∫ _ω : Ω, (1 : ℝ) ∂P :=
      integral_mono_of_nonneg (Eventually.of_forall h0) (integrable_const 1)
        (Eventually.of_forall h1)
    exact ⟨integral_nonneg h0, by simpa using hint_le⟩
  set gMin : ℝ := minGap γStar
  have hgMin_pos : 0 < gMin := minGap_pos hγ_mono
  set ε' : ℝ := min ε (gMin / 3)
  have hε'_pos : 0 < ε' := lt_min hε (by positivity)
  have hε'_le : ε' ≤ gMin / 3 := min_le_right _ _
  set jMin : ℝ := minJumpSq p C hk hC_ne
  have hjMin_pos : 0 < jMin := minJumpSq_pos hk hC_ne fun i ↦ by
    obtain ⟨j, hj_ne⟩ := hp_jump i
    exact ⟨j, hC_jump i j hj_ne, hj_ne⟩
  set c_thresh : ℝ := (ε' / 32) * jMin
  have hc_thresh : 0 < c_thresh := by positivity
  set K : ℝ := ((k + 1 : ℕ) : ℝ) * (V : ℝ)
  have hK_pos : 0 < K := by positivity
  set δ₀ : ℝ := min 1 (min (jMin / 16) (c_thresh / (4 * K)))
  have hδ₀_pos : 0 < δ₀ := lt_min one_pos (lt_min (by positivity) (by positivity))
  have hδ₀_le_one : δ₀ ≤ 1 := min_le_left _ _
  have hδ₀_sq : 16 * δ₀ ^ 2 ≤ jMin := by
    have h1 : δ₀ ^ 2 ≤ δ₀ := by nlinarith
    have h2 : δ₀ ≤ jMin / 16 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hδ₀_K : K * δ₀ ^ 2 ≤ c_thresh / 4 := by
    have h1 : δ₀ ^ 2 ≤ δ₀ := by nlinarith
    have h2 : δ₀ ≤ c_thresh / (4 * K) := (min_le_right _ _).trans (min_le_right _ _)
    calc K * δ₀ ^ 2 ≤ K * δ₀ := mul_le_mul_of_nonneg_left h1 hK_pos.le
      _ ≤ K * (c_thresh / (4 * K)) := mul_le_mul_of_nonneg_left h2 hK_pos.le
      _ = c_thresh / 4 := by field_simp [hK_pos.ne']
  set δ_emp : ℝ := δ₀ / 2
  have hδ_emp_pos : 0 < δ_emp := half_pos hδ₀_pos
  set c_L : ℝ := gMin / 4
  have hc_L_pos : 0 < c_L := by positivity
  set r_target : ℝ := min (δ₀ / 2) (c_thresh / (4 * K))
  have hr_target_pos : 0 < r_target := lt_min (by positivity) (by positivity)
  set c_M : ℝ := min (ε' / 8) ((c_L / 4) * r_target)
  have hc_M_pos : 0 < c_M := lt_min (by positivity) (by positivity)
  let L_min : ℕ → ℕ := fun N ↦ Nat.floor (c_L * (N : ℝ))
  let M_seq : ℕ → ℕ := fun N ↦ Nat.floor (c_M * (N : ℝ))
  let pTrue : ℕ → Fin V → ℕ → ℝ := fun N j s ↦
    if h : ∃ m : Fin (k + 1), s ∈ Finset.Ioc (τStar N m.castSucc) (τStar N m.succ) then
      p j h.choose
    else 0
  have hpTrue_eq : ∀ N, k + 1 ≤ N → ∀ (j : Fin V) (m : Fin (k + 1)) (s : ℕ),
      s ∈ Finset.Ioc (τStar N m.castSucc) (τStar N m.succ) → pTrue N j s = p j m := by
    intro N hN j m s hs
    dsimp only [pTrue]
    have hex : ∃ m' : Fin (k + 1), s ∈ Finset.Ioc (τStar N m'.castSucc) (τStar N m'.succ) :=
      ⟨m, hs⟩
    simp only [hex, ↓reduceDIte]
    congr 1
    exact seg_unique_of_mem_Ioc (hτStar_mono N hN) hex.choose_spec hs
  let bad_cuts : ℕ → Set Ω := fun N ↦
    ⋃ i : Fin k, ⋃ j ∈ C i,
      {ω | c_M / 2 ≤ |(τHatSeq N j i ω : ℝ) / (N : ℝ) - γStar i.succ.castSucc|}
  have hbad_cuts_lim : Tendsto (fun N ↦ P.real (bad_cuts N)) atTop (𝓝 0) := by
    have hterm : ∀ (i : Fin k) (j : Fin V), j ∈ C i →
        Tendsto (fun N ↦
          P.real {ω | c_M / 2 ≤ |(τHatSeq N j i ω : ℝ) / (N : ℝ) - γStar i.succ.castSucc|})
          atTop (𝓝 0) := fun i j hj ↦
      tendsto_measureReal_ge_zero_of_lt_one_multi P
        (fun N ↦ continuous_abs.measurable.comp
          (((measurable_from_top.comp (hτHatSeq_meas N j i)).div_const _).sub_const _))
        (hτHatSeq_lim i j hj) (c_M / 2) (by positivity)
    have hsum_i : ∀ i : Fin k, Tendsto (fun N ↦ ∑ j ∈ C i,
        P.real {ω | c_M / 2 ≤ |(τHatSeq N j i ω : ℝ) / (N : ℝ) - γStar i.succ.castSucc|})
        atTop (𝓝 0) := fun i ↦ by
      have hgen : ∀ s : Finset (Fin V), (∀ j ∈ s, j ∈ C i) →
          Tendsto (fun N ↦ ∑ j ∈ s,
            P.real {ω | c_M / 2 ≤ |(τHatSeq N j i ω : ℝ) / (N : ℝ) - γStar i.succ.castSucc|})
            atTop (𝓝 0) := by
        intro s hs
        induction s using Finset.induction_on with
        | empty => simp
        | @insert j s hj ih =>
            simp only [Finset.sum_insert hj]
            simpa using (hterm i j (hs j (Finset.mem_insert_self j s))).add
              (ih fun j' hj' ↦ hs j' (Finset.mem_insert_of_mem hj'))
      exact hgen (C i) fun j hj ↦ hj
    have hsum_all : Tendsto (fun N ↦ ∑ i : Fin k, ∑ j ∈ C i,
        P.real {ω | c_M / 2 ≤ |(τHatSeq N j i ω : ℝ) / (N : ℝ) - γStar i.succ.castSucc|})
        atTop (𝓝 0) := by
      have hgen : ∀ s : Finset (Fin k),
          Tendsto (fun N ↦ ∑ i ∈ s, ∑ j ∈ C i,
            P.real {ω | c_M / 2 ≤ |(τHatSeq N j i ω : ℝ) / (N : ℝ) - γStar i.succ.castSucc|})
            atTop (𝓝 0) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert i s hi ih =>
            simp only [Finset.sum_insert hi]
            simpa using (hsum_i i).add ih
      exact hgen Finset.univ
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_all
      (fun _ ↦ measureReal_nonneg) fun N ↦ ?_
    have huniv_eq : bad_cuts N = ⋃ i ∈ (Finset.univ : Finset (Fin k)), ⋃ j ∈ C i,
        {ω | c_M / 2 ≤ |(τHatSeq N j i ω : ℝ) / (N : ℝ) - γStar i.succ.castSucc|} := by
      dsimp only [bad_cuts]; simp
    rw [huniv_eq]
    refine (measureReal_biUnion_finset_le (μ := P) (Finset.univ : Finset (Fin k))
      (fun i ↦ ⋃ j ∈ C i,
        {ω | c_M / 2 ≤ |(τHatSeq N j i ω : ℝ) / (N : ℝ) - γStar i.succ.castSucc|})).trans ?_
    exact Finset.sum_le_sum fun i _ ↦ measureReal_biUnion_finset_le (μ := P) (C i) _
  let pairs : ℕ → Finset (ℕ × ℕ) := fun N ↦
    ((Finset.range (N + 1)) ×ˢ (Finset.range (N + 1))).filter
      (fun ab ↦ ab.1 < ab.2 ∧ L_min N ≤ ab.2 - ab.1)
  let bad_emp : ℕ → Set Ω := fun N ↦
    ⋃ j : Fin V, ⋃ ab ∈ pairs N,
      {ω | δ_emp ≤ |((ab.2 - ab.1 : ℕ) : ℝ)⁻¹ * ∑ s ∈ Finset.Ioc ab.1 ab.2,
        ((if E N j s ω = 1 then (1 : ℝ) else 0) - pTrue N j s)|}
  have hbad_emp_lim : Tendsto (fun N ↦ P.real (bad_emp N)) atTop (𝓝 0) := by
    let b_exp : ℝ := 2 * δ_emp ^ 2 * c_L
    have hb_exp_pos : 0 < b_exp := by positivity
    have hbound_lim : Tendsto (fun N : ℕ ↦ (V : ℝ) * (2 * Real.exp (2 * δ_emp ^ 2)) *
        (((N : ℝ) + 1) ^ 2 * Real.exp (-b_exp * (N : ℝ)))) atTop (𝓝 0) := by
      simpa using (tendsto_natCast_add_one_sq_mul_exp_neg hb_exp_pos).const_mul
        ((V : ℝ) * (2 * Real.exp (2 * δ_emp ^ 2)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_lim
      (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      ((eventually_ge_atTop (k + 1)).mono fun N hN ↦ ?_)
    have hpair_prob : ∀ j : Fin V, ∀ ab ∈ pairs N,
        P.real {ω | δ_emp ≤ |((ab.2 - ab.1 : ℕ) : ℝ)⁻¹ * ∑ s ∈ Finset.Ioc ab.1 ab.2,
          ((if E N j s ω = 1 then (1 : ℝ) else 0) - pTrue N j s)|} ≤
          2 * Real.exp (-2 * δ_emp ^ 2 * (L_min N : ℝ)) := by
      intro j ab hab
      simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab
      rcases hab with ⟨⟨_, hb_lt⟩, hab_lt, hlen_ge⟩
      have hb_le : ab.2 ≤ N := Nat.lt_succ_iff.mp hb_lt
      let len : ℕ := ab.2 - ab.1
      have hlen_pos : 0 < len := Nat.sub_pos_of_lt hab_lt
      let X : ℕ → ℕ → Ω → ℝ := fun _ i ω ↦ (E N j (ab.1 + i + 1) ω : ℝ)
      have hmeas : ∀ i < len, AEMeasurable (X 0 i) P := fun i _ ↦
        (measurable_from_top.comp (hE_meas N j (ab.1 + i + 1))).aemeasurable
      have hbdd : ∀ i < len, ∀ᵐ ω ∂P, X 0 i ω ∈ Set.Icc (0 : ℝ) 1 := fun i _ ↦
        Eventually.of_forall fun ω ↦ by
          rcases hE_bin N j (ab.1 + i + 1) ω with h | h <;> simp [X, h]
      have hindep : iIndepFun ((Finset.range len).restrict (X 0)) P := by
        let ι : ↥(Finset.range len) → Fin N := fun i ↦
          ⟨ab.1 + i.1, by have hi := Finset.mem_range.mp i.2; dsimp [len] at hi; omega⟩
        exact (hE_indep N j).precomp (g := ι) fun i₁ i₂ h ↦ by
          ext; dsimp [ι] at h; have := Fin.mk.inj h; omega
      have hhoeff := measureReal_abs_rowAvg_sub_ge_le_of_mem_Icc
        (k := fun _ ↦ len) (a := 0) (b := 1)
        zero_lt_one hδ_emp_pos.le hlen_pos hmeas hbdd hindep
      have hrow_eq : ∀ ω, rowAvg (fun _ ↦ len) X 0 ω -
          (len : ℝ)⁻¹ * ∑ i ∈ Finset.range len, ∫ ω', X 0 i ω' ∂P =
          ((ab.2 - ab.1 : ℕ) : ℝ)⁻¹ * ∑ s ∈ Finset.Ioc ab.1 ab.2,
            ((if E N j s ω = 1 then (1 : ℝ) else 0) - pTrue N j s) := fun ω ↦ by
        rw [rowAvg_real_eq, Finset.sum_sub_distrib, mul_sub]
        congr 1
        · rw [sum_Ioc_eq_sum_range_multi _ hab_lt.le]; congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rcases hE_bin N j (ab.1 + i + 1) ω with h | h <;> simp [X, h]
        · rw [sum_Ioc_eq_sum_range_multi _ hab_lt.le]; congr 1
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hi' := Finset.mem_range.mp hi
          have hs_pos : 0 < ab.1 + i + 1 := by omega
          have hs_le : ab.1 + i + 1 ≤ N := by omega
          obtain ⟨m, hm_mem⟩ := exists_unique_seg_of_mem_Ioc (τStar N) (hτStar_zero N)
            (hτStar_last N) hs_pos hs_le
          rw [hpTrue_eq N hN j m _ hm_mem]
          rw [Finset.mem_Ioc] at hm_mem
          exact hE_mean N hN m j _ hm_mem.1 hm_mem.2
      have hhoeff' : P.real {ω | δ_emp ≤ |((ab.2 - ab.1 : ℕ) : ℝ)⁻¹ * ∑ s ∈ Finset.Ioc ab.1 ab.2,
          ((if E N j s ω = 1 then (1 : ℝ) else 0) - pTrue N j s)|} ≤
          2 * Real.exp (-2 * δ_emp ^ 2 * (len : ℝ) / ((1 : ℝ) - (0 : ℝ)) ^ 2) := by
        simpa only [hrow_eq] using hhoeff
      refine hhoeff'.trans ?_
      rw [sub_zero, one_pow, div_one]
      have hlen_cast : (L_min N : ℝ) ≤ (len : ℝ) := Nat.cast_le.mpr hlen_ge
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg δ_emp])) (by positivity)
    have hexp_le : Real.exp (-2 * δ_emp ^ 2 * (L_min N : ℝ)) ≤
        Real.exp (2 * δ_emp ^ 2) * Real.exp (-b_exp * (N : ℝ)) := by
      have hfl := Nat.lt_floor_add_one (c_L * (N : ℝ))
      have harg : -2 * δ_emp ^ 2 * (L_min N : ℝ) ≤ 2 * δ_emp ^ 2 + (-b_exp * (N : ℝ)) := by
        dsimp only [L_min, b_exp]
        nlinarith
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr harg
    have hcard_pairs : ((pairs N).card : ℝ) ≤ ((N : ℝ) + 1) ^ 2 := by
      have hsub : pairs N ⊆ (Finset.range (N + 1)) ×ˢ (Finset.range (N + 1)) :=
        Finset.filter_subset _ _
      have hc : (pairs N).card ≤ (N + 1) ^ 2 := by
        refine (Finset.card_le_card hsub).trans_eq ?_
        rw [Finset.card_product, Finset.card_range, sq]
      exact_mod_cast hc
    have hbad_emp_eq : bad_emp N = ⋃ j ∈ (Finset.univ : Finset (Fin V)), ⋃ ab ∈ pairs N,
        {ω | δ_emp ≤ |((ab.2 - ab.1 : ℕ) : ℝ)⁻¹ * ∑ s ∈ Finset.Ioc ab.1 ab.2,
          ((if E N j s ω = 1 then (1 : ℝ) else 0) - pTrue N j s)|} := by
      dsimp only [bad_emp]; simp
    rw [hbad_emp_eq]
    calc P.real (⋃ j ∈ (Finset.univ : Finset (Fin V)), ⋃ ab ∈ pairs N,
          {ω | δ_emp ≤ |((ab.2 - ab.1 : ℕ) : ℝ)⁻¹ * ∑ s ∈ Finset.Ioc ab.1 ab.2,
            ((if E N j s ω = 1 then (1 : ℝ) else 0) - pTrue N j s)|})
        ≤ ∑ j ∈ (Finset.univ : Finset (Fin V)), P.real (⋃ ab ∈ pairs N,
            {ω | δ_emp ≤ |((ab.2 - ab.1 : ℕ) : ℝ)⁻¹ * ∑ s ∈ Finset.Ioc ab.1 ab.2,
              ((if E N j s ω = 1 then (1 : ℝ) else 0) - pTrue N j s)|}) :=
            measureReal_biUnion_finset_le (μ := P) Finset.univ _
      _ ≤ ∑ j : Fin V, ∑ ab ∈ pairs N,
            P.real {ω | δ_emp ≤ |((ab.2 - ab.1 : ℕ) : ℝ)⁻¹ * ∑ s ∈ Finset.Ioc ab.1 ab.2,
              ((if E N j s ω = 1 then (1 : ℝ) else 0) - pTrue N j s)|} :=
            Finset.sum_le_sum fun j _ ↦ measureReal_biUnion_finset_le (μ := P) (pairs N) _
      _ ≤ ∑ _j : Fin V, ∑ _ab ∈ pairs N, (2 * Real.exp (-2 * δ_emp ^ 2 * (L_min N : ℝ))) :=
            Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun ab hab ↦ hpair_prob j ab hab
      _ = (V : ℝ) * (((pairs N).card : ℝ) * (2 * Real.exp (-2 * δ_emp ^ 2 * (L_min N : ℝ)))) := by
            simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (V : ℝ) * (((N : ℝ) + 1) ^ 2 *
            (2 * (Real.exp (2 * δ_emp ^ 2) * Real.exp (-b_exp * (N : ℝ))))) := by
            gcongr
      _ = (V : ℝ) * (2 * Real.exp (2 * δ_emp ^ 2)) *
            (((N : ℝ) + 1) ^ 2 * Real.exp (-b_exp * (N : ℝ))) := by ring
  have hev_τStar_approx : ∀ᶠ N in atTop, ∀ i : Fin (k + 2),
      |(τStar N i : ℝ) / (N : ℝ) - γStar i| ≤ min (ε' / 4) (min (c_L / 2) (c_M / 4)) := by
    have hη : 0 < min (ε' / 4) (min (c_L / 2) (c_M / 4)) :=
      lt_min (by positivity) (lt_min (by positivity) (by positivity))
    have hgen : ∀ s : Finset (Fin (k + 2)), ∀ᶠ N in atTop, ∀ i ∈ s,
        |(τStar N i : ℝ) / (N : ℝ) - γStar i| ≤ min (ε' / 4) (min (c_L / 2) (c_M / 4)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact Eventually.of_forall fun _ _ h ↦ absurd h (Finset.notMem_empty _)
      | @insert i s hi ih =>
          have hi_ev : ∀ᶠ N in atTop,
              |(τStar N i : ℝ) / (N : ℝ) - γStar i| ≤ min (ε' / 4) (min (c_L / 2) (c_M / 4)) := by
            obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (hτStar_lim i) _ hη
            exact (eventually_ge_atTop N₀).mono fun N hN ↦
              (by simpa [Real.dist_eq] using (hN₀ N hN).le)
          filter_upwards [hi_ev, ih] with N h1 h2 i' hi'
          rcases Finset.mem_insert.mp hi' with rfl | hi's
          exacts [h1, h2 i' hi's]
    filter_upwards [hgen Finset.univ] with N hN i
    exact hN i (Finset.mem_univ i)
  have hev_N : ∀ᶠ N in atTop,
      k + 1 ≤ N ∧ (4 : ℝ) ≤ ε' * (N : ℝ) ∧ (2 : ℝ) ≤ c_L * (N : ℝ) ∧ (4 : ℝ) ≤ c_M * (N : ℝ) ∧
        ∀ i : Fin (k + 2), |(τStar N i : ℝ) / (N : ℝ) - γStar i| ≤
          min (ε' / 4) (min (c_L / 2) (c_M / 4)) := by
    have htop : Tendsto (fun N : ℕ ↦ (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop (k + 1),
      tendsto_atTop.mp htop (4 / ε'),
      tendsto_atTop.mp htop (2 / c_L),
      tendsto_atTop.mp htop (4 / c_M),
      hev_τStar_approx] with N h1 h2 h3 h4 h5
    exact ⟨h1, (div_le_iff₀ hε'_pos).mp h2 |>.trans_eq (mul_comm _ _),
      (div_le_iff₀ hc_L_pos).mp h3 |>.trans_eq (mul_comm _ _),
      (div_le_iff₀ hc_M_pos).mp h4 |>.trans_eq (mul_comm _ _), h5⟩
  have hcompl_lim : Tendsto (fun N ↦ P.real {ω | ε ≤ maxChangePointError hk (τHat N ω) N γStar})
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hbad_cuts_lim.add hbad_emp_lim)
      (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      (hev_N.mono fun N ⟨hNk, hN_ε, hN_L, hN_M, hτApprox⟩ ↦ ?_)
    have hN_pos_real : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hL_pos : 0 < L_min N := Nat.floor_pos.mpr (by linarith)
    have hL_pos_real : (0 : ℝ) < (L_min N : ℝ) := Nat.cast_pos.mpr hL_pos
    have hL_ge_half : (c_L / 2) * (N : ℝ) ≤ (L_min N : ℝ) := by
      have hfl := Nat.lt_floor_add_one (c_L * (N : ℝ))
      dsimp only [L_min]; linarith
    have hL_le_all : ∀ m : Fin (k + 1),
        (L_min N : ℝ) ≤ ((τStar N m.succ - τStar N m.castSucc : ℕ) : ℝ) := by
      intro m
      have hlt := hτStar_mono N hNk (Fin.castSucc_lt_succ (i := m))
      have hgap_m : gMin ≤ γStar m.succ - γStar m.castSucc := minGap_le γStar m
      have h1 := abs_le.mp ((hτApprox m.succ).trans (min_le_right _ _ |>.trans (min_le_left _ _)))
      have h2 := abs_le.mp
        ((hτApprox m.castSucc).trans (min_le_right _ _ |>.trans (min_le_left _ _)))
      have hL_le_cL : (L_min N : ℝ) ≤ c_L * (N : ℝ) := Nat.floor_le (by positivity)
      rw [Nat.cast_sub hlt.le]
      have hdiv : c_L ≤ ((τStar N m.succ : ℝ) - (τStar N m.castSucc : ℝ)) / (N : ℝ) := by
        rw [sub_div]; dsimp only [c_L] at h1 h2 ⊢; linarith
      exact hL_le_cL.trans ((le_div_iff₀ hN_pos_real).mp hdiv)
    have hM_le_ε : (M_seq N : ℝ) ≤ (ε' / 8) * (N : ℝ) := by
      have h1 : (M_seq N : ℝ) ≤ c_M * (N : ℝ) := Nat.floor_le (by positivity)
      have h2 : c_M ≤ ε' / 8 := min_le_left _ _
      exact h1.trans (mul_le_mul_of_nonneg_right h2 hN_pos_real.le)
    have hM_ratio : (2 * (M_seq N : ℝ)) / (L_min N : ℝ) ≤ r_target := by
      have h1 : (M_seq N : ℝ) ≤ c_M * (N : ℝ) := Nat.floor_le (by positivity)
      have h2 : c_M ≤ (c_L / 4) * r_target := min_le_right _ _
      have hnum : 2 * (M_seq N : ℝ) ≤ ((c_L / 2) * (N : ℝ)) * r_target := by
        calc 2 * (M_seq N : ℝ) ≤ 2 * (c_M * (N : ℝ)) := by linarith
          _ ≤ 2 * (((c_L / 4) * r_target) * (N : ℝ)) := by
              gcongr
          _ = ((c_L / 2) * (N : ℝ)) * r_target := by ring
      calc (2 * (M_seq N : ℝ)) / (L_min N : ℝ)
          ≤ (((c_L / 2) * (N : ℝ)) * r_target) / ((c_L / 2) * (N : ℝ)) :=
              div_le_div₀ (by positivity) hnum (by positivity) hL_ge_half
        _ = r_target := by field_simp [hc_L_pos.ne', hN_pos_real.ne']
    have hSegLen : ∀ m : Fin (k + 1),
        L_min N + 2 * M_seq N ≤ τStar N m.succ - τStar N m.castSucc := by
      intro m
      have hlt := hτStar_mono N hNk (Fin.castSucc_lt_succ (i := m))
      have hgap_m : gMin ≤ γStar m.succ - γStar m.castSucc := minGap_le γStar m
      have h1 := abs_le.mp ((hτApprox m.succ).trans (min_le_right _ _ |>.trans (min_le_left _ _)))
      have h2 := abs_le.mp
        ((hτApprox m.castSucc).trans (min_le_right _ _ |>.trans (min_le_left _ _)))
      have hL_le : (L_min N : ℝ) ≤ (gMin / 4) * (N : ℝ) := Nat.floor_le (by positivity)
      have hcM_le_g : c_M ≤ gMin / 24 := (min_le_left _ _).trans (by linarith)
      have hM_le_g : (M_seq N : ℝ) ≤ (gMin / 24) * (N : ℝ) :=
        (Nat.floor_le (by positivity)).trans (mul_le_mul_of_nonneg_right hcM_le_g hN_pos_real.le)
      have hreal :
          ((L_min N + 2 * M_seq N : ℕ) : ℝ) ≤ ((τStar N m.succ - τStar N m.castSucc : ℕ) : ℝ) := by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hlt.le]
        have hdiv :
            (3 / 4 : ℝ) * gMin ≤ ((τStar N m.succ : ℝ) - (τStar N m.castSucc : ℝ)) / (N : ℝ) := by
          rw [sub_div]; dsimp only [c_L] at h1 h2; linarith
        have hdiff_ge := (le_div_iff₀ hN_pos_real).mp hdiv
        linarith
      exact Nat.cast_le.mp hreal
    set δ_total : ℝ := δ_emp + (2 * (M_seq N : ℝ)) / (L_min N : ℝ)
    have hδ_total_le : δ_total ≤ δ₀ := by
      have h1 : (2 * (M_seq N : ℝ)) / (L_min N : ℝ) ≤ δ₀ / 2 := hM_ratio.trans (min_le_left _ _)
      dsimp only [δ_total, δ_emp]; linarith
    have hδ_total_sq : 16 * δ_total ^ 2 ≤ jMin := by
      have hδ_nn : 0 ≤ δ_total := by positivity
      calc 16 * δ_total ^ 2 ≤ 16 * δ₀ ^ 2 := by gcongr
        _ ≤ jMin := hδ₀_sq
    have hτStar_var_lt : K * (δ_total ^ 2 + (2 * (M_seq N : ℝ)) / (L_min N : ℝ)) < c_thresh := by
      have hδ_nn : 0 ≤ δ_total := by positivity
      have h2 : (2 * (M_seq N : ℝ)) / (L_min N : ℝ) ≤ c_thresh / (4 * K) :=
        hM_ratio.trans (min_le_right _ _)
      calc K * (δ_total ^ 2 + (2 * (M_seq N : ℝ)) / (L_min N : ℝ))
          ≤ K * (δ₀ ^ 2 + c_thresh / (4 * K)) := by gcongr
        _ = K * δ₀ ^ 2 + K * (c_thresh / (4 * K)) := by ring
        _ ≤ c_thresh / 4 + c_thresh / 4 := by
            have hK2 : K * (c_thresh / (4 * K)) = c_thresh / 4 := by field_simp [hK_pos.ne']
            linarith
        _ < c_thresh := by linarith
    have hsub : {ω | ε ≤ maxChangePointError hk (τHat N ω) N γStar} ⊆
        bad_cuts N ∪ bad_emp N := by
      intro ω hω; simp only [Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
      by_contra hnot
      push Not at hnot
      rcases hnot with ⟨hno_cuts, hno_emp⟩
      have hM_bound :
          ∀ i : Fin k, seqCutMaxDev C (fun j i ↦ τHatSeq N j i ω) (τStar N) i ≤ M_seq N := by
        intro i
        rw [seqCutMaxDev_def, Finset.sup_le_iff]
        intro j hj
        have hj_not : ¬ c_M / 2 ≤ |(τHatSeq N j i ω : ℝ) / (N : ℝ) - γStar i.succ.castSucc| := by
          intro hge
          exact hno_cuts
            (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hj, hge⟩⟩⟩)
        push Not at hj_not
        have hτi := abs_le.mp
          ((hτApprox i.succ.castSucc).trans (min_le_right _ _ |>.trans (min_le_right _ _)))
        have htri : |(τHatSeq N j i ω : ℝ) / (N : ℝ) - (τStar N i.succ.castSucc : ℝ) / (N : ℝ)| <
            (3 / 4 : ℝ) * c_M := by
          have h1 := abs_sub_le ((τHatSeq N j i ω : ℝ) / (N : ℝ)) (γStar i.succ.castSucc)
            ((τStar N i.succ.castSucc : ℝ) / (N : ℝ))
          rw [abs_sub_comm (γStar i.succ.castSucc) _] at h1
          linarith [abs_le.mpr hτi]
        have hnum :
            |(τHatSeq N j i ω : ℝ) - (τStar N i.succ.castSucc : ℝ)| <
              (3 / 4 : ℝ) * c_M * (N : ℝ) := by
          rw [← sub_div, abs_div, abs_of_pos hN_pos_real, div_lt_iff₀ hN_pos_real] at htri
          exact htri
        have hM_gt : ((3 / 4 : ℝ) * c_M * (N : ℝ)) ≤ (M_seq N : ℝ) := by
          have hfl := Nat.lt_floor_add_one (c_M * (N : ℝ))
          dsimp only [M_seq]; linarith
        have hnat : ((Int.natAbs ((τHatSeq N j i ω : ℤ) - (τStar N i.succ.castSucc : ℤ)) : ℕ) : ℝ) <
            (M_seq N : ℝ) := by
          have hcast :
              ((Int.natAbs ((τHatSeq N j i ω : ℤ) - (τStar N i.succ.castSucc : ℤ)) : ℕ) : ℝ) =
              |(τHatSeq N j i ω : ℝ) - (τStar N i.succ.castSucc : ℝ)| := by
            rw [Nat.cast_natAbs]; push_cast; rfl
          linarith
        exact (Nat.cast_lt.mp hnat).le
      have hNonOverlap :
          seqCutMaxDev C (fun j i ↦ τHatSeq N j i ω) (τStar N) ⟨0, hk⟩ < τStar N ⟨1, by omega⟩ ∧
          (∀ (i : Fin k) (hi : i.1 + 1 < k),
            seqCutMaxDev C (fun j i ↦ τHatSeq N j i ω) (τStar N) i +
              seqCutMaxDev C (fun j i ↦ τHatSeq N j i ω) (τStar N) ⟨i.1 + 1, hi⟩ <
              τStar N ⟨i.1 + 2, by omega⟩ - τStar N i.succ.castSucc) ∧
          seqCutMaxDev C (fun j i ↦ τHatSeq N j i ω) (τStar N) ⟨k - 1, by omega⟩ <
            N - τStar N ⟨k, by omega⟩ := by
        refine ⟨?_, ?_, ?_⟩
        · have h0 := hSegLen 0
          have h0_eq : τStar N (0 : Fin (k + 1)).castSucc = 0 := hτStar_zero N
          have h1_eq : (0 : Fin (k + 1)).succ = ⟨1, by omega⟩ := Fin.ext rfl
          rw [h0_eq, h1_eq, Nat.sub_zero] at h0
          exact lt_of_le_of_lt (hM_bound ⟨0, hk⟩) (by omega)
        · intro i hi
          let m_i : Fin (k + 1) := ⟨i.1 + 1, by omega⟩
          have hm_cast : m_i.castSucc = i.succ.castSucc := Fin.ext rfl
          have hm_succ : m_i.succ = ⟨i.1 + 2, by omega⟩ := Fin.ext rfl
          have hm_len := hSegLen m_i
          rw [hm_cast, hm_succ] at hm_len
          have hm1 := hM_bound i
          have hm2 := hM_bound ⟨i.1 + 1, hi⟩
          omega
        · let m_last : Fin (k + 1) := Fin.last k
          have hm_cast : m_last.castSucc = ⟨k, by omega⟩ := Fin.ext (by simp [m_last])
          have hm_succ : m_last.succ = Fin.last (k + 1) := Fin.ext (by simp [m_last])
          have hm_len := hSegLen m_last
          rw [hm_cast, hm_succ, hτStar_last N] at hm_len
          exact lt_of_le_of_lt (hM_bound ⟨k - 1, by omega⟩) (by omega)
      have hEmpConc : ∀ (j : Fin V) (a b : ℕ), a < b → b ≤ N → L_min N ≤ b - a →
          |((b - a : ℕ) : ℝ)⁻¹ * ∑ s ∈ Finset.Ioc a b,
            ((if E N j s ω = 1 then (1 : ℝ) else 0) - pTrue N j s)| ≤ δ_emp := by
        intro j a b hab_lt hb_le hlen_ge
        have hab_mem : (a, b) ∈ pairs N :=
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
            Finset.mem_range.mpr (by omega)⟩, hab_lt, hlen_ge⟩
        by_contra hgt
        push Not at hgt
        exact hno_emp (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr
          ⟨(a, b), Set.mem_iUnion.mpr ⟨hab_mem, hgt.le⟩⟩⟩)
      let r : ℕ → EuclideanSpace ℝ (Fin V) := reconstructedParamVec
        (fun j t ↦ E N j t ω) (seqDetectedCuts C (fun j i ↦ τHatSeq N j i ω)) N
      have hr_approx := abs_reconstructedParamVec_sub_le hk (τStar N) (hτStar_zero N)
        (hτStar_last N) (hτStar_mono N hNk) p hp_Icc C hC_jump
        (fun j t ↦ E N j t ω) (fun j i ↦ τHatSeq N j i ω)
        hNonOverlap (M_seq N) (L_min N) hL_pos hM_bound hSegLen (pTrue N) (hpTrue_eq N hNk)
        δ_emp hEmpConc
      have hlower := withinGroupVariance_ge_of_separated hk hγ_zero hγ_one hγ_mono hε
        (τStar N) (fun i ↦ (hτApprox i).trans (min_le_left _ _)) hN_ε (M_seq N) hM_le_ε
        p C hC_ne δ_total hδ_total_sq r hr_approx (hτHat_ord N ω hNk) hω
      have hr_Icc : ∀ t j, r t j ∈ Set.Icc (0 : ℝ) 1 := fun t j ↦
        reconstructedParamVec_mem_Icc _ _ N t j
      have hupper := withinGroupVariance_tauStar_le hk (τStar N) (hτStar_zero N) (hτStar_last N)
        (hτStar_mono N hNk) (M_seq N) (L_min N : ℝ) hL_pos_real hL_le_all p hp_Icc δ_total r
        hr_Icc hr_approx
      let τStarCuts : Fin k → ℕ := fun i ↦ τStar N i.succ.castSucc
      have hτStar_ord : IsOrderedCuts N k τStarCuts := by
        refine ⟨fun i₁ i₂ hij ↦ hτStar_mono N hNk (Fin.lt_def.mpr (by simpa using hij)),
          fun i ↦ ⟨?_, ?_⟩⟩
        · rw [← hτStar_zero N]; exact hτStar_mono N hNk (Fin.lt_def.mpr (by simp))
        · rw [← hτStar_last N]; exact hτStar_mono N hNk (Fin.lt_def.mpr (by have := i.isLt; simp))
      have hmin := hτHat_min N ω τStarCuts hNk hτStar_ord
      rw [multiCutVariance_def, multiCutVariance_def] at hmin
      dsimp only [τStarCuts, r, ε', jMin, c_thresh, K] at hmin hlower hupper hτStar_var_lt
      linarith
    exact (measureReal_mono hsub).trans (measureReal_union_le _ _)
  have hcomp_eq : ∀ N, P.real {ω | maxChangePointError hk (τHat N ω) N γStar < ε} =
      1 - P.real {ω | ε ≤ maxChangePointError hk (τHat N ω) N γStar} := fun N ↦ by
    have hset : {ω | maxChangePointError hk (τHat N ω) N γStar < ε} =
        {ω | ε ≤ maxChangePointError hk (τHat N ω) N γStar}ᶜ := by ext ω; simp
    have hmeas : MeasurableSet {ω | ε ≤ maxChangePointError hk (τHat N ω) N γStar} :=
      (measurable_maxChangePointError hk (τHat N) (hτHat_meas N) N γStar) measurableSet_Ici
    rw [hset, measureReal_compl hmeas]; simp [Measure.real_def]
  simp_rw [hcomp_eq]; simpa using tendsto_const_nhds.sub hcompl_lim

end Papers.arxiv_2105_05341

end
