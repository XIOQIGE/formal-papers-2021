module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Pavlos S. Bouzinis, Panagiotis D. Diamantoulakis,
and George K. Karagiannidis, "Wireless Federated Learning (WFL) for 6G Networks - Part II:
The Compute-then-Transmit NOMA Paradigm", arXiv:2104.12005 (v1),
https://arxiv.org/abs/2104.12005. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.Convex.PerspectiveRecession
public import PaperLib.Analysis.SpecialFunctions.LambertWBranches
public import Papers.arxiv_2104_12005.SystemModel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compute-then-Transmit NOMA with Time-Sharing: Convexity, Reduction, and Closed-Form Delay

Formalization of Section 3.1 (Eqs. (7)–(16) and Lemma 1) of `arXiv:2104.12005v1` (*Wireless
Federated Learning (WFL) for 6G Networks -- Part II: The Compute-then-Transmit NOMA Paradigm*):

1. **Joint convexity of the primary problem (``, Eq. (7))**: strict convexity of
   local computation energy `\tau \mapsto \zeta c_n^3 D_n^3 \tau^{-2}` on `(0, +\infty)`, joint
   convexity of the `MAC` capacity constraints via perspective composition
   (`TauCeti.convexOn_realPerspective`), equivalence between `PrimaryFeasibleNonneg` and
   `PrimaryFeasible` under `IsWellPosed`, and joint convexity of the feasible set and objective.
2. **Energy saturation & domain reduction (``–``,
   Eqs. (8)–(11))**: necessity of `\tau_{\mathrm{low}} \le \tau`, nonnegativity characterization
   of `optEnergy`, and equivalence between `PrimaryFeasible` and `ReducedTSFeasible`.
3. **Polymatroid suffix reduction (``–``, Eqs. (12)–(14))**: exact
   reduction of the `2^N - 1` `MAC` constraints to `N` suffix constraints on the decreasing
   rearrangement `TauCeti.decSort (gainCoeff net \tau)`.
4. **Closed-form optimal transmission duration (Lemma 1, ``, Eqs. (15)–(16))**:
   closed-form Lambert `W_{-1}` expression `optTransmissionTime`, strict feasibility
   characterization `FeasibleAt`, exact attainment and minimality of `optTransmissionTime`, and
   infeasibility outside `{ \tau | FeasibleAt net \tau }` (including at `\tau_{\mathrm{low}}` when
   `minCompTimeFreq net \le minCompTimeEnergy net`).

## Main declarations

* `Papers.arxiv_2104_12005.strictConvexOn_localCompEnergyOfTime`,
  `Papers.arxiv_2104_12005.convex_primaryFeasibleSet`,
  `Papers.arxiv_2104_12005.primaryFeasibleNonneg_iff_primaryFeasible`,
  `Papers.arxiv_2104_12005.convex_primaryFeasibleNonnegSet`,
  `Papers.arxiv_2104_12005.convexOn_primaryObjective`: joint convexity of the
  primary `CT-NOMA` with `TS` optimization problem.
* `Papers.arxiv_2104_12005.tauLow_le_of_primaryFeasible`,
  `Papers.arxiv_2104_12005.optEnergy_nonneg_iff`,
  `Papers.arxiv_2104_12005.reducedTSFeasible_iff_primaryFeasible_optEnergy`,
  `Papers.arxiv_2104_12005.reducedTSFeasible_iff_exists_primaryFeasible`:
  transmit-energy saturation and domain reduction.
* `Papers.arxiv_2104_12005.sortedSuffixFeasible_iff_reducedTSFeasible`,
  `Papers.arxiv_2104_12005.sortedSuffixFeasible_iff_exists_primaryFeasible`:
  polymatroid reduction from `2^N - 1` subset inequalities to `N` suffix inequalities.
* `Papers.arxiv_2104_12005.suffixGainSum`,
  `Papers.arxiv_2104_12005.lambertArg`,
  `Papers.arxiv_2104_12005.branchOptTime`,
  `Papers.arxiv_2104_12005.optTransmissionTime`,
  `Papers.arxiv_2104_12005.totalDelay`,
  `Papers.arxiv_2104_12005.strictMonoOn_rateOfDuration`,
  `Papers.arxiv_2104_12005.sortedSuffixFeasible_iff_optTransmissionTime_le`,
  `Papers.arxiv_2104_12005.sortedSuffixFeasible_optTransmissionTime`,
  `Papers.arxiv_2104_12005.isMinOn_optTransmissionTime`,
  `Papers.arxiv_2104_12005.feasibleAt_of_primaryFeasible`,
  `Papers.arxiv_2104_12005.not_exists_sortedSuffixFeasible_of_not_feasibleAt`,
  `Papers.arxiv_2104_12005.not_feasibleAt_tauLow_of_minCompTimeFreq_le`:
  closed-form Lambert `W_{-1}` solution (Lemma 1) and sharp feasibility boundary.

## Source correspondence

* `FL_NOMA.tex` (`arXiv:2104.12005v1`):
  - Section 3.1, Eq. (7) `` (lines 128–137):
    `strictConvexOn_localCompEnergyOfTime`, `convex_primaryFeasibleSet`,
    `primaryFeasibleNonneg_iff_primaryFeasible`, `convex_primaryFeasibleNonnegSet`,
    `convexOn_primaryObjective`.
  - Section 3.1, Eqs. (8)–(11) ``, `` (lines 138–157):
    `tauLow_le_of_primaryFeasible`, `optEnergy_nonneg_iff`,
    `reducedTSFeasible_iff_primaryFeasible_optEnergy`,
    `reducedTSFeasible_iff_exists_primaryFeasible`.
  - Section 3.1, Eqs. (12)–(14) ``, ``, ``
    (lines 158–177): `sortedSuffixFeasible_iff_reducedTSFeasible`,
    `sortedSuffixFeasible_iff_exists_primaryFeasible`.
  - Section 3.1, Lemma 1 & Eqs. (15)–(18) `` (lines 179–203):
    `suffixGainSum`, `lambertArg`, `branchOptTime`, `optTransmissionTime`, `totalDelay`,
    `strictMonoOn_rateOfDuration`, `sortedSuffixFeasible_iff_optTransmissionTime_le`,
    `sortedSuffixFeasible_optTransmissionTime`, `isMinOn_optTransmissionTime`,
    `feasibleAt_of_primaryFeasible`, `not_exists_sortedSuffixFeasible_of_not_feasibleAt`,
    `not_feasibleAt_tauLow_of_minCompTimeFreq_le`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for source discrepancies in
Lemma 2's proof, Algorithm 1, and Eq. (23) formalized in downstream modules).
-/

@[expose] public section

open Filter Finset Set
open scoped Topology

namespace Papers.arxiv_2104_12005

/-! ### 1. Joint Convexity of the Primary Problem (``, Eq. (7)) -/

private lemma strictConvexOn_const_mul {s : Set ℝ} {f : ℝ → ℝ} (hf : StrictConvexOn ℝ s f)
    {c : ℝ} (hc : 0 < c) : StrictConvexOn ℝ s (fun x ↦ c * f x) := by
  refine ⟨hf.1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hlt := mul_lt_mul_of_pos_left (hf.2 hx hy hxy ha hb hab) hc
  simp only [smul_eq_mul] at hlt
  linarith

private lemma strictConvexOn_inv_sq_Ioi :
    StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun τ : ℝ ↦ (τ ^ 2)⁻¹) := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ioi 0) ?_ ?_
  · exact (continuousOn_id.pow 2).inv₀ fun x hx ↦ pow_ne_zero 2 (Set.mem_Ioi.mp hx).ne'
  · rw [interior_Ioi]
    have hderiv : ∀ τ : ℝ, 0 < τ →
        deriv (fun x : ℝ ↦ (x ^ 2)⁻¹) τ = -2 * (τ ^ 3)⁻¹ := by
      intro τ hτ
      have hd : HasDerivAt (fun x : ℝ ↦ (x ^ 2)⁻¹) (-2 * (τ ^ 3)⁻¹) τ := by
        convert (hasDerivAt_pow 2 τ).inv (pow_ne_zero 2 hτ.ne') using 1
        field_simp
        ring
      exact hd.deriv
    intro x hx y hy hxy
    rw [hderiv x hx, hderiv y hy]
    have hcube : x ^ 3 < y ^ 3 := pow_lt_pow_left₀ hxy (Set.mem_Ioi.mp hx).le (by norm_num)
    have hinv : (y ^ 3)⁻¹ < (x ^ 3)⁻¹ :=
      inv_strictAnti₀ (pow_pos (Set.mem_Ioi.mp hx) 3) hcube
    linarith

/-- For strictly positive `\zeta`, `c`, and `D`, the local computation energy
`localCompEnergyOfTime \zeta c D` is strictly convex on `(0, +\infty)`. -/
theorem strictConvexOn_localCompEnergyOfTime {ζ c D : ℝ} (hζ : 0 < ζ) (hc : 0 < c) (hD : 0 < D) :
    StrictConvexOn ℝ (Set.Ioi 0) (localCompEnergyOfTime ζ c D) := by
  have hfun : localCompEnergyOfTime ζ c D = fun τ : ℝ ↦ (ζ * (c ^ 3 * D ^ 3)) * (τ ^ 2)⁻¹ := by
    ext τ
    rw [localCompEnergyOfTime_def, div_eq_mul_inv]
  rw [hfun]
  exact strictConvexOn_const_mul strictConvexOn_inv_sq_Ioi (by positivity)

private lemma strictConvexOn_negLogbRate {B N₀ : ℝ} (hB : 0 < B) (hN₀ : 0 < N₀) :
    StrictConvexOn ℝ (Set.Ici (0 : ℝ))
      (fun x : ℝ ↦ -B * Real.logb 2 (1 + x / (B * N₀))) := by
  have hfun : (fun x : ℝ ↦ -B * Real.logb 2 (1 + x / (B * N₀))) =
      fun x : ℝ ↦ (-B / Real.log 2) * Real.log (1 + x / (B * N₀)) := by
    ext x
    rw [Real.logb]
    ring
  rw [hfun]
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ici 0) ?_ ?_
  · refine ContinuousOn.const_smul ?_ (-B / Real.log 2)
    refine ContinuousOn.log (continuousOn_const.add (continuousOn_id.div_const (B * N₀))) ?_
    intro x hx
    have hnn : 0 ≤ x / (B * N₀) := div_nonneg (Set.mem_Ici.mp hx) (mul_pos hB hN₀).le
    linarith
  · rw [interior_Ici]
    have hderiv : ∀ x : ℝ, 0 < x →
        deriv (fun t : ℝ ↦ (-B / Real.log 2) * Real.log (1 + t / (B * N₀))) x =
          -(1 / (N₀ * Real.log 2)) * (1 + x / (B * N₀))⁻¹ := by
      intro x hx
      have hx0 : 0 < x := Set.mem_Ioi.mp hx
      have hpos : 0 < 1 + x / (B * N₀) := by positivity
      have hd1 : HasDerivAt (fun t : ℝ ↦ 1 + t / (B * N₀)) (1 / (B * N₀)) x := by
        simpa using (hasDerivAt_id x).div_const (B * N₀) |>.const_add 1
      have hd3 : HasDerivAt (fun t : ℝ ↦ (-B / Real.log 2) * Real.log (1 + t / (B * N₀)))
          ((-B / Real.log 2) * ((1 / (B * N₀)) / (1 + x / (B * N₀)))) x :=
        (hd1.log hpos.ne').const_mul (-B / Real.log 2)
      rw [hd3.deriv]
      have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
      field_simp
    intro x hx y hy hxy
    have hx0 : 0 < x := Set.mem_Ioi.mp hx
    rw [hderiv x hx, hderiv y hy]
    have hx1 : 0 < 1 + x / (B * N₀) := by positivity
    have hlt1 : 1 + x / (B * N₀) < 1 + y / (B * N₀) := by gcongr
    have hinv : (1 + y / (B * N₀))⁻¹ < (1 + x / (B * N₀))⁻¹ := inv_strictAnti₀ hx1 hlt1
    have hc : 0 < 1 / (N₀ * Real.log 2) := div_pos one_pos (mul_pos hN₀ (Real.log_pos one_lt_two))
    nlinarith

/-- Positivity of the frequency-limited local computation time lower bound `a_1 = minCompTimeFreq`.
-/
theorem minCompTimeFreq_pos {N : ℕ} (net : WflNetwork N) [IsWellPosed net] :
    0 < minCompTimeFreq net := by
  have hN : 0 < N := IsWellPosed.n_pos (net := net)
  rw [minCompTimeFreq_def, dite_eq_left hN]
  let n₀ : Fin N := ⟨0, hN⟩
  have h0 : 0 < net.cyclesPerSample n₀ * net.dataSamples n₀ / net.maxCpuFreq n₀ :=
    div_pos (mul_pos (IsWellPosed.cyclesPerSample_pos n₀) (IsWellPosed.dataSamples_pos n₀))
      (IsWellPosed.maxCpuFreq_pos n₀)
  exact lt_of_lt_of_le h0 (Finset.le_sup'
    (fun n : Fin N ↦ net.cyclesPerSample n * net.dataSamples n / net.maxCpuFreq n)
    (Finset.mem_univ n₀))

/-- Positivity of the energy-limited local computation time lower bound `a_2 = minCompTimeEnergy`.
-/
theorem minCompTimeEnergy_pos {N : ℕ} (net : WflNetwork N) [IsWellPosed net] :
    0 < minCompTimeEnergy net := by
  have hN : 0 < N := IsWellPosed.n_pos (net := net)
  rw [minCompTimeEnergy_def, dite_eq_left hN]
  let n₀ : Fin N := ⟨0, hN⟩
  have h0 : 0 < Real.sqrt (net.switchedCap *
      (net.cyclesPerSample n₀ ^ 3 * net.dataSamples n₀ ^ 3) / net.maxEnergy n₀) :=
    Real.sqrt_pos.mpr (div_pos (mul_pos (IsWellPosed.switchedCap_pos (net := net))
      (mul_pos (pow_pos (IsWellPosed.cyclesPerSample_pos n₀) 3)
        (pow_pos (IsWellPosed.dataSamples_pos n₀) 3)))
      (IsWellPosed.maxEnergy_pos n₀))
  exact lt_of_lt_of_le h0 (Finset.le_sup'
    (fun n : Fin N ↦ Real.sqrt (net.switchedCap *
      (net.cyclesPerSample n ^ 3 * net.dataSamples n ^ 3) / net.maxEnergy n))
    (Finset.mem_univ n₀))

/-- Positivity of `\tau_{\mathrm{low}} = tauLow net`. -/
theorem tauLow_pos {N : ℕ} (net : WflNetwork N) [IsWellPosed net] : 0 < tauLow net := by
  rw [tauLow_def]
  exact lt_of_lt_of_le (minCompTimeFreq_pos net) (le_max_left _ _)

private lemma convexOn_macCapacityNeg {N : ℕ} (net : WflNetwork N) [IsWellPosed net]
    (S : Finset (Fin N)) :
    Convex ℝ {q : ℝ × (Fin N → ℝ) |
      0 < q.1 ∧ (∀ n : Fin N, 0 ≤ q.2 n) ∧
      ∑ _i ∈ S, net.modelSize ≤
        macCapacityBound net.bandwidth net.noisePsd q.1 net.channelGain q.2 S} := by
  have hB : 0 < net.bandwidth := IsWellPosed.bandwidth_pos (net := net)
  have hN₀ : 0 < net.noisePsd := IsWellPosed.noisePsd_pos (net := net)
  let f : ℝ → ℝ := fun x ↦ -net.bandwidth * Real.logb 2 (1 + x / (net.bandwidth * net.noisePsd))
  have hp_conv := TauCeti.convexOn_realPerspective (strictConvexOn_negLogbRate hB hN₀).convexOn
  let L : (ℝ × (Fin N → ℝ)) →ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun q ↦ (∑ i ∈ S, q.2 i * net.channelGain i, q.1)
      map_add' := fun q₁ q₂ ↦ by
        ext
        · simp [add_mul, Finset.sum_add_distrib]
        · rfl
      map_smul' := fun c q ↦ by
        ext
        · change ∑ i ∈ S, (c * q.2 i) * net.channelGain i = c * ∑ i ∈ S, q.2 i * net.channelGain i
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
        · rfl }
  have hpersp : ∀ q : ℝ × (Fin N → ℝ), 0 < q.1 →
      TauCeti.realPerspective f (L q) =
        -macCapacityBound net.bandwidth net.noisePsd q.1 net.channelGain q.2 S := by
    intro q hq1
    change TauCeti.realPerspective f (∑ i ∈ S, q.2 i * net.channelGain i, q.1) = _
    rw [TauCeti.realPerspective_of_pos f hq1, macCapacityBound_def]
    dsimp only [f]
    have hdiv : q.1⁻¹ * (∑ i ∈ S, q.2 i * net.channelGain i) / (net.bandwidth * net.noisePsd) =
        (∑ i ∈ S, q.2 i * net.channelGain i) / (q.1 * net.bandwidth * net.noisePsd) := by
      field_simp [hq1.ne']
    rw [smul_eq_mul, hdiv]
    ring
  intro q₁ hq₁ q₂ hq₂ a b ha hb hab
  rcases hq₁ with ⟨hq₁_t, hq₁_E, hq₁_mac⟩
  rcases hq₂ with ⟨hq₂_t, hq₂_E, hq₂_mac⟩
  have ht_pos : 0 < (a • q₁ + b • q₂).1 := by
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp only [zero_smul, zero_add] at hab ⊢
      rw [hab, one_smul]
      exact hq₂_t
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hq₁_t) (mul_nonneg hb hq₂_t.le)
  refine ⟨ht_pos, fun n ↦ add_nonneg (mul_nonneg ha (hq₁_E n)) (mul_nonneg hb (hq₂_E n)), ?_⟩
  have hmem1 : L q₁ ∈ {p : ℝ × ℝ | 0 < p.2 ∧ p.2⁻¹ • p.1 ∈ Set.Ici (0 : ℝ)} :=
    ⟨hq₁_t, Set.mem_Ici.mpr (mul_nonneg (inv_nonneg.mpr hq₁_t.le)
      (Finset.sum_nonneg fun i _ ↦
        mul_nonneg (hq₁_E i) (IsWellPosed.channelGain_pos (net := net) i).le))⟩
  have hmem2 : L q₂ ∈ {p : ℝ × ℝ | 0 < p.2 ∧ p.2⁻¹ • p.1 ∈ Set.Ici (0 : ℝ)} :=
    ⟨hq₂_t, Set.mem_Ici.mpr (mul_nonneg (inv_nonneg.mpr hq₂_t.le)
      (Finset.sum_nonneg fun i _ ↦
        mul_nonneg (hq₂_E i) (IsWellPosed.channelGain_pos (net := net) i).le))⟩
  have hineq := hp_conv.2 hmem1 hmem2 ha hb hab
  rw [← map_smul, ← map_smul, ← map_add, hpersp (a • q₁ + b • q₂) ht_pos, hpersp q₁ hq₁_t,
    hpersp q₂ hq₂_t] at hineq
  simp only [smul_eq_mul] at hineq
  have hZ : ∑ _i ∈ S, net.modelSize =
      a * (∑ _i ∈ S, net.modelSize) + b * (∑ _i ∈ S, net.modelSize) := by
    linear_combination (∑ _i ∈ S, net.modelSize) * hab.symm
  have hle1 : a * (∑ _i ∈ S, net.modelSize) ≤
      a * macCapacityBound net.bandwidth net.noisePsd q₁.1 net.channelGain q₁.2 S :=
    mul_le_mul_of_nonneg_left hq₁_mac ha
  have hle2 : b * (∑ _i ∈ S, net.modelSize) ≤
      b * macCapacityBound net.bandwidth net.noisePsd q₂.1 net.channelGain q₂.2 S :=
    mul_le_mul_of_nonneg_left hq₂_mac hb
  linarith

/-- **Joint convexity of ``**: the feasible set
`{(\tau, t, E) | PrimaryFeasible net \tau t E}` of the primary `CT-NOMA` with `TS` problem is
jointly convex in `(\tau, t, E)`. -/
theorem convex_primaryFeasibleSet {N : ℕ} (net : WflNetwork N) [IsWellPosed net] :
    Convex ℝ {p : ℝ × ℝ × (Fin N → ℝ) | PrimaryFeasible net p.1 p.2.1 p.2.2} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  rcases p₁ with ⟨τ₁, t₁, E₁⟩
  rcases p₂ with ⟨τ₂, t₂, E₂⟩
  rw [Set.mem_ofPred_eq, primaryFeasible_iff] at hp₁ hp₂ ⊢
  rcases hp₁ with ⟨hC1₁, hC2₁, hτ₁, ht₁, hE₁⟩
  rcases hp₂ with ⟨hC1₂, hC2₂, hτ₂, ht₂, hE₂⟩
  have hτ_min : minCompTimeFreq net ≤ a * τ₁ + b * τ₂ := by
    have h1 : a * minCompTimeFreq net ≤ a * τ₁ := mul_le_mul_of_nonneg_left hτ₁ ha
    have h2 : b * minCompTimeFreq net ≤ b * τ₂ := mul_le_mul_of_nonneg_left hτ₂ hb
    linear_combination h1 + h2 + minCompTimeFreq net * hab.symm
  have hτ₁_pos : 0 < τ₁ := lt_of_lt_of_le (minCompTimeFreq_pos net) hτ₁
  have hτ₂_pos : 0 < τ₂ := lt_of_lt_of_le (minCompTimeFreq_pos net) hτ₂
  have ht_pos : 0 < a * t₁ + b * t₂ := by
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp only [zero_mul, zero_add] at hab ⊢
      rw [hab, one_mul]
      exact ht₂
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' ht₁) (mul_nonneg hb ht₂.le)
  refine ⟨fun n ↦ ?_, ?_, hτ_min, ht_pos,
    fun n ↦ add_nonneg (mul_nonneg ha (hE₁ n)) (mul_nonneg hb (hE₂ n))⟩
  · have hconv_n := (strictConvexOn_localCompEnergyOfTime
      (IsWellPosed.switchedCap_pos (net := net))
      (IsWellPosed.cyclesPerSample_pos (net := net) n)
      (IsWellPosed.dataSamples_pos (net := net) n)).convexOn
    have hcomp := hconv_n.2 hτ₁_pos hτ₂_pos ha hb hab
    simp only [smul_eq_mul] at hcomp
    simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    have h1 : a * localCompEnergyOfTime net.switchedCap (net.cyclesPerSample n)
        (net.dataSamples n) τ₁ + a * E₁ n ≤ a * net.maxEnergy n := by
      linarith [mul_le_mul_of_nonneg_left (hC1₁ n) ha]
    have h2 : b * localCompEnergyOfTime net.switchedCap (net.cyclesPerSample n)
        (net.dataSamples n) τ₂ + b * E₂ n ≤ b * net.maxEnergy n := by
      linarith [mul_le_mul_of_nonneg_left (hC1₂ n) hb]
    have hmax : a * net.maxEnergy n + b * net.maxEnergy n = net.maxEnergy n := by
      rw [← add_mul, hab, one_mul]
    linarith
  · rw [inMacCapacityRegion_iff]
    intro S hS
    exact (convexOn_macCapacityNeg net S
      ⟨ht₁, hE₁, (inMacCapacityRegion_iff _ _ _ _ _ _).mp hC2₁ S hS⟩
      ⟨ht₂, hE₂, (inMacCapacityRegion_iff _ _ _ _ _ _).mp hC2₂ S hS⟩ ha hb hab).2.2

/-- Under `IsWellPosed net`, `t = 0` is infeasible because `0 < Z`, so `PrimaryFeasibleNonneg`
and `PrimaryFeasible` are equivalent. -/
theorem primaryFeasibleNonneg_iff_primaryFeasible {N : ℕ} (net : WflNetwork N) [IsWellPosed net]
    (τ t : ℝ) (E : Fin N → ℝ) :
    PrimaryFeasibleNonneg net τ t E ↔ PrimaryFeasible net τ t E := by
  rw [primaryFeasibleNonneg_iff, primaryFeasible_iff, inMacCapacityRegion_iff]
  constructor
  · rintro ⟨hC1, hC2, hτ, ht, hE⟩
    refine ⟨hC1, fun S _ ↦ hC2 S, hτ, ?_, hE⟩
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · let n₀ : Fin N := ⟨0, IsWellPosed.n_pos (net := net)⟩
      have h0 := hC2 {n₀}
      rw [Finset.sum_singleton, macCapacityBound_def] at h0
      simp only [zero_mul] at h0
      exact absurd h0 (not_le_of_gt (IsWellPosed.modelSize_pos (net := net)))
    · exact ht_pos
  · rintro ⟨hC1, hC2, hτ, ht, hE⟩
    refine ⟨hC1, fun S ↦ ?_, hτ, ht.le, hE⟩
    rcases S.eq_empty_or_nonempty with rfl | hS
    · simp
    · exact hC2 S hS

/-- Joint convexity of the `PrimaryFeasibleNonneg` feasible set of ``. -/
theorem convex_primaryFeasibleNonnegSet {N : ℕ} (net : WflNetwork N) [IsWellPosed net] :
    Convex ℝ {p : ℝ × ℝ × (Fin N → ℝ) | PrimaryFeasibleNonneg net p.1 p.2.1 p.2.2} := by
  have heq : {p : ℝ × ℝ × (Fin N → ℝ) | PrimaryFeasibleNonneg net p.1 p.2.1 p.2.2} =
      {p : ℝ × ℝ × (Fin N → ℝ) | PrimaryFeasible net p.1 p.2.1 p.2.2} := by
    ext p
    exact primaryFeasibleNonneg_iff_primaryFeasible net p.1 p.2.1 p.2.2
  rw [heq]
  exact convex_primaryFeasibleSet net

/-- Joint convexity of the total-delay objective `(\tau, t, E) \mapsto \tau + t` on the primary
feasible set of ``. -/
theorem convexOn_primaryObjective {N : ℕ} (net : WflNetwork N) [IsWellPosed net] :
    ConvexOn ℝ {p : ℝ × ℝ × (Fin N → ℝ) | PrimaryFeasible net p.1 p.2.1 p.2.2}
      (fun p ↦ p.1 + p.2.1) := by
  refine ⟨convex_primaryFeasibleSet net, fun p₁ _ p₂ _ a b _ _ _ ↦ ?_⟩
  simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
  linarith

/-! ### 2. Energy Saturation and Polymatroid Suffix Reduction -/

/-- Every primary feasible tuple `(\tau, t, E)` satisfies `\tau_{\mathrm{low}} \le \tau`. -/
theorem tauLow_le_of_primaryFeasible {N : ℕ} {net : WflNetwork N} [IsWellPosed net]
    {τ t : ℝ} {E : Fin N → ℝ} (h : PrimaryFeasible net τ t E) :
    tauLow net ≤ τ := by
  rw [primaryFeasible_iff] at h
  rcases h with ⟨hC1, _, hτ, _, hE⟩
  have hτ_pos : 0 < τ := lt_of_lt_of_le (minCompTimeFreq_pos net) hτ
  have hN : 0 < N := IsWellPosed.n_pos (net := net)
  rw [tauLow_def, max_le_iff, minCompTimeEnergy_def, dite_eq_left hN]
  refine ⟨hτ, Finset.sup'_le _ _ fun n _ ↦ Real.sqrt_le_iff.mpr ⟨hτ_pos.le, ?_⟩⟩
  have hEn := hC1 n
  rw [localCompEnergyOfTime_def] at hEn
  have hcomp_le : net.switchedCap * (net.cyclesPerSample n ^ 3 * net.dataSamples n ^ 3) / τ ^ 2 ≤
      net.maxEnergy n := by
    linarith [hE n]
  rw [div_le_iff₀ (sq_pos_of_pos hτ_pos)] at hcomp_le
  rw [div_le_iff₀ (IsWellPosed.maxEnergy_pos n)]
  linarith

/-- Characterization
`\tau_{\mathrm{low}} \le \tau \iff a_1 \le \tau \land \forall n, 0 \le E_n(\tau)`
of the local computation duration lower bound `\tau_{\mathrm{low}}`. -/
theorem optEnergy_nonneg_iff {N : ℕ} (net : WflNetwork N) [IsWellPosed net] (τ : ℝ) :
    tauLow net ≤ τ ↔ minCompTimeFreq net ≤ τ ∧ ∀ n : Fin N, 0 ≤ optEnergy net τ n := by
  have hN : 0 < N := IsWellPosed.n_pos (net := net)
  rw [tauLow_def, max_le_iff, minCompTimeEnergy_def, dite_eq_left hN]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun n ↦ ?_⟩
    have hτ_pos : 0 < τ := lt_of_lt_of_le (minCompTimeFreq_pos net) h1
    have hn : Real.sqrt (net.switchedCap *
        (net.cyclesPerSample n ^ 3 * net.dataSamples n ^ 3) / net.maxEnergy n) ≤ τ :=
      le_trans (Finset.le_sup' (fun m : Fin N ↦ Real.sqrt (net.switchedCap *
        (net.cyclesPerSample m ^ 3 * net.dataSamples m ^ 3) / net.maxEnergy m))
        (Finset.mem_univ n)) h2
    have hsq := (Real.sqrt_le_iff.mp hn).2
    rw [div_le_iff₀ (IsWellPosed.maxEnergy_pos n)] at hsq
    rw [optEnergy_def, localCompEnergyOfTime_def, sub_nonneg, div_le_iff₀ (sq_pos_of_pos hτ_pos)]
    linarith
  · rintro ⟨h1, hEn⟩
    refine ⟨h1, Finset.sup'_le _ _ fun n _ ↦ ?_⟩
    have hτ_pos : 0 < τ := lt_of_lt_of_le (minCompTimeFreq_pos net) h1
    refine Real.sqrt_le_iff.mpr ⟨hτ_pos.le, ?_⟩
    have hn := hEn n
    rw [optEnergy_def, localCompEnergyOfTime_def, sub_nonneg,
      div_le_iff₀ (sq_pos_of_pos hτ_pos)] at hn
    rw [div_le_iff₀ (IsWellPosed.maxEnergy_pos n)]
    linarith

/-- For each user `n`, the saturated transmission energy `optEnergy net \tau n` is strictly
increasing in `\tau > 0`. -/
theorem optEnergy_strictMonoOn {N : ℕ} (net : WflNetwork N) [IsWellPosed net] (n : Fin N) :
    StrictMonoOn (fun τ ↦ optEnergy net τ n) (Set.Ioi 0) := by
  intro τ₁ hτ₁ τ₂ hτ₂ hlt
  change optEnergy net τ₁ n < optEnergy net τ₂ n
  rw [optEnergy_def, optEnergy_def]
  have hanti := strictAntiOn_localCompEnergyOfTime (IsWellPosed.switchedCap_pos (net := net))
    (IsWellPosed.cyclesPerSample_pos (net := net) n)
    (IsWellPosed.dataSamples_pos (net := net) n) hτ₁ hτ₂ hlt
  linarith

/-- For each user `n`, the channel-energy product `gainCoeff net \tau n = E_n(\tau) g_n` is
strictly increasing in `\tau > 0`. -/
theorem gainCoeff_strictMonoOn {N : ℕ} (net : WflNetwork N) [IsWellPosed net] (n : Fin N) :
    StrictMonoOn (fun τ ↦ gainCoeff net τ n) (Set.Ioi 0) := by
  intro τ₁ hτ₁ τ₂ hτ₂ hlt
  change gainCoeff net τ₁ n < gainCoeff net τ₂ n
  rw [gainCoeff_def, gainCoeff_def]
  exact mul_lt_mul_of_pos_right (optEnergy_strictMonoOn net n hτ₁ hτ₂ hlt)
    (IsWellPosed.channelGain_pos n)

/-- Nonnegativity of `gainCoeff net \tau n` whenever `\tau_{\mathrm{low}} \le \tau`. -/
theorem gainCoeff_nonneg_of_tauLow_le {N : ℕ} {net : WflNetwork N} [IsWellPosed net]
    {τ : ℝ} (hτ : tauLow net ≤ τ) (n : Fin N) : 0 ≤ gainCoeff net τ n := by
  rw [gainCoeff_def]
  exact mul_nonneg (((optEnergy_nonneg_iff net τ).mp hτ).2 n)
    (IsWellPosed.channelGain_pos (net := net) n).le

/-- Every primary feasible energy allocation `E` is componentwise bounded above by
`optEnergy net \tau`. -/
theorem le_optEnergy_of_primaryFeasible {N : ℕ} {net : WflNetwork N} {τ t : ℝ} {E : Fin N → ℝ}
    (h : PrimaryFeasible net τ t E) (n : Fin N) :
    E n ≤ optEnergy net τ n := by
  rw [primaryFeasible_iff] at h
  rw [optEnergy_def]
  linarith [h.1 n]

/-- For `\tau \ge \tau_{\mathrm{low}}`, `ReducedTSFeasible net \tau t` is equivalent to primary
feasibility at the saturated energy allocation `optEnergy net \tau` (``). -/
theorem reducedTSFeasible_iff_primaryFeasible_optEnergy {N : ℕ} {net : WflNetwork N}
    [IsWellPosed net] {τ t : ℝ} (hτ : tauLow net ≤ τ) :
    ReducedTSFeasible net τ t ↔ PrimaryFeasible net τ t (optEnergy net τ) := by
  obtain ⟨hfreq, hEnn⟩ := (optEnergy_nonneg_iff net τ).mp hτ
  rw [reducedTSFeasible_iff, primaryFeasible_iff]
  constructor
  · rintro ⟨ht, hmac⟩
    refine ⟨fun n ↦ ?_, hmac, hfreq, ht, hEnn⟩
    rw [optEnergy_def]
    linarith
  · rintro ⟨_, hmac, _, ht, _⟩
    exact ⟨ht, hmac⟩

/-- For `\tau \ge \tau_{\mathrm{low}}`, `ReducedTSFeasible net \tau t` is equivalent to the
existence of a transmit energy vector `E` making `(\tau, t, E)` primary feasible. -/
theorem reducedTSFeasible_iff_exists_primaryFeasible {N : ℕ} {net : WflNetwork N}
    [IsWellPosed net] {τ t : ℝ} (hτ : tauLow net ≤ τ) :
    ReducedTSFeasible net τ t ↔ ∃ E : Fin N → ℝ, PrimaryFeasible net τ t E := by
  constructor
  · intro h
    exact ⟨optEnergy net τ, (reducedTSFeasible_iff_primaryFeasible_optEnergy hτ).mp h⟩
  · rintro ⟨E, hE⟩
    rw [reducedTSFeasible_iff]
    have hE_le := le_optEnergy_of_primaryFeasible hE
    rw [primaryFeasible_iff] at hE
    rcases hE with ⟨_, hmac, _, ht, hEnn⟩
    refine ⟨ht, ?_⟩
    rw [inMacCapacityRegion_iff] at hmac ⊢
    intro S hS
    calc
      ∑ _i ∈ S, net.modelSize ≤
          macCapacityBound net.bandwidth net.noisePsd t net.channelGain E S :=
        hmac S hS
      _ ≤ macCapacityBound net.bandwidth net.noisePsd t net.channelGain (optEnergy net τ) S := by
        rw [macCapacityBound_def, macCapacityBound_def]
        have hB : 0 < net.bandwidth := IsWellPosed.bandwidth_pos (net := net)
        have hN₀ : 0 < net.noisePsd := IsWellPosed.noisePsd_pos (net := net)
        have htb : 0 < t * net.bandwidth := mul_pos ht hB
        have hD : 0 < t * net.bandwidth * net.noisePsd := mul_pos htb hN₀
        have hsum_le : ∑ i ∈ S, E i * net.channelGain i ≤
            ∑ i ∈ S, optEnergy net τ i * net.channelGain i :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right (hE_le i) (IsWellPosed.channelGain_pos (net := net) i).le
        have hsum_nn : 0 ≤ ∑ i ∈ S, E i * net.channelGain i :=
          Finset.sum_nonneg fun i _ ↦
            mul_nonneg (hEnn i) (IsWellPosed.channelGain_pos (net := net) i).le
        have harg1 : 0 < 1 + (∑ i ∈ S, E i * net.channelGain i) /
            (t * net.bandwidth * net.noisePsd) := by positivity
        have harg_le : 1 + (∑ i ∈ S, E i * net.channelGain i) /
            (t * net.bandwidth * net.noisePsd) ≤
            1 + (∑ i ∈ S, optEnergy net τ i * net.channelGain i) /
              (t * net.bandwidth * net.noisePsd) := by gcongr
        exact mul_le_mul_of_nonneg_left
          ((Real.logb_le_logb one_lt_two harg1 (harg1.trans_le harg_le)).mpr harg_le) htb.le

/-- Identity relating suffix sums of `TauCeti.decSort x` to prefix sums of `TauCeti.incSort x`. -/
theorem sum_filter_ge_decSort_eq_prefixSum_incSort {N : ℕ} (x : Fin N → ℝ) (n : Fin N) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ n ≤ i), TauCeti.decSort x i =
      TauCeti.prefixSum (N - n.val) (TauCeti.incSort x) := by
  have hpart := TauCeti.prefixSum_decSort_add_prefixSum_incSort (k := n.val) n.isLt.le x
  rw [← TauCeti.sum_decSort x, TauCeti.prefixSum_def] at hpart
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i : Fin N ↦ i.val < n.val) (TauCeti.decSort x)
  have hfilt : Finset.univ.filter (fun i : Fin N ↦ n ≤ i) =
      Finset.univ.filter (fun i : Fin N ↦ ¬ i.val < n.val) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
    omega
  rw [hfilt]
  linarith

/-- **Polymatroid suffix reduction (``–``, Eqs. (12)–(14))**:
for `\tau \ge \tau_{\mathrm{low}}`, the `2^N - 1` `MAC` constraints of `ReducedTSFeasible` are
equivalent to the `N` suffix constraints of `SortedSuffixFeasible`. -/
theorem sortedSuffixFeasible_iff_reducedTSFeasible {N : ℕ} {net : WflNetwork N} [IsWellPosed net]
    {τ t : ℝ} (hτ : tauLow net ≤ τ) :
    SortedSuffixFeasible net τ t ↔ ReducedTSFeasible net τ t := by
  rw [sortedSuffixFeasible_iff, reducedTSFeasible_iff, inMacCapacityRegion_iff]
  have hB : 0 < net.bandwidth := IsWellPosed.bandwidth_pos (net := net)
  have hN₀ : 0 < net.noisePsd := IsWellPosed.noisePsd_pos (net := net)
  constructor
  · rintro ⟨ht, hsuf⟩
    refine ⟨ht, fun S hS ↦ ?_⟩
    have hcard_pos : 0 < S.card := hS.card_pos
    have hcard_le : S.card ≤ N := by simpa using S.card_le_univ
    let n : Fin N := ⟨N - S.card, by omega⟩
    have hn_sub : N - n.val = S.card := by
      dsimp only [n]
      omega
    have hn := hsuf n
    rw [hn_sub] at hn
    have hsumZ : ∑ _i ∈ S, net.modelSize = (S.card : ℝ) * net.modelSize := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hsumZ, macCapacityBound_def, mul_comm t net.bandwidth]
    have hmaj : ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ n ≤ i),
        TauCeti.decSort (gainCoeff net τ) i ≤ ∑ i ∈ S, gainCoeff net τ i := by
      rw [sum_filter_ge_decSort_eq_prefixSum_incSort, hn_sub]
      exact TauCeti.prefixSum_incSort_le_sum (gainCoeff net τ) S
    have hsuf_nn : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ n ≤ i),
        TauCeti.decSort (gainCoeff net τ) i := by
      refine Finset.sum_nonneg fun i _ ↦ ?_
      rw [TauCeti.decSort_eq_comp_sortDesc]
      exact gainCoeff_nonneg_of_tauLow_le hτ _
    have hD : 0 < net.bandwidth * t * net.noisePsd := mul_pos (mul_pos hB ht) hN₀
    have harg1 : 0 < 1 + (∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ n ≤ i),
        TauCeti.decSort (gainCoeff net τ) i) / (net.bandwidth * t * net.noisePsd) := by
      positivity
    have harg_le : 1 + (∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ n ≤ i),
        TauCeti.decSort (gainCoeff net τ) i) / (net.bandwidth * t * net.noisePsd) ≤
        1 + (∑ i ∈ S, gainCoeff net τ i) / (net.bandwidth * t * net.noisePsd) := by
      gcongr
    have hlog_le := (Real.logb_le_logb one_lt_two harg1 (harg1.trans_le harg_le)).mpr harg_le
    have hgain_eq : ∑ i ∈ S, optEnergy net τ i * net.channelGain i =
        ∑ i ∈ S, gainCoeff net τ i :=
      Finset.sum_congr rfl fun i _ ↦ (gainCoeff_def net τ i).symm
    have hcomm : t * net.bandwidth * net.noisePsd = net.bandwidth * t * net.noisePsd := by ring
    rw [hgain_eq]
    rw [hcomm] at hn
    exact hn.trans (mul_le_mul_of_nonneg_left hlog_le (mul_pos hB ht).le)
  · rintro ⟨ht, hmac⟩
    refine ⟨ht, fun n ↦ ?_⟩
    let σ := Tuple.sortDesc (gainCoeff net τ)
    let F := Finset.univ.filter (fun i : Fin N ↦ n ≤ i)
    let S : Finset (Fin N) := F.map σ.toEmbedding
    have hSne : S.Nonempty := ⟨σ n, Finset.mem_map.mpr
      ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_univ n, le_rfl⟩, rfl⟩⟩
    have hF_card : F.card = N - n.val := by
      have hmap : F.map ⟨Fin.val, Fin.val_injective⟩ = Finset.Ico n.val N := by
        ext k
        simp only [F, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk, Finset.mem_Ico]
        constructor
        · rintro ⟨i, hi, rfl⟩
          exact ⟨Fin.le_def.mp hi, i.isLt⟩
        · rintro ⟨hk1, hk2⟩
          exact ⟨⟨k, hk2⟩, Fin.le_def.mpr hk1, rfl⟩
      rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩, hmap, Nat.card_Ico]
    have hS_sumZ : ∑ _i ∈ S, net.modelSize = ((N - n.val : ℕ) : ℝ) * net.modelSize := by
      simp [S, hF_card, Finset.sum_const, nsmul_eq_mul]
    have hS_sumA : ∑ i ∈ S, optEnergy net τ i * net.channelGain i =
        ∑ i ∈ F, TauCeti.decSort (gainCoeff net τ) i := by
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change optEnergy net τ (σ i) * net.channelGain (σ i) = TauCeti.decSort (gainCoeff net τ) i
      rw [← gainCoeff_def, TauCeti.decSort_eq_comp_sortDesc]
      rfl
    have hbound := hmac S hSne
    rw [macCapacityBound_def, hS_sumZ, hS_sumA, mul_comm t net.bandwidth] at hbound
    have hcomm : net.bandwidth * t * net.noisePsd = t * net.bandwidth * net.noisePsd := by ring
    rwa [hcomm] at hbound

/-- For `\tau \ge \tau_{\mathrm{low}}`, `SortedSuffixFeasible net \tau t` is equivalent to primary
feasibility `\exists E, PrimaryFeasible net \tau t E`. -/
theorem sortedSuffixFeasible_iff_exists_primaryFeasible {N : ℕ} {net : WflNetwork N}
    [IsWellPosed net] {τ t : ℝ} (hτ : tauLow net ≤ τ) :
    SortedSuffixFeasible net τ t ↔ ∃ E : Fin N → ℝ, PrimaryFeasible net τ t E :=
  (sortedSuffixFeasible_iff_reducedTSFeasible hτ).trans
    (reducedTSFeasible_iff_exists_primaryFeasible hτ)

/-! ### 3. Closed-Form Optimal Transmission Duration (``, Lemma 1) -/

/-- Suffix sum `\sum_{i = n}^{N - 1} A_i(\tau)` of the nonincreasingly sorted channel-energy
products for a fixed local computation time `\tau`. -/
noncomputable def suffixGainSum {N : ℕ} (net : WflNetwork N) (τ : ℝ) (n : Fin N) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ n ≤ i), TauCeti.decSort (gainCoeff net τ) i

/-- Definitional unfolding of `suffixGainSum`. -/
theorem suffixGainSum_def {N : ℕ} (net : WflNetwork N) (τ : ℝ) (n : Fin N) :
    suffixGainSum net τ n =
      ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ n ≤ i), TauCeti.decSort (gainCoeff net τ) i :=
  rfl

/-- Argument `b_n(\tau)` of the lower real Lambert `W` branch `\mathcal{W}_{-1}` in Eq. (15)
``. -/
noncomputable def lambertArg {N : ℕ} (net : WflNetwork N) (τ : ℝ) (n : Fin N) : ℝ :=
  -((2 : ℝ) ^ (-((((N - n.val : ℕ) : ℝ) * net.modelSize * net.noisePsd) /
      suffixGainSum net τ n))) *
    ((((N - n.val : ℕ) : ℝ) * net.modelSize) * net.noisePsd * Real.log 2) /
    suffixGainSum net τ n

/-- Definitional unfolding of `lambertArg`. -/
theorem lambertArg_def {N : ℕ} (net : WflNetwork N) (τ : ℝ) (n : Fin N) :
    lambertArg net τ n =
      -((2 : ℝ) ^ (-((((N - n.val : ℕ) : ℝ) * net.modelSize * net.noisePsd) /
          suffixGainSum net τ n))) *
        ((((N - n.val : ℕ) : ℝ) * net.modelSize) * net.noisePsd * Real.log 2) /
        suffixGainSum net τ n :=
  rfl

/-- Per-constraint closed-form transmission duration `t_n^*(\tau)` inside the maximum in Eq. (15)
``. -/
noncomputable def branchOptTime {N : ℕ} (net : WflNetwork N) (τ : ℝ) (n : Fin N) : ℝ :=
  -((((N - n.val : ℕ) : ℝ) * net.modelSize) * Real.log 2 * suffixGainSum net τ n) /
    (net.bandwidth *
      ((((N - n.val : ℕ) : ℝ) * net.modelSize) * net.noisePsd * Real.log 2 +
        Real.lambertWNeg (lambertArg net τ n) * suffixGainSum net τ n))

/-- Definitional unfolding of `branchOptTime`. -/
theorem branchOptTime_def {N : ℕ} (net : WflNetwork N) (τ : ℝ) (n : Fin N) :
    branchOptTime net τ n =
      -((((N - n.val : ℕ) : ℝ) * net.modelSize) * Real.log 2 * suffixGainSum net τ n) /
        (net.bandwidth *
          ((((N - n.val : ℕ) : ℝ) * net.modelSize) * net.noisePsd * Real.log 2 +
            Real.lambertWNeg (lambertArg net τ n) * suffixGainSum net τ n)) :=
  rfl

/-- Closed-form optimal transmission duration `t^*(\tau)` for fixed `\tau` from Lemma 1
``. -/
noncomputable def optTransmissionTime {N : ℕ} (net : WflNetwork N) (τ : ℝ) : ℝ :=
  if hN : 0 < N then
    Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (branchOptTime net τ)
  else 0

/-- Definitional unfolding of `optTransmissionTime`. -/
theorem optTransmissionTime_def {N : ℕ} (net : WflNetwork N) (τ : ℝ) :
    optTransmissionTime net τ =
      if hN : 0 < N then
        Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (branchOptTime net τ)
      else 0 :=
  rfl

/-- Total WFL round delay `T(\tau) = \tau + t^*(\tau)` as a function of local computation time
`\tau`. -/
noncomputable def totalDelay {N : ℕ} (net : WflNetwork N) (τ : ℝ) : ℝ :=
  τ + optTransmissionTime net τ

/-- Definitional unfolding of `totalDelay`. -/
theorem totalDelay_def {N : ℕ} (net : WflNetwork N) (τ : ℝ) :
    totalDelay net τ = τ + optTransmissionTime net τ :=
  rfl

private lemma rateOfDuration_lt_asymptote {B N₀ s t : ℝ} (hB : 0 < B) (hN₀ : 0 < N₀)
    (hs : 0 < s) (ht : 0 < t) :
    B * t * Real.logb 2 (1 + s / (t * B * N₀)) < s / (N₀ * Real.log 2) := by
  set u : ℝ := s / (t * B * N₀)
  have hu : 0 < u := div_pos hs (mul_pos (mul_pos ht hB) hN₀)
  have hexp : 1 + u < Real.exp u := by linarith [Real.add_one_lt_exp hu.ne']
  have hlog : Real.log (1 + u) < u := by
    simpa [Real.log_exp] using Real.log_lt_log (by positivity) hexp
  rw [Real.logb]
  have hid : s / (N₀ * Real.log 2) = B * t * (u / Real.log 2) := by
    dsimp only [u]
    field_simp [ht.ne', hB.ne', hN₀.ne', (Real.log_pos one_lt_two).ne']
  rw [hid]
  exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hlog (Real.log_pos one_lt_two))
    (mul_pos hB ht)

/-- For `0 < B`, `0 < N_0`, and `0 < s`, the `MAC` rate functional
`t \mapsto B t \log_2(1 + s / (t B N_0))` is strictly increasing on `(0, +\infty)` (Eq. (17)). -/
theorem strictMonoOn_rateOfDuration {B N₀ s : ℝ} (hB : 0 < B) (hN₀ : 0 < N₀) (hs : 0 < s) :
    StrictMonoOn (fun t : ℝ ↦ B * t * Real.logb 2 (1 + s / (t * B * N₀))) (Set.Ioi 0) := by
  have hfun : (fun t : ℝ ↦ B * t * Real.logb 2 (1 + s / (t * B * N₀))) =
      fun t : ℝ ↦ (B / Real.log 2) * (t * Real.log (1 + s / (t * B * N₀))) := by
    ext t
    rw [Real.logb]
    ring
  rw [hfun]
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
  · refine ContinuousOn.const_smul ?_ (B / Real.log 2)
    refine ContinuousOn.mul continuousOn_id (ContinuousOn.log ?_ ?_)
    · refine continuousOn_const.add (ContinuousOn.div continuousOn_const ?_ ?_)
      · exact (continuousOn_id.mul continuousOn_const).mul continuousOn_const
      · intro t ht
        have ht0 : 0 < t := Set.mem_Ioi.mp ht
        positivity
    · intro t ht
      have ht0 : 0 < t := Set.mem_Ioi.mp ht
      positivity
  · rw [interior_Ioi]
    intro t ht
    have ht0 : 0 < t := Set.mem_Ioi.mp ht
    set u : ℝ := s / (t * B * N₀)
    have hu : 0 < u := div_pos hs (mul_pos (mul_pos ht0 hB) hN₀)
    have h1u : 0 < 1 + u := by positivity
    have hd_u : HasDerivAt (fun x : ℝ ↦ 1 + s / (x * B * N₀))
        (-(s / (t ^ 2 * B * N₀))) t := by
      have hid : (fun x : ℝ ↦ 1 + s / (x * B * N₀)) =
          fun x : ℝ ↦ 1 + (s / (B * N₀)) * x⁻¹ := by
        ext x
        ring
      rw [hid]
      have hd := ((hasDerivAt_inv ht0.ne').const_mul (s / (B * N₀))).const_add 1
      convert hd using 1
      field_simp [ht0.ne', hB.ne', hN₀.ne']
    have hd_log : HasDerivAt (fun x : ℝ ↦ Real.log (1 + s / (x * B * N₀)))
        (-(s / (t ^ 2 * B * N₀)) / (1 + u)) t := hd_u.log h1u.ne'
    have hd_prod : HasDerivAt (fun x : ℝ ↦ x * Real.log (1 + s / (x * B * N₀)))
        (1 * Real.log (1 + u) + t * (-(s / (t ^ 2 * B * N₀)) / (1 + u))) t :=
      (hasDerivAt_id t).mul hd_log
    have hd_all := hd_prod.const_mul (B / Real.log 2)
    rw [hd_all.deriv]
    have hsimp : 1 * Real.log (1 + u) + t * (-(s / (t ^ 2 * B * N₀)) / (1 + u)) =
        Real.log (1 + u) - u / (1 + u) := by
      dsimp only [u]
      field_simp [ht0.ne', hB.ne', hN₀.ne', h1u.ne']
      ring
    rw [hsimp]
    have hneg : (-u / (1 + u)) ≠ 0 := div_ne_zero (neg_ne_zero.mpr hu.ne') h1u.ne'
    have hexp : -u / (1 + u) + 1 < Real.exp (-u / (1 + u)) := Real.add_one_lt_exp hneg
    have h1u_inv : -u / (1 + u) + 1 = (1 + u)⁻¹ := by
      field_simp [h1u.ne']
      ring
    rw [h1u_inv] at hexp
    have hlog_lt := Real.log_lt_log (inv_pos.mpr h1u) hexp
    rw [Real.log_inv, Real.log_exp, neg_div] at hlog_lt
    have hpos_diff : 0 < Real.log (1 + u) - u / (1 + u) := by linarith
    exact mul_pos (div_pos hB (Real.log_pos one_lt_two)) hpos_diff

private lemma suffixGainSum_pos_of_feasibleAt {N : ℕ} {net : WflNetwork N} [IsWellPosed net]
    {τ : ℝ} (hτ : FeasibleAt net τ) (n : Fin N) :
    0 < suffixGainSum net τ n := by
  rw [feasibleAt_iff] at hτ
  rw [suffixGainSum_def]
  have hzn : (0 : ℝ) < ((N - n.val : ℕ) : ℝ) * net.modelSize * net.noisePsd * Real.log 2 :=
    mul_pos (mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt n.isLt))
      (IsWellPosed.modelSize_pos (net := net))) (IsWellPosed.noisePsd_pos (net := net)))
      (Real.log_pos one_lt_two)
  exact hzn.trans (hτ.2 n)

private lemma lambertArg_eq_neg_alpha_mul_exp {N : ℕ} (net : WflNetwork N) [IsWellPosed net]
    {τ : ℝ} (hτ : FeasibleAt net τ) (n : Fin N) :
    let α := (((N - n.val : ℕ) : ℝ) * net.modelSize * net.noisePsd * Real.log 2) /
      suffixGainSum net τ n
    lambertArg net τ n = (-α) * Real.exp (-α) := by
  intro α
  have hs : 0 < suffixGainSum net τ n := suffixGainSum_pos_of_feasibleAt hτ n
  rw [lambertArg_def]
  have hrpow : (2 : ℝ) ^ (-((((N - n.val : ℕ) : ℝ) * net.modelSize * net.noisePsd) /
      suffixGainSum net τ n)) = Real.exp (-α) := by
    rw [Real.rpow_def_of_pos two_pos]
    congr 1
    dsimp only [α]
    ring
  rw [hrpow]
  dsimp only [α]
  ring

/-- When `FeasibleAt net \tau` holds, `lambertArg net \tau n` lies strictly inside `(-e^{-1}, 0)`,
the open domain of the secondary real Lambert `W` branch `\mathcal{W}_{-1}`. -/
theorem lambertArg_mem_Ioo {N : ℕ} {net : WflNetwork N} [IsWellPosed net]
    {τ : ℝ} (hτ : FeasibleAt net τ) (n : Fin N) :
    lambertArg net τ n ∈ Set.Ioo (-Real.exp (-1)) 0 := by
  set z : ℝ := ((N - n.val : ℕ) : ℝ) * net.modelSize
  set s : ℝ := suffixGainSum net τ n
  set α : ℝ := (z * net.noisePsd * Real.log 2) / s
  have hz : 0 < z := mul_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt n.isLt))
    (IsWellPosed.modelSize_pos (net := net))
  have hs : 0 < s := suffixGainSum_pos_of_feasibleAt hτ n
  have hα_pos : 0 < α := div_pos
    (mul_pos (mul_pos hz (IsWellPosed.noisePsd_pos (net := net))) (Real.log_pos one_lt_two)) hs
  have hα_lt : α < 1 := (div_lt_one hs).mpr (((feasibleAt_iff net τ).mp hτ).2 n)
  rw [lambertArg_eq_neg_alpha_mul_exp net hτ n]
  refine ⟨?_, mul_neg_of_neg_of_pos (neg_lt_zero.mpr hα_pos) (Real.exp_pos (-α))⟩
  have hne : α - 1 ≠ 0 := by linarith
  have hexp : α < Real.exp (α - 1) := by linarith [Real.add_one_lt_exp hne]
  have hmul : α * Real.exp (-α) < Real.exp (α - 1) * Real.exp (-α) :=
    mul_lt_mul_of_pos_right hexp (Real.exp_pos (-α))
  rw [← Real.exp_add, show (α - 1) + (-α) = (-1 : ℝ) by ring] at hmul
  linarith

private lemma branchOptTime_ratio_pos {N : ℕ} {net : WflNetwork N} [IsWellPosed net]
    {τ : ℝ} (hτ : FeasibleAt net τ) (n : Fin N) :
    let z : ℝ := ((N - n.val : ℕ) : ℝ) * net.modelSize
    let s : ℝ := suffixGainSum net τ n
    let α : ℝ := (z * net.noisePsd * Real.log 2) / s
    let x : ℝ := -α - Real.lambertWNeg (lambertArg net τ n)
    0 < x ∧ Real.exp x = 1 + x / α ∧
      branchOptTime net τ n = (z * Real.log 2) / (net.bandwidth * x) := by
  intro z s α x
  have hz : 0 < z := mul_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt n.isLt))
    (IsWellPosed.modelSize_pos (net := net))
  have hs : 0 < s := suffixGainSum_pos_of_feasibleAt hτ n
  have hN₀ : 0 < net.noisePsd := IsWellPosed.noisePsd_pos (net := net)
  have hB : 0 < net.bandwidth := IsWellPosed.bandwidth_pos (net := net)
  have hα_pos : 0 < α := div_pos (mul_pos (mul_pos hz hN₀) (Real.log_pos one_lt_two)) hs
  have hα_lt : α < 1 := (div_lt_one hs).mpr (((feasibleAt_iff net τ).mp hτ).2 n)
  have hmem := lambertArg_mem_Ioo hτ n
  have hltW := Real.lambertWNeg_lt_lambertW hmem.1 hmem.2
  have harg : lambertArg net τ n = (-α) * Real.exp (-α) :=
    lambertArg_eq_neg_alpha_mul_exp net hτ n
  have hW0 : Real.lambertW (lambertArg net τ n) = -α := by
    rw [harg]
    exact Real.lambertW_mul_exp_self (by linarith)
  have hx_pos : 0 < x := by
    dsimp only [x]
    linarith
  have hWneg : Real.lambertWNeg (lambertArg net τ n) = -(x + α) := by
    dsimp only [x]
    ring
  have hmul_exp := Real.lambertWNeg_mul_exp hmem.1.le hmem.2
  rw [hWneg, harg] at hmul_exp
  have hexp_eq : Real.exp x = 1 + x / α := by
    have hexp_add : Real.exp (-(x + α)) = Real.exp (-x) * Real.exp (-α) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp_add] at hmul_exp
    have h1 : (x + α) * Real.exp (-x) = α := by
      apply mul_right_cancel₀ (Real.exp_ne_zero (-α))
      linarith
    have hexp_x : Real.exp x = (Real.exp (-x))⁻¹ := by rw [Real.exp_neg, inv_inv]
    rw [hexp_x, ← one_div, div_eq_iff (Real.exp_ne_zero (-x))]
    have hdiv : (1 + x / α) * Real.exp (-x) = ((x + α) * Real.exp (-x)) / α := by
      field_simp [hα_pos.ne']
      ring
    rw [hdiv, h1, div_self hα_pos.ne']
  have hbranch : branchOptTime net τ n = (z * Real.log 2) / (net.bandwidth * x) := by
    rw [branchOptTime_def]
    change -(z * Real.log 2 * s) /
        (net.bandwidth * (z * net.noisePsd * Real.log 2 +
          Real.lambertWNeg (lambertArg net τ n) * s)) =
      (z * Real.log 2) / (net.bandwidth * x)
    have hz_eq : z * net.noisePsd * Real.log 2 = α * s := by
      dsimp only [α]
      field_simp [hs.ne']
    have hden : z * net.noisePsd * Real.log 2 +
        Real.lambertWNeg (lambertArg net τ n) * s = -s * x := by
      rw [hz_eq]
      dsimp only [x]
      ring
    rw [hden]
    field_simp [hs.ne', hB.ne', hx_pos.ne']
  exact ⟨hx_pos, hexp_eq, hbranch⟩

/-- Positivity of `branchOptTime net \tau n` when `FeasibleAt net \tau`. -/
theorem branchOptTime_pos {N : ℕ} {net : WflNetwork N} [IsWellPosed net]
    {τ : ℝ} (hτ : FeasibleAt net τ) (n : Fin N) :
    0 < branchOptTime net τ n := by
  obtain ⟨hx_pos, _, hbranch⟩ := branchOptTime_ratio_pos hτ n
  rw [hbranch]
  have hz : 0 < ((N - n.val : ℕ) : ℝ) * net.modelSize :=
    mul_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt n.isLt)) (IsWellPosed.modelSize_pos (net := net))
  exact div_pos (mul_pos hz (Real.log_pos one_lt_two))
    (mul_pos (IsWellPosed.bandwidth_pos (net := net)) hx_pos)

/-- Positivity of `optTransmissionTime net \tau` when `FeasibleAt net \tau`. -/
theorem optTransmissionTime_pos {N : ℕ} {net : WflNetwork N} [IsWellPosed net]
    {τ : ℝ} (hτ : FeasibleAt net τ) :
    0 < optTransmissionTime net τ := by
  have hN : 0 < N := IsWellPosed.n_pos (net := net)
  rw [optTransmissionTime_def, dite_eq_left hN]
  let n₀ : Fin N := ⟨0, hN⟩
  exact lt_of_lt_of_le (branchOptTime_pos hτ n₀)
    (Finset.le_sup' (branchOptTime net τ) (Finset.mem_univ n₀))

/-- Strict positivity of transmission time gives `\tau < totalDelay net \tau` when
`FeasibleAt net \tau`. -/
theorem totalDelay_gt {N : ℕ} {net : WflNetwork N} [IsWellPosed net]
    {τ : ℝ} (hτ : FeasibleAt net τ) :
    τ < totalDelay net τ := by
  rw [totalDelay_def]
  linarith [optTransmissionTime_pos hτ]

private lemma branchOptTime_cmp_iff {N : ℕ} {net : WflNetwork N} [IsWellPosed net]
    {τ : ℝ} (hτ : FeasibleAt net τ) (n : Fin N) {t : ℝ} (ht : 0 < t) :
    let z : ℝ := ((N - n.val : ℕ) : ℝ) * net.modelSize
    let s : ℝ := suffixGainSum net τ n
    let r : ℝ := net.bandwidth * t * Real.logb 2 (1 + s / (t * net.bandwidth * net.noisePsd))
    (branchOptTime net τ n ≤ t ↔ z ≤ r) ∧ (branchOptTime net τ n < t ↔ z < r) := by
  intro z s r
  obtain ⟨hx₀, hexp_x₀, hbranch'⟩ := branchOptTime_ratio_pos hτ n
  have hz : 0 < z := mul_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt n.isLt))
    (IsWellPosed.modelSize_pos (net := net))
  have hs : 0 < s := suffixGainSum_pos_of_feasibleAt hτ n
  have hN₀ : 0 < net.noisePsd := IsWellPosed.noisePsd_pos (net := net)
  have hB : 0 < net.bandwidth := IsWellPosed.bandwidth_pos (net := net)
  set α : ℝ := (z * net.noisePsd * Real.log 2) / s
  have hα_pos : 0 < α := div_pos (mul_pos (mul_pos hz hN₀) (Real.log_pos one_lt_two)) hs
  set x : ℝ := (z * Real.log 2) / (net.bandwidth * t)
  have hx : 0 < x := div_pos (mul_pos hz (Real.log_pos one_lt_two)) (mul_pos hB ht)
  set x₀ : ℝ := -α - Real.lambertWNeg (lambertArg net τ n)
  let φ : ℝ → ℝ := fun y ↦ Real.exp y - (1 + y / α)
  have hφ_conv : StrictConvexOn ℝ Set.univ φ := by
    refine StrictConvexOn.add_convexOn strictConvexOn_exp ?_
    refine ⟨convex_univ, fun u _ v _ a b _ _ hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have h : -(1 + (a * u + b * v) / α) = a * -(1 + u / α) + b * -(1 + v / α) := by
      have hab' : 1 = a + b := hab.symm
      calc -(1 + (a * u + b * v) / α)
          = -((a + b) + (a * u + b * v) / α) := by rw [← hab']
        _ = a * -(1 + u / α) + b * -(1 + v / α) := by ring
    rw [h]
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφx₀ : φ x₀ = 0 := by
    dsimp only [φ]
    linarith
  have hφ_neg_of_lt : ∀ y : ℝ, 0 < y → y < x₀ → φ y < 0 := by
    intro y hy hyx₀
    have hopen : y ∈ openSegment ℝ 0 x₀ := by
      rw [openSegment_eq_Ioo hx₀]
      exact ⟨hy, hyx₀⟩
    obtain ⟨a, b, ha, hb, hab, hy_eq⟩ := hopen
    have hlt_seg := hφ_conv.2 (Set.mem_univ 0) (Set.mem_univ x₀) hx₀.ne ha hb hab
    simp only [smul_eq_mul, mul_zero, zero_add] at hy_eq hlt_seg
    rw [hy_eq, hφ0, hφx₀, mul_zero, mul_zero, add_zero] at hlt_seg
    exact hlt_seg
  have hφ_le_iff : φ x ≤ 0 ↔ x ≤ x₀ := by
    constructor
    · intro hφx
      by_contra hlt
      push Not at hlt
      have hopen : x₀ ∈ openSegment ℝ 0 x := by
        rw [openSegment_eq_Ioo hx]
        exact ⟨hx₀, hlt⟩
      obtain ⟨a, b, ha, hb, hab, hx₀_eq⟩ := hopen
      have hlt_seg := hφ_conv.2 (Set.mem_univ 0) (Set.mem_univ x) hx.ne ha hb hab
      simp only [smul_eq_mul, mul_zero, zero_add] at hx₀_eq hlt_seg
      rw [hx₀_eq, hφx₀, hφ0, mul_zero, zero_add] at hlt_seg
      have hmul : b * φ x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb.le hφx
      linarith
    · intro hle
      rcases eq_or_lt_of_le hle with hEq | hlt
      · rw [hEq, hφx₀]
      · exact (hφ_neg_of_lt x hx hlt).le
  have hφ_lt_iff : φ x < 0 ↔ x < x₀ := by
    rw [lt_iff_le_and_ne, lt_iff_le_and_ne, hφ_le_iff]
    refine and_congr_right fun hle ↦ not_congr ⟨fun h0 ↦ ?_, fun hEq ↦ hEq ▸ hφx₀⟩
    rcases eq_or_lt_of_le hle with hEq | hlt
    · exact hEq
    · exact absurd h0 (hφ_neg_of_lt x hx hlt).ne
  have hs_ratio : s / (t * net.bandwidth * net.noisePsd) = x / α := by
    dsimp only [x, α]
    field_simp [ht.ne', hB.ne', hN₀.ne', hs.ne', (Real.log_pos one_lt_two).ne']
  have hr_eq : r = (z / x) * Real.log (1 + x / α) := by
    dsimp only [r]
    rw [hs_ratio, Real.logb]
    dsimp only [x]
    field_simp [ht.ne', hB.ne', (Real.log_pos one_lt_two).ne']
  have h1xα : 0 < 1 + x / α := by positivity
  have hz_le_iff : z ≤ r ↔ φ x ≤ 0 := by
    rw [hr_eq, show (z / x) * Real.log (1 + x / α) = z * (Real.log (1 + x / α) / x) by ring]
    conv_lhs => lhs; rw [← mul_one z]
    rw [mul_le_mul_iff_right₀ hz, one_le_div hx, ← Real.exp_le_exp, Real.exp_log h1xα]
    dsimp only [φ]
    constructor <;> intro h <;> linarith
  have hz_lt_iff : z < r ↔ φ x < 0 := by
    rw [hr_eq, show (z / x) * Real.log (1 + x / α) = z * (Real.log (1 + x / α) / x) by ring]
    conv_lhs => lhs; rw [← mul_one z]
    rw [mul_lt_mul_iff_right₀ hz, one_lt_div hx, ← Real.exp_lt_exp, Real.exp_log h1xα]
    dsimp only [φ]
    constructor <;> intro h <;> linarith
  have hx_def : t = (z * Real.log 2) / (net.bandwidth * x) := by
    dsimp only [x]
    field_simp [ht.ne', hB.ne']
  have hnum : 0 < z * Real.log 2 := mul_pos hz (Real.log_pos one_lt_two)
  have ht_le_iff : branchOptTime net τ n ≤ t ↔ x ≤ x₀ := by
    rw [hbranch']
    conv_lhs => rhs; rw [hx_def]
    rw [div_le_div_iff_of_pos_left hnum (mul_pos hB hx₀) (mul_pos hB hx)]
    exact mul_le_mul_iff_right₀ hB
  have ht_lt_iff : branchOptTime net τ n < t ↔ x < x₀ := by
    rw [hbranch']
    conv_lhs => rhs; rw [hx_def]
    rw [div_lt_div_iff_of_pos_left hnum (mul_pos hB hx₀) (mul_pos hB hx)]
    exact mul_lt_mul_iff_right₀ hB
  exact ⟨ht_le_iff.trans (hφ_le_iff.symm.trans hz_le_iff.symm),
    ht_lt_iff.trans (hφ_lt_iff.symm.trans hz_lt_iff.symm)⟩

/-- Exact root identity for each branch `branchOptTime net \tau n` in Eq. (15) ``.
-/
theorem rateOfDuration_eq_at_branchOptTime {N : ℕ} {net : WflNetwork N} [IsWellPosed net]
    {τ : ℝ} (hτ : FeasibleAt net τ) (n : Fin N) :
    net.bandwidth * branchOptTime net τ n *
        Real.logb 2
          (1 + suffixGainSum net τ n / (branchOptTime net τ n * net.bandwidth * net.noisePsd)) =
      ((N - n.val : ℕ) : ℝ) * net.modelSize := by
  have hcmp := branchOptTime_cmp_iff hτ n (branchOptTime_pos hτ n)
  exact le_antisymm (not_lt.mp fun hlt ↦ (hcmp.2.mpr hlt).ne rfl) (hcmp.1.mp le_rfl)

/-- Equivalence `branchOptTime net \tau n \le t` with the `n`-th suffix rate constraint for `t > 0`.
-/
theorem branchOptTime_le_iff {N : ℕ} {net : WflNetwork N} [IsWellPosed net]
    {τ : ℝ} (hτ : FeasibleAt net τ) (n : Fin N) {t : ℝ} (ht : 0 < t) :
    branchOptTime net τ n ≤ t ↔
      ((N - n.val : ℕ) : ℝ) * net.modelSize ≤
        net.bandwidth * t *
          Real.logb 2 (1 + suffixGainSum net τ n / (t * net.bandwidth * net.noisePsd)) :=
  (branchOptTime_cmp_iff hτ n ht).1

/-- Strict equivalence `branchOptTime net \tau n < t` with the strict `n`-th suffix rate constraint
for `t > 0`. -/
theorem branchOptTime_lt_iff {N : ℕ} {net : WflNetwork N} [IsWellPosed net]
    {τ : ℝ} (hτ : FeasibleAt net τ) (n : Fin N) {t : ℝ} (ht : 0 < t) :
    branchOptTime net τ n < t ↔
      ((N - n.val : ℕ) : ℝ) * net.modelSize <
        net.bandwidth * t *
          Real.logb 2 (1 + suffixGainSum net τ n / (t * net.bandwidth * net.noisePsd)) :=
  (branchOptTime_cmp_iff hτ n ht).2

/-- **Lemma 1 (``, Eq. (15))**: for any `\tau` with `FeasibleAt net \tau` and any
`t : \mathbb{R}`, `SortedSuffixFeasible net \tau t` holds if and only if
`optTransmissionTime net \tau \le t`. -/
theorem sortedSuffixFeasible_iff_optTransmissionTime_le {N : ℕ} {net : WflNetwork N}
    [IsWellPosed net] {τ : ℝ} (hτ : FeasibleAt net τ) (t : ℝ) :
    SortedSuffixFeasible net τ t ↔ optTransmissionTime net τ ≤ t := by
  have hN : 0 < N := IsWellPosed.n_pos (net := net)
  rw [sortedSuffixFeasible_iff, optTransmissionTime_def, dite_eq_left hN]
  constructor
  · rintro ⟨ht, hsuf⟩
    refine Finset.sup'_le _ _ fun n _ ↦ ?_
    rw [branchOptTime_le_iff hτ n ht]
    simpa only [suffixGainSum_def] using hsuf n
  · intro hle
    have ht : 0 < t := lt_of_lt_of_le (by
      have hopt := optTransmissionTime_pos hτ
      rw [optTransmissionTime_def, dite_eq_left hN] at hopt
      exact hopt) hle
    refine ⟨ht, fun n ↦ ?_⟩
    rw [← suffixGainSum_def, ← branchOptTime_le_iff hτ n ht]
    exact le_trans (Finset.le_sup' (branchOptTime net τ) (Finset.mem_univ n)) hle

/-- Attainment in Lemma 1 (``): `optTransmissionTime net \tau` satisfies
`SortedSuffixFeasible net \tau (optTransmissionTime net \tau)`. -/
theorem sortedSuffixFeasible_optTransmissionTime {N : ℕ} {net : WflNetwork N} [IsWellPosed net]
    {τ : ℝ} (hτ : FeasibleAt net τ) :
    SortedSuffixFeasible net τ (optTransmissionTime net τ) :=
  (sortedSuffixFeasible_iff_optTransmissionTime_le hτ (optTransmissionTime net τ)).mpr le_rfl

/-- Minimality in Lemma 1 (``): `optTransmissionTime net \tau` minimizes `t`
subject to `SortedSuffixFeasible net \tau t`. -/
theorem isMinOn_optTransmissionTime {N : ℕ} {net : WflNetwork N} [IsWellPosed net]
    {τ : ℝ} (hτ : FeasibleAt net τ) :
    IsMinOn id {t : ℝ | SortedSuffixFeasible net τ t} (optTransmissionTime net τ) := by
  intro t ht
  exact (sortedSuffixFeasible_iff_optTransmissionTime_le hτ t).mp ht

/-- Every primary feasible tuple `(\tau, t, E)` satisfies `optTransmissionTime net \tau \le t`
(and hence `totalDelay net \tau \le \tau + t`). -/
theorem optTransmissionTime_le_of_primaryFeasible {N : ℕ} {net : WflNetwork N} [IsWellPosed net]
    {τ t : ℝ} {E : Fin N → ℝ} (hτ : FeasibleAt net τ) (h : PrimaryFeasible net τ t E) :
    optTransmissionTime net τ ≤ t := by
  rw [← sortedSuffixFeasible_iff_optTransmissionTime_le hτ t,
    sortedSuffixFeasible_iff_exists_primaryFeasible hτ.1]
  exact ⟨E, h⟩

/-- Any `\tau \ge \tau_{\mathrm{low}}` admitting a suffix-feasible transmission time `t` satisfies
`FeasibleAt net \tau`. -/
theorem feasibleAt_of_sortedSuffixFeasible {N : ℕ} {net : WflNetwork N} [IsWellPosed net]
    {τ t : ℝ} (hτ : tauLow net ≤ τ) (h : SortedSuffixFeasible net τ t) :
    FeasibleAt net τ := by
  rw [sortedSuffixFeasible_iff] at h
  rcases h with ⟨ht, hsuf⟩
  rw [feasibleAt_iff]
  refine ⟨hτ, fun n ↦ ?_⟩
  rw [← suffixGainSum_def]
  have hzn : (0 : ℝ) < ((N - n.val : ℕ) : ℝ) * net.modelSize :=
    mul_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt n.isLt)) (IsWellPosed.modelSize_pos (net := net))
  have hs_nn : 0 ≤ suffixGainSum net τ n := by
    rw [suffixGainSum_def]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rw [TauCeti.decSort_eq_comp_sortDesc]
    exact gainCoeff_nonneg_of_tauLow_le hτ _
  rcases eq_or_lt_of_le hs_nn with hs0 | hs_pos
  · have hn := hsuf n
    rw [← suffixGainSum_def, ← hs0] at hn
    simp only [zero_div, add_zero, Real.logb_one, mul_zero] at hn
    linarith
  · have hasymp := rateOfDuration_lt_asymptote (IsWellPosed.bandwidth_pos (net := net))
      (IsWellPosed.noisePsd_pos (net := net)) hs_pos ht
    have hn := hsuf n
    rw [← suffixGainSum_def] at hn
    have hlt : ((N - n.val : ℕ) : ℝ) * net.modelSize <
        suffixGainSum net τ n / (net.noisePsd * Real.log 2) :=
      lt_of_le_of_lt hn hasymp
    have hden : 0 < net.noisePsd * Real.log 2 :=
      mul_pos (IsWellPosed.noisePsd_pos (net := net)) (Real.log_pos one_lt_two)
    rw [mul_assoc]
    exact (lt_div_iff₀ hden).mp hlt

/-- Every primary feasible tuple `(\tau, t, E)` satisfies `FeasibleAt net \tau`. -/
theorem feasibleAt_of_primaryFeasible {N : ℕ} {net : WflNetwork N} [IsWellPosed net]
    {τ t : ℝ} {E : Fin N → ℝ} (h : PrimaryFeasible net τ t E) :
    FeasibleAt net τ := by
  have hτ : tauLow net ≤ τ := tauLow_le_of_primaryFeasible h
  have hsuf : SortedSuffixFeasible net τ t :=
    (sortedSuffixFeasible_iff_exists_primaryFeasible hτ).mpr ⟨E, h⟩
  exact feasibleAt_of_sortedSuffixFeasible hτ hsuf

/-- Sharp infeasibility converse: whenever `\tau_{\mathrm{low}} \le \tau` and
`\neg FeasibleAt net \tau`, no transmission duration `t` satisfies `SortedSuffixFeasible net \tau t`
(nor `PrimaryFeasible`). -/
theorem not_exists_sortedSuffixFeasible_of_not_feasibleAt {N : ℕ} {net : WflNetwork N}
    [IsWellPosed net] {τ : ℝ} (hτ : tauLow net ≤ τ) (hnf : ¬ FeasibleAt net τ) :
    ¬ ∃ t : ℝ, SortedSuffixFeasible net τ t := by
  rintro ⟨t, ht⟩
  exact hnf (feasibleAt_of_sortedSuffixFeasible hτ ht)

/-- When `minCompTimeFreq net \le minCompTimeEnergy net`, the bottleneck user's saturated energy
vanishes at `\tau = \tau_{\mathrm{low}}`, so `\neg FeasibleAt net (tauLow net)`. -/
theorem not_feasibleAt_tauLow_of_minCompTimeFreq_le {N : ℕ} (net : WflNetwork N)
    [IsWellPosed net] (hle : minCompTimeFreq net ≤ minCompTimeEnergy net) :
    ¬ FeasibleAt net (tauLow net) := by
  have hN : 0 < N := IsWellPosed.n_pos (net := net)
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  let g_tau : Fin N → ℝ := fun n ↦ Real.sqrt
    (net.switchedCap * (net.cyclesPerSample n ^ 3 * net.dataSamples n ^ 3) / net.maxEnergy n)
  have htau : tauLow net = Finset.univ.sup' hne g_tau := by
    rw [tauLow_def, max_eq_right hle, minCompTimeEnergy_def, dite_eq_left hN]
  obtain ⟨n₀, _, hn₀⟩ := Finset.exists_mem_eq_sup' hne g_tau
  have htau_pos : 0 < tauLow net := tauLow_pos net
  have hE0 : optEnergy net (tauLow net) n₀ = 0 := by
    rw [optEnergy_def, localCompEnergyOfTime_def, htau, hn₀]
    have hnum_nn : 0 ≤ net.switchedCap *
        (net.cyclesPerSample n₀ ^ 3 * net.dataSamples n₀ ^ 3) / net.maxEnergy n₀ :=
      div_nonneg (mul_nonneg (IsWellPosed.switchedCap_pos (net := net)).le
        (mul_nonneg (pow_nonneg (IsWellPosed.cyclesPerSample_pos n₀).le 3)
          (pow_nonneg (IsWellPosed.dataSamples_pos n₀).le 3)))
        (IsWellPosed.maxEnergy_pos n₀).le
    change net.maxEnergy n₀ -
      net.switchedCap * (net.cyclesPerSample n₀ ^ 3 * net.dataSamples n₀ ^ 3) /
        (g_tau n₀) ^ 2 = 0
    dsimp only [g_tau]
    rw [Real.sq_sqrt hnum_nn]
    have hEmax : net.maxEnergy n₀ ≠ 0 := (IsWellPosed.maxEnergy_pos (net := net) n₀).ne'
    have hζ : net.switchedCap ≠ 0 := (IsWellPosed.switchedCap_pos (net := net)).ne'
    have hc : net.cyclesPerSample n₀ ≠ 0 := (IsWellPosed.cyclesPerSample_pos (net := net) n₀).ne'
    have hD : net.dataSamples n₀ ≠ 0 := (IsWellPosed.dataSamples_pos (net := net) n₀).ne'
    field_simp [hEmax, hζ, hc, hD]
    ring
  have hA0 : gainCoeff net (tauLow net) n₀ = 0 := by
    rw [gainCoeff_def, hE0, zero_mul]
  let nLast : Fin N := ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
  have hdec_last_le : TauCeti.decSort (gainCoeff net (tauLow net)) nLast ≤ 0 := by
    have hmin_le : TauCeti.incSort (gainCoeff net (tauLow net)) ⟨0, hN⟩ ≤
        gainCoeff net (tauLow net) n₀ :=
      TauCeti.incSort_zero_le (gainCoeff net (tauLow net)) hN n₀
    rw [hA0] at hmin_le
    have hrev_eq : TauCeti.decSort (gainCoeff net (tauLow net)) nLast =
        TauCeti.incSort (gainCoeff net (tauLow net)) ⟨0, hN⟩ := by
      rw [TauCeti.decSort_def]
      change TauCeti.incSort (gainCoeff net (tauLow net)) nLast.rev =
        TauCeti.incSort (gainCoeff net (tauLow net)) ⟨0, hN⟩
      have hnrev : nLast.rev = ⟨0, hN⟩ := by
        apply Fin.ext
        simp only [nLast, Fin.val_rev]
        omega
      rw [hnrev]
    linarith
  have hsuf_last_le : suffixGainSum net (tauLow net) nLast ≤ 0 := by
    rw [suffixGainSum_def]
    have hfilt : Finset.univ.filter (fun i : Fin N ↦ nLast ≤ i) = {nLast} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
        Fin.le_def, nLast]
      omega
    rw [hfilt, Finset.sum_singleton]
    exact hdec_last_le
  intro hfeas
  have hpos := suffixGainSum_pos_of_feasibleAt hfeas nLast
  linarith

end Papers.arxiv_2104_12005
