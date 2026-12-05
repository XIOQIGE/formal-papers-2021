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

public import Papers.arxiv_2104_12005.Defs

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compute-then-Transmit NOMA: System Model and MAC Polymatroid Theory

Formalization of Section 2 of `arXiv:2104.12005v1` (*Wireless Federated Learning (WFL) for 6G
Networks -- Part II: The Compute-then-Transmit NOMA Paradigm*):

1. **Local computation model (Eqs. (1)–(3))**: equivalence between CPU-frequency and time-duration
   parameterizations of local iteration energy and strict antitonicity in `\tau`.
2. **Uplink NOMA with Fixed Decoding Order (`FDO`, Eq. (4))**: equivalence between power-ratio and
   energy-ratio `SINR` forms and nonnegativity of achievable rates.
3. **Gaussian `MAC` capacity region and polymatroid structure (Eq. (5), ``)**:
   monotonicity and submodularity of the `MAC` sum-capacity set function, inclusion of every `FDO`
   decoding-order corner point inside ``, convexity of ``, and full
   time-sharing (`TS`) achievability showing that every nonnegative payload tuple in ``
   is an exact finite convex combination of `FDO`-achievable rate tuples.

## Main declarations

* `Papers.arxiv_2104_12005.localCompEnergy_eq_of_time`,
  `Papers.arxiv_2104_12005.localCompTime_of_energy`,
  `Papers.arxiv_2104_12005.strictAntiOn_localCompEnergyOfTime`,
  `Papers.arxiv_2104_12005.minCompTimeFreq_le_iff`: local computation time-energy identities,
  strict decreasing monotonicity in `\tau`, and frequency-cap equivalence `\tau \ge a_1`.
* `Papers.arxiv_2104_12005.fdoSinr_eq_energy_form`,
  `Papers.arxiv_2104_12005.fdoRate_nonneg`: uplink `FDO` `SINR` scaling identity
  and nonnegativity.
* `Papers.arxiv_2104_12005.macCapacityBound_empty`,
  `Papers.arxiv_2104_12005.macCapacityBound_nonneg`,
  `Papers.arxiv_2104_12005.inMacCapacityRegion_iff_forall_finset`,
  `Papers.arxiv_2104_12005.macCapacityBound_mono`,
  `Papers.arxiv_2104_12005.macCapacityBound_submodular`: polymatroid rank
  axioms (normalization, monotonicity, submodularity) for the Gaussian `MAC` capacity bound.
* `Papers.arxiv_2104_12005.sum_fdoRate_le_macCapacityBound`,
  `Papers.arxiv_2104_12005.inMacCapacityRegion_of_fdoAchievable`,
  `Papers.arxiv_2104_12005.convex_inMacCapacityRegion`,
  `Papers.arxiv_2104_12005.exists_timeSharing_fdoAchievable`:
  inclusion of `FDO` corner points, convexity of the `MAC` region, and `TS` convex-combination
  achievability of ``.

## Source correspondence

* `FL_NOMA.tex` (`arXiv:2104.12005v1`):
  - Section 2.2, Eqs. (1)–(3) (lines 75–88): `localCompEnergy_eq_of_time`,
    `localCompTime_of_energy`, `strictAntiOn_localCompEnergyOfTime`.
  - Section 2.2.1, Eq. (4) (lines 92–98): `fdoSinr_eq_energy_form`, `fdoRate_nonneg`.
  - Section 2.2.2, Eq. (5) `` (lines 99–104): `macCapacityBound_empty`,
    `macCapacityBound_mono`, `macCapacityBound_submodular`, `inMacCapacityRegion_of_fdoAchievable`,
    `convex_inMacCapacityRegion`, `exists_timeSharing_fdoAchievable`.
  - Section 3 (line 120): `minCompTimeFreq_le_iff`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset
open scoped Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2104_12005

/-! ### 1. Local Computation Energy and Time Identities (Eqs. (1)–(3)) -/

/-- When CPU frequency `f ≠ 0`, `localCompEnergy \zeta c D f` equals
`localCompEnergyOfTime \zeta c D (localCompTime c D f)`. -/
theorem localCompEnergy_eq_of_time (ζ c D : ℝ) {f : ℝ} (hf : f ≠ 0) :
    localCompEnergy ζ c D f = localCompEnergyOfTime ζ c D (localCompTime c D f) := by
  rw [localCompEnergy_def, localCompEnergyOfTime_def, localCompTime_def]
  field_simp

/-- When local computation time `\tau ≠ 0`, `c ≠ 0`, and `D ≠ 0`, setting `f = c D / \tau`
recovers computation time `\tau` and computation energy `localCompEnergyOfTime \zeta c D \tau`. -/
theorem localCompTime_of_energy (ζ : ℝ) {c D τ : ℝ} (hc : c ≠ 0) (hD : D ≠ 0) (hτ : τ ≠ 0) :
    localCompTime c D (c * D / τ) = τ ∧
      localCompEnergy ζ c D (c * D / τ) = localCompEnergyOfTime ζ c D τ := by
  rw [localCompTime_def, localCompEnergy_def, localCompEnergyOfTime_def]
  constructor
  · field_simp
  · field_simp

/-- For strictly positive hardware capacitance `\zeta`, cycle count `c`, and sample count `D`,
`localCompEnergyOfTime \zeta c D` is strictly decreasing on `(0, +\infty)`. -/
theorem strictAntiOn_localCompEnergyOfTime {ζ c D : ℝ} (hζ : 0 < ζ) (hc : 0 < c) (hD : 0 < D) :
    StrictAntiOn (localCompEnergyOfTime ζ c D) (Set.Ioi 0) := by
  intro τ₁ hτ₁ τ₂ hτ₂ hlt
  rw [localCompEnergyOfTime_def, localCompEnergyOfTime_def]
  have hnum : 0 < ζ * (c ^ 3 * D ^ 3) := by positivity
  have hsq : τ₁ ^ 2 < τ₂ ^ 2 := sq_lt_sq' (by linarith [Set.mem_Ioi.mp hτ₁]) hlt
  exact div_lt_div_of_pos_left hnum (sq_pos_of_pos hτ₁) hsq

/-- Equivalence between per-user CPU frequency bounds `f_n = c_n D_n / \tau \le f_n^{\max}` and
`\tau \ge a_1 = minCompTimeFreq net` for `0 < \tau`. -/
theorem minCompTimeFreq_le_iff {N : ℕ} (net : WflNetwork N) [IsWellPosed net]
    {τ : ℝ} (hτ : 0 < τ) :
    (∀ n : Fin N, net.cyclesPerSample n * net.dataSamples n / τ ≤ net.maxCpuFreq n) ↔
      minCompTimeFreq net ≤ τ := by
  have hN : 0 < N := IsWellPosed.n_pos (net := net)
  rw [minCompTimeFreq_def, dite_eq_left hN]
  constructor
  · intro h
    refine Finset.sup'_le _ _ fun n _ ↦ ?_
    exact (div_le_iff₀ (IsWellPosed.maxCpuFreq_pos (net := net) n)).mpr
      (((div_le_iff₀ hτ).mp (h n)).trans_eq (mul_comm _ _))
  · intro h n
    have hn : net.cyclesPerSample n * net.dataSamples n / net.maxCpuFreq n ≤ τ :=
      le_trans (Finset.le_sup'
        (fun m : Fin N ↦ net.cyclesPerSample m * net.dataSamples m / net.maxCpuFreq m)
        (Finset.mem_univ n)) h
    rw [div_le_iff₀ (IsWellPosed.maxCpuFreq_pos (net := net) n)] at hn
    exact (div_le_iff₀ hτ).mpr (hn.trans_eq (mul_comm _ _))

/-! ### 2. Uplink NOMA with Fixed Decoding Order (Eq. (4)) -/

/-- Factoring `1 / t` out of the post-SIC interference sum. -/
theorem fdoInterferencePower_eq_div {N : ℕ} (t : ℝ) (g E : Fin N → ℝ)
    (π : Equiv.Perm (Fin N)) (n : Fin N) :
    fdoInterferencePower t g E π n =
      (∑ i ∈ Finset.univ.filter (fun i ↦ π n < π i), E i * g i) / t := by
  rw [fdoInterferencePower_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Cancellation of `1 / t` between numerator and denominator in the uplink `FDO` `SINR` when
`t ≠ 0`. -/
theorem fdoSinr_eq_energy_form {N : ℕ} (B N₀ : ℝ) {t : ℝ} (ht : t ≠ 0) (g E : Fin N → ℝ)
    (π : Equiv.Perm (Fin N)) (n : Fin N) :
    fdoSinr B N₀ t g E π n =
      (E n * g n) / ((∑ i ∈ Finset.univ.filter (fun i ↦ π n < π i), E i * g i) + t * B * N₀) := by
  rw [fdoSinr_def, fdoInterferencePower_eq_div]
  field_simp

/-- Nonnegativity of `fdoSinr` under nonnegative energies, channel gains, and time. -/
theorem fdoSinr_nonneg {N : ℕ} {B N₀ t : ℝ} (hB : 0 ≤ B) (hN₀ : 0 ≤ N₀) (ht : 0 ≤ t)
    {g E : Fin N → ℝ} (hg : ∀ i, 0 ≤ g i) (hE : ∀ i, 0 ≤ E i)
    (π : Equiv.Perm (Fin N)) (n : Fin N) :
    0 ≤ fdoSinr B N₀ t g E π n := by
  rw [fdoSinr_def, fdoInterferencePower_def]
  have hnum : 0 ≤ (E n / t) * g n := mul_nonneg (div_nonneg (hE n) ht) (hg n)
  have hden : 0 ≤ (∑ i ∈ Finset.univ.filter (fun i ↦ π n < π i), (E i / t) * g i) + B * N₀ :=
    add_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg (div_nonneg (hE i) ht) (hg i))
      (mul_nonneg hB hN₀)
  exact div_nonneg hnum hden

/-- Nonnegativity of `fdoRate` under nonnegative energies, channel gains, and time. -/
theorem fdoRate_nonneg {N : ℕ} {B N₀ t : ℝ} (hB : 0 ≤ B) (hN₀ : 0 ≤ N₀) (ht : 0 ≤ t)
    {g E : Fin N → ℝ} (hg : ∀ i, 0 ≤ g i) (hE : ∀ i, 0 ≤ E i)
    (π : Equiv.Perm (Fin N)) (n : Fin N) :
    0 ≤ fdoRate B N₀ t g E π n := by
  rw [fdoRate_def]
  have hsinr := fdoSinr_nonneg hB hN₀ ht hg hE π n
  have hlog : 0 ≤ Real.logb 2 (1 + fdoSinr B N₀ t g E π n) :=
    Real.logb_nonneg one_lt_two (by linarith)
  exact mul_nonneg (mul_nonneg ht hB) hlog

/-! ### 3. Gaussian MAC Capacity Region and Polymatroid Axioms (Eq. (5), ``) -/

/-- Normalization of the `MAC` capacity set function at the empty user subset: `C(\emptyset) = 0`.
-/
@[simp, grind =]
theorem macCapacityBound_empty {N : ℕ} (B N₀ t : ℝ) (g E : Fin N → ℝ) :
    macCapacityBound B N₀ t g E ∅ = 0 := by
  rw [macCapacityBound_def]
  simp

/-- Nonnegativity of `macCapacityBound B N₀ t g E S` for nonnegative inputs. -/
theorem macCapacityBound_nonneg {N : ℕ} {B N₀ t : ℝ} (hB : 0 ≤ B) (hN₀ : 0 ≤ N₀) (ht : 0 ≤ t)
    {g E : Fin N → ℝ} (hg : ∀ i, 0 ≤ g i) (hE : ∀ i, 0 ≤ E i) (S : Finset (Fin N)) :
    0 ≤ macCapacityBound B N₀ t g E S := by
  rw [macCapacityBound_def]
  have hsum : 0 ≤ ∑ i ∈ S, E i * g i :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hE i) (hg i)
  have hdiv : 0 ≤ (∑ i ∈ S, E i * g i) / (t * B * N₀) :=
    div_nonneg hsum (mul_nonneg (mul_nonneg ht hB) hN₀)
  exact mul_nonneg (mul_nonneg ht hB) (Real.logb_nonneg one_lt_two (by linarith))

/-- Equivalence between the nonempty-subset `MAC` capacity region `` and quantifying
over all subsets `S : Finset (Fin N)`. -/
theorem inMacCapacityRegion_iff_forall_finset {N : ℕ} (B N₀ t : ℝ) (g E Z : Fin N → ℝ) :
    InMacCapacityRegion B N₀ t g E Z ↔
      ∀ S : Finset (Fin N), ∑ i ∈ S, Z i ≤ macCapacityBound B N₀ t g E S := by
  rw [inMacCapacityRegion_iff]
  constructor
  · intro h S
    rcases S.eq_empty_or_nonempty with rfl | hS
    · simp
    · exact h S hS
  · intro h S _
    exact h S

/-- Monotonicity of the `MAC` capacity bound: if `S \subseteq T`, then `C(S) \le C(T)`. -/
theorem macCapacityBound_mono {N : ℕ} {B N₀ t : ℝ} (hB : 0 ≤ B) (hN₀ : 0 < N₀) (ht : 0 ≤ t)
    {g E : Fin N → ℝ} (hg : ∀ i, 0 ≤ g i) (hE : ∀ i, 0 ≤ E i) :
    Monotone (macCapacityBound B N₀ t g E) := by
  intro S T hST
  rw [macCapacityBound_def, macCapacityBound_def]
  have htb : 0 ≤ t * B := mul_nonneg ht hB
  rcases eq_or_lt_of_le htb with htb0 | htb_pos
  · simp [← htb0]
  · have hD : 0 < t * B * N₀ := mul_pos htb_pos hN₀
    have hsum : ∑ i ∈ S, E i * g i ≤ ∑ i ∈ T, E i * g i :=
      Finset.sum_le_sum_of_subset_of_nonneg hST fun i _ _ ↦ mul_nonneg (hE i) (hg i)
    have harg1 : 0 < 1 + (∑ i ∈ S, E i * g i) / (t * B * N₀) := by
      have : 0 ≤ (∑ i ∈ S, E i * g i) / (t * B * N₀) :=
        div_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hE i) (hg i)) hD.le
      linarith
    have harg2 : 1 + (∑ i ∈ S, E i * g i) / (t * B * N₀) ≤
        1 + (∑ i ∈ T, E i * g i) / (t * B * N₀) := by
      gcongr
    exact mul_le_mul_of_nonneg_left
      ((Real.logb_le_logb one_lt_two harg1 (harg1.trans_le harg2)).mpr harg2) htb_pos.le

/-- Submodularity (polymatroid rank inequality) of the Gaussian `MAC` capacity set function:
`C(S \cup T) + C(S \cap T) \le C(S) + C(T)` for all user subsets `S, T`. -/
theorem macCapacityBound_submodular {N : ℕ} {B N₀ t : ℝ} (hB : 0 ≤ B) (hN₀ : 0 < N₀)
    (ht : 0 ≤ t) {g E : Fin N → ℝ} (hg : ∀ i, 0 ≤ g i) (hE : ∀ i, 0 ≤ E i)
    (S T : Finset (Fin N)) :
    macCapacityBound B N₀ t g E (S ∪ T) + macCapacityBound B N₀ t g E (S ∩ T) ≤
      macCapacityBound B N₀ t g E S + macCapacityBound B N₀ t g E T := by
  rw [macCapacityBound_def, macCapacityBound_def, macCapacityBound_def, macCapacityBound_def]
  have htb : 0 ≤ t * B := mul_nonneg ht hB
  rcases eq_or_lt_of_le htb with htb0 | htb_pos
  · simp [← htb0]
  · set D : ℝ := t * B * N₀
    have hD : 0 < D := mul_pos htb_pos hN₀
    let w : Fin N → ℝ := fun i ↦ E i * g i
    have hw : ∀ i, 0 ≤ w i := fun i ↦ mul_nonneg (hE i) (hg i)
    set a : ℝ := ∑ i ∈ S ∩ T, w i
    set s : ℝ := ∑ i ∈ S, w i
    set u : ℝ := ∑ i ∈ T, w i
    have ha : 0 ≤ a := Finset.sum_nonneg fun i _ ↦ hw i
    have has : a ≤ s := Finset.sum_le_sum_of_subset_of_nonneg inter_subset_left fun i _ _ ↦ hw i
    have hau : a ≤ u := Finset.sum_le_sum_of_subset_of_nonneg inter_subset_right fun i _ _ ↦ hw i
    have hunion : ∑ i ∈ S ∪ T, w i = s + u - a := by
      have h := Finset.sum_union_inter (s₁ := S) (s₂ := T) (f := w)
      change (∑ i ∈ S ∪ T, w i) + a = s + u at h
      linarith
    have hx1 : 0 < 1 + (s + u - a) / D := by
      have : 0 ≤ (s + u - a) / D := div_nonneg (by linarith) hD.le
      linarith
    have hx2 : 0 < 1 + a / D := by
      have : 0 ≤ a / D := div_nonneg ha hD.le
      linarith
    have hy1 : 0 < 1 + s / D := by
      have : 0 ≤ s / D := div_nonneg (by linarith) hD.le
      linarith
    have hy2 : 0 < 1 + u / D := by
      have : 0 ≤ u / D := div_nonneg (by linarith) hD.le
      linarith
    have hprod_le : (1 + (s + u - a) / D) * (1 + a / D) ≤ (1 + s / D) * (1 + u / D) := by
      have hdiff : (1 + s / D) * (1 + u / D) - (1 + (s + u - a) / D) * (1 + a / D) =
          (s - a) * (u - a) / D ^ 2 := by
        field_simp
        ring
      have hnonneg : 0 ≤ (s - a) * (u - a) / D ^ 2 :=
        div_nonneg (mul_nonneg (sub_nonneg.mpr has) (sub_nonneg.mpr hau)) (sq_nonneg D)
      linarith
    have hlog_le : Real.logb 2 (1 + (s + u - a) / D) + Real.logb 2 (1 + a / D) ≤
        Real.logb 2 (1 + s / D) + Real.logb 2 (1 + u / D) := by
      rw [← Real.logb_mul hx1.ne' hx2.ne', ← Real.logb_mul hy1.ne' hy2.ne']
      exact (Real.logb_le_logb one_lt_two (mul_pos hx1 hx2) (mul_pos hy1 hy2)).mpr hprod_le
    change t * B * Real.logb 2 (1 + (∑ i ∈ S ∪ T, w i) / D) +
        t * B * Real.logb 2 (1 + a / D) ≤
      t * B * Real.logb 2 (1 + s / D) + t * B * Real.logb 2 (1 + u / D)
    rw [hunion, ← mul_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left hlog_le htb_pos.le

/-! ### 4. Inclusion of FDO Corner Points and Time-Sharing Achievability -/

private lemma prod_one_add_fdoSinr_le_aux {N : ℕ} {B N₀ t : ℝ} (hB : 0 < B) (hN₀ : 0 < N₀)
    (ht : 0 < t) {g E : Fin N → ℝ} (hg : ∀ i, 0 ≤ g i) (hE : ∀ i, 0 ≤ E i)
    (π : Equiv.Perm (Fin N)) :
    ∀ k : ℕ, ∀ S : Finset (Fin N), S.card = k →
      ∏ n ∈ S, (1 + fdoSinr B N₀ t g E π n) ≤ 1 + (∑ i ∈ S, E i * g i) / (t * B * N₀) := by
  intro k
  induction k with
  | zero =>
    intro S hS
    rw [Finset.card_eq_zero.mp hS]
    simp
  | succ k ih =>
    intro S hS
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a, haS, ha_min⟩ := S.exists_min_image π hSne
    set S' : Finset (Fin N) := S.erase a
    have hS'card : S'.card = k := by
      have hcard : (S.erase a).card + 1 = S.card := Finset.card_erase_add_one haS
      change (S.erase a).card = k
      omega
    have ha_not_mem : a ∉ S' := Finset.notMem_erase a S
    have hS_eq : S = insert a S' := (Finset.insert_erase haS).symm
    have hS'_sub : S' ⊆ Finset.univ.filter (fun i ↦ π a < π i) := by
      intro i hi
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ i, ?_⟩
      have hiS : i ∈ S := Finset.erase_subset a S hi
      have hne : i ≠ a := (Finset.mem_erase.mp hi).1
      exact lt_of_le_of_ne (ha_min i hiS) (fun h ↦ hne (π.injective h.symm))
    set D : ℝ := t * B * N₀
    have hD : 0 < D := mul_pos (mul_pos ht hB) hN₀
    set σ' : ℝ := ∑ i ∈ S', E i * g i
    set σ_tail : ℝ := ∑ i ∈ Finset.univ.filter (fun i ↦ π a < π i), E i * g i
    have hσ' : 0 ≤ σ' := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hE i) (hg i)
    have hσ_le : σ' ≤ σ_tail :=
      Finset.sum_le_sum_of_subset_of_nonneg hS'_sub fun i _ _ ↦ mul_nonneg (hE i) (hg i)
    have ha_weight : 0 ≤ E a * g a := mul_nonneg (hE a) (hg a)
    have hstep1 : 1 + fdoSinr B N₀ t g E π a ≤ (σ' + E a * g a + D) / (σ' + D) := by
      rw [fdoSinr_eq_energy_form B N₀ ht.ne' g E π a]
      change 1 + (E a * g a) / (σ_tail + D) ≤ (σ' + E a * g a + D) / (σ' + D)
      have hdiv : (E a * g a) / (σ_tail + D) ≤ (E a * g a) / (σ' + D) :=
        div_le_div_of_nonneg_left ha_weight (by linarith) (by linarith)
      have hid : 1 + (E a * g a) / (σ' + D) = (σ' + E a * g a + D) / (σ' + D) := by
        have hpos : σ' + D ≠ 0 := by linarith
        field_simp
        ring
      linarith
    have hstep2 : ∏ n ∈ S', (1 + fdoSinr B N₀ t g E π n) ≤ (σ' + D) / D := by
      have hid : 1 + σ' / D = (σ' + D) / D := by
        field_simp
        ring
      linarith [ih S' hS'card]
    have hprod_nonneg : 0 ≤ ∏ n ∈ S', (1 + fdoSinr B N₀ t g E π n) :=
      Finset.prod_nonneg fun n _ ↦ by
        linarith [fdoSinr_nonneg hB.le hN₀.le ht.le hg hE π n]
    have hnum_nonneg : 0 ≤ (σ' + E a * g a + D) / (σ' + D) := by positivity
    rw [hS_eq, Finset.prod_insert ha_not_mem, Finset.sum_insert ha_not_mem]
    calc
      (1 + fdoSinr B N₀ t g E π a) * ∏ n ∈ S', (1 + fdoSinr B N₀ t g E π n)
          ≤ ((σ' + E a * g a + D) / (σ' + D)) * ((σ' + D) / D) :=
            mul_le_mul hstep1 hstep2 hprod_nonneg hnum_nonneg
      _ = (σ' + E a * g a + D) / D := by
            have hpos : σ' + D ≠ 0 := by linarith
            field_simp
      _ = 1 + (E a * g a + σ') / D := by
            field_simp
            ring

/-- For any decoding order `\pi` and any user subset `S`, the sum of `FDO` achievable rates over `S`
is bounded above by the `MAC` capacity bound `macCapacityBound B N₀ t g E S`. -/
theorem sum_fdoRate_le_macCapacityBound {N : ℕ} {B N₀ t : ℝ} (hB : 0 < B) (hN₀ : 0 < N₀)
    (ht : 0 < t) {g E : Fin N → ℝ} (hg : ∀ i, 0 ≤ g i) (hE : ∀ i, 0 ≤ E i)
    (π : Equiv.Perm (Fin N)) (S : Finset (Fin N)) :
    ∑ n ∈ S, fdoRate B N₀ t g E π n ≤ macCapacityBound B N₀ t g E S := by
  rw [macCapacityBound_def]
  simp only [fdoRate_def, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (mul_pos ht hB).le
  have hpos : ∀ n ∈ S, 1 + fdoSinr B N₀ t g E π n ≠ 0 := fun n _ ↦ by
    linarith [fdoSinr_nonneg hB.le hN₀.le ht.le hg hE π n]
  rw [← Real.logb_prod S (fun n ↦ 1 + fdoSinr B N₀ t g E π n) hpos]
  have hprod_pos : 0 < ∏ n ∈ S, (1 + fdoSinr B N₀ t g E π n) :=
    Finset.prod_pos fun n _ ↦ by linarith [fdoSinr_nonneg hB.le hN₀.le ht.le hg hE π n]
  have hrhs_pos : 0 < 1 + (∑ i ∈ S, E i * g i) / (t * B * N₀) := by
    have hsum_nn : 0 ≤ ∑ i ∈ S, E i * g i :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hE i) (hg i)
    have hD_pos : 0 < t * B * N₀ := mul_pos (mul_pos ht hB) hN₀
    have hdiv_nn : 0 ≤ (∑ i ∈ S, E i * g i) / (t * B * N₀) := div_nonneg hsum_nn hD_pos.le
    linarith
  exact (Real.logb_le_logb one_lt_two hprod_pos hrhs_pos).mpr
    (prod_one_add_fdoSinr_le_aux hB hN₀ ht hg hE π S.card S rfl)

/-- Every payload vector achievable by uplink NOMA with fixed decoding order (`FDO`) lies inside
the uplink `MAC` capacity region ``. -/
theorem inMacCapacityRegion_of_fdoAchievable {N : ℕ} {B N₀ t : ℝ} (hB : 0 < B) (hN₀ : 0 < N₀)
    (ht : 0 < t) {g E Z : Fin N → ℝ} (hg : ∀ i, 0 ≤ g i) (hE : ∀ i, 0 ≤ E i)
    {π : Equiv.Perm (Fin N)} (hZ : FdoAchievable B N₀ t g E Z π) :
    InMacCapacityRegion B N₀ t g E Z := by
  rw [inMacCapacityRegion_iff]
  intro S _
  calc
    ∑ i ∈ S, Z i ≤ ∑ i ∈ S, fdoRate B N₀ t g E π i :=
      Finset.sum_le_sum fun i _ ↦ hZ i
    _ ≤ macCapacityBound B N₀ t g E S :=
      sum_fdoRate_le_macCapacityBound hB hN₀ ht hg hE π S

/-- The uplink `MAC` capacity region `{Z | InMacCapacityRegion B N₀ t g E Z}` is convex for fixed
transmission duration `t` and energies `E`. -/
theorem convex_inMacCapacityRegion {N : ℕ} (B N₀ t : ℝ) (g E : Fin N → ℝ) :
    Convex ℝ {Z : Fin N → ℝ | InMacCapacityRegion B N₀ t g E Z} := by
  intro Z₁ hZ₁ Z₂ hZ₂ a b ha hb hab
  rw [Set.mem_ofPred_eq, inMacCapacityRegion_iff] at hZ₁ hZ₂ ⊢
  intro S hS
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  calc
    a * (∑ i ∈ S, Z₁ i) + b * (∑ i ∈ S, Z₂ i)
        ≤ a * macCapacityBound B N₀ t g E S + b * macCapacityBound B N₀ t g E S :=
          add_le_add (mul_le_mul_of_nonneg_left (hZ₁ S hS) ha)
            (mul_le_mul_of_nonneg_left (hZ₂ S hS) hb)
    _ = (a + b) * macCapacityBound B N₀ t g E S := by ring
    _ = macCapacityBound B N₀ t g E S := by rw [hab, one_mul]

private lemma prod_one_add_fdoSinr_prefix_eq {N : ℕ} {B N₀ t : ℝ} (hB : 0 < B) (hN₀ : 0 < N₀)
    (ht : 0 < t) {g E : Fin N → ℝ} (hg : ∀ i, 0 ≤ g i) (hE : ∀ i, 0 ≤ E i)
    (σ : Equiv.Perm (Fin N)) (k : Fin N) :
    let π : Equiv.Perm (Fin N) := σ.symm.trans Fin.revPerm
    ∏ j ∈ Finset.univ.filter (fun j : Fin N ↦ j ≤ k), (1 + fdoSinr B N₀ t g E π (σ j)) =
      1 + (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j ≤ k), E (σ j) * g (σ j)) /
        (t * B * N₀) := by
  intro π
  set D : ℝ := t * B * N₀
  have hD : 0 < D := mul_pos (mul_pos ht hB) hN₀
  let F : ℕ → ℝ := fun m ↦
    (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < m), E (σ j) * g (σ j)) + D
  have hF_pos : ∀ m : ℕ, 0 < F m := fun m ↦ by
    have hsum : 0 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < m), E (σ j) * g (σ j) :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hE (σ j)) (hg (σ j))
    linarith
  have hfilter_lt : ∀ m : Fin N,
      Finset.univ.filter (fun i : Fin N ↦ π (σ m) < π i) =
        (Finset.univ.filter (fun j : Fin N ↦ j.val < m.val)).map σ.toEmbedding := by
    intro m
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.coe_toEmbedding]
    constructor
    · intro hlt
      refine ⟨σ.symm i, ?_, σ.apply_symm_apply i⟩
      have h1 : π (σ m) = m.rev := by simp [π]
      have h2 : π i = (σ.symm i).rev := by simp [π]
      rw [h1, h2] at hlt
      exact Fin.rev_lt_rev.mp hlt
    · rintro ⟨j, hj, rfl⟩
      simp only [π, Equiv.trans_apply, Equiv.symm_apply_apply, Fin.revPerm_apply]
      exact Fin.rev_lt_rev.mpr hj
  have hF_succ : ∀ m : Fin N, F (m.val + 1) = E (σ m) * g (σ m) + F m.val := by
    intro m
    dsimp only [F]
    have hsplit : Finset.univ.filter (fun j : Fin N ↦ j.val < m.val + 1) =
        insert m (Finset.univ.filter (fun j : Fin N ↦ j.val < m.val)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hm_not : m ∉ Finset.univ.filter (fun j : Fin N ↦ j.val < m.val) := by simp
    rw [hsplit, Finset.sum_insert hm_not]
    ring
  have hstep : ∀ m : Fin N, 1 + fdoSinr B N₀ t g E π (σ m) = F (m.val + 1) / F m.val := by
    intro m
    rw [fdoSinr_eq_energy_form B N₀ ht.ne' g E π (σ m), hfilter_lt m, Finset.sum_map]
    simp only [Equiv.coe_toEmbedding]
    change 1 + (E (σ m) * g (σ m)) / F m.val = F (m.val + 1) / F m.val
    rw [hF_succ m]
    have hnz : F m.val ≠ 0 := (hF_pos m.val).ne'
    field_simp
    ring
  have hprod_nat : ∀ m : ℕ, m ≤ N →
      ∏ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < m), (1 + fdoSinr B N₀ t g E π (σ j)) =
        F m / F 0 := by
    intro m
    induction m with
    | zero =>
      intro _
      have hemp : Finset.univ.filter (fun j : Fin N ↦ j.val < 0) = ∅ := by
        ext j
        simp
      rw [hemp, Finset.prod_empty, div_self (hF_pos 0).ne']
    | succ m ih =>
      intro hm
      have hm_lt : m < N := Nat.lt_of_succ_le hm
      let mFin : Fin N := ⟨m, hm_lt⟩
      have hsplit : Finset.univ.filter (fun j : Fin N ↦ j.val < m + 1) =
          insert mFin (Finset.univ.filter (fun j : Fin N ↦ j.val < m)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        change j.val < m + 1 ↔ j.val = m ∨ j.val < m
        omega
      have hm_not : mFin ∉ Finset.univ.filter (fun j : Fin N ↦ j.val < m) := by simp [mFin]
      rw [hsplit, Finset.prod_insert hm_not, hstep mFin, ih (Nat.le_of_succ_le hm)]
      have hFm : F m ≠ 0 := (hF_pos m).ne'
      have hF0 : F 0 ≠ 0 := (hF_pos 0).ne'
      change (F (m + 1) / F m) * (F m / F 0) = F (m + 1) / F 0
      field_simp
  have hfilt_eq : Finset.univ.filter (fun j : Fin N ↦ j ≤ k) =
      Finset.univ.filter (fun j : Fin N ↦ j.val < k.val + 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
    omega
  rw [hfilt_eq, hprod_nat (k.val + 1) k.isLt]
  have hF0 : F 0 = D := by
    have hemp : Finset.univ.filter (fun j : Fin N ↦ j.val < 0) = ∅ := by
      ext j
      simp
    simp only [F, hemp, Finset.sum_empty, zero_add]
  rw [hF0]
  dsimp only [F]
  field_simp
  ring

private lemma sum_fdoRate_prefix_eq_macCapacityBound {N : ℕ} {B N₀ t : ℝ} (hB : 0 < B)
    (hN₀ : 0 < N₀) (ht : 0 < t) {g E : Fin N → ℝ} (hg : ∀ i, 0 ≤ g i) (hE : ∀ i, 0 ≤ E i)
    (σ : Equiv.Perm (Fin N)) (k : Fin N) :
    let π : Equiv.Perm (Fin N) := σ.symm.trans Fin.revPerm
    ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j ≤ k), fdoRate B N₀ t g E π (σ j) =
      macCapacityBound B N₀ t g E
        ((Finset.univ.filter (fun j : Fin N ↦ j ≤ k)).map σ.toEmbedding) := by
  intro π
  rw [macCapacityBound_def, Finset.sum_map]
  simp only [fdoRate_def, ← Finset.mul_sum, Equiv.coe_toEmbedding]
  congr 1
  have hpos : ∀ j ∈ Finset.univ.filter (fun j : Fin N ↦ j ≤ k),
      1 + fdoSinr B N₀ t g E π (σ j) ≠ 0 := fun j _ ↦ by
    linarith [fdoSinr_nonneg hB.le hN₀.le ht.le hg hE π (σ j)]
  rw [← Real.logb_prod _ (fun j ↦ 1 + fdoSinr B N₀ t g E π (σ j)) hpos,
    prod_one_add_fdoSinr_prefix_eq hB hN₀ ht hg hE σ k]

private lemma sum_mul_nonneg_of_antitone_of_prefix_nonneg :
    ∀ {N : ℕ} (v a : Fin N → ℝ), Antitone v → (∀ j : Fin N, 0 ≤ v j) →
      (∀ k : Fin N, 0 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j ≤ k), a j) →
      0 ≤ ∑ j : Fin N, v j * a j
  | 0, _, _, _, _, _ => by simp
  | N + 1, v, a, hv_anti, hv_nonneg, ha => by
    let v' : Fin N → ℝ := fun i ↦ v (Fin.castSucc i) - v (Fin.last N)
    let a' : Fin N → ℝ := fun i ↦ a (Fin.castSucc i)
    have hv'_anti : Antitone v' := fun i₁ i₂ hi ↦
      sub_le_sub_right (hv_anti (Fin.castSucc_le_castSucc_iff.mpr hi)) _
    have hv'_nonneg : ∀ i : Fin N, 0 ≤ v' i := fun i ↦
      sub_nonneg.mpr (hv_anti (Fin.le_last (Fin.castSucc i)))
    have ha' : ∀ k : Fin N, 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i ≤ k), a' i := by
      intro k
      have hmap : Finset.univ.filter (fun j : Fin (N + 1) ↦ j ≤ Fin.castSucc k) =
          (Finset.univ.filter (fun i : Fin N ↦ i ≤ k)).map Fin.castSuccEmb := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Fin.castSuccEmb_apply]
        constructor
        · intro hj
          have hj_lt : j.val < N := Nat.lt_of_le_of_lt hj k.isLt
          exact ⟨⟨j.val, hj_lt⟩, hj, Fin.ext rfl⟩
        · rintro ⟨i, hi, rfl⟩
          exact hi
      have hsum_eq : ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i ≤ k), a' i =
          ∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) ↦ j ≤ Fin.castSucc k), a j := by
        rw [hmap, Finset.sum_map]
        rfl
      rw [hsum_eq]
      exact ha (Fin.castSucc k)
    have ih := sum_mul_nonneg_of_antitone_of_prefix_nonneg v' a' hv'_anti hv'_nonneg ha'
    have htotal : 0 ≤ ∑ j : Fin (N + 1), a j := by
      have huniv : Finset.univ.filter (fun j : Fin (N + 1) ↦ j ≤ Fin.last N) = Finset.univ := by
        ext j
        simp [Fin.le_last j]
      simpa [huniv] using ha (Fin.last N)
    have hdecomp : ∑ j : Fin (N + 1), v j * a j =
        (∑ i : Fin N, v' i * a' i) + v (Fin.last N) * ∑ j : Fin (N + 1), a j := by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc a]
      simp only [v', a']
      have hlin : ∑ i : Fin N, (v (Fin.castSucc i) - v (Fin.last N)) * a (Fin.castSucc i) =
          (∑ i : Fin N, v (Fin.castSucc i) * a (Fin.castSucc i)) -
            v (Fin.last N) * ∑ i : Fin N, a (Fin.castSucc i) := by
        simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
      linarith
    rw [hdecomp]
    exact add_nonneg ih (mul_nonneg (hv_nonneg (Fin.last N)) htotal)

private lemma sum_fiberwise_weights {ι E : Type*} [Fintype ι] [DecidableEq E]
    (f : ι → E) (w : E → ℝ) (hw : ∀ y ∈ Finset.univ.image f, 0 ≤ w y)
    (hsum : ∑ y ∈ Finset.univ.image f, w y = 1) :
    ∃ α : ι → ℝ, (∀ i, 0 ≤ α i) ∧ (∑ i : ι, α i = 1) ∧
      ∀ g : ι → ℝ, ∑ i : ι, α i * g i =
        ∑ y ∈ Finset.univ.image f,
          ∑ i ∈ Finset.univ.filter (fun j ↦ f j = y),
            (w y / ((Finset.univ.filter (fun j ↦ f j = y)).card : ℝ)) * g i := by
  let α : ι → ℝ := fun i ↦
    w (f i) / ((Finset.univ.filter (fun j ↦ f j = f i)).card : ℝ)
  refine ⟨α, fun i ↦ div_nonneg (hw (f i) (Finset.mem_image_of_mem f (Finset.mem_univ i)))
    (Nat.cast_nonneg _), ?_, fun g ↦ ?_⟩
  · have hpart := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset ι))
      (t := Finset.univ.image f) (g := f) (fun i _ ↦ Finset.mem_image_of_mem f (Finset.mem_univ i))
      α
    rw [← hpart]
    have hfib : ∀ y ∈ Finset.univ.image f,
        ∑ i ∈ Finset.univ.filter (fun j ↦ f j = y), α i = w y := by
      intro y hy
      obtain ⟨i₀, _, rfl⟩ := Finset.mem_image.mp hy
      have hcard_pos : 0 < (Finset.univ.filter (fun j ↦ f j = f i₀)).card :=
        Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, rfl⟩⟩
      have hconst : ∀ i ∈ Finset.univ.filter (fun j ↦ f j = f i₀),
          α i = w (f i₀) / ((Finset.univ.filter (fun j ↦ f j = f i₀)).card : ℝ) := by
        intro i hi
        have hfi : f i = f i₀ := (Finset.mem_filter.mp hi).2
        simp only [α, hfi]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      have hnz : ((Finset.univ.filter (fun j ↦ f j = f i₀)).card : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr hcard_pos.ne'
      field_simp
    rw [Finset.sum_congr rfl hfib, hsum]
  · have hpart := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset ι))
      (t := Finset.univ.image f) (g := f) (fun i _ ↦ Finset.mem_image_of_mem f (Finset.mem_univ i))
      (fun i ↦ α i * g i)
    rw [← hpart]
    refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun i hi ↦ ?_
    have hfi : f i = y := (Finset.mem_filter.mp hi).2
    simp only [α, hfi]

/-- **Time-sharing (`TS`) achievability of the Gaussian `MAC` capacity region (``)**:
every nonnegative payload tuple `Z` inside `InMacCapacityRegion B N₀ t g E Z` can be realized as an
exact convex combination of `FDO`-achievable rate tuples across decoding orders `\pi`. -/
theorem exists_timeSharing_fdoAchievable {N : ℕ} {B N₀ t : ℝ}
    (hB : 0 < B) (hN₀ : 0 < N₀) (ht : 0 < t) {g E Z : Fin N → ℝ}
    (hg : ∀ i, 0 ≤ g i) (hE : ∀ i, 0 ≤ E i) (hZ_nonneg : ∀ n, 0 ≤ Z n)
    (hZ : InMacCapacityRegion B N₀ t g E Z) :
    ∃ (α : Equiv.Perm (Fin N) → ℝ) (R : Equiv.Perm (Fin N) → Fin N → ℝ),
      (∀ π, 0 ≤ α π) ∧ (∑ π : Equiv.Perm (Fin N), α π = 1) ∧
      (∀ π, FdoAchievable B N₀ t g E (R π) π) ∧
      (∀ n : Fin N, Z n = ∑ π : Equiv.Perm (Fin N), α π * R π n) := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine ⟨fun _ ↦ 1, fun _ ↦ Z, fun _ ↦ zero_le_one, by simp, fun π n ↦ Fin.elim0 n,
      fun n ↦ Fin.elim0 n⟩
  · let eV : EuclideanSpace ℝ (Fin N) ≃L[ℝ] (Fin N → ℝ) := EuclideanSpace.equiv (Fin N) ℝ
    let rVec : Equiv.Perm (Fin N) → EuclideanSpace ℝ (Fin N) :=
      fun π ↦ eV.symm (fdoRate B N₀ t g E π)
    let S : Finset (EuclideanSpace ℝ (Fin N)) := Finset.univ.image rVec
    let C : Set (EuclideanSpace ℝ (Fin N)) := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin N)))
    let Q : Set (EuclideanSpace ℝ (Fin N)) :=
      {x : EuclideanSpace ℝ (Fin N) | ∀ n : Fin N, x.ofLp n ≤ 0}
    let D : Set (EuclideanSpace ℝ (Fin N)) := C + Q
    have hC_compact : IsCompact C := S.finite_toSet.isCompact_convexHull ℝ
    have hC_convex : Convex ℝ C := convex_convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin N)))
    have hQ_closed : IsClosed Q := by
      have hQ_eq : Q = ⋂ n : Fin N, {x : EuclideanSpace ℝ (Fin N) | x.ofLp n ≤ 0} := by
        ext x
        simp [Q]
      rw [hQ_eq]
      exact isClosed_iInter fun n ↦
        isClosed_le (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) n) continuous_const
    have hQ_convex : Convex ℝ Q := by
      intro x hx y hy a b ha hb _ n
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hx n))
        (mul_nonpos_of_nonneg_of_nonpos hb (hy n))
    have hD_convex : Convex ℝ D := Convex.add hC_convex hQ_convex
    have hD_closed : IsClosed D := by
      refine IsSeqClosed.isClosed fun y_seq y hy_mem hy_lim ↦ ?_
      have hy_ex : ∀ k, ∃ c ∈ C, ∃ q ∈ Q, y_seq k = c + q := by
        intro k
        obtain ⟨c, hc, q, hq, hce⟩ := Set.mem_add.mp (hy_mem k)
        exact ⟨c, hc, q, hq, hce.symm⟩
      choose c hc q hq hy_eq using hy_ex
      obtain ⟨c₀, hc₀, φ, hφ_mono, hc_lim⟩ := hC_compact.tendsto_subseq hc
      have hq_lim : Tendsto (fun k ↦ q (φ k)) atTop (𝓝 (y - c₀)) := by
        have hfun : (fun k ↦ q (φ k)) = (fun k ↦ y_seq (φ k) - c (φ k)) := by
          ext k
          simp [hy_eq (φ k)]
        rw [hfun]
        exact (hy_lim.comp hφ_mono.tendsto_atTop).sub hc_lim
      exact Set.mem_add.mpr ⟨c₀, hc₀, y - c₀,
        hQ_closed.mem_of_tendsto hq_lim (Eventually.of_forall fun k ↦ hq (φ k)),
        add_sub_cancel c₀ y⟩
    have hz_mem_D : eV.symm Z ∈ D := by
      by_contra hz_not_mem
      obtain ⟨f, u, hfz, hfb⟩ := geometric_hahn_banach_point_closed hD_convex hD_closed hz_not_mem
      let w : EuclideanSpace ℝ (Fin N) :=
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm f
      have hfw : ∀ y : EuclideanSpace ℝ (Fin N), f y = ∑ n : Fin N, w.ofLp n * (eV y) n :=
        fun y ↦ by
          have h1 : ⟪w, y⟫ = f y := InnerProductSpace.toDual_symm_apply
          rw [← h1, PiLp.inner_apply]
          simp only [RCLike.inner_apply, conj_trivial]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          change y.ofLp n * w.ofLp n = w.ofLp n * y.ofLp n
          ring
      have hw_nonpos : ∀ n : Fin N, w.ofLp n ≤ 0 := by
        intro n
        by_contra hn_pos
        push Not at hn_pos
        let c₀ : EuclideanSpace ℝ (Fin N) := rVec (Equiv.refl (Fin N))
        have hc₀ : c₀ ∈ C := subset_convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin N)))
          (Finset.mem_coe.mpr (Finset.mem_image_of_mem rVec (Finset.mem_univ _)))
        set M : ℝ := max 0 ((f c₀ - u + 1) / w.ofLp n)
        have hM_nonneg : 0 ≤ M := le_max_left _ _
        let q : EuclideanSpace ℝ (Fin N) := eV.symm (Pi.single n (-M))
        have hq : q ∈ Q := fun m ↦ by
          change (eV q) m ≤ 0
          rw [eV.apply_symm_apply]
          by_cases hmn : m = n
          · subst hmn
            simp [hM_nonneg]
          · simp [Pi.single_eq_of_ne hmn]
        have hcq : c₀ + q ∈ D := Set.add_mem_add hc₀ hq
        have hlt := hfb (c₀ + q) hcq
        have hfcq : f (c₀ + q) = f c₀ - M * w.ofLp n := by
          rw [map_add, hfw q]
          have hsum_single : ∑ m : Fin N, w.ofLp m * (eV q) m = -M * w.ofLp n := by
            rw [eV.apply_symm_apply]
            rw [Finset.sum_eq_single n (fun m _ hmn ↦ by simp [Pi.single_eq_of_ne hmn])
              (fun hn_abs ↦ absurd (Finset.mem_univ n) hn_abs)]
            simp [mul_comm]
          linarith
        have hM_ge : (f c₀ - u + 1) / w.ofLp n ≤ M := le_max_right _ _
        have hmul : f c₀ - u + 1 ≤ M * w.ofLp n := (div_le_iff₀ hn_pos).mp hM_ge
        linarith
      let wFun : Fin N → ℝ := fun n ↦ -w.ofLp n
      have hwFun_nonneg : ∀ n : Fin N, 0 ≤ wFun n := fun n ↦ neg_nonneg.mpr (hw_nonpos n)
      let σ : Equiv.Perm (Fin N) := Tuple.sortDesc wFun
      let π : Equiv.Perm (Fin N) := σ.symm.trans Fin.revPerm
      have ha_prefix : ∀ k : Fin N, 0 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j ≤ k),
          (fdoRate B N₀ t g E π (σ j) - Z (σ j)) := by
        intro k
        rw [Finset.sum_sub_distrib, sub_nonneg,
          sum_fdoRate_prefix_eq_macCapacityBound hB hN₀ ht hg hE σ k]
        let T : Finset (Fin N) := (Finset.univ.filter (fun j : Fin N ↦ j ≤ k)).map σ.toEmbedding
        have hTne : T.Nonempty :=
          ⟨σ k, Finset.mem_map.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, le_rfl⟩, rfl⟩⟩
        have hsum_Z : ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j ≤ k), Z (σ j) =
            ∑ i ∈ T, Z i := by
          rw [Finset.sum_map]
          rfl
        rw [hsum_Z]
        exact (inMacCapacityRegion_iff B N₀ t g E Z).mp hZ T hTne
      have hv_anti : Antitone (fun j : Fin N ↦ wFun (σ j)) := Tuple.antitone_sortDesc wFun
      have hdot_nonneg := sum_mul_nonneg_of_antitone_of_prefix_nonneg
        (fun j ↦ wFun (σ j)) (fun j ↦ fdoRate B N₀ t g E π (σ j) - Z (σ j))
        hv_anti (fun j ↦ hwFun_nonneg (σ j)) ha_prefix
      have hfz_le : f (rVec π) ≤ f (eV.symm Z) := by
        rw [hfw (eV.symm Z), hfw (rVec π), eV.apply_symm_apply, eV.apply_symm_apply]
        have h1 : ∑ n : Fin N, w.ofLp n * Z n = ∑ j : Fin N, w.ofLp (σ j) * Z (σ j) :=
          (Equiv.sum_comp σ (fun n ↦ w.ofLp n * Z n)).symm
        have h2 : ∑ n : Fin N, w.ofLp n * fdoRate B N₀ t g E π n =
            ∑ j : Fin N, w.ofLp (σ j) * fdoRate B N₀ t g E π (σ j) :=
          (Equiv.sum_comp σ (fun n ↦ w.ofLp n * fdoRate B N₀ t g E π n)).symm
        rw [h1, h2]
        have hdot' : 0 ≤ (∑ x : Fin N, w.ofLp (σ x) * Z (σ x)) -
            ∑ x : Fin N, w.ofLp (σ x) * fdoRate B N₀ t g E π (σ x) := by
          have hterm : ∀ x : Fin N,
              wFun (σ x) * (fdoRate B N₀ t g E π (σ x) - Z (σ x)) =
                w.ofLp (σ x) * Z (σ x) - w.ofLp (σ x) * fdoRate B N₀ t g E π (σ x) := fun x ↦ by
            dsimp only [wFun]
            ring
          simp_rw [hterm, Finset.sum_sub_distrib] at hdot_nonneg
          exact hdot_nonneg
        linarith
      have hrπ_mem_D : rVec π ∈ D := by
        rw [← add_zero (rVec π)]
        exact Set.add_mem_add
          (subset_convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin N)))
            (Finset.mem_coe.mpr (Finset.mem_image_of_mem rVec (Finset.mem_univ π))))
          (fun _ ↦ le_rfl)
      linarith [hfb (rVec π) hrπ_mem_D]
    obtain ⟨c₀, hc₀, q₀, hq₀, hz_eq⟩ := Set.mem_add.mp hz_mem_D
    rw [Finset.mem_convexHull] at hc₀
    obtain ⟨w, hw_nonneg, hw_sum, hw_cm⟩ := hc₀
    obtain ⟨α, hα_nonneg, hα_sum, hα_lin⟩ := sum_fiberwise_weights rVec w hw_nonneg hw_sum
    have hc₀_eq : c₀ = ∑ π : Equiv.Perm (Fin N), α π • rVec π := by
      apply eV.injective
      ext n
      have hcoord := hα_lin (fun π ↦ (eV (rVec π)) n)
      have hcm_n : (eV c₀) n = ∑ y ∈ S, w y * (eV y) n := by
        rw [← hw_cm, Finset.centerMass, hw_sum, inv_one, one_smul, map_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        simp [map_smul, smul_eq_mul]
      have hsum_n : (eV (∑ π : Equiv.Perm (Fin N), α π • rVec π)) n =
          ∑ π : Equiv.Perm (Fin N), α π * (eV (rVec π)) n := by
        rw [map_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun π _ ↦ ?_
        simp [map_smul, smul_eq_mul]
      rw [hcm_n, hsum_n, hcoord]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      obtain ⟨π₀, _, rfl⟩ := Finset.mem_image.mp hy
      have hcard_pos : 0 < (Finset.univ.filter (fun j ↦ rVec j = rVec π₀)).card :=
        Finset.card_pos.mpr ⟨π₀, Finset.mem_filter.mpr ⟨Finset.mem_univ π₀, rfl⟩⟩
      have hconst : ∀ π ∈ Finset.univ.filter (fun j ↦ rVec j = rVec π₀),
          (w (rVec π₀) / ((Finset.univ.filter (fun j ↦ rVec j = rVec π₀)).card : ℝ)) *
            (eV (rVec π)) n =
          (w (rVec π₀) / ((Finset.univ.filter (fun j ↦ rVec j = rVec π₀)).card : ℝ)) *
            (eV (rVec π₀)) n := by
        intro π hπ
        rw [(Finset.mem_filter.mp hπ).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      have hnz : ((Finset.univ.filter (fun j ↦ rVec j = rVec π₀)).card : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr hcard_pos.ne'
      field_simp
    let Y : Fin N → ℝ := fun n ↦ ∑ π : Equiv.Perm (Fin N), α π * fdoRate B N₀ t g E π n
    have hZ_le_Y : ∀ n : Fin N, Z n ≤ Y n := by
      intro n
      have hn_eq : Z n = (eV c₀) n + (eV q₀) n := by
        have h := congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ (eV v) n) hz_eq
        simpa [map_add, eV.apply_symm_apply] using h.symm
      have hc₀_n : (eV c₀) n = Y n := by
        rw [hc₀_eq, map_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun π _ ↦ ?_
        simp [rVec, map_smul, eV.apply_symm_apply, smul_eq_mul]
      have hq₀_n : (eV q₀) n ≤ 0 := hq₀ n
      linarith
    let R : Equiv.Perm (Fin N) → Fin N → ℝ := fun π n ↦
      if Y n = 0 then 0 else (Z n / Y n) * fdoRate B N₀ t g E π n
    refine ⟨α, R, hα_nonneg, hα_sum, fun π n ↦ ?_, fun n ↦ ?_⟩
    · dsimp only [R]
      split_ifs with hYn
      · exact fdoRate_nonneg hB.le hN₀.le ht.le hg hE π n
      · have hYn_pos : 0 < Y n := by
          have hYn_nn : 0 ≤ Y n := Finset.sum_nonneg fun π' _ ↦
            mul_nonneg (hα_nonneg π') (fdoRate_nonneg hB.le hN₀.le ht.le hg hE π' n)
          exact lt_of_le_of_ne hYn_nn (Ne.symm hYn)
        have hfrac : Z n / Y n ≤ 1 := (div_le_one hYn_pos).mpr (hZ_le_Y n)
        have hr_nn : 0 ≤ fdoRate B N₀ t g E π n := fdoRate_nonneg hB.le hN₀.le ht.le hg hE π n
        calc
          (Z n / Y n) * fdoRate B N₀ t g E π n ≤ 1 * fdoRate B N₀ t g E π n :=
            mul_le_mul_of_nonneg_right hfrac hr_nn
          _ = fdoRate B N₀ t g E π n := one_mul _
    · dsimp only [R]
      split_ifs with hYn
      · have hZn0 : Z n = 0 := le_antisymm (hYn ▸ hZ_le_Y n) (hZ_nonneg n)
        simp [hZn0]
      · simp_rw [mul_left_comm (α _) (Z n / Y n), ← Finset.mul_sum]
        change Z n = (Z n / Y n) * Y n
        field_simp

end Papers.arxiv_2104_12005
