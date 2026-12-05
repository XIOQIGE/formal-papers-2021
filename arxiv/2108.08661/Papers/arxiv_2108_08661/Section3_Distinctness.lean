module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Etienne Bellin, "Asymptotic behaviour of
   the first positions of uniform parking functions", arXiv:2108.08661,
   https://arxiv.org/abs/2108.08661, DOI: https://doi.org/10.1017/jpr.2022.131. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_08661.Section2_Bijection
public import PaperLib.Combinatorics.ParkingFunction.MaxLeafPrufer

import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Distinctness Bounds and Reduction to Excess Mass for Uniform Parking Functions

This module formalizes Section 1 Eq. (`\ref{dtv}`) and Section 3.1 (``:
Eq. `\ref{dtv'}` and Lemma ``) of Etienne Bellin, *Asymptotic behaviour of the
first positions of uniform parking functions* (`arXiv:2108.08661v1`,
`main.tex`).

## Main declarations

* **Total variation distance, distinct tuples, good tuples, and excess mass (`\ref{dtv}`,
  `\ref{dtv'}`)**:
  * `Papers.arxiv_2108_08661.dTV`, `Papers.arxiv_2108_08661.dTV_def`,
    `Papers.arxiv_2108_08661.dTV_nonneg`: total variation distance `d_{TV}(k, n)` between the
    first `k` coordinates of `parkingLaw n` and i.i.d. uniform variables on `Fin n`.
  * `Papers.arxiv_2108_08661.distinctSet`, `Papers.arxiv_2108_08661.goodSet`,
    `Papers.arxiv_2108_08661.deltaTV`, `Papers.arxiv_2108_08661.deltaTV_nonneg`: distinct index
    set `D_n`, excess-probability set `G_n`, and distinct excess sum `δ(k, n)`.
* **Distinctness probability bounds and reduction to `δ(k, n)` (``)**:
  * `Papers.arxiv_2108_08661.uniformOn_real_distinctSet_compl_le`,
    `Papers.arxiv_2108_08661.isBigO_one_sub_uniformOn_distinctSet`: union bound `k(k - 1) / (2n)`
    and `O(k_n / √n)` asymptotic for i.i.d. uniform tuples.
  * `Papers.arxiv_2108_08661.parkingLaw_real_injective_compl_le`,
    `Papers.arxiv_2108_08661.isBigO_one_sub_parkingLaw_injective`: max-leaf Prüfer encoding and
    root-fixing tree relabeling bound `k / n + k(k - 1) / (2(n + 1))` and `O(k_n / √n)` asymptotic
    for uniform parking functions.
  * `Papers.arxiv_2108_08661.dTV_le_two_deltaTV_add`,
    `Papers.arxiv_2108_08661.isBigO_dTV_of_isBigO_deltaTV`: triangle-inequality and mass-balance
    reduction of `d_{TV}(k, n)` to `δ(k, n)`.

## Source correspondence

* `main.tex` (`arXiv:2108.08661v1`):
  * Section 1: Eq. (`\ref{dtv}`).
  * Section 3.1 (``): Eq. (`\ref{dtv'}`), Lemma ``.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2108_08661

open Asymptotics Combinatorics Filter MeasureTheory ProbabilityTheory SimpleGraph Topology
open scoped ENNReal NNReal Nat

/-! ### 1. Total Variation Distance, Distinct Tuples, Good Tuples, and Excess Mass -/

section Definitions

/-- Total variation distance `d_{TV}(k, n)` between the first `k` coordinates of a uniform parking
function of size `n` and `k` i.i.d. uniform coordinates in `Fin n`. -/
noncomputable def dTV {k n : ℕ} (hk : k ≤ n) : ℝ :=
  ∑ u : Fin k → Fin n,
    |(parkingLaw n).real {π | ∀ j : Fin k, π (j.castLE hk) = u j} - ((n : ℝ) ^ k)⁻¹|

/-- Definitional unfolding of `Papers.arxiv_2108_08661.dTV`. -/
theorem dTV_def {k n : ℕ} (hk : k ≤ n) :
    dTV hk = ∑ u : Fin k → Fin n,
      |(parkingLaw n).real {π | ∀ j : Fin k, π (j.castLE hk) = u j} - ((n : ℝ) ^ k)⁻¹| :=
  rfl

/-- Nonnegativity of `Papers.arxiv_2108_08661.dTV`. -/
theorem dTV_nonneg {k n : ℕ} (hk : k ≤ n) : 0 ≤ dTV hk :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Set `D_n` of injective `k`-tuples in `Fin k → Fin n`. -/
def distinctSet (k n : ℕ) : Set (Fin k → Fin n) :=
  {u | Function.Injective u}

/-- Definitional unfolding of `Papers.arxiv_2108_08661.distinctSet`. -/
theorem distinctSet_def (k n : ℕ) : distinctSet k n = {u | Function.Injective u} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2108_08661.distinctSet`. -/
@[simp, grind =]
theorem mem_distinctSet_iff {k n : ℕ} {u : Fin k → Fin n} :
    u ∈ distinctSet k n ↔ Function.Injective u :=
  Iff.rfl

/-- Set `G_n` of `k`-tuples `u` whose prefix probability under `parkingLaw n` is at least
`(n - k)! / n!`. -/
noncomputable def goodSet {k n : ℕ} (hk : k ≤ n) : Set (Fin k → Fin n) :=
  {u | (((n - k).factorial : ℝ) / (n.factorial : ℝ)) ≤
    (parkingLaw n).real {π | ∀ j : Fin k, π (j.castLE hk) = u j}}

/-- Definitional unfolding of `Papers.arxiv_2108_08661.goodSet`. -/
theorem goodSet_def {k n : ℕ} (hk : k ≤ n) :
    goodSet hk = {u | (((n - k).factorial : ℝ) / (n.factorial : ℝ)) ≤
      (parkingLaw n).real {π | ∀ j : Fin k, π (j.castLE hk) = u j}} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2108_08661.goodSet`. -/
@[simp, grind =]
theorem mem_goodSet_iff {k n : ℕ} (hk : k ≤ n) {u : Fin k → Fin n} :
    u ∈ goodSet hk ↔ (((n - k).factorial : ℝ) / (n.factorial : ℝ)) ≤
      (parkingLaw n).real {π | ∀ j : Fin k, π (j.castLE hk) = u j} :=
  Iff.rfl

/-- Excess prefix mass `δ(k, n)` summed over distinct tuples in `D_n ∩ G_n`. -/
noncomputable def deltaTV {k n : ℕ} (hk : k ≤ n) : ℝ := by
  classical
  exact ∑ u ∈ Finset.univ.filter (fun u : Fin k → Fin n ↦ u ∈ distinctSet k n ∩ goodSet hk),
    ((parkingLaw n).real {π | ∀ j : Fin k, π (j.castLE hk) = u j} -
      (((n - k).factorial : ℝ) / (n.factorial : ℝ)))

/-- Definitional unfolding of `Papers.arxiv_2108_08661.deltaTV`. -/
theorem deltaTV_def {k n : ℕ} (hk : k ≤ n)
    [DecidablePred (fun u : Fin k → Fin n ↦ u ∈ distinctSet k n ∩ goodSet hk)] :
    deltaTV hk =
      ∑ u ∈ Finset.univ.filter (fun u : Fin k → Fin n ↦ u ∈ distinctSet k n ∩ goodSet hk),
        ((parkingLaw n).real {π | ∀ j : Fin k, π (j.castLE hk) = u j} -
          (((n - k).factorial : ℝ) / (n.factorial : ℝ))) := by
  unfold deltaTV
  congr 1
  exact Finset.filter_congr_decidable _ _ _

/-- Nonnegativity of `Papers.arxiv_2108_08661.deltaTV`. -/
theorem deltaTV_nonneg {k n : ℕ} (hk : k ≤ n) : 0 ≤ deltaTV hk := by
  classical
  rw [deltaTV_def]
  refine Finset.sum_nonneg fun u hu ↦ ?_
  have hg : u ∈ goodSet hk := ((Finset.mem_filter.mp hu).2).2
  linarith [mem_goodSet_iff hk |>.mp hg]

end Definitions

/-! ### 2. Distinctness Bounds and Reduction to `δ(k, n)` (`Lemma \ref{Igor trick}`) -/

section DistinctnessBounds

private lemma probReal_compl' {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {s : Set Ω} (hs : MeasurableSet s) :
    μ.real sᶜ = 1 - μ.real s := by
  have hadd : μ s + μ sᶜ = 1 := by
    rw [measure_add_measure_compl hs, measure_univ]
  have hreal : μ.real s + μ.real sᶜ = 1 := by
    have h1 : (μ s + μ sᶜ).toReal = (1 : ℝ≥0∞).toReal := congrArg ENNReal.toReal hadd
    rwa [ENNReal.toReal_add (measure_ne_top μ s) (measure_ne_top μ sᶜ),
      ENNReal.toReal_one] at h1
  linarith

private lemma uniformOn_real_coord_eq {k n : ℕ} (hn : 0 < n) {r s : Fin k} (hrs : r ≠ s) :
    (uniformOn (Set.univ : Set (Fin k → Fin n))).real {u : Fin k → Fin n | u r = u s} =
      (n : ℝ)⁻¹ := by
  classical
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 ↦ by subst hk0; exact Fin.elim0 r
  let S : Finset (Fin k → Fin n) := Finset.univ.filter fun u : Fin k → Fin n ↦ u r = u s
  have hcard_S : S.card = n ^ (k - 1) := by
    let e : ↥S ≃ ({t : Fin k // t ≠ r} → Fin n) :=
      { toFun := fun u t ↦ u.1 t.1
        invFun := fun g ↦
          ⟨fun t ↦ if ht : t = r then g ⟨s, hrs.symm⟩ else g ⟨t, ht⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
        left_inv := fun u ↦ by
          ext t
          by_cases ht : t = r
          · subst ht
            simp only [↓reduceDIte]
            exact congrArg Fin.val ((Finset.mem_filter.mp u.2).2).symm
          · simp [ht]
        right_inv := fun g ↦ by
          ext ⟨t, ht⟩
          simp [ht] }
    rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]
    have hcard_eq : Fintype.card {t : Fin k // t = r} = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨⟨r, rfl⟩, fun ⟨t, ht⟩ ↦ Subtype.ext ht⟩
    have hsub_card : Fintype.card {t : Fin k // t ≠ r} = k - 1 := by
      rw [Fintype.card_subtype_compl (fun t : Fin k ↦ t = r), hcard_eq, Fintype.card_fin]
    rw [hsub_card]
  have hset_eq : ({u : Fin k → Fin n | u r = u s} : Set (Fin k → Fin n)) = S := by
    ext u; simp [S]
  rw [hset_eq, Finset.uniformOn_univ_real_finset]
  simp only [hcard_S, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  have hpow : (n : ℝ) ^ k = (n : ℝ) ^ (k - 1) * (n : ℝ) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk1, pow_succ]
  rw [hpow]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hpow0 : (n : ℝ) ^ (k - 1) ≠ 0 := pow_ne_zero _ hn0
  field_simp [hn0, hpow0]

/-- **Finite union bound for uniform non-distinctness**: for `0 < n`, the probability that a
uniform `k`-tuple in `Fin k → Fin n` fails to be injective is at most `k(k - 1) / (2n)`. -/
theorem uniformOn_real_distinctSet_compl_le {k n : ℕ} (hn : 0 < n) :
    1 - (uniformOn (Set.univ : Set (Fin k → Fin n))).real (distinctSet k n) ≤
      (k * (k - 1) : ℝ) / (2 * (n : ℝ)) := by
  classical
  have huniv_ne : (Set.univ : Set (Fin k → Fin n)).Nonempty :=
    ⟨fun _ ↦ ⟨0, hn⟩, Set.mem_univ _⟩
  have hprob : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin k → Fin n))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ huniv_ne
  rw [← probReal_compl' _ MeasurableSet.of_discrete]
  let pairs : Finset (Fin k × Fin k) := Finset.univ.filter fun p : Fin k × Fin k ↦ p.1 < p.2
  have hsub : (distinctSet k n)ᶜ ⊆ ⋃ p ∈ pairs, {u : Fin k → Fin n | u p.1 = u p.2} := by
    intro u hu
    rw [Set.mem_compl_iff, mem_distinctSet_iff, Function.Injective] at hu
    push Not at hu
    obtain ⟨r, s, heq, hne⟩ := hu
    rcases lt_trichotomy r s with hlt | rfl | hgt
    · exact Set.mem_iUnion₂.mpr ⟨(r, s), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, heq⟩
    · exact absurd rfl hne
    · exact Set.mem_iUnion₂.mpr ⟨(s, r), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, heq.symm⟩
  have hcard_pairs : pairs.card = k * (k - 1) / 2 := by
    let pairsGt : Finset (Fin k × Fin k) := Finset.univ.filter fun p : Fin k × Fin k ↦ p.2 < p.1
    let offDiag : Finset (Fin k × Fin k) := Finset.univ.filter fun p : Fin k × Fin k ↦ p.1 ≠ p.2
    let diag : Finset (Fin k × Fin k) := Finset.univ.filter fun p : Fin k × Fin k ↦ p.1 = p.2
    have hdisj1 : Disjoint pairs pairsGt :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
    have hunion1 : pairs ∪ pairsGt = offDiag := by
      ext p; simp only [pairs, pairsGt, offDiag, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact ne_iff_lt_or_gt.symm
    have hswap : pairs.card = pairsGt.card :=
      Finset.card_bij (fun p _ ↦ (p.2, p.1))
        (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
        (fun _ _ _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
        (fun p hp ↦ ⟨(p.2, p.1),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, rfl⟩)
    have hdisj2 : Disjoint offDiag diag := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1 h2
    have hunion2 : offDiag ∪ diag = Finset.univ := by
      ext p; simp only [offDiag, diag, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]
      exact ne_or_eq p.1 p.2
    have hdiag_card : diag.card = k := by
      let e : Fin k ≃ ↥diag :=
        { toFun := fun i ↦ ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
          invFun := fun p ↦ p.1.1
          left_inv := fun _ ↦ rfl
          right_inv := fun p ↦ Subtype.ext (Prod.ext rfl (Finset.mem_filter.mp p.2).2) }
      rw [← Fintype.card_coe, ← Fintype.card_congr e, Fintype.card_fin]
    have htot : offDiag.card + diag.card = k * k := by
      rw [← Finset.card_union_of_disjoint hdisj2, hunion2, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin]
    have hoff : offDiag.card = pairs.card + pairs.card := by
      rw [← hunion1, Finset.card_union_of_disjoint hdisj1, hswap]
    have hmul_sub : k * k - k = k * (k - 1) := by
      rw [Nat.mul_sub_left_distrib, mul_one]
    omega
  have hunion_le := measureReal_biUnion_finset_le
    (μ := uniformOn (Set.univ : Set (Fin k → Fin n))) pairs
    (fun p : Fin k × Fin k ↦ {u : Fin k → Fin n | u p.1 = u p.2})
  have hterm : ∀ p ∈ pairs,
      (uniformOn (Set.univ : Set (Fin k → Fin n))).real {u : Fin k → Fin n | u p.1 = u p.2} =
        (n : ℝ)⁻¹ := fun p hp ↦
    uniformOn_real_coord_eq hn (ne_of_lt (Finset.mem_filter.mp hp).2)
  calc (uniformOn (Set.univ : Set (Fin k → Fin n))).real (distinctSet k n)ᶜ
      ≤ (uniformOn (Set.univ : Set (Fin k → Fin n))).real
          (⋃ p ∈ pairs, {u : Fin k → Fin n | u p.1 = u p.2}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ p ∈ pairs, (uniformOn (Set.univ : Set (Fin k → Fin n))).real
          {u : Fin k → Fin n | u p.1 = u p.2} := hunion_le
    _ = ∑ _p ∈ pairs, (n : ℝ)⁻¹ := Finset.sum_congr rfl hterm
    _ = (pairs.card : ℝ) * (n : ℝ)⁻¹ := by simp
    _ = ((k * (k - 1) / 2 : ℕ) : ℝ) * (n : ℝ)⁻¹ := by rw [hcard_pairs]
    _ ≤ ((k * (k - 1) : ℝ) / 2) * (n : ℝ)⁻¹ := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hnat : ((k * (k - 1) / 2 : ℕ) : ℝ) * 2 ≤ ((k * (k - 1) : ℕ) : ℝ) := by
            exact_mod_cast Nat.div_mul_le_self (k * (k - 1)) 2
          have hprod : ((k * (k - 1) : ℕ) : ℝ) ≤ (k : ℝ) * ((k : ℝ) - 1) := by
            rcases Nat.eq_zero_or_pos k with rfl | hk1
            · simp
            · push_cast [Nat.cast_sub hk1]; rfl
          linarith
    _ = (k * (k - 1) : ℝ) / (2 * (n : ℝ)) := by ring

private lemma eventually_natCast_le_sqrt_of_isLittleO {k : ℕ → ℕ}
    (hk_o : IsLittleO atTop (fun n ↦ (k n : ℝ)) (fun n ↦ Real.sqrt (n : ℝ))) :
    ∀ᶠ n in atTop, (k n : ℝ) ≤ Real.sqrt (n : ℝ) := by
  have hb := hk_o.bound (by norm_num : (0 : ℝ) < 1)
  filter_upwards [hb] with n hn
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _),
    one_mul] at hn
  exact hn

/-- **Asymptotic non-distinctness rate for i.i.d. uniform tuples**: if `k_n = o(√n)`, then
`1 - P((U_n(1), ..., U_n(k_n)) ∈ D_n) = O(k_n / √n)`. -/
theorem isBigO_one_sub_uniformOn_distinctSet {k : ℕ → ℕ}
    (hk_o : IsLittleO atTop (fun n ↦ (k n : ℝ)) (fun n ↦ Real.sqrt (n : ℝ))) :
    IsBigO atTop
      (fun n ↦ 1 - (uniformOn (Set.univ : Set (Fin (k n) → Fin n))).real (distinctSet (k n) n))
      (fun n ↦ (k n : ℝ) / Real.sqrt (n : ℝ)) := by
  have hk_ev := eventually_natCast_le_sqrt_of_isLittleO hk_o
  have hle_ev : ∀ᶠ n in atTop,
      ‖1 - (uniformOn (Set.univ : Set (Fin (k n) → Fin n))).real (distinctSet (k n) n)‖ ≤
        1 * ‖(k n : ℝ) / Real.sqrt (n : ℝ)‖ := by
    filter_upwards [eventually_ge_atTop 1, hk_ev] with n hn hk_sqrt
    have huniv_ne : (Set.univ : Set (Fin (k n) → Fin n)).Nonempty :=
      ⟨fun _ ↦ ⟨0, by omega⟩, Set.mem_univ _⟩
    have hprob : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin (k n) → Fin n))) :=
      isProbabilityMeasure_uniformOn Set.finite_univ huniv_ne
    have hnn : 0 ≤ 1 - (uniformOn (Set.univ : Set (Fin (k n) → Fin n))).real
        (distinctSet (k n) n) := by
      rw [← probReal_compl' _ MeasurableSet.of_discrete]; exact measureReal_nonneg
    rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (by positivity), one_mul]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
    calc 1 - (uniformOn (Set.univ : Set (Fin (k n) → Fin n))).real (distinctSet (k n) n)
        ≤ ((k n : ℝ) * ((k n : ℝ) - 1)) / (2 * (n : ℝ)) :=
            uniformOn_real_distinctSet_compl_le (by omega)
      _ ≤ ((k n : ℝ) * Real.sqrt (n : ℝ)) / (2 * (n : ℝ)) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)) (by positivity)
      _ ≤ ((k n : ℝ) * Real.sqrt (n : ℝ)) / (n : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hn_pos (by linarith)
      _ = ((k n : ℝ) * Real.sqrt (n : ℝ)) / (Real.sqrt (n : ℝ) ^ 2) := by rw [hsq]
      _ = (k n : ℝ) / Real.sqrt (n : ℝ) := by field_simp [hsqrt_pos.ne']
  exact IsBigO.of_bound 1 hle_ev

private lemma card_perm_restrict_eq {m : ℕ} :
    ∀ {k : ℕ} (hk : k ≤ m) (w : Fin k → Fin m), Function.Injective w →
      (Finset.univ.filter fun τ : Equiv.Perm (Fin m) ↦
        ∀ j : Fin k, τ (j.castLE hk) = w j).card = (m - k).factorial
  | 0, hk, w, _ => by
    have hall : (Finset.univ.filter fun τ : Equiv.Perm (Fin m) ↦
        ∀ j : Fin 0, τ (j.castLE hk) = w j) = Finset.univ := by
      ext τ; simp
    rw [hall, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, Nat.sub_zero]
  | k' + 1, hk, w, hw => by
    cases m with
    | zero => omega
    | succ m' =>
      have hk' : k' ≤ m' := Nat.le_of_succ_le_succ hk
      let y₀ : Fin (m' + 1) := w (Fin.last k')
      let x₀ : Fin (m' + 1) := (Fin.last k').castLE hk
      let π₀ : Equiv.Perm (Fin (m' + 1)) := Equiv.swap y₀ (Fin.last m')
      let ρ₀ : Equiv.Perm (Fin (m' + 1)) := Equiv.swap x₀ (Fin.last m')
      have hw_ne_last : ∀ j : Fin k', π₀ (w j.castSucc) ≠ Fin.last m' := by
        intro j h
        have heq : w j.castSucc = y₀ := π₀.injective (h.trans (Equiv.swap_apply_left _ _).symm)
        have hlast : j.castSucc = Fin.last k' := hw heq
        have hv : j.1 = k' := congrArg Fin.val hlast
        omega
      let w' : Fin k' → Fin m' := fun j ↦ (π₀ (w j.castSucc)).castPred (hw_ne_last j)
      have hw'_inj : Function.Injective w' := fun j₁ j₂ h ↦ by
        have hv : (π₀ (w j₁.castSucc)).1 = (π₀ (w j₂.castSucc)).1 := by
          simpa [w'] using congrArg Fin.val h
        have h1 : π₀ (w j₁.castSucc) = π₀ (w j₂.castSucc) := Fin.ext hv
        exact Fin.castSucc_injective _ (hw (π₀.injective h1))
      let S_full := Finset.univ.filter fun τ : Equiv.Perm (Fin (m' + 1)) ↦
        ∀ j : Fin (k' + 1), τ (j.castLE hk) = w j
      let S_fix := Finset.univ.filter fun σ : Equiv.Perm (Fin (m' + 1)) ↦
        σ (Fin.last m') = Fin.last m' ∧
          ∀ j : Fin k', σ (j.castLE hk').castSucc = (w' j).castSucc
      let S_prev := Finset.univ.filter fun τ' : Equiv.Perm (Fin m') ↦
        ∀ j : Fin k', τ' (j.castLE hk') = w' j
      have hρ_cast : ∀ j : Fin k', ρ₀ (j.castLE hk').castSucc = j.castSucc.castLE hk := by
        intro j
        have hne1 : (j.castLE hk').castSucc ≠ x₀ := by
          intro h; have hv := congrArg Fin.val h; simp [x₀] at hv; omega
        have hne2 : (j.castLE hk').castSucc ≠ Fin.last m' := Fin.castSucc_ne_last _
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
        rfl
      let e1 : ↥S_full ≃ ↥S_fix :=
        { toFun := fun τ ↦
            ⟨π₀ * τ.1 * ρ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by
                simp only [Equiv.Perm.coe_mul, Function.comp_apply, ρ₀,
                  Equiv.swap_apply_right, x₀]
                rw [(Finset.mem_filter.mp τ.2).2 (Fin.last k')]
                exact Equiv.swap_apply_left y₀ (Fin.last m'),
              fun j ↦ by
                simp only [Equiv.Perm.coe_mul, Function.comp_apply, hρ_cast j,
                  (Finset.mem_filter.mp τ.2).2 j.castSucc, w', Fin.castSucc_castPred]⟩⟩
          invFun := fun σ ↦
            ⟨π₀ * σ.1 * ρ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ by
              cases j using Fin.lastCases with
              | last =>
                simp only [Equiv.Perm.coe_mul, Function.comp_apply, ρ₀, x₀,
                  Equiv.swap_apply_left, (Finset.mem_filter.mp σ.2).2.1, π₀,
                  Equiv.swap_apply_right, y₀]
              | cast j₀ =>
                have hρ_inv : ρ₀ (j₀.castSucc.castLE hk) = (j₀.castLE hk').castSucc := by
                  rw [← hρ_cast j₀, Equiv.swap_apply_self]
                simp only [Equiv.Perm.coe_mul, Function.comp_apply, hρ_inv,
                  (Finset.mem_filter.mp σ.2).2.2 j₀, w', Fin.castSucc_castPred, π₀,
                  Equiv.swap_apply_self]⟩⟩
          left_inv := fun τ ↦ Subtype.ext (by ext x; simp [π₀, ρ₀])
          right_inv := fun σ ↦ Subtype.ext (by ext x; simp [π₀, ρ₀]) }
      let e2 : ↥S_fix ≃ ↥S_prev :=
        { toFun := fun σ ↦
            ⟨{ toFun := fun j ↦ (σ.1 j.castSucc).castPred (fun hlast ↦
                 Fin.castSucc_ne_last j
                   (σ.1.injective (hlast.trans (Finset.mem_filter.mp σ.2).2.1.symm)))
               invFun := fun i ↦ (σ.1.symm i.castSucc).castPred (fun hlast ↦
                 Fin.castSucc_ne_last i
                   ((σ.1.symm_apply_eq.mp hlast).trans (Finset.mem_filter.mp σ.2).2.1))
               left_inv := fun j ↦ by ext; simp
               right_inv := fun i ↦ by ext; simp },
             Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ by
               have hσj := (Finset.mem_filter.mp σ.2).2.2 j
               ext; simpa using congrArg Fin.val hσj⟩⟩
          invFun := fun τ' ↦
            ⟨{ toFun := fun x ↦ if hx : x = Fin.last m' then Fin.last m'
                 else (τ'.1 (x.castPred hx)).castSucc
               invFun := fun x ↦ if hx : x = Fin.last m' then Fin.last m'
                 else (τ'.1.symm (x.castPred hx)).castSucc
               left_inv := fun x ↦ by
                 by_cases hx : x = Fin.last m' <;> simp [hx, Fin.castSucc_ne_last]
               right_inv := fun x ↦ by
                 by_cases hx : x = Fin.last m' <;> simp [hx, Fin.castSucc_ne_last] },
             Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, fun j ↦ by
               dsimp only [Equiv.coe_fn_mk]
               split_ifs with h
               · exact absurd h (Fin.castSucc_ne_last _)
               · rw [Fin.castPred_castSucc]
                 exact congrArg Fin.castSucc ((Finset.mem_filter.mp τ'.2).2 j)⟩⟩
          left_inv := fun σ ↦ Subtype.ext (Equiv.ext fun x ↦ by
            dsimp only [Equiv.coe_fn_mk]
            split_ifs with hx
            · subst hx; exact (Finset.mem_filter.mp σ.2).2.1.symm
            · ext; simp)
          right_inv := fun τ' ↦ Subtype.ext (Equiv.ext fun j ↦ by
            dsimp only [Equiv.coe_fn_mk]
            split_ifs with hx
            · exact absurd hx (Fin.castSucc_ne_last _)
            · ext; simp) }
      have hrec := card_perm_restrict_eq hk' w' hw'_inj
      rw [show (Finset.univ.filter fun τ : Equiv.Perm (Fin (m' + 1)) ↦
            ∀ j : Fin (k' + 1), τ (j.castLE hk) = w j) = S_full from rfl,
          ← Fintype.card_coe, Fintype.card_congr e1, Fintype.card_congr e2,
          Fintype.card_coe, hrec, Nat.succ_sub_succ]

private lemma card_perm_apply_zero_and_map_eq {n' k : ℕ} (hk : k ≤ n' + 1)
    (w : Fin k → Fin (n' + 1)) (hw : Function.Injective w) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin (n' + 2)) ↦
        σ 0 = 0 ∧ ∀ j : Fin k, σ (j.castLE hk).succ = (w j).succ).card =
      (n' + 1 - k).factorial := by
  let S_perm := Finset.univ.filter fun σ : Equiv.Perm (Fin (n' + 2)) ↦
    σ 0 = 0 ∧ ∀ j : Fin k, σ (j.castLE hk).succ = (w j).succ
  let S_sub := Finset.univ.filter fun τ : Equiv.Perm (Fin (n' + 1)) ↦
    ∀ j : Fin k, τ (j.castLE hk) = w j
  let e : ↥S_perm ≃ ↥S_sub :=
    { toFun := fun σ ↦
        ⟨{ toFun := fun j ↦ (σ.1 j.succ).pred (fun h0 ↦
              Fin.succ_ne_zero j (σ.1.injective (h0.trans (Finset.mem_filter.mp σ.2).2.1.symm)))
           invFun := fun i ↦ (σ.1.symm i.succ).pred (fun h0 ↦
              Fin.succ_ne_zero i
                ((σ.1.symm_apply_eq.mp h0).trans (Finset.mem_filter.mp σ.2).2.1))
           left_inv := fun j ↦ by ext; simp [Fin.succ_pred]
           right_inv := fun i ↦ by ext; simp [Fin.succ_pred] },
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ by
           have hσj := (Finset.mem_filter.mp σ.2).2.2 j
           have hv : (σ.1 (j.castLE hk).succ).1 = (w j).1 + 1 := congrArg Fin.val hσj
           ext
           simp [hv]⟩⟩
      invFun := fun τ ↦
        ⟨{ toFun := fun x ↦ if hx : x = 0 then 0 else (τ.1 (x.pred hx)).succ
           invFun := fun x ↦ if hx : x = 0 then 0 else (τ.1.symm (x.pred hx)).succ
           left_inv := fun x ↦ by
             by_cases hx : x = 0 <;> simp [hx, Fin.succ_ne_zero]
           right_inv := fun x ↦ by
             by_cases hx : x = 0 <;> simp [hx, Fin.succ_ne_zero] },
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, fun j ↦ by
           dsimp only [Equiv.coe_fn_mk]
           split_ifs with h
           · exact absurd h (Fin.succ_ne_zero _)
           · rw [Fin.pred_succ]
             exact congrArg Fin.succ ((Finset.mem_filter.mp τ.2).2 j)⟩⟩
      left_inv := fun σ ↦ Subtype.ext (Equiv.ext fun x ↦ by
        dsimp only [Equiv.coe_fn_mk]
        split_ifs with hx
        · subst hx; exact (Finset.mem_filter.mp σ.2).2.1.symm
        · ext; simp)
      right_inv := fun τ ↦ Subtype.ext (Equiv.ext fun j ↦ by
        dsimp only [Equiv.coe_fn_mk]
        split_ifs with hx
        · exact absurd hx (Fin.succ_ne_zero _)
        · ext; simp) }
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_coe]
  exact card_perm_restrict_eq hk w hw

private lemma descFactorial_succ_div_eq {n' k : ℕ} (hk : k ≤ n' + 1) :
    ((n' + 1).descFactorial k : ℝ) / ((n' + 1).factorial : ℝ) =
      (((n' + 1 - k).factorial : ℝ))⁻¹ := by
  have hfac : ((n' + 1).factorial : ℝ) =
      ((n' + 1).descFactorial k : ℝ) * ((n' + 1 - k).factorial : ℝ) := by
    have hnat : (n' + 1).factorial = (n' + 1).descFactorial k * (n' + 1 - k).factorial := by
      rw [mul_comm]; exact (Nat.factorial_mul_descFactorial hk).symm
    exact_mod_cast hnat
  have hdesc_pos : ((n' + 1).descFactorial k : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hk).ne'
  rw [hfac, div_mul_eq_div_div, div_self hdesc_pos, one_div]

private lemma parkingLaw_real_injective_compl_le_aux {n' k : ℕ}
    (hk1 : 0 < k) (hk : k ≤ n' + 1) :
    1 - (parkingLaw (n' + 1)).real
        {π | Function.Injective (fun j : Fin k ↦ π (j.castLE hk))} ≤
      (k : ℝ) / ((n' + 1 : ℕ) : ℝ) +
        (k * (k - 1) : ℝ) / (2 * (((n' + 1 : ℕ) : ℝ) + 1)) := by
  classical
  let _ : MeasurableSpace {T : SimpleGraph (Fin (n' + 2)) // T.IsTree} := ⊤
  by_cases hk_eq : k = n' + 1
  · subst hk_eq
    have hn1_ne : ((n' + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hnn : 0 ≤ (parkingLaw (n' + 1)).real
        {π | Function.Injective (fun j : Fin (n' + 1) ↦ π (j.castLE hk))} := measureReal_nonneg
    have hrem : 0 ≤ (((n' + 1 : ℕ) : ℝ) * (((n' + 1 : ℕ) : ℝ) - 1)) /
        (2 * (((n' + 1 : ℕ) : ℝ) + 1)) := by
      have hk1_R : (1 : ℝ) ≤ ((n' + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n' + 1)
      positivity
    rw [div_self hn1_ne]
    linarith
  have hk' : k ≤ n' := by omega
  let μ := uniformOn (Set.univ : Set {T : SimpleGraph (Fin (n' + 2)) // T.IsTree})
  have huniv_ne : (Set.univ : Set {T : SimpleGraph (Fin (n' + 2)) // T.IsTree}).Nonempty :=
    ⟨⟨ofMaxLeafPruferCode (fun _ : Fin n' ↦ (0 : Fin (n' + 2))),
      isTree_ofMaxLeafPruferCode _⟩, Set.mem_univ _⟩
  have hprob_μ : IsProbabilityMeasure μ := isProbabilityMeasure_uniformOn Set.finite_univ huniv_ne
  have htree_eq :
      (parkingLaw (n' + 1)).real
          {π | Function.Injective (fun j : Fin k ↦ π (j.castLE hk))} =
        μ.real {T | Function.Injective
          (fun j : Fin k ↦ T.2.treeParent 0 ((j.castLE hk).succ))} := by
    rw [← map_treeBfsParkingEquiv_val_uniformOn_univ (n' + 1), measureReal_def,
      Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete, ← measureReal_def]
    congr 1
    ext T
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    constructor
    · intro hinj j₁ j₂ hp
      apply hinj
      simp only [Fin.ext_iff, treeBfsParkingEquiv_apply, treeToParking_apply_val]
      dsimp only at hp
      rw [hp]
    · intro hinj j₁ j₂ hr
      apply hinj
      simp only [Fin.ext_iff, treeBfsParkingEquiv_apply, treeToParking_apply_val] at hr
      exact (bfsRank T.1 T.2).injective (Fin.ext hr)
  let W : Finset (Fin k → Fin (n' + 1)) :=
    Finset.univ.filter fun w : Fin k → Fin (n' + 1) ↦ Function.Injective w
  have hW_card : W.card = (n' + 1).descFactorial k := by
    let e : ↥W ≃ (Fin k ↪ Fin (n' + 1)) :=
      { toFun := fun w ↦ ⟨w.1, (Finset.mem_filter.mp w.2).2⟩
        invFun := fun f ↦ ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, f.injective⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_embedding_eq, Fintype.card_fin,
      Fintype.card_fin]
  let U_inj : Finset (Fin k → Fin n') :=
    Finset.univ.filter fun u : Fin k → Fin n' ↦ Function.Injective u
  have hU_card : U_inj.card = n'.descFactorial k := by
    let e : ↥U_inj ≃ (Fin k ↪ Fin n') :=
      { toFun := fun u ↦ ⟨u.1, (Finset.mem_filter.mp u.2).2⟩
        invFun := fun f ↦ ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, f.injective⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_embedding_eq, Fintype.card_fin,
      Fintype.card_fin]
  have hdesc_pos : (0 : ℝ) < ((n' + 1).descFactorial k : ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hk)
  have hlow : 1 - ((k : ℝ) / ((n' + 1 : ℕ) : ℝ) +
      (k * (k - 1) : ℝ) / (2 * ((n' + 2 : ℕ) : ℝ))) ≤
      μ.real {T | Function.Injective
        (fun j : Fin k ↦ T.2.treeParent 0 ((j.castLE hk).succ))} := by
    have hperm_inv : ∀ w ∈ W,
        μ.real {T | Function.Injective
          (fun j : Fin k ↦ T.2.treeParent 0 ((j.castLE hk).succ))} =
        μ.real {T | Function.Injective
          (fun j : Fin k ↦ T.2.treeParent 0 (w j).succ)} := fun w hw ↦ by
      have hw_inj : Function.Injective w := (Finset.mem_filter.mp hw).2
      let S₀ := Finset.univ.filter fun σ : Equiv.Perm (Fin (n' + 2)) ↦
        σ 0 = 0 ∧ ∀ j : Fin k, σ (j.castLE hk).succ = (w j).succ
      have hS₀_ne : S₀.Nonempty := by
        rw [← Finset.card_pos, card_perm_apply_zero_and_map_eq hk w hw_inj]
        exact Nat.factorial_pos _
      obtain ⟨σ, hσ_mem⟩ := hS₀_ne
      obtain ⟨hσ0, hσj⟩ := (Finset.mem_filter.mp hσ_mem).2
      have hmap_σ := map_permTreeEquiv_uniformOn (V := Fin (n' + 2)) σ
      dsimp only at hmap_σ
      change μ.map (permTreeEquiv σ) = μ at hmap_σ
      conv_rhs => rw [← hmap_σ]
      rw [measureReal_def (μ := μ.map _),
        Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
        ← measureReal_def]
      congr 1
      ext T
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      constructor
      · intro hinj j₁ j₂ hp
        apply hinj
        dsimp only at hp
        rw [← hσj j₁, ← hσj j₂,
          treeParent_permTreeEquiv_of_apply_zero hσ0 T.2 _,
          treeParent_permTreeEquiv_of_apply_zero hσ0 T.2 _] at hp
        exact σ.injective hp
      · intro hinj j₁ j₂ hp
        apply hinj
        dsimp only at hp ⊢
        rw [← hσj j₁, ← hσj j₂,
          treeParent_permTreeEquiv_of_apply_zero hσ0 T.2 _,
          treeParent_permTreeEquiv_of_apply_zero hσ0 T.2 _, hp]
    have hdesc1 : (n' + 1).descFactorial k = (n' + 1) * n'.descFactorial (k - 1) := by
      cases k with
      | zero => omega
      | succ k' => rw [Nat.add_sub_cancel_right, Nat.succ_descFactorial_succ]
    have hdesc2 : n'.descFactorial k = n'.descFactorial (k - 1) * (n' + 1 - k) := by
      cases k with
      | zero => omega
      | succ k' =>
        rw [Nat.add_sub_cancel_right, Nat.descFactorial_succ]
        have hsub_eq : n' - k' = n' + 1 - (k' + 1) := by omega
        rw [hsub_eq, mul_comm]
    have hcast_diff : (((n' + 1).descFactorial k : ℝ) - (n'.descFactorial k : ℝ)) =
        (k : ℝ) * (n'.descFactorial (k - 1) : ℝ) := by
      have h1 : ((n' + 1).descFactorial k : ℝ) =
          ((n' + 1 : ℕ) : ℝ) * (n'.descFactorial (k - 1) : ℝ) := by exact_mod_cast hdesc1
      have h2 : (n'.descFactorial k : ℝ) =
          (n'.descFactorial (k - 1) : ℝ) * ((n' + 1 - k : ℕ) : ℝ) := by exact_mod_cast hdesc2
      rw [h1, h2]
      push_cast [Nat.cast_sub hk]
      ring
    have hZ_diff : (W.card : ℝ) - (n'.descFactorial k : ℝ) ≤
        ((n' + 1).descFactorial k : ℝ) * ((k : ℝ) / ((n' + 1 : ℕ) : ℝ)) := by
      rw [hW_card, hcast_diff]
      have hmul : ((n' + 1).descFactorial k : ℝ) * ((k : ℝ) / ((n' + 1 : ℕ) : ℝ)) =
          (k : ℝ) * (n'.descFactorial (k - 1) : ℝ) := by
        have hn1_ne : ((n' + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hdesc1_R : ((n' + 1).descFactorial k : ℝ) =
            ((n' + 1 : ℕ) : ℝ) * (n'.descFactorial (k - 1) : ℝ) := by exact_mod_cast hdesc1
        rw [hdesc1_R]
        field_simp [hn1_ne]
      rw [hmul]
    have hprufer_map := map_maxLeafPruferCode_uniformOn n'
    dsimp only at hprufer_map
    change μ.map (fun T ↦ maxLeafPruferCode T.1 T.2) =
      uniformOn (Set.univ : Set (Fin n' → Fin (n' + 2))) at hprufer_map
    have hterm_u : ∀ u ∈ U_inj,
        1 - (k * (k - 1) : ℝ) / (2 * ((n' + 2 : ℕ) : ℝ)) ≤
          μ.real {T | Function.Injective
            (fun j : Fin k ↦ maxLeafPruferCode T.1 T.2 (u j))} := by
      intro u hu
      have hu_inj : Function.Injective u := (Finset.mem_filter.mp hu).2
      let proj : (Fin n' → Fin (n' + 2)) → (Fin k → Fin (n' + 2)) := fun c j ↦ c (u j)
      have hfiber_card : ∀ v : Fin k → Fin (n' + 2),
          (Finset.univ.filter fun c : Fin n' → Fin (n' + 2) ↦ proj c = v).card =
            (n' + 2) ^ (n' - k) := by
        intro v
        let img : Finset (Fin n') := Finset.univ.image u
        have himg_card : img.card = k := by
          simpa [img] using Finset.card_image_of_injective Finset.univ hu_inj
        let e_fib : ↥(Finset.univ.filter fun c : Fin n' → Fin (n' + 2) ↦ proj c = v) ≃
            ({i : Fin n' // i ∉ img} → Fin (n' + 2)) :=
          { toFun := fun c i ↦ c.1 i.1
            invFun := fun g ↦
              ⟨fun i ↦ if hi : i ∈ img then v (Finset.mem_image.mp hi).choose else g ⟨i, hi⟩,
               Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun j ↦ by
                 dsimp [proj]
                 have hmem : u j ∈ img := Finset.mem_image_of_mem _ (Finset.mem_univ j)
                 rw [dite_eq_left hmem]
                 exact congrArg v (hu_inj (Finset.mem_image.mp hmem).choose_spec.2)⟩⟩
            left_inv := fun c ↦ Subtype.ext (funext fun i ↦ by
              dsimp only
              by_cases hi : i ∈ img
              · rw [dite_eq_left hi]
                have hc := (Finset.mem_filter.mp c.2).2
                exact (congrFun hc (Finset.mem_image.mp hi).choose).symm.trans
                  (congrArg c.1 (Finset.mem_image.mp hi).choose_spec.2)
              · exact dite_eq_right (fun h' ↦ absurd h' hi))
            right_inv := fun g ↦ funext fun ⟨i, hi⟩ ↦ by
              dsimp only
              exact dite_eq_right (fun h' ↦ absurd h' hi) }
        rw [← Fintype.card_coe, Fintype.card_congr e_fib, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, himg_card]
      have huniv_k : (Set.univ : Set (Fin k → Fin (n' + 2))).Nonempty :=
        ⟨fun _ ↦ 0, Set.mem_univ _⟩
      have huniv_n' : (Set.univ : Set (Fin n' → Fin (n' + 2))).Nonempty :=
        ⟨fun _ ↦ 0, Set.mem_univ _⟩
      have hmap_proj :
          (uniformOn (Set.univ : Set (Fin n' → Fin (n' + 2)))).map proj =
            uniformOn (Set.univ : Set (Fin k → Fin (n' + 2))) := by
        have hprob1 : IsProbabilityMeasure
            ((uniformOn (Set.univ : Set (Fin n' → Fin (n' + 2)))).map proj) :=
          (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr
            (isProbabilityMeasure_uniformOn Set.finite_univ huniv_n')
        have hprob2 : IsProbabilityMeasure
            (uniformOn (Set.univ : Set (Fin k → Fin (n' + 2)))) :=
          isProbabilityMeasure_uniformOn Set.finite_univ huniv_k
        refine Measure.ext_of_measureReal_singleton fun v ↦ ?_
        rw [measureReal_def, Measure.map_apply Measurable.of_discrete (measurableSet_singleton v),
          ← measureReal_def]
        have hpre_eq : proj ⁻¹' ({v} : Set (Fin k → Fin (n' + 2))) =
            ((Finset.univ.filter fun c : Fin n' → Fin (n' + 2) ↦ proj c = v : Finset _) :
              Set _) := by
          ext c; simp
        have hsing_eq : ({v} : Set (Fin k → Fin (n' + 2))) =
            (({v} : Finset (Fin k → Fin (n' + 2))) : Set _) := by simp
        rw [hpre_eq, Finset.uniformOn_univ_real_finset, hsing_eq,
          Finset.uniformOn_univ_real_finset]
        simp only [hfiber_card, Finset.card_singleton, Fintype.card_fun, Fintype.card_fin,
          Nat.cast_one, Nat.cast_pow]
        have hpow_eq : ((n' + 2 : ℕ) : ℝ) ^ n' =
            ((n' + 2 : ℕ) : ℝ) ^ (n' - k) * ((n' + 2 : ℕ) : ℝ) ^ k := by
          rw [← pow_add, Nat.sub_add_cancel hk']
        rw [hpow_eq]
        have hbase_ne : ((n' + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        have hpow1_ne : ((n' + 2 : ℕ) : ℝ) ^ (n' - k) ≠ 0 := pow_ne_zero _ hbase_ne
        have hpow2_ne : ((n' + 2 : ℕ) : ℝ) ^ k ≠ 0 := pow_ne_zero _ hbase_ne
        field_simp [hbase_ne, hpow1_ne, hpow2_ne]
      have hcomp_eq :
          {T : {T : SimpleGraph (Fin (n' + 2)) // T.IsTree} |
            Function.Injective (fun j : Fin k ↦ maxLeafPruferCode T.1 T.2 (u j))} =
          (fun T : {T : SimpleGraph (Fin (n' + 2)) // T.IsTree} ↦
            maxLeafPruferCode T.1 T.2) ⁻¹'
            {c : Fin n' → Fin (n' + 2) | proj c ∈ distinctSet k (n' + 2)} := by
        ext T; simp [proj, distinctSet]
      calc 1 - (k * (k - 1) : ℝ) / (2 * ((n' + 2 : ℕ) : ℝ))
          ≤ (uniformOn (Set.univ : Set (Fin k → Fin (n' + 2)))).real
              (distinctSet k (n' + 2)) := by
                linarith [uniformOn_real_distinctSet_compl_le (k := k) (n := n' + 2) (by omega)]
        _ = ((uniformOn (Set.univ : Set (Fin n' → Fin (n' + 2)))).map proj).real
              (distinctSet k (n' + 2)) := by rw [hmap_proj]
        _ = (uniformOn (Set.univ : Set (Fin n' → Fin (n' + 2)))).real
              {c : Fin n' → Fin (n' + 2) | proj c ∈ distinctSet k (n' + 2)} := by
                rw [measureReal_def,
                  Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
                  ← measureReal_def]; rfl
        _ = μ.real {T | Function.Injective
              (fun j : Fin k ↦ maxLeafPruferCode T.1 T.2 (u j))} := by
                rw [← hprufer_map, hcomp_eq, measureReal_def,
                  Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
                  ← measureReal_def]
    have hμ_real_eq : ∀ E : Set {T : SimpleGraph (Fin (n' + 2)) // T.IsTree},
        μ.real E =
          (∑ T : {T : SimpleGraph (Fin (n' + 2)) // T.IsTree}, if T ∈ E then (1 : ℝ) else 0) /
            (Fintype.card {T : SimpleGraph (Fin (n' + 2)) // T.IsTree} : ℝ) := by
      intro E
      have hset : E = ((Finset.univ.filter fun T ↦ T ∈ E : Finset _) : Set _) := by
        ext T; simp
      conv_lhs => rw [hset, Finset.uniformOn_univ_real_finset]
      congr 1
      rw [Finset.sum_boole]
    have hsum_U_le_W :
        ∑ u ∈ U_inj, μ.real {T | Function.Injective
          (fun j : Fin k ↦ maxLeafPruferCode T.1 T.2 (u j))} ≤
        ∑ w ∈ W, μ.real {T | Function.Injective
          (fun j : Fin k ↦ T.2.treeParent 0 (w j).succ)} := by
      simp_rw [hμ_real_eq, ← Finset.sum_div]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun T _ ↦ ?_
      let ℓ : Fin n' → Fin (n' + 1) := fun i ↦
        (maxLeafPruferLeafSeq T.1 T.2 i).pred (maxLeafPruferLeafSeq_ne_zero T.1 T.2 i)
      have hℓ_inj : Function.Injective ℓ := fun i₁ i₂ h ↦ by
        have hs : (ℓ i₁).succ = (ℓ i₂).succ := congrArg Fin.succ h
        simp only [ℓ, Fin.succ_pred] at hs
        exact maxLeafPruferLeafSeq_injective T.1 T.2 hs
      let embedFn : (Fin k → Fin n') → (Fin k → Fin (n' + 1)) := fun u ↦ ℓ ∘ u
      have hembed_inj : Set.InjOn embedFn (U_inj : Set (Fin k → Fin n')) := fun u₁ _ u₂ _ h ↦
        funext fun j ↦ hℓ_inj (congrFun h j)
      have hembed_maps : ∀ u ∈ U_inj, embedFn u ∈ W := fun u hu ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hℓ_inj.comp (Finset.mem_filter.mp hu).2⟩
      let fU : (Fin k → Fin n') → ℝ := fun u ↦
        @ite ℝ (T ∈ {T' : {T : SimpleGraph (Fin (n' + 2)) // T.IsTree} |
            Function.Injective (fun j : Fin k ↦ maxLeafPruferCode T'.1 T'.2 (u j))})
          (Classical.propDecidable _) 1 0
      let fW : (Fin k → Fin (n' + 1)) → ℝ := fun w ↦
        @ite ℝ (T ∈ {T' : {T : SimpleGraph (Fin (n' + 2)) // T.IsTree} |
            Function.Injective (fun j : Fin k ↦ T'.2.treeParent 0 (w j).succ)})
          (Classical.propDecidable _) 1 0
      change ∑ u ∈ U_inj, fU u ≤ ∑ w ∈ W, fW w
      have hterm : ∀ u ∈ U_inj, fU u = fW (embedFn u) := fun u _ ↦ by
        dsimp [fU, fW]
        split_ifs with h1 h2 h2
        · rfl
        · exfalso; apply h2; intro j₁ j₂ hp
          dsimp only at hp ⊢
          have s1 : (embedFn u j₁).succ = maxLeafPruferLeafSeq T.1 T.2 (u j₁) :=
            Fin.succ_pred _ (maxLeafPruferLeafSeq_ne_zero T.1 T.2 (u j₁))
          have s2 : (embedFn u j₂).succ = maxLeafPruferLeafSeq T.1 T.2 (u j₂) :=
            Fin.succ_pred _ (maxLeafPruferLeafSeq_ne_zero T.1 T.2 (u j₂))
          rw [s1, s2, ← maxLeafPruferCode_eq_treeParent, ← maxLeafPruferCode_eq_treeParent] at hp
          exact h1 hp
        · exfalso; apply h1; intro j₁ j₂ hp
          dsimp only at hp ⊢
          have s1 : (embedFn u j₁).succ = maxLeafPruferLeafSeq T.1 T.2 (u j₁) :=
            Fin.succ_pred _ (maxLeafPruferLeafSeq_ne_zero T.1 T.2 (u j₁))
          have s2 : (embedFn u j₂).succ = maxLeafPruferLeafSeq T.1 T.2 (u j₂) :=
            Fin.succ_pred _ (maxLeafPruferLeafSeq_ne_zero T.1 T.2 (u j₂))
          apply h2
          dsimp only
          rw [s1, s2, ← maxLeafPruferCode_eq_treeParent, ← maxLeafPruferCode_eq_treeParent]
          exact hp
        · rfl
      calc ∑ u ∈ U_inj, fU u = ∑ u ∈ U_inj, fW (embedFn u) := Finset.sum_congr rfl hterm
        _ = ∑ w ∈ U_inj.image embedFn, fW w := (Finset.sum_image hembed_inj).symm
        _ ≤ ∑ w ∈ W, fW w :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hembed_maps)
              fun _ _ _ ↦ by dsimp [fW]; split_ifs <;> norm_num
    have hsum1 : ((n' + 1).descFactorial k : ℝ) *
        (1 - ((k : ℝ) / ((n' + 1 : ℕ) : ℝ) +
          (k * (k - 1) : ℝ) / (2 * ((n' + 2 : ℕ) : ℝ)))) ≤
        ((n' + 1).descFactorial k : ℝ) *
          μ.real {T | Function.Injective
            (fun j : Fin k ↦ T.2.treeParent 0 ((j.castLE hk).succ))} := by
      have hsum_ge :
          (n'.descFactorial k : ℝ) * (1 - (k * (k - 1) : ℝ) / (2 * ((n' + 2 : ℕ) : ℝ))) ≤
            ∑ w ∈ W, μ.real {T | Function.Injective
              (fun j : Fin k ↦ T.2.treeParent 0 (w j).succ)} := by
        calc (n'.descFactorial k : ℝ) * (1 - (k * (k - 1) : ℝ) / (2 * ((n' + 2 : ℕ) : ℝ)))
            = ∑ _u ∈ U_inj, (1 - (k * (k - 1) : ℝ) / (2 * ((n' + 2 : ℕ) : ℝ))) := by
                rw [Finset.sum_const, hU_card, nsmul_eq_mul]
          _ ≤ ∑ u ∈ U_inj, μ.real {T | Function.Injective
                (fun j : Fin k ↦ maxLeafPruferCode T.1 T.2 (u j))} :=
                Finset.sum_le_sum hterm_u
          _ ≤ ∑ w ∈ W, μ.real {T | Function.Injective
                (fun j : Fin k ↦ T.2.treeParent 0 (w j).succ)} := hsum_U_le_W
      have hsum_emb :
          ∑ w ∈ W, μ.real {T | Function.Injective
            (fun j : Fin k ↦ T.2.treeParent 0 (w j).succ)} =
          ((n' + 1).descFactorial k : ℝ) *
            μ.real {T | Function.Injective
              (fun j : Fin k ↦ T.2.treeParent 0 ((j.castLE hk).succ))} := by
        rw [Finset.sum_congr rfl fun w hw ↦ (hperm_inv w hw).symm, Finset.sum_const, hW_card,
          nsmul_eq_mul]
      have hk1_R : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      have hk_sub_nn : 0 ≤ (k : ℝ) - 1 := by linarith
      have hA_le1 : 1 - (k * (k - 1) : ℝ) / (2 * ((n' + 2 : ℕ) : ℝ)) ≤ 1 := by
        have : 0 ≤ (k * (k - 1) : ℝ) / (2 * ((n' + 2 : ℕ) : ℝ)) := by positivity
        linarith
      have hdiff_nn : 0 ≤ (W.card : ℝ) - (n'.descFactorial k : ℝ) := by
        rw [hW_card, hcast_diff]
        positivity
      have hdiff_mul :
          ((W.card : ℝ) - (n'.descFactorial k : ℝ)) *
            (1 - (k * (k - 1) : ℝ) / (2 * ((n' + 2 : ℕ) : ℝ))) ≤
          (W.card : ℝ) - (n'.descFactorial k : ℝ) := by
        simpa using mul_le_mul_of_nonneg_left hA_le1 hdiff_nn
      calc ((n' + 1).descFactorial k : ℝ) *
              (1 - ((k : ℝ) / ((n' + 1 : ℕ) : ℝ) +
                (k * (k - 1) : ℝ) / (2 * ((n' + 2 : ℕ) : ℝ))))
          = ((n' + 1).descFactorial k : ℝ) *
              (1 - (k * (k - 1) : ℝ) / (2 * ((n' + 2 : ℕ) : ℝ))) -
              ((n' + 1).descFactorial k : ℝ) * ((k : ℝ) / ((n' + 1 : ℕ) : ℝ)) := by ring
        _ ≤ ((n' + 1).descFactorial k : ℝ) *
              (1 - (k * (k - 1) : ℝ) / (2 * ((n' + 2 : ℕ) : ℝ))) -
              ((W.card : ℝ) - (n'.descFactorial k : ℝ)) := by linarith
        _ = (n'.descFactorial k : ℝ) *
              (1 - (k * (k - 1) : ℝ) / (2 * ((n' + 2 : ℕ) : ℝ))) +
              ((W.card : ℝ) - (n'.descFactorial k : ℝ)) *
                (1 - (k * (k - 1) : ℝ) / (2 * ((n' + 2 : ℕ) : ℝ))) -
              ((W.card : ℝ) - (n'.descFactorial k : ℝ)) := by rw [← hW_card]; ring
        _ ≤ (n'.descFactorial k : ℝ) *
              (1 - (k * (k - 1) : ℝ) / (2 * ((n' + 2 : ℕ) : ℝ))) := by linarith
        _ ≤ ∑ w ∈ W, μ.real {T | Function.Injective
              (fun j : Fin k ↦ T.2.treeParent 0 (w j).succ)} := hsum_ge
        _ = ((n' + 1).descFactorial k : ℝ) *
              μ.real {T | Function.Injective
                (fun j : Fin k ↦ T.2.treeParent 0 ((j.castLE hk).succ))} := hsum_emb
    exact le_of_mul_le_mul_left hsum1 hdesc_pos
  rw [htree_eq]
  push_cast at hlow ⊢
  ring_nf at hlow ⊢
  linarith

/-- **Finite non-distinctness bound for uniform parking prefixes**: for any `k ≤ n`, the
probability that the first `k` coordinates of a uniform parking function of size `n` fail to be
pairwise distinct is at most `k / n + k(k - 1) / (2(n + 1))`. -/
theorem parkingLaw_real_injective_compl_le {k n : ℕ} (hk : k ≤ n) :
    1 - (parkingLaw n).real {π | Function.Injective (fun j : Fin k ↦ π (j.castLE hk))} ≤
      (k : ℝ) / (n : ℝ) + (k * (k - 1) : ℝ) / (2 * ((n : ℝ) + 1)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · simp [Function.Injective]
  cases n with
  | zero => omega
  | succ n' =>
    exact parkingLaw_real_injective_compl_le_aux hk1 hk

/-- **Asymptotic non-distinctness rate for uniform parking prefixes**: if `k_n = o(√n)` and
`k_n ≤ n`, then `1 - P((π_n(1), ..., π_n(k_n)) ∈ D_n) = O(k_n / √n)`. -/
theorem isBigO_one_sub_parkingLaw_injective {k : ℕ → ℕ} (hk : ∀ n, k n ≤ n)
    (hk_o : IsLittleO atTop (fun n ↦ (k n : ℝ)) (fun n ↦ Real.sqrt (n : ℝ))) :
    IsBigO atTop
      (fun n ↦ 1 - (parkingLaw n).real
        {π | Function.Injective (fun j : Fin (k n) ↦ π (j.castLE (hk n)))})
      (fun n ↦ (k n : ℝ) / Real.sqrt (n : ℝ)) := by
  have hk_ev := eventually_natCast_le_sqrt_of_isLittleO hk_o
  have hle_ev : ∀ᶠ n in atTop,
      ‖1 - (parkingLaw n).real
        {π | Function.Injective (fun j : Fin (k n) ↦ π (j.castLE (hk n)))}‖ ≤
        2 * ‖(k n : ℝ) / Real.sqrt (n : ℝ)‖ := by
    filter_upwards [eventually_ge_atTop 1, hk_ev] with n hn hk_sqrt
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hn1_R : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hsqrt_le_n : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
      rw [Real.sqrt_le_iff]
      exact ⟨hn_pos.le, by nlinarith⟩
    have hnn : 0 ≤ 1 - (parkingLaw n).real
        {π | Function.Injective (fun j : Fin (k n) ↦ π (j.castLE (hk n)))} := by
      rw [← probReal_compl' _ MeasurableSet.of_discrete]; exact measureReal_nonneg
    rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (by positivity)]
    have hb := parkingLaw_real_injective_compl_le (hk n)
    have hterm1 : (k n : ℝ) / (n : ℝ) ≤ (k n : ℝ) / Real.sqrt (n : ℝ) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) hsqrt_pos hsqrt_le_n
    have hnum : (k n : ℝ) * ((k n : ℝ) - 1) ≤ (k n : ℝ) * Real.sqrt (n : ℝ) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    have hterm2 : (k n : ℝ) * ((k n : ℝ) - 1) / (2 * ((n : ℝ) + 1)) ≤
        (k n : ℝ) / Real.sqrt (n : ℝ) := by
      have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
      calc (k n : ℝ) * ((k n : ℝ) - 1) / (2 * ((n : ℝ) + 1))
          ≤ ((k n : ℝ) * Real.sqrt (n : ℝ)) / (2 * ((n : ℝ) + 1)) :=
              div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ ((k n : ℝ) * Real.sqrt (n : ℝ)) / (n : ℝ) :=
              div_le_div_of_nonneg_left (by positivity) hn_pos (by linarith)
        _ = ((k n : ℝ) * Real.sqrt (n : ℝ)) / (Real.sqrt (n : ℝ) ^ 2) := by rw [hsq]
        _ = (k n : ℝ) / Real.sqrt (n : ℝ) := by field_simp [hsqrt_pos.ne']
    linarith
  exact IsBigO.of_bound 2 hle_ev

private lemma sum_parkingLaw_real_cylinder_eq_one {k n : ℕ} (hk : k ≤ n) :
    ∑ u : Fin k → Fin n,
      (parkingLaw n).real {π | ∀ j : Fin k, π (j.castLE hk) = u j} = 1 := by
  let proj : (Fin n → Fin n) → (Fin k → Fin n) := fun π j ↦ π (j.castLE hk)
  have hdisj : ((Finset.univ : Finset (Fin k → Fin n)) : Set (Fin k → Fin n)).PairwiseDisjoint
      (fun u ↦ proj ⁻¹' ({u} : Set (Fin k → Fin n))) := fun u₁ _ u₂ _ hne ↦
    Set.disjoint_left.mpr fun π h1 h2 ↦ hne (h1.symm.trans h2)
  have hunion : (⋃ u ∈ (Finset.univ : Finset (Fin k → Fin n)),
      proj ⁻¹' ({u} : Set (Fin k → Fin n))) = Set.univ := by
    ext π; simp [proj]
  have hcyl : ∀ u : Fin k → Fin n,
      {π : Fin n → Fin n | ∀ j : Fin k, π (j.castLE hk) = u j} =
        proj ⁻¹' ({u} : Set (Fin k → Fin n)) := fun u ↦ by
    ext π; simp [proj, funext_iff]
  simp_rw [hcyl]
  rw [← measureReal_biUnion_finset hdisj (fun _ _ ↦ MeasurableSet.of_discrete), hunion,
    probReal_univ]

private lemma factorial_le_factorial_mul_pow {k n : ℕ} (hk : k ≤ n) :
    n.factorial ≤ (n - k).factorial * n ^ k := by
  rw [← Nat.factorial_mul_descFactorial hk]
  exact Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow n k)

/-- **Finite excess-mass reduction for `d_{TV}(k, n)`**: `d_{TV}(k, n)` is bounded by twice
`δ(k, n)` plus twice the non-distinctness probability and twice the factorial-ratio excess
`(n - k)! n^k / n! - 1`. -/
theorem dTV_le_two_deltaTV_add {k n : ℕ} (hk : k ≤ n) :
    dTV hk ≤ 2 * deltaTV hk +
      2 * (1 - (parkingLaw n).real
        {π | Function.Injective (fun j : Fin k ↦ π (j.castLE hk))}) +
      2 * (((n - k).factorial : ℝ) * (n : ℝ) ^ k / (n.factorial : ℝ) - 1) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0
    simp [dTV_def, deltaTV_def, probReal_univ]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  let q : ℝ := ((n - k).factorial : ℝ) / (n.factorial : ℝ)
  let p_unif : ℝ := ((n : ℝ) ^ k)⁻¹
  let μ : (Fin k → Fin n) → ℝ := fun u ↦
    (parkingLaw n).real {π | ∀ j : Fin k, π (j.castLE hk) = u j}
  have hpunif_le_q : p_unif ≤ q := by
    dsimp [q, p_unif]
    rw [inv_le_iff_one_le_mul₀ (by positivity), div_mul_eq_mul_div, one_le_div hfac_pos]
    exact_mod_cast factorial_le_factorial_mul_pow hk
  let G : Finset (Fin k → Fin n) := Finset.univ.filter fun u : Fin k → Fin n ↦ u ∈ goodSet hk
  let Gc : Finset (Fin k → Fin n) := Finset.univ.filter fun u : Fin k → Fin n ↦ u ∉ goodSet hk
  have hdisj_G : Disjoint G Gc := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hunion_G : G ∪ Gc = Finset.univ := by
    ext u
    simp only [G, Gc, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact Classical.em (u ∈ goodSet hk)
  let d_plus : ℝ := ∑ u ∈ G, (μ u - q)
  let d_minus : ℝ := ∑ u ∈ Gc, (q - μ u)
  have hd_plus_nn : 0 ≤ d_plus := Finset.sum_nonneg fun u hu ↦ by
    have hg : u ∈ goodSet hk := (Finset.mem_filter.mp hu).2
    linarith [mem_goodSet_iff hk |>.mp hg]
  have hd_minus_nn : 0 ≤ d_minus := Finset.sum_nonneg fun u hu ↦ by
    have hg : u ∉ goodSet hk := (Finset.mem_filter.mp hu).2
    rw [mem_goodSet_iff] at hg
    linarith
  have hbalance : d_plus - d_minus = 1 - (n : ℝ) ^ k * q := by
    have hsplit_sum :
        (∑ u : Fin k → Fin n, (μ u - q)) =
          (∑ u ∈ G, (μ u - q)) + ∑ u ∈ Gc, (μ u - q) := by
      rw [← Finset.sum_union hdisj_G, hunion_G]
    have htot : (∑ u : Fin k → Fin n, (μ u - q)) = 1 - (n : ℝ) ^ k * q := by
      rw [Finset.sum_sub_distrib, sum_parkingLaw_real_cylinder_eq_one hk, Finset.sum_const]
      simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
    have hGc_neg : (∑ u ∈ Gc, (μ u - q)) = -d_minus := by
      dsimp [d_minus]
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    dsimp [d_plus]
    linarith
  have hdTV_bound : dTV hk ≤ d_plus + d_minus + ((n : ℝ) ^ k * q - 1) := by
    rw [dTV_def, ← hunion_G, Finset.sum_union hdisj_G]
    have hG_le : ∑ u ∈ G, |μ u - p_unif| ≤
        ∑ u ∈ G, ((μ u - q) + (q - p_unif)) := by
      refine Finset.sum_le_sum fun u hu ↦ ?_
      have hg : q ≤ μ u := (mem_goodSet_iff hk).mp (Finset.mem_filter.mp hu).2
      rw [abs_le]
      constructor <;> linarith
    have hGc_le : ∑ u ∈ Gc, |μ u - p_unif| ≤
        ∑ u ∈ Gc, ((q - μ u) + (q - p_unif)) := by
      refine Finset.sum_le_sum fun u hu ↦ ?_
      have hg : μ u < q := lt_of_not_ge ((mem_goodSet_iff hk).mp.mt (Finset.mem_filter.mp hu).2)
      have hμ_nn : 0 ≤ μ u := measureReal_nonneg
      rw [abs_le]
      constructor <;> linarith
    have hcard_tot : ((G.card + Gc.card : ℕ) : ℝ) = (n : ℝ) ^ k := by
      have hc : G.card + Gc.card = (Finset.univ : Finset (Fin k → Fin n)).card := by
        rw [← Finset.card_union_of_disjoint hdisj_G, hunion_G]
      rw [hc]
      simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    have hconst_sum :
        (∑ _u ∈ G, (q - p_unif)) + ∑ _u ∈ Gc, (q - p_unif) = (n : ℝ) ^ k * q - 1 := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      calc (G.card : ℝ) * (q - p_unif) + (Gc.card : ℝ) * (q - p_unif)
          = ((G.card + Gc.card : ℕ) : ℝ) * (q - p_unif) := by push_cast; ring
        _ = (n : ℝ) ^ k * (q - p_unif) := by rw [hcard_tot]
        _ = (n : ℝ) ^ k * q - (n : ℝ) ^ k * ((n : ℝ) ^ k)⁻¹ := by dsimp [p_unif]; ring
        _ = (n : ℝ) ^ k * q - 1 := by
            rw [mul_inv_cancel₀ (pow_ne_zero _ hn_pos.ne')]
    simp only [Finset.sum_add_distrib] at hG_le hGc_le
    dsimp [d_plus, d_minus]
    linarith
  have hd_plus_le : d_plus ≤ deltaTV hk +
      (1 - (parkingLaw n).real
        {π | Function.Injective (fun j : Fin k ↦ π (j.castLE hk))}) := by
    let DG := Finset.univ.filter fun u : Fin k → Fin n ↦ u ∈ distinctSet k n ∩ goodSet hk
    let DcG := Finset.univ.filter fun u : Fin k → Fin n ↦ u ∉ distinctSet k n ∧ u ∈ goodSet hk
    have hdisj_D : Disjoint DG DcG := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2.1 h1.1
    have hunion_D : DG ∪ DcG = G := by
      ext u
      simp only [DG, DcG, G, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_inter_iff]
      tauto
    dsimp [d_plus]
    rw [← hunion_D, Finset.sum_union hdisj_D]
    have hDG_eq : ∑ u ∈ DG, (μ u - q) = deltaTV hk := (deltaTV_def hk).symm
    have hDcG_le : ∑ u ∈ DcG, (μ u - q) ≤
        1 - (parkingLaw n).real
          {π | Function.Injective (fun j : Fin k ↦ π (j.castLE hk))} := by
      have hq_nn : 0 ≤ q := by positivity
      calc ∑ u ∈ DcG, (μ u - q) ≤ ∑ u ∈ DcG, μ u :=
            Finset.sum_le_sum fun _ _ ↦ by linarith
        _ ≤ ∑ u ∈ Finset.univ.filter (fun u : Fin k → Fin n ↦ u ∉ distinctSet k n), μ u :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun u hu ↦ Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2.1⟩)
              fun _ _ _ ↦ measureReal_nonneg
        _ = 1 - (parkingLaw n).real
              {π | Function.Injective (fun j : Fin k ↦ π (j.castLE hk))} := by
            let proj : (Fin n → Fin n) → (Fin k → Fin n) := fun π j ↦ π (j.castLE hk)
            let Dc := Finset.univ.filter (fun u : Fin k → Fin n ↦ u ∉ distinctSet k n)
            have hdisj : (Dc : Set (Fin k → Fin n)).PairwiseDisjoint
                (fun u ↦ proj ⁻¹' ({u} : Set (Fin k → Fin n))) := fun u₁ _ u₂ _ hne ↦
              Set.disjoint_left.mpr fun π h1 h2 ↦ hne (h1.symm.trans h2)
            have hunion : (⋃ u ∈ Dc, proj ⁻¹' ({u} : Set (Fin k → Fin n))) =
                {π | Function.Injective (fun j : Fin k ↦ π (j.castLE hk))}ᶜ := by
              ext π
              simp only [Dc, proj, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
                mem_distinctSet_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff,
                Set.mem_ofPred_eq]
              exact ⟨fun ⟨u, hu, hpu⟩ ↦ hpu ▸ hu, fun h ↦ ⟨fun j ↦ π (j.castLE hk), h, rfl⟩⟩
            have hcyl : ∀ u ∈ Dc,
                μ u = (parkingLaw n).real (proj ⁻¹' ({u} : Set (Fin k → Fin n))) :=
              fun u _ ↦ by
                dsimp [μ]; congr 1; ext π; simp [proj, funext_iff]
            rw [Finset.sum_congr rfl hcyl,
              ← measureReal_biUnion_finset hdisj (fun _ _ ↦ MeasurableSet.of_discrete),
              hunion, probReal_compl' _ MeasurableSet.of_discrete]
    linarith
  have hq_eq : (n : ℝ) ^ k * q =
      ((n - k).factorial : ℝ) * (n : ℝ) ^ k / (n.factorial : ℝ) := by
    dsimp [q]; ring
  rw [hq_eq] at hbalance hdTV_bound
  linarith

private lemma sub_add_one_pow_le_descFactorial {k n : ℕ} (hk : k ≤ n) :
    (n - k + 1) ^ k ≤ n.descFactorial k := by
  induction k with
  | zero => simp
  | succ k' ih =>
    have h1 : (n - (k' + 1) + 1) ^ (k' + 1) ≤ (n - k' + 1) ^ k' * (n - k') := by
      rw [pow_succ]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) k') (by omega)
    rw [Nat.descFactorial_succ, mul_comm]
    exact h1.trans (Nat.mul_le_mul_right _ (ih (by omega)))

private lemma factorial_mul_pow_div_sub_one_le {k n : ℕ} (h2k : 2 * k ≤ n) (hk_sq : k ^ 2 ≤ n)
    (hn : 0 < n) :
    ((n - k).factorial : ℝ) * (n : ℝ) ^ k / (n.factorial : ℝ) - 1 ≤
      Real.exp 2 * ((k * (k - 1) : ℝ) / n) := by
  have hk : k ≤ n := by omega
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · have hne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    simp [div_self hne]
  · have hfac_eq : (n.factorial : ℝ) = ((n - k).factorial : ℝ) * (n.descFactorial k : ℝ) := by
      exact_mod_cast (Nat.factorial_mul_descFactorial hk).symm
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hk1_R : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hdesc_pos : (0 : ℝ) < (n.descFactorial k : ℝ) :=
      Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hk)
    have hfac_nk_ne : ((n - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hratio : ((n - k).factorial : ℝ) * (n : ℝ) ^ k / (n.factorial : ℝ) =
        (n : ℝ) ^ k / (n.descFactorial k : ℝ) := by
      rw [hfac_eq, mul_div_mul_left _ _ hfac_nk_ne]
    rw [hratio, div_sub_one hdesc_pos.ne', div_le_iff₀ hdesc_pos]
    have hnk_pos : (0 : ℝ) < ((n - k + 1 : ℕ) : ℝ) := by positivity
    have hdesc_ge_pow : ((n - k + 1 : ℕ) : ℝ) ^ k ≤ (n.descFactorial k : ℝ) := by
      exact_mod_cast sub_add_one_pow_le_descFactorial hk
    have hdesc_ge_mul : (n : ℝ) * ((n - k + 1 : ℕ) : ℝ) ^ (k - 1) ≤ (n.descFactorial k : ℝ) := by
      have hnat : n * (n - k + 1) ^ (k - 1) ≤ n.descFactorial k := by
        clear hk1_R hfac_eq hdesc_pos hfac_nk_ne hratio hnk_pos hdesc_ge_pow hk
        cases n with
        | zero => omega
        | succ n' =>
          cases k with
          | zero => omega
          | succ k' =>
            rw [Nat.add_sub_cancel_right, Nat.succ_descFactorial_succ]
            refine Nat.mul_le_mul_left (n' + 1) ?_
            have hind : ∀ j ≤ n', (n' + 1 - (j + 1) + 1) ^ j ≤ n'.descFactorial j := by
              intro j
              induction j with
              | zero => intro _; simp
              | succ m ih =>
                intro hm
                rw [pow_succ, Nat.descFactorial_succ, mul_comm (n' - m)]
                have hbase : n' + 1 - (m + 1 + 1) + 1 ≤ n' + 1 - (m + 1) + 1 := by omega
                have hlast : n' + 1 - (m + 1 + 1) + 1 ≤ n' - m := by omega
                exact Nat.mul_le_mul ((Nat.pow_le_pow_left hbase m).trans (ih (by omega))) hlast
            exact hind k' (by omega)
      exact_mod_cast hnat
    have hpow_le : (n : ℝ) ^ k - ((n - k + 1 : ℕ) : ℝ) ^ k ≤
        (k : ℝ) * (n : ℝ) ^ (k - 1) * ((k : ℝ) - 1) := by
      have hgeom := geom_sum₂_mul (n : ℝ) ((n - k + 1 : ℕ) : ℝ) k
      have hdiff : (n : ℝ) - ((n - k + 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        have hcast : ((n - k + 1 : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) + 1 := by
          push_cast [Nat.cast_sub hk]; ring
        rw [hcast]; ring
      rw [hdiff] at hgeom
      rw [← hgeom]
      have hsum_le : ∑ j ∈ Finset.range k, (n : ℝ) ^ j * ((n - k + 1 : ℕ) : ℝ) ^ (k - 1 - j) ≤
          (k : ℝ) * (n : ℝ) ^ (k - 1) := by
        calc ∑ j ∈ Finset.range k, (n : ℝ) ^ j * ((n - k + 1 : ℕ) : ℝ) ^ (k - 1 - j)
            ≤ ∑ _j ∈ Finset.range k, (n : ℝ) ^ (k - 1) := by
                refine Finset.sum_le_sum fun j hj ↦ ?_
                have hjk : j ≤ k - 1 := Nat.le_pred_of_lt (Finset.mem_range.mp hj)
                have hbase : ((n - k + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
                  exact_mod_cast (by omega : n - k + 1 ≤ n)
                calc (n : ℝ) ^ j * ((n - k + 1 : ℕ) : ℝ) ^ (k - 1 - j)
                    ≤ (n : ℝ) ^ j * (n : ℝ) ^ (k - 1 - j) :=
                        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnk_pos.le hbase _)
                          (by positivity)
                  _ = (n : ℝ) ^ (j + (k - 1 - j)) := (pow_add _ _ _).symm
                  _ = (n : ℝ) ^ (k - 1) := by congr 1; omega
          _ = (k : ℝ) * (n : ℝ) ^ (k - 1) := by simp
      exact mul_le_mul_of_nonneg_right hsum_le (by linarith)
    have hratio_pow : ((n : ℝ) / ((n - k + 1 : ℕ) : ℝ)) ^ (k - 1) ≤ Real.exp 2 := by
      have hstep : (n : ℝ) / ((n - k + 1 : ℕ) : ℝ) ≤
          Real.exp (((k : ℝ) - 1) / ((n - k + 1 : ℕ) : ℝ)) := by
        have heq : (n : ℝ) / ((n - k + 1 : ℕ) : ℝ) =
            ((k : ℝ) - 1) / ((n - k + 1 : ℕ) : ℝ) + 1 := by
          have hcast : ((n - k + 1 : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) + 1 := by
            push_cast [Nat.cast_sub hk]; ring
          have hden : (n : ℝ) - (k : ℝ) + 1 ≠ 0 := hcast ▸ hnk_pos.ne'
          rw [hcast]; field_simp [hden]; ring
        rw [heq]
        exact Real.add_one_le_exp _
      have hexp_le : (k - 1 : ℕ) * (((k : ℝ) - 1) / ((n - k + 1 : ℕ) : ℝ)) ≤ 2 := by
        have hkm1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by simpa using Nat.cast_sub hk1
        rw [hkm1_cast, mul_div_assoc', div_le_iff₀ hnk_pos]
        have hksq_R : (k : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hk_sq
        have h2k_R : 2 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2k
        have hcast : ((n - k + 1 : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) + 1 := by
          push_cast [Nat.cast_sub hk]; ring
        rw [hcast]
        nlinarith
      calc ((n : ℝ) / ((n - k + 1 : ℕ) : ℝ)) ^ (k - 1)
          ≤ (Real.exp (((k : ℝ) - 1) / ((n - k + 1 : ℕ) : ℝ))) ^ (k - 1) :=
              pow_le_pow_left₀ (by positivity) hstep _
        _ = Real.exp ((k - 1 : ℕ) * (((k : ℝ) - 1) / ((n - k + 1 : ℕ) : ℝ))) :=
              (Real.exp_nat_mul _ _).symm
        _ ≤ Real.exp 2 := Real.exp_le_exp.mpr hexp_le
    have hpow_k : (n : ℝ) ^ (k - 1) ≤ Real.exp 2 * ((n - k + 1 : ℕ) : ℝ) ^ (k - 1) := by
      have hdiv : (n : ℝ) ^ (k - 1) / ((n - k + 1 : ℕ) : ℝ) ^ (k - 1) =
          ((n : ℝ) / ((n - k + 1 : ℕ) : ℝ)) ^ (k - 1) := (div_pow _ _ _).symm
      rw [← div_le_iff₀ (pow_pos hnk_pos _), hdiv]
      exact hratio_pow
    have hmul_rhs : Real.exp 2 * ((k * (k - 1) : ℝ) / (n : ℝ)) * (n.descFactorial k : ℝ) ≥
        Real.exp 2 * ((k : ℝ) * ((k : ℝ) - 1) * ((n - k + 1 : ℕ) : ℝ) ^ (k - 1)) := by
      calc Real.exp 2 * ((k : ℝ) * ((k : ℝ) - 1) * ((n - k + 1 : ℕ) : ℝ) ^ (k - 1))
          = Real.exp 2 * (((k : ℝ) * ((k : ℝ) - 1)) / (n : ℝ)) *
              ((n : ℝ) * ((n - k + 1 : ℕ) : ℝ) ^ (k - 1)) := by field_simp [hn_pos.ne']
        _ ≤ Real.exp 2 * ((k * (k - 1) : ℝ) / (n : ℝ)) * (n.descFactorial k : ℝ) :=
            mul_le_mul_of_nonneg_left hdesc_ge_mul (by positivity)
    calc (n : ℝ) ^ k - (n.descFactorial k : ℝ)
        ≤ (n : ℝ) ^ k - ((n - k + 1 : ℕ) : ℝ) ^ k := by linarith
      _ ≤ (k : ℝ) * (n : ℝ) ^ (k - 1) * ((k : ℝ) - 1) := hpow_le
      _ ≤ (k : ℝ) * (Real.exp 2 * ((n - k + 1 : ℕ) : ℝ) ^ (k - 1)) * ((k : ℝ) - 1) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_k (Nat.cast_nonneg _))
              (by linarith)
      _ = Real.exp 2 * ((k : ℝ) * ((k : ℝ) - 1) * ((n - k + 1 : ℕ) : ℝ) ^ (k - 1)) := by ring
      _ ≤ Real.exp 2 * ((k * (k - 1) : ℝ) / (n : ℝ)) * (n.descFactorial k : ℝ) := hmul_rhs

/-- **Asymptotic reduction from `d_{TV}` to `δ`**: if `k_n = o(√n)`, `k_n ≤ n`, and
`δ(k_n, n) = O(k_n / √n)`, then `d_{TV}(k_n, n) = O(k_n / √n)`. -/
theorem isBigO_dTV_of_isBigO_deltaTV {k : ℕ → ℕ} (hk : ∀ n, k n ≤ n)
    (hk_o : IsLittleO atTop (fun n ↦ (k n : ℝ)) (fun n ↦ Real.sqrt (n : ℝ)))
    (hδ : IsBigO atTop (fun n ↦ deltaTV (hk n)) (fun n ↦ (k n : ℝ) / Real.sqrt (n : ℝ))) :
    IsBigO atTop (fun n ↦ dTV (hk n)) (fun n ↦ (k n : ℝ) / Real.sqrt (n : ℝ)) := by
  obtain ⟨Cδ, hCδ⟩ := hδ.bound
  obtain ⟨Cp, hCp⟩ := (isBigO_one_sub_parkingLaw_injective hk hk_o).bound
  have hle_ev : ∀ᶠ n in atTop,
      ‖dTV (hk n)‖ ≤
        (2 * Cδ + 2 * Cp + 2 * Real.exp 2) * ‖(k n : ℝ) / Real.sqrt (n : ℝ)‖ := by
    have hk_ev := eventually_natCast_le_sqrt_of_isLittleO hk_o
    filter_upwards [eventually_ge_atTop 4, hk_ev, hCδ, hCp] with n hn hk_sqrt h1 h2
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hsqrt_ge2 : (2 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 4 ≤ n))
    have hksq_R : (k n : ℝ) ^ 2 ≤ (n : ℝ) := by
      calc (k n : ℝ) ^ 2 ≤ Real.sqrt (n : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hk_sqrt 2
        _ = (n : ℝ) := Real.sq_sqrt hn_pos.le
    have hksq : (k n) ^ 2 ≤ n := by exact_mod_cast hksq_R
    have h2k : 2 * k n ≤ n := by
      have : 2 * (k n : ℝ) ≤ (n : ℝ) := by
        rcases Nat.eq_zero_or_pos (k n) with hk0 | hk1
        · simp [hk0]
        · rcases lt_or_ge (k n) 2 with hk_lt2 | hk_ge2
          · have hk1_eq : k n = 1 := by omega
            simp only [hk1_eq, Nat.cast_one, mul_one]
            exact_mod_cast (by omega : 2 ≤ n)
          · have hk2R : (2 : ℝ) ≤ k n := by exact_mod_cast hk_ge2
            nlinarith
      exact_mod_cast this
    rw [Real.norm_of_nonneg (dTV_nonneg (hk n)), Real.norm_of_nonneg (by positivity)]
    rw [Real.norm_of_nonneg (deltaTV_nonneg (hk n)), Real.norm_of_nonneg (by positivity)] at h1
    have hp_nn : 0 ≤ 1 - (parkingLaw n).real
        {π | Function.Injective (fun j : Fin (k n) ↦ π (j.castLE (hk n)))} := by
      rw [← probReal_compl' _ MeasurableSet.of_discrete]; exact measureReal_nonneg
    rw [Real.norm_of_nonneg hp_nn, Real.norm_of_nonneg (by positivity)] at h2
    have hfac_le : ((n - k n).factorial : ℝ) * (n : ℝ) ^ (k n) / (n.factorial : ℝ) - 1 ≤
        Real.exp 2 * ((k n : ℝ) / Real.sqrt (n : ℝ)) := by
      calc ((n - k n).factorial : ℝ) * (n : ℝ) ^ (k n) / (n.factorial : ℝ) - 1
          ≤ Real.exp 2 * (((k n : ℝ) * ((k n : ℝ) - 1)) / (n : ℝ)) :=
              factorial_mul_pow_div_sub_one_le h2k hksq (by omega)
        _ ≤ Real.exp 2 * (((k n : ℝ) * Real.sqrt (n : ℝ)) / (n : ℝ)) := by
              refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
              exact div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)) hn_pos.le
        _ = Real.exp 2 * ((k n : ℝ) / Real.sqrt (n : ℝ)) := by
              have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
              have hsr0 : Real.sqrt (n : ℝ) ≠ 0 := by linarith
              congr 1
              calc ((k n : ℝ) * Real.sqrt (n : ℝ)) / (n : ℝ)
                  = ((k n : ℝ) * Real.sqrt (n : ℝ)) / (Real.sqrt (n : ℝ) ^ 2) := by rw [hsq]
                _ = (k n : ℝ) / Real.sqrt (n : ℝ) := by field_simp [hsr0]
    have hmain := dTV_le_two_deltaTV_add (hk n)
    linarith
  exact IsBigO.of_bound (2 * Cδ + 2 * Cp + 2 * Real.exp 2) hle_ev

end DistinctnessBounds

end Papers.arxiv_2108_08661
