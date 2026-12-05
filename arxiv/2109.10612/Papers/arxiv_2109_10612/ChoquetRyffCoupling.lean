module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Freddy Delbaen, "Law of Large Numbers for
   Risk Measures", arXiv:2109.10612, https://arxiv.org/abs/2109.10612. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2109_10612.ChoquetOrliczAndo
public import Papers.arxiv_2109_10612.ChoquetRepresentation

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Probability.ConditionalProbability
import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Conditional Prokhorov Coupling and Cyclic-Shift Averaging for Ryff's Theorem

This module provides the $\Delta_2$-free conditional Prokhorov coupling and cyclic quantile-shift
estimates used in Section 4 (`line 316`) of Freddy Delbaen's
*Law of Large Numbers for Risk Measures* (`arXiv:2109.10612`) to prove that whenever
$f' \in L^\Phi(0, 1)$, the $L^\Phi$-closed convex hull of densities equimeasurable with $f'$
coincides with the $L^1$-closed convex hull $\mathcal{S}_f$:

* `measurePreserving_fract_add_unitProbMeasure`: Fractional-part shifts preserve `unitProbMeasure`.
* `exists_piecewise_uniform_Ioo`: Conditional `Uniform(0, 1)` coupling across a countable
  measurable partition of an atomless probability space.
* `exists_diagSubseq_tendsto_probabilityMeasure`: Cantor diagonal extraction for countably many
  tight sequences in `ProbabilityMeasure ℝ`.
* `integrable_id_of_integrable_nFunction_mul`: First-moment integrability from Orlicz integrability.
* `tight_compactSet_of_nFunction_moment_bound`: Prokhorov compact set for nonnegative laws with
  a uniform $\Phi(k_0 \cdot)$-moment bound.
* `eq_mean_of_tendsto_and_uniform_nFunction_bound`: Mean preservation under weak* convergence and
  uniform $\Phi(k_0 \cdot)$-moment bounds.
* `cyclicShift_quantile_orlicz_bound`: Uniform $\Phi$-modular bound for cyclic shifts of the
  quantile function of a nonnegative probability measure with $\Phi(k_0 \cdot) \in L^1$.

## Main declarations

* `Papers.«arxiv-2109.10612».measurePreserving_fract_add_unitProbMeasure`
* `Papers.«arxiv-2109.10612».exists_piecewise_uniform_Ioo`
* `Papers.«arxiv-2109.10612».exists_diagSubseq_tendsto_probabilityMeasure`
* `Papers.«arxiv-2109.10612».integrable_id_of_integrable_nFunction_mul`
* `Papers.«arxiv-2109.10612».tight_compactSet_of_nFunction_moment_bound`
* `Papers.«arxiv-2109.10612».eq_mean_of_tendsto_and_uniform_nFunction_bound`
* `Papers.«arxiv-2109.10612».cyclicShift_quantile_orlicz_bound`

## Source correspondence

* `main.tex`, Section 4 (`line 316`).

## Formalization notes

None.
-/

public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace Papers.arxiv_2109_10612

section CouplingAndCyclicShifts

private lemma volume_Ioo_eq_split_Ioo (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    {A : Set ℝ} (hA : MeasurableSet A) :
    volume (Ioo (0 : ℝ) 1 ∩ A) =
      volume (Ioo (0 : ℝ) a ∩ A) + volume (Ioo a 1 ∩ A) := by
  have hdisj : Disjoint (Ioo (0 : ℝ) a ∩ A) (Ioo a 1 ∩ A) :=
    Disjoint.mono inter_subset_left inter_subset_left
      (Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1])
  have hinter : ((Ioo (0 : ℝ) a ∪ Ioo a 1) ∩ A : Set ℝ) =ᵐ[volume] Ioo (0 : ℝ) 1 ∩ A := by
    have hsing : (volume : Measure ℝ) ({a} : Set ℝ) = 0 := by simp
    rw [MeasureTheory.ae_eq_set]
    constructor
    · refine measure_mono_null (fun x hx ↦ ?_) hsing
      simp only [Set.mem_sdiff, mem_inter_iff, mem_union, mem_Ioo, mem_singleton_iff] at hx ⊢
      rcases hx with ⟨⟨h1 | h1, hA'⟩, h2⟩
      · exact absurd ⟨⟨h1.1, h1.2.trans_le ha1⟩, hA'⟩ h2
      · exact absurd ⟨⟨ha0.trans_lt h1.1, h1.2⟩, hA'⟩ h2
    · refine measure_mono_null (fun x hx ↦ ?_) hsing
      simp only [Set.mem_sdiff, mem_inter_iff, mem_union, mem_Ioo, mem_singleton_iff] at hx ⊢
      rcases hx with ⟨⟨h1, hA'⟩, h2⟩
      by_contra hxa
      rcases lt_or_gt_of_ne hxa with hlt | hgt
      · exact h2 ⟨Or.inl ⟨h1.1, hlt⟩, hA'⟩
      · exact h2 ⟨Or.inr ⟨hgt, h1.2⟩, hA'⟩
  rw [← measure_congr hinter, union_inter_distrib_right]
  exact measure_union hdisj (measurableSet_Ioo.inter hA)

/-- Fractional-part translation $t \mapsto \mathrm{Int.fract}(t + c)$ preserves
`unitProbMeasure`. -/
theorem measurePreserving_fract_add_unitProbMeasure (c : ℝ) :
    MeasurePreserving (fun t : ℝ ↦ Int.fract (t + c)) unitProbMeasure unitProbMeasure := by
  have hmeas : Measurable (fun t : ℝ ↦ Int.fract (t + c)) :=
    measurable_fract.comp (measurable_id.add measurable_const)
  refine ⟨hmeas, ?_⟩
  ext A hA
  rw [Measure.map_apply hmeas hA, unitProbMeasure_def, Measure.restrict_apply (hmeas hA),
    Measure.restrict_apply hA, inter_comm _ (Ioo 0 1), inter_comm _ (Ioo 0 1)]
  let a : ℝ := Int.fract c
  have ha0 : 0 ≤ a := Int.fract_nonneg c
  have ha1 : a < 1 := Int.fract_lt_one c
  have hfract_eq (t : ℝ) : Int.fract (t + c) = Int.fract (t + a) := by
    have hc : c = (⌊c⌋ : ℝ) + a := by dsimp only [a]; linarith [Int.fract_add_floor c]
    rw [hc, show t + ((⌊c⌋ : ℝ) + a) = (t + a) + (⌊c⌋ : ℝ) by ring, Int.fract_add_intCast]
  rw [volume_Ioo_eq_split_Ioo (1 - a) (by linarith) (by linarith) (hmeas hA),
    volume_Ioo_eq_split_Ioo a ha0 ha1.le hA, add_comm (volume (Ioo 0 a ∩ A))]
  have h1 : Ioo 0 (1 - a) ∩ (fun t ↦ Int.fract (t + c)) ⁻¹' A =
      (fun t ↦ t + a) ⁻¹' (Ioo a 1 ∩ A) := by
    ext t; simp only [mem_inter_iff, mem_Ioo, mem_preimage]
    constructor
    · rintro ⟨⟨ht0, ht1⟩, hmem⟩
      have hf : Int.fract (t + c) = t + a := by
        rw [hfract_eq, Int.fract_eq_self]; exact ⟨by linarith, by linarith⟩
      rw [hf] at hmem; exact ⟨⟨by linarith, by linarith⟩, hmem⟩
    · rintro ⟨⟨ht0, ht1⟩, hmem⟩
      have hf : Int.fract (t + c) = t + a := by
        rw [hfract_eq, Int.fract_eq_self]; exact ⟨by linarith, by linarith⟩
      exact ⟨⟨by linarith, by linarith⟩, by rwa [hf]⟩
  have h2 : Ioo (1 - a) 1 ∩ (fun t ↦ Int.fract (t + c)) ⁻¹' A =
      (fun t ↦ t + (a - 1)) ⁻¹' (Ioo 0 a ∩ A) := by
    ext t; simp only [mem_inter_iff, mem_Ioo, mem_preimage]
    constructor
    · rintro ⟨⟨ht0, ht1⟩, hmem⟩
      have hf : Int.fract (t + c) = t + (a - 1) := by
        rw [hfract_eq, show t + a = (t + (a - 1)) + ((1 : ℤ) : ℝ) by push_cast; ring,
          Int.fract_add_intCast, Int.fract_eq_self]
        exact ⟨by linarith, by linarith⟩
      rw [hf] at hmem; exact ⟨⟨by linarith, by linarith⟩, hmem⟩
    · rintro ⟨⟨ht0, ht1⟩, hmem⟩
      have hf : Int.fract (t + c) = t + (a - 1) := by
        rw [hfract_eq, show t + a = (t + (a - 1)) + ((1 : ℤ) : ℝ) by push_cast; ring,
          Int.fract_add_intCast, Int.fract_eq_self]
        exact ⟨by linarith, by linarith⟩
      exact ⟨⟨by linarith, by linarith⟩, by rwa [hf]⟩
  rw [h1, h2, MeasureTheory.measure_preimage_add_right volume a,
    MeasureTheory.measure_preimage_add_right volume (a - 1)]

/-- Given a measurable index map `kOf : Ω → ℕ` on an atomless probability space `(Ω, P)`,
there exists a measurable map `V : Ω → ℝ` taking values in `(0, 1)` whose conditional
distribution on every positive-probability cell `kOf ⁻¹' {k}` equals `unitProbMeasure`. -/
theorem exists_piecewise_uniform_Ioo {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [IsAtomless P]
    {kOf : Ω → ℕ} (hkOf : Measurable kOf) :
    ∃ V : Ω → ℝ, Measurable V ∧ (∀ ω, V ω ∈ Ioo (0 : ℝ) 1) ∧
      ∀ k : ℕ, P (kOf ⁻¹' {k}) ≠ 0 →
        (ProbabilityTheory.cond P (kOf ⁻¹' {k})).map V = unitProbMeasure := by
  classical
  let A : ℕ → Set Ω := fun k ↦ kOf ⁻¹' {k}
  have hA_m : ∀ k, MeasurableSet (A k) := fun k ↦ hkOf (measurableSet_singleton k)
  have hex : ∀ k : ℕ, ∃ V_k : Ω → ℝ, Measurable V_k ∧ (∀ ω, V_k ω ∈ Ioo (0 : ℝ) 1) ∧
      (P (A k) ≠ 0 → (ProbabilityTheory.cond P (A k)).map V_k = unitProbMeasure) := by
    intro k
    by_cases hne : P (A k) = 0
    · exact ⟨fun _ ↦ 1 / 2, measurable_const, fun _ ↦ ⟨by norm_num, by norm_num⟩,
        fun h ↦ False.elim (h hne)⟩
    · have : IsProbabilityMeasure (ProbabilityTheory.cond P (A k)) :=
        ProbabilityTheory.cond_isProbabilityMeasure hne
      have : IsAtomless (ProbabilityTheory.cond P (A k)) := by
        rw [ProbabilityTheory.cond]
        have : IsAtomless (P.restrict (A k)) := IsAtomless.restrict (hA_m k)
        exact IsAtomless.smul (ENNReal.inv_ne_top.mpr hne)
      obtain ⟨V_k, hVm, hVmem, hVmap⟩ :=
        IsAtomless.exists_uniform_Ioo (ProbabilityTheory.cond P (A k))
      rw [← unitProbMeasure_def] at hVmap
      exact ⟨V_k, hVm, hVmem, fun _ ↦ hVmap⟩
  choose V_k hV_k_m hV_k_mem hV_k_map using hex
  let V : Ω → ℝ := fun ω ↦ V_k (kOf ω) ω
  refine ⟨V, ?_, fun ω ↦ hV_k_mem (kOf ω) ω, fun k hk ↦ ?_⟩
  · intro B hB
    have hpre : V ⁻¹' B = ⋃ k : ℕ, A k ∩ V_k k ⁻¹' B := by
      ext ω
      simp only [mem_preimage, mem_iUnion, mem_inter_iff, A, mem_singleton_iff, V]
      constructor
      · intro hBω; exact ⟨kOf ω, rfl, hBω⟩
      · rintro ⟨k, rfl, hBω⟩; exact hBω
    rw [hpre]
    exact MeasurableSet.iUnion fun k ↦ (hA_m k).inter (hV_k_m k hB)
  · have hae : V =ᵐ[ProbabilityTheory.cond P (A k)] V_k k := by
      filter_upwards [ProbabilityTheory.ae_cond_mem (μ := P) (hA_m k)] with ω hω
      have hkω : kOf ω = k := hω
      simp [V, hkω]
    rw [Measure.map_congr hae]
    exact hV_k_map k hk

/-- Cantor diagonal extraction: given countably many compact subsets `K k` of `ProbabilityMeasure ℝ`
and sequences `μ n k ∈ K k`, there exist a strictly increasing subsequence `φ : ℕ → ℕ` and limits
`μ_inf k ∈ K k` such that `μ (φ n) k → μ_inf k` for every `k : ℕ`. -/
theorem exists_diagSubseq_tendsto_probabilityMeasure
    (K : ℕ → Set (ProbabilityMeasure ℝ)) (hK : ∀ k, IsCompact (K k))
    (μ : ℕ → ℕ → ProbabilityMeasure ℝ) (hμ : ∀ k n, μ n k ∈ K k) :
    ∃ (φ : ℕ → ℕ) (μ_inf : ℕ → ProbabilityMeasure ℝ),
      StrictMono φ ∧ (∀ k, μ_inf k ∈ K k) ∧
        ∀ k, Tendsto (fun j ↦ μ (φ j) k) atTop (𝓝 (μ_inf k)) := by
  have hseq : ∀ (k : ℕ) (s : ℕ → ℕ),
      ∃ (ψ : ℕ → ℕ) (L : ProbabilityMeasure ℝ),
        StrictMono ψ ∧ L ∈ K k ∧ Tendsto (fun n ↦ μ (s (ψ n)) k) atTop (𝓝 L) := by
    intro k s
    obtain ⟨L, hL_mem, ψ, hψ_mono, hψ_tend⟩ :=
      (hK k).isSeqCompact (fun n ↦ hμ k (s n))
    exact ⟨ψ, L, hψ_mono, hL_mem, hψ_tend⟩
  let nextPsi (k : ℕ) (s : ℕ → ℕ) : ℕ → ℕ := Classical.choose (hseq k s)
  let nextLim (k : ℕ) (s : ℕ → ℕ) : ProbabilityMeasure ℝ :=
    Classical.choose (Classical.choose_spec (hseq k s))
  have hnext_mono : ∀ k s, StrictMono (nextPsi k s) := fun k s ↦
    (Classical.choose_spec (Classical.choose_spec (hseq k s))).1
  have hnext_mem : ∀ k s, nextLim k s ∈ K k := fun k s ↦
    (Classical.choose_spec (Classical.choose_spec (hseq k s))).2.1
  have hnext_tend : ∀ k s,
      Tendsto (fun n ↦ μ (s (nextPsi k s n)) k) atTop (𝓝 (nextLim k s)) := fun k s ↦
    (Classical.choose_spec (Classical.choose_spec (hseq k s))).2.2
  let sub : ℕ → ℕ → ℕ := Nat.rec id fun k s ↦ s ∘ nextPsi k s
  have hsub_mono : ∀ k, StrictMono (sub k) := by
    intro k
    induction k with
    | zero => exact strictMono_id
    | succ k ih => exact ih.comp (hnext_mono k (sub k))
  let φ : ℕ → ℕ := fun n ↦ sub n n
  let μ_inf : ℕ → ProbabilityMeasure ℝ := fun k ↦ nextLim k (sub k)
  have htail : ∀ k d : ℕ, ∃ idx : ℕ → ℕ, (∀ n, n ≤ idx n) ∧ ∀ n, sub (k + d) n = sub k (idx n) := by
    intro k d
    induction d with
    | zero => exact ⟨id, fun _ ↦ le_rfl, fun _ ↦ rfl⟩
    | succ d ih =>
      obtain ⟨idx, hidx_ge, hidx_eq⟩ := ih
      refine ⟨fun n ↦ idx (nextPsi (k + d) (sub (k + d)) n), fun n ↦ ?_, fun n ↦ ?_⟩
      · exact ((hnext_mono (k + d) (sub (k + d))).id_le n).trans (hidx_ge _)
      · rw [show k + (d + 1) = (k + d) + 1 by omega]
        exact hidx_eq (nextPsi (k + d) (sub (k + d)) n)
  refine ⟨φ, μ_inf, ?_, fun k ↦ hnext_mem k (sub k), fun k ↦ ?_⟩
  · refine strictMono_nat_of_lt_succ fun n ↦ ?_
    change sub n n < sub (n + 1) (n + 1)
    have hlt : n < nextPsi n (sub n) (n + 1) :=
      lt_of_lt_of_le (Nat.lt_succ_self n) ((hnext_mono n (sub n)).id_le (n + 1))
    exact hsub_mono n hlt
  · have htend_k : Tendsto (fun m ↦ μ (sub (k + 1) m) k) atTop (𝓝 (μ_inf k)) :=
      hnext_tend k (sub k)
    let idx_k : ℕ → ℕ := fun n ↦
      if hn : k + 1 ≤ n then
        Classical.choose (htail (k + 1) (n - (k + 1))) n
      else 0
    have hidx_ge : ∀ᶠ n in atTop, n ≤ idx_k n := by
      filter_upwards [eventually_ge_atTop (k + 1)] with n hn
      dsimp only [idx_k]
      rw [dite_eq_left_of_eq_true (eq_true hn)]
      exact (Classical.choose_spec (htail (k + 1) (n - (k + 1)))).1 n
    have hidx_tend : Tendsto idx_k atTop atTop := by
      refine tendsto_atTop.mpr fun B ↦ ?_
      filter_upwards [eventually_ge_atTop B, hidx_ge] with n hnB hnge
      exact hnB.trans hnge
    have hev_eq : ∀ᶠ n in atTop, μ (φ n) k = μ (sub (k + 1) (idx_k n)) k := by
      filter_upwards [eventually_ge_atTop (k + 1)] with n hn
      have heq_idx : idx_k n = Classical.choose (htail (k + 1) (n - (k + 1))) n := by
        dsimp only [idx_k]
        rw [dite_eq_left_of_eq_true (eq_true hn)]
      change μ (sub n n) k = μ (sub (k + 1) (idx_k n)) k
      rw [heq_idx, ← (Classical.choose_spec (htail (k + 1) (n - (k + 1)))).2 n,
        Nat.add_sub_of_le hn]
    exact (htend_k.comp hidx_tend).congr' (hev_eq.mono fun _ h ↦ h.symm)

/-- On any finite measure space, `Integrable (fun x ↦ Φ (k₀ * x)) μ` with `0 < k₀` implies
`Integrable id μ`. -/
theorem integrable_id_of_integrable_nFunction_mul {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ)
    {μ : Measure ℝ} [IsFiniteMeasure μ] {k₀ : ℝ} (hk₀ : 0 < k₀)
    (hint : Integrable (fun x ↦ Φ (k₀ * x)) μ) :
    Integrable (fun x : ℝ ↦ x) μ := by
  have hdiv : Tendsto (fun u : ℝ ↦ Φ u / u) atTop atTop :=
    (MeasureTheory.isNFunction_iff.mp hΦ).2.2.2.2
  obtain ⟨U, hU⟩ := eventually_atTop.mp (hdiv.eventually (eventually_ge_atTop (1 / k₀)))
  let M : ℝ := max (U / k₀) 1
  have hM_pos : 0 < M := by positivity
  refine ((integrable_const M).add hint).mono' aestronglyMeasurable_id
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, Pi.add_apply]
  by_cases hx : |x| ≤ M
  · linarith [hΦ.nonneg (k₀ * x)]
  · push Not at hx
    have hx_ge : U ≤ k₀ * |x| := by
      have h1 : U / k₀ ≤ M := le_max_left _ _
      have h2 := (div_le_iff₀ hk₀).mp (h1.trans hx.le)
      linarith
    have hdiv_ge := hU (k₀ * |x|) hx_ge
    have hpos : 0 < k₀ * |x| := mul_pos hk₀ (hM_pos.trans hx)
    have hmul := (le_div_iff₀ hpos).mp hdiv_ge
    have hnorm : (1 / k₀) * (k₀ * |x|) = |x| := by field_simp [hk₀.ne']
    rw [hnorm, ← abs_of_pos hk₀, ← abs_mul, hΦ.abs (k₀ * x)] at hmul
    linarith

private lemma fract_add_div_bijective_tail {N : ℕ} (hN : 1 ≤ N) {v : ℝ}
    (hv : v ∈ Ioo (0 : ℝ) 1) (hnot : ∀ m : ℕ, v * (N : ℝ) ≠ (m : ℝ)) :
    let m₀ : ℕ := Nat.floor (v * (N : ℝ))
    let v₀ : ℝ := v - (m₀ : ℝ) / (N : ℝ)
    v₀ ∈ Ioo (0 : ℝ) (1 / (N : ℝ)) ∧
      ∀ j : Fin N,
        Int.fract (v + (j : ℝ) / (N : ℝ)) =
          v₀ + (((m₀ + (j : ℕ)) % N : ℕ) : ℝ) / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  let m₀ : ℕ := Nat.floor (v * (N : ℝ))
  let v₀ : ℝ := v - (m₀ : ℝ) / (N : ℝ)
  have hm₀_le : (m₀ : ℝ) ≤ v * (N : ℝ) := Nat.floor_le (mul_pos hv.1 hN_pos).le
  have hm₀_lt : v * (N : ℝ) < (m₀ : ℝ) + 1 := Nat.lt_floor_add_one (v * (N : ℝ))
  have hv₀_pos : 0 < v₀ := by
    have hne : v * (N : ℝ) ≠ (m₀ : ℝ) := hnot m₀
    have hlt : (m₀ : ℝ) < v * (N : ℝ) := lt_of_le_of_ne hm₀_le (Ne.symm hne)
    dsimp only [v₀]
    rw [sub_pos, div_lt_iff₀ hN_pos]
    exact hlt
  have hv₀_lt : v₀ < 1 / (N : ℝ) := by
    dsimp only [v₀]
    rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hN_pos]
    linarith
  refine ⟨⟨hv₀_pos, hv₀_lt⟩, fun j ↦ ?_⟩
  let q : ℕ := (m₀ + (j : ℕ)) / N
  let r : ℕ := (m₀ + (j : ℕ)) % N
  have hdiv : m₀ + (j : ℕ) = q * N + r := by
    dsimp only [q, r]
    simpa [Nat.mul_comm] using (Nat.div_add_mod (m₀ + (j : ℕ)) N).symm
  have hr_lt : r < N := Nat.mod_lt _ (Nat.succ_le_iff.mp hN)
  have heq : v + (j : ℝ) / (N : ℝ) = (v₀ + (r : ℝ) / (N : ℝ)) + (q : ℤ) := by
    have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
    have hdivR : ((m₀ : ℝ) + (j : ℝ)) = (q : ℝ) * (N : ℝ) + (r : ℝ) := by
      exact_mod_cast hdiv
    dsimp only [v₀]
    field_simp [hN_ne]
    push_cast
    linarith
  have hlo : 0 ≤ v₀ + (r : ℝ) / (N : ℝ) := by positivity
  have hhi : v₀ + (r : ℝ) / (N : ℝ) < 1 := by
    have hr_le : (r : ℝ) ≤ (N : ℝ) - 1 := by
      have : r + 1 ≤ N := hr_lt
      have : (r : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast this
      linarith
    have h1 : (r : ℝ) / (N : ℝ) ≤ ((N : ℝ) - 1) / (N : ℝ) :=
      div_le_div_of_nonneg_right hr_le hN_pos.le
    have h2 : 1 / (N : ℝ) + ((N : ℝ) - 1) / (N : ℝ) = 1 := by
      field_simp [hN_pos.ne']; ring
    linarith
  rw [heq, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨hlo, hhi⟩]

private lemma measure_map_tailFract {N : ℕ} (hN : 1 ≤ N) :
    let T_N : ℝ → ℝ := fun v ↦ (Int.fract (v * (N : ℝ)) + ((N : ℝ) - 1)) / (N : ℝ)
    let ν_tail : Measure ℝ :=
      (N : ℝ≥0∞) • unitProbMeasure.restrict (Ioo (((N : ℝ) - 1) / (N : ℝ)) 1)
    unitProbMeasure.map T_N = ν_tail := by
  intro T_N ν_tail
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hT_meas : Measurable T_N :=
    ((measurable_fract.comp (measurable_id.mul measurable_const)).add measurable_const).div_const
      (N : ℝ)
  ext B hB
  rw [Measure.map_apply hT_meas hB, smul_apply, smul_eq_mul,
    Measure.restrict_apply hB, unitProbMeasure_def,
    Measure.restrict_apply (hT_meas hB), Measure.restrict_apply (hB.inter measurableSet_Ioo)]
  have hsub_ioo : Ioo (((N : ℝ) - 1) / (N : ℝ)) 1 ⊆ Ioo (0 : ℝ) 1 := by
    intro t ht
    refine ⟨lt_of_le_of_lt (div_nonneg ?_ hN_pos.le) ht.1, ht.2⟩
    have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  rw [inter_comm (T_N ⁻¹' B) (Ioo 0 1), inter_assoc B _ (Ioo 0 1),
    inter_eq_left.mpr hsub_ioo, inter_comm B _]
  let C : Fin N → Set ℝ := fun m ↦ Ioo ((m : ℝ) / (N : ℝ)) (((m : ℕ) + 1 : ℝ) / (N : ℝ))
  have hC_meas : ∀ m, MeasurableSet (C m) := fun _ ↦ measurableSet_Ioo
  have hC_disj : Pairwise (Disjoint on C) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro t hti htj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hij_le : (i : ℕ) + 1 ≤ j := Nat.lt_iff_add_one_le.mp (Fin.lt_def.mp hlt)
      have hdiv : ((i : ℕ) + 1 : ℝ) / (N : ℝ) ≤ (j : ℝ) / (N : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hij_le) hN_pos.le
      linarith [hti.2, htj.1]
    · have hji_le : (j : ℕ) + 1 ≤ i := Nat.lt_iff_add_one_le.mp (Fin.lt_def.mp hgt)
      have hdiv : ((j : ℕ) + 1 : ℝ) / (N : ℝ) ≤ (i : ℝ) / (N : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hji_le) hN_pos.le
      linarith [htj.2, hti.1]
  let pts : Finset ℝ := Finset.image (fun m : Fin (N + 1) ↦ ((m : ℕ) : ℝ) / (N : ℝ)) Finset.univ
  have hpts_null : volume (pts : Set ℝ) = 0 := pts.finite_toSet.measure_zero volume
  have hcover : Ioo (0 : ℝ) 1 \ (pts : Set ℝ) ⊆ ⋃ m : Fin N, C m := by
    intro t ⟨ht_ioo, ht_npts⟩
    have h1 : 0 < t * (N : ℝ) := mul_pos ht_ioo.1 hN_pos
    have h2 : t * (N : ℝ) < (N : ℝ) := (mul_lt_iff_lt_one_left hN_pos).mpr ht_ioo.2
    let m0 : ℕ := Nat.floor (t * (N : ℝ))
    have hm0_le : (m0 : ℝ) ≤ t * (N : ℝ) := Nat.floor_le h1.le
    have hm0_lt_N : m0 < N := by
      have hreal : (m0 : ℝ) < (N : ℝ) := hm0_le.trans_lt h2
      exact_mod_cast hreal
    have hlt_succ : t * (N : ℝ) < (m0 + 1 : ℝ) := by
      exact_mod_cast Nat.lt_floor_add_one (t * (N : ℝ))
    have hne_m0 : t ≠ (m0 : ℝ) / (N : ℝ) := by
      intro heq
      apply ht_npts
      rw [Finset.mem_coe, Finset.mem_image]
      refine ⟨⟨m0, by omega⟩, Finset.mem_univ _, ?_⟩
      simpa using heq.symm
    have hlo : (m0 : ℝ) / (N : ℝ) < t :=
      lt_of_le_of_ne ((div_le_iff₀ hN_pos).mpr hm0_le) (Ne.symm hne_m0)
    have hhi : t < ((m0 : ℕ) + 1 : ℝ) / (N : ℝ) := (lt_div_iff₀ hN_pos).mpr hlt_succ
    exact mem_iUnion.mpr ⟨⟨m0, hm0_lt_N⟩, hlo, hhi⟩
  have hC_sub : ∀ m : Fin N, C m ⊆ Ioo (0 : ℝ) 1 := by
    intro m t ht
    have h0 : (0 : ℝ) ≤ (m : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg _) hN_pos.le
    have h1 : ((m : ℕ) + 1 : ℝ) / (N : ℝ) ≤ 1 := by
      rw [div_le_one hN_pos]
      exact_mod_cast (by omega : (m : ℕ) + 1 ≤ N)
    exact ⟨h0.trans_lt ht.1, ht.2.trans_le h1⟩
  have hae_union :
      ((⋃ m : Fin N, C m) ∩ T_N ⁻¹' B : Set ℝ) =ᵐ[volume] (Ioo 0 1 ∩ T_N ⁻¹' B : Set ℝ) := by
    rw [MeasureTheory.ae_eq_set]
    constructor
    · refine measure_mono_null (fun t ⟨⟨ht1, htB⟩, ht2⟩ ↦ ?_) hpts_null
      rw [mem_iUnion] at ht1
      obtain ⟨m, hm⟩ := ht1
      exact False.elim (ht2 ⟨hC_sub m hm, htB⟩)
    · refine measure_mono_null (fun t ⟨⟨ht_ioo, ht_B⟩, ht_not⟩ ↦ ?_) hpts_null
      by_contra ht_npts
      exact ht_not ⟨hcover ⟨ht_ioo, ht_npts⟩, ht_B⟩
  have heq_inter : (⋃ m : Fin N, C m) ∩ T_N ⁻¹' B = ⋃ m : Fin N, (C m ∩ T_N ⁻¹' B) := by
    ext t; simp
  rw [← measure_congr hae_union, heq_inter,
    measure_iUnion (fun i j hij ↦ (hC_disj hij).mono inter_subset_left inter_subset_left)
      (fun m ↦ (hC_meas m).inter (hT_meas hB)),
    tsum_fintype]
  have hterm : ∀ m : Fin N,
      volume (C m ∩ T_N ⁻¹' B) = volume (Ioo (((N : ℝ) - 1) / (N : ℝ)) 1 ∩ B) := by
    intro m
    let c_m : ℝ := ((N : ℝ) - 1 - (m : ℝ)) / (N : ℝ)
    have hpre : C m ∩ T_N ⁻¹' B =
        (fun t ↦ t + c_m) ⁻¹' (Ioo (((N : ℝ) - 1) / (N : ℝ)) 1 ∩ B) := by
      ext t
      simp only [mem_inter_iff, mem_Ioo, mem_preimage, C, c_m]
      have hfloor_eq : ∀ {t : ℝ}, (m : ℝ) / (N : ℝ) < t → t < ((m : ℕ) + 1 : ℝ) / (N : ℝ) →
          T_N t = t + ((N : ℝ) - 1 - (m : ℝ)) / (N : ℝ) := by
        intro t ht1 ht2
        have h1 : (m : ℝ) ≤ t * (N : ℝ) := ((div_lt_iff₀ hN_pos).mp ht1).le
        have h2 : t * (N : ℝ) < ((m : ℕ) + 1 : ℝ) := (lt_div_iff₀ hN_pos).mp ht2
        have hfl_int : ⌊t * (N : ℝ)⌋ = (m : ℤ) := by
          rw [Int.floor_eq_iff, Int.cast_natCast]
          exact ⟨h1, by exact_mod_cast h2⟩
        dsimp only [T_N]
        rw [Int.fract, hfl_int, Int.cast_natCast]
        field_simp [hN_pos.ne']
        ring
      constructor
      · rintro ⟨⟨ht1, ht2⟩, htB⟩
        have hT := hfloor_eq ht1 ht2
        rw [hT] at htB
        have hlo : ((N : ℝ) - 1) / (N : ℝ) < t + ((N : ℝ) - 1 - (m : ℝ)) / (N : ℝ) := by
          have : (m : ℝ) / (N : ℝ) + ((N : ℝ) - 1 - (m : ℝ)) / (N : ℝ) =
              ((N : ℝ) - 1) / (N : ℝ) := by field_simp [hN_pos.ne']; ring
          linarith
        have hhi : t + ((N : ℝ) - 1 - (m : ℝ)) / (N : ℝ) < 1 := by
          have : ((m : ℕ) + 1 : ℝ) / (N : ℝ) + ((N : ℝ) - 1 - (m : ℝ)) / (N : ℝ) = 1 := by
            field_simp [hN_pos.ne']; ring
          linarith
        exact ⟨⟨hlo, hhi⟩, htB⟩
      · rintro ⟨⟨hlo, hhi⟩, htB⟩
        have ht1 : (m : ℝ) / (N : ℝ) < t := by
          have : (m : ℝ) / (N : ℝ) + ((N : ℝ) - 1 - (m : ℝ)) / (N : ℝ) =
              ((N : ℝ) - 1) / (N : ℝ) := by field_simp [hN_pos.ne']; ring
          linarith
        have ht2 : t < ((m : ℕ) + 1 : ℝ) / (N : ℝ) := by
          have : ((m : ℕ) + 1 : ℝ) / (N : ℝ) + ((N : ℝ) - 1 - (m : ℝ)) / (N : ℝ) = 1 := by
            field_simp [hN_pos.ne']; ring
          linarith
        have hT := hfloor_eq ht1 ht2
        exact ⟨⟨ht1, ht2⟩, by rwa [hT]⟩
    rw [hpre, MeasureTheory.measure_preimage_add_right volume c_m]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Cyclic quantile-shift Orlicz bound**: For any nonnegative probability measure `μ` on `ℝ`
with `Φ(k₀ ·) ∈ L¹(μ)` and mean `c = ∫ x dμ`, cyclic averaging of `μ.quantile` over shifts
`j / N` satisfies a uniform modular bound controlled by the upper `1 / N`-tail integral of
`Φ (k₀ · μ.quantile)`. -/
theorem cyclicShift_quantile_orlicz_bound {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ)
    (μ : ProbabilityMeasure ℝ) (hμ_nn : (μ : Measure ℝ) (Iio 0) = 0)
    {k₀ : ℝ} (hk₀ : 0 < k₀) (hμ_orlicz : Integrable (fun x ↦ Φ (k₀ * x)) (μ : Measure ℝ))
    {r : ℝ} (hr : 0 < r) {N : ℕ} (hN : 1 ≤ N)
    (hN_scale : 1 ≤ (N : ℝ) * k₀ * (r / 2)) :
    let Z : ℝ → ℝ := (μ : Measure ℝ).quantile
    let c : ℝ := ∫ x, x ∂(μ : Measure ℝ)
    Integrable (fun v ↦ Φ (((N : ℝ)⁻¹ * ∑ j : Fin N, Z (Int.fract (v + (j : ℝ) / (N : ℝ))) - c) /
        r)) unitProbMeasure ∧
      ∫ v, Φ (((N : ℝ)⁻¹ * ∑ j : Fin N, Z (Int.fract (v + (j : ℝ) / (N : ℝ))) - c) / r)
          ∂unitProbMeasure ≤
        (2 / (k₀ * r)) *
          ∫ t in Ioo (((N : ℝ) - 1) / (N : ℝ)) 1, Φ (k₀ * Z t) ∂unitProbMeasure := by
  intro Z c
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hZ_meas : Measurable Z := Measure.measurable_quantile _
  have hZ_mono : MonotoneOn Z (Ioo (0 : ℝ) 1) := Measure.monotoneOn_quantile _
  have hZ_nn : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ Z t := fun t ht ↦
    (ordConnected_Ici : (Ici (0 : ℝ)).OrdConnected).quantile_mem
      (by rw [← Set.compl_Iio]; exact compl_mem_ae_iff.mpr hμ_nn) ht.1 ht.2
  have hZ_map : unitProbMeasure.map Z = (μ : Measure ℝ) := by
    rw [unitProbMeasure_def]; exact Measure.map_quantile_volume_Ioo _
  have hint_id_μ : Integrable (fun x : ℝ ↦ x) (μ : Measure ℝ) :=
    integrable_id_of_integrable_nFunction_mul hΦ hk₀ hμ_orlicz
  have hZ_int : Integrable Z unitProbMeasure := by
    rw [unitProbMeasure_def]
    exact (Measure.integrableOn_quantile_iff _).mpr hint_id_μ
  have hZ_mean : ∫ t, Z t ∂unitProbMeasure = c := by
    rw [unitProbMeasure_def]
    exact Measure.setIntegral_quantile_eq_integral _
  have hZ_Φ_int : Integrable (fun t ↦ Φ (k₀ * Z t)) unitProbMeasure := by
    have h1 : Integrable (fun x ↦ Φ (k₀ * x)) (unitProbMeasure.map Z) := by
      rwa [hZ_map]
    exact (integrable_map_measure
      ((hΦ.continuous.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
      hZ_meas.aemeasurable).mp h1
  let cell : ℕ → Set ℝ := fun r' ↦ Ioo ((r' : ℝ) / (N : ℝ)) (((r' : ℕ) + 1 : ℝ) / (N : ℝ))
  have hcell_meas : ∀ r', MeasurableSet (cell r') := fun _ ↦ measurableSet_Ioo
  have hcell_disj : Pairwise (Disjoint on cell) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro t hti htj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hij_le : i + 1 ≤ j := hlt
      have hdiv : ((i : ℕ) + 1 : ℝ) / (N : ℝ) ≤ (j : ℝ) / (N : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hij_le) hN_pos.le
      linarith [hti.2, htj.1]
    · have hji_le : j + 1 ≤ i := hgt
      have hdiv : ((j : ℕ) + 1 : ℝ) / (N : ℝ) ≤ (i : ℝ) / (N : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hji_le) hN_pos.le
      linarith [htj.2, hti.1]
  have hcell_sub : ∀ r' : ℕ, r' < N → cell r' ⊆ Ioo (0 : ℝ) 1 := by
    intro r' hr' t ht
    have h0 : (0 : ℝ) ≤ (r' : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg _) hN_pos.le
    have h1 : ((r' : ℕ) + 1 : ℝ) / (N : ℝ) ≤ 1 := by
      rw [div_le_one hN_pos]
      exact_mod_cast hr'
    exact ⟨h0.trans_lt ht.1, ht.2.trans_le h1⟩
  let pts : Finset ℝ := Finset.image (fun m : Fin (N + 1) ↦ ((m : ℕ) : ℝ) / (N : ℝ)) Finset.univ
  have hpts_null : unitProbMeasure (pts : Set ℝ) = 0 := by
    refine le_antisymm ?_ bot_le
    calc unitProbMeasure (pts : Set ℝ) ≤ volume (pts : Set ℝ) := by
          rw [unitProbMeasure_def]; exact Measure.restrict_apply_le _ _
      _ = 0 := pts.finite_toSet.measure_zero volume
  have hae_union : (⋃ r' : Fin N, cell r' : Set ℝ) =ᵐ[unitProbMeasure] univ := by
    rw [MeasureTheory.ae_eq_univ, unitProbMeasure_def,
      Measure.restrict_apply
        (MeasurableSet.compl (MeasurableSet.iUnion fun r' : Fin N ↦ hcell_meas r'))]
    have hsub_pts : (⋃ r' : Fin N, cell r')ᶜ ∩ Ioo (0 : ℝ) 1 ⊆ (pts : Set ℝ) := by
      intro t ⟨ht_not, ht_ioo⟩
      by_contra ht_npts
      have h1 : 0 < t * (N : ℝ) := mul_pos ht_ioo.1 hN_pos
      have h2 : t * (N : ℝ) < (N : ℝ) := (mul_lt_iff_lt_one_left hN_pos).mpr ht_ioo.2
      let m0 : ℕ := Nat.floor (t * (N : ℝ))
      have hm0_le : (m0 : ℝ) ≤ t * (N : ℝ) := Nat.floor_le h1.le
      have hm0_lt_N : m0 < N := by
        have hreal : (m0 : ℝ) < (N : ℝ) := hm0_le.trans_lt h2
        exact_mod_cast hreal
      have hlt_succ : t * (N : ℝ) < (m0 + 1 : ℝ) := by
        exact_mod_cast Nat.lt_floor_add_one (t * (N : ℝ))
      have hne_m0 : t ≠ (m0 : ℝ) / (N : ℝ) := by
        intro heq; apply ht_npts
        rw [Finset.mem_coe, Finset.mem_image]
        exact ⟨⟨m0, by omega⟩, Finset.mem_univ _, by simpa using heq.symm⟩
      exact ht_not (mem_iUnion.mpr ⟨⟨m0, hm0_lt_N⟩,
        lt_of_le_of_ne ((div_le_iff₀ hN_pos).mpr hm0_le) (Ne.symm hne_m0),
        (lt_div_iff₀ hN_pos).mpr hlt_succ⟩)
    exact measure_mono_null hsub_pts (pts.finite_toSet.measure_zero volume)
  have hc_split : c = ∑ r' : Fin N, ∫ t in cell r', Z t ∂unitProbMeasure := by
    rw [← hZ_mean, ← setIntegral_univ, ← setIntegral_congr_set hae_union]
    exact integral_iUnion_fintype (fun r' ↦ hcell_meas r')
      (fun i j hij ↦ hcell_disj (Fin.val_ne_of_ne hij)) (fun _ ↦ hZ_int.integrableOn)
  have hcell_mass : ∀ r' : Fin N, unitProbMeasure (cell r') = ENNReal.ofReal (1 / (N : ℝ)) := by
    intro r'
    rw [unitProbMeasure_def, Measure.restrict_apply (hcell_meas r'),
      inter_eq_left.mpr (hcell_sub r' r'.2), Real.volume_Ioo]
    congr 1
    field_simp [hN_pos.ne']
    ring
  have hcell_real : ∀ r' : Fin N, unitProbMeasure.real (cell r') = 1 / (N : ℝ) := by
    intro r'
    rw [Measure.real, hcell_mass r', ENNReal.toReal_ofReal (by positivity)]
  let T_N : ℝ → ℝ := fun v ↦ (Int.fract (v * (N : ℝ)) + ((N : ℝ) - 1)) / (N : ℝ)
  have hT_meas : Measurable T_N :=
    ((measurable_fract.comp (measurable_id.mul measurable_const)).add measurable_const).div_const
      (N : ℝ)
  let tailSet : Set ℝ := Ioo (((N : ℝ) - 1) / (N : ℝ)) 1
  let tailInt : ℝ := ∫ t in tailSet, Z t ∂unitProbMeasure
  have htail_eq : tailInt = ∫ t in cell (N - 1), Z t ∂unitProbMeasure := by
    have heq_set : tailSet = cell (N - 1) := by
      dsimp only [tailSet, cell]
      congr 1
      · have h1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
          have h : N - 1 + 1 = N := by omega
          have h' : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast h
          linarith
        rw [h1]
      · have h1 : (((N - 1 : ℕ) : ℝ) + 1) = (N : ℝ) := by
          exact_mod_cast (by omega : N - 1 + 1 = N)
        rw [h1, div_self hN_pos.ne']
    dsimp only [tailInt]
    rw [heq_set]
  have htail_nn : 0 ≤ tailInt := by
    refine setIntegral_nonneg measurableSet_Ioo fun t ht ↦ hZ_nn t ?_
    have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    exact ⟨lt_of_le_of_lt (div_nonneg (by linarith) hN_pos.le) ht.1, ht.2⟩
  have hpt_bound : ∀ v ∈ Ioo (0 : ℝ) 1, (∀ m : ℕ, v * (N : ℝ) ≠ (m : ℝ)) →
      |(N : ℝ)⁻¹ * ∑ j : Fin N, Z (Int.fract (v + (j : ℝ) / (N : ℝ))) - c| ≤
        tailInt + (N : ℝ)⁻¹ * Z (T_N v) := by
    intro v hv hnot
    let m₀ : ℕ := Nat.floor (v * (N : ℝ))
    let v₀ : ℝ := v - (m₀ : ℝ) / (N : ℝ)
    obtain ⟨hv₀, hfract_j⟩ := fract_add_div_bijective_tail hN hv hnot
    have hT_eq : T_N v = v₀ + ((N - 1 : ℕ) : ℝ) / (N : ℝ) := by
      have hm₀_nn : 0 ≤ v * (N : ℝ) := (mul_pos hv.1 hN_pos).le
      have hm₀_fl : ⌊v * (N : ℝ)⌋ = (m₀ : ℤ) := by
        rw [Int.floor_eq_iff, Int.cast_natCast]
        exact ⟨Nat.floor_le hm₀_nn, by exact_mod_cast Nat.lt_floor_add_one (v * (N : ℝ))⟩
      have hsub1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
        have : (N - 1 : ℕ) + 1 = N := by omega
        have : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast this
        linarith
      dsimp only [T_N, v₀, m₀]
      rw [Int.fract, hm₀_fl, Int.cast_natCast, hsub1]
      field_simp [hN_pos.ne']
      ring
    let hperm : Equiv.Perm (Fin N) :=
      { toFun := fun j ↦ ⟨(m₀ + (j : ℕ)) % N, Nat.mod_lt _ (Nat.succ_le_iff.mp hN)⟩
        invFun := fun r' ↦
          ⟨(N - m₀ % N + (r' : ℕ)) % N, Nat.mod_lt _ (Nat.succ_le_iff.mp hN)⟩
        left_inv := fun j ↦ by
          ext; dsimp
          have hj : (j : ℕ) < N := j.2
          have hm : m₀ % N < N := Nat.mod_lt _ (Nat.succ_le_iff.mp hN)
          have h1 : N - m₀ % N + (m₀ + (j : ℕ)) = (m₀ / N + 1) * N + (j : ℕ) := by
            calc N - m₀ % N + (m₀ + (j : ℕ))
                = N - m₀ % N + ((N * (m₀ / N) + m₀ % N) + (j : ℕ)) := by
                  conv_lhs => enter [2, 1]; rw [← Nat.div_add_mod m₀ N]
              _ = N * (m₀ / N) + (N - m₀ % N + m₀ % N) + (j : ℕ) := by ring
              _ = N * (m₀ / N) + N + (j : ℕ) := by rw [Nat.sub_add_cancel hm.le]
              _ = (m₀ / N + 1) * N + (j : ℕ) := by ring
          rw [Nat.add_mod_mod, h1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hj]
        right_inv := fun r' ↦ by
          ext; dsimp
          have hr' : (r' : ℕ) < N := r'.2
          have hm : m₀ % N < N := Nat.mod_lt _ (Nat.succ_le_iff.mp hN)
          have h1 : m₀ + (N - m₀ % N + (r' : ℕ)) = (m₀ / N + 1) * N + (r' : ℕ) := by
            calc m₀ + (N - m₀ % N + (r' : ℕ))
                = (N * (m₀ / N) + m₀ % N) + (N - m₀ % N + (r' : ℕ)) := by
                  conv_lhs => enter [1]; rw [← Nat.div_add_mod m₀ N]
              _ = N * (m₀ / N) + (N - m₀ % N + m₀ % N) + (r' : ℕ) := by ring
              _ = N * (m₀ / N) + N + (r' : ℕ) := by rw [Nat.sub_add_cancel hm.le]
              _ = (m₀ / N + 1) * N + (r' : ℕ) := by ring
          rw [Nat.add_mod_mod, h1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr'] }
    have hsum_perm : ∑ j : Fin N, Z (Int.fract (v + (j : ℝ) / (N : ℝ))) =
        ∑ r' : Fin N, Z (v₀ + (r' : ℝ) / (N : ℝ)) := by
      have h1 : ∑ j : Fin N, Z (Int.fract (v + (j : ℝ) / (N : ℝ))) =
          ∑ j : Fin N, Z (v₀ + ((hperm j : Fin N) : ℝ) / (N : ℝ)) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hfract_j j]
        dsimp only [v₀, m₀, hperm, Equiv.coe_fn_mk]
      rw [h1]
      exact Equiv.sum_comp hperm fun r' : Fin N ↦ Z (v₀ + (r' : ℝ) / (N : ℝ))
    have hv₀_in_cell : ∀ r' : Fin N, v₀ + (r' : ℝ) / (N : ℝ) ∈ cell r' := fun r' ↦ by
      refine ⟨by linarith [hv₀.1], ?_⟩
      have : ((r' : ℕ) + 1 : ℝ) / (N : ℝ) = (r' : ℝ) / (N : ℝ) + 1 / (N : ℝ) := by
        field_simp [hN_pos.ne']
      linarith [hv₀.2]
    have hZ_shift_nn : ∀ r' : Fin N, 0 ≤ Z (v₀ + (r' : ℝ) / (N : ℝ)) := fun r' ↦
      hZ_nn _ (hcell_sub r' r'.2 (hv₀_in_cell r'))
    have hZ_upper_cell : ∀ r' : ℕ, r' + 1 < N →
        Z (v₀ + (r' : ℝ) / (N : ℝ)) ≤ (N : ℝ) * ∫ t in cell (r' + 1), Z t ∂unitProbMeasure := by
      intro r' hr'
      have hx_mem : v₀ + (r' : ℝ) / (N : ℝ) ∈ Ioo (0 : ℝ) 1 :=
        hcell_sub r' (by omega) (hv₀_in_cell ⟨r', by omega⟩)
      have hle_on : (N : ℝ)⁻¹ * Z (v₀ + (r' : ℝ) / (N : ℝ)) ≤
          ∫ t in cell (r' + 1), Z t ∂unitProbMeasure := by
        have hconst_int : ∫ _ in cell (r' + 1), Z (v₀ + (r' : ℝ) / (N : ℝ)) ∂unitProbMeasure =
            (N : ℝ)⁻¹ * Z (v₀ + (r' : ℝ) / (N : ℝ)) := by
          rw [setIntegral_const, smul_eq_mul, hcell_real ⟨r' + 1, hr'⟩, one_div]
        rw [← hconst_int]
        refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
          hZ_int.integrableOn (hcell_meas (r' + 1)) fun t ht ↦ ?_
        have hlt_t : v₀ + (r' : ℝ) / (N : ℝ) < t := by
          have h1 : v₀ + (r' : ℝ) / (N : ℝ) < ((r' : ℕ) + 1 : ℝ) / (N : ℝ) :=
            (hv₀_in_cell ⟨r', by omega⟩).2
          have h2 : ((r' + 1 : ℕ) : ℝ) / (N : ℝ) < t := ht.1
          push_cast at h1 h2
          linarith
        exact hZ_mono hx_mem (hcell_sub (r' + 1) hr' ht) hlt_t.le
      have hdiv_le := mul_le_mul_of_nonneg_left hle_on hN_pos.le
      have hlhs : (N : ℝ) * ((N : ℝ)⁻¹ * Z (v₀ + (r' : ℝ) / (N : ℝ))) =
          Z (v₀ + (r' : ℝ) / (N : ℝ)) := by field_simp [hN_pos.ne']
      linarith
    have hZ_lower_cell : ∀ r' : ℕ, r' + 1 < N →
        (N : ℝ) * ∫ t in cell r', Z t ∂unitProbMeasure ≤ Z (v₀ + ((r' + 1 : ℕ) : ℝ) / (N : ℝ)) := by
      intro r' hr'
      have hx_mem : v₀ + ((r' + 1 : ℕ) : ℝ) / (N : ℝ) ∈ Ioo (0 : ℝ) 1 :=
        hcell_sub (r' + 1) hr' (hv₀_in_cell ⟨r' + 1, hr'⟩)
      have hle_on : ∫ t in cell r', Z t ∂unitProbMeasure ≤
          (N : ℝ)⁻¹ * Z (v₀ + ((r' + 1 : ℕ) : ℝ) / (N : ℝ)) := by
        have hconst_int :
            ∫ _ in cell r', Z (v₀ + ((r' + 1 : ℕ) : ℝ) / (N : ℝ)) ∂unitProbMeasure =
              (N : ℝ)⁻¹ * Z (v₀ + ((r' + 1 : ℕ) : ℝ) / (N : ℝ)) := by
          rw [setIntegral_const, smul_eq_mul, hcell_real ⟨r', by omega⟩, one_div]
        rw [← hconst_int]
        refine setIntegral_mono_on hZ_int.integrableOn
          (integrableOn_const (hs := measure_ne_top _ _)) (hcell_meas r') fun t ht ↦ ?_
        have hlt_t : t < v₀ + ((r' + 1 : ℕ) : ℝ) / (N : ℝ) := by
          have h1 : t < ((r' : ℕ) + 1 : ℝ) / (N : ℝ) := ht.2
          have h2 : ((r' + 1 : ℕ) : ℝ) / (N : ℝ) < v₀ + ((r' + 1 : ℕ) : ℝ) / (N : ℝ) :=
            (hv₀_in_cell ⟨r' + 1, hr'⟩).1
          push_cast at h1 h2 ⊢
          linarith
        exact hZ_mono (hcell_sub r' (by omega) ht) hx_mem hlt_t.le
      have hmul := mul_le_mul_of_nonneg_left hle_on hN_pos.le
      have hrhs : (N : ℝ) * ((N : ℝ)⁻¹ * Z (v₀ + ((r' + 1 : ℕ) : ℝ) / (N : ℝ))) =
          Z (v₀ + ((r' + 1 : ℕ) : ℝ) / (N : ℝ)) := by field_simp [hN_pos.ne']
      linarith
    have hsum_cells : ∑ r' ∈ Finset.range (N - 1),
        ∫ t in cell (r' + 1), Z t ∂unitProbMeasure ≤ c := by
      rw [hc_split, Fin.sum_univ_eq_sum_range (fun r' ↦ ∫ t in cell r', Z t ∂unitProbMeasure) N]
      have hN_eq : N = (N - 1) + 1 := by omega
      have hsplit_head : ∑ r' ∈ Finset.range N, ∫ t in cell r', Z t ∂unitProbMeasure =
          (∫ t in cell 0, Z t ∂unitProbMeasure) +
            ∑ r' ∈ Finset.range (N - 1), ∫ t in cell (r' + 1), Z t ∂unitProbMeasure := by
        conv_lhs => enter [1]; rw [hN_eq]
        rw [Finset.sum_range_succ']
        rw [add_comm]
      rw [hsplit_head]
      have h0_nn : 0 ≤ ∫ t in cell 0, Z t ∂unitProbMeasure :=
        setIntegral_nonneg (hcell_meas 0) fun t ht ↦ hZ_nn t (hcell_sub 0 hN ht)
      linarith
    have hsum_low_cells : ∑ r' ∈ Finset.range (N - 1), ∫ t in cell r', Z t ∂unitProbMeasure =
        c - tailInt := by
      rw [hc_split, Fin.sum_univ_eq_sum_range (fun r' ↦ ∫ t in cell r', Z t ∂unitProbMeasure) N,
        htail_eq]
      have hsplit_tail : ∑ i ∈ Finset.range N, ∫ t in cell i, Z t ∂unitProbMeasure =
          (∑ r' ∈ Finset.range (N - 1), ∫ t in cell r', Z t ∂unitProbMeasure) +
            ∫ t in cell (N - 1), Z t ∂unitProbMeasure := by
        have hN_eq : N = (N - 1) + 1 := by omega
        conv_lhs => enter [1]; rw [hN_eq]
        rw [Finset.sum_range_succ]
      rw [hsplit_tail, add_sub_cancel_right]
    have hupper_avg : (N : ℝ)⁻¹ * ∑ r' : Fin N, Z (v₀ + (r' : ℝ) / (N : ℝ)) ≤
        c + (N : ℝ)⁻¹ * Z (T_N v) := by
      have hsplit_last : ∑ r' : Fin N, Z (v₀ + (r' : ℝ) / (N : ℝ)) =
          (∑ r' ∈ Finset.range (N - 1), Z (v₀ + (r' : ℝ) / (N : ℝ))) +
            Z (v₀ + ((N - 1 : ℕ) : ℝ) / (N : ℝ)) := by
        rw [Fin.sum_univ_eq_sum_range (fun r' ↦ Z (v₀ + (r' : ℝ) / (N : ℝ))) N]
        have hN_eq : N = (N - 1) + 1 := by omega
        conv_lhs => enter [1]; rw [hN_eq]
        rw [Finset.sum_range_succ]
      have hle_terms : ∑ r' ∈ Finset.range (N - 1), Z (v₀ + (r' : ℝ) / (N : ℝ)) ≤
          (N : ℝ) * ∑ r' ∈ Finset.range (N - 1), ∫ t in cell (r' + 1), Z t ∂unitProbMeasure := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun r' hr' ↦ hZ_upper_cell r' (by
          rw [Finset.mem_range] at hr'; omega)
      have hle_c : (N : ℝ)⁻¹ * ∑ r' ∈ Finset.range (N - 1), Z (v₀ + (r' : ℝ) / (N : ℝ)) ≤ c := by
        have h1 := mul_le_mul_of_nonneg_left hle_terms (inv_nonneg.mpr hN_pos.le)
        have h2 : (N : ℝ)⁻¹ * ((N : ℝ) *
            ∑ r' ∈ Finset.range (N - 1), ∫ t in cell (r' + 1), Z t ∂unitProbMeasure) =
            ∑ r' ∈ Finset.range (N - 1), ∫ t in cell (r' + 1), Z t ∂unitProbMeasure := by
          field_simp [hN_pos.ne']
        rw [h2] at h1
        exact h1.trans hsum_cells
      rw [hsplit_last, mul_add, ← hT_eq]
      linarith
    have hlower_avg : c - tailInt ≤
        (N : ℝ)⁻¹ * ∑ r' : Fin N, Z (v₀ + (r' : ℝ) / (N : ℝ)) := by
      have hsplit_first : ∑ r' : Fin N, Z (v₀ + (r' : ℝ) / (N : ℝ)) =
          Z (v₀ + ((0 : ℕ) : ℝ) / (N : ℝ)) +
            ∑ r' ∈ Finset.range (N - 1), Z (v₀ + ((r' + 1 : ℕ) : ℝ) / (N : ℝ)) := by
        rw [Fin.sum_univ_eq_sum_range (fun r' ↦ Z (v₀ + (r' : ℝ) / (N : ℝ))) N]
        have hN_eq : N = (N - 1) + 1 := by omega
        conv_lhs => enter [1]; rw [hN_eq]
        rw [Finset.sum_range_succ']
        rw [add_comm]
      have h0_nn : 0 ≤ Z (v₀ + ((0 : ℕ) : ℝ) / (N : ℝ)) := hZ_shift_nn ⟨0, hN⟩
      have hge_terms :
          (N : ℝ) * ∑ r' ∈ Finset.range (N - 1), ∫ t in cell r', Z t ∂unitProbMeasure ≤
            ∑ r' ∈ Finset.range (N - 1), Z (v₀ + ((r' + 1 : ℕ) : ℝ) / (N : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun r' hr' ↦ hZ_lower_cell r' (by
          rw [Finset.mem_range] at hr'; omega)
      have hge_c : c - tailInt ≤ (N : ℝ)⁻¹ *
          ∑ r' ∈ Finset.range (N - 1), Z (v₀ + ((r' + 1 : ℕ) : ℝ) / (N : ℝ)) := by
        have h1 := mul_le_mul_of_nonneg_left hge_terms (inv_nonneg.mpr hN_pos.le)
        have h2 : (N : ℝ)⁻¹ * ((N : ℝ) *
            ∑ r' ∈ Finset.range (N - 1), ∫ t in cell r', Z t ∂unitProbMeasure) =
            ∑ r' ∈ Finset.range (N - 1), ∫ t in cell r', Z t ∂unitProbMeasure := by
          field_simp [hN_pos.ne']
        rw [h2, hsum_low_cells] at h1
        exact h1
      rw [hsplit_first, mul_add]
      have h0_mul : 0 ≤ (N : ℝ)⁻¹ * Z (v₀ + ((0 : ℕ) : ℝ) / (N : ℝ)) :=
        mul_nonneg (inv_nonneg.mpr hN_pos.le) h0_nn
      linarith
    have hT_nn : 0 ≤ (N : ℝ)⁻¹ * Z (T_N v) := by
      have hT_ioo : T_N v ∈ Ioo (0 : ℝ) 1 := by
        rw [hT_eq]
        exact hcell_sub (N - 1) (by omega) (hv₀_in_cell ⟨N - 1, by omega⟩)
      exact mul_nonneg (inv_nonneg.mpr hN_pos.le) (hZ_nn _ hT_ioo)
    rw [hsum_perm, abs_le]
    exact ⟨by linarith, by linarith⟩
  let ν_tail : Measure ℝ := (N : ℝ≥0∞) • unitProbMeasure.restrict tailSet
  have hν_prob : IsProbabilityMeasure ν_tail := by
    refine ⟨?_⟩
    have hsub_ioo : tailSet ⊆ Ioo (0 : ℝ) 1 := by
      intro t ht
      refine ⟨lt_of_le_of_lt (div_nonneg ?_ hN_pos.le) ht.1, ht.2⟩
      have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    rw [smul_apply, smul_eq_mul, unitProbMeasure_def,
      Measure.restrict_apply_univ, Measure.restrict_apply measurableSet_Ioo,
      inter_eq_left.mpr hsub_ioo, Real.volume_Ioo]
    have hlen : 1 - ((N : ℝ) - 1) / (N : ℝ) = 1 / (N : ℝ) := by
      field_simp [hN_pos.ne']; ring
    rw [hlen, ← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul (Nat.cast_nonneg N),
      mul_one_div_cancel hN_pos.ne', ENNReal.ofReal_one]
  have hconv_scale : ∀ {u : ℝ}, 0 ≤ u →
      Φ (((N : ℝ)⁻¹ * u) / (r / 2)) ≤ ((N : ℝ) * k₀ * (r / 2))⁻¹ * Φ (k₀ * u) := by
    intro u hu
    let θ : ℝ := ((N : ℝ) * k₀ * (r / 2))⁻¹
    have hθ_pos : 0 < θ := by positivity
    have hθ_le1 : θ ≤ 1 := inv_le_one_of_one_le₀ hN_scale
    have hc := hΦ.convexOn.2 (mem_univ (k₀ * u)) (mem_univ (0 : ℝ)) hθ_pos.le
      (sub_nonneg.mpr hθ_le1) (add_sub_cancel θ 1)
    simp only [smul_eq_mul, hΦ.map_zero, mul_zero, add_zero] at hc
    have harg : θ * (k₀ * u) = ((N : ℝ)⁻¹ * u) / (r / 2) := by
      dsimp only [θ]
      field_simp [hN_pos.ne', hk₀.ne', hr.ne']
    rwa [harg] at hc
  have htail_jensen : Φ (tailInt / (r / 2)) ≤
      (2 / (k₀ * r)) * ∫ t in tailSet, Φ (k₀ * Z t) ∂unitProbMeasure := by
    have htail_eq_ν : tailInt = (N : ℝ)⁻¹ * ∫ t, Z t ∂ν_tail := by
      dsimp only [tailInt, ν_tail]
      rw [integral_smul_measure, ENNReal.toReal_natCast, smul_eq_mul]
      field_simp [hN_pos.ne']
    have hint_Z_ν : Integrable Z ν_tail := by
      dsimp only [ν_tail]
      exact (hZ_int.integrableOn).smul_measure (ENNReal.natCast_ne_top N)
    have hint_ΦZ_ν : Integrable (fun t ↦ Φ (k₀ * Z t)) ν_tail := by
      dsimp only [ν_tail]
      exact (hZ_Φ_int.integrableOn).smul_measure (ENNReal.natCast_ne_top N)
    have hZ_int_nn : 0 ≤ ∫ t, Z t ∂ν_tail := by
      have hae : ∀ᵐ t ∂ν_tail, 0 ≤ Z t := by
        dsimp only [ν_tail]
        rw [ae_iff, smul_apply, smul_eq_mul, mul_eq_zero,
          or_iff_right (Nat.cast_ne_zero.mpr (by omega)), ← ae_iff]
        refine (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ hZ_nn t ?_
        have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        exact ⟨lt_of_le_of_lt (div_nonneg (by linarith) hN_pos.le) ht.1, ht.2⟩
      exact integral_nonneg_of_ae hae
    have hjensen : Φ (k₀ * ∫ t, Z t ∂ν_tail) ≤ ∫ t, Φ (k₀ * Z t) ∂ν_tail := by
      have harg : k₀ * ∫ t, Z t ∂ν_tail = ∫ t, (k₀ * Z t) ∂ν_tail :=
        (integral_const_mul k₀ Z).symm
      rw [harg]
      exact hΦ.convexOn.map_integral_le hΦ.continuous.continuousOn isClosed_univ
        (Eventually.of_forall fun _ ↦ mem_univ _) (hint_Z_ν.const_mul k₀) hint_ΦZ_ν
    calc Φ (tailInt / (r / 2))
        = Φ (((N : ℝ)⁻¹ * ∫ t, Z t ∂ν_tail) / (r / 2)) := by rw [htail_eq_ν]
      _ ≤ ((N : ℝ) * k₀ * (r / 2))⁻¹ * Φ (k₀ * ∫ t, Z t ∂ν_tail) := hconv_scale hZ_int_nn
      _ ≤ ((N : ℝ) * k₀ * (r / 2))⁻¹ * ∫ t, Φ (k₀ * Z t) ∂ν_tail :=
          mul_le_mul_of_nonneg_left hjensen (by positivity)
      _ = (2 / (k₀ * r)) * ∫ t in tailSet, Φ (k₀ * Z t) ∂unitProbMeasure := by
          dsimp only [ν_tail]
          rw [integral_smul_measure, ENNReal.toReal_natCast, smul_eq_mul]
          field_simp [hN_pos.ne', hk₀.ne', hr.ne']
  have hT_map : unitProbMeasure.map T_N = ν_tail := measure_map_tailFract hN
  have hT_Φ_int : Integrable (fun v ↦ Φ (k₀ * Z (T_N v))) unitProbMeasure := by
    have h1 : Integrable (fun t ↦ Φ (k₀ * Z t)) (unitProbMeasure.map T_N) := by
      rw [hT_map]
      exact (hZ_Φ_int.integrableOn).smul_measure (ENNReal.natCast_ne_top N)
    exact (integrable_map_measure
      ((hΦ.continuous.comp (continuous_const.mul continuous_id)).comp_aestronglyMeasurable
        hZ_meas.aestronglyMeasurable) hT_meas.aemeasurable).mp h1
  have hT_Φ_int_val : ∫ v, Φ (k₀ * Z (T_N v)) ∂unitProbMeasure =
      (N : ℝ) * ∫ t in tailSet, Φ (k₀ * Z t) ∂unitProbMeasure := by
    have h1 : ∫ v, Φ (k₀ * Z (T_N v)) ∂unitProbMeasure =
        ∫ t, Φ (k₀ * Z t) ∂(unitProbMeasure.map T_N) :=
      (integral_map hT_meas.aemeasurable
        ((hΦ.continuous.comp (continuous_const.mul continuous_id)).comp_aestronglyMeasurable
          hZ_meas.aestronglyMeasurable)).symm
    rw [h1, hT_map]
    dsimp only [ν_tail]
    rw [integral_smul_measure, ENNReal.toReal_natCast, smul_eq_mul]
  let avg : ℝ → ℝ := fun v ↦ (N : ℝ)⁻¹ * ∑ j : Fin N, Z (Int.fract (v + (j : ℝ) / (N : ℝ)))
  have havg_meas : Measurable avg :=
    (Finset.measurable_sum _ fun j _ ↦
      hZ_meas.comp (measurable_fract.comp (measurable_id.add measurable_const))).const_mul _
  let majorant : ℝ → ℝ := fun v ↦
    (1 / 2 : ℝ) * Φ (tailInt / (r / 2)) +
      (1 / 2 : ℝ) * (((N : ℝ) * k₀ * (r / 2))⁻¹ * Φ (k₀ * Z (T_N v)))
  have hmaj_int : Integrable majorant unitProbMeasure :=
    (integrable_const _).add ((hT_Φ_int.const_mul _).const_mul _)
  have hae_v : ∀ᵐ v ∂unitProbMeasure,
      v ∈ Ioo (0 : ℝ) 1 ∧ (∀ m : ℕ, v * (N : ℝ) ≠ (m : ℝ)) ∧ T_N v ∈ Ioo (0 : ℝ) 1 := by
    have h1 : ∀ᵐ v ∂unitProbMeasure, v ∈ Ioo (0 : ℝ) 1 := by
      rw [unitProbMeasure_def]; exact ae_restrict_mem measurableSet_Ioo
    have h2 : ∀ᵐ v ∂unitProbMeasure, ∀ m : ℕ, v * (N : ℝ) ≠ (m : ℝ) := by
      rw [ae_iff]
      have hcnt : {v : ℝ | ∃ m : ℕ, v * (N : ℝ) = (m : ℝ)}.Countable := by
        have heq : {v : ℝ | ∃ m : ℕ, v * (N : ℝ) = (m : ℝ)} =
            Set.range (fun m : ℕ ↦ (m : ℝ) / (N : ℝ)) := by
          ext v; simp only [Set.mem_ofPred_eq, mem_range]
          constructor
          · rintro ⟨m, hm⟩; exact ⟨m, by rw [← hm]; field_simp [hN_pos.ne']⟩
          · rintro ⟨m, rfl⟩; exact ⟨m, by field_simp [hN_pos.ne']⟩
        rw [heq]
        exact countable_range _
      have hset_eq : {v : ℝ | ¬ ∀ m : ℕ, v * (N : ℝ) ≠ (m : ℝ)} =
          {v : ℝ | ∃ m : ℕ, v * (N : ℝ) = (m : ℝ)} := by
        ext v; simp
      rw [hset_eq]
      refine le_antisymm ?_ bot_le
      calc unitProbMeasure {v : ℝ | ∃ m : ℕ, v * (N : ℝ) = (m : ℝ)}
          ≤ volume {v : ℝ | ∃ m : ℕ, v * (N : ℝ) = (m : ℝ)} := by
            rw [unitProbMeasure_def]; exact Measure.restrict_apply_le _ _
        _ = 0 := hcnt.measure_zero volume
    have h3 : ∀ᵐ v ∂unitProbMeasure, T_N v ∈ Ioo (0 : ℝ) 1 := by
      have htail_sub : tailSet ⊆ Ioo (0 : ℝ) 1 := by
        intro t ht
        have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        exact ⟨lt_of_le_of_lt (div_nonneg (by linarith) hN_pos.le) ht.1, ht.2⟩
      rw [ae_iff]
      have hpre : {v : ℝ | T_N v ∉ Ioo (0 : ℝ) 1} = T_N ⁻¹' (Ioo (0 : ℝ) 1)ᶜ := rfl
      rw [hpre, ← Measure.map_apply hT_meas measurableSet_Ioo.compl, hT_map]
      dsimp only [ν_tail]
      rw [smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Ioo.compl,
        show (Ioo (0 : ℝ) 1)ᶜ ∩ tailSet = ∅ from
          eq_empty_of_forall_notMem fun t ⟨h1, h2⟩ ↦ h1 (htail_sub h2),
        measure_empty, mul_zero]
    exact h1.and (h2.and h3)
  have hpt_dom : ∀ᵐ v ∂unitProbMeasure, Φ ((avg v - c) / r) ≤ majorant v := by
    filter_upwards [hae_v] with v ⟨hv, hnot, hT_ioo⟩
    have hbound := hpt_bound v hv hnot
    have hZ_T_nn : 0 ≤ Z (T_N v) := hZ_nn (T_N v) hT_ioo
    have harg_le : |avg v - c| / r ≤
        (1 / 2 : ℝ) * (tailInt / (r / 2)) +
          (1 / 2 : ℝ) * (((N : ℝ)⁻¹ * Z (T_N v)) / (r / 2)) := by
      have h1 : |avg v - c| / r ≤ (tailInt + (N : ℝ)⁻¹ * Z (T_N v)) / r :=
        div_le_div_of_nonneg_right hbound hr.le
      have h2 : (tailInt + (N : ℝ)⁻¹ * Z (T_N v)) / r =
          (1 / 2 : ℝ) * (tailInt / (r / 2)) +
            (1 / 2 : ℝ) * (((N : ℝ)⁻¹ * Z (T_N v)) / (r / 2)) := by ring
      linarith
    have hrhsnn : 0 ≤ (1 / 2 : ℝ) * (tailInt / (r / 2)) +
        (1 / 2 : ℝ) * (((N : ℝ)⁻¹ * Z (T_N v)) / (r / 2)) := by positivity
    calc Φ ((avg v - c) / r)
        = Φ (|avg v - c| / r) := by rw [← hΦ.abs ((avg v - c) / r), abs_div, abs_of_pos hr]
      _ ≤ Φ ((1 / 2 : ℝ) * (tailInt / (r / 2)) +
            (1 / 2 : ℝ) * (((N : ℝ)⁻¹ * Z (T_N v)) / (r / 2))) :=
          hΦ.strictMonoOn_Ici.monotoneOn (div_nonneg (abs_nonneg _) hr.le) hrhsnn harg_le
      _ ≤ (1 / 2 : ℝ) * Φ (tailInt / (r / 2)) +
            (1 / 2 : ℝ) * Φ (((N : ℝ)⁻¹ * Z (T_N v)) / (r / 2)) := by
          have hc := hΦ.convexOn.2 (mem_univ (tailInt / (r / 2)))
            (mem_univ (((N : ℝ)⁻¹ * Z (T_N v)) / (r / 2)))
            (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
          simpa only [smul_eq_mul] using hc
      _ ≤ majorant v := by
          dsimp only [majorant]
          exact add_le_add le_rfl
            (mul_le_mul_of_nonneg_left (hconv_scale hZ_T_nn) (by norm_num : (0 : ℝ) ≤ 1 / 2))
  have hint_lhs : Integrable (fun v ↦ Φ ((avg v - c) / r)) unitProbMeasure := by
    refine hmaj_int.mono'
      ((hΦ.continuous.comp
        ((continuous_id.sub continuous_const).div_const r)).comp_aestronglyMeasurable
          havg_meas.aestronglyMeasurable)
      (hpt_dom.mono fun v hv ↦ ?_)
    rw [Real.norm_of_nonneg (hΦ.nonneg _)]
    exact hv
  refine ⟨hint_lhs, ?_⟩
  have hint_mono : ∫ v, Φ ((avg v - c) / r) ∂unitProbMeasure ≤
      ∫ v, majorant v ∂unitProbMeasure :=
    integral_mono_ae hint_lhs hmaj_int hpt_dom
  have hmaj_eq : ∫ v, majorant v ∂unitProbMeasure =
      (1 / 2 : ℝ) * Φ (tailInt / (r / 2)) +
        (1 / 2 : ℝ) * (((N : ℝ) * k₀ * (r / 2))⁻¹ *
          ((N : ℝ) * ∫ t in tailSet, Φ (k₀ * Z t) ∂unitProbMeasure)) := by
    dsimp only [majorant]
    rw [integral_add (integrable_const _) ((hT_Φ_int.const_mul _).const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
      hT_Φ_int_val]
  have hsecond_eq : (1 / 2 : ℝ) * (((N : ℝ) * k₀ * (r / 2))⁻¹ *
      ((N : ℝ) * ∫ t in tailSet, Φ (k₀ * Z t) ∂unitProbMeasure)) =
      (1 / (k₀ * r)) * ∫ t in tailSet, Φ (k₀ * Z t) ∂unitProbMeasure := by
    field_simp [hN_pos.ne', hk₀.ne', hr.ne']
  rw [hmaj_eq, hsecond_eq] at hint_mono
  have hfirst_le : (1 / 2 : ℝ) * Φ (tailInt / (r / 2)) ≤
      (1 / (k₀ * r)) * ∫ t in tailSet, Φ (k₀ * Z t) ∂unitProbMeasure := by
    calc (1 / 2 : ℝ) * Φ (tailInt / (r / 2))
        ≤ (1 / 2 : ℝ) * ((2 / (k₀ * r)) * ∫ t in tailSet, Φ (k₀ * Z t) ∂unitProbMeasure) :=
          mul_le_mul_of_nonneg_left htail_jensen (by norm_num)
      _ = (1 / (k₀ * r)) * ∫ t in tailSet, Φ (k₀ * Z t) ∂unitProbMeasure := by ring
  calc ∫ v, Φ ((avg v - c) / r) ∂unitProbMeasure
      ≤ (1 / 2 : ℝ) * Φ (tailInt / (r / 2)) +
          (1 / (k₀ * r)) * ∫ t in tailSet, Φ (k₀ * Z t) ∂unitProbMeasure := hint_mono
    _ ≤ (1 / (k₀ * r)) * ∫ t in tailSet, Φ (k₀ * Z t) ∂unitProbMeasure +
          (1 / (k₀ * r)) * ∫ t in tailSet, Φ (k₀ * Z t) ∂unitProbMeasure :=
        add_le_add hfirst_le le_rfl
    _ = (2 / (k₀ * r)) * ∫ t in tailSet, Φ (k₀ * Z t) ∂unitProbMeasure := by ring

private def truncBCF (M : ℝ) : ℝ →ᵇ ℝ where
  toFun x := max (-M) (min M x)
  continuous_toFun := by fun_prop
  map_bounded' := by
    refine ⟨2 * |M|, fun a b ↦ ?_⟩
    rw [Real.dist_eq, abs_le]
    have ha0 : -|M| ≤ max (-M) (min M a) :=
      le_trans (neg_le_neg (le_abs_self M)) (le_max_left _ _)
    have ha1 : max (-M) (min M a) ≤ |M| :=
      max_le (neg_le_abs M) ((min_le_left M a).trans (le_abs_self M))
    have hb0 : -|M| ≤ max (-M) (min M b) :=
      le_trans (neg_le_neg (le_abs_self M)) (le_max_left _ _)
    have hb1 : max (-M) (min M b) ≤ |M| :=
      max_le (neg_le_abs M) ((min_le_left M b).trans (le_abs_self M))
    constructor <;> linarith

private lemma truncBCF_apply (M x : ℝ) : truncBCF M x = max (-M) (min M x) := rfl

/-- Prokhorov compact set for nonnegative probability measures with a uniform
$\Phi(k_0 \cdot)$-moment bound. -/
theorem tight_compactSet_of_nFunction_moment_bound {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ)
    {k₀ : ℝ} (hk₀ : 0 < k₀) {C : ℝ} (hC : 0 ≤ C) :
    ∃ K : Set (ProbabilityMeasure ℝ), IsCompact K ∧
      ∀ ν : ProbabilityMeasure ℝ, (ν : Measure ℝ) (Iio 0) = 0 →
        Integrable (fun x ↦ Φ (k₀ * x)) (ν : Measure ℝ) →
        ∫ x, Φ (k₀ * x) ∂(ν : Measure ℝ) ≤ C → ν ∈ K := by
  let u : ℕ → ℝ≥0 := fun j ↦ ⟨1 / ((j : ℝ) + 1), by positivity⟩
  have hu : Tendsto u atTop (𝓝 0) := by
    rw [← NNReal.tendsto_coe]
    have hfun : (fun j : ℕ ↦ (u j : ℝ)) = fun j : ℕ ↦ ((j : ℝ) + 1)⁻¹ := by
      ext j; exact one_div ((j : ℝ) + 1)
    rw [hfun]
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have htend_inf : Tendsto (fun R : ℝ ↦ Φ (k₀ * R)) atTop atTop := by
    have h1 : Tendsto (fun v : ℝ ↦ Φ v / v) atTop atTop :=
      (MeasureTheory.isNFunction_iff.mp hΦ).2.2.2.2
    have h2 : Tendsto Φ atTop atTop := by
      refine Filter.tendsto_atTop.mpr fun B ↦ Filter.eventually_atTop.mpr ?_
      obtain ⟨U, hU⟩ := Filter.eventually_atTop.mp ((Filter.tendsto_atTop.mp h1) (max B 1))
      refine ⟨max U 1, fun v hv ↦ ?_⟩
      have hdiv := hU v ((le_max_left U 1).trans hv)
      have hv1 : 1 ≤ v := (le_max_right U 1).trans hv
      have hmul := (le_div_iff₀ (by linarith)).mp hdiv
      have hB : B ≤ max B 1 := le_max_left B 1
      have h1v : max B 1 * 1 ≤ max B 1 * v := mul_le_mul_of_nonneg_left hv1 (by positivity)
      linarith
    exact h2.comp (tendsto_id.const_mul_atTop hk₀)
  have hR_ex : ∀ j : ℕ, ∃ R : ℝ, 1 ≤ R ∧ (C + 1) * ((j : ℝ) + 1) ≤ Φ (k₀ * R) := by
    intro j
    obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp
      (htend_inf.eventually (eventually_ge_atTop ((C + 1) * ((j : ℝ) + 1))))
    exact ⟨max R₀ 1, le_max_right _ _, hR₀ (max R₀ 1) (le_max_left _ _)⟩
  choose R hR_ge1 hR_phi using hR_ex
  let E : ℕ → Set ℝ := fun j ↦ Icc (-R j) (R j)
  have hE_comp : ∀ j, IsCompact (E j) := fun _ ↦ isCompact_Icc
  let K : Set (ProbabilityMeasure ℝ) := {ν : ProbabilityMeasure ℝ | ∀ j, ν (E j)ᶜ ≤ u j}
  have hK_comp : IsCompact K :=
    isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le
      hu hE_comp (Or.inl inferInstance)
  refine ⟨K, hK_comp, fun ν hν_nn hν_int hν_bound j ↦ ?_⟩
  have hΦ_pos : 0 < Φ (k₀ * R j) := by
    have h1 : 1 ≤ (C + 1) * ((j : ℝ) + 1) := by nlinarith [Nat.cast_nonneg (α := ℝ) j]
    linarith [hR_phi j]
  have hsub : (E j)ᶜ ⊆ Iio 0 ∪ {x : ℝ | Φ (k₀ * R j) ≤ Φ (k₀ * x)} := by
    intro x hx
    rw [mem_compl_iff, mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with hx_neg | hx_pos
    · exact Or.inl (lt_trans hx_neg (by linarith [hR_ge1 j]))
    · refine Or.inr ?_
      exact hΦ.strictMonoOn_Ici.monotoneOn (mul_nonneg hk₀.le (by linarith [hR_ge1 j]))
        (mul_nonneg hk₀.le (by linarith [hR_ge1 j]))
        (mul_le_mul_of_nonneg_left hx_pos.le hk₀.le)
  have hmeas_le :
      (ν : Measure ℝ) (E j)ᶜ ≤ (ν : Measure ℝ) {x : ℝ | Φ (k₀ * R j) ≤ Φ (k₀ * x)} :=
    calc (ν : Measure ℝ) (E j)ᶜ
        ≤ (ν : Measure ℝ) (Iio 0 ∪ {x : ℝ | Φ (k₀ * R j) ≤ Φ (k₀ * x)}) := measure_mono hsub
      _ ≤ (ν : Measure ℝ) (Iio 0) + (ν : Measure ℝ) {x : ℝ | Φ (k₀ * R j) ≤ Φ (k₀ * x)} :=
          measure_union_le _ _
      _ = (ν : Measure ℝ) {x : ℝ | Φ (k₀ * R j) ≤ Φ (k₀ * x)} := by rw [hν_nn, zero_add]
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ hΦ.nonneg _) hν_int
    (Φ (k₀ * R j))
  have hreal_le : (ν : Measure ℝ).real (E j)ᶜ ≤ (u j : ℝ) := by
    have h1 : (ν : Measure ℝ).real (E j)ᶜ ≤
        (ν : Measure ℝ).real {x : ℝ | Φ (k₀ * R j) ≤ Φ (k₀ * x)} :=
      ENNReal.toReal_mono (measure_ne_top _ _) hmeas_le
    have h2 : (ν : Measure ℝ).real {x : ℝ | Φ (k₀ * R j) ≤ Φ (k₀ * x)} ≤ C / Φ (k₀ * R j) :=
      (le_div_iff₀' hΦ_pos).mpr (hmarkov.trans hν_bound)
    have h3 : C / Φ (k₀ * R j) ≤ 1 / ((j : ℝ) + 1) := by
      rw [div_le_div_iff₀ hΦ_pos (by positivity)]
      nlinarith [hR_phi j, Nat.cast_nonneg (α := ℝ) j]
    exact h1.trans (h2.trans h3)
  rw [← ENNReal.coe_le_coe, ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
    ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_toReal (measure_ne_top (ν : Measure ℝ) (E j)ᶜ)]
  exact ENNReal.ofReal_le_ofReal hreal_le

/-- Weak* convergence of probability measures with uniform $\Phi(k_0 \cdot)$-moment bounds
preserves expectations of `id`. -/
theorem eq_mean_of_tendsto_and_uniform_nFunction_bound {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ)
    {k₀ : ℝ} (hk₀ : 0 < k₀) {C : ℝ}
    {μs : ℕ → ProbabilityMeasure ℝ} {μ₀ : ProbabilityMeasure ℝ}
    (htend : Tendsto μs atTop (𝓝 μ₀))
    (hbound_s : ∀ j, Integrable (fun x ↦ Φ (k₀ * x)) (μs j : Measure ℝ) ∧
      ∫ x, Φ (k₀ * x) ∂(μs j : Measure ℝ) ≤ C)
    (hbound_0 : Integrable (fun x ↦ Φ (k₀ * x)) (μ₀ : Measure ℝ) ∧
      ∫ x, Φ (k₀ * x) ∂(μ₀ : Measure ℝ) ≤ C)
    {c : ℝ} (hc : Tendsto (fun j ↦ ∫ x, x ∂(μs j : Measure ℝ)) atTop (𝓝 c)) :
    ∫ x, x ∂(μ₀ : Measure ℝ) = c := by
  have hint_id_0 : Integrable (fun x : ℝ ↦ x) (μ₀ : Measure ℝ) :=
    integrable_id_of_integrable_nFunction_mul hΦ hk₀ hbound_0.1
  have hint_id_s : ∀ j, Integrable (fun x : ℝ ↦ x) (μs j : Measure ℝ) := fun j ↦
    integrable_id_of_integrable_nFunction_mul hΦ hk₀ (hbound_s j).1
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  rw [Real.dist_eq]
  let C₀ : ℝ := max C 1
  have hC₀_pos : 0 < C₀ := by positivity
  let η : ℝ := ε / (4 * C₀)
  have hη_pos : 0 < η := by positivity
  have hdiv : Tendsto (fun u : ℝ ↦ Φ u / u) atTop atTop :=
    (MeasureTheory.isNFunction_iff.mp hΦ).2.2.2.2
  obtain ⟨U, hU⟩ := eventually_atTop.mp (hdiv.eventually (eventually_ge_atTop (1 / (k₀ * η))))
  let M : ℝ := max (U / k₀) 1
  have hM_pos : 0 < M := by positivity
  have htail_pt : ∀ x : ℝ, |x - truncBCF M x| ≤ η * Φ (k₀ * x) := by
    intro x
    rw [truncBCF_apply]
    by_cases hx : |x| ≤ M
    · obtain ⟨hlo, hhi⟩ := abs_le.mp hx
      rw [min_eq_right hhi, max_eq_right hlo, sub_self, abs_zero]
      exact mul_nonneg hη_pos.le (hΦ.nonneg _)
    · push Not at hx
      have hcut_le : |x - max (-M) (min M x)| ≤ |x| := by
        rcases lt_or_ge x (-M) with hlt | hge
        · rw [min_eq_right (hlt.le.trans (by linarith)), max_eq_left hlt.le,
            abs_of_neg (by linarith), abs_of_neg (by linarith)]
          linarith
        · rcases le_or_gt x M with hle | hgt
          · rw [min_eq_right hle, max_eq_right hge, sub_self, abs_zero]
            exact abs_nonneg _
          · rw [min_eq_left hgt.le, max_eq_right (by linarith),
              abs_of_pos (by linarith), abs_of_pos (by linarith)]
            linarith
      have hx_ge : U ≤ k₀ * |x| := by
        have h1 : U / k₀ ≤ M := le_max_left _ _
        have h2 := (div_le_iff₀ hk₀).mp (h1.trans hx.le)
        linarith
      have hk₀x_pos : 0 < k₀ * |x| := mul_pos hk₀ (hM_pos.trans hx)
      have hmul := (le_div_iff₀ hk₀x_pos).mp (hU (k₀ * |x|) hx_ge)
      have h1 : (1 / (k₀ * η)) * (k₀ * |x|) = |x| / η := by field_simp [hk₀.ne', hη_pos.ne']
      rw [h1, div_le_iff₀ hη_pos, ← abs_of_pos hk₀, ← abs_mul, hΦ.abs (k₀ * x)] at hmul
      linarith
  have htail_bound_0 : |∫ x, (x - truncBCF M x) ∂(μ₀ : Measure ℝ)| ≤ ε / 4 := by
    have hint_diff : Integrable (fun x ↦ x - truncBCF M x) (μ₀ : Measure ℝ) :=
      hint_id_0.sub ((truncBCF M).integrable _)
    calc |∫ x, (x - truncBCF M x) ∂(μ₀ : Measure ℝ)|
        ≤ ∫ x, |x - truncBCF M x| ∂(μ₀ : Measure ℝ) :=
          by simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun x ↦ x - truncBCF M x)
      _ ≤ ∫ x, η * Φ (k₀ * x) ∂(μ₀ : Measure ℝ) :=
          integral_mono hint_diff.abs (hbound_0.1.const_mul η) htail_pt
      _ = η * ∫ x, Φ (k₀ * x) ∂(μ₀ : Measure ℝ) := integral_const_mul _ _
      _ ≤ η * C₀ := mul_le_mul_of_nonneg_left (hbound_0.2.trans (le_max_left _ _)) hη_pos.le
      _ = ε / 4 := by dsimp only [η]; field_simp [hC₀_pos.ne']
  have htail_bound_s : ∀ j, |∫ x, (x - truncBCF M x) ∂(μs j : Measure ℝ)| ≤ ε / 4 := by
    intro j
    have hint_diff : Integrable (fun x ↦ x - truncBCF M x) (μs j : Measure ℝ) :=
      (hint_id_s j).sub ((truncBCF M).integrable _)
    calc |∫ x, (x - truncBCF M x) ∂(μs j : Measure ℝ)|
        ≤ ∫ x, |x - truncBCF M x| ∂(μs j : Measure ℝ) :=
          by simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun x ↦ x - truncBCF M x)
      _ ≤ ∫ x, η * Φ (k₀ * x) ∂(μs j : Measure ℝ) :=
          integral_mono hint_diff.abs ((hbound_s j).1.const_mul η) htail_pt
      _ = η * ∫ x, Φ (k₀ * x) ∂(μs j : Measure ℝ) := integral_const_mul _ _
      _ ≤ η * C₀ := mul_le_mul_of_nonneg_left ((hbound_s j).2.trans (le_max_left _ _)) hη_pos.le
      _ = ε / 4 := by dsimp only [η]; field_simp [hC₀_pos.ne']
  have hweak_M : Tendsto (fun j ↦ ∫ x, truncBCF M x ∂(μs j : Measure ℝ)) atTop
      (𝓝 (∫ x, truncBCF M x ∂(μ₀ : Measure ℝ))) :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp htend) (truncBCF M)
  obtain ⟨j₁, hj₁⟩ := Metric.tendsto_atTop.mp hweak_M (ε / 4) (by positivity)
  obtain ⟨j₂, hj₂⟩ := Metric.tendsto_atTop.mp hc (ε / 4) (by positivity)
  let j : ℕ := max j₁ j₂
  have h1 := hj₁ j (le_max_left _ _)
  have h2 := hj₂ j (le_max_right _ _)
  rw [Real.dist_eq] at h1 h2
  have hsplit_0 : ∫ x, x ∂(μ₀ : Measure ℝ) =
      (∫ x, (x - truncBCF M x) ∂(μ₀ : Measure ℝ)) + ∫ x, truncBCF M x ∂(μ₀ : Measure ℝ) := by
    have hadd := integral_add (hint_id_0.sub ((truncBCF M).integrable _))
      ((truncBCF M).integrable (μ₀ : Measure ℝ))
    have hid : ∫ x, ((x - truncBCF M x) + truncBCF M x) ∂(μ₀ : Measure ℝ) =
        ∫ x, x ∂(μ₀ : Measure ℝ) := by
      congr 1; ext x; ring
    exact hid.symm.trans hadd
  have hsplit_j : ∫ x, x ∂(μs j : Measure ℝ) =
      (∫ x, (x - truncBCF M x) ∂(μs j : Measure ℝ)) + ∫ x, truncBCF M x ∂(μs j : Measure ℝ) := by
    have hadd := integral_add ((hint_id_s j).sub ((truncBCF M).integrable _))
      ((truncBCF M).integrable (μs j : Measure ℝ))
    have hid : ∫ x, ((x - truncBCF M x) + truncBCF M x) ∂(μs j : Measure ℝ) =
        ∫ x, x ∂(μs j : Measure ℝ) := by
      congr 1; ext x; ring
    exact hid.symm.trans hadd
  have hdiff_tri : |∫ x, x ∂(μ₀ : Measure ℝ) - c| ≤
      |∫ x, (x - truncBCF M x) ∂(μ₀ : Measure ℝ)| +
      |∫ x, truncBCF M x ∂(μ₀ : Measure ℝ) - ∫ x, truncBCF M x ∂(μs j : Measure ℝ)| +
      |∫ x, (x - truncBCF M x) ∂(μs j : Measure ℝ)| +
      |∫ x, x ∂(μs j : Measure ℝ) - c| := by
    rw [hsplit_0]
    have heq : (∫ x, (x - truncBCF M x) ∂(μ₀ : Measure ℝ)) +
          ∫ x, truncBCF M x ∂(μ₀ : Measure ℝ) - c =
        (∫ x, (x - truncBCF M x) ∂(μ₀ : Measure ℝ)) +
          ((∫ x, truncBCF M x ∂(μ₀ : Measure ℝ) - ∫ x, truncBCF M x ∂(μs j : Measure ℝ)) +
          (-(∫ x, (x - truncBCF M x) ∂(μs j : Measure ℝ)) +
          (∫ x, x ∂(μs j : Measure ℝ) - c))) := by
      rw [hsplit_j]; ring
    rw [heq]
    have hle1 := abs_add_le (∫ x, (x - truncBCF M x) ∂(μ₀ : Measure ℝ))
      ((∫ x, truncBCF M x ∂(μ₀ : Measure ℝ) - ∫ x, truncBCF M x ∂(μs j : Measure ℝ)) +
      (-(∫ x, (x - truncBCF M x) ∂(μs j : Measure ℝ)) + (∫ x, x ∂(μs j : Measure ℝ) - c)))
    have hle2 := abs_add_le
      (∫ x, truncBCF M x ∂(μ₀ : Measure ℝ) - ∫ x, truncBCF M x ∂(μs j : Measure ℝ))
      (-(∫ x, (x - truncBCF M x) ∂(μs j : Measure ℝ)) + (∫ x, x ∂(μs j : Measure ℝ) - c))
    have hle3 := abs_add_le (-(∫ x, (x - truncBCF M x) ∂(μs j : Measure ℝ)))
      (∫ x, x ∂(μs j : Measure ℝ) - c)
    rw [abs_neg] at hle3
    linarith
  rw [abs_sub_comm (∫ x, truncBCF M x ∂(μ₀ : Measure ℝ))] at hdiff_tri
  linarith [htail_bound_0, htail_bound_s j]

end CouplingAndCyclicShifts

end Papers.arxiv_2109_10612
