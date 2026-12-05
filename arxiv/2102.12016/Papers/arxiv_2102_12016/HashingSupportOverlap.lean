module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Coralia Cartis, Lindon Roberts, "Scalable
   Subspace Methods for Derivative-Free Nonlinear Least-Squares Optimization", arXiv:2102.12016,
   https://arxiv.org/abs/2102.12016, DOI: https://doi.org/10.1007/s10107-022-01836-1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_12016.HashingMatrices

import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Column-by-Column Support Overlap MGF for `$s$-Hashing` Matrices

Formalization of the column-by-column support-overlap exponential MGF bound and Markov tail bound
for the Kane–Nelson `$s$-hashing` JLT proof of Section 2.4.2 (``) of
Cartis and Roberts (`arXiv:2102.12016`).

## Main declarations

* `hashingSupportOverlap`, `hashingSupportOverlap_def`, `hashingSupportOverlap_nonneg`,
  `integral_exp_hashingSupportOverlap_le`, `measureReal_hashingSupportOverlap_gt_le`

## Source correspondence

* `dfbgn.tex` (`arXiv:2102.12016`), Section 2.4.2
  (``, lines 959–967).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2102_12016

section SupportOverlapMGF

/-- Off-diagonal support-overlap quadratic functional
`F(I) = (1 / s^2) * ∑ j ≠ j', #(I j ∩ I j') * u j ^ 2 * u j' ^ 2`. -/
def hashingSupportOverlap {p n : ℕ} (s : ℕ) (u : EuclideanSpace ℝ (Fin n))
    (I : Fin n → Finset (Fin p)) : ℝ :=
  (1 / (s : ℝ) ^ 2) * ∑ j : Fin n, ∑ j' : Fin n,
    if j = j' then 0 else ((I j ∩ I j').card : ℝ) * u j ^ 2 * u j' ^ 2

/-- Definitional unfolding of `hashingSupportOverlap`. -/
theorem hashingSupportOverlap_def {p n : ℕ} (s : ℕ) (u : EuclideanSpace ℝ (Fin n))
    (I : Fin n → Finset (Fin p)) :
    hashingSupportOverlap s u I =
      (1 / (s : ℝ) ^ 2) * ∑ j : Fin n, ∑ j' : Fin n,
        if j = j' then 0 else ((I j ∩ I j').card : ℝ) * u j ^ 2 * u j' ^ 2 := rfl

/-- Nonnegativity of `hashingSupportOverlap`. -/
theorem hashingSupportOverlap_nonneg {p n : ℕ} (s : ℕ) (u : EuclideanSpace ℝ (Fin n))
    (I : Fin n → Finset (Fin p)) : 0 ≤ hashingSupportOverlap s u I := by
  rw [hashingSupportOverlap_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
    split_ifs <;> positivity)

private lemma isProbabilityMeasure_uniformOn_hashingSubsets {p s : ℕ} (hsp : s ≤ p) :
    IsProbabilityMeasure (uniformOn (hashingSubsets p s : Set (Finset (Fin p)))) :=
  isProbabilityMeasure_uniformOn (hashingSubsets p s).finite_toSet (by
    rw [Finset.coe_nonempty, ← Finset.card_pos, card_hashingSubsets]
    exact Nat.choose_pos hsp)

private lemma ae_mem_hashingSubsets {p s : ℕ} :
    ∀ᵐ I ∂uniformOn (hashingSubsets p s : Set (Finset (Fin p))), I ∈ hashingSubsets p s := by
  have hempty : (hashingSubsets p s : Set (Finset (Fin p))) ∩
      {a | a ∉ hashingSubsets p s} = ∅ := by ext; simp
  rw [ae_iff, uniformOn, cond_apply (hashingSubsets p s).finite_toSet.measurableSet,
    hempty, measure_empty, mul_zero]

private def supportOverlapExp {p : ℕ} (m : ℕ) (v : Fin m → ℝ)
    (I : Fin m → Finset (Fin p)) : ℝ :=
  (1 / 8 : ℝ) * ∑ j : Fin m, ∑ j' : Fin m,
    if j' < j then ((I j ∩ I j').card : ℝ) * v j * v j' else 0

private lemma supportOverlapExp_cons {p k : ℕ} (v : Fin (k + 1) → ℝ)
    (I₀ : Finset (Fin p)) (I' : Fin k → Finset (Fin p)) :
    supportOverlapExp (k + 1) v (Fin.cons (α := fun _ ↦ Finset (Fin p)) I₀ I') =
      supportOverlapExp k (v ∘ Fin.succ) I' +
        (1 / 8 : ℝ) * v 0 * ∑ i ∈ I₀, ∑ j : Fin k, if i ∈ I' j then v j.succ else 0 := by
  dsimp only [supportOverlapExp]
  rw [Fin.sum_univ_succ, Finset.sum_eq_zero (fun j' _ ↦ by simp), zero_add]
  simp_rw [Fin.sum_univ_succ, Fin.cons_succ, Fin.cons_zero, Fin.succ_pos, ite_true,
    Fin.succ_lt_succ_iff, Finset.sum_add_distrib, mul_add, add_comm]
  congr 1
  have hcard (x : Fin k) :
      ((I' x ∩ I₀).card : ℝ) = ∑ i ∈ I₀, if i ∈ I' x then (1 : ℝ) else 0 := by
    rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.inter_comm]
  simp_rw [hcard, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  congr 1; ext i; congr 1; ext j; split_ifs <;> ring

private lemma integral_exp_supportOverlapExp_le {p s : ℕ} (hsp : s ≤ p) :
    ∀ (m : ℕ) (v : Fin m → ℝ), (∀ j, 0 ≤ v j) → ∑ j : Fin m, v j ≤ 1 →
      ∫ I : Fin m → Finset (Fin p), Real.exp (supportOverlapExp m v I)
          ∂(Measure.pi fun _ : Fin m ↦ uniformOn (hashingSubsets p s : Set (Finset (Fin p)))) ≤
        Real.exp ((1 / 4 : ℝ) * (∑ j : Fin m, v j) * (s : ℝ) ^ 2 / p) := by
  intro m
  let μ := uniformOn (hashingSubsets p s : Set (Finset (Fin p)))
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_uniformOn_hashingSubsets hsp
  induction m with
  | zero => intro v _ _; simp [supportOverlapExp, probReal_univ]
  | succ k ih =>
    intro v hv0 hv1
    let mp := (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ μ) 0).symm
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ Finset (Fin p)) 0).symm
    have he_eq (p₀ : Finset (Fin p) × (Fin k → Finset (Fin p))) :
        e p₀ = Fin.cons (α := fun _ ↦ Finset (Fin p)) p₀.1 p₀.2 :=
      MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons p₀.1 p₀.2
    rw [mp.map_eq.symm, integral_map e.measurable.aemeasurable
      (measurable_of_finite _).aestronglyMeasurable]
    simp_rw [he_eq, supportOverlapExp_cons, Real.exp_add]
    rw [integral_prod_symm _ Integrable.of_finite]
    have hae : ∀ᵐ I' ∂(Measure.pi fun _ : Fin k ↦ μ), ∀ j : Fin k, I' j ∈ hashingSubsets p s :=
      ae_all_iff.mpr fun j ↦
        (measurePreserving_eval (fun _ : Fin k ↦ μ) j).quasiMeasurePreserving.ae
          ae_mem_hashingSubsets
    have hv_tail_sum : ∑ j : Fin k, (v ∘ Fin.succ) j ≤ 1 := by
      have := Fin.sum_univ_succ v; simp only [Function.comp_apply]; linarith [hv0 0]
    have hv0_le1 : v 0 ≤ 1 := by
      have := Fin.sum_univ_succ v
      have hnn : 0 ≤ ∑ j : Fin k, v j.succ := Finset.sum_nonneg fun (j : Fin k) _ ↦ hv0 j.succ
      linarith
    have hpt :
        (fun I' : Fin k → Finset (Fin p) ↦
            ∫ I₀ : Finset (Fin p), Real.exp (supportOverlapExp k (v ∘ Fin.succ) I') *
              Real.exp ((1 / 8 : ℝ) * v 0 *
                ∑ i ∈ I₀, ∑ j : Fin k, if i ∈ I' j then v j.succ else 0) ∂μ) ≤ᵐ[
            Measure.pi fun _ : Fin k ↦ μ]
          fun I' ↦ Real.exp ((1 / 4 : ℝ) * v 0 * (s : ℝ) ^ 2 / p) *
            Real.exp (supportOverlapExp k (v ∘ Fin.succ) I') := by
      refine hae.mono fun I' hI' ↦ ?_
      dsimp only
      rw [integral_const_mul, mul_comm (Real.exp (supportOverlapExp k (v ∘ Fin.succ) I'))]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      let w : Fin p → ℝ := fun i ↦ ∑ j : Fin k, if i ∈ I' j then v j.succ else 0
      have hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1 := fun i ↦
        ⟨Finset.sum_nonneg fun (j : Fin k) _ ↦ by split_ifs; exacts [hv0 j.succ, le_rfl],
         (Finset.sum_le_sum fun (j : Fin k) _ ↦ by
           split_ifs; exacts [le_rfl, hv0 j.succ]).trans hv_tail_sum⟩
      have hw_sum : ∑ i : Fin p, w i ≤ s := by
        dsimp only [w]; rw [Finset.sum_comm]
        have hcol (j : Fin k) : (∑ i : Fin p, if i ∈ I' j then v j.succ else 0) =
            (s : ℝ) * v j.succ := by
          rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
            mem_hashingSubsets.mp (hI' j), nsmul_eq_mul]
        simp_rw [hcol, ← Finset.mul_sum]
        exact (mul_le_mul_of_nonneg_left hv_tail_sum (Nat.cast_nonneg s)).trans_eq (mul_one _)
      exact (integral_uniformOn_hashingSubsets_exp_le hsp (η := (1 / 8 : ℝ) * v 0)
        (mul_nonneg (by norm_num) (hv0 0)) (by linarith) hw hw_sum).trans_eq
        (congrArg Real.exp (by ring))
    calc ∫ I', ∫ I₀, Real.exp (supportOverlapExp k (v ∘ Fin.succ) I') *
            Real.exp ((1 / 8 : ℝ) * v 0 *
              ∑ i ∈ I₀, ∑ j : Fin k, if i ∈ I' j then v j.succ else 0)
            ∂μ ∂(Measure.pi fun _ : Fin k ↦ μ)
        ≤ ∫ I', Real.exp ((1 / 4 : ℝ) * v 0 * (s : ℝ) ^ 2 / p) *
            Real.exp (supportOverlapExp k (v ∘ Fin.succ) I') ∂(Measure.pi fun _ : Fin k ↦ μ) :=
          integral_mono_ae Integrable.of_finite Integrable.of_finite hpt
      _ = Real.exp ((1 / 4 : ℝ) * v 0 * (s : ℝ) ^ 2 / p) *
            ∫ I', Real.exp (supportOverlapExp k (v ∘ Fin.succ) I')
              ∂(Measure.pi fun _ : Fin k ↦ μ) := integral_const_mul _ _
      _ ≤ Real.exp ((1 / 4 : ℝ) * v 0 * (s : ℝ) ^ 2 / p) *
            Real.exp ((1 / 4 : ℝ) * (∑ j : Fin k, (v ∘ Fin.succ) j) * (s : ℝ) ^ 2 / p) :=
          mul_le_mul_of_nonneg_left (ih (v ∘ Fin.succ) (fun j ↦ hv0 j.succ) hv_tail_sum)
            (Real.exp_pos _).le
      _ = Real.exp ((1 / 4 : ℝ) * (∑ j : Fin (k + 1), v j) * (s : ℝ) ^ 2 / p) := by
          rw [← Real.exp_add, Fin.sum_univ_succ]; simp only [Function.comp_apply]; congr 1; ring

private lemma hashingSupportOverlap_mul_eq {p n s : ℕ} (hs1 : 1 ≤ s)
    (u : EuclideanSpace ℝ (Fin n)) (I : Fin n → Finset (Fin p)) :
    (1 / 16 : ℝ) * (s : ℝ) ^ 2 * hashingSupportOverlap s u I =
      supportOverlapExp n (fun j ↦ u j ^ 2) I := by
  have hs_ne : (s : ℝ) ≠ 0 := (Nat.cast_pos.mpr hs1).ne'
  rw [hashingSupportOverlap_def, supportOverlapExp,
    show (1 / 16 : ℝ) * (s : ℝ) ^ 2 * ((1 / (s : ℝ) ^ 2) * ∑ j : Fin n, ∑ j' : Fin n,
        if j = j' then 0 else ((I j ∩ I j').card : ℝ) * u j ^ 2 * u j' ^ 2) =
      (1 / 16 : ℝ) * ∑ j : Fin n, ∑ j' : Fin n,
        if j = j' then 0 else ((I j ∩ I j').card : ℝ) * u j ^ 2 * u j' ^ 2 by field_simp [hs_ne]]
  let term (j j' : Fin n) : ℝ := ((I j ∩ I j').card : ℝ) * u j ^ 2 * u j' ^ 2
  have hpt (j j' : Fin n) : (if j = j' then (0 : ℝ) else term j j') =
      (if j' < j then term j j' else 0) + (if j < j' then term j j' else 0) := by
    rcases lt_trichotomy j' j with h | rfl | h
    · simp [h.ne', h, not_lt.mpr h.le]
    · simp
    · simp [h.ne, h, not_lt.mpr h.le]
  have hswap : (∑ j : Fin n, ∑ j' : Fin n, if j < j' then term j j' else 0) =
      ∑ j : Fin n, ∑ j' : Fin n, if j' < j then term j j' else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
    split_ifs <;> simp [term, Finset.inter_comm, mul_right_comm]
  have hsplit : (∑ j : Fin n, ∑ j' : Fin n, if j = j' then 0 else term j j') =
      2 * ∑ j : Fin n, ∑ j' : Fin n, if j' < j then term j j' else 0 := by
    simp_rw [hpt, Finset.sum_add_distrib]; rw [hswap]; ring
  rw [hsplit]; ring

/-- **Column-by-column support MGF bound**: for a unit vector `u : EuclideanSpace ℝ (Fin n)` and
`1 ≤ s ≤ p`, `E_I[exp ((1 / 16) * s^2 * F(I))] ≤ exp ((1 / 4) * s^2 / p)`. -/
theorem integral_exp_hashingSupportOverlap_le {p n s : ℕ} (hs1 : 1 ≤ s) (hsp : s ≤ p)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) :
    ∫ I : Fin n → Finset (Fin p),
        Real.exp ((1 / 16 : ℝ) * (s : ℝ) ^ 2 * hashingSupportOverlap s u I)
        ∂(Measure.pi fun _ : Fin n ↦ uniformOn (hashingSubsets p s : Set (Finset (Fin p)))) ≤
      Real.exp ((1 / 4 : ℝ) * (s : ℝ) ^ 2 / p) := by
  simp_rw [hashingSupportOverlap_mul_eq hs1]
  have hsum : ∑ j : Fin n, u j ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hu
    rw [EuclideanSpace.norm_sq_eq, one_pow] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  refine (integral_exp_supportOverlapExp_le hsp n (fun j ↦ u j ^ 2) (fun _ ↦ sq_nonneg _)
    hsum.le).trans_eq ?_
  rw [hsum, mul_one]

/-- **Markov support-overlap tail bound**: under `16 * ε⁻¹ * log (4 / δ) ≤ s` and
`64 * ε⁻¹ ^ 2 * log (4 / δ) ≤ p`, the support overlap `F(I)` exceeds `ε^2 / (8 * log (4 / δ))`
with probability at most `δ / 2`. -/
theorem measureReal_hashingSupportOverlap_gt_le {p n s : ℕ} (hsp : s ≤ p) {ε δ : ℝ}
    (hε0 : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hs1 : 1 ≤ s)
    (hs : 16 * ε⁻¹ * Real.log (4 / δ) ≤ s) (hp : 64 * ε⁻¹ ^ 2 * Real.log (4 / δ) ≤ p)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) :
    (Measure.pi fun _ : Fin n ↦
        uniformOn (hashingSubsets p s : Set (Finset (Fin p)))).real
        {I | ε ^ 2 / (8 * Real.log (4 / δ)) < hashingSupportOverlap s u I} ≤
      δ / 2 := by
  let μI := Measure.pi fun _ : Fin n ↦ uniformOn (hashingSubsets p s : Set (Finset (Fin p)))
  let _ : IsProbabilityMeasure (uniformOn (hashingSubsets p s : Set (Finset (Fin p)))) :=
    isProbabilityMeasure_uniformOn_hashingSubsets hsp
  let L : ℝ := Real.log (4 / δ)
  have hL_pos : 0 < L := Real.log_pos (by rw [one_lt_div hδ0]; linarith)
  let T : ℝ := ε ^ 2 / (8 * L); let t : ℝ := (1 / 16 : ℝ) * (s : ℝ) ^ 2
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (hs1.trans hsp)
  have hp' : 64 * L ≤ (p : ℝ) * ε ^ 2 := by
    calc 64 * L = (64 * ε⁻¹ ^ 2 * L) * ε ^ 2 := by field_simp [hε0.ne']
      _ ≤ p * ε ^ 2 := by gcongr
  have h1 : (1 / 4 : ℝ) * (s : ℝ) ^ 2 / p ≤ (s : ℝ) ^ 2 * ε ^ 2 / (256 * L) := by
    rw [div_le_div_iff₀ hp_pos (by positivity)]
    calc (1 / 4 : ℝ) * (s : ℝ) ^ 2 * (256 * L) = (s : ℝ) ^ 2 * (64 * L) := by ring
      _ ≤ (s : ℝ) ^ 2 * ((p : ℝ) * ε ^ 2) := by gcongr
      _ = (s : ℝ) ^ 2 * ε ^ 2 * p := by ring
  have hsε : 16 * L ≤ (s : ℝ) * ε := by
    calc 16 * L = (16 * ε⁻¹ * L) * ε := by field_simp [hε0.ne']
      _ ≤ s * ε := by gcongr
  have h4 : L ≤ (s : ℝ) ^ 2 * ε ^ 2 / (256 * L) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have h2 : t * T = (s : ℝ) ^ 2 * ε ^ 2 / (128 * L) := by
    dsimp only [t, T]; field_simp [hL_pos.ne']; ring
  have h5 : (s : ℝ) ^ 2 * ε ^ 2 / (256 * L) - (s : ℝ) ^ 2 * ε ^ 2 / (128 * L) =
      -((s : ℝ) ^ 2 * ε ^ 2 / (256 * L)) := by ring
  have hexp_bound : -(t * T) + (1 / 4 : ℝ) * (s : ℝ) ^ 2 / p ≤ -L := by linarith
  calc μI.real {I | T < hashingSupportOverlap s u I}
      ≤ μI.real {I | T ≤ hashingSupportOverlap s u I} :=
        measureReal_mono fun _ (h : _ < _) ↦ h.le
    _ ≤ Real.exp (-t * T) * mgf (hashingSupportOverlap s u) μI t :=
        ProbabilityTheory.measure_ge_le_exp_mul_mgf T (by positivity) Integrable.of_finite
    _ ≤ Real.exp (-t * T) * Real.exp ((1 / 4 : ℝ) * (s : ℝ) ^ 2 / p) :=
        mul_le_mul_of_nonneg_left (integral_exp_hashingSupportOverlap_le hs1 hsp hu)
          (Real.exp_pos _).le
    _ = Real.exp (-(t * T) + (1 / 4 : ℝ) * (s : ℝ) ^ 2 / p) := by
        rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-L) := Real.exp_le_exp.mpr hexp_bound
    _ = δ / 4 := by dsimp only [L]; rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    _ ≤ δ / 2 := by linarith

end SupportOverlapMGF

end Papers.arxiv_2102_12016
