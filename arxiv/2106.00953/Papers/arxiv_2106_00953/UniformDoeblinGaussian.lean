module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongjian Wang, Jack Xin, Zhiwen Zhang,
   "Convergence analysis of a Lagrangian numerical scheme in computing effective diffusivity of
   3D time-dependent flows", arXiv:2106.00953 (v1), https://arxiv.org/abs/2106.00953. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_00953.UniformDoeblinUnwrap

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Gaussian Bridge Moments, Tail Cauchy–Schwarz Bound, and Difference Formula

Supports the uniform-in-`N` Doeblin lower bound in `UniformDoeblin.lean` with self-contained
product Gaussian integrability, moment identities, the tail-centered `L¹` Cauchy–Schwarz estimate
`integral_abs_tail_centered_le`, and the discrete increment formula `bridgePath1D_diff`.

## Main declarations

* `Papers.«arxiv-2106.00953».integrable_pi2_gaussianReal_prod`,
  `Papers.«arxiv-2106.00953».integrable_eval_gaussianReal`
* `Papers.«arxiv-2106.00953».integral_abs_tail_centered_le`
* `Papers.«arxiv-2106.00953».bridgePath1D_diff`

## Source correspondence

Supporting discrete probabilistic machinery for Section 4.3 (`thm:disc-to-cont`) of
`TDFlows-JSCV6.tex` (`arXiv:2106.00953v1`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2106_00953

section BridgeGaussianStats

private theorem integrable_pi_gaussianReal_prod :
    ∀ (n : ℕ) {f : ℝ → ℝ}, Measurable f → (∀ r, 0 ≤ f r) →
      Integrable f (gaussianReal 0 1) →
      Integrable (fun w : Fin n → ℝ ↦ ∏ j : Fin n, f (w j))
        (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
  | 0, _, _, _, _ => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    exact integrable_const 1
  | n + 1, f, hfm, hfnn, hfi => by
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm
    have hmp : MeasurePreserving e
        ((gaussianReal 0 1).prod (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1))
        (Measure.pi fun _ : Fin (n + 1) ↦ gaussianReal 0 1) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ gaussianReal 0 1) 0).symm
    have ih := integrable_pi_gaussianReal_prod n hfm hfnn hfi
    have hprod : Integrable (fun p : ℝ × (Fin n → ℝ) ↦ f p.1 * ∏ j : Fin n, f (p.2 j))
        ((gaussianReal 0 1).prod (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)) :=
      hfi.mul_prod ih
    have he_eq : ∀ p : ℝ × (Fin n → ℝ),
        (∏ j : Fin (n + 1), f (e p j)) = f p.1 * ∏ j : Fin n, f (p.2 j) := fun p ↦ by
      have hc : e p = Fin.cons p.1 p.2 := by
        simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
      rw [hc, Fin.prod_univ_succ, Fin.cons_zero]
      simp_rw [Fin.cons_succ]
    have hcomp : Integrable (fun p : ℝ × (Fin n → ℝ) ↦ ∏ j : Fin (n + 1), f (e p j))
        ((gaussianReal 0 1).prod (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)) :=
      hprod.congr (ae_of_all _ fun p ↦ (he_eq p).symm)
    exact (hmp.integrable_comp_emb e.measurableEmbedding).mp hcomp

/-- Product of coordinate-wise integrable nonnegative functions is integrable under the `2 × (m+1)`
product standard Gaussian measure. -/
theorem integrable_pi2_gaussianReal_prod (m : ℕ) {f : ℝ → ℝ} (hfm : Measurable f)
    (hfnn : ∀ r, 0 ≤ f r) (hfi : Integrable f (gaussianReal 0 1)) :
    Integrable (fun u : Fin 2 → Fin (m + 1) → ℝ ↦ ∏ c : Fin 2, ∏ j : Fin (m + 1), f (u c j))
      (Measure.pi fun _ : Fin 2 ↦ Measure.pi fun _ : Fin (m + 1) ↦ gaussianReal 0 1) := by
  let μ1 := Measure.pi fun _ : Fin (m + 1) ↦ gaussianReal 0 1
  have ih1 : Integrable (fun w : Fin (m + 1) → ℝ ↦ ∏ j : Fin (m + 1), f (w j)) μ1 :=
    integrable_pi_gaussianReal_prod (m + 1) hfm hfnn hfi
  have hmp : MeasurePreserving (MeasurableEquiv.finTwoArrow :
      (Fin 2 → Fin (m + 1) → ℝ) ≃ᵐ ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)))
      (Measure.pi fun _ : Fin 2 ↦ μ1) (μ1.prod μ1) :=
    measurePreserving_finTwoArrow μ1
  have hprod : Integrable (fun p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) ↦
      (∏ j : Fin (m + 1), f (p.1 j)) * (∏ j : Fin (m + 1), f (p.2 j))) (μ1.prod μ1) :=
    ih1.mul_prod ih1
  have hpi : Integrable (fun u : Fin 2 → Fin (m + 1) → ℝ ↦
      (∏ j : Fin (m + 1), f (u 0 j)) * (∏ j : Fin (m + 1), f (u 1 j)))
      (Measure.pi fun _ : Fin 2 ↦ μ1) :=
    (hmp.integrable_comp_emb MeasurableEquiv.finTwoArrow.measurableEmbedding
      (g := fun p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) ↦
        (∏ j : Fin (m + 1), f (p.1 j)) * (∏ j : Fin (m + 1), f (p.2 j)))).mpr hprod
  exact hpi.congr (ae_of_all _ fun u ↦ by simp [Fin.prod_univ_two])

/-- Each coordinate evaluation `u c j` is integrable under the `2 × (m + 1)` product standard
Gaussian measure. -/
theorem integrable_eval_gaussianReal (m : ℕ) (c : Fin 2) (j : Fin (m + 1)) :
    Integrable (fun u : Fin 2 → Fin (m + 1) → ℝ ↦ u c j)
      (Measure.pi fun _ : Fin 2 ↦ Measure.pi fun _ : Fin (m + 1) ↦ gaussianReal 0 1) := by
  let μ1 := Measure.pi fun _ : Fin (m + 1) ↦ gaussianReal 0 1
  have hmp1 := measurePreserving_eval (fun _ : Fin 2 ↦ μ1) c
  have hmp2 := measurePreserving_eval (fun _ : Fin (m + 1) ↦ gaussianReal 0 1) j
  have h1 := (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl
  exact ((hmp2.comp hmp1).integrable_comp h1.aestronglyMeasurable).mpr h1

private theorem integral_pi_gaussianReal_sq (n : ℕ) (i : Fin n) :
    ∫ w : Fin n → ℝ, (w i) ^ 2 ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) = 1 := by
  have hmp := measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) i
  have hvar := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral (memLp_id_gaussianReal 1).aemeasurable] at hvar
  simp only [id_eq, integral_id_gaussianReal, sub_zero, NNReal.coe_one] at hvar
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable (by fun_prop)] at hvar
  simpa only [Function.eval] using hvar

private theorem integral_pi_gaussianReal_mul_ne :
    ∀ {n : ℕ} {i j : Fin n}, i ≠ j →
      ∫ w : Fin n → ℝ, w i * w j ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) = 0
  | 0, i, _, _ => Fin.elim0 i
  | _ + 1, i, j, hij => by
    obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hij.symm
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (_ + 1) ↦ gaussianReal 0 1) i
    refine (hmp.integral_comp' (g := fun p : ℝ × (Fin _ → ℝ) ↦ p.1 * p.2 r)).trans ?_
    rw [integral_prod_mul (f := fun x : ℝ ↦ x) (g := fun y : Fin _ → ℝ ↦ y r),
      integral_id_gaussianReal, zero_mul]

private theorem sq_integral_abs_le_integral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf1 : Integrable f μ)
    (hf2 : Integrable (fun x ↦ (f x) ^ 2) μ) :
    (∫ x, |f x| ∂μ) ^ 2 ≤ ∫ x, (f x) ^ 2 ∂μ := by
  set a : ℝ := ∫ x, |f x| ∂μ
  have hnn : 0 ≤ ∫ x, (|f x| - a) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : (fun x ↦ (|f x| - a) ^ 2) = fun x ↦ ((f x) ^ 2 - 2 * a * |f x|) + a ^ 2 := by
    ext x; rw [sub_sq, sq_abs]; ring
  have hint_2af : Integrable (fun x ↦ 2 * a * |f x|) μ := hf1.abs.const_mul (2 * a)
  have hsub : Integrable (fun x ↦ (f x) ^ 2 - 2 * a * |f x|) μ := hf2.sub hint_2af
  rw [hexp, integral_add hsub (integrable_const _), integral_sub hf2 hint_2af,
    integral_const_mul, integral_const, Measure.real, measure_univ, ENNReal.toReal_one,
    one_smul] at hnn
  dsimp only [a] at hnn
  linarith

private theorem sum_fin_ge_one {m k : ℕ} :
    ∑ j : Fin (m + 1), (if k ≤ j.1 then (1 : ℝ) else 0) = ((m + 1 - k : ℕ) : ℝ) := by
  have hnat : ∑ j : Fin (m + 1), (if k ≤ j.1 then 1 else 0) = m + 1 - k := by
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ if k ≤ j then 1 else 0),
      ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    have hfilt : (Finset.range (m + 1)).filter (fun j ↦ k ≤ j) = Finset.Ico k (m + 1) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    rw [hfilt, Nat.card_Ico]
  exact_mod_cast hnat

/-- Cauchy–Schwarz `L¹` tail bound for centered i.i.d. standard Gaussians:
`∫ |∑_{j ≥ k} (w_j - \bar w)| ≤ √(m + 1 - k)`. -/
theorem integral_abs_tail_centered_le (m k : ℕ) :
    ∫ w : Fin (m + 1) → ℝ,
        |∑ j : Fin (m + 1), if k ≤ j.1 then
          w j - (∑ l : Fin (m + 1), w l) / ((m + 1 : ℕ) : ℝ) else 0|
      ∂(Measure.pi fun _ : Fin (m + 1) ↦ gaussianReal 0 1) ≤
      Real.sqrt ((m + 1 - k : ℕ) : ℝ) := by
  let μ1 := Measure.pi fun _ : Fin (m + 1) ↦ gaussianReal 0 1
  have hN0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  let c : Fin (m + 1) → ℝ := fun j ↦
    (if k ≤ j.1 then (1 : ℝ) else 0) - ((m + 1 - k : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)
  let tail : (Fin (m + 1) → ℝ) → ℝ := fun w ↦
    ∑ j : Fin (m + 1), if k ≤ j.1 then
      w j - (∑ l : Fin (m + 1), w l) / ((m + 1 : ℕ) : ℝ) else 0
  have htail_eq : ∀ w : Fin (m + 1) → ℝ, tail w = ∑ j : Fin (m + 1), c j * w j := fun w ↦ by
    dsimp only [tail]
    have hsplit : (∑ j : Fin (m + 1), if k ≤ j.1 then
        w j - (∑ l : Fin (m + 1), w l) / ((m + 1 : ℕ) : ℝ) else 0) =
        (∑ j : Fin (m + 1), (if k ≤ j.1 then (1 : ℝ) else 0) * w j) -
          (∑ j : Fin (m + 1), if k ≤ j.1 then (1 : ℝ) else 0) *
            ((∑ l : Fin (m + 1), w l) / ((m + 1 : ℕ) : ℝ)) := by
      have hsub : ∀ j : Fin (m + 1),
          (if k ≤ j.1 then w j - (∑ l : Fin (m + 1), w l) / ((m + 1 : ℕ) : ℝ) else 0) =
          (if k ≤ j.1 then (1 : ℝ) else 0) * w j -
            (if k ≤ j.1 then (1 : ℝ) else 0) *
              ((∑ l : Fin (m + 1), w l) / ((m + 1 : ℕ) : ℝ)) :=
        fun j ↦ by split_ifs <;> ring
      simp_rw [hsub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [hsplit, sum_fin_ge_one]
    simp_rw [c, sub_mul, Finset.sum_sub_distrib, div_mul_eq_mul_div, ← Finset.sum_div,
      ← Finset.mul_sum]
    ring
  have hmem : ∀ j : Fin (m + 1), MemLp (fun w : Fin (m + 1) → ℝ ↦ w j) 2 μ1 := fun j ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin (m + 1) ↦ gaussianReal 0 1) j
    exact (memLp_id_gaussianReal' 2 (by simp)).comp_measurePreserving hmp
  have htail_mem : MemLp tail 2 μ1 := by
    have heq : tail = ∑ j : Fin (m + 1), fun w ↦ c j * w j := funext fun w ↦ by
      simp [htail_eq w]
    rw [heq]
    exact memLp_finsetSum' _ fun j _ ↦ (hmem j).const_mul (c j)
  have htail1 : Integrable tail μ1 := htail_mem.integrable one_le_two
  have htail2 : Integrable (fun w ↦ (tail w) ^ 2) μ1 :=
    (htail_mem.integrable_mul htail_mem).congr (ae_of_all _ fun _ ↦ (sq _).symm)
  have hsq_eq : ∫ w, (tail w) ^ 2 ∂μ1 = ∑ j : Fin (m + 1), (c j) ^ 2 := by
    have hexp : ∀ w : Fin (m + 1) → ℝ,
        (tail w) ^ 2 =
          ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (c i * c j) * (w i * w j) := fun w ↦ by
      rw [htail_eq w, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hexp]
    have hint_ij : ∀ i j : Fin (m + 1), Integrable (fun w : Fin (m + 1) → ℝ ↦
        (c i * c j) * (w i * w j)) μ1 := fun i j ↦
      ((hmem i).integrable_mul (hmem j)).const_mul _
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_ij i j]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ hint_ij i j]
    have hinner : ∀ j : Fin (m + 1),
        ∫ w, (c i * c j) * (w i * w j) ∂μ1 = if i = j then (c i) ^ 2 else 0 := fun j ↦ by
      rw [integral_const_mul]
      by_cases hij : i = j
      · subst hij
        dsimp only [μ1]
        simp_rw [← sq]
        rw [ite_true, integral_pi_gaussianReal_sq (m + 1) i, mul_one]
      · dsimp only [μ1]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij,
          integral_pi_gaussianReal_mul_ne hij, mul_zero]
    simp [hinner]
  have hsum_c : ∑ j : Fin (m + 1), (c j) ^ 2 ≤ ((m + 1 - k : ℕ) : ℝ) := by
    have hc_sq : ∀ j : Fin (m + 1),
        (c j) ^ 2 = (if k ≤ j.1 then (1 : ℝ) else 0) -
          2 * (((m + 1 - k : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) * (if k ≤ j.1 then 1 else 0) +
          (((m + 1 - k : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ 2 := fun j ↦ by
      dsimp only [c]
      by_cases hj : k ≤ j.1
      · simp only [hj, ↓reduceIte]; ring
      · simp only [hj, ↓reduceIte]; ring
    simp_rw [hc_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_fin_ge_one, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hval : ((m + 1 - k : ℕ) : ℝ) -
        2 * (((m + 1 - k : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) * ((m + 1 - k : ℕ) : ℝ) +
        ((m + 1 : ℕ) : ℝ) * (((m + 1 - k : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ 2 =
        ((m + 1 - k : ℕ) : ℝ) -
          (((m + 1 - k : ℕ) : ℝ) ^ 2 / ((m + 1 : ℕ) : ℝ)) := by
      field_simp [hN0]; ring
    rw [hval]
    linarith [div_nonneg (sq_nonneg ((m + 1 - k : ℕ) : ℝ)) (Nat.cast_nonneg (m + 1))]
  have hcs := sq_integral_abs_le_integral_sq htail1 htail2
  rw [hsq_eq] at hcs
  exact Real.le_sqrt_of_sq_le (hcs.trans hsum_c)

/-- Increment formula along the bridge path driven by standard normal vector `u`. -/
theorem bridgePath1D_diff (m : ℕ) {σ : ℝ} (hσ : σ ≠ 0) (x₀ y₀ : ℝ)
    (u : Fin (m + 1) → ℝ) (k : Fin (m + 1)) :
    bridgePath1D m x₀ y₀ (bridgeLin1DInv m σ u) (k.1 + 1) -
        bridgePath1D m x₀ y₀ (bridgeLin1DInv m σ u) k.1 =
      (y₀ - x₀) / ((m + 1 : ℕ) : ℝ) +
        (σ / Real.sqrt ((m + 1 : ℕ) : ℝ)) *
          (u k - (∑ l : Fin (m + 1), u l) / ((m + 1 : ℕ) : ℝ)) := by
  set w := bridgeLin1DInv m σ u
  have hs : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hsq : Real.sqrt ((m + 1 : ℕ) : ℝ) ^ 2 = ((m + 1 : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
  have hw0 : w 0 / Real.sqrt ((m + 1 : ℕ) : ℝ) =
      (∑ l : Fin (m + 1), u l) / ((m + 1 : ℕ) : ℝ) := by
    have h0 : w 0 = (∑ l : Fin (m + 1), u l) / Real.sqrt ((m + 1 : ℕ) : ℝ) := by
      rw [show w = bridgeLin1DInv m σ u from rfl, bridgeLin1DInv_apply_zero]
    rw [h0, div_div, ← sq, hsq]
  have hinv : bridgeLin1D m σ w k = u k := congrFun (bridgeLin1D_inv_right m hσ u) k
  have hlin : bridgeLin1D m σ w k = w 0 / Real.sqrt ((m + 1 : ℕ) : ℝ) +
      (Real.sqrt ((m + 1 : ℕ) : ℝ) / σ) *
        (extBridgePt m w (k.1 + 1) - extBridgePt m w k.1) :=
    bridgeLin1D_apply m σ w k
  have hext : extBridgePt m w (k.1 + 1) - extBridgePt m w k.1 =
      (σ / Real.sqrt ((m + 1 : ℕ) : ℝ)) *
        (u k - (∑ l : Fin (m + 1), u l) / ((m + 1 : ℕ) : ℝ)) := by
    have h1 : (Real.sqrt ((m + 1 : ℕ) : ℝ) / σ) *
        (extBridgePt m w (k.1 + 1) - extBridgePt m w k.1) =
        u k - (∑ l : Fin (m + 1), u l) / ((m + 1 : ℕ) : ℝ) := by
      linarith [hinv, hlin, hw0]
    have hmul : extBridgePt m w (k.1 + 1) - extBridgePt m w k.1 =
        (σ / Real.sqrt ((m + 1 : ℕ) : ℝ)) *
          ((Real.sqrt ((m + 1 : ℕ) : ℝ) / σ) *
            (extBridgePt m w (k.1 + 1) - extBridgePt m w k.1)) := by
      field_simp [hσ, hs.ne']
    rw [hmul, h1]
  rw [bridgePath1D_def, bridgePath1D_def]
  have halg :
      ((1 - ((k.1 + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) * x₀ +
          (((k.1 + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) * y₀) -
        ((1 - (k.1 : ℝ) / ((m + 1 : ℕ) : ℝ)) * x₀ + ((k.1 : ℝ) / ((m + 1 : ℕ) : ℝ)) * y₀) =
        (y₀ - x₀) / ((m + 1 : ℕ) : ℝ) := by
    have hN0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hN0]
    ring
  linarith

end BridgeGaussianStats

end Papers.arxiv_2106_00953
