module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeny Korotyaev, Natalia Saburova, "On
   continuous spectrum of magnetic Schr\"odinger operators on periodic discrete graphs",
   arXiv:2101.05571, https://arxiv.org/abs/2101.05571. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.NormaloidOperator.DirectIntegral
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2101_05571.MagneticOperator

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Direct Integral Decomposition of Periodic Magnetic Schrödinger Operators

This module establishes the boundedness and self-adjointness of the magnetic Schrödinger operator
$H_\alpha = \Delta_\alpha + Q$ on $\ell^2(\mathcal{V})$, defines the constant-fiber direct
integral Hilbert space $\mathscr{H} = L^2(\mathbb{T}^d, \frac{dk}{(2\pi)^d}; \ell^2(\mathcal{V}_*))$
and fiber multiplication operator $\int^\oplus_{\mathbb{T}^d} H_\alpha(k)\,\frac{dk}{(2\pi)^d}$,
constructs the unitary Gelfand transform $U : \ell^2(\mathcal{V}) \xrightarrow{\sim} \mathscr{H}$,
and proves the direct integral decomposition $U H_\alpha U^{-1} =
\int^\oplus_{\mathbb{T}^d} H_\alpha(k)\,\frac{dk}{(2\pi)^d}$ (Theorem `TFDC`). See
`Papers.arxiv_2101_05571.SpectralDecomposition` for `lemma_Lfbs` and the spectral decomposition
of $H_\alpha$.

## Main declarations

* `Papers.arxiv_2101_05571.PeriodicGraph.memℓp_magSchrodingerApply`: square-summability of
  $H_\alpha f$ for $f \in \ell^2(\mathcal{V})$.
* `Papers.arxiv_2101_05571.PeriodicGraph.magSchrodingerOp`: bounded linear operator
  $H_\alpha : \ell^2(\mathcal{V}) \to \ell^2(\mathcal{V})$.
* `Papers.arxiv_2101_05571.PeriodicGraph.isSelfAdjoint_magSchrodingerOp`: self-adjointness of
  $H_\alpha$ on $\ell^2(\mathcal{V})$.
* `Papers.arxiv_2101_05571.PeriodicGraph.DirectIntegralSpace`: constant-fiber direct integral
  Hilbert space $\mathscr{H}$.
* `Papers.arxiv_2101_05571.PeriodicGraph.continuous_fiberMatrix` and
  `Papers.arxiv_2101_05571.PeriodicGraph.continuous_fiberOp`: continuity of
  $k \mapsto H_\alpha(k)$ on $\mathbb{T}^d$.
* `Papers.arxiv_2101_05571.PeriodicGraph.directIntegralFiberOp`: bounded fiber multiplication
  operator $\int^\oplus_{\mathbb{T}^d} H_\alpha(k)\,\frac{dk}{(2\pi)^d}$.
* `Papers.arxiv_2101_05571.PeriodicGraph.gelfandTransform`: unitary Gelfand transform
  $U : \ell^2(\mathcal{V}) \simeq_{\mathrm{li}} \mathscr{H}$, with basis evaluations
  `gelfandTransform_single` and `gelfandTransform_single_ae`.
* `Papers.arxiv_2101_05571.PeriodicGraph.theorem_TFDC` and
  `Papers.arxiv_2101_05571.PeriodicGraph.theorem_TFDC_conj`: direct integral decomposition
  $U H_\alpha U^{-1} = \int^\oplus_{\mathbb{T}^d} H_\alpha(k)\,\frac{dk}{(2\pi)^d}$.

## Source correspondence

* `main.tex`, Subsection 1.1 (`\er{SOH1}`–`\er{col}`, `[HS99]`),
  Subsection 1.2 (`\er{raz}`), and Subsection 2.3 (`\er{Hisp}`–`\er{fado}`).

## Formalization notes

None.
-/

public section
namespace Papers.arxiv_2101_05571
open scoped Topology ENNReal Papers.arxiv_2101_05571
universe u v
namespace PeriodicGraph
variable {d : ℕ} (G : PeriodicGraph.{u, v} d)

/-! ### Boundedness and self-adjointness of $H_\alpha = \Delta_\alpha + Q$ -/

private noncomputable def maxQuotDegree : ℕ := Finset.univ.sup G.quotDegree
private lemma quotDegree_le_maxQuotDegree (w : QuotV G) : G.quotDegree w ≤ G.maxQuotDegree :=
  Finset.le_sup (Finset.mem_univ w)
private noncomputable def maxAbsQuotPotential (Q : ElectricPotential G) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun w => |Q.quotVal w|)
private lemma abs_potential_le_maxAbsQuotPotential (Q : ElectricPotential G)
    (w : G.toSerreGraph.V) : |Q.val w| ≤ G.maxAbsQuotPotential Q := by
  rw [← Q.quotVal_toQuotV w]
  exact Finset.le_sup' (fun u => |Q.quotVal u|) (Finset.mem_univ (G.toQuotV w))
private lemma maxAbsQuotPotential_nonneg (Q : ElectricPotential G) :
    0 ≤ G.maxAbsQuotPotential Q := by
  obtain ⟨w⟩ := G.nonemptyV
  exact (abs_nonneg _).trans (G.abs_potential_le_maxAbsQuotPotential Q w)

private lemma norm_magSchrodingerApply_le (α : MagneticPotential G) (Q : ElectricPotential G)
    (f : G.toSerreGraph.V → ℂ) (w : G.toSerreGraph.V) :
    let _ : Fintype {d₀ : G.toSerreGraph.E // G.toSerreGraph.src d₀ = w} := G.outDartFintype w
    ‖G.magSchrodingerApply α Q f w‖ ≤
      ((G.maxQuotDegree : ℝ) + G.maxAbsQuotPotential Q) * ‖f w‖ +
        ∑ d₀ : {d₀ : G.toSerreGraph.E // G.toSerreGraph.src d₀ = w},
          ‖f (G.toSerreGraph.tgt d₀.1)‖ := by
  let _ : Fintype {d₀ : G.toSerreGraph.E // G.toSerreGraph.src d₀ = w} := G.outDartFintype w
  rw [G.magSchrodingerApply_def]
  have h1 :
      ‖∑ d₀ : {d₀ : G.toSerreGraph.E // G.toSerreGraph.src d₀ = w},
          (f w - Complex.exp (Complex.I * (α.val d₀.1 : ℂ)) * f (G.toSerreGraph.tgt d₀.1))‖ ≤
        ∑ d₀ : {d₀ : G.toSerreGraph.E // G.toSerreGraph.src d₀ = w},
          (‖f w‖ + ‖f (G.toSerreGraph.tgt d₀.1)‖) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d₀ _ => (norm_sub_le _ _).trans ?_)
    rw [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  have hsum :
      (∑ d₀ : {d₀ : G.toSerreGraph.E // G.toSerreGraph.src d₀ = w},
          (‖f w‖ + ‖f (G.toSerreGraph.tgt d₀.1)‖)) =
        (@Fintype.card _ (G.outDartFintype w) : ℝ) * ‖f w‖ +
          ∑ d₀ : {d₀ : G.toSerreGraph.E // G.toSerreGraph.src d₀ = w},
            ‖f (G.toSerreGraph.tgt d₀.1)‖ := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hdeg : (@Fintype.card _ (G.outDartFintype w) : ℝ) ≤ (G.maxQuotDegree : ℝ) := by
    rw [G.card_outDart_eq_quotDegree w]
    exact Nat.cast_le.mpr (G.quotDegree_le_maxQuotDegree (G.toQuotV w))
  have hpot : ‖(Q.val w : ℂ) * f w‖ ≤ G.maxAbsQuotPotential Q * ‖f w‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (G.abs_potential_le_maxAbsQuotPotential Q w) (norm_nonneg _)
  have h0 := norm_add_le
    (∑ d₀ : {d₀ : G.toSerreGraph.E // G.toSerreGraph.src d₀ = w},
      (f w - Complex.exp (Complex.I * (α.val d₀.1 : ℂ)) * f (G.toSerreGraph.tgt d₀.1)))
    ((Q.val w : ℂ) * f w)
  have hdeg_mul : (@Fintype.card _ (G.outDartFintype w) : ℝ) * ‖f w‖ ≤
      (G.maxQuotDegree : ℝ) * ‖f w‖ := mul_le_mul_of_nonneg_right hdeg (norm_nonneg _)
  linarith

private lemma norm_sq_magSchrodingerApply_le (α : MagneticPotential G) (Q : ElectricPotential G)
    (f : G.toSerreGraph.V → ℂ) (w : G.toSerreGraph.V) :
    let _ : Fintype {d₀ : G.toSerreGraph.E // G.toSerreGraph.src d₀ = w} := G.outDartFintype w
    ‖G.magSchrodingerApply α Q f w‖ ^ 2 ≤
      2 * ((G.maxQuotDegree : ℝ) + G.maxAbsQuotPotential Q) ^ 2 * ‖f w‖ ^ 2 +
        2 * (G.maxQuotDegree : ℝ) *
          ∑ d₀ : {d₀ : G.toSerreGraph.E // G.toSerreGraph.src d₀ = w},
            ‖f (G.toSerreGraph.tgt d₀.1)‖ ^ 2 := by
  let _ : Fintype {d₀ : G.toSerreGraph.E // G.toSerreGraph.src d₀ = w} := G.outDartFintype w
  set A : ℝ := ((G.maxQuotDegree : ℝ) + G.maxAbsQuotPotential Q) * ‖f w‖
  set B : ℝ := ∑ d₀ : {d₀ : G.toSerreGraph.E // G.toSerreGraph.src d₀ = w},
    ‖f (G.toSerreGraph.tgt d₀.1)‖
  have hA_nonneg : 0 ≤ A :=
    mul_nonneg (add_nonneg (Nat.cast_nonneg _) (G.maxAbsQuotPotential_nonneg Q)) (norm_nonneg _)
  have hB_nonneg : 0 ≤ B := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hlin : ‖G.magSchrodingerApply α Q f w‖ ≤ A + B := G.norm_magSchrodingerApply_le α Q f w
  have hsq1 : ‖G.magSchrodingerApply α Q f w‖ ^ 2 ≤ 2 * A ^ 2 + 2 * B ^ 2 := by
    have hAB : (A + B) ^ 2 ≤ 2 * A ^ 2 + 2 * B ^ 2 := by nlinarith [sq_nonneg (A - B)]
    have hle0 : ‖G.magSchrodingerApply α Q f w‖ ^ 2 ≤ (A + B) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hlin 2
    exact hle0.trans hAB
  have hcs : B ^ 2 ≤ (@Fintype.card _ (G.outDartFintype w) : ℝ) *
      ∑ d₀ : {d₀ : G.toSerreGraph.E // G.toSerreGraph.src d₀ = w},
        ‖f (G.toSerreGraph.tgt d₀.1)‖ ^ 2 := by
    simpa [B, mul_comm] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun d₀ : {d₀ : G.toSerreGraph.E // G.toSerreGraph.src d₀ = w} =>
        ‖f (G.toSerreGraph.tgt d₀.1)‖) (fun _ => (1 : ℝ))
  have hdeg : (@Fintype.card _ (G.outDartFintype w) : ℝ) ≤ (G.maxQuotDegree : ℝ) := by
    rw [G.card_outDart_eq_quotDegree w]
    exact Nat.cast_le.mpr (G.quotDegree_le_maxQuotDegree (G.toQuotV w))
  have hB2 : B ^ 2 ≤ (G.maxQuotDegree : ℝ) *
      ∑ d₀ : {d₀ : G.toSerreGraph.E // G.toSerreGraph.src d₀ = w},
        ‖f (G.toSerreGraph.tgt d₀.1)‖ ^ 2 :=
    hcs.trans (mul_le_mul_of_nonneg_right hdeg (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hA2 : A ^ 2 = ((G.maxQuotDegree : ℝ) + G.maxAbsQuotPotential Q) ^ 2 * ‖f w‖ ^ 2 := by
    dsimp only [A]; ring
  nlinarith

private noncomputable def targetOfQuotEdge (e₀ : QuotE G) (w : G.toSerreGraph.V) :
    G.toSerreGraph.V :=
  if h : G.quotSrc e₀ = G.toQuotV w then
    G.toSerreGraph.tgt ((G.outDartEquiv w).symm ⟨e₀, h⟩).1
  else w

private lemma targetOfQuotEdge_injOn (e₀ : QuotE G) :
    Set.InjOn (G.targetOfQuotEdge e₀) {w : G.toSerreGraph.V | G.quotSrc e₀ = G.toQuotV w} := by
  intro w₁ hw₁ w₂ hw₂ heq
  have hw₁' : G.quotSrc e₀ = G.toQuotV w₁ := hw₁
  have hw₂' : G.quotSrc e₀ = G.toQuotV w₂ := hw₂
  unfold targetOfQuotEdge at heq; split_ifs at heq
  let d₁ := ((G.outDartEquiv w₁).symm ⟨e₀, hw₁'⟩).1
  let d₂ := ((G.outDartEquiv w₂).symm ⟨e₀, hw₂'⟩).1
  have hq₁ : G.toQuotE d₁ = e₀ := outDartEquiv_symm_apply_toQuotE G w₁ ⟨e₀, hw₁'⟩
  have hq₂ : G.toQuotE d₂ = e₀ := outDartEquiv_symm_apply_toQuotE G w₂ ⟨e₀, hw₂'⟩
  obtain ⟨m, hm⟩ := (toQuotE_eq_iff G).mp (hq₁.trans hq₂.symm)
  have htgt : G.vTrans m (G.toSerreGraph.tgt d₁) = G.toSerreGraph.tgt d₁ := by
    rw [← G.tgt_eTrans, hm, heq]
  have hm0 : m = 0 := G.vTrans_left_injective _ (htgt.trans (G.zero_vTrans _).symm)
  rw [hm0, G.zero_eTrans] at hm
  have hsrc : G.toSerreGraph.src d₁ = G.toSerreGraph.src d₂ := congrArg G.toSerreGraph.src hm
  rwa [((G.outDartEquiv w₁).symm ⟨e₀, hw₁'⟩).2, ((G.outDartEquiv w₂).symm ⟨e₀, hw₂'⟩).2] at hsrc

private lemma summable_sum_tgt_norm_sq (f : G.L2Vertex) :
    Summable (fun w : G.toSerreGraph.V =>
      let _ : Fintype {d₀ : G.toSerreGraph.E // G.toSerreGraph.src d₀ = w} := G.outDartFintype w
      ∑ d₀ : {d₀ : G.toSerreGraph.E // G.toSerreGraph.src d₀ = w},
        ‖f (G.toSerreGraph.tgt d₀.1)‖ ^ 2) ∧
    (∑' w : G.toSerreGraph.V,
      let _ : Fintype {d₀ : G.toSerreGraph.E // G.toSerreGraph.src d₀ = w} := G.outDartFintype w
      ∑ d₀ : {d₀ : G.toSerreGraph.E // G.toSerreGraph.src d₀ = w},
        ‖f (G.toSerreGraph.tgt d₀.1)‖ ^ 2) ≤
      (Fintype.card G.QuotE : ℝ) * ∑' v : G.toSerreGraph.V, ‖f v‖ ^ 2 := by
  have hf_sq : Summable (fun v : G.toSerreGraph.V => ‖f v‖ ^ 2) := by
    simpa using (lp.memℓp f).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  have hterm : ∀ e₀ : QuotE G,
      Summable (fun w : G.toSerreGraph.V =>
        if G.quotSrc e₀ = G.toQuotV w then ‖f (G.targetOfQuotEdge e₀ w)‖ ^ 2 else 0) ∧
      (∑' w : G.toSerreGraph.V,
        if G.quotSrc e₀ = G.toQuotV w then ‖f (G.targetOfQuotEdge e₀ w)‖ ^ 2 else 0) ≤
        ∑' v : G.toSerreGraph.V, ‖f v‖ ^ 2 := by
    intro e₀
    let s : Set G.toSerreGraph.V := {w | G.quotSrc e₀ = G.toQuotV w}
    let ι : s → G.toSerreGraph.V := fun w => G.targetOfQuotEdge e₀ w.1
    have hinj : Function.Injective ι := fun w₁ w₂ h =>
      Subtype.ext (G.targetOfQuotEdge_injOn e₀ w₁.2 w₂.2 h)
    have hsub : Summable (fun w : s => ‖f (ι w)‖ ^ 2) := hf_sq.comp_injective hinj
    have hsub_ind : Summable (fun w : G.toSerreGraph.V =>
        if G.quotSrc e₀ = G.toQuotV w then ‖f (G.targetOfQuotEdge e₀ w)‖ ^ 2 else 0) := by
      have h1 := (summable_subtype_iff_indicator (s := s)
        (f := fun w => ‖f (G.targetOfQuotEdge e₀ w)‖ ^ 2)).mp hsub
      convert h1 using 1; ext w; simp [s, Set.indicator_apply]
    refine ⟨hsub_ind, ?_⟩
    have htsum_eq : (∑' w : G.toSerreGraph.V,
        if G.quotSrc e₀ = G.toQuotV w then ‖f (G.targetOfQuotEdge e₀ w)‖ ^ 2 else 0) =
        ∑' w : s, ‖f (ι w)‖ ^ 2 := by
      have h2 := (tsum_subtype s (fun w => ‖f (G.targetOfQuotEdge e₀ w)‖ ^ 2)).symm
      simpa [s, Set.indicator_apply] using h2
    rw [htsum_eq]
    exact hsub.tsum_le_tsum_of_inj ι hinj (fun _ _ => sq_nonneg _) (fun _ => le_rfl) hf_sq
  have hrew : ∀ w : G.toSerreGraph.V,
      (let _ : Fintype {d₀ : G.toSerreGraph.E // G.toSerreGraph.src d₀ = w} := G.outDartFintype w
       ∑ d₀ : {d₀ : G.toSerreGraph.E // G.toSerreGraph.src d₀ = w},
         ‖f (G.toSerreGraph.tgt d₀.1)‖ ^ 2) =
      ∑ e₀ : QuotE G,
        if G.quotSrc e₀ = G.toQuotV w then ‖f (G.targetOfQuotEdge e₀ w)‖ ^ 2 else 0 := by
    intro w
    let _ : Fintype {d₀ : G.toSerreGraph.E // G.toSerreGraph.src d₀ = w} := G.outDartFintype w
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun d₀ _ => G.toQuotE d₀.1)
      (fun d₀ _ => Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (G.quotSrc_toQuotE d₀.1).trans (congrArg G.toQuotV d₀.2)⟩)
      (fun d₀ _ d₀' _ h => (G.outDartEquiv w).injective (Subtype.ext (by simp [h])))
      (fun e₀ he₀ => ⟨(G.outDartEquiv w).symm ⟨e₀, (Finset.mem_filter.mp he₀).2⟩,
        Finset.mem_univ _, outDartEquiv_symm_apply_toQuotE G w _⟩)
      (fun d₀ _ => ?_)
    have hsrc : G.quotSrc (G.toQuotE d₀.1) = G.toQuotV w :=
      (G.quotSrc_toQuotE d₀.1).trans (congrArg G.toQuotV d₀.2)
    have hd₀ : ((G.outDartEquiv w).symm ⟨G.toQuotE d₀.1, hsrc⟩) = d₀ := by
      have h1 : G.outDartEquiv w d₀ = ⟨G.toQuotE d₀.1, hsrc⟩ := Subtype.ext (by simp)
      rw [← h1, (G.outDartEquiv w).symm_apply_apply]
    simp only [targetOfQuotEdge, hsrc, ↓reduceDIte, hd₀]
  simp_rw [hrew]
  refine ⟨summable_sum fun e₀ _ => (hterm e₀).1, ?_⟩
  rw [Summable.tsum_finsetSum fun e₀ _ => (hterm e₀).1]
  calc
    ∑ e₀ : QuotE G, (∑' w : G.toSerreGraph.V,
        if G.quotSrc e₀ = G.toQuotV w then ‖f (G.targetOfQuotEdge e₀ w)‖ ^ 2 else 0)
      ≤ ∑ _ : QuotE G, ∑' v : G.toSerreGraph.V, ‖f v‖ ^ 2 :=
        Finset.sum_le_sum fun e₀ _ => (hterm e₀).2
    _ = (Fintype.card G.QuotE : ℝ) * ∑' v : G.toSerreGraph.V, ‖f v‖ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- If $f \in \ell^2(\mathcal{V})$, then $H_\alpha f = (\Delta_\alpha + Q) f$ is also
square-summable (`\er{SOH1}`–`\er{col}`, `[HS99]`). -/
theorem memℓp_magSchrodingerApply (α : MagneticPotential G) (Q : ElectricPotential G)
    (f : G.L2Vertex) : Memℓp (G.magSchrodingerApply α Q f) 2 := by
  have hf_sq : Summable (fun v : G.toSerreGraph.V => ‖f v‖ ^ 2) := by
    simpa using (lp.memℓp f).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  have hdom : Summable (fun w : G.toSerreGraph.V =>
      let _ : Fintype {d₀ : G.toSerreGraph.E // G.toSerreGraph.src d₀ = w} := G.outDartFintype w
      2 * ((G.maxQuotDegree : ℝ) + G.maxAbsQuotPotential Q) ^ 2 * ‖f w‖ ^ 2 +
        2 * (G.maxQuotDegree : ℝ) *
          ∑ d₀ : {d₀ : G.toSerreGraph.E // G.toSerreGraph.src d₀ = w},
            ‖f (G.toSerreGraph.tgt d₀.1)‖ ^ 2) :=
    (hf_sq.mul_left _).add ((G.summable_sum_tgt_norm_sq f).1.mul_left _)
  refine memℓp_gen ?_
  have hmem : Summable (fun w : G.toSerreGraph.V => ‖G.magSchrodingerApply α Q f w‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun w => by simpa using G.norm_sq_magSchrodingerApply_le α Q f w) hdom
  have h2 : (2 : ℝ≥0∞).toReal = (2 : ℕ) := by norm_num
  simpa [h2] using hmem

private noncomputable def magSchrodingerNormBound (Q : ElectricPotential G) : ℝ :=
  Real.sqrt (2 * ((G.maxQuotDegree : ℝ) + G.maxAbsQuotPotential Q) ^ 2 +
    2 * (G.maxQuotDegree : ℝ) * (Fintype.card G.QuotE : ℝ))

private lemma norm_magSchrodingerApply_lp_le (α : MagneticPotential G) (Q : ElectricPotential G)
    (f : G.L2Vertex) :
    ‖(⟨G.magSchrodingerApply α Q f, G.memℓp_magSchrodingerApply α Q f⟩ : G.L2Vertex)‖ ≤
      G.magSchrodingerNormBound Q * ‖f‖ := by
  have hf_sq : Summable (fun v : G.toSerreGraph.V => ‖f v‖ ^ 2) := by
    simpa using (lp.memℓp f).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  have hApply_sq : Summable (fun w : G.toSerreGraph.V => ‖G.magSchrodingerApply α Q f w‖ ^ 2) := by
    have h2 : (2 : ℝ≥0∞).toReal = (2 : ℕ) := by norm_num
    simpa [h2] using (G.memℓp_magSchrodingerApply α Q f).summable
      (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  obtain ⟨htgt_sum, htgt_le⟩ := G.summable_sum_tgt_norm_sq f
  have hC_nonneg : 0 ≤ 2 * ((G.maxQuotDegree : ℝ) + G.maxAbsQuotPotential Q) ^ 2 +
      2 * (G.maxQuotDegree : ℝ) * (Fintype.card G.QuotE : ℝ) := by positivity
  have hnorm_sq :
      ‖(⟨G.magSchrodingerApply α Q f, G.memℓp_magSchrodingerApply α Q f⟩ : G.L2Vertex)‖ ^ 2 ≤
        (G.magSchrodingerNormBound Q * ‖f‖) ^ 2 := by
    rw [mul_pow, magSchrodingerNormBound, Real.sq_sqrt hC_nonneg]
    have h2 : (2 : ℝ≥0∞).toReal = (2 : ℕ) := by norm_num
    have hLHS :
        ‖(⟨G.magSchrodingerApply α Q f, G.memℓp_magSchrodingerApply α Q f⟩ : G.L2Vertex)‖ ^ 2 =
          ∑' w : G.toSerreGraph.V, ‖G.magSchrodingerApply α Q f w‖ ^ 2 := by
      simpa [h2] using lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
        (⟨G.magSchrodingerApply α Q f, G.memℓp_magSchrodingerApply α Q f⟩ : G.L2Vertex)
    have hRHS : ‖f‖ ^ 2 = ∑' v : G.toSerreGraph.V, ‖f v‖ ^ 2 := by
      simpa [h2] using lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) f
    rw [hLHS, hRHS]
    have hdom : Summable (fun w : G.toSerreGraph.V =>
        let _ : Fintype {d₀ : G.toSerreGraph.E // G.toSerreGraph.src d₀ = w} := G.outDartFintype w
        2 * ((G.maxQuotDegree : ℝ) + G.maxAbsQuotPotential Q) ^ 2 * ‖f w‖ ^ 2 +
          2 * (G.maxQuotDegree : ℝ) *
            ∑ d₀ : {d₀ : G.toSerreGraph.E // G.toSerreGraph.src d₀ = w},
              ‖f (G.toSerreGraph.tgt d₀.1)‖ ^ 2) :=
      (hf_sq.mul_left _).add (htgt_sum.mul_left _)
    calc
      ∑' w : G.toSerreGraph.V, ‖G.magSchrodingerApply α Q f w‖ ^ 2
        ≤ ∑' w : G.toSerreGraph.V,
            (let _ : Fintype {d₀ : G.toSerreGraph.E // G.toSerreGraph.src d₀ = w} :=
              G.outDartFintype w
             2 * ((G.maxQuotDegree : ℝ) + G.maxAbsQuotPotential Q) ^ 2 * ‖f w‖ ^ 2 +
               2 * (G.maxQuotDegree : ℝ) *
                 ∑ d₀ : {d₀ : G.toSerreGraph.E // G.toSerreGraph.src d₀ = w},
                   ‖f (G.toSerreGraph.tgt d₀.1)‖ ^ 2) :=
          hApply_sq.tsum_le_tsum (fun w => G.norm_sq_magSchrodingerApply_le α Q f w) hdom
      _ = 2 * ((G.maxQuotDegree : ℝ) + G.maxAbsQuotPotential Q) ^ 2 *
            (∑' w : G.toSerreGraph.V, ‖f w‖ ^ 2) +
            2 * (G.maxQuotDegree : ℝ) *
              (∑' w : G.toSerreGraph.V,
                let _ : Fintype {d₀ : G.toSerreGraph.E // G.toSerreGraph.src d₀ = w} :=
                  G.outDartFintype w
                ∑ d₀ : {d₀ : G.toSerreGraph.E // G.toSerreGraph.src d₀ = w},
                  ‖f (G.toSerreGraph.tgt d₀.1)‖ ^ 2) := by
          rw [(hf_sq.mul_left _).tsum_add (htgt_sum.mul_left _), tsum_mul_left, tsum_mul_left]
      _ ≤ (2 * ((G.maxQuotDegree : ℝ) + G.maxAbsQuotPotential Q) ^ 2 +
            2 * (G.maxQuotDegree : ℝ) * (Fintype.card G.QuotE : ℝ)) *
            ∑' v : G.toSerreGraph.V, ‖f v‖ ^ 2 := by
          nlinarith [Nat.cast_nonneg (α := ℝ) G.maxQuotDegree]
  have hRHS_nonneg : 0 ≤ G.magSchrodingerNormBound Q * ‖f‖ :=
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  exact abs_le_of_sq_le_sq' hnorm_sq hRHS_nonneg |>.2

/-- The magnetic Schrödinger operator $H_\alpha = \Delta_\alpha + Q$ as a bounded linear operator
on $\ell^2(\mathcal{V})$ (`\er{SOH1}`–`\er{col}`, `[HS99]`). -/
noncomputable def magSchrodingerOp (α : MagneticPotential G) (Q : ElectricPotential G) :
    G.L2Vertex →L[ℂ] G.L2Vertex :=
  LinearMap.mkContinuous
    { toFun f := ⟨G.magSchrodingerApply α Q f, G.memℓp_magSchrodingerApply α Q f⟩
      map_add' f g := by
        ext w
        change G.magSchrodingerApply α Q (⇑(f + g)) w =
          G.magSchrodingerApply α Q (⇑f) w + G.magSchrodingerApply α Q (⇑g) w
        simp only [lp.coeFn_add, Pi.add_apply, G.magSchrodingerApply_def]
        rw [add_add_add_comm, ← Finset.sum_add_distrib]
        refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ => by ring) (by ring)
      map_smul' c f := by
        ext w
        change G.magSchrodingerApply α Q (⇑(c • f)) w = c * G.magSchrodingerApply α Q (⇑f) w
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, G.magSchrodingerApply_def]
        rw [mul_add, Finset.mul_sum]
        refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ => by ring) (by ring) }
    (G.magSchrodingerNormBound Q)
    (G.norm_magSchrodingerApply_lp_le α Q)

@[simp]
theorem magSchrodingerOp_apply (α : MagneticPotential G) (Q : ElectricPotential G)
    (f : G.L2Vertex) (w : G.toSerreGraph.V) :
    G.magSchrodingerOp α Q f w = G.magSchrodingerApply α Q f w := by
  simp [magSchrodingerOp]

private lemma inner_magSchrodingerOp_single [DecidableEq G.toSerreGraph.V]
    (α : MagneticPotential G) (Q : ElectricPotential G) (u v : G.toSerreGraph.V) :
    inner ℂ (G.magSchrodingerOp α Q (lp.single 2 u 1)) (lp.single 2 v 1) =
      inner ℂ (lp.single 2 u 1) (G.magSchrodingerOp α Q (lp.single 2 v 1)) := by
  rw [lp.inner_single_right, lp.inner_single_left]
  simp only [RCLike.inner_apply, map_one, one_mul, mul_one, magSchrodingerOp_apply,
    G.magSchrodingerApply_def, lp.single_apply, Pi.single_apply, map_add, map_sum, map_sub,
    map_mul, apply_ite (starRingEnd ℂ), map_zero, ← Complex.exp_conj, Complex.conj_ofReal,
    Complex.conj_I, neg_mul]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, sub_eq_add_neg, sub_eq_add_neg]
    refine congrArg₂ (· + ·) ?_ ?_
    · by_cases huv : u = v
      · subst huv; simp
      · simp [huv, eq_comm]
    · refine congrArg Neg.neg ?_
      let _ : Fintype {d₀ : G.toSerreGraph.E // G.toSerreGraph.src d₀ = v} := G.outDartFintype v
      let _ : Fintype {d₁ : G.toSerreGraph.E // G.toSerreGraph.src d₁ = u} := G.outDartFintype u
      simp_rw [mul_ite, mul_one, mul_zero]
      rw [← Finset.sum_filter, ← Finset.sum_filter]
      refine Finset.sum_bij
        (fun d₀ (hd₀ : d₀ ∈ Finset.univ.filter fun d₀ => G.toSerreGraph.tgt d₀.1 = u) =>
          (⟨G.toSerreGraph.rev d₀.1, by
            rw [TauCeti.SerreGraph.src_rev]
            exact (Finset.mem_filter.mp hd₀).2⟩ :
            {d₁ : G.toSerreGraph.E // G.toSerreGraph.src d₁ = u}))
        ?_ ?_ ?_ ?_
      · intro d₀ _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, TauCeti.SerreGraph.tgt_rev]
        exact d₀.2
      · intro d₀ _ d₀' _ h
        apply Subtype.ext
        have hrev : G.toSerreGraph.rev d₀.1 = G.toSerreGraph.rev d₀'.1 := congrArg Subtype.val h
        simpa using congrArg G.toSerreGraph.rev hrev
      · intro d₁ hd₁
        have htgt : G.toSerreGraph.tgt d₁.1 = v := (Finset.mem_filter.mp hd₁).2
        refine ⟨⟨G.toSerreGraph.rev d₁.1, by rw [TauCeti.SerreGraph.src_rev]; exact htgt⟩,
          ?_, Subtype.ext (G.toSerreGraph.rev_rev d₁.1)⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, TauCeti.SerreGraph.tgt_rev]
        exact d₁.2
      · intro d₀ _
        simp [α.rev_neg]
  · by_cases huv : u = v
    · subst huv; simp
    · simp [huv, eq_comm]

/-- The magnetic Schrödinger operator $H_\alpha = \Delta_\alpha + Q$ is self-adjoint on
$\ell^2(\mathcal{V})$ (`\er{SOH1}`–`\er{col}`, `[HS99]`). -/
theorem isSelfAdjoint_magSchrodingerOp (α : MagneticPotential G) (Q : ElectricPotential G) :
    IsSelfAdjoint (G.magSchrodingerOp α Q) := by
  classical
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f g
  have hsingle_right : ∀ u : G.toSerreGraph.V,
      inner ℂ (G.magSchrodingerOp α Q (lp.single 2 u 1)) g =
        inner ℂ (lp.single 2 u 1) (G.magSchrodingerOp α Q g) := by
    intro u
    let L₁ : G.L2Vertex →L[ℂ] ℂ := innerSL ℂ (G.magSchrodingerOp α Q (lp.single 2 u 1))
    let L₂ : G.L2Vertex →L[ℂ] ℂ := (innerSL ℂ (lp.single 2 u 1)).comp (G.magSchrodingerOp α Q)
    have hL : L₁ = L₂ := by
      refine lp.ext_continuousLinearMap ENNReal.ofNat_ne_top fun v => ?_
      ext
      simp only [ContinuousLinearMap.comp_apply, lp.singleContinuousLinearMap_apply,
        L₁, L₂, innerSL_apply_apply]
      exact G.inner_magSchrodingerOp_single α Q u v
    exact DFunLike.congr_fun hL g
  let R₁ : G.L2Vertex →L[ℂ] ℂ := innerSL ℂ (G.magSchrodingerOp α Q g)
  let R₂ : G.L2Vertex →L[ℂ] ℂ := (innerSL ℂ g).comp (G.magSchrodingerOp α Q)
  have hR : R₁ = R₂ := by
    refine lp.ext_continuousLinearMap ENNReal.ofNat_ne_top fun u => ?_
    ext
    simp only [ContinuousLinearMap.comp_apply, lp.singleContinuousLinearMap_apply,
      R₁, R₂, innerSL_apply_apply]
    simpa only [inner_conj_symm] using (congrArg (starRingEnd ℂ) (hsingle_right u)).symm
  have hRg := DFunLike.congr_fun hR f
  simp only [ContinuousLinearMap.comp_apply, R₁, R₂, innerSL_apply_apply] at hRg
  change inner ℂ (G.magSchrodingerOp α Q f) g = inner ℂ f (G.magSchrodingerOp α Q g)
  simpa only [inner_conj_symm] using (congrArg (starRingEnd ℂ) hRg).symm

/-! ### Constant-fiber direct integral space and fiber multiplication operator -/

/-- The constant-fiber direct integral Hilbert space
$\mathscr{H} = L^2(\mathbb{T}^d, \frac{dk}{(2\pi)^d}; \ell^2(\mathcal{V}_*))$ (`\er{Hisp}`). -/
abbrev DirectIntegralSpace : Type u :=
  ContinuousLinearMap.DirectIntegral (torusMeasure d) (FiberSpace G)

private lemma continuous_sum_finset {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℂ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x
      exact Finset.sum_insert ha
    rw [hsum]
    exact h1.add h2

/-- Continuity of the fiber matrix $k \mapsto H_\alpha(k)$ on the quasimomentum torus
$\mathbb{T}^d$. -/
theorem continuous_fiberMatrix (α : MagneticPotential G) (Q : ElectricPotential G) :
    Continuous (G.fiberMatrix α Q) := by
  refine continuous_pi fun u => continuous_pi fun w => ?_
  have hfun : (fun k : Torus d => G.fiberMatrix α Q k u w) =
      fun k : Torus d =>
        (if u = w then (G.diagPotential Q u : ℂ) else 0) -
          ∑ e : {e' : QuotE G // G.quotSrc e' = u ∧ G.quotTgt e' = w},
            Complex.exp (Complex.I * (α.quotVal e.1 : ℂ)) * torusChar (-G.quotEdgeIndex e.1) k := by
    ext k
    exact G.fiberMatrix_apply α Q k u w
  rw [hfun]
  refine continuous_const.sub (continuous_sum_finset Finset.univ _ fun e _ => ?_)
  exact continuous_const.mul (continuous_torusChar _)

private noncomputable def fiberMatrixToOpLM :
    Matrix G.QuotV G.QuotV ℂ →ₗ[ℂ] (FiberSpace G →L[ℂ] FiberSpace G) where
  toFun M := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)
  map_add' M₁ M₂ := by
    ext x i
    simp
  map_smul' c M := by
    ext x i
    simp

/-- Continuity of the fiber operator $k \mapsto H_\alpha(k)$ in the operator norm on
$\mathbb{T}^d$. -/
theorem continuous_fiberOp (α : MagneticPotential G) (Q : ElectricPotential G) :
    Continuous (G.fiberOp α Q) := by
  have hcomp : G.fiberOp α Q = G.fiberMatrixToOpLM ∘ G.fiberMatrix α Q := by
    ext k x i
    simp [fiberMatrixToOpLM, G.fiberOp_apply]
  rw [hcomp]
  exact G.fiberMatrixToOpLM.continuous_of_finiteDimensional.comp (G.continuous_fiberMatrix α Q)

/-- The fiber multiplication operator $\int^\oplus_{\mathbb{T}^d} H_\alpha(k)\,\frac{dk}{(2\pi)^d}$
acting on $\mathscr{H}$ (`\er{raz}`, `\er{raz1}`). -/
noncomputable def directIntegralFiberOp (α : MagneticPotential G) (Q : ElectricPotential G) :
    G.DirectIntegralSpace →L[ℂ] G.DirectIntegralSpace :=
  ContinuousLinearMap.decomposableOp (torusMeasure d) (G.fiberOp α Q)
    ((G.continuous_fiberOp α Q).memLp_top_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _) (torusMeasure d))

theorem directIntegralFiberOp_ae_apply (α : MagneticPotential G) (Q : ElectricPotential G)
    (g : G.DirectIntegralSpace) :
    ∀ᵐ k ∂torusMeasure d, G.directIntegralFiberOp α Q g k = G.fiberOp α Q k (g k) :=
  ContinuousLinearMap.decomposableOp_apply_ae (G.fiberOp α Q) _ g

private lemma directIntegralFiberOp_toLp_continuousMap (α : MagneticPotential G)
    (Q : ElectricPotential G) (h : C(Torus d, FiberSpace G)) :
    G.directIntegralFiberOp α Q (ContinuousMap.toLp (E := FiberSpace G) 2 (torusMeasure d) ℂ h) =
      ContinuousMap.toLp (E := FiberSpace G) 2 (torusMeasure d) ℂ
        ⟨fun k => G.fiberOp α Q k (h k),
         isBoundedBilinearMap_apply.continuous.comp₂ (G.continuous_fiberOp α Q) h.continuous⟩ := by
  let h' : C(Torus d, FiberSpace G) :=
    ⟨fun k => G.fiberOp α Q k (h k),
     isBoundedBilinearMap_apply.continuous.comp₂ (G.continuous_fiberOp α Q) h.continuous⟩
  rw [MeasureTheory.Lp.ext_iff]
  filter_upwards
    [G.directIntegralFiberOp_ae_apply α Q
      (ContinuousMap.toLp (E := FiberSpace G) 2 (torusMeasure d) ℂ h),
    ContinuousMap.coeFn_toLp (𝕜 := ℂ) (E := FiberSpace G) (p := 2) (torusMeasure d) h,
    ContinuousMap.coeFn_toLp (𝕜 := ℂ) (E := FiberSpace G) (p := 2) (torusMeasure d) h']
    with k hk1 hk2 hk3
  simp only [hk1, hk2, hk3, h', ContinuousMap.coe_mk]

/-! ### Unitary Gelfand transform (`\er{UGt}`) and Theorem `TFDC` -/

/-- Character orthogonality on the quasimomentum torus $\mathbb{T}^d$:
$\frac{1}{(2\pi)^d}\int_{\mathbb{T}^d} e^{-i\langle m, k\rangle}\,dk = \delta_{m, 0}$. -/
theorem integral_torusChar (m : Fin d → ℤ) :
    ∫ k : Torus d, torusChar m k ∂torusMeasure d = if m = 0 then 1 else 0 := by
  rw [torusMeasure_def]; simp_rw [torusChar_def]; rw [MeasureTheory.integral_fintype_prod_eq_prod]
  split_ifs with hm
  · subst hm; simp
  · obtain ⟨s, hs⟩ := Function.ne_iff.mp hm
    refine Finset.prod_eq_zero (Finset.mem_univ s) ?_
    have horth := (orthonormal_iff_ite.mp
      (@orthonormal_fourier (2 * Real.pi) instFactTwoPiPos)) 0 (-m s)
    rw [ite_eq_right (fun h => hs (by simp at h; omega)), MeasureTheory.L2.inner_def] at horth
    have hae : (fun t : AddCircle (2 * Real.pi) =>
        inner ℂ (@fourierLp (2 * Real.pi) instFactTwoPiPos 2 _ 0 t)
          (@fourierLp (2 * Real.pi) instFactTwoPiPos 2 _ (-m s) t)) =ᵐ[AddCircle.haarAddCircle]
        fun t => @fourier (2 * Real.pi) (-m s) t := by
      filter_upwards [coeFn_fourierLp (T := 2 * Real.pi) 2 0,
        coeFn_fourierLp (T := 2 * Real.pi) 2 (-m s)] with t ht0 htm
      rw [ht0, htm, fourier_zero, RCLike.inner_apply, map_one, mul_one]
    rw [MeasureTheory.integral_congr_ae hae] at horth
    exact horth
private noncomputable def torusCharC (m : Fin d → ℤ) : C(Torus d, ℂ) where
  toFun := torusChar m
  continuous_toFun := continuous_torusChar m
private noncomputable def torusCharSubalgebra (d : ℕ) : StarSubalgebra ℂ C(Torus d, ℂ) where
  toSubalgebra := Algebra.adjoin ℂ (Set.range (torusCharC (d := d)))
  star_mem' := by
    change Algebra.adjoin ℂ (Set.range torusCharC) ≤ star (Algebra.adjoin ℂ (Set.range torusCharC))
    refine Algebra.adjoin_le ?_
    rintro _ ⟨m, rfl⟩
    exact Algebra.subset_adjoin ⟨-m, by ext k; exact torusChar_neg m k⟩
private lemma torusCharSubalgebra_coe (d : ℕ) :
    Subalgebra.toSubmodule (torusCharSubalgebra d).toSubalgebra =
      Submodule.span ℂ (Set.range (torusCharC (d := d))) := by
  apply Algebra.adjoin_eq_span_of_subset
  refine Set.Subset.trans ?_ Submodule.subset_span
  rintro f hf
  induction hf using Submonoid.closure_induction with
  | mem _ h => exact h
  | one => exact ⟨0, by ext k; exact torusChar_zero k⟩
  | mul _ _ _ _ ih1 ih2 =>
    obtain ⟨m, rfl⟩ := ih1; obtain ⟨n, rfl⟩ := ih2
    exact ⟨m + n, by ext k; simp [torusCharC, torusChar_add]⟩
private lemma torusCharSubalgebra_separatesPoints (d : ℕ) :
    (torusCharSubalgebra d).SeparatesPoints := by
  classical
  intro x y hxy
  rw [Ne, funext_iff, not_forall] at hxy
  obtain ⟨s, hs⟩ := hxy
  refine ⟨_, ⟨torusCharC (Pi.single s (-1)),
    Algebra.subset_adjoin ⟨Pi.single s (-1), rfl⟩, rfl⟩, ?_⟩
  have heval : ∀ z : Torus d, torusCharC (Pi.single s (-1)) z = @fourier (2 * Real.pi) 1 (z s) := by
    intro z
    simp only [torusCharC, ContinuousMap.coe_mk, torusChar_def]
    have hsplit := Finset.prod_mul_prod_compl ({s} : Finset (Fin d))
      (fun j => @fourier (2 * Real.pi) (-(Pi.single s (-1 : ℤ) : Fin d → ℤ) j) (z j))
    rw [Finset.prod_singleton, Finset.prod_congr rfl fun j hj => ?_] at hsplit
    · rw [← hsplit, Finset.prod_const_one, mul_one, Pi.single_eq_same, neg_neg]
    · rw [Finset.mem_compl, Finset.mem_singleton] at hj
      simp [Pi.single_eq_of_ne hj]
  dsimp only
  rw [heval x, heval y, fourier_one, fourier_one, Ne, Circle.coe_inj]
  contrapose hs
  exact AddCircle.injective_toCircle Real.two_pi_pos.ne' hs

private lemma span_torusCharLp_closure_eq_top (d : ℕ) :
    (Submodule.span ℂ (Set.range fun m : Fin d → ℤ =>
      ContinuousMap.toLp (E := ℂ) 2 (torusMeasure d) ℂ (torusCharC m))).topologicalClosure = ⊤ := by
  have hC : (Submodule.span ℂ (Set.range (torusCharC (d := d)))).topologicalClosure = ⊤ := by
    rw [← torusCharSubalgebra_coe]
    exact congr_arg (Subalgebra.toSubmodule <| StarSubalgebra.toSubalgebra ·)
      (ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _
        (torusCharSubalgebra_separatesPoints d))
  simpa only [Submodule.map_span, ContinuousLinearMap.coe_coe, ← Set.range_comp,
    Function.comp_def] using
    (ContinuousMap.toLp_denseRange ℂ (torusMeasure d) ℂ (by simp)).topologicalClosure_map_submodule
      hC

private noncomputable def gelfandBasisFun (v₀ : QuotV G) (m : Fin d → ℤ) :
    C(Torus d, FiberSpace G) where
  toFun k := torusChar m k • EuclideanSpace.single v₀ (1 : ℂ)
  continuous_toFun := (continuous_torusChar m).smul continuous_const

private noncomputable def gelfandBasisLp (v₀ : QuotV G) (m : Fin d → ℤ) :
    G.DirectIntegralSpace :=
  ContinuousMap.toLp (E := FiberSpace G) 2 (torusMeasure d) ℂ (G.gelfandBasisFun v₀ m)

private lemma orthonormal_gelfandBasisLp :
    Orthonormal ℂ (fun p : QuotV G × (Fin d → ℤ) => G.gelfandBasisLp p.1 p.2) := by
  rw [orthonormal_iff_ite (𝕜 := ℂ)]
  rintro ⟨u₀, m⟩ ⟨v₀, n⟩
  rw [MeasureTheory.L2.inner_def]
  have hint :
      (fun k : Torus d => inner ℂ (G.gelfandBasisLp u₀ m k) (G.gelfandBasisLp v₀ n k))
        =ᵐ[torusMeasure d]
      fun k : Torus d => (if u₀ = v₀ then (1 : ℂ) else 0) * torusChar (-m + n) k := by
    filter_upwards
      [ContinuousMap.coeFn_toLp (𝕜 := ℂ) (E := FiberSpace G) (p := 2) (torusMeasure d)
        (G.gelfandBasisFun u₀ m : C(Torus d, FiberSpace G)),
      ContinuousMap.coeFn_toLp (𝕜 := ℂ) (E := FiberSpace G) (p := 2) (torusMeasure d)
        (G.gelfandBasisFun v₀ n : C(Torus d, FiberSpace G))] with k hku hkv
    dsimp only [gelfandBasisLp]
    rw [hku, hkv]
    simp only [gelfandBasisFun, ContinuousMap.coe_mk, inner_smul_left, inner_smul_right,
      ← torusChar_neg, torusChar_add]
    rw [(orthonormal_iff_ite.mp
      (EuclideanSpace.orthonormal_single (ι := G.QuotV) (𝕜 := ℂ))) u₀ v₀]
    split_ifs <;> ring
  rw [MeasureTheory.integral_congr_ae hint, MeasureTheory.integral_const_mul, integral_torusChar]
  by_cases huv : u₀ = v₀
  · by_cases hmn : m = n
    · have h0 : -m + n = 0 := by simp [hmn]
      rw [h0]; simp [huv, hmn]
    · have h0 : -m + n ≠ 0 := fun h => hmn (neg_add_eq_zero.mp h)
      simp [huv, hmn, h0]
  · simp [huv]

private noncomputable def embedCoordCLM (v₀ : QuotV G) : ℂ →L[ℂ] FiberSpace G :=
  (ContinuousLinearMap.id ℂ ℂ).smulRight (EuclideanSpace.single v₀ (1 : ℂ))

private noncomputable def projCoordCLM (v₀ : QuotV G) : FiberSpace G →L[ℂ] ℂ :=
  PiLp.proj 2 (fun _ : G.QuotV => ℂ) v₀

private lemma span_gelfandBasisLp_closure_eq_top :
    (Submodule.span ℂ
      (Set.range fun p : QuotV G × (Fin d → ℤ) => G.gelfandBasisLp p.1 p.2)).topologicalClosure =
      ⊤ := by
  rw [eq_top_iff]
  rintro g -
  have hdecomp : g = ∑ v₀ : QuotV G,
      (G.embedCoordCLM v₀).compLpL 2 (torusMeasure d)
        ((G.projCoordCLM v₀).compLpL 2 (torusMeasure d) g) := by
    rw [MeasureTheory.Lp.ext_iff]
    have hae_each : ∀ v₀ : QuotV G, ∀ᵐ k ∂torusMeasure d,
        ((G.embedCoordCLM v₀).compLpL 2 (torusMeasure d)
          ((G.projCoordCLM v₀).compLpL 2 (torusMeasure d) g)) k =
        (g k).ofLp v₀ • EuclideanSpace.single v₀ (1 : ℂ) := by
      intro v₀
      filter_upwards [ContinuousLinearMap.coeFn_compLp (G.embedCoordCLM v₀)
          ((G.projCoordCLM v₀).compLp g),
        ContinuousLinearMap.coeFn_compLp (G.projCoordCLM v₀) g] with k hk1 hk2
      change ((G.embedCoordCLM v₀).compLp ((G.projCoordCLM v₀).compLp g)) k = _
      rw [hk1, hk2]
      rfl
    have hae_fin : ∀ᵐ k ∂torusMeasure d, ∀ v₀ : QuotV G,
        ((G.embedCoordCLM v₀).compLpL 2 (torusMeasure d)
          ((G.projCoordCLM v₀).compLpL 2 (torusMeasure d) g)) k =
        (g k).ofLp v₀ • EuclideanSpace.single v₀ (1 : ℂ) :=
      Filter.eventually_all.mpr hae_each
    have hsum_ae : ∀ᵐ k ∂torusMeasure d,
        (∑ v₀ ∈ (Finset.univ : Finset (QuotV G)),
          (G.embedCoordCLM v₀).compLpL 2 (torusMeasure d)
            ((G.projCoordCLM v₀).compLpL 2 (torusMeasure d) g)) k =
        ∑ v₀ ∈ (Finset.univ : Finset (QuotV G)),
          ((G.embedCoordCLM v₀).compLpL 2 (torusMeasure d)
            ((G.projCoordCLM v₀).compLpL 2 (torusMeasure d) g)) k := by
      induction (Finset.univ : Finset (QuotV G)) using Finset.induction_on with
      | empty =>
        filter_upwards [MeasureTheory.Lp.coeFn_zero (FiberSpace G) 2 (torusMeasure d)] with k hk
        rw [Finset.sum_empty, Finset.sum_empty, hk, Pi.zero_apply]
      | @insert a s ha ih =>
        filter_upwards [ih, MeasureTheory.Lp.coeFn_add
          ((G.embedCoordCLM a).compLpL 2 (torusMeasure d)
            ((G.projCoordCLM a).compLpL 2 (torusMeasure d) g))
          (∑ v₀ ∈ s, (G.embedCoordCLM v₀).compLpL 2 (torusMeasure d)
            ((G.projCoordCLM v₀).compLpL 2 (torusMeasure d) g))] with k hkih hkadd
        simp only [Finset.sum_insert ha]
        rw [hkadd, Pi.add_apply, hkih]
    filter_upwards [hsum_ae, hae_fin] with k hksum hkeach
    rw [hksum]
    simp_rw [hkeach]
    ext u₀
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      PiLp.single_apply]
    simp
  rw [hdecomp]
  refine sum_mem fun v₀ _ => ?_
  let Φ := (G.embedCoordCLM v₀).compLpL 2 (torusMeasure d)
  let S₀ := Submodule.span ℂ (Set.range fun m : Fin d → ℤ =>
    ContinuousMap.toLp (E := ℂ) 2 (torusMeasure d) ℂ (torusCharC m))
  let S₁ := Submodule.span ℂ
    (Set.range fun p : QuotV G × (Fin d → ℤ) => G.gelfandBasisLp p.1 p.2)
  have hmem_scalar : (G.projCoordCLM v₀).compLpL 2 (torusMeasure d) g ∈ S₀.topologicalClosure := by
    have htop : S₀.topologicalClosure = ⊤ := span_torusCharLp_closure_eq_top d
    rw [htop]
    trivial
  have hmap_le : Submodule.map Φ.toLinearMap S₀ ≤ S₁ := by
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨(v₀, m), ?_⟩
    rw [MeasureTheory.Lp.ext_iff]
    filter_upwards [ContinuousLinearMap.coeFn_compLp (G.embedCoordCLM v₀)
        (ContinuousMap.toLp (E := ℂ) 2 (torusMeasure d) ℂ (torusCharC m)),
      ContinuousMap.coeFn_toLp (𝕜 := ℂ) (E := ℂ) (p := 2) (torusMeasure d)
        (torusCharC m : C(Torus d, ℂ)),
      ContinuousMap.coeFn_toLp (𝕜 := ℂ) (E := FiberSpace G) (p := 2) (torusMeasure d)
        (G.gelfandBasisFun v₀ m : C(Torus d, FiberSpace G))] with k hk1 hk2 hk3
    change ((G.embedCoordCLM v₀).compLp
      (ContinuousMap.toLp (E := ℂ) 2 (torusMeasure d) ℂ (torusCharC m))) k =
      (ContinuousMap.toLp (E := FiberSpace G) 2 (torusMeasure d) ℂ
        (G.gelfandBasisFun v₀ m : C(Torus d, FiberSpace G))) k
    rw [hk1, hk3, hk2]
    simp [embedCoordCLM, torusCharC, gelfandBasisFun]
  have himg_sub : Φ '' (S₀ : Set (MeasureTheory.Lp ℂ 2 (torusMeasure d))) ⊆
      (S₁ : Set G.DirectIntegralSpace) := by
    rintro _ ⟨y, hy, rfl⟩
    exact hmap_le ⟨y, hy, rfl⟩
  exact (closure_mono himg_sub)
    (image_closure_subset_closure_image Φ.continuous ⟨_, hmem_scalar, rfl⟩)

private noncomputable def gelfandBasisOnV (w : G.toSerreGraph.V) : G.DirectIntegralSpace :=
  G.gelfandBasisLp (G.vertexEquiv.symm w).1 (G.vertexEquiv.symm w).2
private lemma orthonormal_gelfandBasisOnV : Orthonormal ℂ (G.gelfandBasisOnV) :=
  G.orthonormal_gelfandBasisLp.comp G.vertexEquiv.symm G.vertexEquiv.symm.injective
private lemma span_gelfandBasisOnV_closure_eq_top :
    (Submodule.span ℂ (Set.range G.gelfandBasisOnV)).topologicalClosure = ⊤ := by
  have hrange : Set.range G.gelfandBasisOnV =
      Set.range fun p : QuotV G × (Fin d → ℤ) => G.gelfandBasisLp p.1 p.2 := by
    ext x; constructor
    · rintro ⟨w, rfl⟩; exact ⟨G.vertexEquiv.symm w, rfl⟩
    · rintro ⟨p, rfl⟩; exact ⟨G.vertexEquiv p, by simp [gelfandBasisOnV]⟩
  rw [hrange]; exact G.span_gelfandBasisLp_closure_eq_top
private noncomputable def gelfandHilbertBasis :
    HilbertBasis G.toSerreGraph.V ℂ G.DirectIntegralSpace :=
  HilbertBasis.mk G.orthonormal_gelfandBasisOnV G.span_gelfandBasisOnV_closure_eq_top.ge

/-- The unitary Gelfand transform $U : \ell^2(\mathcal{V}) \simeq_{\mathrm{li}} \mathscr{H}$
defined on basis elements $\delta_w$ ($w = v_* + m$) by
$(U\delta_w)(k, u_*) = \delta_{u_*, v_*} e^{-i\langle m, k\rangle}$ (`\er{UGt}`). -/
noncomputable def gelfandTransform : G.L2Vertex ≃ₗᵢ[ℂ] G.DirectIntegralSpace :=
  G.gelfandHilbertBasis.repr.symm

/-- Evaluation of the unitary Gelfand transform $U$ on a vertex basis vector $\delta_w$ as
the $L^2$-class of $k \mapsto e^{-i\langle m_w, k\rangle} \delta_{v_*(w)}$ (`\er{UGt}`). -/
theorem gelfandTransform_single [DecidableEq G.toSerreGraph.V] (w : G.toSerreGraph.V) :
    G.gelfandTransform (lp.single 2 w (1 : ℂ)) =
      ContinuousMap.toLp (E := FiberSpace G) 2 (torusMeasure d) ℂ
        ⟨fun k => torusChar (G.vertexLatticeCoord w) k •
            EuclideanSpace.single (G.toQuotV w) (1 : ℂ),
          (continuous_torusChar _).smul continuous_const⟩ := by
  simp [gelfandTransform, gelfandHilbertBasis, gelfandBasisOnV, gelfandBasisLp, gelfandBasisFun,
    vertexEquiv_symm_apply]

/-- Pointwise almost-everywhere action of the unitary Gelfand transform on vertex basis vectors
(`(U\delta_w)(k) = e^{-i\langle m_w, k\rangle} \delta_{v_*(w)}`, `\er{UGt}`). -/
theorem gelfandTransform_single_ae [DecidableEq G.toSerreGraph.V] (w : G.toSerreGraph.V) :
    ∀ᵐ k ∂torusMeasure d,
      G.gelfandTransform (lp.single 2 w (1 : ℂ)) k =
        torusChar (G.vertexLatticeCoord w) k • EuclideanSpace.single (G.toQuotV w) (1 : ℂ) := by
  rw [G.gelfandTransform_single w]
  filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℂ) (E := FiberSpace G) (p := 2) (torusMeasure d)
    (⟨fun k => torusChar (G.vertexLatticeCoord w) k •
        EuclideanSpace.single (G.toQuotV w) (1 : ℂ),
      (continuous_torusChar _).smul continuous_const⟩ : C(Torus d, FiberSpace G))] with k hk
  exact hk

private lemma gelfandTransform_single_eq_gelfandBasisLp [DecidableEq G.toSerreGraph.V]
    (w : G.toSerreGraph.V) :
    G.gelfandTransform (lp.single 2 w (1 : ℂ)) =
      G.gelfandBasisLp (G.vertexEquiv.symm w).1 (G.vertexEquiv.symm w).2 :=
  G.gelfandTransform_single w

private lemma theorem_TFDC_single [DecidableEq G.toSerreGraph.V] (α : MagneticPotential G)
    (Q : ElectricPotential G) (w : G.toSerreGraph.V) :
    G.gelfandTransform (G.magSchrodingerOp α Q (lp.single 2 w (1 : ℂ))) =
      G.directIntegralFiberOp α Q (G.gelfandTransform (lp.single 2 w (1 : ℂ))) := by
  let u₀ : QuotV G := (G.vertexEquiv.symm w).1
  let n : Fin d → ℤ := (G.vertexEquiv.symm w).2
  have hw_eq : G.vertexEquiv (u₀, n) = w := G.vertexEquiv.apply_symm_apply w
  let s : Finset G.toSerreGraph.V :=
    insert w (Finset.univ.image fun e : {e' : QuotE G // G.quotTgt e' = u₀} =>
      G.vertexEquiv (G.quotSrc e.1, n - G.quotEdgeIndex e.1))
  have hsupp : G.magSchrodingerOp α Q (lp.single 2 w (1 : ℂ)) =
      ∑ x ∈ s, G.magSchrodingerApply α Q (lp.single 2 w (1 : ℂ)) x •
        lp.single 2 x (1 : ℂ) := by
    ext x
    rw [lp.coeFn_sum, Finset.sum_apply]
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply, Pi.single_apply,
      mul_ite, mul_one, mul_zero, magSchrodingerOp_apply]
    have hsum_ite : (∑ c ∈ s, if x = c then
        G.magSchrodingerApply α Q (lp.single 2 w (1 : ℂ)) c else 0) =
        if x ∈ s then G.magSchrodingerApply α Q (lp.single 2 w (1 : ℂ)) x else 0 := by
      simp
    rw [hsum_ite]
    by_cases hxs : x ∈ s
    · simp [hxs]
    · simp only [hxs, ↓reduceIte, G.magSchrodingerApply_def, lp.single_apply, Pi.single_apply]
      have hxw : x ≠ w := fun h => hxs (Finset.mem_insert.mpr (Or.inl h))
      simp only [hxw, ↓reduceIte, mul_zero, add_zero, zero_sub, Finset.sum_neg_distrib,
        neg_eq_zero]
      let _ : Fintype {d₀ : G.toSerreGraph.E // G.toSerreGraph.src d₀ = x} := G.outDartFintype x
      refine Finset.sum_eq_zero fun d₀ _ => ?_
      split_ifs with htw
      · exfalso
        apply hxs
        refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ?_)
        let e₀ := G.toQuotE d₀.1
        have hqt : G.quotTgt e₀ = u₀ := by simp [e₀, htw, u₀]
        refine ⟨⟨e₀, hqt⟩, Finset.mem_univ _, ?_⟩
        have hqs : G.quotSrc e₀ = G.toQuotV x := by simp [e₀, d₀.2]
        have hcoord : n - G.quotEdgeIndex e₀ = G.vertexLatticeCoord x := by
          have hn : G.vertexLatticeCoord w = n := rfl
          rw [← hn, ← htw, show G.quotEdgeIndex e₀ = G.edgeIndex d₀.1 from rfl,
            G.edgeIndex_def, d₀.2]
          abel
        rw [hqs, hcoord]
        exact G.vertexEquiv.apply_symm_apply x
      · simp
  rw [hsupp, map_sum]
  simp_rw [LinearIsometryEquiv.map_smul, gelfandTransform_single_eq_gelfandBasisLp]
  dsimp only [gelfandBasisLp]
  rw [directIntegralFiberOp_toLp_continuousMap, MeasureTheory.Lp.ext_iff]
  have hae_sum : ∀ᵐ k ∂torusMeasure d,
      (∑ x ∈ s, G.magSchrodingerApply α Q (lp.single 2 w (1 : ℂ)) x •
        ContinuousMap.toLp (E := FiberSpace G) 2 (torusMeasure d) ℂ
          (G.gelfandBasisFun (G.vertexEquiv.symm x).1 (G.vertexEquiv.symm x).2)) k =
      ∑ x ∈ s, (G.magSchrodingerApply α Q (lp.single 2 w (1 : ℂ)) x •
        ContinuousMap.toLp (E := FiberSpace G) 2 (torusMeasure d) ℂ
          (G.gelfandBasisFun (G.vertexEquiv.symm x).1 (G.vertexEquiv.symm x).2)) k := by
    induction s using Finset.induction_on with
    | empty =>
      filter_upwards [MeasureTheory.Lp.coeFn_zero (FiberSpace G) 2 (torusMeasure d)] with k hk
      rw [Finset.sum_empty, Finset.sum_empty, hk, Pi.zero_apply]
    | @insert a s' ha ih =>
      filter_upwards [ih, MeasureTheory.Lp.coeFn_add
        (G.magSchrodingerApply α Q (lp.single 2 w (1 : ℂ)) a •
          ContinuousMap.toLp (E := FiberSpace G) 2 (torusMeasure d) ℂ
            (G.gelfandBasisFun (G.vertexEquiv.symm a).1 (G.vertexEquiv.symm a).2))
        (∑ x ∈ s', G.magSchrodingerApply α Q (lp.single 2 w (1 : ℂ)) x •
          ContinuousMap.toLp (E := FiberSpace G) 2 (torusMeasure d) ℂ
            (G.gelfandBasisFun (G.vertexEquiv.symm x).1 (G.vertexEquiv.symm x).2))]
        with k hkih hkadd
      simp only [Finset.sum_insert ha]; rw [hkadd, Pi.add_apply, hkih]
  have hae_each : ∀ x ∈ s, ∀ᵐ k ∂torusMeasure d,
      (G.magSchrodingerApply α Q (lp.single 2 w (1 : ℂ)) x •
        ContinuousMap.toLp (E := FiberSpace G) 2 (torusMeasure d) ℂ
          (G.gelfandBasisFun (G.vertexEquiv.symm x).1 (G.vertexEquiv.symm x).2)) k =
      G.magSchrodingerApply α Q (lp.single 2 w (1 : ℂ)) x •
        G.gelfandBasisFun (G.vertexEquiv.symm x).1 (G.vertexEquiv.symm x).2 k := by
    intro x _
    filter_upwards [MeasureTheory.Lp.coeFn_smul
        (G.magSchrodingerApply α Q (lp.single 2 w (1 : ℂ)) x)
        (ContinuousMap.toLp (E := FiberSpace G) 2 (torusMeasure d) ℂ
          (G.gelfandBasisFun (G.vertexEquiv.symm x).1 (G.vertexEquiv.symm x).2)),
      ContinuousMap.coeFn_toLp (𝕜 := ℂ) (E := FiberSpace G) (p := 2) (torusMeasure d)
        (G.gelfandBasisFun (G.vertexEquiv.symm x).1 (G.vertexEquiv.symm x).2 :
          C(Torus d, FiberSpace G))] with k hk1 hk2
    rw [hk1, Pi.smul_apply, hk2]
  let rhsMap : C(Torus d, FiberSpace G) :=
    ⟨fun k => G.fiberOp α Q k (G.gelfandBasisFun u₀ n k),
     isBoundedBilinearMap_apply.continuous.comp₂ (G.continuous_fiberOp α Q)
       (G.gelfandBasisFun u₀ n).continuous⟩
  filter_upwards [hae_sum, MeasureTheory.ae_ball_iff s.countable_toSet |>.mpr hae_each,
    ContinuousMap.coeFn_toLp (𝕜 := ℂ) (E := FiberSpace G) (p := 2) (torusMeasure d) rhsMap]
    with k hksum hkeach hkrhs
  rw [hksum, hkrhs, Finset.sum_congr rfl fun x hx => hkeach x hx]
  ext v₀
  have hsingle_eval : ∀ u v : QuotV G,
      (EuclideanSpace.single u (1 : ℂ)).ofLp v = if v = u then 1 else 0 :=
    fun u v => by simp
  simp only [rhsMap, ContinuousMap.coe_mk, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, gelfandBasisFun, hsingle_eval, G.fiberOp_apply,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, G.fiberMatrix_apply]
  have hterm : ∀ x : G.toSerreGraph.V,
      (if v₀ = (G.vertexEquiv.symm x).1 then
        G.magSchrodingerApply α Q (lp.single 2 w (1 : ℂ)) x *
          torusChar (G.vertexEquiv.symm x).2 k
      else 0) =
      (if x = w then
        (if v₀ = u₀ then (G.diagPotential Q v₀ : ℂ) * torusChar n k else 0)
      else 0) +
      (- ∑ e : {e' : QuotE G // G.quotSrc e' = v₀ ∧ G.quotTgt e' = u₀},
        if x = G.vertexEquiv (v₀, n - G.quotEdgeIndex e.1) then
          Complex.exp (Complex.I * (α.quotVal e.1 : ℂ)) *
            torusChar (-G.quotEdgeIndex e.1) k * torusChar n k
        else 0) := by
    intro x
    simp only [G.magSchrodingerApply_def, lp.single_apply, Pi.single_apply]
    let _ : Fintype {d₀ : G.toSerreGraph.E // G.toSerreGraph.src d₀ = x} := G.outDartFintype x
    have hdiag :
        ((∑ _ : {d₀ : G.toSerreGraph.E // G.toSerreGraph.src d₀ = x},
          (if x = w then (1 : ℂ) else 0)) + (Q.val x : ℂ) * (if x = w then 1 else 0)) *
          (if v₀ = (G.vertexEquiv.symm x).1 then torusChar (G.vertexEquiv.symm x).2 k else 0) =
        if x = w then
          (if v₀ = u₀ then (G.diagPotential Q v₀ : ℂ) * torusChar n k else 0)
        else 0 := by
      by_cases hxw : x = w
      · subst hxw
        simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
          G.card_outDart_eq_quotDegree x]
        by_cases hv : v₀ = u₀
        · subst hv
          have hqx : G.toQuotV x = (G.vertexEquiv.symm x).1 := rfl
          have hQ : Q.val x = Q.quotVal (G.vertexEquiv.symm x).1 := (Q.quotVal_toQuotV x).symm
          simp only [↓reduceIte, hqx, hQ, G.diagPotential_def]; dsimp only [u₀, n]; simp
        · dsimp only [u₀] at hv
          change ((↑(G.quotDegree (G.toQuotV x)) + ↑(Q.val x)) *
              if v₀ = (G.vertexEquiv.symm x).1 then torusChar (G.vertexLatticeCoord x) k else 0) =
            if v₀ = (G.vertexEquiv.symm x).1 then ↑(G.diagPotential Q v₀) * torusChar n k else 0
          simp only [hv, ↓reduceIte, mul_zero]
      · simp [hxw]
    have hoff :
        (- ∑ d₀ : {d₀ : G.toSerreGraph.E // G.toSerreGraph.src d₀ = x},
          Complex.exp (Complex.I * (α.val d₀.1 : ℂ)) *
            (if G.toSerreGraph.tgt d₀.1 = w then 1 else 0)) *
          (if v₀ = (G.vertexEquiv.symm x).1 then torusChar (G.vertexEquiv.symm x).2 k else 0) =
        - ∑ e : {e' : QuotE G // G.quotSrc e' = v₀ ∧ G.quotTgt e' = u₀},
          if x = G.vertexEquiv (v₀, n - G.quotEdgeIndex e.1) then
            Complex.exp (Complex.I * (α.quotVal e.1 : ℂ)) *
              torusChar (-G.quotEdgeIndex e.1) k * torusChar n k
          else 0 := by
      by_cases hv : v₀ = (G.vertexEquiv.symm x).1
      · simp only [hv, ↓reduceIte, neg_mul, neg_inj]
        have hqx : G.toQuotV x = v₀ := hv.symm
        let e_out : {d₀ : G.toSerreGraph.E // G.toSerreGraph.src d₀ = x} ≃
            {e' : QuotE G // G.quotSrc e' = v₀} :=
          (G.outDartEquiv x).trans (Equiv.subtypeEquivRight fun _ => by rw [hqx])
        have hsum_eq :
            (∑ d₀ : {d₀ : G.toSerreGraph.E // G.toSerreGraph.src d₀ = x},
              Complex.exp (Complex.I * (α.val d₀.1 : ℂ)) *
                (if G.toSerreGraph.tgt d₀.1 = w then 1 else 0)) =
            ∑ e : {e' : QuotE G // G.quotSrc e' = v₀},
              Complex.exp (Complex.I * (α.val (e_out.symm e).1 : ℂ)) *
                (if G.toSerreGraph.tgt (e_out.symm e).1 = w then 1 else 0) :=
          Fintype.sum_equiv e_out _ _ fun _ => by simp
        have hsub_to_filt : ∀ (P : QuotE G → Prop) [DecidablePred P]
            (g : {e' : QuotE G // P e'} → ℂ),
            (∑ e : {e' : QuotE G // P e'}, g e) =
              ∑ e' : QuotE G, if h : P e' then g ⟨e', h⟩ else 0 := by
          intro P _ g
          symm
          calc ∑ e' : QuotE G, (if h : P e' then g ⟨e', h⟩ else 0)
              = ∑ e' ∈ Finset.univ.filter P,
                  (if h : P e' then g ⟨e', h⟩ else 0) := by
                rw [Finset.sum_filter_of_ne]
                intro e' _ hne
                by_cases hp : P e'
                · exact hp
                · exact absurd (by simp [hp]) hne
            _ = ∑ e : {e' : QuotE G // P e'}, g e := by
                refine Finset.sum_bij (fun e' he' => (⟨e', (Finset.mem_filter.mp he').2⟩ :
                    {e' : QuotE G // P e'}))
                  (fun _ _ => Finset.mem_univ _)
                  (fun _ _ _ _ h => congrArg Subtype.val h)
                  (fun e _ => ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩, rfl⟩)
                  (fun e' he' => by simp [(Finset.mem_filter.mp he').2])
        rw [hsum_eq, hsub_to_filt, hsub_to_filt, Finset.sum_mul]
        refine Finset.sum_congr rfl fun e' _ => ?_
        by_cases hsrc : G.quotSrc e' = v₀
        · simp only [hsrc, ↓reduceDIte]
          let d₀ := ((G.outDartEquiv x).symm ⟨e', hsrc.trans hqx.symm⟩).1
          have hqe : G.toQuotE d₀ = e' :=
            outDartEquiv_symm_apply_toQuotE G x ⟨e', hsrc.trans hqx.symm⟩
          have hα : α.val d₀ = α.quotVal e' := by rw [← hqe, α.quotVal_toQuotE]
          have hcond : (G.toSerreGraph.tgt d₀ = w) ↔
              (G.quotTgt e' = u₀ ∧ x = G.vertexEquiv (v₀, n - G.quotEdgeIndex e')) := by
            rw [← hw_eq, ← G.vertexEquiv.symm.injective.eq_iff,
              ← G.vertexEquiv.symm.injective.eq_iff (a := x),
              G.vertexEquiv.symm_apply_apply, G.vertexEquiv.symm_apply_apply,
              G.vertexEquiv_symm_apply, G.vertexEquiv_symm_apply, Prod.mk.injEq, Prod.mk.injEq]
            have hqt : G.toQuotV (G.toSerreGraph.tgt d₀) = G.quotTgt e' := by
              rw [← hqe, G.quotTgt_toQuotE]
            have hcoord : G.vertexLatticeCoord (G.toSerreGraph.tgt d₀) =
                G.vertexLatticeCoord x + G.quotEdgeIndex e' := by
              rw [← hqe, G.quotEdgeIndex_toQuotE, G.edgeIndex_def,
                ((G.outDartEquiv x).symm ⟨e', hsrc.trans hqx.symm⟩).2]; abel
            rw [hqt, hcoord, hqx]
            refine ⟨fun ⟨h1, h2⟩ => ⟨h1, rfl, ?_⟩, fun ⟨h1, _, h2⟩ => ⟨h1, by rw [h2]; abel⟩⟩
            calc G.vertexLatticeCoord x
                = (G.vertexLatticeCoord x + G.quotEdgeIndex e') - G.quotEdgeIndex e' := by abel
              _ = n - G.quotEdgeIndex e' := by rw [h2]
          rw [← hv]
          by_cases hrest : G.quotTgt e' = u₀ ∧ x = G.vertexEquiv (v₀, n - G.quotEdgeIndex e')
          · have hcx : (G.vertexEquiv.symm x).2 = n - G.quotEdgeIndex e' := by rw [hrest.2]; simp
            have hchar : torusChar (n - G.quotEdgeIndex e') k =
                torusChar (-G.quotEdgeIndex e') k * torusChar n k := by
              rw [sub_eq_add_neg, add_comm, torusChar_add]
            have htgt : G.toSerreGraph.tgt (e_out.symm ⟨e', hsrc⟩).1 = w := hcond.mpr hrest
            have hα' : α.val (e_out.symm ⟨e', hsrc⟩).1 = α.quotVal e' := hα
            rw [hcx, hchar]
            simp only [htgt, hrest.1, hrest.2, and_self, ↓reduceDIte, ↓reduceIte, hα']
            ring
          · have htgt : ¬(G.toSerreGraph.tgt (e_out.symm ⟨e', hsrc⟩).1 = w) :=
              fun h => hrest (hcond.mp h)
            by_cases hqt : G.quotTgt e' = u₀
            · have hxne : x ≠ G.vertexEquiv (v₀, n - G.quotEdgeIndex e') :=
                fun hx => hrest ⟨hqt, hx⟩
              simp only [htgt, hqt, hxne, and_self, ↓reduceDIte, ↓reduceIte, mul_zero, zero_mul]
            · simp only [htgt, hqt, and_false, ↓reduceDIte, ↓reduceIte, mul_zero, zero_mul]
        · simp only [hsrc, false_and, ↓reduceDIte, zero_mul]
      · simp only [hv, ↓reduceIte, mul_zero, zero_eq_neg]
        refine Finset.sum_eq_zero fun e _ => ?_
        have hne : x ≠ G.vertexEquiv (v₀, n - G.quotEdgeIndex e.1) := by
          intro hx; apply hv; rw [hx]; simp
        simp only [hne, ↓reduceIte]
    rw [← hdiag, ← hoff]
    by_cases hv : v₀ = (G.vertexEquiv.symm x).1 <;>
      simp only [hv, ↓reduceIte, mul_zero, Finset.sum_sub_distrib] <;> ring
  rw [Finset.sum_congr rfl fun x _ => hterm x, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    Finset.sum_comm]
  have hw_mem : w ∈ s := Finset.mem_insert_self w _
  have he_mem : ∀ e : {e' : QuotE G // G.quotSrc e' = v₀ ∧ G.quotTgt e' = u₀},
      G.vertexEquiv (v₀, n - G.quotEdgeIndex e.1) ∈ s := fun e =>
    Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨⟨e.1, e.2.2⟩, Finset.mem_univ _, by dsimp only; rw [e.2.1]⟩)
  simp only [Finset.sum_ite_eq', hw_mem, he_mem, ↓reduceIte]
  by_cases huv : v₀ = u₀
  · simp only [huv, ↓reduceIte, add_mul, neg_mul, Finset.sum_mul, sub_eq_add_neg]
  · simp [huv, Finset.sum_mul]

/-- **Theorem `TFDC`** (`\er{raz1}`–`\er{fado}`): the unitary Gelfand transform intertwines the
magnetic Schrödinger operator $H_\alpha$ on $\ell^2(\mathcal{V})$ with the fiber multiplication
operator $\int^\oplus_{\mathbb{T}^d} H_\alpha(k)\,\frac{dk}{(2\pi)^d}$ on $\mathscr{H}$. -/
theorem theorem_TFDC (α : MagneticPotential G) (Q : ElectricPotential G) (f : G.L2Vertex) :
    G.gelfandTransform (G.magSchrodingerOp α Q f) =
      G.directIntegralFiberOp α Q (G.gelfandTransform f) := by
  classical
  let L₁ : G.L2Vertex →L[ℂ] G.DirectIntegralSpace :=
    G.gelfandTransform.toLinearIsometry.toContinuousLinearMap.comp (G.magSchrodingerOp α Q)
  let L₂ : G.L2Vertex →L[ℂ] G.DirectIntegralSpace :=
    (G.directIntegralFiberOp α Q).comp
      G.gelfandTransform.toLinearIsometry.toContinuousLinearMap
  have hL : L₁ = L₂ := by
    refine lp.ext_continuousLinearMap ENNReal.ofNat_ne_top fun w =>
      ContinuousLinearMap.ext fun c => ?_
    have hsingle_c : lp.singleContinuousLinearMap ℂ (fun _ => ℂ) 2 w c =
        c • lp.single 2 w (1 : ℂ) := by
      ext y; simp [lp.single_apply, Pi.single_apply]
    simp only [L₁, L₂, ContinuousLinearMap.comp_apply, hsingle_c, map_smul]
    exact congrArg (c • ·) (G.theorem_TFDC_single α Q w)
  have hLf := DFunLike.congr_fun hL f
  change G.gelfandTransform (G.magSchrodingerOp α Q f) =
    G.directIntegralFiberOp α Q (G.gelfandTransform f) at hLf
  exact hLf

/-- Conjugated operator form $U H_\alpha U^{-1} =
\int^\oplus_{\mathbb{T}^d} H_\alpha(k)\,\frac{dk}{(2\pi)^d}$ of Theorem `TFDC` (`\er{raz1}`). -/
theorem theorem_TFDC_conj (α : MagneticPotential G) (Q : ElectricPotential G) :
    G.gelfandTransform.toLinearIsometry.toContinuousLinearMap.comp
      ((G.magSchrodingerOp α Q).comp
        G.gelfandTransform.symm.toLinearIsometry.toContinuousLinearMap) =
      G.directIntegralFiberOp α Q := by
  refine ContinuousLinearMap.ext fun g => ?_
  change G.gelfandTransform ((G.magSchrodingerOp α Q) (G.gelfandTransform.symm g)) =
    G.directIntegralFiberOp α Q g
  rw [G.theorem_TFDC, LinearIsometryEquiv.apply_symm_apply]

/-- Pointwise coordinate form of the fiber operator $H_\alpha(k) = \Delta_\alpha(k) + Q$ on
$\ell^2(\mathcal{V}_*)$ matching `\er{Hvt'}`–`\er{fado}`. -/
theorem fiberOp_apply_coord (α : MagneticPotential G) (Q : ElectricPotential G)
    (k : Torus d) (f : FiberSpace G) (v : G.QuotV) :
    (G.fiberOp α Q k f).ofLp v =
      (∑ e : {e' : QuotE G // G.quotSrc e' = v},
        (f.ofLp v -
          Complex.exp (Complex.I * (α.quotVal e.1 : ℂ)) *
            torusChar (-G.quotEdgeIndex e.1) k * f.ofLp (G.quotTgt e.1))) +
        (Q.quotVal v : ℂ) * f.ofLp v := by
  classical
  rw [G.fiberOp_apply, Matrix.toLpLin_apply]
  simp only [Matrix.mulVec, dotProduct, G.fiberMatrix_apply, sub_mul, ite_mul, zero_mul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, G.diagPotential_def,
    Complex.ofReal_add, Complex.ofReal_natCast, add_mul, G.quotDegree_def]
  let eEquiv :
      (Σ w : G.QuotV, {e' : QuotE G // G.quotSrc e' = v ∧ G.quotTgt e' = w}) ≃
        {e' : QuotE G // G.quotSrc e' = v} :=
    { toFun := fun x => ⟨x.2.1, x.2.2.1⟩
      invFun := fun e => ⟨G.quotTgt e.1, ⟨e.1, e.2, rfl⟩⟩
      left_inv := fun ⟨_, ⟨_, _, h2⟩⟩ => by subst h2; rfl
      right_inv := fun _ => rfl }
  have hoff :
      (∑ w : G.QuotV,
          (∑ e : {e' : QuotE G // G.quotSrc e' = v ∧ G.quotTgt e' = w},
            Complex.exp (Complex.I * (α.quotVal e.1 : ℂ)) *
              torusChar (-G.quotEdgeIndex e.1) k) * f.ofLp w) =
        ∑ e : {e' : QuotE G // G.quotSrc e' = v},
          Complex.exp (Complex.I * (α.quotVal e.1 : ℂ)) *
            torusChar (-G.quotEdgeIndex e.1) k * f.ofLp (G.quotTgt e.1) := by
    rw [← Fintype.sum_equiv eEquiv
      (fun x => Complex.exp (Complex.I * (α.quotVal x.2.1 : ℂ)) *
        torusChar (-G.quotEdgeIndex x.2.1) k * f.ofLp (G.quotTgt x.2.1))
      (fun e => Complex.exp (Complex.I * (α.quotVal e.1 : ℂ)) *
        torusChar (-G.quotEdgeIndex e.1) k * f.ofLp (G.quotTgt e.1))
      (fun _ => rfl), Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun e _ => by rw [e.2.2]
  rw [hoff, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

end PeriodicGraph

end Papers.arxiv_2101_05571
