module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peng Sun, Liantao Wu, Zhi Wang, "Towards
   Efficient Compressive Data Collection in the Internet of Things", arXiv:2106.00509 (v1),
   https://arxiv.org/abs/2106.00509. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.SubGamma
public import Papers.arxiv_2106_00509.SparseGaussianMatrix

import PaperLib.Probability.Concentration.JohnsonLindenstrauss
import PaperLib.Probability.Concentration.SubgaussianQuadraticForm.GaussianTail
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Entrywise Gram Concentration for Sparse Gaussian Matrices

This module formalizes the diagonal chi-squared and off-diagonal Gaussian product concentration
inequalities for sparse Gaussian matrices from Section 3.2 of Peng Sun, Liantao Wu, and Zhi Wang
(*Towards Efficient Compressive Data Collection in the Internet of Things*, `arXiv:2106.00509v1`):

1. **Diagonal chi-squared concentration (Lemma 3, ``, Eq. 12)**:
   `measureReal_abs_sum_sq_sub_one_ge_le` and `measureReal_sparseGaussian_gram_diag_sub_one_ge_le`
   prove that for $m_0 = kn \ge 1$ active entries i.i.d. $\mathcal{N}(0, 1/m_0)$ and
   $0 \le \delta_d \le 1$,
   $$\Pr\!\left(\left|\sum_{i=1}^n x_i^2 - 1\right| \ge \delta_d\right)
     \le 2\exp\!\left(-\frac{n k \delta_d^2}{16}\right).$$
2. **Off-diagonal Gaussian product concentration (Eq. 14 `` & Lemma 4
   ``, Eq. 13)**:
   - `hasTwoSidedSubGammaMGF_mul_gaussianReal`: the product of two independent standard normal
     random variables satisfies `ProbabilityTheory.HasTwoSidedSubGammaMGF` with `(v, c) = (1, 1)`.
   - `measureReal_abs_sum_mul_gaussianReal_ge_le`: dense i.i.d. Gaussian inner-product tail bound.
   - `measureReal_abs_sum_mul_sparseGaussian_ge_le` and
     `measureReal_sparseGaussian_gram_offDiag_ge_le`: for $m_0 = kn \ge 1$ active entries i.i.d.
     $\mathcal{N}(0, 1/m_0)$ and every $t \ge 0$,
     $$\Pr\!\left(\left|\sum_{i=1}^n x_i y_i\right| \ge t\right)
       \le 2\exp\!\left(-\frac{n k t^2}{4 + 2t}\right).$$

## Main declarations

- `measureReal_abs_sum_sq_sub_one_ge_le`, `measureReal_sparseGaussian_gram_diag_sub_one_ge_le`.
- `hasTwoSidedSubGammaMGF_mul_gaussianReal`, `measureReal_abs_sum_mul_gaussianReal_ge_le`,
  `measureReal_abs_sum_mul_sparseGaussian_ge_le`,
  `measureReal_sparseGaussian_gram_offDiag_ge_le`.

## Source correspondence

- `globecom21.tex` (`arXiv:2106.00509v1`, Section 3.2):
  - `` (Lemma 3, Eq. 12, repaired with `0 ≤ δd ≤ 1`):
    `measureReal_abs_sum_sq_sub_one_ge_le`, `measureReal_sparseGaussian_gram_diag_sub_one_ge_le`.
  - `` (Eq. 14): `measureReal_abs_sum_mul_gaussianReal_ge_le`.
  - `` (Lemma 4, Eq. 13, repaired with the sparsity factor $k$ in the exponent):
    `measureReal_abs_sum_mul_sparseGaussian_ge_le`,
    `measureReal_sparseGaussian_gram_offDiag_ge_le`.

## Formalization Notes

- In `arXiv:2106.00509v1`, standalone Lemma 3 (``) does not repeat the upper bound
  $\delta_d \le 1$ from Lemma 2 (which is needed because $\chi^2_{kn}$ has sub-exponential rather
  than sub-Gaussian right tails for large $\delta_d$).
- In `arXiv:2106.00509v1`, Lemma 4 (``) omits the sparsity factor $k$ in the numerator
  of $-\frac{nk t^2}{4 + 2t}$ due to substituting $\sigma^2 = 1/n$ instead of $\sigma^2 = 1/(kn)$
  into Eq. `\ref{equ:Toeplitz2}`.
- Both statement discrepancies are repaired here and accompanied by formal measure-theoretic
  counterexamples in `Papers/arxiv_2106_00509/Errata.lean` and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2106_00509

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix NNReal Topology

/-! ### 1. Diagonal chi-squared concentration -/

section DiagonalConcentration

/-- Diagonal chi-squared tail bound: if `{X i}` is a mutually independent family of centered
Gaussian random variables on `(Ω, P)` with variance $v = 1 / m_0$ ($m_0 \ge 1$) and $S$ is a finite
index subset of cardinality $m_0$, then for every $0 \le \delta_d \le 1$,
$$\Pr\!\left(\left|\sum_{i \in S} X_i^2 - 1\right| \ge \delta_d\right)
  \le 2\exp\!\left(-\frac{m_0 \delta_d^2}{16}\right).$$ -/
theorem measureReal_abs_sum_sq_sub_one_ge_le {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ}
    (hindep : iIndepFun X P) {m₀ : ℕ} (hm₀ : 1 ≤ m₀) {v : ℝ≥0}
    (hv : (v : ℝ) = 1 / (m₀ : ℝ)) (hX : ∀ i, HasLaw (X i) (gaussianReal 0 v) P)
    {S : Finset ι} (hS : S.card = m₀) {δd : ℝ} (hδ0 : 0 ≤ δd) (hδ1 : δd ≤ 1) :
    P.real {ω | δd ≤ |∑ i ∈ S, X i ω ^ 2 - 1|} ≤
      2 * Real.exp (-((m₀ : ℝ) * δd ^ 2 / 16)) := by
  have hm₀_pos : (0 : ℝ) < (m₀ : ℝ) := Nat.cast_pos.mpr hm₀
  have hSne : S.Nonempty := Finset.card_pos.mp (hS ▸ hm₀)
  let _ : Nonempty S := hSne.to_subtype
  let Z : S → Ω → ℝ := fun i ω ↦ Real.sqrt (m₀ : ℝ) * X i.1 ω
  have hindZ : iIndepFun Z P :=
    (hindep.precomp Subtype.coe_injective).comp (fun _ u ↦ Real.sqrt (m₀ : ℝ) * u)
      (fun _ ↦ by fun_prop)
  have hZ_law : ∀ i : S, HasLaw (Z i) (gaussianReal 0 1) P := fun i ↦ by
    have hmul := gaussianReal_const_mul (hX i.1) (Real.sqrt (m₀ : ℝ))
    have hvar : NNReal.mk (Real.sqrt (m₀ : ℝ) ^ 2) (sq_nonneg _) * v = 1 := by
      apply NNReal.coe_injective
      push_cast
      rw [Real.sq_sqrt hm₀_pos.le, hv]
      exact mul_one_div_cancel hm₀_pos.ne'
    rw [mul_zero, hvar] at hmul
    exact hmul
  have hcard : (Fintype.card S : ℝ) = (m₀ : ℝ) := by rw [Fintype.card_coe, hS]
  have havg : ∀ ω : Ω, (∑ i : S, Z i ω ^ 2) / (Fintype.card S : ℝ) = ∑ i ∈ S, X i ω ^ 2 := by
    intro ω
    rw [hcard]
    have hterm : (∑ i : S, Z i ω ^ 2) = (m₀ : ℝ) * ∑ i ∈ S, X i ω ^ 2 := by
      dsimp only [Z]
      simp_rw [mul_pow, Real.sq_sqrt hm₀_pos.le, ← Finset.mul_sum]
      rw [← Finset.sum_coe_sort S (fun i ↦ X i ω ^ 2)]
    rw [hterm, mul_div_cancel_left₀ _ hm₀_pos.ne']
  have hup : P.real {ω | 1 + δd ≤ ∑ i ∈ S, X i ω ^ 2} ≤
      Real.exp (-((m₀ : ℝ) * δd ^ 2 / 16)) := by
    have hraw := hindZ.measureReal_sum_sq_gaussian_div_ge_le_exp hZ_law hδ0
    simp_rw [havg, hcard] at hraw
    refine hraw.trans (Real.exp_le_exp.mpr ?_)
    have hcube : δd ^ 3 ≤ δd ^ 2 := by
      simpa only [pow_succ, mul_one] using mul_le_mul_of_nonneg_left hδ1 (sq_nonneg δd)
    have hquad : δd ^ 2 / 16 ≤ (δd ^ 2 / 2 - δd ^ 3 / 3) / 2 := by
      rw [le_div_iff₀ (by norm_num)]
      have hsq0 : 0 ≤ δd ^ 2 := sq_nonneg δd
      linarith [hcube]
    rw [show -(m₀ : ℝ) * (δd ^ 2 / 2 - δd ^ 3 / 3) / 2 =
        -((m₀ : ℝ) * ((δd ^ 2 / 2 - δd ^ 3 / 3) / 2)) by ring,
      show -((m₀ : ℝ) * δd ^ 2 / 16) = -((m₀ : ℝ) * (δd ^ 2 / 16)) by ring, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left hquad hm₀_pos.le
  have hlo : P.real {ω | ∑ i ∈ S, X i ω ^ 2 ≤ 1 - δd} ≤
      Real.exp (-((m₀ : ℝ) * δd ^ 2 / 16)) := by
    rcases lt_or_eq_of_le hδ1 with hδ_lt | rfl
    · have hraw := hindZ.measureReal_sum_sq_gaussian_div_le_le_exp_sq hZ_law hδ0 hδ_lt
      simp_rw [havg, hcard] at hraw
      refine hraw.trans (Real.exp_le_exp.mpr ?_)
      have hsq : 0 ≤ (m₀ : ℝ) * δd ^ 2 := by positivity
      linarith
    · let u : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2)
      have hu_mem : ∀ k : ℕ, u k ∈ Ioo (0 : ℝ) 1 := fun k ↦ by
        have hk : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        have hpos : 0 < (k : ℝ) + 2 := by positivity
        have h1 : 1 / ((k : ℝ) + 2) ≤ 1 / 2 :=
          one_div_le_one_div_of_le (by norm_num) hk
        have h2 : 0 < 1 / ((k : ℝ) + 2) := one_div_pos.mpr hpos
        exact ⟨by dsimp only [u]; linarith, by dsimp only [u]; linarith⟩
      have hbound : ∀ k : ℕ,
          P.real {ω | ∑ i ∈ S, X i ω ^ 2 ≤ 1 - 1} ≤
            Real.exp (-((m₀ : ℝ) * (u k) ^ 2 / 4)) := fun k ↦ by
        have hsub : {ω | ∑ i ∈ S, X i ω ^ 2 ≤ 1 - 1} ⊆
            {ω | (∑ i : S, Z i ω ^ 2) / (m₀ : ℝ) ≤ 1 - u k} := fun ω hω ↦ by
          simp only [Set.mem_ofPred_eq] at hω ⊢
          rw [← hcard, havg ω]
          linarith [(hu_mem k).2]
        have hraw := hindZ.measureReal_sum_sq_gaussian_div_le_le_exp_sq hZ_law
          (hu_mem k).1.le (hu_mem k).2
        rw [hcard, show -(m₀ : ℝ) * (u k) ^ 2 / 4 = -((m₀ : ℝ) * (u k) ^ 2 / 4) by ring] at hraw
        exact (measureReal_mono hsub).trans hraw
      have hu_tend : Filter.Tendsto u Filter.atTop (𝓝 (1 : ℝ)) := by
        have hadd : Filter.Tendsto (fun k : ℕ ↦ (k : ℝ) + 2) Filter.atTop Filter.atTop :=
          Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds
        have hdiv : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) Filter.atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop hadd
        simpa [u] using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv
      have htend : Filter.Tendsto (fun k : ℕ ↦ Real.exp (-((m₀ : ℝ) * (u k) ^ 2 / 4)))
          Filter.atTop (𝓝 (Real.exp (-((m₀ : ℝ) * (1 : ℝ) ^ 2 / 4)))) :=
        ((Continuous.tendsto (by fun_prop : Continuous fun η : ℝ ↦
          Real.exp (-((m₀ : ℝ) * η ^ 2 / 4))) 1)).comp hu_tend
      have hlim : P.real {ω | ∑ i ∈ S, X i ω ^ 2 ≤ 1 - 1} ≤
          Real.exp (-((m₀ : ℝ) * (1 : ℝ) ^ 2 / 4)) :=
        ge_of_tendsto htend (Filter.Eventually.of_forall hbound)
      exact hlim.trans (Real.exp_le_exp.mpr (by linarith))
  have hunion : {ω | δd ≤ |∑ i ∈ S, X i ω ^ 2 - 1|} =
      {ω | 1 + δd ≤ ∑ i ∈ S, X i ω ^ 2} ∪ {ω | ∑ i ∈ S, X i ω ^ 2 ≤ 1 - δd} := by
    ext ω
    simp only [Set.mem_ofPred_eq, mem_union]
    rw [le_abs']
    constructor
    · rintro (h | h)
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    · rintro (h | h)
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
  rw [hunion]
  exact (measureReal_union_le _ _).trans ((add_le_add hup hlo).trans_eq (by ring))

/-- Column-diagonal Gram concentration for `sparseGaussianMatrix` under `gaussianMatrixMeasure`:
if column $j$ has $m_0 \ge 1$ active entries with variance $v = 1 / m_0$, then for every
$0 \le \delta_d \le 1$,
$$\Pr\!\left(\left|(\mathbf{\Phi}^\top \mathbf{\Phi})_{jj} - 1\right| \ge \delta_d\right)
  \le 2\exp\!\left(-\frac{m_0 \delta_d^2}{16}\right).$$ -/
theorem measureReal_sparseGaussian_gram_diag_sub_one_ge_le {m n : ℕ}
    (S : Fin n → Finset (Fin m)) {m₀ : ℕ} (hm₀ : 1 ≤ m₀) {v : ℝ≥0}
    (hv : (v : ℝ) = 1 / (m₀ : ℝ)) (j : Fin n) (hSj : (S j).card = m₀)
    {δd : ℝ} (hδ0 : 0 ≤ δd) (hδ1 : δd ≤ 1) :
    (gaussianMatrixMeasure m n v).real
        {G | δd ≤ |((sparseGaussianMatrix S G)ᵀ * sparseGaussianMatrix S G) j j - 1|} ≤
      2 * Real.exp (-((m₀ : ℝ) * δd ^ 2 / 16)) := by
  simp_rw [sparseGaussianMatrix_gram_diag]
  have hindep : iIndepFun (fun (i : Fin m) (G : Fin m → Fin n → ℝ) ↦ G i j)
      (gaussianMatrixMeasure m n v) :=
    (iIndepFun_coord_gaussianMatrixMeasure m n v).precomp
      (fun _ _ h ↦ (Prod.ext_iff.mp h).1 : Function.Injective fun i : Fin m ↦ (i, j))
  exact measureReal_abs_sum_sq_sub_one_ge_le hindep hm₀ hv
    (fun i ↦ hasLaw_coord_gaussianMatrixMeasure m n v i j) hSj hδ0 hδ1

end DiagonalConcentration

/-! ### 2. Off-diagonal Gaussian product concentration -/

section OffDiagonalConcentration

/-- The product $U \cdot V$ of two independent standard normal random variables satisfies
`ProbabilityTheory.HasTwoSidedSubGammaMGF` with variance factor $v = 1$ and scale $c = 1$. -/
theorem hasTwoSidedSubGammaMGF_mul_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {U V : Ω → ℝ} (hUV : IndepFun U V P)
    (hU : HasLaw U (gaussianReal 0 1) P) (hV : HasLaw V (gaussianReal 0 1) P) :
    HasTwoSidedSubGammaMGF (fun ω ↦ U ω * V ω) 1 1 P := by
  have hP : IsProbabilityMeasure P := ⟨by
    have huniv : U ⁻¹' Set.univ = (Set.univ : Set Ω) := rfl
    rw [← huniv, ← Measure.map_apply_of_aemeasurable hU.aemeasurable MeasurableSet.univ,
      hU.map_eq, measure_univ]⟩
  rw [hasTwoSidedSubGammaMGF_iff_abs]
  have hpt : ∀ lam u v : ℝ,
      Real.exp (lam * (u * v)) ≤
        Real.exp ((|lam| / 2) * u ^ 2) * Real.exp ((|lam| / 2) * v ^ 2) := by
    intro lam u v
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have habs : lam * (u * v) ≤ |lam| * (|u| * |v|) := by
      rw [← abs_mul]
      exact (le_abs_self _).trans_eq (by simp [abs_mul])
    have hamgm : 2 * (|u| * |v|) ≤ u ^ 2 + v ^ 2 := by
      nlinarith [sq_nonneg (|u| - |v|), sq_abs u, sq_abs v]
    nlinarith [abs_nonneg lam]
  have hint : ∀ lam : ℝ, ((1 : ℝ≥0) : ℝ) * |lam| < 1 →
      Integrable (fun ω ↦ Real.exp (lam * (U ω * V ω))) P := by
    intro lam hlam
    set r : ℝ := |lam|
    have hr1 : r < 1 := by simpa using hlam
    have hf_meas : Measurable fun u : ℝ ↦ Real.exp ((r / 2) * u ^ 2) := by fun_prop
    have hf_int0 : Integrable (fun u : ℝ ↦ Real.exp ((r / 2) * u ^ 2)) (gaussianReal 0 1) := by
      simpa using
        PaperLib.ProbabilityTheory.integrable_exp_quad_add_linear_gaussianReal
          (α := r / 2) (β := 0) (lam := 1) (by linarith)
    have hfU : Integrable (fun ω ↦ Real.exp ((r / 2) * U ω ^ 2)) P :=
      (integrable_map_measure hf_meas.aestronglyMeasurable hU.aemeasurable).mp
        (by rwa [hU.map_eq])
    have hfV : Integrable (fun ω ↦ Real.exp ((r / 2) * V ω ^ 2)) P :=
      (integrable_map_measure hf_meas.aestronglyMeasurable hV.aemeasurable).mp
        (by rwa [hV.map_eq])
    have hindExp : IndepFun (fun ω ↦ Real.exp ((r / 2) * U ω ^ 2))
        (fun ω ↦ Real.exp ((r / 2) * V ω ^ 2)) P :=
      hUV.comp hf_meas hf_meas
    have hprod : Integrable (fun ω ↦ Real.exp ((r / 2) * U ω ^ 2) *
        Real.exp ((r / 2) * V ω ^ 2)) P :=
      IndepFun.integrable_mul hindExp hfU hfV
    have hmeas : AEStronglyMeasurable (fun ω ↦ Real.exp (lam * (U ω * V ω))) P :=
      Real.continuous_exp.aestronglyMeasurable.comp_aemeasurable
        ((hU.aemeasurable.mul hV.aemeasurable).const_mul lam)
    refine hprod.mono' hmeas (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hpt lam (U ω) (V ω)
  refine ⟨hint, fun lam hlam ↦ ?_⟩
  set r : ℝ := |lam|
  have hr0 : 0 ≤ r := abs_nonneg lam
  have hr1 : r < 1 := by simpa using hlam
  let γ : Measure ℝ := gaussianReal 0 1
  have hmap : P.map (fun ω ↦ (U ω, V ω)) = γ.prod γ := by
    rw [hUV.map_prod_eq_prod_map_map hU.aemeasurable hV.aemeasurable, hU.map_eq, hV.map_eq]
  have hg_cont : Continuous fun p : ℝ × ℝ ↦ Real.exp (lam * (p.1 * p.2)) := by fun_prop
  have hg_int : Integrable (fun p : ℝ × ℝ ↦ Real.exp (lam * (p.1 * p.2))) (γ.prod γ) := by
    rw [← hmap]
    exact (integrable_map_measure hg_cont.aestronglyMeasurable
      (hU.aemeasurable.prodMk hV.aemeasurable)).mpr (hint lam hlam)
  have hmgf_eq : mgf (fun ω ↦ U ω * V ω) P lam = (1 - lam ^ 2) ^ (-1 / 2 : ℝ) := by
    rw [mgf, ← integral_map (hU.aemeasurable.prodMk hV.aemeasurable) hg_cont.aestronglyMeasurable,
      hmap, integral_prod _ hg_int]
    have hinner : ∀ u : ℝ, (∫ v : ℝ, Real.exp (lam * (u * v)) ∂γ) =
        Real.exp ((lam ^ 2 / 2) * u ^ 2) := fun u ↦ by
      have hid := PaperLib.ProbabilityTheory.integral_exp_quad_add_linear_gaussianReal
        (⟨aemeasurable_id, Measure.map_id⟩ : HasLaw id γ γ) (α := 0) (β := lam * u) (lam := 0)
        (by norm_num)
      have hfn : (fun v : ℝ ↦ Real.exp (lam * (u * v))) =
          fun v : ℝ ↦ Real.exp (0 * 0 * (id v) ^ 2 + lam * u * id v) := by
        ext v; simp only [id_eq]; congr 1; ring
      rw [hfn, hid]
      simp only [mul_zero, sub_zero, Real.one_rpow, one_mul]
      congr 1; ring
    simp_rw [hinner]
    have houter := PaperLib.ProbabilityTheory.integral_exp_quad_add_linear_gaussianReal
      (⟨aemeasurable_id, Measure.map_id⟩ : HasLaw id γ γ) (α := lam ^ 2 / 2) (β := 0) (lam := 1)
      (by nlinarith [sq_abs lam])
    have hfn2 : (fun u : ℝ ↦ Real.exp ((lam ^ 2 / 2) * u ^ 2)) =
        fun u : ℝ ↦ Real.exp (1 * (lam ^ 2 / 2) * (id u) ^ 2 + 0 * id u) := by
      ext u; simp only [id_eq]; congr 1; ring
    rw [hfn2, houter]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      Real.exp_zero, mul_one]
    congr 1; ring
  have h1lam : 0 < 1 - lam ^ 2 := by nlinarith [sq_abs lam]
  rw [hmgf_eq, Real.rpow_def_of_pos h1lam,
    show Real.log (1 - lam ^ 2) * (-1 / 2 : ℝ) = -(1 / 2 : ℝ) * Real.log (1 - r ^ 2) by
      rw [sq_abs]; ring]
  refine Real.exp_le_exp.mpr ?_
  have hlog : -Real.log (1 - r ^ 2) - r ^ 2 ≤ (r ^ 2) ^ 2 / (2 * (1 - r ^ 2)) :=
    Real.neg_log_one_sub_sub_le (sq_nonneg r) (by nlinarith)
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have h1r_add : 0 < 1 + r := by linarith
  have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
  have hlog_mul : (-Real.log (1 - r ^ 2) - r ^ 2) * (2 * (1 - r ^ 2)) ≤ (r ^ 2) ^ 2 :=
    (le_div_iff₀ (by positivity)).mp hlog
  have hstep1 : -(1 / 2 : ℝ) * Real.log (1 - r ^ 2) ≤
      r ^ 2 * (2 - r ^ 2) / (4 * (1 - r ^ 2)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hnum : r ^ 2 * (2 - r ^ 2) ≤ r ^ 2 * (2 * (1 + r)) := by
    nlinarith [sq_nonneg r]
  have hstep2 : r ^ 2 * (2 - r ^ 2) / (4 * (1 - r ^ 2)) ≤
      r ^ 2 * (2 * (1 + r)) / (4 * (1 - r ^ 2)) :=
    div_le_div_of_nonneg_right hnum (by positivity)
  have hstep3 : r ^ 2 * (2 * (1 + r)) / (4 * (1 - r ^ 2)) =
      ((1 : ℝ≥0) : ℝ) * lam ^ 2 / (2 * (1 - ((1 : ℝ≥0) : ℝ) * |lam|)) := by
    simp only [NNReal.coe_one, one_mul, show |lam| = r from rfl,
      show lam ^ 2 = r ^ 2 from (sq_abs lam).symm]
    field_simp [h1r.ne', h1r_add.ne', h1r2.ne']
    ring
  exact hstep1.trans (hstep2.trans_eq hstep3)

private lemma ae_eq_zero_of_hasLaw_dirac {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Ω → ℝ} (hW : HasLaw W (Measure.dirac 0) P) :
    W =ᵐ[P] 0 := by
  rw [Filter.EventuallyEq, ae_iff]
  have hset : {ω : Ω | ¬W ω = (0 : Ω → ℝ) ω} = W ⁻¹' ({(0 : ℝ)}ᶜ) := by
    ext ω
    simp
  rw [hset, ← Measure.map_apply_of_aemeasurable hW.aemeasurable (measurableSet_singleton 0).compl,
    hW.map_eq, Measure.dirac_apply' _ (measurableSet_singleton 0).compl]
  simp

private lemma hasTwoSidedSubGammaMGF_mul_gaussianReal_scaled {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {U V : Ω → ℝ} (hUV : IndepFun U V P) {σ : ℝ≥0}
    (hU : HasLaw U (gaussianReal 0 (σ ^ 2)) P) (hV : HasLaw V (gaussianReal 0 (σ ^ 2)) P) :
    HasTwoSidedSubGammaMGF (fun ω ↦ U ω * V ω) (σ ^ 4) (σ ^ 2) P := by
  rcases eq_or_ne σ 0 with rfl | hσ0
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      gaussianReal_zero_var] at hU hV ⊢
    have hU0 : U =ᵐ[P] 0 := ae_eq_zero_of_hasLaw_dirac hU
    have hV0 : V =ᵐ[P] 0 := ae_eq_zero_of_hasLaw_dirac hV
    exact HasTwoSidedSubGammaMGF.fun_zero.congr
      (hU0.mp (hV0.mono fun ω hVω hUω ↦ by simp [hUω, hVω]))
  · have hσ_pos : (0 : ℝ) < (σ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hσ0)
    let U₀ : Ω → ℝ := fun ω ↦ (σ : ℝ)⁻¹ * U ω
    let V₀ : Ω → ℝ := fun ω ↦ (σ : ℝ)⁻¹ * V ω
    have hU₀ : HasLaw U₀ (gaussianReal 0 1) P := by
      have hm := gaussianReal_const_mul hU (σ : ℝ)⁻¹
      have hv : NNReal.mk ((σ : ℝ)⁻¹ ^ 2) (sq_nonneg _) * σ ^ 2 = 1 := by
        apply NNReal.coe_injective
        push_cast
        rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hσ_pos.ne')]
      rwa [mul_zero, hv] at hm
    have hV₀ : HasLaw V₀ (gaussianReal 0 1) P := by
      have hm := gaussianReal_const_mul hV (σ : ℝ)⁻¹
      have hv : NNReal.mk ((σ : ℝ)⁻¹ ^ 2) (sq_nonneg _) * σ ^ 2 = 1 := by
        apply NNReal.coe_injective
        push_cast
        rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hσ_pos.ne')]
      rwa [mul_zero, hv] at hm
    have hUV₀ : IndepFun U₀ V₀ P :=
      hUV.comp (measurable_const_mul _) (measurable_const_mul _)
    have hscaled := (hasTwoSidedSubGammaMGF_mul_gaussianReal hUV₀ hU₀ hV₀).const_mul ((σ : ℝ) ^ 2)
    have hfn : (fun ω ↦ (σ : ℝ) ^ 2 * (U₀ ω * V₀ ω)) = fun ω ↦ U ω * V ω := by
      ext ω
      dsimp only [U₀, V₀]
      field_simp [hσ_pos.ne']
    have hv_eq : ‖(σ : ℝ) ^ 2‖₊ ^ 2 * (1 : ℝ≥0) = σ ^ 4 := by
      apply NNReal.coe_injective
      push_cast
      rw [Real.norm_of_nonneg (sq_nonneg (σ : ℝ))]
      ring
    have hc_eq : ‖(σ : ℝ) ^ 2‖₊ * (1 : ℝ≥0) = σ ^ 2 := by
      apply NNReal.coe_injective
      push_cast
      rw [Real.norm_of_nonneg (sq_nonneg (σ : ℝ))]
      ring
    rwa [hfn, hv_eq, hc_eq] at hscaled

private lemma hasTwoSidedSubGammaMGF_sum_mul_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (a : ℕ)
    {x y : Fin a → Ω → ℝ} {σ : ℝ≥0}
    (hindep : iIndepFun (Sum.elim x y) P)
    (hx : ∀ i, HasLaw (x i) (gaussianReal 0 (σ ^ 2)) P)
    (hy : ∀ i, HasLaw (y i) (gaussianReal 0 (σ ^ 2)) P) :
    HasTwoSidedSubGammaMGF (fun ω ↦ ∑ i : Fin a, x i ω * y i ω) (a • σ ^ 4) (σ ^ 2) P := by
  let μRow : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ gaussianReal (0 : ℝ) (σ ^ 2)
  let μMat : Measure (Fin a → Fin 2 → ℝ) := Measure.pi fun _ : Fin a ↦ μRow
  let pairEquiv : (i : Fin a) × Fin 2 ≃ Fin a ⊕ Fin a :=
    { toFun := fun ⟨i, b⟩ ↦ if b = 0 then Sum.inl i else Sum.inr i
      invFun := Sum.elim (fun i ↦ ⟨i, 0⟩) (fun i ↦ ⟨i, 1⟩)
      left_inv := fun ⟨i, b⟩ ↦ by fin_cases b <;> rfl
      right_inv := fun u ↦ by rcases u with i | i <;> rfl }
  have hflat : HasLaw (fun ω u ↦ Sum.elim x y u ω)
      (Measure.pi fun _ : Fin a ⊕ Fin a ↦ gaussianReal (0 : ℝ) (σ ^ 2)) P :=
    hindep.hasLaw_pi fun u ↦ match u with | Sum.inl i => hx i | Sum.inr i => hy i
  have hmp1 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) pairEquiv)
      (Measure.pi fun _ : (i : Fin a) × Fin 2 ↦ gaussianReal (0 : ℝ) (σ ^ 2))
      (Measure.pi fun _ : Fin a ⊕ Fin a ↦ gaussianReal (0 : ℝ) (σ ^ 2)) :=
    measurePreserving_piCongrLeft (fun _ : Fin a ⊕ Fin a ↦ gaussianReal (0 : ℝ) (σ ^ 2)) pairEquiv
  have hmp2 : MeasurePreserving (MeasurableEquiv.piCurry fun (_ : Fin a) (_ : Fin 2) ↦ ℝ)
      (Measure.pi fun _ : (i : Fin a) × Fin 2 ↦ gaussianReal (0 : ℝ) (σ ^ 2)) μMat :=
    TauCeti.measurePreserving_piCurry fun (_ : Fin a) (_ : Fin 2) ↦ gaussianReal (0 : ℝ) (σ ^ 2)
  let F : Ω → (Fin a → Fin 2 → ℝ) := fun ω i b ↦ if b = 0 then x i ω else y i ω
  have hF_eq : F = (MeasurableEquiv.piCurry fun (_ : Fin a) (_ : Fin 2) ↦ ℝ) ∘
      (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) pairEquiv).symm ∘
      (fun ω u ↦ Sum.elim x y u ω) := by
    ext ω i b
    fin_cases b <;> rfl
  have hF_law : HasLaw F μMat P := by
    rw [hF_eq]
    exact hmp2.hasLaw.comp (hmp1.symm.hasLaw.comp hflat)
  let g : (Fin 2 → ℝ) → ℝ := fun r ↦ r 0 * r 1
  have hg_meas : Measurable g := (measurable_pi_apply 0).mul (measurable_pi_apply 1)
  have hindZ : iIndepFun (fun i ω ↦ x i ω * y i ω) P := by
    have hindMat : iIndepFun (fun (i : Fin a) (M : Fin a → Fin 2 → ℝ) ↦ g (M i)) μMat :=
      iIndepFun_pi (X := fun _ ↦ g) fun _ ↦ hg_meas.aemeasurable
    have hfun : (fun i ω ↦ x i ω * y i ω) = fun i ω ↦ g (F ω i) := by
      ext i ω
      simp [g, F]
    rw [hfun, iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S B hB
    have hmeas_i : ∀ i ∈ S, Measurable fun M : Fin a → Fin 2 → ℝ ↦ g (M i) := fun i _ ↦
      hg_meas.comp (measurable_pi_apply i)
    have hE_meas : MeasurableSet (⋂ i ∈ S, (fun M : Fin a → Fin 2 → ℝ ↦ g (M i)) ⁻¹' B i) :=
      MeasurableSet.biInter S.countable_toSet fun i hi ↦ hmeas_i i hi (hB i hi)
    have hpre : F ⁻¹' (⋂ i ∈ S, (fun M : Fin a → Fin 2 → ℝ ↦ g (M i)) ⁻¹' B i) =
        ⋂ i ∈ S, (fun ω ↦ g (F ω i)) ⁻¹' B i := by
      ext ω; simp
    rw [← hpre, ← Measure.map_apply_of_aemeasurable hF_law.aemeasurable hE_meas, hF_law.map_eq,
      iIndepFun_iff_measure_inter_preimage_eq_mul.mp hindMat S hB]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hsingle : F ⁻¹' ((fun M : Fin a → Fin 2 → ℝ ↦ g (M i)) ⁻¹' B i) =
        (fun ω ↦ g (F ω i)) ⁻¹' B i := by
      ext ω; simp
    rw [← hsingle, ← Measure.map_apply_of_aemeasurable hF_law.aemeasurable
      (hmeas_i i hi (hB i hi)), hF_law.map_eq]
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin a)),
      HasTwoSidedSubGammaMGF (fun ω ↦ x i ω * y i ω) (σ ^ 4) (σ ^ 2) P := fun i _ ↦
    hasTwoSidedSubGammaMGF_mul_gaussianReal_scaled
      (hindep.indepFun Sum.inl_ne_inr) (hx i) (hy i)
  have hsum := HasTwoSidedSubGammaMGF.sum_of_iIndepFun hindZ hterm
  have hv_eq : (∑ _i ∈ (Finset.univ : Finset (Fin a)), σ ^ 4) = a • σ ^ 4 := by
    simp [Finset.sum_const, nsmul_eq_mul]
  have hc_le : (Finset.univ : Finset (Fin a)).sup (fun _ ↦ σ ^ 2) ≤ σ ^ 2 :=
    Finset.sup_le fun _ _ ↦ le_rfl
  rw [hv_eq] at hsum
  exact hsum.mono le_rfl hc_le

/-- Sub-Gamma inner-product tail bound for two mutually independent sequences
$\{x_i\}_{i=1}^{m_0}$ and $\{y_i\}_{i=1}^{m_0}$ of i.i.d. centered Gaussian random variables with
variance $\sigma^2 > 0$: for every $t \ge 0$,
$$\Pr\!\left(\left|\sum_{i=1}^{m_0} x_i y_i\right| \ge t\right)
  \le 2\exp\!\left(-\frac{t^2}{4\sigma^2(m_0 \sigma^2 + t/2)}\right).$$ -/
theorem measureReal_abs_sum_mul_gaussianReal_ge_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m₀ : ℕ} (hm₀ : 1 ≤ m₀)
    {x y : Fin m₀ → Ω → ℝ} {σ : ℝ≥0} (hσ : 0 < σ)
    (hindep : iIndepFun (Sum.elim x y) P)
    (hx : ∀ i, HasLaw (x i) (gaussianReal 0 (σ ^ 2)) P)
    (hy : ∀ i, HasLaw (y i) (gaussianReal 0 (σ ^ 2)) P)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |∑ i : Fin m₀, x i ω * y i ω|} ≤
      2 * Real.exp (-t ^ 2 / (4 * (σ : ℝ) ^ 2 * ((m₀ : ℝ) * (σ : ℝ) ^ 2 + t / 2))) := by
  have hsg := hasTwoSidedSubGammaMGF_sum_mul_gaussianReal m₀ hindep hx hy
  refine (hsg.measureReal_abs_ge_le ht).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    zero_le_two)
  have hσ_pos : (0 : ℝ) < (σ : ℝ) := hσ
  have hm₀_pos : (0 : ℝ) < (m₀ : ℝ) := Nat.cast_pos.mpr hm₀
  have hnum : 0 ≤ t ^ 2 := sq_nonneg t
  have hden1 : 0 < 2 * (((m₀ • σ ^ 4 : ℝ≥0) : ℝ) + ((σ ^ 2 : ℝ≥0) : ℝ) * t) := by
    push_cast
    rw [nsmul_eq_mul]
    positivity
  have hden2 : 2 * (((m₀ • σ ^ 4 : ℝ≥0) : ℝ) + ((σ ^ 2 : ℝ≥0) : ℝ) * t) ≤
      4 * (σ : ℝ) ^ 2 * ((m₀ : ℝ) * (σ : ℝ) ^ 2 + t / 2) := by
    push_cast
    rw [nsmul_eq_mul]
    have hextra : 0 ≤ 2 * (m₀ : ℝ) * (σ : ℝ) ^ 4 := by positivity
    linarith
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left hnum hden1 hden2

/-- Sparse Gaussian inner-product tail bound: for two independent sparse Gaussian vectors
$\{x_i\}_{i=1}^n$ and $\{y_i\}_{i=1}^n$ supported on index sets
$S_x, S_y \subseteq \mathrm{Fin}\,n$ with $|S_x| \le m_0$ ($m_0 \ge 1$) whose active entries are
i.i.d. $\mathcal{N}(0, 1/m_0)$, for every $t \ge 0$,
$$\Pr\!\left(\left|\sum_{i=1}^n x_i y_i\right| \ge t\right)
  \le 2\exp\!\left(-\frac{m_0 t^2}{4 + 2t}\right).$$ -/
theorem measureReal_abs_sum_mul_sparseGaussian_ge_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n m₀ : ℕ} (hm₀ : 1 ≤ m₀)
    {Sx Sy : Finset (Fin n)} (hSx : Sx.card ≤ m₀)
    {x y : Fin n → Ω → ℝ} {v : ℝ≥0} (hv : (v : ℝ) = 1 / (m₀ : ℝ))
    (hindep : iIndepFun (Sum.elim x y) P)
    (hx : ∀ i ∈ Sx, HasLaw (x i) (gaussianReal 0 v) P)
    (hy : ∀ i ∈ Sy, HasLaw (y i) (gaussianReal 0 v) P)
    (hx0 : ∀ i ∉ Sx, x i = 0) (hy0 : ∀ i ∉ Sy, y i = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |∑ i : Fin n, x i ω * y i ω|} ≤
      2 * Real.exp (-((m₀ : ℝ) * t ^ 2 / (4 + 2 * t))) := by
  classical
  let A : Finset (Fin n) := Sx ∩ Sy
  have hsum : ∀ ω : Ω, (∑ i : Fin n, x i ω * y i ω) = ∑ i ∈ A, x i ω * y i ω := by
    intro ω
    symm
    refine Finset.sum_subset (Finset.subset_univ A) fun i _ hiA ↦ ?_
    rw [Finset.mem_inter, not_and_or] at hiA
    rcases hiA with hiSx | hiSy
    · rw [hx0 i hiSx, Pi.zero_apply, zero_mul]
    · rw [hy0 i hiSy, Pi.zero_apply, mul_zero]
  simp_rw [hsum]
  rcases A.eq_empty_or_nonempty with hemp | hAne
  · rw [hemp]
    simp only [Finset.sum_empty, abs_zero]
    rcases ht.eq_or_lt with rfl | ht_pos
    · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
        zero_div, neg_zero, Real.exp_zero, mul_one]
      exact measureReal_le_one.trans (by norm_num)
    · have hemp_set : {ω : Ω | t ≤ (0 : ℝ)} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
        exact ht_pos
      rw [hemp_set, measureReal_empty]
      positivity
  · set a : ℕ := A.card
    have ha_le : a ≤ m₀ := (Finset.card_le_card Finset.inter_subset_left).trans hSx
    let e : Fin a ≃ A := (Finset.equivFin A).symm
    let σ : ℝ≥0 := NNReal.sqrt v
    have hσ2 : σ ^ 2 = v := NNReal.sq_sqrt v
    let x' : Fin a → Ω → ℝ := fun k ↦ x (e k).1
    let y' : Fin a → Ω → ℝ := fun k ↦ y (e k).1
    have hinj : Function.Injective (Sum.map (fun k : Fin a ↦ (e k).1) (fun k : Fin a ↦ (e k).1)) :=
      Sum.map_injective.mpr ⟨Subtype.coe_injective.comp e.injective,
        Subtype.coe_injective.comp e.injective⟩
    have hind' : iIndepFun (Sum.elim x' y') P := by
      convert hindep.precomp hinj using 1
      ext u ω
      rcases u with k | k <;> rfl
    have hx' : ∀ k, HasLaw (x' k) (gaussianReal 0 (σ ^ 2)) P := fun k ↦ by
      rw [hσ2]
      exact hx (e k).1 (Finset.inter_subset_left (e k).2)
    have hy' : ∀ k, HasLaw (y' k) (gaussianReal 0 (σ ^ 2)) P := fun k ↦ by
      rw [hσ2]
      exact hy (e k).1 (Finset.inter_subset_right (e k).2)
    have hsg := hasTwoSidedSubGammaMGF_sum_mul_gaussianReal a hind' hx' hy'
    have hsum_eq : ∀ ω : Ω, (∑ i ∈ A, x i ω * y i ω) = ∑ k : Fin a, x' k ω * y' k ω := by
      intro ω
      rw [← Finset.sum_coe_sort A]
      exact (Equiv.sum_comp e fun i : A ↦ x i.1 ω * y i.1 ω).symm
    simp_rw [hsum_eq]
    refine (hsg.measureReal_abs_ge_le ht).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
    have hm₀_pos : (0 : ℝ) < (m₀ : ℝ) := Nat.cast_pos.mpr hm₀
    have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hAne)
    have hv_coe : ((σ ^ 2 : ℝ≥0) : ℝ) = 1 / (m₀ : ℝ) := by rw [hσ2, hv]
    have hσ_sq : (σ : ℝ) ^ 2 = 1 / (m₀ : ℝ) := by simpa using hv_coe
    have hv4_coe : ((a • σ ^ 4 : ℝ≥0) : ℝ) = (a : ℝ) / (m₀ : ℝ) ^ 2 := by
      push_cast
      rw [nsmul_eq_mul, show (σ : ℝ) ^ 4 = ((σ : ℝ) ^ 2) ^ 2 by ring, hσ_sq]
      ring
    rw [hv4_coe, hv_coe]
    have hden1 : 0 < 2 * ((a : ℝ) / (m₀ : ℝ) ^ 2 + (1 / (m₀ : ℝ)) * t) := by positivity
    have hden2 : 2 * ((a : ℝ) / (m₀ : ℝ) ^ 2 + (1 / (m₀ : ℝ)) * t) ≤
        (4 + 2 * t) / (m₀ : ℝ) := by
      have ha_le' : (a : ℝ) ≤ (m₀ : ℝ) := Nat.cast_le.mpr ha_le
      have hdiv : (a : ℝ) / (m₀ : ℝ) ≤ 1 := (div_le_one hm₀_pos).mpr ha_le'
      rw [show 2 * ((a : ℝ) / (m₀ : ℝ) ^ 2 + (1 / (m₀ : ℝ)) * t) =
          (2 * ((a : ℝ) / (m₀ : ℝ)) + 2 * t) / (m₀ : ℝ) by ring]
      exact div_le_div_of_nonneg_right (by linarith) hm₀_pos.le
    have hrew : -((m₀ : ℝ) * t ^ 2 / (4 + 2 * t)) = -(t ^ 2 / ((4 + 2 * t) / (m₀ : ℝ))) := by
      field_simp [hm₀_pos.ne']
    rw [neg_div, hrew, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg t) hden1 hden2

/-- Off-diagonal Gram concentration for `sparseGaussianMatrix` under `gaussianMatrixMeasure`:
if columns $j_1 \ne j_2$ satisfy $|S(j_1)| \le m_0$ ($m_0 \ge 1$) with active-entry variance
$v = 1 / m_0$, then for every $t \ge 0$,
$$\Pr\!\left(\left|(\mathbf{\Phi}^\top \mathbf{\Phi})_{j_1 j_2}\right| \ge t\right)
  \le 2\exp\!\left(-\frac{m_0 t^2}{4 + 2t}\right).$$ -/
theorem measureReal_sparseGaussian_gram_offDiag_ge_le {m n : ℕ}
    (S : Fin n → Finset (Fin m)) {m₀ : ℕ} (hm₀ : 1 ≤ m₀) {v : ℝ≥0}
    (hv : (v : ℝ) = 1 / (m₀ : ℝ)) {j₁ j₂ : Fin n} (hj : j₁ ≠ j₂)
    (hSj₁ : (S j₁).card ≤ m₀) {t : ℝ} (ht : 0 ≤ t) :
    (gaussianMatrixMeasure m n v).real
        {G | t ≤ |((sparseGaussianMatrix S G)ᵀ * sparseGaussianMatrix S G) j₁ j₂|} ≤
      2 * Real.exp (-((m₀ : ℝ) * t ^ 2 / (4 + 2 * t))) := by
  classical
  simp_rw [sparseGaussianMatrix_gram_offDiag]
  let x : Fin m → (Fin m → Fin n → ℝ) → ℝ := fun i G ↦ if i ∈ S j₁ then G i j₁ else 0
  let y : Fin m → (Fin m → Fin n → ℝ) → ℝ := fun i G ↦ if i ∈ S j₂ then G i j₂ else 0
  have hsum : ∀ G : Fin m → Fin n → ℝ,
      (∑ i ∈ S j₁ ∩ S j₂, G i j₁ * G i j₂) = ∑ i : Fin m, x i G * y i G := by
    intro G
    have hterm : (fun i : Fin m ↦ x i G * y i G) =
        fun i : Fin m ↦ if i ∈ S j₁ ∩ S j₂ then G i j₁ * G i j₂ else 0 := by
      ext i
      simp only [x, y, Finset.mem_inter]
      split_ifs <;> simp_all
    rw [hterm, Finset.sum_ite_mem, Finset.univ_inter]
  simp_rw [hsum]
  let emb : Fin m ⊕ Fin m ↪ Fin m × Fin n :=
    { toFun := Sum.elim (fun i ↦ (i, j₁)) (fun i ↦ (i, j₂))
      inj' := fun u₁ u₂ h ↦ by
        rcases u₁ with i₁ | i₁ <;> rcases u₂ with i₂ | i₂
        · exact congrArg Sum.inl (Prod.ext_iff.mp h |>.1)
        · exact absurd (Prod.ext_iff.mp h |>.2) hj
        · exact absurd (Prod.ext_iff.mp h |>.2).symm hj
        · exact congrArg Sum.inr (Prod.ext_iff.mp h |>.1) }
  have hindCoord : iIndepFun (Sum.elim (fun (i : Fin m) (G : Fin m → Fin n → ℝ) ↦ G i j₁)
      (fun (i : Fin m) (G : Fin m → Fin n → ℝ) ↦ G i j₂)) (gaussianMatrixMeasure m n v) := by
    convert (iIndepFun_coord_gaussianMatrixMeasure m n v).precomp emb.injective using 1
    ext u G
    rcases u with i | i <;> rfl
  let g : Fin m ⊕ Fin m → ℝ → ℝ :=
    Sum.elim (fun i r ↦ if i ∈ S j₁ then r else 0) (fun i r ↦ if i ∈ S j₂ then r else 0)
  have hg_meas : ∀ u : Fin m ⊕ Fin m, Measurable (g u) := fun u ↦ by
    rcases u with i | i
    · change Measurable fun r : ℝ ↦ if i ∈ S j₁ then r else 0
      split_ifs <;> fun_prop
    · change Measurable fun r : ℝ ↦ if i ∈ S j₂ then r else 0
      split_ifs <;> fun_prop
  have hindXY : iIndepFun (Sum.elim x y) (gaussianMatrixMeasure m n v) := by
    have hc := hindCoord.comp g hg_meas
    convert hc using 1
    ext u G
    rcases u with i | i <;> simp [g, x, y]
  have hx : ∀ i ∈ S j₁, HasLaw (x i) (gaussianReal 0 v) (gaussianMatrixMeasure m n v) :=
    fun i hi ↦ by simpa [x, hi] using hasLaw_coord_gaussianMatrixMeasure m n v i j₁
  have hy : ∀ i ∈ S j₂, HasLaw (y i) (gaussianReal 0 v) (gaussianMatrixMeasure m n v) :=
    fun i hi ↦ by simpa [y, hi] using hasLaw_coord_gaussianMatrixMeasure m n v i j₂
  have hx0 : ∀ i ∉ S j₁, x i = 0 := fun i hi ↦ by ext G; simp [x, hi]
  have hy0 : ∀ i ∉ S j₂, y i = 0 := fun i hi ↦ by ext G; simp [y, hi]
  exact measureReal_abs_sum_mul_sparseGaussian_ge_le hm₀ hSj₁ hv hindXY hx hy hx0 hy0 ht

end OffDiagonalConcentration

end Papers.arxiv_2106_00509
