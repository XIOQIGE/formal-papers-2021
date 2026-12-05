module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Cruz-Uribe, Michael Penrod, Scott
   Rodney, "Poincaré Inequalities and Neumann Problems for the Variable Exponent Setting",
   arXiv:2108.09514v1, https://arxiv.org/abs/2108.09514. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_09514.NeumannToPoincare
public import Papers.arxiv_2108_09514.PoincareToNeumann

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Equivalence of Variable-Exponent Poincaré and Neumann Properties (`Theorem \ref{main-result}`)

Formalizes the main equivalence theorem (`Theorem \ref{main-result}`, `main.tex:445–451`) of
Cruz-Uribe, Penrod, and Rodney (`arXiv:2108.09514v1`) together with intended-domain
variable-exponent witnesses verifying joint non-vacuity and non-triviality of both properties:
* `poincare_iff_neumann`: equivalence of `HasPoincareProperty` (`Definition \ref{PC-prop}`) and
  `HasNeumannProperty` (`Definition \ref{N-prop}`) on bounded open domains `E ⊆ ℝ^n` for variable
  exponents `1 < p_- ≤ p_+ < ∞`, weights `v ∈ L^{p(\cdot)}(E)` (`v ≥ 0` a.e., `∫_E v ≠ 0`), and
  measurable positive semi-definite matrix fields `Q` with `√‖Q‖ ∈ L^{p(\cdot)}(E)`.
* `variableExponent_neumann_witness_unitInterval`: genuine variable-exponent (`p_- < p_+`),
  nonconstant-weight, nonconstant-matrix witness on `E = (0, 1) ⊆ ℝ¹` satisfying all hypotheses of
  `poincare_iff_neumann` and proving both `HasPoincareProperty` and `HasNeumannProperty` hold.
* `degenerateMatrix_hypotheses_witness_unitSquare`: rank-1 degenerate PSD matrix witness
  `Q(x) = diag(1 + x₀, 0)` (`det Q(x) = 0`, `Q(x) ≠ 0`) on `E = (0, 1)² ⊆ ℝ²` with variable
  exponent `p_- < p_+`, verifying all standing hypotheses of `poincare_iff_neumann` and proving
  both `¬ HasPoincareProperty` and `¬ HasNeumannProperty`.

## Source correspondence
* `main.tex` (`arXiv:2108.09514v1`), Theorem 1.6
  (`\label{main-result}`, lines 445–451).

## Formalization Notes
None.
-/

public section

open MeasureTheory Set Filter ENNReal MeasureTheory.VariableLebesgue
open scoped InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2108_09514

/-- **Main Theorem (`Theorem \ref{main-result}`, `main.tex:445–451`)**:
for an admissible variable exponent `p(\cdot)` on a bounded open set `E ⊆ ℝ^n` with
`1 < p_- ≤ p_+ < ∞`, a nonnegative weight `v ∈ L^{p(\cdot)}(E)` with `∫_E v ≠ 0`, and a measurable
positive semi-definite matrix field `Q` with `√‖Q‖ ∈ L^{p(\cdot)}(E)`, the pair `(v, Q)` has the
Poincaré property of order `p(\cdot)` on `E` if and only if `(v, Q)` has the `p(\cdot)`-Neumann
property on `E`. -/
theorem poincare_iff_neumann {n : ℕ} {p : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {E : Set (EuclideanSpace ℝ (Fin n))} {v : EuclideanSpace ℝ (Fin n) → ℝ}
    {Q : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} [Fact (IsDomExponent E p)]
    (hEo : IsOpen E) (hEb : Bornology.IsBounded E)
    (hQ_meas : AEMeasurable Q (volume.restrict E))
    (hQ_psd : ∀ᵐ x ∂(volume.restrict E), (Q x).PosSemidef)
    (hv : MemDomVarLp p E v) (hv_nonneg : ∀ᵐ x ∂(volume.restrict E), 0 ≤ v x)
    (hv_ne : ∫ x in E, v x ≠ 0) (hγ : MemDomVarLp p E (fun x ↦ Real.sqrt ‖Q x‖))
    (hinf : 1 < domEssInf p E) (hsup : domEssSup p E < ⊤) :
    HasPoincareProperty hEo hEb hQ_meas hQ_psd hv hγ ↔
      HasNeumannProperty hEo hEb hQ_meas hQ_psd hv hγ :=
  ⟨poincare_implies_neumann hEo hEb hQ_meas hQ_psd hv hv_nonneg hv_ne hγ hinf hsup,
   neumann_implies_poincare hEo hEb hQ_meas hQ_psd hv hv_nonneg hv_ne hγ hinf hsup⟩

section Witnesses

private lemma norm_sq_cfc_sqrt_toEuclideanLin {m : ℕ} {Qx : Matrix (Fin m) (Fin m) ℝ}
    (hQx : Qx.PosSemidef) (ξ : EuclideanSpace ℝ (Fin m)) :
    ‖(CFC.sqrt Qx).toEuclideanLin ξ‖ ^ 2 = ⟪ξ, Qx.toEuclideanLin ξ⟫_ℝ := by
  simpa only [TauCeti.PDE.inner_pLaplaceVec_self one_lt_two, Real.rpow_two, sub_self,
    Real.rpow_zero, one_mul] using inner_pLaplaceVec_cfc_sqrt_eq_quadratic hQx 2 ξ ξ

private def openBox {m : ℕ} (a b : Fin m → ℝ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {x | ∀ i, x i ∈ Set.Ioo (a i) (b i)}

private lemma isOpen_openBox {m : ℕ} (a b : Fin m → ℝ) : IsOpen (openBox a b) := by
  rw [show openBox a b = ⋂ i : Fin m, (fun x : EuclideanSpace ℝ (Fin m) ↦ x i) ⁻¹'
    Set.Ioo (a i) (b i) by ext x; simp [openBox]]
  exact isOpen_iInter_of_finite fun i ↦
    isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i)

private lemma volume_openBox {m : ℕ} (a b : Fin m → ℝ) :
    volume (openBox a b) = ∏ i : Fin m, ENNReal.ofReal (b i - a i) := by
  let e : (Fin m → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin m) := MeasurableEquiv.toLp 2 (Fin m → ℝ)
  have hmp : MeasurePreserving e volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin m)).symm
  have hpre : e ⁻¹' openBox a b = Set.pi Set.univ fun i ↦ Set.Ioo (a i) (b i) := by
    ext x; simp [openBox, e]
  rw [← hmp.measure_preimage (isOpen_openBox a b).measurableSet.nullMeasurableSet, hpre,
    Real.volume_pi_Ioo]

private lemma neZero_restrict_openBox {m : ℕ} {a b : Fin m → ℝ} (hab : ∀ i, a i < b i) :
    NeZero (volume.restrict (openBox a b)) :=
  ⟨fun h0 ↦ by
    have hv0 : volume (openBox a b) = 0 := by rw [← Measure.restrict_apply_univ, h0]; rfl
    rw [volume_openBox, Finset.prod_eq_zero_iff] at hv0
    obtain ⟨i, _, hi0⟩ := hv0
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr (hab i))).ne' hi0⟩

private lemma exists_mem_openBox_of_ae {m : ℕ} {a b : Fin m → ℝ}
    {E : Set (EuclideanSpace ℝ (Fin m))} (hab : ∀ i, a i < b i) (hsub : openBox a b ⊆ E)
    {P : EuclideanSpace ℝ (Fin m) → Prop} (hP : ∀ᵐ x ∂(volume.restrict E), P x) :
    ∃ x ∈ openBox a b, P x := by
  have : NeZero (volume.restrict (openBox a b)) := neZero_restrict_openBox hab
  exact ((ae_restrict_mem (μ := volume) (isOpen_openBox a b).measurableSet).and
    (hP.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl)))).exists

private lemma isConnected_openBox {m : ℕ} {a b : Fin m → ℝ} (hab : ∀ i, a i < b i) :
    IsConnected (openBox a b) := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm
  have himg : openBox a b = e '' (Set.pi Set.univ fun i ↦ Set.Ioo (a i) (b i)) := by
    ext x
    exact ⟨fun hx ↦ ⟨fun i ↦ x i, fun i _ ↦ hx i, by ext i; rfl⟩,
      by rintro ⟨y, hy, rfl⟩ i; exact hy i trivial⟩
  rw [himg]
  exact (isConnected_univ_pi.mpr fun i ↦ isConnected_Ioo (hab i)).image e e.continuous.continuousOn

private lemma memDomVarLp_of_ae_bound {m : ℕ} {p : EuclideanSpace ℝ (Fin m) → ℝ≥0∞}
    {E : Set (EuclideanSpace ℝ (Fin m))} (hp : IsDomExponent E p) (hEb : Bornology.IsBounded E)
    {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf : AEStronglyMeasurable f (volume.restrict E))
    {M : ℝ} (hM : 0 ≤ M) (hbd : ∀ᵐ x ∂(volume.restrict E), |f x| ≤ M) :
    MemDomVarLp p E f := by
  simpa only [mul_one] using
    WeightedVarLp.memDomVarLp_mul_of_ae_bound hp (memDomVarLp_const_one hp hEb) hf hM hbd

private lemma weightedVarLp_sub_const_eq_ofFun {m : ℕ} {p : EuclideanSpace ℝ (Fin m) → ℝ≥0∞}
    {E : Set (EuclideanSpace ℝ (Fin m))} [Fact (IsDomExponent E p)]
    (hEo : IsOpen E) (hEb : Bornology.IsBounded E) {v : EuclideanSpace ℝ (Fin m) → ℝ}
    (hv : MemDomVarLp p E v) {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf : IsC1Closure E f) (c : ℝ) :
    WeightedVarLp.ofFun f (memDomVarLp_c1_mul_weight hEo hEb hv hf) -
        c • WeightedVarLp.constOne hv =
      WeightedVarLp.ofFun (fun x ↦ f x - c)
        (memDomVarLp_c1_mul_weight hEo hEb hv (hf.sub (isC1Closure_const E c))) := by
  have hc_m := memDomVarLp_c1_mul_weight (p := p) hEo hEb hv (isC1Closure_const E c)
  have h1 : WeightedVarLp.constOne hv =
      WeightedVarLp.ofFun (fun _ ↦ (1 : ℝ)) (by simpa only [one_mul] using hv) := rfl
  have hc : c • WeightedVarLp.constOne hv = WeightedVarLp.ofFun (fun _ ↦ c) hc_m := by
    rw [h1, ← WeightedVarLp.ofFun_smul c _ (by simpa only [mul_one] using hc_m)]
    congr 1; ext x; exact mul_one c
  rw [hc, ← WeightedVarLp.ofFun_sub]

private lemma unitCube_varExp_props (m : ℕ) :
    let E := openBox (fun _ : Fin (m + 1) ↦ (0 : ℝ)) (fun _ ↦ 1)
    let p : EuclideanSpace ℝ (Fin (m + 1)) → ℝ≥0∞ :=
      fun x ↦ ENNReal.ofReal (2 + max 0 (min 1 (x 0)))
    let v : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun x ↦ 1 + x 0
    IsOpen E ∧ Bornology.IsBounded E ∧ IsConnected E ∧ volume E = 1 ∧
      IsDomExponent E p ∧ 1 < domEssInf p E ∧ domEssInf p E < domEssSup p E ∧
      domEssSup p E < ⊤ ∧ (∀ x ∈ E, p x = ENNReal.ofReal (2 + x 0)) ∧
      MemDomVarLp p E v ∧ (∀ᵐ x ∂(volume.restrict E), 0 ≤ v x) ∧ 0 < ∫ x in E, v x := by
  intro E p v
  have hEo : IsOpen E := isOpen_openBox _ _
  have hEb : Bornology.IsBounded E := by
    let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m + 1) ↦ ℝ)).symm
    refine ((isCompact_univ_pi fun _ ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).image
      e.continuous).isBounded.subset fun x hx ↦
      ⟨fun i ↦ x i, fun i _ ↦ Set.Ioo_subset_Icc_self (hx i), by ext i; rfl⟩
  have hvol : volume E = 1 := by rw [volume_openBox]; simp
  have hcoord0 : Continuous fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ x 0 :=
    PiLp.continuous_apply 2 (fun _ : Fin (m + 1) ↦ ℝ) 0
  have hp_cont : Continuous p := ENNReal.continuous_ofReal.comp
    (continuous_const.add (continuous_const.max (continuous_const.min hcoord0)))
  have hp_on_E : ∀ x ∈ E, p x = ENNReal.ofReal (2 + x 0) := fun x hx ↦ by
    dsimp only [p]; rw [min_eq_right (hx 0).2.le, max_eq_right (hx 0).1.le]
  have hp_bds : ∀ x, ENNReal.ofReal 2 ≤ p x ∧ p x ≤ ENNReal.ofReal 3 := fun x ↦
    ⟨ENNReal.ofReal_le_ofReal (by linarith [le_max_left (0 : ℝ) (min 1 (x 0))]),
      ENNReal.ofReal_le_ofReal (by linarith [max_le zero_le_one (min_le_left 1 (x 0))])⟩
  have hp_exp : IsDomExponent E p := ⟨hp_cont.measurable.aemeasurable,
    ae_of_all _ fun x ↦ (ENNReal.one_le_ofReal.mpr (by norm_num)).trans (hp_bds x).1⟩
  have hinf : 1 < domEssInf p E := (ENNReal.one_lt_ofReal.mpr one_lt_two).trans_le
    (le_essInf_of_ae_le (ENNReal.ofReal 2) (ae_of_all _ fun x ↦ (hp_bds x).1))
  have hsup : domEssSup p E < ⊤ :=
    (essSup_le_of_ae_le (ENNReal.ofReal 3) (ae_of_all _ fun x ↦ (hp_bds x).2)).trans_lt
      ENNReal.ofReal_lt_top
  have hinf_lt_sup : domEssInf p E < domEssSup p E := by
    let b_low : Fin (m + 1) → ℝ := Function.update (fun _ ↦ (1 : ℝ)) 0 (1 / 4)
    let a_high : Fin (m + 1) → ℝ := Function.update (fun _ ↦ (0 : ℝ)) 0 (3 / 4)
    have hlow_sub : openBox (fun _ ↦ 0) b_low ⊆ E := fun x hx i ↦ by
      rcases eq_or_ne i 0 with rfl | hi
      · have h0 := hx 0; simp only [b_low, Function.update_self] at h0
        exact ⟨h0.1, h0.2.trans (by norm_num)⟩
      · simpa [b_low, Function.update_of_ne hi] using hx i
    have hhigh_sub : openBox a_high (fun _ ↦ 1) ⊆ E := fun x hx i ↦ by
      rcases eq_or_ne i 0 with rfl | hi
      · have h0 := hx 0; simp only [a_high, Function.update_self] at h0
        exact ⟨(by norm_num : (0 : ℝ) < 3 / 4).trans h0.1, h0.2⟩
      · simpa [a_high, Function.update_of_ne hi] using hx i
    obtain ⟨x₁, hx₁A, hx₁p⟩ := exists_mem_openBox_of_ae
      (fun i ↦ by rcases eq_or_ne i 0 with rfl | hi <;> simp [b_low, *]) hlow_sub
      (ae_essInf_le (f := p))
    obtain ⟨x₂, hx₂A, hx₂p⟩ := exists_mem_openBox_of_ae
      (fun i ↦ by rcases eq_or_ne i 0 with rfl | hi <;> simp [a_high, *]; norm_num) hhigh_sub
      (ENNReal.ae_le_essSup p)
    have hx₁0 : x₁ 0 < 1 / 4 := by simpa [b_low] using (hx₁A 0).2
    have hx₂0 : 3 / 4 < x₂ 0 := by simpa [a_high] using (hx₂A 0).1
    have hinf_le : domEssInf p E ≤ ENNReal.ofReal (9 / 4) :=
      hx₁p.trans ((hp_on_E x₁ (hlow_sub hx₁A)).le.trans (ENNReal.ofReal_le_ofReal (by linarith)))
    have hsup_ge : ENNReal.ofReal (11 / 4) ≤ domEssSup p E :=
      ((ENNReal.ofReal_le_ofReal (by linarith)).trans
        (hp_on_E x₂ (hhigh_sub hx₂A)).symm.le).trans hx₂p
    exact (hinf_le.trans_lt (ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr
      (by norm_num))).trans_le hsup_ge
  have hv_mem : MemDomVarLp p E v := memDomVarLp_of_ae_bound hp_exp hEb
    (continuous_const.add hcoord0).aestronglyMeasurable (M := 2) (by norm_num)
    ((ae_restrict_mem hEo.measurableSet).mono fun x hx ↦ by
      rw [abs_of_nonneg (by dsimp only [v]; linarith [(hx 0).1])]
      dsimp only [v]; linarith [(hx 0).2])
  have hv_nonneg : ∀ᵐ x ∂(volume.restrict E), 0 ≤ v x :=
    (ae_restrict_mem hEo.measurableSet).mono fun x hx ↦ by dsimp only [v]; linarith [(hx 0).1]
  have hv_pos : 0 < ∫ x in E, v x := by
    have h1_int := integrableOn_of_memDomVarLp hp_exp hEb (memDomVarLp_const_one hp_exp hEb)
    have h1_eq : ∫ _ in E, (1 : ℝ) = 1 := by rw [setIntegral_const, Measure.real_def, hvol]; simp
    have hle := integral_mono_ae h1_int (integrableOn_of_memDomVarLp hp_exp hEb hv_mem)
      ((ae_restrict_mem hEo.measurableSet).mono fun x hx ↦ by dsimp only [v]; linarith [(hx 0).1])
    linarith
  exact ⟨hEo, hEb, isConnected_openBox fun _ ↦ zero_lt_one, hvol, hp_exp, hinf, hinf_lt_sup, hsup,
    hp_on_E, hv_mem, hv_nonneg, hv_pos⟩

private def unitVec1D : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ 1)

private noncomputable def unitIntervalMeasEquiv : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) :=
  (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))

private lemma setIntegral_unitInterval_eq_Ioo (G : EuclideanSpace ℝ (Fin 1) → ℝ) :
    (∫ x in {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Ioo (0 : ℝ) 1}, G x) =
      ∫ t in Set.Ioo (0 : ℝ) 1, G (t • unitVec1D) := by
  have hmp : MeasurePreserving unitIntervalMeasEquiv volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).symm.comp
      ((volume_preserving_funUnique (Fin 1) ℝ).symm _)
  have hpre : unitIntervalMeasEquiv ⁻¹'
      {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Ioo (0 : ℝ) 1} = Set.Ioo (0 : ℝ) 1 := by
    ext t; simp [unitIntervalMeasEquiv]
  have hpt : ∀ t : ℝ, unitIntervalMeasEquiv t = t • unitVec1D := fun t ↦ by
    ext i; fin_cases i; simp [unitIntervalMeasEquiv, unitVec1D]
  rw [← hpre, ← hmp.setIntegral_preimage_emb unitIntervalMeasEquiv.measurableEmbedding G _]
  congr 1; ext t; rw [hpt]

private lemma abs_sub_le_integral_norm_gradient_unitInterval
    {E : Set (EuclideanSpace ℝ (Fin 1))}
    (hE : E = {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Ioo (0 : ℝ) 1})
    {f : EuclideanSpace ℝ (Fin 1) → ℝ} (hf : IsC1Closure E f) :
    ∀ x ∈ E, ∀ y ∈ E, |f x - f y| ≤ ∫ z in E, ‖gradient f z‖ := by
  subst hE
  have he₀_norm : ‖unitVec1D‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [unitVec1D]
  have hγ_cont : Continuous (fun t : ℝ ↦ t • unitVec1D) := continuous_id.smul continuous_const
  have hγ_mem_closure : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      t • unitVec1D ∈ closure {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Ioo (0 : ℝ) 1} := by
    intro t ht
    rw [← closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)] at ht
    have himg : (fun s : ℝ ↦ s • unitVec1D) '' Set.Ioo (0 : ℝ) 1 ⊆
        {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Ioo (0 : ℝ) 1} := by
      rintro _ ⟨s, hs, rfl⟩; simpa [unitVec1D] using hs
    exact closure_mono himg (image_closure_subset_closure_image hγ_cont ⟨t, ht, rfl⟩)
  rcases hf with ⟨U, hU, hsubU, hdU⟩
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) unitVec1D
  let F : ℝ → ℝ := fun t ↦ f (t • unitVec1D)
  let F' : ℝ → ℝ := fun t ↦ ⟪gradient f (t • unitVec1D), unitVec1D⟫_ℝ
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt F (F' t) t := fun t ht ↦ by
    have hLt : L t = t • unitVec1D := by simp [L]
    have hdiff : DifferentiableAt ℝ f (L t) := hLt ▸
      (hdU.contDiffAt (hU.mem_nhds (hsubU (hγ_mem_closure t ht)))).differentiableAt (by decide)
    have hcomp := (hdiff.hasFDerivAt.comp t L.hasFDerivAt).hasDerivAt
    rwa [show f ∘ L = F by ext s; simp [F, L],
      show ((fderiv ℝ f (L t)).comp L) 1 = F' t by
        simp [L, F', gradient, InnerProductSpace.toDual_symm_apply]] at hcomp
  have hgrad_cont : ContinuousOn (fun t : ℝ ↦ gradient f (t • unitVec1D)) (Set.Icc (0 : ℝ) 1) :=
    (IsC1Closure.continuousOn_gradient_closure ⟨U, hU, hsubU, hdU⟩).comp
      hγ_cont.continuousOn hγ_mem_closure
  have hF'_cont : ContinuousOn F' (Set.Icc (0 : ℝ) 1) :=
    continuous_inner.comp_continuousOn (hgrad_cont.prodMk continuousOn_const)
  have hnorm_cont : ContinuousOn (fun t : ℝ ↦ ‖gradient f (t • unitVec1D)‖) (Set.Icc (0 : ℝ) 1) :=
    continuous_norm.comp_continuousOn hgrad_cont
  have hnorm_int_Ioo :=
    (hnorm_cont.integrableOn_compact isCompact_Icc (μ := volume)).mono_set Set.Ioo_subset_Icc_self
  have hstep : ∀ {a b : ℝ}, a ∈ Set.Ioo (0 : ℝ) 1 → b ∈ Set.Ioo (0 : ℝ) 1 → a ≤ b →
      |F b - F a| ≤ ∫ z in {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Ioo (0 : ℝ) 1},
        ‖gradient f z‖ := by
    intro a b ha hb hab
    have hsub_uIcc : Set.uIcc a b ⊆ Set.Icc (0 : ℝ) 1 := by
      rw [Set.uIcc_of_le hab]; exact fun t ht ↦ ⟨ha.1.le.trans ht.1, ht.2.trans hb.2.le⟩
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ hderiv t (hsub_uIcc ht)) (hF'_cont.mono hsub_uIcc).intervalIntegrable
    have hpt_bd : ∀ t, ‖F' t‖ ≤ ‖gradient f (t • unitVec1D)‖ := fun t ↦
      (Real.norm_eq_abs _).trans_le ((abs_real_inner_le_norm _ _).trans_eq
        (by rw [he₀_norm, mul_one]))
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le hab
      (ae_of_all _ fun t _ ↦ hpt_bd t)
      ((hnorm_cont.mono hsub_uIcc).intervalIntegrable (μ := volume))
    rw [hftc, Real.norm_eq_abs, intervalIntegral.integral_of_le hab] at hint_le
    exact hint_le.trans <| (setIntegral_mono_set hnorm_int_Ioo (ae_of_all _ fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun t (ht : t ∈ Set.Ioc a b) ↦ ⟨ha.1.trans ht.1, ht.2.trans_lt hb.2⟩
        )).trans_eq (setIntegral_unitInterval_eq_Ioo (fun z ↦ ‖gradient f z‖)).symm
  intro x hx y hy
  have h_eq : ∀ z : EuclideanSpace ℝ (Fin 1), (z 0) • unitVec1D = z := fun z ↦ by
    ext i; fin_cases i; simp [unitVec1D]
  rw [← congrArg f (h_eq x), ← congrArg f (h_eq y)]
  rcases le_total (y 0) (x 0) with hyx | hxy
  · exact hstep hy hx hyx
  · rw [abs_sub_comm]; exact hstep hx hy hxy

/-- **Intended-domain variable-exponent witness (`Witness A`)**:
on the unit interval `E = (0, 1) ⊆ ℝ¹` with genuinely variable exponent `p(x) = 2 + x₀`
(`domEssInf p E < domEssSup p E`), nonconstant positive weight `v(x) = 1 + x₀`, and nonconstant
matrix field `Q(x) = (1 + x₀) I₁`, all hypotheses of `poincare_iff_neumann` hold simultaneously,
and both `HasPoincareProperty` and `HasNeumannProperty` hold. -/
theorem variableExponent_neumann_witness_unitInterval :
    let E : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Ioo (0 : ℝ) 1}
    let p : EuclideanSpace ℝ (Fin 1) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (2 + max 0 (min 1 (x 0)))
    let v : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ 1 + x 0
    let Q : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ := fun x ↦ (1 + x 0) • 1
    ∃ (hEo : IsOpen E) (hEb : Bornology.IsBounded E) (_ : IsConnected E)
      (hp : IsDomExponent E p) (_ : 1 < domEssInf p E)
      (_ : domEssInf p E < domEssSup p E) (_ : domEssSup p E < ⊤)
      (hv : MemDomVarLp p E v) (_ : ∀ᵐ x ∂(volume.restrict E), 0 ≤ v x)
      (_ : ∫ x in E, v x ≠ 0) (hQ_meas : AEMeasurable Q (volume.restrict E))
      (hQ_psd : ∀ᵐ x ∂(volume.restrict E), (Q x).PosSemidef)
      (hγ : MemDomVarLp p E (fun x ↦ Real.sqrt ‖Q x‖)),
      (∀ x ∈ E, p x = ENNReal.ofReal (2 + x 0)) ∧
      HasPoincareProperty (p := p) (hp := ⟨hp⟩) hEo hEb hQ_meas hQ_psd hv hγ ∧
      HasNeumannProperty (p := p) (hp := ⟨hp⟩) hEo hEb hQ_meas hQ_psd hv hγ := by
  intro E p v Q
  have hE_eq : E = openBox (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ 1) := by
    ext x; simp [E, openBox, Fin.forall_fin_one]
  obtain ⟨hEo', hEb', hEc', _, hp', hinf', hlt', hsup', hpE', hv', hv_nn', hv_pos'⟩ :=
    unitCube_varExp_props 0
  rw [← hE_eq] at hEo' hEb' hEc' hp' hinf' hlt' hsup' hpE' hv' hv_nn' hv_pos'
  have : Fact (IsDomExponent E p) := ⟨hp'⟩
  have hQ_cont : Continuous Q :=
    (continuous_const.add (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)).smul continuous_const
  have hQ_meas : AEMeasurable Q (volume.restrict E) := hQ_cont.measurable.aemeasurable
  have hQ_psd_pt : ∀ x ∈ E, (Q x).PosSemidef := fun x hx ↦
    Matrix.PosSemidef.one.smul (by linarith [hx.1])
  have hQ_psd : ∀ᵐ x ∂(volume.restrict E), (Q x).PosSemidef :=
    (ae_restrict_mem hEo'.measurableSet).mono hQ_psd_pt
  have hγ : MemDomVarLp p E (fun x ↦ Real.sqrt ‖Q x‖) := memDomVarLp_of_ae_bound hp' hEb'
    (Continuous.sqrt (Continuous.norm hQ_cont)).aestronglyMeasurable
    (M := Real.sqrt (2 * ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖)) (Real.sqrt_nonneg _)
    ((ae_restrict_mem hEo'.measurableSet).mono fun x hx ↦ by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      refine Real.sqrt_le_sqrt ?_; dsimp only [Q]
      rw [norm_smul, Real.norm_of_nonneg (by linarith [hx.1])]
      exact mul_le_mul_of_nonneg_right (by linarith [hx.2]) (norm_nonneg _))
  have hv_pos : 0 < ∫ y in E, v y := hv_pos'
  have hv_ne : ∫ x in E, v x ≠ 0 := hv_pos.ne'
  have hPC : HasPoincareProperty hEo' hEb' hQ_meas hQ_psd hv' hγ := by
    let K1 := (domLpNorm (ennConj ∘ p) E (fun _ ↦ (1 : ℝ))).toReal
    let Kv := (domLpNorm p E v).toReal
    let C₀ : ℝ := 4 * Kv * K1 + 1
    refine ⟨C₀, by dsimp only [C₀]; positivity, fun f hf ↦ ?_⟩
    intro fW gQ; set c : ℝ := weightedAvg E v fW; set I_g : ℝ := ∫ z in E, ‖gradient f z‖
    have hI_g_nn : 0 ≤ I_g := integral_nonneg fun _ ↦ norm_nonneg _
    have hosc := abs_sub_le_integral_norm_gradient_unitInterval rfl hf
    have hf_mem := memDomVarLp_c1_mul_weight (p := p) hEo' hEb' hv' hf
    have hfv_int := integrableOn_of_memDomVarLp hp' hEb' hf_mem
    have hv_int := integrableOn_of_memDomVarLp hp' hEb' hv'
    have hpt_avg : ∀ x ∈ E, |f x - c| ≤ I_g := fun x hx ↦ by
      have hdiff_eq : f x - c = (∫ y in E, v y)⁻¹ * ∫ y in E, (f x - f y) * v y := by
        have hsub_int : (∫ y in E, (f x - f y) * v y) =
            f x * (∫ y in E, v y) - ∫ y in E, f y * v y := by
          rw [funext fun _ ↦ sub_mul _ _ _, integral_sub (hv_int.const_mul (f x)) hfv_int,
            integral_const_mul]
        rw [show c = (∫ y in E, v y)⁻¹ * ∫ y in E, f y * v y from weightedAvg_ofFun f hf_mem,
          hsub_int]
        field_simp [hv_ne]
      rw [hdiff_eq, abs_mul, abs_of_pos (inv_pos.mpr hv_pos)]
      have hint_bd : |∫ y in E, (f x - f y) * v y| ≤ I_g * ∫ y in E, v y :=
        (Real.norm_eq_abs _).symm.le.trans <|
          (norm_integral_le_of_norm_le (hv_int.const_mul I_g)
            ((ae_restrict_mem hEo'.measurableSet).mono fun y hy ↦ by
              have hvy : 0 ≤ v y := by change 0 ≤ 1 + y 0; linarith [hy.1]
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hvy]
              exact mul_le_mul_of_nonneg_right (hosc x hx y hy) hvy)).trans_eq
            (integral_const_mul I_g v)
      exact (mul_le_mul_of_nonneg_left hint_bd (inv_nonneg.mpr hv_pos.le)).trans_eq
        (by field_simp [hv_ne])
    have hnorm_lhs : ‖fW - c • WeightedVarLp.constOne hv'‖ ≤ Kv * I_g := by
      rw [weightedVarLp_sub_const_eq_ofFun hEo' hEb' hv' hf c, WeightedVarLp.norm_ofFun]
      have hdom_le : domLpNorm p E (fun x ↦ (f x - c) * v x) ≤ domLpNorm p E (I_g • v) :=
        domLpNormENNReal_mono_ae ((ae_restrict_mem hEo'.measurableSet).mono fun x hx ↦ by
          have hvx : 0 ≤ v x := by dsimp only [v]; linarith [hx.1]
          rw [abs_mul, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hI_g_nn,
            abs_of_nonneg hvx]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hpt_avg x hx) hvx))
      rw [domLpNorm_smul hp' I_g v, abs_of_nonneg hI_g_nn] at hdom_le
      have hreal := ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hv'.2).ne hdom_le
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hI_g_nn, mul_comm] at hreal
    have hIg_le : I_g ≤ 4 * K1 * ‖gQ‖ := by
      have hg_mem := memDomVarLp_cfc_sqrt_gradient (p := p) hEo' hEb' hQ_meas hQ_psd hγ hf
      have hsqrt_ae := MatrixWeightedVarLp.toSqrtAEEqFun_ofFun (p := p) hQ_psd (gradient f) hg_mem
      have hgrad_int : IntegrableOn (fun z ↦ ‖gradient f z‖) E volume :=
        (continuous_norm.comp_continuousOn hf.continuousOn_gradient_closure).integrableOn_compact
          hEb'.isCompact_closure |>.mono_set subset_closure
      have h1_conj := memDomVarLp_const_one hp'.ennConj hEb'
      have hsqrt_mem : MemDomVarLp p E (fun z ↦ ‖gQ.toSqrtAEEqFun z‖) :=
        ⟨gQ.toSqrtAEEqFun.aestronglyMeasurable.norm, gQ.domLpNorm_lt_top⟩
      have hpt_le : (fun z ↦ ‖gradient f z‖) ≤ᵐ[volume.restrict E]
          fun z ↦ ‖gQ.toSqrtAEEqFun z‖ * 1 := by
        filter_upwards [ae_restrict_mem hEo'.measurableSet, hsqrt_ae] with z hz hsz
        rw [mul_one, hsz]
        have hsq := norm_sq_cfc_sqrt_toEuclideanLin (hQ_psd_pt z hz) (gradient f z)
        have hQ_lin : (Q z).toEuclideanLin (gradient f z) = (1 + z 0) • gradient f z := by
          ext i; fin_cases i; simp [Q, Matrix.toEuclideanLin]
        rw [hQ_lin, real_inner_smul_right, real_inner_self_eq_norm_sq] at hsq
        exact (abs_le_of_sq_le_sq' (by rw [hsq]; nlinarith [hz.1, sq_nonneg ‖gradient f z‖])
          (norm_nonneg _)).2
      exact (integral_mono_ae hgrad_int (integrable_mul_of_memDomVarLp hp' hsqrt_mem h1_conj)
        hpt_le).trans <| (abs_of_nonneg (integral_nonneg fun _ ↦
          mul_nonneg (norm_nonneg _) zero_le_one)).symm.le.trans <|
          (abs_integral_mul_le_domLpNorm hp' hsqrt_mem h1_conj).trans_eq
            (by dsimp only [K1]; rw [← gQ.norm_def]; ring)
    exact hnorm_lhs.trans <| (mul_le_mul_of_nonneg_left hIg_le ENNReal.toReal_nonneg).trans
      (by dsimp only [C₀]; nlinarith [norm_nonneg gQ])
  exact ⟨hEo', hEb', hEc', hp', hinf', hlt', hsup', hv', hv_nn', hv_ne, hQ_meas, hQ_psd, hγ, hpE',
    hPC, (poincare_iff_neumann hEo' hEb' hQ_meas hQ_psd hv' hv_nn' hv_ne hγ hinf' hsup').mp hPC⟩

/-- **Degenerate rank-1 matrix witness (`Witness B`)**:
on the unit square `E = (0, 1)² ⊆ ℝ²` with genuinely variable exponent `p(x) = 2 + x₀`
(`domEssInf p E < domEssSup p E`), nonconstant positive weight `v(x) = 1 + x₀`, and rank-1
degenerate PSD matrix field `Q(x) = diag(1 + x₀, 0)` (`det Q(x) = 0`, `Q(x) ≠ 0`), all standing
hypotheses of `poincare_iff_neumann` hold simultaneously, and both `¬ HasPoincareProperty` and
`¬ HasNeumannProperty` hold. -/
theorem degenerateMatrix_hypotheses_witness_unitSquare :
    let E : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | x 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ x 1 ∈ Set.Ioo (0 : ℝ) 1}
    let p : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (2 + max 0 (min 1 (x 0)))
    let v : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 1 + x 0
    let Q : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
      fun x ↦ Matrix.diagonal ![1 + x 0, 0]
    ∃ (hEo : IsOpen E) (hEb : Bornology.IsBounded E) (_ : IsConnected E)
      (hp : IsDomExponent E p) (_ : 1 < domEssInf p E)
      (_ : domEssInf p E < domEssSup p E) (_ : domEssSup p E < ⊤)
      (hv : MemDomVarLp p E v) (_ : ∀ᵐ x ∂(volume.restrict E), 0 ≤ v x)
      (_ : ∫ x in E, v x ≠ 0) (hQ_meas : AEMeasurable Q (volume.restrict E))
      (hQ_psd : ∀ᵐ x ∂(volume.restrict E), (Q x).PosSemidef)
      (hγ : MemDomVarLp p E (fun x ↦ Real.sqrt ‖Q x‖)),
      (∀ x ∈ E, p x = ENNReal.ofReal (2 + x 0) ∧ (Q x).det = 0 ∧ Q x ≠ 0) ∧
      (HasPoincareProperty (p := p) (hp := ⟨hp⟩) hEo hEb hQ_meas hQ_psd hv hγ ↔
        HasNeumannProperty (p := p) (hp := ⟨hp⟩) hEo hEb hQ_meas hQ_psd hv hγ) ∧
      ¬ HasPoincareProperty (p := p) (hp := ⟨hp⟩) hEo hEb hQ_meas hQ_psd hv hγ ∧
      ¬ HasNeumannProperty (p := p) (hp := ⟨hp⟩) hEo hEb hQ_meas hQ_psd hv hγ := by
  intro E p v Q
  have hE_eq : E = openBox (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ 1) := by
    ext x; simp [E, openBox, Fin.forall_fin_two]
  obtain ⟨hEo', hEb', hEc', _, hp', hinf', hlt', hsup', hpE', hv', hv_nn', hv_pos'⟩ :=
    unitCube_varExp_props 1
  rw [← hE_eq] at hEo' hEb' hEc' hp' hinf' hlt' hsup' hpE' hv' hv_nn' hv_pos'
  have : Fact (IsDomExponent E p) := ⟨hp'⟩
  have hQ_smul : Q = fun x ↦ (1 + x 0) • Matrix.diagonal ![(1 : ℝ), 0] := by
    ext x i j; fin_cases i <;> fin_cases j <;> simp [Q]
  have hQ_cont : Continuous Q := hQ_smul ▸
    (continuous_const.add (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).smul continuous_const
  have hQ_meas : AEMeasurable Q (volume.restrict E) := hQ_cont.measurable.aemeasurable
  have hQ_psd_pt : ∀ x ∈ E, (Q x).PosSemidef := fun x hx ↦ by
    rw [Matrix.posSemidef_diagonal_iff]; intro i; fin_cases i
    · dsimp; linarith [hx.1.1]
    · exact le_rfl
  have hQ_psd : ∀ᵐ x ∂(volume.restrict E), (Q x).PosSemidef :=
    (ae_restrict_mem hEo'.measurableSet).mono hQ_psd_pt
  have hγ : MemDomVarLp p E (fun x ↦ Real.sqrt ‖Q x‖) := memDomVarLp_of_ae_bound hp' hEb'
    (Continuous.sqrt (Continuous.norm hQ_cont)).aestronglyMeasurable
    (M := Real.sqrt (2 * ‖Matrix.diagonal ![(1 : ℝ), 0]‖)) (Real.sqrt_nonneg _)
    ((ae_restrict_mem hEo'.measurableSet).mono fun x hx ↦ by
      rw [abs_of_nonneg (Real.sqrt_nonneg _), hQ_smul]; refine Real.sqrt_le_sqrt ?_
      rw [norm_smul, Real.norm_of_nonneg (by linarith [hx.1.1])]
      exact mul_le_mul_of_nonneg_right (by linarith [hx.1.2]) (norm_nonneg _))
  have hv_ne : ∫ x in E, v x ≠ 0 := hv_pos'.ne'
  have hQ_deg : ∀ x ∈ E, p x = ENNReal.ofReal (2 + x 0) ∧ (Q x).det = 0 ∧ Q x ≠ 0 :=
    fun x hx ↦ ⟨hpE' x hx, by simp [Q, Matrix.det_diagonal, Fin.prod_univ_two], fun h0 ↦ by
      have h00 : Q x 0 0 = 0 := by rw [h0]; rfl
      simp only [Q, Matrix.diagonal_apply_eq, Matrix.cons_val_zero] at h00
      linarith [hx.1.1]⟩
  have hiff := poincare_iff_neumann hEo' hEb' hQ_meas hQ_psd hv' hv_nn' hv_ne hγ hinf' hsup'
  have hnot_PC : ¬ HasPoincareProperty hEo' hEb' hQ_meas hQ_psd hv' hγ := by
    rintro ⟨C₀, _, hPC_ineq⟩
    let L₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := L₁
    let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), 1]
    have hf : IsC1Closure E f := ⟨Set.univ, isOpen_univ, Set.subset_univ _, L₁.contDiff.contDiffOn⟩
    have hgrad_f : ∀ x, gradient f x = e₁ := fun x ↦ by
      have hfderiv : HasFDerivAt f L₁ x := L₁.hasFDerivAt
      have hgrad_dual : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) e₁ = L₁ := by
        ext y; simp [InnerProductSpace.toDual_apply_apply, L₁, PiLp.inner_apply, Fin.sum_univ_two,
          e₁]
      rw [← hgrad_dual, ← hasGradientAt_iff_hasFDerivAt] at hfderiv
      exact hfderiv.gradient
    have hbd := hPC_ineq f hf; dsimp only at hbd
    let fW := WeightedVarLp.ofFun (p := p) (v := v) (E := E) f
      (memDomVarLp_c1_mul_weight hEo' hEb' hv' hf)
    let gQ := MatrixWeightedVarLp.ofFun (p := p) hQ_psd (gradient f)
      (memDomVarLp_cfc_sqrt_gradient hEo' hEb' hQ_meas hQ_psd hγ hf)
    have hgQ_zero : ‖gQ‖ = 0 := by
      have hdom0 : domLpNorm p E (fun x ↦ ‖gQ.toSqrtAEEqFun x‖) = 0 := by
        rw [domLpNorm_eq_zero_iff hp' gQ.toSqrtAEEqFun.aestronglyMeasurable.norm]
        filter_upwards [ae_restrict_mem hEo'.measurableSet,
          MatrixWeightedVarLp.toSqrtAEEqFun_ofFun (p := p) hQ_psd (gradient f)
            (memDomVarLp_cfc_sqrt_gradient hEo' hEb' hQ_meas hQ_psd hγ hf)] with x hx hsz
        rw [Pi.zero_apply, hsz, hgrad_f x, ← sq_eq_zero_iff,
          norm_sq_cfc_sqrt_toEuclideanLin (hQ_psd_pt x hx)]
        have hQ_e1 : (Q x).toEuclideanLin e₁ = 0 := by
          ext i; fin_cases i <;>
            simp [Q, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
              Fin.sum_univ_two, e₁]
        rw [hQ_e1, inner_zero_right]
      change (domLpNorm p E (fun x ↦ ‖gQ.toSqrtAEEqFun x‖)).toReal = 0
      rw [hdom0, ENNReal.toReal_zero]
    set c := weightedAvg E v fW
    have hsub_mem := memDomVarLp_c1_mul_weight (p := p) hEo' hEb' hv'
      (hf.sub (isC1Closure_const E c))
    rw [hgQ_zero, mul_zero, weightedVarLp_sub_const_eq_ofFun hEo' hEb' hv' hf c,
      WeightedVarLp.norm_ofFun] at hbd
    have hae_zero : (fun x ↦ (f x - c) * v x) =ᵐ[volume.restrict E] 0 :=
      (domLpNorm_eq_zero_iff hp' hsub_mem.1).mp <|
        (ENNReal.toReal_eq_zero_iff _).mp (le_antisymm hbd ENNReal.toReal_nonneg) |>.resolve_right
          hsub_mem.2.ne
    have hB₁_sub : openBox ![0, 0] ![1, 1 / 4] ⊆ E := fun x hx ↦ by
      have h0 := hx 0; have h1 := hx 1; simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at *
      exact ⟨h0, h1.1, h1.2.trans (by norm_num)⟩
    have hB₂_sub : openBox ![0, 3 / 4] ![1, 1] ⊆ E := fun x hx ↦ by
      have h0 := hx 0; have h1 := hx 1; simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at *
      exact ⟨h0, (by norm_num : (0 : ℝ) < 3 / 4).trans h1.1, h1.2⟩
    obtain ⟨x₁, hx₁B, hx₁0⟩ := exists_mem_openBox_of_ae (fun i ↦ by fin_cases i <;> norm_num)
      hB₁_sub hae_zero
    obtain ⟨x₂, hx₂B, hx₂0⟩ := exists_mem_openBox_of_ae (fun i ↦ by fin_cases i <;> norm_num)
      hB₂_sub hae_zero
    have hc₁ : x₁ 1 = c := sub_eq_zero.mp
      ((mul_eq_zero.mp hx₁0).resolve_right (by dsimp only [v]; linarith [(hB₁_sub hx₁B).1.1]))
    have hc₂ : x₂ 1 = c := sub_eq_zero.mp
      ((mul_eq_zero.mp hx₂0).resolve_right (by dsimp only [v]; linarith [(hB₂_sub hx₂B).1.1]))
    have hx₁_lt : x₁ 1 < 1 / 4 := by simpa [Matrix.cons_val_one] using (hx₁B 1).2
    have hx₂_gt : 3 / 4 < x₂ 1 := by simpa [Matrix.cons_val_one] using (hx₂B 1).1
    linarith
  exact ⟨hEo', hEb', hEc', hp', hinf', hlt', hsup', hv', hv_nn', hv_ne, hQ_meas, hQ_psd, hγ,
    hQ_deg, hiff, hnot_PC, mt hiff.mpr hnot_PC⟩

end Witnesses

end Papers.arxiv_2108_09514
