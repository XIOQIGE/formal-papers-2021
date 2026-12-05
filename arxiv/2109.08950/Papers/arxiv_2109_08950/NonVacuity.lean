module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arzu Ahmadova, Nazim I. Mahmudov, "Picard
   approximation of a singular backward stochastic nonlinear Volterra integral equation",
   arXiv:2109.08950, https://arxiv.org/abs/2109.08950. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_08950.Defs
public import TauCeti.Analysis.Normed.Lp.Basic
public import PaperLib.Probability.VariationalSPDE.CylindricalWiener
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Non-Vacuity and Boundary Witnesses for Singular BSVIE Formalization

This module establishes intended-domain joint non-vacuity and negative boundary checks for
`Papers.arxiv_2109_08950.Defs` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Infinite-dimensional separable real Hilbert space (`lp (fun _ : ℕ ↦ ℝ) 2`) and scalar
   real witnesses**: proofs that `lp (fun _ : ℕ ↦ ℝ) 2` is separable and not finite-dimensional,
   plus explicit nontrivial realizations of `IsTraceClassWienerBasis` on
   `lp (fun _ : ℕ ↦ ℝ) 2`, on `ℝ` (`Q = id ℝ ℝ`), and on arbitrary `[Nontrivial U]`.
2. **Joint non-vacuity of all assumptions, solutions, and Picard iterations**: explicit
   simultaneous witnesses for `IsLinearBSVIEAdmissible`, `IsCaratheodoryBSVIECoeffs`,
   `AssumptionH1`, `AssumptionH11`, `AssumptionH3`, `IsInSpaceM` (`xSupSqNorm > 0`),
   `IsLinearBSVIEMildSolution`, `IsNonlinearBSVIEMildSolution`, and `IsPicardSequence` on
   `lp (fun _ : ℕ ↦ ℝ) 2`, on arbitrary `[Nontrivial H]`, and on `ℝ`.
3. **Joint non-vacuity of refutation hypotheses**: simultaneous witness with `∃ k₀, 0 < eig k₀`
   on `lp (fun _ : ℕ ↦ ℝ) 2` covering all standing hypotheses used in the linear and
   nonlinear singular BSVIE refutations.
4. **Negative boundary checks**: failure of `AssumptionH11` when $c$ is too large, failure of
   `IsInSpaceM` for discontinuous indicator paths, and failure of `IsTraceClassWienerBasis`
   for $\mathcal{Q} = \mathrm{id}$ on `lp (fun _ : ℕ ↦ ℝ) 2`.
-/

public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2109_08950

/-! ### Infinite-dimensionality, separability, and trace-class Wiener basis witnesses -/

section TraceClassWitnesses

/-- The sequence space $\ell^2(\mathbb{N}, \mathbb{R})$ is infinite-dimensional. -/
theorem not_finiteDimensional_lp_nat_real :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
  intro hfin
  exact Infinite.not_finite
    (lp.linearIndependent_single_one (ι := ℕ) (𝕜 := ℝ) (p := 2)).finite

/-- The sequence space $\ell^2(\mathbb{N}, \mathbb{R})$ is separable. -/
theorem separableSpace_lp_nat_real :
    TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 2) :=
  lp.separableSpace (by norm_num)

/-- Every nontrivial normed space admits a unit vector. -/
private lemma exists_unit_norm_of_nontrivial {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [Nontrivial H] :
    ∃ v₀ : H, ‖v₀‖ = 1 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  refine ⟨‖v‖⁻¹ • v, ?_⟩
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

/-- A normal cylindrical Brownian motion and a single mode $k_0$ of a Hilbert basis `e` yield a
nontrivial trace-class $\mathcal{Q}$-Wiener basis with rank-one projection $\mathcal{Q} =
e_{k_0} \otimes e_{k_0}$ and $\lambda_{k_0} = 1$. -/
theorem isTraceClassWienerBasis_single_mode
    {Ω U κ : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [MeasurableSpace U] [BorelSpace U] [DecidableEq κ]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : ProbabilityTheory.IsNormalCylindricalBrownian ℱ β P)
    (e : HilbertBasis κ ℝ U) (k₀ : κ) :
    let eig : κ → ℝ := fun k ↦ if k = k₀ then 1 else 0
    let Q : U →L[ℝ] U := (innerSL ℝ (e k₀)).smulRight (e k₀)
    let w : ℝ≥0 → Ω → U := fun t ω ↦ β k₀ t ω • e k₀
    IsTraceClassWienerBasis ℱ P β e eig Q Q w ∧ Q ≠ 0 ∧ 0 < eig k₀ := by
  intro eig Q w
  have hw : ProbabilityTheory.IsFilteredQWiener ℱ Q w P :=
    (hβ.isCylindricalPreBrownian.isFilteredPreBrownianReal k₀).isFilteredQWiener_smul (e k₀)
  refine ⟨?_, ?_, by simp [eig]⟩
  · refine ⟨hβ, fun k ↦ ?_, ?_, hw.isSymmetric, fun k ↦ ?_, hw.isSymmetric, fun k ↦ ?_, hw, ?_⟩
    · by_cases hk : k = k₀ <;> simp [eig, hk]
    · exact (hasSum_ite_eq k₀ (1 : ℝ)).summable
    · dsimp only [Q, eig]
      rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
      by_cases hk : k = k₀
      · subst hk
        simp [e.orthonormal.1 k]
      · simp [hk, e.orthonormal.2 (Ne.symm hk)]
    · dsimp only [Q, eig]
      rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
      by_cases hk : k = k₀
      · subst hk
        simp [e.orthonormal.1 k]
      · simp [hk, e.orthonormal.2 (Ne.symm hk)]
    · intro t u
      refine Eventually.of_forall fun ω ↦ ?_
      dsimp only [w, eig]
      rw [real_inner_smul_left]
      have hterm :
          (fun k : κ ↦ Real.sqrt (if k = k₀ then (1 : ℝ) else 0) * ⟪e k, u⟫_ℝ * β k t ω) =
          fun k : κ ↦ if k = k₀ then ⟪e k₀, u⟫_ℝ * β k₀ t ω else 0 := by
        funext k
        by_cases hk : k = k₀
        · subst hk; simp
        · simp [hk]
      rw [hterm, tsum_ite_eq, mul_comm]
  · intro hQ0
    have h0 : Q (e k₀) = 0 := by simp [hQ0]
    have h1 : Q (e k₀) = e k₀ := by
      dsimp only [Q]
      rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
        real_inner_self_eq_norm_sq, e.orthonormal.1 k₀]
      norm_num
    have hnorm : ‖e k₀‖ = 1 := e.orthonormal.1 k₀
    rw [h1] at h0
    simp [h0] at hnorm

/-- Every nontrivial complete real Hilbert space `U` equipped with its Borel $\sigma$-algebra
admits a nontrivial trace-class $\mathcal{Q}$-Wiener basis. -/
theorem exists_traceClassWienerBasis_of_nontrivial.{u}
    {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [MeasurableSpace U] [BorelSpace U] [Nontrivial U] :
    ∃ (κ : Type u) (_ : DecidableEq κ) (k₀ : κ)
      (Ω : Type u) (mΩ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : @Measure Ω mΩ)
      (ℱ : Filtration ℝ≥0 mΩ) (β : κ → ℝ≥0 → Ω → ℝ)
      (e : HilbertBasis κ ℝ U) (eig : κ → ℝ) (Q Q_sqrt : U →L[ℝ] U)
      (w : ℝ≥0 → Ω → U),
      IsTraceClassWienerBasis ℱ P β e eig Q Q_sqrt w ∧ Q ≠ 0 ∧ 0 < eig k₀ := by
  classical
  obtain ⟨κ, e, -⟩ := exists_hilbertBasis ℝ U
  have hκ : Nonempty κ := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    obtain ⟨v, hv⟩ := exists_ne (0 : U)
    exact hv ((e.hasSum_repr v).unique hasSum_empty)
  obtain ⟨k₀⟩ := hκ
  obtain ⟨Ω, mΩ, hNontriv, P, ℱ, β, hβ⟩ :=
    ProbabilityTheory.exists_isNormalCylindricalBrownian κ
  let : MeasurableSpace Ω := mΩ
  obtain ⟨hW, hQ, heig⟩ := isTraceClassWienerBasis_single_mode hβ e k₀
  exact ⟨κ, inferInstance, k₀, Ω, mΩ, hNontriv, P, ℱ, β, e, _, _, _, _, hW, hQ, heig⟩

/-- **Infinite-dimensional separable Hilbert witness**: `lp (fun _ : ℕ ↦ ℝ) 2` admits a
nontrivial trace-class $\mathcal{Q}$-Wiener basis with `Q ≠ 0`, `0 < eig 0`,
`¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2)`, and `TopologicalSpace.SeparableSpace`. -/
theorem exists_traceClassWienerBasis_ell2 :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : @Measure Ω mΩ)
      (ℱ : Filtration ℝ≥0 mΩ)
      (mU : MeasurableSpace (lp (fun _ : ℕ ↦ ℝ) 2))
      (_ : @BorelSpace (lp (fun _ : ℕ ↦ ℝ) 2) _ mU)
      (β : ℕ → ℝ≥0 → Ω → ℝ)
      (e : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
      (eig : ℕ → ℝ)
      (Q Q_sqrt : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)
      (w : ℝ≥0 → Ω → lp (fun _ : ℕ ↦ ℝ) 2),
      @IsTraceClassWienerBasis Ω (lp (fun _ : ℕ ↦ ℝ) 2) ℕ mΩ _ _ mU
        ℱ P β e eig Q Q_sqrt w ∧
        Q ≠ 0 ∧ 0 < eig 0 ∧
        ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
        TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 2) := by
  let mU : MeasurableSpace (lp (fun _ : ℕ ↦ ℝ) 2) := borel _
  have hBorel : @BorelSpace (lp (fun _ : ℕ ↦ ℝ) 2) _ mU := ⟨rfl⟩
  let e : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := default
  obtain ⟨Ω, mΩ, hNontriv, P, ℱ, β, hβ⟩ :=
    ProbabilityTheory.exists_isNormalCylindricalBrownian ℕ
  let : MeasurableSpace Ω := mΩ
  obtain ⟨hW, hQ, heig⟩ := isTraceClassWienerBasis_single_mode hβ e 0
  exact ⟨Ω, mΩ, hNontriv, P, ℱ, mU, hBorel, β, e, _, _, _, _,
    hW, hQ, heig, not_finiteDimensional_lp_nat_real, separableSpace_lp_nat_real⟩

/-- **Scalar real witness**: on $U = \mathbb{R}$, there exists a trace-class
$\mathcal{Q}$-Wiener basis with $\mathcal{Q} = \mathcal{Q}^{1/2} = \mathrm{id}_{\mathbb{R}}$
and $\lambda_{()} = 1$. -/
theorem exists_traceClassWienerBasis_real :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : @Measure Ω mΩ)
      (ℱ : Filtration ℝ≥0 mΩ) (β : Unit → ℝ≥0 → Ω → ℝ)
      (e : HilbertBasis Unit ℝ ℝ) (eig : Unit → ℝ)
      (Q Q_sqrt : ℝ →L[ℝ] ℝ) (w : ℝ≥0 → Ω → ℝ),
      IsTraceClassWienerBasis ℱ P β e eig Q Q_sqrt w ∧
        Q = ContinuousLinearMap.id ℝ ℝ ∧
        Q_sqrt = ContinuousLinearMap.id ℝ ℝ ∧ eig () = 1 := by
  let e : HilbertBasis Unit ℝ ℝ := (OrthonormalBasis.singleton Unit ℝ).toHilbertBasis
  have he : e () = 1 := by
    simp [e, OrthonormalBasis.coe_toHilbertBasis]
  obtain ⟨Ω, mΩ, hNontriv, P, ℱ, β, hβ⟩ :=
    ProbabilityTheory.exists_isNormalCylindricalBrownian Unit
  let : MeasurableSpace Ω := mΩ
  obtain ⟨hW, -, -⟩ := isTraceClassWienerBasis_single_mode hβ e ()
  have hQ : (innerSL ℝ (e ())).smulRight (e ()) = ContinuousLinearMap.id ℝ ℝ :=
    ContinuousLinearMap.ext fun x ↦ by simp [he]
  rw [hQ] at hW
  exact ⟨Ω, mΩ, hNontriv, P, ℱ, β, e, _, _, _, _, hW, rfl, rfl, rfl⟩

end TraceClassWitnesses

/-! ### Joint non-vacuity of assumptions, mild solutions, and Picard iteration -/

section JointNonVacuity

private lemma setIntegral_Icc_rpow_sub_eq {a b α : ℝ} (hab : a ≤ b) (hα : 0 < α) :
    ∫ s in Set.Icc a b, (s - a) ^ (α - 1) = (b - a) ^ α / α := by
  have hr : -1 < α - 1 := by linarith
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u ^ (α - 1)) a, sub_self,
    integral_rpow (Or.inl hr)]
  simp [sub_add_cancel, Real.zero_rpow hα.ne']

private lemma isStronglyProgressiveOn_ite_const
    {Ω H : Type*} {mΩ : MeasurableSpace Ω} [TopologicalSpace H] [Zero H]
    (ℱ : Filtration ℝ≥0 mΩ) (t T : ℝ≥0) (v₀ : H) :
    ProbabilityTheory.IsStronglyProgressiveOn ℱ T
      (fun s (_ : Ω) ↦ if t ≤ s then v₀ else 0) := by
  intro u _
  have hf : Measurable (fun s : Set.Iic u ↦ (s : ℝ≥0)) := measurable_subtype_coe
  have hs : MeasurableSet {s : Set.Iic u | t ≤ (s : ℝ≥0)} :=
    (measurableSet_Ici (a := t)).preimage hf
  have h1 : StronglyMeasurable (fun s : Set.Iic u ↦ if t ≤ (s : ℝ≥0) then v₀ else 0) :=
    MeasureTheory.StronglyMeasurable.ite hs stronglyMeasurable_const stronglyMeasurable_const
  exact h1.comp_measurable (@measurable_fst (Set.Iic u) Ω _ (ℱ u))

private lemma assumptionH3_id_const_zero
    {Ω U H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : Measure Ω) (Q_sqrt : U →L[ℝ] U) (T : ℝ≥0) (v₀ : H)
    {c : ℝ} (hc : 0 ≤ c) :
    AssumptionH3 P Q_sqrt T (fun _ _ _ _ _ ↦ v₀) 0 id 1 1 c where
  c_nonneg := hc
  a_nonneg := zero_le_one
  b_nonneg := zero_le_one
  rho_concave := ⟨convex_Ici 0, fun x _ y _ a b _ _ _ ↦ by simp⟩
  rho_monotone := monotone_id.monotoneOn _
  rho_nonneg _ hu := hu
  rho_zero := rfl
  rho_pos _ hu := hu
  rho_osgood δ hδ := by
    have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        ∫ u in ε..δ, (id u)⁻¹ = -Real.log ε + Real.log δ := by
      filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
      have hint := integral_inv_of_pos hε.1 hδ
      simp only [id_eq]
      rw [hint, Real.log_div hδ.ne' hε.1.ne', sub_eq_neg_add]
    have htend : Tendsto (fun ε : ℝ ↦ -Real.log ε + Real.log δ)
        (nhdsWithin 0 (Set.Ioi 0)) atTop :=
      (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).atTop_add tendsto_const_nhds
    exact htend.congr' (hev.mono fun _ h ↦ h.symm)
  rho_linear_growth u _ := by simp
  f_lip _ _ _ _ _ x x' y y' := by
    refine Eventually.of_forall fun _ ↦ ?_
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      id_eq]
    positivity
  g_lip _ _ _ _ _ x x' := by
    refine Eventually.of_forall fun _ ↦ ?_
    simp only [Pi.zero_apply, sub_zero, l2ZeroNorm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, id_eq]
    positivity

private lemma assumptionH11_quarter_threeFourths_oneSixtyFourth :
    AssumptionH11 (1 / 4 : ℝ≥0) (3 / 4) (1 / 64) := by
  rw [assumptionH11_iff, varpi_def]
  norm_num
  have hrpow : ((1 / 2 : ℝ) ^ (3 / 2 : ℝ)) ≤ 1 :=
    Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)
  nlinarith

/-- Given any trace-class $\mathcal{Q}$-Wiener basis and any unit vector $v_0 \in \mathcal{H}$,
all coefficients, assumptions (`H1`, `H11`, `H3`, Carathéodory, linear admissibility), the
non-zero mild solution $(x, 0) \in M[0, T]$ (`xSupSqNorm > 0`) for both the linear and nonlinear
singular BSVIEs, and its Picard sequence are jointly inhabited with `α = 3/4`, `T = 1/4`,
`ρ = id`, `a = 1`, `b = 1`, `c = 1/64`. -/
theorem joint_nonvacuous_bsvie_of_basis
    {Ω U H κ : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U] [MeasurableSpace U]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    {e : HilbertBasis κ ℝ U} {eig : κ → ℝ} {Q Q_sqrt : U →L[ℝ] U} {w : ℝ≥0 → Ω → U}
    (hW : IsTraceClassWienerBasis ℱ P β e eig Q Q_sqrt w)
    {v₀ : H} (hv₀ : ‖v₀‖ = 1) :
    let α : ℝ := 3 / 4
    let T : ℝ≥0 := 1 / 4
    let ξ : Ω → H := fun _ ↦ v₀
    let fLin : ℝ≥0 → ℝ≥0 → Ω → H := fun _ _ _ ↦ v₀
    let f : ℝ≥0 → ℝ≥0 → Ω → H → (U →L[ℝ] H) → H := fun _ _ _ _ _ ↦ v₀
    let g : ℝ≥0 → ℝ≥0 → Ω → H → (U →L[ℝ] H) := 0
    let x : ℝ≥0 → Ω → H := fun t _ ↦ (1 + (((T : ℝ) - (t : ℝ)) ^ α / α)) • v₀
    let y : ℝ≥0 → ℝ≥0 → Ω → (U →L[ℝ] H) := 0
    let xSeq : ℕ → ℝ≥0 → Ω → H := fun j t ω ↦
      match j with
      | 0 => v₀
      | _ + 1 => x t ω
    let ySeq : ℕ → ℝ≥0 → ℝ≥0 → Ω → (U →L[ℝ] H) := fun _ ↦ 0
    IsLinearBSVIEAdmissible ℱ P Q_sqrt T ξ fLin 0 ∧
      IsCaratheodoryBSVIECoeffs ℱ P Q_sqrt T ξ f g ∧
      AssumptionH1 ℱ P Q_sqrt T f g ∧
      AssumptionH11 T α (1 / 64) ∧
      AssumptionH3 P Q_sqrt T f g id 1 1 (1 / 64) ∧
      IsInSpaceM ℱ P Q_sqrt 0 T x y ∧
      0 < xSupSqNorm P 0 T x ∧
      0 < spaceMSqNorm P Q_sqrt 0 T x y ∧
      IsLinearBSVIEMildSolution ℱ P β e Q_sqrt T α ξ fLin 0 x y ∧
      IsNonlinearBSVIEMildSolution ℱ P β e Q_sqrt T α ξ f g x y ∧
      IsPicardSequence ℱ P β e Q_sqrt T α ξ f g xSeq ySeq := by
  intro α T ξ fLin f g x y xSeq ySeq
  have : IsProbabilityMeasure P := hW.normal_cyl.isProbabilityMeasure
  have hT_coe : (T : ℝ) = 1 / 4 := by norm_num [T]
  have hα_pos : 0 < α := by norm_num [α]
  have hα_nonneg : 0 ≤ α := hα_pos.le
  have hα_sub : -1 < α - 1 := by norm_num [α]
  have h_const_spaceM (z : ℝ≥0 → Ω → H)
      (hz_sm : ∀ s : ℝ≥0, 0 ≤ s → s ≤ T → StronglyMeasurable[ℱ s] (z s))
      (hz_cont : ∀ ω : Ω, ContinuousOn (fun s : ℝ≥0 ↦ z s ω) (Set.Icc 0 T))
      (hz_mem : MemLp (fun ω ↦ sSup ((fun s : ℝ≥0 ↦ ‖z s ω‖) '' Set.Icc 0 T)) 2 P) :
      IsInSpaceM ℱ P Q_sqrt 0 T z 0 := by
    rw [isInSpaceM_iff]
    refine ⟨hz_sm, hz_cont, hz_mem, fun s _ _ ↦ ?_, fun _ _ _ _ _ _ _ ↦ ?_, ?_⟩
    · simp only [Pi.zero_apply, ContinuousLinearMap.zero_comp, ite_self]
      exact ProbabilityTheory.isStronglyProgressiveOn_const ℱ T 0
    · simp only [Pi.zero_apply, ContinuousLinearMap.zero_comp]
      exact ContinuousLinearMap.isHilbertSchmidt_zero
    · simp only [Pi.zero_apply, l2ZeroNorm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, ite_self]
      exact integrable_zero _ _ _
  have hx_cont : ∀ ω : Ω, ContinuousOn (fun s : ℝ≥0 ↦ x s ω) (Set.Icc 0 T) := by
    intro ω
    have hcont : Continuous (fun s : ℝ≥0 ↦
        (1 + (((T : ℝ) - (s : ℝ)) ^ α / α)) • v₀) := by
      refine Continuous.smul ?_ continuous_const
      refine continuous_const.add ?_
      refine Continuous.div_const ?_ α
      exact (continuous_const.sub NNReal.continuous_coe).rpow_const fun _ ↦ Or.inr hα_nonneg
    exact hcont.continuousOn
  have hne_Ω : Nonempty Ω := by
    by_contra h
    rw [not_nonempty_iff] at h
    simpa [Set.univ_eq_empty_iff.mpr h] using (measure_univ : P Set.univ = 1)
  have hx_mem :
      MemLp (fun ω ↦ sSup ((fun s : ℝ≥0 ↦ ‖x s ω‖) '' Set.Icc 0 T)) 2 P := by
    obtain ⟨ω₀⟩ := hne_Ω
    have hconst : (fun ω ↦ sSup ((fun s : ℝ≥0 ↦ ‖x s ω‖) '' Set.Icc 0 T)) =
        fun _ ↦ sSup ((fun s : ℝ≥0 ↦ ‖x s ω₀‖) '' Set.Icc 0 T) := by
      funext ω; rfl
    rw [hconst]
    exact memLp_const _
  have hx_spaceM : IsInSpaceM ℱ P Q_sqrt 0 T x y :=
    h_const_spaceM x (fun _ _ _ ↦ stronglyMeasurable_const) hx_cont hx_mem
  have hx0_spaceM : IsInSpaceM ℱ P Q_sqrt 0 T (xSeq 0) 0 :=
    h_const_spaceM (xSeq 0) (fun _ _ _ ↦ stronglyMeasurable_const)
      (fun _ ↦ continuousOn_const) (by
        have hne : (Set.Icc (0 : ℝ≥0) T).Nonempty := ⟨0, le_rfl, zero_le⟩
        simpa [xSeq, hne.image_const] using memLp_const (‖v₀‖))
  have hx_sup_pos : 0 < xSupSqNorm P 0 T x := by
    rw [xSupSqNorm_def]
    have hle_ω (ω : Ω) : 1 ≤ sSup ((fun s : ℝ≥0 ↦ ‖x s ω‖) '' Set.Icc 0 T) := by
      have hbdd : BddAbove ((fun s : ℝ≥0 ↦ ‖x s ω‖) '' Set.Icc 0 T) :=
        (isCompact_Icc.image_of_continuousOn
          (continuous_norm.comp_continuousOn (hx_cont ω))).bddAbove
      have hxT : ‖x T ω‖ = 1 := by
        simp [x, Real.zero_rpow hα_pos.ne', hv₀]
      calc (1 : ℝ) = ‖x T ω‖ := hxT.symm
        _ ≤ sSup ((fun s : ℝ≥0 ↦ ‖x s ω‖) '' Set.Icc 0 T) :=
          le_csSup hbdd ⟨T, ⟨zero_le, le_rfl⟩, rfl⟩
    have hsq_ω (ω : Ω) : (1 : ℝ) ≤ (sSup ((fun s : ℝ≥0 ↦ ‖x s ω‖) '' Set.Icc 0 T)) ^ 2 := by
      nlinarith [hle_ω ω]
    have hint_one : Integrable (fun _ : Ω ↦ (1 : ℝ)) P := integrable_const 1
    have hint_sup :
        Integrable (fun ω ↦ (sSup ((fun s : ℝ≥0 ↦ ‖x s ω‖) '' Set.Icc 0 T)) ^ 2) P :=
      hx_mem.norm.integrable_sq.congr (Eventually.of_forall fun ω ↦ by
        simp [Real.norm_eq_abs, sq_abs])
    have hle_int : (1 : ℝ) ≤
        ∫ ω, (sSup ((fun s : ℝ≥0 ↦ ‖x s ω‖) '' Set.Icc 0 T)) ^ 2 ∂P := by
      calc (1 : ℝ) = ∫ _ : Ω, (1 : ℝ) ∂P := by simp
        _ ≤ ∫ ω, (sSup ((fun s : ℝ≥0 ↦ ‖x s ω‖) '' Set.Icc 0 T)) ^ 2 ∂P :=
          integral_mono hint_one hint_sup hsq_ω
    linarith
  have hmild_int_eq (t : ℝ≥0) (ht : t ≤ T) :
      (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ (s - (t : ℝ)) ^ (α - 1) • v₀)
        (Set.Icc (t : ℝ) T)) ∧
      (∃ I : ℝ≥0 → Ω → H,
        ProbabilityTheory.IsCylindricalHSWienerIntegral ℱ P β e T
          (fun s _ ↦ if s ∈ Set.Ioc t T
            then ((s : ℝ) - (t : ℝ)) ^ (α - 1) • ((0 : U →L[ℝ] H) ∘L Q_sqrt)
            else 0) I ∧
        ∀ᵐ ω ∂P, x t ω = ξ ω +
          (∫ s in Set.Icc (t : ℝ) T, (s - (t : ℝ)) ^ (α - 1) • v₀) + I T ω) := by
    have h_int_rpow :
        IntegrableOn (fun s : ℝ ↦ (s - (t : ℝ)) ^ (α - 1)) (Set.Icc (t : ℝ) T) := by
      have hint :
          IntervalIntegrable (fun s : ℝ ↦ (s - (t : ℝ)) ^ (α - 1)) volume (t : ℝ) T := by
        simpa [sub_self] using
          (intervalIntegral.intervalIntegrable_rpow' hα_sub
            (a := (t : ℝ) - t) (b := (T : ℝ) - t)).comp_sub_right (t : ℝ)
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le (NNReal.coe_le_coe.mpr ht)).mp hint
    have h_int_vec :
        IntegrableOn (fun s : ℝ ↦ (s - (t : ℝ)) ^ (α - 1) • v₀) (Set.Icc (t : ℝ) T) :=
      h_int_rpow.smul_const v₀
    have hI0 :
        ProbabilityTheory.IsCylindricalHSWienerIntegral ℱ P β e T
          (fun s _ ↦ if s ∈ Set.Ioc t T
            then ((s : ℝ) - (t : ℝ)) ^ (α - 1) • ((0 : U →L[ℝ] H) ∘L Q_sqrt)
            else 0) (0 : ℝ≥0 → Ω → H) := by
      refine (ProbabilityTheory.isCylindricalHSWienerIntegral_zero
        hW.normal_cyl.isCylindricalPreBrownian e T).congr_integrand fun s _ ω ↦ ?_
      simp
    have h_eval (ω : Ω) :
        x t ω = ξ ω + (∫ s in Set.Icc (t : ℝ) T, (s - (t : ℝ)) ^ (α - 1) • v₀) +
          (0 : ℝ≥0 → Ω → H) T ω := by
      have h_int_val :
          ∫ s in Set.Icc (t : ℝ) T, (s - (t : ℝ)) ^ (α - 1) • v₀ =
            (((T : ℝ) - (t : ℝ)) ^ α / α) • v₀ := by
        rw [integral_smul_const, setIntegral_Icc_rpow_sub_eq (NNReal.coe_le_coe.mpr ht) hα_pos]
      rw [h_int_val]
      simp [x, ξ, add_smul]
    exact ⟨Eventually.of_forall fun _ ↦ h_int_vec, 0, hI0, Eventually.of_forall h_eval⟩
  have hAdm : IsLinearBSVIEAdmissible ℱ P Q_sqrt T ξ fLin 0 := by
    refine ⟨stronglyMeasurable_const, memLp_const _,
      fun t _ ↦ isStronglyProgressiveOn_ite_const ℱ t T v₀,
      fun t _ ↦ Eventually.of_forall fun _ ↦ ?_,
      fun t _ ↦ ?_,
      ?_,
      fun t _ ↦ ?_, fun _ _ _ _ _ _ ↦ ?_, Eventually.of_forall fun _ _ _ ↦ ?_, ?_⟩
    · dsimp only [fLin]
      exact integrableOn_const (hs := measure_Icc_lt_top.ne)
    · dsimp only [fLin]
      exact integrable_const _
    · dsimp only [fLin]
      exact integrable_const _
    · simp only [Pi.zero_apply, ContinuousLinearMap.zero_comp, ite_self]
      exact ProbabilityTheory.isStronglyProgressiveOn_const ℱ T 0
    · simp only [Pi.zero_apply, ContinuousLinearMap.zero_comp]
      exact ContinuousLinearMap.isHilbertSchmidt_zero
    · simp
    · simp
  have hCar : IsCaratheodoryBSVIECoeffs ℱ P Q_sqrt T ξ f g := by
    refine ⟨stronglyMeasurable_const, memLp_const _,
      fun t _ _ _ ↦ isStronglyProgressiveOn_ite_const ℱ t T v₀,
      fun _ _ _ ↦ stronglyMeasurable_const,
      fun _ _ _ _ _ _ ↦ continuous_const,
      fun t _ _ ↦ ?_, fun _ _ _ _ _ _ _ ↦ ?_, fun _ _ _ _ _ _ ↦ continuous_const⟩
    · simp only [g, Pi.zero_apply, ContinuousLinearMap.zero_comp, ite_self]
      exact ProbabilityTheory.isStronglyProgressiveOn_const ℱ T 0
    · simp only [g, Pi.zero_apply, ContinuousLinearMap.zero_comp]
      exact ContinuousLinearMap.isHilbertSchmidt_zero
  have hH1 : AssumptionH1 ℱ P Q_sqrt T f g := by
    refine ⟨fun s _ ↦ isStronglyProgressiveOn_ite_const ℱ s T v₀,
      Eventually.of_forall fun _ _ _ ↦ ?_,
      ?_,
      fun s _ ↦ ?_, fun _ _ _ _ _ _ ↦ ?_, Eventually.of_forall fun _ _ _ ↦ ?_, ?_⟩
    · dsimp only [f]
      exact integrableOn_const (hs := measure_Icc_lt_top.ne)
    · dsimp only [f]
      exact integrable_const _
    · simp only [g, Pi.zero_apply, ContinuousLinearMap.zero_comp, ite_self]
      exact ProbabilityTheory.isStronglyProgressiveOn_const ℱ T 0
    · simp only [g, Pi.zero_apply, ContinuousLinearMap.zero_comp]
      exact ContinuousLinearMap.isHilbertSchmidt_zero
    · simp [g]
    · simp [g]
  refine ⟨hAdm, hCar, hH1, assumptionH11_quarter_threeFourths_oneSixtyFourth,
    assumptionH3_id_const_zero P Q_sqrt T v₀ (by norm_num), hx_spaceM, hx_sup_pos, ?_, ?_, ?_, ?_⟩
  · rw [spaceMSqNorm_def]
    linarith [yEnergyNormSq_nonneg P Q_sqrt 0 T y]
  · rw [isLinearBSVIEMildSolution_iff]
    refine ⟨hx_spaceM, fun t ht ↦ ?_⟩
    obtain ⟨h1, I, hI, h2⟩ := hmild_int_eq t ht
    refine ⟨h1, I, ?_, h2⟩
    simpa [y] using hI
  · rw [isNonlinearBSVIEMildSolution_iff]
    refine ⟨hx_spaceM, fun t ht ↦ ?_⟩
    obtain ⟨h1, I, hI, h2⟩ := hmild_int_eq t ht
    refine ⟨h1, I, ?_, h2⟩
    simpa [g, y] using hI
  · rw [isPicardSequence_iff]
    refine ⟨fun j ↦ ?_, fun _ _ ↦ Eventually.of_forall fun _ ↦ rfl,
      fun _ _ _ _ _ ↦ Eventually.of_forall fun _ ↦ rfl, fun j hj t ht ↦ ?_⟩
    · cases j with
      | zero => exact hx0_spaceM
      | succ k => exact hx_spaceM
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
      obtain ⟨h1, I, hI, h2⟩ := hmild_int_eq t ht
      refine ⟨h1, I, ?_, h2⟩
      simpa [g, ySeq] using hI

/-- **Joint non-vacuity on infinite-dimensional separable Hilbert space `lp (fun _ : ℕ ↦ ℝ) 2`**:
exhibits a trace-class $\mathcal{Q}$-Wiener basis with `Q ≠ 0`, `0 < eig 0`, `α = 3/4`, `T = 1/4`,
`ξ = const (e 0)`, `f = const (e 0)`, `g = 0`, `ρ = id`, `a = 1`, `b = 1`, `c = 1/64` satisfying
`IsLinearBSVIEAdmissible`, `IsCaratheodoryBSVIECoeffs`, `AssumptionH1`, `AssumptionH11`,
`AssumptionH3`, with nontrivial mild solution `(x, 0) ∈ M[0, T]` (`xSupSqNorm > 0`) for both
linear and nonlinear BSVIEs, plus an explicit `IsPicardSequence`. -/
theorem exists_joint_nonvacuous_bsvie_ell2 :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : @Measure Ω mΩ)
      (ℱ : Filtration ℝ≥0 mΩ)
      (mU : MeasurableSpace (lp (fun _ : ℕ ↦ ℝ) 2))
      (_ : @BorelSpace (lp (fun _ : ℕ ↦ ℝ) 2) _ mU)
      (β : ℕ → ℝ≥0 → Ω → ℝ)
      (e : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
      (eig : ℕ → ℝ)
      (Q Q_sqrt : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)
      (w : ℝ≥0 → Ω → lp (fun _ : ℕ ↦ ℝ) 2)
      (xSeq : ℕ → ℝ≥0 → Ω → lp (fun _ : ℕ ↦ ℝ) 2)
      (ySeq : ℕ → ℝ≥0 → ℝ≥0 → Ω →
        (lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)),
      let α : ℝ := 3 / 4
      let T : ℝ≥0 := 1 / 4
      let ξ : Ω → lp (fun _ : ℕ ↦ ℝ) 2 := fun _ ↦ e 0
      let fLin : ℝ≥0 → ℝ≥0 → Ω → lp (fun _ : ℕ ↦ ℝ) 2 := fun _ _ _ ↦ e 0
      let f : ℝ≥0 → ℝ≥0 → Ω → lp (fun _ : ℕ ↦ ℝ) 2 →
        (lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) → lp (fun _ : ℕ ↦ ℝ) 2 :=
        fun _ _ _ _ _ ↦ e 0
      let g : ℝ≥0 → ℝ≥0 → Ω → lp (fun _ : ℕ ↦ ℝ) 2 →
        (lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) := 0
      let x : ℝ≥0 → Ω → lp (fun _ : ℕ ↦ ℝ) 2 :=
        fun t _ ↦ (1 + (((T : ℝ) - (t : ℝ)) ^ α / α)) • e 0
      let y : ℝ≥0 → ℝ≥0 → Ω → (lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) := 0
      @IsTraceClassWienerBasis Ω (lp (fun _ : ℕ ↦ ℝ) 2) ℕ mΩ _ _ mU
          ℱ P β e eig Q Q_sqrt w ∧
        Q ≠ 0 ∧ 0 < eig 0 ∧
        ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
        TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 2) ∧
        IsLinearBSVIEAdmissible ℱ P Q_sqrt T ξ fLin 0 ∧
        IsCaratheodoryBSVIECoeffs ℱ P Q_sqrt T ξ f g ∧
        AssumptionH1 ℱ P Q_sqrt T f g ∧
        AssumptionH11 T α (1 / 64) ∧
        AssumptionH3 P Q_sqrt T f g id 1 1 (1 / 64) ∧
        IsInSpaceM ℱ P Q_sqrt 0 T x y ∧
        0 < xSupSqNorm P 0 T x ∧
        0 < spaceMSqNorm P Q_sqrt 0 T x y ∧
        IsLinearBSVIEMildSolution ℱ P β e Q_sqrt T α ξ fLin 0 x y ∧
        IsNonlinearBSVIEMildSolution ℱ P β e Q_sqrt T α ξ f g x y ∧
        IsPicardSequence ℱ P β e Q_sqrt T α ξ f g xSeq ySeq := by
  obtain ⟨Ω, mΩ, hNontriv, P, ℱ, mU, hBorel, β, e, eig, Q, Q_sqrt, w,
    hW, hQ, heig, hNotFin, hSep⟩ := exists_traceClassWienerBasis_ell2
  let : MeasurableSpace Ω := mΩ
  let : MeasurableSpace (lp (fun _ : ℕ ↦ ℝ) 2) := mU
  have he0 : ‖e 0‖ = 1 := e.orthonormal.1 0
  obtain ⟨hAdm, hCar, hH1, hH11, hH3, hxM, hxPos, hmPos, hLin, hNonlin, hPic⟩ :=
    joint_nonvacuous_bsvie_of_basis hW he0
  exact ⟨Ω, mΩ, hNontriv, P, ℱ, mU, hBorel, β, e, eig, Q, Q_sqrt, w, _, _,
    hW, hQ, heig, hNotFin, hSep, hAdm, hCar, hH1, hH11, hH3, hxM, hxPos, hmPos,
    hLin, hNonlin, hPic⟩

/-- **Arbitrary `[Nontrivial H]` joint non-vacuity sanity check**: for every nontrivial complete
real Hilbert space `H`, all assumptions (`IsTraceClassWienerBasis`, `IsLinearBSVIEAdmissible`,
`IsCaratheodoryBSVIECoeffs`, `AssumptionH1`, `AssumptionH11`, `AssumptionH3`), `IsInSpaceM`
(`xSupSqNorm > 0`), `IsLinearBSVIEMildSolution`, `IsNonlinearBSVIEMildSolution`, and
`IsPicardSequence` are jointly inhabited with `U = ℝ`. -/
theorem exists_joint_nonvacuous_bsvie_of_nontrivial
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : @Measure Ω mΩ)
      (ℱ : Filtration ℝ≥0 mΩ) (β : Unit → ℝ≥0 → Ω → ℝ)
      (e : HilbertBasis Unit ℝ ℝ) (eig : Unit → ℝ) (Q Q_sqrt : ℝ →L[ℝ] ℝ)
      (w : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (α : ℝ) (ξ : Ω → H)
      (fLin : ℝ≥0 → ℝ≥0 → Ω → H)
      (f : ℝ≥0 → ℝ≥0 → Ω → H → (ℝ →L[ℝ] H) → H)
      (g : ℝ≥0 → ℝ≥0 → Ω → H → (ℝ →L[ℝ] H))
      (ρ : ℝ → ℝ) (a b c : ℝ)
      (x : ℝ≥0 → Ω → H) (y : ℝ≥0 → ℝ≥0 → Ω → (ℝ →L[ℝ] H))
      (xSeq : ℕ → ℝ≥0 → Ω → H) (ySeq : ℕ → ℝ≥0 → ℝ≥0 → Ω → (ℝ →L[ℝ] H)),
      IsTraceClassWienerBasis ℱ P β e eig Q Q_sqrt w ∧
        1 / 2 < α ∧ α < 1 ∧ 0 < T ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧
        IsLinearBSVIEAdmissible ℱ P Q_sqrt T ξ fLin 0 ∧
        IsCaratheodoryBSVIECoeffs ℱ P Q_sqrt T ξ f g ∧
        AssumptionH1 ℱ P Q_sqrt T f g ∧
        AssumptionH11 T α c ∧
        AssumptionH3 P Q_sqrt T f g ρ a b c ∧
        IsInSpaceM ℱ P Q_sqrt 0 T x y ∧
        0 < xSupSqNorm P 0 T x ∧
        IsLinearBSVIEMildSolution ℱ P β e Q_sqrt T α ξ fLin 0 x y ∧
        IsNonlinearBSVIEMildSolution ℱ P β e Q_sqrt T α ξ f g x y ∧
        IsPicardSequence ℱ P β e Q_sqrt T α ξ f g xSeq ySeq := by
  obtain ⟨Ω, mΩ, hNontriv, P, ℱ, β, e, eig, Q, Q_sqrt, w, hW, -, -, -⟩ :=
    exists_traceClassWienerBasis_real
  let : MeasurableSpace Ω := mΩ
  obtain ⟨v₀, hv₀⟩ := exists_unit_norm_of_nontrivial (H := H)
  obtain ⟨hAdm, hCar, hH1, hH11, hH3, hxM, hxPos, -, hLin, hNonlin, hPic⟩ :=
    joint_nonvacuous_bsvie_of_basis hW hv₀
  exact ⟨Ω, mΩ, hNontriv, P, ℱ, β, e, eig, Q, Q_sqrt, w,
    1 / 4, 3 / 4, fun _ ↦ v₀, fun _ _ _ ↦ v₀, fun _ _ _ _ _ ↦ v₀, 0,
    id, 1, 1, 1 / 64, _, 0, _, _,
    hW, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hAdm, hCar, hH1, hH11, hH3, hxM, hxPos, hLin, hNonlin, hPic⟩

/-- **Scalar real joint non-vacuity sanity check**: on $U = H = \mathbb{R}$, all BSVIE
assumptions, mild solutions, and Picard sequence are jointly inhabited with `Q = id ℝ ℝ`. -/
theorem exists_joint_nonvacuous_bsvie_real :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : @Measure Ω mΩ)
      (ℱ : Filtration ℝ≥0 mΩ) (β : Unit → ℝ≥0 → Ω → ℝ)
      (e : HilbertBasis Unit ℝ ℝ) (eig : Unit → ℝ) (Q Q_sqrt : ℝ →L[ℝ] ℝ)
      (w : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (α : ℝ) (ξ : Ω → ℝ)
      (f : ℝ≥0 → ℝ≥0 → Ω → ℝ → (ℝ →L[ℝ] ℝ) → ℝ)
      (g : ℝ≥0 → ℝ≥0 → Ω → ℝ → (ℝ →L[ℝ] ℝ))
      (ρ : ℝ → ℝ) (a b c : ℝ)
      (x : ℝ≥0 → Ω → ℝ) (y : ℝ≥0 → ℝ≥0 → Ω → (ℝ →L[ℝ] ℝ))
      (xSeq : ℕ → ℝ≥0 → Ω → ℝ) (ySeq : ℕ → ℝ≥0 → ℝ≥0 → Ω → (ℝ →L[ℝ] ℝ)),
      IsTraceClassWienerBasis ℱ P β e eig Q Q_sqrt w ∧
        Q = ContinuousLinearMap.id ℝ ℝ ∧
        IsCaratheodoryBSVIECoeffs ℱ P Q_sqrt T ξ f g ∧
        AssumptionH1 ℱ P Q_sqrt T f g ∧
        AssumptionH11 T α c ∧
        AssumptionH3 P Q_sqrt T f g ρ a b c ∧
        IsInSpaceM ℱ P Q_sqrt 0 T x y ∧
        0 < xSupSqNorm P 0 T x ∧
        IsNonlinearBSVIEMildSolution ℱ P β e Q_sqrt T α ξ f g x y ∧
        IsPicardSequence ℱ P β e Q_sqrt T α ξ f g xSeq ySeq := by
  obtain ⟨Ω, mΩ, hNontriv, P, ℱ, β, e, eig, Q, Q_sqrt, w, hW, hQ, -, -⟩ :=
    exists_traceClassWienerBasis_real
  let : MeasurableSpace Ω := mΩ
  obtain ⟨hAdm, hCar, hH1, hH11, hH3, hxM, hxPos, -, -, hNonlin, hPic⟩ :=
    joint_nonvacuous_bsvie_of_basis hW (v₀ := (1 : ℝ)) norm_one
  exact ⟨Ω, mΩ, hNontriv, P, ℱ, β, e, eig, Q, Q_sqrt, w,
    1 / 4, 3 / 4, fun _ ↦ 1, fun _ _ _ _ _ ↦ 1, 0, id, 1, 1, 1 / 64, _, 0, _, _,
    hW, hQ, hCar, hH1, hH11, hH3, hxM, hxPos, hNonlin, hPic⟩

/-- **Joint non-vacuity of the stochastic-counterexample standing hypotheses**: all standing
assumptions of the linear and nonlinear singular BSVIE refutations (including `∃ k₀, 0 < eig k₀`,
`1/2 < α < 1`, `0 < T`, `v₀ ≠ 0`, `¬ FiniteDimensional`, and
`IsCaratheodoryBSVIECoeffs`/`AssumptionH1`/`AssumptionH11`/`AssumptionH3`) are jointly
inhabited on `lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem exists_joint_nonvacuous_refutation_hypotheses :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : @Measure Ω mΩ)
      (ℱ : Filtration ℝ≥0 mΩ)
      (mU : MeasurableSpace (lp (fun _ : ℕ ↦ ℝ) 2))
      (_ : @BorelSpace (lp (fun _ : ℕ ↦ ℝ) 2) _ mU)
      (β : ℕ → ℝ≥0 → Ω → ℝ)
      (e : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
      (eig : ℕ → ℝ)
      (Q Q_sqrt : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)
      (w : ℝ≥0 → Ω → lp (fun _ : ℕ ↦ ℝ) 2)
      (T : ℝ≥0) (α : ℝ) (v₀ : lp (fun _ : ℕ ↦ ℝ) 2)
      (ξ : Ω → lp (fun _ : ℕ ↦ ℝ) 2)
      (fLin : ℝ≥0 → ℝ≥0 → Ω → lp (fun _ : ℕ ↦ ℝ) 2)
      (f : ℝ≥0 → ℝ≥0 → Ω → lp (fun _ : ℕ ↦ ℝ) 2 →
        (lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) → lp (fun _ : ℕ ↦ ℝ) 2)
      (g : ℝ≥0 → ℝ≥0 → Ω → lp (fun _ : ℕ ↦ ℝ) 2 →
        (lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2))
      (ρ : ℝ → ℝ) (a b c : ℝ),
      @IsTraceClassWienerBasis Ω (lp (fun _ : ℕ ↦ ℝ) 2) ℕ mΩ _ _ mU
          ℱ P β e eig Q Q_sqrt w ∧
        (∃ k₀ : ℕ, 0 < eig k₀) ∧ Q ≠ 0 ∧
        ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
        TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 2) ∧
        1 / 2 < α ∧ α < 1 ∧ 0 < T ∧ v₀ ≠ 0 ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧
        IsLinearBSVIEAdmissible ℱ P Q_sqrt T ξ fLin 0 ∧
        IsCaratheodoryBSVIECoeffs ℱ P Q_sqrt T ξ f g ∧
        AssumptionH1 ℱ P Q_sqrt T f g ∧
        AssumptionH11 T α c ∧
        AssumptionH3 P Q_sqrt T f g ρ a b c := by
  obtain ⟨Ω, mΩ, hNontriv, P, ℱ, mU, hBorel, β, e, eig, Q, Q_sqrt, w, xSeq, ySeq,
    hW, hQ, heig0, hNotFin, hSep, hAdm, hCar, hH1, hH11, hH3, -⟩ :=
    exists_joint_nonvacuous_bsvie_ell2
  have he0_ne : e 0 ≠ 0 := by
    intro h0
    have hn : ‖e 0‖ = 1 := e.orthonormal.1 0
    simp [h0] at hn
  exact ⟨Ω, mΩ, hNontriv, P, ℱ, mU, hBorel, β, e, eig, Q, Q_sqrt, w,
    1 / 4, 3 / 4, e 0, fun _ ↦ e 0, fun _ _ _ ↦ e 0, fun _ _ _ _ _ ↦ e 0, 0, id, 1, 1, 1 / 64,
    hW, ⟨0, heig0⟩, hQ, hNotFin, hSep, by norm_num, by norm_num, by norm_num, he0_ne,
    by norm_num, by norm_num, by norm_num, hAdm, hCar, hH1, hH11, hH3⟩

end JointNonVacuity

/-! ### Negative boundary checks -/

section NegativeChecks

/-- **Negative check on `AssumptionH11`**: when $T = 1$, $\alpha = 3/4$, and $c = 1$,
$\varpi = 1 - 16 \cdot 2^{3/2} \le -15 \le 0$, so `AssumptionH11` fails. -/
theorem not_assumptionH11_of_large_c : ¬ AssumptionH11 (1 : ℝ≥0) (3 / 4) 1 := by
  rw [assumptionH11_iff, varpi_def, not_lt]
  norm_num
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (3 / 2 : ℝ) :=
    Real.one_le_rpow (by norm_num) (by norm_num)
  linarith

/-- **Negative check on `IsInSpaceM`**: a discontinuous step path
$s \mapsto \mathbf{1}_{s \le T/2} v_0$ with $v_0 \ne 0$ and $T > 0$ fails `IsInSpaceM` on any
nonempty probability space. -/
theorem not_isInSpaceM_discontinuous
    {Ω U H : Type*} {mΩ : MeasurableSpace Ω} [Nonempty Ω]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (Q_sqrt : U →L[ℝ] U)
    {T : ℝ≥0} (hT : 0 < T) {v₀ : H} (hv₀ : v₀ ≠ 0)
    (y : ℝ≥0 → ℝ≥0 → Ω → (U →L[ℝ] H)) :
    ¬ IsInSpaceM ℱ P Q_sqrt 0 T (fun s _ ↦ if s ≤ T / 2 then v₀ else 0) y := by
  intro hM
  rw [isInSpaceM_iff] at hM
  obtain ⟨ω₀⟩ := (inferInstance : Nonempty Ω)
  have hcont : ContinuousOn (fun s : ℝ≥0 ↦ if s ≤ T / 2 then v₀ else 0) (Set.Icc 0 T) :=
    hM.2.1 ω₀
  have hhalf_mem : T / 2 ∈ Set.Icc (0 : ℝ≥0) T := ⟨zero_le, NNReal.half_le_self T⟩
  have htend_at :
      Tendsto (fun s : ℝ≥0 ↦ if s ≤ T / 2 then v₀ else 0)
        (nhdsWithin (T / 2) (Set.Icc 0 T)) (𝓝 v₀) := by
    have h1 := hcont (T / 2) hhalf_mem
    simpa [ContinuousWithinAt, le_rfl] using h1
  let seq : ℕ → ℝ≥0 := fun n ↦ T / 2 + (T / 2) / ((n : ℝ≥0) + 1)
  have hseq_mem (n : ℕ) : seq n ∈ Set.Icc (0 : ℝ≥0) T := by
    refine ⟨zero_le, ?_⟩
    have hdiv : (T / 2) / ((n : ℝ≥0) + 1) ≤ T / 2 :=
      div_le_self zero_le (by norm_cast; omega)
    calc seq n ≤ T / 2 + T / 2 := add_le_add_right hdiv _
      _ = T := add_halves T
  have hseq_gt (n : ℕ) : ¬ seq n ≤ T / 2 := by
    rw [not_le]
    have hpos : (0 : ℝ≥0) < (T / 2) / ((n : ℝ≥0) + 1) :=
      div_pos (half_pos hT) (by positivity)
    exact lt_add_of_pos_right (T / 2) hpos
  have hseq_lim : Tendsto seq atTop (nhdsWithin (T / 2) (Set.Icc 0 T)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall hseq_mem)
    have hdiv_lim : Tendsto (fun n : ℕ ↦ (T / 2) / ((n : ℝ≥0) + 1)) atTop (𝓝 0) := by
      rw [← NNReal.tendsto_coe]
      push_cast
      exact tendsto_const_nhds.div_atTop
        (Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
    simpa [seq] using tendsto_const_nhds.add hdiv_lim
  have hv_lim : Tendsto (fun n : ℕ ↦ if seq n ≤ T / 2 then v₀ else 0) atTop (𝓝 v₀) :=
    htend_at.comp hseq_lim
  have hz_lim : Tendsto (fun n : ℕ ↦ if seq n ≤ T / 2 then v₀ else 0) atTop (𝓝 (0 : H)) := by
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ ?_)
    simp [hseq_gt n]
  exact hv₀ (tendsto_nhds_unique hv_lim hz_lim)

/-- **Negative check on `IsTraceClassWienerBasis`**: the identity operator on the
infinite-dimensional Hilbert space $\ell^2(\mathbb{N}, \mathbb{R})$ cannot be the covariance
operator of a `IsTraceClassWienerBasis`. -/
theorem not_isTraceClassWienerBasis_id_lp_nat
    {Ω κ : Type*} {mΩ : MeasurableSpace Ω}
    {mU : MeasurableSpace (lp (fun _ : ℕ ↦ ℝ) 2)}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (β : κ → ℝ≥0 → Ω → ℝ)
    (e : HilbertBasis κ ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) (eig : κ → ℝ)
    (Q_sqrt : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)
    (w : ℝ≥0 → Ω → lp (fun _ : ℕ ↦ ℝ) 2) :
    ¬ @IsTraceClassWienerBasis Ω (lp (fun _ : ℕ ↦ ℝ) 2) κ mΩ _ _ mU
        ℱ P β e eig (ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) Q_sqrt w :=
  fun hW ↦ ProbabilityTheory.not_exists_isFilteredQWiener_id_lp_nat ℱ P ⟨w, hW.wiener⟩

end NegativeChecks

end Papers.arxiv_2109_08950
