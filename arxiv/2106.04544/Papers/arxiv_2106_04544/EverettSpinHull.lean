module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Barrett, Isaac Goldbring,
   "Everettian mechanics with hyperfinitely many worlds", arXiv:2106.04544 (v1),
   https://arxiv.org/abs/2106.04544. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_04544.EverettLimiting
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import PaperLib.Analysis.Spectral.LebesgueDecomposition.SelfAdjoint
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Constructions

/-!
# Nonstandard Hull of Finitely Bounded Operators and Hyperfinite Spin Frequency

Formalizes the nonstandard hull `°B` of a finitely bounded internal self-adjoint operator
(`main.tex:410`), spectral-measure concentration at an eigenvalue of a bounded self-adjoint
operator, and the full hyperfinite spin-1/2 relative-frequency theorem on `⨂_{i=1}^K *ℂ²`
(`main.tex:464-472`) under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2106_04544

open Filter Set Submodule TopologicalSpace MeasureTheory TauCeti
open scoped Topology ENNReal InnerProductSpace ComplexConjugate

universe u v

/-! ### Part 1: Nonstandard hull of a finitely bounded internal self-adjoint operator -/

section FinitelyBoundedHull

variable {I : Type u} {U : Ultrafilter I}
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma finRep_coe' {H_hyp : HyperfiniteSubspace U H} (x : finSubmodule H_hyp) :
    (finRep x : Germ U.toFilter H) = x.1 := Quot.out_eq x.1

private lemma finRep_mem' {H_hyp : HyperfiniteSubspace U H} (x : finSubmodule H_hyp) :
    ∀ᶠ i in U.toFilter, finRep x i ∈ H_hyp.stage i :=
  (HyperfiniteSubspace.internalMem_coe _ _).mp ((finRep_coe' x).symm ▸ x.2.1)

private lemma finRep_fin' {H_hyp : HyperfiniteSubspace U H} (x : finSubmodule H_hyp) :
    ∃ M : ℝ, ∀ᶠ i in U.toFilter, ‖finRep x i‖ ≤ M :=
  isFiniteNorm_coe.mp ((finRep_coe' x).symm ▸ x.2.2)

/-- An internally self-adjoint operator `B` on `H_hyp` is **finitely bounded** (`main.tex:410`)
if its internal operator norm is bounded by some standard constant `C ≥ 0`. -/
def InternalSelfAdjointOp.IsFinitelyBounded {H_hyp : HyperfiniteSubspace U H}
    (B : InternalSelfAdjointOp H_hyp) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in U.toFilter, ∀ v : H_hyp.stage i, ‖B.op i v‖ ≤ C * ‖v‖

theorem InternalSelfAdjointOp.isFinitelyBounded_iff {H_hyp : HyperfiniteSubspace U H}
    (B : InternalSelfAdjointOp H_hyp) :
    B.IsFinitelyBounded ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in U.toFilter, ∀ v : H_hyp.stage i, ‖B.op i v‖ ≤ C * ‖v‖ :=
  Iff.rfl

/-- If `B` is finitely bounded, then `B` maps `fin(H_hyp)` into `fin(H_hyp)`. -/
theorem InternalSelfAdjointOp.applyGerm_isFiniteNorm {H_hyp : HyperfiniteSubspace U H}
    {B : InternalSelfAdjointOp H_hyp} (hB : B.IsFinitelyBounded) (x : finSubmodule H_hyp) :
    IsFiniteNorm U (B.applyGerm x) := by
  classical
  obtain ⟨C, hC_nn, hC⟩ := hB; obtain ⟨Mx, hMx⟩ := finRep_fin' x
  refine ⟨C * max Mx 0, ?_⟩
  filter_upwards [hC, finRep_mem' x, hMx] with i hCi hxi hMxi
  rw [B.applyFun_of_mem x hxi]
  exact (hCi ⟨finRep x i, hxi⟩).trans
    (mul_le_mul_of_nonneg_left (hMxi.trans (le_max_left Mx 0)) hC_nn)

private noncomputable def applyFinLM {H_hyp : HyperfiniteSubspace U H}
    (B : InternalSelfAdjointOp H_hyp) (hB : B.IsFinitelyBounded) :
    finSubmodule H_hyp →ₗ[ℂ] finSubmodule H_hyp where
  toFun x := ⟨B.applyGerm x, B.applyGerm_internalMem x, B.applyGerm_isFiniteNorm hB x⟩
  map_add' x y := by
    classical
    have hadd_ev : ∀ᶠ i in U.toFilter, finRep (x + y) i = finRep x i + finRep y i := by
      refine Germ.coe_eq.mp ?_; rw [finRep_coe' (x + y)]
      change x.1 + y.1 = ((fun i ↦ finRep x i + finRep y i) : Germ U.toFilter H)
      rw [← finRep_coe' x, ← finRep_coe' y]; rfl
    apply Subtype.ext; refine Germ.coe_eq.mpr ?_
    filter_upwards [finRep_mem' x, finRep_mem' y, finRep_mem' (x + y), hadd_ev] with
      i hxi hyi hxyi hadd
    have hBadd : (B.op i ⟨finRep (x + y) i, hxyi⟩ : H) =
        (B.op i ⟨finRep x i, hxi⟩ : H) + (B.op i ⟨finRep y i, hyi⟩ : H) := by
      rw [← Submodule.coe_add, ← map_add]; congr 2; exact Subtype.ext hadd
    rw [B.applyFun_of_mem (x + y) hxyi, B.applyFun_of_mem x hxi, B.applyFun_of_mem y hyi, hBadd]
  map_smul' c x := by
    classical
    have hsm_ev : ∀ᶠ i in U.toFilter, finRep (c • x) i = c • finRep x i := by
      refine Germ.coe_eq.mp ?_; rw [finRep_coe' (c • x)]
      change c • x.1 = ((fun i ↦ c • finRep x i) : Germ U.toFilter H)
      rw [← finRep_coe' x]; rfl
    apply Subtype.ext; refine Germ.coe_eq.mpr ?_
    filter_upwards [finRep_mem' x, finRep_mem' (c • x), hsm_ev] with i hxi hcxi hsm
    have hBsm : (B.op i ⟨finRep (c • x) i, hcxi⟩ : H) = c • (B.op i ⟨finRep x i, hxi⟩ : H) := by
      rw [← Submodule.coe_smul, ← map_smul]; congr 2; exact Subtype.ext hsm
    change B.applyFun (c • x) i = c • B.applyFun x i
    rw [B.applyFun_of_mem (c • x) hcxi, B.applyFun_of_mem x hxi, hBsm]

private lemma applyFinLM_mon {H_hyp : HyperfiniteSubspace U H}
    (B : InternalSelfAdjointOp H_hyp) (hB : B.IsFinitelyBounded)
    {x : finSubmodule H_hyp} (hx : x ∈ monSubmodule H_hyp) :
    applyFinLM B hB x ∈ monSubmodule H_hyp := by
  classical
  obtain ⟨C, _, hC⟩ := id hB
  rw [mem_monSubmodule_iff] at hx ⊢
  have hx' := isInfinitesimalNorm_coe.mp ((finRep_coe' x).symm ▸ hx)
  change IsInfinitesimalNorm U (B.applyGerm x)
  rw [InternalSelfAdjointOp.applyGerm_def, isInfinitesimalNorm_coe]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (by simpa using hx'.const_mul C)
  filter_upwards [hC, finRep_mem' x] with i hCi hxi
  rw [B.applyFun_of_mem x hxi]; exact hCi ⟨finRep x i, hxi⟩

/-- Nonstandard hull `°B : °H_hyp →L[ℂ] °H_hyp` of a finitely bounded `B` (`main.tex:410`). -/
noncomputable def InternalSelfAdjointOp.hullBoundedOp {H_hyp : HyperfiniteSubspace U H}
    (B : InternalSelfAdjointOp H_hyp) (hB : B.IsFinitelyBounded) :
    NonstandardHull H_hyp →L[ℂ] NonstandardHull H_hyp :=
  LinearMap.mkContinuous
    (Submodule.mapQ (monSubmodule H_hyp) (monSubmodule H_hyp) (applyFinLM B hB)
      (fun _ hx ↦ applyFinLM_mon B hB hx)) hB.choose (fun u ↦ by
      classical
      obtain ⟨x, rfl⟩ := toHull_surjective H_hyp u
      refine le_of_tendsto_of_tendsto (tendsto_norm_toHull (applyFinLM B hB x))
        ((tendsto_norm_toHull x).const_mul hB.choose) ?_
      filter_upwards [Germ.coe_eq.mp (finRep_coe' (applyFinLM B hB x)), hB.choose_spec.2,
        finRep_mem' x] with i hi hCi hxi
      rw [hi, B.applyFun_of_mem x hxi]
      exact hCi ⟨finRep x i, hxi⟩)

@[simp] theorem InternalSelfAdjointOp.hullBoundedOp_toHull {H_hyp : HyperfiniteSubspace U H}
    (B : InternalSelfAdjointOp H_hyp) (hB : B.IsFinitelyBounded) (x : finSubmodule H_hyp) :
    B.hullBoundedOp hB (toHull H_hyp x) =
      toHull H_hyp ⟨B.applyGerm x, B.applyGerm_internalMem x, B.applyGerm_isFiniteNorm hB x⟩ := by
  rfl

/-- The nonstandard hull `°B` of a finitely bounded internally self-adjoint operator is
self-adjoint on `°H_hyp` (`main.tex:410`). -/
theorem InternalSelfAdjointOp.isSelfAdjoint_hullBoundedOp
    (hU : U.toFilter.IsCountablyIncomplete) {H_hyp : HyperfiniteSubspace U H}
    (B : InternalSelfAdjointOp H_hyp) (hB : B.IsFinitelyBounded) :
    have : CompleteSpace (NonstandardHull H_hyp) := completeSpace_nonstandardHull hU H_hyp
    IsSelfAdjoint (B.hullBoundedOp hB) := by
  classical
  have : CompleteSpace (NonstandardHull H_hyp) := completeSpace_nonstandardHull hU H_hyp
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]; intro u v
  obtain ⟨x, rfl⟩ := toHull_surjective H_hyp u; obtain ⟨y, rfl⟩ := toHull_surjective H_hyp v
  change ⟪B.hullBoundedOp hB (toHull H_hyp x), toHull H_hyp y⟫_ℂ =
    ⟪toHull H_hyp x, B.hullBoundedOp hB (toHull H_hyp y)⟫_ℂ
  rw [B.hullBoundedOp_toHull hB x, B.hullBoundedOp_toHull hB y, inner_toHull_eq, inner_toHull_eq]
  let Bx := applyFinLM B hB x; let By := applyFinLM B hB y
  have hcongr : ∀ᶠ i in U.toFilter, ⟪finRep Bx i, finRep y i⟫_ℂ = ⟪finRep x i, finRep By i⟫_ℂ := by
    filter_upwards [B.eventually_isSymmetric, finRep_mem' x, finRep_mem' y,
      Germ.coe_eq.mp (finRep_coe' Bx), Germ.coe_eq.mp (finRep_coe' By)] with i hs hx hy hrx hry
    rw [hrx, hry, B.applyFun_of_mem x hx, B.applyFun_of_mem y hy]
    exact hs ⟨finRep x i, hx⟩ ⟨finRep y i, hy⟩
  exact tendsto_nhds_unique (tendsto_finInnerLim Bx y)
    ((tendsto_finInnerLim x By).congr' (hcongr.mono fun _ h ↦ h.symm))

/-- For a bounded self-adjoint operator `T` on a complex Hilbert space `E` and an eigenvector
`T v = lam • v` with `lam : ℝ`, the scalar spectral measure `ν^v` concentrates mass `‖v‖^2`
on `{lam}`. -/
theorem realSpectralPVM_diag_singleton_eq_norm_sq_of_eigenvector
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {T : E →L[ℂ] E} (hT : IsSelfAdjoint T) {lam : ℝ} {v : E} (hv : T v = (lam : ℂ) • v) :
    (T.realSpectralPVM hT).diag v {lam} = ENNReal.ofReal (‖v‖ ^ 2) := by
  let A : E →ₗ.[ℂ] E := (T : E →ₗ[ℂ] E).toPMap ⊤
  have hA : IsSelfAdjoint A := LinearPMap.isSelfAdjoint_toPMap_top hT
  let P := T.realSpectralPVM hT; let μ : Measure ℝ := P.diag v
  have hPVM : A.realSpectralPVM hA = P := LinearPMap.realSpectralPVM_toPMap_top hT
  have hμ_univ : μ Set.univ = ENNReal.ofReal (‖v‖ ^ 2) := by
    dsimp only [μ]; rw [P.diag_univ v, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg v)]
  have hnorm_sq : ∫ t : ℝ, t ^ 2 ∂μ = lam ^ 2 * ‖v‖ ^ 2 := by
    have h1 := A.norm_sq_apply_eq_integral_realSpectralPVM hA ⟨v, trivial⟩
    change ‖T v‖ ^ 2 = _ at h1
    rw [hPVM, hv, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs] at h1
    exact h1.symm
  have hint_t_real : ∫ t : ℝ, t ∂μ = lam * ‖v‖ ^ 2 := by
    have h1 := A.inner_self_apply_eq_integral_realSpectralPVM hA ⟨v, trivial⟩
    change ⟪v, T v⟫_ℂ = ∫ t : ℝ, (t : ℂ) ∂((A.realSpectralPVM hA).diag v) at h1
    rw [hPVM, hv, inner_smul_right, inner_self_eq_norm_sq_to_K] at h1
    have hof : (∫ t : ℝ, (t : ℂ) ∂μ) = ((∫ t : ℝ, t ∂μ : ℝ) : ℂ) := integral_ofReal
    rw [hof] at h1
    exact Complex.ofReal_injective (by simpa [Complex.ofReal_mul, Complex.ofReal_pow] using h1.symm)
  have hint_sq : Integrable (fun t : ℝ ↦ t ^ 2) μ := by
    have h1 := (A.mem_domain_iff_integrable_sq_realSpectralPVM hA v).mp trivial; rwa [hPVM] at h1
  have hint_t : Integrable (fun t : ℝ ↦ t) μ :=
    Integrable.mono' (hint_sq.add (integrable_const (1 : ℝ))) (by fun_prop)
      (Eventually.of_forall fun t ↦ by
        dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs]; nlinarith [sq_nonneg (|t| - 1), sq_abs t])
  have hint1 : Integrable (fun t : ℝ ↦ t ^ 2 - (2 * lam) * t) μ :=
    hint_sq.sub (hint_t.const_mul (2 * lam))
  have hexp : (fun t : ℝ ↦ (t - lam) ^ 2) = fun t : ℝ ↦ t ^ 2 - (2 * lam) * t + lam ^ 2 := by
    ext t; ring
  have hint_zero : ∫ t : ℝ, (t - lam) ^ 2 ∂μ = 0 := by
    rw [hexp, integral_add hint1 (integrable_const _),
      integral_sub hint_sq (hint_t.const_mul (2 * lam)), integral_const_mul,
      integral_const, smul_eq_mul, hnorm_sq, hint_t_real, P.diag_real_univ v]; ring
  have hae : (fun t : ℝ ↦ (t - lam) ^ 2) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
      (hexp ▸ hint1.add (integrable_const _))).mp hint_zero
  have hcompl0 : μ {lam}ᶜ = 0 := by
    rw [Filter.EventuallyEq, ae_iff] at hae
    refine measure_mono_null (fun t ht ↦ ?_) hae
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at ht
    simp only [Set.mem_ofPred_eq, Pi.zero_apply]; exact pow_ne_zero 2 (sub_ne_zero.mpr ht)
  have hadd : μ Set.univ = μ {lam} + μ {lam}ᶜ := by
    rw [← Set.union_compl_self {lam},
      measure_union disjoint_compl_right (measurableSet_singleton lam).compl]
  rw [hcompl0, add_zero] at hadd; exact hadd.symm.trans hμ_univ

end FinitelyBoundedHull

/-! ### Part 2: Hyperfinite spin tensor space `⨂_{j=1}^K *ℂ²`, state `|ψ⟩`, and operator `B` -/

section HyperfiniteSpinHull

variable {I : Type u}

/-- Ambient complex Hilbert space `ℓ²(ℕ → Bool, ℂ)` housing all finite spin-1/2 tensor
products `⨂_{j=1}^n ℂ²` via padded binary branch records. -/
noncomputable abbrev SpinAmbientHilbert := lp (fun _ : ℕ → Bool ↦ ℂ) 2

private lemma padSpinBranch_injective {n : ℕ} : Function.Injective (padSpinBranch (n := n)) := by
  intro x y hxy; ext j; have h := congrFun hxy j.1
  rw [padSpinBranch_apply, padSpinBranch_apply] at h
  split_ifs at h with hlt
  · exact h
  · exact False.elim (hlt j.2)

private noncomputable def spinBranchVec (n : ℕ) (x : Fin n → Bool) : SpinAmbientHilbert := by
  classical exact lp.single 2 (padSpinBranch x) (1 : ℂ)

private lemma inner_spinBranchVec (n : ℕ) (x y : Fin n → Bool) :
    ⟪spinBranchVec n x, spinBranchVec n y⟫_ℂ = if x = y then 1 else 0 := by
  classical
  dsimp only [spinBranchVec]; rw [lp.inner_single_left, lp.single_apply, Pi.single_apply]
  by_cases h : x = y
  · subst h; simp
  · have hne : padSpinBranch x ≠ padSpinBranch y := fun h' ↦ h (padSpinBranch_injective h')
    simp [h, hne]

/-- Finite-dimensional stage `⨂_{j=1}^n ℂ²` embedded in `SpinAmbientHilbert`. -/
noncomputable def spinStage (n : ℕ) : Submodule ℂ SpinAmbientHilbert :=
  Submodule.span ℂ (Set.range (spinBranchVec n))

private lemma finiteDimensional_spinStage (n : ℕ) : FiniteDimensional ℂ (spinStage n) :=
  FiniteDimensional.span_of_finite ℂ (Set.finite_range _)

/-- Canonical orthonormal basis `{|x⟩ : x : Fin n → Bool}` of `spinStage n`. -/
noncomputable def spinStageBasis (n : ℕ) : OrthonormalBasis (Fin n → Bool) ℂ (spinStage n) :=
  have : FiniteDimensional ℂ (spinStage n) := finiteDimensional_spinStage n
  let v : (Fin n → Bool) → spinStage n :=
    fun x ↦ ⟨spinBranchVec n x, Submodule.subset_span ⟨x, rfl⟩⟩
  OrthonormalBasis.mkOfOrthogonalEqBot (v := v)
    (⟨fun x ↦ by
        have hsq : ‖spinBranchVec n x‖ ^ 2 = 1 := by
          rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), inner_spinBranchVec]; simp
        change ‖spinBranchVec n x‖ = 1; nlinarith [norm_nonneg (spinBranchVec n x)],
      fun x y hxy ↦ by
        change ⟪spinBranchVec n x, spinBranchVec n y⟫_ℂ = 0
        rw [inner_spinBranchVec, ite_eq_right_iff.mpr fun h ↦ False.elim (hxy h)]⟩)
    (by
      have htop : Submodule.span ℂ (Set.range v) = ⊤ := by
        apply Submodule.map_injective_of_injective (spinStage n).injective_subtype
        rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype]; rfl
      rw [htop, Submodule.top_orthogonal_eq_bot])

private lemma spinStageBasis_norm_sum_sq (n : ℕ) (c : (Fin n → Bool) → ℂ) :
    ‖∑ x : Fin n → Bool, c x • spinStageBasis n x‖ ^ 2 = ∑ x : Fin n → Bool, ‖c x‖ ^ 2 := by
  classical
  have hrepr : ((spinStageBasis n).repr
      (∑ x : Fin n → Bool, c x • spinStageBasis n x)).ofLp = c := by
    ext x; simp only [map_sum, map_smul, (spinStageBasis n).repr_self]; simp [Pi.single_apply]
  rw [← (spinStageBasis n).repr.norm_map, PiLp.norm_sq_eq_of_L2, hrepr]

/-- Hyperfinite tensor space `⨂_{j=1}^K *ℂ²` (`main.tex:464`). -/
noncomputable def spinHyperfiniteSubspace (U : Ultrafilter I) (K : I → ℕ) :
    HyperfiniteSubspace U SpinAmbientHilbert where
  stage i := spinStage (K i)
  eventually_finiteDimensional := Eventually.of_forall fun i ↦ finiteDimensional_spinStage (K i)

/-- Finite-stage product spin state `|ψ_n⟩ = ∑_{x ∈ 2^n} α^{i_x} β^{n - i_x} |x⟩`. -/
noncomputable def stageSpinState (n : ℕ) (α β : ℂ) : spinStage n :=
  ∑ x : Fin n → Bool, (α ^ spinUpCount x * β ^ (n - spinUpCount x)) • spinStageBasis n x

private lemma norm_sq_stageSpinState (n : ℕ) {α β : ℂ} (hnorm : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) :
    ‖stageSpinState n α β‖ ^ 2 = 1 := by
  dsimp only [stageSpinState]; rw [spinStageBasis_norm_sum_sq]
  have hprod : ∀ x : Fin n → Bool, ‖α ^ spinUpCount x * β ^ (n - spinUpCount x)‖ ^ 2 =
      ∏ j : Fin n, if x j = true then ‖α‖ ^ 2 else ‖β‖ ^ 2 :=
    fun x ↦ spinBranchWeight_eq_prod α β x
  simp_rw [hprod]
  exact prod_weight_sum_eq_one (fun b : Bool ↦ if b then ‖α‖ ^ 2 else ‖β‖ ^ 2) (by simp [hnorm])

private lemma norm_stageSpinState (n : ℕ) {α β : ℂ} (hnorm : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) :
    ‖stageSpinState n α β‖ = 1 := by
  have hsq := norm_sq_stageSpinState n hnorm; nlinarith [norm_nonneg (stageSpinState n α β)]

/-- Hyperfinite product spin state `|ψ⟩ = ∑_{x ∈ 2^K} α^{i_x} β^{K - i_x} |x⟩` (`main.tex:464`). -/
noncomputable def spinStateFin (U : Ultrafilter I) (K : I → ℕ) {α β : ℂ}
    (hnorm : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) : finSubmodule (spinHyperfiniteSubspace U K) where
  val := ((fun i ↦ (stageSpinState (K i) α β : SpinAmbientHilbert)) :
    Germ U.toFilter SpinAmbientHilbert)
  property := ⟨Eventually.of_forall fun i ↦ (stageSpinState (K i) α β).2,
    ⟨1, Eventually.of_forall fun i ↦ le_of_eq (norm_stageSpinState (K i) hnorm)⟩⟩

theorem norm_toHull_spinStateFin (U : Ultrafilter I) (K : I → ℕ) {α β : ℂ}
    (hnorm : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) :
    ‖toHull (spinHyperfiniteSubspace U K) (spinStateFin U K hnorm)‖ = 1 := by
  have hrep : ∀ᶠ i in U.toFilter,
      finRep (spinStateFin U K hnorm) i = (stageSpinState (K i) α β : SpinAmbientHilbert) :=
    Germ.coe_eq.mp (finRep_coe' (spinStateFin U K hnorm))
  exact tendsto_nhds_unique (tendsto_norm_toHull (spinStateFin U K hnorm))
    (tendsto_const_nhds.congr' (hrep.mono fun i hi ↦ by
      dsimp only; rw [hi]; exact (norm_stageSpinState (K i) hnorm).symm))

theorem toHull_spinStateFin_ne_zero (U : Ultrafilter I) (K : I → ℕ) {α β : ℂ}
    (hnorm : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) :
    toHull (spinHyperfiniteSubspace U K) (spinStateFin U K hnorm) ≠ 0 := fun h0 ↦ by
  have h1 := norm_toHull_spinStateFin U K hnorm; rw [h0, norm_zero] at h1; exact zero_ne_one h1

/-- Stagewise relative-frequency diagonal operator `B_n |x⟩ = λ_x |x⟩` on `spinStage n`. -/
noncomputable def stageSpinFreqOp (n : ℕ) : spinStage n →ₗ[ℂ] spinStage n where
  toFun v := ∑ x : Fin n → Bool, ((spinFreq x : ℂ) * (spinStageBasis n).repr v x) •
    spinStageBasis n x
  map_add' u v := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [map_add, PiLp.add_apply, mul_add, add_smul]
  map_smul' c v := by
    rw [RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [map_smul, PiLp.smul_apply, smul_eq_mul, smul_smul]; congr 1; ring

private lemma stageSpinFreqOp_repr (n : ℕ) (v : spinStage n) (x : Fin n → Bool) :
    (spinStageBasis n).repr (stageSpinFreqOp n v) x =
      (spinFreq x : ℂ) * (spinStageBasis n).repr v x := by
  classical
  dsimp only [stageSpinFreqOp, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [map_sum, map_smul, (spinStageBasis n).repr_self]; simp [Pi.single_apply]

theorem stageSpinFreqOp_basis (n : ℕ) (x : Fin n → Bool) :
    stageSpinFreqOp n (spinStageBasis n x) = (spinFreq x : ℂ) • spinStageBasis n x := by
  classical
  dsimp only [stageSpinFreqOp, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [(spinStageBasis n).repr_self]; simp

private lemma stageSpinFreqOp_isSymmetric (n : ℕ) : (stageSpinFreqOp n).IsSymmetric := by
  intro u v
  rw [← (spinStageBasis n).repr.inner_map_map, ← (spinStageBasis n).repr.inner_map_map,
    PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [stageSpinFreqOp_repr, stageSpinFreqOp_repr, RCLike.inner_apply, RCLike.inner_apply]
  simp only [map_mul, Complex.conj_ofReal]; ring

private lemma norm_stageSpinFreqOp_le (n : ℕ) (v : spinStage n) :
    ‖stageSpinFreqOp n v‖ ≤ 1 * ‖v‖ := by
  rw [one_mul]
  have hsq : ‖stageSpinFreqOp n v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [← (spinStageBasis n).repr.norm_map (stageSpinFreqOp n v),
      ← (spinStageBasis n).repr.norm_map v, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    have hnn : 0 ≤ spinFreq x := by rw [spinFreq_def]; positivity
    have hle : spinFreq x ≤ 1 := by
      rw [spinFreq_def, spinUpCount_def]
      by_cases hn : n = 0
      · subst hn; simp
      · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))]
        exact_mod_cast (by simpa [Fintype.card_fin] using
          Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun j ↦ x j = true))
    have hsq1 : spinFreq x ^ 2 ≤ 1 := by nlinarith
    rw [stageSpinFreqOp_repr, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hnn, mul_pow]
    nlinarith [sq_nonneg ‖(spinStageBasis n).repr v x‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Internal self-adjoint relative-frequency operator `B` on `⨂_{j=1}^K *ℂ²` (`main.tex:464`). -/
noncomputable def spinFreqOp (U : Ultrafilter I) (K : I → ℕ) :
    InternalSelfAdjointOp (spinHyperfiniteSubspace U K) where
  op i := stageSpinFreqOp (K i)
  eventually_isSymmetric := Eventually.of_forall fun i ↦ stageSpinFreqOp_isSymmetric (K i)

/-- The internal frequency operator `B` is finitely bounded with operator norm `≤ 1`. -/
theorem isFinitelyBounded_spinFreqOp (U : Ultrafilter I) (K : I → ℕ) :
    (spinFreqOp U K).IsFinitelyBounded :=
  ⟨1, zero_le_one, Eventually.of_forall fun i v ↦ norm_stageSpinFreqOp_le (K i) v⟩

/-- Nonstandard hull `°B : °H_hyp →L[ℂ] °H_hyp` of `spinFreqOp U K` (`main.tex:466`). -/
noncomputable def spinFreqHullOp (U : Ultrafilter I) (K : I → ℕ) :
    NonstandardHull (spinHyperfiniteSubspace U K) →L[ℂ]
      NonstandardHull (spinHyperfiniteSubspace U K) :=
  (spinFreqOp U K).hullBoundedOp (isFinitelyBounded_spinFreqOp U K)

theorem isSelfAdjoint_spinFreqHullOp {U : Ultrafilter I} (hU : U.toFilter.IsCountablyIncomplete)
    (K : I → ℕ) :
    have : CompleteSpace (NonstandardHull (spinHyperfiniteSubspace U K)) :=
      completeSpace_nonstandardHull hU (spinHyperfiniteSubspace U K)
    IsSelfAdjoint (spinFreqHullOp U K) :=
  (spinFreqOp U K).isSelfAdjoint_hullBoundedOp hU (isFinitelyBounded_spinFreqOp U K)

private lemma stage_spinFreqOp_sub_norm_sq {n : ℕ} (hn : 1 ≤ n) {α β : ℂ}
    (hnorm : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) :
    ‖stageSpinFreqOp n (stageSpinState n α β) -
        ((‖α‖ ^ 2 : ℝ) : ℂ) • stageSpinState n α β‖ ^ 2 =
      ‖α‖ ^ 2 * (1 - ‖α‖ ^ 2) / (n : ℝ) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
  have hrepr_state : ∀ x : Fin n → Bool, (spinStageBasis n).repr (stageSpinState n α β) x =
      α ^ spinUpCount x * β ^ (n - spinUpCount x) := fun x ↦ by
    dsimp only [stageSpinState]; simp only [map_sum, map_smul, (spinStageBasis n).repr_self]
    simp [Pi.single_apply]
  rw [← (spinStageBasis n).repr.norm_map, PiLp.norm_sq_eq_of_L2]
  have hterm : ∀ x : Fin n → Bool,
      ‖(spinStageBasis n).repr (stageSpinFreqOp n (stageSpinState n α β) -
          ((‖α‖ ^ 2 : ℝ) : ℂ) • stageSpinState n α β) x‖ ^ 2 =
        (∏ j : Fin n, if x j = true then ‖α‖ ^ 2 else ‖β‖ ^ 2) *
          (((Finset.univ.filter fun j : Fin n ↦ x j ∈ ({true} : Finset Bool)).card : ℝ) -
            (n : ℝ) * (∑ b ∈ ({true} : Finset Bool), if b = true then ‖α‖ ^ 2 else ‖β‖ ^ 2)) ^ 2 /
          (n : ℝ) ^ 2 := fun x ↦ by
    rw [map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, stageSpinFreqOp_repr,
      hrepr_state, ← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, sq_abs, ← spinBranchWeight_eq_prod]
    rw [spinBranchWeight_def, spinFreq_def, spinUpCount_def]
    simp only [Finset.mem_singleton, Finset.sum_singleton, ↓reduceIte]
    have hdiff : ((Finset.univ.filter fun j : Fin n ↦ x j = true).card : ℝ) / (n : ℝ) - ‖α‖ ^ 2 =
        (((Finset.univ.filter fun j : Fin n ↦ x j = true).card : ℝ) - (n : ℝ) * ‖α‖ ^ 2) /
          (n : ℝ) := by field_simp [hn_pos.ne']
    rw [hdiff, div_pow]; ring
  simp_rw [hterm, ← Finset.sum_div]
  rw [prod_weight_count_variance (n := n)
    (fun b : Bool ↦ if b = true then ‖α‖ ^ 2 else ‖β‖ ^ 2) (by simp [hnorm]) ({true} : Finset Bool)]
  simp only [Finset.sum_singleton, ↓reduceIte]; field_simp [hn_pos.ne']

private lemma tendsto_stage_spinFreqOp_sub_norm_sq {U : Ultrafilter I} {K : I → ℕ}
    (hK : Tendsto K U.toFilter atTop) {α β : ℂ} (hnorm : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) :
    Tendsto (fun i ↦ ‖stageSpinFreqOp (K i) (stageSpinState (K i) α β) -
        ((‖α‖ ^ 2 : ℝ) : ℂ) • stageSpinState (K i) α β‖ ^ 2) U.toFilter (𝓝 0) :=
  (tendsto_const_nhds (x := ‖α‖ ^ 2 * (1 - ‖α‖ ^ 2)).div_atTop
    (tendsto_natCast_atTop_atTop.comp hK)).congr'
    ((tendsto_atTop.mp hK 1).mono fun _ hKi ↦ (stage_spinFreqOp_sub_norm_sq hKi hnorm).symm)

/-- **Hyperfinite spin eigenvector theorem (`main.tex:471-472`)**: for infinite `K ∈ *ℕ` and
`‖α‖^2 + ‖β‖^2 = 1`, `°|ψ⟩` is an eigenvector of `°B` with eigenvalue `‖α‖^2`. -/
theorem everett_hyperfinite_spin_hull_eigenvector {U : Ultrafilter I} {K : I → ℕ}
    (hK : Tendsto K U.toFilter atTop) {α β : ℂ} (hnorm : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) :
    spinFreqHullOp U K (toHull (spinHyperfiniteSubspace U K) (spinStateFin U K hnorm)) =
      ((‖α‖ ^ 2 : ℝ) : ℂ) • toHull (spinHyperfiniteSubspace U K) (spinStateFin U K hnorm) := by
  classical
  let H_hyp := spinHyperfiniteSubspace U K; let ψ := spinStateFin U K hnorm
  change (spinFreqOp U K).hullBoundedOp (isFinitelyBounded_spinFreqOp U K) (toHull H_hyp ψ) =
    ((‖α‖ ^ 2 : ℝ) : ℂ) • toHull H_hyp ψ
  rw [(spinFreqOp U K).hullBoundedOp_toHull, ← sub_eq_zero, ← (toHull H_hyp).map_smul,
    ← (toHull H_hyp).map_sub, toHull_eq_zero_iff, mem_monSubmodule_iff]
  change IsInfinitesimalNorm U ((spinFreqOp U K).applyGerm ψ - ((‖α‖ ^ 2 : ℝ) : ℂ) • ψ.1)
  have hsub_germ : (spinFreqOp U K).applyGerm ψ - ((‖α‖ ^ 2 : ℝ) : ℂ) • ψ.1 =
      ((fun i ↦ ((stageSpinFreqOp (K i) (stageSpinState (K i) α β) -
          ((‖α‖ ^ 2 : ℝ) : ℂ) • stageSpinState (K i) α β : spinStage (K i)) :
          SpinAmbientHilbert)) : Germ U.toFilter SpinAmbientHilbert) := by
    rw [← finRep_coe' ψ]; refine Germ.coe_eq.mpr ?_
    filter_upwards [finRep_mem' ψ, Germ.coe_eq.mp (finRep_coe' ψ)] with i hmem hri
    change (spinFreqOp U K).applyFun ψ i - ((‖α‖ ^ 2 : ℝ) : ℂ) • finRep ψ i = _
    rw [(spinFreqOp U K).applyFun_of_mem ψ hmem]
    have hsub_eq : (⟨finRep ψ i, hmem⟩ : spinStage (K i)) = stageSpinState (K i) α β :=
      Subtype.ext hri
    change (stageSpinFreqOp (K i) ⟨finRep ψ i, hmem⟩ : SpinAmbientHilbert) -
        ((‖α‖ ^ 2 : ℝ) : ℂ) • finRep ψ i = _
    rw [hsub_eq, hri, Submodule.coe_sub, Submodule.coe_smul]
  rw [hsub_germ, isInfinitesimalNorm_coe]
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp
    (tendsto_stage_spinFreqOp_sub_norm_sq hK hnorm)
  rw [Real.sqrt_zero] at hsqrt; exact hsqrt.congr fun i ↦ Real.sqrt_sq (norm_nonneg _)

/-- **Hyperfinite spin hull spectral-measure theorem (`main.tex:471`)**: `ν^{°|ψ⟩}({‖α‖^2}) = 1`. -/
theorem everett_hyperfinite_spin_hull_spectralMeasure {U : Ultrafilter I}
    (hU : U.toFilter.IsCountablyIncomplete) {K : I → ℕ} (hK : Tendsto K U.toFilter atTop)
    {α β : ℂ} (hnorm : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) :
    have : CompleteSpace (NonstandardHull (spinHyperfiniteSubspace U K)) :=
      completeSpace_nonstandardHull hU (spinHyperfiniteSubspace U K)
    ((spinFreqHullOp U K).realSpectralPVM (isSelfAdjoint_spinFreqHullOp hU K)).diag
      (toHull (spinHyperfiniteSubspace U K) (spinStateFin U K hnorm)) {‖α‖ ^ 2} = 1 := by
  have : CompleteSpace (NonstandardHull (spinHyperfiniteSubspace U K)) :=
    completeSpace_nonstandardHull hU (spinHyperfiniteSubspace U K)
  rw [realSpectralPVM_diag_singleton_eq_norm_sq_of_eigenvector
    (isSelfAdjoint_spinFreqHullOp hU K) (everett_hyperfinite_spin_hull_eigenvector hK hnorm),
    norm_toHull_spinStateFin U K hnorm, one_pow, ENNReal.ofReal_one]

private lemma stageSpectralWeight_ball_ge {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] {T : V →ₗ[ℂ] V} (hfd : FiniteDimensional ℂ V)
    (hsym : T.IsSymmetric) (v : V) (lam : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ‖v‖ ^ 2 - ‖T v - (lam : ℂ) • v‖ ^ 2 / ε ^ 2 ≤
      stageSpectralWeight T v {r : ℝ | |r - lam| < ε} := by
  classical
  have : FiniteDimensional ℂ V := hfd
  let n := Module.finrank ℂ V; let b := hsym.eigenvectorBasis rfl; let ev := hsym.eigenvalues rfl
  have hTv_repr : ∀ k : Fin n, b.repr (T v - (lam : ℂ) • v) k =
      ((ev k - lam : ℝ) : ℂ) * b.repr v k := fun k ↦ by
    rw [map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, b.repr_apply_apply,
      b.repr_apply_apply, ← hsym (b k) v, hsym.apply_eigenvectorBasis rfl k, inner_smul_left,
      RCLike.conj_ofReal, Complex.ofReal_sub, sub_mul]; rfl
  have hnorm_sq : ‖T v - (lam : ℂ) • v‖ ^ 2 = ∑ k : Fin n, ‖b.repr v k‖ ^ 2 * (ev k - lam) ^ 2 := by
    rw [← b.repr.norm_map, PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [hTv_repr k, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  have htail : stageSpectralWeight T v {r : ℝ | ε ≤ |r - lam|} ≤
      ‖T v - (lam : ℂ) • v‖ ^ 2 / ε ^ 2 := by
    rw [stageSpectralWeight_def, dite_eq_left_of_eq_true (eq_true ⟨hfd, hsym⟩),
      le_div_iff₀ (sq_pos_of_pos hε), Finset.sum_mul, hnorm_sq]
    refine (Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
      (by have h := pow_le_pow_left₀ hε.le (Finset.mem_filter.mp hk).2 2; rwa [sq_abs] at h)
      (sq_nonneg _)).trans (Finset.sum_le_univ_sum_of_nonneg fun k ↦ by positivity)
  have hdisj : Disjoint {r : ℝ | |r - lam| < ε} {r : ℝ | ε ≤ |r - lam|} :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦
      not_lt.mpr (Set.mem_ofPred_eq.mp h2) (Set.mem_ofPred_eq.mp h1)
  have hunion : {r : ℝ | |r - lam| < ε} ∪ {r : ℝ | ε ≤ |r - lam|} = Set.univ := by
    ext r; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]; exact lt_or_ge _ _
  have htot := stageSpectralWeight_union T v hdisj
  rw [hunion, stageSpectralWeight_univ hfd hsym v] at htot; linarith

/-- **Hyperfinite spin Loeb spectral-measure theorem (`main.tex:471`)**: the Loeb spectral
measure of `(spinFreqOp U K, spinStateFin U K hnorm)` assigns measure `1` to `st⁻¹({‖α‖^2})`. -/
theorem everett_hyperfinite_spin_loebSpectralMeasure {U : Ultrafilter I}
    (hU : U.toFilter.IsCountablyIncomplete) {K : I → ℕ} (hK : Tendsto K U.toFilter atTop)
    {α β : ℂ} (hnorm : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) :
    loebSpectralMeasure hU (spinFreqOp U K) (spinStateFin U K hnorm)
      (stdPartPreimage U {‖α‖ ^ 2}) = 1 := by
  classical
  let : MeasurableSpace (Germ U.toFilter ℝ) := loebMeasurableSpace U ℝ
  let μ := loebSpectralMeasure hU (spinFreqOp U K) (spinStateFin U K hnorm)
  let E : ℕ → U.InternalSet ℝ := fun m ↦
    ((fun _ : I ↦ {r : ℝ | |r - ‖α‖ ^ 2| < 1 / ((m + 1 : ℕ) : ℝ)}) : U.InternalSet ℝ)
  have hpre_eq : stdPartPreimage U {‖α‖ ^ 2} = ⋂ m : ℕ, (E m).toSet := by
    ext r; refine Germ.inductionOn r fun f ↦ ?_
    rw [stdPartPreimage_def]
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, exists_eq_left,
      Set.mem_iInter, E, Ultrafilter.InternalSet.mem_toSet_iff, Ultrafilter.internalMem_coe]
    rw [infinitesimallyClose_real_const_iff]
    refine ⟨fun h m ↦ h (1 / ((m + 1 : ℕ) : ℝ)) (by positivity), fun h ε hε ↦ ?_⟩
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    have hm' : 1 / ((m + 1 : ℕ) : ℝ) < ε := by simpa [Nat.cast_add, Nat.cast_one] using hm
    exact (h m).mono fun i hi ↦ hi.trans hm'
  have hE_meas : ∀ m : ℕ, MeasurableSet (E m).toSet :=
    fun m ↦ MeasurableSpace.measurableSet_generateFrom ⟨E m, rfl⟩
  have hE_anti : Antitone (fun m : ℕ ↦ (E m).toSet) := fun m n hmn r ↦
    Germ.inductionOn r fun f hf ↦ by
      simp only [E, Ultrafilter.InternalSet.mem_toSet_iff, Ultrafilter.internalMem_coe,
        Set.mem_ofPred_eq] at hf ⊢
      exact hf.mono fun i hi ↦ hi.trans_le (by gcongr)
  have hE_one : ∀ m : ℕ, μ (E m).toSet = 1 := fun m ↦ by
    let ε : ℝ := 1 / ((m + 1 : ℕ) : ℝ); have hε : 0 < ε := by positivity
    change loebSpectralMeasure hU (spinFreqOp U K) (spinStateFin U K hnorm) (E m).toSet = 1
    rw [loebSpectralMeasure_internalSet, ← ENNReal.ofReal_one]; congr 1
    have hrep_ψ : ∀ᶠ i in U.toFilter, vecGermRep (spinStateFin U K hnorm) i =
        (stageSpinState (K i) α β : SpinAmbientHilbert) :=
      Germ.coe_eq.mp (Quot.out_eq (spinStateFin U K hnorm).1)
    let g : I → ℝ := fun i ↦
      if hv : vecGermRep (spinStateFin U K hnorm) i ∈ (spinHyperfiniteSubspace U K).stage i then
        stageSpectralWeight ((spinFreqOp U K).op i)
          ⟨vecGermRep (spinStateFin U K hnorm) i, hv⟩ (intSetRep (E m) i)
      else 0
    have hlow : ∀ᶠ i in U.toFilter,
        1 - ‖stageSpinFreqOp (K i) (stageSpinState (K i) α β) -
              ((‖α‖ ^ 2 : ℝ) : ℂ) • stageSpinState (K i) α β‖ ^ 2 / ε ^ 2 ≤ g i := by
      filter_upwards [Germ.coe_eq.mp (intSetRep_coe_eq (E m)), hrep_ψ] with i hEi hψi
      have hmem : vecGermRep (spinStateFin U K hnorm) i ∈ (spinHyperfiniteSubspace U K).stage i :=
        hψi ▸ (stageSpinState (K i) α β).2
      have hsub : (⟨vecGermRep (spinStateFin U K hnorm) i, hmem⟩ : spinStage (K i)) =
          stageSpinState (K i) α β := Subtype.ext hψi
      dsimp only [g]; rw [dite_eq_left_of_eq_true (eq_true hmem), hEi]
      change _ ≤ stageSpectralWeight (stageSpinFreqOp (K i))
        ⟨vecGermRep (spinStateFin U K hnorm) i, hmem⟩ {r : ℝ | |r - ‖α‖ ^ 2| < ε}
      rw [hsub, ← norm_sq_stageSpinState (K i) hnorm]
      exact stageSpectralWeight_ball_ge (finiteDimensional_spinStage (K i))
        (stageSpinFreqOp_isSymmetric (K i)) (stageSpinState (K i) α β) (‖α‖ ^ 2) hε
    have hhigh : ∀ᶠ i in U.toFilter, g i ≤ 1 := by
      filter_upwards [hrep_ψ] with i hψi
      dsimp only [g]; split_ifs with hv
      · refine (stageSpectralWeight_le_norm_sq _ _ _).trans (le_of_eq ?_)
        change ‖vecGermRep (spinStateFin U K hnorm) i‖ ^ 2 = 1
        rw [hψi]; exact norm_sq_stageSpinState (K i) hnorm
      · exact zero_le_one
    have hlim_low : Tendsto (fun i ↦ 1 - ‖stageSpinFreqOp (K i) (stageSpinState (K i) α β) -
          ((‖α‖ ^ 2 : ℝ) : ℂ) • stageSpinState (K i) α β‖ ^ 2 / ε ^ 2) U.toFilter (𝓝 1) := by
      have h0 := (tendsto_stage_spinFreqOp_sub_norm_sq hK hnorm).div_const (ε ^ 2)
      rw [zero_div] at h0; simpa using tendsto_const_nhds.sub h0
    have hlim_g := tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_low tendsto_const_nhds hlow hhigh
    exact tendsto_nhds_unique (tendsto_nhds_limUnder ⟨1, hlim_g⟩) hlim_g
  rw [hpre_eq, hE_anti.measure_iInter (fun m ↦ (hE_meas m).nullMeasurableSet)
    ⟨0, by rw [hE_one 0]; exact ENNReal.one_ne_top⟩, iInf_congr hE_one]; exact iInf_const

/-- **Full hyperfinite Everett spin-1/2 relative-frequency theorem (`main.tex:470-472`)**:
for an infinite hypernatural `K ∈ *ℕ` and `‖α‖^2 + ‖β‖^2 = 1`, the Loeb branch measure, Loeb
spectral measure, hull scalar spectral measure, and hull eigenvector property hold at `‖α‖^2`. -/
theorem everett_hyperfinite_spin_relative_frequency_full {U : Ultrafilter I}
    (hU : U.toFilter.IsCountablyIncomplete) {K : I → ℕ} (hK : Tendsto K U.toFilter atTop)
    {α β : ℂ} (hnorm : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) :
    have : CompleteSpace (NonstandardHull (spinHyperfiniteSubspace U K)) :=
      completeSpace_nonstandardHull hU (spinHyperfiniteSubspace U K)
    everettSpinLoebMeasure U hU K hnorm (everettSpinTypicalSet K α) = 1 ∧
    loebSpectralMeasure hU (spinFreqOp U K) (spinStateFin U K hnorm)
      (stdPartPreimage U {‖α‖ ^ 2}) = 1 ∧
    ((spinFreqHullOp U K).realSpectralPVM (isSelfAdjoint_spinFreqHullOp hU K)).diag
      (toHull (spinHyperfiniteSubspace U K) (spinStateFin U K hnorm)) {‖α‖ ^ 2} = 1 ∧
    toHull (spinHyperfiniteSubspace U K) (spinStateFin U K hnorm) ≠ 0 ∧
    spinFreqHullOp U K (toHull (spinHyperfiniteSubspace U K) (spinStateFin U K hnorm)) =
      ((‖α‖ ^ 2 : ℝ) : ℂ) • toHull (spinHyperfiniteSubspace U K) (spinStateFin U K hnorm) :=
  ⟨everett_hyperfinite_spin_relative_frequency hU hK hnorm,
   everett_hyperfinite_spin_loebSpectralMeasure hU hK hnorm,
   everett_hyperfinite_spin_hull_spectralMeasure hU hK hnorm,
   toHull_spinStateFin_ne_zero U K hnorm, everett_hyperfinite_spin_hull_eigenvector hK hnorm⟩

/-- Unconditional non-degenerate witness on `I = ℕ`, `U = Ultrafilter.of atTop`, `K = id`,
and `α = β = 1 / √2` (`‖α‖^2 = 1 / 2`). -/
theorem everett_spin_hull_witness :
    let U : Ultrafilter ℕ := Ultrafilter.of atTop
    let hU : U.toFilter.IsCountablyIncomplete :=
      (isCountablyIncomplete_iff_exists_tendsto_atTop U).mpr ⟨id, Ultrafilter.of_le atTop⟩
    let α : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
    let hnorm : ‖α‖ ^ 2 + ‖α‖ ^ 2 = 1 := by
      have hsq : ‖α‖ ^ 2 = (1 / 2 : ℝ) := by
        dsimp only [α]; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, one_pow,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      linarith
    have : CompleteSpace (NonstandardHull (spinHyperfiniteSubspace U id)) :=
      completeSpace_nonstandardHull hU (spinHyperfiniteSubspace U id)
    everettSpinLoebMeasure U hU id hnorm (everettSpinTypicalSet id α) = 1 ∧
    loebSpectralMeasure hU (spinFreqOp U id) (spinStateFin U id hnorm)
      (stdPartPreimage U {‖α‖ ^ 2}) = 1 ∧
    ((spinFreqHullOp U id).realSpectralPVM (isSelfAdjoint_spinFreqHullOp hU id)).diag
      (toHull (spinHyperfiniteSubspace U id) (spinStateFin U id hnorm)) {‖α‖ ^ 2} = 1 ∧
    toHull (spinHyperfiniteSubspace U id) (spinStateFin U id hnorm) ≠ 0 ∧
    spinFreqHullOp U id (toHull (spinHyperfiniteSubspace U id) (spinStateFin U id hnorm)) =
      ((‖α‖ ^ 2 : ℝ) : ℂ) • toHull (spinHyperfiniteSubspace U id) (spinStateFin U id hnorm) := by
  intro U hU α hnorm
  exact everett_hyperfinite_spin_relative_frequency_full hU (Ultrafilter.of_le atTop) hnorm

end HyperfiniteSpinHull

end Papers.arxiv_2106_04544
