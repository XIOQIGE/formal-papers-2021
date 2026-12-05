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

public import Papers.arxiv_2106_04544.FaithfulModel

/-!
# Properties of Natural Extensions, Hyperreal Unitary Dynamics, and Faithful Models

Formalizes the remaining structural properties from Sections 4.1–4.3 and Section 5 of Barrett and
Goldbring (`main.tex:338, 360, 386, 404, 438, 506, 508-511`):

## Main declarations

* `Papers.arxiv_2106_04544.HyperfiniteSubspace.naturalExtensionOp_applyGerm_projFin`:
  `T_{H_hyp}(E_{H_hyp} φ) = E_{H_hyp}(T φ)` for `φ ∈ M`.
* `Papers.arxiv_2106_04544.HyperfiniteSubspace.naturalExtension_infinitesimallyClose`:
  `T_{H_hyp} φ ≈ T φ` for `φ ∈ M` (`main.tex:360`).
* `Papers.arxiv_2106_04544.HyperfiniteSubspace.stageNaturalExt_infinitesimallyClose`:
  stagewise form of `T_{H_hyp} φ ≈ T φ` without symmetry (`main.tex:360`).
* `Papers.arxiv_2106_04544.InternalSelfAdjointOp.internalUnitaryHyper`:
  internal unitary evolution `V_t = e^{-it B}` defined for all hyperreal times `t ∈ *ℝ`
  (`main.tex:338, 386, 508`), with standard-time agreement, internal membership, group laws, and
  internal norm preservation.
* `Papers.arxiv_2106_04544.IsFaithfulModel.loebSpectralMeasure_spectrum_eq_one`:
  in a faithful model, `μ_L^{A_hyp, φ}(st⁻¹(σ(A))) = 1` for unit nearstandard `φ` (`main.tex:404`).
* `Papers.arxiv_2106_04544.IsFaithfulModel.loebSpectralMeasure_finHyperreal_eq_one`:
  in a faithful model, `μ_L^{A_hyp, φ}(fin(*ℝ)) = 1` for unit nearstandard `φ` (`main.tex:511`).
* `Papers.arxiv_2106_04544.InternalSelfAdjointOp.internalUnitary_nearstandard_close`,
  `Papers.arxiv_2106_04544.InternalSelfAdjointOp.internalUnitary_isNearstandard`,
  `Papers.arxiv_2106_04544.InternalSelfAdjointOp.stdPart_internalUnitary`:
  nearstandard states remain nearstandard under internal unitary evolution with
  `st(V_t x) = U_t(st(x))` (`main.tex:438, 509-511`).
* `Papers.arxiv_2106_04544.stageNaturalExt_eigenvector_sub_orthogonal`:
  orthogonality of `A v - λ v` to `V` for eigenvectors `v` of `stageNaturalExt A V`
  (`main.tex:506`).
* `Papers.arxiv_2106_04544.faithfulModel_properties_witness`:
  unconditional non-degenerate witness on `EuclideanSpace ℂ (Fin 2)`.

## Source correspondence

* Section 4.1 (`main.tex:338`), Section 4.2 (`main.tex:386`), Section 5 (`main.tex:508`):
  `InternalSelfAdjointOp.internalUnitaryHyper` and its group/isometry properties.
* Section 4.2 (`main.tex:360`): `HyperfiniteSubspace.naturalExtension_infinitesimallyClose`,
  `HyperfiniteSubspace.stageNaturalExt_infinitesimallyClose`.
* Section 4.2 (`main.tex:404`): `IsFaithfulModel.loebSpectralMeasure_spectrum_eq_one`.
* Section 4.2 (`main.tex:438`), Section 5 (`main.tex:509-511`):
  `InternalSelfAdjointOp.internalUnitary_nearstandard_close`,
  `InternalSelfAdjointOp.internalUnitary_isNearstandard`,
  `InternalSelfAdjointOp.stdPart_internalUnitary`,
  `IsFaithfulModel.loebSpectralMeasure_finHyperreal_eq_one`.
* Section 5 (`main.tex:506`): `stageNaturalExt_eigenvector_sub_orthogonal`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_04544

open Filter Set Submodule TopologicalSpace MeasureTheory TauCeti
open scoped Topology ENNReal InnerProductSpace LinearPMap

universe u v

section FaithfulModelProperties

variable {I : Type u} {U : Ultrafilter I}
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-! ### Infinitesimal closeness of natural extensions on the core (`main.tex:360`) -/

/-- For `φ ∈ M`, applying the natural extension `T_{H_hyp}` to `E_{H_hyp} φ` equals
`E_{H_hyp}(T φ)`. -/
theorem HyperfiniteSubspace.naturalExtensionOp_applyGerm_projFin
    {H_hyp : HyperfiniteSubspace U H} {M : Submodule ℂ H}
    (hadapt : H_hyp.IsAdaptedTo M)
    {T : H →ₗ.[ℂ] H} (hsym : T.IsFormalAdjoint T) (hTM : M ≤ T.domain)
    {φ : H} (hφ : φ ∈ M) :
    (H_hyp.naturalExtensionOp hadapt hsym hTM).applyGerm (projFin H_hyp φ) =
      H_hyp.proj ((T ⟨φ, hTM hφ⟩ : H) : Germ U.toFilter H) := by
  rw [InternalSelfAdjointOp.applyGerm_def,
    show ((T ⟨φ, hTM hφ⟩ : H) : Germ U.toFilter H) =
      ((fun _ : I ↦ T ⟨φ, hTM hφ⟩) : Germ U.toFilter H) from rfl,
    HyperfiniteSubspace.proj_coe]
  refine Germ.coe_eq.mpr ?_
  have hrep : ∀ᶠ i in U.toFilter,
      finRep (projFin H_hyp φ) i = stageProj (H_hyp.stage i) φ :=
    Germ.coe_eq.mp (finRep_coe (projFin H_hyp φ))
  filter_upwards [H_hyp.eventually_finiteDimensional, hadapt.1 φ hφ, hadapt.2, hrep] with
    i hfd hφi hiM hrepi
  have : FiniteDimensional ℂ (H_hyp.stage i) := hfd
  have hproj_φ : finRep (projFin H_hyp φ) i = φ := by
    rw [hrepi, stageProj_of_finiteDimensional hfd]
    exact congrArg Subtype.val
      ((H_hyp.stage i).orthogonalProjectionOnto_mem_subspace_eq_self (⟨φ, hφi⟩ : H_hyp.stage i))
  have hmem : finRep (projFin H_hyp φ) i ∈ H_hyp.stage i := by
    rw [hproj_φ]; exact hφi
  rw [InternalSelfAdjointOp.applyFun_of_mem _ _ hmem,
    HyperfiniteSubspace.naturalExtensionOp_op,
    HyperfiniteSubspace.naturalExtension_apply,
    coe_stageNaturalExt_apply hfd (hiM.trans hTM)]
  congr 2
  exact Subtype.ext hproj_φ

/-- **Natural extension approximation on `M` (`main.tex:360`)**: for a dense subspace `M ≤ D(T)`
and an adapted hyperfinite-dimensional subspace `H_hyp`, `T_{H_hyp}(E_{H_hyp} φ) ≈ T φ` for every
`φ ∈ M`. -/
theorem HyperfiniteSubspace.naturalExtension_infinitesimallyClose
    {H_hyp : HyperfiniteSubspace U H} {M : Submodule ℂ H}
    (hM_dense : Dense (M : Set H)) (hadapt : H_hyp.IsAdaptedTo M)
    {T : H →ₗ.[ℂ] H} (hsym : T.IsFormalAdjoint T) (hTM : M ≤ T.domain)
    {φ : H} (hφ : φ ∈ M) :
    U.InfinitesimallyClose
      ((H_hyp.naturalExtensionOp hadapt hsym hTM).applyGerm (projFin H_hyp φ))
      ((T ⟨φ, hTM hφ⟩ : H) : Germ U.toFilter H) := by
  rw [H_hyp.naturalExtensionOp_applyGerm_projFin hadapt hsym hTM hφ]
  exact H_hyp.proj_infinitesimallyClose hM_dense hadapt (T ⟨φ, hTM hφ⟩)

/-- **Natural extension approximation without symmetry (`main.tex:360`)**: for any operator
`T : H →ₗ.[ℂ] H` with `M ≤ D(T)`, dense `M`, adapted `H_hyp`, and `φ ∈ M`, the stagewise natural
extension `T_{H_hyp} φ` is infinitesimally close to `T φ`. -/
theorem HyperfiniteSubspace.stageNaturalExt_infinitesimallyClose
    {H_hyp : HyperfiniteSubspace U H} {M : Submodule ℂ H}
    (hM_dense : Dense (M : Set H)) (hadapt : H_hyp.IsAdaptedTo M)
    {T : H →ₗ.[ℂ] H} (hTM : M ≤ T.domain) {φ : H} (hφ : φ ∈ M) :
    U.InfinitesimallyClose
      ((fun i ↦ by
        classical
        exact if h : φ ∈ H_hyp.stage i then
          (stageNaturalExt T (H_hyp.stage i) ⟨φ, h⟩ : H)
        else 0 : I → H) : Germ U.toFilter H)
      ((T ⟨φ, hTM hφ⟩ : H) : Germ U.toFilter H) := by
  classical
  have heq :
      ((fun i ↦ if h : φ ∈ H_hyp.stage i then
          (stageNaturalExt T (H_hyp.stage i) ⟨φ, h⟩ : H)
        else 0 : I → H) : Germ U.toFilter H) =
      H_hyp.proj ((T ⟨φ, hTM hφ⟩ : H) : Germ U.toFilter H) := by
    rw [show ((T ⟨φ, hTM hφ⟩ : H) : Germ U.toFilter H) =
        ((fun _ : I ↦ T ⟨φ, hTM hφ⟩) : Germ U.toFilter H) from rfl,
      HyperfiniteSubspace.proj_coe]
    refine Germ.coe_eq.mpr ?_
    filter_upwards [H_hyp.eventually_finiteDimensional, hadapt.1 φ hφ, hadapt.2] with
      i hfd hφi hiM
    rw [dite_eq_left_of_eq_true (eq_true hφi),
      coe_stageNaturalExt_apply hfd (hiM.trans hTM)]
  rw [heq]
  exact H_hyp.proj_infinitesimallyClose hM_dense hadapt (T ⟨φ, hTM hφ⟩)

/-! ### Internal unitary evolution for hyperreal times `t ∈ *ℝ` (`main.tex:338, 386, 508`) -/

private lemma stageUnitaryVec_zero_of_mem' {V : Submodule ℂ H} {T : V →ₗ[ℂ] V}
    (hfd : FiniteDimensional ℂ V) (hsym : T.IsSymmetric) {v : H} (hv : v ∈ V) :
    stageUnitaryVec T 0 v = v := by
  rw [stageUnitaryVec_of_mem T 0 hv, stageUnitaryExp_zero hfd hsym]

private lemma norm_stageUnitaryVec_eq_of_mem' {V : Submodule ℂ H} {T : V →ₗ[ℂ] V}
    (hfd : FiniteDimensional ℂ V) (hsym : T.IsSymmetric) (t : ℝ) {v : H} (hv : v ∈ V) :
    ‖stageUnitaryVec T t v‖ = ‖v‖ := by
  rw [stageUnitaryVec_of_mem T t hv]
  exact norm_stageUnitaryExp_eq hfd hsym t ⟨v, hv⟩

private lemma stageUnitaryVec_add' {V : Submodule ℂ H} {T : V →ₗ[ℂ] V}
    (hfd : FiniteDimensional ℂ V) (hsym : T.IsSymmetric) (s t : ℝ) (v : H) :
    stageUnitaryVec T (s + t) v = stageUnitaryVec T s (stageUnitaryVec T t v) := by
  have : FiniteDimensional ℂ V := hfd
  have hval1 : stageUnitaryVec T (s + t) v =
      (stageUnitaryExp (s + t) T (V.orthogonalProjectionOnto v) : H) :=
    stageUnitaryVec_eq_proj_exp T (s + t) v hfd
  have hval2 : stageUnitaryVec T t v =
      (stageUnitaryExp t T (V.orthogonalProjectionOnto v) : H) :=
    stageUnitaryVec_eq_proj_exp T t v hfd
  have hsub : (⟨stageUnitaryVec T t v, stageUnitaryVec_mem T t v⟩ : V) =
      stageUnitaryExp t T (V.orthogonalProjectionOnto v) :=
    Subtype.ext hval2
  rw [stageUnitaryVec_of_mem T s (stageUnitaryVec_mem T t v), hval1, hsub]
  exact congrArg Subtype.val (stageUnitaryExp_add hfd hsym s t _)

/-- Internal unitary evolution `V_t = e^{-it B}` defined for all hyperreal times
`t : Germ U.toFilter ℝ` (`main.tex:338, 386, 508`). -/
@[expose]
noncomputable def InternalSelfAdjointOp.internalUnitaryHyper
    {H_hyp : HyperfiniteSubspace U H} (B : InternalSelfAdjointOp H_hyp)
    (t : Germ U.toFilter ℝ) (x : Germ U.toFilter H) : Germ U.toFilter H :=
  Quotient.liftOn₂ t x
    (fun tf xf ↦ ((fun i : I ↦ stageUnitaryVec (B.op i) (tf i) (xf i)) : Germ U.toFilter H))
    (fun _ _ _ _ ht hx ↦ Germ.coe_eq.mpr <| by
      filter_upwards [ht, hx] with i hti hxi
      rw [hti, hxi])

@[simp]
theorem InternalSelfAdjointOp.internalUnitaryHyper_coe {H_hyp : HyperfiniteSubspace U H}
    (B : InternalSelfAdjointOp H_hyp) (tf : I → ℝ) (xf : I → H) :
    B.internalUnitaryHyper (tf : Germ U.toFilter ℝ) (xf : Germ U.toFilter H) =
      ((fun i : I ↦ stageUnitaryVec (B.op i) (tf i) (xf i)) : Germ U.toFilter H) :=
  rfl

/-- At standard real times `t : ℝ`, `internalUnitaryHyper` agrees with `internalUnitary`. -/
theorem InternalSelfAdjointOp.internalUnitaryHyper_const {H_hyp : HyperfiniteSubspace U H}
    (B : InternalSelfAdjointOp H_hyp) (t : ℝ) (x : Germ U.toFilter H) :
    B.internalUnitaryHyper (t : Germ U.toFilter ℝ) x = B.internalUnitary t x := by
  refine Germ.inductionOn x fun xf ↦ ?_
  rfl

/-- The hyperreal internal unitary evolution preserves internal membership in `H_hyp`. -/
theorem InternalSelfAdjointOp.internalUnitaryHyper_internalMem {H_hyp : HyperfiniteSubspace U H}
    (B : InternalSelfAdjointOp H_hyp) (t : Germ U.toFilter ℝ) (x : Germ U.toFilter H) :
    H_hyp.InternalMem (B.internalUnitaryHyper t x) := by
  refine Germ.inductionOn₂ t x fun tf xf ↦ ?_
  rw [B.internalUnitaryHyper_coe, HyperfiniteSubspace.internalMem_coe]
  exact Eventually.of_forall fun i ↦ stageUnitaryVec_mem (B.op i) (tf i) (xf i)

/-- At `t = 0`, `V_0 x = x` for every internal element `x ∈ᵢ H_hyp`. -/
theorem InternalSelfAdjointOp.internalUnitaryHyper_zero {H_hyp : HyperfiniteSubspace U H}
    (B : InternalSelfAdjointOp H_hyp) {x : Germ U.toFilter H} (hx : H_hyp.InternalMem x) :
    B.internalUnitaryHyper 0 x = x := by
  revert hx
  refine Germ.inductionOn x fun xf hxf ↦ ?_
  rw [HyperfiniteSubspace.internalMem_coe] at hxf
  change B.internalUnitaryHyper ((fun _ : I ↦ (0 : ℝ)) : Germ U.toFilter ℝ)
    (xf : Germ U.toFilter H) = (xf : Germ U.toFilter H)
  rw [B.internalUnitaryHyper_coe]
  refine Germ.coe_eq.mpr ?_
  filter_upwards [H_hyp.eventually_finiteDimensional, B.eventually_isSymmetric, hxf] with
    i hfd hsym hxi
  exact stageUnitaryVec_zero_of_mem' hfd hsym hxi

/-- One-parameter group law `V_{s + t} x = V_s (V_t x)` for all hyperreal times `s, t ∈ *ℝ`. -/
theorem InternalSelfAdjointOp.internalUnitaryHyper_add {H_hyp : HyperfiniteSubspace U H}
    (B : InternalSelfAdjointOp H_hyp) (s t : Germ U.toFilter ℝ) (x : Germ U.toFilter H) :
    B.internalUnitaryHyper (s + t) x =
      B.internalUnitaryHyper s (B.internalUnitaryHyper t x) := by
  refine Germ.inductionOn₃ s t x fun sf tf xf ↦ ?_
  rw [← Germ.coe_add, B.internalUnitaryHyper_coe, B.internalUnitaryHyper_coe,
    B.internalUnitaryHyper_coe]
  refine Germ.coe_eq.mpr ?_
  filter_upwards [H_hyp.eventually_finiteDimensional, B.eventually_isSymmetric] with i hfd hsym
  exact stageUnitaryVec_add' hfd hsym (sf i) (tf i) (xf i)

/-- Internal unitarity: `‖V_t x‖² = ‖x‖²` in `*ℝ` for all `t ∈ *ℝ` and `x ∈ᵢ H_hyp`. -/
theorem InternalSelfAdjointOp.internalNormSq_internalUnitaryHyper
    {H_hyp : HyperfiniteSubspace U H} (B : InternalSelfAdjointOp H_hyp)
    (t : Germ U.toFilter ℝ) {x : Germ U.toFilter H} (hx : H_hyp.InternalMem x) :
    internalNormSq (B.internalUnitaryHyper t x) = internalNormSq x := by
  revert hx
  refine Germ.inductionOn₂ t x fun tf xf hxf ↦ ?_
  rw [HyperfiniteSubspace.internalMem_coe] at hxf
  rw [B.internalUnitaryHyper_coe, internalNormSq_coe, internalNormSq_coe]
  refine Germ.coe_eq.mpr ?_
  filter_upwards [H_hyp.eventually_finiteDimensional, B.eventually_isSymmetric, hxf] with
    i hfd hsym hxi
  rw [norm_stageUnitaryVec_eq_of_mem' hfd hsym (tf i) hxi]

/-! ### Loeb spectral probability on `st⁻¹(σ(A))` and `fin(*ℝ)` (`main.tex:404, 511`) -/

private lemma diag_univ_eq_one_of_norm_eq_one [CompleteSpace H]
    (P : ProjValMeasure ℝ H) {ψ : H} (hψ : ‖ψ‖ = 1) :
    P.diag ψ Set.univ = 1 := by
  have hreal : (P.diag ψ).real Set.univ = 1 := by
    rw [P.diag_real_univ ψ, hψ, one_pow]
  rw [MeasureTheory.measureReal_def] at hreal
  have hne : P.diag ψ Set.univ ≠ ⊤ := MeasureTheory.measure_ne_top _ _
  have := congrArg ENNReal.ofReal hreal
  simpa [ENNReal.ofReal_toReal hne] using this

/-- **Concentration on the standard spectrum (`main.tex:404`)**: in a faithful model, for any
nearstandard unit state `φ ∈ ns(H_hyp)` (`‖st(φ)‖ = 1`), the Loeb spectral probability of landing
infinitely close to `σ(A)` is `1`. -/
theorem IsFaithfulModel.loebSpectralMeasure_spectrum_eq_one [CompleteSpace H]
    {hU : U.toFilter.IsCountablyIncomplete} {H_hyp : HyperfiniteSubspace U H}
    {A_hyp H_op_hyp : InternalSelfAdjointOp H_hyp}
    {A H_op : H →ₗ.[ℂ] H} {hA : IsSelfAdjoint A} {hH : IsSelfAdjoint H_op}
    (hFaith : IsFaithfulModel hU A_hyp H_op_hyp hA hH)
    {φ : Germ U.toFilter H} (hx : IsNearstandard H_hyp φ)
    (hunit : ‖stdPart H_hyp hx‖ = 1) :
    loebSpectralMeasure hU A_hyp ⟨φ, hx.1, hx.isFiniteNorm⟩
      (stdPartPreimage U {t : ℝ | (t : ℂ) ∈ A.spectrum}) = 1 := by
  let S : Set ℝ := {t : ℝ | (t : ℂ) ∈ A.spectrum}
  have hspec_eq : A.spectrum = A.resolventSetᶜ := by
    ext z
    simp
  have hspec_closed : IsClosed A.spectrum :=
    hspec_eq ▸ A.isOpen_resolventSet.isClosed_compl
  have hS_closed : IsClosed S :=
    hspec_closed.preimage Complex.continuous_ofReal
  have hS_meas : MeasurableSet S := hS_closed.measurableSet
  rw [hFaith.loeb_spectral_eq hx hS_meas]
  let P := A.realSpectralPVM hA
  let ψ := stdPart H_hyp hx
  have hproj_compl : P.proj Sᶜ hS_meas.compl = 0 :=
    LinearPMap.realSpectralPVM_proj_eq_zero_of_disjoint_spectrum hA hS_meas.compl
      disjoint_compl_left
  have hdiag_compl : P.diag ψ Sᶜ = 0 := by
    have hreal : (P.diag ψ).real Sᶜ = 0 := by
      rw [MeasureTheory.measureReal_def, ← P.norm_sq_proj_apply Sᶜ hS_meas.compl ψ,
        hproj_compl, zero_apply, norm_zero, sq, mul_zero]
    exact (MeasureTheory.measureReal_eq_zero_iff (MeasureTheory.measure_ne_top _ _)).mp hreal
  have hadd : P.diag ψ S + P.diag ψ Sᶜ = P.diag ψ Set.univ :=
    measure_add_measure_compl hS_meas
  rw [hdiag_compl, add_zero] at hadd
  exact hadd.trans (diag_univ_eq_one_of_norm_eq_one P hunit)

/-- **Finite-eigenvalue probability one (`main.tex:511`)**: in a faithful model, for any
nearstandard unit state `φ ∈ ns(H_hyp)` (`‖st(φ)‖ = 1`), the Loeb spectral probability of
measuring a finite hyperreal eigenvalue in `fin(*ℝ)` is `1`. -/
theorem IsFaithfulModel.loebSpectralMeasure_finHyperreal_eq_one [CompleteSpace H]
    {hU : U.toFilter.IsCountablyIncomplete} {H_hyp : HyperfiniteSubspace U H}
    {A_hyp H_op_hyp : InternalSelfAdjointOp H_hyp}
    {A H_op : H →ₗ.[ℂ] H} {hA : IsSelfAdjoint A} {hH : IsSelfAdjoint H_op}
    (hFaith : IsFaithfulModel hU A_hyp H_op_hyp hA hH)
    {φ : Germ U.toFilter H} (hx : IsNearstandard H_hyp φ)
    (hunit : ‖stdPart H_hyp hx‖ = 1) :
    loebSpectralMeasure hU A_hyp ⟨φ, hx.1, hx.isFiniteNorm⟩ (FinHyperreal U) = 1 := by
  rw [← stdPartPreimage_univ U, hFaith.loeb_spectral_eq hx MeasurableSet.univ]
  exact diag_univ_eq_one_of_norm_eq_one (A.realSpectralPVM hA) hunit

/-! ### Preservation of nearstandardness under internal dynamics (`main.tex:438, 509-511`) -/

private lemma norm_stageUnitaryVec_sub_le_of_mem {V : Submodule ℂ H} {T : V →ₗ[ℂ] V}
    (hfd : FiniteDimensional ℂ V) (hsym : T.IsSymmetric) (t : ℝ)
    {u : H} (hu : u ∈ V) (v : H) :
    ‖stageUnitaryVec T t u - stageUnitaryVec T t v‖ ≤ ‖u - v‖ := by
  have : FiniteDimensional ℂ V := hfd
  have h1 : stageUnitaryVec T t u = (stageUnitaryExp t T ⟨u, hu⟩ : H) :=
    stageUnitaryVec_of_mem T t hu
  have h2 : stageUnitaryVec T t v = (stageUnitaryExp t T (V.orthogonalProjectionOnto v) : H) := by
    rw [← stageUnitaryVec_eq_stageProj hfd v t,
      stageUnitaryVec_of_mem T t (by
        rw [stageProj_of_finiteDimensional hfd]; exact (V.orthogonalProjectionOnto v).2)]
    congr 2
    apply Subtype.ext
    exact stageProj_of_finiteDimensional hfd v
  rw [h1, h2, ← Submodule.coe_sub, ← map_sub]
  change ‖stageUnitaryExp t T (⟨u, hu⟩ - V.orthogonalProjectionOnto v)‖ ≤ ‖u - v‖
  rw [norm_stageUnitaryExp_eq hfd hsym]
  have hproj_eq : (⟨u, hu⟩ : V) - V.orthogonalProjectionOnto v =
      V.orthogonalProjectionOnto (u - v) := by
    rw [map_sub, V.orthogonalProjectionOnto_mem_subspace_eq_self ⟨u, hu⟩]
  rw [hproj_eq]
  exact V.norm_orthogonalProjectionOnto_apply_le (u - v)

/-- **Nearstandard dynamics agreement (`main.tex:438, 509`)**: if `B` is a hull extension of `H_op`,
then for any nearstandard state `x ∈ ns(H_hyp)` and any standard time `t : ℝ`,
`V_t x ≈ U_t (st(x))`. -/
theorem InternalSelfAdjointOp.internalUnitary_nearstandard_close [CompleteSpace H]
    {H_hyp : HyperfiniteSubspace U H} {B : InternalSelfAdjointOp H_hyp}
    {M : Submodule ℂ H} {hM_dense : Dense (M : Set H)} {hadapt : H_hyp.IsAdaptedTo M}
    {H_op : H →ₗ.[ℂ] H} (hH : IsSelfAdjoint H_op)
    (hExt : B.IsHullExtensionOf hM_dense hadapt H_op)
    {x : Germ U.toFilter H} (hx : IsNearstandard H_hyp x) (t : ℝ) :
    U.InfinitesimallyClose
      (B.internalUnitary t x)
      ((ProjValMeasure.pvmUnitaryGroup (H_op.realSpectralPVM hH) (-t) (stdPart H_hyp hx) : H) :
        Germ U.toFilter H) := by
  let φ := stdPart H_hyp hx
  let Uφ := ProjValMeasure.pvmUnitaryGroup (H_op.realSpectralPVM hH) (-t) φ
  let f : I → H := Quot.out x
  have hf : (f : Germ U.toFilter H) = x := Quot.out_eq x
  have hf_mem : ∀ᶠ i in U.toFilter, f i ∈ H_hyp.stage i := by
    have h := hx.1
    rwa [← hf, HyperfiniteSubspace.internalMem_coe] at h
  have hf_tend : Tendsto (fun i ↦ ‖f i - φ‖) U.toFilter (𝓝 0) := by
    have hclose := stdPart_infinitesimallyClose hx
    rw [U.infinitesimallyClose_iff] at hclose
    obtain ⟨g, hg1, hg2⟩ := hclose
    have hg : g = φ := U.eq_of_mem_monadSet hg2 (U.const_mem_monadSet φ)
    rw [hg, ← hf, U.coe_mem_monadSet_iff_tendsto_nhds, tendsto_iff_norm_sub_tendsto_zero] at hg1
    exact hg1
  have hU_tend : Tendsto (fun i ↦ ‖stageUnitaryVec (B.op i) t φ - Uφ‖) U.toFilter (𝓝 0) := by
    have hclose := B.internalUnitary_infinitesimallyClose hH hExt φ t
    rw [U.infinitesimallyClose_iff] at hclose
    obtain ⟨g, hg1, hg2⟩ := hclose
    have hg : g = Uφ := U.eq_of_mem_monadSet hg2 (U.const_mem_monadSet Uφ)
    rw [hg] at hg1
    change B.internalUnitary t ((fun _ : I ↦ φ) : Germ U.toFilter H) ∈ U.monadSet Uφ at hg1
    rwa [B.internalUnitary_coe, U.coe_mem_monadSet_iff_tendsto_nhds,
      tendsto_iff_norm_sub_tendsto_zero] at hg1
  rw [U.infinitesimallyClose_iff]
  refine ⟨Uφ, ?_, U.const_mem_monadSet Uφ⟩
  rw [← hf, B.internalUnitary_coe, U.coe_mem_monadSet_iff_tendsto_nhds,
    tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (by simpa only [add_zero] using hf_tend.add hU_tend)
  filter_upwards [H_hyp.eventually_finiteDimensional, B.eventually_isSymmetric, hf_mem] with
    i hfd hsym hfi
  calc ‖stageUnitaryVec (B.op i) t (f i) - Uφ‖
      ≤ ‖stageUnitaryVec (B.op i) t (f i) - stageUnitaryVec (B.op i) t φ‖ +
          ‖stageUnitaryVec (B.op i) t φ - Uφ‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖f i - φ‖ + ‖stageUnitaryVec (B.op i) t φ - Uφ‖ :=
        add_le_add (norm_stageUnitaryVec_sub_le_of_mem hfd hsym t hfi φ) le_rfl

/-- **Preservation of nearstandardness under internal dynamics (`main.tex:438`)**: if `B` is a
hull extension of `H_op` and `x ∈ ns(H_hyp)` is nearstandard, then `V_t x ∈ ns(H_hyp)` for every
standard time `t : ℝ`. -/
theorem InternalSelfAdjointOp.internalUnitary_isNearstandard [CompleteSpace H]
    {H_hyp : HyperfiniteSubspace U H} {B : InternalSelfAdjointOp H_hyp}
    {M : Submodule ℂ H} {hM_dense : Dense (M : Set H)} {hadapt : H_hyp.IsAdaptedTo M}
    {H_op : H →ₗ.[ℂ] H} (hH : IsSelfAdjoint H_op)
    (hExt : B.IsHullExtensionOf hM_dense hadapt H_op)
    {x : Germ U.toFilter H} (hx : IsNearstandard H_hyp x) (t : ℝ) :
    IsNearstandard H_hyp (B.internalUnitary t x) :=
  ⟨B.internalUnitary_internalMem t x,
    ProjValMeasure.pvmUnitaryGroup (H_op.realSpectralPVM hH) (-t) (stdPart H_hyp hx),
    B.internalUnitary_nearstandard_close hH hExt hx t⟩

/-- Standard part of a nearstandard state evolved by `V_t`:
`st(V_t x) = U_t(st(x))` (`main.tex:438, 509-511`). -/
theorem InternalSelfAdjointOp.stdPart_internalUnitary [CompleteSpace H]
    {H_hyp : HyperfiniteSubspace U H} {B : InternalSelfAdjointOp H_hyp}
    {M : Submodule ℂ H} {hM_dense : Dense (M : Set H)} {hadapt : H_hyp.IsAdaptedTo M}
    {H_op : H →ₗ.[ℂ] H} (hH : IsSelfAdjoint H_op)
    (hExt : B.IsHullExtensionOf hM_dense hadapt H_op)
    {x : Germ U.toFilter H} (hx : IsNearstandard H_hyp x) (t : ℝ) :
    stdPart H_hyp (B.internalUnitary_isNearstandard hH hExt hx t) =
      ProjValMeasure.pvmUnitaryGroup (H_op.realSpectralPVM hH) (-t) (stdPart H_hyp hx) := by
  have h1 := stdPart_infinitesimallyClose (B.internalUnitary_isNearstandard hH hExt hx t)
  have h2 := B.internalUnitary_nearstandard_close hH hExt hx t
  rw [U.infinitesimallyClose_iff] at h1 h2
  obtain ⟨g₁, hg₁, hg₁'⟩ := h1
  obtain ⟨g₂, hg₂, hg₂'⟩ := h2
  have heq₁ : g₁ = stdPart H_hyp (B.internalUnitary_isNearstandard hH hExt hx t) :=
    U.eq_of_mem_monadSet hg₁' (U.const_mem_monadSet _)
  have heq₂ : g₂ =
      ProjValMeasure.pvmUnitaryGroup (H_op.realSpectralPVM hH) (-t) (stdPart H_hyp hx) :=
    U.eq_of_mem_monadSet hg₂' (U.const_mem_monadSet _)
  rw [heq₁] at hg₁
  rw [heq₂] at hg₂
  exact U.eq_of_mem_monadSet hg₁ hg₂

/-! ### Eigenstate orthogonality property (`main.tex:506`) -/

/-- **Orthogonality of residual `A v - λ v` to `V` (`main.tex:506`)**: if `v ∈ V` is an eigenvector
of the finite-dimensional compression `stageNaturalExt A V` with eigenvalue `lam`, then
`A v - lam • v` is orthogonal to every vector `w ∈ V`. -/
theorem stageNaturalExt_eigenvector_sub_orthogonal
    {A : H →ₗ.[ℂ] H} {V : Submodule ℂ H} (hfd : FiniteDimensional ℂ V)
    (hV : V ≤ A.domain) {v : V} {lam : ℝ}
    (heig : stageNaturalExt A V v = (lam : ℂ) • v) (w : V) :
    ⟪(w : H), A ⟨v, hV v.2⟩ - (lam : ℂ) • (v : H)⟫_ℂ = 0 := by
  have : FiniteDimensional ℂ V := hfd
  have hproj : V.orthogonalProjectionOnto (A ⟨v, hV v.2⟩) = (lam : ℂ) • v := by
    rwa [stageNaturalExt_apply hfd hV v] at heig
  rw [inner_sub_right, ← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left w (A ⟨v, hV v.2⟩),
    Submodule.coe_inner, hproj, Submodule.coe_smul, sub_self]

end FaithfulModelProperties

/-! ### Unconditional non-degenerate witness -/

/-- Unconditional non-degenerate witness on `EuclideanSpace ℂ (Fin 2)` with `T = A = id` on
`M = ⊤`, `U = Ultrafilter.of atTop`, constant hyperfinite subspace `stage _ = ⊤`, and unit
vector `φ = EuclideanSpace.single 0 1`, verifying `IsFaithfulModel`,
`internalUnitary_isNearstandard`, `loebSpectralMeasure_spectrum_eq_one`, and
`loebSpectralMeasure_finHyperreal_eq_one`. -/
theorem faithfulModel_properties_witness :
    let E := EuclideanSpace ℂ (Fin 2)
    let U : Ultrafilter ℕ := Ultrafilter.of atTop
    let A : E →ₗ.[ℂ] E := (LinearMap.id : E →ₗ[ℂ] E).toPMap ⊤
    let H_hyp : HyperfiniteSubspace U E :=
      { stage := fun _ ↦ ⊤
        eventually_finiteDimensional := Eventually.of_forall fun _ ↦ inferInstance }
    let φ : E := EuclideanSpace.single (0 : Fin 2) (1 : ℂ)
    ∃ (hU : U.toFilter.IsCountablyIncomplete) (hadapt : H_hyp.IsAdaptedTo ⊤)
      (hA : IsSelfAdjoint A) (hcore : A.HasCore ⊤)
      (hx : IsNearstandard H_hyp (φ : Germ U.toFilter E)),
      let A_hyp := H_hyp.naturalExtensionOp hadapt hA.isFormalAdjoint hcore.le_domain
      Nontrivial E ∧
      ‖φ‖ = 1 ∧
      stdPart H_hyp hx = φ ∧
      IsFaithfulModel hU A_hyp A_hyp hA hA ∧
      U.InfinitesimallyClose
        (A_hyp.applyGerm (projFin H_hyp φ))
        ((A ⟨φ, hcore.le_domain trivial⟩ : E) : Germ U.toFilter E) ∧
      (∀ t : ℝ, IsNearstandard H_hyp (A_hyp.internalUnitary t (φ : Germ U.toFilter E))) ∧
      loebSpectralMeasure hU A_hyp ⟨(φ : Germ U.toFilter E), hx.1, hx.isFiniteNorm⟩
        (stdPartPreimage U {t : ℝ | (t : ℂ) ∈ A.spectrum}) = 1 ∧
      loebSpectralMeasure hU A_hyp ⟨(φ : Germ U.toFilter E), hx.1, hx.isFiniteNorm⟩
        (FinHyperreal U) = 1 := by
  intro E U A H_hyp φ
  have hU : U.toFilter.IsCountablyIncomplete :=
    (isCountablyIncomplete_iff_exists_tendsto_atTop U).mpr ⟨id, Ultrafilter.of_le atTop⟩
  have hadapt : H_hyp.IsAdaptedTo ⊤ :=
    ⟨fun _ _ ↦ Eventually.of_forall fun _ ↦ trivial, Eventually.of_forall fun _ ↦ le_rfl⟩
  have hA : IsSelfAdjoint A :=
    LinearPMap.isSelfAdjoint_toPMap_top (T := ContinuousLinearMap.id ℂ E)
      (by simpa only [ContinuousLinearMap.one_def] using (IsSelfAdjoint.one (R := E →L[ℂ] E)))
  have hcore : A.HasCore ⊤ := hA.isClosed.closure_eq ▸ A.closureHasCore
  have hM_dense : Dense ((⊤ : Submodule ℂ E) : Set E) := by
    rw [Submodule.top_coe]
    exact dense_univ
  have hclose : U.InfinitesimallyClose (φ : Germ U.toFilter E) (φ : Germ U.toFilter E) :=
    U.infinitesimallyClose_iff.mpr ⟨φ, U.const_mem_monadSet φ, U.const_mem_monadSet φ⟩
  let hx : IsNearstandard H_hyp (φ : Germ U.toFilter E) := ⟨hadapt.1 φ trivial, φ, hclose⟩
  have hst : stdPart H_hyp hx = φ := by
    have h1 := stdPart_infinitesimallyClose hx
    rw [U.infinitesimallyClose_iff] at h1
    obtain ⟨g, hg1, hg2⟩ := h1
    exact (U.eq_of_mem_monadSet hg2 (U.const_mem_monadSet (stdPart H_hyp hx))).symm.trans
      (U.eq_of_mem_monadSet hg1 (U.const_mem_monadSet φ))
  have hφ_norm : ‖φ‖ = 1 := EuclideanSpace.orthonormal_single.1 (0 : Fin 2)
  have hunit : ‖stdPart H_hyp hx‖ = 1 := by rw [hst, hφ_norm]
  have hExt :
      (H_hyp.naturalExtensionOp hadapt hA.isFormalAdjoint hcore.le_domain).IsHullExtensionOf
        hM_dense hadapt A :=
    H_hyp.naturalExtension_isHullExtensionOf hM_dense hadapt hA hcore
  have hFaith :
      IsFaithfulModel hU
        (H_hyp.naturalExtensionOp hadapt hA.isFormalAdjoint hcore.le_domain)
        (H_hyp.naturalExtensionOp hadapt hA.isFormalAdjoint hcore.le_domain) hA hA :=
    isFaithfulModel_of_common_core hU (hM_dense := hM_dense) hadapt hA hA hcore hcore
  refine ⟨hU, hadapt, hA, hcore, hx, inferInstance, hφ_norm, hst, hFaith,
    H_hyp.naturalExtension_infinitesimallyClose hM_dense hadapt hA.isFormalAdjoint
      hcore.le_domain trivial,
    fun t ↦ (H_hyp.naturalExtensionOp hadapt hA.isFormalAdjoint
      hcore.le_domain).internalUnitary_isNearstandard hA hExt hx t,
    hFaith.loebSpectralMeasure_spectrum_eq_one hx hunit,
    hFaith.loebSpectralMeasure_finHyperreal_eq_one hx hunit⟩

end Papers.arxiv_2106_04544
