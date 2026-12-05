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

public import PaperLib.Analysis.Complex.Hypercomplex
public import PaperLib.Analysis.UnboundedOperator.EssentialSelfAdjoint
public import PaperLib.Analysis.UnboundedOperator.SpectralTheorem
public import PaperLib.ModelTheory.Saturation.NonstandardExtension
public import PaperLib.ModelTheory.Saturation.TopologicalMonad
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Topology.Algebra.Module.LinearPMap
import PaperLib.ModelTheory.Saturation.SIntegrability
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Hyperfinite-Dimensional Subspaces and Natural Extensions

Formalizes hyperfinite-dimensional subspaces of nonstandard Hilbert spaces, adaptedness to a
dense subspace, infinitesimal proximity of internal orthogonal projections, symmetry of natural
extensions, and approximate internal eigenvalues for self-adjoint operators with a core.

## Main declarations

* `Papers.arxiv_2106_04544.HyperfiniteSubspace`: hyperfinite-dimensional internal subspace of an
  ultrapower of a complex Hilbert space.
* `Papers.arxiv_2106_04544.HyperfiniteSubspace.IsAdaptedTo`: adaptedness of `H_hyp` to a dense
  subspace `M` (`M ⊆ H_hyp ⊆ *M`).
* `Papers.arxiv_2106_04544.exists_adapted_hyperfiniteSubspace`: existence of an adapted
  hyperfinite-dimensional subspace via `Ultrafilter.directedUltrafilter`.
* `Papers.arxiv_2106_04544.HyperfiniteSubspace.proj_infinitesimallyClose`: `E_{H_hyp} |φ⟩ ≈ |φ⟩`
  for all standard vectors `φ : H`.
* `Papers.arxiv_2106_04544.HyperfiniteSubspace.naturalExtension_isSymmetric`: symmetry and
  internal self-adjointness of the natural extension `T_{H_hyp}`.
* `Papers.arxiv_2106_04544.HyperfiniteSubspace.exists_internalEigenvalue_infinitesimallyClose`:
  every real spectral value `λ ∈ σ(T)` of a self-adjoint operator `T` with core `M` is
  infinitely close to an internal eigenvalue `λ'` of `T_{H_hyp}`.
* `Papers.arxiv_2106_04544.counterexample_appev_without_core`: concrete counterexample showing
  that the core hypothesis is necessary for approximate internal eigenvalues.

## Source correspondence

* Section 4.2, Definition (`main.tex:344-346`): `HyperfiniteSubspace.IsAdaptedTo`.
* Section 4.2, Lemma (`main.tex:350-352`): `exists_adapted_hyperfiniteSubspace`.
* Section 4.2, Lemma (`main.tex:356-358`): `HyperfiniteSubspace.proj_infinitesimallyClose`.
* Section 4.2, Lemma (`main.tex:362-364`): `HyperfiniteSubspace.naturalExtension_isSymmetric`.
* Section 4.2, Proposition `` (`main.tex:368-370`):
  `HyperfiniteSubspace.exists_internalEigenvalue_infinitesimallyClose`.

## Formalization notes

* In Section 4.2 (`main.tex:368-370`), Proposition `` is stated under the hypotheses
  that `T` is symmetric and `M ⊆ D(T)` is dense, omitting the hypotheses that `T` is self-adjoint
  and `M` is a core of `T` (as in Raab 2004, Proposition 2). Without `M` being a core of `T`,
  the conclusion can fail even when `T` is self-adjoint and `M` is dense in `D(T)`.
-/

@[expose] public section

open Filter Set Submodule TopologicalSpace
open scoped Topology ENNReal InnerProductSpace LinearPMap

namespace Papers.arxiv_2106_04544

universe u v

/-! ### Stagewise finite-dimensional projections and natural extensions -/

section Stagewise

variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Ambient orthogonal projection onto `V : Submodule ℂ H` when `V` is finite-dimensional,
and `0` otherwise. -/
noncomputable def stageProj (V : Submodule ℂ H) : H →L[ℂ] H := by
  classical
  exact if hfd : FiniteDimensional ℂ V then
    have : FiniteDimensional ℂ V := hfd
    V.subtypeL.comp V.orthogonalProjectionOnto
  else 0

theorem stageProj_of_finiteDimensional {V : Submodule ℂ H} (hfd : FiniteDimensional ℂ V) (x : H) :
    stageProj V x = (V.orthogonalProjectionOnto x : H) := by
  classical
  have : FiniteDimensional ℂ V := hfd
  rw [stageProj, dite_eq_left_of_eq_true (eq_true hfd), ContinuousLinearMap.comp_apply,
    Submodule.coe_subtypeL]
  rfl

theorem norm_stageProj_sub_le_of_mem {V : Submodule ℂ H} (hfd : FiniteDimensional ℂ V)
    (x : H) {y : H} (hy : y ∈ V) :
    ‖stageProj V x - x‖ ≤ ‖y - x‖ := by
  have : FiniteDimensional ℂ V := hfd
  rw [stageProj_of_finiteDimensional hfd]
  let p : V := V.orthogonalProjectionOnto x
  let u : V := ⟨y, hy⟩ - p
  have horth : ⟪(p : H) - x, (u : H)⟫_ℂ = 0 := by
    rw [inner_sub_left]
    exact sub_eq_zero.mpr (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right u x)
  have hpyth : ‖((p : H) - x) + (u : H)‖ ^ 2 = ‖(p : H) - x‖ ^ 2 + ‖(u : H)‖ ^ 2 := by
    rw [@norm_add_sq ℂ, horth, map_zero, mul_zero, add_zero]
  have hsum_eq : ((p : H) - x) + (u : H) = y - x := by
    change ((p : H) - x) + (y - (p : H)) = y - x
    abel
  rw [hsum_eq] at hpyth
  have hsq : ‖(p : H) - x‖ ^ 2 ≤ ‖y - x‖ ^ 2 := by linarith [sq_nonneg ‖(u : H)‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Stagewise natural extension `E_V ∘ (T ↾ V)` on a finite-dimensional subspace `V ≤ T.domain`. -/
noncomputable def stageNaturalExt (T : H →ₗ.[ℂ] H) (V : Submodule ℂ H) : V →ₗ[ℂ] V := by
  classical
  exact if h : FiniteDimensional ℂ V ∧ V ≤ T.domain then
    have : FiniteDimensional ℂ V := h.1
    { toFun := fun v ↦ V.orthogonalProjectionOnto (T ⟨v, h.2 v.2⟩)
      map_add' := fun u v ↦ by
        rw [← map_add]
        congr 1
        exact T.map_add ⟨u, h.2 u.2⟩ ⟨v, h.2 v.2⟩
      map_smul' := fun c v ↦ by
        simp only [RingHom.id_apply, ← map_smul]
        congr 1
        exact T.map_smul c ⟨v, h.2 v.2⟩ }
  else 0

theorem stageNaturalExt_apply {T : H →ₗ.[ℂ] H} {V : Submodule ℂ H}
    (hfd : FiniteDimensional ℂ V) (hV : V ≤ T.domain) (v : V) :
    stageNaturalExt T V v =
      (have : FiniteDimensional ℂ V := hfd; V.orthogonalProjectionOnto (T ⟨v, hV v.2⟩)) := by
  classical
  have : FiniteDimensional ℂ V := hfd
  rw [stageNaturalExt, dite_eq_left_of_eq_true (eq_true ⟨hfd, hV⟩)]
  rfl

theorem coe_stageNaturalExt_apply {T : H →ₗ.[ℂ] H} {V : Submodule ℂ H}
    (hfd : FiniteDimensional ℂ V) (hV : V ≤ T.domain) (v : V) :
    (stageNaturalExt T V v : H) = stageProj V (T ⟨v, hV v.2⟩) := by
  rw [stageNaturalExt_apply hfd hV, stageProj_of_finiteDimensional hfd]

/-- If `T` is symmetric (`IsFormalAdjoint`), then its finite-dimensional compression
`stageNaturalExt T V` is symmetric on `V`. -/
theorem stageNaturalExt_isSymmetric {T : H →ₗ.[ℂ] H} (hsym : T.IsFormalAdjoint T)
    {V : Submodule ℂ H} (hfd : FiniteDimensional ℂ V) (hV : V ≤ T.domain) :
    (stageNaturalExt T V).IsSymmetric := by
  have : FiniteDimensional ℂ V := hfd
  intro u v
  rw [stageNaturalExt_apply hfd hV, stageNaturalExt_apply hfd hV,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  exact hsym ⟨u, hV u.2⟩ ⟨v, hV v.2⟩

/-- Real eigenvalue predicate for `stageNaturalExt T V`: there exists a nonzero eigenvector
`v : V` with eigenvalue `(lam : ℂ)`. -/
def HasStageEigenvalue (T : H →ₗ.[ℂ] H) (V : Submodule ℂ H) (lam : ℝ) : Prop :=
  ∃ v : V, v ≠ 0 ∧ stageNaturalExt T V v = (lam : ℂ) • v

private lemma orthonormalBasis_norm_sum_sq {n : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (b : OrthonormalBasis (Fin n) ℂ V) (c : Fin n → ℂ) :
    ‖∑ k : Fin n, c k • b k‖ ^ 2 = ∑ k : Fin n, ‖c k‖ ^ 2 := by
  have h1 : (b.repr (∑ k : Fin n, c k • b k)).ofLp = c := by
    ext k
    simp only [map_sum, map_smul, b.repr_self]
    simp [Pi.single_apply]
  rw [← b.repr.norm_map, PiLp.norm_sq_eq_of_L2, h1]

theorem exists_stageEigenvalue_close {T : H →ₗ.[ℂ] H} (hsym : T.IsFormalAdjoint T)
    {V : Submodule ℂ H} (hfd : FiniteDimensional ℂ V) (hV : V ≤ T.domain)
    {y : H} (hyV : y ∈ V) (hy_norm : ‖y‖ = 1) {lam : ℝ} {ε : ℝ}
    (happrox : ‖T ⟨y, hV hyV⟩ - (lam : ℂ) • y‖ < ε) :
    ∃ r : ℝ, HasStageEigenvalue T V r ∧ |r - lam| < ε := by
  classical
  have : FiniteDimensional ℂ V := hfd
  have hsymV : (stageNaturalExt T V).IsSymmetric := stageNaturalExt_isSymmetric hsym hfd hV
  let n := Module.finrank ℂ V
  have hn_pos : 0 < n := by
    have hne : Nontrivial V := ⟨⟨⟨y, hyV⟩, 0, fun h ↦ by
      have : y = 0 := congrArg Subtype.val h
      simp [this] at hy_norm⟩⟩
    exact Module.finrank_pos
  let b : OrthonormalBasis (Fin n) ℂ V := hsymV.eigenvectorBasis rfl
  let ev : Fin n → ℝ := hsymV.eigenvalues rfl
  let yV : V := ⟨y, hyV⟩
  have hyV_norm : ‖yV‖ = 1 := hy_norm
  have hy_expand : yV = ∑ k : Fin n, b.repr yV k • b k := (b.sum_repr yV).symm
  have hTy_expand : stageNaturalExt T V yV =
      ∑ k : Fin n, ((ev k : ℂ) * b.repr yV k) • b k := by
    calc stageNaturalExt T V yV
        = stageNaturalExt T V (∑ k : Fin n, b.repr yV k • b k) := by rw [← hy_expand]
      _ = ∑ k : Fin n, b.repr yV k • stageNaturalExt T V (b k) := by
            rw [map_sum]; refine Finset.sum_congr rfl fun k _ ↦ map_smul _ _ _
      _ = ∑ k : Fin n, ((ev k : ℂ) * b.repr yV k) • b k := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have heig : stageNaturalExt T V (b k) = (ev k : ℂ) • b k :=
              hsymV.apply_eigenvectorBasis rfl k
            rw [heig, smul_smul, mul_comm]
  have hdiff_expand : stageNaturalExt T V yV - (lam : ℂ) • yV =
      ∑ k : Fin n, (((ev k : ℂ) - (lam : ℂ)) * b.repr yV k) • b k := by
    calc stageNaturalExt T V yV - (lam : ℂ) • yV
        = (∑ k : Fin n, ((ev k : ℂ) * b.repr yV k) • b k) -
            (lam : ℂ) • (∑ k : Fin n, b.repr yV k • b k) := by rw [hTy_expand, ← hy_expand]
      _ = ∑ k : Fin n, (((ev k : ℂ) - (lam : ℂ)) * b.repr yV k) • b k := by
            rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [smul_smul, ← sub_smul]
            congr 1; ring
  have hnorm_diff_sq : ‖stageNaturalExt T V yV - (lam : ℂ) • yV‖ ^ 2 =
      ∑ k : Fin n, ‖b.repr yV k‖ ^ 2 * |ev k - lam| ^ 2 := by
    rw [hdiff_expand, orthonormalBasis_norm_sum_sq]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    ring
  have hsum_coeff : ∑ k : Fin n, ‖b.repr yV k‖ ^ 2 = 1 := by
    have h1 := orthonormalBasis_norm_sum_sq b (fun k ↦ b.repr yV k)
    rw [← hy_expand, hyV_norm, one_pow] at h1
    exact h1.symm
  have hproj_le : ‖stageNaturalExt T V yV - (lam : ℂ) • yV‖ ≤
      ‖T ⟨y, hV hyV⟩ - (lam : ℂ) • y‖ := by
    have hvec : ((stageNaturalExt T V yV - (lam : ℂ) • yV : V) : H) =
        (V.orthogonalProjectionOnto (T ⟨y, hV hyV⟩ - (lam : ℂ) • y) : H) := by
      rw [Submodule.coe_sub, Submodule.coe_smul, stageNaturalExt_apply hfd hV,
        map_sub, map_smul, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self yV]
      rfl
    calc ‖stageNaturalExt T V yV - (lam : ℂ) • yV‖
        = ‖((stageNaturalExt T V yV - (lam : ℂ) • yV : V) : H)‖ := rfl
      _ = ‖(V.orthogonalProjectionOnto (T ⟨y, hV hyV⟩ - (lam : ℂ) • y) : H)‖ := by rw [hvec]
      _ ≤ ‖T ⟨y, hV hyV⟩ - (lam : ℂ) • y‖ :=
            V.norm_orthogonalProjectionOnto_apply_le (T ⟨y, hV hyV⟩ - (lam : ℂ) • y)
  by_contra! hall
  have hge : ε ^ 2 ≤ ‖stageNaturalExt T V yV - (lam : ℂ) • yV‖ ^ 2 := by
    rw [hnorm_diff_sq]
    calc ε ^ 2 = ∑ k : Fin n, ‖b.repr yV k‖ ^ 2 * ε ^ 2 := by
          rw [← Finset.sum_mul, hsum_coeff, one_mul]
      _ ≤ ∑ k : Fin n, ‖b.repr yV k‖ ^ 2 * |ev k - lam| ^ 2 := by
          refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          have hbk_ne : b k ≠ 0 :=
            norm_ne_zero_iff.mp (by rw [b.orthonormal.1 k]; exact one_ne_zero)
          have hk_ge : ε ≤ |ev k - lam| :=
            hall (ev k) ⟨b k, hbk_ne, hsymV.apply_eigenvectorBasis rfl k⟩
          have hε_pos : 0 < ε := lt_of_le_of_lt (norm_nonneg _) happrox
          nlinarith [abs_nonneg (ev k - lam)]
  have hlt1 : ‖stageNaturalExt T V yV - (lam : ℂ) • yV‖ < ε := hproj_le.trans_lt happrox
  have hsq1 : ‖stageNaturalExt T V yV - (lam : ℂ) • yV‖ ^ 2 < ε ^ 2 :=
    sq_lt_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _),
      abs_of_pos (lt_of_le_of_lt (norm_nonneg _) hlt1)]; exact hlt1)
  linarith

end Stagewise

/-! ### Graph approximation from a core and spectral Weyl approximation -/

section CoreApproximation

variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- If `M` is a core of a closed operator `T` (`T.HasCore M`), every graph element
`(x, T x)` can be approximated arbitrarily closely in `H × H` by `(y, T y)` with `y ∈ M`. -/
theorem exists_core_graph_approx {T : H →ₗ.[ℂ] H} (hT_closed : T.IsClosed)
    {M : Submodule ℂ H} (hcore : T.HasCore M) (x : T.domain) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (y : H) (hyM : y ∈ M),
      ‖(x : H) - y‖ < δ ∧ ‖T x - T ⟨y, hcore.le_domain hyM⟩‖ < δ := by
  have hclosable : (T.domRestrict M).IsClosable :=
    hT_closed.isClosable.leIsClosable LinearPMap.domRestrict_le
  have hmem_clos : ((x : H), T x) ∈
      _root_.closure (((T.domRestrict M).graph : Submodule ℂ (H × H)) : Set (H × H)) := by
    rw [← Submodule.topologicalClosure_coe, hclosable.graph_closure_eq_closure_graph,
      hcore.closure_eq]
    exact T.mem_graph x
  obtain ⟨p, hp_graph, hdist⟩ := Metric.mem_closure_iff.mp hmem_clos δ hδ
  rw [SetLike.mem_coe, LinearPMap.mem_graph_iff] at hp_graph
  obtain ⟨⟨y, hy_dom⟩, hp_eq⟩ := hp_graph
  have hp_prod : (y, (T.domRestrict M) ⟨y, hy_dom⟩) = p := Prod.ext hp_eq.1 hp_eq.2
  rw [← hp_prod] at hdist
  rw [LinearPMap.domRestrict_domain, Submodule.mem_inf] at hy_dom
  refine ⟨y, hy_dom.1, ?_, ?_⟩
  · have h1 : ‖(x : H) - y‖ ≤
        dist ((x : H), T x) (y, (T.domRestrict M) ⟨y, ⟨hy_dom.1, hy_dom.2⟩⟩) := by
      rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
      exact le_max_left _ _
    exact h1.trans_lt hdist
  · have h2 : ‖T x - (T.domRestrict M) ⟨y, ⟨hy_dom.1, hy_dom.2⟩⟩‖ ≤
        dist ((x : H), T x) (y, (T.domRestrict M) ⟨y, ⟨hy_dom.1, hy_dom.2⟩⟩) := by
      rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
      exact le_max_right _ _
    have happly : (T.domRestrict M) ⟨y, ⟨hy_dom.1, hy_dom.2⟩⟩ = T ⟨y, hcore.le_domain hy_dom.1⟩ :=
      LinearPMap.domRestrict_apply rfl
    rw [happly] at h2
    exact h2.trans_lt hdist

/-- For a self-adjoint operator `T` with core `M`, every real spectral value `lam ∈ σ(T)`
admits normalized approximate eigenvectors in `M`. -/
theorem exists_unit_core_approx_eigenvector {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T)
    {M : Submodule ℂ H} (hcore : T.HasCore M)
    {lam : ℝ} (hlam : (lam : ℂ) ∈ T.spectrum) {ε : ℝ} (hε : 0 < ε) :
    ∃ (y : H) (hyM : y ∈ M), ‖y‖ = 1 ∧ ‖T ⟨y, hcore.le_domain hyM⟩ - (lam : ℂ) • y‖ < ε := by
  let P := T.realSpectralPVM hT
  have hproj_ne : P.proj (Set.Ioo (lam - ε / 4) (lam + ε / 4)) isOpen_Ioo.measurableSet ≠ 0 := by
    refine LinearPMap.realSpectralPVM_proj_ne_zero_of_isOpen hT isOpen_Ioo ?_
    exact ⟨lam, ⟨by linarith, by linarith⟩, hlam⟩
  obtain ⟨w, hw⟩ : ∃ w : H, P.proj (Set.Ioo (lam - ε / 4) (lam + ε / 4))
      isOpen_Ioo.measurableSet w ≠ 0 := by
    by_contra! hzero; exact hproj_ne (ContinuousLinearMap.ext hzero)
  let B := Set.Ioo (lam - ε / 4) (lam + ε / 4)
  have hB : MeasurableSet B := isOpen_Ioo.measurableSet
  let E := P.proj B hB
  let u : H := (‖E w‖⁻¹ : ℂ) • E w
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  have hEu : E u = u := by
    dsimp only [u, E]
    rw [map_smul, P.proj_apply_proj]
  have hdiag_compl : P.diag u Bᶜ = 0 := by
    have h1 : (P.diag u).real Bᶜ = 0 := by
      rw [MeasureTheory.measureReal_def, ← P.norm_sq_proj_apply Bᶜ hB.compl u, P.proj_compl B hB,
        sub_apply, ContinuousLinearMap.id_apply, hEu, sub_self, norm_zero, sq, mul_zero]
    exact (MeasureTheory.measureReal_eq_zero_iff (MeasureTheory.measure_ne_top _ _)).mp h1
  have hu_dom : u ∈ T.domain := by
    rw [LinearPMap.mem_domain_iff_integrable_sq_realSpectralPVM hT]
    refine MeasureTheory.Integrable.mono' (g := fun _ ↦ (|lam| + ε / 4) ^ 2)
      (MeasureTheory.integrable_const _) (by fun_prop) ?_
    rw [MeasureTheory.ae_iff]
    refine MeasureTheory.measure_mono_null (fun t ht ↦ by
      by_contra htB
      rw [Set.mem_compl_iff, not_not] at htB
      simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, abs_pow, sq_abs, not_le] at ht
      have h1 := abs_sub_abs_le_abs_sub t lam
      have h2 : |t - lam| < ε / 4 := abs_lt.mpr ⟨by linarith [htB.1], by linarith [htB.2]⟩
      have htabs : |t| ≤ |lam| + ε / 4 := by linarith
      have hsq : t ^ 2 ≤ (|lam| + ε / 4) ^ 2 := by nlinarith [abs_nonneg t, sq_abs t]
      linarith) hdiag_compl
  have hTu_bound : ‖T ⟨u, hu_dom⟩ - (lam : ℂ) • u‖ ≤ ε / 4 := by
    have hnorm_sq_T : ‖T ⟨u, hu_dom⟩‖ ^ 2 = ∫ t : ℝ, t ^ 2 ∂(P.diag u) :=
      T.norm_sq_apply_eq_integral_realSpectralPVM hT ⟨u, hu_dom⟩
    have hinner_T : ⟪u, T ⟨u, hu_dom⟩⟫_ℂ = ∫ t : ℝ, (t : ℂ) ∂(P.diag u) :=
      T.inner_self_apply_eq_integral_realSpectralPVM hT ⟨u, hu_dom⟩
    have hre_inner : RCLike.re ⟪u, T ⟨u, hu_dom⟩⟫_ℂ = ∫ t : ℝ, t ∂(P.diag u) := by
      have hof : (∫ t : ℝ, (t : ℂ) ∂(P.diag u)) = ((∫ t : ℝ, t ∂(P.diag u) : ℝ) : ℂ) :=
        integral_ofReal
      rw [hinner_T, hof, RCLike.re_to_complex, Complex.ofReal_re]
    have hint_t : MeasureTheory.Integrable (fun t : ℝ ↦ t) (P.diag u) := by
      refine MeasureTheory.Integrable.mono' (g := fun _ ↦ |lam| + ε / 4)
        (MeasureTheory.integrable_const _) (by fun_prop) ?_
      rw [MeasureTheory.ae_iff]
      refine MeasureTheory.measure_mono_null (fun t ht ↦ by
        by_contra htB
        rw [Set.mem_compl_iff, not_not] at htB
        simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, not_le] at ht
        have h1 := abs_sub_abs_le_abs_sub t lam
        have h2 : |t - lam| < ε / 4 := abs_lt.mpr ⟨by linarith [htB.1], by linarith [htB.2]⟩
        linarith) hdiag_compl
    have hint_sq : MeasureTheory.Integrable (fun t : ℝ ↦ t ^ 2) (P.diag u) :=
      (T.mem_domain_iff_integrable_sq_realSpectralPVM hT u).mp hu_dom
    have hdiag_real_univ : (P.diag u).real Set.univ = 1 := by
      rw [P.diag_real_univ u, hu_norm, one_pow]
    have hdiff_sq : ‖T ⟨u, hu_dom⟩ - (lam : ℂ) • u‖ ^ 2 =
        ∫ t : ℝ, (t - lam) ^ 2 ∂(P.diag u) := by
      have h1 : ‖T ⟨u, hu_dom⟩ - (lam : ℂ) • u‖ ^ 2 =
          ‖T ⟨u, hu_dom⟩‖ ^ 2 - 2 * lam * RCLike.re ⟪u, T ⟨u, hu_dom⟩⟫_ℂ +
            lam ^ 2 * ‖u‖ ^ 2 := by
        rw [@norm_sub_sq ℂ, inner_smul_right, inner_re_symm u, RCLike.re_to_complex,
          Complex.re_ofReal_mul, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
        simp only [RCLike.re_to_complex]
        ring
      rw [h1, hnorm_sq_T, hre_inner, hu_norm, one_pow, mul_one]
      have h_expand : (fun t : ℝ ↦ (t - lam) ^ 2) =
          (fun t : ℝ ↦ t ^ 2 - (2 * lam) * t + lam ^ 2) := by ext t; ring
      rw [h_expand, MeasureTheory.integral_add (f := fun t : ℝ ↦ t ^ 2 - (2 * lam) * t)
        (g := fun _ : ℝ ↦ lam ^ 2)
        (hint_sq.sub (hint_t.const_mul (2 * lam))) (MeasureTheory.integrable_const _),
        MeasureTheory.integral_sub hint_sq (hint_t.const_mul (2 * lam)),
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const, smul_eq_mul,
        hdiag_real_univ, one_mul]
    have hint_le : ∫ t : ℝ, (t - lam) ^ 2 ∂(P.diag u) ≤ (ε / 4) ^ 2 := by
      have hsub_int : MeasureTheory.Integrable (fun t : ℝ ↦ (t - lam) ^ 2) (P.diag u) := by
        have h_expand : (fun t : ℝ ↦ (t - lam) ^ 2) =
            (fun t : ℝ ↦ t ^ 2 - (2 * lam) * t + lam ^ 2) := by ext t; ring
        rw [h_expand]
        exact (hint_sq.sub (hint_t.const_mul (2 * lam))).add (MeasureTheory.integrable_const _)
      calc ∫ t : ℝ, (t - lam) ^ 2 ∂(P.diag u)
          ≤ ∫ _ : ℝ, (ε / 4) ^ 2 ∂(P.diag u) := by
            refine MeasureTheory.integral_mono_ae hsub_int (MeasureTheory.integrable_const _) ?_
            change ∀ᵐ t ∂(P.diag u), (t - lam) ^ 2 ≤ (ε / 4) ^ 2
            rw [MeasureTheory.ae_iff]
            refine MeasureTheory.measure_mono_null (fun t ht ↦ by
              by_contra htB
              rw [Set.mem_compl_iff, not_not] at htB
              simp only [Set.mem_ofPred_eq, not_le] at ht
              have h2 : |t - lam| < ε / 4 := abs_lt.mpr ⟨by linarith [htB.1], by linarith [htB.2]⟩
              nlinarith [abs_nonneg (t - lam), sq_abs (t - lam)]) hdiag_compl
        _ = (ε / 4) ^ 2 := by
            rw [MeasureTheory.integral_const, smul_eq_mul, hdiag_real_univ, one_mul]
    nlinarith [norm_nonneg (T ⟨u, hu_dom⟩ - (lam : ℂ) • u)]
  let δ : ℝ := min (1 / 2) (ε / (8 * (1 + |lam| + ε)))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  obtain ⟨z, hzM, hxz, hTxz⟩ := exists_core_graph_approx hT.isClosed hcore ⟨u, hu_dom⟩ hδ
  have hz_ne : z ≠ 0 := by
    intro hz0; subst hz0; simp only [sub_zero, hu_norm] at hxz
    linarith [min_le_left (1 / 2) (ε / (8 * (1 + |lam| + ε)))]
  let y : H := (‖z‖⁻¹ : ℂ) • z
  have hyM : y ∈ M := M.smul_mem _ hzM
  have hy_norm : ‖y‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz_ne)]
  have hnorm_z_diff : |‖z‖ - 1| ≤ δ := by
    rw [← hu_norm]
    exact (abs_norm_sub_norm_le z u).trans (by rw [norm_sub_rev]; exact hxz.le)
  have hnorm_z_ge : 1 / 2 ≤ ‖z‖ := by
    have := (abs_le.mp hnorm_z_diff).1
    linarith [min_le_left (1 / 2) (ε / (8 * (1 + |lam| + ε)))]
  have hy_sub_z : ‖y - z‖ ≤ δ := by
    have heq : y - z = ((‖z‖⁻¹ - 1 : ℝ) : ℂ) • z := by
      dsimp only [y]
      rw [Complex.ofReal_sub, Complex.ofReal_inv, Complex.ofReal_one, sub_smul, one_smul]
    rw [heq, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    have h1 : |1 - ‖z‖⁻¹| * ‖z‖ = |‖z‖ - 1| := by
      have hzpos : 0 < ‖z‖ := by linarith
      have habs_z : |‖z‖| = ‖z‖ := abs_of_pos hzpos
      calc |1 - ‖z‖⁻¹| * ‖z‖
          = |1 - ‖z‖⁻¹| * |‖z‖| := by rw [habs_z]
        _ = |(1 - ‖z‖⁻¹) * ‖z‖| := (abs_mul _ _).symm
        _ = |‖z‖ - 1| := by congr 1; field_simp [hzpos.ne']
    rw [h1]; exact hnorm_z_diff
  have hTy_eq : T ⟨y, hcore.le_domain hyM⟩ = (‖z‖⁻¹ : ℂ) • T ⟨z, hcore.le_domain hzM⟩ := by
    have hsub : (⟨y, hcore.le_domain hyM⟩ : T.domain) =
        (‖z‖⁻¹ : ℂ) • (⟨z, hcore.le_domain hzM⟩ : T.domain) := rfl
    rw [hsub, T.map_smul]
  have hTy_sub_Tz : ‖T ⟨y, hcore.le_domain hyM⟩ - T ⟨z, hcore.le_domain hzM⟩‖ ≤
      2 * δ * (‖T ⟨u, hu_dom⟩‖ + δ) := by
    have heq : T ⟨y, hcore.le_domain hyM⟩ - T ⟨z, hcore.le_domain hzM⟩ =
        ((‖z‖⁻¹ - 1 : ℝ) : ℂ) • T ⟨z, hcore.le_domain hzM⟩ := by
      rw [hTy_eq, Complex.ofReal_sub, Complex.ofReal_inv, Complex.ofReal_one, sub_smul, one_smul]
    rw [heq, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have h1 : |‖z‖⁻¹ - 1| ≤ 2 * δ := by
      have hzpos : 0 < ‖z‖ := by linarith
      have hrew : ‖z‖⁻¹ - 1 = (1 - ‖z‖) * ‖z‖⁻¹ := by field_simp [hzpos.ne']
      rw [hrew, abs_mul, abs_of_pos (inv_pos.mpr hzpos), abs_sub_comm]
      have hinv : ‖z‖⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ hzpos (by norm_num)]; linarith
      nlinarith [abs_nonneg (‖z‖ - 1)]
    have h2 : ‖T ⟨z, hcore.le_domain hzM⟩‖ ≤ ‖T ⟨u, hu_dom⟩‖ + δ := by
      calc ‖T ⟨z, hcore.le_domain hzM⟩‖
          = ‖T ⟨u, hu_dom⟩ + (T ⟨z, hcore.le_domain hzM⟩ - T ⟨u, hu_dom⟩)‖ := by
            congr 1; abel
        _ ≤ ‖T ⟨u, hu_dom⟩‖ + ‖T ⟨z, hcore.le_domain hzM⟩ - T ⟨u, hu_dom⟩‖ := norm_add_le _ _
        _ = ‖T ⟨u, hu_dom⟩‖ + ‖T ⟨u, hu_dom⟩ - T ⟨z, hcore.le_domain hzM⟩‖ := by
            rw [norm_sub_rev]
        _ ≤ ‖T ⟨u, hu_dom⟩‖ + δ := by linarith [hTxz.le]
    nlinarith [abs_nonneg (‖z‖⁻¹ - 1), norm_nonneg (T ⟨z, hcore.le_domain hzM⟩)]
  have hTu_norm : ‖T ⟨u, hu_dom⟩‖ ≤ |lam| + ε / 4 := by
    calc ‖T ⟨u, hu_dom⟩‖
        = ‖(lam : ℂ) • u + (T ⟨u, hu_dom⟩ - (lam : ℂ) • u)‖ := by congr 1; abel
      _ ≤ ‖(lam : ℂ) • u‖ + ‖T ⟨u, hu_dom⟩ - (lam : ℂ) • u‖ := norm_add_le _ _
      _ ≤ |lam| + ε / 4 := by
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, hu_norm, mul_one]
          linarith
  have hδ_bound : δ ≤ ε / (8 * (1 + |lam| + ε)) :=
    min_le_right (1 / 2) (ε / (8 * (1 + |lam| + ε)))
  have hden_pos : 0 < 1 + |lam| + ε := by positivity
  have hδ_mul : δ * (1 + |lam| + ε) ≤ ε / 8 := by
    calc δ * (1 + |lam| + ε)
        ≤ (ε / (8 * (1 + |lam| + ε))) * (1 + |lam| + ε) :=
          mul_le_mul_of_nonneg_right hδ_bound hden_pos.le
      _ = ε / 8 := by field_simp [hden_pos.ne']
  refine ⟨y, hyM, hy_norm, ?_⟩
  have htri : ‖T ⟨y, hcore.le_domain hyM⟩ - (lam : ℂ) • y‖ ≤
      ‖T ⟨y, hcore.le_domain hyM⟩ - T ⟨z, hcore.le_domain hzM⟩‖ +
      ‖T ⟨z, hcore.le_domain hzM⟩ - T ⟨u, hu_dom⟩‖ +
      ‖T ⟨u, hu_dom⟩ - (lam : ℂ) • u‖ +
      ‖(lam : ℂ) • (u - y)‖ := by
    calc ‖T ⟨y, hcore.le_domain hyM⟩ - (lam : ℂ) • y‖
        = ‖(T ⟨y, hcore.le_domain hyM⟩ - T ⟨z, hcore.le_domain hzM⟩ +
            (T ⟨z, hcore.le_domain hzM⟩ - T ⟨u, hu_dom⟩) +
            (T ⟨u, hu_dom⟩ - (lam : ℂ) • u)) + (lam : ℂ) • (u - y)‖ := by
          congr 1; rw [smul_sub]; abel
      _ ≤ ‖T ⟨y, hcore.le_domain hyM⟩ - T ⟨z, hcore.le_domain hzM⟩ +
            (T ⟨z, hcore.le_domain hzM⟩ - T ⟨u, hu_dom⟩) +
            (T ⟨u, hu_dom⟩ - (lam : ℂ) • u)‖ + ‖(lam : ℂ) • (u - y)‖ := norm_add_le _ _
      _ ≤ (‖T ⟨y, hcore.le_domain hyM⟩ - T ⟨z, hcore.le_domain hzM⟩ +
            (T ⟨z, hcore.le_domain hzM⟩ - T ⟨u, hu_dom⟩)‖ +
            ‖T ⟨u, hu_dom⟩ - (lam : ℂ) • u‖) + ‖(lam : ℂ) • (u - y)‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ ≤ ‖T ⟨y, hcore.le_domain hyM⟩ - T ⟨z, hcore.le_domain hzM⟩‖ +
            ‖T ⟨z, hcore.le_domain hzM⟩ - T ⟨u, hu_dom⟩‖ +
            ‖T ⟨u, hu_dom⟩ - (lam : ℂ) • u‖ + ‖(lam : ℂ) • (u - y)‖ :=
          add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
  have huy : ‖(lam : ℂ) • (u - y)‖ ≤ |lam| * (2 * δ) := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    calc ‖u - y‖ = ‖(u - z) + (z - y)‖ := by congr 1; abel
      _ ≤ ‖u - z‖ + ‖z - y‖ := norm_add_le _ _
      _ ≤ δ + δ := add_le_add hxz.le (by rw [norm_sub_rev]; exact hy_sub_z)
      _ = 2 * δ := by ring
  have hTz_Tu : ‖T ⟨z, hcore.le_domain hzM⟩ - T ⟨u, hu_dom⟩‖ ≤ δ := by
    rw [norm_sub_rev]; exact hTxz.le
  have hδ_le_eps : δ ≤ ε / 8 := by
    have : (1 : ℝ) ≤ 1 + |lam| + ε := by linarith [abs_nonneg lam]
    nlinarith
  have hTu_delta : ‖T ⟨u, hu_dom⟩‖ + δ ≤ 1 + |lam| + ε := by linarith
  have h1_prod : 2 * δ * (‖T ⟨u, hu_dom⟩‖ + δ) ≤ ε / 4 := by
    calc 2 * δ * (‖T ⟨u, hu_dom⟩‖ + δ)
        ≤ 2 * (δ * (1 + |lam| + ε)) := by nlinarith
      _ ≤ 2 * (ε / 8) := by linarith
      _ = ε / 4 := by ring
  have hlam_prod : |lam| * (2 * δ) ≤ ε / 4 := by
    have : δ * |lam| ≤ δ * (1 + |lam| + ε) := by nlinarith [abs_nonneg lam]
    linarith
  linarith

end CoreApproximation

/-! ### Hyperfinite-dimensional subspaces, adaptedness, and natural extensions -/

/-- A hyperfinite-dimensional subspace `H_hyp` of the ultrapower `*H` (`Germ U.toFilter H`),
represented by a family of subspaces `stage i ≤ H` that are finite-dimensional `U`-almost
everywhere. -/
structure HyperfiniteSubspace {I : Type u} (U : Ultrafilter I) (H : Type v)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  /-- The standard finite-dimensional subspace at coordinate `i : I`. -/
  stage : I → Submodule ℂ H
  /-- Almost everywhere along `U`, `stage i` is finite-dimensional. -/
  eventually_finiteDimensional : ∀ᶠ i in U.toFilter, FiniteDimensional ℂ (stage i)

section Hyperfinite

variable {I : Type u} {U : Ultrafilter I}
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Internal membership `x ∈ᵢ H_hyp` of a nonstandard vector `x : Germ U.toFilter H` in a
hyperfinite-dimensional subspace `H_hyp`. -/
def HyperfiniteSubspace.InternalMem (x : Germ U.toFilter H) (H_hyp : HyperfiniteSubspace U H) :
    Prop :=
  Germ.LiftRel (fun v V ↦ v ∈ V) x (H_hyp.stage : Germ U.toFilter (Submodule ℂ H))

theorem HyperfiniteSubspace.internalMem_coe (f : I → H) (H_hyp : HyperfiniteSubspace U H) :
    H_hyp.InternalMem (f : Germ U.toFilter H) ↔ ∀ᶠ i in U.toFilter, f i ∈ H_hyp.stage i :=
  Iff.rfl

/-- Internal orthogonal projection `E_{H_hyp} : *H → *H` onto a hyperfinite-dimensional
subspace `H_hyp`. -/
noncomputable def HyperfiniteSubspace.proj (H_hyp : HyperfiniteSubspace U H) :
    Germ U.toFilter H → Germ U.toFilter H :=
  Germ.map₂ (fun V x ↦ stageProj V x) (H_hyp.stage : Germ U.toFilter (Submodule ℂ H))

theorem HyperfiniteSubspace.proj_coe (H_hyp : HyperfiniteSubspace U H) (f : I → H) :
    H_hyp.proj (f : Germ U.toFilter H) =
      ((fun i ↦ stageProj (H_hyp.stage i) (f i)) : Germ U.toFilter H) :=
  rfl

/-- Definition (Section 4.2, `main.tex:344-346`): a hyperfinite-dimensional subspace `H_hyp`
of `*H` is **adapted to** a subspace `M ≤ H` if `M ⊆ H_hyp ⊆ *M` internally. -/
def HyperfiniteSubspace.IsAdaptedTo (H_hyp : HyperfiniteSubspace U H) (M : Submodule ℂ H) : Prop :=
  (∀ φ ∈ M, ∀ᶠ i in U.toFilter, φ ∈ H_hyp.stage i) ∧ (∀ᶠ i in U.toFilter, H_hyp.stage i ≤ M)

theorem HyperfiniteSubspace.isAdaptedTo_def (H_hyp : HyperfiniteSubspace U H) (M : Submodule ℂ H) :
    H_hyp.IsAdaptedTo M ↔
      (∀ φ ∈ M, ∀ᶠ i in U.toFilter, φ ∈ H_hyp.stage i) ∧ (∀ᶠ i in U.toFilter, H_hyp.stage i ≤ M) :=
  Iff.rfl

/-- Lemma (Section 4.2, `main.tex:350-352`): for any dense subspace `M` of a Hilbert space `H`,
there exists an ultrafilter `U` and a hyperfinite-dimensional subspace `H_hyp` of `*H` adapted
to `M`. -/
theorem exists_adapted_hyperfiniteSubspace (M : Submodule ℂ H) :
    ∃ (J : Type v) (U₀ : Ultrafilter J) (H_hyp : HyperfiniteSubspace U₀ H),
      H_hyp.IsAdaptedTo M := by
  let U₀ : Ultrafilter (Finset M) := Ultrafilter.directedUltrafilter M
  let H_hyp : HyperfiniteSubspace U₀ H :=
    { stage := fun F ↦ Submodule.span ℂ ((Subtype.val : M → H) '' (F : Set M))
      eventually_finiteDimensional := Eventually.of_forall fun F ↦
        FiniteDimensional.span_of_finite ℂ ((F.finite_toSet).image _) }
  refine ⟨Finset M, U₀, H_hyp, ⟨fun φ hφ ↦ ?_, Eventually.of_forall fun F ↦ ?_⟩⟩
  · have hev : ∀ᶠ F : Finset M in U₀.toFilter, (⟨φ, hφ⟩ : M) ∈ F :=
      Ultrafilter.eventually_mem_directedUltrafilter (⟨φ, hφ⟩ : M)
    exact hev.mono fun F hF ↦ Submodule.subset_span ⟨⟨φ, hφ⟩, hF, rfl⟩
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨ψ, _, rfl⟩
    exact ψ.2

/-- Lemma (Section 4.2, `main.tex:356-358`): if `M` is dense in `H` and `H_hyp` is adapted to `M`,
then `E_{H_hyp} |φ⟩ ≈ |φ⟩` for every standard vector `φ : H`. -/
theorem HyperfiniteSubspace.proj_infinitesimallyClose {H_hyp : HyperfiniteSubspace U H}
    {M : Submodule ℂ H} (hM_dense : Dense (M : Set H)) (hadapt : H_hyp.IsAdaptedTo M) (φ : H) :
    U.InfinitesimallyClose (H_hyp.proj (φ : Germ U.toFilter H)) (φ : Germ U.toFilter H) := by
  rw [Ultrafilter.infinitesimallyClose_iff]
  refine ⟨φ, ?_, U.const_mem_monadSet φ⟩
  change ((fun i ↦ stageProj (H_hyp.stage i) φ) : Germ U.toFilter H) ∈ U.monadSet φ
  rw [U.coe_mem_monadSet_iff_tendsto_nhds,
    tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨ψ, hdist, hψM⟩ := Metric.dense_iff.mp hM_dense φ ε hε
  rw [Metric.mem_ball, dist_eq_norm] at hdist
  filter_upwards [H_hyp.eventually_finiteDimensional, hadapt.1 ψ hψM] with i hfd hψi
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  exact (norm_stageProj_sub_le_of_mem hfd φ hψi).trans_lt hdist

/-- Internal norm-squared `‖x‖^2 ∈ *ℝ` of a nonstandard vector `x : Germ U.toFilter H`. -/
noncomputable def internalNormSq (x : Germ U.toFilter H) : Germ U.toFilter ℝ :=
  x.map (fun v ↦ ‖v‖ ^ 2)

omit [InnerProductSpace ℂ H] in
theorem internalNormSq_def (x : Germ U.toFilter H) :
    internalNormSq x = x.map (fun v ↦ ‖v‖ ^ 2) :=
  rfl

omit [InnerProductSpace ℂ H] in
@[simp] theorem internalNormSq_coe (f : I → H) :
    internalNormSq (f : Germ U.toFilter H) = ((fun i ↦ ‖f i‖ ^ 2) : Germ U.toFilter ℝ) :=
  rfl

/-- Internal inner product `⟪x, y⟫ ∈ *ℂ` of two nonstandard vectors in `*H`. -/
noncomputable def internalInner (x y : Germ U.toFilter H) : Germ U.toFilter ℂ :=
  Germ.map₂ (fun u v ↦ ⟪u, v⟫_ℂ) x y

/-- Natural extension `T_{H_hyp}` of an operator `T : H →ₗ.[ℂ] H` with `M ≤ T.domain`,
represented stagewise by `stageNaturalExt T (H_hyp.stage i)`. -/
noncomputable def HyperfiniteSubspace.naturalExtension (H_hyp : HyperfiniteSubspace U H)
    (T : H →ₗ.[ℂ] H) : ∀ i : I, H_hyp.stage i →ₗ[ℂ] H_hyp.stage i :=
  fun i ↦ stageNaturalExt T (H_hyp.stage i)

theorem HyperfiniteSubspace.naturalExtension_def (H_hyp : HyperfiniteSubspace U H)
    (T : H →ₗ.[ℂ] H) :
    H_hyp.naturalExtension T = fun i ↦ stageNaturalExt T (H_hyp.stage i) :=
  rfl

@[simp] theorem HyperfiniteSubspace.naturalExtension_apply (H_hyp : HyperfiniteSubspace U H)
    (T : H →ₗ.[ℂ] H) (i : I) :
    H_hyp.naturalExtension T i = stageNaturalExt T (H_hyp.stage i) :=
  rfl

/-- Lemma (Section 4.2, `main.tex:362-364`): if `T` is symmetric (`IsFormalAdjoint`), then
its natural extension `T_{H_hyp}` is internally symmetric (hence internally self-adjoint on the
hyperfinite-dimensional space `H_hyp`). -/
theorem HyperfiniteSubspace.naturalExtension_isSymmetric {H_hyp : HyperfiniteSubspace U H}
    {M : Submodule ℂ H} (hadapt : H_hyp.IsAdaptedTo M)
    {T : H →ₗ.[ℂ] H} (hsym : T.IsFormalAdjoint T) (hTM : M ≤ T.domain) :
    ∀ᶠ i in U.toFilter, (H_hyp.naturalExtension T i).IsSymmetric := by
  filter_upwards [H_hyp.eventually_finiteDimensional, hadapt.2] with i hfd hiM
  exact stageNaturalExt_isSymmetric hsym hfd (hiM.trans hTM)

/-- An internal scalar `lam' : Germ U.toFilter ℝ` is an internal eigenvalue of `T_{H_hyp}` if
almost everywhere along `U`, `lam' i` is a real eigenvalue of
`stageNaturalExt T (H_hyp.stage i)`. -/
def HyperfiniteSubspace.IsInternalEigenvalue (H_hyp : HyperfiniteSubspace U H)
    (T : H →ₗ.[ℂ] H) (lam' : Germ U.toFilter ℝ) : Prop :=
  Germ.LiftRel (fun V r ↦ HasStageEigenvalue T V r)
    (H_hyp.stage : Germ U.toFilter (Submodule ℂ H)) lam'

/-- Proposition `` (Section 4.2, `main.tex:368-370`, with the core hypothesis
of Raab 2004 Proposition 2 made explicit): for a self-adjoint operator `T` with core `M` and a
hyperfinite-dimensional subspace `H_hyp` adapted to `M`, every real spectral value `λ ∈ σ(T)` is
infinitely close to an internal eigenvalue `λ'` of `T_{H_hyp}`. -/
theorem HyperfiniteSubspace.exists_internalEigenvalue_infinitesimallyClose [CompleteSpace H]
    {H_hyp : HyperfiniteSubspace U H} {M : Submodule ℂ H} (hadapt : H_hyp.IsAdaptedTo M)
    {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T) (hcore : T.HasCore M)
    {lam : ℝ} (hlam : (lam : ℂ) ∈ T.spectrum) :
    ∃ lam' : Germ U.toFilter ℝ,
      H_hyp.IsInternalEigenvalue T lam' ∧
      U.InfinitesimallyClose lam' (lam : Germ U.toFilter ℝ) := by
  classical
  have hex_stage_best : ∀ i : I, ∀ (hfd : FiniteDimensional ℂ (H_hyp.stage i))
      (hn : 0 < Module.finrank ℂ (H_hyp.stage i)) (hiT : H_hyp.stage i ≤ T.domain),
      ∃ r_best : ℝ, HasStageEigenvalue T (H_hyp.stage i) r_best ∧
        ∀ r₁ : ℝ, HasStageEigenvalue T (H_hyp.stage i) r₁ → |r_best - lam| ≤ |r₁ - lam| := by
    intro i hfd hn hiT
    have : FiniteDimensional ℂ (H_hyp.stage i) := hfd
    have : NeZero (Module.finrank ℂ (H_hyp.stage i)) := ⟨Nat.ne_of_gt hn⟩
    let hsymV : (stageNaturalExt T (H_hyp.stage i)).IsSymmetric :=
      stageNaturalExt_isSymmetric hT.isFormalAdjoint hfd hiT
    let b : OrthonormalBasis (Fin (Module.finrank ℂ (H_hyp.stage i))) ℂ (H_hyp.stage i) :=
      hsymV.eigenvectorBasis rfl
    let ev : Fin (Module.finrank ℂ (H_hyp.stage i)) → ℝ := hsymV.eigenvalues rfl
    obtain ⟨k₀, _, hk₀_min⟩ :=
      Finset.exists_min_image Finset.univ (fun k : Fin (Module.finrank ℂ (H_hyp.stage i)) ↦
        |ev k - lam|) Finset.univ_nonempty
    have hbk₀_ne : b k₀ ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [b.orthonormal.1 k₀]; exact one_ne_zero)
    refine ⟨ev k₀, ⟨b k₀, hbk₀_ne, hsymV.apply_eigenvectorBasis rfl k₀⟩, ?_⟩
    rintro r₁ ⟨v, hv0, hv_eig⟩
    have hex_k : ∃ k : Fin (Module.finrank ℂ (H_hyp.stage i)), ev k = r₁ := by
      by_contra! hne_k
      have hcoeff0 : ∀ k : Fin (Module.finrank ℂ (H_hyp.stage i)), b.repr v k = 0 := by
        intro k
        have heig_bk : stageNaturalExt T (H_hyp.stage i) (b k) = (ev k : ℂ) • b k :=
          hsymV.apply_eigenvectorBasis rfl k
        have h1 : (r₁ : ℂ) * ⟪(b k : H_hyp.stage i), v⟫_ℂ =
            (ev k : ℂ) * ⟪(b k : H_hyp.stage i), v⟫_ℂ := by
          calc (r₁ : ℂ) * ⟪(b k : H_hyp.stage i), v⟫_ℂ
              = ⟪(b k : H_hyp.stage i), (r₁ : ℂ) • v⟫_ℂ := (inner_smul_right _ _ _).symm
            _ = ⟪(b k : H_hyp.stage i), stageNaturalExt T (H_hyp.stage i) v⟫_ℂ := by rw [hv_eig]
            _ = ⟪stageNaturalExt T (H_hyp.stage i) (b k), v⟫_ℂ := (hsymV (b k) v).symm
            _ = ⟪(ev k : ℂ) • b k, v⟫_ℂ := by rw [heig_bk]
            _ = (ev k : ℂ) * ⟪(b k : H_hyp.stage i), v⟫_ℂ := by
                rw [inner_smul_left, Complex.conj_ofReal]
        have hsub : ((r₁ : ℂ) - (ev k : ℂ)) * ⟪(b k : H_hyp.stage i), v⟫_ℂ = 0 := by
          linear_combination h1
        have hinner0 : ⟪(b k : H_hyp.stage i), v⟫_ℂ = 0 :=
          (mul_eq_zero.mp hsub).resolve_left
            (sub_ne_zero.mpr (Complex.ofReal_injective.ne (hne_k k).symm))
        simpa [b.repr_apply_apply] using hinner0
      apply hv0
      rw [← b.sum_repr v]
      simp [hcoeff0]
    obtain ⟨k, rfl⟩ := hex_k
    exact hk₀_min k (Finset.mem_univ k)
  let pickEig : I → ℝ := fun i ↦
    if h : FiniteDimensional ℂ (H_hyp.stage i) ∧ 0 < Module.finrank ℂ (H_hyp.stage i) ∧
        H_hyp.stage i ≤ T.domain then
      (hex_stage_best i h.1 h.2.1 h.2.2).choose
    else 0
  have hpick_spec : ∀ i : I, ∀ (hfd : FiniteDimensional ℂ (H_hyp.stage i))
      (hn : 0 < Module.finrank ℂ (H_hyp.stage i)) (hiT : H_hyp.stage i ≤ T.domain),
      HasStageEigenvalue T (H_hyp.stage i) (pickEig i) ∧
        ∀ r₁ : ℝ, HasStageEigenvalue T (H_hyp.stage i) r₁ → |pickEig i - lam| ≤ |r₁ - lam| := by
    intro i hfd hn hiT
    have hcond : FiniteDimensional ℂ (H_hyp.stage i) ∧ 0 < Module.finrank ℂ (H_hyp.stage i) ∧
        H_hyp.stage i ≤ T.domain := ⟨hfd, hn, hiT⟩
    have hp : pickEig i = (hex_stage_best i hfd hn hiT).choose :=
      dite_eq_left_of_eq_true (eq_true hcond)
    rw [hp]
    exact (hex_stage_best i hfd hn hiT).choose_spec
  refine ⟨(pickEig : Germ U.toFilter ℝ), ?_, ?_⟩
  · obtain ⟨y, hyM, hy_norm, _⟩ :=
      exists_unit_core_approx_eigenvector hT hcore hlam zero_lt_one
    filter_upwards [H_hyp.eventually_finiteDimensional, hadapt.2, hadapt.1 y hyM] with i hfd hiM hyi
    have : FiniteDimensional ℂ (H_hyp.stage i) := hfd
    have hn : 0 < Module.finrank ℂ (H_hyp.stage i) := by
      have hne : Nontrivial (H_hyp.stage i) := ⟨⟨⟨y, hyi⟩, 0, fun h ↦ by
        have : y = 0 := congrArg Subtype.val h
        simp [this] at hy_norm⟩⟩
      exact Module.finrank_pos
    exact (hpick_spec i hfd hn (hiM.trans hcore.le_domain)).1
  · rw [Ultrafilter.infinitesimallyClose_iff]
    refine ⟨lam, ?_, U.const_mem_monadSet lam⟩
    rw [U.coe_mem_monadSet_iff_tendsto_nhds, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨y, hyM, hy_norm, hy_approx⟩ :=
      exists_unit_core_approx_eigenvector hT hcore hlam hε
    filter_upwards [H_hyp.eventually_finiteDimensional, hadapt.2, hadapt.1 y hyM] with i hfd hiM hyi
    have : FiniteDimensional ℂ (H_hyp.stage i) := hfd
    have hn : 0 < Module.finrank ℂ (H_hyp.stage i) := by
      have hne : Nontrivial (H_hyp.stage i) := ⟨⟨⟨y, hyi⟩, 0, fun h ↦ by
        have : y = 0 := congrArg Subtype.val h
        simp [this] at hy_norm⟩⟩
      exact Module.finrank_pos
    have hiT : H_hyp.stage i ≤ T.domain := hiM.trans hcore.le_domain
    obtain ⟨r₁, hr₁_eig, hr₁_lt⟩ :=
      exists_stageEigenvalue_close hT.isFormalAdjoint hfd hiT hyi hy_norm hy_approx
    rw [Real.dist_eq]
    exact ((hpick_spec i hfd hn hiT).2 r₁ hr₁_eig).trans_lt hr₁_lt

end Hyperfinite

end Papers.arxiv_2106_04544
