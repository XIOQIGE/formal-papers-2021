module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tekin Dereli, Keremcan Doğan,
   "'Anti-Commutable' Pre-Leibniz Algebroids and Admissible Connections", arXiv:2108.10199,
   https://arxiv.org/abs/2108.10199. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_10199.BianchiAndCartan
public import Papers.arxiv_2108_10199.ExamplesAlgebroids

import Papers.arxiv_2108_10199.ManifoldMetricAffine
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic

/-!
# `E`-Exterior Derivatives and Higher-Degree Pre-Lie Coboundary Identities

Formalizes the `E`-exterior derivatives `d(∇)` and `\hat{d}(∇)` and the general-degree coboundary
square formula (`ec42`) from Section 3 of `arXiv:2108.10199` (`dc15`, `ec39`–`ec45`,
`main.tex:725–770`):

1. **Admissibility criterion & `E`-exterior derivatives (`dc15`, `ec39`–`ec45`)**:
   `palaisRawOneFormDiff` (bilinear for any `∇`, alternating iff `∇` is admissible),
   `eExtDeriv` (`d(\nabla)`), `projEExtDeriv` (`\hat{d}(\nabla)`), degree-`0` agreement (`ec44`),
   graded Leibniz rules (`ec45`), and tangent-bundle bridge `smoothFormToEForm`.
2. **General-degree commutator & repaired `ec42`**: `preLie_bracketLieDeriv_comm`,
   `preLie_bracketLieDeriv_bracketExtDeriv_sub`, repaired `bracketExtDeriv_sq_apply` for arbitrary
   `E`-`(p + 1)`-forms on a `PreLieAlgebroid`, `projEExtDeriv_sq_apply`,
   `projEExtDeriv_sq_zero_form` (`ec41`), and vanishing when `bracketAssoc = 0`.

## Source correspondence
* `main.tex` (`arXiv:2108.10199`, Section 3, lines 725–770).

## Formalization notes
* `main.tex:744` (`ec42`): omits the minus sign on `-\Omega(Assoc([\cdot,\cdot]))`
  (`bracketExtDeriv_sq_apply`).
-/

public section

noncomputable section

open Bundle FiberBundle Manifold Module VectorField TauCeti
open scoped ContDiff Topology

namespace Papers.arxiv_2108_10199

section Helpers

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]

private lemma eForm_one_update0 (Ω : EForm I F V 1) (u : Cₛ^∞⟮I; F, V⟯) :
    Ω ![u] = eFormOneEquiv Ω u := by
  rw [eFormOneEquiv_apply]

private lemma contMDiffMap_zsmul_apply (z : ℤ) (f : C^∞⟮I, M; ℝ⟯) (x : M) :
    (z • f) x = (z : ℝ) * f x := by
  rw [← Int.cast_smul_eq_zsmul ℝ z f, ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul]

private lemma eForm_nsmul_apply {p : ℕ} (n : ℕ) (η : EForm I F V p)
    (v : Fin p → Cₛ^∞⟮I; F, V⟯) (x : M) :
    (n • η) v x = (n : ℝ) * η v x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, add_apply, ContMDiffMap.coe_add, Pi.add_apply, ih, Nat.cast_succ]
    ring

end Helpers

/-! ### 1. Admissibility criterion, `E`-exterior derivatives, and tangent bridge -/

section ExteriorDerivatives

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] {A : AnchoredBundle I F V}

/-- Raw Palais formula (`ec39`) on `E`-`1`-forms for any linear `E`-connection `∇`:
`C^∞(M, ℝ)`-bilinear even when `∇` is not admissible (`main.tex:727–732`). -/
def palaisRawOneFormDiff (B : LocalAlmostLeibnizAlgebroid A) (conn : A.LinearEConn)
    (Ω : EForm I F V 1) :
    Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯ :=
  LinearMap.mk₂ C^∞⟮I, M; ℝ⟯
    (fun u v ↦ A.anchorDeriv u (eFormOneEquiv Ω v) - A.anchorDeriv v (eFormOneEquiv Ω u) -
      eFormOneEquiv Ω (modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn u v))
    (fun u₁ u₂ v ↦ by
      simp only [AnchoredBundle.anchorDeriv_add_left, AnchoredBundle.anchorDeriv_add_right,
        map_add, LinearMap.add_apply]; abel)
    (fun f u v ↦ by
      simp only [AnchoredBundle.anchorDeriv_smul_left, map_smul, smul_eq_mul,
        AnchoredBundle.anchorDeriv_mul_right, modifiedBracket_smul_left, map_add, smul_eq_mul]
      ring)
    (fun u v₁ v₂ ↦ by
      simp only [AnchoredBundle.anchorDeriv_add_left, AnchoredBundle.anchorDeriv_add_right,
        map_add]; abel)
    (fun f u v ↦ by
      simp only [AnchoredBundle.anchorDeriv_smul_left, map_smul, smul_eq_mul,
        AnchoredBundle.anchorDeriv_mul_right, modifiedBracket_smul_right, map_add, smul_eq_mul]
      ring)

@[simp]
theorem palaisRawOneFormDiff_apply (B : LocalAlmostLeibnizAlgebroid A) (conn : A.LinearEConn)
    (Ω : EForm I F V 1) (u v : Cₛ^∞⟮I; F, V⟯) :
    palaisRawOneFormDiff B conn Ω u v =
      A.anchorDeriv u (Ω ![v]) - A.anchorDeriv v (Ω ![u]) -
        Ω ![modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn u v] := by
  rw [palaisRawOneFormDiff, LinearMap.mk₂_apply, eFormOneEquiv_apply, eFormOneEquiv_apply,
    eFormOneEquiv_apply]

/-- The raw Palais expression (`ec39`) defines an alternating map for every `1`-form `Ω` if and
only if the linear `E`-connection `∇` is admissible (`main.tex:732`). -/
theorem palaisRawOneFormDiff_isAlt_iff_isAdmissibleConn (B : LocalAlmostLeibnizAlgebroid A)
    (conn : A.LinearEConn) :
    (∀ Ω : EForm I F V 1, ∀ v : Cₛ^∞⟮I; F, V⟯, palaisRawOneFormDiff B conn Ω v v = 0) ↔
      IsAdmissibleConn B.toAlmostLeibnizAlgebroid B.locality conn := by
  rw [← modifiedBracket_antisymm_iff]
  constructor
  · intro halt u v
    have hdiag (w : Cₛ^∞⟮I; F, V⟯) :
        modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn w w = 0 := by
      ext x
      obtain ⟨n, _, _, hxU, X, α, hdual, -⟩ := exists_local_dual_frame (I := I) (F := F) (V := V) x
      rw [ContMDiffSection.coe_zero, Pi.zero_apply, hdual x hxU]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have h0 := congrArg (· x) (halt (eFormOneEquiv.symm (α i)) w)
      simp only [palaisRawOneFormDiff_apply, eFormOneEquiv_symm_apply, Matrix.cons_val_zero,
        sub_self, zero_sub, ContMDiffMap.coe_neg, Pi.neg_apply, neg_eq_zero,
        ContMDiffMap.coe_zero, Pi.zero_apply] at h0
      rw [h0, zero_smul]
    have hsum := hdiag (u + v)
    simp only [map_add, LinearMap.add_apply, hdiag u, hdiag v, zero_add, add_zero] at hsum
    exact eq_neg_of_add_eq_zero_right hsum
  · intro hanti Ω v
    have h2 : (2 : ℝ) • modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn v v = 0 := by
      rw [two_smul]; nth_rw 2 [hanti v v]; exact add_neg_cancel _
    have hself : modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn v v = 0 :=
      (smul_eq_zero.mp h2).resolve_left two_ne_zero
    rw [palaisRawOneFormDiff_apply, sub_self, zero_sub, hself, eForm_one_update0, map_zero,
      neg_zero]

/-- The `E`-exterior derivative `d(∇) : Ω^p(E) →ₗ[ℝ] Ω^{p+1}(E)` of an admissible linear
`E`-connection `∇` (`dc15`, `ec39`). -/
def eExtDeriv (B : LocalAlmostLeibnizAlgebroid A) (conn : A.LinearEConn)
    (hadm : IsAdmissibleConn B.toAlmostLeibnizAlgebroid B.locality conn) {p : ℕ} :
    EForm I F V p →ₗ[ℝ] EForm I F V (p + 1) :=
  bracketExtDeriv (modifiedAlmostLie B conn hadm)

theorem eExtDeriv_def (B : LocalAlmostLeibnizAlgebroid A) (conn : A.LinearEConn)
    (hadm : IsAdmissibleConn B.toAlmostLeibnizAlgebroid B.locality conn) {p : ℕ}
    (Ω : EForm I F V p) :
    eExtDeriv B conn hadm Ω = bracketExtDeriv (modifiedAlmostLie B conn hadm) Ω := by
  rw [eExtDeriv]

/-- The projected `E`-exterior derivative `\hat{d}(∇) : Ω^p(E) →ₗ[ℝ] Ω^{p+1}(E)` (`dc15`,
`ec40`). -/
def projEExtDeriv (B : LocalPreLeibnizAlgebroid A)
    (P : LocalityProjector B.toLocalAlmostLeibnizAlgebroid) (conn : A.LinearEConn)
    (hadm : IsAdmissibleConn B.toAlmostLeibnizAlgebroid B.locality conn) {p : ℕ} :
    EForm I F V p →ₗ[ℝ] EForm I F V (p + 1) :=
  bracketExtDeriv (projModifiedPreLie B P conn hadm).toAlmostLieAlgebroid

theorem projEExtDeriv_def (B : LocalPreLeibnizAlgebroid A)
    (P : LocalityProjector B.toLocalAlmostLeibnizAlgebroid) (conn : A.LinearEConn)
    (hadm : IsAdmissibleConn B.toAlmostLeibnizAlgebroid B.locality conn) {p : ℕ}
    (Ω : EForm I F V p) :
    projEExtDeriv B P conn hadm Ω =
      bracketExtDeriv (projModifiedPreLie B P conn hadm).toAlmostLieAlgebroid Ω := by
  rw [projEExtDeriv]

/-- On `0`-forms, `d(∇) f = \hat{d}(∇) f = Df` (`ec44`). -/
theorem eExtDeriv_zero_eq_projEExtDeriv_zero (B : LocalPreLeibnizAlgebroid A)
    (P : LocalityProjector B.toLocalAlmostLeibnizAlgebroid) (conn : A.LinearEConn)
    (hadm : IsAdmissibleConn B.toAlmostLeibnizAlgebroid B.locality conn) (Ω : EForm I F V 0) :
    eExtDeriv B.toLocalAlmostLeibnizAlgebroid conn hadm Ω =
        eFormOneEquiv.symm (A.anchorCoboundary (eFormZeroEquiv Ω)) ∧
      projEExtDeriv B P conn hadm Ω =
        eFormOneEquiv.symm (A.anchorCoboundary (eFormZeroEquiv Ω)) :=
  ⟨bracketExtDeriv_zero _ Ω, bracketExtDeriv_zero _ Ω⟩

/-- Graded Leibniz rule (`ec45`) for `eExtDeriv`. -/
theorem eExtDeriv_wedge (B : LocalAlmostLeibnizAlgebroid A) (conn : A.LinearEConn)
    (hadm : IsAdmissibleConn B.toAlmostLeibnizAlgebroid B.locality conn) {k l : ℕ}
    (Ω₁ : EForm I F V k) (Ω₂ : EForm I F V l) :
    eExtDeriv B conn hadm (eWedge Ω₁ Ω₂) =
      (eWedge (eExtDeriv B conn hadm Ω₁) Ω₂).domDomCongr (finCongr (by omega)) +
        (-1 : ℤ) ^ k • eWedge Ω₁ (eExtDeriv B conn hadm Ω₂) :=
  bracketExtDeriv_wedge (modifiedAlmostLie B conn hadm) rfl Ω₁ Ω₂

/-- Graded Leibniz rule (`ec45`) for `projEExtDeriv`. -/
theorem projEExtDeriv_wedge (B : LocalPreLeibnizAlgebroid A)
    (P : LocalityProjector B.toLocalAlmostLeibnizAlgebroid) (conn : A.LinearEConn)
    (hadm : IsAdmissibleConn B.toAlmostLeibnizAlgebroid B.locality conn) {k l : ℕ}
    (Ω₁ : EForm I F V k) (Ω₂ : EForm I F V l) :
    projEExtDeriv B P conn hadm (eWedge Ω₁ Ω₂) =
      (eWedge (projEExtDeriv B P conn hadm Ω₁) Ω₂).domDomCongr (finCongr (by omega)) +
        (-1 : ℤ) ^ k • eWedge Ω₁ (projEExtDeriv B P conn hadm Ω₂) :=
  bracketExtDeriv_wedge (projModifiedPreLie B P conn hadm).toAlmostLieAlgebroid rfl Ω₁ Ω₂

/-- When `B` is already a `PreLieAlgebroid` (`L = 0`), `eExtDeriv` and `projEExtDeriv` coincide
with `bracketExtDeriv B` (`main.tex:763`). -/
theorem eExtDeriv_eq_of_locality_zero (B : LocalPreLeibnizAlgebroid A)
    (P : LocalityProjector B.toLocalAlmostLeibnizAlgebroid) (conn : A.LinearEConn)
    (hL : B.locality = 0) (hadm : IsAdmissibleConn B.toAlmostLeibnizAlgebroid B.locality conn) :
    ∀ {p : ℕ} (Ω : EForm I F V p),
      eExtDeriv B.toLocalAlmostLeibnizAlgebroid conn hadm Ω =
        projEExtDeriv B P conn hadm Ω := by
  have hbr : (modifiedAlmostLie B.toLocalAlmostLeibnizAlgebroid conn hadm) =
      (projModifiedPreLie B P conn hadm).toAlmostLieAlgebroid := by
    ext u v x
    simp only [modifiedAlmostLie_bracket, projModifiedPreLie_bracket, modifiedBracket_apply,
      projModifiedBracket_eq_sub_map, hL, traceContractL_zero_L, map_zero]
  intro p Ω; simp [eExtDeriv, projEExtDeriv, hbr]

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Canonical `ℝ`-linear embedding of smooth `p`-forms on `M` into `E`-`p`-forms on `TM`. -/
def smoothFormToEForm {p : ℕ} :
    SmoothForm I M ℝ p →ₗ[ℝ] EForm I E (TangentSpace I : M → Type _) p where
  toFun φ :=
    { toFun V :=
        ⟨fun x ↦ φ.1 x (fun i ↦ V i x), by
          intro x₀
          have hφ : ContMDiff I (I.prod 𝓘(ℝ, E [⋀^Fin p]→L[ℝ] ℝ)) ∞
              (fun y ↦ TotalSpace.mk' (E [⋀^Fin p]→L[ℝ] ℝ)
                (E := fun y ↦ TangentSpace I y [⋀^Fin p]→L[ℝ] Bundle.Trivial M ℝ y) y
                (φ.1 y)) := φ.contMDiff
          have happly := hφ.continuousAlternatingMap_bundle_apply (b := id)
            (v := fun i y ↦ V i y) (fun i ↦ (V i).contMDiff) x₀
          have hy := (Bundle.contMDiffAt_totalSpace_iff (IM := I) (IB := I) (n := ∞)).mp happly
          simpa [Bundle.Trivial.eq_trivialization] using hy.2⟩
      map_update_add' V i X Y := by
        obtain rfl : ‹DecidableEq (Fin p)› = instDecidableEqFin p := Subsingleton.elim _ _
        ext x
        have hu : (fun j ↦ Function.update V i (X + Y) j x) =
            Function.update (fun j ↦ V j x) i (X x + Y x) := by
          ext j; by_cases hji : j = i <;> simp [Function.update, hji]
        have hu1 : (fun j ↦ Function.update V i X j x) =
            Function.update (fun j ↦ V j x) i (X x) := by
          ext j; by_cases hji : j = i <;> simp [Function.update, hji]
        have hu2 : (fun j ↦ Function.update V i Y j x) =
            Function.update (fun j ↦ V j x) i (Y x) := by
          ext j; by_cases hji : j = i <;> simp [Function.update, hji]
        change φ.1 x (fun j ↦ Function.update V i (X + Y) j x) =
          φ.1 x (fun j ↦ Function.update V i X j x) +
            φ.1 x (fun j ↦ Function.update V i Y j x)
        rw [hu, hu1, hu2, ContinuousAlternatingMap.map_update_add]
      map_update_smul' V i f X := by
        obtain rfl : ‹DecidableEq (Fin p)› = instDecidableEqFin p := Subsingleton.elim _ _
        ext x
        have hu : (fun j ↦ Function.update V i (f • X) j x) =
            Function.update (fun j ↦ V j x) i (f x • X x) := by
          ext j; by_cases hji : j = i <;> simp [Function.update, hji]
        have hu1 : (fun j ↦ Function.update V i X j x) =
            Function.update (fun j ↦ V j x) i (X x) := by
          ext j; by_cases hji : j = i <;> simp [Function.update, hji]
        change φ.1 x (fun j ↦ Function.update V i (f • X) j x) =
          f x * φ.1 x (fun j ↦ Function.update V i X j x)
        rw [hu, hu1, ContinuousAlternatingMap.map_update_smul, smul_eq_mul]
      map_eq_zero_of_eq' V i j hij hne := by
        ext x
        exact (φ.1 x).map_eq_zero_of_eq (fun k ↦ V k x)
          (by simp [congrArg (· x) hij]) hne }
  map_add' φ ψ := by ext V x; rfl
  map_smul' c φ := by ext V x; rfl

omit [FiniteDimensional ℝ E] [T2Space M] in
@[simp]
theorem smoothFormToEForm_apply {p : ℕ} (φ : SmoothForm I M ℝ p)
    (V : Fin p → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    smoothFormToEForm φ V x = φ.1 x (fun i ↦ V i x) := by
  rw [smoothFormToEForm]; rfl

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- `smoothFormToEForm` intertwines `TauCeti.SmoothForm.wedge` with `eWedge`. -/
theorem smoothFormToEForm_wedge {k l : ℕ} (φ : SmoothForm I M ℝ k) (ψ : SmoothForm I M ℝ l) :
    smoothFormToEForm (SmoothForm.wedge φ ψ) =
      eWedge (smoothFormToEForm φ) (smoothFormToEForm ψ) := by
  ext V x
  have hmul : (k.factorial * l.factorial : ℝ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hmul
  have hL : (k.factorial * l.factorial : ℝ) * smoothFormToEForm (SmoothForm.wedge φ ψ) V x =
      ∑ σ : Equiv.Perm (Fin (k + l)), (Equiv.Perm.sign σ : ℝ) *
        (φ.1 x (fun i ↦ V (σ (Fin.castAdd l i)) x) *
          ψ.1 x (fun j ↦ V (σ (Fin.natAdd k j)) x)) := by
    rw [smoothFormToEForm_apply, SmoothForm.wedge_apply, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hmul, one_mul]
    exact Finset.sum_congr rfl fun σ _ ↦ by simp [Units.smul_def, zsmul_eq_mul]
  have hW : AlternatingMap.pairedWedge (LinearMap.mul C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯)
      (smoothFormToEForm φ) (smoothFormToEForm ψ) =
      eWedge (smoothFormToEForm φ) (smoothFormToEForm ψ) := by
    rw [eWedge_def, AlternatingMap.wedge_def]
  have hR := congrArg (· x) (AlternatingMap.nsmul_factorial_pairedWedge_apply
    (LinearMap.mul C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯) (smoothFormToEForm φ) (smoothFormToEForm ψ) V)
  rw [eForm_nsmul_apply, Nat.cast_mul, hW] at hR
  simp only [ContMDiffMap.coe_sum, Finset.sum_apply, Units.smul_def, contMDiffMap_zsmul_apply,
    LinearMap.mul_apply', ContMDiffMap.coe_mul, Pi.mul_apply] at hR
  rw [hL, hR]
  exact Finset.sum_congr rfl fun σ _ ↦ by simp [smoothFormToEForm_apply]

/-- On `TM`, `bracketExtDeriv` intertwines `smoothFormToEForm` with `TauCeti.mextDerivₗ`
(`main.tex:763`). -/
theorem smoothFormToEForm_mextDeriv {p : ℕ} (φ : SmoothForm I M ℝ p) :
    smoothFormToEForm (mextDerivₗ I p φ) =
      bracketExtDeriv (PreLieAlgebroid.ofLieAlgebroid
        (TauCeti.LieAlgebroid.tangent I M)).toAlmostLieAlgebroid (smoothFormToEForm φ) := by
  cases p with
  | zero =>
    ext V x
    have hv : V = ![V 0] := by ext i; fin_cases i; rfl
    have hvec : (fun i ↦ (![V 0] i) x) = ![V 0 x] := by ext i; fin_cases i; rfl
    rw [hv, smoothFormToEForm_apply, hvec, manifoldExtDeriv_zero, bracketExtDeriv_zero_apply,
      eFormZeroEquiv_apply, AnchoredBundle.anchorDeriv_ofLieAlgebroid,
      TauCeti.LieAlgebroid.anchorDeriv_apply, TauCeti.LieAlgebroid.tangent_anchor_apply]
    rw [show (fun y ↦ φ.1 y 0) = ⇑(smoothFormToEForm φ 0) from
      funext fun y ↦ (smoothFormToEForm_apply φ 0 y).symm]
  | succ p =>
    ext V x
    rw [smoothFormToEForm_apply, manifoldExtDeriv_palais, bracketExtDeriv_palais]
    simp only [ContMDiffMap.coe_add, Pi.add_apply, ContMDiffMap.coe_sum, Finset.sum_apply,
      contMDiffMap_zsmul_apply, Int.cast_pow, Int.cast_neg, Int.cast_one]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [AnchoredBundle.anchorDeriv_ofLieAlgebroid, TauCeti.LieAlgebroid.anchorDeriv_apply,
        TauCeti.LieAlgebroid.tangent_anchor_apply]
      congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Fin.val_succ, ← add_assoc, PreLieAlgebroid.ofLieAlgebroid_bracket]
      congr 1
      let br : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
        (TauCeti.LieAlgebroid.tangent I M).bracket (V i.castSucc) (V j.succ)
      have hvec : Matrix.vecCons (mlieBracket I (V i.castSucc) (V j.succ) x)
          (j.removeNth (i.castSucc.removeNth fun k ↦ V k x)) =
          fun r ↦ Matrix.vecCons br (j.removeNth (i.castSucc.removeNth V)) r x := by
        ext r
        cases r using Fin.cases with
        | zero =>
          exact (TauCeti.LieAlgebroid.tangent_bracket_apply (V i.castSucc) (V j.succ) x).symm
        | succ s => rfl
      rw [hvec, ← smoothFormToEForm_apply]

/-- For any linear `TM`-connection `conn` (whose admissibility holds automatically since `L = 0`),
both `d(∇)` and `\hat{d}(∇)` reduce to the usual manifold exterior derivative `d` on smooth
differential forms (`main.tex:763`). -/
theorem tangent_eExtDeriv_eq_mextDeriv
    (conn : (AnchoredBundle.ofLieAlgebroid (TauCeti.LieAlgebroid.tangent I M)).LinearEConn)
    (P : LocalityProjector (tangentLocalPreLeibniz I M).toLocalAlmostLeibnizAlgebroid)
    (hadm : IsAdmissibleConn (tangentLocalPreLeibniz I M).toAlmostLeibnizAlgebroid
      (tangentLocalPreLeibniz I M).locality conn :=
      by rw [tangentLocalPreLeibniz_locality]; exact tangent_isAdmissibleConn conn)
    {p : ℕ} (φ : SmoothForm I M ℝ p) :
    eExtDeriv (tangentLocalPreLeibniz I M).toLocalAlmostLeibnizAlgebroid conn
        hadm (smoothFormToEForm φ) =
      smoothFormToEForm (mextDerivₗ I p φ) ∧
    projEExtDeriv (tangentLocalPreLeibniz I M) P conn
        hadm (smoothFormToEForm φ) =
      smoothFormToEForm (mextDerivₗ I p φ) := by
  have hbr : modifiedAlmostLie (tangentLocalPreLeibniz I M).toLocalAlmostLeibnizAlgebroid
      conn hadm =
      (PreLieAlgebroid.ofLieAlgebroid
        (TauCeti.LieAlgebroid.tangent I M)).toAlmostLieAlgebroid := by
    ext u v x
    rw [modifiedAlmostLie_bracket, modifiedBracket_apply, tangentLocalPreLeibniz_locality,
      traceContractL_zero_L, sub_zero]
    change (tangentLocalPreLeibniz I M).bracket u v x = _
    rw [tangentLocalPreLeibniz_bracket, PreLieAlgebroid.ofLieAlgebroid_bracket]
  have h1 : eExtDeriv (tangentLocalPreLeibniz I M).toLocalAlmostLeibnizAlgebroid
      conn hadm (smoothFormToEForm φ) = smoothFormToEForm (mextDerivₗ I p φ) := by
    rw [eExtDeriv, hbr, ← smoothFormToEForm_mextDeriv]
  exact ⟨h1, (eExtDeriv_eq_of_locality_zero (tangentLocalPreLeibniz I M) P conn
    tangentLocalPreLeibniz_locality hadm _).symm.trans h1⟩

end ExteriorDerivatives

/-! ### 2. General-degree commutators and repaired `ec42` on `PreLieAlgebroid` -/

section PreLieHigherDegree

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  {A : AnchoredBundle I F V}

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] in
private lemma eInterior_neg_pc {p : ℕ} (u : Cₛ^∞⟮I; F, V⟯) (Ω : EForm I F V (p + 1)) :
    eInterior (-u) Ω = -eInterior u Ω := map_neg eInterior u |> (LinearMap.congr_fun · Ω)

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] in
private lemma sum_pair_vecCons_pc (op : Cₛ^∞⟮I; F, V⟯ → Cₛ^∞⟮I; F, V⟯ → Cₛ^∞⟮I; F, V⟯)
    {p : ℕ} (Ω : EForm I F V (p + 2)) (x : Cₛ^∞⟮I; F, V⟯)
    (w : Fin (p + 2) → Cₛ^∞⟮I; F, V⟯) :
    ∑ i : Fin (p + 2), ∑ j ≥ i, (-1 : ℤ) ^ (i + j + 1 : ℕ) •
        Ω (Matrix.vecCons (op (Matrix.vecCons x w i.castSucc) (Matrix.vecCons x w j.succ))
          (j.removeNth (i.castSucc.removeNth (Matrix.vecCons x w)))) =
      -∑ k, Ω (Function.update w k (op x (w k))) -
        ∑ i : Fin (p + 1), ∑ j ≥ i, (-1 : ℤ) ^ (i + j + 1 : ℕ) •
          (eInterior x Ω) (Matrix.vecCons (op (w i.castSucc) (w j.succ))
            (j.removeNth (i.castSucc.removeNth w))) := by
  have hzero :
      ∑ j ≥ (0 : Fin (p + 2)), (-1 : ℤ) ^ ((0 : Fin (p + 2)) + j + 1 : ℕ) •
          Ω (Matrix.vecCons (op (Matrix.vecCons x w (0 : Fin (p + 2)).castSucc)
            (Matrix.vecCons x w j.succ))
            (j.removeNth ((0 : Fin (p + 2)).castSucc.removeNth (Matrix.vecCons x w)))) =
        -∑ k, Ω (Function.update w k (op x (w k))) := by
    simp only [← Fin.insertNth_removeNth, Ω.map_insertNth]
    simp [Matrix.vecCons, pow_succ, Finset.sum_neg_distrib]
  have hsign (a b : ℕ) : (-1 : ℤ) ^ (a + 1 + (b + 1) + 1) = (-1) ^ (a + b + 1) := by ring
  conv_lhs => rw [Fin.sum_univ_succ, hzero]
  rw [sub_eq_add_neg]; congr 1; rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_Ici_succ, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hΩ (a : Cₛ^∞⟮I; F, V⟯) (r : Fin p → Cₛ^∞⟮I; F, V⟯) :
      Ω (Fin.cons a (Fin.cons x r)) = -(eInterior x Ω) (Fin.cons a r) := by
    have h := congrArg (fun f : EForm I F V p ↦ f r) (eInterior_swap x a Ω)
    simpa [eInterior_apply, Matrix.vecCons] using h
  simp only [← Fin.succ_castSucc, Matrix.vecCons, Fin.cons_succ, Fin.removeNth_succ_cons,
    Fin.val_succ, hsign, hΩ, smul_neg]

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] in
private lemma sum_triple_vecCons_pc
    (op : Cₛ^∞⟮I; F, V⟯ → Cₛ^∞⟮I; F, V⟯ → Cₛ^∞⟮I; F, V⟯ → Cₛ^∞⟮I; F, V⟯)
    {p : ℕ} (Ω : EForm I F V (p + 2)) (x : Cₛ^∞⟮I; F, V⟯)
    (w : Fin (p + 3) → Cₛ^∞⟮I; F, V⟯) :
    ∑ i : Fin (p + 2), ∑ j ≥ i, ∑ k ≥ j, (-1 : ℤ) ^ (i + j + k + 1 : ℕ) •
        Ω (Matrix.vecCons (op (Matrix.vecCons x w i.castSucc.castSucc)
            (Matrix.vecCons x w j.castSucc.succ) (Matrix.vecCons x w k.succ.succ))
          (k.removeNth (j.castSucc.removeNth
            (i.castSucc.castSucc.removeNth (Matrix.vecCons x w))))) =
      ∑ j : Fin (p + 2), ∑ k ≥ j, (-1 : ℤ) ^ (j + k + 1 : ℕ) •
          Ω (Matrix.vecCons (op x (w j.castSucc) (w k.succ))
            (k.removeNth (j.castSucc.removeNth w))) +
        ∑ i : Fin (p + 1), ∑ j ≥ i, ∑ k ≥ j, (-1 : ℤ) ^ (i + j + k + 1 : ℕ) •
          (eInterior x Ω) (Matrix.vecCons (op (w i.castSucc.castSucc)
              (w j.castSucc.succ) (w k.succ.succ))
            (k.removeNth (j.castSucc.removeNth (i.castSucc.castSucc.removeNth w)))) := by
  have hzero :
      ∑ j ≥ (0 : Fin (p + 2)), ∑ k ≥ j, (-1 : ℤ) ^ ((0 : Fin (p + 2)) + j + k + 1 : ℕ) •
          Ω (Matrix.vecCons (op (Matrix.vecCons x w (0 : Fin (p + 2)).castSucc.castSucc)
              (Matrix.vecCons x w j.castSucc.succ) (Matrix.vecCons x w k.succ.succ))
            (k.removeNth (j.castSucc.removeNth
              ((0 : Fin (p + 2)).castSucc.castSucc.removeNth (Matrix.vecCons x w))))) =
        ∑ j : Fin (p + 2), ∑ k ≥ j, (-1 : ℤ) ^ (j + k + 1 : ℕ) •
          Ω (Matrix.vecCons (op x (w j.castSucc) (w k.succ))
            (k.removeNth (j.castSucc.removeNth w))) := by
    have hici : Finset.Ici (0 : Fin (p + 2)) = Finset.univ := by ext m; simp
    rw [hici]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Matrix.vecCons, Fin.removeNth_zero]
  have hsign (a b c : ℕ) :
      (-1 : ℤ) ^ (a + 1 + (b + 1) + (c + 1) + 1) = -(-1) ^ (a + b + c + 1) := by
    have : a + 1 + (b + 1) + (c + 1) + 1 = (a + b + c + 1) + 3 := by omega
    rw [this, pow_add]; norm_num
  conv_lhs => rw [Fin.sum_univ_succ, hzero]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_Ici_succ]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fin.sum_Ici_succ]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hΩ (a : Cₛ^∞⟮I; F, V⟯) (r : Fin p → Cₛ^∞⟮I; F, V⟯) :
      Ω (Fin.cons a (Fin.cons x r)) = -(eInterior x Ω) (Fin.cons a r) := by
    have h := congrArg (fun f : EForm I F V p ↦ f r) (eInterior_swap x a Ω)
    simpa [eInterior_apply, Matrix.vecCons] using h
  simp only [← Fin.succ_castSucc, Matrix.vecCons, Fin.cons_succ, Fin.removeNth_succ_cons,
    Fin.val_succ, hsign, hΩ, smul_neg, neg_smul, neg_neg]

/-- Commutator `[L_u, L_v] - L_{[u, v]}` on a `PreLieAlgebroid` in arbitrary degree `p`
(`ec64`, `main.tex:1140`). -/
theorem preLie_bracketLieDeriv_comm (B : PreLieAlgebroid A) (u v : Cₛ^∞⟮I; F, V⟯) :
    ∀ {p : ℕ} (Ω : EForm I F V p) (w : Fin p → Cₛ^∞⟮I; F, V⟯),
      (bracketLieDeriv B.toAlmostLieAlgebroid u (bracketLieDeriv B.toAlmostLieAlgebroid v Ω) -
        bracketLieDeriv B.toAlmostLieAlgebroid v (bracketLieDeriv B.toAlmostLieAlgebroid u Ω) -
        bracketLieDeriv B.toAlmostLieAlgebroid (B.bracket u v) Ω) w =
        -∑ i : Fin p, Ω (Function.update w i (bracketAssoc B.bracket u v (w i))) := by
  intro p; induction p with
  | zero =>
    intro Ω w
    simp [bracketLieDeriv_apply, preLie_anchorDeriv_bracket]
  | succ p ih =>
    intro Ω w
    obtain ⟨x, t, rfl⟩ : ∃ x t, w = Matrix.vecCons x t :=
      ⟨w 0, Fin.tail w, (Fin.cons_self_tail w).symm⟩
    have hassoc : B.bracket v (B.bracket u x) - B.bracket u (B.bracket v x) +
        B.bracket (B.bracket u v) x = -bracketAssoc B.bracket u v x := by
      rw [bracketAssoc_def]; abel
    have ihx := ih (eInterior x Ω) t
    have hneg : -(Ω (Matrix.vecCons (bracketAssoc B.bracket u v x) t)) =
        Ω (Matrix.vecCons (B.bracket v (B.bracket u x)) t) -
          Ω (Matrix.vecCons (B.bracket u (B.bracket v x)) t) +
          Ω (Matrix.vecCons (B.bracket (B.bracket u v) x) t) := by
      have hm := congrArg (fun s ↦ eInterior s Ω t) hassoc
      rw [map_add, map_sub, eInterior_neg_pc] at hm
      simp only [LinearMap.add_apply, LinearMap.sub_apply, add_apply, sub_apply, neg_apply,
        eInterior_apply] at hm
      exact hm.symm
    have hlhs :
        (bracketLieDeriv B.toAlmostLieAlgebroid u
            (bracketLieDeriv B.toAlmostLieAlgebroid v Ω) -
          bracketLieDeriv B.toAlmostLieAlgebroid v
            (bracketLieDeriv B.toAlmostLieAlgebroid u Ω) -
          bracketLieDeriv B.toAlmostLieAlgebroid (B.bracket u v) Ω) (Matrix.vecCons x t) =
        (eInterior x
          (bracketLieDeriv B.toAlmostLieAlgebroid u
              (bracketLieDeriv B.toAlmostLieAlgebroid v Ω) -
            bracketLieDeriv B.toAlmostLieAlgebroid v
              (bracketLieDeriv B.toAlmostLieAlgebroid u Ω) -
            bracketLieDeriv B.toAlmostLieAlgebroid (B.bracket u v) Ω)) t :=
      (eInterior_apply _ _ _).symm
    rw [hlhs]
    simp only [map_sub, sub_apply]
    simp only [eInterior_bracketLieDeriv, sub_apply, map_sub, eInterior_apply] at ihx ⊢
    rw [Fin.sum_univ_succ, neg_add]
    simp only [Matrix.vecCons, Fin.cons_zero, Fin.cons_succ, ← Fin.cons_update,
      Fin.update_cons_zero]
    have hgroup :
        (bracketLieDeriv B.toAlmostLieAlgebroid u
            (bracketLieDeriv B.toAlmostLieAlgebroid v (eInterior x Ω)) t -
          bracketLieDeriv B.toAlmostLieAlgebroid u (eInterior (B.bracket v x) Ω) t -
          (bracketLieDeriv B.toAlmostLieAlgebroid v (eInterior (B.bracket u x) Ω) t -
            Ω (Fin.cons (B.bracket v (B.bracket u x)) t)) -
          (bracketLieDeriv B.toAlmostLieAlgebroid v
              (bracketLieDeriv B.toAlmostLieAlgebroid u (eInterior x Ω)) t -
            bracketLieDeriv B.toAlmostLieAlgebroid v (eInterior (B.bracket u x) Ω) t -
            (bracketLieDeriv B.toAlmostLieAlgebroid u (eInterior (B.bracket v x) Ω) t -
              Ω (Fin.cons (B.bracket u (B.bracket v x)) t))) -
          (bracketLieDeriv B.toAlmostLieAlgebroid (B.bracket u v) (eInterior x Ω) t -
            Ω (Fin.cons (B.bracket (B.bracket u v) x) t))) =
        (bracketLieDeriv B.toAlmostLieAlgebroid u
            (bracketLieDeriv B.toAlmostLieAlgebroid v (eInterior x Ω)) t -
          bracketLieDeriv B.toAlmostLieAlgebroid v
            (bracketLieDeriv B.toAlmostLieAlgebroid u (eInterior x Ω)) t -
          bracketLieDeriv B.toAlmostLieAlgebroid (B.bracket u v) (eInterior x Ω) t) +
        (Ω (Fin.cons (B.bracket v (B.bracket u x)) t) -
          Ω (Fin.cons (B.bracket u (B.bracket v x)) t) +
          Ω (Fin.cons (B.bracket (B.bracket u v) x) t)) := by
      abel
    rw [hgroup, ihx]
    change _ = -(Ω (Matrix.vecCons (bracketAssoc B.bracket u v x) t)) + _
    rw [hneg]
    simp only [Matrix.vecCons]
    abel

/-- Commutator `[L_u, d_B] Ω` on a `PreLieAlgebroid` in degree `0` (`ec64`). -/
theorem preLie_bracketLieDeriv_bracketExtDeriv_sub_zero (B : PreLieAlgebroid A)
    (u : Cₛ^∞⟮I; F, V⟯) (Ω : EForm I F V 0) :
    bracketLieDeriv B.toAlmostLieAlgebroid u (bracketExtDeriv B.toAlmostLieAlgebroid Ω) -
      bracketExtDeriv B.toAlmostLieAlgebroid (bracketLieDeriv B.toAlmostLieAlgebroid u Ω) = 0 := by
  ext v x
  have hv : v = ![v 0] := by ext i; fin_cases i; rfl
  rw [hv, sub_apply, bracketLieDeriv_apply, Fin.sum_univ_one]
  have hupd : Function.update ![v 0] 0 (B.bracket u (![v 0] 0)) = ![B.bracket u (v 0)] := by
    ext i; fin_cases i; rfl
  rw [hupd, bracketExtDeriv_zero_apply, bracketExtDeriv_zero_apply, bracketExtDeriv_zero_apply,
    eFormZeroEquiv_apply, eFormZeroEquiv_apply, bracketLieDeriv_apply, Finset.univ_eq_empty,
    Finset.sum_empty, sub_zero, preLie_anchorDeriv_bracket]
  simp

/-- Commutator `[L_u, d_B] Ω` on a `PreLieAlgebroid` for `E`-`(p + 1)`-forms in terms of
`bracketAssoc` (`ec64`, `main.tex:1141`). -/
theorem preLie_bracketLieDeriv_bracketExtDeriv_sub (B : PreLieAlgebroid A) (u : Cₛ^∞⟮I; F, V⟯) :
    ∀ {p : ℕ} (Ω : EForm I F V (p + 1)) (v : Fin (p + 2) → Cₛ^∞⟮I; F, V⟯),
      (bracketLieDeriv B.toAlmostLieAlgebroid u (bracketExtDeriv B.toAlmostLieAlgebroid Ω) -
        bracketExtDeriv B.toAlmostLieAlgebroid (bracketLieDeriv B.toAlmostLieAlgebroid u Ω)) v =
        ∑ i : Fin (p + 1), ∑ j ≥ i, (-1 : ℤ) ^ (i + j + 1 : ℕ) •
          Ω (Matrix.vecCons (bracketAssoc B.bracket u (v i.castSucc) (v j.succ))
            (j.removeNth (i.castSucc.removeNth v))) := by
  intro p; induction p with
  | zero =>
    intro Ω v
    obtain ⟨x, w, rfl⟩ : ∃ x w, v = Matrix.vecCons x w :=
      ⟨v 0, Fin.tail v, (Fin.cons_self_tail v).symm⟩
    have hlhs :
        (bracketLieDeriv B.toAlmostLieAlgebroid u
            (bracketExtDeriv B.toAlmostLieAlgebroid Ω) -
          bracketExtDeriv B.toAlmostLieAlgebroid
            (bracketLieDeriv B.toAlmostLieAlgebroid u Ω)) (Matrix.vecCons x w) =
        (eInterior x
          (bracketLieDeriv B.toAlmostLieAlgebroid u
              (bracketExtDeriv B.toAlmostLieAlgebroid Ω) -
            bracketExtDeriv B.toAlmostLieAlgebroid
              (bracketLieDeriv B.toAlmostLieAlgebroid u Ω))) w :=
      (eInterior_apply _ _ _).symm
    rw [hlhs]
    simp only [map_sub, eInterior_bracketLieDeriv, eInterior_bracketExtDeriv_succ]
    have hrew :
        bracketLieDeriv B.toAlmostLieAlgebroid u (bracketLieDeriv B.toAlmostLieAlgebroid x Ω) -
          bracketLieDeriv B.toAlmostLieAlgebroid u
            (bracketExtDeriv B.toAlmostLieAlgebroid (eInterior x Ω)) -
          (bracketLieDeriv B.toAlmostLieAlgebroid (B.bracket u x) Ω -
            bracketExtDeriv B.toAlmostLieAlgebroid (eInterior (B.bracket u x) Ω)) -
          (bracketLieDeriv B.toAlmostLieAlgebroid x (bracketLieDeriv B.toAlmostLieAlgebroid u Ω) -
            (bracketExtDeriv B.toAlmostLieAlgebroid
                (bracketLieDeriv B.toAlmostLieAlgebroid u (eInterior x Ω)) -
              bracketExtDeriv B.toAlmostLieAlgebroid (eInterior (B.bracket u x) Ω))) =
        (bracketLieDeriv B.toAlmostLieAlgebroid u (bracketLieDeriv B.toAlmostLieAlgebroid x Ω) -
          bracketLieDeriv B.toAlmostLieAlgebroid x (bracketLieDeriv B.toAlmostLieAlgebroid u Ω) -
          bracketLieDeriv B.toAlmostLieAlgebroid (B.bracket u x) Ω) -
        (bracketLieDeriv B.toAlmostLieAlgebroid u
            (bracketExtDeriv B.toAlmostLieAlgebroid (eInterior x Ω)) -
          bracketExtDeriv B.toAlmostLieAlgebroid
            (bracketLieDeriv B.toAlmostLieAlgebroid u (eInterior x Ω))) := by
      abel
    rw [hrew, sub_apply, preLie_bracketLieDeriv_bracketExtDeriv_sub_zero, zero_apply, sub_zero,
      preLie_bracketLieDeriv_comm, Fin.sum_univ_one]
    have hici : Finset.Ici (0 : Fin 1) = Finset.univ := by decide
    rw [Fin.sum_univ_one, hici, Fin.sum_univ_one]
    have hupd : Function.update w 0 (bracketAssoc B.bracket u x (w 0)) =
        Matrix.vecCons (bracketAssoc B.bracket u x (w 0))
          ((0 : Fin 1).removeNth ((0 : Fin 1).castSucc.removeNth (Matrix.vecCons x w))) := by
      ext i; fin_cases i; rfl
    simp [hupd]
  | succ p ih =>
    intro Ω v
    obtain ⟨x, w, rfl⟩ : ∃ x w, v = Matrix.vecCons x w :=
      ⟨v 0, Fin.tail v, (Fin.cons_self_tail v).symm⟩
    have hlhs :
        (bracketLieDeriv B.toAlmostLieAlgebroid u
            (bracketExtDeriv B.toAlmostLieAlgebroid Ω) -
          bracketExtDeriv B.toAlmostLieAlgebroid
            (bracketLieDeriv B.toAlmostLieAlgebroid u Ω)) (Matrix.vecCons x w) =
        (eInterior x
          (bracketLieDeriv B.toAlmostLieAlgebroid u
              (bracketExtDeriv B.toAlmostLieAlgebroid Ω) -
            bracketExtDeriv B.toAlmostLieAlgebroid
              (bracketLieDeriv B.toAlmostLieAlgebroid u Ω))) w :=
      (eInterior_apply _ _ _).symm
    rw [hlhs]
    simp only [map_sub, eInterior_bracketLieDeriv, eInterior_bracketExtDeriv_succ]
    have hrew :
        bracketLieDeriv B.toAlmostLieAlgebroid u (bracketLieDeriv B.toAlmostLieAlgebroid x Ω) -
          bracketLieDeriv B.toAlmostLieAlgebroid u
            (bracketExtDeriv B.toAlmostLieAlgebroid (eInterior x Ω)) -
          (bracketLieDeriv B.toAlmostLieAlgebroid (B.bracket u x) Ω -
            bracketExtDeriv B.toAlmostLieAlgebroid (eInterior (B.bracket u x) Ω)) -
          (bracketLieDeriv B.toAlmostLieAlgebroid x (bracketLieDeriv B.toAlmostLieAlgebroid u Ω) -
            (bracketExtDeriv B.toAlmostLieAlgebroid
                (bracketLieDeriv B.toAlmostLieAlgebroid u (eInterior x Ω)) -
              bracketExtDeriv B.toAlmostLieAlgebroid (eInterior (B.bracket u x) Ω))) =
        (bracketLieDeriv B.toAlmostLieAlgebroid u (bracketLieDeriv B.toAlmostLieAlgebroid x Ω) -
          bracketLieDeriv B.toAlmostLieAlgebroid x (bracketLieDeriv B.toAlmostLieAlgebroid u Ω) -
          bracketLieDeriv B.toAlmostLieAlgebroid (B.bracket u x) Ω) -
        (bracketLieDeriv B.toAlmostLieAlgebroid u
            (bracketExtDeriv B.toAlmostLieAlgebroid (eInterior x Ω)) -
          bracketExtDeriv B.toAlmostLieAlgebroid
            (bracketLieDeriv B.toAlmostLieAlgebroid u (eInterior x Ω))) := by
      abel
    rw [hrew, sub_apply, preLie_bracketLieDeriv_comm, ih,
      sum_pair_vecCons_pc (fun a b ↦ bracketAssoc B.bracket u a b)]

/-- **Repaired `ec42` for all `E`-`(p + 1)`-forms** on a `PreLieAlgebroid`:
`(d_B^2 Ω)(v) = \sum_{i < j < k} (-1)^{i + j + k + 1} Ω(Assoc(v_i, v_j, v_k), ...)`,
carrying a minus sign relative to `main.tex:744`. -/
theorem bracketExtDeriv_sq_apply (B : PreLieAlgebroid A) :
    ∀ {p : ℕ} (Ω : EForm I F V (p + 1)) (v : Fin (p + 3) → Cₛ^∞⟮I; F, V⟯),
      bracketExtDeriv B.toAlmostLieAlgebroid (bracketExtDeriv B.toAlmostLieAlgebroid Ω) v =
        ∑ i : Fin (p + 1), ∑ j ≥ i, ∑ k ≥ j, (-1 : ℤ) ^ (i + j + k + 1 : ℕ) •
          Ω (Matrix.vecCons
              (bracketAssoc B.bracket (v i.castSucc.castSucc) (v j.castSucc.succ) (v k.succ.succ))
              (k.removeNth (j.castSucc.removeNth (i.castSucc.castSucc.removeNth v)))) := by
  intro p; induction p with
  | zero =>
    intro Ω v
    have hv : v = ![v 0, v 1, v 2] := by ext i; fin_cases i <;> rfl
    have hici : Finset.Ici (0 : Fin 1) = Finset.univ := by decide
    rw [hv, bracketExtDeriv_sq_one_form, Fin.sum_univ_one, hici, Fin.sum_univ_one, hici,
      Fin.sum_univ_one]
    have hp : (-1 : ℤ) ^ ((0 : Fin 1).val + (0 : Fin 1).val + (0 : Fin 1).val + 1) = -1 := by
      decide
    rw [hp, neg_one_smul]
    congr 2
  | succ p ih =>
    intro Ω v
    obtain ⟨x, w, rfl⟩ : ∃ x w, v = Matrix.vecCons x w :=
      ⟨v 0, Fin.tail v, (Fin.cons_self_tail v).symm⟩
    have hstep : eInterior x
        (bracketExtDeriv B.toAlmostLieAlgebroid (bracketExtDeriv B.toAlmostLieAlgebroid Ω)) =
      (bracketLieDeriv B.toAlmostLieAlgebroid x (bracketExtDeriv B.toAlmostLieAlgebroid Ω) -
        bracketExtDeriv B.toAlmostLieAlgebroid (bracketLieDeriv B.toAlmostLieAlgebroid x Ω)) +
      bracketExtDeriv B.toAlmostLieAlgebroid
        (bracketExtDeriv B.toAlmostLieAlgebroid (eInterior x Ω)) := by
      rw [eInterior_bracketExtDeriv_succ, eInterior_bracketExtDeriv_succ, map_sub]; abel
    have h0 := congrArg (fun f : EForm I F V (p + 3) ↦ f w) hstep
    rw [eInterior_apply, add_apply, preLie_bracketLieDeriv_bracketExtDeriv_sub, ih] at h0
    rw [h0, ← sum_triple_vecCons_pc (fun a b c ↦ bracketAssoc B.bracket a b c)]

/-- If `bracketAssoc B.bracket = 0` (e.g. a Lie algebroid), then `d_B^2 = 0` in every degree
(`main.tex:753, 942`). -/
theorem preLie_bracketExtDeriv_sq_eq_zero_of_assoc_zero (B : PreLieAlgebroid A)
    (hassoc : ∀ u v w : Cₛ^∞⟮I; F, V⟯, bracketAssoc B.bracket u v w = 0) :
    ∀ {p : ℕ} (Ω : EForm I F V p),
      bracketExtDeriv B.toAlmostLieAlgebroid (bracketExtDeriv B.toAlmostLieAlgebroid Ω) = 0
  | 0, Ω => bracketExtDeriv_sq_zero_form B Ω
  | p + 1, Ω => by
    ext v x
    rw [bracketExtDeriv_sq_apply]
    simp only [hassoc, zero_apply, ContMDiffMap.coe_zero, Pi.zero_apply]
    have h0 (r : Fin p → Cₛ^∞⟮I; F, V⟯) :
        Ω (Matrix.vecCons (0 : Cₛ^∞⟮I; F, V⟯) r) = 0 := by
      rw [← eInterior_apply, LinearMap.map_zero, LinearMap.zero_apply, zero_apply]
    simp [h0]

section ProjSq

variable [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I]

/-- **Repaired `ec42` for `projEExtDeriv` (`\hat{d}(∇)^2`)** on any `LocalPreLeibnizAlgebroid`.
-/
theorem projEExtDeriv_sq_apply (B : LocalPreLeibnizAlgebroid A)
    (P : LocalityProjector B.toLocalAlmostLeibnizAlgebroid) (conn : A.LinearEConn)
    (hadm : IsAdmissibleConn B.toAlmostLeibnizAlgebroid B.locality conn) {p : ℕ}
    (Ω : EForm I F V (p + 1)) (v : Fin (p + 3) → Cₛ^∞⟮I; F, V⟯) :
    projEExtDeriv B P conn hadm (projEExtDeriv B P conn hadm Ω) v =
      ∑ i : Fin (p + 1), ∑ j ≥ i, ∑ k ≥ j, (-1 : ℤ) ^ (i + j + k + 1 : ℕ) •
        Ω (Matrix.vecCons
            (bracketAssoc (projModifiedBracket P conn) (v i.castSucc.castSucc) (v j.castSucc.succ)
              (v k.succ.succ))
            (k.removeNth (j.castSucc.removeNth (i.castSucc.castSucc.removeNth v)))) := by
  simpa only [projEExtDeriv, projModifiedPreLie_bracket] using
    bracketExtDeriv_sq_apply (projModifiedPreLie B P conn hadm) Ω v

/-- Nilpotency of `\hat{d}(∇)` on `0`-forms (`ec41`): `\hat{d}(∇)^2 f = 0`. -/
theorem projEExtDeriv_sq_zero_form (B : LocalPreLeibnizAlgebroid A)
    (P : LocalityProjector B.toLocalAlmostLeibnizAlgebroid) (conn : A.LinearEConn)
    (hadm : IsAdmissibleConn B.toAlmostLeibnizAlgebroid B.locality conn) (Ω : EForm I F V 0) :
    projEExtDeriv B P conn hadm (projEExtDeriv B P conn hadm Ω) = 0 :=
  bracketExtDeriv_sq_zero_form (projModifiedPreLie B P conn hadm) Ω

end ProjSq

end PreLieHigherDegree

end Papers.arxiv_2108_10199
