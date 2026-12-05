module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Klatt, "A Generalization of Thorpe's
   Inequality", arXiv:2106.13848, https://arxiv.org/abs/2106.13848. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.IndexTheory.CharacteristicForm
public import PaperLib.LinearAlgebra.Alternating.DividedPower
public import PaperLib.LinearAlgebra.Determinant.Pfaffian
public import Papers.arxiv_2106_13848.CurvatureSplittings
public import TauCeti.LinearAlgebra.ExteriorPower.Projection

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.InnerProductSpace.HodgeStar.AlternatingForm
import TauCeti.GroupTheory.Perm.Basic

/-!
# Pontryagin and Euler Forms for the Generalized Thorpe Inequality

Lean 4 formalization (under standard Lean axioms) of Sections 3.1–3.2 (`lines 135–181`) of
Brian Klatt, *A Generalization of Thorpe's Inequality* (`main.tex`,
`arXiv:2106.13848v1`): `twoFormToCenter`, `centerToForm`, `formVolumeCoeff`, `GL_l`-invariant
Pontryagin forms (Prop. 3.1), `SO(4k)`-invariant Euler form (Prop. 3.2), and matches with
`TauCeti.firstPontryaginDensity` and `TauCeti.chernGaussBonnetDensity`.

## Formalization Notes
None.
-/

public section
noncomputable section
namespace Papers.arxiv_2106_13848
open Bundle FiberBundle Module TauCeti exteriorPower DifferentialGeometry
open scoped ContDiff Manifold Matrix RealInnerProductSpace TensorProduct

/-! ### Center Embedding, Top-Form Extraction, and Pfaffian Bridge -/
section CenterAlgebra
/-- Every degree-`2` element of an exterior algebra lies in the commutative center. -/
theorem mem_center_of_mem_exteriorPower_two {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {x : ExteriorAlgebra R M} (hx : x ∈ ⋀[R]^2 M) :
    x ∈ Subalgebra.center R (ExteriorAlgebra R M) := by
  rw [Subalgebra.mem_center_iff]; intro y; induction y using ExteriorAlgebra.induction with
  | algebraMap r => exact Algebra.commutes r x
  | ι z => rw [← exteriorPower.ιMulti_span_fixedDegree] at hx; induction hx using
      Submodule.span_induction with
    | mem _ hm => obtain ⟨v, rfl⟩ := hm; rw [ExteriorAlgebra.ι_mul_ιMulti_anticomm]; simp
    | zero => simp | add _ _ _ _ ha hb => rw [mul_add, add_mul, ha, hb]
    | smul r _ _ ha => rw [smul_mul_assoc, mul_smul_comm, ha]
  | mul _ _ ha hb => rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
  | add _ _ ha hb => rw [add_mul, mul_add, ha, hb]
private theorem coe_ofEq {V : Type*} [AddCommGroup V] [Module ℝ V] {p q : ℕ} (h : p = q)
    (u : ⋀[ℝ]^p V) : ((LinearEquiv.ofEq (⋀[ℝ]^p V) (⋀[ℝ]^q V)
      (congrArg (fun d ↦ ⋀[ℝ]^d V) h) u : ⋀[ℝ]^q V) : ExteriorAlgebra ℝ V) = u := by subst h; rfl
private def finsetPowersetCardEquiv (n m : ℕ) : ((Finset.univ : Finset (Fin n)).powersetCard m :
    Finset (Finset (Fin n))) ≃ Set.powersetCard (Fin n) m :=
  ⟨fun J ↦ ⟨J.1, (Finset.mem_powersetCard.mp J.2).2⟩, fun a ↦ ⟨a.1, Finset.mem_powersetCard.mpr
    ⟨Finset.subset_univ _, a.2⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
section RealSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
private theorem inner_ofEq_ιMulti {m₁ m₂ : ℕ} (h : m₁ = m₂) (x : ⋀[ℝ]^m₁ V) (v : Fin m₁ → V) :
    ⟪LinearEquiv.ofEq (⋀[ℝ]^m₁ V) (⋀[ℝ]^m₂ V) (congrArg (fun d ↦ ⋀[ℝ]^d V) h) x,
        ιMulti ℝ m₂ (v ∘ Fin.cast h.symm)⟫ = ⟪x, ιMulti ℝ m₁ v⟫ := by subst h; rfl
/-- Embedding of alternating `2`-forms into `Subalgebra.center ℝ (ExteriorAlgebra ℝ V)`. -/
def twoFormToCenter : (V [⋀^Fin 2]→L[ℝ] ℝ) →ₗ[ℝ] Subalgebra.center ℝ (ExteriorAlgebra ℝ V) :=
  ⟨⟨fun α ↦ ⟨((alternatingFormEquiv V 2).symm α : ExteriorAlgebra ℝ V),
      mem_center_of_mem_exteriorPower_two ((alternatingFormEquiv V 2).symm α).2⟩,
    fun _ _ ↦ by ext; simp⟩, fun _ _ ↦ by ext; simp⟩
/-- Definitional unfolding of `twoFormToCenter`. -/
theorem twoFormToCenter_def (α : V [⋀^Fin 2]→L[ℝ] ℝ) : twoFormToCenter α =
    ⟨((alternatingFormEquiv V 2).symm α : ExteriorAlgebra ℝ V),
      mem_center_of_mem_exteriorPower_two ((alternatingFormEquiv V 2).symm α).2⟩ := by rfl
/-- Coercion of `twoFormToCenter α` to `ExteriorAlgebra ℝ V`. -/
@[simp, grind =] theorem twoFormToCenter_coe (α : V [⋀^Fin 2]→L[ℝ] ℝ) : (twoFormToCenter α :
    ExteriorAlgebra ℝ V) = ((alternatingFormEquiv V 2).symm α : ExteriorAlgebra ℝ V) := by rfl
variable (V) in
/-- Projection extracting a continuous alternating `d`-form from `Subalgebra.center`. -/
def centerToForm (d : ℕ) : Subalgebra.center ℝ (ExteriorAlgebra ℝ V) →ₗ[ℝ] (V [⋀^Fin d]→L[ℝ] ℝ) :=
  (alternatingFormEquiv V d).toLinearMap.comp ((TauCeti.exteriorPower.proj ℝ V d).comp
    (Subalgebra.center ℝ (ExteriorAlgebra ℝ V)).val.toLinearMap)
/-- Definitional unfolding of `centerToForm`. -/
theorem centerToForm_def (d : ℕ) : centerToForm V d = (alternatingFormEquiv V d).toLinearMap.comp
    ((TauCeti.exteriorPower.proj ℝ V d).comp
      (Subalgebra.center ℝ (ExteriorAlgebra ℝ V)).val.toLinearMap) := by rfl
/-- Evaluating `centerToForm V d` on a degree-`p` exterior element (`p = d`). -/
@[simp] theorem centerToForm_coe_ofEq {d p : ℕ} (hp : p = d) (x : ⋀[ℝ]^p V)
    (hx : (x : ExteriorAlgebra ℝ V) ∈ Subalgebra.center ℝ (ExteriorAlgebra ℝ V)) :
    centerToForm V d ⟨(x : ExteriorAlgebra ℝ V), hx⟩ = alternatingFormEquiv V d (LinearEquiv.ofEq
      (⋀[ℝ]^p V) (⋀[ℝ]^d V) (congrArg (fun n ↦ ⋀[ℝ]^n V) hp) x) := by
  subst hp; simp [centerToForm, TauCeti.exteriorPower.proj_coe]
/-- Scalar volume coefficient of a top-degree continuous alternating form relative to `oV`. -/
def formVolumeCoeff {m : ℕ} [Fact (finrank ℝ V = m)] (oV : _root_.Orientation ℝ V (Fin m)) :
    (V [⋀^Fin m]→L[ℝ] ℝ) →ₗ[ℝ] ℝ := oV.volumeEquiv.toLinearMap.comp ((LinearEquiv.ofEq (⋀[ℝ]^m V)
  (⋀[ℝ]^(finrank ℝ V) V) (congrArg (fun d ↦ ⋀[ℝ]^d V)
    (Fact.out (p := finrank ℝ V = m)).symm)).toLinearMap.comp
  (alternatingFormEquiv V m).symm.toLinearMap)
/-- Definitional unfolding of `formVolumeCoeff`. -/
theorem formVolumeCoeff_def {m : ℕ} [Fact (finrank ℝ V = m)]
    (oV : _root_.Orientation ℝ V (Fin m)) : formVolumeCoeff oV = oV.volumeEquiv.toLinearMap.comp
      ((LinearEquiv.ofEq (⋀[ℝ]^m V) (⋀[ℝ]^(finrank ℝ V) V) (congrArg (fun d ↦ ⋀[ℝ]^d V)
        (Fact.out (p := finrank ℝ V = m)).symm)).toLinearMap.comp
          (alternatingFormEquiv V m).symm.toLinearMap) := by rfl
/-- Evaluation of `formVolumeCoeff oV` on a top-degree form `α`. -/
@[simp, grind =] theorem formVolumeCoeff_apply {m : ℕ} [Fact (finrank ℝ V = m)]
    (oV : _root_.Orientation ℝ V (Fin m)) (α : V [⋀^Fin m]→L[ℝ] ℝ) : formVolumeCoeff oV α =
      oV.volumeEquiv (LinearEquiv.ofEq (⋀[ℝ]^m V) (⋀[ℝ]^(finrank ℝ V) V) (congrArg
        (fun d ↦ ⋀[ℝ]^d V) (Fact.out (p := finrank ℝ V = m)).symm)
        ((alternatingFormEquiv V m).symm α)) := by rfl
private theorem formVolumeCoeff_centerToForm_of_coe_eq {d p : ℕ} [Fact (finrank ℝ V = d)]
    (oV : _root_.Orientation ℝ V (Fin d)) (hp : p = d)
    (z : Subalgebra.center ℝ (ExteriorAlgebra ℝ V)) (u : ⋀[ℝ]^p V)
    (hz : (z : ExteriorAlgebra ℝ V) = u) : formVolumeCoeff oV (centerToForm V d z) =
      oV.volumeEquiv (LinearEquiv.ofEq (⋀[ℝ]^p V) (⋀[ℝ]^(finrank ℝ V) V) (congrArg
        (fun n ↦ ⋀[ℝ]^n V) (hp.trans (Fact.out (p := finrank ℝ V = d)).symm)) u) := by
  subst hp; rw [show z = ⟨u, hz ▸ z.2⟩ from Subtype.ext hz, centerToForm_coe_ofEq rfl,
    formVolumeCoeff_apply, LinearEquiv.symm_apply_apply]
  exact congrArg oV.volumeEquiv (Subtype.ext (by
    rw [coe_ofEq (Fact.out (p := finrank ℝ V = p)).symm, coe_ofEq rfl,
      coe_ofEq (rfl.trans (Fact.out (p := finrank ℝ V = p)).symm)]))
/-- Every top-degree form equals `formVolumeCoeff oV α • oV.volumeFormL`. -/
theorem eq_formVolumeCoeff_smul_volumeFormL {m : ℕ} [Fact (finrank ℝ V = m)]
    (oV : _root_.Orientation ℝ V (Fin m)) (α : V [⋀^Fin m]→L[ℝ] ℝ) :
    α = formVolumeCoeff oV α • oV.volumeFormL := by
  ext v; have hdim : finrank ℝ V = m := Fact.out
  rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, Orientation.volumeFormL_apply,
    ← inner_alternatingFormEquiv_symm_ιMulti α v, ← inner_ofEq_ιMulti hdim.symm _ v,
    oV.inner_eq_volumeEquiv_mul_volumeEquiv, Orientation.volumeEquiv_ιMulti,
    formVolumeCoeff_apply]; rfl
/-- `formVolumeCoeff oV` sends `oV.volumeFormL` to `1`. -/
theorem formVolumeCoeff_volumeFormL {m : ℕ} [Fact (finrank ℝ V = m)]
    (oV : _root_.Orientation ℝ V (Fin m)) : formVolumeCoeff oV oV.volumeFormL = 1 := by
  let b := (stdOrthonormalBasis ℝ V).reindex (finCongr (Fact.out (p := finrank ℝ V = m)))
  have h := congrArg (· b) (eq_formVolumeCoeff_smul_volumeFormL oV oV.volumeFormL)
  rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, Orientation.volumeFormL_apply] at h
  exact mul_left_injective₀ (Orientation.volumeForm_apply_ne_zero_iff.mpr
    b.toBasis.linearIndependent) (h.symm.trans (one_mul _).symm)
private theorem biForm_volumeEquiv_eq_mul_volumeForm {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {m n : ℕ} [Fact (finrank ℝ V = m)]
    [Fact (finrank ℝ W = n)] (oV : _root_.Orientation ℝ V (Fin m))
    (oW : _root_.Orientation ℝ W (Fin n)) (T : BiForm ℝ V W (finrank ℝ V) (finrank ℝ W))
    (s : OrthonormalBasis (Fin n) ℝ W) : oV.volumeEquiv (T.evalRight (s ∘ Fin.cast
      (Fact.out (p := finrank ℝ W = n)))) = BiForm.volumeEquiv oV oW T * oW.volumeForm s := by
  induction T using TensorProduct.inductionOn with
  | tmul x y => have hdim : finrank ℝ W = n := Fact.out; rw [BiForm.evalRight_tmul, map_smul,
      smul_eq_mul, BiForm.volumeEquiv_tmul, oW.inner_eq_volumeEquiv_mul_volumeEquiv,
      oW.volumeEquiv_ιMulti, show (s ∘ Fin.cast hdim) ∘ ⇑(finCongr hdim.symm) = s from rfl]; ring
  | add _ _ h₁ h₂ => simp only [BiForm.evalRight_add, map_add, h₁, h₂, add_mul]
end RealSpace
section PfaffianBridge
private def pairAltProd {R' M' A : Type*} [CommSemiring R'] [AddCommMonoid M'] [Module R' M']
    [CommRing A] [Algebra R' A] (α : M' [⋀^Fin 2]→ₗ[R'] A) (m : ℕ) (v : Fin (2 * m) → M') : A :=
  ∏ j : Fin m, α ![v ⟨2 * j.1, by omega⟩, v ⟨2 * j.1 + 1, by omega⟩]
private theorem two_pow_nsmul_wedgePow_two_apply {R' M' A : Type*} [CommSemiring R']
    [AddCommMonoid M'] [Module R' M'] [CommRing A] [Algebra R' A] [Algebra ℝ A]
    (α : M' [⋀^Fin 2]→ₗ[R'] A) : ∀ (m : ℕ) (v : Fin (2 * m) → M'), (2 ^ m) •
      AlternatingMap.wedgePow α m v =
      ∑ σ : Equiv.Perm (Fin (2 * m)), Equiv.Perm.sign σ • pairAltProd α m (v ∘ σ)
  | 0, _ => by simp [pairAltProd]
  | m + 1, v => by
    let e : Fin (2 + 2 * m) ≃ Fin (2 * (m + 1)) := finCongr (by ring)
    have hmul := congrArg ((2 ^ m) • ·) (AlternatingMap.nsmul_factorial_pairedWedge_apply
      (LinearMap.mul R' A) α (AlternatingMap.wedgePow α m) (v ∘ e))
    simp only [Nat.factorial_two, ← AlternatingMap.wedge_def, smul_apply, LinearMap.mul_apply',
      Finset.smul_sum, smul_comm (2 ^ m)] at hmul
    simp only [← mul_smul_comm (2 ^ m), two_pow_nsmul_wedgePow_two_apply α m, Finset.mul_sum,
      mul_smul_comm] at hmul
    rw [← mul_smul, show 2 * (2 * m).factorial * 2 ^ m = (2 * m).factorial * 2 ^ (m + 1) by ring,
      mul_smul, ← AlternatingMap.domDomCongr_apply (v := v) e,
      ← AlternatingMap.wedgePow_succ] at hmul
    let ext : Equiv.Perm (Fin (2 * m)) → Equiv.Perm (Fin (2 * (m + 1))) :=
      fun τ ↦ e.permCongr (finSumFinEquiv.permCongr (Equiv.Perm.sumCongr 1 τ))
    have hs (j : Fin m) (k : ℕ) (hk : 2 * j.succ.1 + k < 2 * (m + 1)) : e.symm
        ⟨2 * j.succ.1 + k, hk⟩ = Fin.natAdd 2 ⟨2 * j.1 + k, by have := Fin.val_succ j; omega⟩ :=
      Fin.ext (by simp [e, Fin.val_succ] at hk ⊢; omega)
    have hs0 (j : Fin m) (hk : 2 * j.succ.1 < 2 * (m + 1)) :
        e.symm ⟨2 * j.succ.1, hk⟩ = Fin.natAdd 2 ⟨2 * j.1, by omega⟩ := hs j 0 hk
    rw [Fintype.sum_equiv e.permCongr _ (fun σ ↦ Equiv.Perm.sign σ • ∑ τ : Equiv.Perm
        (Fin (2 * m)), Equiv.Perm.sign τ • pairAltProd α (m + 1) (v ∘ ⇑(σ * ext τ))) fun σ ↦ by
      rw [Equiv.Perm.sign_permCongr]; refine congrArg (Equiv.Perm.sign σ • ·) (Finset.sum_congr
        rfl fun τ _ ↦ congrArg (Equiv.Perm.sign τ • ·) ?_)
      dsimp only [pairAltProd]; rw [Fin.prod_univ_succ]; refine congrArg₂ (· * ·) (congrArg α
        (funext fun i ↦ by fin_cases i <;> rfl)) (Finset.prod_congr rfl fun j _ ↦ ?_)
      simp only [Equiv.Perm.mul_apply, ext, Equiv.permCongr_apply, hs0 j, hs j 1,
        finSumFinEquiv_symm_apply_natAdd, Function.comp_apply]; rfl,
      sum_sign_smul_sum_sign_smul_eq_card_nsmul ext (fun _ ↦ by simp [ext])
        (fun σ : Equiv.Perm (Fin (2 * (m + 1))) ↦ pairAltProd α (m + 1) (v ∘ σ)),
      Fintype.card_perm, Fintype.card_fin] at hmul
    simpa only [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, ← mul_assoc, inv_mul_cancel₀
      (by positivity : ((2 * m).factorial : ℝ) ≠ 0), one_mul, one_smul ℝ] using
      congrArg ((((2 * m).factorial : ℝ)⁻¹) • ·) hmul
private theorem nsmul_pfaffian_eq_sum_perm {A : Type*} [CommRing A] [Algebra ℝ A] {m : ℕ}
    {M : Matrix (Fin (2 * m)) (Fin (2 * m)) A} (hM : M.IsAlternating) :
    ((2 ^ m * m.factorial : ℝ) • hM.pfaffian) = ∑ σ : Equiv.Perm (Fin (2 * m)),
      Equiv.Perm.sign σ • ∏ j : Fin m, M (σ ⟨2 * j.1, by omega⟩) (σ ⟨2 * j.1 + 1, by omega⟩) := by
  have h1 := congrArg (fun f : (Fin (2 * m) → A) [⋀^Fin (2 * m)]→ₗ[A] A ↦ (2 ^ m) •
      f (fun i ↦ Pi.single i 1))
    (AlternatingMap.wedgePow_two_eq_factorial_smul_dividedPow hM.toAlternatingMap m)
  rw [smul_apply, smul_smul, ← Matrix.IsAlternating.pfaffian_def] at h1
  conv_rhs at h1 => rw [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [← h1, two_pow_nsmul_wedgePow_two_apply]; exact Finset.sum_congr rfl fun σ _ ↦ congrArg
    (Equiv.Perm.sign σ • ·) (Finset.prod_congr rfl fun j _ ↦ by simp)
private theorem list_prod_coe_twoFormToCenter {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] : ∀ {m : ℕ} (α : Fin m → V [⋀^Fin 2]→L[ℝ] ℝ),
      (List.ofFn fun i : Fin m ↦ (twoFormToCenter (α i) : ExteriorAlgebra ℝ V)).prod =
        ((∏ i : Fin m, twoFormToCenter (α i) : Subalgebra.center ℝ (ExteriorAlgebra ℝ V)) :
          ExteriorAlgebra ℝ V)
  | 0, _ => by simp
  | _ + 1, _ => by simp only [List.ofFn_succ', List.concat_eq_append, List.prod_append,
      List.prod_singleton, Fin.prod_univ_castSucc, Subalgebra.coe_mul,
      list_prod_coe_twoFormToCenter]
end PfaffianBridge
end CenterAlgebra

/-! ### Sections 3.1–3.2: Pontryagin Class and Euler Class -/
section CharacteristicFormsSec
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {ξ : M → Type*} [TopologicalSpace (TotalSpace F ξ)] [∀ x, NormedAddCommGroup (ξ x)]
  [∀ x, InnerProductSpace ℝ (ξ x)] [FiberBundle F ξ] [VectorBundle ℝ F ξ]
  [ContMDiffVectorBundle ∞ F ξ I] (cov : CovariantDerivative I F ξ)
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
/-- Curvature `2`-form matrix `R^a_b` in `Subalgebra.center ℝ (ExteriorAlgebra ℝ (T_x M))`. -/
def curvatureMatrixCenter {ι : Type*} (x : M) (s : Basis ι ℝ (ξ x)) :
    Matrix ι ι (Subalgebra.center ℝ (ExteriorAlgebra ℝ (TangentSpace I x))) :=
  Matrix.of fun a b ↦ twoFormToCenter (curvatureUpperForm cov x s a b)
/-- Definitional unfolding of `curvatureMatrixCenter`. -/
theorem curvatureMatrixCenter_def {ι : Type*} (x : M) (s : Basis ι ℝ (ξ x)) :
    curvatureMatrixCenter cov x s =
      Matrix.of fun a b ↦ twoFormToCenter (curvatureUpperForm cov x s a b) := by rfl
/-- Entrywise evaluation of `curvatureMatrixCenter`. -/
@[simp, grind =] theorem curvatureMatrixCenter_apply {ι : Type*} (x : M) (s : Basis ι ℝ (ξ x))
    (a b : ι) :
    curvatureMatrixCenter cov x s a b = twoFormToCenter (curvatureUpperForm cov x s a b) := by rfl
/-- Change-of-basis conjugation `R' = P⁻¹ R P` for `curvatureMatrixCenter`. -/
theorem curvatureMatrixCenter_changeBasis {ι : Type*} [Fintype ι] (x : M)
    (s s' : Basis ι ℝ (ξ x)) :
    let ιC := algebraMap ℝ (Subalgebra.center ℝ (ExteriorAlgebra ℝ (TangentSpace I x)))
    curvatureMatrixCenter cov x s' =
      (s'.toMatrix s).map ιC * curvatureMatrixCenter cov x s * (s.toMatrix s').map ιC := by
  intro ιC; let P := s.toMatrix s'; let Q := s'.toMatrix s
  have hrepr (w : ξ x) (a : ι) : s'.repr w a = ∑ i, Q a i * s.repr w i := by
    rw [← Basis.coord_apply]; conv_lhs => rw [← s.sum_repr w]
    simp only [map_sum, map_smul, smul_eq_mul, Basis.coord_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm, ← Basis.toMatrix_apply]
  have hform (a b : ι) : curvatureUpperForm cov x s' a b =
      ∑ i, ∑ j, (Q a i * P j b) • curvatureUpperForm cov x s i j := by
    ext u; rw [curvatureUpperForm_apply, ← Basis.coord_apply, ← s.sum_toMatrix_smul_self s' b]
    simp only [map_sum, map_smul, smul_eq_mul, Basis.coord_apply, hrepr, Finset.mul_sum,
      ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl
      fun j _ ↦ by rw [curvatureUpperForm_apply]; ring
  refine Matrix.ext fun a b ↦ ?_; simp only [curvatureMatrixCenter_apply, hform, map_sum,
    map_smul, Matrix.mul_apply, Matrix.map_apply, Finset.sum_mul, mul_assoc, Algebra.smul_def,
    map_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
/-- Pontryagin `4k`-form element in `Subalgebra.center ℝ (ExteriorAlgebra ℝ (T_x M))`. -/
def pontryaginElem (k : ℕ) {l : ℕ} (x : M) (s : Basis (Fin l) ℝ (ξ x)) :
    Subalgebra.center ℝ (ExteriorAlgebra ℝ (TangentSpace I x)) :=
  ((2 * Real.pi) ^ (2 * k))⁻¹ • ∑ J ∈ (Finset.univ : Finset (Fin l)).powersetCard (2 * k),
    ((curvatureMatrixCenter cov x s).submatrix (Subtype.val : J → Fin l) Subtype.val).det
/-- Definitional unfolding of `pontryaginElem`. -/
theorem pontryaginElem_def (k : ℕ) {l : ℕ} (x : M) (s : Basis (Fin l) ℝ (ξ x)) :
    pontryaginElem cov k x s = ((2 * Real.pi) ^ (2 * k))⁻¹ •
      ∑ J ∈ (Finset.univ : Finset (Fin l)).powersetCard (2 * k), ((curvatureMatrixCenter cov x
        s).submatrix (Subtype.val : J → Fin l) Subtype.val).det := by rfl
/-- **`GL_l`-basis invariance of `pontryaginElem`**. -/
theorem pontryaginElem_eq_of_basis (k : ℕ) {l : ℕ} (x : M) (s s' : Basis (Fin l) ℝ (ξ x)) :
    pontryaginElem cov k x s' = pontryaginElem cov k x s := by
  let C := Subalgebra.center ℝ (ExteriorAlgebra ℝ (TangentSpace I x)); let ιC := algebraMap ℝ C
  let P := (s.toMatrix s').map ιC; let Q := (s'.toMatrix s).map ιC
  have hsum := congrArg (fun p : Polynomial C ↦ p.coeff (2 * k)) (show (1 + (Polynomial.X :
      Polynomial C) • (Q * curvatureMatrixCenter cov x s * P).map Polynomial.C).det = (1 +
      (Polynomial.X : Polynomial C) • (curvatureMatrixCenter cov x s).map Polynomial.C).det by
    rw [Matrix.map_mul, Matrix.map_mul, ← Matrix.smul_mul, Matrix.det_one_add_mul_comm,
      Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.map_mul, show P * Q = 1 by
        rw [← Matrix.map_mul, s.toMatrix_mul_toMatrix_flip s', Matrix.map_one _ (map_zero _)
          (map_one _)], Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul])
  simp only [Matrix.coeff_det_one_add_X_smul_eq_sum_minors] at hsum
  rw [pontryaginElem_def, pontryaginElem_def, curvatureMatrixCenter_changeBasis cov x s s', hsum]
/-- The pointwise `k`-th Pontryagin `4k`-form `p_k(ξ)_x : T_x M [⋀^Fin (4 * k)]→L[ℝ] ℝ`. -/
def pontryaginForm {l : ℕ} (hdimF : finrank ℝ F = l) (k : ℕ) (x : M) :
    TangentSpace I x [⋀^Fin (4 * k)]→L[ℝ] ℝ := let _ := VectorBundle.finiteDimensional ℝ F ξ x
  centerToForm (TangentSpace I x) (4 * k) (pontryaginElem cov k x ((stdOrthonormalBasis ℝ
    (ξ x)).reindex (finCongr ((finrank_fiber_eq (F := F) x).trans hdimF))).toBasis)
/-- Definitional unfolding of `pontryaginForm`. -/
theorem pontryaginForm_def {l : ℕ} (hdimF : finrank ℝ F = l) (k : ℕ) (x : M) :
    pontryaginForm cov hdimF k x = let _ := VectorBundle.finiteDimensional ℝ F ξ x
      centerToForm (TangentSpace I x) (4 * k) (pontryaginElem cov k x ((stdOrthonormalBasis ℝ
        (ξ x)).reindex (finCongr ((finrank_fiber_eq (F := F) x).trans hdimF))).toBasis) := by rfl
/-- `pontryaginForm` may be computed in any basis `s : Basis (Fin l) ℝ (ξ x)`. -/
theorem pontryaginForm_eq_centerToForm {l : ℕ} (hdimF : finrank ℝ F = l) (k : ℕ) (x : M)
    (s : Basis (Fin l) ℝ (ξ x)) : pontryaginForm cov hdimF k x =
      centerToForm (TangentSpace I x) (4 * k) (pontryaginElem cov k x s) := by
  rw [pontryaginForm_def]; exact congrArg (centerToForm (TangentSpace I x) (4 * k))
    (pontryaginElem_eq_of_basis cov k x _ _)
/-- The pointwise `k`-th Pontryagin density `p_k(ξ)(x) : ℝ` relative to `oM`. -/
def pontryaginDensity {l : ℕ} (hdimF : finrank ℝ F = l) (k : ℕ)
    (oM : Manifold.Orientation I M (Fin (4 * k))) (x : M) : ℝ :=
  let _ := oM.fact_finrank_tangentSpace x
  formVolumeCoeff (oM.orientationAt x) (pontryaginForm cov hdimF k x)
/-- Definitional unfolding of `pontryaginDensity`. -/
theorem pontryaginDensity_def {l : ℕ} (hdimF : finrank ℝ F = l) (k : ℕ)
    (oM : Manifold.Orientation I M (Fin (4 * k))) (x : M) :
    let _ := oM.fact_finrank_tangentSpace x; pontryaginDensity cov hdimF k oM x =
      formVolumeCoeff (oM.orientationAt x) (pontryaginForm cov hdimF k x) := by rfl
/-- Top-form identity: `p_k(ξ)_x = pontryaginDensity • vol_M(x)`. -/
theorem pontryaginForm_eq_pontryaginDensity_smul_volumeForm {l : ℕ} (hdimF : finrank ℝ F = l)
    (k : ℕ) (oM : Manifold.Orientation I M (Fin (4 * k))) (x : M) : pontryaginForm cov hdimF
      k x = pontryaginDensity cov hdimF k oM x • riemannianVolumeForm oM x := by
  let _ := oM.fact_finrank_tangentSpace x; rw [riemannianVolumeForm_def]
  exact eq_formVolumeCoeff_smul_volumeFormL (oM.orientationAt x) (pontryaginForm cov hdimF k x)
section MetricForms
variable [IsContMDiffRiemannianBundle I ∞ F ξ]
/-- In any orthonormal basis `s`, `curvatureMatrixCenter cov x s.toBasis` is alternating. -/
theorem isAlternating_curvatureMatrixCenter_of_orthonormal (hcov : cov.IsMetricCompatible)
    {ι : Type*} [Fintype ι] (x : M) (s : OrthonormalBasis ι ℝ (ξ x)) :
    (curvatureMatrixCenter cov x s.toBasis).IsAlternating := Matrix.isAlternating_iff.mpr
  ⟨Matrix.ext fun a b ↦ by simp [curvatureUpperForm_skew_of_orthonormal cov hcov x s b a],
    fun i ↦ by simp [show curvatureUpperForm cov x s.toBasis i i = 0 from
      ContinuousAlternatingMap.ext fun u ↦ CharZero.eq_neg_self_iff.mp (congrArg (· u)
        (curvatureUpperForm_skew_of_orthonormal cov hcov x s i i))]⟩
private theorem det_submatrix_powersetCard {ι R : Type*} [LinearOrder ι] [CommRing R] {n : ℕ}
    (M : Matrix ι ι R) (J : Set.powersetCard ι n) :
    (M.submatrix (Subtype.val : J.1 → ι) Subtype.val).det = (M.submatrix
      (Set.powersetCard.ofFinEmbEquiv.symm J) (Set.powersetCard.ofFinEmbEquiv.symm J)).det :=
  (Matrix.det_submatrix_equiv_self (Finset.orderIsoOfFin J.1 J.2).toEquiv _).symm.trans
    (congrArg Matrix.det (by ext i j; rfl))
/-- Pointwise Pfaffian–`evalRight` bridge: `hM.pfaffian = (m!)⁻¹ • R^m(s ∘ a)`. -/
theorem pfaffian_curvatureMatrixCenter_submatrix_eq_evalRight (hcov : cov.IsMetricCompatible)
    {ι : Type*} [Fintype ι] (x : M) (s : OrthonormalBasis ι ℝ (ξ x)) (m : ℕ)
    (a : Fin (2 * m) → ι)
    (hM : ((curvatureMatrixCenter cov x s.toBasis).submatrix a a).IsAlternating :=
      (isAlternating_curvatureMatrixCenter_of_orthonormal cov hcov x s).submatrix a) :
    let _ := VectorBundle.finiteDimensional ℝ F ξ x
    (hM.pfaffian : ExteriorAlgebra ℝ (TangentSpace I x)) = ((m.factorial : ℝ)⁻¹ •
      ((curvaturePower cov hcov m x).evalRight (s ∘ a) :
        ExteriorAlgebra ℝ (TangentSpace I x))) := by
  let _ := VectorBundle.finiteDimensional ℝ F ξ x
  let C := Subalgebra.center ℝ (ExteriorAlgebra ℝ (TangentSpace I x))
  have heval (i j : Fin (2 * m)) : (curvatureBiForm cov hcov x).evalRight ![s (a i), s (a j)] =
      (alternatingFormEquiv (TangentSpace I x) 2).symm (curvatureUpperForm cov x s.toBasis (a i)
        (a j)) := exteriorPower.ext_inner_ιMulti fun u ↦ by simp [BiForm.inner_evalRight_ιMulti,
    curvatureBiForm_eval, inner_alternatingFormEquiv_symm_ιMulti,
    ← curvatureLowerForm_eq_curvatureUpperForm_of_orthonormal]
  have hpow : ((curvaturePower cov hcov m x).evalRight (s ∘ a) : ExteriorAlgebra ℝ
      (TangentSpace I x)) = ((2 : ℝ) ^ m)⁻¹ • (C.val (∑ σ : Equiv.Perm (Fin (2 * m)),
        Equiv.Perm.sign σ • ∏ j : Fin m, curvatureMatrixCenter cov x s.toBasis
          (a (σ ⟨2 * j.1, by omega⟩)) (a (σ ⟨2 * j.1 + 1, by omega⟩)))) := by
    rw [curvaturePower_def, BiForm.evalRight_wedgePow_two_two, map_sum]; congr 1
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ, map_smul]
    exact congrArg (((Equiv.Perm.sign σ : ℤ) : ℝ) • ·) ((congrArg List.prod (List.ofFn_inj.mpr
      (funext fun j ↦ by simp [heval]))).trans (list_prod_coe_twoFormToCenter _))
  have hpf := congrArg C.val (nsmul_pfaffian_eq_sum_perm hM)
  simp only [map_smul, Matrix.submatrix_apply] at hpf
  have hpow' := congrArg ((m.factorial : ℝ)⁻¹ • ·) (hpow.trans (congrArg (((2 : ℝ) ^ m)⁻¹ • ·)
    hpf.symm)); rw [smul_smul, smul_smul, show (m.factorial : ℝ)⁻¹ * ((2 : ℝ) ^ m)⁻¹ *
    (2 ^ m * (m.factorial : ℝ)) = 1 by field_simp, one_smul] at hpow'; exact hpow'.symm

/-- **Proposition 3.1 (general rank `l`)**:
`p_k(ξ)(x) = (1 / ((2π)^(2k) (k!)^2)) * (‖(R^k)⁺‖^2 - ‖(R^k)⁻‖^2)`. -/
theorem pontryaginDensity_eq_norm_posLeft_sub_negLeft (hcov : cov.IsMetricCompatible) {l : ℕ}
    (hdimF : finrank ℝ F = l) (k : ℕ) (oM : Manifold.Orientation I M (Fin (4 * k))) (x : M) :
    let _ := VectorBundle.finiteDimensional ℝ F ξ x
    pontryaginDensity cov hdimF k oM x = (1 / ((2 * Real.pi) ^ (2 * k) * (k.factorial : ℝ) ^ 2)) *
      (‖curvaturePowerPosLeft cov hcov oM x‖ ^ 2 -
        ‖curvaturePowerNegLeft cov hcov oM x‖ ^ 2) := by
  let _ := oM.fact_finrank_tangentSpace x; let _ := VectorBundle.finiteDimensional ℝ F ξ x
  let s₀ := (stdOrthonormalBasis ℝ (ξ x)).reindex (finCongr ((finrank_fiber_eq
    (F := F) x).trans hdimF)); let M := curvatureMatrixCenter cov x s₀.toBasis
  let w (a : Set.powersetCard (Fin l) (2 * k)) : ⋀[ℝ]^(2 * k) (TangentSpace I x) :=
    (curvaturePower cov hcov k x).evalRight (s₀ ∘ Set.powersetCard.ofFinEmbEquiv.symm a)
  have hdet (a : Set.powersetCard (Fin l) (2 * k)) : ((M.submatrix (Subtype.val : a.1 → Fin l)
      Subtype.val).det : ExteriorAlgebra ℝ (TangentSpace I x)) = (((k.factorial : ℝ) ^ 2)⁻¹ •
        exteriorPower.wedge ℝ (TangentSpace I x) (2 * k) (2 * k) (w a) (w a) :
          ⋀[ℝ]^(2 * k + 2 * k) (TangentSpace I x)) := by
    let emb := Set.powersetCard.ofFinEmbEquiv.symm a
    have hMa := (isAlternating_curvatureMatrixCenter_of_orthonormal cov hcov x s₀).submatrix emb
    rw [det_submatrix_powersetCard _ a, ← hMa.pfaffian_sq_eq_det, Subalgebra.coe_pow, sq,
      pfaffian_curvatureMatrixCenter_submatrix_eq_evalRight cov hcov x s₀ k emb hMa,
      smul_mul_smul_comm, ← sq, ← inv_pow, SetLike.val_smul, exteriorPower.coe_wedge]
  rw [pontryaginDensity_def, pontryaginForm_eq_centerToForm cov hdimF k x s₀.toBasis,
    pontryaginElem_def, ← Finset.sum_attach, map_smul, map_smul, smul_eq_mul,
    ← Finset.univ_eq_attach, Fintype.sum_equiv (finsetPowersetCardEquiv l (2 * k))
      (fun J ↦ (M.submatrix (Subtype.val : J.1 → Fin l) Subtype.val).det)
      (fun a ↦ (M.submatrix (Subtype.val : a.1 → Fin l) Subtype.val).det) (fun _ ↦ rfl), map_sum,
    map_sum, Finset.sum_congr rfl fun a _ ↦ by
      rw [formVolumeCoeff_centerToForm_of_coe_eq (oM.orientationAt x) (by omega : 2 * k + 2 * k =
        4 * k) _ _ (hdet a), map_smul, map_smul, smul_eq_mul], ← Finset.mul_sum,
    show (fun a ↦ (oM.orientationAt x).volumeEquiv
      (LinearEquiv.ofEq _ _ _ (exteriorPower.wedge _ _ _ _ (w a) (w a)))) = _ from rfl,
    curvaturePower_sum_volumeEquiv_wedge_evalRight cov hcov oM x s₀]; ring

/-- **Proposition 3.1 (oriented rank `4k` four-way splitting)**. -/
theorem pontryaginDensity_eq_four_way (hcov : cov.IsMetricCompatible) {k : ℕ}
    (oM : Manifold.Orientation I M (Fin (4 * k)))
    (oξ : VectorBundleOrientation F ξ (Fin (4 * k))) (hdimF : finrank ℝ F = 4 * k) (x : M) :
    let _ := VectorBundle.finiteDimensional ℝ F ξ x
    pontryaginDensity cov hdimF k oM x = (1 / ((2 * Real.pi) ^ (2 * k) * (k.factorial : ℝ) ^ 2)) *
      (‖curvaturePowerPosPos cov hcov oM oξ hdimF x‖ ^ 2 + ‖curvaturePowerPosNeg cov hcov oM oξ
        hdimF x‖ ^ 2 - ‖curvaturePowerNegPos cov hcov oM oξ hdimF x‖ ^ 2 -
        ‖curvaturePowerNegNeg cov hcov oM oξ hdimF x‖ ^ 2) := by
  let _ := VectorBundle.finiteDimensional ℝ F ξ x
  rw [pontryaginDensity_eq_norm_posLeft_sub_negLeft cov hcov hdimF k oM x,
    curvaturePower_norm_sq_posLeft_eq_add cov hcov oM oξ hdimF x,
    curvaturePower_norm_sq_negLeft_eq_add cov hcov oM oξ hdimF x]; ring
/-- Euler `4k`-form element in `Subalgebra.center ℝ (ExteriorAlgebra ℝ (T_x M))` in frame `s`. -/
def eulerElem (hcov : cov.IsMetricCompatible) {k : ℕ} (hdimF : finrank ℝ F = 4 * k) (x : M)
    (oξ : VectorBundleOrientation F ξ (Fin (4 * k)))
    (s : OrthonormalBasis (Fin (4 * k)) ℝ (ξ x)) :
    Subalgebra.center ℝ (ExteriorAlgebra ℝ (TangentSpace I x)) :=
  let _ : Fact (finrank ℝ (ξ x) = 4 * k) := ⟨(finrank_fiber_eq (F := F) x).trans hdimF⟩
  ((oξ x).volumeForm s / (2 * Real.pi) ^ (2 * k)) •
    ((isAlternating_curvatureMatrixCenter_of_orthonormal cov hcov x s).submatrix
      (Fin.cast (by omega : 2 * (2 * k) = 4 * k))).pfaffian
/-- Definitional unfolding of `eulerElem`. -/
theorem eulerElem_def (hcov : cov.IsMetricCompatible) {k : ℕ} (hdimF : finrank ℝ F = 4 * k)
    (x : M) (oξ : VectorBundleOrientation F ξ (Fin (4 * k)))
    (s : OrthonormalBasis (Fin (4 * k)) ℝ (ξ x)) :
    let _ : Fact (finrank ℝ (ξ x) = 4 * k) := ⟨(finrank_fiber_eq (F := F) x).trans hdimF⟩
    eulerElem cov hcov hdimF x oξ s = ((oξ x).volumeForm s / (2 * Real.pi) ^ (2 * k)) •
      ((isAlternating_curvatureMatrixCenter_of_orthonormal cov hcov x s).submatrix
        (Fin.cast (by omega : 2 * (2 * k) = 4 * k))).pfaffian := by rfl
/-- When `s` is positively oriented, `eulerElem` reduces to `((2π)^(2k))⁻¹ • Pf(R)`. -/
theorem eulerElem_eq_pfaffian_of_oriented (hcov : cov.IsMetricCompatible) {k : ℕ}
    (hdimF : finrank ℝ F = 4 * k) (x : M) (oξ : VectorBundleOrientation F ξ (Fin (4 * k)))
    (s : OrthonormalBasis (Fin (4 * k)) ℝ (ξ x)) (hs : s.toBasis.orientation = oξ x) :
    let hM := (isAlternating_curvatureMatrixCenter_of_orthonormal cov hcov x s).submatrix
      (Fin.cast (by omega : 2 * (2 * k) = 4 * k))
    eulerElem cov hcov hdimF x oξ s = ((2 * Real.pi) ^ (2 * k))⁻¹ • hM.pfaffian := by
  let _ : Fact (finrank ℝ (ξ x) = 4 * k) := ⟨(finrank_fiber_eq (F := F) x).trans hdimF⟩
  rw [eulerElem_def, ← Orientation.volumeFormL_apply, (oξ x).volumeFormL_apply_orthonormal s hs,
    one_div]
/-- **`O(4k)`/`SO(4k)`-invariance of `eulerElem`**: independent of the orthonormal basis `s`. -/
theorem eulerElem_eq_of_orthonormal (hcov : cov.IsMetricCompatible) {k : ℕ}
    (hdimF : finrank ℝ F = 4 * k) (x : M) (oξ : VectorBundleOrientation F ξ (Fin (4 * k)))
    (s s' : OrthonormalBasis (Fin (4 * k)) ℝ (ξ x)) :
    eulerElem cov hcov hdimF x oξ s' = eulerElem cov hcov hdimF x oξ s := by
  let _ : Fact (finrank ℝ (ξ x) = 4 * k) := ⟨(finrank_fiber_eq (F := F) x).trans hdimF⟩
  let A := s.toBasis.toMatrix s'.toBasis
  have hQ : s'.toBasis.toMatrix s.toBasis = Aᵀ := by ext i j; simp [A, Basis.toMatrix_apply,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply, real_inner_comm]
  have hdet_sq : A.det ^ 2 = 1 := by
    have h := congrArg Matrix.det (hQ ▸ s'.toBasis.toMatrix_mul_toMatrix_flip s.toBasis)
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← sq] at h
  have hvol : (oξ x).volumeForm s' = A.det * (oξ x).volumeForm s := by
    simpa [A, Orientation.volumeFormL_apply, OrthonormalBasis.coe_toBasis, Basis.det_apply,
      mul_comm] using ContinuousAlternatingMap.apply_eq_det_mul (oξ x).volumeFormL s.toBasis s'
  let e := finCongr (by omega : 2 * (2 * k) = 4 * k)
  let ιC := algebraMap ℝ (Subalgebra.center ℝ (ExteriorAlgebra ℝ (TangentSpace I x)))
  let A' := (A.submatrix e e).map ιC
  let hM := (isAlternating_curvatureMatrixCenter_of_orthonormal cov hcov x s).submatrix e
  let hM' := (isAlternating_curvatureMatrixCenter_of_orthonormal cov hcov x s').submatrix e
  have hcongr : (curvatureMatrixCenter cov x s'.toBasis).submatrix e e =
      A'ᵀ * (curvatureMatrixCenter cov x s.toBasis).submatrix e e * A' := by
    rw [curvatureMatrixCenter_changeBasis cov x s.toBasis s'.toBasis, hQ, Matrix.submatrix_mul
      _ _ _ e _ e.bijective, Matrix.submatrix_mul _ _ _ e _ e.bijective, Matrix.submatrix_map,
      Matrix.submatrix_map, ← Matrix.transpose_submatrix, Matrix.transpose_map]
  rw [eulerElem_def, eulerElem_def]; change _ • hM'.pfaffian = _ • hM.pfaffian
  rw [Matrix.IsAlternating.pfaffian_eq_of_eq hM' (hM.congr A') rfl fun i j ↦ congrFun
      (congrFun hcongr i) j, hM.pfaffian_congr A', show A'.det = ιC A.det from
      (RingHom.map_det ιC _).symm.trans (congrArg ιC (Matrix.det_submatrix_equiv_self e A)),
    ← Algebra.smul_def, hvol, smul_smul]; congr 1
  linear_combination ((oξ x).volumeForm s / (2 * Real.pi) ^ (2 * k)) * hdet_sq
/-- **`SO(4k)`-invariance of the oriented Pfaffian** in `Subalgebra.center`. -/
theorem eulerElem_eq_of_oriented_orthonormal (hcov : cov.IsMetricCompatible) {k : ℕ}
    (hdimF : finrank ℝ F = 4 * k) (x : M) (oξ : VectorBundleOrientation F ξ (Fin (4 * k)))
    (s s' : OrthonormalBasis (Fin (4 * k)) ℝ (ξ x)) (hs : s.toBasis.orientation = oξ x)
    (hs' : s'.toBasis.orientation = oξ x) : ((2 * Real.pi) ^ (2 * k))⁻¹ •
      ((isAlternating_curvatureMatrixCenter_of_orthonormal cov hcov x s').submatrix
        (Fin.cast (by omega : 2 * (2 * k) = 4 * k))).pfaffian = ((2 * Real.pi) ^ (2 * k))⁻¹ •
      ((isAlternating_curvatureMatrixCenter_of_orthonormal cov hcov x s).submatrix
        (Fin.cast (by omega : 2 * (2 * k) = 4 * k))).pfaffian := by
  rw [← eulerElem_eq_pfaffian_of_oriented cov hcov hdimF x oξ s' hs',
    ← eulerElem_eq_pfaffian_of_oriented cov hcov hdimF x oξ s hs]
  exact eulerElem_eq_of_orthonormal cov hcov hdimF x oξ s s'
/-- The pointwise Euler `4k`-form `e(ξ)_x : T_x M [⋀^Fin (4 * k)]→L[ℝ] ℝ`. -/
def eulerForm (hcov : cov.IsMetricCompatible) {k : ℕ}
    (oξ : VectorBundleOrientation F ξ (Fin (4 * k))) (hdimF : finrank ℝ F = 4 * k) (x : M) :
    TangentSpace I x [⋀^Fin (4 * k)]→L[ℝ] ℝ := let _ := VectorBundle.finiteDimensional ℝ F ξ x
  centerToForm (TangentSpace I x) (4 * k) (eulerElem cov hcov hdimF x oξ ((stdOrthonormalBasis ℝ
    (ξ x)).reindex (finCongr ((finrank_fiber_eq (F := F) x).trans hdimF))))
/-- Definitional unfolding of `eulerForm`. -/
theorem eulerForm_def (hcov : cov.IsMetricCompatible) {k : ℕ}
    (oξ : VectorBundleOrientation F ξ (Fin (4 * k))) (hdimF : finrank ℝ F = 4 * k) (x : M) :
    eulerForm cov hcov oξ hdimF x = let _ := VectorBundle.finiteDimensional ℝ F ξ x
      centerToForm (TangentSpace I x) (4 * k) (eulerElem cov hcov hdimF x oξ ((stdOrthonormalBasis
        ℝ (ξ x)).reindex (finCongr ((finrank_fiber_eq (F := F) x).trans hdimF)))) := by rfl
/-- `eulerForm` may be evaluated in any orthonormal frame `s`. -/
theorem eulerForm_eq_centerToForm_of_orthonormal (hcov : cov.IsMetricCompatible) {k : ℕ}
    (oξ : VectorBundleOrientation F ξ (Fin (4 * k))) (hdimF : finrank ℝ F = 4 * k) (x : M)
    (s : OrthonormalBasis (Fin (4 * k)) ℝ (ξ x)) : eulerForm cov hcov oξ hdimF x =
      centerToForm (TangentSpace I x) (4 * k) (eulerElem cov hcov hdimF x oξ s) := by
  rw [eulerForm_def]; exact congrArg (centerToForm (TangentSpace I x) (4 * k))
    (eulerElem_eq_of_orthonormal cov hcov hdimF x oξ _ _)
/-- In any positively oriented orthonormal frame `s`, `eulerForm` is `((2π)^(2k))⁻¹ • Pf(R)`. -/
theorem eulerForm_eq_pfaffian_of_oriented (hcov : cov.IsMetricCompatible) {k : ℕ}
    (oξ : VectorBundleOrientation F ξ (Fin (4 * k))) (hdimF : finrank ℝ F = 4 * k) (x : M)
    (s : OrthonormalBasis (Fin (4 * k)) ℝ (ξ x)) (hs : s.toBasis.orientation = oξ x) :
    let hM := (isAlternating_curvatureMatrixCenter_of_orthonormal cov hcov x s).submatrix
      (Fin.cast (by omega : 2 * (2 * k) = 4 * k))
    eulerForm cov hcov oξ hdimF x =
      ((2 * Real.pi) ^ (2 * k))⁻¹ • centerToForm (TangentSpace I x) (4 * k) hM.pfaffian := by
  rw [eulerForm_eq_centerToForm_of_orthonormal cov hcov oξ hdimF x s,
    eulerElem_eq_pfaffian_of_oriented cov hcov hdimF x oξ s hs, map_smul]
/-- The pointwise Euler density `e(ξ)(x) : ℝ` relative to the manifold orientation `oM`. -/
def eulerDensity (hcov : cov.IsMetricCompatible) {k : ℕ}
    (oM : Manifold.Orientation I M (Fin (4 * k)))
    (oξ : VectorBundleOrientation F ξ (Fin (4 * k))) (hdimF : finrank ℝ F = 4 * k) (x : M) : ℝ :=
  let _ := oM.fact_finrank_tangentSpace x
  formVolumeCoeff (oM.orientationAt x) (eulerForm cov hcov oξ hdimF x)
/-- Definitional unfolding of `eulerDensity`. -/
theorem eulerDensity_def (hcov : cov.IsMetricCompatible) {k : ℕ}
    (oM : Manifold.Orientation I M (Fin (4 * k)))
    (oξ : VectorBundleOrientation F ξ (Fin (4 * k))) (hdimF : finrank ℝ F = 4 * k) (x : M) :
    let _ := oM.fact_finrank_tangentSpace x; eulerDensity cov hcov oM oξ hdimF x =
      formVolumeCoeff (oM.orientationAt x) (eulerForm cov hcov oξ hdimF x) := by rfl
/-- Top-form identity: `e(ξ)_x = eulerDensity • vol_M(x)`. -/
theorem eulerForm_eq_eulerDensity_smul_volumeForm (hcov : cov.IsMetricCompatible) {k : ℕ}
    (oM : Manifold.Orientation I M (Fin (4 * k)))
    (oξ : VectorBundleOrientation F ξ (Fin (4 * k))) (hdimF : finrank ℝ F = 4 * k) (x : M) :
    eulerForm cov hcov oξ hdimF x =
      eulerDensity cov hcov oM oξ hdimF x • riemannianVolumeForm oM x := by
  let _ := oM.fact_finrank_tangentSpace x; rw [riemannianVolumeForm_def]
  exact eq_formVolumeCoeff_smul_volumeFormL (oM.orientationAt x) (eulerForm cov hcov oξ hdimF x)
private theorem eulerDensity_eq_evalRight_volumeEquiv (hcov : cov.IsMetricCompatible) {k : ℕ}
    (oM : Manifold.Orientation I M (Fin (4 * k))) (oξ : VectorBundleOrientation F ξ (Fin (4 * k)))
    (hdimF : finrank ℝ F = 4 * k) (x : M) [Fact (finrank ℝ (TangentSpace I x) = 4 * k)]
    [FiniteDimensional ℝ (ξ x)] [Fact (finrank ℝ (ξ x) = 4 * k)]
    (s : OrthonormalBasis (Fin (4 * k)) ℝ (ξ x)) :
    eulerDensity cov hcov oM oξ hdimF x = (1 / ((2 * Real.pi) ^ (2 * k) *
      ((2 * k).factorial : ℝ))) * ((oξ x).volumeForm s * (oM.orientationAt x).volumeEquiv
        (LinearEquiv.ofEq _ _ (congrArg (fun d ↦ ⋀[ℝ]^d (TangentSpace I x))
            (by have := finrank_tangentSpace_four_mul oM x; omega))
          ((curvaturePower cov hcov (2 * k) x).evalRight (s ∘ Fin.cast (by omega))))) := by
  let hM := (isAlternating_curvatureMatrixCenter_of_orthonormal cov hcov x s).submatrix
    (Fin.cast (by omega : 2 * (2 * k) = 4 * k))
  rw [eulerDensity_def, eulerForm_eq_centerToForm_of_orthonormal cov hcov oξ hdimF x s,
    eulerElem_def, map_smul, map_smul, smul_eq_mul, formVolumeCoeff_centerToForm_of_coe_eq
      (oM.orientationAt x) (by omega : 2 * (2 * k) = 4 * k) hM.pfaffian _ (by
        rw [pfaffian_curvatureMatrixCenter_submatrix_eq_evalRight cov hcov x s (2 * k) _ hM,
          SetLike.val_smul]), map_smul, map_smul, smul_eq_mul]; ring
private theorem evalRight_biForm_ofEq_coe {V W : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {r₁ r₂ s₁ s₂ : ℕ} (hr : r₁ = r₂) (hs : s₁ = s₂)
    (B : BiForm ℝ V W r₁ s₁) (v : Fin s₂ → W) : ((BiForm.ofEq hr hs B).evalRight v :
      ExteriorAlgebra ℝ V) = (B.evalRight (v ∘ Fin.cast hs) : ExteriorAlgebra ℝ V) := by
  subst hr hs; rw [BiForm.ofEq_refl]; rfl

/-- **Proposition 3.2**:
`e(ξ)(x) = (1 / ((2π)^(2k) (2k)!)) * (‖(R^k)⁺₊‖^2 - ‖(R^k)⁺₋‖^2 - ‖(R^k)⁻₊‖^2 + ‖(R^k)⁻₋‖^2)`. -/
theorem eulerDensity_eq_four_way (hcov : cov.IsMetricCompatible) {k : ℕ}
    (oM : Manifold.Orientation I M (Fin (4 * k)))
    (oξ : VectorBundleOrientation F ξ (Fin (4 * k))) (hdimF : finrank ℝ F = 4 * k) (x : M) :
    let _ := VectorBundle.finiteDimensional ℝ F ξ x
    eulerDensity cov hcov oM oξ hdimF x =
      (1 / ((2 * Real.pi) ^ (2 * k) * ((2 * k).factorial : ℝ))) *
      (‖curvaturePowerPosPos cov hcov oM oξ hdimF x‖ ^ 2 - ‖curvaturePowerPosNeg cov hcov oM oξ
        hdimF x‖ ^ 2 - ‖curvaturePowerNegPos cov hcov oM oξ hdimF x‖ ^ 2 +
        ‖curvaturePowerNegNeg cov hcov oM oξ hdimF x‖ ^ 2) := by
  let _ := oM.fact_finrank_tangentSpace x; let _ := VectorBundle.finiteDimensional ℝ F ξ x
  let _ : Fact (finrank ℝ (ξ x) = 4 * k) := ⟨(finrank_fiber_eq (F := F) x).trans hdimF⟩
  have hdimM : 2 * (2 * k) = finrank ℝ (TangentSpace I x) := by
    have := finrank_tangentSpace_four_mul oM x; omega
  let s₀ := (stdOrthonormalBasis ℝ (ξ x)).reindex
    (finCongr (Fact.out (p := finrank ℝ (ξ x) = 4 * k)))
  let T := BiForm.ofEq (finrank_tangentSpace_four_mul oM x)
    (finrank_fiber_four_mul (ξ := ξ) hdimF x) (BiForm.wedge ℝ (TangentSpace I x) (ξ x) (2 * k)
      (2 * k) (2 * k) (2 * k) (curvaturePower cov hcov k x) (curvaturePower cov hcov k x))
  have hT : T = BiForm.ofEq hdimM (by have := finrank_fiber_four_mul (ξ := ξ) hdimF x; omega)
      (curvaturePower cov hcov (2 * k) x) := by
    dsimp only [T]; rw [curvaturePower_def, ← BiForm.wedgePow_add _ k k, BiForm.ofEq_ofEq,
      curvaturePower_def]
    exact (show ∀ c (_ : k + k = c) h1 h2 h3 h4, BiForm.ofEq (V := TangentSpace I x) (W := ξ x)
      h1 h2 ((curvatureBiForm cov hcov x).wedgePow (k + k)) = BiForm.ofEq h3 h4
        ((curvatureBiForm cov hcov x).wedgePow c) by rintro _ rfl _ _ _ _; rfl) _
      (Nat.two_mul k).symm _ _ _ _
  have hvol : (oM.orientationAt x).volumeEquiv (LinearEquiv.ofEq _ _ _ ((curvaturePower cov
      hcov (2 * k) x).evalRight (s₀ ∘ Fin.cast (by omega)))) = BiForm.volumeEquiv
      (oM.orientationAt x) (oξ x) T * (oξ x).volumeForm s₀ := (congrArg _ (Subtype.ext (by
    rw [coe_ofEq hdimM, hT, evalRight_biForm_ofEq_coe]; rfl))).trans
    (biForm_volumeEquiv_eq_mul_volumeForm (oM.orientationAt x) (oξ x) T s₀)
  rw [eulerDensity_eq_evalRight_volumeEquiv cov hcov oM oξ hdimF x s₀, hvol,
    mul_left_comm ((oξ x).volumeForm s₀), ← sq, ← sq_abs,
    (oξ x).abs_volumeForm_apply_of_orthonormal s₀, one_pow, mul_one,
    curvaturePower_volumeEquiv_wedge_self cov hcov oM oξ hdimF x]
end MetricForms
end CharacteristicFormsSec
/-! ### Match with `TauCeti.firstPontryaginDensity` and `TauCeti.chernGaussBonnetDensity` -/
section TangentDensityComparison
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
private theorem sum_fin_sq_eq_two_nsmul_powersetCard_two {A : Type*} [AddCommGroup A] {n : ℕ}
    (f : Fin n → Fin n → A) (hdiag : ∀ i, f i i = 0) (hsym : ∀ i j, f j i = f i j) :
    (∑ i : Fin n, ∑ j : Fin n, f i j) = 2 • ∑ s : Set.powersetCard (Fin n) 2,
      f (Set.powersetCard.ofFinEmbEquiv.symm s 0) (Set.powersetCard.ofFinEmbEquiv.symm s 1) := by
  let emb : Set.powersetCard (Fin n) 2 → Fin 2 ↪o Fin n := Set.powersetCard.ofFinEmbEquiv.symm
  have hsplit (i j : Fin n) : f i j = (if i < j then f i j else 0) +
      (if j < i then f i j else 0) := by
    rcases lt_trichotomy i j with h | rfl | h <;> simp [*, lt_asymm]
  have hswap : (∑ i : Fin n, ∑ j : Fin n, if j < i then f i j else 0) =
      ∑ i : Fin n, ∑ j : Fin n, if i < j then f i j else 0 := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl
      fun j _ ↦ by rw [hsym j i]
  rw [show (∑ i : Fin n, ∑ j : Fin n, f i j) = (∑ i, ∑ j, if i < j then f i j else 0) +
      (∑ i, ∑ j, if j < i then f i j else 0) by simp_rw [← Finset.sum_add_distrib, ← hsplit],
    hswap, ← two_nsmul, ← Fintype.sum_prod_type', Finset.sum_ite, Finset.sum_const_zero, add_zero]
  refine congrArg (2 • ·) (Finset.sum_bij (fun s _ ↦ (emb s 0, emb s 1)) (fun s _ ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (emb s).strictMono (by decide : (0 : Fin 2) < 1)⟩)
    (fun _ _ _ _ h ↦ Set.powersetCard.ofFinEmbEquiv.symm.injective (RelEmbedding.ext fun k ↦ by
      fin_cases k <;> first | exact congrArg Prod.fst h | exact congrArg Prod.snd h))
    (fun p hp ↦ ⟨Set.powersetCard.ofFinEmbEquiv (OrderEmbedding.ofStrictMono ![p.1, p.2]
        fun a b hab ↦ by fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) |
          exact (Finset.mem_filter.mp hp).2), Finset.mem_univ _, Prod.ext
      (congrFun (congrArg DFunLike.coe (Equiv.symm_apply_apply _ _)) 0)
      (congrFun (congrArg DFunLike.coe (Equiv.symm_apply_apply _ _)) 1)⟩) fun _ _ ↦ rfl).symm
private theorem map_twoFormToCenter_eq_sum_orthonormal {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ V)
    (α : V [⋀^Fin 2]→L[ℝ] ℝ) : ExteriorAlgebra.map b.toBasis.equivFun.toLinearMap
      (twoFormToCenter α : ExteriorAlgebra ℝ V) = (1 / 2 : ℝ) • ∑ i : Fin n, ∑ j : Fin n,
        α ![b i, b j] • (ExteriorAlgebra.ι ℝ (Pi.single i (1 : ℝ)) *
          ExteriorAlgebra.ι ℝ (Pi.single j 1)) := by
  let Φ := ExteriorAlgebra.map b.toBasis.equivFun.toLinearMap
  let θ : Fin n → ExteriorAlgebra ℝ (Fin n → ℝ) := fun i ↦ ExteriorAlgebra.ι ℝ (Pi.single i 1)
  let emb : Set.powersetCard (Fin n) 2 → Fin 2 ↪o Fin n := Set.powersetCard.ofFinEmbEquiv.symm
  have hΦ (i : Fin n) : Φ (ExteriorAlgebra.ι ℝ (b i)) = θ i := by
    rw [ExteriorAlgebra.map_apply_ι]; congr 1; ext j; by_cases h : j = i <;> simp [h]
  have hbas (s : Set.powersetCard (Fin n) 2) : (b.exteriorPower 2 s : ⋀[ℝ]^2 V) =
      ιMulti ℝ 2 (b ∘ emb s) := by
    rw [← OrthonormalBasis.coe_toBasis, OrthonormalBasis.toBasis_exteriorPower,
      exteriorPower.basis_apply, ιMulti_family]; rfl
  have hΦy : Φ (twoFormToCenter α : ExteriorAlgebra ℝ V) = ∑ s : Set.powersetCard (Fin n) 2,
      α ![b (emb s 0), b (emb s 1)] • (θ (emb s 0) * θ (emb s 1)) := by
    rw [twoFormToCenter_coe, ← (b.exteriorPower 2).sum_repr ((alternatingFormEquiv V 2).symm α),
      Submodule.coe_sum, map_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [SetLike.val_smul, map_smul, (b.exteriorPower 2).repr_apply_apply, real_inner_comm,
      show ⟪(alternatingFormEquiv V 2).symm α, b.exteriorPower 2 s⟫ =
          α ![b (emb s 0), b (emb s 1)] by
        rw [hbas s, inner_alternatingFormEquiv_symm_ιMulti]; congr 1; ext k; fin_cases k <;> rfl,
      show (b.exteriorPower 2 s : ExteriorAlgebra ℝ V) = ExteriorAlgebra.ι ℝ (b (emb s 0)) *
        ExteriorAlgebra.ι ℝ (b (emb s 1)) by rw [hbas s, ιMulti_apply_coe,
          ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_succ_apply,
          ExteriorAlgebra.ιMulti_zero_apply, mul_one]; rfl, map_mul, hΦ, hΦ]
  have hskew (i j : Fin n) : α ![b j, b i] • (θ j * θ i) = α ![b i, b j] • (θ i * θ j) := by
    rw [show α ![b j, b i] = -α ![b i, b j] by
        simpa using α.map_swap ![b i, b j] (by decide : (0 : Fin 2) ≠ 1),
      eq_neg_of_add_eq_zero_right (ExteriorAlgebra.ι_add_mul_swap _ _), neg_smul, smul_neg,
      neg_neg]
  dsimp only [emb] at hΦy; rw [hΦy, sum_fin_sq_eq_two_nsmul_powersetCard_two _ (fun i ↦ by
    rw [ExteriorAlgebra.ι_sq_zero, smul_zero]) hskew, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  norm_num
private theorem topExteriorCoeff_map_equivFun_eq_formVolumeCoeff {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {n : ℕ}
    [Fact (finrank ℝ V = n)] (oV : _root_.Orientation ℝ V (Fin n))
    (b : OrthonormalBasis (Fin n) ℝ V) (hb : b.toBasis.orientation = oV)
    (z : Subalgebra.center ℝ (ExteriorAlgebra ℝ V)) : topExteriorCoeff n
      (ExteriorAlgebra.map b.toBasis.equivFun.toLinearMap (z : ExteriorAlgebra ℝ V)) =
        formVolumeCoeff oV (centerToForm V n z) := by
  suffices h : ∀ x : ExteriorAlgebra ℝ V, topExteriorCoeff n
      (ExteriorAlgebra.map b.toBasis.equivFun.toLinearMap x) = formVolumeCoeff oV
        (alternatingFormEquiv V n (TauCeti.exteriorPower.proj ℝ V n x)) from h z.1
  intro x; have hdim : finrank ℝ V = n := Fact.out
  rw [← b.toBasis.ExteriorAlgebra.sum_repr x]; simp_rw [map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun s _ ↦ congrArg (_ * ·) ?_
  rw [show ExteriorAlgebra.map b.toBasis.equivFun.toLinearMap (b.toBasis.ExteriorAlgebra s) =
        (Pi.basisFun ℝ (Fin n)).ExteriorAlgebra s by
      rw [ExteriorAlgebra.basis_apply, ExteriorAlgebra.basis_apply]
      dsimp [ExteriorAlgebra.ιMulti_family]; rw [ExteriorAlgebra.map_apply_ιMulti]
      congr 1; ext i j; simp [Pi.single_apply],
    topExteriorCoeff_def, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply, eq_comm]
  by_cases hs : s = Finset.univ
  · subst hs; simp only [↓reduceIte]
    let u : Set.powersetCard (Fin n) (finrank ℝ V) := ⟨Finset.univ, by simp [hdim]⟩
    have htop : b.toBasis.ExteriorAlgebra (u : Finset (Fin n)) =
        (b.toBasis.topVector : ExteriorAlgebra ℝ V) := by
      rw [ExteriorAlgebra.basis_apply_powersetCard]; dsimp [ExteriorAlgebra.ιMulti_family]
      rw [← exteriorPower.ιMulti_apply_coe]; exact congrArg Subtype.val ((show ιMulti ℝ
        (finrank ℝ V) _ = b.toBasis.exteriorPower (finrank ℝ V) u by
          rw [exteriorPower.basis_apply]; rfl).trans (Basis.topVector_eq_exteriorPower _ u))
    rw [formVolumeCoeff_apply, LinearEquiv.symm_apply_apply, show LinearEquiv.ofEq _ _ _
        (TauCeti.exteriorPower.proj ℝ V n (b.toBasis.ExteriorAlgebra Finset.univ)) =
        b.toBasis.topVector from Subtype.ext (by rw [htop, ← coe_ofEq hdim b.toBasis.topVector,
          TauCeti.exteriorPower.proj_coe, coe_ofEq hdim.symm, coe_ofEq hdim]),
      Orientation.volumeEquiv_topVector oV b hb]
  · have hmem : b.toBasis.ExteriorAlgebra s ∈ ⋀[ℝ]^s.card V := by
      rw [ExteriorAlgebra.basis_apply]; dsimp [ExteriorAlgebra.ιMulti_family]
      rw [← exteriorPower.ιMulti_apply_coe]; exact (exteriorPower.ιMulti ℝ s.card _).2
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs, show TauCeti.exteriorPower.proj ℝ V n
      (b.toBasis.ExteriorAlgebra s) = 0 from Subtype.ext (by
        rw [TauCeti.exteriorPower.coe_proj_of_mem hmem, ite_eq_right_iff.mpr fun h ↦
          absurd h fun h' ↦ hs (Finset.eq_univ_of_card s (by simpa using h')),
          ZeroMemClass.coe_zero]), map_zero, map_zero]
private theorem sum_powersetCard_two_det_eq_neg_half_trace_sq {R₀ : Type*} [CommRing R₀]
    [Algebra ℝ R₀] {M : Matrix (Fin 4) (Fin 4) R₀} (hM : M.IsAlternating) :
    (∑ J ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2, (M.submatrix
      (Subtype.val : J → Fin 4) Subtype.val).det) = -(1 / 2 : ℝ) • Matrix.trace (M ^ 2) := by
  let emb : Set.powersetCard (Fin 4) 2 → Fin 2 ↪o Fin 4 := Set.powersetCard.ofFinEmbEquiv.symm
  rw [show Matrix.trace (M ^ 2) = -((2 : ℝ) • ∑ s : Set.powersetCard (Fin 4) 2, M (emb s 0)
      (emb s 1) * M (emb s 0) (emb s 1)) by
    simp only [sq, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, fun i j ↦ show M i j * M j i
        = -(M i j * M i j) by rw [hM.apply_symm i j, mul_neg], Finset.sum_neg_distrib]
    rw [sum_fin_sq_eq_two_nsmul_powersetCard_two _ (fun i ↦ by rw [hM.diag_eq_zero i, mul_zero])
      (fun i j ↦ by rw [hM.apply_symm i j, neg_mul_neg]), two_nsmul, ← two_smul ℝ],
    smul_neg, ← neg_smul, neg_neg, smul_smul]; norm_num
  let eSet := finsetPowersetCardEquiv 4 2; rw [← Finset.sum_attach, ← Finset.univ_eq_attach]
  refine Fintype.sum_equiv eSet _ _ fun J ↦ ?_
  change (M.submatrix (Subtype.val : (eSet J).1 → Fin 4) Subtype.val).det = _
  rw [det_submatrix_powersetCard M (eSet J), Matrix.det_fin_two]
  simp only [Matrix.submatrix_apply, hM.diag_eq_zero, mul_zero, zero_sub]
  rw [hM.apply_symm (emb (eSet J) 0) (emb (eSet J) 1), mul_neg, neg_neg]

/-- **Comparison with `TauCeti.firstPontryaginDensity`**. -/
theorem pontryaginDensity_tangent_one_eq_firstPontryaginDensity (hdim : finrank ℝ E = 4)
    (o : Manifold.Orientation I M (Fin 4)) (x : M) : pontryaginDensity
      (ξ := (TangentSpace I : M → Type _)) (CovariantDerivative.leviCivitaConnection I M)
        hdim 1 o x = firstPontryaginDensity I M hdim o x := by
  let _ := o.fact_finrank_tangentSpace x
  let e := ((stdOrthonormalBasis ℝ (TangentSpace I x)).reindex (finCongr ((finrank_tangentSpace
    (I := I) x).trans hdim))).adjustToOrientation (o.orientationAt x)
  let cov := CovariantDerivative.leviCivitaConnection I M
  let ψ : Subalgebra.center ℝ (ExteriorAlgebra ℝ (TangentSpace I x)) →+* ExteriorAlgebra ℝ
      (Fin 4 → ℝ) := (ExteriorAlgebra.map e.toBasis.equivFun.toLinearMap).toRingHom.comp
    (Subalgebra.center ℝ (ExteriorAlgebra ℝ (TangentSpace I x))).val.toRingHom
  have hmat : (curvatureMatrixCenter cov x e.toBasis).map ψ = curvatureTwoFormMatrix I M x e := by
    ext p q; simp only [ψ, Matrix.map_apply, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, Subalgebra.coe_val, curvatureMatrixCenter_apply,
      map_twoFormToCenter_eq_sum_orthonormal, curvatureTwoFormMatrix_apply,
      curvatureUpperForm_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply]; simp_rw [real_inner_comm]; rfl
  rw [pontryaginDensity_def, pontryaginForm_eq_centerToForm cov hdim 1 x e.toBasis,
    ← topExteriorCoeff_map_equivFun_eq_formVolumeCoeff (o.orientationAt x) e
      (OrthonormalBasis.orientation_adjustToOrientation _ _), firstPontryaginDensity_def]
  congr 1; rw [pontryaginElem_def, show 2 * 1 = 2 by rfl,
    sum_powersetCard_two_det_eq_neg_half_trace_sq
      (isAlternating_curvatureMatrixCenter_of_orthonormal cov
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection I) x e), smul_smul, show
    ((2 * Real.pi) ^ 2)⁻¹ * -(1 / 2 : ℝ) = -(1 / (8 * Real.pi ^ 2)) by ring, SetLike.val_smul,
    map_smul, ← hmat]; congr 1
  change ψ (Matrix.trace ((curvatureMatrixCenter cov x e.toBasis) ^ 2)) = _
  simp only [Matrix.trace, Matrix.diag_apply, sq, Matrix.mul_apply, map_sum, map_mul,
    Matrix.map_apply]
private theorem biForm_volumeForm_mul_volumeEquiv_evalRight {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {k : ℕ} [Fact (finrank ℝ V = 4 * k)]
    (oV : _root_.Orientation ℝ V (Fin (4 * k))) (s₀ : OrthonormalBasis (Fin (4 * k)) ℝ V)
    (T : BiForm ℝ V V (2 * (2 * k)) (2 * (2 * k))) (hdimV : 2 * (2 * k) = finrank ℝ V)
    (hk : 2 * (2 * k) = 4 * k) : oV.volumeForm s₀ * oV.volumeEquiv (LinearEquiv.ofEq _ _
      (congrArg (fun d ↦ ⋀[ℝ]^d V) hdimV) (T.evalRight (s₀ ∘ Fin.cast hk))) =
      T.eval (s₀ ∘ Fin.cast hk) (s₀ ∘ Fin.cast hk) := by
  rw [mul_comm, show oV.volumeForm s₀ = oV.volumeEquiv (ιMulti ℝ (finrank ℝ V)
      ((s₀ ∘ Fin.cast hk) ∘ Fin.cast hdimV.symm)) by rw [Orientation.volumeEquiv_ιMulti]; rfl,
    ← Orientation.inner_eq_volumeEquiv_mul_volumeEquiv,
    inner_ofEq_ιMulti hdimV (T.evalRight (s₀ ∘ Fin.cast hk)) (s₀ ∘ Fin.cast hk),
    BiForm.inner_evalRight_ιMulti]

/-- **Comparison with `TauCeti.chernGaussBonnetDensity`**. -/
theorem eulerDensity_tangent_eq_chernGaussBonnetDensity {k : ℕ} (hdim : finrank ℝ E = 4 * k)
    (o : Manifold.Orientation I M (Fin (4 * k))) (x : M) : eulerDensity (ξ := (TangentSpace I :
      M → Type _)) (CovariantDerivative.leviCivitaConnection I M)
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection I) o
          o.toVectorBundleOrientation hdim x = chernGaussBonnetDensity I M (2 * k)
            (by omega : finrank ℝ E = 2 * (2 * k)) x := by
  let _ := o.fact_finrank_tangentSpace x; let cov := CovariantDerivative.leviCivitaConnection I M
  let s₀ := (stdOrthonormalBasis ℝ (TangentSpace I x)).reindex (finCongr (Fact.out (p :=
    finrank ℝ (TangentSpace I x) = 4 * k)))
  let e : OrthonormalBasis (Fin (2 * (2 * k))) ℝ (TangentSpace I x) :=
    s₀.reindex (finCongr (by omega : 4 * k = 2 * (2 * k)))
  rw [eulerDensity_eq_evalRight_volumeEquiv cov _ o o.toVectorBundleOrientation hdim x s₀,
    Manifold.Orientation.toVectorBundleOrientation_apply,
    biForm_volumeForm_mul_volumeEquiv_evalRight (o.orientationAt x) s₀
      (curvaturePower cov _ (2 * k) x) (by have := finrank_tangentSpace_four_mul o x; omega)
      (by omega : 2 * (2 * k) = 4 * k), curvaturePower_eval,
    chernGaussBonnetDensity_eq_of_orthonormalBasis I M (2 * k) (by omega) x e, ← mul_assoc,
    show (1 / ((2 * Real.pi) ^ (2 * k) * ((2 * k).factorial : ℝ))) *
      (1 / (2 : ℝ) ^ (2 * (2 * k))) = 1 / ((2 : ℝ) ^ (3 * (2 * k)) * Real.pi ^ (2 * k) *
        ((2 * k).factorial : ℝ)) by rw [mul_pow, show (2 : ℝ) ^ (3 * (2 * k)) =
      (2 : ℝ) ^ (2 * k) * (2 : ℝ) ^ (2 * (2 * k)) by rw [← pow_add]; congr 1; omega]; ring,
    Finset.sum_comm]; refine congrArg (_ * ·) (Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr
      rfl fun τ _ ↦ ?_)
  rw [mul_comm (Equiv.Perm.sign σ : ℝ)]; exact congrArg (_ * ·) (Finset.prod_congr rfl fun a _ ↦
    by rw [loweredCurvature_apply]; simp only [e, OrthonormalBasis.reindex_apply]; rfl)
end TangentDensityComparison
end Papers.arxiv_2106_13848
