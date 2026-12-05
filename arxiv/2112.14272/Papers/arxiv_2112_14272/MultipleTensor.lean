module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Yeal Ha, Dohyun Kim, Hansol Park, "An
   algebraic approach for the weak coupling of multiple Lohe tensor models", arXiv:2112.14272
   (v1), https://arxiv.org/abs/2112.14272. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_14272.QuotientMonoid

import PaperLib.Analysis.ODE.BoundedLipschitzFlow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Normed.Module.Ball.Retraction
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Double and Multiple Lohe Tensor Models

Formalizes Sections 4.2 and 5.2 of Seung-Yeal Ha, Dohyun Kim, and Hansol Park,
*An algebraic approach for the weak coupling of multiple Lohe tensor models*
(`arXiv:2112.14272v1`):

- **Section 4.2 (`\eqref{D-6}`–`\eqref{D-18}`)**: `tensorGain`, `tensorLoss`,
  `weightedLoheTensorRHS`, master identity `weightedLoheTensorRHS_tensorProd`, well-posedness and
  norm/real invariance (`IsDoubleTensorODE`, `IsDoubleTensorSol`, `existsUnique_doubleTensorSol`),
  and Theorem 4.1 (`loheTensorSol_fuse_decomp`).
- **Section 5.2 (`\eqref{E-8}`–`\eqref{E-10}`, Corollary)**: `tensorListSize`,
  `tensorProdFin`, `fuseFreqFin`, `fuseCouplingFin`, `fuseCharSymbolFin`, `multiTensorField`,
  `IsMultiTensorODE`, `IsMultiTensorSol`, `existsUnique_multiTensorSol`,
  `multiTensor_to_loheTensor`, Theorem 5.1 (`loheTensorSol_listProd_decomp`), and permutation
  corollary (`loheTensorSol_listProd_perm_decomp`).

Zero-free-flow asymptotic limits (Section 4.3) are formalized in `ZeroFreeFlow.lean`.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped InnerProductSpace Matrix NNReal

noncomputable section

namespace Papers.arxiv_2112_14272

/-! ### 1. Gain/Loss Decomposition and Weighted Lohe Tensor Vector Fields -/

section WeightedRHS

/-- Gain cubic interaction term `[G_i(T, S)]_{α₀} = ∑_{α₁} S_{α_{*i}} T̄_{α₁} T_{α_{*(1-i)}}`. -/
def tensorGain {d : List ℕ} (i : Fin d.length → Bool) (T S : TensorSpace d) : TensorSpace d :=
  WithLp.toLp 2 fun α₀ ↦ ∑ α₁ : TensorIdx d,
    S (TensorIdx.mix i α₀ α₁) * star (T α₁) * T (TensorIdx.mix (fun r ↦ !(i r)) α₀ α₁)

@[simp] theorem tensorGain_apply {d : List ℕ} (i : Fin d.length → Bool) (T S : TensorSpace d)
    (α₀ : TensorIdx d) :
    tensorGain i T S α₀ = ∑ α₁ : TensorIdx d,
      S (TensorIdx.mix i α₀ α₁) * star (T α₁) * T (TensorIdx.mix (fun r ↦ !(i r)) α₀ α₁) := rfl

/-- Loss cubic interaction term `[L_i(T, S)]_{α₀} = ∑_{α₁} T_{α_{*i}} S̄_{α₁} T_{α_{*(1-i)}}`. -/
def tensorLoss {d : List ℕ} (i : Fin d.length → Bool) (T S : TensorSpace d) : TensorSpace d :=
  WithLp.toLp 2 fun α₀ ↦ ∑ α₁ : TensorIdx d,
    T (TensorIdx.mix i α₀ α₁) * star (S α₁) * T (TensorIdx.mix (fun r ↦ !(i r)) α₀ α₁)

@[simp] theorem tensorLoss_apply {d : List ℕ} (i : Fin d.length → Bool) (T S : TensorSpace d)
    (α₀ : TensorIdx d) :
    tensorLoss i T S α₀ = ∑ α₁ : TensorIdx d,
      T (TensorIdx.mix i α₀ α₁) * star (S α₁) * T (TensorIdx.mix (fun r ↦ !(i r)) α₀ α₁) := rfl

@[simp] theorem tensorGain_zero_left {d : List ℕ} (i : Fin d.length → Bool) (S : TensorSpace d) :
    tensorGain i 0 S = 0 := by ext α₀; simp
@[simp] theorem tensorGain_zero_right {d : List ℕ} (i : Fin d.length → Bool) (T : TensorSpace d) :
    tensorGain i T 0 = 0 := by ext α₀; simp
@[simp] theorem tensorLoss_zero_left {d : List ℕ} (i : Fin d.length → Bool) (S : TensorSpace d) :
    tensorLoss i 0 S = 0 := by ext α₀; simp
@[simp] theorem tensorLoss_zero_right {d : List ℕ} (i : Fin d.length → Bool) (T : TensorSpace d) :
    tensorLoss i T 0 = 0 := by ext α₀; simp

/-- Decomposition `loheTensorCouplingTerm i T S = tensorGain i T S - tensorLoss i T S`. -/
theorem loheTensorCouplingTerm_eq_tensorGain_sub_tensorLoss {d : List ℕ}
    (i : Fin d.length → Bool) (T S : TensorSpace d) :
    loheTensorCouplingTerm i T S = tensorGain i T S - tensorLoss i T S := by
  ext α₀; simp [Finset.sum_sub_distrib]

/-- Weighted Lohe tensor RHS with coupling weight matrix `w : Fin N → Fin N → ℂ`. -/
def weightedLoheTensorRHS {N : ℕ} {d : List ℕ} (w : Fin N → Fin N → ℂ)
    (K : CouplingTensor d.length) (A : Fin N → NatFreqTensor d)
    (T : Fin N → TensorSpace d) (j : Fin N) : TensorSpace d :=
  (A j).apply (T j) + ∑ i : Fin d.length → Bool, ((K i / (N : ℝ) : ℝ)) •
    ∑ k : Fin N, (w j k • tensorGain i (T j) (T k) - w k j • tensorLoss i (T j) (T k))

/-- Explicit formula defining `weightedLoheTensorRHS`. -/
theorem weightedLoheTensorRHS_def {N : ℕ} {d : List ℕ} (w : Fin N → Fin N → ℂ)
    (K : CouplingTensor d.length) (A : Fin N → NatFreqTensor d)
    (T : Fin N → TensorSpace d) (j : Fin N) :
    weightedLoheTensorRHS w K A T j = (A j).apply (T j) +
      ∑ i : Fin d.length → Bool, ((K i / (N : ℝ) : ℝ)) •
        ∑ k : Fin N, (w j k • tensorGain i (T j) (T k) - w k j • tensorLoss i (T j) (T k)) := rfl

/-- At unit weights `w = 1`, `weightedLoheTensorRHS` reduces to `loheTensorRHS`. -/
theorem weightedLoheTensorRHS_ones {N : ℕ} {d : List ℕ} (K : CouplingTensor d.length)
    (A : Fin N → NatFreqTensor d) (T : Fin N → TensorSpace d) (j : Fin N) :
    weightedLoheTensorRHS (fun _ _ ↦ 1) K A T j = loheTensorRHS K A T j := by
  simp only [weightedLoheTensorRHS_def, loheTensorRHS_def, one_smul,
    ← loheTensorCouplingTerm_eq_tensorGain_sub_tensorLoss]

@[simp] theorem weightedLoheTensorRHS_zero {N : ℕ} {d : List ℕ} (w : Fin N → Fin N → ℂ)
    (K : CouplingTensor d.length) (A : Fin N → NatFreqTensor d) :
    weightedLoheTensorRHS w K A 0 = 0 := by ext j α; simp [weightedLoheTensorRHS_def]

@[simp] theorem neg_weightedLoheTensorRHS {N : ℕ} {d : List ℕ} (w : Fin N → Fin N → ℂ)
    (K : CouplingTensor d.length) (A : Fin N → NatFreqTensor d) (T : Fin N → TensorSpace d) :
    -weightedLoheTensorRHS w K A T = weightedLoheTensorRHS w (-K) (-A) T := by
  ext j α; simp only [Pi.neg_apply, weightedLoheTensorRHS_def, PiLp.neg_apply, PiLp.add_apply,
    neg_add, NatFreqTensor.apply_apply, NatFreqTensor.toMatrix_neg, Matrix.neg_apply, neg_mul,
    WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_neg_distrib, PiLp.smul_apply,
    Complex.real_smul, neg_div, Complex.ofReal_neg]

/-- Tangency identity `Re ⟪T, c • G_i(T, S) - c̄ • L_i(T, S)⟫_ℂ = 0`. -/
theorem re_inner_weightedCoupling_self_eq_zero {d : List ℕ} (i : Fin d.length → Bool)
    (c : ℂ) (T S : TensorSpace d) :
    (⟪T, c • tensorGain i T S - star c • tensorLoss i T S⟫_ℂ).re = 0 := by
  simp only [inner_sub_right, inner_smul_right, PiLp.inner_apply, RCLike.inner_apply',
    tensorGain_apply, tensorLoss_apply]
  let fLoss : TensorIdx d × TensorIdx d → ℂ := fun p ↦ star (T p.1) *
    (T (TensorIdx.mix i p.1 p.2) * star (S p.2) * T (TensorIdx.mix (fun r ↦ !(i r)) p.1 p.2))
  have hgain : (∑ x : TensorIdx d, (starRingEnd ℂ) (T x) *
      ∑ x₁ : TensorIdx d, S (TensorIdx.mix i x x₁) * star (T x₁) *
        T (TensorIdx.mix (fun r ↦ !(i r)) x x₁)) = star (∑ p, fLoss p) := by
    have hsw : (∑ p : TensorIdx d × TensorIdx d, (starRingEnd ℂ) (T p.1) *
        (S (TensorIdx.mix i p.1 p.2) * star (T p.2) *
          T (TensorIdx.mix (fun r ↦ !(i r)) p.1 p.2))) = star (∑ p, fLoss p) := by
      simp only [Complex.star_def, map_sum, fLoss, map_mul, RingHomCompTriple.comp_apply,
        RingHom.id_apply]
      refine (Fintype.sum_equiv (TensorIdx.mixSwapEquiv i) _ _ fun p ↦ ?_).symm
      have hp : TensorIdx.mixSwapEquiv i p =
          (TensorIdx.mix (fun r ↦ !(i r)) p.1 p.2, TensorIdx.mix i p.1 p.2) := rfl
      rw [hp, TensorIdx.mix_swap_left, TensorIdx.mix_swap_right]; ring
    rw [← hsw, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
  have hloss : (∑ x : TensorIdx d, (starRingEnd ℂ) (T x) *
      ∑ x₁ : TensorIdx d, T (TensorIdx.mix i x x₁) * star (S x₁) *
        T (TensorIdx.mix (fun r ↦ !(i r)) x x₁)) = ∑ p, fLoss p := by
    rw [Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
  rw [hgain, hloss, Complex.sub_re, sub_eq_zero, ← Complex.conj_re]; congr 1; simp

/-- For any Hermitian weight matrix `w k j = star (w j k)`,
`Re ⟪T j, weightedLoheTensorRHS w K A T j⟫_ℂ = 0`. -/
theorem re_inner_weightedLoheTensorRHS_self_eq_zero {N : ℕ} {d : List ℕ}
    {w : Fin N → Fin N → ℂ} (hw : ∀ a b, w b a = star (w a b))
    (K : CouplingTensor d.length) (A : Fin N → NatFreqTensor d)
    (T : Fin N → TensorSpace d) (j : Fin N) :
    (⟪T j, weightedLoheTensorRHS w K A T j⟫_ℂ).re = 0 := by
  rw [weightedLoheTensorRHS_def, inner_add_right, Complex.add_re,
    (A j).re_inner_apply_self_eq_zero (T j), zero_add, inner_sum, Complex.re_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [inner_smul_right_eq_smul, Complex.real_smul, Complex.re_ofReal_mul, inner_sum,
    Complex.re_sum, Finset.sum_eq_zero fun k _ ↦ ?_, mul_zero]
  rw [hw j k]; exact re_inner_weightedCoupling_self_eq_zero i (w j k) (T j) (T k)

private def appendBoolEquiv (m₁ m₂ : ℕ) :
    (Fin m₁ → Bool) × (Fin m₂ → Bool) ≃ (Fin (m₁ + m₂) → Bool) where
  toFun p := Fin.append p.1 p.2
  invFun i := (fun a ↦ i (Fin.castAdd m₂ a), fun b ↦ i (Fin.natAdd m₁ b))
  left_inv _ := Prod.ext (funext fun a ↦ Fin.append_left _ _ a)
    (funext fun b ↦ Fin.append_right _ _ b)
  right_inv _ := funext fun x ↦ Fin.addCases (fun a ↦ Fin.append_left _ _ a)
    (fun b ↦ Fin.append_right _ _ b) x

private lemma tensorCubic_tensorProd_apply {d₁ d₂ : List ℕ}
    (j₁ : Fin d₁.length → Bool) (j₂ : Fin d₂.length → Bool)
    (X₁ Y₁ Z₁ : TensorSpace d₁) (X₂ Y₂ Z₂ : TensorSpace d₂)
    (α₀ : TensorIdx d₁) (β₀ : TensorIdx d₂) :
    let i : Fin (d₁ ++ d₂).length → Bool :=
      fun x ↦ Fin.append j₁ j₂ (Fin.cast List.length_append x)
    (∑ α₁ : TensorIdx (d₁ ++ d₂),
        TensorSpace.tensorProd X₁ X₂ (TensorIdx.mix i (TensorIdx.appendEquiv d₁ d₂ (α₀, β₀)) α₁) *
          star (TensorSpace.tensorProd Y₁ Y₂ α₁) *
          TensorSpace.tensorProd Z₁ Z₂
            (TensorIdx.mix (fun r ↦ !(i r)) (TensorIdx.appendEquiv d₁ d₂ (α₀, β₀)) α₁)) =
      (∑ a₁ : TensorIdx d₁, X₁ (TensorIdx.mix j₁ α₀ a₁) * star (Y₁ a₁) *
        Z₁ (TensorIdx.mix (fun r ↦ !(j₁ r)) α₀ a₁)) *
      (∑ b₁ : TensorIdx d₂, X₂ (TensorIdx.mix j₂ β₀ b₁) * star (Y₂ b₁) *
        Z₂ (TensorIdx.mix (fun r ↦ !(j₂ r)) β₀ b₁)) := by
  intro i
  have hi₁ : (fun a ↦ i (Fin.cast List.length_append.symm (Fin.castAdd d₂.length a))) = j₁ :=
    funext fun a ↦ by simp [i, Fin.append_left]
  have hi₂ : (fun b ↦ i (Fin.cast List.length_append.symm (Fin.natAdd d₁.length b))) = j₂ :=
    funext fun b ↦ by simp [i, Fin.append_right]
  have hni₁ : (fun a ↦ !i (Fin.cast List.length_append.symm (Fin.castAdd d₂.length a))) =
      fun a ↦ !(j₁ a) := funext fun a ↦ by simp [i, Fin.append_left]
  have hni₂ : (fun b ↦ !i (Fin.cast List.length_append.symm (Fin.natAdd d₁.length b))) =
      fun b ↦ !(j₂ b) := funext fun b ↦ by simp [i, Fin.append_right]
  trans ∑ p : TensorIdx d₁ × TensorIdx d₂,
      (X₁ (TensorIdx.mix j₁ α₀ p.1) * star (Y₁ p.1) * Z₁ (TensorIdx.mix (fun r ↦ !(j₁ r)) α₀ p.1)) *
      (X₂ (TensorIdx.mix j₂ β₀ p.2) * star (Y₂ p.2) * Z₂ (TensorIdx.mix (fun r ↦ !(j₂ r)) β₀ p.2))
  · refine Fintype.sum_equiv (TensorIdx.appendEquiv d₁ d₂).symm _ _ fun α₁ ↦ ?_
    obtain ⟨⟨a₁, b₁⟩, rfl⟩ := (TensorIdx.appendEquiv d₁ d₂).surjective α₁
    rw [Equiv.symm_apply_apply]; dsimp only
    rw [TensorIdx.mix_appendEquiv, TensorIdx.mix_appendEquiv, hi₁, hi₂, hni₁, hni₂,
      TensorSpace.tensorProd_apply_appendEquiv, TensorSpace.tensorProd_apply_appendEquiv,
      TensorSpace.tensorProd_apply_appendEquiv]
    simp only [star_mul']; ring
  · rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    dsimp only; exact (Finset.mul_sum _ _ _).symm

private lemma tensorProd_sum_left {ι : Type*} [Fintype ι] {d₁ d₂ : List ℕ}
    (f : ι → TensorSpace d₁) (T₂ : TensorSpace d₂) :
    TensorSpace.tensorProd (∑ i, f i) T₂ = ∑ i, TensorSpace.tensorProd (f i) T₂ := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp [TensorSpace.tensorProd_zero_left]
  | insert a s ha ih => simp only [Finset.sum_insert ha, TensorSpace.tensorProd_add_left, ih]

private lemma tensorProd_sum_right {ι : Type*} [Fintype ι] {d₁ d₂ : List ℕ}
    (T₁ : TensorSpace d₁) (f : ι → TensorSpace d₂) :
    TensorSpace.tensorProd T₁ (∑ i, f i) = ∑ i, TensorSpace.tensorProd T₁ (f i) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp [TensorSpace.tensorProd_zero_right]
  | insert a s ha ih => simp only [Finset.sum_insert ha, TensorSpace.tensorProd_add_right, ih]

private lemma tensorProd_sub_left {d₁ d₂ : List ℕ} (T₁ T₁' : TensorSpace d₁) (T₂ : TensorSpace d₂) :
    TensorSpace.tensorProd (T₁ - T₁') T₂ =
      TensorSpace.tensorProd T₁ T₂ - TensorSpace.tensorProd T₁' T₂ := by
  rw [sub_eq_add_neg, TensorSpace.tensorProd_add_left, ← neg_one_smul ℂ T₁',
    TensorSpace.tensorProd_smul_left, neg_one_smul, ← sub_eq_add_neg]

private lemma tensorProd_sub_right {d₁ d₂ : List ℕ}
    (T₁ : TensorSpace d₁) (T₂ T₂' : TensorSpace d₂) :
    TensorSpace.tensorProd T₁ (T₂ - T₂') =
      TensorSpace.tensorProd T₁ T₂ - TensorSpace.tensorProd T₁ T₂' := by
  rw [sub_eq_add_neg, TensorSpace.tensorProd_add_right, ← neg_one_smul ℂ T₂',
    TensorSpace.tensorProd_smul_right, neg_one_smul, ← sub_eq_add_neg]

/-- Master algebraic identity relating weighted Lohe tensor vector fields under `tensorProd`
(`\eqref{D-8}`–`\eqref{D-18}`). -/
theorem weightedLoheTensorRHS_tensorProd {N : ℕ} {d₁ d₂ : List ℕ}
    (w : Fin N → Fin N → ℂ)
    (K₁ : CouplingTensor d₁.length) (K₂ : CouplingTensor d₂.length)
    (A₁ : Fin N → NatFreqTensor d₁) (A₂ : Fin N → NatFreqTensor d₂)
    (T₁ : Fin N → TensorSpace d₁) (T₂ : Fin N → TensorSpace d₂) (j : Fin N) :
    TensorSpace.tensorProd
        (weightedLoheTensorRHS (fun a b ↦ w a b * ⟪T₂ a, T₂ b⟫_ℂ) K₁ A₁ T₁ j) (T₂ j) +
      TensorSpace.tensorProd (T₁ j)
        (weightedLoheTensorRHS (fun a b ↦ w a b * ⟪T₁ a, T₁ b⟫_ℂ) K₂ A₂ T₂ j) =
      weightedLoheTensorRHS w
        (CouplingTensor.cast (@List.length_append _ d₁ d₂).symm (fuseCoupling K₁ K₂))
        (fun k ↦ NatFreqTensor.fuseFreq (A₁ k) (A₂ k))
        (fun k ↦ TensorSpace.tensorProd (T₁ k) (T₂ k)) j := by
  let e : (Fin d₁.length → Bool) × (Fin d₂.length → Bool) ≃ (Fin (d₁ ++ d₂).length → Bool) :=
    (appendBoolEquiv d₁.length d₂.length).trans
      (Equiv.piCongrLeft' (fun _ ↦ Bool) (finCongr List.length_append.symm))
  let Kc := CouplingTensor.cast (@List.length_append _ d₁ d₂).symm (fuseCoupling K₁ K₂)
  let F : (Fin (d₁ ++ d₂).length → Bool) → TensorSpace (d₁ ++ d₂) := fun i ↦
    ((Kc i / (N : ℝ) : ℝ)) • ∑ k : Fin N,
      (w j k • tensorGain i (TensorSpace.tensorProd (T₁ j) (T₂ j))
          (TensorSpace.tensorProd (T₁ k) (T₂ k)) -
        w k j • tensorLoss i (TensorSpace.tensorProd (T₁ j) (T₂ j))
          (TensorSpace.tensorProd (T₁ k) (T₂ k)))
  have hsum_ones : ∀ {d : List ℕ} (X Y Z : TensorSpace d) (α₀ : TensorIdx d),
      (∑ a₁ : TensorIdx d, X (TensorIdx.mix (onesVec d.length) α₀ a₁) * star (Y a₁) *
        Z (TensorIdx.mix (fun r ↦ !(onesVec d.length r)) α₀ a₁)) = ⟪Y, X⟫_ℂ * Z α₀ := by
    intro d X Y Z α₀
    have ho : onesVec d.length = fun _ ↦ true := funext fun r ↦ onesVec_apply (m := _) r
    simp only [ho, Bool.not_true, TensorIdx.mix_true, TensorIdx.mix_false, PiLp.inner_apply,
      RCLike.inner_apply', Finset.sum_mul, Complex.star_def]
    exact Finset.sum_congr rfl fun a₁ _ ↦ by ring
  have hF_split : ∀ p : (Fin d₁.length → Bool) × (Fin d₂.length → Bool), F (e p) =
      (if p.2 = onesVec d₂.length then ((K₁ p.1 / (N : ℝ) : ℝ)) • ∑ k : Fin N,
        (w j k • tensorGain (e p) (TensorSpace.tensorProd (T₁ j) (T₂ j))
            (TensorSpace.tensorProd (T₁ k) (T₂ k)) -
          w k j • tensorLoss (e p) (TensorSpace.tensorProd (T₁ j) (T₂ j))
            (TensorSpace.tensorProd (T₁ k) (T₂ k))) else 0) +
      (if p.1 = onesVec d₁.length then ((K₂ p.2 / (N : ℝ) : ℝ)) • ∑ k : Fin N,
        (w j k • tensorGain (e p) (TensorSpace.tensorProd (T₁ j) (T₂ j))
            (TensorSpace.tensorProd (T₁ k) (T₂ k)) -
          w k j • tensorLoss (e p) (TensorSpace.tensorProd (T₁ j) (T₂ j))
            (TensorSpace.tensorProd (T₁ k) (T₂ k))) else 0) := by
    intro p
    have hK : Kc (e p) = (if p.2 = onesVec d₂.length then K₁ p.1 else 0) +
        (if p.1 = onesVec d₁.length then K₂ p.2 else 0) := by
      dsimp only [Kc]; rw [CouplingTensor.cast_apply, fuseCoupling_eq_kronecker]
      have ha : (fun a ↦ e p (Fin.cast List.length_append.symm (Fin.castAdd d₂.length a))) =
          p.1 := funext fun a ↦ by simp [e, appendBoolEquiv, Fin.append_left]
      have hb : (fun b ↦ e p (Fin.cast List.length_append.symm (Fin.natAdd d₁.length b))) =
          p.2 := funext fun b ↦ by simp [e, appendBoolEquiv, Fin.append_right]
      rw [ha, hb]
    dsimp only [F]; rw [hK, add_div, add_smul]
    congr 1 <;> [by_cases h2 : p.2 = onesVec d₂.length <;> simp [h2];
      by_cases h1 : p.1 = onesVec d₁.length <;> simp [h1]]
  have hgl_r : ∀ j₁ k,
      tensorGain (e (j₁, onesVec d₂.length)) (TensorSpace.tensorProd (T₁ j) (T₂ j))
          (TensorSpace.tensorProd (T₁ k) (T₂ k)) =
        ⟪T₂ j, T₂ k⟫_ℂ • TensorSpace.tensorProd (tensorGain j₁ (T₁ j) (T₁ k)) (T₂ j) ∧
      tensorLoss (e (j₁, onesVec d₂.length)) (TensorSpace.tensorProd (T₁ j) (T₂ j))
          (TensorSpace.tensorProd (T₁ k) (T₂ k)) =
        ⟪T₂ k, T₂ j⟫_ℂ • TensorSpace.tensorProd (tensorLoss j₁ (T₁ j) (T₁ k)) (T₂ j) :=
    fun j₁ k ↦ ⟨by ext γ; obtain ⟨⟨α₀, β₀⟩, rfl⟩ := (TensorIdx.appendEquiv d₁ d₂).surjective γ
                   simp only [tensorGain_apply, PiLp.smul_apply, smul_eq_mul,
                     TensorSpace.tensorProd_apply_appendEquiv]
                   exact (tensorCubic_tensorProd_apply j₁ (onesVec d₂.length) (T₁ k) (T₁ j) (T₁ j)
                     (T₂ k) (T₂ j) (T₂ j) α₀ β₀).trans (by rw [hsum_ones]; ring),
                by ext γ; obtain ⟨⟨α₀, β₀⟩, rfl⟩ := (TensorIdx.appendEquiv d₁ d₂).surjective γ
                   simp only [tensorLoss_apply, PiLp.smul_apply, smul_eq_mul,
                     TensorSpace.tensorProd_apply_appendEquiv]
                   exact (tensorCubic_tensorProd_apply j₁ (onesVec d₂.length) (T₁ j) (T₁ k) (T₁ j)
                     (T₂ j) (T₂ k) (T₂ j) α₀ β₀).trans (by rw [hsum_ones]; ring)⟩
  have hgl_l : ∀ j₂ k,
      tensorGain (e (onesVec d₁.length, j₂)) (TensorSpace.tensorProd (T₁ j) (T₂ j))
          (TensorSpace.tensorProd (T₁ k) (T₂ k)) =
        ⟪T₁ j, T₁ k⟫_ℂ • TensorSpace.tensorProd (T₁ j) (tensorGain j₂ (T₂ j) (T₂ k)) ∧
      tensorLoss (e (onesVec d₁.length, j₂)) (TensorSpace.tensorProd (T₁ j) (T₂ j))
          (TensorSpace.tensorProd (T₁ k) (T₂ k)) =
        ⟪T₁ k, T₁ j⟫_ℂ • TensorSpace.tensorProd (T₁ j) (tensorLoss j₂ (T₂ j) (T₂ k)) :=
    fun j₂ k ↦ ⟨by ext γ; obtain ⟨⟨α₀, β₀⟩, rfl⟩ := (TensorIdx.appendEquiv d₁ d₂).surjective γ
                   simp only [tensorGain_apply, PiLp.smul_apply, smul_eq_mul,
                     TensorSpace.tensorProd_apply_appendEquiv]
                   exact (tensorCubic_tensorProd_apply (onesVec d₁.length) j₂ (T₁ k) (T₁ j) (T₁ j)
                     (T₂ k) (T₂ j) (T₂ j) α₀ β₀).trans (by rw [hsum_ones]; ring),
                by ext γ; obtain ⟨⟨α₀, β₀⟩, rfl⟩ := (TensorIdx.appendEquiv d₁ d₂).surjective γ
                   simp only [tensorLoss_apply, PiLp.smul_apply, smul_eq_mul,
                     TensorSpace.tensorProd_apply_appendEquiv]
                   exact (tensorCubic_tensorProd_apply (onesVec d₁.length) j₂ (T₁ j) (T₁ k) (T₁ j)
                     (T₂ j) (T₂ k) (T₂ j) α₀ β₀).trans (by rw [hsum_ones]; ring)⟩
  have hsum_left : (∑ p : (Fin d₁.length → Bool) × (Fin d₂.length → Bool),
      if p.2 = onesVec d₂.length then ((K₁ p.1 / (N : ℝ) : ℝ)) • ∑ k : Fin N,
        (w j k • tensorGain (e p) (TensorSpace.tensorProd (T₁ j) (T₂ j))
            (TensorSpace.tensorProd (T₁ k) (T₂ k)) -
          w k j • tensorLoss (e p) (TensorSpace.tensorProd (T₁ j) (T₂ j))
            (TensorSpace.tensorProd (T₁ k) (T₂ k))) else 0) =
      TensorSpace.tensorProd (∑ j₁, ((K₁ j₁ / (N : ℝ) : ℝ)) • ∑ k : Fin N,
        ((w j k * ⟪T₂ j, T₂ k⟫_ℂ) • tensorGain j₁ (T₁ j) (T₁ k) -
          (w k j * ⟪T₂ k, T₂ j⟫_ℂ) • tensorLoss j₁ (T₁ j) (T₁ k))) (T₂ j) := by
    rw [Fintype.sum_prod_type]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      tensorProd_sum_left]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    conv_rhs => rw [RCLike.real_smul_eq_coe_smul (K := ℂ), TensorSpace.tensorProd_smul_left,
      tensorProd_sum_left]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [(hgl_r j₁ k).1, (hgl_r j₁ k).2, tensorProd_sub_left, TensorSpace.tensorProd_smul_left,
      TensorSpace.tensorProd_smul_left, smul_smul, smul_smul]
  have hsum_right : (∑ p : (Fin d₁.length → Bool) × (Fin d₂.length → Bool),
      if p.1 = onesVec d₁.length then ((K₂ p.2 / (N : ℝ) : ℝ)) • ∑ k : Fin N,
        (w j k • tensorGain (e p) (TensorSpace.tensorProd (T₁ j) (T₂ j))
            (TensorSpace.tensorProd (T₁ k) (T₂ k)) -
          w k j • tensorLoss (e p) (TensorSpace.tensorProd (T₁ j) (T₂ j))
            (TensorSpace.tensorProd (T₁ k) (T₂ k))) else 0) =
      TensorSpace.tensorProd (T₁ j) (∑ j₂, ((K₂ j₂ / (N : ℝ) : ℝ)) • ∑ k : Fin N,
        ((w j k * ⟪T₁ j, T₁ k⟫_ℂ) • tensorGain j₂ (T₂ j) (T₂ k) -
          (w k j * ⟪T₁ k, T₁ j⟫_ℂ) • tensorLoss j₂ (T₂ j) (T₂ k))) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, tensorProd_sum_right]
    refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
    conv_rhs => rw [RCLike.real_smul_eq_coe_smul (K := ℂ), TensorSpace.tensorProd_smul_right,
      tensorProd_sum_right]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [(hgl_l j₂ k).1, (hgl_l j₂ k).2, tensorProd_sub_right, TensorSpace.tensorProd_smul_right,
      TensorSpace.tensorProd_smul_right, smul_smul, smul_smul]
  rw [weightedLoheTensorRHS_def, weightedLoheTensorRHS_def, weightedLoheTensorRHS_def,
    TensorSpace.tensorProd_add_left, TensorSpace.tensorProd_add_right]
  change TensorSpace.tensorProd ((A₁ j).apply (T₁ j)) (T₂ j) + _ +
      (TensorSpace.tensorProd (T₁ j) ((A₂ j).apply (T₂ j)) + _) =
    (NatFreqTensor.fuseFreq (A₁ j) (A₂ j)).apply (TensorSpace.tensorProd (T₁ j) (T₂ j)) + ∑ i, F i
  rw [NatFreqTensor.fuseFreq_apply_tensorProd, ← hsum_left, ← hsum_right,
    ← Fintype.sum_equiv e _ _ fun _ ↦ rfl]
  simp_rw [hF_split, Finset.sum_add_distrib]; abel

end WeightedRHS

/-! ### 2. Shared Norm-Preserving Global Existence & Uniqueness Infrastructure -/

section WellPosednessInfra

private lemma norm_sum_toLp_le {d : List ℕ} {B : ℝ} (hB : 0 ≤ B)
    (f : TensorIdx d → TensorIdx d → ℂ) (hf : ∀ α₀ α₁, ‖f α₀ α₁‖ ≤ B) :
    ‖WithLp.toLp 2 (fun α₀ ↦ ∑ α₁ : TensorIdx d, f α₀ α₁)‖ ≤
      (Fintype.card (TensorIdx d) : ℝ) ^ 2 * B := by
  let c : ℝ := (Fintype.card (TensorIdx d) : ℝ)
  have hpt : ∀ α₀, ‖∑ α₁ : TensorIdx d, f α₀ α₁‖ ≤ c * B :=
    fun α₀ ↦ (norm_sum_le _ _).trans ((Finset.sum_le_sum fun α₁ _ ↦ hf α₀ α₁).trans (by simp [c]))
  have hnat : c ≤ c ^ 2 := by
    dsimp only [c]; rw [sq]
    exact_mod_cast Nat.le_mul_self (Fintype.card (TensorIdx d))
  have hsqrt : Real.sqrt c ≤ c := Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, hnat⟩
  rw [EuclideanSpace.norm_eq]
  calc Real.sqrt (∑ α₀ : TensorIdx d, ‖∑ α₁ : TensorIdx d, f α₀ α₁‖ ^ 2)
      ≤ Real.sqrt (c * (c * B) ^ 2) := Real.sqrt_le_sqrt
        ((Finset.sum_le_sum fun α₀ _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hpt α₀) 2).trans
          (by simp [c]))
    _ = Real.sqrt c * (c * B) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (by positivity)]
    _ ≤ c * (c * B) := by gcongr
    _ = c ^ 2 * B := by ring

/-- Cubic Frobenius-norm bound on `tensorGain` and `tensorLoss` over a ball of radius `R`. -/
theorem norm_tensorGain_and_loss_le {d : List ℕ} {R : ℝ} (i : Fin d.length → Bool)
    {T S : TensorSpace d} (hT : ‖T‖ ≤ R) (hS : ‖S‖ ≤ R) :
    ‖tensorGain i T S‖ ≤ (Fintype.card (TensorIdx d) : ℝ) ^ 2 * R ^ 3 ∧
      ‖tensorLoss i T S‖ ≤ (Fintype.card (TensorIdx d) : ℝ) ^ 2 * R ^ 3 := by
  have hR : 0 ≤ R := (norm_nonneg T).trans hT
  refine ⟨norm_sum_toLp_le (B := R ^ 3) (by positivity) _ fun α₀ α₁ ↦ ?_,
    norm_sum_toLp_le (B := R ^ 3) (by positivity) _ fun α₀ α₁ ↦ ?_⟩ <;>
  · rw [norm_mul, norm_mul, norm_star]
    calc _ ≤ R * R * R := by gcongr <;> exact (PiLp.norm_apply_le _ _).trans ‹_›
      _ = R ^ 3 := by ring

private lemma norm_tensorGain_and_loss_sub_le {d : List ℕ} {R δ : ℝ} (i : Fin d.length → Bool)
    {T T' S S' : TensorSpace d} (hT : ‖T‖ ≤ R) (hT' : ‖T'‖ ≤ R)
    (hS : ‖S‖ ≤ R) (hS' : ‖S'‖ ≤ R) (hdT : ‖T - T'‖ ≤ δ) (hdS : ‖S - S'‖ ≤ δ) :
    ‖tensorGain i T S - tensorGain i T' S'‖ ≤ 3 * (Fintype.card (TensorIdx d) : ℝ) ^ 2 * R ^ 2 * δ ∧
      ‖tensorLoss i T S - tensorLoss i T' S'‖ ≤
        3 * (Fintype.card (TensorIdx d) : ℝ) ^ 2 * R ^ 2 * δ := by
  have hR : 0 ≤ R := (norm_nonneg T).trans hT
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hdT
  have hsub : ∀ (X₁ X₁' X₂ X₂' X₃ X₃' : TensorSpace d),
      ‖X₁'‖ ≤ R → ‖X₂‖ ≤ R → ‖X₂'‖ ≤ R → ‖X₃‖ ≤ R →
      ‖X₁ - X₁'‖ ≤ δ → ‖X₂ - X₂'‖ ≤ δ → ‖X₃ - X₃'‖ ≤ δ →
      ‖(WithLp.toLp 2 fun α₀ ↦ ∑ α₁ : TensorIdx d,
          X₁ (TensorIdx.mix i α₀ α₁) * star (X₂ α₁) * X₃ (TensorIdx.mix (fun r ↦ !(i r)) α₀ α₁)) -
        (WithLp.toLp 2 fun α₀ ↦ ∑ α₁ : TensorIdx d,
          X₁' (TensorIdx.mix i α₀ α₁) * star (X₂' α₁) *
            X₃' (TensorIdx.mix (fun r ↦ !(i r)) α₀ α₁))‖ ≤
        3 * (Fintype.card (TensorIdx d) : ℝ) ^ 2 * R ^ 2 * δ := by
    intro X₁ X₁' X₂ X₂' X₃ X₃' h1' h2 h2' h3 d1 d2 d3
    have heq : (WithLp.toLp 2 fun α₀ ↦ ∑ α₁ : TensorIdx d,
          X₁ (TensorIdx.mix i α₀ α₁) * star (X₂ α₁) * X₃ (TensorIdx.mix (fun r ↦ !(i r)) α₀ α₁)) -
        (WithLp.toLp 2 fun α₀ ↦ ∑ α₁ : TensorIdx d,
          X₁' (TensorIdx.mix i α₀ α₁) * star (X₂' α₁) *
            X₃' (TensorIdx.mix (fun r ↦ !(i r)) α₀ α₁)) =
        WithLp.toLp 2 fun α₀ ↦ ∑ α₁ : TensorIdx d,
          ((X₁ (TensorIdx.mix i α₀ α₁) - X₁' (TensorIdx.mix i α₀ α₁)) * star (X₂ α₁) *
              X₃ (TensorIdx.mix (fun r ↦ !(i r)) α₀ α₁) +
            X₁' (TensorIdx.mix i α₀ α₁) * (star (X₂ α₁) - star (X₂' α₁)) *
              X₃ (TensorIdx.mix (fun r ↦ !(i r)) α₀ α₁) +
            X₁' (TensorIdx.mix i α₀ α₁) * star (X₂' α₁) *
              (X₃ (TensorIdx.mix (fun r ↦ !(i r)) α₀ α₁) -
                X₃' (TensorIdx.mix (fun r ↦ !(i r)) α₀ α₁))) := by
      ext α₀; simp only [PiLp.sub_apply]; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [heq]
    refine (norm_sum_toLp_le (B := 3 * R ^ 2 * δ) (by positivity) _ fun α₀ α₁ ↦ ?_).trans
      (le_of_eq (by ring))
    have ha1 : ‖X₁ (TensorIdx.mix i α₀ α₁) - X₁' (TensorIdx.mix i α₀ α₁)‖ ≤ δ := by
      simpa only [PiLp.sub_apply] using
        (PiLp.norm_apply_le (X₁ - X₁') (TensorIdx.mix i α₀ α₁)).trans d1
    have ha2 : ‖star (X₂ α₁) - star (X₂' α₁)‖ ≤ δ := by
      rw [← star_sub, norm_star]; exact (PiLp.norm_apply_le (X₂ - X₂') α₁).trans d2
    have ha3 : ‖X₃ (TensorIdx.mix (fun r ↦ !(i r)) α₀ α₁) -
        X₃' (TensorIdx.mix (fun r ↦ !(i r)) α₀ α₁)‖ ≤ δ := by
      simpa only [PiLp.sub_apply] using
        (PiLp.norm_apply_le (X₃ - X₃') (TensorIdx.mix (fun r ↦ !(i r)) α₀ α₁)).trans d3
    have hb1 := (PiLp.norm_apply_le X₁' (TensorIdx.mix i α₀ α₁)).trans h1'
    have hb2 : ‖star (X₂ α₁)‖ ≤ R := by rw [norm_star]; exact (PiLp.norm_apply_le X₂ α₁).trans h2
    have hb2' : ‖star (X₂' α₁)‖ ≤ R := by
      rw [norm_star]; exact (PiLp.norm_apply_le X₂' α₁).trans h2'
    have hb3 := (PiLp.norm_apply_le X₃ (TensorIdx.mix (fun r ↦ !(i r)) α₀ α₁)).trans h3
    calc ‖_ + _ + _‖ ≤ ‖_‖ + ‖_‖ + ‖_‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ δ * R * R + R * δ * R + R * R * δ := by simp only [norm_mul]; gcongr
      _ = 3 * R ^ 2 * δ := by ring
  exact ⟨hsub S S' T T' T T' hS' hT hT' hT hdS hdT hdT,
    hsub T T' S S' T T' hT' hS hS' hT hdT hdS hdT⟩

private lemma norm_weightedLoheTensorRHS_sub_le {N : ℕ} {d : List ℕ}
    (K : CouplingTensor d.length) (A : Fin N → NatFreqTensor d)
    {R W Lw δ : ℝ} (hW : 0 ≤ W) (hLw : 0 ≤ Lw)
    {w w' : Fin N → Fin N → ℂ} {T T' : Fin N → TensorSpace d}
    (hw' : ∀ a b, ‖w' a b‖ ≤ W)
    (hdw : ∀ a b, ‖w a b - w' a b‖ ≤ Lw * δ)
    (hT : ∀ k, ‖T k‖ ≤ R) (hT' : ∀ k, ‖T' k‖ ≤ R) (hdT : ∀ k, ‖T k - T' k‖ ≤ δ) (j : Fin N) :
    ‖weightedLoheTensorRHS w K A T j - weightedLoheTensorRHS w' K A T' j‖ ≤
      (((Finset.univ.sup fun k ↦ ‖((A k).toContinuousLinearMap.restrictScalars ℝ :
          TensorSpace d →L[ℝ] TensorSpace d)‖₊ : ℝ≥0) : ℝ) +
        ∑ i : Fin d.length → Bool, |K i / (N : ℝ)| * ((N : ℝ) *
          (2 * (Lw * (Fintype.card (TensorIdx d) : ℝ) ^ 2 * R ^ 3 +
            W * (3 * (Fintype.card (TensorIdx d) : ℝ) ^ 2 * R ^ 2))))) * δ := by
  have hR : 0 ≤ R := (norm_nonneg (T j)).trans (hT j)
  have hδ : 0 ≤ δ := (norm_nonneg (T j - T' j)).trans (hdT j)
  let fA : Fin N → ℝ≥0 := fun k ↦
    ‖((A k).toContinuousLinearMap.restrictScalars ℝ : TensorSpace d →L[ℝ] TensorSpace d)‖₊
  let cA : ℝ≥0 := Finset.univ.sup fA
  have hlin : ‖(A j).apply (T j) - (A j).apply (T' j)‖ ≤ (cA : ℝ) * δ := by
    let Op : TensorSpace d →L[ℝ] TensorSpace d := (A j).toContinuousLinearMap.restrictScalars ℝ
    calc ‖(A j).apply (T j) - (A j).apply (T' j)‖ = ‖Op (T j - T' j)‖ := by simp [Op, map_sub]
      _ ≤ ‖Op‖ * ‖T j - T' j‖ := Op.le_opNorm _
      _ ≤ (cA : ℝ) * δ := mul_le_mul
          (NNReal.coe_le_coe.2 (Finset.le_sup (f := fA) (Finset.mem_univ j)))
          (hdT j) (norm_nonneg _) cA.coe_nonneg
  let C : ℝ := 2 * (Lw * (Fintype.card (TensorIdx d) : ℝ) ^ 2 * R ^ 3 +
    W * (3 * (Fintype.card (TensorIdx d) : ℝ) ^ 2 * R ^ 2))
  have hcoup : ‖(∑ i : Fin d.length → Bool, ((K i / (N : ℝ) : ℝ)) •
        ∑ k : Fin N, (w j k • tensorGain i (T j) (T k) - w k j • tensorLoss i (T j) (T k))) -
      (∑ i : Fin d.length → Bool, ((K i / (N : ℝ) : ℝ)) •
        ∑ k : Fin N, (w' j k • tensorGain i (T' j) (T' k) -
          w' k j • tensorLoss i (T' j) (T' k)))‖ ≤
      (∑ i : Fin d.length → Bool, |K i / (N : ℝ)| * ((N : ℝ) * C)) * δ := by
    rw [← Finset.sum_sub_distrib]; refine (norm_sum_le _ _).trans ?_; rw [Finset.sum_mul]
    gcongr with i _
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, ← Finset.sum_sub_distrib, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (abs_nonneg _)
    calc ∑ k : Fin N, ‖(w j k • tensorGain i (T j) (T k) - w k j • tensorLoss i (T j) (T k)) -
            (w' j k • tensorGain i (T' j) (T' k) - w' k j • tensorLoss i (T' j) (T' k))‖
        ≤ ∑ _k : Fin N, C * δ := by
          gcongr with k _
          have hterm : ∀ {a b : Fin N} (X X' : TensorSpace d),
              ‖X‖ ≤ (Fintype.card (TensorIdx d) : ℝ) ^ 2 * R ^ 3 →
              ‖X - X'‖ ≤ 3 * (Fintype.card (TensorIdx d) : ℝ) ^ 2 * R ^ 2 * δ →
              ‖w a b • X - w' a b • X'‖ ≤ (C / 2) * δ := fun {a b} X X' hX_bd hX_sub ↦ by
            have hsp : w a b • X - w' a b • X' = (w a b - w' a b) • X + w' a b • (X - X') := by
              rw [sub_smul, smul_sub]; abel
            calc ‖w a b • X - w' a b • X'‖
                ≤ ‖(w a b - w' a b) • X‖ + ‖w' a b • (X - X')‖ := hsp ▸ norm_add_le _ _
              _ ≤ (Lw * δ) * ((Fintype.card (TensorIdx d) : ℝ) ^ 2 * R ^ 3) +
                    W * (3 * (Fintype.card (TensorIdx d) : ℝ) ^ 2 * R ^ 2 * δ) := by
                  simp only [norm_smul]
                  exact add_le_add
                    (mul_le_mul (hdw a b) hX_bd (norm_nonneg _) (by positivity))
                    (mul_le_mul (hw' a b) hX_sub (norm_nonneg _) hW)
              _ = (C / 2) * δ := by dsimp only [C]; ring
          have hsw : (w j k • tensorGain i (T j) (T k) - w k j • tensorLoss i (T j) (T k)) -
                (w' j k • tensorGain i (T' j) (T' k) - w' k j • tensorLoss i (T' j) (T' k)) =
              (w j k • tensorGain i (T j) (T k) - w' j k • tensorGain i (T' j) (T' k)) -
                (w k j • tensorLoss i (T j) (T k) - w' k j • tensorLoss i (T' j) (T' k)) := by abel
          rw [hsw]; exact (norm_sub_le _ _).trans ((add_le_add
            (hterm _ _ (norm_tensorGain_and_loss_le i (hT j) (hT k)).1
              (norm_tensorGain_and_loss_sub_le i (hT j) (hT' j) (hT k) (hT' k) (hdT j) (hdT k)).1)
            (hterm _ _ (norm_tensorGain_and_loss_le i (hT j) (hT k)).2
              (norm_tensorGain_and_loss_sub_le i (hT j) (hT' j) (hT k) (hT' k) (hdT j) (hdT k)).2)
            ).trans (le_of_eq (by ring)))
      _ = ((N : ℝ) * C) * δ := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
  have hsplit : weightedLoheTensorRHS w K A T j - weightedLoheTensorRHS w' K A T' j =
      ((A j).apply (T j) - (A j).apply (T' j)) +
        ((∑ i : Fin d.length → Bool, ((K i / (N : ℝ) : ℝ)) •
            ∑ k : Fin N, (w j k • tensorGain i (T j) (T k) - w k j • tensorLoss i (T j) (T k))) -
          (∑ i : Fin d.length → Bool, ((K i / (N : ℝ) : ℝ)) •
            ∑ k : Fin N, (w' j k • tensorGain i (T' j) (T' k) -
              w' k j • tensorLoss i (T' j) (T' k)))) := by
    simp only [weightedLoheTensorRHS_def]; abel
  calc ‖weightedLoheTensorRHS w K A T j - weightedLoheTensorRHS w' K A T' j‖
      ≤ ‖(A j).apply (T j) - (A j).apply (T' j)‖ + ‖_ - _‖ := hsplit ▸ norm_add_le _ _
    _ ≤ ((cA : ℝ) + ∑ i : Fin d.length → Bool, |K i / (N : ℝ)| * ((N : ℝ) * C)) * δ := by
        linarith [hlin, hcoup]

/-- Time derivative of the squared norm `‖f s‖²` in any complex inner product space. -/
theorem hasDerivAt_norm_sq_complex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {f : ℝ → E} {f' : E} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ ‖f s‖ ^ 2) (2 * (⟪f t, f'⟫_ℂ).re) t := by
  have hre : HasDerivAt (fun s ↦ (⟪f s, f s⟫_ℂ).re) ((⟪f t, f'⟫_ℂ + ⟪f', f t⟫_ℂ).re) t := by
    simpa only [Function.comp_def, Complex.reCLM_apply] using
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hf.inner ℂ hf)
  refine (hre.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · dsimp only; rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
  · rw [Complex.add_re, ← inner_conj_symm (f t) f', Complex.conj_re]; ring

private lemma norm_le_half_on_Ici_tensorSystem {ι : Type*} [Fintype ι] {d : ι → List ℕ}
    (v : (∀ a : ι, TensorSpace (d a)) → (∀ a : ι, TensorSpace (d a)))
    (hv_orth : ∀ x a, (⟪x a, v x a⟫_ℂ).re = 0)
    (x₀ : ∀ a : ι, TensorSpace (d a)) {η : ℝ → ∀ a : ι, TensorSpace (d a)}
    (hη_cont : Continuous η) (hη0 : η 0 = x₀)
    (hη_deriv : ∀ t ≥ 0, ‖η t‖ ≤ ‖x₀‖ + 1 → HasDerivAt η (v (η t)) t) :
    ∀ t ≥ 0, ‖η t‖ ≤ ‖x₀‖ + 1 / 2 := by
  by_contra hnot; push Not at hnot; obtain ⟨tbad, htbad0, htbad⟩ := hnot
  let B : Set ℝ := {t : ℝ | 0 ≤ t ∧ ‖x₀‖ + 1 / 2 ≤ ‖η t‖}
  have hB_closed : IsClosed B := isClosed_Ici.inter (isClosed_le continuous_const hη_cont.norm)
  have hB_bdd : BddBelow B := ⟨0, fun _ ht ↦ ht.1⟩
  let t₁ : ℝ := sInf B
  have ht₁_mem : t₁ ∈ B := hB_closed.csInf_mem ⟨tbad, htbad0, htbad.le⟩ hB_bdd
  have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_mem.1 (Ne.symm fun h0 ↦ by
    have hge := ht₁_mem.2; rw [h0, hη0] at hge; linarith)
  have hbelow : ∀ s ∈ Ico 0 t₁, ‖η s‖ < ‖x₀‖ + 1 / 2 := fun s hs ↦ by
    by_contra hge; exact hs.2.not_ge (csInf_le hB_bdd ⟨hs.1, not_lt.1 hge⟩)
  have hIcc_le : ∀ s ∈ Icc 0 t₁, ‖η s‖ ≤ ‖x₀‖ + 1 := fun s hs ↦ by
    have hle : ‖η s‖ ≤ ‖x₀‖ + 1 / 2 := by
      have hev : ∀ᶠ r in 𝓝[<] t₁, ‖η r‖ ≤ ‖x₀‖ + 1 / 2 :=
        Filter.mem_of_superset (Ioo_mem_nhdsLT ht₁_pos) fun r hr ↦ (hbelow r ⟨hr.1.le, hr.2⟩).le
      rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · exact le_of_tendsto (hη_cont.norm.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hev
      · exact (hbelow s ⟨hs.1, hlt⟩).le
    linarith
  have hnorm_a : ∀ a, ‖η t₁ a‖ = ‖x₀ a‖ := fun a ↦ by
    let g : ℝ → ℝ := fun s ↦ (‖η s a‖ ^ 2 - ‖x₀ a‖ ^ 2) ^ 2
    have hcont : ContinuousOn g (Icc 0 t₁) :=
      (((((continuous_apply a).comp hη_cont).norm.pow 2).sub continuous_const).pow 2).continuousOn
    have hderiv : ∀ s ∈ Ioo 0 t₁, HasDerivAt g 0 s := fun s hs ↦ by
      have hd := (hasDerivAt_pi.1 (hη_deriv s hs.1.le (hIcc_le s (Ioo_subset_Icc_self hs)))) a
      have hsq := hasDerivAt_norm_sq_complex hd; rw [hv_orth, mul_zero] at hsq
      exact ((hsq.sub_const _).fun_pow 2).congr_deriv (by ring)
    have hzero := TauCeti.eq_zero_on_interval_of_deriv_le_mul hcont
      (fun s hs ↦ (hderiv s hs).differentiableAt) (by simp [g, hη0]) (fun _ _ ↦ sq_nonneg _)
      (fun s hs ↦ by rw [(hderiv s hs).deriv, zero_mul]) ⟨ht₁_mem.1, le_rfl⟩
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (sub_eq_zero.1 (sq_eq_zero_iff.1 hzero))
  have hle0 : ‖η t₁‖ ≤ ‖x₀‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg x₀)).2 fun a ↦ by
      rw [hnorm_a a]; exact norm_le_pi_norm x₀ a
  linarith [ht₁_mem.2]

private lemma existsUnique_tensorSystemODE {ι : Type*} [Fintype ι] {d : ι → List ℕ}
    (v : (∀ a : ι, TensorSpace (d a)) → (∀ a : ι, TensorSpace (d a)))
    (hv_zero : v 0 = 0)
    (hv_lip : ∀ R ≥ 0, ∃ L : ℝ≥0, LipschitzOnWith L v (Metric.closedBall 0 R))
    (hv_orth : ∀ x a, (⟪x a, v x a⟫_ℂ).re = 0)
    (x₀ : ∀ a : ι, TensorSpace (d a)) :
    ∃! x : ℝ → ∀ a : ι, TensorSpace (d a),
      (∀ a, x 0 a = x₀ a) ∧ ∀ t a, HasDerivAt (fun s ↦ x s a) (v (x t) a) t := by
  let S := ∀ a : ι, TensorSpace (d a)
  let R : ℝ := ‖x₀‖ + 1; have hR_pos : 0 < R := by positivity
  obtain ⟨L, hL⟩ := hv_lip R hR_pos.le
  let vCut : S → S := v ∘ TauCeti.centeredRadialRetraction 0 R
  have hvCut_eq : ∀ x : S, ‖x‖ ≤ R → vCut x = v x := fun x hx ↦ by
    dsimp [vCut]
    rw [TauCeti.centeredRadialRetraction_of_mem_closedBall (mem_closedBall_zero_iff.2 hx)]
  have hvCut_glip : LipschitzWith (L * 2) vCut := hL.comp_centeredRadialRetraction hR_pos.le
  have hvCut_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖vCut x‖ ≤ M := by
    refine ⟨(L : ℝ) * R, by positivity, fun x ↦ ?_⟩
    have hmem := TauCeti.centeredRadialRetraction_mem_closedBall (x₀ := (0 : S)) hR_pos.le x
    have hdist := hL.dist_le_mul _ hmem _ (mem_closedBall_self hR_pos.le)
    rw [dist_eq_norm, hv_zero, sub_zero, dist_zero_right] at hdist
    exact hdist.trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hmem) L.coe_nonneg)
  have hvCut_lip : ∀ x, ∃ r > 0, ∃ L' : ℝ≥0, LipschitzOnWith L' vCut (Metric.ball x r) :=
    fun x ↦ ⟨1, zero_lt_one, L * 2, hvCut_glip.lipschitzOnWith⟩
  let γ : ℝ → S := ODE.boundedLipschitzFlow vCut hvCut_lip hvCut_bdd x₀
  have hγ0 : γ 0 = x₀ := ODE.boundedLipschitzFlow_zero vCut hvCut_lip hvCut_bdd x₀
  have hγ_deriv : ∀ t, HasDerivAt γ (vCut (γ t)) t :=
    ODE.hasDerivAt_boundedLipschitzFlow vCut hvCut_lip hvCut_bdd x₀
  have hγ_cont : Continuous γ := continuous_iff_continuousAt.2 fun t ↦ (hγ_deriv t).continuousAt
  have hγ_fwd : ∀ t ≥ 0, ‖γ t‖ ≤ ‖x₀‖ + 1 / 2 :=
    norm_le_half_on_Ici_tensorSystem v hv_orth x₀ hγ_cont hγ0
      (fun t _ hle ↦ hvCut_eq (γ t) hle ▸ hγ_deriv t)
  have hγ_bwd : ∀ t ≥ 0, ‖γ (-t)‖ ≤ ‖x₀‖ + 1 / 2 :=
    norm_le_half_on_Ici_tensorSystem (-v) (fun x a ↦ by
      simp only [Pi.neg_apply, inner_neg_right, Complex.neg_re, hv_orth, neg_zero])
      x₀ (hγ_cont.comp continuous_neg) (by simp only [neg_zero, hγ0])
      (fun t _ hle ↦ by
        have hcomp : HasDerivAt (fun s ↦ γ (-s)) (-vCut (γ (-t))) t := by
          simpa only [Function.comp_def, neg_one_smul] using
            (hγ_deriv (-t)).scomp t (hasDerivAt_neg t)
        rwa [hvCut_eq (γ (-t)) hle] at hcomp)
  have hγ_le : ∀ t : ℝ, ‖γ t‖ ≤ R := fun t ↦ by
    rcases le_total 0 t with ht | ht
    · exact (hγ_fwd t ht).trans (by dsimp [R]; linarith)
    · have h := hγ_bwd (-t) (neg_nonneg.2 ht); rw [neg_neg] at h
      exact h.trans (by dsimp [R]; linarith)
  refine ⟨γ, ⟨fun a ↦ by simp [hγ0], fun t a ↦ ?_⟩, fun x' hx' ↦ ?_⟩
  · have hd := hγ_deriv t; rw [hvCut_eq (γ t) (hγ_le t)] at hd; exact (hasDerivAt_pi.1 hd) a
  · have hx'_norm : ∀ t a, ‖x' t a‖ = ‖x₀ a‖ := fun t a ↦ by
      have hd : ∀ s, HasDerivAt (fun r ↦ ‖x' r a‖ ^ 2) 0 s := fun s ↦ by
        have hs := hasDerivAt_norm_sq_complex (hx'.2 s a); rwa [hv_orth, mul_zero] at hs
      have hc := is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt)
        (fun s ↦ (hd s).deriv) t 0
      rw [hx'.1 a] at hc; exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hc
    have hx'_deriv : ∀ t, HasDerivAt x' (vCut (x' t)) t := fun t ↦ by
      have hle : ‖x' t‖ ≤ R := (pi_norm_le_iff_of_nonneg hR_pos.le).2 fun a ↦ by
        rw [hx'_norm t a]; exact (norm_le_pi_norm x₀ a).trans (by dsimp [R]; linarith)
      rw [hvCut_eq (x' t) hle]; exact hasDerivAt_pi.2 (hx'.2 t)
    have heq := ODE.eq_boundedLipschitzFlow vCut hvCut_lip hvCut_bdd hx'_deriv
    have h0 : x' 0 = x₀ := funext hx'.1; rwa [h0] at heq

private def conjTensorCLM (d : List ℕ) : TensorSpace d →L[ℝ] TensorSpace d :=
  LinearIsometry.toContinuousLinearMap
    { toFun := TensorSpace.conj, map_add' := TensorSpace.conj_add
      map_smul' := fun r T ↦ by ext α; simp [Complex.real_smul]
      norm_map' := TensorSpace.norm_conj }

private lemma conj_weightedLoheTensorRHS {N : ℕ} {d : List ℕ} (w : Fin N → Fin N → ℂ)
    (K : CouplingTensor d.length) {A : Fin N → NatFreqTensor d} (hA : ∀ j, (A j).IsRealFreq)
    (T : Fin N → TensorSpace d) (j : Fin N) :
    (weightedLoheTensorRHS w K A T j).conj =
      weightedLoheTensorRHS (fun a b ↦ star (w a b)) K A (fun k ↦ (T k).conj) j := by
  ext α; simp only [TensorSpace.conj_apply, weightedLoheTensorRHS_def, PiLp.add_apply,
    NatFreqTensor.apply_apply, Complex.star_def, map_add, map_sum, map_mul]
  congr 1
  · refine Finset.sum_congr rfl fun β _ ↦ ?_
    have hreal : (starRingEnd ℂ) ((A j).toMatrix α β) = (A j).toMatrix α β :=
      Complex.ext (by simp) (by simp [(hA j).im_eq_zero α β])
    rw [hreal]
  · simp only [WithLp.ofLp_sum, Finset.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [PiLp.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal,
      WithLp.ofLp_sum, Finset.sum_apply, map_sum]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [TensorSpace.conj_apply]

end WellPosednessInfra

/-! ### 3. Double Tensor Model and Theorem 4.1 (Section 4.2) -/

section DoubleTensorModel

/-- Vector field of the first component in the coupled double tensor model `\eqref{D-6}`:
`weightedLoheTensorRHS` with inner-product weights `w j k = ⟪T₂ j, T₂ k⟫_ℂ`. -/
def doubleTensorField₁ {N : ℕ} {d₁ d₂ : List ℕ} (K₁ : CouplingTensor d₁.length)
    (A₁ : Fin N → NatFreqTensor d₁) (T₁ : Fin N → TensorSpace d₁)
    (T₂ : Fin N → TensorSpace d₂) (j : Fin N) : TensorSpace d₁ :=
  weightedLoheTensorRHS (fun a b ↦ ⟪T₂ a, T₂ b⟫_ℂ) K₁ A₁ T₁ j

/-- Representation of `doubleTensorField₁` as `weightedLoheTensorRHS`. -/
theorem doubleTensorField₁_eq_weightedLoheTensorRHS {N : ℕ} {d₁ d₂ : List ℕ}
    (K₁ : CouplingTensor d₁.length) (A₁ : Fin N → NatFreqTensor d₁)
    (T₁ : Fin N → TensorSpace d₁) (T₂ : Fin N → TensorSpace d₂) (j : Fin N) :
    doubleTensorField₁ K₁ A₁ T₁ T₂ j =
      weightedLoheTensorRHS (fun a b ↦ ⟪T₂ a, T₂ b⟫_ℂ) K₁ A₁ T₁ j := rfl

/-- Explicit formula defining `doubleTensorField₁`. -/
theorem doubleTensorField₁_def {N : ℕ} {d₁ d₂ : List ℕ} (K₁ : CouplingTensor d₁.length)
    (A₁ : Fin N → NatFreqTensor d₁) (T₁ : Fin N → TensorSpace d₁)
    (T₂ : Fin N → TensorSpace d₂) (j : Fin N) :
    doubleTensorField₁ K₁ A₁ T₁ T₂ j = (A₁ j).apply (T₁ j) +
      ∑ j_ : Fin d₁.length → Bool, ((K₁ j_ / (N : ℝ) : ℝ)) • ∑ k : Fin N,
        (⟪T₂ j, T₂ k⟫_ℂ • tensorGain j_ (T₁ j) (T₁ k) -
          ⟪T₂ k, T₂ j⟫_ℂ • tensorLoss j_ (T₁ j) (T₁ k)) :=
  weightedLoheTensorRHS_def _ _ _ _ _

/-- Global Cauchy-problem solution predicate on `ℝ` for the double tensor ODE `\eqref{D-6}`. -/
def IsDoubleTensorODE {N : ℕ} {d₁ d₂ : List ℕ}
    (K₁ : CouplingTensor d₁.length) (K₂ : CouplingTensor d₂.length)
    (A₁ : Fin N → NatFreqTensor d₁) (A₂ : Fin N → NatFreqTensor d₂)
    (T₁₀ : Fin N → TensorSpace d₁) (T₂₀ : Fin N → TensorSpace d₂)
    (T₁ : ℝ → Fin N → TensorSpace d₁) (T₂ : ℝ → Fin N → TensorSpace d₂) : Prop :=
  (∀ j, T₁ 0 j = T₁₀ j) ∧ (∀ j, T₂ 0 j = T₂₀ j) ∧
  (∀ t j, HasDerivAt (fun s ↦ T₁ s j) (doubleTensorField₁ K₁ A₁ (T₁ t) (T₂ t) j) t) ∧
  (∀ t j, HasDerivAt (fun s ↦ T₂ s j) (doubleTensorField₁ K₂ A₂ (T₂ t) (T₁ t) j) t)

@[simp, grind =]
theorem isDoubleTensorODE_iff {N : ℕ} {d₁ d₂ : List ℕ}
    (K₁ : CouplingTensor d₁.length) (K₂ : CouplingTensor d₂.length)
    (A₁ : Fin N → NatFreqTensor d₁) (A₂ : Fin N → NatFreqTensor d₂)
    (T₁₀ : Fin N → TensorSpace d₁) (T₂₀ : Fin N → TensorSpace d₂)
    (T₁ : ℝ → Fin N → TensorSpace d₁) (T₂ : ℝ → Fin N → TensorSpace d₂) :
    IsDoubleTensorODE K₁ K₂ A₁ A₂ T₁₀ T₂₀ T₁ T₂ ↔
      (∀ j, T₁ 0 j = T₁₀ j) ∧ (∀ j, T₂ 0 j = T₂₀ j) ∧
      (∀ t j, HasDerivAt (fun s ↦ T₁ s j) (doubleTensorField₁ K₁ A₁ (T₁ t) (T₂ t) j) t) ∧
      (∀ t j, HasDerivAt (fun s ↦ T₂ s j) (doubleTensorField₁ K₂ A₂ (T₂ t) (T₁ t) j) t) :=
  Iff.rfl

/-- Global Cauchy-problem solution predicate on `ℝ` for the characteristic-symbol double tensor
model `\eqref{D-6}`. -/
def IsDoubleTensorSol {N : ℕ} (C₁ C₂ : CharSymbol N)
    (T₁ : ℝ → Fin N → TensorSpace C₁.size) (T₂ : ℝ → Fin N → TensorSpace C₂.size) : Prop :=
  IsDoubleTensorODE C₁.coupling C₂.coupling C₁.freq C₂.freq C₁.init C₂.init T₁ T₂

@[simp, grind =]
theorem isDoubleTensorSol_iff {N : ℕ} (C₁ C₂ : CharSymbol N)
    (T₁ : ℝ → Fin N → TensorSpace C₁.size) (T₂ : ℝ → Fin N → TensorSpace C₂.size) :
    IsDoubleTensorSol C₁ C₂ T₁ T₂ ↔
      IsDoubleTensorODE C₁.coupling C₂.coupling C₁.freq C₂.freq C₁.init C₂.init T₁ T₂ :=
  Iff.rfl

/-- Frobenius-norm conservation `‖T₁ t j‖ = ‖T₁₀ j‖ ∧ ‖T₂ t j‖ = ‖T₂₀ j‖` for `\eqref{D-6}`. -/
theorem IsDoubleTensorODE.norm_eq {N : ℕ} {d₁ d₂ : List ℕ}
    {K₁ : CouplingTensor d₁.length} {K₂ : CouplingTensor d₂.length}
    {A₁ : Fin N → NatFreqTensor d₁} {A₂ : Fin N → NatFreqTensor d₂}
    {T₁₀ : Fin N → TensorSpace d₁} {T₂₀ : Fin N → TensorSpace d₂}
    {T₁ : ℝ → Fin N → TensorSpace d₁} {T₂ : ℝ → Fin N → TensorSpace d₂}
    (hsol : IsDoubleTensorODE K₁ K₂ A₁ A₂ T₁₀ T₂₀ T₁ T₂) (t : ℝ) (j : Fin N) :
    ‖T₁ t j‖ = ‖T₁₀ j‖ ∧ ‖T₂ t j‖ = ‖T₂₀ j‖ := by
  have hconst : ∀ {da db : List ℕ} {K : CouplingTensor da.length} {A : Fin N → NatFreqTensor da}
      {X₀ : Fin N → TensorSpace da} {X : ℝ → Fin N → TensorSpace da}
      {Y : ℝ → Fin N → TensorSpace db},
      (∀ k, X 0 k = X₀ k) →
      (∀ s k, HasDerivAt (fun r ↦ X r k) (doubleTensorField₁ K A (X s) (Y s) k) s) →
      ‖X t j‖ = ‖X₀ j‖ := fun {da db K A X₀ X Y} h0 hd ↦ by
    have h0' : ∀ s, HasDerivAt (fun r ↦ ‖X r j‖ ^ 2) 0 s := fun s ↦ by
      have hs := hasDerivAt_norm_sq_complex (hd s j)
      have horth : (⟪X s j, doubleTensorField₁ K A (X s) (Y s) j⟫_ℂ).re = 0 :=
        re_inner_weightedLoheTensorRHS_self_eq_zero
          (fun a b ↦ (inner_conj_symm (Y s b) (Y s a)).symm) K A (X s) j
      rwa [horth, mul_zero] at hs
    have hc := is_const_of_deriv_eq_zero (fun s ↦ (h0' s).differentiableAt)
      (fun s ↦ (h0' s).deriv) t 0
    rw [h0 j] at hc; exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hc
  exact ⟨hconst hsol.1 hsol.2.2.1, hconst hsol.2.1 hsol.2.2.2⟩

/-- Unit Frobenius-norm invariance for characteristic-symbol double tensor solutions. -/
theorem IsDoubleTensorSol.norm_eq_one {N : ℕ} {C₁ C₂ : CharSymbol N}
    {T₁ : ℝ → Fin N → TensorSpace C₁.size} {T₂ : ℝ → Fin N → TensorSpace C₂.size}
    (hsol : IsDoubleTensorSol C₁ C₂ T₁ T₂) (t : ℝ) (j : Fin N) :
    ‖T₁ t j‖ = 1 ∧ ‖T₂ t j‖ = 1 :=
  ⟨(hsol.norm_eq t j).1.trans (C₁.init_norm j), (hsol.norm_eq t j).2.trans (C₂.init_norm j)⟩

private def tensorEntryCLM {d : List ℕ} (α : TensorIdx d) : TensorSpace d →L[ℝ] ℂ :=
  ({ toFun := fun T ↦ T α, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
    TensorSpace d →ₗ[ℝ] ℂ).toContinuousLinearMap

private def piToTensorCLM {d : List ℕ} : (TensorIdx d → ℂ) →L[ℝ] TensorSpace d :=
  ({ toFun := WithLp.toLp 2, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
    (TensorIdx d → ℂ) →ₗ[ℝ] TensorSpace d).toContinuousLinearMap

/-- Product rule for `TensorSpace.tensorProd` along `ℝ`-differentiable curves. -/
theorem hasDerivAt_tensorProd {d₁ d₂ : List ℕ}
    {f₁ : ℝ → TensorSpace d₁} {f₂ : ℝ → TensorSpace d₂}
    {f₁' : TensorSpace d₁} {f₂' : TensorSpace d₂} {t : ℝ}
    (hf₁ : HasDerivAt f₁ f₁' t) (hf₂ : HasDerivAt f₂ f₂' t) :
    HasDerivAt (fun s ↦ TensorSpace.tensorProd (f₁ s) (f₂ s))
      (TensorSpace.tensorProd f₁' (f₂ t) + TensorSpace.tensorProd (f₁ t) f₂') t := by
  have hent : ∀ γ : TensorIdx (d₁ ++ d₂),
      HasDerivAt (fun s ↦ TensorSpace.tensorProd (f₁ s) (f₂ s) γ)
        ((TensorSpace.tensorProd f₁' (f₂ t) + TensorSpace.tensorProd (f₁ t) f₂') γ) t := by
    intro γ; let p := (TensorIdx.appendEquiv d₁ d₂).symm γ
    have h1 := (tensorEntryCLM p.1).hasFDerivAt.comp_hasDerivAt t hf₁
    have h2 := (tensorEntryCLM p.2).hasFDerivAt.comp_hasDerivAt t hf₂
    exact (h1.mul h2).congr_deriv (by dsimp [tensorEntryCLM, PiLp.add_apply]; rfl)
  exact piToTensorCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.2 hent)

/-- Forward fusion theorem: any solution `(T₁, T₂)` of `\eqref{D-6}` produces a tensor-product
solution `T t j := TensorSpace.tensorProd (T₁ t j) (T₂ t j)` of `\eqref{D-18}`. -/
theorem doubleTensor_to_loheTensor {N : ℕ} {d₁ d₂ : List ℕ}
    {K₁ : CouplingTensor d₁.length} {K₂ : CouplingTensor d₂.length}
    {A₁ : Fin N → NatFreqTensor d₁} {A₂ : Fin N → NatFreqTensor d₂}
    {T₁₀ : Fin N → TensorSpace d₁} {T₂₀ : Fin N → TensorSpace d₂}
    {T₁ : ℝ → Fin N → TensorSpace d₁} {T₂ : ℝ → Fin N → TensorSpace d₂}
    (hsol : IsDoubleTensorODE K₁ K₂ A₁ A₂ T₁₀ T₂₀ T₁ T₂) :
    IsLoheTensorODE
      (CouplingTensor.cast (@List.length_append _ d₁ d₂).symm (fuseCoupling K₁ K₂))
      (fun j ↦ NatFreqTensor.fuseFreq (A₁ j) (A₂ j))
      (fun j ↦ TensorSpace.tensorProd (T₁₀ j) (T₂₀ j))
      (fun t j ↦ TensorSpace.tensorProd (T₁ t j) (T₂ t j)) := by
  refine ⟨fun j ↦ by simp [hsol.1 j, hsol.2.1 j], fun t j ↦ ?_⟩
  have hd := hasDerivAt_tensorProd (hsol.2.2.1 t j) (hsol.2.2.2 t j)
  have hrhs := weightedLoheTensorRHS_tensorProd (fun _ _ ↦ 1) K₁ K₂ A₁ A₂ (T₁ t) (T₂ t) j
  simp only [one_mul, weightedLoheTensorRHS_ones] at hrhs
  rw [← doubleTensorField₁_eq_weightedLoheTensorRHS,
    ← doubleTensorField₁_eq_weightedLoheTensorRHS] at hrhs
  rwa [hrhs] at hd

end DoubleTensorModel

/-! ### 4. Multiple Tensor Model, Theorem 5.1, and Permutation Corollary (Section 5.2) -/

section MultipleTensorModel

/-- Concatenated dimension list `d_0 ++ ... ++ d_{n-1}` (`\eqref{E-8}`). -/
def tensorListSize : {n : ℕ} → (Fin n → List ℕ) → List ℕ
  | 0, _ => []
  | _ + 1, d => d 0 ++ tensorListSize (Fin.tail d)

@[simp] theorem tensorListSize_zero (d : Fin 0 → List ℕ) : tensorListSize d = [] := rfl
@[simp] theorem tensorListSize_succ {n : ℕ} (d : Fin (n + 1) → List ℕ) :
    tensorListSize d = d 0 ++ tensorListSize (Fin.tail d) := rfl

/-- `n`-fold tensor product `⨂_{ℓ=0}^{n-1} T_ℓ` (`\eqref{E-9}`). -/
def tensorProdFin : ∀ {n : ℕ} {d : Fin n → List ℕ},
    (∀ ℓ, TensorSpace (d ℓ)) → TensorSpace (tensorListSize d)
  | 0, _, _ => TensorSpace.tensorOne
  | _ + 1, _, T => TensorSpace.tensorProd (T 0) (tensorProdFin (Fin.tail T))

@[simp] theorem tensorProdFin_zero {d : Fin 0 → List ℕ} (T : ∀ ℓ, TensorSpace (d ℓ)) :
    tensorProdFin T = TensorSpace.tensorOne := rfl
@[simp] theorem tensorProdFin_succ {n : ℕ} {d : Fin (n + 1) → List ℕ}
    (T : ∀ ℓ, TensorSpace (d ℓ)) :
    tensorProdFin T = TensorSpace.tensorProd (T 0) (tensorProdFin (Fin.tail T)) := rfl

/-- Inner product of `n`-fold tensor products factors as the product of factor inner products. -/
theorem inner_tensorProdFin {n : ℕ} {d : Fin n → List ℕ} (T S : ∀ ℓ, TensorSpace (d ℓ)) :
    ⟪tensorProdFin T, tensorProdFin S⟫_ℂ = ∏ ℓ : Fin n, ⟪T ℓ, S ℓ⟫_ℂ := by
  induction n with
  | zero =>
    change ⟪TensorSpace.tensorOne, TensorSpace.tensorOne⟫_ℂ = 1
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ) TensorSpace.tensorOne, TensorSpace.norm_tensorOne]
    norm_num
  | succ n ih =>
    change ⟪TensorSpace.tensorProd (T 0) (tensorProdFin (Fin.tail T)),
      TensorSpace.tensorProd (S 0) (tensorProdFin (Fin.tail S))⟫_ℂ = _
    rw [TensorSpace.inner_tensorProd, ih, Fin.prod_univ_succ]; rfl

/-- Frobenius norm of an `n`-fold tensor product equals the product of factor norms. -/
theorem norm_tensorProdFin {n : ℕ} {d : Fin n → List ℕ} (T : ∀ ℓ, TensorSpace (d ℓ)) :
    ‖tensorProdFin T‖ = ∏ ℓ : Fin n, ‖T ℓ‖ := by
  induction n with
  | zero => exact TensorSpace.norm_tensorOne
  | succ n ih =>
    change ‖TensorSpace.tensorProd (T 0) (tensorProdFin (Fin.tail T))‖ = _
    rw [TensorSpace.norm_tensorProd, ih, Fin.prod_univ_succ]; rfl

/-- `n`-fold fused natural frequency tensor `⋆_F_{ℓ=0}^{n-1} A_ℓ` (`\eqref{E-9}`). -/
def fuseFreqFin : ∀ {n : ℕ} {d : Fin n → List ℕ},
    (∀ ℓ, NatFreqTensor (d ℓ)) → NatFreqTensor (tensorListSize d)
  | 0, _, _ => 0
  | _ + 1, _, A => NatFreqTensor.fuseFreq (A 0) (fuseFreqFin (Fin.tail A))

@[simp] theorem fuseFreqFin_zero {d : Fin 0 → List ℕ} (A : ∀ ℓ, NatFreqTensor (d ℓ)) :
    fuseFreqFin A = 0 := rfl
@[simp] theorem fuseFreqFin_succ {n : ℕ} {d : Fin (n + 1) → List ℕ}
    (A : ∀ ℓ, NatFreqTensor (d ℓ)) :
    fuseFreqFin A = NatFreqTensor.fuseFreq (A 0) (fuseFreqFin (Fin.tail A)) := rfl

/-- `n`-fold fused coupling tensor `⋆_c_{ℓ=0}^{n-1} K_ℓ` (`\eqref{E-9}`). -/
def fuseCouplingFin : ∀ {n : ℕ} {d : Fin n → List ℕ},
    (∀ ℓ, CouplingTensor (d ℓ).length) → CouplingTensor (tensorListSize d).length
  | 0, _, _ => 0
  | _ + 1, d, K =>
    CouplingTensor.cast (@List.length_append _ (d 0) (tensorListSize (Fin.tail d))).symm
      (fuseCoupling (K 0) (fuseCouplingFin (Fin.tail K)))

@[simp] theorem fuseCouplingFin_zero {d : Fin 0 → List ℕ}
    (K : ∀ ℓ, CouplingTensor (d ℓ).length) : fuseCouplingFin K = 0 := rfl
@[simp] theorem fuseCouplingFin_succ {n : ℕ} {d : Fin (n + 1) → List ℕ}
    (K : ∀ ℓ, CouplingTensor (d ℓ).length) :
    fuseCouplingFin K =
      CouplingTensor.cast (@List.length_append _ (d 0) (tensorListSize (Fin.tail d))).symm
        (fuseCoupling (K 0) (fuseCouplingFin (Fin.tail K))) := rfl

/-- Explicit `n`-fold fused characteristic symbol `⋆_{ℓ=0}^{n-1} C_ℓ` (`\eqref{E-9}`). -/
def fuseCharSymbolFin {N n : ℕ} (C : Fin n → CharSymbol N) : CharSymbol N where
  size := tensorListSize (fun ℓ ↦ (C ℓ).size)
  coupling := fuseCouplingFin (fun ℓ ↦ (C ℓ).coupling)
  freq j := fuseFreqFin (fun ℓ ↦ (C ℓ).freq j)
  init j := tensorProdFin (fun ℓ ↦ (C ℓ).init j)
  init_norm j := by simp [norm_tensorProdFin, CharSymbol.init_norm]

/-- Identity `(List.ofFn C).prod = fuseCharSymbolFin C` in `CharSymbol N` (`\eqref{E-9}`). -/
theorem charSymbol_listProd_eq_fuseCharSymbolFin {N n : ℕ} (C : Fin n → CharSymbol N) :
    (List.ofFn C).prod = fuseCharSymbolFin C := by
  induction n with
  | zero =>
    rw [List.ofFn_zero, List.prod_nil]
    have hs0 : (1 : CharSymbol N).size = (fuseCharSymbolFin C).size := CharSymbol.size_one N
    refine CharSymbol.ext hs0 ?_ (fun j ↦ ?_) (fun j ↦ ?_)
    · ext i; rw [CouplingTensor.cast_apply, CharSymbol.coupling_one]; rfl
    · rw [CharSymbol.freq_one, map_zero]; rfl
    · ext α; rw [TensorSpace.cast_apply, CharSymbol.init_one]
      exact congrArg TensorSpace.tensorOne.ofLp
        (TensorIdx.nilEquiv.injective (Subsingleton.elim _ _))
  | succ n ih =>
    have hcons : (List.ofFn C).prod = C 0 * (List.ofFn (Fin.tail C)).prod := by
      rw [List.ofFn_succ, List.prod_cons]; rfl
    rw [hcons, ih (Fin.tail C)]
    have hsize : (C 0 * fuseCharSymbolFin (Fin.tail C)).size = (fuseCharSymbolFin C).size :=
      CharSymbol.size_mul (C 0) (fuseCharSymbolFin (Fin.tail C))
    have hidx : ∀ γ : TensorIdx (fuseCharSymbolFin C).size,
        TensorIdx.cast hsize.symm γ = γ := fun _ ↦ TensorIdx.ext rfl
    refine CharSymbol.ext hsize ?_ (fun j ↦ ?_) (fun j ↦ ?_)
    · ext i; rw [CouplingTensor.cast_apply, CharSymbol.coupling_mul]
      exact congrArg _ (funext fun a ↦ congrArg i (Fin.ext rfl))
    · ext α β; rw [NatFreqTensor.cast_toMatrix, CharSymbol.freq_mul, hidx α, hidx β]; rfl
    · ext α; rw [TensorSpace.cast_apply, CharSymbol.init_mul, hidx α]; rfl

/-- Dimension list of an `n`-fold characteristic-symbol product `(List.ofFn C).prod`. -/
theorem charSymbol_listProd_size {N n : ℕ} (C : Fin n → CharSymbol N) :
    (List.ofFn C).prod.size = tensorListSize (fun ℓ ↦ (C ℓ).size) :=
  congrArg CharSymbol.size (charSymbol_listProd_eq_fuseCharSymbolFin C)

private lemma cast_eq_of_charSymbol_eq {N : ℕ} {P Q : CharSymbol N} (h : P = Q)
    (hs : P.size = Q.size) :
    CouplingTensor.cast (congrArg List.length hs) P.coupling = Q.coupling ∧
    (∀ j, NatFreqTensor.cast hs (P.freq j) = Q.freq j) ∧
    (∀ j, TensorSpace.cast hs (P.init j) = Q.init j) ∧
    (∀ U : ℝ → Fin N → TensorSpace Q.size,
      IsLoheTensorSol Q U → IsLoheTensorSol P (fun t j ↦ TensorSpace.cast hs.symm (U t j))) := by
  subst h; obtain rfl : hs = rfl := Subsingleton.elim _ _
  exact ⟨rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ hU ↦ by simpa using hU⟩

/-- Coupling tensor of `(List.ofFn C).prod` equals `fuseCouplingFin`. -/
theorem charSymbol_listProd_coupling {N n : ℕ} (C : Fin n → CharSymbol N) :
    CouplingTensor.cast (congrArg List.length (charSymbol_listProd_size C))
      (List.ofFn C).prod.coupling = fuseCouplingFin (fun ℓ ↦ (C ℓ).coupling) :=
  (cast_eq_of_charSymbol_eq (charSymbol_listProd_eq_fuseCharSymbolFin C)
    (charSymbol_listProd_size C)).1

/-- Natural frequency tensor of `(List.ofFn C).prod` equals `fuseFreqFin`. -/
theorem charSymbol_listProd_freq {N n : ℕ} (C : Fin n → CharSymbol N) (j : Fin N) :
    NatFreqTensor.cast (charSymbol_listProd_size C) ((List.ofFn C).prod.freq j) =
      fuseFreqFin (fun ℓ ↦ (C ℓ).freq j) :=
  (cast_eq_of_charSymbol_eq (charSymbol_listProd_eq_fuseCharSymbolFin C)
    (charSymbol_listProd_size C)).2.1 j

/-- Initial state of `(List.ofFn C).prod` equals `tensorProdFin`. -/
theorem charSymbol_listProd_init {N n : ℕ} (C : Fin n → CharSymbol N) (j : Fin N) :
    TensorSpace.cast (charSymbol_listProd_size C) ((List.ofFn C).prod.init j) =
      tensorProdFin (fun ℓ ↦ (C ℓ).init j) :=
  (cast_eq_of_charSymbol_eq (charSymbol_listProd_eq_fuseCharSymbolFin C)
    (charSymbol_listProd_size C)).2.2.1 j

/-- Vector field of the `ℓ`-th factor in the `n`-fold multiple tensor ODE `\eqref{E-10}`. -/
def multiTensorField {N n : ℕ} {d : Fin n → List ℕ}
    (K : ∀ ℓ, CouplingTensor (d ℓ).length) (A : ∀ ℓ, Fin N → NatFreqTensor (d ℓ))
    (T : ∀ ℓ, Fin N → TensorSpace (d ℓ)) (ℓ : Fin n) (j : Fin N) : TensorSpace (d ℓ) :=
  weightedLoheTensorRHS (fun a b ↦ ∏ p ∈ Finset.univ.erase ℓ, ⟪T p a, T p b⟫_ℂ) (K ℓ) (A ℓ) (T ℓ) j

/-- Representation of `multiTensorField` as `weightedLoheTensorRHS`. -/
theorem multiTensorField_eq_weightedLoheTensorRHS {N n : ℕ} {d : Fin n → List ℕ}
    (K : ∀ ℓ, CouplingTensor (d ℓ).length) (A : ∀ ℓ, Fin N → NatFreqTensor (d ℓ))
    (T : ∀ ℓ, Fin N → TensorSpace (d ℓ)) (ℓ : Fin n) (j : Fin N) :
    multiTensorField K A T ℓ j =
      weightedLoheTensorRHS (fun a b ↦ ∏ p ∈ Finset.univ.erase ℓ, ⟪T p a, T p b⟫_ℂ)
        (K ℓ) (A ℓ) (T ℓ) j := rfl

/-- Explicit formula defining `multiTensorField` (`\eqref{E-10}`). -/
theorem multiTensorField_def {N n : ℕ} {d : Fin n → List ℕ}
    (K : ∀ ℓ, CouplingTensor (d ℓ).length) (A : ∀ ℓ, Fin N → NatFreqTensor (d ℓ))
    (T : ∀ ℓ, Fin N → TensorSpace (d ℓ)) (ℓ : Fin n) (j : Fin N) :
    multiTensorField K A T ℓ j = (A ℓ j).apply (T ℓ j) +
      ∑ j_ : Fin (d ℓ).length → Bool, ((K ℓ j_ / (N : ℝ) : ℝ)) • ∑ k : Fin N,
        ((∏ p ∈ Finset.univ.erase ℓ, ⟪T p j, T p k⟫_ℂ) • tensorGain j_ (T ℓ j) (T ℓ k) -
          (∏ p ∈ Finset.univ.erase ℓ, ⟪T p k, T p j⟫_ℂ) • tensorLoss j_ (T ℓ j) (T ℓ k)) :=
  weightedLoheTensorRHS_def _ _ _ _ _

/-- Global Cauchy-problem solution predicate on `ℝ` for the `n`-fold multiple tensor ODE
`\eqref{E-10}`. -/
def IsMultiTensorODE {N n : ℕ} {d : Fin n → List ℕ}
    (K : ∀ ℓ, CouplingTensor (d ℓ).length) (A : ∀ ℓ, Fin N → NatFreqTensor (d ℓ))
    (T₀ : ∀ ℓ, Fin N → TensorSpace (d ℓ)) (T : ∀ ℓ, ℝ → Fin N → TensorSpace (d ℓ)) : Prop :=
  (∀ ℓ j, T ℓ 0 j = T₀ ℓ j) ∧
  (∀ ℓ t j, HasDerivAt (fun s ↦ T ℓ s j) (multiTensorField K A (fun p ↦ T p t) ℓ j) t)

@[simp, grind =]
theorem isMultiTensorODE_iff {N n : ℕ} {d : Fin n → List ℕ}
    (K : ∀ ℓ, CouplingTensor (d ℓ).length) (A : ∀ ℓ, Fin N → NatFreqTensor (d ℓ))
    (T₀ : ∀ ℓ, Fin N → TensorSpace (d ℓ)) (T : ∀ ℓ, ℝ → Fin N → TensorSpace (d ℓ)) :
    IsMultiTensorODE K A T₀ T ↔ (∀ ℓ j, T ℓ 0 j = T₀ ℓ j) ∧
      (∀ ℓ t j, HasDerivAt (fun s ↦ T ℓ s j) (multiTensorField K A (fun p ↦ T p t) ℓ j) t) :=
  Iff.rfl

/-- Global Cauchy-problem solution predicate on `ℝ` for the characteristic-symbol multiple tensor
model `\eqref{E-10}`. -/
def IsMultiTensorSol {N n : ℕ} (C : Fin n → CharSymbol N)
    (T : ∀ ℓ, ℝ → Fin N → TensorSpace (C ℓ).size) : Prop :=
  IsMultiTensorODE (fun ℓ ↦ (C ℓ).coupling) (fun ℓ ↦ (C ℓ).freq) (fun ℓ ↦ (C ℓ).init) T

@[simp, grind =]
theorem isMultiTensorSol_iff {N n : ℕ} (C : Fin n → CharSymbol N)
    (T : ∀ ℓ, ℝ → Fin N → TensorSpace (C ℓ).size) :
    IsMultiTensorSol C T ↔ IsMultiTensorODE (fun ℓ ↦ (C ℓ).coupling)
      (fun ℓ ↦ (C ℓ).freq) (fun ℓ ↦ (C ℓ).init) T := Iff.rfl

/-- Frobenius-norm conservation `‖T ℓ t j‖ = ‖T₀ ℓ j‖` for `\eqref{E-10}`. -/
theorem IsMultiTensorODE.norm_eq {N n : ℕ} {d : Fin n → List ℕ}
    {K : ∀ ℓ, CouplingTensor (d ℓ).length} {A : ∀ ℓ, Fin N → NatFreqTensor (d ℓ)}
    {T₀ : ∀ ℓ, Fin N → TensorSpace (d ℓ)} {T : ∀ ℓ, ℝ → Fin N → TensorSpace (d ℓ)}
    (hsol : IsMultiTensorODE K A T₀ T) (ℓ : Fin n) (t : ℝ) (j : Fin N) : ‖T ℓ t j‖ = ‖T₀ ℓ j‖ := by
  have h0' : ∀ s, HasDerivAt (fun r ↦ ‖T ℓ r j‖ ^ 2) 0 s := fun s ↦ by
    have hs := hasDerivAt_norm_sq_complex (hsol.2 ℓ s j)
    have horth : (⟪T ℓ s j, multiTensorField K A (fun p ↦ T p s) ℓ j⟫_ℂ).re = 0 := by
      rw [multiTensorField_eq_weightedLoheTensorRHS]
      exact re_inner_weightedLoheTensorRHS_self_eq_zero (fun a b ↦ by
        simp only [Complex.star_def, map_prod]; exact Finset.prod_congr rfl fun p _ ↦
          (inner_conj_symm (T p s b) (T p s a)).symm) (K ℓ) (A ℓ) (T ℓ s) j
    rwa [horth, mul_zero] at hs
  have hc := is_const_of_deriv_eq_zero (fun s ↦ (h0' s).differentiableAt)
    (fun s ↦ (h0' s).deriv) t 0
  rw [hsol.1 ℓ j] at hc; exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hc

/-- Unit Frobenius-norm invariance for characteristic-symbol multiple tensor solutions. -/
theorem IsMultiTensorSol.norm_eq_one {N n : ℕ} {C : Fin n → CharSymbol N}
    {T : ∀ ℓ, ℝ → Fin N → TensorSpace (C ℓ).size}
    (hsol : IsMultiTensorSol C T) (ℓ : Fin n) (t : ℝ) (j : Fin N) : ‖T ℓ t j‖ = 1 :=
  (hsol.norm_eq ℓ t j).trans ((C ℓ).init_norm j)

private lemma finset_prod_inner_sub_le {ι : Type*} (s : Finset ι)
    {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 ≤ δ) (f g : ι → ℂ)
    (hf : ∀ p ∈ s, ‖f p‖ ≤ R ^ 2) (hg : ∀ p ∈ s, ‖g p‖ ≤ R ^ 2)
    (hfg : ∀ p ∈ s, ‖f p - g p‖ ≤ 2 * R * δ) :
    ‖∏ p ∈ s, f p‖ ≤ (R ^ 2) ^ s.card ∧
      ‖∏ p ∈ s, f p - ∏ p ∈ s, g p‖ ≤ s.card * (2 * R * (R ^ 2) ^ (s.card - 1)) * δ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    obtain ⟨hfp, hdiff⟩ := ih (fun p hp ↦ hf p (Finset.mem_insert_of_mem hp))
      (fun p hp ↦ hg p (Finset.mem_insert_of_mem hp))
      (fun p hp ↦ hfg p (Finset.mem_insert_of_mem hp))
    have hgp : ‖∏ p ∈ s, g p‖ ≤ (R ^ 2) ^ s.card := by
      rw [norm_prod]
      calc ∏ p ∈ s, ‖g p‖ ≤ ∏ _p ∈ s, R ^ 2 := by
            gcongr with p hp; exact hg p (Finset.mem_insert_of_mem hp)
        _ = (R ^ 2) ^ s.card := by simp
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    refine ⟨(norm_mul_le _ _).trans ((mul_le_mul (hf a (Finset.mem_insert_self a s)) hfp
        (norm_nonneg _) (sq_nonneg R)).trans (by rw [← pow_succ'])), ?_⟩
    have hsp : f a * ∏ p ∈ s, f p - g a * ∏ p ∈ s, g p =
        (f a - g a) * ∏ p ∈ s, f p + g a * (∏ p ∈ s, f p - ∏ p ∈ s, g p) := by ring
    calc ‖f a * ∏ p ∈ s, f p - g a * ∏ p ∈ s, g p‖
        ≤ ‖f a - g a‖ * ‖∏ p ∈ s, f p‖ + ‖g a‖ * ‖∏ p ∈ s, f p - ∏ p ∈ s, g p‖ :=
          hsp ▸ (norm_add_le _ _).trans (by simp only [norm_mul, le_rfl])
      _ ≤ (2 * R * δ) * (R ^ 2) ^ s.card +
            R ^ 2 * (s.card * (2 * R * (R ^ 2) ^ (s.card - 1)) * δ) :=
          add_le_add (mul_le_mul (hfg a (Finset.mem_insert_self a s)) hfp (norm_nonneg _)
              (by positivity))
            (mul_le_mul (hg a (Finset.mem_insert_self a s)) hdiff (norm_nonneg _) (sq_nonneg R))
      _ = ((s.card + 1 : ℕ) : ℝ) * (2 * R * (R ^ 2) ^ s.card) * δ := by
          cases hc : s.card with
          | zero => simp
          | succ m => push_cast; rw [pow_succ (R ^ 2) m]; ring

/-- Global existence and uniqueness on `ℝ` for the `n`-fold multiple tensor ODE `\eqref{E-10}`. -/
theorem existsUnique_multiTensorODE {N n : ℕ} {d : Fin n → List ℕ}
    (K : ∀ ℓ, CouplingTensor (d ℓ).length) (A : ∀ ℓ, Fin N → NatFreqTensor (d ℓ))
    (T₀ : ∀ ℓ, Fin N → TensorSpace (d ℓ)) :
    ∃! T : ∀ ℓ, ℝ → Fin N → TensorSpace (d ℓ), IsMultiTensorODE K A T₀ T := by
  let ι := Fin n × Fin N
  let v : (∀ a : ι, TensorSpace (d a.1)) → (∀ a : ι, TensorSpace (d a.1)) := fun x a ↦
    multiTensorField K A (fun p k ↦ x (p, k)) a.1 a.2
  have hv_zero : v 0 = 0 := funext fun a ↦
    congrFun (weightedLoheTensorRHS_zero _ (K a.1) (A a.1)) a.2
  have hv_orth : ∀ x a, (⟪x a, v x a⟫_ℂ).re = 0 := fun x a ↦
    re_inner_weightedLoheTensorRHS_self_eq_zero (fun b c ↦ by
      simp only [Complex.star_def, map_prod]; exact Finset.prod_congr rfl fun p _ ↦
        (inner_conj_symm (x (p, c)) (x (p, b))).symm) (K a.1) (A a.1) (fun k ↦ x (a.1, k)) a.2
  have hv_lip : ∀ R ≥ 0, ∃ L : ℝ≥0, LipschitzOnWith L v (Metric.closedBall 0 R) := by
    intro R hR
    let W : ℝ := (R ^ 2) ^ (n - 1)
    let Lw : ℝ := (n - 1 : ℕ) * (2 * R * (R ^ 2) ^ (n - 1 - 1))
    let Lℓ : Fin n → ℝ := fun ℓ ↦ ((Finset.univ.sup fun k ↦
        ‖((A ℓ k).toContinuousLinearMap.restrictScalars ℝ :
          TensorSpace (d ℓ) →L[ℝ] TensorSpace (d ℓ))‖₊ : ℝ≥0) : ℝ) +
      ∑ i : Fin (d ℓ).length → Bool, |K ℓ i / (N : ℝ)| * ((N : ℝ) *
        (2 * (Lw * (Fintype.card (TensorIdx (d ℓ)) : ℝ) ^ 2 * R ^ 3 +
          W * (3 * (Fintype.card (TensorIdx (d ℓ)) : ℝ) ^ 2 * R ^ 2))))
    let L : ℝ≥0 := Finset.univ.sup fun ℓ ↦ ⟨Lℓ ℓ, by dsimp [Lℓ]; positivity⟩
    refine ⟨L, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
    rw [mem_closedBall_zero_iff] at hx hy; rw [dist_eq_norm]
    have hx_bd : ∀ a, ‖x a‖ ≤ R := fun a ↦ (norm_le_pi_norm x a).trans hx
    have hy_bd : ∀ a, ‖y a‖ ≤ R := fun a ↦ (norm_le_pi_norm y a).trans hy
    have hd_bd : ∀ a, ‖x a - y a‖ ≤ dist x y := fun a ↦
      dist_eq_norm x y ▸ norm_le_pi_norm (x - y) a
    have hin : ∀ (p : Fin n) (a b : Fin N),
        ‖⟪x (p, a), x (p, b)⟫_ℂ‖ ≤ R ^ 2 ∧ ‖⟪y (p, a), y (p, b)⟫_ℂ‖ ≤ R ^ 2 ∧
          ‖⟪x (p, a), x (p, b)⟫_ℂ - ⟪y (p, a), y (p, b)⟫_ℂ‖ ≤ 2 * R * dist x y := by
      intro p a b
      refine ⟨(norm_inner_le_norm _ _).trans ((mul_le_mul (hx_bd _) (hx_bd _)
          (norm_nonneg _) hR).trans (by ring_nf; rfl)),
        (norm_inner_le_norm _ _).trans ((mul_le_mul (hy_bd _) (hy_bd _)
          (norm_nonneg _) hR).trans (by ring_nf; rfl)), ?_⟩
      have hsp : ⟪x (p, a), x (p, b)⟫_ℂ - ⟪y (p, a), y (p, b)⟫_ℂ =
          ⟪x (p, a) - y (p, a), x (p, b)⟫_ℂ + ⟪y (p, a), x (p, b) - y (p, b)⟫_ℂ := by
        rw [inner_sub_left, inner_sub_right]; ring_nf
      calc ‖⟪x (p, a), x (p, b)⟫_ℂ - ⟪y (p, a), y (p, b)⟫_ℂ‖
          ≤ ‖⟪x (p, a) - y (p, a), x (p, b)⟫_ℂ‖ + ‖⟪y (p, a), x (p, b) - y (p, b)⟫_ℂ‖ :=
            hsp ▸ norm_add_le _ _
        _ ≤ dist x y * R + R * dist x y := add_le_add
            ((norm_inner_le_norm _ _).trans (mul_le_mul (hd_bd _) (hx_bd _) (norm_nonneg _)
              dist_nonneg))
            ((norm_inner_le_norm _ _).trans (mul_le_mul (hy_bd _) (hd_bd _) (norm_nonneg _) hR))
        _ = 2 * R * dist x y := by ring
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg L.coe_nonneg dist_nonneg)).2 fun ⟨ℓ, j⟩ ↦ ?_
    have hcard : (Finset.univ.erase ℓ).card = n - 1 := by simp
    have hw_bd := fun a b ↦ finset_prod_inner_sub_le (Finset.univ.erase ℓ) hR dist_nonneg
      (fun p ↦ ⟪x (p, a), x (p, b)⟫_ℂ) (fun p ↦ ⟪y (p, a), y (p, b)⟫_ℂ)
      (fun p _ ↦ (hin p a b).1) (fun p _ ↦ (hin p a b).2.1) (fun p _ ↦ (hin p a b).2.2)
    have hw'_bd : ∀ a b, ‖∏ p ∈ Finset.univ.erase ℓ, ⟪y (p, a), y (p, b)⟫_ℂ‖ ≤ W := fun a b ↦ by
      dsimp only [W]; rw [← hcard, norm_prod]
      calc ∏ p ∈ Finset.univ.erase ℓ, ‖⟪y (p, a), y (p, b)⟫_ℂ‖
          ≤ ∏ _p ∈ Finset.univ.erase ℓ, R ^ 2 := by gcongr with p _; exact (hin p a b).2.1
        _ = (R ^ 2) ^ (Finset.univ.erase ℓ).card := by simp
    calc ‖v x (ℓ, j) - v y (ℓ, j)‖
        ≤ Lℓ ℓ * dist x y := norm_weightedLoheTensorRHS_sub_le (K ℓ) (A ℓ) (by positivity)
          (by positivity)
          hw'_bd (fun a b ↦ by dsimp only [Lw]; rw [← hcard]; exact (hw_bd a b).2)
          (fun k ↦ hx_bd (ℓ, k)) (fun k ↦ hy_bd (ℓ, k)) (fun k ↦ hd_bd (ℓ, k)) j
      _ ≤ (L : ℝ) * dist x y := mul_le_mul_of_nonneg_right
          (NNReal.coe_le_coe.2 (Finset.le_sup
            (f := fun p ↦ (⟨Lℓ p, by dsimp [Lℓ]; positivity⟩ : ℝ≥0)) (Finset.mem_univ ℓ)))
          dist_nonneg
  obtain ⟨γ, hγ, huniq⟩ := existsUnique_tensorSystemODE v hv_zero hv_lip hv_orth
    (fun a ↦ T₀ a.1 a.2)
  refine ⟨fun ℓ t j ↦ γ t (ℓ, j), ⟨fun ℓ j ↦ hγ.1 (ℓ, j), fun ℓ t j ↦ hγ.2 t (ℓ, j)⟩,
    fun U hU ↦ ?_⟩
  have heq := huniq (fun t a ↦ U a.1 t a.2) ⟨fun a ↦ hU.1 a.1 a.2, fun t a ↦ hU.2 a.1 t a.2⟩
  exact funext fun ℓ ↦ funext fun t ↦ funext fun j ↦ congrFun (congrFun heq t) (ℓ, j)

/-- Global existence and uniqueness on `ℝ` for the characteristic-symbol multiple tensor Cauchy
problem `\eqref{E-10}`. -/
theorem existsUnique_multiTensorSol {N n : ℕ} (C : Fin n → CharSymbol N) :
    ∃! T : ∀ ℓ, ℝ → Fin N → TensorSpace (C ℓ).size, IsMultiTensorSol C T :=
  existsUnique_multiTensorODE (fun ℓ ↦ (C ℓ).coupling) (fun ℓ ↦ (C ℓ).freq) (fun ℓ ↦ (C ℓ).init)

/-- Global existence and uniqueness on `ℝ` for the general double tensor ODE `\eqref{D-6}`. -/
theorem existsUnique_doubleTensorODE {N : ℕ} {d₁ d₂ : List ℕ}
    (K₁ : CouplingTensor d₁.length) (K₂ : CouplingTensor d₂.length)
    (A₁ : Fin N → NatFreqTensor d₁) (A₂ : Fin N → NatFreqTensor d₂)
    (T₁₀ : Fin N → TensorSpace d₁) (T₂₀ : Fin N → TensorSpace d₂) :
    ∃! p : (ℝ → Fin N → TensorSpace d₁) × (ℝ → Fin N → TensorSpace d₂),
      IsDoubleTensorODE K₁ K₂ A₁ A₂ T₁₀ T₂₀ p.1 p.2 := by
  let d : Fin 2 → List ℕ := ![d₁, d₂]
  let K : ∀ ℓ : Fin 2, CouplingTensor (d ℓ).length := Fin.cases K₁ (Fin.cases K₂ fun i ↦ i.elim0)
  let A : ∀ ℓ : Fin 2, Fin N → NatFreqTensor (d ℓ) := Fin.cases A₁ (Fin.cases A₂ fun i ↦ i.elim0)
  let T₀ : ∀ ℓ : Fin 2, Fin N → TensorSpace (d ℓ) := Fin.cases T₁₀ (Fin.cases T₂₀ fun i ↦ i.elim0)
  have he0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  have he1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  have hiff : ∀ U : ∀ ℓ : Fin 2, ℝ → Fin N → TensorSpace (d ℓ),
      IsMultiTensorODE K A T₀ U ↔ IsDoubleTensorODE K₁ K₂ A₁ A₂ T₁₀ T₂₀ (U 0) (U 1) := fun U ↦ by
    simp only [isMultiTensorODE_iff, Fin.forall_fin_two, d, K, A, T₀, multiTensorField,
      he0, he1, Finset.prod_singleton]
    dsimp only [IsDoubleTensorODE, doubleTensorField₁]; tauto
  obtain ⟨U, hU, huniq⟩ := existsUnique_multiTensorODE K A T₀
  refine ⟨(U 0, U 1), (hiff U).1 hU, fun ⟨V₁, V₂⟩ hV ↦ ?_⟩
  let V : ∀ ℓ : Fin 2, ℝ → Fin N → TensorSpace (d ℓ) := Fin.cases V₁ (Fin.cases V₂ fun i ↦ i.elim0)
  exact Prod.ext (congrFun (huniq V ((hiff V).2 hV)) 0) (congrFun (huniq V ((hiff V).2 hV)) 1)

/-- Global existence and uniqueness on `ℝ` for the characteristic-symbol double tensor Cauchy
problem `\eqref{D-6}`. -/
theorem existsUnique_doubleTensorSol {N : ℕ} (C₁ C₂ : CharSymbol N) :
    ∃! p : (ℝ → Fin N → TensorSpace C₁.size) × (ℝ → Fin N → TensorSpace C₂.size),
      IsDoubleTensorSol C₁ C₂ p.1 p.2 :=
  existsUnique_doubleTensorODE C₁.coupling C₂.coupling C₁.freq C₂.freq C₁.init C₂.init

/-- Real-tensor invariance along `\eqref{E-10}` for real frequency tensors and initial states. -/
theorem IsMultiTensorODE.isRealTensor {N n : ℕ} {d : Fin n → List ℕ}
    {K : ∀ ℓ, CouplingTensor (d ℓ).length} {A : ∀ ℓ, Fin N → NatFreqTensor (d ℓ)}
    {T₀ : ∀ ℓ, Fin N → TensorSpace (d ℓ)} {T : ∀ ℓ, ℝ → Fin N → TensorSpace (d ℓ)}
    (hA : ∀ ℓ j, (A ℓ j).IsRealFreq) (hT₀ : ∀ ℓ j, TensorSpace.IsRealTensor (T₀ ℓ j))
    (hsol : IsMultiTensorODE K A T₀ T) : ∀ ℓ t j, TensorSpace.IsRealTensor (T ℓ t j) := by
  let Tconj : ∀ ℓ, ℝ → Fin N → TensorSpace (d ℓ) := fun ℓ s j ↦ (T ℓ s j).conj
  have hconj_sol : IsMultiTensorODE K A T₀ Tconj := by
    refine ⟨fun ℓ j ↦ ?_, fun ℓ t j ↦ ?_⟩
    · simp only [Tconj, hsol.1 ℓ j]; exact (TensorSpace.isRealTensor_iff_conj_eq _).1 (hT₀ ℓ j)
    · have hc := (conjTensorCLM (d ℓ)).hasFDerivAt.comp_hasDerivAt t (hsol.2 ℓ t j)
      have hrhs : (multiTensorField K A (fun p ↦ T p t) ℓ j).conj =
          multiTensorField K A (fun p ↦ Tconj p t) ℓ j := by
        dsimp only [multiTensorField, Tconj]
        rw [conj_weightedLoheTensorRHS _ (K ℓ) (hA ℓ) (T ℓ t) j]
        congr 1; funext a b; simp only [Complex.star_def, map_prod]
        refine Finset.prod_congr rfl fun p _ ↦ ?_
        simp only [PiLp.inner_apply, RCLike.inner_apply', TensorSpace.conj_apply, Complex.star_def,
          map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
      simpa only [Function.comp_def, ContinuousLinearMap.fderiv, conjTensorCLM,
        ContinuousLinearMap.coe_mk', LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, hrhs] using hc
  have heq := (existsUnique_multiTensorODE K A T₀).unique hconj_sol hsol
  intro ℓ t j; rw [TensorSpace.isRealTensor_iff_conj_eq]
  exact congrFun (congrFun (congrFun heq ℓ) t) j

/-- Real-tensor invariance for characteristic-symbol multiple tensor solutions. -/
theorem IsMultiTensorSol.isRealTensor {N n : ℕ} {C : Fin n → CharSymbol N}
    {T : ∀ ℓ, ℝ → Fin N → TensorSpace (C ℓ).size} (hC : ∀ ℓ, (C ℓ).IsReal)
    (hsol : IsMultiTensorSol C T) : ∀ ℓ t j, TensorSpace.IsRealTensor (T ℓ t j) :=
  IsMultiTensorODE.isRealTensor (fun ℓ ↦ (hC ℓ).1) (fun ℓ ↦ (hC ℓ).2) hsol

/-- Real-tensor invariance for double tensor solutions `\eqref{D-6}`. -/
theorem IsDoubleTensorSol.isRealTensor {N : ℕ} {C₁ C₂ : CharSymbol N}
    {T₁ : ℝ → Fin N → TensorSpace C₁.size} {T₂ : ℝ → Fin N → TensorSpace C₂.size}
    (hC₁ : C₁.IsReal) (hC₂ : C₂.IsReal) (hsol : IsDoubleTensorSol C₁ C₂ T₁ T₂) :
    (∀ t j, TensorSpace.IsRealTensor (T₁ t j)) ∧ (∀ t j, TensorSpace.IsRealTensor (T₂ t j)) := by
  let C : Fin 2 → CharSymbol N := ![C₁, C₂]
  let T : ∀ ℓ : Fin 2, ℝ → Fin N → TensorSpace (C ℓ).size :=
    Fin.cases T₁ (Fin.cases T₂ fun i ↦ i.elim0)
  have he0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  have he1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  have hm : IsMultiTensorSol C T := by
    simp only [isMultiTensorSol_iff, isMultiTensorODE_iff, Fin.forall_fin_two, C, T,
      multiTensorField, he0, he1, Finset.prod_singleton]
    exact ⟨⟨hsol.1, hsol.2.1⟩, ⟨hsol.2.2.1, hsol.2.2.2⟩⟩
  have hr := hm.isRealTensor (Fin.forall_fin_two.2 ⟨hC₁, hC₂⟩)
  exact ⟨hr 0, hr 1⟩

/-- **Theorem 4.1**: every solution `T` of the Lohe tensor Cauchy problem for
`C₁ * C₂` decomposes uniquely as `T t j = T₁ t j ⊗ T₂ t j` solving `\eqref{D-6}`. -/
theorem loheTensorSol_fuse_decomp {N : ℕ} (C₁ C₂ : CharSymbol N)
    {T : ℝ → Fin N → TensorSpace (C₁ * C₂).size} (hsol : IsLoheTensorSol (C₁ * C₂) T) :
    ∃ (T₁ : ℝ → Fin N → TensorSpace C₁.size) (T₂ : ℝ → Fin N → TensorSpace C₂.size),
      IsDoubleTensorSol C₁ C₂ T₁ T₂ ∧
      ∀ t j, T t j = TensorSpace.tensorProd (T₁ t j) (T₂ t j) := by
  obtain ⟨⟨T₁, T₂⟩, h12, -⟩ := existsUnique_doubleTensorSol C₁ C₂
  have heq := (existsUnique_loheTensorSol (C₁ * C₂)).unique hsol (doubleTensor_to_loheTensor h12)
  exact ⟨T₁, T₂, h12, fun t j ↦ congrFun (congrFun heq t) j⟩

/-- Reindexing a deleted-element product on `Fin m` along a permutation `σ`. -/
theorem prod_erase_perm {m : ℕ} (σ : Equiv.Perm (Fin m)) (ℓ : Fin m) (f : Fin m → ℂ) :
    (∏ p ∈ Finset.univ.erase (σ ℓ), f p) = ∏ p ∈ Finset.univ.erase ℓ, f (σ p) := by
  refine Finset.prod_bij (fun (p : Fin m) _ ↦ σ.symm p) ?_ ?_ ?_ ?_
  · intro p hp; exact Finset.mem_erase.2 ⟨fun h ↦ (Finset.mem_erase.1 hp).1
      (by rw [← h, Equiv.apply_symm_apply]), Finset.mem_univ _⟩
  · intro _ _ _ _ h; exact σ.symm.injective h
  · intro q hq; exact ⟨σ q, Finset.mem_erase.2 ⟨σ.injective.ne (Finset.mem_erase.1 hq).1,
      Finset.mem_univ _⟩, Equiv.symm_apply_apply σ q⟩
  · intro p _; exact (congrArg f (Equiv.apply_symm_apply σ p)).symm

/-- Product over `Fin n` via `Fin.succ` equals the product over `Fin (n + 1)` erasing `0`. -/
theorem prod_erase_zero {n : ℕ} (f : Fin (n + 1) → ℂ) :
    (∏ p : Fin n, f p.succ) = ∏ p ∈ Finset.univ.erase (0 : Fin (n + 1)), f p :=
  Finset.prod_bij (fun (p : Fin n) _ ↦ p.succ)
    (fun p _ ↦ Finset.mem_erase.2 ⟨Fin.succ_ne_zero p, Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ Fin.succ_injective _ h)
    (fun q hq ↦ ⟨q.pred (Finset.mem_erase.1 hq).1, Finset.mem_univ _,
      Fin.succ_pred q (Finset.mem_erase.1 hq).1⟩) (fun _ _ ↦ rfl)

/-- Splitting off factor `0` from a product over `Fin (n + 1)` erasing `ℓ.succ`. -/
theorem prod_erase_succ {n : ℕ} (ℓ : Fin n) (f : Fin (n + 1) → ℂ) :
    f 0 * ∏ p ∈ Finset.univ.erase ℓ, f p.succ = ∏ p ∈ Finset.univ.erase ℓ.succ, f p := by
  have h0 : (0 : Fin (n + 1)) ∈ Finset.univ.erase ℓ.succ :=
    Finset.mem_erase.2 ⟨(Fin.succ_ne_zero ℓ).symm, Finset.mem_univ _⟩
  rw [← Finset.mul_prod_erase (Finset.univ.erase ℓ.succ) f h0]; congr 1
  refine Finset.prod_bij (fun (p : Fin n) _ ↦ p.succ) ?_ ?_ ?_ ?_
  · intro p hp; exact Finset.mem_erase.2 ⟨Fin.succ_ne_zero p, Finset.mem_erase.2
      ⟨(Fin.succ_injective _).ne (Finset.mem_erase.1 hp).1, Finset.mem_univ _⟩⟩
  · intro _ _ _ _ h; exact Fin.succ_injective _ h
  · intro q hq; obtain ⟨hq0, hqℓ⟩ := Finset.mem_erase.1 hq
    exact ⟨q.pred hq0, Finset.mem_erase.2 ⟨fun h ↦ (Finset.mem_erase.1 hqℓ).1
      (by rw [← h, Fin.succ_pred]), Finset.mem_univ _⟩, Fin.succ_pred q hq0⟩
  · intro _ _; rfl

/-- Leibniz product rule for the `n`-fold tensor product `tensorProdFin`. -/
theorem hasDerivAt_tensorProdFin {n : ℕ} {d : Fin n → List ℕ}
    {f : ∀ ℓ, ℝ → TensorSpace (d ℓ)} {f' : ∀ ℓ, TensorSpace (d ℓ)} {t : ℝ}
    (hf : ∀ ℓ, HasDerivAt (f ℓ) (f' ℓ) t) :
    HasDerivAt (fun s ↦ tensorProdFin fun ℓ ↦ f ℓ s)
      (∑ ℓ : Fin n, tensorProdFin (Function.update (fun p ↦ f p t) ℓ (f' ℓ))) t := by
  induction n with
  | zero => simp only [tensorProdFin_zero, Finset.univ_eq_empty]; exact hasDerivAt_const t _
  | succ n ih =>
    let ft : ∀ p : Fin n, TensorSpace (Fin.tail d p) := fun p ↦ Fin.tail f p t
    have hhd := hasDerivAt_tensorProd (hf 0)
      (ih (d := Fin.tail d) (f := Fin.tail f) (f' := Fin.tail f') fun ℓ ↦ hf ℓ.succ)
    have hsum : TensorSpace.tensorProd (f' 0) (tensorProdFin (d := Fin.tail d) ft) +
          TensorSpace.tensorProd (f 0 t) (∑ ℓ : Fin n,
            tensorProdFin (d := Fin.tail d) (Function.update ft ℓ (Fin.tail f' ℓ))) =
        ∑ ℓ : Fin (n + 1), tensorProdFin (Function.update (fun p ↦ f p t) ℓ (f' ℓ)) := by
      rw [tensorProd_sum_right, Fin.sum_univ_succ]; refine congrArg₂ (· + ·) ?_ ?_
      · rw [tensorProdFin_succ, Function.update_self]
        exact congrArg _ (congrArg (tensorProdFin (d := Fin.tail d))
          (funext fun ℓ ↦ (Function.update_of_ne (Fin.succ_ne_zero ℓ) (f' 0) (fun p ↦ f p t)).symm))
      · refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        rw [tensorProdFin_succ, Function.update_of_ne (Fin.succ_ne_zero ℓ).symm]
        refine congrArg _ (congrArg (tensorProdFin (d := Fin.tail d)) (funext fun p ↦ ?_))
        dsimp only [ft, Fin.tail]; rcases eq_or_ne p ℓ with rfl | hp
        · rw [Function.update_self, Function.update_self]
        · rw [Function.update_of_ne hp, Function.update_of_ne ((Fin.succ_injective _).ne hp)]
    rwa [hsum] at hhd

/-- `n`-fold weighted Lohe tensor RHS expansion across `tensorProdFin`. -/
theorem weightedLoheTensorRHS_tensorProdFin {N n : ℕ} {d : Fin n → List ℕ}
    (w : Fin N → Fin N → ℂ) (K : ∀ ℓ, CouplingTensor (d ℓ).length)
    (A : ∀ ℓ, Fin N → NatFreqTensor (d ℓ)) (T : ∀ ℓ, Fin N → TensorSpace (d ℓ)) (j : Fin N) :
    weightedLoheTensorRHS w (fuseCouplingFin K) (fun k ↦ fuseFreqFin fun ℓ ↦ A ℓ k)
      (fun k ↦ tensorProdFin fun ℓ ↦ T ℓ k) j =
    ∑ ℓ : Fin n, tensorProdFin (Function.update (fun p ↦ T p j) ℓ
      (weightedLoheTensorRHS (fun a b ↦ w a b * ∏ p ∈ Finset.univ.erase ℓ, ⟪T p a, T p b⟫_ℂ)
        (K ℓ) (A ℓ) (T ℓ) j)) := by
  induction n generalizing w with
  | zero =>
    change weightedLoheTensorRHS w (0 : CouplingTensor 0) (fun _ ↦ (0 : NatFreqTensor []))
      (fun _ ↦ TensorSpace.tensorOne) j = 0
    rw [weightedLoheTensorRHS_def]; simp
  | succ n ih =>
    let W (ℓ : Fin (n + 1)) (a b : Fin N) := w a b * ∏ p ∈ Finset.univ.erase ℓ, ⟪T p a, T p b⟫_ℂ
    rw [fuseCouplingFin_succ]
    have h2 := weightedLoheTensorRHS_tensorProd w (K 0) (fuseCouplingFin (Fin.tail K))
      (A 0) (fun k ↦ fuseFreqFin fun ℓ ↦ Fin.tail A ℓ k) (T 0)
      (fun k ↦ tensorProdFin fun ℓ ↦ Fin.tail T ℓ k) j
    change weightedLoheTensorRHS w
        ((CouplingTensor.cast _) (fuseCoupling (K 0) (fuseCouplingFin (Fin.tail K))))
        (fun k ↦ (A 0 k).fuseFreq (fuseFreqFin fun ℓ ↦ Fin.tail A ℓ k))
        (fun k ↦ (T 0 k).tensorProd (tensorProdFin fun ℓ ↦ Fin.tail T ℓ k)) j = _
    rw [← h2, Fin.sum_univ_succ]; refine congrArg₂ (· + ·) ?_ ?_
    · have h0 : (fun a b ↦ w a b *
          ⟪tensorProdFin fun ℓ ↦ Fin.tail T ℓ a, tensorProdFin fun ℓ ↦ Fin.tail T ℓ b⟫_ℂ) = W 0 :=
        funext fun a ↦ funext fun b ↦ by
          rw [inner_tensorProdFin]
          exact congrArg (w a b * ·) (prod_erase_zero fun p ↦ ⟪T p a, T p b⟫_ℂ)
      have htail_upd : Fin.tail (Function.update (fun p ↦ T p j) 0
          (weightedLoheTensorRHS (W 0) (K 0) (A 0) (T 0) j)) = fun ℓ : Fin n ↦ Fin.tail T ℓ j :=
        funext fun ℓ ↦ Function.update_of_ne (Fin.succ_ne_zero ℓ) _ _
      rw [tensorProdFin_succ, Function.update_self, h0, htail_upd]
    · have htail_eq := ih (fun a b ↦ w a b * ⟪T 0 a, T 0 b⟫_ℂ)
        (Fin.tail K) (Fin.tail A) (Fin.tail T)
      change TensorSpace.tensorProd (T 0 j) _ = ∑ ℓ : Fin n, TensorSpace.tensorProd (T 0 j)
        (tensorProdFin (Fin.tail (Function.update (fun p ↦ T p j) ℓ.succ
          (weightedLoheTensorRHS (W ℓ.succ) (K ℓ.succ) (A ℓ.succ) (T ℓ.succ) j))))
      rw [htail_eq, tensorProd_sum_right]; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      have hs : (fun a b ↦ w a b * ⟪T 0 a, T 0 b⟫_ℂ *
          ∏ p ∈ Finset.univ.erase ℓ, ⟪Fin.tail T p a, Fin.tail T p b⟫_ℂ) = W ℓ.succ :=
        funext fun a ↦ funext fun b ↦ by
          rw [mul_assoc]; exact congrArg (w a b * ·) (prod_erase_succ ℓ fun p ↦ ⟪T p a, T p b⟫_ℂ)
      have hupd : Fin.tail (Function.update (fun p ↦ T p j) ℓ.succ
          (weightedLoheTensorRHS (W ℓ.succ) (K ℓ.succ) (A ℓ.succ) (T ℓ.succ) j)) =
          Function.update (fun p : Fin n ↦ Fin.tail T p j) ℓ
            (weightedLoheTensorRHS (W ℓ.succ) (Fin.tail K ℓ) (Fin.tail A ℓ) (Fin.tail T ℓ) j) := by
        refine funext fun p ↦ ?_; dsimp only [Fin.tail]; rcases eq_or_ne p ℓ with rfl | hp
        · rw [Function.update_self, Function.update_self]
        · rw [Function.update_of_ne ((Fin.succ_injective _).ne hp), Function.update_of_ne hp]
      rw [hs, hupd]

/-- Forward `n`-fold fusion theorem: any solution of `\eqref{E-10}` yields a tensor-product
solution of `\eqref{E-9}`. -/
theorem multiTensor_to_loheTensor {N n : ℕ} {d : Fin n → List ℕ}
    {K : ∀ ℓ, CouplingTensor (d ℓ).length} {A : ∀ ℓ, Fin N → NatFreqTensor (d ℓ)}
    {T₀ : ∀ ℓ, Fin N → TensorSpace (d ℓ)} {T : ∀ ℓ, ℝ → Fin N → TensorSpace (d ℓ)}
    (hsol : IsMultiTensorODE K A T₀ T) :
    IsLoheTensorODE (fuseCouplingFin K) (fun j ↦ fuseFreqFin fun ℓ ↦ A ℓ j)
      (fun j ↦ tensorProdFin fun ℓ ↦ T₀ ℓ j) (fun t j ↦ tensorProdFin fun ℓ ↦ T ℓ t j) := by
  refine ⟨fun j ↦ by simp [hsol.1], fun t j ↦ ?_⟩
  have hd := hasDerivAt_tensorProdFin fun ℓ ↦ hsol.2 ℓ t j
  have hrhs := weightedLoheTensorRHS_tensorProdFin (fun _ _ ↦ 1) K A (fun ℓ ↦ T ℓ t) j
  simp only [one_mul, weightedLoheTensorRHS_ones] at hrhs
  simp only [multiTensorField_eq_weightedLoheTensorRHS] at hd; rwa [← hrhs] at hd

/-- **Theorem 5.1**: every solution `T` of the Lohe tensor Cauchy problem for
`(List.ofFn C).prod` decomposes uniquely into a solution of `\eqref{E-10}`. -/
theorem loheTensorSol_listProd_decomp {N n : ℕ} (C : Fin n → CharSymbol N)
    {T : ℝ → Fin N → TensorSpace (List.ofFn C).prod.size}
    (hsol : IsLoheTensorSol (List.ofFn C).prod T) :
    ∃ T_factors : ∀ ℓ, ℝ → Fin N → TensorSpace (C ℓ).size,
      IsMultiTensorSol C T_factors ∧
      ∀ t j, T t j = TensorSpace.cast (charSymbol_listProd_size C).symm
        (tensorProdFin (fun ℓ ↦ T_factors ℓ t j)) := by
  obtain ⟨Tf, hTf, -⟩ := existsUnique_multiTensorSol C
  have hprod : IsLoheTensorSol (List.ofFn C).prod
      (fun t j ↦ TensorSpace.cast (charSymbol_listProd_size C).symm
        (tensorProdFin (fun ℓ ↦ Tf ℓ t j))) :=
    (cast_eq_of_charSymbol_eq (charSymbol_listProd_eq_fuseCharSymbolFin C)
      (charSymbol_listProd_size C)).2.2.2 _ (multiTensor_to_loheTensor hTf)
  have heq := (existsUnique_loheTensorSol (List.ofFn C).prod).unique hsol hprod
  exact ⟨Tf, hTf, fun t j ↦ congrFun (congrFun heq t) j⟩

/-- **Corollary to Theorem 5.1 (`main.tex:1392-1398`)**: permutation equivariance of the `n`-fold
tensor decomposition and quotient characteristic symbol invariance in `CharSymbolQuot N`. -/
theorem loheTensorSol_listProd_perm_decomp {N n : ℕ} (C : Fin n → CharSymbol N)
    (σ : Equiv.Perm (Fin n))
    {Tσ : ℝ → Fin N → TensorSpace (List.ofFn (fun ℓ ↦ C (σ ℓ))).prod.size}
    (hsol : IsLoheTensorSol (List.ofFn (fun ℓ ↦ C (σ ℓ))).prod Tσ) :
    ∃ T_factors : ∀ ℓ, ℝ → Fin N → TensorSpace (C ℓ).size,
      IsMultiTensorSol C T_factors ∧
      (∀ t j, Tσ t j = TensorSpace.cast (charSymbol_listProd_size (fun ℓ ↦ C (σ ℓ))).symm
        (tensorProdFin (fun ℓ ↦ T_factors (σ ℓ) t j))) ∧
      CharSymbolQuot.mk (List.ofFn (fun ℓ ↦ C (σ ℓ))).prod =
        CharSymbolQuot.mk (List.ofFn C).prod := by
  obtain ⟨Tf, hTf, -⟩ := existsUnique_multiTensorSol C
  have hTf_perm : IsMultiTensorSol (fun ℓ ↦ C (σ ℓ)) (fun ℓ ↦ Tf (σ ℓ)) := by
    refine ⟨fun ℓ j ↦ hTf.1 (σ ℓ) j, fun ℓ t j ↦ ?_⟩
    have hprod : ∀ a b, (∏ p ∈ Finset.univ.erase (σ ℓ), ⟪Tf p t a, Tf p t b⟫_ℂ) =
        ∏ p ∈ Finset.univ.erase ℓ, ⟪Tf (σ p) t a, Tf (σ p) t b⟫_ℂ :=
      fun a b ↦ prod_erase_perm σ ℓ fun p ↦ ⟪Tf p t a, Tf p t b⟫_ℂ
    simpa only [isMultiTensorSol_iff, isMultiTensorODE_iff, multiTensorField, hprod] using
      hTf.2 (σ ℓ) t j
  obtain ⟨Tf', hTf', hdecomp⟩ := loheTensorSol_listProd_decomp (fun ℓ ↦ C (σ ℓ)) hsol
  have hun := (existsUnique_multiTensorSol (fun ℓ ↦ C (σ ℓ))).unique hTf' hTf_perm
  have hquot : CharSymbolQuot.mk (List.ofFn (fun ℓ ↦ C (σ ℓ))).prod =
      CharSymbolQuot.mk (List.ofFn C).prod := by
    rw [CharSymbolQuot.mk_listProd, CharSymbolQuot.mk_listProd]
    exact ((Equiv.Perm.ofFn_comp_perm σ C).map CharSymbolQuot.mk).prod_eq
  exact ⟨Tf, hTf, fun t j ↦ by rw [hdecomp t j, hun], hquot⟩

end MultipleTensorModel

end Papers.arxiv_2112_14272
