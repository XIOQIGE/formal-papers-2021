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

public import Papers.arxiv_2112_14272.DoubleMatrix
public import Papers.arxiv_2112_14272.LowRankReductions

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Double Matrix Model Equivalence with Rank-4 Lohe Tensor Model

Formalization of Proposition 2.5 from Section 2.2 of Seung-Yeal Ha, Dohyun Kim,
and Hansol Park, *An algebraic approach for the weak coupling of multiple Lohe tensor models*
(`arXiv:2112.14272v1`, `main.tex` lines 355–370).

## Main declarations

- `Papers.arxiv_2112_14272.doubleMatrixODE_to_loheTensorODE`,
  `Papers.arxiv_2112_14272.loheTensorODE_to_doubleMatrixODE`,
  `Papers.arxiv_2112_14272.doubleMatrixCharSymbol`,
  `Papers.arxiv_2112_14272.doubleMatrixODE_to_loheTensorSol`,
  `Papers.arxiv_2112_14272.loheTensorSol_to_doubleMatrixODE`,
  `Papers.arxiv_2112_14272.doubleMatrixSol_to_loheTensorODE`,
  `Papers.arxiv_2112_14272.loheTensorODE_to_doubleMatrixSol`:
  equivalence between the double matrix model `\eqref{B-3-1}` and the rank-4 Lohe tensor
  model via tensor product `T_j = U_j ⊗ V_j`.

## Source correspondence

- `main.tex` lines 355–370 (`arXiv:2112.14272v1`): Proposition 2.5.
-/

public section

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

noncomputable section

namespace Papers.arxiv_2112_14272

section Prop25

private lemma rankTwoCoupling_apply (a b c d : ℝ) (i : Fin 2 → Bool) :
    rankTwoCoupling a b c d i =
      match i 0, i 1 with
      | false, false => a | false, true => b | true, false => c | true, true => d := by
  have hval : ∀ b₀ b₁ : Bool, rankTwoCoupling a b c d ![b₀, b₁] =
      match b₀, b₁ with
      | false, false => a | false, true => b | true, false => c | true, true => d :=
    fun b₀ b₁ ↦ by cases b₀ <;> cases b₁ <;> rfl
  have hi : i = ![i 0, i 1] := funext fun r ↦ by fin_cases r <;> rfl
  rw [hi]; exact hval (i 0) (i 1)

private lemma hasDerivAt_tensorSpace_entry {d : List ℕ}
    {f : ℝ → TensorSpace d} {f' : TensorSpace d} {t : ℝ} (hf : HasDerivAt f f' t)
    (α : TensorIdx d) : HasDerivAt (fun s ↦ f s α) (f' α) t :=
  ((LinearMap.mkContinuous
    { toFun := fun T : TensorSpace d ↦ T α, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 (fun T ↦ by
      dsimp; rw [one_mul, EuclideanSpace.norm_eq]
      exact Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun x ↦ ‖T.ofLp x‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ α))) :
      TensorSpace d →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt t hf)

private lemma hasDerivAt_tensorSpace_of_entries {d : List ℕ}
    {f : ℝ → TensorSpace d} {f' : TensorSpace d} {t : ℝ}
    (hf : ∀ α : TensorIdx d, HasDerivAt (fun s ↦ f s α) (f' α) t) :
    HasDerivAt f f' t :=
  ((LinearMap.mkContinuous
    { toFun := (WithLp.toLp 2 : (TensorIdx d → ℂ) → TensorSpace d)
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    (Fintype.card (TensorIdx d) : ℕ)
    (fun v ↦ by
      change ‖WithLp.toLp 2 v‖ ≤ ((Fintype.card (TensorIdx d) : ℕ) : ℝ) * ‖v‖
      have hsq : ‖WithLp.toLp 2 v‖ ^ 2 ≤
          ((Fintype.card (TensorIdx d) : ℕ) : ℝ) ^ 2 * ‖v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        calc ∑ α : TensorIdx d, ‖v α‖ ^ 2
            ≤ ∑ _α : TensorIdx d, ‖v‖ ^ 2 := Finset.sum_le_sum fun α _ ↦ by
              gcongr; exact norm_le_pi_norm v α
          _ = (Fintype.card (TensorIdx d) : ℕ) * ‖v‖ ^ 2 := by simp
          _ ≤ ((Fintype.card (TensorIdx d) : ℕ) : ℝ) ^ 2 * ‖v‖ ^ 2 := by
              gcongr; norm_cast; exact Nat.le_self_pow (by decide : 2 ≠ 0) _
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 (by simpa [mul_pow] using hsq)) :
      (TensorIdx d → ℂ) →L[ℝ] TensorSpace d)).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.2 hf)

private lemma hasDerivAt_tensorProd {d₁ d₂ : List ℕ}
    {f : ℝ → TensorSpace d₁} {g : ℝ → TensorSpace d₂}
    {f' : TensorSpace d₁} {g' : TensorSpace d₂} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ TensorSpace.tensorProd (f s) (g s))
      (TensorSpace.tensorProd f' (g t) + TensorSpace.tensorProd (f t) g') t :=
  hasDerivAt_tensorSpace_of_entries fun γ ↦ by
    obtain ⟨⟨α, β⟩, rfl⟩ := (TensorIdx.appendEquiv d₁ d₂).surjective γ
    simp only [TensorSpace.tensorProd_apply_appendEquiv, PiLp.add_apply]
    exact (hasDerivAt_tensorSpace_entry hf α).mul (hasDerivAt_tensorSpace_entry hg β)

private lemma prodFinEquiv_mix_ft {d₁ d₂ : ℕ} (a₀ a₁ : Fin d₁) (b₀ b₁ : Fin d₂) :
    TensorIdx.prodFinEquiv d₁ d₂
        (TensorIdx.mix (d := [d₁, d₂]) ![false, true]
          ((TensorIdx.prodFinEquiv d₁ d₂).symm (a₀, b₀))
          ((TensorIdx.prodFinEquiv d₁ d₂).symm (a₁, b₁))) = (a₀, b₁) := by
  apply (TensorIdx.prodFinEquiv d₁ d₂).symm.injective; apply TensorIdx.ext_getElem; intro r
  rw [Equiv.symm_apply_apply, TensorIdx.getElem_mix]
  rcases r with ⟨_ | _ | _, hk⟩ <;> simp at hk ⊢

private lemma prodFinEquiv_mix_tf {d₁ d₂ : ℕ} (a₀ a₁ : Fin d₁) (b₀ b₁ : Fin d₂) :
    TensorIdx.prodFinEquiv d₁ d₂
        (TensorIdx.mix (d := [d₁, d₂]) ![true, false]
          ((TensorIdx.prodFinEquiv d₁ d₂).symm (a₀, b₀))
          ((TensorIdx.prodFinEquiv d₁ d₂).symm (a₁, b₁))) = (a₁, b₀) := by
  apply (TensorIdx.prodFinEquiv d₁ d₂).symm.injective; apply TensorIdx.ext_getElem; intro r
  rw [Equiv.symm_apply_apply, TensorIdx.getElem_mix]
  rcases r with ⟨_ | _ | _, hk⟩ <;> simp at hk ⊢

private lemma mix_prodFinEquiv_ft {d₁ d₂ : ℕ} (a₀ a₁ : Fin d₁) (b₀ b₁ : Fin d₂) :
    TensorIdx.mix (d := [d₁, d₂]) ![false, true]
        ((TensorIdx.prodFinEquiv d₁ d₂).symm (a₀, b₀))
        ((TensorIdx.prodFinEquiv d₁ d₂).symm (a₁, b₁)) =
      (TensorIdx.prodFinEquiv d₁ d₂).symm (a₀, b₁) :=
  (Equiv.symm_apply_apply _ _).symm.trans
    (congrArg (TensorIdx.prodFinEquiv d₁ d₂).symm (prodFinEquiv_mix_ft a₀ a₁ b₀ b₁))

private lemma mix_prodFinEquiv_tf {d₁ d₂ : ℕ} (a₀ a₁ : Fin d₁) (b₀ b₁ : Fin d₂) :
    TensorIdx.mix (d := [d₁, d₂]) ![true, false]
        ((TensorIdx.prodFinEquiv d₁ d₂).symm (a₀, b₀))
        ((TensorIdx.prodFinEquiv d₁ d₂).symm (a₁, b₁)) =
      (TensorIdx.prodFinEquiv d₁ d₂).symm (a₁, b₀) :=
  (Equiv.symm_apply_apply _ _).symm.trans
    (congrArg (TensorIdx.prodFinEquiv d₁ d₂).symm (prodFinEquiv_mix_tf a₀ a₁ b₀ b₁))

private lemma loheTensorCouplingTerm_tensorProd_left_01 {d₁ d₂ d₃ d₄ : ℕ}
    (U₁ U₂ : Matrix (Fin d₁) (Fin d₂) ℂ) (V₁ V₂ : Matrix (Fin d₃) (Fin d₄) ℂ) :
    loheTensorCouplingTerm (d := [d₁, d₂] ++ [d₃, d₄])
        (Fin.append (m := 2) (n := 2) ![false, true] (onesVec 2))
        (TensorSpace.tensorProd ((TensorSpace.rankTwoEquiv d₁ d₂).symm U₁)
          ((TensorSpace.rankTwoEquiv d₃ d₄).symm V₁))
        (TensorSpace.tensorProd ((TensorSpace.rankTwoEquiv d₁ d₂).symm U₂)
          ((TensorSpace.rankTwoEquiv d₃ d₄).symm V₂)) =
      TensorSpace.tensorProd
        ((TensorSpace.rankTwoEquiv d₁ d₂).symm
          (⟪V₁, V₂⟫_ℂ • (U₂ * U₁ᴴ * U₁) - ⟪V₂, V₁⟫_ℂ • (U₁ * U₂ᴴ * U₁)))
        ((TensorSpace.rankTwoEquiv d₃ d₄).symm V₁) := by
  let i : Fin ([d₁, d₂] ++ [d₃, d₄]).length → Bool :=
    Fin.append (m := 2) (n := 2) ![false, true] (onesVec 2)
  change loheTensorCouplingTerm (d := [d₁, d₂] ++ [d₃, d₄]) i _ _ = _
  ext γ
  obtain ⟨⟨α₀, β₀⟩, rfl⟩ := (TensorIdx.appendEquiv [d₁, d₂] [d₃, d₄]).surjective γ
  obtain ⟨⟨a₀, b₀⟩, rfl⟩ := (TensorIdx.prodFinEquiv d₁ d₂).symm.surjective α₀
  obtain ⟨⟨c₀, d₀⟩, rfl⟩ := (TensorIdx.prodFinEquiv d₃ d₄).symm.surjective β₀
  rw [loheTensorCouplingTerm_apply, TensorSpace.tensorProd_apply_appendEquiv]
  have hiL : (fun a : Fin ([d₁, d₂] : List ℕ).length ↦
      i (Fin.cast List.length_append.symm (Fin.castAdd [d₃, d₄].length a))) = ![false, true] :=
    funext fun a ↦ by fin_cases a <;> rfl
  have hiR : (fun b : Fin ([d₃, d₄] : List ℕ).length ↦
      i (Fin.cast List.length_append.symm (Fin.natAdd [d₁, d₂].length b))) = fun _ ↦ true :=
    funext fun b ↦ by fin_cases b <;> rfl
  have hiLn : (fun a : Fin ([d₁, d₂] : List ℕ).length ↦
      !(i (Fin.cast List.length_append.symm (Fin.castAdd [d₃, d₄].length a)))) =
      ![true, false] := funext fun a ↦ by fin_cases a <;> rfl
  have hiRn : (fun b : Fin ([d₃, d₄] : List ℕ).length ↦
      !(i (Fin.cast List.length_append.symm (Fin.natAdd [d₁, d₂].length b)))) = fun _ ↦ false :=
    funext fun b ↦ by fin_cases b <;> rfl
  let e := (TensorIdx.appendEquiv [d₁, d₂] [d₃, d₄]).symm.trans
    ((TensorIdx.prodFinEquiv d₁ d₂).prodCongr (TensorIdx.prodFinEquiv d₃ d₄))
  rw [Fintype.sum_equiv e _
      (fun p : (Fin d₁ × Fin d₂) × (Fin d₃ × Fin d₄) ↦
        ((star (V₁ p.2.1 p.2.2) * V₂ p.2.1 p.2.2) *
          (U₂ a₀ p.1.2 * star (U₁ p.1.1 p.1.2) * U₁ p.1.1 b₀) -
         (star (V₂ p.2.1 p.2.2) * V₁ p.2.1 p.2.2) *
          (U₁ a₀ p.1.2 * star (U₂ p.1.1 p.1.2) * U₁ p.1.1 b₀)) * V₁ c₀ d₀)
      (fun γ₁ ↦ by
        obtain ⟨⟨α₁, β₁⟩, rfl⟩ := (TensorIdx.appendEquiv [d₁, d₂] [d₃, d₄]).surjective γ₁
        obtain ⟨⟨a₁, b₁⟩, rfl⟩ := (TensorIdx.prodFinEquiv d₁ d₂).symm.surjective α₁
        obtain ⟨⟨c₁, d₁'⟩, rfl⟩ := (TensorIdx.prodFinEquiv d₃ d₄).symm.surjective β₁
        simp only [e, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.prodCongr_apply,
          Prod.map_apply, Equiv.apply_symm_apply]
        rw [TensorIdx.mix_appendEquiv, TensorIdx.mix_appendEquiv,
          hiL, hiR, hiLn, hiRn, TensorIdx.mix_true, TensorIdx.mix_false,
          mix_prodFinEquiv_ft, mix_prodFinEquiv_tf]
        simp only [TensorSpace.tensorProd_apply_appendEquiv, star_mul,
          TensorSpace.rankTwoEquiv_symm_apply, Equiv.apply_symm_apply]
        ring)]
  simp only [TensorSpace.rankTwoEquiv_symm_apply, Equiv.apply_symm_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.frobenius_inner_eq_sum_conj_mul, starRingEnd_apply, sub_mul, Finset.sum_sub_distrib,
    Finset.sum_mul, Finset.mul_sum, Fintype.sum_prod_type]

private lemma loheTensorCouplingTerm_tensorProd_right_01 {d₁ d₂ d₃ d₄ : ℕ}
    (U₁ U₂ : Matrix (Fin d₁) (Fin d₂) ℂ) (V₁ V₂ : Matrix (Fin d₃) (Fin d₄) ℂ) :
    loheTensorCouplingTerm (d := [d₁, d₂] ++ [d₃, d₄])
        (Fin.append (m := 2) (n := 2) (onesVec 2) ![false, true])
        (TensorSpace.tensorProd ((TensorSpace.rankTwoEquiv d₁ d₂).symm U₁)
          ((TensorSpace.rankTwoEquiv d₃ d₄).symm V₁))
        (TensorSpace.tensorProd ((TensorSpace.rankTwoEquiv d₁ d₂).symm U₂)
          ((TensorSpace.rankTwoEquiv d₃ d₄).symm V₂)) =
      TensorSpace.tensorProd
        ((TensorSpace.rankTwoEquiv d₁ d₂).symm U₁)
        ((TensorSpace.rankTwoEquiv d₃ d₄).symm
          (⟪U₁, U₂⟫_ℂ • (V₂ * V₁ᴴ * V₁) - ⟪U₂, U₁⟫_ℂ • (V₁ * V₂ᴴ * V₁))) := by
  let i : Fin ([d₁, d₂] ++ [d₃, d₄]).length → Bool :=
    Fin.append (m := 2) (n := 2) (onesVec 2) ![false, true]
  change loheTensorCouplingTerm (d := [d₁, d₂] ++ [d₃, d₄]) i _ _ = _
  ext γ
  obtain ⟨⟨α₀, β₀⟩, rfl⟩ := (TensorIdx.appendEquiv [d₁, d₂] [d₃, d₄]).surjective γ
  obtain ⟨⟨a₀, b₀⟩, rfl⟩ := (TensorIdx.prodFinEquiv d₁ d₂).symm.surjective α₀
  obtain ⟨⟨c₀, d₀⟩, rfl⟩ := (TensorIdx.prodFinEquiv d₃ d₄).symm.surjective β₀
  rw [loheTensorCouplingTerm_apply, TensorSpace.tensorProd_apply_appendEquiv]
  have hiL : (fun a : Fin ([d₁, d₂] : List ℕ).length ↦
      i (Fin.cast List.length_append.symm (Fin.castAdd [d₃, d₄].length a))) = fun _ ↦ true :=
    funext fun a ↦ by fin_cases a <;> rfl
  have hiR : (fun b : Fin ([d₃, d₄] : List ℕ).length ↦
      i (Fin.cast List.length_append.symm (Fin.natAdd [d₁, d₂].length b))) = ![false, true] :=
    funext fun b ↦ by fin_cases b <;> rfl
  have hiLn : (fun a : Fin ([d₁, d₂] : List ℕ).length ↦
      !(i (Fin.cast List.length_append.symm (Fin.castAdd [d₃, d₄].length a)))) = fun _ ↦ false :=
    funext fun a ↦ by fin_cases a <;> rfl
  have hiRn : (fun b : Fin ([d₃, d₄] : List ℕ).length ↦
      !(i (Fin.cast List.length_append.symm (Fin.natAdd [d₁, d₂].length b)))) =
      ![true, false] := funext fun b ↦ by fin_cases b <;> rfl
  let e := (TensorIdx.appendEquiv [d₁, d₂] [d₃, d₄]).symm.trans
    ((TensorIdx.prodFinEquiv d₁ d₂).prodCongr (TensorIdx.prodFinEquiv d₃ d₄))
  rw [Fintype.sum_equiv e _
      (fun p : (Fin d₁ × Fin d₂) × (Fin d₃ × Fin d₄) ↦
        U₁ a₀ b₀ *
         ((star (U₁ p.1.1 p.1.2) * U₂ p.1.1 p.1.2) *
           (V₂ c₀ p.2.2 * star (V₁ p.2.1 p.2.2) * V₁ p.2.1 d₀) -
          (star (U₂ p.1.1 p.1.2) * U₁ p.1.1 p.1.2) *
           (V₁ c₀ p.2.2 * star (V₂ p.2.1 p.2.2) * V₁ p.2.1 d₀)))
      (fun γ₁ ↦ by
        obtain ⟨⟨α₁, β₁⟩, rfl⟩ := (TensorIdx.appendEquiv [d₁, d₂] [d₃, d₄]).surjective γ₁
        obtain ⟨⟨a₁, b₁⟩, rfl⟩ := (TensorIdx.prodFinEquiv d₁ d₂).symm.surjective α₁
        obtain ⟨⟨c₁, d₁'⟩, rfl⟩ := (TensorIdx.prodFinEquiv d₃ d₄).symm.surjective β₁
        simp only [e, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.prodCongr_apply,
          Prod.map_apply, Equiv.apply_symm_apply]
        rw [TensorIdx.mix_appendEquiv, TensorIdx.mix_appendEquiv,
          hiL, hiR, hiLn, hiRn, TensorIdx.mix_true, TensorIdx.mix_false,
          mix_prodFinEquiv_ft, mix_prodFinEquiv_tf]
        simp only [TensorSpace.tensorProd_apply_appendEquiv, star_mul,
          TensorSpace.rankTwoEquiv_symm_apply, Equiv.apply_symm_apply]
        ring)]
  simp only [TensorSpace.rankTwoEquiv_symm_apply, Equiv.apply_symm_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.frobenius_inner_eq_sum_conj_mul, starRingEnd_apply,
    mul_sub, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
  congr 1
  · conv_lhs => rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [Fintype.sum_prod_type]
  · conv_lhs => rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [Fintype.sum_prod_type]

/-- Proposition 2.5, forward direction: every solution `(U, V)` of the general
double matrix ODE `\eqref{B-3-1}` lifts via tensor product `T_j = U_j ⊗ V_j` to a solution of
the rank-4 Lohe tensor ODE with fused coupling `𝔎(0, κ, 0, 0) ⋆_c 𝔎(0, κ, 0, 0)` and fused
natural frequency tensor `A_j ⋆_F B_j`. -/
theorem doubleMatrixODE_to_loheTensorODE {N d₁ d₂ d₃ d₄ : ℕ} {κ : ℝ}
    {A : Fin N → NatFreqTensor [d₁, d₂]} {B : Fin N → NatFreqTensor [d₃, d₄]}
    {U₀ : Fin N → Matrix (Fin d₁) (Fin d₂) ℂ} {V₀ : Fin N → Matrix (Fin d₃) (Fin d₄) ℂ}
    {U : ℝ → Fin N → Matrix (Fin d₁) (Fin d₂) ℂ}
    {V : ℝ → Fin N → Matrix (Fin d₃) (Fin d₄) ℂ}
    (hsol : IsDoubleMatrixODE κ A B U₀ V₀ U V) :
    IsLoheTensorODE
      (fuseCoupling (rankTwoCoupling 0 κ 0 0) (rankTwoCoupling 0 κ 0 0))
      (fun j ↦ NatFreqTensor.fuseFreq (A j) (B j))
      (fun j ↦ TensorSpace.tensorProd
        ((TensorSpace.rankTwoEquiv d₁ d₂).symm (U₀ j))
        ((TensorSpace.rankTwoEquiv d₃ d₄).symm (V₀ j)))
      (fun t j ↦ TensorSpace.tensorProd
        ((TensorSpace.rankTwoEquiv d₁ d₂).symm (U t j))
        ((TensorSpace.rankTwoEquiv d₃ d₄).symm (V t j))) := by
  rw [isDoubleMatrixODE_iff] at hsol
  let TU : ℝ → Fin N → TensorSpace [d₁, d₂] :=
    fun s k ↦ (TensorSpace.rankTwoEquiv d₁ d₂).symm (U s k)
  let TV : ℝ → Fin N → TensorSpace [d₃, d₄] :=
    fun s k ↦ (TensorSpace.rankTwoEquiv d₃ d₄).symm (V s k)
  refine ⟨fun j ↦ by simp [hsol.1 j, hsol.2.1 j], fun t j ↦ ?_⟩
  have hTU_d : HasDerivAt (fun s ↦ TU s j)
      ((A j).apply (TU t j) +
        ((κ / (N : ℝ) : ℝ)) • ∑ k : Fin N,
          (TensorSpace.rankTwoEquiv d₁ d₂).symm
            (⟪V t j, V t k⟫_ℂ • (U t k * (U t j)ᴴ * U t j) -
             ⟪V t k, V t j⟫_ℂ • (U t j * (U t k)ᴴ * U t j))) t := by
    have hd := (((TensorSpace.rankTwoEquiv d₁ d₂).symm.toLinearEquiv.toLinearMap.restrictScalars
      ℝ).mkContinuous 1 (fun _ ↦ by dsimp; simp)).hasFDerivAt.comp_hasDerivAt t (hsol.2.2.1 t j)
    refine hd.congr_deriv ?_
    dsimp [ContinuousLinearMap.fderiv, LinearMap.mkContinuous_apply,
      LinearMap.coe_restrictScalars, LinearEquiv.coe_coe]
    have hsmulR : ∀ (r : ℝ) (M : Matrix (Fin d₁) (Fin d₂) ℂ),
        (TensorSpace.rankTwoEquiv d₁ d₂).symm (r • M) =
          (r : ℂ) • (TensorSpace.rankTwoEquiv d₁ d₂).symm M := fun _ _ ↦ rfl
    rw [map_add, hsmulR, map_sum, LinearIsometryEquiv.symm_apply_apply]; rfl
  have hTV_d : HasDerivAt (fun s ↦ TV s j)
      ((B j).apply (TV t j) +
        ((κ / (N : ℝ) : ℝ)) • ∑ k : Fin N,
          (TensorSpace.rankTwoEquiv d₃ d₄).symm
            (⟪U t j, U t k⟫_ℂ • (V t k * (V t j)ᴴ * V t j) -
             ⟪U t k, U t j⟫_ℂ • (V t j * (V t k)ᴴ * V t j))) t := by
    have hd := (((TensorSpace.rankTwoEquiv d₃ d₄).symm.toLinearEquiv.toLinearMap.restrictScalars
      ℝ).mkContinuous 1 (fun _ ↦ by dsimp; simp)).hasFDerivAt.comp_hasDerivAt t (hsol.2.2.2 t j)
    refine hd.congr_deriv ?_
    dsimp [ContinuousLinearMap.fderiv, LinearMap.mkContinuous_apply,
      LinearMap.coe_restrictScalars, LinearEquiv.coe_coe]
    have hsmulR : ∀ (r : ℝ) (M : Matrix (Fin d₃) (Fin d₄) ℂ),
        (TensorSpace.rankTwoEquiv d₃ d₄).symm (r • M) =
          (r : ℂ) • (TensorSpace.rankTwoEquiv d₃ d₄).symm M := fun _ _ ↦ rfl
    rw [map_add, hsmulR, map_sum, LinearIsometryEquiv.symm_apply_apply]; rfl
  refine (hasDerivAt_tensorProd hTU_d hTV_d).congr_deriv ?_
  dsimp only
  let K4 := fuseCoupling (rankTwoCoupling 0 κ 0 0) (rankTwoCoupling 0 κ 0 0)
  let e4 : (Fin ([d₁, d₂] ++ [d₃, d₄]).length → Bool) ≃ (Fin 2 → Bool) × (Fin 2 → Bool) :=
    ⟨fun i ↦ (fun a ↦ i (Fin.castAdd 2 a), fun b ↦ i (Fin.natAdd 2 b)),
     fun p ↦ Fin.append (m := 2) (n := 2) p.1 p.2,
     fun i ↦ by ext r; fin_cases r <;> rfl,
     fun p ↦ Prod.ext (by ext a; fin_cases a <;> rfl) (by ext b; fin_cases b <;> rfl)⟩
  have hsum4 : (∑ i : Fin ([d₁, d₂] ++ [d₃, d₄]).length → Bool,
      ((K4 i / (N : ℝ) : ℝ)) • ∑ k : Fin N,
        loheTensorCouplingTerm (d := [d₁, d₂] ++ [d₃, d₄]) i
          (TensorSpace.tensorProd (TU t j) (TV t j))
          (TensorSpace.tensorProd (TU t k) (TV t k))) =
      ((κ / (N : ℝ) : ℝ)) • ∑ k : Fin N,
        (TensorSpace.tensorProd
            ((TensorSpace.rankTwoEquiv d₁ d₂).symm
              (⟪V t j, V t k⟫_ℂ • (U t k * (U t j)ᴴ * U t j) -
               ⟪V t k, V t j⟫_ℂ • (U t j * (U t k)ᴴ * U t j)))
            (TV t j) +
         TensorSpace.tensorProd
            (TU t j)
            ((TensorSpace.rankTwoEquiv d₃ d₄).symm
              (⟪U t j, U t k⟫_ℂ • (V t k * (V t j)ᴴ * V t j) -
               ⟪U t k, U t j⟫_ℂ • (V t j * (V t k)ᴴ * V t j)))) := by
    rw [Fintype.sum_equiv e4 _ (fun p ↦
        ((K4 (Fin.append (m := 2) (n := 2) p.1 p.2) / (N : ℝ) : ℝ)) • ∑ k : Fin N,
          loheTensorCouplingTerm (d := [d₁, d₂] ++ [d₃, d₄])
            (Fin.append (m := 2) (n := 2) p.1 p.2)
            (TensorSpace.tensorProd (TU t j) (TV t j))
            (TensorSpace.tensorProd (TU t k) (TV t k)))
      (fun i ↦ by
        have hi : Fin.append (m := 2) (n := 2) (e4 i).1 (e4 i).2 = i := by
          ext r; fin_cases r <;> rfl
        rw [hi]), Fintype.sum_prod_type]
    have hK4_val : ∀ (p₁ p₂ : Fin 2 → Bool),
        K4 (Fin.append (m := 2) (n := 2) p₁ p₂) =
          (if p₂ = onesVec 2 then rankTwoCoupling 0 κ 0 0 p₁ else 0) +
          (if p₁ = onesVec 2 then rankTwoCoupling 0 κ 0 0 p₂ else 0) := fun p₁ p₂ ↦ by
      dsimp [K4]; rw [fuseCoupling_eq_kronecker]
      have h1 : (fun a : Fin 2 ↦ Fin.append (m := 2) (n := 2) p₁ p₂ (Fin.castAdd 2 a)) = p₁ := by
        ext a; fin_cases a <;> rfl
      have h2 : (fun b : Fin 2 ↦ Fin.append (m := 2) (n := 2) p₁ p₂ (Fin.natAdd 2 b)) = p₂ := by
        ext b; fin_cases b <;> rfl
      rw [h1, h2]
    let f2 : (Fin 2 → Bool) → (Fin 2 → Bool) → TensorSpace ([d₁, d₂] ++ [d₃, d₄]) :=
      fun p₁ p₂ ↦
        ((K4 (Fin.append (m := 2) (n := 2) p₁ p₂) / (N : ℝ) : ℝ)) • ∑ k : Fin N,
          loheTensorCouplingTerm (d := [d₁, d₂] ++ [d₃, d₄])
            (Fin.append (m := 2) (n := 2) p₁ p₂)
            (TensorSpace.tensorProd (TU t j) (TV t j))
            (TensorSpace.tensorProd (TU t k) (TV t k))
    have hsum1 : ∀ g : (Fin 2 → Bool) → TensorSpace ([d₁, d₂] ++ [d₃, d₄]),
        ∑ q : Fin 2 → Bool, g q =
          g ![false, false] + g ![false, true] + g ![true, false] + g ![true, true] := fun g ↦ by
      let e2 : (Fin 2 → Bool) ≃ Bool × Bool :=
        ⟨fun q ↦ (q 0, q 1), fun b ↦ ![b.1, b.2],
         fun q ↦ by ext r; fin_cases r <;> rfl, fun _ ↦ rfl⟩
      rw [Fintype.sum_equiv e2 g (fun b ↦ g ![b.1, b.2])
        (fun q ↦ by congr 1; ext r; fin_cases r <;> rfl), Fintype.sum_prod_type]
      simp only [Fintype.sum_bool]; abel
    have h00 : (![false, false] : Fin 2 → Bool) ≠ onesVec 2 := fun h ↦ by
      have := congrFun h 0; simp only [onesVec_apply] at this; exact absurd this (by decide)
    have h01 : (![false, true] : Fin 2 → Bool) ≠ onesVec 2 := fun h ↦ by
      have := congrFun h 0; simp only [onesVec_apply] at this; exact absurd this (by decide)
    have h10 : (![true, false] : Fin 2 → Bool) ≠ onesVec 2 := fun h ↦ by
      have := congrFun h 1; simp only [onesVec_apply] at this; exact absurd this (by decide)
    have h11 : (![true, true] : Fin 2 → Bool) = onesVec 2 := by ext r; fin_cases r <;> rfl
    have hsum_split : ∑ p₁, ∑ p₂, f2 p₁ p₂ =
        f2 ![false, true] (onesVec 2) + f2 (onesVec 2) ![false, true] := by
      rw [hsum1]; simp_rw [hsum1]
      simp only [f2, hK4_val, h00, h01, h10, h11, ↓reduceIte, rankTwoCoupling_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, onesVec_apply,
        zero_div, zero_smul, zero_add, add_zero]
    change ∑ p₁, ∑ p₂, f2 p₁ p₂ = _
    rw [hsum_split]; dsimp [f2]; rw [hK4_val, hK4_val]
    simp only [h01, ↓reduceIte, rankTwoCoupling_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_add, add_zero]
    rw [← smul_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [loheTensorCouplingTerm_tensorProd_left_01 (U t j) (U t k) (V t j) (V t k),
      loheTensorCouplingTerm_tensorProd_right_01 (U t j) (U t k) (V t j) (V t k)]
  rw [loheTensorRHS_def, NatFreqTensor.fuseFreq_apply_tensorProd, hsum4]
  have hsum_l : ∀ (s : Finset (Fin N)) (f : Fin N → TensorSpace [d₁, d₂])
      (Y : TensorSpace [d₃, d₄]),
      TensorSpace.tensorProd (∑ k ∈ s, f k) Y = ∑ k ∈ s, TensorSpace.tensorProd (f k) Y := by
    intro s f Y; ext γ; obtain ⟨⟨α, β⟩, rfl⟩ := (TensorIdx.appendEquiv _ _).surjective γ
    simp [Finset.sum_mul]
  have hsum_r : ∀ (s : Finset (Fin N)) (X : TensorSpace [d₁, d₂])
      (g : Fin N → TensorSpace [d₃, d₄]),
      TensorSpace.tensorProd X (∑ k ∈ s, g k) = ∑ k ∈ s, TensorSpace.tensorProd X (g k) := by
    intro s X g; ext γ; obtain ⟨⟨α, β⟩, rfl⟩ := (TensorIdx.appendEquiv _ _).surjective γ
    simp [Finset.mul_sum]
  have hsmul_l : ∀ (r : ℝ) (X : TensorSpace [d₁, d₂]) (Y : TensorSpace [d₃, d₄]),
      TensorSpace.tensorProd (r • X) Y = r • TensorSpace.tensorProd X Y := fun r X Y ↦ by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), TensorSpace.tensorProd_smul_left,
      ← RCLike.real_smul_eq_coe_smul (K := ℂ)]
  have hsmul_r : ∀ (r : ℝ) (X : TensorSpace [d₁, d₂]) (Y : TensorSpace [d₃, d₄]),
      TensorSpace.tensorProd X (r • Y) = r • TensorSpace.tensorProd X Y := fun r X Y ↦ by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), TensorSpace.tensorProd_smul_right,
      ← RCLike.real_smul_eq_coe_smul (K := ℂ)]
  rw [TensorSpace.tensorProd_add_left, TensorSpace.tensorProd_add_right,
    hsmul_l, hsmul_r, hsum_l, hsum_r]
  simp only [smul_add, Finset.sum_add_distrib]
  abel

/-- Proposition 2.5, converse direction: any rank-4 Lohe tensor ODE solution
with fused coupling `𝔎(0, κ, 0, 0) ⋆_c 𝔎(0, κ, 0, 0)`, fused frequency tensor `A_j ⋆_F B_j`,
and factorized initial data `U_j^0 ⊗ V_j^0` remains factorized `T_j(t) = U_j(t) ⊗ V_j(t)` for
all `t : ℝ`, where `(U, V)` solves `IsDoubleMatrixODE κ A B U₀ V₀ U V`. -/
theorem loheTensorODE_to_doubleMatrixODE {N d₁ d₂ d₃ d₄ : ℕ} {κ : ℝ}
    {A : Fin N → NatFreqTensor [d₁, d₂]} {B : Fin N → NatFreqTensor [d₃, d₄]}
    {U₀ : Fin N → Matrix (Fin d₁) (Fin d₂) ℂ} {V₀ : Fin N → Matrix (Fin d₃) (Fin d₄) ℂ}
    {T : ℝ → Fin N → TensorSpace ([d₁, d₂] ++ [d₃, d₄])}
    (hsol : IsLoheTensorODE
      (fuseCoupling (rankTwoCoupling 0 κ 0 0) (rankTwoCoupling 0 κ 0 0))
      (fun j ↦ NatFreqTensor.fuseFreq (A j) (B j))
      (fun j ↦ TensorSpace.tensorProd
        ((TensorSpace.rankTwoEquiv d₁ d₂).symm (U₀ j))
        ((TensorSpace.rankTwoEquiv d₃ d₄).symm (V₀ j))) T) :
    ∃ (U : ℝ → Fin N → Matrix (Fin d₁) (Fin d₂) ℂ)
      (V : ℝ → Fin N → Matrix (Fin d₃) (Fin d₄) ℂ),
      IsDoubleMatrixODE κ A B U₀ V₀ U V ∧
      ∀ t j, T t j = TensorSpace.tensorProd
        ((TensorSpace.rankTwoEquiv d₁ d₂).symm (U t j))
        ((TensorSpace.rankTwoEquiv d₃ d₄).symm (V t j)) := by
  obtain ⟨⟨U, V⟩, hUV, -⟩ := existsUnique_doubleMatrixODE κ A B U₀ V₀
  dsimp only at hUV
  obtain ⟨_, -, huniq⟩ := existsUnique_loheTensorODE
    (fuseCoupling (rankTwoCoupling 0 κ 0 0) (rankTwoCoupling 0 κ 0 0))
    (fun j ↦ NatFreqTensor.fuseFreq (A j) (B j))
    (fun j ↦ TensorSpace.tensorProd
      ((TensorSpace.rankTwoEquiv d₁ d₂).symm (U₀ j))
      ((TensorSpace.rankTwoEquiv d₃ d₄).symm (V₀ j)))
  have heq := (huniq T hsol).trans (huniq _ (doubleMatrixODE_to_loheTensorODE hUV)).symm
  exact ⟨U, V, hUV, fun t j ↦ congrFun (congrFun heq t) j⟩

/-- Characteristic symbol of the unit-norm rectangular double matrix model `\eqref{B-3-1}`,
formed by fusing the two rank-2 generalized Lohe matrix characteristic symbols. -/
@[expose] def doubleMatrixCharSymbol {N d₁ d₂ d₃ d₄ : ℕ} (κ : ℝ)
    (A : Fin N → NatFreqTensor [d₁, d₂]) (B : Fin N → NatFreqTensor [d₃, d₄])
    {U₀ : Fin N → Matrix (Fin d₁) (Fin d₂) ℂ} {V₀ : Fin N → Matrix (Fin d₃) (Fin d₄) ℂ}
    (hU₀ : ∀ j, ‖U₀ j‖ = 1) (hV₀ : ∀ j, ‖V₀ j‖ = 1) : CharSymbol N :=
  genLoheMatrixCharSymbol κ 0 A U₀ hU₀ * genLoheMatrixCharSymbol κ 0 B V₀ hV₀

/-- Unit-norm characteristic-symbol equivalence (`\label{P2.5}`, forward): every solution of
`IsDoubleMatrixODE` with unit-norm initial data `‖U₀ j‖ = 1, ‖V₀ j‖ = 1` induces a solution of
`IsLoheTensorSol (doubleMatrixCharSymbol κ A B hU₀ hV₀)`. -/
theorem doubleMatrixODE_to_loheTensorSol {N d₁ d₂ d₃ d₄ : ℕ} {κ : ℝ}
    {A : Fin N → NatFreqTensor [d₁, d₂]} {B : Fin N → NatFreqTensor [d₃, d₄]}
    {U₀ : Fin N → Matrix (Fin d₁) (Fin d₂) ℂ} {V₀ : Fin N → Matrix (Fin d₃) (Fin d₄) ℂ}
    (hU₀ : ∀ j, ‖U₀ j‖ = 1) (hV₀ : ∀ j, ‖V₀ j‖ = 1)
    {U : ℝ → Fin N → Matrix (Fin d₁) (Fin d₂) ℂ}
    {V : ℝ → Fin N → Matrix (Fin d₃) (Fin d₄) ℂ}
    (hsol : IsDoubleMatrixODE κ A B U₀ V₀ U V) :
    IsLoheTensorSol (doubleMatrixCharSymbol κ A B hU₀ hV₀)
      (fun t j ↦ TensorSpace.tensorProd
        ((TensorSpace.rankTwoEquiv d₁ d₂).symm (U t j))
        ((TensorSpace.rankTwoEquiv d₃ d₄).symm (V t j))) :=
  doubleMatrixODE_to_loheTensorODE hsol

/-- Unit-norm characteristic-symbol equivalence (`\label{P2.5}`, converse): every solution of
`IsLoheTensorSol (doubleMatrixCharSymbol κ A B hU₀ hV₀)` factors as `U_j(t) ⊗ V_j(t)` with
`‖U_j(t)‖ = 1`, `‖V_j(t)‖ = 1`, and `IsDoubleMatrixODE κ A B U₀ V₀ U V`. -/
theorem loheTensorSol_to_doubleMatrixODE {N d₁ d₂ d₃ d₄ : ℕ} {κ : ℝ}
    {A : Fin N → NatFreqTensor [d₁, d₂]} {B : Fin N → NatFreqTensor [d₃, d₄]}
    {U₀ : Fin N → Matrix (Fin d₁) (Fin d₂) ℂ} {V₀ : Fin N → Matrix (Fin d₃) (Fin d₄) ℂ}
    (hU₀ : ∀ j, ‖U₀ j‖ = 1) (hV₀ : ∀ j, ‖V₀ j‖ = 1)
    {T : ℝ → Fin N → TensorSpace (doubleMatrixCharSymbol κ A B hU₀ hV₀).size}
    (hsol : IsLoheTensorSol (doubleMatrixCharSymbol κ A B hU₀ hV₀) T) :
    ∃ (U : ℝ → Fin N → Matrix (Fin d₁) (Fin d₂) ℂ)
      (V : ℝ → Fin N → Matrix (Fin d₃) (Fin d₄) ℂ),
      IsDoubleMatrixODE κ A B U₀ V₀ U V ∧
      (∀ t j, ‖U t j‖ = 1 ∧ ‖V t j‖ = 1) ∧
      ∀ t j, T t j = TensorSpace.tensorProd
        ((TensorSpace.rankTwoEquiv d₁ d₂).symm (U t j))
        ((TensorSpace.rankTwoEquiv d₃ d₄).symm (V t j)) := by
  obtain ⟨U, V, hUV, hprod⟩ := loheTensorODE_to_doubleMatrixODE hsol
  exact ⟨U, V, hUV, fun t j ↦ ⟨(hUV.norm_eq t j).1.trans (hU₀ j),
    (hUV.norm_eq t j).2.trans (hV₀ j)⟩, hprod⟩

/-- Unitary-group `U(d₁) × U(d₂)` version of Proposition 2.5: every solution `(U, V)` of
`IsDoubleMatrixSol κ H G U₀ V₀ U V` lifts via `T_j = U_j ⊗ V_j` to `IsLoheTensorODE` on
`[d₁, d₁, d₂, d₂]`. -/
theorem doubleMatrixSol_to_loheTensorODE {N d₁ d₂ : ℕ} {κ : ℝ}
    {H : Fin N → Matrix (Fin d₁) (Fin d₁) ℂ} {G : Fin N → Matrix (Fin d₂) (Fin d₂) ℂ}
    (hH : ∀ j, (H j).IsHermitian) (hG : ∀ j, (G j).IsHermitian)
    {U₀ : Fin N → Matrix (Fin d₁) (Fin d₁) ℂ} {V₀ : Fin N → Matrix (Fin d₂) (Fin d₂) ℂ}
    {U : ℝ → Fin N → Matrix (Fin d₁) (Fin d₁) ℂ}
    {V : ℝ → Fin N → Matrix (Fin d₂) (Fin d₂) ℂ}
    (hsol : IsDoubleMatrixSol κ H G U₀ V₀ U V) :
    IsLoheTensorODE
      (fuseCoupling (rankTwoCoupling 0 κ 0 0) (rankTwoCoupling 0 κ 0 0))
      (fun j ↦ NatFreqTensor.fuseFreq
        (NatFreqTensor.fuseFreq (hermitianNatFreq (H j) (hH j)) 0)
        (NatFreqTensor.fuseFreq (hermitianNatFreq (G j) (hG j)) 0))
      (fun j ↦ TensorSpace.tensorProd
        ((TensorSpace.rankTwoEquiv d₁ d₁).symm (U₀ j))
        ((TensorSpace.rankTwoEquiv d₂ d₂).symm (V₀ j)))
      (fun t j ↦ TensorSpace.tensorProd
        ((TensorSpace.rankTwoEquiv d₁ d₁).symm (U t j))
        ((TensorSpace.rankTwoEquiv d₂ d₂).symm (V t j))) :=
  doubleMatrixODE_to_loheTensorODE
    ((isDoubleMatrixSol_iff_isDoubleMatrixODE κ H G hH hG U₀ V₀ U V).1 hsol).2.2

/-- Converse unitary-group `U(d₁) × U(d₂)` version of Proposition 2.5: if `U₀ j ∈ U(d₁)` and
`V₀ j ∈ U(d₂)`, any factorized rank-4 Lohe tensor ODE solution recovers a solution of
`IsDoubleMatrixSol κ H G U₀ V₀ U V`. -/
theorem loheTensorODE_to_doubleMatrixSol {N d₁ d₂ : ℕ} {κ : ℝ}
    {H : Fin N → Matrix (Fin d₁) (Fin d₁) ℂ} {G : Fin N → Matrix (Fin d₂) (Fin d₂) ℂ}
    (hH : ∀ j, (H j).IsHermitian) (hG : ∀ j, (G j).IsHermitian)
    {U₀ : Fin N → Matrix (Fin d₁) (Fin d₁) ℂ} {V₀ : Fin N → Matrix (Fin d₂) (Fin d₂) ℂ}
    (hU₀ : ∀ j, U₀ j ∈ Matrix.unitaryGroup (Fin d₁) ℂ)
    (hV₀ : ∀ j, V₀ j ∈ Matrix.unitaryGroup (Fin d₂) ℂ)
    {T : ℝ → Fin N → TensorSpace ([d₁, d₁] ++ [d₂, d₂])}
    (hsol : IsLoheTensorODE
      (fuseCoupling (rankTwoCoupling 0 κ 0 0) (rankTwoCoupling 0 κ 0 0))
      (fun j ↦ NatFreqTensor.fuseFreq
        (NatFreqTensor.fuseFreq (hermitianNatFreq (H j) (hH j)) 0)
        (NatFreqTensor.fuseFreq (hermitianNatFreq (G j) (hG j)) 0))
      (fun j ↦ TensorSpace.tensorProd
        ((TensorSpace.rankTwoEquiv d₁ d₁).symm (U₀ j))
        ((TensorSpace.rankTwoEquiv d₂ d₂).symm (V₀ j))) T) :
    ∃ (U : ℝ → Fin N → Matrix (Fin d₁) (Fin d₁) ℂ)
      (V : ℝ → Fin N → Matrix (Fin d₂) (Fin d₂) ℂ),
      IsDoubleMatrixSol κ H G U₀ V₀ U V ∧
      ∀ t j, T t j = TensorSpace.tensorProd
        ((TensorSpace.rankTwoEquiv d₁ d₁).symm (U t j))
        ((TensorSpace.rankTwoEquiv d₂ d₂).symm (V t j)) := by
  obtain ⟨U, V, hUV, hprod⟩ := loheTensorODE_to_doubleMatrixODE hsol
  exact ⟨U, V,
    (isDoubleMatrixSol_iff_isDoubleMatrixODE κ H G hH hG U₀ V₀ U V).2 ⟨hU₀, hV₀, hUV⟩, hprod⟩

end Prop25

end Papers.arxiv_2112_14272

end

end
