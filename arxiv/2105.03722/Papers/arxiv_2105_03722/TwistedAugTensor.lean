module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Priyanshu Chakraborty, S. Eswara Rao,
   "Partial classification of irreducible modules for loop-Witt algebras", arXiv:2105.03722v1,
   https://arxiv.org/abs/2105.03722. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Algebra.Lie.Witt.WeightClassification

/-!
# One-Variable Twisted Augmentation Tensor Module (Section 4)

This module formalizes the first part of Section 4 (lines 393–415) of Chakraborty and Eswara Rao
(`arXiv:2105.03722v1`):

* The augmentation elements $I(r) = (t^r - 1) d \in A \rtimes \mathrm{Der}_K(A)$ (`oneVarAugElem`),
  their Lie subalgebra $T' = \mathfrak{m} d$ (`oneVarTPrime`), and **Lemma 2.4** (``,
  `lemma_2_4`).
* Weight-space characterization of $W = \mathrm{span}_K \{t^r v - v : v \in V_\alpha,
  r \in \mathbb{Z}\}$ (`oneVar_span_weightSpace_eq_augActionSubmodule`).
* The twisted tensor module $\overline{V}^\alpha \otimes A$ (`TwistedAugTensor`) over
  $K[t^{\pm 1}] \rtimes \mathrm{Der}_K(K[t^{\pm 1}])$ with action formula (2.18)
  (`TwistedAugTensor.wittDerivOne_lie_tmul`, `TwistedAugTensor.wittMonomial_lie_tmul`).
-/

public section

namespace Papers.arxiv_2105_03722

open Derivation
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

section OneVarTPrimeAndLemma24

variable (K : Type*) [CommRing K]

/-- The augmentation derivation element $I(r) = (t^r - 1) d \in A \rtimes \mathrm{Der}_K(A)$
for $n = 1$ (Section 4, line 400). -/
noncomputable def oneVarAugElem (r : ℤ) : wittSemiDirect K 1 :=
  wittInr (wittAugDerivOne K r)

theorem oneVarAugElem_def (r : ℤ) :
    oneVarAugElem K r = wittInr (wittAugDerivOne K r) := by
  rfl

@[simp] theorem oneVarAugElem_zero : oneVarAugElem K 0 = 0 := by
  rw [oneVarAugElem_def, wittAugDerivOne_zero, wittInr_zero]

theorem oneVarAugElem_eq_sub (r : ℤ) :
    oneVarAugElem K r = wittInr (wittDerivOne r) - wittInr (wittDerivOne 0) := by
  rw [oneVarAugElem_def, wittAugDerivOne_eq_sub, wittInr_sub]

/-- **Lemma 2.4** (`` of `arXiv:2105.03722v1`):
$[I(r), I(s)] = (s - r) I(r + s) + r I(r) - s I(s)$. -/
theorem lemma_2_4 (r s : ℤ) :
    ⁅oneVarAugElem K r, oneVarAugElem K s⁆ =
      ((s - r : ℤ) : K) • oneVarAugElem K (r + s) +
        (r : K) • oneVarAugElem K r - (s : K) • oneVarAugElem K s := by
  simp only [oneVarAugElem_def, lie_wittInr, lie_wittAugDerivOne, wittInr_sub, wittInr_add,
    wittInr_smul]

/-- The Lie subalgebra $T' = \mathrm{span}_K \{I(r) : r \in \mathbb{Z}\} = \mathfrak{m} d \le
A \rtimes \mathrm{Der}_K(A)$ (Section 4, line 400). -/
noncomputable def oneVarTPrime : LieSubalgebra K (wittSemiDirect K 1) where
  toSubmodule := Submodule.span K (Set.range (oneVarAugElem K))
  lie_mem' {x y} hx hy := by
    induction hx using Submodule.span_induction with
    | zero => rw [zero_lie]; exact Submodule.zero_mem _
    | add x₁ x₂ _ _ ih₁ ih₂ => rw [add_lie]; exact Submodule.add_mem _ ih₁ ih₂
    | smul c x₁ _ ih => rw [smul_lie]; exact Submodule.smul_mem _ c ih
    | mem _ hx₀ =>
      rcases hx₀ with ⟨r, rfl⟩
      induction hy using Submodule.span_induction with
      | zero => rw [lie_zero]; exact Submodule.zero_mem _
      | add y₁ y₂ _ _ ih₁ ih₂ => rw [lie_add]; exact Submodule.add_mem _ ih₁ ih₂
      | smul c y₁ _ ih => rw [lie_smul]; exact Submodule.smul_mem _ c ih
      | mem _ hy₀ =>
        rcases hy₀ with ⟨s, rfl⟩
        rw [lemma_2_4]
        refine Submodule.sub_mem _ (Submodule.add_mem _ ?_ ?_) ?_
        · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨r + s, rfl⟩)
        · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
        · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)

theorem toSubmodule_oneVarTPrime_eq_span :
    (oneVarTPrime K).toSubmodule = Submodule.span K (Set.range (oneVarAugElem K)) := by
  rfl

/-- Canonical Lie algebra isomorphism between `augIdealDerivSubalgebra K 1 1 le_rfl`
($\mathfrak{m} d$) and `oneVarTPrime K` ($T' \le A \rtimes \mathrm{Der}_K(A)$). -/
noncomputable def oneVarTPrimeEquiv :
    augIdealDerivSubalgebra K 1 1 le_rfl ≃ₗ⁅K⁆ oneVarTPrime K :=
  let ι : augIdealDerivSubalgebra K 1 1 le_rfl →ₗ⁅K⁆ wittSemiDirect K 1 :=
    { toFun := fun x ↦ wittInr (x : Derivation K (AddMonoidAlgebra K (Fin 1 → ℤ))
        (AddMonoidAlgebra K (Fin 1 → ℤ)))
      map_add' := fun x y ↦ wittInr_add x.1 y.1
      map_smul' := fun c x ↦ wittInr_smul c x.1
      map_lie' := fun {x y} ↦ (lie_wittInr x.1 y.1).symm }
  have hmem : ∀ x : augIdealDerivSubalgebra K 1 1 le_rfl, ι x ∈ oneVarTPrime K := fun x ↦ by
    suffices h : ∀ D ∈ (augIdealDerivSubalgebra K 1 1 le_rfl).toSubmodule,
        wittInr D ∈ oneVarTPrime K from h x.1 x.2
    intro D hD
    rw [toSubmodule_augIdealDerivSubalgebra_one_eq_span] at hD
    induction hD using Submodule.span_induction with
    | zero => rw [wittInr_zero]; exact (oneVarTPrime K).zero_mem
    | add a b _ _ iha ihb =>
      rw [wittInr_add]
      exact add_mem iha ihb
    | smul c a _ ih =>
      rw [wittInr_smul]
      exact Submodule.smul_mem _ c ih
    | mem _ hx₀ =>
      rcases hx₀ with ⟨r, rfl⟩
      exact Submodule.subset_span ⟨r, rfl⟩
  let f : augIdealDerivSubalgebra K 1 1 le_rfl →ₗ⁅K⁆ oneVarTPrime K :=
    { toFun := fun x ↦ ⟨ι x, hmem x⟩
      map_add' := fun x y ↦ Subtype.ext (ι.map_add x y)
      map_smul' := fun c x ↦ Subtype.ext (ι.map_smul c x)
      map_lie' := fun {x y} ↦ Subtype.ext (LieHom.map_lie ι x y) }
  have hinj : Function.Injective f := fun x y h ↦
    Subtype.ext (wittInr_injective (congrArg Subtype.val h))
  have hsurj : Function.Surjective f := fun ⟨z, hz⟩ ↦ by
    suffices h : ∀ w ∈ (oneVarTPrime K).toSubmodule,
        ∃ x : augIdealDerivSubalgebra K 1 1 le_rfl, ι x = w by
      obtain ⟨x, hx⟩ := h z hz
      exact ⟨x, Subtype.ext hx⟩
    intro w hw
    rw [toSubmodule_oneVarTPrime_eq_span] at hw
    induction hw using Submodule.span_induction with
    | zero => exact ⟨0, _root_.map_zero ι⟩
    | add _ _ _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨x₁, hx₁⟩
      rcases ih₂ with ⟨x₂, hx₂⟩
      exact ⟨x₁ + x₂, (_root_.map_add ι x₁ x₂).trans (congrArg₂ (· + ·) hx₁ hx₂)⟩
    | smul c _ _ ih =>
      rcases ih with ⟨x, hx⟩
      exact ⟨c • x, (_root_.map_smul ι c x).trans (congrArg (c • ·) hx)⟩
    | mem _ hz₀ =>
      rcases hz₀ with ⟨r, rfl⟩
      exact ⟨⟨wittAugDerivOne K r, wittAugDerivOne_mem_augIdealDerivSubalgebra K r⟩, rfl⟩
  LieEquiv.ofBijective f ⟨hinj, hsurj⟩

end OneVarTPrimeAndLemma24

section OneVarWeightSpan

variable {K : Type*} {V : Type*}
  [Field K] [AddCommGroup V] [Module K V]
  [Module (AddMonoidAlgebra K (Fin 1 → ℤ)) V]
  [IsScalarTower K (AddMonoidAlgebra K (Fin 1 → ℤ)) V]
  [LieRingModule (wittSemiDirect K 1) V] [LieModule K (wittSemiDirect K 1) V]
  [IsAssociativeWittSemiDirectModule K 1 V]

/-- **Section 4, line 404**:
$W = \mathrm{span}_K \{t^r \cdot v - v : v \in V_\alpha, r \in \mathbb{Z}\}$ coincides with
`augActionSubmodule K 1 V`. -/
theorem oneVar_span_weightSpace_eq_augActionSubmodule (α : Fin 1 → K)
    (hdir : DirectSum.IsInternal (fun m : Fin 1 → ℤ ↦
      LieModule.weightSpace V (wittCartanWeight K 1 (α + fun i ↦ (m i : K))))) :
    Submodule.span K {w : V | ∃ (r : Fin 1 → ℤ)
        (v : LieModule.weightSpace V (wittCartanWeight K 1 α)),
        ⁅wittMonomial (K := K) r, (v : V)⁆ - (v : V) = w} =
      augActionSubmodule K 1 V := by
  let S := Submodule.span K {w : V | ∃ (r : Fin 1 → ℤ)
      (v : LieModule.weightSpace V (wittCartanWeight K 1 α)),
      ⁅wittMonomial (K := K) r, (v : V)⁆ - (v : V) = w}
  have hle : S ≤ augActionSubmodule K 1 V := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨r, v, rfl⟩
    have hsub : AddMonoidAlgebra.single r (1 : K) • (v : V) - (v : V) =
        (AddMonoidAlgebra.single r (1 : K) - 1) • (v : V) := by
      rw [sub_smul, one_smul]
    rw [lie_wittMonomial_eq_smul, hsub]
    exact single_sub_one_smul_mem_augActionSubmodule (K := K) r (v : V)
  refine le_antisymm hle ?_
  let W : (Fin 1 → ℤ) → Submodule K V := fun m ↦
    (LieModule.weightSpace V (wittCartanWeight K 1 (α + fun i ↦ (m i : K)))).toSubmodule
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap W) hdir
  let shiftBack : DirectSum (Fin 1 → ℤ) (fun m ↦ W m) →ₗ[K]
      LieModule.weightSpace V (wittCartanWeight K 1 α) :=
    DirectSum.toModule K (Fin 1 → ℤ) _
      (fun m ↦ (wittWeightSpaceEquiv (K := K) (n := 1) (V := V) α m).symm.toLinearMap)
  have hdiff_mem : ∀ d : DirectSum (Fin 1 → ℤ) (fun m ↦ W m),
      e d - (shiftBack d : V) ∈ S := fun d ↦ by
    induction d using DirectSum.induction_on with
    | zero => simp
    | of m u =>
      have he_of : e (DirectSum.of (fun i ↦ W i) m u) = (u : V) := by
        change DirectSum.coeLinearMap W (DirectSum.of (fun i ↦ W i) m u) = (u : V)
        exact DirectSum.coeLinearMap_of W m u
      let u₀ : LieModule.weightSpace V (wittCartanWeight K 1 α) :=
        (wittWeightSpaceEquiv (K := K) (n := 1) (V := V) α m).symm u
      have hsb_of : shiftBack (DirectSum.of (fun i ↦ W i) m u) = u₀ := by
        change DirectSum.toModule K (Fin 1 → ℤ) _
          (fun k ↦ (wittWeightSpaceEquiv (K := K) (n := 1) (V := V) α k).symm.toLinearMap)
          (DirectSum.of (fun i ↦ W i) m u) = u₀
        rw [← DirectSum.lof_eq_of (R := K)]
        erw [DirectSum.toModule_lof]
        rfl
      have hu_eq : (u : V) = ⁅wittMonomial (K := K) m, (u₀ : V)⁆ := by
        rw [← wittWeightSpaceEquiv_apply (K := K) (n := 1) (V := V) α m u₀]
        exact (congrArg Subtype.val
          ((wittWeightSpaceEquiv (K := K) (n := 1) (V := V) α m).apply_symm_apply u)).symm
      rw [he_of, hsb_of, hu_eq]
      exact Submodule.subset_span ⟨m, u₀, rfl⟩
    | add d₁ d₂ hd₁ hd₂ =>
      rw [_root_.map_add, _root_.map_add, Submodule.coe_add, ← sub_add_sub_comm]
      exact S.add_mem hd₁ hd₂
  intro w hw
  have hd := hdiff_mem (e.symm w)
  rw [e.apply_symm_apply] at hd
  have hsb_mem : (shiftBack (e.symm w) : V) ∈ augActionSubmodule K 1 V := by
    have heq : (shiftBack (e.symm w) : V) = w - (w - (shiftBack (e.symm w) : V)) := by abel
    rw [heq]
    exact (augActionSubmodule K 1 V).sub_mem hw (hle hd)
  have hq0 : augQuotEquivWeightSpace α hdir (shiftBack (e.symm w)) = 0 := by
    rw [augQuotEquivWeightSpace_apply, Submodule.Quotient.mk_eq_zero]
    exact hsb_mem
  have hsb0 : shiftBack (e.symm w) = 0 :=
    (augQuotEquivWeightSpace α hdir).injective (by simpa using hq0)
  rw [hsb0, ZeroMemClass.coe_zero, sub_zero] at hd
  exact hd

/-- Lie invariance of Cartan weight spaces under `wittSemiDirectDeriv u r` for general `n`. -/
theorem lie_wittSemiDirectDeriv_mem_weightSpace {n : ℕ} {V' : Type*}
    [AddCommGroup V'] [Module K V']
    [LieRingModule (wittSemiDirect K n) V'] [LieModule K (wittSemiDirect K n) V']
    {α : Fin n → K} {v : V'}
    (hv : v ∈ LieModule.weightSpace V' (wittCartanWeight K n α))
    (u : Fin n → K) (r : Fin n → ℤ) :
    ⁅wittSemiDirectDeriv (K := K) u r, v⁆ ∈
      LieModule.weightSpace V' (wittCartanWeight K n (α + fun i ↦ (r i : K))) := by
  rw [LieModule.mem_weightSpace] at hv ⊢
  intro h
  obtain ⟨c, w, hcw⟩ := mem_wittSemiDirectCartan_iff.mp h.2
  have hh_eq : h = ⟨c • wittMonomial 0 + wittSemiDirectDeriv w 0, hcw ▸ h.2⟩ :=
    Subtype.ext hcw.symm
  have h1 := hv ⟨c • wittMonomial 0 + wittSemiDirectDeriv w 0,
    mem_wittSemiDirectCartan_iff.mpr ⟨c, w, rfl⟩⟩
  rw [LieSubalgebra.coe_bracket_of_module, wittCartanWeight_apply_mk] at h1
  rw [hh_eq, LieSubalgebra.coe_bracket_of_module, wittCartanWeight_apply_mk]
  change ⁅c • wittMonomial (K := K) 0 + wittSemiDirectDeriv w 0,
      ⁅wittSemiDirectDeriv u r, v⁆⁆ =
    (c + w ⬝ᵥ (α + fun i ↦ (r i : K))) • ⁅wittSemiDirectDeriv u r, v⁆
  rw [add_lie, smul_lie]
  have hcomm : ⁅wittMonomial (K := K) (0 : Fin n → ℤ), ⁅wittSemiDirectDeriv u r, v⁆⁆ =
      ⁅wittSemiDirectDeriv u r, ⁅wittMonomial (K := K) (0 : Fin n → ℤ), v⁆⁆ := by
    rw [leibniz_lie, ← lie_skew (wittMonomial 0) (wittSemiDirectDeriv u r),
      lie_wittSemiDirectDeriv_wittMonomial]
    have hdot0 : (u ⬝ᵥ fun i ↦ ((0 : Fin n → ℤ) i : K)) = 0 := by simp
    rw [hdot0, zero_smul, neg_zero, zero_lie, zero_add]
  have hleib : ⁅wittSemiDirectDeriv (K := K) w 0, ⁅wittSemiDirectDeriv u r, v⁆⁆ =
      (w ⬝ᵥ fun i ↦ (r i : K)) • ⁅wittSemiDirectDeriv u r, v⁆ +
        ⁅wittSemiDirectDeriv u r, ⁅wittSemiDirectDeriv w 0, v⁆⁆ := by
    rw [leibniz_lie, lie_wittSemiDirectDeriv, zero_add]
    have hdot0 : (u ⬝ᵥ fun i ↦ ((0 : Fin n → ℤ) i : K)) = 0 := by simp
    rw [hdot0, zero_smul, sub_zero, wittSemiDirectDeriv_smul_left, smul_lie]
  rw [hcomm, ← lie_smul, hleib, add_left_comm, ← lie_add]
  have h1' : c • ⁅wittMonomial (K := K) (0 : Fin n → ℤ), v⁆ +
      ⁅wittSemiDirectDeriv w 0, v⁆ = (c + w ⬝ᵥ α) • v := by
    rw [← smul_lie, ← add_lie]
    exact h1
  rw [h1', lie_smul, ← add_smul]
  congr 1
  simp only [dotProduct, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  ring

end OneVarWeightSpan

section TwistedAugTensorSection

/-- The twisted tensor module $\overline{V}^\alpha \otimes A$ over $A \rtimes \mathrm{Der}_K(A)$
for $n = 1$ (Section 4, equation (2.18), lines 405–410). -/
@[ext]
structure TwistedAugTensor (K : Type*) (Q : Type*) [CommRing K] [AddCommGroup Q] [Module K Q]
    (α : K) where
  /-- The underlying tensor product element in $Q \otimes_K A$. -/
  toTensor : Q ⊗[K] AddMonoidAlgebra K (Fin 1 → ℤ)

namespace TwistedAugTensor

section BasicInstances

variable {K : Type*} {Q : Type*} [CommRing K] [AddCommGroup Q] [Module K Q] {α : K}

noncomputable instance : Zero (TwistedAugTensor K Q α) where zero := ⟨0⟩
noncomputable instance : Add (TwistedAugTensor K Q α) where add x y := ⟨x.toTensor + y.toTensor⟩
noncomputable instance : Neg (TwistedAugTensor K Q α) where neg x := ⟨-x.toTensor⟩
noncomputable instance : Sub (TwistedAugTensor K Q α) where sub x y := ⟨x.toTensor - y.toTensor⟩
noncomputable instance : SMul ℕ (TwistedAugTensor K Q α) where smul m x := ⟨m • x.toTensor⟩
noncomputable instance : SMul ℤ (TwistedAugTensor K Q α) where smul m x := ⟨m • x.toTensor⟩
noncomputable instance : SMul K (TwistedAugTensor K Q α) where smul c x := ⟨c • x.toTensor⟩

noncomputable instance : AddCommGroup (TwistedAugTensor K Q α) where
  add_assoc _ _ _ := TwistedAugTensor.ext (add_assoc _ _ _)
  zero_add _ := TwistedAugTensor.ext (zero_add _)
  add_zero _ := TwistedAugTensor.ext (add_zero _)
  nsmul := (· • ·)
  nsmul_zero _ := TwistedAugTensor.ext (zero_nsmul _)
  nsmul_succ _ _ := TwistedAugTensor.ext (succ_nsmul _ _)
  zsmul := (· • ·)
  zsmul_zero' _ := TwistedAugTensor.ext (zero_zsmul _)
  zsmul_succ' m a := TwistedAugTensor.ext (SubNegMonoid.zsmul_succ' m a.toTensor)
  zsmul_neg' m a := TwistedAugTensor.ext (SubNegMonoid.zsmul_neg' m a.toTensor)
  neg_add_cancel _ := TwistedAugTensor.ext (neg_add_cancel _)
  add_comm _ _ := TwistedAugTensor.ext (add_comm _ _)
  sub_eq_add_neg _ _ := TwistedAugTensor.ext (sub_eq_add_neg _ _)

noncomputable instance : Module K (TwistedAugTensor K Q α) where
  one_smul _ := TwistedAugTensor.ext (one_smul _ _)
  mul_smul _ _ _ := TwistedAugTensor.ext (mul_smul _ _ _)
  smul_zero _ := TwistedAugTensor.ext (smul_zero _)
  smul_add _ _ _ := TwistedAugTensor.ext (smul_add _ _ _)
  add_smul _ _ _ := TwistedAugTensor.ext (add_smul _ _ _)
  zero_smul _ := TwistedAugTensor.ext (zero_smul K _)

@[simp] theorem toTensor_zero : (0 : TwistedAugTensor K Q α).toTensor = 0 := by rfl
@[simp] theorem toTensor_add (x y : TwistedAugTensor K Q α) :
    (x + y).toTensor = x.toTensor + y.toTensor := by rfl
@[simp] theorem toTensor_sub (x y : TwistedAugTensor K Q α) :
    (x - y).toTensor = x.toTensor - y.toTensor := by rfl
@[simp] theorem toTensor_neg (x : TwistedAugTensor K Q α) :
    (-x).toTensor = -x.toTensor := by rfl
@[simp] theorem toTensor_smul (c : K) (x : TwistedAugTensor K Q α) :
    (c • x).toTensor = c • x.toTensor := by rfl

/-- Canonical $K$-linear equivalence `TwistedAugTensor K Q α ≃ₗ[K] Q ⊗[K] A`. -/
def linearEquiv :
    TwistedAugTensor K Q α ≃ₗ[K] Q ⊗[K] AddMonoidAlgebra K (Fin 1 → ℤ) where
  toFun := toTensor
  invFun t := ⟨t⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Elementary tensor $q \otimes f$ inside `TwistedAugTensor K Q α`. -/
noncomputable def tmul (q : Q) (f : AddMonoidAlgebra K (Fin 1 → ℤ)) : TwistedAugTensor K Q α :=
  ⟨q ⊗ₜ[K] f⟩

@[simp] theorem toTensor_tmul (q : Q) (f : AddMonoidAlgebra K (Fin 1 → ℤ)) :
    (tmul (α := α) q f).toTensor = q ⊗ₜ[K] f := by rfl

@[simp] theorem tmul_zero_left (f : AddMonoidAlgebra K (Fin 1 → ℤ)) :
    tmul (Q := Q) (α := α) 0 f = 0 := by
  ext; exact TensorProduct.zero_tmul _ _

@[simp] theorem tmul_zero_right (q : Q) :
    tmul (Q := Q) (α := α) q 0 = 0 := by
  ext; exact TensorProduct.tmul_zero _ _

theorem tmul_add_left (q₁ q₂ : Q) (f : AddMonoidAlgebra K (Fin 1 → ℤ)) :
    tmul (α := α) (q₁ + q₂) f = tmul q₁ f + tmul q₂ f := by
  ext; exact TensorProduct.add_tmul _ _ _

theorem tmul_add_right (q : Q) (f₁ f₂ : AddMonoidAlgebra K (Fin 1 → ℤ)) :
    tmul (α := α) q (f₁ + f₂) = tmul q f₁ + tmul q f₂ := by
  ext; exact TensorProduct.tmul_add _ _ _

theorem tmul_smul_left (c : K) (q : Q) (f : AddMonoidAlgebra K (Fin 1 → ℤ)) :
    tmul (α := α) (c • q) f = c • tmul q f := by
  ext; exact TensorProduct.smul_tmul' _ _ _

theorem tmul_smul_right (c : K) (q : Q) (f : AddMonoidAlgebra K (Fin 1 → ℤ)) :
    tmul (α := α) q (c • f) = c • tmul q f := by
  ext; exact TensorProduct.tmul_smul _ _ _

/-- Left multiplication on $K[t^{\pm 1}]$ as a $K$-linear endomorphism. -/
noncomputable def lmulAlg (a : AddMonoidAlgebra K (Fin 1 → ℤ)) :
    AddMonoidAlgebra K (Fin 1 → ℤ) →ₗ[K] AddMonoidAlgebra K (Fin 1 → ℤ) where
  toFun x := a * x
  map_add' _ _ := mul_add a _ _
  map_smul' _ _ := by simp only [RingHom.id_apply, mul_smul_comm]

@[simp] theorem lmulAlg_apply (a x : AddMonoidAlgebra K (Fin 1 → ℤ)) :
    lmulAlg a x = a * x := by
  rfl

/-- Associative $K[t^{\pm 1}]$-module structure on `TwistedAugTensor K Q α`. -/
noncomputable instance : Module (AddMonoidAlgebra K (Fin 1 → ℤ)) (TwistedAugTensor K Q α) where
  smul a x := ⟨TensorProduct.map LinearMap.id (lmulAlg a) x.toTensor⟩
  one_smul x := by
    apply TwistedAugTensor.ext
    dsimp only [HSMul.hSMul, SMul.smul]
    have h1 : lmulAlg (K := K) 1 = LinearMap.id := by ext; simp
    rw [h1, TensorProduct.map_id, LinearMap.id_apply]
  mul_smul a b x := by
    apply TwistedAugTensor.ext
    dsimp only [HSMul.hSMul, SMul.smul]
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.id_comp]
    congr 1
    ext y
    simp [mul_assoc]
  smul_zero _ := by
    apply TwistedAugTensor.ext
    dsimp only [HSMul.hSMul, SMul.smul]
    simp
  smul_add a x y := by
    apply TwistedAugTensor.ext
    dsimp only [HSMul.hSMul, SMul.smul]
    simp
  add_smul a b x := by
    apply TwistedAugTensor.ext
    have hadd : lmulAlg (a + b) = lmulAlg a + lmulAlg b := by ext; simp [add_mul]
    change TensorProduct.map LinearMap.id (lmulAlg (a + b)) x.toTensor =
      TensorProduct.map LinearMap.id (lmulAlg a) x.toTensor +
        TensorProduct.map LinearMap.id (lmulAlg b) x.toTensor
    rw [hadd, TensorProduct.map_add_right, LinearMap.add_apply]
  zero_smul x := by
    apply TwistedAugTensor.ext
    have h0 : lmulAlg (K := K) 0 = 0 := by ext; simp
    change TensorProduct.map LinearMap.id
      (lmulAlg (0 : AddMonoidAlgebra K (Fin 1 → ℤ))) x.toTensor = 0
    rw [h0, TensorProduct.map_zero_right, LinearMap.zero_apply]

noncomputable instance :
    IsScalarTower K (AddMonoidAlgebra K (Fin 1 → ℤ)) (TwistedAugTensor K Q α) :=
  IsScalarTower.of_algebraMap_smul fun c x ↦ by
    apply TwistedAugTensor.ext
    have halg : lmulAlg (algebraMap K (AddMonoidAlgebra K (Fin 1 → ℤ)) c) =
        c • LinearMap.id := by
      ext y; simp [Algebra.smul_def]
    change TensorProduct.map LinearMap.id
      (lmulAlg (algebraMap K (AddMonoidAlgebra K (Fin 1 → ℤ)) c)) x.toTensor = c • x.toTensor
    rw [halg, TensorProduct.map_smul_right, TensorProduct.map_id, LinearMap.smul_apply,
      LinearMap.id_apply]

@[simp] theorem smul_laurent_tmul (a f : AddMonoidAlgebra K (Fin 1 → ℤ)) (q : Q) :
    a • tmul (α := α) q f = tmul q (a * f) := by
  apply TwistedAugTensor.ext
  dsimp only [HSMul.hSMul, SMul.smul, tmul]
  simp

end BasicInstances

section LieAction

variable (K : Type*) (Q : Type*) [CommRing K] [AddCommGroup Q] [Module K Q]
  [LieRingModule (augIdealDerivSubalgebra K 1 1 le_rfl) Q]
  [LieModule K (augIdealDerivSubalgebra K 1 1 le_rfl) Q]

/-- Action of a single generator $I(r) \otimes t^r$ on $Q \otimes_K A$. -/
noncomputable def augStep (r : ℤ) :
    (Q ⊗[K] AddMonoidAlgebra K (Fin 1 → ℤ)) →ₗ[K]
      (Q ⊗[K] AddMonoidAlgebra K (Fin 1 → ℤ)) :=
  TensorProduct.map
    (LieModule.toEnd K (augIdealDerivSubalgebra K 1 1 le_rfl) Q
      ⟨wittAugDerivOne K r, wittAugDerivOne_mem_augIdealDerivSubalgebra K r⟩)
    (lmulAlg (AddMonoidAlgebra.single (fun _ : Fin 1 ↦ r) (1 : K)))

@[simp] theorem augStep_tmul (r : ℤ) (q : Q) (f : AddMonoidAlgebra K (Fin 1 → ℤ)) :
    augStep K Q r (q ⊗ₜ[K] f) =
      ⁅(⟨wittAugDerivOne K r, wittAugDerivOne_mem_augIdealDerivSubalgebra K r⟩ :
        augIdealDerivSubalgebra K 1 1 le_rfl), q⁆ ⊗ₜ[K]
        (AddMonoidAlgebra.single (fun _ : Fin 1 ↦ r) (1 : K) * f) := by
  simp [augStep]

/-- Linear extension of `augStep` to `AddMonoidAlgebra K (Fin 1 → ℤ)`. -/
noncomputable def augActionMap :
    AddMonoidAlgebra K (Fin 1 → ℤ) →ₗ[K]
      ((Q ⊗[K] AddMonoidAlgebra K (Fin 1 → ℤ)) →ₗ[K]
        (Q ⊗[K] AddMonoidAlgebra K (Fin 1 → ℤ))) :=
  (Finsupp.linearCombination K (fun r : Fin 1 → ℤ ↦ augStep K Q (r 0))).comp
    (AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap

@[simp] theorem augActionMap_single (r : ℤ) (c : K) :
    augActionMap K Q (AddMonoidAlgebra.single (fun _ : Fin 1 ↦ r) c) =
      c • augStep K Q r := by
  change (Finsupp.linearCombination K (fun r : Fin 1 → ℤ ↦ augStep K Q (r 0)))
    (AddMonoidAlgebra.coeffLinearEquiv K (AddMonoidAlgebra.single (fun _ : Fin 1 ↦ r) c)) = _
  have hsingle : AddMonoidAlgebra.coeffLinearEquiv K
      (AddMonoidAlgebra.single (fun _ : Fin 1 ↦ r) c) =
      Finsupp.single (fun _ : Fin 1 ↦ r) c := rfl
  rw [hsingle, Finsupp.linearCombination_single]

/-- Laurent polynomial $t^{-1} D(t) \in K[t^{\pm 1}]$ characterizing $D \in \mathrm{Der}_K(A)$. -/
noncomputable def derivPoly :
    Derivation K (AddMonoidAlgebra K (Fin 1 → ℤ)) (AddMonoidAlgebra K (Fin 1 → ℤ)) →ₗ[K]
      AddMonoidAlgebra K (Fin 1 → ℤ) where
  toFun D := AddMonoidAlgebra.single (fun _ : Fin 1 ↦ (-1 : ℤ)) (1 : K) *
    D (AddMonoidAlgebra.single (fun _ : Fin 1 ↦ (1 : ℤ)) 1)
  map_add' D₁ D₂ := by simp [mul_add]
  map_smul' c D := by simp

@[simp] theorem derivPoly_wittDerivOne (r : ℤ) :
    derivPoly K (wittDerivOne (K := K) r) =
      AddMonoidAlgebra.single (fun _ : Fin 1 ↦ r) (1 : K) := by
  change AddMonoidAlgebra.single (fun _ : Fin 1 ↦ (-1 : ℤ)) (1 : K) *
      wittDerivOne r (AddMonoidAlgebra.single (fun _ : Fin 1 ↦ (1 : ℤ)) (1 : K)) = _
  rw [wittDerivOne_apply_single, mul_smul_comm, AddMonoidAlgebra.single_mul_single,
    one_mul, Int.cast_one, one_smul]
  congr 1
  ext i
  simp

private theorem eq_derivPoly_smul_wittDerivOne_zero
    (D : Derivation K (AddMonoidAlgebra K (Fin 1 → ℤ)) (AddMonoidAlgebra K (Fin 1 → ℤ))) :
    D = derivPoly K D • wittDerivOne (K := K) 0 := by
  have heq := eq_sum_smul_wittBasisDeriv_zero D
  rw [Fin.sum_univ_one] at heq
  have hp1 : (-Pi.single (0 : Fin 1) (1 : ℤ)) = fun _ ↦ (-1 : ℤ) := by
    ext i; fin_cases i; simp
  have hp2 : (Pi.single (0 : Fin 1) (1 : ℤ)) = fun _ ↦ (1 : ℤ) := by
    ext i; fin_cases i; simp
  have hp0 : (0 : Fin 1 → ℤ) = fun _ ↦ (0 : ℤ) := rfl
  rw [hp1, hp2, hp0, ← wittDerivOne_def (K := K) 0] at heq
  exact heq

/-- Endomorphism of $Q \otimes_K A$ defining the derivation action in (2.18). -/
noncomputable def derivActionEnd (α : K) :
    Derivation K (AddMonoidAlgebra K (Fin 1 → ℤ)) (AddMonoidAlgebra K (Fin 1 → ℤ)) →ₗ[K]
      ((Q ⊗[K] AddMonoidAlgebra K (Fin 1 → ℤ)) →ₗ[K]
        (Q ⊗[K] AddMonoidAlgebra K (Fin 1 → ℤ))) where
  toFun D := augActionMap K Q (derivPoly K D) +
    TensorProduct.map LinearMap.id (D.toLinearMap + α • lmulAlg (derivPoly K D))
  map_add' D₁ D₂ := by
    simp only [_root_.map_add]
    have hlm : (D₁ + D₂).toLinearMap = D₁.toLinearMap + D₂.toLinearMap := rfl
    have hmul : lmulAlg (derivPoly K D₁ + derivPoly K D₂) =
        lmulAlg (derivPoly K D₁) + lmulAlg (derivPoly K D₂) := by
      ext x; simp [add_mul]
    rw [hlm, hmul, smul_add]
    have h1 : (D₁.toLinearMap + D₂.toLinearMap +
        (α • lmulAlg (derivPoly K D₁) + α • lmulAlg (derivPoly K D₂))) =
        (D₁.toLinearMap + α • lmulAlg (derivPoly K D₁)) +
        (D₂.toLinearMap + α • lmulAlg (derivPoly K D₂)) := by
      abel
    rw [h1, TensorProduct.map_add_right]
    abel
  map_smul' c D := by
    simp only [_root_.map_smul, RingHom.id_apply]
    have hlm : (c • D).toLinearMap = c • D.toLinearMap := rfl
    have hmul : lmulAlg (c • derivPoly K D) = c • lmulAlg (derivPoly K D) := by
      ext x; simp
    rw [hlm, hmul, smul_comm α c, ← smul_add, TensorProduct.map_smul_right, smul_add]

theorem derivActionEnd_wittDerivOne (α : K) (r s : ℤ) (q : Q) :
    derivActionEnd K Q α (wittDerivOne r) (q ⊗ₜ[K] AddMonoidAlgebra.single (fun _ ↦ s) 1) =
      (⁅(⟨wittAugDerivOne K r, wittAugDerivOne_mem_augIdealDerivSubalgebra K r⟩ :
          augIdealDerivSubalgebra K 1 1 le_rfl), q⁆ +
        ((s : K) + α) • q) ⊗ₜ[K] AddMonoidAlgebra.single (fun _ ↦ r + s) 1 := by
  dsimp only [derivActionEnd, LinearMap.coe_mk, AddHom.coe_mk]
  rw [LinearMap.add_apply, derivPoly_wittDerivOne, augActionMap_single, one_smul,
    augStep_tmul, TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.add_apply,
    LinearMap.smul_apply, lmulAlg_apply]
  change _ + q ⊗ₜ[K] (wittDerivOne r (AddMonoidAlgebra.single (fun _ ↦ s) 1) +
      α • (AddMonoidAlgebra.single (fun _ ↦ r) 1 * AddMonoidAlgebra.single (fun _ ↦ s) 1)) = _
  rw [wittDerivOne_apply_single, AddMonoidAlgebra.single_mul_single, one_mul]
  have hrs : (fun _ : Fin 1 ↦ r) + (fun _ : Fin 1 ↦ s) = fun _ : Fin 1 ↦ r + s := rfl
  rw [hrs, TensorProduct.tmul_add, TensorProduct.tmul_smul, TensorProduct.tmul_smul,
    ← add_smul, TensorProduct.add_tmul, TensorProduct.smul_tmul']

/-- Raw Lie bracket operation of $A \rtimes \mathrm{Der}_K(A)$ on `TwistedAugTensor K Q α`. -/
noncomputable def rawBracket {α : K} (X : wittSemiDirect K 1)
    (x : TwistedAugTensor K Q α) : TwistedAugTensor K Q α :=
  X.left • x + ⟨derivActionEnd K Q α X.right x.toTensor⟩

theorem rawBracket_add_left {α : K} (X Y : wittSemiDirect K 1)
    (x : TwistedAugTensor K Q α) :
    rawBracket K Q (X + Y) x = rawBracket K Q X x + rawBracket K Q Y x := by
  dsimp only [rawBracket]
  have hl : (X + Y).left = X.left + Y.left := rfl
  have hr : (X + Y).right = X.right + Y.right := rfl
  rw [hl, hr, add_smul, _root_.map_add, LinearMap.add_apply]
  apply TwistedAugTensor.ext
  simp only [toTensor_add]
  abel

theorem rawBracket_smul_left {α : K} (c : K) (X : wittSemiDirect K 1)
    (x : TwistedAugTensor K Q α) :
    rawBracket K Q (c • X) x = c • rawBracket K Q X x := by
  dsimp only [rawBracket]
  have hl : (c • X).left = c • X.left := rfl
  have hr : (c • X).right = c • X.right := rfl
  rw [hl, hr, smul_assoc, _root_.map_smul, LinearMap.smul_apply]
  apply TwistedAugTensor.ext
  simp only [toTensor_add, toTensor_smul, smul_add]

theorem rawBracket_add_right {α : K} (X : wittSemiDirect K 1)
    (x y : TwistedAugTensor K Q α) :
    rawBracket K Q X (x + y) = rawBracket K Q X x + rawBracket K Q X y := by
  dsimp only [rawBracket]
  rw [smul_add, toTensor_add, LinearMap.map_add]
  apply TwistedAugTensor.ext
  simp only [toTensor_add]
  abel

theorem rawBracket_smul_right {α : K} (c : K) (X : wittSemiDirect K 1)
    (x : TwistedAugTensor K Q α) :
    rawBracket K Q X (c • x) = c • rawBracket K Q X x := by
  dsimp only [rawBracket]
  rw [smul_comm X.left c x, toTensor_smul, LinearMap.map_smul]
  apply TwistedAugTensor.ext
  simp only [toTensor_add, toTensor_smul, smul_add]

@[simp] private theorem rawBracket_wittMonomial {α : K} (r : Fin 1 → ℤ)
    (x : TwistedAugTensor K Q α) :
    rawBracket K Q (wittMonomial r) x =
      AddMonoidAlgebra.single r (1 : K) • x := by
  dsimp only [rawBracket]
  rw [wittMonomial_def, wittInl_left, wittInl_right, _root_.map_zero, LinearMap.zero_apply]
  apply TwistedAugTensor.ext
  simp

@[simp] private theorem rawBracket_wittDerivOne {α : K} (r s : ℤ) (q : Q) :
    rawBracket K Q (wittInr (wittDerivOne r))
        (tmul (α := α) q (AddMonoidAlgebra.single (fun _ ↦ s) 1)) =
      tmul (⁅(⟨wittAugDerivOne K r, wittAugDerivOne_mem_augIdealDerivSubalgebra K r⟩ :
          augIdealDerivSubalgebra K 1 1 le_rfl), q⁆ +
        ((s : K) + α) • q) (AddMonoidAlgebra.single (fun _ ↦ r + s) 1) := by
  dsimp only [rawBracket]
  rw [wittInr_left, wittInr_right, zero_smul, zero_add]
  apply TwistedAugTensor.ext
  exact derivActionEnd_wittDerivOne K Q α r s q

private theorem rawBracket_zero_left {α : K} (x : TwistedAugTensor K Q α) :
    rawBracket K Q (0 : wittSemiDirect K 1) x = 0 := by
  have h := rawBracket_smul_left K Q (0 : K) 0 x
  rwa [zero_smul, zero_smul] at h

@[simp] private theorem rawBracket_zero_right {α : K} (X : wittSemiDirect K 1) :
    rawBracket K Q X (0 : TwistedAugTensor K Q α) = 0 := by
  have h := rawBracket_smul_right K Q (0 : K) X (0 : TwistedAugTensor K Q α)
  rwa [zero_smul, zero_smul] at h

private theorem rawBracket_leibniz_mon_mon {α : K} (r s : Fin 1 → ℤ)
    (z : TwistedAugTensor K Q α) :
    rawBracket K Q (wittMonomial r) (rawBracket K Q (wittMonomial s) z) =
      rawBracket K Q ⁅wittMonomial (K := K) r, wittMonomial s⁆ z +
        rawBracket K Q (wittMonomial s) (rawBracket K Q (wittMonomial r) z) := by
  rw [wittMonomial_def, wittMonomial_def, lie_wittInl, ← wittMonomial_def, ← wittMonomial_def,
    rawBracket_zero_left, zero_add]
  simp only [rawBracket_wittMonomial, ← mul_smul, AddMonoidAlgebra.single_mul_single,
    add_comm r s]

private theorem rawBracket_leibniz_deriv_mon {α : K} (r s : ℤ)
    (z : TwistedAugTensor K Q α) :
    rawBracket K Q (wittInr (wittDerivOne (K := K) r))
        (rawBracket K Q (wittMonomial (K := K) (fun _ : Fin 1 ↦ s)) z) =
      rawBracket K Q
          ⁅(wittInr (wittDerivOne (K := K) r) : wittSemiDirect K 1),
            wittMonomial (K := K) (fun _ : Fin 1 ↦ s)⁆ z +
        rawBracket K Q (wittMonomial (K := K) (fun _ : Fin 1 ↦ s))
          (rawBracket K Q (wittInr (wittDerivOne (K := K) r)) z) := by
  rcases z with ⟨t⟩
  induction t using TensorProduct.inductionOn with
  | tmul q f =>
    induction f using AddMonoidAlgebra.induction_linear with
    | zero =>
      have heq0 : (⟨q ⊗ₜ[K] (0 : AddMonoidAlgebra K (Fin 1 → ℤ))⟩ : TwistedAugTensor K Q α) =
          0 := tmul_zero_right q
      rw [heq0, rawBracket_zero_right, rawBracket_zero_right, rawBracket_zero_right,
        rawBracket_zero_right, add_zero]
    | add f₁ f₂ hf₁ hf₂ =>
      have heq1 : (⟨q ⊗ₜ[K] (f₁ + f₂)⟩ : TwistedAugTensor K Q α) = tmul q f₁ + tmul q f₂ :=
        tmul_add_right q f₁ f₂
      rw [heq1, rawBracket_add_right, rawBracket_add_right, rawBracket_add_right,
        rawBracket_add_right, rawBracket_add_right]
      have ha₁ : tmul (α := α) q f₁ = ⟨q ⊗ₜ[K] f₁⟩ := rfl
      have ha₂ : tmul (α := α) q f₂ = ⟨q ⊗ₜ[K] f₂⟩ := rfl
      rw [ha₁, ha₂, hf₁, hf₂]
      abel
    | single k c =>
      have hk : k = fun _ : Fin 1 ↦ k 0 := by ext i; fin_cases i; rfl
      have hsc : AddMonoidAlgebra.single (fun _ : Fin 1 ↦ k 0) c =
          c • AddMonoidAlgebra.single (fun _ : Fin 1 ↦ k 0) (1 : K) := by
        rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      have heq_c : (⟨q ⊗ₜ[K] AddMonoidAlgebra.single k c⟩ : TwistedAugTensor K Q α) =
          c • tmul q (AddMonoidAlgebra.single (fun _ ↦ k 0) 1) := by
        rw [hk, hsc]
        exact tmul_smul_right c q _
      rw [heq_c, rawBracket_smul_right, rawBracket_smul_right, rawBracket_smul_right,
        rawBracket_smul_right, rawBracket_smul_right, ← smul_add]
      congr 1
      rw [rawBracket_wittMonomial, smul_laurent_tmul, AddMonoidAlgebra.single_mul_single, one_mul]
      have hadd : (fun _ : Fin 1 ↦ s) + (fun _ : Fin 1 ↦ k 0) = fun _ : Fin 1 ↦ s + k 0 := rfl
      rw [hadd, rawBracket_wittDerivOne, rawBracket_wittDerivOne, rawBracket_wittMonomial,
        smul_laurent_tmul, AddMonoidAlgebra.single_mul_single, one_mul]
      have hbr : ⁅(wittInr (wittDerivOne (K := K) r) : wittSemiDirect K 1),
            wittMonomial (K := K) (fun _ : Fin 1 ↦ s)⁆ =
          (s : K) • wittMonomial (fun _ ↦ r + s) := by
        rw [wittMonomial_def, lie_wittInr_wittInl, wittDerivOne_apply_single, wittInl_smul,
          ← wittMonomial_def]
        rfl
      rw [hbr, rawBracket_smul_left, rawBracket_wittMonomial, smul_laurent_tmul,
        AddMonoidAlgebra.single_mul_single, one_mul, ← tmul_smul_left]
      have he1 : (fun _ : Fin 1 ↦ r + (s + k 0)) = fun _ : Fin 1 ↦ r + s + k 0 := by ext; ring
      have he2 : ((fun _ : Fin 1 ↦ r + s) + fun _ : Fin 1 ↦ k 0) =
          fun _ : Fin 1 ↦ r + s + k 0 := rfl
      have he3 : ((fun _ : Fin 1 ↦ s) + fun _ : Fin 1 ↦ r + k 0) =
          fun _ : Fin 1 ↦ r + s + k 0 := by ext; simp only [Pi.add_apply]; ring
      rw [he1, he2, he3, ← tmul_add_left]
      congr 1
      simp only [Int.cast_add]
      module
  | add x₁ x₂ hx₁ hx₂ =>
    have heq1 : (⟨x₁ + x₂⟩ : TwistedAugTensor K Q α) = ⟨x₁⟩ + ⟨x₂⟩ := rfl
    rw [heq1, rawBracket_add_right, rawBracket_add_right, rawBracket_add_right,
      rawBracket_add_right, rawBracket_add_right, hx₁, hx₂]
    abel

private theorem rawBracket_leibniz_mon_deriv {α : K} (r s : ℤ)
    (z : TwistedAugTensor K Q α) :
    rawBracket K Q (wittMonomial (K := K) (fun _ : Fin 1 ↦ s))
        (rawBracket K Q (wittInr (wittDerivOne (K := K) r)) z) =
      rawBracket K Q
          ⁅wittMonomial (K := K) (fun _ : Fin 1 ↦ s),
            (wittInr (wittDerivOne (K := K) r) : wittSemiDirect K 1)⁆ z +
        rawBracket K Q (wittInr (wittDerivOne (K := K) r))
          (rawBracket K Q (wittMonomial (K := K) (fun _ : Fin 1 ↦ s)) z) := by
  rw [← lie_skew (wittMonomial (K := K) (fun _ : Fin 1 ↦ s))
      (wittInr (wittDerivOne (K := K) r)),
    show rawBracket K Q
        (-⁅(wittInr (wittDerivOne (K := K) r) : wittSemiDirect K 1),
          wittMonomial (K := K) (fun _ : Fin 1 ↦ s)⁆) z =
      -rawBracket K Q
        ⁅(wittInr (wittDerivOne (K := K) r) : wittSemiDirect K 1),
          wittMonomial (K := K) (fun _ : Fin 1 ↦ s)⁆ z by
      rw [← neg_one_smul K, rawBracket_smul_left, neg_one_smul]]
  have hdm := rawBracket_leibniz_deriv_mon K Q (α := α) r s z
  rw [hdm]
  abel

private theorem rawBracket_leibniz_deriv_deriv {α : K} (r s : ℤ)
    (z : TwistedAugTensor K Q α) :
    rawBracket K Q (wittInr (wittDerivOne (K := K) r))
        (rawBracket K Q (wittInr (wittDerivOne (K := K) s)) z) =
      rawBracket K Q
          ⁅(wittInr (wittDerivOne (K := K) r) : wittSemiDirect K 1),
            wittInr (wittDerivOne (K := K) s)⁆ z +
        rawBracket K Q (wittInr (wittDerivOne (K := K) s))
          (rawBracket K Q (wittInr (wittDerivOne (K := K) r)) z) := by
  rcases z with ⟨t⟩
  induction t using TensorProduct.inductionOn with
  | tmul q f =>
    induction f using AddMonoidAlgebra.induction_linear with
    | zero =>
      have heq0 : (⟨q ⊗ₜ[K] (0 : AddMonoidAlgebra K (Fin 1 → ℤ))⟩ : TwistedAugTensor K Q α) =
          0 := tmul_zero_right q
      rw [heq0, rawBracket_zero_right, rawBracket_zero_right, rawBracket_zero_right,
        rawBracket_zero_right, add_zero]
    | add f₁ f₂ hf₁ hf₂ =>
      have heq1 : (⟨q ⊗ₜ[K] (f₁ + f₂)⟩ : TwistedAugTensor K Q α) = tmul q f₁ + tmul q f₂ :=
        tmul_add_right q f₁ f₂
      rw [heq1, rawBracket_add_right, rawBracket_add_right, rawBracket_add_right,
        rawBracket_add_right, rawBracket_add_right]
      have ha₁ : tmul (α := α) q f₁ = ⟨q ⊗ₜ[K] f₁⟩ := rfl
      have ha₂ : tmul (α := α) q f₂ = ⟨q ⊗ₜ[K] f₂⟩ := rfl
      rw [ha₁, ha₂, hf₁, hf₂]
      abel
    | single k c =>
      have hk : k = fun _ : Fin 1 ↦ k 0 := by ext i; fin_cases i; rfl
      have hsc : AddMonoidAlgebra.single (fun _ : Fin 1 ↦ k 0) c =
          c • AddMonoidAlgebra.single (fun _ : Fin 1 ↦ k 0) (1 : K) := by
        rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      have heq_c : (⟨q ⊗ₜ[K] AddMonoidAlgebra.single k c⟩ : TwistedAugTensor K Q α) =
          c • tmul q (AddMonoidAlgebra.single (fun _ ↦ k 0) 1) := by
        rw [hk, hsc]
        exact tmul_smul_right c q _
      rw [heq_c, rawBracket_smul_right, rawBracket_smul_right, rawBracket_smul_right,
        rawBracket_smul_right, rawBracket_smul_right, ← smul_add]
      congr 1
      rw [rawBracket_wittDerivOne, rawBracket_wittDerivOne,
        rawBracket_wittDerivOne, rawBracket_wittDerivOne,
        lie_wittInr, lie_wittDerivOne, wittInr_smul, rawBracket_smul_left,
        rawBracket_wittDerivOne, ← tmul_smul_left]
      have he1 : (fun _ : Fin 1 ↦ r + (s + k 0)) = fun _ : Fin 1 ↦ (r + s) + k 0 := by ext; ring
      have he2 : (fun _ : Fin 1 ↦ s + (r + k 0)) = fun _ : Fin 1 ↦ (r + s) + k 0 := by ext; ring
      rw [he1, he2, ← tmul_add_left]
      congr 1
      let Ir : augIdealDerivSubalgebra K 1 1 le_rfl :=
        ⟨wittAugDerivOne K r, wittAugDerivOne_mem_augIdealDerivSubalgebra K r⟩
      let Is : augIdealDerivSubalgebra K 1 1 le_rfl :=
        ⟨wittAugDerivOne K s, wittAugDerivOne_mem_augIdealDerivSubalgebra K s⟩
      let Irs : augIdealDerivSubalgebra K 1 1 le_rfl :=
        ⟨wittAugDerivOne K (r + s), wittAugDerivOne_mem_augIdealDerivSubalgebra K (r + s)⟩
      have hIbr : ⁅Ir, Is⁆ = ((s - r : ℤ) : K) • Irs + (r : K) • Ir - (s : K) • Is :=
        Subtype.ext (lie_wittAugDerivOne K r s)
      have hleibQ : ⁅Ir, ⁅Is, q⁆⁆ = ⁅⁅Ir, Is⁆, q⁆ + ⁅Is, ⁅Ir, q⁆⁆ := leibniz_lie Ir Is q
      rw [hIbr, sub_lie, add_lie, smul_lie, smul_lie, smul_lie] at hleibQ
      simp only [lie_add, lie_smul, smul_add, add_smul, smul_smul, Int.cast_add, Int.cast_sub]
        at hleibQ ⊢
      rw [hleibQ]
      abel_nf
      module
  | add x₁ x₂ hx₁ hx₂ =>
    have heq1 : (⟨x₁ + x₂⟩ : TwistedAugTensor K Q α) = ⟨x₁⟩ + ⟨x₂⟩ := rfl
    rw [heq1, rawBracket_add_right, rawBracket_add_right, rawBracket_add_right,
      rawBracket_add_right, rawBracket_add_right, hx₁, hx₂]
    abel

theorem rawBracket_leibniz {α : K} (X Y : wittSemiDirect K 1)
    (x : TwistedAugTensor K Q α) :
    rawBracket K Q X (rawBracket K Q Y x) =
      rawBracket K Q ⁅X, Y⁆ x + rawBracket K Q Y (rawBracket K Q X x) := by
  have hX : X = wittInl X.left + wittInr X.right := by
    ext <;> simp [wittInl_left, wittInl_right, wittInr_left, wittInr_right]
  have hY : Y = wittInl Y.left + wittInr Y.right := by
    ext <;> simp [wittInl_left, wittInl_right, wittInr_left, wittInr_right]
  rw [hX, hY]
  suffices hgen : ∀ (a₁ a₂ : AddMonoidAlgebra K (Fin 1 → ℤ))
      (D₁ D₂ : Derivation K (AddMonoidAlgebra K (Fin 1 → ℤ))
        (AddMonoidAlgebra K (Fin 1 → ℤ))),
      rawBracket K Q (wittInl a₁ + wittInr D₁)
          (rawBracket K Q (wittInl a₂ + wittInr D₂) x) =
        rawBracket K Q ⁅wittInl a₁ + wittInr D₁, wittInl a₂ + wittInr D₂⁆ x +
          rawBracket K Q (wittInl a₂ + wittInr D₂)
            (rawBracket K Q (wittInl a₁ + wittInr D₁) x) from
    hgen X.left Y.left X.right Y.right
  intro a₁ a₂ D₁ D₂
  have hadd_split : ∀ A₁ A₂ B : wittSemiDirect K 1,
      (∀ z : TwistedAugTensor K Q α, rawBracket K Q A₁ (rawBracket K Q B z) =
        rawBracket K Q ⁅A₁, B⁆ z + rawBracket K Q B (rawBracket K Q A₁ z)) →
      (∀ z : TwistedAugTensor K Q α, rawBracket K Q A₂ (rawBracket K Q B z) =
        rawBracket K Q ⁅A₂, B⁆ z + rawBracket K Q B (rawBracket K Q A₂ z)) →
      ∀ z : TwistedAugTensor K Q α, rawBracket K Q (A₁ + A₂) (rawBracket K Q B z) =
        rawBracket K Q ⁅A₁ + A₂, B⁆ z + rawBracket K Q B (rawBracket K Q (A₁ + A₂) z) := by
    intro A₁ A₂ B h1 h2 z
    rw [rawBracket_add_left, add_lie, rawBracket_add_left, rawBracket_add_left,
      rawBracket_add_right, h1 z, h2 z]
    abel
  have hadd_right_split : ∀ A B₁ B₂ : wittSemiDirect K 1,
      (∀ z : TwistedAugTensor K Q α, rawBracket K Q A (rawBracket K Q B₁ z) =
        rawBracket K Q ⁅A, B₁⁆ z + rawBracket K Q B₁ (rawBracket K Q A z)) →
      (∀ z : TwistedAugTensor K Q α, rawBracket K Q A (rawBracket K Q B₂ z) =
        rawBracket K Q ⁅A, B₂⁆ z + rawBracket K Q B₂ (rawBracket K Q A z)) →
      ∀ z : TwistedAugTensor K Q α, rawBracket K Q A (rawBracket K Q (B₁ + B₂) z) =
        rawBracket K Q ⁅A, B₁ + B₂⁆ z + rawBracket K Q (B₁ + B₂) (rawBracket K Q A z) := by
    intro A B₁ B₂ h1 h2 z
    rw [rawBracket_add_left, rawBracket_add_right, lie_add, rawBracket_add_left,
      rawBracket_add_left, h1 z, h2 z]
    abel
  have hsingle_gen : ∀ (A : wittSemiDirect K 1)
      (hmono : ∀ (m : Fin 1 → ℤ) (z : TwistedAugTensor K Q α),
        rawBracket K Q A (rawBracket K Q (wittMonomial m) z) =
          rawBracket K Q ⁅A, wittMonomial (K := K) m⁆ z +
            rawBracket K Q (wittMonomial m) (rawBracket K Q A z))
      (hder : ∀ (m : ℤ) (z : TwistedAugTensor K Q α),
        rawBracket K Q A (rawBracket K Q (wittInr (wittDerivOne m)) z) =
          rawBracket K Q ⁅A, wittInr (wittDerivOne m)⁆ z +
            rawBracket K Q (wittInr (wittDerivOne m)) (rawBracket K Q A z))
      (z : TwistedAugTensor K Q α),
      rawBracket K Q A (rawBracket K Q (wittInl a₂ + wittInr D₂) z) =
        rawBracket K Q ⁅A, wittInl a₂ + wittInr D₂⁆ z +
          rawBracket K Q (wittInl a₂ + wittInr D₂) (rawBracket K Q A z) := by
    intro A hmono hder z
    refine hadd_right_split A (wittInl a₂) (wittInr D₂) ?_ ?_ z
    · induction a₂ using AddMonoidAlgebra.induction_linear with
      | zero =>
        intro z
        rw [wittInl_zero, lie_zero, rawBracket_zero_left, rawBracket_zero_left,
          rawBracket_zero_right, add_zero]
      | add u₁ u₂ hu₁ hu₂ =>
        rw [wittInl_add]
        exact hadd_right_split A (wittInl u₁) (wittInl u₂) hu₁ hu₂
      | single m c =>
        intro z
        rw [show AddMonoidAlgebra.single m c = c • AddMonoidAlgebra.single m (1 : K) by
          rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one], wittInl_smul,
          ← wittMonomial_def, lie_smul, rawBracket_smul_left, rawBracket_smul_left,
          rawBracket_smul_left, rawBracket_smul_right, hmono m z, smul_add]
    · rw [eq_derivPoly_smul_wittDerivOne_zero K D₂]
      generalize derivPoly K D₂ = g
      induction g using AddMonoidAlgebra.induction_linear with
      | zero =>
        intro z
        rw [zero_smul, wittInr_zero, lie_zero, rawBracket_zero_left, rawBracket_zero_left,
          rawBracket_zero_right, add_zero]
      | add g₁ g₂ hg₁ hg₂ =>
        rw [add_smul, wittInr_add]
        exact hadd_right_split A _ _ hg₁ hg₂
      | single m c =>
        intro z
        have hm : m = fun _ : Fin 1 ↦ m 0 := by ext i; fin_cases i; rfl
        rw [hm, show AddMonoidAlgebra.single (fun _ : Fin 1 ↦ m 0) c =
            c • AddMonoidAlgebra.single (fun _ : Fin 1 ↦ m 0) (1 : K) by
          rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one], smul_assoc,
          single_smul_wittDerivOne, add_zero, one_smul, wittInr_smul, lie_smul,
          rawBracket_smul_left, rawBracket_smul_left, rawBracket_smul_left,
          rawBracket_smul_right, hder (m 0) z, smul_add]
  refine hadd_split (wittInl a₁) (wittInr D₁) (wittInl a₂ + wittInr D₂) ?_ ?_ x
  · induction a₁ using AddMonoidAlgebra.induction_linear with
    | zero =>
      intro z
      rw [wittInl_zero, zero_lie, rawBracket_zero_left, rawBracket_zero_left,
        rawBracket_zero_right, zero_add]
    | add u₁ u₂ hu₁ hu₂ =>
      rw [wittInl_add]
      exact hadd_split (wittInl u₁) (wittInl u₂) (wittInl a₂ + wittInr D₂) hu₁ hu₂
    | single m c =>
      intro z
      rw [show AddMonoidAlgebra.single m c = c • AddMonoidAlgebra.single m (1 : K) by
        rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one], wittInl_smul,
        ← wittMonomial_def, smul_lie, rawBracket_smul_left, rawBracket_smul_left,
        rawBracket_smul_left, rawBracket_smul_right]
      rw [← smul_add]
      congr 1
      refine hsingle_gen (wittMonomial m)
        (fun k z' ↦ rawBracket_leibniz_mon_mon K Q m k z') (fun k z' ↦ ?_) z
      have hm : m = fun _ : Fin 1 ↦ m 0 := by ext i; fin_cases i; rfl
      rw [hm]
      exact rawBracket_leibniz_mon_deriv K Q k (m 0) z'
  · rw [eq_derivPoly_smul_wittDerivOne_zero K D₁]
    generalize derivPoly K D₁ = g
    induction g using AddMonoidAlgebra.induction_linear with
    | zero =>
      intro z
      rw [zero_smul, wittInr_zero, zero_lie, rawBracket_zero_left, rawBracket_zero_left,
        rawBracket_zero_right, zero_add]
    | add g₁ g₂ hg₁ hg₂ =>
      rw [add_smul, wittInr_add]
      exact hadd_split _ _ (wittInl a₂ + wittInr D₂) hg₁ hg₂
    | single m c =>
      intro z
      have hm : m = fun _ : Fin 1 ↦ m 0 := by ext i; fin_cases i; rfl
      rw [hm, show AddMonoidAlgebra.single (fun _ : Fin 1 ↦ m 0) c =
          c • AddMonoidAlgebra.single (fun _ : Fin 1 ↦ m 0) (1 : K) by
        rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one], smul_assoc,
        single_smul_wittDerivOne, add_zero, one_smul, wittInr_smul, smul_lie,
        rawBracket_smul_left, rawBracket_smul_left, rawBracket_smul_left,
        rawBracket_smul_right]
      rw [← smul_add]
      congr 1
      refine hsingle_gen (wittInr (wittDerivOne (m 0))) (fun k z' ↦ ?_)
        (fun k z' ↦ rawBracket_leibniz_deriv_deriv K Q (m 0) k z') z
      have hk : k = fun _ : Fin 1 ↦ k 0 := by ext i; fin_cases i; rfl
      rw [hk]
      exact rawBracket_leibniz_deriv_mon K Q (m 0) (k 0) z'

noncomputable instance {α : K} : LieRingModule (wittSemiDirect K 1) (TwistedAugTensor K Q α) where
  bracket := rawBracket K Q
  add_lie := rawBracket_add_left K Q
  lie_add := rawBracket_add_right K Q
  leibniz_lie := rawBracket_leibniz K Q

noncomputable instance {α : K} : LieModule K (wittSemiDirect K 1) (TwistedAugTensor K Q α) where
  smul_lie := rawBracket_smul_left K Q
  lie_smul := rawBracket_smul_right K Q

noncomputable instance {α : K} :
    IsAssociativeWittSemiDirectModule K 1 (TwistedAugTensor K Q α) where
  wittInl_lie a x := by
    change rawBracket K Q (wittInl a) x = a • x
    dsimp only [rawBracket]
    rw [wittInl_left, wittInl_right, _root_.map_zero, LinearMap.zero_apply]
    apply TwistedAugTensor.ext
    simp

/-- Equation (2.18) (second part, line 408): $t^r \cdot (q \otimes t^s) = q \otimes t^{r+s}$. -/
@[simp] theorem wittMonomial_lie_tmul {α : K} (r s : ℤ) (q : Q) :
    ⁅wittMonomial (K := K) (n := 1) (fun _ ↦ r),
        tmul (α := α) q (AddMonoidAlgebra.single (fun _ ↦ s) 1)⁆ =
      tmul (α := α) q (AddMonoidAlgebra.single (fun _ ↦ r + s) 1) := by
  rw [wittMonomial_def, IsAssociativeWittSemiDirectModule.wittInl_lie, smul_laurent_tmul,
    AddMonoidAlgebra.single_mul_single, one_mul]
  rfl

/-- Equation (2.18) (first part, line 407):
$d_r \cdot (q \otimes t^s) = (I(r) \cdot q) \otimes t^{r+s} + (s + \alpha) q \otimes t^{r+s}$. -/
@[simp] theorem wittDerivOne_lie_tmul {α : K} (r s : ℤ) (q : Q) :
    ⁅wittSemiDirectBasisDeriv (K := K) (n := 1) 0 (fun _ ↦ r),
        tmul (α := α) q (AddMonoidAlgebra.single (fun _ ↦ s) 1)⁆ =
      tmul (α := α)
        ⁅(⟨wittAugDerivOne K r, wittAugDerivOne_mem_augIdealDerivSubalgebra K r⟩ :
          augIdealDerivSubalgebra K 1 1 le_rfl), q⁆
        (AddMonoidAlgebra.single (fun _ ↦ r + s) 1) +
        ((s : K) + α) • tmul (α := α) q (AddMonoidAlgebra.single (fun _ ↦ r + s) 1) := by
  rw [wittSemiDirectBasisDeriv_def, ← wittDerivOne_def]
  change rawBracket K Q (wittInr (wittDerivOne r)) _ = _
  rw [rawBracket_wittDerivOne, tmul_add_left, tmul_smul_left]

end LieAction

end TwistedAugTensor

end TwistedAugTensorSection

end Papers.arxiv_2105_03722
