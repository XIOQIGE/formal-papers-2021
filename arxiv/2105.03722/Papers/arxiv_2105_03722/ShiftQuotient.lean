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

public import Papers.arxiv_2105_03722.Subalgebras

/-!
# Shift-Augmentation Quotient $V/W$ and $D_2$-Module Structure

This module formalizes lines 190 and 253–282 of Chakraborty and Eswara Rao (`arXiv:2105.03722v1`):

* Invariance of $W$ under $D_2$ (`D2Subalg_lie_mem_shiftAugSubmodule`, Proposition 2.1(5)) and
  the induced $D_2$-module structure on $V/W$ (`instLieRingModuleShiftAugQuotient`,
  `instLieModuleShiftAugQuotient`, `lie_mk_shiftAugQuotient`).
* Intertwining identity between $T_1(u, r, b_1, b_2)$ on $V$ and $I(u, r, b_1, b_2)$ on $V/W$
  (`mk_T1Op_eq_IElem_lie`).
* The linear isomorphism $V_\alpha \simeq_K V/W$ (`shiftAugQuotEquivWeightSpace`),
  irreducibility of $V/W$ as a $D_2$-module (`isIrreducible_shiftAugQuotient_D2Subalg`), the
  Lie algebra homomorphism $D_2 \toₗ⁅K⁆ \mathrm{End}_K(V_\alpha)$ (`D2ToEndWeightSpace`), and
  spanning/dimension identities (`shiftAugSubmodule_eq_span_weightSpace`,
  `finrank_shiftAugQuotient_eq_weightSpace`).
-/

public section

namespace Papers.arxiv_2105_03722

open Derivation
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

section D2AndShiftQuotient

variable {K : Type*} {n : ℕ} {B : Type*} {V : Type*}
  [Field K] [IsAlgClosed K] [CommRing B] [Algebra K B]
  [AddCommGroup V] [Module K V]
  [Module (AddMonoidAlgebra K (Fin n → ℤ) ⊗[K] B) V]
  [IsScalarTower K (AddMonoidAlgebra K (Fin n → ℤ) ⊗[K] B) V]
  [LieRingModule (LoopWitt K n B) V] [LieModule K (LoopWitt K n B) V]
  [IsAssociativeLoopWittModule K n B V]

/-- **Proposition 2.1(5)** (`` of `arXiv:2105.03722`): $W$ is a $D_2$-submodule of
$V$. -/
theorem D2Subalg_lie_mem_shiftAugSubmodule
    [LieModule.IsIrreducible K (LoopWitt K n B) V]
    (hwt : ∃ lam : Module.Dual K (loopCartan K n B), Nontrivial (LieModule.weightSpace V lam))
    (hfin : ∀ lam : Module.Dual K (loopCartan K n B),
      FiniteDimensional K (LieModule.weightSpace V lam))
    {x : LoopWitt K n B} (hx : x ∈ D2Subalg K n B (centralChar hwt hfin))
    {w : V} (hw : w ∈ shiftAugSubmodule K n B V) :
    ⁅x, w⁆ ∈ shiftAugSubmodule K n B V := by
  rw [← LieSubalgebra.mem_toSubmodule, toSubmodule_D2Subalg_eq] at hx
  induction hx using Submodule.span_induction with
  | zero => rw [zero_lie]; exact Submodule.zero_mem _
  | add x₁ x₂ _ _ ih₁ ih₂ => rw [add_lie]; exact Submodule.add_mem _ ih₁ ih₂
  | smul c x₁ _ ih => rw [smul_lie]; exact Submodule.smul_mem _ c ih
  | mem _ hx₀ =>
    rcases hx₀ with ⟨u, r, b₁, b₂, rfl⟩
    rw [shiftAugSubmodule_def] at hw
    induction hw using Submodule.span_induction with
    | zero => rw [lie_zero]; exact Submodule.zero_mem _
    | add w₁ w₂ _ _ ih₁ ih₂ => rw [lie_add]; exact Submodule.add_mem _ ih₁ ih₂
    | smul c w₁ _ ih => rw [lie_smul]; exact Submodule.smul_mem _ c ih
    | mem _ hw₀ =>
      rcases hw₀ with ⟨s, v, rfl⟩
      simp only [IElem_def, sub_lie, lie_sub, smul_lie]
      rw [deriv_lie_monomial_lie, deriv_lie_monomial_lie, zero_add, mul_one, mul_one,
        monomial_lie_eq_smul_one hwt hfin (r + s) b₂ v,
        monomial_lie_eq_smul_one hwt hfin s (b₁ * b₂) v, map_mul]
      have heq :
          (centralChar hwt hfin b₁ •
              ((u ⬝ᵥ fun i ↦ (s i : K)) •
                (centralChar hwt hfin b₂ • ⁅LoopWitt.monomial (K := K) (r + s) (1 : B), v⁆) +
                ⁅LoopWitt.monomial (K := K) s (1 : B), ⁅LoopWitt.deriv u r b₂, v⁆⁆) -
            ((u ⬝ᵥ fun i ↦ (s i : K)) •
              ((centralChar hwt hfin b₁ * centralChar hwt hfin b₂) •
                ⁅LoopWitt.monomial (K := K) s (1 : B), v⁆) +
              ⁅LoopWitt.monomial (K := K) s (1 : B), ⁅LoopWitt.deriv u 0 (b₁ * b₂), v⁆⁆)) -
            (centralChar hwt hfin b₁ • ⁅LoopWitt.deriv u r b₂, v⁆ -
              ⁅LoopWitt.deriv u 0 (b₁ * b₂), v⁆) =
            ((u ⬝ᵥ fun i ↦ (s i : K)) *
              (centralChar hwt hfin b₁ * centralChar hwt hfin b₂)) •
              ((⁅LoopWitt.monomial (K := K) (r + s) (1 : B), v⁆ - v) -
                (⁅LoopWitt.monomial (K := K) s (1 : B), v⁆ - v)) +
            (centralChar hwt hfin b₁ •
              (⁅LoopWitt.monomial (K := K) s (1 : B), ⁅LoopWitt.deriv u r b₂, v⁆⁆ -
                ⁅LoopWitt.deriv u r b₂, v⁆) -
              (⁅LoopWitt.monomial (K := K) s (1 : B), ⁅LoopWitt.deriv u 0 (b₁ * b₂), v⁆⁆ -
                ⁅LoopWitt.deriv u 0 (b₁ * b₂), v⁆)) := by
        simp only [smul_add, smul_sub, ← mul_smul]
        rw [show centralChar hwt hfin b₁ *
            ((u ⬝ᵥ fun i ↦ (s i : K)) * centralChar hwt hfin b₂) =
            (u ⬝ᵥ fun i ↦ (s i : K)) *
              (centralChar hwt hfin b₁ * centralChar hwt hfin b₂) by ring]
        abel
      rw [heq]
      exact add_mem
        (Submodule.smul_mem _ _ (sub_mem (shift_sub_mem_shiftAugSubmodule (r + s) v)
          (shift_sub_mem_shiftAugSubmodule s v)))
        (sub_mem (Submodule.smul_mem _ _ (shift_sub_mem_shiftAugSubmodule s _))
          (shift_sub_mem_shiftAugSubmodule s _))

private noncomputable def D2QuotEnd
    [LieModule.IsIrreducible K (LoopWitt K n B) V]
    (hwt : ∃ lam : Module.Dual K (loopCartan K n B), Nontrivial (LieModule.weightSpace V lam))
    (hfin : ∀ lam : Module.Dual K (loopCartan K n B),
      FiniteDimensional K (LieModule.weightSpace V lam))
    (x : D2Subalg K n B (centralChar hwt hfin)) :
    Module.End K (V ⧸ shiftAugSubmodule K n B V) :=
  Submodule.liftQ (shiftAugSubmodule K n B V)
    { toFun := fun v ↦ (Submodule.Quotient.mk ⁅x.1, v⁆ : V ⧸ shiftAugSubmodule K n B V)
      map_add' := fun v₁ v₂ ↦ by rw [lie_add, Submodule.Quotient.mk_add]
      map_smul' := fun c v ↦ by rw [lie_smul, Submodule.Quotient.mk_smul]; rfl }
    (fun v hv ↦ by
      rw [LinearMap.mem_ker]
      change (Submodule.Quotient.mk ⁅x.1, v⁆ : V ⧸ shiftAugSubmodule K n B V) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact D2Subalg_lie_mem_shiftAugSubmodule hwt hfin x.2 hv)

/-- `LieRingModule` structure on `V ⧸ shiftAugSubmodule K n B V` over `D2Subalg`
(Proposition 2.1(5)). -/
@[instance_reducible]
noncomputable def instLieRingModuleShiftAugQuotient
    [LieModule.IsIrreducible K (LoopWitt K n B) V]
    (hwt : ∃ lam : Module.Dual K (loopCartan K n B), Nontrivial (LieModule.weightSpace V lam))
    (hfin : ∀ lam : Module.Dual K (loopCartan K n B),
      FiniteDimensional K (LieModule.weightSpace V lam)) :
    LieRingModule (D2Subalg K n B (centralChar hwt hfin)) (V ⧸ shiftAugSubmodule K n B V) where
  bracket x q := D2QuotEnd hwt hfin x q
  add_lie x y q := by
    induction q using Submodule.Quotient.induction_on with
    | H v =>
      change Submodule.Quotient.mk ⁅(x + y).1, v⁆ =
        (Submodule.Quotient.mk ⁅x.1, v⁆ : V ⧸ shiftAugSubmodule K n B V) +
          Submodule.Quotient.mk ⁅y.1, v⁆
      rw [Submodule.coe_add, add_lie, Submodule.Quotient.mk_add]
  lie_add x q₁ q₂ := _root_.map_add (D2QuotEnd hwt hfin x) q₁ q₂
  leibniz_lie x y q := by
    induction q using Submodule.Quotient.induction_on with
    | H v =>
      change Submodule.Quotient.mk ⁅x.1, ⁅y.1, v⁆⁆ =
        (Submodule.Quotient.mk ⁅⁅x, y⁆.1, v⁆ : V ⧸ shiftAugSubmodule K n B V) +
          Submodule.Quotient.mk ⁅y.1, ⁅x.1, v⁆⁆
      rw [LieSubalgebra.coe_bracket, leibniz_lie, Submodule.Quotient.mk_add]

@[simp] theorem lie_mk_shiftAugQuotient
    [LieModule.IsIrreducible K (LoopWitt K n B) V]
    (hwt : ∃ lam : Module.Dual K (loopCartan K n B), Nontrivial (LieModule.weightSpace V lam))
    (hfin : ∀ lam : Module.Dual K (loopCartan K n B),
      FiniteDimensional K (LieModule.weightSpace V lam))
    (x : D2Subalg K n B (centralChar hwt hfin)) (v : V) :
    (let _ := instLieRingModuleShiftAugQuotient hwt hfin
     ⁅x, (Submodule.Quotient.mk v : V ⧸ shiftAugSubmodule K n B V)⁆) =
      Submodule.Quotient.mk ⁅x.1, v⁆ := by
  rfl

/-- `LieModule` structure on `V ⧸ shiftAugSubmodule K n B V` over `D2Subalg`
(Proposition 2.1(5)). -/
theorem instLieModuleShiftAugQuotient
    [LieModule.IsIrreducible K (LoopWitt K n B) V]
    (hwt : ∃ lam : Module.Dual K (loopCartan K n B), Nontrivial (LieModule.weightSpace V lam))
    (hfin : ∀ lam : Module.Dual K (loopCartan K n B),
      FiniteDimensional K (LieModule.weightSpace V lam)) :
    let _ := instLieRingModuleShiftAugQuotient hwt hfin
    LieModule K (D2Subalg K n B (centralChar hwt hfin)) (V ⧸ shiftAugSubmodule K n B V) := by
  let _ := instLieRingModuleShiftAugQuotient hwt hfin
  exact
    { smul_lie := fun c x q ↦ by
        induction q using Submodule.Quotient.induction_on with
        | H v =>
          change Submodule.Quotient.mk ⁅(c • x).1, v⁆ =
            c • (Submodule.Quotient.mk ⁅x.1, v⁆ : V ⧸ shiftAugSubmodule K n B V)
          rw [Submodule.coe_smul, smul_lie, Submodule.Quotient.mk_smul]
      lie_smul := fun c x q ↦ _root_.map_smul (D2QuotEnd hwt hfin x) c q }

/-- **Proposition 2.1(6)** (intertwining relation, lines 266–278): under the quotient map
$v \mapsto \overline{v}$, the action of $T_1(u, r, b_1, b_2)$ on $V_\alpha$ equals the action of
$I(u, r, b_1, b_2)$ on $V/W$. -/
theorem mk_T1Op_eq_IElem_lie
    [LieModule.IsIrreducible K (LoopWitt K n B) V]
    (hwt : ∃ lam : Module.Dual K (loopCartan K n B), Nontrivial (LieModule.weightSpace V lam))
    (hfin : ∀ lam : Module.Dual K (loopCartan K n B),
      FiniteDimensional K (LieModule.weightSpace V lam))
    (u : Fin n → K) (r : Fin n → ℤ) (b₁ b₂ : B) (v : V) :
    (Submodule.Quotient.mk (T1Op u r b₁ b₂ v) : V ⧸ shiftAugSubmodule K n B V) =
      Submodule.Quotient.mk ⁅IElem (centralChar hwt hfin) u r b₁ b₂, v⁆ := by
  rw [Submodule.Quotient.eq, T1Op_apply, TOp4_apply, IElem_def, sub_lie, smul_lie,
    monomial_lie_eq_smul_one hwt hfin]
  have heq : (centralChar hwt hfin b₁ •
        ⁅LoopWitt.monomial (K := K) (-r) (1 : B), ⁅LoopWitt.deriv u r b₂, v⁆⁆ -
      ⁅LoopWitt.deriv u 0 (b₁ * b₂), v⁆) -
      (centralChar hwt hfin b₁ • ⁅LoopWitt.deriv u r b₂, v⁆ -
        ⁅LoopWitt.deriv u 0 (b₁ * b₂), v⁆) =
      centralChar hwt hfin b₁ •
        (⁅LoopWitt.monomial (K := K) (-r) (1 : B), ⁅LoopWitt.deriv u r b₂, v⁆⁆ -
          ⁅LoopWitt.deriv u r b₂, v⁆) := by
    rw [smul_sub]
    abel
  rw [heq]
  exact Submodule.smul_mem _ _ (shift_sub_mem_shiftAugSubmodule (-r) _)

end D2AndShiftQuotient

section ShiftAugEquivSection

variable {K : Type*} {n : ℕ} {B : Type*} {V : Type*}
  [Field K] [CommRing B] [Algebra K B] [AddCommGroup V] [Module K V]
  [Module (AddMonoidAlgebra K (Fin n → ℤ) ⊗[K] B) V]
  [IsScalarTower K (AddMonoidAlgebra K (Fin n → ℤ) ⊗[K] B) V]
  [LieRingModule (LoopWitt K n B) V] [LieModule K (LoopWitt K n B) V]
  [IsAssociativeLoopWittModule K n B V]

private noncomputable def shiftBackFromLoopWeightSpace [Nontrivial B] (α : Fin n → K)
    (hdir : DirectSum.IsInternal (fun m : Fin n → ℤ ↦
      LieModule.weightSpace V (loopCartanWeight K n B (α + fun i ↦ (m i : K))))) :
    V →ₗ[K] LieModule.weightSpace V (loopCartanWeight K n B α) :=
  (DirectSum.toModule K (Fin n → ℤ) (LieModule.weightSpace V (loopCartanWeight K n B α))
      (fun m ↦ (loopWittWeightSpaceEquiv (V := V) α m).symm.toLinearMap)) ∘ₗ
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap (fun m : Fin n → ℤ ↦
      (LieModule.weightSpace V
        (loopCartanWeight K n B (α + fun i ↦ (m i : K)))).toSubmodule)) hdir).symm.toLinearMap

private theorem shiftBackFromLoopWeightSpace_apply_zero [Nontrivial B] (α : Fin n → K)
    (hdir : DirectSum.IsInternal (fun m : Fin n → ℤ ↦
      LieModule.weightSpace V (loopCartanWeight K n B (α + fun i ↦ (m i : K)))))
    (u : LieModule.weightSpace V (loopCartanWeight K n B α)) :
    shiftBackFromLoopWeightSpace α hdir (u : V) = u := by
  let W : (Fin n → ℤ) → Submodule K V := fun m ↦
    (LieModule.weightSpace V (loopCartanWeight K n B (α + fun i ↦ (m i : K)))).toSubmodule
  have h0 : α + (fun i : Fin n ↦ ((0 : Fin n → ℤ) i : K)) = α := by ext; simp
  have hu₀ : (u : V) ∈ W 0 := by
    change (u : V) ∈ LieModule.weightSpace V
      (loopCartanWeight K n B (α + fun i ↦ ((0 : Fin n → ℤ) i : K)))
    rw [h0]; exact u.2
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap W) hdir
  have hsymm : e.symm (u : V) = DirectSum.of (fun i ↦ W i) (0 : Fin n → ℤ) ⟨u, hu₀⟩ :=
    e.symm_apply_eq.mpr (DirectSum.coeLinearMap_of W (0 : Fin n → ℤ) ⟨(u : V), hu₀⟩).symm
  change DirectSum.toModule K (Fin n → ℤ) _
    (fun m ↦ (loopWittWeightSpaceEquiv (V := V) α m).symm.toLinearMap) (e.symm (u : V)) = u
  rw [hsymm, ← DirectSum.lof_eq_of (R := K)]; erw [DirectSum.toModule_lof]
  apply Subtype.ext; erw [loopWittWeightSpaceEquiv_symm_apply]; rw [neg_zero, monomial_zero_one_lie]

private theorem shiftBackFromLoopWeightSpace_lie_monomial [Nontrivial B] (α : Fin n → K)
    (hdir : DirectSum.IsInternal (fun m : Fin n → ℤ ↦
      LieModule.weightSpace V (loopCartanWeight K n B (α + fun i ↦ (m i : K)))))
    (r : Fin n → ℤ) (v : V) :
    shiftBackFromLoopWeightSpace α hdir ⁅LoopWitt.monomial (K := K) r (1 : B), v⁆ =
      shiftBackFromLoopWeightSpace α hdir v := by
  let W : (Fin n → ℤ) → Submodule K V := fun m ↦
    (LieModule.weightSpace V (loopCartanWeight K n B (α + fun i ↦ (m i : K)))).toSubmodule
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap W) hdir
  have hv : v = DirectSum.coeLinearMap W (e.symm v) := (e.apply_symm_apply v).symm
  generalize e.symm v = d at hv; rw [hv]; clear hv
  induction d using DirectSum.induction_on with
  | zero => simp
  | of m w =>
    rw [DirectSum.coeLinearMap_of]
    have hshift : (α + fun i ↦ (m i : K)) + (fun i ↦ (r i : K)) =
        α + fun i ↦ ((m + r) i : K) := by ext i; simp [add_assoc]
    have hw_mem : ⁅LoopWitt.monomial (K := K) r (1 : B), (w : V)⁆ ∈ W (m + r) := by
      change ⁅LoopWitt.monomial (K := K) r (1 : B), (w : V)⁆ ∈
        LieModule.weightSpace V (loopCartanWeight K n B (α + fun i ↦ ((m + r) i : K)))
      rw [← hshift]; exact monomial_one_lie_mem_weightSpace w.2 r
    let w' : W (m + r) := ⟨⁅LoopWitt.monomial (K := K) r (1 : B), (w : V)⁆, hw_mem⟩
    have hsymm1 : e.symm ⁅LoopWitt.monomial (K := K) r (1 : B), (w : V)⁆ =
        DirectSum.of (fun i ↦ W i) (m + r) w' :=
      e.symm_apply_eq.mpr (DirectSum.coeLinearMap_of W (m + r) w').symm
    have hsymm2 : e.symm (w : V) = DirectSum.of (fun i ↦ W i) m w :=
      e.symm_apply_eq.mpr (DirectSum.coeLinearMap_of W m w).symm
    change DirectSum.toModule K (Fin n → ℤ) _
      (fun k ↦ (loopWittWeightSpaceEquiv (V := V) α k).symm.toLinearMap)
      (e.symm ⁅LoopWitt.monomial (K := K) r (1 : B), (w : V)⁆) =
      DirectSum.toModule K (Fin n → ℤ) _
        (fun k ↦ (loopWittWeightSpaceEquiv (V := V) α k).symm.toLinearMap) (e.symm (w : V))
    rw [hsymm1, hsymm2, ← DirectSum.lof_eq_of (R := K), ← DirectSum.lof_eq_of (R := K)]
    erw [DirectSum.toModule_lof, DirectSum.toModule_lof]
    apply Subtype.ext
    erw [loopWittWeightSpaceEquiv_symm_apply, loopWittWeightSpaceEquiv_symm_apply]
    rw [monomial_lie_monomial_lie, mul_one, neg_add_rev, add_comm (-r) (-m), add_assoc,
      neg_add_cancel, add_zero]
  | add d₁ d₂ hd₁ hd₂ =>
    rw [_root_.map_add, lie_add, _root_.map_add, _root_.map_add, hd₁, hd₂]

/-- Identification $V_\alpha \simeq_K V/W$ (Section 3, line 190). -/
noncomputable def shiftAugQuotEquivWeightSpace [Nontrivial B] (α : Fin n → K)
    (hdir : DirectSum.IsInternal (fun m : Fin n → ℤ ↦
      LieModule.weightSpace V (loopCartanWeight K n B (α + fun i ↦ (m i : K))))) :
    LieModule.weightSpace V (loopCartanWeight K n B α) ≃ₗ[K]
      (V ⧸ shiftAugSubmodule K n B V) := by
  let Φ := shiftBackFromLoopWeightSpace α hdir
  have hker : shiftAugSubmodule K n B V ≤ LinearMap.ker Φ := by
    rw [shiftAugSubmodule_def]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨r, v, rfl⟩
    change Φ (⁅LoopWitt.monomial (K := K) r (1 : B), v⁆ - v) = 0
    rw [_root_.map_sub, shiftBackFromLoopWeightSpace_lie_monomial, sub_self]
  let invMap : (V ⧸ shiftAugSubmodule K n B V) →ₗ[K]
      LieModule.weightSpace V (loopCartanWeight K n B α) :=
    Submodule.liftQ (shiftAugSubmodule K n B V) Φ hker
  refine LinearEquiv.ofLinearMap
    ((shiftAugSubmodule K n B V).mkQ.comp
      (LieModule.weightSpace V (loopCartanWeight K n B α)).subtype)
    invMap (LinearMap.ext fun q ↦ ?_)
    (LinearMap.ext fun u ↦ shiftBackFromLoopWeightSpace_apply_zero α hdir u)
  induction q using Submodule.Quotient.induction_on with
  | H v =>
    let W : (Fin n → ℤ) → Submodule K V := fun m ↦
      (LieModule.weightSpace V (loopCartanWeight K n B (α + fun i ↦ (m i : K)))).toSubmodule
    let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap W) hdir
    have hv : v = DirectSum.coeLinearMap W (e.symm v) := (e.apply_symm_apply v).symm
    generalize e.symm v = d at hv; rw [hv]; clear hv
    induction d using DirectSum.induction_on with
    | zero => simp
    | of m w =>
      rw [DirectSum.coeLinearMap_of]
      have hsymm : e.symm (w : V) = DirectSum.of (fun i ↦ W i) m w :=
        e.symm_apply_eq.mpr (DirectSum.coeLinearMap_of W m w).symm
      set u : LieModule.weightSpace V (loopCartanWeight K n B α) :=
        (loopWittWeightSpaceEquiv (V := V) α m).symm w
      have hinv : invMap (Submodule.Quotient.mk (w : V)) = u := by
        change DirectSum.toModule K (Fin n → ℤ) _
          (fun k ↦ (loopWittWeightSpaceEquiv (V := V) α k).symm.toLinearMap) (e.symm (w : V)) = u
        rw [hsymm, ← DirectSum.lof_eq_of (R := K)]; erw [DirectSum.toModule_lof]; rfl
      change Submodule.Quotient.mk ((invMap (Submodule.Quotient.mk (w : V)) :
          LieModule.weightSpace V (loopCartanWeight K n B α)) : V) =
        Submodule.Quotient.mk (w : V)
      rw [hinv]; symm; rw [Submodule.Quotient.eq]
      have hw_eq : (w : V) = ⁅LoopWitt.monomial (K := K) m (1 : B), (u : V)⁆ := by
        rw [loopWittWeightSpaceEquiv_symm_apply, monomial_lie_monomial_lie, add_neg_cancel,
          mul_one, monomial_zero_one_lie]
      rw [hw_eq]
      exact shift_sub_mem_shiftAugSubmodule m (u : V)
    | add d₁ d₂ hd₁ hd₂ =>
      simp only [_root_.map_add, Submodule.Quotient.mk_add]; rw [hd₁, hd₂]

@[simp] theorem shiftAugQuotEquivWeightSpace_apply [Nontrivial B] (α : Fin n → K)
    (hdir : DirectSum.IsInternal (fun m : Fin n → ℤ ↦
      LieModule.weightSpace V (loopCartanWeight K n B (α + fun i ↦ (m i : K)))))
    (u : LieModule.weightSpace V (loopCartanWeight K n B α)) :
    shiftAugQuotEquivWeightSpace α hdir u = Submodule.Quotient.mk (u : V) := by
  rfl

end ShiftAugEquivSection

section D2IrreducibilityAndMap

variable {K : Type*} {n : ℕ} {B : Type*} {V : Type*}
  [Field K] [CharZero K] [IsAlgClosed K] [CommRing B] [Algebra K B]
  [AddCommGroup V] [Module K V]
  [Module (AddMonoidAlgebra K (Fin n → ℤ) ⊗[K] B) V]
  [IsScalarTower K (AddMonoidAlgebra K (Fin n → ℤ) ⊗[K] B) V]
  [LieRingModule (LoopWitt K n B) V] [LieModule K (LoopWitt K n B) V]
  [IsAssociativeLoopWittModule K n B V]

/-- **Proposition 2.1(5)–(6)** (irreducibility of $V/W$ over $D_2$): $V/W$ is an irreducible
$D_2$-module. -/
theorem isIrreducible_shiftAugQuotient_D2Subalg
    [Nontrivial B] [LieModule.IsIrreducible K (LoopWitt K n B) V]
    (hwt : ∃ lam : Module.Dual K (loopCartan K n B), Nontrivial (LieModule.weightSpace V lam))
    (hfin : ∀ lam : Module.Dual K (loopCartan K n B),
      FiniteDimensional K (LieModule.weightSpace V lam))
    (α : Fin n → K)
    (hdir : DirectSum.IsInternal
      (fun m : Fin n → ℤ ↦
        LieModule.weightSpace V (loopCartanWeight K n B (α + fun i ↦ (m i : K))))) :
    let _ := instLieRingModuleShiftAugQuotient hwt hfin
    have _ := instLieModuleShiftAugQuotient hwt hfin
    LieModule.IsIrreducible K (D2Subalg K n B (centralChar hwt hfin))
      (V ⧸ shiftAugSubmodule K n B V) := by
  have : Nontrivial V := LieModule.nontrivial_of_isIrreducible K (LoopWitt K n B) V
  let _ : LieRingModule (D2Subalg K n B (centralChar hwt hfin))
      (V ⧸ shiftAugSubmodule K n B V) := instLieRingModuleShiftAugQuotient hwt hfin
  have _ : LieModule K (D2Subalg K n B (centralChar hwt hfin))
      (V ⧸ shiftAugSubmodule K n B V) := instLieModuleShiftAugQuotient hwt hfin
  let _ : LieRingModule (D1Subalg K n B V)
      (LieModule.weightSpace V (loopCartanWeight K n B α)) :=
    LieRingModule.compLieHom _ (D1ToEndWeightSpace (K := K) (n := n) (B := B) (V := V) α)
  let _ : LieModule K (D1Subalg K n B V)
      (LieModule.weightSpace V (loopCartanWeight K n B α)) :=
    LieModule.compLieHom _ (D1ToEndWeightSpace (K := K) (n := n) (B := B) (V := V) α)
  have hirr1 : LieModule.IsIrreducible K (D1Subalg K n B V)
      (LieModule.weightSpace V (loopCartanWeight K n B α)) :=
    isIrreducible_weightSpace_D1Subalg hwt hfin α hdir
  have _ : Nontrivial (LieModule.weightSpace V (loopCartanWeight K n B α)) :=
    LieModule.nontrivial_of_isIrreducible K (D1Subalg K n B V) _
  let eW := shiftAugQuotEquivWeightSpace α hdir
  refine
    { exists_pair_ne := by
        obtain ⟨u, hu⟩ := exists_ne (0 : LieModule.weightSpace V (loopCartanWeight K n B α))
        refine ⟨⊥, ⊤, fun h ↦ hu (eW.injective ?_)⟩
        have hm : eW u ∈ (⊥ : LieSubmodule K (D2Subalg K n B (centralChar hwt hfin))
            (V ⧸ shiftAugSubmodule K n B V)) := by rw [h]; trivial
        rwa [LieSubmodule.mem_bot, ← _root_.map_zero eW] at hm
      eq_bot_or_eq_top := fun Nbar ↦ ?_ }
  let N₀ : LieSubmodule K (D1Subalg K n B V)
      (LieModule.weightSpace V (loopCartanWeight K n B α)) :=
    { toSubmodule := Nbar.toSubmodule.comap eW.toLinearMap
      lie_mem := fun {f u} hu ↦ by
        change eW ⁅f, u⁆ ∈ Nbar
        induction f using D1Subalg.induction_on with
        | zero => rw [zero_lie, _root_.map_zero]; exact Nbar.zero_mem
        | add f₁ f₂ ih₁ ih₂ => rw [add_lie, _root_.map_add]; exact Nbar.add_mem ih₁ ih₂
        | smul c f₁ ih => rw [smul_lie, _root_.map_smul]; exact Nbar.smul_mem c ih
        | t1op w r b₁ b₂ =>
          rw [shiftAugQuotEquivWeightSpace_apply]
          have hcoe : ((⁅(⟨T1Op w r b₁ b₂, T1Op_mem_D1Subalg w r b₁ b₂⟩ : D1Subalg K n B V), u⁆ :
              LieModule.weightSpace V (loopCartanWeight K n B α)) : V) =
              T1Op w r b₁ b₂ (u : V) :=
            D1ToEndWeightSpace_apply α ⟨T1Op w r b₁ b₂, T1Op_mem_D1Subalg w r b₁ b₂⟩ u
          change (Submodule.Quotient.mk ((⁅(⟨T1Op w r b₁ b₂,
              T1Op_mem_D1Subalg w r b₁ b₂⟩ : D1Subalg K n B V), u⁆ :
              LieModule.weightSpace V (loopCartanWeight K n B α)) : V) :
              V ⧸ shiftAugSubmodule K n B V) ∈ Nbar
          rw [hcoe, mk_T1Op_eq_IElem_lie hwt hfin, ← lie_mk_shiftAugQuotient hwt hfin
            ⟨IElem (centralChar hwt hfin) w r b₁ b₂, IElem_mem_D2Subalg _ w r b₁ b₂⟩ (u : V)]
          exact Nbar.lie_mem (x := ⟨IElem (centralChar hwt hfin) w r b₁ b₂,
            IElem_mem_D2Subalg _ w r b₁ b₂⟩) hu }
  rcases hirr1.eq_bot_or_eq_top N₀ with hbot | htop
  · left
    ext q
    obtain ⟨u, rfl⟩ := eW.surjective q
    simp only [LieSubmodule.mem_bot]
    constructor
    · intro hq
      have hu : u ∈ N₀ := hq
      rw [hbot, LieSubmodule.mem_bot] at hu
      rw [hu, _root_.map_zero]
    · intro h0
      rw [h0]
      exact Nbar.zero_mem
  · right
    ext q
    obtain ⟨u, rfl⟩ := eW.surjective q
    simp only [LieSubmodule.mem_top, iff_true]
    have hu : u ∈ N₀ := by rw [htop]; trivial
    exact hu

/-- Conjugating the action of $D_2$ on $V/W$ along $e_W : V_\alpha \xrightarrow{\sim} V/W$ defines a
canonical Lie algebra homomorphism $D_2 \toₗ⁅K⁆ \mathrm{End}_K(V_\alpha)$ sending
$I(u, r, b_1, b_2)$ to $T_1(u, r, b_1, b_2)|_{V_\alpha}$. -/
noncomputable def D2ToEndWeightSpace
    [Nontrivial B] [LieModule.IsIrreducible K (LoopWitt K n B) V]
    (hwt : ∃ lam : Module.Dual K (loopCartan K n B), Nontrivial (LieModule.weightSpace V lam))
    (hfin : ∀ lam : Module.Dual K (loopCartan K n B),
      FiniteDimensional K (LieModule.weightSpace V lam))
    (α : Fin n → K)
    (hdir : DirectSum.IsInternal
      (fun m : Fin n → ℤ ↦
        LieModule.weightSpace V (loopCartanWeight K n B (α + fun i ↦ (m i : K))))) :
    D2Subalg K n B (centralChar hwt hfin) →ₗ⁅K⁆
      Module.End K (LieModule.weightSpace V (loopCartanWeight K n B α)) :=
  let _ := instLieRingModuleShiftAugQuotient hwt hfin
  have _ := instLieModuleShiftAugQuotient hwt hfin
  let e := shiftAugQuotEquivWeightSpace (V := V) α hdir
  let ρ := LieModule.toEnd K (D2Subalg K n B (centralChar hwt hfin))
    (V ⧸ shiftAugSubmodule K n B V)
  { toFun := fun x ↦ e.symm.toLinearMap ∘ₗ ρ x ∘ₗ e.toLinearMap
    map_add' := fun x y ↦ by ext u; simp [_root_.map_add]
    map_smul' := fun c x ↦ by ext u; simp [_root_.map_smul]
    map_lie' := fun {x y} ↦ by
      ext u
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Ring.lie_def, LinearMap.sub_apply,
        mul_apply_eq_comp, LieHom.map_lie, _root_.map_sub, LinearEquiv.apply_symm_apply] }

omit [CharZero K] in
theorem D2ToEndWeightSpace_IElem
    [Nontrivial B] [LieModule.IsIrreducible K (LoopWitt K n B) V]
    (hwt : ∃ lam : Module.Dual K (loopCartan K n B), Nontrivial (LieModule.weightSpace V lam))
    (hfin : ∀ lam : Module.Dual K (loopCartan K n B),
      FiniteDimensional K (LieModule.weightSpace V lam))
    (α : Fin n → K)
    (hdir : DirectSum.IsInternal
      (fun m : Fin n → ℤ ↦
        LieModule.weightSpace V (loopCartanWeight K n B (α + fun i ↦ (m i : K)))))
    (u : Fin n → K) (r : Fin n → ℤ) (b₁ b₂ : B) :
    D2ToEndWeightSpace hwt hfin α hdir
      ⟨IElem (centralChar hwt hfin) u r b₁ b₂, IElem_mem_D2Subalg _ u r b₁ b₂⟩ =
      D1ToEndWeightSpace α ⟨T1Op u r b₁ b₂, T1Op_mem_D1Subalg u r b₁ b₂⟩ := by
  let _ := instLieRingModuleShiftAugQuotient hwt hfin
  have _ := instLieModuleShiftAugQuotient hwt hfin
  refine LinearMap.ext fun v ↦ ?_
  apply (shiftAugQuotEquivWeightSpace α hdir).injective
  dsimp only [D2ToEndWeightSpace, LieHom.coe_mk, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [LinearEquiv.apply_symm_apply, shiftAugQuotEquivWeightSpace_apply,
    shiftAugQuotEquivWeightSpace_apply, LieModule.toEnd_apply_apply,
    lie_mk_shiftAugQuotient hwt hfin, D1ToEndWeightSpace_apply]
  exact (mk_T1Op_eq_IElem_lie hwt hfin u r b₁ b₂ (v : V)).symm

end D2IrreducibilityAndMap

section ShiftAugSpanAndDim

variable {K : Type*} {n : ℕ} {B : Type*} {V : Type*}
  [Field K] [CommRing B] [Algebra K B]
  [AddCommGroup V] [Module K V]
  [Module (AddMonoidAlgebra K (Fin n → ℤ) ⊗[K] B) V]
  [IsScalarTower K (AddMonoidAlgebra K (Fin n → ℤ) ⊗[K] B) V]
  [LieRingModule (LoopWitt K n B) V] [LieModule K (LoopWitt K n B) V]
  [IsAssociativeLoopWittModule K n B V]

/-- **Section 3, line 190**:
$W = \mathrm{span}_K \{t^r v - v : v \in V_\alpha, r \in \mathbb{Z}^n\}$
coincides with $\mathrm{span}_K \{t^r v - v : v \in V, r \in \mathbb{Z}^n\}$. -/
theorem shiftAugSubmodule_eq_span_weightSpace [Nontrivial B] (α : Fin n → K)
    (hdir : DirectSum.IsInternal
      (fun m : Fin n → ℤ ↦
        LieModule.weightSpace V (loopCartanWeight K n B (α + fun i ↦ (m i : K))))) :
    Submodule.span K {w : V | ∃ (r : Fin n → ℤ)
        (v : LieModule.weightSpace V (loopCartanWeight K n B α)),
        ⁅LoopWitt.monomial (K := K) r (1 : B), (v : V)⁆ - (v : V) = w} =
      shiftAugSubmodule K n B V := by
  let S := Submodule.span K {w : V | ∃ (r : Fin n → ℤ)
      (v : LieModule.weightSpace V (loopCartanWeight K n B α)),
      ⁅LoopWitt.monomial (K := K) r (1 : B), (v : V)⁆ - (v : V) = w}
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨r, v, rfl⟩
    exact shift_sub_mem_shiftAugSubmodule r (v : V)
  · rw [shiftAugSubmodule_def]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨r, v, rfl⟩
    let W : (Fin n → ℤ) → Submodule K V := fun m ↦
      (LieModule.weightSpace V (loopCartanWeight K n B (α + fun i ↦ (m i : K)))).toSubmodule
    let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap W) hdir
    have hv_eq : e (e.symm v) = v := e.apply_symm_apply v
    generalize e.symm v = d at hv_eq
    rw [← hv_eq]; clear hv_eq
    induction d using DirectSum.induction_on with
    | zero => simp
    | of m u =>
      change ⁅LoopWitt.monomial (K := K) r (1 : B),
          DirectSum.coeLinearMap W (DirectSum.of (fun i ↦ W i) m u)⁆ -
        DirectSum.coeLinearMap W (DirectSum.of (fun i ↦ W i) m u) ∈ S
      rw [DirectSum.coeLinearMap_of]
      let u₀ : LieModule.weightSpace V (loopCartanWeight K n B α) :=
        (loopWittWeightSpaceEquiv (V := V) α m).symm u
      have hu_eq : (u : V) = ⁅LoopWitt.monomial (K := K) m (1 : B), (u₀ : V)⁆ := by
        rw [← loopWittWeightSpaceEquiv_apply (V := V) α m u₀]
        exact (congrArg Subtype.val
          ((loopWittWeightSpaceEquiv (V := V) α m).apply_symm_apply u)).symm
      rw [hu_eq, monomial_lie_monomial_lie, mul_one]
      have hdiff : ⁅LoopWitt.monomial (K := K) (r + m) (1 : B), (u₀ : V)⁆ -
          ⁅LoopWitt.monomial (K := K) m (1 : B), (u₀ : V)⁆ =
          (⁅LoopWitt.monomial (K := K) (r + m) (1 : B), (u₀ : V)⁆ - (u₀ : V)) -
            (⁅LoopWitt.monomial (K := K) m (1 : B), (u₀ : V)⁆ - (u₀ : V)) := by
        abel
      rw [hdiff]
      exact S.sub_mem (Submodule.subset_span ⟨r + m, u₀, rfl⟩)
        (Submodule.subset_span ⟨m, u₀, rfl⟩)
    | add d₁ d₂ hd₁ hd₂ =>
      rw [_root_.map_add, lie_add, ← sub_add_sub_comm]
      exact S.add_mem hd₁ hd₂

/-- **Section 3, line 190**: $\dim_K (V / W) = \dim_K (V_\alpha)$. -/
theorem finrank_shiftAugQuotient_eq_weightSpace [Nontrivial B] (α : Fin n → K)
    (hdir : DirectSum.IsInternal
      (fun m : Fin n → ℤ ↦
        LieModule.weightSpace V (loopCartanWeight K n B (α + fun i ↦ (m i : K))))) :
    Module.finrank K (V ⧸ shiftAugSubmodule K n B V) =
      Module.finrank K (LieModule.weightSpace V (loopCartanWeight K n B α)) :=
  (shiftAugQuotEquivWeightSpace (V := V) α hdir).symm.finrank_eq

end ShiftAugSpanAndDim

end Papers.arxiv_2105_03722
