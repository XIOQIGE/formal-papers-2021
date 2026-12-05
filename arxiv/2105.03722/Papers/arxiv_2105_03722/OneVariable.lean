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

public import Papers.arxiv_2105_03722.TwistedAugTensor
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Algebra.Lie.Weights.Eigenvector
import TauCeti.LinearAlgebra.TensorProduct.Separation

/-!
# One-Variable Witt Classification (Section 4)

This module formalizes Propositions 2.2–2.3 and Lemma 2.5 (lines 405–471) of Chakraborty and
Eswara Rao (`arXiv:2105.03722v1`), proving that Theorem 2.1 holds in the one-variable case
$A = K[t^{\pm 1}]$ (`n = 1`):

* **Proposition 2.2** (``, `proposition_2_2`):
  $V \simeq \overline{V}^\alpha \otimes A$ as $(A \rtimes \mathrm{Der}_K(A))$-modules and
  $\overline{V}^\alpha$ is a finite-dimensional irreducible $T'$-module.
* **Lemma 2.5** (``, `lemma_2_5_part1`, `lemma_2_5_part2`): the bracket identity
  for $(t - 1)^k d_i$ and polynomial conjugation with $(1 - t^{-1}) d_0$ and $(t - 1)^{k+1} d_{-1}$.
* **Proposition 2.3** (``, `proposition_2_3_part1`, `proposition_2_3_part2`):
  $\mathfrak{m}^2 d \cdot \overline{V}^\alpha = 0$, the canonical isomorphism
  $\mathfrak{m} d / \mathfrak{m}^2 d \simeq_K K$ sending $I(r) \mapsto r$, scalar action
  on $\overline{V}^\alpha$, and explicit isomorphism onto $F^\alpha(L(c))$.
-/

public section

namespace Papers.arxiv_2105_03722

open Derivation
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

section Proposition22Section

variable {K : Type*} {V : Type*}
  [Field K] [AddCommGroup V] [Module K V]
  [Module (AddMonoidAlgebra K (Fin 1 → ℤ)) V]
  [LieRingModule (wittSemiDirect K 1) V] [LieModule K (wittSemiDirect K 1) V]

private noncomputable def oneVarPhiLin
    (α : Fin 1 → K)
    (hdir : DirectSum.IsInternal (fun m : Fin 1 → ℤ ↦
      LieModule.weightSpace V (wittCartanWeight K 1 (α + fun i ↦ (m i : K))))) :
    V →ₗ[K] TwistedAugTensor K (AugQuotient K 1 V) (α 0) :=
  let W : (Fin 1 → ℤ) → Submodule K V := fun m ↦
    (LieModule.weightSpace V (wittCartanWeight K 1 (α + fun i ↦ (m i : K)))).toSubmodule
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap W) hdir
  (DirectSum.toModule K (Fin 1 → ℤ) (TwistedAugTensor K (AugQuotient K 1 V) (α 0))
    (fun m ↦
      { toFun := fun (u : W m) ↦
          TwistedAugTensor.tmul (Submodule.Quotient.mk (u : V))
            (AddMonoidAlgebra.single m 1)
        map_add' := fun u₁ u₂ ↦ by
          simp only [Submodule.coe_add, Submodule.Quotient.mk_add,
            TwistedAugTensor.tmul_add_left]
        map_smul' := fun c u ↦ by
          simp only [SetLike.val_smul, Submodule.Quotient.mk_smul,
            RingHom.id_apply, TwistedAugTensor.tmul_smul_left] })) ∘ₗ e.symm.toLinearMap

private theorem oneVarPhiLin_of
    (α : Fin 1 → K)
    (hdir : DirectSum.IsInternal (fun m : Fin 1 → ℤ ↦
      LieModule.weightSpace V (wittCartanWeight K 1 (α + fun i ↦ (m i : K)))))
    (m : Fin 1 → ℤ)
    (u : LieModule.weightSpace V (wittCartanWeight K 1 (α + fun i ↦ (m i : K)))) :
    oneVarPhiLin α hdir (u : V) =
      TwistedAugTensor.tmul (Submodule.Quotient.mk (u : V)) (AddMonoidAlgebra.single m 1) := by
  let W : (Fin 1 → ℤ) → Submodule K V := fun m ↦
    (LieModule.weightSpace V (wittCartanWeight K 1 (α + fun i ↦ (m i : K)))).toSubmodule
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap W) hdir
  have hsymm : e.symm (u : V) = DirectSum.of (fun i ↦ W i) m u :=
    e.symm_apply_eq.mpr (DirectSum.coeLinearMap_of W m u).symm
  dsimp only [oneVarPhiLin]
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hsymm, ← DirectSum.lof_eq_of (R := K)]
  erw [DirectSum.toModule_lof]
  rfl

variable [IsScalarTower K (AddMonoidAlgebra K (Fin 1 → ℤ)) V]
  [IsAssociativeWittSemiDirectModule K 1 V]

private theorem oneVarPhiLin_lie_wittMonomial
    (α : Fin 1 → K)
    (hdir : DirectSum.IsInternal (fun m : Fin 1 → ℤ ↦
      LieModule.weightSpace V (wittCartanWeight K 1 (α + fun i ↦ (m i : K)))))
    (m r : Fin 1 → ℤ)
    (u : LieModule.weightSpace V (wittCartanWeight K 1 (α + fun i ↦ (m i : K)))) :
    let _ := instLieRingModuleAugQuotient (K := K) (n := 1) (V := V)
    have _ := instLieModuleAugQuotient (K := K) (n := 1) (V := V)
    oneVarPhiLin α hdir ⁅wittMonomial (K := K) r, (u : V)⁆ =
      ⁅wittMonomial (K := K) r, oneVarPhiLin α hdir (u : V)⁆ := by
  intro _ _
  have hm_shift : ⁅wittMonomial (K := K) r, (u : V)⁆ ∈
      LieModule.weightSpace V (wittCartanWeight K 1 (α + fun i ↦ ((m + r) i : K))) := by
    have h1 := lie_wittMonomial_mem_weightSpace u.2 r
    have hext : (α + fun i ↦ (m i : K)) + (fun i ↦ (r i : K)) =
        α + fun i ↦ ((m + r) i : K) := by
      ext i; simp [add_assoc]
    rwa [hext] at h1
  let u_shift : LieModule.weightSpace V (wittCartanWeight K 1 (α + fun i ↦ ((m + r) i : K))) :=
    ⟨⁅wittMonomial (K := K) r, (u : V)⁆, hm_shift⟩
  have hu_coe : ⁅wittMonomial (K := K) r, (u : V)⁆ = (u_shift : V) := rfl
  rw [hu_coe, oneVarPhiLin_of α hdir (m + r) u_shift, oneVarPhiLin_of α hdir m u]
  have hcoe : (u_shift : V) = ⁅wittMonomial (K := K) r, (u : V)⁆ := rfl
  rw [hcoe]
  conv_rhs =>
    rw [wittMonomial_def, IsAssociativeWittSemiDirectModule.wittInl_lie,
      TwistedAugTensor.smul_laurent_tmul, AddMonoidAlgebra.single_mul_single, one_mul,
      add_comm r m]
  have hq_eq : (Submodule.Quotient.mk ⁅wittMonomial (K := K) r, (u : V)⁆ :
        AugQuotient K 1 V) = Submodule.Quotient.mk (u : V) := by
    rw [Submodule.Quotient.eq, lie_wittMonomial_eq_smul,
      show AddMonoidAlgebra.single r (1 : K) • (u : V) - (u : V) =
          (AddMonoidAlgebra.single r (1 : K) - 1) • (u : V) by rw [sub_smul, one_smul]]
    exact single_sub_one_smul_mem_augActionSubmodule (K := K) (V := V) r (u : V)
  rw [hq_eq]

private theorem oneVarPhiLin_lie_wittBasisDeriv
    (α : Fin 1 → K)
    (hdir : DirectSum.IsInternal (fun m : Fin 1 → ℤ ↦
      LieModule.weightSpace V (wittCartanWeight K 1 (α + fun i ↦ (m i : K)))))
    (m : Fin 1 → ℤ) (r₀ : ℤ)
    (u : LieModule.weightSpace V (wittCartanWeight K 1 (α + fun i ↦ (m i : K)))) :
    let _ := instLieRingModuleAugQuotient (K := K) (n := 1) (V := V)
    have _ := instLieModuleAugQuotient (K := K) (n := 1) (V := V)
    oneVarPhiLin α hdir ⁅wittSemiDirectBasisDeriv (K := K) (n := 1) 0 (fun _ ↦ r₀), (u : V)⁆ =
      ⁅wittSemiDirectBasisDeriv (K := K) (n := 1) 0 (fun _ ↦ r₀),
        oneVarPhiLin α hdir (u : V)⁆ := by
  intro _ _
  have hbd : wittSemiDirectBasisDeriv (K := K) (n := 1) 0 (fun _ ↦ r₀) =
      wittSemiDirectDeriv (Pi.single 0 (1 : K)) (fun _ ↦ r₀) := by
    rw [wittSemiDirectBasisDeriv_def, wittBasisDeriv_def, wittSemiDirectDeriv_def]
  let rFun : Fin 1 → ℤ := fun _ ↦ r₀
  have hmem_s : ⁅wittSemiDirectBasisDeriv (K := K) (n := 1) 0 rFun, (u : V)⁆ ∈
      LieModule.weightSpace V (wittCartanWeight K 1 (α + fun i ↦ ((m + rFun) i : K))) := by
    have h1 := lie_wittSemiDirectDeriv_mem_weightSpace u.2 (Pi.single 0 (1 : K)) rFun
    have hext : (α + fun i ↦ (m i : K)) + (fun i ↦ (rFun i : K)) =
        α + fun i ↦ ((m + rFun) i : K) := by
      ext i; simp [add_assoc]
    rw [hext] at h1
    rwa [hbd]
  let u_shift :
      LieModule.weightSpace V (wittCartanWeight K 1 (α + fun i ↦ ((m + rFun) i : K))) :=
    ⟨⁅wittSemiDirectBasisDeriv (K := K) (n := 1) 0 rFun, (u : V)⁆, hmem_s⟩
  have hu_coe :
      ⁅wittSemiDirectBasisDeriv (K := K) (n := 1) 0 rFun, (u : V)⁆ = (u_shift : V) := rfl
  change oneVarPhiLin α hdir ⁅wittSemiDirectBasisDeriv (K := K) (n := 1) 0 rFun, (u : V)⁆ =
    ⁅wittSemiDirectBasisDeriv (K := K) (n := 1) 0 rFun, oneVarPhiLin α hdir (u : V)⁆
  rw [hu_coe, oneVarPhiLin_of α hdir (m + rFun) u_shift, oneVarPhiLin_of α hdir m u]
  have hu_coe' : (u_shift : V) =
      ⁅wittSemiDirectBasisDeriv (K := K) (n := 1) 0 rFun, (u : V)⁆ := rfl
  have hm_eq : m = fun _ : Fin 1 ↦ m 0 := by ext i; fin_cases i; rfl
  have hsing : AddMonoidAlgebra.single m (1 : K) =
      AddMonoidAlgebra.single (fun _ : Fin 1 ↦ m 0) (1 : K) :=
    congrArg (fun k ↦ AddMonoidAlgebra.single k (1 : K)) hm_eq
  have hmr_eq : m + rFun = fun _ : Fin 1 ↦ r₀ + m 0 := by
    ext i; fin_cases i; simp [rFun, add_comm]
  rw [hu_coe', hmr_eq, hsing]
  rw [TwistedAugTensor.wittDerivOne_lie_tmul]
  have hw0 :
      ⁅wittSemiDirectBasisDeriv (K := K) (n := 1) 0 (0 : Fin 1 → ℤ), (u : V)⁆ =
        ((m 0 : K) + α 0) • (u : V) := by
    have hu_wt := (LieModule.mem_weightSpace _ (u : V)).mp u.2
      ⟨wittSemiDirectBasisDeriv (n := 1) 0 0,
        wittSemiDirectBasisDeriv_zero_mem_wittSemiDirectCartan (n := 1) 0⟩
    rw [LieSubalgebra.coe_bracket_of_module,
      wittCartanWeight_apply_wittSemiDirectBasisDeriv_zero] at hu_wt
    rw [hu_wt]
    congr 1
    simp [add_comm]
  have hdecomp_d :
      wittSemiDirectBasisDeriv (K := K) (n := 1) 0 (fun _ ↦ r₀) =
        wittInr (wittAugDerivOne K r₀) +
          wittSemiDirectBasisDeriv (K := K) (n := 1) 0 0 := by
    rw [wittSemiDirectBasisDeriv_def, wittSemiDirectBasisDeriv_def,
      ← wittDerivOne_def, show (0 : Fin 1 → ℤ) = fun _ ↦ 0 from rfl,
      ← wittDerivOne_def, wittAugDerivOne_eq_sub, wittInr_sub]
    abel
  rw [hdecomp_d, add_lie, hw0, Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul,
    ← lie_mk_augQuotient ⟨wittAugDerivOne K r₀,
      wittAugDerivOne_mem_augIdealDerivSubalgebra K r₀⟩ (u : V),
    TwistedAugTensor.tmul_add_left, TwistedAugTensor.tmul_smul_left]

private theorem oneVarPhiLin_lie
    (α : Fin 1 → K)
    (hdir : DirectSum.IsInternal (fun m : Fin 1 → ℤ ↦
      LieModule.weightSpace V (wittCartanWeight K 1 (α + fun i ↦ (m i : K)))))
    (X : wittSemiDirect K 1) (v : V) :
    let _ := instLieRingModuleAugQuotient (K := K) (n := 1) (V := V)
    have _ := instLieModuleAugQuotient (K := K) (n := 1) (V := V)
    oneVarPhiLin α hdir ⁅X, v⁆ = ⁅X, oneVarPhiLin α hdir v⁆ := by
  intro _ _
  let W : (Fin 1 → ℤ) → Submodule K V := fun m ↦
    (LieModule.weightSpace V (wittCartanWeight K 1 (α + fun i ↦ (m i : K)))).toSubmodule
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap W) hdir
  have hv_eq : v = e (e.symm v) := (e.apply_symm_apply v).symm
  generalize e.symm v = d at hv_eq
  rw [hv_eq]
  clear hv_eq
  induction d using DirectSum.induction_on with
  | zero => simp
  | of m u =>
    have hcoe_of : e (DirectSum.of (fun i ↦ W i) m u) = (u : V) :=
      DirectSum.coeLinearMap_of W m u
    rw [hcoe_of]
    have hX : X = wittInl X.left + wittInr X.right := by
      ext <;> simp [wittInl_left, wittInl_right, wittInr_left, wittInr_right]
    rw [hX, add_lie, add_lie, _root_.map_add]
    congr 1
    · induction X.left using AddMonoidAlgebra.induction_linear with
      | zero => rw [wittInl_zero, zero_lie, _root_.map_zero, zero_lie]
      | add a₁ a₂ ha₁ ha₂ => rw [wittInl_add, add_lie, add_lie, _root_.map_add, ha₁, ha₂]
      | single r c =>
        rw [show AddMonoidAlgebra.single r c = c • AddMonoidAlgebra.single r (1 : K) by
          rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one], wittInl_smul,
          ← wittMonomial_def, smul_lie, smul_lie, _root_.map_smul]
        congr 1
        exact oneVarPhiLin_lie_wittMonomial α hdir m r u
    · rw [eq_sum_smul_wittBasisDeriv_zero X.right, Fin.sum_univ_one]
      have hp1 : (-Pi.single (0 : Fin 1) (1 : ℤ)) = fun _ ↦ (-1 : ℤ) := by
        ext i; fin_cases i; simp
      have hp2 : (Pi.single (0 : Fin 1) (1 : ℤ)) = fun _ ↦ (1 : ℤ) := by
        ext i; fin_cases i; simp
      rw [hp1, hp2]
      generalize (AddMonoidAlgebra.single (fun _ : Fin 1 ↦ (-1 : ℤ)) (1 : K) *
        X.right (AddMonoidAlgebra.single (fun _ : Fin 1 ↦ (1 : ℤ)) 1)) = g
      induction g using AddMonoidAlgebra.induction_linear with
      | zero => rw [zero_smul, wittInr_zero, zero_lie, _root_.map_zero, zero_lie]
      | add f₁ f₂ hf₁ hf₂ =>
        rw [add_smul, wittInr_add, add_lie, add_lie, _root_.map_add, hf₁, hf₂]
      | single r c =>
        have hr_eq : r = fun _ : Fin 1 ↦ r 0 := by ext i; fin_cases i; rfl
        rw [hr_eq, show AddMonoidAlgebra.single (fun _ : Fin 1 ↦ r 0) c =
            c • AddMonoidAlgebra.single (fun _ : Fin 1 ↦ r 0) (1 : K) by
          rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one], smul_assoc,
          single_smul_wittBasisDeriv, add_zero, one_smul, wittInr_smul,
          ← wittSemiDirectBasisDeriv_def, smul_lie, smul_lie, _root_.map_smul]
        congr 1
        exact oneVarPhiLin_lie_wittBasisDeriv α hdir m (r 0) u
  | add d₁ d₂ hd₁ hd₂ =>
    simp only [_root_.map_add, lie_add, hd₁, hd₂]

/-- **Proposition 2.2** (`` of `arXiv:2105.03722v1`, explicit weight-decomposition
form): $V \simeq \overline{V}^\alpha \otimes A$ as $(A \rtimes \mathrm{Der}_K(A))$-modules
via $\phi(v_m) = \overline{v_m} \otimes t^m$ ($v_m \in V_{\alpha + m}$), and
$\overline{V}^\alpha$ is a finite-dimensional irreducible $T'$-module. -/
theorem proposition_2_2_of_isInternal
    [LieModule.IsIrreducible K (wittSemiDirect K 1) V]
    (α : Fin 1 → K)
    (hdir : DirectSum.IsInternal (fun m : Fin 1 → ℤ ↦
      LieModule.weightSpace V (wittCartanWeight K 1 (α + fun i ↦ (m i : K)))))
    (hfin : FiniteDimensional K (LieModule.weightSpace V (wittCartanWeight K 1 α))) :
    let _ := instLieRingModuleAugQuotient (K := K) (n := 1) (V := V)
    have _ := instLieModuleAugQuotient (K := K) (n := 1) (V := V)
    Nonempty (V ≃ₗ⁅K, wittSemiDirect K 1⁆ TwistedAugTensor K (AugQuotient K 1 V) (α 0)) ∧
      FiniteDimensional K (AugQuotient K 1 V) ∧
      LieModule.IsIrreducible K (augIdealDerivSubalgebra K 1 1 le_rfl) (AugQuotient K 1 V) := by
  let _ := instLieRingModuleAugQuotient (K := K) (n := 1) (V := V)
  have _ := instLieModuleAugQuotient (K := K) (n := 1) (V := V)
  have _ : Nontrivial V := LieModule.nontrivial_of_isIrreducible K (wittSemiDirect K 1) V
  let W : (Fin 1 → ℤ) → Submodule K V := fun m ↦
    (LieModule.weightSpace V (wittCartanWeight K 1 (α + fun i ↦ (m i : K)))).toSubmodule
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap W) hdir
  let φLin := oneVarPhiLin α hdir
  have hφ_of : ∀ (m : Fin 1 → ℤ) (u : W m),
      φLin (u : V) = TwistedAugTensor.tmul (Submodule.Quotient.mk (u : V))
        (AddMonoidAlgebra.single m 1) := fun m u ↦ oneVarPhiLin_of α hdir m u
  let φ : V →ₗ⁅K, wittSemiDirect K 1⁆ TwistedAugTensor K (AugQuotient K 1 V) (α 0) :=
    { φLin with map_lie' := fun {X v} ↦ oneVarPhiLin_lie α hdir X v }
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨t⟩
    induction t using TensorProduct.inductionOn with
    | tmul q f =>
      obtain ⟨v₀, hv₀⟩ := (augQuotEquivWeightSpace α hdir).surjective q
      rw [← hv₀, augQuotEquivWeightSpace_apply]
      induction f using AddMonoidAlgebra.induction_linear with
      | zero => exact ⟨0, TwistedAugTensor.ext (by simp)⟩
      | add f₁ f₂ hf₁ hf₂ =>
        rcases hf₁ with ⟨x₁, hx₁⟩
        rcases hf₂ with ⟨x₂, hx₂⟩
        refine ⟨x₁ + x₂, ?_⟩
        rw [_root_.map_add, hx₁, hx₂]
        ext; exact (TensorProduct.tmul_add _ _ _).symm
      | single m c =>
        have hv_mem : c • ⁅wittMonomial (K := K) m, (v₀ : V)⁆ ∈ W m := by
          refine Submodule.smul_mem _ c ?_
          change ⁅wittMonomial (K := K) m, (v₀ : V)⁆ ∈
            LieModule.weightSpace V (wittCartanWeight K 1 (α + fun i ↦ (m i : K)))
          exact lie_wittMonomial_mem_weightSpace v₀.2 m
        refine ⟨c • ⁅wittMonomial (K := K) m, (v₀ : V)⁆, ?_⟩
        change φLin (c • ⁅wittMonomial (K := K) m, (v₀ : V)⁆) = _
        rw [hφ_of m ⟨_, hv_mem⟩, Submodule.Quotient.mk_smul]
        have hq : (Submodule.Quotient.mk ⁅wittMonomial (K := K) m, (v₀ : V)⁆ :
            AugQuotient K 1 V) = Submodule.Quotient.mk (v₀ : V) := by
          rw [Submodule.Quotient.eq, lie_wittMonomial_eq_smul,
            show AddMonoidAlgebra.single m (1 : K) • (v₀ : V) - (v₀ : V) =
                (AddMonoidAlgebra.single m (1 : K) - 1) • (v₀ : V) by rw [sub_smul, one_smul]]
          exact single_sub_one_smul_mem_augActionSubmodule (K := K) (V := V) m (v₀ : V)
        rw [hq, TwistedAugTensor.tmul_smul_left, ← TwistedAugTensor.tmul_smul_right,
          AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
        exact TwistedAugTensor.ext (TwistedAugTensor.toTensor_tmul _ _)
    | add x₁ x₂ hx₁ hx₂ =>
      rcases hx₁ with ⟨v₁, hv₁⟩
      rcases hx₂ with ⟨v₂, hv₂⟩
      refine ⟨v₁ + v₂, ?_⟩
      rw [_root_.map_add, hv₁, hv₂]
      rfl
  have hv0_ne : ∃ v₀ : LieModule.weightSpace V (wittCartanWeight K 1 α), (v₀ : V) ≠ 0 := by
    obtain ⟨w, hw⟩ := exists_ne (0 : V)
    have hd_ne : e.symm w ≠ 0 := fun h ↦ hw (by
      have h' := congrArg e h; rwa [e.apply_symm_apply] at h')
    obtain ⟨m₀, hm₀⟩ : ∃ m₀, e.symm w m₀ ≠ 0 := by
      by_contra! h; exact hd_ne (DFinsupp.ext h)
    refine ⟨(wittWeightSpaceEquiv (K := K) (n := 1) (V := V) α m₀).symm (e.symm w m₀), ?_⟩
    intro h0
    have hsub : (wittWeightSpaceEquiv (K := K) (n := 1) (V := V) α m₀).symm (e.symm w m₀) = 0 :=
      Subtype.ext h0
    have h' := congrArg (fun x ↦ (wittWeightSpaceEquiv (K := K) (n := 1) (V := V) α m₀ x : V))
      hsub
    rw [LinearEquiv.apply_symm_apply, _root_.map_zero, ZeroMemClass.coe_zero] at h'
    exact hm₀ (Subtype.ext h')
  have hφ_ne_zero : φ ≠ 0 := by
    obtain ⟨v₀, hv₀⟩ := hv0_ne
    intro h0
    have hfv : φ (v₀ : V) = 0 := by rw [h0]; rfl
    have h0_eq : α + (fun i : Fin 1 ↦ ((0 : Fin 1 → ℤ) i : K)) = α := by ext; simp
    have hv₀W : (v₀ : V) ∈ W 0 := by
      change (v₀ : V) ∈ LieModule.weightSpace V
        (wittCartanWeight K 1 (α + fun i ↦ ((0 : Fin 1 → ℤ) i : K)))
      rw [h0_eq]; exact v₀.2
    have hval : φ (v₀ : V) =
        TwistedAugTensor.tmul (Submodule.Quotient.mk (v₀ : V))
          (AddMonoidAlgebra.single 0 (1 : K)) := hφ_of 0 ⟨(v₀ : V), hv₀W⟩
    rw [hval] at hfv
    have hten : (Submodule.Quotient.mk (v₀ : V) : AugQuotient K 1 V) ⊗ₜ[K]
        (AddMonoidAlgebra.single (0 : Fin 1 → ℤ) (1 : K)) = 0 := by
      have h := congrArg TwistedAugTensor.toTensor hfv
      simpa using h
    have hq_ne : (Submodule.Quotient.mk (v₀ : V) : AugQuotient K 1 V) ≠ 0 := by
      rw [← augQuotEquivWeightSpace_apply α hdir v₀]
      intro hq0
      exact hv₀ (congrArg Subtype.val ((augQuotEquivWeightSpace α hdir).injective
        (hq0.trans (_root_.map_zero _).symm)))
    have hs_ne : AddMonoidAlgebra.single (0 : Fin 1 → ℤ) (1 : K) ≠ 0 := fun h ↦ by
      have h0 := congrArg (AddMonoidAlgebra.evalOneAlgHom K 1) h
      rw [AddMonoidAlgebra.evalOneAlgHom_single, _root_.map_zero] at h0
      exact one_ne_zero h0
    exact TauCeti.tmul_ne_zero hq_ne hs_ne hten
  have hφ_inj : Function.Injective φ := by
    have hker_ne_top : LieModuleHom.ker φ ≠ ⊤ := fun htop ↦ hφ_ne_zero
      (LieModuleHom.ext fun v ↦ LieModuleHom.mem_ker.mp (htop ▸ LieSubmodule.mem_top v))
    have hker_bot : LieModuleHom.ker φ = ⊥ :=
      (IsSimpleOrder.eq_bot_or_eq_top (LieModuleHom.ker φ)).resolve_right hker_ne_top
    intro x y hxy
    have hsub : x - y ∈ LieModuleHom.ker φ := by
      change φ (x - y) = 0
      rw [_root_.map_sub, hxy, sub_self]
    rw [hker_bot, LieSubmodule.mem_bot] at hsub
    exact sub_eq_zero.mp hsub
  refine ⟨⟨{ LinearEquiv.ofBijective φ.toLinearMap ⟨hφ_inj, hφ_surj⟩ with
    map_lie' := fun {X v} ↦ φ.map_lie X v }⟩, ?_, ?_⟩
  · exact (augQuotEquivWeightSpace α hdir).finiteDimensional
  · exact isIrreducible_augQuotient α hdir

/-- **Proposition 2.2** (`` of `arXiv:2105.03722v1`): any irreducible associative
weight module $V$ over $K[t^{\pm 1}] \rtimes \mathrm{Der}_K(K[t^{\pm 1}])$ with
finite-dimensional weight spaces satisfies $V \simeq \overline{V}^\alpha \otimes A$ and
$\overline{V}^\alpha$ is a finite-dimensional irreducible $T'$-module. -/
theorem proposition_2_2 [CharZero K]
    [LieModule.IsIrreducible K (wittSemiDirect K 1) V]
    (hwt : ∃ χ : Module.Dual K (wittSemiDirectCartan K 1), Nontrivial (LieModule.weightSpace V χ))
    (hfin : ∀ χ : Module.Dual K (wittSemiDirectCartan K 1),
      FiniteDimensional K (LieModule.weightSpace V χ)) :
    let _ := instLieRingModuleAugQuotient (K := K) (n := 1) (V := V)
    have _ := instLieModuleAugQuotient (K := K) (n := 1) (V := V)
    ∃ α : Fin 1 → K,
      Nonempty (V ≃ₗ⁅K, wittSemiDirect K 1⁆ TwistedAugTensor K (AugQuotient K 1 V) (α 0)) ∧
      FiniteDimensional K (AugQuotient K 1 V) ∧
      LieModule.IsIrreducible K (augIdealDerivSubalgebra K 1 1 le_rfl) (AugQuotient K 1 V) := by
  classical
  let _ := instLieRingModuleAugQuotient (K := K) (n := 1) (V := V)
  have _ := instLieModuleAugQuotient (K := K) (n := 1) (V := V)
  have _ : Nontrivial V := LieModule.nontrivial_of_isIrreducible K (wittSemiDirect K 1) V
  let W : Module.Dual K (wittSemiDirectCartan K 1) → Submodule K V := fun lam ↦
    (LieModule.weightSpace V lam).toSubmodule
  have hind : iSupIndep W := by
    have hfin_set : ∀ (S : Finset (Module.Dual K (wittSemiDirectCartan K 1)))
        (lam : Module.Dual K (wittSemiDirectCartan K 1)), lam ∉ S →
        ∀ v : V, v ∈ W lam → v ∈ ⨆ μ ∈ S, W μ → v = 0 := by
      intro S
      induction S using Finset.cons_induction with
      | empty => intro lam _ v _ hvS; simpa using hvS
      | cons μ S hμS ih =>
        intro lam hlam v hvlam hvS
        have hμ_ne : μ ≠ lam := fun h ↦ hlam (by simp [h])
        obtain ⟨x, hx⟩ : ∃ x : wittSemiDirectCartan K 1, μ x ≠ lam x := by
          by_contra! h; exact hμ_ne (LinearMap.ext h)
        have hsplit : ⨆ ν ∈ Finset.cons μ S hμS, W ν = W μ ⊔ ⨆ ν ∈ S, W ν := by
          simp [iSup_or, iSup_sup_eq]
        rw [hsplit, Submodule.mem_sup] at hvS
        obtain ⟨w, hw, u, hu, rfl⟩ := hvS
        have hact_w : ⁅x, w⁆ - μ x • w = 0 := by
          have hxw := (LieModule.mem_weightSpace μ w).mp hw x; rw [hxw, sub_self]
        have hact_u : ⁅x, u⁆ - μ x • u ∈ ⨆ ν ∈ S, W ν := by
          have hinv : ∀ z ∈ ⨆ ν ∈ S, W ν, ⁅x, z⁆ ∈ ⨆ ν ∈ S, W ν := by
            intro z hz
            induction hz using Submodule.iSup_induction' with
            | mem ν z₁ hν =>
              induction hν using Submodule.iSup_induction' with
              | mem hνS z' hz' =>
                have hxz' : ⁅x, z'⁆ = ν x • z' := (LieModule.mem_weightSpace ν z').mp hz' x
                refine Submodule.mem_iSup_of_mem ν (Submodule.mem_iSup_of_mem hνS ?_)
                rw [hxz']; exact (W ν).smul_mem (ν x) hz'
              | zero => simp
              | add a b _ _ ha hb => rw [lie_add]; exact Submodule.add_mem _ ha hb
            | zero => simp
            | add a b _ _ ha hb => rw [lie_add]; exact Submodule.add_mem _ ha hb
          exact Submodule.sub_mem _ (hinv u hu) (Submodule.smul_mem _ (μ x) hu)
        have hact_lhs : ⁅x, w + u⁆ - μ x • (w + u) = (lam x - μ x) • (w + u) := by
          have hxl := (LieModule.mem_weightSpace lam (w + u)).mp hvlam x; rw [hxl, ← sub_smul]
        have hact_rhs : ⁅x, w + u⁆ - μ x • (w + u) = ⁅x, u⁆ - μ x • u := by
          rw [lie_add, smul_add]
          calc (⁅x, w⁆ + ⁅x, u⁆) - (μ x • w + μ x • u)
              = (⁅x, w⁆ - μ x • w) + (⁅x, u⁆ - μ x • u) := by abel
            _ = ⁅x, u⁆ - μ x • u := by rw [hact_w, zero_add]
        have hsmul_mem : (lam x - μ x) • (w + u) ∈ ⨆ ν ∈ S, W ν := by
          rw [← hact_lhs, hact_rhs]; exact hact_u
        have hzero : (lam x - μ x) • (w + u) = 0 :=
          ih lam (fun h ↦ hlam (Finset.mem_cons_of_mem h)) ((lam x - μ x) • (w + u))
            ((W lam).smul_mem _ hvlam) hsmul_mem
        exact (smul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr (Ne.symm hx))
    rw [iSupIndep_def]
    intro lam
    rw [Submodule.disjoint_def]
    intro v hvlam hvrest
    have hrest_eq : (⨆ (μ : Module.Dual K (wittSemiDirectCartan K 1)) (_ : μ ≠ lam), W μ) =
        ⨆ (S : {S : Finset (Module.Dual K (wittSemiDirectCartan K 1)) // lam ∉ S}),
          ⨆ μ ∈ S.1, W μ := by
      apply le_antisymm
      · refine iSup₂_le fun μ hμ ↦ ?_
        refine le_iSup_of_le ⟨{μ}, by simp [Ne.symm hμ]⟩ ?_
        exact le_iSup₂_of_le μ (by simp) le_rfl
      · refine iSup_le fun S ↦ iSup₂_le fun μ hμS ↦ ?_
        exact le_iSup₂_of_le μ (fun h ↦ S.2 (h ▸ hμS)) le_rfl
    rw [hrest_eq] at hvrest
    have hdir_fin : Directed (· ≤ ·)
        (fun S : {S : Finset (Module.Dual K (wittSemiDirectCartan K 1)) // lam ∉ S} ↦
          ⨆ μ ∈ S.1, W μ) := by
      intro S₁ S₂
      refine ⟨⟨S₁.1 ∪ S₂.1, by simp [S₁.2, S₂.2]⟩, ?_, ?_⟩
      · exact iSup₂_le fun μ hμ ↦ le_iSup₂_of_le μ (Finset.mem_union_left _ hμ) le_rfl
      · exact iSup₂_le fun μ hμ ↦ le_iSup₂_of_le μ (Finset.mem_union_right _ hμ) le_rfl
    have : Nonempty {S : Finset (Module.Dual K (wittSemiDirectCartan K 1)) // lam ∉ S} :=
      ⟨⟨∅, Finset.notMem_empty lam⟩⟩
    obtain ⟨S, hvS⟩ := (Submodule.mem_iSup_of_directed _ hdir_fin).mp hvrest
    exact hfin_set S.1 lam S.2 v hvlam hvS
  have had_mon : ∀ (r : Fin 1 → ℤ) (x : wittSemiDirectCartan K 1),
      ⁅(x : wittSemiDirect K 1), wittMonomial (K := K) r⁆ =
        (wittCartanWeight K 1 (fun j ↦ (r j : K)) x - wittCartanWeight K 1 0 x) •
          wittMonomial (K := K) r := by
    intro r x
    obtain ⟨c, w, hcw⟩ := mem_wittSemiDirectCartan_iff.mp x.2
    have hx : x = ⟨c • wittMonomial 0 + wittSemiDirectDeriv w 0, hcw ▸ x.2⟩ :=
      Subtype.ext hcw.symm
    have hz : ⁅wittMonomial (K := K) (0 : Fin 1 → ℤ), wittMonomial (K := K) r⁆ = 0 := by
      rw [wittMonomial_def, wittMonomial_def, lie_wittInl]
    rw [hx, wittCartanWeight_apply_mk, wittCartanWeight_apply_mk, dotProduct_zero, add_zero,
      add_sub_cancel_left, add_lie, smul_lie, hz, smul_zero, zero_add,
      lie_wittSemiDirectDeriv_wittMonomial, zero_add]
  have had_der : ∀ (i : Fin 1) (r : Fin 1 → ℤ) (x : wittSemiDirectCartan K 1),
      ⁅(x : wittSemiDirect K 1), wittSemiDirectBasisDeriv (K := K) i r⁆ =
        (wittCartanWeight K 1 (fun j ↦ (r j : K)) x - wittCartanWeight K 1 0 x) •
          wittSemiDirectBasisDeriv (K := K) i r := by
    intro i r x
    obtain ⟨c, w, hcw⟩ := mem_wittSemiDirectCartan_iff.mp x.2
    have hx : x = ⟨c • wittMonomial 0 + wittSemiDirectDeriv w 0, hcw ▸ x.2⟩ :=
      Subtype.ext hcw.symm
    have hz : ⁅wittMonomial (K := K) (n := 1) 0, wittSemiDirectBasisDeriv (K := K) i r⁆ = 0 := by
      rw [← lie_skew, wittSemiDirectBasisDeriv_def, wittBasisDeriv_def, ← wittSemiDirectDeriv_def,
        lie_wittSemiDirectDeriv_wittMonomial]
      simp
    rw [hx, wittCartanWeight_apply_mk, wittCartanWeight_apply_mk, dotProduct_zero, add_zero,
      add_sub_cancel_left, add_lie, smul_lie, hz, smul_zero, zero_add,
      wittSemiDirectBasisDeriv_def, wittBasisDeriv_def, ← wittSemiDirectDeriv_def,
      lie_wittSemiDirectDeriv]
    have h0 : ((Pi.single i (1 : K)) ⬝ᵥ fun j ↦ ((0 : Fin 1 → ℤ) j : K)) = 0 := by simp
    rw [h0, zero_smul, sub_zero, zero_add, wittSemiDirectDeriv_smul_left]
  let N : LieSubmodule K (wittSemiDirect K 1) V :=
    { toSubmodule := ⨆ lam, W lam
      lie_mem := fun {X v} hv ↦ by
        induction hv using Submodule.iSup_induction' with
        | mem lam w hw =>
          let S := ⨆ lam, W lam
          have hmemS : ∀ (μ : Module.Dual K (wittSemiDirectCartan K 1)) {u : V},
              u ∈ LieModule.weightSpace V μ → u ∈ S := fun μ u hu ↦
            Submodule.mem_iSup_of_mem μ hu
          have hdecompX : X = wittInl X.left + wittInr X.right := by ext <;> simp
          rw [hdecompX, add_lie]
          refine Submodule.add_mem _ ?_ ?_
          · induction X.left using AddMonoidAlgebra.induction_linear with
            | zero => rw [wittInl_zero, zero_lie]; exact Submodule.zero_mem _
            | add a₁ a₂ ha₁ ha₂ => rw [wittInl_add, add_lie]; exact Submodule.add_mem _ ha₁ ha₂
            | single r c =>
              have hsc : AddMonoidAlgebra.single r c = c • AddMonoidAlgebra.single r (1 : K) := by
                rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
              rw [hsc, wittInl_smul, smul_lie, ← wittMonomial_def]
              exact Submodule.smul_mem _ c (hmemS
                ((wittCartanWeight K 1 (fun j ↦ (r j : K)) - wittCartanWeight K 1 0) + lam)
                (TauCeti.lie_mem_weightSpace_of_mem_weightSpace (had_mon r) hw))
          · rw [eq_sum_smul_wittBasisDeriv_zero X.right, Fin.sum_univ_one]
            generalize (AddMonoidAlgebra.single (-Pi.single 0 1 : Fin 1 → ℤ) (1 : K) *
              X.right (AddMonoidAlgebra.single (Pi.single 0 1 : Fin 1 → ℤ) 1)) = g
            induction g using AddMonoidAlgebra.induction_linear with
            | zero => rw [zero_smul, wittInr_zero, zero_lie]; exact Submodule.zero_mem _
            | add f₁ f₂ hf₁ hf₂ =>
              rw [add_smul, wittInr_add, add_lie]; exact Submodule.add_mem _ hf₁ hf₂
            | single r c =>
              have hsc : AddMonoidAlgebra.single r c = c • AddMonoidAlgebra.single r (1 : K) := by
                rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
              rw [hsc, smul_assoc, single_smul_wittBasisDeriv, add_zero, one_smul, wittInr_smul,
                smul_lie, ← wittSemiDirectBasisDeriv_def]
              exact Submodule.smul_mem _ c (hmemS
                ((wittCartanWeight K 1 (fun j ↦ (r j : K)) - wittCartanWeight K 1 0) + lam)
                (TauCeti.lie_mem_weightSpace_of_mem_weightSpace (had_der 0 r) hw))
        | zero => simp
        | add w₁ w₂ _ _ hw₁ hw₂ => rw [lie_add]; exact Submodule.add_mem _ hw₁ hw₂ }
  obtain ⟨χ, hχ⟩ := hwt
  obtain ⟨w₀, hw₀⟩ := exists_ne (0 : LieModule.weightSpace V χ)
  have hw₀N : (w₀ : V) ∈ N := Submodule.mem_iSup_of_mem χ w₀.2
  have hN_top : N = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top N).resolve_left fun hbot ↦
    Subtype.coe_ne_coe.mpr hw₀ (by rw [hbot] at hw₀N; exact hw₀N)
  have htop : ⨆ lam, W lam = ⊤ := congrArg LieSubmodule.toSubmodule hN_top
  have hinternal : DirectSum.IsInternal (fun lam : Module.Dual K (wittSemiDirectCartan K 1) ↦
      LieModule.weightSpace V lam) :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top W).mpr ⟨hind, htop⟩
  obtain ⟨α, hdir, _⟩ := exists_wittCartanWeight_isInternal_weightSpace (K := K) (n := 1)
    (V := V) hinternal
  have _ : FiniteDimensional K (LieModule.weightSpace V (wittCartanWeight K 1 α)) :=
    hfin (wittCartanWeight K 1 α)
  exact ⟨α, proposition_2_2_of_isInternal α hdir (hfin _)⟩

end Proposition22Section

section Lemma25AndProposition23

/-- **Lemma 2.5(1)** (`` of `arXiv:2105.03722v1`):
$[(t - 1)^k d_i, (t - 1)^l d_j] =
  (l - k + j - i) (t - 1)^{k + l} d_{i + j} + (l - k) (t - 1)^{k + l - 1} d_{i + j}$. -/
theorem lemma_2_5_part1 {K : Type*} [CommRing K] {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (i j : ℤ) :
    ⁅(AddMonoidAlgebra.single (fun _ : Fin 1 ↦ (1 : ℤ)) (1 : K) - 1) ^ k • wittDerivOne (K := K) i,
        (AddMonoidAlgebra.single (fun _ : Fin 1 ↦ (1 : ℤ)) (1 : K) - 1) ^ l •
          wittDerivOne (K := K) j⁆ =
      ((l - k + j - i : ℤ) : K) •
          ((AddMonoidAlgebra.single (fun _ : Fin 1 ↦ (1 : ℤ)) (1 : K) - 1) ^ (k + l) •
            wittDerivOne (K := K) (i + j)) +
        ((l - k : ℤ) : K) •
          ((AddMonoidAlgebra.single (fun _ : Fin 1 ↦ (1 : ℤ)) (1 : K) - 1) ^ (k + l - 1) •
            wittDerivOne (K := K) (i + j)) :=
  lie_pow_sub_one_smul_wittDerivOne (K := K) hk hl i j

/-- The element $(1 - t^{-1}) d_0 \in \mathfrak{m} d$. -/
noncomputable def oneMinusTInvDerivZero (K : Type*) [CommRing K] :
    Derivation K (AddMonoidAlgebra K (Fin 1 → ℤ)) (AddMonoidAlgebra K (Fin 1 → ℤ)) :=
  (1 - AddMonoidAlgebra.single (fun _ : Fin 1 ↦ (-1 : ℤ)) (1 : K)) • wittDerivOne 0

theorem oneMinusTInvDerivZero_eq_wittAugOneGen (K : Type*) [CommRing K] :
    oneMinusTInvDerivZero K = wittAugOneGen K := by
  rw [oneMinusTInvDerivZero, sub_smul, one_smul, single_smul_wittDerivOne, add_zero, one_smul,
    wittAugOneGen_def, sub_smul, one_smul, single_smul_wittDerivOne, one_smul]
  norm_num

theorem oneMinusTInvDerivZero_mem_augIdealDerivSubalgebra (K : Type*) [CommRing K] :
    oneMinusTInvDerivZero K ∈ augIdealDerivSubalgebra K 1 1 le_rfl := by
  rw [oneMinusTInvDerivZero_eq_wittAugOneGen]
  exact wittAugOneGen_mem_augIdealDerivSubalgebra K

/-- **Lemma 2.5(2)** (`` of `arXiv:2105.03722v1`): for any polynomial
$f(\lambda) \in K[\lambda]$, $k \in \mathbb{N}$, and $v \in M$,
$f((1 - t^{-1}) d_0 - k) \cdot (t - 1)^{k + 1} d_{-1} \cdot v =
  (t - 1)^{k + 1} d_{-1} \cdot f((1 - t^{-1}) d_0) \cdot v$. -/
theorem lemma_2_5_part2 {K : Type*} [CommRing K] {M : Type*} [AddCommGroup M] [Module K M]
    [LieRingModule (augIdealDerivSubalgebra K 1 1 le_rfl) M]
    [LieModule K (augIdealDerivSubalgebra K 1 1 le_rfl) M]
    (f : Polynomial K) (k : ℕ) (v : M) :
    Polynomial.aeval
        (LieModule.toEnd K (augIdealDerivSubalgebra K 1 1 le_rfl) M
          ⟨oneMinusTInvDerivZero K, oneMinusTInvDerivZero_mem_augIdealDerivSubalgebra K⟩ -
          algebraMap K (Module.End K M) (k : K))
        f
        ⁅(⟨wittAugOnePow K k, wittAugOnePow_mem_augIdealDerivSubalgebra K k⟩ :
          augIdealDerivSubalgebra K 1 1 le_rfl), v⁆ =
      ⁅(⟨wittAugOnePow K k, wittAugOnePow_mem_augIdealDerivSubalgebra K k⟩ :
          augIdealDerivSubalgebra K 1 1 le_rfl),
        Polynomial.aeval
          (LieModule.toEnd K (augIdealDerivSubalgebra K 1 1 le_rfl) M
            ⟨oneMinusTInvDerivZero K, oneMinusTInvDerivZero_mem_augIdealDerivSubalgebra K⟩)
          f v⁆ := by
  have hgen : (⟨oneMinusTInvDerivZero K, oneMinusTInvDerivZero_mem_augIdealDerivSubalgebra K⟩ :
        augIdealDerivSubalgebra K 1 1 le_rfl) =
      ⟨wittAugOneGen K, wittAugOneGen_mem_augIdealDerivSubalgebra K⟩ :=
    Subtype.ext (oneMinusTInvDerivZero_eq_wittAugOneGen K)
  rw [hgen]
  exact aeval_sub_lie_y_k f k v

/-- **Proposition 2.3(1)** (`` of `arXiv:2105.03722v1`):
$\mathfrak{m}^2 d \cdot \overline{V}^\alpha = 0$. -/
theorem proposition_2_3_part1 {K : Type*} {Q : Type*}
    [Field K] [CharZero K] [IsAlgClosed K] [AddCommGroup Q] [Module K Q] [FiniteDimensional K Q]
    [LieRingModule (augIdealDerivSubalgebra K 1 1 le_rfl) Q]
    [LieModule K (augIdealDerivSubalgebra K 1 1 le_rfl) Q]
    [LieModule.IsIrreducible K (augIdealDerivSubalgebra K 1 1 le_rfl) Q] :
    ∀ x ∈ augIdealDerivIdeal K 1 2 (by omega), ∀ q : Q, ⁅x, q⁆ = 0 :=
  forall_mem_augIdealDerivIdeal_two_lie_eq_zero

/-- The canonical $K$-linear equivalence $\phi : \mathfrak{m} d / \mathfrak{m}^2 d \simeq_K K$
sending $(t - 1) f(t) d \mapsto f(1)$ and $I(r) \mapsto r$ (Proposition 2.3(2), line 467). -/
noncomputable def oneVarAugQuotEquivScalar (K : Type*) [CommRing K] :
    (augIdealDerivSubalgebra K 1 1 le_rfl ⧸ augIdealDerivIdeal K 1 2 (by omega)) ≃ₗ[K] K :=
  (augIdealDerivQuotEquivMatrix K 1).toLinearEquiv.trans
    { toFun := fun M ↦ M 0 0
      invFun := fun c ↦ Matrix.of (fun _ _ ↦ c)
      left_inv := fun M ↦ by ext i j; fin_cases i; fin_cases j; rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

theorem oneVarAugQuotEquivScalar_lie {K : Type*} [CommRing K]
    (x y : augIdealDerivSubalgebra K 1 1 le_rfl ⧸ augIdealDerivIdeal K 1 2 (by omega)) :
    oneVarAugQuotEquivScalar K ⁅x, y⁆ = 0 := by
  change (augIdealDerivQuotEquivMatrix K 1 ⁅x, y⁆) 0 0 = 0
  rw [LieEquiv.map_lie]
  change (augIdealDerivQuotEquivMatrix K 1 x * augIdealDerivQuotEquivMatrix K 1 y -
      augIdealDerivQuotEquivMatrix K 1 y * augIdealDerivQuotEquivMatrix K 1 x) 0 0 = 0
  simp [Matrix.mul_apply, mul_comm, sub_self]

@[simp] theorem oneVarAugQuotEquivScalar_augDerivOne {K : Type*} [CommRing K] (r : ℤ) :
    oneVarAugQuotEquivScalar K
        (LieSubmodule.Quotient.mk
          ⟨wittAugDerivOne K r, wittAugDerivOne_mem_augIdealDerivSubalgebra K r⟩) =
      (r : K) := by
  change (augIdealDerivQuotEquivMatrix K 1
      (LieSubmodule.Quotient.mk
        ⟨wittAugDerivOne K r, wittAugDerivOne_mem_augIdealDerivSubalgebra K r⟩)) 0 0 = (r : K)
  rw [augIdealDerivQuotEquivMatrix_apply_mk]
  have heq : (⟨wittAugDerivOne K r, wittAugDerivOne_mem_augIdealDerivSubalgebra K r⟩ :
        augIdealDerivSubalgebra K 1 1 le_rfl) =
      ⟨wittDeriv (Pi.single 0 (1 : K)) (fun _ ↦ r) - wittDeriv (Pi.single 0 (1 : K)) 0,
        wittDeriv_sub_mem_augIdealDerivSubalgebra (Pi.single 0 1) (fun _ ↦ r)⟩ := by
    apply Subtype.ext
    change wittAugDerivOne K r =
      wittDeriv (Pi.single 0 (1 : K)) (fun _ ↦ r) - wittDeriv (Pi.single 0 (1 : K)) 0
    rw [wittAugDerivOne_eq_sub, wittDerivOne_def, wittDerivOne_def, wittBasisDeriv_def,
      wittBasisDeriv_def]
    rfl
  rw [heq, augIdealDerivToMatrix_apply_wittDeriv_sub]
  simp [Matrix.single]

/-- On any finite-dimensional irreducible $T'$-module $Q$ over an algebraically closed field of
characteristic zero, $\dim_K Q = 1$ and $I(r)$ acts as $(r \cdot c) \cdot \mathrm{id}_Q$ for a
unique scalar $c \in K$. -/
theorem oneVar_scalar_of_isIrreducible {K : Type*} {Q : Type*}
    [Field K] [CharZero K] [IsAlgClosed K] [AddCommGroup Q] [Module K Q] [FiniteDimensional K Q]
    [LieRingModule (augIdealDerivSubalgebra K 1 1 le_rfl) Q]
    [LieModule K (augIdealDerivSubalgebra K 1 1 le_rfl) Q]
    [LieModule.IsIrreducible K (augIdealDerivSubalgebra K 1 1 le_rfl) Q] :
    ∃ c : K, Module.finrank K Q = 1 ∧
      ∀ (r : ℤ) (q : Q),
        ⁅(⟨wittAugDerivOne K r, wittAugDerivOne_mem_augIdealDerivSubalgebra K r⟩ :
          augIdealDerivSubalgebra K 1 1 le_rfl), q⁆ = ((r : K) * c) • q := by
  have _ : Nontrivial Q :=
    LieModule.nontrivial_of_isIrreducible K (augIdealDerivSubalgebra K 1 1 le_rfl) Q
  let x₁ : augIdealDerivSubalgebra K 1 1 le_rfl :=
    ⟨wittAugDerivOne K 1, wittAugDerivOne_mem_augIdealDerivSubalgebra K 1⟩
  have hsub_mem : ∀ r : ℤ,
      (⟨wittAugDerivOne K r, wittAugDerivOne_mem_augIdealDerivSubalgebra K r⟩ :
        augIdealDerivSubalgebra K 1 1 le_rfl) - (r : K) • x₁ ∈
        augIdealDerivIdeal K 1 2 (by omega) := fun r ↦ by
    let I₂ := augIdealDerivIdeal K 1 2 (by omega)
    rw [← LieSubmodule.Quotient.mk_eq_zero (N := I₂), _root_.map_sub, _root_.map_smul]
    apply (oneVarAugQuotEquivScalar K).injective
    have hmk : ∀ y : augIdealDerivSubalgebra K 1 1 le_rfl,
        LieSubmodule.Quotient.mk' I₂ y = LieSubmodule.Quotient.mk y := fun _ ↦ rfl
    rw [hmk, hmk, _root_.map_zero, _root_.map_sub, _root_.map_smul,
      oneVarAugQuotEquivScalar_augDerivOne, oneVarAugQuotEquivScalar_augDerivOne,
      Int.cast_one, smul_eq_mul, mul_one, sub_self]
  have hact_r : ∀ (r : ℤ) (q : Q),
      ⁅(⟨wittAugDerivOne K r, wittAugDerivOne_mem_augIdealDerivSubalgebra K r⟩ :
          augIdealDerivSubalgebra K 1 1 le_rfl), q⁆ = (r : K) • ⁅x₁, q⁆ := fun r q ↦ by
    have hkill := proposition_2_3_part1
      (⟨wittAugDerivOne K r, wittAugDerivOne_mem_augIdealDerivSubalgebra K r⟩ - (r : K) • x₁)
      (hsub_mem r) q
    rw [sub_lie, smul_lie, sub_eq_zero] at hkill
    exact hkill
  obtain ⟨c, hc⟩ :=
    (LieModule.toEnd K (augIdealDerivSubalgebra K 1 1 le_rfl) Q x₁).exists_eigenvalue
  obtain ⟨q₀, hq₀_eig⟩ := hc.exists_hasEigenvector
  have hq₀_ne : q₀ ≠ 0 := hq₀_eig.2
  have hq₀_x₁ : ⁅x₁, q₀⁆ = c • q₀ := by
    have hmem := hq₀_eig.apply_eq_smul
    simpa only [LieModule.toEnd_apply_apply] using hmem
  let L : LieSubmodule K (augIdealDerivSubalgebra K 1 1 le_rfl) Q :=
    { toSubmodule := Submodule.span K {q₀}
      lie_mem := fun {x q} hq ↦ by
        change q ∈ Submodule.span K {q₀} at hq
        rw [Submodule.mem_span_singleton] at hq
        rcases hq with ⟨a, rfl⟩
        rw [lie_smul]
        refine Submodule.smul_mem _ a ?_
        have hx : (x : Derivation K (AddMonoidAlgebra K (Fin 1 → ℤ))
            (AddMonoidAlgebra K (Fin 1 → ℤ))) ∈
            (augIdealDerivSubalgebra K 1 1 le_rfl).toSubmodule := x.2
        rw [toSubmodule_augIdealDerivSubalgebra_one_eq_span] at hx
        have hmem_span : ∀ D ∈ Submodule.span K (Set.range (wittAugDerivOne K)),
            ∀ hD : D ∈ augIdealDerivSubalgebra K 1 1 le_rfl,
            ⁅(⟨D, hD⟩ : augIdealDerivSubalgebra K 1 1 le_rfl), q₀⁆ ∈
              Submodule.span K {q₀} := by
          intro D hD
          induction hD using Submodule.span_induction with
          | zero =>
            intro hD0
            have hz : (⟨0, hD0⟩ : augIdealDerivSubalgebra K 1 1 le_rfl) = 0 := Subtype.ext rfl
            rw [hz, zero_lie]; exact Submodule.zero_mem _
          | add D₁ D₂ hD₁ hD₂ ih₁ ih₂ =>
            intro hD12
            have h1 : D₁ ∈ augIdealDerivSubalgebra K 1 1 le_rfl := by
              rw [← LieSubalgebra.mem_toSubmodule, toSubmodule_augIdealDerivSubalgebra_one_eq_span]
              exact hD₁
            have h2 : D₂ ∈ augIdealDerivSubalgebra K 1 1 le_rfl := by
              rw [← LieSubalgebra.mem_toSubmodule, toSubmodule_augIdealDerivSubalgebra_one_eq_span]
              exact hD₂
            have hsum : (⟨D₁ + D₂, hD12⟩ : augIdealDerivSubalgebra K 1 1 le_rfl) =
                ⟨D₁, h1⟩ + ⟨D₂, h2⟩ := Subtype.ext rfl
            rw [hsum, add_lie]
            exact Submodule.add_mem _ (ih₁ h1) (ih₂ h2)
          | smul b D₁ hD₁ ih =>
            intro hDb
            have h1 : D₁ ∈ augIdealDerivSubalgebra K 1 1 le_rfl := by
              rw [← LieSubalgebra.mem_toSubmodule, toSubmodule_augIdealDerivSubalgebra_one_eq_span]
              exact hD₁
            have hsm : (⟨b • D₁, hDb⟩ : augIdealDerivSubalgebra K 1 1 le_rfl) =
                b • ⟨D₁, h1⟩ := Subtype.ext rfl
            rw [hsm, smul_lie]
            exact Submodule.smul_mem _ b (ih h1)
          | mem _ hDr =>
            intro hD'
            rcases hDr with ⟨r, rfl⟩
            rw [hact_r r q₀, hq₀_x₁, smul_smul]
            exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
        exact hmem_span x.1 hx x.2 }
  have hL_ne : L ≠ ⊥ := by
    intro hbot
    have hq0_mem : q₀ ∈ L := Submodule.subset_span rfl
    rw [hbot, LieSubmodule.mem_bot] at hq0_mem
    exact hq₀_ne hq0_mem
  have hL_top : L = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top L).resolve_left hL_ne
  refine ⟨c, ?_, ?_⟩
  · have hsp : Submodule.span K {q₀} = ⊤ := congrArg LieSubmodule.toSubmodule hL_top
    rw [← finrank_top K Q, ← hsp, finrank_span_singleton hq₀_ne]
  · intro r q
    have hq_mem : q ∈ L := by rw [hL_top]; trivial
    change q ∈ Submodule.span K {q₀} at hq_mem
    rw [Submodule.mem_span_singleton] at hq_mem
    rcases hq_mem with ⟨a, rfl⟩
    rw [hact_r r (a • q₀), lie_smul, hq₀_x₁, smul_smul, smul_smul, smul_smul]
    congr 1
    ring

/-- **Proposition 2.3(2)** (`` of `arXiv:2105.03722v1`): for any irreducible
associative weight module $V$ over $K[t^{\pm 1}] \rtimes \mathrm{Der}_K(K[t^{\pm 1}])$ with
finite-dimensional weight spaces, $\overline{V}^\alpha$ is 1-dimensional with scalar parameter
$c \in K$, the twisted tensor action satisfies
$d_r \cdot (v \otimes t^s) = (r c + s + \alpha) v \otimes t^{r+s}$, and
$V \simeq F^\alpha(L(c))$ as $(K[t^{\pm 1}] \rtimes \mathrm{Der}_K(K[t^{\pm 1}]))$-modules. -/
theorem proposition_2_3_part2 {K : Type*} {V : Type*}
    [Field K] [CharZero K] [IsAlgClosed K] [AddCommGroup V] [Module K V]
    [Module (AddMonoidAlgebra K (Fin 1 → ℤ)) V]
    [IsScalarTower K (AddMonoidAlgebra K (Fin 1 → ℤ)) V]
    [LieRingModule (wittSemiDirect K 1) V] [LieModule K (wittSemiDirect K 1) V]
    [IsAssociativeWittSemiDirectModule K 1 V]
    [LieModule.IsIrreducible K (wittSemiDirect K 1) V]
    (α : Fin 1 → K)
    (hdir : DirectSum.IsInternal (fun m : Fin 1 → ℤ ↦
      LieModule.weightSpace V (wittCartanWeight K 1 (α + fun i ↦ (m i : K)))))
    (hfin : FiniteDimensional K (LieModule.weightSpace V (wittCartanWeight K 1 α))) :
    let _ := instLieRingModuleAugQuotient (K := K) (n := 1) (V := V)
    have _ := instLieModuleAugQuotient (K := K) (n := 1) (V := V)
    ∃ c : K,
      Module.finrank K (AugQuotient K 1 V) = 1 ∧
      (∀ (r s : ℤ) (v : AugQuotient K 1 V),
        ⁅wittSemiDirectBasisDeriv (K := K) (n := 1) 0 (fun _ ↦ r),
            TwistedAugTensor.tmul (α := α 0) v
              (AddMonoidAlgebra.single (fun _ ↦ s) 1)⁆ =
          ((r : K) * c + (s : K) + α 0) •
            TwistedAugTensor.tmul (α := α 0) v
              (AddMonoidAlgebra.single (fun _ ↦ r + s) 1)) ∧
      Nonempty (V ≃ₗ⁅K, wittSemiDirect K 1⁆
        LarssonTensorField K 1 (TauCeti.glIrreducible 1 (fun _ ↦ c)) α) := by
  let _ := instLieRingModuleAugQuotient (K := K) (n := 1) (V := V)
  have _ := instLieModuleAugQuotient (K := K) (n := 1) (V := V)
  obtain ⟨⟨φ⟩, hQ_fin, hQ_irr⟩ := proposition_2_2_of_isInternal α hdir hfin
  obtain ⟨c, hdim, hact⟩ := oneVar_scalar_of_isIrreducible (K := K) (Q := AugQuotient K 1 V)
  refine ⟨c, hdim, ?_, ?_⟩
  · intro r s v
    rw [TwistedAugTensor.wittDerivOne_lie_tmul, hact r v, TwistedAugTensor.tmul_smul_left,
      ← add_smul, add_assoc]
  · let M := TauCeti.glIrreducible (K := K) 1 (fun _ ↦ c)
    have hM_fin : FiniteDimensional K M := inferInstance
    have hM_irr : LieModule.IsIrreducible K (Matrix (Fin 1) (Fin 1) K) M :=
      TauCeti.isIrreducible_glIrreducible
        (TauCeti.isGlDominantIntegral_const (R := K) (n := 1) c)
    have hM_nontriv : Nontrivial M :=
      LieModule.nontrivial_of_isIrreducible K (Matrix (Fin 1) (Fin 1) K) M
    have hM_dim : Module.finrank K M = 1 := by
      obtain ⟨m₀, hm₀⟩ := exists_ne (0 : M)
      let L : LieSubmodule K (Matrix (Fin 1) (Fin 1) K) M :=
        { toSubmodule := Submodule.span K {m₀}
          lie_mem := fun {A m} hm ↦ by
            change m ∈ Submodule.span K {m₀} at hm
            rw [Submodule.mem_span_singleton] at hm
            rcases hm with ⟨a, rfl⟩
            have hA : A = A 0 0 • (1 : Matrix (Fin 1) (Fin 1) K) := by
              ext i j; fin_cases i; fin_cases j; simp
            rw [hA, smul_lie, lie_smul,
              TauCeti.one_lie_glIrreducible_eq_smul (TauCeti.isGlDominantIntegral_const c),
              Fin.sum_univ_one, smul_smul, smul_smul]
            exact Submodule.smul_mem _ _ (Submodule.subset_span rfl) }
      have hL_ne : L ≠ ⊥ := fun hbot ↦ hm₀ (by
        have hm' : m₀ ∈ L := Submodule.subset_span rfl
        rwa [hbot, LieSubmodule.mem_bot] at hm')
      have hsp : Submodule.span K {m₀} = ⊤ :=
        congrArg LieSubmodule.toSubmodule ((IsSimpleOrder.eq_bot_or_eq_top L).resolve_left hL_ne)
      rw [← finrank_top K M, ← hsp, finrank_span_singleton hm₀]
    have eQM : AugQuotient K 1 V ≃ₗ[K] M :=
      LinearEquiv.ofFinrankEq (AugQuotient K 1 V) M (hdim.trans hM_dim.symm)
    let eTen : TwistedAugTensor K (AugQuotient K 1 V) (α 0) ≃ₗ[K]
        LarssonTensorField K 1 M α :=
      { toFun := fun x ↦ ⟨TensorProduct.congr eQM (LinearEquiv.refl K _) x.toTensor⟩
        invFun := fun y ↦ ⟨TensorProduct.congr eQM.symm (LinearEquiv.refl K _) y.toTensor⟩
        left_inv := fun x ↦ by
          apply TwistedAugTensor.ext
          dsimp only
          rw [← LinearEquiv.trans_apply, ← TensorProduct.congr_trans]
          simp
        right_inv := fun y ↦ by
          apply LarssonTensorField.ext
          dsimp only
          rw [← LinearEquiv.trans_apply, ← TensorProduct.congr_trans]
          simp
        map_add' := fun x y ↦ by
          apply LarssonTensorField.ext
          simp
        map_smul' := fun c x ↦ by
          apply LarssonTensorField.ext
          simp }
    have heTen_tmul : ∀ (q : AugQuotient K 1 V) (f : AddMonoidAlgebra K (Fin 1 → ℤ)),
        eTen (TwistedAugTensor.tmul q f) = LarssonTensorField.tmul (eQM q) f := fun q f ↦ by
      apply LarssonTensorField.ext
      simp [eTen]
    have heTen_lie : ∀ (X : wittSemiDirect K 1)
        (x : TwistedAugTensor K (AugQuotient K 1 V) (α 0)),
        eTen ⁅X, x⁆ = ⁅X, eTen x⁆ := fun X x ↦ by
      have hX : X = wittInl X.left + wittInr X.right := by
        ext <;> simp [wittInl_left, wittInl_right, wittInr_left, wittInr_right]
      rw [hX, add_lie, add_lie, _root_.map_add]
      congr 1
      · rcases x with ⟨t⟩
        induction t using TensorProduct.inductionOn with
        | tmul q f =>
          have htm : (⟨q ⊗ₜ[K] f⟩ : TwistedAugTensor K (AugQuotient K 1 V) (α 0)) =
              TwistedAugTensor.tmul q f :=
            TwistedAugTensor.ext (TwistedAugTensor.toTensor_tmul q f).symm
          rw [htm]
          clear htm
          induction X.left using AddMonoidAlgebra.induction_linear with
          | zero => rw [wittInl_zero, zero_lie, _root_.map_zero, zero_lie]
          | add a₁ a₂ ha₁ ha₂ => rw [wittInl_add, add_lie, add_lie, _root_.map_add, ha₁, ha₂]
          | single r b =>
            rw [show AddMonoidAlgebra.single r b = b • AddMonoidAlgebra.single r (1 : K) by
              rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one], wittInl_smul,
              ← wittMonomial_def, smul_lie, smul_lie, _root_.map_smul]
            congr 1
            induction f using AddMonoidAlgebra.induction_linear with
            | zero =>
              rw [TwistedAugTensor.tmul_zero_right, lie_zero, _root_.map_zero, lie_zero]
            | add f₁ f₂ hf₁ hf₂ =>
              rw [TwistedAugTensor.tmul_add_right, lie_add, _root_.map_add,
                _root_.map_add, lie_add, hf₁, hf₂]
            | single s a =>
              have hr : r = fun _ : Fin 1 ↦ r 0 := by ext i; fin_cases i; rfl
              have hs : s = fun _ : Fin 1 ↦ s 0 := by ext i; fin_cases i; rfl
              rw [hr, hs, show AddMonoidAlgebra.single (fun _ : Fin 1 ↦ s 0) a =
                  a • AddMonoidAlgebra.single (fun _ : Fin 1 ↦ s 0) (1 : K) by
                rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one],
                TwistedAugTensor.tmul_smul_right, lie_smul, _root_.map_smul,
                _root_.map_smul, lie_smul]
              congr 1
              rw [TwistedAugTensor.wittMonomial_lie_tmul, heTen_tmul, heTen_tmul,
                LarssonTensorField.wittMonomial_lie_tmul]
              have hsr : (fun _ : Fin 1 ↦ r 0 + s 0) =
                  (fun _ : Fin 1 ↦ s 0) + fun _ : Fin 1 ↦ r 0 := by
                ext; simp only [Pi.add_apply]; ring
              rw [hsr]
        | add t₁ t₂ ht₁ ht₂ =>
          have he1 : (⟨t₁ + t₂⟩ : TwistedAugTensor K (AugQuotient K 1 V) (α 0)) =
              ⟨t₁⟩ + ⟨t₂⟩ := rfl
          rw [he1, lie_add, _root_.map_add, _root_.map_add, lie_add, ht₁, ht₂]
      · rw [eq_sum_smul_wittBasisDeriv_zero X.right, Fin.sum_univ_one]
        have hp1 : (-Pi.single (0 : Fin 1) (1 : ℤ)) = fun _ ↦ (-1 : ℤ) := by
          ext i; fin_cases i; simp
        have hp2 : (Pi.single (0 : Fin 1) (1 : ℤ)) = fun _ ↦ (1 : ℤ) := by
          ext i; fin_cases i; simp
        rw [hp1, hp2]
        generalize (AddMonoidAlgebra.single (fun _ : Fin 1 ↦ (-1 : ℤ)) (1 : K) *
          X.right (AddMonoidAlgebra.single (fun _ : Fin 1 ↦ (1 : ℤ)) 1)) = g
        induction g using AddMonoidAlgebra.induction_linear with
        | zero =>
          rw [zero_smul, wittInr_zero, zero_lie, _root_.map_zero, zero_lie]
        | add g₁ g₂ hg₁ hg₂ =>
          rw [add_smul, wittInr_add, add_lie, add_lie, _root_.map_add, hg₁, hg₂]
        | single r b =>
          have hr : r = fun _ : Fin 1 ↦ r 0 := by ext i; fin_cases i; rfl
          rw [hr, show AddMonoidAlgebra.single (fun _ : Fin 1 ↦ r 0) b =
              b • AddMonoidAlgebra.single (fun _ : Fin 1 ↦ r 0) (1 : K) by
            rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one], smul_assoc,
            single_smul_wittBasisDeriv, add_zero, one_smul, wittInr_smul,
            ← wittSemiDirectBasisDeriv_def, smul_lie, smul_lie, _root_.map_smul]
          congr 1
          rcases x with ⟨t⟩
          induction t using TensorProduct.inductionOn with
          | tmul q f =>
            induction f using AddMonoidAlgebra.induction_linear with
            | zero =>
              have h0 : (⟨q ⊗ₜ[K] (0 : AddMonoidAlgebra K (Fin 1 → ℤ))⟩ :
                    TwistedAugTensor K (AugQuotient K 1 V) (α 0)) = 0 := by
                ext; simp
              rw [h0, lie_zero, _root_.map_zero, lie_zero]
            | add f₁ f₂ hf₁ hf₂ =>
              have he1 : (⟨q ⊗ₜ[K] (f₁ + f₂)⟩ :
                    TwistedAugTensor K (AugQuotient K 1 V) (α 0)) =
                  ⟨q ⊗ₜ[K] f₁⟩ + ⟨q ⊗ₜ[K] f₂⟩ := by
                ext; exact TensorProduct.tmul_add q f₁ f₂
              rw [he1, lie_add, _root_.map_add, _root_.map_add, lie_add, hf₁, hf₂]
            | single s a =>
              have hs : s = fun _ : Fin 1 ↦ s 0 := by ext i; fin_cases i; rfl
              have he_s : (⟨q ⊗ₜ[K] AddMonoidAlgebra.single s a⟩ :
                    TwistedAugTensor K (AugQuotient K 1 V) (α 0)) =
                  a • TwistedAugTensor.tmul q
                    (AddMonoidAlgebra.single (fun _ ↦ s 0) 1) := by
                ext
                rw [TwistedAugTensor.toTensor_smul, TwistedAugTensor.toTensor_tmul,
                  ← TensorProduct.tmul_smul, AddMonoidAlgebra.smul_single, smul_eq_mul,
                  mul_one, hs]
              rw [he_s, lie_smul, _root_.map_smul, _root_.map_smul, lie_smul]
              congr 1
              rw [TwistedAugTensor.wittDerivOne_lie_tmul, hact (r 0) q,
                TwistedAugTensor.tmul_smul_left, ← add_smul, _root_.map_smul,
                heTen_tmul, heTen_tmul]
              conv_rhs =>
                rw [wittSemiDirectBasisDeriv_def, wittBasisDeriv_def, ← wittSemiDirectDeriv_def]
              have htl : ∀ (c₀ : K) (m₀ : M) (f₀ : AddMonoidAlgebra K (Fin 1 → ℤ)),
                  LarssonTensorField.tmul (α := α) (c₀ • m₀) f₀ =
                    c₀ • LarssonTensorField.tmul (α := α) m₀ f₀ := fun c₀ m₀ f₀ ↦ by
                ext; simp [TensorProduct.smul_tmul']
              rw [LarssonTensorField.wittSemiDirectDeriv_lie_tmul]
              simp only [Fin.sum_univ_one, Pi.single_eq_same, one_mul, dotProduct,
                show (Matrix.single (0 : Fin 1) (0 : Fin 1) (1 : K)) = 1 by
                  ext i j; fin_cases i; fin_cases j; rfl,
                TauCeti.one_lie_glIrreducible_eq_smul (TauCeti.isGlDominantIntegral_const c),
                htl]
              have hr_add : ((fun _ : Fin 1 ↦ s 0) + fun _ : Fin 1 ↦ r 0) =
                  fun _ : Fin 1 ↦ r 0 + s 0 := by
                ext; simp only [Pi.add_apply]; ring
              rw [hr_add, smul_smul, ← add_smul]
              congr 1
              ring
          | add t₁ t₂ ht₁ ht₂ =>
            have he1 : (⟨t₁ + t₂⟩ : TwistedAugTensor K (AugQuotient K 1 V) (α 0)) =
                ⟨t₁⟩ + ⟨t₂⟩ := rfl
            rw [he1, lie_add, _root_.map_add, _root_.map_add, lie_add, ht₁, ht₂]
    exact ⟨φ.trans { eTen with map_lie' := fun {X x} ↦ heTen_lie X x }⟩

/-- Counterexample refuting the literal statement of **Proposition 2.3(2)** (`main.tex:461`),
which writes "$V$ is an irreducible module for $\mathbb{C}$" instead of $\overline{V}^\alpha$:
on the genuine Section 4 module $V = F^0(L(0))$ over $K[t^{\pm 1}] \rtimes
\mathrm{Der}_K(K[t^{\pm 1}])$ (satisfying every standing hypothesis of Proposition 2.2), $V$ is
infinite-dimensional over $K$, admits no $K$-Lie-module structure making $V$ irreducible over $K$
(for any 1-dimensional Lie algebra structure on $K$ over $K$), and is not annihilated by
$\mathfrak{m}^2 \mathrm{Der}_K(K[t^{\pm 1}])$. -/
theorem proposition_2_3_part2_counterexample (K : Type*) [Field K] [CharZero K] :
    let μ : Fin 1 → K := 0
    let α : Fin 1 → K := 0
    let V := LarssonTensorField K 1 (TauCeti.glIrreducible 1 μ) α
    have hμ : TauCeti.IsGlDominantIntegral μ :=
      TauCeti.isGlDominantIntegral_const (R := K) (n := 1) 0
    have _ : LieModule.IsIrreducible K (Matrix (Fin 1) (Fin 1) K) (TauCeti.glIrreducible 1 μ) :=
      TauCeti.isIrreducible_glIrreducible hμ
    have _ : LieModule.IsIrreducible K (wittSemiDirect K 1) V :=
      LarssonTensorField.isIrreducible_larssonTensorField
    DirectSum.IsInternal (fun m : Fin 1 → ℤ ↦
        LieModule.weightSpace V (wittCartanWeight K 1 (α + fun i ↦ (m i : K)))) ∧
      (∀ χ : Module.Dual K (wittSemiDirectCartan K 1),
        FiniteDimensional K (LieModule.weightSpace V χ)) ∧
      (∃ χ : Module.Dual K (wittSemiDirectCartan K 1),
        Nontrivial (LieModule.weightSpace V χ)) ∧
      ¬ FiniteDimensional K V ∧
      (¬ ∃ (_ : LieRingModule K V) (_ : LieModule K K V), LieModule.IsIrreducible K K V) ∧
      (∃ x ∈ augIdealDerivIdeal K 1 2 (by omega),
        ∃ v : V, ⁅wittInr (x : Derivation K (AddMonoidAlgebra K (Fin 1 → ℤ))
          (AddMonoidAlgebra K (Fin 1 → ℤ))), v⁆ ≠ 0) := by
  classical
  intro μ α V hμ hM_irr hV_irr
  have hM_nt : Nontrivial (TauCeti.glIrreducible (K := K) 1 μ) :=
    LieModule.nontrivial_of_isIrreducible K (Matrix (Fin 1) (Fin 1) K) _
  obtain ⟨m₀, hm₀⟩ := exists_ne (0 : TauCeti.glIrreducible (K := K) 1 μ)
  have htmul_ne : ∀ (s : Fin 1 → ℤ),
      LarssonTensorField.tmul (α := α) m₀ (AddMonoidAlgebra.single s 1) ≠ 0 := by
    intro s h0
    have ht := congrArg LarssonTensorField.toTensor h0
    rw [LarssonTensorField.toTensor_tmul, LarssonTensorField.toTensor_zero] at ht
    let evalM : (TauCeti.glIrreducible (K := K) 1 μ ⊗[K] AddMonoidAlgebra K (Fin 1 → ℤ)) →ₗ[K]
        TauCeti.glIrreducible (K := K) 1 μ :=
      (TensorProduct.rid K _).toLinearMap.comp
        ((AddMonoidAlgebra.evalOneAlgHom K 1).toLinearMap.lTensor _)
    have h1 := congrArg evalM ht
    exact hm₀ (by simpa [evalM, AddMonoidAlgebra.evalOneAlgHom_single] using h1)
  have hdir0 : DirectSum.IsInternal (fun lam : Module.Dual K (wittSemiDirectCartan K 1) ↦
      (LieModule.weightSpace V lam).toSubmodule) :=
    LarssonTensorField.isInternal_weightSpace
  have hindep0 : iSupIndep (fun lam : Module.Dual K (wittSemiDirectCartan K 1) ↦
      (LieModule.weightSpace V lam).toSubmodule) :=
    ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp hdir0).1
  have hdir : DirectSum.IsInternal (fun m : Fin 1 → ℤ ↦
      LieModule.weightSpace V (wittCartanWeight K 1 (α + fun i ↦ (m i : K)))) := by
    change DirectSum.IsInternal (fun m : Fin 1 → ℤ ↦
      (LieModule.weightSpace V (wittCartanWeight K 1 (α + fun i ↦ (m i : K)))).toSubmodule)
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    refine ⟨?_, ?_⟩
    · refine hindep0.comp (f := fun m : Fin 1 → ℤ ↦
        wittCartanWeight K 1 (α + fun i ↦ (m i : K))) ?_
      intro m₁ m₂ hm
      have h1 := wittCartanWeight_injective K 1 hm
      ext i
      exact Int.cast_injective (add_left_cancel (congrFun h1 i))
    · rw [eq_top_iff]
      intro v _
      suffices hbase : ∀ (u : TauCeti.glIrreducible (K := K) 1 μ ⊗[K]
          AddMonoidAlgebra K (Fin 1 → ℤ)),
          (⟨u⟩ : V) ∈ ⨆ m : Fin 1 → ℤ,
            (LieModule.weightSpace V
              (wittCartanWeight K 1 (α + fun i ↦ (m i : K)))).toSubmodule by
        exact hbase v.toTensor
      intro u
      induction u using TensorProduct.inductionOn with
      | tmul w f =>
        induction f using AddMonoidAlgebra.induction_linear with
        | zero =>
          have hz : (⟨w ⊗ₜ[K] (0 : AddMonoidAlgebra K (Fin 1 → ℤ))⟩ : V) = 0 := by ext; simp
          rw [hz]
          exact Submodule.zero_mem _
        | add f₁ f₂ hf₁ hf₂ =>
          have ha : (⟨w ⊗ₜ[K] (f₁ + f₂)⟩ : V) = ⟨w ⊗ₜ[K] f₁⟩ + ⟨w ⊗ₜ[K] f₂⟩ := by
            ext; exact TensorProduct.tmul_add _ _ _
          rw [ha]
          exact Submodule.add_mem _ hf₁ hf₂
        | single m c =>
          have hs : (⟨w ⊗ₜ[K] AddMonoidAlgebra.single m c⟩ : V) =
              c • LarssonTensorField.tmul (α := α) w (AddMonoidAlgebra.single m 1) := by
            ext
            rw [LarssonTensorField.toTensor_smul, LarssonTensorField.toTensor_tmul,
              ← TensorProduct.tmul_smul, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
          rw [hs]
          exact Submodule.smul_mem _ c (Submodule.mem_iSup_of_mem m
            (LarssonTensorField.tmul_mem_weightSpace w m))
      | add a b ha hb =>
        exact Submodule.add_mem _ ha hb
  have hfin : ∀ χ : Module.Dual K (wittSemiDirectCartan K 1),
      FiniteDimensional K (LieModule.weightSpace V χ) := by
    intro χ
    by_cases hex : ∃ m : Fin 1 → ℤ, wittCartanWeight K 1 (α + fun i ↦ (m i : K)) = χ
    · obtain ⟨m, rfl⟩ := hex
      exact inferInstance
    · have hbot : LieModule.weightSpace V χ = ⊥ := by
        rw [LieSubmodule.eq_bot_iff]
        intro v hv
        obtain ⟨d, hd⟩ := hdir.2 v
        have hv_in : v ∈ ⨆ lam ∈ ({lam | lam ≠ χ} : Set _),
            (LieModule.weightSpace V lam).toSubmodule := by
          rw [← hd, ← DirectSum.sum_support_of d, _root_.map_sum]
          refine Submodule.sum_mem _ fun m' _ ↦ ?_
          rw [DirectSum.coeAddMonoidHom_of]
          exact Submodule.mem_iSup_of_mem (wittCartanWeight K 1 (α + fun i ↦ (m' i : K)))
            (Submodule.mem_iSup_of_mem (fun h ↦ hex ⟨m', h⟩) (d m').2)
        have hdisj : Disjoint (LieModule.weightSpace V χ).toSubmodule
            (⨆ lam ∈ ({lam | lam ≠ χ} : Set _), (LieModule.weightSpace V lam).toSubmodule) :=
          hindep0.disjoint_biSup (show χ ∉ ({lam | lam ≠ χ} : Set _) from fun h ↦ h rfl)
        exact Submodule.disjoint_def.mp hdisj v hv hv_in
      rw [hbot]
      infer_instance
  have hwt : ∃ χ : Module.Dual K (wittSemiDirectCartan K 1),
      Nontrivial (LieModule.weightSpace V χ) := by
    refine ⟨wittCartanWeight K 1 (α + fun i : Fin 1 ↦ ((0 : Fin 1 → ℤ) i : K)), ?_⟩
    refine ⟨⟨⟨LarssonTensorField.tmul (α := α) m₀ (AddMonoidAlgebra.single 0 1),
        LarssonTensorField.tmul_mem_weightSpace (α := α) m₀ 0⟩, 0, ?_⟩⟩
    intro h
    exact htmul_ne 0 (congrArg Subtype.val h)
  have hnotfin : ¬ FiniteDimensional K V := by
    intro hV_fin
    let f : ℤ → V := fun s ↦
      LarssonTensorField.tmul (α := α) m₀ (AddMonoidAlgebra.single (fun _ ↦ s) 1)
    have hws : ∀ s : ℤ, f s ∈ LieModule.weightSpace V
        (wittCartanWeight K 1 (α + fun _ ↦ (s : K))) :=
      fun s ↦ LarssonTensorField.tmul_mem_weightSpace m₀ (fun _ ↦ s)
    have hne0 : ∀ s : ℤ, f s ≠ 0 := fun s ↦ htmul_ne (fun _ ↦ s)
    have hinj : Function.Injective (fun s : ℤ ↦
        wittCartanWeight K 1 (α + fun _ ↦ (s : K))) := fun s₁ s₂ hs ↦ by
      have h1 := wittCartanWeight_injective K 1 hs
      exact Int.cast_injective (add_left_cancel (congrFun h1 0))
    have hli : LinearIndependent K f := by
      rw [linearIndependent_iff']
      intro S c hsum s hs
      have hcomp : Disjoint
          (LieModule.weightSpace V (wittCartanWeight K 1 (α + fun _ ↦ (s : K)))).toSubmodule
          (⨆ s' ∈ (S.erase s : Set ℤ),
            (LieModule.weightSpace V (wittCartanWeight K 1 (α + fun _ ↦ (s' : K)))).toSubmodule) :=
        (hindep0.comp hinj).disjoint_biSup (Finset.notMem_erase s S)
      have hc_eq : c s • f s = -(∑ s' ∈ S.erase s, c s' • f s') := by
        rw [← Finset.add_sum_erase S (fun i ↦ c i • f i) hs] at hsum
        exact eq_neg_of_add_eq_zero_left hsum
      have hm1 : c s • f s ∈
          (LieModule.weightSpace V (wittCartanWeight K 1 (α + fun _ ↦ (s : K)))).toSubmodule :=
        Submodule.smul_mem _ _ (hws s)
      have hm2 : c s • f s ∈ ⨆ s' ∈ (S.erase s : Set ℤ),
          (LieModule.weightSpace V (wittCartanWeight K 1 (α + fun _ ↦ (s' : K)))).toSubmodule := by
        rw [hc_eq]
        refine Submodule.neg_mem _ (Submodule.sum_mem _ fun s' hs' ↦ ?_)
        exact Submodule.mem_iSup_of_mem s' (Submodule.mem_iSup_of_mem hs'
          (Submodule.smul_mem _ _ (hws s')))
      have hbot : c s • f s = 0 := Submodule.disjoint_def.mp hcomp (c s • f s) hm1 hm2
      exact (smul_eq_zero.mp hbot).resolve_right (hne0 s)
    have hcard : Cardinal.aleph0 ≤ Module.rank K V := by
      simpa using hli.cardinal_lift_le_rank
    exact not_lt_of_ge hcard (Module.rank_lt_aleph0 K V)
  have hnot_irr : ¬ ∃ (_ : LieRingModule K V) (_ : LieModule K K V),
      LieModule.IsIrreducible K K V := by
    rintro ⟨_, _, hIrr⟩
    have : LieModule.IsIrreducible K K V := hIrr
    have : Nontrivial V := LieModule.nontrivial_of_isIrreducible K K V
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
    let T : Module.End K V := LieModule.toEnd K K V 1
    let ev : Polynomial K →ₗ[K] V :=
      { toFun := fun p ↦ Polynomial.aeval T p v₀
        map_add' := fun p q ↦ by simp
        map_smul' := fun c p ↦ by simp }
    have hlie_ev : ∀ (c : K) (p : Polynomial K),
        ⁅c, ev p⁆ = ev (Polynomial.C c * Polynomial.X * p) := by
      intro c p
      have hc : c = c • (1 : K) := by simp
      conv_lhs => rw [hc]
      rw [smul_lie]
      change c • T (Polynomial.aeval T p v₀) =
        Polynomial.aeval T (Polynomial.C c * Polynomial.X * p) v₀
      simp [T, Polynomial.aeval_mul, Polynomial.aeval_C, Polynomial.aeval_X]
    let mkLieSub : Ideal (Polynomial K) → LieSubmodule K K V := fun I ↦
      { Submodule.map ev (I.restrictScalars K) with
        lie_mem := by
          rintro c _ ⟨p, hp, rfl⟩
          refine ⟨Polynomial.C c * Polynomial.X * p, I.mul_mem_left _ hp, (hlie_ev c p).symm⟩ }
    have hsurj : Function.Surjective ev := by
      have hne : mkLieSub ⊤ ≠ ⊥ := by
        intro hbot
        have hmem : v₀ ∈ mkLieSub ⊤ := ⟨1, trivial, by simp [ev]⟩
        rw [hbot] at hmem
        exact hv₀ hmem
      have htop : mkLieSub ⊤ = ⊤ := (hIrr.eq_bot_or_eq_top (mkLieSub ⊤)).resolve_left hne
      intro v
      have hv : v ∈ mkLieSub ⊤ := htop ▸ trivial
      rcases hv with ⟨p, -, hp⟩
      exact ⟨p, hp⟩
    have hker_ne : ∃ p : Polynomial K, p ≠ 0 ∧ ev p = 0 := by
      by_contra hno
      push Not at hno
      have hinj : Function.Injective ev := fun p q hpq ↦ by
        by_contra hne
        exact hno (p - q) (sub_ne_zero.mpr hne) (by simp [hpq])
      let I₁ : Ideal (Polynomial K) := Ideal.span {Polynomial.X}
      have hne : mkLieSub I₁ ≠ ⊥ := by
        intro hbot
        have hmem : ev Polynomial.X ∈ mkLieSub I₁ :=
          ⟨Polynomial.X, Ideal.subset_span rfl, rfl⟩
        rw [hbot] at hmem
        exact hno Polynomial.X Polynomial.X_ne_zero hmem
      have htop : mkLieSub I₁ = ⊤ := (hIrr.eq_bot_or_eq_top (mkLieSub I₁)).resolve_left hne
      have h1 : v₀ ∈ mkLieSub I₁ := htop ▸ trivial
      rcases h1 with ⟨q, hq, hqv⟩
      have hq1 : q = 1 := hinj (by simpa [ev] using hqv)
      subst hq1
      change (1 : Polynomial K) ∈ Ideal.span {Polynomial.X} at hq
      rw [Ideal.mem_span_singleton] at hq
      rcases hq with ⟨r, hr⟩
      have h0 := congrArg (Polynomial.eval 0) hr
      simp at h0
    obtain ⟨p, hp0, hpev⟩ := hker_ne
    have hev_mul : ∀ q : Polynomial K, ev (p * q) = 0 := by
      intro q
      change Polynomial.aeval T (p * q) v₀ = 0
      rw [mul_comm, _root_.map_mul, mul_apply_eq_comp]
      change Polynomial.aeval T q (ev p) = 0
      rw [hpev, _root_.map_zero]
    have hspan : Submodule.span K
        (Set.range fun i : Fin p.natDegree ↦ ev (Polynomial.X ^ (i : ℕ))) = ⊤ := by
      rw [eq_top_iff]
      intro v _
      obtain ⟨q, rfl⟩ := hsurj v
      have hrem : ev q = ev (q % p) := by
        have hdiv := EuclideanDomain.div_add_mod q p
        have := congrArg ev hdiv
        rw [_root_.map_add, hev_mul, zero_add] at this
        exact this.symm
      rw [hrem]
      by_cases hr0 : q % p = 0
      · rw [hr0, _root_.map_zero]
        exact Submodule.zero_mem _
      · have hdeg : (q % p).natDegree < p.natDegree :=
          Polynomial.natDegree_lt_natDegree hr0 (Polynomial.degree_mod_lt q hp0)
        rw [Polynomial.as_sum_range_C_mul_X_pow (q % p), _root_.map_sum]
        refine Submodule.sum_mem _ fun i hi ↦ ?_
        have hi' : i < p.natDegree := lt_of_lt_of_le (Finset.mem_range.mp hi) (by omega)
        have hC : ev (Polynomial.C ((q % p).coeff i) * Polynomial.X ^ i) =
            (q % p).coeff i • ev (Polynomial.X ^ i) := by
          rw [← Polynomial.smul_eq_C_mul, _root_.map_smul]
        rw [hC]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi'⟩, rfl⟩)
    have hfg : (⊤ : Submodule K V).FG := by
      rw [← hspan]
      exact Submodule.fg_span (Set.finite_range _)
    exact hnotfin (Module.Finite.of_fg_top hfg)
  refine ⟨hdir, hfin, hwt, hnotfin, hnot_irr, ?_⟩
  let u : AddMonoidAlgebra K (Fin 1 → ℤ) :=
    AddMonoidAlgebra.single (fun _ : Fin 1 ↦ (1 : ℤ)) (1 : K) - 1
  let d : Derivation K (AddMonoidAlgebra K (Fin 1 → ℤ)) (AddMonoidAlgebra K (Fin 1 → ℤ)) :=
    u ^ 2 • wittDerivOne (K := K) 0
  have hd_eq : d = u ^ 2 • wittBasisDeriv (K := K) (0 : Fin 1) 0 := by
    dsimp only [d]
    rw [wittDerivOne_def]
    rfl
  have hd_mem2 : d ∈ augIdealDerivSubalgebra K 1 2 (by omega) := by
    rw [hd_eq]
    exact smul_wittBasisDeriv_mem_augIdealDerivSubalgebra (by omega)
      (Ideal.pow_mem_pow (AddMonoidAlgebra.single_sub_one_mem_augIdealAtOne _) 2) 0
  have hd_mem1 : d ∈ augIdealDerivSubalgebra K 1 1 le_rfl := by
    rw [hd_eq]
    exact smul_wittBasisDeriv_mem_augIdealDerivSubalgebra le_rfl
      (Ideal.pow_le_pow_right (by omega)
        (Ideal.pow_mem_pow (AddMonoidAlgebra.single_sub_one_mem_augIdealAtOne _) 2)) 0
  have hd_ideal : (⟨d, hd_mem1⟩ : augIdealDerivSubalgebra K 1 1 le_rfl) ∈
      augIdealDerivIdeal K 1 2 (by omega) :=
    (mem_augIdealDerivIdeal_iff (k := 2) (hk := by omega)).mpr hd_mem2
  refine ⟨⟨d, hd_mem1⟩, hd_ideal,
    LarssonTensorField.tmul (α := α) m₀ (AddMonoidAlgebra.single (fun _ ↦ 1) 1), ?_⟩
  intro hzero
  have hu2 : u ^ 2 =
      AddMonoidAlgebra.single (fun _ : Fin 1 ↦ (2 : ℤ)) (1 : K) -
        (2 : K) • AddMonoidAlgebra.single (fun _ : Fin 1 ↦ (1 : ℤ)) (1 : K) + 1 := by
    dsimp only [u]
    rw [sub_sq, one_pow, sq, AddMonoidAlgebra.single_mul_single, mul_one, mul_one]
    have h11 : (fun _ : Fin 1 ↦ (1 : ℤ)) + (fun _ ↦ 1) = fun _ ↦ 2 := by
      ext i; fin_cases i; norm_num
    rw [h11, two_mul, two_smul]
  have hd_expand : d =
      wittDeriv (fun _ : Fin 1 ↦ (1 : K)) (fun _ : Fin 1 ↦ (2 : ℤ)) -
        (2 : K) • wittDeriv (fun _ : Fin 1 ↦ (1 : K)) (fun _ : Fin 1 ↦ (1 : ℤ)) +
        wittDeriv (fun _ : Fin 1 ↦ (1 : K)) 0 := by
    dsimp only [d]
    have hw0 : wittDerivOne (K := K) 0 = wittDeriv (fun _ : Fin 1 ↦ (1 : K)) 0 := by
      rw [wittDerivOne_def, wittBasisDeriv_def]
      congr 1; ext i; fin_cases i; simp
    rw [hu2, add_smul, sub_smul, one_smul, smul_assoc, hw0]
    simp only [single_smul_wittDeriv, add_zero, one_smul]
  have hmat0 : ⁅(1 : Matrix (Fin 1) (Fin 1) K), m₀⁆ = 0 := by
    rw [TauCeti.one_lie_glIrreducible_eq_smul hμ]
    simp [μ]
  have hact_r : ∀ r : ℤ,
      ⁅wittInr (wittDeriv (K := K) (fun _ : Fin 1 ↦ (1 : K)) (fun _ : Fin 1 ↦ r)),
        LarssonTensorField.tmul (α := α) m₀ (AddMonoidAlgebra.single (fun _ ↦ 1) 1)⁆ =
      LarssonTensorField.tmul (α := α) m₀ (AddMonoidAlgebra.single (fun _ ↦ r + 1) 1) := by
    intro r
    have hwd : wittInr (wittDeriv (K := K) (fun _ : Fin 1 ↦ (1 : K)) (fun _ : Fin 1 ↦ r)) =
        wittSemiDirectDeriv (K := K) (fun _ : Fin 1 ↦ (1 : K)) (fun _ : Fin 1 ↦ r) := by
      rw [wittSemiDirectDeriv_def]
    rw [hwd, LarssonTensorField.wittSemiDirectDeriv_lie_tmul]
    have hdot : ((fun _ : Fin 1 ↦ (1 : K)) ⬝ᵥ
        fun i ↦ (((fun _ : Fin 1 ↦ (1 : ℤ)) i : K) + α i)) = 1 := by
      simp [dotProduct, α]
    have hsum0 : ∑ i : Fin 1, ∑ j : Fin 1,
        ((1 : K) * ((fun _ : Fin 1 ↦ r) j : K)) •
          LarssonTensorField.tmul (α := α) ⁅Matrix.single j i (1 : K), m₀⁆
            (AddMonoidAlgebra.single ((fun _ ↦ 1) + (fun _ ↦ r)) 1) = 0 := by
      simp only [Fin.sum_univ_one]
      have hid : Matrix.single (0 : Fin 1) (0 : Fin 1) (1 : K) = 1 := by
        ext i j; fin_cases i; fin_cases j; rfl
      rw [hid, hmat0]
      have htz : LarssonTensorField.tmul (α := α) (0 : TauCeti.glIrreducible 1 μ)
          (AddMonoidAlgebra.single ((fun _ ↦ 1) + fun _ ↦ r) 1) = 0 := by
        ext; simp
      rw [htz, smul_zero]
    rw [hdot, one_smul, hsum0, add_zero]
    congr 2; ext i; fin_cases i; simp [add_comm]
  have hact_d :
      ⁅wittInr d,
        LarssonTensorField.tmul (α := α) m₀ (AddMonoidAlgebra.single (fun _ ↦ 1) 1)⁆ =
      LarssonTensorField.tmul (α := α) m₀ (AddMonoidAlgebra.single (fun _ ↦ (3 : ℤ)) 1) -
      (2 : K) • LarssonTensorField.tmul (α := α) m₀
        (AddMonoidAlgebra.single (fun _ ↦ (2 : ℤ)) 1) +
      LarssonTensorField.tmul (α := α) m₀ (AddMonoidAlgebra.single (fun _ ↦ (1 : ℤ)) 1) := by
    rw [hd_expand, wittInr_add, wittInr_sub, wittInr_smul, add_lie, sub_lie, smul_lie,
      hact_r 2, hact_r 1]
    have h0 : (wittDeriv (K := K) (fun _ : Fin 1 ↦ (1 : K)) (0 : Fin 1 → ℤ)) =
        wittDeriv (fun _ : Fin 1 ↦ (1 : K)) (fun _ : Fin 1 ↦ (0 : ℤ)) := rfl
    rw [h0, hact_r 0]
    norm_num
  rw [hact_d] at hzero
  have ht := congrArg LarssonTensorField.toTensor hzero
  simp only [LarssonTensorField.toTensor_add, LarssonTensorField.toTensor_sub,
    LarssonTensorField.toTensor_smul, LarssonTensorField.toTensor_tmul,
    LarssonTensorField.toTensor_zero] at ht
  let eval3 : AddMonoidAlgebra K (Fin 1 → ℤ) →ₗ[K] K :=
    { toFun := fun f ↦ f.coeff (fun _ ↦ 3)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let coeff3 : (TauCeti.glIrreducible (K := K) 1 μ ⊗[K] AddMonoidAlgebra K (Fin 1 → ℤ)) →ₗ[K]
      TauCeti.glIrreducible (K := K) 1 μ :=
    (TensorProduct.rid K _).toLinearMap.comp (eval3.lTensor _)
  have h1 := congrArg coeff3 ht
  have h23 : (fun _ : Fin 1 ↦ (2 : ℤ)) ≠ fun _ ↦ (3 : ℤ) := fun h ↦ by
    have := congrFun h 0; omega
  have h13 : (fun _ : Fin 1 ↦ (1 : ℤ)) ≠ fun _ ↦ (3 : ℤ) := fun h ↦ by
    have := congrFun h 0; omega
  simp only [coeff3, _root_.map_add, _root_.map_sub, _root_.map_smul, _root_.map_zero,
    LinearMap.comp_apply, LinearMap.lTensor_tmul] at h1
  change (Finsupp.single (fun _ : Fin 1 ↦ (3 : ℤ)) (1 : K) (fun _ ↦ 3)) • m₀ -
      (2 : K) • ((Finsupp.single (fun _ : Fin 1 ↦ (2 : ℤ)) (1 : K) (fun _ ↦ 3)) • m₀) +
      (Finsupp.single (fun _ : Fin 1 ↦ (1 : ℤ)) (1 : K) (fun _ ↦ 3)) • m₀ = 0 at h1
  simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne h23.symm,
    Finsupp.single_eq_of_ne h13.symm, one_smul, zero_smul, smul_zero, sub_zero, add_zero] at h1
  exact hm₀ h1

end Lemma25AndProposition23

end Papers.arxiv_2105_03722
