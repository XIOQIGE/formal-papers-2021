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

public import Papers.arxiv_2105_03722.ShiftQuotient

/-!
# Universal Subalgebra $D_1 \le U(\tau)/L$ and Proposition 2.1(3)–(6)

This module formalizes the universal-enveloping-algebra formulation of Proposition 2.1(3)–(6)
(``) in Chakraborty and Eswara Rao (`arXiv:2105.03722v1`):

* Surjective Lie algebra homomorphism $\pi : D_1 \to D_2$ (`piD1ToD2`, `piD1ToD2_surjective`)
  from the universal subalgebra `D1U K n B ≤ ULQuot K n B` onto `D2Subalg K n B ψ`
  (Proposition 2.1(3)).
* Canonical surjective bridge `d1uToD1Subalg : D1U K n B →ₗ⁅K⁆ D1Subalg K n B V`, action on
  $V_\alpha$ (`D1UToEndWeightSpace`), and irreducibility of $V_\alpha$ over `D1U K n B`
  (`isIrreducible_weightSpace_D1U`, Proposition 2.1(4)).
* Induced $D_1$-module structure on $V/W$ via $\pi$ (`instLieRingModuleShiftAugQuotientD1U`,
  `instLieModuleShiftAugQuotientD1U`, Proposition 2.1(5)) and the $D_1$-module isomorphism
  $V_\alpha \simeq V/W$ (`shiftAugQuotEquivD1U`, Proposition 2.1(6)).
-/

public section

namespace Papers.arxiv_2105_03722

open Derivation
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

section UniversalT1End

variable {K : Type*} {n : ℕ} {B : Type*} [CommRing K] [CommRing B] [Algebra K B]

theorem ulQuotToEnd_T1U {V : Type*} [AddCommGroup V] [Module K V]
    [Module (AddMonoidAlgebra K (Fin n → ℤ) ⊗[K] B) V]
    [IsScalarTower K (AddMonoidAlgebra K (Fin n → ℤ) ⊗[K] B) V]
    [LieRingModule (LoopWitt K n B) V] [LieModule K (LoopWitt K n B) V]
    [IsAssociativeLoopWittModule K n B V]
    (u : Fin n → K) (r : Fin n → ℤ) (b₁ b₂ : B) :
    ulQuotToEnd V (T1U (K := K) u r b₁ b₂) = T1Op (V := V) u r b₁ b₂ := by
  ext v
  simp only [T1U_def, T1Op_apply, _root_.map_sub, ulQuotToEnd_TU, ulQuotToEnd_ulι,
    LinearMap.sub_apply, LieModule.toEnd_apply_apply]

@[elab_as_elim]
private theorem D1U.induction_on {motive : D1U K n B → Prop} (x : D1U K n B)
    (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x + y))
    (smul : ∀ (c : K) x, motive x → motive (c • x))
    (t1u : ∀ u r b₁ b₂, motive ⟨T1U u r b₁ b₂, T1U_mem_D1U u r b₁ b₂⟩) : motive x := by
  suffices h : ∀ (a : ULQuot K n B),
      a ∈ Submodule.span K {y : ULQuot K n B |
        ∃ (u : Fin n → K) (r : Fin n → ℤ) (b₁ b₂ : B), T1U u r b₁ b₂ = y} →
      ∀ (ha : a ∈ D1U K n B), motive ⟨a, ha⟩ from
    h x.1 (by rw [← toSubmodule_D1U_eq]; exact x.2) x.2
  intro a ha
  induction ha using Submodule.span_induction with
  | zero => intro _; exact zero
  | add a₁ a₂ ha₁ ha₂ ih₁ ih₂ =>
    intro _
    have h1 : a₁ ∈ D1U K n B := by
      rw [← LieSubalgebra.mem_toSubmodule, toSubmodule_D1U_eq]; exact ha₁
    have h2 : a₂ ∈ D1U K n B := by
      rw [← LieSubalgebra.mem_toSubmodule, toSubmodule_D1U_eq]; exact ha₂
    exact add ⟨a₁, h1⟩ ⟨a₂, h2⟩ (ih₁ h1) (ih₂ h2)
  | smul c a₁ ha₁ ih =>
    intro _
    have h1 : a₁ ∈ D1U K n B := by
      rw [← LieSubalgebra.mem_toSubmodule, toSubmodule_D1U_eq]; exact ha₁
    exact smul c ⟨a₁, h1⟩ (ih h1)
  | mem _ ha₀ =>
    intro _; rcases ha₀ with ⟨u, r, b₁, b₂, rfl⟩; exact t1u u r b₁ b₂

end UniversalT1End

section UniversalD1ToD2

variable {K : Type*} {n : ℕ} {B : Type*} [Field K] [CommRing B] [Algebra K B]

private theorem ulToEndLoopRing_mem_range_wderTensor (ψ : B →ₐ[K] K)
    {x : ULQuot K n B} (hx : x ∈ D1U K n B) :
    ulToEndLoopRing ψ x ∈ LinearMap.range (wderTensorToEndLoopRing K n B) := by
  rw [← LieSubalgebra.mem_toSubmodule, toSubmodule_D1U_eq] at hx
  induction hx using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ ih₁ ih₂ => rw [_root_.map_add]; exact add_mem ih₁ ih₂
  | smul c _ _ ih => rw [_root_.map_smul]; exact Submodule.smul_mem _ c ih
  | mem _ hx₀ =>
    rcases hx₀ with ⟨u, r, b₁, b₂, rfl⟩
    rw [ulToEndLoopRing_T1U]
    exact LinearMap.mem_range_self _ _

private theorem wderTensorToLoopWitt_eq_IElem (ψ : B →ₐ[K] K) (u : Fin n → K)
    (r : Fin n → ℤ) (b₁ b₂ : B) :
    wderTensorToLoopWitt K n B
        (ψ b₁ • (wittDeriv u r ⊗ₜ[K] b₂) - wittDeriv u 0 ⊗ₜ[K] (b₁ * b₂)) =
      IElem ψ u r b₁ b₂ := by
  rw [_root_.map_sub, _root_.map_smul, wderTensorToLoopWitt_tmul, wderTensorToLoopWitt_tmul,
    ← wittSemiDirectDeriv_def, ← wittSemiDirectDeriv_def, ← LoopWitt.deriv_def,
    ← LoopWitt.deriv_def, IElem_def]

private noncomputable def piD1ToD2Lin (ψ : B →ₐ[K] K) : D1U K n B →ₗ[K] LoopWitt K n B where
  toFun x :=
    let e := LinearEquiv.ofInjective (wderTensorToEndLoopRing K n B)
      (wderTensorToEndLoopRing_injective K n B)
    wderTensorToLoopWitt K n B
      (e.symm ⟨ulToEndLoopRing ψ x.1, ulToEndLoopRing_mem_range_wderTensor ψ x.2⟩)
  map_add' x y := by
    let e := LinearEquiv.ofInjective (wderTensorToEndLoopRing K n B)
      (wderTensorToEndLoopRing_injective K n B)
    have hsub :
        (⟨ulToEndLoopRing ψ (x + y).1,
            ulToEndLoopRing_mem_range_wderTensor ψ (x + y).2⟩ :
          LinearMap.range (wderTensorToEndLoopRing K n B)) =
        ⟨ulToEndLoopRing ψ x.1, ulToEndLoopRing_mem_range_wderTensor ψ x.2⟩ +
          ⟨ulToEndLoopRing ψ y.1, ulToEndLoopRing_mem_range_wderTensor ψ y.2⟩ := by
      apply Subtype.ext
      exact _root_.map_add (ulToEndLoopRing ψ) x.1 y.1
    change wderTensorToLoopWitt K n B (e.symm _) =
      wderTensorToLoopWitt K n B (e.symm _) + wderTensorToLoopWitt K n B (e.symm _)
    rw [hsub, _root_.map_add, _root_.map_add]
  map_smul' c x := by
    let e := LinearEquiv.ofInjective (wderTensorToEndLoopRing K n B)
      (wderTensorToEndLoopRing_injective K n B)
    have hsub :
        (⟨ulToEndLoopRing ψ (c • x).1,
            ulToEndLoopRing_mem_range_wderTensor ψ (c • x).2⟩ :
          LinearMap.range (wderTensorToEndLoopRing K n B)) =
        c • ⟨ulToEndLoopRing ψ x.1, ulToEndLoopRing_mem_range_wderTensor ψ x.2⟩ := by
      apply Subtype.ext
      exact _root_.map_smul (ulToEndLoopRing ψ) c x.1
    change wderTensorToLoopWitt K n B (e.symm _) = c • wderTensorToLoopWitt K n B (e.symm _)
    rw [hsub, _root_.map_smul, _root_.map_smul]

private theorem piD1ToD2Lin_T1U (ψ : B →ₐ[K] K) (u : Fin n → K) (r : Fin n → ℤ) (b₁ b₂ : B) :
    piD1ToD2Lin ψ ⟨T1U u r b₁ b₂, T1U_mem_D1U u r b₁ b₂⟩ = IElem ψ u r b₁ b₂ := by
  dsimp only [piD1ToD2Lin, LinearMap.coe_mk, AddHom.coe_mk]
  set e := LinearEquiv.ofInjective (wderTensorToEndLoopRing K n B)
    (wderTensorToEndLoopRing_injective K n B)
  have hsub : (⟨ulToEndLoopRing ψ (T1U u r b₁ b₂),
        ulToEndLoopRing_mem_range_wderTensor ψ (T1U_mem_D1U u r b₁ b₂)⟩ :
      LinearMap.range (wderTensorToEndLoopRing K n B)) =
      e (ψ b₁ • (wittDeriv u r ⊗ₜ[K] b₂) - wittDeriv u 0 ⊗ₜ[K] (b₁ * b₂)) := by
    apply Subtype.ext
    exact ulToEndLoopRing_T1U ψ u r b₁ b₂
  rw [hsub, LinearEquiv.symm_apply_apply]
  exact wderTensorToLoopWitt_eq_IElem ψ u r b₁ b₂

private theorem piD1ToD2Lin_mem_D2Subalg (ψ : B →ₐ[K] K) (x : D1U K n B) :
    piD1ToD2Lin ψ x ∈ D2Subalg K n B ψ := by
  induction x using D1U.induction_on with
  | zero => rw [_root_.map_zero]; exact zero_mem _
  | add x₁ x₂ ih₁ ih₂ => rw [_root_.map_add]; exact add_mem ih₁ ih₂
  | smul c x₁ ih => rw [_root_.map_smul]; exact Submodule.smul_mem _ c ih
  | t1u u r b₁ b₂ => rw [piD1ToD2Lin_T1U]; exact IElem_mem_D2Subalg ψ u r b₁ b₂

private theorem piD1ToD2Lin_lie (ψ : B →ₐ[K] K) (x y : D1U K n B) :
    piD1ToD2Lin ψ ⁅x, y⁆ = ⁅piD1ToD2Lin ψ x, piD1ToD2Lin ψ y⁆ := by
  induction x using D1U.induction_on generalizing y with
  | zero => rw [zero_lie, _root_.map_zero, zero_lie]
  | add x₁ x₂ ih₁ ih₂ =>
    rw [add_lie, _root_.map_add, _root_.map_add, add_lie, ih₁ y, ih₂ y]
  | smul c x₁ ih => rw [smul_lie, _root_.map_smul, _root_.map_smul, smul_lie, ih y]
  | t1u u r b₁ b₂ =>
    induction y using D1U.induction_on with
    | zero => rw [lie_zero, _root_.map_zero, lie_zero]
    | add y₁ y₂ ih₁ ih₂ => rw [lie_add, _root_.map_add, _root_.map_add, lie_add, ih₁, ih₂]
    | smul c y₁ ih => rw [lie_smul, _root_.map_smul, _root_.map_smul, lie_smul, ih]
    | t1u v s b₃ b₄ =>
      let w : Fin n → K := (u ⬝ᵥ fun i ↦ (s i : K)) • v - (v ⬝ᵥ fun i ↦ (r i : K)) • u
      have hT : ⁅(⟨T1U u r b₁ b₂, T1U_mem_D1U u r b₁ b₂⟩ : D1U K n B),
            (⟨T1U v s b₃ b₄, T1U_mem_D1U v s b₃ b₄⟩ : D1U K n B)⁆ =
          (⟨T1U w (r + s) (b₁ * b₃) (b₂ * b₄), T1U_mem_D1U _ _ _ _⟩ : D1U K n B) -
            (u ⬝ᵥ fun i ↦ (s i : K)) •
              (⟨T1U v s b₃ (b₁ * b₂ * b₄), T1U_mem_D1U _ _ _ _⟩ : D1U K n B) +
            (v ⬝ᵥ fun i ↦ (r i : K)) •
              (⟨T1U u r b₁ (b₂ * b₃ * b₄), T1U_mem_D1U _ _ _ _⟩ : D1U K n B) :=
        Subtype.ext (lie_T1U u v r s b₁ b₂ b₃ b₄)
      rw [hT, _root_.map_add, _root_.map_sub, _root_.map_smul, _root_.map_smul,
        piD1ToD2Lin_T1U, piD1ToD2Lin_T1U, piD1ToD2Lin_T1U, piD1ToD2Lin_T1U,
        piD1ToD2Lin_T1U, lie_IElem]

/-- **Proposition 2.1(3)** (`` of `arXiv:2105.03722v1`): canonical surjective Lie
algebra homomorphism $\pi : D_1 \to D_2$ from the universal subalgebra $D_1 \le U(\tau)/L$ onto
$D_2 \le \tau$ sending $T_1(u, r, b_1, b_2)$ to $I(u, r, b_1, b_2)$. -/
noncomputable def piD1ToD2 (ψ : B →ₐ[K] K) : D1U K n B →ₗ⁅K⁆ D2Subalg K n B ψ where
  toFun x := ⟨piD1ToD2Lin ψ x, piD1ToD2Lin_mem_D2Subalg ψ x⟩
  map_add' x y := Subtype.ext (_root_.map_add (piD1ToD2Lin ψ) x y)
  map_smul' c x := Subtype.ext (_root_.map_smul (piD1ToD2Lin ψ) c x)
  map_lie' {x y} := Subtype.ext (piD1ToD2Lin_lie ψ x y)

@[simp] theorem piD1ToD2_T1U (ψ : B →ₐ[K] K) (u : Fin n → K) (r : Fin n → ℤ) (b₁ b₂ : B) :
    piD1ToD2 ψ ⟨T1U u r b₁ b₂, T1U_mem_D1U u r b₁ b₂⟩ =
      ⟨IElem ψ u r b₁ b₂, IElem_mem_D2Subalg ψ u r b₁ b₂⟩ := by
  dsimp only [piD1ToD2, LieHom.coe_mk]
  exact Subtype.ext (piD1ToD2Lin_T1U ψ u r b₁ b₂)

theorem piD1ToD2_surjective (ψ : B →ₐ[K] K) :
    Function.Surjective (piD1ToD2 (K := K) (n := n) (B := B) ψ) := by
  rintro ⟨g, hg⟩
  suffices h : ∀ f ∈ (D2Subalg K n B ψ).toSubmodule,
      ∃ x : D1U K n B, (piD1ToD2 ψ x : LoopWitt K n B) = f by
    obtain ⟨x, hx⟩ := h g hg
    exact ⟨x, Subtype.ext hx⟩
  intro f hf
  rw [toSubmodule_D2Subalg_eq] at hf
  induction hf using Submodule.span_induction with
  | zero => exact ⟨0, by simp⟩
  | add _ _ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨x₁, hx₁⟩
    rcases ih₂ with ⟨x₂, hx₂⟩
    refine ⟨x₁ + x₂, ?_⟩
    rw [_root_.map_add]
    exact congrArg₂ (· + ·) hx₁ hx₂
  | smul c _ _ ih =>
    rcases ih with ⟨x, hx⟩
    refine ⟨c • x, ?_⟩
    rw [_root_.map_smul]
    exact congrArg (c • ·) hx
  | mem _ hf₀ =>
    rcases hf₀ with ⟨u, r, b₁, b₂, rfl⟩
    exact ⟨⟨T1U u r b₁ b₂, T1U_mem_D1U u r b₁ b₂⟩,
      congrArg Subtype.val (piD1ToD2_T1U ψ u r b₁ b₂)⟩

end UniversalD1ToD2

section UniversalD1RingBridge

variable {K : Type*} {n : ℕ} {B : Type*} {V : Type*}
  [CommRing K] [CommRing B] [Algebra K B]
  [AddCommGroup V] [Module K V]
  [Module (AddMonoidAlgebra K (Fin n → ℤ) ⊗[K] B) V]
  [IsScalarTower K (AddMonoidAlgebra K (Fin n → ℤ) ⊗[K] B) V]
  [LieRingModule (LoopWitt K n B) V] [LieModule K (LoopWitt K n B) V]
  [IsAssociativeLoopWittModule K n B V]

theorem ulQuotToEnd_mem_D1Subalg {x : ULQuot K n B} (hx : x ∈ D1U K n B) :
    ulQuotToEnd V x ∈ D1Subalg K n B V := by
  rw [← LieSubalgebra.mem_toSubmodule, toSubmodule_D1U_eq] at hx
  induction hx using Submodule.span_induction with
  | zero => rw [_root_.map_zero]; exact zero_mem _
  | add _ _ _ _ ih₁ ih₂ => rw [_root_.map_add]; exact add_mem ih₁ ih₂
  | smul c _ _ ih => rw [_root_.map_smul]; exact Submodule.smul_mem _ c ih
  | mem _ hx₀ =>
    rcases hx₀ with ⟨u, r, b₁, b₂, rfl⟩
    rw [ulQuotToEnd_T1U]
    exact T1Op_mem_D1Subalg u r b₁ b₂

/-- Canonical surjective Lie algebra homomorphism from the universal subalgebra
$D_1 \le U(\tau)/L$ onto `D1Subalg K n B V ≤ Module.End K V`. -/
noncomputable def d1uToD1Subalg : D1U K n B →ₗ⁅K⁆ D1Subalg K n B V where
  toFun x := ⟨ulQuotToEnd V x.1, ulQuotToEnd_mem_D1Subalg x.2⟩
  map_add' x y := Subtype.ext (_root_.map_add (ulQuotToEnd V) x.1 y.1)
  map_smul' c x := Subtype.ext (_root_.map_smul (ulQuotToEnd V) c x.1)
  map_lie' {x y} := Subtype.ext (by
    change ulQuotToEnd V (x.1 * y.1 - y.1 * x.1) =
      ulQuotToEnd V x.1 * ulQuotToEnd V y.1 - ulQuotToEnd V y.1 * ulQuotToEnd V x.1
    rw [map_sub, _root_.map_mul, _root_.map_mul])

@[simp] theorem d1uToD1Subalg_T1U (u : Fin n → K) (r : Fin n → ℤ) (b₁ b₂ : B) :
    d1uToD1Subalg (V := V) ⟨T1U u r b₁ b₂, T1U_mem_D1U u r b₁ b₂⟩ =
      ⟨T1Op u r b₁ b₂, T1Op_mem_D1Subalg u r b₁ b₂⟩ := by
  dsimp only [d1uToD1Subalg, LieHom.coe_mk]
  exact Subtype.ext (ulQuotToEnd_T1U u r b₁ b₂)

theorem d1uToD1Subalg_surjective :
    Function.Surjective (d1uToD1Subalg (K := K) (n := n) (B := B) (V := V)) := by
  rintro ⟨f, hf⟩
  suffices h : ∀ g ∈ (D1Subalg K n B V).toSubmodule,
      ∃ x : D1U K n B, (d1uToD1Subalg (V := V) x : Module.End K V) = g by
    obtain ⟨x, hx⟩ := h f hf
    exact ⟨x, Subtype.ext hx⟩
  intro g hg
  rw [toSubmodule_D1Subalg_eq] at hg
  induction hg using Submodule.span_induction with
  | zero => exact ⟨0, by simp⟩
  | add _ _ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨x₁, hx₁⟩; rcases ih₂ with ⟨x₂, hx₂⟩
    refine ⟨x₁ + x₂, ?_⟩
    rw [_root_.map_add]; exact congrArg₂ (· + ·) hx₁ hx₂
  | smul c _ _ ih =>
    rcases ih with ⟨x, hx⟩
    refine ⟨c • x, ?_⟩
    rw [_root_.map_smul]; exact congrArg (c • ·) hx
  | mem _ hf₀ =>
    rcases hf₀ with ⟨u, r, b₁, b₂, rfl⟩
    exact ⟨⟨T1U u r b₁ b₂, T1U_mem_D1U u r b₁ b₂⟩,
      congrArg Subtype.val (d1uToD1Subalg_T1U (V := V) u r b₁ b₂)⟩

end UniversalD1RingBridge

section UniversalD1FieldBridge

variable {K : Type*} {n : ℕ} {B : Type*} {V : Type*}
  [Field K] [CommRing B] [Algebra K B]
  [AddCommGroup V] [Module K V]
  [Module (AddMonoidAlgebra K (Fin n → ℤ) ⊗[K] B) V]
  [IsScalarTower K (AddMonoidAlgebra K (Fin n → ℤ) ⊗[K] B) V]
  [LieRingModule (LoopWitt K n B) V] [LieModule K (LoopWitt K n B) V]
  [IsAssociativeLoopWittModule K n B V]

/-- Action of $D_1 \le U(\tau)/L$ on the Cartan weight space $V_\alpha$
(Proposition 2.1(4)). -/
noncomputable def D1UToEndWeightSpace [Nontrivial B] (α : Fin n → K) :
    D1U K n B →ₗ⁅K⁆ Module.End K (LieModule.weightSpace V (loopCartanWeight K n B α)) :=
  (D1ToEndWeightSpace α).comp (d1uToD1Subalg (V := V))

@[simp] theorem D1UToEndWeightSpace_T1U [Nontrivial B] (α : Fin n → K)
    (u : Fin n → K) (r : Fin n → ℤ) (b₁ b₂ : B) :
    D1UToEndWeightSpace (V := V) α ⟨T1U u r b₁ b₂, T1U_mem_D1U u r b₁ b₂⟩ =
      D1ToEndWeightSpace α ⟨T1Op u r b₁ b₂, T1Op_mem_D1Subalg u r b₁ b₂⟩ := by
  simp [D1UToEndWeightSpace]

end UniversalD1FieldBridge

section UniversalD1Bridge

variable {K : Type*} {n : ℕ} {B : Type*} {V : Type*}
  [Field K] [CharZero K] [IsAlgClosed K] [CommRing B] [Algebra K B]
  [AddCommGroup V] [Module K V]
  [Module (AddMonoidAlgebra K (Fin n → ℤ) ⊗[K] B) V]
  [IsScalarTower K (AddMonoidAlgebra K (Fin n → ℤ) ⊗[K] B) V]
  [LieRingModule (LoopWitt K n B) V] [LieModule K (LoopWitt K n B) V]
  [IsAssociativeLoopWittModule K n B V]

/-- **Proposition 2.1(4)** (`` of `arXiv:2105.03722v1`): $V_\alpha$ is an
irreducible module for the universal subalgebra $D_1 \le U(\tau)/L$. -/
theorem isIrreducible_weightSpace_D1U
    [LieModule.IsIrreducible K (LoopWitt K n B) V]
    (hwt : ∃ lam : Module.Dual K (loopCartan K n B), Nontrivial (LieModule.weightSpace V lam))
    (hfin : ∀ lam : Module.Dual K (loopCartan K n B),
      FiniteDimensional K (LieModule.weightSpace V lam))
    (α : Fin n → K) [Nontrivial B]
    (hdir : DirectSum.IsInternal
      (fun m : Fin n → ℤ ↦
        LieModule.weightSpace V (loopCartanWeight K n B (α + fun i ↦ (m i : K))))) :
    have _ : Nontrivial V := LieModule.nontrivial_of_isIrreducible K (LoopWitt K n B) V
    let _ : LieRingModule (D1U K n B)
        (LieModule.weightSpace V (loopCartanWeight K n B α)) :=
      LieRingModule.compLieHom _ (D1UToEndWeightSpace (V := V) α)
    let _ : LieModule K (D1U K n B)
        (LieModule.weightSpace V (loopCartanWeight K n B α)) :=
      LieModule.compLieHom _ (D1UToEndWeightSpace (V := V) α)
    LieModule.IsIrreducible K (D1U K n B)
      (LieModule.weightSpace V (loopCartanWeight K n B α)) := by
  have _ : Nontrivial V := LieModule.nontrivial_of_isIrreducible K (LoopWitt K n B) V
  let _ : LieRingModule (D1U K n B)
      (LieModule.weightSpace V (loopCartanWeight K n B α)) :=
    LieRingModule.compLieHom _ (D1UToEndWeightSpace (V := V) α)
  let _ : LieModule K (D1U K n B)
      (LieModule.weightSpace V (loopCartanWeight K n B α)) :=
    LieModule.compLieHom _ (D1UToEndWeightSpace (V := V) α)
  let _ : LieRingModule (D1Subalg K n B V)
      (LieModule.weightSpace V (loopCartanWeight K n B α)) :=
    LieRingModule.compLieHom _ (D1ToEndWeightSpace (K := K) (n := n) (B := B) (V := V) α)
  let _ : LieModule K (D1Subalg K n B V)
      (LieModule.weightSpace V (loopCartanWeight K n B α)) :=
    LieModule.compLieHom _ (D1ToEndWeightSpace (K := K) (n := n) (B := B) (V := V) α)
  have hirr : LieModule.IsIrreducible K (D1Subalg K n B V)
      (LieModule.weightSpace V (loopCartanWeight K n B α)) :=
    isIrreducible_weightSpace_D1Subalg hwt hfin α hdir
  have _ : Nontrivial (LieModule.weightSpace V (loopCartanWeight K n B α)) :=
    LieModule.nontrivial_of_isIrreducible K (D1Subalg K n B V) _
  refine
    { exists_pair_ne := by
        obtain ⟨u, hu⟩ := exists_ne (0 : LieModule.weightSpace V (loopCartanWeight K n B α))
        refine ⟨⊥, ⊤, fun h ↦ hu ?_⟩
        have hm : u ∈ (⊥ : LieSubmodule K (D1U K n B)
            (LieModule.weightSpace V (loopCartanWeight K n B α))) := by rw [h]; trivial
        rwa [LieSubmodule.mem_bot] at hm
      eq_bot_or_eq_top := fun N ↦ ?_ }
  let N' : LieSubmodule K (D1Subalg K n B V)
      (LieModule.weightSpace V (loopCartanWeight K n B α)) :=
    { toSubmodule := N.toSubmodule
      lie_mem := fun {f u} hu ↦ by
        obtain ⟨x, rfl⟩ := d1uToD1Subalg_surjective (V := V) f
        exact N.lie_mem (x := x) hu }
  rcases hirr.eq_bot_or_eq_top N' with hbot | htop
  · left; ext u; exact SetLike.ext_iff.mp hbot u
  · right; ext u; exact SetLike.ext_iff.mp htop u

omit [CharZero K] in
/-- `LieRingModule` structure on `V ⧸ shiftAugSubmodule K n B V` over `D1U K n B` via
`piD1ToD2 (centralChar hwt hfin)` (Proposition 2.1(5)). -/
@[instance_reducible]
noncomputable def instLieRingModuleShiftAugQuotientD1U
    [LieModule.IsIrreducible K (LoopWitt K n B) V]
    (hwt : ∃ lam : Module.Dual K (loopCartan K n B), Nontrivial (LieModule.weightSpace V lam))
    (hfin : ∀ lam : Module.Dual K (loopCartan K n B),
      FiniteDimensional K (LieModule.weightSpace V lam)) :
    LieRingModule (D1U K n B) (V ⧸ shiftAugSubmodule K n B V) :=
  let _ := instLieRingModuleShiftAugQuotient hwt hfin
  LieRingModule.compLieHom _ (piD1ToD2 (centralChar hwt hfin))

omit [CharZero K] in
/-- `LieModule` structure on `V ⧸ shiftAugSubmodule K n B V` over `D1U K n B` via
`piD1ToD2 (centralChar hwt hfin)` (Proposition 2.1(5)). -/
theorem instLieModuleShiftAugQuotientD1U
    [LieModule.IsIrreducible K (LoopWitt K n B) V]
    (hwt : ∃ lam : Module.Dual K (loopCartan K n B), Nontrivial (LieModule.weightSpace V lam))
    (hfin : ∀ lam : Module.Dual K (loopCartan K n B),
      FiniteDimensional K (LieModule.weightSpace V lam)) :
    let _ := instLieRingModuleShiftAugQuotientD1U hwt hfin
    LieModule K (D1U K n B) (V ⧸ shiftAugSubmodule K n B V) :=
  let _ := instLieRingModuleShiftAugQuotient hwt hfin
  have _ := instLieModuleShiftAugQuotient hwt hfin
  LieModule.compLieHom (V ⧸ shiftAugSubmodule K n B V) (piD1ToD2 (centralChar hwt hfin))

omit [CharZero K] in
/-- **Proposition 2.1(6)** (`` of `arXiv:2105.03722v1`): $V_\alpha \simeq V/W$ as
$D_1$-modules, where $D_1 \le U(\tau)/L$ acts on $V_\alpha$ via `D1UToEndWeightSpace` and on
$V/W$ via `piD1ToD2 (centralChar hwt hfin)`. -/
noncomputable def shiftAugQuotEquivD1U
    [LieModule.IsIrreducible K (LoopWitt K n B) V]
    (hwt : ∃ lam : Module.Dual K (loopCartan K n B), Nontrivial (LieModule.weightSpace V lam))
    (hfin : ∀ lam : Module.Dual K (loopCartan K n B),
      FiniteDimensional K (LieModule.weightSpace V lam))
    (α : Fin n → K) [Nontrivial B]
    (hdir : DirectSum.IsInternal
      (fun m : Fin n → ℤ ↦
        LieModule.weightSpace V (loopCartanWeight K n B (α + fun i ↦ (m i : K))))) :
    have _ : Nontrivial V := LieModule.nontrivial_of_isIrreducible K (LoopWitt K n B) V
    let _ : LieRingModule (D1U K n B) (LieModule.weightSpace V (loopCartanWeight K n B α)) :=
      LieRingModule.compLieHom _ (D1UToEndWeightSpace (K := K) (n := n) (B := B) (V := V) α)
    let _ : LieModule K (D1U K n B) (LieModule.weightSpace V (loopCartanWeight K n B α)) :=
      LieModule.compLieHom _ (D1UToEndWeightSpace (K := K) (n := n) (B := B) (V := V) α)
    let _ := instLieRingModuleShiftAugQuotientD1U hwt hfin
    have _ := instLieModuleShiftAugQuotientD1U hwt hfin
    LieModule.weightSpace V (loopCartanWeight K n B α) ≃ₗ⁅K, D1U K n B⁆
      (V ⧸ shiftAugSubmodule K n B V) :=
  have _ : Nontrivial V := LieModule.nontrivial_of_isIrreducible K (LoopWitt K n B) V
  let _ : LieRingModule (D1U K n B) (LieModule.weightSpace V (loopCartanWeight K n B α)) :=
    LieRingModule.compLieHom _ (D1UToEndWeightSpace (K := K) (n := n) (B := B) (V := V) α)
  let _ := LieModule.compLieHom (LieModule.weightSpace V (loopCartanWeight K n B α))
    (D1UToEndWeightSpace (K := K) (n := n) (B := B) (V := V) α)
  let _ := instLieRingModuleShiftAugQuotient hwt hfin
  have _ := instLieModuleShiftAugQuotient hwt hfin
  let _ := instLieRingModuleShiftAugQuotientD1U hwt hfin
  have _ := instLieModuleShiftAugQuotientD1U hwt hfin
  let eW := shiftAugQuotEquivWeightSpace (V := V) α hdir
  { eW with
    map_lie' := fun {x u} ↦ by
      change eW ⁅x, u⁆ = ⁅x, eW u⁆
      induction x using D1U.induction_on with
      | zero => rw [zero_lie, zero_lie, _root_.map_zero]
      | add x₁ x₂ ih₁ ih₂ => rw [add_lie, add_lie, _root_.map_add, ih₁, ih₂]
      | smul c x₁ ih => rw [smul_lie, smul_lie, _root_.map_smul, ih]
      | t1u w r b₁ b₂ =>
        change eW ((D1UToEndWeightSpace (V := V) α ⟨T1U w r b₁ b₂, _⟩) u) =
          ⁅piD1ToD2 (centralChar hwt hfin) ⟨T1U w r b₁ b₂, _⟩, eW u⁆
        rw [D1UToEndWeightSpace_T1U, piD1ToD2_T1U]
        simp only [eW, shiftAugQuotEquivWeightSpace_apply, D1ToEndWeightSpace_apply,
          lie_mk_shiftAugQuotient]
        exact mk_T1Op_eq_IElem_lie hwt hfin w r b₁ b₂ (u : V) }

end UniversalD1Bridge

end Papers.arxiv_2105_03722
