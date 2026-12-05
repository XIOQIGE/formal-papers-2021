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

public import Papers.arxiv_2105_03722.UniversalD1
public import Papers.arxiv_2105_03722.ScalarAction
public import Papers.arxiv_2105_03722.OneVariable
public import PaperLib.Algebra.Lie.Witt.WeightClassification
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Evaluation Property and Partial Classification (Theorems 2.1–2.3 and Section 4)

This module formalizes Theorems 2.1, 2.2, and 2.3 and Section 4 (lines 124–134 and 337–485) of
Chakraborty and Eswara Rao (`arXiv:2105.03722v1`):

* **Theorem 2.1** (``, `theorem_2_1`, `theorem_2_1_weightModule`): classification of
  irreducible associative weight modules for $A \rtimes \mathrm{Der}_K(A)$ with finite-dimensional
  weight spaces for all $n \ge 1$ (and $n \ge 2$ in particular), together with the explicit action
  formulas on $F^\alpha(\mu, c)$.
* The operators $T(u, r) b = T_1(u, r, 1, b)$ (`TOp`), the Lie subalgebra
  $T_B = \mathrm{span}_K \{T(u, r) b\}$ (`TBSubalg`), and its Lie bracket formula (`lie_TOp`).
* **Theorem 2.2** (``, `theorem_2_2`, `theorem_2_2_weightModule`): every irreducible
  associative weight $\tau$-module $V$ with finite-dimensional weight spaces satisfies the
  evaluation identity $(X \otimes b) \cdot v = \psi(b) (X \otimes 1) \cdot v$ for all
  $X \in A \rtimes \mathrm{Der}_K(A)$, $b \in B$, and $v \in V$, and $V$ is irreducible as a
  module over $A \rtimes \mathrm{Der}_K(A)$.
* **Theorem 2.3** (``, `theorem_2_3`, `theorem_2_3_actions`,
  `theorem_2_3_weightModule`, `theorem_2_3_one_variable`): for every $n \ge 1$,
  $V \simeq F^\alpha(\mu, \psi)$ as $\tau$-modules with explicit $\tau$-action formulas, and in
  the one-variable case $n = 1$ via Section 4 (`proposition_2_3_part2`).
* **Joint non-vacuity checks** (`theorem_2_2_nonvacuity`, `theorem_2_3_nonvacuity`): verified on
  $n = 2$, $B = K[X]$, $\eta(f) = f(1)$, $\alpha = (1, 0)$, $\mu = (1, 0)$.
-/

public section

namespace Papers.arxiv_2105_03722

open Derivation
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

section Theorem21Section

variable {K : Type*} {n : ℕ} {V : Type*}
  [Field K] [CharZero K] [IsAlgClosed K]
  [AddCommGroup V] [Module K V]
  [Module (AddMonoidAlgebra K (Fin n → ℤ)) V]
  [IsScalarTower K (AddMonoidAlgebra K (Fin n → ℤ)) V]
  [LieRingModule (wittSemiDirect K n) V] [LieModule K (wittSemiDirect K n) V]
  [IsAssociativeWittSemiDirectModule K n V]

/-- **Theorem 2.1** (`` of `arXiv:2105.03722v1`, holding for all $n \in \mathbb{N}$
and in particular $n \ge 2$): let $V$ be an irreducible associative weight module for
$A \rtimes \mathrm{Der}_K(A)$ with finite-dimensional weight spaces. Then there exist
$\alpha \in K^n$ and a dominant integral weight $\mu \in K^n$ of $\mathfrak{gl}_n(K)$ such that
$V \simeq F^\alpha(L(\mu))$ as $(A \rtimes \mathrm{Der}_K(A))$-modules, with the explicit action
formulas (129)–(131). -/
theorem theorem_2_1
    [LieModule.IsIrreducible K (wittSemiDirect K n) V]
    (hwt : ∃ χ : Module.Dual K (wittSemiDirectCartan K n), Nontrivial (LieModule.weightSpace V χ))
    (hfin : ∀ χ : Module.Dual K (wittSemiDirectCartan K n),
      FiniteDimensional K (LieModule.weightSpace V χ)) :
    ∃ (α : Fin n → K) (μ : Fin n → K),
      TauCeti.IsGlDominantIntegral μ ∧
      Nonempty (V ≃ₗ⁅K, wittSemiDirect K n⁆
        LarssonTensorField K n (TauCeti.glIrreducible n μ) α) ∧
      (∀ (u : Fin n → K) (r m : Fin n → ℤ) (v : TauCeti.glIrreducible (K := K) n μ),
        ⁅wittSemiDirectDeriv (K := K) u r,
            LarssonTensorField.tmul (α := α) v (AddMonoidAlgebra.single m 1)⁆ =
          (u ⬝ᵥ fun i ↦ (m i : K) + α i) •
              LarssonTensorField.tmul (α := α) v (AddMonoidAlgebra.single (m + r) 1) +
            ∑ i : Fin n, ∑ j : Fin n, (u i * (r j : K)) •
              LarssonTensorField.tmul (α := α)
                ⁅Matrix.single j i (1 : K), v⁆ (AddMonoidAlgebra.single (m + r) 1)) ∧
      (∀ (r m : Fin n → ℤ) (v : TauCeti.glIrreducible (K := K) n μ),
        ⁅wittMonomial (K := K) r,
            LarssonTensorField.tmul (α := α) v (AddMonoidAlgebra.single m 1)⁆ =
          LarssonTensorField.tmul (α := α) v (AddMonoidAlgebra.single (m + r) 1)) := by
  obtain ⟨α, μ, hμ, hequiv⟩ :=
    exists_wittCartanWeight_isGlDominantIntegral_nonempty_lieModuleEquiv_larssonTensorField
      (K := K) (n := n) (V := V) hwt hfin
  refine ⟨α, μ, hμ, hequiv, ?_, ?_⟩
  · intro u r m v
    exact LarssonTensorField.wittSemiDirectDeriv_lie_tmul u r m v
  · intro r m v
    exact LarssonTensorField.wittMonomial_lie_tmul r m v

/-- Variant of **Theorem 2.1** assuming full $H$-weight-space decomposition explicitly. -/
theorem theorem_2_1_weightModule
    [LieModule.IsIrreducible K (wittSemiDirect K n) V]
    (hwt_top : (⨆ χ : Module.Dual K (wittSemiDirectCartan K n),
      (LieModule.weightSpace V χ).toSubmodule) = ⊤)
    (hfin : ∀ χ : Module.Dual K (wittSemiDirectCartan K n),
      FiniteDimensional K (LieModule.weightSpace V χ)) :
    ∃ (α : Fin n → K) (μ : Fin n → K),
      TauCeti.IsGlDominantIntegral μ ∧
      Nonempty (V ≃ₗ⁅K, wittSemiDirect K n⁆
        LarssonTensorField K n (TauCeti.glIrreducible n μ) α) ∧
      (∀ (u : Fin n → K) (r m : Fin n → ℤ) (v : TauCeti.glIrreducible (K := K) n μ),
        ⁅wittSemiDirectDeriv (K := K) u r,
            LarssonTensorField.tmul (α := α) v (AddMonoidAlgebra.single m 1)⁆ =
          (u ⬝ᵥ fun i ↦ (m i : K) + α i) •
              LarssonTensorField.tmul (α := α) v (AddMonoidAlgebra.single (m + r) 1) +
            ∑ i : Fin n, ∑ j : Fin n, (u i * (r j : K)) •
              LarssonTensorField.tmul (α := α)
                ⁅Matrix.single j i (1 : K), v⁆ (AddMonoidAlgebra.single (m + r) 1)) ∧
      (∀ (r m : Fin n → ℤ) (v : TauCeti.glIrreducible (K := K) n μ),
        ⁅wittMonomial (K := K) r,
            LarssonTensorField.tmul (α := α) v (AddMonoidAlgebra.single m 1)⁆ =
          LarssonTensorField.tmul (α := α) v (AddMonoidAlgebra.single (m + r) 1)) := by
  have _ : Nontrivial V := LieModule.nontrivial_of_isIrreducible K (wittSemiDirect K n) V
  have hwt : ∃ χ : Module.Dual K (wittSemiDirectCartan K n),
      Nontrivial (LieModule.weightSpace V χ) := by
    by_contra! hsub
    have hbot : ∀ χ : Module.Dual K (wittSemiDirectCartan K n),
        (LieModule.weightSpace V χ).toSubmodule = ⊥ := fun χ ↦ by
      rw [Submodule.eq_bot_iff]
      intro v hv
      have _ := hsub χ
      exact Subtype.ext_iff.mp (Subsingleton.elim (⟨v, hv⟩ : LieModule.weightSpace V χ) 0)
    simp only [hbot, iSup_bot] at hwt_top
    exact bot_ne_top hwt_top
  exact theorem_2_1 hwt hfin

end Theorem21Section

section TOpBasic

variable {K : Type*} {n : ℕ} {B : Type*} {V : Type*}
  [CommRing K] [CommRing B] [Algebra K B]
  [AddCommGroup V] [Module K V]
  [LieRingModule (LoopWitt K n B) V] [LieModule K (LoopWitt K n B) V]

/-- The operator $T(u, r) b = T_1(u, r, 1, b) \in \mathrm{End}_K(V)$ (Section 3, line 337). -/
noncomputable def TOp (u : Fin n → K) (r : Fin n → ℤ) (b : B) : Module.End K V :=
  T1Op u r (1 : B) b

@[simp] theorem TOp_apply (u : Fin n → K) (r : Fin n → ℤ) (b : B) (v : V) :
    TOp u r b v = TOp4 u r (1 : B) b v - ⁅LoopWitt.deriv u 0 b, v⁆ := by
  simp [TOp, T1Op_apply, one_mul]

end TOpBasic

section TBSubalgSection

variable {K : Type*} {n : ℕ} {B : Type*} {V : Type*}
  [CommRing K] [CommRing B] [Algebra K B]
  [AddCommGroup V] [Module K V]
  [Module (AddMonoidAlgebra K (Fin n → ℤ) ⊗[K] B) V]
  [IsScalarTower K (AddMonoidAlgebra K (Fin n → ℤ) ⊗[K] B) V]
  [LieRingModule (LoopWitt K n B) V] [LieModule K (LoopWitt K n B) V]
  [IsAssociativeLoopWittModule K n B V]

/-- Lie bracket formula for $T(v, s) b$ and $T(u, r) b'$ (Section 3, line 338). -/
theorem lie_TOp (v u : Fin n → K) (s r : Fin n → ℤ) (b b' : B) :
    ⁅TOp (V := V) v s b, TOp (V := V) u r b'⁆ =
      TOp (V := V) ((v ⬝ᵥ fun i ↦ (r i : K)) • u - (u ⬝ᵥ fun i ↦ (s i : K)) • v) (r + s)
          (b * b') +
        (u ⬝ᵥ fun i ↦ (s i : K)) • TOp (V := V) v s (b * b') -
        (v ⬝ᵥ fun i ↦ (r i : K)) • TOp (V := V) u r (b * b') := by
  have h := lie_T1Op (V := V) v u s r (1 : B) b (1 : B) b'
  simp only [TOp, one_mul, mul_one, add_comm s r] at h ⊢
  rw [h]
  abel

end TBSubalgSection

/-- The Lie subalgebra $T_B = \mathrm{span}_K \{T(u, r) b : u \in K^n, r \in \mathbb{Z}^n, b \in B\}
\le D_1 \le \mathrm{End}_K(V)$ (Section 3, line 337). -/
noncomputable def TBSubalg (K : Type*) (n : ℕ) (B : Type*) (V : Type*)
    [CommRing K] [CommRing B] [Algebra K B]
    [AddCommGroup V] [Module K V]
    [Module (AddMonoidAlgebra K (Fin n → ℤ) ⊗[K] B) V]
    [IsScalarTower K (AddMonoidAlgebra K (Fin n → ℤ) ⊗[K] B) V]
    [LieRingModule (LoopWitt K n B) V] [LieModule K (LoopWitt K n B) V]
    [IsAssociativeLoopWittModule K n B V] :
    LieSubalgebra K (Module.End K V) where
  toSubmodule := Submodule.span K {f : Module.End K V |
    ∃ (u : Fin n → K) (r : Fin n → ℤ) (b : B), TOp u r b = f}
  lie_mem' {f g} hf hg := by
    induction hf using Submodule.span_induction with
    | zero => simp
    | add f₁ f₂ _ _ ih₁ ih₂ => rw [add_lie]; exact Submodule.add_mem _ ih₁ ih₂
    | smul c f₁ _ ih => rw [smul_lie]; exact Submodule.smul_mem _ c ih
    | mem _ hf₀ =>
      rcases hf₀ with ⟨v, s, b, rfl⟩
      induction hg using Submodule.span_induction with
      | zero => simp
      | add g₁ g₂ _ _ ih₁ ih₂ => rw [lie_add]; exact Submodule.add_mem _ ih₁ ih₂
      | smul c g₁ _ ih => rw [lie_smul]; exact Submodule.smul_mem _ c ih
      | mem _ hg₀ =>
        rcases hg₀ with ⟨u, r, b', rfl⟩
        rw [lie_TOp]
        refine Submodule.sub_mem _ (Submodule.add_mem _ ?_ ?_) ?_
        · exact Submodule.subset_span ⟨_, r + s, b * b', rfl⟩
        · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, s, b * b', rfl⟩)
        · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, r, b * b', rfl⟩)

section TBSubalgProps

variable {K : Type*} {n : ℕ} {B : Type*} {V : Type*}
  [CommRing K] [CommRing B] [Algebra K B]
  [AddCommGroup V] [Module K V]
  [Module (AddMonoidAlgebra K (Fin n → ℤ) ⊗[K] B) V]
  [IsScalarTower K (AddMonoidAlgebra K (Fin n → ℤ) ⊗[K] B) V]
  [LieRingModule (LoopWitt K n B) V] [LieModule K (LoopWitt K n B) V]
  [IsAssociativeLoopWittModule K n B V]

theorem TOp_mem_TBSubalg (u : Fin n → K) (r : Fin n → ℤ) (b : B) :
    TOp (V := V) u r b ∈ TBSubalg K n B V :=
  Submodule.subset_span ⟨u, r, b, rfl⟩

theorem TBSubalg_le_D1Subalg : TBSubalg K n B V ≤ D1Subalg K n B V := by
  intro f hf
  change f ∈ (TBSubalg K n B V).toSubmodule at hf
  dsimp only [TBSubalg] at hf
  induction hf using Submodule.span_induction with
  | zero => exact zero_mem _
  | add _ _ _ _ ih₁ ih₂ => exact add_mem ih₁ ih₂
  | smul c _ _ ih => exact Submodule.smul_mem _ c ih
  | mem _ h =>
    rcases h with ⟨u, r, b, rfl⟩
    exact T1Op_mem_D1Subalg u r (1 : B) b

end TBSubalgProps

section TBSubalgebraAndTheorem22

variable {K : Type*} {n : ℕ} {B : Type*} {V : Type*}
  [Field K] [CharZero K] [IsAlgClosed K] [CommRing B] [Algebra K B]
  [AddCommGroup V] [Module K V]
  [Module (AddMonoidAlgebra K (Fin n → ℤ) ⊗[K] B) V]
  [IsScalarTower K (AddMonoidAlgebra K (Fin n → ℤ) ⊗[K] B) V]
  [LieRingModule (LoopWitt K n B) V] [LieModule K (LoopWitt K n B) V]
  [IsAssociativeLoopWittModule K n B V]

/-- **Theorem 2.2** (`` of `arXiv:2105.03722v1`): let $V$ be an irreducible associative
weight module for $\tau = (A \rtimes \mathrm{Der}_K(A)) \otimes_K B$ with finite-dimensional weight
spaces and $1 \cdot v = v$. Then:
1. $(X \otimes b) \cdot v = \psi(b) (X \otimes 1) \cdot v$ for all
   $X \in A \rtimes \mathrm{Der}_K(A)$, $b \in B$, and $v \in V$, where
   $\psi = \mathrm{centralChar}\ h_{\mathrm{wt}}\ h_{\mathrm{fin}}$;
2. $V$ is an irreducible module for $A \rtimes \mathrm{Der}_K(A)$ via $X \mapsto X \otimes 1$. -/
theorem theorem_2_2
    [LieModule.IsIrreducible K (LoopWitt K n B) V]
    (hwt : ∃ lam : Module.Dual K (loopCartan K n B), Nontrivial (LieModule.weightSpace V lam))
    (hfin : ∀ lam : Module.Dual K (loopCartan K n B),
      FiniteDimensional K (LieModule.weightSpace V lam)) :
    (∀ (X : wittSemiDirect K n) (b : B) (v : V),
      ⁅LoopWitt.tmul X b, v⁆ = centralChar hwt hfin b • ⁅LoopWitt.tmul X (1 : B), v⁆) ∧
    (let _ := baseWittLieRingModule (K := K) (n := n) (B := B) V
     let _ := baseWittLieModule (K := K) (n := n) (B := B) V
     LieModule.IsIrreducible K (wittSemiDirect K n) V) := by
  have _ : Nontrivial V := LieModule.nontrivial_of_isIrreducible K (LoopWitt K n B) V
  have _ : Nontrivial B := nontrivial_base_of_nontrivial (K := K) (n := n) (V := V)
  let ψ := centralChar hwt hfin
  obtain ⟨α, hdir⟩ :=
    exists_alpha_isInternal_loopWittWeightSpace (K := K) (n := n) (B := B) (V := V) hwt
  let W : (Fin n → ℤ) → Submodule K V := fun k ↦
    (LieModule.weightSpace V (loopCartanWeight K n B (α + fun i ↦ (k i : K)))).toSubmodule
  let eW := LinearEquiv.ofBijective (DirectSum.coeLinearMap W) hdir
  have hlam_ex : ∀ (u : Fin n → K) (b : B), ∃ c : K,
      ∀ v₀ : LieModule.weightSpace V (loopCartanWeight K n B α),
        ⁅LoopWitt.deriv u 0 b, (v₀ : V)⁆ = c • (v₀ : V) :=
    fun u b ↦ exists_loopDeriv_zero_smul_weightSpace hwt hfin α hdir u b
  choose lam hlam using hlam_ex
  have hlam_one : ∀ u : Fin n → K, lam u 1 = u ⬝ᵥ α := by
    intro u
    obtain ⟨v₀, hv₀⟩ : ∃ v₀ : LieModule.weightSpace V (loopCartanWeight K n B α), v₀ ≠ 0 := by
      obtain ⟨w, hw⟩ := exists_ne (0 : V)
      have hd_ne : eW.symm w ≠ 0 := fun h ↦ hw (by
        have h' := congrArg eW h; rwa [eW.apply_symm_apply] at h')
      obtain ⟨m₀, hm₀⟩ : ∃ m₀, eW.symm w m₀ ≠ 0 := by
        by_contra! h; exact hd_ne (DFinsupp.ext h)
      refine ⟨(loopWittWeightSpaceEquiv (V := V) α m₀).symm (eW.symm w m₀), fun h ↦ hm₀ ?_⟩
      have h' := congrArg (loopWittWeightSpaceEquiv (V := V) α m₀) h
      simpa using h'
    have hv₀V : (v₀ : V) ≠ 0 := Subtype.coe_ne_coe.mpr hv₀
    have h1 := hlam u (1 : B) v₀
    have h2 := (LieModule.mem_weightSpace (loopCartanWeight K n B α) (v₀ : V)).mp v₀.2
      (toLoopCartan K n B
        ⟨wittSemiDirectDeriv u 0, wittSemiDirectDeriv_zero_mem_wittSemiDirectCartan u⟩)
    rw [LieSubalgebra.coe_bracket_of_module, coe_toLoopCartan, ← LoopWitt.deriv_def,
      loopCartanWeight_apply_toLoopCartan, wittCartanWeight_apply_wittSemiDirectDeriv_zero] at h2
    rw [h2] at h1
    exact smul_left_injective K hv₀V h1.symm
  -- Equation (2.9): D(u, 0) b on V_{α + k}
  have h2_9 : ∀ (u : Fin n → K) (b : B) (k : Fin n → ℤ)
      (vk : LieModule.weightSpace V (loopCartanWeight K n B (α + fun i ↦ (k i : K)))),
      ⁅LoopWitt.deriv u 0 b, (vk : V)⁆ =
        (lam u b + (u ⬝ᵥ fun i ↦ (k i : K)) * ψ b) • (vk : V) := by
    intro u b k vk
    let v₀ := (loopWittWeightSpaceEquiv (V := V) α k).symm vk
    have hvk_eq : (vk : V) = ⁅LoopWitt.monomial (K := K) k (1 : B), (v₀ : V)⁆ := by
      have h' := congrArg Subtype.val ((loopWittWeightSpaceEquiv (V := V) α k).apply_symm_apply vk)
      rw [loopWittWeightSpaceEquiv_apply] at h'
      exact h'.symm
    rw [hvk_eq, leibniz_lie, LoopWitt.lie_deriv_monomial, zero_add, mul_one,
      smul_lie, monomial_lie_eq_smul_one hwt hfin, smul_smul, hlam u b v₀, lie_smul,
      ← add_smul, add_comm, ← hvk_eq]
  -- Equations (2.11)–(2.12): D(u, r) 1 maps V_{α + k} into V_{α + k + r}
  have hderiv_one_mem : ∀ (u : Fin n → K) (r k : Fin n → ℤ)
      (vk : LieModule.weightSpace V (loopCartanWeight K n B (α + fun i ↦ (k i : K)))),
      ⁅LoopWitt.deriv u r (1 : B), (vk : V)⁆ ∈
        LieModule.weightSpace V (loopCartanWeight K n B (α + fun i ↦ ((k + r) i : K))) := by
    intro u r k vk
    have hTOp_eq : ⁅LoopWitt.deriv u r (1 : B), (vk : V)⁆ =
        ⁅LoopWitt.monomial (K := K) r (1 : B), TOp u r (1 : B) (vk : V)⁆ +
          ⁅LoopWitt.monomial (K := K) r (1 : B), ⁅LoopWitt.deriv u 0 (1 : B), (vk : V)⁆⁆ := by
      rw [← lie_add, TOp_apply, TOp4_apply, sub_add_cancel,
        monomial_lie_monomial_lie, add_neg_cancel, mul_one, monomial_zero_one_lie]
    rw [hTOp_eq]
    have hT_mem : TOp u r (1 : B) (vk : V) ∈
        LieModule.weightSpace V (loopCartanWeight K n B (α + fun i ↦ (k i : K))) :=
      T1Op_mem_weightSpace (α + fun i ↦ (k i : K)) u r (1 : B) (1 : B) vk.2
    have hD0_mem : ⁅LoopWitt.deriv u 0 (1 : B), (vk : V)⁆ ∈
        LieModule.weightSpace V (loopCartanWeight K n B (α + fun i ↦ (k i : K))) := by
      rw [h2_9]; exact Submodule.smul_mem _ _ vk.2
    have hα_add : (α + fun i ↦ (k i : K)) + (fun i ↦ (r i : K)) =
        α + fun i ↦ ((k + r) i : K) := by
      ext i; simp [add_assoc]
    rw [← hα_add]
    exact add_mem (monomial_one_lie_mem_weightSpace hT_mem r)
      (monomial_one_lie_mem_weightSpace hD0_mem r)
  -- Equations (2.13)–(2.15): D(u, r) b = ψ(b) D(u, r) 1 on V_{α + k} for r ≠ 0
  have h2_15_wt : ∀ (u : Fin n → K) {r : Fin n → ℤ}, r ≠ 0 → ∀ (b : B) (k : Fin n → ℤ)
      (vk : LieModule.weightSpace V (loopCartanWeight K n B (α + fun i ↦ (k i : K)))),
      ⁅LoopWitt.deriv u r b, (vk : V)⁆ = ψ b • ⁅LoopWitt.deriv u r (1 : B), (vk : V)⁆ := by
    intro u r hr b k vk
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hr
    let v : Fin n → K := Pi.single i₀ (1 : K)
    have hv : (v ⬝ᵥ fun j ↦ (r j : K)) ≠ 0 := by
      simp [v, Int.cast_ne_zero.mpr hi₀]
    have hbr : ⁅LoopWitt.deriv v 0 b, LoopWitt.deriv u r (1 : B)⁆ =
        (v ⬝ᵥ fun i ↦ (r i : K)) • LoopWitt.deriv u r b := by
      rw [LoopWitt.lie_deriv, mul_one]
      have hdot0 : (u ⬝ᵥ fun i ↦ ((0 : Fin n → ℤ) i : K)) = 0 := by simp
      rw [hdot0, zero_smul, sub_zero, LoopWitt.deriv_smul_left, zero_add]
    have hact := congrArg (fun x : LoopWitt K n B ↦ ⁅x, (vk : V)⁆) hbr
    rw [lie_lie, smul_lie] at hact
    let wkr : LieModule.weightSpace V (loopCartanWeight K n B (α + fun i ↦ ((k + r) i : K))) :=
      ⟨⁅LoopWitt.deriv u r (1 : B), (vk : V)⁆, hderiv_one_mem u r k vk⟩
    have hL1 : ⁅LoopWitt.deriv v 0 b, ⁅LoopWitt.deriv u r (1 : B), (vk : V)⁆⁆ =
        (lam v b + (v ⬝ᵥ fun i ↦ ((k + r) i : K)) * ψ b) •
          ⁅LoopWitt.deriv u r (1 : B), (vk : V)⁆ :=
      h2_9 v b (k + r) wkr
    have hL2 : ⁅LoopWitt.deriv u r (1 : B), ⁅LoopWitt.deriv v 0 b, (vk : V)⁆⁆ =
        (lam v b + (v ⬝ᵥ fun i ↦ (k i : K)) * ψ b) •
          ⁅LoopWitt.deriv u r (1 : B), (vk : V)⁆ := by
      rw [h2_9 v b k vk, lie_smul]
    rw [hL1, hL2, ← sub_smul] at hact
    have hcoeff : (lam v b + (v ⬝ᵥ fun i ↦ ((k + r) i : K)) * ψ b) -
        (lam v b + (v ⬝ᵥ fun i ↦ (k i : K)) * ψ b) =
        (v ⬝ᵥ fun i ↦ (r i : K)) * ψ b := by
      have hdot_add : (v ⬝ᵥ fun i ↦ ((k + r) i : K)) =
          (v ⬝ᵥ fun i ↦ (k i : K)) + (v ⬝ᵥ fun i ↦ (r i : K)) := by
        simp [dotProduct, mul_add, Finset.sum_add_distrib]
      rw [hdot_add]; ring
    rw [hcoeff, mul_smul] at hact
    exact smul_right_injective V hv hact.symm
  -- Extend (2.15) to all w : V via weight-space decomposition
  have h2_15 : ∀ (u : Fin n → K) {r : Fin n → ℤ}, r ≠ 0 → ∀ (b : B) (w : V),
      ⁅LoopWitt.deriv u r b, w⁆ = ψ b • ⁅LoopWitt.deriv u r (1 : B), w⁆ := by
    intro u r hr b w
    have hw_eq : eW (eW.symm w) = w := eW.apply_symm_apply w
    rw [← hw_eq]
    induction eW.symm w using DirectSum.induction_on with
    | zero => simp
    | of k x =>
      change ⁅LoopWitt.deriv u r b, DirectSum.coeLinearMap W (DirectSum.of (fun m ↦ W m) k x)⁆ =
        ψ b • ⁅LoopWitt.deriv u r (1 : B),
          DirectSum.coeLinearMap W (DirectSum.of (fun m ↦ W m) k x)⁆
      rw [DirectSum.coeLinearMap_of]
      exact h2_15_wt u hr b k x
    | add d₁ d₂ hd₁ hd₂ =>
      rw [_root_.map_add, lie_add, lie_add, smul_add, hd₁, hd₂]
  -- Equations (2.16)–(2.17): D(u, 0) b = ψ(b) D(u, 0) 1 on V
  have hderiv_zero : ∀ (u : Fin n → K) (b : B) (w : V),
      ⁅LoopWitt.deriv u 0 b, w⁆ = ψ b • ⁅LoopWitt.deriv u 0 (1 : B), w⁆ := by
    intro u b w
    by_cases hu : u = 0
    · subst hu; simp [LoopWitt.deriv_zero_left]
    · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hu
      let r : Fin n → ℤ := Pi.single i₀ (1 : ℤ)
      have hr_dot : (u ⬝ᵥ fun j ↦ (r j : K)) ≠ 0 := by
        simpa [r, dotProduct, Pi.single_apply, apply_ite Int.cast] using hi₀
      have hr_ne : r ≠ 0 := fun hr0 ↦ hr_dot (by simp [hr0])
      have hnegr_ne : -r ≠ 0 := neg_ne_zero.mpr hr_ne
      have hbr : ⁅LoopWitt.deriv u (-r) b, LoopWitt.deriv u r (1 : B)⁆ =
          (2 * (u ⬝ᵥ fun i ↦ (r i : K))) • LoopWitt.deriv u 0 b := by
        rw [LoopWitt.lie_deriv, mul_one, neg_add_cancel]
        have hneg_dot : (u ⬝ᵥ fun i ↦ ((-r) i : K)) = -(u ⬝ᵥ fun i ↦ (r i : K)) := by
          simp [dotProduct, Finset.sum_neg_distrib]
        rw [hneg_dot, neg_smul, sub_neg_eq_add, ← two_smul K, ← smul_assoc, smul_eq_mul,
          LoopWitt.deriv_smul_left]
      have hact := congrArg (fun x : LoopWitt K n B ↦ ⁅x, w⁆) hbr
      rw [lie_lie, h2_15 u hnegr_ne b ⁅LoopWitt.deriv u r (1 : B), w⁆,
        h2_15 u hnegr_ne b w, lie_smul, ← smul_sub, ← lie_lie] at hact
      have hbr1 : ⁅LoopWitt.deriv u (-r) (1 : B), LoopWitt.deriv u r (1 : B)⁆ =
          (2 * (u ⬝ᵥ fun i ↦ (r i : K))) • LoopWitt.deriv u 0 (1 : B) := by
        rw [LoopWitt.lie_deriv, mul_one, neg_add_cancel]
        have hneg_dot : (u ⬝ᵥ fun i ↦ ((-r) i : K)) = -(u ⬝ᵥ fun i ↦ (r i : K)) := by
          simp [dotProduct, Finset.sum_neg_distrib]
        rw [hneg_dot, neg_smul, sub_neg_eq_add, ← two_smul K, ← smul_assoc, smul_eq_mul,
          LoopWitt.deriv_smul_left]
      rw [hbr1, smul_lie, smul_lie, smul_comm (ψ b)] at hact
      exact smul_right_injective V (mul_ne_zero two_ne_zero hr_dot) hact.symm
  have hderiv_all : ∀ (u : Fin n → K) (r : Fin n → ℤ) (b : B) (w : V),
      ⁅LoopWitt.deriv u r b, w⁆ = ψ b • ⁅LoopWitt.deriv u r (1 : B), w⁆ := fun u r b w ↦ by
    by_cases hr : r = 0
    · subst hr; exact hderiv_zero u b w
    · exact h2_15 u hr b w
  have heval : ∀ (X : wittSemiDirect K n) (b : B) (v : V),
      ⁅LoopWitt.tmul X b, v⁆ = ψ b • ⁅LoopWitt.tmul X (1 : B), v⁆ := by
    intro X b v
    have hdecomp : X = wittInl X.left + wittInr X.right := by
      ext <;> simp [wittInl_left, wittInl_right, wittInr_left, wittInr_right]
    rw [hdecomp, LoopWitt.tmul_add_left, LoopWitt.tmul_add_left, add_lie, add_lie, smul_add]
    congr 1
    · induction X.left using AddMonoidAlgebra.induction_linear with
      | zero => simp only [wittInl_zero, LoopWitt.tmul_zero_left, zero_lie, smul_zero]
      | add a₁ a₂ ha₁ ha₂ =>
        rw [wittInl_add, LoopWitt.tmul_add_left, LoopWitt.tmul_add_left,
          add_lie, add_lie, smul_add, ha₁, ha₂]
      | single r c =>
        rw [show AddMonoidAlgebra.single r c = c • AddMonoidAlgebra.single r (1 : K) by
          rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one], wittInl_smul,
          LoopWitt.tmul_smul_left, LoopWitt.tmul_smul_left, ← wittMonomial_def,
          ← LoopWitt.monomial_def, ← LoopWitt.monomial_def, smul_lie, smul_lie, smul_comm]
        exact congrArg (fun z : V ↦ c • z) (monomial_lie_eq_smul_one hwt hfin r b v)
    · rw [eq_sum_smul_wittBasisDeriv_zero X.right]
      have hsum : ∀ F : Finset (Fin n),
          ⁅LoopWitt.tmul (wittInr (∑ i ∈ F,
              (AddMonoidAlgebra.single (-Pi.single i 1 : Fin n → ℤ) (1 : K) *
                X.right (AddMonoidAlgebra.single (Pi.single i 1 : Fin n → ℤ) 1)) •
                wittBasisDeriv (K := K) i 0)) b, v⁆ =
          ψ b • ⁅LoopWitt.tmul (wittInr (∑ i ∈ F,
              (AddMonoidAlgebra.single (-Pi.single i 1 : Fin n → ℤ) (1 : K) *
                X.right (AddMonoidAlgebra.single (Pi.single i 1 : Fin n → ℤ) 1)) •
                wittBasisDeriv (K := K) i 0)) (1 : B), v⁆ := by
        intro F
        induction F using Finset.cons_induction with
        | empty =>
          simp only [Finset.sum_empty, wittInr_zero, LoopWitt.tmul_zero_left, zero_lie, smul_zero]
        | cons i F _ ih =>
          rw [Finset.sum_cons, wittInr_add, LoopWitt.tmul_add_left, LoopWitt.tmul_add_left,
            add_lie, add_lie, smul_add, ih]
          congr 1
          set g : AddMonoidAlgebra K (Fin n → ℤ) :=
            AddMonoidAlgebra.single (-Pi.single i 1 : Fin n → ℤ) (1 : K) *
              X.right (AddMonoidAlgebra.single (Pi.single i 1 : Fin n → ℤ) 1)
          induction g using AddMonoidAlgebra.induction_linear with
          | zero =>
            simp only [zero_smul, wittInr_zero, LoopWitt.tmul_zero_left, zero_lie, smul_zero]
          | add f₁ f₂ hf₁ hf₂ =>
            rw [add_smul, wittInr_add, LoopWitt.tmul_add_left, LoopWitt.tmul_add_left,
              add_lie, add_lie, smul_add, hf₁, hf₂]
          | single r c =>
            have hsingle : (AddMonoidAlgebra.single r c) • wittBasisDeriv (K := K) i 0 =
                c • wittDeriv (Pi.single i (1 : K)) r := by
              rw [show AddMonoidAlgebra.single r c = c • AddMonoidAlgebra.single r (1 : K) by
                rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one], smul_assoc,
                single_smul_wittBasisDeriv, add_zero, one_smul, wittBasisDeriv_def]
            rw [hsingle, wittInr_smul, ← wittSemiDirectDeriv_def, LoopWitt.tmul_smul_left,
              LoopWitt.tmul_smul_left, ← LoopWitt.deriv_def, ← LoopWitt.deriv_def,
              smul_lie, smul_lie, smul_comm]
            exact congrArg (fun z : V ↦ c • z) (hderiv_all (Pi.single i 1) r b v)
      exact hsum Finset.univ
  refine ⟨heval, ?_⟩
  let _ := baseWittLieRingModule (K := K) (n := n) (B := B) V
  let _ := baseWittLieModule (K := K) (n := n) (B := B) V
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  refine
    { exists_pair_ne := ⟨⊥, ⊤, fun h ↦
        hv₀ ((LieSubmodule.mem_bot v₀).mp (h ▸ LieSubmodule.mem_top v₀))⟩
      eq_bot_or_eq_top := fun N ↦ ?_ }
  let N_tau : LieSubmodule K (LoopWitt K n B) V :=
    { toSubmodule := N.toSubmodule
      lie_mem := fun {x v} hv ↦ by
        induction x using LoopWitt.induction_on with
        | zero => simp only [zero_lie]; exact N.toSubmodule.zero_mem
        | add x₁ x₂ hx₁ hx₂ => rw [add_lie]; exact N.toSubmodule.add_mem hx₁ hx₂
        | tmul X b =>
          rw [heval X b v, ← baseWittLieRingModule_bracket (K := K) (n := n) (B := B) V X v]
          exact N.toSubmodule.smul_mem (ψ b) (N.lie_mem (x := X) hv) }
  rcases IsSimpleOrder.eq_bot_or_eq_top N_tau with hbot | htop
  · left; ext v; exact LieSubmodule.ext_iff.mp hbot v
  · right; ext v; exact LieSubmodule.ext_iff.mp htop v

/-- Weight-module form of **Theorem 2.2** taking `hwt_mod : IsLoopWittWeightModule K n B V`
directly. -/
theorem theorem_2_2_weightModule
    [LieModule.IsIrreducible K (LoopWitt K n B) V]
    (hwt_mod : IsLoopWittWeightModule K n B V)
    (hfin : ∀ lam : Module.Dual K (loopCartan K n B),
      FiniteDimensional K (LieModule.weightSpace V lam)) :
    have _ : Nontrivial V := LieModule.nontrivial_of_isIrreducible K (LoopWitt K n B) V
    have hwt := IsLoopWittWeightModule.exists_nontrivial_weightSpace hwt_mod
    (∀ (X : wittSemiDirect K n) (b : B) (v : V),
      ⁅LoopWitt.tmul X b, v⁆ = centralChar hwt hfin b • ⁅LoopWitt.tmul X (1 : B), v⁆) ∧
    (let _ := baseWittLieRingModule (K := K) (n := n) (B := B) V
     let _ := baseWittLieModule (K := K) (n := n) (B := B) V
     LieModule.IsIrreducible K (wittSemiDirect K n) V) := by
  have _ : Nontrivial V := LieModule.nontrivial_of_isIrreducible K (LoopWitt K n B) V
  exact theorem_2_2 (IsLoopWittWeightModule.exists_nontrivial_weightSpace hwt_mod) hfin

end TBSubalgebraAndTheorem22

section Theorem23AndOneVariable

variable {K : Type*} {n : ℕ} {B : Type*} {V : Type*}
  [Field K] [CharZero K] [IsAlgClosed K] [CommRing B] [Algebra K B]
  [AddCommGroup V] [Module K V]
  [Module (AddMonoidAlgebra K (Fin n → ℤ) ⊗[K] B) V]
  [IsScalarTower K (AddMonoidAlgebra K (Fin n → ℤ) ⊗[K] B) V]
  [LieRingModule (LoopWitt K n B) V] [LieModule K (LoopWitt K n B) V]
  [IsAssociativeLoopWittModule K n B V]

/-- **Theorem 2.3** (`` of `arXiv:2105.03722v1`): let $V$ be an irreducible associative
weight module for $\tau = (A \rtimes \mathrm{Der}_K(A)) \otimes_K B$ with finite-dimensional weight
spaces and $1 \cdot v = v$. Then for every $n \ge 1$ (covering both $n \ge 2$ via Theorem 2.1 and
$n = 1$ via Section 4 Propositions 2.2–2.3), there exist $\alpha \in K^n$ and a dominant integral
weight $\mu \in K^n$ of $\mathfrak{gl}_n(K)$ such that
$V \simeq F^\alpha(\mu, \psi)$ (`EvalLarssonTensorField K n B (TauCeti.glIrreducible n μ) α ψ`)
as $\tau$-modules, where $\psi = \mathrm{centralChar}\ h_{\mathrm{wt}}\ h_{\mathrm{fin}} :
B \toₐ[K] K$. -/
theorem theorem_2_3
    [LieModule.IsIrreducible K (LoopWitt K n B) V]
    (hwt : ∃ lam : Module.Dual K (loopCartan K n B), Nontrivial (LieModule.weightSpace V lam))
    (hfin : ∀ lam : Module.Dual K (loopCartan K n B),
      FiniteDimensional K (LieModule.weightSpace V lam)) :
    ∃ (α : Fin n → K) (μ : Fin n → K),
      TauCeti.IsGlDominantIntegral μ ∧
      Nonempty (V ≃ₗ⁅K, LoopWitt K n B⁆
        EvalLarssonTensorField K n B (TauCeti.glIrreducible n μ) α (centralChar hwt hfin)) := by
  have _ : Nontrivial V := LieModule.nontrivial_of_isIrreducible K (LoopWitt K n B) V
  have _ : Nontrivial B := nontrivial_base_of_nontrivial (K := K) (n := n) (V := V)
  obtain ⟨heval, hirr_base⟩ := theorem_2_2 (K := K) (n := n) (B := B) (V := V) hwt hfin
  let _ := baseLaurentModule (K := K) (n := n) (B := B) V
  let _ : IsScalarTower K (AddMonoidAlgebra K (Fin n → ℤ)) V :=
    IsScalarTower.of_algebraMap_smul fun c v ↦ by
      rw [baseLaurentModule_smul, Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul',
        ← Algebra.TensorProduct.one_def, smul_one_smul]
  let _ := baseWittLieRingModule (K := K) (n := n) (B := B) V
  let _ := baseWittLieModule (K := K) (n := n) (B := B) V
  have _ : IsAssociativeWittSemiDirectModule K n V := baseWitt_isAssociative (V := V)
  have _ : LieModule.IsIrreducible K (wittSemiDirect K n) V := hirr_base
  let eDual : Module.Dual K (wittSemiDirectCartan K n) ≃ Module.Dual K (loopCartan K n B) :=
    (loopCartanEquiv K n B).symm.toLinearEquiv.dualMap.toEquiv
  have hwt_equiv : ∀ χ : Module.Dual K (wittSemiDirectCartan K n),
      LieModule.weightSpace V χ ≃ₗ[K] LieModule.weightSpace V (eDual χ) := fun χ ↦
    { toFun := fun v ↦ ⟨(v : V), by
        rw [LieModule.mem_weightSpace]
        intro h
        obtain ⟨h₀, hh₀⟩ := (loopCartanEquiv K n B).surjective h
        subst hh₀
        have hv := (LieModule.mem_weightSpace χ (v : V)).mp v.2 h₀
        simpa [eDual] using hv⟩
      invFun := fun v ↦ ⟨(v : V), by
        rw [LieModule.mem_weightSpace]
        intro h₀
        have hv := (LieModule.mem_weightSpace (eDual χ) (v : V)).mp v.2 (toLoopCartan K n B h₀)
        simpa [eDual] using hv⟩
      left_inv := fun _ ↦ by ext; rfl
      right_inv := fun _ ↦ by ext; rfl
      map_add' := fun _ _ ↦ by ext; rfl
      map_smul' := fun _ _ ↦ by ext; rfl }
  have hwt_base : ∃ χ : Module.Dual K (wittSemiDirectCartan K n),
      Nontrivial (LieModule.weightSpace V χ) := by
    obtain ⟨lam, hlam⟩ := hwt
    refine ⟨eDual.symm lam, ?_⟩
    have he := hwt_equiv (eDual.symm lam)
    rw [eDual.apply_symm_apply] at he
    exact he.nontrivial
  have hfin_base : ∀ χ : Module.Dual K (wittSemiDirectCartan K n),
      FiniteDimensional K (LieModule.weightSpace V χ) := fun χ ↦ by
    have _ : FiniteDimensional K (LieModule.weightSpace V (eDual χ)) := hfin (eDual χ)
    exact (hwt_equiv χ).symm.finiteDimensional
  obtain ⟨α, μ, hμ, ⟨φ⟩, _, _⟩ :=
    theorem_2_1 (K := K) (n := n) (V := V) hwt_base hfin_base
  let ψ := centralChar hwt hfin
  let eEval := EvalLarssonTensorField.linearEquiv (K := K) (n := n) (B := B)
    (M := TauCeti.glIrreducible n μ) (α := α) (η := ψ)
  refine ⟨α, μ, hμ, ⟨
    { (φ.toLinearEquiv.trans eEval) with
      map_lie' := fun {x v} ↦ by
        induction x using LoopWitt.induction_on with
        | zero =>
          change eEval (φ ⁅0, v⁆) = ⁅0, eEval (φ v)⁆
          simp
        | add x₁ x₂ hx₁ hx₂ =>
          change eEval (φ ⁅x₁ + x₂, v⁆) = ⁅x₁ + x₂, eEval (φ v)⁆
          rw [add_lie, _root_.map_add, _root_.map_add, add_lie]
          exact congrArg₂ (· + ·) hx₁ hx₂
        | tmul X b =>
          change eEval (φ ⁅LoopWitt.tmul X b, v⁆) = ⁅LoopWitt.tmul X b, eEval (φ v)⁆
          have hφX : φ ⁅LoopWitt.tmul X (1 : B), v⁆ = ⁅X, φ v⁆ := by
            rw [← baseWittLieRingModule_bracket (K := K) (n := n) (B := B) V X v]
            exact φ.map_lie X v
          rw [heval X b v, _root_.map_smul, _root_.map_smul, hφX,
            EvalLarssonTensorField.tmul_lie_apply]
          dsimp only [eEval, ψ]
          rw [EvalLarssonTensorField.linearEquiv_apply] }⟩⟩

/-- **Theorem 2.3** (`` of `arXiv:2105.03722v1`) bundled with the explicit evaluation
module action formulas for $D(u, r) b$ and $t^r b$ on $F^\alpha(\mu, \psi)$. -/
theorem theorem_2_3_actions
    [LieModule.IsIrreducible K (LoopWitt K n B) V]
    (hwt : ∃ lam : Module.Dual K (loopCartan K n B), Nontrivial (LieModule.weightSpace V lam))
    (hfin : ∀ lam : Module.Dual K (loopCartan K n B),
      FiniteDimensional K (LieModule.weightSpace V lam)) :
    ∃ (α : Fin n → K) (μ : Fin n → K),
      TauCeti.IsGlDominantIntegral μ ∧
      Nonempty (V ≃ₗ⁅K, LoopWitt K n B⁆
        EvalLarssonTensorField K n B (TauCeti.glIrreducible n μ) α (centralChar hwt hfin)) ∧
      (∀ (u : Fin n → K) (r m : Fin n → ℤ) (b : B)
          (v : TauCeti.glIrreducible (K := K) n μ),
        ⁅LoopWitt.deriv (K := K) u r b,
            EvalLarssonTensorField.tmul (B := B) (α := α) (η := centralChar hwt hfin)
              v (AddMonoidAlgebra.single m 1)⁆ =
          centralChar hwt hfin b •
            ((u ⬝ᵥ fun i ↦ (m i : K) + α i) •
                EvalLarssonTensorField.tmul (B := B) (α := α) (η := centralChar hwt hfin)
                  v (AddMonoidAlgebra.single (m + r) 1) +
              ∑ i : Fin n, ∑ j : Fin n, (u i * (r j : K)) •
                EvalLarssonTensorField.tmul (B := B) (α := α) (η := centralChar hwt hfin)
                  ⁅Matrix.single j i (1 : K), v⁆ (AddMonoidAlgebra.single (m + r) 1))) ∧
      (∀ (r m : Fin n → ℤ) (b : B) (v : TauCeti.glIrreducible (K := K) n μ),
        ⁅LoopWitt.monomial (K := K) r b,
            EvalLarssonTensorField.tmul (B := B) (α := α) (η := centralChar hwt hfin)
              v (AddMonoidAlgebra.single m 1)⁆ =
          centralChar hwt hfin b •
            EvalLarssonTensorField.tmul (B := B) (α := α) (η := centralChar hwt hfin)
              v (AddMonoidAlgebra.single (m + r) 1)) := by
  obtain ⟨α, μ, hμ, hequiv⟩ := theorem_2_3 hwt hfin
  refine ⟨α, μ, hμ, hequiv, ?_, ?_⟩
  · intro u r m b v
    exact EvalLarssonTensorField.deriv_lie_tmul u r m b v
  · intro r m b v
    exact EvalLarssonTensorField.monomial_lie_tmul r m b v

/-- Weight-module form of **Theorem 2.3** taking `hwt_mod : IsLoopWittWeightModule K n B V`
directly. -/
theorem theorem_2_3_weightModule
    [LieModule.IsIrreducible K (LoopWitt K n B) V]
    (hwt_mod : IsLoopWittWeightModule K n B V)
    (hfin : ∀ lam : Module.Dual K (loopCartan K n B),
      FiniteDimensional K (LieModule.weightSpace V lam)) :
    have _ : Nontrivial V := LieModule.nontrivial_of_isIrreducible K (LoopWitt K n B) V
    have hwt := IsLoopWittWeightModule.exists_nontrivial_weightSpace hwt_mod
    ∃ (α : Fin n → K) (μ : Fin n → K),
      TauCeti.IsGlDominantIntegral μ ∧
      Nonempty (V ≃ₗ⁅K, LoopWitt K n B⁆
        EvalLarssonTensorField K n B (TauCeti.glIrreducible n μ) α (centralChar hwt hfin)) := by
  have _ : Nontrivial V := LieModule.nontrivial_of_isIrreducible K (LoopWitt K n B) V
  exact theorem_2_3 (IsLoopWittWeightModule.exists_nontrivial_weightSpace hwt_mod) hfin

/-- **Section 4 specialization ($n = 1$)**: classification of irreducible associative weight
modules for the one-variable loop-Witt algebra $(K[t^{\pm 1}] \rtimes \mathrm{Der}_K(K[t^{\pm 1}]))
\otimes_K B$, wired directly through **Theorem 2.2** (`theorem_2_2`) and **Proposition 2.3(2)**
(`proposition_2_3_part2`). -/
theorem theorem_2_3_one_variable
    {V₁ : Type*} [AddCommGroup V₁] [Module K V₁]
    [Module (AddMonoidAlgebra K (Fin 1 → ℤ) ⊗[K] B) V₁]
    [IsScalarTower K (AddMonoidAlgebra K (Fin 1 → ℤ) ⊗[K] B) V₁]
    [LieRingModule (LoopWitt K 1 B) V₁] [LieModule K (LoopWitt K 1 B) V₁]
    [IsAssociativeLoopWittModule K 1 B V₁]
    [LieModule.IsIrreducible K (LoopWitt K 1 B) V₁]
    (hwt : ∃ lam : Module.Dual K (loopCartan K 1 B), Nontrivial (LieModule.weightSpace V₁ lam))
    (hfin : ∀ lam : Module.Dual K (loopCartan K 1 B),
      FiniteDimensional K (LieModule.weightSpace V₁ lam)) :
    ∃ (α c : K),
      Nonempty (V₁ ≃ₗ⁅K, LoopWitt K 1 B⁆
        EvalLarssonTensorField K 1 B (TauCeti.glIrreducible 1 (fun _ ↦ c)) (fun _ ↦ α)
          (centralChar hwt hfin)) := by
  have _ : Nontrivial V₁ := LieModule.nontrivial_of_isIrreducible K (LoopWitt K 1 B) V₁
  have _ : Nontrivial B := nontrivial_base_of_nontrivial (K := K) (n := 1) (V := V₁)
  obtain ⟨heval, hirr_base⟩ := theorem_2_2 (K := K) (n := 1) (B := B) (V := V₁) hwt hfin
  let _ := baseLaurentModule (K := K) (n := 1) (B := B) V₁
  let _ : IsScalarTower K (AddMonoidAlgebra K (Fin 1 → ℤ)) V₁ :=
    IsScalarTower.of_algebraMap_smul fun c v ↦ by
      rw [baseLaurentModule_smul, Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul',
        ← Algebra.TensorProduct.one_def, smul_one_smul]
  let _ := baseWittLieRingModule (K := K) (n := 1) (B := B) V₁
  let _ := baseWittLieModule (K := K) (n := 1) (B := B) V₁
  have _ : IsAssociativeWittSemiDirectModule K 1 V₁ := baseWitt_isAssociative (V := V₁)
  have _ : LieModule.IsIrreducible K (wittSemiDirect K 1) V₁ := hirr_base
  obtain ⟨α, hdir_loop⟩ :=
    exists_alpha_isInternal_loopWittWeightSpace (K := K) (n := 1) (B := B) (V := V₁) hwt
  have hwt_sub_eq : ∀ β : Fin 1 → K,
      (LieModule.weightSpace V₁ (wittCartanWeight K 1 β)).toSubmodule =
      (LieModule.weightSpace V₁ (loopCartanWeight K 1 B β)).toSubmodule := fun β ↦ by
    ext v
    simp only [LieSubmodule.mem_toSubmodule, LieModule.mem_weightSpace]
    constructor
    · intro hv h
      obtain ⟨h₀, hh₀⟩ := (loopCartanEquiv K 1 B).surjective h
      subst hh₀
      have h1 := hv h₀
      simpa [LieSubalgebra.coe_bracket_of_module] using h1
    · intro hv h₀
      have h1 := hv (toLoopCartan K 1 B h₀)
      simpa [LieSubalgebra.coe_bracket_of_module] using h1
  have hdir_base : DirectSum.IsInternal (fun m : Fin 1 → ℤ ↦
      LieModule.weightSpace V₁ (wittCartanWeight K 1 (α + fun i ↦ (m i : K)))) := by
    have hdir_sub : DirectSum.IsInternal
        (fun m : Fin 1 → ℤ ↦
          (LieModule.weightSpace V₁
            (loopCartanWeight K 1 B (α + fun i ↦ (m i : K)))).toSubmodule) :=
      hdir_loop
    change DirectSum.IsInternal
      (fun m : Fin 1 → ℤ ↦
        (LieModule.weightSpace V₁ (wittCartanWeight K 1 (α + fun i ↦ (m i : K)))).toSubmodule)
    simpa only [hwt_sub_eq] using hdir_sub
  have hfin_base : FiniteDimensional K (LieModule.weightSpace V₁ (wittCartanWeight K 1 α)) := by
    have _ : FiniteDimensional K (LieModule.weightSpace V₁ (loopCartanWeight K 1 B α)) :=
      hfin (loopCartanWeight K 1 B α)
    let eW : LieModule.weightSpace V₁ (wittCartanWeight K 1 α) ≃ₗ[K]
        LieModule.weightSpace V₁ (loopCartanWeight K 1 B α) :=
      LinearEquiv.ofEq _ _ (hwt_sub_eq α)
    exact eW.symm.finiteDimensional
  obtain ⟨c, _, _, ⟨φ⟩⟩ :=
    proposition_2_3_part2 (K := K) (V := V₁) α hdir_base hfin_base
  let ψ := centralChar hwt hfin
  let eEval := EvalLarssonTensorField.linearEquiv (K := K) (n := 1) (B := B)
    (M := TauCeti.glIrreducible 1 (fun _ ↦ c)) (α := α) (η := ψ)
  have hα : (fun _ : Fin 1 ↦ α 0) = α := by ext i; fin_cases i; rfl
  refine ⟨α 0, c, ?_⟩
  rw [hα]
  exact ⟨
    { (φ.toLinearEquiv.trans eEval) with
      map_lie' := fun {x v} ↦ by
        induction x using LoopWitt.induction_on with
        | zero =>
          change eEval (φ ⁅0, v⁆) = ⁅0, eEval (φ v)⁆
          simp
        | add x₁ x₂ hx₁ hx₂ =>
          change eEval (φ ⁅x₁ + x₂, v⁆) = ⁅x₁ + x₂, eEval (φ v)⁆
          rw [add_lie, _root_.map_add, _root_.map_add, add_lie]
          exact congrArg₂ (· + ·) hx₁ hx₂
        | tmul X b =>
          change eEval (φ ⁅LoopWitt.tmul X b, v⁆) = ⁅LoopWitt.tmul X b, eEval (φ v)⁆
          have hφX : φ ⁅LoopWitt.tmul X (1 : B), v⁆ = ⁅X, φ v⁆ := by
            rw [← baseWittLieRingModule_bracket (K := K) (n := 1) (B := B) V₁ X v]
            exact φ.map_lie X v
          rw [heval X b v, _root_.map_smul, _root_.map_smul, hφX,
            EvalLarssonTensorField.tmul_lie_apply]
          dsimp only [eEval, ψ]
          rw [EvalLarssonTensorField.linearEquiv_apply] }⟩

end Theorem23AndOneVariable

section JointNonVacuity

/-- Intended-domain verification that the hypotheses of **Theorem 2.2** and **Theorem 2.3**
hold jointly on a non-degenerate multivariate evaluation module ($n = 2$, $B = K[X]$,
$\eta(f) = f(1)$, $\alpha = (1, 0)$, $\mu = (1, 0)$) and recover the evaluation character
$\psi = \eta$. -/
theorem theorem_2_2_nonvacuity (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] :
    let η : Polynomial K →ₐ[K] K := Polynomial.aeval (1 : K)
    let α : Fin 2 → K := fun i ↦ if i = 0 then (1 : K) else 0
    let μ : Fin 2 → K := ![1, 0]
    let V := EvalLarssonTensorField K 2 (Polynomial K) (TauCeti.glIrreducible 2 μ) α η
    have hμ : TauCeti.IsGlDominantIntegral μ :=
      TauCeti.isGlDominantIntegral_fin_two_iff.mpr ⟨1, by simp [μ]⟩
    have _ : LieModule.IsIrreducible K (LoopWitt K 2 (Polynomial K)) V :=
      EvalLarssonTensorField.isIrreducible η hμ
    have _ : Nontrivial V := LieModule.nontrivial_of_isIrreducible K (LoopWitt K 2 (Polynomial K)) V
    have hwt_mod : IsLoopWittWeightModule K 2 (Polynomial K) V :=
      EvalLarssonTensorField.isLoopWittWeightModule η
    have hfin : ∀ lam : Module.Dual K (loopCartan K 2 (Polynomial K)),
        FiniteDimensional K (LieModule.weightSpace V lam) :=
      EvalLarssonTensorField.finiteDimensional_weightSpace η
    have hwt : ∃ lam : Module.Dual K (loopCartan K 2 (Polynomial K)),
        Nontrivial (LieModule.weightSpace V lam) :=
      IsLoopWittWeightModule.exists_nontrivial_weightSpace hwt_mod
    centralChar hwt hfin = η ∧
    (∀ (X : wittSemiDirect K 2) (b : Polynomial K) (v : V),
      ⁅LoopWitt.tmul X b, v⁆ = η b • ⁅LoopWitt.tmul X (1 : Polynomial K), v⁆) ∧
    (let _ := baseWittLieRingModule (K := K) (n := 2) (B := Polynomial K) V
     let _ := baseWittLieModule (K := K) (n := 2) (B := Polynomial K) V
     LieModule.IsIrreducible K (wittSemiDirect K 2) V) := by
  intro η α μ V hμ _ _ hwt_mod hfin hwt
  have hchar : centralChar hwt hfin = η := by
    apply AlgHom.ext
    intro b
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
    have h1 := monomial_zero_lie_eq_smul hwt hfin b v₀
    have h2 : ⁅LoopWitt.monomial (K := K) (0 : Fin 2 → ℤ) b, v₀⁆ = η b • v₀ := by
      rw [LoopWitt.monomial_def, EvalLarssonTensorField.tmul_lie_apply, wittMonomial_zero_lie]
      exact congrArg (η b • ·)
        (EvalLarssonTensorField.ext (EvalLarssonTensorField.linearEquiv_apply v₀.toLarsson))
    rw [h2] at h1
    exact smul_left_injective K hv₀ h1.symm
  obtain ⟨heval, hirr⟩ := theorem_2_2_weightModule hwt_mod hfin
  refine ⟨hchar, ?_, hirr⟩
  intro X b v
  simpa [hchar] using heval X b v

/-- Joint non-vacuity check for **Theorem 2.3** on the genuine multivariate evaluation module
$F^\alpha(\mu, \eta)$ with $n = 2$, $B = K[X]$, $\eta(f) = f(1)$, $\alpha = (1, 0)$,
$\mu = (1, 0)$. -/
theorem theorem_2_3_nonvacuity (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] :
    let η : Polynomial K →ₐ[K] K := Polynomial.aeval (1 : K)
    let α : Fin 2 → K := fun i ↦ if i = 0 then (1 : K) else 0
    let μ : Fin 2 → K := ![1, 0]
    let V := EvalLarssonTensorField K 2 (Polynomial K) (TauCeti.glIrreducible 2 μ) α η
    have hμ : TauCeti.IsGlDominantIntegral μ :=
      TauCeti.isGlDominantIntegral_fin_two_iff.mpr ⟨1, by simp [μ]⟩
    have _ : LieModule.IsIrreducible K (LoopWitt K 2 (Polynomial K)) V :=
      EvalLarssonTensorField.isIrreducible η hμ
    have _ : Nontrivial V := LieModule.nontrivial_of_isIrreducible K (LoopWitt K 2 (Polynomial K)) V
    have hwt_mod : IsLoopWittWeightModule K 2 (Polynomial K) V :=
      EvalLarssonTensorField.isLoopWittWeightModule η
    have hfin : ∀ lam : Module.Dual K (loopCartan K 2 (Polynomial K)),
        FiniteDimensional K (LieModule.weightSpace V lam) :=
      EvalLarssonTensorField.finiteDimensional_weightSpace η
    ∃ (α' μ' : Fin 2 → K),
      TauCeti.IsGlDominantIntegral μ' ∧
      Nonempty (V ≃ₗ⁅K, LoopWitt K 2 (Polynomial K)⁆
        EvalLarssonTensorField K 2 (Polynomial K) (TauCeti.glIrreducible 2 μ') α'
          (centralChar (IsLoopWittWeightModule.exists_nontrivial_weightSpace hwt_mod) hfin)) := by
  intro η α μ V hμ _ _ hwt_mod hfin
  exact theorem_2_3_weightModule hwt_mod hfin

end JointNonVacuity

end Papers.arxiv_2105_03722
