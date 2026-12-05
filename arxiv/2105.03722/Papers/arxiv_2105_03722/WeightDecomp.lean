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

public import Papers.arxiv_2105_03722.Defs
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Lattice Weight-Space Decomposition, Central Character, and Lemma 2.1

This module formalizes Section 3 (lines 148–179) and Lemma 2.1 (``) of
Chakraborty and Eswara Rao (`arXiv:2105.03722v1`):

* Restriction of an associative $\tau$-module $V$ along $X \mapsto X \otimes 1$ to an
  associative $(A \rtimes \mathrm{Der}_K(A))$-module.
* Lattice weight-space decomposition $V = \bigoplus_{m \in \mathbb{Z}^n} V_{\alpha + m}$
  (`exists_alpha_isInternal_loopWittWeightSpace`) for an irreducible associative weight module $V$
  together with bijective shifts $t^k \otimes 1 : V_\alpha \xrightarrow{\sim} V_{\alpha + k}$.
-/

public section

namespace Papers.arxiv_2105_03722

open Derivation
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

section BaseRestriction

variable (K : Type*) (n : ℕ) (B : Type*) [CommRing K] [CommRing B] [Algebra K B]

/-- The canonical Lie algebra homomorphism $X \mapsto X \otimes 1$ from
$A \rtimes \mathrm{Der}_K(A)$ into $\tau = (A \rtimes \mathrm{Der}_K(A)) \otimes_K B$. -/
noncomputable def baseWittLieHom : wittSemiDirect K n →ₗ⁅K⁆ LoopWitt K n B where
  toFun X := LoopWitt.tmul X 1
  map_add' X Y := LoopWitt.tmul_add_left X Y 1
  map_smul' c X := LoopWitt.tmul_smul_left c X 1
  map_lie' {X Y} := by rw [LoopWitt.lie_tmul, mul_one]

@[simp] theorem baseWittLieHom_apply (X : wittSemiDirect K n) :
    baseWittLieHom K n B X = LoopWitt.tmul X 1 := by rfl

/-- The canonical $K$-algebra homomorphism $a \mapsto a \otimes 1$ from $A$ into $A \otimes_K B$. -/
noncomputable def baseLaurentAlgHom :
    AddMonoidAlgebra K (Fin n → ℤ) →ₐ[K] AddMonoidAlgebra K (Fin n → ℤ) ⊗[K] B :=
  Algebra.TensorProduct.includeLeft

@[simp] theorem baseLaurentAlgHom_apply (a : AddMonoidAlgebra K (Fin n → ℤ)) :
    baseLaurentAlgHom K n B a = a ⊗ₜ[K] 1 := by rfl

variable {K n B}
variable (V : Type*) [AddCommGroup V] [Module K V]
  [Module (AddMonoidAlgebra K (Fin n → ℤ) ⊗[K] B) V]
  [IsScalarTower K (AddMonoidAlgebra K (Fin n → ℤ) ⊗[K] B) V]
  [LieRingModule (LoopWitt K n B) V] [LieModule K (LoopWitt K n B) V]

/-- Restriction of an $(A \otimes_K B)$-module $V$ to
$A = K[t_1^{\pm 1}, \dots, t_n^{\pm 1}]$. -/
@[instance_reducible]
noncomputable def baseLaurentModule : Module (AddMonoidAlgebra K (Fin n → ℤ)) V :=
  Module.compHom V (baseLaurentAlgHom K n B).toRingHom

omit [Module K V] [IsScalarTower K (AddMonoidAlgebra K (Fin n → ℤ) ⊗[K] B) V]
  [LieRingModule (LoopWitt K n B) V] [LieModule K (LoopWitt K n B) V] in
@[simp] theorem baseLaurentModule_smul (a : AddMonoidAlgebra K (Fin n → ℤ)) (v : V) :
    (let _ := baseLaurentModule (K := K) (n := n) (B := B) V; a • v) =
      (a ⊗ₜ[K] (1 : B)) • v := by
  rfl

omit [LieRingModule (LoopWitt K n B) V] [LieModule K (LoopWitt K n B) V] in
theorem baseLaurent_isScalarTower :
    let _ := baseLaurentModule (K := K) (n := n) (B := B) V
    IsScalarTower K (AddMonoidAlgebra K (Fin n → ℤ)) V :=
  let _ := baseLaurentModule (K := K) (n := n) (B := B) V
  IsScalarTower.of_algebraMap_smul fun c v ↦ by
    rw [baseLaurentModule_smul, Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul',
      ← Algebra.TensorProduct.one_def, smul_one_smul]

/-- Restriction of a $\tau$-module $V$ to
$A \rtimes \mathrm{Der}_K(A)$ via $X \mapsto X \otimes 1$. -/
@[instance_reducible]
noncomputable def baseWittLieRingModule : LieRingModule (wittSemiDirect K n) V :=
  LieRingModule.compLieHom V (baseWittLieHom K n B)

omit [Module K V] [Module (AddMonoidAlgebra K (Fin n → ℤ) ⊗[K] B) V]
  [IsScalarTower K (AddMonoidAlgebra K (Fin n → ℤ) ⊗[K] B) V]
  [LieModule K (LoopWitt K n B) V] in
@[simp] theorem baseWittLieRingModule_bracket (X : wittSemiDirect K n) (v : V) :
    (let _ := baseWittLieRingModule (K := K) (n := n) (B := B) V; ⁅X, v⁆) =
      ⁅LoopWitt.tmul X (1 : B), v⁆ := by
  rfl

omit [Module (AddMonoidAlgebra K (Fin n → ℤ) ⊗[K] B) V]
  [IsScalarTower K (AddMonoidAlgebra K (Fin n → ℤ) ⊗[K] B) V] in
/-- Restriction of a $K$-Lie module $V$ over $\tau$ to $A \rtimes \mathrm{Der}_K(A)$. -/
theorem baseWittLieModule :
    let _ := baseWittLieRingModule (K := K) (n := n) (B := B) V
    LieModule K (wittSemiDirect K n) V :=
  let _ := baseWittLieRingModule (K := K) (n := n) (B := B) V
  { smul_lie := fun c X v ↦ by
      change ⁅baseWittLieHom K n B (c • X), v⁆ = c • ⁅baseWittLieHom K n B X, v⁆
      rw [_root_.map_smul, smul_lie]
    lie_smul := fun c X v ↦ by
      change ⁅baseWittLieHom K n B X, c • v⁆ = c • ⁅baseWittLieHom K n B X, v⁆
      rw [lie_smul] }

theorem baseWitt_isAssociative [IsAssociativeLoopWittModule K n B V] :
    let _ := baseLaurentModule (K := K) (n := n) (B := B) V
    let _ : IsScalarTower K (AddMonoidAlgebra K (Fin n → ℤ)) V :=
      let _ := baseLaurentModule (K := K) (n := n) (B := B) V
      IsScalarTower.of_algebraMap_smul fun c v ↦ by
        change (algebraMap K (AddMonoidAlgebra K (Fin n → ℤ)) c ⊗ₜ[K] (1 : B)) • v = c • v
        rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul',
          ← Algebra.TensorProduct.one_def, smul_one_smul]
    let _ := baseWittLieRingModule (K := K) (n := n) (B := B) V
    let _ := baseWittLieModule (K := K) (n := n) (B := B) V
    IsAssociativeWittSemiDirectModule K n V := by
  let _ := baseLaurentModule (K := K) (n := n) (B := B) V
  let _ : IsScalarTower K (AddMonoidAlgebra K (Fin n → ℤ)) V :=
    IsScalarTower.of_algebraMap_smul fun c v ↦ by
      change (algebraMap K (AddMonoidAlgebra K (Fin n → ℤ)) c ⊗ₜ[K] (1 : B)) • v = c • v
      rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul',
        ← Algebra.TensorProduct.one_def, smul_one_smul]
  let _ := baseWittLieRingModule (K := K) (n := n) (B := B) V
  let _ := baseWittLieModule (K := K) (n := n) (B := B) V
  exact
    { wittInl_lie := fun a v ↦ by
        change ⁅LoopWitt.tmul (wittInl a) 1, v⁆ = (a ⊗ₜ[K] (1 : B)) • v
        exact IsAssociativeLoopWittModule.tmul_wittInl_lie a 1 v }

end BaseRestriction

section WeightModuleBasics

/-- Any nontrivial weight module admits at least one nontrivial Cartan weight space. -/
theorem IsLoopWittWeightModule.exists_nontrivial_weightSpace
    {K : Type*} {n : ℕ} {B : Type*} {V : Type*}
    [CommRing K] [CommRing B] [Algebra K B]
    [AddCommGroup V] [Module K V]
    [LieRingModule (LoopWitt K n B) V] [LieModule K (LoopWitt K n B) V]
    [Nontrivial V] (hwt : IsLoopWittWeightModule K n B V) :
    ∃ lam : Module.Dual K (loopCartan K n B), Nontrivial (LieModule.weightSpace V lam) := by
  rw [isLoopWittWeightModule_def] at hwt
  by_contra! hsub
  have hbot : ∀ lam : Module.Dual K (loopCartan K n B),
      (LieModule.weightSpace V lam).toSubmodule = ⊥ := fun lam ↦ by
    rw [Submodule.eq_bot_iff]
    intro v hv
    have _ := hsub lam
    exact Subtype.ext_iff.mp (Subsingleton.elim (⟨v, hv⟩ : LieModule.weightSpace V lam) 0)
  have htop := hwt.2
  simp only [hbot, iSup_bot] at htop
  exact bot_ne_top htop

end WeightModuleBasics

section AssociativeIdentities

variable {K : Type*} {n : ℕ} {B : Type*} {V : Type*}
  [CommRing K] [CommRing B] [Algebra K B]
  [AddCommGroup V] [Module K V]
  [Module (AddMonoidAlgebra K (Fin n → ℤ) ⊗[K] B) V]
  [IsScalarTower K (AddMonoidAlgebra K (Fin n → ℤ) ⊗[K] B) V]
  [LieRingModule (LoopWitt K n B) V] [LieModule K (LoopWitt K n B) V]
  [IsAssociativeLoopWittModule K n B V]

/-- Basic associative-action identities on `V`. -/
theorem tmul_monomial_lie (r : Fin n → ℤ) (b : B) (v : V) :
    ⁅LoopWitt.monomial (K := K) r b, v⁆ =
      (AddMonoidAlgebra.single r (1 : K) ⊗ₜ[K] b) • v := by
  rw [LoopWitt.monomial_def, wittMonomial_def]
  exact IsAssociativeLoopWittModule.tmul_wittInl_lie (AddMonoidAlgebra.single r (1 : K)) b v

theorem monomial_zero_one_lie (v : V) :
    ⁅LoopWitt.monomial (K := K) (0 : Fin n → ℤ) (1 : B), v⁆ = v := by
  rw [tmul_monomial_lie, ← AddMonoidAlgebra.one_def, ← Algebra.TensorProduct.one_def, one_smul]

theorem monomial_lie_monomial_lie (r s : Fin n → ℤ) (b₁ b₂ : B) (v : V) :
    ⁅LoopWitt.monomial (K := K) r b₁, ⁅LoopWitt.monomial (K := K) s b₂, v⁆⁆ =
      ⁅LoopWitt.monomial (K := K) (r + s) (b₁ * b₂), v⁆ := by
  rw [tmul_monomial_lie, tmul_monomial_lie, tmul_monomial_lie, ← mul_smul,
    Algebra.TensorProduct.tmul_mul_tmul, AddMonoidAlgebra.single_mul_single, mul_one]

end AssociativeIdentities

/-- When $V$ is nontrivial, $B$ is also nontrivial. -/
theorem nontrivial_base_of_nontrivial
    {K : Type*} {n : ℕ} {B : Type*} {V : Type*}
    [CommRing K] [CommRing B] [Algebra K B]
    [AddCommGroup V] [Module K V]
    [Module (AddMonoidAlgebra K (Fin n → ℤ) ⊗[K] B) V]
    [IsScalarTower K (AddMonoidAlgebra K (Fin n → ℤ) ⊗[K] B) V]
    [LieRingModule (LoopWitt K n B) V] [LieModule K (LoopWitt K n B) V]
    [IsAssociativeLoopWittModule K n B V] [Nontrivial V] : Nontrivial B := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  refine ⟨⟨1, 0, fun h10 ↦ hv ?_⟩⟩
  have h1 := monomial_zero_one_lie (K := K) (n := n) (B := B) v
  rw [h10, LoopWitt.monomial_zero_right, zero_lie] at h1
  exact h1.symm

section WeightSpaceStructure

variable {K : Type*} {n : ℕ} {B : Type*} {V : Type*}
  [Field K] [CommRing B] [Algebra K B]
  [AddCommGroup V] [Module K V]
  [Module (AddMonoidAlgebra K (Fin n → ℤ) ⊗[K] B) V]
  [IsScalarTower K (AddMonoidAlgebra K (Fin n → ℤ) ⊗[K] B) V]
  [LieRingModule (LoopWitt K n B) V] [LieModule K (LoopWitt K n B) V]
  [IsAssociativeLoopWittModule K n B V]

/-- Shift of a `loopCartan K n B`-weight space by `LoopWitt.monomial r 1` (Section 3, line 150). -/
theorem monomial_one_lie_mem_weightSpace [Nontrivial B] {α : Fin n → K} {v : V}
    (hv : v ∈ LieModule.weightSpace V (loopCartanWeight K n B α)) (r : Fin n → ℤ) :
    ⁅LoopWitt.monomial (K := K) r (1 : B), v⁆ ∈
      LieModule.weightSpace V (loopCartanWeight K n B (α + fun i ↦ (r i : K))) := by
  rw [LieModule.mem_weightSpace] at hv ⊢
  intro h
  obtain ⟨h₀, hh₀⟩ := (loopCartanEquiv K n B).surjective h
  have hh₀' : h = toLoopCartan K n B h₀ := hh₀.symm.trans (loopCartanEquiv_apply K n B h₀)
  subst hh₀'
  have h1 := hv (toLoopCartan K n B h₀)
  rw [LieSubalgebra.coe_bracket_of_module, coe_toLoopCartan,
    loopCartanWeight_apply_toLoopCartan] at h1 ⊢
  obtain ⟨c, u, hcu⟩ := mem_wittSemiDirectCartan_iff.mp h₀.2
  have hh₀_eq : h₀ = ⟨c • wittMonomial 0 + wittSemiDirectDeriv u 0, hcu ▸ h₀.2⟩ :=
    Subtype.ext hcu.symm
  rw [hh₀_eq, wittCartanWeight_apply_mk, LoopWitt.tmul_add_left, LoopWitt.tmul_smul_left,
    ← LoopWitt.monomial_def, ← LoopWitt.deriv_def] at h1 ⊢
  rw [add_lie, smul_lie]
  have hcomm : ⁅LoopWitt.monomial (K := K) (0 : Fin n → ℤ) (1 : B),
      ⁅LoopWitt.monomial (K := K) r (1 : B), v⁆⁆ =
      ⁅LoopWitt.monomial (K := K) r (1 : B),
        ⁅LoopWitt.monomial (K := K) (0 : Fin n → ℤ) (1 : B), v⁆⁆ := by
    rw [monomial_lie_monomial_lie, monomial_lie_monomial_lie, zero_add, add_zero]
  have hleib : ⁅LoopWitt.deriv u 0 (1 : B), ⁅LoopWitt.monomial (K := K) r (1 : B), v⁆⁆ =
      (u ⬝ᵥ fun i ↦ (r i : K)) • ⁅LoopWitt.monomial (K := K) r (1 : B), v⁆ +
        ⁅LoopWitt.monomial (K := K) r (1 : B), ⁅LoopWitt.deriv u 0 (1 : B), v⁆⁆ := by
    rw [leibniz_lie, LoopWitt.lie_deriv_monomial, zero_add, mul_one, smul_lie]
  rw [hcomm, ← lie_smul, hleib, add_left_comm, ← lie_add]
  have h1' : c • ⁅LoopWitt.monomial (K := K) (0 : Fin n → ℤ) (1 : B), v⁆ +
      ⁅LoopWitt.deriv u 0 (1 : B), v⁆ = (c + u ⬝ᵥ α) • v := by
    rw [← smul_lie, ← add_lie]
    exact h1
  rw [h1', lie_smul, ← add_smul]
  congr 1
  simp only [dotProduct, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  ring

/-- Bijective weight-space shift $t^r \otimes 1 : V_\alpha \xrightarrow{\sim} V_{\alpha + r}$
(Section 3, line 150). -/
noncomputable def loopWittWeightSpaceEquiv [Nontrivial B] (α : Fin n → K) (r : Fin n → ℤ) :
    LieModule.weightSpace V (loopCartanWeight K n B α) ≃ₗ[K]
      LieModule.weightSpace V (loopCartanWeight K n B (α + fun i ↦ (r i : K))) where
  toFun v := ⟨⁅LoopWitt.monomial (K := K) r (1 : B), (v : V)⁆,
    monomial_one_lie_mem_weightSpace v.2 r⟩
  invFun w := ⟨⁅LoopWitt.monomial (K := K) (-r) (1 : B), (w : V)⁆, by
    have h := monomial_one_lie_mem_weightSpace w.2 (-r)
    have h0 : (α + fun i : Fin n ↦ (r i : K)) + (fun i : Fin n ↦ ((-r) i : K)) = α := by
      ext i; simp
    rwa [h0] at h⟩
  left_inv v := by
    apply Subtype.ext
    change ⁅LoopWitt.monomial (K := K) (-r) (1 : B),
      ⁅LoopWitt.monomial (K := K) r (1 : B), (v : V)⁆⁆ = (v : V)
    rw [monomial_lie_monomial_lie, neg_add_cancel, mul_one, monomial_zero_one_lie]
  right_inv w := by
    apply Subtype.ext
    change ⁅LoopWitt.monomial (K := K) r (1 : B),
      ⁅LoopWitt.monomial (K := K) (-r) (1 : B), (w : V)⁆⁆ = (w : V)
    rw [monomial_lie_monomial_lie, add_neg_cancel, mul_one, monomial_zero_one_lie]
  map_add' v₁ v₂ := by ext; exact lie_add _ _ _
  map_smul' c v := by ext; exact lie_smul _ _ _

@[simp] theorem loopWittWeightSpaceEquiv_apply [Nontrivial B] (α : Fin n → K) (r : Fin n → ℤ)
    (v : LieModule.weightSpace V (loopCartanWeight K n B α)) :
    (loopWittWeightSpaceEquiv (V := V) α r v : V) =
      ⁅LoopWitt.monomial (K := K) r (1 : B), (v : V)⁆ := by
  dsimp [loopWittWeightSpaceEquiv]

@[simp] theorem loopWittWeightSpaceEquiv_symm_apply [Nontrivial B] (α : Fin n → K) (r : Fin n → ℤ)
    (w : LieModule.weightSpace V (loopCartanWeight K n B (α + fun i ↦ (r i : K)))) :
    ((loopWittWeightSpaceEquiv (V := V) α r).symm w : V) =
      ⁅LoopWitt.monomial (K := K) (-r) (1 : B), (w : V)⁆ := by
  dsimp [loopWittWeightSpaceEquiv]

/-- Equal finite dimension of all $\mathbb{Z}^n$-shifted weight spaces $V_{\alpha + m}$
(Section 3, line 150). -/
theorem finrank_loopWittWeightSpace_add [Nontrivial B] (α : Fin n → K) (r : Fin n → ℤ) :
    Module.finrank K
        (LieModule.weightSpace V (loopCartanWeight K n B (α + fun i ↦ (r i : K)))) =
      Module.finrank K (LieModule.weightSpace V (loopCartanWeight K n B α)) :=
  (loopWittWeightSpaceEquiv α r).symm.finrank_eq

omit [Module (AddMonoidAlgebra K (Fin n → ℤ) ⊗[K] B) V]
  [IsScalarTower K (AddMonoidAlgebra K (Fin n → ℤ) ⊗[K] B) V]
  [IsAssociativeLoopWittModule K n B V] in
/-- Independence of `loopCartan K n B`-weight spaces in any `LoopWitt K n B`-module over a field
`K`. -/
theorem iSupIndep_weightSpace_loopCartan :
    iSupIndep (fun lam : Module.Dual K (loopCartan K n B) ↦
      (LieModule.weightSpace V lam).toSubmodule) := by
  let W : Module.Dual K (loopCartan K n B) → Submodule K V := fun lam ↦
    (LieModule.weightSpace V lam).toSubmodule
  have hfin : ∀ (S : Finset (Module.Dual K (loopCartan K n B)))
      (lam : Module.Dual K (loopCartan K n B)), lam ∉ S →
      ∀ v : V, v ∈ W lam → v ∈ ⨆ μ ∈ S, W μ → v = 0 := by
    intro S
    induction S using Finset.cons_induction with
    | empty =>
      intro lam _ v _ hvS
      simpa using hvS
    | cons μ S hμS ih =>
      intro lam hlam v hvlam hvS
      have hμ_ne : μ ≠ lam := fun h ↦ hlam (by simp [h])
      obtain ⟨x, hx⟩ : ∃ x : loopCartan K n B, μ x ≠ lam x := by
        by_contra! h
        exact hμ_ne (LinearMap.ext h)
      have hsplit : ⨆ ν ∈ Finset.cons μ S hμS, W ν = W μ ⊔ ⨆ ν ∈ S, W ν := by
        simp [iSup_or, iSup_sup_eq]
      rw [hsplit, Submodule.mem_sup] at hvS
      obtain ⟨w, hw, u, hu, rfl⟩ := hvS
      have hact_w : ⁅x, w⁆ - μ x • w = 0 := by
        have hxw := (LieModule.mem_weightSpace μ w).mp hw x
        rw [hxw, sub_self]
      have hact_u : ⁅x, u⁆ - μ x • u ∈ ⨆ ν ∈ S, W ν := by
        have hinv : ∀ z ∈ ⨆ ν ∈ S, W ν, ⁅x, z⁆ ∈ ⨆ ν ∈ S, W ν := by
          intro z hz
          induction hz using Submodule.iSup_induction' with
          | mem ν z₁ hν =>
            induction hν using Submodule.iSup_induction' with
            | mem hνS z' hz' =>
              have hxz' : ⁅x, z'⁆ = ν x • z' := (LieModule.mem_weightSpace ν z').mp hz' x
              refine Submodule.mem_iSup_of_mem ν (Submodule.mem_iSup_of_mem hνS ?_)
              rw [hxz']
              exact (W ν).smul_mem (ν x) hz'
            | zero => simp
            | add a b _ _ ha hb => rw [lie_add]; exact Submodule.add_mem _ ha hb
          | zero => simp
          | add a b _ _ ha hb => rw [lie_add]; exact Submodule.add_mem _ ha hb
        exact Submodule.sub_mem _ (hinv u hu) (Submodule.smul_mem _ (μ x) hu)
      have hact_lhs : ⁅x, w + u⁆ - μ x • (w + u) = (lam x - μ x) • (w + u) := by
        have hxl := (LieModule.mem_weightSpace lam (w + u)).mp hvlam x
        rw [hxl, ← sub_smul]
      have hact_rhs : ⁅x, w + u⁆ - μ x • (w + u) = ⁅x, u⁆ - μ x • u := by
        rw [lie_add, smul_add]
        calc (⁅x, w⁆ + ⁅x, u⁆) - (μ x • w + μ x • u)
            = (⁅x, w⁆ - μ x • w) + (⁅x, u⁆ - μ x • u) := by abel
          _ = ⁅x, u⁆ - μ x • u := by rw [hact_w, zero_add]
      have hsmul_mem : (lam x - μ x) • (w + u) ∈ ⨆ ν ∈ S, W ν := by
        rw [← hact_lhs, hact_rhs]
        exact hact_u
      have hzero : (lam x - μ x) • (w + u) = 0 :=
        ih lam (fun h ↦ hlam (Finset.mem_cons_of_mem h)) ((lam x - μ x) • (w + u))
          ((W lam).smul_mem _ hvlam) hsmul_mem
      exact (smul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr (Ne.symm hx))
  rw [iSupIndep_def]
  intro lam
  rw [Submodule.disjoint_def]
  intro v hvlam hvrest
  have hrest_eq : (⨆ (μ : Module.Dual K (loopCartan K n B)) (_ : μ ≠ lam), W μ) =
      ⨆ (S : {S : Finset (Module.Dual K (loopCartan K n B)) // lam ∉ S}),
        ⨆ μ ∈ S.1, W μ := by
    apply le_antisymm
    · refine iSup₂_le fun μ hμ ↦ ?_
      refine le_iSup_of_le ⟨{μ}, by simp [Ne.symm hμ]⟩ ?_
      exact le_iSup₂_of_le μ (by simp) le_rfl
    · refine iSup_le fun S ↦ iSup₂_le fun μ hμS ↦ ?_
      exact le_iSup₂_of_le μ (fun h ↦ S.2 (h ▸ hμS)) le_rfl
  rw [hrest_eq] at hvrest
  have hdir_fin : Directed (· ≤ ·)
      (fun S : {S : Finset (Module.Dual K (loopCartan K n B)) // lam ∉ S} ↦
        ⨆ μ ∈ S.1, W μ) := by
    classical
    intro S₁ S₂
    refine ⟨⟨S₁.1 ∪ S₂.1, by simp [S₁.2, S₂.2]⟩, ?_, ?_⟩
    · exact iSup₂_le fun μ hμ ↦ le_iSup₂_of_le μ (Finset.mem_union_left _ hμ) le_rfl
    · exact iSup₂_le fun μ hμ ↦ le_iSup₂_of_le μ (Finset.mem_union_right _ hμ) le_rfl
  have : Nonempty {S : Finset (Module.Dual K (loopCartan K n B)) // lam ∉ S} :=
    ⟨⟨∅, Finset.notMem_empty lam⟩⟩
  obtain ⟨S, hvS⟩ := (Submodule.mem_iSup_of_directed _ hdir_fin).mp hvrest
  exact hfin S.1 lam S.2 v hvlam hvS

/-- For an irreducible associative $\tau$-module $V$ with at least one nonzero Cartan weight space,
there exists $\alpha \in K^n$ such that $V = \bigoplus_{m \in \mathbb{Z}^n} V_{\alpha + m}$
(Section 3, line 150). -/
theorem exists_alpha_isInternal_loopWittWeightSpace [CharZero K]
    [LieModule.IsIrreducible K (LoopWitt K n B) V]
    (hwt : ∃ lam : Module.Dual K (loopCartan K n B), Nontrivial (LieModule.weightSpace V lam)) :
    have _ : Nontrivial V := LieModule.nontrivial_of_isIrreducible K (LoopWitt K n B) V
    have _ : Nontrivial B := nontrivial_base_of_nontrivial (K := K) (n := n) (V := V)
    ∃ α : Fin n → K,
      DirectSum.IsInternal
        (fun m : Fin n → ℤ ↦
          LieModule.weightSpace V (loopCartanWeight K n B (α + fun i ↦ (m i : K)))) := by
  have _ : Nontrivial V := LieModule.nontrivial_of_isIrreducible K (LoopWitt K n B) V
  have _ : Nontrivial B := nontrivial_base_of_nontrivial (K := K) (n := n) (V := V)
  obtain ⟨lam, hlam⟩ := hwt
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : LieModule.weightSpace V lam)
  have hv₀_ne : (v₀ : V) ≠ 0 := Subtype.coe_ne_coe.mpr hv₀
  let α : Fin n → K := fun i ↦
    lam (toLoopCartan K n B
      ⟨wittSemiDirectBasisDeriv i 0, wittSemiDirectBasisDeriv_zero_mem_wittSemiDirectCartan i⟩)
  have hlam_eq : lam = loopCartanWeight K n B α := by
    have hcoe_add : ∀ x y : loopCartan K n B,
        ((x + y : loopCartan K n B) : LoopWitt K n B) =
          (x : LoopWitt K n B) + (y : LoopWitt K n B) := fun _ _ ↦ rfl
    apply (loopCartanEquiv K n B).toLinearEquiv.dualMap.injective
    ext h
    obtain ⟨c, u, hcu⟩ := mem_wittSemiDirectCartan_iff.mp h.2
    have hh : h = ⟨c • wittMonomial 0 + wittSemiDirectDeriv u 0, hcu ▸ h.2⟩ := Subtype.ext hcu.symm
    have h0_val : lam (toLoopCartan K n B
        ⟨wittMonomial 0, wittMonomial_zero_mem_wittSemiDirectCartan K n⟩) = 1 := by
      have hact := (LieModule.mem_weightSpace lam (v₀ : V)).mp v₀.2
        (toLoopCartan K n B ⟨wittMonomial 0, wittMonomial_zero_mem_wittSemiDirectCartan K n⟩)
      rw [LieSubalgebra.coe_bracket_of_module, coe_toLoopCartan, ← LoopWitt.monomial_def,
        monomial_zero_one_lie] at hact
      exact smul_left_injective K hv₀_ne (hact.symm.trans (one_smul K (v₀ : V)).symm)
    have hu_val : lam (toLoopCartan K n B
        ⟨wittSemiDirectDeriv u 0, wittSemiDirectDeriv_zero_mem_wittSemiDirectCartan u⟩) =
        u ⬝ᵥ α := by
      have hsplit : toLoopCartan K n B
          ⟨wittSemiDirectDeriv u 0, wittSemiDirectDeriv_zero_mem_wittSemiDirectCartan u⟩ =
          ∑ i : Fin n, u i • toLoopCartan K n B
            ⟨wittSemiDirectBasisDeriv i 0,
              wittSemiDirectBasisDeriv_zero_mem_wittSemiDirectCartan i⟩ := by
        apply Subtype.ext
        have h1 : (toLoopCartan K n B
            ⟨wittSemiDirectDeriv u 0, wittSemiDirectDeriv_zero_mem_wittSemiDirectCartan u⟩ :
            LoopWitt K n B) = LoopWitt.tmul (wittSemiDirectDeriv u 0) (1 : B) :=
          coe_toLoopCartan K n B _
        rw [h1, wittSemiDirectDeriv_eq_sum]
        induction (Finset.univ : Finset (Fin n)) using Finset.cons_induction with
        | empty =>
          change LoopWitt.tmul (0 : wittSemiDirect K n) (1 : B) = (0 : LoopWitt K n B)
          exact LoopWitt.tmul_zero_left (1 : B)
        | cons i s _ ih =>
          rw [Finset.sum_cons, Finset.sum_cons, hcoe_add,
            LoopWitt.tmul_add_left, SetLike.val_smul, LoopWitt.tmul_smul_left,
            coe_toLoopCartan, ih]
      rw [hsplit, _root_.map_sum]
      simp only [dotProduct, α, _root_.map_smul, smul_eq_mul]
    change lam (loopCartanEquiv K n B h) = loopCartanWeight K n B α (loopCartanEquiv K n B h)
    rw [loopCartanEquiv_apply, loopCartanWeight_apply_toLoopCartan, hh, wittCartanWeight_apply_mk]
    have hdecomp : toLoopCartan K n B
        ⟨c • wittMonomial 0 + wittSemiDirectDeriv u 0, hcu ▸ h.2⟩ =
        c • toLoopCartan K n B ⟨wittMonomial 0, wittMonomial_zero_mem_wittSemiDirectCartan K n⟩ +
          toLoopCartan K n B ⟨wittSemiDirectDeriv u 0,
            wittSemiDirectDeriv_zero_mem_wittSemiDirectCartan u⟩ := by
      apply Subtype.ext
      rw [hcoe_add, SetLike.val_smul, coe_toLoopCartan, coe_toLoopCartan,
        coe_toLoopCartan, LoopWitt.tmul_add_left, LoopWitt.tmul_smul_left]
    rw [hdecomp, map_add, _root_.map_smul, smul_eq_mul, h0_val, mul_one, hu_val]
  refine ⟨α, ?_⟩
  let W : (Fin n → ℤ) → Submodule K V := fun m ↦
    (LieModule.weightSpace V (loopCartanWeight K n B (α + fun i ↦ (m i : K)))).toSubmodule
  have hind : iSupIndep W := by
    have hdisj := iSupIndep_weightSpace_loopCartan (K := K) (n := n) (B := B) (V := V)
    exact hdisj.comp (fun m₁ m₂ hEq ↦ by
      have h1 := loopCartanWeight_injective K n B hEq
      ext i
      have h2 := congrFun h1 i
      simp only [Pi.add_apply, add_right_inj, Int.cast_inj] at h2
      exact h2)
  change DirectSum.IsInternal W
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨hind, ?_⟩
  let S : LieSubmodule K (LoopWitt K n B) V :=
    { toSubmodule := ⨆ m : Fin n → ℤ, W m
      lie_mem := fun {x w} hw ↦ by
        induction x using LoopWitt.induction_on with
        | zero => simp
        | add x₁ x₂ hx₁ hx₂ => rw [add_lie]; exact Submodule.add_mem _ hx₁ hx₂
        | tmul X b =>
          induction hw using Submodule.iSup_induction' with
          | mem m u hu =>
            have hdecompX : X = wittInl X.left + wittInr X.right := by ext <;> simp
            rw [hdecompX, LoopWitt.tmul_add_left, add_lie]
            refine Submodule.add_mem _ ?_ ?_
            · induction X.left using AddMonoidAlgebra.induction_linear with
              | zero =>
                rw [wittInl_zero, LoopWitt.tmul_zero_left, zero_lie]
                exact Submodule.zero_mem _
              | add a₁ a₂ ha₁ ha₂ =>
                rw [wittInl_add, LoopWitt.tmul_add_left, add_lie]
                exact Submodule.add_mem _ ha₁ ha₂
              | single r c =>
                rw [show AddMonoidAlgebra.single r c = c • AddMonoidAlgebra.single r (1 : K) by
                  rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one], wittInl_smul,
                  LoopWitt.tmul_smul_left, smul_lie, ← wittMonomial_def, ← LoopWitt.monomial_def]
                refine Submodule.smul_mem _ c ?_
                have hmem_mr : ⁅LoopWitt.monomial (K := K) r b, u⁆ ∈ W (m + r) := by
                  change ⁅LoopWitt.monomial (K := K) r b, u⁆ ∈
                    LieModule.weightSpace V (loopCartanWeight K n B (α + fun i ↦ ((m + r) i : K)))
                  rw [LieModule.mem_weightSpace]
                  intro h
                  obtain ⟨h₀, hh₀⟩ := (loopCartanEquiv K n B).surjective h
                  have hh₀' : h = toLoopCartan K n B h₀ :=
                    hh₀.symm.trans (loopCartanEquiv_apply K n B h₀)
                  subst hh₀'
                  have h1 := (LieModule.mem_weightSpace _ _).mp hu (toLoopCartan K n B h₀)
                  rw [LieSubalgebra.coe_bracket_of_module, coe_toLoopCartan,
                    loopCartanWeight_apply_toLoopCartan] at h1 ⊢
                  obtain ⟨c₀, u₀, hcu₀⟩ := mem_wittSemiDirectCartan_iff.mp h₀.2
                  have hh₀_eq : h₀ = ⟨c₀ • wittMonomial 0 + wittSemiDirectDeriv u₀ 0,
                      hcu₀ ▸ h₀.2⟩ := Subtype.ext hcu₀.symm
                  rw [hh₀_eq, wittCartanWeight_apply_mk, LoopWitt.tmul_add_left,
                    LoopWitt.tmul_smul_left, ← LoopWitt.monomial_def, ← LoopWitt.deriv_def] at h1 ⊢
                  rw [add_lie, smul_lie]
                  have hcomm : ⁅LoopWitt.monomial (K := K) (0 : Fin n → ℤ) (1 : B),
                      ⁅LoopWitt.monomial (K := K) r b, u⁆⁆ =
                      ⁅LoopWitt.monomial (K := K) r b,
                        ⁅LoopWitt.monomial (K := K) (0 : Fin n → ℤ) (1 : B), u⁆⁆ := by
                    rw [monomial_lie_monomial_lie, monomial_lie_monomial_lie, zero_add, add_zero,
                      one_mul, mul_one]
                  have hleib : ⁅LoopWitt.deriv u₀ 0 (1 : B),
                      ⁅LoopWitt.monomial (K := K) r b, u⁆⁆ =
                      (u₀ ⬝ᵥ fun i ↦ (r i : K)) • ⁅LoopWitt.monomial (K := K) r b, u⁆ +
                        ⁅LoopWitt.monomial (K := K) r b, ⁅LoopWitt.deriv u₀ 0 (1 : B), u⁆⁆ := by
                    rw [leibniz_lie, LoopWitt.lie_deriv_monomial, zero_add, one_mul, smul_lie]
                  rw [hcomm, ← lie_smul, hleib, add_left_comm, ← lie_add]
                  have h1' : c₀ • ⁅LoopWitt.monomial (K := K) (0 : Fin n → ℤ) (1 : B), u⁆ +
                      ⁅LoopWitt.deriv u₀ 0 (1 : B), u⁆ =
                      (c₀ + u₀ ⬝ᵥ (α + fun i ↦ (m i : K))) • u := by
                    rw [← smul_lie, ← add_lie]
                    exact h1
                  rw [h1', lie_smul, ← add_smul]
                  congr 1
                  simp only [dotProduct, Pi.add_apply, Int.cast_add, mul_add,
                    Finset.sum_add_distrib]
                  ring
                exact Submodule.mem_iSup_of_mem (m + r) hmem_mr
            · rw [eq_sum_smul_wittBasisDeriv_zero X.right]
              have hsum : ∀ F : Finset (Fin n),
                  ⁅LoopWitt.tmul (wittInr (∑ i ∈ F,
                      (AddMonoidAlgebra.single (-Pi.single i 1 : Fin n → ℤ) (1 : K) *
                        X.right (AddMonoidAlgebra.single (Pi.single i 1 : Fin n → ℤ) 1)) •
                        wittBasisDeriv (K := K) i 0)) b, u⁆ ∈
                    ⨆ k : Fin n → ℤ, W k := fun F ↦ by
                induction F using Finset.cons_induction with
                | empty =>
                  rw [Finset.sum_empty, wittInr_zero, LoopWitt.tmul_zero_left, zero_lie]
                  exact Submodule.zero_mem _
                | cons i F _ ih =>
                  rw [Finset.sum_cons, wittInr_add, LoopWitt.tmul_add_left, add_lie]
                  refine Submodule.add_mem _ ?_ ih
                  set g : AddMonoidAlgebra K (Fin n → ℤ) :=
                    AddMonoidAlgebra.single (-Pi.single i 1 : Fin n → ℤ) (1 : K) *
                      X.right (AddMonoidAlgebra.single (Pi.single i 1 : Fin n → ℤ) 1)
                  induction g using AddMonoidAlgebra.induction_linear with
                  | zero =>
                    rw [zero_smul, wittInr_zero, LoopWitt.tmul_zero_left, zero_lie]
                    exact Submodule.zero_mem _
                  | add f₁ f₂ hf₁ hf₂ =>
                    rw [add_smul, wittInr_add, LoopWitt.tmul_add_left, add_lie]
                    exact Submodule.add_mem _ hf₁ hf₂
                  | single r c =>
                    have hsingle : (AddMonoidAlgebra.single r c) • wittBasisDeriv (K := K) i 0 =
                        c • wittDeriv (Pi.single i (1 : K)) r := by
                      rw [show AddMonoidAlgebra.single r c =
                            c • AddMonoidAlgebra.single r (1 : K) by
                          rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one], smul_assoc,
                        single_smul_wittBasisDeriv, add_zero, one_smul, wittBasisDeriv_def]
                    rw [hsingle, wittInr_smul, LoopWitt.tmul_smul_left, smul_lie,
                      ← wittSemiDirectDeriv_def, ← LoopWitt.deriv_def]
                    refine Submodule.smul_mem _ c ?_
                    have hmem_mr :
                        ⁅LoopWitt.deriv (Pi.single i (1 : K)) r b, u⁆ ∈ W (m + r) := by
                      change ⁅LoopWitt.deriv (Pi.single i (1 : K)) r b, u⁆ ∈
                        LieModule.weightSpace V
                          (loopCartanWeight K n B (α + fun j ↦ ((m + r) j : K)))
                      rw [LieModule.mem_weightSpace]
                      intro h
                      obtain ⟨h₀, hh₀⟩ := (loopCartanEquiv K n B).surjective h
                      have hh₀' : h = toLoopCartan K n B h₀ :=
                        hh₀.symm.trans (loopCartanEquiv_apply K n B h₀)
                      subst hh₀'
                      have h1 := (LieModule.mem_weightSpace _ _).mp hu (toLoopCartan K n B h₀)
                      rw [LieSubalgebra.coe_bracket_of_module, coe_toLoopCartan,
                        loopCartanWeight_apply_toLoopCartan] at h1 ⊢
                      obtain ⟨c₀, u₀, hcu₀⟩ := mem_wittSemiDirectCartan_iff.mp h₀.2
                      have hh₀_eq : h₀ = ⟨c₀ • wittMonomial 0 + wittSemiDirectDeriv u₀ 0,
                          hcu₀ ▸ h₀.2⟩ := Subtype.ext hcu₀.symm
                      rw [hh₀_eq, wittCartanWeight_apply_mk, LoopWitt.tmul_add_left,
                        LoopWitt.tmul_smul_left, ← LoopWitt.monomial_def,
                        ← LoopWitt.deriv_def] at h1 ⊢
                      rw [add_lie, smul_lie]
                      have hcomm : ⁅LoopWitt.monomial (K := K) (0 : Fin n → ℤ) (1 : B),
                          ⁅LoopWitt.deriv (Pi.single i (1 : K)) r b, u⁆⁆ =
                          ⁅LoopWitt.deriv (Pi.single i (1 : K)) r b,
                            ⁅LoopWitt.monomial (K := K) (0 : Fin n → ℤ) (1 : B), u⁆⁆ := by
                        rw [leibniz_lie, LoopWitt.lie_monomial_deriv]
                        have hdot0 : ((Pi.single i (1 : K)) ⬝ᵥ fun j ↦ ((0 : Fin n → ℤ) j : K)) =
                            0 := by
                          simp
                        rw [hdot0, zero_smul, neg_zero, zero_lie, zero_add]
                      have hleib : ⁅LoopWitt.deriv u₀ 0 (1 : B),
                          ⁅LoopWitt.deriv (Pi.single i (1 : K)) r b, u⁆⁆ =
                          (u₀ ⬝ᵥ fun j ↦ (r j : K)) •
                              ⁅LoopWitt.deriv (Pi.single i (1 : K)) r b, u⁆ +
                            ⁅LoopWitt.deriv (Pi.single i (1 : K)) r b,
                              ⁅LoopWitt.deriv u₀ 0 (1 : B), u⁆⁆ := by
                        rw [leibniz_lie, LoopWitt.lie_deriv, zero_add, one_mul]
                        have hdot0 : ((Pi.single i (1 : K)) ⬝ᵥ fun j ↦ ((0 : Fin n → ℤ) j : K)) =
                            0 := by
                          simp
                        rw [hdot0, zero_smul, sub_zero, LoopWitt.deriv_smul_left, smul_lie]
                      rw [hcomm, ← lie_smul, hleib, add_left_comm, ← lie_add]
                      have h1' : c₀ • ⁅LoopWitt.monomial (K := K) (0 : Fin n → ℤ) (1 : B), u⁆ +
                          ⁅LoopWitt.deriv u₀ 0 (1 : B), u⁆ =
                          (c₀ + u₀ ⬝ᵥ (α + fun j ↦ (m j : K))) • u := by
                        rw [← smul_lie, ← add_lie]
                        exact h1
                      rw [h1', lie_smul, ← add_smul]
                      congr 1
                      simp only [dotProduct, Pi.add_apply, Int.cast_add, mul_add,
                        Finset.sum_add_distrib]
                      ring
                    exact Submodule.mem_iSup_of_mem (m + r) hmem_mr
              have heq_univ :
                  (∑ i : Fin n,
                    (AddMonoidAlgebra.single (-Pi.single i 1 : Fin n → ℤ) (1 : K) *
                      X.right (AddMonoidAlgebra.single (Pi.single i 1 : Fin n → ℤ) 1)) •
                      wittBasisDeriv (K := K) i 0) =
                  ∑ i ∈ Finset.univ,
                    (AddMonoidAlgebra.single (-Pi.single i 1 : Fin n → ℤ) (1 : K) *
                      X.right (AddMonoidAlgebra.single (Pi.single i 1 : Fin n → ℤ) 1)) •
                      wittBasisDeriv (K := K) i 0 := rfl
              rw [heq_univ]
              exact hsum Finset.univ
          | zero => simp
          | add u₁ u₂ _ _ hu₁ hu₂ => rw [lie_add]; exact Submodule.add_mem _ hu₁ hu₂ }
  have hS_ne : S ≠ ⊥ := by
    intro hbot
    have hv₀_mem : (v₀ : V) ∈ S := by
      have hv₀_0 : (v₀ : V) ∈ W 0 := by
        change (v₀ : V) ∈ LieModule.weightSpace V
          (loopCartanWeight K n B (α + fun i ↦ ((0 : Fin n → ℤ) i : K)))
        have h0 : α + (fun i : Fin n ↦ ((0 : Fin n → ℤ) i : K)) = α := by ext; simp
        rw [h0, ← hlam_eq]
        exact v₀.2
      exact Submodule.mem_iSup_of_mem 0 hv₀_0
    rw [hbot, LieSubmodule.mem_bot] at hv₀_mem
    exact hv₀_ne hv₀_mem
  have hS_top : S = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top S).resolve_left hS_ne
  exact congrArg LieSubmodule.toSubmodule hS_top

end WeightSpaceStructure

end Papers.arxiv_2105_03722
