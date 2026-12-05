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

public import Papers.arxiv_2105_03722.CentralAndD

/-!
# Subalgebras $D_1$, $D_2$, and Shift-Augmentation Submodule $W$

This module formalizes lines 187–252 and Proposition 2.1(1),(2),(4) (``) of
Chakraborty and Eswara Rao (`arXiv:2105.03722v1`):

* The endomorphisms $T_1(u, r, b_1, b_2) = t^{-r} b_1 D(u, r) b_2 - D(u, 0) b_1 b_2 \in
  \mathrm{End}_K(V)$ (`T1Op`) and the Lie subalgebra $D_1 = \mathrm{span}_K \{T_1(u, r, b_1, b_2)\}$
  (`D1Subalg`), with its Lie bracket formula (`lie_T1Op`) and $[D, D] \subseteq D_1$
  (`derivedSeries_DSubalg_le_D1Subalg`, Proposition 2.1(1)).
* Invariance and irreducibility of $V_\alpha$ under `D1Subalg`
  (`isIrreducible_weightSpace_D1Subalg`, Proposition 2.1(4)).
* The elements $I(u, r, b_1, b_2) = \psi(b_1) D(u, r) b_2 - D(u, 0) b_1 b_2 \in \tau$ (`IElem`)
  and the Lie subalgebra $D_2 = \mathrm{span}_K \{I(u, r, b_1, b_2)\}$ (`D2Subalg`), with its
  Lie bracket formula (`lie_IElem`, Proposition 2.1(2)).
* The shift-augmentation submodule $W = \mathrm{span}_K \{t^r v - v : v \in V, r \in \mathbb{Z}^n\}$
  (`shiftAugSubmodule`).
-/

public section

namespace Papers.arxiv_2105_03722

open Derivation
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

section T1OpBasic

variable {K : Type*} {n : ℕ} {B : Type*} {V : Type*}
  [CommRing K] [CommRing B] [Algebra K B]
  [AddCommGroup V] [Module K V]
  [LieRingModule (LoopWitt K n B) V] [LieModule K (LoopWitt K n B) V]

/-- The endomorphism $T_1(u, r, b_1, b_2) = t^{-r} b_1 D(u, r) b_2 - D(u, 0) b_1 b_2 \in
\mathrm{End}_K(V)$ (Section 3, line 187). -/
noncomputable def T1Op (u : Fin n → K) (r : Fin n → ℤ) (b₁ b₂ : B) : Module.End K V where
  toFun v := TOp4 u r b₁ b₂ v - ⁅LoopWitt.deriv u 0 (b₁ * b₂), v⁆
  map_add' v₁ v₂ := by rw [_root_.map_add, lie_add, add_sub_add_comm]
  map_smul' c v := by rw [_root_.map_smul, lie_smul, smul_sub]; rfl

@[simp] theorem T1Op_apply (u : Fin n → K) (r : Fin n → ℤ) (b₁ b₂ : B) (v : V) :
    T1Op u r b₁ b₂ v = TOp4 u r b₁ b₂ v - ⁅LoopWitt.deriv u 0 (b₁ * b₂), v⁆ := by
  rfl

theorem T1Op_zero_left (r : Fin n → ℤ) (b₁ b₂ : B) :
    T1Op (V := V) (0 : Fin n → K) r b₁ b₂ = 0 := by
  ext v; simp [T1Op_apply, TOp4_zero_left]

theorem T1Op_add_left (u v : Fin n → K) (r : Fin n → ℤ) (b₁ b₂ : B) :
    T1Op (V := V) (u + v) r b₁ b₂ = T1Op u r b₁ b₂ + T1Op v r b₁ b₂ := by
  ext x
  simp only [T1Op_apply, TOp4_add_left, LoopWitt.deriv_add_left, add_lie, LinearMap.add_apply]
  abel

theorem T1Op_smul_left (c : K) (u : Fin n → K) (r : Fin n → ℤ) (b₁ b₂ : B) :
    T1Op (V := V) (c • u) r b₁ b₂ = c • T1Op u r b₁ b₂ := by
  ext x
  simp only [T1Op_apply, TOp4_smul_left, LoopWitt.deriv_smul_left, smul_lie,
    LinearMap.smul_apply, smul_sub]

end T1OpBasic

section D1AndD2Subalgebras

variable {K : Type*} {n : ℕ} {B : Type*} {V : Type*}
  [CommRing K] [CommRing B] [Algebra K B]
  [AddCommGroup V] [Module K V]
  [Module (AddMonoidAlgebra K (Fin n → ℤ) ⊗[K] B) V]
  [IsScalarTower K (AddMonoidAlgebra K (Fin n → ℤ) ⊗[K] B) V]
  [LieRingModule (LoopWitt K n B) V] [LieModule K (LoopWitt K n B) V]
  [IsAssociativeLoopWittModule K n B V]

/-- Relation between `[TOp4, TOp4]` and `T1Op` (Proposition 2.1(1), lines 210–220). -/
theorem lie_TOp4_eq_T1Op (u v : Fin n → K) (r s : Fin n → ℤ) (b₁ b₂ b₃ b₄ : B) :
    ⁅TOp4 (V := V) u r b₁ b₂, TOp4 (V := V) v s b₃ b₄⁆ =
      T1Op (V := V) ((u ⬝ᵥ fun i ↦ (s i : K)) • v - (v ⬝ᵥ fun i ↦ (r i : K)) • u)
          (r + s) (b₁ * b₃) (b₂ * b₄) -
        (u ⬝ᵥ fun i ↦ (s i : K)) • T1Op (V := V) v s (b₁ * b₂ * b₃) b₄ +
        (v ⬝ᵥ fun i ↦ (r i : K)) • T1Op (V := V) u r (b₁ * b₃ * b₄) b₂ := by
  rw [lie_TOp4]
  ext x
  simp only [T1Op_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply]
  have hb1 : (b₁ * b₃) * (b₂ * b₄) = b₁ * b₂ * b₃ * b₄ := by ring
  have hb2 : (b₁ * b₂ * b₃) * b₄ = b₁ * b₂ * b₃ * b₄ := rfl
  have hb3 : (b₁ * b₃ * b₄) * b₂ = b₁ * b₂ * b₃ * b₄ := by ring
  rw [hb1, hb2, hb3]
  have hder_sub : ∀ (a b : Fin n → K) (t : Fin n → ℤ) (c : B),
      LoopWitt.deriv (a - b) t c = LoopWitt.deriv a t c - LoopWitt.deriv b t c := fun a b t c ↦ by
    rw [sub_eq_add_neg, LoopWitt.deriv_add_left, LoopWitt.deriv_neg_left, sub_eq_add_neg]
  rw [hder_sub, LoopWitt.deriv_smul_left, LoopWitt.deriv_smul_left, sub_lie, smul_lie, smul_lie]
  simp only [smul_sub]
  abel

/-- **Proposition 2.1(1)** (`` of `arXiv:2105.03722`): Lie bracket of
$T_1(u, r, b_1, b_2)$ and $T_1(v, s, b_3, b_4)$ in $\mathrm{End}_K(V)$. -/
theorem lie_T1Op (u v : Fin n → K) (r s : Fin n → ℤ) (b₁ b₂ b₃ b₄ : B) :
    ⁅T1Op (V := V) u r b₁ b₂, T1Op (V := V) v s b₃ b₄⁆ =
      T1Op (V := V) ((u ⬝ᵥ fun i ↦ (s i : K)) • v - (v ⬝ᵥ fun i ↦ (r i : K)) • u)
          (r + s) (b₁ * b₃) (b₂ * b₄) -
        (u ⬝ᵥ fun i ↦ (s i : K)) • T1Op (V := V) v s b₃ (b₁ * b₂ * b₄) +
        (v ⬝ᵥ fun i ↦ (r i : K)) • T1Op (V := V) u r b₁ (b₂ * b₃ * b₄) := by
  ext x
  rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
    LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply]
  simp only [T1Op_apply]
  have h1 : ⁅LoopWitt.deriv u 0 (b₁ * b₂), TOp4 v s b₃ b₄ x⁆ =
      -(u ⬝ᵥ fun i ↦ (s i : K)) • TOp4 v s (b₁ * b₂ * b₃) b₄ x +
        (u ⬝ᵥ fun i ↦ (s i : K)) • TOp4 v s b₃ (b₁ * b₂ * b₄) x +
        TOp4 v s b₃ b₄ ⁅LoopWitt.deriv u 0 (b₁ * b₂), x⁆ := by
    simp only [TOp4_apply]
    rw [leibniz_lie, LoopWitt.lie_deriv_monomial, zero_add, smul_lie,
      leibniz_lie (LoopWitt.deriv u 0 (b₁ * b₂)) (LoopWitt.deriv v s b₄) x,
      LoopWitt.lie_deriv, zero_add]
    have hdot0 : (v ⬝ᵥ fun i ↦ ((0 : Fin n → ℤ) i : K)) = 0 := by simp
    rw [hdot0, zero_smul, sub_zero, LoopWitt.deriv_smul_left, smul_lie, lie_add, lie_smul]
    have hu_neg : (u ⬝ᵥ fun i ↦ ((-s) i : K)) = -(u ⬝ᵥ fun i ↦ (s i : K)) := by
      simp [dotProduct, Finset.sum_neg_distrib]
    have hb1 : b₁ * b₂ * b₃ = b₁ * b₂ * b₃ := rfl
    have hb2 : b₁ * b₂ * b₄ = b₁ * b₂ * b₄ := rfl
    rw [hu_neg, neg_smul, hb1, hb2]
    abel
  have h2 : ⁅LoopWitt.deriv v 0 (b₃ * b₄), TOp4 u r b₁ b₂ x⁆ =
      -(v ⬝ᵥ fun i ↦ (r i : K)) • TOp4 u r (b₁ * b₃ * b₄) b₂ x +
        (v ⬝ᵥ fun i ↦ (r i : K)) • TOp4 u r b₁ (b₂ * b₃ * b₄) x +
        TOp4 u r b₁ b₂ ⁅LoopWitt.deriv v 0 (b₃ * b₄), x⁆ := by
    simp only [TOp4_apply]
    rw [leibniz_lie, LoopWitt.lie_deriv_monomial, zero_add, smul_lie,
      leibniz_lie (LoopWitt.deriv v 0 (b₃ * b₄)) (LoopWitt.deriv u r b₂) x,
      LoopWitt.lie_deriv, zero_add]
    have hdot0 : (u ⬝ᵥ fun i ↦ ((0 : Fin n → ℤ) i : K)) = 0 := by simp
    rw [hdot0, zero_smul, sub_zero, LoopWitt.deriv_smul_left, smul_lie, lie_add, lie_smul]
    have hv_neg : (v ⬝ᵥ fun i ↦ ((-r) i : K)) = -(v ⬝ᵥ fun i ↦ (r i : K)) := by
      simp [dotProduct, Finset.sum_neg_distrib]
    have hb1 : b₃ * b₄ * b₁ = b₁ * b₃ * b₄ := by ring
    have hb2 : b₃ * b₄ * b₂ = b₂ * b₃ * b₄ := by ring
    rw [hv_neg, hb1, hb2]
    simp only [neg_smul]
    abel
  have h3 : ⁅LoopWitt.deriv u 0 (b₁ * b₂), ⁅LoopWitt.deriv v 0 (b₃ * b₄), x⁆⁆ =
      ⁅LoopWitt.deriv v 0 (b₃ * b₄), ⁅LoopWitt.deriv u 0 (b₁ * b₂), x⁆⁆ := by
    rw [leibniz_lie, LoopWitt.lie_deriv]
    have hdot0 : ∀ w : Fin n → K, (w ⬝ᵥ fun i ↦ ((0 : Fin n → ℤ) i : K)) = 0 := fun _ ↦ by simp
    rw [hdot0, hdot0, zero_smul, zero_smul, sub_zero, LoopWitt.deriv_zero_left, zero_lie,
      zero_add]
  have h4 := congrArg (fun f : Module.End K V ↦ f x)
    (lie_TOp4_eq_T1Op (V := V) u v r s b₁ b₂ b₃ b₄)
  rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
    LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply] at h4
  simp only [T1Op_apply] at h4
  have hb_rhs1 : b₁ * b₃ * (b₂ * b₄) = b₁ * b₂ * b₃ * b₄ := by ring
  have hb_rhs2 : b₃ * (b₁ * b₂ * b₄) = b₁ * b₂ * b₃ * b₄ := by ring
  have hb_rhs3 : b₁ * (b₂ * b₃ * b₄) = b₁ * b₂ * b₃ * b₄ := by ring
  have hb_h4 : b₁ * b₃ * b₄ * b₂ = b₁ * b₂ * b₃ * b₄ := by ring
  rw [hb_rhs1] at h4 ⊢
  rw [hb_rhs2, hb_rhs3]
  rw [hb_h4] at h4
  calc (TOp4 u r b₁ b₂ (TOp4 v s b₃ b₄ x - ⁅LoopWitt.deriv v 0 (b₃ * b₄), x⁆) -
          ⁅LoopWitt.deriv u 0 (b₁ * b₂),
            TOp4 v s b₃ b₄ x - ⁅LoopWitt.deriv v 0 (b₃ * b₄), x⁆⁆) -
        (TOp4 v s b₃ b₄ (TOp4 u r b₁ b₂ x - ⁅LoopWitt.deriv u 0 (b₁ * b₂), x⁆) -
          ⁅LoopWitt.deriv v 0 (b₃ * b₄),
            TOp4 u r b₁ b₂ x - ⁅LoopWitt.deriv u 0 (b₁ * b₂), x⁆⁆)
      = (TOp4 u r b₁ b₂ (TOp4 v s b₃ b₄ x) - TOp4 v s b₃ b₄ (TOp4 u r b₁ b₂ x)) -
          (⁅LoopWitt.deriv u 0 (b₁ * b₂), TOp4 v s b₃ b₄ x⁆ -
            TOp4 v s b₃ b₄ ⁅LoopWitt.deriv u 0 (b₁ * b₂), x⁆) +
          (⁅LoopWitt.deriv v 0 (b₃ * b₄), TOp4 u r b₁ b₂ x⁆ -
            TOp4 u r b₁ b₂ ⁅LoopWitt.deriv v 0 (b₃ * b₄), x⁆) +
          (⁅LoopWitt.deriv u 0 (b₁ * b₂), ⁅LoopWitt.deriv v 0 (b₃ * b₄), x⁆⁆ -
            ⁅LoopWitt.deriv v 0 (b₃ * b₄), ⁅LoopWitt.deriv u 0 (b₁ * b₂), x⁆⁆) := by
        rw [_root_.map_sub, _root_.map_sub, lie_sub, lie_sub]
        abel
    _ = _ := by
        rw [h4, h1, h2, h3]
        simp only [smul_sub, neg_smul]
        abel

end D1AndD2Subalgebras

/-- The Lie subalgebra $D_1 = \mathrm{span}_K \{T_1(u, r, b_1, b_2)\} \le \mathrm{End}_K(V)$
(Section 3, line 188 and Proposition 2.1(1)). -/
noncomputable def D1Subalg (K : Type*) (n : ℕ) (B : Type*) (V : Type*)
    [CommRing K] [CommRing B] [Algebra K B]
    [AddCommGroup V] [Module K V]
    [Module (AddMonoidAlgebra K (Fin n → ℤ) ⊗[K] B) V]
    [IsScalarTower K (AddMonoidAlgebra K (Fin n → ℤ) ⊗[K] B) V]
    [LieRingModule (LoopWitt K n B) V] [LieModule K (LoopWitt K n B) V]
    [IsAssociativeLoopWittModule K n B V] :
    LieSubalgebra K (Module.End K V) where
  toSubmodule := Submodule.span K {f : Module.End K V |
    ∃ (u : Fin n → K) (r : Fin n → ℤ) (b₁ b₂ : B), T1Op u r b₁ b₂ = f}
  lie_mem' := by
    intro f g hf hg
    induction hf using Submodule.span_induction with
    | zero => rw [zero_lie]; exact Submodule.zero_mem _
    | add f₁ f₂ _ _ ih₁ ih₂ => rw [add_lie]; exact Submodule.add_mem _ ih₁ ih₂
    | smul c f₁ _ ih => rw [smul_lie]; exact Submodule.smul_mem _ c ih
    | mem _ hf₀ =>
      rcases hf₀ with ⟨u, r, b₁, b₂, rfl⟩
      induction hg using Submodule.span_induction with
      | zero => rw [lie_zero]; exact Submodule.zero_mem _
      | add g₁ g₂ _ _ ih₁ ih₂ => rw [lie_add]; exact Submodule.add_mem _ ih₁ ih₂
      | smul c g₁ _ ih => rw [lie_smul]; exact Submodule.smul_mem _ c ih
      | mem _ hg₀ =>
        rcases hg₀ with ⟨v, s, b₃, b₄, rfl⟩
        rw [lie_T1Op (V := V)]
        refine Submodule.add_mem _ (Submodule.sub_mem _ ?_ (Submodule.smul_mem _ _ ?_))
          (Submodule.smul_mem _ _ ?_)
        · exact Submodule.subset_span ⟨_, r + s, b₁ * b₃, b₂ * b₄, rfl⟩
        · exact Submodule.subset_span ⟨v, s, b₃, b₁ * b₂ * b₄, rfl⟩
        · exact Submodule.subset_span ⟨u, r, b₁, b₂ * b₃ * b₄, rfl⟩

theorem toSubmodule_D1Subalg_eq (K : Type*) (n : ℕ) (B : Type*) (V : Type*)
    [CommRing K] [CommRing B] [Algebra K B]
    [AddCommGroup V] [Module K V]
    [Module (AddMonoidAlgebra K (Fin n → ℤ) ⊗[K] B) V]
    [IsScalarTower K (AddMonoidAlgebra K (Fin n → ℤ) ⊗[K] B) V]
    [LieRingModule (LoopWitt K n B) V] [LieModule K (LoopWitt K n B) V]
    [IsAssociativeLoopWittModule K n B V] :
    (D1Subalg K n B V).toSubmodule = Submodule.span K {f : Module.End K V |
      ∃ (u : Fin n → K) (r : Fin n → ℤ) (b₁ b₂ : B), T1Op u r b₁ b₂ = f} := by
  dsimp [D1Subalg]

section D1CommProperties

variable {K : Type*} {n : ℕ} {B : Type*} {V : Type*}
  [CommRing K] [CommRing B] [Algebra K B]
  [AddCommGroup V] [Module K V]
  [Module (AddMonoidAlgebra K (Fin n → ℤ) ⊗[K] B) V]
  [IsScalarTower K (AddMonoidAlgebra K (Fin n → ℤ) ⊗[K] B) V]
  [LieRingModule (LoopWitt K n B) V] [LieModule K (LoopWitt K n B) V]
  [IsAssociativeLoopWittModule K n B V]

theorem T1Op_mem_D1Subalg (u : Fin n → K) (r : Fin n → ℤ) (b₁ b₂ : B) :
    T1Op (V := V) u r b₁ b₂ ∈ D1Subalg K n B V :=
  Submodule.subset_span ⟨u, r, b₁, b₂, rfl⟩

theorem D1Subalg.induction_on {motive : D1Subalg K n B V → Prop} (f : D1Subalg K n B V)
    (zero : motive 0)
    (add : ∀ f₁ f₂, motive f₁ → motive f₂ → motive (f₁ + f₂))
    (smul : ∀ (c : K) f₁, motive f₁ → motive (c • f₁))
    (t1op : ∀ u r b₁ b₂, motive ⟨T1Op u r b₁ b₂, T1Op_mem_D1Subalg u r b₁ b₂⟩) :
    motive f := by
  suffices h : ∀ (g : Module.End K V),
      g ∈ Submodule.span K {h : Module.End K V |
        ∃ (u : Fin n → K) (r : Fin n → ℤ) (b₁ b₂ : B), T1Op u r b₁ b₂ = h} →
      ∀ (hg : g ∈ D1Subalg K n B V), motive ⟨g, hg⟩ from
    h f.1 (by rw [← toSubmodule_D1Subalg_eq]; exact f.2) f.2
  intro g hg
  induction hg using Submodule.span_induction with
  | zero => intro _; exact zero
  | add g₁ g₂ hg₁ hg₂ ih₁ ih₂ =>
    intro _
    have h1 : g₁ ∈ D1Subalg K n B V := by
      rw [← LieSubalgebra.mem_toSubmodule, toSubmodule_D1Subalg_eq]; exact hg₁
    have h2 : g₂ ∈ D1Subalg K n B V := by
      rw [← LieSubalgebra.mem_toSubmodule, toSubmodule_D1Subalg_eq]; exact hg₂
    exact add ⟨g₁, h1⟩ ⟨g₂, h2⟩ (ih₁ h1) (ih₂ h2)
  | smul c g₁ hg₁ ih =>
    intro _
    have h1 : g₁ ∈ D1Subalg K n B V := by
      rw [← LieSubalgebra.mem_toSubmodule, toSubmodule_D1Subalg_eq]; exact hg₁
    exact smul c ⟨g₁, h1⟩ (ih h1)
  | mem _ hg₀ =>
    intro _; rcases hg₀ with ⟨u, r, b₁, b₂, rfl⟩; exact t1op u r b₁ b₂

/-- **Proposition 2.1(1)** (second assertion): $[D, D] \subseteq D_1$. -/
theorem derivedSeries_DSubalg_le_D1Subalg :
    (LieAlgebra.derivedSeries K (DSubalg K n B V) 1).toLieSubalgebra.map
      (DSubalg K n B V).incl ≤ D1Subalg K n B V := by
  rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
    LieAlgebra.derivedSeriesOfIdeal_zero]
  intro f hf
  rcases hf with ⟨x, hx, rfl⟩
  change x ∈ ⁅(⊤ : LieIdeal K (DSubalg K n B V)), (⊤ : LieIdeal K (DSubalg K n B V))⁆ at hx
  rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span] at hx
  induction hx using Submodule.span_induction with
  | zero => rw [_root_.map_zero]; exact zero_mem _
  | add _ _ _ _ ih₁ ih₂ => rw [_root_.map_add]; exact add_mem ih₁ ih₂
  | smul c _ _ ih => rw [_root_.map_smul]; exact Submodule.smul_mem _ c ih
  | mem _ hx₀ =>
    rcases hx₀ with ⟨a, b, rfl⟩
    rcases a with ⟨⟨xa, ha⟩, ha_top⟩
    rcases b with ⟨⟨xb, hb⟩, hb_top⟩
    change ⁅xa, xb⁆ ∈ D1Subalg K n B V
    clear ha_top hb_top
    rw [← LieSubalgebra.mem_toSubmodule, toSubmodule_DSubalg_eq] at ha hb
    induction ha using Submodule.span_induction with
    | zero => rw [zero_lie]; exact zero_mem _
    | add a₁ a₂ _ _ ih₁ ih₂ => rw [add_lie]; exact add_mem ih₁ ih₂
    | smul c a₁ _ ih => rw [smul_lie]; exact Submodule.smul_mem _ c ih
    | mem _ ha₀ =>
      rcases ha₀ with ⟨u, r, b₁, b₂, rfl⟩
      induction hb using Submodule.span_induction with
      | zero => rw [lie_zero]; exact zero_mem _
      | add b₁' b₂' _ _ ih₁ ih₂ => rw [lie_add]; exact add_mem ih₁ ih₂
      | smul c b₁' _ ih => rw [lie_smul]; exact Submodule.smul_mem _ c ih
      | mem _ hb₀ =>
        rcases hb₀ with ⟨v, s, b₃, b₄, rfl⟩
        rw [lie_TOp4_eq_T1Op]
        refine add_mem (sub_mem ?_ (Submodule.smul_mem _ _ ?_)) (Submodule.smul_mem _ _ ?_)
        · exact T1Op_mem_D1Subalg _ (r + s) (b₁ * b₃) (b₂ * b₄)
        · exact T1Op_mem_D1Subalg v s (b₁ * b₂ * b₃) b₄
        · exact T1Op_mem_D1Subalg u r (b₁ * b₃ * b₄) b₂

end D1CommProperties

section D1FieldProperties

variable {K : Type*} {n : ℕ} {B : Type*} {V : Type*}
  [Field K] [CommRing B] [Algebra K B]
  [AddCommGroup V] [Module K V]
  [Module (AddMonoidAlgebra K (Fin n → ℤ) ⊗[K] B) V]
  [IsScalarTower K (AddMonoidAlgebra K (Fin n → ℤ) ⊗[K] B) V]
  [LieRingModule (LoopWitt K n B) V] [LieModule K (LoopWitt K n B) V]
  [IsAssociativeLoopWittModule K n B V]

/-- Every $T_1(u, r, b_1, b_2)$ commutes with $H \otimes 1$ (`loopCartan K n B`), hence preserves
$V_{\lambda_\alpha}$. -/
theorem T1Op_mem_weightSpace [Nontrivial B] (α : Fin n → K)
    (u : Fin n → K) (r : Fin n → ℤ) (b₁ b₂ : B)
    {v : V} (hv : v ∈ LieModule.weightSpace V (loopCartanWeight K n B α)) :
    T1Op u r b₁ b₂ v ∈ LieModule.weightSpace V (loopCartanWeight K n B α) := by
  rw [T1Op_apply]
  refine sub_mem (TOp4_mem_weightSpace α u r b₁ b₂ hv) ?_
  rw [LieModule.mem_weightSpace] at hv ⊢
  intro h
  obtain ⟨h₀, hh₀⟩ := (loopCartanEquiv K n B).surjective h
  have hh₀' : h = toLoopCartan K n B h₀ := hh₀.symm.trans (loopCartanEquiv_apply K n B h₀)
  subst hh₀'
  have h1 := hv (toLoopCartan K n B h₀)
  rw [LieSubalgebra.coe_bracket_of_module, coe_toLoopCartan] at h1 ⊢
  obtain ⟨c, w, hcw⟩ := mem_wittSemiDirectCartan_iff.mp h₀.2
  have hh₀_eq : h₀ = ⟨c • wittMonomial 0 + wittSemiDirectDeriv w 0, hcw ▸ h₀.2⟩ :=
    Subtype.ext hcw.symm
  have hcomm : ⁅LoopWitt.tmul h₀.1 (1 : B), ⁅LoopWitt.deriv u 0 (b₁ * b₂), v⁆⁆ =
      ⁅LoopWitt.deriv u 0 (b₁ * b₂), ⁅LoopWitt.tmul h₀.1 (1 : B), v⁆⁆ := by
    simp only [hh₀_eq, LoopWitt.tmul_add_left, LoopWitt.tmul_smul_left, add_lie, smul_lie,
      lie_add, lie_smul]
    congr 1
    · congr 1
      rw [← LoopWitt.monomial_def, leibniz_lie, LoopWitt.lie_monomial_deriv]
      have hdot0 : (u ⬝ᵥ fun i ↦ ((0 : Fin n → ℤ) i : K)) = 0 := by simp
      rw [hdot0, zero_smul, neg_zero, zero_lie, zero_add]
    · rw [← LoopWitt.deriv_def, leibniz_lie, LoopWitt.lie_deriv]
      have hdot0 : ∀ z : Fin n → K, (z ⬝ᵥ fun i ↦ ((0 : Fin n → ℤ) i : K)) = 0 := fun _ ↦ by simp
      rw [hdot0, hdot0, zero_smul, zero_smul, sub_zero, LoopWitt.deriv_zero_left, zero_lie,
        zero_add]
  rw [hcomm, h1, lie_smul]

/-- Restriction of `D1Subalg K n B V` to `LieModule.weightSpace V (loopCartanWeight K n B α)`. -/
noncomputable def D1ToEndWeightSpace [Nontrivial B] (α : Fin n → K) :
    D1Subalg K n B V →ₗ⁅K⁆ Module.End K (LieModule.weightSpace V (loopCartanWeight K n B α)) where
  toFun f :=
    { toFun := fun u ↦ ⟨f.1 (u : V), by
        have hmem := f.2
        rw [← LieSubalgebra.mem_toSubmodule, toSubmodule_D1Subalg_eq] at hmem
        generalize f.1 = g at hmem ⊢
        induction hmem using Submodule.span_induction with
        | zero => simp
        | add f₁ f₂ _ _ ih₁ ih₂ => exact add_mem ih₁ ih₂
        | smul c f₁ _ ih => exact Submodule.smul_mem _ c ih
        | mem _ hf₀ =>
          rcases hf₀ with ⟨w, r, b₁, b₂, rfl⟩
          exact T1Op_mem_weightSpace α w r b₁ b₂ u.2⟩
      map_add' := fun u₁ u₂ ↦ by ext; exact _root_.map_add f.1 (u₁ : V) (u₂ : V)
      map_smul' := fun c u ↦ by ext; exact _root_.map_smul f.1 c (u : V) }
  map_add' f₁ f₂ := by ext u; rfl
  map_smul' c f := by ext u; rfl
  map_lie' {f₁ f₂} := by ext u; rfl

@[simp] theorem D1ToEndWeightSpace_apply [Nontrivial B] (α : Fin n → K)
    (f : D1Subalg K n B V) (u : LieModule.weightSpace V (loopCartanWeight K n B α)) :
    ((D1ToEndWeightSpace α f u : LieModule.weightSpace V (loopCartanWeight K n B α)) : V) =
      f.1 (u : V) := by
  rfl

end D1FieldProperties

section D1Irreducibility

variable {K : Type*} {n : ℕ} {B : Type*} {V : Type*}
  [Field K] [CharZero K] [IsAlgClosed K] [CommRing B] [Algebra K B]
  [AddCommGroup V] [Module K V]
  [Module (AddMonoidAlgebra K (Fin n → ℤ) ⊗[K] B) V]
  [IsScalarTower K (AddMonoidAlgebra K (Fin n → ℤ) ⊗[K] B) V]
  [LieRingModule (LoopWitt K n B) V] [LieModule K (LoopWitt K n B) V]
  [IsAssociativeLoopWittModule K n B V]

/-- **Proposition 2.1(4)** (`` of `arXiv:2105.03722v1`): $V_\alpha$ is an
irreducible $D_1$-module. -/
theorem isIrreducible_weightSpace_D1Subalg
    [Nontrivial B] [LieModule.IsIrreducible K (LoopWitt K n B) V]
    (hwt : ∃ lam : Module.Dual K (loopCartan K n B), Nontrivial (LieModule.weightSpace V lam))
    (hfin : ∀ lam : Module.Dual K (loopCartan K n B),
      FiniteDimensional K (LieModule.weightSpace V lam))
    (α : Fin n → K)
    (hdir : DirectSum.IsInternal
      (fun m : Fin n → ℤ ↦
        LieModule.weightSpace V (loopCartanWeight K n B (α + fun i ↦ (m i : K))))) :
    let _ := LieRingModule.compLieHom (LieModule.weightSpace V (loopCartanWeight K n B α))
      (D1ToEndWeightSpace (K := K) (n := n) (B := B) (V := V) α)
    let _ := LieModule.compLieHom (LieModule.weightSpace V (loopCartanWeight K n B α))
      (D1ToEndWeightSpace (K := K) (n := n) (B := B) (V := V) α)
    LieModule.IsIrreducible K (D1Subalg K n B V)
      (LieModule.weightSpace V (loopCartanWeight K n B α)) := by
  have : Nontrivial V := LieModule.nontrivial_of_isIrreducible K (LoopWitt K n B) V
  let _ : LieRingModule (D1Subalg K n B V)
      (LieModule.weightSpace V (loopCartanWeight K n B α)) :=
    LieRingModule.compLieHom _ (D1ToEndWeightSpace (K := K) (n := n) (B := B) (V := V) α)
  let _ : LieModule K (D1Subalg K n B V)
      (LieModule.weightSpace V (loopCartanWeight K n B α)) :=
    LieModule.compLieHom _ (D1ToEndWeightSpace (K := K) (n := n) (B := B) (V := V) α)
  let _ : LieRingModule (DSubalg K n B V)
      (LieModule.weightSpace V (loopCartanWeight K n B α)) :=
    LieRingModule.compLieHom _ (DToEndWeightSpace (K := K) (n := n) (B := B) (V := V) α)
  let _ : LieModule K (DSubalg K n B V)
      (LieModule.weightSpace V (loopCartanWeight K n B α)) :=
    LieModule.compLieHom _ (DToEndWeightSpace (K := K) (n := n) (B := B) (V := V) α)
  have hirrD : LieModule.IsIrreducible K (DSubalg K n B V)
      (LieModule.weightSpace V (loopCartanWeight K n B α)) :=
    isIrreducible_weightSpace_DSubalg hwt hfin α hdir
  have _ : Nontrivial (LieModule.weightSpace V (loopCartanWeight K n B α)) :=
    LieModule.nontrivial_of_isIrreducible K (DSubalg K n B V) _
  have _ : FiniteDimensional K (LieModule.weightSpace V (loopCartanWeight K n B α)) :=
    hfin (loopCartanWeight K n B α)
  have hirr_der : LieModule.IsIrreducible K (LieAlgebra.derivedSeries K (DSubalg K n B V) 1)
      (LieModule.weightSpace V (loopCartanWeight K n B α)) :=
    _root_.LieModule.isIrreducible_derivedSeries (K := K) (L := DSubalg K n B V)
      (V := LieModule.weightSpace V (loopCartanWeight K n B α))
  refine
    { exists_pair_ne := by
        obtain ⟨u, hu⟩ := exists_ne (0 : LieModule.weightSpace V (loopCartanWeight K n B α))
        refine ⟨⊥, ⊤, fun h ↦ hu ?_⟩
        have hm : u ∈ (⊥ : LieSubmodule K (D1Subalg K n B V)
            (LieModule.weightSpace V (loopCartanWeight K n B α))) := by rw [h]; trivial
        rwa [LieSubmodule.mem_bot] at hm
      eq_bot_or_eq_top := fun N ↦ ?_ }
  let N' : LieSubmodule K (LieAlgebra.derivedSeries K (DSubalg K n B V) 1)
      (LieModule.weightSpace V (loopCartanWeight K n B α)) :=
    { toSubmodule := N.toSubmodule
      lie_mem := fun {x u} hu ↦ by
        have hx1 : (x : DSubalg K n B V).1 ∈ D1Subalg K n B V :=
          derivedSeries_DSubalg_le_D1Subalg ⟨x, x.2, rfl⟩
        convert N.lie_mem (x := ⟨(x : DSubalg K n B V).1, hx1⟩) hu using 1
        apply Subtype.ext
        change ((DToEndWeightSpace α (x : DSubalg K n B V) u :
            LieModule.weightSpace V (loopCartanWeight K n B α)) : V) =
          ((D1ToEndWeightSpace α ⟨(x : DSubalg K n B V).1, hx1⟩ u :
            LieModule.weightSpace V (loopCartanWeight K n B α)) : V)
        rw [DToEndWeightSpace_apply, D1ToEndWeightSpace_apply] }
  rcases hirr_der.eq_bot_or_eq_top N' with hbot | htop
  · left; ext u; exact SetLike.ext_iff.mp hbot u
  · right; ext u; exact SetLike.ext_iff.mp htop u

end D1Irreducibility

section IElemSection

variable {K : Type*} {n : ℕ} {B : Type*}
  [CommRing K] [CommRing B] [Algebra K B]

/-- The element $I(u, r, b_1, b_2) = \psi(b_1) D(u, r) b_2 - D(u, 0) b_1 b_2 \in \tau$
(Section 3, line 189). -/
noncomputable def IElem (ψ : B →ₐ[K] K) (u : Fin n → K) (r : Fin n → ℤ) (b₁ b₂ : B) :
    LoopWitt K n B :=
  ψ b₁ • LoopWitt.deriv u r b₂ - LoopWitt.deriv u 0 (b₁ * b₂)

theorem IElem_def (ψ : B →ₐ[K] K) (u : Fin n → K) (r : Fin n → ℤ) (b₁ b₂ : B) :
    IElem ψ u r b₁ b₂ = ψ b₁ • LoopWitt.deriv u r b₂ - LoopWitt.deriv u 0 (b₁ * b₂) := by
  rfl

theorem IElem_zero_left (ψ : B →ₐ[K] K) (r : Fin n → ℤ) (b₁ b₂ : B) :
    IElem ψ (0 : Fin n → K) r b₁ b₂ = 0 := by
  simp [IElem_def]

theorem IElem_add_left (ψ : B →ₐ[K] K) (u v : Fin n → K) (r : Fin n → ℤ) (b₁ b₂ : B) :
    IElem ψ (u + v) r b₁ b₂ = IElem ψ u r b₁ b₂ + IElem ψ v r b₁ b₂ := by
  simp only [IElem_def, LoopWitt.deriv_add_left, smul_add]
  abel

theorem IElem_smul_left (ψ : B →ₐ[K] K) (c : K) (u : Fin n → K) (r : Fin n → ℤ) (b₁ b₂ : B) :
    IElem ψ (c • u) r b₁ b₂ = c • IElem ψ u r b₁ b₂ := by
  simp only [IElem_def, LoopWitt.deriv_smul_left, smul_sub, smul_comm c (ψ b₁)]

/-- **Proposition 2.1(2)** (`` of `arXiv:2105.03722`): Lie bracket of
$I(u, r, b_1, b_2)$ and $I(v, s, b_3, b_4)$ in $\tau$. -/
theorem lie_IElem (ψ : B →ₐ[K] K) (u v : Fin n → K) (r s : Fin n → ℤ) (b₁ b₂ b₃ b₄ : B) :
    ⁅IElem ψ u r b₁ b₂, IElem ψ v s b₃ b₄⁆ =
      IElem ψ ((u ⬝ᵥ fun i ↦ (s i : K)) • v - (v ⬝ᵥ fun i ↦ (r i : K)) • u)
          (r + s) (b₁ * b₃) (b₂ * b₄) -
        (u ⬝ᵥ fun i ↦ (s i : K)) • IElem ψ v s b₃ (b₁ * b₂ * b₄) +
        (v ⬝ᵥ fun i ↦ (r i : K)) • IElem ψ u r b₁ (b₂ * b₃ * b₄) := by
  have hdot0 : ∀ w : Fin n → K, (w ⬝ᵥ fun i ↦ ((0 : Fin n → ℤ) i : K)) = 0 := fun _ ↦ by simp
  have hder_sub : ∀ (a b : Fin n → K) (t : Fin n → ℤ) (c : B),
      LoopWitt.deriv (a - b) t c = LoopWitt.deriv a t c - LoopWitt.deriv b t c := fun a b t c ↦ by
    rw [sub_eq_add_neg, LoopWitt.deriv_add_left, LoopWitt.deriv_neg_left, sub_eq_add_neg]
  simp only [IElem_def, sub_lie, lie_sub, smul_lie, lie_smul, LoopWitt.lie_deriv,
    zero_add, add_zero, hdot0, hder_sub, map_mul]
  have hb_rhs1 : b₁ * b₃ * (b₂ * b₄) = b₁ * b₂ * b₃ * b₄ := by ring
  have hb_rhs2 : b₃ * (b₁ * b₂ * b₄) = b₁ * b₂ * b₃ * b₄ := by ring
  have hb_rhs3 : b₁ * (b₂ * b₃ * b₄) = b₁ * b₂ * b₃ * b₄ := by ring
  have hb2 : b₂ * (b₃ * b₄) = b₂ * b₃ * b₄ := by ring
  simp only [hb_rhs1, hb_rhs2, hb_rhs3, hb2, zero_smul, sub_zero, zero_sub,
    LoopWitt.deriv_zero_left, LoopWitt.deriv_smul_left,
    smul_sub, smul_neg, ← mul_smul, ← mul_assoc]
  have hcm1 : ψ b₃ * ψ b₁ = ψ b₁ * ψ b₃ := mul_comm _ _
  have hcm2 : ψ b₃ * (u ⬝ᵥ fun i ↦ (s i : K)) = (u ⬝ᵥ fun i ↦ (s i : K)) * ψ b₃ := mul_comm _ _
  have hcm3 : ψ b₁ * (v ⬝ᵥ fun i ↦ (r i : K)) = (v ⬝ᵥ fun i ↦ (r i : K)) * ψ b₁ := mul_comm _ _
  simp only [hcm1, hcm2, hcm3]
  abel

end IElemSection

/-- The Lie subalgebra $D_2 = \mathrm{span}_K \{I(u, r, b_1, b_2)\} \le \tau$
(Section 3, line 189 and Proposition 2.1(2)). -/
noncomputable def D2Subalg (K : Type*) (n : ℕ) (B : Type*) [CommRing K] [CommRing B] [Algebra K B]
    (ψ : B →ₐ[K] K) : LieSubalgebra K (LoopWitt K n B) where
  toSubmodule := Submodule.span K {x : LoopWitt K n B |
    ∃ (u : Fin n → K) (r : Fin n → ℤ) (b₁ b₂ : B), IElem ψ u r b₁ b₂ = x}
  lie_mem' := by
    intro x y hx hy
    induction hx using Submodule.span_induction with
    | zero => rw [zero_lie]; exact Submodule.zero_mem _
    | add x₁ x₂ _ _ ih₁ ih₂ => rw [add_lie]; exact Submodule.add_mem _ ih₁ ih₂
    | smul c x₁ _ ih => rw [smul_lie]; exact Submodule.smul_mem _ c ih
    | mem _ hx₀ =>
      rcases hx₀ with ⟨u, r, b₁, b₂, rfl⟩
      induction hy using Submodule.span_induction with
      | zero => rw [lie_zero]; exact Submodule.zero_mem _
      | add y₁ y₂ _ _ ih₁ ih₂ => rw [lie_add]; exact Submodule.add_mem _ ih₁ ih₂
      | smul c y₁ _ ih => rw [lie_smul]; exact Submodule.smul_mem _ c ih
      | mem _ hy₀ =>
        rcases hy₀ with ⟨v, s, b₃, b₄, rfl⟩
        rw [lie_IElem]
        refine Submodule.add_mem _
          (Submodule.sub_mem _ ?_ (Submodule.smul_mem _ _ ?_))
          (Submodule.smul_mem _ _ ?_)
        · exact Submodule.subset_span ⟨_, r + s, b₁ * b₃, b₂ * b₄, rfl⟩
        · exact Submodule.subset_span ⟨v, s, b₃, b₁ * b₂ * b₄, rfl⟩
        · exact Submodule.subset_span ⟨u, r, b₁, b₂ * b₃ * b₄, rfl⟩

theorem toSubmodule_D2Subalg_eq (K : Type*) (n : ℕ) (B : Type*) [CommRing K] [CommRing B]
    [Algebra K B] (ψ : B →ₐ[K] K) :
    (D2Subalg K n B ψ).toSubmodule = Submodule.span K {x : LoopWitt K n B |
      ∃ (u : Fin n → K) (r : Fin n → ℤ) (b₁ b₂ : B), IElem ψ u r b₁ b₂ = x} := by
  dsimp [D2Subalg]

/-- The shift-augmentation submodule $W = \mathrm{span}_K \{t^r 1 \cdot v - v : r \in \mathbb{Z}^n,
v \in V\} \le V$ (Section 3, line 190). -/
noncomputable def shiftAugSubmodule (K : Type*) (n : ℕ) (B : Type*) (V : Type*)
    [CommRing K] [CommRing B] [Algebra K B]
    [AddCommGroup V] [Module K V] [LieRingModule (LoopWitt K n B) V] :
    Submodule K V :=
  Submodule.span K {w : V | ∃ (r : Fin n → ℤ) (v : V),
    ⁅LoopWitt.monomial (K := K) r (1 : B), v⁆ - v = w}

theorem shiftAugSubmodule_def (K : Type*) (n : ℕ) (B : Type*) (V : Type*)
    [CommRing K] [CommRing B] [Algebra K B]
    [AddCommGroup V] [Module K V] [LieRingModule (LoopWitt K n B) V] :
    shiftAugSubmodule K n B V = Submodule.span K {w : V | ∃ (r : Fin n → ℤ) (v : V),
      ⁅LoopWitt.monomial (K := K) r (1 : B), v⁆ - v = w} := by
  rfl

section D2BasicLemmas

theorem IElem_mem_D2Subalg {K : Type*} {n : ℕ} {B : Type*}
    [CommRing K] [CommRing B] [Algebra K B]
    (ψ : B →ₐ[K] K) (u : Fin n → K) (r : Fin n → ℤ) (b₁ b₂ : B) :
    IElem ψ u r b₁ b₂ ∈ D2Subalg K n B ψ :=
  Submodule.subset_span ⟨u, r, b₁, b₂, rfl⟩

theorem shift_sub_mem_shiftAugSubmodule {K : Type*} {n : ℕ} {B : Type*} {V : Type*}
    [CommRing K] [CommRing B] [Algebra K B]
    [AddCommGroup V] [Module K V] [LieRingModule (LoopWitt K n B) V]
    (r : Fin n → ℤ) (v : V) :
    ⁅LoopWitt.monomial (K := K) r (1 : B), v⁆ - v ∈ shiftAugSubmodule K n B V :=
  Submodule.subset_span ⟨r, v, rfl⟩

end D2BasicLemmas

end Papers.arxiv_2105_03722
