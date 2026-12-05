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
# The Ideal $\widetilde{D} = \mathrm{Der}_K(A) \otimes_K M$ and Lemma 2.3

This module formalizes line 284 and Lemma 2.3 (``) of Chakraborty and Eswara Rao
(`arXiv:2105.03722`):

* The Lie ideal $\widetilde{D} = \mathrm{span}_K \{\psi(b_1) D(u, r) b_2 - D(u, r) b_1 b_2\} =
  \mathrm{span}_K \{D(u, r) m : m \in M\} \trianglelefteq D_2$ (`tildeDIdeal`),
  together with its $M$-adic filtration $I_k = \mathrm{span}_K \{D(u, r) m : m \in M^k\}$
  (`derMaxIdealPowIdeal`).
* Annihilation of $V/W$ by $I_{2N + 6}$ where $N = \mathrm{finrank}_K(\widetilde{D} / \ker \rho)$
  (`derMaxIdealPow_le_ker`), covering both $n \ge 2$ (Sub-claim 1) and $n = 1$ (Sub-claim 2).
* **Lemma 2.3** (`exists_loopDeriv_zero_smul_weightSpace`): $D(u, 0) b$ acts as a scalar on
  $V_\alpha$ for all $u \in K^n$ and $b \in B$.
-/

public section

namespace Papers.arxiv_2105_03722

open Derivation
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

section TildeDAndFiltration

variable {K : Type*} {n : ℕ} {B : Type*} [CommRing K] [CommRing B] [Algebra K B]

/-- The maximal ideal $M = \ker \psi \trianglelefteq B$. -/
abbrev maxIdealOfChar (ψ : B →ₐ[K] K) : Ideal B := RingHom.ker ψ.toRingHom

theorem mem_maxIdealOfChar_iff (ψ : B →ₐ[K] K) (b : B) :
    b ∈ maxIdealOfChar ψ ↔ ψ b = 0 := Iff.rfl

end TildeDAndFiltration

/-- The Lie subalgebra $I_k = \mathrm{span}_K \{D(u, r) m : u \in K^n, r \in \mathbb{Z}^n,
m \in M^k\} \le \tau$ for $k \ge 1$. -/
noncomputable def derMaxIdealPowSubalg (K : Type*) (n : ℕ) (B : Type*)
    [CommRing K] [CommRing B] [Algebra K B] (ψ : B →ₐ[K] K) (k : ℕ) :
    LieSubalgebra K (LoopWitt K n B) where
  toSubmodule := Submodule.span K {x : LoopWitt K n B |
    ∃ (u : Fin n → K) (r : Fin n → ℤ) (m : B), m ∈ maxIdealOfChar ψ ^ k ∧ LoopWitt.deriv u r m = x}
  lie_mem' := by
    intro x y hx hy
    induction hx using Submodule.span_induction with
    | zero => simp
    | add x₁ x₂ _ _ ih₁ ih₂ => rw [add_lie]; exact Submodule.add_mem _ ih₁ ih₂
    | smul c x₁ _ ih => rw [smul_lie]; exact Submodule.smul_mem _ c ih
    | mem _ hx₀ =>
      rcases hx₀ with ⟨u, r, m₁, hm₁, rfl⟩
      induction hy using Submodule.span_induction with
      | zero => simp
      | add y₁ y₂ _ _ ih₁ ih₂ => rw [lie_add]; exact Submodule.add_mem _ ih₁ ih₂
      | smul c y₁ _ ih => rw [lie_smul]; exact Submodule.smul_mem _ c ih
      | mem _ hy₀ =>
        rcases hy₀ with ⟨v, s, m₂, hm₂, rfl⟩
        rw [LoopWitt.lie_deriv]
        refine Submodule.subset_span ⟨_, r + s, m₁ * m₂, ?_, rfl⟩
        exact Ideal.mul_mem_right _ _ hm₁

/-- The Lie ideal $I_k = \mathrm{Der}_K(A) \otimes_K M^k \trianglelefteq D_2$ for $k \ge 1$
(Section 3, line 284). -/
noncomputable def derMaxIdealPowIdeal (K : Type*) (n : ℕ) (B : Type*)
    [CommRing K] [CommRing B] [Algebra K B] (ψ : B →ₐ[K] K) (k : ℕ) :
    LieIdeal K (D2Subalg K n B ψ) where
  toSubmodule :=
    (derMaxIdealPowSubalg K n B ψ k).toSubmodule.comap (D2Subalg K n B ψ).toSubmodule.subtype
  lie_mem := fun {x y} hy ↦ by
    change ⁅x.1, y.1⁆ ∈ derMaxIdealPowSubalg K n B ψ k
    have hspan : ∀ a ∈ (D2Subalg K n B ψ).toSubmodule,
        ∀ b ∈ (derMaxIdealPowSubalg K n B ψ k).toSubmodule,
        ⁅a, b⁆ ∈ derMaxIdealPowSubalg K n B ψ k := by
      intro a ha b hb
      rw [toSubmodule_D2Subalg_eq] at ha
      induction ha using Submodule.span_induction with
      | zero => simp
      | add a₁ a₂ _ _ ih₁ ih₂ => rw [add_lie]; exact Submodule.add_mem _ ih₁ ih₂
      | smul c a₁ _ ih => rw [smul_lie]; exact Submodule.smul_mem _ c ih
      | mem _ ha₀ =>
        rcases ha₀ with ⟨u, r, b₁, b₂, rfl⟩
        induction hb using Submodule.span_induction with
        | zero => simp
        | add b₁' b₂' _ _ ih₁ ih₂ => rw [lie_add]; exact Submodule.add_mem _ ih₁ ih₂
        | smul c b₁' _ ih => rw [lie_smul]; exact Submodule.smul_mem _ c ih
        | mem _ hb₀ =>
          rcases hb₀ with ⟨v, s, m, hm, rfl⟩
          simp only [IElem_def, sub_lie, smul_lie, LoopWitt.lie_deriv]
          refine Submodule.sub_mem _ (Submodule.smul_mem _ (ψ b₁) ?_) ?_
          · exact Submodule.subset_span ⟨_, r + s, b₂ * m, Ideal.mul_mem_left _ b₂ hm, rfl⟩
          · exact Submodule.subset_span ⟨_, 0 + s, (b₁ * b₂) * m,
              Ideal.mul_mem_left _ (b₁ * b₂) hm, rfl⟩
    exact hspan x.1 x.2 y.1 hy

/-- The Lie ideal $\widetilde{D} = \mathrm{Der}_K(A) \otimes_K M \trianglelefteq D_2$
(Section 3, line 284). -/
noncomputable abbrev tildeDIdeal (K : Type*) (n : ℕ) (B : Type*)
    [CommRing K] [CommRing B] [Algebra K B] (ψ : B →ₐ[K] K) :
    LieIdeal K (D2Subalg K n B ψ) :=
  derMaxIdealPowIdeal K n B ψ 1

section FiltrationProperties

variable {K : Type*} {n : ℕ} {B : Type*}
  [CommRing K] [CommRing B] [Algebra K B]

theorem deriv_mem_derMaxIdealPowSubalg {ψ : B →ₐ[K] K} {k : ℕ}
    (u : Fin n → K) (r : Fin n → ℤ) {m : B} (hm : m ∈ maxIdealOfChar ψ ^ k) :
    LoopWitt.deriv u r m ∈ derMaxIdealPowSubalg K n B ψ k :=
  Submodule.subset_span ⟨u, r, m, hm, rfl⟩

theorem derMaxIdealPowSubalg_anti {ψ : B →ₐ[K] K} {k l : ℕ} (hkl : k ≤ l) :
    derMaxIdealPowSubalg K n B ψ l ≤ derMaxIdealPowSubalg K n B ψ k := by
  intro x hx
  induction hx using Submodule.span_induction with
  | zero => exact zero_mem _
  | add _ _ _ _ ih₁ ih₂ => exact add_mem ih₁ ih₂
  | smul c _ _ ih => exact Submodule.smul_mem _ c ih
  | mem _ hx₀ =>
    rcases hx₀ with ⟨u, r, m, hm, rfl⟩
    exact deriv_mem_derMaxIdealPowSubalg u r (Ideal.pow_le_pow_right hkl hm)

theorem derMaxIdealPowSubalg_le_D2Subalg {ψ : B →ₐ[K] K} {k : ℕ} (hk : 1 ≤ k) :
    derMaxIdealPowSubalg K n B ψ k ≤ D2Subalg K n B ψ := by
  intro x hx
  induction hx using Submodule.span_induction with
  | zero => exact zero_mem _
  | add _ _ _ _ ih₁ ih₂ => exact add_mem ih₁ ih₂
  | smul c _ _ ih => exact Submodule.smul_mem _ c ih
  | mem _ hx₀ =>
    rcases hx₀ with ⟨u, r, m, hm, rfl⟩
    have hm1 : ψ m = 0 := Ideal.pow_le_self (by omega : k ≠ 0) hm
    have heq : LoopWitt.deriv u r m = IElem ψ u r 1 m - IElem ψ u r m 1 := by
      rw [IElem_def, IElem_def, _root_.map_one, one_smul, one_mul, mul_one, hm1, zero_smul,
        zero_sub, sub_neg_eq_add, sub_add_cancel]
    rw [heq]
    exact sub_mem (IElem_mem_D2Subalg ψ u r 1 m) (IElem_mem_D2Subalg ψ u r m 1)

/-- Coincidence of $\mathrm{span}_K \{\psi(b_1) D(u, r) b_2 - D(u, r) (b_1 b_2)\}$ with
`derMaxIdealPowSubalg K n B ψ 1 = Der(A) ⊗ M` (Section 3, line 284). -/
theorem span_tildeD_eq_derMaxIdealPowSubalg (ψ : B →ₐ[K] K) :
    Submodule.span K {x : LoopWitt K n B | ∃ (u : Fin n → K) (r : Fin n → ℤ) (b₁ b₂ : B),
        ψ b₁ • LoopWitt.deriv u r b₂ - LoopWitt.deriv u r (b₁ * b₂) = x} =
      (derMaxIdealPowSubalg K n B ψ 1).toSubmodule := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨u, r, b₁, b₂, rfl⟩
    have hm : algebraMap K B (ψ b₁) * b₂ - b₁ * b₂ ∈ maxIdealOfChar ψ ^ 1 := by
      rw [pow_one, mem_maxIdealOfChar_iff, map_sub, _root_.map_mul, AlgHom.commutes,
        Algebra.algebraMap_self, RingHom.id_apply, _root_.map_mul, sub_self]
    have heq : ψ b₁ • LoopWitt.deriv u r b₂ - LoopWitt.deriv u r (b₁ * b₂) =
        LoopWitt.deriv u r (algebraMap K B (ψ b₁) * b₂ - b₁ * b₂) := by
      rw [LoopWitt.deriv_sub_right, ← Algebra.smul_def, LoopWitt.deriv_smul_right]
    rw [heq]
    exact deriv_mem_derMaxIdealPowSubalg u r hm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨u, r, m, hm, rfl⟩
    rw [pow_one, mem_maxIdealOfChar_iff] at hm
    have heq : LoopWitt.deriv u r m =
        -(ψ m • LoopWitt.deriv u r (1 : B) - LoopWitt.deriv u r (m * 1)) := by
      rw [hm, zero_smul, zero_sub, mul_one, neg_neg]
    rw [heq]
    exact Submodule.neg_mem _ (Submodule.subset_span ⟨u, r, m, 1, rfl⟩)

private theorem lie_derMaxIdealPowSubalg_le (ψ : B →ₐ[K] K) (a b : ℕ)
    {x y : LoopWitt K n B}
    (hx : x ∈ (derMaxIdealPowSubalg K n B ψ a).toSubmodule)
    (hy : y ∈ (derMaxIdealPowSubalg K n B ψ b).toSubmodule) :
    ⁅x, y⁆ ∈ derMaxIdealPowSubalg K n B ψ (a + b) := by
  induction hx using Submodule.span_induction with
  | zero => simp
  | add x₁ x₂ _ _ ih₁ ih₂ => rw [add_lie]; exact Submodule.add_mem _ ih₁ ih₂
  | smul c x₁ _ ih => rw [smul_lie]; exact Submodule.smul_mem _ c ih
  | mem _ hx₀ =>
    rcases hx₀ with ⟨u, r, m₁, hm₁, rfl⟩
    induction hy using Submodule.span_induction with
    | zero => simp
    | add y₁ y₂ _ _ ih₁ ih₂ => rw [lie_add]; exact Submodule.add_mem _ ih₁ ih₂
    | smul c y₁ _ ih => rw [lie_smul]; exact Submodule.smul_mem _ c ih
    | mem _ hy₀ =>
      rcases hy₀ with ⟨v, s, m₂, hm₂, rfl⟩
      rw [LoopWitt.lie_deriv]
      refine deriv_mem_derMaxIdealPowSubalg _ (r + s) ?_
      rw [pow_add]
      exact Ideal.mul_mem_mul hm₁ hm₂

/-- Bracket bound $[I_a, I_b] \le I_{a + b}$ inside $D_2$ (Section 3, line 294). -/
theorem lie_derMaxIdealPowIdeal_le (ψ : B →ₐ[K] K) (a b : ℕ) :
    ⁅derMaxIdealPowIdeal K n B ψ a, derMaxIdealPowIdeal K n B ψ b⁆ ≤
      derMaxIdealPowIdeal K n B ψ (a + b) := by
  rw [LieSubmodule.lie_le_iff]
  rintro x hx y hy
  exact lie_derMaxIdealPowSubalg_le ψ a b hx hy

/-- Derived series containment `derivedSeriesOfIdeal K D₂ k tildeDIdeal ≤ I_{2^k}`
(Section 3, lines 294–298). -/
theorem derivedSeriesOfIdeal_tildeDIdeal_le (ψ : B →ₐ[K] K) (k : ℕ) :
    LieAlgebra.derivedSeriesOfIdeal K (D2Subalg K n B ψ) k (tildeDIdeal K n B ψ) ≤
      derMaxIdealPowIdeal K n B ψ (2 ^ k) := by
  induction k with
  | zero => simp [tildeDIdeal]
  | succ k ih =>
    rw [LieAlgebra.derivedSeriesOfIdeal_succ]
    refine ((LieSubmodule.lie_le_iff _ _ _).mpr fun a ha b hb ↦
      LieSubmodule.lie_mem_lie (ih ha) (ih hb)).trans ?_
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    convert lie_derMaxIdealPowIdeal_le ψ (2 ^ k) (2 ^ k) using 2

end FiltrationProperties

section DotHelpers

private theorem exists_fin_dot_ne_zero {K : Type*} {n : ℕ} [Field K] [CharZero K]
    {r : Fin n → ℤ} (hr : r ≠ 0) :
    ∃ v : Fin n → K, (v ⬝ᵥ fun i ↦ (r i : K)) ≠ 0 := by
  have hi : ∃ i : Fin n, r i ≠ 0 := by
    by_contra! h; exact hr (funext h)
  obtain ⟨i, hi⟩ := hi
  refine ⟨Pi.single i 1, ?_⟩
  rw [dotProduct, Finset.sum_eq_single i]
  · simp [hi]
  · intro j _ hj; simp [hj]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ i))

private theorem exists_int_dot_ne_zero {K : Type*} {n : ℕ} [Field K]
    {u : Fin n → K} (hu : u ≠ 0) :
    ∃ s : Fin n → ℤ, (u ⬝ᵥ fun i ↦ (s i : K)) ≠ 0 := by
  have hi : ∃ i : Fin n, u i ≠ 0 := by
    by_contra! h; exact hu (funext h)
  obtain ⟨i, hi⟩ := hi
  refine ⟨Pi.single i 1, ?_⟩
  rw [dotProduct, Finset.sum_eq_single i]
  · simp [hi]
  · intro j _ hj; simp [hj]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ i))

private theorem exists_orth_ne_zero {K : Type*} {n : ℕ} [Field K] [CharZero K] (hn : 2 ≤ n)
    (r : Fin n → ℤ) :
    ∃ v : Fin n → K, v ≠ 0 ∧ (v ⬝ᵥ fun i ↦ (r i : K)) = 0 := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let v : Fin n → K := (r i₁ : K) • Pi.single i₀ 1 - (r i₀ : K) • Pi.single i₁ 1
  by_cases h0 : (r i₀ : K) = 0 ∧ (r i₁ : K) = 0
  · refine ⟨Pi.single i₀ 1, ?_, ?_⟩
    · intro h
      have h1 := congrFun h i₀
      simp at h1
    · rw [dotProduct, Finset.sum_eq_single i₀]
      · simp [h0.1]
      · intro j _ hj; simp [hj]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ i₀))
  · refine ⟨v, ?_, ?_⟩
    · intro hv0
      by_cases hr1 : (r i₁ : K) = 0
      · have hr0 : (r i₀ : K) ≠ 0 := fun h ↦ h0 ⟨h, hr1⟩
        have h1 := congrFun hv0 i₁
        simp only [v, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, hne.symm,
          ↓reduceIte, mul_zero, mul_one, zero_sub, neg_eq_zero, Pi.zero_apply] at h1
        exact hr0 h1
      · have h1 := congrFun hv0 i₀
        simp only [v, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, ↓reduceIte,
          hne, mul_one, mul_zero, sub_zero, Pi.zero_apply] at h1
        exact hr1 h1
    · rw [dotProduct]
      simp only [v, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
        Pi.single_apply, mul_ite, ite_mul, zero_mul, mul_zero, one_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, mul_assoc]
      ring

private theorem lie_deriv_oneDim {K : Type*} {n : ℕ} {B : Type*}
    [CommRing K] [CommRing B] [Algebra K B] (hn1 : n = 1) (a b : ℤ) (m₁ m₂ : B) :
    let i₀ : Fin n := ⟨0, by omega⟩
    let u₀ : Fin n → K := Pi.single i₀ 1
    ⁅LoopWitt.deriv u₀ (a • Pi.single i₀ 1) m₁, LoopWitt.deriv u₀ (b • Pi.single i₀ 1) m₂⁆ =
      (((b : K) - (a : K)) • LoopWitt.deriv u₀ ((a + b) • Pi.single i₀ 1) (m₁ * m₂)) := by
  intro i₀ u₀
  rw [LoopWitt.lie_deriv, ← LoopWitt.deriv_smul_left]
  congr 1
  · ext i
    have hi : i = i₀ := Fin.ext (by omega)
    subst hi
    rw [dotProduct, dotProduct, Finset.sum_eq_single i₀, Finset.sum_eq_single i₀]
    · simp [u₀]
    · intro j _ hj; simp [u₀, hj]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ i₀))
    · intro j _ hj; simp [u₀, hj]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ i₀))
  · rw [add_smul]

private theorem mem_pow_ideal_span_products {R : Type*} [CommRing R] (I : Ideal R)
    {k : ℕ} {x : R} (hx : x ∈ I ^ k) :
    x ∈ Submodule.span R {h : R | ∃ f : Fin k → R, (∀ i, f i ∈ I) ∧ (∏ i, f i) = h} := by
  induction k generalizing x with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top] at hx
    refine Submodule.mem_span.mpr fun p hp ↦ ?_
    have h1 : (1 : R) ∈ p := hp ⟨fun _ ↦ 1, fun i ↦ Fin.elim0 i, Finset.prod_empty⟩
    simpa only [smul_eq_mul, mul_one] using p.smul_mem x h1
  | succ k ih =>
    rw [pow_succ'] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro r hr s hs
      have hs' := ih hs
      clear hs
      induction hs' using Submodule.span_induction with
      | zero => simp
      | add a b _ _ iha ihb => rw [mul_add]; exact Submodule.add_mem _ iha ihb
      | smul c a _ iha =>
        rw [smul_eq_mul, mul_left_comm]
        exact Submodule.smul_mem _ c iha
      | mem _ h₀ =>
        rcases h₀ with ⟨f, hf, rfl⟩
        refine Submodule.subset_span ⟨Fin.cons r f, ?_, ?_⟩
        · intro i
          refine Fin.cases hr ?_ i
          exact hf
        · rw [Fin.prod_univ_succ]
          rfl
    · intro a b ha hb
      exact Submodule.add_mem _ ha hb

end DotHelpers

section ClaimHelpers

variable {K : Type*} {n : ℕ} {B : Type*}
  [Field K] [CharZero K] [CommRing B] [Algebra K B] (ψ : B →ₐ[K] K)

omit [CharZero K] in
private noncomputable def mkTildeDeriv (u : Fin n → K) (r : Fin n → ℤ) {m : B}
    (hm : m ∈ maxIdealOfChar ψ) : tildeDIdeal K n B ψ :=
  ⟨⟨LoopWitt.deriv u r m, derMaxIdealPowSubalg_le_D2Subalg le_rfl
      (deriv_mem_derMaxIdealPowSubalg u r (by rwa [pow_one]))⟩,
    by change LoopWitt.deriv u r m ∈ derMaxIdealPowSubalg K n B ψ 1
       exact deriv_mem_derMaxIdealPowSubalg u r (by rwa [pow_one])⟩

omit [CharZero K] in
private theorem mkTildeDeriv_congr {u₁ u₂ : Fin n → K} {r₁ r₂ : Fin n → ℤ} {m₁ m₂ : B}
    (hm₁ : m₁ ∈ maxIdealOfChar ψ) (hm₂ : m₂ ∈ maxIdealOfChar ψ)
    (hu : u₁ = u₂) (hr : r₁ = r₂) (hm : m₁ = m₂) :
    mkTildeDeriv ψ u₁ r₁ hm₁ = mkTildeDeriv ψ u₂ r₂ hm₂ := by
  subst hu hr hm; rfl

omit [CharZero K] in
private theorem mkTildeDeriv_lie_left (J : LieIdeal K (tildeDIdeal K n B ψ))
    (u v : Fin n → K) (r s : Fin n → ℤ) {m₁ m₂ : B}
    (hm₁ : m₁ ∈ maxIdealOfChar ψ) (hm₂ : m₂ ∈ maxIdealOfChar ψ)
    (hx : mkTildeDeriv ψ u r hm₁ ∈ J) :
    mkTildeDeriv ψ ((u ⬝ᵥ fun i ↦ (s i : K)) • v - (v ⬝ᵥ fun i ↦ (r i : K)) • u)
      (r + s) (Ideal.mul_mem_right m₂ _ hm₁) ∈ J := by
  have hbr := J.lie_mem (x := mkTildeDeriv ψ v s hm₂) hx
  have heq : ⁅mkTildeDeriv ψ v s hm₂, mkTildeDeriv ψ u r hm₁⁆ =
      -(mkTildeDeriv ψ ((u ⬝ᵥ fun i ↦ (s i : K)) • v - (v ⬝ᵥ fun i ↦ (r i : K)) • u)
        (r + s) (Ideal.mul_mem_right m₂ _ hm₁)) := by
    apply Subtype.ext; apply Subtype.ext
    change ⁅LoopWitt.deriv v s m₂, LoopWitt.deriv u r m₁⁆ =
      -LoopWitt.deriv ((u ⬝ᵥ fun i ↦ (s i : K)) • v - (v ⬝ᵥ fun i ↦ (r i : K)) • u)
        (r + s) (m₁ * m₂)
    rw [LoopWitt.lie_deriv, add_comm s r, mul_comm m₂ m₁, ← LoopWitt.deriv_neg_left, neg_sub]
  rw [heq] at hbr
  exact neg_mem_iff.mp hbr

omit [CharZero K] in
private theorem mkTildeDeriv_lie_right (J : LieIdeal K (tildeDIdeal K n B ψ))
    (u v : Fin n → K) (r s : Fin n → ℤ) {m₁ m₂ : B}
    (hm₁ : m₁ ∈ maxIdealOfChar ψ) (hm₂ : m₂ ∈ maxIdealOfChar ψ)
    (hy : mkTildeDeriv ψ v s hm₂ ∈ J) :
    mkTildeDeriv ψ ((u ⬝ᵥ fun i ↦ (s i : K)) • v - (v ⬝ᵥ fun i ↦ (r i : K)) • u)
      (r + s) (Ideal.mul_mem_right m₂ _ hm₁) ∈ J := by
  have hbr := J.lie_mem (x := mkTildeDeriv ψ u r hm₁) hy
  have heq : ⁅mkTildeDeriv ψ u r hm₁, mkTildeDeriv ψ v s hm₂⁆ =
      mkTildeDeriv ψ ((u ⬝ᵥ fun i ↦ (s i : K)) • v - (v ⬝ᵥ fun i ↦ (r i : K)) • u)
        (r + s) (Ideal.mul_mem_right m₂ _ hm₁) := by
    apply Subtype.ext; apply Subtype.ext
    exact LoopWitt.lie_deriv u v r s m₁ m₂
  rwa [heq] at hbr

private theorem mkTildeDeriv_absorb_nonzero_s (J : LieIdeal K (tildeDIdeal K n B ψ))
    (v : Fin n → K) {s : Fin n → ℤ} (hs : s ≠ 0) {m b' : B}
    (hm : m ∈ maxIdealOfChar ψ) (hb' : b' ∈ maxIdealOfChar ψ)
    (hmem : mkTildeDeriv ψ v s hm ∈ J) :
    mkTildeDeriv ψ v s (Ideal.mul_mem_right b' _ hm) ∈ J := by
  obtain ⟨u, hu⟩ := exists_fin_dot_ne_zero (K := K) hs
  have hbr := mkTildeDeriv_lie_right ψ J u v 0 s hb' hm hmem
  have hsimp : mkTildeDeriv ψ ((u ⬝ᵥ fun i ↦ (s i : K)) • v -
        (v ⬝ᵥ fun i ↦ ((0 : Fin n → ℤ) i : K)) • u) (0 + s) (Ideal.mul_mem_right m _ hb') =
      (u ⬝ᵥ fun i ↦ (s i : K)) • mkTildeDeriv ψ v s (Ideal.mul_mem_right b' _ hm) := by
    apply Subtype.ext; apply Subtype.ext
    change LoopWitt.deriv ((u ⬝ᵥ fun i ↦ (s i : K)) • v -
      (v ⬝ᵥ fun i ↦ ((0 : Fin n → ℤ) i : K)) • u) (0 + s) (b' * m) =
      (u ⬝ᵥ fun i ↦ (s i : K)) • LoopWitt.deriv v s (m * b')
    simp [dotProduct, LoopWitt.deriv_smul_left, mul_comm b' m]
  rw [hsimp] at hbr
  have hsm := J.smul_mem (u ⬝ᵥ fun i ↦ (s i : K))⁻¹ hbr
  rwa [smul_smul, inv_mul_cancel₀ hu, one_smul] at hsm

private theorem mkTildeDeriv_absorb_many_nonzero_s (J : LieIdeal K (tildeDIdeal K n B ψ))
    (k : ℕ) (v : Fin n → K) {s : Fin n → ℤ} (hs : s ≠ 0) {m : B}
    (hm : m ∈ maxIdealOfChar ψ) (f : Fin k → B) (hf : ∀ a, f a ∈ maxIdealOfChar ψ)
    (hmem : mkTildeDeriv ψ v s hm ∈ J) :
    mkTildeDeriv ψ v s (Ideal.mul_mem_right (∏ a, f a) _ hm) ∈ J := by
  induction k generalizing m with
  | zero =>
    have hcongr : mkTildeDeriv ψ v s hm =
        mkTildeDeriv ψ v s (Ideal.mul_mem_right (∏ a : Fin 0, f a) _ hm) :=
      mkTildeDeriv_congr ψ _ _ rfl rfl (by simp)
    exact hcongr ▸ hmem
  | succ k ih =>
    have hstep1 := mkTildeDeriv_absorb_nonzero_s ψ J v hs hm (hf 0) hmem
    have hstep2 := ih (Ideal.mul_mem_right (f 0) _ hm)
      (fun a ↦ f a.succ) (fun a ↦ hf _) hstep1
    have hcongr : mkTildeDeriv ψ v s (Ideal.mul_mem_right (∏ a : Fin k, f a.succ) _
          (Ideal.mul_mem_right (f 0) _ hm)) =
        mkTildeDeriv ψ v s (Ideal.mul_mem_right (∏ a : Fin (k + 1), f a) _ hm) :=
      mkTildeDeriv_congr ψ _ _ rfl rfl (by rw [Fin.prod_univ_succ, ← mul_assoc])
    exact hcongr ▸ hstep2

omit [CharZero K] in
private theorem prod_prefix_mem {M : ℕ} (f : Fin M → B) (hf : ∀ a, f a ∈ maxIdealOfChar ψ)
    (L : ℕ) (hL : 1 ≤ L) (hLM : L ≤ M) :
    (∏ a : Fin L, f ⟨a.1, by omega⟩) ∈ maxIdealOfChar ψ := by
  have h0 : (⟨0, by omega⟩ : Fin L) ∈ Finset.univ := Finset.mem_univ _
  rw [← Finset.mul_prod_erase Finset.univ _ h0]
  exact Ideal.mul_mem_right _ _ (hf ⟨0, by omega⟩)

omit [CharZero K] in
private theorem prod_prefix_succ {M : ℕ} (f : Fin M → B) (L : ℕ) (hLM : L + 1 ≤ M) :
    (∏ a : Fin (L + 1), f ⟨a.1, by omega⟩) =
      (∏ a : Fin L, f ⟨a.1, by omega⟩) * f ⟨L, by omega⟩ := by
  rw [Fin.prod_univ_castSucc]
  rfl

private theorem mkTildeDeriv_finish_from_zero (J : LieIdeal K (tildeDIdeal K n B ψ))
    (N : ℕ) {v w : Fin n → K} (hw : w ≠ 0)
    (f : Fin (2 * N + 5) → B) (hf : ∀ a, f a ∈ maxIdealOfChar ψ)
    (q : ℕ) (hq1 : 1 ≤ q) (hq_ub : q ≤ 2 * N + 3)
    (hw_mem : mkTildeDeriv ψ w 0 (prod_prefix_mem ψ f hf q hq1 (by omega)) ∈ J) :
    mkTildeDeriv ψ v 0 (prod_prefix_mem ψ f hf (2 * N + 5) (by omega) le_rfl) ∈ J := by
  obtain ⟨s, hs⟩ := exists_int_dot_ne_zero (K := K) hw
  have hs_ne : s ≠ 0 := fun hs0 ↦ hs (by simp [hs0, dotProduct])
  have hstep_s := mkTildeDeriv_lie_right ψ J v w s 0 (hf ⟨q, by omega⟩)
    (prod_prefix_mem ψ f hf q hq1 (by omega)) hw_mem
  have hstep_s_simp :
      mkTildeDeriv ψ ((v ⬝ᵥ fun i ↦ ((0 : Fin n → ℤ) i : K)) • w -
        (w ⬝ᵥ fun i ↦ (s i : K)) • v) (s + 0)
        (Ideal.mul_mem_right (∏ a : Fin q, f ⟨a.1, by omega⟩) _ (hf ⟨q, by omega⟩)) =
      (-(w ⬝ᵥ fun i ↦ (s i : K))) •
        mkTildeDeriv ψ v s (prod_prefix_mem ψ f hf (q + 1) (by omega) (by omega)) := by
    apply Subtype.ext; apply Subtype.ext
    change LoopWitt.deriv ((v ⬝ᵥ fun i ↦ ((0 : Fin n → ℤ) i : K)) • w -
      (w ⬝ᵥ fun i ↦ (s i : K)) • v) (s + 0)
      (f ⟨q, by omega⟩ * ∏ a : Fin q, f ⟨a.1, by omega⟩) =
      (-(w ⬝ᵥ fun i ↦ (s i : K))) • LoopWitt.deriv v s (∏ a : Fin (q + 1), f ⟨a.1, by omega⟩)
    rw [prod_prefix_succ f q (by omega), mul_comm (f ⟨q, by omega⟩)]
    have hdot0 : (v ⬝ᵥ fun i ↦ ((0 : Fin n → ℤ) i : K)) = 0 := by simp [dotProduct]
    rw [hdot0, zero_smul, zero_sub, add_zero, LoopWitt.deriv_neg_left,
      LoopWitt.deriv_smul_left, neg_smul]
  rw [hstep_s_simp] at hstep_s
  have hneg_ne : (-(w ⬝ᵥ fun i ↦ (s i : K))) ≠ 0 := neg_ne_zero.mpr hs
  have hvs_mem :
      mkTildeDeriv ψ v s (prod_prefix_mem ψ f hf (q + 1) (by omega) (by omega)) ∈ J := by
    have hsm := J.smul_mem (-(w ⬝ᵥ fun i ↦ (s i : K)))⁻¹ hstep_s
    rwa [smul_smul, inv_mul_cancel₀ hneg_ne, one_smul] at hsm
  let rem := 2 * N + 4 - (q + 1)
  have hvs_24_raw := mkTildeDeriv_absorb_many_nonzero_s ψ J rem v hs_ne
    (prod_prefix_mem ψ f hf (q + 1) (by omega) (by omega))
    (fun a ↦ f ⟨q + 1 + a.1, by omega⟩) (fun a ↦ hf _) hvs_mem
  have hprod_24 : (∏ a : Fin (q + 1), f ⟨a.1, by omega⟩) *
      (∏ a : Fin rem, f ⟨q + 1 + a.1, by omega⟩) =
      ∏ a : Fin (2 * N + 4), f ⟨a.1, by omega⟩ := by
    symm
    calc ∏ a : Fin (2 * N + 4), f ⟨a.1, by omega⟩
        = ∏ a : Fin (q + 1 + rem), f ⟨a.1, by omega⟩ := by
            refine Finset.prod_bij (fun a _ ↦ ⟨a.1, by omega⟩)
              (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
              (fun b _ ↦ ⟨⟨b.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
              (fun _ _ ↦ rfl)
      _ = (∏ a : Fin (q + 1), f ⟨a.1, by omega⟩) *
            ∏ a : Fin rem, f ⟨q + 1 + a.1, by omega⟩ :=
            Fin.prod_univ_add (fun i : Fin (q + 1 + rem) ↦ f ⟨i.1, by omega⟩)
  have hcongr24 : mkTildeDeriv ψ v s
      (Ideal.mul_mem_right (∏ a : Fin rem, f ⟨q + 1 + a.1, by omega⟩) _
        (prod_prefix_mem ψ f hf (q + 1) (by omega) (by omega))) =
      mkTildeDeriv ψ v s (prod_prefix_mem ψ f hf (2 * N + 4) (by omega) (by omega)) :=
    mkTildeDeriv_congr ψ _ _ rfl rfl hprod_24
  have hvs_24 :
      mkTildeDeriv ψ v s (prod_prefix_mem ψ f hf (2 * N + 4) (by omega) (by omega)) ∈ J :=
    hcongr24 ▸ hvs_24_raw
  have hw₂_choice : ∃ (w₂ : Fin n → K) (c₂ : K), c₂ ≠ 0 ∧
      (w₂ ⬝ᵥ fun i ↦ (s i : K)) • v - (v ⬝ᵥ fun i ↦ ((-s) i : K)) • w₂ = c₂ • v := by
    by_cases hvs0 : (v ⬝ᵥ fun i ↦ (s i : K)) = 0
    · obtain ⟨w₂, hw₂⟩ := exists_fin_dot_ne_zero (K := K) hs_ne
      refine ⟨w₂, w₂ ⬝ᵥ fun i ↦ (s i : K), hw₂, ?_⟩
      have hneg0 : (v ⬝ᵥ fun i ↦ ((-s) i : K)) = 0 := by
        simp only [dotProduct, Pi.neg_apply, Int.cast_neg, mul_neg, Finset.sum_neg_distrib,
          neg_eq_zero]
        exact hvs0
      rw [hneg0, zero_smul, sub_zero]
    · refine ⟨v, (2 : K) * (v ⬝ᵥ fun i ↦ (s i : K)), mul_ne_zero two_ne_zero hvs0, ?_⟩
      have hneg : (v ⬝ᵥ fun i ↦ ((-s) i : K)) = -(v ⬝ᵥ fun i ↦ (s i : K)) := by
        simp [dotProduct, Finset.sum_neg_distrib]
      rw [hneg, neg_smul, sub_neg_eq_add, ← add_smul, ← two_mul]
  obtain ⟨w₂, c₂, hc₂, hw₂_eq⟩ := hw₂_choice
  have hstep_v := mkTildeDeriv_lie_right ψ J w₂ v (-s) s (hf ⟨2 * N + 4, by omega⟩)
    (prod_prefix_mem ψ f hf (2 * N + 4) (by omega) (by omega)) hvs_24
  have hstep_v_simp :
      mkTildeDeriv ψ ((w₂ ⬝ᵥ fun i ↦ (s i : K)) • v - (v ⬝ᵥ fun i ↦ ((-s) i : K)) • w₂)
        (-s + s) (Ideal.mul_mem_right (∏ a : Fin (2 * N + 4), f ⟨a.1, by omega⟩) _
          (hf ⟨2 * N + 4, by omega⟩)) =
      c₂ • mkTildeDeriv ψ v 0 (prod_prefix_mem ψ f hf (2 * N + 5) (by omega) le_rfl) := by
    apply Subtype.ext; apply Subtype.ext
    change LoopWitt.deriv ((w₂ ⬝ᵥ fun i ↦ (s i : K)) • v -
      (v ⬝ᵥ fun i ↦ ((-s) i : K)) • w₂) (-s + s)
      (f ⟨2 * N + 4, by omega⟩ * ∏ a : Fin (2 * N + 4), f ⟨a.1, by omega⟩) =
      c₂ • LoopWitt.deriv v 0 (∏ a : Fin (2 * N + 5), f ⟨a.1, by omega⟩)
    rw [prod_prefix_succ f (2 * N + 4) (by omega), mul_comm (f ⟨2 * N + 4, by omega⟩),
      hw₂_eq, neg_add_cancel, LoopWitt.deriv_smul_left]
  rw [hstep_v_simp] at hstep_v
  have hsm := J.smul_mem c₂⁻¹ hstep_v
  rwa [smul_smul, inv_mul_cancel₀ hc₂, one_smul] at hsm

private theorem mkTildeDeriv_prod_subclaim_one (J : LieIdeal K (tildeDIdeal K n B ψ))
    [FiniteDimensional K (tildeDIdeal K n B ψ ⧸ J)]
    (hn2 : 2 ≤ n) (N : ℕ) (hN : Module.finrank K (tildeDIdeal K n B ψ ⧸ J) = N)
    {v : Fin n → K} (_hv : v ≠ 0) (f : Fin (2 * N + 5) → B)
    (hf : ∀ a, f a ∈ maxIdealOfChar ψ) :
    mkTildeDeriv ψ v 0 (prod_prefix_mem ψ f hf (2 * N + 5) (by omega) le_rfl) ∈ J := by
  classical
  let i₀ : Fin n := ⟨0, by omega⟩
  let u₀ : Fin n → K := Pi.single i₀ 1
  have hu₀ : u₀ ≠ 0 := fun h ↦ by have := congrFun h i₀; simp [u₀] at this
  let rSeq : Fin (N + 1) → (Fin n → ℤ) :=
    fun idx ↦ ((idx.1 + 1 : ℕ) : ℤ) • Pi.single i₀ 1
  have hrSeq_ne : ∀ idx : Fin (N + 1), rSeq idx ≠ 0 := fun idx h ↦ by
    have h1 := congrFun h i₀; simp [rSeq] at h1; omega
  have hrSeq_inj : Function.Injective rSeq := fun idx₁ idx₂ h ↦ by
    have h1 := congrFun h i₀
    simp only [rSeq, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
      Nat.cast_inj] at h1
    exact Fin.ext (by omega)
  let fVec : Fin (N + 1) → (tildeDIdeal K n B ψ ⧸ J) := fun idx ↦
    Submodule.Quotient.mk (mkTildeDeriv ψ u₀ (rSeq idx) (hf ⟨0, by omega⟩))
  have hnot_li : ¬ LinearIndependent K fVec := fun hli ↦ by
    have hle := hli.fintype_card_le_finrank
    rw [Fintype.card_fin, hN] at hle; omega
  rw [Fintype.not_linearIndependent_iff] at hnot_li
  obtain ⟨c, hc_sum, idx₀, hc_ne⟩ := hnot_li
  let S : Finset (Fin (N + 1)) := Finset.univ.filter fun idx ↦ c idx ≠ 0
  have hS_ne : S.Nonempty := ⟨idx₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc_ne⟩⟩
  have hS_card : S.card ≤ N + 1 := (Finset.card_le_univ S).trans (by rw [Fintype.card_fin])
  have hsum_J : (∑ idx ∈ S, mkTildeDeriv ψ (c idx • u₀) (rSeq idx)
      (prod_prefix_mem ψ f hf 1 le_rfl (by omega))) ∈ J := by
    have h1 : (∑ idx ∈ S, c idx • mkTildeDeriv ψ u₀ (rSeq idx) (hf ⟨0, by omega⟩)) ∈
        J.toSubmodule := by
      rw [← Submodule.Quotient.mk_eq_zero]
      change J.toSubmodule.mkQ
        (∑ idx ∈ S, c idx • mkTildeDeriv ψ u₀ (rSeq idx) (hf ⟨0, by omega⟩)) = 0
      rw [_root_.map_sum]
      simp_rw [_root_.map_smul]
      change (∑ idx ∈ S, c idx • fVec idx) = 0
      rw [← hc_sum]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun idx _ hnot ↦ ?_
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
      simp [hnot]
    have heq_sum :
        (∑ idx ∈ S, mkTildeDeriv ψ (c idx • u₀) (rSeq idx)
          (prod_prefix_mem ψ f hf 1 le_rfl (by omega))) =
        ∑ idx ∈ S, c idx • mkTildeDeriv ψ u₀ (rSeq idx) (hf ⟨0, by omega⟩) := by
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      apply Subtype.ext; apply Subtype.ext
      change LoopWitt.deriv (c idx • u₀) (rSeq idx) (∏ a : Fin 1, f ⟨a.1, by omega⟩) =
        c idx • LoopWitt.deriv u₀ (rSeq idx) (f ⟨0, by omega⟩)
      rw [Fin.prod_univ_one, LoopWitt.deriv_smul_left]
      rfl
    change (∑ idx ∈ S, mkTildeDeriv ψ (c idx • u₀) (rSeq idx)
      (prod_prefix_mem ψ f hf 1 le_rfl (by omega))) ∈ J.toSubmodule
    rw [heq_sum]
    exact h1
  have hind : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkN : k ≤ N + 1)
      (T : Finset (Fin (N + 1))) (hT_card : T.card = k)
      (uMap : Fin (N + 1) → (Fin n → K)) (huMap : ∀ idx ∈ T, uMap idx ≠ 0)
      (rMap : Fin (N + 1) → (Fin n → ℤ)) (hrMap_ne : ∀ idx ∈ T, rMap idx ≠ 0)
      (hrMap_inj : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → rMap i ≠ rMap j)
      (p : ℕ) (hp1 : 1 ≤ p) (hp_ub : p + 2 * k ≤ 2 * N + 3)
      (hT_J : (∑ idx ∈ T, mkTildeDeriv ψ (uMap idx) (rMap idx)
        (prod_prefix_mem ψ f hf p hp1 (by omega))) ∈ J),
      ∃ (w : Fin n → K) (q : ℕ) (hq1 : 1 ≤ q) (hq_ub : q ≤ 2 * N + 3),
        w ≠ 0 ∧ mkTildeDeriv ψ w 0 (prod_prefix_mem ψ f hf q hq1 (by omega)) ∈ J := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk1 hkN T hT_card uMap huMap rMap hrMap_ne hrMap_inj p hp1 hp_ub hT_J
      obtain ⟨idx₁, hidx₁⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
      let u₁ := uMap idx₁
      let r₁ := rMap idx₁
      have hu₁ : u₁ ≠ 0 := huMap idx₁ hidx₁
      have hr₁ : r₁ ≠ 0 := hrMap_ne idx₁ hidx₁
      have hv_choice : ∃ v₀ : Fin n → K,
          -((u₁ ⬝ᵥ fun i ↦ (r₁ i : K)) • v₀) - ((v₀ ⬝ᵥ fun i ↦ (r₁ i : K)) • u₁) ≠ 0 := by
        by_cases hdot : (u₁ ⬝ᵥ fun i ↦ (r₁ i : K)) = 0
        · obtain ⟨v₀, hv₀⟩ := exists_fin_dot_ne_zero (K := K) hr₁
          refine ⟨v₀, ?_⟩
          rw [hdot, zero_smul, neg_zero, zero_sub, neg_ne_zero]
          exact smul_ne_zero hv₀ hu₁
        · obtain ⟨v₀, hv₀_ne, hv₀_orth⟩ := exists_orth_ne_zero (K := K) hn2 r₁
          refine ⟨v₀, ?_⟩
          rw [hv₀_orth, zero_smul, sub_zero, neg_ne_zero]
          exact smul_ne_zero hdot hv₀_ne
      obtain ⟨v₀, hw₁_ne⟩ := hv_choice
      let rMap' : Fin (N + 1) → (Fin n → ℤ) := fun idx ↦ rMap idx - r₁
      let wFn : Fin (N + 1) → (Fin n → K) := fun idx ↦
        ((uMap idx ⬝ᵥ fun i ↦ ((-r₁) i : K)) • v₀) -
          ((v₀ ⬝ᵥ fun i ↦ ((rMap idx) i : K)) • uMap idx)
      have hw₁_eq : wFn idx₁ =
          -((u₁ ⬝ᵥ fun i ↦ (r₁ i : K)) • v₀) - ((v₀ ⬝ᵥ fun i ↦ (r₁ i : K)) • u₁) := by
        simp only [wFn, u₁, r₁, Pi.neg_apply, Int.cast_neg, dotProduct, mul_neg,
          Finset.sum_neg_distrib, neg_smul]
      let Y : tildeDIdeal K n B ψ := ∑ idx ∈ T, mkTildeDeriv ψ (wFn idx) (rMap' idx)
        (prod_prefix_mem ψ f hf (p + 1) (by omega) (by omega))
      have hY_J : Y ∈ J := by
        have hbr := J.lie_mem (x := mkTildeDeriv ψ v₀ (-r₁) (hf ⟨p, by omega⟩)) hT_J
        have heq : ⁅mkTildeDeriv ψ v₀ (-r₁) (hf ⟨p, by omega⟩),
            ∑ idx ∈ T, mkTildeDeriv ψ (uMap idx) (rMap idx)
              (prod_prefix_mem ψ f hf p hp1 (by omega))⁆ = -Y := by
          rw [lie_sum]
          have hterm : ∀ idx ∈ T,
              ⁅mkTildeDeriv ψ v₀ (-r₁) (hf ⟨p, by omega⟩),
                mkTildeDeriv ψ (uMap idx) (rMap idx)
                  (prod_prefix_mem ψ f hf p hp1 (by omega))⁆ =
              -mkTildeDeriv ψ (wFn idx) (rMap' idx)
                (prod_prefix_mem ψ f hf (p + 1) (by omega) (by omega)) := by
            intro idx _
            apply Subtype.ext; apply Subtype.ext
            change ⁅LoopWitt.deriv v₀ (-r₁) (f ⟨p, by omega⟩),
              LoopWitt.deriv (uMap idx) (rMap idx) (∏ a : Fin p, f ⟨a.1, by omega⟩)⁆ =
              -LoopWitt.deriv (wFn idx) (rMap' idx)
                (∏ a : Fin (p + 1), f ⟨a.1, by omega⟩)
            rw [LoopWitt.lie_deriv, ← LoopWitt.deriv_neg_left,
              prod_prefix_succ f p (by omega), mul_comm (f ⟨p, by omega⟩)]
            congr 1
            · simp only [wFn, neg_sub]
            · simp only [rMap']; abel
          rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib]
        rw [heq] at hbr
        exact neg_mem_iff.mp hbr
      let T' := T.erase idx₁
      have hT'_card : T'.card = k - 1 := by
        rw [Finset.card_erase_of_mem hidx₁, hT_card]
      by_cases hall_zero : ∀ idx ∈ T', wFn idx = 0
      · have hY_eq : Y = mkTildeDeriv ψ (wFn idx₁) 0
            (prod_prefix_mem ψ f hf (p + 1) (by omega) (by omega)) := by
          have hsplit := Finset.add_sum_erase T
            (fun idx ↦ mkTildeDeriv ψ (wFn idx) (rMap' idx)
              (prod_prefix_mem ψ f hf (p + 1) (by omega) (by omega))) hidx₁
          have hzero_sum : (∑ idx ∈ T', mkTildeDeriv ψ (wFn idx) (rMap' idx)
              (prod_prefix_mem ψ f hf (p + 1) (by omega) (by omega))) = 0 := by
            refine Finset.sum_eq_zero fun idx hidx ↦ ?_
            apply Subtype.ext; apply Subtype.ext
            change LoopWitt.deriv (wFn idx) (rMap' idx) _ = 0
            rw [hall_zero idx hidx, LoopWitt.deriv_zero_left]
          dsimp only [Y]
          rw [← hsplit, hzero_sum, add_zero]
          exact mkTildeDeriv_congr ψ _ _ rfl (by simp [rMap', r₁]) rfl
        rw [hY_eq] at hY_J
        exact ⟨wFn idx₁, p + 1, by omega, by omega, hw₁_eq ▸ hw₁_ne, hY_J⟩
      · push Not at hall_zero
        obtain ⟨idx₂, hidx₂, hw₂_ne⟩ := hall_zero
        have hne12 : idx₂ ≠ idx₁ := (Finset.mem_erase.mp hidx₂).1
        have hr21 : rMap' idx₂ ≠ 0 :=
          sub_ne_zero.mpr (hrMap_inj idx₂ (Finset.mem_erase.mp hidx₂).2 idx₁ hidx₁ hne12)
        obtain ⟨v', hv'⟩ := exists_fin_dot_ne_zero (K := K) hr21
        let uMap' : Fin (N + 1) → (Fin n → K) := fun idx ↦
          (v' ⬝ᵥ fun i ↦ ((rMap' idx) i : K)) • wFn idx
        let T'' := T'.filter fun idx ↦ uMap' idx ≠ 0
        have hidx₂_mem : idx₂ ∈ T'' := Finset.mem_filter.mpr ⟨hidx₂, smul_ne_zero hv' hw₂_ne⟩
        have hT''_sub : T'' ⊆ T' := Finset.filter_subset _ _
        have hT''_card_le : T''.card ≤ k - 1 := (Finset.card_le_card hT''_sub).trans hT'_card.le
        have hT''_card_pos : 1 ≤ T''.card := Finset.card_pos.mpr ⟨idx₂, hidx₂_mem⟩
        have hZ_J : (∑ idx ∈ T'', mkTildeDeriv ψ (uMap' idx) (rMap' idx)
            (prod_prefix_mem ψ f hf (p + 2) (by omega) (by omega))) ∈ J := by
          have hbr := J.lie_mem (x := mkTildeDeriv ψ v' 0 (hf ⟨p + 1, by omega⟩)) hY_J
          have heq : ⁅mkTildeDeriv ψ v' 0 (hf ⟨p + 1, by omega⟩), Y⁆ =
              ∑ idx ∈ T'', mkTildeDeriv ψ (uMap' idx) (rMap' idx)
                (prod_prefix_mem ψ f hf (p + 2) (by omega) (by omega)) := by
            simp only [Y, lie_sum]
            have hterm : ∀ idx ∈ T,
                ⁅mkTildeDeriv ψ v' 0 (hf ⟨p + 1, by omega⟩),
                  mkTildeDeriv ψ (wFn idx) (rMap' idx)
                    (prod_prefix_mem ψ f hf (p + 1) (by omega) (by omega))⁆ =
                mkTildeDeriv ψ (uMap' idx) (rMap' idx)
                  (prod_prefix_mem ψ f hf (p + 2) (by omega) (by omega)) := by
              intro idx _
              apply Subtype.ext; apply Subtype.ext
              change ⁅LoopWitt.deriv v' 0 (f ⟨p + 1, by omega⟩),
                LoopWitt.deriv (wFn idx) (rMap' idx)
                  (∏ a : Fin (p + 1), f ⟨a.1, by omega⟩)⁆ =
                LoopWitt.deriv (uMap' idx) (rMap' idx)
                  (∏ a : Fin (p + 2), f ⟨a.1, by omega⟩)
              rw [LoopWitt.lie_deriv, prod_prefix_succ f (p + 1) (by omega),
                mul_comm (f ⟨p + 1, by omega⟩)]
              have hzero_dot : (wFn idx ⬝ᵥ fun i ↦ ((0 : Fin n → ℤ) i : K)) = 0 := by
                simp [dotProduct]
              simp only [uMap', hzero_dot, zero_smul, sub_zero, zero_add]
            rw [Finset.sum_congr rfl hterm]
            symm
            refine Finset.sum_subset (hT''_sub.trans (Finset.erase_subset _ _))
              fun idx hidxT hnot ↦ ?_
            have hu0 : uMap' idx = 0 := by
              by_cases hmem' : idx ∈ T'
              · simp only [T'', Finset.mem_filter, hmem', true_and, not_not] at hnot
                exact hnot
              · have heq1 : idx = idx₁ := by
                  by_contra hne
                  exact hmem' (Finset.mem_erase.mpr ⟨hne, hidxT⟩)
                simp [uMap', rMap', heq1, r₁, dotProduct]
            apply Subtype.ext; apply Subtype.ext
            change LoopWitt.deriv (uMap' idx) (rMap' idx) _ = 0
            rw [hu0, LoopWitt.deriv_zero_left]
          rwa [heq] at hbr
        have hrMap'_ne : ∀ idx ∈ T'', rMap' idx ≠ 0 := fun idx hidx ↦ by
          have hmem' := hT''_sub hidx
          exact sub_ne_zero.mpr (hrMap_inj idx (Finset.mem_erase.mp hmem').2 idx₁ hidx₁
            (Finset.mem_erase.mp hmem').1)
        have hrMap'_inj : ∀ i ∈ T'', ∀ j ∈ T'', i ≠ j → rMap' i ≠ rMap' j :=
          fun i hi j hj hij hEq ↦ hrMap_inj i (Finset.mem_erase.mp (hT''_sub hi)).2
            j (Finset.mem_erase.mp (hT''_sub hj)).2 hij (sub_left_injective hEq)
        exact ih T''.card (by omega) hT''_card_pos (by omega) T'' rfl uMap'
          (fun idx hidx ↦ (Finset.mem_filter.mp hidx).2) rMap' hrMap'_ne hrMap'_inj
          (p + 2) (by omega) (by omega) hZ_J
  obtain ⟨w, q, hq1, hq_ub, hw_ne, hw_mem⟩ :=
    hind S.card (Finset.card_pos.mpr hS_ne) hS_card S rfl
      (fun idx ↦ c idx • u₀)
      (fun idx hidx ↦ smul_ne_zero (Finset.mem_filter.mp hidx).2 hu₀)
      rSeq (fun idx _ ↦ hrSeq_ne idx) (fun i _ j _ hij ↦ hrSeq_inj.ne hij)
      1 le_rfl (by omega) hsum_J
  exact mkTildeDeriv_finish_from_zero ψ J N hw_ne f hf q hq1 hq_ub hw_mem

private theorem mkTildeDeriv_prod_subclaim_two (J : LieIdeal K (tildeDIdeal K n B ψ))
    [FiniteDimensional K (tildeDIdeal K n B ψ ⧸ J)]
    (hn1 : n = 1) (N : ℕ) (hN : Module.finrank K (tildeDIdeal K n B ψ ⧸ J) = N)
    {v : Fin n → K} (_hv : v ≠ 0) (f : Fin (2 * N + 5) → B)
    (hf : ∀ a, f a ∈ maxIdealOfChar ψ) :
    mkTildeDeriv ψ v 0 (prod_prefix_mem ψ f hf (2 * N + 5) (by omega) le_rfl) ∈ J := by
  classical
  let i₀ : Fin n := ⟨0, by omega⟩
  let u₀ : Fin n → K := Pi.single i₀ 1
  have hu₀ : u₀ ≠ 0 := fun h ↦ by have := congrFun h i₀; simp [u₀] at this
  let rSeq : Fin (N + 1) → ℤ := fun idx ↦ ((idx.1 + 1 : ℕ) : ℤ)
  have hrSeq_pos : ∀ idx : Fin (N + 1), 0 < rSeq idx := fun idx ↦
    Nat.cast_pos.mpr (Nat.succ_pos idx.1)
  have hrSeq_mono : ∀ {a b : Fin (N + 1)}, a < b → rSeq a < rSeq b := by
    intro a b h
    simp only [rSeq]
    exact_mod_cast (by omega : a.1 + 1 < b.1 + 1)
  let fVec : Fin (N + 1) → (tildeDIdeal K n B ψ ⧸ J) := fun idx ↦
    Submodule.Quotient.mk (mkTildeDeriv ψ u₀ (rSeq idx • Pi.single i₀ 1) (hf ⟨0, by omega⟩))
  have hnot_li : ¬ LinearIndependent K fVec := fun hli ↦ by
    have hle := hli.fintype_card_le_finrank
    rw [Fintype.card_fin, hN] at hle; omega
  rw [Fintype.not_linearIndependent_iff] at hnot_li
  obtain ⟨c, hc_sum, idx₀, hc_ne⟩ := hnot_li
  let S : Finset (Fin (N + 1)) := Finset.univ.filter fun idx ↦ c idx ≠ 0
  have hS_ne : S.Nonempty := ⟨idx₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc_ne⟩⟩
  have hS_card : S.card ≤ N + 1 := (Finset.card_le_univ S).trans (by rw [Fintype.card_fin])
  have hsum_J : (∑ idx ∈ S, c idx • mkTildeDeriv ψ u₀ (rSeq idx • Pi.single i₀ 1)
      (prod_prefix_mem ψ f hf 1 le_rfl (by omega))) ∈ J := by
    have h1 : (∑ idx ∈ S, c idx • mkTildeDeriv ψ u₀ (rSeq idx • Pi.single i₀ 1)
        (hf ⟨0, by omega⟩)) ∈ J.toSubmodule := by
      rw [← Submodule.Quotient.mk_eq_zero]
      change J.toSubmodule.mkQ
        (∑ idx ∈ S, c idx • mkTildeDeriv ψ u₀ (rSeq idx • Pi.single i₀ 1) (hf ⟨0, by omega⟩)) =
        0
      rw [_root_.map_sum]
      simp_rw [_root_.map_smul]
      change (∑ idx ∈ S, c idx • fVec idx) = 0
      rw [← hc_sum]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun idx _ hnot ↦ ?_
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
      simp [hnot]
    have heq_sum :
        (∑ idx ∈ S, c idx • mkTildeDeriv ψ u₀ (rSeq idx • Pi.single i₀ 1)
          (prod_prefix_mem ψ f hf 1 le_rfl (by omega))) =
        ∑ idx ∈ S, c idx • mkTildeDeriv ψ u₀ (rSeq idx • Pi.single i₀ 1) (hf ⟨0, by omega⟩) := by
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      congr 1
      exact mkTildeDeriv_congr ψ _ _ rfl rfl (by simp)
    change (∑ idx ∈ S, c idx • mkTildeDeriv ψ u₀ (rSeq idx • Pi.single i₀ 1)
      (prod_prefix_mem ψ f hf 1 le_rfl (by omega))) ∈ J.toSubmodule
    rw [heq_sum]
    exact h1
  have hind1 : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkN : k ≤ N + 1)
      (T : Finset (Fin (N + 1))) (hT_card : T.card = k)
      (cMap : Fin (N + 1) → K) (hcMap : ∀ idx ∈ T, cMap idx ≠ 0)
      (rPrev : ℤ) (hrPrev : ∀ idx ∈ T, rPrev < rSeq idx)
      (p : ℕ) (hp1 : 1 ≤ p) (hp_ub : p + 2 * k ≤ 2 * N + 3)
      (hT_J : (∑ idx ∈ T, cMap idx • mkTildeDeriv ψ u₀ ((rSeq idx - rPrev) • Pi.single i₀ 1)
        (prod_prefix_mem ψ f hf p hp1 (by omega))) ∈ J),
      ∃ (q : ℕ) (hq1 : 1 ≤ q) (hq_ub : q ≤ 2 * N + 3),
        mkTildeDeriv ψ u₀ 0 (prod_prefix_mem ψ f hf q hq1 (by omega)) ∈ J := by
    intro k
    induction k with
    | zero => intro hk1; omega
    | succ k ih =>
      intro _ hkN T hT_card cMap hcMap rPrev hrPrev p hp1 hp_ub hT_J
      have hT_ne : T.Nonempty := Finset.card_pos.mp (by omega)
      let idx₁ := T.min' hT_ne
      have hidx₁ : idx₁ ∈ T := Finset.min'_mem T hT_ne
      let r₁ := rSeq idx₁
      have hr₁_gt : rPrev < r₁ := hrPrev idx₁ hidx₁
      let T' := T.erase idx₁
      have hT'_card : T'.card = k := by
        rw [Finset.card_erase_of_mem hidx₁, hT_card]; omega
      have hr₁_lt : ∀ idx ∈ T', r₁ < rSeq idx := fun idx hidx ↦ by
        have hne : idx ≠ idx₁ := (Finset.mem_erase.mp hidx).1
        have hle : idx₁ ≤ idx := Finset.min'_le T idx (Finset.mem_erase.mp hidx).2
        exact hrSeq_mono (lt_of_le_of_ne hle hne.symm)
      let Y₁ : tildeDIdeal K n B ψ :=
        ((2 : K) * ((r₁ - rPrev : ℤ) : K) * cMap idx₁) •
          mkTildeDeriv ψ u₀ 0 (prod_prefix_mem ψ f hf (p + 1) (by omega) (by omega)) +
        ∑ idx ∈ T',
          (((rSeq idx - rPrev : ℤ) + (r₁ - rPrev : ℤ) : ℤ) : K) • cMap idx •
            mkTildeDeriv ψ u₀ ((rSeq idx - r₁) • Pi.single i₀ 1)
              (prod_prefix_mem ψ f hf (p + 1) (by omega) (by omega))
      have hY₁_J : Y₁ ∈ J := by
        have hbr := J.lie_mem
          (x := mkTildeDeriv ψ u₀ (-(r₁ - rPrev) • Pi.single i₀ 1) (hf ⟨p, by omega⟩)) hT_J
        have heq : ⁅mkTildeDeriv ψ u₀ (-(r₁ - rPrev) • Pi.single i₀ 1) (hf ⟨p, by omega⟩),
            ∑ idx ∈ T, cMap idx • mkTildeDeriv ψ u₀ ((rSeq idx - rPrev) • Pi.single i₀ 1)
              (prod_prefix_mem ψ f hf p hp1 (by omega))⁆ = Y₁ := by
          rw [lie_sum]
          have hterm : ∀ idx ∈ T,
              ⁅mkTildeDeriv ψ u₀ (-(r₁ - rPrev) • Pi.single i₀ 1) (hf ⟨p, by omega⟩),
                cMap idx • mkTildeDeriv ψ u₀ ((rSeq idx - rPrev) • Pi.single i₀ 1)
                  (prod_prefix_mem ψ f hf p hp1 (by omega))⁆ =
              (((rSeq idx - rPrev : ℤ) + (r₁ - rPrev : ℤ) : ℤ) : K) • cMap idx •
                mkTildeDeriv ψ u₀ ((rSeq idx - r₁) • Pi.single i₀ 1)
                  (prod_prefix_mem ψ f hf (p + 1) (by omega) (by omega)) := by
            intro idx _
            rw [lie_smul]
            have h1 :
                ⁅mkTildeDeriv ψ u₀ (-(r₁ - rPrev) • Pi.single i₀ 1) (hf ⟨p, by omega⟩),
                  mkTildeDeriv ψ u₀ ((rSeq idx - rPrev) • Pi.single i₀ 1)
                    (prod_prefix_mem ψ f hf p hp1 (by omega))⁆ =
                (((rSeq idx - rPrev : ℤ) + (r₁ - rPrev : ℤ) : ℤ) : K) •
                  mkTildeDeriv ψ u₀ ((rSeq idx - r₁) • Pi.single i₀ 1)
                    (prod_prefix_mem ψ f hf (p + 1) (by omega) (by omega)) := by
              apply Subtype.ext; apply Subtype.ext
              change ⁅LoopWitt.deriv u₀ (-(r₁ - rPrev) • Pi.single i₀ 1) (f ⟨p, by omega⟩),
                LoopWitt.deriv u₀ ((rSeq idx - rPrev) • Pi.single i₀ 1)
                  (∏ a : Fin p, f ⟨a.1, by omega⟩)⁆ =
                (((rSeq idx - rPrev : ℤ) + (r₁ - rPrev : ℤ) : ℤ) : K) •
                  LoopWitt.deriv u₀ ((rSeq idx - r₁) • Pi.single i₀ 1)
                    (∏ a : Fin (p + 1), f ⟨a.1, by omega⟩)
              rw [lie_deriv_oneDim hn1, prod_prefix_succ f p (by omega),
                mul_comm (f ⟨p, by omega⟩)]
              have hsc : ((rSeq idx - rPrev : ℤ) : K) - ((-(r₁ - rPrev) : ℤ) : K) =
                  (((rSeq idx - rPrev : ℤ) + (r₁ - rPrev : ℤ) : ℤ) : K) := by
                push_cast; ring
              have hexp : -(r₁ - rPrev) + (rSeq idx - rPrev) = rSeq idx - r₁ := by ring
              rw [hsc, hexp]
            rw [h1, smul_comm (cMap idx)]
          rw [Finset.sum_congr rfl hterm, ← Finset.add_sum_erase _ _ hidx₁]
          have hcongr1 : mkTildeDeriv ψ u₀ ((rSeq idx₁ - r₁) • Pi.single i₀ 1)
              (prod_prefix_mem ψ f hf (p + 1) (by omega) (by omega)) =
              mkTildeDeriv ψ u₀ 0 (prod_prefix_mem ψ f hf (p + 1) (by omega) (by omega)) :=
            mkTildeDeriv_congr ψ _ _ rfl (by simp [r₁]) rfl
          have hsc1 : (((r₁ - rPrev : ℤ) + (r₁ - rPrev : ℤ) : ℤ) : K) =
              (2 : K) * ((r₁ - rPrev : ℤ) : K) := by
            push_cast; ring
          change (((r₁ - rPrev : ℤ) + (r₁ - rPrev : ℤ) : ℤ) : K) • cMap idx₁ •
              mkTildeDeriv ψ u₀ ((rSeq idx₁ - r₁) • Pi.single i₀ 1)
                (prod_prefix_mem ψ f hf (p + 1) (by omega) (by omega)) + _ = Y₁
          rw [hcongr1, hsc1, smul_smul]
        rwa [heq] at hbr
      by_cases hk0 : k = 0
      · have hT'_empty : T' = ∅ := Finset.card_eq_zero.mp (hT'_card.trans hk0)
        have hY₁_eq : Y₁ = ((2 : K) * ((r₁ - rPrev : ℤ) : K) * cMap idx₁) •
            mkTildeDeriv ψ u₀ 0 (prod_prefix_mem ψ f hf (p + 1) (by omega) (by omega)) := by
          simp [Y₁, hT'_empty]
        rw [hY₁_eq] at hY₁_J
        have hsc_ne : (2 : K) * ((r₁ - rPrev : ℤ) : K) * cMap idx₁ ≠ 0 :=
          mul_ne_zero (mul_ne_zero two_ne_zero
            (Int.cast_ne_zero.mpr (sub_ne_zero.mpr hr₁_gt.ne'))) (hcMap idx₁ hidx₁)
        have hmem1 : mkTildeDeriv ψ u₀ 0
            (prod_prefix_mem ψ f hf (p + 1) (by omega) (by omega)) ∈ J := by
          have hsm := J.smul_mem ((2 : K) * ((r₁ - rPrev : ℤ) : K) * cMap idx₁)⁻¹ hY₁_J
          rwa [smul_smul, inv_mul_cancel₀ hsc_ne, one_smul] at hsm
        exact ⟨p + 1, by omega, by omega, hmem1⟩
      · let cMap' : Fin (N + 1) → K := fun idx ↦
          ((rSeq idx - r₁ : ℤ) : K) *
            (((rSeq idx - rPrev : ℤ) + (r₁ - rPrev : ℤ) : ℤ) : K) * cMap idx
        have hcMap' : ∀ idx ∈ T', cMap' idx ≠ 0 := fun idx hidx ↦ by
          have h1 := hr₁_lt idx hidx
          have h2 : 0 < (rSeq idx - rPrev) + (r₁ - rPrev) := by omega
          exact mul_ne_zero
            (mul_ne_zero (Int.cast_ne_zero.mpr (sub_ne_zero.mpr h1.ne'))
              (Int.cast_ne_zero.mpr h2.ne'))
            (hcMap idx (Finset.mem_erase.mp hidx).2)
        have hY₂_J : (∑ idx ∈ T',
            cMap' idx • mkTildeDeriv ψ u₀ ((rSeq idx - r₁) • Pi.single i₀ 1)
              (prod_prefix_mem ψ f hf (p + 2) (by omega) (by omega))) ∈ J := by
          have hbr := J.lie_mem (x := mkTildeDeriv ψ u₀ 0 (hf ⟨p + 1, by omega⟩)) hY₁_J
          have heq : ⁅mkTildeDeriv ψ u₀ 0 (hf ⟨p + 1, by omega⟩), Y₁⁆ =
              ∑ idx ∈ T', cMap' idx • mkTildeDeriv ψ u₀ ((rSeq idx - r₁) • Pi.single i₀ 1)
                (prod_prefix_mem ψ f hf (p + 2) (by omega) (by omega)) := by
            simp only [Y₁, lie_add, lie_smul, lie_sum]
            have hkill0 : ⁅mkTildeDeriv ψ u₀ 0 (hf ⟨p + 1, by omega⟩),
                mkTildeDeriv ψ u₀ 0 (prod_prefix_mem ψ f hf (p + 1) (by omega) (by omega))⁆ =
                0 := by
              apply Subtype.ext; apply Subtype.ext
              change ⁅LoopWitt.deriv u₀ 0 (f ⟨p + 1, by omega⟩),
                LoopWitt.deriv u₀ 0 (∏ a : Fin (p + 1), f ⟨a.1, by omega⟩)⁆ = 0
              have hz0 : (0 : Fin n → ℤ) = (0 : ℤ) • Pi.single i₀ 1 := by simp
              rw [hz0, lie_deriv_oneDim hn1]
              simp
            rw [hkill0, smul_zero, zero_add]
            refine Finset.sum_congr rfl fun idx _ ↦ ?_
            have hinner :
                ⁅mkTildeDeriv ψ u₀ 0 (hf ⟨p + 1, by omega⟩),
                  mkTildeDeriv ψ u₀ ((rSeq idx - r₁) • Pi.single i₀ 1)
                    (prod_prefix_mem ψ f hf (p + 1) (by omega) (by omega))⁆ =
                ((rSeq idx - r₁ : ℤ) : K) •
                  mkTildeDeriv ψ u₀ ((rSeq idx - r₁) • Pi.single i₀ 1)
                    (prod_prefix_mem ψ f hf (p + 2) (by omega) (by omega)) := by
              apply Subtype.ext; apply Subtype.ext
              change ⁅LoopWitt.deriv u₀ 0 (f ⟨p + 1, by omega⟩),
                LoopWitt.deriv u₀ ((rSeq idx - r₁) • Pi.single i₀ 1)
                  (∏ a : Fin (p + 1), f ⟨a.1, by omega⟩)⁆ =
                ((rSeq idx - r₁ : ℤ) : K) •
                  LoopWitt.deriv u₀ ((rSeq idx - r₁) • Pi.single i₀ 1)
                    (∏ a : Fin (p + 2), f ⟨a.1, by omega⟩)
              have hz0 : (0 : Fin n → ℤ) = (0 : ℤ) • Pi.single i₀ 1 := by simp
              rw [hz0, lie_deriv_oneDim hn1, prod_prefix_succ f (p + 1) (by omega),
                mul_comm (f ⟨p + 1, by omega⟩), zero_add]
              simp only [Int.cast_sub, Int.cast_zero, sub_zero]
              rfl
            rw [hinner, smul_smul, smul_smul]
            congr 1
            dsimp only [cMap']
            ring
          rwa [heq] at hbr
        exact ih (by omega) (by omega) T' hT'_card cMap' hcMap' r₁ hr₁_lt
          (p + 2) (by omega) (by omega) hY₂_J
  obtain ⟨q, hq1, hq_ub, hu₀_mem⟩ :=
    hind1 S.card (Finset.card_pos.mpr hS_ne) hS_card S rfl c
      (fun idx hidx ↦ (Finset.mem_filter.mp hidx).2)
      0 (fun idx _ ↦ hrSeq_pos idx) 1 le_rfl (by omega)
      (by convert hsum_J using 2; simp [sub_zero])
  exact mkTildeDeriv_finish_from_zero ψ J N hu₀ f hf q hq1 hq_ub hu₀_mem

private theorem mkTildeDeriv_pow_mem (J : LieIdeal K (tildeDIdeal K n B ψ))
    [FiniteDimensional K (tildeDIdeal K n B ψ ⧸ J)]
    (N : ℕ) (hN : Module.finrank K (tildeDIdeal K n B ψ ⧸ J) = N)
    (v : Fin n → K) {b : B} (hb : b ∈ maxIdealOfChar ψ ^ (2 * N + 5)) :
    mkTildeDeriv ψ v 0 (Ideal.pow_le_self (by omega : 2 * N + 5 ≠ 0) hb) ∈ J := by
  by_cases hv : v = 0
  · subst hv
    have hz : (mkTildeDeriv ψ (0 : Fin n → K) (0 : Fin n → ℤ)
        (Ideal.pow_le_self (by omega : 2 * N + 5 ≠ 0) hb) : tildeDIdeal K n B ψ) = 0 := by
      apply Subtype.ext; apply Subtype.ext
      exact LoopWitt.deriv_zero_left 0 b
    rw [hz]; exact zero_mem J
  by_cases hn0 : n = 0
  · exfalso; apply hv; ext i; exact Fin.elim0 (hn0 ▸ i)
  have hprod_case : ∀ (f : Fin (2 * N + 5) → B) (hf : ∀ a, f a ∈ maxIdealOfChar ψ),
      mkTildeDeriv ψ v 0 (Ideal.pow_le_self (by omega : 2 * N + 5 ≠ 0)
        (by have hmem_prod : (∏ a : Fin (2 * N + 5), f a) ∈
                ∏ _a : Fin (2 * N + 5), maxIdealOfChar ψ :=
              Ideal.prod_mem_prod fun a _ ↦ hf a
            simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hmem_prod)) ∈
        J := fun f hf ↦ by
    by_cases hn2 : 2 ≤ n
    · have h := mkTildeDeriv_prod_subclaim_one ψ J hn2 N hN hv f hf
      rwa [mkTildeDeriv_congr ψ _ _ rfl rfl rfl] at h
    · have hn1 : n = 1 := by omega
      have h := mkTildeDeriv_prod_subclaim_two ψ J hn1 N hN hv f hf
      rwa [mkTildeDeriv_congr ψ _ _ rfl rfl rfl] at h
  have hcl_le : AddSubmonoid.closure {h : B |
        ∃ f : Fin (2 * N + 5) → B, (∀ i, f i ∈ maxIdealOfChar ψ) ∧ (∏ i, f i) = h} ≤
      (maxIdealOfChar ψ).toAddSubmonoid := by
    refine AddSubmonoid.closure_le.mpr ?_
    rintro _ ⟨f, hf, rfl⟩
    have h0 : (⟨0, by omega⟩ : Fin (2 * N + 5)) ∈ Finset.univ := Finset.mem_univ _
    rw [← Finset.mul_prod_erase Finset.univ _ h0]
    exact Ideal.mul_mem_right _ _ (hf ⟨0, by omega⟩)
  have hb_cl : b ∈ AddSubmonoid.closure {h : B |
      ∃ f : Fin (2 * N + 5) → B, (∀ i, f i ∈ maxIdealOfChar ψ) ∧ (∏ i, f i) = h} := by
    let S : AddSubmonoid B := AddSubmonoid.closure {h : B |
      ∃ f : Fin (2 * N + 5) → B, (∀ i, f i ∈ maxIdealOfChar ψ) ∧ (∏ i, f i) = h}
    let SMod : Submodule B B :=
      { carrier := S
        add_mem' := fun ha hb' ↦ S.add_mem ha hb'
        zero_mem' := S.zero_mem
        smul_mem' := fun c _ hx ↦ by
          induction hx using AddSubmonoid.closure_induction with
          | mem _ h₀ =>
            rcases h₀ with ⟨f, hf, rfl⟩
            refine AddSubmonoid.subset_closure ⟨fun i ↦ if i.1 = 0 then c * f i else f i,
              fun i ↦ by
                dsimp only
                split_ifs
                · exact Ideal.mul_mem_left _ c (hf i)
                · exact hf i,
              ?_⟩
            have hsplit : ∀ (m : ℕ) (hm : 0 < m) (g : Fin m → B),
                (∏ i : Fin m, if i.1 = 0 then c * g i else g i) = c * ∏ i : Fin m, g i := by
              intro m hm g
              cases m with
              | zero => omega
              | succ m =>
                rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
                simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ,
                  Nat.add_one_ne_zero, ↓reduceIte, mul_assoc]
            exact hsplit (2 * N + 5) (by omega) f
          | zero => rw [smul_eq_mul, mul_zero]; exact S.zero_mem
          | add x y _ _ hx hy => rw [smul_eq_mul, mul_add]; exact S.add_mem hx hy }
    refine (Submodule.span_le (p := SMod)).mpr (fun x hx ↦ AddSubmonoid.subset_closure hx)
      (mem_pow_ideal_span_products (maxIdealOfChar ψ) hb)
  have hmain : ∀ b₀ ∈ AddSubmonoid.closure {h : B |
        ∃ f : Fin (2 * N + 5) → B, (∀ i, f i ∈ maxIdealOfChar ψ) ∧ (∏ i, f i) = h},
      ∀ (hb₀ : b₀ ∈ maxIdealOfChar ψ), mkTildeDeriv ψ v 0 hb₀ ∈ J := by
    intro b₀ hb₀_cl
    induction hb₀_cl using AddSubmonoid.closure_induction with
    | mem _ h₀ =>
      intro hb₀
      rcases h₀ with ⟨f, hf, rfl⟩
      exact hprod_case f hf
    | zero =>
      intro hb₀
      have hz : mkTildeDeriv ψ v 0 hb₀ = 0 := by
        apply Subtype.ext; apply Subtype.ext; exact LoopWitt.deriv_zero_right v 0
      rw [hz]; exact zero_mem J
    | add a b ha_cl hb_cl iha ihb =>
      intro hb₀
      have hadd : mkTildeDeriv ψ v 0 hb₀ =
          mkTildeDeriv ψ v 0 (hcl_le ha_cl) + mkTildeDeriv ψ v 0 (hcl_le hb_cl) := by
        apply Subtype.ext; apply Subtype.ext; exact LoopWitt.deriv_add_right v 0 a b
      rw [hadd]
      exact J.add_mem (iha (hcl_le ha_cl)) (ihb (hcl_le hb_cl))
  exact hmain b hb_cl _

end ClaimHelpers

section ClaimAndLemma23

variable {K : Type*} {n : ℕ} {B : Type*} {V : Type*}
  [Field K] [CharZero K] [IsAlgClosed K] [CommRing B] [Algebra K B]
  [AddCommGroup V] [Module K V]
  [Module (AddMonoidAlgebra K (Fin n → ℤ) ⊗[K] B) V]
  [IsScalarTower K (AddMonoidAlgebra K (Fin n → ℤ) ⊗[K] B) V]
  [LieRingModule (LoopWitt K n B) V] [LieModule K (LoopWitt K n B) V]
  [IsAssociativeLoopWittModule K n B V]
  [LieModule.IsIrreducible K (LoopWitt K n B) V]

/-- **Claim in Lemma 2.3** (lines 300–333): for $N = \mathrm{finrank}_K(\widetilde{D} / \ker \rho)$,
the ideal $I_{2N + 6} = \mathrm{Der}_K(A) \otimes_K M^{2N + 6}$ annihilates $V/W$. -/
theorem derMaxIdealPow_le_ker
    (hwt : ∃ lam : Module.Dual K (loopCartan K n B), Nontrivial (LieModule.weightSpace V lam))
    (hfin : ∀ lam : Module.Dual K (loopCartan K n B),
      FiniteDimensional K (LieModule.weightSpace V lam)) :
    have _ : Nontrivial V := LieModule.nontrivial_of_isIrreducible K (LoopWitt K n B) V
    have _ : Nontrivial B := nontrivial_base_of_nontrivial (K := K) (n := n) (V := V)
    let _ := instLieRingModuleShiftAugQuotient hwt hfin
    have _ := instLieModuleShiftAugQuotient hwt hfin
    derMaxIdealPowIdeal K n B (centralChar hwt hfin)
      (2 * Module.finrank K
        (tildeDIdeal K n B (centralChar hwt hfin) ⧸
          (LieModule.ker K (D2Subalg K n B (centralChar hwt hfin))
            (V ⧸ shiftAugSubmodule K n B V)).comap
              (tildeDIdeal K n B (centralChar hwt hfin)).incl) + 6) ≤
      LieModule.ker K (D2Subalg K n B (centralChar hwt hfin))
        (V ⧸ shiftAugSubmodule K n B V) := by
  have _ : Nontrivial V := LieModule.nontrivial_of_isIrreducible K (LoopWitt K n B) V
  have _ : Nontrivial B := nontrivial_base_of_nontrivial (K := K) (n := n) (V := V)
  let _ := instLieRingModuleShiftAugQuotient hwt hfin
  have _ := instLieModuleShiftAugQuotient hwt hfin
  let ψ := centralChar hwt hfin
  let D₂ := D2Subalg K n B ψ
  let Dtilde := tildeDIdeal K n B ψ
  let Q := V ⧸ shiftAugSubmodule K n B V
  let J : LieIdeal K Dtilde := (LieModule.ker K D₂ Q).comap Dtilde.incl
  let N := Module.finrank K (Dtilde ⧸ J)
  have hQ_fin : FiniteDimensional K Q := by
    obtain ⟨α, hdir⟩ := exists_alpha_isInternal_loopWittWeightSpace (K := K) (n := n) (V := V) hwt
    have _ : FiniteDimensional K (LieModule.weightSpace V (loopCartanWeight K n B α)) :=
      hfin (loopCartanWeight K n B α)
    exact (shiftAugQuotEquivWeightSpace α hdir).finiteDimensional
  let ρ : Dtilde →ₗ⁅K⁆ Module.End K Q := (LieModule.toEnd K D₂ Q).comp Dtilde.incl
  have hJ_eq : J = ρ.ker := by
    ext x
    rw [LieIdeal.mem_comap, LieModule.mem_ker, LieHom.mem_ker, LinearMap.ext_iff]
    rfl
  have hN_fin : FiniteDimensional K (Dtilde ⧸ J) := by
    rw [hJ_eq]; exact ρ.quotKerEquivRange.symm.toLinearEquiv.finiteDimensional
  have hderiv_zero_mem : ∀ (v : Fin n → K) {b : B}
      (hb : b ∈ maxIdealOfChar ψ ^ (2 * N + 5)),
      mkTildeDeriv ψ v 0 (Ideal.pow_le_self (by omega : 2 * N + 5 ≠ 0) hb) ∈ J :=
    fun v _ hb ↦ mkTildeDeriv_pow_mem ψ J N rfl v hb
  suffices hgoal :
      derMaxIdealPowIdeal K n B ψ (2 * N + 6) ≤ LieModule.ker K D₂ Q by
    exact hgoal
  intro x hx
  have hspan : ∀ y ∈ (derMaxIdealPowSubalg K n B ψ (2 * N + 6)).toSubmodule,
      ∀ hy : y ∈ D₂, (⟨y, hy⟩ : D₂) ∈ LieModule.ker K D₂ Q := by
    intro y hy
    induction hy using Submodule.span_induction with
    | zero =>
      intro hy0
      have hz : (⟨0, hy0⟩ : D₂) = 0 := Subtype.ext rfl
      rw [hz]; exact zero_mem _
    | add y₁ y₂ hy₁ hy₂ ih₁ ih₂ =>
      intro hy12
      have h1 : y₁ ∈ D₂ := derMaxIdealPowSubalg_le_D2Subalg (by omega) hy₁
      have h2 : y₂ ∈ D₂ := derMaxIdealPowSubalg_le_D2Subalg (by omega) hy₂
      have heq : (⟨y₁ + y₂, hy12⟩ : D₂) = ⟨y₁, h1⟩ + ⟨y₂, h2⟩ := Subtype.ext rfl
      rw [heq]; exact add_mem (ih₁ h1) (ih₂ h2)
    | smul c y₁ hy₁ ih =>
      intro hyc
      have h1 : y₁ ∈ D₂ := derMaxIdealPowSubalg_le_D2Subalg (by omega) hy₁
      have heq : (⟨c • y₁, hyc⟩ : D₂) = c • ⟨y₁, h1⟩ := Subtype.ext rfl
      rw [heq]; exact Submodule.smul_mem _ c (ih h1)
    | mem _ hy₀ =>
      intro hy2
      rcases hy₀ with ⟨u, s, m, hm, rfl⟩
      suffices hJ_mem : mkTildeDeriv ψ u s (Ideal.pow_le_self (by omega : 2 * N + 6 ≠ 0) hm) ∈ J by
        exact hJ_mem
      by_cases hu : u = 0
      · subst hu
        have hz : mkTildeDeriv ψ 0 s (Ideal.pow_le_self (by omega : 2 * N + 6 ≠ 0) hm) = 0 := by
          apply Subtype.ext; apply Subtype.ext; exact LoopWitt.deriv_zero_left s m
        rw [hz]; exact zero_mem J
      by_cases hs : s = 0
      · subst hs
        exact hderiv_zero_mem u (Ideal.pow_le_pow_right (by omega : 2 * N + 5 ≤ 2 * N + 6) hm)
      obtain ⟨v, hv⟩ := exists_fin_dot_ne_zero (K := K) hs
      have hexp : 2 * N + 6 = (2 * N + 5) + 1 := by omega
      have hm' : m ∈ maxIdealOfChar ψ ^ (2 * N + 5) * maxIdealOfChar ψ := by
        rwa [← pow_succ, ← hexp]
      have hmul : ∃ hz : m ∈ maxIdealOfChar ψ, mkTildeDeriv ψ u s hz ∈ J := by
        refine Submodule.mul_induction_on hm' ?_ ?_
        · intro b' hb' b hb
          refine ⟨Ideal.mul_mem_right b _ (Ideal.pow_le_self (by omega : 2 * N + 5 ≠ 0) hb'), ?_⟩
          have hbr := mkTildeDeriv_lie_right ψ J u v s 0 hb
            (Ideal.pow_le_self (by omega : 2 * N + 5 ≠ 0) hb') (hderiv_zero_mem v hb')
          have hbr_simp :
              mkTildeDeriv ψ ((u ⬝ᵥ fun i ↦ ((0 : Fin n → ℤ) i : K)) • v -
                (v ⬝ᵥ fun i ↦ (s i : K)) • u) (s + 0)
                (Ideal.mul_mem_right b' _ hb) =
              (-(v ⬝ᵥ fun i ↦ (s i : K))) •
                mkTildeDeriv ψ u s (Ideal.mul_mem_right b _
                  (Ideal.pow_le_self (by omega : 2 * N + 5 ≠ 0) hb')) := by
            apply Subtype.ext; apply Subtype.ext
            change LoopWitt.deriv ((u ⬝ᵥ fun i ↦ ((0 : Fin n → ℤ) i : K)) • v -
              (v ⬝ᵥ fun i ↦ (s i : K)) • u) (s + 0) (b * b') =
              (-(v ⬝ᵥ fun i ↦ (s i : K))) • LoopWitt.deriv u s (b' * b)
            have hdot0 : (u ⬝ᵥ fun i ↦ ((0 : Fin n → ℤ) i : K)) = 0 := by simp [dotProduct]
            rw [hdot0, zero_smul, zero_sub, add_zero, mul_comm b b', LoopWitt.deriv_neg_left,
              LoopWitt.deriv_smul_left, neg_smul]
          rw [hbr_simp] at hbr
          have hneg_ne : (-(v ⬝ᵥ fun i ↦ (s i : K))) ≠ 0 := neg_ne_zero.mpr hv
          have hsm := J.smul_mem (-(v ⬝ᵥ fun i ↦ (s i : K)))⁻¹ hbr
          rwa [smul_smul, inv_mul_cancel₀ hneg_ne, one_smul] at hsm
        · rintro a b ⟨ha, haJ⟩ ⟨hb, hbJ⟩
          refine ⟨Ideal.add_mem _ ha hb, ?_⟩
          have hadd : mkTildeDeriv ψ u s (Ideal.add_mem _ ha hb) =
              mkTildeDeriv ψ u s ha + mkTildeDeriv ψ u s hb := by
            apply Subtype.ext; apply Subtype.ext; exact LoopWitt.deriv_add_right u s a b
          rw [hadd]
          exact J.add_mem haJ hbJ
      exact hmul.2
  exact hspan x.1 hx x.2

/-- **Lemma 2.3** (`` of `arXiv:2105.03722`): for any $u \in K^n$ and $b \in B$,
$D(u, 0) b$ acts as a scalar on $V_\alpha$. -/
theorem exists_loopDeriv_zero_smul_weightSpace [Nontrivial B]
    (hwt : ∃ lam : Module.Dual K (loopCartan K n B), Nontrivial (LieModule.weightSpace V lam))
    (hfin : ∀ lam : Module.Dual K (loopCartan K n B),
      FiniteDimensional K (LieModule.weightSpace V lam))
    (α : Fin n → K)
    (hdir : DirectSum.IsInternal
      (fun m : Fin n → ℤ ↦
        LieModule.weightSpace V (loopCartanWeight K n B (α + fun i ↦ (m i : K)))))
    (u : Fin n → K) (b : B) :
    ∃ c : K, ∀ v : LieModule.weightSpace V (loopCartanWeight K n B α),
      ⁅LoopWitt.deriv u 0 b, (v : V)⁆ = c • (v : V) := by
  have _ : Nontrivial V := LieModule.nontrivial_of_isIrreducible K (LoopWitt K n B) V
  let _ := instLieRingModuleShiftAugQuotient hwt hfin
  have _ := instLieModuleShiftAugQuotient hwt hfin
  let ψ := centralChar hwt hfin
  let D₂ := D2Subalg K n B ψ
  let Q := V ⧸ shiftAugSubmodule K n B V
  let N := Module.finrank K (tildeDIdeal K n B ψ ⧸
    (LieModule.ker K D₂ Q).comap (tildeDIdeal K n B ψ).incl)
  have hQ_fin : FiniteDimensional K Q := by
    have _ : FiniteDimensional K (LieModule.weightSpace V (loopCartanWeight K n B α)) :=
      hfin (loopCartanWeight K n B α)
    exact (shiftAugQuotEquivWeightSpace α hdir).finiteDimensional
  have hirrQ : LieModule.IsIrreducible K D₂ Q :=
    isIrreducible_shiftAugQuotient_D2Subalg hwt hfin α hdir
  have hder_ker : LieAlgebra.derivedSeriesOfIdeal K D₂ (2 * N + 6) (tildeDIdeal K n B ψ) ≤
      LieModule.ker K D₂ Q := by
    refine (derivedSeriesOfIdeal_tildeDIdeal_le ψ (2 * N + 6)).trans ?_
    have hle_pow : 2 * N + 6 ≤ 2 ^ (2 * N + 6) := (Nat.lt_two_pow_self).le
    refine (show derMaxIdealPowIdeal K n B ψ (2 ^ (2 * N + 6)) ≤
        derMaxIdealPowIdeal K n B ψ (2 * N + 6) from
      fun x hx ↦ derMaxIdealPowSubalg_anti hle_pow hx).trans (derMaxIdealPow_le_ker hwt hfin)
  let x : D₂ := ⟨IElem ψ u 0 b 1, IElem_mem_D2Subalg ψ u 0 b 1⟩
  have hx_tilde : x ∈ tildeDIdeal K n B ψ := by
    change IElem ψ u 0 b 1 ∈ derMaxIdealPowSubalg K n B ψ 1
    have heq : IElem ψ u 0 b 1 = LoopWitt.deriv u 0 (algebraMap K B (ψ b) - b) := by
      simp [IElem_def, LoopWitt.deriv_sub_right, LoopWitt.deriv_smul_right,
        Algebra.algebraMap_eq_smul_one]
    rw [heq]
    refine deriv_mem_derMaxIdealPowSubalg u 0 ?_
    rw [pow_one, mem_maxIdealOfChar_iff, map_sub, AlgHom.commutes, Algebra.algebraMap_self,
      RingHom.id_apply, sub_self]
  obtain ⟨c₀, hc₀⟩ :=
    _root_.LieModule.exists_smul_of_mem_of_derivedSeriesOfIdeal_le_ker hder_ker hx_tilde
  refine ⟨ψ b * (u ⬝ᵥ α) - c₀, fun v ↦ ?_⟩
  have hT1_act : T1Op u 0 b 1 (v : V) = c₀ • (v : V) := by
    let v' : LieModule.weightSpace V (loopCartanWeight K n B α) :=
      D1ToEndWeightSpace α ⟨T1Op u 0 b 1, T1Op_mem_D1Subalg u 0 b 1⟩ v
    have hv' : v' = c₀ • v := by
      apply (shiftAugQuotEquivWeightSpace α hdir).injective
      rw [shiftAugQuotEquivWeightSpace_apply, _root_.map_smul, shiftAugQuotEquivWeightSpace_apply]
      dsimp only [v']
      rw [D1ToEndWeightSpace_apply α ⟨T1Op u 0 b 1, T1Op_mem_D1Subalg u 0 b 1⟩ v,
        mk_T1Op_eq_IElem_lie hwt hfin]
      have hhc := hc₀ (Submodule.Quotient.mk (v : V))
      rwa [lie_mk_shiftAugQuotient hwt hfin] at hhc
    rw [← D1ToEndWeightSpace_apply α ⟨T1Op u 0 b 1, T1Op_mem_D1Subalg u 0 b 1⟩ v]
    exact congrArg Subtype.val hv'
  have hT1_expand : T1Op u 0 b 1 (v : V) =
      (ψ b * (u ⬝ᵥ α)) • (v : V) - ⁅LoopWitt.deriv u 0 b, (v : V)⁆ := by
    rw [T1Op_apply, mul_one, TOp4_apply, neg_zero]
    have hwt_v := (LieModule.mem_weightSpace (loopCartanWeight K n B α) (v : V)).mp v.2
      (toLoopCartan K n B
        ⟨wittSemiDirectDeriv u 0, wittSemiDirectDeriv_zero_mem_wittSemiDirectCartan u⟩)
    rw [LieSubalgebra.coe_bracket_of_module, coe_toLoopCartan,
      loopCartanWeight_apply_toLoopCartan, ← LoopWitt.deriv_def,
      show (⟨wittSemiDirectDeriv u 0,
          wittSemiDirectDeriv_zero_mem_wittSemiDirectCartan u⟩ : wittSemiDirectCartan K n) =
          ⟨(0 : K) • wittMonomial 0 + wittSemiDirectDeriv u 0,
            mem_wittSemiDirectCartan_iff.mpr ⟨0, u, by simp⟩⟩ from Subtype.ext (by simp),
      wittCartanWeight_apply_mk, zero_add] at hwt_v
    rw [hwt_v, lie_smul, monomial_zero_lie_eq_smul hwt hfin, smul_smul, mul_comm]
  rw [hT1_expand, sub_eq_iff_eq_add] at hT1_act
  have hres : ⁅LoopWitt.deriv u 0 b, (v : V)⁆ = (ψ b * (u ⬝ᵥ α) - c₀) • (v : V) := by
    rw [sub_smul]
    exact eq_sub_of_add_eq' hT1_act.symm
  exact hres

end ClaimAndLemma23

end Papers.arxiv_2105_03722
