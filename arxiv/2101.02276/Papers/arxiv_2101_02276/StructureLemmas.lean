module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hasan M S Shlaka, "Local Systems of Simple
   Locally Finite Associative Algebras", arXiv:2101.02276, https://arxiv.org/abs/2101.02276.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_02276.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Jacobson.Semiprimary

/-!
# Finite-Dimensional Non-Unital Algebra Structure Lemmas

Auxiliary structural results for finite-dimensional non-unital associative algebras over a field
`F`, supporting Section 4 and Section 5 of `arXiv:2101.02276`:
- Stabilization of the descending chain of powers `B ^ n` and perfectness of `perfectCore B`.
- Nilpotency and subalgebra monotonicity of the non-unital Jacobson radical
  `TauCeti.nonUnitalJacobson F B`.

## Main declarations

- `Papers.«arxiv-2101.02276».subalgMul_subalgPow_eq`: product law `B^m * B^n = B^(m + n)` for
  positive powers of a non-unital subalgebra.
- `Papers.«arxiv-2101.02276».exists_subalgPow_stabilizes`: the descending chain of powers `B^n`
  stabilizes for every finite-dimensional subalgebra `B`.
- `Papers.«arxiv-2101.02276».exists_perfectCore_eq_subalgPow`: `perfectCore B` equals a finite
  stabilization power `subalgPow B N`.
- `Papers.«arxiv-2101.02276».isPerfectAlgebra_perfectCore`: `perfectCore B` is perfect for every
  finite-dimensional subalgebra `B`.
- `Papers.«arxiv-2101.02276».exists_nilpotent_nonUnitalJacobson`: `TauCeti.nonUnitalJacobson F B`
  is nilpotent when `B` is finite-dimensional.
- `Papers.«arxiv-2101.02276».exists_nonUnitalPow_eq_zero_of_mem_nonUnitalJacobson`: uniform
  nilpotency exponent for elements of `TauCeti.nonUnitalJacobson F B`.
- `Papers.«arxiv-2101.02276».nonUnitalJacobson_inf_le`: `B₁ ∩ rad B₂ ≤ rad B₁` for
  finite-dimensional subalgebras `B₁ ≤ B₂`.
- `Papers.«arxiv-2101.02276».nonUnitalJacobson_ne_top_of_isPerfectAlgebra`: a nontrivial
  finite-dimensional perfect subalgebra is not contained in its Jacobson radical.

## Source correspondence

- `arXiv:2101.02276`, Section 4 (`thm:Perfect local system`, `lem:BavStr&BavRow`,
  `thm:simple has perfect local`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2101_02276

section PowerStabilization

variable {F : Type*} {A : Type*} [Field F] [NonUnitalRing A] [Module F A]
  [IsScalarTower F A A] [SMulCommClass F A A]

private lemma subalgMul_assoc (B₁ B₂ B₃ : NonUnitalSubalgebra F A) :
    Submodule.span F {z : A | ∃ x ∈ subalgMul B₁ B₂, ∃ y ∈ B₃, z = x * y} =
      Submodule.span F {z : A | ∃ x ∈ B₁, ∃ y ∈ subalgMul B₂ B₃, z = x * y} := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨u, hu, y, hy, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨a, ha, b, hb, rfl⟩
      rw [mul_assoc]
      exact Submodule.subset_span ⟨a, ha, b * y, mul_mem_subalgMul hb hy, rfl⟩
    · simp
    · intro u₁ u₂ _ _ h₁ h₂
      rw [add_mul]
      exact add_mem h₁ h₂
    · intro c u₁ _ h₁
      rw [smul_mul_assoc]
      exact Submodule.smul_mem _ c h₁
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, hx, v, hv, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨b, hb, c, hc, rfl⟩
      rw [← mul_assoc]
      exact Submodule.subset_span ⟨x * b, mul_mem_subalgMul hx hb, c, hc, rfl⟩
    · simp
    · intro v₁ v₂ _ _ h₁ h₂
      rw [mul_add]
      exact add_mem h₁ h₂
    · intro c v₁ _ h₁
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ c h₁

/-- Product of two positive powers of a non-unital subalgebra: `B^m * B^n = B^(m + n)`. -/
theorem subalgMul_subalgPow_eq (B : NonUnitalSubalgebra F A) :
    ∀ {m n : ℕ}, 1 ≤ m → 1 ≤ n →
      subalgMul (subalgPow B m) (subalgPow B n) = (subalgPow B (m + n)).toSubmodule
  | 0, _, hm, _ => by omega
  | 1, n, _, hn => by
    rw [subalgPow_one, Nat.add_comm, subalgPow_succ_toSubmodule B hn]
  | m + 2, n, _, hn => by
    have h1 : (subalgPow B (m + 2)).toSubmodule = subalgMul B (subalgPow B (m + 1)) :=
      subalgPow_succ_toSubmodule B (by omega)
    have h2 : (subalgPow B (m + 2 + n)).toSubmodule =
        subalgMul B (subalgPow B (m + 1 + n)) := by
      rw [show m + 2 + n = (m + 1 + n) + 1 by omega]
      exact subalgPow_succ_toSubmodule B (by omega)
    have h3 : subalgMul (subalgPow B (m + 1)) (subalgPow B n) =
        (subalgPow B (m + 1 + n)).toSubmodule :=
      subalgMul_subalgPow_eq B (by omega) hn
    rw [h2]
    calc subalgMul (subalgPow B (m + 2)) (subalgPow B n)
      _ = Submodule.span F {z : A | ∃ x ∈ subalgMul B (subalgPow B (m + 1)),
            ∃ y ∈ subalgPow B n, z = x * y} := by
          simp only [subalgMul_def, ← NonUnitalSubalgebra.mem_toSubmodule, h1]
      _ = Submodule.span F {z : A | ∃ x ∈ B,
            ∃ y ∈ subalgMul (subalgPow B (m + 1)) (subalgPow B n), z = x * y} :=
          subalgMul_assoc B (subalgPow B (m + 1)) (subalgPow B n)
      _ = subalgMul B (subalgPow B (m + 1 + n)) := by
          ext z
          simp only [subalgMul_def, ← NonUnitalSubalgebra.mem_toSubmodule] at h3 ⊢
          rw [h3]

private lemma finiteDimensional_subalgPow (B : NonUnitalSubalgebra F A) [FiniteDimensional F B]
    (n : ℕ) : FiniteDimensional F (subalgPow B n).toSubmodule := by
  have hle : (subalgPow B n).toSubmodule ≤ B.toSubmodule := subalgPow_le B n
  exact FiniteDimensional.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

private lemma finrank_subalgPow_le (B : NonUnitalSubalgebra F A) [FiniteDimensional F B] (n : ℕ) :
    Module.finrank F (subalgPow B n).toSubmodule ≤ Module.finrank F B.toSubmodule :=
  Submodule.finrank_mono (subalgPow_le B n)

private lemma exists_subalgPow_eq_succ_aux (B : NonUnitalSubalgebra F A) [FiniteDimensional F B] :
    ∀ (d : ℕ) (n : ℕ), 1 ≤ n →
      Module.finrank F (subalgPow B n).toSubmodule ≤ d →
      ∃ N, n ≤ N ∧ subalgPow B (N + 1) = subalgPow B N
  | 0, n, _, hd => by
    have hfin1 := finiteDimensional_subalgPow B (n + 1)
    have hfin0 := finiteDimensional_subalgPow B n
    refine ⟨n, le_rfl, NonUnitalSubalgebra.toSubmodule_inj.mp ?_⟩
    have hle : (subalgPow B (n + 1)).toSubmodule ≤ (subalgPow B n).toSubmodule :=
      subalgPow_antitone B (Nat.le_succ n)
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    have h1 : Module.finrank F (subalgPow B (n + 1)).toSubmodule ≤
        Module.finrank F (subalgPow B n).toSubmodule := Submodule.finrank_mono hle
    omega
  | d + 1, n, hn, hd => by
    by_cases heq : subalgPow B (n + 1) = subalgPow B n
    · exact ⟨n, le_rfl, heq⟩
    · have hfin1 := finiteDimensional_subalgPow B (n + 1)
      have hfin0 := finiteDimensional_subalgPow B n
      have hle : (subalgPow B (n + 1)).toSubmodule ≤ (subalgPow B n).toSubmodule :=
        subalgPow_antitone B (Nat.le_succ n)
      have hlt : Module.finrank F (subalgPow B (n + 1)).toSubmodule <
          Module.finrank F (subalgPow B n).toSubmodule := by
        refine lt_of_le_of_ne (Submodule.finrank_mono hle) fun hfin ↦ heq ?_
        exact NonUnitalSubalgebra.toSubmodule_inj.mp (Submodule.eq_of_le_of_finrank_eq hle hfin)
      obtain ⟨N, hNle, hNeq⟩ :=
        exists_subalgPow_eq_succ_aux B d (n + 1) (by omega) (by omega)
      exact ⟨N, by omega, hNeq⟩

/-- In a finite-dimensional non-unital subalgebra `B`, the descending chain `B^n` stabilizes at
some `N ≥ 1`. -/
theorem exists_subalgPow_stabilizes (B : NonUnitalSubalgebra F A) [FiniteDimensional F B] :
    ∃ N, 1 ≤ N ∧ ∀ k ≥ N, subalgPow B k = subalgPow B N := by
  obtain ⟨N, hN1, hNsucc⟩ :=
    exists_subalgPow_eq_succ_aux B (Module.finrank F B.toSubmodule) 1 le_rfl
      (finrank_subalgPow_le B 1)
  refine ⟨N, hN1, fun k hk ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show N + (m + 1) = (N + m) + 1 by omega]
    have h1 : (subalgPow B ((N + m) + 1)).toSubmodule = subalgMul B (subalgPow B (N + m)) :=
      subalgPow_succ_toSubmodule B (by omega)
    have h2 : (subalgPow B (N + 1)).toSubmodule = subalgMul B (subalgPow B N) :=
      subalgPow_succ_toSubmodule B hN1
    rw [ih (by omega)] at h1
    rw [← h2] at h1
    exact (NonUnitalSubalgebra.toSubmodule_inj.mp h1).trans hNsucc

/-- For a finite-dimensional subalgebra `B`, `perfectCore B` equals `subalgPow B N` for some
stabilization index `N ≥ 1`. -/
theorem exists_perfectCore_eq_subalgPow (B : NonUnitalSubalgebra F A) [FiniteDimensional F B] :
    ∃ N, 1 ≤ N ∧ (∀ k ≥ N, subalgPow B k = subalgPow B N) ∧ perfectCore B = subalgPow B N := by
  obtain ⟨N, hN1, hstab⟩ := exists_subalgPow_stabilizes B
  refine ⟨N, hN1, hstab, le_antisymm (perfectCore_le B hN1) ?_⟩
  intro x hx
  rw [perfectCore_def, NonUnitalAlgebra.mem_iInf]
  intro m
  by_cases hkN : N ≤ m.1
  · rwa [hstab m.1 hkN]
  · have hm1 := m.2
    exact subalgPow_antitone B (by omega) hx

/-- For every finite-dimensional non-unital subalgebra `B`, `perfectCore B` is perfect. -/
theorem isPerfectAlgebra_perfectCore (B : NonUnitalSubalgebra F A) [FiniteDimensional F B] :
    IsPerfectAlgebra (perfectCore B) := by
  obtain ⟨N, hN1, hstab, hcore⟩ := exists_perfectCore_eq_subalgPow B
  rw [IsPerfectAlgebra_def, hcore, subalgMul_subalgPow_eq B hN1 hN1, hstab (N + N) (by omega)]

end PowerStabilization

section JacobsonFiniteDim

variable {F : Type*} [Field F]

/-- Every finite-dimensional non-unital `F`-algebra `B` has a finite-dimensional external
unitization `Unitization F B`. -/
scoped instance instFiniteDimensionalUnitization (B : Type*) [NonUnitalRing B] [Module F B]
    [FiniteDimensional F B] :
    FiniteDimensional F (Unitization F B) := by
  let e : Unitization F B ≃ₗ[F] F × B :=
    { toFun := fun u ↦ (u.fst, u.snd)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun p ↦ Unitization.inl p.1 + (p.2 : Unitization F B)
      left_inv := fun u ↦ by ext <;> simp
      right_inv := fun p ↦ by ext <;> simp }
  exact FiniteDimensional.of_injective e.toLinearMap e.injective

/-- Right-associated non-unital product `x * (y₁ * ... * yₖ)`. -/
def nonUnitalChainProd {R : Type*} [Mul R] : R → List R → R
  | x, [] => x
  | x, y :: ys => x * nonUnitalChainProd y ys

@[simp]
theorem nonUnitalChainProd_nil {R : Type*} [Mul R] (x : R) :
    nonUnitalChainProd x [] = x :=
  rfl

@[simp]
theorem nonUnitalChainProd_cons {R : Type*} [Mul R] (x y : R) (ys : List R) :
    nonUnitalChainProd x (y :: ys) = x * nonUnitalChainProd y ys :=
  rfl

/-- Right-associated non-unital positive power `x ^ (k + 1)`. -/
def nonUnitalPow {R : Type*} [Mul R] (x : R) : ℕ → R
  | 0 => x
  | k + 1 => x * nonUnitalPow x k

@[simp]
theorem nonUnitalPow_zero {R : Type*} [Mul R] (x : R) :
    nonUnitalPow x 0 = x :=
  rfl

@[simp]
theorem nonUnitalPow_succ {R : Type*} [Mul R] (x : R) (k : ℕ) :
    nonUnitalPow x (k + 1) = x * nonUnitalPow x k :=
  rfl

private lemma nonUnitalPow_mul_comm {R : Type*} [Semigroup R] (x : R) :
    ∀ k : ℕ, nonUnitalPow x k * x = x * nonUnitalPow x k
  | 0 => rfl
  | k + 1 => by
    change (x * nonUnitalPow x k) * x = x * (x * nonUnitalPow x k)
    rw [mul_assoc, nonUnitalPow_mul_comm x k]

/-- In a finite-dimensional non-unital `F`-algebra `B`, the non-unital Jacobson radical is
nilpotent: there exists `N ≥ 1` such that every product of length ≥ N of elements of `rad B`
is `0`. -/
theorem exists_nilpotent_nonUnitalJacobson (B : Type*) [NonUnitalRing B] [Module F B]
    [IsScalarTower F B B] [SMulCommClass F B B] [FiniteDimensional F B] :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ (x : B) (l : List B), N ≤ l.length + 1 →
      x ∈ TauCeti.nonUnitalJacobson F B →
      (∀ y ∈ l, y ∈ TauCeti.nonUnitalJacobson F B) →
      nonUnitalChainProd x l = 0 := by
  have hArt : IsArtinianRing (Unitization F B) := IsArtinianRing.of_finite F (Unitization F B)
  obtain ⟨m, hm⟩ := (IsSemiprimaryRing.isNilpotent : IsNilpotent (Ring.jacobson (Unitization F B)))
  refine ⟨m + 1, by omega, fun x l hl hx hmem ↦ ?_⟩
  have hprod_mem : ∀ (a : B) (t : List B),
      a ∈ TauCeti.nonUnitalJacobson F B →
      (∀ y ∈ t, y ∈ TauCeti.nonUnitalJacobson F B) →
      ((nonUnitalChainProd a t : B) : Unitization F B) ∈
        Ring.jacobson (Unitization F B) ^ (t.length + 1) := by
    intro a t
    induction t generalizing a with
    | nil =>
      intro ha _
      rw [List.length_nil, zero_add, Submodule.pow_one]
      exact (TauCeti.mem_nonUnitalJacobson F B).mp ha
    | cons b ts ih =>
      intro ha hts
      simp only [nonUnitalChainProd, Unitization.inr_mul, List.length_cons]
      rw [Submodule.pow_succ' _ (Nat.succ_ne_zero _)]
      refine Ideal.mul_mem_mul ((TauCeti.mem_nonUnitalJacobson F B).mp ha) ?_
      exact ih b (hts b List.mem_cons_self) (fun y hy ↦ hts y (List.mem_cons_of_mem b hy))
  have hle : Ring.jacobson (Unitization F B) ^ (l.length + 1) ≤
      Ring.jacobson (Unitization F B) ^ m :=
    Ideal.pow_le_pow_right (by omega)
  have hzero : ((nonUnitalChainProd x l : B) : Unitization F B) = 0 := by
    rw [← Ideal.mem_bot, ← Ideal.zero_eq_bot, ← hm]
    exact hle (hprod_mem x l hx hmem)
  exact Unitization.inr_injective hzero

/-- In a finite-dimensional non-unital `F`-algebra `B`, any element `x ∈ rad B` satisfies
`nonUnitalPow x N = 0` for a uniform `N ≥ 1`. -/
theorem exists_nonUnitalPow_eq_zero_of_mem_nonUnitalJacobson (B : Type*) [NonUnitalRing B]
    [Module F B] [IsScalarTower F B B] [SMulCommClass F B B] [FiniteDimensional F B] :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ x ∈ TauCeti.nonUnitalJacobson F B, nonUnitalPow x N = 0 := by
  obtain ⟨N, hN1, hnil⟩ := exists_nilpotent_nonUnitalJacobson (F := F) B
  have hpow_eq : ∀ (x : B) (k : ℕ),
      nonUnitalPow x k = nonUnitalChainProd x (List.replicate k x) := by
    intro x k
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [nonUnitalPow, List.replicate_succ, nonUnitalChainProd, ih]
  refine ⟨N, hN1, fun x hx ↦ ?_⟩
  rw [hpow_eq]
  refine hnil x (List.replicate N x) (by simp) hx ?_
  intro y hy
  rw [List.mem_replicate] at hy
  exact hy.2 ▸ hx

private def nilpotentQuasiInv {R : Type*} [NonUnitalRing R] (z : R) : ℕ → R
  | 0 => -z
  | k + 1 => -z - z * nilpotentQuasiInv z k

private lemma nilpotentQuasiInv_comm {R : Type*} [NonUnitalRing R] (z : R) :
    ∀ k : ℕ, z * nilpotentQuasiInv z k = nilpotentQuasiInv z k * z
  | 0 => by
    simp [nilpotentQuasiInv]
  | k + 1 => by
    simp only [nilpotentQuasiInv, mul_sub, sub_mul, mul_neg, neg_mul, ← mul_assoc]
    rw [mul_assoc z z, nilpotentQuasiInv_comm z k, ← mul_assoc z, nilpotentQuasiInv_comm z k]

private lemma nilpotentQuasiInv_spec {R : Type*} [NonUnitalRing R] (z : R) :
    ∀ k : ℕ,
      z + nilpotentQuasiInv z k + z * nilpotentQuasiInv z k =
        ((-1 : ℤ) ^ (k + 1)) • nonUnitalPow z (k + 1)
  | 0 => by
    change z + -z + z * -z = ((-1 : ℤ) ^ (1 : ℕ)) • (z * z)
    rw [pow_one, neg_one_zsmul, mul_neg]
    abel
  | k + 1 => by
    have ih := nilpotentQuasiInv_spec z k
    calc z + nilpotentQuasiInv z (k + 1) + z * nilpotentQuasiInv z (k + 1)
      _ = z + (-z - z * nilpotentQuasiInv z k) +
            z * (-z - z * nilpotentQuasiInv z k) := rfl
      _ = -(z * (z + nilpotentQuasiInv z k + z * nilpotentQuasiInv z k)) := by
          simp only [mul_add, mul_sub, mul_neg]
          abel
      _ = -(z * (((-1 : ℤ) ^ (k + 1)) • nonUnitalPow z (k + 1))) := by rw [ih]
      _ = ((-1 : ℤ) ^ (k + 2)) • (z * nonUnitalPow z (k + 1)) := by
          rw [mul_smul_comm, ← neg_smul, show -((-1 : ℤ) ^ (k + 1)) = (-1 : ℤ) ^ (k + 2) by
            rw [pow_succ]; ring]
      _ = ((-1 : ℤ) ^ (k + 2)) • nonUnitalPow z (k + 2) := rfl

private lemma isQuasiregular_of_nonUnitalPow_eq_zero {R : Type*} [NonUnitalRing R] (z : R)
    (n : ℕ) (h0 : nonUnitalPow z n = 0) : IsQuasiregular z := by
  cases n with
  | zero =>
    change z = 0 at h0
    rw [h0]
    exact isQuasiregular_iff.mpr ⟨0, by simp, by simp⟩
  | succ m =>
    rw [isQuasiregular_iff]
    refine ⟨nilpotentQuasiInv z m, ?_, ?_⟩
    · rw [add_comm (nilpotentQuasiInv z m) z, nilpotentQuasiInv_spec z m, h0, smul_zero]
    · rw [← nilpotentQuasiInv_comm z m, nilpotentQuasiInv_spec z m, h0, smul_zero]

/-- For finite-dimensional subalgebras `B₁ ≤ B₂` of `A`, `B₁ ∩ rad B₂ ≤ rad B₁`. -/
theorem nonUnitalJacobson_inf_le {A : Type*} [NonUnitalRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A]
    {B₁ B₂ : NonUnitalSubalgebra F A} [FiniteDimensional F B₂] (h₁₂ : B₁ ≤ B₂)
    {x : A} (hx₁ : x ∈ B₁) (hx₂ : (⟨x, h₁₂ hx₁⟩ : B₂) ∈ TauCeti.nonUnitalJacobson F B₂) :
    (⟨x, hx₁⟩ : B₁) ∈ TauCeti.nonUnitalJacobson F B₁ := by
  obtain ⟨N, _, hnil⟩ := exists_nonUnitalPow_eq_zero_of_mem_nonUnitalJacobson (F := F) B₂
  rw [TauCeti.mem_nonUnitalJacobson_iff_isQuasiregular_smul_add_mul]
  intro r b
  let y₂ : B₂ := r • (⟨x, h₁₂ hx₁⟩ : B₂) + (⟨(b : A), h₁₂ b.2⟩ : B₂) * ⟨x, h₁₂ hx₁⟩
  have hy₂_rad : y₂ ∈ TauCeti.nonUnitalJacobson F B₂ :=
    (TauCeti.nonUnitalJacobson F B₂).add_mem
      (TauCeti.smul_mem_nonUnitalJacobson F B₂ r hx₂)
      ((TauCeti.nonUnitalJacobson F B₂).mul_mem_left _ _ hx₂)
  have hprod0 : nonUnitalPow y₂ N = 0 := hnil y₂ hy₂_rad
  have hcoe_eq : ∀ k : ℕ,
      ((nonUnitalPow (r • (⟨x, hx₁⟩ : B₁) + b * ⟨x, hx₁⟩) k : B₁) : A) =
        ((nonUnitalPow y₂ k : B₂) : A) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [nonUnitalPow, MulMemClass.coe_mul, ih]
      rfl
  refine isQuasiregular_of_nonUnitalPow_eq_zero _ N ?_
  ext
  rw [hcoe_eq N, hprod0]
  rfl

/-- A nontrivial finite-dimensional perfect subalgebra `B` is not contained in its Jacobson
radical. -/
theorem nonUnitalJacobson_ne_top_of_isPerfectAlgebra {A : Type*} [NonUnitalRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A]
    (B : NonUnitalSubalgebra F A) [FiniteDimensional F B] [Nontrivial B]
    (hperf : IsPerfectAlgebra B) :
    TauCeti.nonUnitalJacobson F B ≠ ⊤ := by
  intro htop
  obtain ⟨N, hN1, hnil⟩ := exists_nilpotent_nonUnitalJacobson (F := F) B
  have hBN : subalgPow B N = B := by
    clear htop hnil
    induction N, hN1 using Nat.le_induction with
    | base => exact subalgPow_one B
    | succ k hk ih =>
      apply NonUnitalSubalgebra.toSubmodule_inj.mp
      rw [subalgPow_succ_toSubmodule B (by omega), ih, hperf]
  have hspan_prod : ∀ k : ℕ, 1 ≤ k → ∀ (x : A) (hx : x ∈ subalgPow B k),
      (⟨x, subalgPow_le B k hx⟩ : B) ∈
        Submodule.span F {z : B | ∃ (a : B) (l : List B), l.length + 1 = k ∧
          z = nonUnitalChainProd a l} := by
    intro k hk1
    induction k, hk1 using Nat.le_induction with
    | base =>
      intro x hx
      exact Submodule.subset_span ⟨⟨x, hx⟩, [], rfl, rfl⟩
    | succ k hk ih =>
      intro x hx
      have hx_mul : x ∈ subalgMul B (subalgPow B k) := by
        rw [← subalgPow_succ_toSubmodule B hk]
        exact hx
      refine Submodule.span_induction
        (p := fun w hw ↦ ∀ (hw' : w ∈ subalgPow B (k + 1)),
          (⟨w, subalgPow_le B (k + 1) hw'⟩ : B) ∈
            Submodule.span F {z : B | ∃ (u : B) (l : List B), l.length + 1 = k + 1 ∧
              z = nonUnitalChainProd u l})
        ?_ ?_ ?_ ?_ hx_mul hx
      · rintro _ ⟨a, ha, y, hy, rfl⟩ _
        have hy_span := ih y hy
        have hmul_mem : ∀ w ∈ Submodule.span F {z : B | ∃ (u : B) (l : List B),
            l.length + 1 = k ∧ z = nonUnitalChainProd u l},
            (⟨a, ha⟩ : B) * w ∈
              Submodule.span F {z : B | ∃ (u : B) (l : List B), l.length + 1 = k + 1 ∧
                z = nonUnitalChainProd u l} := by
          intro w hw
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
          · rintro _ ⟨u, l, hl, rfl⟩
            exact Submodule.subset_span ⟨⟨a, ha⟩, u :: l, by simp [hl], rfl⟩
          · simp
          · intro u v _ _ hu hv
            rw [mul_add]
            exact add_mem hu hv
          · intro c u _ hu
            rw [mul_smul_comm]
            exact Submodule.smul_mem _ c hu
        exact hmul_mem _ hy_span
      · intro _
        exact zero_mem _
      · intro u v hu hv ihu ihv huv
        have hu' : u ∈ subalgPow B (k + 1) := by
          rw [← NonUnitalSubalgebra.mem_toSubmodule, subalgPow_succ_toSubmodule B hk]
          exact hu
        have hv' : v ∈ subalgPow B (k + 1) := by
          rw [← NonUnitalSubalgebra.mem_toSubmodule, subalgPow_succ_toSubmodule B hk]
          exact hv
        exact add_mem (ihu hu') (ihv hv')
      · intro c u hu ihu hcu
        have hu' : u ∈ subalgPow B (k + 1) := by
          rw [← NonUnitalSubalgebra.mem_toSubmodule, subalgPow_succ_toSubmodule B hk]
          exact hu
        exact Submodule.smul_mem _ c (ihu hu')
  obtain ⟨b, hb0⟩ := exists_ne (0 : B)
  have hbN : (b : A) ∈ subalgPow B N := by
    rw [hBN]
    exact b.2
  have hb_span := hspan_prod N hN1 (b : A) hbN
  have hsub0 : Submodule.span F {z : B | ∃ (a : B) (l : List B), l.length + 1 = N ∧
      z = nonUnitalChainProd a l} = ⊥ := by
    rw [Submodule.span_eq_bot]
    rintro _ ⟨a, l, hl, rfl⟩
    exact hnil a l (by omega) (htop ▸ TwoSidedIdeal.mem_top (R := B))
      (fun _ _ ↦ htop ▸ TwoSidedIdeal.mem_top (R := B))
  rw [hsub0, Submodule.mem_bot] at hb_span
  exact hb0 hb_span

end JacobsonFiniteDim

end Papers.arxiv_2101_02276
