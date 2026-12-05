module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaojiao Wang, Dabin Zheng, Shenghua Li,
   "Rack-Aware MSR Codes with Multiple Erasure Tolerance", arXiv:2109.08302,
   https://arxiv.org/abs/2109.08302. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jiaojiao Wang, Dabin Zheng, Shenghua Li,
"Rack-Aware MSR Codes with Multiple Erasure Tolerance", arXiv:2109.08302 (v1),
https://arxiv.org/abs/2109.08302.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_08302.ReedSolomonTower
public import PaperLib.InformationTheory.Coding.ReedSolomon
public import PaperLib.InformationTheory.Coding.TraceRepair

import Papers.arxiv_2109_08302.BlockVandermonde
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3 Rack-Aware Reed–Solomon Codes, Auxiliary Trace MDS Codes, and Low-Access Basis

Auxiliary algebraic infrastructure for Section 3 (``) of `arXiv:2109.08302v1` (Wang,
Zheng, Li): rack-aware Reed–Solomon code `rackReedSolomonCode`, dual GRS code
(``), canonical `InformationTheory.scalarToArrayCode` array codes
(`rackReedSolomonArrayCode`, `rackReedSolomonDualArrayCode`, ``), parity-check
equations (``–``), auxiliary MDS trace array code
`rsAuxTraceCode` (``), low-access dual-basis extension (`exists_rsLowAccessBasis`),
and coordinate-level trace expansion (`rsHelperTraceVec_eq_sum_dualCoord`,
``). All results use standard Lean axioms. Source discrepancies: None.
-/

public section

open scoped Matrix Polynomial
namespace Papers.arxiv_2109_08302

/-! ### 1. Rack-aware Reed–Solomon codes, dual GRS code, and canonical array codes -/
section RackReedSolomonCodes

/-- Rack-aware Reed–Solomon evaluation point `lam_vec p.1 * γ ^ p.2` for node `p = (i, g)`. -/
def rsEvalPoint {R : Type*} [Monoid R] {n_bar u : ℕ}
    (lam_vec : Fin n_bar → R) (γ : R) (p : Fin n_bar × Fin u) : R :=
  lam_vec p.1 * γ ^ (p.2 : ℕ)
/-- Defining equation for `rsEvalPoint`. -/
theorem rsEvalPoint_def {R : Type*} [Monoid R] {n_bar u : ℕ}
    (lam_vec : Fin n_bar → R) (γ : R) (p : Fin n_bar × Fin u) :
    rsEvalPoint lam_vec γ p = lam_vec p.1 * γ ^ (p.2 : ℕ) := by rfl
/-- Pointwise evaluation of `rsEvalPoint`. -/
@[simp, grind =] theorem rsEvalPoint_apply {R : Type*} [Monoid R] {n_bar u : ℕ}
    (lam_vec : Fin n_bar → R) (γ : R) (p : Fin n_bar × Fin u) :
    rsEvalPoint lam_vec γ p = lam_vec p.1 * γ ^ (p.2 : ℕ) := by rfl
/-- Injectivity of `rsEvalPoint lam (algebraMap Fq K γ_Fq)` from the field-tower hypotheses. -/
theorem rsEvalPoint_injective_of_tower (Fq : Type*) {K : Type*} [Field Fq] [Field K] [Algebra Fq K]
    [FiniteDimensional Fq K] {n_bar u : ℕ} {p : Fin n_bar → ℕ} {lam : Fin n_bar → K} {γ_Fq : Fq}
    (hp_prime : ∀ i, Nat.Prime (p i)) (hp_inj : Function.Injective p)
    (hlam_deg : ∀ i, Module.finrank Fq (IntermediateField.adjoin Fq {lam i}) = p i)
    (hu : 0 < u) (hγ_ord : orderOf γ_Fq = u) :
    Function.Injective (rsEvalPoint (u := u) lam (algebraMap Fq K γ_Fq)) :=
  rsEvalPoint_injective Fq hp_prime hp_inj hlam_deg hu hγ_ord

variable {Fq K α : Type*} [Field K] {n_bar u k : ℕ}
/-- The rack-aware Reed–Solomon code of dimension `k` over `K`. -/
noncomputable def rackReedSolomonCode (lam_vec : Fin n_bar → K) (γ : K) (k : ℕ) :
    TauCeti.LinearCode K (Fin n_bar × Fin u) :=
  TauCeti.reedSolomonCode (rsEvalPoint lam_vec γ) k
/-- Defining equation for `rackReedSolomonCode`. -/
theorem rackReedSolomonCode_def (lam_vec : Fin n_bar → K) (γ : K) (k : ℕ) :
    rackReedSolomonCode (u := u) lam_vec γ k =
      TauCeti.reedSolomonCode (rsEvalPoint (u := u) lam_vec γ) k := by rfl
/-- Membership characterization for `rackReedSolomonCode`. -/
@[simp, grind =] theorem mem_rackReedSolomonCode {lam_vec : Fin n_bar → K} {γ : K}
    {c : Fin n_bar × Fin u → K} :
    c ∈ rackReedSolomonCode (u := u) lam_vec γ k ↔
      ∃ f : K[X], f ∈ Polynomial.degreeLT K k ∧
        ∀ p : Fin n_bar × Fin u, f.eval (lam_vec p.1 * γ ^ (p.2 : ℕ)) = c p := by
  simp [rackReedSolomonCode_def]
/-- Dimension `k` of `rackReedSolomonCode lam_vec γ k` over `K`. -/
@[simp] theorem finrank_rackReedSolomonCode {lam_vec : Fin n_bar → K} {γ : K}
    (hΩ : Function.Injective (rsEvalPoint (u := u) lam_vec γ)) (hk : k ≤ n_bar * u) :
    Module.finrank K (rackReedSolomonCode (u := u) lam_vec γ k) = k :=
  rackReedSolomonCode_def (u := u) lam_vec γ k ▸
    TauCeti.finrank_reedSolomonCode hΩ (by simpa [Fintype.card_prod] using hk)
/-- MDS property of `rackReedSolomonCode lam_vec γ k` over `K`. -/
theorem isMDS_rackReedSolomonCode [DecidableEq K] {lam_vec : Fin n_bar → K} {γ : K}
    (hΩ : Function.Injective (rsEvalPoint (u := u) lam_vec γ)) (hk1 : 1 ≤ k) (hk : k ≤ n_bar * u) :
    TauCeti.IsMDS (rackReedSolomonCode (u := u) lam_vec γ k) :=
  rackReedSolomonCode_def (u := u) lam_vec γ k ▸
    TauCeti.isMDS_reedSolomonCode hΩ hk1 (by simpa [Fintype.card_prod] using hk)
/-- The Euclidean dual of `rackReedSolomonCode` is the GRS code weighted by nodal units. -/
theorem euclideanDual_rackReedSolomonCode {lam_vec : Fin n_bar → K} {γ : K}
    (hΩ : Function.Injective (rsEvalPoint (u := u) lam_vec γ)) (hk : k ≤ n_bar * u) :
    Submodule.euclideanDual (rackReedSolomonCode (u := u) lam_vec γ k) =
      TauCeti.grsCode (rsEvalPoint (u := u) lam_vec γ)
        (TauCeti.grsNodalUnit hΩ) (n_bar * u - k) := by
  have hk' : k ≤ Fintype.card (Fin n_bar × Fin u) := by simpa [Fintype.card_prod] using hk
  rw [rackReedSolomonCode_def, TauCeti.euclideanDual_reedSolomonCode hΩ hk']
  simp [Fintype.card_prod]
/-- Canonical `Fq`-linear array code obtained from `rackReedSolomonCode` in an `Fq`-basis `b`
via `InformationTheory.scalarToArrayCode`. -/
noncomputable def rackReedSolomonArrayCode [Field Fq] [Algebra Fq K] (b : Module.Basis α Fq K)
    (lam_vec : Fin n_bar → K) (γ : K) (k : ℕ) : TauCeti.LinearArrayCode Fq (Fin n_bar × Fin u) α :=
  InformationTheory.scalarToArrayCode Fq (rackReedSolomonCode lam_vec γ k) b
/-- Defining equation for `rackReedSolomonArrayCode`. -/
theorem rackReedSolomonArrayCode_def [Field Fq] [Algebra Fq K] (b : Module.Basis α Fq K)
    (lam_vec : Fin n_bar → K) (γ : K) (k : ℕ) :
    rackReedSolomonArrayCode (u := u) b lam_vec γ k =
      InformationTheory.scalarToArrayCode Fq (rackReedSolomonCode (u := u) lam_vec γ k) b := by rfl
/-- Membership characterization for `rackReedSolomonArrayCode`. -/
@[simp, grind =] theorem mem_rackReedSolomonArrayCode_iff [Field Fq] [Algebra Fq K]
    {b : Module.Basis α Fq K} {lam_vec : Fin n_bar → K} {γ : K} {y : Fin n_bar × Fin u → α → Fq} :
    y ∈ rackReedSolomonArrayCode (u := u) b lam_vec γ k ↔
      ∃ c ∈ rackReedSolomonCode (u := u) lam_vec γ k, ∀ p a, b.repr (c p) a = y p a :=
  InformationTheory.mem_scalarToArrayCode

private lemma isMDSArrayCode_scalarToArrayCode_bot {ι : Type*} [Field Fq] [Algebra Fq K]
    [Fintype ι] (b : Module.Basis α Fq K) :
    TauCeti.IsMDSArrayCode
      (InformationTheory.scalarToArrayCode Fq (⊥ : TauCeti.LinearCode K ι) b) 0 := by
  refine ⟨Nat.zero_le _, fun s hs ↦ ?_⟩
  have hs_empty : s = ∅ := (Set.ncard_eq_zero (s := s)).mp hs
  refine ⟨fun ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ _ ↦ ?_, fun _ ↦ ?_⟩
  · obtain ⟨c₁, hc₁, hcy₁⟩ := InformationTheory.mem_scalarToArrayCode.mp hy₁
    obtain ⟨c₂, hc₂, hcy₂⟩ := InformationTheory.mem_scalarToArrayCode.mp hy₂
    exact Subtype.ext (funext fun i ↦ funext fun a ↦ by
      change y₁ i a = y₂ i a; rw [← hcy₁ i a, ← hcy₂ i a,
        show c₁ = 0 by simpa using hc₁, show c₂ = 0 by simpa using hc₂])
  · subst hs_empty; exact ⟨⟨0, Submodule.zero_mem _⟩, funext fun i ↦ i.2.elim⟩

/-- `rackReedSolomonArrayCode b lam_vec γ k` is an `(n_bar * u, k)` MDS array code over `Fq`. -/
theorem isMDSArrayCode_rackReedSolomonArrayCode [Field Fq] [Algebra Fq K] [Finite α]
    (b : Module.Basis α Fq K) {lam_vec : Fin n_bar → K} {γ : K}
    (hΩ : Function.Injective (rsEvalPoint (u := u) lam_vec γ)) (hk : k ≤ n_bar * u) :
    TauCeti.IsMDSArrayCode (rackReedSolomonArrayCode (u := u) b lam_vec γ k) k := by
  classical
  rw [rackReedSolomonArrayCode_def]
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · rw [rackReedSolomonCode_def, TauCeti.reedSolomonCode_zero]
    exact isMDSArrayCode_scalarToArrayCode_bot b
  · simpa [finrank_rackReedSolomonCode hΩ hk] using
      InformationTheory.isMDSArrayCode_scalarToArrayCode b (isMDS_rackReedSolomonCode hΩ hk1 hk)

/-- `K`-linear equivalence scaling each entry `(i, g)` by its Lagrange nodal unit. -/
noncomputable def rsNodalScaleEquiv {lam_vec : Fin n_bar → K} {γ : K}
    (hΩ : Function.Injective (rsEvalPoint (u := u) lam_vec γ)) :
    (Fin n_bar × Fin u → K) ≃ₗ[K] (Fin n_bar × Fin u → K) where
  toFun c p := (TauCeti.grsNodalUnit hΩ p : K) * c p
  invFun c p := (↑(TauCeti.grsNodalUnit hΩ p)⁻¹ : K) * c p
  left_inv c := funext fun p ↦ by dsimp only; rw [← mul_assoc, Units.inv_mul, one_mul]
  right_inv c := funext fun p ↦ by dsimp only; rw [← mul_assoc, Units.mul_inv, one_mul]
  map_add' _ _ := funext fun _ ↦ mul_add _ _ _
  map_smul' _ _ := funext fun _ ↦ by simp [mul_left_comm]
/-- Forward evaluation of `rsNodalScaleEquiv`. -/
@[simp, grind =] theorem rsNodalScaleEquiv_apply {lam_vec : Fin n_bar → K} {γ : K}
    (hΩ : Function.Injective (rsEvalPoint (u := u) lam_vec γ))
    (c : Fin n_bar × Fin u → K) (p : Fin n_bar × Fin u) :
    rsNodalScaleEquiv hΩ c p = (TauCeti.grsNodalUnit hΩ p : K) * c p := by rfl
/-- Inverse evaluation of `rsNodalScaleEquiv`. -/
@[simp, grind =] theorem rsNodalScaleEquiv_symm_apply {lam_vec : Fin n_bar → K} {γ : K}
    (hΩ : Function.Injective (rsEvalPoint (u := u) lam_vec γ))
    (c : Fin n_bar × Fin u → K) (p : Fin n_bar × Fin u) :
    (rsNodalScaleEquiv hΩ).symm c p = (↑(TauCeti.grsNodalUnit hΩ p)⁻¹ : K) * c p := by rfl

/-- Nodal-scaled Reed–Solomon code obtained by scaling each entry by its Lagrange nodal unit. -/
noncomputable def rackReedSolomonScaledCode {lam_vec : Fin n_bar → K} {γ : K}
    (hΩ : Function.Injective (rsEvalPoint (u := u) lam_vec γ)) (k : ℕ) :
    TauCeti.LinearCode K (Fin n_bar × Fin u) :=
  (rackReedSolomonCode lam_vec γ k).map (rsNodalScaleEquiv hΩ).toLinearMap
/-- Defining equation for `rackReedSolomonScaledCode`. -/
theorem rackReedSolomonScaledCode_def {lam_vec : Fin n_bar → K} {γ : K}
    (hΩ : Function.Injective (rsEvalPoint (u := u) lam_vec γ)) (k : ℕ) :
    rackReedSolomonScaledCode hΩ k =
      (rackReedSolomonCode lam_vec γ k).map (rsNodalScaleEquiv hΩ).toLinearMap := by rfl
/-- `rackReedSolomonScaledCode hΩ k` coincides with `TauCeti.grsCode` weighted by nodal units. -/
theorem rackReedSolomonScaledCode_eq_grsCode {lam_vec : Fin n_bar → K} {γ : K}
    (hΩ : Function.Injective (rsEvalPoint (u := u) lam_vec γ)) (k : ℕ) :
    rackReedSolomonScaledCode hΩ k =
      TauCeti.grsCode (rsEvalPoint (u := u) lam_vec γ) (TauCeti.grsNodalUnit hΩ) k := by
  ext z; rw [rackReedSolomonScaledCode_def, Submodule.mem_map, TauCeti.mem_grsCode]
  constructor
  · rintro ⟨c, hc, rfl⟩; obtain ⟨f, hf, hfc⟩ := mem_rackReedSolomonCode.mp hc
    exact ⟨f, hf, fun p ↦ by
      rw [LinearEquiv.coe_toLinearMap, rsNodalScaleEquiv_apply, ← hfc p]; rfl⟩
  · rintro ⟨f, hf, hfz⟩
    exact ⟨fun p ↦ f.eval (rsEvalPoint lam_vec γ p),
      mem_rackReedSolomonCode.mpr ⟨f, hf, fun _ ↦ rfl⟩, funext hfz⟩

/-- Canonical `Fq`-linear array code storing nodal-scaled Reed–Solomon symbols in an `Fq`-basis
`b` via `InformationTheory.scalarToArrayCode`. -/
noncomputable def rackReedSolomonDualArrayCode [Field Fq] [Algebra Fq K]
    {lam_vec : Fin n_bar → K} {γ : K} (b : Module.Basis α Fq K)
    (hΩ : Function.Injective (rsEvalPoint (u := u) lam_vec γ)) (k : ℕ) :
    TauCeti.LinearArrayCode Fq (Fin n_bar × Fin u) α :=
  InformationTheory.scalarToArrayCode Fq (rackReedSolomonScaledCode hΩ k) b
/-- Defining equation for `rackReedSolomonDualArrayCode`. -/
theorem rackReedSolomonDualArrayCode_def [Field Fq] [Algebra Fq K]
    {lam_vec : Fin n_bar → K} {γ : K} (b : Module.Basis α Fq K)
    (hΩ : Function.Injective (rsEvalPoint (u := u) lam_vec γ)) (k : ℕ) :
    rackReedSolomonDualArrayCode b hΩ k =
      InformationTheory.scalarToArrayCode Fq (rackReedSolomonScaledCode hΩ k) b := by rfl
/-- Membership characterization for `rackReedSolomonDualArrayCode`. -/
@[simp, grind =] theorem mem_rackReedSolomonDualArrayCode_iff [Field Fq] [Algebra Fq K]
    {lam_vec : Fin n_bar → K} {γ : K} {b : Module.Basis α Fq K}
    {hΩ : Function.Injective (rsEvalPoint (u := u) lam_vec γ)}
    {y : Fin n_bar × Fin u → α → Fq} :
    y ∈ rackReedSolomonDualArrayCode b hΩ k ↔
      ∃ c ∈ rackReedSolomonCode (u := u) lam_vec γ k,
        ∀ p a, b.repr ((TauCeti.grsNodalUnit hΩ p : K) * c p) a = y p a := by
  rw [rackReedSolomonDualArrayCode_def, InformationTheory.mem_scalarToArrayCode]
  constructor
  · rintro ⟨z, hz, hzy⟩; rw [rackReedSolomonScaledCode_def, Submodule.mem_map] at hz
    obtain ⟨c, hc, rfl⟩ := hz; exact ⟨c, hc, hzy⟩
  · rintro ⟨c, hc, hcy⟩; refine ⟨rsNodalScaleEquiv hΩ c, ?_, hcy⟩
    rw [rackReedSolomonScaledCode_def, Submodule.mem_map]; exact ⟨c, hc, rfl⟩
/-- Expansion of nodal-scaled Reed–Solomon symbols in the storage basis `b`. -/
theorem nodalUnit_mul_eq_sum_dualArrayCode_smul [Field Fq] [Algebra Fq K] [Fintype α]
    {lam_vec : Fin n_bar → K} {γ : K} (b : Module.Basis α Fq K)
    (hΩ : Function.Injective (rsEvalPoint (u := u) lam_vec γ))
    {c : Fin n_bar × Fin u → K} {y : Fin n_bar × Fin u → α → Fq}
    (hy : ∀ p a, b.repr ((TauCeti.grsNodalUnit hΩ p : K) * c p) a = y p a)
    (p : Fin n_bar × Fin u) :
    (TauCeti.grsNodalUnit hΩ p : K) * c p = ∑ a : α, y p a • b a := by
  conv_lhs => rw [← b.sum_repr ((TauCeti.grsNodalUnit hΩ p : K) * c p)]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [hy p a]
/-- `rackReedSolomonDualArrayCode b hΩ k` is an `(n_bar * u, k)` MDS array code over `Fq`. -/
theorem isMDSArrayCode_rackReedSolomonDualArrayCode [Field Fq] [Algebra Fq K] [Finite α]
    (b : Module.Basis α Fq K) {lam_vec : Fin n_bar → K} {γ : K}
    (hΩ : Function.Injective (rsEvalPoint (u := u) lam_vec γ)) (hk : k ≤ n_bar * u) :
    TauCeti.IsMDSArrayCode (rackReedSolomonDualArrayCode b hΩ k) k := by
  classical
  rw [rackReedSolomonDualArrayCode_def, rackReedSolomonScaledCode_eq_grsCode]
  have hk' : k ≤ Fintype.card (Fin n_bar × Fin u) := by simpa [Fintype.card_prod] using hk
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · rw [TauCeti.grsCode_zero]; exact isMDSArrayCode_scalarToArrayCode_bot b
  · simpa [TauCeti.finrank_grsCode hΩ (TauCeti.grsNodalUnit hΩ) hk'] using
      InformationTheory.isMDSArrayCode_scalarToArrayCode b
        (TauCeti.isMDS_grsCode hΩ (TauCeti.grsNodalUnit hΩ) hk1 hk')

end RackReedSolomonCodes

/-! ### 2. Parity-check equations and auxiliary MDS trace array code `C_m` -/

section ParityAndAuxTraceCode

variable {Fi K : Type*} [Field Fi] [Field K] [Algebra Fi K] {n_bar u k : ℕ}

/-- Rack-aware Reed–Solomon parity-check equation for every degree `t < n_bar * u - k`. -/
theorem sum_rackReedSolomonCode_parity_eq_zero {lam_vec : Fin n_bar → K} {γ : K}
    (hΩ : Function.Injective (rsEvalPoint (u := u) lam_vec γ))
    {c : Fin n_bar × Fin u → K} (hc : c ∈ rackReedSolomonCode (u := u) lam_vec γ k)
    {t : ℕ} (ht : t < n_bar * u - k) :
    ∑ i : Fin n_bar, ∑ g : Fin u,
      (TauCeti.grsNodalUnit hΩ (i, g) : K) * (lam_vec i * γ ^ (g : ℕ)) ^ t * c (i, g) = 0 := by
  let y : Fin n_bar × Fin u → K :=
    fun p ↦ (TauCeti.grsNodalUnit hΩ p : K) * (rsEvalPoint lam_vec γ p) ^ t
  have hy_mem : y ∈ Submodule.euclideanDual (rackReedSolomonCode (u := u) lam_vec γ k) := by
    rw [euclideanDual_rackReedSolomonCode hΩ (by omega), TauCeti.mem_grsCode]
    refine ⟨Polynomial.X ^ t, ?_, fun _ ↦ by simp [y]⟩
    rw [Polynomial.mem_degreeLT, Polynomial.degree_X_pow]; exact Nat.cast_lt.mpr ht
  have hdot : c ⬝ᵥ y = 0 := Submodule.mem_euclideanDual.mp hy_mem c hc
  rw [dotProduct, Fintype.sum_prod_type] at hdot; rw [← hdot]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun g _ ↦ by
    dsimp [y, rsEvalPoint]; ring
/-- Scaled rack-aware Reed–Solomon parity-check equation. -/
theorem mul_sum_rackReedSolomonCode_parity_eq_zero {lam_vec : Fin n_bar → K} {γ : K}
    (hΩ : Function.Injective (rsEvalPoint (u := u) lam_vec γ))
    {c : Fin n_bar × Fin u → K} (hc : c ∈ rackReedSolomonCode (u := u) lam_vec γ k)
    (e_j : K) {t : ℕ} (ht : t < n_bar * u - k) :
    e_j * (∑ i : Fin n_bar, ∑ g : Fin u,
      (TauCeti.grsNodalUnit hΩ (i, g) : K) * (lam_vec i * γ ^ (g : ℕ)) ^ t * c (i, g)) = 0 := by
  rw [sum_rackReedSolomonCode_parity_eq_zero hΩ hc ht, mul_zero]
/-- Host-rack isolated parity-check equation at `t = u * w + m`. -/
theorem host_rackReedSolomonCode_parity_eq_neg_sum {lam_vec : Fin n_bar → K} {γ : K}
    (hΩ : Function.Injective (rsEvalPoint (u := u) lam_vec γ)) (hγ : γ ^ u = 1)
    {c : Fin n_bar × Fin u → K} (hc : c ∈ rackReedSolomonCode (u := u) lam_vec γ k)
    (i_star : Fin n_bar) (e_j : K) {w m : ℕ} (ht : u * w + m < n_bar * u - k) :
    e_j * lam_vec i_star ^ (u * w + m) *
        (∑ g : Fin u, (TauCeti.grsNodalUnit hΩ (i_star, g) : K) * γ ^ ((g : ℕ) * m) *
          c (i_star, g)) =
      - ∑ i : {i : Fin n_bar // i ≠ i_star},
          e_j * lam_vec i.1 ^ (u * w + m) *
            (∑ g : Fin u, (TauCeti.grsNodalUnit hΩ (i.1, g) : K) * γ ^ ((g : ℕ) * m) *
              c (i.1, g)) := by
  have hsum := mul_sum_rackReedSolomonCode_parity_eq_zero hΩ hc e_j ht
  let term : Fin n_bar → K := fun i ↦ e_j * lam_vec i ^ (u * w + m) *
      (∑ g : Fin u, (TauCeti.grsNodalUnit hΩ (i, g) : K) * γ ^ ((g : ℕ) * m) * c (i, g))
  have hpow : ∀ (i : Fin n_bar) (g : Fin u),
      (lam_vec i * γ ^ (g : ℕ)) ^ (u * w + m) =
        lam_vec i ^ (u * w + m) * γ ^ ((g : ℕ) * m) := fun i g ↦ by
    rw [mul_pow]; congr 1
    calc (γ ^ (g : ℕ)) ^ (u * w + m) = (γ ^ u) ^ ((g : ℕ) * w) * γ ^ ((g : ℕ) * m) := by
          rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
      _ = γ ^ ((g : ℕ) * m) := by rw [hγ, one_pow, one_mul]
  have hterm : e_j * (∑ i : Fin n_bar, ∑ g : Fin u,
      (TauCeti.grsNodalUnit hΩ (i, g) : K) *
        (lam_vec i * γ ^ (g : ℕ)) ^ (u * w + m) * c (i, g)) = ∑ i : Fin n_bar, term i := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [term]; rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun g _ ↦ by rw [hpow i g]; ring
  rw [hterm, ← Finset.add_sum_erase _ _ (Finset.mem_univ i_star)] at hsum
  have herase : (∑ i ∈ Finset.univ.erase i_star, term i) =
      ∑ i : {i : Fin n_bar // i ≠ i_star}, term i.1 :=
    Finset.sum_bij (fun i hi ↦ ⟨i, (Finset.mem_erase.mp hi).1⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun i _ ↦ ⟨i.1, Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ _⟩, rfl⟩) (fun _ _ ↦ rfl)
  rw [herase] at hsum; exact eq_neg_of_add_eq_zero_left hsum
/-- Trace parity-check equation over the excluded subfield `Fi`. -/
theorem trace_host_rackReedSolomonCode_parity_eq {lam_vec : Fin n_bar → K} {γ : K}
    (hΩ : Function.Injective (rsEvalPoint (u := u) lam_vec γ)) (hγ : γ ^ u = 1)
    {i_star : Fin n_bar} {γ_Fi : Fi} (hγ_Fi : algebraMap Fi K γ_Fi = γ)
    {lam_other : {i : Fin n_bar // i ≠ i_star} → Fi}
    (hlam_other : ∀ i : {i : Fin n_bar // i ≠ i_star},
      algebraMap Fi K (lam_other i) = lam_vec i.1)
    {c : Fin n_bar × Fin u → K} (hc : c ∈ rackReedSolomonCode (u := u) lam_vec γ k)
    (e_j : K) {w m : ℕ} (ht : u * w + m < n_bar * u - k) :
    Algebra.trace Fi K
        (e_j * lam_vec i_star ^ (u * w + m) *
          (∑ g : Fin u, (TauCeti.grsNodalUnit hΩ (i_star, g) : K) * γ ^ ((g : ℕ) * m) *
            c (i_star, g))) =
      - ∑ i : {i : Fin n_bar // i ≠ i_star},
          (lam_other i) ^ (u * w + m) * (∑ g : Fin u, γ_Fi ^ ((g : ℕ) * m) *
              Algebra.trace Fi K (e_j * (TauCeti.grsNodalUnit hΩ (i.1, g) : K) * c (i.1, g))) := by
  rw [host_rackReedSolomonCode_parity_eq_neg_sum hΩ hγ hc i_star e_j ht, map_neg, map_sum]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← hlam_other i, ← map_pow]
  have hmul : e_j * algebraMap Fi K ((lam_other i) ^ (u * w + m)) *
        (∑ g : Fin u, (TauCeti.grsNodalUnit hΩ (i.1, g) : K) * γ ^ ((g : ℕ) * m) * c (i.1, g)) =
      algebraMap Fi K ((lam_other i) ^ (u * w + m)) *
        (∑ g : Fin u, algebraMap Fi K (γ_Fi ^ ((g : ℕ) * m)) *
          (e_j * (TauCeti.grsNodalUnit hΩ (i.1, g) : K) * c (i.1, g))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun g _ ↦ by rw [map_pow, map_pow, hγ_Fi]; ring
  rw [hmul, trace_algebraMap_mul, map_sum]; congr 1
  exact Finset.sum_congr rfl fun g _ ↦ by rw [trace_algebraMap_mul]

/-- The `m`-th mode power-weighted intra-rack linear combination of host rack `i_star`. -/
noncomputable def rsHostModeSum {lam_vec : Fin n_bar → K} {γ : K}
    (hΩ : Function.Injective (rsEvalPoint (u := u) lam_vec γ))
    (i_star : Fin n_bar) (c : Fin n_bar × Fin u → K) (m : ℕ) : K :=
  ∑ g : Fin u, (TauCeti.grsNodalUnit hΩ (i_star, g) : K) * γ ^ ((g : ℕ) * m) * c (i_star, g)
/-- Defining equation for `rsHostModeSum`. -/
theorem rsHostModeSum_def {lam_vec : Fin n_bar → K} {γ : K}
    (hΩ : Function.Injective (rsEvalPoint (u := u) lam_vec γ))
    (i_star : Fin n_bar) (c : Fin n_bar × Fin u → K) (m : ℕ) :
    rsHostModeSum hΩ i_star c m = ∑ g : Fin u,
      (TauCeti.grsNodalUnit hΩ (i_star, g) : K) * γ ^ ((g : ℕ) * m) * c (i_star, g) := by rfl
/-- Helper-rack trace vector on helper rack `i ≠ i_star`. -/
noncomputable def rsHelperTraceVec {p_i : ℕ} {lam_vec : Fin n_bar → K} {γ : K}
    (hΩ : Function.Injective (rsEvalPoint (u := u) lam_vec γ))
    (i_star : Fin n_bar) (γ_Fi : Fi) (e : Fin p_i → K)
    (c : Fin n_bar × Fin u → K) (m : ℕ) (i : {i : Fin n_bar // i ≠ i_star}) (j : Fin p_i) : Fi :=
  ∑ g : Fin u, γ_Fi ^ ((g : ℕ) * m) *
    Algebra.trace Fi K (e j * (TauCeti.grsNodalUnit hΩ (i.1, g) : K) * c (i.1, g))
/-- Defining equation for `rsHelperTraceVec`. -/
theorem rsHelperTraceVec_def {p_i : ℕ} {lam_vec : Fin n_bar → K} {γ : K}
    (hΩ : Function.Injective (rsEvalPoint (u := u) lam_vec γ)) (i_star : Fin n_bar) (γ_Fi : Fi)
    (e : Fin p_i → K) (c : Fin n_bar × Fin u → K) (m : ℕ)
    (i : {i : Fin n_bar // i ≠ i_star}) (j : Fin p_i) :
    rsHelperTraceVec hΩ i_star γ_Fi e c m i j = ∑ g : Fin u, γ_Fi ^ ((g : ℕ) * m) *
      Algebra.trace Fi K (e j * (TauCeti.grsNodalUnit hΩ (i.1, g) : K) * c (i.1, g)) := by rfl
/-- Pointwise evaluation of `rsHelperTraceVec`. -/
@[simp, grind =] theorem rsHelperTraceVec_apply {p_i : ℕ} {lam_vec : Fin n_bar → K} {γ : K}
    (hΩ : Function.Injective (rsEvalPoint (u := u) lam_vec γ)) (i_star : Fin n_bar) (γ_Fi : Fi)
    (e : Fin p_i → K) (c : Fin n_bar × Fin u → K) (m : ℕ)
    (i : {i : Fin n_bar // i ≠ i_star}) (j : Fin p_i) :
    rsHelperTraceVec hΩ i_star γ_Fi e c m i j = ∑ g : Fin u, γ_Fi ^ ((g : ℕ) * m) *
      Algebra.trace Fi K (e j * (TauCeti.grsNodalUnit hΩ (i.1, g) : K) * c (i.1, g)) := by rfl
/-- Additive trace parity-check identity relating `rsHostModeSum` and `rsHelperTraceVec`. -/
theorem trace_hostModeSum_add_sum_helperTraceVec_eq_zero {p_i : ℕ} {lam_vec : Fin n_bar → K} {γ : K}
    (hΩ : Function.Injective (rsEvalPoint (u := u) lam_vec γ)) (hγ : γ ^ u = 1)
    {i_star : Fin n_bar} {γ_Fi : Fi} (hγ_Fi : algebraMap Fi K γ_Fi = γ)
    {lam_other : {i : Fin n_bar // i ≠ i_star} → Fi}
    (hlam_other : ∀ i : {i : Fin n_bar // i ≠ i_star},
      algebraMap Fi K (lam_other i) = lam_vec i.1) (e : Fin p_i → K)
    {c : Fin n_bar × Fin u → K} (hc : c ∈ rackReedSolomonCode (u := u) lam_vec γ k)
    {w m : ℕ} (ht : u * w + m < n_bar * u - k) (j : Fin p_i) :
    Algebra.trace Fi K (e j * lam_vec i_star ^ (u * w + m) * rsHostModeSum hΩ i_star c m) +
      ∑ i : {i : Fin n_bar // i ≠ i_star},
        (lam_other i) ^ (u * w + m) * rsHelperTraceVec hΩ i_star γ_Fi e c m i j = 0 := by
  rw [rsHostModeSum_def,
    trace_host_rackReedSolomonCode_parity_eq hΩ hγ hγ_Fi hlam_other hc (e j) ht]
  exact neg_add_cancel _

variable (Fi) in
/-- Auxiliary trace parity-check array code on helper racks `{i : Fin n_bar // i ≠ i_star}` with
subpacket coordinates `Fin p_i` over `Fi`. -/
noncomputable def rsAuxTraceCode {n_bar p_i : ℕ} (i_star : Fin n_bar) (e : Fin p_i → K)
    (lam_i_star : K) (lam_other : {i : Fin n_bar // i ≠ i_star} → Fi) (u m r_checks : ℕ) :
    TauCeti.LinearArrayCode Fi {i : Fin n_bar // i ≠ i_star} (Fin p_i) where
  carrier := {Υ | ∃ β : K, ∀ w < r_checks, ∀ j : Fin p_i,
    Algebra.trace Fi K (e j * lam_i_star ^ (u * w + m) * β) +
      ∑ i : {i : Fin n_bar // i ≠ i_star}, (lam_other i) ^ (u * w + m) * Υ i j = 0}
  add_mem' := by
    rintro Υ₁ Υ₂ ⟨β₁, h₁⟩ ⟨β₂, h₂⟩; refine ⟨β₁ + β₂, fun w hw j ↦ ?_⟩
    simp only [Pi.add_apply, mul_add, map_add, Finset.sum_add_distrib]
    have h12 : (Algebra.trace Fi K (e j * lam_i_star ^ (u * w + m) * β₁) +
        Algebra.trace Fi K (e j * lam_i_star ^ (u * w + m) * β₂)) +
        (∑ i, (lam_other i) ^ (u * w + m) * Υ₁ i j + ∑ i, (lam_other i) ^ (u * w + m) * Υ₂ i j) =
      (Algebra.trace Fi K (e j * lam_i_star ^ (u * w + m) * β₁) +
        ∑ i, (lam_other i) ^ (u * w + m) * Υ₁ i j) +
      (Algebra.trace Fi K (e j * lam_i_star ^ (u * w + m) * β₂) +
        ∑ i, (lam_other i) ^ (u * w + m) * Υ₂ i j) := by abel
    rw [h12, h₁ w hw j, h₂ w hw j, add_zero]
  zero_mem' := ⟨0, fun _ _ _ ↦ by simp⟩
  smul_mem' := by
    rintro c Υ ⟨β, h⟩; refine ⟨c • β, fun w hw j ↦ ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul_comm, map_smul]
    have hsum : (∑ i : {i : Fin n_bar // i ≠ i_star},
        (lam_other i) ^ (u * w + m) * (c * Υ i j)) =
      c * ∑ i : {i : Fin n_bar // i ≠ i_star}, (lam_other i) ^ (u * w + m) * Υ i j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum, ← mul_add, h w hw j, mul_zero]
/-- Membership characterization for `rsAuxTraceCode`. -/
@[simp, grind =] theorem mem_rsAuxTraceCode_iff {n_bar p_i : ℕ} {i_star : Fin n_bar}
    {e : Fin p_i → K} {lam_i_star : K} {lam_other : {i : Fin n_bar // i ≠ i_star} → Fi}
    {u m r_checks : ℕ} {Υ : {i : Fin n_bar // i ≠ i_star} → Fin p_i → Fi} :
    Υ ∈ rsAuxTraceCode Fi i_star e lam_i_star lam_other u m r_checks ↔
      ∃ β : K, ∀ w < r_checks, ∀ j : Fin p_i,
        Algebra.trace Fi K (e j * lam_i_star ^ (u * w + m) * β) +
          ∑ i : {i : Fin n_bar // i ≠ i_star}, (lam_other i) ^ (u * w + m) * Υ i j = 0 :=
  Iff.rfl
variable (Fi) in
/-- Defining carrier equation for `rsAuxTraceCode`. -/
theorem rsAuxTraceCode_def {n_bar p_i : ℕ} (i_star : Fin n_bar) (e : Fin p_i → K)
    (lam_i_star : K) (lam_other : {i : Fin n_bar // i ≠ i_star} → Fi) (u m r_checks : ℕ) :
    (rsAuxTraceCode Fi i_star e lam_i_star lam_other u m r_checks :
      Set ({i : Fin n_bar // i ≠ i_star} → Fin p_i → Fi)) =
      {Υ | ∃ β : K, ∀ w < r_checks, ∀ j : Fin p_i,
        Algebra.trace Fi K (e j * lam_i_star ^ (u * w + m) * β) +
          ∑ i : {i : Fin n_bar // i ≠ i_star}, (lam_other i) ^ (u * w + m) * Υ i j = 0} := by rfl
/-- `rsHelperTraceVec` lies in `rsAuxTraceCode` whenever `∀ w < r_checks, u * w + m < n - k`. -/
theorem rsHelperTraceVec_mem_rsAuxTraceCode
    {p_i r_checks : ℕ} {lam_vec : Fin n_bar → K} {γ : K}
    (hΩ : Function.Injective (rsEvalPoint (u := u) lam_vec γ)) (hγ : γ ^ u = 1)
    {i_star : Fin n_bar} {γ_Fi : Fi} (hγ_Fi : algebraMap Fi K γ_Fi = γ)
    {lam_other : {i : Fin n_bar // i ≠ i_star} → Fi}
    (hlam_other : ∀ i : {i : Fin n_bar // i ≠ i_star},
      algebraMap Fi K (lam_other i) = lam_vec i.1)
    (e : Fin p_i → K)
    {c : Fin n_bar × Fin u → K} (hc : c ∈ rackReedSolomonCode (u := u) lam_vec γ k)
    {m : ℕ} (hr : ∀ w < r_checks, u * w + m < n_bar * u - k) :
    rsHelperTraceVec hΩ i_star γ_Fi e c m ∈
      rsAuxTraceCode Fi i_star e (lam_vec i_star) lam_other u m r_checks :=
  ⟨rsHostModeSum hΩ i_star c m, fun w hw j ↦
    trace_hostModeSum_add_sum_helperTraceVec_eq_zero hΩ hγ hγ_Fi hlam_other e hc (hr w hw) j⟩

section AuxTraceMDS

variable [FiniteDimensional Fi K] [Algebra.IsSeparable Fi K]
  {p_i s_bar m r_checks : ℕ} {i_star : Fin n_bar} {e : Fin p_i → K} {lam_i_star : K}

/-- `Fi`-linear reconstruction map recovering the host-rack mode sum from helper traces. -/
noncomputable def rsAuxTraceBeta (b_shift : Module.Basis (Fin p_i × Fin s_bar) Fi K)
    (lam_other : {i : Fin n_bar // i ≠ i_star} → Fi) (u m : ℕ) :
    ({i : Fin n_bar // i ≠ i_star} → Fin p_i → Fi) →ₗ[Fi] K where
  toFun Υ := traceBasisReconstruct b_shift fun p ↦
    - ∑ i : {i : Fin n_bar // i ≠ i_star}, (lam_other i) ^ (u * (p.2 : ℕ) + m) * Υ i p.1
  map_add' _ _ := by
    rw [← map_add]; congr 1; ext p; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; abel
  map_smul' _ _ := by
    rw [← map_smul]; congr 1; ext p; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [← neg_mul_eq_mul_neg, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Defining equation for `rsAuxTraceBeta`. -/
theorem rsAuxTraceBeta_def (b_shift : Module.Basis (Fin p_i × Fin s_bar) Fi K)
    (lam_other : {i : Fin n_bar // i ≠ i_star} → Fi) (u m : ℕ)
    (Υ : {i : Fin n_bar // i ≠ i_star} → Fin p_i → Fi) :
    rsAuxTraceBeta b_shift lam_other u m Υ =
      traceBasisReconstruct b_shift fun p ↦ - ∑ i : {i : Fin n_bar // i ≠ i_star},
        (lam_other i) ^ (u * (p.2 : ℕ) + m) * Υ i p.1 := by rfl
/-- Pointwise evaluation of `rsAuxTraceBeta`. -/
@[simp, grind =] theorem rsAuxTraceBeta_apply (b_shift : Module.Basis (Fin p_i × Fin s_bar) Fi K)
    (lam_other : {i : Fin n_bar // i ≠ i_star} → Fi) (u m : ℕ)
    (Υ : {i : Fin n_bar // i ≠ i_star} → Fin p_i → Fi) :
    rsAuxTraceBeta b_shift lam_other u m Υ =
      traceBasisReconstruct b_shift fun p ↦ - ∑ i : {i : Fin n_bar // i ≠ i_star},
        (lam_other i) ^ (u * (p.2 : ℕ) + m) * Υ i p.1 := by rfl
/-- `rsAuxTraceBeta` uniquely recovers any `β : K` satisfying the `rsAuxTraceCode` equations. -/
theorem rsAuxTraceBeta_eq_of_spec (b_shift : Module.Basis (Fin p_i × Fin s_bar) Fi K)
    (hb_shift : ∀ j : Fin p_i, ∀ t : Fin s_bar,
      b_shift (j, t) = e j * lam_i_star ^ (u * (t : ℕ) + m))
    (hs_le : s_bar ≤ r_checks) (lam_other : {i : Fin n_bar // i ≠ i_star} → Fi)
    {Υ : {i : Fin n_bar // i ≠ i_star} → Fin p_i → Fi} {β : K}
    (hspec : ∀ w < r_checks, ∀ j : Fin p_i,
      Algebra.trace Fi K (e j * lam_i_star ^ (u * w + m) * β) +
        ∑ i : {i : Fin n_bar // i ≠ i_star}, (lam_other i) ^ (u * w + m) * Υ i j = 0) :
    rsAuxTraceBeta b_shift lam_other u m Υ = β := by
  rw [rsAuxTraceBeta_def]
  have hfun : (fun p : Fin p_i × Fin s_bar ↦
        - ∑ i : {i : Fin n_bar // i ≠ i_star}, (lam_other i) ^ (u * (p.2 : ℕ) + m) * Υ i p.1) =
      fun p : Fin p_i × Fin s_bar ↦ Algebra.trace Fi K (b_shift p * β) := by
    ext ⟨j, t⟩; rw [hb_shift j t]
    exact (eq_neg_of_add_eq_zero_left (hspec t.1 (t.2.trans_le hs_le) j)).symm
  rw [hfun, traceBasisReconstruct_spec]

private lemma card_ne_i_star {n_bar : ℕ} (i_star : Fin n_bar) :
    Fintype.card {i : Fin n_bar // i ≠ i_star} = n_bar - 1 := by
  rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]

private lemma eq_zero_of_injOn_of_sum_pow_mul_eq_zero {ι : Type*} (Q : Finset ι) (x v : ι → Fi)
    (hinj : ∀ q₁ ∈ Q, ∀ q₂ ∈ Q, x q₁ = x q₂ → q₁ = q₂)
    (hsum : ∀ w < Q.card, ∑ q ∈ Q, (x q ^ w) * v q = 0) : ∀ q ∈ Q, v q = 0 := by
  let M : ι → Matrix Unit Unit Fi := fun q ↦ Matrix.of fun _ _ ↦ x q
  have hM_pow : ∀ (q : ι) (w : ℕ), (M q ^ w) () () = x q ^ w := fun q w ↦ by
    induction w with
    | zero => simp [M]
    | succ w ih => rw [pow_succ, Matrix.mul_apply, Fintype.sum_unique, ih, pow_succ]; rfl
  have hzero := eq_zero_of_commute_of_isUnit_sub_of_sum_pow_mulVec_eq_zero Q M (fun q _ ↦ v q)
    (fun _ _ _ _ ↦ by ext ⟨⟩ ⟨⟩; simp [M, Matrix.mul_apply, mul_comm])
    (fun q₁ hq₁ q₂ hq₂ hne ↦ by
      have hsub : x q₁ - x q₂ ≠ 0 := sub_ne_zero.mpr fun h ↦ hne (hinj q₁ hq₁ q₂ hq₂ h)
      refine ⟨⟨M q₁ - M q₂, Matrix.of fun _ _ ↦ (x q₁ - x q₂)⁻¹, ?_, ?_⟩, rfl⟩
      · ext ⟨⟩ ⟨⟩; simp [M, Matrix.mul_apply, mul_inv_cancel₀ hsub]
      · ext ⟨⟩ ⟨⟩; simp [M, Matrix.mul_apply, inv_mul_cancel₀ hsub])
    (fun w hw ↦ by
      ext ⟨⟩; simpa [Finset.sum_apply, Matrix.mulVec, dotProduct, hM_pow] using hsum w hw)
  exact fun q hq ↦ congrFun (hzero q hq) ()

private lemma eq_zero_of_rsAuxTrace_vanish_on_subset
    (b_shift : Module.Basis (Fin p_i × Fin s_bar) Fi K)
    (hb_shift : ∀ j : Fin p_i, ∀ t : Fin s_bar,
      b_shift (j, t) = e j * lam_i_star ^ (u * (t : ℕ) + m))
    (hs_le : s_bar ≤ r_checks) (hr_le : r_checks - s_bar ≤ n_bar - 1)
    {lam_other : {i : Fin n_bar // i ≠ i_star} → Fi} (hlam0 : ∀ i, lam_other i ≠ 0)
    (hlam_inj : Function.Injective (fun i ↦ (lam_other i) ^ u))
    (hlam_ne : ∀ i, algebraMap Fi K ((lam_other i) ^ u) ≠ lam_i_star ^ u)
    {H : Set {i : Fin n_bar // i ≠ i_star}} (hH : H.ncard = (n_bar - 1) - (r_checks - s_bar))
    {β : K} {Υ : {i : Fin n_bar // i ≠ i_star} → Fin p_i → Fi}
    (hspec : ∀ w < r_checks, ∀ j : Fin p_i,
      Algebra.trace Fi K (e j * lam_i_star ^ (u * w + m) * β) +
        ∑ i : {i : Fin n_bar // i ≠ i_star}, (lam_other i) ^ (u * w + m) * Υ i j = 0)
    (hvan : ∀ i ∈ H, Υ i = 0) : β = 0 ∧ Υ = 0 := by
  classical
  let Q : Finset {i : Fin n_bar // i ≠ i_star} := Hᶜ.toFinset
  have hQ_card : Q.card = r_checks - s_bar := by
    change Hᶜ.toFinset.card = r_checks - s_bar; have hsum := Set.ncard_add_ncard_compl H
    rw [Nat.card_eq_fintype_card, card_ne_i_star i_star, hH,
      Set.ncard_eq_toFinset_card' Hᶜ] at hsum; omega
  let P : Fi[X] := ∏ q ∈ Q, (Polynomial.X - Polynomial.C ((lam_other q) ^ u))
  have hP_deg : P.natDegree = Q.card := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun q _ ↦ Polynomial.monic_X_sub_C _]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
  have hP_aeval_ne : Polynomial.aeval (lam_i_star ^ u) P ≠ 0 := by
    rw [map_prod, Finset.prod_ne_zero_iff]; intro q _
    simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
    exact sub_ne_zero.mpr (hlam_ne q).symm
  have htrace_zero : ∀ p : Fin p_i × Fin s_bar,
      Algebra.trace Fi K (b_shift p * (Polynomial.aeval (lam_i_star ^ u) P * β)) = 0 := by
    rintro ⟨j, t⟩
    have hcomb : (∑ a ∈ Finset.range (Q.card + 1),
        P.coeff a * (Algebra.trace Fi K (e j * lam_i_star ^ (u * (t.1 + a) + m) * β) +
          ∑ i : {i : Fin n_bar // i ≠ i_star},
            (lam_other i) ^ (u * (t.1 + a) + m) * Υ i j)) = 0 :=
      Finset.sum_eq_zero fun a ha ↦ by
        rw [hspec (t.1 + a) (by have := Finset.mem_range.mp ha; have := t.2; omega) j, mul_zero]
    have hpow_K : ∀ a : ℕ, lam_i_star ^ (u * (t.1 + a) + m) =
        lam_i_star ^ (u * t.1 + m) * (lam_i_star ^ u) ^ a := fun a ↦ by
      rw [← pow_mul, ← pow_add]; congr 1; ring
    have hpow_Fi : ∀ (i : {i : Fin n_bar // i ≠ i_star}) (a : ℕ),
        (lam_other i) ^ (u * (t.1 + a) + m) =
          (lam_other i) ^ (u * t.1 + m) * ((lam_other i) ^ u) ^ a := fun i a ↦ by
      rw [← pow_mul, ← pow_add]; congr 1; ring
    have hpart1 : (∑ a ∈ Finset.range (Q.card + 1),
        P.coeff a * Algebra.trace Fi K (e j * lam_i_star ^ (u * (t.1 + a) + m) * β)) =
      Algebra.trace Fi K (b_shift (j, t) * (Polynomial.aeval (lam_i_star ^ u) P * β)) := by
      rw [hb_shift j t, Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hP_deg.le),
        Finset.sum_mul, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [hpow_K a, ← smul_eq_mul, ← LinearMap.map_smul]; congr 1
      rw [Algebra.smul_def, Algebra.smul_def]; ring
    have hpart2 : (∑ a ∈ Finset.range (Q.card + 1), P.coeff a *
        ∑ i : {i : Fin n_bar // i ≠ i_star}, (lam_other i) ^ (u * (t.1 + a) + m) * Υ i j) = 0 := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi_sum : (∑ a ∈ Finset.range (Q.card + 1),
          P.coeff a * ((lam_other i) ^ (u * (t.1 + a) + m) * Υ i j)) =
        (lam_other i) ^ (u * t.1 + m) * P.eval ((lam_other i) ^ u) * Υ i j := by
        rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP_deg.le),
          Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ ↦ by rw [hpow_Fi i a]; ring
      rw [hi_sum]; by_cases hiH : i ∈ H
      · rw [congrFun (hvan i hiH) j, Pi.zero_apply, mul_zero]
      · rw [Polynomial.eval_prod, Finset.prod_eq_zero (Set.mem_toFinset.mpr hiH) (by simp),
          mul_zero, zero_mul]
    rw [show (∑ a ∈ Finset.range (Q.card + 1), P.coeff a *
        (Algebra.trace Fi K (e j * lam_i_star ^ (u * (t.1 + a) + m) * β) +
          ∑ i : {i : Fin n_bar // i ≠ i_star}, (lam_other i) ^ (u * (t.1 + a) + m) * Υ i j)) =
      Algebra.trace Fi K (b_shift (j, t) * (Polynomial.aeval (lam_i_star ^ u) P * β)) + 0 by
      rw [← hpart1, ← hpart2, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ mul_add _ _ _, add_zero] at hcomb
    exact hcomb
  have hβ0 : β = 0 := (mul_eq_zero.mp
    (eq_zero_of_forall_trace_basis_mul_eq_zero b_shift htrace_zero)).resolve_left hP_aeval_ne
  refine ⟨hβ0, ?_⟩; ext i j; by_cases hiH : i ∈ H
  · exact congrFun (hvan i hiH) j
  · have hvand : ∀ w < Q.card,
        ∑ q ∈ Q, (((lam_other q) ^ u) ^ w) * ((lam_other q) ^ m * Υ q j) = 0 := fun w hw ↦ by
      have h0 := hspec w (by omega) j; rw [hβ0, mul_zero, map_zero, zero_add] at h0; rw [← h0]
      refine (Finset.sum_congr rfl fun q _ ↦ by rw [← mul_assoc, ← pow_mul, ← pow_add]).trans
        (Finset.sum_subset (Finset.subset_univ Q) fun q _ hqQ ↦ ?_)
      have hqH : q ∈ H := by by_contra hnot; exact hqQ (Set.mem_toFinset.mpr hnot)
      rw [congrFun (hvan q hqH) j, Pi.zero_apply, mul_zero]
    have hq0 := eq_zero_of_injOn_of_sum_pow_mul_eq_zero Q (fun q ↦ (lam_other q) ^ u)
      (fun q ↦ (lam_other q) ^ m * Υ q j) (fun _ _ _ _ h ↦ hlam_inj h) hvand i
      (Set.mem_toFinset.mpr hiH)
    exact (mul_eq_zero.mp hq0).resolve_left (pow_ne_zero m (hlam0 i))

/-- The auxiliary trace array code `rsAuxTraceCode` is an
`((n_bar - 1), (n_bar - 1) - (r_checks - s_bar))` MDS array code over `Fi`. -/
theorem isMDSArrayCode_rsAuxTraceCode (b_shift : Module.Basis (Fin p_i × Fin s_bar) Fi K)
    (hb_shift : ∀ j : Fin p_i, ∀ t : Fin s_bar,
      b_shift (j, t) = e j * lam_i_star ^ (u * (t : ℕ) + m))
    (hs_le : s_bar ≤ r_checks) (hr_le : r_checks - s_bar ≤ n_bar - 1)
    {lam_other : {i : Fin n_bar // i ≠ i_star} → Fi} (hlam0 : ∀ i, lam_other i ≠ 0)
    (hlam_inj : Function.Injective (fun i ↦ (lam_other i) ^ u))
    (hlam_ne : ∀ i, algebraMap Fi K ((lam_other i) ^ u) ≠ lam_i_star ^ u) :
    TauCeti.IsMDSArrayCode
      (rsAuxTraceCode Fi i_star e lam_i_star lam_other u m r_checks)
      ((n_bar - 1) - (r_checks - s_bar)) := by
  classical
  let ι := {i : Fin n_bar // i ≠ i_star}; let k' := (n_bar - 1) - (r_checks - s_bar)
  have hcard_ι : Fintype.card ι = n_bar - 1 := card_ne_i_star i_star
  refine ⟨by rw [hcard_ι]; omega, fun H hH ↦ ?_⟩
  let Φ : (K × (ι → Fin p_i → Fi)) →ₗ[Fi] (Fin r_checks → Fin p_i → Fi) :=
    { toFun := fun p w j ↦ Algebra.trace Fi K (e j * lam_i_star ^ (u * (w : ℕ) + m) * p.1) +
        ∑ i : ι, (lam_other i) ^ (u * (w : ℕ) + m) * p.2 i j
      map_add' := fun _ _ ↦ by
        ext w j; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, map_add,
          Finset.sum_add_distrib]; abel
      map_smul' := fun _ _ ↦ by
        ext w j; simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, mul_smul_comm, map_smul,
          smul_eq_mul, RingHom.id_apply, mul_add, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring }
  let resH : (K × (ι → Fin p_i → Fi)) →ₗ[Fi] (H → Fin p_i → Fi) :=
    { toFun := fun p i ↦ p.2 i.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let Ψ := LinearMap.prod Φ resH
  have hΨ_inj : Function.Injective Ψ := by
    rw [injective_iff_map_eq_zero]; rintro ⟨β, Υ⟩ h0
    obtain ⟨rfl, rfl⟩ := eq_zero_of_rsAuxTrace_vanish_on_subset b_shift hb_shift
      hs_le hr_le hlam0 hlam_inj hlam_ne hH
      (fun w hw j ↦ congrFun (congrFun (congrArg Prod.fst h0) ⟨w, hw⟩) j)
      (fun i hi ↦ congrFun (congrArg Prod.snd h0) ⟨i, hi⟩)
    rfl
  have hH_fintype : Fintype.card H = k' := by rwa [Set.fintypeCard_eq_ncard]
  have hfin_eq : Module.finrank Fi (K × (ι → Fin p_i → Fi)) =
      Module.finrank Fi ((Fin r_checks → Fin p_i → Fi) × (H → Fin p_i → Fi)) := by
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_eq_card_basis b_shift]
    simp only [Module.finrank_pi_fintype, Module.finrank_self, mul_one, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, Fintype.card_prod, Fintype.card_fin, hcard_ι, hH_fintype]
    have hsum : s_bar + (n_bar - 1) = r_checks + k' := by omega
    calc p_i * s_bar + (n_bar - 1) * p_i = (s_bar + (n_bar - 1)) * p_i := by ring
      _ = (r_checks + k') * p_i := by rw [hsum]
      _ = r_checks * p_i + k' * p_i := by ring
  have hΨ_surj : Function.Surjective Ψ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp hΨ_inj
  constructor
  · rintro ⟨Υ₁, β₁, h₁⟩ ⟨Υ₂, β₂, h₂⟩ heq
    have hΨ_eq : Ψ (β₁, Υ₁) = Ψ (β₂, Υ₂) :=
      Prod.ext (funext fun w ↦ funext fun j ↦ (h₁ w.1 w.2 j).trans (h₂ w.1 w.2 j).symm) heq
    exact Subtype.ext (congrArg Prod.snd (hΨ_inj hΨ_eq))
  · intro v; obtain ⟨⟨β, Υ⟩, hΨv⟩ := hΨ_surj (0, v)
    exact ⟨⟨Υ, β, fun w hw j ↦ congrFun (congrFun (congrArg Prod.fst hΨv) ⟨w, hw⟩) j⟩,
      congrArg Prod.snd hΨv⟩

end AuxTraceMDS
end ParityAndAuxTraceCode

/-- Direct field-tower MDS property for `rsAuxTraceCode` without auxiliary basis or injectivity
hypotheses. -/
theorem isMDSArrayCode_rsAuxTraceCode_of_tower
    (Fq : Type*) {K : Type*} [Field Fq] [Field K] [Algebra Fq K]
    [FiniteDimensional Fq K] [Algebra.IsSeparable Fq K]
    {n_bar u s_bar m r_checks : ℕ} {p : Fin n_bar → ℕ} {lam : Fin n_bar → K} {α : K}
    (hp_prime : ∀ i, Nat.Prime (p i)) (hp_inj : Function.Injective p)
    (hlam_deg : ∀ i, Module.finrank Fq (IntermediateField.adjoin Fq {lam i}) = p i)
    (hu : 0 < u) (hp_gt : ∀ i, u < p i)
    (hK_deg : Module.finrank (rsSubfieldF Fq lam) K = s_bar)
    (hα_gen : IntermediateField.adjoin (rsSubfieldF Fq lam) {α} = ⊤)
    (hs_bar : 1 ≤ s_bar) {i_star : Fin n_bar} (hdvd : s_bar ∣ (p i_star - 1))
    (hs_le : s_bar ≤ r_checks) (hr_le : r_checks - s_bar ≤ n_bar - 1)
    (e : Module.Basis (Fin (p i_star)) (rsSubfieldFi Fq lam i_star)
      (rsSubspaceS (rsSubfieldFi Fq lam i_star) α (lam i_star) u (p i_star) s_bar)) :
    TauCeti.IsMDSArrayCode
      (rsAuxTraceCode (rsSubfieldFi Fq lam i_star) i_star (fun j ↦ (e j : K)) (lam i_star)
        (fun i ↦ rsSubfieldFiLam Fq lam i_star i.1 i.2) u m r_checks)
      ((n_bar - 1) - (r_checks - s_bar)) := by
  have : Algebra.IsSeparable (rsSubfieldFi Fq lam i_star) K :=
    Algebra.isSeparable_tower_top_of_isSeparable Fq (rsSubfieldFi Fq lam i_star) K
  have hpow_inj := rsLamPow_injective Fq hp_prime hp_inj hlam_deg hu hp_gt
  refine isMDSArrayCode_rsAuxTraceCode
    (rsShiftedBasis_of_tower Fq hp_prime hp_inj hlam_deg hu hp_gt hK_deg hα_gen hs_bar hdvd e m)
    (fun j t ↦ rsShiftedBasis_of_tower_apply Fq hp_prime hp_inj hlam_deg hu hp_gt hK_deg hα_gen
      hs_bar hdvd e m (j, t))
    hs_le hr_le
    (fun i h0 ↦ rsLam_ne_zero Fq hp_prime hlam_deg i.1 (by
      simpa [coe_rsSubfieldFiLam] using congrArg Subtype.val h0))
    (fun i₁ i₂ h ↦ Subtype.ext (hpow_inj (by
      simpa [coe_rsSubfieldFiLam] using congrArg Subtype.val h)))
    (fun i h ↦ i.2 (hpow_inj (by simpa [map_pow, algebraMap_rsSubfieldFiLam] using h)))

/-! ### 3. Low-access dual-basis construction and coordinate-level trace expansion -/
section LowAccessDualBasis

variable {Fq Fi K : Type*} [Field Fq] [Field Fi] [Field K]
  [Algebra Fq Fi] [Algebra Fi K] [Algebra Fq K] [IsScalarTower Fq Fi K]

/-- `Fq`-linear independence of `(t, j) ↦ algebraMap Fi K (ε t) * e j`. -/
theorem linearIndependent_rsLowAccessFamily {p_star p_i : ℕ}
    (ε : Module.Basis (Fin p_star) Fq Fi) {e : Fin p_i → K} (he : LinearIndependent Fi e) :
    LinearIndependent Fq (fun p : Fin p_star × Fin p_i ↦ algebraMap Fi K (ε p.1) * e p.2) := by
  rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fintype.sum_prod_type_right] at hg
  have hg' : ∑ j : Fin p_i, (∑ t : Fin p_star, g (t, j) • ε t) • e j = 0 := by
    rw [← hg]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_smul]; refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply Fq Fi K,
      Algebra.smul_def, mul_assoc]
  have hj0 := Fintype.linearIndependent_iff.mp he _ hg'
  intro ⟨t, j⟩; exact Fintype.linearIndependent_iff.mp ε.linearIndependent _ (hj0 j) t

/-- Extending the `p_star * p_i` linearly independent products `algebraMap Fi K (ε t) * e j` to a
full `Fq`-basis `β` of `K` indexed by `Fin ℓ`, placing `(t, j)` at `finProdFinEquiv (t, j)`. -/
theorem exists_rsLowAccessBasis [FiniteDimensional Fq K] {p_star p_i ℓ : ℕ}
    (ε : Module.Basis (Fin p_star) Fq Fi) {e : Fin p_i → K} (he : LinearIndependent Fi e)
    (hℓ : Module.finrank Fq K = ℓ) :
    ∃ (hle : p_star * p_i ≤ ℓ) (β : Module.Basis (Fin ℓ) Fq K),
      ∀ (t : Fin p_star) (j : Fin p_i),
        β (Fin.castLE hle (finProdFinEquiv (t, j))) = algebraMap Fi K (ε t) * e j := by
  classical
  let v : Fin (p_star * p_i) → K :=
    fun idx ↦ algebraMap Fi K (ε (finProdFinEquiv.symm idx).1) * e (finProdFinEquiv.symm idx).2
  have hv_li : LinearIndependent Fq v := (linearIndependent_rsLowAccessFamily ε he).comp
    finProdFinEquiv.symm finProdFinEquiv.symm.injective
  have hle : p_star * p_i ≤ ℓ := by
    simpa [Fintype.card_fin, hℓ] using hv_li.fintype_card_le_finrank
  have hrange_li : LinearIndepOn Fq id (Set.range v) := hv_li.linearIndepOn_id
  let I : Type _ := hrange_li.extend (Set.subset_univ (Set.range v))
  let bExt : Module.Basis I Fq K := Module.Basis.extend hrange_li
  have : Finite I := Module.Finite.finite_basis bExt; let _ : Fintype I := Fintype.ofFinite I
  have hcard_I : Fintype.card I = ℓ := by rw [← Module.finrank_eq_card_basis bExt, hℓ]
  let incl : Fin (p_star * p_i) → I :=
    fun idx ↦ ⟨v idx, hrange_li.subset_extend (Set.subset_univ _) ⟨idx, rfl⟩⟩
  have hincl_inj : Function.Injective incl := fun _ _ h ↦ hv_li.injective (congrArg Subtype.val h)
  let A : Finset I := Finset.univ.image incl
  have hA_card : A.card = p_star * p_i := by
    rw [Finset.card_image_of_injective _ hincl_inj, Finset.card_univ, Fintype.card_fin]
  let eA_inv : Fin (p_star * p_i) → A :=
    fun idx ↦ ⟨incl idx, Finset.mem_image.mpr ⟨idx, Finset.mem_univ _, rfl⟩⟩
  have heA_bij : Function.Bijective eA_inv := (Fintype.bijective_iff_injective_and_card eA_inv).mpr
    ⟨fun _ _ h ↦ hincl_inj (congrArg Subtype.val h), by simp [hA_card]⟩
  let eA : A ≃ Fin (p_star * p_i) := (Equiv.ofBijective eA_inv heA_bij).symm
  let eAc : {x : I // x ∉ A} ≃ Fin (ℓ - p_star * p_i) := Fintype.equivFinOfCardEq (by
    rw [Fintype.card_subtype_compl, hcard_I, Fintype.card_coe, hA_card])
  let splitI : I ≃ A ⊕ {x : I // x ∉ A} :=
    { toFun := fun x ↦ if hx : x ∈ A then Sum.inl ⟨x, hx⟩ else Sum.inr ⟨x, hx⟩
      invFun := Sum.elim Subtype.val Subtype.val
      left_inv := fun x ↦ by by_cases hx : x ∈ A <;> simp [hx]
      right_inv := by rintro (⟨x, hx⟩ | ⟨x, hx⟩) <;> simp [hx] }
  let φ : I ≃ Fin ℓ := splitI.trans ((Equiv.sumCongr eA eAc).trans
    (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hle))))
  refine ⟨hle, bExt.reindex φ, fun t j ↦ ?_⟩
  let idx : Fin (p_star * p_i) := finProdFinEquiv (t, j)
  have hφ_incl : φ (incl idx) = Fin.castLE hle idx := by
    apply Fin.ext
    have hmem : incl idx ∈ A := Finset.mem_image.mpr ⟨idx, Finset.mem_univ _, rfl⟩
    have heA_eq : eA ⟨incl idx, hmem⟩ = idx :=
      (Equiv.ofBijective eA_inv heA_bij).symm_apply_apply idx
    simp [φ, splitI, hmem, heA_eq]
  rw [← hφ_incl, Module.Basis.reindex_apply, Equiv.symm_apply_apply,
    Module.Basis.extend_apply_self]; dsimp only [incl, v, idx]; rw [Equiv.symm_apply_apply]

/-- Coordinate-level low-access helper trace expansion: when `y (i, g)` stores the coordinates of
`v_{i,g} * c (i, g)` in the dual basis `β.traceDual`, `rsHelperTraceVec` depends strictly on the
first `p_star * p_i` coordinates `finProdFinEquiv (t, j)` (`t : Fin p_star`, `j : Fin p_i`). -/
theorem rsHelperTraceVec_eq_sum_dualCoord
    [FiniteDimensional Fq Fi] [FiniteDimensional Fi K] [FiniteDimensional Fq K]
    [Algebra.IsSeparable Fq Fi] [Algebra.IsSeparable Fq K]
    {n_bar u p_star p_i ℓ : ℕ} {lam_vec : Fin n_bar → K} {γ : K}
    (hΩ : Function.Injective (rsEvalPoint (u := u) lam_vec γ)) (i_star : Fin n_bar) (γ_Fi : Fi)
    (ε : Module.Basis (Fin p_star) Fq Fi) (e : Fin p_i → K) (β : Module.Basis (Fin ℓ) Fq K)
    (hle : p_star * p_i ≤ ℓ)
    (hβ : ∀ (t : Fin p_star) (j : Fin p_i),
      β (Fin.castLE hle (finProdFinEquiv (t, j))) = algebraMap Fi K (ε t) * e j)
    {c : Fin n_bar × Fin u → K} {y : Fin n_bar × Fin u → Fin ℓ → Fq}
    (hy : ∀ p a, β.traceDual.repr ((TauCeti.grsNodalUnit hΩ p : K) * c p) a = y p a)
    (m : ℕ) (i : {i : Fin n_bar // i ≠ i_star}) (j : Fin p_i) :
    rsHelperTraceVec hΩ i_star γ_Fi e c m i j = ∑ g : Fin u, γ_Fi ^ ((g : ℕ) * m) *
      ∑ t : Fin p_star, (y (i.1, g) (Fin.castLE hle (finProdFinEquiv (t, j)))) • ε.traceDual t := by
  rw [rsHelperTraceVec_def]; refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [trace_eq_sum_trace_tower_traceDual ε]; congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← hy (i.1, g) (Fin.castLE hle (finProdFinEquiv (t, j))), Module.Basis.traceDual_repr_apply,
    Algebra.traceForm_apply, hβ t j]; congr 2; ring

end LowAccessDualBasis
end Papers.arxiv_2109_08302
