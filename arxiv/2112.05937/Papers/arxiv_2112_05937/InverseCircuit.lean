module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shengbin Wang, Zhimin Wang, Runhong He,
   Guolong Cui, Shangshang Shi, Ruimin Shang, Jiayun Li, Yanan Li, Wendong Li, Zhiqiang Wei,
   Yongjian Gu, "Black-Box Quantum State Preparation with Inverse Coefficients",
   arXiv:2112.05937, https://arxiv.org/abs/2112.05937, DOI:
   https://doi.org/10.1088/1367-2630/ac93a8. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Bipartite
public import CslibFrontier.Foundations.Quantum.Measurement
public import Papers.arxiv_2112_05937.Primitives

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section II (Circuit & State Evolution): Inverse Coefficients and Division

Formalization of the quantum circuit (Fig. 1) and unitary state evolution Eqs. (1)–(6) of
Wang et al., *Black-Box Quantum State Preparation with Inverse Coefficients*
(`arXiv:2112.05937`), including both the inverse-coefficients case (`β_i = C`) and the
division adaptation (`β_i / α_i`), as well as the un-computation amplitude analysis.

## Main definitions

* `uniformIndexState`: the uniform index superposition `d^{-1/2} ∑_{i=0}^{d-1} |i⟩`.
* `oracleUnitary`: the black-box data oracle `U_o` mapping `|i⟩|0⟩ ↦ |i⟩|α_i⟩` (Eq. (1)).
* `inverseTargetState`, `divisionTargetState`: ideal target states Eq. (2) and Section II
  division state `‖β/α‖₂⁻¹ ∑_i (β_i / α_i) |i⟩`.
* `multPerm`, `multUnitary`, `compUnitary`, `hadamardLowUnitary`: explicit unitary realizations
  of the `Mult`, `Comp`, and `H^{\otimes m}` modules of Fig. 1.
* `psiStart`, `psiIniti`, `psiMulti`, `psiComp`, `psiUndo`: step-by-step state evolution
  Eqs. (3)–(6).

## Main results

* `oracleUnitary_uniform`: Eq. (1) oracle action on uniform superposition.
* `psiIniti_eq`, `psiMulti_eq`, `psiComp_eq`: exact unitary state evolution Eqs. (3)–(5).
* `psiComp_flagZero_prob_at_index`: un-computation amplitude analysis (before `Mult†` and
  `H^{\otimes m}`, the `|0⟩_flag` branch for index `i` has norm `√(K_i / 2^m)`).
* `psiUndo_good_amplitude`, `psiUndo_orthogonal_decomp`: exact Eq. (6) decomposition with
  transduced amplitudes `K_i / 2^m = ⌈2^m β_i / α_i⌉ / 2^m` and orthogonal garbage `|ω⟩`.
-/

public section

namespace Papers.arxiv_2112_05937

open Cslib.Quantum Finset

/-! ### Register Encodings and Reversible Multiplication Permutation -/

/-- Canonical product equivalence `Fin (2 ^ n) × Fin (2 ^ m) ≃ Fin (2 ^ (m + n))` viewing an
`(m + n)`-bit integer as `high * 2^m + low`. -/
def splitProdEquiv (m n : ℕ) : Fin (2 ^ n) × Fin (2 ^ m) ≃ Fin (2 ^ (m + n)) :=
  finProdFinEquiv.trans (finCongr (by rw [pow_add, mul_comm]))

/-- Embed an `m`-bit integer `j ∈ Fin (2^m)` into `Fin (2^(m+n))` with zero high `n` bits. -/
def embedLow (m n : ℕ) (j : Fin (2 ^ m)) : Fin (2 ^ (m + n)) :=
  splitProdEquiv m n (0, j)

@[simp]
theorem embedLow_val (m n : ℕ) (j : Fin (2 ^ m)) : (embedLow m n j : ℕ) = j.val := by
  simp [embedLow, splitProdEquiv]

@[simp]
theorem embedLow_zero (m n : ℕ) : embedLow m n (0 : Fin (2 ^ m)) = 0 := by
  ext
  simp [embedLow_val]

/-- The `m`-qubit parallel Hadamard unitary `H^{\otimes m}` acting on the low `m` qubits of an
`(m + n)`-qubit register while leaving the high `n` qubits unchanged. -/
noncomputable def hadamardLowUnitary (m n : ℕ) :
    EuclideanSpace ℂ (Fin (2 ^ (m + n))) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (2 ^ (m + n))) :=
  (equivUnitary (splitProdEquiv m n)).symm.trans
    ((tensorRight (hadamardUnitary m)).trans (equivUnitary (splitProdEquiv m n)))

/-- Applying `hadamardLowUnitary m n` to `|0⟩` produces the uniform superposition over the low
`m`-bit states `embedLow m n j`. -/
theorem hadamardLowUnitary_ket_zero (m n : ℕ) :
    hadamardLowUnitary m n (ket (0 : Fin (2 ^ (m + n)))) =
      (((Real.sqrt ((2 ^ m : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) • ∑ j : Fin (2 ^ m), ket (embedLow m n j) := by
  have h0 : (equivUnitary (splitProdEquiv m n)).symm (ket (0 : Fin (2 ^ (m + n)))) =
      prodState (ket (0 : Fin (2 ^ n))) (ket (0 : Fin (2 ^ m))) := by
    rw [prodState_ket]
    have h1 : equivUnitary (splitProdEquiv m n)
        (ket ((0 : Fin (2 ^ n)), (0 : Fin (2 ^ m)))) = ket (0 : Fin (2 ^ (m + n))) := by
      rw [equivUnitary_ket]
      exact congrArg ket (embedLow_zero m n)
    exact (LinearIsometryEquiv.symm_apply_eq _).mpr h1.symm
  rw [hadamardLowUnitary, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    h0, tensorRight_prodState, hadamardUnitary_ket_zero]
  have hprod : prodState (ket (0 : Fin (2 ^ n)))
      ((((Real.sqrt ((2 ^ m : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) • ∑ j : Fin (2 ^ m), ket j) =
      (((Real.sqrt ((2 ^ m : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) •
        ∑ j : Fin (2 ^ m), ket ((0 : Fin (2 ^ n)), j) := by
    ext ⟨q, r⟩
    simp only [prodState_apply, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, ket_apply,
      smul_eq_mul]
    by_cases hq : q = 0
    · subst hq
      simp
    · simp [hq]
  rw [hprod, map_smul, map_sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [equivUnitary_ket]
  rfl

/-- Applying `hadamardLowUnitary m n` to any state `ψ` has `|0⟩` amplitude equal to
`2^{-m/2} ∑_{j : Fin (2^m)} ψ(embedLow m n j)`. -/
theorem hadamardLowUnitary_apply_zero (m n : ℕ)
    (ψ : EuclideanSpace ℂ (Fin (2 ^ (m + n)))) :
    (hadamardLowUnitary m n ψ).ofLp (0 : Fin (2 ^ (m + n))) =
      (((Real.sqrt ((2 ^ m : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) *
        ∑ j : Fin (2 ^ m), ψ.ofLp (embedLow m n j) := by
  have hsymm0 : (splitProdEquiv m n).symm (0 : Fin (2 ^ (m + n))) = (0, 0) := by
    rw [Equiv.symm_apply_eq]
    exact (embedLow_zero m n).symm
  rw [hadamardLowUnitary, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    equivUnitary_apply, hsymm0, tensorRight_apply, hadamardUnitary_apply_zero]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [condState_apply, equivUnitary_symm, equivUnitary_apply, Equiv.symm_symm]
  rfl

/-- Extend any injection from a subset `S ⊆ α` into a finite type `α` to a bijection
`Equiv.Perm α` agreeing with `f` on `S`. -/
noncomputable def extendInjToPerm {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (f : {x // x ∈ S} → α) (hf : Function.Injective f) : Equiv.Perm α := by
  classical
  let T : Finset α := univ.image f
  have hcard : S.card = T.card := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_coe]
  let e1 : {x // x ∈ S} ≃ {y // y ∈ T} :=
    Equiv.ofBijective
      (fun x => ⟨f x, Finset.mem_image.mpr ⟨x, mem_univ x, rfl⟩⟩)
      ⟨fun a b h => hf (congrArg Subtype.val h), fun ⟨y, hy⟩ => by
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
        exact ⟨x, rfl⟩⟩
  have hcompl_card : Fintype.card {x // x ∉ S} = Fintype.card {y // y ∉ T} := by
    have h1 : Fintype.card {x // x ∉ S} = Fintype.card α - S.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe]
    have h2 : Fintype.card {y // y ∉ T} = Fintype.card α - T.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe]
    rw [h1, h2, hcard]
  let e2 : {x // x ∉ S} ≃ {y // y ∉ T} := Fintype.equivOfCardEq hcompl_card
  exact (Equiv.sumCompl (· ∈ S)).symm.trans ((Equiv.sumCongr e1 e2).trans (Equiv.sumCompl (· ∈ T)))

theorem extendInjToPerm_apply_mem {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (f : {x // x ∈ S} → α) (hf : Function.Injective f)
    {x : α} (hx : x ∈ S) :
    extendInjToPerm S f hf x = f ⟨x, hx⟩ := by
  classical
  simp only [extendInjToPerm, Equiv.trans_apply]
  have h1 : (Equiv.sumCompl (· ∈ S)).symm x = Sum.inl ⟨x, hx⟩ := by
    rw [Equiv.symm_apply_eq]
    rfl
  rw [h1]
  rfl

private def lowSubset (m n : ℕ) : Finset (Fin (2 ^ (m + n))) :=
  univ.filter (fun x => x.val < 2 ^ m)

private def mulLowMap (m n : ℕ) (a : Fin (2 ^ n))
    (x : {x : Fin (2 ^ (m + n)) // x ∈ lowSubset m n}) : Fin (2 ^ (m + n)) :=
  ⟨a.val * x.1.val, by
    have hx : x.1.val < 2 ^ m := (mem_filter.mp x.2).2
    calc a.val * x.1.val < 2 ^ n * 2 ^ m := Nat.mul_lt_mul_of_lt_of_lt a.isLt hx
      _ = 2 ^ (m + n) := by rw [pow_add, mul_comm]⟩

private theorem mulLowMap_injective (m n : ℕ) {a : Fin (2 ^ n)} (ha : 0 < a.val) :
    Function.Injective (mulLowMap m n a) := by
  intro x y hxy
  apply Subtype.ext
  apply Fin.ext
  have hval : a.val * x.1.val = a.val * y.1.val := congrArg Fin.val hxy
  exact Nat.eq_of_mul_eq_mul_left ha hval

/-- Reversible multiplication permutation `π_a ∈ Equiv.Perm (Fin (2^(m+n)))` mapping every low
`m`-bit integer `j < 2^m` to `a * j` whenever `a > 0` (and acting as the identity if `a = 0`). -/
noncomputable def multPerm (m n : ℕ) (a : Fin (2 ^ n)) : Equiv.Perm (Fin (2 ^ (m + n))) :=
  if ha : 0 < a.val then
    extendInjToPerm (lowSubset m n) (mulLowMap m n a) (mulLowMap_injective m n ha)
  else
    Equiv.refl _

/-- For `a > 0` and `j < 2^m`, `multPerm m n a (embedLow m n j)` equals `a * j`. -/
theorem multPerm_apply_embedLow (m n : ℕ) {a : Fin (2 ^ n)} (ha : 0 < a.val) (j : Fin (2 ^ m)) :
    (multPerm m n a (embedLow m n j) : ℕ) = a.val * j.val := by
  rw [multPerm, dite_eq_left ha]
  have hmem : embedLow m n j ∈ lowSubset m n := by
    simp [lowSubset, embedLow_val]
  rw [extendInjToPerm_apply_mem (lowSubset m n) (mulLowMap m n a)
    (mulLowMap_injective m n ha) hmem]
  simp [mulLowMap, embedLow_val]

/-- The product `a * j` as an element of `Fin (2 ^ (m + n))`. -/
def mulProdFin (m n : ℕ) (a : Fin (2 ^ n)) (j : Fin (2 ^ m)) : Fin (2 ^ (m + n)) :=
  ⟨a.val * j.val, by
    calc a.val * j.val < 2 ^ n * 2 ^ m := Nat.mul_lt_mul_of_lt_of_lt a.isLt j.isLt
      _ = 2 ^ (m + n) := by rw [pow_add, mul_comm]⟩

theorem multPerm_embedLow_eq (m n : ℕ) {a : Fin (2 ^ n)} (ha : 0 < a.val) (j : Fin (2 ^ m)) :
    multPerm m n a (embedLow m n j) = mulProdFin m n a j :=
  Fin.ext (multPerm_apply_embedLow m n ha j)

theorem multPerm_symm_mulProdFin (m n : ℕ) {a : Fin (2 ^ n)} (ha : 0 < a.val) (j : Fin (2 ^ m)) :
    (multPerm m n a).symm (mulProdFin m n a j) = embedLow m n j := by
  rw [Equiv.symm_apply_eq]
  exact (multPerm_embedLow_eq m n ha j).symm

/-! ### Full Register Space and Ideal Target States (Eqs. (1)–(2)) -/

/-- Register basis for the Section II circuit (Fig. 1):
`(I, B, A, C, flag) ∈ Fin d × Fin (2^n) × Fin (2^(m+n)) × Fin (2^(m+n)) × Bool`. -/
abbrev InvReg (d n m : ℕ) : Type :=
  Fin d × Fin (2 ^ n) × Fin (2 ^ (m + n)) × Fin (2 ^ (m + n)) × Bool

/-- Uniform index superposition `d^{-1/2} ∑_{i=0}^{d-1} |i⟩`. -/
noncomputable def uniformIndexState (d : ℕ) : EuclideanSpace ℂ (Fin d) :=
  (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) • ∑ i : Fin d, ket i

theorem uniformIndexState_apply (d : ℕ) (i : Fin d) :
    (uniformIndexState d).ofLp i = (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) := by
  simp [uniformIndexState, WithLp.ofLp_sum, ket_apply]

theorem norm_uniformIndexState {d : ℕ} (hd : 0 < d) : ‖uniformIndexState d‖ = 1 := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hsq : ‖uniformIndexState d‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [uniformIndexState_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, inv_pow,
      Real.sq_sqrt (le_of_lt hd')]
    exact mul_inv_cancel₀ (ne_of_gt hd')
  nlinarith [norm_nonneg (uniformIndexState d)]

/-- Black-box data oracle `U_o` on `I ⊗ B` mapping `|i⟩|0⟩ ↦ |i⟩|α_i⟩` (Eq. (1)). -/
noncomputable def oracleUnitary {d n : ℕ} (α : Fin d → ℕ) (hα : ∀ i, α i < 2 ^ n) :
    EuclideanSpace ℂ (Fin d × Fin (2 ^ n)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d × Fin (2 ^ n)) :=
  addEvalUnitary (fun i : Fin d => (⟨α i, hα i⟩ : Fin (2 ^ n)))

/-- Action of `oracleUnitary` on a basis state `|i, 0⟩`. -/
theorem oracleUnitary_ket_zero {d n : ℕ} (α : Fin d → ℕ) (hα : ∀ i, α i < 2 ^ n) (i : Fin d) :
    oracleUnitary α hα (ket (i, (0 : Fin (2 ^ n)))) = ket (i, (⟨α i, hα i⟩ : Fin (2 ^ n))) :=
  addEvalUnitary_ket_zero (fun i : Fin d => (⟨α i, hα i⟩ : Fin (2 ^ n))) i

/-- Uncomputing the oracle maps `|i, α_i⟩` back to `|i, 0⟩`. -/
theorem oracleUnitary_symm_ket {d n : ℕ} (α : Fin d → ℕ) (hα : ∀ i, α i < 2 ^ n) (i : Fin d) :
    (oracleUnitary α hα).symm (ket (i, (⟨α i, hα i⟩ : Fin (2 ^ n)))) =
      ket (i, (0 : Fin (2 ^ n))) :=
  addEvalUnitary_symm_ket (fun i : Fin d => (⟨α i, hα i⟩ : Fin (2 ^ n))) i

/-- Eq. (1): `U_o (d^{-1/2} ∑_i |i⟩|0⟩) = d^{-1/2} ∑_i |i⟩|α_i⟩`. -/
theorem oracleUnitary_uniform {d n : ℕ} (α : Fin d → ℕ) (hα : ∀ i, α i < 2 ^ n) :
    oracleUnitary α hα (prodState (uniformIndexState d) (ket (0 : Fin (2 ^ n)))) =
      (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) •
        ∑ i : Fin d, ket (i, (⟨α i, hα i⟩ : Fin (2 ^ n))) := by
  have hdecomp : prodState (uniformIndexState d) (ket (0 : Fin (2 ^ n))) =
      (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) • ∑ i : Fin d, ket (i, (0 : Fin (2 ^ n))) := by
    ext ⟨i, b⟩
    simp only [prodState_apply, uniformIndexState_apply, PiLp.smul_apply, WithLp.ofLp_sum,
      Finset.sum_apply, ket_apply, smul_eq_mul]
    by_cases hb : b = 0
    · subst hb
      simp
    · simp [hb]
  rw [hdecomp, map_smul, map_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  exact addEvalUnitary_ket_zero (fun i : Fin d => (⟨α i, hα i⟩ : Fin (2 ^ n))) i

/-- The `l₂` norm `‖β / α‖₂ = √(∑_i (β_i / α_i)²)` for the division/inverse target state. -/
noncomputable def ratioL2Norm {d : ℕ} (β α : Fin d → ℕ) : ℝ :=
  Real.sqrt (∑ i : Fin d, ((β i : ℝ) / (α i : ℝ)) ^ 2)

/-- The `l₂` norm `‖1 / α‖₂ = √(∑_i (1 / α_i)²)` appearing in Eq. (2). -/
noncomputable def inverseL2Norm {d : ℕ} (α : Fin d → ℕ) : ℝ :=
  ratioL2Norm (fun _ => 1) α

theorem ratioL2Norm_nonneg {d : ℕ} (β α : Fin d → ℕ) : 0 ≤ ratioL2Norm β α :=
  Real.sqrt_nonneg _

theorem ratioL2Norm_sq {d : ℕ} (β α : Fin d → ℕ) :
    ratioL2Norm β α ^ 2 = ∑ i : Fin d, ((β i : ℝ) / (α i : ℝ)) ^ 2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

theorem ratioL2Norm_pos {d : ℕ} (hd : 0 < d) {β α : Fin d → ℕ}
    (hβ : ∀ i, 0 < β i) (hα : ∀ i, 0 < α i) : 0 < ratioL2Norm β α := by
  apply Real.sqrt_pos.mpr
  let i0 : Fin d := ⟨0, hd⟩
  have hi0 : 0 < ((β i0 : ℝ) / (α i0 : ℝ)) ^ 2 := by
    have hb : (0 : ℝ) < β i0 := Nat.cast_pos.mpr (hβ i0)
    have ha : (0 : ℝ) < α i0 := Nat.cast_pos.mpr (hα i0)
    positivity
  exact lt_of_lt_of_le hi0
    (Finset.single_le_sum (f := fun i : Fin d => ((β i : ℝ) / (α i : ℝ)) ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ i0))

theorem ratioL2Norm_const_eq {d : ℕ} (C : ℕ) (α : Fin d → ℕ) :
    ratioL2Norm (fun _ => C) α = (C : ℝ) * inverseL2Norm α := by
  rw [inverseL2Norm, ratioL2Norm, ratioL2Norm]
  have hsum : ∑ i : Fin d, ((C : ℝ) / (α i : ℝ)) ^ 2 =
      (C : ℝ) ^ 2 * ∑ i : Fin d, ((1 : ℝ) / (α i : ℝ)) ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    ring
  simp only [Nat.cast_one]
  rw [hsum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg C)]

/-- Ideal division target state `‖β / α‖₂⁻¹ ∑_i (β_i / α_i) |i⟩`. -/
noncomputable def divisionTargetState {d : ℕ} (β α : Fin d → ℕ) : EuclideanSpace ℂ (Fin d) :=
  (((ratioL2Norm β α)⁻¹ : ℝ) : ℂ) • ∑ i : Fin d, (((β i : ℝ) / (α i : ℝ)) : ℂ) • ket i

/-- Ideal inverse-coefficients target state Eq. (2): `‖1 / α‖₂⁻¹ ∑_i (1 / α_i) |i⟩`. -/
noncomputable def inverseTargetState {d : ℕ} (α : Fin d → ℕ) : EuclideanSpace ℂ (Fin d) :=
  divisionTargetState (fun _ => 1) α

theorem divisionTargetState_apply {d : ℕ} (β α : Fin d → ℕ) (i : Fin d) :
    (divisionTargetState β α).ofLp i =
      (((ratioL2Norm β α)⁻¹ * ((β i : ℝ) / (α i : ℝ)) : ℝ) : ℂ) := by
  simp only [divisionTargetState, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, ket_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte, Complex.ofReal_mul,
    Complex.ofReal_div]

theorem divisionTargetState_const {d : ℕ} {C : ℕ} (hC : 0 < C) (α : Fin d → ℕ) :
    divisionTargetState (fun _ => C) α = inverseTargetState α := by
  ext i
  rw [inverseTargetState, divisionTargetState_apply, divisionTargetState_apply,
    ratioL2Norm_const_eq C α, inverseL2Norm]
  have hC' : (C : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hC)
  simp only [Nat.cast_one]
  norm_cast
  field_simp

theorem norm_divisionTargetState {d : ℕ} (hd : 0 < d) {β α : Fin d → ℕ}
    (hβ : ∀ i, 0 < β i) (hα : ∀ i, 0 < α i) : ‖divisionTargetState β α‖ = 1 := by
  have hpos := ratioL2Norm_pos hd hβ hα
  have hsq : ‖divisionTargetState β α‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ i : Fin d,
        ‖(divisionTargetState β α).ofLp i‖ ^ 2 =
          (ratioL2Norm β α)⁻¹ ^ 2 * ((β i : ℝ) / (α i : ℝ)) ^ 2 := by
      intro i
      rw [divisionTargetState_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
    simp_rw [hterm, ← mul_sum]
    have hnormsq : ratioL2Norm β α ^ 2 = ∑ i : Fin d, ((β i : ℝ) / (α i : ℝ)) ^ 2 :=
      Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
    rw [← hnormsq, inv_pow]
    exact inv_mul_cancel₀ (pow_ne_zero 2 (ne_of_gt hpos))
  nlinarith [norm_nonneg (divisionTargetState β α)]

theorem norm_inverseTargetState {d : ℕ} (hd : 0 < d) {α : Fin d → ℕ}
    (hα : ∀ i, 0 < α i) : ‖inverseTargetState α‖ = 1 :=
  norm_divisionTargetState hd (fun _ => Nat.one_pos) hα

/-! ### Circuit Unitaries (`Mult`, `Comp`, `H^{\otimes m}`, and Step-by-Step Evolution) -/

/-- The reversible multiplication unitary `Mult` on `InvReg d n m` acting on register `A`
controlled on register `B`: `|i, b, a, c, f⟩ ↦ |i, b, multPerm m n b a, c, f⟩`. -/
noncomputable def multUnitary (d n m : ℕ) :
    EuclideanSpace ℂ (InvReg d n m) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (InvReg d n m) :=
  permUnitary
    { toFun := fun ⟨i, b, a, c, f⟩ => (i, b, multPerm m n b a, c, f)
      invFun := fun ⟨i, b, a, c, f⟩ => (i, b, (multPerm m n b).symm a, c, f)
      left_inv := fun ⟨i, b, a, c, f⟩ => by simp
      right_inv := fun ⟨i, b, a, c, f⟩ => by simp }

theorem multUnitary_ket (d n m : ℕ) (i : Fin d) (b : Fin (2 ^ n))
    (a c : Fin (2 ^ (m + n))) (f : Bool) :
    multUnitary d n m (ket (i, b, a, c, f)) = ket (i, b, multPerm m n b a, c, f) :=
  permUnitary_ket _ _

theorem multUnitary_symm_ket (d n m : ℕ) (i : Fin d) (b : Fin (2 ^ n))
    (a c : Fin (2 ^ (m + n))) (f : Bool) :
    (multUnitary d n m).symm (ket (i, b, a, c, f)) = ket (i, b, (multPerm m n b).symm a, c, f) := by
  rw [multUnitary, permUnitary_symm, permUnitary_ket]
  rfl

/-- The reversible comparison unitary `Comp` on `InvReg d n m` comparing Reg. A against Reg. C:
sets the flag qubit to `|0⟩` (`false`) if `a < c` and `|1⟩` (`true`) if `a ≥ c` (when initially
`|0⟩`). -/
noncomputable def compUnitary (d n m : ℕ) :
    EuclideanSpace ℂ (InvReg d n m) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (InvReg d n m) :=
  permUnitary
    { toFun := fun ⟨i, b, a, c, f⟩ => (i, b, a, c, xor f (decide (c.val ≤ a.val)))
      invFun := fun ⟨i, b, a, c, f⟩ => (i, b, a, c, xor f (decide (c.val ≤ a.val)))
      left_inv := fun ⟨i, b, a, c, f⟩ => by
        dsimp only
        cases f <;> cases decide (c.val ≤ a.val) <;> rfl
      right_inv := fun ⟨i, b, a, c, f⟩ => by
        dsimp only
        cases f <;> cases decide (c.val ≤ a.val) <;> rfl }

theorem compUnitary_ket_false (d n m : ℕ) (i : Fin d) (b : Fin (2 ^ n))
    (a c : Fin (2 ^ (m + n))) :
    compUnitary d n m (ket (i, b, a, c, false)) =
      ket (i, b, a, c, decide (c.val ≤ a.val)) := by
  rw [compUnitary, permUnitary_ket]
  simp

/-- Unitary preparing the scaled numerator `|2^m * β_i⟩` in Reg. C controlled on Reg. I (for
inverse coefficients, take `β_i = C`). -/
noncomputable def loadNumUnitary {d n : ℕ} (m : ℕ) (β : Fin d → ℕ) (hβ : ∀ i, β i < 2 ^ n) :
    EuclideanSpace ℂ (InvReg d n m) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (InvReg d n m) :=
  let cFin : Fin d → Fin (2 ^ (m + n)) := fun i =>
    ⟨2 ^ m * β i, by
      calc 2 ^ m * β i < 2 ^ m * 2 ^ n := Nat.mul_lt_mul_of_pos_left (hβ i) (by positivity)
        _ = 2 ^ (m + n) := (pow_add 2 m n).symm⟩
  permUnitary
    { toFun := fun ⟨i, b, a, c, f⟩ => (i, b, a, c + cFin i, f)
      invFun := fun ⟨i, b, a, c, f⟩ => (i, b, a, c - cFin i, f)
      left_inv := fun ⟨i, b, a, c, f⟩ => by simp
      right_inv := fun ⟨i, b, a, c, f⟩ => by simp }

/-- Coordinate equivalence isolating Reg. A so `hadamardLowUnitary m n` acts cleanly on Reg. A. -/
def focusRegA (d n m : ℕ) :
    InvReg d n m ≃ (Fin d × Fin (2 ^ n) × Fin (2 ^ (m + n)) × Bool) × Fin (2 ^ (m + n)) where
  toFun := fun ⟨i, b, a, c, f⟩ => ((i, b, c, f), a)
  invFun := fun ⟨⟨i, b, c, f⟩, a⟩ => (i, b, a, c, f)
  left_inv := fun ⟨_, _, _, _, _⟩ => rfl
  right_inv := fun ⟨⟨_, _, _, _⟩, _⟩ => rfl

/-- Parallel Hadamard unitary `H^{\otimes m}` acting on the low `m` qubits of Reg. A inside
`InvReg d n m`. -/
noncomputable def hadamardRegA (d n m : ℕ) :
    EuclideanSpace ℂ (InvReg d n m) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (InvReg d n m) :=
  (equivUnitary (focusRegA d n m)).trans
    ((tensorRight (hadamardLowUnitary m n)).trans (equivUnitary (focusRegA d n m)).symm)

theorem hadamardRegA_ket_zero (d n m : ℕ) (i : Fin d) (b : Fin (2 ^ n))
    (c : Fin (2 ^ (m + n))) (f : Bool) :
    hadamardRegA d n m (ket (i, b, (0 : Fin (2 ^ (m + n))), c, f)) =
      (((Real.sqrt ((2 ^ m : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) •
        ∑ j : Fin (2 ^ m), ket (i, b, embedLow m n j, c, f) := by
  rw [hadamardRegA, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    equivUnitary_ket]
  have hk : ket (focusRegA d n m (i, b, (0 : Fin (2 ^ (m + n))), c, f)) =
      prodState (ket (i, b, c, f)) (ket (0 : Fin (2 ^ (m + n)))) := by
    rw [prodState_ket]
    rfl
  rw [hk, tensorRight_prodState, hadamardLowUnitary_ket_zero]
  have hprod : prodState (ket (i, b, c, f))
      ((((Real.sqrt ((2 ^ m : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) • ∑ j : Fin (2 ^ m), ket (embedLow m n j)) =
      (((Real.sqrt ((2 ^ m : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) •
        ∑ j : Fin (2 ^ m), ket ((i, b, c, f), embedLow m n j) := by
    ext ⟨r, a⟩
    simp only [prodState_apply, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, ket_apply,
      smul_eq_mul]
    by_cases hr : r = (i, b, c, f)
    · subst hr
      simp
    · simp [hr]
  rw [hprod, map_smul, map_sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [equivUnitary_symm, equivUnitary_ket]
  rfl

theorem hadamardRegA_apply_zero (d n m : ℕ) (ψ : EuclideanSpace ℂ (InvReg d n m))
    (i : Fin d) (b : Fin (2 ^ n)) (c : Fin (2 ^ (m + n))) (f : Bool) :
    (hadamardRegA d n m ψ).ofLp (i, b, (0 : Fin (2 ^ (m + n))), c, f) =
      (((Real.sqrt ((2 ^ m : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) *
        ∑ j : Fin (2 ^ m), ψ.ofLp (i, b, embedLow m n j, c, f) := by
  rw [hadamardRegA, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    equivUnitary_symm, equivUnitary_apply, Equiv.symm_symm]
  change (tensorRight (hadamardLowUnitary m n) (equivUnitary (focusRegA d n m) ψ)).ofLp
    ((i, b, c, f), (0 : Fin (2 ^ (m + n)))) = _
  rw [tensorRight_apply, hadamardLowUnitary_apply_zero]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [condState_apply, equivUnitary_apply]
  rfl

/-- Lift `oracleUnitary α` from `I ⊗ B` to `InvReg d n m` acting trivially on `A, C, flag`. -/
def focusRegIB (d n m : ℕ) :
    InvReg d n m ≃ (Fin d × Fin (2 ^ n)) × (Fin (2 ^ (m + n)) × Fin (2 ^ (m + n)) × Bool) where
  toFun := fun ⟨i, b, a, c, f⟩ => ((i, b), (a, c, f))
  invFun := fun ⟨⟨i, b⟩, ⟨a, c, f⟩⟩ => (i, b, a, c, f)
  left_inv := fun ⟨_, _, _, _, _⟩ => rfl
  right_inv := fun ⟨⟨_, _⟩, ⟨_, _, _⟩⟩ => rfl

/-- `U_o ⊗ I_{A,C,flag}` on `InvReg d n m`. -/
noncomputable def oracleRegIB {d n : ℕ} (m : ℕ) (α : Fin d → ℕ) (hα : ∀ i, α i < 2 ^ n) :
    EuclideanSpace ℂ (InvReg d n m) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (InvReg d n m) :=
  (equivUnitary (focusRegIB d n m)).trans
    ((tensorLeft (oracleUnitary α hα)).trans (equivUnitary (focusRegIB d n m)).symm)

theorem oracleRegIB_ket_zero {d n : ℕ} (m : ℕ) (α : Fin d → ℕ) (hα : ∀ i, α i < 2 ^ n)
    (i : Fin d) (a c : Fin (2 ^ (m + n))) (f : Bool) :
    oracleRegIB m α hα (ket (i, (0 : Fin (2 ^ n)), a, c, f)) =
      ket (i, ⟨α i, hα i⟩, a, c, f) := by
  rw [oracleRegIB, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    equivUnitary_ket]
  have hk : ket (focusRegIB d n m (i, (0 : Fin (2 ^ n)), a, c, f)) =
      prodState (ket (i, (0 : Fin (2 ^ n)))) (ket (a, c, f)) := by
    rw [prodState_ket]
    rfl
  rw [hk, tensorLeft_prodState, oracleUnitary, addEvalUnitary_ket_zero, prodState_ket,
    equivUnitary_symm, equivUnitary_ket]
  rfl

/-- Fixed-point scaled numerator `2^m * β_i` inside `Fin (2^(m+n))`. -/
def scaledNumFin (m n : ℕ) {b : ℕ} (hb : b < 2 ^ n) : Fin (2 ^ (m + n)) :=
  ⟨2 ^ m * b, by
    calc 2 ^ m * b < 2 ^ m * 2 ^ n := Nat.mul_lt_mul_of_pos_left hb (by positivity)
      _ = 2 ^ (m + n) := (pow_add 2 m n).symm⟩

/-- Exact threshold count `K_i = ⌈2^m β_i / α_i⌉` of `j ∈ Fin (2^m)` with
`α_i * j < 2^m * β_i`. -/
noncomputable def thresholdCount (m : ℕ) (b a : ℕ) : ℕ :=
  Nat.ceil ((2 ^ m : ℝ) * ((b : ℝ) / (a : ℝ)))

theorem thresholdCount_pos (m : ℕ) {b a : ℕ} (hb : 0 < b) (ha : 0 < a) :
    0 < thresholdCount m b a := by
  rw [thresholdCount, Nat.ceil_pos]
  exact mul_pos (by positivity) (div_pos (Nat.cast_pos.mpr hb) (Nat.cast_pos.mpr ha))

theorem thresholdCount_bounds (m a b : ℕ) :
    (b : ℝ) / (a : ℝ) ≤ (thresholdCount m b a : ℝ) / (2 ^ m : ℝ) ∧
      (thresholdCount m b a : ℝ) / (2 ^ m : ℝ) < (b : ℝ) / (a : ℝ) + (2 ^ m : ℝ)⁻¹ :=
  ceil_div_two_pow_bounds m (div_nonneg (Nat.cast_nonneg b) (Nat.cast_nonneg a))

theorem thresholdCount_eq_of_dvd (m : ℕ) {a b : ℕ} (ha : 0 < a) (hdvd : a ∣ 2 ^ m * b) :
    (thresholdCount m b a : ℝ) / (2 ^ m : ℝ) = (b : ℝ) / (a : ℝ) := by
  obtain ⟨k, hk⟩ := hdvd
  have ha' : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt ha)
  have hmul : (2 ^ m : ℝ) * ((b : ℝ) / (a : ℝ)) = (k : ℝ) := by
    have hk' : ((2 ^ m * b : ℕ) : ℝ) = ((a * k : ℕ) : ℝ) := by exact_mod_cast hk
    push_cast at hk'
    field_simp
    linarith
  exact ceil_div_two_pow_eq_of_exact m hmul

theorem lt_scaled_iff_lt_ratio (m : ℕ) {a b : ℕ} (ha : 0 < a) (j : Fin (2 ^ m)) :
    a * j.val < 2 ^ m * b ↔ (j : ℝ) / (2 ^ m : ℝ) < (b : ℝ) / (a : ℝ) := by
  have ha' : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hpow : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
  rw [div_lt_div_iff₀ hpow ha']
  have hcast : ((a * j.val : ℕ) : ℝ) < ((2 ^ m * b : ℕ) : ℝ) ↔ a * j.val < 2 ^ m * b :=
    Nat.cast_lt
  rw [← hcast]
  push_cast
  constructor <;> intro h <;> linarith

theorem card_lt_scaled (m : ℕ) {a b : ℕ} (ha : 0 < a) (hba : b ≤ a) :
    (univ.filter (fun j : Fin (2 ^ m) => a * j.val < 2 ^ m * b)).card =
      thresholdCount m b a := by
  have ha' : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hle1 : (b : ℝ) / (a : ℝ) ≤ 1 := by
    rw [div_le_one ha']
    exact Nat.cast_le.mpr hba
  have hfilt : univ.filter (fun j : Fin (2 ^ m) => a * j.val < 2 ^ m * b) =
      univ.filter (fun j : Fin (2 ^ m) => (j : ℝ) / (2 ^ m : ℝ) < (b : ℝ) / (a : ℝ)) := by
    ext j
    simp only [mem_filter, mem_univ, true_and]
    exact lt_scaled_iff_lt_ratio m ha j
  rw [hfilt, card_filter_lt_mul_two_pow m hle1]
  rfl

/-- Starting state `|ψ_0⟩ = (d^{-1/2} ∑_i |i⟩) |0⟩_B |0⟩_A |0⟩_C |0⟩_flag` before the circuit. -/
noncomputable def psiStart (d n m : ℕ) : EuclideanSpace ℂ (InvReg d n m) :=
  (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) •
    ∑ i : Fin d, ket (i, (0 : Fin (2 ^ n)), (0 : Fin (2 ^ (m + n))), (0 : Fin (2 ^ (m + n))), false)

/-- Step (1) unitary: applies `U_o`, `H^{\otimes m}` on Reg. A, and loads `|2^m β_i⟩` on Reg. C. -/
noncomputable def step1Unitary {d n : ℕ} (m : ℕ)
    (α β : Fin d → ℕ) (hα : ∀ i, α i < 2 ^ n) (hβ : ∀ i, β i < 2 ^ n) :
    EuclideanSpace ℂ (InvReg d n m) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (InvReg d n m) :=
  (oracleRegIB m α hα).trans ((hadamardRegA d n m).trans (loadNumUnitary m β hβ))

/-- Step (1) state `|ψ_initi⟩` (Eq. (3)). -/
noncomputable def psiIniti {d n : ℕ} (m : ℕ)
    (α β : Fin d → ℕ) (hα : ∀ i, α i < 2 ^ n) (hβ : ∀ i, β i < 2 ^ n) :
    EuclideanSpace ℂ (InvReg d n m) :=
  step1Unitary m α β hα hβ (psiStart d n m)

/-- Eq. (3): closed-form expansion of `|ψ_initi⟩`. -/
theorem psiIniti_eq {d n : ℕ} (m : ℕ)
    (α β : Fin d → ℕ) (hα : ∀ i, α i < 2 ^ n) (hβ : ∀ i, β i < 2 ^ n) :
    psiIniti m α β hα hβ =
      ((((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt ((2 ^ m : ℕ) : ℝ))⁻¹ : ℝ) : ℂ)) •
        ∑ i : Fin d, ∑ j : Fin (2 ^ m),
          ket (i, ⟨α i, hα i⟩, embedLow m n j, scaledNumFin m n (hβ i), false) := by
  rw [psiIniti, step1Unitary, psiStart, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.trans_apply, map_smul, map_smul, map_smul, map_sum, map_sum, map_sum]
  have hterm : ∀ i : Fin d,
      loadNumUnitary m β hβ
        (hadamardRegA d n m
          (oracleRegIB m α hα (ket (i, (0 : Fin (2 ^ n)), 0, 0, false)))) =
      (((Real.sqrt ((2 ^ m : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) •
        ∑ j : Fin (2 ^ m),
          ket (i, ⟨α i, hα i⟩, embedLow m n j, scaledNumFin m n (hβ i), false) := by
    intro i
    rw [oracleRegIB_ket_zero, hadamardRegA_ket_zero, map_smul, map_sum]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [loadNumUnitary, permUnitary_ket]
    simp [scaledNumFin]
  simp_rw [hterm, ← smul_sum, smul_smul]

/-- Step (2) state `|ψ_multi⟩ = Mult |ψ_initi⟩` (Eq. (4)). -/
noncomputable def psiMulti {d n : ℕ} (m : ℕ)
    (α β : Fin d → ℕ) (hα : ∀ i, α i < 2 ^ n) (hβ : ∀ i, β i < 2 ^ n) :
    EuclideanSpace ℂ (InvReg d n m) :=
  multUnitary d n m (psiIniti m α β hα hβ)

/-- Eq. (4): closed-form expansion of `|ψ_multi⟩` with `|α_i · j⟩_A` in Reg. A. -/
theorem psiMulti_eq {d n : ℕ} (m : ℕ)
    (α β : Fin d → ℕ) (hα_pos : ∀ i, 0 < α i) (hα : ∀ i, α i < 2 ^ n) (hβ : ∀ i, β i < 2 ^ n) :
    psiMulti m α β hα hβ =
      ((((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt ((2 ^ m : ℕ) : ℝ))⁻¹ : ℝ) : ℂ)) •
        ∑ i : Fin d, ∑ j : Fin (2 ^ m),
          ket (i, ⟨α i, hα i⟩, mulProdFin m n ⟨α i, hα i⟩ j, scaledNumFin m n (hβ i), false) := by
  rw [psiMulti, psiIniti_eq, map_smul, map_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [multUnitary_ket, multPerm_embedLow_eq m n (hα_pos i) j]

/-- Step (3) state `|ψ_comp⟩ = Comp |ψ_multi⟩` (Eq. (5)). -/
noncomputable def psiComp {d n : ℕ} (m : ℕ)
    (α β : Fin d → ℕ) (hα : ∀ i, α i < 2 ^ n) (hβ : ∀ i, β i < 2 ^ n) :
    EuclideanSpace ℂ (InvReg d n m) :=
  compUnitary d n m (psiMulti m α β hα hβ)

/-- Eq. (5): closed-form expansion of `|ψ_comp⟩`, splitting into the `α_i · j < 2^m β_i`
(`|0⟩_flag`) and `α_i · j ≥ 2^m β_i` (`|1⟩_flag`) branches. -/
theorem psiComp_eq {d n : ℕ} (m : ℕ)
    (α β : Fin d → ℕ) (hα_pos : ∀ i, 0 < α i) (hα : ∀ i, α i < 2 ^ n) (hβ : ∀ i, β i < 2 ^ n) :
    psiComp m α β hα hβ =
      ((((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt ((2 ^ m : ℕ) : ℝ))⁻¹ : ℝ) : ℂ)) •
        ∑ i : Fin d,
          ((∑ j ∈ univ.filter (fun j : Fin (2 ^ m) => α i * j.val < 2 ^ m * β i),
              ket (i, ⟨α i, hα i⟩, mulProdFin m n ⟨α i, hα i⟩ j,
                scaledNumFin m n (hβ i), false)) +
           (∑ j ∈ univ.filter (fun j : Fin (2 ^ m) => ¬(α i * j.val < 2 ^ m * β i)),
              ket (i, ⟨α i, hα i⟩, mulProdFin m n ⟨α i, hα i⟩ j,
                scaledNumFin m n (hβ i), true))) := by
  rw [psiComp, psiMulti_eq m α β hα_pos hα hβ, map_smul, map_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [map_sum, ← sum_filter_add_sum_filter_not univ
    (fun j : Fin (2 ^ m) => α i * j.val < 2 ^ m * β i)]
  congr 1
  · refine sum_congr rfl fun j hj => ?_
    have hlt : α i * j.val < 2 ^ m * β i := (mem_filter.mp hj).2
    rw [compUnitary_ket_false]
    have hdec : decide ((scaledNumFin m n (hβ i)).val ≤
        (mulProdFin m n ⟨α i, hα i⟩ j).val) = false := by
      dsimp only [scaledNumFin, mulProdFin]
      exact decide_eq_false (not_le.mpr hlt)
    rw [hdec]
  · refine sum_congr rfl fun j hj => ?_
    have hge : 2 ^ m * β i ≤ α i * j.val := not_lt.mp (mem_filter.mp hj).2
    rw [compUnitary_ket_false]
    have hdec : decide ((scaledNumFin m n (hβ i)).val ≤
        (mulProdFin m n ⟨α i, hα i⟩ j).val) = true := by
      dsimp only [scaledNumFin, mulProdFin]
      exact decide_eq_true hge
    rw [hdec]

/-- Un-computation amplitude analysis (Section II, p. 3): before `Mult†` and `H^{\otimes m}`, the
probability of measuring `(i, |0⟩_flag)` in `|ψ_comp⟩` is `(1/d) * (K_i / 2^m)`, so the branch
amplitude for index `i` is `√(K_i / 2^m)` (i.e. `√(C / α_i)` rather than `C / α_i`). -/
theorem psiComp_flagZero_prob_at_index {d n : ℕ} (m : ℕ)
    (α β : Fin d → ℕ) (hα_pos : ∀ i, 0 < α i) (hα : ∀ i, α i < 2 ^ n)
    (hβ_le : ∀ i, β i ≤ α i) (hβ : ∀ i, β i < 2 ^ n) (i : Fin d) :
    measureProb (psiComp m α β hα hβ)
      (univ.filter (fun p : InvReg d n m => p.1 = i ∧ p.2.2.2.2 = false)) =
      (d : ℝ)⁻¹ * ((thresholdCount m (β i) (α i) : ℝ) / (2 ^ m : ℝ)) := by
  have hd : 0 < d := Fin.pos i
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hpow : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
  let S_i := univ.filter (fun j : Fin (2 ^ m) => α i * j.val < 2 ^ m * β i)
  let c : ℂ := (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt ((2 ^ m : ℕ) : ℝ))⁻¹ : ℝ) : ℂ)
  have hcomp_eval : ∀ p : InvReg d n m, p.1 = i → p.2.2.2.2 = false →
      (psiComp m α β hα hβ).ofLp p =
        if ∃ j ∈ S_i, p = (i, ⟨α i, hα i⟩, mulProdFin m n ⟨α i, hα i⟩ j,
          scaledNumFin m n (hβ i), false)
        then c else 0 := by
    intro p hp1 hp2
    rw [psiComp_eq m α β hα_pos hα hβ]
    simp only [PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.add_apply, smul_eq_mul]
    have hsum_i : ∑ i' : Fin d,
        ((∑ j ∈ univ.filter (fun j : Fin (2 ^ m) => α i' * j.val < 2 ^ m * β i'),
            (ket (i', ⟨α i', hα i'⟩, mulProdFin m n ⟨α i', hα i'⟩ j,
              scaledNumFin m n (hβ i'), false)).ofLp p) +
         (∑ j ∈ univ.filter (fun j : Fin (2 ^ m) => ¬(α i' * j.val < 2 ^ m * β i')),
            (ket (i', ⟨α i', hα i'⟩, mulProdFin m n ⟨α i', hα i'⟩ j,
              scaledNumFin m n (hβ i'), true)).ofLp p)) =
        ∑ j ∈ S_i, (ket (i, ⟨α i, hα i⟩, mulProdFin m n ⟨α i, hα i⟩ j,
          scaledNumFin m n (hβ i), false)).ofLp p := by
      rw [sum_eq_single i]
      · have htrue0 : ∑ j ∈ univ.filter (fun j : Fin (2 ^ m) => ¬(α i * j.val < 2 ^ m * β i)),
            (ket (i, ⟨α i, hα i⟩, mulProdFin m n ⟨α i, hα i⟩ j,
              scaledNumFin m n (hβ i), true)).ofLp p = 0 := by
          refine sum_eq_zero fun j _ => ?_
          rw [ket_apply, ite_eq_right]
          intro h
          have : p.2.2.2.2 = true := congrArg (fun q : InvReg d n m => q.2.2.2.2) h
          rw [hp2] at this
          exact Bool.false_ne_true this
        rw [htrue0, add_zero]
      · intro i' _ hi'
        have h1 : ∀ j, (ket (i', ⟨α i', hα i'⟩, mulProdFin m n ⟨α i', hα i'⟩ j,
            scaledNumFin m n (hβ i'), false)).ofLp p = 0 := fun j => by
          rw [ket_apply, ite_eq_right]
          intro h
          exact hi' ((congrArg Prod.fst h).symm.trans hp1)
        have h2 : ∀ j, (ket (i', ⟨α i', hα i'⟩, mulProdFin m n ⟨α i', hα i'⟩ j,
            scaledNumFin m n (hβ i'), true)).ofLp p = 0 := fun j => by
          rw [ket_apply, ite_eq_right]
          intro h
          exact hi' ((congrArg Prod.fst h).symm.trans hp1)
        rw [sum_eq_zero (fun j _ => h1 j), sum_eq_zero (fun j _ => h2 j), add_zero]
      · intro hi
        exact absurd (mem_univ i) hi
    rw [hsum_i]
    split_ifs with hex
    · obtain ⟨j₀, hj₀, rfl⟩ := hex
      rw [sum_eq_single j₀]
      · simp [ket_apply, c]
      · intro j _ hjj₀
        rw [ket_apply, ite_eq_right]
        intro h
        have hm : α i * j₀.val = α i * j.val := by
          have := congrArg (fun q : InvReg d n m => q.2.2.1.val) h
          simpa [mulProdFin] using this
        exact hjj₀ (Fin.ext (Nat.eq_of_mul_eq_mul_left (hα_pos i) hm).symm)
      · intro hnot
        exact absurd hj₀ hnot
    · have hzero : ∑ j ∈ S_i, (ket (i, ⟨α i, hα i⟩, mulProdFin m n ⟨α i, hα i⟩ j,
          scaledNumFin m n (hβ i), false)).ofLp p = 0 := by
        refine sum_eq_zero fun j hj => ?_
        rw [ket_apply, ite_eq_right]
        intro h
        exact hex ⟨j, hj, h⟩
      rw [hzero, mul_zero]
  let emb : Fin (2 ^ m) → InvReg d n m := fun j =>
    (i, ⟨α i, hα i⟩, mulProdFin m n ⟨α i, hα i⟩ j, scaledNumFin m n (hβ i), false)
  have hemb_inj : Function.Injective emb := by
    intro j₁ j₂ h
    have hm : α i * j₁.val = α i * j₂.val := by
      have := congrArg (fun q : InvReg d n m => q.2.2.1.val) h
      simpa [emb, mulProdFin] using this
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left (hα_pos i) hm)
  rw [measureProb]
  have hsub : S_i.image emb ⊆
      univ.filter (fun p : InvReg d n m => p.1 = i ∧ p.2.2.2.2 = false) := by
    intro p hp
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
    simp [emb]
  rw [← sum_subset hsub]
  · rw [sum_image (fun a _ b _ h => hemb_inj h)]
    have hval : ∀ j ∈ S_i, ‖(psiComp m α β hα hβ).ofLp (emb j)‖ ^ 2 =
        (d : ℝ)⁻¹ * (2 ^ m : ℝ)⁻¹ := by
      intro j hj
      rw [hcomp_eval (emb j) rfl rfl, ite_eq_left ⟨j, hj, rfl⟩]
      simp only [c, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow,
        Real.sq_sqrt (le_of_lt hd'), Nat.cast_pow, Nat.cast_ofNat, Real.sq_sqrt (le_of_lt hpow)]
    rw [sum_congr rfl hval, sum_const, nsmul_eq_mul, card_lt_scaled m (hα_pos i) (hβ_le i)]
    ring
  · intro p hp hnot
    have hp' := (mem_filter.mp hp).2
    rw [hcomp_eval p hp'.1 hp'.2, ite_eq_right]
    · simp
    · rintro ⟨j, hj, rfl⟩
      exact hnot (Finset.mem_image.mpr ⟨j, hj, rfl⟩)

/-- Full Step (1)–(4) unitary circuit `U_alg` of Fig. 1 (before measurement and `U_o⁻¹`):
`Step1 → Mult → Comp → Mult† → UnloadC → H^{\otimes m}_A`. -/
noncomputable def fullCircuitUnitary {d n : ℕ} (m : ℕ)
    (α β : Fin d → ℕ) (hα : ∀ i, α i < 2 ^ n) (hβ : ∀ i, β i < 2 ^ n) :
    EuclideanSpace ℂ (InvReg d n m) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (InvReg d n m) :=
  (step1Unitary m α β hα hβ).trans
    ((multUnitary d n m).trans
      ((compUnitary d n m).trans
        ((multUnitary d n m).symm.trans
          ((loadNumUnitary m β hβ).symm.trans (hadamardRegA d n m)))))

/-- Step (4) state `|ψ_undo⟩` (Eq. (6)) obtained after `Mult†`, resetting Reg. C, and applying
`H^{\otimes m}` on Reg. A. -/
noncomputable def psiUndo {d n : ℕ} (m : ℕ)
    (α β : Fin d → ℕ) (hα : ∀ i, α i < 2 ^ n) (hβ : ∀ i, β i < 2 ^ n) :
    EuclideanSpace ℂ (InvReg d n m) :=
  fullCircuitUnitary m α β hα hβ (psiStart d n m)

/-- `|ψ_undo⟩` is a unit vector whenever `0 < d`. -/
theorem norm_psiUndo {d n : ℕ} (m : ℕ) (hd : 0 < d)
    (α β : Fin d → ℕ) (hα : ∀ i, α i < 2 ^ n) (hβ : ∀ i, β i < 2 ^ n) :
    ‖psiUndo m α β hα hβ‖ = 1 := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [psiUndo, LinearIsometryEquiv.norm_map]
  have hsq : ‖psiStart d n m‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    let emb : Fin d → InvReg d n m := fun i => (i, 0, 0, 0, false)
    have hsub : univ.image emb ⊆ univ := subset_univ _
    rw [← sum_subset hsub]
    · rw [sum_image (fun x _ y _ h => congrArg Prod.fst h)]
      have hval : ∀ i : Fin d, ‖(psiStart d n m).ofLp (emb i)‖ ^ 2 = (d : ℝ)⁻¹ := by
        intro i
        simp only [psiStart, emb, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, ket_apply,
          smul_eq_mul]
        rw [sum_eq_single i]
        · simp [inv_pow, Real.sq_sqrt (le_of_lt hd')]
        · intro i' _ hi'
          rw [ite_eq_right]
          intro h
          exact hi' (congrArg Prod.fst h).symm
        · intro hi
          exact absurd (mem_univ i) hi
      simp_rw [hval, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_inv_cancel₀ (ne_of_gt hd')
    · intro p _ hnot
      have hzero : (psiStart d n m).ofLp p = 0 := by
        simp only [psiStart, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul]
        have : ∑ i : Fin d, (ket (i, (0 : Fin (2 ^ n)), (0 : Fin (2 ^ (m + n))),
            (0 : Fin (2 ^ (m + n))), false)).ofLp p = 0 := by
          refine sum_eq_zero fun i _ => ?_
          rw [ket_apply, ite_eq_right]
          intro h
          exact hnot (Finset.mem_image.mpr ⟨i, mem_univ i, h.symm⟩)
        rw [this, mul_zero]
      simp [hzero]
  nlinarith [norm_nonneg (psiStart d n m)]

private theorem psiBeforeHadamard_eq {d n : ℕ} (m : ℕ)
    (α β : Fin d → ℕ) (hα_pos : ∀ i, 0 < α i) (hα : ∀ i, α i < 2 ^ n) (hβ : ∀ i, β i < 2 ^ n) :
    (loadNumUnitary m β hβ).symm ((multUnitary d n m).symm (psiComp m α β hα hβ)) =
      ((((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt ((2 ^ m : ℕ) : ℝ))⁻¹ : ℝ) : ℂ)) •
        ∑ i : Fin d,
          ((∑ j ∈ univ.filter (fun j : Fin (2 ^ m) => α i * j.val < 2 ^ m * β i),
              ket (i, ⟨α i, hα i⟩, embedLow m n j, (0 : Fin (2 ^ (m + n))), false)) +
           (∑ j ∈ univ.filter (fun j : Fin (2 ^ m) => ¬(α i * j.val < 2 ^ m * β i)),
              ket (i, ⟨α i, hα i⟩, embedLow m n j, (0 : Fin (2 ^ (m + n))), true))) := by
  rw [psiComp_eq m α β hα_pos hα hβ, map_smul, map_smul, map_sum, map_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [map_add, map_add, map_sum, map_sum, map_sum, map_sum]
  congr 1
  · refine sum_congr rfl fun j _ => ?_
    rw [multUnitary_symm_ket, multPerm_symm_mulProdFin m n (hα_pos i) j, loadNumUnitary,
      permUnitary_symm, permUnitary_ket]
    simp [scaledNumFin]
  · refine sum_congr rfl fun j _ => ?_
    rw [multUnitary_symm_ket, multPerm_symm_mulProdFin m n (hα_pos i) j, loadNumUnitary,
      permUnitary_symm, permUnitary_ket]
    simp [scaledNumFin]

/-- Exact amplitude of `|i, b, 0_A, 0_C, 0_flag⟩` in `|ψ_undo⟩` (Eq. (6)): equals
`d^{-1/2} * (K_i / 2^m)` when `b = α_i` and `0` otherwise. -/
theorem psiUndo_good_amplitude {d n : ℕ} (m : ℕ)
    (α β : Fin d → ℕ) (hα_pos : ∀ i, 0 < α i) (hα : ∀ i, α i < 2 ^ n)
    (hβ_le : ∀ i, β i ≤ α i) (hβ : ∀ i, β i < 2 ^ n)
    (i : Fin d) (b : Fin (2 ^ n)) :
    (psiUndo m α β hα hβ).ofLp (i, b, (0 : Fin (2 ^ (m + n))), (0 : Fin (2 ^ (m + n))), false) =
      if b = ⟨α i, hα i⟩ then
        ((((Real.sqrt (d : ℝ))⁻¹ * ((thresholdCount m (β i) (α i) : ℝ) / (2 ^ m : ℝ))) : ℝ) : ℂ)
      else 0 := by
  change (hadamardRegA d n m
    ((loadNumUnitary m β hβ).symm ((multUnitary d n m).symm (psiComp m α β hα hβ)))).ofLp
      (i, b, 0, 0, false) = _
  rw [hadamardRegA_apply_zero, psiBeforeHadamard_eq m α β hα_pos hα hβ]
  simp only [PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.add_apply, smul_eq_mul]
  have hinner : ∀ j : Fin (2 ^ m),
      ∑ i' : Fin d,
        ((∑ j' ∈ univ.filter (fun j' : Fin (2 ^ m) => α i' * j'.val < 2 ^ m * β i'),
            (ket (i', ⟨α i', hα i'⟩, embedLow m n j', (0 : Fin (2 ^ (m + n))), false)).ofLp
              (i, b, embedLow m n j, 0, false)) +
         (∑ j' ∈ univ.filter (fun j' : Fin (2 ^ m) => ¬(α i' * j'.val < 2 ^ m * β i')),
            (ket (i', ⟨α i', hα i'⟩, embedLow m n j', (0 : Fin (2 ^ (m + n))), true)).ofLp
              (i, b, embedLow m n j, 0, false))) =
      if b = ⟨α i, hα i⟩ ∧ α i * j.val < 2 ^ m * β i then 1 else 0 := by
    intro j
    rw [sum_eq_single i]
    · have htrue0 : ∑ j' ∈ univ.filter (fun j' : Fin (2 ^ m) => ¬(α i * j'.val < 2 ^ m * β i)),
          (ket (i, ⟨α i, hα i⟩, embedLow m n j', (0 : Fin (2 ^ (m + n))), true)).ofLp
            (i, b, embedLow m n j, 0, false) = 0 := by
        refine sum_eq_zero fun j' _ => ?_
        rw [ket_apply, ite_eq_right]
        intro h
        exact Bool.false_ne_true (congrArg (fun q : InvReg d n m => q.2.2.2.2) h)
      rw [htrue0, add_zero]
      by_cases hb : b = ⟨α i, hα i⟩
      · subst hb
        by_cases hlt : α i * j.val < 2 ^ m * β i
        · rw [ite_eq_left ⟨rfl, hlt⟩, sum_eq_single j]
          · simp [ket_apply]
          · intro j' _ hjj'
            rw [ket_apply, ite_eq_right]
            intro h
            have : embedLow m n j = embedLow m n j' :=
              congrArg (fun q : InvReg d n m => q.2.2.1) h
            exact hjj' (Fin.ext (by simpa [embedLow_val] using congrArg Fin.val this.symm))
          · intro hnot
            exact absurd (mem_filter.mpr ⟨mem_univ j, hlt⟩) hnot
        · rw [ite_eq_right (fun h => hlt h.2)]
          refine sum_eq_zero fun j' hj' => ?_
          rw [ket_apply, ite_eq_right]
          intro h
          have heq : j = j' := Fin.ext (by
            simpa [embedLow_val] using congrArg (fun q : InvReg d n m => q.2.2.1.val) h)
          subst heq
          exact hlt (mem_filter.mp hj').2
      · rw [ite_eq_right (fun h => hb h.1)]
        refine sum_eq_zero fun j' _ => ?_
        rw [ket_apply, ite_eq_right]
        intro h
        exact hb (congrArg (fun q : InvReg d n m => q.2.1) h)
    · intro i' _ hi'
      have h1 : ∀ j', (ket (i', ⟨α i', hα i'⟩, embedLow m n j', (0 : Fin (2 ^ (m + n))),
          false)).ofLp (i, b, embedLow m n j, 0, false) = 0 := fun j' => by
        rw [ket_apply, ite_eq_right]
        intro h
        exact hi' (congrArg Prod.fst h).symm
      have h2 : ∀ j', (ket (i', ⟨α i', hα i'⟩, embedLow m n j', (0 : Fin (2 ^ (m + n))),
          true)).ofLp (i, b, embedLow m n j, 0, false) = 0 := fun j' => by
        rw [ket_apply, ite_eq_right]
        intro h
        exact hi' (congrArg Prod.fst h).symm
      rw [sum_eq_zero (fun j' _ => h1 j'), sum_eq_zero (fun j' _ => h2 j'), add_zero]
    · intro hi
      exact absurd (mem_univ i) hi
  simp_rw [hinner, ← mul_sum]
  by_cases hb : b = ⟨α i, hα i⟩
  · subst hb
    rw [ite_eq_left rfl]
    have hsum : (∑ j : Fin (2 ^ m),
        (if (⟨α i, hα i⟩ : Fin (2 ^ n)) = ⟨α i, hα i⟩ ∧ α i * j.val < 2 ^ m * β i
          then (1 : ℂ) else 0)) =
        (thresholdCount m (β i) (α i) : ℂ) := by
      simp only [true_and, sum_boole]
      rw [card_lt_scaled m (hα_pos i) (hβ_le i)]
    rw [hsum]
    have hsq : (((Real.sqrt ((2 ^ m : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) *
        (((Real.sqrt ((2 ^ m : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) = (((2 ^ m : ℝ)⁻¹ : ℝ) : ℂ) := by
      norm_cast
      rw [← mul_inv, Real.mul_self_sqrt (by positivity), Nat.cast_pow, Nat.cast_ofNat]
    have hmul : (((Real.sqrt ((2 ^ m : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) *
        ((((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) *
          (((Real.sqrt ((2 ^ m : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) *
          (thresholdCount m (β i) (α i) : ℂ)) =
        (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) *
          ((((Real.sqrt ((2 ^ m : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) *
            (((Real.sqrt ((2 ^ m : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) *
            (thresholdCount m (β i) (α i) : ℂ)) := by ring
    rw [hmul, hsq]
    push_cast
    ring
  · rw [ite_eq_right hb]
    have hzero : ∑ j : Fin (2 ^ m),
        (if b = ⟨α i, hα i⟩ ∧ α i * j.val < 2 ^ m * β i then (1 : ℂ) else 0) = 0 :=
      sum_eq_zero fun j _ => ite_eq_right fun h => hb h.1
    rw [hzero, mul_zero, mul_zero]

/-- Eq. (6) decomposition: `|ψ_undo⟩ = |ψ_good_unnorm⟩ + |ω⟩` where `|ω⟩` is strictly orthogonal
to the `|0⟩_A |0⟩_C |0⟩_flag` subspace. -/
theorem psiUndo_orthogonal_decomp {d n : ℕ} (m : ℕ)
    (α β : Fin d → ℕ) (hα_pos : ∀ i, 0 < α i) (hα : ∀ i, α i < 2 ^ n)
    (hβ_le : ∀ i, β i ≤ α i) (hβ : ∀ i, β i < 2 ^ n) :
    ∃ ω : EuclideanSpace ℂ (InvReg d n m),
      psiUndo m α β hα hβ =
        ((((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) •
          ∑ i : Fin d,
            (((thresholdCount m (β i) (α i) : ℝ) / (2 ^ m : ℝ)) : ℂ) •
              ket (i, ⟨α i, hα i⟩, (0 : Fin (2 ^ (m + n))), (0 : Fin (2 ^ (m + n))), false)) + ω ∧
      (∀ i b, ω.ofLp (i, b, (0 : Fin (2 ^ (m + n))), (0 : Fin (2 ^ (m + n))), false) = 0) := by
  let good : EuclideanSpace ℂ (InvReg d n m) :=
    (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) •
      ∑ i : Fin d,
        (((thresholdCount m (β i) (α i) : ℝ) / (2 ^ m : ℝ)) : ℂ) •
          ket (i, ⟨α i, hα i⟩, (0 : Fin (2 ^ (m + n))), (0 : Fin (2 ^ (m + n))), false)
  refine ⟨psiUndo m α β hα hβ - good, (add_sub_cancel good _).symm, fun i b => ?_⟩
  rw [PiLp.sub_apply, psiUndo_good_amplitude m α β hα_pos hα hβ_le hβ i b]
  have hgood : good.ofLp (i, b, (0 : Fin (2 ^ (m + n))), (0 : Fin (2 ^ (m + n))), false) =
      if b = ⟨α i, hα i⟩ then
        ((((Real.sqrt (d : ℝ))⁻¹ * ((thresholdCount m (β i) (α i) : ℝ) / (2 ^ m : ℝ))) : ℝ) : ℂ)
      else 0 := by
    simp only [good, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul]
    rw [sum_eq_single i]
    · by_cases hb : b = ⟨α i, hα i⟩
      · subst hb
        simp [ket_apply, Complex.ofReal_mul]
      · simp [ket_apply, hb]
    · intro i' _ hi'
      rw [ket_apply, ite_eq_right]
      · simp
      · intro h
        exact hi' (congrArg Prod.fst h).symm
    · intro hi
      exact absurd (mem_univ i) hi
  rw [hgood, sub_self]

end Papers.arxiv_2112_05937
