module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hammam Qassim, Hakop Pashayan, David
   Gosset, "Improved upper bounds on the stabilizer rank of magic states", arXiv:2106.07740,
   https://arxiv.org/abs/2106.07740, DOI: https://doi.org/10.22331/q-2021-12-20-606. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_07740.StabilizerCanonical

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Stabilizer Rank Algebraic API and Pauli Spectrum Invariance

This module develops:

* Complete algebraic API for `stabilizerRank`: finiteness, positivity, rank-1 characterization,
  scaling/Clifford/reindex invariance, sub-additivity, sub-multiplicativity under tensor product
  and tensor power, monotonicity in tensor-power exponent, Pauli projection and partial
  contraction monotonicity, and the 4-Pauli single-qubit operator bound.
* Clifford invariance of `absPauliSpectrum` and the `{0, 1}` Pauli expectation dichotomy for
  stabilizer states.
-/

public section

noncomputable section

open Complex Finset InformationTheory.Coding Matrix Submodule
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2106_07740

private lemma zmod2_cases_r (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide
private lemma zmod4_cases_r (a : ZMod 4) : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by revert a; decide
private lemma zmod2_add_self_r (a : ZMod 2) : a + a = 0 := by revert a; decide

private lemma fun_zmod2_add_self_r {α : Type*} (x : α → ZMod 2) : x + x = 0 :=
  funext fun q ↦ zmod2_add_self_r (x q)

private lemma I_pow_mod_four_r (n : ℕ) : (Complex.I : ℂ) ^ n = Complex.I ^ (n % 4) := by
  conv_lhs => rw [← Nat.div_add_mod n 4]
  rw [pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]

private lemma I_pow_zmod4_add_r (a b : ZMod 4) :
    (Complex.I : ℂ) ^ (a + b).val = Complex.I ^ a.val * Complex.I ^ b.val := by
  rw [← pow_add, I_pow_mod_four_r (a + b).val, I_pow_mod_four_r (a.val + b.val)]
  congr 1; revert a b; decide

/-! ### 1. Stabilizer rank API -/

section StabilizerRankAPI

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Every `ι`-qubit state has stabilizer rank at most `2 ^ |ι|` (computational basis expansion). -/
theorem stabilizerRank_le_card_pow (ψ : QubitHilbert ι) :
    stabilizerRank ψ ≤ 2 ^ Fintype.card ι := by
  let e' : (ι → ZMod 2) ≃ Fin (2 ^ Fintype.card ι) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_fun, ZMod.card])
  refine stabilizerRank_le_of_decomp (fun i ↦ ket (e'.symm i)) (fun i ↦ ψ.ofLp (e'.symm i))
    (fun _ ↦ isStabilizerState_ket _) ?_
  conv_lhs => rw [ket_expansion ψ]
  exact Fintype.sum_equiv e' (fun x ↦ ψ.ofLp x • ket x)
    (fun i ↦ ψ.ofLp (e'.symm i) • ket (e'.symm i)) fun x ↦ by simp

/-- Every `ι`-qubit state admits an optimal stabilizer decomposition of length `stabilizerRank ψ`.
-/
theorem exists_decomp_of_stabilizerRank (ψ : QubitHilbert ι) :
    ∃ (Φ : Fin (stabilizerRank ψ) → QubitHilbert ι) (c : Fin (stabilizerRank ψ) → ℂ),
      (∀ i, IsStabilizerState (Φ i)) ∧ ψ = ∑ i, c i • Φ i := by
  have hne : {k : ℕ | ∃ (Φ : Fin k → QubitHilbert ι) (c : Fin k → ℂ),
      (∀ i, IsStabilizerState (Φ i)) ∧ ψ = ∑ i, c i • Φ i}.Nonempty := by
    let e' : (ι → ZMod 2) ≃ Fin (2 ^ Fintype.card ι) :=
      Fintype.equivFinOfCardEq (by rw [Fintype.card_fun, ZMod.card])
    refine ⟨2 ^ Fintype.card ι, fun i ↦ ket (e'.symm i), fun i ↦ ψ.ofLp (e'.symm i),
      fun _ ↦ isStabilizerState_ket _, ?_⟩
    conv_lhs => rw [ket_expansion ψ]
    exact Fintype.sum_equiv e' (fun x ↦ ψ.ofLp x • ket x)
      (fun i ↦ ψ.ofLp (e'.symm i) • ket (e'.symm i)) fun x ↦ by simp
  rw [stabilizerRank_eq_sInf]
  exact Nat.sInf_mem hne

/-- `stabilizerRank ψ = 0 ↔ ψ = 0`. -/
theorem stabilizerRank_eq_zero_iff (ψ : QubitHilbert ι) :
    stabilizerRank ψ = 0 ↔ ψ = 0 := by
  constructor
  · intro h0
    obtain ⟨Φ, c, _, hψ⟩ := exists_decomp_of_stabilizerRank ψ
    rw [hψ]
    exact Finset.sum_eq_zero fun i _ ↦ (h0 ▸ i).elim0
  · intro h0; rw [h0, stabilizerRank_zero]

/-- Every nonzero state has strictly positive stabilizer rank (`1 ≤ χ(ψ)`). -/
theorem stabilizerRank_pos_of_ne_zero {ψ : QubitHilbert ι} (hψ : ψ ≠ 0) :
    0 < stabilizerRank ψ :=
  Nat.pos_of_ne_zero (mt (stabilizerRank_eq_zero_iff ψ).mp hψ)

/-- Every stabilizer state has stabilizer rank `1`. -/
theorem stabilizerRank_eq_one_of_isStabilizerState {ψ : QubitHilbert ι}
    (hψ : IsStabilizerState ψ) :
    stabilizerRank ψ = 1 := by
  have hle : stabilizerRank ψ ≤ 1 :=
    stabilizerRank_le_of_decomp (fun _ ↦ ψ) (fun _ ↦ 1) (fun _ ↦ hψ) (by simp)
  have hpos : 0 < stabilizerRank ψ := stabilizerRank_pos_of_ne_zero hψ.ne_zero
  omega

/-- A unit vector has stabilizer rank `1` if and only if it is a stabilizer state. -/
theorem stabilizerRank_eq_one_iff_of_norm_eq_one {ψ : QubitHilbert ι} (hn : ‖ψ‖ = 1) :
    stabilizerRank ψ = 1 ↔ IsStabilizerState ψ := by
  constructor
  · intro h1
    obtain ⟨Φ, c, hΦ, hψ⟩ := exists_decomp_of_stabilizerRank ψ
    let i0 : Fin (stabilizerRank ψ) := ⟨0, by omega⟩
    have hψ1 : ψ = c i0 • Φ i0 := by
      rw [hψ, Finset.sum_eq_single i0]
      · intro j _ hj; exact (hj (Fin.ext (by omega))).elim
      · intro h; exact (h (mem_univ _)).elim
    have hc : ‖c i0‖ = 1 := by
      have h := congrArg norm hψ1
      rw [hn, norm_smul, (hΦ i0).norm_eq_one, mul_one] at h
      exact h.symm
    have hst : IsStabilizerState (c i0 • Φ i0) := by
      rcases isStabilizerState_iff.mp (hΦ i0) with ⟨h0n, C, hC0, hmem⟩
      exact isStabilizerState_iff.mpr
        ⟨by rw [norm_smul, hc, h0n, mul_one], C, hC0, C.codeSubspace.smul_mem (c i0) hmem⟩
    exact hψ1 ▸ hst
  · exact stabilizerRank_eq_one_of_isStabilizerState

/-- Scaling cannot increase stabilizer rank. -/
theorem stabilizerRank_smul_le (c : ℂ) (ψ : QubitHilbert ι) :
    stabilizerRank (c • ψ) ≤ stabilizerRank ψ := by
  obtain ⟨Φ, a, hΦ, hψ⟩ := exists_decomp_of_stabilizerRank ψ
  refine stabilizerRank_le_of_decomp Φ (fun i ↦ c * a i) hΦ ?_
  conv_lhs => rw [hψ]
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul]

/-- Nonzero scaling preserves stabilizer rank. -/
theorem stabilizerRank_smul {c : ℂ} (hc : c ≠ 0) (ψ : QubitHilbert ι) :
    stabilizerRank (c • ψ) = stabilizerRank ψ := by
  refine le_antisymm (stabilizerRank_smul_le c ψ) ?_
  have h := stabilizerRank_smul_le c⁻¹ (c • ψ)
  rwa [inv_smul_smul₀ hc] at h

/-- Sub-additivity of stabilizer rank: `χ(ψ₁ + ψ₂) ≤ χ(ψ₁) + χ(ψ₂)`. -/
theorem stabilizerRank_add_le (ψ₁ ψ₂ : QubitHilbert ι) :
    stabilizerRank (ψ₁ + ψ₂) ≤ stabilizerRank ψ₁ + stabilizerRank ψ₂ := by
  obtain ⟨Φ₁, c₁, hΦ₁, hψ₁⟩ := exists_decomp_of_stabilizerRank ψ₁
  obtain ⟨Φ₂, c₂, hΦ₂, hψ₂⟩ := exists_decomp_of_stabilizerRank ψ₂
  let e : Fin (stabilizerRank ψ₁ + stabilizerRank ψ₂) ≃
      Fin (stabilizerRank ψ₁) ⊕ Fin (stabilizerRank ψ₂) := finSumFinEquiv.symm
  refine stabilizerRank_le_of_decomp
    (fun i ↦ Sum.elim Φ₁ Φ₂ (e i)) (fun i ↦ Sum.elim c₁ c₂ (e i))
    (fun i ↦ by cases h : e i with | inl a => exact hΦ₁ a | inr b => exact hΦ₂ b) ?_
  conv_lhs => rw [hψ₁, hψ₂]
  symm
  refine (Fintype.sum_equiv e _ (fun s ↦ Sum.elim c₁ c₂ s • Sum.elim Φ₁ Φ₂ s)
    (fun _ ↦ rfl)).trans ?_
  rw [Fintype.sum_sum_type]; rfl

/-- Finite-sum sub-additivity of stabilizer rank. -/
theorem stabilizerRank_sum_le {α : Type*} (s : Finset α) (f : α → QubitHilbert ι) :
    stabilizerRank (∑ a ∈ s, f a) ≤ ∑ a ∈ s, stabilizerRank (f a) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat]
    exact (stabilizerRank_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- Clifford unitaries preserve stabilizer rank. -/
theorem stabilizerRank_clifford {U : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ}
    (hU : IsCliffordUnitary U) (ψ : QubitHilbert ι) :
    stabilizerRank (Matrix.toEuclideanLin U ψ) = stabilizerRank ψ := by
  have hle : ∀ (V : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ), IsCliffordUnitary V →
      ∀ φ : QubitHilbert ι, stabilizerRank (Matrix.toEuclideanLin V φ) ≤ stabilizerRank φ := by
    intro V hV φ
    obtain ⟨Φ, c, hΦ, hφ⟩ := exists_decomp_of_stabilizerRank φ
    refine stabilizerRank_le_of_decomp (fun i ↦ Matrix.toEuclideanLin V (Φ i)) c
      (fun i ↦ isStabilizerState_toEuclideanLin_of_clifford hV (hΦ i)) ?_
    conv_lhs => rw [hφ]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _
  refine le_antisymm (hle U hU ψ) ?_
  have hback := hle Uᴴ (isCliffordUnitary_conjTranspose hU) (Matrix.toEuclideanLin U ψ)
  rw [← toEuclideanLin_mul_apply, ← Matrix.star_eq_conjTranspose,
    Matrix.mem_unitaryGroup_iff'.mp hU.mem_unitaryGroup, toEuclideanLin_one_apply] at hback
  exact hback

private lemma stabilizerRank_reindex_le (e : ι ≃ κ) (ψ : QubitHilbert ι) :
    stabilizerRank (reindexState e ψ) ≤ stabilizerRank ψ := by
  obtain ⟨Φ, c, hΦ, hψ⟩ := exists_decomp_of_stabilizerRank ψ
  refine stabilizerRank_le_of_decomp (fun i ↦ reindexState e (Φ i)) c
    (fun i ↦ isStabilizerState_reindex e (hΦ i)) ?_
  conv_lhs => rw [hψ]
  rw [reindexState_sum]
  exact Finset.sum_congr rfl fun i _ ↦ reindexState_smul e _ _

/-- Qubit reindexing preserves stabilizer rank. -/
theorem stabilizerRank_reindex (e : ι ≃ κ) (ψ : QubitHilbert ι) :
    stabilizerRank (reindexState e ψ) = stabilizerRank ψ := by
  refine le_antisymm (stabilizerRank_reindex_le e ψ) ?_
  have hback := stabilizerRank_reindex_le e.symm (reindexState e ψ)
  rwa [reindexState_symm_apply] at hback

/-- Sub-multiplicativity of stabilizer rank under tensor products: `χ(ψ ⊗ φ) ≤ χ(ψ) * χ(φ)`. -/
theorem stabilizerRank_tensorProd_le (ψ : QubitHilbert ι) (φ : QubitHilbert κ) :
    stabilizerRank (tensorProd ψ φ) ≤ stabilizerRank ψ * stabilizerRank φ := by
  obtain ⟨Φ₁, c₁, hΦ₁, hψ⟩ := exists_decomp_of_stabilizerRank ψ
  obtain ⟨Φ₂, c₂, hΦ₂, hφ⟩ := exists_decomp_of_stabilizerRank φ
  let e : Fin (stabilizerRank ψ * stabilizerRank φ) ≃
      Fin (stabilizerRank ψ) × Fin (stabilizerRank φ) := finProdFinEquiv.symm
  refine stabilizerRank_le_of_decomp
    (fun k ↦ tensorProd (Φ₁ (e k).1) (Φ₂ (e k).2))
    (fun k ↦ c₁ (e k).1 * c₂ (e k).2)
    (fun k ↦ isStabilizerState_tensorProd (hΦ₁ _) (hΦ₂ _)) ?_
  conv_lhs => rw [hψ, hφ]
  rw [tensorProd_sum_left]
  simp_rw [tensorProd_sum_right, tensorProd_smul_left, tensorProd_smul_right, smul_smul]
  symm
  refine (Fintype.sum_equiv e _
    (fun p : Fin (stabilizerRank ψ) × Fin (stabilizerRank φ) ↦
      (c₁ p.1 * c₂ p.2) • tensorProd (Φ₁ p.1) (Φ₂ p.2)) (fun _ ↦ rfl)).trans ?_
  rw [Fintype.sum_prod_type]

/-- Sub-multiplicativity for tensor powers: `χ(ψ^{⊗ (m + n)}) ≤ χ(ψ^{⊗ m}) * χ(ψ^{⊗ n})`. -/
theorem stabilizerRank_tensorPow_add_le (ψ : QubitHilbert (Fin 1)) (m n : ℕ) :
    stabilizerRank (tensorPow ψ (m + n)) ≤
      stabilizerRank (tensorPow ψ m) * stabilizerRank (tensorPow ψ n) := by
  rw [← reindexState_tensorPow_sum ψ m n, stabilizerRank_reindex]
  exact stabilizerRank_tensorProd_le _ _

/-- Sub-multiplicativity for multiples of tensor powers: `χ(ψ^{⊗ (ℓ * m)}) ≤ χ(ψ^{⊗ m}) ^ ℓ`. -/
theorem stabilizerRank_tensorPow_mul_le (ψ : QubitHilbert (Fin 1)) (m : ℕ) :
    ∀ ℓ : ℕ, stabilizerRank (tensorPow ψ (ℓ * m)) ≤ stabilizerRank (tensorPow ψ m) ^ ℓ
  | 0 => by
    simp only [pow_zero]
    have hzero : ∀ k : ℕ, k = 0 → stabilizerRank (tensorPow ψ k) ≤ 1 := by
      rintro _ rfl
      have h0 : tensorPow ψ 0 = ket 0 := by ext x; simp [Subsingleton.elim x 0]
      rw [h0, stabilizerRank_eq_one_of_isStabilizerState (isStabilizerState_ket 0)]
    exact hzero _ (Nat.zero_mul m)
  | ℓ + 1 => by
    rw [Nat.succ_mul, pow_succ]
    exact (stabilizerRank_tensorPow_add_le ψ (ℓ * m) m).trans
      (Nat.mul_le_mul_right _ (stabilizerRank_tensorPow_mul_le ψ m ℓ))

/-- Pauli projections `(1/2)(I + P)` (`P^2 = 1`) do not increase stabilizer rank. -/
theorem stabilizerRank_pauliProj_le {P : PauliOp ι} (hP : P * P = 1) (ψ : QubitHilbert ι) :
    stabilizerRank (pauliProj P ψ) ≤ stabilizerRank ψ := by
  obtain ⟨Φ, c, hΦ, hψ⟩ := exists_decomp_of_stabilizerRank ψ
  have hproj : ∀ i, ∃ (d : ℂ) (Ψ : QubitHilbert ι),
      IsStabilizerState Ψ ∧ pauliProj P (Φ i) = d • Ψ :=
    fun i ↦ exists_smul_isStabilizerState_pauliProj hP (hΦ i)
  choose d Ψ hΨ hproj_eq using hproj
  refine stabilizerRank_le_of_decomp Ψ (fun i ↦ c i * d i) hΨ ?_
  conv_lhs => rw [hψ]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, hproj_eq i, smul_smul]

/-- Partial contraction against a stabilizer bra does not increase stabilizer rank. -/
theorem stabilizerRank_contractLeft_le_of_isStabilizerState
    {φ : QubitHilbert ι} (hφ : IsStabilizerState φ) (ψ : QubitHilbert (ι ⊕ κ)) :
    stabilizerRank (contractLeft φ ψ) ≤ stabilizerRank ψ := by
  obtain ⟨Φ, c, hΦ, hψ⟩ := exists_decomp_of_stabilizerRank ψ
  have hctr : ∀ i, ∃ (d : ℂ) (Ψ : QubitHilbert κ),
      IsStabilizerState Ψ ∧ contractLeft φ (Φ i) = d • Ψ :=
    fun i ↦ exists_smul_isStabilizerState_contractLeft hφ (hΦ i)
  choose d Ψ hΨ hctr_eq using hctr
  refine stabilizerRank_le_of_decomp Ψ (fun i ↦ c i * d i) hΨ ?_
  conv_lhs => rw [hψ]
  rw [contractLeft_sum_right]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [contractLeft_smul_right, hctr_eq i, smul_smul]

/-- General partial contraction bound: `χ((⟨φ| ⊗ I) |ψ⟩) ≤ χ(φ) * χ(ψ)`. -/
theorem stabilizerRank_contractLeft_le (φ : QubitHilbert ι) (ψ : QubitHilbert (ι ⊕ κ)) :
    stabilizerRank (contractLeft φ ψ) ≤ stabilizerRank φ * stabilizerRank ψ := by
  obtain ⟨Φ, c, hΦ, hφ⟩ := exists_decomp_of_stabilizerRank φ
  conv_lhs => rw [hφ]
  rw [contractLeft_sum_left]
  calc
    stabilizerRank (∑ i : Fin (stabilizerRank φ), contractLeft (c i • Φ i) ψ)
      ≤ ∑ i : Fin (stabilizerRank φ), stabilizerRank (contractLeft (c i • Φ i) ψ) :=
        stabilizerRank_sum_le _ _
    _ ≤ ∑ _i : Fin (stabilizerRank φ), stabilizerRank ψ :=
        Finset.sum_le_sum fun i _ ↦ by
          rw [contractLeft_smul_left]
          exact (stabilizerRank_smul_le _ _).trans
            (stabilizerRank_contractLeft_le_of_isStabilizerState (hΦ i) ψ)
    _ = stabilizerRank φ * stabilizerRank ψ := by simp

/-- Monotonicity of stabilizer rank in tensor-power exponent for any nonzero single-qubit state. -/
theorem stabilizerRank_tensorPow_le_of_le {ψ : QubitHilbert (Fin 1)} (hψ : ψ ≠ 0)
    {m n : ℕ} (hmn : m ≤ n) :
    stabilizerRank (tensorPow ψ m) ≤ stabilizerRank (tensorPow ψ n) := by
  have hex_b : ∃ b : Fin 1 → ZMod 2, ψ.ofLp b ≠ 0 := by
    by_contra hall; push Not at hall; exact hψ (by ext x; exact hall x)
  obtain ⟨b, hb⟩ := hex_b
  have hstep : ∀ k : ℕ, stabilizerRank (tensorPow ψ k) ≤ stabilizerRank (tensorPow ψ (k + 1)) := by
    intro k
    let e : Fin 1 ⊕ Fin k ≃ Fin (k + 1) :=
      finSumFinEquiv.trans (finCongr (by omega : 1 + k = k + 1))
    have hsplit : reindexState e.symm (tensorPow ψ (k + 1)) =
        tensorProd ψ (tensorPow ψ k) := by
      ext x
      rw [reindexState_apply, tensorProd_apply, tensorPow_apply, tensorPow_apply]
      have h1 : x ∘ Sum.inl = fun _ : Fin 1 ↦ x (Sum.inl 0) :=
        funext fun i ↦ by fin_cases i; rfl
      rw [h1]
      refine (Fintype.prod_equiv e.symm
        (fun i : Fin (k + 1) ↦ ψ.ofLp (fun _ ↦ (x ∘ e.symm) i))
        (fun s : Fin 1 ⊕ Fin k ↦ ψ.ofLp (fun _ ↦ x s)) (fun _ ↦ rfl)).trans ?_
      rw [Fintype.prod_sum_type, Fin.prod_univ_one]; rfl
    have hctr : contractLeft (ket b) (reindexState e.symm (tensorPow ψ (k + 1))) =
        ψ.ofLp b • tensorPow ψ k := by
      rw [hsplit, contractLeft_tensorProd, inner_ket_left]
    calc
      stabilizerRank (tensorPow ψ k)
        = stabilizerRank (ψ.ofLp b • tensorPow ψ k) := (stabilizerRank_smul hb _).symm
      _ = stabilizerRank (contractLeft (ket b) (reindexState e.symm (tensorPow ψ (k + 1)))) := by
          rw [hctr]
      _ ≤ stabilizerRank (reindexState e.symm (tensorPow ψ (k + 1))) :=
          stabilizerRank_contractLeft_le_of_isStabilizerState (isStabilizerState_ket b) _
      _ = stabilizerRank (tensorPow ψ (k + 1)) := stabilizerRank_reindex _ _
  induction hmn with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (hstep _)

/-- Any single-qubit linear operator `M ⊗ I_κ` increases stabilizer rank by at most a factor of 4
(since `M` is a linear combination of the four single-qubit Paulis `I, X, Y, Z`). -/
theorem stabilizerRank_tensorLeftGate_fin1_le
    (M : Matrix (Fin 1 → ZMod 2) (Fin 1 → ZMod 2) ℂ) (ψ : QubitHilbert (Fin 1 ⊕ κ)) :
    stabilizerRank (Matrix.toEuclideanLin (tensorLeftGate M) ψ) ≤ 4 * stabilizerRank ψ := by
  let x0 : Fin 1 → ZMod 2 := 0
  let x1 : Fin 1 → ZMod 2 := fun _ ↦ 1
  let a : ℂ := M x0 x0
  let b : ℂ := M x0 x1
  let c : ℂ := M x1 x0
  let d : ℂ := M x1 x1
  let pI : PauliOp (Fin 1) := 1
  let pZ : PauliOp (Fin 1) := PauliOp.pauliZ x1
  let pX : PauliOp (Fin 1) := PauliOp.pauliX x1
  let pY : PauliOp (Fin 1) := PauliOp.ofLocalFactors 0 (fun _ ↦ (1, 1))
  have hM : M = ((a + d) / 2) • pI.toMatrix + ((a - d) / 2) • pZ.toMatrix +
      ((b + c) / 2) • pX.toMatrix + (Complex.I * (b - c) / 2) • pY.toMatrix := by
    ext u v
    have hu : u = x0 ∨ u = x1 := by
      rcases zmod2_cases_r (u 0) with h | h
      · exact .inl (funext fun i ↦ by fin_cases i; exact h)
      · exact .inr (funext fun i ↦ by fin_cases i; exact h)
    have hv : v = x0 ∨ v = x1 := by
      rcases zmod2_cases_r (v 0) with h | h
      · exact .inl (funext fun i ↦ by fin_cases i; exact h)
      · exact .inr (funext fun i ↦ by fin_cases i; exact h)
    have h01 : x0 ≠ x1 := fun h ↦ by have := congrFun h 0; exact (by decide : (0 : ZMod 2) ≠ 1) this
    have hx11 : x1 + x1 = x0 := fun_zmod2_add_self_r x1
    have hYp : pY.phase = 1 := by
      simp only [pY, PauliOp.ofLocalFactors_def, Fin.sum_univ_one]; decide
    have hYx : pY.xVec = x1 := by ext i; fin_cases i; simp [pY, PauliOp.ofLocalFactors_def, x1]
    have hYz : pY.zVec = x1 := by ext i; fin_cases i; simp [pY, PauliOp.ofLocalFactors_def, x1]
    have h14 : (1 : ZMod 4).val = 1 := by decide
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, PauliOp.toMatrix_apply,
        pI, pZ, pX, PauliOp.phase_one, PauliOp.xVec_one, PauliOp.zVec_one,
        PauliOp.phase_pauliZ, PauliOp.xVec_pauliZ, PauliOp.zVec_pauliZ,
        PauliOp.phase_pauliX, PauliOp.xVec_pauliX, PauliOp.zVec_pauliX,
        hYp, hYx, hYz, add_zero, zero_add, hx11, h01, h01.symm, ↓reduceIte,
        ZMod.val_zero, ZMod.val_one, h14, pow_zero, pow_one, Fin.prod_univ_one,
        x0, x1, Pi.zero_apply, mul_zero, mul_one, one_mul, a, b, c, d]
    · ring
    · have hI2 : Complex.I * Complex.I = -1 := by rw [← sq, Complex.I_sq]
      linear_combination (b - c) / 2 * hI2
    · have hI2 : Complex.I * Complex.I = -1 := by rw [← sq, Complex.I_sq]
      linear_combination -((b - c) / 2) * hI2
    · ring
  rw [hM, tensorLeftGate_add, tensorLeftGate_add, tensorLeftGate_add,
    tensorLeftGate_smul, tensorLeftGate_smul, tensorLeftGate_smul, tensorLeftGate_smul]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  have hP : ∀ P : PauliOp (Fin 1),
      stabilizerRank (Matrix.toEuclideanLin (tensorLeftGate (κ := κ) P.toMatrix) ψ) =
        stabilizerRank ψ := fun P ↦
    stabilizerRank_clifford (isCliffordUnitary_tensorLeftGate (isCliffordUnitary_pauli P)) ψ
  have h1 := stabilizerRank_add_le
    (((a + d) / 2) • Matrix.toEuclideanLin (tensorLeftGate pI.toMatrix) ψ +
      ((a - d) / 2) • Matrix.toEuclideanLin (tensorLeftGate pZ.toMatrix) ψ +
      ((b + c) / 2) • Matrix.toEuclideanLin (tensorLeftGate pX.toMatrix) ψ)
    ((Complex.I * (b - c) / 2) • Matrix.toEuclideanLin (tensorLeftGate pY.toMatrix) ψ)
  have h2 := stabilizerRank_add_le
    (((a + d) / 2) • Matrix.toEuclideanLin (tensorLeftGate pI.toMatrix) ψ +
      ((a - d) / 2) • Matrix.toEuclideanLin (tensorLeftGate pZ.toMatrix) ψ)
    (((b + c) / 2) • Matrix.toEuclideanLin (tensorLeftGate pX.toMatrix) ψ)
  have h3 := stabilizerRank_add_le
    (((a + d) / 2) • Matrix.toEuclideanLin (tensorLeftGate pI.toMatrix) ψ)
    (((a - d) / 2) • Matrix.toEuclideanLin (tensorLeftGate pZ.toMatrix) ψ)
  have hbI := (stabilizerRank_smul_le ((a + d) / 2) _).trans (le_of_eq (hP pI))
  have hbZ := (stabilizerRank_smul_le ((a - d) / 2) _).trans (le_of_eq (hP pZ))
  have hbX := (stabilizerRank_smul_le ((b + c) / 2) _).trans (le_of_eq (hP pX))
  have hbY := (stabilizerRank_smul_le (Complex.I * (b - c) / 2) _).trans (le_of_eq (hP pY))
  omega

end StabilizerRankAPI

/-! ### 2. Pauli spectrum invariance and stabilizer-state dichotomy -/

section PauliSpectrum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every Pauli expectation of a stabilizer state has absolute value `0` or `1`. -/
theorem pauliExpectation_norm_eq_zero_or_one_of_isStabilizerState
    {φ : QubitHilbert ι} (hφ : IsStabilizerState φ) (f : ι → ZMod 2 × ZMod 2) :
    ‖pauliExpectation φ f‖ = 0 ∨ ‖pauliExpectation φ f‖ = 1 := by
  rcases isStabilizerState_iff.mp hφ with ⟨hnorm, C, hC0, hφC⟩
  let P := hermitianPauli f
  have hPsq : P * P = 1 := hermitianPauli_mul_self f
  by_cases hPin : P ∈ C.stabilizer
  · right
    rw [pauliExpectation_eq, (StabilizerCode.mem_codeSubspace_iff.mp hφC) P hPin,
      inner_self_eq_norm_sq_to_K, hnorm]
    simp
  · by_cases hnegPin : PauliOp.negOne * P ∈ C.stabilizer
    · right
      have hact := (StabilizerCode.mem_codeSubspace_iff.mp hφC) _ hnegPin
      rw [PauliOp.toLin_mul, LinearMap.comp_apply, PauliOp.toLin_def, PauliOp.toMatrix_negOne,
        map_neg, LinearMap.neg_apply, toEuclideanLin_one_apply] at hact
      have hPφ : P.toLin φ = -φ := by have := congrArg Neg.neg hact; simpa using this
      rw [pauliExpectation_eq, hPφ, inner_neg_right, norm_neg, inner_self_eq_norm_sq_to_K, hnorm]
      simp
    · left
      have hP_not_symp : P.symplecticVec ∉ C.symplecticSubspace := by
        intro hmem
        rcases C.mem_symplecticSubspace_iff.mp hmem with ⟨Q, hQ, hPQ⟩
        set D := P * Q⁻¹
        have hsymp0 : D.symplecticVec = 0 := by
          rw [PauliOp.symplecticVec_mul, PauliOp.symplecticVec_inv, ← hPQ]
          ext q <;> exact zmod2_add_self_r _
        have hx0 : D.xVec = 0 := funext fun q ↦ by
          simpa [PauliOp.symplecticVec_apply] using congrArg Prod.fst (congrFun hsymp0 q)
        have hz0 : D.zVec = 0 := funext fun q ↦ by
          simpa [PauliOp.symplecticVec_apply] using congrArg Prod.snd (congrFun hsymp0 q)
        have hcommPQ : Commute P Q := by
          rw [PauliOp.commute_iff_symplecticInner_eq_zero, ← hPQ]
          exact (PauliOp.commute_iff_symplecticInner_eq_zero Q Q).mp (Commute.refl Q)
        have hsq : D * D = 1 := by
          change P * Q⁻¹ * (P * Q⁻¹) = 1
          rw [C.inv_eq_self hQ]
          calc
            P * Q * (P * Q) = P * (Q * P) * Q := by simp only [mul_assoc]
            _ = P * (P * Q) * Q := by rw [hcommPQ.symm.eq]
            _ = (P * P) * (Q * Q) := by simp only [mul_assoc]
            _ = 1 := by rw [hPsq, C.mul_self_eq_one hQ, mul_one]
        have hph := congrArg PauliOp.phase hsq
        simp only [PauliOp.phase_mul, hx0, hz0, Pi.zero_apply, mul_zero, sum_const_zero,
          ZMod.val_zero, Nat.cast_zero, add_zero, PauliOp.phase_one] at hph
        rcases zmod4_cases_r D.phase with h0 | h1 | h2 | h3
        · have h1' : P * Q⁻¹ = 1 := by
            refine PauliOp.ext ?_ hx0 hz0
            rw [PauliOp.phase_one]; exact h0
          exact hPin (eq_of_mul_inv_eq_one h1' ▸ hQ)
        · rw [h1] at hph; exact absurd hph (by decide)
        · have h2' : P * Q⁻¹ = PauliOp.negOne := by
            refine PauliOp.ext ?_ ?_ ?_
            · rw [PauliOp.phase_negOne]; exact h2
            · rw [PauliOp.xVec_negOne]; exact hx0
            · rw [PauliOp.zVec_negOne]; exact hz0
          have hPeq : PauliOp.negOne * P = Q := by
            have := congrArg (· * Q) h2'
            simp only [inv_mul_cancel_right] at this
            rw [this, ← mul_assoc]
            have hneg2 : (PauliOp.negOne : PauliOp ι) * PauliOp.negOne = 1 := by
              ext q
              · simp only [PauliOp.phase_mul, PauliOp.phase_negOne, PauliOp.zVec_negOne,
                  Pi.zero_apply, PauliOp.xVec_negOne, mul_zero, sum_const_zero, ZMod.val_zero,
                  Nat.cast_zero, add_zero, PauliOp.phase_one]
                decide
              · simp [PauliOp.xVec_negOne, PauliOp.xVec_one]
              · simp [PauliOp.zVec_negOne, PauliOp.zVec_one]
            rw [hneg2, one_mul]
          exact hnegPin (hPeq.symm ▸ hQ)
        · rw [h3] at hph; exact absurd hph (by decide)
      have horth_eq : PauliOp.symplecticBilin.orthogonal C.symplecticSubspace =
          C.symplecticSubspace := by
        refine (Submodule.eq_of_le_of_finrank_eq C.symplecticSubspace_le_orthogonal ?_).symm
        have hV : Module.finrank (ZMod 2) (ι → ZMod 2 × ZMod 2) = 2 * Fintype.card ι := by
          rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
            Module.finrank_prod, Module.finrank_self]; omega
        rw [PauliOp.symplecticBilin.finrank_orthogonal PauliOp.nondegenerate_symplecticBilin, hV]
        have hle := C.finrank_symplecticSubspace_le_card
        rw [StabilizerCode.numLogicalQubits_def] at hC0; omega
      have hnot_cent : P ∉ C.centralizer := by
        rw [StabilizerCode.mem_centralizer_iff_mem_orthogonal, horth_eq]; exact hP_not_symp
      have hex_anti : ∃ Q ∈ C.stabilizer, ¬ Commute Q P := by
        by_contra hall; push Not at hall
        apply hnot_cent
        rw [StabilizerCode.centralizer_def]
        exact Subgroup.mem_centralizer_iff.mpr fun Q hQ ↦ (hall Q hQ).eq
      obtain ⟨Q₀, hQ₀, hnc₀⟩ := hex_anti
      have hanti : Q₀ * P = PauliOp.negOne * (P * Q₀) := by
        rw [PauliOp.commute_iff_symplecticInner_eq_zero] at hnc₀
        have h1 : PauliOp.symplecticInner Q₀.symplecticVec P.symplecticVec = 1 :=
          (zmod2_cases_r _).resolve_left hnc₀
        ext r
        · simp only [PauliOp.phase_mul, PauliOp.phase_negOne, PauliOp.zVec_negOne, Pi.zero_apply,
            zero_mul, sum_const_zero, ZMod.val_zero, Nat.cast_zero, mul_zero, add_zero]
          have hsum : (∑ q : ι, Q₀.zVec q * P.xVec q) + (∑ q : ι, P.zVec q * Q₀.xVec q) = 1 := by
            rw [← Finset.sum_add_distrib]
            have heq : (∑ q : ι, (Q₀.zVec q * P.xVec q + P.zVec q * Q₀.xVec q)) =
                PauliOp.symplecticInner Q₀.symplecticVec P.symplecticVec := by
              rw [PauliOp.symplecticInner_def]
              exact Finset.sum_congr rfl fun q _ ↦ by simp; ring
            rw [heq, h1]
          have hstep : ∀ a b : ZMod 2, a + b = 1 →
              2 * (a.val : ZMod 4) = 2 + 2 * (b.val : ZMod 4) := by decide
          rw [hstep _ _ hsum]; ring
        · simp [add_comm]
        · simp [add_comm]
      have hQ0ct : Q₀.toMatrixᴴ = Q₀.toMatrix := by
        have h1 : Q₀.toMatrix * Q₀.toMatrix = 1 := by
          rw [← PauliOp.toMatrix_mul, C.mul_self_eq_one hQ₀, PauliOp.toMatrix_one]
        calc
          Q₀.toMatrixᴴ = Q₀.toMatrixᴴ * (Q₀.toMatrix * Q₀.toMatrix) := by rw [h1, Matrix.mul_one]
          _ = (Q₀.toMatrixᴴ * Q₀.toMatrix) * Q₀.toMatrix := by rw [Matrix.mul_assoc]
          _ = Q₀.toMatrix := by rw [Q₀.toMatrix_conjTranspose_mul_self, Matrix.one_mul]
      have hinner0 : ⟪φ, P.toLin φ⟫_ℂ = 0 := by
        have hQφ : Q₀.toLin φ = φ := (StabilizerCode.mem_codeSubspace_iff.mp hφC) Q₀ hQ₀
        have hstep : ⟪φ, P.toLin φ⟫_ℂ = -⟪φ, P.toLin φ⟫_ℂ := by
          calc
            ⟪φ, P.toLin φ⟫_ℂ
              = ⟪Q₀.toLin φ, P.toLin (Q₀.toLin φ)⟫_ℂ := by rw [hQφ]
            _ = ⟪φ, (Q₀ * (P * Q₀)).toLin φ⟫_ℂ := by
                rw [← LinearMap.comp_apply, ← PauliOp.toLin_mul, PauliOp.toLin_def,
                  inner_toEuclideanLin_left, hQ0ct, ← PauliOp.toLin_def,
                  ← LinearMap.comp_apply, ← PauliOp.toLin_mul]
            _ = ⟪φ, (PauliOp.negOne * P).toLin φ⟫_ℂ := by
                have hmul : Q₀ * (P * Q₀) = PauliOp.negOne * P := by
                  rw [← mul_assoc, hanti, mul_assoc, mul_assoc, C.mul_self_eq_one hQ₀, mul_one]
                rw [hmul]
            _ = -⟪φ, P.toLin φ⟫_ℂ := by
                rw [PauliOp.toLin_mul, LinearMap.comp_apply, PauliOp.toLin_def,
                  PauliOp.toMatrix_negOne, map_neg, LinearMap.neg_apply,
                  toEuclideanLin_one_apply, inner_neg_right]
        linear_combination (1 / 2 : ℂ) * hstep
      rw [pauliExpectation_eq, hinner0, norm_zero]

/-- If a unit state has a Pauli expectation value of magnitude outside `{0, 1}`, then its stabilizer
rank is at least `2`. -/
theorem two_le_stabilizerRank_of_pauliExpectation {ψ : QubitHilbert ι} (hn : ‖ψ‖ = 1)
    {f : ι → ZMod 2 × ZMod 2} (h0 : ‖pauliExpectation ψ f‖ ≠ 0)
    (h1 : ‖pauliExpectation ψ f‖ ≠ 1) :
    2 ≤ stabilizerRank ψ := by
  have hne : ψ ≠ 0 := by intro h; rw [h, norm_zero] at hn; norm_num at hn
  have hpos : 0 < stabilizerRank ψ := stabilizerRank_pos_of_ne_zero hne
  have hne1 : stabilizerRank ψ ≠ 1 := by
    intro hr1
    have hstab := (stabilizerRank_eq_one_iff_of_norm_eq_one hn).mp hr1
    rcases pauliExpectation_norm_eq_zero_or_one_of_isStabilizerState hstab f with h | h
    · exact h0 h
    · exact h1 h
  omega

/-- Clifford invariance of the absolute Pauli spectrum multiset `absPauliSpectrum`. -/
theorem absPauliSpectrum_clifford {U : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ}
    (hU : IsCliffordUnitary U) (ψ : QubitHilbert ι) :
    absPauliSpectrum (Matrix.toEuclideanLin U ψ) = absPauliSpectrum ψ := by
  have hUct := isCliffordUnitary_conjTranspose hU
  choose g hg using fun f : ι → ZMod 2 × ZMod 2 ↦ hUct.conj_pauli (hermitianPauli f)
  let σ : (ι → ZMod 2 × ZMod 2) → (ι → ZMod 2 × ZMod 2) := fun f ↦ (g f).symplecticVec
  have hσ_inj : Function.Injective σ := by
    intro f₁ f₂ hEq
    have hgsq : ∀ f, g f * g f = 1 := fun f ↦ by
      apply PauliOp.toMatrix_injective
      rw [PauliOp.toMatrix_mul, ← hg f, PauliOp.toMatrix_one]
      have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU.mem_unitaryGroup
      have hU'U : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU.mem_unitaryGroup
      have hsq : (hermitianPauli f).toMatrix * (hermitianPauli f).toMatrix = 1 := by
        rw [← PauliOp.toMatrix_mul, hermitianPauli_mul_self, PauliOp.toMatrix_one]
      calc
        Uᴴ * (hermitianPauli f).toMatrix * Uᴴᴴ * (Uᴴ * (hermitianPauli f).toMatrix * Uᴴᴴ)
          = Uᴴ * (hermitianPauli f).toMatrix * (U * Uᴴ) * (hermitianPauli f).toMatrix * U := by
            rw [Matrix.conjTranspose_conjTranspose]; simp only [Matrix.mul_assoc]
        _ = Uᴴ * ((hermitianPauli f).toMatrix * (hermitianPauli f).toMatrix) * U := by
            rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hsq, Matrix.mul_one, hU'U]
    set D := g f₁ * (g f₂)⁻¹
    have hdiff0 : D.symplecticVec = 0 := by
      rw [PauliOp.symplecticVec_mul, PauliOp.symplecticVec_inv, show (g f₁).symplecticVec =
        (g f₂).symplecticVec from hEq]
      ext q <;> exact zmod2_add_self_r _
    have hx0 : D.xVec = 0 := funext fun q ↦ by
      simpa [PauliOp.symplecticVec_apply] using congrArg Prod.fst (congrFun hdiff0 q)
    have hz0 : D.zVec = 0 := funext fun q ↦ by
      simpa [PauliOp.symplecticVec_apply] using congrArg Prod.snd (congrFun hdiff0 q)
    have hcomm : Commute (g f₁) (g f₂) := by
      rw [PauliOp.commute_iff_symplecticInner_eq_zero,
        show (g f₁).symplecticVec = (g f₂).symplecticVec from hEq, PauliOp.symplecticInner_def]
      exact Finset.sum_eq_zero fun q _ ↦ by rw [mul_comm]; exact zmod2_add_self_r _
    have hsq : D * D = 1 := by
      change g f₁ * (g f₂)⁻¹ * (g f₁ * (g f₂)⁻¹) = 1
      rw [inv_eq_of_mul_eq_one_right (hgsq f₂)]
      calc
        g f₁ * g f₂ * (g f₁ * g f₂) = g f₁ * (g f₂ * g f₁) * g f₂ := by simp only [mul_assoc]
        _ = g f₁ * (g f₁ * g f₂) * g f₂ := by rw [hcomm.symm.eq]
        _ = (g f₁ * g f₁) * (g f₂ * g f₂) := by simp only [mul_assoc]
        _ = 1 := by rw [hgsq f₁, hgsq f₂, mul_one]
    have hph := congrArg PauliOp.phase hsq
    simp only [PauliOp.phase_mul, hx0, hz0, Pi.zero_apply, mul_zero, sum_const_zero,
      ZMod.val_zero, Nat.cast_zero, add_zero, PauliOp.phase_one] at hph
    have hrel : (g f₁).toMatrix = (g f₂).toMatrix ∨ (g f₁).toMatrix = -(g f₂).toMatrix := by
      rcases zmod4_cases_r D.phase with h0 | h1 | h2 | h3
      · left
        have h1' : g f₁ * (g f₂)⁻¹ = 1 := by
          refine PauliOp.ext ?_ hx0 hz0
          rw [PauliOp.phase_one]; exact h0
        exact congrArg PauliOp.toMatrix (eq_of_mul_inv_eq_one h1')
      · rw [h1] at hph; exact absurd hph (by decide)
      · right
        have h2' : g f₁ * (g f₂)⁻¹ = PauliOp.negOne := by
          refine PauliOp.ext ?_ ?_ ?_
          · rw [PauliOp.phase_negOne]; exact h2
          · rw [PauliOp.xVec_negOne]; exact hx0
          · rw [PauliOp.zVec_negOne]; exact hz0
        have hEq' : g f₁ = PauliOp.negOne * g f₂ := by
          have := congrArg (· * g f₂) h2'; simpa [inv_mul_cancel_right] using this
        rw [hEq', PauliOp.toMatrix_mul, PauliOp.toMatrix_negOne, Matrix.neg_mul, Matrix.one_mul]
      · rw [h3] at hph; exact absurd hph (by decide)
    have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU.mem_unitaryGroup
    have hconj_back : ∀ f, U * (g f).toMatrix * Uᴴ = (hermitianPauli f).toMatrix := fun f ↦ by
      rw [← hg f, Matrix.conjTranspose_conjTranspose]
      calc
        U * (Uᴴ * (hermitianPauli f).toMatrix * U) * Uᴴ
          = (U * Uᴴ) * (hermitianPauli f).toMatrix * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
        _ = (hermitianPauli f).toMatrix := by rw [hUU, Matrix.one_mul, Matrix.mul_one]
    have hHrel : (hermitianPauli f₁).toMatrix = (hermitianPauli f₂).toMatrix ∨
        (hermitianPauli f₁).toMatrix = -(hermitianPauli f₂).toMatrix := by
      rcases hrel with h | h
      · left; rw [← hconj_back f₁, ← hconj_back f₂, h]
      · right; rw [← hconj_back f₁, ← hconj_back f₂, h, Matrix.mul_neg, Matrix.neg_mul]
    rcases hHrel with h | h
    · have hp := PauliOp.toMatrix_injective h
      have hs := congrArg PauliOp.symplecticVec hp
      simpa [hermitianPauli_eq] using hs
    · have hp : hermitianPauli f₁ = PauliOp.negOne * hermitianPauli f₂ := by
        apply PauliOp.toMatrix_injective
        rw [h, PauliOp.toMatrix_mul, PauliOp.toMatrix_negOne, Matrix.neg_mul, Matrix.one_mul]
      have hs := congrArg PauliOp.symplecticVec hp
      simpa [hermitianPauli_eq] using hs
  let eσ : (ι → ZMod 2 × ZMod 2) ≃ (ι → ZMod 2 × ZMod 2) :=
    Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσ_inj)
  have hnorm_eq : ∀ f, ‖pauliExpectation (Matrix.toEuclideanLin U ψ) f‖ =
      ‖pauliExpectation ψ (eσ f)‖ := fun f ↦ by
    have hmat : (g f).toMatrix =
        (Complex.I ^ ((g f).phase - (hermitianPauli (eσ f)).phase).val) •
          (hermitianPauli (eσ f)).toMatrix := by
      have hx : (g f).xVec = (hermitianPauli (eσ f)).xVec := by
        ext q; simp [eσ, σ, hermitianPauli_eq, PauliOp.ofLocalFactors_def,
          PauliOp.symplecticVec_apply]
      have hz : (g f).zVec = (hermitianPauli (eσ f)).zVec := by
        ext q; simp [eσ, σ, hermitianPauli_eq, PauliOp.ofLocalFactors_def,
          PauliOp.symplecticVec_apply]
      ext u v
      simp only [PauliOp.toMatrix_apply, Matrix.smul_apply, smul_eq_mul, hx, hz]
      split_ifs
      · rw [← mul_assoc, ← I_pow_zmod4_add_r, sub_add_cancel]
      · simp
    have hinner : pauliExpectation (Matrix.toEuclideanLin U ψ) f =
        (Complex.I ^ ((g f).phase - (hermitianPauli (eσ f)).phase).val) *
          pauliExpectation ψ (eσ f) := by
      rw [pauliExpectation_eq, pauliExpectation_eq, PauliOp.toLin_def,
        inner_toEuclideanLin_left, ← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply]
      have hUct_eq : Uᴴ * (hermitianPauli f).toMatrix * U = (g f).toMatrix := by
        have := hg f; rwa [Matrix.conjTranspose_conjTranspose] at this
      rw [hUct_eq, hmat, map_smul, LinearMap.smul_apply, inner_smul_right, ← PauliOp.toLin_def]
    rw [hinner, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
  rw [absPauliSpectrum_eq, absPauliSpectrum_eq]
  have hperm : (Finset.univ.val.map fun f ↦ ‖pauliExpectation (Matrix.toEuclideanLin U ψ) f‖) =
      (Finset.univ.val.map fun f ↦ ‖pauliExpectation ψ (eσ f)‖) := by
    congr 1; exact funext hnorm_eq
  rw [hperm]
  change Multiset.map ((fun f ↦ ‖pauliExpectation ψ f‖) ∘ eσ) Finset.univ.val = _
  rw [← Multiset.map_map (fun f ↦ ‖pauliExpectation ψ f‖) eσ Finset.univ.val]
  congr 1
  have hmap_univ : Finset.univ.val.map eσ = (Finset.univ : Finset (ι → ZMod 2 × ZMod 2)).val := by
    have h : Finset.univ.map eσ.toEmbedding = Finset.univ := by ext x; simp
    exact (Finset.map_val eσ.toEmbedding Finset.univ).symm.trans (congrArg Finset.val h)
  exact hmap_univ

end PauliSpectrum

end Papers.arxiv_2106_07740
