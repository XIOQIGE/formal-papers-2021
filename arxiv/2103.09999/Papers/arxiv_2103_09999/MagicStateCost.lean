module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaqing Jiang, Xin Wang, "Lower bound for
   the T count via unitary stabilizer nullity", arXiv:2103.09999 (v2),
   https://arxiv.org/abs/2103.09999, DOI: https://doi.org/10.1103/PhysRevApplied.19.034052.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_09999.MagicStateModel
public import Papers.arxiv_2103_09999.StabilizerNullity

import Mathlib.GroupTheory.Index

/-!
# State Stabilizer Nullity Lower Bounds for Magic-State Cost and $T$-Count

Formalization of the state stabilizer nullity lower bounds in Section 4.1 of Jiaqing Jiang and
Xin Wang, "Lower bound for the T count via unitary stabilizer nullity", `arXiv:2103.09999v2`:

1. **Magic-state cost lower bound** (`stateStabilizerNullity_le_magicStateCost`):
   $v_s(|\psi\rangle) \le w_s(|\psi\rangle\langle\psi|)$ for every normalized pure state
   $|\psi\rangle$, proved via Pauli stabilizer subgroup monotonicity along adaptive stabilizer
   programs, tensor-product factorization of pure marginal states, and sub-multiplicativity of
   stabilizer subgroup size under tensor product.
2. **Ancilla-assisted $T$-count lower bound** (`stateStabilizerNullity_tensor_le_tCount`):
   $v_s((I_{2^t} \otimes U)|\phi\rangle) \le t(U)$ for every $n$-qubit unitary $U$ and every
   $(t + n)$-qubit stabilizer state $|\phi\rangle$.

## Main declarations

- `Papers.arxiv_2103_09999.stateStabilizerNullity_le_magicStateCost`: state stabilizer nullity
  lower bound for operational magic-state cost.
- `Papers.arxiv_2103_09999.stateStabilizerNullity_tensor_le_tCount`: state stabilizer nullity
  lower bound for unitary $T$-count with stabilizer ancilla states.

## Source correspondence

- `final-version-0202.tex` (`arXiv:2103.09999v2`, Section 4.1):
  - Section 4.1, ``: `stateStabilizerNullity_le_magicStateCost`,
    `stateStabilizerNullity_tensor_le_tCount`.

-/

public section

open scoped ComplexOrder InnerProductSpace Kronecker Matrix MatrixOrder Pointwise
open PaperLib PaperLib.QuantumInformation

namespace Papers.arxiv_2103_09999

section MagicStateCostLowerBounds

private noncomputable instance instFinitePauliGroup (N : ℕ) : Finite (pauliGroup N) :=
  Finite.of_surjective
    (fun p : ({1, -1, Complex.I, -Complex.I} : Set ℂ) × (Fin N → Fin 4) ↦
      (⟨⟨p.1.1 • pauliStringMat p.2, by
        rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
          pauliStringMat_conjTranspose, smul_mul_smul_comm, pauliStringMat_mul_self]
        have hc := p.1.2
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
        rcases hc with h | h | h | h <;> rw [h] <;> simp⟩, (mem_pauliGroup_iff _).mpr ⟨p.1.1, p.2,
          p.1.2, rfl⟩⟩ :
        pauliGroup N))
    (fun P ↦ by
      obtain ⟨c, u, hc, hPu⟩ := (mem_pauliGroup_iff P.1).mp P.2
      refine ⟨(⟨c, hc⟩, u), Subtype.ext (Subtype.ext hPu.symm)⟩)

private lemma pauliPhase_mul_star {c : ℂ}
    (hc : c ∈ ({1, -1, Complex.I, -Complex.I} : Set ℂ)) : c * star c = 1 := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
  rcases hc with rfl | rfl | rfl | rfl <;> simp

private lemma pauliPhase_smul_mem_unitaryGroup {N : ℕ} {c : ℂ}
    (hc : c ∈ ({1, -1, Complex.I, -Complex.I} : Set ℂ)) (u : Fin N → Fin 4) :
    c • pauliStringMat u ∈ Matrix.unitaryGroup (Fin N → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
    pauliStringMat_conjTranspose, smul_mul_smul_comm, pauliStringMat_mul_self,
    pauliPhase_mul_star hc, one_smul]

private lemma pauli_smul_act_iff {n : ℕ} (ψ : QubitSpace n) {s : ℤ}
    (hs : s = 1 ∨ s = -1) (u : Fin n → Fin 4) :
    matAction ((s : ℂ) • pauliStringMat u) ψ = ψ ↔
      matAction (pauliStringMat u) ψ = (s : ℂ) • ψ := by
  have hs2 : (s : ℂ) * (s : ℂ) = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hsmul : matAction ((s : ℂ) • pauliStringMat u) ψ =
      (s : ℂ) • matAction (pauliStringMat u) ψ := by
    ext x; simp [matAction_apply, Finset.mul_sum, mul_assoc]
  rw [hsmul]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, smul_smul, hs2, one_smul]⟩
  calc matAction (pauliStringMat u) ψ
      = ((s : ℂ) * (s : ℂ)) • matAction (pauliStringMat u) ψ := by rw [hs2, one_smul]
    _ = (s : ℂ) • ((s : ℂ) • matAction (pauliStringMat u) ψ) := (smul_smul _ _ _).symm
    _ = (s : ℂ) • ψ := by rw [h]

private lemma statePauliFun_of_pauli_smul_act {n : ℕ} {ψ : QubitSpace n}
    (hψ : IsNormalizedState ψ) {s : ℤ} (hs : s = 1 ∨ s = -1) {u : Fin n → Fin 4}
    (hact : matAction ((s : ℂ) • pauliStringMat u) ψ = ψ) :
    statePauliFun ψ u = 1 ∨ statePauliFun ψ u = -1 := by
  have hnorm : ‖ψ‖ = 1 := (isNormalizedState_iff ψ).mp hψ
  have hst : statePauliFun ψ u = (s : ℝ) := by
    rw [statePauliFun_eq_re_inner, (pauli_smul_act_iff ψ hs u).mp hact, inner_smul_right]
    change ((s : ℂ) * ⟪ψ, ψ⟫_ℂ).re = (s : ℝ)
    have hre : (⟪ψ, ψ⟫_ℂ).re = 1 := by
      change RCLike.re ⟪ψ, ψ⟫_ℂ = 1
      rw [← norm_sq_eq_re_inner (𝕜 := ℂ), hnorm, one_pow]
    rw [Complex.mul_re, Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero, hre, mul_one]
  rcases hs with rfl | rfl <;> simp [hst]

private lemma pauli_eigenstate_of_statePauliFun_eq_pm_one {n : ℕ} {ψ : QubitSpace n}
    (hψ : IsNormalizedState ψ) {u : Fin n → Fin 4}
    (hu : statePauliFun ψ u = 1 ∨ statePauliFun ψ u = -1) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ matAction ((s : ℂ) • pauliStringMat u) ψ = ψ := by
  let s : ℤ := if statePauliFun ψ u = 1 then 1 else -1
  let φ : QubitSpace n := matAction (pauliStringMat u) ψ
  have hnorm : ‖ψ‖ = 1 := (isNormalizedState_iff ψ).mp hψ
  have hφ_norm : ‖φ‖ = 1 := by
    rw [norm_matAction_of_mem_unitaryGroup (pauliStringMat_mem_unitaryGroup u), hnorm]
  have hs_pm : s = 1 ∨ s = -1 := by
    by_cases h1 : statePauliFun ψ u = 1 <;> [left; right] <;> simp [s, h1]
  have hs_real : (s : ℝ) = statePauliFun ψ u := by
    rcases hu with h1 | hm1
    · simp [s, h1]
    · dsimp only [s]
      rw [ite_eq_right_iff.mpr (fun h ↦ by rw [hm1] at h; norm_num at h), hm1]
      norm_num
  have hsψ_norm : ‖(s : ℂ) • ψ‖ = 1 := by
    rw [norm_smul, Complex.norm_intCast, hnorm, mul_one]
    rcases hs_pm with h | h <;> rw [h] <;> norm_num
  have hre_inner : RCLike.re ⟪φ, (s : ℂ) • ψ⟫_ℂ = 1 := by
    rw [inner_smul_right]
    have hconj : (⟪φ, ψ⟫_ℂ).re = (⟪ψ, φ⟫_ℂ).re := by
      have hc := congrArg Complex.re (inner_conj_symm φ ψ)
      rw [Complex.conj_re] at hc; exact hc.symm
    change ((s : ℂ) * ⟪φ, ψ⟫_ℂ).re = 1
    rw [Complex.mul_re, Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero,
      hconj, ← statePauliFun_eq_re_inner, ← hs_real]
    rcases hs_pm with h | h <;> rw [h] <;> norm_num
  have hdiff : ‖φ - (s : ℂ) • ψ‖ ^ 2 = 0 := by
    rw [norm_sub_sq (𝕜 := ℂ), hφ_norm, hre_inner, hsψ_norm]
    norm_num
  exact ⟨s, hs_pm, (pauli_smul_act_iff ψ hs_pm u).mpr
    (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff)))⟩

private lemma statePauliOneCount_eq_natCard_pauliStabilizer {n : ℕ} {ψ : QubitSpace n}
    (hψ : IsNormalizedState ψ) :
    statePauliOneCount ψ = Nat.card (pauliStabilizer ψ) := by
  let S := Finset.univ.filter fun u : Fin n → Fin 4 ↦
    statePauliFun ψ u = 1 ∨ statePauliFun ψ u = -1
  have hnorm : ‖ψ‖ = 1 := (isNormalizedState_iff ψ).mp hψ
  have hψ_ne : ψ ≠ 0 := fun hz ↦ by rw [hz, norm_zero] at hnorm; norm_num at hnorm
  let e : S ≃ pauliStabilizer ψ :=
    { toFun := fun u ↦
        have hex := pauli_eigenstate_of_statePauliFun_eq_pm_one hψ (Finset.mem_filter.mp u.2).2
        let s := Classical.choose hex
        have hs : s = 1 ∨ s = -1 := (Classical.choose_spec hex).1
        have hcmem : (s : ℂ) ∈ ({1, -1, Complex.I, -Complex.I} : Set ℂ) := by
          rcases hs with h | h <;> rw [h] <;> simp
        ⟨⟨⟨(s : ℂ) • pauliStringMat u.1, pauliPhase_smul_mem_unitaryGroup hcmem u.1⟩,
          ⟨(s : ℂ), u.1, hcmem, rfl⟩⟩,
          (mem_pauliStabilizer_iff ψ _).mpr (Classical.choose_spec hex).2⟩
      invFun := fun P ↦
        have hex := hψ.pauliStabilizer_mem_iff_sign P.2
        let s := Classical.choose hex
        let u := Classical.choose (Classical.choose_spec hex)
        have hs : s = 1 ∨ s = -1 := (Classical.choose_spec (Classical.choose_spec hex)).1
        have hact : matAction ((s : ℂ) • pauliStringMat u) ψ = ψ :=
          (Classical.choose_spec (Classical.choose_spec hex)).2 ▸
            (mem_pauliStabilizer_iff ψ P.1).mp P.2
        ⟨u, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, statePauliFun_of_pauli_smul_act hψ hs hact⟩⟩
      left_inv := fun u ↦ by
        have hex1 := pauli_eigenstate_of_statePauliFun_eq_pm_one hψ (Finset.mem_filter.mp u.2).2
        let s₁ := Classical.choose hex1
        have hs₁ : s₁ = 1 ∨ s₁ = -1 := (Classical.choose_spec hex1).1
        have hcmem : (s₁ : ℂ) ∈ ({1, -1, Complex.I, -Complex.I} : Set ℂ) := by
          rcases hs₁ with h | h <;> rw [h] <;> simp
        let P : pauliStabilizer ψ :=
          ⟨⟨⟨(s₁ : ℂ) • pauliStringMat u.1, pauliPhase_smul_mem_unitaryGroup hcmem u.1⟩,
            ⟨(s₁ : ℂ), u.1, hcmem, rfl⟩⟩,
            (mem_pauliStabilizer_iff ψ _).mpr (Classical.choose_spec hex1).2⟩
        have hex2 := hψ.pauliStabilizer_mem_iff_sign P.2
        let s₂ := Classical.choose hex2
        let u₂ := Classical.choose (Classical.choose_spec hex2)
        have hs₂ : s₂ = 1 ∨ s₂ = -1 := (Classical.choose_spec (Classical.choose_spec hex2)).1
        have hlin := Fintype.linearIndependent_iff.mp (linearIndependent_pauliStringMat n)
          (fun w ↦ (if w = u₂ then (s₂ : ℂ) else 0) - (if w = u.1 then (s₁ : ℂ) else 0)) <| by
            simp only [sub_smul, ite_smul, zero_smul, Finset.sum_sub_distrib, Finset.sum_ite_eq',
              Finset.mem_univ, ↓reduceIte]
            exact sub_eq_zero.mpr (Classical.choose_spec (Classical.choose_spec hex2)).2.symm
        have hu_eq : u₂ = u.1 := by
          by_contra hne
          have h0 := hlin u₂
          simp only [↓reduceIte, hne, sub_zero] at h0
          rcases hs₂ with hs2 | hs2 <;> rw [hs2] at h0 <;> simp at h0
        exact Subtype.ext hu_eq
      right_inv := fun P ↦ by
        have hex2 := hψ.pauliStabilizer_mem_iff_sign P.2
        let s₂ := Classical.choose hex2
        let u₂ := Classical.choose (Classical.choose_spec hex2)
        have hs₂ : s₂ = 1 ∨ s₂ = -1 := (Classical.choose_spec (Classical.choose_spec hex2)).1
        have hPu₂ : P.1.1.1 = (s₂ : ℂ) • pauliStringMat u₂ :=
          (Classical.choose_spec (Classical.choose_spec hex2)).2
        have hact2 : matAction ((s₂ : ℂ) • pauliStringMat u₂) ψ = ψ :=
          hPu₂ ▸ (mem_pauliStabilizer_iff ψ P.1).mp P.2
        have hex1 := pauli_eigenstate_of_statePauliFun_eq_pm_one hψ
          (statePauliFun_of_pauli_smul_act hψ hs₂ hact2)
        let s₁ := Classical.choose hex1
        have hs₁ : s₁ = 1 ∨ s₁ = -1 := (Classical.choose_spec hex1).1
        have hs_eq : (s₁ : ℂ) = (s₂ : ℂ) := by
          have hsub : ((s₁ : ℂ) - (s₂ : ℂ)) • ψ = 0 := by
            rw [sub_smul, ← (pauli_smul_act_iff ψ hs₁ u₂).mp (Classical.choose_spec hex1).2,
              ← (pauli_smul_act_iff ψ hs₂ u₂).mp hact2, sub_self]
          exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hψ_ne)
        apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
        change (s₁ : ℂ) • pauliStringMat u₂ = P.1.1.1
        rw [hPu₂, hs_eq] }
  rw [statePauliOneCount_def, ← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_congr e]

private lemma pauliGroup_mul_self_of_hermitian {N : ℕ} (Q : pauliGroup N)
    (hQ : Q.1.1.IsHermitian) : Q.1.1 * Q.1.1 = 1 := by
  have hu := Q.1.2
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, hQ.eq] at hu
  exact hu

private lemma pauliPlusProj_mul_pauli {N : ℕ} {P : Matrix (Fin N → Bool) (Fin N → Bool) ℂ}
    (hP2 : P * P = 1) :
    P * pauliPlusProj P = pauliPlusProj P ∧ pauliPlusProj P * P = pauliPlusProj P := by
  rw [pauliPlusProj_def]
  exact ⟨by rw [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, hP2, add_comm],
    by rw [Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, hP2, add_comm]⟩

private lemma pauliMinusProj_mul_pauli {N : ℕ} {P : Matrix (Fin N → Bool) (Fin N → Bool) ℂ}
    (hP2 : P * P = 1) :
    P * pauliMinusProj P = -pauliMinusProj P ∧ pauliMinusProj P * P = -pauliMinusProj P := by
  rw [pauliMinusProj_def]
  exact ⟨by rw [Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, hP2, ← neg_sub, smul_neg],
    by rw [Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, hP2, ← neg_sub, smul_neg]⟩

private noncomputable def negPauliGroup {N : ℕ} (Q : pauliGroup N) : pauliGroup N :=
  ⟨⟨-Q.1.1, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_neg,
      neg_mul_neg]
    have hu := Q.1.2
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hu
    exact hu⟩,
    by
      obtain ⟨c, u, hc, hQu⟩ := Q.2
      refine ⟨-c, u, ?_, ?_⟩
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc ⊢
        rcases hc with rfl | rfl | rfl | rfl <;> simp
      · change -Q.1.1 = (-c) • pauliStringMat u
        rw [hQu, neg_smul]⟩

private lemma pauliGroup_comm_or_anticomm {N : ℕ} (A Q : pauliGroup N) :
    A.1.1 * Q.1.1 = Q.1.1 * A.1.1 ∨ A.1.1 * Q.1.1 = -(Q.1.1 * A.1.1) := by
  obtain ⟨c₁, u, _, hAu⟩ := A.2
  obtain ⟨c₂, v, _, hQv⟩ := Q.2
  rcases pauliStringMat_mul_comm_or_anticomm u v with hcomm | hanti
  · left
    rw [hAu, hQv, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, hcomm]
  · right
    rw [hAu, hQv, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, hanti,
      smul_neg, smul_neg]

private lemma natCard_pauliStabilizer_le_proj {N : ℕ}
    (Pproj : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (Q' : pauliGroup N)
    (Φ : QubitSpace N) (hΦ : Φ ≠ 0)
    (hQ'_mem : Q' ∈ pauliStabilizer (matAction Pproj Φ))
    (hcomm_iff : ∀ A : pauliGroup N,
      A.1.1 * Q'.1.1 = Q'.1.1 * A.1.1 ↔ A.1.1 * Pproj = Pproj * A.1.1)
    (hanti_Q' : ∀ A : pauliGroup N,
      A.1.1 * Q'.1.1 ≠ Q'.1.1 * A.1.1 → A.1.1 * Q'.1.1 = -(Q'.1.1 * A.1.1)) :
    Nat.card (pauliStabilizer Φ) ≤ Nat.card (pauliStabilizer (matAction Pproj Φ)) := by
  classical
  let H := pauliStabilizer Φ
  let H' := pauliStabilizer (matAction Pproj Φ)
  let Hcomm : Subgroup (pauliGroup N) :=
    { carrier := {A | A ∈ H ∧ A.1.1 * Q'.1.1 = Q'.1.1 * A.1.1}
      one_mem' := ⟨H.one_mem, by simp⟩
      mul_mem' := by
        rintro A B ⟨hA, hcA⟩ ⟨hB, hcB⟩
        refine ⟨H.mul_mem hA hB, ?_⟩
        change A.1.1 * B.1.1 * Q'.1.1 = Q'.1.1 * (A.1.1 * B.1.1)
        rw [mul_assoc, hcB, ← mul_assoc, hcA, mul_assoc]
      inv_mem' := by
        rintro A ⟨hA, hcA⟩
        refine ⟨H.inv_mem hA, ?_⟩
        have h1 : (A⁻¹).1.1 * A.1.1 = 1 := congrArg (fun x : pauliGroup N ↦ x.1.1)
          (inv_mul_cancel A)
        have h2 : A.1.1 * (A⁻¹).1.1 = 1 := congrArg (fun x : pauliGroup N ↦ x.1.1)
          (mul_inv_cancel A)
        calc (A⁻¹).1.1 * Q'.1.1
            = (A⁻¹).1.1 * (Q'.1.1 * (A.1.1 * (A⁻¹).1.1)) := by rw [h2, Matrix.mul_one]
          _ = (A⁻¹).1.1 * ((Q'.1.1 * A.1.1) * (A⁻¹).1.1) := by rw [Matrix.mul_assoc]
          _ = (A⁻¹).1.1 * ((A.1.1 * Q'.1.1) * (A⁻¹).1.1) := by rw [hcA]
          _ = ((A⁻¹).1.1 * A.1.1) * (Q'.1.1 * (A⁻¹).1.1) := by
              rw [Matrix.mul_assoc, Matrix.mul_assoc]
          _ = Q'.1.1 * (A⁻¹).1.1 := by rw [h1, Matrix.one_mul] }
  have hHcomm_le : Hcomm ≤ H' := by
    rintro A ⟨hA, hcA⟩
    rw [mem_pauliStabilizer_iff, ← LinearMap.comp_apply, ← matAction_mul,
      (hcomm_iff A).mp hcA, matAction_mul, LinearMap.comp_apply,
      (mem_pauliStabilizer_iff Φ A).mp hA]
  by_cases hall : ∀ A : H, A.1.1.1 * Q'.1.1 = Q'.1.1 * A.1.1.1
  · exact Subgroup.card_le_of_le (fun A hA ↦ hHcomm_le ⟨hA, hall ⟨A, hA⟩⟩)
  · push Not at hall
    obtain ⟨A₀, hA₀_anti⟩ := hall
    have hA₀_neg : A₀.1.1.1 * Q'.1.1 = -(Q'.1.1 * A₀.1.1.1) := hanti_Q' A₀.1 hA₀_anti
    have hQ'_not_mem : Q' ∉ H := by
      intro hQ'H
      have h1 : matAction Q'.1.1 Φ = Φ := (mem_pauliStabilizer_iff Φ Q').mp hQ'H
      have h2 : matAction A₀.1.1.1 Φ = Φ := (mem_pauliStabilizer_iff Φ A₀.1).mp A₀.2
      have hneg : Φ = -Φ := by
        calc Φ = matAction A₀.1.1.1 (matAction Q'.1.1 Φ) := by rw [h1, h2]
          _ = matAction (A₀.1.1.1 * Q'.1.1) Φ := by rw [← LinearMap.comp_apply, ← matAction_mul]
          _ = matAction (-(Q'.1.1 * A₀.1.1.1)) Φ := by rw [hA₀_neg]
          _ = -matAction (Q'.1.1 * A₀.1.1.1) Φ := by
              ext x; simp [matAction_apply]
          _ = -matAction Q'.1.1 (matAction A₀.1.1.1 Φ) := by
              rw [matAction_mul, LinearMap.comp_apply]
          _ = -Φ := by rw [h2, h1]
      have h2Φ : (2 : ℂ) • Φ = 0 := by
        ext x
        have hx := congrArg (fun v : QubitSpace N ↦ v.ofLp x) hneg
        simp only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at hx ⊢
        linear_combination hx
      exact hΦ ((smul_eq_zero.mp h2Φ).resolve_left (by norm_num))
    let f : H → Hcomm ⊕ Hcomm := fun A ↦
      if hc : A.1.1.1 * Q'.1.1 = Q'.1.1 * A.1.1.1 then
        Sum.inl ⟨A.1, A.2, hc⟩
      else
        Sum.inr ⟨A₀.1 * A.1, H.mul_mem A₀.2 A.2, by
          have hA_neg := hanti_Q' A.1 hc
          change A₀.1.1.1 * A.1.1.1 * Q'.1.1 = Q'.1.1 * (A₀.1.1.1 * A.1.1.1)
          calc A₀.1.1.1 * A.1.1.1 * Q'.1.1
              = A₀.1.1.1 * (A.1.1.1 * Q'.1.1) := Matrix.mul_assoc _ _ _
            _ = -(A₀.1.1.1 * Q'.1.1) * A.1.1.1 := by
                rw [hA_neg, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
            _ = Q'.1.1 * (A₀.1.1.1 * A.1.1.1) := by rw [hA₀_neg, neg_neg, Matrix.mul_assoc]⟩
    have hf_inj : Function.Injective f := by
      intro A₁ A₂ h
      dsimp only [f] at h
      split_ifs at h with hc1 hc2
      · have h' := Sum.inl.inj h
        exact Subtype.ext (congrArg (fun x : Hcomm ↦ x.1) h')
      · have h' := Sum.inr.inj h
        exact Subtype.ext (mul_left_cancel (congrArg (fun x : Hcomm ↦ x.1) h'))
    let g : Hcomm ⊕ Hcomm → H' := fun s ↦
      match s with
      | Sum.inl B => ⟨B.1, hHcomm_le B.2⟩
      | Sum.inr B => ⟨Q' * B.1, H'.mul_mem hQ'_mem (hHcomm_le B.2)⟩
    have hg_inj : Function.Injective g := by
      rintro (B₁ | B₁) (B₂ | B₂) h
      · dsimp only [g] at h; exact congrArg Sum.inl (Subtype.ext (congrArg (fun x : H' ↦ x.1) h))
      · exfalso
        have heq : B₁.1 = Q' * B₂.1 := congrArg (fun x : H' ↦ x.1) h
        have hQ'_eq : Q' = B₁.1 * B₂.1⁻¹ := by rw [heq]; group
        exact hQ'_not_mem (hQ'_eq ▸ H.mul_mem B₁.2.1 (H.inv_mem B₂.2.1))
      · exfalso
        have heq : Q' * B₁.1 = B₂.1 := congrArg (fun x : H' ↦ x.1) h
        have hQ'_eq : Q' = B₂.1 * B₁.1⁻¹ := by rw [← heq]; group
        exact hQ'_not_mem (hQ'_eq ▸ H.mul_mem B₂.2.1 (H.inv_mem B₁.2.1))
      · dsimp only [g] at h
        exact congrArg Sum.inr (Subtype.ext (mul_left_cancel (congrArg (fun x : H' ↦ x.1) h)))
    exact (Nat.card_le_card_of_injective f hf_inj).trans
      (Nat.card_le_card_of_injective g hg_inj)

private lemma exists_pure_branch_of_program {N : ℕ}
    (P : AdaptiveStabilizerProgram N) (Φ : QubitSpace N) (hΦ : Φ ≠ 0) :
    ∃ (Φ' : QubitSpace N) (R : Matrix (Fin N → Bool) (Fin N → Bool) ℂ),
      Φ' ≠ 0 ∧ R.PosSemidef ∧ programSemantics P (ketProj Φ) = ketProj Φ' + R ∧
        Nat.card (pauliStabilizer Φ) ≤ Nat.card (pauliStabilizer Φ') := by
  induction P generalizing Φ with
  | halt => exact ⟨Φ, 0, hΦ, Matrix.PosSemidef.zero, by simp, le_rfl⟩
  | cliff C P' ih =>
    let Φ₁ := matAction C.1.1 Φ
    have hΦ₁ : Φ₁ ≠ 0 := by
      intro hz
      have hn : ‖Φ₁‖ = ‖Φ‖ := norm_matAction_of_mem_unitaryGroup C.1.2 Φ
      rw [hz, norm_zero] at hn
      exact hΦ (norm_eq_zero.mp hn.symm)
    have hCinv : C.1⁻¹ ∈ cliffordGroup N := (cliffordGroup N).inv_mem C.2
    have hinv1 : (C.1⁻¹).1 * C.1.1 = 1 := congrArg Subtype.val (inv_mul_cancel C.1)
    let e : pauliStabilizer Φ₁ ≃ pauliStabilizer Φ :=
      { toFun := fun Q ↦
          ⟨⟨C.1⁻¹ * Q.1.1 * C.1,
              by simpa using conj_mem_pauliGroup_of_mem_cliffordGroup hCinv Q.1.2⟩, by
            rw [mem_pauliStabilizer_iff]
            have hact : matAction Q.1.1.1 (matAction C.1.1 Φ) = matAction C.1.1 Φ := Q.2
            calc matAction ((C.1⁻¹ * Q.1.1 * C.1).1) Φ
                = matAction (C.1⁻¹).1 (matAction Q.1.1.1 (matAction C.1.1 Φ)) := by
                    simp [matAction_mul, LinearMap.comp_apply]
              _ = Φ := by
                    rw [hact, ← LinearMap.comp_apply, ← matAction_mul, hinv1, matAction_one,
                      LinearMap.id_apply]⟩
        invFun := fun Q ↦
          ⟨⟨C.1 * Q.1.1 * C.1⁻¹, conj_mem_pauliGroup_of_mem_cliffordGroup C.2 Q.1.2⟩, by
            rw [mem_pauliStabilizer_iff]
            have hact : matAction Q.1.1.1 Φ = Φ := Q.2
            have hmul : (C.1 * Q.1.1 * C.1⁻¹).1 = C.1.1 * Q.1.1.1 * (C.1⁻¹).1 := rfl
            rw [hmul, matAction_mul, matAction_mul, LinearMap.comp_apply, LinearMap.comp_apply,
              ← LinearMap.comp_apply (f := matAction (C.1⁻¹).1), ← matAction_mul, hinv1,
              matAction_one, LinearMap.id_apply, hact]⟩
        left_inv := fun _ ↦ Subtype.ext (Subtype.ext (by group))
        right_inv := fun _ ↦ Subtype.ext (Subtype.ext (by group)) }
    obtain ⟨Φ', R, hΦ', hR, hsem, hcard⟩ := ih Φ₁ hΦ₁
    refine ⟨Φ', R, hΦ', hR, ?_, by rwa [← Nat.card_congr e]⟩
    rw [programSemantics_cliff, ← ketProj_matAction]
    exact hsem
  | meas Q hQ P0 P1 ih0 ih1 =>
    let Pp := pauliPlusProj Q.1.1
    let Pm := pauliMinusProj Q.1.1
    let Φp := matAction Pp Φ
    let Φm := matAction Pm Φ
    have hQ2 : Q.1.1 * Q.1.1 = 1 := pauliGroup_mul_self_of_hermitian Q hQ
    have hPpPm : Pp + Pm = 1 := by
      ext x y; simp [Pp, Pm, pauliPlusProj_def, pauliMinusProj_def]; ring
    have hsum : Φp + Φm = Φ := by
      have hlin : matAction Pp Φ + matAction Pm Φ = matAction (Pp + Pm) Φ := by
        ext x
        simp [matAction_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
      dsimp only [Φp, Φm]
      rw [hlin, hPpPm, matAction_one, LinearMap.id_apply]
    have hsem_p : Pp * ketProj Φ * Pp = ketProj Φp := by
      dsimp only [Φp, Pp]; rw [ketProj_matAction, pauliPlusProj_conjTranspose hQ]
    have hsem_m : Pm * ketProj Φ * Pm = ketProj Φm := by
      dsimp only [Φm, Pm]; rw [ketProj_matAction, pauliMinusProj_conjTranspose hQ]
    have hne_or : Φp ≠ 0 ∨ Φm ≠ 0 := by
      by_cases hp : Φp = 0
      · right; intro hm; rw [hp, hm, add_zero] at hsum; exact hΦ hsum.symm
      · left; exact hp
    rcases hne_or with hΦp | hΦm
    · have hQ_stab : Q ∈ pauliStabilizer Φp := by
        rw [mem_pauliStabilizer_iff]; dsimp only [Φp, Pp]
        rw [← LinearMap.comp_apply, ← matAction_mul, (pauliPlusProj_mul_pauli hQ2).1]
      have hcomm_iff (A : pauliGroup N) :
          A.1.1 * Q.1.1 = Q.1.1 * A.1.1 ↔ A.1.1 * Pp = Pp * A.1.1 := by
        dsimp only [Pp]
        rw [pauliPlusProj_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
          Matrix.mul_one, Matrix.one_mul]
        refine ⟨fun h ↦ by rw [h], fun h ↦ ?_⟩
        have h2 := congrArg ((2 : ℂ) • ·) h
        rw [smul_smul, smul_smul] at h2; norm_num at h2
        exact h2
      have hcard_p : Nat.card (pauliStabilizer Φ) ≤ Nat.card (pauliStabilizer Φp) :=
        natCard_pauliStabilizer_le_proj Pp Q Φ hΦ hQ_stab hcomm_iff fun A hc ↦
          (pauliGroup_comm_or_anticomm A Q).resolve_left hc
      obtain ⟨Φ', R0, hΦ', hR0, hsem0, hcard0⟩ := ih0 Φp hΦp
      refine ⟨Φ', R0 + programSemantics P1 (ketProj Φm), hΦ',
        hR0.add (programSemantics_posSemidef P1 (ketProj_posSemidef Φm)), ?_, hcard_p.trans hcard0⟩
      rw [programSemantics_meas, hsem_p, hsem_m, hsem0, add_assoc]
    · let Qneg := negPauliGroup Q
      have hQ_stab : Qneg ∈ pauliStabilizer Φm := by
        rw [mem_pauliStabilizer_iff]; dsimp only [Φm, Pm, Qneg, negPauliGroup]
        rw [← LinearMap.comp_apply, ← matAction_mul, Matrix.neg_mul,
          (pauliMinusProj_mul_pauli hQ2).1, neg_neg]
      have hcomm_iff (A : pauliGroup N) :
          A.1.1 * Qneg.1.1 = Qneg.1.1 * A.1.1 ↔ A.1.1 * Pm = Pm * A.1.1 := by
        dsimp only [Pm, Qneg, negPauliGroup]
        rw [Matrix.mul_neg, Matrix.neg_mul, neg_inj, pauliMinusProj_def, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul]
        refine ⟨fun h ↦ by rw [h], fun h ↦ ?_⟩
        have h2 := congrArg ((2 : ℂ) • ·) h
        rw [smul_smul, smul_smul] at h2; norm_num at h2
        exact h2
      have hanti_Q' (A : pauliGroup N) (hc : A.1.1 * Qneg.1.1 ≠ Qneg.1.1 * A.1.1) :
          A.1.1 * Qneg.1.1 = -(Qneg.1.1 * A.1.1) := by
        dsimp only [Qneg, negPauliGroup] at hc ⊢
        rw [Matrix.mul_neg, Matrix.neg_mul] at hc ⊢
        have hc' : A.1.1 * Q.1.1 ≠ Q.1.1 * A.1.1 := fun h ↦ hc (congrArg Neg.neg h)
        rw [(pauliGroup_comm_or_anticomm A Q).resolve_left hc', neg_neg]
      have hcard_m : Nat.card (pauliStabilizer Φ) ≤ Nat.card (pauliStabilizer Φm) :=
        natCard_pauliStabilizer_le_proj Pm Qneg Φ hΦ hQ_stab hcomm_iff hanti_Q'
      obtain ⟨Φ', R1, hΦ', hR1, hsem1, hcard1⟩ := ih1 Φm hΦm
      refine ⟨Φ', programSemantics P0 (ketProj Φp) + R1, hΦ',
        (programSemantics_posSemidef P0 (ketProj_posSemidef Φp)).add hR1, ?_,
        hcard_m.trans hcard1⟩
      rw [programSemantics_meas, hsem_p, hsem_m, hsem1]
      abel

private lemma ketProj_mul_ketProj_of_isNormalizedState {n : ℕ} {ψ : QubitSpace n}
    (hψ : IsNormalizedState ψ) :
    ketProj ψ * ketProj ψ = ketProj ψ := by
  ext x y
  rw [Matrix.mul_apply, ketProj_apply]
  have hsum :
      (∑ z : Fin n → Bool, ketProj ψ x z * ketProj ψ z y) =
        ψ.ofLp x * (ketProj ψ).trace * starRingEnd ℂ (ψ.ofLp y) := by
    simp only [ketProj_apply, Matrix.trace, Matrix.diag_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ ↦ by ring
  rw [hsum, trace_ketProj_of_isNormalizedState hψ, mul_one]

private lemma orthProj_idem {n : ℕ} {ψ : QubitSpace n} (hψ : IsNormalizedState ψ) :
    ((1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) - ketProj ψ) * (1 - ketProj ψ) =
      1 - ketProj ψ := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one,
    ketProj_mul_ketProj_of_isNormalizedState hψ]
  simp [sub_eq_add_neg, add_left_comm, add_comm]

private lemma orthProj_mul_posSemidef_trace_re_nonneg {n : ℕ} {ψ : QubitSpace n}
    (hψ : IsNormalizedState ψ) {B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hB : B.PosSemidef) :
    0 ≤ (((1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) - ketProj ψ) * B).trace.re := by
  let Qψ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := 1 - ketProj ψ
  have hQ_herm : Qψ.IsHermitian := Matrix.isHermitian_one.sub (ketProj_isHermitian ψ)
  have htr : (Qψ * B).trace = (Qψ * B * Qψᴴ).trace := by
    calc (Qψ * B).trace = ((Qψ * Qψ) * B).trace := by rw [orthProj_idem hψ]
      _ = (Qψ * (Qψ * B)).trace := by rw [Matrix.mul_assoc]
      _ = ((Qψ * B) * Qψ).trace := Matrix.trace_mul_comm Qψ (Qψ * B)
      _ = (Qψ * B * Qψᴴ).trace := by rw [hQ_herm.eq]
  have hpos : (Qψ * B * Qψᴴ).PosSemidef := hB.mul_mul_conjTranspose_same Qψ
  rw [htr, Matrix.trace, Complex.re_sum]
  exact Finset.sum_nonneg fun x _ ↦ (RCLike.nonneg_iff.mp (hpos.diag_nonneg (i := x))).1

private def sliceKet {n a : ℕ} (Φ : QubitSpace (n + a)) (z : Fin a → Bool) : QubitSpace n :=
  WithLp.toLp 2 fun x ↦ Φ.ofLp (Fin.append x z)

private lemma partialTraceRight_ketProj {n a : ℕ} (Φ : QubitSpace (n + a)) :
    partialTraceRight n a (ketProj Φ) = ∑ z : Fin a → Bool, ketProj (sliceKet Φ z) := by
  ext x y
  rw [partialTraceRight_apply, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun z _ ↦ by simp [ketProj_apply, sliceKet]

private lemma exists_tensorKet_of_ketProj_eq_partialTraceRight_add {n a : ℕ}
    {ψ : QubitSpace n} (hψ : IsNormalizedState ψ)
    {Φ : QubitSpace (n + a)} {R : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hR : R.PosSemidef) (heq : ketProj ψ = partialTraceRight n a (ketProj Φ) + R) :
    ∃ χ : QubitSpace a, Φ = tensorKet ψ χ := by
  let Qψ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := 1 - ketProj ψ
  have hQ_herm : Qψ.IsHermitian := Matrix.isHermitian_one.sub (ketProj_isHermitian ψ)
  have h0 : (Qψ * ketProj ψ).trace.re = 0 := by
    have hmul0 : Qψ * ketProj ψ = 0 := by
      dsimp only [Qψ]
      rw [Matrix.sub_mul, Matrix.one_mul, ketProj_mul_ketProj_of_isNormalizedState hψ, sub_self]
    rw [hmul0, Matrix.trace_zero, Complex.zero_re]
  have hsum0 :
      (Qψ * partialTraceRight n a (ketProj Φ)).trace.re + (Qψ * R).trace.re = 0 := by
    rw [← Complex.add_re, ← Matrix.trace_add, ← Matrix.mul_add, ← heq, h0]
  have hnn1 : 0 ≤ (Qψ * partialTraceRight n a (ketProj Φ)).trace.re :=
    orthProj_mul_posSemidef_trace_re_nonneg hψ
      (partialTraceRight_posSemidef n a (ketProj_posSemidef Φ))
  have hnn2 : 0 ≤ (Qψ * R).trace.re := orthProj_mul_posSemidef_trace_re_nonneg hψ hR
  have hpt0 : (Qψ * partialTraceRight n a (ketProj Φ)).trace.re = 0 := by linarith
  have hslice_sum :
      (∑ z : Fin a → Bool, ‖matAction Qψ (sliceKet Φ z)‖ ^ 2) = 0 := by
    have htr :
        (Qψ * partialTraceRight n a (ketProj Φ)).trace.re =
          ∑ z : Fin a → Bool, ‖matAction Qψ (sliceKet Φ z)‖ ^ 2 := by
      rw [partialTraceRight_ketProj, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [trace_mul_ketProj]
      have hsq :
          ⟪sliceKet Φ z, matAction Qψ (sliceKet Φ z)⟫_ℂ =
            ⟪matAction Qψ (sliceKet Φ z), matAction Qψ (sliceKet Φ z)⟫_ℂ := by
        conv_lhs => rw [show Qψ = 1 - ketProj ψ from rfl, ← orthProj_idem hψ]
        rw [matAction_mul, LinearMap.comp_apply, inner_matAction_right, hQ_herm.eq]
      rw [hsq]
      change RCLike.re ⟪matAction Qψ (sliceKet Φ z), matAction Qψ (sliceKet Φ z)⟫_ℂ = _
      rw [← norm_sq_eq_re_inner (𝕜 := ℂ)]
    rwa [← htr]
  have hQ_slice (z : Fin a → Bool) : matAction Qψ (sliceKet Φ z) = 0 := by
    have hsq0 : ‖matAction Qψ (sliceKet Φ z)‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hslice_sum z (Finset.mem_univ z)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  let χ : QubitSpace a := WithLp.toLp 2 fun z ↦ ⟪ψ, sliceKet Φ z⟫_ℂ
  refine ⟨χ, ?_⟩
  ext u
  let x : Fin n → Bool := fun i ↦ u (Fin.castAdd a i)
  let z : Fin a → Bool := fun j ↦ u (Fin.natAdd n j)
  have hu_eq : u = Fin.append x z := by
    change u = (splitBitEquiv n a).symm (splitBitEquiv n a u)
    exact ((splitBitEquiv n a).symm_apply_apply u).symm
  have hQ_x := congrArg (fun v : QubitSpace n ↦ v.ofLp x) (hQ_slice z)
  have hsub :
      (sliceKet Φ z).ofLp x - (matAction (ketProj ψ) (sliceKet Φ z)).ofLp x = 0 := by
    have hlin : matAction Qψ (sliceKet Φ z) =
        sliceKet Φ z - matAction (ketProj ψ) (sliceKet Φ z) := by
      ext w
      simp [Qψ, matAction_apply, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib,
        Matrix.one_apply]
    rwa [hlin, PiLp.sub_apply] at hQ_x
  have hproj : (matAction (ketProj ψ) (sliceKet Φ z)).ofLp x = ψ.ofLp x * χ.ofLp z := by
    rw [matAction_apply]
    dsimp only [χ]
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [ketProj_apply, dotProduct, Pi.star_apply, starRingEnd_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ by ring
  rw [tensorKet_apply]
  change Φ.ofLp u = ψ.ofLp x * χ.ofLp z
  have hslice_u : Φ.ofLp u = (sliceKet Φ z).ofLp x := by rw [hu_eq]; rfl
  rw [hslice_u, sub_eq_zero.mp hsub, hproj]

private def pauliStringLeft {n a : ℕ} (w : Fin (n + a) → Fin 4) : Fin n → Fin 4 :=
  fun i ↦ w (Fin.castAdd a i)

private def pauliStringRight {n a : ℕ} (w : Fin (n + a) → Fin 4) : Fin a → Fin 4 :=
  fun j ↦ w (Fin.natAdd n j)

private lemma smul_tensorMat_right {n a : ℕ} (c : ℂ)
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (B : Matrix (Fin a → Bool) (Fin a → Bool) ℂ) :
    c • tensorMat A B = tensorMat A (c • B) := by
  ext x y; simp only [Matrix.smul_apply, tensorMat_apply, smul_eq_mul]; ring

private lemma pauliStringMat_eq_tensorMat_left_right {n a : ℕ} (w : Fin (n + a) → Fin 4) :
    pauliStringMat w =
      tensorMat (pauliStringMat (pauliStringLeft w)) (pauliStringMat (pauliStringRight w)) := by
  have hw : w = Fin.append (pauliStringLeft w) (pauliStringRight w) := by
    ext k
    exact Fin.addCases (fun i ↦ by simp [pauliStringLeft]) (fun j ↦ by simp [pauliStringRight]) k
  conv_lhs => rw [hw]
  exact pauliStringMat_append (pauliStringLeft w) (pauliStringRight w)

private noncomputable def pauliGroupString {N : ℕ} (P : pauliGroup N) : Fin N → Fin 4 :=
  Classical.choose (Classical.choose_spec P.2)

private noncomputable def pauliGroupPhase {N : ℕ} (P : pauliGroup N) : ℂ :=
  Classical.choose P.2

private lemma pauliGroupPhase_mem {N : ℕ} (P : pauliGroup N) :
    pauliGroupPhase P ∈ ({1, -1, Complex.I, -Complex.I} : Set ℂ) :=
  (Classical.choose_spec (Classical.choose_spec P.2)).1

private lemma pauliGroup_val_eq {N : ℕ} (P : pauliGroup N) :
    P.1.1 = pauliGroupPhase P • pauliStringMat (pauliGroupString P) :=
  (Classical.choose_spec (Classical.choose_spec P.2)).2

private lemma pauliGroupString_eq_of_eq {N : ℕ} (P : pauliGroup N) {c : ℂ} {w : Fin N → Fin 4}
    (hP : P.1.1 = c • pauliStringMat w) :
    pauliGroupString P = w := by
  have heq : pauliGroupPhase P • pauliStringMat (pauliGroupString P) = c • pauliStringMat w :=
    (pauliGroup_val_eq P).symm.trans hP
  have hlin := Fintype.linearIndependent_iff.mp (linearIndependent_pauliStringMat N)
    (fun v ↦ (if v = pauliGroupString P then pauliGroupPhase P else 0) - (if v = w then c else 0))
    <| by
      simp only [sub_smul, ite_smul, zero_smul, Finset.sum_sub_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      exact sub_eq_zero.mpr heq
  by_contra hne
  have h0 := hlin (pauliGroupString P)
  simp only [↓reduceIte, hne, sub_zero] at h0
  have hphase := pauliGroupPhase_mem P
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hphase
  rcases hphase with h | h | h | h <;> rw [h] at h0 <;> simp at h0

private noncomputable def pauliStabilizerLeftProjHom {n a : ℕ}
    (ψ : QubitSpace n) (χ : QubitSpace a) :
    pauliStabilizer (tensorKet ψ χ) →* quotientPauliGroup n where
  toFun P := quotientPauliEquiv n (pauliStringLeft (pauliGroupString P.1))
  map_one' := by
    have h1 : pauliGroupString (1 : pauliGroup (n + a)) = 0 :=
      pauliGroupString_eq_of_eq 1 (by
        change (1 : Matrix _ _ ℂ) = (1 : ℂ) • pauliStringMat 0
        rw [one_smul, pauliStringMat_zero])
    change quotientPauliEquiv n (pauliStringLeft (pauliGroupString (1 : pauliGroup (n + a)))) = 1
    rw [h1]
    exact (quotientPauliMulEquiv n).map_one
  map_mul' P Q := by
    have hmul : (P.1 * Q.1).1.1 =
        (pauliGroupPhase P.1 * pauliGroupPhase Q.1 *
          ∏ j, pauliCocycle (pauliGroupString P.1 j) (pauliGroupString Q.1 j)) •
        pauliStringMat (fun j ↦ pauliXor (pauliGroupString P.1 j) (pauliGroupString Q.1 j)) := by
      change P.1.1.1 * Q.1.1.1 = _
      rw [pauliGroup_val_eq P.1, pauliGroup_val_eq Q.1, smul_mul_smul_comm, pauliStringMat_mul,
        smul_smul]
    have hw := pauliGroupString_eq_of_eq (P.1 * Q.1) hmul
    change quotientPauliEquiv n (pauliStringLeft (pauliGroupString (P.1 * Q.1))) =
      quotientPauliEquiv n (pauliStringLeft (pauliGroupString P.1)) *
        quotientPauliEquiv n (pauliStringLeft (pauliGroupString Q.1))
    rw [hw, ← quotientPauliEquiv_pauliXor]
    rfl

private lemma natCard_pauliStabilizer_tensorKet_le {n a : ℕ}
    {ψ : QubitSpace n} (hψ : IsNormalizedState ψ) {χ : QubitSpace a}
    (hΦ : tensorKet ψ χ ≠ 0) :
    Nat.card (pauliStabilizer (tensorKet ψ χ)) ≤ Nat.card (pauliStabilizer ψ) * 2 ^ a := by
  let πL := pauliStabilizerLeftProjHom ψ χ
  have hnorm_ψ : ‖ψ‖ = 1 := (isNormalizedState_iff ψ).mp hψ
  have hχ_ne : χ ≠ 0 := fun hχ0 ↦ hΦ (by ext u; simp [tensorKet_apply, hχ0])
  have hχ_norm_pos : 0 < ‖χ‖ := norm_pos_iff.mpr hχ_ne
  let χ_norm : QubitSpace a := ((‖χ‖⁻¹ : ℝ) : ℂ) • χ
  have hχ_norm_is : IsNormalizedState χ_norm := by
    rw [isNormalizedState_iff]
    dsimp only [χ_norm]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg χ)),
      inv_mul_cancel₀ hχ_norm_pos.ne']
  have hker_le : Nat.card πL.ker ≤ 2 ^ a := by
    obtain ⟨x₀, hx₀⟩ : ∃ x₀ : Fin n → Bool, ψ.ofLp x₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      have hψ0 : ψ = 0 := by ext x; exact hall x
      rw [hψ0, norm_zero] at hnorm_ψ
      norm_num at hnorm_ψ
    have hker_left : ∀ P : πL.ker, pauliStringLeft (pauliGroupString P.1.1) = 0 := fun P ↦
      (quotientPauliEquiv n).injective (P.2.trans (quotientPauliMulEquiv n).map_one.symm)
    let f : πL.ker → pauliStabilizer χ_norm := fun P ↦
      let v := pauliStringRight (pauliGroupString P.1.1)
      let c := pauliGroupPhase P.1.1
      have hc : c ∈ ({1, -1, Complex.I, -Complex.I} : Set ℂ) := pauliGroupPhase_mem P.1.1
      have hP_tensor :
          P.1.1.1.1 = tensorMat (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
            (c • pauliStringMat v) := by
        rw [pauliGroup_val_eq P.1.1, pauliStringMat_eq_tensorMat_left_right, hker_left P,
          pauliStringMat_zero, smul_tensorMat_right]
      have hact_χ : matAction (c • pauliStringMat v) χ = χ := by
        have hact := (mem_pauliStabilizer_iff (tensorKet ψ χ) P.1.1).mp P.1.2
        rw [hP_tensor, matAction_tensorMat_tensorKet, matAction_one, LinearMap.id_apply] at hact
        ext y
        have hxy := congrArg (fun w : QubitSpace (n + a) ↦ w.ofLp (Fin.append x₀ y)) hact
        rw [tensorKet_apply, tensorKet_apply] at hxy
        have hx1 : (fun i ↦ Fin.append x₀ y (Fin.castAdd a i)) = x₀ :=
          funext fun i ↦ Fin.append_left x₀ y i
        have hy1 : (fun j ↦ Fin.append x₀ y (Fin.natAdd n j)) = y :=
          funext fun j ↦ Fin.append_right x₀ y j
        rw [hx1, hy1] at hxy
        exact mul_left_cancel₀ hx₀ hxy
      ⟨⟨⟨c • pauliStringMat v, by
          rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
            pauliStringMat_conjTranspose, smul_mul_smul_comm, pauliStringMat_mul_self,
            pauliPhase_mul_star hc, one_smul]⟩, ⟨c, v, hc, rfl⟩⟩, by
        rw [mem_pauliStabilizer_iff]
        dsimp only [χ_norm]
        ext y
        simp only [matAction_apply, PiLp.smul_apply, smul_eq_mul]
        have hy := congrArg (fun w : QubitSpace a ↦ w.ofLp y) hact_χ
        rw [matAction_apply] at hy
        calc (∑ z, (c • pauliStringMat v) y z * (((‖χ‖⁻¹ : ℝ) : ℂ) * χ.ofLp z))
            = ((‖χ‖⁻¹ : ℝ) : ℂ) * ∑ z, (c • pauliStringMat v) y z * χ.ofLp z := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ ↦ by ring
          _ = ((‖χ‖⁻¹ : ℝ) : ℂ) * χ.ofLp y := by rw [hy]⟩
    have hf_inj : Function.Injective f := by
      intro P₁ P₂ h
      have hright :
          pauliGroupPhase P₁.1.1 • pauliStringMat (pauliStringRight (pauliGroupString P₁.1.1)) =
          pauliGroupPhase P₂.1.1 • pauliStringMat (pauliStringRight (pauliGroupString P₂.1.1)) :=
        congrArg (fun Q : pauliStabilizer χ_norm ↦ Q.1.1.1) h
      apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
      rw [pauliGroup_val_eq P₁.1.1, pauliGroup_val_eq P₂.1.1,
        pauliStringMat_eq_tensorMat_left_right, pauliStringMat_eq_tensorMat_left_right,
        hker_left P₁, hker_left P₂, pauliStringMat_zero, smul_tensorMat_right,
        smul_tensorMat_right, hright]
    exact (Nat.card_le_card_of_injective f hf_inj).trans
      (Nat.le_of_dvd (by positivity) hχ_norm_is.natCard_pauliStabilizer_dvd)
  have hrange_le : Nat.card πL.range ≤ Nat.card (pauliStabilizer ψ) := by
    let S := Finset.univ.filter fun u : Fin n → Fin 4 ↦
      statePauliFun ψ u = 1 ∨ statePauliFun ψ u = -1
    let g : πL.range → S := fun q ↦
      let P := Classical.choose q.2
      let u := pauliStringLeft (pauliGroupString P.1)
      let v := pauliStringRight (pauliGroupString P.1)
      let c := pauliGroupPhase P.1
      have hc : c ∈ ({1, -1, Complex.I, -Complex.I} : Set ℂ) := pauliGroupPhase_mem P.1
      have hact : matAction P.1.1.1 (tensorKet ψ χ) = tensorKet ψ χ :=
        (mem_pauliStabilizer_iff (tensorKet ψ χ) P.1).mp P.2
      have hP_tensor :
          P.1.1.1 = tensorMat (pauliStringMat u) (c • pauliStringMat v) := by
        rw [pauliGroup_val_eq P.1, pauliStringMat_eq_tensorMat_left_right, smul_tensorMat_right]
      have hinner :
          ⟪tensorKet ψ χ, tensorKet ψ χ⟫_ℂ =
            ⟪matAction (pauliStringMat u) ψ, ψ⟫_ℂ *
              ⟪matAction (c • pauliStringMat v) χ, χ⟫_ℂ := by
        calc ⟪tensorKet ψ χ, tensorKet ψ χ⟫_ℂ
            = ⟪tensorKet (matAction (pauliStringMat u) ψ) (matAction (c • pauliStringMat v) χ),
                tensorKet ψ χ⟫_ℂ := by
                rw [← matAction_tensorMat_tensorKet, ← hP_tensor, hact]
          _ = ⟪matAction (pauliStringMat u) ψ, ψ⟫_ℂ *
                ⟪matAction (c • pauliStringMat v) χ, χ⟫_ℂ := inner_tensorKet _ _ _ _
      have hnorm_eq :
          ‖χ‖ ^ 2 =
            ‖⟪ψ, matAction (pauliStringMat u) ψ⟫_ℂ‖ *
              ‖⟪χ, matAction (c • pauliStringMat v) χ⟫_ℂ‖ := by
        have hn1 : ‖⟪tensorKet ψ χ, tensorKet ψ χ⟫_ℂ‖ = ‖χ‖ ^ 2 := by
          rw [inner_self_eq_norm_sq_to_K]; simp [norm_tensorKet, hnorm_ψ]
        rw [← hn1, hinner, norm_mul, ← inner_conj_symm ψ, ← inner_conj_symm χ,
          RCLike.norm_conj, RCLike.norm_conj]
      have hcs_u : ‖⟪ψ, matAction (pauliStringMat u) ψ⟫_ℂ‖ ≤ 1 := by
        calc ‖⟪ψ, matAction (pauliStringMat u) ψ⟫_ℂ‖
            ≤ ‖ψ‖ * ‖matAction (pauliStringMat u) ψ‖ := norm_inner_le_norm _ _
          _ = 1 := by
              rw [norm_matAction_of_mem_unitaryGroup (pauliStringMat_mem_unitaryGroup u),
                hnorm_ψ, mul_one]
      have hcs_v : ‖⟪χ, matAction (c • pauliStringMat v) χ⟫_ℂ‖ ≤ ‖χ‖ ^ 2 := by
        calc ‖⟪χ, matAction (c • pauliStringMat v) χ⟫_ℂ‖
            ≤ ‖χ‖ * ‖matAction (c • pauliStringMat v) χ‖ := norm_inner_le_norm _ _
          _ = ‖χ‖ ^ 2 := by
              rw [norm_matAction_of_mem_unitaryGroup (pauliPhase_smul_mem_unitaryGroup hc v), sq]
      have hu_norm_one : ‖⟪ψ, matAction (pauliStringMat u) ψ⟫_ℂ‖ = 1 := by
        have hχ_sq_pos : 0 < ‖χ‖ ^ 2 := sq_pos_of_pos hχ_norm_pos
        nlinarith [norm_nonneg (⟪ψ, matAction (pauliStringMat u) ψ⟫_ℂ),
          norm_nonneg (⟪χ, matAction (c • pauliStringMat v) χ⟫_ℂ)]
      have him0 : (⟪ψ, matAction (pauliStringMat u) ψ⟫_ℂ).im = 0 := by
        have hreal : (statePauliFun ψ u : ℂ) = ⟪ψ, matAction (pauliStringMat u) ψ⟫_ℂ := by
          rw [statePauliFun_ofReal_eq_trace, trace_ketProj_mul]
        rw [← hreal, Complex.ofReal_im]
      have hre_sq : (statePauliFun ψ u) ^ 2 = 1 := by
        have hnorm_sq : ‖⟪ψ, matAction (pauliStringMat u) ψ⟫_ℂ‖ ^ 2 = 1 := by
          rw [hu_norm_one, one_pow]
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, him0, mul_zero, add_zero,
          ← sq, ← statePauliFun_eq_re_inner] at hnorm_sq
        exact hnorm_sq
      have hpm : statePauliFun ψ u = 1 ∨ statePauliFun ψ u = -1 := by
        have hfac : (statePauliFun ψ u - 1) * (statePauliFun ψ u + 1) = 0 := by
          linear_combination hre_sq
        rcases mul_eq_zero.mp hfac with h1 | h1
        · exact Or.inl (sub_eq_zero.mp h1)
        · exact Or.inr (eq_neg_of_add_eq_zero_left h1)
      ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpm⟩⟩
    have hg_inj : Function.Injective g := by
      intro q₁ q₂ h
      have hu_eq :
          pauliStringLeft (pauliGroupString (Classical.choose q₁.2).1) =
          pauliStringLeft (pauliGroupString (Classical.choose q₂.2).1) :=
        congrArg Subtype.val h
      apply Subtype.ext
      rw [← Classical.choose_spec q₁.2, ← Classical.choose_spec q₂.2]
      exact congrArg (quotientPauliEquiv n) hu_eq
    have hle_S : Nat.card πL.range ≤ statePauliOneCount ψ := by
      rw [statePauliOneCount_def, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
      exact Nat.card_le_card_of_injective g hg_inj
    rwa [statePauliOneCount_eq_natCard_pauliStabilizer hψ] at hle_S
  have hprod :
      Nat.card (pauliStabilizer (tensorKet ψ χ)) = Nat.card πL.ker * Nat.card πL.range := by
    rw [← Subgroup.card_mul_index πL.ker, Subgroup.index,
      Nat.card_congr (QuotientGroup.quotientKerEquivRange πL).toEquiv]
  rw [hprod, mul_comm]
  exact Nat.mul_le_mul hrange_le hker_le

private lemma pauliZString_apply {m : ℕ} (z : Fin m → ZMod 2) (i : Fin m) :
    pauliZString z i = if z i = 0 then 0 else 3 := by rfl

private lemma matAction_pauliZString_ketZero {m : ℕ} (z : Fin m → ZMod 2) :
    matAction (pauliStringMat (pauliZString z)) (ketZero m) = ketZero m := by
  ext x
  rw [matAction_apply, ketZero_apply]
  have hzero_only :
      (∑ y : Fin m → Bool, pauliStringMat (pauliZString z) x y * (ketZero m).ofLp y) =
        pauliStringMat (pauliZString z) x (fun _ ↦ false) := by
    rw [Finset.sum_eq_single (fun _ ↦ false)]
    · simp [ketZero_apply]
    · intro y _ hy; simp [ketZero_apply, hy]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hzero_only, pauliStringMat_def, piKronecker_apply]
  by_cases hx : x = fun _ ↦ false
  · subst hx
    simp only [↓reduceIte]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    by_cases hzi : z i = 0 <;> simp [pauliZString_apply, pauliSingleMat_def, hzi]
  · simp only [hx, ↓reduceIte]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ false := by
      by_contra hall; push Not at hall; exact hx (funext hall)
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    by_cases hzi : z i = 0 <;> simp [pauliZString_apply, pauliSingleMat_def, hzi, hi]

private def reindexQubitSpace {N₁ N₂ : ℕ} (hN : N₁ = N₂) (Φ : QubitSpace N₁) : QubitSpace N₂ :=
  WithLp.toLp 2 fun x : Fin N₂ → Bool ↦ Φ.ofLp (x ∘ Fin.cast hN)

private lemma natCard_pauliStabilizer_reindexQubitSpace {N₁ N₂ : ℕ} (hN : N₁ = N₂)
    (Φ : QubitSpace N₁) :
    Nat.card (pauliStabilizer (reindexQubitSpace hN Φ)) = Nat.card (pauliStabilizer Φ) := by
  subst hN; rfl

/-- State stabilizer nullity lower bound for magic-state cost:
$v_s(|\psi\rangle) \le w_s(|\psi\rangle\langle\psi|)$ for every normalized pure state
$|\psi\rangle$. -/
theorem stateStabilizerNullity_le_magicStateCost {n : ℕ} {ψ : QubitSpace n}
    (hψ : IsNormalizedState ψ) :
    (stateStabilizerNullity ψ : WithTop ℝ) ≤ (magicStateCost (ketProj ψ)).map Nat.cast := by
  cases hs : magicStateCost (ketProj ψ) with
  | top => simp
  | coe s =>
    rw [WithTop.map_coe, WithTop.coe_le_coe]
    obtain ⟨m, a, hN, P, hP⟩ := exists_stabilizerProgramOut_of_magicStateCost_eq_coe hs
    let Φ₀ : QubitSpace (m + s) := tensorKet (ketZero m) (tStatePow s)
    have hΦ₀_norm : IsNormalizedState Φ₀ :=
      isNormalizedState_tensorKet (isNormalizedState_ketZero m) (isNormalizedState_tStatePow s)
    have hΦ₀_ne : Φ₀ ≠ 0 := by
      intro hz
      have hn := (isNormalizedState_iff Φ₀).mp hΦ₀_norm
      rw [hz, norm_zero] at hn; norm_num at hn
    have hΦ₀_stab : 2 ^ m ≤ Nat.card (pauliStabilizer Φ₀) := by
      let f : (Fin m → ZMod 2) → pauliStabilizer Φ₀ := fun z ↦
        let w : Fin (m + s) → Fin 4 := Fin.append (pauliZString z) 0
        ⟨⟨pauliStringUnitary w, pauliStringUnitary_mem_pauliGroup w⟩, by
          rw [mem_pauliStabilizer_iff]; dsimp only [Φ₀]
          change matAction (pauliStringMat w) (tensorKet (ketZero m) (tStatePow s)) = _
          rw [pauliStringMat_append, pauliStringMat_zero, matAction_tensorMat_tensorKet,
            matAction_one, LinearMap.id_apply, matAction_pauliZString_ketZero]⟩
      have hf_inj : Function.Injective f := by
        intro z₁ z₂ h
        have hw_eq :
            pauliStringMat (Fin.append (pauliZString z₁) (0 : Fin s → Fin 4)) =
            pauliStringMat (Fin.append (pauliZString z₂) (0 : Fin s → Fin 4)) :=
          congrArg (fun R : pauliStabilizer Φ₀ ↦ R.1.1.1) h
        have hlin := Fintype.linearIndependent_iff.mp
          (linearIndependent_pauliStringMat (m + s))
          (fun w ↦ (if w = Fin.append (pauliZString z₁) 0 then (1 : ℂ) else 0) -
            (if w = Fin.append (pauliZString z₂) 0 then (1 : ℂ) else 0)) <| by
          simp only [sub_smul, ite_smul, zero_smul, one_smul, Finset.sum_sub_distrib,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          exact sub_eq_zero.mpr hw_eq
        have happ : Fin.append (pauliZString z₁) (0 : Fin s → Fin 4) =
            Fin.append (pauliZString z₂) (0 : Fin s → Fin 4) := by
          by_contra hne
          have h0 := hlin (Fin.append (pauliZString z₁) 0)
          simp only [↓reduceIte, hne, sub_zero, one_ne_zero] at h0
        ext i
        have hi := congrFun happ (Fin.castAdd s i)
        simp only [Fin.append_left] at hi
        by_cases h1 : z₁ i = 0 <;> by_cases h2 : z₂ i = 0
        · rw [h1, h2]
        · simp [pauliZString_apply, h1, h2] at hi
        · simp [pauliZString_apply, h1, h2] at hi
        · have hv1 : (z₁ i).val = 1 := by
            have hlt := (z₁ i).val_lt
            have hne0 : (z₁ i).val ≠ 0 := fun hz ↦ h1 ((ZMod.val_eq_zero _).mp hz)
            omega
          have hv2 : (z₂ i).val = 1 := by
            have hlt := (z₂ i).val_lt
            have hne0 : (z₂ i).val ≠ 0 := fun hz ↦ h2 ((ZMod.val_eq_zero _).mp hz)
            omega
          exact ZMod.val_injective 2 (hv1.trans hv2.symm)
      have hcard_z : Nat.card (Fin m → ZMod 2) = 2 ^ m := by
        rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]
      rw [← hcard_z]
      exact Nat.card_le_card_of_injective f hf_inj
    obtain ⟨Φ', R, hΦ'_ne, hR, hsem, hcard_branch⟩ := exists_pure_branch_of_program P Φ₀ hΦ₀_ne
    let Φ'' : QubitSpace (n + a) := reindexQubitSpace hN Φ'
    let R' : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
      partialTraceRight n a (R.submatrix (fun x ↦ x ∘ Fin.cast hN) (fun x ↦ x ∘ Fin.cast hN))
    have hR' : R'.PosSemidef := partialTraceRight_posSemidef n a (hR.submatrix _)
    have hpt_eq : ketProj ψ = partialTraceRight n a (ketProj Φ'') + R' := by
      rw [← hP, stabilizerProgramOut_def, magicInitState_def, ← ketProj_tensorKet]
      change partialTraceRight n a
        ((programSemantics P (ketProj Φ₀)).submatrix
          (fun x ↦ x ∘ Fin.cast hN) (fun x ↦ x ∘ Fin.cast hN)) = _
      rw [hsem]
      ext x y
      rw [partialTraceRight_apply, Matrix.add_apply, partialTraceRight_apply]
      simp [Φ'', reindexQubitSpace, R', ketProj_apply, Finset.sum_add_distrib]
    obtain ⟨χ, hΦ''_eq⟩ := exists_tensorKet_of_ketProj_eq_partialTraceRight_add hψ hR' hpt_eq
    have hΦ''_ne : Φ'' ≠ 0 := by
      intro hz
      apply hΦ'_ne
      ext u
      have hu := congrArg (fun v : QubitSpace (n + a) ↦ v.ofLp (u ∘ Fin.cast hN.symm)) hz
      dsimp only [Φ'', reindexQubitSpace] at hu
      have hcomp : (u ∘ Fin.cast hN.symm) ∘ Fin.cast hN = u := by ext i; simp
      rwa [hcomp] at hu
    have hstab_bound : Nat.card (pauliStabilizer Φ'') ≤ Nat.card (pauliStabilizer ψ) * 2 ^ a := by
      rw [hΦ''_eq] at hΦ''_ne ⊢
      exact natCard_pauliStabilizer_tensorKet_le hψ hΦ''_ne
    have h2m_le : 2 ^ m ≤ Nat.card (pauliStabilizer ψ) * 2 ^ a := by
      calc 2 ^ m ≤ Nat.card (pauliStabilizer Φ₀) := hΦ₀_stab
        _ ≤ Nat.card (pauliStabilizer Φ') := hcard_branch
        _ = Nat.card (pauliStabilizer Φ'') := (natCard_pauliStabilizer_reindexQubitSpace hN Φ').symm
        _ ≤ Nat.card (pauliStabilizer ψ) * 2 ^ a := hstab_bound
    have h2n_le : 2 ^ n ≤ statePauliOneCount ψ * 2 ^ s := by
      have hmul := Nat.mul_le_mul_right (2 ^ s) h2m_le
      rw [← pow_add, hN, pow_add] at hmul
      have hrearr :
          Nat.card (pauliStabilizer ψ) * 2 ^ a * 2 ^ s =
            (statePauliOneCount ψ * 2 ^ s) * 2 ^ a := by
        rw [statePauliOneCount_eq_natCard_pauliStabilizer hψ]
        ring
      rw [hrearr] at hmul
      exact Nat.le_of_mul_le_mul_right hmul (by positivity)
    have hcount_pos : (0 : ℝ) < statePauliOneCount ψ := by
      rw [statePauliOneCount_eq_natCard_pauliStabilizer hψ]
      exact Nat.cast_pos.mpr Nat.card_pos
    have hreal_le : (2 : ℝ) ^ n ≤ (statePauliOneCount ψ : ℝ) * (2 : ℝ) ^ s := by
      have hcast := (Nat.cast_le (α := ℝ)).mpr h2n_le
      push_cast at hcast
      exact hcast
    have hlog :
        (n : ℝ) ≤ Real.logb 2 (statePauliOneCount ψ : ℝ) + (s : ℝ) := by
      calc (n : ℝ)
          = Real.logb 2 ((2 : ℝ) ^ n) := by
              rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
        _ ≤ Real.logb 2 ((statePauliOneCount ψ : ℝ) * (2 : ℝ) ^ s) :=
              Real.logb_le_logb_of_le (by norm_num) (by positivity) hreal_le
        _ = Real.logb 2 (statePauliOneCount ψ : ℝ) + Real.logb 2 ((2 : ℝ) ^ s) :=
              Real.logb_mul hcount_pos.ne' (pow_ne_zero _ (by norm_num))
        _ = Real.logb 2 (statePauliOneCount ψ : ℝ) + (s : ℝ) := by
              rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    rw [stateStabilizerNullity_def]
    linarith

/-- State stabilizer nullity lower bound with ancilla qubits: for every $n$-qubit unitary $U$
and every $(t + n)$-qubit stabilizer state $|\phi\rangle$,
$v_s((I_{2^t} \otimes U)|\phi\rangle) \le t(U)$. -/
theorem stateStabilizerNullity_tensor_le_tCount {n t : ℕ}
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) {φ : QubitSpace (t + n)}
    (hφ : IsStabilizerState φ) :
    (stateStabilizerNullity
      (matAction (tensorMat (1 : Matrix (Fin t → Bool) (Fin t → Bool) ℂ) U.1) φ) :
      WithTop ℝ) ≤ (tCount U).map (Nat.cast : ℕ → ℝ) := by
  let U_ext : Matrix.unitaryGroup (Fin (t + n) → Bool) ℂ :=
    ⟨tensorMat (1 : Matrix (Fin t → Bool) (Fin t → Bool) ℂ) U.1,
      tensorMat_mem_unitaryGroup (Submonoid.one_mem _) U.2⟩
  have hnorm_φ : IsNormalizedState φ := hφ.isNormalizedState
  have hnorm_out : IsNormalizedState (matAction U_ext.1 φ) :=
    isNormalizedState_matAction_of_mem_unitaryGroup U_ext.2 hnorm_φ
  obtain ⟨C, hC, rfl⟩ := hφ
  have hact :
      matAction (tensorMat (1 : Matrix (Fin t → Bool) (Fin t → Bool) ℂ) U.1)
        (matAction C.1 (ketZero (t + n))) =
      matAction (U_ext * C).1 (ketZero (t + n)) := by
    change matAction U_ext.1 (matAction C.1 (ketZero (t + n))) =
      matAction (U_ext.1 * C.1) (ketZero (t + n))
    rw [matAction_mul, LinearMap.comp_apply]
  have hcost_le : magicStateCost (ketProj (matAction (U_ext * C).1 (ketZero (t + n)))) ≤ tCount U :=
    calc magicStateCost (ketProj (matAction (U_ext * C).1 (ketZero (t + n))))
        ≤ tCount (U_ext * C) := magicStateCost_ketProj_matAction_le_tCount (U_ext * C)
      _ = tCount U_ext := tCount_mul_right_of_mem_cliffordGroup U_ext hC
      _ ≤ tCount U := tCount_tensorMat_one_left U
  have h1 :
      (stateStabilizerNullity (matAction (U_ext * C).1 (ketZero (t + n))) : WithTop ℝ) ≤
        (magicStateCost (ketProj (matAction (U_ext * C).1 (ketZero (t + n))))).map
          (Nat.cast : ℕ → ℝ) :=
    stateStabilizerNullity_le_magicStateCost (hact ▸ hnorm_out)
  have h2 :
      (magicStateCost (ketProj (matAction (U_ext * C).1 (ketZero (t + n))))).map
        (Nat.cast : ℕ → ℝ) ≤ (tCount U).map (Nat.cast : ℕ → ℝ) := by
    cases h_tc : tCount U with
    | top => simp
    | coe k =>
      rw [h_tc] at hcost_le
      cases h_mc : magicStateCost (ketProj (matAction (U_ext * C).1 (ketZero (t + n)))) with
      | top => rw [h_mc] at hcost_le; exact absurd hcost_le (by simp)
      | coe m =>
        rw [h_mc] at hcost_le
        simp only [WithTop.map_coe, WithTop.coe_le_coe, Nat.cast_le] at hcost_le ⊢
        exact hcost_le
  rw [hact]
  exact h1.trans h2

end MagicStateCostLowerBounds

end Papers.arxiv_2103_09999
