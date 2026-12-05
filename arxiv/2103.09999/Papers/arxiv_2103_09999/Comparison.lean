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

public import Papers.arxiv_2103_09999.StabilizerNullity
public import Mathlib.LinearAlgebra.Matrix.IsDiag

import Mathlib.GroupTheory.Index

/-!
# Comparison Between Unitary and State Stabilizer Nullity

Formalization of Section 4.2 of Jiaqing Jiang and Xin Wang,
"Lower bound for the T count via unitary stabilizer nullity", `arXiv:2103.09999v2`:

1. **Comparison between unitary and state stabilizer nullity**
   (`stateStabilizerNullity_le_unitaryStabilizerNullity`,
   `iSup_stateStabilizerNullity_le_unitaryStabilizerNullity`,
   `stateStabilizerNullity_eq_unitaryStabilizerNullity_iff`,
   `iSup_stateStabilizerNullity_eq_unitaryStabilizerNullity_iff`): proof that
   $v_s(U|\psi\rangle) \le v(U)$ for every $n$-qubit stabilizer state $|\psi\rangle$, together
   with the exact equality characterization in terms of $\pm 1$ Pauli expectations and the
   projective Pauli product decomposition
   $C\{I, Z\}^{\otimes n}C^\dagger \times \mathcal{P}_{U^\dagger} = \mathcal{P}_n$.
2. **Entrywise modulus operator of Pauli strings** (`pauliAbsSupportMat`,
   `pauliAbsSupportMat_mem_range_pauliXString`): replacement of entries of $\sigma_{\mathbf{u}}$
   by their complex moduli yields an $X$-type Pauli string in $\{I, X\}^{\otimes n}$.
3. **Diagonal unitary analysis on $|+\rangle^{\otimes n}$**
   (`diagonal_statePauliFun_ketPlus_eq_pm_one_iff`,
   `diagonal_quotientPauliX_mul_unitaryPauliSubgroup`): characterization of $\pm 1$ expectations
   of $U|+\rangle^{\otimes n}$ for diagonal unitaries $U$ and the decomposition
   $\mathcal{P}_X \cdot \mathcal{P}_{U^\dagger} = \mathcal{P}_n$.
4. **Equality of unitary and state stabilizer nullity for diagonal unitaries**
   (`diagonal_stateStabilizerNullity_ketPlus_eq_unitaryStabilizerNullity`,
   `diagonal_unitaryStabilizerNullity_eq_iSup`,
   `diagonal_stateStabilizerNullity_ketPlus_eq_iSup_subtype`,
   `isGreatest_diagonal_stateStabilizerNullity_ketPlus`,
   `diagonal_stateStabilizerNullity_ketPlus_eq`):
   proof that $v(U) = \max_{C \in \mathcal{C}_n} v_s(U C|0\rangle^{\otimes n}) =
   v_s(U|+\rangle^{\otimes n})$ for every diagonal $n$-qubit unitary $U$.

## Main declarations

- `Papers.arxiv_2103_09999.cliffordProjectiveConjHom`: conjugation homomorphism on
  `quotientPauliGroup n` induced by a Clifford unitary.
- `Papers.arxiv_2103_09999.stateStabilizerNullity_le_unitaryStabilizerNullity`,
  `Papers.arxiv_2103_09999.iSup_stateStabilizerNullity_le_unitaryStabilizerNullity`,
  `Papers.arxiv_2103_09999.stateStabilizerNullity_eq_unitaryStabilizerNullity_iff`,
  `Papers.arxiv_2103_09999.iSup_stateStabilizerNullity_eq_unitaryStabilizerNullity_iff`:
  dominance of unitary stabilizer nullity over state stabilizer nullity and equality criteria.
- `Papers.arxiv_2103_09999.pauliAbsSupportMat`,
  `Papers.arxiv_2103_09999.pauliAbsSupportMat_mem_range_pauliXString`: entrywise modulus
  operator of a Pauli string and its $X$-type characterization.
- `Papers.arxiv_2103_09999.diagonal_statePauliFun_ketPlus_eq_pm_one_iff`,
  `Papers.arxiv_2103_09999.diagonal_quotientPauliX_mul_unitaryPauliSubgroup`: diagonal unitary
  expectations on $|+\rangle^{\otimes n}$ and projective Pauli product decomposition.
- `Papers.arxiv_2103_09999.diagonal_stateStabilizerNullity_ketPlus_eq_unitaryStabilizerNullity`,
  `Papers.arxiv_2103_09999.diagonal_unitaryStabilizerNullity_eq_iSup`,
  `Papers.arxiv_2103_09999.diagonal_stateStabilizerNullity_ketPlus_eq_iSup_subtype`,
  `Papers.arxiv_2103_09999.isGreatest_diagonal_stateStabilizerNullity_ketPlus`,
  `Papers.arxiv_2103_09999.diagonal_stateStabilizerNullity_ketPlus_eq`: equality of state and
  unitary stabilizer nullities for diagonal unitaries.

## Source correspondence

- `final-version-0202.tex` (`arXiv:2103.09999v2`, Section 4.2,
  ``):
  - ``, ``, ``:
    `stateStabilizerNullity_le_unitaryStabilizerNullity`,
    `iSup_stateStabilizerNullity_le_unitaryStabilizerNullity`,
    `stateStabilizerNullity_eq_unitaryStabilizerNullity_iff`,
    `iSup_stateStabilizerNullity_eq_unitaryStabilizerNullity_iff`.
  - ``: `pauliAbsSupportMat`, `pauliAbsSupportMat_mem_range_pauliXString`.
  - ``: `diagonal_statePauliFun_ketPlus_eq_pm_one_iff`.
  - ``: `diagonal_quotientPauliX_mul_unitaryPauliSubgroup`.
  - `` and Corollary (``):
    `diagonal_stateStabilizerNullity_ketPlus_eq_unitaryStabilizerNullity`,
    `diagonal_unitaryStabilizerNullity_eq_iSup`,
    `diagonal_stateStabilizerNullity_ketPlus_eq_iSup_subtype`,
    `isGreatest_diagonal_stateStabilizerNullity_ketPlus`,
    `diagonal_stateStabilizerNullity_ketPlus_eq`.

-/

public section

open scoped ComplexOrder InnerProductSpace Kronecker Matrix Pointwise
open PaperLib PaperLib.QuantumInformation

namespace Papers.arxiv_2103_09999

section SubgroupProductCardinality

private lemma subgroup_card_mul_card_eq_iff {G : Type*} [Group G] [Finite G] (A B : Subgroup G) :
    Nat.card A * Nat.card B = Nat.card G * Nat.card (A ⊓ B : Subgroup G) ↔
      ∀ q : G, ∃ a ∈ A, ∃ b ∈ B, a * b = q := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  rw [subgroup_card_mul_card_eq_card_mul_card_inf A B]
  have hinf_pos : 0 < Nat.card (A ⊓ B : Subgroup G) := Nat.card_pos
  rw [Nat.mul_left_inj (Nat.ne_of_gt hinf_pos), Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  let prodSet : Set G := (A : Set G) * (B : Set G)
  constructor
  · intro hcard q
    have huniv : (Finset.univ.filter fun x : G ↦ x ∈ prodSet) = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      rw [← Fintype.card_subtype]
      exact hcard
    have hmem : q ∈ Finset.univ.filter fun x : G ↦ x ∈ prodSet := by
      rw [huniv]
      exact Finset.mem_univ q
    simpa [prodSet, Set.mem_mul] using (Finset.mem_filter.mp hmem).2
  · intro hall
    have huniv : (Finset.univ.filter fun x : G ↦ x ∈ prodSet) = Finset.univ := by
      ext q
      simp [prodSet, Set.mem_mul, hall q]
    rw [Fintype.card_subtype, huniv, Finset.card_univ]

end SubgroupProductCardinality

section CliffordProjectiveConjugation

/-- Conjugation homomorphism on `quotientPauliGroup n` induced by a Clifford unitary
`C ∈ cliffordGroup n`. -/
@[expose]
noncomputable def cliffordProjectiveConjHom {n : ℕ}
    {C : Matrix.unitaryGroup (Fin n → Bool) ℂ} (hC : C ∈ cliffordGroup n) :
    quotientPauliGroup n →* quotientPauliGroup n where
  toFun q :=
    ⟨projectiveUnitaryMk n C * q.1 * (projectiveUnitaryMk n C)⁻¹,
      (mem_cliffordGroup_iff_projective_conj_mem C).mp hC q.1 q.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' q₁ q₂ := Subtype.ext (by
    change projectiveUnitaryMk n C * (q₁.1 * q₂.1) * (projectiveUnitaryMk n C)⁻¹ =
      (projectiveUnitaryMk n C * q₁.1 * (projectiveUnitaryMk n C)⁻¹) *
        (projectiveUnitaryMk n C * q₂.1 * (projectiveUnitaryMk n C)⁻¹)
    group)

/-- Definitional expansion of `cliffordProjectiveConjHom`. -/
lemma cliffordProjectiveConjHom_def {n : ℕ}
    {C : Matrix.unitaryGroup (Fin n → Bool) ℂ} (hC : C ∈ cliffordGroup n)
    (q : quotientPauliGroup n) :
    cliffordProjectiveConjHom hC q =
      ⟨projectiveUnitaryMk n C * q.1 * (projectiveUnitaryMk n C)⁻¹,
        (mem_cliffordGroup_iff_projective_conj_mem C).mp hC q.1 q.2⟩ := by rfl

/-- Underlying projective unitary of `cliffordProjectiveConjHom hC q`. -/
@[simp, grind =]
lemma cliffordProjectiveConjHom_apply {n : ℕ}
    {C : Matrix.unitaryGroup (Fin n → Bool) ℂ} (hC : C ∈ cliffordGroup n)
    (q : quotientPauliGroup n) :
    (cliffordProjectiveConjHom hC q).1 =
      projectiveUnitaryMk n C * q.1 * (projectiveUnitaryMk n C)⁻¹ := by rfl

private lemma cliffordProjectiveConjHom_injective {n : ℕ}
    {C : Matrix.unitaryGroup (Fin n → Bool) ℂ} (hC : C ∈ cliffordGroup n) :
    Function.Injective (cliffordProjectiveConjHom hC) := by
  intro q₁ q₂ hq
  have h1 : projectiveUnitaryMk n C * q₁.1 * (projectiveUnitaryMk n C)⁻¹ =
      projectiveUnitaryMk n C * q₂.1 * (projectiveUnitaryMk n C)⁻¹ :=
    congrArg Subtype.val hq
  apply Subtype.ext
  calc
    q₁.1 = (projectiveUnitaryMk n C)⁻¹ *
        (projectiveUnitaryMk n C * q₁.1 * (projectiveUnitaryMk n C)⁻¹) *
        projectiveUnitaryMk n C := by group
    _ = (projectiveUnitaryMk n C)⁻¹ *
        (projectiveUnitaryMk n C * q₂.1 * (projectiveUnitaryMk n C)⁻¹) *
        projectiveUnitaryMk n C := by rw [h1]
    _ = q₂.1 := by group

private lemma mem_map_cliffordProjectiveConjHom_quotientPauliZSubgroup_iff {n : ℕ}
    {C : Matrix.unitaryGroup (Fin n → Bool) ℂ} (hC : C ∈ cliffordGroup n)
    (q : quotientPauliGroup n) :
    q ∈ (quotientPauliZSubgroup n).map (cliffordProjectiveConjHom hC) ↔
      ∃ z : Fin n → ZMod 2,
        projectiveUnitaryMk n C * (quotientPauliEquiv n (pauliZString z)).1 *
          (projectiveUnitaryMk n C)⁻¹ = q.1 := by
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨r, ⟨P, ⟨z, rfl⟩, rfl⟩, hq⟩
    refine ⟨z, ?_⟩
    exact congrArg Subtype.val hq
  · rintro ⟨z, hz⟩
    refine ⟨quotientPauliEquiv n (pauliZString z),
      ⟨pauliZUnitary z, ⟨z, rfl⟩, rfl⟩, Subtype.ext hz⟩

private lemma natCard_map_cliffordProjectiveConjHom_quotientPauliZSubgroup {n : ℕ}
    {C : Matrix.unitaryGroup (Fin n → Bool) ℂ} (hC : C ∈ cliffordGroup n) :
    Nat.card ((quotientPauliZSubgroup n).map (cliffordProjectiveConjHom hC)) = 2 ^ n := by
  rw [Subgroup.card_map_of_injective (cliffordProjectiveConjHom_injective hC),
    natCard_quotientPauliZSubgroup]

private noncomputable instance finite_quotientPauliGroup (n : ℕ) :
    Finite (quotientPauliGroup n) :=
  Nat.finite_of_card_ne_zero (by rw [natCard_quotientPauliGroup]; positivity)

end CliffordProjectiveConjugation

section ComparisonNullity

private noncomputable def zConjPauliSet {n : ℕ}
    (U C : Matrix.unitaryGroup (Fin n → Bool) ℂ) : Finset (Fin n → Fin 4) :=
  by
    classical
    exact Finset.univ.filter fun u : Fin n → Fin 4 ↦
      ∃ z : Fin n → ZMod 2,
        C.1ᴴ * U.1ᴴ * pauliStringMat u * U.1 * C.1 = pauliStringMat (pauliZString z) ∨
          C.1ᴴ * U.1ᴴ * pauliStringMat u * U.1 * C.1 = -pauliStringMat (pauliZString z)

private noncomputable def statePauliPmOneSet {n : ℕ} (ψ : QubitSpace n) :
    Finset (Fin n → Fin 4) :=
  by
    classical
    exact Finset.univ.filter fun u : Fin n → Fin 4 ↦
      statePauliFun ψ u = 1 ∨ statePauliFun ψ u = -1

private lemma card_statePauliPmOneSet {n : ℕ} (ψ : QubitSpace n) :
    (statePauliPmOneSet ψ).card = statePauliOneCount ψ := by
  rw [statePauliPmOneSet, statePauliOneCount_def]

private lemma mem_zConjPauliSet_iff_projective {n : ℕ}
    (U C : Matrix.unitaryGroup (Fin n → Bool) ℂ) (u : Fin n → Fin 4) :
    u ∈ zConjPauliSet U C ↔
      ∃ z : Fin n → ZMod 2,
        projectiveUnitaryMk n ((U * C)⁻¹ * pauliStringUnitary u * (U * C)) =
          (quotientPauliEquiv n (pauliZString z)).1 := by
  classical
  simp only [zConjPauliSet, Finset.mem_filter, Finset.mem_univ, true_and]
  have hUC_inv : ((U * C)⁻¹).1 = C.1ᴴ * U.1ᴴ := by
    change star (U.1 * C.1) = C.1ᴴ * U.1ᴴ
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul]
  constructor
  · rintro ⟨z, hpm⟩
    refine ⟨z, ?_⟩
    rcases hpm with hpos | hneg
    · congr 1
      ext x y
      change (((U * C)⁻¹).1 * (pauliStringUnitary u).1 * (U * C).1) x y =
        (pauliStringUnitary (pauliZString z)).1 x y
      rw [hUC_inv, coe_pauliStringUnitary, coe_pauliStringUnitary]
      change (C.1ᴴ * U.1ᴴ * pauliStringMat u * (U.1 * C.1)) x y = _
      simpa only [mul_assoc] using congrFun₂ hpos x y
    · rw [quotientPauliEquiv_apply, projectiveUnitaryMk_def, QuotientGroup.mk'_apply,
        QuotientGroup.mk'_apply, QuotientGroup.eq, mem_center_unitaryGroup_iff_norm]
      refine ⟨-1, by norm_num, ?_⟩
      ext x y
      have hconj_inv : (((U * C)⁻¹ * pauliStringUnitary u * (U * C))⁻¹).1 =
          C.1ᴴ * U.1ᴴ * pauliStringMat u * U.1 * C.1 := by
        have hH : (C.1ᴴ * U.1ᴴ * pauliStringMat u * U.1 * C.1)ᴴ =
            C.1ᴴ * U.1ᴴ * pauliStringMat u * U.1 * C.1 := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            pauliStringMat_conjTranspose, mul_assoc]
        change star (((U * C)⁻¹).1 * (pauliStringUnitary u).1 * (U * C).1) = _
        rw [Matrix.star_eq_conjTranspose, hUC_inv, coe_pauliStringUnitary]
        change (C.1ᴴ * U.1ᴴ * pauliStringMat u * (U.1 * C.1))ᴴ = _
        simpa only [mul_assoc] using hH
      change ((((U * C)⁻¹ * pauliStringUnitary u * (U * C))⁻¹).1 *
          (pauliStringUnitary (pauliZString z)).1) x y =
        ((-1 : ℂ) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) x y
      rw [hconj_inv, hneg, coe_pauliStringUnitary, neg_mul, pauliStringMat_mul_self, neg_one_smul]
  · rintro ⟨z, hmk⟩
    refine ⟨z, ?_⟩
    rw [quotientPauliEquiv_apply, projectiveUnitaryMk_def, QuotientGroup.mk'_apply,
      QuotientGroup.mk'_apply, QuotientGroup.eq] at hmk
    obtain ⟨ζ, hζ_norm, hζ_eq⟩ := (mem_center_unitaryGroup_iff_norm _).mp hmk
    have hH : (C.1ᴴ * U.1ᴴ * pauliStringMat u * U.1 * C.1)ᴴ =
        C.1ᴴ * U.1ᴴ * pauliStringMat u * U.1 * C.1 := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        pauliStringMat_conjTranspose, mul_assoc]
    have hconj_inv : (((U * C)⁻¹ * pauliStringUnitary u * (U * C))⁻¹).1 =
        C.1ᴴ * U.1ᴴ * pauliStringMat u * U.1 * C.1 := by
      change star (((U * C)⁻¹).1 * (pauliStringUnitary u).1 * (U * C).1) = _
      rw [Matrix.star_eq_conjTranspose, hUC_inv, coe_pauliStringUnitary]
      change (C.1ᴴ * U.1ᴴ * pauliStringMat u * (U.1 * C.1))ᴴ = _
      simpa only [mul_assoc] using hH
    have hmul : (C.1ᴴ * U.1ᴴ * pauliStringMat u * U.1 * C.1) *
        pauliStringMat (pauliZString z) = ζ • 1 := by
      calc
        (C.1ᴴ * U.1ᴴ * pauliStringMat u * U.1 * C.1) * pauliStringMat (pauliZString z)
            = (((U * C)⁻¹ * pauliStringUnitary u * (U * C))⁻¹ *
                pauliStringUnitary (pauliZString z)).1 := by
              rw [← hconj_inv]
              rfl
        _ = ζ • 1 := hζ_eq
    have hconj : C.1ᴴ * U.1ᴴ * pauliStringMat u * U.1 * C.1 =
        ζ • pauliStringMat (pauliZString z) := by
      calc
        C.1ᴴ * U.1ᴴ * pauliStringMat u * U.1 * C.1
            = (C.1ᴴ * U.1ᴴ * pauliStringMat u * U.1 * C.1) *
                (pauliStringMat (pauliZString z) * pauliStringMat (pauliZString z)) := by
              rw [pauliStringMat_mul_self, mul_one]
        _ = ((C.1ᴴ * U.1ᴴ * pauliStringMat u * U.1 * C.1) *
              pauliStringMat (pauliZString z)) * pauliStringMat (pauliZString z) := by
              simp only [mul_assoc]
        _ = ζ • pauliStringMat (pauliZString z) := by
              rw [hmul, Matrix.smul_mul, Matrix.one_mul]
    have hstar_mat : star ζ • pauliStringMat (pauliZString z) =
        ζ • pauliStringMat (pauliZString z) := by
      calc
        star ζ • pauliStringMat (pauliZString z)
            = (ζ • pauliStringMat (pauliZString z))ᴴ := by
              rw [Matrix.conjTranspose_smul, pauliStringMat_conjTranspose]
        _ = (C.1ᴴ * U.1ᴴ * pauliStringMat u * U.1 * C.1)ᴴ := by rw [hconj]
        _ = C.1ᴴ * U.1ᴴ * pauliStringMat u * U.1 * C.1 := hH
        _ = ζ • pauliStringMat (pauliZString z) := hconj
    have htr := congrArg (fun M ↦ (pauliStringMat (pauliZString z) * M).trace) hstar_mat
    simp only [Matrix.mul_smul, Matrix.trace_smul, trace_pauliStringMat_mul, ↓reduceIte,
      smul_eq_mul] at htr
    have h2pow : ((2 : ℂ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
    have hsc : star ζ = ζ := mul_right_cancel₀ h2pow htr
    have him : ζ.im = 0 := by
      have h1 := congrArg Complex.im hsc
      simp only [Complex.star_def, Complex.conj_im] at h1
      linarith
    have hre_sq : ζ.re ^ 2 = 1 := by
      have hnsq := congrArg (· ^ 2) hζ_norm
      rw [one_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, him, mul_zero, add_zero,
        ← sq] at hnsq
      exact hnsq
    have hζ_eq_re : ζ = (ζ.re : ℂ) := Complex.ext rfl (by simp [him])
    have hre_pm : ζ.re = 1 ∨ ζ.re = -1 := by
      have hfac : (ζ.re - 1) * (ζ.re + 1) = 0 := by linear_combination hre_sq
      rcases mul_eq_zero.mp hfac with h1 | h1
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h1)
    rcases hre_pm with h1 | h1
    · left
      rw [hconj, hζ_eq_re, h1, Complex.ofReal_one, one_smul]
    · right
      rw [hconj, hζ_eq_re, h1, Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul]

private lemma card_inf_cliffordZ_unitaryPauliSubgroup {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ)
    {C : Matrix.unitaryGroup (Fin n → Bool) ℂ} (hC : C ∈ cliffordGroup n) :
    Nat.card (((quotientPauliZSubgroup n).map (cliffordProjectiveConjHom hC) ⊓
      unitaryPauliSubgroup U⁻¹ : Subgroup (quotientPauliGroup n))) =
      (zConjPauliSet U C).card := by
  let A := (quotientPauliZSubgroup n).map (cliffordProjectiveConjHom hC)
  let B := unitaryPauliSubgroup U⁻¹
  let toQ : zConjPauliSet U C → (A ⊓ B : Subgroup (quotientPauliGroup n)) := fun u ↦
    let q : quotientPauliGroup n :=
      ⟨projectiveUnitaryMk n (U⁻¹ * pauliStringUnitary u.1 * U), by
        rw [map_mul, map_mul, map_inv]
        have hmk := (mem_zConjPauliSet_iff_projective U C u.1).mp u.2
        obtain ⟨z, hz⟩ := hmk
        have hconj : (projectiveUnitaryMk n U)⁻¹ * projectiveUnitaryMk n (pauliStringUnitary u.1) *
            projectiveUnitaryMk n U =
            projectiveUnitaryMk n C * (quotientPauliEquiv n (pauliZString z)).1 *
              (projectiveUnitaryMk n C)⁻¹ := by
          rw [← hz]
          simp only [map_mul, map_inv]
          group
        rw [hconj]
        exact (mem_cliffordGroup_iff_projective_conj_mem C).mp hC _
          (quotientPauliEquiv n (pauliZString z)).2⟩
    have hqA : q ∈ A := by
      rw [mem_map_cliffordProjectiveConjHom_quotientPauliZSubgroup_iff]
      obtain ⟨z, hz⟩ := (mem_zConjPauliSet_iff_projective U C u.1).mp u.2
      refine ⟨z, ?_⟩
      rw [← hz]
      change projectiveUnitaryMk n C *
          projectiveUnitaryMk n ((U * C)⁻¹ * pauliStringUnitary u.1 * (U * C)) *
          (projectiveUnitaryMk n C)⁻¹ =
        projectiveUnitaryMk n (U⁻¹ * pauliStringUnitary u.1 * U)
      simp only [map_mul, map_inv]
      group
    have hqB : q ∈ B := (mem_unitaryPauliSubgroup_iff U⁻¹ q).mpr ⟨quotientPauliEquiv n u.1, by
      change projectiveUnitaryMk n U⁻¹ * (quotientPauliEquiv n u.1).1 *
          (projectiveUnitaryMk n U⁻¹)⁻¹ =
        projectiveUnitaryMk n (U⁻¹ * pauliStringUnitary u.1 * U)
      simp only [map_mul, map_inv, inv_inv, quotientPauliEquiv_apply]⟩
    ⟨q, ⟨hqA, hqB⟩⟩
  have hinj : Function.Injective toQ := by
    rintro ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ heq
    have hmk : projectiveUnitaryMk n (U⁻¹ * pauliStringUnitary u₁ * U) =
        projectiveUnitaryMk n (U⁻¹ * pauliStringUnitary u₂ * U) :=
      congrArg (fun x : (A ⊓ B : Subgroup (quotientPauliGroup n)) ↦ x.1.1) heq
    have hmk' : projectiveUnitaryMk n (pauliStringUnitary u₁) =
        projectiveUnitaryMk n (pauliStringUnitary u₂) := by
      simp only [map_mul, map_inv] at hmk
      calc
        projectiveUnitaryMk n (pauliStringUnitary u₁)
            = projectiveUnitaryMk n U *
                ((projectiveUnitaryMk n U)⁻¹ * projectiveUnitaryMk n (pauliStringUnitary u₁) *
                  projectiveUnitaryMk n U) * (projectiveUnitaryMk n U)⁻¹ := by group
        _ = projectiveUnitaryMk n U *
                ((projectiveUnitaryMk n U)⁻¹ * projectiveUnitaryMk n (pauliStringUnitary u₂) *
                  projectiveUnitaryMk n U) * (projectiveUnitaryMk n U)⁻¹ := by rw [hmk]
        _ = projectiveUnitaryMk n (pauliStringUnitary u₂) := by group
    exact Subtype.ext ((quotientPauliEquiv n).injective (Subtype.ext hmk'))
  have hsurj : Function.Surjective toQ := by
    rintro ⟨q, hqA, hqB⟩
    obtain ⟨z, hz⟩ := (mem_map_cliffordProjectiveConjHom_quotientPauliZSubgroup_iff hC q).mp hqA
    obtain ⟨r, hr⟩ := (mem_unitaryPauliSubgroup_iff U⁻¹ q).mp hqB
    let u := (quotientPauliEquiv n).symm r
    have hru : (quotientPauliEquiv n u).1 = r.1 :=
      congrArg Subtype.val ((quotientPauliEquiv n).apply_symm_apply r)
    have hr_inv : (projectiveUnitaryMk n U)⁻¹ * r.1 * projectiveUnitaryMk n U = q.1 := by
      simpa only [map_inv, inv_inv] using hr
    have hu_mem : u ∈ zConjPauliSet U C := by
      rw [mem_zConjPauliSet_iff_projective]
      refine ⟨z, ?_⟩
      have hr' : (projectiveUnitaryMk n U)⁻¹ * (quotientPauliEquiv n u).1 *
          projectiveUnitaryMk n U = q.1 := by
        rw [hru]
        exact hr_inv
      simp only [map_mul, map_inv, mul_inv_rev, ← quotientPauliEquiv_apply]
      calc
        (projectiveUnitaryMk n C)⁻¹ * (projectiveUnitaryMk n U)⁻¹ *
            (quotientPauliEquiv n u).1 * (projectiveUnitaryMk n U * projectiveUnitaryMk n C)
            = (projectiveUnitaryMk n C)⁻¹ *
                ((projectiveUnitaryMk n U)⁻¹ * (quotientPauliEquiv n u).1 *
                  projectiveUnitaryMk n U) * projectiveUnitaryMk n C := by group
        _ = (projectiveUnitaryMk n C)⁻¹ * q.1 * projectiveUnitaryMk n C := by rw [hr']
        _ = (projectiveUnitaryMk n C)⁻¹ *
              (projectiveUnitaryMk n C * (quotientPauliEquiv n (pauliZString z)).1 *
                (projectiveUnitaryMk n C)⁻¹) * projectiveUnitaryMk n C := by rw [hz]
        _ = (quotientPauliEquiv n (pauliZString z)).1 := by group
    refine ⟨⟨u, hu_mem⟩, Subtype.ext (Subtype.ext ?_)⟩
    change projectiveUnitaryMk n (U⁻¹ * pauliStringUnitary u * U) = q.1
    simp only [map_mul, map_inv, ← quotientPauliEquiv_apply, hru]
    exact hr_inv
  rw [← Nat.card_congr (Equiv.ofBijective toQ ⟨hinj, hsurj⟩), Nat.card_eq_fintype_card,
    Fintype.card_coe]

private lemma statePauliFun_matAction_ketZero_of_conj_pauliZ {n : ℕ}
    (V : Matrix.unitaryGroup (Fin n → Bool) ℂ) (u : Fin n → Fin 4) (z : Fin n → ZMod 2)
    (hpm : V.1ᴴ * pauliStringMat u * V.1 = pauliStringMat (pauliZString z) ∨
      V.1ᴴ * pauliStringMat u * V.1 = -pauliStringMat (pauliZString z)) :
    statePauliFun (matAction V.1 (ketZero n)) u = 1 ∨
      statePauliFun (matAction V.1 (ketZero n)) u = -1 := by
  have hstab : matAction (pauliStringMat (pauliZString z)) (ketZero n) = ketZero n :=
    (mem_pauliStabilizer_iff (ketZero n) (pauliZUnitary z)).mp
      ((pauliStabilizer_ketZero n).symm ▸ (⟨z, rfl⟩ : pauliZUnitary z ∈ pauliZSubgroup n))
  have hinner_zero : (⟪ketZero n, ketZero n⟫_ℂ).re = 1 := by
    have hnorm := isNormalizedState_ketZero n
    rw [isNormalizedState_iff] at hnorm
    have hsq := norm_sq_eq_re_inner (𝕜 := ℂ) (ketZero n)
    rw [hnorm, one_pow] at hsq
    exact hsq.symm
  have hexp : statePauliFun (matAction V.1 (ketZero n)) u =
      (⟪ketZero n, matAction (V.1ᴴ * pauliStringMat u * V.1) (ketZero n)⟫_ℂ).re := by
    rw [statePauliFun_eq_re_inner, inner_matAction_left,
      ← LinearMap.comp_apply, ← matAction_mul, ← LinearMap.comp_apply, ← matAction_mul,
      mul_assoc]
  rw [hexp]
  rcases hpm with hpos | hneg
  · left
    rw [hpos, hstab, hinner_zero]
  · right
    rw [hneg]
    have hneg_act : matAction (-pauliStringMat (pauliZString z)) (ketZero n) = -(ketZero n) := by
      ext x
      simp only [matAction_apply, Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib,
        PiLp.neg_apply]
      have hx := congrFun (congrArg WithLp.ofLp hstab) x
      rw [matAction_apply] at hx
      rw [hx]
    rw [hneg_act, inner_neg_right, Complex.neg_re, hinner_zero]

private lemma zConjPauliSet_subset_statePauliPmOneSet {n : ℕ}
    (U C : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    zConjPauliSet U C ⊆ statePauliPmOneSet (matAction (U.1 * C.1) (ketZero n)) := by
  classical
  intro u hu
  simp only [zConjPauliSet, statePauliPmOneSet, Finset.mem_filter, Finset.mem_univ,
    true_and] at hu ⊢
  obtain ⟨z, hpm⟩ := hu
  have hconj : (U * C).1ᴴ * pauliStringMat u * (U * C).1 =
      C.1ᴴ * U.1ᴴ * pauliStringMat u * U.1 * C.1 := by
    change (U.1 * C.1)ᴴ * pauliStringMat u * (U.1 * C.1) = _
    rw [Matrix.conjTranspose_mul]
    simp only [mul_assoc]
  rw [← hconj] at hpm
  exact statePauliFun_matAction_ketZero_of_conj_pauliZ (U * C) u z hpm

private lemma statePauliOneCount_pos_of_isNormalizedState {n : ℕ} {ψ : QubitSpace n}
    (hψ : IsNormalizedState ψ) : 0 < statePauliOneCount ψ := by
  rw [← card_statePauliPmOneSet]
  refine Finset.card_pos.mpr ⟨0, ?_⟩
  classical
  simp only [statePauliPmOneSet, Finset.mem_filter, Finset.mem_univ, true_and]
  exact Or.inl (statePauliFun_zero_of_isNormalizedState hψ)

private lemma stateStabilizerNullity_matAction_mul_ketZero_le {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ)
    {C : Matrix.unitaryGroup (Fin n → Bool) ℂ} (hC : C ∈ cliffordGroup n) :
    stateStabilizerNullity (matAction (U.1 * C.1) (ketZero n)) ≤ unitaryStabilizerNullity U.1 := by
  let A := (quotientPauliZSubgroup n).map (cliffordProjectiveConjHom hC)
  let B := unitaryPauliSubgroup U⁻¹
  have hsub := subgroup_card_mul_card_le A B
  rw [natCard_map_cliffordProjectiveConjHom_quotientPauliZSubgroup hC,
    natCard_quotientPauliGroup, card_inf_cliffordZ_unitaryPauliSubgroup U hC] at hsub
  have hB : Nat.card B = unitaryPauliOneCount U.1 := by
    rw [← natCard_unitaryPauliSubgroup_eq_adj, natCard_unitaryPauliSubgroup_eq_unitaryPauliOneCount]
  rw [hB] at hsub
  have hcard_le :
      (zConjPauliSet U C).card ≤ statePauliOneCount (matAction (U.1 * C.1) (ketZero n)) := by
    rw [← card_statePauliPmOneSet]
    exact Finset.card_le_card (zConjPauliSet_subset_statePauliPmOneSet U C)
  have hnat : 2 ^ n * unitaryPauliOneCount U.1 ≤
      4 ^ n * statePauliOneCount (matAction (U.1 * C.1) (ketZero n)) :=
    hsub.trans (Nat.mul_le_mul_left _ hcard_le)
  have hreal : (2 : ℝ) ^ n * (unitaryPauliOneCount U.1 : ℝ) ≤
      (4 : ℝ) ^ n * (statePauliOneCount (matAction (U.1 * C.1) (ketZero n)) : ℝ) := by
    exact_mod_cast hnat
  have hnorm_st : IsNormalizedState (matAction (U.1 * C.1) (ketZero n)) :=
    isNormalizedState_matAction_of_mem_unitaryGroup (U * C).2 (isNormalizedState_ketZero n)
  have hs_pos : (0 : ℝ) < (statePauliOneCount (matAction (U.1 * C.1) (ketZero n)) : ℝ) := by
    exact_mod_cast statePauliOneCount_pos_of_isNormalizedState hnorm_st
  obtain ⟨k, _, hcountU, _⟩ := exists_nat_unitaryStabilizerNullity U
  have hu_pos : (0 : ℝ) < (unitaryPauliOneCount U.1 : ℝ) := by
    rw [hcountU]
    positivity
  have hlog := Real.strictMonoOn_logb (by norm_num : (1 : ℝ) < 2) |>.monotoneOn
    (Set.mem_Ioi.mpr (by positivity : (0 : ℝ) < (2 : ℝ) ^ n * unitaryPauliOneCount U.1))
    (Set.mem_Ioi.mpr (by positivity : (0 : ℝ) < (4 : ℝ) ^ n *
      statePauliOneCount (matAction (U.1 * C.1) (ketZero n)))) hreal
  rw [Real.logb_mul (by positivity) (ne_of_gt hu_pos),
    Real.logb_mul (by positivity) (ne_of_gt hs_pos),
    Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
    show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), mul_one] at hlog
  rw [stateStabilizerNullity_def, unitaryStabilizerNullity_def]
  push_cast at hlog ⊢
  linarith

/-- Fixed-Clifford equality characterization for unitary versus state stabilizer nullity. -/
theorem stateStabilizerNullity_eq_unitaryStabilizerNullity_iff {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ)
    {C : Matrix.unitaryGroup (Fin n → Bool) ℂ} (hC : C ∈ cliffordGroup n) :
    stateStabilizerNullity (matAction (U.1 * C.1) (ketZero n)) =
        unitaryStabilizerNullity U.1 ↔
      ({u : Fin n → Fin 4 | statePauliFun (matAction (U.1 * C.1) (ketZero n)) u = 1 ∨
          statePauliFun (matAction (U.1 * C.1) (ketZero n)) u = -1} =
        {u : Fin n → Fin 4 | ∃ z : Fin n → ZMod 2,
          C.1ᴴ * U.1ᴴ * pauliStringMat u * U.1 * C.1 = pauliStringMat (pauliZString z) ∨
            C.1ᴴ * U.1ᴴ * pauliStringMat u * U.1 * C.1 = -pauliStringMat (pauliZString z)}) ∧
      (∀ q : quotientPauliGroup n,
        ∃ a ∈ (quotientPauliZSubgroup n).map (cliffordProjectiveConjHom hC),
          ∃ b ∈ unitaryPauliSubgroup U⁻¹, a * b = q) := by
  let A := (quotientPauliZSubgroup n).map (cliffordProjectiveConjHom hC)
  let B := unitaryPauliSubgroup U⁻¹
  have hnorm_st : IsNormalizedState (matAction (U.1 * C.1) (ketZero n)) :=
    isNormalizedState_matAction_of_mem_unitaryGroup (U * C).2 (isNormalizedState_ketZero n)
  have hs_pos : (0 : ℝ) < (statePauliOneCount (matAction (U.1 * C.1) (ketZero n)) : ℝ) := by
    exact_mod_cast statePauliOneCount_pos_of_isNormalizedState hnorm_st
  obtain ⟨k, _, hcountU, _⟩ := exists_nat_unitaryStabilizerNullity U
  have hu_pos : (0 : ℝ) < (unitaryPauliOneCount U.1 : ℝ) := by
    rw [hcountU]
    positivity
  have hlog_eq :
      stateStabilizerNullity (matAction (U.1 * C.1) (ketZero n)) = unitaryStabilizerNullity U.1 ↔
        2 ^ n * unitaryPauliOneCount U.1 =
          4 ^ n * statePauliOneCount (matAction (U.1 * C.1) (ketZero n)) := by
    rw [stateStabilizerNullity_def, unitaryStabilizerNullity_def]
    have hinj := (Real.strictMonoOn_logb (by norm_num : (1 : ℝ) < 2)).injOn
    constructor
    · intro h
      have hlog : Real.logb 2 ((2 : ℝ) ^ n * unitaryPauliOneCount U.1) =
          Real.logb 2 ((4 : ℝ) ^ n *
            statePauliOneCount (matAction (U.1 * C.1) (ketZero n))) := by
        rw [Real.logb_mul (by positivity) (ne_of_gt hu_pos),
          Real.logb_mul (by positivity) (ne_of_gt hs_pos),
          Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
          show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, Real.logb_pow,
          Real.logb_self_eq_one (by norm_num), mul_one]
        push_cast at h ⊢
        linarith
      have hreal := hinj
        (Set.mem_Ioi.mpr (by positivity : (0 : ℝ) < (2 : ℝ) ^ n * unitaryPauliOneCount U.1))
        (Set.mem_Ioi.mpr (by positivity : (0 : ℝ) < (4 : ℝ) ^ n *
          statePauliOneCount (matAction (U.1 * C.1) (ketZero n)))) hlog
      exact_mod_cast hreal
    · intro hnat
      have hreal : (2 : ℝ) ^ n * (unitaryPauliOneCount U.1 : ℝ) =
          (4 : ℝ) ^ n * (statePauliOneCount (matAction (U.1 * C.1) (ketZero n)) : ℝ) := by
        exact_mod_cast hnat
      have hlog := congrArg (Real.logb 2) hreal
      rw [Real.logb_mul (by positivity) (ne_of_gt hu_pos),
        Real.logb_mul (by positivity) (ne_of_gt hs_pos),
        Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
        show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num), mul_one] at hlog
      push_cast at hlog ⊢
      linarith
  have hsub := subgroup_card_mul_card_le A B
  rw [natCard_map_cliffordProjectiveConjHom_quotientPauliZSubgroup hC,
    natCard_quotientPauliGroup, card_inf_cliffordZ_unitaryPauliSubgroup U hC] at hsub
  have hB : Nat.card B = unitaryPauliOneCount U.1 := by
    rw [← natCard_unitaryPauliSubgroup_eq_adj, natCard_unitaryPauliSubgroup_eq_unitaryPauliOneCount]
  rw [hB] at hsub
  have hcard_le :
      (zConjPauliSet U C).card ≤ statePauliOneCount (matAction (U.1 * C.1) (ketZero n)) := by
    rw [← card_statePauliPmOneSet]
    exact Finset.card_le_card (zConjPauliSet_subset_statePauliPmOneSet U C)
  have hset_eq_iff :
      ({u : Fin n → Fin 4 | statePauliFun (matAction (U.1 * C.1) (ketZero n)) u = 1 ∨
          statePauliFun (matAction (U.1 * C.1) (ketZero n)) u = -1} =
        {u : Fin n → Fin 4 | ∃ z : Fin n → ZMod 2,
          C.1ᴴ * U.1ᴴ * pauliStringMat u * U.1 * C.1 = pauliStringMat (pauliZString z) ∨
            C.1ᴴ * U.1ᴴ * pauliStringMat u * U.1 * C.1 = -pauliStringMat (pauliZString z)}) ↔
        (zConjPauliSet U C).card = statePauliOneCount (matAction (U.1 * C.1) (ketZero n)) := by
    rw [← card_statePauliPmOneSet]
    constructor
    · intro hset
      have hfin : zConjPauliSet U C = statePauliPmOneSet (matAction (U.1 * C.1) (ketZero n)) := by
        ext u
        classical
        simp only [zConjPauliSet, statePauliPmOneSet, Finset.mem_filter, Finset.mem_univ,
          true_and]
        exact (Set.ext_iff.mp hset u).symm
      rw [hfin]
    · intro hcard
      have hfin : zConjPauliSet U C = statePauliPmOneSet (matAction (U.1 * C.1) (ketZero n)) :=
        Finset.eq_of_subset_of_card_le (zConjPauliSet_subset_statePauliPmOneSet U C)
          (le_of_eq hcard.symm)
      ext u
      have hmem := Finset.ext_iff.mp hfin u
      classical
      simp only [zConjPauliSet, statePauliPmOneSet, Finset.mem_filter, Finset.mem_univ,
        true_and] at hmem
      exact hmem.symm
  have hprod_eq_iff :
      (∀ q : quotientPauliGroup n, ∃ a ∈ A, ∃ b ∈ B, a * b = q) ↔
        2 ^ n * unitaryPauliOneCount U.1 = 4 ^ n * (zConjPauliSet U C).card := by
    rw [← subgroup_card_mul_card_eq_iff A B,
      natCard_map_cliffordProjectiveConjHom_quotientPauliZSubgroup hC,
      natCard_quotientPauliGroup, card_inf_cliffordZ_unitaryPauliSubgroup U hC, hB]
  rw [hlog_eq, hset_eq_iff, hprod_eq_iff]
  have h4pos : 0 < 4 ^ n := pow_pos (by norm_num) n
  constructor
  · intro heq
    have h1 : 4 ^ n * (zConjPauliSet U C).card =
        4 ^ n * statePauliOneCount (matAction (U.1 * C.1) (ketZero n)) := by
      have hle1 : 4 ^ n * (zConjPauliSet U C).card ≤
          4 ^ n * statePauliOneCount (matAction (U.1 * C.1) (ketZero n)) :=
        Nat.mul_le_mul_left _ hcard_le
      omega
    refine ⟨(Nat.mul_right_inj (Nat.ne_of_gt h4pos)).mp h1, ?_⟩
    omega
  · rintro ⟨hc1, hc2⟩
    rw [hc2, hc1]

/-- For every $n$-qubit unitary $U$ and every $n$-qubit stabilizer state $|\psi\rangle$,
$v_s(U|\psi\rangle) \le v(U)$. -/
theorem stateStabilizerNullity_le_unitaryStabilizerNullity {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) {ψ : QubitSpace n}
    (hψ : IsStabilizerState ψ) :
    stateStabilizerNullity (matAction U.1 ψ) ≤ unitaryStabilizerNullity U.1 := by
  obtain ⟨C, hC, rfl⟩ := hψ
  have hact : matAction U.1 (matAction C.1 (ketZero n)) = matAction (U.1 * C.1) (ketZero n) := by
    rw [← LinearMap.comp_apply, ← matAction_mul]
  rw [hact]
  exact stateStabilizerNullity_matAction_mul_ketZero_le U hC

/-- Supremum of $v_s(U C|0\rangle^{\otimes n})$ over $C \in \mathcal{C}_n$ is at most $v(U)$. -/
theorem iSup_stateStabilizerNullity_le_unitaryStabilizerNullity {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    (⨆ C : cliffordGroup n, stateStabilizerNullity (matAction (U.1 * C.1.1) (ketZero n))) ≤
      unitaryStabilizerNullity U.1 := by
  have hne : Nonempty (cliffordGroup n) := ⟨⟨1, (cliffordGroup n).one_mem⟩⟩
  exact ciSup_le fun C ↦ stateStabilizerNullity_matAction_mul_ketZero_le U C.2

private lemma exists_clifford_eq_iSup_stateStabilizerNullity {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    ∃ C : cliffordGroup n,
      stateStabilizerNullity (matAction (U.1 * C.1.1) (ketZero n)) =
        ⨆ D : cliffordGroup n, stateStabilizerNullity (matAction (U.1 * D.1.1) (ketZero n)) := by
  classical
  let f : cliffordGroup n → ℝ := fun D ↦
    stateStabilizerNullity (matAction (U.1 * D.1.1) (ketZero n))
  let g : ℕ → ℝ := fun k ↦ (n : ℝ) - Real.logb 2 (k : ℝ)
  let S : Finset ℝ :=
    ((Finset.range (4 ^ n + 1)).image g).filter fun r ↦ ∃ D : cliffordGroup n, f D = r
  have hmemS : ∀ D : cliffordGroup n, f D ∈ S := by
    intro D
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨statePauliOneCount (matAction (U.1 * D.1.1) (ketZero n)), ?_,
        (stateStabilizerNullity_def _).symm⟩, ⟨D, rfl⟩⟩
    rw [Finset.mem_range, Nat.lt_succ_iff, ← card_statePauliPmOneSet]
    exact (Finset.card_le_univ _).trans (by simp)
  have hSne : S.Nonempty := ⟨f ⟨1, (cliffordGroup n).one_mem⟩, hmemS _⟩
  obtain ⟨C, hC⟩ := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
  have hbdd : BddAbove (Set.range f) := ⟨S.max' hSne, by
    rintro _ ⟨D, rfl⟩
    exact Finset.le_max' S (f D) (hmemS D)⟩
  have hle1 : ⨆ D, f D ≤ f C := by
    rw [hC]
    exact ciSup_le fun D ↦ Finset.le_max' S (f D) (hmemS D)
  have hle2 : f C ≤ ⨆ D, f D := le_ciSup hbdd C
  exact ⟨C, le_antisymm hle2 hle1⟩

/-- Equality characterization for $\sup_{C \in \mathcal{C}_n} v_s(U C|0\rangle^{\otimes n}) =
v(U)$. -/
theorem iSup_stateStabilizerNullity_eq_unitaryStabilizerNullity_iff {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    (⨆ C : cliffordGroup n, stateStabilizerNullity (matAction (U.1 * C.1.1) (ketZero n))) =
        unitaryStabilizerNullity U.1 ↔
      ∃ (C : Matrix.unitaryGroup (Fin n → Bool) ℂ) (hC : C ∈ cliffordGroup n),
        ({u : Fin n → Fin 4 | statePauliFun (matAction (U.1 * C.1) (ketZero n)) u = 1 ∨
            statePauliFun (matAction (U.1 * C.1) (ketZero n)) u = -1} =
          {u : Fin n → Fin 4 | ∃ z : Fin n → ZMod 2,
            C.1ᴴ * U.1ᴴ * pauliStringMat u * U.1 * C.1 = pauliStringMat (pauliZString z) ∨
              C.1ᴴ * U.1ᴴ * pauliStringMat u * U.1 * C.1 = -pauliStringMat (pauliZString z)}) ∧
        (∀ q : quotientPauliGroup n,
          ∃ a ∈ (quotientPauliZSubgroup n).map (cliffordProjectiveConjHom hC),
            ∃ b ∈ unitaryPauliSubgroup U⁻¹, a * b = q) := by
  constructor
  · intro hsup
    obtain ⟨C, hC⟩ := exists_clifford_eq_iSup_stateStabilizerNullity U
    refine ⟨C.1, C.2, ?_⟩
    exact (stateStabilizerNullity_eq_unitaryStabilizerNullity_iff U C.2).mp (hC.trans hsup)
  · rintro ⟨C, hC, hcond⟩
    have heq := (stateStabilizerNullity_eq_unitaryStabilizerNullity_iff U hC).mpr hcond
    have hbdd : BddAbove (Set.range fun D : cliffordGroup n ↦
        stateStabilizerNullity (matAction (U.1 * D.1.1) (ketZero n))) :=
      ⟨unitaryStabilizerNullity U.1, by
        rintro _ ⟨D, rfl⟩
        exact stateStabilizerNullity_matAction_mul_ketZero_le U D.2⟩
    have hle : stateStabilizerNullity (matAction (U.1 * C.1) (ketZero n)) ≤
        ⨆ D : cliffordGroup n, stateStabilizerNullity (matAction (U.1 * D.1.1) (ketZero n)) :=
      le_ciSup hbdd ⟨C, hC⟩
    exact le_antisymm (iSup_stateStabilizerNullity_le_unitaryStabilizerNullity U) (heq ▸ hle)

end ComparisonNullity

section PauliAbsSupport

/-- Entrywise complex modulus matrix of a Pauli string `u : Fin n → Fin 4`. -/
noncomputable def pauliAbsSupportMat {n : ℕ} (u : Fin n → Fin 4) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun x y ↦ ((‖pauliStringMat u x y‖ : ℝ) : ℂ)

/-- Definitional expansion of `pauliAbsSupportMat`. -/
lemma pauliAbsSupportMat_def {n : ℕ} (u : Fin n → Fin 4) :
    pauliAbsSupportMat u = Matrix.of fun x y ↦ ((‖pauliStringMat u x y‖ : ℝ) : ℂ) := by rfl

/-- Entrywise evaluation of `pauliAbsSupportMat`. -/
@[simp, grind =]
lemma pauliAbsSupportMat_apply {n : ℕ} (u : Fin n → Fin 4) (x y : Fin n → Bool) :
    pauliAbsSupportMat u x y = ((‖pauliStringMat u x y‖ : ℝ) : ℂ) := by rfl

private lemma norm_pauliSingleMat_eq_pauliSingleMat (a : Fin 4) (b c : Bool) :
    ((‖pauliSingleMat a b c‖ : ℝ) : ℂ) =
      pauliSingleMat (if a = 0 ∨ a = 3 then 0 else 1) b c := by
  fin_cases a <;> cases b <;> cases c <;> simp

private lemma pauliXString_apply_eq {n : ℕ} (x : Fin n → ZMod 2) (j : Fin n) :
    pauliXString x j = if x j = 0 then 0 else 1 := by rfl

private lemma pauliZString_apply_eq {n : ℕ} (z : Fin n → ZMod 2) (j : Fin n) :
    pauliZString z j = if z j = 0 then 0 else 3 := by rfl

/-- For every Pauli string `u`, replacing each matrix entry of `pauliStringMat u` by its complex
modulus yields an $X$-type Pauli string in $\{I, X\}^{\otimes n}$. -/
theorem pauliAbsSupportMat_mem_range_pauliXString {n : ℕ} (u : Fin n → Fin 4) :
    ∃ a : Fin n → ZMod 2, pauliAbsSupportMat u = pauliStringMat (pauliXString a) := by
  refine ⟨fun j ↦ if u j = 0 ∨ u j = 3 then 0 else 1, ?_⟩
  ext x y
  rw [pauliAbsSupportMat_apply, pauliStringMat_apply, pauliStringMat_apply,
    norm_prod, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [norm_pauliSingleMat_eq_pauliSingleMat]
  congr 1
  rw [pauliXString_apply_eq]
  by_cases h : u j = 0 ∨ u j = 3 <;> simp [h]

end PauliAbsSupport

section DiagonalUnitaries

private lemma pauliStringMat_pauliXString_apply_eq_one_iff {n : ℕ}
    (a : Fin n → ZMod 2) (x y : Fin n → Bool) :
    pauliStringMat (pauliXString a) x y =
      if y = (fun j ↦ if a j = 0 then x j else !x j) then 1 else 0 := by
  rw [pauliStringMat_apply]
  by_cases hy : y = (fun j ↦ if a j = 0 then x j else !x j)
  · subst hy
    simp only [↓reduceIte]
    refine Finset.prod_eq_one fun j _ ↦ ?_
    rw [pauliXString_apply_eq]
    by_cases ha : a j = 0 <;> cases x j <;> simp [ha]
  · simp only [eq_false hy, ↓reduceIte]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hy
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    rw [pauliXString_apply_eq]
    by_cases ha : a j = 0 <;> cases hxj : x j <;> cases hyj : y j <;>
      simp [ha, hxj, hyj] at hj ⊢

private lemma matAction_pauliStringMat_pauliXString_ketPlus {n : ℕ} (a : Fin n → ZMod 2) :
    matAction (pauliStringMat (pauliXString a)) (ketPlus n) = ketPlus n := by
  ext x
  let y₀ : Fin n → Bool := fun j ↦ if a j = 0 then x j else !x j
  rw [matAction_apply, Finset.sum_eq_single y₀]
  · rw [pauliStringMat_pauliXString_apply_eq_one_iff, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      one_mul]
    simp [ketPlus_apply]
  · intro y _ hy
    rw [pauliStringMat_pauliXString_apply_eq_one_iff,
      ite_eq_right_iff.mpr fun h ↦ absurd h hy, zero_mul]
  · intro hmem
    exact absurd (Finset.mem_univ y₀) hmem

private lemma pauliStringMat_entry_nonzero_unique {n : ℕ} (u : Fin n → Fin 4)
    (x : Fin n → Bool) :
    ∃! y : Fin n → Bool, pauliStringMat u x y ≠ 0 := by
  let y₀ : Fin n → Bool := fun j ↦ if u j = 1 ∨ u j = 2 then !(x j) else x j
  have hy₀ : pauliStringMat u x y₀ ≠ 0 := by
    rw [pauliStringMat_apply, Finset.prod_ne_zero_iff]
    intro j _
    simp only [y₀]
    rcases hu : u j with ⟨_ | _ | _ | _ | _, ha⟩
    · cases x j <;> simp
    · cases x j <;> simp
    · cases x j <;> simp [Complex.I_ne_zero]
    · cases x j <;> simp
    · omega
  refine ⟨y₀, hy₀, ?_⟩
  intro y hy
  ext j
  by_contra hne
  have h0 : pauliSingleMat (u j) (x j) (y j) = 0 := by
    simp only [y₀] at hne
    generalize hu : u j = a
    rw [hu] at hne
    fin_cases a
    · cases hxj : x j <;> cases hyj : y j <;> simp [hxj, hyj] at hne ⊢
    · cases hxj : x j <;> cases hyj : y j <;> simp [hxj, hyj] at hne ⊢
    · cases hxj : x j <;> cases hyj : y j <;> simp [hxj, hyj] at hne ⊢
    · cases hxj : x j <;> cases hyj : y j <;> simp [hxj, hyj] at hne ⊢
  exact hy (by rw [pauliStringMat_apply]; exact Finset.prod_eq_zero (Finset.mem_univ j) h0)

private lemma norm_pauliStringMat_entry_eq_one_of_ne_zero {n : ℕ} (u : Fin n → Fin 4)
    {x y : Fin n → Bool} (hne : pauliStringMat u x y ≠ 0) :
    ‖pauliStringMat u x y‖ = 1 := by
  rw [pauliStringMat_apply, norm_prod]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  have hj : pauliSingleMat (u j) (x j) (y j) ≠ 0 := fun h0 ↦
    hne (by rw [pauliStringMat_apply]; exact Finset.prod_eq_zero (Finset.mem_univ j) h0)
  generalize hu : u j = a
  rw [hu] at hj
  fin_cases a
  · cases hxj : x j <;> cases hyj : y j <;> simp [hxj, hyj] at hj ⊢
  · cases hxj : x j <;> cases hyj : y j <;> simp [hxj, hyj] at hj ⊢
  · cases hxj : x j <;> cases hyj : y j <;> simp [hxj, hyj] at hj ⊢
  · cases hxj : x j <;> cases hyj : y j <;> simp [hxj, hyj] at hj ⊢

private lemma diagonal_conj_pauliStringMat_apply {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) (hdiag : U.1.IsDiag)
    (u : Fin n → Fin 4) (x y : Fin n → Bool) :
    (U.1ᴴ * pauliStringMat u * U.1) x y =
      star (U.1 x x) * pauliStringMat u x y * U.1 y y := by
  rw [Matrix.mul_apply, Finset.sum_eq_single y]
  · rw [Matrix.mul_apply, Finset.sum_eq_single x]
    · simp [Matrix.conjTranspose_apply]
    · intro w _ hwx
      have h0 : U.1ᴴ x w = 0 := by
        rw [Matrix.conjTranspose_apply, hdiag hwx, star_zero]
      rw [h0, zero_mul]
    · intro hmem
      exact absurd (Finset.mem_univ x) hmem
  · intro z _ hzy
    rw [hdiag hzy, mul_zero]
  · intro hmem
    exact absurd (Finset.mem_univ y) hmem

private lemma diagonal_unitary_diag_norm_eq_one {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) (hdiag : U.1.IsDiag)
    (x : Fin n → Bool) :
    ‖U.1 x x‖ = 1 := by
  have hu : U.1ᴴ * U.1 = 1 := by
    have h := U.2
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at h
    exact h
  have hxx := congrFun₂ hu x x
  rw [Matrix.mul_apply, Matrix.one_apply_eq, Finset.sum_eq_single x] at hxx
  · rw [Matrix.conjTranspose_apply] at hxx
    have hnorm := congrArg norm hxx
    simp only [norm_mul, norm_star, norm_one] at hnorm
    nlinarith [norm_nonneg (U.1 x x)]
  · intro y _ hyx
    rw [hdiag hyx, mul_zero]
  · intro hmem
    exact absurd (Finset.mem_univ x) hmem

/-- For any diagonal $n$-qubit unitary $U$, $P_{U|+\rangle^{\otimes n}}(\mathbf{u}) = \pm 1$ if
and only if $U^\dagger \sigma_{\mathbf{u}} U \in \pm \{I, X\}^{\otimes n}$. -/
theorem diagonal_statePauliFun_ketPlus_eq_pm_one_iff {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) (hdiag : U.1.IsDiag) (u : Fin n → Fin 4) :
    (statePauliFun (matAction U.1 (ketPlus n)) u = 1 ∨
        statePauliFun (matAction U.1 (ketPlus n)) u = -1) ↔
      ∃ a : Fin n → ZMod 2,
        U.1ᴴ * pauliStringMat u * U.1 = pauliStringMat (pauliXString a) ∨
          U.1ᴴ * pauliStringMat u * U.1 = -pauliStringMat (pauliXString a) := by
  have hinner_plus : (⟪ketPlus n, ketPlus n⟫_ℂ).re = 1 := by
    have hnorm := isNormalizedState_ketPlus n
    rw [isNormalizedState_iff] at hnorm
    have hsq := norm_sq_eq_re_inner (𝕜 := ℂ) (ketPlus n)
    rw [hnorm, one_pow] at hsq
    exact hsq.symm
  have hexp : statePauliFun (matAction U.1 (ketPlus n)) u =
      (⟪ketPlus n, matAction (U.1ᴴ * pauliStringMat u * U.1) (ketPlus n)⟫_ℂ).re := by
    rw [statePauliFun_eq_re_inner, inner_matAction_left,
      ← LinearMap.comp_apply, ← matAction_mul, ← LinearMap.comp_apply, ← matAction_mul,
      mul_assoc]
  constructor
  · intro hpm
    choose y_of hy_ne hy_uniq using pauliStringMat_entry_nonzero_unique u
    let z : (Fin n → Bool) → ℂ := fun x ↦
      star (U.1 x x) * pauliStringMat u x (y_of x) * U.1 (y_of x) (y_of x)
    have hz_norm : ∀ x : Fin n → Bool, ‖z x‖ = 1 := by
      intro x
      simp only [z, norm_mul, norm_star, diagonal_unitary_diag_norm_eq_one U hdiag,
        norm_pauliStringMat_entry_eq_one_of_ne_zero u (hy_ne x), mul_one]
    have hsum_inner :
        ⟪ketPlus n, matAction (U.1ᴴ * pauliStringMat u * U.1) (ketPlus n)⟫_ℂ =
          (((2 : ℝ) ^ n : ℝ) : ℂ)⁻¹ * ∑ x : Fin n → Bool, z x := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, matAction_apply, ketPlus_apply,
        diagonal_conj_pauliStringMat_apply U hdiag u]
      have hfactor : ∀ x y : Fin n → Bool,
          (star (U.1 x x) * pauliStringMat u x y * U.1 y y * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ n) *
              starRingEnd ℂ (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ n) =
            (((2 : ℝ) ^ n : ℝ) : ℂ)⁻¹ *
              (star (U.1 x x) * pauliStringMat u x y * U.1 y y) := by
        intro x y
        have hstar_s : starRingEnd ℂ (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ n) =
            ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ n := by
          rw [map_pow, map_inv₀, Complex.conj_ofReal]
        have hsq : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ n) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ n) =
            (((2 : ℝ) ^ n : ℝ) : ℂ)⁻¹ := by
          rw [← mul_pow, ← sq, inv_pow, ← Complex.ofReal_pow,
            Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Complex.ofReal_pow, inv_pow]
        rw [hstar_s]
        calc
          (star (U.1 x x) * pauliStringMat u x y * U.1 y y * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ n) *
              ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ n
              = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ n * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ n) *
                  (star (U.1 x x) * pauliStringMat u x y * U.1 y y) := by ring
          _ = (((2 : ℝ) ^ n : ℝ) : ℂ)⁻¹ *
                (star (U.1 x x) * pauliStringMat u x y * U.1 y y) := by rw [hsq]
      simp_rw [Finset.sum_mul, hfactor, ← Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_eq_single (y_of x)]
      · intro y _ hy
        have h0 : pauliStringMat u x y = 0 := by
          by_contra hne
          exact hy (hy_uniq x y hne)
        rw [h0, mul_zero, zero_mul]
      · intro hmem
        exact absurd (Finset.mem_univ (y_of x)) hmem
    have hre_sum : statePauliFun (matAction U.1 (ketPlus n)) u =
        ((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool, (z x).re := by
      rw [hexp, hsum_inner]
      have hre : ((((2 : ℝ) ^ n : ℝ) : ℂ)⁻¹ * ∑ x : Fin n → Bool, z x).re =
          ((2 : ℝ) ^ n)⁻¹ * (∑ x : Fin n → Bool, z x).re := by
        rw [← Complex.ofReal_inv, Complex.re_ofReal_mul]
      rw [hre, Complex.re_sum]
    obtain ⟨a, ha⟩ := pauliAbsSupportMat_mem_range_pauliXString u
    refine ⟨a, ?_⟩
    rw [← ha]
    have h2pow : ((2 : ℝ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
    rcases hpm with hpos | hneg
    · left
      rw [hpos] at hre_sum
      have hsum_eq : ∑ x : Fin n → Bool, (z x).re = (2 : ℝ) ^ n := by
        have hmul := congrArg ((2 : ℝ) ^ n * ·) hre_sum
        rw [mul_one, ← mul_assoc, mul_inv_cancel₀ h2pow, one_mul] at hmul
        exact hmul.symm
      have hdiff0 : ∑ x : Fin n → Bool, (1 - (z x).re) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow,
          Nat.cast_ofNat, hsum_eq, sub_self]
      have hz_one : ∀ x : Fin n → Bool, z x = 1 := by
        intro x
        have hle1 : (z x).re ≤ 1 := (Complex.re_le_norm (z x)).trans (le_of_eq (hz_norm x))
        have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦
          sub_nonneg.mpr ((Complex.re_le_norm (z w)).trans (le_of_eq (hz_norm w)))).mp
          hdiff0 x (Finset.mem_univ x)
        have hre1 : (z x).re = 1 := by linarith
        have him0 : (z x).im = 0 := by
          have hnsq := Complex.normSq_apply (z x)
          rw [Complex.normSq_eq_norm_sq, hz_norm x, hre1] at hnsq
          nlinarith
        exact Complex.ext hre1 him0
      ext x y
      rw [diagonal_conj_pauliStringMat_apply U hdiag, pauliAbsSupportMat_apply]
      by_cases hy : y = y_of x
      · subst hy
        change z x = ((‖pauliStringMat u x (y_of x)‖ : ℝ) : ℂ)
        rw [hz_one x, norm_pauliStringMat_entry_eq_one_of_ne_zero u (hy_ne x), Complex.ofReal_one]
      · have h0 : pauliStringMat u x y = 0 := by
          by_contra hne
          exact hy (hy_uniq x y hne)
        rw [h0, mul_zero, zero_mul, norm_zero, Complex.ofReal_zero]
    · right
      rw [hneg] at hre_sum
      have hsum_eq : ∑ x : Fin n → Bool, (z x).re = -((2 : ℝ) ^ n) := by
        have hmul := congrArg ((2 : ℝ) ^ n * ·) hre_sum
        rw [mul_neg, mul_one, ← mul_assoc, mul_inv_cancel₀ h2pow, one_mul] at hmul
        exact hmul.symm
      have hdiff0 : ∑ x : Fin n → Bool, ((z x).re + 1) = 0 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow,
          Nat.cast_ofNat, hsum_eq, neg_add_cancel]
      have hz_neg_one : ∀ x : Fin n → Bool, z x = -1 := by
        intro x
        have hge : -1 ≤ (z x).re := by
          have habs : |(z x).re| ≤ 1 := (Complex.abs_re_le_norm (z x)).trans (le_of_eq (hz_norm x))
          linarith [neg_abs_le (z x).re]
        have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦ by
          have habs : |(z w).re| ≤ 1 := (Complex.abs_re_le_norm (z w)).trans (le_of_eq (hz_norm w))
          linarith [neg_abs_le (z w).re]).mp hdiff0 x (Finset.mem_univ x)
        have hre1 : (z x).re = -1 := by linarith
        have him0 : (z x).im = 0 := by
          have hnsq := Complex.normSq_apply (z x)
          rw [Complex.normSq_eq_norm_sq, hz_norm x, hre1] at hnsq
          nlinarith
        exact Complex.ext hre1 (by simp [him0])
      ext x y
      rw [Matrix.neg_apply, diagonal_conj_pauliStringMat_apply U hdiag, pauliAbsSupportMat_apply]
      by_cases hy : y = y_of x
      · subst hy
        change z x = -((‖pauliStringMat u x (y_of x)‖ : ℝ) : ℂ)
        rw [hz_neg_one x, norm_pauliStringMat_entry_eq_one_of_ne_zero u (hy_ne x),
          Complex.ofReal_one]
      · have h0 : pauliStringMat u x y = 0 := by
          by_contra hne
          exact hy (hy_uniq x y hne)
        rw [h0, mul_zero, zero_mul, norm_zero, Complex.ofReal_zero, neg_zero]
  · rintro ⟨a, hpm⟩
    rw [hexp]
    rcases hpm with hpos | hneg
    · left
      rw [hpos, matAction_pauliStringMat_pauliXString_ketPlus, hinner_plus]
    · right
      rw [hneg]
      have hneg_act : matAction (-pauliStringMat (pauliXString a)) (ketPlus n) = -(ketPlus n) := by
        ext x
        simp only [matAction_apply, Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib,
          PiLp.neg_apply]
        have hx := congrFun (congrArg WithLp.ofLp
          (matAction_pauliStringMat_pauliXString_ketPlus a)) x
        rw [matAction_apply] at hx
        rw [hx]
      rw [hneg_act, inner_neg_right, Complex.neg_re, hinner_plus]

private lemma diagonal_conj_pauliZString {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) (hdiag : U.1.IsDiag) (z : Fin n → ZMod 2) :
    U.1ᴴ * pauliStringMat (pauliZString z) * U.1 = pauliStringMat (pauliZString z) := by
  have hZdiag : (pauliStringMat (pauliZString z)).IsDiag := by
    intro x y hxy
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hxy
    rw [pauliStringMat_apply]
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    rw [pauliZString_apply_eq]
    by_cases hzj : z j = 0 <;> cases hxj : x j <;> cases hyj : y j <;>
      simp [hzj, hxj, hyj] at hj ⊢
  have hu : U.1ᴴ * U.1 = 1 := by
    have h := U.2
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at h
    exact h
  have hcomm : pauliStringMat (pauliZString z) * U.1 = U.1 * pauliStringMat (pauliZString z) := by
    ext a b
    by_cases hab : a = b
    · subst hab
      rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single a, Finset.sum_eq_single a]
      · ring
      · intro w _ hwa
        rw [hdiag hwa.symm, zero_mul]
      · intro hmem
        exact absurd (Finset.mem_univ a) hmem
      · intro w _ hwa
        rw [hZdiag hwa.symm, zero_mul]
      · intro hmem
        exact absurd (Finset.mem_univ a) hmem
    · rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_zero, Finset.sum_eq_zero]
      · intro w _
        by_cases hwa : w = a
        · subst hwa
          rw [hZdiag hab, mul_zero]
        · rw [hdiag (Ne.symm hwa), zero_mul]
      · intro w _
        by_cases hwa : a = w
        · subst hwa
          rw [hdiag hab, mul_zero]
        · rw [hZdiag hwa, zero_mul]
  calc
    U.1ᴴ * pauliStringMat (pauliZString z) * U.1
        = U.1ᴴ * (pauliStringMat (pauliZString z) * U.1) := by simp only [mul_assoc]
    _ = (U.1ᴴ * U.1) * pauliStringMat (pauliZString z) := by rw [hcomm, mul_assoc]
    _ = pauliStringMat (pauliZString z) := by rw [hu, one_mul]

/-- For every diagonal $n$-qubit unitary $U$, $\mathcal{P}_X \cdot \mathcal{P}_{U^\dagger} =
\mathcal{P}_n$. -/
theorem diagonal_quotientPauliX_mul_unitaryPauliSubgroup {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) (hdiag : U.1.IsDiag)
    (q : quotientPauliGroup n) :
    ∃ a ∈ quotientPauliXSubgroup n, ∃ b ∈ unitaryPauliSubgroup U⁻¹, a * b = q := by
  obtain ⟨p, rfl⟩ := (quotientPauliMulEquiv n).surjective q
  rcases hxz : p.toAdd with ⟨x, z⟩
  have hp : p = Multiplicative.ofAdd (x, 0) * Multiplicative.ofAdd (0, z) := by
    apply Multiplicative.toAdd.injective
    simp [hxz]
  refine ⟨quotientPauliMulEquiv n (Multiplicative.ofAdd (x, 0)),
    ⟨pauliXUnitary x, ⟨x, rfl⟩, by
      apply Subtype.ext
      have hZ0 : pauliZString (0 : Fin n → ZMod 2) = 0 := by
        ext j
        rw [pauliZString_apply_eq]
        simp
      rw [quotientPauliMulEquiv_apply, hZ0]
      refine congrArg (projectiveUnitaryMk n) ?_
      ext c d
      change pauliStringMat (pauliXString x) c d =
        ((pauliStringMat (pauliXString x) * pauliStringMat 0 :
          Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) c d
      rw [pauliStringMat_zero, mul_one]⟩,
    quotientPauliMulEquiv n (Multiplicative.ofAdd (0, z)), ?_, ?_⟩
  · rw [mem_unitaryPauliSubgroup_iff]
    refine ⟨quotientPauliMulEquiv n (Multiplicative.ofAdd (0, z)), ?_⟩
    have hX0 : pauliXString (0 : Fin n → ZMod 2) = 0 := by
      ext j
      rw [pauliXString_apply_eq]
      simp
    rw [quotientPauliMulEquiv_apply, hX0]
    have hZeq : projectiveUnitaryMk n
        (pauliStringUnitary 0 * pauliStringUnitary (pauliZString z)) =
        projectiveUnitaryMk n (pauliStringUnitary (pauliZString z)) := by
      refine congrArg (projectiveUnitaryMk n) ?_
      ext c d
      change ((pauliStringMat 0 * pauliStringMat (pauliZString z) :
          Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) c d =
        pauliStringMat (pauliZString z) c d
      rw [pauliStringMat_zero, one_mul]
    rw [hZeq]
    have hinv_U : (U⁻¹).1 = U.1ᴴ := by
      change star U.1 = U.1ᴴ
      rw [Matrix.star_eq_conjTranspose]
    have hconj_unit : U⁻¹ * pauliStringUnitary (pauliZString z) * (U⁻¹)⁻¹ =
        pauliStringUnitary (pauliZString z) := by
      ext c d
      change ((U⁻¹).1 * pauliStringMat (pauliZString z) * ((U⁻¹)⁻¹).1) c d =
        pauliStringMat (pauliZString z) c d
      rw [inv_inv, hinv_U, diagonal_conj_pauliZString U hdiag z]
    simpa only [map_mul, map_inv] using congrArg (projectiveUnitaryMk n) hconj_unit
  · rw [hp, map_mul]

private noncomputable def hadamardAllUnitary (n : ℕ) :
    Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  ⟨piKronecker fun _ ↦ hadamardBoolMat, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      piKronecker_conjTranspose, piKronecker_mul]
    simp only [hadamardBoolMat_conjTranspose, hadamardBoolMat_mul_self]
    exact piKronecker_one⟩

private lemma bool_mat_mul_conjTranspose_apply (A B : Matrix Bool Bool ℂ) (x y : Bool) :
    (A * B * Aᴴ) x y =
      (A x true * B true true + A x false * B false true) * star (A y true) +
        (A x true * B true false + A x false * B false false) * star (A y false) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_bool]

private lemma hadamardAllUnitary_mem_cliffordGroup (n : ℕ) :
    hadamardAllUnitary n ∈ cliffordGroup n := by
  rw [mem_cliffordGroup_iff]
  rintro P ⟨c, u, hc, hP⟩
  let f : Fin 4 → Fin 4
    | 0 => 0
    | 1 => 3
    | 2 => 2
    | 3 => 1
  let s : Fin 4 → ℂ
    | 2 => -1
    | _ => 1
  have h1 : ∀ a : Fin 4, hadamardBoolMat * pauliSingleMat a * hadamardBoolMatᴴ =
      s a • pauliSingleMat (f a) := by
    intro a
    have hstar : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
      rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
    have hinv2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 2 = (2 : ℂ)⁻¹ := by
      rw [sq, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    fin_cases a <;> ext b c <;>
      · rw [bool_mat_mul_conjTranspose_apply]
        cases b <;> cases c <;>
          simp [f, s, hadamardBoolMat_apply, hstar] <;> ring_nf <;> rw [hinv2] <;> ring
  have hs_mem : (∏ j : Fin n, s (u j)) ∈ ({1, -1, Complex.I, -Complex.I} : Set ℂ) := by
    classical
    refine Finset.prod_induction (fun j ↦ s (u j))
      (fun z ↦ z ∈ ({1, -1, Complex.I, -Complex.I} : Set ℂ))
      (fun _ _ ha hb ↦ ?_) (by simp) fun j _ ↦ ?_
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb ⊢
      rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> simp
    · rcases u j with ⟨_ | _ | _ | _ | _, ha⟩
      · simp [s]
      · simp [s]
      · simp [s]
      · simp [s]
      · omega
  refine ⟨c * ∏ j, s (u j), fun j ↦ f (u j), ?_, ?_⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc hs_mem ⊢
    rcases hc with rfl | rfl | rfl | rfl <;> rcases hs_mem with hs | hs | hs | hs <;>
      rw [hs] <;> simp
  · have hinv : ((hadamardAllUnitary n)⁻¹).1 = (hadamardAllUnitary n).1ᴴ := by
      change star (hadamardAllUnitary n).1 = (hadamardAllUnitary n).1ᴴ
      rw [Matrix.star_eq_conjTranspose]
    change (hadamardAllUnitary n).1 * P.1 * ((hadamardAllUnitary n)⁻¹).1 =
      (c * ∏ j, s (u j)) • pauliStringMat fun j ↦ f (u j)
    rw [hP, hinv, Matrix.mul_smul, Matrix.smul_mul]
    ext x y
    simp only [hadamardAllUnitary, Matrix.smul_apply, piKronecker_conjTranspose,
      pauliStringMat_def, piKronecker_mul, piKronecker_apply, smul_eq_mul]
    simp_rw [h1, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.prod_mul_distrib]
    ring

private lemma hadamardAllMat_conj_pauliZString {n : ℕ} (z : Fin n → ZMod 2) :
    (hadamardAllUnitary n).1 * pauliStringMat (pauliZString z) * (hadamardAllUnitary n).1ᴴ =
      pauliStringMat (pauliXString z) := by
  have h1 : ∀ a : ZMod 2,
      hadamardBoolMat * pauliSingleMat (if a = 0 then 0 else 3) * hadamardBoolMatᴴ =
        pauliSingleMat (if a = 0 then 0 else 1) := by
    intro a
    have hstar : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
      rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
    have hinv2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 2 = (2 : ℂ)⁻¹ := by
      rw [sq, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    by_cases ha : a = 0 <;> ext b c <;>
      · rw [bool_mat_mul_conjTranspose_apply]
        cases b <;> cases c <;>
          simp [ha, hadamardBoolMat_apply, hstar] <;> ring_nf <;> rw [hinv2] <;> ring
  ext x y
  simp only [hadamardAllUnitary, piKronecker_conjTranspose, pauliStringMat_def,
    piKronecker_mul, piKronecker_apply]
  exact Finset.prod_congr rfl fun j _ ↦ congrFun₂ (h1 (z j)) (x j) (y j)

private lemma hadamardAllMat_conjTranspose_eq_self (n : ℕ) :
    (hadamardAllUnitary n).1ᴴ = (hadamardAllUnitary n).1 := by
  simp only [hadamardAllUnitary, piKronecker_conjTranspose, hadamardBoolMat_conjTranspose]

private lemma hadamardAllMat_mul_self (n : ℕ) :
    (hadamardAllUnitary n).1 * (hadamardAllUnitary n).1 = 1 := by
  simp only [hadamardAllUnitary, piKronecker_mul, hadamardBoolMat_mul_self]
  exact piKronecker_one

private lemma map_hadamardAll_quotientPauliZSubgroup (n : ℕ) :
    (quotientPauliZSubgroup n).map
        (cliffordProjectiveConjHom (hadamardAllUnitary_mem_cliffordGroup n)) =
      quotientPauliXSubgroup n := by
  have hmk : ∀ z : Fin n → ZMod 2,
      projectiveUnitaryMk n (hadamardAllUnitary n) *
          (quotientPauliEquiv n (pauliZString z)).1 *
          (projectiveUnitaryMk n (hadamardAllUnitary n))⁻¹ =
        (quotientPauliEquiv n (pauliXString z)).1 := by
    intro z
    have hconj : hadamardAllUnitary n * pauliStringUnitary (pauliZString z) *
        (hadamardAllUnitary n)⁻¹ = pauliStringUnitary (pauliXString z) := by
      ext c d
      have hinv : ((hadamardAllUnitary n)⁻¹).1 = (hadamardAllUnitary n).1ᴴ := by
        change star (hadamardAllUnitary n).1 = (hadamardAllUnitary n).1ᴴ
        rw [Matrix.star_eq_conjTranspose]
      change ((hadamardAllUnitary n).1 * pauliStringMat (pauliZString z) *
          ((hadamardAllUnitary n)⁻¹).1) c d = pauliStringMat (pauliXString z) c d
      rw [hinv, hadamardAllMat_conj_pauliZString]
    simpa only [map_mul, map_inv, ← quotientPauliEquiv_apply] using
      congrArg (projectiveUnitaryMk n) hconj
  ext q
  rw [mem_map_cliffordProjectiveConjHom_quotientPauliZSubgroup_iff]
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨pauliXUnitary z, ⟨z, rfl⟩, Subtype.ext ((hmk z).symm.trans hz)⟩
  · rintro ⟨P, ⟨z, rfl⟩, rfl⟩
    exact ⟨z, hmk z⟩

/-- For every diagonal $n$-qubit unitary $U$, $v_s(U|+\rangle^{\otimes n}) = v(U)$. -/
theorem diagonal_stateStabilizerNullity_ketPlus_eq_unitaryStabilizerNullity {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) (hdiag : U.1.IsDiag) :
    stateStabilizerNullity (matAction U.1 (ketPlus n)) = unitaryStabilizerNullity U.1 := by
  let H := hadamardAllUnitary n
  have hH := hadamardAllUnitary_mem_cliffordGroup n
  have hact : matAction (U.1 * H.1) (ketZero n) = matAction U.1 (ketPlus n) := by
    rw [matAction_mul, LinearMap.comp_apply, ketPlus_def]
    rfl
  rw [← hact, stateStabilizerNullity_eq_unitaryStabilizerNullity_iff U hH]
  refine ⟨?_, ?_⟩
  · ext u
    simp only [Set.mem_ofPred_eq]
    rw [hact, diagonal_statePauliFun_ketPlus_eq_pm_one_iff U hdiag u]
    constructor
    · rintro ⟨z, hpm⟩
      refine ⟨z, ?_⟩
      have hH_self : H.1ᴴ = H.1 := hadamardAllMat_conjTranspose_eq_self n
      have hH2 : H.1 * H.1 = 1 := hadamardAllMat_mul_self n
      rcases hpm with hpos | hneg
      · left
        calc
          H.1ᴴ * U.1ᴴ * pauliStringMat u * U.1 * H.1
              = H.1 * (U.1ᴴ * pauliStringMat u * U.1) * H.1ᴴ := by
                rw [hH_self]
                simp only [mul_assoc]
          _ = H.1 * pauliStringMat (pauliXString z) * H.1ᴴ := by rw [hpos]
          _ = H.1 * (H.1 * pauliStringMat (pauliZString z) * H.1ᴴ) * H.1ᴴ := by
                rw [hadamardAllMat_conj_pauliZString]
          _ = (H.1 * H.1) * pauliStringMat (pauliZString z) * (H.1 * H.1) := by
                rw [hH_self]
                simp only [mul_assoc]
          _ = pauliStringMat (pauliZString z) := by rw [hH2, one_mul, mul_one]
      · right
        calc
          H.1ᴴ * U.1ᴴ * pauliStringMat u * U.1 * H.1
              = H.1 * (U.1ᴴ * pauliStringMat u * U.1) * H.1ᴴ := by
                rw [hH_self]
                simp only [mul_assoc]
          _ = H.1 * (-pauliStringMat (pauliXString z)) * H.1ᴴ := by rw [hneg]
          _ = -(H.1 * pauliStringMat (pauliXString z) * H.1ᴴ) := by
                rw [Matrix.mul_neg, Matrix.neg_mul]
          _ = -(H.1 * (H.1 * pauliStringMat (pauliZString z) * H.1ᴴ) * H.1ᴴ) := by
                rw [hadamardAllMat_conj_pauliZString]
          _ = -((H.1 * H.1) * pauliStringMat (pauliZString z) * (H.1 * H.1)) := by
                rw [hH_self]
                simp only [mul_assoc]
          _ = -pauliStringMat (pauliZString z) := by rw [hH2, one_mul, mul_one]
    · rintro ⟨z, hpm⟩
      refine ⟨z, ?_⟩
      have hH_self : H.1ᴴ = H.1 := hadamardAllMat_conjTranspose_eq_self n
      have hH2 : H.1 * H.1 = 1 := hadamardAllMat_mul_self n
      rcases hpm with hpos | hneg
      · left
        calc
          U.1ᴴ * pauliStringMat u * U.1
              = (H.1 * H.1) * (U.1ᴴ * pauliStringMat u * U.1) * (H.1 * H.1) := by
                rw [hH2, one_mul, mul_one]
          _ = H.1 * (H.1ᴴ * U.1ᴴ * pauliStringMat u * U.1 * H.1) * H.1ᴴ := by
                rw [hH_self]
                simp only [mul_assoc]
          _ = H.1 * pauliStringMat (pauliZString z) * H.1ᴴ := by rw [hpos]
          _ = pauliStringMat (pauliXString z) := hadamardAllMat_conj_pauliZString z
      · right
        calc
          U.1ᴴ * pauliStringMat u * U.1
              = (H.1 * H.1) * (U.1ᴴ * pauliStringMat u * U.1) * (H.1 * H.1) := by
                rw [hH2, one_mul, mul_one]
          _ = H.1 * (H.1ᴴ * U.1ᴴ * pauliStringMat u * U.1 * H.1) * H.1ᴴ := by
                rw [hH_self]
                simp only [mul_assoc]
          _ = H.1 * (-pauliStringMat (pauliZString z)) * H.1ᴴ := by rw [hneg]
          _ = -(H.1 * pauliStringMat (pauliZString z) * H.1ᴴ) := by
                rw [Matrix.mul_neg, Matrix.neg_mul]
          _ = -pauliStringMat (pauliXString z) := by rw [hadamardAllMat_conj_pauliZString]
  · intro q
    rw [map_hadamardAll_quotientPauliZSubgroup]
    exact diagonal_quotientPauliX_mul_unitaryPauliSubgroup U hdiag q

/-- For every diagonal $n$-qubit unitary $U$,
$v(U) = \sup_{C \in \mathcal{C}_n} v_s(U C|0\rangle^{\otimes n})$. -/
theorem diagonal_unitaryStabilizerNullity_eq_iSup {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) (hdiag : U.1.IsDiag) :
    unitaryStabilizerNullity U.1 =
      ⨆ C : cliffordGroup n, stateStabilizerNullity (matAction (U.1 * C.1.1) (ketZero n)) := by
  have hbdd : BddAbove (Set.range fun C : cliffordGroup n ↦
      stateStabilizerNullity (matAction (U.1 * C.1.1) (ketZero n))) :=
    ⟨unitaryStabilizerNullity U.1, by
      rintro _ ⟨C, rfl⟩
      exact stateStabilizerNullity_matAction_mul_ketZero_le U C.2⟩
  have hle : stateStabilizerNullity (matAction (U.1 * (hadamardAllUnitary n).1) (ketZero n)) ≤
      ⨆ C : cliffordGroup n, stateStabilizerNullity (matAction (U.1 * C.1.1) (ketZero n)) :=
    le_ciSup hbdd ⟨hadamardAllUnitary n, hadamardAllUnitary_mem_cliffordGroup n⟩
  have hact : matAction (U.1 * (hadamardAllUnitary n).1) (ketZero n) =
      matAction U.1 (ketPlus n) := by
    rw [matAction_mul, LinearMap.comp_apply, ketPlus_def]
    rfl
  rw [hact, diagonal_stateStabilizerNullity_ketPlus_eq_unitaryStabilizerNullity U hdiag] at hle
  exact le_antisymm hle (iSup_stateStabilizerNullity_le_unitaryStabilizerNullity U)

/-- Subtype-indexed form of Corollary 4.2: for every diagonal $n$-qubit unitary $U$, the supremum
of $v_s(U|\psi\rangle)$ over the nonempty subtype `{ψ : QubitSpace n // IsStabilizerState ψ}` of
$n$-qubit stabilizer states is achieved at $|\psi\rangle = |+\rangle^{\otimes n}$. -/
theorem diagonal_stateStabilizerNullity_ketPlus_eq_iSup_subtype {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) (hdiag : U.1.IsDiag) :
    stateStabilizerNullity (matAction U.1 (ketPlus n)) =
      ⨆ ψ : {ψ : QubitSpace n // IsStabilizerState ψ},
        stateStabilizerNullity (matAction U.1 ψ.1) := by
  let _ : Nonempty {ψ : QubitSpace n // IsStabilizerState ψ} :=
    ⟨⟨ketPlus n, isStabilizerState_ketPlus n⟩⟩
  have hbdd : BddAbove (Set.range fun ψ : {ψ : QubitSpace n // IsStabilizerState ψ} ↦
      stateStabilizerNullity (matAction U.1 ψ.1)) :=
    ⟨unitaryStabilizerNullity U.1, by
      rintro _ ⟨ψ, rfl⟩
      exact stateStabilizerNullity_le_unitaryStabilizerNullity U ψ.2⟩
  have hge : unitaryStabilizerNullity U.1 ≤
      ⨆ ψ : {ψ : QubitSpace n // IsStabilizerState ψ},
        stateStabilizerNullity (matAction U.1 ψ.1) := by
    have h1 := le_ciSup hbdd ⟨ketPlus n, isStabilizerState_ketPlus n⟩
    rwa [diagonal_stateStabilizerNullity_ketPlus_eq_unitaryStabilizerNullity U hdiag] at h1
  have hle :
      (⨆ ψ : {ψ : QubitSpace n // IsStabilizerState ψ},
        stateStabilizerNullity (matAction U.1 ψ.1)) ≤ unitaryStabilizerNullity U.1 :=
    ciSup_le fun ψ ↦ stateStabilizerNullity_le_unitaryStabilizerNullity U ψ.2
  rw [diagonal_stateStabilizerNullity_ketPlus_eq_unitaryStabilizerNullity U hdiag]
  exact le_antisymm hge hle

/-- Order-theoretic `IsGreatest` form of Corollary 4.2: for every diagonal $n$-qubit unitary $U$,
$v_s(U|+\rangle^{\otimes n})$ is the greatest element of
$\{v_s(U|\psi\rangle) : |\psi\rangle \text{ stabilizer state}\}$. -/
theorem isGreatest_diagonal_stateStabilizerNullity_ketPlus {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) (hdiag : U.1.IsDiag) :
    IsGreatest
      (Set.range fun ψ : {ψ : QubitSpace n // IsStabilizerState ψ} ↦
        stateStabilizerNullity (matAction U.1 ψ.1))
      (stateStabilizerNullity (matAction U.1 (ketPlus n))) := by
  refine ⟨⟨⟨ketPlus n, isStabilizerState_ketPlus n⟩, rfl⟩, ?_⟩
  rintro _ ⟨ψ, rfl⟩
  rw [diagonal_stateStabilizerNullity_ketPlus_eq_unitaryStabilizerNullity U hdiag]
  exact stateStabilizerNullity_le_unitaryStabilizerNullity U ψ.2

/-- For every diagonal $n$-qubit unitary $U$, the maximum of $v_s(U|\psi\rangle)$ over all
$n$-qubit stabilizer states $|\psi\rangle$ is achieved at $|\psi\rangle = |+\rangle^{\otimes n}$. -/
theorem diagonal_stateStabilizerNullity_ketPlus_eq {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) (hdiag : U.1.IsDiag) :
    stateStabilizerNullity (matAction U.1 (ketPlus n)) =
      ⨆ (ψ : QubitSpace n) (_ : IsStabilizerState ψ), stateStabilizerNullity (matAction U.1 ψ) := by
  have hvU_nonneg : 0 ≤ unitaryStabilizerNullity U.1 := unitaryStabilizerNullity_nonneg U
  have hinner_le : ∀ ψ : QubitSpace n,
      (⨆ (_ : IsStabilizerState ψ), stateStabilizerNullity (matAction U.1 ψ)) ≤
        unitaryStabilizerNullity U.1 := by
    intro ψ
    by_cases hψ : IsStabilizerState ψ
    · rw [ciSup_pos hψ]
      exact stateStabilizerNullity_le_unitaryStabilizerNullity U hψ
    · rw [iSup, Set.range_eq_empty_iff.mpr (isEmpty_Prop.mpr hψ), Real.sSup_empty]
      exact hvU_nonneg
  have hbdd : BddAbove (Set.range fun ψ : QubitSpace n ↦
      ⨆ (_ : IsStabilizerState ψ), stateStabilizerNullity (matAction U.1 ψ)) :=
    ⟨unitaryStabilizerNullity U.1, by rintro _ ⟨ψ, rfl⟩; exact hinner_le ψ⟩
  have hge : unitaryStabilizerNullity U.1 ≤
      ⨆ (ψ : QubitSpace n) (_ : IsStabilizerState ψ), stateStabilizerNullity (matAction U.1 ψ) := by
    have h1 := le_ciSup hbdd (ketPlus n)
    rwa [ciSup_pos (isStabilizerState_ketPlus n),
      diagonal_stateStabilizerNullity_ketPlus_eq_unitaryStabilizerNullity U hdiag] at h1
  rw [diagonal_stateStabilizerNullity_ketPlus_eq_unitaryStabilizerNullity U hdiag]
  exact le_antisymm hge (ciSup_le hinner_le)

end DiagonalUnitaries

end Papers.arxiv_2103_09999
