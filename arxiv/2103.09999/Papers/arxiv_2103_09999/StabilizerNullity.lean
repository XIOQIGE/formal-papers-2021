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

public import Papers.arxiv_2103_09999.PauliFunction

import Mathlib.GroupTheory.Index

/-!
# Basic Properties of Unitary Stabilizer Nullity and Unitary $T$-Count Lower Bounds

Formalization of Section 3.2 and the unitary gate-synthesis and $T$-count lower bounds in
Section 4.1 of Jiaqing Jiang and Xin Wang, "Lower bound for the T count via unitary stabilizer
nullity", `arXiv:2103.09999v2`:

1. **Faithfulness** (`unitaryPauliOneCount_le`, `unitaryStabilizerNullity_nonneg`,
   `unitaryPauliOneCount_eq_four_pow_iff`, `unitaryStabilizerNullity_eq_zero_iff`):
   $s(U) \le 4^n$ and $v(U) \ge 0$, with $s(U) = 4^n \iff v(U) = 0 \iff U \in \mathcal{C}_n$.
2. **Clifford invariance** (`unitaryPauliOneCount_mul_left_of_mem_cliffordGroup`,
   `unitaryStabilizerNullity_mul_left_of_mem_cliffordGroup`,
   `unitaryPauliOneCount_mul_right_of_mem_cliffordGroup`,
   `unitaryStabilizerNullity_mul_right_of_mem_cliffordGroup`):
   $s(VU) = s(UV) = s(U)$ and $v(VU) = v(UV) = v(U)$ for every $V \in \mathcal{C}_n$.
3. **Additivity under tensor product** (`unitaryPauliFun_tensorMat`,
   `unitaryPauliOneCount_tensorMat`, `unitaryStabilizerNullity_tensorMat`):
   $P_{U \otimes V}(\mathbf{u}_1\mathbf{u}_2|\mathbf{v}_1\mathbf{v}_2) =
   P_U(\mathbf{u}_1|\mathbf{v}_1) P_V(\mathbf{u}_2|\mathbf{v}_2)$, $s(U \otimes V) = s(U)s(V)$, and
   $v(U \otimes V) = v(U) + v(V)$.
4. **Subgroup intersection and Lagrange product identity**
   (`natCard_unitaryPauliSubgroup_inf_le`, `subgroup_card_mul_card_eq_card_mul_card_inf`,
   `natCard_set_mul_eq_div`, `subgroup_card_mul_card_le`):
   $|\mathcal{P}_{U^\dagger} \cap \mathcal{P}_V| \le s(UV)$,
   $|A \cdot B| = (|A| \cdot |B|) / |A \cap B|$, and
   $|A||B| = |AB||A \cap B| \le |H||A \cap B|$.
5. **Sub-additivity under composition** (`unitaryPauliOneCount_mul_le`,
   `unitaryStabilizerNullity_mul_le`):
   $s(U)s(V) \le 4^n s(UV)$ and $v(UV) \le v(U) + v(V)$.
6. **Lower bounds for unitary $T$-count and gate synthesis** (`unitaryStabilizerNullity_tGateMat`,
   `unitaryStabilizerNullity_tGateUnitary`, `unitaryStabilizerNullity_le_gateSynthesisCount`,
   `unitaryStabilizerNullity_div_le_gateSynthesisCount`,
   `unitaryStabilizerNullity_div_le_gateSynthesisCount_of_forall_le`,
   `unitaryStabilizerNullity_div_le_gateSynthesisCount_tensor`,
   `unitaryStabilizerNullity_le_tCount`, `unitaryStabilizerNullity_le_of_tCount_eq`):
   $v(T^{(j)}) = 1$, $v(U)/v(W) \le t_S(U)$, and $v(U) \le t(U)$.

## Main declarations

- `Papers.arxiv_2103_09999.unitaryPauliOneCount_le`,
  `Papers.arxiv_2103_09999.unitaryStabilizerNullity_nonneg`,
  `Papers.arxiv_2103_09999.unitaryPauliOneCount_eq_four_pow_iff`,
  `Papers.arxiv_2103_09999.unitaryStabilizerNullity_eq_zero_iff`: faithfulness of unitary
  stabilizer nullity.
- `Papers.arxiv_2103_09999.unitaryPauliOneCount_mul_left_of_mem_cliffordGroup`,
  `Papers.arxiv_2103_09999.unitaryStabilizerNullity_mul_left_of_mem_cliffordGroup`,
  `Papers.arxiv_2103_09999.unitaryPauliOneCount_mul_right_of_mem_cliffordGroup`,
  `Papers.arxiv_2103_09999.unitaryStabilizerNullity_mul_right_of_mem_cliffordGroup`: Clifford
  invariance.
- `Papers.arxiv_2103_09999.unitaryPauliFun_tensorMat`,
  `Papers.arxiv_2103_09999.unitaryPauliOneCount_tensorMat`,
  `Papers.arxiv_2103_09999.unitaryStabilizerNullity_tensorMat`: tensor-product additivity.
- `Papers.arxiv_2103_09999.natCard_unitaryPauliSubgroup_inf_le`,
  `Papers.arxiv_2103_09999.subgroup_card_mul_card_eq_card_mul_card_inf`,
  `Papers.arxiv_2103_09999.natCard_set_mul_eq_div`,
  `Papers.arxiv_2103_09999.subgroup_card_mul_card_le`,
  `Papers.arxiv_2103_09999.unitaryPauliOneCount_mul_le`,
  `Papers.arxiv_2103_09999.unitaryStabilizerNullity_mul_le`: subgroup intersection bound,
  Lagrange product lemma, and sub-additivity under composition.
- `Papers.arxiv_2103_09999.unitaryStabilizerNullity_tGateMat`,
  `Papers.arxiv_2103_09999.unitaryStabilizerNullity_tGateUnitary`,
  `Papers.arxiv_2103_09999.unitaryStabilizerNullity_le_gateSynthesisCount`,
  `Papers.arxiv_2103_09999.unitaryStabilizerNullity_div_le_gateSynthesisCount`,
  `Papers.arxiv_2103_09999.unitaryStabilizerNullity_div_le_gateSynthesisCount_of_forall_le`,
  `Papers.arxiv_2103_09999.unitaryStabilizerNullity_div_le_gateSynthesisCount_tensor`,
  `Papers.arxiv_2103_09999.unitaryStabilizerNullity_le_tCount`,
  `Papers.arxiv_2103_09999.unitaryStabilizerNullity_le_of_tCount_eq`: unitary $T$-count and
  general gate synthesis lower bounds.

## Source correspondence

- `final-version-0202.tex`
  (`arXiv:2103.09999v2`, Sections 3.2 and 4.1):
  - Section 3.2, ``: `unitaryPauliOneCount_le`,
    `unitaryStabilizerNullity_nonneg`, `unitaryPauliOneCount_eq_four_pow_iff`,
    `unitaryStabilizerNullity_eq_zero_iff`.
  - Section 3.2, ``: `unitaryPauliOneCount_mul_left_of_mem_cliffordGroup`,
    `unitaryStabilizerNullity_mul_left_of_mem_cliffordGroup`,
    `unitaryPauliOneCount_mul_right_of_mem_cliffordGroup`,
    `unitaryStabilizerNullity_mul_right_of_mem_cliffordGroup`.
  - Section 3.2, ``: `unitaryPauliFun_tensorMat`,
    `unitaryPauliOneCount_tensorMat`, `unitaryStabilizerNullity_tensorMat`.
  - Section 3.2, ``: `natCard_unitaryPauliSubgroup_inf_le`.
  - Section 3.2, ``: `subgroup_card_mul_card_eq_card_mul_card_inf`,
    `natCard_set_mul_eq_div`, `subgroup_card_mul_card_le`.
  - Section 3.2, ``: `unitaryPauliOneCount_mul_le`,
    `unitaryStabilizerNullity_mul_le`.
  - Section 4.1, ``: `unitaryStabilizerNullity_tGateMat`,
    `unitaryStabilizerNullity_tGateUnitary`, `unitaryStabilizerNullity_le_tCount`,
    `unitaryStabilizerNullity_le_of_tCount_eq`.
  - Section 4.1, ``: `unitaryStabilizerNullity_le_gateSynthesisCount`,
    `unitaryStabilizerNullity_div_le_gateSynthesisCount`,
    `unitaryStabilizerNullity_div_le_gateSynthesisCount_of_forall_le`,
    `unitaryStabilizerNullity_div_le_gateSynthesisCount_tensor`.

-/

public section

open scoped ComplexOrder InnerProductSpace Kronecker Matrix MatrixOrder Pointwise
open PaperLib PaperLib.QuantumInformation

namespace Papers.arxiv_2103_09999

private noncomputable instance instFiniteQuotientPauliGroup (n : ℕ) :
    Finite (quotientPauliGroup n) :=
  Nat.finite_of_card_ne_zero (by rw [natCard_quotientPauliGroup]; positivity)

section Faithfulness

/-- The number $s(U)$ of $\pm 1$ entries in the unitary Pauli function of an $n$-qubit unitary $U$
is at most $4^n$. -/
theorem unitaryPauliOneCount_le {n : ℕ} (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    unitaryPauliOneCount U.1 ≤ 4 ^ n := by
  obtain ⟨k, hk, hcount, _⟩ := exists_nat_unitaryStabilizerNullity U
  rw [hcount, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  exact Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)

/-- The unitary stabilizer nullity $v(U)$ of any $n$-qubit unitary $U$ is nonnegative. -/
theorem unitaryStabilizerNullity_nonneg {n : ℕ} (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    0 ≤ unitaryStabilizerNullity U.1 := by
  obtain ⟨k, _, _, hnull⟩ := exists_nat_unitaryStabilizerNullity U
  rw [hnull]
  exact Nat.cast_nonneg k

/-- Faithfulness in terms of $s(U)$: $s(U) = 4^n$ if and only if $U$ belongs to the Clifford group
$\mathcal{C}_n$. -/
theorem unitaryPauliOneCount_eq_four_pow_iff {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    unitaryPauliOneCount U.1 = 4 ^ n ↔ U ∈ cliffordGroup n := by
  constructor
  · intro hcount
    have hcard : Nat.card (unitaryPauliSubgroup U) = Nat.card (quotientPauliGroup n) := by
      rw [natCard_unitaryPauliSubgroup_eq_unitaryPauliOneCount, hcount, natCard_quotientPauliGroup]
    have htop : unitaryPauliSubgroup U = ⊤ :=
      Subgroup.eq_top_of_card_eq (unitaryPauliSubgroup U) hcard
    have hUinv : U⁻¹ ∈ cliffordGroup n := by
      rw [mem_cliffordGroup_iff_projective_conj_mem]
      intro q hq
      have hmem : (⟨q, hq⟩ : quotientPauliGroup n) ∈ unitaryPauliSubgroup U := by
        rw [htop]
        exact Subgroup.mem_top _
      have hconj := (mem_unitaryPauliSubgroup_iff_conj_mem U ⟨q, hq⟩).mp hmem
      simpa [map_inv] using hconj
    simpa using (cliffordGroup n).inv_mem hUinv
  · intro hU
    exact (unitaryStabilizerNullity_eq_zero_of_mem_cliffordGroup hU).1

/-- Faithfulness of unitary stabilizer nullity: $v(U) = 0$ if and only if $U$ belongs to the
Clifford group $\mathcal{C}_n$. -/
theorem unitaryStabilizerNullity_eq_zero_iff {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    unitaryStabilizerNullity U.1 = 0 ↔ U ∈ cliffordGroup n := by
  constructor
  · intro hnull
    obtain ⟨k, hk, hcount, hk_eq⟩ := exists_nat_unitaryStabilizerNullity U
    rw [hk_eq, Nat.cast_eq_zero] at hnull
    subst hnull
    rw [← unitaryPauliOneCount_eq_four_pow_iff, hcount, Nat.sub_zero, pow_mul]
    norm_num
  · intro hU
    exact (unitaryStabilizerNullity_eq_zero_of_mem_cliffordGroup hU).2

end Faithfulness

section CliffordInvariance

private noncomputable def cliffordConjQuotientPauliEquiv {n : ℕ}
    {V : Matrix.unitaryGroup (Fin n → Bool) ℂ} (hV : V ∈ cliffordGroup n) :
    quotientPauliGroup n ≃ quotientPauliGroup n where
  toFun q :=
    ⟨projectiveUnitaryMk n V * q.1 * (projectiveUnitaryMk n V)⁻¹,
      (mem_cliffordGroup_iff_projective_conj_mem V).mp hV q.1 q.2⟩
  invFun q :=
    ⟨(projectiveUnitaryMk n V)⁻¹ * q.1 * projectiveUnitaryMk n V, by
      have hconj :=
        (mem_cliffordGroup_iff_projective_conj_mem V⁻¹).mp ((cliffordGroup n).inv_mem hV) q.1 q.2
      simpa [map_inv] using hconj⟩
  left_inv q := Subtype.ext (by group)
  right_inv q := Subtype.ext (by group)

/-- Left multiplication by a Clifford unitary $V \in \mathcal{C}_n$ leaves $s(U)$ invariant:
$s(VU) = s(U)$. -/
theorem unitaryPauliOneCount_mul_left_of_mem_cliffordGroup {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ)
    {V : Matrix.unitaryGroup (Fin n → Bool) ℂ} (hV : V ∈ cliffordGroup n) :
    unitaryPauliOneCount (V.1 * U.1) = unitaryPauliOneCount U.1 := by
  change unitaryPauliOneCount (V * U).1 = unitaryPauliOneCount U.1
  rw [← natCard_unitaryPauliSubgroup_eq_unitaryPauliOneCount,
    ← natCard_unitaryPauliSubgroup_eq_unitaryPauliOneCount]
  let φ := cliffordConjQuotientPauliEquiv hV
  let e : unitaryPauliSubgroup U ≃ unitaryPauliSubgroup (V * U) :=
    { toFun := fun q ↦
        ⟨φ q.1, by
          obtain ⟨r, hr⟩ := (mem_unitaryPauliSubgroup_iff U q.1).mp q.2
          refine (mem_unitaryPauliSubgroup_iff (V * U) (φ q.1)).mpr ⟨r, ?_⟩
          change projectiveUnitaryMk n (V * U) * r.1 * (projectiveUnitaryMk n (V * U))⁻¹ =
            projectiveUnitaryMk n V * q.1.1 * (projectiveUnitaryMk n V)⁻¹
          rw [map_mul, ← hr]
          group⟩
      invFun := fun q ↦
        ⟨φ.symm q.1, by
          obtain ⟨r, hr⟩ := (mem_unitaryPauliSubgroup_iff (V * U) q.1).mp q.2
          refine (mem_unitaryPauliSubgroup_iff U (φ.symm q.1)).mpr ⟨r, ?_⟩
          change projectiveUnitaryMk n U * r.1 * (projectiveUnitaryMk n U)⁻¹ =
            (projectiveUnitaryMk n V)⁻¹ * q.1.1 * projectiveUnitaryMk n V
          rw [← hr, map_mul]
          group⟩
      left_inv := fun q ↦ Subtype.ext (φ.left_inv q.1)
      right_inv := fun q ↦ Subtype.ext (φ.right_inv q.1) }
  exact (Nat.card_congr e).symm

/-- Left multiplication by a Clifford unitary $V \in \mathcal{C}_n$ leaves unitary stabilizer
nullity invariant: $v(VU) = v(U)$. -/
theorem unitaryStabilizerNullity_mul_left_of_mem_cliffordGroup {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ)
    {V : Matrix.unitaryGroup (Fin n → Bool) ℂ} (hV : V ∈ cliffordGroup n) :
    unitaryStabilizerNullity (V.1 * U.1) = unitaryStabilizerNullity U.1 := by
  rw [unitaryStabilizerNullity_def, unitaryStabilizerNullity_def,
    unitaryPauliOneCount_mul_left_of_mem_cliffordGroup U hV]

/-- Right multiplication by a Clifford unitary $V \in \mathcal{C}_n$ leaves $s(U)$ invariant:
$s(UV) = s(U)$. -/
theorem unitaryPauliOneCount_mul_right_of_mem_cliffordGroup {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ)
    {V : Matrix.unitaryGroup (Fin n → Bool) ℂ} (hV : V ∈ cliffordGroup n) :
    unitaryPauliOneCount (U.1 * V.1) = unitaryPauliOneCount U.1 := by
  change unitaryPauliOneCount (U * V).1 = unitaryPauliOneCount U.1
  rw [← natCard_unitaryPauliSubgroup_eq_unitaryPauliOneCount,
    ← natCard_unitaryPauliSubgroup_eq_unitaryPauliOneCount]
  let φ := cliffordConjQuotientPauliEquiv hV
  have hsub : unitaryPauliSubgroup (U * V) = unitaryPauliSubgroup U := by
    ext q
    rw [mem_unitaryPauliSubgroup_iff, mem_unitaryPauliSubgroup_iff]
    constructor
    · rintro ⟨r, hr⟩
      refine ⟨φ r, ?_⟩
      change projectiveUnitaryMk n U * (projectiveUnitaryMk n V * r.1 *
        (projectiveUnitaryMk n V)⁻¹) * (projectiveUnitaryMk n U)⁻¹ = q.1
      rw [← hr, map_mul]
      group
    · rintro ⟨r, hr⟩
      refine ⟨φ.symm r, ?_⟩
      change projectiveUnitaryMk n (U * V) * ((projectiveUnitaryMk n V)⁻¹ * r.1 *
        (projectiveUnitaryMk n V)) * (projectiveUnitaryMk n (U * V))⁻¹ = q.1
      rw [map_mul, ← hr]
      group
  rw [hsub]

/-- Right multiplication by a Clifford unitary $V \in \mathcal{C}_n$ leaves unitary stabilizer
nullity invariant: $v(UV) = v(U)$. -/
theorem unitaryStabilizerNullity_mul_right_of_mem_cliffordGroup {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ)
    {V : Matrix.unitaryGroup (Fin n → Bool) ℂ} (hV : V ∈ cliffordGroup n) :
    unitaryStabilizerNullity (U.1 * V.1) = unitaryStabilizerNullity U.1 := by
  rw [unitaryStabilizerNullity_def, unitaryStabilizerNullity_def,
    unitaryPauliOneCount_mul_right_of_mem_cliffordGroup U hV]

end CliffordInvariance

section TensorAdditivity

private lemma trace_tensorMat {n m : ℕ}
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (B : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) :
    (tensorMat A B).trace = A.trace * B.trace := by
  simp only [Matrix.trace, Matrix.diag_apply]
  rw [← Equiv.sum_comp (splitBitEquiv n m).symm, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rw [tensorMat_apply]
  have h1 : (fun i : Fin n ↦ (splitBitEquiv n m).symm (x, y) (Fin.castAdd m i)) = x :=
    funext fun i ↦ Fin.append_left x y i
  have h2 : (fun j : Fin m ↦ (splitBitEquiv n m).symm (x, y) (Fin.natAdd n j)) = y :=
    funext fun j ↦ Fin.append_right x y j
  rw [h1, h2]

/-- Factorization of the unitary Pauli function under tensor product:
$P_{U \otimes V}(\mathbf{u}_1\mathbf{u}_2|\mathbf{v}_1\mathbf{v}_2) =
P_U(\mathbf{u}_1|\mathbf{v}_1) P_V(\mathbf{u}_2|\mathbf{v}_2)$. -/
theorem unitaryPauliFun_tensorMat {n m : ℕ}
    (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (V : Matrix (Fin m → Bool) (Fin m → Bool) ℂ)
    (u₁ v₁ : Fin n → Fin 4) (u₂ v₂ : Fin m → Fin 4) :
    unitaryPauliFun (tensorMat U V) (Fin.append u₁ u₂) (Fin.append v₁ v₂) =
      unitaryPauliFun U u₁ v₁ * unitaryPauliFun V u₂ v₂ := by
  have hmat :
      pauliStringMat (Fin.append u₁ u₂) * tensorMat U V *
        pauliStringMat (Fin.append v₁ v₂) * (tensorMat U V)ᴴ =
      tensorMat (pauliStringMat u₁ * U * pauliStringMat v₁ * Uᴴ)
        (pauliStringMat u₂ * V * pauliStringMat v₂ * Vᴴ) := by
    rw [pauliStringMat_append, pauliStringMat_append, tensorMat_conjTranspose,
      tensorMat_mul, tensorMat_mul, tensorMat_mul]
  have hcomplex :
      ((unitaryPauliFun (tensorMat U V) (Fin.append u₁ u₂) (Fin.append v₁ v₂) : ℝ) : ℂ) =
      (((unitaryPauliFun U u₁ v₁ * unitaryPauliFun V u₂ v₂ : ℝ)) : ℂ) := by
    rw [Complex.ofReal_mul, unitaryPauliFun_ofReal_eq, unitaryPauliFun_ofReal_eq,
      unitaryPauliFun_ofReal_eq, hmat, trace_tensorMat, pow_add]
    ring
  exact Complex.ofReal_injective hcomplex

private lemma mul_eq_pm_one_iff_of_abs_le_one {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    x * y = 1 ∨ x * y = -1 ↔ (x = 1 ∨ x = -1) ∧ (y = 1 ∨ y = -1) := by
  constructor
  · intro hxy
    have hxy_sq : x ^ 2 * y ^ 2 = 1 := by
      rcases hxy with h1 | h1
      · calc x ^ 2 * y ^ 2 = (x * y) ^ 2 := by ring
          _ = 1 := by rw [h1]; norm_num
      · calc x ^ 2 * y ^ 2 = (x * y) ^ 2 := by ring
          _ = 1 := by rw [h1]; norm_num
    have hx_sq_le : x ^ 2 ≤ 1 := by nlinarith [abs_nonneg x, sq_abs x]
    have hy_sq_le : y ^ 2 ≤ 1 := by nlinarith [abs_nonneg y, sq_abs y]
    have hx_sq_eq : x ^ 2 = 1 := by nlinarith [sq_nonneg x, sq_nonneg y]
    have hy_sq_eq : y ^ 2 = 1 := by nlinarith [sq_nonneg x, sq_nonneg y]
    have hx_pm : x = 1 ∨ x = -1 := by
      have hfac : (x - 1) * (x + 1) = 0 := by linear_combination hx_sq_eq
      rcases mul_eq_zero.mp hfac with h1 | h1
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h1)
    have hy_pm : y = 1 ∨ y = -1 := by
      have hfac : (y - 1) * (y + 1) = 0 := by linear_combination hy_sq_eq
      rcases mul_eq_zero.mp hfac with h1 | h1
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h1)
    exact ⟨hx_pm, hy_pm⟩
  · rintro ⟨hx_pm, hy_pm⟩
    rcases hx_pm with rfl | rfl <;> rcases hy_pm with rfl | rfl <;> norm_num

private def splitPauliStringEquiv (n m : ℕ) :
    (Fin (n + m) → Fin 4) ≃ (Fin n → Fin 4) × (Fin m → Fin 4) where
  toFun u := (fun i ↦ u (Fin.castAdd m i), fun j ↦ u (Fin.natAdd n j))
  invFun p := Fin.append p.1 p.2
  left_inv u := by ext k; exact Fin.addCases (fun i ↦ by simp) (fun j ↦ by simp) k
  right_inv p := by ext i <;> simp

/-- Multiplicativity of $s(\cdot)$ under tensor product: $s(U \otimes V) = s(U) s(V)$. -/
theorem unitaryPauliOneCount_tensorMat {n m : ℕ}
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (V : Matrix.unitaryGroup (Fin m → Bool) ℂ) :
    unitaryPauliOneCount (tensorMat U.1 V.1) =
      unitaryPauliOneCount U.1 * unitaryPauliOneCount V.1 := by
  let SU := Finset.univ.filter fun p : (Fin n → Fin 4) × (Fin n → Fin 4) ↦
    unitaryPauliFun U.1 p.1 p.2 = 1 ∨ unitaryPauliFun U.1 p.1 p.2 = -1
  let SV := Finset.univ.filter fun q : (Fin m → Fin 4) × (Fin m → Fin 4) ↦
    unitaryPauliFun V.1 q.1 q.2 = 1 ∨ unitaryPauliFun V.1 q.1 q.2 = -1
  let SUV := Finset.univ.filter fun r : (Fin (n + m) → Fin 4) × (Fin (n + m) → Fin 4) ↦
    unitaryPauliFun (tensorMat U.1 V.1) r.1 r.2 = 1 ∨
      unitaryPauliFun (tensorMat U.1 V.1) r.1 r.2 = -1
  let e : SUV ≃ SU × SV :=
    { toFun := fun r ↦
        let p := (splitPauliStringEquiv n m r.1.1, splitPauliStringEquiv n m r.1.2)
        have hr1 : Fin.append p.1.1 p.1.2 = r.1.1 :=
          (splitPauliStringEquiv n m).symm_apply_apply r.1.1
        have hr2 : Fin.append p.2.1 p.2.2 = r.1.2 :=
          (splitPauliStringEquiv n m).symm_apply_apply r.1.2
        have hpm := (Finset.mem_filter.mp r.2).2
        have hmul : unitaryPauliFun U.1 p.1.1 p.2.1 * unitaryPauliFun V.1 p.1.2 p.2.2 = 1 ∨
            unitaryPauliFun U.1 p.1.1 p.2.1 * unitaryPauliFun V.1 p.1.2 p.2.2 = -1 := by
          rwa [← unitaryPauliFun_tensorMat, hr1, hr2]
        have hboth := (mul_eq_pm_one_iff_of_abs_le_one
          (abs_unitaryPauliFun_le_one U p.1.1 p.2.1)
          (abs_unitaryPauliFun_le_one V p.1.2 p.2.2)).mp hmul
        (⟨(p.1.1, p.2.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hboth.1⟩⟩,
          ⟨(p.1.2, p.2.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hboth.2⟩⟩)
      invFun := fun pq ↦
        let u := Fin.append pq.1.1.1 pq.2.1.1
        let v := Fin.append pq.1.1.2 pq.2.1.2
        have hmul : unitaryPauliFun (tensorMat U.1 V.1) u v = 1 ∨
            unitaryPauliFun (tensorMat U.1 V.1) u v = -1 := by
          rw [unitaryPauliFun_tensorMat]
          exact (mul_eq_pm_one_iff_of_abs_le_one
            (abs_unitaryPauliFun_le_one U _ _)
            (abs_unitaryPauliFun_le_one V _ _)).mpr
            ⟨(Finset.mem_filter.mp pq.1.2).2, (Finset.mem_filter.mp pq.2.2).2⟩
        ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmul⟩⟩
      left_inv := fun r ↦ Subtype.ext (Prod.ext
        ((splitPauliStringEquiv n m).symm_apply_apply r.1.1)
        ((splitPauliStringEquiv n m).symm_apply_apply r.1.2))
      right_inv := fun pq ↦ by
        rcases pq with ⟨⟨⟨u₁, v₁⟩, hp⟩, ⟨⟨u₂, v₂⟩, hq⟩⟩
        have h1 : (splitPauliStringEquiv n m (Fin.append u₁ u₂)).1 = u₁ :=
          congrArg Prod.fst ((splitPauliStringEquiv n m).apply_symm_apply (u₁, u₂))
        have h2 : (splitPauliStringEquiv n m (Fin.append u₁ u₂)).2 = u₂ :=
          congrArg Prod.snd ((splitPauliStringEquiv n m).apply_symm_apply (u₁, u₂))
        have h3 : (splitPauliStringEquiv n m (Fin.append v₁ v₂)).1 = v₁ :=
          congrArg Prod.fst ((splitPauliStringEquiv n m).apply_symm_apply (v₁, v₂))
        have h4 : (splitPauliStringEquiv n m (Fin.append v₁ v₂)).2 = v₂ :=
          congrArg Prod.snd ((splitPauliStringEquiv n m).apply_symm_apply (v₁, v₂))
        exact Prod.ext (Subtype.ext (Prod.ext h1 h3)) (Subtype.ext (Prod.ext h2 h4)) }
  rw [unitaryPauliOneCount_def, unitaryPauliOneCount_def, unitaryPauliOneCount_def]
  simpa using Fintype.card_congr e

private lemma unitaryPauliOneCount_pos {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    0 < unitaryPauliOneCount U.1 := by
  rw [← natCard_unitaryPauliSubgroup_eq_unitaryPauliOneCount]
  exact Nat.card_pos

/-- Additivity of unitary stabilizer nullity under tensor product:
$v(U \otimes V) = v(U) + v(V)$. -/
theorem unitaryStabilizerNullity_tensorMat {n m : ℕ}
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (V : Matrix.unitaryGroup (Fin m → Bool) ℂ) :
    unitaryStabilizerNullity (tensorMat U.1 V.1) =
      unitaryStabilizerNullity U.1 + unitaryStabilizerNullity V.1 := by
  have hU : (unitaryPauliOneCount U.1 : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (unitaryPauliOneCount_pos U).ne'
  have hV : (unitaryPauliOneCount V.1 : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (unitaryPauliOneCount_pos V).ne'
  have hlog :
      Real.logb 2 (unitaryPauliOneCount (tensorMat U.1 V.1) : ℝ) =
        Real.logb 2 (unitaryPauliOneCount U.1 : ℝ) +
          Real.logb 2 (unitaryPauliOneCount V.1 : ℝ) := by
    rw [unitaryPauliOneCount_tensorMat, Nat.cast_mul, Real.logb_mul hU hV]
  rw [unitaryStabilizerNullity_def, unitaryStabilizerNullity_def, unitaryStabilizerNullity_def,
    hlog]
  push_cast
  ring

end TensorAdditivity

section CompositionSubadditivity

/-- Subgroup intersection bound: $|\mathcal{P}_{U^\dagger} \cap \mathcal{P}_V| \le s(UV)$ for
all $n$-qubit unitaries $U$ and $V$. -/
theorem natCard_unitaryPauliSubgroup_inf_le {n : ℕ}
    (U V : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    Nat.card (unitaryPauliSubgroup U⁻¹ ⊓ unitaryPauliSubgroup V :
      Subgroup (quotientPauliGroup n)) ≤ unitaryPauliOneCount (U.1 * V.1) := by
  change _ ≤ unitaryPauliOneCount (U * V).1
  rw [← natCard_unitaryPauliSubgroup_eq_unitaryPauliOneCount]
  let f : (unitaryPauliSubgroup U⁻¹ ⊓ unitaryPauliSubgroup V : Subgroup (quotientPauliGroup n)) →
      unitaryPauliSubgroup (U * V) := fun q ↦
    have hq_mem : projectiveUnitaryMk n U * q.1.1 * (projectiveUnitaryMk n U)⁻¹ ∈
        quotientPauliGroup n := by
      have h1 := (mem_unitaryPauliSubgroup_iff_conj_mem U⁻¹ q.1).mp q.2.1
      simpa [map_inv] using h1
    let q' : quotientPauliGroup n :=
      ⟨projectiveUnitaryMk n U * q.1.1 * (projectiveUnitaryMk n U)⁻¹, hq_mem⟩
    ⟨q', (mem_unitaryPauliSubgroup_iff_conj_mem (U * V) q').mpr <| by
      have h2 := (mem_unitaryPauliSubgroup_iff_conj_mem V q.1).mp q.2.2
      have heq : (projectiveUnitaryMk n (U * V))⁻¹ * q'.1 * projectiveUnitaryMk n (U * V) =
          (projectiveUnitaryMk n V)⁻¹ * q.1.1 * projectiveUnitaryMk n V := by
        dsimp only [q']
        rw [map_mul]
        group
      rwa [heq]⟩
  have hinj : Function.Injective f := by
    intro q₁ q₂ h
    have heq : projectiveUnitaryMk n U * q₁.1.1 * (projectiveUnitaryMk n U)⁻¹ =
        projectiveUnitaryMk n U * q₂.1.1 * (projectiveUnitaryMk n U)⁻¹ :=
      congrArg (fun x : unitaryPauliSubgroup (U * V) ↦ x.1.1) h
    have hq : q₁.1.1 = q₂.1.1 := by
      calc q₁.1.1
          = (projectiveUnitaryMk n U)⁻¹ *
              (projectiveUnitaryMk n U * q₁.1.1 * (projectiveUnitaryMk n U)⁻¹) *
              projectiveUnitaryMk n U := by group
        _ = (projectiveUnitaryMk n U)⁻¹ *
              (projectiveUnitaryMk n U * q₂.1.1 * (projectiveUnitaryMk n U)⁻¹) *
              projectiveUnitaryMk n U := by rw [heq]
        _ = q₂.1.1 := by group
    exact Subtype.ext (Subtype.ext hq)
  exact Nat.card_le_card_of_injective f hinj

private noncomputable def setMulLeftWitness {H : Type*} [Group H] (A B : Subgroup H)
    (y : ((A : Set H) * (B : Set H))) : H :=
  Classical.choose ((Set.mem_mul).mp y.2)

private lemma setMulLeftWitness_mem {H : Type*} [Group H] (A B : Subgroup H)
    (y : ((A : Set H) * (B : Set H))) : setMulLeftWitness A B y ∈ A :=
  (Classical.choose_spec ((Set.mem_mul).mp y.2)).1

private noncomputable def setMulRightWitness {H : Type*} [Group H] (A B : Subgroup H)
    (y : ((A : Set H) * (B : Set H))) : H :=
  Classical.choose (Classical.choose_spec ((Set.mem_mul).mp y.2)).2

private lemma setMulRightWitness_mem {H : Type*} [Group H] (A B : Subgroup H)
    (y : ((A : Set H) * (B : Set H))) : setMulRightWitness A B y ∈ B :=
  (Classical.choose_spec (Classical.choose_spec ((Set.mem_mul).mp y.2)).2).1

private lemma setMulWitness_mul {H : Type*} [Group H] (A B : Subgroup H)
    (y : ((A : Set H) * (B : Set H))) :
    setMulLeftWitness A B y * setMulRightWitness A B y = y.1 :=
  (Classical.choose_spec (Classical.choose_spec ((Set.mem_mul).mp y.2)).2).2

/-- Lagrange product identity for subgroups $A, B \le H$ of a group $H$:
$|A| \cdot |B| = |A \cdot B| \cdot |A \cap B|$. -/
theorem subgroup_card_mul_card_eq_card_mul_card_inf {H : Type*} [Group H]
    (A B : Subgroup H) :
    Nat.card A * Nat.card B =
      Nat.card ((A : Set H) * (B : Set H)) * Nat.card (A ⊓ B : Subgroup H) := by
  let e : (A × B) ≃ ((A : Set H) * (B : Set H)) × (A ⊓ B : Subgroup H) :=
    { toFun := fun p ↦
        let y : ((A : Set H) * (B : Set H)) :=
          ⟨p.1.1 * p.2.1, Set.mem_mul.mpr ⟨p.1.1, p.1.2, p.2.1, p.2.2, rfl⟩⟩
        let a₀ := setMulLeftWitness A B y
        let b₀ := setMulRightWitness A B y
        have hcB : a₀⁻¹ * p.1.1 ∈ B := by
          have heq : a₀⁻¹ * p.1.1 = b₀ * p.2.1⁻¹ := by
            calc a₀⁻¹ * p.1.1 = a₀⁻¹ * (p.1.1 * p.2.1) * p.2.1⁻¹ := by group
              _ = a₀⁻¹ * (a₀ * b₀) * p.2.1⁻¹ := by rw [setMulWitness_mul]
              _ = b₀ * p.2.1⁻¹ := by group
          rw [heq]
          exact B.mul_mem (setMulRightWitness_mem A B y) (B.inv_mem p.2.2)
        (y, ⟨a₀⁻¹ * p.1.1, A.mul_mem (A.inv_mem (setMulLeftWitness_mem A B y)) p.1.2, hcB⟩)
      invFun := fun q ↦
        (⟨setMulLeftWitness A B q.1 * q.2.1,
            A.mul_mem (setMulLeftWitness_mem A B q.1) q.2.2.1⟩,
          ⟨q.2.1⁻¹ * setMulRightWitness A B q.1,
            B.mul_mem (B.inv_mem q.2.2.2) (setMulRightWitness_mem A B q.1)⟩)
      left_inv := fun p ↦ by
        let y : ((A : Set H) * (B : Set H)) :=
          ⟨p.1.1 * p.2.1, Set.mem_mul.mpr ⟨p.1.1, p.1.2, p.2.1, p.2.2, rfl⟩⟩
        apply Prod.ext
        · exact Subtype.ext (by
            change setMulLeftWitness A B y * ((setMulLeftWitness A B y)⁻¹ * p.1.1) = p.1.1
            group)
        · exact Subtype.ext (by
            change ((setMulLeftWitness A B y)⁻¹ * p.1.1)⁻¹ * setMulRightWitness A B y = p.2.1
            calc ((setMulLeftWitness A B y)⁻¹ * p.1.1)⁻¹ * setMulRightWitness A B y
                = p.1.1⁻¹ * (setMulLeftWitness A B y * setMulRightWitness A B y) := by group
              _ = p.1.1⁻¹ * (p.1.1 * p.2.1) := by rw [setMulWitness_mul]
              _ = p.2.1 := by group)
      right_inv := fun q ↦ by
        have hy_eq :
            (⟨(setMulLeftWitness A B q.1 * q.2.1) * (q.2.1⁻¹ * setMulRightWitness A B q.1),
              Set.mem_mul.mpr ⟨setMulLeftWitness A B q.1 * q.2.1,
                A.mul_mem (setMulLeftWitness_mem A B q.1) q.2.2.1,
                q.2.1⁻¹ * setMulRightWitness A B q.1,
                B.mul_mem (B.inv_mem q.2.2.2) (setMulRightWitness_mem A B q.1), rfl⟩⟩ :
              ((A : Set H) * (B : Set H))) = q.1 := by
          apply Subtype.ext
          calc (setMulLeftWitness A B q.1 * q.2.1) * (q.2.1⁻¹ * setMulRightWitness A B q.1)
              = setMulLeftWitness A B q.1 * setMulRightWitness A B q.1 := by group
            _ = q.1.1 := setMulWitness_mul A B q.1
        refine Prod.ext hy_eq ?_
        apply Subtype.ext
        change (setMulLeftWitness A B _ )⁻¹ * (setMulLeftWitness A B q.1 * q.2.1) = q.2.1
        rw [hy_eq]
        group }
  rw [← Nat.card_prod, Nat.card_congr e, Nat.card_prod]

/-- Division form of the Lagrange product identity for subgroups $A, B \le H$ of a finite group
$H$: $|A \cdot B| = (|A| \cdot |B|) / |A \cap B|$. -/
theorem natCard_set_mul_eq_div {H : Type*} [Group H] [Finite H] (A B : Subgroup H) :
    Nat.card ((A : Set H) * (B : Set H)) =
      (Nat.card A * Nat.card B) / Nat.card (A ⊓ B : Subgroup H) := by
  have hpos : 0 < Nat.card (A ⊓ B : Subgroup H) := Nat.card_pos
  rw [subgroup_card_mul_card_eq_card_mul_card_inf A B, Nat.mul_div_cancel _ hpos]

/-- Subgroup intersection cardinality inequality for subgroups $A, B \le H$ of a finite group $H$:
$|A| \cdot |B| \le |H| \cdot |A \cap B|$. -/
theorem subgroup_card_mul_card_le {H : Type*} [Group H] [Finite H] (A B : Subgroup H) :
    Nat.card A * Nat.card B ≤ Nat.card H * Nat.card (A ⊓ B : Subgroup H) := by
  rw [subgroup_card_mul_card_eq_card_mul_card_inf]
  have hsub : Nat.card ((A : Set H) * (B : Set H)) ≤ Nat.card H :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  exact Nat.mul_le_mul_right _ hsub

/-- Multiplicative sub-additivity bound for $s(\cdot)$:
$s(U) s(V) \le 4^n s(UV)$ for all $n$-qubit unitaries $U$ and $V$. -/
theorem unitaryPauliOneCount_mul_le {n : ℕ}
    (U V : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    unitaryPauliOneCount U.1 * unitaryPauliOneCount V.1 ≤
      4 ^ n * unitaryPauliOneCount (U.1 * V.1) := by
  have hU : unitaryPauliOneCount U.1 = Nat.card (unitaryPauliSubgroup U⁻¹) := by
    rw [← natCard_unitaryPauliSubgroup_eq_unitaryPauliOneCount,
      natCard_unitaryPauliSubgroup_eq_adj]
  have hV : unitaryPauliOneCount V.1 = Nat.card (unitaryPauliSubgroup V) :=
    (natCard_unitaryPauliSubgroup_eq_unitaryPauliOneCount V).symm
  rw [hU, hV]
  calc Nat.card (unitaryPauliSubgroup U⁻¹) * Nat.card (unitaryPauliSubgroup V)
      ≤ Nat.card (quotientPauliGroup n) *
          Nat.card (unitaryPauliSubgroup U⁻¹ ⊓ unitaryPauliSubgroup V :
            Subgroup (quotientPauliGroup n)) :=
        subgroup_card_mul_card_le (unitaryPauliSubgroup U⁻¹) (unitaryPauliSubgroup V)
    _ = 4 ^ n *
          Nat.card (unitaryPauliSubgroup U⁻¹ ⊓ unitaryPauliSubgroup V :
            Subgroup (quotientPauliGroup n)) := by
        rw [natCard_quotientPauliGroup]
    _ ≤ 4 ^ n * unitaryPauliOneCount (U.1 * V.1) :=
        Nat.mul_le_mul_left _ (natCard_unitaryPauliSubgroup_inf_le U V)

/-- Sub-additivity of unitary stabilizer nullity under composition:
$v(UV) \le v(U) + v(V)$ for all $n$-qubit unitaries $U$ and $V$. -/
theorem unitaryStabilizerNullity_mul_le {n : ℕ}
    (U V : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    unitaryStabilizerNullity (U.1 * V.1) ≤
      unitaryStabilizerNullity U.1 + unitaryStabilizerNullity V.1 := by
  have hposU : (0 : ℝ) < unitaryPauliOneCount U.1 :=
    Nat.cast_pos.mpr (unitaryPauliOneCount_pos U)
  have hposV : (0 : ℝ) < unitaryPauliOneCount V.1 :=
    Nat.cast_pos.mpr (unitaryPauliOneCount_pos V)
  have hposUV : (0 : ℝ) < unitaryPauliOneCount (U.1 * V.1) :=
    Nat.cast_pos.mpr (unitaryPauliOneCount_pos (U * V))
  have hmul_pos : (0 : ℝ) < (unitaryPauliOneCount U.1 : ℝ) * (unitaryPauliOneCount V.1 : ℝ) :=
    mul_pos hposU hposV
  have hle_real :
      (unitaryPauliOneCount U.1 : ℝ) * (unitaryPauliOneCount V.1 : ℝ) ≤
        (2 : ℝ) ^ (2 * n) * (unitaryPauliOneCount (U.1 * V.1) : ℝ) := by
    have hnat : ((unitaryPauliOneCount U.1 * unitaryPauliOneCount V.1 : ℕ) : ℝ) ≤
        ((4 ^ n * unitaryPauliOneCount (U.1 * V.1) : ℕ) : ℝ) :=
      Nat.cast_le.mpr (unitaryPauliOneCount_mul_le U V)
    push_cast at hnat
    rwa [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul] at hnat
  have hlog :
      Real.logb 2 (unitaryPauliOneCount U.1 : ℝ) +
        Real.logb 2 (unitaryPauliOneCount V.1 : ℝ) ≤
      ((2 * n : ℕ) : ℝ) + Real.logb 2 (unitaryPauliOneCount (U.1 * V.1) : ℝ) := by
    rw [← Real.logb_mul hposU.ne' hposV.ne']
    calc Real.logb 2 ((unitaryPauliOneCount U.1 : ℝ) * (unitaryPauliOneCount V.1 : ℝ))
        ≤ Real.logb 2 ((2 : ℝ) ^ (2 * n) * (unitaryPauliOneCount (U.1 * V.1) : ℝ)) :=
          Real.logb_le_logb_of_le (by norm_num) hmul_pos hle_real
      _ = Real.logb 2 ((2 : ℝ) ^ (2 * n)) +
            Real.logb 2 (unitaryPauliOneCount (U.1 * V.1) : ℝ) :=
          Real.logb_mul (pow_ne_zero _ (by norm_num)) hposUV.ne'
      _ = ((2 * n : ℕ) : ℝ) + Real.logb 2 (unitaryPauliOneCount (U.1 * V.1) : ℝ) := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Nat.cast_mul,
            Nat.cast_ofNat]
  rw [unitaryStabilizerNullity_def, unitaryStabilizerNullity_def, unitaryStabilizerNullity_def]
  linarith

end CompositionSubadditivity

section TCountAndGateSynthesisLowerBounds

private lemma card_subtype_ne_fin {n : ℕ} (j : Fin n) :
    Fintype.card {i : Fin n // i ≠ j} = n - 1 := by
  let e : {i : Fin n // i ≠ j} ≃ (Finset.univ.erase j) :=
    Equiv.subtypeEquivRight fun x ↦ by simp
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ j),
    Finset.card_fin]

private lemma qubitEmbedMat_eq_piKronecker {n : ℕ} (j : Fin n) (A : Matrix Bool Bool ℂ) :
    qubitEmbedMat j A =
      piKronecker (Function.update (fun _ : Fin n ↦ (1 : Matrix Bool Bool ℂ)) j A) := by
  ext x y
  rw [qubitEmbedMat_apply, piKronecker_apply, Fintype.prod_eq_mul_prod_subtype_ne _ j,
    Function.update_self]
  split_ifs with h
  · have hprod : (∏ i : {i : Fin n // i ≠ j},
        Function.update (fun _ : Fin n ↦ (1 : Matrix Bool Bool ℂ)) j A i.1 (x i.1) (y i.1)) = 1 :=
      Finset.prod_eq_one fun i _ ↦ by simp [Function.update_of_ne i.2, h i.1 i.2]
    rw [hprod, mul_one]
  · push Not at h
    obtain ⟨i, hi, hne⟩ := h
    have hprod : (∏ k : {k : Fin n // k ≠ j},
        Function.update (fun _ : Fin n ↦ (1 : Matrix Bool Bool ℂ)) j A k.1 (x k.1) (y k.1)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (⟨i, hi⟩ : {k : Fin n // k ≠ j})) <| by
        simp [Function.update_of_ne hi, hne]
    rw [hprod, mul_zero]

private lemma unitaryPauliFun_qubitEmbedMat {n : ℕ} (j : Fin n) (A : Matrix Bool Bool ℂ)
    (u v : Fin n → Fin 4) :
    unitaryPauliFun (qubitEmbedMat j A) u v =
      if ∀ i, i ≠ j → u i = v i then
        (((pauliSingleMat (u j) * A * pauliSingleMat (v j) * Aᴴ).trace) / 2).re
      else 0 := by
  have hmat :
      pauliStringMat u * qubitEmbedMat j A * pauliStringMat v * (qubitEmbedMat j A)ᴴ =
      piKronecker
        (Function.update (fun i : Fin n ↦ pauliSingleMat (u i) * pauliSingleMat (v i)) j
          (pauliSingleMat (u j) * A * pauliSingleMat (v j) * Aᴴ)) := by
    rw [← qubitEmbedMat_conjTranspose, qubitEmbedMat_eq_piKronecker,
      qubitEmbedMat_eq_piKronecker, pauliStringMat_def, pauliStringMat_def,
      piKronecker_mul, piKronecker_mul, piKronecker_mul]
    congr 1
    funext i
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have htr :
      (pauliStringMat u * qubitEmbedMat j A * pauliStringMat v * (qubitEmbedMat j A)ᴴ).trace =
        (pauliSingleMat (u j) * A * pauliSingleMat (v j) * Aᴴ).trace *
          ∏ i : {i : Fin n // i ≠ j}, (if u i.1 = v i.1 then (2 : ℂ) else 0) := by
    rw [hmat, trace_piKronecker, Fintype.prod_eq_mul_prod_subtype_ne _ j,
      Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Function.update_of_ne i.2, trace_pauliSingleMat_mul]
  rw [unitaryPauliFun_def, htr]
  by_cases hother : ∀ i, i ≠ j → u i = v i
  · have hprod :
        (∏ i : {i : Fin n // i ≠ j}, (if u i.1 = v i.1 then (2 : ℂ) else 0)) =
          (2 : ℂ) ^ (n - 1) := by
      have hall : ∀ i : {i : Fin n // i ≠ j}, u i.1 = v i.1 := fun i ↦ hother i.1 i.2
      simp [hall, card_subtype_ne_fin j]
    have hn : 1 ≤ n := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 j)
    have h2pow : (2 : ℂ) ^ n = 2 * (2 : ℂ) ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
    have h2ne : ((2 : ℂ) ^ (n - 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
    simp only [eq_true hother, ↓reduceIte, hprod, h2pow]
    rw [mul_div_mul_right _ _ h2ne]
  · push Not at hother
    obtain ⟨i, hij, hne⟩ := hother
    have hprod0 :
        (∏ k : {k : Fin n // k ≠ j}, (if u k.1 = v k.1 then (2 : ℂ) else 0)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (⟨i, hij⟩ : {k : Fin n // k ≠ j})) (by simp [hne])
    simp [eq_false (fun h : ∀ k, k ≠ j → u k = v k ↦ hne (h i hij)), hprod0]

private lemma tGateMat_single_pauli_trace_re (a b : Fin 4) :
    (((pauliSingleMat a * tGateMat * pauliSingleMat b * tGateMatᴴ).trace) / 2).re =
      match a, b with
      | 0, 0 => 1
      | 3, 3 => 1
      | 1, 1 => Real.sqrt 2 / 2
      | 1, 2 => -(Real.sqrt 2 / 2)
      | 2, 1 => Real.sqrt 2 / 2
      | 2, 2 => Real.sqrt 2 / 2
      | _, _ => 0 := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) / 2 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    rw [div_eq_iff (by norm_num)]
    calc ((Real.sqrt 2 : ℝ) : ℂ)
        = ((Real.sqrt 2 : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) := by
          rw [mul_inv_cancel₀ (by positivity), mul_one]
      _ = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * 2 := by rw [← mul_assoc, ← sq, hsq, mul_comm]
  have hexp : Complex.exp (Complex.I * Real.pi / 4) =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (1 + Complex.I) := by
    rw [show Complex.I * Real.pi / 4 = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_four, Real.sin_pi_div_four]; push_cast; rw [h2]; ring
  have hexp_neg : Complex.exp (-Complex.I * Real.pi / 4) =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (1 - Complex.I) := by
    rw [show -Complex.I * Real.pi / 4 = ((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]; push_cast; rw [h2]
    ring
  have hsq_inv : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num), one_div]
  have hmul_inv : Real.sqrt 2 * (1 / 2) = (Real.sqrt 2)⁻¹ := by
    have h1 : Real.sqrt 2 * (Real.sqrt 2)⁻¹ = 1 :=
      mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hmul_neg : Real.sqrt 2 * (-1 / 2) = -(Real.sqrt 2)⁻¹ := by linarith
  have hmul_two : (Real.sqrt 2)⁻¹ * 2 = Real.sqrt 2 := by linarith
  fin_cases a <;> fin_cases b <;>
    simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_bool, Matrix.mul_apply,
      tGateAdjointMat_eq_diagonal, Matrix.diagonal_apply, tGateMat_apply, pauliSingleMat_def,
      Matrix.of_apply, Matrix.one_apply, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte] <;>
    rw [hexp, hexp_neg] <;>
    simp [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re,
      ← div_eq_inv_mul] <;>
    ring_nf <;>
    simp only [sq, hsq_inv, hmul_inv, hmul_neg, hmul_two] <;>
    norm_num

private lemma tGateMat_single_pauli_pm_one_iff (a b : Fin 4) :
    (unitaryPauliFun (qubitEmbedMat (0 : Fin 1) tGateMat) (fun _ ↦ a) (fun _ ↦ b) = 1 ∨
      unitaryPauliFun (qubitEmbedMat (0 : Fin 1) tGateMat) (fun _ ↦ a) (fun _ ↦ b) = -1) ↔
      (a = 0 ∧ b = 0) ∨ (a = 3 ∧ b = 3) := by
  have hval :
      unitaryPauliFun (qubitEmbedMat (0 : Fin 1) tGateMat) (fun _ ↦ a) (fun _ ↦ b) =
        (((pauliSingleMat a * tGateMat * pauliSingleMat b * tGateMatᴴ).trace) / 2).re := by
    rw [unitaryPauliFun_qubitEmbedMat]
    simp
  have hsqrt : Real.sqrt 2 / 2 ≠ 1 ∧ Real.sqrt 2 / 2 ≠ -1 ∧
      -(Real.sqrt 2 / 2) ≠ 1 ∧ -(Real.sqrt 2 / 2) ≠ -1 := by
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;> nlinarith
  rw [hval, tGateMat_single_pauli_trace_re]
  fin_cases a <;> fin_cases b <;> simp [hsqrt]

/-- The single-qubit $T$ gate has unitary stabilizer nullity $v(T) = 1$. -/
theorem unitaryStabilizerNullity_tGateMat :
    unitaryStabilizerNullity (qubitEmbedMat (0 : Fin 1) tGateMat) = 1 := by
  let S := Finset.univ.filter fun p : (Fin 1 → Fin 4) × (Fin 1 → Fin 4) ↦
    unitaryPauliFun (qubitEmbedMat (0 : Fin 1) tGateMat) p.1 p.2 = 1 ∨
      unitaryPauliFun (qubitEmbedMat (0 : Fin 1) tGateMat) p.1 p.2 = -1
  let e : S ≃ Bool :=
    { toFun := fun p ↦ decide (p.1.1 0 = 3)
      invFun := fun b ↦
        ⟨(fun _ ↦ if b then 3 else 0, fun _ ↦ if b then 3 else 0),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [tGateMat_single_pauli_pm_one_iff]
            cases b <;> simp⟩⟩
      left_inv := fun p ↦ by
        have h0 : p.1.1 = fun _ ↦ p.1.1 0 := funext fun i ↦ by rw [Fin.fin_one_eq_zero i]
        have h1 : p.1.2 = fun _ ↦ p.1.2 0 := funext fun i ↦ by rw [Fin.fin_one_eq_zero i]
        have hmem := (Finset.mem_filter.mp p.2).2
        rw [h0, h1] at hmem
        have hp := (tGateMat_single_pauli_pm_one_iff (p.1.1 0) (p.1.2 0)).mp hmem
        apply Subtype.ext
        rcases hp with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
          ext i <;> rw [Fin.fin_one_eq_zero i] <;> simp [ha, hb]
      right_inv := fun b ↦ by cases b <;> rfl }
  have hcount : unitaryPauliOneCount (qubitEmbedMat (0 : Fin 1) tGateMat) = 2 := by
    rw [unitaryPauliOneCount_def, ← Fintype.card_coe, Fintype.card_congr e, Fintype.card_bool]
  rw [unitaryStabilizerNullity_def, hcount]
  norm_num [Real.logb_self_eq_one]

/-- Every $n$-qubit embedded $T$ gate $T^{(j)}$ has unitary stabilizer nullity
$v(T^{(j)}) = 1$. -/
theorem unitaryStabilizerNullity_tGateUnitary {n : ℕ} (j : Fin n) :
    unitaryStabilizerNullity (tGateUnitary j).1 = 1 := by
  let S := Finset.univ.filter fun p : (Fin n → Fin 4) × (Fin n → Fin 4) ↦
    unitaryPauliFun (tGateUnitary j).1 p.1 p.2 = 1 ∨
      unitaryPauliFun (tGateUnitary j).1 p.1 p.2 = -1
  have hmem_iff (u v : Fin n → Fin 4) :
      (unitaryPauliFun (tGateUnitary j).1 u v = 1 ∨
        unitaryPauliFun (tGateUnitary j).1 u v = -1) ↔
      (∀ i, i ≠ j → u i = v i) ∧ ((u j = 0 ∧ v j = 0) ∨ (u j = 3 ∧ v j = 3)) := by
    rw [coe_tGateUnitary, unitaryPauliFun_qubitEmbedMat]
    by_cases hother : ∀ i, i ≠ j → u i = v i
    · simp only [eq_true hother, ↓reduceIte, true_and]
      have h0 := tGateMat_single_pauli_pm_one_iff (u j) (v j)
      rw [unitaryPauliFun_qubitEmbedMat] at h0
      simpa using h0
    · simp [eq_false hother]
  let e : S ≃ ({i : Fin n // i ≠ j} → Fin 4) × Bool :=
    { toFun := fun p ↦ (fun i ↦ p.1.1 i.1, decide (p.1.1 j = 3))
      invFun := fun q ↦
        let u : Fin n → Fin 4 := fun i ↦ if h : i = j then (if q.2 then 3 else 0) else q.1 ⟨i, h⟩
        ⟨(u, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hmem_iff u u).mpr ⟨fun _ _ ↦ rfl, by cases hq : q.2 <;> simp [u, hq]⟩⟩⟩
      left_inv := fun p ↦ by
        obtain ⟨hother, hj⟩ := (hmem_iff p.1.1 p.1.2).mp (Finset.mem_filter.mp p.2).2
        have h03 : (0 : Fin 4) ≠ 3 := by decide
        apply Subtype.ext
        apply Prod.ext
        · ext i
          by_cases hij : i = j
          · subst hij; rcases hj with ⟨ha, _⟩ | ⟨ha, _⟩ <;> simp [ha, h03]
          · simp [hij]
        · ext i
          by_cases hij : i = j
          · subst hij; rcases hj with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp [ha, hb, h03]
          · simp [hij, hother i hij]
      right_inv := fun q ↦ by
        rcases q with ⟨f, b⟩
        ext i
        · simp [i.2]
        · cases b <;> simp }
  have hn : 1 ≤ n := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 j)
  have hcount : unitaryPauliOneCount (tGateUnitary j).1 = 2 ^ (2 * n - 1) := by
    rw [unitaryPauliOneCount_def, ← Fintype.card_coe]
    have hcard : Fintype.card S = 4 ^ (n - 1) * 2 := by
      rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, card_subtype_ne_fin j]
    have hexp : 2 * (n - 1) + 1 = 2 * n - 1 := by omega
    rw [hcard, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_succ, hexp]
  rw [unitaryStabilizerNullity_def, hcount, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), mul_one, Nat.cast_sub (by omega)]
  push_cast
  ring

private lemma unitaryStabilizerNullity_le_of_hasSynthesisCount_of_forall_le {n : ℕ}
    {U W : Matrix.unitaryGroup (Fin n → Bool) ℂ}
    {S : Set (Matrix.unitaryGroup (Fin n → Bool) ℂ)}
    (hS : ∀ W' ∈ S, unitaryStabilizerNullity W'.1 ≤ unitaryStabilizerNullity W.1) {k : ℕ}
    (hU : HasSynthesisCount (cliffordGroup n) S k U) :
    unitaryStabilizerNullity U.1 ≤ unitaryStabilizerNullity W.1 * (k : ℝ) := by
  induction hU with
  | @zero C hC =>
    rw [(unitaryStabilizerNullity_eq_zero_of_mem_cliffordGroup hC).2]
    simp
  | @succ k g C w hg hw hc ih =>
    have hw_le : unitaryStabilizerNullity w.1 ≤ unitaryStabilizerNullity W.1 := hS w hw
    have hmul_c : unitaryStabilizerNullity ((C * w * g).1) =
        unitaryStabilizerNullity (w * g).1 := by
      have hassoc : (C * w * g).1 = C.1 * (w * g).1 := by
        change C.1 * w.1 * g.1 = C.1 * (w.1 * g.1)
        rw [mul_assoc]
      rw [hassoc, unitaryStabilizerNullity_mul_left_of_mem_cliffordGroup (w * g) hc]
    calc unitaryStabilizerNullity (C * w * g).1
        = unitaryStabilizerNullity (w * g).1 := hmul_c
      _ ≤ unitaryStabilizerNullity w.1 + unitaryStabilizerNullity g.1 :=
          unitaryStabilizerNullity_mul_le w g
      _ ≤ unitaryStabilizerNullity W.1 + unitaryStabilizerNullity W.1 * (k : ℝ) := by
          linarith
      _ = unitaryStabilizerNullity W.1 * ((k + 1 : ℕ) : ℝ) := by
          push_cast
          ring

/-- Lower bound for gate synthesis under Clifford operations:
$v(U) \le v(W) \cdot t_{\{W\}}(U)$. -/
theorem unitaryStabilizerNullity_le_gateSynthesisCount {n : ℕ}
    (U W : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    (unitaryStabilizerNullity U.1 : WithTop ℝ) ≤
      (gateSynthesisCount (cliffordGroup n) {W} U).map
        (fun k : ℕ ↦ unitaryStabilizerNullity W.1 * (k : ℝ)) := by
  cases h : gateSynthesisCount (cliffordGroup n) {W} U with
  | top => simp
  | coe k =>
    rw [WithTop.map_coe, WithTop.coe_le_coe]
    exact unitaryStabilizerNullity_le_of_hasSynthesisCount_of_forall_le
      (fun _ hw ↦ by rw [Set.mem_singleton_iff.mp hw])
      (exists_hasSynthesisCount_of_gateSynthesisCount_eq_coe h)

/-- Ratio lower bound for gate synthesis under Clifford operations from any gate family `S` whose
elements have unitary stabilizer nullity at most $v(W) > 0$:
$v(U) / v(W) \le t_S(U)$. -/
theorem unitaryStabilizerNullity_div_le_gateSynthesisCount_of_forall_le {n : ℕ}
    (U W : Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (S : Set (Matrix.unitaryGroup (Fin n → Bool) ℂ))
    (hS : ∀ W' ∈ S, unitaryStabilizerNullity W'.1 ≤ unitaryStabilizerNullity W.1)
    (hW : 0 < unitaryStabilizerNullity W.1) :
    (unitaryStabilizerNullity U.1 / unitaryStabilizerNullity W.1 : WithTop ℝ) ≤
      (gateSynthesisCount (cliffordGroup n) S U).map Nat.cast := by
  cases h : gateSynthesisCount (cliffordGroup n) S U with
  | top => simp
  | coe k =>
    rw [WithTop.map_coe, WithTop.coe_le_coe, div_le_iff₀ hW, mul_comm]
    exact unitaryStabilizerNullity_le_of_hasSynthesisCount_of_forall_le hS
      (exists_hasSynthesisCount_of_gateSynthesisCount_eq_coe h)

/-- Ratio lower bound for gate synthesis under Clifford operations: when $v(W) > 0$,
$v(U) / v(W) \le t_{\{W\}}(U)$. -/
theorem unitaryStabilizerNullity_div_le_gateSynthesisCount {n : ℕ}
    (U W : Matrix.unitaryGroup (Fin n → Bool) ℂ) (hW : 0 < unitaryStabilizerNullity W.1) :
    (unitaryStabilizerNullity U.1 / unitaryStabilizerNullity W.1 : WithTop ℝ) ≤
      (gateSynthesisCount (cliffordGroup n) {W} U).map Nat.cast :=
  unitaryStabilizerNullity_div_le_gateSynthesisCount_of_forall_le U W {W}
    (fun _ hw ↦ by rw [Set.mem_singleton_iff.mp hw]) hW

/-- Multi-wire placement ratio lower bound (``): for any $m$-qubit gate $W$
with $v(W) > 0$ and any $(m + r)$-qubit target unitary $U$, the number of placements of
$W \otimes I_{2^r}$ across arbitrary wire permutations $\sigma \in S_{m+r}$ required to synthesize
$U$ under Clifford operations is at least $v(U) / v(W)$. -/
theorem unitaryStabilizerNullity_div_le_gateSynthesisCount_tensor {m r : ℕ}
    (U : Matrix.unitaryGroup (Fin (m + r) → Bool) ℂ)
    (W : Matrix.unitaryGroup (Fin m → Bool) ℂ)
    (hW : 0 < unitaryStabilizerNullity W.1) :
    let W₀ : Matrix.unitaryGroup (Fin (m + r) → Bool) ℂ :=
      ⟨tensorMat W.1 (1 : Matrix (Fin r → Bool) (Fin r → Bool) ℂ),
        tensorMat_mem_unitaryGroup W.2 (Submonoid.one_mem _)⟩
    let S : Set (Matrix.unitaryGroup (Fin (m + r) → Bool) ℂ) :=
      Set.range fun σ : Equiv.Perm (Fin (m + r)) ↦
        ⟨qubitPermMat σ, qubitPermMat_mem_unitaryGroup σ⟩ * W₀ *
          (⟨qubitPermMat σ, qubitPermMat_mem_unitaryGroup σ⟩)⁻¹
    (unitaryStabilizerNullity U.1 / unitaryStabilizerNullity W.1 : WithTop ℝ) ≤
      (gateSynthesisCount (cliffordGroup (m + r)) S U).map Nat.cast := by
  intro W₀ S
  have hW₀ : unitaryStabilizerNullity W₀.1 = unitaryStabilizerNullity W.1 := by
    have hten :=
      unitaryStabilizerNullity_tensorMat W (1 : Matrix.unitaryGroup (Fin r → Bool) ℂ)
    have hone : unitaryStabilizerNullity (1 : Matrix.unitaryGroup (Fin r → Bool) ℂ).1 = 0 :=
      (unitaryStabilizerNullity_eq_zero_of_mem_cliffordGroup (cliffordGroup r).one_mem).2
    change unitaryStabilizerNullity
      (tensorMat W.1 (1 : Matrix.unitaryGroup (Fin r → Bool) ℂ).1) = _
    rw [hten, hone, add_zero]
  rw [← hW₀]
  refine unitaryStabilizerNullity_div_le_gateSynthesisCount_of_forall_le U W₀ S ?_ (hW₀.symm ▸ hW)
  rintro _ ⟨σ, rfl⟩
  let Pσ : Matrix.unitaryGroup (Fin (m + r) → Bool) ℂ :=
    ⟨qubitPermMat σ, qubitPermMat_mem_unitaryGroup σ⟩
  have hPσ : Pσ ∈ cliffordGroup (m + r) := qubitPermMat_mem_cliffordGroup σ
  have hPσ_inv : Pσ⁻¹ ∈ cliffordGroup (m + r) := (cliffordGroup (m + r)).inv_mem hPσ
  have heq : unitaryStabilizerNullity (Pσ * W₀ * Pσ⁻¹).1 = unitaryStabilizerNullity W₀.1 := by
    change unitaryStabilizerNullity ((Pσ * W₀).1 * (Pσ⁻¹).1) = _
    rw [unitaryStabilizerNullity_mul_right_of_mem_cliffordGroup (Pσ * W₀) hPσ_inv]
    change unitaryStabilizerNullity (Pσ.1 * W₀.1) = _
    exact unitaryStabilizerNullity_mul_left_of_mem_cliffordGroup W₀ hPσ
  exact le_of_eq heq

private lemma unitaryStabilizerNullity_le_of_hasSynthesisCount_tGateSet {n : ℕ}
    {U : Matrix.unitaryGroup (Fin n → Bool) ℂ} {k : ℕ}
    (hU : HasSynthesisCount (cliffordGroup n) (tGateSet n) k U) :
    unitaryStabilizerNullity U.1 ≤ (k : ℝ) := by
  induction hU with
  | @zero C hC =>
    rw [(unitaryStabilizerNullity_eq_zero_of_mem_cliffordGroup hC).2]
    simp
  | @succ k g C w hg hw hc ih =>
    obtain ⟨j, rfl⟩ := hw
    have hmul_c : unitaryStabilizerNullity ((C * tGateUnitary j * g).1) =
        unitaryStabilizerNullity (tGateUnitary j * g).1 := by
      have hassoc : (C * tGateUnitary j * g).1 = C.1 * (tGateUnitary j * g).1 := by
        change C.1 * (tGateUnitary j).1 * g.1 = C.1 * ((tGateUnitary j).1 * g.1)
        rw [mul_assoc]
      rw [hassoc, unitaryStabilizerNullity_mul_left_of_mem_cliffordGroup (tGateUnitary j * g) hc]
    calc unitaryStabilizerNullity (C * tGateUnitary j * g).1
        = unitaryStabilizerNullity (tGateUnitary j * g).1 := hmul_c
      _ ≤ unitaryStabilizerNullity (tGateUnitary j).1 + unitaryStabilizerNullity g.1 :=
          unitaryStabilizerNullity_mul_le (tGateUnitary j) g
      _ = 1 + unitaryStabilizerNullity g.1 := by rw [unitaryStabilizerNullity_tGateUnitary]
      _ ≤ 1 + (k : ℝ) := by linarith
      _ = ((k + 1 : ℕ) : ℝ) := by push_cast; ring

/-- Unitary stabilizer nullity lower bound for $T$-count: $v(U) \le t(U)$ in `WithTop ℝ`. -/
theorem unitaryStabilizerNullity_le_tCount {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    (unitaryStabilizerNullity U.1 : WithTop ℝ) ≤ (tCount U).map Nat.cast := by
  cases h : tCount U with
  | top => simp
  | coe k =>
    rw [WithTop.map_coe, WithTop.coe_le_coe]
    exact unitaryStabilizerNullity_le_of_hasSynthesisCount_tGateSet
      (exists_hasSynthesisCount_of_gateSynthesisCount_eq_coe h)

/-- Natural-number realization form of the $T$-count lower bound: if $t(U) = k$, then
$v(U) \le k$. -/
theorem unitaryStabilizerNullity_le_of_tCount_eq {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) (k : ℕ) (hk : tCount U = (k : ℕ)) :
    unitaryStabilizerNullity U.1 ≤ k := by
  have hle := unitaryStabilizerNullity_le_tCount U
  rw [hk] at hle
  exact WithTop.coe_le_coe.mp hle

end TCountAndGateSynthesisLowerBounds

end Papers.arxiv_2103_09999
