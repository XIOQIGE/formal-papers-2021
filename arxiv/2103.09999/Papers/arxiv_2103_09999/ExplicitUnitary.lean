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

public import Papers.arxiv_2103_09999.StateStabilizerNullity

/-!
# Explicit $2n$-Nullity Unitary Families and Strict Separation from State Stabilizer Nullity

Formalization of Section 4.3 of Jiaqing Jiang and Xin Wang, "Lower bound for the T count via
unitary stabilizer nullity", `arXiv:2103.09999v2`:

1. **Multi-controlled-$Z$ Hadamard family for $n \ge 3$**: the $n$-qubit unitary
   $U_n = C^{n-1}Z\, H^{\otimes n}\, C^{n-1}Z$ satisfies $s(U_n) = 1$, $v(U_n) = 2n$, and
   $t(U_n) \ge 2n$ for all $n \ge 3$, strictly exceeding $\sup_{C \in \mathcal{C}_n}
   v_s(U_n C|0\rangle^{\otimes n}) \le n$ by a factor of $2$.
2. **Tensor-power $(T H T)^{\otimes n}$ family for all $n > 0$ and $0$-qubit sharpness**:
   $(T H T)^{\otimes n}$ satisfies $s((T H T)^{\otimes n}) = 1$ and $v((T H T)^{\otimes n}) = 2n$
   for every $n \in \mathbb{N}$, witnessing strict separation $v(U) > \sup_{|\psi\rangle}
   v_s(U|\psi\rangle)$ for every $n > 0$, while $v(U) = 0$ for every $0$-qubit unitary $U$.

## Main declarations

- `Papers.arxiv_2103_09999.explicitNullityUnitary`,
  `Papers.arxiv_2103_09999.explicitNullityUnitaryUnitary`,
  `Papers.arxiv_2103_09999.unitaryPauliOneCount_explicitNullityUnitary`,
  `Papers.arxiv_2103_09999.unitaryStabilizerNullity_explicitNullityUnitary`,
  `Papers.arxiv_2103_09999.two_mul_le_tCount_explicitNullityUnitaryUnitary`,
  `Papers.arxiv_2103_09999.exists_unitaryStabilizerNullity_gt_sup_stateStabilizerNullity`,
  `Papers.arxiv_2103_09999.exists_unitaryStabilizerNullity_gt_iSup_subtype`:
  explicit $C^{n-1}Z\, H^{\otimes n}\, C^{n-1}Z$ family of nullity $2n$ for $n \ge 3$.
- `Papers.arxiv_2103_09999.thtSingleMat`, `Papers.arxiv_2103_09999.thtTensorMat`,
  `Papers.arxiv_2103_09999.thtTensorUnitary`,
  `Papers.arxiv_2103_09999.unitaryPauliOneCount_thtTensorMat`,
  `Papers.arxiv_2103_09999.unitaryStabilizerNullity_thtTensorMat`,
  `Papers.arxiv_2103_09999.exists_unitaryStabilizerNullity_gt_sup_stateStabilizerNullity_of_pos`,
  `Papers.arxiv_2103_09999.exists_unitaryStabilizerNullity_gt_iSup_subtype_of_pos`,
  `Papers.arxiv_2103_09999.unitaryStabilizerNullity_zero_qubits`:
  positive-qubit $(T H T)^{\otimes n}$ separation family and $0$-qubit sharpness.

## Source correspondence

- `final-version-0202.tex` (`arXiv:2103.09999v2`, Section 4.3,
  ``):
  - ``: `explicitNullityUnitary`, `explicitNullityUnitaryUnitary`,
    `unitaryPauliOneCount_explicitNullityUnitary`,
    `unitaryStabilizerNullity_explicitNullityUnitary`,
    `two_mul_le_tCount_explicitNullityUnitaryUnitary`.
  - ``: `exists_unitaryStabilizerNullity_gt_sup_stateStabilizerNullity`,
    `exists_unitaryStabilizerNullity_gt_iSup_subtype`, `thtSingleMat`, `thtTensorMat`,
    `thtTensorUnitary`, `unitaryPauliOneCount_thtTensorMat`,
    `unitaryStabilizerNullity_thtTensorMat`,
    `exists_unitaryStabilizerNullity_gt_sup_stateStabilizerNullity_of_pos`,
    `exists_unitaryStabilizerNullity_gt_iSup_subtype_of_pos`,
    `unitaryStabilizerNullity_zero_qubits`.

-/

public section

open scoped ComplexOrder InnerProductSpace Kronecker Matrix
open PaperLib PaperLib.QuantumInformation

namespace Papers.arxiv_2103_09999

section NormalizedStateNullityBound

private lemma iSup_clifford_stateStabilizerNullity_le_nat {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    (⨆ C : cliffordGroup n,
      stateStabilizerNullity (matAction (U.1 * C.1.1) (ketZero n))) ≤ (n : ℝ) := by
  let _ : Nonempty (cliffordGroup n) := ⟨1⟩
  refine ciSup_le fun C ↦ stateStabilizerNullity_le_nat ?_
  exact isNormalizedState_matAction_of_mem_unitaryGroup
    (Submonoid.mul_mem _ U.2 C.1.2) (isNormalizedState_ketZero n)

private lemma iSup_subtype_stateStabilizerNullity_le_nat {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    (⨆ ψ : {ψ : QubitSpace n // IsStabilizerState ψ},
      stateStabilizerNullity (matAction U.1 ψ.1)) ≤ (n : ℝ) := by
  let _ : Nonempty {ψ : QubitSpace n // IsStabilizerState ψ} :=
    ⟨⟨ketZero n, isStabilizerState_ketZero n⟩⟩
  refine ciSup_le fun ψ ↦ stateStabilizerNullity_le_nat ?_
  exact isNormalizedState_matAction_of_mem_unitaryGroup U.2 ψ.2.isNormalizedState

end NormalizedStateNullityBound

section Explicit2nFamily

/-- Explicit $n$-qubit unitary matrix $U_n = C^{n-1}Z\, H^{\otimes n}\, C^{n-1}Z$ achieving
unitary stabilizer nullity $2n$ for all $n \ge 3$. -/
noncomputable def explicitNullityUnitary (n : ℕ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  multiCtrlZMat n * (piKronecker fun _ ↦ hadamardBoolMat) * multiCtrlZMat n

/-- Definitional expansion of `explicitNullityUnitary`. -/
lemma explicitNullityUnitary_def (n : ℕ) :
    explicitNullityUnitary n =
      multiCtrlZMat n * (piKronecker fun _ ↦ hadamardBoolMat) * multiCtrlZMat n := by rfl

/-- `explicitNullityUnitary n` belongs to `Matrix.unitaryGroup (Fin n → Bool) ℂ`. -/
theorem explicitNullityUnitary_mem_unitaryGroup (n : ℕ) :
    explicitNullityUnitary n ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  have hH : (piKronecker fun _ : Fin n ↦ hadamardBoolMat) ∈
      Matrix.unitaryGroup (Fin n → Bool) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      piKronecker_conjTranspose, piKronecker_mul]
    simp only [hadamardBoolMat_conjTranspose, hadamardBoolMat_mul_self]
    exact piKronecker_one
  exact Submonoid.mul_mem _
    (Submonoid.mul_mem _ (multiCtrlZMat_mem_unitaryGroup n) hH)
    (multiCtrlZMat_mem_unitaryGroup n)

/-- `explicitNullityUnitary n` bundled as an element of `Matrix.unitaryGroup (Fin n → Bool) ℂ`. -/
@[expose]
noncomputable def explicitNullityUnitaryUnitary (n : ℕ) :
    Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  ⟨explicitNullityUnitary n, explicitNullityUnitary_mem_unitaryGroup n⟩

/-- Definitional expansion of `explicitNullityUnitaryUnitary`. -/
lemma explicitNullityUnitaryUnitary_def (n : ℕ) :
    explicitNullityUnitaryUnitary n =
      ⟨explicitNullityUnitary n, explicitNullityUnitary_mem_unitaryGroup n⟩ := by rfl

/-- Underlying matrix of `explicitNullityUnitaryUnitary n`. -/
@[simp, grind =]
lemma coe_explicitNullityUnitaryUnitary (n : ℕ) :
    (explicitNullityUnitaryUnitary n).1 = explicitNullityUnitary n := by rfl

private def pauliXBit (a : Fin 4) : Bool := (a == 1) || (a == 2)
private def pauliZBit (a : Fin 4) : Bool := (a == 2) || (a == 3)
private noncomputable def pauliXZPhase1 (a : Fin 4) : ℂ := if a = 2 then Complex.I else 1

private lemma pauliSingleMat_eq_xz (a : Fin 4) :
    pauliSingleMat a =
      pauliXZPhase1 a •
        (pauliSingleMat (if pauliXBit a then 1 else 0) *
          pauliSingleMat (if pauliZBit a then 3 else 0)) := by
  fin_cases a <;> ext b c <;> cases b <;> cases c <;>
    simp [Matrix.mul_apply, pauliXBit, pauliZBit, pauliXZPhase1]

private noncomputable def pauliXBoolMat {n : ℕ} (s : Fin n → Bool) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  pauliStringMat fun j ↦ if s j then 1 else 0

private noncomputable def pauliZBoolMat {n : ℕ} (t : Fin n → Bool) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  pauliStringMat fun j ↦ if t j then 3 else 0

private def xorBitVec {n : ℕ} (x y : Fin n → Bool) : Fin n → Bool :=
  fun j ↦ Bool.xor (x j) (y j)

private def dotBitCount {n : ℕ} (x y : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun j ↦ x j && y j).card

private def allOnesBit {n : ℕ} (x : Fin n → Bool) : ℕ :=
  if ∀ i : Fin n, x i = true then 1 else 0

private lemma xorBitVec_involutive {n : ℕ} (s : Fin n → Bool) :
    Function.Involutive (xorBitVec s) := by
  intro x
  ext j
  dsimp only [xorBitVec]
  cases s j <;> cases x j <;> rfl

private lemma xorBitVec_eq_iff {n : ℕ} (s x y : Fin n → Bool) :
    x = xorBitVec s y ↔ y = xorBitVec s x :=
  ⟨fun h ↦ h ▸ (xorBitVec_involutive s y).symm, fun h ↦ h ▸ (xorBitVec_involutive s x).symm⟩

private lemma pauliXBoolMat_apply {n : ℕ} (s x y : Fin n → Bool) :
    pauliXBoolMat s x y = if x = xorBitVec s y then 1 else 0 := by
  rw [pauliXBoolMat, pauliStringMat_apply]
  by_cases h : x = xorBitVec s y
  · simp only [h, ↓reduceIte]
    refine Finset.prod_eq_one fun j _ ↦ ?_
    cases hs : s j <;> cases hy : y j <;> simp [xorBitVec, hs, hy]
  · simp only [h, ↓reduceIte]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    cases hs : s j <;> cases hx : x j <;> cases hy : y j <;>
      simp [xorBitVec, hs, hx, hy] at hj ⊢

private lemma pauliZBoolMat_apply {n : ℕ} (t x y : Fin n → Bool) :
    pauliZBoolMat t x y = if x = y then (-1 : ℂ) ^ dotBitCount t x else 0 := by
  rw [pauliZBoolMat, pauliStringMat_apply]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte, dotBitCount, Finset.card_filter, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    cases t j <;> cases x j <;> simp
  · simp only [hxy, ↓reduceIte]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hxy
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    by_cases hxj : x j = y j
    · exact absurd hxj hj
    · cases t j <;> cases hx : x j <;> cases hy : y j <;>
        simp [pauliSingleMat_def, hx, hy] at hxj ⊢

private lemma hadamardPiKronecker_apply {n : ℕ} (x y : Fin n → Bool) :
    (piKronecker fun _ : Fin n ↦ hadamardBoolMat) x y =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ n * (-1 : ℂ) ^ dotBitCount x y := by
  rw [piKronecker_apply, dotBitCount, Finset.card_filter, ← Finset.prod_pow_eq_pow_sum]
  have hterm (j : Fin n) :
      hadamardBoolMat (x j) (y j) =
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (-1 : ℂ) ^ (if x j && y j then 1 else 0) := by
    cases x j <;> cases y j <;> simp [hadamardBoolMat_apply]
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma explicitNullityUnitary_apply {n : ℕ} (hn : 0 < n) (x y : Fin n → Bool) :
    explicitNullityUnitary n x y =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ n *
        (-1 : ℂ) ^ (allOnesBit x + allOnesBit y + dotBitCount x y) := by
  rw [explicitNullityUnitary_def, Matrix.mul_apply, Finset.sum_eq_single y]
  · rw [Matrix.mul_apply, Finset.sum_eq_single x]
    · simp only [multiCtrlZMat_apply, ↓reduceIte, hn, true_and, hadamardPiKronecker_apply,
        allOnesBit, pow_add]
      split_ifs <;> ring
    · intro a _ hax
      simp [multiCtrlZMat_apply, Ne.symm hax]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · intro b _ hby
    simp [multiCtrlZMat_apply, hby]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma neg_one_pow_eq_of_mod_two {a b : ℕ} (h : a % 2 = b % 2) :
    (-1 : ℂ) ^ a = (-1 : ℂ) ^ b := by
  rw [← Nat.div_add_mod a 2, ← Nat.div_add_mod b 2, h, pow_add, pow_add, pow_mul, pow_mul]
  norm_num

private lemma trace_explicitNullityUnitary_pauli {n : ℕ} (hn : 0 < n)
    (s t p q : Fin n → Bool) :
    (pauliXBoolMat s * pauliZBoolMat t * explicitNullityUnitary n *
        pauliXBoolMat p * pauliZBoolMat q * (explicitNullityUnitary n)ᴴ).trace =
      (2 : ℂ)⁻¹ ^ n * (-1 : ℂ) ^ (dotBitCount t s + dotBitCount q p) *
        (∑ x : Fin n → Bool,
          (-1 : ℂ) ^ (dotBitCount (xorBitVec p t) x + allOnesBit x +
            allOnesBit (xorBitVec s x))) *
        (∑ y : Fin n → Bool,
          (-1 : ℂ) ^ (dotBitCount (xorBitVec q s) y + allOnesBit y +
            allOnesBit (xorBitVec p y))) := by
  have hH : (explicitNullityUnitary n)ᴴ = explicitNullityUnitary n := by
    rw [explicitNullityUnitary_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      multiCtrlZMat_conjTranspose, piKronecker_conjTranspose]
    simp [hadamardBoolMat_conjTranspose, mul_assoc]
  rw [hH]
  have hxz_row (a b x z : Fin n → Bool) :
      (pauliXBoolMat a * pauliZBoolMat b) x z =
        if z = xorBitVec a x then (-1 : ℂ) ^ dotBitCount b (xorBitVec a x) else 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single z]
    · rw [pauliXBoolMat_apply, pauliZBoolMat_apply, ite_eq_left rfl]
      by_cases h : z = xorBitVec a x
      · rw [ite_eq_left ((xorBitVec_eq_iff a x z).mpr h), ite_eq_left h, one_mul, h]
      · rw [ite_eq_right (mt (xorBitVec_eq_iff a x z).mp h), ite_eq_right h, zero_mul]
    · intro k _ hkz
      rw [pauliZBoolMat_apply, ite_eq_right hkz, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hbit6 (a b c d e f : Bool) :
      ((((if b && (a ^^ e) then 1 else 0) + (if (a ^^ e) && f then 1 else 0)) +
        (if d && (c ^^ f) then 1 else 0)) + (if (c ^^ f) && e then 1 else 0)) % 2 =
      ((((if b && a then 1 else 0) + (if d && c then 1 else 0)) +
        (if (c ^^ b) && e then 1 else 0)) + (if (d ^^ a) && f then 1 else 0)) % 2 := by
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide
  have hmul_row (a b u v : Fin n → Bool) :
      (pauliXBoolMat a * pauliZBoolMat b * explicitNullityUnitary n) u v =
        (-1 : ℂ) ^ dotBitCount b (xorBitVec a u) * explicitNullityUnitary n (xorBitVec a u) v := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (xorBitVec a u)]
    · simp [hxz_row]
    · intro k _ hk; simp [hxz_row, hk]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hterm (x y : Fin n → Bool) :
      ((pauliXBoolMat s * pauliZBoolMat t * explicitNullityUnitary n) x y) *
          ((pauliXBoolMat p * pauliZBoolMat q * explicitNullityUnitary n) y x) =
        (2 : ℂ)⁻¹ ^ n * (-1 : ℂ) ^ (dotBitCount t s + dotBitCount q p) *
          (-1 : ℂ) ^ (dotBitCount (xorBitVec p t) x + allOnesBit x +
            allOnesBit (xorBitVec s x)) *
          (-1 : ℂ) ^ (dotBitCount (xorBitVec q s) y + allOnesBit y +
            allOnesBit (xorBitVec p y)) := by
    rw [hmul_row, hmul_row, explicitNullityUnitary_apply hn, explicitNullityUnitary_apply hn]
    have hinv2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ n * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ n =
        (2 : ℂ)⁻¹ ^ n := by
      rw [← mul_pow, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    have hdots :
        (dotBitCount t (xorBitVec s x) + dotBitCount (xorBitVec s x) y +
          dotBitCount q (xorBitVec p y) + dotBitCount (xorBitVec p y) x) % 2 =
        (dotBitCount t s + dotBitCount q p +
          dotBitCount (xorBitVec p t) x + dotBitCount (xorBitVec q s) y) % 2 := by
      have hcard (a b : Fin n → Bool) :
          dotBitCount a b = ∑ j : Fin n, if a j && b j then 1 else 0 := by
        rw [dotBitCount, Finset.card_filter]
      rw [hcard, hcard, hcard, hcard, hcard, hcard, hcard, hcard,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      conv_lhs => rw [Finset.sum_nat_mod]
      conv_rhs => rw [Finset.sum_nat_mod]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      exact hbit6 (s j) (t j) (p j) (q j) (x j) (y j)
    have hpow := neg_one_pow_eq_of_mod_two (by omega :
      (dotBitCount t (xorBitVec s x) +
        (allOnesBit (xorBitVec s x) + allOnesBit y + dotBitCount (xorBitVec s x) y) +
        (dotBitCount q (xorBitVec p y) +
          (allOnesBit (xorBitVec p y) + allOnesBit x + dotBitCount (xorBitVec p y) x))) % 2 =
      ((dotBitCount t s + dotBitCount q p) +
        (dotBitCount (xorBitVec p t) x + allOnesBit x + allOnesBit (xorBitVec s x)) +
        (dotBitCount (xorBitVec q s) y + allOnesBit y + allOnesBit (xorBitVec p y))) % 2)
    trans (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ n * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ n) *
      (-1 : ℂ) ^ (dotBitCount t (xorBitVec s x) +
        (allOnesBit (xorBitVec s x) + allOnesBit y + dotBitCount (xorBitVec s x) y) +
        (dotBitCount q (xorBitVec p y) +
          (allOnesBit (xorBitVec p y) + allOnesBit x + dotBitCount (xorBitVec p y) x)))
    · simp only [pow_add]; ring
    · rw [hinv2, hpow]; simp only [pow_add]; ring
  let M1 := pauliXBoolMat s * pauliZBoolMat t * explicitNullityUnitary n
  let M2 := pauliXBoolMat p * pauliZBoolMat q * explicitNullityUnitary n
  have hassoc : pauliXBoolMat s * pauliZBoolMat t * explicitNullityUnitary n *
      pauliXBoolMat p * pauliZBoolMat q * explicitNullityUnitary n = M1 * M2 := by
    dsimp only [M1, M2]; simp only [mul_assoc]
  rw [hassoc]; simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  simp_rw [show ∀ x y, M1 x y * M2 y x = _ from hterm, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

private lemma sum_neg_one_pow_dotBitCount_eq_zero {n : ℕ} {d : Fin n → Bool}
    (hd : d ≠ fun _ ↦ false) :
    (∑ y : Fin n → Bool, (-1 : ℂ) ^ dotBitCount d y) = 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hd
  have hdj : d j = true := Bool.eq_true_of_not_eq_false hj
  let σ := Function.Involutive.toPerm (bitFlip j)
    (fun y ↦ by ext i; by_cases hi : i = j <;> simp [hi])
  have hpair : (∑ y : Fin n → Bool, (-1 : ℂ) ^ dotBitCount d y) =
      ∑ y : Fin n → Bool, (-1 : ℂ) ^ dotBitCount d (bitFlip j y) :=
    (Equiv.sum_comp σ (fun y ↦ (-1 : ℂ) ^ dotBitCount d y)).symm
  have hneg (y : Fin n → Bool) :
      (-1 : ℂ) ^ dotBitCount d (bitFlip j y) = -((-1 : ℂ) ^ dotBitCount d y) := by
    have hdiff : (dotBitCount d (bitFlip j y)) % 2 = (dotBitCount d y + 1) % 2 := by
      simp only [dotBitCount, Finset.card_filter]
      rw [Fintype.sum_eq_add_sum_subtype_ne _ j, Fintype.sum_eq_add_sum_subtype_ne _ j]
      have hrest : (∑ i : {i : Fin n // i ≠ j}, if d i.1 && bitFlip j y i.1 then 1 else 0) =
          ∑ i : {i : Fin n // i ≠ j}, if d i.1 && y i.1 then 1 else 0 :=
        Finset.sum_congr rfl fun i _ ↦ by simp [bitFlip_ne y i.2]
      rw [hrest, bitFlip_apply, Function.update_self, hdj]
      cases y j <;> simp <;> omega
    rw [neg_one_pow_eq_of_mod_two hdiff, pow_succ]; ring
  have hsum2 : (2 : ℂ) * (∑ y : Fin n → Bool, (-1 : ℂ) ^ dotBitCount d y) = 0 := by
    calc
      (2 : ℂ) * (∑ y : Fin n → Bool, (-1 : ℂ) ^ dotBitCount d y)
          = (∑ y : Fin n → Bool, (-1 : ℂ) ^ dotBitCount d y) +
              (∑ y : Fin n → Bool, (-1 : ℂ) ^ dotBitCount d (bitFlip j y)) := by
            rw [← hpair]; ring
      _ = ∑ y : Fin n → Bool, ((-1 : ℂ) ^ dotBitCount d y + -((-1 : ℂ) ^ dotBitCount d y)) := by
            rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun y _ ↦ by rw [hneg y]
      _ = 0 := by simp
  exact (mul_eq_zero.mp hsum2).resolve_left (by norm_num)

private noncomputable def expNullityFactor {n : ℕ} (a b c : Fin n → Bool) : ℂ :=
  ∑ y : Fin n → Bool,
    (-1 : ℂ) ^ (dotBitCount (xorBitVec a b) y + allOnesBit y + allOnesBit (xorBitVec c y))

private lemma norm_expNullityFactor_le {n : ℕ} (a b c : Fin n → Bool) :
    ‖expNullityFactor a b c‖ ≤ (2 : ℝ) ^ n := by
  calc
    ‖expNullityFactor a b c‖
        ≤ ∑ y : Fin n → Bool,
            ‖(-1 : ℂ) ^ (dotBitCount (xorBitVec a b) y + allOnesBit y +
              allOnesBit (xorBitVec c y))‖ := norm_sum_le _ _
    _ = (2 : ℝ) ^ n := by simp

private lemma norm_expNullityFactor_lt_of_ne {n : ℕ} (hn : 3 ≤ n) {a b c : Fin n → Bool}
    (hc : c ≠ fun _ ↦ false) :
    ‖expNullityFactor a b c‖ < (2 : ℝ) ^ n := by
  let ones : Fin n → Bool := fun _ ↦ true
  let onesC : Fin n → Bool := xorBitVec c ones
  have hne_ones : ones ≠ onesC := fun h ↦ hc <| funext fun j ↦ by
    have hj := congrFun h j
    cases hcj : c j <;> simp [ones, onesC, xorBitVec, hcj] at hj ⊢
  have hterm (y : Fin n → Bool) :
      (-1 : ℂ) ^ (dotBitCount (xorBitVec a b) y + allOnesBit y + allOnesBit (xorBitVec c y)) =
        (-1 : ℂ) ^ dotBitCount (xorBitVec a b) y +
          (if y = ones then -2 * (-1 : ℂ) ^ dotBitCount (xorBitVec a b) ones else 0) +
          (if y = onesC then -2 * (-1 : ℂ) ^ dotBitCount (xorBitVec a b) onesC else 0) := by
    by_cases hy1 : y = ones
    · subst hy1
      have ha1 : allOnesBit ones = 1 := by simp [allOnesBit, ones]
      have ha2 : allOnesBit (xorBitVec c ones) = 0 := by
        simp only [allOnesBit, ite_eq_right_iff]; intro hall; exfalso; apply hc
        funext j; have hj := hall j; cases hcj : c j <;> simp [ones, xorBitVec, hcj] at hj ⊢
      simp only [↓reduceIte, hne_ones, ha1, ha2, add_zero, pow_succ]; ring
    · by_cases hy2 : y = onesC
      · subst hy2
        have ha1 : allOnesBit onesC = 0 := by
          simp only [allOnesBit, ite_eq_right_iff]; intro hall
          exact absurd (funext fun j ↦ by simp [ones, hall j]) hne_ones
        have ha2 : allOnesBit (xorBitVec c onesC) = 1 := by
          rw [show xorBitVec c onesC = ones from xorBitVec_involutive c ones]
          simp [allOnesBit, ones]
        simp only [hy1, ↓reduceIte, ha1, ha2, add_zero, pow_succ]; ring
      · have ha1 : allOnesBit y = 0 := by
          simp only [allOnesBit, ite_eq_right_iff]; intro hall
          exact absurd (funext fun j ↦ by simp [ones, hall j]) hy1
        have ha2 : allOnesBit (xorBitVec c y) = 0 := by
          simp only [allOnesBit, ite_eq_right_iff]; intro hall; exfalso; apply hy2
          have heq : xorBitVec c y = ones := funext fun j ↦ by simp [ones, hall j]
          exact (xorBitVec_involutive c y).symm.trans (congrArg (xorBitVec c) heq)
        simp [hy1, hy2, ha1, ha2]
  have hexp :
      expNullityFactor a b c =
        (∑ y : Fin n → Bool, (-1 : ℂ) ^ dotBitCount (xorBitVec a b) y) +
          (-2 * (-1 : ℂ) ^ dotBitCount (xorBitVec a b) ones) +
          (-2 * (-1 : ℂ) ^ dotBitCount (xorBitVec a b) onesC) := by
    simp only [expNullityFactor]; simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp
  have h8 : (8 : ℝ) ≤ (2 : ℝ) ^ n :=
    (by norm_num : (8 : ℝ) = (2 : ℝ) ^ 3).trans_le (pow_le_pow_right₀ (by norm_num) hn)
  rw [hexp]
  by_cases hab : a = b
  · subst hab
    have hd0 : xorBitVec a a = fun _ ↦ false := funext fun j ↦ by cases a j <;> simp [xorBitVec]
    have hdot0 (y : Fin n → Bool) : dotBitCount (xorBitVec a a) y = 0 := by simp [hd0, dotBitCount]
    have hsum0 : (∑ y : Fin n → Bool, (-1 : ℂ) ^ dotBitCount (xorBitVec a a) y) = (2 : ℂ) ^ n := by
      simp [hdot0]
    rw [hsum0, hdot0, hdot0]
    have hval : (2 : ℂ) ^ n + -2 * (-1 : ℂ) ^ 0 + -2 * (-1 : ℂ) ^ 0 =
        (((2 : ℝ) ^ n - 4 : ℝ) : ℂ) := by push_cast; ring
    rw [hval, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
  · have hd_ne : xorBitVec a b ≠ fun _ ↦ false := fun h ↦ hab <| funext fun j ↦ by
      have hj := congrFun h j
      cases haj : a j <;> cases hbj : b j <;> simp [xorBitVec, haj, hbj] at hj ⊢
    rw [sum_neg_one_pow_dotBitCount_eq_zero hd_ne, zero_add]
    calc ‖-2 * (-1 : ℂ) ^ dotBitCount (xorBitVec a b) ones +
          -2 * (-1 : ℂ) ^ dotBitCount (xorBitVec a b) onesC‖
        ≤ ‖-2 * (-1 : ℂ) ^ dotBitCount (xorBitVec a b) ones‖ +
            ‖-2 * (-1 : ℂ) ^ dotBitCount (xorBitVec a b) onesC‖ := norm_add_le _ _
      _ = 4 := by simp; norm_num
      _ < (2 : ℝ) ^ n := by linarith

private lemma norm_expNullityFactor_eq_iff {n : ℕ} (hn : 3 ≤ n) (a b c : Fin n → Bool) :
    ‖expNullityFactor a b c‖ = (2 : ℝ) ^ n ↔ c = (fun _ ↦ false) ∧ a = b := by
  constructor
  · intro hnorm
    have hc : c = fun _ ↦ false := by
      by_contra hc_ne; exact absurd hnorm (ne_of_lt (norm_expNullityFactor_lt_of_ne hn hc_ne))
    refine ⟨hc, ?_⟩
    by_contra hab
    have hd_ne : xorBitVec a b ≠ fun _ ↦ false := fun h ↦ hab <| funext fun j ↦ by
      have hj := congrFun h j
      cases haj : a j <;> cases hbj : b j <;> simp [xorBitVec, haj, hbj] at hj ⊢
    have h0 (y : Fin n → Bool) :
        (-1 : ℂ) ^ (dotBitCount (xorBitVec a b) y + allOnesBit y + allOnesBit (xorBitVec c y)) =
          (-1 : ℂ) ^ dotBitCount (xorBitVec a b) y := by
      rw [show xorBitVec c y = y from funext fun j ↦ by simp [hc, xorBitVec]]
      exact neg_one_pow_eq_of_mod_two (by omega)
    have hzero : expNullityFactor a b c = 0 := by
      simp only [expNullityFactor]; simp_rw [h0]; exact sum_neg_one_pow_dotBitCount_eq_zero hd_ne
    rw [hzero, norm_zero] at hnorm
    linarith [show (0 : ℝ) < (2 : ℝ) ^ n by positivity]
  · rintro ⟨rfl, rfl⟩
    have hd0 : xorBitVec a a = fun _ ↦ false := funext fun j ↦ by cases a j <;> simp [xorBitVec]
    have h0 (y : Fin n → Bool) :
        (-1 : ℂ) ^ (dotBitCount (xorBitVec a a) y + allOnesBit y +
          allOnesBit (xorBitVec (fun _ ↦ false) y)) = 1 := by
      rw [hd0, show xorBitVec (fun _ ↦ false) y = y from funext fun j ↦ by simp [xorBitVec],
        show dotBitCount (fun _ : Fin n ↦ false) y = 0 by simp [dotBitCount]]
      exact (neg_one_pow_eq_of_mod_two (b := 0) (by omega)).trans (pow_zero _)
    simp only [expNullityFactor]; simp_rw [h0]; simp

private lemma pauliStringMat_eq_xz {n : ℕ} (u : Fin n → Fin 4) :
    pauliStringMat u =
      (∏ j : Fin n, pauliXZPhase1 (u j)) •
        (pauliXBoolMat (fun j ↦ pauliXBit (u j)) * pauliZBoolMat (fun j ↦ pauliZBit (u j))) := by
  ext x y
  simp only [pauliStringMat_apply, Matrix.smul_apply, piKronecker_mul,
    pauliXBoolMat, pauliZBoolMat, pauliStringMat_def, piKronecker_apply,
    smul_eq_mul, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simpa [Matrix.smul_apply, smul_eq_mul] using
    congrFun₂ (pauliSingleMat_eq_xz (u j)) (x j) (y j)

private lemma eq_zero_of_pauliBits_false {a : Fin 4}
    (hx : pauliXBit a = false) (hz : pauliZBit a = false) : a = 0 := by
  fin_cases a <;> simp [pauliXBit, pauliZBit] at hx hz ⊢

private lemma norm_prod_pauliXZPhase1 {n : ℕ} (w : Fin n → Fin 4) :
    ‖∏ j : Fin n, pauliXZPhase1 (w j)‖ = 1 := by
  rw [norm_prod]; exact Finset.prod_eq_one fun j _ ↦ by dsimp [pauliXZPhase1]; split_ifs <;> simp

/-- For $n \ge 3$, the unitary Pauli function of $U_n = C^{n-1}Z\, H^{\otimes n}\, C^{n-1}Z$
takes values in $\{\pm 1\}$ only at the identity pair $(\mathbf{0}, \mathbf{0})$, so
$s(U_n) = 1$. -/
theorem unitaryPauliOneCount_explicitNullityUnitary {n : ℕ} (hn : 3 ≤ n) :
    unitaryPauliOneCount (explicitNullityUnitary n) = 1 := by
  have hn0 : 0 < n := by omega
  have hfilter :
      (Finset.univ.filter fun p : (Fin n → Fin 4) × (Fin n → Fin 4) ↦
        unitaryPauliFun (explicitNullityUnitary n) p.1 p.2 = 1 ∨
          unitaryPauliFun (explicitNullityUnitary n) p.1 p.2 = -1) = {(0, 0)} := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · intro huv
      let s : Fin n → Bool := fun j ↦ pauliXBit (u j)
      let t : Fin n → Bool := fun j ↦ pauliZBit (u j)
      let p : Fin n → Bool := fun j ↦ pauliXBit (v j)
      let q : Fin n → Bool := fun j ↦ pauliZBit (v j)
      let cu : ℂ := ∏ j : Fin n, pauliXZPhase1 (u j)
      let cv : ℂ := ∏ j : Fin n, pauliXZPhase1 (v j)
      have htr_norm : ‖(pauliStringMat u * explicitNullityUnitary n * pauliStringMat v *
          (explicitNullityUnitary n)ᴴ).trace‖ = (2 : ℝ) ^ n := by
        have h1 : ‖(unitaryPauliFun (explicitNullityUnitary n) u v : ℂ)‖ = 1 := by
          rw [Complex.norm_real]; rcases huv with h | h <;> rw [h] <;> norm_num
        rw [unitaryPauliFun_ofReal_eq, norm_div, norm_pow, Complex.norm_ofNat] at h1
        exact (div_eq_one_iff_eq (by positivity : (2 : ℝ) ^ n ≠ 0)).mp h1
      have htr_eq : (pauliStringMat u * explicitNullityUnitary n * pauliStringMat v *
          (explicitNullityUnitary n)ᴴ).trace = (cu * cv) *
          (pauliXBoolMat s * pauliZBoolMat t * explicitNullityUnitary n *
            pauliXBoolMat p * pauliZBoolMat q * (explicitNullityUnitary n)ᴴ).trace := by
        rw [pauliStringMat_eq_xz u, pauliStringMat_eq_xz v]
        have hmat : (cu • (pauliXBoolMat s * pauliZBoolMat t)) * explicitNullityUnitary n *
            (cv • (pauliXBoolMat p * pauliZBoolMat q)) * (explicitNullityUnitary n)ᴴ =
            (cu * cv) • (pauliXBoolMat s * pauliZBoolMat t * explicitNullityUnitary n *
              pauliXBoolMat p * pauliZBoolMat q * (explicitNullityUnitary n)ᴴ) := by
          simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_assoc, mul_comm cv cu]
        rw [hmat, Matrix.trace_smul, smul_eq_mul]
      rw [htr_eq, norm_mul, norm_mul, norm_prod_pauliXZPhase1 u, norm_prod_pauliXZPhase1 v,
        mul_one, one_mul, trace_explicitNullityUnitary_pauli hn0 s t p q, norm_mul, norm_mul,
        norm_mul, norm_pow, norm_inv, Complex.norm_ofNat, norm_pow, norm_neg, norm_one, one_pow,
        mul_one] at htr_norm
      have hprod : ‖expNullityFactor p t s‖ * ‖expNullityFactor q s p‖ =
          (2 : ℝ) ^ n * (2 : ℝ) ^ n := by
        have h2pow : (2 : ℝ) ^ n ≠ 0 := by positivity
        calc ‖expNullityFactor p t s‖ * ‖expNullityFactor q s p‖
            = (2 : ℝ) ^ n * ((2 : ℝ)⁻¹ ^ n * ‖expNullityFactor p t s‖ *
                ‖expNullityFactor q s p‖) := by rw [inv_pow]; field_simp [h2pow]
          _ = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by dsimp only [expNullityFactor]; rw [htr_norm]
      have hb1 := norm_expNullityFactor_le p t s
      have hb2 := norm_expNullityFactor_le q s p
      have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have heq1 : ‖expNullityFactor p t s‖ = (2 : ℝ) ^ n :=
        eq_of_le_of_not_lt hb1 fun hlt ↦
          ne_of_lt (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hlt hb2 (norm_nonneg _) hpos) hprod
      have heq2 : ‖expNullityFactor q s p‖ = (2 : ℝ) ^ n :=
        eq_of_le_of_not_lt hb2 fun hlt ↦
          ne_of_lt (mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hb1 hlt (norm_nonneg _) hpos) hprod
      obtain ⟨hs0, hpt⟩ := (norm_expNullityFactor_eq_iff hn p t s).mp heq1
      obtain ⟨hp0, hqs⟩ := (norm_expNullityFactor_eq_iff hn q s p).mp heq2
      exact ⟨funext fun j ↦ eq_zero_of_pauliBits_false (congrFun hs0 j)
          (by change t j = false; rw [← hpt]; exact congrFun hp0 j),
        funext fun j ↦ eq_zero_of_pauliBits_false (congrFun hp0 j)
          (by change q j = false; rw [hqs]; exact congrFun hs0 j)⟩
    · rintro ⟨rfl, rfl⟩
      left
      have hU := (explicitNullityUnitaryUnitary n).2
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
        coe_explicitNullityUnitaryUnitary] at hU
      rw [unitaryPauliFun_def, pauliStringMat_zero, Matrix.one_mul, Matrix.mul_one, hU,
        Matrix.trace_one, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        Nat.cast_pow, Nat.cast_ofNat, div_self (pow_ne_zero n (by norm_num)), Complex.one_re]
  rw [unitaryPauliOneCount_def, hfilter, Finset.card_singleton]

/-- For $n \ge 3$, the unitary stabilizer nullity of
$U_n = C^{n-1}Z\, H^{\otimes n}\, C^{n-1}Z$ equals $2n$. -/
theorem unitaryStabilizerNullity_explicitNullityUnitary {n : ℕ} (hn : 3 ≤ n) :
    unitaryStabilizerNullity (explicitNullityUnitary n) = ((2 * n : ℕ) : ℝ) := by
  rw [unitaryStabilizerNullity_def, unitaryPauliOneCount_explicitNullityUnitary hn,
    Nat.cast_one, Real.logb_one, sub_zero]

/-- For $n \ge 3$, synthesizing $U_n = C^{n-1}Z\, H^{\otimes n}\, C^{n-1}Z$ over Clifford+$T$
without ancillas requires at least $2n$ $T$ gates: $2n \le t(U_n)$. -/
theorem two_mul_le_tCount_explicitNullityUnitaryUnitary {n : ℕ} (hn : 3 ≤ n) :
    ((2 * n : ℕ) : WithTop ℕ) ≤ tCount (explicitNullityUnitaryUnitary n) := by
  have hle := unitaryStabilizerNullity_le_tCount (explicitNullityUnitaryUnitary n)
  rw [coe_explicitNullityUnitaryUnitary, unitaryStabilizerNullity_explicitNullityUnitary hn] at hle
  cases h : tCount (explicitNullityUnitaryUnitary n) with
  | top => exact le_top
  | coe k =>
    rw [h, WithTop.map_coe, WithTop.coe_le_coe] at hle
    exact WithTop.coe_le_coe.mpr (Nat.cast_le (α := ℝ).mp hle)

/-- For every $n \ge 3$, there exists an $n$-qubit unitary (witnessed by
$U_n = C^{n-1}Z\, H^{\otimes n}\, C^{n-1}Z$) whose unitary stabilizer nullity strictly exceeds
$\sup_{C \in \mathcal{C}_n} v_s(U C|0\rangle^{\otimes n})$. -/
theorem exists_unitaryStabilizerNullity_gt_sup_stateStabilizerNullity {n : ℕ} (hn : 3 ≤ n) :
    ∃ U : Matrix.unitaryGroup (Fin n → Bool) ℂ,
      (⨆ C : cliffordGroup n,
        stateStabilizerNullity (matAction (U.1 * C.1.1) (ketZero n))) <
      unitaryStabilizerNullity U.1 := by
  refine ⟨explicitNullityUnitaryUnitary n, ?_⟩
  have hsup := iSup_clifford_stateStabilizerNullity_le_nat (explicitNullityUnitaryUnitary n)
  rw [coe_explicitNullityUnitaryUnitary, unitaryStabilizerNullity_explicitNullityUnitary hn]
  have hlt : (n : ℝ) < ((2 * n : ℕ) : ℝ) := by exact_mod_cast (by omega : n < 2 * n)
  exact lt_of_le_of_lt hsup hlt

/-- Subtype-indexed stabilizer-state separation for $n \ge 3$: there exists an $n$-qubit unitary
$U$ (witnessed by $U_n = C^{n-1}Z\, H^{\otimes n}\, C^{n-1}Z$) such that
$\sup_{|\psi\rangle} v_s(U|\psi\rangle) < v(U)$ over the subtype of $n$-qubit stabilizer states. -/
theorem exists_unitaryStabilizerNullity_gt_iSup_subtype {n : ℕ} (hn : 3 ≤ n) :
    ∃ U : Matrix.unitaryGroup (Fin n → Bool) ℂ,
      (⨆ ψ : {ψ : QubitSpace n // IsStabilizerState ψ},
        stateStabilizerNullity (matAction U.1 ψ.1)) <
      unitaryStabilizerNullity U.1 := by
  refine ⟨explicitNullityUnitaryUnitary n, ?_⟩
  have hsup := iSup_subtype_stateStabilizerNullity_le_nat (explicitNullityUnitaryUnitary n)
  rw [coe_explicitNullityUnitaryUnitary, unitaryStabilizerNullity_explicitNullityUnitary hn]
  have hlt : (n : ℝ) < ((2 * n : ℕ) : ℝ) := by exact_mod_cast (by omega : n < 2 * n)
  exact lt_of_le_of_lt hsup hlt

end Explicit2nFamily

section PositiveQubitTensorFamily

/-- Single-qubit unitary matrix $T H T$ on `Bool`, achieving unitary stabilizer nullity $2$. -/
noncomputable def thtSingleMat : Matrix Bool Bool ℂ :=
  tGateMat * hadamardBoolMat * tGateMat

/-- Definitional expansion of `thtSingleMat`. -/
lemma thtSingleMat_def : thtSingleMat = tGateMat * hadamardBoolMat * tGateMat := by rfl

/-- `thtSingleMat` belongs to `Matrix.unitaryGroup Bool ℂ`. -/
theorem thtSingleMat_mem_unitaryGroup : thtSingleMat ∈ Matrix.unitaryGroup Bool ℂ :=
  Submonoid.mul_mem _
    (Submonoid.mul_mem _ tGateMat_mem_unitaryGroup hadamardBoolMat_mem_unitaryGroup)
    tGateMat_mem_unitaryGroup

/-- The $n$-fold Kronecker power $(T H T)^{\otimes n}$ on `Fin n → Bool`. -/
noncomputable def thtTensorMat (n : ℕ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  piKronecker fun _ : Fin n ↦ thtSingleMat

/-- Definitional expansion of `thtTensorMat`. -/
lemma thtTensorMat_def (n : ℕ) :
    thtTensorMat n = piKronecker fun _ : Fin n ↦ thtSingleMat := by rfl

/-- `thtTensorMat n` belongs to `Matrix.unitaryGroup (Fin n → Bool) ℂ`. -/
theorem thtTensorMat_mem_unitaryGroup (n : ℕ) :
    thtTensorMat n ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  have hsingle : thtSingleMat * thtSingleMatᴴ = 1 := by
    have hU := thtSingleMat_mem_unitaryGroup
    rwa [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hU
  rw [thtTensorMat_def, Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    piKronecker_conjTranspose, piKronecker_mul]
  simp only [hsingle]
  exact piKronecker_one

/-- `thtTensorMat n` bundled as an element of `Matrix.unitaryGroup (Fin n → Bool) ℂ`. -/
@[expose]
noncomputable def thtTensorUnitary (n : ℕ) : Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  ⟨thtTensorMat n, thtTensorMat_mem_unitaryGroup n⟩

/-- Definitional expansion of `thtTensorUnitary`. -/
lemma thtTensorUnitary_def (n : ℕ) :
    thtTensorUnitary n = ⟨thtTensorMat n, thtTensorMat_mem_unitaryGroup n⟩ := by rfl

/-- Underlying matrix of `thtTensorUnitary n`. -/
@[simp, grind =]
lemma coe_thtTensorUnitary (n : ℕ) : (thtTensorUnitary n).1 = thtTensorMat n := by rfl

private lemma exp_pi_div_four_identities :
    Complex.exp (Complex.I * Real.pi / 4) =
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (1 + Complex.I) ∧
      Complex.exp (-Complex.I * Real.pi / 4) =
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (1 - Complex.I) := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) / 2 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    rw [div_eq_iff (by norm_num)]
    calc ((Real.sqrt 2 : ℝ) : ℂ)
        = ((Real.sqrt 2 : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) := by
          rw [mul_inv_cancel₀ (by positivity), mul_one]
      _ = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * 2 := by rw [← mul_assoc, ← sq, hsq, mul_comm]
  refine ⟨?_, ?_⟩
  · rw [show Complex.I * Real.pi / 4 = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_four, Real.sin_pi_div_four]; push_cast; rw [h2]; ring
  · rw [show -Complex.I * Real.pi / 4 = ((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
    push_cast; rw [h2]; ring

private lemma tGateMat_conj_zero :
    tGateMat * pauliSingleMat 0 * tGateMatᴴ = pauliSingleMat 0 := by
  have hU := tGateMat_mem_unitaryGroup
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hU
  rw [pauliSingleMat_zero, Matrix.mul_one, hU]

private lemma tGateMat_conj_one :
    tGateMat * pauliSingleMat 1 * tGateMatᴴ =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (pauliSingleMat 1 + pauliSingleMat 2) := by
  obtain ⟨hexp, hexp_neg⟩ := exp_pi_div_four_identities
  ext b c
  cases b <;> cases c <;>
    simp only [Matrix.mul_apply, Fintype.sum_bool, tGateAdjointMat_eq_diagonal,
      Matrix.diagonal_apply, tGateMat_apply, pauliSingleMat_one_false_false,
      pauliSingleMat_one_false_true, pauliSingleMat_one_true_false, pauliSingleMat_one_true_true,
      pauliSingleMat_two_false_false, pauliSingleMat_two_false_true, pauliSingleMat_two_true_false,
      pauliSingleMat_two_true_true, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, hexp, hexp_neg] <;>
    ring

private lemma tGateMat_conj_two :
    tGateMat * pauliSingleMat 2 * tGateMatᴴ =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (-pauliSingleMat 1 + pauliSingleMat 2) := by
  obtain ⟨hexp, hexp_neg⟩ := exp_pi_div_four_identities
  ext b c; cases b <;> cases c
  · simp [Matrix.mul_apply, tGateAdjointMat_eq_diagonal]
  · simp only [Matrix.mul_apply, Fintype.sum_bool, tGateAdjointMat_eq_diagonal,
      Matrix.diagonal_apply, tGateMat_apply, pauliSingleMat_one_false_true,
      pauliSingleMat_two_false_false, pauliSingleMat_two_false_true, pauliSingleMat_two_true_false,
      pauliSingleMat_two_true_true, Bool.false_eq_true, ↓reduceIte,
      Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply, smul_eq_mul, hexp_neg]
    ring_nf; rw [Complex.I_sq]; ring
  · simp only [Matrix.mul_apply, Fintype.sum_bool, tGateAdjointMat_eq_diagonal,
      Matrix.diagonal_apply, tGateMat_apply, pauliSingleMat_one_true_false,
      pauliSingleMat_two_false_false, pauliSingleMat_two_false_true, pauliSingleMat_two_true_false,
      pauliSingleMat_two_true_true, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply, smul_eq_mul, hexp]
    ring_nf; rw [Complex.I_sq]; ring
  · simp [Matrix.mul_apply, tGateAdjointMat_eq_diagonal]

private lemma tGateMat_conj_three :
    tGateMat * pauliSingleMat 3 * tGateMatᴴ = pauliSingleMat 3 := by
  have hU := tGateMat_mem_unitaryGroup
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hU
  ext b c; cases b <;> cases c
  · simp [Matrix.mul_apply, tGateAdjointMat_eq_diagonal]
  · simp [Matrix.mul_apply, tGateAdjointMat_eq_diagonal]
  · simp [Matrix.mul_apply, tGateAdjointMat_eq_diagonal]
  · simpa [Matrix.mul_apply, tGateAdjointMat_eq_diagonal] using
      congrArg Neg.neg (congrFun₂ hU true true)

private lemma hadamardBoolMat_conj_pauliSingleMat (a : Fin 4) :
    hadamardBoolMat * pauliSingleMat a * hadamardBoolMatᴴ =
      match a with
      | 0 => pauliSingleMat 0 | 1 => pauliSingleMat 3
      | 2 => -pauliSingleMat 2 | 3 => pauliSingleMat 1 := by
  have hinv2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 2 = (2 : ℂ)⁻¹ := by
    rw [sq, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [hadamardBoolMat_conjTranspose]
  fin_cases a <;> ext b c <;> cases b <;> cases c <;>
    simp [Matrix.mul_apply, hadamardBoolMat_apply] <;> ring_nf <;> rw [hinv2] <;> ring

private noncomputable def thtSingleFactor (a b : Fin 4) : ℝ :=
  match a, b with
  | 0, 0 => 1 | 1, 1 => 1 / 2 | 2, 1 => -(1 / 2) | 3, 1 => (Real.sqrt 2)⁻¹
  | 1, 2 => 1 / 2 | 2, 2 => -(1 / 2) | 3, 2 => -(Real.sqrt 2)⁻¹
  | 1, 3 => (Real.sqrt 2)⁻¹ | 2, 3 => (Real.sqrt 2)⁻¹ | _, _ => 0

private lemma inv_sqrt_two_mul_self_complex :
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num

private lemma thtSingleMat_conj_pauliSingleMat :
    ∀ b : Fin 4,
      thtSingleMat * pauliSingleMat b * thtSingleMatᴴ =
        ∑ a : Fin 4, (thtSingleFactor a b : ℂ) • pauliSingleMat a
  | 0 => by
    have h1 : tGateMat * (hadamardBoolMat * (tGateMat * pauliSingleMat 0 * tGateMatᴴ) *
        hadamardBoolMatᴴ) * tGateMatᴴ = pauliSingleMat 0 := by
      rw [tGateMat_conj_zero, hadamardBoolMat_conj_pauliSingleMat 0, tGateMat_conj_zero]
    simpa [thtSingleMat_def, Matrix.conjTranspose_mul, mul_assoc, Fin.sum_univ_four,
      thtSingleFactor] using h1
  | 1 => by
    have h1 : tGateMat * (hadamardBoolMat * (tGateMat * pauliSingleMat 1 * tGateMatᴴ) *
        hadamardBoolMatᴴ) * tGateMatᴴ =
        ∑ a : Fin 4, (thtSingleFactor a 1 : ℂ) • pauliSingleMat a := by
      rw [Fin.sum_univ_four, tGateMat_conj_one]
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
        hadamardBoolMat_conj_pauliSingleMat 1, hadamardBoolMat_conj_pauliSingleMat 2,
        Matrix.mul_neg, Matrix.neg_mul, tGateMat_conj_three, tGateMat_conj_two, smul_add, smul_neg,
        smul_smul, inv_sqrt_two_mul_self_complex]
      ext x y; cases x <;> cases y <;> simp [thtSingleFactor] <;> ring
    simpa only [thtSingleMat_def, Matrix.conjTranspose_mul, mul_assoc] using h1
  | 2 => by
    have h1 : tGateMat * (hadamardBoolMat * (tGateMat * pauliSingleMat 2 * tGateMatᴴ) *
        hadamardBoolMatᴴ) * tGateMatᴴ =
        ∑ a : Fin 4, (thtSingleFactor a 2 : ℂ) • pauliSingleMat a := by
      rw [Fin.sum_univ_four, tGateMat_conj_two]
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg,
        Matrix.neg_mul, hadamardBoolMat_conj_pauliSingleMat 1,
        hadamardBoolMat_conj_pauliSingleMat 2, tGateMat_conj_three, tGateMat_conj_two,
        smul_add, smul_neg, smul_smul, inv_sqrt_two_mul_self_complex]
      ext x y; cases x <;> cases y <;> simp [thtSingleFactor] <;> ring
    simpa only [thtSingleMat_def, Matrix.conjTranspose_mul, mul_assoc] using h1
  | 3 => by
    have h1 : tGateMat * (hadamardBoolMat * (tGateMat * pauliSingleMat 3 * tGateMatᴴ) *
        hadamardBoolMatᴴ) * tGateMatᴴ =
        ∑ a : Fin 4, (thtSingleFactor a 3 : ℂ) • pauliSingleMat a := by
      rw [Fin.sum_univ_four, tGateMat_conj_three, hadamardBoolMat_conj_pauliSingleMat 3,
        tGateMat_conj_one]
      ext x y; cases x <;> cases y <;> simp [thtSingleFactor] <;> ring
    simpa only [thtSingleMat_def, Matrix.conjTranspose_mul, mul_assoc] using h1

private lemma trace_pauliSingleMat_mul_thtSingleMat_div_two (a b : Fin 4) :
    (pauliSingleMat a * thtSingleMat * pauliSingleMat b * thtSingleMatᴴ).trace / 2 =
      (thtSingleFactor a b : ℂ) := by
  have hassoc :
      pauliSingleMat a * thtSingleMat * pauliSingleMat b * thtSingleMatᴴ =
        pauliSingleMat a * (thtSingleMat * pauliSingleMat b * thtSingleMatᴴ) := by
    simp only [mul_assoc]
  rw [hassoc, thtSingleMat_conj_pauliSingleMat b, Matrix.mul_sum, Matrix.trace_sum,
    Finset.sum_eq_single a]
  · rw [Matrix.mul_smul, Matrix.trace_smul, trace_pauliSingleMat_mul, ite_eq_left rfl,
      smul_eq_mul, mul_div_cancel_right₀ _ (by norm_num : (2 : ℂ) ≠ 0)]
  · intro c _ hca
    rw [Matrix.mul_smul, Matrix.trace_smul, trace_pauliSingleMat_mul, ite_eq_right hca.symm,
      smul_zero]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma unitaryPauliFun_thtTensorMat (n : ℕ) (u v : Fin n → Fin 4) :
    unitaryPauliFun (thtTensorMat n) u v =
      ∏ j : Fin n, thtSingleFactor (u j) (v j) := by
  have hmat :
      pauliStringMat u * thtTensorMat n * pauliStringMat v * (thtTensorMat n)ᴴ =
        piKronecker fun j : Fin n ↦
          pauliSingleMat (u j) * thtSingleMat * pauliSingleMat (v j) * thtSingleMatᴴ := by
    simp only [pauliStringMat_def, thtTensorMat_def, piKronecker_conjTranspose,
      piKronecker_mul]
  have h2pow : ((2 : ℂ) ^ n) = ∏ _ : Fin n, (2 : ℂ) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have htr :
      (pauliStringMat u * thtTensorMat n * pauliStringMat v * (thtTensorMat n)ᴴ).trace /
          ((2 : ℂ) ^ n) =
        (((∏ j : Fin n, thtSingleFactor (u j) (v j) : ℝ) : ℂ)) := by
    rw [hmat, trace_piKronecker, h2pow, ← Finset.prod_div_distrib]
    simp_rw [trace_pauliSingleMat_mul_thtSingleMat_div_two]
    push_cast
    rfl
  rw [unitaryPauliFun_def, htr, Complex.ofReal_re]

private lemma inv_sqrt_two_lt_one : (Real.sqrt 2)⁻¹ < 1 := by
  have hgt : (1 : ℝ) < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact inv_lt_one_of_one_lt₀ hgt

private lemma abs_thtSingleFactor_le_one (a b : Fin 4) :
    |thtSingleFactor a b| ≤ 1 := by
  have hlt := inv_sqrt_two_lt_one
  have hnn : 0 ≤ (Real.sqrt 2)⁻¹ := by positivity
  fin_cases a <;> fin_cases b <;>
    simp [thtSingleFactor, abs_of_nonneg hnn] <;> linarith

private lemma abs_thtSingleFactor_lt_one_of_ne {a b : Fin 4} (h : ¬(a = 0 ∧ b = 0)) :
    |thtSingleFactor a b| < 1 := by
  have hlt := inv_sqrt_two_lt_one
  have hnn : 0 ≤ (Real.sqrt 2)⁻¹ := by positivity
  fin_cases a <;> fin_cases b <;>
    simp [thtSingleFactor, abs_of_nonneg hnn] at h ⊢ <;> linarith

/-- For every $n \in \mathbb{N}$, the unitary Pauli function of $(T H T)^{\otimes n}$ takes values
in $\{\pm 1\}$ solely at $(\mathbf{0}, \mathbf{0})$, so $s((T H T)^{\otimes n}) = 1$. -/
theorem unitaryPauliOneCount_thtTensorMat (n : ℕ) :
    unitaryPauliOneCount (thtTensorMat n) = 1 := by
  have hfilter :
      (Finset.univ.filter fun p : (Fin n → Fin 4) × (Fin n → Fin 4) ↦
        unitaryPauliFun (thtTensorMat n) p.1 p.2 = 1 ∨
          unitaryPauliFun (thtTensorMat n) p.1 p.2 = -1) = {(0, 0)} := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · intro huv
      have habs : ∏ j : Fin n, |thtSingleFactor (u j) (v j)| = 1 := by
        rw [← Finset.abs_prod, ← unitaryPauliFun_thtTensorMat]
        rcases huv with h | h <;> rw [h] <;> norm_num
      have hall : ∀ j : Fin n, u j = 0 ∧ v j = 0 := by
        intro j₀
        by_contra hj₀
        rw [Fintype.prod_eq_mul_prod_subtype_ne _ j₀] at habs
        have hlt := abs_thtSingleFactor_lt_one_of_ne hj₀
        have hrest_le :
            (∏ i : {i : Fin n // i ≠ j₀}, |thtSingleFactor (u i.1) (v i.1)|) ≤ 1 :=
          (Finset.prod_induction (fun i : {i : Fin n // i ≠ j₀} ↦
              |thtSingleFactor (u i.1) (v i.1)|)
            (fun r : ℝ ↦ 0 ≤ r ∧ r ≤ 1)
            (fun _ _ ha hb ↦ ⟨mul_nonneg ha.1 hb.1, by nlinarith⟩)
            ⟨zero_le_one, le_rfl⟩
            fun i _ ↦ ⟨abs_nonneg _, abs_thtSingleFactor_le_one (u i.1) (v i.1)⟩).2
        have hmul_lt :
            |thtSingleFactor (u j₀) (v j₀)| *
              (∏ i : {i : Fin n // i ≠ j₀}, |thtSingleFactor (u i.1) (v i.1)|) < 1 :=
          lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) hrest_le) hlt
        linarith
      exact ⟨funext fun j ↦ (hall j).1, funext fun j ↦ (hall j).2⟩
    · rintro ⟨rfl, rfl⟩
      left
      rw [unitaryPauliFun_thtTensorMat]
      exact Finset.prod_eq_one fun _ _ ↦ rfl
  rw [unitaryPauliOneCount_def, hfilter, Finset.card_singleton]

/-- For every $n \in \mathbb{N}$, the unitary stabilizer nullity of $(T H T)^{\otimes n}$ equals
$2n$. -/
theorem unitaryStabilizerNullity_thtTensorMat (n : ℕ) :
    unitaryStabilizerNullity (thtTensorMat n) = ((2 * n : ℕ) : ℝ) := by
  rw [unitaryStabilizerNullity_def, unitaryPauliOneCount_thtTensorMat,
    Nat.cast_one, Real.logb_one, sub_zero]

/-- For every positive qubit count $n > 0$, there exists an $n$-qubit unitary (witnessed by
$(T H T)^{\otimes n}$) whose unitary stabilizer nullity strictly exceeds
$\sup_{C \in \mathcal{C}_n} v_s(U C|0\rangle^{\otimes n})$. -/
theorem exists_unitaryStabilizerNullity_gt_sup_stateStabilizerNullity_of_pos {n : ℕ}
    (hn : 0 < n) :
    ∃ U : Matrix.unitaryGroup (Fin n → Bool) ℂ,
      (⨆ C : cliffordGroup n,
        stateStabilizerNullity (matAction (U.1 * C.1.1) (ketZero n))) <
      unitaryStabilizerNullity U.1 := by
  refine ⟨thtTensorUnitary n, ?_⟩
  have hsup := iSup_clifford_stateStabilizerNullity_le_nat (thtTensorUnitary n)
  rw [coe_thtTensorUnitary, unitaryStabilizerNullity_thtTensorMat]
  have hlt : (n : ℝ) < ((2 * n : ℕ) : ℝ) := by exact_mod_cast (by omega : n < 2 * n)
  exact lt_of_le_of_lt hsup hlt

/-- Subtype-indexed stabilizer-state separation for every positive qubit count $n > 0$: there
exists an $n$-qubit unitary $U$ (witnessed by $(T H T)^{\otimes n}$) such that
$\sup_{|\psi\rangle} v_s(U|\psi\rangle) < v(U)$ over the subtype of $n$-qubit stabilizer states. -/
theorem exists_unitaryStabilizerNullity_gt_iSup_subtype_of_pos {n : ℕ} (hn : 0 < n) :
    ∃ U : Matrix.unitaryGroup (Fin n → Bool) ℂ,
      (⨆ ψ : {ψ : QubitSpace n // IsStabilizerState ψ},
        stateStabilizerNullity (matAction U.1 ψ.1)) <
      unitaryStabilizerNullity U.1 := by
  refine ⟨thtTensorUnitary n, ?_⟩
  have hsup := iSup_subtype_stateStabilizerNullity_le_nat (thtTensorUnitary n)
  rw [coe_thtTensorUnitary, unitaryStabilizerNullity_thtTensorMat]
  have hlt : (n : ℝ) < ((2 * n : ℕ) : ℝ) := by exact_mod_cast (by omega : n < 2 * n)
  exact lt_of_le_of_lt hsup hlt

/-- Sharpness at $n = 0$: every $0$-qubit unitary has vanishing unitary stabilizer nullity
$v(U) = 0$. -/
theorem unitaryStabilizerNullity_zero_qubits
    (U : Matrix.unitaryGroup (Fin 0 → Bool) ℂ) :
    unitaryStabilizerNullity U.1 = 0 := by
  obtain ⟨k, hk, _, hnull⟩ := exists_nat_unitaryStabilizerNullity U
  rw [Nat.mul_zero, Nat.le_zero] at hk
  simp [hnull, hk]

end PositiveQubitTensorFamily

end Papers.arxiv_2103_09999
