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

public import Papers.arxiv_2103_09999.MagicStateCost
public import Papers.arxiv_2103_09999.Comparison

/-!
# Toffoli and $\mathrm{CCZ}$ $T$-Count and Magic-State Cost Upper Bounds

Formalization of the first half of Appendix B (``, Proposition
`` and the upper-bound half of ``) of Jiaqing Jiang and Xin Wang,
"Lower bound for the T count via unitary stabilizer nullity", `arXiv:2103.09999v2`:

1. General comparison $w_s(U|\phi\rangle\langle\phi|U^\dagger) \le t(U)$ for every $n$-qubit
   unitary $U$ and stabilizer state $|\phi\rangle$
   (`magicStateCost_matAction_le_tCount_of_isStabilizerState`, `iSup_magicStateCost_le_tCount`).
2. Equivalence $\mathrm{Toffoli} = H^{(2)} \cdot \mathrm{CCZ} \cdot H^{(2)}$ and exact-synthesis
   upper bounds $t(\mathrm{Toffoli}) = t(\mathrm{CCZ}) \le 7$
   (`tCount_toffoliUnitary_eq_tCount_cczUnitary`, `tCount_cczUnitary_le_seven`,
   `tCount_toffoliUnitary_le_seven`).
3. Adaptive $4$-$|T\rangle$ gadget showing $w_s(\mathrm{Toffoli}|\phi\rangle\langle\phi|
   \mathrm{Toffoli}^\dagger) \le 4$ on every $3$-qubit stabilizer state $|\phi\rangle$
   (`magicStateCost_matAction_cczUnitary_le_four`,
   `magicStateCost_matAction_toffoliUnitary_le_four`, `iSup_magicStateCost_toffoliUnitary_le_four`,
   `isGreatest_iSup_magicStateCost_toffoliUnitary`).

## Main declarations

- `Papers.arxiv_2103_09999.magicStateCost_matAction_le_tCount_of_isStabilizerState`,
  `Papers.arxiv_2103_09999.iSup_magicStateCost_le_tCount`: magic-state cost upper bound by
  unitary $T$-count.
- `Papers.arxiv_2103_09999.toffoliUnitary`, `Papers.arxiv_2103_09999.cczUnitary`,
  `Papers.arxiv_2103_09999.tCount_toffoliUnitary_eq_tCount_cczUnitary`,
  `Papers.arxiv_2103_09999.tCount_cczUnitary_le_seven`,
  `Papers.arxiv_2103_09999.tCount_toffoliUnitary_le_seven`: $7$-$T$ synthesis upper bounds.
- `Papers.arxiv_2103_09999.magicStateCost_matAction_cczUnitary_le_four`,
  `Papers.arxiv_2103_09999.magicStateCost_matAction_toffoliUnitary_le_four`,
  `Papers.arxiv_2103_09999.iSup_magicStateCost_toffoliUnitary_le_four`,
  `Papers.arxiv_2103_09999.isGreatest_iSup_magicStateCost_toffoliUnitary`: $4$-$|T\rangle$
  adaptive gadget upper bounds.

## Source correspondence

- `final-version-0202.tex` (`arXiv:2103.09999v2`, Appendix B,
  ``): `` and the upper-bound half of ``.

-/

public section

open scoped ComplexOrder InnerProductSpace Kronecker Matrix MatrixOrder Pointwise
open PaperLib PaperLib.QuantumInformation

namespace Papers.arxiv_2103_09999

section ToffoliAndCCZBridge

/-- For every $n$-qubit unitary $U$ and every $n$-qubit stabilizer state $|\phi\rangle$, the
operational magic-state cost satisfies $w_s(U|\phi\rangle\langle\phi|U^\dagger) \le t(U)$. -/
theorem magicStateCost_matAction_le_tCount_of_isStabilizerState {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) {φ : QubitSpace n} (hφ : IsStabilizerState φ) :
    magicStateCost (ketProj (matAction U.1 φ)) ≤ tCount U := by
  obtain ⟨C, hC, rfl⟩ := hφ
  have hact : matAction U.1 (matAction C.1 (ketZero n)) = matAction (U * C).1 (ketZero n) := by
    change matAction U.1 (matAction C.1 (ketZero n)) = matAction (U.1 * C.1) (ketZero n)
    rw [matAction_mul, LinearMap.comp_apply]
  rw [hact]; exact (magicStateCost_ketProj_matAction_le_tCount (U * C)).trans_eq
    (tCount_mul_right_of_mem_cliffordGroup U hC)

/-- For every $n$-qubit unitary $U$, the supremum of $w_s(U|\phi\rangle\langle\phi|U^\dagger)$
over all $n$-qubit stabilizer states $|\phi\rangle$ is bounded above by $t(U)$. -/
theorem iSup_magicStateCost_le_tCount {n : ℕ} (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    (⨆ φ : {φ : QubitSpace n // IsStabilizerState φ},
      magicStateCost (ketProj (matAction U.1 φ.1))) ≤ tCount U :=
  iSup_le fun φ ↦ magicStateCost_matAction_le_tCount_of_isStabilizerState U φ.2

/-- The $3$-qubit Toffoli ($\mathrm{CCNOT}$) gate bundled as an element of
`Matrix.unitaryGroup (Fin 3 → Bool) ℂ`. -/
@[expose]
noncomputable def toffoliUnitary : Matrix.unitaryGroup (Fin 3 → Bool) ℂ :=
  ⟨toffoliMat, toffoliMat_mem_unitaryGroup⟩

/-- Definitional expansion of `toffoliUnitary`. -/
lemma toffoliUnitary_def : toffoliUnitary = ⟨toffoliMat, toffoliMat_mem_unitaryGroup⟩ := by rfl

/-- The underlying matrix of `toffoliUnitary` is `toffoliMat`. -/
@[simp, grind =]
lemma coe_toffoliUnitary : toffoliUnitary.1 = toffoliMat := by rfl

/-- The $3$-qubit doubly controlled-$Z$ ($\mathrm{CCZ}$) gate bundled as an element of
`Matrix.unitaryGroup (Fin 3 → Bool) ℂ`. -/
@[expose]
noncomputable def cczUnitary : Matrix.unitaryGroup (Fin 3 → Bool) ℂ :=
  ⟨multiCtrlZMat 3, multiCtrlZMat_mem_unitaryGroup 3⟩

/-- Definitional expansion of `cczUnitary`. -/
lemma cczUnitary_def : cczUnitary = ⟨multiCtrlZMat 3, multiCtrlZMat_mem_unitaryGroup 3⟩ := by rfl

/-- The underlying matrix of `cczUnitary` is `multiCtrlZMat 3`. -/
@[simp, grind =]
lemma coe_cczUnitary : cczUnitary.1 = multiCtrlZMat 3 := by rfl

private noncomputable def hadamardTargetUnitary : Matrix.unitaryGroup (Fin 3 → Bool) ℂ :=
  ⟨qubitEmbedMat (2 : Fin 3) hadamardBoolMat,
    qubitEmbedMat_mem_unitaryGroup (2 : Fin 3) hadamardBoolMat_mem_unitaryGroup⟩
private lemma hadamardTargetUnitary_mem_cliffordGroup : hadamardTargetUnitary ∈ cliffordGroup 3 :=
  qubitEmbedMat_hadamardBoolMat_mem_cliffordGroup 3 (2 : Fin 3)
private lemma toffoliUnitary_eq_conj_cczUnitary :
    toffoliUnitary = hadamardTargetUnitary * cczUnitary * hadamardTargetUnitary := by
  apply Subtype.ext; simpa [hadamardTargetUnitary] using toffoliMat_eq_hadamard_mul_multiCtrlZMat

/-- The $3$-qubit Toffoli and $\mathrm{CCZ}$ gates have identical unitary $T$-count:
$t(\mathrm{Toffoli}) = t(\mathrm{CCZ})$. -/
theorem tCount_toffoliUnitary_eq_tCount_cczUnitary : tCount toffoliUnitary = tCount cczUnitary := by
  rw [toffoliUnitary_eq_conj_cczUnitary,
    tCount_mul_right_of_mem_cliffordGroup _ hadamardTargetUnitary_mem_cliffordGroup,
    tCount_mul_left_of_mem_cliffordGroup hadamardTargetUnitary_mem_cliffordGroup]

private lemma magicStateCost_toffoliUnitary_eq_cczUnitary (φ : QubitSpace 3) :
    magicStateCost (ketProj (matAction toffoliUnitary.1 φ)) =
      magicStateCost (ketProj (matAction cczUnitary.1 (matAction hadamardTargetUnitary.1 φ))) := by
  have hact : ketProj (matAction toffoliUnitary.1 φ) = hadamardTargetUnitary.1 *
      ketProj (matAction cczUnitary.1 (matAction hadamardTargetUnitary.1 φ)) *
        hadamardTargetUnitary.1ᴴ := by
    rw [toffoliUnitary_eq_conj_cczUnitary]
    change ketProj (matAction (hadamardTargetUnitary.1 * cczUnitary.1 *
      hadamardTargetUnitary.1) φ) = _
    rw [matAction_mul, matAction_mul, LinearMap.comp_apply, LinearMap.comp_apply, ketProj_matAction]
  rw [hact, magicStateCost_conj_cliffordGroup hadamardTargetUnitary_mem_cliffordGroup]

/-- Diagonal matrix representation of `cczUnitary.1` on computational basis bitstrings. -/
lemma coe_cczUnitary_eq_diagonal : cczUnitary.1 = Matrix.diagonal fun x : Fin 3 → Bool ↦
    if x 0 && x 1 && x 2 then (-1 : ℂ) else 1 := by
  rw [coe_cczUnitary, multiCtrlZMat_def]; congr 1; ext x
  have hall : (0 < 3 ∧ ∀ i : Fin 3, x i = true) ↔ (x 0 && x 1 && x 2) = true := by
    simp only [Nat.ofNat_pos, true_and, Bool.and_eq_true]
    exact ⟨fun h ↦ ⟨⟨h 0, h 1⟩, h 2⟩, fun ⟨⟨h0, h1⟩, h2⟩ i ↦ by fin_cases i <;> assumption⟩
  by_cases h : (x 0 && x 1 && x 2) = true <;> simp only [hall, h, Bool.false_eq_true, ↓reduceIte]

end ToffoliAndCCZBridge

section SevenTSynthesisUpperBound

private noncomputable def eighthRootPhase : ℂ := Complex.exp (Complex.I * Real.pi / 4)
private lemma eighthRootPhase_ne_zero : eighthRootPhase ≠ 0 := Complex.exp_ne_zero _
private lemma eighthRootPhase_inv : eighthRootPhase⁻¹ = Complex.exp (-Complex.I * Real.pi / 4) := by
  rw [eighthRootPhase, ← Complex.exp_neg]; exact congrArg Complex.exp (by ring)
private lemma eighthRootPhase_sq : eighthRootPhase ^ 2 = Complex.I := by
  simpa [eighthRootPhase, Matrix.mul_apply, Fintype.sum_bool, sq] using
    congrFun₂ tGateMat_mul_self true true
private lemma eighthRootPhase_zpow_two : eighthRootPhase ^ (2 : ℤ) = Complex.I := eighthRootPhase_sq
private lemma eighthRootPhase_zpow_neg_two : eighthRootPhase ^ (-2 : ℤ) = -Complex.I := by
  rw [zpow_neg, eighthRootPhase_zpow_two, Complex.inv_I]
private lemma eighthRootPhase_zpow_four : eighthRootPhase ^ (4 : ℤ) = -1 := by
  change eighthRootPhase ^ (4 : ℕ) = -1
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, eighthRootPhase_sq, Complex.I_sq]
private def boolToInt01 (b : Bool) : ℤ := if b then 1 else 0
private lemma qubitEmbedMat_diagonal {n : ℕ} (j : Fin n) (d : Bool → ℂ) :
    qubitEmbedMat j (Matrix.diagonal d) = Matrix.diagonal fun x ↦ d (x j) := by
  ext x y; rw [qubitEmbedMat_apply, Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · by_cases ho : ∀ k, k ≠ j → x k = y k
    · simp [eq_true ho, hxy, show x j ≠ y j from fun hj ↦ hxy (funext fun k ↦
        if hk : k = j then hk ▸ hj else ho k hk)]
    · simp [eq_false ho, hxy]
private lemma cnotMat_conj_diagonal {n : ℕ} (ctrl tgt : Fin n) (hct : ctrl ≠ tgt)
    (f : (Fin n → Bool) → ℂ) : cnotMat ctrl tgt hct * Matrix.diagonal f * cnotMat ctrl tgt hct =
      Matrix.diagonal fun x ↦ f (if x ctrl then bitFlip tgt x else x) := by
  let g (x : Fin n → Bool) := if x ctrl then bitFlip tgt x else x
  have hg_inv : Function.Involutive g := fun y ↦ by
    by_cases hc : y ctrl
    · simp [g, hc, show bitFlip tgt y ctrl = true by rw [bitFlip_ne y hct, hc]]
    · simp [g, hc]
  ext x y; rw [Matrix.mul_apply, Finset.sum_eq_single (g y)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (g x)]
    · have h1 : cnotMat ctrl tgt hct x (g x) = 1 := by
        rw [cnotMat_apply]; exact ite_eq_left (hg_inv x).symm
      have h2 : cnotMat ctrl tgt hct (g y) y = 1 := by simp [cnotMat_apply, g]
      rw [h1, h2, one_mul, mul_one, Matrix.diagonal_apply, Matrix.diagonal_apply]
      by_cases hxy : x = y
      · subst hxy; simp [g]
      · simp [hxy, mt hg_inv.injective.eq_iff.mp hxy]
    · intro z _ hz
      rw [cnotMat_apply, ite_eq_right (fun h : x = g z ↦ hz (by rw [h, hg_inv z])), zero_mul]
    · exact fun hm ↦ absurd (Finset.mem_univ _) hm
  · intro z _ hz; rw [cnotMat_apply, ite_eq_right hz, mul_zero]
  · exact fun hm ↦ absurd (Finset.mem_univ _) hm
private lemma cnot_target_eval {n : ℕ} {ctrl tgt : Fin n} (x : Fin n → Bool) :
    (if x ctrl then bitFlip tgt x else x) tgt = bne (x ctrl) (x tgt) := by
  cases x ctrl <;> cases ht : x tgt <;> simp [ht]
private lemma coe_tGateUnitary_eq_zpow {n : ℕ} (j : Fin n) : (tGateUnitary j).1 =
    Matrix.diagonal fun x : Fin n → Bool ↦ eighthRootPhase ^ boolToInt01 (x j) := by
  rw [coe_tGateUnitary, tGateMat_def, qubitEmbedMat_diagonal]; congr 1; ext x
  cases x j <;> simp [boolToInt01, eighthRootPhase]
private lemma exists_single_phase_unitary {n : ℕ} (j : Fin n) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    ∃ U : Matrix.unitaryGroup (Fin n → Bool) ℂ, tCount U ≤ 1 ∧
      U.1 = Matrix.diagonal fun x ↦ eighthRootPhase ^ (s * boolToInt01 (x j)) := by
  rcases hs with rfl | rfl
  · exact ⟨tGateUnitary j, (tCount_qubitEmbedMat_tGateMat j).le,
      by simpa using coe_tGateUnitary_eq_zpow j⟩
  · refine ⟨(tGateUnitary j)⁻¹, by rw [tCount_inv, tCount_qubitEmbedMat_tGateMat], ?_⟩
    change star (tGateUnitary j).1 = _
    rw [Matrix.star_eq_conjTranspose, coe_tGateUnitary, ← qubitEmbedMat_conjTranspose,
      tGateAdjointMat_eq_diagonal, qubitEmbedMat_diagonal]
    congr 1; ext x; cases x j <;> simp [boolToInt01, eighthRootPhase_inv]
private lemma exists_parity_phase_unitary {n : ℕ} (p q : (Fin n → Bool) → Bool) (s : ℤ)
    (h : ∃ U : Matrix.unitaryGroup (Fin n → Bool) ℂ,
      tCount U ≤ 1 ∧ U.1 = Matrix.diagonal fun x ↦ eighthRootPhase ^ (s * boolToInt01 (p x)))
    (ctrl tgt : Fin n) (hct : ctrl ≠ tgt)
    (hp : ∀ x : Fin n → Bool, p (if x ctrl then bitFlip tgt x else x) = q x) :
    ∃ V : Matrix.unitaryGroup (Fin n → Bool) ℂ,
      tCount V ≤ 1 ∧ V.1 = Matrix.diagonal fun x ↦ eighthRootPhase ^ (s * boolToInt01 (q x)) := by
  obtain ⟨U, hU_tc, hU_mat⟩ := h
  let cx : Matrix.unitaryGroup (Fin n → Bool) ℂ :=
    ⟨cnotMat ctrl tgt hct, cnotMat_mem_unitaryGroup ctrl tgt hct⟩
  have hcx : cx ∈ cliffordGroup n := cnotMat_mem_cliffordGroup ctrl tgt hct
  refine ⟨cx * U * cx, ?_, ?_⟩
  · rwa [tCount_mul_right_of_mem_cliffordGroup _ hcx, tCount_mul_left_of_mem_cliffordGroup hcx]
  · change cnotMat ctrl tgt hct * U.1 * cnotMat ctrl tgt hct = _
    rw [hU_mat, cnotMat_conj_diagonal]; congr 1; ext x; rw [hp x]
private lemma exists_xor2_phase_unitary {n : ℕ} (i j : Fin n) (hij : i ≠ j) {s : ℤ}
    (hs : s = 1 ∨ s = -1) : ∃ U : Matrix.unitaryGroup (Fin n → Bool) ℂ, tCount U ≤ 1 ∧
      U.1 = Matrix.diagonal fun x ↦ eighthRootPhase ^ (s * boolToInt01 (bne (x i) (x j))) :=
  exists_parity_phase_unitary (fun x ↦ x j) (fun x ↦ bne (x i) (x j)) s
    (exists_single_phase_unitary j hs) i j hij fun x ↦ cnot_target_eval x
private lemma seven_t_phase_poly_bool (b0 b1 b2 : Bool) :
    boolToInt01 b0 + boolToInt01 b1 + boolToInt01 b2 - boolToInt01 (bne b0 b1) -
      boolToInt01 (bne b0 b2) - boolToInt01 (bne b1 b2) + boolToInt01 (bne (bne b0 b1) b2) =
      if b0 && b1 && b2 then 4 else 0 := by cases b0 <;> cases b1 <;> cases b2 <;> decide
private lemma tCount_mul_le_add {n : ℕ} {U V : Matrix.unitaryGroup (Fin n → Bool) ℂ}
    {a b : WithTop ℕ} (hU : tCount U ≤ a) (hV : tCount V ≤ b) : tCount (U * V) ≤ a + b :=
  (tCount_mul_le U V).trans (add_le_add hU hV)

/-- The $3$-qubit $\mathrm{CCZ}$ gate has unitary $T$-count at most $7$: $t(\mathrm{CCZ}) \le 7$. -/
theorem tCount_cczUnitary_le_seven : tCount cczUnitary ≤ 7 := by
  obtain ⟨u0, htc0, hm0⟩ := exists_single_phase_unitary (0 : Fin 3) (Or.inl rfl)
  obtain ⟨u1, htc1, hm1⟩ := exists_single_phase_unitary (1 : Fin 3) (Or.inl rfl)
  obtain ⟨u2, htc2, hm2⟩ := exists_single_phase_unitary (2 : Fin 3) (Or.inl rfl)
  obtain ⟨u01, htc01, hm01⟩ := exists_xor2_phase_unitary (0 : Fin 3) 1 (by decide) (Or.inr rfl)
  obtain ⟨u02, htc02, hm02⟩ := exists_xor2_phase_unitary (0 : Fin 3) 2 (by decide) (Or.inr rfl)
  obtain ⟨u12, htc12, hm12⟩ := exists_xor2_phase_unitary (1 : Fin 3) 2 (by decide) (Or.inr rfl)
  obtain ⟨u12p, htc12p, hm12p⟩ := exists_xor2_phase_unitary (1 : Fin 3) 2 (by decide) (Or.inl rfl)
  obtain ⟨u012, htc012, hm012⟩ := exists_parity_phase_unitary
    (fun x ↦ bne (x 1) (x 2)) (fun x ↦ bne (bne (x 0) (x 1)) (x 2)) 1 ⟨u12p, htc12p, hm12p⟩
    0 1 (by decide) fun x ↦ by
      have h2 : (if x 0 then bitFlip 1 x else x) 2 = x 2 := by
        by_cases hx0 : x 0 <;> simp [hx0, bitFlip_ne x (by decide : (2 : Fin 3) ≠ 1)]
      rw [cnot_target_eval x, h2]
  have hprod : cczUnitary = u0 * u1 * u2 * u01 * u02 * u12 * u012 := by
    apply Subtype.ext; change cczUnitary.1 = u0.1 * u1.1 * u2.1 * u01.1 * u02.1 * u12.1 * u012.1
    rw [coe_cczUnitary_eq_diagonal, hm0, hm1, hm2, hm01, hm02, hm12, hm012]
    simp only [Matrix.diagonal_mul_diagonal]; congr 1; ext x
    simp only [← zpow_add₀ eighthRootPhase_ne_zero]
    have hexp : (1 : ℤ) * boolToInt01 (x 0) + 1 * boolToInt01 (x 1) + 1 * boolToInt01 (x 2) +
          -1 * boolToInt01 (bne (x 0) (x 1)) + -1 * boolToInt01 (bne (x 0) (x 2)) +
          -1 * boolToInt01 (bne (x 1) (x 2)) + 1 * boolToInt01 (bne (bne (x 0) (x 1)) (x 2)) =
        if x 0 && x 1 && x 2 then 4 else 0 := by
      rw [← seven_t_phase_poly_bool (x 0) (x 1) (x 2)]; ring
    rw [hexp]; by_cases h1 : (x 0 && x 1 && x 2) = true
    · rw [ite_eq_left h1, ite_eq_left h1, eighthRootPhase_zpow_four]
    · rw [ite_eq_right h1, ite_eq_right h1, zpow_zero]
  rw [hprod]; exact (tCount_mul_le_add (tCount_mul_le_add (tCount_mul_le_add
    (tCount_mul_le_add (tCount_mul_le_add (tCount_mul_le_add htc0 htc1) htc2) htc01)
    htc02) htc12) htc012).trans (by decide)

/-- The $3$-qubit Toffoli gate has unitary $T$-count at most $7$: $t(\mathrm{Toffoli}) \le 7$. -/
theorem tCount_toffoliUnitary_le_seven : tCount toffoliUnitary ≤ 7 := by
  rw [tCount_toffoliUnitary_eq_tCount_cczUnitary]; exact tCount_cczUnitary_le_seven

end SevenTSynthesisUpperBound

section FourMagicStateAdaptiveGadget

private lemma relToffoli_phase_poly_bool (b0 b1 b3 : Bool) :
    -boolToInt01 (bne b0 b3) + boolToInt01 (bne b0 (bne b1 b3)) -
      boolToInt01 (bne b1 b3) + boolToInt01 b3 =
      if b0 && b1 then (if b3 then 2 else -2) else 0 := by
  cases b0 <;> cases b1 <;> cases b3 <;> decide
private lemma inv_sqrt2_mul_self :
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (1 : ℂ) / 2 := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
private lemma matAction_diagonal_apply {N : ℕ} (d : (Fin N → Bool) → ℂ) (Φ : QubitSpace N)
    (u : Fin N → Bool) : (matAction (Matrix.diagonal d) Φ).ofLp u = d u * Φ.ofLp u := by
  rw [matAction_apply, Finset.sum_eq_single u]
  · simp
  · intro y _ hy; rw [Matrix.diagonal_apply_ne _ hy.symm, zero_mul]
  · exact fun hm ↦ absurd (Finset.mem_univ _) hm
private lemma matAction_qubitEmbedMat_hadamard_apply {N : ℕ} (i : Fin N) (Φ : QubitSpace N)
    (u : Fin N → Bool) : (matAction (qubitEmbedMat i hadamardBoolMat) Φ).ofLp u =
      ∑ b : Bool, hadamardBoolMat (u i) b * Φ.ofLp (Function.update u i b) := by
  rw [matAction_apply, ← Finset.sum_subset
    (s₁ := Finset.univ.image fun b : Bool ↦ Function.update u i b) (Finset.subset_univ _)]
  · rw [Finset.sum_image (fun b₁ _ b₂ _ hb ↦ by simpa using congrFun hb i)]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp [qubitEmbedMat_apply, eq_true fun k hk ↦ (Function.update_of_ne hk b u).symm]
  · intro y _ hy
    simp [qubitEmbedMat_apply, eq_false fun ho : ∀ k, k ≠ i → u k = y k ↦ hy (Finset.mem_image.mpr
      ⟨y i, Finset.mem_univ _, funext fun k ↦
        if hk : k = i then by subst hk; simp else by simp [hk, ho k hk]⟩)]
private lemma exists_four_t_relative_ccz_unitary :
    ∃ G4 : Matrix.unitaryGroup (Fin 4 → Bool) ℂ, tCount G4 ≤ 4 ∧ ∀ (φ : QubitSpace 3)
      (z : Fin 4 → Bool), (matAction G4.1 (tensorKet φ (ketZero 1))).ofLp z =
        if z 3 = (z 0 && z 1) then (if z 0 && z 1 && z 2 then (-1 : ℂ) else 1) *
          φ.ofLp (fun i : Fin 3 ↦ z (Fin.castAdd 1 i)) else 0 := by
  obtain ⟨f1, htc1, hm1⟩ := exists_xor2_phase_unitary (0 : Fin 4) 3 (by decide) (Or.inr rfl)
  obtain ⟨f2a, htc2a, hm2a⟩ := exists_xor2_phase_unitary (1 : Fin 4) 3 (by decide) (Or.inl rfl)
  obtain ⟨f2, htc2, hm2⟩ := exists_parity_phase_unitary
    (fun z : Fin 4 → Bool ↦ bne (z 1) (z 3)) (fun z ↦ bne (z 0) (bne (z 1) (z 3))) 1
    ⟨f2a, htc2a, hm2a⟩ 0 3 (by decide) fun z ↦ by
      have h1 : (if z 0 then bitFlip 3 z else z) 1 = z 1 := by
        by_cases hz0 : z 0 <;> simp [hz0, bitFlip_ne z (by decide : (1 : Fin 4) ≠ 3)]
      rw [cnot_target_eval z, h1]; cases z 0 <;> cases z 1 <;> cases z 3 <;> rfl
  obtain ⟨f3, htc3, hm3⟩ := exists_xor2_phase_unitary (1 : Fin 4) 3 (by decide) (Or.inr rfl)
  obtain ⟨f4, htc4, hm4⟩ := exists_single_phase_unitary (3 : Fin 4) (Or.inl rfl)
  let m4 := f1 * f2 * f3 * f4
  have hm4_tc : tCount m4 ≤ 4 := (tCount_mul_le_add (tCount_mul_le_add
    (tCount_mul_le_add htc1 htc2) htc3) htc4).trans (by decide)
  have hm4_diag : m4.1 = Matrix.diagonal fun z : Fin 4 → Bool ↦
      if z 0 && z 1 then (-Complex.I) * (if z 3 then -1 else 1) else 1 := by
    change f1.1 * f2.1 * f3.1 * f4.1 = _; rw [hm1, hm2, hm3, hm4]
    simp only [Matrix.diagonal_mul_diagonal]; congr 1; ext z
    simp only [← zpow_add₀ eighthRootPhase_ne_zero]
    have hexp : (-1 : ℤ) * boolToInt01 (bne (z 0) (z 3)) +
        1 * boolToInt01 (bne (z 0) (bne (z 1) (z 3))) + -1 * boolToInt01 (bne (z 1) (z 3)) +
        1 * boolToInt01 (z 3) = if z 0 && z 1 then (if z 3 then 2 else -2) else 0 := by
      rw [← relToffoli_phase_poly_bool (z 0) (z 1) (z 3)]; ring
    rw [hexp]; by_cases h01 : z 0 && z 1
    · cases z 3
      · simp only [h01, ↓reduceIte, Bool.false_eq_true, eighthRootPhase_zpow_neg_two, mul_one]
      · simp only [h01, ↓reduceIte, eighthRootPhase_zpow_two, mul_neg, mul_one, neg_neg]
    · simp [h01]
  let h3 : Matrix.unitaryGroup (Fin 4 → Bool) ℂ := ⟨qubitEmbedMat 3 hadamardBoolMat,
    qubitEmbedMat_mem_unitaryGroup 3 hadamardBoolMat_mem_unitaryGroup⟩
  let s3 : Matrix.unitaryGroup (Fin 4 → Bool) ℂ := ⟨qubitEmbedMat 3 phaseSMat,
    qubitEmbedMat_mem_unitaryGroup 3 phaseSMat_mem_unitaryGroup⟩
  let cz23 : Matrix.unitaryGroup (Fin 4 → Bool) ℂ :=
    ⟨czMat 2 3 (by decide), czMat_mem_unitaryGroup 2 3 (by decide)⟩
  have hh3 : h3 ∈ cliffordGroup 4 := qubitEmbedMat_hadamardBoolMat_mem_cliffordGroup 4 3
  have hs3cz : s3 * cz23 ∈ cliffordGroup 4 := (cliffordGroup 4).mul_mem
    (qubitEmbedMat_phaseSMat_mem_cliffordGroup 4 3) (czMat_mem_cliffordGroup 2 3 (by decide))
  refine ⟨s3 * cz23 * (h3 * m4 * h3), ?_, fun φ z ↦ ?_⟩
  · rw [tCount_mul_left_of_mem_cliffordGroup hs3cz, tCount_mul_right_of_mem_cliffordGroup _ hh3,
      tCount_mul_left_of_mem_cliffordGroup hh3]; exact hm4_tc
  · have hξ₀ (u : Fin 4 → Bool) : (tensorKet φ (ketZero 1)).ofLp u =
        if u 3 = false then φ.ofLp (fun i ↦ u (Fin.castAdd 1 i)) else 0 := by
      rw [tensorKet_apply, ketZero_apply]; by_cases hu3 : u 3 = false
      · rw [ite_eq_left (funext fun j ↦ by rw [Fin.fin_one_eq_zero j]; exact hu3),
          ite_eq_left hu3, mul_one]
      · rw [ite_eq_right (fun hf ↦ hu3 (congrFun hf 0)), ite_eq_right hu3, mul_zero]
    have hsub (u : Fin 4 → Bool) (b : Bool) :
        (fun i : Fin 3 ↦ Function.update u 3 b (Fin.castAdd 1 i)) = fun i ↦ u (Fin.castAdd 1 i) :=
      funext fun i ↦ Function.update_of_ne
        (fun h ↦ by have hv := congrArg Fin.val h; simp at hv; omega) b u
    have h1 (u : Fin 4 → Bool) : (matAction h3.1 (tensorKet φ (ketZero 1))).ofLp u =
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * φ.ofLp (fun i ↦ u (Fin.castAdd 1 i)) := by
      change (matAction (qubitEmbedMat 3 hadamardBoolMat) _).ofLp u = _
      rw [matAction_qubitEmbedMat_hadamard_apply, Fintype.sum_bool, hξ₀, hξ₀]
      cases u 3 <;> simp [hadamardBoolMat_apply, hsub]
    have h2 : (matAction h3.1 (matAction m4.1 (matAction h3.1 (tensorKet φ (ketZero 1))))).ofLp z =
        if z 3 = (z 0 && z 1) then
          (if z 0 && z 1 then -Complex.I else 1) * φ.ofLp (fun i ↦ z (Fin.castAdd 1 i)) else 0 := by
      change (matAction (qubitEmbedMat 3 hadamardBoolMat) _).ofLp z = _
      rw [matAction_qubitEmbedMat_hadamard_apply, Fintype.sum_bool]
      simp_rw [hm4_diag, matAction_diagonal_apply, h1]
      simp only [Function.update_self, hsub, hadamardBoolMat_apply,
        show ∀ b, Function.update z 3 b 0 = z 0 from fun b ↦ Function.update_of_ne (by decide) b z,
        show ∀ b, Function.update z 3 b 1 = z 1 from fun b ↦ Function.update_of_ne (by decide) b z]
      cases (z 0 && z 1) <;> cases z 3 <;>
        simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, false_and, true_and]
      · linear_combination 2 * φ.ofLp (fun i ↦ z (Fin.castAdd 1 i)) * inv_sqrt2_mul_self
      · ring
      · ring
      · linear_combination
          -2 * Complex.I * φ.ofLp (fun i ↦ z (Fin.castAdd 1 i)) * inv_sqrt2_mul_self
    have hs3cz_d : s3.1 * cz23.1 = Matrix.diagonal fun u : Fin 4 → Bool ↦
        (if u 3 then Complex.I else 1) * (if u 2 && u 3 then -1 else 1) := by
      change qubitEmbedMat 3 phaseSMat * czMat 2 3 (by decide) = _
      rw [phaseSMat_def, qubitEmbedMat_diagonal, czMat_def, Matrix.diagonal_mul_diagonal]
    change (matAction ((s3.1 * cz23.1) * (h3.1 * m4.1 * h3.1)) _).ofLp z = _
    rw [Matrix.mul_assoc h3.1 m4.1 h3.1, matAction_mul, LinearMap.comp_apply, hs3cz_d,
      matAction_diagonal_apply, matAction_mul, LinearMap.comp_apply, matAction_mul,
      LinearMap.comp_apply, h2]
    cases z 0 <;> cases z 1 <;> cases z 2 <;> cases z 3 <;> simp [← mul_assoc]
private lemma ketZero_four_eq_tensorKet : ketZero 4 = tensorKet (ketZero 3) (ketZero 1) := by
  rw [ketZero_def, ketZero_def, ketZero_def, tensorKet_ket]; congr 1; ext i; fin_cases i <;> rfl
private lemma pauliZSingle_diag {N : ℕ} (i : Fin N) :
    pauliStringMat (Function.update (0 : Fin N → Fin 4) i 3) =
      Matrix.diagonal fun v : Fin N → Bool ↦ if v i then (-1 : ℂ) else 1 := by
  have h3 : pauliSingleMat 3 = Matrix.diagonal fun b : Bool ↦ if b then (-1 : ℂ) else 1 := by
    ext a b; cases a <;> cases b <;> simp
  rw [pauliStringMat_single, h3, qubitEmbedMat_diagonal]
private lemma pauliPlusProj_Z_act_apply {N : ℕ} (i : Fin N) (Φ : QubitSpace N) (u : Fin N → Bool) :
    (matAction (pauliPlusProj (pauliStringMat (Function.update (0 : Fin N → Fin 4) i 3))) Φ).ofLp
        u = if u i = false then Φ.ofLp u else 0 := by
  have hd : pauliPlusProj (pauliStringMat (Function.update (0 : Fin N → Fin 4) i 3)) =
      Matrix.diagonal fun v : Fin N → Bool ↦ if v i = false then (1 : ℂ) else 0 := by
    rw [pauliZSingle_diag, pauliPlusProj_def]; ext a b; by_cases hab : a = b
    · subst hab; cases hai : a i <;> simp [hai]; norm_num
    · simp [Matrix.one_apply_ne hab, Matrix.diagonal_apply_ne _ hab]
  rw [hd, matAction_diagonal_apply]; cases u i <;> simp
private lemma pauliMinusProj_Z_act_apply {N : ℕ} (i : Fin N) (Φ : QubitSpace N) (u : Fin N → Bool) :
    (matAction (pauliMinusProj (pauliStringMat (Function.update (0 : Fin N → Fin 4) i 3))) Φ).ofLp
        u = if u i = true then Φ.ofLp u else 0 := by
  have hd : pauliMinusProj (pauliStringMat (Function.update (0 : Fin N → Fin 4) i 3)) =
      Matrix.diagonal fun v : Fin N → Bool ↦ if v i = true then (1 : ℂ) else 0 := by
    rw [pauliZSingle_diag, pauliMinusProj_def]; ext a b; by_cases hab : a = b
    · subst hab; cases hai : a i <;> simp [hai]; norm_num
    · simp [Matrix.one_apply_ne hab, Matrix.diagonal_apply_ne _ hab]
  rw [hd, matAction_diagonal_apply]; cases u i <;> simp
private lemma ketProj_smul_inv_sqrt2 {N : ℕ} (Φ : QubitSpace N) :
    ketProj (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • Φ) = ((1 : ℂ) / 2) • ketProj Φ := by
  ext x y; simp only [ketProj_apply, PiLp.smul_apply, smul_eq_mul, map_mul, Matrix.smul_apply]
  rw [map_inv₀, Complex.conj_ofReal, show ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * Φ.ofLp x *
      (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (starRingEnd ℂ) (Φ.ofLp y)) =
    (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
      (Φ.ofLp x * (starRingEnd ℂ) (Φ.ofLp y)) by ring, inv_sqrt2_mul_self]

/-- For every $3$-qubit stabilizer state $|\phi\rangle$, the operational magic-state cost of
$\mathrm{CCZ}|\phi\rangle$ is at most $4$:
$w_s(\mathrm{CCZ}|\phi\rangle\langle\phi|\mathrm{CCZ}^\dagger) \le 4$. -/
theorem magicStateCost_matAction_cczUnitary_le_four {φ : QubitSpace 3}
    (hφ : IsStabilizerState φ) : magicStateCost (ketProj (matAction cczUnitary.1 φ)) ≤ 4 := by
  obtain ⟨c3, hc3, rfl⟩ := hφ; set φ₀ : QubitSpace 3 := matAction c3.1 (ketZero 3)
  set φTgt : QubitSpace 3 := matAction cczUnitary.1 φ₀
  obtain ⟨g4, hg4_tc, hg4_act⟩ := exists_four_t_relative_ccz_unitary
  let cLift : Matrix.unitaryGroup (Fin 4 → Bool) ℂ :=
    ⟨tensorMat c3.1 (1 : Matrix (Fin 1 → Bool) _ ℂ),
      tensorMat_mem_unitaryGroup c3.2 (Submonoid.one_mem _)⟩
  have hcLift : cLift ∈ cliffordGroup 4 := tensorMat_mem_cliffordGroup
    (V := (1 : Matrix.unitaryGroup (Fin 1 → Bool) ℂ)) hc3 (Subgroup.one_mem (cliffordGroup 1))
  let v4 := g4 * cLift
  have hv4_tc : tCount v4 ≤ 4 := by rwa [tCount_mul_right_of_mem_cliffordGroup g4 hcLift]
  cases hk : tCount v4 with
  | top => rw [hk] at hv4_tc; exact absurd hv4_tc (by simp)
  | coe k =>
    rw [hk] at hv4_tc; have hk_le : k ≤ 4 := WithTop.coe_le_coe.mp hv4_tc
    obtain ⟨pInj, hpInj⟩ := exists_tGate_injection_program v4 k hk
    let ψ4 : QubitSpace 4 := matAction v4.1 (ketZero 4)
    have hψ4_apply (z : Fin 4 → Bool) : ψ4.ofLp z =
        if z 3 = (z 0 && z 1) then φTgt.ofLp (fun i : Fin 3 ↦ z (Fin.castAdd 1 i)) else 0 := by
      have hψ4_eq : ψ4 = matAction g4.1 (tensorKet φ₀ (ketZero 1)) := by
        change matAction (g4.1 * tensorMat c3.1 (1 : Matrix (Fin 1 → Bool) _ ℂ)) (ketZero 4) = _
        rw [ketZero_four_eq_tensorKet, matAction_mul, LinearMap.comp_apply,
          matAction_tensorMat_tensorKet, matAction_one, LinearMap.id_apply]
      rw [hψ4_eq, hg4_act φ₀ z]; dsimp only [φTgt]
      rw [coe_cczUnitary_eq_diagonal, matAction_diagonal_apply]; rfl
    let w0 : Fin (4 + k) := Fin.castAdd k 0; let w1 : Fin (4 + k) := Fin.castAdd k 1
    let w3 : Fin (4 + k) := Fin.castAdd k 3
    let sub3 (u : Fin (4 + k) → Bool) (i : Fin 3) : Bool := u (Fin.castAdd k (Fin.castAdd 1 i))
    have hw01 : w0 ≠ w1 := fun h ↦ by have hv := congrArg Fin.val h; simp [w0, w1] at hv
    have hw03 : w0 ≠ w3 := fun h ↦ by have hv := congrArg Fin.val h; simp [w0, w3] at hv
    have hw13 : w1 ≠ w3 := fun h ↦ by have hv := congrArg Fin.val h; simp [w1, w3] at hv
    let hw3Gate : cliffordGroup (4 + k) := ⟨⟨qubitEmbedMat w3 hadamardBoolMat,
        qubitEmbedMat_mem_unitaryGroup w3 hadamardBoolMat_mem_unitaryGroup⟩,
      qubitEmbedMat_hadamardBoolMat_mem_cliffordGroup (4 + k) w3⟩
    let zw3 : pauliGroup (4 + k) :=
      ⟨pauliStringUnitary (Function.update (0 : Fin (4 + k) → Fin 4) w3 3),
        pauliStringUnitary_mem_pauliGroup _⟩
    have hZ_herm : zw3.1.1.IsHermitian := pauliStringMat_isHermitian _
    let cz01 : cliffordGroup (4 + k) :=
      ⟨⟨czMat w0 w1 hw01, czMat_mem_unitaryGroup w0 w1 hw01⟩, czMat_mem_cliffordGroup w0 w1 hw01⟩
    let pUncomp : AdaptiveStabilizerProgram (4 + k) :=
      .cliff hw3Gate (.meas zw3 hZ_herm .halt (.cliff cz01 .halt))
    let Φ₀ : QubitSpace (4 + k) := tensorKet ψ4 (ketZero k)
    let Φ_out (b : Bool) : QubitSpace (4 + k) := WithLp.toLp 2 fun u ↦
      if u w3 = b ∧ (∀ q : Fin k, u (Fin.natAdd 4 q) = false) then φTgt.ofLp (sub3 u) else 0
    have hHw3_act (u : Fin (4 + k) → Bool) : (matAction hw3Gate.1.1 Φ₀).ofLp u =
        hadamardBoolMat (u w3) (u w0 && u w1) *
          if ∀ q : Fin k, u (Fin.natAdd 4 q) = false then φTgt.ofLp (sub3 u) else 0 := by
      change (matAction (qubitEmbedMat w3 hadamardBoolMat) Φ₀).ofLp u = _
      rw [matAction_qubitEmbedMat_hadamard_apply]
      have hterm (b : Bool) : Φ₀.ofLp (Function.update u w3 b) = if b = (u w0 && u w1) then
          if ∀ q : Fin k, u (Fin.natAdd 4 q) = false then φTgt.ofLp (sub3 u) else 0 else 0 := by
        rw [tensorKet_apply, hψ4_apply, Function.update_self w3 b u,
          Function.update_of_ne hw03 b u, Function.update_of_ne hw13 b u,
          show (fun i : Fin 3 ↦ Function.update u w3 b (Fin.castAdd k (Fin.castAdd 1 i))) = sub3 u
            from funext fun i ↦ Function.update_of_ne
              (fun h ↦ by have hv := congrArg Fin.val h; simp [w3] at hv; omega) b u,
          show (fun q : Fin k ↦ Function.update u w3 b (Fin.natAdd 4 q)) =
            fun q : Fin k ↦ u (Fin.natAdd 4 q) from funext fun q ↦
              Function.update_of_ne (fin_castAdd_ne_natAdd 3 q).symm b u, ketZero_apply]
        by_cases hq : ∀ q : Fin k, u (Fin.natAdd 4 q) = false
        · simp [hq]
        · simp [hq, show (fun q : Fin k ↦ u (Fin.natAdd 4 q)) ≠ fun _ ↦ false from
            fun h ↦ hq fun q ↦ congrFun h q]
      simp_rw [hterm]; rw [Finset.sum_eq_single (u w0 && u w1)]
      · simp
      · intro b _ hb; simp [hb]
      · exact fun hm ↦ absurd (Finset.mem_univ _) hm
    have hZ_coe : zw3.1.1 = pauliStringMat (Function.update (0 : Fin (4 + k) → Fin 4) w3 3) := rfl
    have hK_plus : matAction (pauliPlusProj zw3.1.1 * hw3Gate.1.1) Φ₀ =
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • Φ_out false := by
      rw [matAction_mul, LinearMap.comp_apply]; ext u
      rw [hZ_coe, pauliPlusProj_Z_act_apply w3, hHw3_act, PiLp.smul_apply, smul_eq_mul]
      dsimp only [Φ_out]; by_cases hu3 : u w3 = false
      · simp only [hu3, ↓reduceIte, hadamardBoolMat_apply, Bool.false_eq_true, false_and]
        by_cases hq : ∀ q : Fin k, u (Fin.natAdd 4 q) = false <;> simp [hq]
      · simp [hu3]
    have hK_minus : matAction (cz01.1.1 * pauliMinusProj zw3.1.1 * hw3Gate.1.1) Φ₀ =
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • Φ_out true := by
      rw [matAction_mul, matAction_mul, LinearMap.comp_apply, LinearMap.comp_apply]; ext u
      have hcz_act (Ξ : QubitSpace (4 + k)) : (matAction cz01.1.1 Ξ).ofLp u =
          (if u w0 && u w1 then (-1 : ℂ) else 1) * Ξ.ofLp u := by
        change (matAction (czMat w0 w1 hw01) Ξ).ofLp u = _; rw [czMat_def, matAction_diagonal_apply]
      rw [hcz_act, hZ_coe, pauliMinusProj_Z_act_apply w3, hHw3_act, PiLp.smul_apply, smul_eq_mul]
      dsimp only [Φ_out]; by_cases hu3 : u w3 = true
      · simp only [hu3, ↓reduceIte, hadamardBoolMat_apply, true_and]
        by_cases hq : ∀ q : Fin k, u (Fin.natAdd 4 q) = false <;> cases u w0 && u w1 <;> simp [hq]
      · simp [hu3]
    have hpUncomp : programSemantics pUncomp (ketProj Φ₀) =
        ((1 : ℂ) / 2) • ketProj (Φ_out false) + ((1 : ℂ) / 2) • ketProj (Φ_out true) := by
      simp only [pUncomp, programSemantics_cliff, programSemantics_meas, programSemantics_halt]
      rw [← ketProj_smul_inv_sqrt2, ← ketProj_smul_inv_sqrt2, ← hK_plus, ← hK_minus,
        ketProj_matAction, ketProj_matAction]
      simp only [Matrix.conjTranspose_mul, pauliPlusProj_conjTranspose hZ_herm,
        pauliMinusProj_conjTranspose hZ_herm, Matrix.mul_assoc]
    have hN : 4 + k = 3 + (1 + k) := by omega
    have hout : stabilizerProgramOut hN (pInj.seq pUncomp) = ketProj φTgt := by
      rw [stabilizerProgramOut_def, programSemantics_seq, LinearMap.comp_apply, hpInj,
        ← ketProj_tensorKet, hpUncomp]; ext x y; rw [partialTraceRight_apply]
      let z0 : Fin (1 + k) → Bool := fun _ ↦ false
      have heval (b : Bool) (x' : Fin 3 → Bool) (z : Fin (1 + k) → Bool) :
          (Φ_out b).ofLp (Fin.append x' z ∘ Fin.cast hN) =
            if z = Function.update z0 0 b then φTgt.ofLp x' else 0 := by
        dsimp only [Φ_out, sub3, Function.comp_apply]
        have hz0 : Fin.append x' z (Fin.cast hN w3) = z 0 := by
          rw [show Fin.cast hN w3 = Fin.natAdd 3 (0 : Fin (1 + k)) from Fin.ext rfl,
            Fin.append_right]
        have hdata : (fun i : Fin 3 ↦ Fin.append x' z
            (Fin.cast hN (Fin.castAdd k (Fin.castAdd 1 i)))) = x' := funext fun i ↦ by
          rw [show Fin.cast hN (Fin.castAdd k (Fin.castAdd 1 i)) = Fin.castAdd (1 + k) i from
            Fin.ext rfl, Fin.append_left]
        have hq_eq (q : Fin k) : Fin.append x' z (Fin.cast hN (Fin.natAdd 4 q)) =
            z (Fin.natAdd 1 q) := by
          rw [show Fin.cast hN (Fin.natAdd 4 q) = Fin.natAdd 3 (Fin.natAdd 1 q) from
            Fin.ext (by simp; omega), Fin.append_right]
        have hcond : (z 0 = b ∧ ∀ q : Fin k, z (Fin.natAdd 1 q) = false) ↔
            z = Function.update z0 0 b := by
          have hne0 (q : Fin k) : Fin.natAdd 1 q ≠ (0 : Fin (1 + k)) :=
            fun h0 ↦ by have hv := congrArg Fin.val h0; simp at hv
          refine ⟨fun ⟨hz0', hq⟩ ↦ funext fun r ↦ Fin.addCases (fun i ↦ ?_) (fun q ↦ ?_) r,
            fun h ↦ h ▸ ⟨Function.update_self 0 b z0, fun q ↦ Function.update_of_ne (hne0 q) b z0⟩⟩
          · rw [show Fin.castAdd k i = (0 : Fin (1 + k)) by rw [Fin.fin_one_eq_zero i]; rfl,
              hz0', Function.update_self]
          · rw [hq q, Function.update_of_ne (hne0 q)]
        simp only [hz0, hdata, hq_eq]; by_cases hz : z = Function.update z0 0 b
        · simp [eq_true (hcond.mpr hz), eq_true hz]
        · simp [eq_false (mt hcond.mp hz), eq_false hz]
      have hbranch (b : Bool) : (∑ z : Fin (1 + k) → Bool,
          ketProj (Φ_out b) (Fin.append x z ∘ Fin.cast hN) (Fin.append y z ∘ Fin.cast hN)) =
          ketProj φTgt x y := by
        rw [Finset.sum_eq_single (Function.update z0 0 b)]
        · simp [ketProj_apply, heval]
        · intro z _ hz; simp [ketProj_apply, heval, hz]
        · exact fun hm ↦ absurd (Finset.mem_univ _) hm
      simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum, hbranch false, hbranch true]; ring
    exact (magicStateCost_le_of_stabilizerProgramOut hout).trans (WithTop.coe_le_coe.mpr hk_le)

/-- For every $3$-qubit stabilizer state $|\phi\rangle$, the operational magic-state cost of
$\mathrm{Toffoli}|\phi\rangle$ is at most $4$:
$w_s(\mathrm{Toffoli}|\phi\rangle\langle\phi|\mathrm{Toffoli}^\dagger) \le 4$. -/
theorem magicStateCost_matAction_toffoliUnitary_le_four {φ : QubitSpace 3}
    (hφ : IsStabilizerState φ) : magicStateCost (ketProj (matAction toffoliUnitary.1 φ)) ≤ 4 := by
  rw [magicStateCost_toffoliUnitary_eq_cczUnitary]
  exact magicStateCost_matAction_cczUnitary_le_four
    (hφ.matAction_mem_cliffordGroup hadamardTargetUnitary_mem_cliffordGroup)

/-- The supremum of $w_s(\mathrm{Toffoli}|\phi\rangle\langle\phi|\mathrm{Toffoli}^\dagger)$ over
all $3$-qubit stabilizer states $|\phi\rangle$ is at most $4$. -/
theorem iSup_magicStateCost_toffoliUnitary_le_four :
    (⨆ φ : {φ : QubitSpace 3 // IsStabilizerState φ},
      magicStateCost (ketProj (matAction toffoliUnitary.1 φ.1))) ≤ 4 :=
  iSup_le fun φ ↦ magicStateCost_matAction_toffoliUnitary_le_four φ.2

/-- The supremum $\sup_{|\phi\rangle} w_s(\mathrm{Toffoli}|\phi\rangle\langle\phi|
\mathrm{Toffoli}^\dagger)$ over all $3$-qubit stabilizer states is attained as a maximum. -/
theorem isGreatest_iSup_magicStateCost_toffoliUnitary :
    IsGreatest (Set.range fun φ : {φ : QubitSpace 3 // IsStabilizerState φ} ↦
        magicStateCost (ketProj (matAction toffoliUnitary.1 φ.1)))
      (⨆ φ : {φ : QubitSpace 3 // IsStabilizerState φ},
        magicStateCost (ketProj (matAction toffoliUnitary.1 φ.1))) := by
  classical
  let sRange := Set.range fun φ : {φ : QubitSpace 3 // IsStabilizerState φ} ↦
    magicStateCost (ketProj (matAction toffoliUnitary.1 φ.1))
  let finVals : Finset ℕ := (Finset.range 5).filter fun m ↦ (m : WithTop ℕ) ∈ sRange
  have hmem_fin : ∀ x ∈ sRange, ∃ m ∈ finVals, x = (m : WithTop ℕ) := by
    rintro x ⟨φ, rfl⟩
    have hle : magicStateCost (ketProj (matAction toffoliUnitary.1 φ.1)) ≤ ((4 : ℕ) : WithTop ℕ) :=
      magicStateCost_matAction_toffoliUnitary_le_four φ.2
    cases hx : magicStateCost (ketProj (matAction toffoliUnitary.1 φ.1)) with
    | top => rw [hx] at hle; exact absurd hle (by simp)
    | coe m =>
      rw [hx] at hle; have hm4 : m ≤ 4 := WithTop.coe_le_coe.mp hle
      exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨φ, hx⟩⟩, hx⟩
  obtain ⟨m₀, hm₀, _⟩ := hmem_fin _ ⟨⟨ketZero 3, isStabilizerState_ketZero 3⟩, rfl⟩
  have hne : finVals.Nonempty := ⟨m₀, hm₀⟩; let maxVal := finVals.max' hne
  obtain ⟨φM, hφM⟩ := (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2
  have hM_ub : ∀ x ∈ sRange, x ≤ (maxVal : WithTop ℕ) := fun x hx ↦ by
    obtain ⟨m, hm, rfl⟩ := hmem_fin x hx; exact WithTop.coe_le_coe.mpr (Finset.le_max' _ m hm)
  have hsSup : (⨆ φ : {φ : QubitSpace 3 // IsStabilizerState φ},
      magicStateCost (ketProj (matAction toffoliUnitary.1 φ.1))) = (maxVal : WithTop ℕ) :=
    le_antisymm (iSup_le fun φ ↦ hM_ub _ ⟨φ, rfl⟩) (hφM ▸ le_iSup
      (fun φ : {φ : QubitSpace 3 // IsStabilizerState φ} ↦
        magicStateCost (ketProj (matAction toffoliUnitary.1 φ.1))) φM)
  rw [hsSup]; exact ⟨⟨φM, hφM⟩, hM_ub⟩

end FourMagicStateAdaptiveGadget

end Papers.arxiv_2103_09999
