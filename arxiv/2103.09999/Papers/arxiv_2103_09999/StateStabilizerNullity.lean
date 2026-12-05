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

public import Papers.arxiv_2103_09999.Comparison
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Equivalence, Clifford Asymmetry, and Non-Subadditivity of State Stabilizer Nullity

Formalization of Appendix A, Appendix C.1, and Appendix C.2 of Jiaqing Jiang and Xin Wang,
"Lower bound for the T count via unitary stabilizer nullity", `arXiv:2103.09999v2`:

1. **Equivalence of state stabilizer nullity definitions and basic properties**:
   bijection between $\pm 1$ entries of $P_{|\psi\rangle}(\mathbf{u})$ and the Pauli stabilizer
   subgroup $\mathrm{Stab}(|\psi\rangle)$ for normalized pure states, yielding
   $s(|\psi\rangle) = |\mathrm{Stab}(|\psi\rangle)|$ and
   $v_s(|\psi\rangle) = n - \log_2 |\mathrm{Stab}(|\psi\rangle)|$, together with integrality
   $v_s(|\psi\rangle) \in \{0, 1, \dots, n\}$, nonnegativity, upper bound $v_s(|\psi\rangle) \le n$,
   vanishing on stabilizer states, and additivity under tensor products.
2. **Left Clifford invariance versus right Clifford non-invariance**:
   $v_s(C V |\psi\rangle) = v_s(V |\psi\rangle)$ for every $C \in \mathcal{C}_n$, contrasted with
   the existence for every $n > 0$ of an $n$-qubit unitary $V$, Clifford unitary
   $C \in \mathcal{C}_n$, and stabilizer state $|\psi\rangle$ with
   $v_s(V C |\psi\rangle) \ne v_s(V |\psi\rangle)$, and equivalently two $n$-qubit stabilizer
   states $|\psi_1\rangle, |\psi_2\rangle$ with $v_s(V |\psi_1\rangle) \ne v_s(V |\psi_2\rangle)$.
3. **Non-subadditivity of state stabilizer nullity under unitary composition**:
   for every $n > 0$ and every $n$-qubit stabilizer state $|\psi\rangle$ (in particular every
   single-qubit stabilizer state), there exist $n$-qubit unitaries $U, V$ such that
   $v_s(U |\psi\rangle) + v_s(V |\psi\rangle) < v_s(U V |\psi\rangle)$.

## Main declarations

- `Papers.arxiv_2103_09999.statePauliOneCount_eq_natCard_pauliStabilizer`,
  `Papers.arxiv_2103_09999.stateStabilizerNullity_eq_log_natCard_pauliStabilizer`:
  equivalence between the Pauli-function and stabilizer-subgroup definitions of state stabilizer
  nullity.
- `Papers.arxiv_2103_09999.exists_nat_stateStabilizerNullity`,
  `Papers.arxiv_2103_09999.stateStabilizerNullity_nonneg`,
  `Papers.arxiv_2103_09999.stateStabilizerNullity_le_nat`,
  `Papers.arxiv_2103_09999.stateStabilizerNullity_zero_qubits`,
  `Papers.arxiv_2103_09999.stateStabilizerNullity_eq_zero_of_isStabilizerState`,
  `Papers.arxiv_2103_09999.stateStabilizerNullity_tensorKet`:
  integrality, range bounds, zero-qubit sharpness, stabilizer-state vanishing, and tensor-product
  additivity of state stabilizer nullity.
- `Papers.arxiv_2103_09999.stateStabilizerNullity_matAction_clifford`,
  `Papers.arxiv_2103_09999.stateStabilizerNullity_matAction_clifford_left`,
  `Papers.arxiv_2103_09999.exists_stateStabilizerNullity_matAction_clifford_right_ne_of_pos`,
  `Papers.arxiv_2103_09999.exists_stateStabilizerNullity_matAction_clifford_right_ne`,
  `Papers.arxiv_2103_09999.exists_stabilizerStates_stateStabilizerNullity_ne`:
  left Clifford invariance, right Clifford non-invariance, and separation on stabilizer inputs.
- `Papers.arxiv_2103_09999.not_subadditive_stateStabilizerNullity_of_pos`,
  `Papers.arxiv_2103_09999.not_subadditive_stateStabilizerNullity`:
  failure of subadditivity of state stabilizer nullity under unitary composition for $n > 0$ and
  for $n = 1$.

## Source correspondence

- `final-version-0202.tex`
  (`arXiv:2103.09999v2`, Section 2.3 and Appendices A,
  C.1, and C.2):
  - Section 2.3, ``: `exists_nat_stateStabilizerNullity`,
    `stateStabilizerNullity_nonneg`, `stateStabilizerNullity_le_nat`,
    `stateStabilizerNullity_eq_zero_of_isStabilizerState`,
    `stateStabilizerNullity_tensorKet`.
  - Appendix A, ``, ``, ``:
    `statePauliOneCount_eq_natCard_pauliStabilizer`,
    `stateStabilizerNullity_eq_log_natCard_pauliStabilizer`.
  - Appendix C.1, ``, ``, ``:
    `stateStabilizerNullity_matAction_clifford`,
    `stateStabilizerNullity_matAction_clifford_left`,
    `exists_stateStabilizerNullity_matAction_clifford_right_ne_of_pos`,
    `exists_stateStabilizerNullity_matAction_clifford_right_ne`,
    `exists_stabilizerStates_stateStabilizerNullity_ne`,
    `stateStabilizerNullity_zero_qubits`.
  - Appendix C.2, ``, ``:
    `not_subadditive_stateStabilizerNullity`,
    `not_subadditive_stateStabilizerNullity_of_pos`.

-/

public section

open scoped ComplexOrder InnerProductSpace Kronecker Matrix
open PaperLib PaperLib.QuantumInformation

namespace Papers.arxiv_2103_09999

section AppendixAEquivalence

private lemma re_inner_self_eq_norm_sq {n : ℕ} (φ : QubitSpace n) :
    (⟪φ, φ⟫_ℂ).re = ‖φ‖ ^ 2 := by
  change RCLike.re ⟪φ, φ⟫_ℂ = ‖φ‖ ^ 2; rw [← norm_sq_eq_re_inner (𝕜 := ℂ)]

private lemma matAction_pauliStringMat_eq_smul_of_statePauliFun_eq {n : ℕ} {ψ : QubitSpace n}
    (hψ : IsNormalizedState ψ) (u : Fin n → Fin 4) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hfun : statePauliFun ψ u = s) :
    matAction (pauliStringMat u) ψ = (s : ℂ) • ψ := by
  set φ := matAction (pauliStringMat u) ψ
  have hψ_norm : ‖ψ‖ = 1 := by rwa [isNormalizedState_iff] at hψ
  have hφ_norm : ‖φ‖ = 1 := by
    rw [norm_matAction_of_mem_unitaryGroup (pauliStringMat_mem_unitaryGroup u), hψ_norm]
  have hinner : (⟪ψ, φ⟫_ℂ).re = s := by rw [← statePauliFun_eq_re_inner, hfun]
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hsym : (⟪φ, ψ⟫_ℂ).re = (⟪ψ, φ⟫_ℂ).re := by
    simpa only [Complex.star_def, Complex.conj_re] using congrArg Complex.re (inner_conj_symm ψ φ)
  have hdiff_sq : ‖φ - (s : ℂ) • ψ‖ ^ 2 = 0 := by
    rw [← re_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      Complex.sub_re, Complex.sub_re, Complex.sub_re,
      Complex.mul_re, Complex.mul_re, Complex.mul_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      re_inner_self_eq_norm_sq, re_inner_self_eq_norm_sq, hsym, hψ_norm, hφ_norm, hinner]
    linarith [hs2]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq))

private noncomputable def negPauliStringUnitary {n : ℕ} (u : Fin n → Fin 4) :
    Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  ⟨-pauliStringMat u, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_neg,
      pauliStringMat_conjTranspose, neg_mul_neg, pauliStringMat_mul_self]⟩

private lemma negPauliStringUnitary_mem_pauliGroup {n : ℕ} (u : Fin n → Fin 4) :
    negPauliStringUnitary u ∈ pauliGroup n :=
  ⟨-1, u, by simp, by simp [negPauliStringUnitary]⟩

private noncomputable def statePauliOneToStabilizer {n : ℕ} {ψ : QubitSpace n}
    (hψ : IsNormalizedState ψ) (u : Fin n → Fin 4)
    (hu : statePauliFun ψ u = 1 ∨ statePauliFun ψ u = -1) : pauliStabilizer ψ :=
  if h1 : statePauliFun ψ u = 1 then
    ⟨⟨pauliStringUnitary u, pauliStringUnitary_mem_pauliGroup u⟩, by
      rw [mem_pauliStabilizer_iff]
      simpa using matAction_pauliStringMat_eq_smul_of_statePauliFun_eq (s := 1) hψ u
        (Or.inl rfl) h1⟩
  else
    ⟨⟨negPauliStringUnitary u, negPauliStringUnitary_mem_pauliGroup u⟩, by
      rw [mem_pauliStabilizer_iff]
      have hact := matAction_pauliStringMat_eq_smul_of_statePauliFun_eq (s := -1) hψ u
        (Or.inr rfl) (hu.resolve_left h1)
      ext x
      have hx' := congrArg Neg.neg (congrFun (congrArg WithLp.ofLp hact) x)
      simp only [negPauliStringUnitary, matAction_apply, Matrix.neg_apply, neg_mul,
        Finset.sum_neg_distrib]
      simpa [matAction_apply, neg_neg] using hx'⟩

private lemma statePauliFun_of_pauliStabilizer_sign {n : ℕ} {ψ : QubitSpace n}
    (hψ : IsNormalizedState ψ) {P : pauliGroup n} (hP : P ∈ pauliStabilizer ψ)
    {s : ℤ} {u : Fin n → Fin 4} (hs : s = 1 ∨ s = -1)
    (hPu : P.1.1 = (s : ℂ) • pauliStringMat u) :
    statePauliFun ψ u = (s : ℝ) := by
  have hact : (s : ℂ) • matAction (pauliStringMat u) ψ = ψ := by
    have hPact : matAction P.1.1 ψ = ψ := hP
    rw [hPu] at hPact; ext x
    simpa [matAction_apply, Finset.mul_sum, mul_assoc] using
      congrFun (congrArg WithLp.ofLp hPact) x
  have hs2 : (s : ℂ) * (s : ℂ) = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hact' : matAction (pauliStringMat u) ψ = (s : ℂ) • ψ := by
    rw [← one_smul ℂ (matAction (pauliStringMat u) ψ), ← hs2, mul_smul, hact]
  have hψ_norm : ‖ψ‖ = 1 := by rwa [isNormalizedState_iff] at hψ
  rw [statePauliFun_eq_re_inner, hact', inner_smul_right, Complex.mul_re,
    Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero,
    re_inner_self_eq_norm_sq, hψ_norm, one_pow, mul_one]

private noncomputable def extractPauliSign {n : ℕ} {ψ : QubitSpace n}
    (hψ : IsNormalizedState ψ) (P : pauliStabilizer ψ) : ℤ × (Fin n → Fin 4) :=
  let hspec := hψ.pauliStabilizer_mem_iff_sign P.2
  (Classical.choose hspec, Classical.choose (Classical.choose_spec hspec))

private lemma extractPauliSign_spec {n : ℕ} {ψ : QubitSpace n}
    (hψ : IsNormalizedState ψ) (P : pauliStabilizer ψ) :
    ((extractPauliSign hψ P).1 = 1 ∨ (extractPauliSign hψ P).1 = -1) ∧
      P.1.1.1 = ((extractPauliSign hψ P).1 : ℂ) • pauliStringMat (extractPauliSign hψ P).2 :=
  Classical.choose_spec (Classical.choose_spec (hψ.pauliStabilizer_mem_iff_sign P.2))

private noncomputable def statePauliOneEquivPauliStabilizer {n : ℕ} {ψ : QubitSpace n}
    (hψ : IsNormalizedState ψ) :
    (Finset.univ.filter fun u : Fin n → Fin 4 ↦
      statePauliFun ψ u = 1 ∨ statePauliFun ψ u = -1) ≃ pauliStabilizer ψ where
  toFun u := statePauliOneToStabilizer hψ u.1 (Finset.mem_filter.mp u.2).2
  invFun P :=
    let hdata := extractPauliSign_spec hψ P
    ⟨(extractPauliSign hψ P).2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [statePauliFun_of_pauliStabilizer_sign hψ P.2 hdata.1 hdata.2]
      rcases hdata.1 with h | h <;> simp [h]⟩⟩
  left_inv u := by
    rcases u with ⟨u, hu⟩
    set P := statePauliOneToStabilizer hψ u (Finset.mem_filter.mp hu).2
    obtain ⟨_, hPu'⟩ := extractPauliSign_spec hψ P
    set u' := (extractPauliSign hψ P).2
    have hPu : P.1.1.1 = pauliStringMat u ∨ P.1.1.1 = -pauliStringMat u := by
      dsimp only [P, statePauliOneToStabilizer]; split_ifs with h1
      · exact Or.inl rfl
      · exact Or.inr rfl
    have htr := congrArg (fun M ↦ (pauliStringMat u * M).trace) hPu'
    rw [Matrix.mul_smul, Matrix.trace_smul, trace_pauliStringMat_mul, smul_eq_mul] at htr
    have h2pow : ((2 : ℂ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
    by_contra hne
    have hu_ne : u ≠ u' := fun h ↦ hne (Subtype.ext h.symm)
    simp only [hu_ne, ↓reduceIte, mul_zero] at htr
    rcases hPu with hpos | hneg
    · rw [hpos, trace_pauliStringMat_mul, ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at htr
      exact h2pow htr
    · rw [hneg, Matrix.mul_neg, Matrix.trace_neg, trace_pauliStringMat_mul,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h, neg_eq_zero] at htr
      exact h2pow htr
  right_inv P := by
    obtain ⟨hs', hPu'⟩ := extractPauliSign_spec hψ P
    have hfun := statePauliFun_of_pauliStabilizer_sign hψ P.2 hs' hPu'
    apply Subtype.ext; apply Subtype.ext; ext x y
    dsimp only [statePauliOneToStabilizer]; split_ifs with h1
    · have hs1 : (extractPauliSign hψ P).1 = 1 := Int.cast_eq_one.mp (hfun.symm.trans h1)
      change pauliStringMat (extractPauliSign hψ P).2 x y = P.1.1.1 x y
      rw [hPu', hs1, Int.cast_one, one_smul]
    · have hsm1 : (extractPauliSign hψ P).1 = -1 :=
        hs'.resolve_left fun h ↦ h1 (hfun.trans (by simp [h]))
      change (-pauliStringMat (extractPauliSign hψ P).2) x y = P.1.1.1 x y
      rw [hPu', hsm1, Int.cast_neg, Int.cast_one, neg_one_smul]

/-- Equivalence between the Pauli-function count $s(|\psi\rangle)$ and the cardinality of the
Pauli stabilizer subgroup $|\mathrm{Stab}(|\psi\rangle)|$ for any normalized pure state `ψ`. -/
theorem statePauliOneCount_eq_natCard_pauliStabilizer {n : ℕ} {ψ : QubitSpace n}
    (hψ : IsNormalizedState ψ) :
    statePauliOneCount ψ = Nat.card (pauliStabilizer ψ) := by
  rw [← Nat.card_congr (statePauliOneEquivPauliStabilizer hψ), Nat.card_eq_fintype_card,
    Fintype.card_coe, statePauliOneCount_def]

/-- Equivalence between `stateStabilizerNullity ψ` and the stabilizer-subgroup definition
$n - \log_2 |\mathrm{Stab}(|\psi\rangle)|$ for any normalized pure state `ψ`. -/
theorem stateStabilizerNullity_eq_log_natCard_pauliStabilizer {n : ℕ} {ψ : QubitSpace n}
    (hψ : IsNormalizedState ψ) :
    stateStabilizerNullity ψ = (n : ℝ) - Real.logb 2 (Nat.card (pauliStabilizer ψ) : ℝ) := by
  rw [stateStabilizerNullity_def, statePauliOneCount_eq_natCard_pauliStabilizer hψ]

private noncomputable instance instFinitePauliStabilizer {n : ℕ} (ψ : QubitSpace n) :
    Finite (pauliStabilizer ψ) := by
  have : Finite (pauliGroup n) :=
    Nat.finite_of_card_ne_zero (by rw [natCard_pauliGroup]; positivity)
  exact Subtype.finite

/-- Integrality of state stabilizer nullity: for every normalized $n$-qubit pure state `ψ`,
there exists $k \in \{0, 1, \dots, n\}$ such that $s(|\psi\rangle) = 2^{n - k}$ and
$v_s(|\psi\rangle) = k$. -/
theorem exists_nat_stateStabilizerNullity {n : ℕ} {ψ : QubitSpace n}
    (hψ : IsNormalizedState ψ) :
    ∃ k : ℕ, k ≤ n ∧ statePauliOneCount ψ = 2 ^ (n - k) ∧
      stateStabilizerNullity ψ = (k : ℝ) := by
  have hdvd : statePauliOneCount ψ ∣ 2 ^ n := by
    rw [statePauliOneCount_eq_natCard_pauliStabilizer hψ]; exact hψ.natCard_pauliStabilizer_dvd
  obtain ⟨m, hm, hcount⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  refine ⟨n - m, Nat.sub_le _ _, by rw [Nat.sub_sub_self hm, hcount], ?_⟩
  rw [stateStabilizerNullity_def, hcount, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), mul_one, Nat.cast_sub hm]

/-- For any normalized $n$-qubit pure state `ψ`, $0 \le v_s(|\psi\rangle)$. -/
lemma stateStabilizerNullity_nonneg {n : ℕ} {ψ : QubitSpace n} (hψ : IsNormalizedState ψ) :
    0 ≤ stateStabilizerNullity ψ := by
  obtain ⟨k, _, _, hk⟩ := exists_nat_stateStabilizerNullity hψ
  exact hk ▸ Nat.cast_nonneg k

/-- For any normalized $n$-qubit pure state `ψ`, $v_s(|\psi\rangle) \le n$. -/
lemma stateStabilizerNullity_le_nat {n : ℕ} {ψ : QubitSpace n} (hψ : IsNormalizedState ψ) :
    stateStabilizerNullity ψ ≤ (n : ℝ) := by
  rw [stateStabilizerNullity_eq_log_natCard_pauliStabilizer hψ]
  have hpos : (1 : ℝ) ≤ (Nat.card (pauliStabilizer ψ) : ℝ) := by
    exact_mod_cast Nat.card_pos (α := pauliStabilizer ψ)
  linarith [Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hpos]

/-- On $0$ qubits, every normalized pure state has vanishing state stabilizer nullity, showing
that the positive-qubit hypothesis $0 < n$ in right Clifford non-invariance and composition
non-subadditivity is sharp. -/
theorem stateStabilizerNullity_zero_qubits {ψ : QubitSpace 0} (hψ : IsNormalizedState ψ) :
    stateStabilizerNullity ψ = 0 :=
  le_antisymm (by simpa using stateStabilizerNullity_le_nat hψ) (stateStabilizerNullity_nonneg hψ)

/-- Every $n$-qubit stabilizer state has vanishing state stabilizer nullity
$v_s(|\psi\rangle) = 0$. -/
lemma stateStabilizerNullity_eq_zero_of_isStabilizerState {n : ℕ} {ψ : QubitSpace n}
    (hψ : IsStabilizerState ψ) :
    stateStabilizerNullity ψ = 0 := by
  rw [stateStabilizerNullity_eq_log_natCard_pauliStabilizer hψ.isNormalizedState,
    hψ.natCard_pauliStabilizer, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), mul_one, sub_self]

private lemma statePauliFun_tensorKet {n m : ℕ} (ψ : QubitSpace n) (φ : QubitSpace m)
    (u : Fin n → Fin 4) (v : Fin m → Fin 4) :
    statePauliFun (tensorKet ψ φ) (Fin.append u v) = statePauliFun ψ u * statePauliFun φ v := by
  rw [statePauliFun_eq_re_inner, statePauliFun_eq_re_inner, statePauliFun_eq_re_inner,
    pauliStringMat_append, matAction_tensorMat_tensorKet, inner_tensorKet, Complex.mul_re]
  have him1 : (⟪ψ, matAction (pauliStringMat u) ψ⟫_ℂ).im = 0 := by
    rw [← trace_ketProj_mul, ← statePauliFun_ofReal_eq_trace, Complex.ofReal_im]
  have him2 : (⟪φ, matAction (pauliStringMat v) φ⟫_ℂ).im = 0 := by
    rw [← trace_ketProj_mul, ← statePauliFun_ofReal_eq_trace, Complex.ofReal_im]
  rw [him1, him2, mul_zero, sub_zero]

private lemma mul_eq_pm_one_iff_of_abs_le_one {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    (a * b = 1 ∨ a * b = -1) ↔ (a = 1 ∨ a = -1) ∧ (b = 1 ∨ b = -1) := by
  refine ⟨fun hab ↦ ?_, by rintro ⟨rfl | rfl, rfl | rfl⟩ <;> norm_num⟩
  have hab1 : |a| * |b| = 1 := by rw [← abs_mul]; rcases hab with h | h <;> rw [h] <;> norm_num
  have ha0 : 0 ≤ |a| := abs_nonneg a
  have hb0 : 0 ≤ |b| := abs_nonneg b
  exact ⟨(abs_eq (by norm_num)).mp (by nlinarith), (abs_eq (by norm_num)).mp (by nlinarith)⟩

/-- Additivity of state stabilizer nullity under tensor product:
$v_s(|\psi\rangle \otimes |\phi\rangle) = v_s(|\psi\rangle) + v_s(|\phi\rangle)$ for
normalized pure states `ψ` and `φ`. -/
lemma stateStabilizerNullity_tensorKet {n m : ℕ} {ψ : QubitSpace n} {φ : QubitSpace m}
    (hψ : IsNormalizedState ψ) (hφ : IsNormalizedState φ) :
    stateStabilizerNullity (tensorKet ψ φ) =
      stateStabilizerNullity ψ + stateStabilizerNullity φ := by
  let S := Finset.univ.filter fun w : Fin (n + m) → Fin 4 ↦
    statePauliFun (tensorKet ψ φ) w = 1 ∨ statePauliFun (tensorKet ψ φ) w = -1
  let S₁ := Finset.univ.filter fun u : Fin n → Fin 4 ↦
    statePauliFun ψ u = 1 ∨ statePauliFun ψ u = -1
  let S₂ := Finset.univ.filter fun v : Fin m → Fin 4 ↦
    statePauliFun φ v = 1 ∨ statePauliFun φ v = -1
  let e : S ≃ S₁ × S₂ :=
    { toFun := fun w ↦
        let u : Fin n → Fin 4 := fun i ↦ w.1 (Fin.castAdd m i)
        let v : Fin m → Fin 4 := fun j ↦ w.1 (Fin.natAdd n j)
        have hw : w.1 = Fin.append u v := funext fun k ↦
          Fin.addCases (fun i ↦ by simp [u]) (fun j ↦ by simp [v]) k
        have hmem := (Finset.mem_filter.mp w.2).2
        have hpair := (mul_eq_pm_one_iff_of_abs_le_one
          (abs_statePauliFun_le_one hψ u) (abs_statePauliFun_le_one hφ v)).mp
          (by rwa [hw, statePauliFun_tensorKet] at hmem)
        ⟨⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpair.1⟩⟩,
         ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpair.2⟩⟩⟩
      invFun := fun p ↦
        ⟨Fin.append p.1.1 p.2.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [statePauliFun_tensorKet]
          exact (mul_eq_pm_one_iff_of_abs_le_one
            (abs_statePauliFun_le_one hψ p.1.1) (abs_statePauliFun_le_one hφ p.2.1)).mpr
            ⟨(Finset.mem_filter.mp p.1.2).2, (Finset.mem_filter.mp p.2.2).2⟩⟩⟩
      left_inv := fun w ↦ Subtype.ext <| funext fun k ↦
        Fin.addCases (fun i ↦ by simp) (fun j ↦ by simp) k
      right_inv := fun p ↦ Prod.ext
        (Subtype.ext <| funext fun i ↦ by simp) (Subtype.ext <| funext fun j ↦ by simp) }
  have hcount : statePauliOneCount (tensorKet ψ φ) =
      statePauliOneCount ψ * statePauliOneCount φ := by
    simpa [Fintype.card_prod, statePauliOneCount_def] using Fintype.card_congr e
  have hpos1 : (statePauliOneCount ψ : ℝ) ≠ 0 := by
    rw [statePauliOneCount_eq_natCard_pauliStabilizer hψ]
    exact Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp Nat.card_pos)
  have hpos2 : (statePauliOneCount φ : ℝ) ≠ 0 := by
    rw [statePauliOneCount_eq_natCard_pauliStabilizer hφ]
    exact Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp Nat.card_pos)
  rw [stateStabilizerNullity_def, stateStabilizerNullity_def, stateStabilizerNullity_def,
    hcount, Nat.cast_mul, Real.logb_mul hpos1 hpos2, Nat.cast_add]
  ring

end AppendixAEquivalence

section CliffordInvarianceAndAsymmetry

private lemma statePauliOneCount_matAction_clifford {n : ℕ}
    {C : Matrix.unitaryGroup (Fin n → Bool) ℂ} (hC : C ∈ cliffordGroup n) (φ : QubitSpace n) :
    statePauliOneCount (matAction C.1 φ) = statePauliOneCount φ := by
  classical
  have hCinv : C⁻¹ ∈ cliffordGroup n := (cliffordGroup n).inv_mem hC
  have hinv_val : (C⁻¹).1 = C.1ᴴ := by change star C.1 = C.1ᴴ; rw [Matrix.star_eq_conjTranspose]
  let f : (Fin n → Fin 4) → (Fin n → Fin 4) :=
    fun u ↦ Classical.choose (clifford_unitaryPauliFun_col_unique hCinv u)
  have hf_pm (u : Fin n → Fin 4) :
      unitaryPauliFun C.1ᴴ (f u) u = 1 ∨ unitaryPauliFun C.1ᴴ (f u) u = -1 := by
    rw [← hinv_val]; exact (Classical.choose_spec (clifford_unitaryPauliFun_col_unique hCinv u)).1.1
  have hf_zero (u w : Fin n → Fin 4) (hw : w ≠ f u) : unitaryPauliFun C.1ᴴ w u = 0 := by
    rw [← hinv_val]
    exact (Classical.choose_spec (clifford_unitaryPauliFun_col_unique hCinv u)).1.2 w hw
  have hfun_rel (u : Fin n → Fin 4) :
      statePauliFun (matAction C.1 φ) u = unitaryPauliFun C.1ᴴ (f u) u * statePauliFun φ (f u) := by
    have hconj_eq := conj_pauliStringMat_eq_sum_unitaryPauliFun C.1ᴴ u
    rw [Matrix.conjTranspose_conjTranspose] at hconj_eq
    have hconj : C.1ᴴ * pauliStringMat u * C.1 =
        (unitaryPauliFun C.1ᴴ (f u) u : ℂ) • pauliStringMat (f u) := by
      rw [hconj_eq, Finset.sum_eq_single (f u)]
      · intro w _ hw; rw [hf_zero u w hw, Complex.ofReal_zero, zero_smul]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have hassoc : matAction C.1ᴴ (matAction (pauliStringMat u) (matAction C.1 φ)) =
        matAction (C.1ᴴ * pauliStringMat u * C.1) φ := by
      rw [matAction_mul, matAction_mul, LinearMap.comp_apply, LinearMap.comp_apply]
    have hsmul_act :
        matAction ((unitaryPauliFun C.1ᴴ (f u) u : ℂ) • pauliStringMat (f u)) φ =
          (unitaryPauliFun C.1ᴴ (f u) u : ℂ) • matAction (pauliStringMat (f u)) φ := by
      ext x; simp [matAction_apply, Finset.mul_sum, mul_assoc]
    rw [statePauliFun_eq_re_inner, inner_matAction_left, hassoc, hconj, hsmul_act,
      inner_smul_right, Complex.re_ofReal_mul, statePauliFun_eq_re_inner]
  have hf_bij : Function.Bijective f := by
    refine ⟨fun u₁ u₂ hu ↦ ?_, fun w ↦ ?_⟩
    · obtain ⟨u, ⟨_, hrow_zero⟩, _⟩ := clifford_unitaryPauliFun_row_unique hCinv (f u₁)
      have hu1_eq : u₁ = u := by
        by_contra h1
        have hp1 := hinv_val.symm ▸ hf_pm u₁
        rw [hrow_zero u₁ h1] at hp1; rcases hp1 with h | h <;> norm_num at h
      have hu2_eq : u₂ = u := by
        by_contra h2
        have hp2 : unitaryPauliFun (C⁻¹).1 (f u₁) u₂ = 1 ∨
            unitaryPauliFun (C⁻¹).1 (f u₁) u₂ = -1 := by rw [hu, hinv_val]; exact hf_pm u₂
        rw [hrow_zero u₂ h2] at hp2; rcases hp2 with h | h <;> norm_num at h
      exact hu1_eq.trans hu2_eq.symm
    · obtain ⟨u, ⟨hw_pm, _⟩, _⟩ := clifford_unitaryPauliFun_row_unique hCinv w
      refine ⟨u, ?_⟩
      by_contra hne
      have h0 : unitaryPauliFun (C⁻¹).1 w u = 0 := by
        rw [hinv_val]; exact hf_zero u w (Ne.symm hne)
      rw [h0] at hw_pm; rcases hw_pm with h | h <;> norm_num at h
  let e : (Fin n → Fin 4) ≃ (Fin n → Fin 4) := Equiv.ofBijective f hf_bij
  have hiff (u : Fin n → Fin 4) :
      (statePauliFun (matAction C.1 φ) u = 1 ∨ statePauliFun (matAction C.1 φ) u = -1) ↔
        (statePauliFun φ (e u) = 1 ∨ statePauliFun φ (e u) = -1) := by
    change (statePauliFun (matAction C.1 φ) u = 1 ∨ statePauliFun (matAction C.1 φ) u = -1) ↔
      (statePauliFun φ (f u) = 1 ∨ statePauliFun φ (f u) = -1)
    rw [hfun_rel u]
    rcases hf_pm u with h1 | hm1
    · rw [h1, one_mul]
    · rw [hm1, neg_one_mul]
      exact ⟨by rintro (h | h) <;> [right; left] <;> linarith,
        by rintro (h | h) <;> [right; left] <;> linarith⟩
  rw [statePauliOneCount_def, statePauliOneCount_def]
  exact Finset.card_bij (fun u _ ↦ e u) (fun u hu ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; exact (hiff u).mp hu)
    (fun _ _ _ _ h ↦ e.injective h)
    (fun w hw ↦ ⟨e.symm w, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact (hiff (e.symm w)).mpr (by simpa using hw), e.apply_symm_apply w⟩)

/-- State stabilizer nullity is invariant under action of any Clifford unitary
$C \in \mathcal{C}_n$: $v_s(C |\phi\rangle) = v_s(|\phi\rangle)$. -/
theorem stateStabilizerNullity_matAction_clifford {n : ℕ}
    {C : Matrix.unitaryGroup (Fin n → Bool) ℂ} (hC : C ∈ cliffordGroup n) (φ : QubitSpace n) :
    stateStabilizerNullity (matAction C.1 φ) = stateStabilizerNullity φ := by
  rw [stateStabilizerNullity_def, stateStabilizerNullity_def,
    statePauliOneCount_matAction_clifford hC]

/-- State stabilizer nullity is invariant under left Clifford multiplication:
$v_s(C V |\psi\rangle) = v_s(V |\psi\rangle)$ for every $C \in \mathcal{C}_n$, $n$-qubit unitary
$V$, and pure state $|\psi\rangle$. -/
theorem stateStabilizerNullity_matAction_clifford_left {n : ℕ}
    {C : Matrix.unitaryGroup (Fin n → Bool) ℂ} (hC : C ∈ cliffordGroup n)
    (V : Matrix.unitaryGroup (Fin n → Bool) ℂ) (ψ : QubitSpace n) :
    stateStabilizerNullity (matAction (C.1 * V.1) ψ) =
      stateStabilizerNullity (matAction V.1 ψ) := by
  rw [matAction_mul, LinearMap.comp_apply, stateStabilizerNullity_matAction_clifford hC]

private lemma isDiag_tGateUnitary {n : ℕ} (j : Fin n) : (tGateUnitary j).1.IsDiag := by
  intro x y hxy
  rw [coe_tGateUnitary, qubitEmbedMat_apply]
  by_cases hother : ∀ i, i ≠ j → x i = y i
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hother h, tGateMat_apply]
    have hne : x j ≠ y j := fun hj ↦ hxy (funext fun i ↦
      if hi : i = j then hi ▸ hj else hother i hi)
    simp [hne]
  · simp [hother]

private lemma matAction_tGateUnitary_ketZero {n : ℕ} (j : Fin n) :
    matAction (tGateUnitary j).1 (ketZero n) = ketZero n := by
  ext x
  rw [coe_tGateUnitary, matAction_apply, Finset.sum_eq_single (fun _ ↦ false)]
  · rw [qubitEmbedMat_apply, ketZero_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one]
    by_cases hx : x = fun _ ↦ false
    · subst hx; simp [tGateMat_apply]
    · rw [ketZero_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hx]
      obtain ⟨k, hk⟩ := Function.ne_iff.mp hx
      by_cases hkj : k = j
      · subst hkj
        have hxk : x k = true := by cases h : x k <;> simp_all
        simp [tGateMat_apply, hxk]
      · simp [show ¬ ∀ i, i ≠ j → x i = false from fun h ↦ hk (h k hkj)]
  · intro y _ hy; rw [ketZero_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hy, mul_zero]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- For every positive qubit count $n > 0$, state stabilizer nullity is not invariant under right
Clifford multiplication before applying a unitary $V$: there exist an $n$-qubit unitary $V$, a
Clifford unitary $C \in \mathcal{C}_n$, and an $n$-qubit stabilizer state $|\psi\rangle$ such that
$v_s(V C |\psi\rangle) \ne v_s(V |\psi\rangle)$. -/
theorem exists_stateStabilizerNullity_matAction_clifford_right_ne_of_pos {n : ℕ} (hn : 0 < n) :
    ∃ (V : Matrix.unitaryGroup (Fin n → Bool) ℂ) (C : cliffordGroup n) (ψ : QubitSpace n),
      IsStabilizerState ψ ∧
        stateStabilizerNullity (matAction (V.1 * C.1.1) ψ) ≠
          stateStabilizerNullity (matAction V.1 ψ) := by
  let j₀ : Fin n := ⟨0, hn⟩
  let V : Matrix.unitaryGroup (Fin n → Bool) ℂ := tGateUnitary j₀
  obtain ⟨C, hC, hplus⟩ := (isStabilizerState_iff (ketPlus n)).mp (isStabilizerState_ketPlus n)
  refine ⟨V, ⟨C, hC⟩, ketZero n, isStabilizerState_ketZero n, ?_⟩
  have h1 : stateStabilizerNullity (matAction (V.1 * C.1) (ketZero n)) = 1 := by
    rw [matAction_mul, LinearMap.comp_apply, ← hplus,
      diagonal_stateStabilizerNullity_ketPlus_eq_unitaryStabilizerNullity V
        (isDiag_tGateUnitary j₀),
      unitaryStabilizerNullity_tGateUnitary j₀]
  have h2 : stateStabilizerNullity (matAction V.1 (ketZero n)) = 0 := by
    rw [matAction_tGateUnitary_ketZero j₀,
      stateStabilizerNullity_eq_zero_of_isStabilizerState (isStabilizerState_ketZero n)]
  rw [h1, h2]; norm_num

/-- State stabilizer nullity is not invariant under right Clifford multiplication before applying
a unitary $V$: there exist $n$, an $n$-qubit unitary $V$, a Clifford unitary
$C \in \mathcal{C}_n$, and an $n$-qubit stabilizer state $|\psi\rangle$ such that
$v_s(V C |\psi\rangle) \ne v_s(V |\psi\rangle)$. -/
theorem exists_stateStabilizerNullity_matAction_clifford_right_ne :
    ∃ (n : ℕ) (V : Matrix.unitaryGroup (Fin n → Bool) ℂ) (C : cliffordGroup n)
      (ψ : QubitSpace n),
      IsStabilizerState ψ ∧
        stateStabilizerNullity (matAction (V.1 * C.1.1) ψ) ≠
          stateStabilizerNullity (matAction V.1 ψ) := by
  obtain ⟨V, C, ψ, hψ, hne⟩ :=
    exists_stateStabilizerNullity_matAction_clifford_right_ne_of_pos Nat.one_pos
  exact ⟨1, V, C, ψ, hψ, hne⟩

/-- For every positive qubit count $n > 0$, there exist an $n$-qubit unitary $V$ and $n$-qubit
stabilizer states $|\psi_1\rangle, |\psi_2\rangle$ such that
$v_s(V |\psi_1\rangle) \ne v_s(V |\psi_2\rangle)$. -/
theorem exists_stabilizerStates_stateStabilizerNullity_ne {n : ℕ} (hn : 0 < n) :
    ∃ (V : Matrix.unitaryGroup (Fin n → Bool) ℂ) (ψ₁ ψ₂ : QubitSpace n),
      IsStabilizerState ψ₁ ∧ IsStabilizerState ψ₂ ∧
        stateStabilizerNullity (matAction V.1 ψ₁) ≠
          stateStabilizerNullity (matAction V.1 ψ₂) := by
  obtain ⟨V, C, ψ, hψ, hne⟩ :=
    exists_stateStabilizerNullity_matAction_clifford_right_ne_of_pos hn
  refine ⟨V, matAction C.1.1 ψ, ψ, hψ.matAction_mem_cliffordGroup C.2, hψ, ?_⟩
  rwa [← LinearMap.comp_apply, ← matAction_mul]

end CliffordInvarianceAndAsymmetry

section CompositionNonSubadditivity

private lemma stateStabilizerNullity_smul_unit {n : ℕ} {c : ℂ} (hc : c * star c = 1)
    (φ : QubitSpace n) :
    stateStabilizerNullity (c • φ) = stateStabilizerNullity φ := by
  have hfun : ∀ u : Fin n → Fin 4, statePauliFun (c • φ) u = statePauliFun φ u := by
    intro u; rw [statePauliFun_def, statePauliFun_def]
    have hproj : ketProj (c • φ) = ketProj φ := by
      ext x y; simp only [ketProj_apply, PiLp.smul_apply, smul_eq_mul, map_mul]
      calc c * φ.ofLp x * (star c * star (φ.ofLp y))
          = (c * star c) * (φ.ofLp x * star (φ.ofLp y)) := by ring
        _ = φ.ofLp x * star (φ.ofLp y) := by rw [hc, one_mul]
    rw [hproj]
  simp_rw [stateStabilizerNullity_def, statePauliOneCount_def, hfun]

private noncomputable def hadamardEmbedUnitary {n : ℕ} (j : Fin n) :
    Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  ⟨qubitEmbedMat j hadamardBoolMat,
    qubitEmbedMat_mem_unitaryGroup j hadamardBoolMat_mem_unitaryGroup⟩

private lemma hadamardEmbedUnitary_mem_cliffordGroup {n : ℕ} (j : Fin n) :
    hadamardEmbedUnitary j ∈ cliffordGroup n :=
  qubitEmbedMat_hadamardBoolMat_mem_cliffordGroup n j

private lemma hadamardEmbedUnitary_mul_self {n : ℕ} (j : Fin n) :
    hadamardEmbedUnitary j * hadamardEmbedUnitary j = 1 := by
  ext x y
  change (qubitEmbedMat j hadamardBoolMat * qubitEmbedMat j hadamardBoolMat) x y =
    (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) x y
  rw [← qubitEmbedMat_mul, hadamardBoolMat_mul_self, qubitEmbedMat_one]

private noncomputable def expIXBoolMat : Matrix Bool Bool ℂ :=
  (Complex.cos 1) • (1 : Matrix Bool Bool ℂ) + (Complex.I * Complex.sin 1) • pauliSingleMat 1

private lemma expIXBoolMat_mem_unitaryGroup : expIXBoolMat ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  have hcos_star : star (Complex.cos 1) = Complex.cos 1 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_cos, Complex.star_def, Complex.conj_ofReal]
  have hsin_star : star (Complex.I * Complex.sin 1) = -Complex.I * Complex.sin 1 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sin, star_mul, Complex.star_def,
      Complex.conj_ofReal, Complex.conj_I, mul_comm]
  have hadj : expIXBoolMatᴴ = (Complex.cos 1) • (1 : Matrix Bool Bool ℂ) +
      (-Complex.I * Complex.sin 1) • pauliSingleMat 1 := by
    rw [expIXBoolMat, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_one, pauliSingleMat_conjTranspose,
      hcos_star, hsin_star]
  rw [hadj]; ext x y; rw [expIXBoolMat]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, pauliSingleMat_mul_self,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  linear_combination ((1 : Matrix Bool Bool ℂ) x y) * Complex.cos_sq_add_sin_sq 1 -
    ((1 : Matrix Bool Bool ℂ) x y * Complex.sin 1 ^ 2) * Complex.I_mul_I

private noncomputable def expIXEmbedUnitary {n : ℕ} (j : Fin n) :
    Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  ⟨qubitEmbedMat j expIXBoolMat, qubitEmbedMat_mem_unitaryGroup j expIXBoolMat_mem_unitaryGroup⟩

private lemma expIXBoolMat_mul_hadamardBoolMat_col_false (b : Bool) :
    (expIXBoolMat * hadamardBoolMat) b false =
      Complex.exp Complex.I * hadamardBoolMat b false := by
  have hexp : Complex.cos 1 + Complex.I * Complex.sin 1 = Complex.exp Complex.I := by
    have h := Complex.cos_add_sin_I 1; rw [one_mul] at h; linear_combination h
  rw [Matrix.mul_apply, Fintype.sum_bool, ← hexp]
  cases b <;> simp [expIXBoolMat, hadamardBoolMat_apply] <;> ring

private lemma matAction_expIXEmbed_mul_hadamardEmbed_ketZero {n : ℕ} (j : Fin n) :
    matAction ((expIXEmbedUnitary j).1 * (hadamardEmbedUnitary j).1) (ketZero n) =
      Complex.exp Complex.I • matAction (hadamardEmbedUnitary j).1 (ketZero n) := by
  change matAction (qubitEmbedMat j expIXBoolMat * qubitEmbedMat j hadamardBoolMat) (ketZero n) =
    Complex.exp Complex.I • matAction (qubitEmbedMat j hadamardBoolMat) (ketZero n)
  rw [← qubitEmbedMat_mul]; ext x
  rw [PiLp.smul_apply, smul_eq_mul, matAction_apply, matAction_apply,
    Finset.sum_eq_single (fun _ ↦ false), Finset.sum_eq_single (fun _ ↦ false)]
  · simp only [ketZero_apply, ↓reduceIte, mul_one, qubitEmbedMat_apply]
    split_ifs with hother
    · exact expIXBoolMat_mul_hadamardBoolMat_col_false (x j)
    · ring
  · intro y _ hy; rw [ketZero_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hy, mul_zero]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · intro y _ hy; rw [ketZero_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hy, mul_zero]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma stateStabilizerNullity_matAction_expIXEmbed_hadamardEmbed_ketZero
    {n : ℕ} (j : Fin n) :
    stateStabilizerNullity
      (matAction ((expIXEmbedUnitary j).1 * (hadamardEmbedUnitary j).1) (ketZero n)) = 0 := by
  have hc : Complex.exp Complex.I * star (Complex.exp Complex.I) = 1 := by
    rw [Complex.star_def, ← Complex.exp_conj, Complex.conj_I, ← Complex.exp_add,
      add_neg_cancel, Complex.exp_zero]
  rw [matAction_expIXEmbed_mul_hadamardEmbed_ketZero j, stateStabilizerNullity_smul_unit hc]
  exact stateStabilizerNullity_eq_zero_of_isStabilizerState
    ⟨hadamardEmbedUnitary j, hadamardEmbedUnitary_mem_cliffordGroup j, rfl⟩

private def bVec {n : ℕ} (j : Fin n) (b : Bool) : Fin n → Bool :=
  Function.update (fun _ ↦ false) j b

private lemma bVec_false_ne_true {n : ℕ} (j : Fin n) : bVec j false ≠ bVec j true := by
  intro h; have hj := congrFun h j; simp [bVec] at hj

private lemma sum_of_support_bVec {n : ℕ} (j : Fin n) (g : (Fin n → Bool) → ℂ)
    (hg : ∀ x : Fin n → Bool, x ≠ bVec j false → x ≠ bVec j true → g x = 0) :
    ∑ x : Fin n → Bool, g x = g (bVec j false) + g (bVec j true) := by
  rw [← Finset.sum_subset (s₁ := {bVec j false, bVec j true}) (Finset.subset_univ _)]
  · exact Finset.sum_pair (bVec_false_ne_true j)
  · intro x _ hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    exact hg x hx.1 hx.2

private noncomputable def expIXAmp (b : Bool) : ℂ :=
  if b = false then Complex.cos 1 else Complex.I * Complex.sin 1

private lemma matAction_expIXEmbed_ketZero_apply {n : ℕ} (j : Fin n) (x : Fin n → Bool) :
    (matAction (qubitEmbedMat j expIXBoolMat) (ketZero n)).ofLp x =
      if ∀ i, i ≠ j → x i = false then expIXAmp (x j) else 0 := by
  rw [matAction_apply, Finset.sum_eq_single (fun _ ↦ false)]
  · simp only [ketZero_apply, ↓reduceIte, mul_one, qubitEmbedMat_apply, expIXAmp]
    split_ifs with hother hxj
    · simp [expIXBoolMat, hxj]
    · have hxt : x j = true := by cases h : x j <;> simp_all
      simp [expIXBoolMat, hxt]
    · rfl
  · intro y _ hy; rw [ketZero_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hy, mul_zero]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma matAction_expIXEmbed_ketZero_bVec {n : ℕ} (j : Fin n) (b : Bool) :
    (matAction (qubitEmbedMat j expIXBoolMat) (ketZero n)).ofLp (bVec j b) = expIXAmp b := by
  rw [matAction_expIXEmbed_ketZero_apply]
  have hother : ∀ i, i ≠ j → bVec j b i = false := fun i hi ↦ by simp [bVec, hi]
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hother h]; simp [bVec]

private lemma matAction_expIXEmbed_ketZero_eq_zero_of_ne_bVec {n : ℕ} (j : Fin n)
    {x : Fin n → Bool} (h0 : x ≠ bVec j false) (h1 : x ≠ bVec j true) :
    (matAction (qubitEmbedMat j expIXBoolMat) (ketZero n)).ofLp x = 0 := by
  rw [matAction_expIXEmbed_ketZero_apply]
  refine ite_eq_right_iff.mpr fun hother ↦ ?_
  have hx : x = bVec j (x j) := funext fun i ↦
    if hij : i = j then hij ▸ (by simp [bVec]) else by simp [bVec, hij, hother i hij]
  cases hxj : x j
  · exact absurd (hx.trans (by rw [hxj])) h0
  · exact absurd (hx.trans (by rw [hxj])) h1

private lemma pauliSingleMat_false_false_eq (c : Fin 4) :
    pauliSingleMat c false false = if c = 0 ∨ c = 3 then 1 else 0 := by fin_cases c <;> simp

private lemma pauliStringMat_bVec_apply {n : ℕ} (j : Fin n) (u : Fin n → Fin 4) (a b : Bool) :
    pauliStringMat u (bVec j a) (bVec j b) =
      if ∀ i, i ≠ j → u i = 0 ∨ u i = 3 then pauliSingleMat (u j) a b else 0 := by
  rw [pauliStringMat_apply, Fintype.prod_eq_mul_prod_subtype_ne _ j]
  have hj : pauliSingleMat (u j) (bVec j a j) (bVec j b j) = pauliSingleMat (u j) a b := by
    simp [bVec]
  have hother_term (i : {i : Fin n // i ≠ j}) :
      pauliSingleMat (u i.1) (bVec j a i.1) (bVec j b i.1) =
        if u i.1 = 0 ∨ u i.1 = 3 then 1 else 0 := by
    simp [bVec, i.2, pauliSingleMat_false_false_eq]
  rw [hj]; simp_rw [hother_term]
  by_cases hall : ∀ i, i ≠ j → u i = 0 ∨ u i = 3
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hall h]
    have hp1 : (∏ i : {i : Fin n // i ≠ j},
        if u i.1 = 0 ∨ u i.1 = 3 then (1 : ℂ) else 0) = 1 :=
      Finset.prod_eq_one fun i _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd (hall i.1 i.2) h
    rw [hp1, mul_one]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hall]
    push Not at hall; obtain ⟨i, hij, hui⟩ := hall
    have hp0 : (∏ k : {k : Fin n // k ≠ j},
        if u k.1 = 0 ∨ u k.1 = 3 then (1 : ℂ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (⟨i, hij⟩ : {k : Fin n // k ≠ j})) (by simp [hui])
    rw [hp0, mul_zero]

private noncomputable def singleExpIXPauli (c : Fin 4) : ℝ :=
  ((pauliSingleMat c false false * expIXAmp false +
      pauliSingleMat c false true * expIXAmp true) * star (expIXAmp false) +
    (pauliSingleMat c true false * expIXAmp false +
      pauliSingleMat c true true * expIXAmp true) * star (expIXAmp true)).re

private lemma statePauliFun_matAction_expIXEmbed_ketZero {n : ℕ} (j : Fin n)
    (u : Fin n → Fin 4) :
    statePauliFun (matAction (qubitEmbedMat j expIXBoolMat) (ketZero n)) u =
      if ∀ i, i ≠ j → u i = 0 ∨ u i = 3 then singleExpIXPauli (u j) else 0 := by
  set Φ := matAction (qubitEmbedMat j expIXBoolMat) (ketZero n)
  rw [statePauliFun_eq_re_inner, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp only [Pi.star_apply]
  have hout :
      (∑ x : Fin n → Bool, (matAction (pauliStringMat u) Φ).ofLp x * star (Φ.ofLp x)) =
        (matAction (pauliStringMat u) Φ).ofLp (bVec j false) * star (expIXAmp false) +
          (matAction (pauliStringMat u) Φ).ofLp (bVec j true) * star (expIXAmp true) := by
    rw [sum_of_support_bVec j _ (fun x h0 h1 ↦ by
      rw [matAction_expIXEmbed_ketZero_eq_zero_of_ne_bVec j h0 h1, star_zero, mul_zero]),
      matAction_expIXEmbed_ketZero_bVec, matAction_expIXEmbed_ketZero_bVec]
  have hin (a : Bool) :
      (matAction (pauliStringMat u) Φ).ofLp (bVec j a) =
        pauliStringMat u (bVec j a) (bVec j false) * expIXAmp false +
          pauliStringMat u (bVec j a) (bVec j true) * expIXAmp true := by
    rw [matAction_apply, sum_of_support_bVec j _ (fun y h0 h1 ↦ by
      rw [matAction_expIXEmbed_ketZero_eq_zero_of_ne_bVec j h0 h1, mul_zero]),
      matAction_expIXEmbed_ketZero_bVec, matAction_expIXEmbed_ketZero_bVec]
  rw [hout, hin false, hin true]; simp_rw [pauliStringMat_bVec_apply]
  split_ifs with hall
  · rfl
  · simp

private lemma singleExpIXPauli_eq_pm_one_iff (c : Fin 4) :
    (singleExpIXPauli c = 1 ∨ singleExpIXPauli c = -1) ↔ c = 0 := by
  have hcos1 : Complex.cos 1 = ((Real.cos 1 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_one, Complex.ofReal_cos]
  have hsin1 : Complex.sin 1 = ((Real.sin 1 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_one, Complex.ofReal_sin]
  have h0 : singleExpIXPauli 0 = 1 := by
    simp only [singleExpIXPauli, expIXAmp, pauliSingleMat_zero, Matrix.one_apply,
      Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, one_mul, zero_mul, add_zero, zero_add,
      hcos1, hsin1, Complex.star_def, Complex.conj_ofReal, map_mul, Complex.conj_I,
      Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im]
    linarith [Real.cos_sq_add_sin_sq 1]
  have h1 : singleExpIXPauli 1 = 0 := by
    simp only [singleExpIXPauli, expIXAmp, pauliSingleMat_one_false_false,
      pauliSingleMat_one_false_true, pauliSingleMat_one_true_false, pauliSingleMat_one_true_true,
      Bool.true_eq_false, ↓reduceIte, one_mul, zero_mul, add_zero, zero_add,
      hcos1, hsin1, Complex.star_def, Complex.conj_ofReal, map_mul, Complex.conj_I,
      Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im]
    ring
  have h2 : singleExpIXPauli 2 = Real.sin 2 := by
    simp only [singleExpIXPauli, expIXAmp, pauliSingleMat_two_false_false,
      pauliSingleMat_two_false_true, pauliSingleMat_two_true_false, pauliSingleMat_two_true_true,
      Bool.true_eq_false, ↓reduceIte, zero_mul, add_zero, zero_add,
      hcos1, hsin1, Complex.star_def, Complex.conj_ofReal, map_mul, Complex.conj_I,
      Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im]
    have hsin2 : Real.sin 2 = 2 * Real.sin 1 * Real.cos 1 := by
      have h := Real.sin_two_mul 1; norm_num at h; exact h
    linear_combination -hsin2
  have h3 : singleExpIXPauli 3 = Real.cos 2 := by
    simp only [singleExpIXPauli, expIXAmp, pauliSingleMat_three_false_false,
      pauliSingleMat_three_false_true, pauliSingleMat_three_true_false,
      pauliSingleMat_three_true_true, Bool.true_eq_false, ↓reduceIte,
      one_mul, zero_mul, add_zero, zero_add, hcos1, hsin1, Complex.star_def,
      Complex.conj_ofReal, map_mul, Complex.conj_I, Complex.add_re, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.neg_re, Complex.neg_im, Complex.one_re]
    have hcos2 : Real.cos 2 = Real.cos 1 ^ 2 - Real.sin 1 ^ 2 := by
      have h := Real.cos_two_mul 1; norm_num at h; linarith [Real.cos_sq_add_sin_sq 1]
    linear_combination -hcos2
  have hsin2_pos : 0 < Real.sin 2 :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
  have hcos2_neg : Real.cos 2 < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_lt_four])
      (by linarith [Real.pi_gt_three])
  have hpyth2 : Real.sin 2 ^ 2 + Real.cos 2 ^ 2 = 1 := Real.sin_sq_add_cos_sq 2
  fin_cases c
  · simp [h0]
  · simp [h1]
  · change (singleExpIXPauli 2 = 1 ∨ singleExpIXPauli 2 = -1) ↔ (2 : Fin 4) = 0
    rw [h2]; exact ⟨fun h ↦ by rcases h with h | h <;> nlinarith, fun h ↦ absurd h (by decide)⟩
  · change (singleExpIXPauli 3 = 1 ∨ singleExpIXPauli 3 = -1) ↔ (3 : Fin 4) = 0
    rw [h3]; exact ⟨fun h ↦ by rcases h with h | h <;> nlinarith, fun h ↦ absurd h (by decide)⟩

private lemma card_subtype_ne_fin {n : ℕ} (j : Fin n) :
    Fintype.card {i : Fin n // i ≠ j} = n - 1 := by
  let e : {i : Fin n // i ≠ j} ≃ (Finset.univ.erase j) :=
    Equiv.subtypeEquivRight fun x ↦ by simp
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ j),
    Finset.card_fin]

private lemma stateStabilizerNullity_matAction_expIXEmbed_ketZero {n : ℕ} (j : Fin n) :
    stateStabilizerNullity (matAction (expIXEmbedUnitary j).1 (ketZero n)) = 1 := by
  change stateStabilizerNullity (matAction (qubitEmbedMat j expIXBoolMat) (ketZero n)) = 1
  set Φ := matAction (qubitEmbedMat j expIXBoolMat) (ketZero n)
  let S := Finset.univ.filter fun u : Fin n → Fin 4 ↦
    statePauliFun Φ u = 1 ∨ statePauliFun Φ u = -1
  have hmem_iff (u : Fin n → Fin 4) :
      (statePauliFun Φ u = 1 ∨ statePauliFun Φ u = -1) ↔
        u j = 0 ∧ ∀ i, i ≠ j → u i = 0 ∨ u i = 3 := by
    rw [statePauliFun_matAction_expIXEmbed_ketZero]
    by_cases hall : ∀ i, i ≠ j → u i = 0 ∨ u i = 3
    · simp only [eq_true hall, ↓reduceIte, singleExpIXPauli_eq_pm_one_iff, and_true]
    · simp [eq_false hall]
  let e : S ≃ ({i : Fin n // i ≠ j} → Bool) :=
    { toFun := fun u i ↦ decide (u.1 i.1 = 3)
      invFun := fun f ↦
        let u : Fin n → Fin 4 := fun i ↦ if h : i = j then 0 else if f ⟨i, h⟩ then 3 else 0
        ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hmem_iff u).mpr ⟨by simp [u], fun i hi ↦ by
            simp only [u, dite_eq_right_of_eq_false (eq_false hi)]
            cases f ⟨i, hi⟩ <;> simp⟩⟩⟩
      left_inv := fun u ↦ by
        obtain ⟨huj, hall⟩ := (hmem_iff u.1).mp (Finset.mem_filter.mp u.2).2
        apply Subtype.ext; ext i
        by_cases hij : i = j
        · subst hij; simp [huj]
        · simp only [dite_eq_right_of_eq_false (eq_false hij)]
          rcases hall i hij with h0 | h3 <;> simp [*]
      right_inv := fun f ↦ by
        ext i; simp only [dite_eq_right_of_eq_false (eq_false i.2)]; cases f i <;> simp }
  have hn : 1 ≤ n := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 j)
  have hcount : statePauliOneCount Φ = 2 ^ (n - 1) := by
    rw [statePauliOneCount_def, ← Fintype.card_coe, Fintype.card_congr e,
      Fintype.card_fun, Fintype.card_bool, card_subtype_ne_fin j]
  rw [stateStabilizerNullity_def, hcount, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), mul_one, Nat.cast_sub hn]
  push_cast; ring

/-- State stabilizer nullity fails subadditivity under unitary composition in every positive
number of qubits: for every $n > 0$ and every $n$-qubit stabilizer state $|\psi\rangle$, there
exist $n$-qubit unitaries $U, V$ such that
$v_s(U |\psi\rangle) + v_s(V |\psi\rangle) < v_s(U V |\psi\rangle)$. -/
theorem not_subadditive_stateStabilizerNullity_of_pos {n : ℕ} (hn : 0 < n)
    {ψ : QubitSpace n} (hψ : IsStabilizerState ψ) :
    ∃ U V : Matrix.unitaryGroup (Fin n → Bool) ℂ,
      stateStabilizerNullity (matAction U.1 ψ) +
        stateStabilizerNullity (matAction V.1 ψ) <
      stateStabilizerNullity (matAction (U.1 * V.1) ψ) := by
  obtain ⟨C, hC, rfl⟩ := hψ
  let j₀ : Fin n := ⟨0, hn⟩
  let H₀ : Matrix.unitaryGroup (Fin n → Bool) ℂ := hadamardEmbedUnitary j₀
  let E₀ : Matrix.unitaryGroup (Fin n → Bool) ℂ := expIXEmbedUnitary j₀
  have hH₀ : H₀ ∈ cliffordGroup n := hadamardEmbedUnitary_mem_cliffordGroup j₀
  have hH₀_sq : H₀ * H₀ = 1 := hadamardEmbedUnitary_mul_self j₀
  let U : Matrix.unitaryGroup (Fin n → Bool) ℂ := E₀ * H₀ * C⁻¹
  let V : Matrix.unitaryGroup (Fin n → Bool) ℂ := C * H₀ * C⁻¹
  have hcc : (C⁻¹).1 * C.1 = 1 := congrArg Subtype.val (inv_mul_cancel C)
  refine ⟨U, V, ?_⟩
  have hU_act : matAction U.1 (matAction C.1 (ketZero n)) =
      matAction (E₀.1 * H₀.1) (ketZero n) := by
    have hmul : U.1 * C.1 = E₀.1 * H₀.1 := by
      change (E₀.1 * H₀.1 * (C⁻¹).1) * C.1 = E₀.1 * H₀.1; rw [mul_assoc, mul_assoc, hcc, mul_one]
    rw [← LinearMap.comp_apply, ← matAction_mul, hmul]
  have hV_stab : IsStabilizerState (matAction V.1 (matAction C.1 (ketZero n))) := by
    have hmul : V.1 * C.1 = (C * H₀).1 := by
      change (C.1 * H₀.1 * (C⁻¹).1) * C.1 = C.1 * H₀.1; rw [mul_assoc, mul_assoc, hcc, mul_one]
    rw [← LinearMap.comp_apply, ← matAction_mul, hmul]
    exact ⟨C * H₀, (cliffordGroup n).mul_mem hC hH₀, rfl⟩
  have hUV_act : matAction (U.1 * V.1) (matAction C.1 (ketZero n)) =
      matAction E₀.1 (ketZero n) := by
    have hg : U * V * C = E₀ := by
      dsimp only [U, V]
      calc E₀ * H₀ * C⁻¹ * (C * H₀ * C⁻¹) * C
          = E₀ * (H₀ * (C⁻¹ * C) * H₀) * (C⁻¹ * C) := by group
        _ = E₀ * (H₀ * H₀) := by simp
        _ = E₀ := by rw [hH₀_sq, mul_one]
    have hmul : (U.1 * V.1) * C.1 = E₀.1 := congrArg Subtype.val hg
    rw [← LinearMap.comp_apply, ← matAction_mul, hmul]
  have hU_val : stateStabilizerNullity (matAction U.1 (matAction C.1 (ketZero n))) = 0 := by
    rw [hU_act]; exact stateStabilizerNullity_matAction_expIXEmbed_hadamardEmbed_ketZero j₀
  have hV_val : stateStabilizerNullity (matAction V.1 (matAction C.1 (ketZero n))) = 0 :=
    stateStabilizerNullity_eq_zero_of_isStabilizerState hV_stab
  have hUV_val :
      stateStabilizerNullity (matAction (U.1 * V.1) (matAction C.1 (ketZero n))) = 1 := by
    rw [hUV_act]; exact stateStabilizerNullity_matAction_expIXEmbed_ketZero j₀
  rw [hU_val, hV_val, hUV_val]; norm_num

/-- State stabilizer nullity does not satisfy subadditivity under unitary composition: for every
single-qubit stabilizer state $|\psi\rangle$, there exist single-qubit unitaries $U, V$ such that
$v_s(U |\psi\rangle) + v_s(V |\psi\rangle) < v_s(U V |\psi\rangle)$. -/
theorem not_subadditive_stateStabilizerNullity {ψ : QubitSpace 1}
    (hψ : IsStabilizerState ψ) :
    ∃ U V : Matrix.unitaryGroup (Fin 1 → Bool) ℂ,
      stateStabilizerNullity (matAction U.1 ψ) +
        stateStabilizerNullity (matAction V.1 ψ) <
      stateStabilizerNullity (matAction (U.1 * V.1) ψ) :=
  not_subadditive_stateStabilizerNullity_of_pos Nat.one_pos hψ

end CompositionNonSubadditivity

end Papers.arxiv_2103_09999
