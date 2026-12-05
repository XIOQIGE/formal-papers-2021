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

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stabilizer Extent and the Stabilizer-Extent $T$-Count Lower Bound

Formalization of Appendix B.4 (``, Definition `` and
Theorem ``) of Jiaqing Jiang and Xin Wang, *"Lower bound for the T count via
unitary stabilizer nullity"*, `arXiv:2103.09999v2`:

1. **Stabilizer decompositions and stabilizer extent** (`IsStabilizerDecomposition`,
   `stabilizerExtent`): $\xi(|\psi\rangle) = \inf \{ \|c\|_1^2 : |\psi\rangle = \sum_{\alpha=1}^k
   c_\alpha |\phi_\alpha\rangle,\; |\phi_\alpha\rangle \in \mathrm{Stab}_n \}$, non-emptiness via
   computational-basis stabilizer decompositions, lower bound $\xi(|\psi\rangle) \ge 1$ on
   normalized states, characterization $\xi(|\psi\rangle) = 1$ on stabilizer states, and Clifford
   invariance.
2. **Exact stabilizer extent of $|T\rangle$** (`stabilizerExtent_tState`,
   `one_lt_stabilizerExtent_tState`, `log_stabilizerExtent_tState_pos`):
   $\xi(|T\rangle) = 4 - 2\sqrt{2} = \sec^2(\pi/8) > 1$, proved under standard Lean axioms via the
   optimal two-term Clifford decomposition $T = c_1 I + c_2 S$ and the Pauli-expectation overlap
   bound $|\langle T | \phi \rangle|^2 \le (2 + \sqrt{2}) / 4$ across all single-qubit stabilizer
   states $|\phi\rangle$.
3. **Beverland et al. stabilizer-extent lower bound for $T$-count**
   (`multiQubitProductState`, `isStabilizerState_multiQubitProductState`,
   `stabilizerExtent_log_div_le_tCount`, `stabilizerExtent_log_div_le_tCount_product`,
   `stabilizerExtent_logb_div_le_tCount_product`):
   $t(U) \ge \log \xi(U(|\psi_1\rangle \otimes \cdots \otimes |\psi_n\rangle)) / \log
   \xi(|T\rangle)$
   for all single-qubit stabilizer states $|\psi_1\rangle, \dots, |\psi_n\rangle$ (and more
   generally for arbitrary $n$-qubit stabilizer states $|\psi\rangle$), together with a tight
   multi-qubit non-vacuity witness (`stabilizerExtent_twoQubit_tGate_tight`).

## Main declarations

- `Papers.arxiv_2103_09999.IsStabilizerDecomposition`,
  `Papers.arxiv_2103_09999.stabilizerExtent`,
  `Papers.arxiv_2103_09999.multiQubitProductState`:
  stabilizer decompositions, stabilizer extent $\xi(|\psi\rangle)$, and $n$-fold single-qubit
  product states $|\psi_1\rangle \cdots |\psi_n\rangle$.
- `Papers.arxiv_2103_09999.stabilizerExtent_eq_one_of_isStabilizerState`,
  `Papers.arxiv_2103_09999.stabilizerExtent_matAction_clifford`,
  `Papers.arxiv_2103_09999.stabilizerExtent_tState`,
  `Papers.arxiv_2103_09999.one_lt_stabilizerExtent_tState`:
  stabilizer-state normalization, Clifford invariance, and exact magic-state extent
  $\xi(|T\rangle) = 4 - 2\sqrt{2}$.
- `Papers.arxiv_2103_09999.stabilizerExtent_log_div_le_tCount`,
  `Papers.arxiv_2103_09999.stabilizerExtent_log_div_le_tCount_product`,
  `Papers.arxiv_2103_09999.stabilizerExtent_logb_div_le_tCount_product`,
  `Papers.arxiv_2103_09999.stabilizerExtent_twoQubit_tGate_tight`:
  Theorem `` and concrete $2$-qubit non-vacuity witness.

## Source correspondence

- `final-version-0202.tex` (`arXiv:2103.09999v2`, Appendix B.4,
  ``):
  - ``: `IsStabilizerDecomposition`, `stabilizerExtent`.
  - ``: `multiQubitProductState`, `stabilizerExtent_tState`,
    `stabilizerExtent_log_div_le_tCount_product`, `stabilizerExtent_logb_div_le_tCount_product`,
    `stabilizerExtent_log_div_le_tCount`.
-/

public section

open scoped ComplexOrder InnerProductSpace Kronecker Matrix
open PaperLib PaperLib.QuantumInformation

namespace Papers.arxiv_2103_09999

section StabilizerExtentBasic

/-- Predicate asserting that `(c, φ)` is a finite `k`-term stabilizer decomposition of
`ψ : QubitSpace n`, i.e., each `φ α` is an `n`-qubit stabilizer state and
`ψ = ∑ α : Fin k, c α • φ α`. -/
@[expose]
def IsStabilizerDecomposition {n : ℕ} (ψ : QubitSpace n) (k : ℕ)
    (c : Fin k → ℂ) (φ : Fin k → QubitSpace n) : Prop :=
  (∀ α : Fin k, IsStabilizerState (φ α)) ∧ ψ = ∑ α : Fin k, c α • φ α

private def stabilizerExtentSet {n : ℕ} (ψ : QubitSpace n) : Set ℝ :=
  {r : ℝ | ∃ (k : ℕ) (c : Fin k → ℂ) (φ : Fin k → QubitSpace n),
    IsStabilizerDecomposition ψ k c φ ∧ r = (∑ α : Fin k, ‖c α‖) ^ 2}

/-- Stabilizer extent $\xi(|\psi\rangle) = \inf \{ (\sum_{\alpha=1}^k |c_\alpha|)^2 :
|\psi\rangle = \sum_{\alpha=1}^k c_\alpha |\phi_\alpha\rangle \}$ of an $n$-qubit pure state
`ψ : QubitSpace n` (``). -/
noncomputable def stabilizerExtent {n : ℕ} (ψ : QubitSpace n) : ℝ :=
  sInf (stabilizerExtentSet ψ)

/-- Definitional characterization of `stabilizerExtent`. -/
theorem stabilizerExtent_def {n : ℕ} (ψ : QubitSpace n) :
    stabilizerExtent ψ =
      sInf {r : ℝ | ∃ (k : ℕ) (c : Fin k → ℂ) (φ : Fin k → QubitSpace n),
        IsStabilizerDecomposition ψ k c φ ∧ r = (∑ α : Fin k, ‖c α‖) ^ 2} := by rfl

/-- Every computational basis vector `ket x` is an $n$-qubit stabilizer state. -/
theorem isStabilizerState_ket {n : ℕ} (x : Fin n → Bool) : IsStabilizerState (ket x) := by
  let u : Fin n → Fin 4 := fun i ↦ if x i then 1 else 0
  refine ⟨pauliStringUnitary u, pauliStringUnitary_mem_cliffordGroup u, ?_⟩
  ext y
  rw [ket_apply, coe_pauliStringUnitary, matAction_apply, Finset.sum_eq_single (fun _ ↦ false)]
  · simp only [ketZero_apply, ↓reduceIte, mul_one, pauliStringMat_apply]
    by_cases hyx : y = x
    · subst hyx
      simp only [↓reduceIte]
      exact (Finset.prod_eq_one fun i _ ↦ by by_cases hyi : y i <;> simp [u, hyi]).symm
    · simp only [hyx, ↓reduceIte]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hyx
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      cases hxi : x i <;> cases hyi : y i <;> simp [u, hxi, hyi] at hi ⊢
  · intro z _ hz
    simp [ketZero_apply, hz]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- Every state `ψ : QubitSpace n` admits an explicit `(2 ^ n)`-term computational-basis stabilizer
decomposition. -/
theorem exists_isStabilizerDecomposition {n : ℕ} (ψ : QubitSpace n) :
    ∃ (k : ℕ) (c : Fin k → ℂ) (φ : Fin k → QubitSpace n),
      IsStabilizerDecomposition ψ k c φ := by
  let e : Fin (2 ^ n) ≃ (Fin n → Bool) :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool])).symm
  refine ⟨2 ^ n, fun α ↦ ψ.ofLp (e α), fun α ↦ ket (e α), fun α ↦ isStabilizerState_ket (e α), ?_⟩
  ext y
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  have hsum : (∑ α : Fin (2 ^ n), (ψ.ofLp (e α) • ket (e α)).ofLp y) =
      ∑ x : Fin n → Bool, (ψ.ofLp x • ket x).ofLp y :=
    Equiv.sum_comp e fun x ↦ (ψ.ofLp x • ket x).ofLp y
  rw [hsum, Finset.sum_eq_single y]
  · simp
  · intro x _ hxy
    simp [Ne.symm hxy]
  · intro hmem
    exact absurd (Finset.mem_univ y) hmem

private lemma stabilizerExtentSet_bddBelow {n : ℕ} (ψ : QubitSpace n) :
    BddBelow (stabilizerExtentSet ψ) := by
  refine ⟨0, ?_⟩
  rintro r ⟨_, _, _, _, rfl⟩
  exact sq_nonneg _

private lemma stabilizerExtentSet_nonempty {n : ℕ} (ψ : QubitSpace n) :
    (stabilizerExtentSet ψ).Nonempty := by
  obtain ⟨k, c, φ, hdecomp⟩ := exists_isStabilizerDecomposition ψ
  exact ⟨(∑ α : Fin k, ‖c α‖) ^ 2, k, c, φ, hdecomp, rfl⟩

/-- Any stabilizer decomposition `(k, c, φ)` of `ψ` bounds `stabilizerExtent ψ` above by
`(∑ α, ‖c α‖) ^ 2`. -/
theorem stabilizerExtent_le_of_isStabilizerDecomposition {n : ℕ} {ψ : QubitSpace n}
    {k : ℕ} {c : Fin k → ℂ} {φ : Fin k → QubitSpace n}
    (h : IsStabilizerDecomposition ψ k c φ) :
    stabilizerExtent ψ ≤ (∑ α : Fin k, ‖c α‖) ^ 2 :=
  csInf_le (stabilizerExtentSet_bddBelow ψ) ⟨k, c, φ, h, rfl⟩

private lemma le_stabilizerExtent_of_forall {n : ℕ} {ψ : QubitSpace n} {b : ℝ}
    (hb : ∀ (k : ℕ) (c : Fin k → ℂ) (φ : Fin k → QubitSpace n),
      IsStabilizerDecomposition ψ k c φ → b ≤ (∑ α : Fin k, ‖c α‖) ^ 2) :
    b ≤ stabilizerExtent ψ := by
  refine le_csInf (stabilizerExtentSet_nonempty ψ) ?_
  rintro r ⟨k, c, φ, hdecomp, rfl⟩
  exact hb k c φ hdecomp

/-- Stabilizer extent is always nonnegative. -/
theorem stabilizerExtent_nonneg {n : ℕ} (ψ : QubitSpace n) : 0 ≤ stabilizerExtent ψ :=
  le_stabilizerExtent_of_forall fun _ _ _ _ ↦ sq_nonneg _

/-- Every normalized state `ψ` satisfies `1 ≤ stabilizerExtent ψ`. -/
theorem stabilizerExtent_ge_one_of_isNormalizedState {n : ℕ} {ψ : QubitSpace n}
    (hψ : IsNormalizedState ψ) : 1 ≤ stabilizerExtent ψ := by
  rw [isNormalizedState_iff] at hψ
  refine le_stabilizerExtent_of_forall fun k c φ ⟨hφ, hsum⟩ ↦ ?_
  have h1 : (1 : ℝ) ≤ ∑ α : Fin k, ‖c α‖ := by
    calc (1 : ℝ) = ‖ψ‖ := hψ.symm
      _ = ‖∑ α : Fin k, c α • φ α‖ := by rw [hsum]
      _ ≤ ∑ α : Fin k, ‖c α • φ α‖ := norm_sum_le _ _
      _ = ∑ α : Fin k, ‖c α‖ := by
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          have hnorm : ‖φ α‖ = 1 := (isNormalizedState_iff (φ α)).mp (hφ α).isNormalizedState
          rw [norm_smul, hnorm, mul_one]
  nlinarith

/-- Every stabilizer state has stabilizer extent equal to `1`. -/
theorem stabilizerExtent_eq_one_of_isStabilizerState {n : ℕ} {ψ : QubitSpace n}
    (hψ : IsStabilizerState ψ) : stabilizerExtent ψ = 1 := by
  refine le_antisymm ?_ (stabilizerExtent_ge_one_of_isNormalizedState hψ.isNormalizedState)
  have hdecomp : IsStabilizerDecomposition ψ 1 (fun _ ↦ 1) (fun _ ↦ ψ) :=
    ⟨fun _ ↦ hψ, by simp⟩
  simpa using stabilizerExtent_le_of_isStabilizerDecomposition hdecomp

private lemma stabilizerExtent_matAction_clifford_le {n : ℕ}
    {C : Matrix.unitaryGroup (Fin n → Bool) ℂ} (hC : C ∈ cliffordGroup n) (ψ : QubitSpace n) :
    stabilizerExtent (matAction C.1 ψ) ≤ stabilizerExtent ψ := by
  refine le_stabilizerExtent_of_forall fun k c φ ⟨hφ, hsum⟩ ↦ ?_
  refine stabilizerExtent_le_of_isStabilizerDecomposition
    (k := k) (c := c) (φ := fun α ↦ matAction C.1 (φ α)) ⟨?_, ?_⟩
  · exact fun α ↦ (hφ α).matAction_mem_cliffordGroup hC
  · rw [hsum, map_sum]
    exact Finset.sum_congr rfl fun α _ ↦ map_smul (matAction C.1) (c α) (φ α)

/-- Stabilizer extent is invariant under Clifford unitaries:
$\xi(C|\psi\rangle) = \xi(|\psi\rangle)$ for all $C \in \mathcal{C}_n$. -/
theorem stabilizerExtent_matAction_clifford {n : ℕ}
    {C : Matrix.unitaryGroup (Fin n → Bool) ℂ} (hC : C ∈ cliffordGroup n) (ψ : QubitSpace n) :
    stabilizerExtent (matAction C.1 ψ) = stabilizerExtent ψ := by
  refine le_antisymm (stabilizerExtent_matAction_clifford_le hC ψ) ?_
  have hinv : matAction (C⁻¹).1 (matAction C.1 ψ) = ψ := by
    have hc : (C⁻¹).1 * C.1 = 1 := congrArg Subtype.val (inv_mul_cancel C)
    rw [← LinearMap.comp_apply, ← matAction_mul, hc, matAction_one, LinearMap.id_apply]
  calc stabilizerExtent ψ
      = stabilizerExtent (matAction (C⁻¹).1 (matAction C.1 ψ)) := by rw [hinv]
    _ ≤ stabilizerExtent (matAction C.1 ψ) :=
        stabilizerExtent_matAction_clifford_le ((cliffordGroup n).inv_mem hC) _

/-- Tensor product of two stabilizer states is a stabilizer state. -/
theorem IsStabilizerState.tensorKet {n m : ℕ} {ψ : QubitSpace n} {φ : QubitSpace m}
    (hψ : IsStabilizerState ψ) (hφ : IsStabilizerState φ) :
    IsStabilizerState (QuantumInformation.tensorKet ψ φ) := by
  obtain ⟨C₁, hC₁, rfl⟩ := hψ
  obtain ⟨C₂, hC₂, rfl⟩ := hφ
  refine ⟨⟨tensorMat C₁.1 C₂.1, tensorMat_mem_unitaryGroup C₁.2 C₂.2⟩,
    tensorMat_mem_cliffordGroup hC₁ hC₂, ?_⟩
  have hzero : QuantumInformation.tensorKet (ketZero n) (ketZero m) = ketZero (n + m) := by
    rw [ketZero_def, ketZero_def, ketZero_def, tensorKet_ket]
    congr 1
    ext k
    exact Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) k
  change QuantumInformation.tensorKet (matAction C₁.1 (ketZero n)) (matAction C₂.1 (ketZero m)) =
    matAction (tensorMat C₁.1 C₂.1) (ketZero (n + m))
  rw [← hzero, matAction_tensorMat_tensorKet]

/-- Multi-qubit product state $|\psi_1\rangle \otimes \cdots \otimes |\psi_n\rangle \in
\mathrm{QubitSpace}(n)$ assembled from $n$ single-qubit states `ψ : Fin n → QubitSpace 1`. -/
def multiQubitProductState {n : ℕ} (ψ : Fin n → QubitSpace 1) : QubitSpace n :=
  WithLp.toLp 2 fun x ↦ ∏ i : Fin n, (ψ i).ofLp (fun _ ↦ x i)

@[simp, grind =]
lemma multiQubitProductState_apply {n : ℕ} (ψ : Fin n → QubitSpace 1) (x : Fin n → Bool) :
    (multiQubitProductState ψ).ofLp x = ∏ i : Fin n, (ψ i).ofLp (fun _ ↦ x i) := by rfl

/-- The $n$-fold product of single-qubit stabilizer states is an $n$-qubit stabilizer state. -/
theorem isStabilizerState_multiQubitProductState {n : ℕ} {ψ : Fin n → QubitSpace 1}
    (hψ : ∀ i : Fin n, IsStabilizerState (ψ i)) :
    IsStabilizerState (multiQubitProductState ψ) := by
  induction n with
  | zero =>
    have h0 : multiQubitProductState ψ = ketZero 0 := by
      ext x
      rw [multiQubitProductState_apply, ketZero_apply, Subsingleton.elim x (fun _ ↦ false)]
      simp
    rw [h0]
    exact isStabilizerState_ketZero 0
  | succ n ih =>
    let ψ_init : Fin n → QubitSpace 1 := fun i ↦ ψ (Fin.castAdd 1 i)
    let ψ_last : QubitSpace 1 := ψ (Fin.natAdd n 0)
    have hsplit : multiQubitProductState ψ =
        QuantumInformation.tensorKet (multiQubitProductState ψ_init) ψ_last := by
      ext x
      rw [multiQubitProductState_apply, tensorKet_apply, multiQubitProductState_apply,
        Fin.prod_univ_add, Fin.prod_univ_one]
      have harg : (fun _ : Fin 1 ↦ x (Fin.natAdd n 0)) = fun j : Fin 1 ↦ x (Fin.natAdd n j) :=
        funext fun j ↦ by rw [Fin.fin_one_eq_zero j]
      rw [harg]
    rw [hsplit]
    exact IsStabilizerState.tensorKet (ih fun i ↦ hψ (Fin.castAdd 1 i)) (hψ (Fin.natAdd n 0))

end StabilizerExtentBasic

section TStateExtent

private noncomputable def tCombC1 : ℂ :=
  (Complex.exp (Complex.I * Real.pi / 4) - Complex.I) / (1 - Complex.I)

private noncomputable def tCombC2 : ℂ :=
  (1 - Complex.exp (Complex.I * Real.pi / 4)) / (1 - Complex.I)

private lemma one_sub_I_ne_zero : (1 - Complex.I : ℂ) ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp at him

private lemma tCombC1_add_tCombC2 : tCombC1 + tCombC2 = 1 := by
  rw [tCombC1, tCombC2, ← add_div,
    show (Complex.exp (Complex.I * Real.pi / 4) - Complex.I) +
        (1 - Complex.exp (Complex.I * Real.pi / 4)) = 1 - Complex.I by ring,
    div_self one_sub_I_ne_zero]

private lemma tCombC1_add_mul_I :
    tCombC1 + tCombC2 * Complex.I = Complex.exp (Complex.I * Real.pi / 4) := by
  rw [tCombC1, tCombC2, div_mul_eq_mul_div, ← add_div,
    show (Complex.exp (Complex.I * Real.pi / 4) - Complex.I) +
        (1 - Complex.exp (Complex.I * Real.pi / 4)) * Complex.I =
      Complex.exp (Complex.I * Real.pi / 4) * (1 - Complex.I) by ring,
    mul_div_cancel_right₀ _ one_sub_I_ne_zero]

private lemma tGateMat_eq_comb_phaseSMat :
    tGateMat = tCombC1 • (1 : Matrix Bool Bool ℂ) + tCombC2 • phaseSMat := by
  ext b c
  cases b <;> cases c <;>
    simp [tCombC1_add_tCombC2, tCombC1_add_mul_I]

private lemma exp_I_pi_div_four_eq :
    Complex.exp (Complex.I * Real.pi / 4) =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I := by
  rw [show Complex.I * Real.pi / 4 = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_four, Real.sin_pi_div_four]

private lemma norm_tCombC1_sq : ‖tCombC1‖ ^ 2 = (2 - Real.sqrt 2) / 2 := by
  rw [tCombC1, norm_div, div_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    exp_I_pi_div_four_eq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.one_re, Complex.one_im]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  linarith

private lemma norm_tCombC2_sq : ‖tCombC2‖ ^ 2 = (2 - Real.sqrt 2) / 2 := by
  rw [tCombC2, norm_div, div_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    exp_I_pi_div_four_eq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.one_re, Complex.one_im]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  linarith

private lemma norm_tComb_sum_sq : (‖tCombC1‖ + ‖tCombC2‖) ^ 2 = 4 - 2 * Real.sqrt 2 := by
  have heq : ‖tCombC1‖ = ‖tCombC2‖ := by
    have hsq : ‖tCombC1‖ ^ 2 = ‖tCombC2‖ ^ 2 := norm_tCombC1_sq.trans norm_tCombC2_sq.symm
    nlinarith [norm_nonneg tCombC1, norm_nonneg tCombC2]
  rw [heq]
  have h2 := norm_tCombC2_sq
  linarith

private lemma qubitEmbedMat_smul_add {n : ℕ} (j : Fin n) (a b : ℂ)
    (A B : Matrix Bool Bool ℂ) :
    qubitEmbedMat j (a • A + b • B) = a • qubitEmbedMat j A + b • qubitEmbedMat j B := by
  ext x y
  simp only [Matrix.add_apply, Matrix.smul_apply, qubitEmbedMat_apply, smul_eq_mul]
  split_ifs <;> ring

private lemma stabilizerExtent_tState_le :
    stabilizerExtent tState ≤ 4 - 2 * Real.sqrt 2 := by
  let S₀ : Matrix.unitaryGroup (Fin 1 → Bool) ℂ :=
    ⟨qubitEmbedMat 0 phaseSMat, qubitEmbedMat_mem_unitaryGroup 0 phaseSMat_mem_unitaryGroup⟩
  have hS₀ : S₀ ∈ cliffordGroup 1 := qubitEmbedMat_phaseSMat_mem_cliffordGroup 1 0
  let φ : Fin 2 → QubitSpace 1 := ![ketPlus 1, matAction S₀.1 (ketPlus 1)]
  let c : Fin 2 → ℂ := ![tCombC1, tCombC2]
  have hdecomp : IsStabilizerDecomposition tState 2 c φ := by
    refine ⟨fun α ↦ ?_, ?_⟩
    · fin_cases α
      · exact isStabilizerState_ketPlus 1
      · exact (isStabilizerState_ketPlus 1).matAction_mem_cliffordGroup hS₀
    · rw [tState_def, tGateMat_eq_comb_phaseSMat, qubitEmbedMat_smul_add, qubitEmbedMat_one]
      ext x
      simp [Fin.sum_univ_two, c, φ, S₀, matAction_apply, Matrix.one_apply, Finset.mul_sum,
        Finset.sum_add_distrib, add_mul, mul_assoc]
  calc stabilizerExtent tState
      ≤ (∑ α : Fin 2, ‖c α‖) ^ 2 := stabilizerExtent_le_of_isStabilizerDecomposition hdecomp
    _ = 4 - 2 * Real.sqrt 2 := by
        rw [Fin.sum_univ_two]
        exact norm_tComb_sum_sq

private lemma trace_ketProj_mul_ketProj {n : ℕ} (ψ φ : QubitSpace n) :
    ((ketProj ψ * ketProj φ).trace).re = ‖⟪ψ, φ⟫_ℂ‖ ^ 2 := by
  have htr : (ketProj ψ * ketProj φ).trace = ⟪ψ, φ⟫_ℂ * star ⟪ψ, φ⟫_ℂ := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, ketProj_apply,
      PiLp.inner_apply, RCLike.inner_apply, map_sum, map_mul, Complex.star_def, Complex.conj_conj]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
  rw [htr, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private lemma norm_inner_sq_eq_sum_statePauliFun_one (ψ φ : QubitSpace 1) :
    ‖⟪ψ, φ⟫_ℂ‖ ^ 2 =
      (1 / 2 : ℝ) * ∑ a : Fin 4, statePauliFun ψ (fun _ ↦ a) * statePauliFun φ (fun _ ↦ a) := by
  rw [← trace_ketProj_mul_ketProj]
  have hexp := pauli_hs_expansion (ketProj φ)
  have hmul : (ketProj ψ * ketProj φ).trace =
      ((2 : ℂ)⁻¹) * ∑ u : Fin 1 → Fin 4, (statePauliFun φ u : ℂ) * (statePauliFun ψ u : ℂ) := by
    conv_lhs => rw [hexp]
    rw [Matrix.mul_smul, Matrix.trace_smul, pow_one, smul_eq_mul, Finset.mul_sum,
      Matrix.trace_sum]
    congr 1
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm (pauliStringMat u),
      ← statePauliFun_ofReal_eq_trace, ← statePauliFun_ofReal_eq_trace]
  let eqv : Fin 4 ≃ (Fin 1 → Fin 4) := (Equiv.funUnique (Fin 1) (Fin 4)).symm
  have hsum_eq : (∑ u : Fin 1 → Fin 4, (statePauliFun φ u : ℂ) * (statePauliFun ψ u : ℂ)) =
      ∑ a : Fin 4, ((statePauliFun ψ (fun _ ↦ a) * statePauliFun φ (fun _ ↦ a) : ℝ) : ℂ) := by
    rw [← Equiv.sum_comp eqv]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    change (statePauliFun φ (fun _ ↦ a) : ℂ) * (statePauliFun ψ (fun _ ↦ a) : ℂ) = _
    push_cast
    ring
  rw [hmul, hsum_eq, ← Complex.ofReal_sum,
    show ((2 : ℂ)⁻¹) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma statePauliFun_tState_vals :
    statePauliFun tState (fun _ ↦ 0) = 1 ∧
      statePauliFun tState (fun _ ↦ 1) = Real.sqrt 2 / 2 ∧
      statePauliFun tState (fun _ ↦ 2) = Real.sqrt 2 / 2 ∧
      statePauliFun tState (fun _ ↦ 3) = 0 := by
  have h0 : statePauliFun tState (fun _ ↦ 0) = 1 :=
    statePauliFun_zero_of_isNormalizedState isNormalizedState_tState
  let eqv1 : Bool ≃ (Fin 1 → Bool) := (Equiv.funUnique (Fin 1) Bool).symm
  have hcalc (a : Fin 4) :
      statePauliFun tState (fun _ ↦ a) =
        (∑ b : Bool, ∑ c : Bool,
          tState.ofLp (fun _ ↦ b) * star (tState.ofLp (fun _ ↦ c)) * pauliSingleMat a c b).re := by
    rw [statePauliFun_def, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, ketProj_apply, pauliStringMat_apply,
      Fin.prod_univ_one]
    congr 1
    rw [← Equiv.sum_comp eqv1]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← Equiv.sum_comp eqv1]
    rfl
  have htf : tState.ofLp (fun _ ↦ false) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    simp [tState_apply]
  have htt : tState.ofLp (fun _ ↦ true) = (1 + Complex.I) / 2 := by
    simp only [tState_apply, ↓reduceIte, exp_I_pi_div_four_eq]
    have h2ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
    push_cast
    calc ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
            (((Real.sqrt 2 : ℝ) : ℂ) / 2 + ((Real.sqrt 2 : ℝ) : ℂ) / 2 * Complex.I)
        = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)) * ((1 + Complex.I) / 2) := by ring
      _ = (1 + Complex.I) / 2 := by rw [inv_mul_cancel₀ h2ne, one_mul]
  have hinv_re : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹).re = Real.sqrt 2 / 2 := by
    rw [← Complex.ofReal_inv, Complex.ofReal_re]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    field_simp [hne]
    nlinarith
  have hinv_im : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹).im = 0 := by
    rw [← Complex.ofReal_inv, Complex.ofReal_im]
  have htf_star : star (tState.ofLp (fun _ ↦ false)) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    rw [htf, Complex.star_def, map_inv₀, Complex.conj_ofReal]
  have htt_star : star (tState.ofLp (fun _ ↦ true)) = (1 - Complex.I) / 2 := by
    rw [htt, Complex.star_def, map_div₀, map_add, map_one, Complex.conj_I, map_ofNat]
    ring
  refine ⟨h0, ?_, ?_, ?_⟩
  · rw [hcalc 1, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool, htf_star, htt_star, htf, htt,
      pauliSingleMat_one_false_false, pauliSingleMat_one_false_true,
      pauliSingleMat_one_true_false, pauliSingleMat_one_true_true]
    norm_num [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re,
      Complex.div_ofNat_im, hinv_re, hinv_im]
    ring
  · rw [hcalc 2, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool, htf_star, htt_star, htf, htt,
      pauliSingleMat_two_false_false, pauliSingleMat_two_false_true,
      pauliSingleMat_two_true_false, pauliSingleMat_two_true_true]
    norm_num [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re,
      Complex.div_ofNat_im, hinv_re, hinv_im]
    ring
  · rw [hcalc 3, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool, htf_star, htt_star, htf, htt,
      pauliSingleMat_three_false_false, pauliSingleMat_three_false_true,
      pauliSingleMat_three_true_false, pauliSingleMat_three_true_true]
    norm_num [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re,
      Complex.div_ofNat_im, hinv_re, hinv_im]
    nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private lemma norm_inner_tState_sq_le_of_isStabilizerState {φ : QubitSpace 1}
    (hφ : IsStabilizerState φ) :
    ‖⟪tState, φ⟫_ℂ‖ ^ 2 ≤ (2 + Real.sqrt 2) / 4 := by
  have hφ_norm : IsNormalizedState φ := hφ.isNormalizedState
  have hφ0 : statePauliFun φ (fun _ ↦ 0) = 1 := statePauliFun_zero_of_isNormalizedState hφ_norm
  have hself : statePauliFun φ (fun _ ↦ 1) ^ 2 + statePauliFun φ (fun _ ↦ 2) ^ 2 +
      statePauliFun φ (fun _ ↦ 3) ^ 2 = 1 := by
    have hp := norm_inner_sq_eq_sum_statePauliFun_one φ φ
    have hnorm1 : ‖⟪φ, φ⟫_ℂ‖ ^ 2 = 1 := by
      have hn : ‖φ‖ = 1 := (isNormalizedState_iff φ).mp hφ_norm
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
      simp [hn]
    rw [hnorm1, Fin.sum_univ_four, hφ0] at hp
    linarith
  have hcard : statePauliOneCount φ = 2 := by
    rw [statePauliOneCount_eq_natCard_pauliStabilizer hφ_norm, hφ.natCard_pauliStabilizer]
    rfl
  let S := Finset.univ.filter fun u : Fin 1 → Fin 4 ↦
    statePauliFun φ u = 1 ∨ statePauliFun φ u = -1
  have hcard_gt : 1 < S.card := by
    rw [← statePauliOneCount_def]
    omega
  obtain ⟨u, huS, hu_ne⟩ := Finset.exists_mem_ne hcard_gt (0 : Fin 1 → Fin 4)
  have hu_eq : u = fun _ ↦ u 0 := funext fun i ↦ by rw [Fin.fin_one_eq_zero i]
  have hu0_ne : u 0 ≠ 0 := fun h0 ↦ hu_ne (hu_eq.trans (funext fun _ ↦ h0))
  have hu_pm : statePauliFun φ (fun _ ↦ u 0) = 1 ∨ statePauliFun φ (fun _ ↦ u 0) = -1 := by
    rw [← hu_eq]
    exact (Finset.mem_filter.mp huS).2
  have hu_sq : statePauliFun φ (fun _ ↦ u 0) ^ 2 = 1 := by
    rcases hu_pm with h | h <;> rw [h] <;> norm_num
  obtain ⟨hT0, hT1, hT2, hT3⟩ := statePauliFun_tState_vals
  rw [norm_inner_sq_eq_sum_statePauliFun_one tState φ, Fin.sum_univ_four, hT0, hT1, hT2, hT3, hφ0]
  have hsqrt_pos : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  set p1 := statePauliFun φ (fun _ ↦ 1)
  set p2 := statePauliFun φ (fun _ ↦ 2)
  set p3 := statePauliFun φ (fun _ ↦ 3)
  have ha4 : u 0 = 0 ∨ u 0 = 1 ∨ u 0 = 2 ∨ u 0 = 3 := by
    rcases hu0 : u 0 with ⟨_ | _ | _ | _ | _, hlt⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
    · omega
  rcases ha4 with h0 | h1 | h2 | h3
  · exact absurd h0 hu0_ne
  · rw [h1] at hu_pm hu_sq
    change p1 = 1 ∨ p1 = -1 at hu_pm
    change p1 ^ 2 = 1 at hu_sq
    have hp2 : p2 = 0 := by nlinarith [sq_nonneg p2, sq_nonneg p3]
    have hp3 : p3 = 0 := by nlinarith [sq_nonneg p2, sq_nonneg p3]
    rw [hp2, hp3]
    rcases hu_pm with hp1 | hp1
    · change (1 / 2 : ℝ) * (1 * 1 + Real.sqrt 2 / 2 * p1 + Real.sqrt 2 / 2 * 0 + 0 * 0) ≤ _
      rw [hp1]; linarith
    · change (1 / 2 : ℝ) * (1 * 1 + Real.sqrt 2 / 2 * p1 + Real.sqrt 2 / 2 * 0 + 0 * 0) ≤ _
      rw [hp1]; linarith
  · rw [h2] at hu_pm hu_sq
    change p2 = 1 ∨ p2 = -1 at hu_pm
    change p2 ^ 2 = 1 at hu_sq
    have hp1 : p1 = 0 := by nlinarith [sq_nonneg p1, sq_nonneg p3]
    have hp3 : p3 = 0 := by nlinarith [sq_nonneg p1, sq_nonneg p3]
    rw [hp1, hp3]
    rcases hu_pm with hp2 | hp2
    · change (1 / 2 : ℝ) * (1 * 1 + Real.sqrt 2 / 2 * 0 + Real.sqrt 2 / 2 * p2 + 0 * 0) ≤ _
      rw [hp2]; linarith
    · change (1 / 2 : ℝ) * (1 * 1 + Real.sqrt 2 / 2 * 0 + Real.sqrt 2 / 2 * p2 + 0 * 0) ≤ _
      rw [hp2]; linarith
  · rw [h3] at hu_sq
    change p3 ^ 2 = 1 at hu_sq
    have hp1 : p1 = 0 := by nlinarith [sq_nonneg p1, sq_nonneg p2]
    have hp2 : p2 = 0 := by nlinarith [sq_nonneg p1, sq_nonneg p2]
    rw [hp1, hp2]
    linarith

/-- Exact stabilizer extent of the single-qubit magic state $|T\rangle$:
$\xi(|T\rangle) = 4 - 2\sqrt{2}$. -/
theorem stabilizerExtent_tState : stabilizerExtent tState = 4 - 2 * Real.sqrt 2 := by
  refine le_antisymm stabilizerExtent_tState_le ?_
  refine le_stabilizerExtent_of_forall fun k c φ ⟨hφ, hsum⟩ ↦ ?_
  have hT_norm : ‖tState‖ = 1 := (isNormalizedState_iff tState).mp isNormalizedState_tState
  have h1 : (1 : ℝ) ≤ Real.sqrt ((2 + Real.sqrt 2) / 4) * ∑ α : Fin k, ‖c α‖ := by
    calc (1 : ℝ) = ‖(1 : ℂ)‖ := by norm_num
      _ = ‖⟪tState, tState⟫_ℂ‖ := by
          rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hT_norm]
          norm_num
      _ = ‖∑ α : Fin k, c α * ⟪tState, φ α⟫_ℂ‖ := by
          nth_rw 2 [hsum]
          rw [inner_sum]
          congr 1
          exact Finset.sum_congr rfl fun α _ ↦ inner_smul_right _ _ _
      _ ≤ ∑ α : Fin k, ‖c α * ⟪tState, φ α⟫_ℂ‖ := norm_sum_le _ _
      _ = ∑ α : Fin k, ‖c α‖ * ‖⟪tState, φ α⟫_ℂ‖ := by
          exact Finset.sum_congr rfl fun α _ ↦ norm_mul _ _
      _ ≤ ∑ α : Fin k, ‖c α‖ * Real.sqrt ((2 + Real.sqrt 2) / 4) := by
          refine Finset.sum_le_sum fun α _ ↦ mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          rw [← Real.sqrt_sq (norm_nonneg _)]
          exact Real.sqrt_le_sqrt (norm_inner_tState_sq_le_of_isStabilizerState (hφ α))
      _ = Real.sqrt ((2 + Real.sqrt 2) / 4) * ∑ α : Fin k, ‖c α‖ := by
          rw [← Finset.sum_mul, mul_comm]
  have hpos_r : (0 : ℝ) ≤ (2 + Real.sqrt 2) / 4 := by positivity
  have hsq : (1 : ℝ) ≤ ((2 + Real.sqrt 2) / 4) * (∑ α : Fin k, ‖c α‖) ^ 2 := by
    have hmul : 1 ≤ (Real.sqrt ((2 + Real.sqrt 2) / 4) * ∑ α : Fin k, ‖c α‖) ^ 2 := by
      nlinarith
    rwa [mul_pow, Real.sq_sqrt hpos_r] at hmul
  have hrecip : (4 - 2 * Real.sqrt 2) * ((2 + Real.sqrt 2) / 4) = 1 := by
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  have hpos_l : 0 < 4 - 2 * Real.sqrt 2 := by
    have hlt : Real.sqrt 2 < 3 / 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  nlinarith

/-- Strict lower bound `1 < stabilizerExtent tState` ($\xi(|T\rangle) \approx 1.1716 > 1$). -/
theorem one_lt_stabilizerExtent_tState : 1 < stabilizerExtent tState := by
  rw [stabilizerExtent_tState]
  have hlt : Real.sqrt 2 < 3 / 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- Positivity of `Real.log (stabilizerExtent tState)`, guarding the denominator of Theorem
``. -/
theorem log_stabilizerExtent_tState_pos : 0 < Real.log (stabilizerExtent tState) :=
  Real.log_pos one_lt_stabilizerExtent_tState

end TStateExtent

section StabilizerExtentLowerBound

private lemma exists_decomposition_of_hasSynthesisCount {n : ℕ}
    {U : Matrix.unitaryGroup (Fin n → Bool) ℂ} {m : ℕ}
    (hU : HasSynthesisCount (cliffordGroup n) (tGateSet n) m U)
    {ψ : QubitSpace n} (hψ : IsStabilizerState ψ) :
    ∃ (k : ℕ) (c : Fin k → ℂ) (φ : Fin k → QubitSpace n),
      IsStabilizerDecomposition (matAction U.1 ψ) k c φ ∧
        (∑ α : Fin k, ‖c α‖) ^ 2 ≤ stabilizerExtent tState ^ m := by
  induction hU with
  | @zero C hC =>
    refine ⟨1, fun _ ↦ 1, fun _ ↦ matAction C.1 ψ,
      ⟨fun _ ↦ hψ.matAction_mem_cliffordGroup hC, by simp⟩, ?_⟩
    simp
  | @succ m g C w _ hw hC ih =>
    obtain ⟨j, rfl⟩ := hw
    obtain ⟨k, c, φ, ⟨hφ, hsum⟩, hbound⟩ := ih
    let Sj : Matrix.unitaryGroup (Fin n → Bool) ℂ :=
      ⟨qubitEmbedMat j phaseSMat, qubitEmbedMat_mem_unitaryGroup j phaseSMat_mem_unitaryGroup⟩
    have hSj : Sj ∈ cliffordGroup n := qubitEmbedMat_phaseSMat_mem_cliffordGroup n j
    have hCSj : C * Sj ∈ cliffordGroup n := (cliffordGroup n).mul_mem hC hSj
    let e : Fin (k + k) ≃ Fin k ⊕ Fin k := finSumFinEquiv.symm
    let c' : Fin (k + k) → ℂ := fun β ↦
      match e β with
      | .inl α => c α * tCombC1
      | .inr α => c α * tCombC2
    let φ' : Fin (k + k) → QubitSpace n := fun β ↦
      match e β with
      | .inl α => matAction C.1 (φ α)
      | .inr α => matAction (C * Sj).1 (φ α)
    refine ⟨k + k, c', φ', ⟨?_, ?_⟩, ?_⟩
    · intro β
      dsimp only [φ']
      rcases e β with α | α
      · exact (hφ α).matAction_mem_cliffordGroup hC
      · exact (hφ α).matAction_mem_cliffordGroup hCSj
    · have hsum_e : (∑ β : Fin (k + k), c' β • φ' β) =
          (∑ α : Fin k, (c α * tCombC1) • matAction C.1 (φ α)) +
            ∑ α : Fin k, (c α * tCombC2) • matAction (C * Sj).1 (φ α) := by
        rw [← Equiv.sum_comp e.symm]
        simp only [c', φ', Equiv.apply_symm_apply, Fintype.sum_sum_type]
      rw [hsum_e]
      have hact_step (χ : QubitSpace n) :
          matAction (C * tGateUnitary j).1 χ =
            tCombC1 • matAction C.1 χ + tCombC2 • matAction (C * Sj).1 χ := by
        have hmat : (C * tGateUnitary j).1 = tCombC1 • C.1 + tCombC2 • (C * Sj).1 := by
          change C.1 * qubitEmbedMat j tGateMat = tCombC1 • C.1 + tCombC2 • (C.1 * Sj.1)
          rw [tGateMat_eq_comb_phaseSMat, qubitEmbedMat_smul_add, qubitEmbedMat_one,
            Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one]
        rw [hmat]
        ext x
        simp [matAction_apply, Finset.mul_sum, Finset.sum_add_distrib, add_mul, mul_assoc]
      have houter : matAction (C * tGateUnitary j * g).1 ψ =
          matAction (C * tGateUnitary j).1 (matAction g.1 ψ) := by
        change matAction ((C * tGateUnitary j).1 * g.1) ψ = _
        rw [matAction_mul, LinearMap.comp_apply]
      rw [houter, hsum, map_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [map_smul, hact_step (φ α), smul_add, smul_smul, smul_smul]
    · have hnorm_sum : (∑ β : Fin (k + k), ‖c' β‖) =
          (‖tCombC1‖ + ‖tCombC2‖) * ∑ α : Fin k, ‖c α‖ := by
        rw [← Equiv.sum_comp e.symm]
        simp only [c', Equiv.apply_symm_apply, Fintype.sum_sum_type, norm_mul, ← Finset.sum_mul]
        ring
      calc (∑ β : Fin (k + k), ‖c' β‖) ^ 2
          = stabilizerExtent tState * (∑ α : Fin k, ‖c α‖) ^ 2 := by
              rw [hnorm_sum, mul_pow, norm_tComb_sum_sq, ← stabilizerExtent_tState]
        _ ≤ stabilizerExtent tState * stabilizerExtent tState ^ m :=
              mul_le_mul_of_nonneg_left hbound (stabilizerExtent_nonneg tState)
        _ = stabilizerExtent tState ^ (m + 1) := (pow_succ' _ _).symm

/-- Exponential stabilizer-extent upper bound for Clifford+$T$ realizations: if `U` has
`(cliffordGroup n, tGateSet n)`-synthesis count `m` and `ψ` is an `n`-qubit stabilizer state, then
$\xi(U|\psi\rangle) \le \xi(|T\rangle)^m$. -/
theorem stabilizerExtent_matAction_le_pow_of_hasSynthesisCount {n : ℕ}
    {U : Matrix.unitaryGroup (Fin n → Bool) ℂ} {m : ℕ}
    (hU : HasSynthesisCount (cliffordGroup n) (tGateSet n) m U)
    {ψ : QubitSpace n} (hψ : IsStabilizerState ψ) :
    stabilizerExtent (matAction U.1 ψ) ≤ stabilizerExtent tState ^ m := by
  obtain ⟨k, c, φ, hdecomp, hbound⟩ := exists_decomposition_of_hasSynthesisCount hU hψ
  exact (stabilizerExtent_le_of_isStabilizerDecomposition hdecomp).trans hbound

/-- Stabilizer-extent lower bound for $T$-count on arbitrary $n$-qubit stabilizer inputs:
$t(U) \ge \log \xi(U|\psi\rangle) / \log \xi(|T\rangle)$ in `WithTop ℝ`. -/
theorem stabilizerExtent_log_div_le_tCount {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ)
    {ψ : QubitSpace n} (hψ : IsStabilizerState ψ) :
    ((Real.log (stabilizerExtent (matAction U.1 ψ)) /
        Real.log (stabilizerExtent tState) : ℝ) : WithTop ℝ) ≤
      (tCount U).map Nat.cast := by
  cases h : tCount U with
  | top => simp
  | coe m =>
    rw [WithTop.map_coe, WithTop.coe_le_coe, div_le_iff₀ log_stabilizerExtent_tState_pos]
    have hU := exists_hasSynthesisCount_of_gateSynthesisCount_eq_coe h
    have hext_le := stabilizerExtent_matAction_le_pow_of_hasSynthesisCount hU hψ
    have hpos : 0 < stabilizerExtent (matAction U.1 ψ) := by
      have hge1 : 1 ≤ stabilizerExtent (matAction U.1 ψ) :=
        stabilizerExtent_ge_one_of_isNormalizedState
          (isNormalizedState_matAction_of_mem_unitaryGroup U.2 hψ.isNormalizedState)
      linarith
    calc Real.log (stabilizerExtent (matAction U.1 ψ))
        ≤ Real.log (stabilizerExtent tState ^ m) := Real.log_le_log hpos hext_le
      _ = (m : ℝ) * Real.log (stabilizerExtent tState) := Real.log_pow _ m

/-- Beverland et al. stabilizer-extent lower bound for $T$-count on single-qubit product stabilizer
inputs (``): for any $n$-qubit unitary `U` and single-qubit stabilizer states
`ψ 0, ..., ψ (n - 1)`,
$$t(U) \ge \frac{\log \xi(U(|\psi_1\rangle \cdots |\psi_n\rangle))}{\log \xi(|T\rangle)}.$$ -/
theorem stabilizerExtent_log_div_le_tCount_product {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (ψ : Fin n → QubitSpace 1) (hψ : ∀ i : Fin n, IsStabilizerState (ψ i)) :
    ((Real.log (stabilizerExtent (matAction U.1 (multiQubitProductState ψ))) /
        Real.log (stabilizerExtent tState) : ℝ) : WithTop ℝ) ≤
      (tCount U).map Nat.cast :=
  stabilizerExtent_log_div_le_tCount U (isStabilizerState_multiQubitProductState hψ)

/-- Base-$2$ logarithm formulation of Theorem ``:
$t(U) \ge \log_2 \xi(U(|\psi_1\rangle \otimes \cdots \otimes |\psi_n\rangle)) /
\log_2 \xi(|T\rangle)$. -/
theorem stabilizerExtent_logb_div_le_tCount_product {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (ψ : Fin n → QubitSpace 1) (hψ : ∀ i : Fin n, IsStabilizerState (ψ i)) :
    ((Real.logb 2 (stabilizerExtent (matAction U.1 (multiQubitProductState ψ))) /
        Real.logb 2 (stabilizerExtent tState) : ℝ) : WithTop ℝ) ≤
      (tCount U).map Nat.cast := by
  have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hratio :
      Real.logb 2 (stabilizerExtent (matAction U.1 (multiQubitProductState ψ))) /
          Real.logb 2 (stabilizerExtent tState) =
        Real.log (stabilizerExtent (matAction U.1 (multiQubitProductState ψ))) /
          Real.log (stabilizerExtent tState) := by
    simp only [Real.logb]
    exact div_div_div_cancel_right₀ hlog2_ne _ _
  rw [hratio]
  exact stabilizerExtent_log_div_le_tCount_product U ψ hψ

/-- Non-degenerate $1$-qubit tightness witness for Theorem ``: on $U = T^{(0)}$
and $|\psi_1\rangle = |+\rangle$, the stabilizer-extent lower bound evaluates to $1$ and matches
$t(T^{(0)}) = 1$ with equality. -/
theorem stabilizerExtent_oneQubit_tGate_tight :
    let U : Matrix.unitaryGroup (Fin 1 → Bool) ℂ := tGateUnitary 0
    let ψ : Fin 1 → QubitSpace 1 := fun _ ↦ ketPlus 1
    (∀ i, IsStabilizerState (ψ i)) ∧
      Real.log (stabilizerExtent (matAction U.1 (multiQubitProductState ψ))) /
          Real.log (stabilizerExtent tState) = 1 ∧
      tCount U = (1 : ℕ) := by
  dsimp only
  refine ⟨fun _ ↦ isStabilizerState_ketPlus 1, ?_, tCount_qubitEmbedMat_tGateMat (0 : Fin 1)⟩
  have hprod : multiQubitProductState (fun _ : Fin 1 ↦ ketPlus 1) = ketPlus 1 := by
    ext x
    simp
  have hact : matAction (tGateUnitary (0 : Fin 1)).1 (ketPlus 1) = tState := by
    rw [coe_tGateUnitary, tState_def]
  rw [hprod, hact, div_self (ne_of_gt log_stabilizerExtent_tState_pos)]

/-- Non-degenerate $2$-qubit witness for Theorem ``: on $n = 2$ qubits with
$U = T^{(0)}$ and product stabilizer state $|+\rangle \otimes |0\rangle$, the lower bound is
well-defined and bounded above by $t(T^{(0)}) = 1$. -/
theorem stabilizerExtent_twoQubit_tGate_tight :
    let U : Matrix.unitaryGroup (Fin 2 → Bool) ℂ := tGateUnitary 0
    let ψ : Fin 2 → QubitSpace 1 := ![ketPlus 1, ketZero 1]
    (∀ i, IsStabilizerState (ψ i)) ∧
      ((Real.log (stabilizerExtent (matAction U.1 (multiQubitProductState ψ))) /
          Real.log (stabilizerExtent tState) : ℝ) : WithTop ℝ) ≤ (1 : WithTop ℝ) ∧
      tCount U = (1 : ℕ) := by
  dsimp only
  have hψ : ∀ i : Fin 2, IsStabilizerState (![ketPlus 1, ketZero 1] i) := by
    intro i; fin_cases i
    · exact isStabilizerState_ketPlus 1
    · exact isStabilizerState_ketZero 1
  have ht : tCount (tGateUnitary (0 : Fin 2)) = (1 : WithTop ℕ) :=
    tCount_qubitEmbedMat_tGateMat (0 : Fin 2)
  refine ⟨hψ, ?_, ht⟩
  have hle := stabilizerExtent_log_div_le_tCount_product (tGateUnitary (0 : Fin 2))
    ![ketPlus 1, ketZero 1] hψ
  rw [ht] at hle
  simpa using hle

end StabilizerExtentLowerBound

end Papers.arxiv_2103_09999
