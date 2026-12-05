module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Hubregtsen, Frederik Wilde, Shozab
   Qasim, Jens Eisert, "Single-component gradient rules for variational quantum algorithms",
   arXiv:2106.01388, https://arxiv.org/abs/2106.01388, DOI:
   https://doi.org/10.1088/2058-9565/ac6824. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_01388.TrigStructure
public import CslibFrontier.Foundations.Quantum.Clifford

/-!
# No-Go Result for Forward and Backward Parameter Shift Rules

This module formalizes Section 2 of Thomas Hubregtsen, Frederik Wilde, Shozab Qasim, and
Jens Eisert, *"Single-component gradient rules for variational quantum algorithms"*
(`arXiv:2106.01388`, `main.tex:283-337`):

- `liftFirstQubit`: embeds single-qubit operators `Matrix Bool Bool ℂ` (such as
  `Cslib.Quantum.pauliX`, `Cslib.Quantum.pauliY`, `Cslib.Quantum.pauliZ`) onto the first qubit
  of any `q`-qubit register (`q ≥ 1`).
- `exists_matching_pair_of_conditions`: formalizes the general construction (`main.tex:300-336`)
  producing two expectation-value functions `f, f̃ ∈ ℱ_r` that agree at `ζ` and `ζ + γ` while
  having distinct derivatives at `ζ`.
- **Theorem 2** (`no_forward_psr`, `main.tex:291-297`): for all `q ≥ 1`, `r ∈ ℝ`, and
  `0 < γ < π / r`, there exists no function `g : ℝ → ℝ → ℝ` satisfying
  `g (f θ) (f (θ + γ)) = deriv f θ` for all `f ∈ ℱ_r` and all `θ ∈ [0, π / r)`.
- `no_backward_psr`: the matching impossibility theorem for backward parameter shift rules
  `g (f θ) (f (θ - γ)) = deriv f θ` (`main.tex:291, 361`).
-/

public section

open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2106_01388

/-! ### 1. Embedding Single-Qubit Operators onto Qubit `0` -/

/-- Lifts a single-qubit matrix `M : Matrix Bool Bool ℂ` to act on qubit `0` of a `q`-qubit
system (`1 ≤ q`), acting as the identity on all remaining qubits `i ≠ 0`. -/
def liftFirstQubit {q : ℕ} (hq : 1 ≤ q) (M : Matrix Bool Bool ℂ) : QubitOp q :=
  Matrix.of fun y x ↦
    if ∀ i : Fin q, i.1 ≠ 0 → y i = x i then M (y ⟨0, hq⟩) (x ⟨0, hq⟩) else 0

/-- Entry evaluation of `liftFirstQubit`. -/
theorem liftFirstQubit_apply {q : ℕ} (hq : 1 ≤ q) (M : Matrix Bool Bool ℂ)
    (y x : Fin q → Bool) :
    liftFirstQubit hq M y x =
      if ∀ i : Fin q, i.1 ≠ 0 → y i = x i then M (y ⟨0, hq⟩) (x ⟨0, hq⟩) else 0 := by rfl

/-- Entry evaluation of `liftFirstQubit` when all spectator qubits agree. -/
theorem liftFirstQubit_apply_of_eq {q : ℕ} (hq : 1 ≤ q) (M : Matrix Bool Bool ℂ)
    {y x : Fin q → Bool} (h : ∀ i : Fin q, i.1 ≠ 0 → y i = x i) :
    liftFirstQubit hq M y x = M (y ⟨0, hq⟩) (x ⟨0, hq⟩) := by
  rw [liftFirstQubit_apply]
  split_ifs
  rfl

/-- Entry evaluation of `liftFirstQubit` when some spectator qubit differs. -/
theorem liftFirstQubit_apply_of_ne {q : ℕ} (hq : 1 ≤ q) (M : Matrix Bool Bool ℂ)
    {y x : Fin q → Bool} (h : ¬ ∀ i : Fin q, i.1 ≠ 0 → y i = x i) :
    liftFirstQubit hq M y x = 0 := by
  rw [liftFirstQubit_apply]
  split_ifs
  rfl

/-- `liftFirstQubit` preserves the identity matrix. -/
@[simp]
theorem liftFirstQubit_one {q : ℕ} (hq : 1 ≤ q) :
    liftFirstQubit hq (1 : Matrix Bool Bool ℂ) = 1 := by
  ext y x
  by_cases hrest : ∀ i : Fin q, i.1 ≠ 0 → y i = x i
  · rw [liftFirstQubit_apply_of_eq hq _ hrest, Matrix.one_apply, Matrix.one_apply]
    by_cases h0 : y ⟨0, hq⟩ = x ⟨0, hq⟩
    · have hyx : y = x := by
        funext i
        by_cases hi : i.1 = 0
        · have hi0 : i = ⟨0, hq⟩ := Fin.ext hi
          rw [hi0, h0]
        · exact hrest i hi
      simp [hyx]
    · have hyx : y ≠ x := fun h ↦ h0 (congrFun h ⟨0, hq⟩)
      simp [h0, hyx]
  · rw [liftFirstQubit_apply_of_ne hq _ hrest, Matrix.one_apply]
    have hyx : y ≠ x := fun h ↦ hrest (fun i _ ↦ congrFun h i)
    simp [hyx]

/-- `liftFirstQubit` preserves matrix addition. -/
@[simp]
theorem liftFirstQubit_add {q : ℕ} (hq : 1 ≤ q) (M N : Matrix Bool Bool ℂ) :
    liftFirstQubit hq (M + N) = liftFirstQubit hq M + liftFirstQubit hq N := by
  ext y x
  simp only [liftFirstQubit_apply, Matrix.add_apply]
  split_ifs <;> simp

/-- `liftFirstQubit` preserves scalar multiplication. -/
@[simp]
theorem liftFirstQubit_smul {q : ℕ} (hq : 1 ≤ q) (c : ℂ) (M : Matrix Bool Bool ℂ) :
    liftFirstQubit hq (c • M) = c • liftFirstQubit hq M := by
  ext y x
  simp only [liftFirstQubit_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

/-- `liftFirstQubit` preserves matrix subtraction. -/
@[simp]
theorem liftFirstQubit_sub {q : ℕ} (hq : 1 ≤ q) (M N : Matrix Bool Bool ℂ) :
    liftFirstQubit hq (M - N) = liftFirstQubit hq M - liftFirstQubit hq N := by
  ext y x
  simp only [liftFirstQubit_apply, Matrix.sub_apply]
  split_ifs <;> simp

/-- `liftFirstQubit` preserves conjugate transpose. -/
@[simp]
theorem liftFirstQubit_conjTranspose {q : ℕ} (hq : 1 ≤ q) (M : Matrix Bool Bool ℂ) :
    (liftFirstQubit hq M)ᴴ = liftFirstQubit hq Mᴴ := by
  ext y x
  rw [Matrix.conjTranspose_apply]
  have hiff : (∀ i : Fin q, i.1 ≠ 0 → x i = y i) ↔ (∀ i : Fin q, i.1 ≠ 0 → y i = x i) :=
    ⟨fun h i hi ↦ (h i hi).symm, fun h i hi ↦ (h i hi).symm⟩
  by_cases hrest : ∀ i : Fin q, i.1 ≠ 0 → y i = x i
  · rw [liftFirstQubit_apply_of_eq hq M (hiff.mpr hrest),
      liftFirstQubit_apply_of_eq hq Mᴴ hrest, Matrix.conjTranspose_apply]
  · rw [liftFirstQubit_apply_of_ne hq M (mt hiff.mp hrest),
      liftFirstQubit_apply_of_ne hq Mᴴ hrest, star_zero]

/-- `liftFirstQubit` preserves Hermiticity. -/
theorem isHermitian_liftFirstQubit {q : ℕ} (hq : 1 ≤ q) {M : Matrix Bool Bool ℂ}
    (hM : M.IsHermitian) : (liftFirstQubit hq M).IsHermitian := by
  rw [Matrix.IsHermitian, liftFirstQubit_conjTranspose, hM.eq]

/-- `liftFirstQubit` preserves matrix multiplication. -/
theorem liftFirstQubit_mul {q : ℕ} (hq : 1 ≤ q) (M N : Matrix Bool Bool ℂ) :
    liftFirstQubit hq (M * N) = liftFirstQubit hq M * liftFirstQubit hq N := by
  ext y x
  rw [Matrix.mul_apply]
  by_cases hrest : ∀ i : Fin q, i.1 ≠ 0 → y i = x i
  · rw [liftFirstQubit_apply_of_eq hq (M * N) hrest, Matrix.mul_apply]
    let zF : Fin q → Bool := Function.update x ⟨0, hq⟩ false
    let zT : Fin q → Bool := Function.update x ⟨0, hq⟩ true
    have hzFT : zF ≠ zT := by
      intro h
      have h0 := congrFun h ⟨0, hq⟩
      simp [zF, zT] at h0
    have hsupp : ∀ z : Fin q → Bool, z ∉ ({zF, zT} : Finset (Fin q → Bool)) →
        liftFirstQubit hq M y z * liftFirstQubit hq N z x = 0 := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
      have hne : ¬ ∀ i : Fin q, i.1 ≠ 0 → z i = x i := by
        intro hall
        cases hzb : z ⟨0, hq⟩
        · apply hz.1
          funext i
          by_cases hi : i.1 = 0
          · have hi0 : i = ⟨0, hq⟩ := Fin.ext hi
            simp [zF, hi0, hzb]
          · have hi0 : i ≠ ⟨0, hq⟩ := fun h ↦ hi (congrArg Fin.val h)
            simp [zF, hi0, hall i hi]
        · apply hz.2
          funext i
          by_cases hi : i.1 = 0
          · have hi0 : i = ⟨0, hq⟩ := Fin.ext hi
            simp [zT, hi0, hzb]
          · have hi0 : i ≠ ⟨0, hq⟩ := fun h ↦ hi (congrArg Fin.val h)
            simp [zT, hi0, hall i hi]
      rw [liftFirstQubit_apply_of_ne hq N hne, mul_zero]
    rw [← Finset.sum_subset (Finset.subset_univ ({zF, zT} : Finset (Fin q → Bool)))
      (fun z _ hz ↦ hsupp z hz)]
    rw [Finset.sum_pair hzFT]
    have hzF_y : ∀ i : Fin q, i.1 ≠ 0 → y i = zF i := by
      intro i hi
      have hi0 : i ≠ ⟨0, hq⟩ := fun h ↦ hi (congrArg Fin.val h)
      simp [zF, hi0, hrest i hi]
    have hzF_x : ∀ i : Fin q, i.1 ≠ 0 → zF i = x i := by
      intro i hi
      have hi0 : i ≠ ⟨0, hq⟩ := fun h ↦ hi (congrArg Fin.val h)
      simp [zF, hi0]
    have hzT_y : ∀ i : Fin q, i.1 ≠ 0 → y i = zT i := by
      intro i hi
      have hi0 : i ≠ ⟨0, hq⟩ := fun h ↦ hi (congrArg Fin.val h)
      simp [zT, hi0, hrest i hi]
    have hzT_x : ∀ i : Fin q, i.1 ≠ 0 → zT i = x i := by
      intro i hi
      have hi0 : i ≠ ⟨0, hq⟩ := fun h ↦ hi (congrArg Fin.val h)
      simp [zT, hi0]
    rw [liftFirstQubit_apply_of_eq hq M hzF_y, liftFirstQubit_apply_of_eq hq N hzF_x,
      liftFirstQubit_apply_of_eq hq M hzT_y, liftFirstQubit_apply_of_eq hq N hzT_x]
    simp only [zF, zT, Function.update_self, Fintype.sum_bool]
    ring
  · rw [liftFirstQubit_apply_of_ne hq (M * N) hrest]
    symm
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    by_cases h1 : ∀ i : Fin q, i.1 ≠ 0 → y i = z i
    · have h2 : ¬ ∀ i : Fin q, i.1 ≠ 0 → z i = x i := by
        intro h2
        exact hrest (fun i hi ↦ (h1 i hi).trans (h2 i hi))
      rw [liftFirstQubit_apply_of_ne hq N h2, mul_zero]
    · rw [liftFirstQubit_apply_of_ne hq M h1, zero_mul]

/-- The trace of `liftFirstQubit hq M` vanishes whenever `M.trace = 0`. -/
theorem trace_liftFirstQubit_eq_zero {q : ℕ} (hq : 1 ≤ q) {M : Matrix Bool Bool ℂ}
    (htr : M.trace = 0) : (liftFirstQubit hq M).trace = 0 := by
  have hM : M false false + M true true = 0 := by
    simpa [Matrix.trace, Matrix.diag, Fintype.sum_bool, add_comm] using htr
  let flip : (Fin q → Bool) ≃ (Fin q → Bool) :=
    { toFun := fun x ↦ Function.update x ⟨0, hq⟩ (!x ⟨0, hq⟩)
      invFun := fun x ↦ Function.update x ⟨0, hq⟩ (!x ⟨0, hq⟩)
      left_inv := fun x ↦ by
        funext i
        by_cases hi : i = ⟨0, hq⟩
        · subst hi; simp
        · simp [hi]
      right_inv := fun x ↦ by
        funext i
        by_cases hi : i = ⟨0, hq⟩
        · subst hi; simp
        · simp [hi] }
  have hsum : (liftFirstQubit hq M).trace = ∑ x : Fin q → Bool, M (x ⟨0, hq⟩) (x ⟨0, hq⟩) := by
    simp [Matrix.trace, Matrix.diag, liftFirstQubit_apply]
  have hswap : ∑ x : Fin q → Bool, M (x ⟨0, hq⟩) (x ⟨0, hq⟩) =
      ∑ x : Fin q → Bool, M (!(x ⟨0, hq⟩)) (!(x ⟨0, hq⟩)) := by
    refine Fintype.sum_equiv flip _ _ fun x ↦ ?_
    simp [flip]
  have h2 : 2 * (liftFirstQubit hq M).trace = 0 := by
    rw [two_mul, hsum]
    conv_lhs => arg 2; rw [hswap]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    cases hx : x ⟨0, hq⟩ <;> simp [hM, add_comm]
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Any traceless Hermitian single-qubit operator `M` with `M² = r² • 1` (`r ≠ 0`) lifts via
`liftFirstQubit` to an `r`-gate generator on any `q`-qubit system (`q ≥ 1`). -/
theorem isRGate_liftFirstQubit {q : ℕ} (hq : 1 ≤ q) {M : Matrix Bool Bool ℂ}
    (hM : M.IsHermitian) (htr : M.trace = 0) {r : ℝ} (hr : r ≠ 0)
    (hsq : M * M = ((r ^ 2 : ℝ) : ℂ) • (1 : Matrix Bool Bool ℂ)) :
    IsRGate (liftFirstQubit hq M) r := by
  have hG_herm : (liftFirstQubit hq M).IsHermitian := isHermitian_liftFirstQubit hq hM
  have hG_sq : liftFirstQubit hq M * liftFirstQubit hq M =
      ((r ^ 2 : ℝ) : ℂ) • (1 : QubitOp q) := by
    rw [← liftFirstQubit_mul, hsq, liftFirstQubit_smul, liftFirstQubit_one]
  have heig : ∀ i, hG_herm.eigenvalues i = r ∨ hG_herm.eigenvalues i = -r := by
    intro i
    have hv := hG_herm.mulVec_eigenvectorBasis i
    have hv2 : (liftFirstQubit hq M * liftFirstQubit hq M) *ᵥ (hG_herm.eigenvectorBasis i).ofLp =
        ((hG_herm.eigenvalues i : ℂ) ^ 2) • (hG_herm.eigenvectorBasis i).ofLp := by
      rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, hv, smul_smul, sq]
      ext x
      simp [Complex.real_smul]
    rw [hG_sq, Matrix.smul_mulVec, Matrix.one_mulVec] at hv2
    have hv_ne : (hG_herm.eigenvectorBasis i).ofLp ≠ 0 := by
      intro h0
      have hnorm : ‖hG_herm.eigenvectorBasis i‖ = 1 := hG_herm.eigenvectorBasis.orthonormal.1 i
      have hvec0 : hG_herm.eigenvectorBasis i = 0 := by
        ext x
        exact congrFun h0 x
      rw [hvec0, norm_zero] at hnorm
      norm_num at hnorm
    have hcoeff : ((r ^ 2 : ℝ) : ℂ) = (hG_herm.eigenvalues i : ℂ) ^ 2 :=
      smul_left_injective ℂ hv_ne hv2
    have hreal : hG_herm.eigenvalues i ^ 2 = r ^ 2 := by
      exact_mod_cast hcoeff.symm
    exact sq_eq_sq_iff_eq_or_eq_neg.mp hreal
  have hsum_eig : ∑ i : Fin q → Bool, hG_herm.eigenvalues i = 0 := by
    have htrC := hG_herm.trace_eq_sum_eigenvalues
    rw [trace_liftFirstQubit_eq_zero hq htr] at htrC
    have hsumC : ((∑ i : Fin q → Bool, hG_herm.eigenvalues i : ℝ) : ℂ) = 0 := by
      push_cast
      exact htrC.symm
    exact Complex.ofReal_eq_zero.mp hsumC
  have hcard_pos : (0 : ℝ) < (Fintype.card (Fin q → Bool) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Fin q → Bool)
  have hex_r : ∃ i, hG_herm.eigenvalues i = r := by
    by_contra hno
    push Not at hno
    have hall : ∀ i, hG_herm.eigenvalues i = -r := fun i ↦ (heig i).resolve_left (hno i)
    simp only [hall, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_eig
    have hnr : -r ≠ 0 := neg_ne_zero.mpr hr
    exact (mul_ne_zero hcard_pos.ne' hnr) hsum_eig
  have hex_nr : ∃ i, hG_herm.eigenvalues i = -r := by
    by_contra hno
    push Not at hno
    have hall : ∀ i, hG_herm.eigenvalues i = r := fun i ↦ (heig i).resolve_right (hno i)
    simp only [hall, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_eig
    exact (mul_ne_zero hcard_pos.ne' hr) hsum_eig
  refine ⟨hG_herm, r, -r, fun h ↦ hr (by linarith), by ring, ?_⟩
  rw [hG_herm.spectrum_real_eq_range_eigenvalues]
  ext x
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    exact heig i
  · rintro (rfl | rfl)
    · exact hex_r
    · exact hex_nr

/-! ### 2. General Counterexample Construction (`main.tex:300-336`) -/

/-- General construction from the proof of Theorem 2 (`main.tex:300-336`): given `ψ, G, F, A`
satisfying the two non-degeneracy conditions (`main.tex:307, 309`), there exists a second
expectation value `f̃ ∈ ℱ_r` matching `f` at `ζ` and `ζ + γ` while having a distinct derivative
at `ζ`. -/
theorem exists_matching_pair_of_conditions {q : ℕ} {r : ℝ} (ψ : Cslib.Quantum.Qubits q)
    (hψ : ‖ψ‖ = 1) {G F A : QubitOp q} (hG : IsRGate G r) (hF : IsRGate F r)
    (hA : A.IsHermitian) (ζ γ : ℝ)
    (hperp : evolvedState (evolvedState ψ G ζ) F γ -
      ⟪evolvedState ψ G ζ, evolvedState (evolvedState ψ G ζ) F γ⟫_ℂ •
        evolvedState ψ G ζ ≠ 0)
    (hcomm : (complexExpectation (evolvedState ψ G ζ)
      (Complex.I • ((G - F) * A - A * (G - F)))).re ≠ 0) :
    ∃ f fTilde : ℝ → ℝ,
      f ∈ rGateExpectationValues q r ∧
      fTilde ∈ rGateExpectationValues q r ∧
      fTilde ζ = f ζ ∧
      fTilde (ζ + γ) = f (ζ + γ) ∧
      deriv fTilde ζ ≠ deriv f ζ := by
  let ζKet : Cslib.Quantum.Qubits q := evolvedState ψ G ζ
  have hζ_norm : ‖ζKet‖ = 1 := by
    rw [norm_evolvedState ψ hG.isHermitian ζ, hψ]
  let w : Cslib.Quantum.Qubits q := evolvedState ζKet F γ
  let v : Cslib.Quantum.Qubits q := w - ⟪ζKet, w⟫_ℂ • ζKet
  have hv_ne : v ≠ 0 := hperp
  have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  have hv_norm_ne : ‖v‖ ≠ 0 := hv_norm_pos.ne'
  have hv_orth : ⟪ζKet, v⟫_ℂ = 0 := by
    simp only [v, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hζ_norm]
    simp
  let ζPerp : Cslib.Quantum.Qubits q := ((‖v‖⁻¹ : ℝ) : ℂ) • v
  have hζPerp_orth : ⟪ζKet, ζPerp⟫_ℂ = 0 := by
    simp only [ζPerp, inner_smul_right, hv_orth, mul_zero]
  have hζPerp_orth' : ⟪ζPerp, ζKet⟫_ℂ = 0 := by
    rw [← inner_conj_symm, hζPerp_orth, map_zero]
  have hζPerp_w : ⟪ζPerp, w⟫_ℂ = (‖v‖ : ℂ) := by
    have hw_split : w = ⟪ζKet, w⟫_ℂ • ζKet + v := by simp [v]
    rw [hw_split, inner_add_right, inner_smul_right, hζPerp_orth', mul_zero, zero_add]
    simp only [ζPerp, inner_smul_left, inner_self_eq_norm_sq_to_K, Complex.conj_ofReal]
    have hreal : ‖v‖⁻¹ * ‖v‖ ^ 2 = ‖v‖ := by
      field_simp [hv_norm_ne]
    change ((‖v‖⁻¹ : ℝ) : ℂ) * ((‖v‖ : ℂ) ^ 2) = (‖v‖ : ℂ)
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul]
    exact congrArg Complex.ofReal hreal
  let P : QubitOp q := Matrix.vecMulVec ζPerp.ofLp (star ζPerp.ofLp)
  have hP_herm : P.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_vecMulVec, star_star]
  let lam : ℝ := (expectationValue ζKet G A γ - expectationValue ζKet F A γ) / ‖v‖ ^ 2
  let B : QubitOp q := A + (lam : ℂ) • P
  have hB_herm : B.IsHermitian := by
    have hlamP : ((lam : ℂ) • P).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hP_herm.eq]
      simp
    exact hA.add hlamP
  let ψTilde : Cslib.Quantum.Qubits q := evolvedState ζKet F (-ζ)
  have hψTilde_norm : ‖ψTilde‖ = 1 := by
    rw [norm_evolvedState ζKet hF.isHermitian (-ζ), hζ_norm]
  have hTilde_state : ∀ θ : ℝ, evolvedState ψTilde F θ = evolvedState ζKet F (θ - ζ) := by
    intro θ
    rw [evolvedState_add]
    congr 1
    ring
  have hTilde_val : ∀ θ : ℝ,
      expectationValue ψTilde F B θ = expectationValue ζKet F B (θ - ζ) := by
    intro θ
    rw [expectationValue_eq_evolvedState, expectationValue_eq_evolvedState, hTilde_state]
  refine ⟨expectationValue ψ G A, expectationValue ψTilde F B,
    mem_rGateExpectationValues_iff.mpr ⟨ψ, G, A, hψ, hG, hA, fun _ ↦ rfl⟩,
    mem_rGateExpectationValues_iff.mpr ⟨ψTilde, F, B, hψTilde_norm, hF, hB_herm, fun _ ↦ rfl⟩,
    ?_, ?_, ?_⟩
  · -- Match at `θ = ζ` (`main.tex:325`).
    rw [hTilde_val, sub_self, expectationValue_eq_evolvedState, evolvedState_zero,
      expectationValue_eq_evolvedState]
    have hPζ : complexExpectation ζKet P = 0 := by
      rw [complexExpectation_vecMulVec, hζPerp_orth', mul_zero]
    have hBζ : complexExpectation ζKet B = complexExpectation ζKet A := by
      rw [complexExpectation_add, complexExpectation_smul, hPζ, mul_zero, add_zero]
    rw [hBζ]
  · -- Match at `θ = ζ + γ` (`main.tex:326`).
    rw [hTilde_val, add_sub_cancel_left, expectationValue_add ψ G A ζ γ,
      expectationValue_eq_evolvedState ζKet F B γ]
    have hPw : (complexExpectation w P).re = ‖v‖ ^ 2 := by
      rw [complexExpectation_vecMulVec, hζPerp_w]
      simp [sq]
    have hBw : (complexExpectation w B).re =
        (complexExpectation w A).re + lam * (complexExpectation w P).re := by
      rw [complexExpectation_add, Complex.add_re, complexExpectation_real_smul_re]
    change (complexExpectation w B).re = expectationValue ζKet G A γ
    rw [hBw, hPw, ← expectationValue_eq_evolvedState ζKet F A γ]
    have hv2 : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 hv_norm_ne
    dsimp only [lam]
    field_simp [hv2]
    ring
  · -- Distinct derivatives at `θ = ζ` (`main.tex:331-334`).
    rw [deriv_expectationValue_eq_commutator ψ hG ζ,
      deriv_expectationValue_eq_commutator ψTilde hF ζ, hTilde_state, sub_self, evolvedState_zero]
    have hPcomm : complexExpectation ζKet (F * P - P * F) = 0 :=
      complexExpectation_commutator_vecMulVec_of_orth hζPerp_orth F
    have hFB : complexExpectation ζKet (Complex.I • (F * B - B * F)) =
        complexExpectation ζKet (Complex.I • (F * A - A * F)) := by
      have hdecomp : Complex.I • (F * B - B * F) =
          Complex.I • (F * A - A * F) + (Complex.I * (lam : ℂ)) • (F * P - P * F) := by
        simp only [B, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub,
          smul_add, smul_smul]
        abel
      rw [hdecomp, complexExpectation_add,
        complexExpectation_smul ζKet (Complex.I * (lam : ℂ)), hPcomm, mul_zero, add_zero]
    rw [hFB]
    intro heq
    apply hcomm
    have hdiff : Complex.I • ((G - F) * A - A * (G - F)) =
        Complex.I • (G * A - A * G) - Complex.I • (F * A - A * F) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, smul_sub]
      abel
    rw [hdiff, complexExpectation_sub, Complex.sub_re, heq, sub_self]

/-! ### 3. Concrete Pauli Instantiation and Theorem 2 (`main.tex:291-297, 313`) -/

private lemma pauliY_add_pauliZ_sq :
    (Cslib.Quantum.pauliY + Cslib.Quantum.pauliZ) *
      (Cslib.Quantum.pauliY + Cslib.Quantum.pauliZ) = (2 : ℂ) • (1 : Matrix Bool Bool ℂ) := by
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    Cslib.Quantum.pauliY_mul_self, Cslib.Quantum.pauliZ_mul_self,
    Cslib.Quantum.pauliZ_mul_pauliY]
  ext b c
  simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  ring

private lemma pauliX_trace : Cslib.Quantum.pauliX.trace = 0 := by
  simp [Matrix.trace, Matrix.diag, Cslib.Quantum.pauliX_apply]

private lemma pauliY_add_pauliZ_trace :
    (Cslib.Quantum.pauliY + Cslib.Quantum.pauliZ).trace = 0 := by
  simp [Matrix.trace, Matrix.diag, Cslib.Quantum.pauliY_apply,
    Cslib.Quantum.pauliZ_apply]

/-- Concrete Pauli-based pair of expectation values in `ℱ_r` matching at `0` and `γ` with
distinct derivatives at `0`, valid for every `q ≥ 1`, `r ≠ 0`, and `γ` with `sin(r γ) ≠ 0`
(`main.tex:313`). -/
theorem exists_matching_pair_pauli {q : ℕ} (hq : 1 ≤ q) {r γ : ℝ} (hr : r ≠ 0)
    (hsin : Real.sin (r * γ) ≠ 0) :
    ∃ f fTilde : ℝ → ℝ,
      f ∈ rGateExpectationValues q r ∧
      fTilde ∈ rGateExpectationValues q r ∧
      fTilde 0 = f 0 ∧
      fTilde γ = f γ ∧
      deriv fTilde 0 ≠ deriv f 0 := by
  let x₀ : Fin q → Bool := fun _ ↦ false
  let x₁ : Fin q → Bool := Function.update x₀ ⟨0, hq⟩ true
  have hx01 : x₀ ≠ x₁ := by
    intro h
    have h0 := congrFun h ⟨0, hq⟩
    simp [x₀, x₁] at h0
  let ψ : Cslib.Quantum.Qubits q := Cslib.Quantum.ket x₀
  have hψ : ‖ψ‖ = 1 := Cslib.Quantum.norm_ket x₀
  let G : QubitOp q := liftFirstQubit hq ((r : ℂ) • Cslib.Quantum.pauliX)
  let M_F : Matrix Bool Bool ℂ :=
    ((r / Real.sqrt 2 : ℝ) : ℂ) • (Cslib.Quantum.pauliY + Cslib.Quantum.pauliZ)
  let F : QubitOp q := liftFirstQubit hq M_F
  let A : QubitOp q := liftFirstQubit hq Cslib.Quantum.pauliY
  have hG_isRGate : IsRGate G r := by
    refine isRGate_liftFirstQubit hq ?_ ?_ hr ?_
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Cslib.Quantum.pauliX_isHermitian.eq]
      simp
    · rw [Matrix.trace_smul, pauliX_trace, smul_zero]
    · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Cslib.Quantum.pauliX_mul_self]
      push_cast
      ring_nf
  have hMF_herm : M_F.IsHermitian := by
    dsimp only [M_F]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      Cslib.Quantum.pauliY_isHermitian.eq, Cslib.Quantum.pauliZ_isHermitian.eq]
    simp
  have hMF_sq : M_F * M_F = ((r ^ 2 : ℝ) : ℂ) • (1 : Matrix Bool Bool ℂ) := by
    dsimp only [M_F]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, pauliY_add_pauliZ_sq, smul_smul]
    congr 1
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hreal : (r / Real.sqrt 2) * (r / Real.sqrt 2) * 2 = r ^ 2 := by
      have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
      field_simp [hne]
      nlinarith [hsq2]
    exact_mod_cast hreal
  have hF_isRGate : IsRGate F r := by
    refine isRGate_liftFirstQubit hq hMF_herm ?_ hr hMF_sq
    rw [Matrix.trace_smul, pauliY_add_pauliZ_trace, smul_zero]
  have hF_sq : F * F = ((r ^ 2 : ℝ) : ℂ) • (1 : QubitOp q) := by
    dsimp only [F]
    rw [← liftFirstQubit_mul, hMF_sq, liftFirstQubit_smul, liftFirstQubit_one]
  have hA_herm : A.IsHermitian := isHermitian_liftFirstQubit hq Cslib.Quantum.pauliY_isHermitian
  -- Compute `v = e^{-i γ F} |x₀⟩ - ⟨x₀| e^{-i γ F} |x₀⟩ |x₀⟩` at coordinate `x₁`.
  have hperp : evolvedState (evolvedState ψ G 0) F γ -
      ⟪evolvedState ψ G 0, evolvedState (evolvedState ψ G 0) F γ⟫_ℂ •
        evolvedState ψ G 0 ≠ 0 := by
    rw [evolvedState_zero]
    intro hzero
    have hx1_eq := congrFun (congrArg WithLp.ofLp hzero) x₁
    simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      WithLp.ofLp_zero, Pi.zero_apply, evolvedState_ofLp] at hx1_eq
    have hket0_x1 : ψ.ofLp x₁ = 0 := by
      simp [ψ, Cslib.Quantum.ket_apply, hx01.symm]
    rw [hket0_x1, mul_zero, sub_zero] at hx1_eq
    rw [paramGate_eq_cos_sub_I_sin hF_isRGate.isHermitian hr hF_sq γ] at hx1_eq
    have hmul_ket : ∀ M : QubitOp q, (M *ᵥ ψ.ofLp) x₁ = M x₁ x₀ := by
      intro M
      simp only [Matrix.mulVec, dotProduct, ψ, Cslib.Quantum.ket_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hmul_ket] at hx1_eq
    have hrest10 : ∀ i : Fin q, i.1 ≠ 0 → x₁ i = x₀ i := by
      intro i hi
      have hi0 : i ≠ ⟨0, hq⟩ := fun h ↦ hi (congrArg Fin.val h)
      simp [x₁, hi0]
    have hF10 : F x₁ x₀ = ((r / Real.sqrt 2 : ℝ) : ℂ) * Complex.I := by
      dsimp only [F]
      rw [liftFirstQubit_apply_of_eq hq M_F hrest10]
      simp only [x₁, x₀, Function.update_self, M_F, Matrix.smul_apply, Matrix.add_apply,
        Cslib.Quantum.pauliY_apply, Cslib.Quantum.pauliZ_apply, smul_eq_mul]
      simp
    have h1_10 : (1 : QubitOp q) x₁ x₀ = 0 := by
      simp [hx01.symm]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, h1_10, mul_zero, zero_sub,
      hF10] at hx1_eq
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    have hval : -(Complex.I * ((Real.sin (r * γ) / r : ℝ) : ℂ) *
        (((r / Real.sqrt 2 : ℝ) : ℂ) * Complex.I)) =
        ((Real.sin (r * γ) / Real.sqrt 2 : ℝ) : ℂ) := by
      have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
      simp only [Complex.ofReal_div]
      calc
        -(Complex.I * ((Real.sin (r * γ) : ℂ) / (r : ℂ)) *
            (((r : ℂ) / (Real.sqrt 2 : ℂ)) * Complex.I))
            = -(Complex.I * Complex.I) *
                (((Real.sin (r * γ) : ℂ) / (r : ℂ)) * ((r : ℂ) / (Real.sqrt 2 : ℂ))) := by ring
        _ = (Real.sin (r * γ) : ℂ) / (Real.sqrt 2 : ℂ) := by
            rw [hI2]
            field_simp [hrC]
    rw [hval] at hx1_eq
    have hreal : Real.sin (r * γ) / Real.sqrt 2 = 0 := Complex.ofReal_eq_zero.mp hx1_eq
    have hsqrt2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    exact hsin ((div_eq_zero_iff.mp hreal).resolve_right hsqrt2)
  -- Compute `⟨x₀| [i (G - F), A] |x₀⟩ = -2r ≠ 0` (`main.tex:309`).
  have hcomm : (complexExpectation (evolvedState ψ G 0)
      (Complex.I • ((G - F) * A - A * (G - F)))).re ≠ 0 := by
    rw [evolvedState_zero]
    let M_comm : Matrix Bool Bool ℂ :=
      Complex.I • ((((r : ℂ) • Cslib.Quantum.pauliX - M_F) * Cslib.Quantum.pauliY) -
        (Cslib.Quantum.pauliY * ((r : ℂ) • Cslib.Quantum.pauliX - M_F)))
    have hlift_comm : Complex.I • ((G - F) * A - A * (G - F)) = liftFirstQubit hq M_comm := by
      dsimp only [G, F, A, M_comm]
      rw [← liftFirstQubit_sub, ← liftFirstQubit_mul, ← liftFirstQubit_mul,
        ← liftFirstQubit_sub, ← liftFirstQubit_smul]
    rw [hlift_comm, complexExpectation_ket,
      liftFirstQubit_apply_of_eq hq M_comm (fun _ _ ↦ rfl)]
    simp only [x₀]
    have hff : M_comm false false = ((-2 * r : ℝ) : ℂ) := by
      dsimp only [M_comm, M_F]
      simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_bool,
        Matrix.add_apply, Cslib.Quantum.pauliX_apply, Cslib.Quantum.pauliY_apply,
        Cslib.Quantum.pauliZ_apply, smul_eq_mul, Bool.false_eq_true, Bool.true_eq_false,
        Bool.not_true, Bool.not_false, ↓reduceIte]
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      push_cast
      linear_combination (2 * (r : ℂ)) * hI2
    rw [hff, Complex.ofReal_re]
    exact mul_ne_zero (by norm_num) hr
  have hpair := exists_matching_pair_of_conditions ψ hψ hG_isRGate hF_isRGate hA_herm 0 γ
    hperp hcomm
  simpa only [zero_add] using hpair

private lemma pos_of_lt_pi_div {r γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < Real.pi / r) :
    0 < r ∧ 0 < Real.pi / r ∧ 0 < Real.sin (r * γ) := by
  have hpi_r_pos : 0 < Real.pi / r := lt_trans hγ₀ hγ₁
  have hr_pos : 0 < r := by
    by_contra h
    push Not at h
    rcases eq_or_lt_of_le h with rfl | hr_neg
    · simp at hpi_r_pos
    · have : Real.pi / r < 0 := div_neg_of_pos_of_neg Real.pi_pos hr_neg
      linarith
  have hrg_pos : 0 < r * γ := mul_pos hr_pos hγ₀
  have hrg_lt : r * γ < Real.pi := by
    have h := (lt_div_iff₀ hr_pos).mp hγ₁
    linarith
  exact ⟨hr_pos, hpi_r_pos, Real.sin_pos_of_pos_of_lt_pi hrg_pos hrg_lt⟩

/-- Theorem 2 (`main.tex:291-297`): Impossibility of a forward parameter shift rule.
For every qubit count `q ≥ 1`, every `r ∈ ℝ`, and every shift `0 < γ < π / r`, there exists no
function `g : ℝ → ℝ → ℝ` such that `g (f θ) (f (θ + γ)) = deriv f θ` for all `f ∈ ℱ_r` and all
`θ ∈ [0, π / r)`. -/
theorem no_forward_psr {q : ℕ} (hq : 1 ≤ q) (r γ : ℝ) (hγ₀ : 0 < γ) (hγ₁ : γ < Real.pi / r) :
    ¬ ∃ g : ℝ → ℝ → ℝ, ∀ f ∈ rGateExpectationValues q r,
      ∀ θ ∈ Set.Ico 0 (Real.pi / r), g (f θ) (f (θ + γ)) = deriv f θ := by
  obtain ⟨hr_pos, hpi_r_pos, hsin_pos⟩ := pos_of_lt_pi_div hγ₀ hγ₁
  rcases exists_matching_pair_pauli hq hr_pos.ne' hsin_pos.ne' with
    ⟨f, fTilde, hf, hfTilde, h0, hγ, hderiv⟩
  rintro ⟨g, hg⟩
  have h0_mem : (0 : ℝ) ∈ Set.Ico 0 (Real.pi / r) := ⟨le_rfl, hpi_r_pos⟩
  have hf0 := hg f hf 0 h0_mem
  have hfT0 := hg fTilde hfTilde 0 h0_mem
  simp only [zero_add] at hf0 hfT0
  rw [h0, hγ, hf0] at hfT0
  exact hderiv hfT0.symm

/-- Backward counterpart of Theorem 2 (`main.tex:291, 361`): Impossibility of a backward parameter
shift rule `g (f θ) (f (θ - γ)) = deriv f θ` for all `f ∈ ℱ_r` and all `θ ∈ [0, π / r)`. -/
theorem no_backward_psr {q : ℕ} (hq : 1 ≤ q) (r γ : ℝ) (hγ₀ : 0 < γ) (hγ₁ : γ < Real.pi / r) :
    ¬ ∃ g : ℝ → ℝ → ℝ, ∀ f ∈ rGateExpectationValues q r,
      ∀ θ ∈ Set.Ico 0 (Real.pi / r), g (f θ) (f (θ - γ)) = deriv f θ := by
  obtain ⟨hr_pos, hpi_r_pos, hsin_pos⟩ := pos_of_lt_pi_div hγ₀ hγ₁
  have hsin : Real.sin (r * (-γ)) ≠ 0 := by
    rw [mul_neg, Real.sin_neg]
    exact neg_ne_zero.mpr hsin_pos.ne'
  rcases exists_matching_pair_pauli hq hr_pos.ne' hsin with
    ⟨f, fTilde, hf, hfTilde, h0, hγ, hderiv⟩
  rintro ⟨g, hg⟩
  have h0_mem : (0 : ℝ) ∈ Set.Ico 0 (Real.pi / r) := ⟨le_rfl, hpi_r_pos⟩
  have hf0 := hg f hf 0 h0_mem
  have hfT0 := hg fTilde hfTilde 0 h0_mem
  simp only [zero_sub] at hf0 hfT0
  rw [h0, hγ, hf0] at hfT0
  exact hderiv hfT0.symm

end Papers.arxiv_2106_01388
