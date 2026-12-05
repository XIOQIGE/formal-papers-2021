module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Rodatz, Razin A. Shaikh, Lia Yeh,
   "Conversational Negation using Worldly Context in Compositional Distributional Semantics",
   arXiv:2105.05748 (v1), https://arxiv.org/abs/2105.05748. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_05748.Defs

/-!
# Graded Hyponymy, Spectral Error Measures, and Löwner Order Preservation

Formalizes Section 2.4 of Benjamin Rodatz, Razin A. Shaikh, and Lia Yeh, *Conversational Negation
using Worldly Context in Compositional Distributional Semantics* (`arXiv:2105.05748v1`), under
standard Lean axioms:

1. **Graded $k$-hyponymy and crisp Löwner order** (`\label{eq:khyp}`): `IsKHyponym`,
   `IsCrispHyponym`, equal-trace triviality (`eq_of_isCrispHyponym_of_trace_eq`, van de Wetering
   2018), and `kHyp` with vanishing outside support inclusion (`kHyp_eq_zero_of_not_ker_le`).
2. **Bankova et al. (2019, Theorem 2) and generalized $\khyp$**: `kHypUnclamped`, `maxEigenvalue`,
   `kHypGeneralized`, characteristic-polynomial equality of $B^+ A$ and
   $(B^+)^{1/2} A (B^+)^{1/2}$, $A \sqsubseteq_k B \iff k \le \gamma^{-1}$,
   $\khyp(A, B) = \min(1, \gamma^{-1})$, and $\khyp(A, B) = \gamma^{-1}$ under equal traces.
3. **Spectral error decomposition and measures $\kBA, \kE$** (`\label{equation:error}`,
   `\label{equation:kBA}`, `\label{equation:kE}`): `errorPosPart`, `errorNegPart`, `kBA` in
   $[-1, 1]$, and `kE` with $\|E\|_F \le \|A\|_F$ yielding $\kE(A, B) \in [0, 1]$ on PSD matrices.
4. **Equation (9) (`\label{eq:preservek}`)**: forward Löwner monotonicity for `dg`, `multComp`,
   `diagComp`, and fixed-basis `spiderInBasis`, plus normalized $2 \times 2$ counterexamples over
   any `[RCLike 𝕜]` refuting the converse and Löwner monotonicity of `phaser`, `fuzz`,
   `fuzzSpectral`, and eigenbasis-varying `spider`.
-/

public section

noncomputable section

open Matrix
open scoped ComplexOrder Kronecker MatrixOrder Matrix.Norms.Frobenius InnerProductSpace

namespace Papers.arxiv_2105_05748

/-! ### Section 2.4: Graded Lexical Entailment via Hyponymies -/

section HyponymOrder

variable {n 𝕜 : Type*} [RCLike 𝕜]

/-- **Graded $k$-hyponymy relation** $A \sqsubseteq_k B \iff B - k A \ge 0$ (`\label{eq:khyp}`). -/
@[expose] def IsKHyponym (k : ℝ) (A B : Matrix n n 𝕜) : Prop := (B - k • A).PosSemidef

/-- Definitional expansion of `IsKHyponym`. -/
theorem isKHyponym_def (k : ℝ) (A B : Matrix n n 𝕜) :
    IsKHyponym k A B ↔ (B - k • A).PosSemidef := Iff.rfl

@[grind =] theorem isKHyponym_iff (k : ℝ) (A B : Matrix n n 𝕜) :
    IsKHyponym k A B ↔ (B - k • A).PosSemidef := Iff.rfl

/-- At $k = 0$, $A \sqsubseteq_0 B$ holds if and only if $B$ is positive semidefinite. -/
@[simp] theorem isKHyponym_zero_iff (A B : Matrix n n 𝕜) : IsKHyponym 0 A B ↔ B.PosSemidef := by
  simp [IsKHyponym]

/-- Monotonicity of $A \sqsubseteq_k B$ in $k$. -/
theorem IsKHyponym.mono_left {k₁ k₂ : ℝ} (hk : k₁ ≤ k₂) {A B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (h : IsKHyponym k₂ A B) : IsKHyponym k₁ A B := by
  rw [isKHyponym_iff, show B - k₁ • A = (B - k₂ • A) + (k₂ - k₁) • A by rw [sub_smul]; abel]
  exact h.add (hA.smul (sub_nonneg.mpr hk))

/-- Pseudo-transitivity of $k$-hyponymy: $A \sqsubseteq_{k_1} B$, $B \sqsubseteq_{k_2} C$,
$k_2 \ge 0 \implies A \sqsubseteq_{k_1 k_2} C$. -/
theorem IsKHyponym.trans_mul {k₁ k₂ : ℝ} (hk₂ : 0 ≤ k₂) {A B C : Matrix n n 𝕜}
    (hAB : IsKHyponym k₁ A B) (hBC : IsKHyponym k₂ B C) : IsKHyponym (k₁ * k₂) A C := by
  rw [isKHyponym_iff, show C - (k₁ * k₂) • A = (C - k₂ • B) + k₂ • (B - k₁ • A) by
    rw [smul_sub, smul_smul, mul_comm k₂ k₁]; abel]
  exact hBC.add (hAB.smul hk₂)

/-- Convex mixtures preserve graded $k$-hyponymy. -/
theorem IsKHyponym.convex_comb {k t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    {A₁ B₁ A₂ B₂ : Matrix n n 𝕜} (h₁ : IsKHyponym k A₁ B₁) (h₂ : IsKHyponym k A₂ B₂) :
    IsKHyponym k (t • A₁ + (1 - t) • A₂) (t • B₁ + (1 - t) • B₂) := by
  rw [isKHyponym_iff, show (t • B₁ + (1 - t) • B₂) - k • (t • A₁ + (1 - t) • A₂) =
      t • (B₁ - k • A₁) + (1 - t) • (B₂ - k • A₂) by
    simp only [smul_sub, smul_add, smul_smul, mul_comm k]; abel]
  exact (h₁.smul ht₀).add (h₂.smul (sub_nonneg.mpr ht₁))

/-- **Crisp Löwner order** $A \sqsubseteq B \iff A \sqsubseteq_1 B \iff B - A \ge 0$. -/
@[expose] def IsCrispHyponym (A B : Matrix n n 𝕜) : Prop := (B - A).PosSemidef

/-- Definitional expansion of `IsCrispHyponym`. -/
theorem isCrispHyponym_def (A B : Matrix n n 𝕜) :
    IsCrispHyponym A B ↔ (B - A).PosSemidef := Iff.rfl

@[grind =] theorem isCrispHyponym_iff (A B : Matrix n n 𝕜) :
    IsCrispHyponym A B ↔ (B - A).PosSemidef := Iff.rfl

/-- Crisp Löwner order coincides with $k$-hyponymy at $k = 1$. -/
theorem isCrispHyponym_iff_isKHyponym_one (A B : Matrix n n 𝕜) :
    IsCrispHyponym A B ↔ IsKHyponym 1 A B := by simp [IsCrispHyponym, IsKHyponym]

/-- Crisp Löwner order coincides with `A ≤ B` in `MatrixOrder`. -/
theorem isCrispHyponym_iff_le (A B : Matrix n n 𝕜) : IsCrispHyponym A B ↔ A ≤ B := Iff.rfl

/-- Reflexivity of crisp Löwner order: $A \sqsubseteq A$. -/
@[simp] theorem isCrispHyponym_refl (A : Matrix n n 𝕜) : IsCrispHyponym A A := le_refl A

/-- Antisymmetry of crisp Löwner order. -/
theorem IsCrispHyponym.antisymm {A B : Matrix n n 𝕜}
    (hAB : IsCrispHyponym A B) (hBA : IsCrispHyponym B A) : A = B := le_antisymm hAB hBA

/-- Transitivity of crisp Löwner order. -/
theorem IsCrispHyponym.trans {A B C : Matrix n n 𝕜}
    (hAB : IsCrispHyponym A B) (hBC : IsCrispHyponym B C) : IsCrispHyponym A C := by
  rw [isCrispHyponym_iff] at hAB hBC ⊢; simpa using hBC.add hAB

/-- **Forward direction of Equation `\label{eq:preservek}` for `multComp`**. -/
theorem isCrispHyponym_multComp {A₁ B₁ A₂ B₂ : Matrix n n 𝕜}
    (hA₂ : A₂.PosSemidef) (hB₁ : B₁.PosSemidef)
    (h₁ : IsCrispHyponym A₁ B₁) (h₂ : IsCrispHyponym A₂ B₂) :
    IsCrispHyponym (multComp A₁ A₂) (multComp B₁ B₂) := by
  rw [isCrispHyponym_iff, multComp_def, multComp_def,
    show B₁ ⊙ B₂ - A₁ ⊙ A₂ = (B₁ - A₁) ⊙ A₂ + B₁ ⊙ (B₂ - A₂) by ext i j; simp; ring]
  exact (h₁.hadamard hA₂).add (hB₁.hadamard h₂)

/-- Kronecker products preserve crisp Löwner order on positive semidefinite matrices. -/
theorem IsCrispHyponym.kronecker {m : Type*} [Finite n] [Finite m]
    {A₁ B₁ : Matrix n n 𝕜} {A₂ B₂ : Matrix m m 𝕜}
    (hA₂ : A₂.PosSemidef) (hB₁ : B₁.PosSemidef)
    (h₁ : IsCrispHyponym A₁ B₁) (h₂ : IsCrispHyponym A₂ B₂) :
    IsCrispHyponym (A₁ ⊗ₖ A₂) (B₁ ⊗ₖ B₂) := by
  rw [isCrispHyponym_iff] at h₁ h₂ ⊢
  rw [show B₁ ⊗ₖ B₂ - A₁ ⊗ₖ A₂ = (B₁ - A₁) ⊗ₖ A₂ + B₁ ⊗ₖ (B₂ - A₂) by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [kroneckerMap_apply]; ring]
  exact (h₁.kronecker hA₂).add (hB₁.kronecker h₂)

/-- The **maximum $k$-hyponymy measure** $\khyp(A, B) := \sup \{k \in [0, 1] \mid
A \sqsubseteq_k B\}$ (Equation `\label{eq:khyp}`). -/
def kHyp (A B : Matrix n n 𝕜) : ℝ := sSup {k : ℝ | k ∈ Set.Icc (0 : ℝ) 1 ∧ IsKHyponym k A B}

/-- Definitional expansion of `kHyp`. -/
theorem kHyp_def (A B : Matrix n n 𝕜) :
    kHyp A B = sSup {k : ℝ | k ∈ Set.Icc (0 : ℝ) 1 ∧ IsKHyponym k A B} := by rfl

/-- The **unclamped $k$-hyponymy supremum** $\sup \{k \ge 0 \mid A \sqsubseteq_k B\}$. -/
def kHypUnclamped (A B : Matrix n n 𝕜) : ℝ := sSup {k : ℝ | 0 ≤ k ∧ IsKHyponym k A B}

/-- Definitional expansion of `kHypUnclamped`. -/
theorem kHypUnclamped_def (A B : Matrix n n 𝕜) :
    kHypUnclamped A B = sSup {k : ℝ | 0 ≤ k ∧ IsKHyponym k A B} := by rfl

/-- For positive semidefinite `B`, `kHyp A B ∈ [0, 1]`. -/
theorem kHyp_mem_Icc (A : Matrix n n 𝕜) {B : Matrix n n 𝕜} (hB : B.PosSemidef) :
    kHyp A B ∈ Set.Icc (0 : ℝ) 1 := by
  rw [kHyp_def, Set.mem_Icc]
  have h0 : (0 : ℝ) ∈ {k : ℝ | k ∈ Set.Icc (0 : ℝ) 1 ∧ IsKHyponym k A B} := by simp [hB]
  exact ⟨le_csSup ⟨1, fun _ hk ↦ hk.1.2⟩ h0, csSup_le ⟨0, h0⟩ fun _ hk ↦ hk.1.2⟩

end HyponymOrder

section HyponymFintype

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n]

/-- **Triviality of crisp Löwner order on equal-trace matrices** (van de Wetering 2018). -/
theorem eq_of_isCrispHyponym_of_trace_eq {A B : Matrix n n 𝕜}
    (hAB : IsCrispHyponym A B) (htr : A.trace = B.trace) : A = B :=
  (sub_eq_zero.mp (hAB.trace_eq_zero_iff.mp (by rw [trace_sub, htr, sub_self]))).symm

/-- When $\mathrm{supp}(A) \not\subseteq \mathrm{supp}(B)$ ($\ker B \not\subseteq \ker A$),
$\khyp(A, B) = 0$. -/
theorem kHyp_eq_zero_of_not_ker_le {A B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hker : ¬(LinearMap.ker B.mulVecLin ≤ LinearMap.ker A.mulVecLin)) : kHyp A B = 0 := by
  refine le_antisymm (csSup_le ⟨0, by simp [hB]⟩ fun k hk ↦ ?_) (kHyp_mem_Icc A hB).1
  by_contra hpos; push Not at hpos
  refine hker fun x hx ↦ ?_
  have hkx : (k • A) *ᵥ x = 0 := (hA.smul hpos.le).mulVec_eq_zero_of_posSemidef_sub hk.2 hx
  rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_mulVec] at hkx
  exact (smul_eq_zero.mp hkx).resolve_left (RCLike.ofReal_ne_zero.mpr hpos.ne')

variable [DecidableEq n]

/-- Unitary conjugation preserves graded $k$-hyponymy. -/
theorem isKHyponym_conj_unitary_iff (U : Matrix.unitaryGroup n 𝕜) (k : ℝ) (A B : Matrix n n 𝕜) :
    IsKHyponym k ((U : Matrix n n 𝕜) * A * (U : Matrix n n 𝕜)ᴴ)
      ((U : Matrix n n 𝕜) * B * (U : Matrix n n 𝕜)ᴴ) ↔ IsKHyponym k A B := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' := h.conjTranspose_mul_mul_same (U : Matrix n n 𝕜)
    have hU : (U : Matrix n n 𝕜)ᴴ * (U : Matrix n n 𝕜) = 1 := Unitary.coe_star_mul_self U
    rwa [show (U : Matrix n n 𝕜)ᴴ * ((U : Matrix n n 𝕜) * B * (U : Matrix n n 𝕜)ᴴ -
        k • ((U : Matrix n n 𝕜) * A * (U : Matrix n n 𝕜)ᴴ)) * (U : Matrix n n 𝕜) = B - k • A by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
      simp only [← Matrix.mul_assoc, hU, Matrix.one_mul]
      simp only [Matrix.mul_assoc, hU, Matrix.mul_one]] at h'
  · have h' := h.mul_mul_conjTranspose_same (U : Matrix n n 𝕜)
    rwa [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul] at h'

omit [Fintype n] in
/-- `dg` preserves crisp Löwner order: $A \sqsubseteq B \implies \mathrm{dg}(A) \sqsubseteq
\mathrm{dg}(B)$. -/
theorem isCrispHyponym_dg {A B : Matrix n n 𝕜} (h : IsCrispHyponym A B) :
    IsCrispHyponym (dg A) (dg B) := by
  rw [isCrispHyponym_iff, show dg B - dg A = dg (B - A) by
    ext i j; by_cases hij : i = j <;> simp [hij]]
  exact posSemidef_dg h

/-- **Forward direction of Equation `\label{eq:preservek}` for `diagComp`**. -/
theorem isCrispHyponym_diagComp {A₁ B₁ A₂ B₂ : Matrix n n 𝕜}
    (hA₂ : A₂.PosSemidef) (hB₁ : B₁.PosSemidef)
    (h₁ : IsCrispHyponym A₁ B₁) (h₂ : IsCrispHyponym A₂ B₂) :
    IsCrispHyponym (diagComp A₁ A₂) (diagComp B₁ B₂) := by
  rw [isCrispHyponym_iff, diagComp_eq_diagonal, diagComp_eq_diagonal,
    show Matrix.diagonal (fun i ↦ B₁ i i * B₂ i i) - Matrix.diagonal (fun i ↦ A₁ i i * A₂ i i) =
      Matrix.diagonal (fun i ↦ B₁ i i * B₂ i i - A₁ i i * A₂ i i) by
      ext i j; by_cases hij : i = j <;> simp [hij], posSemidef_diagonal_iff]
  intro i
  rw [show B₁ i i * B₂ i i - A₁ i i * A₂ i i =
      (B₁ i i - A₁ i i) * A₂ i i + B₁ i i * (B₂ i i - A₂ i i) by ring]
  exact add_nonneg (mul_nonneg h₁.diag_nonneg hA₂.diag_nonneg)
    (mul_nonneg hB₁.diag_nonneg h₂.diag_nonneg)

/-- **Forward direction of Equation `\label{eq:preservek}` for `spiderInBasis`**. -/
theorem isCrispHyponym_spiderInBasis (U : Matrix.unitaryGroup n 𝕜) {A₁ B₁ A₂ B₂ : Matrix n n 𝕜}
    (hA₂ : A₂.PosSemidef) (hB₁ : B₁.PosSemidef)
    (h₁ : IsCrispHyponym A₁ B₁) (h₂ : IsCrispHyponym A₂ B₂) :
    IsCrispHyponym (spiderInBasis U A₁ A₂) (spiderInBasis U B₁ B₂) := by
  rw [isCrispHyponym_iff, spiderInBasis_def, spiderInBasis_def,
    show spiderIsometry U * (B₁ ⊗ₖ B₂) * (spiderIsometry U)ᴴ -
        spiderIsometry U * (A₁ ⊗ₖ A₂) * (spiderIsometry U)ᴴ =
      spiderIsometry U * (B₁ ⊗ₖ B₂ - A₁ ⊗ₖ A₂) * (spiderIsometry U)ᴴ by
      rw [Matrix.mul_sub, Matrix.sub_mul]]
  exact (h₁.kronecker hA₂ hB₁ h₂).mul_mul_conjTranspose_same (spiderIsometry U)

end HyponymFintype

/-! ### Bankova et al. (2019, Theorem 2) and Generalized $\khyp$ -/

section BankovaTheorem2

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma cfc_indicator_props {X : Matrix n n 𝕜} (hX : X.IsHermitian)
    (p : ℝ → Prop) [DecidablePred p] :
    (cfc (fun x : ℝ ↦ if p x then (1 : ℝ) else 0) X).IsHermitian ∧
    (cfc (fun x : ℝ ↦ if p x then (1 : ℝ) else 0) X).PosSemidef ∧
    (1 - cfc (fun x : ℝ ↦ if p x then (1 : ℝ) else 0) X).PosSemidef ∧
    cfc (fun x : ℝ ↦ if p x then (1 : ℝ) else 0) X *
      cfc (fun x : ℝ ↦ if p x then (1 : ℝ) else 0) X =
      cfc (fun x : ℝ ↦ if p x then (1 : ℝ) else 0) X := by
  have h1P : 1 - cfc (fun x : ℝ ↦ if p x then (1 : ℝ) else 0) X =
      cfc (fun x : ℝ ↦ if p x then (0 : ℝ) else 1) X := by
    rw [← cfc_const_one ℝ X, ← _root_.cfc_sub (a := X) _ _
      (X.finite_real_spectrum.continuousOn _) (X.finite_real_spectrum.continuousOn _)]
    exact cfc_congr fun x _ ↦ by by_cases hx : p x <;> simp [hx]
  refine ⟨isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ X),
    Matrix.LE.le.posSemidef (cfc_nonneg fun x _ ↦ by by_cases hx : p x <;> simp [hx]),
    h1P ▸ Matrix.LE.le.posSemidef (cfc_nonneg fun x _ ↦ by by_cases hx : p x <;> simp [hx]), ?_⟩
  rw [← _root_.cfc_mul (a := X) _ _ (X.finite_real_spectrum.continuousOn _)
    (X.finite_real_spectrum.continuousOn _)]
  exact cfc_congr fun x _ ↦ by by_cases hx : p x <;> simp [hx]

/-- The largest real eigenvalue $\sup_i \lambda_i(M)$ of a Hermitian matrix `M` (`0` otherwise). -/
def maxEigenvalue (M : Matrix n n 𝕜) : ℝ := by
  classical
  exact if hM : M.IsHermitian then sSup (Set.range hM.eigenvalues) else 0

/-- Expansion of `maxEigenvalue` on a Hermitian matrix `M`. -/
theorem maxEigenvalue_eq_sSup {M : Matrix n n 𝕜} (hM : M.IsHermitian) :
    maxEigenvalue M = sSup (Set.range hM.eigenvalues) := by
  classical
  simp [maxEigenvalue, hM]

/-- **Generalized $k$-hyponymy** $\gamma(A, B)^{-1}$, where $\gamma$ is the maximum eigenvalue
of $(B^+)^{1/2} A (B^+)^{1/2}$ with $B^+ = \mathrm{cfc}(\cdot^{-1}, B)$. -/
def kHypGeneralized (A B : Matrix n n 𝕜) : ℝ :=
  (maxEigenvalue (CFC.sqrt (cfc (fun x : ℝ ↦ x⁻¹) B) * A *
    CFC.sqrt (cfc (fun x : ℝ ↦ x⁻¹) B)))⁻¹

/-- Definitional expansion of `kHypGeneralized`. -/
theorem kHypGeneralized_def (A B : Matrix n n 𝕜) :
    kHypGeneralized A B = (maxEigenvalue (CFC.sqrt (cfc (fun x : ℝ ↦ x⁻¹) B) * A *
      CFC.sqrt (cfc (fun x : ℝ ↦ x⁻¹) B)))⁻¹ := by rfl

private lemma posSemidef_cfc_inv {B : Matrix n n 𝕜} (hB : B.PosSemidef) :
    (cfc (fun x : ℝ ↦ x⁻¹) B).PosSemidef :=
  Matrix.LE.le.posSemidef (cfc_nonneg fun _ hx ↦ inv_nonneg.mpr
    (spectrum_nonneg_of_nonneg hB.nonneg hx))

/-- For $B \ge 0$ with $B^+ = \mathrm{cfc}(\cdot^{-1}, B)$, $B^+ A$ and
$(B^+)^{1/2} A (B^+)^{1/2}$ have the same characteristic polynomial. -/
theorem charpoly_cfc_inv_mul_eq_sqrt_mul_mul_sqrt (A : Matrix n n 𝕜) {B : Matrix n n 𝕜}
    (hB : B.PosSemidef) :
    (cfc (fun x : ℝ ↦ x⁻¹) B * A).charpoly =
      (CFC.sqrt (cfc (fun x : ℝ ↦ x⁻¹) B) * A * CFC.sqrt (cfc (fun x : ℝ ↦ x⁻¹) B)).charpoly := by
  set S := cfc (fun x : ℝ ↦ x⁻¹) B; set R := CFC.sqrt S
  calc (S * A).charpoly = ((R * R) * A).charpoly := by
        rw [CFC.sqrt_mul_sqrt_self S (posSemidef_cfc_inv hB).nonneg]
    _ = (R * (R * A)).charpoly := by rw [Matrix.mul_assoc]
    _ = ((R * A) * R).charpoly := Matrix.charpoly_mul_comm R (R * A)

private lemma sqrt_cfc_eq {B : Matrix n n 𝕜} {f : ℝ → ℝ} (hf : ∀ x ∈ spectrum ℝ B, 0 ≤ f x) :
    CFC.sqrt (cfc f B) = cfc (fun x ↦ Real.sqrt (f x)) B := by
  refine (CFC.sqrt_eq_iff _ _ (cfc_nonneg hf) (cfc_nonneg fun _ _ ↦ Real.sqrt_nonneg _)).mpr ?_
  rw [← _root_.cfc_mul (a := B) _ _ (B.finite_real_spectrum.continuousOn _)
    (B.finite_real_spectrum.continuousOn _)]
  exact cfc_congr fun x hx ↦ Real.mul_self_sqrt (hf x hx)

private lemma sqrt_mul_sqrt_cfc_inv {B : Matrix n n 𝕜} (hB : B.PosSemidef) :
    let P := cfc (fun x : ℝ ↦ if x ≠ 0 then (1 : ℝ) else 0) B
    CFC.sqrt B * CFC.sqrt (cfc (fun x : ℝ ↦ x⁻¹) B) = P ∧
      CFC.sqrt (cfc (fun x : ℝ ↦ x⁻¹) B) * CFC.sqrt B = P := by
  have hS : CFC.sqrt B = cfc Real.sqrt B := by
    have h := sqrt_cfc_eq (B := B) (f := id) (fun _ hx ↦ spectrum_nonneg_of_nonneg hB.nonneg hx)
    simpa [cfc_id' ℝ B hB.1.isSelfAdjoint] using h
  have hR : CFC.sqrt (cfc (fun x : ℝ ↦ x⁻¹) B) = cfc (fun x : ℝ ↦ Real.sqrt x⁻¹) B :=
    sqrt_cfc_eq (fun _ hx ↦ inv_nonneg.mpr (spectrum_nonneg_of_nonneg hB.nonneg hx))
  have h1 : CFC.sqrt B * CFC.sqrt (cfc (fun x : ℝ ↦ x⁻¹) B) =
      cfc (fun x : ℝ ↦ if x ≠ 0 then (1 : ℝ) else 0) B := by
    rw [hS, hR, ← _root_.cfc_mul (a := B) _ _ (B.finite_real_spectrum.continuousOn _)
      (B.finite_real_spectrum.continuousOn _)]
    refine cfc_congr fun x hx ↦ ?_
    by_cases hx' : x = 0
    · subst hx'; simp
    · simp only [hx', ne_eq, not_false_eq_true, ↓reduceIte]
      rw [← Real.sqrt_mul (spectrum_nonneg_of_nonneg hB.nonneg hx), mul_inv_cancel₀ hx',
        Real.sqrt_one]
  refine ⟨h1, ?_⟩
  rw [← h1, hS, hR, ← _root_.cfc_mul (a := B) _ _ (B.finite_real_spectrum.continuousOn _)
    (B.finite_real_spectrum.continuousOn _), ← _root_.cfc_mul (a := B) _ _
    (B.finite_real_spectrum.continuousOn _) (B.finite_real_spectrum.continuousOn _)]
  exact cfc_congr fun _ _ ↦ mul_comm _ _

private lemma sqrt_conj_sqrt_cfc_inv_eq {A B : Matrix n n 𝕜} (hA : A.PosSemidef)
    (hB : B.PosSemidef) (hker : LinearMap.ker B.mulVecLin ≤ LinearMap.ker A.mulVecLin) :
    CFC.sqrt B * (CFC.sqrt (cfc (fun x : ℝ ↦ x⁻¹) B) * A *
      CFC.sqrt (cfc (fun x : ℝ ↦ x⁻¹) B)) * CFC.sqrt B = A := by
  set P := cfc (fun x : ℝ ↦ if x ≠ 0 then (1 : ℝ) else 0) B
  set Q := cfc (fun x : ℝ ↦ if x = 0 then (1 : ℝ) else 0) B
  obtain ⟨hSR, hRS⟩ := sqrt_mul_sqrt_cfc_inv hB
  have hPQ : P + Q = 1 := by
    rw [← _root_.cfc_add (a := B) _ _ (B.finite_real_spectrum.continuousOn _)
      (B.finite_real_spectrum.continuousOn _)]
    exact (cfc_congr fun x _ ↦ by by_cases hx : x = 0 <;> simp [hx]).trans (cfc_const_one ℝ B)
  have hBQ : B * Q = 0 := by
    rw [hB.1.mul_cfc]
    exact (cfc_congr fun x _ ↦ by by_cases hx : x = 0 <;> simp [hx]).trans (cfc_const_zero ℝ B)
  have hAQ : A * Q = 0 := by
    ext i j
    have hv : B.mulVecLin (Q *ᵥ Pi.single j 1) = 0 := by
      change B *ᵥ (Q *ᵥ Pi.single j 1) = 0; rw [Matrix.mulVec_mulVec, hBQ, Matrix.zero_mulVec]
    have hAv : A *ᵥ (Q *ᵥ Pi.single j 1) = 0 := hker hv
    rw [Matrix.mulVec_mulVec] at hAv; simpa [Matrix.mulVec_single] using congrFun hAv i
  have hAP : A * P = A := by
    have h := congrArg (A * ·) hPQ; rwa [Matrix.mul_add, hAQ, add_zero, Matrix.mul_one] at h
  have hP_herm : P.IsHermitian := (cfc_indicator_props hB.1 (· ≠ 0)).1
  have hPA : P * A = A := by
    simpa only [conjTranspose_mul, hP_herm.eq, hA.1.eq] using congrArg Matrix.conjTranspose hAP
  calc CFC.sqrt B * (CFC.sqrt (cfc (fun x : ℝ ↦ x⁻¹) B) * A *
          CFC.sqrt (cfc (fun x : ℝ ↦ x⁻¹) B)) * CFC.sqrt B
      = (CFC.sqrt B * CFC.sqrt (cfc (fun x : ℝ ↦ x⁻¹) B)) * A *
          (CFC.sqrt (cfc (fun x : ℝ ↦ x⁻¹) B) * CFC.sqrt B) := by simp only [Matrix.mul_assoc]
    _ = A := by rw [hSR, hRS, hPA, hAP]

private lemma posSemidef_one_sub_smul_iff {M : Matrix n n 𝕜} (hM : M.IsHermitian) (k : ℝ) :
    (1 - k • M).PosSemidef ↔ ∀ i, k * hM.eigenvalues i ≤ 1 := by
  rw [show 1 - k • M = 1 - (k : 𝕜) • M by rw [RCLike.real_smul_eq_coe_smul (K := 𝕜)],
    hM.one_sub_smul_eq_conjStarAlgAut_diagonal (k : 𝕜), Unitary.conjStarAlgAut_apply,
    IsUnit.posSemidef_star_right_conjugate_iff Unitary.isUnit_coe, posSemidef_diagonal_iff]
  refine forall_congr' fun i ↦ ?_
  rw [← RCLike.ofReal_mul, ← RCLike.ofReal_one, ← RCLike.ofReal_sub, RCLike.ofReal_nonneg,
    sub_nonneg]

/-- Under $\mathrm{supp}(A) \subseteq \mathrm{supp}(B)$ and $A \ne 0$, the largest eigenvalue
$\gamma$ of $(B^+)^{1/2} A (B^+)^{1/2}$ is strictly positive. -/
theorem maxEigenvalue_sqrt_cfc_inv_pos {A B : Matrix n n 𝕜} (hA : A.PosSemidef)
    (hB : B.PosSemidef) (hker : LinearMap.ker B.mulVecLin ≤ LinearMap.ker A.mulVecLin)
    (hA0 : A ≠ 0) :
    0 < maxEigenvalue (CFC.sqrt (cfc (fun x : ℝ ↦ x⁻¹) B) * A *
      CFC.sqrt (cfc (fun x : ℝ ↦ x⁻¹) B)) := by
  set M := CFC.sqrt (cfc (fun x : ℝ ↦ x⁻¹) B) * A * CFC.sqrt (cfc (fun x : ℝ ↦ x⁻¹) B)
  have hM_psd : M.PosSemidef := posSemidef_phaser hA (cfc (fun x : ℝ ↦ x⁻¹) B)
  have hM0 : M ≠ 0 := fun h0 ↦ by
    have hSMS : CFC.sqrt B * M * CFC.sqrt B = A := sqrt_conj_sqrt_cfc_inv_eq hA hB hker
    rw [h0, Matrix.mul_zero, Matrix.zero_mul] at hSMS; exact hA0 hSMS.symm
  have hex : ∃ i : n, 0 < hM_psd.1.eigenvalues i := by
    by_contra hall; push Not at hall
    have hz : ∀ i, hM_psd.1.eigenvalues i = 0 := fun i ↦
      le_antisymm (hall i) (hM_psd.eigenvalues_nonneg i)
    exact hM0 (by rw [← spectral_sum_eigenProjector hM_psd.1]; simp [hz])
  rcases hex with ⟨i, hi⟩
  rw [maxEigenvalue_eq_sSup hM_psd.1]
  exact lt_of_lt_of_le hi (le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self i))

/-- **Bankova et al. (2019, Theorem 2)**: under $\mathrm{supp}(A) \subseteq \mathrm{supp}(B)$
and $A \ne 0$, for every $k \ge 0$, $A \sqsubseteq_k B \iff k \le \gamma^{-1}$. -/
theorem isKHyponym_iff_le_kHypGeneralized {A B : Matrix n n 𝕜} (hA : A.PosSemidef)
    (hB : B.PosSemidef) (hker : LinearMap.ker B.mulVecLin ≤ LinearMap.ker A.mulVecLin)
    (hA0 : A ≠ 0) {k : ℝ} (hk : 0 ≤ k) :
    IsKHyponym k A B ↔ k ≤ kHypGeneralized A B := by
  set R := CFC.sqrt (cfc (fun x : ℝ ↦ x⁻¹) B)
  set M := R * A * R
  set P := cfc (fun x : ℝ ↦ if x ≠ 0 then (1 : ℝ) else 0) B
  have hM : M.IsHermitian := (posSemidef_phaser hA (cfc (fun x : ℝ ↦ x⁻¹) B)).1
  have hγ_pos : 0 < maxEigenvalue M := maxEigenvalue_sqrt_cfc_inv_pos hA hB hker hA0
  obtain ⟨_, _, h1P, hPP⟩ := cfc_indicator_props hB.1 (· ≠ 0)
  obtain ⟨hSR, hRS⟩ := sqrt_mul_sqrt_cfc_inv hB
  have hRBR : R * B * R = P := by
    calc R * B * R = R * (CFC.sqrt B * CFC.sqrt B) * R := by rw [CFC.sqrt_mul_sqrt_self B hB.nonneg]
      _ = (R * CFC.sqrt B) * (CFC.sqrt B * R) := by simp only [Matrix.mul_assoc]
      _ = P := by rw [hRS, hSR, hPP]
  have hiff_M : IsKHyponym k A B ↔ (1 - k • M).PosSemidef := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hconj : (P - k • M).PosSemidef := by
        have h' := h.conjTranspose_mul_mul_same R
        rwa [(Matrix.LE.le.posSemidef (CFC.sqrt_nonneg _)).1.eq, Matrix.mul_sub, Matrix.sub_mul,
          Matrix.mul_smul, Matrix.smul_mul, hRBR] at h'
      rw [show 1 - k • M = (1 - P) + (P - k • M) by abel]; exact h1P.add hconj
    · rw [isKHyponym_iff]
      have h' := h.conjTranspose_mul_mul_same (CFC.sqrt B)
      rwa [(Matrix.LE.le.posSemidef (CFC.sqrt_nonneg B)).1.eq, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul, CFC.sqrt_mul_sqrt_self B hB.nonneg,
        sqrt_conj_sqrt_cfc_inv_eq hA hB hker] at h'
  rw [hiff_M, posSemidef_one_sub_smul_iff hM k, kHypGeneralized_def]
  have hne : (Finset.univ : Finset n).Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have : IsEmpty n := ⟨fun x ↦ by
      have := Finset.mem_univ x; rw [hemp] at this; exact Finset.notMem_empty x this⟩
    linarith [show maxEigenvalue M = 0 by
      rw [maxEigenvalue_eq_sSup hM, Set.range_eq_empty, Real.sSup_empty]]
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ hM.eigenvalues hne
  have hmax : maxEigenvalue M = hM.eigenvalues i₀ := by
    rw [maxEigenvalue_eq_sSup hM]
    refine le_antisymm (csSup_le ⟨_, Set.mem_range_self i₀⟩ ?_)
      (le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self i₀))
    rintro _ ⟨i, rfl⟩; exact hi₀ i (Finset.mem_univ i)
  have hle_iff : (∀ i, k * hM.eigenvalues i ≤ 1) ↔ k * maxEigenvalue M ≤ 1 := by
    rw [hmax]
    exact ⟨fun h ↦ h i₀, fun h i ↦
      le_trans (mul_le_mul_of_nonneg_left (hi₀ i (Finset.mem_univ i)) hk) h⟩
  rw [hle_iff, ← one_div, le_div_iff₀ hγ_pos]

/-- Under $\mathrm{supp}(A) \subseteq \mathrm{supp}(B)$ and $A \ne 0$,
`kHypUnclamped A B = kHypGeneralized A B`. -/
theorem kHypUnclamped_eq_kHypGeneralized {A B : Matrix n n 𝕜} (hA : A.PosSemidef)
    (hB : B.PosSemidef) (hker : LinearMap.ker B.mulVecLin ≤ LinearMap.ker A.mulVecLin)
    (hA0 : A ≠ 0) : kHypUnclamped A B = kHypGeneralized A B := by
  have hset : {k : ℝ | 0 ≤ k ∧ IsKHyponym k A B} = Set.Icc (0 : ℝ) (kHypGeneralized A B) := by
    ext k; simp only [Set.mem_ofPred_eq, Set.mem_Icc]
    exact ⟨fun ⟨hk, h⟩ ↦ ⟨hk, (isKHyponym_iff_le_kHypGeneralized hA hB hker hA0 hk).mp h⟩,
      fun ⟨hk, h⟩ ↦ ⟨hk, (isKHyponym_iff_le_kHypGeneralized hA hB hker hA0 hk).mpr h⟩⟩
  rw [kHypUnclamped_def, hset, kHypGeneralized_def]
  exact csSup_Icc (inv_nonneg.mpr (maxEigenvalue_sqrt_cfc_inv_pos hA hB hker hA0).le)

/-- Under $\mathrm{supp}(A) \subseteq \mathrm{supp}(B)$ and $A \ne 0$,
$\khyp(A, B) = \min(1, \gamma^{-1})$. -/
theorem kHyp_eq_min_one_kHypGeneralized {A B : Matrix n n 𝕜} (hA : A.PosSemidef)
    (hB : B.PosSemidef) (hker : LinearMap.ker B.mulVecLin ≤ LinearMap.ker A.mulVecLin)
    (hA0 : A ≠ 0) : kHyp A B = min 1 (kHypGeneralized A B) := by
  have hset : {k : ℝ | k ∈ Set.Icc (0 : ℝ) 1 ∧ IsKHyponym k A B} =
      Set.Icc (0 : ℝ) (min 1 (kHypGeneralized A B)) := by
    ext k; simp only [Set.mem_ofPred_eq, Set.mem_Icc, le_min_iff]
    exact ⟨fun ⟨⟨hk0, hk1⟩, h⟩ ↦
        ⟨hk0, hk1, (isKHyponym_iff_le_kHypGeneralized hA hB hker hA0 hk0).mp h⟩,
      fun ⟨hk0, hk1, h⟩ ↦
        ⟨⟨hk0, hk1⟩, (isKHyponym_iff_le_kHypGeneralized hA hB hker hA0 hk0).mpr h⟩⟩
  rw [kHyp_def, hset, kHypGeneralized_def]
  exact csSup_Icc (le_min zero_le_one
    (inv_nonneg.mpr (maxEigenvalue_sqrt_cfc_inv_pos hA hB hker hA0).le))

/-- Under equal traces, $\mathrm{supp}(A) \subseteq \mathrm{supp}(B)$, and $A \ne 0$,
$\gamma \ge 1$. -/
theorem one_le_maxEigenvalue_of_trace_eq {A B : Matrix n n 𝕜} (hA : A.PosSemidef)
    (hB : B.PosSemidef) (hker : LinearMap.ker B.mulVecLin ≤ LinearMap.ker A.mulVecLin)
    (hA0 : A ≠ 0) (htr : A.trace = B.trace) :
    1 ≤ maxEigenvalue (CFC.sqrt (cfc (fun x : ℝ ↦ x⁻¹) B) * A *
      CFC.sqrt (cfc (fun x : ℝ ↦ x⁻¹) B)) := by
  set γ := maxEigenvalue (CFC.sqrt (cfc (fun x : ℝ ↦ x⁻¹) B) * A *
    CFC.sqrt (cfc (fun x : ℝ ↦ x⁻¹) B))
  have hγ_pos : 0 < γ := maxEigenvalue_sqrt_cfc_inv_pos hA hB hker hA0
  have hhyp : IsKHyponym (kHypGeneralized A B) A B :=
    (isKHyponym_iff_le_kHypGeneralized hA hB hker hA0 (inv_nonneg.mpr hγ_pos.le)).mpr le_rfl
  have htr_nn : 0 ≤ RCLike.re (B - γ⁻¹ • A).trace := by
    have h := hhyp.trace_nonneg; rw [kHypGeneralized_def] at h; exact (RCLike.nonneg_iff.mp h).1
  have hAtr_pos : 0 < RCLike.re A.trace := by
    refine lt_of_le_of_ne (RCLike.nonneg_iff.mp hA.trace_nonneg).1 fun h0 ↦
      hA0 (hA.trace_eq_zero_iff.mp (RCLike.ext (by simpa using h0.symm)
        (by simpa using (RCLike.nonneg_iff.mp hA.trace_nonneg).2)))
  rw [show RCLike.re (B - γ⁻¹ • A).trace = (1 - γ⁻¹) * RCLike.re A.trace by
    rw [trace_sub, trace_smul, ← htr, map_sub, RCLike.smul_re]; ring] at htr_nn
  exact (inv_le_one_iff₀.mp (sub_nonneg.mp
    (nonneg_of_mul_nonneg_left htr_nn hAtr_pos))).resolve_left (not_le.mpr hγ_pos)

/-- Under equal traces, $\mathrm{supp}(A) \subseteq \mathrm{supp}(B)$, and $A \ne 0$,
$\khyp(A, B) = \gamma^{-1} = \mathrm{kHypGeneralized}(A, B)$ (Bankova et al. 2019, Theorem 2). -/
theorem kHyp_eq_kHypGeneralized_of_trace_eq {A B : Matrix n n 𝕜} (hA : A.PosSemidef)
    (hB : B.PosSemidef) (hker : LinearMap.ker B.mulVecLin ≤ LinearMap.ker A.mulVecLin)
    (hA0 : A ≠ 0) (htr : A.trace = B.trace) : kHyp A B = kHypGeneralized A B := by
  rw [kHyp_eq_min_one_kHypGeneralized hA hB hker hA0, min_eq_right, kHypGeneralized_def]
  exact inv_le_one_of_one_le₀ (one_le_maxEigenvalue_of_trace_eq hA hB hker hA0 htr)

omit [Fintype n] [DecidableEq n] in
/-- The supremum $\khyp(A, B)$ is attained as a true maximum: $A \sqsubseteq_{\khyp(A, B)} B$
for any positive semidefinite matrices $A$ and $B$ (Section 2.4, line 102). -/
theorem isKHyponym_kHyp [Finite n] {A B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    IsKHyponym (kHyp A B) A B := by
  classical
  let : Fintype n := Fintype.ofFinite n
  by_cases hA0 : A = 0
  · subst hA0; simp [isKHyponym_iff, hB]
  · by_cases hker : LinearMap.ker B.mulVecLin ≤ LinearMap.ker A.mulVecLin
    · rw [kHyp_eq_min_one_kHypGeneralized hA hB hker hA0]
      have hnn : 0 ≤ min 1 (kHypGeneralized A B) :=
        le_min zero_le_one (inv_nonneg.mpr (maxEigenvalue_sqrt_cfc_inv_pos hA hB hker hA0).le)
      exact (isKHyponym_iff_le_kHypGeneralized hA hB hker hA0 hnn).mpr (min_le_right _ _)
    · rw [kHyp_eq_zero_of_not_ker_le hA hB hker]; simp [hB]

omit [Fintype n] [DecidableEq n] in
/-- For positive semidefinite matrices $A, B$, $\khyp(A, B) = 1 \iff A \sqsubseteq B$
(Section 2.4, line 109). -/
theorem kHyp_eq_one_iff_isCrispHyponym [Finite n] {A B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    kHyp A B = 1 ↔ IsCrispHyponym A B := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [isCrispHyponym_iff_isKHyponym_one, ← h]
    exact isKHyponym_kHyp hA hB
  · refine le_antisymm (kHyp_mem_Icc A hB).2 ?_
    rw [kHyp_def]
    exact le_csSup ⟨1, fun _ hk ↦ hk.1.2⟩
      ⟨⟨zero_le_one, le_rfl⟩, (isCrispHyponym_iff_isKHyponym_one A B).mp h⟩

end BankovaTheorem2

/-! ### Equations (6)–(8): Spectral Error Terms $D, E$ and Measures $\kBA, \kE$ -/

section ErrorMeasures

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- The positive spectral part $D = (B - A)_+$ in $A + D = B + E$ (`\label{equation:error}`). -/
def errorPosPart (A B : Matrix n n 𝕜) : Matrix n n 𝕜 := cfc (fun x : ℝ ↦ max x 0) (B - A)

/-- The negative spectral part $E = (B - A)_-$ in $A + D = B + E$ (`\label{equation:error}`). -/
def errorNegPart (A B : Matrix n n 𝕜) : Matrix n n 𝕜 := cfc (fun x : ℝ ↦ max (-x) 0) (B - A)

/-- Definitional expansion of `errorPosPart`. -/
theorem errorPosPart_def (A B : Matrix n n 𝕜) :
    errorPosPart A B = cfc (fun x : ℝ ↦ max x 0) (B - A) := by rfl

/-- Definitional expansion of `errorNegPart`. -/
theorem errorNegPart_def (A B : Matrix n n 𝕜) :
    errorNegPart A B = cfc (fun x : ℝ ↦ max (-x) 0) (B - A) := by rfl

/-- `errorPosPart A B` is positive semidefinite. -/
theorem posSemidef_errorPosPart (A B : Matrix n n 𝕜) : (errorPosPart A B).PosSemidef :=
  Matrix.LE.le.posSemidef (cfc_nonneg fun x _ ↦ le_max_right x 0)

/-- `errorNegPart A B` is positive semidefinite. -/
theorem posSemidef_errorNegPart (A B : Matrix n n 𝕜) : (errorNegPart A B).PosSemidef :=
  Matrix.LE.le.posSemidef (cfc_nonneg fun x _ ↦ le_max_right (-x) 0)

/-- Orthogonality of the positive and negative spectral error parts: $D E = 0$. -/
@[simp] theorem errorPosPart_mul_errorNegPart (A B : Matrix n n 𝕜) :
    errorPosPart A B * errorNegPart A B = 0 := by
  rw [errorPosPart_def, errorNegPart_def]
  by_cases hH : (B - A).IsHermitian
  · rw [← _root_.cfc_mul (a := B - A) _ _ ((B - A).finite_real_spectrum.continuousOn _)
      ((B - A).finite_real_spectrum.continuousOn _)]
    refine (cfc_congr fun x _ ↦ ?_).trans (cfc_const_zero ℝ (B - A))
    rcases le_total 0 x with hx | hx
    · rw [max_eq_right (neg_nonpos.mpr hx), mul_zero]
    · rw [max_eq_right hx, zero_mul]
  · have hSA : ¬IsSelfAdjoint (B - A) := by rwa [← isHermitian_iff_isSelfAdjoint]
    simp [cfc_apply_of_not_predicate (B - A) hSA]

/-- For Hermitian matrices $A$ and $B$, $D - E = B - A$. -/
theorem errorPosPart_sub_errorNegPart {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) : errorPosPart A B - errorNegPart A B = B - A := by
  rw [errorPosPart_def, errorNegPart_def,
    ← _root_.cfc_sub (a := B - A) _ _ ((B - A).finite_real_spectrum.continuousOn _)
      ((B - A).finite_real_spectrum.continuousOn _)]
  refine (cfc_congr fun x _ ↦ ?_).trans (cfc_id' ℝ (B - A) (hB.sub hA).isSelfAdjoint)
  rcases le_total 0 x with hx | hx
  · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), sub_zero]
  · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), zero_sub, neg_neg]

/-- **Error decomposition identity** $A + D = B + E$ (Equation `\label{equation:error}`). -/
theorem add_errorPosPart_eq_add_errorNegPart {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) : A + errorPosPart A B = B + errorNegPart A B := by
  calc A + errorPosPart A B
      = A + (errorPosPart A B - errorNegPart A B) + errorNegPart A B := by abel
    _ = B + errorNegPart A B := by rw [errorPosPart_sub_errorNegPart hA hB, add_sub_cancel]

/-- For any matrices $A, B$, $D + E = \mathrm{cfc}(|\cdot|, B - A)$. -/
theorem errorPosPart_add_errorNegPart_eq_cfc_abs (A B : Matrix n n 𝕜) :
    errorPosPart A B + errorNegPart A B = cfc (fun x : ℝ ↦ |x|) (B - A) := by
  rw [errorPosPart_def, errorNegPart_def,
    ← _root_.cfc_add (a := B - A) _ _ ((B - A).finite_real_spectrum.continuousOn _)
      ((B - A).finite_real_spectrum.continuousOn _)]
  refine cfc_congr fun x _ ↦ ?_
  rcases le_total 0 x with hx | hx
  · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), abs_of_nonneg hx, add_zero]
  · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), abs_of_nonpos hx, zero_add]

/-- The **signed eigenvalue-ratio entailment measure** $\kBA(A, B)$ (`\label{equation:kBA}`). -/
def kBA (A B : Matrix n n 𝕜) : ℝ :=
  RCLike.re (errorPosPart A B - errorNegPart A B).trace /
    RCLike.re (errorPosPart A B + errorNegPart A B).trace

/-- Definitional expansion of `kBA`. -/
theorem kBA_def (A B : Matrix n n 𝕜) :
    kBA A B = RCLike.re (errorPosPart A B - errorNegPart A B).trace /
      RCLike.re (errorPosPart A B + errorNegPart A B).trace := by rfl

/-- Equivalence of the two formulas in Equation `\label{equation:kBA}` for Hermitian $A, B$. -/
theorem kBA_eq_sum_eigenvalues_div_sum_abs {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    kBA A B = (∑ i : n, (hB.sub hA).eigenvalues i) / (∑ i : n, |(hB.sub hA).eigenvalues i|) := by
  have hBA : (B - A).IsHermitian := hB.sub hA
  have htr : (errorPosPart A B + errorNegPart A B).trace =
      ∑ i : n, ((|(hB.sub hA).eigenvalues i| : ℝ) : 𝕜) := by
    rw [errorPosPart_add_errorNegPart_eq_cfc_abs]; exact hBA.trace_cfc (fun x : ℝ ↦ |x|)
  rw [kBA_def, errorPosPart_sub_errorNegPart hA hB, htr, hBA.trace_eq_sum_eigenvalues]
  simp [map_sum]

/-- For any two Hermitian matrices $A, B$, $\kBA(A, B) \in [-1, 1]$. -/
theorem kBA_mem_Icc {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    kBA A B ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [kBA_eq_sum_eigenvalues_div_sum_abs hA hB, Set.mem_Icc]
  set d := (hB.sub hA).eigenvalues
  have hden : 0 ≤ ∑ i : n, |d i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg (d i)
  rcases hden.eq_or_lt with h0 | hpos
  · simp [← h0]
  · rw [div_le_iff₀ hpos, le_div_iff₀ hpos, one_mul, neg_one_mul]
    exact ⟨by rw [← Finset.sum_neg_distrib]; exact Finset.sum_le_sum fun i _ ↦
        neg_le_of_abs_le (le_refl |d i|), Finset.sum_le_sum fun i _ ↦ le_abs_self (d i)⟩

/-- The **norm-error entailment measure** $\kE(A, B) := 1 - \|E\|_F / \|A\|_F$
(Equation `\label{equation:kE}`). -/
def kE (A B : Matrix n n 𝕜) : ℝ := 1 - ‖errorNegPart A B‖ / ‖A‖

/-- Definitional expansion of `kE`. -/
theorem kE_def (A B : Matrix n n 𝕜) : kE A B = 1 - ‖errorNegPart A B‖ / ‖A‖ := by rfl

/-- The entailment measure $\kE(A, B)$ is always at most $1$. -/
theorem kE_le_one (A B : Matrix n n 𝕜) : kE A B ≤ 1 := by
  rw [kE_def, sub_le_self_iff]; exact div_nonneg (norm_nonneg _) (norm_nonneg _)

private lemma frobenius_norm_sq_eq_re_trace_mul_self {M : Matrix n n 𝕜} (hM : M.IsHermitian) :
    ‖M‖ ^ 2 = RCLike.re (M * M).trace := by
  rw [Matrix.frobenius_norm_def]
  have hnn : 0 ≤ ∑ i : n, ∑ j : n, ‖M i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]; norm_num
  rw [Matrix.trace, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hji : M j i = star (M i j) := by
    simpa [conjTranspose_apply] using (congrFun (congrFun hM.eq j) i).symm
  rw [hji, mul_comm, RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]

omit [DecidableEq n] in
private lemma re_trace_mul_self_le {X Y : Matrix n n 𝕜}
    (hX : X.PosSemidef) (hXY : (Y - X).PosSemidef) :
    RCLike.re (X * X).trace ≤ RCLike.re (Y * Y).trace := by
  classical
  have hY : Y.PosSemidef := by rw [show Y = X + (Y - X) by abel]; exact hX.add hXY
  have htr : (Y * Y).trace - (X * X).trace = ((Y - X) * (Y + X)).trace := by
    rw [show (Y - X) * (Y + X) = Y * Y + Y * X - X * Y - X * X by
      rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add]; abel,
      trace_sub, trace_sub, trace_add, Matrix.trace_mul_comm Y X]; ring
  have hnn : 0 ≤ RCLike.re ((Y - X) * (Y + X)).trace := by
    rw [← Matrix.trace_mul_comm (Y + X), ← hXY.trace_sqrt_mul_mul_sqrt (Y + X)]
    exact (RCLike.nonneg_iff.mp (posSemidef_phaser (hY.add hX) (Y - X)).trace_nonneg).1
  linarith [show RCLike.re (Y * Y).trace - RCLike.re (X * X).trace =
      RCLike.re ((Y - X) * (Y + X)).trace by rw [← map_sub, htr]]

/-- For any positive semidefinite matrices $A, B$, $\|E\|_F \le \|A\|_F$. -/
theorem norm_errorNegPart_le_norm {A B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : ‖errorNegPart A B‖ ≤ ‖A‖ := by
  set E := errorNegPart A B
  set P := cfc (fun x : ℝ ↦ if x < 0 then (1 : ℝ) else 0) (B - A)
  have hBA : (B - A).IsHermitian := hB.1.sub hA.1
  have hE_psd : E.PosSemidef := posSemidef_errorNegPart A B
  obtain ⟨hP_herm, hP_psd, h1P_psd, hPP⟩ := cfc_indicator_props hBA (· < 0)
  have hE_eq : E = P * (A - B) * P := by
    have hPBA : P * (B - A) * P = -E := by
      dsimp only [E]
      rw [hBA.cfc_mul, ← _root_.cfc_mul (a := B - A) _ _
        ((B - A).finite_real_spectrum.continuousOn _)
        ((B - A).finite_real_spectrum.continuousOn _),
        errorNegPart_def, ← _root_.cfc_neg (a := B - A) (fun x : ℝ ↦ max (-x) 0)]
      refine cfc_congr fun x _ ↦ ?_
      by_cases hx : x < 0
      · simp only [hx, ↓reduceIte, one_mul, mul_one]
        rw [max_eq_left (by linarith : 0 ≤ -x), neg_neg]
      · simp only [hx, ↓reduceIte, zero_mul, mul_zero]
        rw [max_eq_right (by linarith : -x ≤ 0), neg_zero]
    rw [show P * (A - B) * P = -(P * (B - A) * P) by
      rw [show A - B = -(B - A) by abel, Matrix.mul_neg, Matrix.neg_mul], hPBA, neg_neg]
  have hEPAP : (P * A * P - E).PosSemidef := by
    rw [show P * A * P - E = P * B * P by rw [hE_eq, Matrix.mul_sub, Matrix.sub_mul]; abel]
    have h := hB.conjTranspose_mul_mul_same P; rwa [hP_herm.eq] at h
  have hstep2 : ((P * A * P) * (P * A * P)).trace =
      ((CFC.sqrt A * P * CFC.sqrt A) * (CFC.sqrt A * P * CFC.sqrt A)).trace := by
    rw [hA.trace_sqrt_mul_mul_sqrt_mul_self P]
    calc ((P * A * P) * (P * A * P)).trace
        = (P * A * (P * P) * A * P).trace := by simp only [Matrix.mul_assoc]
      _ = ((P * A * P * A) * P).trace := by rw [hPP]
      _ = (P * (P * A * P * A)).trace := Matrix.trace_mul_comm (P * A * P * A) P
      _ = ((P * P) * A * P * A).trace := by simp only [Matrix.mul_assoc]
      _ = (P * A * P * A).trace := by rw [hPP]
  have hASPS : (A - CFC.sqrt A * P * CFC.sqrt A).PosSemidef := by
    rw [show A - CFC.sqrt A * P * CFC.sqrt A = CFC.sqrt A * (1 - P) * CFC.sqrt A by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, CFC.sqrt_mul_sqrt_self A hA.nonneg]]
    simpa only [(Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A)).1.eq] using
      h1P_psd.conjTranspose_mul_mul_same (CFC.sqrt A)
  have hsq : ‖E‖ ^ 2 ≤ ‖A‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_re_trace_mul_self hE_psd.1,
      frobenius_norm_sq_eq_re_trace_mul_self hA.1]
    exact le_trans (re_trace_mul_self_le hE_psd hEPAP)
      (by rw [hstep2]; exact re_trace_mul_self_le (posSemidef_phaser hP_psd A) hASPS)
  nlinarith [norm_nonneg E, norm_nonneg A]

/-- For positive semidefinite matrices $A, B$, $\kE(A, B) \ge 0$. -/
theorem kE_nonneg {A B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ kE A B := by
  rw [kE_def, sub_nonneg]; exact div_le_one_of_le₀ (norm_errorNegPart_le_norm hA hB) (norm_nonneg A)

/-- For positive semidefinite matrices $A, B$, $\kE(A, B) \in [0, 1]$. -/
theorem kE_mem_Icc {A B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    kE A B ∈ Set.Icc (0 : ℝ) 1 := ⟨kE_nonneg hA hB, kE_le_one A B⟩

end ErrorMeasures

/-! ### Counterexamples for Equation (9) (`\label{eq:preservek}`) -/

section Counterexamples

/-- **Counterexample to the backward direction ($\Longleftarrow$) of Equation
`\label{eq:preservek}`** over any `[RCLike 𝕜]` with $2 \times 2$ positive definite normalized
density matrices. -/
theorem not_isCrispHyponym_converse_multComp {𝕜 : Type*} [RCLike 𝕜] :
    ∃ A₁ B₁ A₂ B₂ : Matrix (Fin 2) (Fin 2) 𝕜,
      A₁.PosDef ∧ B₁.PosDef ∧ A₂.PosDef ∧ B₂.PosDef ∧
      IsNormalizedDensity A₁ ∧ IsNormalizedDensity B₁ ∧
      IsNormalizedDensity A₂ ∧ IsNormalizedDensity B₂ ∧
      IsCrispHyponym (multComp A₁ A₂) (multComp B₁ B₂) ∧
      IsCrispHyponym (diagComp A₁ A₂) (diagComp B₁ B₂) ∧
      IsCrispHyponym (spiderInBasis 1 A₁ A₂) (spiderInBasis 1 B₁ B₂) ∧
      ¬IsCrispHyponym A₁ B₁ := by
  let mkD : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) 𝕜 := fun d ↦ Matrix.diagonal (fun i ↦ (d i : 𝕜))
  let A₁ := mkD ![1, 1 / 2]; let B₁ := mkD ![1 / 2, 1 / 2]
  let A₂ := mkD ![1 / 4, 1 / 2]; let B₂ := mkD ![1, 1 / 2]
  have hgood : ∀ d : Fin 2 → ℝ, (∀ i, 0 < d i ∧ d i ≤ 1) →
      (mkD d).PosDef ∧ IsNormalizedDensity (mkD d) := fun d hd ↦ by
    have hpd : (mkD d).PosDef := by
      rw [posDef_diagonal_iff]; exact fun i ↦ RCLike.ofReal_pos.mpr (hd i).1
    refine ⟨hpd, hpd.posSemidef, ?_⟩
    rw [show (1 : Matrix (Fin 2) (Fin 2) 𝕜) - mkD d = mkD (fun i ↦ 1 - d i) by
      ext i j; fin_cases i <;> fin_cases j <;> simp [mkD], posSemidef_diagonal_iff]
    exact fun i ↦ RCLike.ofReal_nonneg.mpr (sub_nonneg.mpr (hd i).2)
  have hmult_mkD : ∀ a b : Fin 2 → ℝ, multComp (mkD a) (mkD b) = mkD (fun i ↦ a i * b i) := by
    intro a b; ext i j; by_cases hij : i = j <;> simp [mkD, multComp_apply, hij]
  have hdiag_mkD : ∀ a b : Fin 2 → ℝ, diagComp (mkD a) (mkD b) = mkD (fun i ↦ a i * b i) := by
    intro a b; ext i j; by_cases hij : i = j <;> simp [mkD, diagComp_eq_diagonal, hij]
  have hsub_mkD : ∀ a b : Fin 2 → ℝ, mkD a - mkD b = mkD (fun i ↦ a i - b i) := by
    intro a b; ext i j; by_cases hij : i = j <;> simp [mkD, hij]
  have hmult : IsCrispHyponym (multComp A₁ A₂) (multComp B₁ B₂) := by
    rw [isCrispHyponym_iff, hmult_mkD, hmult_mkD, hsub_mkD, posSemidef_diagonal_iff]
    exact fun i ↦ RCLike.ofReal_nonneg.mpr (by fin_cases i <;> norm_num)
  have hdiag : IsCrispHyponym (diagComp A₁ A₂) (diagComp B₁ B₂) := by
    rw [isCrispHyponym_iff, hdiag_mkD, hdiag_mkD, hsub_mkD, posSemidef_diagonal_iff]
    exact fun i ↦ RCLike.ofReal_nonneg.mpr (by fin_cases i <;> norm_num)
  have hnot : ¬IsCrispHyponym A₁ B₁ := by
    rw [isCrispHyponym_iff, hsub_mkD]; intro hpsd
    have h0 : (0 : 𝕜) ≤ (mkD (fun i ↦ (![1 / 2, 1 / 2] : Fin 2 → ℝ) i - ![1, 1 / 2] i)) 0 0 :=
      hpsd.diag_nonneg
    simp only [mkD, Matrix.diagonal_apply_eq, RCLike.ofReal_nonneg] at h0; norm_num at h0
  obtain ⟨h1p, h1n⟩ := hgood ![1, 1 / 2] (fun i ↦ by fin_cases i <;> norm_num)
  obtain ⟨h2p, h2n⟩ := hgood ![1 / 2, 1 / 2] (fun i ↦ by fin_cases i <;> norm_num)
  obtain ⟨h3p, h3n⟩ := hgood ![1 / 4, 1 / 2] (fun i ↦ by fin_cases i <;> norm_num)
  exact ⟨A₁, B₁, A₂, B₂, h1p, h2p, h3p, h1p, h1n, h2n, h3n, h1n,
    hmult, hdiag, by simpa [spiderInBasis_one_eq_multComp] using hmult, hnot⟩

private lemma exists_normalizedDensity_sq_not_isCrispHyponym {𝕜 : Type*} [RCLike 𝕜] :
    ∃ A B : Matrix (Fin 2) (Fin 2) 𝕜,
      IsNormalizedDensity A ∧ IsNormalizedDensity B ∧
      IsCrispHyponym A B ∧ ¬IsCrispHyponym (A * A) (B * B) := by
  let c : 𝕜 := ((1 / 3 : ℝ) : 𝕜)
  let A : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![c, 0], ![0, 0]]
  let P : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![c, c], ![c, c]]
  let B : Matrix (Fin 2) (Fin 2) 𝕜 := A + P
  have hc_nn : (0 : 𝕜) ≤ c := RCLike.ofReal_nonneg.mpr (by norm_num)
  have hc_star : star c = c := RCLike.conj_ofReal (1 / 3 : ℝ)
  have hA_psd : A.PosSemidef := posSemidef_iff_dotProduct_mulVec.mpr
    ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [A, hc_star], fun x ↦ by
      rw [show star x ⬝ᵥ (A *ᵥ x) = c * (star (x 0) * x 0) by
        simp [A, dotProduct, mulVec, Fin.sum_univ_two]; ring]
      exact mul_nonneg hc_nn (star_mul_self_nonneg _)⟩
  have h1A_psd : (1 - A).PosSemidef := posSemidef_iff_dotProduct_mulVec.mpr
    ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [A, hc_star], fun x ↦ by
      rw [show star x ⬝ᵥ ((1 - A) *ᵥ x) = (1 - c) * (star (x 0) * x 0) + star (x 1) * x 1 by
        simp [A, dotProduct, mulVec, Fin.sum_univ_two]; ring]
      have h1c : (0 : 𝕜) ≤ 1 - c := by
        rw [show (1 : 𝕜) - c = ((2 / 3 : ℝ) : 𝕜) by dsimp only [c]; push_cast; ring]
        exact RCLike.ofReal_nonneg.mpr (by norm_num)
      exact add_nonneg (mul_nonneg h1c (star_mul_self_nonneg _)) (star_mul_self_nonneg _)⟩
  have hP_psd : P.PosSemidef := posSemidef_iff_dotProduct_mulVec.mpr
    ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [P, hc_star], fun x ↦ by
      rw [show star x ⬝ᵥ (P *ᵥ x) = c * (star (x 0 + x 1) * (x 0 + x 1)) by
        simp [P, dotProduct, mulVec, Fin.sum_univ_two, star_add]; ring]
      exact mul_nonneg hc_nn (star_mul_self_nonneg _)⟩
  have h1B_psd : (1 - B).PosSemidef := posSemidef_iff_dotProduct_mulVec.mpr
    ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [B, A, P, hc_star], fun x ↦ by
      have hc3 : (3 : 𝕜) * c = 1 := by dsimp only [c]; push_cast; ring
      rw [show star x ⬝ᵥ ((1 - B) *ᵥ x) =
          c * (star (x 0 - x 1) * (x 0 - x 1)) + c * (star (x 1) * x 1) by
        simp [B, A, P, dotProduct, mulVec, Fin.sum_univ_two, star_sub]
        linear_combination -(starRingEnd 𝕜 (x 0) * x 0 + starRingEnd 𝕜 (x 1) * x 1) * hc3]
      exact add_nonneg (mul_nonneg hc_nn (star_mul_self_nonneg _))
        (mul_nonneg hc_nn (star_mul_self_nonneg _))⟩
  have hAB : IsCrispHyponym A B := by
    rw [isCrispHyponym_iff, show B - A = P from add_sub_cancel_left A P]; exact hP_psd
  refine ⟨A, B, ⟨hA_psd, h1A_psd⟩, ⟨hA_psd.add hP_psd, h1B_psd⟩, hAB, ?_⟩
  rw [isCrispHyponym_iff]; intro hpsd
  let w : Fin 2 → 𝕜 := ![2, -3]
  have hq := hpsd.dotProduct_mulVec_nonneg w
  have hval : star w ⬝ᵥ ((B * B - A * A) *ᵥ w) = ((-2 / 9 : ℝ) : 𝕜) := by
    rw [show star w ⬝ᵥ ((B * B - A * A) *ᵥ w) = -(2 : 𝕜) * c ^ 2 by
      simp [B, A, P, w, dotProduct, mulVec, Fin.sum_univ_two, map_ofNat, map_neg]; ring]
    dsimp only [c]; push_cast; ring
  rw [hval, RCLike.ofReal_nonneg] at hq; norm_num at hq

/-- **`phaser` does not preserve crisp Löwner order** over any `[RCLike 𝕜]`. -/
theorem exists_not_isCrispHyponym_phaser {𝕜 : Type*} [RCLike 𝕜] :
    ∃ A₁ B₁ A₂ B₂ : Matrix (Fin 2) (Fin 2) 𝕜,
      IsNormalizedDensity A₁ ∧ IsNormalizedDensity B₁ ∧
      IsNormalizedDensity A₂ ∧ IsNormalizedDensity B₂ ∧
      IsCrispHyponym A₁ B₁ ∧ IsCrispHyponym A₂ B₂ ∧
      ¬IsCrispHyponym (phaser A₁ A₂) (phaser B₁ B₂) := by
  rcases exists_normalizedDensity_sq_not_isCrispHyponym (𝕜 := 𝕜) with ⟨A, B, hA, hB, hAB, hsq⟩
  exact ⟨A, B, A, B, hA, hB, hA, hB, hAB, hAB, by
    rwa [phaser_self_eq_mul_self hA.1, phaser_self_eq_mul_self hB.1]⟩

/-- **`fuzz` does not preserve crisp Löwner order** over any `[RCLike 𝕜]`. -/
theorem exists_not_isCrispHyponym_fuzz {𝕜 : Type*} [RCLike 𝕜] :
    ∃ A₁ B₁ A₂ B₂ : Matrix (Fin 2) (Fin 2) 𝕜,
      IsNormalizedDensity A₁ ∧ IsNormalizedDensity B₁ ∧
      IsNormalizedDensity A₂ ∧ IsNormalizedDensity B₂ ∧
      IsCrispHyponym A₁ B₁ ∧ IsCrispHyponym A₂ B₂ ∧
      ∀ hA₂ : A₂.IsHermitian, ∀ hB₂ : B₂.IsHermitian,
        ¬IsCrispHyponym (fuzz A₁ hA₂) (fuzz B₁ hB₂) := by
  rcases exists_normalizedDensity_sq_not_isCrispHyponym (𝕜 := 𝕜) with ⟨A, B, hA, hB, hAB, hsq⟩
  exact ⟨A, B, A, B, hA, hB, hA, hB, hAB, hAB, fun hA₂ hB₂ ↦ by
    rwa [fuzz_self_eq_mul_self hA₂, fuzz_self_eq_mul_self hB₂]⟩

/-- **Canonical eigenspace `fuzzSpectral` does not preserve crisp Löwner order** over any
`[RCLike 𝕜]`. -/
theorem exists_not_isCrispHyponym_fuzzSpectral {𝕜 : Type*} [RCLike 𝕜] :
    ∃ A₁ B₁ A₂ B₂ : Matrix (Fin 2) (Fin 2) 𝕜,
      IsNormalizedDensity A₁ ∧ IsNormalizedDensity B₁ ∧
      IsNormalizedDensity A₂ ∧ IsNormalizedDensity B₂ ∧
      IsCrispHyponym A₁ B₁ ∧ IsCrispHyponym A₂ B₂ ∧
      ∀ hA₂ : A₂.IsHermitian, ∀ hB₂ : B₂.IsHermitian,
        ¬IsCrispHyponym (fuzzSpectral A₁ hA₂) (fuzzSpectral B₁ hB₂) := by
  rcases exists_normalizedDensity_sq_not_isCrispHyponym (𝕜 := 𝕜) with ⟨A, B, hA, hB, hAB, hsq⟩
  exact ⟨A, B, A, B, hA, hB, hA, hB, hAB, hAB, fun hA₂ hB₂ ↦ by
    rwa [fuzzSpectral_self_eq_mul_self hA₂, fuzzSpectral_self_eq_mul_self hB₂]⟩

/-- **Eigenbasis-varying `spider` does not preserve crisp Löwner order** over any `[RCLike 𝕜]`
(whereas fixed-basis `spiderInBasis U` is monotone by `isCrispHyponym_spiderInBasis`). -/
theorem exists_not_isCrispHyponym_spider {𝕜 : Type*} [RCLike 𝕜] :
    ∃ A₁ B₁ A₂ B₂ : Matrix (Fin 2) (Fin 2) 𝕜,
      IsNormalizedDensity A₁ ∧ IsNormalizedDensity B₁ ∧
      IsNormalizedDensity A₂ ∧ IsNormalizedDensity B₂ ∧
      IsCrispHyponym A₁ B₁ ∧ IsCrispHyponym A₂ B₂ ∧
      ∀ hA₂ : A₂.IsHermitian, ∀ hB₂ : B₂.IsHermitian,
        ¬IsCrispHyponym (spider A₁ hA₂) (spider B₁ hB₂) := by
  rcases exists_normalizedDensity_sq_not_isCrispHyponym (𝕜 := 𝕜) with ⟨A, B, hA, hB, hAB, hsq⟩
  exact ⟨A, B, A, B, hA, hB, hA, hB, hAB, hAB, fun hA₂ hB₂ ↦ by
    rwa [spider_eq_fuzz, spider_eq_fuzz, fuzz_self_eq_mul_self hA₂, fuzz_self_eq_mul_self hB₂]⟩

end Counterexamples

end Papers.arxiv_2105_05748
