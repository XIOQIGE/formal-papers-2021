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

public import Papers.arxiv_2105_05748.LogicalNegation

/-!
# Appendix A: Order-Reversal and Composition Theorems for Logical Negations

Formalizes Appendix A (`sections/Appendix.tex`) of Benjamin Rodatz, Razin A. Shaikh, and Lia Yeh,
*Conversational Negation using Worldly Context in Compositional Distributional Semantics*
(`arXiv:2105.05748v1`), under standard Lean axioms:

1. **Appendix A.1 — Support inverse reverses $k$-hyponymy** (`\label{sec:inversekhyp}`):
   - Theorem 1 (`\label{theorem:suppinvkhyp}`): `theorem_suppinvkhyp`, showing
     $A \sqsubseteq_k B \iff \neg_{\mathrm{supp}} B \sqsubseteq_k \neg_{\mathrm{supp}} A$ for
     positive semidefinite $A, B$ with $\mathrm{rank}(A) = \mathrm{rank}(B)$ and $k \ge 0$,
     together with `kHyp_negSupp_eq`, `kHypUnclamped_negSupp_eq`, and Equation (22)
     (`isCrispHyponym_negSupp_iff`, `\label{eq:suppinvLowner}`).
   - Corollary 1 (`\label{cor:invkhyp}`): `cor_invkhyp` and `kHyp_inv_eq` for positive-definite
     density matrices, plus a singular rank-$1$ non-vacuity witness
     (`theorem_suppinvkhyp_nonvacuity`).
2. **Appendix A.2 — Matrix inverse and $\kBA$ in a shared eigenbasis** (`\label{sec:inversekBA}`):
   - Exact weighted eigenvalue formula (`kBA_inv_same_eigenbasis_eq`, Equation (31),
     `\label{eq:inversekBA2}`), explicit unit-trace positive-definite $2 \times 2$ counterexample
     over any `[RCLike 𝕜]` (`theorem_inversekBA_counterexample`) and universal refutation
     (`not_theorem_inversekBA`), standing-hypothesis non-vacuity
     (`theorem_inversekBA_hypotheses_nonvacuity`), and sharp sufficient repairs
     (`theorem_inversekBA_of_mul_const`, `theorem_inversekBA_of_isCrispHyponym`).
3. **Appendix A.3 — Composing with $\neg_{\mathrm{supp}}$ or $\neg_{\mathrm{inv}}$**
   (`\label{theorem:compmaxmixed}`, `\label{cor:compmaxmixed}`):
   - Theorem 3 (`theorem_compmaxmixed_spiderInBasis`, `theorem_compmaxmixed_spider`,
     `theorem_compmaxmixed_fuzz`, `theorem_compmaxmixed_fuzzSpectral`,
     `theorem_compmaxmixed_phaser`, `theorem_compmaxmixed`): composing $X$ with
     $\neg_{\mathrm{supp}} X$ yields $\mathrm{suppProj}(X)$.
   - Corollary 2 (`cor_compmaxmixed_spiderInBasis`, `cor_compmaxmixed_spider_left`,
     `cor_compmaxmixed_fuzz_left`, `cor_compmaxmixed_fuzzInBasis`,
     `cor_compmaxmixed_fuzzSpectral`, `cor_compmaxmixed_spider_of_disjoint`,
     `exists_spiderInBasis_negInv_ne_half_suppProj`, `cor_compmaxmixed_phaser`,
     `cor_compmaxmixed`): composing $X$ with $\neg_{\mathrm{inv}, t} X$ yields
     $t • \mathrm{suppProj}(X)$, together with the basis-degeneracy witness for `spider` when
     a nonzero eigenvalue of $X$ collides with the kernel eigenvalue of $\neg_{\mathrm{inv}} X$.
-/

public section

noncomputable section

open Filter Matrix Topology
open scoped ComplexOrder Kronecker MatrixOrder Matrix.Norms.Frobenius InnerProductSpace

namespace Papers.arxiv_2105_05748

private lemma cfc_diagonal_ofReal {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (f : ℝ → ℝ) (d : n → ℝ) :
    cfc f (Matrix.diagonal fun i : n ↦ (d i : 𝕜)) =
      Matrix.diagonal fun i : n ↦ (f (d i) : 𝕜) := by
  have hD : (Matrix.diagonal fun i : n ↦ (d i : 𝕜)).IsHermitian := by
    rw [isHermitian_diagonal_iff]; intro i; exact RCLike.conj_ofReal (d i)
  ext i j; let e : n → 𝕜 := Pi.single j 1
  have hv : (Matrix.diagonal fun k : n ↦ (d k : 𝕜)).toEuclideanLin (WithLp.toLp 2 e) =
      (d j : 𝕜) • WithLp.toLp 2 e := by
    ext k; change ((Matrix.diagonal fun l : n ↦ (d l : 𝕜)) *ᵥ e) k = (d j : 𝕜) * e k
    rw [Matrix.mulVec_diagonal]; by_cases hkj : k = j <;> simp [e, hkj]
  have hi : (cfc f (Matrix.diagonal fun k : n ↦ (d k : 𝕜)) *ᵥ e) i = (f (d j) : 𝕜) * e i :=
    congrArg (fun x : EuclideanSpace 𝕜 n ↦ x.ofLp i)
      (hD.toEuclideanLin_cfc_apply_of_apply_eq_smul f hv)
  rw [Matrix.mulVec_single] at hi
  by_cases hij : i = j
  · subst hij; simpa [e] using hi
  · simpa [e, Pi.single_eq_of_ne hij, hij] using hi

private lemma posDef_and_isNormalizedDensity_diagonal {𝕜 : Type*} [RCLike 𝕜]
    (d : Fin 2 → ℝ) (hd : ∀ i, 0 < d i ∧ d i ≤ 1) :
    (Matrix.diagonal (RCLike.ofReal ∘ d : Fin 2 → 𝕜)).PosDef ∧
      IsNormalizedDensity (Matrix.diagonal (RCLike.ofReal ∘ d : Fin 2 → 𝕜)) := by
  have hpd : (Matrix.diagonal (RCLike.ofReal ∘ d : Fin 2 → 𝕜)).PosDef := by
    rw [posDef_diagonal_iff]; exact fun i ↦ RCLike.ofReal_pos.mpr (hd i).1
  refine ⟨hpd, hpd.posSemidef, ?_⟩
  have hsub : (1 : Matrix (Fin 2) (Fin 2) 𝕜) -
      Matrix.diagonal (RCLike.ofReal ∘ d : Fin 2 → 𝕜) =
      Matrix.diagonal fun i ↦ ((1 - d i : ℝ) : 𝕜) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hsub, posSemidef_diagonal_iff]
  exact fun i ↦ RCLike.ofReal_nonneg.mpr (sub_nonneg.mpr (hd i).2)

/-! ### Appendix A.1: Support Inverse Reverses $k$-Hyponymy (Theorem 1 & Corollary 1) -/

section TheoremSuppInvKHyp

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma posSemidef_one_sub_conjTranspose_mul_self_iff (M : Matrix n n 𝕜) :
    (1 - Mᴴ * M).PosSemidef ↔ (1 - M * Mᴴ).PosSemidef := by
  have hH₁ : (Mᴴ * M).IsHermitian := isHermitian_conjTranspose_mul_self M
  have hH₂ : (M * Mᴴ).IsHermitian := isHermitian_mul_conjTranspose_self M
  have heig : hH₁.eigenvalues = hH₂.eigenvalues :=
    (hH₁.eigenvalues_eq_eigenvalues_iff hH₂).mpr (Matrix.charpoly_mul_comm Mᴴ M)
  have hiff (A : Matrix n n 𝕜) (hA : A.IsHermitian) :
      (1 - A).PosSemidef ↔ ∀ i, hA.eigenvalues i ≤ 1 := by
    have h1 : 1 - A = 1 - (1 : 𝕜) • A := by simp
    rw [h1, hA.one_sub_smul_eq_conjStarAlgAut_diagonal 1, Unitary.conjStarAlgAut_apply,
      IsUnit.posSemidef_star_right_conjugate_iff Unitary.isUnit_coe, posSemidef_diagonal_iff]
    refine forall_congr' fun i ↦ ?_
    rw [one_mul, ← RCLike.ofReal_one, ← RCLike.ofReal_sub, RCLike.ofReal_nonneg, sub_nonneg]
  rw [hiff (Mᴴ * M) hH₁, hiff (M * Mᴴ) hH₂, heig]

private lemma isKHyponym_negSupp_of_isKHyponym {k : ℝ} (hk : 0 < k)
    {A B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hrank : A.rank = B.rank) (h : IsKHyponym k A B) :
    IsKHyponym k (negSupp B) (negSupp A) := by
  have hker_le : LinearMap.ker B.mulVecLin ≤ LinearMap.ker A.mulVecLin := by
    intro x hx
    have hkx : (k • A) *ᵥ x = 0 :=
      (hA.smul hk.le).mulVec_eq_zero_of_posSemidef_sub h hx
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_mulVec] at hkx
    exact (smul_eq_zero.mp hkx).resolve_left (RCLike.ofReal_ne_zero.mpr hk.ne')
  have hker_eq : LinearMap.ker A.mulVecLin = LinearMap.ker B.mulVecLin := by
    refine (Submodule.eq_of_le_of_finrank_eq hker_le ?_).symm
    have hA_rn := A.mulVecLin.finrank_range_add_finrank_ker
    have hB_rn := B.mulVecLin.finrank_range_add_finrank_ker
    have hrA : Module.finrank 𝕜 (LinearMap.range A.mulVecLin) = A.rank := rfl
    have hrB : Module.finrank 𝕜 (LinearMap.range B.mulVecLin) = B.rank := rfl
    omega
  have hsupp : suppProj A = suppProj B := suppProj_eq_of_ker_eq hA.1 hB.1 hker_eq
  set SA := CFC.sqrt A
  set SAp := CFC.sqrt (negSupp A)
  set SB := CFC.sqrt B
  set SBp := CFC.sqrt (negSupp B)
  have hSA_H : SAᴴ = SA := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A)).1.eq
  have hSAp_H : SApᴴ = SAp := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg (negSupp A))).1.eq
  have hSBp_H : SBpᴴ = SBp := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg (negSupp B))).1.eq
  have hSA_sq : SA * SA = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hSAp_sq : SAp * SAp = negSupp A :=
    CFC.sqrt_mul_sqrt_self (negSupp A) (posSemidef_negSupp hA).nonneg
  have hSB_sq : SB * SB = B := CFC.sqrt_mul_sqrt_self B hB.nonneg
  have hSBp_sq : SBp * SBp = negSupp B :=
    CFC.sqrt_mul_sqrt_self (negSupp B) (posSemidef_negSupp hB).nonneg
  have hSBp_B_SBp : SBp * B * SBp = suppProj B := by
    calc SBp * B * SBp
        = (SBp * SB) * (SB * SBp) := by rw [← hSB_sq]; simp only [Matrix.mul_assoc]
      _ = suppProj B * suppProj B := by
          rw [sqrt_negSupp_mul_sqrt hB, sqrt_mul_sqrt_negSupp hB]
      _ = suppProj B := suppProj_mul_self B
  have hstep1 : (1 - k • (SBp * A * SBp)).PosSemidef := by
    have hconj : (SBp * (B - k • A) * SBp).PosSemidef := by
      simpa only [hSBp_H] using h.conjTranspose_mul_mul_same SBp
    have hsplit : 1 - k • (SBp * A * SBp) = negKer B + SBp * (B - k • A) * SBp := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hSBp_B_SBp,
        negKer_eq_one_sub_suppProj hB.1]
      abel
    rw [hsplit]
    exact (posSemidef_negKer B).add hconj
  let M : Matrix n n 𝕜 := Real.sqrt k • (SA * SBp)
  have hM₁' : Mᴴ * M = k • (SBp * A * SBp) := by
    calc Mᴴ * M
        = (Real.sqrt k * Real.sqrt k) • (SBp * (SA * SA) * SBp) := by
          simp only [M, conjTranspose_smul, star_trivial, conjTranspose_mul, hSA_H, hSBp_H,
            Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
      _ = k • (SBp * A * SBp) := by rw [Real.mul_self_sqrt hk.le, hSA_sq]
  have hM₂' : M * Mᴴ = k • (SA * negSupp B * SA) := by
    calc M * Mᴴ
        = (Real.sqrt k * Real.sqrt k) • (SA * (SBp * SBp) * SA) := by
          simp only [M, conjTranspose_smul, star_trivial, conjTranspose_mul, hSA_H, hSBp_H,
            Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
      _ = k • (SA * negSupp B * SA) := by rw [Real.mul_self_sqrt hk.le, hSBp_sq]
  have hstep2 : (1 - k • (SA * negSupp B * SA)).PosSemidef := by
    rw [← hM₁'] at hstep1; rw [← hM₂']
    exact (posSemidef_one_sub_conjTranspose_mul_self_iff M).mp hstep1
  have hstep3 : (SAp * (1 - k • (SA * negSupp B * SA)) * SAp).PosSemidef := by
    simpa only [hSAp_H] using hstep2.conjTranspose_mul_mul_same SAp
  have hsimp3 :
      SAp * (1 - k • (SA * negSupp B * SA)) * SAp = negSupp A - k • negSupp B := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hSAp_sq,
      Matrix.mul_smul, Matrix.smul_mul]
    congr 2
    calc SAp * (SA * negSupp B * SA) * SAp
        = (SAp * SA) * negSupp B * (SA * SAp) := by simp only [Matrix.mul_assoc]
      _ = suppProj B * negSupp B * suppProj B := by
          rw [sqrt_negSupp_mul_sqrt hA, sqrt_mul_sqrt_negSupp hA, hsupp]
      _ = negSupp B := by rw [suppProj_mul_negSupp B, negSupp_mul_suppProj B]
  rwa [isKHyponym_iff, ← hsimp3]

/-- **Theorem 1 (`\label{theorem:suppinvkhyp}`): Support inverse reverses $k$-hyponymy when
$\mathrm{rank}(A) = \mathrm{rank}(B)$** (`sections/Appendix.tex`, lines 4–26):
for any two positive semidefinite density matrices $A$ and $B$ with $\mathrm{rank}(A) =
\mathrm{rank}(B)$ and any $k \ge 0$,
$A \sqsubseteq_k B \iff \neg_{\mathrm{supp}} B \sqsubseteq_k \neg_{\mathrm{supp}} A$. -/
theorem theorem_suppinvkhyp {k : ℝ} (hk : 0 ≤ k) {A B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hrank : A.rank = B.rank) :
    IsKHyponym k A B ↔ IsKHyponym k (negSupp B) (negSupp A) := by
  rcases hk.eq_or_lt with rfl | hpos
  · simp [hB, posSemidef_negSupp hA]
  · refine ⟨isKHyponym_negSupp_of_isKHyponym hpos hA hB hrank, fun h ↦ ?_⟩
    have hrank' : (negSupp B).rank = (negSupp A).rank := by
      rw [rank_negSupp hB.1, rank_negSupp hA.1, hrank]
    have h' := isKHyponym_negSupp_of_isKHyponym hpos
      (posSemidef_negSupp hB) (posSemidef_negSupp hA) hrank' h
    rwa [negSupp_negSupp hA.1, negSupp_negSupp hB.1] at h'

/-- Support inverse preserves the clamped maximum $k$-hyponymy measure $\khyp$ under equal rank:
$\khyp(\neg_{\mathrm{supp}} B, \neg_{\mathrm{supp}} A) = \khyp(A, B)$. -/
theorem kHyp_negSupp_eq {A B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hrank : A.rank = B.rank) :
    kHyp (negSupp B) (negSupp A) = kHyp A B := by
  rw [kHyp_def, kHyp_def]; congr 1; ext k
  exact and_congr_right fun hk ↦ (theorem_suppinvkhyp hk.1 hA hB hrank).symm

/-- Support inverse preserves the unclamped $k$-hyponymy supremum under equal rank. -/
theorem kHypUnclamped_negSupp_eq {A B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hrank : A.rank = B.rank) :
    kHypUnclamped (negSupp B) (negSupp A) = kHypUnclamped A B := by
  rw [kHypUnclamped_def, kHypUnclamped_def]; congr 1; ext k
  exact and_congr_right fun hk ↦ (theorem_suppinvkhyp hk hA hB hrank).symm

/-- **Equation (22) (`\label{eq:suppinvLowner}`, Baksalary–Nordström–Styan 1989)**: support inverse
reverses crisp Löwner order when $\mathrm{rank}(A) = \mathrm{rank}(B)$:
$A \sqsubseteq B \iff \neg_{\mathrm{supp}} B \sqsubseteq \neg_{\mathrm{supp}} A$. -/
theorem isCrispHyponym_negSupp_iff {A B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hrank : A.rank = B.rank) :
    IsCrispHyponym A B ↔ IsCrispHyponym (negSupp B) (negSupp A) := by
  rw [isCrispHyponym_iff_isKHyponym_one, isCrispHyponym_iff_isKHyponym_one]
  exact theorem_suppinvkhyp zero_le_one hA hB hrank

/-- **Corollary 1 (`\label{cor:invkhyp}`): Matrix inverse reverses $k$-hyponymy for invertible
(positive definite) density matrices** (`sections/Appendix.tex`, lines 28–34):
$A \sqsubseteq_k B \iff B^{-1} \sqsubseteq_k A^{-1}$. -/
theorem cor_invkhyp {k : ℝ} (hk : 0 ≤ k) {A B : Matrix n n 𝕜}
    (hA : A.PosDef) (hB : B.PosDef) :
    IsKHyponym k A B ↔ IsKHyponym k B⁻¹ A⁻¹ := by
  have hrank : A.rank = B.rank := by
    rw [rank_of_isUnit A hA.isUnit, rank_of_isUnit B hB.isUnit]
  rw [← negSupp_eq_inv_of_posDef hA, ← negSupp_eq_inv_of_posDef hB]
  exact theorem_suppinvkhyp hk hA.posSemidef hB.posSemidef hrank

/-- Matrix inverse preserves $\khyp$ on positive-definite density matrices:
$\khyp(B^{-1}, A^{-1}) = \khyp(A, B)$. -/
theorem kHyp_inv_eq {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef) :
    kHyp B⁻¹ A⁻¹ = kHyp A B := by
  have hrank : A.rank = B.rank := by
    rw [rank_of_isUnit A hA.isUnit, rank_of_isUnit B hB.isUnit]
  rw [← negSupp_eq_inv_of_posDef hA, ← negSupp_eq_inv_of_posDef hB]
  exact kHyp_negSupp_eq hA.posSemidef hB.posSemidef hrank

/-- Non-vacuity witness for Theorem 1 (`\label{theorem:suppinvkhyp}`): distinct singular rank-$1$
normalized density matrices $A \ne B$ in $M_2(\mathbb{K})$ satisfying
$A \sqsubseteq_{1/2} B$ and $\neg_{\mathrm{supp}} B \sqsubseteq_{1/2} \neg_{\mathrm{supp}} A$. -/
theorem theorem_suppinvkhyp_nonvacuity :
    ∃ A B : Matrix (Fin 2) (Fin 2) 𝕜,
      IsNormalizedDensity A ∧ IsNormalizedDensity B ∧
      A ≠ B ∧ A.rank = 1 ∧ B.rank = 1 ∧
      IsKHyponym (1 / 2) A B ∧ IsKHyponym (1 / 2) (negSupp B) (negSupp A) := by
  classical
  let a : Fin 2 → ℝ := ![1 / 2, 0]
  let b : Fin 2 → ℝ := ![1, 0]
  let A : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.diagonal (RCLike.ofReal ∘ a)
  let B : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.diagonal (RCLike.ofReal ∘ b)
  have hA_psd : A.PosSemidef := by
    rw [posSemidef_diagonal_iff]
    exact fun i ↦ RCLike.ofReal_nonneg.mpr (by fin_cases i <;> norm_num [a])
  have h1A_psd : (1 - A).PosSemidef := by
    have h1A : (1 : Matrix (Fin 2) (Fin 2) 𝕜) - A =
        Matrix.diagonal (RCLike.ofReal ∘ fun i ↦ 1 - a i) := by
      ext i j; by_cases hij : i = j <;> simp [A, hij]
    rw [h1A, posSemidef_diagonal_iff]
    exact fun i ↦ RCLike.ofReal_nonneg.mpr (by fin_cases i <;> norm_num [a])
  have hB_psd : B.PosSemidef := by
    rw [posSemidef_diagonal_iff]
    exact fun i ↦ RCLike.ofReal_nonneg.mpr (by fin_cases i <;> norm_num [b])
  have h1B_psd : (1 - B).PosSemidef := by
    have h1B : (1 : Matrix (Fin 2) (Fin 2) 𝕜) - B =
        Matrix.diagonal (RCLike.ofReal ∘ fun i ↦ 1 - b i) := by
      ext i j; by_cases hij : i = j <;> simp [B, hij]
    rw [h1B, posSemidef_diagonal_iff]
    exact fun i ↦ RCLike.ofReal_nonneg.mpr (by fin_cases i <;> norm_num [b])
  have hne : A ≠ B := fun h ↦ by
    have h0 := congrFun (congrFun h 0) 0
    simp only [A, B, Matrix.diagonal_apply_eq, Function.comp_apply, RCLike.ofReal_inj] at h0
    norm_num [a, b] at h0
  have hArank : A.rank = 1 := by
    rw [Matrix.rank_diagonal]
    refine Fintype.card_congr ⟨fun _ ↦ (), fun _ ↦ ⟨0, by simp [a]⟩, fun ⟨i, hi⟩ ↦ ?_,
      fun _ ↦ rfl⟩
    fin_cases i
    · rfl
    · exact absurd (by simp [a]) hi
  have hBrank : B.rank = 1 := by
    rw [Matrix.rank_diagonal]
    refine Fintype.card_congr ⟨fun _ ↦ (), fun _ ↦ ⟨0, by simp [b]⟩, fun ⟨i, hi⟩ ↦ ?_,
      fun _ ↦ rfl⟩
    fin_cases i
    · rfl
    · exact absurd (by simp [b]) hi
  have hAB : IsKHyponym (1 / 2) A B := by
    have hsub : B - (1 / 2 : ℝ) • A =
        Matrix.diagonal (RCLike.ofReal ∘ fun i ↦ b i - (1 / 2 : ℝ) * a i) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [A, B, Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq,
          Function.comp_apply, RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_eq_mul, map_sub,
          map_mul]
      · simp [A, B, hij]
    rw [isKHyponym_iff, hsub, posSemidef_diagonal_iff]
    exact fun i ↦ RCLike.ofReal_nonneg.mpr (by fin_cases i <;> norm_num [a, b])
  exact ⟨A, B, ⟨hA_psd, h1A_psd⟩, ⟨hB_psd, h1B_psd⟩, hne, hArank, hBrank, hAB,
    (theorem_suppinvkhyp (by norm_num) hA_psd hB_psd (hArank.trans hBrank.symm)).mp hAB⟩

end TheoremSuppInvKHyp

/-! ### Appendix A.2: Matrix Inverse and $\kBA$ in the Shared-Eigenbasis Case (Theorem 2) -/

section TheoremInverseKBA

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- For a matrix $M = U \mathrm{diag}(d) U^\dagger$ diagonalized by a unitary $U$ with real
entries $d : n \to \mathbb{R}$, $\kBA(A, B) = \frac{\sum_i (b_i - a_i)}{\sum_i |b_i - a_i|}$. -/
theorem kBA_conj_diagonal (U : Matrix.unitaryGroup n 𝕜) (a b : n → ℝ) :
    kBA ((U : Matrix n n 𝕜) * Matrix.diagonal (RCLike.ofReal ∘ a) * (U : Matrix n n 𝕜)ᴴ)
        ((U : Matrix n n 𝕜) * Matrix.diagonal (RCLike.ofReal ∘ b) * (U : Matrix n n 𝕜)ᴴ) =
      (∑ i : n, (b i - a i)) / (∑ i : n, |b i - a i|) := by
  set A := (U : Matrix n n 𝕜) * Matrix.diagonal (RCLike.ofReal ∘ a) * (U : Matrix n n 𝕜)ᴴ
  set B := (U : Matrix n n 𝕜) * Matrix.diagonal (RCLike.ofReal ∘ b) * (U : Matrix n n 𝕜)ᴴ
  have hdiag_H (d : n → ℝ) : (Matrix.diagonal (RCLike.ofReal ∘ d : n → 𝕜)).IsHermitian := by
    ext i j; by_cases hij : i = j
    · subst hij; simp
    · simp [diagonal_apply_ne _ hij, diagonal_apply_ne _ (Ne.symm hij)]
  have hA : A.IsHermitian := isHermitian_mul_mul_conjTranspose _ (hdiag_H a)
  have hB : B.IsHermitian := isHermitian_mul_mul_conjTranspose _ (hdiag_H b)
  have hBA_eq : B - A =
      (U : Matrix n n 𝕜) *
        Matrix.diagonal (fun i ↦ ((b i - a i : ℝ) : 𝕜)) *
        (U : Matrix n n 𝕜)ᴴ := by
    simp only [A, B, ← Matrix.mul_sub, ← Matrix.sub_mul]
    congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
  have hcp : (B - A).charpoly =
      Polynomial.X ^ 0 *
        (Matrix.diagonal (RCLike.ofReal ∘ fun i ↦ b i - a i : n → 𝕜)).charpoly := by
    rw [pow_zero, one_mul, hBA_eq]
    have h1 :
        (U : Matrix n n 𝕜) *
            Matrix.diagonal (fun i ↦ ((b i - a i : ℝ) : 𝕜)) *
            (U : Matrix n n 𝕜)ᴴ =
          Unitary.conjStarAlgAut 𝕜 (Matrix n n 𝕜) U
            (Matrix.diagonal (RCLike.ofReal ∘ fun i ↦ b i - a i)) := rfl
    rw [h1, Unitary.conjStarAlgAut_apply, charpoly_mul_comm, ← Matrix.mul_assoc,
      Unitary.coe_star_mul_self, Matrix.one_mul]
  have hD_H : (Matrix.diagonal (RCLike.ofReal ∘ fun i ↦ b i - a i : n → 𝕜)).IsHermitian :=
    hdiag_H (fun i ↦ b i - a i)
  have hU : (U : Matrix n n 𝕜)ᴴ * (U : Matrix n n 𝕜) = 1 := Unitary.coe_star_mul_self U
  have hsum_id : ∑ i : n, (hB.sub hA).eigenvalues i = ∑ i : n, (b i - a i) := by
    have h1 : RCLike.re (B - A).trace = ∑ i : n, (hB.sub hA).eigenvalues i := by
      rw [(hB.sub hA).trace_eq_sum_eigenvalues]; simp [map_sum]
    have h2 : RCLike.re (B - A).trace = ∑ i : n, (b i - a i) := by
      rw [hBA_eq, trace_mul_cycle, hU, Matrix.one_mul, trace_diagonal]
      simp [map_sum]
    exact h1.symm.trans h2
  have hsum_abs : ∑ i : n, |(hB.sub hA).eigenvalues i| = ∑ i : n, |b i - a i| := by
    have h := (hB.sub hA).sum_comp_eigenvalues_of_charpoly_eq_X_pow_mul hD_H hcp (fun x : ℝ ↦ |x|)
    rw [zero_smul, zero_add] at h
    rw [h]
    have hD_trace :
        RCLike.re (cfc (fun x : ℝ ↦ |x|)
          (Matrix.diagonal (RCLike.ofReal ∘ fun i ↦ b i - a i : n → 𝕜))).trace =
          ∑ i : n, |hD_H.eigenvalues i| := by
      rw [hD_H.trace_cfc]; simp [map_sum]
    have hD_cfc :
        cfc (fun x : ℝ ↦ |x|)
            (Matrix.diagonal (RCLike.ofReal ∘ fun i ↦ b i - a i : n → 𝕜)) =
          Matrix.diagonal (fun i ↦ ((|b i - a i| : ℝ) : 𝕜)) := by
      set D := Matrix.diagonal (RCLike.ofReal ∘ fun i ↦ b i - a i : n → 𝕜)
      have hsq :
          Matrix.diagonal (fun i ↦ ((|b i - a i| : ℝ) : 𝕜)) *
              Matrix.diagonal (fun i ↦ ((|b i - a i| : ℝ) : 𝕜)) =
            D * D := by
        rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
        congr 1; ext i
        simp only [Function.comp_apply, ← RCLike.ofReal_mul]
        congr 1; rw [← sq, ← sq, sq_abs]
      have hpsd1 : (D * D).PosSemidef := by
        simpa only [hD_H.eq] using posSemidef_conjTranspose_mul_self D
      have hpsd2 : (Matrix.diagonal (fun i ↦ ((|b i - a i| : ℝ) : 𝕜))).PosSemidef := by
        rw [posSemidef_diagonal_iff]; intro i; exact RCLike.ofReal_nonneg.mpr (abs_nonneg _)
      have hsqrt : CFC.sqrt (D * D) = Matrix.diagonal (fun i ↦ ((|b i - a i| : ℝ) : 𝕜)) :=
        (CFC.sqrt_eq_iff (D * D) _ hpsd1.nonneg hpsd2.nonneg).mpr hsq
      have habs : cfc (fun x : ℝ ↦ |x|) D = CFC.sqrt (D * D) := by
        have h1 : CFC.sqrt (D * D) = CFC.abs D := by rw [CFC.abs, star_eq_conjTranspose, hD_H.eq]
        rw [h1, CFC.abs_eq_cfc_norm D hD_H.isSelfAdjoint]
        exact cfc_congr fun x _ ↦ (Real.norm_eq_abs x).symm
      exact habs.trans hsqrt
    rw [← hD_trace, hD_cfc, trace_diagonal]
    simp [map_sum]
  rw [kBA_eq_sum_eigenvalues_div_sum_abs hA hB, hsum_id, hsum_abs]

/-- For an invertible diagonalization $A = U \mathrm{diag}(a) U^\dagger$ with $a_i \ne 0$,
$A^{-1} = U \mathrm{diag}(a_i^{-1}) U^\dagger$. -/
theorem inv_conj_diagonal (U : Matrix.unitaryGroup n 𝕜) {a : n → ℝ} (ha : ∀ i, a i ≠ 0) :
    ((U : Matrix n n 𝕜) * Matrix.diagonal (RCLike.ofReal ∘ a) * (U : Matrix n n 𝕜)ᴴ)⁻¹ =
      (U : Matrix n n 𝕜) * Matrix.diagonal (RCLike.ofReal ∘ fun i ↦ (a i)⁻¹) *
        (U : Matrix n n 𝕜)ᴴ := by
  have hU₁ : (U : Matrix n n 𝕜)ᴴ * (U : Matrix n n 𝕜) = 1 := Unitary.coe_star_mul_self U
  have hU₂ : (U : Matrix n n 𝕜) * (U : Matrix n n 𝕜)ᴴ = 1 := Unitary.coe_mul_star_self U
  have hmul :
      ((U : Matrix n n 𝕜) * Matrix.diagonal (RCLike.ofReal ∘ a) * (U : Matrix n n 𝕜)ᴴ) *
        ((U : Matrix n n 𝕜) * Matrix.diagonal (RCLike.ofReal ∘ fun i ↦ (a i)⁻¹) *
          (U : Matrix n n 𝕜)ᴴ) = 1 := by
    calc ((U : Matrix n n 𝕜) * Matrix.diagonal (RCLike.ofReal ∘ a) * (U : Matrix n n 𝕜)ᴴ) *
            ((U : Matrix n n 𝕜) * Matrix.diagonal (RCLike.ofReal ∘ fun i ↦ (a i)⁻¹) *
              (U : Matrix n n 𝕜)ᴴ)
        = (U : Matrix n n 𝕜) *
            (Matrix.diagonal (RCLike.ofReal ∘ a) *
              ((U : Matrix n n 𝕜)ᴴ * (U : Matrix n n 𝕜)) *
              Matrix.diagonal (RCLike.ofReal ∘ fun i ↦ (a i)⁻¹)) *
            (U : Matrix n n 𝕜)ᴴ := by simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [hU₁, Matrix.mul_one, diagonal_mul_diagonal]
          have h1 :
              Matrix.diagonal (fun i ↦ (RCLike.ofReal ∘ a) i *
                (RCLike.ofReal ∘ fun j ↦ (a j)⁻¹) i) = (1 : Matrix n n 𝕜) := by
            rw [← diagonal_one]; congr 1; ext i
            simp only [Function.comp_apply, ← RCLike.ofReal_mul, mul_inv_cancel₀ (ha i),
              RCLike.ofReal_one]
          rw [h1, Matrix.mul_one, hU₂]
  exact inv_eq_right_inv hmul

/-- **Exact formula for $\kBA(B^{-1}, A^{-1})$ in a shared eigenbasis**
(`sections/Appendix.tex`, Equation (31), `\label{eq:inversekBA2}`): for positive-definite density
matrices $A = U \mathrm{diag}(a) U^\dagger$ and $B = U \mathrm{diag}(b) U^\dagger$ with
$a_i, b_i > 0$,
$\kBA(B^{-1}, A^{-1}) = \frac{\sum_i (b_i - a_i)/(a_i b_i)}{\sum_i |b_i - a_i|/(a_i b_i)}$. -/
theorem kBA_inv_same_eigenbasis_eq (U : Matrix.unitaryGroup n 𝕜) {a b : n → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    kBA (((U : Matrix n n 𝕜) * Matrix.diagonal (RCLike.ofReal ∘ b) * (U : Matrix n n 𝕜)ᴴ)⁻¹)
        (((U : Matrix n n 𝕜) * Matrix.diagonal (RCLike.ofReal ∘ a) * (U : Matrix n n 𝕜)ᴴ)⁻¹) =
      (∑ i : n, (b i - a i) / (a i * b i)) /
        (∑ i : n, |b i - a i| / (a i * b i)) := by
  rw [inv_conj_diagonal U (fun i ↦ (hb i).ne'), inv_conj_diagonal U (fun i ↦ (ha i).ne'),
    kBA_conj_diagonal U (fun i ↦ (b i)⁻¹) (fun i ↦ (a i)⁻¹)]
  have hterm (i : n) : (a i)⁻¹ - (b i)⁻¹ = (b i - a i) / (a i * b i) := by
    have hai := (ha i).ne'; have hbi := (hb i).ne'; field_simp
  have habs (i : n) : |(a i)⁻¹ - (b i)⁻¹| = |b i - a i| / (a i * b i) := by
    rw [hterm i, abs_div, abs_of_pos (mul_pos (ha i) (hb i))]
  simp_rw [habs, hterm]

/-- **Counterexample to the unrestricted statement of Theorem 2 (`\label{theorem:inversekBA}`)**
(`sections/Appendix.tex`, lines 37–52) over any `[RCLike 𝕜]`: for the $2 \times 2$ diagonal,
trace-$1$, normalized, positive-definite density matrices $A = \mathrm{diag}(1/2, 1/2)$ and
$B = \mathrm{diag}(4/5, 1/5)$ sharing the standard eigenbasis ($U = 1$), $\kBA(A, B) = 0$ whereas
$\kBA(B^{-1}, A^{-1}) = -3/5 \ne \kBA(A, B)$. -/
theorem theorem_inversekBA_counterexample :
    let A : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.diagonal ![(1 / 2 : 𝕜), 1 / 2]
    let B : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.diagonal ![(4 / 5 : 𝕜), 1 / 5]
    A.PosDef ∧ B.PosDef ∧ IsNormalizedDensity A ∧ IsNormalizedDensity B ∧
      A.trace = 1 ∧ B.trace = 1 ∧
      (∃ (U : Matrix.unitaryGroup (Fin 2) 𝕜) (a b : Fin 2 → ℝ),
        A = (U : Matrix (Fin 2) (Fin 2) 𝕜) * Matrix.diagonal (RCLike.ofReal ∘ a) *
          (U : Matrix (Fin 2) (Fin 2) 𝕜)ᴴ ∧
        B = (U : Matrix (Fin 2) (Fin 2) 𝕜) * Matrix.diagonal (RCLike.ofReal ∘ b) *
          (U : Matrix (Fin 2) (Fin 2) 𝕜)ᴴ) ∧
      kBA A B = 0 ∧ kBA B⁻¹ A⁻¹ = -3 / 5 ∧ kBA B⁻¹ A⁻¹ ≠ kBA A B := by
  intro A B
  let a : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let b : Fin 2 → ℝ := ![4 / 5, 1 / 5]
  have hA_d : Matrix.diagonal (RCLike.ofReal ∘ a : Fin 2 → 𝕜) = A := by
    ext i j; fin_cases i <;> fin_cases j
    · suffices ((1 / 2 : ℝ) : 𝕜) = (1 / 2 : 𝕜) by simpa [A, a]
      push_cast; rfl
    · simp [A]
    · simp [A]
    · suffices ((1 / 2 : ℝ) : 𝕜) = (1 / 2 : 𝕜) by simpa [A, a]
      push_cast; rfl
  have hB_d : Matrix.diagonal (RCLike.ofReal ∘ b : Fin 2 → 𝕜) = B := by
    ext i j; fin_cases i <;> fin_cases j
    · suffices ((4 / 5 : ℝ) : 𝕜) = (4 / 5 : 𝕜) by simpa [B, b]
      push_cast; rfl
    · simp [B]
    · simp [B]
    · suffices ((1 / 5 : ℝ) : 𝕜) = (1 / 5 : 𝕜) by simpa [B, b]
      push_cast; rfl
  have hA_eq :
      ((1 : Matrix.unitaryGroup (Fin 2) 𝕜) : Matrix (Fin 2) (Fin 2) 𝕜) *
          Matrix.diagonal (RCLike.ofReal ∘ a) *
          ((1 : Matrix.unitaryGroup (Fin 2) 𝕜) : Matrix (Fin 2) (Fin 2) 𝕜)ᴴ = A := by
    simp [hA_d]
  have hB_eq :
      ((1 : Matrix.unitaryGroup (Fin 2) 𝕜) : Matrix (Fin 2) (Fin 2) 𝕜) *
          Matrix.diagonal (RCLike.ofReal ∘ b) *
          ((1 : Matrix.unitaryGroup (Fin 2) 𝕜) : Matrix (Fin 2) (Fin 2) 𝕜)ᴴ = B := by
    simp [hB_d]
  obtain ⟨hA_pd, hA_norm⟩ :=
    posDef_and_isNormalizedDensity_diagonal (𝕜 := 𝕜) a (fun i ↦ by fin_cases i <;> norm_num [a])
  obtain ⟨hB_pd, hB_norm⟩ :=
    posDef_and_isNormalizedDensity_diagonal (𝕜 := 𝕜) b (fun i ↦ by fin_cases i <;> norm_num [b])
  rw [hA_d] at hA_pd hA_norm; rw [hB_d] at hB_pd hB_norm
  have hAtr : A.trace = 1 := by simp [A, trace_diagonal, Fin.sum_univ_two]; norm_num
  have hBtr : B.trace = 1 := by simp [B, trace_diagonal, Fin.sum_univ_two]; norm_num
  have hkBA_AB : kBA A B = 0 := by
    have h := kBA_conj_diagonal (1 : Matrix.unitaryGroup (Fin 2) 𝕜) a b
    rw [hA_eq, hB_eq] at h; rw [h, Fin.sum_univ_two, Fin.sum_univ_two]; norm_num [a, b]
  have hkBA_inv : kBA B⁻¹ A⁻¹ = -3 / 5 := by
    have h := kBA_inv_same_eigenbasis_eq (1 : Matrix.unitaryGroup (Fin 2) 𝕜)
      (a := a) (b := b)
      (fun i ↦ by fin_cases i <;> norm_num [a]) (fun i ↦ by fin_cases i <;> norm_num [b])
    rw [hA_eq, hB_eq] at h; rw [h, Fin.sum_univ_two, Fin.sum_univ_two]; norm_num [a, b]
  exact ⟨hA_pd, hB_pd, hA_norm, hB_norm, hAtr, hBtr, ⟨1, a, b, hA_eq.symm, hB_eq.symm⟩,
    hkBA_AB, hkBA_inv, by linarith⟩

/-- **Universal refutation of Theorem 2 (`\label{theorem:inversekBA}`)** under all
standing and local hypotheses over any `[RCLike 𝕜]`. -/
theorem not_theorem_inversekBA :
    ¬ (∀ A B : Matrix (Fin 2) (Fin 2) 𝕜,
      A.PosDef → B.PosDef → IsNormalizedDensity A → IsNormalizedDensity B →
      A.trace = 1 → B.trace = 1 →
      (∃ (U : Matrix.unitaryGroup (Fin 2) 𝕜) (a b : Fin 2 → ℝ),
        A = (U : Matrix (Fin 2) (Fin 2) 𝕜) * Matrix.diagonal (RCLike.ofReal ∘ a) *
          (U : Matrix (Fin 2) (Fin 2) 𝕜)ᴴ ∧
        B = (U : Matrix (Fin 2) (Fin 2) 𝕜) * Matrix.diagonal (RCLike.ofReal ∘ b) *
          (U : Matrix (Fin 2) (Fin 2) 𝕜)ᴴ) →
      kBA B⁻¹ A⁻¹ = kBA A B) := by
  intro h
  obtain ⟨hA_pd, hB_pd, hA_norm, hB_norm, hAtr, hBtr, hU, _, _, hne⟩ :=
    theorem_inversekBA_counterexample (𝕜 := 𝕜)
  exact hne (h _ _ hA_pd hB_pd hA_norm hB_norm hAtr hBtr hU)

/-- Standing-hypothesis non-vacuity witness for Theorem 2 (`\label{theorem:inversekBA}`):
non-degenerate ($A \ne B$, $A \ne I$, $B \ne I$) unit-trace positive-definite normalized density
matrices in $M_2(\mathbb{K})$ sharing an eigenbasis. -/
theorem theorem_inversekBA_hypotheses_nonvacuity :
    ∃ A B : Matrix (Fin 2) (Fin 2) 𝕜,
      A.PosDef ∧ B.PosDef ∧ IsNormalizedDensity A ∧ IsNormalizedDensity B ∧
      A.trace = 1 ∧ B.trace = 1 ∧ A ≠ B ∧ A ≠ 1 ∧ B ≠ 1 ∧
      (∃ (U : Matrix.unitaryGroup (Fin 2) 𝕜) (a b : Fin 2 → ℝ),
        A = (U : Matrix (Fin 2) (Fin 2) 𝕜) * Matrix.diagonal (RCLike.ofReal ∘ a) *
          (U : Matrix (Fin 2) (Fin 2) 𝕜)ᴴ ∧
        B = (U : Matrix (Fin 2) (Fin 2) 𝕜) * Matrix.diagonal (RCLike.ofReal ∘ b) *
          (U : Matrix (Fin 2) (Fin 2) 𝕜)ᴴ) := by
  let a : Fin 2 → ℝ := ![1 / 3, 2 / 3]
  let b : Fin 2 → ℝ := ![2 / 3, 1 / 3]
  let A : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.diagonal (RCLike.ofReal ∘ a)
  let B : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.diagonal (RCLike.ofReal ∘ b)
  obtain ⟨hA_pd, hA_norm⟩ :=
    posDef_and_isNormalizedDensity_diagonal (𝕜 := 𝕜) a (fun i ↦ by fin_cases i <;> norm_num [a])
  obtain ⟨hB_pd, hB_norm⟩ :=
    posDef_and_isNormalizedDensity_diagonal (𝕜 := 𝕜) b (fun i ↦ by fin_cases i <;> norm_num [b])
  have hAtr : A.trace = 1 := by
    rw [trace_diagonal, Fin.sum_univ_two]
    simp only [Function.comp_apply, a, Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast; norm_num
  have hBtr : B.trace = 1 := by
    rw [trace_diagonal, Fin.sum_univ_two]
    simp only [Function.comp_apply, b, Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast; norm_num
  have hAB : A ≠ B := fun h ↦ by
    have h0 := congrFun (congrFun h 0) 0
    simp only [A, B, Matrix.diagonal_apply_eq, Function.comp_apply, RCLike.ofReal_inj] at h0
    norm_num [a, b] at h0
  have hA1 : A ≠ 1 := fun h ↦ by
    have h0 := congrFun (congrFun h 0) 0
    simp only [A, Matrix.diagonal_apply_eq, Function.comp_apply, Matrix.one_apply_eq] at h0
    rw [← RCLike.ofReal_one, RCLike.ofReal_inj] at h0
    norm_num [a] at h0
  have hB1 : B ≠ 1 := fun h ↦ by
    have h0 := congrFun (congrFun h 0) 0
    simp only [B, Matrix.diagonal_apply_eq, Function.comp_apply, Matrix.one_apply_eq] at h0
    rw [← RCLike.ofReal_one, RCLike.ofReal_inj] at h0
    norm_num [b] at h0
  exact ⟨A, B, hA_pd, hB_pd, hA_norm, hB_norm, hAtr, hBtr, hAB, hA1, hB1,
    ⟨1, a, b, by simp [A], by simp [B]⟩⟩

/-- **Repaired Theorem 2(a) (`\label{theorem:inversekBA}`)**: for two positive-definite density
matrices $A = U \mathrm{diag}(a) U^\dagger$ and $B = U \mathrm{diag}(b) U^\dagger$ sharing an
eigenbasis $U$, if the eigenvalue product $a_i b_i = c$ is constant across all active indices $i$
where $a_i \ne b_i$, then $\kBA(B^{-1}, A^{-1}) = \kBA(A, B)$. -/
theorem theorem_inversekBA_of_mul_const (U : Matrix.unitaryGroup n 𝕜) {a b : n → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    {c : ℝ} (hc : ∀ i, a i ≠ b i → a i * b i = c) :
    kBA (((U : Matrix n n 𝕜) * Matrix.diagonal (RCLike.ofReal ∘ b) * (U : Matrix n n 𝕜)ᴴ)⁻¹)
        (((U : Matrix n n 𝕜) * Matrix.diagonal (RCLike.ofReal ∘ a) * (U : Matrix n n 𝕜)ᴴ)⁻¹) =
      kBA ((U : Matrix n n 𝕜) * Matrix.diagonal (RCLike.ofReal ∘ a) * (U : Matrix n n 𝕜)ᴴ)
          ((U : Matrix n n 𝕜) * Matrix.diagonal (RCLike.ofReal ∘ b) * (U : Matrix n n 𝕜)ᴴ) := by
  rw [kBA_inv_same_eigenbasis_eq U ha hb, kBA_conj_diagonal U a b]
  by_cases hall : ∀ i, a i = b i
  · have hnum : (∑ i : n, (b i - a i) / (a i * b i)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [hall i]
    have hnum2 : (∑ i : n, (b i - a i)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [hall i]
    simp [hnum, hnum2]
  · push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    have hc_pos : 0 < c := hc i₀ hi₀ ▸ mul_pos (ha i₀) (hb i₀)
    have hnum : (∑ i : n, (b i - a i) / (a i * b i)) = c⁻¹ * ∑ i : n, (b i - a i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : a i = b i <;> [simp [hi]; rw [hc i hi, div_eq_inv_mul]]
    have hden : (∑ i : n, |b i - a i| / (a i * b i)) = c⁻¹ * ∑ i : n, |b i - a i| := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : a i = b i <;> [simp [hi]; rw [hc i hi, div_eq_inv_mul]]
    rw [hnum, hden, mul_div_mul_left _ _ (inv_ne_zero hc_pos.ne')]

omit [DecidableEq n] in
private lemma kBA_inv_ratio_of_forall_le {a b : n → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hle : ∀ i, a i ≤ b i) :
    (∑ i : n, (b i - a i) / (a i * b i)) / (∑ i : n, |b i - a i| / (a i * b i)) =
      (∑ i : n, (b i - a i)) / (∑ i : n, |b i - a i|) := by
  have habs1 : (∑ i : n, |b i - a i| / (a i * b i)) = ∑ i : n, (b i - a i) / (a i * b i) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [abs_of_nonneg (sub_nonneg.mpr (hle i))]
  have habs2 : (∑ i : n, |b i - a i|) = ∑ i : n, (b i - a i) :=
    Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (sub_nonneg.mpr (hle i))
  rw [habs1, habs2]
  by_cases h0 : (∑ i : n, (b i - a i)) = 0
  · have hall : ∀ i, b i - a i = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sub_nonneg.mpr (hle j))).mp h0 i
        (Finset.mem_univ i)
    have h0' : (∑ i : n, (b i - a i) / (a i * b i)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [hall i]
    simp [h0, h0']
  · have hpos : 0 < ∑ i : n, (b i - a i) :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (hle i)) (Ne.symm h0)
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
    have hpos_i₀ : 0 < (b i₀ - a i₀) / (a i₀ * b i₀) :=
      div_pos (lt_of_le_of_ne (sub_nonneg.mpr (hle i₀)) (Ne.symm hi₀)) (mul_pos (ha i₀) (hb i₀))
    have hpos' : 0 < ∑ i : n, (b i - a i) / (a i * b i) :=
      lt_of_lt_of_le hpos_i₀ (Finset.single_le_sum
        (fun j _ ↦ div_nonneg (sub_nonneg.mpr (hle j)) (mul_pos (ha j) (hb j)).le)
        (Finset.mem_univ i₀))
    rw [div_self hpos'.ne', div_self hpos.ne']

/-- **Repaired Theorem 2(b) (`\label{theorem:inversekBA}`)**: for two positive-definite density
matrices $A = U \mathrm{diag}(a) U^\dagger$ and $B = U \mathrm{diag}(b) U^\dagger$ sharing an
eigenbasis $U$, if $A$ and $B$ are comparable in the crisp Löwner order (so either $a_i \le b_i$
for all $i$, or $b_i \le a_i$ for all $i$), then $\kBA(B^{-1}, A^{-1}) = \kBA(A, B)$. -/
theorem theorem_inversekBA_of_isCrispHyponym (U : Matrix.unitaryGroup n 𝕜) {a b : n → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hcomp : (∀ i, a i ≤ b i) ∨ (∀ i, b i ≤ a i)) :
    kBA (((U : Matrix n n 𝕜) * Matrix.diagonal (RCLike.ofReal ∘ b) * (U : Matrix n n 𝕜)ᴴ)⁻¹)
        (((U : Matrix n n 𝕜) * Matrix.diagonal (RCLike.ofReal ∘ a) * (U : Matrix n n 𝕜)ᴴ)⁻¹) =
      kBA ((U : Matrix n n 𝕜) * Matrix.diagonal (RCLike.ofReal ∘ a) * (U : Matrix n n 𝕜)ᴴ)
          ((U : Matrix n n 𝕜) * Matrix.diagonal (RCLike.ofReal ∘ b) * (U : Matrix n n 𝕜)ᴴ) := by
  rw [kBA_inv_same_eigenbasis_eq U ha hb, kBA_conj_diagonal U a b]
  rcases hcomp with hle | hge
  · exact kBA_inv_ratio_of_forall_le ha hb hle
  · have h := kBA_inv_ratio_of_forall_le hb ha hge
    have h1 : (∑ i : n, (a i - b i) / (b i * a i)) = -(∑ i : n, (b i - a i) / (a i * b i)) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have h2 : (∑ i : n, |a i - b i| / (b i * a i)) = ∑ i : n, |b i - a i| / (a i * b i) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [abs_sub_comm, mul_comm (b i)]
    have h3 : (∑ i : n, (a i - b i)) = -(∑ i : n, (b i - a i)) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have h4 : (∑ i : n, |a i - b i|) = ∑ i : n, |b i - a i| :=
      Finset.sum_congr rfl fun i _ ↦ abs_sub_comm _ _
    rw [h1, h2, h3, h4, neg_div, neg_div] at h
    exact neg_inj.mp h

end TheoremInverseKBA

/-! ### Appendix A.3: Composing with $\neg_{\mathrm{supp}}$ or $\neg_{\mathrm{inv}}$ -/

section TheoremCompMaxMixed

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- $\neg_{\mathrm{inv}, t} X$ is Hermitian for every matrix $X$ and weight $t \in \mathbb{R}$. -/
theorem isHermitian_negInvWeighted (t : ℝ) (X : Matrix n n 𝕜) :
    (negInvWeighted t X).IsHermitian := by
  rw [negInvWeighted_eq_cfc, isHermitian_iff_isSelfAdjoint]
  exact cfc_predicate _ X

/-- $\neg_{\mathrm{inv}} X$ is Hermitian for every matrix $X$. -/
theorem isHermitian_negInv (X : Matrix n n 𝕜) : (negInv X).IsHermitian := by
  rw [negInv_def]
  exact isHermitian_negInvWeighted (1 / 2) X

private lemma cfc_mul_comm {X : Matrix n n 𝕜} (f g : ℝ → ℝ) :
    cfc f X * cfc g X = cfc g X * cfc f X := by
  by_cases hX : X.IsHermitian
  · rw [← _root_.cfc_mul (a := X) f g (X.finite_real_spectrum.continuousOn _)
        (X.finite_real_spectrum.continuousOn _),
      ← _root_.cfc_mul (a := X) g f (X.finite_real_spectrum.continuousOn _)
        (X.finite_real_spectrum.continuousOn _)]
    exact cfc_congr fun x _ ↦ mul_comm (f x) (g x)
  · have hSA : ¬IsSelfAdjoint X := by rwa [← isHermitian_iff_isSelfAdjoint]
    simp [cfc_apply_of_not_predicate X hSA]

private lemma suppProj_negSupp {X : Matrix n n 𝕜} (hX : X.IsHermitian) :
    suppProj (negSupp X) = suppProj X := by
  rw [suppProj_def, negSupp_def, suppProj_def,
    ← cfc_comp (fun y : ℝ ↦ if y = 0 then (0 : ℝ) else 1) (fun x : ℝ ↦ x⁻¹) X
      hX.isSelfAdjoint ((X.finite_real_spectrum.image _).continuousOn _)
      (X.finite_real_spectrum.continuousOn _)]
  exact cfc_congr fun x _ ↦ by by_cases hx : x = 0 <;> simp [hx]

private lemma fuzzSpectral_negSupp_of_isHermitian {Y : Matrix n n 𝕜} (hY : Y.IsHermitian) :
    fuzzSpectral (negSupp Y) hY = suppProj Y := by
  rw [fuzzSpectral_def]
  have hcomm (μ : ℝ) : suppProj Y * eigenspaceProjector Y μ =
      eigenspaceProjector Y μ * suppProj Y := by
    rw [suppProj_def, eigenspaceProjector_def]; exact cfc_mul_comm _ _
  calc ∑ μ ∈ Finset.image hY.eigenvalues Finset.univ,
          (μ : 𝕜) • (eigenspaceProjector Y μ * negSupp Y * eigenspaceProjector Y μ)
      = ∑ μ ∈ Finset.image hY.eigenvalues Finset.univ,
          eigenspaceProjector Y μ * suppProj Y := by
        refine Finset.sum_congr rfl fun μ _ ↦ ?_
        calc (μ : 𝕜) • (eigenspaceProjector Y μ * negSupp Y * eigenspaceProjector Y μ)
            = (((μ : 𝕜) • eigenspaceProjector Y μ) * negSupp Y) *
                eigenspaceProjector Y μ := by
              rw [← Matrix.smul_mul, ← Matrix.smul_mul]
          _ = (eigenspaceProjector Y μ * (Y * negSupp Y)) * eigenspaceProjector Y μ := by
              rw [← eigenspaceProjector_mul_self_eq hY μ]; simp only [Matrix.mul_assoc]
          _ = (suppProj Y * eigenspaceProjector Y μ) * eigenspaceProjector Y μ := by
              rw [mul_negSupp_self hY, hcomm μ]
          _ = eigenspaceProjector Y μ * suppProj Y := by
              rw [Matrix.mul_assoc, eigenspaceProjector_mul_self Y μ, hcomm μ]
    _ = (∑ μ ∈ Finset.image hY.eigenvalues Finset.univ,
          eigenspaceProjector Y μ) * suppProj Y := (Finset.sum_mul _ _ _).symm
    _ = suppProj Y := by rw [sum_eigenspaceProjector_eq_one hY, Matrix.one_mul]

/-- **Theorem 3 (`\label{theorem:compmaxmixed}`) for `spiderInBasis`**: composing a positive
semidefinite density matrix $X$ with $\neg_{\mathrm{supp}} X$ via `spiderInBasis` in $X$'s
eigenbasis yields $\mathrm{suppProj}(X)$. -/
theorem theorem_compmaxmixed_spiderInBasis {X : Matrix n n 𝕜} (hX : X.PosSemidef) :
    spiderInBasis hX.1.eigenvectorUnitary X (negSupp X) = suppProj X := by
  set U := hX.1.eigenvectorUnitary
  have hns_diag : negSupp X = (U : Matrix n n 𝕜) *
      Matrix.diagonal (RCLike.ofReal ∘ fun i ↦ (hX.1.eigenvalues i)⁻¹) *
      (U : Matrix n n 𝕜)ᴴ := by
    rw [negSupp_def, hX.1.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
      star_eq_conjTranspose]; rfl
  have hsupp_diag : suppProj X = (U : Matrix n n 𝕜) *
      Matrix.diagonal (RCLike.ofReal ∘ fun i ↦ if hX.1.eigenvalues i = 0 then 0 else 1) *
      (U : Matrix n n 𝕜)ᴴ := by
    rw [suppProj_def, hX.1.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
      star_eq_conjTranspose]; rfl
  have hUX : (U : Matrix n n 𝕜)ᴴ * X * (U : Matrix n n 𝕜) =
      Matrix.diagonal (RCLike.ofReal ∘ hX.1.eigenvalues) := by
    simpa [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using
      hX.1.conjStarAlgAut_star_eigenvectorUnitary
  rw [hns_diag, spiderInBasis_eq_fuzzInBasis_of_diag, fuzzInBasis_eq_conj_diagonal, hUX,
    hsupp_diag]
  congr 2; ext i j
  by_cases hij : i = j
  · subst hij; simp only [diagonal_apply_eq, Function.comp_apply, ← RCLike.ofReal_mul]
    by_cases h0 : hX.1.eigenvalues i = 0 <;> simp [h0]
  · simp [diagonal_apply_ne _ hij]

/-- **Theorem 3 (`\label{theorem:compmaxmixed}`) for `spider`**: composing a positive semidefinite
density matrix $X$ with $\neg_{\mathrm{supp}} X$ via `spider` in either argument order yields
the support projector $\mathbb{I}_{\mathrm{supp}} = \mathrm{suppProj}(X)$
(`sections/Appendix.tex`, Equations (34)–(39)). -/
theorem theorem_compmaxmixed_spider {X : Matrix n n 𝕜} (hX : X.PosSemidef) :
    spider X (isHermitian_negSupp X) = suppProj X ∧
      spider (negSupp X) hX.1 = suppProj X := by
  refine ⟨?_, ?_⟩
  · have h1 : spider (negSupp (negSupp X)) (isHermitian_negSupp X) = suppProj (negSupp X) := by
      rw [spider_def, spiderInBasis_comm]
      exact theorem_compmaxmixed_spiderInBasis (posSemidef_negSupp hX)
    rwa [negSupp_negSupp hX.1, suppProj_negSupp hX.1] at h1
  · rw [spider_def, spiderInBasis_comm]
    exact theorem_compmaxmixed_spiderInBasis hX

/-- **Theorem 3 (`\label{theorem:compmaxmixed}`) for `fuzz`**: composing a positive semidefinite
density matrix $X$ with $\neg_{\mathrm{supp}} X$ via rank-one `fuzz` in either argument order
yields the support projector $\mathbb{I}_{\mathrm{supp}} = \mathrm{suppProj}(X)$
(`sections/Appendix.tex`, Equations (40)–(43)). -/
theorem theorem_compmaxmixed_fuzz {X : Matrix n n 𝕜} (hX : X.PosSemidef) :
    fuzz X (isHermitian_negSupp X) = suppProj X ∧
      fuzz (negSupp X) hX.1 = suppProj X := by
  rw [← spider_eq_fuzz X (isHermitian_negSupp X), ← spider_eq_fuzz (negSupp X) hX.1]
  exact theorem_compmaxmixed_spider hX

/-- **Theorem 3 (`\label{theorem:compmaxmixed}`) for `fuzzSpectral`**: composing a positive
semidefinite density matrix $X$ with $\neg_{\mathrm{supp}} X$ via canonical eigenspace
`fuzzSpectral` in either argument order yields $\mathbb{I}_{\mathrm{supp}} = \mathrm{suppProj}(X)$
(`sections/Appendix.tex`, Equations (40)–(43)). -/
theorem theorem_compmaxmixed_fuzzSpectral {X : Matrix n n 𝕜} (hX : X.PosSemidef) :
    fuzzSpectral X (isHermitian_negSupp X) = suppProj X ∧
      fuzzSpectral (negSupp X) hX.1 = suppProj X := by
  refine ⟨?_, fuzzSpectral_negSupp_of_isHermitian hX.1⟩
  have h := fuzzSpectral_negSupp_of_isHermitian (isHermitian_negSupp X)
  rwa [negSupp_negSupp hX.1, suppProj_negSupp hX.1] at h

/-- **Theorem 3 (`\label{theorem:compmaxmixed}`) for `phaser`**: composing a positive semidefinite
density matrix $X$ with $\neg_{\mathrm{supp}} X$ via `phaser` (in either argument order) yields
the support projector $\mathbb{I}_{\mathrm{supp}} = \mathrm{suppProj}(X)$
(`sections/Appendix.tex`, Equations (44)–(48)). -/
theorem theorem_compmaxmixed_phaser {X : Matrix n n 𝕜} (hX : X.PosSemidef) :
    phaser X (negSupp X) = suppProj X ∧ phaser (negSupp X) X = suppProj X := by
  have hSA_sq : CFC.sqrt X * CFC.sqrt X = X := CFC.sqrt_mul_sqrt_self X hX.nonneg
  have hSAp_sq : CFC.sqrt (negSupp X) * CFC.sqrt (negSupp X) = negSupp X :=
    CFC.sqrt_mul_sqrt_self (negSupp X) (posSemidef_negSupp hX).nonneg
  refine ⟨?_, ?_⟩
  · rw [phaser_def]
    calc CFC.sqrt (negSupp X) * X * CFC.sqrt (negSupp X)
        = (CFC.sqrt (negSupp X) * CFC.sqrt X) * (CFC.sqrt X * CFC.sqrt (negSupp X)) := by
          nth_rw 2 [← hSA_sq]; simp only [Matrix.mul_assoc]
      _ = suppProj X * suppProj X := by rw [sqrt_negSupp_mul_sqrt hX, sqrt_mul_sqrt_negSupp hX]
      _ = suppProj X := suppProj_mul_self X
  · rw [phaser_def]
    calc CFC.sqrt X * negSupp X * CFC.sqrt X
        = (CFC.sqrt X * CFC.sqrt (negSupp X)) * (CFC.sqrt (negSupp X) * CFC.sqrt X) := by
          nth_rw 1 [← hSAp_sq]; simp only [Matrix.mul_assoc]
      _ = suppProj X * suppProj X := by rw [sqrt_mul_sqrt_negSupp hX, sqrt_negSupp_mul_sqrt hX]
      _ = suppProj X := suppProj_mul_self X

/-- **Combined statement of Theorem 3 (`\label{theorem:compmaxmixed}`)**: composing a positive
semidefinite density matrix $X$ with $\neg_{\mathrm{supp}} X$ via `spider`, `fuzz`,
`fuzzSpectral`, or `phaser` in either argument order yields
$\mathbb{I}_{\mathrm{supp}} = \mathrm{suppProj}(X)$ (`sections/Appendix.tex`, lines 55–87). -/
theorem theorem_compmaxmixed {X : Matrix n n 𝕜} (hX : X.PosSemidef) :
    spider X (isHermitian_negSupp X) = suppProj X ∧
      spider (negSupp X) hX.1 = suppProj X ∧
      fuzz X (isHermitian_negSupp X) = suppProj X ∧
      fuzz (negSupp X) hX.1 = suppProj X ∧
      fuzzSpectral X (isHermitian_negSupp X) = suppProj X ∧
      fuzzSpectral (negSupp X) hX.1 = suppProj X ∧
      phaser X (negSupp X) = suppProj X ∧
      phaser (negSupp X) X = suppProj X :=
  ⟨(theorem_compmaxmixed_spider hX).1, (theorem_compmaxmixed_spider hX).2,
    (theorem_compmaxmixed_fuzz hX).1, (theorem_compmaxmixed_fuzz hX).2,
    (theorem_compmaxmixed_fuzzSpectral hX).1, (theorem_compmaxmixed_fuzzSpectral hX).2,
    (theorem_compmaxmixed_phaser hX).1, (theorem_compmaxmixed_phaser hX).2⟩

/-- **Corollary 2 (`\label{cor:compmaxmixed}`) for `spiderInBasis`**: composing $X$ with
$\neg_{\mathrm{inv}, t} X$ in $X$'s eigenbasis yields $t • \mathrm{suppProj}(X)$. -/
theorem cor_compmaxmixed_spiderInBasis (t : ℝ) {X : Matrix n n 𝕜} (hX : X.PosSemidef) :
    spiderInBasis hX.1.eigenvectorUnitary X (negInvWeighted t X) = t • suppProj X := by
  set U := hX.1.eigenvectorUnitary
  have hinv_diag : negInvWeighted t X = (U : Matrix n n 𝕜) *
      Matrix.diagonal (RCLike.ofReal ∘ fun i ↦
        if hX.1.eigenvalues i = 0 then 1 - t else t * (hX.1.eigenvalues i)⁻¹) *
      (U : Matrix n n 𝕜)ᴴ := by
    rw [negInvWeighted_eq_cfc t X, hX.1.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
      star_eq_conjTranspose]; rfl
  have hsupp_diag : suppProj X = (U : Matrix n n 𝕜) *
      Matrix.diagonal (RCLike.ofReal ∘ fun i ↦ if hX.1.eigenvalues i = 0 then 0 else 1) *
      (U : Matrix n n 𝕜)ᴴ := by
    rw [suppProj_def, hX.1.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
      star_eq_conjTranspose]; rfl
  have hUX : (U : Matrix n n 𝕜)ᴴ * X * (U : Matrix n n 𝕜) =
      Matrix.diagonal (RCLike.ofReal ∘ hX.1.eigenvalues) := by
    simpa [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using
      hX.1.conjStarAlgAut_star_eigenvectorUnitary
  rw [hinv_diag, spiderInBasis_eq_fuzzInBasis_of_diag, fuzzInBasis_eq_conj_diagonal, hUX,
    hsupp_diag, ← Matrix.smul_mul, ← Matrix.mul_smul]
  congr 2; ext i j
  by_cases hij : i = j
  · subst hij
    simp only [diagonal_apply_eq, Function.comp_apply, ← RCLike.ofReal_mul]
    by_cases h0 : hX.1.eigenvalues i = 0 <;> simp [h0, Algebra.smul_def]
  · simp [diagonal_apply_ne _ hij]

/-- **Corollary 2 (`\label{cor:compmaxmixed}`) for `spider` (left argument)**:
$\mathrm{spider}(\neg_{\mathrm{inv}, t} X, X) = t • \mathrm{suppProj}(X)$. -/
theorem cor_compmaxmixed_spider_left (t : ℝ) {X : Matrix n n 𝕜} (hX : X.PosSemidef) :
    spider (negInvWeighted t X) hX.1 = t • suppProj X := by
  rw [spider_def, spiderInBasis_comm]
  exact cor_compmaxmixed_spiderInBasis t hX

/-- **Corollary 2 (`\label{cor:compmaxmixed}`) for `fuzz` (left argument)**:
$\mathrm{fuzz}(\neg_{\mathrm{inv}, t} X, X) = t • \mathrm{suppProj}(X)$. -/
theorem cor_compmaxmixed_fuzz_left (t : ℝ) {X : Matrix n n 𝕜} (hX : X.PosSemidef) :
    fuzz (negInvWeighted t X) hX.1 = t • suppProj X := by
  rw [← spider_eq_fuzz (negInvWeighted t X) hX.1]
  exact cor_compmaxmixed_spider_left t hX

/-- **Corollary 2 (`\label{cor:compmaxmixed}`) for `fuzzInBasis`**: composing $X$ with
$\neg_{\mathrm{inv}, t} X$ in $X$'s eigenbasis via `fuzzInBasis` yields
$t • \mathrm{suppProj}(X)$. -/
theorem cor_compmaxmixed_fuzzInBasis (t : ℝ) {X : Matrix n n 𝕜} (hX : X.PosSemidef) :
    fuzzInBasis hX.1.eigenvectorUnitary
      (fun i ↦ if hX.1.eigenvalues i = 0 then 1 - t else t * (hX.1.eigenvalues i)⁻¹) X =
      t • suppProj X := by
  rw [← spiderInBasis_eq_fuzzInBasis_of_diag]
  have hinv_diag :
      (hX.1.eigenvectorUnitary : Matrix n n 𝕜) *
          Matrix.diagonal (RCLike.ofReal ∘ fun i ↦
            if hX.1.eigenvalues i = 0 then 1 - t else t * (hX.1.eigenvalues i)⁻¹) *
          (hX.1.eigenvectorUnitary : Matrix n n 𝕜)ᴴ = negInvWeighted t X := by
    rw [negInvWeighted_eq_cfc t X, hX.1.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
      star_eq_conjTranspose]; rfl
  rw [hinv_diag]
  exact cor_compmaxmixed_spiderInBasis t hX

private lemma mul_negInvWeighted_self (t : ℝ) {X : Matrix n n 𝕜} (hX : X.IsHermitian) :
    X * negInvWeighted t X = t • suppProj X := by
  rw [negInvWeighted_def, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
    mul_negSupp_self hX, mul_negKer_self hX, smul_zero, add_zero]

private lemma negInvWeighted_mul_self (t : ℝ) {X : Matrix n n 𝕜} (hX : X.IsHermitian) :
    negInvWeighted t X * X = t • suppProj X := by
  rw [negInvWeighted_def, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul,
    negSupp_mul_self hX, negKer_mul_eq_zero hX, smul_zero, add_zero]

private lemma suppProj_mul_eigenspaceProjector_negInvWeighted (t : ℝ)
    {X : Matrix n n 𝕜} (hX : X.IsHermitian) (μ : ℝ) :
    suppProj X * eigenspaceProjector (negInvWeighted t X) μ =
      eigenspaceProjector (negInvWeighted t X) μ * suppProj X := by
  rw [eigenspaceProjector_def, negInvWeighted_eq_cfc t X,
    ← cfc_comp (fun y : ℝ ↦ if y = μ then (1 : ℝ) else 0)
      (fun x : ℝ ↦ if x = 0 then 1 - t else t * x⁻¹) X hX.isSelfAdjoint
      ((X.finite_real_spectrum.image _).continuousOn _)
      (X.finite_real_spectrum.continuousOn _),
    suppProj_def]
  exact cfc_mul_comm _ _

/-- **Corollary 2 (`\label{cor:compmaxmixed}`) for `fuzzSpectral`**: unconditionally for every
$t \in \mathbb{R}$ and positive semidefinite $X$, canonical eigenspace `fuzzSpectral` in either
argument order yields $t • \mathrm{suppProj}(X)$. -/
theorem cor_compmaxmixed_fuzzSpectral (t : ℝ) {X : Matrix n n 𝕜} (hX : X.PosSemidef) :
    fuzzSpectral X (isHermitian_negInvWeighted t X) = t • suppProj X ∧
      fuzzSpectral (negInvWeighted t X) hX.1 = t • suppProj X := by
  set hY := isHermitian_negInvWeighted t X
  refine ⟨?_, ?_⟩
  · rw [fuzzSpectral_def]
    calc ∑ μ ∈ Finset.image hY.eigenvalues Finset.univ,
            (μ : 𝕜) • (eigenspaceProjector (negInvWeighted t X) μ * X *
              eigenspaceProjector (negInvWeighted t X) μ)
        = ∑ μ ∈ Finset.image hY.eigenvalues Finset.univ,
            t • (eigenspaceProjector (negInvWeighted t X) μ * suppProj X) := by
          refine Finset.sum_congr rfl fun μ _ ↦ ?_
          calc (μ : 𝕜) • (eigenspaceProjector (negInvWeighted t X) μ * X *
                eigenspaceProjector (negInvWeighted t X) μ)
              = (((μ : 𝕜) • eigenspaceProjector (negInvWeighted t X) μ) * X) *
                  eigenspaceProjector (negInvWeighted t X) μ := by
                rw [← Matrix.smul_mul, ← Matrix.smul_mul]
            _ = (eigenspaceProjector (negInvWeighted t X) μ * (negInvWeighted t X * X)) *
                  eigenspaceProjector (negInvWeighted t X) μ := by
                rw [← eigenspaceProjector_mul_self_eq hY μ]; simp only [Matrix.mul_assoc]
            _ = (eigenspaceProjector (negInvWeighted t X) μ * (t • suppProj X)) *
                  eigenspaceProjector (negInvWeighted t X) μ := by
                rw [negInvWeighted_mul_self t hX.1]
            _ = t • ((suppProj X * eigenspaceProjector (negInvWeighted t X) μ) *
                  eigenspaceProjector (negInvWeighted t X) μ) := by
                rw [Matrix.mul_smul, Matrix.smul_mul,
                  suppProj_mul_eigenspaceProjector_negInvWeighted t hX.1 μ]
            _ = t • (eigenspaceProjector (negInvWeighted t X) μ * suppProj X) := by
                rw [Matrix.mul_assoc, eigenspaceProjector_mul_self _ μ,
                  suppProj_mul_eigenspaceProjector_negInvWeighted t hX.1 μ]
      _ = t • ((∑ μ ∈ Finset.image hY.eigenvalues Finset.univ,
            eigenspaceProjector (negInvWeighted t X) μ) * suppProj X) := by
          rw [← Finset.smul_sum, ← Finset.sum_mul]
      _ = t • suppProj X := by rw [sum_eigenspaceProjector_eq_one hY, Matrix.one_mul]
  · rw [fuzzSpectral_def]
    calc ∑ μ ∈ Finset.image hX.1.eigenvalues Finset.univ,
            (μ : 𝕜) • (eigenspaceProjector X μ * negInvWeighted t X * eigenspaceProjector X μ)
        = ∑ μ ∈ Finset.image hX.1.eigenvalues Finset.univ,
            t • (eigenspaceProjector X μ * suppProj X) := by
          refine Finset.sum_congr rfl fun μ _ ↦ ?_
          have hcomm : suppProj X * eigenspaceProjector X μ =
              eigenspaceProjector X μ * suppProj X := by
            rw [suppProj_def, eigenspaceProjector_def]; exact cfc_mul_comm _ _
          calc (μ : 𝕜) • (eigenspaceProjector X μ * negInvWeighted t X * eigenspaceProjector X μ)
              = (((μ : 𝕜) • eigenspaceProjector X μ) * negInvWeighted t X) *
                  eigenspaceProjector X μ := by
                rw [← Matrix.smul_mul, ← Matrix.smul_mul]
            _ = (eigenspaceProjector X μ * (X * negInvWeighted t X)) *
                  eigenspaceProjector X μ := by
                rw [← eigenspaceProjector_mul_self_eq hX.1 μ]; simp only [Matrix.mul_assoc]
            _ = (eigenspaceProjector X μ * (t • suppProj X)) * eigenspaceProjector X μ := by
                rw [mul_negInvWeighted_self t hX.1]
            _ = t • ((suppProj X * eigenspaceProjector X μ) * eigenspaceProjector X μ) := by
                rw [Matrix.mul_smul, Matrix.smul_mul, hcomm]
            _ = t • (eigenspaceProjector X μ * suppProj X) := by
                rw [Matrix.mul_assoc, eigenspaceProjector_mul_self X μ, hcomm]
      _ = t • ((∑ μ ∈ Finset.image hX.1.eigenvalues Finset.univ,
            eigenspaceProjector X μ) * suppProj X) := by
          rw [← Finset.smul_sum, ← Finset.sum_mul]
      _ = t • suppProj X := by rw [sum_eigenspaceProjector_eq_one hX.1, Matrix.one_mul]

/-- **Corollary 2 (`\label{cor:compmaxmixed}`) for `spider` and `fuzz` in the eigenbasis of
$\neg_{\mathrm{inv}, t} X$** under spectral disjointness between the support and kernel
eigenvalues of $\neg_{\mathrm{inv}, t} X$. -/
theorem cor_compmaxmixed_spider_of_disjoint (t : ℝ) {X : Matrix n n 𝕜} (hX : X.PosSemidef)
    (hdisj : ∀ i, hX.1.eigenvalues i ≠ 0 → t * (hX.1.eigenvalues i)⁻¹ ≠ 1 - t) :
    spider X (isHermitian_negInvWeighted t X) = t • suppProj X ∧
      fuzz X (isHermitian_negInvWeighted t X) = t • suppProj X := by
  let Y : Matrix n n 𝕜 := negInvWeighted t X
  have hY : Y.IsHermitian := isHermitian_negInvWeighted t X
  let V := hY.eigenvectorUnitary
  have hV₁ : (V : Matrix n n 𝕜)ᴴ * (V : Matrix n n 𝕜) = 1 := Unitary.coe_star_mul_self V
  have hV₂ : (V : Matrix n n 𝕜) * (V : Matrix n n 𝕜)ᴴ = 1 := Unitary.coe_mul_star_self V
  let v : n → n → 𝕜 := fun i ↦ (V : Matrix n n 𝕜) *ᵥ Pi.single i 1
  have hst (i : n) : star (v i) = Pi.single i (1 : 𝕜) ᵥ* (V : Matrix n n 𝕜)ᴴ := by
    rw [Matrix.star_mulVec]
    congr 1; ext j; by_cases hj : j = i <;> simp [hj]
  have hquad (M : Matrix n n 𝕜) (i : n) :
      star (v i) ⬝ᵥ (M *ᵥ v i) = ((V : Matrix n n 𝕜)ᴴ * M * (V : Matrix n n 𝕜)) i i := by
    rw [hst]
    have hrow : Pi.single i (1 : 𝕜) ᵥ* (V : Matrix n n 𝕜)ᴴ = ((V : Matrix n n 𝕜)ᴴ) i := by
      ext k; simp [vecMul]
    have hcol : (M * (V : Matrix n n 𝕜)) *ᵥ Pi.single i (1 : 𝕜) =
        fun k ↦ (M * (V : Matrix n n 𝕜)) k i := by
      ext k; simp [Matrix.mulVec]
    rw [Matrix.mulVec_mulVec, hrow, hcol, Matrix.mul_assoc]
    rfl
  have hv_norm (i : n) : star (v i) ⬝ᵥ v i = 1 := by
    nth_rw 2 [← Matrix.one_mulVec (v i)]
    rw [hquad 1 i, Matrix.mul_one, hV₁, Matrix.one_apply_eq]
  have hv_eig (i : n) : Y *ᵥ v i = (hY.eigenvalues i : 𝕜) • v i := by
    have hspec : Y = (V : Matrix n n 𝕜) * Matrix.diagonal (RCLike.ofReal ∘ hY.eigenvalues) *
        (V : Matrix n n 𝕜)ᴴ := by
      simpa [Y, V, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using hY.spectral_theorem
    have hds : Matrix.diagonal (RCLike.ofReal ∘ hY.eigenvalues) *ᵥ Pi.single i (1 : 𝕜) =
        (hY.eigenvalues i : 𝕜) • Pi.single i 1 := by
      ext j; by_cases hj : j = i <;> simp [hj]
    dsimp only [v]
    conv_lhs => rw [hspec]
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc ((V : Matrix n n 𝕜) * _), hV₁, Matrix.mul_one,
      ← Matrix.mulVec_mulVec, hds, Matrix.mulVec_smul]
  let c : n → ℝ := fun i ↦ if hY.eigenvalues i = 1 - t then 0 else 1
  have hv_supp (i : n) : suppProj X *ᵥ v i = (c i : 𝕜) • v i := by
    by_cases hμ : hY.eigenvalues i = 1 - t
    · simp only [c, hμ, ↓reduceIte, RCLike.ofReal_zero, zero_smul]
      let K : Matrix n n 𝕜 :=
        cfc (fun x : ℝ ↦ if x = 0 then (0 : ℝ) else (t * x⁻¹ - (1 - t))⁻¹) X
      have hYsub : Y - ((1 - t : ℝ) : 𝕜) • (1 : Matrix n n 𝕜) =
          cfc (fun x : ℝ ↦ if x = 0 then (0 : ℝ) else t * x⁻¹ - (1 - t)) X := by
        rw [show Y = cfc (fun x : ℝ ↦ if x = 0 then 1 - t else t * x⁻¹) X from
              negInvWeighted_eq_cfc t X,
            ← RCLike.real_smul_eq_coe_smul (K := 𝕜), ← Algebra.algebraMap_eq_smul_one,
            ← cfc_const (1 - t) X hX.1.isSelfAdjoint,
            ← _root_.cfc_sub (a := X) _ _ (X.finite_real_spectrum.continuousOn _)
              (X.finite_real_spectrum.continuousOn _)]
        exact cfc_congr fun x _ ↦ by by_cases hx : x = 0 <;> simp [hx]
      have hKY : K * (Y - ((1 - t : ℝ) : 𝕜) • (1 : Matrix n n 𝕜)) = suppProj X := by
        rw [hYsub, ← _root_.cfc_mul (a := X) _ _ (X.finite_real_spectrum.continuousOn _)
          (X.finite_real_spectrum.continuousOn _),
          cfc_eq_sum_eigenProjector hX.1, suppProj_def, cfc_eq_sum_eigenProjector hX.1]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : hX.1.eigenvalues j = 0
        · simp [hj]
        · have hne : t * (hX.1.eigenvalues j)⁻¹ - (1 - t) ≠ 0 :=
            sub_ne_zero.mpr (hdisj j hj)
          simp [hj, inv_mul_cancel₀ hne]
      have hzero : (Y - ((1 - t : ℝ) : 𝕜) • (1 : Matrix n n 𝕜)) *ᵥ v i = 0 := by
        rw [sub_mulVec, hv_eig i, hμ, smul_mulVec, one_mulVec, sub_self]
      rw [← hKY, ← Matrix.mulVec_mulVec, hzero, mulVec_zero]
    · simp only [c, hμ, ↓reduceIte, RCLike.ofReal_one, one_smul]
      have hkerY : negKer X * Y = ((1 - t : ℝ) : 𝕜) • negKer X := by
        have hkn : negKer X * negSupp X = 0 := by
          have h := congrArg conjTranspose (negSupp_mul_negKer hX.1)
          rwa [conjTranspose_mul, (isHermitian_negKer X).eq, (isHermitian_negSupp X).eq,
            conjTranspose_zero] at h
        rw [show Y = t • negSupp X + (1 - t) • negKer X from negInvWeighted_def t X,
          Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, hkn, negKer_mul_self X, smul_zero,
          zero_add, RCLike.real_smul_eq_coe_smul (K := 𝕜)]
      have h1 : (hY.eigenvalues i : 𝕜) • (negKer X *ᵥ v i) =
          ((1 - t : ℝ) : 𝕜) • (negKer X *ᵥ v i) := by
        calc (hY.eigenvalues i : 𝕜) • (negKer X *ᵥ v i)
            = negKer X *ᵥ ((hY.eigenvalues i : 𝕜) • v i) := by rw [mulVec_smul]
          _ = (negKer X * Y) *ᵥ v i := by rw [← hv_eig i, Matrix.mulVec_mulVec]
          _ = ((1 - t : ℝ) : 𝕜) • (negKer X *ᵥ v i) := by rw [hkerY, smul_mulVec]
      have h2 : ((hY.eigenvalues i - (1 - t) : ℝ) : 𝕜) • (negKer X *ᵥ v i) = 0 := by
        push_cast at h1 ⊢; rw [sub_smul, h1, sub_self]
      have hkerv : negKer X *ᵥ v i = 0 :=
        (smul_eq_zero.mp h2).resolve_left (RCLike.ofReal_ne_zero.mpr (sub_ne_zero.mpr hμ))
      have hsum : suppProj X *ᵥ v i + negKer X *ᵥ v i = v i := by
        rw [← add_mulVec, suppProj_add_negKer hX.1, one_mulVec]
      rwa [hkerv, add_zero] at hsum
  have hsupp_diag : suppProj X =
      (V : Matrix n n 𝕜) * Matrix.diagonal (RCLike.ofReal ∘ c) * (V : Matrix n n 𝕜)ᴴ := by
    have hmulV : suppProj X * (V : Matrix n n 𝕜) =
        (V : Matrix n n 𝕜) * Matrix.diagonal (RCLike.ofReal ∘ c) := by
      ext a i
      have hcol := congrFun (hv_supp i) a
      rw [Matrix.mulVec_mulVec] at hcol
      simpa [v, mul_comm] using hcol
    rw [← hmulV, Matrix.mul_assoc, hV₂, Matrix.mul_one]
  have hdiag_entry (i : n) :
      (hY.eigenvalues i : 𝕜) * ((V : Matrix n n 𝕜)ᴴ * X * (V : Matrix n n 𝕜)) i i =
        (t : 𝕜) * (c i : 𝕜) := by
    calc (hY.eigenvalues i : 𝕜) * ((V : Matrix n n 𝕜)ᴴ * X * (V : Matrix n n 𝕜)) i i
        = (hY.eigenvalues i : 𝕜) * (star (v i) ⬝ᵥ (X *ᵥ v i)) := by rw [hquad X i]
      _ = star ((hY.eigenvalues i : 𝕜) • v i) ⬝ᵥ (X *ᵥ v i) := by
          rw [star_smul, RCLike.star_def, RCLike.conj_ofReal, smul_dotProduct, smul_eq_mul]
      _ = star (v i) ⬝ᵥ ((Yᴴ * X) *ᵥ v i) := by
          rw [← hv_eig i, Matrix.star_mulVec, ← dotProduct_mulVec, Matrix.mulVec_mulVec]
      _ = star (v i) ⬝ᵥ ((t • suppProj X) *ᵥ v i) := by
          rw [hY.eq, negInvWeighted_mul_self t hX.1]
      _ = (t : 𝕜) * (c i : 𝕜) := by
          rw [smul_mulVec, hv_supp i, RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_smul,
            dotProduct_smul, hv_norm i, smul_eq_mul, mul_one]
  have hfuzz : fuzz X hY = t • suppProj X := by
    rw [fuzz_def, fuzzInBasis_eq_conj_diagonal, hsupp_diag,
      RCLike.real_smul_eq_coe_smul (K := 𝕜), ← smul_mul_assoc, ← mul_smul_comm]
    congr 2; ext i j
    by_cases hij : i = j
    · subst hij
      simpa [Algebra.smul_def] using hdiag_entry i
    · simp [diagonal_apply_ne _ hij]
  exact ⟨(spider_eq_fuzz X hY).trans hfuzz, hfuzz⟩

/-- **Basis-degeneracy witness for `spider` on $\neg_{\mathrm{inv}} X$**: for the rank-$1$ pure
state $X = \mathrm{diag}(1, 0)$ in $M_2(\mathbb{K})$, $\neg_{\mathrm{inv}} X = \frac{1}{2} I_2$
is scalar, so the Hadamard unitary $H$ is an eigenbasis of $\neg_{\mathrm{inv}} X$ satisfying
$\mathrm{spider}_H(X, \neg_{\mathrm{inv}} X) = \frac{1}{4} I_2 \ne
\frac{1}{2}\mathrm{suppProj}(X)$. -/
theorem exists_spiderInBasis_negInv_ne_half_suppProj :
    ∃ (X : Matrix (Fin 2) (Fin 2) 𝕜) (H : Matrix.unitaryGroup (Fin 2) 𝕜),
      IsNormalizedDensity X ∧ X.trace = 1 ∧
      negInv X = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) 𝕜) ∧
      (H : Matrix (Fin 2) (Fin 2) 𝕜)ᴴ * negInv X * (H : Matrix (Fin 2) (Fin 2) 𝕜) =
        Matrix.diagonal (RCLike.ofReal ∘ (![(1 / 2 : ℝ), 1 / 2] : Fin 2 → ℝ)) ∧
      spiderInBasis H X (negInv X) = (1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) 𝕜) ∧
      spiderInBasis H X (negInv X) ≠ (1 / 2 : ℝ) • suppProj X := by
  let X : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.diagonal ![(1 : 𝕜), 0]
  let s : 𝕜 := ((Real.sqrt (1 / 2) : ℝ) : 𝕜)
  let Hmat : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![s, s], ![s, -s]]
  have hs_star : star s = s := RCLike.conj_ofReal _
  have hs_sq : s * s = (1 / 2 : 𝕜) := by
    dsimp only [s]; rw [← RCLike.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; push_cast; norm_num
  have hHmat_H : Hmatᴴ = Hmat := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Hmat, hs_star]
  have hHmat_mul : Hmat * Hmat = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Hmat, Matrix.mul_apply, Fin.sum_univ_two, hs_sq] <;> ring
  have hHmat_star : star Hmat = Hmat := hHmat_H
  let H : Matrix.unitaryGroup (Fin 2) 𝕜 :=
    ⟨Hmat, ⟨by rw [hHmat_star, hHmat_mul], by rw [hHmat_star, hHmat_mul]⟩⟩
  have hH₁ : (H : Matrix (Fin 2) (Fin 2) 𝕜)ᴴ * (H : Matrix (Fin 2) (Fin 2) 𝕜) = 1 :=
    Unitary.coe_star_mul_self H
  have hH₂ : (H : Matrix (Fin 2) (Fin 2) 𝕜) * (H : Matrix (Fin 2) (Fin 2) 𝕜)ᴴ = 1 :=
    Unitary.coe_mul_star_self H
  have hX_psd : X.PosSemidef := by
    rw [posSemidef_diagonal_iff]; intro i; fin_cases i <;> [exact zero_le_one; exact le_rfl]
  have h1X_psd : (1 - X).PosSemidef := by
    have h : (1 : Matrix (Fin 2) (Fin 2) 𝕜) - X = Matrix.diagonal ![(0 : 𝕜), 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [X]
    rw [h, posSemidef_diagonal_iff]; intro i; fin_cases i <;> [exact le_rfl; exact zero_le_one]
  have hXtr : X.trace = 1 := by simp [X, trace_diagonal, Fin.sum_univ_two]
  have hX_ofReal : X = Matrix.diagonal fun i : Fin 2 ↦ ((![(1 : ℝ), 0] i : ℝ) : 𝕜) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [X]
  have hsupp : suppProj X = X := by
    rw [suppProj_def, hX_ofReal, cfc_diagonal_ofReal]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hnegInv : negInv X = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) 𝕜) := by
    rw [negInv_def, negInvWeighted_eq_cfc, hX_ofReal, cfc_diagonal_ofReal]
    ext i j; fin_cases i <;> fin_cases j
    · simp [RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    · simp
    · simp
    · suffices ((1 - (1 / 2 : ℝ) : ℝ) : 𝕜) = ((1 / 2 : ℝ) : 𝕜) by
        simpa [RCLike.real_smul_eq_coe_smul (K := 𝕜)] using this
      norm_num
  have hH_diag : (H : Matrix (Fin 2) (Fin 2) 𝕜)ᴴ * negInv X * (H : Matrix (Fin 2) (Fin 2) 𝕜) =
      Matrix.diagonal (RCLike.ofReal ∘ (![(1 / 2 : ℝ), 1 / 2] : Fin 2 → ℝ)) := by
    rw [hnegInv, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hH₁]
    ext i j; fin_cases i <;> fin_cases j <;> simp [RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  have hspider : spiderInBasis H X (negInv X) = (1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) 𝕜) := by
    rw [spiderInBasis_eq_conj_hadamard, hH_diag]
    have hhad :
        ((H : Matrix (Fin 2) (Fin 2) 𝕜)ᴴ * X * (H : Matrix (Fin 2) (Fin 2) 𝕜)) ⊙
            Matrix.diagonal (RCLike.ofReal ∘ (![(1 / 2 : ℝ), 1 / 2] : Fin 2 → ℝ)) =
          (1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) 𝕜) := by
      ext i j; fin_cases i <;> fin_cases j
      · suffices s * s * ((1 / 2 : ℝ) : 𝕜) = ((1 / 4 : ℝ) : 𝕜) by
          simpa [H, Hmat, hHmat_H, X, vecMul, dotProduct, Matrix.mul_apply, Fin.sum_univ_two,
            RCLike.real_smul_eq_coe_smul (K := 𝕜)] using this
        rw [hs_sq]; push_cast; norm_num
      · simp [H, Hmat, hHmat_H, X]
      · simp [H, Hmat, hHmat_H, X]
      · suffices (-s) * (-s) * ((1 / 2 : ℝ) : 𝕜) = ((1 / 4 : ℝ) : 𝕜) by
          simpa [H, Hmat, hHmat_H, X, vecMul, dotProduct, Matrix.mul_apply, Fin.sum_univ_two,
            RCLike.real_smul_eq_coe_smul (K := 𝕜)] using this
        rw [neg_mul_neg, hs_sq]; push_cast; norm_num
    rw [hhad, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hH₂]
  have hne : spiderInBasis H X (negInv X) ≠ (1 / 2 : ℝ) • suppProj X := by
    rw [hspider, hsupp]; intro h
    have h11 := congrFun (congrFun h 1) 1
    simp [X, RCLike.real_smul_eq_coe_smul (K := 𝕜)] at h11
  exact ⟨X, H, ⟨hX_psd, h1X_psd⟩, hXtr, hnegInv, hH_diag, hspider, hne⟩

/-- **Corollary 2 (`\label{cor:compmaxmixed}`) for `phaser`**: composing a positive semidefinite
density matrix $X$ with $\neg_{\mathrm{inv}, t} X$ ($t \in [0, 1]$) via `phaser` yields
$t • \mathrm{suppProj}(X)$. -/
theorem cor_compmaxmixed_phaser {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    {X : Matrix n n 𝕜} (hX : X.PosSemidef) :
    phaser X (negInvWeighted t X) = t • suppProj X ∧
      phaser (negInvWeighted t X) X = t • suppProj X := by
  set U := hX.1.eigenvectorUnitary
  have hX_diag : X = (U : Matrix n n 𝕜) * Matrix.diagonal (RCLike.ofReal ∘ hX.1.eigenvalues) *
      (U : Matrix n n 𝕜)ᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using hX.1.spectral_theorem
  let b : n → ℝ := fun i ↦
    if hX.1.eigenvalues i = 0 then 1 - t else t * (hX.1.eigenvalues i)⁻¹
  have hb : ∀ i, 0 ≤ b i := fun i ↦ by
    dsimp [b]
    by_cases h0 : hX.1.eigenvalues i = 0
    · simp [h0, sub_nonneg.mpr ht₁]
    · simp only [h0, ↓reduceIte]; exact mul_nonneg ht₀ (inv_nonneg.mpr (hX.eigenvalues_nonneg i))
  have hinv_diag : negInvWeighted t X =
      (U : Matrix n n 𝕜) * Matrix.diagonal (RCLike.ofReal ∘ b) * (U : Matrix n n 𝕜)ᴴ := by
    rw [negInvWeighted_eq_cfc t X, hX.1.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
      star_eq_conjTranspose]; rfl
  have hprod (i : n) : ((hX.1.eigenvalues i * b i : ℝ) : 𝕜) =
      (t : 𝕜) * (if hX.1.eigenvalues i = 0 then (0 : 𝕜) else 1) := by
    dsimp [b]
    by_cases h0 : hX.1.eigenvalues i = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte, mul_one]; push_cast
      rw [mul_comm (t : 𝕜), ← mul_assoc, mul_inv_cancel₀ (RCLike.ofReal_ne_zero.mpr h0), one_mul]
  have hprod' (i : n) : ((b i * hX.1.eigenvalues i : ℝ) : 𝕜) =
      (t : 𝕜) * (if hX.1.eigenvalues i = 0 then (0 : 𝕜) else 1) := by
    rw [mul_comm (b i), hprod i]
  have hsupp_diag : t • suppProj X =
      (U : Matrix n n 𝕜) *
        Matrix.diagonal (fun i ↦ (t : 𝕜) * (if hX.1.eigenvalues i = 0 then (0 : 𝕜) else 1)) *
        (U : Matrix n n 𝕜)ᴴ := by
    rw [suppProj_def, hX.1.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
      star_eq_conjTranspose, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2; ext i j
    by_cases hij : i = j
    · subst hij; simp [Algebra.smul_def]
    · simp [diagonal_apply_ne _ hij]
  refine ⟨?_, ?_⟩
  · rw [hinv_diag]
    nth_rw 1 [hX_diag]
    rw [phaser_eq_conj_diagonal_of_same_basis U hX.1.eigenvalues b hb, hsupp_diag]
    congr 2; ext i j; by_cases hij : i = j <;> simp [hij, hprod]
  · rw [hinv_diag]
    nth_rw 1 [hX_diag]
    rw [phaser_eq_conj_diagonal_of_same_basis U b hX.1.eigenvalues hX.eigenvalues_nonneg,
      hsupp_diag]
    congr 2; ext i j; by_cases hij : i = j <;> simp [hij, hprod']

private lemma fuzzSpectral_congr_right {A B₁ B₂ : Matrix n n 𝕜}
    (hB₁ : B₁.IsHermitian) (hB₂ : B₂.IsHermitian) (h : B₁ = B₂) :
    fuzzSpectral A hB₁ = fuzzSpectral A hB₂ := by
  subst h; rfl

/-- **Combined statement of Corollary 2 (`\label{cor:compmaxmixed}`) for $\neg_{\mathrm{inv}}$**:
composing a positive semidefinite density matrix $X$ with $\neg_{\mathrm{inv}} X$ via `spider`
(in $X$'s eigenbasis), `fuzz` (in $X$'s eigenbasis), canonical eigenspace `fuzzSpectral` (in
either order), or `phaser` (in either order) yields $(1 / 2) • \mathrm{suppProj}(X)$
(`sections/Appendix.tex`, lines 91–94). -/
theorem cor_compmaxmixed {X : Matrix n n 𝕜} (hX : X.PosSemidef) :
    spider (negInv X) hX.1 = (1 / 2 : ℝ) • suppProj X ∧
      fuzz (negInv X) hX.1 = (1 / 2 : ℝ) • suppProj X ∧
      fuzzSpectral X (isHermitian_negInv X) = (1 / 2 : ℝ) • suppProj X ∧
      fuzzSpectral (negInv X) hX.1 = (1 / 2 : ℝ) • suppProj X ∧
      phaser X (negInv X) = (1 / 2 : ℝ) • suppProj X ∧
      phaser (negInv X) X = (1 / 2 : ℝ) • suppProj X := by
  obtain ⟨hfs1, hfs2⟩ := cor_compmaxmixed_fuzzSpectral (1 / 2) hX
  obtain ⟨hp1, hp2⟩ := cor_compmaxmixed_phaser (t := 1 / 2) (by norm_num) (by norm_num) hX
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [negInv_def]; exact cor_compmaxmixed_spider_left (1 / 2) hX
  · rw [negInv_def]; exact cor_compmaxmixed_fuzz_left (1 / 2) hX
  · exact (fuzzSpectral_congr_right (isHermitian_negInv X)
      (isHermitian_negInvWeighted (1 / 2) X) (negInv_def X)).trans hfs1
  · rw [negInv_def]; exact hfs2
  · rw [negInv_def]; exact hp1
  · rw [negInv_def]; exact hp2

end TheoremCompMaxMixed

end Papers.arxiv_2105_05748
