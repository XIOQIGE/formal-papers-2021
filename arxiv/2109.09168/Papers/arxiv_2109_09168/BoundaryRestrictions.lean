module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yury A. Neretin, "Inner functions of matrix
   argument and conjugacy classes in unitary groups", arXiv:2109.09168,
   https://arxiv.org/abs/2109.09168, DOI: https://doi.org/10.4213/sm9673. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_09168.BoundaryStrata

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.CauchyIntegral
import Papers.arxiv_2109_09168.Colligations
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Boundary-Component Restrictions and Proposition 1.8

Formalization of Proposition 1.8(a) (boundary-component factorization for maps in
$\mathrm{Inn}(m, \alpha) \setminus \mathrm{Inn}_\circ(m, \alpha)$) and the counterexample plus
sharp repair for Proposition 1.8(b) from Yu. A. Neretin, *Inner functions of matrix argument and
conjugacy classes in unitary groups* (`arXiv:2109.09168v1`), proved under standard Lean axioms.

## Main declarations

* `linFrac_comp_mem_innSet`, `prop_1_8_a`, `exists_reduce_prop_1_8_a`: Proposition 1.8(a),
  boundary-component factorization and canonical reduction to `innCircSet m (α - k)`.
* `prop18bCounterexample`, `prop18bCounterexample_mem_innSet`, `prop_1_8_b_counterexample`:
  explicit rational inner counterexample to the literal claim of Proposition 1.8(b).
* `linFrac_image_boundaryComponent_of_map_eq`, `prop_1_8_b_repaired`: sharp repaired
  Proposition 1.8(b) under nonvanishing of a rational denominator at one point of the boundary
  component.

## Source correspondence

* Subsection 1.6, Proposition 1.8(a) (`main.tex:663-666`): `prop_1_8_a`,
  `exists_reduce_prop_1_8_a`.
* Subsection 1.6, Proposition 1.8(b) (`main.tex:670-672`): `prop18bCounterexample`,
  `prop_1_8_b_counterexample`, `prop_1_8_b_repaired`.

## Formalization Notes

* **Subsection 1.6, Proposition 1.8(b) (`main.tex:670-671`)**: The literal statement asserts that
  if $F \in \mathrm{Inn}[\mathrm{B}_m, \mathrm{B}_\alpha]$ is continuous at some point of a
  boundary component $C \subset \partial \mathrm{B}_m$, then
  $F \in \mathrm{Inn}[C, \mathrm{B}_\alpha]$.
  This fails for `prop18bCounterexample` $F(z) = \det(z)(z_{11} - \det(z))/(1 - z_{22}) \in
  \mathrm{Inn}(2, 1)$ on $C = \{\mathrm{diag}(u, 1) \mid |u| < 1\}$: $F$ extends continuously to
  $S_0 = \mathrm{diag}(0, 1) \in C$ with value $0$ (due to the cancelling factor $\det(z)$), yet
  admits no limit at $S_1 = \mathrm{diag}(1/2, 1) \in C$ (`prop_1_8_b_counterexample`). The sharp
  repaired statement (`prop_1_8_b_repaired`) assumes that a rational denominator $Q$ of $F = P / Q$
  is nonzero at some $S_0 \in C$ (analogous to Theorem 1.9(b)), which forces $Q \ne 0$ on all of
  $C$ and yields a rational inner restriction on $C$.
-/

public section

namespace Papers.arxiv_2109_09168

open Filter Function Matrix Metric Set
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix.Norms.L2Operator
open scoped Topology

/-! ### 1. Proposition 1.8(a): boundary-component factorization -/
section Proposition18a

/-- Left composition of a rational inner map with a $\mathrm{U}(\alpha, \alpha)$ automorphism
remains a rational inner map. -/
theorem linFrac_comp_mem_innSet {m α : ℕ} {F : matrixBall m → Matrix (Fin α) (Fin α) ℂ}
    {g : Matrix (Fin α ⊕ Fin α) (Fin α ⊕ Fin α) ℂ} (hg : g ∈ pseudoUnitarySet α)
    (hF : F ∈ innSet m α) : (fun z : matrixBall m ↦ linFrac g (F z)) ∈ innSet m α := by
  rw [mem_innSet_iff, isRationalInnerMap_def] at hF ⊢
  obtain ⟨hF_cl, P, Q, hQ, hPQ, hU⟩ := hF
  let M : Matrix (Fin α) (Fin α) (MvPolynomial (Fin m × Fin m) ℂ) := Matrix.of fun i j ↦
    Q * MvPolynomial.C (g.toBlocks₁₁ i j) + ∑ r : Fin α, P i r * MvPolynomial.C (g.toBlocks₂₁ r j)
  let N : Matrix (Fin α) (Fin α) (MvPolynomial (Fin m × Fin m) ℂ) := Matrix.of fun i j ↦
    Q * MvPolynomial.C (g.toBlocks₁₂ i j) + ∑ r : Fin α, P i r * MvPolynomial.C (g.toBlocks₂₂ r j)
  let Q' : MvPolynomial (Fin m × Fin m) ℂ := Q * M.det
  let P' : Fin α → Fin α → MvPolynomial (Fin m × Fin m) ℂ := fun i j ↦ Q * (M.adjugate * N) i j
  have heval : ∀ (w : Matrix (Fin m) (Fin m) ℂ), mvEvalMat w Q ≠ 0 →
      let W : Matrix (Fin α) (Fin α) ℂ :=
        Matrix.of fun a b ↦ mvEvalMat w (P a b) / mvEvalMat w Q
      W ∈ closedMatrixBall α →
      mvEvalMat w Q' ≠ 0 ∧
        (Matrix.of fun i j ↦ mvEvalMat w (P' i j) / mvEvalMat w Q') = linFrac g W := by
    intro w hqw W hW
    let ev : MvPolynomial (Fin m × Fin m) ℂ →+* ℂ := MvPolynomial.eval (fun ij ↦ w ij.1 ij.2)
    have hqw' : ev Q ≠ 0 := by rwa [← mvEvalMat_def]
    have hM : ev.mapMatrix M = mvEvalMat w Q • (g.toBlocks₁₁ + W * g.toBlocks₂₁) := by
      ext i j; simp only [RingHom.mapMatrix_apply, map_apply, M, Matrix.of_apply, map_add, map_mul,
        map_sum, MvPolynomial.eval_C, Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply,
        smul_eq_mul, mul_add, Finset.mul_sum, W, ev, mvEvalMat_def]
      congr 1; exact Finset.sum_congr rfl fun r _ ↦ by
        rw [← mul_assoc, mul_div_cancel₀ _ hqw']
    have hN : ev.mapMatrix N = mvEvalMat w Q • (g.toBlocks₁₂ + W * g.toBlocks₂₂) := by
      ext i j; simp only [RingHom.mapMatrix_apply, map_apply, N, Matrix.of_apply, map_add, map_mul,
        map_sum, MvPolynomial.eval_C, Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply,
        smul_eq_mul, mul_add, Finset.mul_sum, W, ev, mvEvalMat_def]
      congr 1; exact Finset.sum_congr rfl fun r _ ↦ by
        rw [← mul_assoc, mul_div_cancel₀ _ hqw']
    have hdet : mvEvalMat w M.det =
        mvEvalMat w Q ^ α * (g.toBlocks₁₁ + W * g.toBlocks₂₁).det := by
      rw [mvEvalMat_def, show MvPolynomial.eval (fun ij ↦ w ij.1 ij.2) M.det = ev M.det from rfl,
        RingHom.map_det, hM, det_smul, Fintype.card_fin]
    have hdet_ne : mvEvalMat w M.det ≠ 0 := by
      rw [hdet]; exact mul_ne_zero (pow_ne_zero α hqw) (det_linFrac_denom_ne_zero hg hW)
    refine ⟨by rw [mvEvalMat_mul]; exact mul_ne_zero hqw hdet_ne, ?_⟩
    have hinv_smul : (mvEvalMat w Q • (g.toBlocks₁₁ + W * g.toBlocks₂₁))⁻¹ =
        (mvEvalMat w Q)⁻¹ • (g.toBlocks₁₁ + W * g.toBlocks₂₁)⁻¹ := by
      refine inv_eq_right_inv ?_
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, mul_inv_cancel₀ hqw, one_smul,
        mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (det_linFrac_denom_ne_zero hg hW))]
    have hinv_eq : (ev.mapMatrix M)⁻¹ * ev.mapMatrix N = linFrac g W := by
      rw [hM, hN, linFrac_def, hinv_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
        inv_mul_cancel₀ hqw, one_smul]
    ext i j
    rw [Matrix.of_apply, ← hinv_eq, Matrix.inv_def, smul_mul_assoc, Matrix.smul_apply, smul_eq_mul,
      Ring.inverse_eq_inv', ← RingHom.map_det, ← RingHom.map_adjugate]
    have hAN : mvEvalMat w ((M.adjugate * N) i j) =
        ((ev.mapMatrix M.adjugate) * ev.mapMatrix N) i j := by
      simp [mvEvalMat_def, ev, Matrix.mul_apply]
    have hP' : mvEvalMat w (P' i j) =
        mvEvalMat w Q * (ev.mapMatrix M.adjugate * ev.mapMatrix N) i j := by
      rw [show P' i j = Q * (M.adjugate * N) i j from rfl, mvEvalMat_mul, hAN]
    have hQ' : mvEvalMat w Q' = mvEvalMat w Q * mvEvalMat w M.det := mvEvalMat_mul w Q M.det
    rw [hP', hQ', show ev M.det = mvEvalMat w M.det from (mvEvalMat_def w M.det).symm]
    field_simp [hqw, hdet_ne]
  refine ⟨fun z ↦ linFrac_mem_closedMatrixBall hg (hF_cl z), P', Q', fun z ↦ ?_, fun z i j ↦ ?_,
    fun u hu huQ' ↦ ?_⟩
  · have hW : (Matrix.of fun a b ↦ mvEvalMat z.1 (P a b) / mvEvalMat z.1 Q) = F z :=
      Matrix.ext fun a b ↦ (hPQ z a b).symm
    exact (heval z.1 (hQ z) (hW ▸ hF_cl z)).1
  · have hW : (Matrix.of fun a b ↦ mvEvalMat z.1 (P a b) / mvEvalMat z.1 Q) = F z :=
      Matrix.ext fun a b ↦ (hPQ z a b).symm
    have h := (heval z.1 (hQ z) (hW ▸ hF_cl z)).2
    rw [hW] at h; exact (congrFun (congrFun h i) j).symm
  · have huQ : mvEvalMat u Q ≠ 0 := left_ne_zero_of_mul (by rwa [← mvEvalMat_mul])
    have hWu : (Matrix.of fun a b ↦ mvEvalMat u (P a b) / mvEvalMat u Q) ∈
        Matrix.unitaryGroup (Fin α) ℂ := hU u hu huQ
    rw [(heval u huQ (unitaryGroup_subset_closedMatrixBall α hWu)).2]
    exact linFrac_mem_unitaryGroup hg hWu

private lemma row_col_norm_sq_le_one {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M ∈ closedMatrixBall n) (r : Fin n) :
    (∑ b : Fin n, ‖M r b‖ ^ 2 ≤ 1) ∧ (∑ a : Fin n, ‖M a r‖ ^ 2 ≤ 1) := by
  have h1 := (posSemidef_iff_dotProduct_mulVec.mp
    (mem_closedMatrixBall_iff_posSemidef_one_sub_mul_conjTranspose_self.mp hM)).2 (Pi.single r 1)
  have h2 := (posSemidef_iff_dotProduct_mulVec.mp
    (mem_closedMatrixBall_iff_posSemidef_one_sub_conjTranspose_mul_self.mp hM)).2 (Pi.single r 1)
  have heq1 : (star (Pi.single r (1 : ℂ)) ⬝ᵥ (1 - M * Mᴴ) *ᵥ Pi.single r 1).re =
      1 - ∑ b : Fin n, ‖M r b‖ ^ 2 := by
    have : star (Pi.single r (1 : ℂ)) ⬝ᵥ (1 - M * Mᴴ) *ᵥ Pi.single r 1 =
        1 - ∑ b : Fin n, ((‖M r b‖ ^ 2 : ℝ) : ℂ) := by
      simp only [sub_mulVec, one_mulVec, dotProduct_sub, ← mulVec_mulVec, dotProduct_mulVec]
      simp [dotProduct, vecMul, Pi.single_apply, Complex.mul_conj']
    rw [this, Complex.sub_re, Complex.one_re, Complex.re_sum]
    simp only [Complex.ofReal_re]
  have heq2 : (star (Pi.single r (1 : ℂ)) ⬝ᵥ (1 - Mᴴ * M) *ᵥ Pi.single r 1).re =
      1 - ∑ a : Fin n, ‖M a r‖ ^ 2 := by
    have : star (Pi.single r (1 : ℂ)) ⬝ᵥ (1 - Mᴴ * M) *ᵥ Pi.single r 1 =
        1 - ∑ a : Fin n, ((‖M a r‖ ^ 2 : ℝ) : ℂ) := by
      simp only [sub_mulVec, one_mulVec, dotProduct_sub, ← mulVec_mulVec, dotProduct_mulVec]
      simp [dotProduct, vecMul, Pi.single_apply, Complex.conj_mul']
    rw [this, Complex.sub_re, Complex.one_re, Complex.re_sum]
    simp only [Complex.ofReal_re]
  have hr1 := (RCLike.nonneg_iff.mp h1).1; have hr2 := (RCLike.nonneg_iff.mp h2).1
  rw [RCLike.re_to_complex, heq1] at hr1; rw [RCLike.re_to_complex, heq2] at hr2
  exact ⟨by linarith, by linarith⟩

private lemma eq_canonicalBoundaryEmbed_of_diag_eq_one {n k : ℕ} (hk : k ≤ n)
    {M : Matrix (Fin n) (Fin n) ℂ} (hM : M ∈ closedMatrixBall n)
    (hdiag : ∀ j : Fin k, M ((boundaryBlockEquiv n k hk).symm (Sum.inr j))
      ((boundaryBlockEquiv n k hk).symm (Sum.inr j)) = 1) :
    M = canonicalBoundaryEmbed n k hk (canonicalBoundaryProj n k hk M) := by
  let e := boundaryBlockEquiv n k hk
  have hrow0 : ∀ (j : Fin k) (b : Fin n),
      b ≠ e.symm (Sum.inr j) → M (e.symm (Sum.inr j)) b = 0 := fun j b hb ↦ by
    have hsum := (row_col_norm_sq_le_one hM (e.symm (Sum.inr j))).1
    have hle : ‖M (e.symm (Sum.inr j)) (e.symm (Sum.inr j))‖ ^ 2 +
        ‖M (e.symm (Sum.inr j)) b‖ ^ 2 ≤ ∑ c : Fin n, ‖M (e.symm (Sum.inr j)) c‖ ^ 2 := by
      have hp := Finset.sum_pair (f := fun c : Fin n ↦ ‖M (e.symm (Sum.inr j)) c‖ ^ 2) hb.symm
      rw [← hp]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
    rw [hdiag j, norm_one, one_pow] at hle
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))
  have hcol0 : ∀ (j : Fin k) (a : Fin n),
      a ≠ e.symm (Sum.inr j) → M a (e.symm (Sum.inr j)) = 0 := fun j a ha ↦ by
    have hsum := (row_col_norm_sq_le_one hM (e.symm (Sum.inr j))).2
    have hle : ‖M (e.symm (Sum.inr j)) (e.symm (Sum.inr j))‖ ^ 2 +
        ‖M a (e.symm (Sum.inr j))‖ ^ 2 ≤ ∑ c : Fin n, ‖M c (e.symm (Sum.inr j))‖ ^ 2 := by
      have hp := Finset.sum_pair (f := fun c : Fin n ↦ ‖M c (e.symm (Sum.inr j))‖ ^ 2) ha.symm
      rw [← hp]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
    rw [hdiag j, norm_one, one_pow] at hle
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))
  ext a b; rw [canonicalBoundaryEmbed_def, canonicalBoundaryProj_def, submatrix_apply]
  cases ha : e a with
  | inl i =>
    cases hb : e b with
    | inl l =>
      have ha' : e.symm (Sum.inl i) = a := by rw [← ha, e.symm_apply_apply]
      have hb' : e.symm (Sum.inl l) = b := by rw [← hb, e.symm_apply_apply]
      simp [ha', hb', toBlocks₁₁, e]
    | inr j =>
      have hb' : b = e.symm (Sum.inr j) := by rw [← hb, e.symm_apply_apply]
      rw [hb', hcol0 j a fun h ↦ by have := congrArg e h; simp [ha, e] at this]; simp
  | inr j =>
    have ha' : a = e.symm (Sum.inr j) := by rw [← ha, e.symm_apply_apply]
    cases hb : e b with
    | inl l =>
      rw [ha', hrow0 j b fun h ↦ by have := congrArg e h; simp [hb, e] at this]; simp
    | inr j' =>
      have hb' : b = e.symm (Sum.inr j') := by rw [← hb, e.symm_apply_apply]
      by_cases hjj : j = j'
      · subst hjj; rw [ha', hb', hdiag j]; simp
      · rw [ha', hb', hrow0 j _ fun h ↦ hjj (Sum.inr.inj (e.symm.injective h)).symm]
        simp [hjj]

private lemma canonicalBoundaryProj_comp_mem_innSet {m α k : ℕ} (hk : k ≤ α)
    {G : matrixBall m → Matrix (Fin α) (Fin α) ℂ} (hG : G ∈ innSet m α)
    (heq : ∀ z : matrixBall m,
      G z = canonicalBoundaryEmbed α k hk (canonicalBoundaryProj α k hk (G z))) :
    (fun z : matrixBall m ↦ canonicalBoundaryProj α k hk (G z)) ∈ innSet m (α - k) := by
  rw [mem_innSet_iff, isRationalInnerMap_def] at hG ⊢
  obtain ⟨hG_cl, P, Q, hQ, hPQ, hU⟩ := hG
  let e := boundaryBlockEquiv α k hk
  let PR : Fin (α - k) → Fin (α - k) → MvPolynomial (Fin m × Fin m) ℂ :=
    fun a b ↦ P (e.symm (Sum.inl a)) (e.symm (Sum.inl b))
  refine ⟨fun z ↦ (canonicalBoundaryEmbed_mem_closedMatrixBall_iff hk).mp (heq z ▸ hG_cl z),
    PR, Q, hQ, fun z a b ↦ ?_, fun u hu huQ ↦ ?_⟩
  · rw [canonicalBoundaryProj_def, Matrix.toBlocks₁₁, Matrix.of_apply, Matrix.submatrix_apply]
    exact hPQ z _ _
  · let MG : Matrix (Fin m) (Fin m) ℂ → Matrix (Fin α) (Fin α) ℂ :=
      fun w ↦ Matrix.of fun a b ↦ mvEvalMat w (P a b) / mvEvalMat w Q
    let MR : Matrix (Fin m) (Fin m) ℂ → Matrix (Fin (α - k)) (Fin (α - k)) ℂ :=
      fun w ↦ Matrix.of fun a b ↦ mvEvalMat w (PR a b) / mvEvalMat w Q
    have hMG_cont : ContinuousAt MG u := continuousAt_pi.mpr fun a ↦ continuousAt_pi.mpr fun b ↦
      (continuous_mvEvalMat _).continuousAt.div (continuous_mvEvalMat _).continuousAt huQ
    have hMR_cont : ContinuousAt MR u := continuousAt_pi.mpr fun a ↦ continuousAt_pi.mpr fun b ↦
      (continuous_mvEvalMat _).continuousAt.div (continuous_mvEvalMat _).continuousAt huQ
    have hrad : Tendsto (fun r : ℝ ↦ (r : ℂ) • u) (𝓝[<] (1 : ℝ)) (𝓝 u) := by
      have h : Tendsto (fun r : ℝ ↦ (r : ℂ) • u) (𝓝[<] (1 : ℝ)) (𝓝 (((1 : ℝ) : ℂ) • u)) :=
        ((Complex.continuous_ofReal.smul (continuous_const (y := u))).tendsto (1 : ℝ)).mono_left
          nhdsWithin_le_nhds
      simpa using h
    have hev : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), MG ((r : ℂ) • u) =
        canonicalBoundaryEmbed α k hk (MR ((r : ℂ) • u)) := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      have hru : (r : ℂ) • u ∈ matrixBall m := by
        rw [mem_matrixBall_iff, norm_smul, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
        have hu1 := mem_closedMatrixBall_iff.mp (unitaryGroup_subset_closedMatrixBall m hu)
        nlinarith [hr.1, hr.2, norm_nonneg u]
      have hG_eq : MG ((r : ℂ) • u) = G ⟨(r : ℂ) • u, hru⟩ :=
        Matrix.ext fun a b ↦ (hPQ ⟨(r : ℂ) • u, hru⟩ a b).symm
      have hR_eq : MR ((r : ℂ) • u) = canonicalBoundaryProj α k hk (G ⟨(r : ℂ) • u, hru⟩) :=
        Matrix.ext fun a b ↦ by
          rw [canonicalBoundaryProj_def, Matrix.toBlocks₁₁, Matrix.of_apply, Matrix.submatrix_apply]
          exact (hPQ ⟨(r : ℂ) • u, hru⟩ _ _).symm
      rw [hG_eq, hR_eq, ← heq ⟨(r : ℂ) • u, hru⟩]
    have hlim1 : Tendsto (fun r : ℝ ↦ MG ((r : ℂ) • u)) (𝓝[<] (1 : ℝ)) (𝓝 (MG u)) :=
      hMG_cont.tendsto.comp hrad
    have hlim2 : Tendsto (fun r : ℝ ↦ canonicalBoundaryEmbed α k hk (MR ((r : ℂ) • u)))
        (𝓝[<] (1 : ℝ)) (𝓝 (canonicalBoundaryEmbed α k hk (MR u))) :=
      ((differentiable_canonicalBoundaryEmbed α k hk _).continuousAt.comp hMR_cont).tendsto.comp
        hrad
    have hMu : MG u = canonicalBoundaryEmbed α k hk (MR u) :=
      tendsto_nhds_unique (hlim1.congr' hev) hlim2
    exact (canonicalBoundaryEmbed_mem_unitaryGroup_iff hk).mp (hMu ▸ hU u hu huQ)

/-- **Proposition 1.8(a)** (Subsect. 1.6): if $F \in \mathrm{Inn}(m, \alpha) \setminus
\mathrm{Inn}_\circ(m, \alpha)$, then $F(\mathrm{B}_m)$ is contained in a unique boundary
component `boundaryComponent α W` (with $W$ isotropic of positive dimension), and in any
$\mathrm{U}(\alpha, \alpha)$ boundary chart identifying it with $\mathrm{B}_{\alpha - \dim W}$,
the projected map $R$ satisfies $\mathrm{linFrac}\,g\,(F(z)) = \mathrm{diag}(R(z), 1_k)$ and
$R \in \mathrm{Inn}_\circ(m, \alpha - \dim W)$. -/
theorem prop_1_8_a {m α : ℕ} {F : matrixBall m → Matrix (Fin α) (Fin α) ℂ}
    (hF : F ∈ innSet m α) (hnot : F ∉ innCircSet m α) :
    ∃! W : Submodule ℂ (Fin α ⊕ Fin α → ℂ),
      IsIsotropicSubspace α W ∧ 0 < Module.finrank ℂ W ∧
      (∀ z : matrixBall m, F z ∈ boundaryComponent α W) ∧
      (∀ g ∈ pseudoUnitarySet α, (hk : Module.finrank ℂ W ≤ α) →
        linFrac g '' boundaryComponent α W =
          canonicalBoundaryComponent α (Module.finrank ℂ W) hk →
        let R : matrixBall m → Matrix (Fin (α - Module.finrank ℂ W))
            (Fin (α - Module.finrank ℂ W)) ℂ :=
          fun z ↦ canonicalBoundaryProj α (Module.finrank ℂ W) hk (linFrac g (F z))
        (∀ z : matrixBall m, linFrac g (F z) =
          canonicalBoundaryEmbed α (Module.finrank ℂ W) hk (R z)) ∧
        R ∈ innCircSet m (α - Module.finrank ℂ W)) := by
  have hF_cl : ∀ z : matrixBall m, F z ∈ closedMatrixBall α :=
    ((isRationalInnerMap_def F).mp ((mem_innSet_iff).mp hF)).1
  let z₀ : matrixBall m := ⟨0, zero_mem_matrixBall m⟩
  have hF_bd : F z₀ ∈ matrixBallBoundary α := by
    have hle := mem_closedMatrixBall_iff.mp (hF_cl z₀)
    have hnot_lt : ¬ ‖F z₀‖ < 1 := fun hlt ↦
      hnot ((mem_innCircSet_iff_exists_mem_matrixBall hF).mpr ⟨z₀, mem_matrixBall_iff.mpr hlt⟩)
    exact mem_matrixBallBoundary_iff.mpr (le_antisymm hle (le_of_not_gt hnot_lt))
  set W : Submodule ℂ (Fin α ⊕ Fin α → ℂ) := isoKernel α (rowGraphSubspace (F z₀))
  have hW_iso : IsIsotropicSubspace α W := isIsotropicSubspace_isoKernel α _
  set k : ℕ := Module.finrank ℂ W
  have hk : k ≤ α := finrank_le_of_isIsotropicSubspace hW_iso
  have hk_pos : 0 < k := by
    rw [matrixBallBoundary_eq_biUnion_boundaryOrbit] at hF_bd
    simp only [mem_iUnion, Finset.mem_Icc, mem_boundaryOrbit_iff] at hF_bd
    obtain ⟨k', ⟨hk'1, _⟩, _, hdim⟩ := hF_bd
    have hkeq : k = k' := hdim
    omega
  obtain ⟨U₁, _, U₂, _, hg₀, -, -, hiff₀⟩ :=
    exists_unitary_fromBlocks_reduce_boundaryComponent hW_iso
  set g₀ := Matrix.fromBlocks U₁ 0 0 U₂
  let G : matrixBall m → Matrix (Fin α) (Fin α) ℂ := fun z ↦ linFrac g₀ (F z)
  have hG : G ∈ innSet m α := linFrac_comp_mem_innSet hg₀ hF
  have hG_cl : ∀ z : matrixBall m, G z ∈ closedMatrixBall α :=
    ((isRationalInnerMap_def G).mp ((mem_innSet_iff).mp hG)).1
  obtain ⟨u₀, hu₀, hGz₀⟩ := (hiff₀ (F z₀)).mp ((mem_boundaryComponent_iff).mpr ⟨hF_cl z₀, rfl⟩)
  let e := boundaryBlockEquiv α k hk
  have hdiag : ∀ (z : matrixBall m) (j : Fin k),
      G z (e.symm (Sum.inr j)) (e.symm (Sum.inr j)) = 1 := by
    obtain ⟨_, PG, QG, hQG, hPQG, _⟩ := (isRationalInnerMap_def G).mp ((mem_innSet_iff).mp hG)
    intro z j
    let r := e.symm (Sum.inr j)
    let f : Matrix (Fin m) (Fin m) ℂ → ℂ := fun w ↦ mvEvalMat w (PG r r) / mvEvalMat w QG
    have hf_diff : DifferentiableOn ℂ f (matrixBall m) := fun w hw ↦ by
      have h : DifferentiableAt ℂ (fun z ↦ mvEvalMat z (PG r r) * (mvEvalMat z QG)⁻¹) w :=
        (differentiable_mvEvalMat (PG r r) w).fun_mul
          ((differentiable_mvEvalMat QG w).inv (hQG ⟨w, hw⟩))
      simpa only [f, div_eq_mul_inv] using h.differentiableWithinAt
    have hf_z₀ : f z₀.1 = 1 := by
      have h1 : f z₀.1 = G z₀ r r := (hPQG z₀ r r).symm
      rw [h1, show G z₀ = linFrac g₀ (F z₀) from rfl, hGz₀, canonicalBoundaryEmbed_def,
        submatrix_apply]
      change (Matrix.fromBlocks u₀ 0 0 (1 : Matrix (Fin k) (Fin k) ℂ))
        (e (e.symm (Sum.inr j))) (e (e.symm (Sum.inr j))) = 1
      simp
    have hf_max : IsMaxOn (norm ∘ f) (matrixBall m) z₀.1 := fun w hw ↦ by
      change ‖f w‖ ≤ ‖f z₀.1‖
      rw [hf_z₀, norm_one, show f w = G ⟨w, hw⟩ r r from (hPQG ⟨w, hw⟩ r r).symm]
      have hsq : ‖G ⟨w, hw⟩ r r‖ ^ 2 ≤ 1 :=
        (Finset.single_le_sum (f := fun b ↦ ‖G ⟨w, hw⟩ r b‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ r)).trans
          (row_col_norm_sq_le_one (hG_cl ⟨w, hw⟩) r).1
      nlinarith [norm_nonneg (G ⟨w, hw⟩ r r)]
    have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
      (isConnected_matrixBall m).isPreconnected (isOpen_matrixBall m) hf_diff z₀.2 hf_max z.2
    rw [hPQG z r r]
    simpa [f, hf_z₀] using hconst
  have hG_blk : ∀ z : matrixBall m,
      G z = canonicalBoundaryEmbed α k hk (canonicalBoundaryProj α k hk (G z)) :=
    fun z ↦ eq_canonicalBoundaryEmbed_of_diag_eq_one hk (hG_cl z) (hdiag z)
  have hR_inn : (fun z : matrixBall m ↦ canonicalBoundaryProj α k hk (G z)) ∈ innSet m (α - k) :=
    canonicalBoundaryProj_comp_mem_innSet hk hG hG_blk
  have hR_circ : (fun z : matrixBall m ↦ canonicalBoundaryProj α k hk (G z)) ∈
      innCircSet m (α - k) := (mem_innCircSet_iff_exists_mem_matrixBall hR_inn).mpr ⟨z₀, by
    change canonicalBoundaryProj α k hk (linFrac g₀ (F z₀)) ∈ matrixBall (α - k)
    rw [hGz₀, canonicalBoundaryProj_canonicalBoundaryEmbed]; exact hu₀⟩
  have hF_mem : ∀ z : matrixBall m, F z ∈ boundaryComponent α W := fun z ↦
    (hiff₀ (F z)).mpr ⟨canonicalBoundaryProj α k hk (G z),
      ((mem_innCircSet_iff).mp hR_circ).2 z, hG_blk z⟩
  refine ⟨W, ⟨hW_iso, hk_pos, hF_mem, fun g hg hk' hred ↦ ?_⟩, fun W' hW' ↦ ?_⟩
  · let G' : matrixBall m → Matrix (Fin α) (Fin α) ℂ := fun z ↦ linFrac g (F z)
    have hG' : G' ∈ innSet m α := linFrac_comp_mem_innSet hg hF
    have hG'_mem : ∀ z : matrixBall m, G' z ∈ canonicalBoundaryComponent α k hk' := fun z ↦
      hred ▸ ⟨F z, hF_mem z, rfl⟩
    have hG'_blk : ∀ z : matrixBall m,
        G' z = canonicalBoundaryEmbed α k hk' (canonicalBoundaryProj α k hk' (G' z)) := fun z ↦ by
      have hmem := hG'_mem z; rw [canonicalBoundaryComponent_def] at hmem
      obtain ⟨u, _, hu⟩ := hmem; rw [← hu, canonicalBoundaryProj_canonicalBoundaryEmbed]
    refine ⟨hG'_blk, (mem_innCircSet_iff).mpr
      ⟨canonicalBoundaryProj_comp_mem_innSet hk' hG' hG'_blk, fun z ↦ ?_⟩⟩
    have hmem := hG'_mem z; rw [canonicalBoundaryComponent_def] at hmem
    obtain ⟨u, hu_ball, hu⟩ := hmem
    change canonicalBoundaryProj α k hk' (G' z) ∈ matrixBall (α - k)
    rw [← hu, canonicalBoundaryProj_canonicalBoundaryEmbed]; exact hu_ball
  · exact ((mem_boundaryComponent_iff).mp (hW'.2.2.1 z₀)).2.symm

/-- Direct canonical-reduction corollary of `prop_1_8_a`: any map in
`innSet m α \ innCircSet m α` reduces via some `g ∈ pseudoUnitarySet α` to
`canonicalBoundaryEmbed α k hk ∘ R` with `R ∈ innCircSet m (α - k)`. -/
theorem exists_reduce_prop_1_8_a {m α : ℕ} {F : matrixBall m → Matrix (Fin α) (Fin α) ℂ}
    (hF : F ∈ innSet m α) (hnot : F ∉ innCircSet m α) :
    ∃ (k : ℕ) (hk : k ≤ α) (g : Matrix (Fin α ⊕ Fin α) (Fin α ⊕ Fin α) ℂ),
      g ∈ pseudoUnitarySet α ∧
      ∃ (R : matrixBall m → Matrix (Fin (α - k)) (Fin (α - k)) ℂ),
        R ∈ innCircSet m (α - k) ∧
        ∀ z : matrixBall m, linFrac g (F z) = canonicalBoundaryEmbed α k hk (R z) := by
  obtain ⟨W, ⟨hW_iso, _, _, hred_all⟩, _⟩ := prop_1_8_a hF hnot
  obtain ⟨U₁, _, U₂, _, hg, _, hred, _⟩ := exists_unitary_fromBlocks_reduce_boundaryComponent hW_iso
  set k := Module.finrank ℂ W
  have hk : k ≤ α := finrank_le_of_isIsotropicSubspace hW_iso
  obtain ⟨hEq, hR_circ⟩ := hred_all (Matrix.fromBlocks U₁ 0 0 U₂) hg hk hred
  exact ⟨k, hk, Matrix.fromBlocks U₁ 0 0 U₂, hg,
    fun z ↦ canonicalBoundaryProj α k hk (linFrac (Matrix.fromBlocks U₁ 0 0 U₂) (F z)),
    hR_circ, hEq⟩

end Proposition18a

/-! ### 2. Counterexample to literal Proposition 1.8(b) -/
section Proposition18bCounterexample

/-- Rational inner counterexample $F(z) = \det(z)(z_{11} - \det(z))/(1 - z_{22}) \in
\mathrm{Inn}(2, 1)$ to the literal statement of Proposition 1.8(b). -/
noncomputable def prop18bCounterexample (z : matrixBall 2) : Matrix (Fin 1) (Fin 1) ℂ :=
  Matrix.of fun _ _ ↦ z.1.det * (z.1 0 0 - z.1.det) / (1 - z.1 1 1)

/-- Definitional unfolding of `prop18bCounterexample`. -/
lemma prop18bCounterexample_def (z : matrixBall 2) :
    prop18bCounterexample z = Matrix.of fun _ _ ↦ z.1.det * (z.1 0 0 - z.1.det) / (1 - z.1 1 1) :=
  by rfl

/-- Matrix-entry evaluation of `prop18bCounterexample`. -/
@[simp, grind =] lemma prop18bCounterexample_apply (z : matrixBall 2) (i j : Fin 1) :
    prop18bCounterexample z i j = z.1.det * (z.1 0 0 - z.1.det) / (1 - z.1 1 1) := by rfl

private lemma l2_opNorm_fin_one (M : Matrix (Fin 1) (Fin 1) ℂ) : ‖M‖ = ‖M 0 0‖ := by
  have hdiag : M = Matrix.diagonal (fun _ : Fin 1 ↦ M 0 0) := by
    ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simp
  rw [hdiag, l2_opNorm_diagonal]
  exact le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun _ ↦ le_rfl)
    (norm_le_pi_norm (fun _ : Fin 1 ↦ M 0 0) 0)

private lemma mem_unitaryGroup_fin_one_iff (M : Matrix (Fin 1) (Fin 1) ℂ) :
    M ∈ Matrix.unitaryGroup (Fin 1) ℂ ↔ ‖M 0 0‖ = 1 := by
  rw [Unitary.mem_iff, star_eq_conjTranspose]
  have hsq : Mᴴ * M = 1 ↔ ‖M 0 0‖ = 1 := by
    constructor
    · intro h
      have h0 := congrFun (congrFun h 0) 0
      simp only [Matrix.mul_apply, conjTranspose_apply, RCLike.star_def, Matrix.one_apply_eq,
        Fin.sum_univ_one] at h0
      have hre := congrArg Complex.re h0
      rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re, Complex.one_re] at hre
      nlinarith [norm_nonneg (M 0 0)]
    · intro h
      ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]
      simp only [Matrix.mul_apply, conjTranspose_apply, RCLike.star_def, Matrix.one_apply_eq,
        Fin.sum_univ_one, Complex.conj_mul', ← Complex.ofReal_pow, h, one_pow, Complex.ofReal_one]
  exact ⟨fun h ↦ hsq.mp h.1, fun h ↦ ⟨hsq.mpr h, mul_eq_one_comm.mp (hsq.mpr h)⟩⟩

private lemma norm_det_le_one_of_mem_closedMatrixBall_two {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : M ∈ closedMatrixBall 2) : ‖M.det‖ ≤ 1 := by
  have hr0 := (row_col_norm_sq_le_one hM 0).1
  have hr1 := (row_col_norm_sq_le_one hM 1).1
  rw [Fin.sum_univ_two] at hr0 hr1
  have htri : ‖M.det‖ ≤ ‖M 0 0‖ * ‖M 1 1‖ + ‖M 0 1‖ * ‖M 1 0‖ := by
    rw [Matrix.det_fin_two]
    calc ‖M 0 0 * M 1 1 - M 0 1 * M 1 0‖
        ≤ ‖M 0 0 * M 1 1‖ + ‖M 0 1 * M 1 0‖ := norm_sub_le _ _
      _ = ‖M 0 0‖ * ‖M 1 1‖ + ‖M 0 1‖ * ‖M 1 0‖ := by rw [norm_mul, norm_mul]
  have hcs : (‖M 0 0‖ * ‖M 1 1‖ + ‖M 0 1‖ * ‖M 1 0‖) ^ 2 ≤
      (‖M 0 0‖ ^ 2 + ‖M 0 1‖ ^ 2) * (‖M 1 0‖ ^ 2 + ‖M 1 1‖ ^ 2) := by
    nlinarith [sq_nonneg (‖M 0 0‖ * ‖M 1 0‖ - ‖M 0 1‖ * ‖M 1 1‖)]
  have hprod : (‖M 0 0‖ ^ 2 + ‖M 0 1‖ ^ 2) * (‖M 1 0‖ ^ 2 + ‖M 1 1‖ ^ 2) ≤ 1 := by
    nlinarith [sq_nonneg ‖M 0 0‖, sq_nonneg ‖M 0 1‖, sq_nonneg ‖M 1 0‖, sq_nonneg ‖M 1 1‖]
  nlinarith [norm_nonneg M.det, norm_nonneg (M 0 0), norm_nonneg (M 0 1),
    norm_nonneg (M 1 0), norm_nonneg (M 1 1)]

private lemma norm_det_eq_one_of_mem_unitaryGroup {n : ℕ} {u : Matrix (Fin n) (Fin n) ℂ}
    (hu : u ∈ Matrix.unitaryGroup (Fin n) ℂ) : ‖u.det‖ = 1 := by
  have h1 : uᴴ * u = 1 := by
    have h := (Unitary.mem_iff.mp hu).1; rwa [star_eq_conjTranspose] at h
  have hdet := congrArg Matrix.det h1
  rw [det_mul, det_conjTranspose, det_one, RCLike.star_def, Complex.conj_mul',
    ← Complex.ofReal_pow] at hdet
  have hre := congrArg Complex.re hdet
  simp only [Complex.ofReal_re, Complex.one_re] at hre
  nlinarith [norm_nonneg u.det]

private def prop18bZeta : Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) ℂ :=
  Matrix.fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℂ)
    (Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then (1 : ℂ) else 0)
    (Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ if i = 0 then (1 : ℂ) else 0)
    (Matrix.of fun (i j : Fin 2) ↦ if i = 1 ∧ j = 1 then (1 : ℂ) else 0)

private lemma prop18bZeta_mem_unitaryGroup :
    prop18bZeta ∈ Matrix.unitaryGroup (Fin 1 ⊕ Fin 2) ℂ := by
  have hmul : prop18bZetaᴴ * prop18bZeta = 1 := by
    rw [prop18bZeta, fromBlocks_conjTranspose, fromBlocks_multiply, ← fromBlocks_one]
    congr 1
    · ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]
      simp [Matrix.mul_apply]
    · ext i j; fin_cases j <;> simp [Matrix.mul_apply]
    · ext i j; fin_cases i <;> simp [Matrix.mul_apply]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  exact Unitary.mem_iff.mpr ⟨star_eq_conjTranspose prop18bZeta ▸ hmul,
    star_eq_conjTranspose prop18bZeta ▸ mul_eq_one_comm.mp hmul⟩

private lemma det_one_sub_prop18bZeta_toBlocks₂₂_mul (w : Matrix (Fin 2) (Fin 2) ℂ) :
    (1 - prop18bZeta.toBlocks₂₂ * w).det = 1 - w 1 1 := by
  rw [Matrix.det_fin_two]
  simp [prop18bZeta, Matrix.mul_apply]

private lemma kreinShmulyan_prop18bZeta_apply (w : Matrix (Fin 2) (Fin 2) ℂ)
    (hw : 1 - w 1 1 ≠ 0) :
    kreinShmulyan prop18bZeta w 0 0 = (w 0 0 - w.det) / (1 - w 1 1) := by
  have hinv : (1 - prop18bZeta.toBlocks₂₂ * w)⁻¹ =
      !![(1 : ℂ), 0; w 1 0 / (1 - w 1 1), 1 / (1 - w 1 1)] := by
    refine inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [prop18bZeta, Matrix.mul_apply, Fin.sum_univ_two]
    · field_simp [hw]; ring
    · field_simp [hw]
  rw [kreinShmulyan_def, hinv, Matrix.det_fin_two]
  simp only [prop18bZeta, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
    zero_add, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two, Fin.isValue, ↓reduceIte,
    one_ne_zero, mul_zero, add_zero, zero_mul, one_mul,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  field_simp [hw]; ring

private lemma one_sub_entry11_ne_zero {z : Matrix (Fin 2) (Fin 2) ℂ} (hz : z ∈ matrixBall 2) :
    1 - z 1 1 ≠ 0 := by
  have hsq : ‖z 1 1‖ < 1 := by
    have hlt := mem_matrixBall_iff.mp hz
    have hle : ‖z 1 1‖ ≤ ‖z‖ := by
      let e1 : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 (Pi.single (1 : Fin 2) (1 : ℂ))
      have hx : ‖(EuclideanSpace.equiv (Fin 2) ℂ).symm (z *ᵥ e1)‖ ≤ ‖z‖ * ‖e1‖ :=
        z.l2_opNorm_mulVec e1
      have h1 : ‖e1‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e1]
      have h2 : ‖z 1 1‖ ^ 2 ≤ ‖(EuclideanSpace.equiv (Fin 2) ℂ).symm (z *ᵥ e1)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        change ‖z 1 1‖ ^ 2 ≤ ‖(z *ᵥ Pi.single (1 : Fin 2) (1 : ℂ)) 0‖ ^ 2 +
          ‖(z *ᵥ Pi.single (1 : Fin 2) (1 : ℂ)) 1‖ ^ 2
        have h11 : (z *ᵥ Pi.single (1 : Fin 2) (1 : ℂ)) 1 = z 1 1 := by
          simp [mulVec, dotProduct]
        rw [h11]; linarith [sq_nonneg ‖(z *ᵥ Pi.single (1 : Fin 2) (1 : ℂ)) 0‖]
      rw [h1, mul_one] at hx
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        (h2.trans (pow_le_pow_left₀ (norm_nonneg _) hx 2))
    exact hle.trans_lt hlt
  intro h; have h1 : z 1 1 = 1 := sub_eq_zero.mp h |>.symm
  rw [h1, norm_one] at hsq; exact lt_irrefl _ hsq

private lemma norm_factor_prop18bCounterexample_le_one (z : matrixBall 2) :
    ‖(z.1 0 0 - z.1.det) / (1 - z.1 1 1)‖ ≤ 1 := by
  rw [← kreinShmulyan_prop18bZeta_apply z.1 (one_sub_entry11_ne_zero z.2), ← l2_opNorm_fin_one]
  exact (kreinShmulyan_ball_mem_closedBall prop18bZeta_mem_unitaryGroup z.1
    (mem_matrixBall_iff.mp z.2)).2

/-- `prop18bCounterexample` is a rational inner map in `innSet 2 1`. -/
theorem prop18bCounterexample_mem_innSet : prop18bCounterexample ∈ innSet 2 1 := by
  rw [mem_innSet_iff, isRationalInnerMap_def]
  let X00 : MvPolynomial (Fin 2 × Fin 2) ℂ := MvPolynomial.X (0, 0)
  let X01 : MvPolynomial (Fin 2 × Fin 2) ℂ := MvPolynomial.X (0, 1)
  let X10 : MvPolynomial (Fin 2 × Fin 2) ℂ := MvPolynomial.X (1, 0)
  let X11 : MvPolynomial (Fin 2 × Fin 2) ℂ := MvPolynomial.X (1, 1)
  let Dp : MvPolynomial (Fin 2 × Fin 2) ℂ := X00 * X11 - X01 * X10
  let P : Fin 1 → Fin 1 → MvPolynomial (Fin 2 × Fin 2) ℂ := fun _ _ ↦ Dp * (X00 - Dp)
  let Q : MvPolynomial (Fin 2 × Fin 2) ℂ := 1 - X11
  have hDp : ∀ w : Matrix (Fin 2) (Fin 2) ℂ, mvEvalMat w Dp = w.det := fun w ↦ by
    simp [Dp, X00, X01, X10, X11, Matrix.det_fin_two]
  have hQ_eval : ∀ w : Matrix (Fin 2) (Fin 2) ℂ, mvEvalMat w Q = 1 - w 1 1 := fun w ↦ by
    simp [Q, X11]
  have hP_eval : ∀ (w : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 1),
      mvEvalMat w (P i j) = w.det * (w 0 0 - w.det) := fun w _ _ ↦ by
    simp [P, X00, hDp]
  refine ⟨fun z ↦ ?_, P, Q, fun z ↦ by rw [hQ_eval]; exact one_sub_entry11_ne_zero z.2,
    fun z i j ↦ by simp [hP_eval, hQ_eval], fun u hu huQ ↦ ?_⟩
  · rw [mem_closedMatrixBall_iff, l2_opNorm_fin_one, prop18bCounterexample_apply, mul_div_assoc,
      norm_mul]
    have h1 := norm_det_le_one_of_mem_closedMatrixBall_two
      (matrixBall_subset_closedMatrixBall 2 z.2)
    have h2 := norm_factor_prop18bCounterexample_le_one z
    exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans h2
  · rw [hQ_eval] at huQ
    rw [mem_unitaryGroup_fin_one_iff, Matrix.of_apply, hP_eval u 0 0, hQ_eval, mul_div_assoc,
      norm_mul, norm_det_eq_one_of_mem_unitaryGroup hu, one_mul,
      ← kreinShmulyan_prop18bZeta_apply u huQ]
    have hks : kreinShmulyan prop18bZeta u ∈ Matrix.unitaryGroup (Fin 1) ℂ :=
      kreinShmulyan_mem_unitaryGroup prop18bZeta_mem_unitaryGroup hu
        (by rwa [det_one_sub_prop18bZeta_toBlocks₂₂_mul])
    exact (mem_unitaryGroup_fin_one_iff _).mp hks

private lemma canonicalBoundaryEmbed_two_one (c : ℂ) :
    canonicalBoundaryEmbed 2 1 (by omega) (Matrix.of fun (_ _ : Fin 1) ↦ c) = !![c, 0; 0, 1] := by
  have he0 : boundaryBlockEquiv 2 1 (by omega) 0 = Sum.inl 0 := by
    rw [boundaryBlockEquiv_def]; decide
  have he1 : boundaryBlockEquiv 2 1 (by omega) 1 = Sum.inr 0 := by
    rw [boundaryBlockEquiv_def]; decide
  ext i j; rw [canonicalBoundaryEmbed_def, submatrix_apply]
  fin_cases i <;> fin_cases j <;> simp [he0, he1]

private lemma prop18b_seq2_mem_matrixBall (n : ℕ) :
    let ε : ℝ := 1 / ((n : ℝ) + 10)
    !![(1 / 2 : ℂ), (ε : ℂ); (ε : ℂ), 1 - 3 * (ε : ℂ) ^ 2] ∈ matrixBall 2 := by
  intro ε
  set B : Matrix (Fin 2) (Fin 2) ℂ := !![(1 / 2 : ℂ), (ε : ℂ); (ε : ℂ), 1 - 3 * (ε : ℂ) ^ 2]
  have hε_pos : 0 < ε := by positivity
  have hε_le : ε ≤ 1 / 10 := by
    dsimp only [ε]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  rw [mem_matrixBall_iff_posDef_one_sub_mul_conjTranspose_self, posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_one.sub (isHermitian_mul_conjTranspose_self B), fun v hv ↦ ?_⟩
  let a : ℝ := 3 / 4 - ε ^ 2
  let b : ℝ := -(3 / 2 * ε - 3 * ε ^ 3)
  let d : ℝ := 5 * ε ^ 2 - 9 * ε ^ 4
  have hB_herm : Bᴴ = B := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, conjTranspose_apply]
  have hM : 1 - B * Bᴴ = !![(a : ℂ), (b : ℂ); (b : ℂ), (d : ℂ)] := by
    rw [hB_herm]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [B, a, b, d] <;> ring
  have hdot : star v ⬝ᵥ (1 - B * Bᴴ) *ᵥ v =
      ((a * ‖v 0‖ ^ 2 + 2 * b * (conj (v 0) * v 1).re + d * ‖v 1‖ ^ 2 : ℝ) : ℂ) := by
    rw [hM, dotProduct, Fin.sum_univ_two]
    simp only [mulVec, dotProduct, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    have h0 : conj (v 0) * v 0 = ((‖v 0‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.conj_mul', Complex.ofReal_pow]
    have h1 : conj (v 1) * v 1 = ((‖v 1‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.conj_mul', Complex.ofReal_pow]
    have hcross : conj (v 0) * v 1 + conj (v 1) * v 0 =
        ((2 * (conj (v 0) * v 1).re : ℝ) : ℂ) := by
      have hc : conj (v 1) * v 0 = conj (conj (v 0) * v 1) := by simp [mul_comm]
      rw [hc, Complex.add_conj]
    have hrearr : conj (v 0) * (a * v 0 + b * v 1) + conj (v 1) * (b * v 0 + d * v 1) =
        a * (conj (v 0) * v 0) + b * (conj (v 0) * v 1 + conj (v 1) * v 0) +
          d * (conj (v 1) * v 1) := by ring
    rw [hrearr, h0, h1, hcross]; push_cast; ring
  rw [hdot, Complex.zero_lt_real]
  have hre_bound : -((‖v 0‖ * ‖v 1‖)) ≤ (conj (v 0) * v 1).re ∧
      (conj (v 0) * v 1).re ≤ ‖v 0‖ * ‖v 1‖ := by
    have h := Complex.abs_re_le_norm (conj (v 0) * v 1)
    rw [norm_mul, RCLike.norm_conj] at h
    exact abs_le.mp h
  have ha_pos : 0 < a := by dsimp only [a]; nlinarith
  have hdisc : 0 < a * d - b ^ 2 := by
    have hident : a * d - b ^ 2 = ε ^ 2 / 4 * (6 - 11 * ε ^ 2) := by dsimp only [a, b, d]; ring
    have h1 : 0 < ε ^ 2 / 4 := by positivity
    have h2 : 0 < 6 - 11 * ε ^ 2 := by nlinarith
    rw [hident]; exact mul_pos h1 h2
  have hquad_ge : a * ‖v 0‖ ^ 2 + 2 * b * (conj (v 0) * v 1).re + d * ‖v 1‖ ^ 2 ≥
      a * ‖v 0‖ ^ 2 - 2 * |b| * (‖v 0‖ * ‖v 1‖) + d * ‖v 1‖ ^ 2 := by
    rcases le_or_gt 0 b with hb | hb
    · rw [abs_of_nonneg hb]; nlinarith [hre_bound.1]
    · rw [abs_of_neg hb]; nlinarith [hre_bound.2]
  have hnz : ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 > 0 := by
    by_contra h0
    have h0' : ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 = 0 :=
      le_antisymm (not_lt.mp h0) (add_nonneg (sq_nonneg _) (sq_nonneg _))
    have hv0 : v 0 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖v 1‖]))
    have hv1 : v 1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖v 0‖]))
    exact hv (funext fun i ↦ by fin_cases i <;> assumption)
  have hmul_pos : 0 < a * (a * ‖v 0‖ ^ 2 - 2 * |b| * (‖v 0‖ * ‖v 1‖) + d * ‖v 1‖ ^ 2) := by
    have hsq : a * (a * ‖v 0‖ ^ 2 - 2 * |b| * (‖v 0‖ * ‖v 1‖) + d * ‖v 1‖ ^ 2) =
        (a * ‖v 0‖ - |b| * ‖v 1‖) ^ 2 + (a * d - b ^ 2) * ‖v 1‖ ^ 2 := by
      have hb2 : |b| ^ 2 = b ^ 2 := sq_abs b
      nlinarith
    rw [hsq]
    by_cases hv1 : ‖v 1‖ = 0
    · have hv0 : 0 < ‖v 0‖ := by
        rcases eq_or_lt_of_le (norm_nonneg (v 0)) with h | h
        · exfalso; rw [← h, hv1] at hnz; norm_num at hnz
        · exact h
      rw [hv1]; nlinarith [mul_pos ha_pos hv0]
    · have hv1_pos : 0 < ‖v 1‖ ^ 2 := sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv1))
      nlinarith [sq_nonneg (a * ‖v 0‖ - |b| * ‖v 1‖), mul_pos hdisc hv1_pos]
  nlinarith

/-- **Counterexample to literal Proposition 1.8(b)** (`main.tex:670-671`):
`prop18bCounterexample ∈ innSet 2 1` is continuous at `S₀ = diag(0, 1)` in the boundary component
`C = canonicalBoundaryComponent 2 1`, yet admits no limit at `S₁ = diag(1/2, 1) ∈ C`. -/
theorem prop_1_8_b_counterexample :
    let C := canonicalBoundaryComponent 2 1 (by omega)
    let S₀ := canonicalBoundaryRep 2 1 (by omega)
    let S₁ := canonicalBoundaryEmbed 2 1 (by omega) (Matrix.of fun _ _ ↦ (1 / 2 : ℂ))
    prop18bCounterexample ∈ innSet 2 1 ∧
      S₀ ∈ C ∧ Tendsto prop18bCounterexample (comap Subtype.val (𝓝 S₀)) (𝓝 0) ∧
      S₁ ∈ C ∧ ¬ ∃ L, Tendsto prop18bCounterexample (comap Subtype.val (𝓝 S₁)) (𝓝 L) := by
  intro C S₀ S₁
  have hS₀_mem : S₀ ∈ C := by
    dsimp only [C, S₀]; rw [canonicalBoundaryComponent_def, canonicalBoundaryRep_def]
    exact ⟨0, zero_mem_matrixBall _, rfl⟩
  have hS₁_mem : S₁ ∈ C := by
    dsimp only [C, S₁]; rw [canonicalBoundaryComponent_def]
    refine ⟨Matrix.of fun _ _ ↦ (1 / 2 : ℂ), ?_, rfl⟩
    rw [mem_matrixBall_iff, l2_opNorm_fin_one, Matrix.of_apply]; norm_num
  have hS₀_eq : S₀ = !![(0 : ℂ), 0; 0, 1] := by
    rw [show S₀ = canonicalBoundaryEmbed 2 1 (by omega) (Matrix.of fun _ _ ↦ (0 : ℂ)) by
      dsimp only [S₀]; rw [canonicalBoundaryRep_def]; rfl]
    exact canonicalBoundaryEmbed_two_one 0
  have hS₁_eq : S₁ = !![(1 / 2 : ℂ), 0; 0, 1] := canonicalBoundaryEmbed_two_one (1 / 2 : ℂ)
  have hlim0 : Tendsto prop18bCounterexample (comap Subtype.val (𝓝 S₀)) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hdet0 : Tendsto (fun z : matrixBall 2 ↦ ‖z.1.det‖) (comap Subtype.val (𝓝 S₀)) (𝓝 0) := by
      have hc : Continuous (fun w : Matrix (Fin 2) (Fin 2) ℂ ↦ ‖w.det‖) :=
        continuous_norm.comp (Continuous.matrix_det continuous_id)
      have h0 : ‖S₀.det‖ = 0 := by rw [hS₀_eq, Matrix.det_fin_two]; simp
      exact (h0 ▸ hc.tendsto S₀).comp tendsto_comap
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun z ↦ ?_) hdet0
    rw [l2_opNorm_fin_one, prop18bCounterexample_apply, mul_div_assoc, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_factor_prop18bCounterexample_le_one z)
  have hnolim1 : ¬ ∃ L, Tendsto prop18bCounterexample (comap Subtype.val (𝓝 S₁)) (𝓝 L) := by
    rintro ⟨L, hL⟩
    have hcont00 : Continuous (fun M : Matrix (Fin 1) (Fin 1) ℂ ↦ M 0 0) :=
      (continuous_apply (0 : Fin 1)).comp (continuous_apply (0 : Fin 1))
    let a : ℕ → matrixBall 2 := fun n ↦
      ⟨Matrix.diagonal ![((1 / 2 : ℂ)), 1 - 1 / ((n : ℂ) + 2)], by
        rw [mem_matrixBall_iff, l2_opNorm_diagonal]
        refine (pi_norm_lt_iff zero_lt_one).mpr fun i ↦ ?_
        fin_cases i
        · norm_num
        · change ‖(1 : ℂ) - 1 / ((n : ℂ) + 2)‖ < 1
          have hreal : (1 : ℂ) - 1 / ((n : ℂ) + 2) = (((1 : ℝ) - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) := by
            push_cast; rfl
          rw [hreal, Complex.norm_real, Real.norm_of_nonneg]
          · have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
            linarith
          · rw [sub_nonneg, div_le_one (by positivity)]; linarith⟩
    have ha_tendsto : Tendsto (fun n ↦ (a n).1) atTop (𝓝 S₁) := by
      rw [hS₁_eq]
      refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
      fin_cases i <;> fin_cases j <;> simp [a, Matrix.diagonal]
      have h0 : Tendsto (fun n : ℕ ↦ (1 : ℂ) / ((n : ℂ) + 2)) atTop (𝓝 0) :=
        ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℂ)).comp (tendsto_add_atTop_nat 2)).congr
          fun n ↦ by dsimp; push_cast; rfl
      simpa using (tendsto_const_nhds (x := (1 : ℂ))).sub h0
    have hL_a : Tendsto (fun n ↦ prop18bCounterexample (a n) 0 0) atTop (𝓝 (L 0 0)) :=
      hcont00.continuousAt.tendsto.comp (hL.comp (tendsto_comap_iff.mpr ha_tendsto))
    have hval_a : Tendsto (fun n ↦ prop18bCounterexample (a n) 0 0) atTop (𝓝 (1 / 4 : ℂ)) := by
      have heq : ∀ n : ℕ, prop18bCounterexample (a n) 0 0 =
          (1 / 4 : ℂ) * (1 - 1 / ((n : ℂ) + 2)) := fun n ↦ by
        have hne : (1 : ℂ) / ((n : ℂ) + 2) ≠ 0 := by
          have : (n : ℂ) + 2 ≠ 0 := by exact_mod_cast (by omega : n + 2 ≠ 0)
          exact one_div_ne_zero this
        simp only [prop18bCounterexample_apply, a, Matrix.det_fin_two, Matrix.diagonal,
          Matrix.of_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, mul_zero, sub_zero,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        field_simp [hne]; ring
      simp_rw [heq]
      have h0 : Tendsto (fun n : ℕ ↦ (1 : ℂ) / ((n : ℂ) + 2)) atTop (𝓝 0) :=
        ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℂ)).comp (tendsto_add_atTop_nat 2)).congr
          fun n ↦ by dsimp; push_cast; rfl
      simpa using (tendsto_const_nhds (x := (1 / 4 : ℂ))).mul
        ((tendsto_const_nhds (x := (1 : ℂ))).sub h0)
    have hL1 : L 0 0 = 1 / 4 := tendsto_nhds_unique hL_a hval_a
    let b : ℕ → matrixBall 2 := fun n ↦
      ⟨!![(1 / 2 : ℂ), ((1 / ((n : ℝ) + 10) : ℝ) : ℂ);
          ((1 / ((n : ℝ) + 10) : ℝ) : ℂ), 1 - 3 * ((1 / ((n : ℝ) + 10) : ℝ) : ℂ) ^ 2],
        prop18b_seq2_mem_matrixBall n⟩
    have hε_tendsto : Tendsto (fun n : ℕ ↦ ((1 / ((n : ℝ) + 10) : ℝ) : ℂ)) atTop (𝓝 0) := by
      have h := Complex.continuous_ofReal.continuousAt.tendsto.comp
        ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 10))
      rw [Complex.ofReal_zero] at h
      exact h.congr fun n ↦ by simp only [Function.comp_apply, Nat.cast_add, Nat.cast_ofNat]
    have hb_tendsto : Tendsto (fun n ↦ (b n).1) atTop (𝓝 S₁) := by
      rw [hS₁_eq]
      refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
      fin_cases i <;> fin_cases j
      · change Tendsto (fun _ : ℕ ↦ (1 / 2 : ℂ)) atTop (𝓝 (1 / 2 : ℂ)); exact tendsto_const_nhds
      · change Tendsto (fun n : ℕ ↦ ((1 / ((n : ℝ) + 10) : ℝ) : ℂ)) atTop (𝓝 0); exact hε_tendsto
      · change Tendsto (fun n : ℕ ↦ ((1 / ((n : ℝ) + 10) : ℝ) : ℂ)) atTop (𝓝 0); exact hε_tendsto
      · change Tendsto (fun n : ℕ ↦ (1 : ℂ) - 3 * ((1 / ((n : ℝ) + 10) : ℝ) : ℂ) ^ 2)
          atTop (𝓝 1)
        simpa using (tendsto_const_nhds (x := (1 : ℂ))).sub
          ((tendsto_const_nhds (x := (3 : ℂ))).mul (hε_tendsto.pow 2))
    have hL_b : Tendsto (fun n ↦ prop18bCounterexample (b n) 0 0) atTop (𝓝 (L 0 0)) :=
      hcont00.continuousAt.tendsto.comp (hL.comp (tendsto_comap_iff.mpr hb_tendsto))
    have hval_b : Tendsto (fun n ↦ prop18bCounterexample (b n) 0 0) atTop (𝓝 (5 / 12 : ℂ)) := by
      have heq : ∀ n : ℕ, prop18bCounterexample (b n) 0 0 =
          (5 / 6 : ℂ) * (1 / 2 - 5 / 2 * ((1 / ((n : ℝ) + 10) : ℝ) : ℂ) ^ 2) := fun n ↦ by
        have hne : ((1 / ((n : ℝ) + 10) : ℝ) : ℂ) ≠ 0 := by
          exact_mod_cast (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 10)).ne'
        simp only [prop18bCounterexample_apply, b, Matrix.det_fin_two, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        field_simp [hne]; ring
      simp_rw [heq]
      have hlim := (tendsto_const_nhds (x := (5 / 6 : ℂ))).mul
        ((tendsto_const_nhds (x := (1 / 2 : ℂ))).sub
          ((tendsto_const_nhds (x := (5 / 2 : ℂ))).mul (hε_tendsto.pow 2)))
      convert hlim using 2; norm_num
    have hL2 : L 0 0 = 5 / 12 := tendsto_nhds_unique hL_b hval_b
    rw [hL1] at hL2; norm_num at hL2
  exact ⟨prop18bCounterexample_mem_innSet, hS₀_mem, hlim0, hS₁_mem, hnolim1⟩

end Proposition18bCounterexample

/-! ### 3. Sharp repaired Proposition 1.8(b) -/
section Proposition18bRepaired

/-- If `g ∈ pseudoUnitarySet m` maps an isotropic subspace `W` onto `canonicalIsoSubspace m k hk`,
then `linFrac g` maps `boundaryComponent m W` onto `canonicalBoundaryComponent m k hk`. -/
theorem linFrac_image_boundaryComponent_of_map_eq {m k : ℕ} (hk : k ≤ m)
    {W : Submodule ℂ (Fin m ⊕ Fin m → ℂ)}
    {g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ} (hg : g ∈ pseudoUnitarySet m)
    (hmap : W.map (Matrix.vecMulLinear g) = canonicalIsoSubspace m k hk) :
    linFrac g '' boundaryComponent m W = canonicalBoundaryComponent m k hk := by
  have hg_inj : Function.Injective (Matrix.vecMulLinear g) := fun x y hxy ↦ by
    have hu := (isUnit_iff_isUnit_det g).mp (isUnit_of_mem_pseudoUnitarySet hg)
    have h1 := congrArg (· ᵥ* g⁻¹) hxy
    simpa [Matrix.vecMulLinear_apply, vecMul_vecMul, mul_nonsing_inv g hu] using h1
  rw [← boundaryComponent_canonicalIsoSubspace m k hk]
  ext w; simp only [mem_image, mem_boundaryComponent_iff]
  constructor
  · rintro ⟨z, ⟨hz_cl, hker⟩, rfl⟩
    refine ⟨linFrac_mem_closedMatrixBall hg hz_cl, ?_⟩
    rw [← map_vecMulLinear_rowGraphSubspace hg hz_cl, ← map_vecMulLinear_isoKernel hg, hker, hmap]
  · rintro ⟨hw_cl, hker⟩
    refine ⟨linFrac g⁻¹ w, ⟨linFrac_mem_closedMatrixBall (inv_mem_pseudoUnitarySet hg) hw_cl, ?_⟩,
      linFrac_apply_inv hg hw_cl⟩
    refine Submodule.map_injective_of_injective hg_inj ?_
    rw [map_vecMulLinear_isoKernel hg,
      map_vecMulLinear_rowGraphSubspace hg
        (linFrac_mem_closedMatrixBall (inv_mem_pseudoUnitarySet hg) hw_cl),
      linFrac_apply_inv hg hw_cl, hker, hmap]

private noncomputable def clearDenom {m r : ℕ} (d : ℕ)
    (D : MvPolynomial (Fin r × Fin r) ℂ)
    (A : Fin m → Fin m → MvPolynomial (Fin r × Fin r) ℂ)
    (R : MvPolynomial (Fin m × Fin m) ℂ) : MvPolynomial (Fin r × Fin r) ℂ :=
  ∑ s ∈ R.support,
    MvPolynomial.C (R.coeff s) * D ^ (d - s.sum fun _ k ↦ k) *
      ∏ ij ∈ s.support, (A ij.1 ij.2) ^ (s ij)

private lemma mvEvalMat_clearDenom {m r : ℕ} (d : ℕ)
    (D : MvPolynomial (Fin r × Fin r) ℂ)
    (A : Fin m → Fin m → MvPolynomial (Fin r × Fin r) ℂ)
    (R : MvPolynomial (Fin m × Fin m) ℂ) (hd : R.totalDegree ≤ d)
    (u : Matrix (Fin r) (Fin r) ℂ) (hD : mvEvalMat u D ≠ 0) :
    mvEvalMat u (clearDenom d D A R) =
      mvEvalMat u D ^ d *
        mvEvalMat (Matrix.of fun a b ↦ mvEvalMat u (A a b) / mvEvalMat u D) R := by
  set δ : ℂ := mvEvalMat u D
  have heval_sum : mvEvalMat u (clearDenom d D A R) =
      ∑ s ∈ R.support, R.coeff s * δ ^ (d - s.sum fun _ k ↦ k) *
        ∏ ij ∈ s.support, mvEvalMat u (A ij.1 ij.2) ^ (s ij) := by
    simp only [clearDenom, mvEvalMat_def, map_sum, map_mul, MvPolynomial.eval_C, map_pow, map_prod,
      δ]
  rw [heval_sum, mvEvalMat_def, MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hle : (s.sum fun _ k ↦ k) ≤ d := (Finset.le_sup hs).trans hd
  have hsupp : ∏ i : Fin m × Fin m, (mvEvalMat u (A i.1 i.2) / δ) ^ s i =
      ∏ ij ∈ s.support, (mvEvalMat u (A ij.1 ij.2) / δ) ^ s ij :=
    (Finset.prod_subset (Finset.subset_univ _) fun ab _ hab ↦ by
      simp [Finsupp.notMem_support_iff.mp hab]).symm
  have hprod : ∏ ij ∈ s.support, (mvEvalMat u (A ij.1 ij.2) / δ) ^ (s ij) =
      (∏ ij ∈ s.support, mvEvalMat u (A ij.1 ij.2) ^ (s ij)) / δ ^ (s.sum fun _ k ↦ k) := by
    simp_rw [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
    rfl
  simp only [Matrix.of_apply]
  rw [hsupp, hprod]
  have hpow : δ ^ d = δ ^ (d - s.sum fun _ k ↦ k) * δ ^ (s.sum fun _ k ↦ k) := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  have hδ_pow : δ ^ (s.sum fun _ k ↦ k) ≠ 0 := pow_ne_zero _ hD
  rw [hpow]; field_simp [hδ_pow]

/-- **Sharp repaired Proposition 1.8(b)** (Subsect. 1.6, `main.tex:670-671`):
if $F = P / Q \in \mathrm{Inn}(m, \alpha)$ has a rational denominator $Q$ that is nonzero at some
point $S_0$ of a boundary component `boundaryComponent m W`, then $Q$ never vanishes on
`boundaryComponent m W`, $F$ extends continuously to every $S \in \mathrm{boundaryComponent}\,m\,W$
as $P(S) / Q(S)$, and the induced map in the boundary chart lies in
$\mathrm{Inn}(m - \dim W, \alpha)$. -/
theorem prop_1_8_b_repaired {m α : ℕ} {F : matrixBall m → Matrix (Fin α) (Fin α) ℂ}
    (hF : F ∈ innSet m α)
    (P : Fin α → Fin α → MvPolynomial (Fin m × Fin m) ℂ)
    (Q : MvPolynomial (Fin m × Fin m) ℂ)
    (hQ : ∀ z : matrixBall m, mvEvalMat z.1 Q ≠ 0)
    (hPQ : ∀ (z : matrixBall m) (i j : Fin α),
      F z i j = mvEvalMat z.1 (P i j) / mvEvalMat z.1 Q)
    (hU : ∀ u ∈ Matrix.unitaryGroup (Fin m) ℂ, mvEvalMat u Q ≠ 0 →
      (Matrix.of fun i j ↦ mvEvalMat u (P i j) / mvEvalMat u Q) ∈
        Matrix.unitaryGroup (Fin α) ℂ)
    {W : Submodule ℂ (Fin m ⊕ Fin m → ℂ)} (hW : IsIsotropicSubspace m W)
    {g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ} (hg : g ∈ pseudoUnitarySet m)
    (hmap : W.map (Matrix.vecMulLinear g) =
      canonicalIsoSubspace m (Module.finrank ℂ W) (finrank_le_of_isIsotropicSubspace hW))
    (hS₀ : ∃ S₀ ∈ boundaryComponent m W, mvEvalMat S₀ Q ≠ 0) :
    let k := Module.finrank ℂ W
    let hk := finrank_le_of_isIsotropicSubspace hW
    let φ : Matrix (Fin (m - k)) (Fin (m - k)) ℂ → Matrix (Fin m) (Fin m) ℂ :=
      fun u ↦ linFrac g⁻¹ (canonicalBoundaryEmbed m k hk u)
    (∀ S ∈ boundaryComponent m W, mvEvalMat S Q ≠ 0) ∧
    (∀ S ∈ boundaryComponent m W,
      Tendsto F (comap Subtype.val (𝓝 S))
        (𝓝 (Matrix.of fun i j ↦ mvEvalMat S (P i j) / mvEvalMat S Q))) ∧
    ((fun u : matrixBall (m - k) ↦
      Matrix.of fun i j ↦ mvEvalMat (φ u.1) (P i j) / mvEvalMat (φ u.1) Q) ∈
      innSet (m - k) α) := by
  intro k hk φ
  have hF_cl : ∀ z : matrixBall m, F z ∈ closedMatrixBall α :=
    ((isRationalInnerMap_def F).mp ((mem_innSet_iff).mp hF)).1
  have hred : linFrac g '' boundaryComponent m W = canonicalBoundaryComponent m k hk :=
    linFrac_image_boundaryComponent_of_map_eq hk hg hmap
  have hbihol := Complex.isBiholomorphicOn_iff.mp
    (isBiholomorphicOn_boundaryComponent_chart hk hg hred)
  have hφ_img : φ '' matrixBall (m - k) = boundaryComponent m W := hbihol.2.1.image_eq
  have hφ_mem : ∀ u ∈ matrixBall (m - k), φ u ∈ boundaryComponent m W := fun u hu ↦
    hφ_img ▸ ⟨u, hu, rfl⟩
  have hQ_ne : ∀ S ∈ boundaryComponent m W, mvEvalMat S Q ≠ 0 := by
    obtain ⟨S₀, hS₀_mem, hS₀_ne⟩ := hS₀
    rw [← hφ_img] at hS₀_mem
    obtain ⟨u₀, hu₀, rfl⟩ := hS₀_mem
    intro S hS_mem
    rw [← hφ_img] at hS_mem
    obtain ⟨u₁, hu₁, rfl⟩ := hS_mem
    by_contra hq1_zero
    let L : ℂ → Matrix (Fin (m - k)) (Fin (m - k)) ℂ := fun ζ ↦ u₀ + ζ • (u₁ - u₀)
    let U : Set ℂ := L ⁻¹' matrixBall (m - k)
    have hL_diff : Differentiable ℂ L := fun ζ ↦
      (differentiableAt_const u₀).add ((differentiableAt_id).smul_const (u₁ - u₀))
    have hU_open : IsOpen U := (isOpen_matrixBall (m - k)).preimage hL_diff.continuous
    have hU_conv : Convex ℝ U := by
      intro ζ₁ hζ₁ ζ₂ hζ₂ a b ha hb hab
      change L (a • ζ₁ + b • ζ₂) ∈ matrixBall (m - k)
      have haff : L (a • ζ₁ + b • ζ₂) = a • L ζ₁ + b • L ζ₂ := by
        simp only [L, Complex.real_smul, add_smul, mul_smul, smul_add]
        have habC : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
        calc u₀ + ((a : ℂ) • (ζ₁ • (u₁ - u₀)) + (b : ℂ) • (ζ₂ • (u₁ - u₀)))
            = ((a : ℂ) + (b : ℂ)) • u₀ +
                ((a : ℂ) • (ζ₁ • (u₁ - u₀)) + (b : ℂ) • (ζ₂ • (u₁ - u₀))) := by
              rw [habC, one_smul]
          _ = (a : ℂ) • u₀ + (a : ℂ) • (ζ₁ • (u₁ - u₀)) +
                ((b : ℂ) • u₀ + (b : ℂ) • (ζ₂ • (u₁ - u₀))) := by
              rw [add_smul]; abel
      rw [haff, mem_matrixBall_iff]
      calc ‖a • L ζ₁ + b • L ζ₂‖
          ≤ ‖a • L ζ₁‖ + ‖b • L ζ₂‖ := norm_add_le _ _
        _ = a * ‖L ζ₁‖ + b * ‖L ζ₂‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
        _ < a * 1 + b * 1 := by
            rcases eq_or_lt_of_le ha with rfl | ha'
            · have hb1 : b = 1 := by linarith
              subst hb1; simpa using mem_matrixBall_iff.mp hζ₂
            · have h1 : a * ‖L ζ₁‖ < a * 1 :=
                mul_lt_mul_of_pos_left (mem_matrixBall_iff.mp hζ₁) ha'
              have h2 : b * ‖L ζ₂‖ ≤ b * 1 :=
                mul_le_mul_of_nonneg_left (mem_matrixBall_iff.mp hζ₂).le hb
              linarith
        _ = 1 := by linarith
    have h0U : (0 : ℂ) ∈ U := by simpa [U, L] using hu₀
    have h1U : (1 : ℂ) ∈ U := by simpa [U, L] using hu₁
    let q : ℂ → ℂ := fun ζ ↦ mvEvalMat (φ (L ζ)) Q
    have hq_diff : DifferentiableOn ℂ q U := fun ζ hζ ↦ by
      have h1 : DifferentiableAt ℂ (fun ζ ↦ canonicalBoundaryEmbed m k hk (L ζ)) ζ :=
        (differentiable_canonicalBoundaryEmbed m k hk (L ζ)).comp ζ (hL_diff ζ)
      have h2 : DifferentiableAt ℂ (fun ζ ↦ φ (L ζ)) ζ :=
        (differentiableAt_linFrac (inv_mem_pseudoUnitarySet hg)
          (canonicalBoundaryEmbed_mem_closedMatrixBall_of_mem_matrixBall hk hζ)).comp ζ h1
      exact ((differentiable_mvEvalMat Q (φ (L ζ))).comp ζ h2).differentiableWithinAt
    have hq_an : AnalyticOnNhd ℂ q U := hq_diff.analyticOnNhd hU_open
    have hnot_ev0 : ¬ (q =ᶠ[𝓝 (1 : ℂ)] 0) := fun hev0 ↦ by
      have hzero := hq_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        hU_conv.isPreconnected h1U hev0 h0U
      exact hS₀_ne (by simpa [q, L] using hzero)
    have hev_ne : ∀ᶠ ζ in 𝓝[≠] (1 : ℂ), q ζ ≠ 0 :=
      (hq_an 1 h1U).eventually_eq_zero_or_eventually_ne_zero.resolve_left hnot_ev0
    obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.mem_nhds_iff.mp (hU_open.mem_nhds h1U)
    obtain ⟨δ₂, hδ₂_pos, hδ₂_sub⟩ := Metric.mem_nhdsWithin_iff.mp hev_ne
    set δ : ℝ := min (δ₁ / 2) (δ₂ / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hδ₁_pos) (half_pos hδ₂_pos)
    have hcb_sub : Metric.closedBall (1 : ℂ) δ ⊆ U := fun ζ hζ ↦
      hδ₁_sub (lt_of_le_of_lt (Metric.mem_closedBall.mp hζ)
        (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₁_pos)))
    have hsph_ne : ∀ ζ ∈ Metric.sphere (1 : ℂ) δ, q ζ ≠ 0 := fun ζ hζ ↦
      hδ₂_sub ⟨lt_of_eq_of_lt (Metric.mem_sphere.mp hζ)
        (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ₂_pos)),
        fun heq ↦ by
          have hd := Metric.mem_sphere.mp hζ; rw [heq, dist_self] at hd; linarith⟩
    have hsph_comp : IsCompact (Metric.sphere (1 : ℂ) δ) := isCompact_sphere 1 δ
    have hsph_ne_set : (Metric.sphere (1 : ℂ) δ).Nonempty :=
      ⟨1 + (δ : ℂ), by simp [Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]⟩
    obtain ⟨ζ_min, hζ_min_mem, hζ_min⟩ := hsph_comp.exists_isMinOn hsph_ne_set
      ((hq_diff.continuousOn.mono (Metric.sphere_subset_closedBall.trans hcb_sub)).norm)
    set c : ℝ := ‖q ζ_min‖
    have hc_pos : 0 < c := norm_pos_iff.mpr (hsph_ne ζ_min hζ_min_mem)
    let H : ℝ × ℂ → ℂ := fun p ↦
      mvEvalMat (linFrac g⁻¹ ((p.1 : ℂ) • canonicalBoundaryEmbed m k hk (L p.2))) Q
    have hH_cont : ∀ ζ ∈ Metric.sphere (1 : ℂ) δ, ContinuousAt H (1, ζ) := fun ζ hζ ↦ by
      have hEmb : canonicalBoundaryEmbed m k hk (L ζ) ∈ closedMatrixBall m :=
        canonicalBoundaryEmbed_mem_closedMatrixBall_of_mem_matrixBall hk
          (hcb_sub (Metric.sphere_subset_closedBall hζ))
      let arg : ℝ × ℂ → Matrix (Fin m) (Fin m) ℂ :=
        fun p ↦ (p.1 : ℂ) • canonicalBoundaryEmbed m k hk (L p.2)
      have harg : ContinuousAt arg (1, ζ) :=
        (Complex.continuous_ofReal.comp continuous_fst).continuousAt.smul
          ((differentiable_canonicalBoundaryEmbed m k hk).continuous.comp
            hL_diff.continuous |>.comp continuous_snd).continuousAt
      have h1 : arg (1, ζ) ∈ closedMatrixBall m := by simpa [arg] using hEmb
      have hlin : ContinuousAt (fun p : ℝ × ℂ ↦ linFrac g⁻¹ (arg p)) (1, ζ) :=
        ContinuousAt.comp (g := linFrac g⁻¹) (f := arg)
          (differentiableAt_linFrac (inv_mem_pseudoUnitarySet hg) h1).continuousAt harg
      exact ContinuousAt.comp (g := fun w ↦ mvEvalMat w Q)
        (continuous_mvEvalMat Q).continuousAt hlin
    have htube : ∀ᶠ r : ℝ in 𝓝 (1 : ℝ), ∀ ζ ∈ Metric.sphere (1 : ℂ) δ, c / 2 < ‖H (r, ζ)‖ :=
      hsph_comp.eventually_forall_of_forall_eventually fun ζ hζ ↦ by
        have hlt : c / 2 < ‖H (1, ζ)‖ := by
          have hge : c ≤ ‖q ζ‖ := hζ_min hζ
          have hEq : H (1, ζ) = q ζ := by simp [H, q, φ]
          rw [hEq]; linarith
        exact ((hH_cont ζ hζ).norm.eventually (Ioi_mem_nhds hlt))
    have hbd_ev : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), c / 2 ≤ ‖H (r, 1)‖ := by
      filter_upwards [nhdsWithin_le_nhds htube, Ioo_mem_nhdsLT zero_lt_one] with r hr hIoo
      let qr : ℂ → ℂ := fun ζ ↦ H (r, ζ)
      have hqr_ne : ∀ ζ ∈ Metric.closedBall (1 : ℂ) δ, qr ζ ≠ 0 := fun ζ hζ ↦ by
        have hEmb := canonicalBoundaryEmbed_mem_closedMatrixBall_of_mem_matrixBall hk (hcb_sub hζ)
        have hball : (r : ℂ) • canonicalBoundaryEmbed m k hk (L ζ) ∈ matrixBall m := by
          rw [mem_matrixBall_iff, norm_smul, Complex.norm_real, Real.norm_of_nonneg hIoo.1.le]
          exact (mul_le_of_le_one_right hIoo.1.le (mem_closedMatrixBall_iff.mp hEmb)).trans_lt
            hIoo.2
        exact hQ ⟨linFrac g⁻¹ ((r : ℂ) • canonicalBoundaryEmbed m k hk (L ζ)),
          linFrac_mem_matrixBall (inv_mem_pseudoUnitarySet hg) hball⟩
      have hqr_diff : ∀ ζ ∈ Metric.closedBall (1 : ℂ) δ, DifferentiableAt ℂ qr ζ := fun ζ hζ ↦ by
        have hEmb := canonicalBoundaryEmbed_mem_closedMatrixBall_of_mem_matrixBall hk (hcb_sub hζ)
        have hcl : (r : ℂ) • canonicalBoundaryEmbed m k hk (L ζ) ∈ closedMatrixBall m := by
          rw [mem_closedMatrixBall_iff, norm_smul, Complex.norm_real, Real.norm_of_nonneg hIoo.1.le]
          exact (mul_le_of_le_one_right hIoo.1.le (mem_closedMatrixBall_iff.mp hEmb)).trans
            hIoo.2.le
        exact (differentiable_mvEvalMat Q _).comp ζ
          ((differentiableAt_linFrac (inv_mem_pseudoUnitarySet hg) hcl).comp ζ
            (((differentiable_canonicalBoundaryEmbed m k hk _).comp ζ (hL_diff ζ)).const_smul
              (r : ℂ)))
      have hinv_dc : DiffContOnCl ℂ (fun ζ ↦ (qr ζ)⁻¹) (Metric.ball (1 : ℂ) δ) := by
        refine ⟨fun ζ hζ ↦ ((hqr_diff ζ (Metric.ball_subset_closedBall hζ)).inv
            (hqr_ne ζ (Metric.ball_subset_closedBall hζ))).differentiableWithinAt,
          fun ζ hζ ↦ ?_⟩
        have hζ' : ζ ∈ Metric.closedBall (1 : ℂ) δ := Metric.closure_ball_subset_closedBall hζ
        exact ((hqr_diff ζ hζ').inv (hqr_ne ζ hζ')).continuousAt.continuousWithinAt
      have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le
        (Metric.isBounded_ball (x := (1 : ℂ)) (r := δ)) hinv_dc (C := (c / 2)⁻¹)
        (fun ζ hζ ↦ by
          have hsph : ζ ∈ Metric.sphere (1 : ℂ) δ := Metric.frontier_ball_subset_sphere hζ
          rw [norm_inv]
          exact inv_anti₀ (half_pos hc_pos) (hr ζ hsph).le)
        (subset_closure (Metric.mem_ball_self hδ_pos))
      rw [norm_inv] at hmax
      have hpos1 : 0 < ‖qr 1‖ :=
        norm_pos_iff.mpr (hqr_ne 1 (Metric.mem_closedBall_self hδ_pos.le))
      exact (inv_le_inv₀ hpos1 (half_pos hc_pos)).mp hmax
    have hlim_r : Tendsto (fun r : ℝ ↦ ‖H (r, 1)‖) (𝓝[<] (1 : ℝ)) (𝓝 ‖q 1‖) := by
      have hEmb : canonicalBoundaryEmbed m k hk (L 1) ∈ closedMatrixBall m :=
        canonicalBoundaryEmbed_mem_closedMatrixBall_of_mem_matrixBall hk h1U
      have hc1 : ContinuousAt (fun r : ℝ ↦ ‖H (r, 1)‖) 1 :=
        ((continuous_mvEvalMat Q).continuousAt.comp
          ((differentiableAt_linFrac (inv_mem_pseudoUnitarySet hg)
            (by simpa using hEmb)).continuousAt.comp
            (Complex.continuous_ofReal.smul continuous_const).continuousAt)).norm
      have heq1 : ‖H (1, 1)‖ = ‖q 1‖ := by simp [H, q, φ]
      exact heq1 ▸ hc1.tendsto.mono_left nhdsWithin_le_nhds
    have hge_lim : c / 2 ≤ ‖q 1‖ := ge_of_tendsto hlim_r hbd_ev
    have hq1_eq : q 1 = 0 := by simpa [q, L] using hq1_zero
    rw [hq1_eq, norm_zero] at hge_lim; linarith
  have hlim : ∀ S ∈ boundaryComponent m W,
      Tendsto F (comap Subtype.val (𝓝 S))
        (𝓝 (Matrix.of fun i j ↦ mvEvalMat S (P i j) / mvEvalMat S Q)) := fun S hS ↦ by
    let Rext : Matrix (Fin m) (Fin m) ℂ → Matrix (Fin α) (Fin α) ℂ :=
      fun w ↦ Matrix.of fun i j ↦ mvEvalMat w (P i j) / mvEvalMat w Q
    have hRext_cont : ContinuousAt Rext S :=
      continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦
        (continuous_mvEvalMat _).continuousAt.div (continuous_mvEvalMat _).continuousAt (hQ_ne S hS)
    have hFR : F = Rext ∘ Subtype.val := funext fun z ↦ Matrix.ext fun i j ↦ hPQ z i j
    exact hFR ▸ hRext_cont.tendsto.comp tendsto_comap
  refine ⟨hQ_ne, hlim, ?_⟩
  rw [mem_innSet_iff, isRationalInnerMap_def]
  let h := g⁻¹
  have hh : h ∈ pseudoUnitarySet m := inv_mem_pseudoUnitarySet hg
  let e := boundaryBlockEquiv m k hk
  let E : Matrix (Fin m) (Fin m) (MvPolynomial (Fin (m - k) × Fin (m - k)) ℂ) :=
    Matrix.of fun i j ↦
      match e i, e j with
      | Sum.inl a, Sum.inl b => MvPolynomial.X (a, b)
      | Sum.inr a, Sum.inr b => if a = b then 1 else 0
      | _, _ => 0
  let M : Matrix (Fin m) (Fin m) (MvPolynomial (Fin (m - k) × Fin (m - k)) ℂ) :=
    Matrix.of fun i j ↦
      MvPolynomial.C (h.toBlocks₁₁ i j) + ∑ r : Fin m, E i r * MvPolynomial.C (h.toBlocks₂₁ r j)
  let N : Matrix (Fin m) (Fin m) (MvPolynomial (Fin (m - k) × Fin (m - k)) ℂ) :=
    Matrix.of fun i j ↦
      MvPolynomial.C (h.toBlocks₁₂ i j) + ∑ r : Fin m, E i r * MvPolynomial.C (h.toBlocks₂₂ r j)
  let D : MvPolynomial (Fin (m - k) × Fin (m - k)) ℂ := M.det
  let A : Fin m → Fin m → MvPolynomial (Fin (m - k) × Fin (m - k)) ℂ :=
    fun i j ↦ (M.adjugate * N) i j
  let d : ℕ := max Q.totalDegree
    (Finset.univ.sup fun ij : Fin α × Fin α ↦ (P ij.1 ij.2).totalDegree)
  let Qres : MvPolynomial (Fin (m - k) × Fin (m - k)) ℂ := clearDenom d D A Q
  let Pres : Fin α → Fin α → MvPolynomial (Fin (m - k) × Fin (m - k)) ℂ :=
    fun i j ↦ clearDenom d D A (P i j)
  have hφ_rat : ∀ u ∈ closedMatrixBall (m - k),
      mvEvalMat u D ≠ 0 ∧
        (Matrix.of fun i j ↦ mvEvalMat u (A i j) / mvEvalMat u D) = φ u := fun u hu ↦ by
    let ev : MvPolynomial (Fin (m - k) × Fin (m - k)) ℂ →+* ℂ :=
      MvPolynomial.eval (fun ij ↦ u ij.1 ij.2)
    have hE : ev.mapMatrix E = canonicalBoundaryEmbed m k hk u := by
      ext i j; rw [canonicalBoundaryEmbed_def, submatrix_apply]
      simp only [RingHom.mapMatrix_apply, map_apply, E, Matrix.of_apply]
      cases hi : e i <;> cases hj : e j <;> simp [ev, Matrix.one_apply]
    have hM : ev.mapMatrix M = h.toBlocks₁₁ + canonicalBoundaryEmbed m k hk u * h.toBlocks₂₁ := by
      ext i j
      simp only [RingHom.mapMatrix_apply, map_apply, M, Matrix.of_apply, map_add, map_sum,
        map_mul, ev, MvPolynomial.eval_C, Matrix.add_apply, Matrix.mul_apply]
      congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hEr : MvPolynomial.eval (fun ij ↦ u ij.1 ij.2) (E i r) = (ev.mapMatrix E) i r := rfl
      rw [hEr, hE]
    have hN : ev.mapMatrix N = h.toBlocks₁₂ + canonicalBoundaryEmbed m k hk u * h.toBlocks₂₂ := by
      ext i j
      simp only [RingHom.mapMatrix_apply, map_apply, N, Matrix.of_apply, map_add, map_sum,
        map_mul, ev, MvPolynomial.eval_C, Matrix.add_apply, Matrix.mul_apply]
      congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hEr : MvPolynomial.eval (fun ij ↦ u ij.1 ij.2) (E i r) = (ev.mapMatrix E) i r := rfl
      rw [hEr, hE]
    have hdet : mvEvalMat u D =
        (h.toBlocks₁₁ + canonicalBoundaryEmbed m k hk u * h.toBlocks₂₁).det := by
      rw [mvEvalMat_def, show MvPolynomial.eval (fun ij ↦ u ij.1 ij.2) D = ev M.det from rfl,
        RingHom.map_det, hM]
    have hD_ne : mvEvalMat u D ≠ 0 := by
      rw [hdet]
      exact det_linFrac_denom_ne_zero hh (canonicalBoundaryEmbed_mem_closedMatrixBall hk hu)
    refine ⟨hD_ne, ?_⟩
    ext i j
    rw [Matrix.of_apply, show φ u = (ev.mapMatrix M)⁻¹ * ev.mapMatrix N by
      rw [hM, hN]; exact linFrac_def h _,
      Matrix.inv_def, smul_mul_assoc, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
      ← RingHom.map_det, ← RingHom.map_adjugate]
    have hAN : mvEvalMat u (A i j) = (ev.mapMatrix M.adjugate * ev.mapMatrix N) i j := by
      simp [A, mvEvalMat_def, ev, Matrix.mul_apply]
    rw [hAN, div_eq_inv_mul, mvEvalMat_def]
  have hQres_eval : ∀ u ∈ closedMatrixBall (m - k),
      mvEvalMat u Qres = mvEvalMat u D ^ d * mvEvalMat (φ u) Q := fun u hu ↦ by
    obtain ⟨hD_ne, hφ_eq⟩ := hφ_rat u hu
    simpa only [hφ_eq] using mvEvalMat_clearDenom d D A Q (le_max_left _ _) u hD_ne
  have hPres_eval : ∀ (u : Matrix (Fin (m - k)) (Fin (m - k)) ℂ), u ∈ closedMatrixBall (m - k) →
      ∀ (i j : Fin α), mvEvalMat u (Pres i j) = mvEvalMat u D ^ d * mvEvalMat (φ u) (P i j) :=
    fun u hu i j ↦ by
      obtain ⟨hD_ne, hφ_eq⟩ := hφ_rat u hu
      have hle : (P i j).totalDegree ≤ d :=
        (Finset.le_sup (f := fun pq : Fin α × Fin α ↦ (P pq.1 pq.2).totalDegree)
          (Finset.mem_univ (i, j))).trans (le_max_right _ _)
      simpa only [hφ_eq] using mvEvalMat_clearDenom d D A (P i j) hle u hD_ne
  refine ⟨fun u ↦ ?_, Pres, Qres, fun u ↦ ?_, fun u i j ↦ ?_, fun u hu huQres ↦ ?_⟩
  · have hrad : Tendsto (fun r : ℝ ↦ linFrac g⁻¹ ((r : ℂ) • canonicalBoundaryEmbed m k hk u.1))
        (𝓝[<] (1 : ℝ)) (𝓝 (φ u.1)) := by
      have hEmb := canonicalBoundaryEmbed_mem_closedMatrixBall_of_mem_matrixBall hk u.2
      have hc : ContinuousAt
          (fun r : ℝ ↦ linFrac g⁻¹ ((r : ℂ) • canonicalBoundaryEmbed m k hk u.1)) 1 :=
        (differentiableAt_linFrac hh (by simpa using hEmb)).continuousAt.comp
          (Complex.continuous_ofReal.smul continuous_const).continuousAt
      simpa [φ] using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hmem_ev : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ),
        linFrac g⁻¹ ((r : ℂ) • canonicalBoundaryEmbed m k hk u.1) ∈ matrixBall m := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      have hEmb := canonicalBoundaryEmbed_mem_closedMatrixBall_of_mem_matrixBall hk u.2
      have hball : (r : ℂ) • canonicalBoundaryEmbed m k hk u.1 ∈ matrixBall m := by
        rw [mem_matrixBall_iff, norm_smul, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
        exact (mul_le_of_le_one_right hr.1.le (mem_closedMatrixBall_iff.mp hEmb)).trans_lt hr.2
      exact linFrac_mem_matrixBall hh hball
    have hne : (comap (Subtype.val : matrixBall m → Matrix (Fin m) (Fin m) ℂ)
        (𝓝 (φ u.1))).NeBot :=
      comap_neBot fun t ht ↦ by
        obtain ⟨r, hr_mem, hr_t⟩ := (hmem_ev.and (hrad ht)).exists
        exact ⟨⟨_, hr_mem⟩, hr_t⟩
    exact (isCompact_closedMatrixBall α).isClosed.mem_of_tendsto
      (hlim (φ u.1) (hφ_mem u.1 u.2)) (Eventually.of_forall hF_cl)
  · have hu_cl := matrixBall_subset_closedMatrixBall (m - k) u.2
    rw [hQres_eval u.1 hu_cl]
    exact mul_ne_zero (pow_ne_zero d (hφ_rat u.1 hu_cl).1) (hQ_ne (φ u.1) (hφ_mem u.1 u.2))
  · have hu_cl := matrixBall_subset_closedMatrixBall (m - k) u.2
    rw [Matrix.of_apply, hPres_eval u.1 hu_cl i j, hQres_eval u.1 hu_cl,
      mul_div_mul_left _ _ (pow_ne_zero d (hφ_rat u.1 hu_cl).1)]
  · have hu_cl := unitaryGroup_subset_closedMatrixBall (m - k) hu
    have hD_pow : mvEvalMat u D ^ d ≠ 0 := pow_ne_zero d (hφ_rat u hu_cl).1
    have hQφ : mvEvalMat (φ u) Q ≠ 0 := by
      rw [hQres_eval u hu_cl] at huQres; exact right_ne_zero_of_mul huQres
    have hφu : φ u ∈ Matrix.unitaryGroup (Fin m) ℂ :=
      linFrac_mem_unitaryGroup hh ((canonicalBoundaryEmbed_mem_unitaryGroup_iff hk).mpr hu)
    have hmat_eq : (Matrix.of fun i j ↦ mvEvalMat u (Pres i j) / mvEvalMat u Qres) =
        Matrix.of fun i j ↦ mvEvalMat (φ u) (P i j) / mvEvalMat (φ u) Q := by
      ext i j; simp only [Matrix.of_apply, hPres_eval u hu_cl i j, hQres_eval u hu_cl,
        mul_div_mul_left _ _ hD_pow]
    rw [hmat_eq]; exact hU (φ u) hφu hQφ

end Proposition18bRepaired

end Papers.arxiv_2109_09168
