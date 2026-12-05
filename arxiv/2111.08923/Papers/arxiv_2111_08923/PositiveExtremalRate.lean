module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chun-Yueh Chiang, Hung-Yuan Fan, "An
   efficient iteration for the extremal solutions of discrete-time algebraic Riccati equations",
   arXiv:2111.08923, https://arxiv.org/abs/2111.08923. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_08923.SteinCriteria

import PaperLib.Analysis.Matrix.HermitianInverse
import PaperLib.Analysis.Matrix.Loewner.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.Topology.Instances.Matrix

/-!
# R-Linear Convergence Rates and Spectral Limit Bounds for Positive Semidefinite DARE FPI

Shared spectral-norm, Loewner quadratic, Hurwitz boundary-stability, and R-linear root-convergence
rate proofs supporting Section 3.1 of Chiang and Fan (`arXiv:2111.08923v1`) under standard Lean
axioms:

1. **PSD operator-norm bounds and boundary Schur stability**: Loewner bounds
   `M ≤ ‖M‖ • 1` and `M * M ≤ ‖M‖ • M` for positive semidefinite matrices, together with
   `spectralRadiusReal_le_one_of_tendsto_isComplexSchurStable` via root factorization of the
   characteristic polynomial.
2. **Nondecreasing FPI R-linear rate** (`dareFPI_nondecreasing_rate`): generalized-eigenspace
   kernel annihilation on `{λ | 1 ≤ ‖λ‖}` and geometric error decay bounded by
   `ρ_D(T_{X_{+,m}})^2 < 1` for Theorem 3.1.
3. **Nonincreasing FPI R-linear rate** (`dareFPI_nonincreasing_rate`): monotonic Loewner sandwiching
   and geometric error decay bounded by `ρ(T_{+,M})^2` when `ρ(T_{+,M}) < 1` for Theorem 3.2(ii).

## Main declarations

- `Papers.arxiv_2111_08923.isComplexSchurStable_iff_spectralRadiusReal_lt_one`,
  `Papers.arxiv_2111_08923.spectralRadiusReal_le_one_of_tendsto_isComplexSchurStable`.
- `Papers.arxiv_2111_08923.dareFPI_nondecreasing_rate`,
  `Papers.arxiv_2111_08923.dareFPI_nonincreasing_rate`.

## Source correspondence

Anchored to `MaxSolDARE_1022_arxiv.tex`:
- `\label{thm3p1}` (`L649–655`): R-linear rate $\rho_{\mathbb{D}}(T_{X_{+,m}})^2 < 1$.
- `\label{thm3p2}` (`L711–723`): R-linear rate $\rho(T_{+,M})^2$ when $\rho(T_{+,M}) < 1$ and
  boundary stability $\rho(T_{+,M}) \le 1$.

## Formalization notes

None in this module; see `Papers/arxiv_2111_08923/README.md`.
-/

public section

open Filter Set
open scoped Topology Matrix MatrixOrder ComplexOrder ENNReal NNReal Matrix.Norms.L2Operator

namespace Papers.arxiv_2111_08923

section SpectralAndNormHelpers

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma conjTranspose_pow_eq (A : Matrix n n ℂ) (k : ℕ) : (A ^ k)ᴴ = Aᴴ ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Matrix.conjTranspose_mul, ih, pow_succ']

omit [DecidableEq n] in
private lemma re_star_dotProduct_self_eq_norm_sq (x : n → ℂ) :
    (star x ⬝ᵥ x).re = ‖WithLp.toLp 2 x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (star (x i) * x i).re = ‖x i‖ ^ 2
  rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Equivalence between `M.IsComplexSchurStable` and `spectralRadiusReal M < 1` without a
`[Nonempty n]` hypothesis. -/
theorem isComplexSchurStable_iff_spectralRadiusReal_lt_one (M : Matrix n n ℂ) :
    M.IsComplexSchurStable ↔ spectralRadiusReal M < 1 := by
  by_cases hne : Nonempty n
  · exact spectralRadiusReal_lt_one_iff_isComplexSchurStable.symm
  · have : IsEmpty n := not_nonempty_iff.mp hne
    rw [Subsingleton.elim M 0, spectralRadiusReal_zero]
    exact ⟨fun _ ↦ zero_lt_one, fun _ ↦ Matrix.isComplexSchurStable_zero⟩

/-- If `T k → Tstar` entrywise and each `T k` is complex Schur stable, then
`spectralRadiusReal Tstar ≤ 1`. -/
theorem spectralRadiusReal_le_one_of_tendsto_isComplexSchurStable
    {T : ℕ → Matrix n n ℂ} {Tstar : Matrix n n ℂ}
    (hlim : Tendsto T atTop (𝓝 Tstar))
    (hschur : ∀ k : ℕ, (T k).IsComplexSchurStable) :
    spectralRadiusReal Tstar ≤ 1 := by
  by_cases hne : Nonempty n
  · rw [spectralRadiusReal_le_iff]
    intro lam hlam
    by_contra! hgt
    have hspec_lt : ∀ k : ℕ, ∀ μ ∈ spectrum ℂ (T k), ‖μ‖ < 1 := fun k ↦
      Matrix.isComplexSchurStable_iff_forall_mem_spectrum_norm_lt_one.mp (hschur k)
    have hmultiset_prod_ge : ∀ (M : Multiset ℂ) (c : ℝ), 0 ≤ c →
        (∀ μ ∈ M, c ≤ ‖lam - μ‖) → c ^ M.card ≤ (M.map fun μ ↦ ‖lam - μ‖).prod := by
      intro M c hc
      induction M using Multiset.induction_on with
      | empty => intro _; simp
      | cons a s ih =>
        intro hmem
        rw [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons]
        have ha := hmem a (Multiset.mem_cons_self a s)
        have hs := ih fun μ hμ ↦ hmem μ (Multiset.mem_cons_of_mem hμ)
        exact mul_le_mul ha hs (by positivity) (hc.trans ha)
    have hlow : ∀ k : ℕ, (‖lam‖ - 1) ^ Fintype.card n ≤ ‖(T k).charpoly.eval lam‖ := by
      intro k
      have hsplits : (T k).charpoly.Splits :=
        IsAlgClosed.splits_domain (f := RingHom.id ℂ) (T k).charpoly |>.of_splits_map
          (RingHom.id ℂ) (by simp)
      rw [hsplits.eval_eq_prod_roots_of_monic (Matrix.charpoly_monic (T k))]
      have hprod_norm :
          ‖((T k).charpoly.roots.map (lam - ·)).prod‖ =
            ((T k).charpoly.roots.map fun μ ↦ ‖lam - μ‖).prod := by
        induction ((T k).charpoly.roots) using Multiset.induction_on with
        | empty => simp
        | cons a s ih => simp [ih]
      rw [hprod_norm]
      have hcard : (T k).charpoly.roots.card = Fintype.card n := by
        rw [Polynomial.splits_iff_card_roots.mp hsplits, Matrix.charpoly_natDegree_eq_dim]
      have hterm : ∀ μ ∈ (T k).charpoly.roots, ‖lam‖ - 1 ≤ ‖lam - μ‖ := by
        intro μ hμ
        have hroot : (T k).charpoly.IsRoot μ := Polynomial.isRoot_of_mem_roots hμ
        have hμ_spec : μ ∈ spectrum ℂ (T k) :=
          Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hroot
        have hμ_lt : ‖μ‖ < 1 := hspec_lt k μ hμ_spec
        have hsub : ‖lam‖ - ‖μ‖ ≤ ‖lam - μ‖ := norm_sub_norm_le lam μ
        linarith
      rw [← hcard]
      exact hmultiset_prod_ge _ (‖lam‖ - 1) (by linarith) hterm
    have heval_det : ∀ M : Matrix n n ℂ, M.charpoly.eval lam = (lam • 1 - M).det := by
      intro M
      have hdiag : (Matrix.diagonal fun _ : n ↦ lam) = lam • (1 : Matrix n n ℂ) := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      simpa [Matrix.scalar_apply, hdiag] using Matrix.eval_charpoly M lam
    have hdet_lim :
        Tendsto (fun k : ℕ ↦ ‖(T k).charpoly.eval lam‖) atTop
          (𝓝 ‖Tstar.charpoly.eval lam‖) := by
      simp_rw [heval_det]
      have hsub_lim : Tendsto (fun k : ℕ ↦ lam • (1 : Matrix n n ℂ) - T k) atTop
          (𝓝 (lam • 1 - Tstar)) := tendsto_const_nhds.sub hlim
      exact ((Continuous.matrix_det continuous_id).continuousAt.tendsto.comp hsub_lim).norm
    have hzero : Tstar.charpoly.eval lam = 0 :=
      Matrix.mem_spectrum_iff_isRoot_charpoly.mp hlam
    rw [hzero, norm_zero] at hdet_lim
    have hle0 : (‖lam‖ - 1) ^ Fintype.card n ≤ 0 :=
      ge_of_tendsto hdet_lim (Eventually.of_forall hlow)
    have hpos : 0 < (‖lam‖ - 1) ^ Fintype.card n := pow_pos (by linarith) _
    linarith
  · have : IsEmpty n := not_nonempty_iff.mp hne
    rw [Subsingleton.elim Tstar 0, spectralRadiusReal_zero]
    exact zero_le_one

private lemma posSemidef_le_l2_opNorm_smul_one {M : Matrix n n ℂ} (hM : M.PosSemidef) :
    (‖M‖ • (1 : Matrix n n ℂ) - M).PosSemidef := by
  by_cases hne : Nonempty n
  · have hher : M.IsHermitian := hM.isHermitian
    let U : Matrix n n ℂ := hher.eigenvectorUnitary
    let D : Matrix n n ℂ := Matrix.diagonal (RCLike.ofReal ∘ hher.eigenvalues)
    have hU_mul : U * Uᴴ = 1 := Unitary.coe_mul_star_self hher.eigenvectorUnitary
    have hM_eq : M = U * D * Uᴴ := hher.spectral_theorem
    have heig_le : ∀ i : n, hher.eigenvalues i ≤ ‖M‖ := fun i ↦ by
      rw [hM.l2_opNorm_eq_maxEigenvalue]
      exact hher.eigenvalues_le_maxEigenvalue i
    have hdiag_psd : (‖M‖ • (1 : Matrix n n ℂ) - D).PosSemidef := by
      have hdiag_eq : ‖M‖ • (1 : Matrix n n ℂ) - D =
          Matrix.diagonal fun i : n ↦ ((‖M‖ - hher.eigenvalues i : ℝ) : ℂ) := by
        ext i j
        by_cases hij : i = j
        · subst hij; simp [D]
        · simp [D, hij]
      rw [hdiag_eq]
      refine Matrix.PosSemidef.diagonal fun i ↦ ?_
      exact Complex.nonneg_iff.mpr ⟨by simp [sub_nonneg.mpr (heig_le i)], by simp⟩
    have hconj : U * (‖M‖ • (1 : Matrix n n ℂ) - D) * Uᴴ =
        ‖M‖ • (1 : Matrix n n ℂ) - M := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        hU_mul, ← hM_eq]
    rw [← hconj]
    simpa using hdiag_psd.conjTranspose_mul_mul_same Uᴴ
  · have : IsEmpty n := not_nonempty_iff.mp hne
    rw [Subsingleton.elim M 0, norm_zero, zero_smul, sub_zero]
    exact Matrix.PosSemidef.zero

private lemma posSemidef_mul_self_le_l2_opNorm_smul {M : Matrix n n ℂ} (hM : M.PosSemidef) :
    (‖M‖ • M - M * M).PosSemidef := by
  by_cases hne : Nonempty n
  · have hher : M.IsHermitian := hM.isHermitian
    let U : Matrix n n ℂ := hher.eigenvectorUnitary
    let D : Matrix n n ℂ := Matrix.diagonal (RCLike.ofReal ∘ hher.eigenvalues)
    have hU_mul : Uᴴ * U = 1 := Unitary.coe_star_mul_self hher.eigenvectorUnitary
    have hM_eq : M = U * D * Uᴴ := hher.spectral_theorem
    have heig_nn : ∀ i : n, 0 ≤ hher.eigenvalues i :=
      hher.posSemidef_iff_eigenvalues_nonneg.mp hM
    have heig_le : ∀ i : n, hher.eigenvalues i ≤ ‖M‖ := fun i ↦ by
      rw [hM.l2_opNorm_eq_maxEigenvalue]
      exact hher.eigenvalues_le_maxEigenvalue i
    have hdiag_psd : (‖M‖ • D - D * D).PosSemidef := by
      have hdiag_eq : ‖M‖ • D - D * D =
          Matrix.diagonal fun i : n ↦
            ((‖M‖ * hher.eigenvalues i - hher.eigenvalues i * hher.eigenvalues i : ℝ) : ℂ) := by
        ext i j
        by_cases hij : i = j
        · subst hij; simp [D, Matrix.diagonal_mul_diagonal]
        · simp [D, Matrix.diagonal_mul_diagonal, hij]
      rw [hdiag_eq]
      refine Matrix.PosSemidef.diagonal fun i ↦ ?_
      have hnn : 0 ≤ hher.eigenvalues i * (‖M‖ - hher.eigenvalues i) :=
        mul_nonneg (heig_nn i) (sub_nonneg.mpr (heig_le i))
      exact Complex.nonneg_iff.mpr ⟨by rw [Complex.ofReal_re]; linarith, by simp⟩
    have hMM_eq : M * M = U * (D * D) * Uᴴ := by
      calc M * M = (U * D * Uᴴ) * (U * D * Uᴴ) := by rw [hM_eq]
        _ = U * D * (Uᴴ * U) * D * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * (D * D) * Uᴴ := by rw [hU_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have hconj : U * (‖M‖ • D - D * D) * Uᴴ = ‖M‖ • M - M * M := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, ← hM_eq, ← hMM_eq]
    rw [← hconj]
    simpa using hdiag_psd.conjTranspose_mul_mul_same Uᴴ
  · have : IsEmpty n := not_nonempty_iff.mp hne
    rw [Subsingleton.elim M 0, norm_zero, zero_smul, Matrix.mul_zero, sub_zero]
    exact Matrix.PosSemidef.zero

private lemma re_dotProduct_le_l2_opNorm_mul_norm_sq {M : Matrix n n ℂ} (hM : M.PosSemidef)
    (v : n → ℂ) :
    (star v ⬝ᵥ (M *ᵥ v)).re ≤ ‖M‖ * ‖WithLp.toLp 2 v‖ ^ 2 := by
  have hnn := (posSemidef_le_l2_opNorm_smul_one hM).re_dotProduct_nonneg v
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    RCLike.re_to_complex, Complex.sub_re] at hnn
  have hsmul : (star v ⬝ᵥ (‖M‖ • v)).re = ‖M‖ * ‖WithLp.toLp 2 v‖ ^ 2 := by
    rw [dotProduct_smul, Complex.real_smul, Complex.re_ofReal_mul,
      re_star_dotProduct_self_eq_norm_sq]
  linarith

private lemma l2_opNorm_le_of_re_dotProduct_le {M : Matrix n n ℂ} (hM : M.PosSemidef)
    {C : ℝ} (hC : 0 ≤ C) (hle : ∀ v : n → ℂ, (star v ⬝ᵥ (M *ᵥ v)).re ≤ C * ‖WithLp.toLp 2 v‖ ^ 2) :
    ‖M‖ ≤ C := by
  by_cases hne : Nonempty n
  · rw [hM.l2_opNorm_eq_maxEigenvalue]
    obtain ⟨i, hi⟩ := hM.isHermitian.isGreatest_range_eigenvalues_maxEigenvalue.1
    rw [← hi, hM.isHermitian.eigenvalues_eq i]
    have hnorm1 : ‖WithLp.toLp 2 ⇑(hM.isHermitian.eigenvectorBasis i)‖ = 1 := by
      simp
    have hle_i := hle ⇑(hM.isHermitian.eigenvectorBasis i)
    rw [hnorm1, one_pow, mul_one] at hle_i
    exact hle_i
  · have : IsEmpty n := not_nonempty_iff.mp hne
    rw [Subsingleton.elim M 0, norm_zero]
    exact hC

end SpectralAndNormHelpers

section RateTheorems

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

private lemma posSemidef_dareFPI_diff_le_one_add_mul_closedLoop
    {A : Matrix n n ℂ} {B : Matrix n m ℂ} {R : Matrix m m ℂ} {H Xpm Xk : Matrix n n ℂ}
    (hR : R.PosDef) (hXpm_sol : Xpm ∈ dareSolSet A B R H) (hXk_psd : Xk.PosSemidef)
    (hdiff_psd : (Xpm - Xk).PosSemidef) :
    let T := dareClosedLoop A B R Xpm
    let G := dareG B R
    let Δ := Xpm - Xk
    ((1 + ‖G‖ * ‖Δ‖) • (Tᴴ * Δ * T) - (Xpm - dareMap A G H Xk)).PosSemidef := by
  intro T G Δ
  have hXpm_dom : inDareDom B R Xpm := (mem_dareSolSet_iff.mp hXpm_sol).1
  have hXpm_eq : Xpm = dareOp A B R H Xpm := (mem_dareSolSet_iff.mp hXpm_sol).2
  have hXk_dom : inDareDom B R Xk := inDareDom_of_posSemidef hR B hXk_psd
  have hop := dareOp_sub_dareOp A H hR hXk_dom hXpm_dom
  rw [← hXpm_eq, dareOp_def A B R H Xk] at hop
  have hG_psd : G.PosSemidef := posSemidef_dareG B hR.posSemidef
  have hR_le : R ≤ R + Bᴴ * Xk * B :=
    Matrix.le_iff.mpr (by simpa using hXk_psd.conjTranspose_mul_mul_same B)
  have hinv_le : (R + Bᴴ * Xk * B)⁻¹ ≤ R⁻¹ := hR.inv_le_inv hR_le
  have hK_eq : darePairK A B R Xpm Xk =
      (Δ * T)ᴴ * (B * (R + Bᴴ * Xk * B)⁻¹ * Bᴴ) * (Δ * T) :=
    darePairK_eq_closedLoop_quad A hR.isHermitian hXpm_dom hXk_dom
  have hK_le_G : (Tᴴ * (Δ * G * Δ) * T - darePairK A B R Xpm Xk).PosSemidef := by
    have hB_le : (G - B * (R + Bᴴ * Xk * B)⁻¹ * Bᴴ).PosSemidef := by
      have hsub := (Matrix.le_iff.mp hinv_le).conjTranspose_mul_mul_same Bᴴ
      simpa [G, dareG_def, Matrix.conjTranspose_conjTranspose, Matrix.sub_mul,
        Matrix.mul_sub, Matrix.mul_assoc] using hsub
    have hconj := hB_le.conjTranspose_mul_mul_same (Δ * T)
    have hΔ_her : Δ.IsHermitian := hdiff_psd.isHermitian
    have hG_quad : (Δ * T)ᴴ * G * (Δ * T) = Tᴴ * (Δ * G * Δ) * T := by
      rw [Matrix.conjTranspose_mul, hΔ_her.eq]
      simp only [Matrix.mul_assoc]
    rwa [Matrix.mul_sub, Matrix.sub_mul, hG_quad, ← hK_eq] at hconj
  have hΔGΔ_le : ((‖G‖ * ‖Δ‖) • Δ - Δ * G * Δ).PosSemidef := by
    have h1 : (‖G‖ • (Δ * Δ) - Δ * G * Δ).PosSemidef := by
      have hconj := (posSemidef_le_l2_opNorm_smul_one hG_psd).conjTranspose_mul_mul_same Δ
      have hΔ_her : Δ.IsHermitian := hdiff_psd.isHermitian
      simpa [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        hΔ_her.eq, Matrix.mul_assoc] using hconj
    have h2 : (‖G‖ • (‖Δ‖ • Δ - Δ * Δ)).PosSemidef :=
      (posSemidef_mul_self_le_l2_opNorm_smul hdiff_psd).smul (norm_nonneg G)
    have hsum : ‖G‖ • (‖Δ‖ • Δ - Δ * Δ) + (‖G‖ • (Δ * Δ) - Δ * G * Δ) =
        (‖G‖ * ‖Δ‖) • Δ - Δ * G * Δ := by
      rw [smul_sub, smul_smul]
      abel
    exact hsum ▸ h2.add h1
  have hTΔT_le :
      ((1 + ‖G‖ * ‖Δ‖) • (Tᴴ * Δ * T) - (Tᴴ * Δ * T + Tᴴ * (Δ * G * Δ) * T)).PosSemidef := by
    have hconj := hΔGΔ_le.conjTranspose_mul_mul_same T
    have hdec : (1 + ‖G‖ * ‖Δ‖) • (Tᴴ * Δ * T) - (Tᴴ * Δ * T + Tᴴ * (Δ * G * Δ) * T) =
        Tᴴ * ((‖G‖ * ‖Δ‖) • Δ - Δ * G * Δ) * T := by
      simp only [add_smul, one_smul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_assoc]
      abel
    exact hdec ▸ hconj
  have hcomb :
      ((1 + ‖G‖ * ‖Δ‖) • (Tᴴ * Δ * T) - (Tᴴ * Δ * T + darePairK A B R Xpm Xk)).PosSemidef := by
    have hsum : ((1 + ‖G‖ * ‖Δ‖) • (Tᴴ * Δ * T) - (Tᴴ * Δ * T + Tᴴ * (Δ * G * Δ) * T)) +
        (Tᴴ * (Δ * G * Δ) * T - darePairK A B R Xpm Xk) =
        (1 + ‖G‖ * ‖Δ‖) • (Tᴴ * Δ * T) - (Tᴴ * Δ * T + darePairK A B R Xpm Xk) := by abel
    exact hsum ▸ hTΔT_le.add hK_le_G
  rwa [← hop] at hcomb

private lemma unstable_maxGenEigenspace_le_ker_dareFPI
    {A : Matrix n n ℂ} {B : Matrix n m ℂ} {R : Matrix m m ℂ} {H X₀ Xpm : Matrix n n ℂ}
    (hR : R.PosDef) (hH : H.PosSemidef) (hX₀ : X₀.PosSemidef) (hHX₀ : (H - X₀).PosSemidef)
    (hXpm_sol : Xpm ∈ dareSolSet A B R H) (hXpm_psd : Xpm.PosSemidef)
    (hlim : Tendsto (dareFPI A (dareG B R) H X₀) atTop (𝓝 Xpm))
    {lam : ℂ} (hlam : 1 ≤ ‖lam‖) {v : n → ℂ}
    (hv : v ∈ Module.End.maxGenEigenspace (dareClosedLoop A B R Xpm).mulVecLin lam) :
    (∀ k : ℕ, dareFPI A (dareG B R) H X₀ k *ᵥ v = 0) ∧ Xpm *ᵥ v = 0 := by
  let T := dareClosedLoop A B R Xpm
  let G := dareG B R
  let F := dareGain A B R Xpm
  let X := dareFPI A G H X₀
  have hG_psd : G.PosSemidef := posSemidef_dareG B hR.posSemidef
  have hXk_psd : ∀ k : ℕ, (X k).PosSemidef := posSemidef_dareFPI A hG_psd hH hX₀
  have hstein_eq : Matrix.hermitianSteinMap T Xpm = H + Fᴴ * R * F := by
    simpa [T, F, darePairK_zero_right] using stein_closedLoop_self_of_mem_dareSolSet A hR hXpm_sol
  have hmulVec_zero : ∀ {M : Matrix n n ℂ} {w : n → ℂ},
      M.PosSemidef → (star w ⬝ᵥ (M *ᵥ w)).re = 0 → M *ᵥ w = 0 := fun {M w} hM hre ↦ by
    have hnn := Complex.nonneg_iff.mp (hM.dotProduct_mulVec_nonneg w)
    exact hM.dotProduct_mulVec_zero_iff.mp (Complex.ext hre hnn.2.symm)
  have hstar_lam : star lam * lam = ((‖lam‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hstep : ∀ (r : ℕ) (w : n → ℂ),
      ((T.mulVecLin - lam • 1) ^ r) w = 0 → (∀ k : ℕ, X k *ᵥ w = 0) ∧ Xpm *ᵥ w = 0 := by
    intro r
    induction r with
    | zero =>
      intro w hw
      rw [pow_zero] at hw
      change w = 0 at hw
      simp [hw]
    | succ r ih =>
      intro w hw
      let u : n → ℂ := T *ᵥ w - lam • w
      have hu_gen : ((T.mulVecLin - lam • 1) ^ r) u = 0 := by
        rw [pow_succ] at hw; simpa [u, LinearMap.sub_apply] using hw
      obtain ⟨hXu_k, hXu_pm⟩ := ih u hu_gen
      have hTw : T *ᵥ w = lam • w + u := by simp [u]
      have north : star u ⬝ᵥ (Xpm *ᵥ w) = 0 := by
        rw [show star u ⬝ᵥ (Xpm *ᵥ w) = star (Xpm *ᵥ u) ⬝ᵥ w by
          rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec (star u) Xpmᴴ w,
            hXpm_psd.isHermitian.eq], hXu_pm, star_zero, zero_dotProduct]
      have hquad : star (T *ᵥ w) ⬝ᵥ (Xpm *ᵥ (T *ᵥ w)) =
          ((‖lam‖ ^ 2 : ℝ) : ℂ) * (star w ⬝ᵥ (Xpm *ᵥ w)) := by
        rw [hTw, Matrix.mulVec_add, Matrix.mulVec_smul, hXu_pm, add_zero, star_add, star_smul,
          add_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, north]
        simp only [smul_eq_mul, mul_zero, add_zero]
        rw [← mul_assoc, hstar_lam]
      have hstein_re : (star w ⬝ᵥ (Matrix.hermitianSteinMap T Xpm *ᵥ w)).re =
          (1 - ‖lam‖ ^ 2) * (star w ⬝ᵥ (Xpm *ᵥ w)).re := by
        rw [← Matrix.star_dotProduct_hermitianSteinMap_mulVec T Xpm w, hquad, Complex.sub_re,
          Complex.re_ofReal_mul]
        ring
      have hstein_nonpos : (star w ⬝ᵥ (Matrix.hermitianSteinMap T Xpm *ᵥ w)).re ≤ 0 := by
        rw [hstein_re]
        exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg lam])
          (hXpm_psd.re_dotProduct_nonneg w)
      have hFRF_psd : (Fᴴ * R * F).PosSemidef := hR.posSemidef.conjTranspose_mul_mul_same F
      have hsum_re : (star w ⬝ᵥ (Matrix.hermitianSteinMap T Xpm *ᵥ w)).re =
          (star w ⬝ᵥ (H *ᵥ w)).re + (star w ⬝ᵥ ((Fᴴ * R * F) *ᵥ w)).re := by
        rw [hstein_eq, Matrix.add_mulVec, dotProduct_add, Complex.add_re]
      have hH_nn : 0 ≤ (star w ⬝ᵥ (H *ᵥ w)).re := hH.re_dotProduct_nonneg w
      have hF_nn : 0 ≤ (star w ⬝ᵥ ((Fᴴ * R * F) *ᵥ w)).re := hFRF_psd.re_dotProduct_nonneg w
      have hHw : H *ᵥ w = 0 := hmulVec_zero hH (by linarith)
      have hX₀w : X₀ *ᵥ w = 0 := by
        have hHX_nn : 0 ≤ (star w ⬝ᵥ ((H - X₀) *ᵥ w)).re := hHX₀.re_dotProduct_nonneg w
        rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, hHw, dotProduct_zero,
          Complex.zero_re, zero_sub] at hHX_nn
        exact hmulVec_zero hX₀ (le_antisymm (by linarith) (hX₀.re_dotProduct_nonneg w))
      have hFw : F *ᵥ w = 0 := by
        have hre0 : (star (F *ᵥ w) ⬝ᵥ (R *ᵥ (F *ᵥ w))).re = 0 := by
          have h1 : star w ⬝ᵥ ((Fᴴ * R * F) *ᵥ w) = star (F *ᵥ w) ⬝ᵥ (R *ᵥ (F *ᵥ w)) := by
            rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
              Matrix.star_mulVec, Matrix.dotProduct_mulVec]
          rw [← h1]
          linarith
        by_contra hne
        exact absurd hre0 (hR.re_dotProduct_pos hne).ne'
      have hAw : A *ᵥ w = lam • w + u := by
        have hAT : A = T + B * F := by dsimp [T, F]; rw [dareClosedLoop_def]; abel
        rw [hAT, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hFw, Matrix.mulVec_zero, add_zero, hTw]
      have hXk_w : ∀ k : ℕ, X k *ᵥ w = 0 := fun k ↦ by
        induction k with
        | zero => dsimp [X]; rw [dareFPI_zero]; exact hX₀w
        | succ k ihk =>
          dsimp [X] at ihk ⊢
          rw [dareFPI_succ, dareMap_def, Matrix.add_mulVec, hHw, add_zero]
          have hGX_unit : IsUnit (1 + G * X k) :=
            isUnit_one_add_mul_of_posSemidef hG_psd (hXk_psd k)
          have hcomm := mul_inv_one_add_mul_eq_inv_one_add_mul hG_psd.isHermitian
            (hXk_psd k).isHermitian hGX_unit
          calc (Aᴴ * X k * (1 + G * X k)⁻¹ * A) *ᵥ w
              = (Aᴴ * (X k * (1 + G * X k)⁻¹) * A) *ᵥ w := by simp only [Matrix.mul_assoc]
            _ = (Aᴴ * ((1 + X k * G)⁻¹ * X k) * A) *ᵥ w := by rw [hcomm]
            _ = (Aᴴ * (1 + X k * G)⁻¹) *ᵥ (X k *ᵥ (A *ᵥ w)) := by
                simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
            _ = (Aᴴ * (1 + X k * G)⁻¹) *ᵥ (lam • (X k *ᵥ w) + X k *ᵥ u) := by
                rw [hAw, Matrix.mulVec_add, Matrix.mulVec_smul]
            _ = 0 := by rw [ihk, hXu_k k, smul_zero, add_zero, Matrix.mulVec_zero]
      have hXpm_w : Xpm *ᵥ w = 0 := by
        have hcont : Continuous (fun M : Matrix n n ℂ ↦ M *ᵥ w) := by fun_prop
        have hlim_w : Tendsto (fun k : ℕ ↦ X k *ᵥ w) atTop (𝓝 (Xpm *ᵥ w)) :=
          (hcont.tendsto Xpm).comp hlim
        exact tendsto_nhds_unique hlim_w (tendsto_const_nhds.congr fun k ↦ (hXk_w k).symm)
      exact ⟨hXk_w, hXpm_w⟩
  obtain ⟨r, hr⟩ := (Module.End.mem_maxGenEigenspace T.mulVecLin lam v).mp hv
  exact hstep r v hr

/-- **Theorem 3.1 R-linear convergence rate**: for the monotone nondecreasing
DARE FPI `X k = dareFPI A (dareG B R) H X₀ k` with `0 ≤ X₀ ≤ H` converging to `Xpm`,
`matrixRootFactor X Xpm ≤`
`ENNReal.ofReal ((dareClosedLoop A B R Xpm).spectralRadiusInOpenUnitDisk ^ 2)`
and `ConvergesAtLeastRLinearlyTo X Xpm`. -/
theorem dareFPI_nondecreasing_rate
    {A : Matrix n n ℂ} {B : Matrix n m ℂ} {R : Matrix m m ℂ} {H X₀ : Matrix n n ℂ}
    (hR : R.PosDef) (hH : H.PosSemidef) (hX₀ : X₀.PosSemidef) (hHX₀ : (H - X₀).PosSemidef)
    (hXpm_sol : Matrix.hermitianLoewnerLim (dareFPI A (dareG B R) H X₀) ∈ dareSolSet A B R H)
    (hXpm_psd : (Matrix.hermitianLoewnerLim (dareFPI A (dareG B R) H X₀)).PosSemidef)
    (hsub : ∀ k : ℕ,
      (Matrix.hermitianLoewnerLim (dareFPI A (dareG B R) H X₀) -
        dareFPI A (dareG B R) H X₀ k).PosSemidef)
    (hlim : Tendsto (dareFPI A (dareG B R) H X₀) atTop
      (𝓝 (Matrix.hermitianLoewnerLim (dareFPI A (dareG B R) H X₀)))) :
    let X := dareFPI A (dareG B R) H X₀
    let Xpm := Matrix.hermitianLoewnerLim X
    matrixRootFactor X Xpm ≤
        ENNReal.ofReal ((dareClosedLoop A B R Xpm).spectralRadiusInOpenUnitDisk ^ 2) ∧
      ConvergesAtLeastRLinearlyTo X Xpm := by
  intro X Xpm
  let T := dareClosedLoop A B R Xpm
  let G := dareG B R
  let Δ : ℕ → Matrix n n ℂ := fun k ↦ Xpm - X k
  have hrate : matrixRootFactor X Xpm ≤ ENNReal.ofReal (T.spectralRadiusInOpenUnitDisk ^ 2) := by
    by_cases hne : Nonempty n
    · have hG_psd : G.PosSemidef := posSemidef_dareG B hR.posSemidef
      have hXk_psd : ∀ k : ℕ, (X k).PosSemidef := posSemidef_dareFPI A hG_psd hH hX₀
      have hΔ_lim : Tendsto Δ atTop (𝓝 0) :=
        sub_self Xpm ▸ (tendsto_const_nhds (x := Xpm)).sub hlim
      let U_ge : Submodule ℂ (n → ℂ) :=
        ⨆ (lam : ℂ) (_ : 1 ≤ ‖lam‖), Module.End.maxGenEigenspace T.mulVecLin lam
      let U_lt : Submodule ℂ (n → ℂ) :=
        ⨆ (lam : ℂ) (_ : ‖lam‖ < 1), Module.End.maxGenEigenspace T.mulVecLin lam
      have hUge_ker : ∀ k : ℕ, ∀ v ∈ U_ge, Δ k *ᵥ v = 0 := by
        intro k v hv
        refine Submodule.iSup_induction _ (motive := fun w ↦ Δ k *ᵥ w = 0) hv
          (fun lam w hw ↦ ?_) (by simp) (fun x y hx hy ↦ by simp [Matrix.mulVec_add, hx, hy])
        exact Submodule.iSup_induction _ (motive := fun w ↦ Δ k *ᵥ w = 0) hw
          (fun hlam u hu ↦ by
            obtain ⟨hXuk, hXupm⟩ :=
              unstable_maxGenEigenspace_le_ker_dareFPI hR hH hX₀ hHX₀ hXpm_sol hXpm_psd hlim
                hlam hu
            dsimp [Δ]; rw [Matrix.sub_mulVec, hXupm, hXuk k, sub_zero])
          (by simp) (fun x y hx hy ↦ by simp [Matrix.mulVec_add, hx, hy])
      have hUge_inv : ∀ w ∈ U_ge, T *ᵥ w ∈ U_ge := by
        intro w hw
        refine Submodule.iSup_induction _ (motive := fun y ↦ T *ᵥ y ∈ U_ge) hw
          (fun lam y hy ↦ ?_) (by simp [U_ge.zero_mem])
          (fun x y hx hy ↦ by rw [Matrix.mulVec_add]; exact U_ge.add_mem hx hy)
        refine Submodule.iSup_induction _ (motive := fun z ↦ T *ᵥ z ∈ U_ge) hy
          (fun hlam z hz ↦ ?_) (by simp [U_ge.zero_mem])
          (fun x y hx hy ↦ by rw [Matrix.mulVec_add]; exact U_ge.add_mem hx hy)
        refine Submodule.mem_iSup_of_mem lam (Submodule.mem_iSup_of_mem hlam ?_)
        obtain ⟨r, hr⟩ := (Module.End.mem_maxGenEigenspace T.mulVecLin lam z).mp hz
        refine (Module.End.mem_maxGenEigenspace T.mulVecLin lam (T *ᵥ z)).mpr ⟨r, ?_⟩
        change (((T.mulVecLin - lam • 1) ^ r) (T.mulVecLin z)) = 0
        have hcomm : Commute (T.mulVecLin - lam • (1 : Module.End ℂ (n → ℂ))) T.mulVecLin :=
          Commute.sub_left (Commute.refl _) (Commute.smul_left (Commute.one_left _) lam)
        have hpow_comm := LinearMap.congr_fun (hcomm.pow_left r).eq z
        change ((T.mulVecLin - lam • 1) ^ r) (T.mulVecLin z) =
          T.mulVecLin (((T.mulVecLin - lam • 1) ^ r) z) at hpow_comm
        rw [hpow_comm, hr, map_zero]
      have hUge_pow : ∀ m : ℕ, ∀ w ∈ U_ge, (T ^ m) *ᵥ w ∈ U_ge := fun m w hw ↦ by
        induction m with
        | zero => simpa using hw
        | succ m ih => rw [pow_succ', ← Matrix.mulVec_mulVec]; exact hUge_inv _ ih
      have hsup_top : U_ge ⊔ U_lt = ⊤ := by
        rw [eq_top_iff, ← Module.End.iSup_maxGenEigenspace_eq_top T.mulVecLin]
        refine iSup_le fun lam v hv ↦ ?_
        by_cases h1 : 1 ≤ ‖lam‖
        · exact Submodule.mem_sup_left
            (Submodule.mem_iSup_of_mem lam (Submodule.mem_iSup_of_mem h1 hv))
        · exact Submodule.mem_sup_right
            (Submodule.mem_iSup_of_mem lam (Submodule.mem_iSup_of_mem (lt_of_not_ge h1) hv))
      have hsplit_basis : ∀ j : n, ∃ u_j v_j : n → ℂ,
          u_j ∈ U_ge ∧ v_j ∈ U_lt ∧ u_j + v_j = Pi.single j (1 : ℂ) := fun j ↦ by
        obtain ⟨u_j, hu_j, v_j, hv_j, huv_j⟩ :=
          Submodule.mem_sup.mp (hsup_top ▸ Submodule.mem_top)
        exact ⟨u_j, v_j, hu_j, hv_j, huv_j⟩
      choose u_col v_col hu_col hv_col huv_col using hsplit_basis
      let P_lt : Matrix n n ℂ := Matrix.of fun i j ↦ v_col j i
      let P_ge : Matrix n n ℂ := 1 - P_lt
      have hP_sum : P_ge + P_lt = 1 := by simp [P_ge]
      have hPlt_mem : ∀ x : n → ℂ, P_lt *ᵥ x ∈ U_lt := fun x ↦ by
        have hlin : P_lt *ᵥ x = ∑ j : n, x j • v_col j := by
          ext i; simp [P_lt, Matrix.mulVec, dotProduct, mul_comm]
        rw [hlin]
        exact U_lt.sum_mem fun j _ ↦ U_lt.smul_mem _ (hv_col j)
      have hPge_mem : ∀ x : n → ℂ, P_ge *ᵥ x ∈ U_ge := fun x ↦ by
        have hcol_ge : ∀ j : n, (fun i ↦ P_ge i j) = u_col j := fun j ↦ by
          ext i
          have h1 := congrFun (huv_col j) i
          simp only [P_ge, P_lt, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply,
            Pi.add_apply, Pi.single_apply, eq_comm] at h1 ⊢
          exact eq_sub_of_add_eq h1
        have hlin : P_ge *ᵥ x = ∑ j : n, x j • u_col j := by
          ext i
          simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← hcol_ge j, mul_comm]
        rw [hlin]
        exact U_ge.sum_mem fun j _ ↦ U_ge.smul_mem _ (hu_col j)
      have hstep_bound : ∀ {η : ℝ} {γ : ℝ}, 0 < η → T.spectralRadiusInOpenUnitDisk < γ →
          matrixRootFactor X Xpm ≤ ENNReal.ofReal ((1 + η) * γ ^ 2) := by
        intro η γ hη hγ
        have hγ_pos : 0 < γ := lt_of_le_of_lt (Matrix.spectralRadiusInOpenUnitDisk_nonneg T) hγ
        have hG_lim : Tendsto (fun k : ℕ ↦ ‖G‖ * ‖Δ k‖) atTop (𝓝 0) := by
          simpa using (tendsto_zero_iff_norm_tendsto_zero.mp hΔ_lim).const_mul ‖G‖
        obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp (hG_lim.eventually (Iio_mem_nhds hη))
        have hpow_le : ∀ m : ℕ,
            ((1 + η) ^ m • ((Tᴴ ^ m) * Δ k₀ * (T ^ m)) - Δ (k₀ + m)).PosSemidef := by
          intro m
          induction m with
          | zero => simpa using Matrix.PosSemidef.zero
          | succ m ihm =>
            have hstep1 := posSemidef_dareFPI_diff_le_one_add_mul_closedLoop
              hR hXpm_sol (hXk_psd (k₀ + m)) (hsub (k₀ + m))
            have hstep1' : ((1 + η) • (Tᴴ * Δ (k₀ + m) * T) - Δ (k₀ + (m + 1))).PosSemidef := by
              have hle_c : ((1 + η) • (Tᴴ * Δ (k₀ + m) * T) -
                  (1 + ‖G‖ * ‖Δ (k₀ + m)‖) • (Tᴴ * Δ (k₀ + m) * T)).PosSemidef := by
                have hdiff_c : 0 ≤ η - ‖G‖ * ‖Δ (k₀ + m)‖ :=
                  sub_nonneg.mpr (hk₀ (k₀ + m) (Nat.le_add_right k₀ m)).le
                have hsm : (1 + η) • (Tᴴ * Δ (k₀ + m) * T) -
                    (1 + ‖G‖ * ‖Δ (k₀ + m)‖) • (Tᴴ * Δ (k₀ + m) * T) =
                    (η - ‖G‖ * ‖Δ (k₀ + m)‖) • (Tᴴ * Δ (k₀ + m) * T) := by
                  rw [← sub_smul]; ring_nf
                rw [hsm]
                exact ((hsub (k₀ + m)).conjTranspose_mul_mul_same T).smul hdiff_c
              have hsum := hle_c.add hstep1
              have heq_rhs : (1 + η) • (Tᴴ * Δ (k₀ + m) * T) - Δ (k₀ + (m + 1)) =
                  ((1 + η) • (Tᴴ * Δ (k₀ + m) * T) -
                    (1 + ‖G‖ * ‖Δ (k₀ + m)‖) • (Tᴴ * Δ (k₀ + m) * T)) +
                  ((1 + ‖G‖ * ‖Δ (k₀ + m)‖) • (Tᴴ * Δ (k₀ + m) * T) -
                    (Xpm - dareMap A G H (X (k₀ + m)))) := by
                simp only [Δ, X, ← Nat.add_assoc, dareFPI_succ]; abel
              exact heq_rhs ▸ hsum
            have hconj := (ihm.conjTranspose_mul_mul_same T).smul (by linarith : 0 ≤ 1 + η)
            have hconj_eq : (1 + η) • (Tᴴ *
                  ((1 + η) ^ m • ((Tᴴ ^ m) * Δ k₀ * (T ^ m)) - Δ (k₀ + m)) * T) =
                (1 + η) ^ (m + 1) • ((Tᴴ ^ (m + 1)) * Δ k₀ * (T ^ (m + 1))) -
                  (1 + η) • (Tᴴ * Δ (k₀ + m) * T) := by
              rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub,
                smul_smul, pow_succ' (1 + η) m, pow_succ' Tᴴ m, pow_succ T m]
              simp only [Matrix.mul_assoc]
            rw [hconj_eq] at hconj
            have hsum := hconj.add hstep1'
            have hsum_eq : ((1 + η) ^ (m + 1) • ((Tᴴ ^ (m + 1)) * Δ k₀ * (T ^ (m + 1))) -
                  (1 + η) • (Tᴴ * Δ (k₀ + m) * T)) +
                ((1 + η) • (Tᴴ * Δ (k₀ + m) * T) - Δ (k₀ + (m + 1))) =
                (1 + η) ^ (m + 1) • ((Tᴴ ^ (m + 1)) * Δ k₀ * (T ^ (m + 1))) - Δ (k₀ + (m + 1)) := by
              abel
            exact hsum_eq ▸ hsum
        obtain ⟨C_T, hCT_pos, hCT⟩ :=
          Matrix.exists_l2_opNorm_pow_mul_bound_of_mulVec_mem_stable_genEigenspace
            (A := T) (M := P_lt) hPlt_mem hγ
        have hΔ_bound : ∀ m : ℕ, ‖Δ (k₀ + m)‖ ≤
            (‖Δ k₀‖ * C_T ^ 2) * ((1 + η) * γ ^ 2) ^ m := by
          intro m
          refine l2_opNorm_le_of_re_dotProduct_le (hsub (k₀ + m)) (by positivity) fun x ↦ ?_
          have hquad_pos := (hpow_le m).re_dotProduct_nonneg x
          rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, RCLike.re_to_complex,
            Complex.sub_re, dotProduct_smul, Complex.real_smul, Complex.re_ofReal_mul] at hquad_pos
          have hT_quad :
              star x ⬝ᵥ (((Tᴴ ^ m) * Δ k₀ * (T ^ m)) *ᵥ x) =
                star ((T ^ m) *ᵥ x) ⬝ᵥ (Δ k₀ *ᵥ ((T ^ m) *ᵥ x)) := by
            rw [← conjTranspose_pow_eq T m, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
              ← Matrix.mulVec_mulVec, Matrix.star_mulVec, Matrix.dotProduct_mulVec]
          let y₁ : n → ℂ := (T ^ m) *ᵥ (P_ge *ᵥ x)
          let y₂ : n → ℂ := ((T ^ m) * P_lt) *ᵥ x
          have hy_sum : (T ^ m) *ᵥ x = y₁ + y₂ := by
            calc (T ^ m) *ᵥ x = (T ^ m) *ᵥ ((P_ge + P_lt) *ᵥ x) := by rw [hP_sum, Matrix.one_mulVec]
              _ = y₁ + (T ^ m) *ᵥ (P_lt *ᵥ x) := by rw [Matrix.add_mulVec, Matrix.mulVec_add]
              _ = y₁ + y₂ := by rw [Matrix.mulVec_mulVec]
          have hy₁_ker : Δ k₀ *ᵥ y₁ = 0 := hUge_ker k₀ y₁ (hUge_pow m _ (hPge_mem x))
          have hΔ_red : star ((T ^ m) *ᵥ x) ⬝ᵥ (Δ k₀ *ᵥ ((T ^ m) *ᵥ x)) =
              star y₂ ⬝ᵥ (Δ k₀ *ᵥ y₂) := by
            have hcross : star y₁ ⬝ᵥ (Δ k₀ *ᵥ y₂) = 0 := by
              rw [show star y₁ ⬝ᵥ (Δ k₀ *ᵥ y₂) = star (Δ k₀ *ᵥ y₁) ⬝ᵥ y₂ by
                conv_rhs => rw [Matrix.star_mulVec, (hsub k₀).isHermitian.eq,
                  ← Matrix.dotProduct_mulVec (star y₁) (Δ k₀) y₂],
                hy₁_ker, star_zero, zero_dotProduct]
            rw [hy_sum, Matrix.mulVec_add, hy₁_ker, zero_add, star_add, add_dotProduct,
              hcross, zero_add]
          have hΔy₂ : (star y₂ ⬝ᵥ (Δ k₀ *ᵥ y₂)).re ≤
              ‖Δ k₀‖ * ‖WithLp.toLp 2 y₂‖ ^ 2 :=
            re_dotProduct_le_l2_opNorm_mul_norm_sq (hsub k₀) y₂
          have hy₂_norm : ‖WithLp.toLp 2 y₂‖ ≤ (C_T * γ ^ m) * ‖WithLp.toLp 2 x‖ := by
            calc ‖WithLp.toLp 2 y₂‖
                ≤ ‖(T ^ m) * P_lt‖ * ‖WithLp.toLp 2 x‖ := by
                  simpa [y₂] using Matrix.l2_opNorm_mulVec ((T ^ m) * P_lt) (WithLp.toLp 2 x)
              _ ≤ (C_T * γ ^ m) * ‖WithLp.toLp 2 x‖ :=
                  mul_le_mul_of_nonneg_right (hCT m) (norm_nonneg _)
          have hy₂_sq : ‖WithLp.toLp 2 y₂‖ ^ 2 ≤ (C_T * γ ^ m) ^ 2 * ‖WithLp.toLp 2 x‖ ^ 2 := by
            rw [← mul_pow]
            exact pow_le_pow_left₀ (norm_nonneg _) hy₂_norm 2
          have h1η_nn : 0 ≤ (1 + η) ^ m := by positivity
          calc (star x ⬝ᵥ (Δ (k₀ + m) *ᵥ x)).re
              ≤ (1 + η) ^ m * (star y₂ ⬝ᵥ (Δ k₀ *ᵥ y₂)).re := by
                rw [hT_quad, hΔ_red] at hquad_pos; linarith
            _ ≤ (1 + η) ^ m * (‖Δ k₀‖ * ‖WithLp.toLp 2 y₂‖ ^ 2) :=
                mul_le_mul_of_nonneg_left hΔy₂ h1η_nn
            _ ≤ (1 + η) ^ m * (‖Δ k₀‖ * ((C_T * γ ^ m) ^ 2 * ‖WithLp.toLp 2 x‖ ^ 2)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hy₂_sq (norm_nonneg _)) h1η_nn
            _ = (‖Δ k₀‖ * C_T ^ 2) * ((1 + η) * γ ^ 2) ^ m * ‖WithLp.toLp 2 x‖ ^ 2 := by
                rw [mul_pow, ← pow_mul, mul_comm m 2, pow_mul, mul_pow]; ring
        let q : ℝ := (1 + η) * γ ^ 2
        have hq_pos : 0 < q := by positivity
        have hev : ∀ᶠ k in atTop, ‖X k - Xpm‖ ≤ ((‖Δ k₀‖ * C_T ^ 2) / q ^ k₀) * q ^ k := by
          filter_upwards [eventually_ge_atTop k₀] with k hk
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
          have hnorm_eq : ‖X (k₀ + m) - Xpm‖ = ‖Δ (k₀ + m)‖ := by
            dsimp [Δ]; rw [← neg_sub (X (k₀ + m)) Xpm, norm_neg]
          rw [hnorm_eq, pow_add, ← mul_assoc, div_mul_cancel₀ _ (pow_pos hq_pos k₀).ne']
          simpa only [mul_assoc] using hΔ_bound m
        exact matrixRootFactor_le_of_eventually_norm_sub_le hq_pos.le hev
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      let ρ : ℝ := T.spectralRadiusInOpenUnitDisk
      have hρ0 : 0 ≤ ρ := Matrix.spectralRadiusInOpenUnitDisk_nonneg T
      let M : ℝ := (ρ + 2) ^ 2
      have hM_pos : 0 < M := by positivity
      let t : ℝ := min 1 ((ε : ℝ) / M)
      have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (NNReal.coe_pos.mpr hε) hM_pos)
      have ht_le1 : t ≤ 1 := min_le_left _ _
      have htM : t * M ≤ (ε : ℝ) := (le_div_iff₀ hM_pos).mp (min_le_right _ _)
      have hprod_le : (1 + t) * (ρ + t) ^ 2 ≤ ρ ^ 2 + (ε : ℝ) := by
        have hexp : (1 + t) * (ρ + t) ^ 2 = ρ ^ 2 + t * (2 * ρ + t + (ρ + t) ^ 2) := by ring
        have hbound : 2 * ρ + t + (ρ + t) ^ 2 ≤ M := by
          dsimp [M]; nlinarith
        rw [hexp]
        linarith [mul_le_mul_of_nonneg_left hbound ht_pos.le]
      have hlt_t : T.spectralRadiusInOpenUnitDisk < ρ + t := by
        change ρ < ρ + t; linarith
      have hle_t := hstep_bound ht_pos hlt_t
      have henn := hle_t.trans (ENNReal.ofReal_le_ofReal hprod_le)
      rwa [ENNReal.ofReal_add (sq_nonneg ρ) (NNReal.coe_nonneg ε),
        ENNReal.ofReal_coe_nnreal] at henn
    · have : IsEmpty n := not_nonempty_iff.mp hne
      have hconst : X = fun _ ↦ Xpm := funext fun k ↦ Subsingleton.elim (X k) Xpm
      rw [hconst, matrixRootFactor_eq_rootConvergenceFactor,
        Optimization.rootConvergenceFactor_const]
      exact bot_le
  refine ⟨hrate, convergesAtLeastRLinearlyTo_of_matrixRootFactor_le (sq_nonneg _) ?_ hrate⟩
  have h0 := Matrix.spectralRadiusInOpenUnitDisk_nonneg T
  have h1 := Matrix.spectralRadiusInOpenUnitDisk_lt_one T
  nlinarith

/-- **Theorem 3.2(ii) R-linear convergence rate**: for the monotone nonincreasing
DARE FPI `X k = dareFPI A (dareG B R) H X₀ k` converging to `XpM` with
`(dareClosedLoop A B R XpM).IsComplexSchurStable`,
`matrixRootFactor X XpM ≤ ENNReal.ofReal (spectralRadiusReal (dareClosedLoop A B R XpM) ^ 2)`
and `ConvergesAtLeastRLinearlyTo X XpM`. -/
theorem dareFPI_nonincreasing_rate
    {A : Matrix n n ℂ} {B : Matrix n m ℂ} {R : Matrix m m ℂ} {H X₀ : Matrix n n ℂ}
    (hR : R.PosDef)
    (hXk_psd : ∀ k : ℕ, (dareFPI A (dareG B R) H X₀ k).PosSemidef)
    (hXpM_sol : Matrix.hermitianLoewnerLim (dareFPI A (dareG B R) H X₀) ∈ dareSolSet A B R H)
    (hsub : ∀ k : ℕ,
      (dareFPI A (dareG B R) H X₀ k -
        Matrix.hermitianLoewnerLim (dareFPI A (dareG B R) H X₀)).PosSemidef)
    (hschur : (dareClosedLoop A B R
      (Matrix.hermitianLoewnerLim (dareFPI A (dareG B R) H X₀))).IsComplexSchurStable) :
    let X := dareFPI A (dareG B R) H X₀
    let XpM := Matrix.hermitianLoewnerLim X
    matrixRootFactor X XpM ≤
        ENNReal.ofReal (spectralRadiusReal (dareClosedLoop A B R XpM) ^ 2) ∧
      ConvergesAtLeastRLinearlyTo X XpM := by
  intro X XpM
  let T := dareClosedLoop A B R XpM
  have hT_schur : T.IsComplexSchurStable := hschur
  have hT_rho_lt1 : spectralRadiusReal T < 1 :=
    (isComplexSchurStable_iff_spectralRadiusReal_lt_one T).mp hT_schur
  have hrate : matrixRootFactor X XpM ≤ ENNReal.ofReal (spectralRadiusReal T ^ 2) := by
    by_cases hne : Nonempty n
    · have hXpM_dom : inDareDom B R XpM := (mem_dareSolSet_iff.mp hXpM_sol).1
      have hXpM_eq : XpM = dareOp A B R H XpM := (mem_dareSolSet_iff.mp hXpM_sol).2
      have hstep : ∀ k : ℕ,
          (Tᴴ * (X k - XpM) * T - (X (k + 1) - XpM)).PosSemidef := fun k ↦ by
        have hXk_dom : inDareDom B R (X k) := inDareDom_of_posSemidef hR B (hXk_psd k)
        have hop := dareOp_sub_dareOp A H hR hXk_dom hXpM_dom
        rw [← hXpM_eq, dareOp_def A B R H (X k)] at hop
        have hdiff_eq : Tᴴ * (X k - XpM) * T - (dareMap A (dareG B R) H (X k) - XpM) =
            darePairK A B R XpM (X k) := by
          have hop_neg : dareMap A (dareG B R) H (X k) - XpM =
              Tᴴ * (X k - XpM) * T - darePairK A B R XpM (X k) := by
            have hT_neg : Tᴴ * (XpM - X k) * T = -(Tᴴ * (X k - XpM) * T) := by
              rw [show XpM - X k = -(X k - XpM) by abel, Matrix.mul_neg, Matrix.neg_mul]
            rw [hT_neg] at hop
            calc dareMap A (dareG B R) H (X k) - XpM
                = -(XpM - dareMap A (dareG B R) H (X k)) := by abel
              _ = -(-(Tᴴ * (X k - XpM) * T) + darePairK A B R XpM (X k)) := by rw [hop]
              _ = Tᴴ * (X k - XpM) * T - darePairK A B R XpM (X k) := by abel
          rw [hop_neg]
          abel
        dsimp [X]
        rw [dareFPI_succ, hdiff_eq]
        exact posSemidef_darePairK A B XpM
          (posDef_add_conj_of_posSemidef hR B (hXk_psd k)).posSemidef
      have hpow_le : ∀ k : ℕ,
          ((Tᴴ ^ k) * (X 0 - XpM) * (T ^ k) - (X k - XpM)).PosSemidef := fun k ↦ by
        induction k with
        | zero => simpa using Matrix.PosSemidef.zero
        | succ k ih =>
          have hconj := ih.conjTranspose_mul_mul_same T
          have hconj_eq : Tᴴ * ((Tᴴ ^ k) * (X 0 - XpM) * (T ^ k) - (X k - XpM)) * T =
              (Tᴴ ^ (k + 1)) * (X 0 - XpM) * (T ^ (k + 1)) - Tᴴ * (X k - XpM) * T := by
            rw [Matrix.mul_sub, Matrix.sub_mul, pow_succ' Tᴴ k, pow_succ T k]
            simp only [Matrix.mul_assoc]
          rw [hconj_eq] at hconj
          have hsum := hconj.add (hstep k)
          have hsum_eq : ((Tᴴ ^ (k + 1)) * (X 0 - XpM) * (T ^ (k + 1)) - Tᴴ * (X k - XpM) * T) +
              (Tᴴ * (X k - XpM) * T - (X (k + 1) - XpM)) =
              (Tᴴ ^ (k + 1)) * (X 0 - XpM) * (T ^ (k + 1)) - (X (k + 1) - XpM) := by abel
          exact hsum_eq ▸ hsum
      have hspec_lt : ∀ lam ∈ spectrum ℂ T, ‖lam‖ < 1 :=
        Matrix.isComplexSchurStable_iff_forall_mem_spectrum_norm_lt_one.mp hT_schur
      have hstable_top :
          (⨆ (lam : ℂ) (_ : ‖lam‖ < 1), Module.End.maxGenEigenspace T.mulVecLin lam) = ⊤ := by
        rw [eq_top_iff, ← Module.End.iSup_maxGenEigenspace_eq_top T.mulVecLin]
        refine iSup_le fun lam v hv ↦ ?_
        by_cases hv0 : v = 0
        · simp [hv0]
        · have hlt : ‖lam‖ < 1 := by
            by_contra! hge
            obtain ⟨r, hr⟩ := (Module.End.mem_maxGenEigenspace T.mulVecLin lam v).mp hv
            have hnot_mem : lam ∉ spectrum ℂ T := fun hmem ↦ by linarith [hspec_lt lam hmem]
            rw [spectrum.mem_iff, not_not] at hnot_mem
            have hunit_sub : IsUnit (T - lam • 1) := by
              rw [show T - lam • 1 = -(algebraMap ℂ (Matrix n n ℂ) lam - T) by
                rw [Algebra.algebraMap_eq_smul_one]; abel]
              exact hnot_mem.neg
            obtain ⟨u, hu⟩ := hunit_sub.pow r
            have hinv : (↑u⁻¹ : Matrix n n ℂ) * ((T - lam • 1) ^ r) = 1 := hu ▸ Units.inv_mul u
            have hTrv : ((T - lam • 1) ^ r) *ᵥ v = 0 := by
              have haux : ∀ (j : ℕ) (w : n → ℂ),
                  (((T.mulVecLin - lam • (1 : Module.End ℂ (n → ℂ))) ^ j) w) =
                    ((T - lam • 1) ^ j) *ᵥ w := fun j w ↦ by
                induction j with
                | zero => simp
                | succ j ihj =>
                  have happ : (((T.mulVecLin - lam • (1 : Module.End ℂ (n → ℂ))) ^ (j + 1)) w) =
                      (T.mulVecLin - lam • (1 : Module.End ℂ (n → ℂ)))
                        (((T.mulVecLin - lam • (1 : Module.End ℂ (n → ℂ))) ^ j) w) := by
                    rw [pow_succ']; rfl
                  rw [happ, ihj, pow_succ', Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
                    Matrix.sub_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]; rfl
              exact (haux r v).symm.trans hr
            exact hv0 (by
              calc v = ((↑u⁻¹ : Matrix n n ℂ) * ((T - lam • 1) ^ r)) *ᵥ v := by
                    rw [hinv, Matrix.one_mulVec]
                _ = (↑u⁻¹ : Matrix n n ℂ) *ᵥ (((T - lam • 1) ^ r) *ᵥ v) :=
                    (Matrix.mulVec_mulVec _ _ _).symm
                _ = 0 := by rw [hTrv, Matrix.mulVec_zero])
          exact Submodule.mem_iSup_of_mem lam (Submodule.mem_iSup_of_mem hlt hv)
      have hgamma : ∀ {γ : ℝ}, spectralRadiusReal T < γ →
          matrixRootFactor X XpM ≤ ENNReal.ofReal (γ ^ 2) := by
        intro γ hγ
        have hγ_disk : T.spectralRadiusInOpenUnitDisk < γ := by
          rwa [Matrix.spectralRadiusInOpenUnitDisk_eq_of_isComplexSchurStable
            (Matrix.isComplexSchurStable_iff.mp hT_schur), ← spectralRadiusReal_def]
        obtain ⟨C_T, hCT_pos, hCT⟩ :=
          Matrix.exists_l2_opNorm_pow_mul_bound_of_mulVec_mem_stable_genEigenspace
            (A := T) (M := (1 : Matrix n n ℂ)) (fun _ ↦ by rw [hstable_top]; trivial) hγ_disk
        have hnorm_le : ∀ k : ℕ, ‖X k - XpM‖ ≤ (‖X 0 - XpM‖ * C_T ^ 2) * (γ ^ 2) ^ k := by
          intro k
          refine l2_opNorm_le_of_re_dotProduct_le (hsub k) (by positivity) fun v ↦ ?_
          have hq := (hpow_le k).re_dotProduct_nonneg v
          rw [Matrix.sub_mulVec, dotProduct_sub, RCLike.re_to_complex, Complex.sub_re] at hq
          have hT_quad :
              star v ⬝ᵥ (((Tᴴ ^ k) * (X 0 - XpM) * (T ^ k)) *ᵥ v) =
                star ((T ^ k) *ᵥ v) ⬝ᵥ ((X 0 - XpM) *ᵥ ((T ^ k) *ᵥ v)) := by
            rw [← conjTranspose_pow_eq T k, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
              ← Matrix.mulVec_mulVec, Matrix.star_mulVec, Matrix.dotProduct_mulVec]
          have hΔ0 := re_dotProduct_le_l2_opNorm_mul_norm_sq (hsub 0) ((T ^ k) *ᵥ v)
          have hTk_v : ‖WithLp.toLp 2 ((T ^ k) *ᵥ v)‖ ≤ (C_T * γ ^ k) * ‖WithLp.toLp 2 v‖ := by
            calc ‖WithLp.toLp 2 ((T ^ k) *ᵥ v)‖
                ≤ ‖T ^ k‖ * ‖WithLp.toLp 2 v‖ :=
                  Matrix.l2_opNorm_mulVec (T ^ k) (WithLp.toLp 2 v)
              _ ≤ (C_T * γ ^ k) * ‖WithLp.toLp 2 v‖ := by
                  have h1 := hCT k
                  rw [Matrix.mul_one] at h1
                  exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
          have hTk_sq : ‖WithLp.toLp 2 ((T ^ k) *ᵥ v)‖ ^ 2 ≤
              (C_T * γ ^ k) ^ 2 * ‖WithLp.toLp 2 v‖ ^ 2 := by
            rw [← mul_pow]
            exact pow_le_pow_left₀ (norm_nonneg _) hTk_v 2
          calc (star v ⬝ᵥ ((X k - XpM) *ᵥ v)).re
              ≤ (star ((T ^ k) *ᵥ v) ⬝ᵥ ((X 0 - XpM) *ᵥ ((T ^ k) *ᵥ v))).re := by
                rw [← hT_quad]; linarith
            _ ≤ ‖X 0 - XpM‖ * ‖WithLp.toLp 2 ((T ^ k) *ᵥ v)‖ ^ 2 := hΔ0
            _ ≤ ‖X 0 - XpM‖ * ((C_T * γ ^ k) ^ 2 * ‖WithLp.toLp 2 v‖ ^ 2) :=
                mul_le_mul_of_nonneg_left hTk_sq (norm_nonneg _)
            _ = (‖X 0 - XpM‖ * C_T ^ 2) * (γ ^ 2) ^ k * ‖WithLp.toLp 2 v‖ ^ 2 := by
                rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]; ring
        exact matrixRootFactor_le_of_norm_sub_le (sq_nonneg γ) hnorm_le
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      let ρ : ℝ := spectralRadiusReal T
      have hρ0 : 0 ≤ ρ := spectralRadiusReal_nonneg T
      let M : ℝ := 2 * ρ + 1
      have hM_pos : 0 < M := by positivity
      let t : ℝ := min 1 ((ε : ℝ) / M)
      have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (NNReal.coe_pos.mpr hε) hM_pos)
      have ht_le1 : t ≤ 1 := min_le_left _ _
      have htM : t * M ≤ (ε : ℝ) := (le_div_iff₀ hM_pos).mp (min_le_right _ _)
      have hsq_le : (ρ + t) ^ 2 ≤ ρ ^ 2 + (ε : ℝ) := by
        have h1 : (ρ + t) ^ 2 = ρ ^ 2 + t * (2 * ρ + t) := by ring
        have h2 : 2 * ρ + t ≤ M := by dsimp [M]; linarith
        rw [h1]
        linarith [mul_le_mul_of_nonneg_left h2 ht_pos.le]
      have hlt_t : spectralRadiusReal T < ρ + t := by change ρ < ρ + t; linarith
      have hle_t := (hgamma hlt_t).trans (ENNReal.ofReal_le_ofReal hsq_le)
      rwa [ENNReal.ofReal_add (sq_nonneg ρ) (NNReal.coe_nonneg ε),
        ENNReal.ofReal_coe_nnreal] at hle_t
    · have : IsEmpty n := not_nonempty_iff.mp hne
      have hconst : X = fun _ ↦ XpM := funext fun k ↦ Subsingleton.elim (X k) XpM
      rw [hconst, matrixRootFactor_eq_rootConvergenceFactor,
        Optimization.rootConvergenceFactor_const]
      exact bot_le
  refine ⟨hrate, convergesAtLeastRLinearlyTo_of_matrixRootFactor_le (sq_nonneg _) ?_ hrate⟩
  have h0 := spectralRadiusReal_nonneg T
  nlinarith

end RateTheorems

end Papers.arxiv_2111_08923
